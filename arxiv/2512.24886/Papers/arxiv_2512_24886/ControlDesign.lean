module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hanks, Cristian F. Nino, Joana Bou
   Barcelo, Austin Copeland, Warren Dixon, James Fairbanks, "Heterogeneous Multi-Agent
   Multi-Target Tracking using Cellular Sheaves", arXiv:2512.24886 (v1),
   https://arxiv.org/abs/2512.24886. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Papers.arxiv_2512_24886.ProblemFormulation

/-!
# Control Design: Ensemble Operators, Relative Cohomology, and Closed-Loop Error Dynamics

This module formalizes Section IV (*Control Design*) of *Heterogeneous Multi-Agent Multi-Target
Tracking using Cellular Sheaves* (`arXiv:2512.24886v1`):

1. **Node-wise Disagreement and Decentralized Controller (Eq. (3)–(4))**:
   - Adjacent controllable agents $A_i = N_i \cap V_q$ (`adjAgents`) and adjacent targets
     $T_i = N_i \cap V_p$ (`adjTargets`).
   - Disagreement $\eta_i \triangleq (L_{\mathcal{F}} \mathbf{x})_i$ (`disagreementNode`) and its
     expansion Eq. (3) (`disagreementNode_eq`).
   - Decentralized control law Eq. (4): $u_i = -k_1 g_i^+ \eta_i$ (`decentralizedControlInput`).

2. **Ensemble Operators $L_{\mathcal{Q}}, D, B, \mathcal{H}$ and Lemma 1 (Eq. (5)–(6))**:
   - Agent sheaf Laplacian $L_{\mathcal{Q}}$ (`agentSheafLaplacian`), agent-target generalized
     degree map $D$ (`targetDegreeMap`), agent-target interaction map $B$ (`targetInteractionMap`),
     and total agent interaction map $\mathcal{H} \triangleq L_{\mathcal{Q}} + D$
     (`totalAgentInteractionMap`).
   - Ensemble disagreement Eq. (5): $\eta = (L_{\mathcal{Q}} + D) \mathbf{q} - B \mathbf{p} =
     \mathcal{H} \mathbf{q} - B \mathbf{p}$ (`disagreementEnsemble_eq`).
   - Block decomposition $L_{\mathcal{F}}[V_q, V_q] = \mathcal{H}$ and
     $L_{\mathcal{F}}[V_q, V_p] = -B$, and **Lemma 1
     (`isHarmonicExtension_of_disagreementEnsemble_eq_zero`,
     `disagreementEnsemble_eq_zero_iff_isHarmonicExtension`)**: if $\eta = 0$ (equivalently
     $\mathcal{H} \mathbf{q} = B \mathbf{p}$, Eq. (6)), then
     $[\mathbf{q}^\top, \mathbf{p}^\top]^\top$ is a harmonic extension of $\mathbf{p}$ to $G$.

3. **Assumption 6, Lemma 2, and Remark 4**:
   - **Assumption 6 (`Assumption6_TrivialRelativeCohomology`)**: $H^0(G, G_p; \mathcal{F}) = 0$.
   - Energy identity $\langle \mathbf{q}, \mathcal{H} \mathbf{q} \rangle =
     \|\delta_{\mathcal{F}}([\mathbf{q}^\top, 0^\top]^\top)\|^2$
     (`inner_totalAgentInteractionMap_self_eq_norm_coboundary_sq`).
   - **Lemma 2 (`totalAgentInteractionMap_bijective_and_posDef`, `totalAgentInteractionEquiv`)**:
     Under Assumption 6, $\mathcal{H}$ is invertible and strictly positive definite.
   - **Remark 4 (`assumption6_usvTracksUav`, `not_assumption6_uavTracksUsv`,
     `relativeH0EquivReal_uavTracksUsv`)**: USV planar agents tracking 3D UAV targets satisfy
     $H^0(G, G_p; \mathcal{F}) = 0$, whereas 3D UAV agents tracking 2D USV targets have
     $H^0(G, G_p; \mathcal{F}) \cong \mathbb{R}$ (the unconstrained $z$-axis), violating
     Assumption 6.

4. **Harmonic Target Extension, Tracking Error, Assumption 7, and Error Dynamics (Eq. (7)–(11))**:
   - Desired harmonic extension $\mathbf{q}^* \triangleq \mathcal{H}^{-1} B \mathbf{p}$ Eq. (7)
     (`harmonicTargetExtension`), tracking error $\mathbf{e} \triangleq \mathbf{q}^* - \mathbf{q}$
     Eq. (8) (`trackingError`), and $\eta = -\mathcal{H} \mathbf{e}$ Eq. (9)
     (`disagreementEnsemble_eq_neg_totalAgentInteractionMap_error`).
   - Ensemble drift and disturbance vectors $f_q, \omega_q, f_p, \omega_p$ and **Assumption 7
     (`Assumption7_BoundedDifference`)** on $f_B(\mathbf{p}, t) =
     \mathcal{H}^{-1} B f_p(\mathbf{p}, t) - f_q(\mathcal{H}^{-1} B \mathbf{p}, t)$.
   - Ensemble controller Eq. (10) (`ensembleControlInput`) and closed-loop error dynamics
     derivation Eq. (11):
     $\dot{\mathbf{e}} = -k_1 \mathcal{H} \mathbf{e} + f_B + \tilde{f} + \Delta$
     (`hasDerivWithinAt_trackingError`).
-/

@[expose] public section

namespace Papers.arxiv_2512_24886

open Finset Function Matrix SimpleGraph
open scoped BigOperators RealInnerProductSpace Sym2

universe u

/-! ### 1. Node-wise Disagreement Eq. (3) and Decentralized Controller Eq. (4) -/

/-- Set of adjacent controllable agents $A_i \triangleq N_i \cap V_q$ to controllable agent
$i \in V_q$. -/
def adjAgents {Vq Vp : Type u} [Fintype Vq] (G : SimpleGraph (Vq ⊕ Vp))
    [DecidableRel G.Adj] (i : Vq) : Finset Vq :=
  (agentGraph G).neighborFinset i

@[simp]
theorem mem_adjAgents {Vq Vp : Type u} [Fintype Vq] (G : SimpleGraph (Vq ⊕ Vp))
    [DecidableRel G.Adj] (i j : Vq) :
    j ∈ adjAgents G i ↔ G.Adj (Sum.inl i) (Sum.inl j) := by
  simp [adjAgents, SimpleGraph.mem_neighborFinset]

/-- Set of adjacent target agents $T_i \triangleq N_i \cap V_p$ to controllable agent
$i \in V_q$. -/
def adjTargets {Vq Vp : Type u} [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp))
    [DecidableRel G.Adj] (i : Vq) : Finset Vp :=
  univ.filter fun k : Vp ↦ G.Adj (Sum.inl i) (Sum.inr k)

@[simp]
theorem mem_adjTargets {Vq Vp : Type u} [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp))
    [DecidableRel G.Adj] (i : Vq) (k : Vp) :
    k ∈ adjTargets G i ↔ G.Adj (Sum.inl i) (Sum.inr k) := by
  simp [adjTargets]

/-- Decomposition of a sum over all graph neighbors $v \in N_i$ of a controllable agent
$i \in V_q$ into adjacent controllable agents $j \in A_i$ and adjacent target agents
$k \in T_i$. -/
theorem sum_neighborFinset_inl {Vq Vp : Type u} {M : Type*} [Fintype Vq] [Fintype Vp]
    [AddCommMonoid M] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (i : Vq) (φ : Vq ⊕ Vp → M) :
    (∑ v ∈ G.neighborFinset (Sum.inl i), φ v) =
      (∑ j ∈ adjAgents G i, φ (Sum.inl j)) + (∑ k ∈ adjTargets G i, φ (Sum.inr k)) := by
  have h1 : G.neighborFinset (Sum.inl i) =
      univ.filter (fun v : Vq ⊕ Vp ↦ G.Adj (Sum.inl i) v) := by
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  have h2 : adjAgents G i = univ.filter (fun j : Vq ↦ G.Adj (Sum.inl i) (Sum.inl j)) := by
    ext j
    simp [adjAgents, SimpleGraph.mem_neighborFinset]
  rw [h1, h2, adjTargets, sum_filter, Fintype.sum_sum_type, sum_filter, sum_filter]

/-- Node-wise disagreement $\eta_i \triangleq (L_{\mathcal{F}} \mathbf{x})_i \in \mathcal{F}(i)$ for
controllable agent $i \in V_q$, where
$\mathbf{x} = [\mathbf{q}^\top, \mathbf{p}^\top]^\top \in C^0(G; \mathcal{F})$. -/
noncomputable def disagreementNode {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) (i : Vq) :
    F.VertexStalk (Sum.inl i) :=
  WithLp.ofLp (sheafLaplacian G F (stackC0 F q p)) (Sum.inl i)

/-- **Equation (3) (`\label{eq:eta_i}`, Node-wise Disagreement Expansion)**:
$$\begin{aligned}
\eta_i &= \sum_{j \in A_i} \mathcal{F}_{i \trianglelefteqslant ij}^\top
  (\mathcal{F}_{i \trianglelefteqslant ij} q_i - \mathcal{F}_{j \trianglelefteqslant ij} q_j) \\
  &\quad + \sum_{k \in T_i} \mathcal{F}_{i \trianglelefteqslant ik}^\top
  \mathcal{F}_{i \trianglelefteqslant ik} q_i -
  \sum_{k \in T_i} \mathcal{F}_{i \trianglelefteqslant ik}^\top
  \mathcal{F}_{k \trianglelefteqslant ik} p_k.
\end{aligned}$$ -/
theorem disagreementNode_eq {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) (i : Vq) :
    disagreementNode G F q p i =
      (∑ j ∈ adjAgents G i,
        LinearMap.adjoint (F.res (Sum.inl i) s(Sum.inl i, Sum.inl j))
          (F.res (Sum.inl i) s(Sum.inl i, Sum.inl j) (WithLp.ofLp q i) -
            F.res (Sum.inl j) s(Sum.inl i, Sum.inl j) (WithLp.ofLp q j))) +
      (∑ k ∈ adjTargets G i,
        LinearMap.adjoint (F.res (Sum.inl i) s(Sum.inl i, Sum.inr k))
          (F.res (Sum.inl i) s(Sum.inl i, Sum.inr k) (WithLp.ofLp q i))) -
      (∑ k ∈ adjTargets G i,
        LinearMap.adjoint (F.res (Sum.inl i) s(Sum.inl i, Sum.inr k))
          (F.res (Sum.inr k) s(Sum.inl i, Sum.inr k) (WithLp.ofLp p k))) := by
  rw [disagreementNode, sheafLaplacian_apply, sum_neighborFinset_inl]
  simp only [stackC0_inl, stackC0_inr, map_sub, sum_sub_distrib, add_sub_assoc]

/-- **Equation (4) (`\label{eq: controller-1}`, Decentralized Control Input)**:
$$u_i = -k_1 g_i^+(q_i, t) \eta_i.$$ -/
noncomputable def decentralizedControlInput {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (sys : MultiAgentTrackingSystem Vq Vp) (k₁ : ℝ) (i : Vq)
    (qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) (t : ℝ)
    (ηi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) :
    EuclideanSpace ℝ (Fin (sys.s i)) :=
  (-k₁) • matVecEuclidean (sys.gPinv i qi t) ηi

theorem decentralizedControlInput_def {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (sys : MultiAgentTrackingSystem Vq Vp) (k₁ : ℝ) (i : Vq)
    (qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) (t : ℝ)
    (ηi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) :
    decentralizedControlInput sys k₁ i qi t ηi =
      (-k₁) • matVecEuclidean (sys.gPinv i qi t) ηi := rfl

/-! ### 2. Ensemble Representation: Operators $L_{\mathcal{Q}}, D, B, \mathcal{H}$ and Lemma 1 -/

/-- The controllable-agent subsheaf Laplacian
$L_{\mathcal{Q}} : C^0(G_q; \mathcal{F}) \to C^0(G_q; \mathcal{F})$, where
$\mathcal{Q} = \mathcal{F}|_{G_q}$. -/
noncomputable def agentSheafLaplacian {Vq Vp : Type u} [Fintype Vq]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    C0 (agentSubsheaf F) →ₗ[ℝ] C0 (agentSubsheaf F) :=
  sheafLaplacian (agentGraph G) (agentSubsheaf F)

theorem agentSheafLaplacian_apply {Vq Vp : Type u} [Fintype Vq]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (i : Vq) :
    WithLp.ofLp (agentSheafLaplacian G F q) i =
      ∑ j ∈ adjAgents G i,
        LinearMap.adjoint (F.res (Sum.inl i) s(Sum.inl i, Sum.inl j))
          (F.res (Sum.inl i) s(Sum.inl i, Sum.inl j) (WithLp.ofLp q i) -
            F.res (Sum.inl j) s(Sum.inl i, Sum.inl j) (WithLp.ofLp q j)) :=
  sheafLaplacian_apply (agentGraph G) (agentSubsheaf F) q i

/-- The **agent-target generalized degree map**
$D : C^0(G_q; \mathcal{F}) \to C^0(G_q; \mathcal{F})$, defined as the block-diagonal linear operator
whose $i$-th block is $\sum_{k \in T_i} \mathcal{F}_{i \trianglelefteqslant ik}^\top
\mathcal{F}_{i \trianglelefteqslant ik} q_i$. -/
noncomputable def targetDegreeMap {Vq Vp : Type u} [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    C0 (agentSubsheaf F) →ₗ[ℝ] C0 (agentSubsheaf F) where
  toFun q := WithLp.toLp 2 fun i : Vq ↦
    ∑ k ∈ adjTargets G i,
      LinearMap.adjoint (F.res (Sum.inl i) s(Sum.inl i, Sum.inr k))
        (F.res (Sum.inl i) s(Sum.inl i, Sum.inr k) (WithLp.ofLp q i))
  map_add' q₁ q₂ := by
    refine PiLp.ext fun i ↦ ?_
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add, sum_add_distrib]
  map_smul' c q := by
    refine PiLp.ext fun i ↦ ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, RingHom.id_apply, ← smul_sum]

@[simp]
theorem targetDegreeMap_apply {Vq Vp : Type u} [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (i : Vq) :
    WithLp.ofLp (targetDegreeMap G F q) i =
      ∑ k ∈ adjTargets G i,
        LinearMap.adjoint (F.res (Sum.inl i) s(Sum.inl i, Sum.inr k))
          (F.res (Sum.inl i) s(Sum.inl i, Sum.inr k) (WithLp.ofLp q i)) := rfl

/-- The $i$-th block of $D$ is $0$ if controllable agent $i \in V_q$ cannot sense any targets
($T_i = \varnothing$). -/
theorem targetDegreeMap_apply_of_adjTargets_empty {Vq Vp : Type u} [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) {i : Vq} (hTi : adjTargets G i = ∅) :
    WithLp.ofLp (targetDegreeMap G F q) i = 0 := by
  rw [targetDegreeMap_apply, hTi, sum_empty]

/-- The $(i, k)$ block $B_{i, k} : \mathcal{F}(k) \to \mathcal{F}(i)$ of the agent-target
interaction map $B$: $B_{i, k} \triangleq \mathcal{F}_{i \trianglelefteqslant ik}^\top
\mathcal{F}_{k \trianglelefteqslant ik}$ if agent $i \in V_q$ can sense target $k \in V_p$, and
$0$ otherwise. -/
noncomputable def targetInteractionBlock {Vq Vp : Type u}
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (i : Vq) (k : Vp) :
    F.VertexStalk (Sum.inr k) →ₗ[ℝ] F.VertexStalk (Sum.inl i) :=
  if G.Adj (Sum.inl i) (Sum.inr k) then
    (LinearMap.adjoint (F.res (Sum.inl i) s(Sum.inl i, Sum.inr k))).comp
      (F.res (Sum.inr k) s(Sum.inl i, Sum.inr k))
  else 0

theorem targetInteractionBlock_of_adj {Vq Vp : Type u}
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    {i : Vq} {k : Vp} (hik : G.Adj (Sum.inl i) (Sum.inr k)) :
    targetInteractionBlock G F i k =
      (LinearMap.adjoint (F.res (Sum.inl i) s(Sum.inl i, Sum.inr k))).comp
        (F.res (Sum.inr k) s(Sum.inl i, Sum.inr k)) := by
  simp [targetInteractionBlock, hik]

theorem targetInteractionBlock_of_not_adj {Vq Vp : Type u}
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    {i : Vq} {k : Vp} (hik : ¬ G.Adj (Sum.inl i) (Sum.inr k)) :
    targetInteractionBlock G F i k = 0 := by
  simp [targetInteractionBlock, hik]

/-- The **agent-target interaction map**
$B : C^0(G_p; \mathcal{F}) \to C^0(G_q; \mathcal{F})$ with blocks $B_{i, k}$. -/
noncomputable def targetInteractionMap {Vq Vp : Type u} [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    C0 (targetSubsheaf F) →ₗ[ℝ] C0 (agentSubsheaf F) where
  toFun p := WithLp.toLp 2 fun i : Vq ↦
    ∑ k ∈ adjTargets G i, targetInteractionBlock G F i k (WithLp.ofLp p k)
  map_add' p₁ p₂ := by
    refine PiLp.ext fun i ↦ ?_
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add, sum_add_distrib]
  map_smul' c p := by
    refine PiLp.ext fun i ↦ ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, RingHom.id_apply, ← smul_sum]

@[simp]
theorem targetInteractionMap_apply {Vq Vp : Type u} [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (p : C0 (targetSubsheaf F)) (i : Vq) :
    WithLp.ofLp (targetInteractionMap G F p) i =
      ∑ k ∈ adjTargets G i, targetInteractionBlock G F i k (WithLp.ofLp p k) := rfl

theorem targetInteractionMap_apply_eq_sum_res {Vq Vp : Type u} [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (p : C0 (targetSubsheaf F)) (i : Vq) :
    WithLp.ofLp (targetInteractionMap G F p) i =
      ∑ k ∈ adjTargets G i,
        LinearMap.adjoint (F.res (Sum.inl i) s(Sum.inl i, Sum.inr k))
          (F.res (Sum.inr k) s(Sum.inl i, Sum.inr k) (WithLp.ofLp p k)) := by
  rw [targetInteractionMap_apply]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [targetInteractionBlock_of_adj G F ((mem_adjTargets G i k).mp hk), LinearMap.comp_apply]

/-- Block-matrix sum formula $(B \mathbf{p})_i = \sum_{k \in V_p} B_{i, k} p_k$. -/
theorem targetInteractionMap_apply_eq_sum_univ {Vq Vp : Type u} [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (p : C0 (targetSubsheaf F)) (i : Vq) :
    WithLp.ofLp (targetInteractionMap G F p) i =
      ∑ k : Vp, targetInteractionBlock G F i k (WithLp.ofLp p k) := by
  rw [targetInteractionMap_apply, ← sum_subset (subset_univ (adjTargets G i))]
  intro k _ hk
  rw [targetInteractionBlock_of_not_adj G F (by simpa using hk), LinearMap.zero_apply]

/-- The **total agent interaction map**
$\mathcal{H} \triangleq L_{\mathcal{Q}} + D : C^0(G_q; \mathcal{F}) \to C^0(G_q; \mathcal{F})$. -/
noncomputable def totalAgentInteractionMap {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    C0 (agentSubsheaf F) →ₗ[ℝ] C0 (agentSubsheaf F) :=
  agentSheafLaplacian G F + targetDegreeMap G F

theorem totalAgentInteractionMap_def {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    totalAgentInteractionMap G F = agentSheafLaplacian G F + targetDegreeMap G F := rfl

/-- Node-wise operator decomposition of $\eta_i$ (Section IV, display equation before Eq. (5)):
$$\eta_i = (L_{\mathcal{Q}} \mathbf{q})_i + (D \mathbf{q})_i - \sum_{k \in T_i} B_{i, k} p_k.$$ -/
theorem disagreementNode_eq_operators {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) (i : Vq) :
    disagreementNode G F q p i =
      WithLp.ofLp (agentSheafLaplacian G F q) i +
        WithLp.ofLp (targetDegreeMap G F q) i -
        ∑ k ∈ adjTargets G i, targetInteractionBlock G F i k (WithLp.ofLp p k) := by
  rw [disagreementNode_eq, agentSheafLaplacian_apply, targetDegreeMap_apply,
    ← targetInteractionMap_apply, targetInteractionMap_apply_eq_sum_res]

/-- The ensemble disagreement vector
$\eta \triangleq [\eta_i]_{i \in V_q} \in C^0(G_q; \mathcal{F})$. -/
noncomputable def disagreementEnsemble {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) :
    C0 (agentSubsheaf F) :=
  projAgentC0 F (sheafLaplacian G F (stackC0 F q p))

@[simp]
theorem disagreementEnsemble_apply {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) (i : Vq) :
    WithLp.ofLp (disagreementEnsemble G F q p) i = disagreementNode G F q p i := rfl

/-- **Equation (5) (`\label{eta1}`, Ensemble Disagreement Representation)**:
$$\eta = (L_{\mathcal{Q}} + D) \mathbf{q} - B \mathbf{p} =
\mathcal{H} \mathbf{q} - B \mathbf{p}.$$ -/
theorem disagreementEnsemble_eq {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) :
    disagreementEnsemble G F q p =
      totalAgentInteractionMap G F q - targetInteractionMap G F p := by
  refine PiLp.ext fun i ↦ ?_
  rw [disagreementEnsemble_apply, disagreementNode_eq_operators,
    totalAgentInteractionMap_def, LinearMap.add_apply, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_add, Pi.add_apply, targetInteractionMap_apply]

/-- Block decomposition of $L_{\mathcal{F}}$ on $V_q \times V_q$ (proof of Lemma 1):
$L_{\mathcal{F}}[V_q, V_q] \mathbf{q} = \mathcal{H} \mathbf{q}$. -/
theorem projAgentC0_sheafLaplacian_stackC0_zero {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) :
    projAgentC0 F (sheafLaplacian G F (stackC0 F q 0)) =
      totalAgentInteractionMap G F q := by
  change disagreementEnsemble G F q 0 = totalAgentInteractionMap G F q
  rw [disagreementEnsemble_eq, map_zero, sub_zero]

/-- Block decomposition of $L_{\mathcal{F}}$ on $V_q \times V_p$ (proof of Lemma 1):
$L_{\mathcal{F}}[V_q, V_p] \mathbf{p} = -B \mathbf{p}$. -/
theorem projAgentC0_sheafLaplacian_zero_stackC0 {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (p : C0 (targetSubsheaf F)) :
    projAgentC0 F (sheafLaplacian G F (stackC0 F 0 p)) =
      -targetInteractionMap G F p := by
  change disagreementEnsemble G F 0 p = -targetInteractionMap G F p
  rw [disagreementEnsemble_eq, map_zero, zero_sub]

/-- **Lemma 1 (`\label{lem:eta0_harmonic}`)**: If $\eta = 0$, then
$[\mathbf{q}^\top, \mathbf{p}^\top]^\top$ is a harmonic extension of $\mathbf{p}$ to $G$. -/
theorem isHarmonicExtension_of_disagreementEnsemble_eq_zero {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F))
    (hη : disagreementEnsemble G F q p = 0) :
    IsHarmonicExtension G F (targetVertexSet Vq Vp) (targetToC0Sub F p) (stackC0 F q p) := by
  rw [isHarmonicExtension_stackC0_iff]
  intro i
  exact congrFun (congrArg WithLp.ofLp hη) i

/-- Full equivalence form of **Lemma 1** and **Equation (6) (`\label{eq:harmonic_equation}`)**:
$\eta = 0 \iff \mathcal{H} \mathbf{q} = B \mathbf{p} \iff
[\mathbf{q}^\top, \mathbf{p}^\top]^\top$ is a harmonic extension of $\mathbf{p}$ to $G$. -/
theorem disagreementEnsemble_eq_zero_iff_isHarmonicExtension {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) :
    disagreementEnsemble G F q p = 0 ↔
      IsHarmonicExtension G F (targetVertexSet Vq Vp) (targetToC0Sub F p) (stackC0 F q p) := by
  rw [isHarmonicExtension_stackC0_iff]
  constructor
  · exact fun h i ↦ congrFun (congrArg WithLp.ofLp h) i
  · intro h
    refine PiLp.ext fun i ↦ h i

theorem totalAgentInteractionMap_eq_targetInteractionMap_iff_isHarmonicExtension
    {Vq Vp : Type u} [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp))
    [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) :
    totalAgentInteractionMap G F q = targetInteractionMap G F p ↔
      IsHarmonicExtension G F (targetVertexSet Vq Vp) (targetToC0Sub F p) (stackC0 F q p) := by
  rw [← sub_eq_zero, ← disagreementEnsemble_eq,
    disagreementEnsemble_eq_zero_iff_isHarmonicExtension]

/-! ### 3. Assumption 6 and Lemma 2: Invertibility and Positive Definiteness of $\mathcal{H}$ -/

/-- **Assumption 6 (`\label{as:relative_cohom}`)**: The relative cohomology of $G$ with respect to
$G_p$ is trivial:
$$H^0(G, G_p; \mathcal{F}) = 0.$$ -/
def Assumption6_TrivialRelativeCohomology {Vq Vp : Type u}
    (G : SimpleGraph (Vq ⊕ Vp)) (F : CellularSheaf (Vq ⊕ Vp)) : Prop :=
  relativeH0 G F (targetVertexSet Vq Vp) = ⊥

/-- The agent-target generalized degree map $D$ satisfies
$\langle \mathbf{y}, D \mathbf{q} \rangle = \sum_{i \in V_q} \sum_{k \in T_i}
\langle \mathcal{F}_{i \trianglelefteqslant ik} y_i,
\mathcal{F}_{i \trianglelefteqslant ik} q_i \rangle$. -/
theorem inner_targetDegreeMap {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (y q : C0 (agentSubsheaf F)) :
    ⟪y, targetDegreeMap G F q⟫ =
      ∑ i : Vq, ∑ k ∈ adjTargets G i,
        ⟪F.res (Sum.inl i) s(Sum.inl i, Sum.inr k) (WithLp.ofLp y i),
          F.res (Sum.inl i) s(Sum.inl i, Sum.inr k) (WithLp.ofLp q i)⟫ := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [targetDegreeMap_apply, inner_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.adjoint_inner_right]

/-- The agent-target generalized degree map $D$ is self-adjoint (symmetric). -/
theorem isSymmetric_targetDegreeMap {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    (targetDegreeMap G F).IsSymmetric := by
  intro y q
  rw [real_inner_comm, inner_targetDegreeMap, inner_targetDegreeMap]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ real_inner_comm _ _

/-- The agent-target generalized degree map $D$ is positive semi-definite:
$\langle \mathbf{q}, D \mathbf{q} \rangle = \sum_{i \in V_q} \sum_{k \in T_i}
\|\mathcal{F}_{i \trianglelefteqslant ik} q_i\|^2 \ge 0$. -/
theorem inner_targetDegreeMap_self_eq_sum_norm_sq {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) :
    ⟪q, targetDegreeMap G F q⟫ =
      ∑ i : Vq, ∑ k ∈ adjTargets G i,
        ‖F.res (Sum.inl i) s(Sum.inl i, Sum.inr k) (WithLp.ofLp q i)‖ ^ 2 := by
  rw [inner_targetDegreeMap]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ real_inner_self_eq_norm_sq _

theorem inner_targetDegreeMap_self_nonneg {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) :
    0 ≤ ⟪q, targetDegreeMap G F q⟫ := by
  rw [inner_targetDegreeMap_self_eq_sum_norm_sq]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The total agent interaction map $\mathcal{H} = L_{\mathcal{Q}} + D$ is self-adjoint
(symmetric). -/
theorem isSymmetric_totalAgentInteractionMap {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    (totalAgentInteractionMap G F).IsSymmetric :=
  (isSymmetric_sheafLaplacian (agentGraph G) (agentSubsheaf F)).add
    (isSymmetric_targetDegreeMap G F)

@[simp]
theorem adjoint_totalAgentInteractionMap {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp)) :
    LinearMap.adjoint (totalAgentInteractionMap G F) = totalAgentInteractionMap G F := by
  refine LinearMap.ext fun q ↦ ext_inner_left ℝ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_right, isSymmetric_totalAgentInteractionMap G F y q,
    real_inner_comm]

/-- The total agent interaction map $\mathcal{H} = L_{\mathcal{Q}} + D$ is positive semi-definite
as the sum of positive semi-definite operators $L_{\mathcal{Q}}$ and $D$. -/
theorem inner_totalAgentInteractionMap_self_nonneg {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) :
    0 ≤ ⟪q, totalAgentInteractionMap G F q⟫ := by
  rw [totalAgentInteractionMap_def, LinearMap.add_apply, inner_add_right]
  exact add_nonneg (inner_sheafLaplacian_self_nonneg (agentGraph G) (agentSubsheaf F) q)
    (inner_targetDegreeMap_self_nonneg G F q)

/-- Exact coboundary energy identity for $\mathcal{H}$:
$$\langle \mathbf{q}, \mathcal{H} \mathbf{q} \rangle =
\left\langle \begin{bmatrix} \mathbf{q} \\ 0 \end{bmatrix},
L_{\mathcal{F}} \begin{bmatrix} \mathbf{q} \\ 0 \end{bmatrix} \right\rangle =
\left\|\delta_{\mathcal{F}} \begin{bmatrix} \mathbf{q} \\ 0 \end{bmatrix}\right\|^2.$$ -/
theorem inner_totalAgentInteractionMap_self_eq_norm_coboundary_sq {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (q : C0 (agentSubsheaf F)) :
    ⟪q, totalAgentInteractionMap G F q⟫ = ‖coboundary G F (stackC0 F q 0)‖ ^ 2 := by
  rw [← inner_sheafLaplacian_self_eq_norm_sq, ← projAgentC0_sheafLaplacian_stackC0_zero]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  have hinr :
      (∑ k : Vp,
        ⟪WithLp.ofLp (stackC0 F q 0) (Sum.inr k),
          WithLp.ofLp (sheafLaplacian G F (stackC0 F q 0)) (Sum.inr k)⟫) = 0 := by
    refine sum_eq_zero fun k _ ↦ ?_
    change ⟪(0 : F.VertexStalk (Sum.inr k)),
      WithLp.ofLp (sheafLaplacian G F (stackC0 F q 0)) (Sum.inr k)⟫ = 0
    exact inner_zero_left _
  rw [hinr, add_zero]
  rfl

/-- Characterization of $\ker \mathcal{H}$: $\mathcal{H} \mathbf{q} = 0$ if and only if
$[\mathbf{q}^\top, 0^\top]^\top$ is a global section of $\mathcal{F}$ (i.e., belongs to the
relative cohomology $H^0(G, G_p; \mathcal{F})$). -/
theorem mem_ker_totalAgentInteractionMap_iff_isGlobalSection {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (q : C0 (agentSubsheaf F)) :
    q ∈ LinearMap.ker (totalAgentInteractionMap G F) ↔
      IsGlobalSection G F (stackC0 F q 0) := by
  rw [LinearMap.mem_ker, ← mem_globalSectionSubmodule_iff, ← H0_eq_globalSectionSubmodule,
    H0_def, LinearMap.mem_ker]
  constructor
  · intro hq
    have h0 : ‖coboundary G F (stackC0 F q 0)‖ ^ 2 = 0 := by
      rw [← inner_totalAgentInteractionMap_self_eq_norm_coboundary_sq, hq, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro hcob
    have hker : stackC0 F q 0 ∈ LinearMap.ker (sheafLaplacian G F) := by
      rw [← ker_coboundary_eq_ker_sheafLaplacian]
      exact hcob
    rw [← projAgentC0_sheafLaplacian_stackC0_zero, LinearMap.mem_ker.mp hker, map_zero]

/-- **Lemma 2**: Under **Assumption 6 (`\label{as:relative_cohom}`)**, the total agent interaction
operator $\mathcal{H} : C^0(G_q; \mathcal{F}) \to C^0(G_q; \mathcal{F})$ is invertible (bijective)
and strictly positive definite ($\langle \mathbf{q}, \mathcal{H} \mathbf{q} \rangle > 0$ for all
$\mathbf{q} \neq 0$). -/
theorem totalAgentInteractionMap_bijective_and_posDef {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F) :
    Function.Bijective (totalAgentInteractionMap G F) ∧
      ∀ q : C0 (agentSubsheaf F), q ≠ 0 → 0 < ⟪q, totalAgentInteractionMap G F q⟫ := by
  have hker : LinearMap.ker (totalAgentInteractionMap G F) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    rw [mem_ker_totalAgentInteractionMap_iff_isGlobalSection] at hq
    exact (relativeH0_targetVertexSet_eq_bot_iff G F).mp hA6 q hq
  have hinj : Function.Injective (totalAgentInteractionMap G F) :=
    LinearMap.ker_eq_bot.mp hker
  have hbij : Function.Bijective (totalAgentInteractionMap G F) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨hbij, fun q hq_ne ↦ ?_⟩
  refine lt_of_le_of_ne (inner_totalAgentInteractionMap_self_nonneg G F q) fun h0 ↦ hq_ne ?_
  have hcob0 : coboundary G F (stackC0 F q 0) = 0 := by
    rw [inner_totalAgentInteractionMap_self_eq_norm_coboundary_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0.symm)
  have hq_ker : q ∈ LinearMap.ker (totalAgentInteractionMap G F) := by
    rw [mem_ker_totalAgentInteractionMap_iff_isGlobalSection, ← mem_globalSectionSubmodule_iff,
      ← H0_eq_globalSectionSubmodule]
    exact hcob0
  rwa [hker, Submodule.mem_bot] at hq_ker

/-- The invertible linear equivalence
$\mathcal{H} : C^0(G_q; \mathcal{F}) \simeqₗ[ℝ] C^0(G_q; \mathcal{F})$ guaranteed by **Lemma 2**
under **Assumption 6**. -/
noncomputable def totalAgentInteractionEquiv {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F) :
    C0 (agentSubsheaf F) ≃ₗ[ℝ] C0 (agentSubsheaf F) :=
  LinearEquiv.ofBijective (totalAgentInteractionMap G F)
    (totalAgentInteractionMap_bijective_and_posDef G F hA6).1

@[simp]
theorem totalAgentInteractionEquiv_apply {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (q : C0 (agentSubsheaf F)) :
    totalAgentInteractionEquiv G F hA6 q = totalAgentInteractionMap G F q := rfl

@[simp]
theorem totalAgentInteractionMap_symm_apply {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (y : C0 (agentSubsheaf F)) :
    totalAgentInteractionMap G F ((totalAgentInteractionEquiv G F hA6).symm y) = y :=
  (totalAgentInteractionEquiv G F hA6).apply_symm_apply y

@[simp]
theorem totalAgentInteractionEquiv_symm_apply_apply {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (q : C0 (agentSubsheaf F)) :
    (totalAgentInteractionEquiv G F hA6).symm (totalAgentInteractionMap G F q) = q :=
  (totalAgentInteractionEquiv G F hA6).symm_apply_apply q

/-! ### 4. Remark 4: Positive and Failing Heterogeneous USV–UAV Relative Cohomology -/

/-- Bipartite single-edge graph on `Fin 1 ⊕ Fin 1` connecting controllable agent `Sum.inl 0` and
target agent `Sum.inr 0`. -/
def oneAgentOneTargetGraph : SimpleGraph (Fin 1 ⊕ Fin 1) where
  Adj u v := (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨by
    rintro _ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inl_ne_inr (h2.symm.trans h1)⟩

instance instDecidableRelOneAgentOneTargetGraphAdj :
    DecidableRel oneAgentOneTargetGraph.Adj := fun u v ↦ by
  dsimp [oneAgentOneTargetGraph]
  infer_instance

@[simp]
theorem oneAgentOneTargetGraph_adj (u v : Fin 1 ⊕ Fin 1) :
    oneAgentOneTargetGraph.Adj u v ↔
      (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl 0) := Iff.rfl

/-- Stalk dimension assignment for a 2D USV controllable agent (`Sum.inl 0`) tracking a 3D UAV
target (`Sum.inr 0`). -/
abbrev usvTracksUavDim : Fin 1 ⊕ Fin 1 → ℕ
  | Sum.inl _ => 2
  | Sum.inr _ => 3

/-- **Remark 4 (Positive Heterogeneous Case — USV Tracking Aerial UAV)**:
Controllable agent `Sum.inl 0` is a surface vehicle (USV) in $\mathbb{R}^2$, target `Sum.inr 0` is
an aerial vehicle (UAV) in $\mathbb{R}^3$, and the edge stalk is $\mathbb{R}^2$ with restriction
maps $\mathcal{F}_{i \trianglelefteqslant ij} = I_2$ and
$\mathcal{F}_{j \trianglelefteqslant ij} = P$ (`planarProjMap`) from Example 4. -/
noncomputable abbrev usvTracksUavSheaf : CellularSheaf (Fin 1 ⊕ Fin 1) :=
  euclideanSheaf usvTracksUavDim (fun _ ↦ 2) fun v _ ↦
    match v with
    | Sum.inl _ => LinearMap.id
    | Sum.inr _ => planarProjMap

@[simp]
theorem usvTracksUavSheaf_res_inl (i : Fin 1) (e : Sym2 (Fin 1 ⊕ Fin 1)) :
    usvTracksUavSheaf.res (Sum.inl i) e = LinearMap.id := rfl

@[simp]
theorem usvTracksUavSheaf_res_inr (k : Fin 1) (e : Sym2 (Fin 1 ⊕ Fin 1)) :
    usvTracksUavSheaf.res (Sum.inr k) e = planarProjMap := rfl

/-- **Remark 4 (Part 1)**: When a surface agent (USV in $\mathbb{R}^2$) tracks an aerial target
(UAV in $\mathbb{R}^3$) via the projection sheaf of Example 4, the relative cohomology vanishes:
$H^0(G, G_p; \mathcal{F}) = 0$ (**Assumption 6** holds). -/
theorem assumption6_usvTracksUav :
    Assumption6_TrivialRelativeCohomology oneAgentOneTargetGraph usvTracksUavSheaf := by
  rw [Assumption6_TrivialRelativeCohomology, relativeH0_targetVertexSet_eq_bot_iff]
  intro q hq
  have hadj : oneAgentOneTargetGraph.Adj (Sum.inl 0) (Sum.inr 0) := Or.inl ⟨rfl, rfl⟩
  have hsec : WithLp.ofLp q 0 = planarProjMap (0 : EuclideanSpace ℝ (Fin 3)) :=
    hq (Sum.inl 0) (Sum.inr 0) hadj
  rw [map_zero] at hsec
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  exact hsec

/-- Stalk dimension assignment for a 3D UAV controllable agent (`Sum.inl 0`) tracking a 2D USV
target (`Sum.inr 0`). -/
abbrev uavTracksUsvDim : Fin 1 ⊕ Fin 1 → ℕ
  | Sum.inl _ => 3
  | Sum.inr _ => 2

/-- **Remark 4 (Failing Heterogeneous Case — Aerial UAV Tracking Grounded USV)**:
Controllable agent `Sum.inl 0` is an aerial vehicle (UAV) in $\mathbb{R}^3$, target `Sum.inr 0` is
a surface vehicle (USV) in $\mathbb{R}^2$, and the edge stalk is $\mathbb{R}^2$ with restriction
maps $\mathcal{F}_{i \trianglelefteqslant ij} = P$ (`planarProjMap`) and
$\mathcal{F}_{j \trianglelefteqslant ij} = I_2$ from Example 4. -/
noncomputable def uavTracksUsvSheaf : CellularSheaf (Fin 1 ⊕ Fin 1) :=
  euclideanSheaf uavTracksUsvDim (fun _ ↦ 2) fun v _ ↦
    match v with
    | Sum.inl _ => planarProjMap
    | Sum.inr _ => LinearMap.id

/-- Extract the 3D UAV state at `Sum.inl 0` from a relative 0-cochain in
$C^0(G, G_p; \text{uavTracksUsvSheaf})$. -/
def uavRelativeState
    (q : relativeC0 uavTracksUsvSheaf (targetVertexSet (Fin 1) (Fin 1))) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.ofLp q ⟨Sum.inl 0, mem_targetVertexSet_inl 0⟩

/-- **Remark 4 (Part 2 — Unconstrained $z$-Axis)**: In the UAV-tracking-USV configuration, a
relative 0-cochain $q \in C^0(G, G_p; \mathcal{F})$ belongs to $H^0(G, G_p; \mathcal{F})$ if and
only if its planar coordinates $(x, y)$ vanish while its height ($z$-coordinate) is unconstrained:
$q = (0, 0, z)$ for $z \in \mathbb{R}$. -/
theorem mem_relativeH0_uavTracksUsv_iff
    (q : relativeC0 uavTracksUsvSheaf (targetVertexSet (Fin 1) (Fin 1))) :
    q ∈ relativeH0 oneAgentOneTargetGraph uavTracksUsvSheaf (targetVertexSet (Fin 1) (Fin 1)) ↔
      WithLp.ofLp (uavRelativeState q) 0 = 0 ∧
      WithLp.ofLp (uavRelativeState q) 1 = 0 := by
  rw [mem_relativeH0_iff_isGlobalSection_extendZero, isGlobalSection_iff]
  constructor
  · intro h
    have hadj : oneAgentOneTargetGraph.Adj (Sum.inl 0) (Sum.inr 0) := Or.inl ⟨rfl, rfl⟩
    have hsec := h (Sum.inl 0) (Sum.inr 0) hadj
    rw [extendZeroFromCompl_apply_of_notMem _ _ _ (mem_targetVertexSet_inl 0),
      extendZeroFromCompl_apply_of_mem _ _ _ (mem_targetVertexSet_inr 0)] at hsec
    change planarProjMap (uavRelativeState q) = 0 at hsec
    exact ⟨congrFun (congrArg WithLp.ofLp hsec) 0, congrFun (congrArg WithLp.ofLp hsec) 1⟩
  · rintro ⟨hx0, hy0⟩ u v huv
    have hp : planarProjMap (uavRelativeState q) = 0 := by
      refine PiLp.ext fun k ↦ ?_
      fin_cases k
      · exact hx0
      · exact hy0
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [extendZeroFromCompl_apply_of_notMem _ _ _ (mem_targetVertexSet_inl 0),
        extendZeroFromCompl_apply_of_mem _ _ _ (mem_targetVertexSet_inr 0)]
      exact hp
    · rw [extendZeroFromCompl_apply_of_mem _ _ _ (mem_targetVertexSet_inr 0),
        extendZeroFromCompl_apply_of_notMem _ _ _ (mem_targetVertexSet_inl 0)]
      exact hp.symm

/-- **Remark 4 (Part 3 — Isomorphism $H^0(G, G_p; \mathcal{F}) \cong \mathbb{R}$ and Failure of
Assumption 6)**: When an aerial agent ($\mathbb{R}^3$) tracks a grounded USV target
($\mathbb{R}^2$), the relative cohomology is linearly isomorphic to $\mathbb{R}$ (spanned by the
unconstrained $z$-axis) and **Assumption 6** fails. -/
noncomputable def relativeH0EquivReal_uavTracksUsv :
    relativeH0 oneAgentOneTargetGraph uavTracksUsvSheaf
      (targetVertexSet (Fin 1) (Fin 1)) ≃ₗ[ℝ] ℝ where
  toFun q := WithLp.ofLp (uavRelativeState q.1) 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨WithLp.toLp 2 fun v ↦
    match v with
    | ⟨Sum.inl 0, _⟩ => (WithLp.toLp 2 ![0, 0, z] : EuclideanSpace ℝ (Fin 3))
    | ⟨Sum.inr k, hk⟩ => False.elim (hk (mem_targetVertexSet_inr k)),
    (mem_relativeH0_uavTracksUsv_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv q := by
    rcases q with ⟨q, hq⟩
    obtain ⟨hx0, hy0⟩ := (mem_relativeH0_uavTracksUsv_iff q).mp hq
    refine Subtype.ext (PiLp.ext fun ⟨v, hv⟩ ↦ ?_)
    cases v with
    | inl i =>
      fin_cases i
      refine PiLp.ext fun k ↦ ?_
      fin_cases k
      · exact hx0.symm
      · exact hy0.symm
      · rfl
    | inr k =>
      exact False.elim (hv (mem_targetVertexSet_inr k))
  right_inv _ := rfl

theorem not_assumption6_uavTracksUsv :
    ¬ Assumption6_TrivialRelativeCohomology oneAgentOneTargetGraph uavTracksUsvSheaf := by
  intro hbot
  let q₁ := relativeH0EquivReal_uavTracksUsv.symm (1 : ℝ)
  have h0 : q₁.1 = 0 := (Submodule.eq_bot_iff _).mp hbot q₁.1 q₁.2
  have h10 : (1 : ℝ) = 0 := by
    calc (1 : ℝ)
        = relativeH0EquivReal_uavTracksUsv q₁ :=
          (relativeH0EquivReal_uavTracksUsv.apply_symm_apply 1).symm
      _ = relativeH0EquivReal_uavTracksUsv 0 := by
          congr 1
          exact Subtype.ext h0
      _ = 0 := map_zero _
  exact one_ne_zero h10

/-! ### 5. Harmonic Target Extension $\mathbf{q}^*$, Tracking Error $\mathbf{e}$, Eq. (7)–(11) -/

/-- The linear operator
$\mathcal{H}^{-1} B : C^0(G_p; \mathcal{F}) \to C^0(G_q; \mathcal{F})$ mapping target configurations
$\mathbf{p}$ to their unique harmonic extension on the controllable agents. -/
noncomputable def harmonicTargetExtensionMap {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F) :
    C0 (targetSubsheaf F) →ₗ[ℝ] C0 (agentSubsheaf F) :=
  (totalAgentInteractionEquiv G F hA6).symm.toLinearMap.comp (targetInteractionMap G F)

/-- **Equation (7) (`\label{qStar}`, Harmonic Extension of Target Configuration)**:
$$\mathbf{q}^*(\mathbf{p}) \triangleq \mathcal{H}^{-1} B \mathbf{p} \in C^0(G_q; \mathcal{F}).$$ -/
noncomputable def harmonicTargetExtension {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (p : C0 (targetSubsheaf F)) : C0 (agentSubsheaf F) :=
  harmonicTargetExtensionMap G F hA6 p

theorem harmonicTargetExtension_def {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (p : C0 (targetSubsheaf F)) :
    harmonicTargetExtension G F hA6 p =
      (totalAgentInteractionEquiv G F hA6).symm (targetInteractionMap G F p) := rfl

theorem harmonicTargetExtension_eq_map {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (p : C0 (targetSubsheaf F)) :
    harmonicTargetExtension G F hA6 p = harmonicTargetExtensionMap G F hA6 p := rfl

@[simp]
theorem totalAgentInteractionMap_harmonicTargetExtension {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (p : C0 (targetSubsheaf F)) :
    totalAgentInteractionMap G F (harmonicTargetExtension G F hA6 p) =
      targetInteractionMap G F p :=
  totalAgentInteractionMap_symm_apply G F hA6 (targetInteractionMap G F p)

/-- For every target state $\mathbf{p} \in C^0(G_p; \mathcal{F})$,
$[(\mathbf{q}^*(\mathbf{p}))^\top, \mathbf{p}^\top]^\top$ is the unique harmonic extension of
$\mathbf{p}$ to $G$. -/
theorem isHarmonicExtension_harmonicTargetExtension {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (p : C0 (targetSubsheaf F)) :
    IsHarmonicExtension G F (targetVertexSet Vq Vp) (targetToC0Sub F p)
      (stackC0 F (harmonicTargetExtension G F hA6 p) p) := by
  rw [← totalAgentInteractionMap_eq_targetInteractionMap_iff_isHarmonicExtension]
  exact totalAgentInteractionMap_harmonicTargetExtension G F hA6 p

/-- **Equation (8) (`\label{trackingError}`, Tracking Error)**:
$$\mathbf{e} \triangleq \mathbf{q}^* - \mathbf{q} \in C^0(G_q; \mathcal{F}).$$ -/
noncomputable def trackingError {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) : C0 (agentSubsheaf F) :=
  harmonicTargetExtension G F hA6 p - q

theorem trackingError_def {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) :
    trackingError G F hA6 q p = harmonicTargetExtension G F hA6 p - q := rfl

/-- **Equation (9) (`\label{eq:eta_he}`, Disagreement in Terms of Tracking Error)**:
$$\eta = \mathcal{H}(\mathbf{q}^* - \mathbf{e}) - B \mathbf{p} =
\mathcal{H}(\mathcal{H}^{-1} B \mathbf{p} - \mathbf{e}) - B \mathbf{p} =
-\mathcal{H} \mathbf{e}.$$ -/
theorem disagreementEnsemble_eq_neg_totalAgentInteractionMap_error {Vq Vp : Type u}
    [Fintype Vq] [Fintype Vp] (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
    (F : CellularSheaf (Vq ⊕ Vp)) (hA6 : Assumption6_TrivialRelativeCohomology G F)
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) :
    disagreementEnsemble G F q p =
      -totalAgentInteractionMap G F (trackingError G F hA6 q p) := by
  rw [disagreementEnsemble_eq, trackingError_def, map_sub,
    totalAgentInteractionMap_harmonicTargetExtension, neg_sub]

/-- Canonical cellular sheaf on $V_q \sqcup V_p$ with vertex stalks equal to the system's Euclidean
state spaces $\mathcal{F}(v) = \mathbb{R}^{n_v}$. -/
noncomputable abbrev SystemCellularSheaf {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
    (sys : MultiAgentTrackingSystem Vq Vp) (m : Sym2 (Vq ⊕ Vp) → ℕ)
    (res : ∀ (v : Vq ⊕ Vp) (e : Sym2 (Vq ⊕ Vp)),
      EuclideanSpace ℝ (Fin (sys.n v)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m e))) :
    CellularSheaf (Vq ⊕ Vp) :=
  euclideanSheaf sys.n m res

section EnsembleDynamics

variable {Vq Vp : Type u} [Fintype Vq] [Fintype Vp]
  (sys : MultiAgentTrackingSystem Vq Vp)
  (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj]
  {m : Sym2 (Vq ⊕ Vp) → ℕ}
  {res : ∀ (v : Vq ⊕ Vp) (e : Sym2 (Vq ⊕ Vp)),
    EuclideanSpace ℝ (Fin (sys.n v)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m e))}

/-- Ensemble controllable-agent drift dynamics
$f_q : C^0(G_q; \mathcal{F}) \times \mathbb{R} \to C^0(G_q; \mathcal{F})$ defined by
$f_q(\mathbf{q}, t) \triangleq [f_i(q_i, t)]_{i \in V_q}$. -/
def ensembleAgentDrift
    (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) :
    C0 (agentSubsheaf (SystemCellularSheaf sys m res)) :=
  WithLp.toLp 2 fun i : Vq ↦ sys.f (Sum.inl i) (WithLp.ofLp q i) t

@[simp]
theorem ensembleAgentDrift_apply
    (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) (i : Vq) :
    WithLp.ofLp (ensembleAgentDrift sys q t) i = sys.f (Sum.inl i) (WithLp.ofLp q i) t := rfl

/-- Ensemble controllable-agent disturbance
$\omega_q : \mathbb{R} \to C^0(G_q; \mathcal{F})$ defined by
$\omega_q(t) \triangleq [\omega_i(t)]_{i \in V_q}$. -/
def ensembleAgentDisturbance (t : ℝ) :
    C0 (agentSubsheaf (SystemCellularSheaf sys m res)) :=
  WithLp.toLp 2 fun i : Vq ↦ sys.ω (Sum.inl i) t

@[simp]
theorem ensembleAgentDisturbance_apply (t : ℝ) (i : Vq) :
    WithLp.ofLp (ensembleAgentDisturbance (m := m) (res := res) sys t) i =
      sys.ω (Sum.inl i) t := rfl

/-- Ensemble target drift dynamics
$f_p : C^0(G_p; \mathcal{F}) \times \mathbb{R} \to C^0(G_p; \mathcal{F})$ defined by
$f_p(\mathbf{p}, t) \triangleq [f_k(p_k, t)]_{k \in V_p}$. -/
def ensembleTargetDrift
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) :
    C0 (targetSubsheaf (SystemCellularSheaf sys m res)) :=
  WithLp.toLp 2 fun k : Vp ↦ sys.f (Sum.inr k) (WithLp.ofLp p k) t

@[simp]
theorem ensembleTargetDrift_apply
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) (k : Vp) :
    WithLp.ofLp (ensembleTargetDrift sys p t) k = sys.f (Sum.inr k) (WithLp.ofLp p k) t := rfl

/-- Ensemble target disturbance
$\omega_p : \mathbb{R} \to C^0(G_p; \mathcal{F})$ defined by
$\omega_p(t) \triangleq [\omega_k(t)]_{k \in V_p}$. -/
def ensembleTargetDisturbance (t : ℝ) :
    C0 (targetSubsheaf (SystemCellularSheaf sys m res)) :=
  WithLp.toLp 2 fun k : Vp ↦ sys.ω (Sum.inr k) t

@[simp]
theorem ensembleTargetDisturbance_apply (t : ℝ) (k : Vp) :
    WithLp.ofLp (ensembleTargetDisturbance (m := m) (res := res) sys t) k =
      sys.ω (Sum.inr k) t := rfl

/-- The diagram-commutation discrepancy
$$f_B(\mathbf{p}, t) \triangleq \mathcal{H}^{-1} B f_p(\mathbf{p}, t) -
f_q(\mathcal{H}^{-1} B \mathbf{p}, t) \in C^0(G_q; \mathcal{F})$$
from **Assumption 7 (`\label{Bounded Difference}`)**, **Figure 1 (`\label{fig:assumption_fig}`)**,
and **Remark 5**. -/
noncomputable def dynamicsDiscrepancy
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) :
    C0 (agentSubsheaf (SystemCellularSheaf sys m res)) :=
  harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 (ensembleTargetDrift sys p t) -
    ensembleAgentDrift sys (harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 p) t

theorem dynamicsDiscrepancy_def
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) :
    dynamicsDiscrepancy sys G hA6 p t =
      harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6
        (ensembleTargetDrift sys p t) -
      ensembleAgentDrift sys
        (harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 p) t := rfl

/-- **Assumption 7 (`\label{Bounded Difference}`, Bounded Difference)**:
The mapping $(\mathbf{p}, t) \mapsto \mathcal{H}^{-1} B f_p(\mathbf{p}, t) -
f_q(\mathcal{H}^{-1} B \mathbf{p}, t)$ is uniformly bounded on
$C^0(G_p; \mathcal{F}) \times [t_0, \infty)$ by $\overline{f} \in \mathbb{R}_{\ge 0}$:
$$\|f_B(\mathbf{p}, t)\| \le \overline{f}.$$ -/
def Assumption7_BoundedDifference
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (fBar : ℝ) : Prop :=
  0 ≤ fBar ∧
    ∀ p : C0 (targetSubsheaf (SystemCellularSheaf sys m res)), ∀ t ≥ sys.t₀,
      ‖dynamicsDiscrepancy sys G hA6 p t‖ ≤ fBar

/-- The drift mismatch term
$$\tilde{f}(\mathbf{q}, \mathbf{p}, t) \triangleq f_q(\mathbf{q}^*, t) - f_q(\mathbf{q}, t) =
f_q(\mathbf{q}^*, t) - f_q(\mathbf{q}^* - \mathbf{e}, t) \in C^0(G_q; \mathcal{F})$$
in **Equation (11) (`\label{eq:error_dynamics}`)**. -/
noncomputable def driftMismatch
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (e : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) :
    C0 (agentSubsheaf (SystemCellularSheaf sys m res)) :=
  let qStar := harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 p
  ensembleAgentDrift sys qStar t - ensembleAgentDrift sys (qStar - e) t

theorem driftMismatch_def
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (e : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) :
    driftMismatch sys G hA6 e p t =
      ensembleAgentDrift sys (harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 p) t -
        ensembleAgentDrift sys
          (harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6 p - e) t := rfl

/-- The net disturbance term
$$\Delta(t) \triangleq \mathcal{H}^{-1} B \omega_p(t) - \omega_q(t) \in C^0(G_q; \mathcal{F})$$
in **Equation (11) (`\label{eq:error_dynamics}`)**. -/
noncomputable def netDisturbance
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (t : ℝ) : C0 (agentSubsheaf (SystemCellularSheaf sys m res)) :=
  harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6
    (ensembleTargetDisturbance sys t) -
    ensembleAgentDisturbance sys t

theorem netDisturbance_def
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (t : ℝ) :
    netDisturbance sys G hA6 t =
      harmonicTargetExtension G (SystemCellularSheaf sys m res) hA6
        (ensembleTargetDisturbance sys t) -
      ensembleAgentDisturbance sys t := rfl

/-- The space of ensemble control inputs $\bigoplus_{i \in V_q} \mathbb{R}^{s_i}$. -/
abbrev EnsembleControlSpace : Type u :=
  PiLp 2 fun i : Vq ↦ EuclideanSpace ℝ (Fin (sys.s i))

/-- Block-diagonal pseudoinverse operator
$\mathbf{g}^+(q, t) = \mathrm{blkdiag}\{g_1^+(q_1, t), \dots, g_N^+(q_N, t)\}$ mapping
$C^0(G_q; \mathcal{F}) \to \bigoplus_{i \in V_q} \mathbb{R}^{s_i}$. -/
noncomputable def blkDiagPinv
    (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ)
    (v : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) :
    EnsembleControlSpace sys :=
  WithLp.toLp 2 fun i : Vq ↦ matVecEuclidean (sys.gPinv i (WithLp.ofLp q i) t) (WithLp.ofLp v i)

@[simp]
theorem blkDiagPinv_apply
    (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ)
    (v : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) (i : Vq) :
    WithLp.ofLp (blkDiagPinv sys q t v) i =
      matVecEuclidean (sys.gPinv i (WithLp.ofLp q i) t) (WithLp.ofLp v i) := rfl

/-- Block-diagonal control effectiveness operator
$\mathbf{g}(q, t) = \mathrm{blkdiag}\{g_1(q_1, t), \dots, g_N(q_N, t)\}$ mapping
$\bigoplus_{i \in V_q} \mathbb{R}^{s_i} \to C^0(G_q; \mathcal{F})$. -/
def blkDiagG
    (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ)
    (u : EnsembleControlSpace sys) :
    C0 (agentSubsheaf (SystemCellularSheaf sys m res)) :=
  WithLp.toLp 2 fun i : Vq ↦ matVecEuclidean (sys.g i (WithLp.ofLp q i) t) (WithLp.ofLp u i)

@[simp]
theorem blkDiagG_apply
    (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ)
    (u : EnsembleControlSpace sys) (i : Vq) :
    WithLp.ofLp (blkDiagG sys q t u) i =
      matVecEuclidean (sys.g i (WithLp.ofLp q i) t) (WithLp.ofLp u i) := rfl

/-- **Equation (10) (`\label{ensembleController}`, Ensemble Control Law)**:
$$\mathbf{u} = k_1 \mathbf{g}^+ \mathcal{H} \mathbf{e}.$$ -/
noncomputable def ensembleControlInput
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) :
    EnsembleControlSpace sys :=
  k₁ • blkDiagPinv sys q t
    (totalAgentInteractionMap G (SystemCellularSheaf sys m res)
      (trackingError G (SystemCellularSheaf sys m res) hA6 q p))

theorem ensembleControlInput_def
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) :
    ensembleControlInput sys G hA6 k₁ q p t =
      k₁ • blkDiagPinv sys q t
        (totalAgentInteractionMap G (SystemCellularSheaf sys m res)
          (trackingError G (SystemCellularSheaf sys m res) hA6 q p)) := rfl

/-- Equivalence of the ensemble control input **Eq. (10)** and the node-wise decentralized control
inputs **Eq. (4)**: for every controllable agent $i \in V_q$,
$u_i = -k_1 g_i^+(q_i, t) \eta_i$. -/
theorem ensembleControlInput_apply_eq_decentralizedControlInput
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) (i : Vq) :
    WithLp.ofLp (ensembleControlInput sys G hA6 k₁ q p t) i =
      decentralizedControlInput sys k₁ i (WithLp.ofLp q i) t
        (disagreementNode G (SystemCellularSheaf sys m res) q p i) := by
  dsimp [ensembleControlInput, blkDiagPinv, decentralizedControlInput]
  rw [← disagreementEnsemble_apply,
    disagreementEnsemble_eq_neg_totalAgentInteractionMap_error G
      (SystemCellularSheaf sys m res) hA6 q p,
    WithLp.ofLp_neg, Pi.neg_apply,
    ← neg_one_smul ℝ
      (WithLp.ofLp
        (totalAgentInteractionMap G (SystemCellularSheaf sys m res)
          (trackingError G (SystemCellularSheaf sys m res) hA6 q p)) i),
    matVecEuclidean_smul, smul_smul, neg_mul, mul_neg, neg_neg, mul_one]

/-- Under **Assumption 2**, applying $\mathbf{g}(q, t)$ to the ensemble controller **Eq. (10)**
yields $\mathbf{g}(q, t) \mathbf{u} = k_1 \mathcal{H} \mathbf{e}$. -/
theorem blkDiagG_ensembleControlInput
    (hA2 : sys.Assumption2_ControlEffectiveness)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) {t : ℝ} (ht : sys.t₀ ≤ t) :
    blkDiagG sys q t (ensembleControlInput sys G hA6 k₁ q p t) =
      k₁ • totalAgentInteractionMap G (SystemCellularSheaf sys m res)
        (trackingError G (SystemCellularSheaf sys m res) hA6 q p) := by
  refine PiLp.ext fun i ↦ ?_
  dsimp [blkDiagG, ensembleControlInput, blkDiagPinv]
  rw [matVecEuclidean_smul, sys.g_matVecEuclidean_gPinv hA2 i (WithLp.ofLp q i) ht]

/-- The closed-loop error vector field $h(\mathbf{e}, t)$ from **Equations (11) & (13)
(`\label{eq:error_dynamics}`, `\label{eq:CLES}`)**:
$$h(\mathbf{e}, t) \triangleq -k_1 \mathcal{H} \mathbf{e} + f_B(\mathbf{p}(t), t) +
\tilde{f}(\mathbf{e}, \mathbf{p}(t), t) + \Delta(t).$$ -/
noncomputable def closedLoopErrorVectorField
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (t : ℝ) (e : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) :
    C0 (agentSubsheaf (SystemCellularSheaf sys m res)) :=
  -(k₁ • totalAgentInteractionMap G (SystemCellularSheaf sys m res) e) +
    dynamicsDiscrepancy sys G hA6 (p t) t +
    driftMismatch sys G hA6 e (p t) t +
    netDisturbance sys G hA6 t

theorem closedLoopErrorVectorField_def
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (t : ℝ) (e : C0 (agentSubsheaf (SystemCellularSheaf sys m res))) :
    closedLoopErrorVectorField sys G hA6 k₁ p t e =
      -(k₁ • totalAgentInteractionMap G (SystemCellularSheaf sys m res) e) +
        dynamicsDiscrepancy sys G hA6 (p t) t +
        driftMismatch sys G hA6 e (p t) t +
        netDisturbance sys G hA6 t := rfl

/-- Algebraic identity equating the difference of harmonically extended target velocity
$\mathcal{H}^{-1} B \dot{\mathbf{p}}(t)$ and closed-loop agent velocity $\dot{\mathbf{q}}(t)$ to
the closed-loop error vector field **Equation (11) (`\label{eq:error_dynamics}`)**:
$$\mathcal{H}^{-1} B (f_p(\mathbf{p}, t) + \omega_p(t)) -
(f_q(\mathbf{q}, t) + k_1 \mathcal{H} \mathbf{e} + \omega_q(t)) =
-k_1 \mathcal{H} \mathbf{e} + f_B + \tilde{f} + \Delta.$$ -/
theorem closedLoopError_algebraic_identity
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ) (q : C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : C0 (targetSubsheaf (SystemCellularSheaf sys m res))) (t : ℝ) :
    let F := SystemCellularSheaf sys m res
    let e := trackingError G F hA6 q p
    harmonicTargetExtension G F hA6
      (ensembleTargetDrift sys p t + ensembleTargetDisturbance sys t) -
      (ensembleAgentDrift sys q t + k₁ • totalAgentInteractionMap G F e +
        ensembleAgentDisturbance sys t) =
      -(k₁ • totalAgentInteractionMap G F e) +
        dynamicsDiscrepancy sys G hA6 p t +
        driftMismatch sys G hA6 e p t +
        netDisturbance sys G hA6 t := by
  intro F e
  have hq :
      harmonicTargetExtensionMap G (SystemCellularSheaf sys m res) hA6 p - e = q :=
    sub_sub_cancel _ _
  dsimp [F, harmonicTargetExtension, dynamicsDiscrepancy, driftMismatch, netDisturbance]
  rw [hq, map_add]
  abel

/-- **Equation (11) (`\label{eq:error_dynamics}`, Closed-Loop Error Dynamics Derivation)**:
If $\mathbf{q} : \mathbb{R} \to C^0(G_q; \mathcal{F})$ satisfies the ensemble controllable-agent
dynamics Eq. (1) under the decentralized control law Eq. (4)/(10) and **Assumption 2**, and
$\mathbf{p} : \mathbb{R} \to C^0(G_p; \mathcal{F})$ satisfies the ensemble target dynamics Eq. (2),
then the tracking error $\mathbf{e}(t) = \mathbf{q}^*(\mathbf{p}(t)) - \mathbf{q}(t)$ satisfies the
closed-loop error differential equation
$$\dot{\mathbf{e}}(t) = -k_1 \mathcal{H} \mathbf{e}(t) + f_B(\mathbf{p}(t), t) +
\tilde{f}(\mathbf{e}(t), \mathbf{p}(t), t) + \Delta(t)$$
for all $t \ge t_0$. -/
theorem hasDerivWithinAt_trackingError
    (hA2 : sys.Assumption2_ControlEffectiveness)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ)
    (q : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (hq : ∀ t ≥ sys.t₀,
      HasDerivWithinAt q
        (ensembleAgentDrift sys (q t) t +
          blkDiagG sys (q t) t (ensembleControlInput sys G hA6 k₁ (q t) (p t) t) +
          ensembleAgentDisturbance sys t)
        (Set.Ici sys.t₀) t)
    (hp : ∀ t ≥ sys.t₀,
      HasDerivWithinAt p
        (ensembleTargetDrift sys (p t) t + ensembleTargetDisturbance sys t)
        (Set.Ici sys.t₀) t) :
    ∀ t ≥ sys.t₀,
      HasDerivWithinAt
        (fun τ ↦ trackingError G (SystemCellularSheaf sys m res) hA6 (q τ) (p τ))
        (closedLoopErrorVectorField sys G hA6 k₁ p t
          (trackingError G (SystemCellularSheaf sys m res) hA6 (q t) (p t)))
        (Set.Ici sys.t₀) t := by
  intro t ht
  let F := SystemCellularSheaf sys m res
  let L : C0 (targetSubsheaf F) →L[ℝ] C0 (agentSubsheaf F) :=
    (harmonicTargetExtensionMap G F hA6).toContinuousLinearMap
  have hqStar_deriv :
      HasDerivWithinAt (fun τ ↦ harmonicTargetExtension G F hA6 (p τ))
        (harmonicTargetExtension G F hA6
          (ensembleTargetDrift sys (p t) t + ensembleTargetDisturbance sys t))
        (Set.Ici sys.t₀) t :=
    HasFDerivAt.comp_hasDerivWithinAt t L.hasFDerivAt (hp t ht)
  have hq_deriv := hq t ht
  rw [blkDiagG_ensembleControlInput sys G hA2 hA6 k₁ (q t) (p t) ht] at hq_deriv
  have herr :
      HasDerivWithinAt
        (fun τ ↦ trackingError G F hA6 (q τ) (p τ))
        (harmonicTargetExtension G F hA6
          (ensembleTargetDrift sys (p t) t + ensembleTargetDisturbance sys t) -
          (ensembleAgentDrift sys (q t) t +
            k₁ • totalAgentInteractionMap G F (trackingError G F hA6 (q t) (p t)) +
            ensembleAgentDisturbance sys t))
        (Set.Ici sys.t₀) t :=
    HasDerivWithinAt.sub hqStar_deriv hq_deriv
  rw [closedLoopError_algebraic_identity sys G hA6 k₁ (q t) (p t) t] at herr
  exact herr

/-- Componentwise agent dynamics **Eq. (1)** under the decentralized controller **Eq. (4)**
assemble directly into the ensemble controllable-agent differential equation on
$C^0(G_q; \mathcal{F})$. -/
theorem hasDerivWithinAt_ensembleAgent_of_satisfiesAgentDynamics
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ)
    (q : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (hq : ∀ i : Vq,
      sys.SatisfiesAgentDynamics i (fun τ ↦ WithLp.ofLp (q τ) i)
        (fun τ ↦ decentralizedControlInput sys k₁ i (WithLp.ofLp (q τ) i) τ
          (disagreementNode G (SystemCellularSheaf sys m res) (q τ) (p τ) i))) :
    ∀ t ≥ sys.t₀,
      HasDerivWithinAt q
        (ensembleAgentDrift sys (q t) t +
          blkDiagG sys (q t) t (ensembleControlInput sys G hA6 k₁ (q t) (p t) t) +
          ensembleAgentDisturbance sys t)
        (Set.Ici sys.t₀) t := by
  intro t ht
  let eEquiv := (PiLp.continuousLinearEquiv 2 ℝ
    (fun i : Vq ↦ EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))).symm
  let v : (i : Vq) → EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))) := fun i ↦
    sys.f (Sum.inl i) (WithLp.ofLp (q t) i) t +
      matVecEuclidean (sys.g i (WithLp.ofLp (q t) i) t)
        (WithLp.ofLp (ensembleControlInput sys G hA6 k₁ (q t) (p t) t) i) +
      sys.ω (Sum.inl i) t
  have hpi :
      HasFDerivWithinAt (fun τ i ↦ WithLp.ofLp (q τ) i)
        (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v i))
        (Set.Ici sys.t₀) t := by
    rw [hasFDerivWithinAt_pi]
    intro i
    have hi := hq i t ht
    rw [MultiAgentTrackingSystem.agentVelocity_def] at hi
    dsimp only at hi
    rw [← ensembleControlInput_apply_eq_decentralizedControlInput sys G hA6 k₁ (q t) (p t) t i]
      at hi
    exact hi.hasFDerivWithinAt
  have hcomp :=
    (eEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt t hpi).hasDerivWithinAt
  refine hcomp.congr_deriv ?_
  refine PiLp.ext fun i ↦ ?_
  simp [eEquiv, v]

/-- Componentwise target dynamics **Eq. (2)** assemble directly into the ensemble target
differential equation on $C^0(G_p; \mathcal{F})$. -/
theorem hasDerivWithinAt_ensembleTarget_of_satisfiesTargetDynamics
    (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (hp : ∀ k : Vp, sys.SatisfiesTargetDynamics k (fun τ ↦ WithLp.ofLp (p τ) k)) :
    ∀ t ≥ sys.t₀,
      HasDerivWithinAt p
        (ensembleTargetDrift sys (p t) t + ensembleTargetDisturbance sys t)
        (Set.Ici sys.t₀) t := by
  intro t ht
  let eEquiv := (PiLp.continuousLinearEquiv 2 ℝ
    (fun k : Vp ↦ EuclideanSpace ℝ (Fin (sys.n (Sum.inr k))))).symm
  let v : (k : Vp) → EuclideanSpace ℝ (Fin (sys.n (Sum.inr k))) := fun k ↦
    sys.f (Sum.inr k) (WithLp.ofLp (p t) k) t + sys.ω (Sum.inr k) t
  have hpi :
      HasFDerivWithinAt (fun τ k ↦ WithLp.ofLp (p τ) k)
        (ContinuousLinearMap.pi fun k ↦
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v k))
        (Set.Ici sys.t₀) t := by
    rw [hasFDerivWithinAt_pi]
    intro k
    exact (hp k t ht).hasFDerivWithinAt
  have hcomp :=
    (eEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt t hpi).hasDerivWithinAt
  refine hcomp.congr_deriv ?_
  refine PiLp.ext fun k ↦ ?_
  simp [eEquiv, v]

/-- **Equation (11) from Componentwise Eqs. (1), (2), and (4)**: Directly from agent dynamics
`SatisfiesAgentDynamics` under decentralized control `decentralizedControlInput` and target
dynamics `SatisfiesTargetDynamics`, the tracking error $\mathbf{e}(t) = \mathbf{q}^*(\mathbf{p}(t))
- \mathbf{q}(t)$ satisfies Eq. (11) for all $t \ge t_0$. -/
theorem hasDerivWithinAt_trackingError_of_satisfiesDynamics
    (hA2 : sys.Assumption2_ControlEffectiveness)
    (hA6 : Assumption6_TrivialRelativeCohomology G (SystemCellularSheaf sys m res))
    (k₁ : ℝ)
    (q : ℝ → C0 (agentSubsheaf (SystemCellularSheaf sys m res)))
    (p : ℝ → C0 (targetSubsheaf (SystemCellularSheaf sys m res)))
    (hq : ∀ i : Vq,
      sys.SatisfiesAgentDynamics i (fun τ ↦ WithLp.ofLp (q τ) i)
        (fun τ ↦ decentralizedControlInput sys k₁ i (WithLp.ofLp (q τ) i) τ
          (disagreementNode G (SystemCellularSheaf sys m res) (q τ) (p τ) i)))
    (hp : ∀ k : Vp, sys.SatisfiesTargetDynamics k (fun τ ↦ WithLp.ofLp (p τ) k)) :
    ∀ t ≥ sys.t₀,
      HasDerivWithinAt
        (fun τ ↦ trackingError G (SystemCellularSheaf sys m res) hA6 (q τ) (p τ))
        (closedLoopErrorVectorField sys G hA6 k₁ p t
          (trackingError G (SystemCellularSheaf sys m res) hA6 (q t) (p t)))
        (Set.Ici sys.t₀) t :=
  hasDerivWithinAt_trackingError sys G hA2 hA6 k₁ q p
    (hasDerivWithinAt_ensembleAgent_of_satisfiesAgentDynamics sys G hA6 k₁ q p hq)
    (hasDerivWithinAt_ensembleTarget_of_satisfiesTargetDynamics sys p hp)

end EnsembleDynamics

/-- Bipartite star graph on `Fin 1 ⊕ Fin M` connecting one controllable surface agent (`Sum.inl 0`)
to $M$ aerial target agents (`Sum.inr k`). -/
def oneAgentMultiTargetGraph (M : ℕ) : SimpleGraph (Fin 1 ⊕ Fin M) where
  Adj u v := (∃ k : Fin M, u = Sum.inl 0 ∧ v = Sum.inr k) ∨
    (∃ k : Fin M, u = Sum.inr k ∧ v = Sum.inl 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨k, h1, h2⟩ ↦ Or.inr ⟨k, h2, h1⟩)
    (fun ⟨k, h1, h2⟩ ↦ Or.inl ⟨k, h2, h1⟩)⟩
  loopless := ⟨by
    rintro _ (⟨k, h1, h2⟩ | ⟨k, h1, h2⟩)
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inl_ne_inr (h2.symm.trans h1)⟩

instance instDecidableRelOneAgentMultiTargetGraphAdj (M : ℕ) :
    DecidableRel (oneAgentMultiTargetGraph M).Adj := fun u v ↦ by
  dsimp [oneAgentMultiTargetGraph]
  infer_instance

/-- Stalk dimension assignment for a 2D USV tracking $M$ 3D UAV targets. -/
abbrev usvTracksMultiUavDim (M : ℕ) : Fin 1 ⊕ Fin M → ℕ
  | Sum.inl _ => 2
  | Sum.inr _ => 3

/-- Cellular sheaf of Example 4 / Remark 4 for 1 USV in $\mathbb{R}^2$ tracking $M$ UAVs in
$\mathbb{R}^3$. -/
noncomputable abbrev usvTracksMultiUavSheaf (M : ℕ) : CellularSheaf (Fin 1 ⊕ Fin M) :=
  euclideanSheaf (usvTracksMultiUavDim M) (fun _ ↦ 2) fun v _ ↦
    match v with
    | Sum.inl _ => LinearMap.id
    | Sum.inr _ => planarProjMap

/-- **Remark 4 (Multi-Target USV Centroid Tracking)**: When a 2D USV tracks $M \ge 1$ aerial UAV
targets via the projection sheaf of Example 4, Assumption 6 holds ($H^0(G, G_p; \mathcal{F}) = 0$)
and the unique harmonic extension $\mathbf{q}^*(\mathbf{p}) = \mathcal{H}^{-1} B \mathbf{p}$ is
the centroid of the planar projections of the target states:
$$q_0^* = \frac{1}{M} \sum_{k = 1}^{M} P p_k.$$ -/
theorem assumption6_and_centroid_usvTracksMultiUav {M : ℕ} (hM : 0 < M) :
    ∃ hA6 : Assumption6_TrivialRelativeCohomology
        (oneAgentMultiTargetGraph M) (usvTracksMultiUavSheaf M),
      ∀ p : C0 (targetSubsheaf (usvTracksMultiUavSheaf M)),
        WithLp.ofLp
          (harmonicTargetExtension (oneAgentMultiTargetGraph M) (usvTracksMultiUavSheaf M) hA6 p)
          0 =
          ((M : ℝ)⁻¹) • ∑ k : Fin M, planarProjMap (WithLp.ofLp p k) := by
  have hA6 : Assumption6_TrivialRelativeCohomology
      (oneAgentMultiTargetGraph M) (usvTracksMultiUavSheaf M) := by
    rw [Assumption6_TrivialRelativeCohomology, relativeH0_targetVertexSet_eq_bot_iff]
    intro q hq
    let k₀ : Fin M := ⟨0, hM⟩
    have hadj : (oneAgentMultiTargetGraph M).Adj (Sum.inl 0) (Sum.inr k₀) :=
      Or.inl ⟨k₀, rfl, rfl⟩
    have hsec : WithLp.ofLp q 0 = planarProjMap (0 : EuclideanSpace ℝ (Fin 3)) :=
      hq (Sum.inl 0) (Sum.inr k₀) hadj
    rw [map_zero] at hsec
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    exact hsec
  refine ⟨hA6, fun p ↦ ?_⟩
  have hHeq := totalAgentInteractionMap_harmonicTargetExtension
    (oneAgentMultiTargetGraph M) (usvTracksMultiUavSheaf M) hA6 p
  have h0 := congrFun (congrArg WithLp.ofLp hHeq) 0
  have hadjT : adjTargets (oneAgentMultiTargetGraph M) 0 = Finset.univ := by
    ext k
    simp [mem_adjTargets, oneAgentMultiTargetGraph]
  have hadjA : adjAgents (oneAgentMultiTargetGraph M) 0 = ∅ := by
    ext j
    simp [mem_adjAgents, oneAgentMultiTargetGraph]
  rw [totalAgentInteractionMap_def, LinearMap.add_apply, WithLp.ofLp_add, Pi.add_apply,
    agentSheafLaplacian_apply, hadjA, Finset.sum_empty, zero_add,
    targetDegreeMap_apply, targetInteractionMap_apply_eq_sum_res, hadjT] at h0
  simp only [LinearMap.adjoint_id, LinearMap.id_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at h0
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← h0, smul_smul, inv_mul_cancel₀ hMne, one_smul]

end Papers.arxiv_2512_24886
