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

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2512_24886.CellularSheaf

/-!
# Problem Formulation: System Dynamics, Parallel Transport Sensing, and Control Objective

This module formalizes Section III (*Problem Formulation*) of *Heterogeneous Multi-Agent
Multi-Target Tracking using Cellular Sheaves* (`arXiv:2512.24886v1`):

1. **Section III.A — System Dynamics (`MultiAgentTrackingSystem`)**:
   - Disjoint union $V = V_q \sqcup V_p$ (`Vq ⊕ Vp`) of $N = |V_q| > 0$ controllable agents and
     $M = |V_p| > 0$ target agents with heterogeneous state dimensions $n_i$ and control input
     dimensions $s_i > 0$.
   - Controllable agent dynamics Eq. (1) (`agentVelocity`, `SatisfiesAgentDynamics`):
     $\dot{q}_i(t) = f_i(q_i(t), t) + g_i(q_i(t), t) u_i(t) + \omega_i(t)$.
   - Target agent dynamics Eq. (2) (`targetVelocity`, `SatisfiesTargetDynamics`):
     $\dot{p}_k(t) = f_k(p_k(t), t) + \omega_k(t)$.
   - Combined state assignment $x_i$ (`combinedState`).
   - **Assumption 1 (`Assumption1_DriftC1`)**: $f_i \in \mathcal{C}^1$ for all $i \in V$.
   - **Assumption 2 (`Assumption2_ControlEffectiveness`)**: $g_i(q_i, t)$ has full row rank $n_i$,
     is continuous, and is uniformly bounded in $t \ge t_0$ for each fixed $q_i$.
   - **Assumption 3 (`Assumption3_DisturbanceBound`)**: $\omega_i$ is continuous and bounded by a
     known positive constant $\overline{\omega}_i > 0$ on $[t_0, \infty)$.
   - **Penrose Right-Inverse Property (`gPinv`, `g_mul_gPinv_eq_one`,
     `g_matVecEuclidean_gPinv`)**: Using the canonical Moore–Penrose pseudoinverse `Matrix.pinv`
     (`\cite{Penrose.R1955}`), full row rank of $g_i(q_i, t)$ implies
     $g_i(q_i, t) g_i^+(q_i, t) = I_{n_i}$ for all $(q_i, t) \in \mathbb{R}^{n_i} \times
     [t_0, \infty)$.
   - **Assumption 4 (`Assumption4_PinvBounded`)**: $g_i^+$ is continuous and uniformly bounded in
     $t \ge t_0$ for each fixed $q_i$.

2. **Section III.B — Communication Topology and Parallel Transport Sensing**:
   - Induced agent graph $G_q$ (`agentGraph`), target graph $G_p$ (`targetGraph`), agent subsheaf
     $\mathcal{Q} = \mathcal{F}|_{G_q}$ (`agentSubsheaf`), and target subsheaf
     $\mathcal{P} = \mathcal{F}|_{G_p}$ (`targetSubsheaf`).
   - **Assumption 5 (`Assumption5_CommunicationTopology`)**: $G_q$ is connected and every target
     $k \in V_p$ is adjacent to at least one controllable agent $i \in V_q$.
   - Parallel transport relative state $y_{ij} = \mathcal{F}_{j \trianglelefteqslant ij} x_j -
     \mathcal{F}_{i \trianglelefteqslant ij} x_i$ (`transportedRelativeState`), range
     $r_{ij} = \|y_{ij}\|$ (`sensingRange`), unit bearing $b_{ij} = y_{ij} / \|y_{ij}\|$
     (`sensingBearing`), reconstruction $y_{ij} = r_{ij} b_{ij}$
     (`transportedRelativeState_eq_range_smul_bearing`), and node-wise pullback residuals
     $d_{i, j} = -\mathcal{F}_{i \trianglelefteqslant ij}^\top y_{ij}$ (`sensingResidual`).
   - **Example 4 (`planarProjMap`, `usvUavResidual_usv`, `usvUavResidual_uav`)**: USV-UAV
     projection between $\mathbb{R}^2$ and $\mathbb{R}^3$.
   - **Example 5 (`alignedLocalFrame_range_and_bearing`)**: Aligned local frame via
     $R_i \in \mathrm{O}(n)$.
   - **Example 6 (`planarSensing3DTarget_range`)**: Planar sensing of a 3D target in agent $i$'s
     rotated local frame.
   - **Remark 2 (`transportedRelativeState_constantSheaf`,
     `pullback_residual_comp_linearIsometryEquiv`)**: Constant-sheaf recovery and orthonormal
     edge-frame invariance.

3. **Section III.C — Control Objective and Global-Section Residual Characterization**:
   - Ensemble stacking $\mathbf{x} = [\mathbf{q}^\top, \mathbf{p}^\top]^\top \in
     C^0(G; \mathcal{F})$ (`stackC0`).
   - Equivalence between vanishing residuals $d_{i, j} = d_{j, i} = 0$ for all $ij \in E$ and
     $\mathbf{x}$ being a global section of $\mathcal{F}$
     (`sensingResidual_eq_zero_iff_isGlobalSection`).
   - Characterization of harmonic extensions of target states $\mathbf{p}$ to $G$ in terms of the
     controllable-agent components of $L_{\mathcal{F}} \mathbf{x}$
     (`isHarmonicExtension_stackC0_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2512_24886

open Finset Function Matrix SimpleGraph
open scoped BigOperators RealInnerProductSpace Sym2

/-! ### 1. Section III.A: Heterogeneous Multi-Agent and Multi-Target System Dynamics -/

/-- Apply a real matrix $A \in \mathbb{R}^{m \times k}$ to a Euclidean vector
$v \in \mathbb{R}^k$, producing a Euclidean vector in $\mathbb{R}^m$. -/
def matVecEuclidean {m k : Type*} [Fintype k] (A : Matrix m k ℝ)
    (v : EuclideanSpace ℝ k) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)

theorem matVecEuclidean_def {m k : Type*} [Fintype k] (A : Matrix m k ℝ)
    (v : EuclideanSpace ℝ k) :
    matVecEuclidean A v = WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) := rfl

@[simp]
theorem matVecEuclidean_ofLp {m k : Type*} [Fintype k] (A : Matrix m k ℝ)
    (v : EuclideanSpace ℝ k) :
    WithLp.ofLp (matVecEuclidean A v) = A *ᵥ WithLp.ofLp v := rfl

@[simp]
theorem matVecEuclidean_one {m : Type*} [Fintype m] [DecidableEq m]
    (v : EuclideanSpace ℝ m) :
    matVecEuclidean (1 : Matrix m m ℝ) v = v := by
  refine PiLp.ext fun i ↦ ?_
  change ((1 : Matrix m m ℝ) *ᵥ WithLp.ofLp v) i = WithLp.ofLp v i
  rw [Matrix.one_mulVec]

theorem matVecEuclidean_mul {l m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix l m ℝ) (B : Matrix m k ℝ) (v : EuclideanSpace ℝ k) :
    matVecEuclidean A (matVecEuclidean B v) = matVecEuclidean (A * B) v := by
  refine PiLp.ext fun i ↦ ?_
  change (A *ᵥ (B *ᵥ WithLp.ofLp v)) i = ((A * B) *ᵥ WithLp.ofLp v) i
  rw [Matrix.mulVec_mulVec]

@[simp]
theorem matVecEuclidean_add {m k : Type*} [Fintype k] (A : Matrix m k ℝ)
    (u v : EuclideanSpace ℝ k) :
    matVecEuclidean A (u + v) = matVecEuclidean A u + matVecEuclidean A v := by
  refine PiLp.ext fun i ↦ ?_
  change (A *ᵥ (WithLp.ofLp u + WithLp.ofLp v)) i =
    (A *ᵥ WithLp.ofLp u) i + (A *ᵥ WithLp.ofLp v) i
  rw [Matrix.mulVec_add, Pi.add_apply]

@[simp]
theorem matVecEuclidean_smul {m k : Type*} [Fintype k] (A : Matrix m k ℝ)
    (c : ℝ) (v : EuclideanSpace ℝ k) :
    matVecEuclidean A (c • v) = c • matVecEuclidean A v := by
  refine PiLp.ext fun i ↦ ?_
  change (A *ᵥ (c • WithLp.ofLp v)) i = c * (A *ᵥ WithLp.ofLp v) i
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- **Section III.A (`MultiAgentTrackingSystem`)**: Parameters and vector fields of a heterogeneous
multi-agent multi-target tracking system over disjoint controllable agents $V_q$ and target agents
$V_p$ ($V = V_q \sqcup V_p$, modeled by `Vq ⊕ Vp`). -/
structure MultiAgentTrackingSystem (Vq Vp : Type*) [Fintype Vq] [Fintype Vp] where
  /-- Initial time $t_0 \in \mathbb{R}_{\ge 0}$. -/
  t₀ : ℝ
  /-- Nonnegativity of the initial time $t_0 \ge 0$. -/
  ht₀ : 0 ≤ t₀
  /-- State-space dimension $n_v \in \mathbb{N}$ for each vertex $v \in V_q \sqcup V_p$. -/
  n : Vq ⊕ Vp → ℕ
  /-- Number of control input channels $s_i \in \mathbb{Z}_{> 0}$ for each controllable agent
  $i \in V_q$. -/
  s : Vq → ℕ
  /-- Positivity of control channel counts $s_i > 0$. -/
  hs : ∀ i : Vq, 0 < s i
  /-- Drift / modeling uncertainty vector field
  $f_v : \mathbb{R}^{n_v} \times \mathbb{R} \to \mathbb{R}^{n_v}$ for each
  $v \in V_q \sqcup V_p$. -/
  f : ∀ v : Vq ⊕ Vp,
    EuclideanSpace ℝ (Fin (n v)) → ℝ → EuclideanSpace ℝ (Fin (n v))
  /-- Control effectiveness matrix
  $g_i : \mathbb{R}^{n_i} \times \mathbb{R} \to \mathbb{R}^{n_i \times s_i}$ for each controllable
  agent $i \in V_q$. -/
  g : ∀ i : Vq,
    EuclideanSpace ℝ (Fin (n (Sum.inl i))) → ℝ →
      Matrix (Fin (n (Sum.inl i))) (Fin (s i)) ℝ
  /-- Exogenous disturbance $\omega_v : \mathbb{R} \to \mathbb{R}^{n_v}$ for each
  $v \in V_q \sqcup V_p$. -/
  ω : ∀ v : Vq ⊕ Vp, ℝ → EuclideanSpace ℝ (Fin (n v))

namespace MultiAgentTrackingSystem

variable {Vq Vp : Type*} [Fintype Vq] [Fintype Vp]
  (sys : MultiAgentTrackingSystem Vq Vp)

/-- Number of controllable agents $N = |V_q|$. -/
def numAgents : ℕ := Fintype.card Vq

/-- Number of target agents $M = |V_p|$. -/
def numTargets : ℕ := Fintype.card Vp

/-- Instantaneous velocity right-hand side of **Eq. (1) (`\label{eq:Agent Dynamics}`)** for
controllable agent $i \in V_q$:
$$f_i(q_i, t) + g_i(q_i, t) u_i + \omega_i(t).$$ -/
def agentVelocity (i : Vq) (qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))
    (ui : EuclideanSpace ℝ (Fin (sys.s i))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))) :=
  sys.f (Sum.inl i) qi t + matVecEuclidean (sys.g i qi t) ui + sys.ω (Sum.inl i) t

theorem agentVelocity_def (i : Vq) (qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))
    (ui : EuclideanSpace ℝ (Fin (sys.s i))) (t : ℝ) :
    sys.agentVelocity i qi ui t =
      sys.f (Sum.inl i) qi t + matVecEuclidean (sys.g i qi t) ui + sys.ω (Sum.inl i) t := rfl

/-- **Equation (1) (`\label{eq:Agent Dynamics}`)**: A trajectory
$q_i : \mathbb{R} \to \mathbb{R}^{n_i}$ under control input $u_i : \mathbb{R} \to \mathbb{R}^{s_i}$
satisfies the controllable agent dynamics on $[t_0, \infty)$ if
$\dot{q}_i(t) = f_i(q_i(t), t) + g_i(q_i(t), t) u_i(t) + \omega_i(t)$ for all $t \ge t_0$. -/
def SatisfiesAgentDynamics (i : Vq)
    (qi : ℝ → EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))
    (ui : ℝ → EuclideanSpace ℝ (Fin (sys.s i))) : Prop :=
  ∀ t ≥ sys.t₀,
    HasDerivWithinAt qi (sys.agentVelocity i (qi t) (ui t) t) (Set.Ici sys.t₀) t

/-- Instantaneous velocity right-hand side of **Eq. (2) (`\label{eq:Target Dynamics}`)** for
target agent $k \in V_p$:
$$f_k(p_k, t) + \omega_k(t).$$ -/
def targetVelocity (k : Vp) (pk : EuclideanSpace ℝ (Fin (sys.n (Sum.inr k)))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (sys.n (Sum.inr k))) :=
  sys.f (Sum.inr k) pk t + sys.ω (Sum.inr k) t

theorem targetVelocity_def (k : Vp) (pk : EuclideanSpace ℝ (Fin (sys.n (Sum.inr k)))) (t : ℝ) :
    sys.targetVelocity k pk t = sys.f (Sum.inr k) pk t + sys.ω (Sum.inr k) t := rfl

/-- **Equation (2) (`\label{eq:Target Dynamics}`)**: A trajectory
$p_k : \mathbb{R} \to \mathbb{R}^{n_k}$ satisfies the target agent dynamics on $[t_0, \infty)$ if
$\dot{p}_k(t) = f_k(p_k(t), t) + \omega_k(t)$ for all $t \ge t_0$. -/
def SatisfiesTargetDynamics (k : Vp)
    (pk : ℝ → EuclideanSpace ℝ (Fin (sys.n (Sum.inr k)))) : Prop :=
  ∀ t ≥ sys.t₀,
    HasDerivWithinAt pk (sys.targetVelocity k (pk t) t) (Set.Ici sys.t₀) t

/-- Combined vertex state $x_v$ ranging over controllable and target agents $v \in V_q \sqcup V_p$:
$x_i = q_i$ if $i \in V_q$ and $x_k = p_k$ if $k \in V_p$. -/
def combinedState
    (q : ∀ i : Vq, EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))
    (p : ∀ k : Vp, EuclideanSpace ℝ (Fin (sys.n (Sum.inr k)))) :
    ∀ v : Vq ⊕ Vp, EuclideanSpace ℝ (Fin (sys.n v))
  | Sum.inl i => q i
  | Sum.inr k => p k

@[simp]
theorem combinedState_inl
    (q : ∀ i : Vq, EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))
    (p : ∀ k : Vp, EuclideanSpace ℝ (Fin (sys.n (Sum.inr k)))) (i : Vq) :
    sys.combinedState q p (Sum.inl i) = q i := rfl

@[simp]
theorem combinedState_inr
    (q : ∀ i : Vq, EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))))
    (p : ∀ k : Vp, EuclideanSpace ℝ (Fin (sys.n (Sum.inr k)))) (k : Vp) :
    sys.combinedState q p (Sum.inr k) = p k := rfl

/-! ### 2. Assumptions 1–4 and the Moore–Penrose Pseudoinverse Right-Inverse Theorem -/

/-- **Assumption 1 (`\label{functionbound}`)**: The drift functions $f_v$ are of class
$\mathcal{C}^1$ for all $v \in V$. -/
def Assumption1_DriftC1 : Prop :=
  ∀ v : Vq ⊕ Vp, ContDiff ℝ 1 (Function.uncurry (sys.f v))

/-- **Assumption 2 (`\label{control effectiveness}`)**: For every controllable agent $i \in V_q$,
$g_i(q_i, t)$ has full row rank $n_i$ for all $(q_i, t) \in \mathbb{R}^{n_i} \times [t_0, \infty)$,
is continuous (`C^0`), and for each fixed $q_i$ the map $t \mapsto g_i(q_i, t)$ is uniformly
bounded on $[t_0, \infty)$. -/
def Assumption2_ControlEffectiveness : Prop :=
  ∀ i : Vq,
    (∀ qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))), ∀ t ≥ sys.t₀,
      (sys.g i qi t).rank = sys.n (Sum.inl i)) ∧
    Continuous (Function.uncurry (sys.g i)) ∧
    (∀ qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))),
      ∃ C ≥ 0, ∀ t ≥ sys.t₀, ∀ u : EuclideanSpace ℝ (Fin (sys.s i)),
        ‖matVecEuclidean (sys.g i qi t) u‖ ≤ C * ‖u‖)

/-- **Assumption 3 (`\label{disturbance bound}`)**: For every $v \in V$, $\omega_v$ is continuous
(`C^0`) and bounded on $[t_0, \infty)$ by a known positive constant $\overline{\omega}_v > 0$:
$\|\omega_v(t)\| \le \overline{\omega}_v$ for all $t \ge t_0$. -/
def Assumption3_DisturbanceBound (ωBar : Vq ⊕ Vp → ℝ) : Prop :=
  ∀ v : Vq ⊕ Vp,
    Continuous (sys.ω v) ∧
    0 < ωBar v ∧
    ∀ t ≥ sys.t₀, ‖sys.ω v t‖ ≤ ωBar v

/-- The Moore–Penrose pseudoinverse
$g_i^+(q_i, t) \triangleq (g_i(q_i, t))^+ \in \mathbb{R}^{s_i \times n_i}$ of the control
effectiveness matrix $g_i(q_i, t)$, defined via the canonical `Matrix.pinv`. -/
noncomputable def gPinv (i : Vq)
    (qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) (t : ℝ) :
    Matrix (Fin (sys.s i)) (Fin (sys.n (Sum.inl i))) ℝ :=
  (sys.g i qi t).pinv

theorem gPinv_def (i : Vq)
    (qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) (t : ℝ) :
    sys.gPinv i qi t = (sys.g i qi t).pinv := rfl

/-- **Penrose Right-Inverse Property (`\cite{Penrose.R1955}`)**: For any matrix
$A \in \mathbb{R}^{m \times s}$ of full row rank $\mathrm{rank}(A) = |m|$, its Moore–Penrose
pseudoinverse $A^+$ satisfies $A A^+ = I_m$. -/
theorem mul_pinv_eq_one_of_rank_eq_card {m s : Type*} [Fintype m] [DecidableEq m] [Fintype s]
    {A : Matrix m s ℝ} (hA : A.rank = Fintype.card m) :
    A * A.pinv = 1 := by
  have hunit_mat : IsUnit (A * Aᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr hA
  have hvec : Function.Injective A.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mp hunit_mat
  have hpinv : A.pinv = Aᴴ * (A * Aᴴ)⁻¹ := Matrix.pinv_eq_of_vecMul_injective hvec
  have hunit : IsUnit (A * Aᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit_mat
  rw [hpinv, ← Matrix.mul_assoc]
  exact (A * Aᴴ).mul_nonsing_inv hunit

/-- Under **Assumption 2 (`\label{control effectiveness}`)**, the Moore–Penrose pseudoinverse
$g_i^+(q_i, t)$ acts as a right inverse of $g_i(q_i, t)$ for all $i \in V_q$,
$q_i \in \mathbb{R}^{n_i}$, and $t \ge t_0$:
$$g_i(q_i, t) g_i^+(q_i, t) = I_{n_i}.$$ -/
theorem g_mul_gPinv_eq_one (hA2 : sys.Assumption2_ControlEffectiveness)
    (i : Vq) (qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) {t : ℝ} (ht : sys.t₀ ≤ t) :
    sys.g i qi t * sys.gPinv i qi t = 1 := by
  apply mul_pinv_eq_one_of_rank_eq_card
  rw [(hA2 i).1 qi t ht, Fintype.card_fin]

/-- Vector form of the right-inverse property: under **Assumption 2**, for every desired vector
$v \in \mathbb{R}^{n_i}$ and $t \ge t_0$,
$g_i(q_i, t) (g_i^+(q_i, t) v) = v$. -/
theorem g_matVecEuclidean_gPinv (hA2 : sys.Assumption2_ControlEffectiveness)
    (i : Vq) (qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) {t : ℝ} (ht : sys.t₀ ≤ t)
    (v : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i)))) :
    matVecEuclidean (sys.g i qi t) (matVecEuclidean (sys.gPinv i qi t) v) = v := by
  rw [matVecEuclidean_mul, sys.g_mul_gPinv_eq_one hA2 i qi ht, matVecEuclidean_one]

/-- **Assumption 4 (`\label{gInvBound}`)**: For every controllable agent $i \in V_q$, the
pseudoinverse map $g_i^+$ is continuous (`C^0`), and for each fixed $q_i \in \mathbb{R}^{n_i}$ the
map $t \mapsto g_i^+(q_i, t)$ is uniformly bounded on $[t_0, \infty)$. -/
def Assumption4_PinvBounded : Prop :=
  ∀ i : Vq,
    Continuous (Function.uncurry (sys.gPinv i)) ∧
    (∀ qi : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))),
      ∃ C ≥ 0, ∀ t ≥ sys.t₀,
        ∀ v : EuclideanSpace ℝ (Fin (sys.n (Sum.inl i))),
          ‖matVecEuclidean (sys.gPinv i qi t) v‖ ≤ C * ‖v‖)

end MultiAgentTrackingSystem

/-! ### 3. Section III.B: Communication Topology and Induced Subsheaves -/

/-- The controllable-agent communication subgraph $G_q = (V_q, E_q)$ induced by $G$ on
$V_q \hookrightarrow V_q \sqcup V_p$. -/
def agentGraph {Vq Vp : Type*} (G : SimpleGraph (Vq ⊕ Vp)) : SimpleGraph Vq :=
  G.comap Sum.inl

@[simp]
theorem agentGraph_adj {Vq Vp : Type*} (G : SimpleGraph (Vq ⊕ Vp)) (i j : Vq) :
    (agentGraph G).Adj i j ↔ G.Adj (Sum.inl i) (Sum.inl j) := Iff.rfl

instance instDecidableRelAgentGraphAdj {Vq Vp : Type*} (G : SimpleGraph (Vq ⊕ Vp))
    [DecidableRel G.Adj] : DecidableRel (agentGraph G).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (G.Adj (Sum.inl i) (Sum.inl j)))

/-- The target-agent communication subgraph $G_p = (V_p, E_p)$ induced by $G$ on
$V_p \hookrightarrow V_q \sqcup V_p$. -/
def targetGraph {Vq Vp : Type*} (G : SimpleGraph (Vq ⊕ Vp)) : SimpleGraph Vp :=
  G.comap Sum.inr

@[simp]
theorem targetGraph_adj {Vq Vp : Type*} (G : SimpleGraph (Vq ⊕ Vp)) (k l : Vp) :
    (targetGraph G).Adj k l ↔ G.Adj (Sum.inr k) (Sum.inr l) := Iff.rfl

instance instDecidableRelTargetGraphAdj {Vq Vp : Type*} (G : SimpleGraph (Vq ⊕ Vp))
    [DecidableRel G.Adj] : DecidableRel (targetGraph G).Adj :=
  fun k l ↦ inferInstanceAs (Decidable (G.Adj (Sum.inr k) (Sum.inr l)))

/-- **Assumption 5 (`\label{Communication Topology}`, Communication Topology)**:
The controllable-agent graph $G_q$ is connected, and for each target $k \in V_p$ there exists at
least one controllable agent $i \in V_q$ with $ik \in E$. -/
def Assumption5_CommunicationTopology {Vq Vp : Type*} (G : SimpleGraph (Vq ⊕ Vp)) : Prop :=
  (agentGraph G).Connected ∧ ∀ k : Vp, ∃ i : Vq, G.Adj (Sum.inl i) (Sum.inr k)

/-- The subsheaf of controllable agents $\mathcal{Q} \triangleq \mathcal{F}|_{G_q}$. -/
abbrev agentSubsheaf {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp)) : CellularSheaf Vq :=
  F.pullback Sum.inl

/-- The subsheaf of target agents $\mathcal{P} \triangleq \mathcal{F}|_{G_p}$. -/
abbrev targetSubsheaf {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp)) : CellularSheaf Vp :=
  F.pullback Sum.inr

/-! ### 4. Parallel Transport Sensing, Range–Bearing Decomposition, and Examples 4–6 -/

/-- **Transported Relative State** (Section III.B): For an edge $ij$, the restriction maps
$\mathcal{F}_{i \trianglelefteqslant ij}$ and $\mathcal{F}_{j \trianglelefteqslant ij}$ transport
agent states into the common local measurement frame $\mathcal{F}(ij)$, yielding
$$y_{ij} \triangleq \mathcal{F}_{j \trianglelefteqslant ij} x_j -
\mathcal{F}_{i \trianglelefteqslant ij} x_i \in \mathcal{F}(ij).$$ -/
def transportedRelativeState {V : Type*} (F : CellularSheaf V) (x : C0 F) (i j : V) :
    F.EdgeStalk s(i, j) :=
  F.res j s(i, j) (WithLp.ofLp x j) - F.res i s(i, j) (WithLp.ofLp x i)

/-- **Range Measurement** (Section III.B):
$$r_{ij} \triangleq \|y_{ij}\| \ge 0.$$ -/
def sensingRange {V : Type*} (F : CellularSheaf V) (x : C0 F) (i j : V) : ℝ :=
  ‖transportedRelativeState F x i j‖

/-- **Bearing Measurement** (Section III.B):
$$b_{ij} \triangleq \frac{y_{ij}}{\|y_{ij}\|} \in \mathcal{F}(ij).$$ -/
noncomputable def sensingBearing {V : Type*} (F : CellularSheaf V) (x : C0 F) (i j : V) :
    F.EdgeStalk s(i, j) :=
  (sensingRange F x i j)⁻¹ • transportedRelativeState F x i j

/-- When $y_{ij} \neq 0$, the bearing $b_{ij} = y_{ij} / \|y_{ij}\|$ lies on the unit sphere
$\mathbb{S}^{m_{ij} - 1} \subseteq \mathcal{F}(ij)$. -/
theorem norm_sensingBearing {V : Type*} (F : CellularSheaf V) (x : C0 F) {i j : V}
    (hy : transportedRelativeState F x i j ≠ 0) :
    ‖sensingBearing F x i j‖ = 1 := by
  rw [sensingBearing, norm_smul, Real.norm_eq_abs, abs_inv, sensingRange, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- **Range–Bearing Reconstruction Identity** (Section III.B):
$$y_{ij} = r_{ij} b_{ij}.$$ -/
theorem transportedRelativeState_eq_range_smul_bearing {V : Type*} (F : CellularSheaf V)
    (x : C0 F) (i j : V) :
    transportedRelativeState F x i j =
      sensingRange F x i j • sensingBearing F x i j := by
  by_cases hy : transportedRelativeState F x i j = 0
  · simp [sensingBearing, hy]
  · rw [sensingBearing, smul_smul, sensingRange, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),
      one_smul]

/-- **Node-wise Pullback Residual** (Section III.B):
$$d_{i, j} \triangleq \mathcal{F}_{i \trianglelefteqslant ij}^\top
\bigl(\mathcal{F}_{i \trianglelefteqslant ij} x_i -
\mathcal{F}_{j \trianglelefteqslant ij} x_j\bigr).$$ -/
noncomputable def sensingResidual {V : Type*} (F : CellularSheaf V) (x : C0 F) (i j : V) :
    F.VertexStalk i :=
  LinearMap.adjoint (F.res i s(i, j))
    (F.res i s(i, j) (WithLp.ofLp x i) - F.res j s(i, j) (WithLp.ofLp x j))

/-- Pullback representation $d_{i, j} = -\mathcal{F}_{i \trianglelefteqslant ij}^\top y_{ij}$. -/
theorem sensingResidual_eq_neg_adjoint_transportedRelativeState {V : Type*}
    (F : CellularSheaf V) (x : C0 F) (i j : V) :
    sensingResidual F x i j =
      -LinearMap.adjoint (F.res i s(i, j)) (transportedRelativeState F x i j) := by
  rw [sensingResidual, transportedRelativeState, ← map_neg, neg_sub]

/-- Complementary pullback identity
$d_{j, i} = \mathcal{F}_{j \trianglelefteqslant ij}^\top y_{ij}$ (under the canonical edge
identification $s(j, i) = s(i, j)$). -/
theorem sensingResidual_swap_eq_adjoint_transportedRelativeState {V : Type*}
    (F : CellularSheaf V) (x : C0 F) (i j : V) :
    sensingResidual F x j i =
      LinearMap.adjoint (F.res j s(i, j)) (transportedRelativeState F x i j) := by
  dsimp [sensingResidual, transportedRelativeState]
  exact congrArg (fun e : Sym2 V ↦
    LinearMap.adjoint (F.res j e)
      (F.res j e (WithLp.ofLp x j) - F.res i e (WithLp.ofLp x i))) (@Sym2.eq_swap V j i)

/-- Edge Dirichlet energy identity linking the two node-wise pullback residuals to the transported
relative state: $\langle d_{i, j}, x_i \rangle + \langle d_{j, i}, x_j \rangle = \|y_{ij}\|^2$. -/
theorem inner_sensingResidual_add_eq_norm_transportedRelativeState_sq {V : Type*}
    (F : CellularSheaf V) (x : C0 F) (i j : V) :
    ⟪sensingResidual F x i j, WithLp.ofLp x i⟫ +
      ⟪sensingResidual F x j i, WithLp.ofLp x j⟫ =
      ‖transportedRelativeState F x i j‖ ^ 2 := by
  have hji :
      ⟪sensingResidual F x j i, WithLp.ofLp x j⟫ =
        ⟪F.res j s(i, j) (WithLp.ofLp x j) - F.res i s(i, j) (WithLp.ofLp x i),
          F.res j s(i, j) (WithLp.ofLp x j)⟫ := by
    dsimp [sensingResidual]
    rw [LinearMap.adjoint_inner_left]
    exact congrArg (fun e : Sym2 V ↦
      ⟪F.res j e (WithLp.ofLp x j) - F.res i e (WithLp.ofLp x i),
        F.res j e (WithLp.ofLp x j)⟫) (@Sym2.eq_swap V j i)
  have hij :
      ⟪sensingResidual F x i j, WithLp.ofLp x i⟫ =
        -⟪F.res j s(i, j) (WithLp.ofLp x j) - F.res i s(i, j) (WithLp.ofLp x i),
          F.res i s(i, j) (WithLp.ofLp x i)⟫ := by
    dsimp [sensingResidual]
    rw [LinearMap.adjoint_inner_left, ← neg_sub (F.res j s(i, j) (WithLp.ofLp x j)),
      inner_neg_left]
  rw [hij, hji, neg_add_eq_sub, ← inner_sub_right, ← transportedRelativeState,
    real_inner_self_eq_norm_sq]

/-- The sheaf Laplacian at vertex $i \in V$ is the sum of the decentralized sensing residuals over
its neighbors $j \in N_i$:
$$(L_{\mathcal{F}} \mathbf{x})_i = \sum_{j \in N_i} d_{i, j}.$$ -/
theorem sheafLaplacian_apply_eq_sum_sensingResidual {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : CellularSheaf V) (x : C0 F) (i : V) :
    WithLp.ofLp (sheafLaplacian G F x) i =
      ∑ j ∈ G.neighborFinset i, sensingResidual F x i j :=
  sheafLaplacian_apply G F x i

/-- **Example 4 (`\label{ex:projections}`, USV–UAV Projection Map)**: The orthogonal projection
$P : \mathbb{R}^3 \to \mathbb{R}^2$ onto the $(x, y)$-plane represented by
$\begin{bmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \end{bmatrix}$. -/
def planarProjMap : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![WithLp.ofLp v 0, WithLp.ofLp v 1]
  map_add' u v := by
    refine PiLp.ext fun k ↦ ?_
    fin_cases k <;> rfl
  map_smul' c v := by
    refine PiLp.ext fun k ↦ ?_
    fin_cases k <;> rfl

@[simp]
theorem planarProjMap_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (planarProjMap v) 0 = WithLp.ofLp v 0 := rfl

@[simp]
theorem planarProjMap_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (planarProjMap v) 1 = WithLp.ofLp v 1 := rfl

/-- The adjoint $P^\top : \mathbb{R}^2 \to \mathbb{R}^3$ of `planarProjMap` embeds a planar vector
$(x_1, x_2) \in \mathbb{R}^2$ into $\mathbb{R}^3$ as $(x_1, x_2, 0)$. -/
theorem adjoint_planarProjMap_apply (w : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.adjoint planarProjMap w =
      WithLp.toLp 2 ![WithLp.ofLp w 0, WithLp.ofLp w 1, 0] := by
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_three]
  simp [planarProjMap]

/-- **Example 4 (USV Residual)**: When USV $i$ has stalk $\mathbb{R}^2$ with restriction
$\mathcal{F}_{i \trianglelefteqslant ij} = I_2$ and UAV $j$ has stalk $\mathbb{R}^3$ with
restriction $\mathcal{F}_{j \trianglelefteqslant ij} = P$, USV $i$ senses the planar position
difference $x_i - P x_j = (x_{i, 1} - x_{j, 1}, x_{i, 2} - x_{j, 2})$. -/
theorem usvUavResidual_usv (xi : EuclideanSpace ℝ (Fin 2)) (xj : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.adjoint (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin 2)))
      (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin 2)) xi - planarProjMap xj) =
      WithLp.toLp 2 ![WithLp.ofLp xi 0 - WithLp.ofLp xj 0,
        WithLp.ofLp xi 1 - WithLp.ofLp xj 1] := by
  rw [LinearMap.adjoint_id, LinearMap.id_apply, LinearMap.id_apply]
  refine PiLp.ext fun k ↦ ?_
  fin_cases k <;> rfl

/-- **Example 4 (UAV Residual)**: Conversely, UAV $j$ senses the difference between the planar
projection of its own position and USV $i$'s position embedded as $(x_{i, 1}, x_{i, 2}, 0)$:
$P^\top (P x_j - x_i) = (x_{j, 1} - x_{i, 1}, x_{j, 2} - x_{i, 2}, 0)$. -/
theorem usvUavResidual_uav (xi : EuclideanSpace ℝ (Fin 2)) (xj : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.adjoint planarProjMap (planarProjMap xj - xi) =
      WithLp.toLp 2 ![WithLp.ofLp xj 0 - WithLp.ofLp xi 0,
        WithLp.ofLp xj 1 - WithLp.ofLp xi 1, 0] := by
  rw [adjoint_planarProjMap_apply]
  refine PiLp.ext fun k ↦ ?_
  fin_cases k <;> rfl

/-- **Example 5 (Aligned Local Frame)**: When $\mathcal{F}(i) = \mathcal{F}(j) = \mathcal{F}(ij)$
and both restriction maps equal an orthogonal frame transformation $R_i$, the transported relative
state is $y_{ij} = R_i(x_j - x_i)$, the range is the Euclidean distance $r_{ij} = \|x_j - x_i\|$,
and the bearing is $b_{ij} = \|x_j - x_i\|^{-1} R_i(x_j - x_i)$. -/
theorem alignedLocalFrame_range_and_bearing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ri : E ≃ₗᵢ[ℝ] E) (xi xj : E) :
    let yij := Ri xj - Ri xi
    let rij := ‖yij‖
    let bij := rij⁻¹ • yij
    yij = Ri (xj - xi) ∧ rij = ‖xj - xi‖ ∧ bij = ‖xj - xi‖⁻¹ • Ri (xj - xi) := by
  intro yij rij bij
  have hy : yij = Ri (xj - xi) := (map_sub Ri xj xi).symm
  have hr : rij = ‖xj - xi‖ := by
    dsimp [rij]
    rw [hy, Ri.norm_map]
  exact ⟨hy, hr, by dsimp [bij]; rw [hy, hr]⟩

/-- **Example 6 (Planar Sensing of 3D Target)**: When agent $i$ has planar state $x_i \in
\mathbb{R}^2$, target $j$ has 3D state $x_j \in \mathbb{R}^3$,
$\mathcal{F}_{i \trianglelefteqslant ij} = R_i \in \mathrm{O}(2)$, and
$\mathcal{F}_{j \trianglelefteqslant ij} = R_i \circ P$, the transported relative state is
$y_{ij} = R_i(P x_j - x_i)$ and the range is $r_{ij} = \|P x_j - x_i\|$. -/
theorem planarSensing3DTarget_range {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (Ri : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E₂)
    (xi : EuclideanSpace ℝ (Fin 2)) (xj : EuclideanSpace ℝ (Fin 3)) :
    let yij := Ri (planarProjMap xj) - Ri xi
    yij = Ri (planarProjMap xj - xi) ∧ ‖yij‖ = ‖planarProjMap xj - xi‖ := by
  intro yij
  have hy : yij = Ri (planarProjMap xj - xi) := (map_sub Ri (planarProjMap xj) xi).symm
  exact ⟨hy, by rw [hy, Ri.norm_map]⟩

/-- **Remark 2 (i)**: For the constant sheaf $\underline{\mathbb{R}}^k$, the transported relative
state reduces to relative-position sensing $y_{ij} = x_j - x_i$. -/
@[simp]
theorem transportedRelativeState_constantSheaf {V : Type*} (k : ℕ)
    (x : C0 (constantSheaf V k)) (i j : V) :
    transportedRelativeState (constantSheaf V k) x i j =
      WithLp.ofLp x j - WithLp.ofLp x i := rfl

/-- **Remark 2 (ii)**: Any orthonormal reassignment
$U : \mathcal{F}(ij) \simeqₗᵢ[ℝ] \mathcal{F}(ij)$ of the edge frame preserves the range
$\|U y_{ij}\| = \|y_{ij}\|$ and leaves the node-wise pullback residuals invariant:
$(U \circ \mathcal{F}_{i \trianglelefteqslant ij})^\top
(U \mathcal{F}_{i \trianglelefteqslant ij} x_i - U \mathcal{F}_{j \trianglelefteqslant ij} x_j) =
\mathcal{F}_{i \trianglelefteqslant ij}^\top
(\mathcal{F}_{i \trianglelefteqslant ij} x_i - \mathcal{F}_{j \trianglelefteqslant ij} x_j)$. -/
theorem pullback_residual_comp_linearIsometryEquiv {E₁ E₂ Fₑ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup Fₑ] [InnerProductSpace ℝ Fₑ] [FiniteDimensional ℝ Fₑ]
    (U : Fₑ ≃ₗᵢ[ℝ] Fₑ) (Fi : E₁ →ₗ[ℝ] Fₑ) (Fj : E₂ →ₗ[ℝ] Fₑ) (xi : E₁) (xj : E₂) :
    LinearMap.adjoint (U.toLinearEquiv.toLinearMap.comp Fi)
      ((U.toLinearEquiv.toLinearMap.comp Fi) xi -
        (U.toLinearEquiv.toLinearMap.comp Fj) xj) =
      LinearMap.adjoint Fi (Fi xi - Fj xj) := by
  refine ext_inner_left ℝ fun z ↦ ?_
  rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv]
  rw [← map_sub U (Fi xi) (Fj xj), U.inner_map_map]

/-! ### 5. Section III.C: Ensemble State Stacking and Global-Section Residual Characterization -/

/-- Stack an ensemble controllable state $\mathbf{q} \in C^0(G_q; \mathcal{F})$ and an ensemble
target state $\mathbf{p} \in C^0(G_p; \mathcal{F})$ into the full network 0-cochain
$$\mathbf{x} = \begin{bmatrix} \mathbf{q}^\top & \mathbf{p}^\top \end{bmatrix}^\top \in
C^0(G; \mathcal{F}).$$ -/
def stackC0 {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) : C0 F :=
  WithLp.toLp 2 fun v : Vq ⊕ Vp ↦
    match v with
    | Sum.inl i => WithLp.ofLp q i
    | Sum.inr k => WithLp.ofLp p k

@[simp]
theorem stackC0_inl {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) (i : Vq) :
    WithLp.ofLp (stackC0 F q p) (Sum.inl i) = WithLp.ofLp q i := rfl

@[simp]
theorem stackC0_inr {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) (k : Vp) :
    WithLp.ofLp (stackC0 F q p) (Sum.inr k) = WithLp.ofLp p k := rfl

@[simp]
theorem stackC0_zero_right {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) :
    stackC0 F q 0 =
      WithLp.toLp 2 (fun v : Vq ⊕ Vp ↦
        match v with
        | Sum.inl i => WithLp.ofLp q i
        | Sum.inr _ => 0) := rfl

/-- Extract the controllable-agent component $\mathbf{q} \in C^0(G_q; \mathcal{F})$ from a network
0-cochain $\mathbf{x} \in C^0(G; \mathcal{F})$. -/
def projAgentC0 {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp)) :
    C0 F →ₗ[ℝ] C0 (agentSubsheaf F) where
  toFun x := WithLp.toLp 2 fun i : Vq ↦ WithLp.ofLp x (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem projAgentC0_apply {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp))
    (x : C0 F) (i : Vq) :
    WithLp.ofLp (projAgentC0 F x) i = WithLp.ofLp x (Sum.inl i) := rfl

/-- Extract the target-agent component $\mathbf{p} \in C^0(G_p; \mathcal{F})$ from a network
0-cochain $\mathbf{x} \in C^0(G; \mathcal{F})$. -/
def projTargetC0 {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp)) :
    C0 F →ₗ[ℝ] C0 (targetSubsheaf F) where
  toFun x := WithLp.toLp 2 fun k : Vp ↦ WithLp.ofLp x (Sum.inr k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem projTargetC0_apply {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp))
    (x : C0 F) (k : Vp) :
    WithLp.ofLp (projTargetC0 F x) k = WithLp.ofLp x (Sum.inr k) := rfl

@[simp]
theorem stackC0_proj {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp)) (x : C0 F) :
    stackC0 F (projAgentC0 F x) (projTargetC0 F x) = x := by
  refine PiLp.ext fun v ↦ ?_
  cases v <;> rfl

/-- **Residual-Vanishing Characterization of Global Sections** (Section III.C):
The decentralized residuals vanish ($d_{i, j} = d_{j, i} = 0$ for all $ij \in E$) if and only if
$\mathbf{x} \in C^0(G; \mathcal{F})$ is a global section of $\mathcal{F}$. -/
theorem sensingResidual_eq_zero_iff_isGlobalSection {V : Type*} (G : SimpleGraph V)
    (F : CellularSheaf V) (x : C0 F) :
    (∀ i j : V, G.Adj i j → sensingResidual F x i j = 0 ∧ sensingResidual F x j i = 0) ↔
      IsGlobalSection G F x := by
  rw [isGlobalSection_iff]
  constructor
  · intro h i j hij
    obtain ⟨hdij, hdji⟩ := h i j hij
    have hnorm := inner_sensingResidual_add_eq_norm_transportedRelativeState_sq F x i j
    rw [hdij, hdji, inner_zero_left, inner_zero_left, add_zero] at hnorm
    have hy0 : transportedRelativeState F x i j = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm.symm)
    exact (sub_eq_zero.mp hy0).symm
  · intro hx i j hij
    have heq := hx i j hij
    have heq' := hx j i hij.symm
    refine ⟨?_, ?_⟩
    · simp [sensingResidual, heq]
    · simp [sensingResidual, heq']

/-- The subset $V_p \subseteq V_q \sqcup V_p$ of target vertices. -/
def targetVertexSet (Vq Vp : Type*) : Set (Vq ⊕ Vp) :=
  Set.range Sum.inr

@[simp]
theorem mem_targetVertexSet_inl {Vq Vp : Type*} (i : Vq) :
    (Sum.inl i : Vq ⊕ Vp) ∉ targetVertexSet Vq Vp := by
  rintro ⟨k, hk⟩
  exact Sum.inl_ne_inr hk.symm

@[simp]
theorem mem_targetVertexSet_inr {Vq Vp : Type*} (k : Vp) :
    (Sum.inr k : Vq ⊕ Vp) ∈ targetVertexSet Vq Vp :=
  ⟨k, rfl⟩

/-- Convert a target 0-cochain $\mathbf{p} \in C^0(G_p; \mathcal{F})$ to a boundary 0-cochain in
$C^0(G|_{V_p}; \mathcal{F})$. -/
def targetToC0Sub {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp))
    (p : C0 (targetSubsheaf F)) : C0Sub F (targetVertexSet Vq Vp) :=
  restrictC0 F (targetVertexSet Vq Vp) (stackC0 F 0 p)

@[simp]
theorem restrictC0_targetVertexSet_stackC0 {Vq Vp : Type*} (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) :
    restrictC0 F (targetVertexSet Vq Vp) (stackC0 F q p) = targetToC0Sub F p := by
  refine PiLp.ext fun ⟨v, hv⟩ ↦ ?_
  rcases hv with ⟨k, rfl⟩
  rfl

/-- **Stacked Harmonic Extension Characterization** (Section III.C, Definition 4 applied to
$U = V_p$ and $W = V_q$): A stacked state $\mathbf{x} = [\mathbf{q}^\top, \mathbf{p}^\top]^\top$ is
a harmonic extension of the target state $\mathbf{p}$ to $G$ if and only if
$(L_{\mathcal{F}} \mathbf{x})_i = 0$ for all controllable agents $i \in V_q$. -/
theorem isHarmonicExtension_stackC0_iff {Vq Vp : Type*} [Fintype Vq] [Fintype Vp]
    (G : SimpleGraph (Vq ⊕ Vp)) [DecidableRel G.Adj] (F : CellularSheaf (Vq ⊕ Vp))
    (q : C0 (agentSubsheaf F)) (p : C0 (targetSubsheaf F)) :
    IsHarmonicExtension G F (targetVertexSet Vq Vp) (targetToC0Sub F p) (stackC0 F q p) ↔
      ∀ i : Vq, WithLp.ofLp (sheafLaplacian G F (stackC0 F q p)) (Sum.inl i) = 0 := by
  rw [isHarmonicExtension_iff, restrictC0_targetVertexSet_stackC0, and_iff_left rfl]
  constructor
  · intro h i
    have hi := congrFun (congrArg WithLp.ofLp h) ⟨Sum.inl i, mem_targetVertexSet_inl i⟩
    simpa only [restrictC0_apply, WithLp.ofLp_zero, Pi.zero_apply] using hi
  · intro h
    refine PiLp.ext fun ⟨v, hv⟩ ↦ ?_
    cases v with
    | inl i =>
      rw [restrictC0_apply]
      exact h i
    | inr k =>
      exact False.elim (hv (mem_targetVertexSet_inr k))

/-- Isomorphism between relative 0-cochains $C^0(G, G_p; \mathcal{F})$ and controllable-agent
0-cochains $C^0(G_q; \mathcal{F})$: extending a relative 0-cochain by zero on $V_p$ corresponds to
stacking $\mathbf{q} \in C^0(G_q; \mathcal{F})$ with $\mathbf{p} = 0$. -/
theorem extendZeroFromCompl_targetVertexSet_eq_stackC0 {Vq Vp : Type*}
    (F : CellularSheaf (Vq ⊕ Vp)) (q : relativeC0 F (targetVertexSet Vq Vp)) :
    extendZeroFromCompl F (targetVertexSet Vq Vp) q =
      stackC0 F (WithLp.toLp 2 fun i : Vq ↦ WithLp.ofLp q ⟨Sum.inl i, mem_targetVertexSet_inl i⟩)
        0 := by
  refine PiLp.ext fun v ↦ ?_
  cases v with
  | inl i =>
    rw [extendZeroFromCompl_apply_of_notMem F (targetVertexSet Vq Vp) q (mem_targetVertexSet_inl i),
      stackC0_inl]
  | inr k =>
    rw [extendZeroFromCompl_apply_of_mem F (targetVertexSet Vq Vp) q (mem_targetVertexSet_inr k)]
    rfl

/-- Relative cohomology $H^0(G, G_p; \mathcal{F}) = 0$ if and only if the only controllable-agent
0-cochain $\mathbf{q} \in C^0(G_q; \mathcal{F})$ for which $[\mathbf{q}^\top, 0^\top]^\top$ is a
global section of $\mathcal{F}$ is $\mathbf{q} = 0$. -/
theorem relativeH0_targetVertexSet_eq_bot_iff {Vq Vp : Type*}
    (G : SimpleGraph (Vq ⊕ Vp)) (F : CellularSheaf (Vq ⊕ Vp)) :
    relativeH0 G F (targetVertexSet Vq Vp) = ⊥ ↔
      ∀ q : C0 (agentSubsheaf F), IsGlobalSection G F (stackC0 F q 0) → q = 0 := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h q hq
    let qRel : relativeC0 F (targetVertexSet Vq Vp) :=
      restrictC0 F (targetVertexSet Vq Vp)ᶜ (stackC0 F q 0)
    have hqRel_ext : extendZeroFromCompl F (targetVertexSet Vq Vp) qRel = stackC0 F q 0 := by
      rw [extendZeroFromCompl_targetVertexSet_eq_stackC0]
      rfl
    have hqRel_mem : qRel ∈ relativeH0 G F (targetVertexSet Vq Vp) := by
      rw [mem_relativeH0_iff_isGlobalSection_extendZero, hqRel_ext]
      exact hq
    have hqRel0 : qRel = 0 := h qRel hqRel_mem
    refine PiLp.ext fun i ↦ ?_
    exact congrFun (congrArg WithLp.ofLp hqRel0) ⟨Sum.inl i, mem_targetVertexSet_inl i⟩
  · intro h qRel hqRel
    rw [mem_relativeH0_iff_isGlobalSection_extendZero,
      extendZeroFromCompl_targetVertexSet_eq_stackC0] at hqRel
    have hq0 := h _ hqRel
    refine PiLp.ext fun ⟨v, hv⟩ ↦ ?_
    cases v with
    | inl i =>
      exact congrFun (congrArg WithLp.ofLp hq0) i
    | inr k =>
      exact False.elim (hv (mem_targetVertexSet_inr k))

end Papers.arxiv_2512_24886
