module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Augusto Paredes Salazar, James
   Usevitch, Ankit Goel, "Predictive Control Barrier Functions for Discrete-Time Linear Systems
   with Unmodeled Delays", arXiv:2510.01059 (v1), https://arxiv.org/abs/2510.01059. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.RealVectorSpace
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Sampled-Data Safety Filtering and High-Order Discrete-Time Control Barrier Functions

This module formalizes Section II (`\label{sec:problem}`) and Section III (`\label{sec:cbf}`) of
`arXiv:2510.01059v1`:

1. **Sampled-data feedback control and zero-order hold (`\label{sec:problem}`)**:
   - Periodic sampling `sampledSignal T_s x k = x (k * T_s)` and reference tracking error
     `referenceError r y k = r k - y k` with series norm identity
     `tsum_norm_sub_eq_tsum_norm_referenceError`.
   - Continuous-time zero-order hold reconstruction `zohSignal T_s u t = u ⌊t / T_s⌋₊`, exact
     agreement `zohSignal_eq_of_mem_Ico` on each sampling interval $[k T_s, (k + 1) T_s)$, and
     sampling left-inverse `sampledSignal_zohSignal`.
   - Safety-filtered closed-loop rollout `closedLoopRollout` via `Dynamics.stateRollout` and
     forward invariance bridges to `Dynamics.IsPositiveInvariantSet` and
     `Dynamics.IsControlInvariantSet`.
2. **High-order discrete-time control barrier functions (`\label{sec:cbf}`)**:
   - Vector-valued control barrier function safe set `cbfSafeSet h = {x | 0 ≤ h x}`.
   - General discrete-time nonlinear relative degree `HasRelativeDegree f φ ρ` (smallest integer
     $m$ such that $\varphi(x_{k+m})$ depends explicitly on $u_k$, `main.tex` line 413).
   - Sublinear class-$\mathcal{K}$ functions `IsSublinearClassK α` built on canonical `ODE.IsClassK`
     (`ODE.IsClassK α ∧ ∀ r > 0, α r < r`) and linear instantiation `isSublinearClassK_linear` for
     $\lambda \in (0, 1)$.
   - Forward difference operators `trajForwardDiff`, `stepForwardDiff`, `autForwardDiff`, and the
     recursive auxiliary barrier hierarchy `hocbfTrajSeq`, `hocbfPsiTraj`, `hocbfPsiState`, and
     `hocbfPsiControl` together with level safe sets `hocbfLevelSafeSet` and intersection safe set
     `hocbfIntersectionSafeSet`.
   - Forward invariance under high-order discrete-time CBF conditions (`\label{theo:CBF_theorem}`):
     general trajectory form with level-dependent class-$\mathcal{K}$ functions per Remark 1
     (`hocbfTrajSeq_nonneg`, `hocbfPsiTraj_nonneg`), state-space intersection safe-set invariance
     (`mem_hocbfIntersectionSafeSet_of_filter`, `mem_hocbfIntersectionSafeSet_of_hasRelativeDegree`,
     `mem_cbfSafeSet_of_hocbf_filter`), and intended-domain non-vacuity witness
     (`hocbf_theorem_nonvacuous`).
3. **Relative-degree-one specialization (`\label{sec:RD1}`)**:
   - Auxiliary functions `rd1Psi0` and `rd1Psi1`, algebraic reformulation
     `rd1Psi1_eq_add_sub_one_smul`, single-inequality equivalence `rd1Psi1_nonneg_iff`, and
     forward invariance `mem_cbfSafeSet_of_rd1Psi1_nonneg`.
   - Exponential lower bound `cbf_geometric_lower_bound`, nonnegativity preservation
     `cbf_nonneg_of_geometric_step` (`\label{eq:cbf_dt_v2}`), and strict positivity preservation
     `cbf_pos_of_geometric_step`.
4. **Convex polytopic constraints (Section III-B)**:
   - Polytopic constraint set `polytopicSet A b = {x | A *ᵥ x ≤ b}`, bridges to canonical
     `TauCeti.polyhedron` and `TauCeti.IsConvexPolyhedron`, convexity `convex_polytopicSet` and
     explicit disproof `not_exists_nonconvex_polytopicSet` of `main.tex` line 618, affine CBF
     superlevel bridge `polytopicSet_eq_cbfSafeSet`, and 2D position-velocity box constraint
     equivalence `mem_polytopicSet_boxPolytope_iff`.

## Main declarations

- `Papers.arxiv_2510_01059.sampledSignal`, `Papers.arxiv_2510_01059.referenceError`,
  `Papers.arxiv_2510_01059.zohSignal`, `Papers.arxiv_2510_01059.zohSignal_eq_of_mem_Ico`,
  `Papers.arxiv_2510_01059.closedLoopRollout`,
  `Papers.arxiv_2510_01059.closedLoopRollout_mem_of_safetyFilter`.
- `Papers.arxiv_2510_01059.cbfSafeSet`, `Papers.arxiv_2510_01059.HasRelativeDegree`,
  `Papers.arxiv_2510_01059.IsSublinearClassK`,
  `Papers.arxiv_2510_01059.hocbfTrajSeq`, `Papers.arxiv_2510_01059.hocbfPsiTraj`,
  `Papers.arxiv_2510_01059.hocbfPsiState`, `Papers.arxiv_2510_01059.hocbfPsiControl`,
  `Papers.arxiv_2510_01059.hocbfLevelSafeSet`,
  `Papers.arxiv_2510_01059.hocbfIntersectionSafeSet`,
  `Papers.arxiv_2510_01059.hocbfTrajSeq_nonneg`,
  `Papers.arxiv_2510_01059.mem_hocbfIntersectionSafeSet_of_filter`,
  `Papers.arxiv_2510_01059.mem_hocbfIntersectionSafeSet_of_hasRelativeDegree`,
  `Papers.arxiv_2510_01059.mem_cbfSafeSet_of_hocbf_filter`,
  `Papers.arxiv_2510_01059.hocbf_theorem_nonvacuous`.
- `Papers.arxiv_2510_01059.rd1Psi0`, `Papers.arxiv_2510_01059.rd1Psi1`,
  `Papers.arxiv_2510_01059.rd1Psi1_nonneg_iff`,
  `Papers.arxiv_2510_01059.mem_cbfSafeSet_of_rd1Psi1_nonneg`,
  `Papers.arxiv_2510_01059.cbf_geometric_lower_bound`,
  `Papers.arxiv_2510_01059.cbf_nonneg_of_geometric_step`,
  `Papers.arxiv_2510_01059.cbf_nonneg_of_geometric_step_nonneg`.
- `Papers.arxiv_2510_01059.polytopicSet`,
  `Papers.arxiv_2510_01059.polytopicSet_eq_tauCeti_polyhedron`,
  `Papers.arxiv_2510_01059.isConvexPolyhedron_polytopicSet`,
  `Papers.arxiv_2510_01059.convex_polytopicSet`,
  `Papers.arxiv_2510_01059.not_exists_nonconvex_polytopicSet`,
  `Papers.arxiv_2510_01059.boxPolytopeMatrix`, `Papers.arxiv_2510_01059.boxPolytopeUpperRHS`,
  `Papers.arxiv_2510_01059.mem_polytopicSet_boxPolytope_iff`.

## Source correspondence

In `main.tex` (`arXiv:2510.01059v1`):
- `\label{sec:problem}`, `\label{fig:CT_cbf_blk_diag}` (lines 277–371): `sampledSignal`,
  `referenceError`, `tsum_norm_sub_eq_tsum_norm_referenceError`, `zohSignal`,
  `zohSignal_eq_of_mem_Ico`, `sampledSignal_zohSignal`, `closedLoopRollout`,
  `closedLoopRollout_mem_of_safetyFilter`, `isPositiveInvariantSet_closedLoopStep`,
  `isControlInvariantSet_of_safetyFilter`.
- `\label{sec:cbf}`, `\label{eq:gen_sys}`, `\label{theo:CBF_theorem}` (lines 384–494):
  `cbfSafeSet`, `HasRelativeDegree`, `IsSublinearClassK`, `trajForwardDiff`, `stepForwardDiff`,
  `autForwardDiff`, `hocbfTrajSeq`, `hocbfPsiTraj`, `hocbfPsiState`, `hocbfPsiControl`,
  `hocbfLevelSafeSet`, `hocbfIntersectionSafeSet`, `hocbfTrajSeq_nonneg`, `hocbfPsiTraj_nonneg`,
  `mem_hocbfIntersectionSafeSet_of_filter`, `mem_hocbfIntersectionSafeSet_of_hasRelativeDegree`,
  `mem_cbfSafeSet_of_hocbf_filter`, `hocbf_theorem_nonvacuous`.
- `\label{sec:RD1}`, `\label{eq:cbf_dt_v2}` (lines 495–550): `rd1Psi0`, `rd1Psi1`,
  `rd1Psi1_eq_add_sub_one_smul`, `rd1Psi1_nonneg_iff`, `mem_cbfSafeSet_of_rd1Psi1_nonneg`,
  `cbf_geometric_lower_bound`, `cbf_nonneg_of_geometric_step`,
  `cbf_nonneg_of_geometric_step_nonneg`, `cbf_pos_of_geometric_step`.
- Section III-B (lines 589–619): `polytopicSet`, `polytopicSet_eq_tauCeti_polyhedron`,
  `isConvexPolyhedron_polytopicSet`, `convex_polytopicSet`, `not_exists_nonconvex_polytopicSet`,
  `polytopicSet_eq_cbfSafeSet`, `boxPolytopeMatrix`, `boxPolytopeUpperRHS`,
  `mem_polytopicSet_boxPolytope_iff`.
-/

public section

namespace Papers.arxiv_2510_01059

open Matrix Set

/-! ### 1. Sampled-data control architecture and zero-order hold -/

section SampledDataControl

variable {X Y U : Type*}

/-- Uniform periodic sampling of a continuous-time signal `x : ℝ → X` at sampling period `T_s : ℝ`:
$x_k = x(k T_s)$ for $k \in \mathbb{N}$. -/
def sampledSignal (T_s : ℝ) (x : ℝ → X) (k : ℕ) : X :=
  x ((k : ℝ) * T_s)

/-- Function-level definitional identity for `sampledSignal`. -/
theorem sampledSignal_def (T_s : ℝ) (x : ℝ → X) :
    sampledSignal T_s x = fun k : ℕ ↦ x ((k : ℝ) * T_s) := by rfl

@[simp, grind =]
lemma sampledSignal_apply (T_s : ℝ) (x : ℝ → X) (k : ℕ) :
    sampledSignal T_s x k = x ((k : ℝ) * T_s) := by rfl

lemma sampledSignal_zero (T_s : ℝ) (x : ℝ → X) :
    sampledSignal T_s x 0 = x 0 := by
  simp [sampledSignal]

/-- Discrete-time reference tracking error $e_k = r_k - y_k$ at sampling instant
$k \in \mathbb{N}$. -/
def referenceError [Sub Y] (r y : ℕ → Y) (k : ℕ) : Y :=
  r k - y k

/-- Function-level definitional identity for `referenceError`. -/
theorem referenceError_def [Sub Y] (r y : ℕ → Y) :
    referenceError r y = fun k : ℕ ↦ r k - y k := by rfl

@[simp, grind =]
lemma referenceError_apply [Sub Y] (r y : ℕ → Y) (k : ℕ) :
    referenceError r y k = r k - y k := by rfl

/-- The cumulative tracking objective $\sum_{k=0}^\infty \lVert r_k - y_k \rVert$ equals
$\sum_{k=0}^\infty \lVert e_k \rVert$ for $e_k = r_k - y_k$. -/
theorem tsum_norm_sub_eq_tsum_norm_referenceError [SeminormedAddCommGroup Y] (r y : ℕ → Y) :
    (∑' (k : ℕ), ‖r k - y k‖) = ∑' (k : ℕ), ‖referenceError r y k‖ := by rfl

/-- Continuous-time zero-order hold (ZOH) signal generated from a discrete-time sequence
`u : ℕ → U` with sample time `T_s : ℝ`, mapping $t \in \mathbb{R}$ to
$u_{\lfloor t / T_s \rfloor_+}$. -/
noncomputable def zohSignal (T_s : ℝ) (u : ℕ → U) (t : ℝ) : U :=
  u ⌊t / T_s⌋₊

/-- Function-level definitional identity for `zohSignal`. -/
theorem zohSignal_def (T_s : ℝ) (u : ℕ → U) :
    zohSignal T_s u = fun t : ℝ ↦ u ⌊t / T_s⌋₊ := by rfl

@[simp, grind =]
lemma zohSignal_apply (T_s : ℝ) (u : ℕ → U) (t : ℝ) :
    zohSignal T_s u t = u ⌊t / T_s⌋₊ := by rfl

/-- On each half-open sampling interval $[k T_s, (k + 1) T_s)$ with $T_s > 0$, the zero-order hold
signal `zohSignal T_s u t` is constant and equal to $u_k$. -/
theorem zohSignal_eq_of_mem_Ico {T_s : ℝ} (hT : 0 < T_s) (u : ℕ → U) (k : ℕ)
    {t : ℝ} (ht : t ∈ Ico ((k : ℝ) * T_s) (((k + 1 : ℕ) : ℝ) * T_s)) :
    zohSignal T_s u t = u k := by
  rw [zohSignal_apply]
  congr 1
  have hlo : (k : ℝ) ≤ t / T_s := (le_div_iff₀ hT).mpr ht.1
  have hhi : t / T_s < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hT]
    simpa [Nat.cast_add, Nat.cast_one] using ht.2
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hlo)).mpr ⟨hlo, hhi⟩

/-- Sampling the zero-order hold signal `zohSignal T_s u` at period $T_s > 0$ recovers the original
discrete-time control sequence $u_k$ for all $k \in \mathbb{N}$. -/
theorem sampledSignal_zohSignal {T_s : ℝ} (hT : 0 < T_s) (u : ℕ → U) (k : ℕ) :
    sampledSignal T_s (zohSignal T_s u) k = u k := by
  refine zohSignal_eq_of_mem_Ico hT u k ⟨le_rfl, ?_⟩
  push_cast
  linarith

/-- Closed-loop discrete-time state trajectory generated by applying safety filter
`f_cbf : U → X → U` to a requested control sequence `u_r : ℕ → U` under state transition
`f : X → U → X`, defined on the canonical `Dynamics.stateRollout` carrier. -/
def closedLoopRollout (f : X → U → X) (f_cbf : U → X → U) (x₀ : X) (u_r : ℕ → U) : ℕ → X :=
  Dynamics.stateRollout (fun _ x u_rk ↦ f x (f_cbf u_rk x)) x₀ u_r

/-- Definitional bridge from `closedLoopRollout` to `Dynamics.stateRollout`. -/
theorem closedLoopRollout_def (f : X → U → X) (f_cbf : U → X → U) (x₀ : X) (u_r : ℕ → U) :
    closedLoopRollout f f_cbf x₀ u_r =
      Dynamics.stateRollout (fun _ x u_rk ↦ f x (f_cbf u_rk x)) x₀ u_r := by rfl

@[simp, grind =]
lemma closedLoopRollout_zero (f : X → U → X) (f_cbf : U → X → U) (x₀ : X) (u_r : ℕ → U) :
    closedLoopRollout f f_cbf x₀ u_r 0 = x₀ := by rfl

@[simp, grind =]
lemma closedLoopRollout_succ (f : X → U → X) (f_cbf : U → X → U) (x₀ : X) (u_r : ℕ → U)
    (k : ℕ) :
    closedLoopRollout f f_cbf x₀ u_r (k + 1) =
      f (closedLoopRollout f f_cbf x₀ u_r k)
        (f_cbf (u_r k) (closedLoopRollout f f_cbf x₀ u_r k)) := by rfl

/-- If the safety filter `f_cbf` maps every state $x \in \mathcal{C}$ and requested input $u_r$ to a
control input keeping $f(x, f_{\mathrm{cbf}}(u_r, x)) \in \mathcal{C}$, then for every requested
input $u_r$, $\mathcal{C}$ is a positive invariant set (`Dynamics.IsPositiveInvariantSet`) of the
filtered transition map $x \mapsto f(x, f_{\mathrm{cbf}}(u_r, x))$. -/
theorem isPositiveInvariantSet_closedLoopStep {f : X → U → X} {f_cbf : U → X → U} {C : Set X}
    (hf : ∀ x ∈ C, ∀ u_rk : U, f x (f_cbf u_rk x) ∈ C) (u_rk : U) :
    Dynamics.IsPositiveInvariantSet (fun x ↦ f x (f_cbf u_rk x)) univ C :=
  ⟨subset_univ C, fun x hx ↦ hf x hx u_rk⟩

/-- Existence of a safety filter `f_cbf` on $\mathcal{C}$ implies that $\mathcal{C}$ is a control
invariant set (`Dynamics.IsControlInvariantSet`) for the discrete-time system `f`. -/
theorem isControlInvariantSet_of_safetyFilter [Nonempty U] {f : X → U → X} {f_cbf : U → X → U}
    {C : Set X} (hf : ∀ x ∈ C, ∀ u_rk : U, f x (f_cbf u_rk x) ∈ C) :
    Dynamics.IsControlInvariantSet f univ univ C := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  exact ⟨subset_univ C, fun x hx ↦ ⟨f_cbf u₀ x, trivial, hf x hx u₀⟩⟩

/-- **Safety-filter forward invariance**: if $x_0 \in \mathcal{C}$ and `f_cbf` enforces one-step
invariance of $\mathcal{C}$ for every requested input $u_{\mathrm{r}, k}$, then the closed-loop
trajectory `closedLoopRollout f f_cbf x₀ u_r` remains in $\mathcal{C}$ for all $k \ge 0$. -/
theorem closedLoopRollout_mem_of_safetyFilter {f : X → U → X} {f_cbf : U → X → U} {C : Set X}
    {x₀ : X} (hx₀ : x₀ ∈ C) (hf : ∀ x ∈ C, ∀ u_rk : U, f x (f_cbf u_rk x) ∈ C)
    (u_r : ℕ → U) (k : ℕ) :
    closedLoopRollout f f_cbf x₀ u_r k ∈ C := by
  induction k with
  | zero => exact hx₀
  | succ k ih => exact hf _ ih (u_r k)

end SampledDataControl

/-! ### 2. High-order discrete-time control barrier functions -/

section HighOrderCBF

variable {X U p : Type*}

/-- The desired safe set $\mathcal{C}_s = \{x \in X : h(x) \ge 0\}$ associated with a vector-valued
control barrier function $h : X \to (p \to \mathbb{R})$, where $h(x) \ge 0$ holds componentwise. -/
def cbfSafeSet (h : X → p → ℝ) : Set X :=
  {x : X | 0 ≤ h x}

/-- Set-comprehension definition of `cbfSafeSet`. -/
theorem cbfSafeSet_def (h : X → p → ℝ) :
    cbfSafeSet h = {x : X | 0 ≤ h x} := by rfl

@[simp, grind =]
lemma mem_cbfSafeSet_iff {h : X → p → ℝ} {x : X} :
    x ∈ cbfSafeSet h ↔ ∀ i : p, 0 ≤ h x i := by exact Iff.rfl

/-- Discrete-time forward difference operator $\Delta[p(x_k)] = p(x_{k+1}) - p(x_k)$ along a state
trajectory `x : ℕ → X`. -/
def trajForwardDiff (φ : X → ℝ) (x : ℕ → X) (k : ℕ) : ℝ :=
  φ (x (k + 1)) - φ (x k)

/-- Definitional identity for `trajForwardDiff`. -/
theorem trajForwardDiff_def (φ : X → ℝ) (x : ℕ → X) :
    trajForwardDiff φ x = fun k : ℕ ↦ φ (x (k + 1)) - φ (x k) := by rfl

@[simp, grind =]
lemma trajForwardDiff_apply (φ : X → ℝ) (x : ℕ → X) (k : ℕ) :
    trajForwardDiff φ x k = φ (x (k + 1)) - φ (x k) := by rfl

/-- One-step controlled forward difference $\Delta_f \varphi(x, u) = \varphi(f(x, u)) - \varphi(x)$
for transition map `f : X → U → X`. -/
def stepForwardDiff (f : X → U → X) (φ : X → ℝ) (x : X) (u : U) : ℝ :=
  φ (f x u) - φ x

/-- Definitional identity for `stepForwardDiff`. -/
theorem stepForwardDiff_def (f : X → U → X) (φ : X → ℝ) :
    stepForwardDiff f φ = fun x u ↦ φ (f x u) - φ x := by rfl

@[simp, grind =]
lemma stepForwardDiff_apply (f : X → U → X) (φ : X → ℝ) (x : X) (u : U) :
    stepForwardDiff f φ x u = φ (f x u) - φ x := by rfl

/-- Autonomous one-step forward difference $\Delta_g \varphi(x) = \varphi(g(x)) - \varphi(x)$ for a
state-only propagation map `g : X → X`. -/
def autForwardDiff (g : X → X) (φ : X → ℝ) (x : X) : ℝ :=
  φ (g x) - φ x

/-- Definitional identity for `autForwardDiff`. -/
theorem autForwardDiff_def (g : X → X) (φ : X → ℝ) :
    autForwardDiff g φ = fun x ↦ φ (g x) - φ x := by rfl

@[simp, grind =]
lemma autForwardDiff_apply (g : X → X) (φ : X → ℝ) (x : X) :
    autForwardDiff g φ x = φ (g x) - φ x := by rfl

/-- Along `Dynamics.stateRollout (fun _ ↦ f) x₀ u`, the trajectory forward difference
`trajForwardDiff φ` coincides with `stepForwardDiff f φ`. -/
theorem trajForwardDiff_stateRollout (f : X → U → X) (φ : X → ℝ) (x₀ : X) (u : ℕ → U) (k : ℕ) :
    trajForwardDiff φ (Dynamics.stateRollout (fun _ ↦ f) x₀ u) k =
      stepForwardDiff f φ (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) (u k) := by rfl

/-- General discrete-time nonlinear relative degree (`main.tex` line 413): an output map
$\varphi : X \to Y$ has relative degree $\rho \in \mathbb{N}$ with respect to input $u$ under
$x_{k+1} = f(x_k, u_k)$ when $\rho > 0$, $\varphi(x_{k+q})$ is independent of the control sequence
for all $q < \rho$, and $\varphi(x_{k+\rho})$ depends explicitly on the initial input $u_k$. -/
def HasRelativeDegree {Y : Type*} (f : X → U → X) (φ : X → Y) (ρ : ℕ) : Prop :=
  0 < ρ ∧
    (∀ q < ρ, ∀ (x : X) (u₁ u₂ : ℕ → U),
      φ (Dynamics.stateRollout (fun _ ↦ f) x u₁ q) =
        φ (Dynamics.stateRollout (fun _ ↦ f) x u₂ q)) ∧
    ∃ (x : X) (u₁ u₂ : ℕ → U),
      (∀ t ≥ 1, u₁ t = u₂ t) ∧
      φ (Dynamics.stateRollout (fun _ ↦ f) x u₁ ρ) ≠
        φ (Dynamics.stateRollout (fun _ ↦ f) x u₂ ρ)

/-- Definitional characterization of `HasRelativeDegree`. -/
theorem hasRelativeDegree_def {Y : Type*} (f : X → U → X) (φ : X → Y) (ρ : ℕ) :
    HasRelativeDegree f φ ρ =
      (0 < ρ ∧
        (∀ q < ρ, ∀ (x : X) (u₁ u₂ : ℕ → U),
          φ (Dynamics.stateRollout (fun _ ↦ f) x u₁ q) =
            φ (Dynamics.stateRollout (fun _ ↦ f) x u₂ q)) ∧
        ∃ (x : X) (u₁ u₂ : ℕ → U),
          (∀ t ≥ 1, u₁ t = u₂ t) ∧
          φ (Dynamics.stateRollout (fun _ ↦ f) x u₁ ρ) ≠
            φ (Dynamics.stateRollout (fun _ ↦ f) x u₂ ρ)) := by rfl

@[simp, grind =]
lemma hasRelativeDegree_iff {Y : Type*} {f : X → U → X} {φ : X → Y} {ρ : ℕ} :
    HasRelativeDegree f φ ρ ↔
      0 < ρ ∧
        (∀ q < ρ, ∀ (x : X) (u₁ u₂ : ℕ → U),
          φ (Dynamics.stateRollout (fun _ ↦ f) x u₁ q) =
            φ (Dynamics.stateRollout (fun _ ↦ f) x u₂ q)) ∧
        ∃ (x : X) (u₁ u₂ : ℕ → U),
          (∀ t ≥ 1, u₁ t = u₂ t) ∧
          φ (Dynamics.stateRollout (fun _ ↦ f) x u₁ ρ) ≠
            φ (Dynamics.stateRollout (fun _ ↦ f) x u₂ ρ) := by exact Iff.rfl

/-- A class-$\mathcal{K}$ function (`ODE.IsClassK α`) satisfying the discrete-time sublinearity
condition $\alpha(r) < r$ for all $r > 0$ (`main.tex` line 455). -/
def IsSublinearClassK (α : ℝ → ℝ) : Prop :=
  ODE.IsClassK α ∧ ∀ r > 0, α r < r

/-- Definitional characterization of `IsSublinearClassK`. -/
theorem isSublinearClassK_def (α : ℝ → ℝ) :
    IsSublinearClassK α = (ODE.IsClassK α ∧ ∀ r > 0, α r < r) := by rfl

@[simp, grind =]
lemma isSublinearClassK_iff {α : ℝ → ℝ} :
    IsSublinearClassK α ↔ ODE.IsClassK α ∧ ∀ r > 0, α r < r := by exact Iff.rfl

/-- A sublinear class-$\mathcal{K}$ function maps $0$ to $0$. -/
theorem IsSublinearClassK.map_zero {α : ℝ → ℝ} (hα : IsSublinearClassK α) : α 0 = 0 :=
  hα.1.2.1

/-- A sublinear class-$\mathcal{K}$ function maps strictly positive reals into $(0, r)$. -/
theorem IsSublinearClassK.pos_of_pos {α : ℝ → ℝ} (hα : IsSublinearClassK α) {r : ℝ} (hr : 0 < r) :
    0 < α r := by
  rw [← hα.map_zero]
  exact hα.1.2.2 le_rfl (le_of_lt hr) hr

/-- For any sublinear class-$\mathcal{K}$ function $\alpha$ and $r \ge 0$, $r - \alpha(r) \ge 0$. -/
theorem IsSublinearClassK.self_sub_nonneg {α : ℝ → ℝ} (hα : IsSublinearClassK α) {r : ℝ}
    (hr : 0 ≤ r) :
    0 ≤ r - α r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [hα.map_zero]
  · linarith [hα.2 r hpos]

/-- For any sublinear class-$\mathcal{K}$ function $\alpha$ and $r > 0$, $r - \alpha(r) > 0$. -/
theorem IsSublinearClassK.self_sub_pos {α : ℝ → ℝ} (hα : IsSublinearClassK α) {r : ℝ}
    (hr : 0 < r) :
    0 < r - α r :=
  sub_pos.mpr (hα.2 r hr)

/-- Every linear map $r \mapsto \lambda r$ with $\lambda \in (0, 1)$ is a sublinear
class-$\mathcal{K}$ function (`IsSublinearClassK`). -/
theorem isSublinearClassK_linear {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1) :
    IsSublinearClassK (fun r : ℝ ↦ lam * r) := by
  refine ⟨⟨(continuous_const.mul continuous_id).continuousOn, mul_zero lam,
    fun a _ b _ hab ↦ mul_lt_mul_of_pos_left hab hlam₀⟩, fun r hr ↦ ?_⟩
  nlinarith

/-- Recursive high-order discrete-time auxiliary barrier sequence $\psi_j(k)$ along a scalar base
sequence $\nu : \mathbb{N} \to \mathbb{R}$ with level-indexed class-$\mathcal{K}$ functions
$\alpha_j : \mathbb{R} \to \mathbb{R}$:
$\psi_0(k) = \nu_k$ and $\psi_{j+1}(k) = \psi_j(k + 1) - \psi_j(k) + \alpha_j(\psi_j(k))$. -/
def hocbfTrajSeq (α : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => ν k
  | j + 1, k => hocbfTrajSeq α ν j (k + 1) - hocbfTrajSeq α ν j k + α j (hocbfTrajSeq α ν j k)

@[simp, grind =]
lemma hocbfTrajSeq_zero (α : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) (k : ℕ) :
    hocbfTrajSeq α ν 0 k = ν k := by rfl

@[simp, grind =]
lemma hocbfTrajSeq_succ (α : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) (j k : ℕ) :
    hocbfTrajSeq α ν (j + 1) k =
      hocbfTrajSeq α ν j (k + 1) - hocbfTrajSeq α ν j k + α j (hocbfTrajSeq α ν j k) := by rfl

/-- Rearranged one-step lower bound for `hocbfTrajSeq`: $\psi_{j+1}(k) \ge 0$ is equivalent to
$\psi_j(k + 1) \ge \psi_j(k) - \alpha_j(\psi_j(k))$. -/
theorem hocbfTrajSeq_succ_nonneg_iff (α : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) (j k : ℕ) :
    0 ≤ hocbfTrajSeq α ν (j + 1) k ↔
      hocbfTrajSeq α ν j k - α j (hocbfTrajSeq α ν j k) ≤ hocbfTrajSeq α ν j (k + 1) := by
  rw [hocbfTrajSeq_succ]
  constructor <;> intro h <;> linarith

/-- One-step level propagation for `hocbfTrajSeq`: if $\alpha_j$ is a sublinear class-$\mathcal{K}$
function, $\psi_j(k) \ge 0$, and $\psi_{j+1}(k) \ge 0$, then $\psi_j(k + 1) \ge 0$. -/
theorem hocbfTrajSeq_step_nonneg {α : ℕ → ℝ → ℝ} {ν : ℕ → ℝ} {j k : ℕ}
    (hα : IsSublinearClassK (α j)) (hj : 0 ≤ hocbfTrajSeq α ν j k)
    (hsucc : 0 ≤ hocbfTrajSeq α ν (j + 1) k) :
    0 ≤ hocbfTrajSeq α ν j (k + 1) :=
  le_trans (hα.self_sub_nonneg hj) ((hocbfTrajSeq_succ_nonneg_iff α ν j k).mp hsucc)

/-- **High-order discrete-time CBF invariance along a trajectory (with distinct class-$\mathcal{K}$
functions per level)**: if $\alpha_j$ satisfies `IsSublinearClassK` for all $j < \rho$,
$\psi_j(0) \ge 0$ for all $j < \rho$, and the top-level CBF condition $\psi_\rho(k) \ge 0$ holds for
all $k \in \mathbb{N}$, then $\psi_j(k) \ge 0$ for all $k \in \mathbb{N}$ and all $j \le \rho$. -/
theorem hocbfTrajSeq_nonneg {α : ℕ → ℝ → ℝ} {ν : ℕ → ℝ} {ρ : ℕ}
    (hα : ∀ j < ρ, IsSublinearClassK (α j))
    (hinit : ∀ j < ρ, 0 ≤ hocbfTrajSeq α ν j 0)
    (hfilter : ∀ k : ℕ, 0 ≤ hocbfTrajSeq α ν ρ k) :
    ∀ k : ℕ, ∀ j ≤ ρ, 0 ≤ hocbfTrajSeq α ν j k := by
  intro k
  induction k with
  | zero =>
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact hfilter 0
    · exact hinit j hlt
  | succ k ih =>
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact hfilter (k + 1)
    · exact hocbfTrajSeq_step_nonneg (hα j hlt) (ih j hlt.le) (ih (j + 1) hlt)

/-- Auxiliary barrier sequence $\psi_{j, i}(x_k)$ for the $i$-th constraint $h_i(x_k)$ with a
common class-$\mathcal{K}$ function $\alpha : \mathbb{R} \to \mathbb{R}$ along trajectory
`x : ℕ → X`. -/
def hocbfPsiTraj (α : ℝ → ℝ) (h : X → p → ℝ) (i : p) (x : ℕ → X) (j k : ℕ) : ℝ :=
  hocbfTrajSeq (fun _ ↦ α) (fun t ↦ h (x t) i) j k

/-- Definitional identity for `hocbfPsiTraj`. -/
theorem hocbfPsiTraj_def (α : ℝ → ℝ) (h : X → p → ℝ) (i : p) (x : ℕ → X) :
    hocbfPsiTraj α h i x = hocbfTrajSeq (fun _ ↦ α) (fun t ↦ h (x t) i) := by rfl

@[simp, grind =]
lemma hocbfPsiTraj_zero (α : ℝ → ℝ) (h : X → p → ℝ) (i : p) (x : ℕ → X) (k : ℕ) :
    hocbfPsiTraj α h i x 0 k = h (x k) i := by rfl

@[simp, grind =]
lemma hocbfPsiTraj_succ (α : ℝ → ℝ) (h : X → p → ℝ) (i : p) (x : ℕ → X) (j k : ℕ) :
    hocbfPsiTraj α h i x (j + 1) k =
      trajForwardDiff (fun z ↦ z) (hocbfPsiTraj α h i x j) k +
        α (hocbfPsiTraj α h i x j k) := by rfl

/-- Multi-constraint trajectory invariance under high-order discrete-time CBF conditions: if
`IsSublinearClassK α`, $\psi_{j, i}(x_0) \ge 0$ for all $i : p$ and $j < \rho_i$, and
$\psi_{\rho_i, i}(x_k) \ge 0$ for all $k \in \mathbb{N}$ and $i : p$, then $\psi_{j, i}(x_k) \ge 0$
for all $k \in \mathbb{N}$, $i : p$, and $j \le \rho_i$ (and in particular
$x_k \in \mathcal{C}_s$). -/
theorem hocbfPsiTraj_nonneg {α : ℝ → ℝ} {h : X → p → ℝ} {ρ : p → ℕ} {x : ℕ → X}
    (hα : IsSublinearClassK α)
    (hinit : ∀ i : p, ∀ j < ρ i, 0 ≤ hocbfPsiTraj α h i x j 0)
    (hfilter : ∀ k : ℕ, ∀ i : p, 0 ≤ hocbfPsiTraj α h i x (ρ i) k) :
    (∀ k : ℕ, ∀ i : p, ∀ j ≤ ρ i, 0 ≤ hocbfPsiTraj α h i x j k) ∧
      ∀ k : ℕ, x k ∈ cbfSafeSet h := by
  have hall : ∀ k : ℕ, ∀ i : p, ∀ j ≤ ρ i, 0 ≤ hocbfPsiTraj α h i x j k := fun k i ↦
    hocbfTrajSeq_nonneg (fun _ _ ↦ hα) (hinit i) (fun t ↦ hfilter t i) k
  exact ⟨hall, fun k i ↦ hall k i 0 (Nat.zero_le (ρ i))⟩

/-- State-space auxiliary barrier function $\psi_{j, i}(x)$ for $0 \le j < \rho_i$, defined
recursively along the input-independent state propagation map `g : X → X`:
$\psi_{0, i}(x) = h_i(x)$ and
$\psi_{j+1, i}(x) = \Delta_g[\psi_{j, i}(x)] + \alpha(\psi_{j, i}(x))$. -/
def hocbfPsiState (α : ℝ → ℝ) (g : X → X) (h_i : X → ℝ) : ℕ → X → ℝ
  | 0, x => h_i x
  | j + 1, x => hocbfPsiState α g h_i j (g x) - hocbfPsiState α g h_i j x +
      α (hocbfPsiState α g h_i j x)

@[simp, grind =]
lemma hocbfPsiState_zero (α : ℝ → ℝ) (g : X → X) (h_i : X → ℝ) (x : X) :
    hocbfPsiState α g h_i 0 x = h_i x := by rfl

@[simp, grind =]
lemma hocbfPsiState_succ (α : ℝ → ℝ) (g : X → X) (h_i : X → ℝ) (j : ℕ) (x : X) :
    hocbfPsiState α g h_i (j + 1) x =
      autForwardDiff g (hocbfPsiState α g h_i j) x + α (hocbfPsiState α g h_i j x) := by rfl

/-- Control-dependent auxiliary barrier function $\psi_{\rho_i, i}(x, u)$ at relative-degree level
$\rho_i \ge 1$ under controlled dynamics $x_{k+1} = f(x_k, u_k)$:
$\psi_{\rho_i, i}(x, u) = \psi_{\rho_i - 1, i}(f(x, u)) - \psi_{\rho_i - 1, i}(x)
+ \alpha(\psi_{\rho_i - 1, i}(x))$. -/
def hocbfPsiControl (α : ℝ → ℝ) (f : X → U → X) (g : X → X) (h_i : X → ℝ) (ρ_i : ℕ)
    (x : X) (u : U) : ℝ :=
  stepForwardDiff f (hocbfPsiState α g h_i (ρ_i - 1)) x u +
    α (hocbfPsiState α g h_i (ρ_i - 1) x)

/-- Definitional identity for `hocbfPsiControl`. -/
theorem hocbfPsiControl_def (α : ℝ → ℝ) (f : X → U → X) (g : X → X) (h_i : X → ℝ) (ρ_i : ℕ) :
    hocbfPsiControl α f g h_i ρ_i = fun x u ↦
      stepForwardDiff f (hocbfPsiState α g h_i (ρ_i - 1)) x u +
        α (hocbfPsiState α g h_i (ρ_i - 1) x) := by rfl

@[simp, grind =]
lemma hocbfPsiControl_apply (α : ℝ → ℝ) (f : X → U → X) (g : X → X) (h_i : X → ℝ) (ρ_i : ℕ)
    (x : X) (u : U) :
    hocbfPsiControl α f g h_i ρ_i x u =
      hocbfPsiState α g h_i (ρ_i - 1) (f x u) - hocbfPsiState α g h_i (ρ_i - 1) x +
        α (hocbfPsiState α g h_i (ρ_i - 1) x) := by rfl

/-- The $(j, i)$-th auxiliary superlevel set
$\mathcal{C}_{j, i} = \{x \in X : \psi_{j, i}(x) \ge 0\}$. -/
def hocbfLevelSafeSet (α : ℝ → ℝ) (g : X → X) (h : X → p → ℝ) (i : p) (j : ℕ) : Set X :=
  {x : X | 0 ≤ hocbfPsiState α g (fun z ↦ h z i) j x}

/-- Set-comprehension definition of `hocbfLevelSafeSet`. -/
theorem hocbfLevelSafeSet_def (α : ℝ → ℝ) (g : X → X) (h : X → p → ℝ) (i : p) (j : ℕ) :
    hocbfLevelSafeSet α g h i j = {x : X | 0 ≤ hocbfPsiState α g (fun z ↦ h z i) j x} := by rfl

@[simp, grind =]
lemma mem_hocbfLevelSafeSet_iff {α : ℝ → ℝ} {g : X → X} {h : X → p → ℝ} {i : p} {j : ℕ} {x : X} :
    x ∈ hocbfLevelSafeSet α g h i j ↔ 0 ≤ hocbfPsiState α g (fun z ↦ h z i) j x := by exact Iff.rfl

/-- The intersection safe set
$\mathcal{C} = \bigcap_{i=1}^p \bigcap_{j=0}^{\rho_i - 1} \mathcal{C}_{j, i}$
of all auxiliary superlevel sets below the relative degrees $\rho_i$. -/
def hocbfIntersectionSafeSet (α : ℝ → ℝ) (g : X → X) (h : X → p → ℝ) (ρ : p → ℕ) : Set X :=
  ⋂ i : p, ⋂ j < ρ i, hocbfLevelSafeSet α g h i j

/-- Set-comprehension definition of `hocbfIntersectionSafeSet`. -/
theorem hocbfIntersectionSafeSet_def (α : ℝ → ℝ) (g : X → X) (h : X → p → ℝ) (ρ : p → ℕ) :
    hocbfIntersectionSafeSet α g h ρ = ⋂ i : p, ⋂ j < ρ i, hocbfLevelSafeSet α g h i j := by rfl

@[simp, grind =]
lemma mem_hocbfIntersectionSafeSet_iff {α : ℝ → ℝ} {g : X → X} {h : X → p → ℝ} {ρ : p → ℕ}
    {x : X} :
    x ∈ hocbfIntersectionSafeSet α g h ρ ↔
      ∀ i : p, ∀ j < ρ i, 0 ≤ hocbfPsiState α g (fun z ↦ h z i) j x := by
  simp [hocbfIntersectionSafeSet]

/-- When every constraint has positive relative degree ($\rho_i \ge 1$ for all $i : p$), the
intersection safe set $\mathcal{C}$ is contained in the desired safe set
$\mathcal{C}_s = \{x : h(x) \ge 0\}$. -/
theorem hocbfIntersectionSafeSet_subset_cbfSafeSet {α : ℝ → ℝ} {g : X → X} {h : X → p → ℝ}
    {ρ : p → ℕ} (hρ : ∀ i : p, 0 < ρ i) :
    hocbfIntersectionSafeSet α g h ρ ⊆ cbfSafeSet h := by
  intro x hx i
  rw [mem_hocbfIntersectionSafeSet_iff] at hx
  exact hx i 0 (hρ i)

/-- **Forward invariance of the high-order discrete-time CBF safe set $\mathcal{C}$**:
let $x_{k+1} = f(x_k, u_k)$ be a discrete-time trajectory (`Dynamics.stateRollout`) where each
constraint $h_i$ satisfies $\psi_{j, i}(f(x, u)) = \psi_{j, i}(g(x))$ independently of $u$ for
all $j < \rho_i - 1$. If $\alpha$ is a sublinear class-$\mathcal{K}$ function,
$x_0 \in \mathcal{C}$, and at each step $k \ge 0$ the control $u_k$ satisfies the safety filter
inequality $\psi_{\rho_i, i}(x_k, u_k) \ge 0$ for all $i : p$, then $x_k \in \mathcal{C}$
for all $k \ge 0$. -/
theorem mem_hocbfIntersectionSafeSet_of_filter {α : ℝ → ℝ} {f : X → U → X} {g : X → X}
    {h : X → p → ℝ} {ρ : p → ℕ} {x₀ : X} {u : ℕ → U}
    (hα : IsSublinearClassK α)
    (hrel : ∀ i : p, ∀ j < ρ i - 1, ∀ x : X, ∀ v : U,
      hocbfPsiState α g (fun z ↦ h z i) j (f x v) =
        hocbfPsiState α g (fun z ↦ h z i) j (g x))
    (hx₀ : x₀ ∈ hocbfIntersectionSafeSet α g h ρ)
    (hfilter : ∀ k : ℕ, ∀ i : p,
      0 ≤ hocbfPsiControl α f g (fun z ↦ h z i) (ρ i)
        (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) (u k)) :
    ∀ k : ℕ, Dynamics.stateRollout (fun _ ↦ f) x₀ u k ∈ hocbfIntersectionSafeSet α g h ρ := by
  intro k
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [mem_hocbfIntersectionSafeSet_iff] at ih ⊢
    intro i j hj
    set xk := Dynamics.stateRollout (fun _ ↦ f) x₀ u k
    have hcur : 0 ≤ hocbfPsiState α g (fun z ↦ h z i) j xk := ih i j hj
    have hbase : 0 ≤ hocbfPsiState α g (fun z ↦ h z i) j xk -
        α (hocbfPsiState α g (fun z ↦ h z i) j xk) := hα.self_sub_nonneg hcur
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hjlt | hjeq
    · have hnext : 0 ≤ hocbfPsiState α g (fun z ↦ h z i) (j + 1) xk :=
        ih i (j + 1) (Nat.add_lt_of_lt_sub hjlt)
      rw [Dynamics.stateRollout_succ, hrel i j hjlt xk (u k)]
      rw [hocbfPsiState_succ, autForwardDiff_apply] at hnext
      linarith
    · have htop := hfilter k i
      rw [hocbfPsiControl_apply, ← hjeq] at htop
      rw [Dynamics.stateRollout_succ]
      linarith

/-- Under the hypotheses of `mem_hocbfIntersectionSafeSet_of_filter` and $\rho_i > 0$, the state
trajectory satisfies the original constraint $h(x_k) \ge 0$ ($x_k \in \mathcal{C}_s$) for all
$k \ge 0$. -/
theorem mem_cbfSafeSet_of_hocbf_filter {α : ℝ → ℝ} {f : X → U → X} {g : X → X}
    {h : X → p → ℝ} {ρ : p → ℕ} {x₀ : X} {u : ℕ → U}
    (hα : IsSublinearClassK α) (hρ : ∀ i : p, 0 < ρ i)
    (hrel : ∀ i : p, ∀ j < ρ i - 1, ∀ x : X, ∀ v : U,
      hocbfPsiState α g (fun z ↦ h z i) j (f x v) =
        hocbfPsiState α g (fun z ↦ h z i) j (g x))
    (hx₀ : x₀ ∈ hocbfIntersectionSafeSet α g h ρ)
    (hfilter : ∀ k : ℕ, ∀ i : p,
      0 ≤ hocbfPsiControl α f g (fun z ↦ h z i) (ρ i)
        (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) (u k))
    (k : ℕ) :
    Dynamics.stateRollout (fun _ ↦ f) x₀ u k ∈ cbfSafeSet h :=
  hocbfIntersectionSafeSet_subset_cbfSafeSet hρ
    (mem_hocbfIntersectionSafeSet_of_filter hα hrel hx₀ hfilter k)

private lemma iterate_const_eq_stateRollout_step {f : X → U → X} (u₀ v : U) (x : X) (k : ℕ) :
    (fun z ↦ f z u₀)^[k] (f x v) =
      Dynamics.stateRollout (fun _ ↦ f) x (fun t ↦ if t = 0 then v else u₀) (k + 1) := by
  induction k with
  | zero =>
    simp [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Dynamics.stateRollout_succ]
    simp

private lemma hocbfPsiState_iterate_indep_of_hasRelativeDegree {α : ℝ → ℝ} {f : X → U → X}
    {φ : X → ℝ} {ρ : ℕ} (hrel : HasRelativeDegree f φ ρ) (u₀ v : U) (x : X) :
    ∀ j k : ℕ, j + k + 1 < ρ →
      hocbfPsiState α (fun z ↦ f z u₀) φ j ((fun z ↦ f z u₀)^[k] (f x v)) =
        hocbfPsiState α (fun z ↦ f z u₀) φ j ((fun z ↦ f z u₀)^[k] (f x u₀)) := by
  intro j
  induction j with
  | zero =>
    intro k hk
    simp only [hocbfPsiState_zero, iterate_const_eq_stateRollout_step]
    exact hrel.2.1 (k + 1) (by omega) x _ _
  | succ j ih =>
    intro k hk
    have h1 := ih (k + 1) (by omega)
    have h0 := ih k (by omega)
    simp only [hocbfPsiState_succ, autForwardDiff_apply]
    rw [← Function.iterate_succ_apply' (fun z ↦ f z u₀) k,
      ← Function.iterate_succ_apply' (fun z ↦ f z u₀) k, h1, h0]

/-- **Theorem III.1 directly from nonlinear relative degree (`\label{theo:CBF_theorem}`)**:
if each constraint $h_i$ has relative degree $\rho_i$ (`HasRelativeDegree f (fun z ↦ h z i) (ρ i)`),
then for any reference input $u_0 \in U$ defining $g(x) = f(x, u_0)$, the lower-order auxiliary
functions $\psi_{j, i}$ ($j < \rho_i - 1$) are automatically input-independent, and any trajectory
starting in $\mathcal{C}$ whose controls satisfy $\psi_{\rho_i, i}(x_k, u_k) \ge 0$ remains in
$\mathcal{C}$ (and hence in $\mathcal{C}_s$) for all $k \ge 0$. -/
theorem mem_hocbfIntersectionSafeSet_of_hasRelativeDegree {α : ℝ → ℝ} {f : X → U → X}
    {h : X → p → ℝ} {ρ : p → ℕ} (u₀ : U) {x₀ : X} {u : ℕ → U}
    (hα : IsSublinearClassK α)
    (hrel : ∀ i : p, HasRelativeDegree f (fun z ↦ h z i) (ρ i))
    (hx₀ : x₀ ∈ hocbfIntersectionSafeSet α (fun z ↦ f z u₀) h ρ)
    (hfilter : ∀ k : ℕ, ∀ i : p,
      0 ≤ hocbfPsiControl α f (fun z ↦ f z u₀) (fun z ↦ h z i) (ρ i)
        (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) (u k)) :
    (∀ k : ℕ, Dynamics.stateRollout (fun _ ↦ f) x₀ u k ∈
        hocbfIntersectionSafeSet α (fun z ↦ f z u₀) h ρ) ∧
      ∀ k : ℕ, Dynamics.stateRollout (fun _ ↦ f) x₀ u k ∈ cbfSafeSet h := by
  have hind : ∀ i : p, ∀ j < ρ i - 1, ∀ x : X, ∀ v : U,
      hocbfPsiState α (fun z ↦ f z u₀) (fun z ↦ h z i) j (f x v) =
        hocbfPsiState α (fun z ↦ f z u₀) (fun z ↦ h z i) j (f x u₀) := fun i j hj x v ↦ by
    have hρi : 0 < ρ i := (hrel i).1
    simpa using hocbfPsiState_iterate_indep_of_hasRelativeDegree (α := α) (hrel i) u₀ v x j 0
      (by omega)
  refine ⟨mem_hocbfIntersectionSafeSet_of_filter hα hind hx₀ hfilter, fun k ↦
    mem_cbfSafeSet_of_hocbf_filter hα (fun i ↦ (hrel i).1) hind hx₀ hfilter k⟩

/-- **Intended-domain non-vacuity of Theorem III.1 (`\label{theo:CBF_theorem}`)**:
the discrete-time double integrator $x_{k+1} = [x_{1,k} + x_{2,k},\; x_{2,k} + u_k]^\top$ with
position barrier $h(x) = [x_1]$, relative degree $\rho = 2$, and sublinear class-$\mathcal{K}$
function $\alpha(r) = \frac{1}{2} r$ jointly satisfies every hypothesis of
`mem_hocbfIntersectionSafeSet_of_hasRelativeDegree` from $x_0 = [1, 0]^\top$ under
$u_k \equiv 0$. -/
theorem hocbf_theorem_nonvacuous :
    let f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun x u ↦ ![x 0 + x 1, x 1 + u]
    let h : (Fin 2 → ℝ) → Fin 1 → ℝ := fun x _ ↦ x 0
    let α : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * r
    let ρ : Fin 1 → ℕ := fun _ ↦ 2
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let u : ℕ → ℝ := fun _ ↦ 0
    IsSublinearClassK α ∧
      (∀ i : Fin 1, HasRelativeDegree f (fun z ↦ h z i) (ρ i)) ∧
      x₀ ∈ hocbfIntersectionSafeSet α (fun z ↦ f z 0) h ρ ∧
      (∀ k : ℕ, ∀ i : Fin 1,
        0 ≤ hocbfPsiControl α f (fun z ↦ f z 0) (fun z ↦ h z i) (ρ i)
          (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) (u k)) := by
  dsimp only
  set f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun x u ↦ ![x 0 + x 1, x 1 + u]
  set h : (Fin 2 → ℝ) → Fin 1 → ℝ := fun x _ ↦ x 0
  set α : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * r
  set ρ : Fin 1 → ℕ := fun _ ↦ 2
  set x₀ : Fin 2 → ℝ := ![1, 0]
  set u : ℕ → ℝ := fun _ ↦ 0
  have hα : IsSublinearClassK α := isSublinearClassK_linear (by norm_num) (by norm_num)
  have hrel : ∀ i : Fin 1, HasRelativeDegree f (fun z ↦ h z i) (ρ i) := by
    intro i
    refine ⟨by norm_num, fun q hq x u₁ u₂ ↦ ?_, ?_⟩
    · interval_cases q
      · rfl
      · simp [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, f, h]
    · refine ⟨![0, 0], fun t ↦ if t = 0 then 1 else 0, fun _ ↦ 0,
        fun t ht ↦ by simp [show t ≠ 0 by omega], ?_⟩
      change h (Dynamics.stateRollout (fun _ ↦ f) ![0, 0] (fun t ↦ if t = 0 then 1 else 0) 2) i ≠
        h (Dynamics.stateRollout (fun _ ↦ f) ![0, 0] (fun _ ↦ 0) 2) i
      simp [Dynamics.stateRollout_succ, f, h]
  have hroll : ∀ k : ℕ, Dynamics.stateRollout (fun _ ↦ f) x₀ u k = ![1, 0] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Dynamics.stateRollout_succ, ih]
      ext j
      fin_cases j <;> simp [f, u]
  refine ⟨hα, hrel, ?_, ?_⟩
  · rw [mem_hocbfIntersectionSafeSet_iff]
    intro i j hj
    have hj2 : j < 2 := hj
    interval_cases j
    · simp [hocbfPsiState_zero, h, x₀]
    · simp [hocbfPsiState_succ, autForwardDiff_apply, hocbfPsiState_zero, h, α, x₀]
  · intro k i
    rw [hroll k]
    simp [hocbfPsiControl_apply, hocbfPsiState_succ, autForwardDiff_apply, hocbfPsiState_zero,
      f, α]

end HighOrderCBF

/-! ### 3. Relative-degree-one specialization and exponential decay bound -/

section RelativeDegreeOne

variable {X U p : Type*}

/-- Relative-degree-one base auxiliary function $\psi_0(x) = h(x) \in \mathbb{R}^p$. -/
def rd1Psi0 (h : X → p → ℝ) (x : X) : p → ℝ :=
  h x

/-- Definitional identity for `rd1Psi0`. -/
theorem rd1Psi0_def (h : X → p → ℝ) :
    rd1Psi0 h = h := by rfl

@[simp, grind =]
lemma rd1Psi0_apply (h : X → p → ℝ) (x : X) :
    rd1Psi0 h x = h x := by rfl

/-- Relative-degree-one first auxiliary function
$\psi_1(x_k, u_k) = \Delta[\psi_0(x_k)] + \lambda \psi_0(x_k)
= (h(f(x_k, u_k)) - h(x_k)) + \lambda h(x_k)$ with parameter $\lambda \in (0, 1)$. -/
def rd1Psi1 (f : X → U → X) (h : X → p → ℝ) (lam : ℝ) (x : X) (u : U) : p → ℝ :=
  (rd1Psi0 h (f x u) - rd1Psi0 h x) + lam • rd1Psi0 h x

/-- Definitional identity for `rd1Psi1`. -/
theorem rd1Psi1_def (f : X → U → X) (h : X → p → ℝ) (lam : ℝ) :
    rd1Psi1 f h lam = fun x u ↦ (rd1Psi0 h (f x u) - rd1Psi0 h x) + lam • rd1Psi0 h x := by rfl

@[simp, grind =]
lemma rd1Psi1_apply (f : X → U → X) (h : X → p → ℝ) (lam : ℝ) (x : X) (u : U) (i : p) :
    rd1Psi1 f h lam x u i = (h (f x u) i - h x i) + lam * h x i := by rfl

/-- Algebraic rearrangement $\psi_1(x, u) = \psi_0(f(x, u)) + (\lambda - 1) \psi_0(x)$. -/
theorem rd1Psi1_eq_add_sub_one_smul (f : X → U → X) (h : X → p → ℝ) (lam : ℝ) (x : X) (u : U) :
    rd1Psi1 f h lam x u = rd1Psi0 h (f x u) + (lam - 1) • rd1Psi0 h x := by
  ext i
  simp only [rd1Psi1_apply, Pi.add_apply, Pi.smul_apply, rd1Psi0_apply, smul_eq_mul]
  ring

/-- The relative-degree-one safety filter condition $\psi_1(x_k, u_k) \ge 0$ is equivalent to
$h(f(x_k, u_k)) \ge (1 - \lambda) h(x_k)$. -/
theorem rd1Psi1_nonneg_iff (f : X → U → X) (h : X → p → ℝ) (lam : ℝ) (x : X) (u : U) :
    0 ≤ rd1Psi1 f h lam x u ↔ (1 - lam) • h x ≤ h (f x u) := by
  constructor
  · intro hpsi i
    have hi := hpsi i
    simp only [Pi.zero_apply, rd1Psi1_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · intro hle i
    have hi := hle i
    simp only [Pi.zero_apply, rd1Psi1_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

/-- **Relative-degree-one forward invariance**: if $\lambda \in (0, 1)$, $x_0 \in \mathcal{C}_s$,
and $\psi_1(x_k, u_k) \ge 0$ for all $k \in \mathbb{N}$ along
$x_{k+1} = f(x_k, u_k)$ (`Dynamics.stateRollout`), then $x_k \in \mathcal{C}_s$ for all
$k \in \mathbb{N}$. -/
theorem mem_cbfSafeSet_of_rd1Psi1_nonneg {f : X → U → X} {h : X → p → ℝ} {lam : ℝ}
    {x₀ : X} {u : ℕ → U} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hx₀ : x₀ ∈ cbfSafeSet h)
    (hpsi : ∀ k : ℕ, 0 ≤ rd1Psi1 f h lam (Dynamics.stateRollout (fun _ ↦ f) x₀ u k) (u k))
    (k : ℕ) :
    Dynamics.stateRollout (fun _ ↦ f) x₀ u k ∈ cbfSafeSet h := by
  refine mem_cbfSafeSet_of_hocbf_filter (g := id) (ρ := fun _ ↦ 1)
    (isSublinearClassK_linear hlam₀ hlam₁) (fun _ ↦ Nat.zero_lt_one)
    (fun _ _ hj _ _ ↦ by omega) ?_ ?_ k
  · rw [mem_hocbfIntersectionSafeSet_iff]
    intro i j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact hx₀ i
  · intro t i
    simpa [hocbfPsiControl, hocbfPsiState, stepForwardDiff, rd1Psi1] using hpsi t i

/-- **Quantitative discrete-time CBF geometric decay bound**: if $h(x_{k+1}) \ge \gamma h(x_k)$ for
all $k \in \mathbb{N}$ with $\gamma \ge 0$, then $h(x_k) \ge \gamma^k h(x_0)$ for all
$k \in \mathbb{N}$. -/
theorem cbf_geometric_lower_bound {h : X → p → ℝ} {x : ℕ → X} {γ : ℝ} (hγ : 0 ≤ γ)
    (hstep : ∀ k : ℕ, γ • h (x k) ≤ h (x (k + 1))) (k : ℕ) :
    (γ ^ k) • h (x 0) ≤ h (x k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i
    have h1 : γ * ((γ ^ k) * h (x 0) i) ≤ γ * h (x k) i :=
      mul_le_mul_of_nonneg_left (ih i) hγ
    have h2 : γ * h (x k) i ≤ h (x (k + 1)) i := hstep k i
    simp only [Pi.smul_apply, smul_eq_mul, pow_succ']
    linarith

/-- **Discrete-time CBF nonnegativity preservation (for all $\gamma \ge 0$)**: if $h(x_0) \ge 0$,
$\gamma \ge 0$, and $h(x_{k+1}) \ge \gamma h(x_k)$ for all $k \in \mathbb{N}$, then
$h(x_k) \ge 0$ for all $k \in \mathbb{N}$. -/
theorem cbf_nonneg_of_geometric_step_nonneg {h : X → p → ℝ} {x : ℕ → X} {γ : ℝ}
    (hγ : 0 ≤ γ) (hx₀ : 0 ≤ h (x 0))
    (hstep : ∀ k : ℕ, γ • h (x k) ≤ h (x (k + 1))) (k : ℕ) :
    0 ≤ h (x k) := by
  intro i
  have hpow : 0 ≤ (γ ^ k) * h (x 0) i := mul_nonneg (pow_nonneg hγ k) (hx₀ i)
  exact le_trans hpow (cbf_geometric_lower_bound hγ hstep k i)

/-- **Discrete-time CBF nonnegativity preservation (Proposition III.2,
`\label{eq:cbf_dt_v2}`)**: if $h(x_0) \ge 0$, $\gamma \in (0, 1)$, and
$h(x_{k+1}) \ge \gamma h(x_k)$ for all $k \in \mathbb{N}$, then $h(x_k) \ge 0$ for all
$k \in \mathbb{N}$. -/
theorem cbf_nonneg_of_geometric_step {h : X → p → ℝ} {x : ℕ → X} {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hx₀ : 0 ≤ h (x 0))
    (hstep : ∀ k : ℕ, γ • h (x k) ≤ h (x (k + 1))) (k : ℕ) :
    0 ≤ h (x k) :=
  cbf_nonneg_of_geometric_step_nonneg hγ.1.le hx₀ hstep k

/-- **Strict positivity preservation under geometric CBF decay**: if $h_i(x_0) > 0$,
$\gamma \in (0, 1)$, and $h(x_{k+1}) \ge \gamma h(x_k)$ for all $k \in \mathbb{N}$, then
$h_i(x_k) \ge \gamma^k h_i(x_0) > 0$ for all $k \in \mathbb{N}$. -/
theorem cbf_pos_of_geometric_step {h : X → p → ℝ} {x : ℕ → X} {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {i : p} (hx₀ : 0 < h (x 0) i)
    (hstep : ∀ k : ℕ, γ • h (x k) ≤ h (x (k + 1))) (k : ℕ) :
    0 < h (x k) i :=
  lt_of_lt_of_le (mul_pos (pow_pos hγ.1 k) hx₀) (cbf_geometric_lower_bound hγ.1.le hstep k i)

end RelativeDegreeOne

/-! ### 4. Convex polytopic constraints -/

section ConvexPolytopicConstraints

variable {n p : Type*} [Fintype n]

/-- Polytopic constraint set $\mathcal{P}(A, b) = \{x \in \mathbb{R}^n : A x \le b\}$ defined as the
intersection of half-spaces determined by rows of $A \in \mathbb{R}^{p \times n}$ and upper-bound
vector $b \in \mathbb{R}^p$. -/
def polytopicSet (A : Matrix p n ℝ) (b : p → ℝ) : Set (n → ℝ) :=
  {x : n → ℝ | A *ᵥ x ≤ b}

/-- Set-comprehension definition of `polytopicSet`. -/
theorem polytopicSet_def (A : Matrix p n ℝ) (b : p → ℝ) :
    polytopicSet A b = {x : n → ℝ | A *ᵥ x ≤ b} := by rfl

@[simp, grind =]
lemma mem_polytopicSet_iff {A : Matrix p n ℝ} {b : p → ℝ} {x : n → ℝ} :
    x ∈ polytopicSet A b ↔ A *ᵥ x ≤ b := by exact Iff.rfl

/-- Bridge from `polytopicSet A b` to the canonical `TauCeti.polyhedron` half-space intersection
carrier (`TauCeti.Analysis.Convex.Polyhedron.Extreme`). -/
theorem polytopicSet_eq_tauCeti_polyhedron (A : Matrix p n ℝ) (b : p → ℝ) :
    polytopicSet A b =
      TauCeti.polyhedron (fun i : p ↦ (LinearMap.proj i).comp (Matrix.mulVecLin (-A))) (-b) := by
  ext x
  rw [mem_polytopicSet_iff, TauCeti.mem_polyhedron, Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply, neg_mulVec,
    Pi.neg_apply, neg_le_neg_iff]

/-- Every finite polytopic constraint set $\mathcal{P}(A, b) = \{x \in \mathbb{R}^n : A x \le b\}$
satisfies the canonical `TauCeti.IsConvexPolyhedron` predicate. -/
theorem isConvexPolyhedron_polytopicSet [Finite p] (A : Matrix p n ℝ) (b : p → ℝ) :
    TauCeti.IsConvexPolyhedron (polytopicSet A b) := by
  let g : p → ((n → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
    ((LinearMap.proj i).comp (Matrix.mulVecLin A)).toContinuousLinearMap.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (n → ℝ) (b i)
  have heq : polytopicSet A b = {x : n → ℝ | ∀ i : p, g i x ≤ 0} := by
    ext x
    rw [mem_polytopicSet_iff, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    simp [g]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every finite polytopic constraint set $\mathcal{P}(A, b)$ is closed in $\mathbb{R}^n$. -/
theorem isClosed_polytopicSet [Finite p] (A : Matrix p n ℝ) (b : p → ℝ) :
    IsClosed (polytopicSet A b) :=
  (isConvexPolyhedron_polytopicSet A b).isClosed

/-- Every polytopic constraint set $\mathcal{P}(A, b) = \{x \in \mathbb{R}^n : A x \le b\}$ is
convex in $\mathbb{R}^n$ (via `TauCeti.convex_polyhedron`). -/
theorem convex_polytopicSet (A : Matrix p n ℝ) (b : p → ℝ) :
    Convex ℝ (polytopicSet A b) := by
  rw [polytopicSet_eq_tauCeti_polyhedron]
  exact TauCeti.convex_polyhedron

/-- **Disproof of Section III-B line 618 (`main.tex`)**: there exist no matrix $A$ and vector $b$
for which the polytopic constraint set $\{x \in \mathbb{R}^n : A x \le b\}$ fails to be convex. -/
theorem not_exists_nonconvex_polytopicSet :
    ¬ ∃ (A : Matrix p n ℝ) (b : p → ℝ), ¬ Convex ℝ (polytopicSet A b) := by
  rintro ⟨A, b, hnc⟩
  exact hnc (convex_polytopicSet A b)

/-- Equivalence between the upper-bound polytopic constraint set
$\mathcal{P}(A, b) = \{x : A x \le b\}$ and the control barrier function safe set $\mathcal{C}_s$
for the affine barrier $h(x) = -A x + b$. -/
theorem polytopicSet_eq_cbfSafeSet (A : Matrix p n ℝ) (b : p → ℝ) :
    polytopicSet A b = cbfSafeSet (fun x : n → ℝ ↦ (-A) *ᵥ x + b) := by
  ext x
  simp only [mem_polytopicSet_iff, mem_cbfSafeSet_iff, neg_mulVec, Pi.add_apply, Pi.neg_apply]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The $4 \times 2$ polytopic constraint matrix encoding 2D position-velocity box bounds:
rows $(1, 0)$, $(-1, 0)$, $(0, 1)$, and $(0, -1)$. -/
def boxPolytopeMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

/-- Definitional characterization of `boxPolytopeMatrix`. -/
theorem boxPolytopeMatrix_def :
    boxPolytopeMatrix = Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]] := by rfl

@[simp, grind =]
lemma boxPolytopeMatrix_apply (i : Fin 4) (j : Fin 2) :
    boxPolytopeMatrix i j = (![![1, 0], ![-1, 0], ![0, 1], ![0, -1]] : Fin 4 → Fin 2 → ℝ) i j := by
  rw [boxPolytopeMatrix_def, of_apply]

/-- The $4$-component upper-bound vector $[p_{\max}, -p_{\min}, v_{\max}, -v_{\min}]^\top$ for the
upper-bound polytopic representation $A x \le b$ of 2D position-velocity box constraints. -/
def boxPolytopeUpperRHS (p_min p_max v_min v_max : ℝ) : Fin 4 → ℝ :=
  ![p_max, -p_min, v_max, -v_min]

/-- Definitional characterization of `boxPolytopeUpperRHS`. -/
theorem boxPolytopeUpperRHS_def (p_min p_max v_min v_max : ℝ) :
    boxPolytopeUpperRHS p_min p_max v_min v_max = ![p_max, -p_min, v_max, -v_min] := by rfl

@[simp, grind =]
lemma boxPolytopeUpperRHS_apply (p_min p_max v_min v_max : ℝ) (i : Fin 4) :
    boxPolytopeUpperRHS p_min p_max v_min v_max i = ![p_max, -p_min, v_max, -v_min] i := by rfl

/-- Explicit evaluation of `boxPolytopeMatrix *ᵥ x` for a 2D state $x = [p, v]^\top$. -/
@[simp]
theorem boxPolytopeMatrix_mulVec (x : Fin 2 → ℝ) :
    boxPolytopeMatrix *ᵥ x = ![x 0, -x 0, x 1, -x 1] := by
  ext i
  fin_cases i <;> simp [boxPolytopeMatrix_apply, mulVec, dotProduct, Fin.sum_univ_two]

/-- A 2D state $x = [p, v]^\top$ belongs to the polytopic set
$\mathcal{P}(A_{\mathrm{box}}, [p_{\max}, -p_{\min}, v_{\max}, -v_{\min}]^\top)$ if and only if
$p_{\min} \le p \le p_{\max}$ and $v_{\min} \le v \le v_{\max}$. -/
theorem mem_polytopicSet_boxPolytope_iff (p_min p_max v_min v_max : ℝ) (x : Fin 2 → ℝ) :
    x ∈ polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS p_min p_max v_min v_max) ↔
      (p_min ≤ x 0 ∧ x 0 ≤ p_max) ∧ (v_min ≤ x 1 ∧ x 1 ≤ v_max) := by
  have hfin4 : ∀ P : Fin 4 → Prop, (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [mem_polytopicSet_iff, Pi.le_def, boxPolytopeMatrix_mulVec, hfin4]
  simp only [boxPolytopeUpperRHS_apply]
  change (x 0 ≤ p_max ∧ -x 0 ≤ -p_min ∧ x 1 ≤ v_max ∧ -x 1 ≤ -v_min) ↔
      (p_min ≤ x 0 ∧ x 0 ≤ p_max) ∧ (v_min ≤ x 1 ∧ x 1 ≤ v_max)
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h2⟩⟩
  · rintro ⟨⟨hp1, hp2⟩, ⟨hv1, hv2⟩⟩
    exact ⟨hp2, by linarith, hv2, by linarith⟩

/-- Every 2D position-velocity box polytope is convex in $\mathbb{R}^2$. -/
theorem convex_boxPolytopeSet (p_min p_max v_min v_max : ℝ) :
    Convex ℝ (polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS p_min p_max v_min v_max)) :=
  convex_polytopicSet _ _

end ConvexPolytopicConstraints

end Papers.arxiv_2510_01059
