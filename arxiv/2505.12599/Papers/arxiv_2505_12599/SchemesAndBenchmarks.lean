module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, Shu Liu, Xinzhe Zuo, Wuchen Li,
   "Accelerated Markov Chain Monte Carlo Algorithms on Discrete States", arXiv:2505.12599v3,
   https://arxiv.org/abs/2505.12599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12599.AcceleratedDynamics
public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Numerical Schemes, Warm-Start & Restart Guarantees, and Graph Benchmarks for Accelerated MCMC

This module formalizes under standard Lean axioms the numerical time-discretization and
particle-sampling schemes for `arXiv:2505.12599v3` (accelerated Markov chain Monte Carlo on finite
state spaces), their exact warm-start velocity-matching, adaptive step-size termination, and
ODE/particle restart positivity guarantees, together with the simple-random-walk
Metropolis–Hastings construction on connected graphs and the graph benchmark configurations
(`SimpleGraph.cycleGraph 3`, the 8-node two-loop bottleneck graph `twoLoopGraph`, the 8192-node
13-dimensional hypercube `SimpleGraph.hypercubeGraph 13` 1D Ising model and 2D Ising models on
`Combinatorics.Grid.rectGridGraph`, and the `25 × 25` lattice bimodal Gaussian mixture on
`Combinatorics.Grid.rectGridGraph 25 25`).

## Main declarations

* **Staggered & symplectic Euler integrators**: `amcmcDriftP`, `amcmcDriftPsi`,
  `amcmcDriftP_eq_deriv_graphHamiltonian`,
  `amcmcDriftPsi_eq_neg_damping_sub_deriv_graphHamiltonian`,
  `isAMCMCSol_iff_drifts`, `staggeredEulerStep`, `sum_staggeredEulerStep_fst`,
  `graphHamiltonian_const_mobility`, `symplecticEulerStep`, `staggeredEulerStep_const_mobility`.
* **Jump process & particle swarm**: `isStochasticMatrix_eulerTransition_amcmcJumpGenerator_iff`,
  `exists_pos_step_isStochasticMatrix_amcmcJumpGenerator`,
  `vecMul_eulerTransition_amcmcJumpGenerator`, `empiricalDist`, `isProbDist_empiricalDist`,
  `isPosProbDist_empiricalDist_iff`.
* **Warm-start, adaptive step size, & restart**:
  `onsagerMatrix_unitMobility_eq_chiSqOnsager`, `warmStartPsiConst`,
  `warmStartPsiConst_vecMul_onsagerMatrix`, `warmStartPsiConst_vecMul_chiSqOnsager`,
  `warmStartPsiLog`, `warmStartPsiLog_vecMul_onsagerMatrix`,
  `exists_pow_ten_div_isStochastic_amcmcJump`, `staggeredEulerStep_ode_restart`,
  `staggeredEulerStep_ode_restart_log`, `staggeredEulerStep_ode_restart_pos`,
  `singleParticleRestartBin`, `empiricalDist_singleParticleRestartBin_apply_self`,
  `particleRestartBin`, `isPosProbDist_empiricalDist_particleRestartBin`.
* **Simple-walk MH, damping schedules, & graph benchmarks**: `simpleWalkKernel`,
  `degree_pos_of_connected`, `isStochasticMatrix_simpleWalkKernel`,
  `isMarkovGenerator_mhRateMatrix_simpleWalkKernel`,
  `isReversibleMeasure_mhRateMatrix_simpleWalkKernel`,
  `isIrreducibleGenerator_mhRateMatrix_simpleWalkKernel`, `c3Target`,
  `largestNegEigenvalue_c3_mh`, `c3_chiSq_acceleration_benchmark`, `twoLoopGraph`,
  `twoLoopTarget`, `twoLoopDamping`, `half_le_twoLoopDamping`, `twoLoopDamping_pos`,
  `twoLoop_mh_ergodic`, `isingSpin`, `isingCriticalBeta`, `isingCriticalBeta_pos`,
  `isingGraphWeight`, `isingGraphTarget`, `isPosProbDist_isingGraphTarget`,
  `isingGraph_mh_ergodic`, `ising1DWeight`, `ising1DTarget`,
  `ising1DWeight_eq_isingGraphWeight_pathGraph`, `card_hypercube_thirteen`,
  `isPosProbDist_ising1DTarget`, `ising1D_mh_ergodic`, `ising2DWeight`, `ising2DTarget`,
  `isPosProbDist_ising2DTarget`, `ising2D_mh_ergodic`, `card_ising2D_three`, `card_ising2D_four`,
  `hypercubeBimodalWeight`, `hypercubeBimodalTarget`, `sum_hypercubeBimodalWeight_six`,
  `isPosProbDist_hypercubeBimodalTarget`, `hypercubeDamping`, `hypercubeDamping_ge`,
  `hypercubeDamping_pos`, `hypercube_mh_ergodic`, `latticeGaussianMixture`, `lattice_mh_ergodic`.

## Source correspondence

`main.tex` (`arXiv:2505.12599v3`):
* Section 5.1 (Eq. (37), lines 721–742): staggered splitting and symplectic Euler integrators and
  total-mass conservation.
* Section 5.2 (Algorithms 2–3, lines 743–868): jump transition matrix `P = I + Δt Q̄^r_ψ`, step-size
  stochasticity bound, mean-field consistency, and empirical histogram distribution.
* Section 5.3 (lines 870–899): warm-start velocity-matching identities, factor-of-10 step-size
  decimation, and ODE/particle restarts.
* Section 6 (Eq. (38), lines 902–1277) and Appendix F.2 (lines 1688–1721): simple-random-walk
  Metropolis–Hastings on connected graphs, damping schedules, `C₃`, two-loop, `25 × 25` lattice,
  and 1D/2D Ising hypercube benchmarks (with the earlier-revision `Q₆` bimodal benchmark
  `hypercubeBimodalTarget`/`hypercube_mh_ergodic` also preserved for backward compatibility).

## Formalization Notes

* **Ising hypercube benchmark alignment (`main.tex` lines 1233–1276 and 1688–1721)**:
  Section 6.4 of `arXiv:2505.12599v3` replaces an earlier revision's 6-hypercube antipodal bimodal
  benchmark with the 1D critical Ising model on $L = 13$ sites ($Q_{13}$, $2^{13} = 8192$ states,
  $\beta = \frac{\ln(1 + \sqrt{2})}{2}$, formalized by `ising1DWeight`, `ising1DTarget`,
  `ising1D_mh_ergodic`, and `card_hypercube_thirteen`), alongside 2D Ising models on finite
  rectangular grids in Appendix F.2 (`ising2DWeight`, `ising2DTarget`, `ising2D_mh_ergodic`,
  `card_ising2D_three`, `card_ising2D_four`). The earlier revision's 6-hypercube bimodal
  definitions and theorems (`hypercubeBimodalWeight`, `hypercubeBimodalTarget`,
  `sum_hypercubeBimodalWeight_six`, `isPosProbDist_hypercubeBimodalTarget`, `hypercubeDamping`,
  `hypercube_mh_ergodic`) are retained in Section 5.3b for backward compatibility of existing public
  declarations.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2505_12599

/-! ### 1. Staggered and symplectic Euler ODE integrators -/

section StaggeredEuler
variable {V : Type*} [Fintype V]

/-- State drift $A(p, \psi) = \psi \mathbin{{}_v*} \mathbb{K}(\omega, \Theta(p))$. -/
@[nolint defsWithUnderscore]
noncomputable def amcmcDriftP (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (p ψ : V → ℝ) : V → ℝ := ψ ᵥ* onsagerMatrix ω (Θ p)
/-- Definitional expansion of `amcmcDriftP`. -/
lemma amcmcDriftP_def (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ) (p ψ : V → ℝ) :
    amcmcDriftP ω Θ p ψ = ψ ᵥ* onsagerMatrix ω (Θ p) := by rfl
/-- Coordinatewise evaluation of `amcmcDriftP`. -/
@[simp, grind =] lemma amcmcDriftP_apply (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (p ψ : V → ℝ) (i : V) : amcmcDriftP ω Θ p ψ i = (ψ ᵥ* onsagerMatrix ω (Θ p)) i := by rfl

/-- Momentum drift $B(p, \psi, \gamma)_i = -\gamma \psi_i - \frac{1}{2}\sum_{j \ne i} \omega_{ij}
\mathrm{d\Theta}(p)_{ij}(\psi_i - \psi_j)^2 - \nabla_p\mathcal{U}(p)_i$. -/
@[nolint defsWithUnderscore]
noncomputable def amcmcDriftPsi [DecidableEq V] (ω : Matrix V V ℝ)
    (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ) (p ψ : V → ℝ) (γ : ℝ) : V → ℝ :=
  fun i ↦ -γ * ψ i -
    (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ω i j * dΘ p i j * (ψ i - ψ j) ^ 2) - gradU p i
/-- Definitional expansion of `amcmcDriftPsi`. -/
lemma amcmcDriftPsi_def [DecidableEq V] (ω : Matrix V V ℝ) (dΘ : (V → ℝ) → V → V → ℝ)
    (gradU : (V → ℝ) → V → ℝ) (p ψ : V → ℝ) (γ : ℝ) :
    amcmcDriftPsi ω dΘ gradU p ψ γ = fun i ↦ -γ * ψ i -
      (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ω i j * dΘ p i j * (ψ i - ψ j) ^ 2) -
      gradU p i := by rfl
/-- Coordinatewise evaluation of `amcmcDriftPsi`. -/
@[simp, grind =] lemma amcmcDriftPsi_apply [DecidableEq V] (ω : Matrix V V ℝ)
    (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ) (p ψ : V → ℝ) (γ : ℝ) (i : V) :
    amcmcDriftPsi ω dΘ gradU p ψ γ i = -γ * ψ i -
      (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ω i j * dΘ p i j * (ψ i - ψ j) ^ 2) -
      gradU p i := by rfl

/-- For symmetric $\omega$ and $\Theta(p)$, `amcmcDriftP` equals $\partial_{\psi_i}\mathcal{H}$. -/
theorem amcmcDriftP_eq_deriv_graphHamiltonian [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} (U : (V → ℝ) → ℝ) {p : V → ℝ}
    (hω : ω.IsSymm) (hΘ : (Θ p).IsSymm) (ψ : V → ℝ) (i : V) :
    amcmcDriftP ω Θ p ψ i =
      deriv (fun v ↦ graphHamiltonian ω Θ U p (Function.update ψ i v)) (ψ i) := by
  rw [amcmcDriftP_apply, (hasDerivAt_graphHamiltonian_psi_coord U hω hΘ ψ i).deriv]

/-- Identity $B(p, \psi, \gamma)_i = -\gamma \psi_i - \partial_{p_i}\mathcal{H}(p, \psi)$. -/
theorem amcmcDriftPsi_eq_neg_damping_sub_deriv_graphHamiltonian [DecidableEq V]
    {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ}
    {U : (V → ℝ) → ℝ} {gradU : (V → ℝ) → V → ℝ} {p ψ : V → ℝ} {i : V} (γ : ℝ)
    (hω : ω.IsSymm) (hΘ : ∀ u, (Θ (Function.update p i u)).IsSymm)
    (hindep : ∀ u a b, a ≠ i → b ≠ i → Θ (Function.update p i u) a b = Θ p a b)
    (hdΘ : ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun u ↦ Θ (Function.update p i u) i j) (dΘ p i j) (p i))
    (hdU : HasDerivAt (fun u ↦ U (Function.update p i u)) (gradU p i) (p i)) :
    amcmcDriftPsi ω dΘ gradU p ψ γ i =
      -γ * ψ i - deriv (fun u ↦ graphHamiltonian ω Θ U (Function.update p i u) ψ) (p i) := by
  rw [(hasDerivAt_graphHamiltonian_p_coord (ψ := ψ) hω hΘ hindep hdΘ hdU).deriv,
    amcmcDriftPsi_apply]; ring

/-- Characterization of `IsAMCMCSol` via `amcmcDriftP` and `amcmcDriftPsi`. -/
theorem isAMCMCSol_iff_drifts [DecidableEq V] {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    {dΘ : (V → ℝ) → V → V → ℝ} {gradU : (V → ℝ) → V → ℝ} {γ : ℝ → ℝ}
    {p ψ : ℝ → V → ℝ} {s : Set ℝ} :
    IsAMCMCSol ω Θ dΘ gradU γ p ψ s ↔ ∀ t ∈ s, ∀ i : V,
      HasDerivAt (fun τ ↦ p τ i) (amcmcDriftP ω Θ (p t) (ψ t) i) t ∧
        HasDerivAt (fun τ ↦ ψ τ i) (amcmcDriftPsi ω dΘ gradU (p t) (ψ t) (γ t) i) t := by
  rw [isAMCMCSol_iff]; rfl

/-- Staggered splitting Euler step: $p^{(k+1)} = p^{(k)} + \Delta t \cdot A(p^{(k)}, \psi^{(k)})$
and $\psi^{(k+1)} = \psi^{(k)} + \Delta t \cdot B(p^{(k+1)}, \psi^{(k)}, \gamma^{(k)})$. -/
@[nolint defsWithUnderscore]
noncomputable def staggeredEulerStep [DecidableEq V] (ω : Matrix V V ℝ)
    (Θ : (V → ℝ) → Matrix V V ℝ) (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ)
    (γ dt : ℝ) (p ψ : V → ℝ) : (V → ℝ) × (V → ℝ) :=
  let pNext := p + dt • amcmcDriftP ω Θ p ψ
  (pNext, ψ + dt • amcmcDriftPsi ω dΘ gradU pNext ψ γ)
/-- Definitional expansion of `staggeredEulerStep`. -/
lemma staggeredEulerStep_def [DecidableEq V] (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ) (γ dt : ℝ) (p ψ : V → ℝ) :
    staggeredEulerStep ω Θ dΘ gradU γ dt p ψ = (p + dt • amcmcDriftP ω Θ p ψ,
      ψ + dt • amcmcDriftPsi ω dΘ gradU (p + dt • amcmcDriftP ω Θ p ψ) ψ γ) := by rfl
/-- Updated state vector $p^{(k+1)}$ of `staggeredEulerStep`. -/
@[simp, grind =] lemma staggeredEulerStep_fst [DecidableEq V] (ω : Matrix V V ℝ)
    (Θ : (V → ℝ) → Matrix V V ℝ) (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ)
    (γ dt : ℝ) (p ψ : V → ℝ) :
    (staggeredEulerStep ω Θ dΘ gradU γ dt p ψ).1 = p + dt • amcmcDriftP ω Θ p ψ := by rfl
/-- Updated momentum vector $\psi^{(k+1)}$ of `staggeredEulerStep`. -/
@[simp, grind =] lemma staggeredEulerStep_snd [DecidableEq V] (ω : Matrix V V ℝ)
    (Θ : (V → ℝ) → Matrix V V ℝ) (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ)
    (γ dt : ℝ) (p ψ : V → ℝ) :
    (staggeredEulerStep ω Θ dΘ gradU γ dt p ψ).2 =
      ψ + dt • amcmcDriftPsi ω dΘ gradU (p + dt • amcmcDriftP ω Θ p ψ) ψ γ := by rfl

/-- Total-mass conservation $\sum_i p^{(k+1)}_i = \sum_i p^{(k)}_i$ of `staggeredEulerStep`. -/
theorem sum_staggeredEulerStep_fst [DecidableEq V] (ω : Matrix V V ℝ)
    (Θ : (V → ℝ) → Matrix V V ℝ) (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ)
    (γ dt : ℝ) (p ψ : V → ℝ) :
    ∑ i, (staggeredEulerStep ω Θ dΘ gradU γ dt p ψ).1 i = ∑ i, p i := by
  have h0 : ∑ i, (ψ ᵥ* onsagerMatrix ω (Θ p)) i = 0 := by
    simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← Finset.mul_sum, onsagerMatrix_row_sum ω (Θ p) j, mul_zero]
  simp [staggeredEulerStep_fst, Finset.sum_add_distrib, ← Finset.mul_sum, h0]

/-- Separability of `graphHamiltonian` when the mobility $\Theta_0$ is independent of $p$. -/
theorem graphHamiltonian_const_mobility (ω Θ₀ : Matrix V V ℝ) (U : (V → ℝ) → ℝ) (p ψ : V → ℝ) :
    graphHamiltonian ω (fun _ ↦ Θ₀) U p ψ =
      (1 / 2 : ℝ) * (ψ ⬝ᵥ (onsagerMatrix ω Θ₀ *ᵥ ψ)) + U p := by
  rw [graphHamiltonian_def, kineticEnergy_def]

/-- When $\Theta(p) = \Theta_0$ is independent of $p$, `amcmcDriftP` depends only on $\psi$. -/
lemma amcmcDriftP_const_mobility (ω Θ₀ : Matrix V V ℝ) (p ψ : V → ℝ) :
    amcmcDriftP ω (fun _ ↦ Θ₀) p ψ = ψ ᵥ* onsagerMatrix ω Θ₀ := by rfl

/-- When $\mathrm{d\Theta} = 0$, `amcmcDriftPsi` simplifies to $-\gamma \psi - \nabla_p U(p)$. -/
theorem amcmcDriftPsi_const_mobility [DecidableEq V] (ω : Matrix V V ℝ)
    (gradU : (V → ℝ) → V → ℝ) (p ψ : V → ℝ) (γ : ℝ) :
    amcmcDriftPsi ω (fun _ _ _ ↦ 0) gradU p ψ γ = -γ • ψ - gradU p := by
  ext i; simp [amcmcDriftPsi_apply]

/-- Symplectic Euler step for a separable damped Hamiltonian with constant metric operator $K$. -/
@[nolint defsWithUnderscore]
noncomputable def symplecticEulerStep (K : Matrix V V ℝ) (gradU : (V → ℝ) → V → ℝ)
    (γ dt : ℝ) (p ψ : V → ℝ) : (V → ℝ) × (V → ℝ) :=
  let pNext := p + dt • (ψ ᵥ* K); (pNext, ψ + dt • (-γ • ψ - gradU pNext))
/-- Definitional expansion of `symplecticEulerStep`. -/
lemma symplecticEulerStep_def (K : Matrix V V ℝ) (gradU : (V → ℝ) → V → ℝ)
    (γ dt : ℝ) (p ψ : V → ℝ) : symplecticEulerStep K gradU γ dt p ψ =
      (p + dt • (ψ ᵥ* K), ψ + dt • (-γ • ψ - gradU (p + dt • (ψ ᵥ* K)))) := by rfl

/-- For $p$-independent mobility ($\mathrm{d\Theta} = 0$), `staggeredEulerStep` coincides with
`symplecticEulerStep`. -/
theorem staggeredEulerStep_const_mobility [DecidableEq V] (ω Θ₀ : Matrix V V ℝ)
    (gradU : (V → ℝ) → V → ℝ) (γ dt : ℝ) (p ψ : V → ℝ) :
    staggeredEulerStep ω (fun _ ↦ Θ₀) (fun _ _ _ ↦ 0) gradU γ dt p ψ =
      symplecticEulerStep (onsagerMatrix ω Θ₀) gradU γ dt p ψ := by
  rw [staggeredEulerStep_def, symplecticEulerStep_def, amcmcDriftP_const_mobility,
    amcmcDriftPsi_const_mobility]

end StaggeredEuler

/-! ### 2. Jump transition stochasticity, mean-field consistency, and empirical measure -/

section JumpProcessAndSwarm
variable {V : Type*} [Fintype V]

/-- Row-stochasticity criterion for $P = I + \Delta t\,\bar{Q}^r_\psi$ when $\Delta t \ge 0$. -/
theorem isStochasticMatrix_eulerTransition_amcmcJumpGenerator_iff [DecidableEq V]
    {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ} {p : V → ℝ}
    (hω : ∀ i j, i ≠ j → 0 ≤ ω i j) (hΘ : ∀ i j, i ≠ j → 0 ≤ Θ p i j)
    (hp : ∀ i, 0 < p i) (ψ : V → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    ProbabilityTheory.IsStochasticMatrix (eulerTransition (amcmcJumpGenerator ω Θ p ψ) dt) ↔
      ∀ i, dt * (∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * negPart (ψ i - ψ j)) ≤ p i := by
  rw [isStochasticMatrix_eulerTransition_iff_of_nonneg
    (isMarkovGenerator_amcmcJumpGenerator hω hΘ hp ψ) hdt]
  refine forall_congr' fun i ↦ ?_
  rw [amcmcJumpGenerator_diag, ← Finset.sum_div]
  set R : ℝ := ∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * negPart (ψ i - ψ j)
  have heq : 1 + dt * -(R / p i) = 1 - dt * R / p i := by ring
  rw [heq, sub_nonneg, div_le_one (hp i)]

/-- Existence of a positive step size $\Delta t > 0$ making $I + \Delta t\,\bar{Q}^r_\psi$
row-stochastic whenever $p > 0$. -/
theorem exists_pos_step_isStochasticMatrix_amcmcJumpGenerator [DecidableEq V]
    {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ} {p : V → ℝ}
    (hω : ∀ i j, i ≠ j → 0 ≤ ω i j) (hΘ : ∀ i j, i ≠ j → 0 ≤ Θ p i j)
    (hp : ∀ i, 0 < p i) (ψ : V → ℝ) : ∃ dt > 0,
      ProbabilityTheory.IsStochasticMatrix (eulerTransition (amcmcJumpGenerator ω Θ p ψ) dt) := by
  cases isEmpty_or_nonempty V
  · refine ⟨1, one_pos, ?_⟩
    rw [isStochasticMatrix_eulerTransition_amcmcJumpGenerator_iff hω hΘ hp ψ zero_le_one]
    exact fun i ↦ isEmptyElim i
  · set R : V → ℝ := fun i ↦ ∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * negPart (ψ i - ψ j)
    have hR : ∀ i, 0 ≤ R i := fun i ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hω i j (Finset.ne_of_mem_erase hj).symm)
        (hΘ i j (Finset.ne_of_mem_erase hj).symm)) (negPart_nonneg _)
    set dt : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ p i / (R i + 1)
    have hdt : 0 < dt := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      div_pos (hp i) (by linarith [hR i])
    refine ⟨dt, hdt, (isStochasticMatrix_eulerTransition_amcmcJumpGenerator_iff hω hΘ hp ψ
      hdt.le).mpr fun i ↦ ?_⟩
    have hmul : dt * (R i + 1) ≤ p i := (le_div_iff₀ (by linarith [hR i])).mp
      (Finset.inf'_le (fun j ↦ p j / (R j + 1)) (Finset.mem_univ i))
    nlinarith [hR i]

/-- Mean-field consistency between the jump step $p \mathbin{{}_v*} (I + \Delta t\,\bar{Q}^r_\psi)$
and the staggered Euler state update. -/
theorem vecMul_eulerTransition_amcmcJumpGenerator [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ)
    (γ dt : ℝ) {p : V → ℝ} (hω : ω.IsSymm) (hΘ : (Θ p).IsSymm) (hp : ∀ i, 0 < p i) (ψ : V → ℝ) :
    p ᵥ* eulerTransition (amcmcJumpGenerator ω Θ p ψ) dt =
      (staggeredEulerStep ω Θ dΘ gradU γ dt p ψ).1 := by
  rw [eulerTransition_def, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul,
    vecMul_amcmcJumpGenerator_eq_vecMul_onsagerMatrix hω hΘ hp ψ, staggeredEulerStep_fst,
    amcmcDriftP_def]

/-- Empirical probability distribution $\rho_i = \mathrm{bin}(i) / \sum_j \mathrm{bin}(j)$. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalDist (bin : V → ℕ) : V → ℝ := fun i ↦ (bin i : ℝ) / ∑ j, (bin j : ℝ)
/-- Definitional expansion of `empiricalDist`. -/
lemma empiricalDist_def (bin : V → ℕ) :
    empiricalDist bin = fun i ↦ (bin i : ℝ) / ∑ j, (bin j : ℝ) := by rfl
/-- Coordinatewise evaluation of `empiricalDist`. -/
@[simp, grind =] lemma empiricalDist_apply (bin : V → ℕ) (i : V) :
    empiricalDist bin i = (bin i : ℝ) / ∑ j, (bin j : ℝ) := by rfl

/-- Formula $\rho = \frac{1}{M}\,\mathrm{bin}$ when $\sum_j \mathrm{bin}(j) = M$. -/
lemma empiricalDist_eq_inv_mul_of_sum_eq {bin : V → ℕ} {M : ℕ} (hM : ∑ j, bin j = M) (i : V) :
    empiricalDist bin i = (M : ℝ)⁻¹ * (bin i : ℝ) := by
  have hcast : (∑ j, (bin j : ℝ)) = (M : ℝ) := by exact_mod_cast hM
  rw [empiricalDist_apply, hcast, div_eq_inv_mul]

/-- `empiricalDist bin` is a probability distribution whenever $\exists i, 0 < \mathrm{bin}(i)$. -/
theorem isProbDist_empiricalDist {bin : V → ℕ} (hne : ∃ i, 0 < bin i) :
    ProbabilityTheory.IsProbDist (empiricalDist bin) := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hs : 0 < ∑ j, (bin j : ℝ) :=
    Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨i₀, Finset.mem_univ i₀, Nat.cast_pos.mpr hi₀⟩
  refine ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) hs.le, ?_⟩
  simp only [empiricalDist_apply, ← Finset.sum_div]; exact div_self hs.ne'

/-- On nonempty $V$, `empiricalDist bin` satisfies `IsPosProbDist` iff $\forall i, 0 < \mathrm{bin}
(i)$. -/
theorem isPosProbDist_empiricalDist_iff [Nonempty V] {bin : V → ℕ} :
    IsPosProbDist (empiricalDist bin) ↔ ∀ i, 0 < bin i := by
  refine ⟨fun h i ↦ ?_, fun hall ↦ ?_⟩
  · have hp := h.pos i; rw [empiricalDist_apply] at hp
    by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hp
  · obtain ⟨i₀⟩ := ‹Nonempty V›
    exact ⟨isProbDist_empiricalDist ⟨i₀, hall i₀⟩, fun i ↦ div_pos (Nat.cast_pos.mpr (hall i))
      (Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, Nat.cast_pos.mpr (hall i₀)⟩)⟩

end JumpProcessAndSwarm

/-! ### 3. Initialization (warm-start), adaptive step size, and ODE/particle restart -/

section WarmStartAndRestart
variable {V : Type*}

/-- Warm-start momentum initialization $\psi_j = -p_j / \pi_j$ (`Chi-squared` and `con-Fisher`). -/
@[nolint defsWithUnderscore]
noncomputable def warmStartPsiConst (π p : V → ℝ) : V → ℝ := fun j ↦ -(p j / π j)
/-- Definitional expansion of `warmStartPsiConst`. -/
lemma warmStartPsiConst_def (π p : V → ℝ) : warmStartPsiConst π p = fun j ↦ -(p j / π j) := by rfl
/-- Coordinatewise evaluation of `warmStartPsiConst`. -/
@[simp, grind =] lemma warmStartPsiConst_apply (π p : V → ℝ) (j : V) :
    warmStartPsiConst π p j = -(p j / π j) := by rfl

/-- Warm-start momentum initialization $\psi_j = -\log(p_j / \pi_j)$ (`KL` and `log-Fisher`). -/
@[nolint defsWithUnderscore]
noncomputable def warmStartPsiLog (π p : V → ℝ) : V → ℝ := fun j ↦ -Real.log (p j / π j)
/-- Definitional expansion of `warmStartPsiLog`. -/
lemma warmStartPsiLog_def (π p : V → ℝ) :
    warmStartPsiLog π p = fun j ↦ -Real.log (p j / π j) := by rfl
/-- Coordinatewise evaluation of `warmStartPsiLog`. -/
@[simp, grind =] lemma warmStartPsiLog_apply (π p : V → ℝ) (j : V) :
    warmStartPsiLog π p j = -Real.log (p j / π j) := by rfl

/-- Single-state particle restart histogram adding one particle to state $i$. -/
@[nolint defsWithUnderscore]
def singleParticleRestartBin [DecidableEq V] (bin : V → ℕ) (i : V) : V → ℕ :=
  Function.update bin i (bin i + 1)
/-- Definitional expansion of `singleParticleRestartBin`. -/
lemma singleParticleRestartBin_def [DecidableEq V] (bin : V → ℕ) (i : V) :
    singleParticleRestartBin bin i = Function.update bin i (bin i + 1) := by rfl
/-- Evaluation of `singleParticleRestartBin` at state $i$. -/
@[simp, grind =] lemma singleParticleRestartBin_apply_self [DecidableEq V] (bin : V → ℕ) (i : V) :
    singleParticleRestartBin bin i i = bin i + 1 := by simp [singleParticleRestartBin_def]
/-- Evaluation of `singleParticleRestartBin` at $j \ne i$. -/
lemma singleParticleRestartBin_apply_of_ne [DecidableEq V] (bin : V → ℕ) {i j : V} (hji : j ≠ i) :
    singleParticleRestartBin bin i j = bin j := by simp [singleParticleRestartBin_def, hji]

/-- Simultaneous particle-swarm restart histogram adding one particle to every empty state. -/
@[nolint defsWithUnderscore]
def particleRestartBin (bin : V → ℕ) : V → ℕ := fun i ↦ if bin i = 0 then 1 else bin i
/-- Definitional expansion of `particleRestartBin`. -/
lemma particleRestartBin_def (bin : V → ℕ) :
    particleRestartBin bin = fun i ↦ if bin i = 0 then 1 else bin i := by rfl
/-- Coordinatewise evaluation of `particleRestartBin`. -/
@[simp, grind =] lemma particleRestartBin_apply (bin : V → ℕ) (i : V) :
    particleRestartBin bin i = if bin i = 0 then 1 else bin i := by rfl

section FintypeWarmStart
variable [Fintype V]

/-- For a Markov generator $Q$, unit-mobility `onsagerMatrix` equals `chiSqOnsager π Q`. -/
theorem onsagerMatrix_unitMobility_eq_chiSqOnsager (π : V → ℝ) {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) :
    onsagerMatrix (edgeWeight π Q) (Matrix.of fun _ _ ↦ 1) = chiSqOnsager π Q := by
  have hmul : (Matrix.of fun i j ↦ edgeWeight π Q i j *
      (Matrix.of (fun _ _ : V ↦ (1 : ℝ)) i j)) = edgeWeight π Q := by ext i j; simp
  rw [onsagerMatrix_def, hmul, rowZeroProj_eq_self_iff.mpr (edgeWeight_row_sum π hQ),
    chiSqOnsager_def]

/-- Warm-start velocity-matching identity for constant unit mobility (`Chi-squared`/`con-Fisher`):
setting $\psi_j = -p_j / \pi_j$ recovers the classical forward master velocity
$p \mathbin{{}_v*} Q$. -/
theorem warmStartPsiConst_vecMul_onsagerMatrix {π : V → ℝ} {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hπ : ∀ i, 0 < π i) (p : V → ℝ) :
    warmStartPsiConst π p ᵥ* onsagerMatrix (edgeWeight π Q) (Matrix.of fun _ _ ↦ 1) = p ᵥ* Q := by
  classical
  ext i
  rw [vecMul_onsagerMatrix_apply (isSymm_edgeWeight hRev) (by ext; rfl),
    vecMul_apply_eq_sum_flux hQ p i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.of_apply, mul_one, warmStartPsiConst_apply, edgeWeight_apply]
  have hπi : π i ≠ 0 := (hπ i).ne'; have hπj : π j ≠ 0 := (hπ j).ne'
  calc π i * Q i j * (-(p i / π i) - -(p j / π j))
      = (p j / π j) * (π j * Q j i) - (p i / π i) * (π i * Q i j) := by rw [← hRev i j]; ring
    _ = p j * Q j i - p i * Q i j := by field_simp [hπi, hπj]

/-- Warm-start velocity-matching identity phrased directly on `chiSqOnsager`. -/
theorem warmStartPsiConst_vecMul_chiSqOnsager {π : V → ℝ} {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hπ : ∀ i, 0 < π i) (p : V → ℝ) : warmStartPsiConst π p ᵥ* chiSqOnsager π Q = p ᵥ* Q := by
  rw [← onsagerMatrix_unitMobility_eq_chiSqOnsager π hQ]
  exact warmStartPsiConst_vecMul_onsagerMatrix hQ hRev hπ p

/-- Warm-start velocity-matching identity for logarithmic-mean mobility (`KL` and `log-Fisher`):
for $\pi > 0$ and $p > 0$, $\psi_j = -\log(p_j / \pi_j)$ recovers $p \mathbin{{}_v*} Q$. -/
theorem warmStartPsiLog_vecMul_onsagerMatrix {π p : V → ℝ} {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) :
    warmStartPsiLog π p ᵥ* onsagerMatrix (edgeWeight π Q) (stateMobility klGenerator π p) =
      p ᵥ* Q := by
  classical
  ext i
  rw [vecMul_onsagerMatrix_apply (isSymm_edgeWeight hRev) (isSymm_stateMobility klGenerator π p),
    vecMul_apply_eq_sum_flux hQ p i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hri : 0 < p i / π i := div_pos (hp i) (hπ i)
  have hrj : 0 < p j / π j := div_pos (hp j) (hπ j)
  have hmob : stateMobility klGenerator π p i j *
      (warmStartPsiLog π p i - warmStartPsiLog π p j) = p j / π j - p i / π i := by
    rw [stateMobility_apply, warmStartPsiLog_apply, warmStartPsiLog_apply,
      show -Real.log (p i / π i) - -Real.log (p j / π j) =
        deriv klGenerator (p j / π j) - deriv klGenerator (p i / π i) by
        rw [deriv_klGenerator_of_ne hrj.ne', deriv_klGenerator_of_ne hri.ne']; ring]
    exact mobility_mul_deriv_sub isEntropyGenerator_klGenerator hri hrj
  have hπi : π i ≠ 0 := (hπ i).ne'; have hπj : π j ≠ 0 := (hπ j).ne'
  have hflux : p j * Q j i - p i * Q i j = edgeWeight π Q i j * (p j / π j - p i / π i) := by
    rw [edgeWeight_apply]
    calc p j * Q j i - p i * Q i j
        = (p j / π j) * (π j * Q j i) - (p i / π i) * (π i * Q i j) := by field_simp [hπi, hπj]
      _ = (π i * Q i j) * (p j / π j - p i / π i) := by rw [hRev j i]; ring
  rw [hflux, ← hmob]; ring

private lemma nat_cast_lt_ten_pow (m : ℕ) : (m : ℝ) < (10 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ]; linarith

/-- Termination of the factor-of-10 adaptive step-size loop producing a row-stochastic jump
transition matrix $I + (\Delta t_0 / 10^m)\,\bar{Q}^r_\psi$. -/
theorem exists_pow_ten_div_isStochastic_amcmcJump [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {p : V → ℝ}
    (hω : ∀ i j, i ≠ j → 0 ≤ ω i j) (hΘ : ∀ i j, i ≠ j → 0 ≤ Θ p i j)
    (hp : ∀ i, 0 < p i) (ψ : V → ℝ) {dt₀ : ℝ} (hdt₀ : 0 < dt₀) :
    ∃ m : ℕ, ProbabilityTheory.IsStochasticMatrix
      (eulerTransition (amcmcJumpGenerator ω Θ p ψ) (dt₀ / (10 : ℝ) ^ m)) := by
  obtain ⟨δ, hδ_pos, hδ_stoch⟩ :=
    exists_pos_step_isStochasticMatrix_amcmcJumpGenerator hω hΘ hp ψ
  rw [isStochasticMatrix_eulerTransition_amcmcJumpGenerator_iff hω hΘ hp ψ hδ_pos.le] at hδ_stoch
  obtain ⟨m, hm⟩ := exists_nat_gt (dt₀ / δ)
  have h10 : 0 < (10 : ℝ) ^ m := pow_pos (by norm_num) m
  have hdt_le : dt₀ / (10 : ℝ) ^ m ≤ δ := by
    rw [div_le_iff₀ h10]; linarith [(div_lt_iff₀ hδ_pos).mp (hm.trans (nat_cast_lt_ten_pow m))]
  refine ⟨m, (isStochasticMatrix_eulerTransition_amcmcJumpGenerator_iff hω hΘ hp ψ
    (div_nonneg hdt₀.le h10.le)).mpr fun i ↦ ?_⟩
  have hR : 0 ≤ ∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * negPart (ψ i - ψ j) :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (mul_nonneg (hω i j (Finset.ne_of_mem_erase hj).symm)
      (hΘ i j (Finset.ne_of_mem_erase hj).symm)) (negPart_nonneg _)
  exact (mul_le_mul_of_nonneg_right hdt_le hR).trans (hδ_stoch i)

/-- ODE restart identity: resetting $\psi^{(k)} = \mathrm{warmStartPsiConst}\,\pi\,p^{(k)}$ under
unit mobility reduces the staggered state step to
$p^{(k)} \mathbin{{}_v*} (I + \Delta t \cdot Q)$. -/
theorem staggeredEulerStep_ode_restart [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hπ : ∀ i, 0 < π i)
    (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ) (γ dt : ℝ) (p : V → ℝ) :
    (staggeredEulerStep (edgeWeight π Q) (fun _ ↦ Matrix.of fun _ _ ↦ 1)
        dΘ gradU γ dt p (warmStartPsiConst π p)).1 = p ᵥ* eulerTransition Q dt := by
  rw [staggeredEulerStep_fst, amcmcDriftP_const_mobility,
    warmStartPsiConst_vecMul_onsagerMatrix hQ hRev hπ p, eulerTransition_def,
    Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul]

/-- Logarithmic-mobility ODE restart identity (`KL` and `log-Fisher`): for $\pi > 0$ and
$p^{(k)} > 0$, resetting $\psi^{(k)} = \mathrm{warmStartPsiLog}\,\pi\,p^{(k)}$ under
`stateMobility klGenerator π` reduces the staggered state step to
$p^{(k)} \mathbin{{}_v*} (I + \Delta t \cdot Q)$. -/
theorem staggeredEulerStep_ode_restart_log [DecidableEq V] {π p : V → ℝ} {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i)
    (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ) (γ dt : ℝ) :
    (staggeredEulerStep (edgeWeight π Q) (stateMobility klGenerator π)
        dΘ gradU γ dt p (warmStartPsiLog π p)).1 = p ᵥ* eulerTransition Q dt := by
  rw [staggeredEulerStep_fst, amcmcDriftP_def,
    warmStartPsiLog_vecMul_onsagerMatrix hQ hRev hπ hp, eulerTransition_def,
    Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul]

/-- ODE restart pulls a boundary state $p^{(k)}_i = 0$ strictly positive ($p^{(k+1)}_i > 0$) while
preserving `ProbabilityTheory.IsProbDist` whenever an occupied neighbor has $Q_{ji} > 0$. -/
theorem staggeredEulerStep_ode_restart_pos [DecidableEq V] {π p : V → ℝ} {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hπ : ∀ k, 0 < π k)
    (hp : ProbabilityTheory.IsProbDist p) {dt : ℝ} (hdt : 0 < dt)
    (hStoch : ProbabilityTheory.IsStochasticMatrix (eulerTransition Q dt))
    {i : V} (hpi0 : p i = 0) (hinflow : ∃ j, j ≠ i ∧ 0 < p j ∧ 0 < Q j i)
    (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ) (γ : ℝ) :
    ProbabilityTheory.IsProbDist
        (staggeredEulerStep (edgeWeight π Q) (fun _ ↦ Matrix.of fun _ _ ↦ 1)
          dΘ gradU γ dt p (warmStartPsiConst π p)).1 ∧
      0 < (staggeredEulerStep (edgeWeight π Q) (fun _ ↦ Matrix.of fun _ _ ↦ 1)
          dΘ gradU γ dt p (warmStartPsiConst π p)).1 i := by
  rw [staggeredEulerStep_ode_restart hQ hRev hπ dΘ gradU γ dt p]
  refine ⟨⟨fun k ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp.nonneg l) (hStoch.nonneg l k), ?_⟩,
    ?_⟩
  · change ∑ k, ∑ l, p l * eulerTransition Q dt l k = 1; rw [Finset.sum_comm]
    calc ∑ l, ∑ k, p l * eulerTransition Q dt l k
        = ∑ l, p l * ∑ k, eulerTransition Q dt l k :=
          Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ l, p l := Finset.sum_congr rfl fun l _ ↦ by rw [hStoch.row_sum l, mul_one]
      _ = 1 := hp.sum_eq_one
  · obtain ⟨j₀, hj₀i, hpj₀, hQj₀i⟩ := hinflow
    change 0 < ∑ j, p j * eulerTransition Q dt j i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hpi0, zero_mul, zero_add]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp.nonneg j) (hStoch.nonneg j i))
      ⟨j₀, Finset.mem_erase.mpr ⟨hj₀i, Finset.mem_univ j₀⟩,
        by rw [eulerTransition_of_ne Q dt hj₀i]; exact mul_pos hpj₀ (mul_pos hdt hQj₀i)⟩

/-- When `bin i = 0`, adding one particle to state $i$ sets its empirical density to
$(M_{\mathrm{old}} + 1)^{-1}$. -/
theorem empiricalDist_singleParticleRestartBin_apply_self [DecidableEq V] {bin : V → ℕ} {i : V}
    (h0 : bin i = 0) :
    empiricalDist (singleParticleRestartBin bin i) i = ((∑ j, (bin j : ℝ)) + 1)⁻¹ := by
  have hsum : ∑ j, (singleParticleRestartBin bin i j : ℝ) = (∑ j, (bin j : ℝ)) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ (bin j : ℝ)) (Finset.mem_univ i),
      singleParticleRestartBin_apply_self]
    have hrest : ∑ j ∈ Finset.univ.erase i, (singleParticleRestartBin bin i j : ℝ) =
        ∑ j ∈ Finset.univ.erase i, (bin j : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
      rw [singleParticleRestartBin_apply_of_ne bin (Finset.ne_of_mem_erase hj)]
    rw [hrest]; push_cast; ring
  rw [empiricalDist_apply, singleParticleRestartBin_apply_self, h0, zero_add, Nat.cast_one, hsum,
    one_div]

/-- `empiricalDist (singleParticleRestartBin bin i)` is always a probability distribution. -/
theorem isProbDist_empiricalDist_singleParticleRestartBin [DecidableEq V] (bin : V → ℕ) (i : V) :
    ProbabilityTheory.IsProbDist (empiricalDist (singleParticleRestartBin bin i)) :=
  isProbDist_empiricalDist ⟨i, by simp⟩

/-- On nonempty $V$, `empiricalDist (particleRestartBin bin)` satisfies `IsPosProbDist`. -/
theorem isPosProbDist_empiricalDist_particleRestartBin [Nonempty V] (bin : V → ℕ) :
    IsPosProbDist (empiricalDist (particleRestartBin bin)) := by
  rw [isPosProbDist_empiricalDist_iff]; intro i; rw [particleRestartBin_apply]
  split_ifs with h0
  · exact Nat.one_pos
  · exact Nat.pos_of_ne_zero h0

end FintypeWarmStart
end WarmStartAndRestart

/-! ### 4. Simple-random-walk Metropolis–Hastings on connected graphs -/

section SimpleRandomWalkMH
variable {V : Type*}

private lemma transGen_adj_of_walk {G : SimpleGraph V} {i j : V} (w : G.Walk i j) (hij : i ≠ j) :
    Relation.TransGen G.Adj i j := by
  induction w with
  | nil => exact absurd rfl hij
  | @cons _ b c hab _ ih =>
    by_cases hbc : b = c
    · subst hbc; exact Relation.TransGen.single hab
    · exact Relation.TransGen.head hab (ih hbc)

private lemma transGen_map_rel {r₁ r₂ : V → V → Prop} (h : ∀ a b, r₁ a b → r₂ a b) {i j : V}
    (ht : Relation.TransGen r₁ i j) : Relation.TransGen r₂ i j := by
  induction ht with
  | single hs => exact Relation.TransGen.single (h _ _ hs)
  | tail _ hs ih => exact Relation.TransGen.tail ih (h _ _ hs)

section FintypeWalk
variable [Fintype V]

/-- Simple-random-walk candidate transition kernel $q_{ij} = \mathrm{deg}(i)^{-1} \mathbf{1}_{i
\sim j}$ on an undirected graph $G$. -/
@[nolint defsWithUnderscore]
noncomputable def simpleWalkKernel (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.Adj i j then (G.degree i : ℝ)⁻¹ else 0
/-- Definitional expansion of `simpleWalkKernel`. -/
lemma simpleWalkKernel_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    simpleWalkKernel G = Matrix.of fun i j ↦ if G.Adj i j then (G.degree i : ℝ)⁻¹ else 0 := by rfl
/-- Entrywise evaluation of `simpleWalkKernel`. -/
@[simp, grind =] lemma simpleWalkKernel_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    simpleWalkKernel G i j = if G.Adj i j then (G.degree i : ℝ)⁻¹ else 0 := by rfl

private lemma simpleWalkKernel_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ simpleWalkKernel G i j := by rw [simpleWalkKernel_apply]; split_ifs <;> positivity

private lemma degree_pos_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    (hab : G.Adj a b) : 0 < G.degree a := by
  classical
  rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
  exact ⟨b, (G.mem_neighborFinset a b).mpr hab⟩

/-- Every vertex of a connected graph on a nontrivial finite vertex type has positive degree. -/
theorem degree_pos_of_connected [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (i : V) : 0 < G.degree i := by
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨w⟩ := hConn i j
  cases w with
  | nil => exact absurd rfl hji.symm
  | cons hab _ => exact degree_pos_of_adj hab

/-- On nontrivial finite $V$, `simpleWalkKernel G` is row-stochastic when $G$ is connected. -/
theorem isStochasticMatrix_simpleWalkKernel [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) : ProbabilityTheory.IsStochasticMatrix (simpleWalkKernel G) := by
  classical
  refine ⟨simpleWalkKernel_nonneg G, fun i ↦ ?_⟩
  have hdeg : 0 < (G.degree i : ℝ) := Nat.cast_pos.mpr (degree_pos_of_connected hConn i)
  have hflt : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by
    ext j; simp [SimpleGraph.mem_neighborFinset]
  calc ∑ j, simpleWalkKernel G i j
      = ∑ _j ∈ G.neighborFinset i, (G.degree i : ℝ)⁻¹ := by
          simp only [simpleWalkKernel_apply, ← Finset.sum_filter, hflt]
    _ = 1 := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
            mul_inv_cancel₀ hdeg.ne']

/-- `mhRateMatrix π (simpleWalkKernel G)` is a Markov generator for any $\pi \ge 0$. -/
theorem isMarkovGenerator_mhRateMatrix_simpleWalkKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    {π : V → ℝ} (hπ : ∀ i, 0 ≤ π i) : (mhRateMatrix π (simpleWalkKernel G)).IsMarkovGenerator :=
  isMarkovGenerator_mhRateMatrix (fun i j _ ↦ simpleWalkKernel_nonneg G i j) hπ

/-- `mhRateMatrix π (simpleWalkKernel G)` satisfies detailed balance with respect to $\pi > 0$. -/
theorem isReversibleMeasure_mhRateMatrix_simpleWalkKernel (G : SimpleGraph V)
    [DecidableRel G.Adj] {π : V → ℝ} (hπ : ∀ i, 0 < π i) :
    ProbabilityTheory.IsReversibleMeasure (mhRateMatrix π (simpleWalkKernel G)) π :=
  isReversibleMeasure_mhRateMatrix hπ fun i j _ ↦ simpleWalkKernel_nonneg G i j

/-- On any connected finite graph $G$ with $\pi > 0$, `mhRateMatrix π (simpleWalkKernel G)` is an
irreducible Markov generator. -/
theorem isIrreducibleGenerator_mhRateMatrix_simpleWalkKernel {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) {π : V → ℝ} (hπ : IsPosProbDist π) :
    (mhRateMatrix π (simpleWalkKernel G)).IsIrreducibleGenerator := by
  refine isIrreducibleGenerator_mhRateMatrix hπ.pos
    (fun i j _ ↦ simpleWalkKernel_nonneg G i j) fun i j hij ↦ ?_
  obtain ⟨w⟩ := hConn i j
  refine transGen_map_rel (fun a b hab ↦ ?_) (transGen_adj_of_walk w hij)
  have hda : 0 < (G.degree a : ℝ) := Nat.cast_pos.mpr (degree_pos_of_adj hab)
  have hdb : 0 < (G.degree b : ℝ) := Nat.cast_pos.mpr (degree_pos_of_adj hab.symm)
  exact ⟨G.ne_of_adj hab, by simp [simpleWalkKernel_apply, hab, inv_pos.mpr hda],
    by simp [simpleWalkKernel_apply, hab.symm, inv_pos.mpr hdb]⟩

end FintypeWalk
end SimpleRandomWalkMH

/-! ### 5. Concrete graph benchmarks -/

section GraphBenchmarks

/-! #### 5.1 Circular graph `C₃` and exact `Chi-squared` spectral acceleration -/

/-- Skewed strictly positive target distribution $\pi = [0.9913, 0.0044, 0.0043]$ on `C₃`. -/
@[nolint defsWithUnderscore]
noncomputable def c3Target : Fin 3 → ℝ := ![9913 / 10000, 44 / 10000, 43 / 10000]
/-- Definitional expansion of `c3Target`. -/
lemma c3Target_def : c3Target = ![(9913 / 10000 : ℝ), 44 / 10000, 43 / 10000] := by rfl
/-- `c3Target` is a strictly positive probability distribution on $\mathrm{Fin}\,3$. -/
theorem isPosProbDist_c3Target : IsPosProbDist c3Target := by
  refine isPosProbDist_of_pos_of_sum_eq_one (fun i ↦ ?_) ?_
  · fin_cases i <;> norm_num [c3Target_def]
  · norm_num [c3Target_def, Fin.sum_univ_three]

private lemma c3_mh_entries :
    let Q := mhRateMatrix c3Target (simpleWalkKernel (SimpleGraph.cycleGraph 3))
    (Q 0 0 = -87 / 19826 ∧ Q 0 1 = 22 / 9913 ∧ Q 0 2 = 43 / 19826) ∧
      (Q 1 0 = 1 / 2 ∧ Q 1 1 = -87 / 88 ∧ Q 1 2 = 43 / 88) ∧
      (Q 2 0 = 1 / 2 ∧ Q 2 1 = 1 / 2 ∧ Q 2 2 = -1) := by
  have hadj : ∀ i j : Fin 3, (SimpleGraph.cycleGraph 3).Adj i j ↔ i ≠ j := fun i j ↦ by
    rw [SimpleGraph.cycleGraph_three_eq_top]; exact SimpleGraph.top_adj i j
  have hdeg : ∀ i : Fin 3, (SimpleGraph.cycleGraph 3).degree i = 2 :=
    fun i ↦ SimpleGraph.cycleGraph_degree_three_le (n := 0) (v := i)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    norm_num [mhRateMatrix_diag, mhRateMatrix_of_ne, mhAcceptMatrix_apply,
      simpleWalkKernel_apply, hadj, hdeg, c3Target_def, Fin.univ_succ]

/-- Exact spectral gap $\alpha_* = -\frac{5000}{9913} \approx -0.5044$ of `mhRateMatrix` on
`SimpleGraph.cycleGraph 3` with target `c3Target`. -/
theorem largestNegEigenvalue_c3_mh :
    largestNegEigenvalue
      (mhRateMatrix c3Target (simpleWalkKernel (SimpleGraph.cycleGraph 3))) = -5000 / 9913 := by
  have hπ := isPosProbDist_c3Target
  have hConn : (SimpleGraph.cycleGraph 3).Connected :=
    SimpleGraph.connected_cycleGraph_add_one (n := 2)
  have hIrr := isIrreducibleGenerator_mhRateMatrix_simpleWalkKernel hConn hπ
  have hRev :=
    isReversibleMeasure_mhRateMatrix_simpleWalkKernel (SimpleGraph.cycleGraph 3) hπ.pos
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ := c3_mh_entries
  refine le_antisymm ?_ ?_
  · set α :=
      largestNegEigenvalue (mhRateMatrix c3Target (simpleWalkKernel (SimpleGraph.cycleGraph 3)))
    obtain ⟨hα_neg, hnot_inj⟩ := mem_negEigenvalues_iff.mp (largestNegEigenvalue_mem hπ hIrr hRev)
    have hdet0 : (mhRateMatrix c3Target (simpleWalkKernel (SimpleGraph.cycleGraph 3)) -
        α • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
      by_contra hne
      obtain ⟨u, hu_eq⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
      refine hnot_inj fun x y hxy ↦ sub_eq_zero.mp ?_
      have hsub : (mhRateMatrix c3Target (simpleWalkKernel (SimpleGraph.cycleGraph 3)) -
          α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ (x - y) = 0 := by
        rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
      calc x - y = (↑u⁻¹ * ↑u) *ᵥ (x - y) := by rw [Units.inv_mul, Matrix.one_mulVec]
        _ = ↑u⁻¹ *ᵥ ((mhRateMatrix c3Target (simpleWalkKernel (SimpleGraph.cycleGraph 3)) -
              α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ (x - y)) := by
              rw [hu_eq, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsub, Matrix.mulVec_zero]
    rw [Matrix.det_fin_three] at hdet0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 0),
      (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
      ↓reduceIte, mul_one, mul_zero, sub_zero, h00, h01, h02, h10, h11, h12, h20, h21, h22]
      at hdet0
    have hfac : (-87 / 19826 - α) * (-87 / 88 - α) * (-1 - α) -
        (-87 / 19826 - α) * (43 / 88) * (1 / 2) - 22 / 9913 * (1 / 2) * (-1 - α) +
        22 / 9913 * (43 / 88) * (1 / 2) + 43 / 19826 * (1 / 2) * (1 / 2) -
        43 / 19826 * (-87 / 88 - α) * (1 / 2) = -α * (α + 5000 / 9913) * (α + 131 / 88) := by ring
    rw [hfac, mul_eq_zero, mul_eq_zero, neg_eq_zero] at hdet0
    rcases hdet0 with (h0 | h1) | h2
    · exact absurd h0 hα_neg.ne
    · linarith
    · linarith
  · set v : Fin 3 → ℝ := ![87, -9913, -9913]
    have hv0 : v ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [v] at this
    have hker : (mhRateMatrix c3Target (simpleWalkKernel (SimpleGraph.cycleGraph 3)) -
        (-5000 / 9913 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v = 0 := by
      ext i; fin_cases i <;> norm_num [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        h00, h01, h02, h10, h11, h12, h20, h21, h22]
    refine le_largestNegEigenvalue hπ hIrr hRev (mem_negEigenvalues_iff.mpr ⟨by norm_num, ?_⟩)
    exact fun hinj ↦ hv0 (hinj (by rw [hker, Matrix.mulVec_zero]))

/-- Complete `C₃` `Chi-squared` acceleration benchmark on `SimpleGraph.cycleGraph 3`:
$|\alpha_*| = \frac{5000}{9913} < 1$, optimal damping $d = 2\sqrt{|\alpha_*|}$ accelerates
`chiSqBlockMatrix` to $-\sqrt{5000/9913} < \alpha_*$, and MH Euler transitions at
$\Delta t \in \{0.1, 0.01\}$ are primitive. -/
theorem c3_chiSq_acceleration_benchmark :
    let Q := mhRateMatrix c3Target (simpleWalkKernel (SimpleGraph.cycleGraph 3))
    let d := 2 * Real.sqrt |largestNegEigenvalue Q|
    Q.IsIrreducibleGenerator ∧ ProbabilityTheory.IsReversibleMeasure Q c3Target ∧
      |largestNegEigenvalue Q| < 1 ∧
      largestNegEigenvalue (chiSqBlockMatrix c3Target Q d) = -Real.sqrt (5000 / 9913) ∧
      largestNegEigenvalue (chiSqBlockMatrix c3Target Q d) < largestNegEigenvalue Q ∧
      (eulerTransition Q (1 / 10)).IsPrimitive ∧ (eulerTransition Q (1 / 100)).IsPrimitive := by
  have hπ := isPosProbDist_c3Target
  have hConn : (SimpleGraph.cycleGraph 3).Connected :=
    SimpleGraph.connected_cycleGraph_add_one (n := 2)
  have hIrr := isIrreducibleGenerator_mhRateMatrix_simpleWalkKernel hConn hπ
  have hRev :=
    isReversibleMeasure_mhRateMatrix_simpleWalkKernel (SimpleGraph.cycleGraph 3) hπ.pos
  have habs_eq : |largestNegEigenvalue
      (mhRateMatrix c3Target (simpleWalkKernel (SimpleGraph.cycleGraph 3)))| = 5000 / 9913 := by
    rw [largestNegEigenvalue_c3_mh]; norm_num
  have habs_lt : |largestNegEigenvalue
      (mhRateMatrix c3Target (simpleWalkKernel (SimpleGraph.cycleGraph 3)))| < 1 := by
    rw [habs_eq]; norm_num
  obtain ⟨hopt_eq, hopt_lt⟩ := largestNegEigenvalue_chiSqBlockMatrix_optimal hπ hIrr hRev
  obtain ⟨⟨h00, _, _⟩, ⟨_, h11, _⟩, ⟨_, _, h22⟩⟩ := c3_mh_entries
  refine ⟨hIrr, hRev, habs_lt, by rw [hopt_eq, habs_eq], by rw [hopt_eq]; exact hopt_lt habs_lt,
    (isPrimitive_eulerTransition hIrr (by norm_num) fun i ↦ by
      fin_cases i <;> norm_num [h00, h11, h22]).2.2.2,
    (isPrimitive_eulerTransition hIrr (by norm_num) fun i ↦ by
      fin_cases i <;> norm_num [h00, h11, h22]).2.2.2⟩

/-! #### 5.2 Eight-node two-loop bottleneck graph -/

private def twoLoopAdj (i j : Fin 8) : Prop :=
  (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 5 ∧ j = 7) ∨ (i = 7 ∧ j = 5)

/-- The 8-node two-loop bottleneck graph on $\mathrm{Fin}\,8$ consisting of two 3-cycles
`{0, 1, 2}` and `{5, 6, 7}` bridged by `2 — 3 — 4 — 5`. -/
@[nolint defsWithUnderscore]
def twoLoopGraph : SimpleGraph (Fin 8) where
  Adj := twoLoopAdj
  symm := ⟨fun _ _ h ↦ by simp only [twoLoopAdj, Fin.ext_iff] at h ⊢; omega⟩
  loopless := ⟨fun _ h ↦ by simp only [twoLoopAdj, Fin.ext_iff] at h; omega⟩
/-- Adjacency characterization for `twoLoopGraph`. -/
@[simp, grind =] lemma twoLoopGraph_adj {i j : Fin 8} :
    twoLoopGraph.Adj i j ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 5 ∧ j = 7) ∨ (i = 7 ∧ j = 5) := by rfl
/-- Decidability of adjacency in `twoLoopGraph`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelTwoLoopGraphAdj : DecidableRel twoLoopGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ twoLoopGraph_adj
/-- `twoLoopGraph` is connected. -/
theorem connected_twoLoopGraph : twoLoopGraph.Connected :=
  (SimpleGraph.connected_pathGraph_add_one 7).mono fun _ _ hij ↦ by
    rw [SimpleGraph.pathGraph_adj] at hij; rw [twoLoopGraph_adj]
    exact hij.elim Or.inl (Or.inr ∘ Or.inl)

/-- Bottleneck target $\pi = [\frac{4}{27}, \frac{4}{27}, \frac{4}{27}, \frac{1}{18},
\frac{1}{18}, \frac{4}{27}, \frac{4}{27}, \frac{4}{27}]$ on `twoLoopGraph`. -/
@[nolint defsWithUnderscore]
noncomputable def twoLoopTarget : Fin 8 → ℝ :=
  ![4 / 27, 4 / 27, 4 / 27, 1 / 18, 1 / 18, 4 / 27, 4 / 27, 4 / 27]
/-- Definitional expansion of `twoLoopTarget`. -/
lemma twoLoopTarget_def :
    twoLoopTarget =
      ![(4 / 27 : ℝ), 4 / 27, 4 / 27, 1 / 18, 1 / 18, 4 / 27, 4 / 27, 4 / 27] := by rfl
/-- `twoLoopTarget` is a strictly positive probability distribution on $\mathrm{Fin}\,8$. -/
theorem isPosProbDist_twoLoopTarget : IsPosProbDist twoLoopTarget :=
  isPosProbDist_of_pos_of_sum_eq_one (fun i ↦ by fin_cases i <;> norm_num [twoLoopTarget_def])
    (by norm_num [twoLoopTarget_def, Fin.sum_univ_eight])

/-- Piecewise Nesterov/`con-Fisher` damping schedule $\gamma(t) = 1 / 2$ for $t < 3$ and
$\max(3 / (t - 2), 3 / 5)$ for $t \ge 3$ on the two-loop bottleneck benchmark. -/
@[nolint defsWithUnderscore]
noncomputable def twoLoopDamping (t : ℝ) : ℝ :=
  if t < 3 then 1 / 2 else max (3 / (t - 2)) (3 / 5)
/-- Definitional expansion of `twoLoopDamping`. -/
lemma twoLoopDamping_def :
    twoLoopDamping = fun t ↦ if t < 3 then 1 / 2 else max (3 / (t - 2)) (3 / 5) := by rfl
/-- Pointwise evaluation of `twoLoopDamping`. -/
@[simp, grind =] lemma twoLoopDamping_apply (t : ℝ) :
    twoLoopDamping t = if t < 3 then 1 / 2 else max (3 / (t - 2)) (3 / 5) := by rfl

/-- Uniform lower bound $1 / 2 \le \mathrm{twoLoopDamping}(t)$ for all $t \in \mathbb{R}$. -/
theorem half_le_twoLoopDamping (t : ℝ) : (1 / 2 : ℝ) ≤ twoLoopDamping t := by
  rw [twoLoopDamping_apply]
  split_ifs
  · exact le_rfl
  · exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5) (le_max_right _ _)

/-- Strict positivity $0 < \mathrm{twoLoopDamping}(t)$ for all $t \in \mathbb{R}$. -/
theorem twoLoopDamping_pos (t : ℝ) : 0 < twoLoopDamping t :=
  lt_of_lt_of_le (by norm_num) (half_le_twoLoopDamping t)

/-- Ergodicity and reversibility of `mhRateMatrix` on `twoLoopGraph` for `twoLoopTarget`. -/
theorem twoLoop_mh_ergodic :
    ProbabilityTheory.IsStochasticMatrix (simpleWalkKernel twoLoopGraph) ∧
      (mhRateMatrix twoLoopTarget (simpleWalkKernel twoLoopGraph)).IsIrreducibleGenerator ∧
      ProbabilityTheory.IsReversibleMeasure
        (mhRateMatrix twoLoopTarget (simpleWalkKernel twoLoopGraph)) twoLoopTarget :=
  ⟨isStochasticMatrix_simpleWalkKernel connected_twoLoopGraph,
    isIrreducibleGenerator_mhRateMatrix_simpleWalkKernel connected_twoLoopGraph
      isPosProbDist_twoLoopTarget,
    isReversibleMeasure_mhRateMatrix_simpleWalkKernel twoLoopGraph
      isPosProbDist_twoLoopTarget.pos⟩

/-! #### 5.3 Ising models on hypercube graphs (`L = 13` 1D and 2D free-boundary lattices) -/

private lemma isPosProbDist_div_sum {W : Type*} [Fintype W] [Nonempty W] {w : W → ℝ}
    (hw : ∀ x, 0 < w x) : IsPosProbDist (fun x ↦ w x / ∑ y, w y) := by
  have hZ : 0 < ∑ y, w y := Finset.sum_pos (fun y _ ↦ hw y) Finset.univ_nonempty
  refine isPosProbDist_of_pos_of_sum_eq_one (fun x ↦ div_pos (hw x) hZ) ?_
  simp only [← Finset.sum_div]; exact div_self hZ.ne'

/-- Ising spin encoding $\sigma_i \in \{-1, 1\}$ from a Boolean spin coordinate. -/
@[nolint defsWithUnderscore]
def isingSpin (b : Bool) : ℝ := if b then 1 else -1
/-- Definitional expansion of `isingSpin`. -/
lemma isingSpin_def (b : Bool) : isingSpin b = if b then 1 else -1 := by rfl
/-- Every Ising spin squares to $1$. -/
@[simp, grind =] lemma isingSpin_sq (b : Bool) : isingSpin b ^ 2 = 1 := by
  cases b <;> norm_num [isingSpin]

/-- Critical inverse temperature $\beta = \frac{\ln(1 + \sqrt{2})}{2}$ used in the Ising
benchmarks (`main.tex` line 1245). -/
@[nolint defsWithUnderscore]
noncomputable def isingCriticalBeta : ℝ := Real.log (1 + Real.sqrt 2) / 2
/-- Definitional expansion of `isingCriticalBeta`. -/
lemma isingCriticalBeta_def : isingCriticalBeta = Real.log (1 + Real.sqrt 2) / 2 := by rfl
/-- Strict positivity $0 < \beta$ of `isingCriticalBeta`. -/
theorem isingCriticalBeta_pos : 0 < isingCriticalBeta :=
  div_pos (Real.log_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]))
    (by norm_num)

/-- Unnormalized Ising Boltzmann weight
$\exp\!\bigl(\beta \sum_{(i,j) \in E_{\mathrm{lat}}} \sigma_i \sigma_j\bigr)$ with unit couplings
$J_{ij} = 1$ on an arbitrary finite lattice graph $G_{\mathrm{lat}}$. -/
@[nolint defsWithUnderscore]
noncomputable def isingGraphWeight {S : Type*} [Fintype S] (G_lat : SimpleGraph S)
    [DecidableRel G_lat.Adj] (β : ℝ) (σ : S → Bool) : ℝ :=
  Real.exp (β * ((1 / 2 : ℝ) * ∑ i : S, ∑ j : S,
    if G_lat.Adj i j then isingSpin (σ i) * isingSpin (σ j) else 0))
/-- Definitional expansion of `isingGraphWeight`. -/
lemma isingGraphWeight_def {S : Type*} [Fintype S] (G_lat : SimpleGraph S)
    [DecidableRel G_lat.Adj] (β : ℝ) (σ : S → Bool) :
    isingGraphWeight G_lat β σ =
      Real.exp (β * ((1 / 2 : ℝ) * ∑ i : S, ∑ j : S,
        if G_lat.Adj i j then isingSpin (σ i) * isingSpin (σ j) else 0)) := by rfl
/-- Strict positivity of `isingGraphWeight`. -/
theorem isingGraphWeight_pos {S : Type*} [Fintype S] (G_lat : SimpleGraph S)
    [DecidableRel G_lat.Adj] (β : ℝ) (σ : S → Bool) : 0 < isingGraphWeight G_lat β σ :=
  Real.exp_pos _

/-- Normalized Ising Gibbs target distribution
$\pi(\sigma) = \frac{1}{Z}\exp\bigl(\beta \sum_{(i,j) \in E_{\mathrm{lat}}} \sigma_i \sigma_j\bigr)$
on the hypercube state space $S \to \mathrm{Bool}$. -/
@[nolint defsWithUnderscore]
noncomputable def isingGraphTarget {S : Type*} [Fintype S] [DecidableEq S] (G_lat : SimpleGraph S)
    [DecidableRel G_lat.Adj] (β : ℝ) (σ : S → Bool) : ℝ :=
  isingGraphWeight G_lat β σ / ∑ τ : S → Bool, isingGraphWeight G_lat β τ
/-- Definitional expansion of `isingGraphTarget`. -/
lemma isingGraphTarget_def {S : Type*} [Fintype S] [DecidableEq S] (G_lat : SimpleGraph S)
    [DecidableRel G_lat.Adj] (β : ℝ) (σ : S → Bool) :
    isingGraphTarget G_lat β σ =
      isingGraphWeight G_lat β σ / ∑ τ : S → Bool, isingGraphWeight G_lat β τ := by rfl

/-- `isingGraphTarget G_lat β` is a strictly positive probability distribution on
$S \to \mathrm{Bool}$. -/
theorem isPosProbDist_isingGraphTarget {S : Type*} [Fintype S] [DecidableEq S]
    (G_lat : SimpleGraph S) [DecidableRel G_lat.Adj] (β : ℝ) :
    IsPosProbDist (isingGraphTarget G_lat β) :=
  isPosProbDist_div_sum (isingGraphWeight_pos G_lat β)

/-- Ergodicity, reversibility, and $Z$-invariance of single-spin-flip `mhRateMatrix` on the
configuration hypercube `SimpleGraph.hammingGraph S Bool` for any nonempty finite lattice
`G_lat`. -/
theorem isingGraph_mh_ergodic {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (G_lat : SimpleGraph S) [DecidableRel G_lat.Adj] (β : ℝ) :
    ProbabilityTheory.IsStochasticMatrix
        (simpleWalkKernel (SimpleGraph.hammingGraph S Bool)) ∧
      (mhRateMatrix (isingGraphTarget G_lat β)
        (simpleWalkKernel (SimpleGraph.hammingGraph S Bool))).IsIrreducibleGenerator ∧
      ProbabilityTheory.IsReversibleMeasure
        (mhRateMatrix (isingGraphTarget G_lat β)
          (simpleWalkKernel (SimpleGraph.hammingGraph S Bool)))
        (isingGraphTarget G_lat β) ∧
      mhRateMatrix (isingGraphWeight G_lat β)
          (simpleWalkKernel (SimpleGraph.hammingGraph S Bool)) =
        mhRateMatrix (isingGraphTarget G_lat β)
          (simpleWalkKernel (SimpleGraph.hammingGraph S Bool)) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have _ : Nontrivial (S → Bool) :=
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by have := congrFun h s₀; simp at this⟩
  set Z : ℝ := ∑ τ : S → Bool, isingGraphWeight G_lat β τ
  have hZ : 0 < Z :=
    Finset.sum_pos (fun τ _ ↦ isingGraphWeight_pos G_lat β τ) Finset.univ_nonempty
  have hscale : isingGraphWeight G_lat β = Z • isingGraphTarget G_lat β := by
    ext σ; simp only [Pi.smul_apply, smul_eq_mul, isingGraphTarget_def]
    exact (mul_div_cancel₀ _ hZ.ne').symm
  exact ⟨isStochasticMatrix_simpleWalkKernel SimpleGraph.connected_hammingGraph,
    isIrreducibleGenerator_mhRateMatrix_simpleWalkKernel SimpleGraph.connected_hammingGraph
      (isPosProbDist_isingGraphTarget G_lat β),
    isReversibleMeasure_mhRateMatrix_simpleWalkKernel (SimpleGraph.hammingGraph S Bool)
      (isPosProbDist_isingGraphTarget G_lat β).pos,
    by rw [hscale, mhRateMatrix_smul_pos hZ]⟩

/-- Unnormalized 1D Ising Boltzmann weight with free boundary conditions on $L$ sites:
$\exp\!\bigl(\beta \sum_{k=0}^{L-2} \sigma_k \sigma_{k+1}\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def ising1DWeight (L : ℕ) (β : ℝ) (σ : Fin L → Bool) : ℝ :=
  Real.exp (β * ∑ k : Fin (L - 1),
    isingSpin (σ ⟨k.1, by omega⟩) * isingSpin (σ ⟨k.1 + 1, by omega⟩))
/-- Definitional expansion of `ising1DWeight`. -/
lemma ising1DWeight_def (L : ℕ) (β : ℝ) (σ : Fin L → Bool) :
    ising1DWeight L β σ =
      Real.exp (β * ∑ k : Fin (L - 1),
        isingSpin (σ ⟨k.1, by omega⟩) * isingSpin (σ ⟨k.1 + 1, by omega⟩)) := by rfl

/-- Exact equality between `ising1DWeight L β` and
`isingGraphWeight (SimpleGraph.pathGraph L) β`. -/
theorem ising1DWeight_eq_isingGraphWeight_pathGraph (L : ℕ) (β : ℝ) (σ : Fin L → Bool) :
    ising1DWeight L β σ = isingGraphWeight (SimpleGraph.pathGraph L) β σ := by
  rw [ising1DWeight_def, isingGraphWeight_def]
  congr 2
  set f : Fin L → Fin L → ℝ := fun i j ↦ isingSpin (σ i) * isingSpin (σ j)
  have hf_symm : ∀ i j, f j i = f i j := fun i j ↦ mul_comm _ _
  have hadj_split : ∀ i j : Fin L,
      (if (SimpleGraph.pathGraph L).Adj i j then f i j else 0) =
        (if (i : ℕ) + 1 = j then f i j else 0) +
          (if (j : ℕ) + 1 = i then f i j else 0) := by
    intro i j
    simp only [SimpleGraph.pathGraph_adj]
    split_ifs <;> try omega
    all_goals ring
  have hsum_symm :
      (∑ i : Fin L, ∑ j : Fin L, if (j : ℕ) + 1 = i then f i j else 0) =
        ∑ i : Fin L, ∑ j : Fin L, if (i : ℕ) + 1 = j then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hf_symm i j]
  have hhalf :
      (1 / 2 : ℝ) * ∑ i : Fin L, ∑ j : Fin L,
          (if (SimpleGraph.pathGraph L).Adj i j then f i j else 0) =
        ∑ i : Fin L, ∑ j : Fin L, if (i : ℕ) + 1 = j then f i j else 0 := by
    simp_rw [hadj_split, Finset.sum_add_distrib, hsum_symm]; ring
  rw [hhalf]
  cases L with
  | zero => simp
  | succ m =>
    have hinner : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1), if (i : ℕ) + 1 = j then f i j else 0) =
          if h : (i : ℕ) < m then f i ⟨i.1 + 1, by omega⟩ else 0 := by
      intro i
      by_cases hi : (i : ℕ) < m
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
        · simp
        · intro j _ hj; exact ite_eq_right_iff.mpr fun heq ↦ (hj (Fin.ext heq.symm)).elim
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_zero]
        intro j _; exact ite_eq_right_iff.mpr fun heq ↦ by omega
    simp_rw [hinner]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
      add_zero]
    rfl

/-- Normalized 1D Ising target distribution on $L$ sites (`main.tex` Section 6.4,
lines 1237–1258). -/
@[nolint defsWithUnderscore]
noncomputable def ising1DTarget (L : ℕ) (β : ℝ) (σ : Fin L → Bool) : ℝ :=
  ising1DWeight L β σ / ∑ τ : Fin L → Bool, ising1DWeight L β τ
/-- Definitional expansion of `ising1DTarget`. -/
lemma ising1DTarget_def (L : ℕ) (β : ℝ) (σ : Fin L → Bool) :
    ising1DTarget L β σ = ising1DWeight L β σ / ∑ τ : Fin L → Bool, ising1DWeight L β τ := by rfl

/-- `ising1DTarget L β` coincides with `isingGraphTarget (SimpleGraph.pathGraph L) β`. -/
theorem ising1DTarget_eq_isingGraphTarget_pathGraph (L : ℕ) (β : ℝ) :
    ising1DTarget L β = isingGraphTarget (SimpleGraph.pathGraph L) β := by
  ext σ
  simp only [ising1DTarget_def, isingGraphTarget_def, ising1DWeight_eq_isingGraphWeight_pathGraph]

/-- Cardinality $2^{13} = 8192$ of the $L = 13$ Ising hypercube state space (`main.tex` line 1252).
-/
theorem card_hypercube_thirteen : Fintype.card (Fin 13 → Bool) = 8192 := by
  norm_num [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- `ising1DTarget L β` is a strictly positive probability distribution on `Fin L → Bool`. -/
theorem isPosProbDist_ising1DTarget (L : ℕ) (β : ℝ) : IsPosProbDist (ising1DTarget L β) :=
  isPosProbDist_div_sum fun σ ↦ by rw [ising1DWeight_def]; exact Real.exp_pos _

/-- Ergodicity, reversibility, and $Z$-invariance of single-spin-flip `mhRateMatrix` on
`SimpleGraph.hypercubeGraph 13` for the v3 Section 6.4 1D critical Ising model ($L = 13$,
$\beta = \frac{\ln(1 + \sqrt{2})}{2}$, $2^{13} = 8192$ states). -/
theorem ising1D_mh_ergodic :
    ProbabilityTheory.IsStochasticMatrix (simpleWalkKernel (SimpleGraph.hypercubeGraph 13)) ∧
      (mhRateMatrix (ising1DTarget 13 isingCriticalBeta)
        (simpleWalkKernel (SimpleGraph.hypercubeGraph 13))).IsIrreducibleGenerator ∧
      ProbabilityTheory.IsReversibleMeasure
        (mhRateMatrix (ising1DTarget 13 isingCriticalBeta)
          (simpleWalkKernel (SimpleGraph.hypercubeGraph 13)))
        (ising1DTarget 13 isingCriticalBeta) ∧
      mhRateMatrix (ising1DWeight 13 isingCriticalBeta)
          (simpleWalkKernel (SimpleGraph.hypercubeGraph 13)) =
        mhRateMatrix (ising1DTarget 13 isingCriticalBeta)
          (simpleWalkKernel (SimpleGraph.hypercubeGraph 13)) := by
  have _ : Nontrivial (Fin 13 → Bool) :=
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by have := congrFun h 0; simp at this⟩
  set Z : ℝ := ∑ τ : Fin 13 → Bool, ising1DWeight 13 isingCriticalBeta τ
  have hZ : 0 < Z :=
    Finset.sum_pos (fun τ _ ↦ by rw [ising1DWeight_def]; exact Real.exp_pos _)
      Finset.univ_nonempty
  have hscale : ising1DWeight 13 isingCriticalBeta = Z • ising1DTarget 13 isingCriticalBeta := by
    ext σ; simp only [Pi.smul_apply, smul_eq_mul, ising1DTarget_def]
    exact (mul_div_cancel₀ _ hZ.ne').symm
  exact ⟨isStochasticMatrix_simpleWalkKernel (SimpleGraph.connected_hypercubeGraph 13),
    isIrreducibleGenerator_mhRateMatrix_simpleWalkKernel (SimpleGraph.connected_hypercubeGraph 13)
      (isPosProbDist_ising1DTarget 13 isingCriticalBeta),
    isReversibleMeasure_mhRateMatrix_simpleWalkKernel (SimpleGraph.hypercubeGraph 13)
      (isPosProbDist_ising1DTarget 13 isingCriticalBeta).pos,
    by rw [hscale, mhRateMatrix_smul_pos hZ]⟩

/-- Unnormalized 2D Ising Boltzmann weight on `Combinatorics.Grid.rectGridGraph r c`
(`main.tex` lines 1237–1245 and Appendix F.2, Table 3). -/
@[nolint defsWithUnderscore]
noncomputable def ising2DWeight (r c : ℕ) (β : ℝ) (σ : Fin r × Fin c → Bool) : ℝ :=
  isingGraphWeight (Combinatorics.Grid.rectGridGraph r c) β σ
/-- Definitional expansion of `ising2DWeight`. -/
lemma ising2DWeight_def (r c : ℕ) (β : ℝ) (σ : Fin r × Fin c → Bool) :
    ising2DWeight r c β σ = isingGraphWeight (Combinatorics.Grid.rectGridGraph r c) β σ := by rfl

/-- Normalized 2D Ising target distribution on `Combinatorics.Grid.rectGridGraph r c`. -/
@[nolint defsWithUnderscore]
noncomputable def ising2DTarget (r c : ℕ) (β : ℝ) (σ : Fin r × Fin c → Bool) : ℝ :=
  isingGraphTarget (Combinatorics.Grid.rectGridGraph r c) β σ
/-- Definitional expansion of `ising2DTarget`. -/
lemma ising2DTarget_def (r c : ℕ) (β : ℝ) (σ : Fin r × Fin c → Bool) :
    ising2DTarget r c β σ = isingGraphTarget (Combinatorics.Grid.rectGridGraph r c) β σ := by rfl

/-- `ising2DTarget r c β` is a strictly positive probability distribution on
`Fin r × Fin c → Bool`. -/
theorem isPosProbDist_ising2DTarget (r c : ℕ) (β : ℝ) : IsPosProbDist (ising2DTarget r c β) :=
  isPosProbDist_isingGraphTarget (Combinatorics.Grid.rectGridGraph r c) β

/-- Ergodicity, reversibility, and $Z$-invariance of single-spin-flip `mhRateMatrix` on the 2D
Ising configuration hypercube for any positive grid dimensions $r, c > 0$. -/
theorem ising2D_mh_ergodic {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (β : ℝ) :
    ProbabilityTheory.IsStochasticMatrix
        (simpleWalkKernel (SimpleGraph.hammingGraph (Fin r × Fin c) Bool)) ∧
      (mhRateMatrix (ising2DTarget r c β)
        (simpleWalkKernel (SimpleGraph.hammingGraph (Fin r × Fin c) Bool))).IsIrreducibleGenerator ∧
      ProbabilityTheory.IsReversibleMeasure
        (mhRateMatrix (ising2DTarget r c β)
          (simpleWalkKernel (SimpleGraph.hammingGraph (Fin r × Fin c) Bool)))
        (ising2DTarget r c β) ∧
      mhRateMatrix (ising2DWeight r c β)
          (simpleWalkKernel (SimpleGraph.hammingGraph (Fin r × Fin c) Bool)) =
        mhRateMatrix (ising2DTarget r c β)
          (simpleWalkKernel (SimpleGraph.hammingGraph (Fin r × Fin c) Bool)) := by
  have _ : Nonempty (Fin r × Fin c) := ⟨⟨⟨0, hr⟩, ⟨0, hc⟩⟩⟩
  exact isingGraph_mh_ergodic (Combinatorics.Grid.rectGridGraph r c) β

/-- Cardinality $2^{9} = 512$ of the $3 \times 3$ 2D Ising state space (Appendix F.2). -/
theorem card_ising2D_three : Fintype.card (Fin 3 × Fin 3 → Bool) = 512 := by
  norm_num [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]

/-- Cardinality $2^{16} = 65536$ of the $4 \times 4$ 2D Ising state space (Appendix F.2). -/
theorem card_ising2D_four : Fintype.card (Fin 4 × Fin 4 → Bool) = 65536 := by
  norm_num [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]

/-! #### 5.3b Hypercube graph on `Fin 6 → Bool` with antipodal bimodal target (earlier revision) -/

/-- Unnormalized bimodal weight assigning $16$ to the two antipodal vertices and $1$ elsewhere. -/
@[nolint defsWithUnderscore]
def hypercubeBimodalWeight {d : ℕ} (x : Fin d → Bool) : ℝ :=
  if x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) then 16 else 1
/-- Definitional expansion of `hypercubeBimodalWeight`. -/
lemma hypercubeBimodalWeight_def {d : ℕ} (x : Fin d → Bool) : hypercubeBimodalWeight x =
    if x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) then 16 else 1 := by rfl
/-- Normalized bimodal target $\pi = \frac{1}{Z}[16, 1, \dots, 1, 16]$ on `Fin 6 → Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def hypercubeBimodalTarget (x : Fin 6 → Bool) : ℝ :=
  hypercubeBimodalWeight x / ∑ y : Fin 6 → Bool, hypercubeBimodalWeight y
/-- Definitional expansion of `hypercubeBimodalTarget`. -/
lemma hypercubeBimodalTarget_def (x : Fin 6 → Bool) : hypercubeBimodalTarget x =
    hypercubeBimodalWeight x / ∑ y : Fin 6 → Bool, hypercubeBimodalWeight y := by rfl

/-- Exact partition function $Z = 94$ of `hypercubeBimodalWeight` on `Fin 6 → Bool`. -/
theorem sum_hypercubeBimodalWeight_six :
    ∑ y : Fin 6 → Bool, hypercubeBimodalWeight y = 94 := by
  have hne : (fun _ : Fin 6 ↦ false) ≠ (fun _ : Fin 6 ↦ true) := fun h ↦ by
    have := congrFun h 0; simp at this
  have hdec : ∀ y : Fin 6 → Bool, hypercubeBimodalWeight y =
      1 + (if y = (fun _ ↦ false) then 15 else 0) +
        (if y = (fun _ ↦ true) then 15 else 0) := by
    intro y; rw [hypercubeBimodalWeight_def]
    by_cases hf : y = (fun _ ↦ false)
    · subst hf; simp [hne]; norm_num
    · by_cases ht : y = (fun _ ↦ true)
      · subst ht; simp [hf]; norm_num
      · simp [hf, ht]
  simp_rw [hdec]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (fun _ : Fin 6 ↦ false),
    Finset.sum_ite_eq' Finset.univ (fun _ : Fin 6 ↦ true)]
  norm_num [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- `hypercubeBimodalTarget` is a strictly positive probability distribution on `Fin 6 → Bool`. -/
theorem isPosProbDist_hypercubeBimodalTarget : IsPosProbDist hypercubeBimodalTarget :=
  isPosProbDist_div_sum fun x ↦ by rw [hypercubeBimodalWeight_def]; split_ifs <;> norm_num

/-- Nesterov/`con-Fisher` damping schedule $\gamma(t) = \max(2\sqrt{-\alpha_*} / t, 17 / 100)$
for the hypercube benchmark. -/
@[nolint defsWithUnderscore]
noncomputable def hypercubeDamping (αs t : ℝ) : ℝ := max (2 * Real.sqrt (-αs) / t) (17 / 100)
/-- Definitional expansion of `hypercubeDamping`. -/
lemma hypercubeDamping_def :
    hypercubeDamping = fun αs t ↦ max (2 * Real.sqrt (-αs) / t) (17 / 100) := by rfl
/-- Pointwise evaluation of `hypercubeDamping`. -/
@[simp, grind =] lemma hypercubeDamping_apply (αs t : ℝ) :
    hypercubeDamping αs t = max (2 * Real.sqrt (-αs) / t) (17 / 100) := by rfl

/-- Uniform lower bound $17 / 100 \le \mathrm{hypercubeDamping}(\alpha_*, t)$. -/
theorem hypercubeDamping_ge (αs t : ℝ) : (17 / 100 : ℝ) ≤ hypercubeDamping αs t := by
  rw [hypercubeDamping_apply]
  exact le_max_right _ _

/-- Strict positivity $0 < \mathrm{hypercubeDamping}(\alpha_*, t)$. -/
theorem hypercubeDamping_pos (αs t : ℝ) : 0 < hypercubeDamping αs t :=
  lt_of_lt_of_le (by norm_num) (hypercubeDamping_ge αs t)

/-- Ergodicity, reversibility, and $Z$-invariance of `mhRateMatrix` on
`SimpleGraph.hypercubeGraph 6`. -/
theorem hypercube_mh_ergodic :
    ProbabilityTheory.IsStochasticMatrix (simpleWalkKernel (SimpleGraph.hypercubeGraph 6)) ∧
      (mhRateMatrix hypercubeBimodalTarget
        (simpleWalkKernel (SimpleGraph.hypercubeGraph 6))).IsIrreducibleGenerator ∧
      ProbabilityTheory.IsReversibleMeasure
        (mhRateMatrix hypercubeBimodalTarget (simpleWalkKernel (SimpleGraph.hypercubeGraph 6)))
        hypercubeBimodalTarget ∧
      mhRateMatrix hypercubeBimodalWeight (simpleWalkKernel (SimpleGraph.hypercubeGraph 6)) =
        mhRateMatrix hypercubeBimodalTarget (simpleWalkKernel (SimpleGraph.hypercubeGraph 6)) := by
  have _ : Nontrivial (Fin 6 → Bool) :=
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by have := congrFun h 0; simp at this⟩
  have hscale : hypercubeBimodalWeight = (94 : ℝ) • hypercubeBimodalTarget := by
    ext x; simp [hypercubeBimodalTarget_def, sum_hypercubeBimodalWeight_six]; ring
  exact ⟨isStochasticMatrix_simpleWalkKernel (SimpleGraph.connected_hypercubeGraph 6),
    isIrreducibleGenerator_mhRateMatrix_simpleWalkKernel (SimpleGraph.connected_hypercubeGraph 6)
      isPosProbDist_hypercubeBimodalTarget,
    isReversibleMeasure_mhRateMatrix_simpleWalkKernel (SimpleGraph.hypercubeGraph 6)
      isPosProbDist_hypercubeBimodalTarget.pos,
    by rw [hscale, mhRateMatrix_smul_pos (by norm_num : (0 : ℝ) < 94)]⟩

/-! #### 5.4 `25 × 25` lattice graph and bimodal Gaussian mixture -/

/-- Uniform grid embedding of $\mathrm{Fin}\,25 \times \mathrm{Fin}\,25$ into $[0, 1]^2$. -/
@[nolint defsWithUnderscore]
noncomputable def latticePoint25 (u : Fin 25 × Fin 25) : ℝ × ℝ := ((u.1 : ℝ) / 24, (u.2 : ℝ) / 24)
/-- Definitional expansion of `latticePoint25`. -/
lemma latticePoint25_def (u : Fin 25 × Fin 25) :
    latticePoint25 u = ((u.1 : ℝ) / 24, (u.2 : ℝ) / 24) := by rfl
/-- First coordinate of `latticePoint25`. -/
@[simp, grind =] lemma latticePoint25_fst (u : Fin 25 × Fin 25) :
    (latticePoint25 u).1 = (u.1 : ℝ) / 24 := by rfl
/-- Second coordinate of `latticePoint25`. -/
@[simp, grind =] lemma latticePoint25_snd (u : Fin 25 × Fin 25) :
    (latticePoint25 u).2 = (u.2 : ℝ) / 24 := by rfl

/-- Unnormalized bimodal Gaussian mixture weight $\exp(-10\|x - x_1\|_2^2) +
\exp(-40\|x - x_2\|_2^2)$ on the `25 × 25` lattice with $x_1 = (0.25, 0.25)$ and
$x_2 = (0.75, 0.75)$. -/
@[nolint defsWithUnderscore]
noncomputable def latticeGaussianWeight (u : Fin 25 × Fin 25) : ℝ :=
  let x := latticePoint25 u
  Real.exp (-10 * ((x.1 - 1 / 4) ^ 2 + (x.2 - 1 / 4) ^ 2)) +
    Real.exp (-40 * ((x.1 - 3 / 4) ^ 2 + (x.2 - 3 / 4) ^ 2))
/-- Definitional expansion of `latticeGaussianWeight`. -/
lemma latticeGaussianWeight_def (u : Fin 25 × Fin 25) : latticeGaussianWeight u =
    Real.exp (-10 * (((latticePoint25 u).1 - 1 / 4) ^ 2 + ((latticePoint25 u).2 - 1 / 4) ^ 2)) +
      Real.exp (-40 * (((latticePoint25 u).1 - 3 / 4) ^ 2 +
        ((latticePoint25 u).2 - 3 / 4) ^ 2)) := by rfl

/-- Normalized bimodal Gaussian mixture target distribution on $\mathrm{Fin}\,25 \times
\mathrm{Fin}\,25$. -/
@[nolint defsWithUnderscore]
noncomputable def latticeGaussianMixture (u : Fin 25 × Fin 25) : ℝ :=
  latticeGaussianWeight u / ∑ v : Fin 25 × Fin 25, latticeGaussianWeight v
/-- Definitional expansion of `latticeGaussianMixture`. -/
lemma latticeGaussianMixture_def (u : Fin 25 × Fin 25) : latticeGaussianMixture u =
    latticeGaussianWeight u / ∑ v : Fin 25 × Fin 25, latticeGaussianWeight v := by rfl

private lemma latticeGaussianWeight_pos (u : Fin 25 × Fin 25) : 0 < latticeGaussianWeight u := by
  rw [latticeGaussianWeight_def]; exact add_pos (Real.exp_pos _) (Real.exp_pos _)

/-- `latticeGaussianMixture` is a strictly positive probability distribution on
`Fin 25 × Fin 25`. -/
theorem isPosProbDist_latticeGaussianMixture : IsPosProbDist latticeGaussianMixture :=
  isPosProbDist_div_sum latticeGaussianWeight_pos

/-- Ergodicity, reversibility, and $Z$-invariance of `mhRateMatrix` on
`Combinatorics.Grid.rectGridGraph 25 25`. -/
theorem lattice_mh_ergodic :
    ProbabilityTheory.IsStochasticMatrix
        (simpleWalkKernel (Combinatorics.Grid.rectGridGraph 25 25)) ∧
      (mhRateMatrix latticeGaussianMixture
        (simpleWalkKernel (Combinatorics.Grid.rectGridGraph 25 25))).IsIrreducibleGenerator ∧
      ProbabilityTheory.IsReversibleMeasure
        (mhRateMatrix latticeGaussianMixture
          (simpleWalkKernel (Combinatorics.Grid.rectGridGraph 25 25)))
        latticeGaussianMixture ∧
      mhRateMatrix latticeGaussianWeight
          (simpleWalkKernel (Combinatorics.Grid.rectGridGraph 25 25)) =
        mhRateMatrix latticeGaussianMixture
          (simpleWalkKernel (Combinatorics.Grid.rectGridGraph 25 25)) := by
  have _ : Nontrivial (Fin 25 × Fin 25) :=
    ⟨(0, 0), (1, 0), fun h ↦ by have := congrArg Prod.fst h; simp at this⟩
  set Z : ℝ := ∑ v : Fin 25 × Fin 25, latticeGaussianWeight v
  have hZ : 0 < Z := Finset.sum_pos (fun v _ ↦ latticeGaussianWeight_pos v) Finset.univ_nonempty
  have hscale : latticeGaussianWeight = Z • latticeGaussianMixture := by
    ext u; simp only [Pi.smul_apply, smul_eq_mul, latticeGaussianMixture_def]
    exact (mul_div_cancel₀ _ hZ.ne').symm
  exact ⟨isStochasticMatrix_simpleWalkKernel Combinatorics.Grid.connected_rectGridGraph,
    isIrreducibleGenerator_mhRateMatrix_simpleWalkKernel
      Combinatorics.Grid.connected_rectGridGraph isPosProbDist_latticeGaussianMixture,
    isReversibleMeasure_mhRateMatrix_simpleWalkKernel (Combinatorics.Grid.rectGridGraph 25 25)
      isPosProbDist_latticeGaussianMixture.pos,
    by rw [hscale, mhRateMatrix_smul_pos hZ]⟩

end GraphBenchmarks

end Papers.arxiv_2505_12599
