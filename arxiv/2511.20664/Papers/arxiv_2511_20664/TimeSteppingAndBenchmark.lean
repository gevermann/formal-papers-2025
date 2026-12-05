module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vienna B. Rossmanith, "A Modified BGK
   Collision Operator for Exact Conservation in Numerical Solutions of Boltzmann-BGK",
   arXiv:2511.20664, https://arxiv.org/abs/2511.20664v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Papers.arxiv_2511_20664.ModifiedCollision

/-!
# Strang Operator Splitting, Algorithms 1–2, and Section 5 Sod-Type Benchmark

This module formalizes the Strang operator splitting scheme of Section 3 (`\eqref{eqn:splitting}`),
Algorithms 1 and 2 of Section 4, and the
shock-tube benchmark and conservation metrics of Section 5 of
Rossmanith, *A Modified BGK Collision Operator for Exact Conservation in Numerical Solutions of
Boltzmann-BGK* (`arXiv:2511.20664`):

1. **Continuous Lax–Wendroff characteristic relation
   (`\eqref{eqn:taylor-time}`–`\eqref{eqn:taylor-time-2}`)**: exact time-to-space derivative
   conversion $\partial_t^k g(x - v t) = (-v)^k g^{(k)}(x - v t)$ and exact discrete
   reproduction of cubic characteristic solutions by `transportNegStencil` and
   `transportPosStencil`.
2. **Algorithm 1 (`initDistribution`) & Algorithm 2 (`TimeStepConfig`, `strangTimeStep`,
   `runSimulation`)**: mesh initialization, CFL-adjusted step size $\Delta t = T_{\mathrm{final}} /
   \lceil T_{\mathrm{final}} / \Delta t_0 \rceil$, half-step collision weight
   $\theta(\Delta t / 2, \varepsilon)$, Strang splitting
   $\mathcal{C}_{\theta} \circ \mathcal{T}_{\Delta t} \circ \mathcal{C}_{\theta}$, single-step and
   $n$-step exact conservation of total mass, momentum, and energy, and exact vanishing of the
   Section 5 relative deviations $\Delta \rho^n = \Delta m^n = \Delta \mathcal{E}^n = 0$.
3. **Section 5 Sod-type benchmark (`sodMesh`, `sodConfig`, `sodInitialDistribution`)**: exact
   rational verification of the grid and time-step parameters ($N_x = 256$, $N_v = 128$,
   $\mathrm{nSteps} = 59$, $\Delta t = 4/1475$, $\mathrm{CFL}_{\mathrm{eff}} = 14336/7375$),
   unconditional positivity of $f^0_{ij}$, $\rho^0_i$, and $T^0_i$, strict negativity of $d^0_i$,
   strict positivity of initial mass, momentum, and energy denominators ($\sum_{i,j} f^0_{ij} > 0$,
   $\sum_{i,j} v_j f^0_{ij} > 0$, $\sum_{i,j} v_j^2 f^0_{ij} > 0$), and
   unconditional exact conservation across the first collision and transport stages.

## Main declarations

* `Papers.arxiv_2511_20664.characteristic_iteratedDeriv_time`,
  `Papers.arxiv_2511_20664.transportStep_exact_cubic_characteristic`: continuous Lax–Wendroff
  time-to-space derivative relation and exact advection of cubic traveling waves.
* `Papers.arxiv_2511_20664.initDistribution`,
  `Papers.arxiv_2511_20664.initDistribution_pos`,
  `Papers.arxiv_2511_20664.discreteMass_initDistribution_pos`,
  `Papers.arxiv_2511_20664.discreteTemperature_initDistribution_pos`: Algorithm 1 initialization
  and moment positivity.
* `Papers.arxiv_2511_20664.TimeStepConfig`,
  `Papers.arxiv_2511_20664.strangTimeStep`,
  `Papers.arxiv_2511_20664.runSimulation`: Algorithm 2 configuration, Strang splitting step, and
  multi-step simulation map.
* `Papers.arxiv_2511_20664.strangTimeStep_conserves_totalMass`,
  `Papers.arxiv_2511_20664.strangTimeStep_conserves_totalMomentum`,
  `Papers.arxiv_2511_20664.strangTimeStep_conserves_totalEnergy`,
  `Papers.arxiv_2511_20664.runSimulation_conserves_totalMass`,
  `Papers.arxiv_2511_20664.runSimulation_conserves_totalMomentum`,
  `Papers.arxiv_2511_20664.runSimulation_conserves_totalEnergy`: exact single-step and $n$-step
  global conservation laws.
* `Papers.arxiv_2511_20664.relativeMassChange`,
  `Papers.arxiv_2511_20664.relativeMomentumChange`,
  `Papers.arxiv_2511_20664.relativeEnergyChange`,
  `Papers.arxiv_2511_20664.runSimulation_relativeMassChange_eq_zero`,
  `Papers.arxiv_2511_20664.runSimulation_relativeMomentumChange_eq_zero`,
  `Papers.arxiv_2511_20664.runSimulation_relativeEnergyChange_eq_zero`: Section 5 relative
  conservation error metrics and exact zero-deviation theorems.
* `Papers.arxiv_2511_20664.sodMesh`, `Papers.arxiv_2511_20664.sodConfig`,
  `Papers.arxiv_2511_20664.sodInitialDistribution`,
  `Papers.arxiv_2511_20664.sodInitialDistribution_denominators_pos`: Section 5 shock-tube
  benchmark instantiation and unconditional denominator nonvanishing.

## Source correspondence

* `sec3_numerical.tex` (`\label{eqn:splitting}`,
  `\label{eqn:taylor-time}`–`\label{eqn:taylor-time-2}`): `characteristic_iteratedDeriv_time`,
  `transportStep_exact_cubic_characteristic`, `strangTimeStep`.
* `sec4_modified.tex`: `initDistribution`,
  `TimeStepConfig`, `runSimulation`, and multi-step conservation theorems.
* `sec5_results.tex` (`\label{sec:numerical-results}`, lines 14–65): `sodMesh`, `sodConfig`,
  `sodInitialDistribution`, `relativeMassChange`, `relativeMomentumChange`, `relativeEnergyChange`.

## Source notes

See `Papers/arxiv_2511_20664/Errata.lean` and `Papers/arxiv_2511_20664/README.md`
(`## Formalization Notes`) for the half-step collision weight discrepancy in Algorithm 2
(`sec4_modified.tex`, line 133).
-/

@[expose] public section

namespace Papers.arxiv_2511_20664

open Finset Polynomial Real

/-! ### Continuous Lax–Wendroff Time-to-Space Derivative Conversion -/

section LaxWendroffContinuous

private lemma characteristic_hasDerivAt {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x v t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (x - v * s)) (-v * deriv g (x - v * t)) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ x - v * s) (-v) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + (-v) * s) (-v) t := by
      simpa using (hasDerivAt_id t).const_mul (-v) |>.const_add x
    convert h1 using 1
    funext s
    ring
  have hcomp := (hg (x - v * t)).hasDerivAt.comp t hinner
  convert hcomp using 1
  · rfl
  · ring

/-- **Time-to-space derivative relation for linear advection (`(64)–(69)`)**: for any smooth
profile $g : \mathbb{R} \to \mathbb{R}$, the traveling-wave solution $f(t, x) = g(x - v t)$ of
$\partial_t f + v \partial_x f = 0$ satisfies
$$\frac{\partial^k}{\partial t^k} g(x - v t) = (-v)^k g^{(k)}(x - v t)
  \qquad (k \in \mathbb{N}).$$ -/
theorem characteristic_iteratedDeriv_time {g : ℝ → ℝ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (k : ℕ) (x v t : ℝ) :
    iteratedDeriv k (fun s ↦ g (x - v * s)) t = (-v) ^ k * iteratedDeriv k g (x - v * t) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have hderiv_eq :
        deriv (fun s ↦ g (x - v * s)) = fun s ↦ -v * deriv g (x - v * s) := by
      ext s
      exact (characteristic_hasDerivAt (hg.differentiable (by simp)) x v s).deriv
    have hdg : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv g) := hg.deriv'
    rw [iteratedDeriv_succ', hderiv_eq, iteratedDeriv_const_mul_field, ih hdg,
      ← iteratedDeriv_succ' (f := g) (n := k)]
    ring

/-- **Exact advection of cubic traveling waves**: if $P \in \mathbb{R}[X]$ has degree at most $3$,
$\Delta x \ne 0$, and $f^n_i = P(x_i - v \Delta t_{\mathrm{elapsed}})$, then both
`transportNegStencil` and `transportPosStencil` with Courant number $\nu = v \Delta t / \Delta x$
advance $f^n_i$ to the exact analytical value $P(x_i - v (\Delta t_{\mathrm{elapsed}} +
\Delta t))$. -/
theorem transportStep_exact_cubic_characteristic (P : ℝ[X]) (hdeg : P.natDegree ≤ 3)
    (x₀ : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (v t₀ dt : ℝ) :
    let ν := v * dt / dx
    let f₀ : ℝ → ℝ := fun x ↦ P.eval (x - v * t₀)
    transportNegStencil ν (f₀ (x₀ - dx)) (f₀ x₀) (f₀ (x₀ + dx)) (f₀ (x₀ + 2 * dx)) =
        P.eval (x₀ - v * (t₀ + dt)) ∧
      transportPosStencil ν (f₀ (x₀ - 2 * dx)) (f₀ (x₀ - dx)) (f₀ x₀) (f₀ (x₀ + dx)) =
        P.eval (x₀ - v * (t₀ + dt)) := by
  dsimp only
  set Q : ℝ[X] := P.comp (X - C (v * t₀))
  have hQdeg : Q.natDegree ≤ 3 := by
    calc
      Q.natDegree ≤ P.natDegree * (X - C (v * t₀)).natDegree := natDegree_comp_le
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ (natDegree_X_sub_C_le _)
      _ = P.natDegree := mul_one _
      _ ≤ 3 := hdeg
  have hQeval : ∀ x : ℝ, P.eval (x - v * t₀) = Q.eval x := fun x ↦ by
    simp [Q]
  simp_rw [hQeval]
  have hneg := transportNegStencil_exact_poly Q hQdeg x₀ dx (v * dt / dx)
  have hpos := transportPosStencil_exact_poly Q hQdeg x₀ dx (v * dt / dx)
  have hshift : Q.eval (x₀ - (v * dt / dx) * dx) = P.eval (x₀ - v * (t₀ + dt)) := by
    rw [div_mul_cancel₀ _ hdx, ← hQeval]
    ring_nf
  exact ⟨hneg.trans hshift, hpos.trans hshift⟩

end LaxWendroffContinuous

/-! ### Algorithm 1: Mesh and Initial Distribution Construction -/

section AlgorithmOne

/-- Algorithm 1 initial discrete distribution
$f^0_{ij} = f_0(x_i, v_j)$ evaluated at cell centers $(x_i, v_j)$. -/
noncomputable def initDistribution (mesh : PhaseSpaceMesh) (f₀ : ℝ → ℝ → ℝ) :
    Fin mesh.nx → Fin mesh.nv → ℝ :=
  fun i j ↦ f₀ (mesh.xCenter i) (mesh.vCenter j)

/-- Definitional unfolding of `initDistribution`. -/
lemma initDistribution_def (mesh : PhaseSpaceMesh) (f₀ : ℝ → ℝ → ℝ) :
    initDistribution mesh f₀ = fun i j ↦ f₀ (mesh.xCenter i) (mesh.vCenter j) := rfl

/-- Pointwise evaluation of `initDistribution`. -/
@[simp, grind =]
lemma initDistribution_apply (mesh : PhaseSpaceMesh) (f₀ : ℝ → ℝ → ℝ)
    (i : Fin mesh.nx) (j : Fin mesh.nv) :
    initDistribution mesh f₀ i j = f₀ (mesh.xCenter i) (mesh.vCenter j) := rfl

/-- If $f_0(x, v) > 0$ on $(x_{\mathrm{low}}, x_{\mathrm{high}}) \times
(v_{\mathrm{low}}, v_{\mathrm{high}})$, then every discrete initial value $f^0_{ij} > 0$. -/
theorem initDistribution_pos {mesh : PhaseSpaceMesh} {f₀ : ℝ → ℝ → ℝ}
    (hx : mesh.xLow < mesh.xHigh) (hv : mesh.vLow < mesh.vHigh)
    (hf₀ : ∀ x ∈ Set.Ioo mesh.xLow mesh.xHigh, ∀ v ∈ Set.Ioo mesh.vLow mesh.vHigh, 0 < f₀ x v)
    (i : Fin mesh.nx) (j : Fin mesh.nv) :
    0 < initDistribution mesh f₀ i j := by
  rw [initDistribution_apply]
  exact hf₀ _ (PhaseSpaceMesh.xCenter_mem_Ioo hx i) _ (PhaseSpaceMesh.vCenter_mem_Ioo hv j)

/-- If $N_v \ge 1$, $x_{\mathrm{low}} < x_{\mathrm{high}}$, $v_{\mathrm{low}} < v_{\mathrm{high}}$,
and $f_0 > 0$ on the interior phase-space rectangle, then every initial cellwise mass density
$\rho^0_i > 0$. -/
theorem discreteMass_initDistribution_pos {mesh : PhaseSpaceMesh} {f₀ : ℝ → ℝ → ℝ}
    (hnv : 0 < mesh.nv) (hx : mesh.xLow < mesh.xHigh) (hv : mesh.vLow < mesh.vHigh)
    (hf₀ : ∀ x ∈ Set.Ioo mesh.xLow mesh.xHigh, ∀ v ∈ Set.Ioo mesh.vLow mesh.vHigh, 0 < f₀ x v)
    (i : Fin mesh.nx) :
    0 < discreteMass mesh (initDistribution mesh f₀) i := by
  rw [discreteMass_def]
  have hdv : 0 < mesh.dv := PhaseSpaceMesh.dv_pos hnv hv
  have hsum : 0 < ∑ j : Fin mesh.nv, initDistribution mesh f₀ i j := by
    let j₀ : Fin mesh.nv := ⟨0, hnv⟩
    have hj0 : 0 < initDistribution mesh f₀ i j₀ := initDistribution_pos hx hv hf₀ i j₀
    have hle : initDistribution mesh f₀ i j₀ ≤
        ∑ j : Fin mesh.nv, initDistribution mesh f₀ i j :=
      single_le_sum (fun j _ ↦ (initDistribution_pos hx hv hf₀ i j).le) (mem_univ j₀)
    linarith
  exact mul_pos hdv hsum

/-- If $N_v \ge 2$, $x_{\mathrm{low}} < x_{\mathrm{high}}$, $v_{\mathrm{low}} < v_{\mathrm{high}}$,
and $f_0 > 0$ on the interior phase-space rectangle, then every initial cellwise temperature
$T^0_i > 0$. -/
theorem discreteTemperature_initDistribution_pos {mesh : PhaseSpaceMesh} {f₀ : ℝ → ℝ → ℝ}
    (hnv : 2 ≤ mesh.nv) (hx : mesh.xLow < mesh.xHigh) (hv : mesh.vLow < mesh.vHigh)
    (hf₀ : ∀ x ∈ Set.Ioo mesh.xLow mesh.xHigh, ∀ v ∈ Set.Ioo mesh.vLow mesh.vHigh, 0 < f₀ x v)
    (i : Fin mesh.nx) :
    0 < discreteTemperature mesh (initDistribution mesh f₀) i := by
  have hdv : 0 < mesh.dv := PhaseSpaceMesh.dv_pos (by omega) hv
  have hρ : 0 < discreteMass mesh (initDistribution mesh f₀) i :=
    discreteMass_initDistribution_pos (by omega) hx hv hf₀ i
  have hf_nonneg : ∀ j, 0 ≤ initDistribution mesh f₀ i j :=
    fun j ↦ (initDistribution_pos hx hv hf₀ i j).le
  let j₀ : Fin mesh.nv := ⟨0, by omega⟩
  let j₁ : Fin mesh.nv := ⟨1, by omega⟩
  exact discreteTemperature_pos hdv hv hf_nonneg hρ
    (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1))
    (initDistribution_pos hx hv hf₀ i j₀) (initDistribution_pos hx hv hf₀ i j₁)

end AlgorithmOne

/-! ### Algorithm 2: Strang Operator Splitting, Multi-Step Evolution, and Conservation -/

section AlgorithmTwo

/-- Configuration parameters for Algorithm 2: phase-space mesh,
target CFL number, Knudsen number $\varepsilon$, and final simulation time $T_{\mathrm{final}}$. -/
@[ext]
structure TimeStepConfig where
  /-- Uniform phase-space mesh. -/
  mesh : PhaseSpaceMesh
  /-- Target Courant–Friedrichs–Lewy number $\mathrm{CFL}$. -/
  cfl : ℝ
  /-- Knudsen number $\varepsilon > 0$. -/
  eps : ℝ
  /-- Final simulation time $T_{\mathrm{final}}$. -/
  finalTime : ℝ

namespace TimeStepConfig

/-- Initial unadjusted time step $\Delta t_0 = \Delta x \cdot \mathrm{CFL} / v_{\max}$
(`sec4_modified.tex`, line 129). -/
noncomputable def rawDt (cfg : TimeStepConfig) : ℝ :=
  cfg.mesh.dx * cfg.cfl / cfg.mesh.vMax

/-- Definitional unfolding of `TimeStepConfig.rawDt`. -/
lemma rawDt_def (cfg : TimeStepConfig) :
    cfg.rawDt = cfg.mesh.dx * cfg.cfl / cfg.mesh.vMax := rfl

/-- Integer number of time steps $\mathrm{nSteps} = \lceil T_{\mathrm{final}} / \Delta t_0 \rceil$
(`sec4_modified.tex`, line 130). -/
noncomputable def numSteps (cfg : TimeStepConfig) : ℕ :=
  Nat.ceil (cfg.finalTime / cfg.rawDt)

/-- Definitional unfolding of `TimeStepConfig.numSteps`. -/
lemma numSteps_def (cfg : TimeStepConfig) :
    cfg.numSteps = Nat.ceil (cfg.finalTime / cfg.rawDt) := rfl

/-- Adjusted uniform time step $\Delta t = T_{\mathrm{final}} / \mathrm{nSteps}$
(`sec4_modified.tex`, line 131). -/
noncomputable def stepDt (cfg : TimeStepConfig) : ℝ :=
  cfg.finalTime / (cfg.numSteps : ℝ)

/-- Definitional unfolding of `TimeStepConfig.stepDt`. -/
lemma stepDt_def (cfg : TimeStepConfig) :
    cfg.stepDt = cfg.finalTime / (cfg.numSteps : ℝ) := rfl

/-- Effective Courant–Friedrichs–Lewy number $\mathrm{CFL}_{\mathrm{eff}} =
v_{\max} \Delta t / \Delta x$ (`sec4_modified.tex`, line 132). -/
noncomputable def effectiveCFL (cfg : TimeStepConfig) : ℝ :=
  cfg.mesh.vMax * cfg.stepDt / cfg.mesh.dx

/-- Definitional unfolding of `TimeStepConfig.effectiveCFL`. -/
lemma effectiveCFL_def (cfg : TimeStepConfig) :
    cfg.effectiveCFL = cfg.mesh.vMax * cfg.stepDt / cfg.mesh.dx := rfl

/-- Half-step TR-BDF2 collision weight $\theta(\Delta t / 2, \varepsilon)$ derived in
`sec3_numerical.tex` line 142 (`\eqref{eqn:collision-update}` at $\Delta t / 2$). -/
noncomputable def halfStepTheta (cfg : TimeStepConfig) : ℝ :=
  collisionTheta (cfg.stepDt / 2) cfg.eps

/-- Definitional unfolding of `TimeStepConfig.halfStepTheta`. -/
lemma halfStepTheta_def (cfg : TimeStepConfig) :
    cfg.halfStepTheta = collisionTheta (cfg.stepDt / 2) cfg.eps := rfl

/-- For positive mesh spacings, $\mathrm{CFL} > 0$, $v_{\max} > 0$, and
$T_{\mathrm{final}} > 0$, we have $\mathrm{nSteps} \ge 1$, $\Delta t > 0$, and
$\mathrm{CFL}_{\mathrm{eff}} \le \mathrm{CFL}$. -/
theorem stepDt_pos_and_effectiveCFL_le {cfg : TimeStepConfig}
    (hnx : 0 < cfg.mesh.nx) (hx : cfg.mesh.xLow < cfg.mesh.xHigh)
    (hvMax : 0 < cfg.mesh.vMax) (hcfl : 0 < cfg.cfl) (hT : 0 < cfg.finalTime) :
    0 < cfg.numSteps ∧ 0 < cfg.stepDt ∧ cfg.effectiveCFL ≤ cfg.cfl := by
  have hdx : 0 < cfg.mesh.dx := PhaseSpaceMesh.dx_pos hnx hx
  have hraw : 0 < cfg.rawDt := div_pos (mul_pos hdx hcfl) hvMax
  have hdiv_pos : 0 < cfg.finalTime / cfg.rawDt := div_pos hT hraw
  have hn : 0 < cfg.numSteps := Nat.ceil_pos.mpr hdiv_pos
  have hn_pos : (0 : ℝ) < (cfg.numSteps : ℝ) := Nat.cast_pos.mpr hn
  have hdt : 0 < cfg.stepDt := div_pos hT hn_pos
  have hle_ceil : cfg.finalTime / cfg.rawDt ≤ (cfg.numSteps : ℝ) := Nat.le_ceil _
  have hdt_le : cfg.stepDt ≤ cfg.rawDt := by
    rw [stepDt_def, div_le_iff₀ hn_pos]
    rw [div_le_iff₀ hraw] at hle_ceil
    linarith
  have hcfl_le : cfg.effectiveCFL ≤ cfg.cfl := by
    rw [effectiveCFL_def]
    calc
      cfg.mesh.vMax * cfg.stepDt / cfg.mesh.dx
          ≤ cfg.mesh.vMax * cfg.rawDt / cfg.mesh.dx := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_le hvMax.le) hdx.le
      _ = cfg.cfl := by
        rw [rawDt_def]
        have hdx_ne : cfg.mesh.dx ≠ 0 := hdx.ne'
        have hvMax_ne : cfg.mesh.vMax ≠ 0 := hvMax.ne'
        field_simp
  exact ⟨hn, hdt, hcfl_le⟩

end TimeStepConfig

/-- Single Strang-split time step (`\eqref{eqn:splitting}`, Steps 1–6 of Algorithm 2):
1. Half-step modified BGK collision with weight $\theta$;
2. Full-step periodic third-order Lax–Wendroff transport over $\Delta t$;
3. Half-step modified BGK collision with weight $\theta$. -/
noncomputable def strangTimeStep (mesh : PhaseSpaceMesh) (θ dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) : Fin mesh.nx → Fin mesh.nv → ℝ :=
  modifiedCollisionStep mesh θ (transportStep mesh dt (modifiedCollisionStep mesh θ f))

/-- Definitional unfolding of `strangTimeStep`. -/
lemma strangTimeStep_def (mesh : PhaseSpaceMesh) (θ dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    strangTimeStep mesh θ dt f =
      modifiedCollisionStep mesh θ (transportStep mesh dt (modifiedCollisionStep mesh θ f)) := rfl

/-- Multi-step simulation evolution over $n$ Strang time steps:
$f^n = \Phi_{\theta, \Delta t}^n(f^0)$. -/
noncomputable def runSimulation (mesh : PhaseSpaceMesh) (θ dt : ℝ) (n : ℕ)
    (f₀ : Fin mesh.nx → Fin mesh.nv → ℝ) : Fin mesh.nx → Fin mesh.nv → ℝ :=
  (strangTimeStep mesh θ dt)^[n] f₀

/-- Definitional unfolding of `runSimulation`. -/
lemma runSimulation_def (mesh : PhaseSpaceMesh) (θ dt : ℝ) (n : ℕ)
    (f₀ : Fin mesh.nx → Fin mesh.nv → ℝ) :
    runSimulation mesh θ dt n f₀ = (strangTimeStep mesh θ dt)^[n] f₀ := rfl

@[simp, grind =]
lemma runSimulation_zero (mesh : PhaseSpaceMesh) (θ dt : ℝ)
    (f₀ : Fin mesh.nx → Fin mesh.nv → ℝ) :
    runSimulation mesh θ dt 0 f₀ = f₀ := rfl

@[simp, grind =]
lemma runSimulation_succ (mesh : PhaseSpaceMesh) (θ dt : ℝ) (n : ℕ)
    (f₀ : Fin mesh.nx → Fin mesh.nv → ℝ) :
    runSimulation mesh θ dt (n + 1) f₀ =
      strangTimeStep mesh θ dt (runSimulation mesh θ dt n f₀) :=
  Function.iterate_succ_apply' (strangTimeStep mesh θ dt) n f₀

/-- **Single-step exact total mass conservation** for the Strang-split modified BGK scheme:
whenever $N_v \ge 3$, $v_{\mathrm{low}} < v_{\mathrm{high}}$, and both collision sub-steps have
nonzero cellwise mass and positive cellwise temperature, `strangTimeStep` conserves total discrete
mass identically for any $\theta, \Delta t \in \mathbb{R}$. -/
theorem strangTimeStep_conserves_totalMass {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ1 : ∀ i, discreteMass mesh f i ≠ 0)
    (hT1 : ∀ i, 0 < discreteTemperature mesh f i)
    (hρ2 : ∀ i, discreteMass mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f)) i ≠ 0)
    (hT2 : ∀ i,
      0 < discreteTemperature mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f)) i) :
    totalMass mesh (strangTimeStep mesh θ dt f) = totalMass mesh f := by
  rw [strangTimeStep_def,
    modifiedCollisionStep_totalMass hnv hv θ _ hρ2 hT2,
    transportStep_conserves_totalMass,
    modifiedCollisionStep_totalMass hnv hv θ f hρ1 hT1]

/-- **Single-step exact total momentum conservation** for the Strang-split modified BGK scheme. -/
theorem strangTimeStep_conserves_totalMomentum {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ1 : ∀ i, discreteMass mesh f i ≠ 0)
    (hT1 : ∀ i, 0 < discreteTemperature mesh f i)
    (hρ2 : ∀ i, discreteMass mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f)) i ≠ 0)
    (hT2 : ∀ i,
      0 < discreteTemperature mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f)) i) :
    totalMomentum mesh (strangTimeStep mesh θ dt f) = totalMomentum mesh f := by
  rw [strangTimeStep_def,
    modifiedCollisionStep_totalMomentum hnv hv θ _ hρ2 hT2,
    transportStep_conserves_totalMomentum,
    modifiedCollisionStep_totalMomentum hnv hv θ f hρ1 hT1]

/-- **Single-step exact total kinetic energy conservation** for the Strang-split modified BGK
scheme. -/
theorem strangTimeStep_conserves_totalEnergy {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ1 : ∀ i, discreteMass mesh f i ≠ 0)
    (hT1 : ∀ i, 0 < discreteTemperature mesh f i)
    (hρ2 : ∀ i, discreteMass mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f)) i ≠ 0)
    (hT2 : ∀ i,
      0 < discreteTemperature mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f)) i) :
    totalEnergy mesh (strangTimeStep mesh θ dt f) = totalEnergy mesh f := by
  rw [strangTimeStep_def,
    modifiedCollisionStep_totalEnergy hnv hv θ _ hρ2 hT2,
    transportStep_conserves_totalEnergy,
    modifiedCollisionStep_totalEnergy hnv hv θ f hρ1 hT1]

private lemma runSimulation_conserves_functional {mesh : PhaseSpaceMesh} (θ dt : ℝ) (n : ℕ)
    (f₀ : Fin mesh.nx → Fin mesh.nv → ℝ)
    (Φ : (Fin mesh.nx → Fin mesh.nv → ℝ) → ℝ)
    (hstep : ∀ k < n, Φ (strangTimeStep mesh θ dt (runSimulation mesh θ dt k f₀)) =
      Φ (runSimulation mesh θ dt k f₀)) :
    Φ (runSimulation mesh θ dt n f₀) = Φ f₀ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [runSimulation_succ, hstep k (Nat.lt_succ_self k)]
    exact ih fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm)

/-- **Multi-step exact total mass conservation** across $n \in \mathbb{N}$ Strang time steps. -/
theorem runSimulation_conserves_totalMass {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ dt : ℝ) (n : ℕ)
    (f₀ : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ1 : ∀ k < n, ∀ i, discreteMass mesh (runSimulation mesh θ dt k f₀) i ≠ 0)
    (hT1 : ∀ k < n, ∀ i, 0 < discreteTemperature mesh (runSimulation mesh θ dt k f₀) i)
    (hρ2 : ∀ k < n, ∀ i,
      discreteMass mesh
        (transportStep mesh dt (modifiedCollisionStep mesh θ (runSimulation mesh θ dt k f₀))) i ≠
        0)
    (hT2 : ∀ k < n, ∀ i,
      0 < discreteTemperature mesh
        (transportStep mesh dt (modifiedCollisionStep mesh θ (runSimulation mesh θ dt k f₀))) i) :
    totalMass mesh (runSimulation mesh θ dt n f₀) = totalMass mesh f₀ :=
  runSimulation_conserves_functional θ dt n f₀ (totalMass mesh) fun k hk ↦
    strangTimeStep_conserves_totalMass hnv hv θ dt _ (hρ1 k hk) (hT1 k hk) (hρ2 k hk) (hT2 k hk)

/-- **Multi-step exact total momentum conservation** across $n \in \mathbb{N}$ Strang time
steps. -/
theorem runSimulation_conserves_totalMomentum {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ dt : ℝ) (n : ℕ)
    (f₀ : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ1 : ∀ k < n, ∀ i, discreteMass mesh (runSimulation mesh θ dt k f₀) i ≠ 0)
    (hT1 : ∀ k < n, ∀ i, 0 < discreteTemperature mesh (runSimulation mesh θ dt k f₀) i)
    (hρ2 : ∀ k < n, ∀ i,
      discreteMass mesh
        (transportStep mesh dt (modifiedCollisionStep mesh θ (runSimulation mesh θ dt k f₀))) i ≠
        0)
    (hT2 : ∀ k < n, ∀ i,
      0 < discreteTemperature mesh
        (transportStep mesh dt (modifiedCollisionStep mesh θ (runSimulation mesh θ dt k f₀))) i) :
    totalMomentum mesh (runSimulation mesh θ dt n f₀) = totalMomentum mesh f₀ :=
  runSimulation_conserves_functional θ dt n f₀ (totalMomentum mesh) fun k hk ↦
    strangTimeStep_conserves_totalMomentum hnv hv θ dt _
      (hρ1 k hk) (hT1 k hk) (hρ2 k hk) (hT2 k hk)

/-- **Multi-step exact total kinetic energy conservation** across $n \in \mathbb{N}$ Strang time
steps. -/
theorem runSimulation_conserves_totalEnergy {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ dt : ℝ) (n : ℕ)
    (f₀ : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ1 : ∀ k < n, ∀ i, discreteMass mesh (runSimulation mesh θ dt k f₀) i ≠ 0)
    (hT1 : ∀ k < n, ∀ i, 0 < discreteTemperature mesh (runSimulation mesh θ dt k f₀) i)
    (hρ2 : ∀ k < n, ∀ i,
      discreteMass mesh
        (transportStep mesh dt (modifiedCollisionStep mesh θ (runSimulation mesh θ dt k f₀))) i ≠
        0)
    (hT2 : ∀ k < n, ∀ i,
      0 < discreteTemperature mesh
        (transportStep mesh dt (modifiedCollisionStep mesh θ (runSimulation mesh θ dt k f₀))) i) :
    totalEnergy mesh (runSimulation mesh θ dt n f₀) = totalEnergy mesh f₀ :=
  runSimulation_conserves_functional θ dt n f₀ (totalEnergy mesh) fun k hk ↦
    strangTimeStep_conserves_totalEnergy hnv hv θ dt _ (hρ1 k hk) (hT1 k hk) (hρ2 k hk) (hT2 k hk)

/-- Full Algorithm 2 simulation map: evolves initial discrete
distribution $f^0$ for $\mathrm{nSteps}$ Strang-split steps with step size $\Delta t$ and
half-step collision weight $\theta(\Delta t / 2, \varepsilon)$. -/
noncomputable def TimeStepConfig.runAlgorithm2 (cfg : TimeStepConfig)
    (f₀ : Fin cfg.mesh.nx → Fin cfg.mesh.nv → ℝ) : Fin cfg.mesh.nx → Fin cfg.mesh.nv → ℝ :=
  runSimulation cfg.mesh cfg.halfStepTheta cfg.stepDt cfg.numSteps f₀

/-- Definitional unfolding of `TimeStepConfig.runAlgorithm2`. -/
lemma TimeStepConfig.runAlgorithm2_def (cfg : TimeStepConfig)
    (f₀ : Fin cfg.mesh.nx → Fin cfg.mesh.nv → ℝ) :
    cfg.runAlgorithm2 f₀ =
      runSimulation cfg.mesh cfg.halfStepTheta cfg.stepDt cfg.numSteps f₀ := rfl

/-- **Exact global conservation of mass, momentum, and kinetic energy across Algorithm 2**:
whenever $N_v \ge 3$, $v_{\mathrm{low}} < v_{\mathrm{high}}$, and
every intermediate collision sub-step $k < \mathrm{nSteps}$ has nonzero cellwise mass and
positive cellwise temperature, `cfg.runAlgorithm2 f₀` preserves total mass, total momentum, and
total kinetic energy identically. -/
theorem TimeStepConfig.runAlgorithm2_conserves (cfg : TimeStepConfig)
    (hnv : 3 ≤ cfg.mesh.nv) (hv : cfg.mesh.vLow < cfg.mesh.vHigh)
    (f₀ : Fin cfg.mesh.nx → Fin cfg.mesh.nv → ℝ)
    (hρ1 : ∀ k < cfg.numSteps, ∀ i,
      discreteMass cfg.mesh (runSimulation cfg.mesh cfg.halfStepTheta cfg.stepDt k f₀) i ≠ 0)
    (hT1 : ∀ k < cfg.numSteps, ∀ i,
      0 < discreteTemperature cfg.mesh
        (runSimulation cfg.mesh cfg.halfStepTheta cfg.stepDt k f₀) i)
    (hρ2 : ∀ k < cfg.numSteps, ∀ i,
      discreteMass cfg.mesh
        (transportStep cfg.mesh cfg.stepDt
          (modifiedCollisionStep cfg.mesh cfg.halfStepTheta
            (runSimulation cfg.mesh cfg.halfStepTheta cfg.stepDt k f₀))) i ≠ 0)
    (hT2 : ∀ k < cfg.numSteps, ∀ i,
      0 < discreteTemperature cfg.mesh
        (transportStep cfg.mesh cfg.stepDt
          (modifiedCollisionStep cfg.mesh cfg.halfStepTheta
            (runSimulation cfg.mesh cfg.halfStepTheta cfg.stepDt k f₀))) i) :
    totalMass cfg.mesh (cfg.runAlgorithm2 f₀) = totalMass cfg.mesh f₀ ∧
      totalMomentum cfg.mesh (cfg.runAlgorithm2 f₀) = totalMomentum cfg.mesh f₀ ∧
      totalEnergy cfg.mesh (cfg.runAlgorithm2 f₀) = totalEnergy cfg.mesh f₀ := by
  rw [TimeStepConfig.runAlgorithm2_def]
  exact ⟨runSimulation_conserves_totalMass hnv hv _ _ _ f₀ hρ1 hT1 hρ2 hT2,
    runSimulation_conserves_totalMomentum hnv hv _ _ _ f₀ hρ1 hT1 hρ2 hT2,
    runSimulation_conserves_totalEnergy hnv hv _ _ _ f₀ hρ1 hT1 hρ2 hT2⟩

/-- Non-vacuity witness for `strangTimeStep_conserves_totalMass`,
`strangTimeStep_conserves_totalMomentum`, and `strangTimeStep_conserves_totalEnergy`: on a concrete
$4 \times 4$ phase-space mesh with spatially varying, non-equilibrium positive initial data, all
hypotheses of `strangTimeStep_conserves_totalMass` hold simultaneously and `strangTimeStep`
conserves total mass, total momentum, and total kinetic energy. -/
theorem strangTimeStep_conserves_nonvacuous :
    let mesh : PhaseSpaceMesh := ⟨4, 4, 0, 4, -4, 4⟩
    let f₀ : Fin mesh.nx → Fin mesh.nv → ℝ := fun i j ↦
      if i.1 < 2 then ![1, 4, 1, 2] j else ![2, 1, 4, 1] j
    let θ : ℝ := collisionTheta ((1 / 100 : ℝ) / 2) 1
    let dt : ℝ := 1 / 100
    3 ≤ mesh.nv ∧
      mesh.vLow < mesh.vHigh ∧
      (∀ i, discreteMass mesh f₀ i ≠ 0) ∧
      (∀ i, 0 < discreteTemperature mesh f₀ i) ∧
      (∀ i, discreteMass mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f₀)) i ≠ 0) ∧
      (∀ i, 0 < discreteTemperature mesh
        (transportStep mesh dt (modifiedCollisionStep mesh θ f₀)) i) ∧
      totalMass mesh (strangTimeStep mesh θ dt f₀) = totalMass mesh f₀ ∧
      totalMomentum mesh (strangTimeStep mesh θ dt f₀) = totalMomentum mesh f₀ ∧
      totalEnergy mesh (strangTimeStep mesh θ dt f₀) = totalEnergy mesh f₀ := by
  intro mesh f₀ θ dt
  have hnv : 3 ≤ mesh.nv := by decide
  have hv : mesh.vLow < mesh.vHigh := by norm_num [mesh]
  have hdx1 : mesh.dx = 1 := by rw [PhaseSpaceMesh.dx_def]; norm_num [mesh]
  have hdv2 : mesh.dv = 2 := by rw [PhaseSpaceMesh.dv_def]; norm_num [mesh]
  have hv0 : mesh.vCenter 0 = -3 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
  have hv1 : mesh.vCenter 1 = -1 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
  have hv2 : mesh.vCenter 2 = 1 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
  have hv3 : mesh.vCenter 3 = 3 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
  have hρ₀ : ∀ i, discreteMass mesh f₀ i = 16 := by
    intro i
    rw [discreteMass_def, hdv2, Fin.sum_univ_four]
    fin_cases i <;> norm_num [f₀, Fin.val_mk]
  have hm₀ : ∀ i, discreteMomentum mesh f₀ i = 0 := by
    intro i
    rw [discreteMomentum_def, hdv2, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    fin_cases i <;> norm_num [f₀, Fin.val_mk]
  have hE₀ : ∀ i, discreteEnergy mesh f₀ i = 64 := by
    intro i
    rw [discreteEnergy_def, hdv2, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    fin_cases i <;> norm_num [f₀, Fin.val_mk]
  have hT₀ : ∀ i, discreteTemperature mesh f₀ i = 4 := by
    intro i
    rw [discreteTemperature_def, discreteVelocity_def, hρ₀ i, hm₀ i, hE₀ i]
    norm_num
  have hρ1 : ∀ i, discreteMass mesh f₀ i ≠ 0 := by
    intro i
    rw [hρ₀ i]
    norm_num
  have hT1 : ∀ i, 0 < discreteTemperature mesh f₀ i := by
    intro i
    rw [hT₀ i]
    norm_num
  have htrans_moments : ∀ i : Fin mesh.nx,
      discreteMass mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f₀)) i =
        θ * 16 + (1 - θ) * discreteMass mesh (transportStep mesh dt f₀) i ∧
      discreteMomentum mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f₀)) i =
        (1 - θ) * discreteMomentum mesh (transportStep mesh dt f₀) i ∧
      discreteEnergy mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f₀)) i =
        θ * 64 + (1 - θ) * discreteEnergy mesh (transportStep mesh dt f₀) i := by
    intro i
    let M₂ : Fin mesh.nx → Fin mesh.nv → ℝ := fun _ j ↦ modifiedMaxwellian mesh f₀ 0 j
    let f₁ : Fin mesh.nx → Fin mesh.nv → ℝ := transportStep mesh dt f₀
    have hM_const : ∀ i' j', modifiedMaxwellian mesh f₀ i' j' = M₂ i' j' := fun i' j' ↦ by
      dsimp only [M₂]
      rw [modifiedMaxwellian_def, modifiedMaxwellian_def, discreteMaxwellian_def,
        discreteMaxwellian_def, discreteVelocity_def, discreteVelocity_def,
        hρ₀ i', hρ₀ 0, hm₀ i', hm₀ 0, hT₀ i', hT₀ 0]
    have hcol_eq : modifiedCollisionStep mesh θ f₀ =
        fun i' j' ↦ θ * M₂ i' j' + (1 - θ) * f₀ i' j' := by
      ext i' j'
      rw [modifiedCollisionStep_def]
      dsimp only
      rw [hM_const i' j']
    have htrans_lin : ∀ (a b : ℝ) (g₁ g₂ : Fin mesh.nx → Fin mesh.nv → ℝ) i' j',
        transportStep mesh dt (fun x y ↦ a * g₁ x y + b * g₂ x y) i' j' =
          a * transportStep mesh dt g₁ i' j' + b * transportStep mesh dt g₂ i' j' := by
      intro a b g₁ g₂ i' j'
      rw [transportStep_def, transportStep_def, transportStep_def]
      dsimp only
      split_ifs <;> simp only [transportNegStencil_def, transportPosStencil_def] <;> ring
    have htrans_M : ∀ i' j', transportStep mesh dt M₂ i' j' = M₂ i' j' := by
      intro i' j'
      rw [transportStep_def]
      dsimp only
      split_ifs <;> simp only [transportNegStencil_def, transportPosStencil_def, M₂] <;> ring
    have hstep_eq :
        transportStep mesh dt (modifiedCollisionStep mesh θ f₀) =
          fun i' j' ↦ θ * M₂ i' j' + (1 - θ) * f₁ i' j' := by
      ext i' j'
      rw [hcol_eq, htrans_lin, htrans_M]
    have hM_mass : discreteMass mesh M₂ i = 16 := by
      change discreteMass mesh (modifiedMaxwellian mesh f₀) 0 = 16
      rw [modifiedMaxwellian_discreteMass hnv hv f₀ (hρ1 0) (hT1 0), hρ₀ 0]
    have hM_mom : discreteMomentum mesh M₂ i = 0 := by
      change discreteMomentum mesh (modifiedMaxwellian mesh f₀) 0 = 0
      rw [modifiedMaxwellian_discreteMomentum hnv hv f₀ (hρ1 0) (hT1 0), hm₀ 0]
    have hM_eng : discreteEnergy mesh M₂ i = 64 := by
      change discreteEnergy mesh (modifiedMaxwellian mesh f₀) 0 = 64
      rw [modifiedMaxwellian_discreteEnergy hnv hv f₀ (hρ1 0) (hT1 0), hE₀ 0]
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep_eq, discreteMass_def]
      simp_rw [sum_add_distrib, ← mul_sum]
      rw [show mesh.dv * (θ * ∑ j : Fin mesh.nv, M₂ i j +
          (1 - θ) * ∑ j : Fin mesh.nv, f₁ i j) =
        θ * discreteMass mesh M₂ i + (1 - θ) * discreteMass mesh f₁ i by
          rw [discreteMass_def, discreteMass_def]; ring]
      rw [hM_mass]
    · rw [hstep_eq, discreteMomentum_def]
      have hpt : ∀ j : Fin mesh.nv,
          mesh.vCenter j * (θ * M₂ i j + (1 - θ) * f₁ i j) =
            θ * (mesh.vCenter j * M₂ i j) + (1 - θ) * (mesh.vCenter j * f₁ i j) := by
        intro j; ring
      simp_rw [hpt, sum_add_distrib, ← mul_sum]
      rw [show mesh.dv * (θ * ∑ j : Fin mesh.nv, mesh.vCenter j * M₂ i j +
          (1 - θ) * ∑ j : Fin mesh.nv, mesh.vCenter j * f₁ i j) =
        θ * discreteMomentum mesh M₂ i + (1 - θ) * discreteMomentum mesh f₁ i by
          rw [discreteMomentum_def, discreteMomentum_def]; ring]
      rw [hM_mom, mul_zero, zero_add]
    · rw [hstep_eq, discreteEnergy_def]
      have hpt : ∀ j : Fin mesh.nv,
          mesh.vCenter j ^ 2 * (θ * M₂ i j + (1 - θ) * f₁ i j) =
            θ * (mesh.vCenter j ^ 2 * M₂ i j) + (1 - θ) * (mesh.vCenter j ^ 2 * f₁ i j) := by
        intro j; ring
      simp_rw [hpt, sum_add_distrib, ← mul_sum]
      rw [show mesh.dv * (θ * ∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * M₂ i j +
          (1 - θ) * ∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * f₁ i j) =
        θ * discreteEnergy mesh M₂ i + (1 - θ) * discreteEnergy mesh f₁ i by
          rw [discreteEnergy_def, discreteEnergy_def]; ring]
      rw [hM_eng]
  have hc0 : mesh.courant dt 0 = -3 / 100 := by
    rw [PhaseSpaceMesh.courant_def, hv0, hdx1]; norm_num [dt]
  have hc1 : mesh.courant dt 1 = -1 / 100 := by
    rw [PhaseSpaceMesh.courant_def, hv1, hdx1]; norm_num [dt]
  have hc2 : mesh.courant dt 2 = 1 / 100 := by
    rw [PhaseSpaceMesh.courant_def, hv2, hdx1]; norm_num [dt]
  have hc3 : mesh.courant dt 3 = 3 / 100 := by
    rw [PhaseSpaceMesh.courant_def, hv3, hdx1]; norm_num [dt]
  have hshift : ∀ (i : Fin mesh.nx) (s : ℤ),
      (periodicShift i s : ℕ) = Int.natMod ((i : ℤ) + s) 4 := fun i s ↦ by
    rw [periodicShift_def]
    rfl
  have hf₁_mass : ∀ i, 15 ≤ discreteMass mesh (transportStep mesh dt f₀) i := by
    intro i
    rw [discreteMass_def, hdv2, Fin.sum_univ_four]
    simp only [transportStep_def, hc0, hc1, hc2, hc3,
      transportNegStencil_def, transportPosStencil_def]
    fin_cases i <;>
      · simp only [f₀, hshift, Int.natMod]
        norm_num [Fin.val_mk]
  have hf₁_mom : ∀ i,
      -1 ≤ discreteMomentum mesh (transportStep mesh dt f₀) i ∧
        discreteMomentum mesh (transportStep mesh dt f₀) i ≤ 1 := by
    intro i
    rw [discreteMomentum_def, hdv2, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    simp only [transportStep_def, hc0, hc1, hc2, hc3,
      transportNegStencil_def, transportPosStencil_def]
    fin_cases i <;>
      · simp only [f₀, hshift, Int.natMod]
        norm_num [Fin.val_mk]
  have hf₁_eng : ∀ i, 62 ≤ discreteEnergy mesh (transportStep mesh dt f₀) i := by
    intro i
    rw [discreteEnergy_def, hdv2, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    simp only [transportStep_def, hc0, hc1, hc2, hc3,
      transportNegStencil_def, transportPosStencil_def]
    fin_cases i <;>
      · simp only [f₀, hshift, Int.natMod]
        norm_num [Fin.val_mk]
  have hθ_bounds : 0 ≤ θ ∧ θ ≤ 1 / 100 := by
    dsimp only [θ]
    rw [collisionTheta_half_dt]
    norm_num
  have hρ2 : ∀ i,
      discreteMass mesh (transportStep mesh dt (modifiedCollisionStep mesh θ f₀)) i ≠ 0 := by
    intro i
    rw [(htrans_moments i).1]
    have h1 := hθ_bounds.1
    have h2 := hθ_bounds.2
    have h3 := hf₁_mass i
    nlinarith only [h1, h2, h3]
  have hT2 : ∀ i,
      0 < discreteTemperature mesh
        (transportStep mesh dt (modifiedCollisionStep mesh θ f₀)) i := by
    intro i
    set g := transportStep mesh dt (modifiedCollisionStep mesh θ f₀)
    have h1 := hθ_bounds.1
    have h2 := hθ_bounds.2
    have h3 := hf₁_mass i
    have h4 := (hf₁_mom i).1
    have h5 := (hf₁_mom i).2
    have h6 := hf₁_eng i
    have hρg : 15 ≤ discreteMass mesh g i := by
      rw [(htrans_moments i).1]
      nlinarith only [h1, h2, h3]
    have hmg : -1 ≤ discreteMomentum mesh g i ∧ discreteMomentum mesh g i ≤ 1 := by
      rw [(htrans_moments i).2.1]
      constructor <;> nlinarith only [h1, h2, h4, h5]
    have hEg : 62 ≤ discreteEnergy mesh g i := by
      rw [(htrans_moments i).2.2]
      nlinarith only [h1, h2, h6]
    have hρg_ne : discreteMass mesh g i ≠ 0 := by linarith only [hρg]
    have hnum_pos : 0 < discreteEnergy mesh g i * discreteMass mesh g i -
        discreteMomentum mesh g i ^ 2 := by
      nlinarith only [hρg, hmg.1, hmg.2, hEg]
    have hdiv_eq : discreteEnergy mesh g i / discreteMass mesh g i -
        (discreteMomentum mesh g i / discreteMass mesh g i) ^ 2 =
        (discreteEnergy mesh g i * discreteMass mesh g i - discreteMomentum mesh g i ^ 2) /
          discreteMass mesh g i ^ 2 := by
      field_simp
    rw [discreteTemperature_def, discreteVelocity_def, hdiv_eq]
    exact div_pos hnum_pos (sq_pos_of_ne_zero hρg_ne)
  exact ⟨hnv, hv, hρ1, hT1, hρ2, hT2,
    strangTimeStep_conserves_totalMass hnv hv θ dt f₀ hρ1 hT1 hρ2 hT2,
    strangTimeStep_conserves_totalMomentum hnv hv θ dt f₀ hρ1 hT1 hρ2 hT2,
    strangTimeStep_conserves_totalEnergy hnv hv θ dt f₀ hρ1 hT1 hρ2 hT2⟩

end AlgorithmTwo

/-! ### Section 5 Relative Conservation Metrics and Sod-Type Shock-Tube Benchmark -/

section SectionFiveBenchmark

/-- Relative total mass change at step $n$ (`sec5_results.tex`, line 62):
$$\Delta \rho^n :=
  \frac{\left|\sum_{i=1}^{N_x}\sum_{j=1}^{N_v} (f^n_{ij} - f^0_{ij})\right|}
       {\left|\sum_{i=1}^{N_x}\sum_{j=1}^{N_v} f^0_{ij}\right|}.$$ -/
noncomputable def relativeMassChange (mesh : PhaseSpaceMesh)
    (f f₀ : Fin mesh.nx → Fin mesh.nv → ℝ) : ℝ :=
  |∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv, (f i j - f₀ i j)| / |rawMassSum mesh f₀|

/-- Definitional unfolding of `relativeMassChange`. -/
lemma relativeMassChange_def (mesh : PhaseSpaceMesh)
    (f f₀ : Fin mesh.nx → Fin mesh.nv → ℝ) :
    relativeMassChange mesh f f₀ =
      |∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv, (f i j - f₀ i j)| / |rawMassSum mesh f₀| := rfl

/-- Relative total momentum change at step $n$ (`sec5_results.tex`, line 63):
$$\Delta m^n :=
  \frac{\left|\sum_{i=1}^{N_x}\sum_{j=1}^{N_v} (v_j f^n_{ij} - v_j f^0_{ij})\right|}
       {\left|\sum_{i=1}^{N_x}\sum_{j=1}^{N_v} v_j f^0_{ij}\right|}.$$ -/
noncomputable def relativeMomentumChange (mesh : PhaseSpaceMesh)
    (f f₀ : Fin mesh.nx → Fin mesh.nv → ℝ) : ℝ :=
  |∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv, (mesh.vCenter j * f i j - mesh.vCenter j * f₀ i j)| /
    |rawMomentumSum mesh f₀|

/-- Definitional unfolding of `relativeMomentumChange`. -/
lemma relativeMomentumChange_def (mesh : PhaseSpaceMesh)
    (f f₀ : Fin mesh.nx → Fin mesh.nv → ℝ) :
    relativeMomentumChange mesh f f₀ =
      |∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv,
        (mesh.vCenter j * f i j - mesh.vCenter j * f₀ i j)| /
        |rawMomentumSum mesh f₀| := rfl

/-- Relative total energy change at step $n$ (`sec5_results.tex`, line 64):
$$\Delta \mathcal{E}^n :=
  \frac{\left|\sum_{i=1}^{N_x}\sum_{j=1}^{N_v} (v_j^2 f^n_{ij} - v_j^2 f^0_{ij})\right|}
       {\left|\sum_{i=1}^{N_x}\sum_{j=1}^{N_v} v_j^2 f^0_{ij}\right|}.$$ -/
noncomputable def relativeEnergyChange (mesh : PhaseSpaceMesh)
    (f f₀ : Fin mesh.nx → Fin mesh.nv → ℝ) : ℝ :=
  |∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv,
      (mesh.vCenter j ^ 2 * f i j - mesh.vCenter j ^ 2 * f₀ i j)| /
    |rawEnergySum mesh f₀|

/-- Definitional unfolding of `relativeEnergyChange`. -/
lemma relativeEnergyChange_def (mesh : PhaseSpaceMesh)
    (f f₀ : Fin mesh.nx → Fin mesh.nv → ℝ) :
    relativeEnergyChange mesh f f₀ =
      |∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv,
        (mesh.vCenter j ^ 2 * f i j - mesh.vCenter j ^ 2 * f₀ i j)| /
        |rawEnergySum mesh f₀| := rfl

/-- When $\Delta v \ne 0$, `totalMass mesh f = totalMass mesh f₀` implies
`relativeMassChange mesh f f₀ = 0`. -/
theorem relativeMassChange_eq_zero_of_totalMass_eq {mesh : PhaseSpaceMesh} (hdv : mesh.dv ≠ 0)
    {f f₀ : Fin mesh.nx → Fin mesh.nv → ℝ} (h : totalMass mesh f = totalMass mesh f₀) :
    relativeMassChange mesh f f₀ = 0 := by
  rw [totalMass_eq_dv_mul_rawMassSum, totalMass_eq_dv_mul_rawMassSum] at h
  have hraw : rawMassSum mesh f = rawMassSum mesh f₀ := mul_left_cancel₀ hdv h
  rw [relativeMassChange_def, div_eq_zero_iff, abs_eq_zero]
  left
  simp_rw [sum_sub_distrib]
  change rawMassSum mesh f - rawMassSum mesh f₀ = 0
  linarith

/-- When $\Delta v \ne 0$, `totalMomentum mesh f = totalMomentum mesh f₀` implies
`relativeMomentumChange mesh f f₀ = 0`. -/
theorem relativeMomentumChange_eq_zero_of_totalMomentum_eq {mesh : PhaseSpaceMesh}
    (hdv : mesh.dv ≠ 0) {f f₀ : Fin mesh.nx → Fin mesh.nv → ℝ}
    (h : totalMomentum mesh f = totalMomentum mesh f₀) :
    relativeMomentumChange mesh f f₀ = 0 := by
  rw [totalMomentum_eq_dv_mul_rawMomentumSum, totalMomentum_eq_dv_mul_rawMomentumSum] at h
  have hraw : rawMomentumSum mesh f = rawMomentumSum mesh f₀ := mul_left_cancel₀ hdv h
  rw [relativeMomentumChange_def, div_eq_zero_iff, abs_eq_zero]
  left
  simp_rw [sum_sub_distrib]
  change rawMomentumSum mesh f - rawMomentumSum mesh f₀ = 0
  linarith

/-- When $\Delta v \ne 0$, `totalEnergy mesh f = totalEnergy mesh f₀` implies
`relativeEnergyChange mesh f f₀ = 0`. -/
theorem relativeEnergyChange_eq_zero_of_totalEnergy_eq {mesh : PhaseSpaceMesh}
    (hdv : mesh.dv ≠ 0) {f f₀ : Fin mesh.nx → Fin mesh.nv → ℝ}
    (h : totalEnergy mesh f = totalEnergy mesh f₀) :
    relativeEnergyChange mesh f f₀ = 0 := by
  rw [totalEnergy_eq_dv_mul_rawEnergySum, totalEnergy_eq_dv_mul_rawEnergySum] at h
  have hraw : rawEnergySum mesh f = rawEnergySum mesh f₀ := mul_left_cancel₀ hdv h
  rw [relativeEnergyChange_def, div_eq_zero_iff, abs_eq_zero]
  left
  simp_rw [sum_sub_distrib]
  change rawEnergySum mesh f - rawEnergySum mesh f₀ = 0
  linarith

/-- **Exact vanishing of relative mass, momentum, and energy deviations
($\Delta \rho^n = \Delta m^n = \Delta \mathcal{E}^n = 0$)** for the modified Strang-split
simulation (`sec5_results.tex`, lines 60–65). -/
theorem runSimulation_relativeChanges_eq_zero {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ dt : ℝ) (n : ℕ)
    (f₀ : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ1 : ∀ k < n, ∀ i, discreteMass mesh (runSimulation mesh θ dt k f₀) i ≠ 0)
    (hT1 : ∀ k < n, ∀ i, 0 < discreteTemperature mesh (runSimulation mesh θ dt k f₀) i)
    (hρ2 : ∀ k < n, ∀ i,
      discreteMass mesh
        (transportStep mesh dt (modifiedCollisionStep mesh θ (runSimulation mesh θ dt k f₀))) i ≠
        0)
    (hT2 : ∀ k < n, ∀ i,
      0 < discreteTemperature mesh
        (transportStep mesh dt (modifiedCollisionStep mesh θ (runSimulation mesh θ dt k f₀))) i) :
    relativeMassChange mesh (runSimulation mesh θ dt n f₀) f₀ = 0 ∧
      relativeMomentumChange mesh (runSimulation mesh θ dt n f₀) f₀ = 0 ∧
      relativeEnergyChange mesh (runSimulation mesh θ dt n f₀) f₀ = 0 := by
  have hdv : mesh.dv ≠ 0 := (PhaseSpaceMesh.dv_pos (by omega) hv).ne'
  refine ⟨?_, ?_, ?_⟩
  · exact relativeMassChange_eq_zero_of_totalMass_eq hdv
      (runSimulation_conserves_totalMass hnv hv θ dt n f₀ hρ1 hT1 hρ2 hT2)
  · exact relativeMomentumChange_eq_zero_of_totalMomentum_eq hdv
      (runSimulation_conserves_totalMomentum hnv hv θ dt n f₀ hρ1 hT1 hρ2 hT2)
  · exact relativeEnergyChange_eq_zero_of_totalEnergy_eq hdv
      (runSimulation_conserves_totalEnergy hnv hv θ dt n f₀ hρ1 hT1 hρ2 hT2)

/-- Section 5 shock-tube phase-space mesh (`sec5_results.tex`, lines 26–33):
$x \in [-1.25, 1.25]$ with $N_x = 256$ cells, and $v \in [-7, 7]$ with $N_v = 128$ cells. -/
noncomputable def sodMesh : PhaseSpaceMesh where
  nx := 256
  nv := 128
  xLow := -5 / 4
  xHigh := 5 / 4
  vLow := -7
  vHigh := 7

/-- Definitional unfolding of `sodMesh`. -/
lemma sodMesh_def :
    sodMesh = ⟨256, 128, -5 / 4, 5 / 4, -7, 7⟩ := rfl

/-- Section 5 simulation configuration (`sec5_results.tex`, lines 30–33):
$\varepsilon = 0.01$, $\mathrm{CFL} = 1.95$, $T_{\mathrm{final}} = 0.16$. -/
noncomputable def sodConfig : TimeStepConfig where
  mesh := sodMesh
  cfl := 39 / 20
  eps := 1 / 100
  finalTime := 4 / 25

/-- Definitional unfolding of `sodConfig`. -/
lemma sodConfig_def :
    sodConfig = ⟨sodMesh, 39 / 20, 1 / 100, 4 / 25⟩ := rfl

/-- Piecewise-constant macroscopic initial data $(\rho_0(x), u_0(x), T_0(x))$ of Section 5
(`sec5_results.tex`, lines 19–25):
$$(\rho_0, u_0, T_0)(x) = \begin{cases}
  (1.000, 0.250, 1.000) & \text{if } |x| < 0.5, \\
  (0.125, -0.10, 0.800) & \text{otherwise.}
\end{cases}$$ -/
noncomputable def sodMacroscopic (x : ℝ) : ℝ × ℝ × ℝ :=
  if |x| < 1 / 2 then (1, 1 / 4, 1) else (1 / 8, -1 / 10, 4 / 5)

/-- Definitional unfolding of `sodMacroscopic`. -/
lemma sodMacroscopic_def (x : ℝ) :
    sodMacroscopic x =
      if |x| < 1 / 2 then (1, 1 / 4, 1) else (1 / 8, -1 / 10, 4 / 5) := rfl

/-- Section 5 continuous initial Maxwellian profile $f_0(x, v) = \mathcal{M}(\rho_0(x), u_0(x),
T_0(x))(v)$ (`sec5_results.tex`, line 16). -/
noncomputable def sodInitialProfile (x v : ℝ) : ℝ :=
  let m := sodMacroscopic x
  maxwellian m.1 m.2.1 m.2.2 v

/-- Definitional unfolding of `sodInitialProfile`. -/
lemma sodInitialProfile_def (x v : ℝ) :
    sodInitialProfile x v =
      let m := sodMacroscopic x
      maxwellian m.1 m.2.1 m.2.2 v := rfl

/-- Section 5 discrete initial distribution $f^0_{ij}$ initialized on `sodMesh` via Algorithm 1. -/
noncomputable def sodInitialDistribution : Fin sodMesh.nx → Fin sodMesh.nv → ℝ :=
  initDistribution sodMesh sodInitialProfile

/-- Definitional unfolding of `sodInitialDistribution`. -/
lemma sodInitialDistribution_def :
    sodInitialDistribution = initDistribution sodMesh sodInitialProfile := rfl

/-- Exact grid spacings and maximum speed for `sodMesh`:
$\Delta x = 5 / 512$, $\Delta v = 7 / 64$, $v_{\max} = 7$. -/
theorem sodMesh_params :
    sodMesh.dx = 5 / 512 ∧ sodMesh.dv = 7 / 64 ∧ sodMesh.vMax = 7 := by
  rw [PhaseSpaceMesh.dx_def, PhaseSpaceMesh.dv_def, PhaseSpaceMesh.vMax_def, sodMesh_def]
  norm_num

/-- Exact Algorithm 2 time-stepping parameters for `sodConfig`:
$\Delta t_0 = 39 / 14336$, $\mathrm{nSteps} = 59$, $\Delta t = 4 / 1475$,
$\mathrm{CFL}_{\mathrm{eff}} = 14336 / 7375$. -/
theorem sodConfig_params :
    sodConfig.rawDt = 39 / 14336 ∧
      sodConfig.numSteps = 59 ∧
      sodConfig.stepDt = 4 / 1475 ∧
      sodConfig.effectiveCFL = 14336 / 7375 := by
  have hdx : sodMesh.dx = 5 / 512 := sodMesh_params.1
  have hvMax : sodMesh.vMax = 7 := sodMesh_params.2.2
  have hraw : sodConfig.rawDt = 39 / 14336 := by
    rw [TimeStepConfig.rawDt_def, sodConfig_def]
    dsimp only
    rw [hdx, hvMax]
    norm_num
  have hn : sodConfig.numSteps = 59 := by
    rw [TimeStepConfig.numSteps_def, hraw, sodConfig_def]
    dsimp only
    have hlt1 : (58 : ℝ) < (4 / 25 : ℝ) / (39 / 14336) := by norm_num
    have hlt2 : (4 / 25 : ℝ) / (39 / 14336) ≤ (59 : ℝ) := by norm_num
    exact Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨hlt1, hlt2⟩
  have hdt : sodConfig.stepDt = 4 / 1475 := by
    rw [TimeStepConfig.stepDt_def, hn, sodConfig_def]
    norm_num
  have hcfl : sodConfig.effectiveCFL = 14336 / 7375 := by
    have hmesh : sodConfig.mesh = sodMesh := rfl
    rw [TimeStepConfig.effectiveCFL_def, hmesh, hvMax, hdt, hdx]
    norm_num
  exact ⟨hraw, hn, hdt, hcfl⟩

/-- Unconditional strict positivity of `sodInitialProfile x v` for all $(x, v) \in \mathbb{R}^2$. -/
theorem sodInitialProfile_pos (x v : ℝ) : 0 < sodInitialProfile x v := by
  rw [sodInitialProfile_def, sodMacroscopic_def]
  split_ifs
  · exact maxwellian_pos (by norm_num) (by norm_num) v
  · exact maxwellian_pos (by norm_num) (by norm_num) v

/-- Unconditional strict positivity of `sodInitialDistribution i j` across all $256 \times 128$
phase-space cells. -/
theorem sodInitialDistribution_pos (i : Fin sodMesh.nx) (j : Fin sodMesh.nv) :
    0 < sodInitialDistribution i j :=
  sodInitialProfile_pos (sodMesh.xCenter i) (sodMesh.vCenter j)

/-- Unconditional strict positivity of initial cellwise mass $\rho^0_i$ and temperature $T^0_i$,
and strict negativity of the $3 \times 3$ moment determinant $d^0_i < 0$, for every spatial cell
$i \in \{0, \dots, 255\}$ of the Section 5 benchmark. -/
theorem sodInitialDistribution_cell_wellPosed (i : Fin sodMesh.nx) :
    0 < discreteMass sodMesh sodInitialDistribution i ∧
      0 < discreteTemperature sodMesh sodInitialDistribution i ∧
      momentDeterminant (gaussianDiscreteMoment sodMesh
        (discreteVelocity sodMesh sodInitialDistribution i)
        (discreteTemperature sodMesh sodInitialDistribution i)) < 0 := by
  have hx : sodMesh.xLow < sodMesh.xHigh := by
    rw [sodMesh_def]
    norm_num
  have hv : sodMesh.vLow < sodMesh.vHigh := by
    rw [sodMesh_def]
    norm_num
  have hnv : 3 ≤ sodMesh.nv := by
    rw [sodMesh_def]
    decide
  have hρ : 0 < discreteMass sodMesh sodInitialDistribution i :=
    discreteMass_initDistribution_pos (by omega) hx hv (fun x _ v _ ↦ sodInitialProfile_pos x v) i
  have hT : 0 < discreteTemperature sodMesh sodInitialDistribution i :=
    discreteTemperature_initDistribution_pos (by omega) hx hv
      (fun x _ v _ ↦ sodInitialProfile_pos x v) i
  have hd : momentDeterminant (gaussianDiscreteMoment sodMesh
      (discreteVelocity sodMesh sodInitialDistribution i)
      (discreteTemperature sodMesh sodInitialDistribution i)) < 0 :=
    momentDeterminant_neg_of_three_le hnv hv _ hT
  exact ⟨hρ, hT, hd⟩

/-- Unconditional nonvanishing of all three Section 5 initial conservation denominators
$\sum_{i,j} f^0_{ij} > 0$, $\sum_{i,j} v_j f^0_{ij} > 0$, and $\sum_{i,j} v_j^2 f^0_{ij} > 0$. -/
theorem sodInitialDistribution_denominators_pos :
    0 < rawMassSum sodMesh sodInitialDistribution ∧
      0 < rawMomentumSum sodMesh sodInitialDistribution ∧
      0 < rawEnergySum sodMesh sodInitialDistribution := by
  have hdv : sodMesh.dv = 7 / 64 := sodMesh_params.2.1
  have hvLow : sodMesh.vLow = -7 := by rw [sodMesh_def]
  have hmass : 0 < rawMassSum sodMesh sodInitialDistribution := by
    rw [rawMassSum_def]
    let i₀ : Fin sodMesh.nx := ⟨0, by rw [sodMesh_def]; decide⟩
    let j₀ : Fin sodMesh.nv := ⟨0, by rw [sodMesh_def]; decide⟩
    have h0 : 0 < sodInitialDistribution i₀ j₀ := sodInitialDistribution_pos i₀ j₀
    have hinner : sodInitialDistribution i₀ j₀ ≤
        ∑ j : Fin sodMesh.nv, sodInitialDistribution i₀ j :=
      single_le_sum (fun j _ ↦ (sodInitialDistribution_pos i₀ j).le) (mem_univ j₀)
    have houter : (∑ j : Fin sodMesh.nv, sodInitialDistribution i₀ j) ≤
        ∑ i : Fin sodMesh.nx, ∑ j : Fin sodMesh.nv, sodInitialDistribution i j :=
      single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ (sodInitialDistribution_pos i j).le)
        (mem_univ i₀)
    linarith
  have hmom : 0 < rawMomentumSum sodMesh sodInitialDistribution := by
    have hnx : sodMesh.nx = 256 := rfl
    have hnv : sodMesh.nv = 128 := rfl
    have hdx : sodMesh.dx = 5 / 512 := sodMesh_params.1
    have hxLow : sodMesh.xLow = -5 / 4 := by rw [sodMesh_def]
    have hv_symm : ∀ j : Fin 64,
        sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩ =
          -(sodMesh.vCenter ⟨j.1, by rw [hnv]; omega⟩) ∧
        0 < sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩ := by
      intro j
      have hj : (j.1 : ℝ) ≤ 63 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
      have hcast : ((127 - j.1 : ℕ) : ℝ) = 127 - (j.1 : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [PhaseSpaceMesh.vCenter_def, PhaseSpaceMesh.vCenter_def, hdv, hvLow, hcast]
      refine ⟨by ring, by linarith⟩
    have hpair_sum : ∀ i : Fin sodMesh.nx,
        (∑ j : Fin sodMesh.nv, sodMesh.vCenter j * sodInitialDistribution i j) =
          ∑ j : Fin 64,
            sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩ *
              (sodInitialDistribution i ⟨127 - j.1, by rw [hnv]; omega⟩ -
                sodInitialDistribution i ⟨j.1, by rw [hnv]; omega⟩) := by
      intro i
      have h128 :
          (∑ j : Fin sodMesh.nv, sodMesh.vCenter j * sodInitialDistribution i j) =
            ∑ j : Fin (64 + 64),
              sodMesh.vCenter ⟨j.1, by rw [hnv]; omega⟩ *
                sodInitialDistribution i ⟨j.1, by rw [hnv]; omega⟩ := by
        refine Fintype.sum_equiv (Fin.castOrderIso (by rw [hnv])).symm.toEquiv _ _ fun j ↦ ?_
        simp
      rw [h128, Fin.sum_univ_add]
      have hcast_left : ∀ j : Fin 64,
          (Fin.castAdd 64 j : ℕ) = j.1 := fun _ ↦ rfl
      have hright_rev :
          (∑ j : Fin 64,
            sodMesh.vCenter ⟨(Fin.natAdd 64 j : ℕ), by rw [hnv]; omega⟩ *
              sodInitialDistribution i ⟨(Fin.natAdd 64 j : ℕ), by rw [hnv]; omega⟩) =
            ∑ j : Fin 64,
              sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩ *
                sodInitialDistribution i ⟨127 - j.1, by rw [hnv]; omega⟩ := by
        refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
        have hidx : (Fin.natAdd 64 j : ℕ) = 127 - (Fin.revPerm j : ℕ) := by
          change 64 + j.1 = 127 - (64 - (j.1 + 1))
          omega
        congr 2 <;> exact Fin.ext hidx
      rw [hright_rev, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      obtain ⟨hsym, _⟩ := hv_symm j
      simp_rw [hcast_left]
      rw [hsym]
      ring
    let φ : Fin 64 → ℝ := fun j ↦
      let w := sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩
      w * (Real.exp (w / 8) - Real.exp (-(w / 8)))
    have hφ_pos : ∀ j : Fin 64, 0 < φ j := by
      intro j
      obtain ⟨_, hw_pos⟩ := hv_symm j
      dsimp only [φ]
      have hlt : Real.exp (-(sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩ / 8)) <
          Real.exp (sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩ / 8) :=
        Real.exp_lt_exp.mpr (by linarith)
      exact mul_pos hw_pos (sub_pos.mpr hlt)
    have hsinh_ge : ∀ w : ℝ, 0 < w →
        2 * (Real.exp (w / 8) - Real.exp (-(w / 8))) ≤
          Real.exp (w / 4) - Real.exp (-(w / 4)) := by
      intro w hw_pos
      set a := Real.exp (w / 8)
      have ha_gt : 1 < a := Real.one_lt_exp_iff.mpr (by linarith)
      have ha_inv : Real.exp (-(w / 8)) = a⁻¹ := Real.exp_neg _
      have ha2 : Real.exp (w / 4) = a ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have ha2_inv : Real.exp (-(w / 4)) = (a⁻¹) ^ 2 := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [ha_inv, ha2, ha2_inv]
      have ha_ne : a ≠ 0 := by linarith
      have hpos_diff : 0 ≤ a - a⁻¹ := by
        have : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha_gt.le
        linarith
      have hsum_gt : 2 ≤ a + a⁻¹ := by
        have : 0 ≤ (a - 1) ^ 2 := sq_nonneg _
        have hmul : 2 * a ≤ a ^ 2 + 1 := by linarith
        have hdiv := div_le_div_of_nonneg_right hmul (by linarith : 0 ≤ a)
        field_simp at hdiv ⊢
        linarith
      have hfac : a ^ 2 - (a⁻¹) ^ 2 = (a - a⁻¹) * (a + a⁻¹) := by ring
      nlinarith
    have h_in_term : ∀ (i : Fin sodMesh.nx), |sodMesh.xCenter i| < 1 / 2 →
        ∀ j : Fin 64,
          let w := sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩
          sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩ *
            (sodInitialDistribution i ⟨127 - j.1, by rw [hnv]; omega⟩ -
              sodInitialDistribution i ⟨j.1, by rw [hnv]; omega⟩) ≥
            (2 / 3 : ℝ) * Real.exp (-((w ^ 2 + 1 / 16) / 2)) * φ j := by
      intro i hi j
      obtain ⟨hsym, hw_pos⟩ := hv_symm j
      dsimp only [ge_iff_le]
      set w := sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩
      have hdiff_eq :
          sodInitialDistribution i ⟨127 - j.1, by rw [hnv]; omega⟩ -
            sodInitialDistribution i ⟨j.1, by rw [hnv]; omega⟩ =
          (1 / Real.sqrt (2 * π * 1)) * Real.exp (-((w ^ 2 + 1 / 16) / 2)) *
            (Real.exp (w / 4) - Real.exp (-(w / 4))) := by
        simp only [sodInitialDistribution_def, initDistribution_apply, sodInitialProfile_def,
          sodMacroscopic_def, hi, ↓reduceIte]
        rw [maxwellian_eq_of_pos (by norm_num), maxwellian_eq_of_pos (by norm_num)]
        have hvj : sodMesh.vCenter ⟨j.1, by rw [hnv]; omega⟩ = -w := by linarith
        rw [hvj]
        have hexp1 :
            Real.exp (-((w - 1 / 4) ^ 2 / (2 * 1))) =
              Real.exp (-((w ^ 2 + 1 / 16) / 2)) * Real.exp (w / 4) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp2 :
            Real.exp (-((-w - 1 / 4) ^ 2 / (2 * 1))) =
              Real.exp (-((w ^ 2 + 1 / 16) / 2)) * Real.exp (-(w / 4)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp1, hexp2]
        ring
      have hsqrt_le : Real.sqrt (2 * π * 1) ≤ 3 := by
        have hpi : π ≤ 4 := Real.pi_le_four
        calc
          Real.sqrt (2 * π * 1) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by linarith)
          _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt_pos : 0 < Real.sqrt (2 * π * 1) := by positivity
      have hinv_ge : (1 / 3 : ℝ) ≤ 1 / Real.sqrt (2 * π * 1) :=
        one_div_le_one_div_of_le hsqrt_pos hsqrt_le
      have hsh := hsinh_ge w hw_pos
      have hsh_nonneg : 0 ≤ Real.exp (w / 8) - Real.exp (-(w / 8)) := by
        have : Real.exp (-(w / 8)) ≤ Real.exp (w / 8) := Real.exp_le_exp.mpr (by linarith)
        linarith
      rw [hdiff_eq]
      dsimp only [φ]
      have hexp_pos : 0 < Real.exp (-((w ^ 2 + 1 / 16) / 2)) := Real.exp_pos _
      calc
        (2 / 3 : ℝ) * Real.exp (-((w ^ 2 + 1 / 16) / 2)) *
            (w * (Real.exp (w / 8) - Real.exp (-(w / 8))))
            = (1 / 3 : ℝ) * Real.exp (-((w ^ 2 + 1 / 16) / 2)) *
                (w * (2 * (Real.exp (w / 8) - Real.exp (-(w / 8))))) := by ring
        _ ≤ (1 / Real.sqrt (2 * π * 1)) * Real.exp (-((w ^ 2 + 1 / 16) / 2)) *
              (w * (Real.exp (w / 4) - Real.exp (-(w / 4)))) := by
            have h1 : (1 / 3 : ℝ) * Real.exp (-((w ^ 2 + 1 / 16) / 2)) ≤
                (1 / Real.sqrt (2 * π * 1)) * Real.exp (-((w ^ 2 + 1 / 16) / 2)) :=
              mul_le_mul_of_nonneg_right hinv_ge hexp_pos.le
            have h2 : w * (2 * (Real.exp (w / 8) - Real.exp (-(w / 8)))) ≤
                w * (Real.exp (w / 4) - Real.exp (-(w / 4))) :=
              mul_le_mul_of_nonneg_left hsh hw_pos.le
            exact mul_le_mul h1 h2 (mul_nonneg hw_pos.le (by linarith)) (by positivity)
        _ = w * ((1 / Real.sqrt (2 * π * 1)) * Real.exp (-((w ^ 2 + 1 / 16) / 2)) *
              (Real.exp (w / 4) - Real.exp (-(w / 4)))) := by ring
    have h_out_term : ∀ (i : Fin sodMesh.nx), ¬(|sodMesh.xCenter i| < 1 / 2) →
        ∀ j : Fin 64,
          let w := sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩
          sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩ *
            (sodInitialDistribution i ⟨127 - j.1, by rw [hnv]; omega⟩ -
              sodInitialDistribution i ⟨j.1, by rw [hnv]; omega⟩) ≥
            -(3 / 32 : ℝ) * Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) * φ j := by
      intro i hi j
      obtain ⟨hsym, hw_pos⟩ := hv_symm j
      dsimp only [ge_iff_le]
      set w := sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩
      have hdiff_eq :
          sodInitialDistribution i ⟨127 - j.1, by rw [hnv]; omega⟩ -
            sodInitialDistribution i ⟨j.1, by rw [hnv]; omega⟩ =
          -((1 / 8) / Real.sqrt (2 * π * (4 / 5))) * Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) *
            (Real.exp (w / 8) - Real.exp (-(w / 8))) := by
        simp only [sodInitialDistribution_def, initDistribution_apply, sodInitialProfile_def,
          sodMacroscopic_def, hi, ↓reduceIte]
        rw [maxwellian_eq_of_pos (by norm_num), maxwellian_eq_of_pos (by norm_num)]
        have hvj : sodMesh.vCenter ⟨j.1, by rw [hnv]; omega⟩ = -w := by linarith
        rw [hvj]
        have hexp1 :
            Real.exp (-((w - (-1 / 10)) ^ 2 / (2 * (4 / 5)))) =
              Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) * Real.exp (-(w / 8)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp2 :
            Real.exp (-((-w - (-1 / 10)) ^ 2 / (2 * (4 / 5)))) =
              Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) * Real.exp (w / 8) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp1, hexp2]
        ring
      have hsqrt_ge : (4 / 3 : ℝ) ≤ Real.sqrt (2 * π * (4 / 5)) := by
        have hpi : 2 ≤ π := Real.two_le_pi
        have h16 : (16 / 9 : ℝ) ≤ 2 * π * (4 / 5) := by linarith
        calc
          (4 / 3 : ℝ) = Real.sqrt (16 / 9) := by
            rw [show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (2 * π * (4 / 5)) := Real.sqrt_le_sqrt h16
      have hcoef_le : (1 / 8 : ℝ) / Real.sqrt (2 * π * (4 / 5)) ≤ 3 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [hdiff_eq]
      have hφ_nonneg : 0 ≤ φ j := (hφ_pos j).le
      have hexp_pos : 0 < Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) := Real.exp_pos _
      dsimp only [φ] at hφ_nonneg ⊢
      have hmul_le :
          ((1 / 8 : ℝ) / Real.sqrt (2 * π * (4 / 5))) *
              Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) *
              (w * (Real.exp (w / 8) - Real.exp (-(w / 8)))) ≤
            (3 / 32 : ℝ) * Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) *
              (w * (Real.exp (w / 8) - Real.exp (-(w / 8)))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef_le hexp_pos.le) hφ_nonneg
      linarith
    have hsplit_i : ∀ i : Fin sodMesh.nx,
        |sodMesh.xCenter i| < 1 / 2 ↔ 77 ≤ i.1 ∧ i.1 ≤ 178 := by
      intro i
      rw [PhaseSpaceMesh.xCenter_def, hxLow, hdx, abs_lt]
      have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
      have hi255 : (i.1 : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      constructor
      · rintro ⟨h1, h2⟩
        have hge : (76 : ℝ) < (i.1 : ℝ) := by linarith
        have hle : (i.1 : ℝ) < (179 : ℝ) := by linarith
        have hge' : 76 < i.1 := by exact_mod_cast hge
        have hle' : i.1 < 179 := by exact_mod_cast hle
        omega
      · rintro ⟨h1, h2⟩
        have hge : (77 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast h1
        have hle : (i.1 : ℝ) ≤ (178 : ℝ) := by exact_mod_cast h2
        constructor <;> linarith
    have hexp_neg_one_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
        linarith [Real.one_sub_le_exp_neg (1 / 3 : ℝ)]
      have h3 : (2 / 3 : ℝ) ^ 3 ≤ (Real.exp (-(1 / 3 : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3
      linarith
    have h_j_pos : ∀ j : Fin 64,
        0 < ∑ i : Fin sodMesh.nx,
          sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩ *
            (sodInitialDistribution i ⟨127 - j.1, by rw [hnv]; omega⟩ -
              sodInitialDistribution i ⟨j.1, by rw [hnv]; omega⟩) := by
      intro j
      set w := sodMesh.vCenter ⟨127 - j.1, by rw [hnv]; omega⟩
      let g : Fin sodMesh.nx → ℝ := fun i ↦
        w * (sodInitialDistribution i ⟨127 - j.1, by rw [hnv]; omega⟩ -
          sodInitialDistribution i ⟨j.1, by rw [hnv]; omega⟩)
      let eX : (Fin 77 ⊕ Fin 102) ⊕ Fin 77 ≃ Fin sodMesh.nx :=
        ((finSumFinEquiv (m := 77) (n := 102)).sumCongr (Equiv.refl (Fin 77))).trans
          ((finSumFinEquiv (m := 77 + 102) (n := 77)).trans
            (Fin.castOrderIso (by rw [hnx])).toEquiv)
      have hdecomp :
          (∑ i : Fin sodMesh.nx, g i) =
            (∑ i : Fin 77, g (eX (Sum.inl (Sum.inl i)))) +
            (∑ i : Fin 102, g (eX (Sum.inl (Sum.inr i)))) +
            (∑ i : Fin 77, g (eX (Sum.inr i))) := by
        rw [← Fintype.sum_equiv eX _ _ (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hleft_out : ∀ i : Fin 77, ¬(|sodMesh.xCenter (eX (Sum.inl (Sum.inl i)))| < 1 / 2) := by
        intro i
        rw [hsplit_i]
        have hval : (eX (Sum.inl (Sum.inl i)) : ℕ) = i.1 := by
          simp [eX, finSumFinEquiv]
        omega
      have hmid_in : ∀ i : Fin 102, |sodMesh.xCenter (eX (Sum.inl (Sum.inr i)))| < 1 / 2 := by
        intro i
        rw [hsplit_i]
        have hval : (eX (Sum.inl (Sum.inr i)) : ℕ) = 77 + i.1 := by
          simp [eX, finSumFinEquiv]
        omega
      have hright_out : ∀ i : Fin 77, ¬(|sodMesh.xCenter (eX (Sum.inr i))| < 1 / 2) := by
        intro i
        rw [hsplit_i]
        have hval : (eX (Sum.inr i) : ℕ) = 179 + i.1 := by
          simp [eX, finSumFinEquiv]
        omega
      have hsum_left :
          (77 : ℝ) * (-(3 / 32 : ℝ) * Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) * φ j) ≤
            ∑ i : Fin 77, g (eX (Sum.inl (Sum.inl i))) := by
        have hc : ((Finset.univ : Finset (Fin 77)).card : ℝ) = 77 := by simp
        rw [← hc, ← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun i _ ↦ h_out_term _ (hleft_out i) j
      have hsum_mid :
          (102 : ℝ) * ((2 / 3 : ℝ) * Real.exp (-((w ^ 2 + 1 / 16) / 2)) * φ j) ≤
            ∑ i : Fin 102, g (eX (Sum.inl (Sum.inr i))) := by
        have hc : ((Finset.univ : Finset (Fin 102)).card : ℝ) = 102 := by simp
        rw [← hc, ← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun i _ ↦ h_in_term _ (hmid_in i) j
      have hsum_right :
          (77 : ℝ) * (-(3 / 32 : ℝ) * Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) * φ j) ≤
            ∑ i : Fin 77, g (eX (Sum.inr i)) := by
        have hc : ((Finset.univ : Finset (Fin 77)).card : ℝ) = 77 := by simp
        rw [← hc, ← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun i _ ↦ h_out_term _ (hright_out i) j
      have hφj : 0 < φ j := hφ_pos j
      have hcomb :
          0 < (68 * Real.exp (-((w ^ 2 + 1 / 16) / 2)) -
              (231 / 16 : ℝ) * Real.exp (-((5 * w ^ 2 + 1 / 20) / 8))) * φ j := by
        refine mul_pos ?_ hφj
        by_cases hw1 : w ≤ 1
        · have hle1 : (w ^ 2 + 1 / 16) / 2 ≤ 1 := by nlinarith [(hv_symm j).2]
          have hexp1 : Real.exp (-1) ≤ Real.exp (-((w ^ 2 + 1 / 16) / 2)) :=
            Real.exp_le_exp.mpr (by linarith)
          have hexp2 : Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ w ^ 2 := sq_nonneg w
            linarith
          linarith
        · have hdiff_le : -((5 * w ^ 2 + 1 / 20) / 8) ≤ -((w ^ 2 + 1 / 16) / 2) := by
            nlinarith
          have hexp_le : Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) ≤
              Real.exp (-((w ^ 2 + 1 / 16) / 2)) := Real.exp_le_exp.mpr hdiff_le
          have hexp_pos : 0 < Real.exp (-((w ^ 2 + 1 / 16) / 2)) := Real.exp_pos _
          linarith
      have htotal_ge :
          (68 * Real.exp (-((w ^ 2 + 1 / 16) / 2)) -
              (231 / 16 : ℝ) * Real.exp (-((5 * w ^ 2 + 1 / 20) / 8))) * φ j ≤
            ∑ i : Fin sodMesh.nx, g i := by
        calc
          (68 * Real.exp (-((w ^ 2 + 1 / 16) / 2)) -
              (231 / 16 : ℝ) * Real.exp (-((5 * w ^ 2 + 1 / 20) / 8))) * φ j
              = (77 : ℝ) * (-(3 / 32 : ℝ) * Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) * φ j) +
                (102 : ℝ) * ((2 / 3 : ℝ) * Real.exp (-((w ^ 2 + 1 / 16) / 2)) * φ j) +
                (77 : ℝ) * (-(3 / 32 : ℝ) * Real.exp (-((5 * w ^ 2 + 1 / 20) / 8)) * φ j) := by ring
          _ ≤ (∑ i : Fin 77, g (eX (Sum.inl (Sum.inl i)))) +
                (∑ i : Fin 102, g (eX (Sum.inl (Sum.inr i)))) +
                (∑ i : Fin 77, g (eX (Sum.inr i))) :=
              add_le_add (add_le_add hsum_left hsum_mid) hsum_right
          _ = ∑ i : Fin sodMesh.nx, g i := hdecomp.symm
      exact lt_of_lt_of_le hcomb htotal_ge
    rw [rawMomentumSum_def]
    simp_rw [hpair_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_pos (fun j _ ↦ h_j_pos j) Finset.univ_nonempty
  have heng : 0 < rawEnergySum sodMesh sodInitialDistribution := by
    rw [rawEnergySum_def]
    let i₀ : Fin sodMesh.nx := ⟨0, by rw [sodMesh_def]; decide⟩
    let j₀ : Fin sodMesh.nv := ⟨0, by rw [sodMesh_def]; decide⟩
    have hv0_ne : sodMesh.vCenter j₀ ≠ 0 := by
      rw [PhaseSpaceMesh.vCenter_def, hdv, hvLow]
      norm_num [j₀]
    have h0 : 0 < sodMesh.vCenter j₀ ^ 2 * sodInitialDistribution i₀ j₀ :=
      mul_pos (sq_pos_of_ne_zero hv0_ne) (sodInitialDistribution_pos i₀ j₀)
    have hnonneg : ∀ i j, 0 ≤ sodMesh.vCenter j ^ 2 * sodInitialDistribution i j :=
      fun i j ↦ mul_nonneg (sq_nonneg _) (sodInitialDistribution_pos i j).le
    have hinner : sodMesh.vCenter j₀ ^ 2 * sodInitialDistribution i₀ j₀ ≤
        ∑ j : Fin sodMesh.nv, sodMesh.vCenter j ^ 2 * sodInitialDistribution i₀ j :=
      single_le_sum (fun j _ ↦ hnonneg i₀ j) (mem_univ j₀)
    have houter : (∑ j : Fin sodMesh.nv, sodMesh.vCenter j ^ 2 * sodInitialDistribution i₀ j) ≤
        ∑ i : Fin sodMesh.nx, ∑ j : Fin sodMesh.nv,
          sodMesh.vCenter j ^ 2 * sodInitialDistribution i j :=
      single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ hnonneg i j) (mem_univ i₀)
    linarith
  exact ⟨hmass, hmom, heng⟩

/-- **Unconditional first half-step collision and transport conservation on the Section 5
Sod-type benchmark**: starting from `sodInitialDistribution` with `sodConfig.halfStepTheta` and
`sodConfig.stepDt`, the first modified collision sub-step (Steps 1–2) and subsequent third-order
Lax–Wendroff transport sub-step (Steps 3–4) conserve total mass, total momentum, and total kinetic
energy with zero additional assumptions. -/
theorem sod_first_collision_and_transport_conserve :
    let f1 := modifiedCollisionStep sodMesh sodConfig.halfStepTheta sodInitialDistribution
    let f2 := transportStep sodMesh sodConfig.stepDt f1
    totalMass sodMesh f1 = totalMass sodMesh sodInitialDistribution ∧
      totalMomentum sodMesh f1 = totalMomentum sodMesh sodInitialDistribution ∧
      totalEnergy sodMesh f1 = totalEnergy sodMesh sodInitialDistribution ∧
      totalMass sodMesh f2 = totalMass sodMesh sodInitialDistribution ∧
      totalMomentum sodMesh f2 = totalMomentum sodMesh sodInitialDistribution ∧
      totalEnergy sodMesh f2 = totalEnergy sodMesh sodInitialDistribution := by
  dsimp only
  have hnv : 3 ≤ sodMesh.nv := by
    rw [sodMesh_def]
    decide
  have hv : sodMesh.vLow < sodMesh.vHigh := by
    rw [sodMesh_def]
    norm_num
  have hρ : ∀ i, discreteMass sodMesh sodInitialDistribution i ≠ 0 :=
    fun i ↦ (sodInitialDistribution_cell_wellPosed i).1.ne'
  have hT : ∀ i, 0 < discreteTemperature sodMesh sodInitialDistribution i :=
    fun i ↦ (sodInitialDistribution_cell_wellPosed i).2.1
  have hm1 := modifiedCollisionStep_totalMass hnv hv sodConfig.halfStepTheta
    sodInitialDistribution hρ hT
  have hp1 := modifiedCollisionStep_totalMomentum hnv hv sodConfig.halfStepTheta
    sodInitialDistribution hρ hT
  have he1 := modifiedCollisionStep_totalEnergy hnv hv sodConfig.halfStepTheta
    sodInitialDistribution hρ hT
  refine ⟨hm1, hp1, he1, ?_, ?_, ?_⟩
  · rw [transportStep_conserves_totalMass, hm1]
  · rw [transportStep_conserves_totalMomentum, hp1]
  · rw [transportStep_conserves_totalEnergy, he1]

end SectionFiveBenchmark

end Papers.arxiv_2511_20664
