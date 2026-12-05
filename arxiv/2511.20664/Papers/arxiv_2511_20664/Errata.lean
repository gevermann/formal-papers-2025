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

public import Papers.arxiv_2511_20664.TimeSteppingAndBenchmark

/-!
# Source Statement Discrepancies (`Errata`)

This module formalizes and verifies the half-step TR-BDF2 relaxation weight discrepancy in
Algorithm 2 (`\label{alg:alg-timestep}`, `sec4_modified.tex`, line 133) of Rossmanith,
*A Modified BGK Collision Operator for Exact Conservation in Numerical Solutions of Boltzmann-BGK*
(`arXiv:2511.20664`):

* In Section 3.2 (`sec3_numerical.tex`, `\eqref{eqn:collision-update}` and line 142), applying the
  two-stage TR-BDF2 scheme over a full step $\Delta t$ yields
  $$\theta(\Delta t, \varepsilon) = \frac{\Delta t (\Delta t + 12\varepsilon)}
    {(\Delta t + 3\varepsilon)(\Delta t + 4\varepsilon)},$$
  and replacing $\Delta t$ with $\Delta t / 2$ for the Strang collision half-steps yields
  $$\theta(\Delta t / 2, \varepsilon) = \frac{\Delta t (\Delta t + 24\varepsilon)}
    {(\Delta t + 6\varepsilon)(\Delta t + 8\varepsilon)}.$$
* In Algorithm 2 (`sec4_modified.tex`, line 133), the printed half-step weight instead has
  $48\varepsilon$ in the numerator:
  $$\theta_{\mathrm{Alg\,2}}(\Delta t, \varepsilon) = \frac{\Delta t (\Delta t + 48\varepsilon)}
    {(\Delta t + 6\varepsilon)(\Delta t + 8\varepsilon)}.$$

We prove:
1. **Exact algebraic discrepancy (`algorithm2PrintedTheta_sub_collisionTheta_half_dt`)**: for all
   $\Delta t > 0$ and $\varepsilon > 0$,
   $\theta_{\mathrm{Alg\,2}}(\Delta t, \varepsilon) - \theta(\Delta t / 2, \varepsilon) =
   \frac{24 \Delta t \, \varepsilon}{(\Delta t + 6\varepsilon)(\Delta t + 8\varepsilon)} > 0$.
2. **Concrete numerical counterexample**
   (`algorithm2PrintedTheta_ne_collisionTheta_half_dt_at_one`): at $\Delta t = 1, \varepsilon = 1$,
   $\theta_{\mathrm{Alg\,2}}(1, 1) = 7 / 9 \ne 25 / 63 = \theta(1 / 2, 1)$.
3. **Half-step relaxation slope mismatch & contractivity violation
   (`tendsto_algorithm2PrintedTheta_div_dt`,
   `one_sub_algorithm2PrintedTheta_abs_gt_one_at_ten`)**: as $\Delta t \to 0^+$ for fixed
   $\varepsilon > 0$,
   $\theta_{\mathrm{Alg\,2}}(\Delta t, \varepsilon) / (\Delta t / \varepsilon) \to 1$ (full-step
   slope) rather than $1 / 2$ (half-step slope); moreover, at $\Delta t = 10, \varepsilon = 1$,
   $|1 - \theta_{\mathrm{Alg\,2}}(10, 1)| = 73 / 72 > 1$ (violating contractivity of the
   relaxation step), whereas $|1 - \theta(5, 1)| = 13 / 72 < 1$.
4. **Conservation invariance (`algorithm2_conserves_despite_printed_theta`)**: because the modified
   Maxwellian matches the discrete zeroth, first, and second velocity moments identically, exact
   conservation of total mass, momentum, and energy holds for **both**
   $\theta(\Delta t / 2, \varepsilon)$ and $\theta_{\mathrm{Alg\,2}}(\Delta t, \varepsilon)$.

## Main declarations

* `Papers.arxiv_2511_20664.algorithm2PrintedTheta`: the half-step relaxation formula printed in
  Algorithm 2 (`sec4_modified.tex`, line 133).
* `Papers.arxiv_2511_20664.algorithm2PrintedTheta_sub_collisionTheta_half_dt`,
  `Papers.arxiv_2511_20664.algorithm2PrintedTheta_gt_collisionTheta_half_dt`: exact positive gap
  between $\theta_{\mathrm{Alg\,2}}(\Delta t, \varepsilon)$ and $\theta(\Delta t / 2, \varepsilon)$.
* `Papers.arxiv_2511_20664.algorithm2PrintedTheta_ne_collisionTheta_half_dt_at_one`: concrete
  disproof at $(\Delta t, \varepsilon) = (1, 1)$.
* `Papers.arxiv_2511_20664.tendsto_algorithm2PrintedTheta_div_dt`,
  `Papers.arxiv_2511_20664.tendsto_collisionTheta_half_dt_div_dt`: first-order relaxation rate
  mismatch ($1$ vs $1/2$).
* `Papers.arxiv_2511_20664.one_sub_algorithm2PrintedTheta_abs_gt_one_at_ten`: counterexample
  showing $|1 - \theta_{\mathrm{Alg\,2}}(10, 1)| = 73/72 > 1$.
* `Papers.arxiv_2511_20664.algorithm2_conserves_despite_printed_theta`: proof that exact
  discrete conservation is unaffected by the printed $48\varepsilon$ vs $24\varepsilon$ discrepancy.

## Source correspondence

* `sec3_numerical.tex` (`\label{eqn:collision-update}`, lines 138–142) vs `sec4_modified.tex`
  (`\label{alg:alg-timestep}`, line 133).

## Source notes

See `Papers/arxiv_2511_20664/README.md` (`## Formalization Notes`) for full details.
-/

@[expose] public section

namespace Papers.arxiv_2511_20664

open Filter Finset Topology

/-- The half-step collision relaxation formula printed in Algorithm 2 (`sec4_modified.tex`,
line 133):
$$\theta_{\mathrm{Alg\,2}}(\Delta t, \varepsilon) = \frac{\Delta t (\Delta t + 48\varepsilon)}
  {(\Delta t + 6\varepsilon)(\Delta t + 8\varepsilon)}.$$ -/
noncomputable def algorithm2PrintedTheta (dt eps : ℝ) : ℝ :=
  dt * (dt + 48 * eps) / ((dt + 6 * eps) * (dt + 8 * eps))

/-- Definitional unfolding of `algorithm2PrintedTheta`. -/
lemma algorithm2PrintedTheta_def (dt eps : ℝ) :
    algorithm2PrintedTheta dt eps =
      dt * (dt + 48 * eps) / ((dt + 6 * eps) * (dt + 8 * eps)) := rfl

/-- Exact algebraic difference between `algorithm2PrintedTheta dt eps` and the true TR-BDF2
half-step weight `collisionTheta (dt / 2) eps`:
$$\theta_{\mathrm{Alg\,2}}(\Delta t, \varepsilon) - \theta(\Delta t / 2, \varepsilon) =
  \frac{24 \Delta t \, \varepsilon}{(\Delta t + 6\varepsilon)(\Delta t + 8\varepsilon)}.$$ -/
theorem algorithm2PrintedTheta_sub_collisionTheta_half_dt (dt eps : ℝ) :
    algorithm2PrintedTheta dt eps - collisionTheta (dt / 2) eps =
      24 * dt * eps / ((dt + 6 * eps) * (dt + 8 * eps)) := by
  rw [algorithm2PrintedTheta_def, collisionTheta_half_dt]
  ring

/-- For all $\Delta t > 0$ and $\varepsilon > 0$, `algorithm2PrintedTheta dt eps` is strictly
greater than `collisionTheta (dt / 2) eps`. -/
theorem algorithm2PrintedTheta_gt_collisionTheta_half_dt {dt eps : ℝ}
    (hdt : 0 < dt) (heps : 0 < eps) :
    collisionTheta (dt / 2) eps < algorithm2PrintedTheta dt eps := by
  have hsub := algorithm2PrintedTheta_sub_collisionTheta_half_dt dt eps
  have hpos : 0 < 24 * dt * eps / ((dt + 6 * eps) * (dt + 8 * eps)) := by positivity
  linarith

/-- Concrete counterexample at $(\Delta t, \varepsilon) = (1, 1)$:
$\theta_{\mathrm{Alg\,2}}(1, 1) = 7 / 9 \ne 25 / 63 = \theta(1 / 2, 1)$. -/
theorem algorithm2PrintedTheta_ne_collisionTheta_half_dt_at_one :
    algorithm2PrintedTheta 1 1 = 7 / 9 ∧
      collisionTheta (1 / 2) 1 = 25 / 63 ∧
      algorithm2PrintedTheta 1 1 ≠ collisionTheta (1 / 2) 1 := by
  rw [algorithm2PrintedTheta_def, collisionTheta_half_dt]
  norm_num

/-- As $\Delta t \to 0$ for fixed $\varepsilon > 0$, `algorithm2PrintedTheta dt eps / (dt / eps)`
converges to `1` (the full-step relaxation slope $\Delta t / \varepsilon$). -/
theorem tendsto_algorithm2PrintedTheta_div_dt {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun dt : ℝ ↦ algorithm2PrintedTheta dt eps / (dt / eps)) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : ContinuousAt
      (fun dt : ℝ ↦ eps * (dt + 48 * eps) / ((dt + 6 * eps) * (dt + 8 * eps))) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have : (0 + 6 * eps) * (0 + 8 * eps) = 48 * eps ^ 2 := by ring
    rw [this]
    positivity
  have hval : eps * (0 + 48 * eps) / ((0 + 6 * eps) * (0 + 8 * eps)) = 1 := by
    have he : eps ≠ 0 := heps.ne'
    field_simp
    ring
  have hev :
      (fun dt : ℝ ↦ algorithm2PrintedTheta dt eps / (dt / eps)) =ᶠ[𝓝[≠] 0]
        (fun dt : ℝ ↦ eps * (dt + 48 * eps) / ((dt + 6 * eps) * (dt + 8 * eps))) := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun dt hdt ↦ ?_
    have hdt0 : dt ≠ 0 := hdt
    rw [algorithm2PrintedTheta_def, div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
      show dt * (dt + 48 * eps) * eps = dt * (eps * (dt + 48 * eps)) by ring,
      show (dt + 6 * eps) * (dt + 8 * eps) * dt = dt * ((dt + 6 * eps) * (dt + 8 * eps)) by ring,
      mul_div_mul_left _ _ hdt0]
  rw [tendsto_congr' hev, ← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- As $\Delta t \to 0$ for fixed $\varepsilon > 0$, the true half-step TR-BDF2 weight satisfies
`collisionTheta (dt / 2) eps / (dt / eps) → 1 / 2` (the half-step relaxation slope
$\Delta t / (2\varepsilon)$). -/
theorem tendsto_collisionTheta_half_dt_div_dt {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun dt : ℝ ↦ collisionTheta (dt / 2) eps / (dt / eps)) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hcont : ContinuousAt
      (fun dt : ℝ ↦ eps * (dt + 24 * eps) / ((dt + 6 * eps) * (dt + 8 * eps))) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have : (0 + 6 * eps) * (0 + 8 * eps) = 48 * eps ^ 2 := by ring
    rw [this]
    positivity
  have hval : eps * (0 + 24 * eps) / ((0 + 6 * eps) * (0 + 8 * eps)) = 1 / 2 := by
    have he : eps ≠ 0 := heps.ne'
    field_simp
    ring
  have hev :
      (fun dt : ℝ ↦ collisionTheta (dt / 2) eps / (dt / eps)) =ᶠ[𝓝[≠] 0]
        (fun dt : ℝ ↦ eps * (dt + 24 * eps) / ((dt + 6 * eps) * (dt + 8 * eps))) := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun dt hdt ↦ ?_
    have hdt0 : dt ≠ 0 := hdt
    rw [collisionTheta_half_dt, div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
      show dt * (dt + 24 * eps) * eps = dt * (eps * (dt + 24 * eps)) by ring,
      show (dt + 6 * eps) * (dt + 8 * eps) * dt = dt * ((dt + 6 * eps) * (dt + 8 * eps)) by ring,
      mul_div_mul_left _ _ hdt0]
  rw [tendsto_congr' hev, ← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Contractivity counterexample at $(\Delta t, \varepsilon) = (10, 1)$: the printed Algorithm 2
weight gives $|1 - \theta_{\mathrm{Alg\,2}}(10, 1)| = 73 / 72 > 1$ (amplifying deviations from
$\widetilde{\mathcal{M}}$), whereas the true half-step TR-BDF2 weight gives
$|1 - \theta(5, 1)| = 13 / 72 < 1$. -/
theorem one_sub_algorithm2PrintedTheta_abs_gt_one_at_ten :
    1 < |1 - algorithm2PrintedTheta 10 1| ∧
      |1 - collisionTheta (10 / 2) 1| < 1 := by
  rw [algorithm2PrintedTheta_def, collisionTheta_half_dt]
  norm_num

/-- **Conservation invariance under the Algorithm 2 half-step weight**: because `strangTimeStep`
and `runSimulation` with the quadratic Hermite modified Maxwellian conserve total mass, momentum,
and energy identically for every real parameter $\theta \in \mathbb{R}$, exact conservation holds
for both the derived half-step TR-BDF2 parameter $\theta(\Delta t / 2, \varepsilon)$ and the
printed Algorithm 2 parameter $\theta_{\mathrm{Alg\,2}}(\Delta t, \varepsilon)$ whenever the
half-step states remain well-posed for those two weights. -/
theorem algorithm2_conserves_despite_printed_theta {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (dt eps : ℝ) (n : ℕ)
    (f₀ : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ1 : ∀ θ ∈ ({collisionTheta (dt / 2) eps, algorithm2PrintedTheta dt eps} : Set ℝ),
      ∀ k < n, ∀ i, discreteMass mesh (runSimulation mesh θ dt k f₀) i ≠ 0)
    (hT1 : ∀ θ ∈ ({collisionTheta (dt / 2) eps, algorithm2PrintedTheta dt eps} : Set ℝ),
      ∀ k < n, ∀ i, 0 < discreteTemperature mesh (runSimulation mesh θ dt k f₀) i)
    (hρ2 : ∀ θ ∈ ({collisionTheta (dt / 2) eps, algorithm2PrintedTheta dt eps} : Set ℝ),
      ∀ k < n, ∀ i,
        discreteMass mesh
          (transportStep mesh dt (modifiedCollisionStep mesh θ (runSimulation mesh θ dt k f₀)))
          i ≠ 0)
    (hT2 : ∀ θ ∈ ({collisionTheta (dt / 2) eps, algorithm2PrintedTheta dt eps} : Set ℝ),
      ∀ k < n, ∀ i,
        0 < discreteTemperature mesh
          (transportStep mesh dt (modifiedCollisionStep mesh θ (runSimulation mesh θ dt k f₀)))
          i) :
    (totalMass mesh (runSimulation mesh (collisionTheta (dt / 2) eps) dt n f₀) = totalMass mesh f₀ ∧
      totalMomentum mesh (runSimulation mesh (collisionTheta (dt / 2) eps) dt n f₀) =
        totalMomentum mesh f₀ ∧
      totalEnergy mesh (runSimulation mesh (collisionTheta (dt / 2) eps) dt n f₀) =
        totalEnergy mesh f₀) ∧
    (totalMass mesh (runSimulation mesh (algorithm2PrintedTheta dt eps) dt n f₀) =
        totalMass mesh f₀ ∧
      totalMomentum mesh (runSimulation mesh (algorithm2PrintedTheta dt eps) dt n f₀) =
        totalMomentum mesh f₀ ∧
      totalEnergy mesh (runSimulation mesh (algorithm2PrintedTheta dt eps) dt n f₀) =
        totalEnergy mesh f₀) := by
  have h1 : collisionTheta (dt / 2) eps ∈
      ({collisionTheta (dt / 2) eps, algorithm2PrintedTheta dt eps} : Set ℝ) := by simp
  have h2 : algorithm2PrintedTheta dt eps ∈
      ({collisionTheta (dt / 2) eps, algorithm2PrintedTheta dt eps} : Set ℝ) := by simp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact runSimulation_conserves_totalMass hnv hv _ dt n f₀
      (hρ1 _ h1) (hT1 _ h1) (hρ2 _ h1) (hT2 _ h1)
  · exact runSimulation_conserves_totalMomentum hnv hv _ dt n f₀
      (hρ1 _ h1) (hT1 _ h1) (hρ2 _ h1) (hT2 _ h1)
  · exact runSimulation_conserves_totalEnergy hnv hv _ dt n f₀
      (hρ1 _ h1) (hT1 _ h1) (hρ2 _ h1) (hT2 _ h1)
  · exact runSimulation_conserves_totalMass hnv hv _ dt n f₀
      (hρ1 _ h2) (hT1 _ h2) (hρ2 _ h2) (hT2 _ h2)
  · exact runSimulation_conserves_totalMomentum hnv hv _ dt n f₀
      (hρ1 _ h2) (hT1 _ h2) (hρ2 _ h2) (hT2 _ h2)
  · exact runSimulation_conserves_totalEnergy hnv hv _ dt n f₀
      (hρ1 _ h2) (hT1 _ h2) (hρ2 _ h2) (hT2 _ h2)

/-- Non-vacuity witness for `algorithm2_conserves_despite_printed_theta`: on a $4 \times 4$
phase-space mesh with spatially varying, non-equilibrium positive initial data, all well-posedness
hypotheses hold simultaneously for both `collisionTheta (dt / 2) eps` and
`algorithm2PrintedTheta dt eps`, yielding exact mass, momentum, and energy conservation. -/
theorem algorithm2_conserves_despite_printed_theta_nonvacuous :
    let mesh : PhaseSpaceMesh := ⟨4, 4, 0, 4, -4, 4⟩
    let f₀ : Fin mesh.nx → Fin mesh.nv → ℝ := fun i j ↦
      if i.1 < 2 then ![1, 4, 1, 2] j else ![2, 1, 4, 1] j
    (totalMass mesh (runSimulation mesh (collisionTheta ((1 / 100 : ℝ) / 2) 1) (1 / 100) 1 f₀) =
        totalMass mesh f₀ ∧
      totalMomentum mesh
        (runSimulation mesh (collisionTheta ((1 / 100 : ℝ) / 2) 1) (1 / 100) 1 f₀) =
        totalMomentum mesh f₀ ∧
      totalEnergy mesh (runSimulation mesh (collisionTheta ((1 / 100 : ℝ) / 2) 1) (1 / 100) 1 f₀) =
        totalEnergy mesh f₀) ∧
    (totalMass mesh (runSimulation mesh (algorithm2PrintedTheta (1 / 100) 1) (1 / 100) 1 f₀) =
        totalMass mesh f₀ ∧
      totalMomentum mesh (runSimulation mesh (algorithm2PrintedTheta (1 / 100) 1) (1 / 100) 1 f₀) =
        totalMomentum mesh f₀ ∧
      totalEnergy mesh (runSimulation mesh (algorithm2PrintedTheta (1 / 100) 1) (1 / 100) 1 f₀) =
        totalEnergy mesh f₀) := by
  intro mesh f₀
  have hnv : 3 ≤ mesh.nv := by decide
  have hv : mesh.vLow < mesh.vHigh := by norm_num [mesh]
  have hρ₀ : ∀ i, discreteMass mesh f₀ i = 16 := by
    intro i
    rw [discreteMass_def]
    have hdv2 : mesh.dv = 2 := by rw [PhaseSpaceMesh.dv_def]; norm_num [mesh]
    rw [hdv2, Fin.sum_univ_four]
    fin_cases i <;> norm_num [f₀, Fin.val_mk]
  have hm₀ : ∀ i, discreteMomentum mesh f₀ i = 0 := by
    intro i
    rw [discreteMomentum_def]
    have hdv2 : mesh.dv = 2 := by rw [PhaseSpaceMesh.dv_def]; norm_num [mesh]
    have hv0 : mesh.vCenter 0 = -3 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
    have hv1 : mesh.vCenter 1 = -1 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
    have hv2 : mesh.vCenter 2 = 1 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
    have hv3 : mesh.vCenter 3 = 3 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
    rw [hdv2, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    fin_cases i <;> norm_num [f₀, Fin.val_mk]
  have hE₀ : ∀ i, discreteEnergy mesh f₀ i = 64 := by
    intro i
    rw [discreteEnergy_def]
    have hdv2 : mesh.dv = 2 := by rw [PhaseSpaceMesh.dv_def]; norm_num [mesh]
    have hv0 : mesh.vCenter 0 = -3 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
    have hv1 : mesh.vCenter 1 = -1 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
    have hv2 : mesh.vCenter 2 = 1 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
    have hv3 : mesh.vCenter 3 = 3 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
    rw [hdv2, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    fin_cases i <;> norm_num [f₀, Fin.val_mk]
  have hT₀ : ∀ i, discreteTemperature mesh f₀ i = 4 := by
    intro i
    rw [discreteTemperature_def, discreteVelocity_def, hρ₀ i, hm₀ i, hE₀ i]
    norm_num
  have hρ1 : ∀ θ ∈ ({collisionTheta ((1 / 100 : ℝ) / 2) 1,
      algorithm2PrintedTheta (1 / 100) 1} : Set ℝ),
      ∀ k < 1, ∀ i, discreteMass mesh (runSimulation mesh θ (1 / 100) k f₀) i ≠ 0 := by
    intro θ _ k hk i
    obtain rfl : k = 0 := by omega
    rw [runSimulation_zero, hρ₀ i]
    norm_num
  have hT1 : ∀ θ ∈ ({collisionTheta ((1 / 100 : ℝ) / 2) 1,
      algorithm2PrintedTheta (1 / 100) 1} : Set ℝ),
      ∀ k < 1, ∀ i, 0 < discreteTemperature mesh (runSimulation mesh θ (1 / 100) k f₀) i := by
    intro θ _ k hk i
    obtain rfl : k = 0 := by omega
    rw [runSimulation_zero, hT₀ i]
    norm_num
  have htrans_moments : ∀ θ : ℝ, ∀ i : Fin mesh.nx,
      discreteMass mesh (transportStep mesh (1 / 100) (modifiedCollisionStep mesh θ f₀)) i =
        θ * 16 + (1 - θ) * discreteMass mesh (transportStep mesh (1 / 100) f₀) i ∧
      discreteMomentum mesh
        (transportStep mesh (1 / 100) (modifiedCollisionStep mesh θ f₀)) i =
        (1 - θ) * discreteMomentum mesh (transportStep mesh (1 / 100) f₀) i ∧
      discreteEnergy mesh (transportStep mesh (1 / 100) (modifiedCollisionStep mesh θ f₀)) i =
        θ * 64 + (1 - θ) * discreteEnergy mesh (transportStep mesh (1 / 100) f₀) i := by
    intro θ i
    let M₂ : Fin mesh.nx → Fin mesh.nv → ℝ := fun _ j ↦ modifiedMaxwellian mesh f₀ 0 j
    let f₁ : Fin mesh.nx → Fin mesh.nv → ℝ := transportStep mesh (1 / 100) f₀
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
        transportStep mesh (1 / 100) (fun x y ↦ a * g₁ x y + b * g₂ x y) i' j' =
          a * transportStep mesh (1 / 100) g₁ i' j' +
            b * transportStep mesh (1 / 100) g₂ i' j' := by
      intro a b g₁ g₂ i' j'
      rw [transportStep_def, transportStep_def, transportStep_def]
      dsimp only
      split_ifs <;> simp only [transportNegStencil_def, transportPosStencil_def] <;> ring
    have htrans_M : ∀ i' j', transportStep mesh (1 / 100) M₂ i' j' = M₂ i' j' := by
      intro i' j'
      rw [transportStep_def]
      dsimp only
      split_ifs <;> simp only [transportNegStencil_def, transportPosStencil_def, M₂] <;> ring
    have hstep_eq :
        transportStep mesh (1 / 100) (modifiedCollisionStep mesh θ f₀) =
          fun i' j' ↦ θ * M₂ i' j' + (1 - θ) * f₁ i' j' := by
      ext i' j'
      rw [hcol_eq, htrans_lin, htrans_M]
    have hM_mass : discreteMass mesh M₂ i = 16 := by
      change discreteMass mesh (modifiedMaxwellian mesh f₀) 0 = 16
      rw [modifiedMaxwellian_discreteMass hnv hv f₀ (by rw [hρ₀ 0]; norm_num)
        (by rw [hT₀ 0]; norm_num), hρ₀ 0]
    have hM_mom : discreteMomentum mesh M₂ i = 0 := by
      change discreteMomentum mesh (modifiedMaxwellian mesh f₀) 0 = 0
      rw [modifiedMaxwellian_discreteMomentum hnv hv f₀ (by rw [hρ₀ 0]; norm_num)
        (by rw [hT₀ 0]; norm_num), hm₀ 0]
    have hM_eng : discreteEnergy mesh M₂ i = 64 := by
      change discreteEnergy mesh (modifiedMaxwellian mesh f₀) 0 = 64
      rw [modifiedMaxwellian_discreteEnergy hnv hv f₀ (by rw [hρ₀ 0]; norm_num)
        (by rw [hT₀ 0]; norm_num), hE₀ 0]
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
  have hdx1 : mesh.dx = 1 := by rw [PhaseSpaceMesh.dx_def]; norm_num [mesh]
  have hdv2 : mesh.dv = 2 := by rw [PhaseSpaceMesh.dv_def]; norm_num [mesh]
  have hv0 : mesh.vCenter 0 = -3 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
  have hv1 : mesh.vCenter 1 = -1 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
  have hv2 : mesh.vCenter 2 = 1 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
  have hv3 : mesh.vCenter 3 = 3 := by rw [PhaseSpaceMesh.vCenter_def, hdv2]; norm_num [mesh]
  have hc0 : mesh.courant (1 / 100) 0 = -3 / 100 := by
    rw [PhaseSpaceMesh.courant_def, hv0, hdx1]; norm_num
  have hc1 : mesh.courant (1 / 100) 1 = -1 / 100 := by
    rw [PhaseSpaceMesh.courant_def, hv1, hdx1]; norm_num
  have hc2 : mesh.courant (1 / 100) 2 = 1 / 100 := by
    rw [PhaseSpaceMesh.courant_def, hv2, hdx1]; norm_num
  have hc3 : mesh.courant (1 / 100) 3 = 3 / 100 := by
    rw [PhaseSpaceMesh.courant_def, hv3, hdx1]; norm_num
  have hshift : ∀ (i : Fin mesh.nx) (s : ℤ),
      (periodicShift i s : ℕ) = Int.natMod ((i : ℤ) + s) 4 := fun i s ↦ by
    rw [periodicShift_def]
    rfl
  have hf₁_mass : ∀ i, 15 ≤ discreteMass mesh (transportStep mesh (1 / 100) f₀) i := by
    intro i
    rw [discreteMass_def, hdv2, Fin.sum_univ_four]
    simp only [transportStep_def, hc0, hc1, hc2, hc3,
      transportNegStencil_def, transportPosStencil_def]
    fin_cases i <;>
      · simp only [f₀, hshift, Int.natMod]
        norm_num [Fin.val_mk]
  have hf₁_mom : ∀ i,
      -1 ≤ discreteMomentum mesh (transportStep mesh (1 / 100) f₀) i ∧
        discreteMomentum mesh (transportStep mesh (1 / 100) f₀) i ≤ 1 := by
    intro i
    rw [discreteMomentum_def, hdv2, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    simp only [transportStep_def, hc0, hc1, hc2, hc3,
      transportNegStencil_def, transportPosStencil_def]
    fin_cases i <;>
      · simp only [f₀, hshift, Int.natMod]
        norm_num [Fin.val_mk]
  have hf₁_eng : ∀ i, 62 ≤ discreteEnergy mesh (transportStep mesh (1 / 100) f₀) i := by
    intro i
    rw [discreteEnergy_def, hdv2, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    simp only [transportStep_def, hc0, hc1, hc2, hc3,
      transportNegStencil_def, transportPosStencil_def]
    fin_cases i <;>
      · simp only [f₀, hshift, Int.natMod]
        norm_num [Fin.val_mk]
  have hθ_bounds : ∀ θ ∈ ({collisionTheta ((1 / 100 : ℝ) / 2) 1,
      algorithm2PrintedTheta (1 / 100) 1} : Set ℝ), 0 ≤ θ ∧ θ ≤ 1 / 100 := by
    intro θ hθ
    rcases hθ with rfl | rfl
    · rw [collisionTheta_half_dt]
      norm_num
    · rw [algorithm2PrintedTheta_def]
      norm_num
  have hρ2 : ∀ θ ∈ ({collisionTheta ((1 / 100 : ℝ) / 2) 1,
      algorithm2PrintedTheta (1 / 100) 1} : Set ℝ),
      ∀ k < 1, ∀ i,
        discreteMass mesh (transportStep mesh (1 / 100)
          (modifiedCollisionStep mesh θ (runSimulation mesh θ (1 / 100) k f₀))) i ≠ 0 := by
    intro θ hθ k hk i
    obtain rfl : k = 0 := by omega
    rw [runSimulation_zero, (htrans_moments θ i).1]
    have h1 := (hθ_bounds θ hθ).1
    have h2 := (hθ_bounds θ hθ).2
    have h3 := hf₁_mass i
    nlinarith only [h1, h2, h3]
  have hT2 : ∀ θ ∈ ({collisionTheta ((1 / 100 : ℝ) / 2) 1,
      algorithm2PrintedTheta (1 / 100) 1} : Set ℝ),
      ∀ k < 1, ∀ i,
        0 < discreteTemperature mesh (transportStep mesh (1 / 100)
          (modifiedCollisionStep mesh θ (runSimulation mesh θ (1 / 100) k f₀))) i := by
    intro θ hθ k hk i
    obtain rfl : k = 0 := by omega
    rw [runSimulation_zero]
    set g := transportStep mesh (1 / 100) (modifiedCollisionStep mesh θ f₀)
    have h1 := (hθ_bounds θ hθ).1
    have h2 := (hθ_bounds θ hθ).2
    have h3 := hf₁_mass i
    have h4 := (hf₁_mom i).1
    have h5 := (hf₁_mom i).2
    have h6 := hf₁_eng i
    have hρg : 15 ≤ discreteMass mesh g i := by
      rw [(htrans_moments θ i).1]
      nlinarith only [h1, h2, h3]
    have hmg : -1 ≤ discreteMomentum mesh g i ∧ discreteMomentum mesh g i ≤ 1 := by
      rw [(htrans_moments θ i).2.1]
      constructor <;> nlinarith only [h1, h2, h4, h5]
    have hEg : 62 ≤ discreteEnergy mesh g i := by
      rw [(htrans_moments θ i).2.2]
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
  exact algorithm2_conserves_despite_printed_theta hnv hv (1 / 100) 1 1 f₀ hρ1 hT1 hρ2 hT2

end Papers.arxiv_2511_20664
