module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mack Dowell Komba Moudoumou, Fulgence Eyi
   Obiang, Octave Moutsinga, "Generalized variational principle for an accelerated pressureless
   gas model", arXiv:2509.07207, https://arxiv.org/abs/2509.07207. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2509_07207.Defs
public import Papers.arxiv_2509_07207.Dynamics
public import Papers.arxiv_2509_07207.DermouneFlow
public import Papers.arxiv_2509_07207.PressurelessGasWeak
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Sticky-Particle Weak Solution of the Pressureless Gas System in Position Space

Formalization of `arXiv:2509.07207`, Subsection 5.1, Theorem 5.3: the discrete sticky-particle
spatial mass measure `spatialFiniteMassMeasure cfg`, together with the Eulerian velocity and
acceleration fields `eulerVel cfg` and `eulerAccel cfg`, solves both the continuous pressureless
gas system without congestion (`IsWeakSolutionContinuousGas`) and the general forced pressureless
gas system (`IsWeakSolutionForcedGas`) on `ℝ × (0, ∞)`.

## Main declarations
- `spatialFiniteMassMeasure`, `spatialFiniteMassMeasure_def`, `spatialFiniteMassMeasure_toMeasure`,
  `spatialFiniteMassMeasure_zero`, `map_flowPos_eq_spatialFiniteMassMeasure`: `FiniteMeasure ℝ`
  packaging of `spatialMassMeasure cfg t` and its pushforward identification under `flowPos`.
- `abs_blockVel₀_le`, `abs_blockAccel_le`, `abs_blockVel_le`, `abs_eulerVel_le`: uniform bounds
  for the Eulerian velocity field in terms of `|t|`.
- `ae_flowPos_hasDerivWithinAt_Ioi`, `ae_eulerVel_flowPos_continuousWithinAt_Ici`,
  `ae_eulerVel_eq_condExp_flowPos_zero`, `ae_eulerAccel_eq_condExp_flowPos_zero`: almost-sure
  trajectory regularity and Dermoune conditional-expectation identities via `X₀ ↦ φ(X₀, 0)`.
- `sticky_particle_position_gas_solution`, `sticky_particle_position_forced_solution`,
  `sticky_particle_position_gas_solution_canonical`: position-space sticky-particle weak solutions
  of the continuous and forced pressureless gas systems.
- `threeParticleCascadeConfig_position_gas_solution`,
  `threeParticleCascadeConfig_position_forced_solution`: concrete non-vacuity witnesses on
  `threeParticleCascadeConfig`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_07207

open MeasureTheory

/-! ### Finite-Measure Packaging of Spatial Mass Distribution -/

/-- Finite-measure wrapper for the discrete spatial mass distribution `spatialMassMeasure cfg t`
on `ℝ`. -/
noncomputable def spatialFiniteMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) : FiniteMeasure ℝ :=
  ⟨spatialMassMeasure cfg t, isFiniteMeasure_spatialMassMeasure cfg t⟩

/-- Definitional unfolding of `spatialFiniteMassMeasure`. -/
theorem spatialFiniteMassMeasure_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) :
    spatialFiniteMassMeasure cfg t =
      ⟨spatialMassMeasure cfg t, isFiniteMeasure_spatialMassMeasure cfg t⟩ := by
  unfold spatialFiniteMassMeasure
  rfl

/-- Coercion of `spatialFiniteMassMeasure cfg t` to `Measure ℝ` equals
`spatialMassMeasure cfg t`. -/
@[simp] theorem spatialFiniteMassMeasure_toMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) :
    (spatialFiniteMassMeasure cfg t : Measure ℝ) = spatialMassMeasure cfg t := by
  rw [spatialFiniteMassMeasure_def]
  rfl

/-- At `t = 0`, `spatialFiniteMassMeasure cfg 0` equals the finite-measure wrapper of
`initialMassMeasure cfg`. -/
theorem spatialFiniteMassMeasure_zero {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) :
    spatialFiniteMassMeasure cfg 0 =
      ⟨initialMassMeasure cfg, isFiniteMeasure_initialMassMeasure cfg⟩ :=
  FiniteMeasure.toMeasure_injective (by
    rw [spatialFiniteMassMeasure_toMeasure, spatialMassMeasure_zero]
    rfl)

/-- If `X₀` has law `initialMassMeasure cfg` on a finite measure space, then the pushforward law
of `ω ↦ flowPos cfg (X₀ ω) t` as a `FiniteMeasure ℝ` equals `spatialFiniteMassMeasure cfg t`. -/
theorem map_flowPos_eq_spatialFiniteMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) :
    (⟨ℙ.map (fun ω ↦ flowPos cfg (X₀ ω) t), inferInstance⟩ : FiniteMeasure ℝ) =
      spatialFiniteMassMeasure cfg t :=
  FiniteMeasure.toMeasure_injective
    ((map_flowPos_eq_spatialMassMeasure cfg ℙ hX₀_meas hX₀_law t).trans
      (spatialFiniteMassMeasure_toMeasure cfg t).symm)

/-! ### Uniform Velocity Bounds -/

private lemma abs_blockWeightedAvg_le {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) (a : Fin N → ℝ) :
    |(∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * a j) / blockMass cfg B| ≤
      ∑ j : Fin N, |a j| := by
  have hm_pos : 0 < blockMass cfg B := blockMass_pos cfg B
  rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
  calc
    |∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * a j|
        ≤ ∑ j ∈ Finset.Icc B.left B.right, |cfg.mass j * a j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * |a j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_pos (cfg.pos_mass j)]
    _ ≤ ∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * ∑ k : Fin N, |a k| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun k _ ↦ abs_nonneg (a k)) (Finset.mem_univ j))
            (cfg.pos_mass j).le
    _ = (∑ k : Fin N, |a k|) * blockMass cfg B := by
          rw [← Finset.sum_mul, blockMass_def, mul_comm]

/-- Any cluster's initial center-of-mass velocity `blockVel₀ cfg B` is bounded in absolute value
by `∑ j, |cfg.vel j|`. -/
theorem abs_blockVel₀_le {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) :
    |blockVel₀ cfg B| ≤ ∑ j : Fin N, |cfg.vel j| := by
  rw [blockVel₀_def]
  exact abs_blockWeightedAvg_le cfg B cfg.vel

/-- Any cluster's effective acceleration `blockAccel cfg B` is bounded in absolute value by
`∑ j, |cfg.accel j|`. -/
theorem abs_blockAccel_le {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) :
    |blockAccel cfg B| ≤ ∑ j : Fin N, |cfg.accel j| := by
  rw [blockAccel_def]
  exact abs_blockWeightedAvg_le cfg B cfg.accel

/-- Every cluster velocity `blockVel cfg B t` is bounded in absolute value by
`(∑ j, |cfg.vel j|) + |t| * (∑ j, |cfg.accel j|)`. -/
theorem abs_blockVel_le {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) (t : ℝ) :
    |blockVel cfg B t| ≤ (∑ j : Fin N, |cfg.vel j|) + |t| * (∑ j : Fin N, |cfg.accel j|) := by
  rw [blockVel_eq]
  calc
    |blockVel₀ cfg B + t * blockAccel cfg B|
        ≤ |blockVel₀ cfg B| + |t * blockAccel cfg B| := abs_add_le _ _
    _ = |blockVel₀ cfg B| + |t| * |blockAccel cfg B| := by rw [abs_mul]
    _ ≤ (∑ j : Fin N, |cfg.vel j|) + |t| * (∑ j : Fin N, |cfg.accel j|) :=
          add_le_add (abs_blockVel₀_le cfg B)
            (mul_le_mul_of_nonneg_left (abs_blockAccel_le cfg B) (abs_nonneg t))

/-- For every `(x, t) : ℝ × ℝ`, the Eulerian velocity `eulerVel cfg x t` satisfies
`|eulerVel cfg x t| ≤ (∑ j, |cfg.vel j|) + |t| * (∑ j, |cfg.accel j|)`. -/
theorem abs_eulerVel_le {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) :
    |eulerVel cfg x t| ≤ (∑ j : Fin N, |cfg.vel j|) + |t| * (∑ j : Fin N, |cfg.accel j|) := by
  rw [eulerVel_def]
  split_ifs with h
  · rw [velAt_def]
    exact abs_blockVel_le cfg (clusterOf cfg h.choose t) t
  · rw [abs_zero]
    positivity

/-! ### Trajectory Regularity, Integrability, and Conditional Expectation Identities -/

/-- Almost every sample path `s ↦ flowPos cfg (X₀ ω) s` has right-hand derivative
`eulerVel cfg (flowPos cfg (X₀ ω) t) t` along `Set.Ioi t` for all `t > 0`. -/
theorem ae_flowPos_hasDerivWithinAt_Ioi {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    ∀ᵐ ω ∂ℙ, ∀ t > 0, HasDerivWithinAt (fun s ↦ flowPos cfg (X₀ ω) s)
      (eulerVel cfg (flowPos cfg (X₀ ω) t) t) (Set.Ioi t) t := by
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨i, hi⟩ t ht
  have hfun : (fun s ↦ flowPos cfg (X₀ ω) s) = posAt cfg i := by
    ext s
    rw [← hi, flowPos_pos]
  rw [hfun, ← hi, flowPos_pos, eulerVel_posAt cfg i ht.le]
  exact (posAt_hasDerivWithinAt_Ici cfg i t).mono Set.Ioi_subset_Ici_self

/-- Almost every sample path `s ↦ eulerVel cfg (flowPos cfg (X₀ ω) s) s` is right-continuous at
every `t > 0`. -/
theorem ae_eulerVel_flowPos_continuousWithinAt_Ici {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    ∀ᵐ ω ∂ℙ, ∀ t > 0, ContinuousWithinAt
      (fun s ↦ eulerVel cfg (flowPos cfg (X₀ ω) s) s) (Set.Ici t) t := by
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨i, hi⟩ t ht
  refine (velAt_continuousWithinAt_Ici cfg i t).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ ?_) ?_
  · rw [← hi, flowPos_pos, eulerVel_posAt cfg i (ht.le.trans hs)]
  · rw [← hi, flowPos_pos, eulerVel_posAt cfg i ht.le]

private lemma ae_flowPos_zero_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    (fun ω ↦ flowPos cfg (X₀ ω) 0) =ᵐ[ℙ] X₀ := by
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨j, hj⟩
  rw [← hj, flowPos_zero]

private lemma integrable_comp_flowPos_zero {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (val : Fin N → ℝ)
    (hval : ∀ j : Fin N, f (cfg.pos j) = val j) :
    Integrable (fun ω ↦ f (flowPos cfg (X₀ ω) 0)) ℙ := by
  refine Integrable.of_bound
    (hf_meas.comp ((measurable_flowPos cfg 0).comp hX₀_meas)).aestronglyMeasurable
    (∑ j : Fin N, |val j|) ?_
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨j, hj⟩
  rw [← hj, flowPos_zero, hval j, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (val k)) (Finset.mem_univ j)

/-- Conditional expectation identity for Eulerian velocity along `X_t := φ(X₀, t)` with `X₀`
written as `φ(X₀, 0)` for `t ≥ 0`. -/
theorem ae_eulerVel_eq_condExp_flowPos_zero {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) (ht : 0 ≤ t) :
    (fun ω ↦ eulerVel cfg (flowPos cfg (X₀ ω) t) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ initialVelFn cfg (flowPos cfg (X₀ ω) 0) +
          t * initialAccelFn cfg (flowPos cfg (X₀ ω) 0) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] := by
  refine (dermoune_condExp_vel cfg ℙ hX₀_meas hX₀_law t ht).trans (condExp_congr_ae ?_)
  filter_upwards [ae_flowPos_zero_eq cfg ℙ hX₀_meas hX₀_law] with ω hω
  rw [hω]

/-- Conditional expectation identity for Eulerian acceleration along `X_t := φ(X₀, t)` with `X₀`
written as `φ(X₀, 0)` for `t ≥ 0`. -/
theorem ae_eulerAccel_eq_condExp_flowPos_zero {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) (ht : 0 ≤ t) :
    (fun ω ↦ eulerAccel cfg (flowPos cfg (X₀ ω) t) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ initialAccelFn cfg (flowPos cfg (X₀ ω) 0) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] := by
  refine (dermoune_condExp_accel cfg ℙ hX₀_meas hX₀_law t ht).trans (condExp_congr_ae ?_)
  filter_upwards [ae_flowPos_zero_eq cfg ℙ hX₀_meas hX₀_law] with ω hω
  rw [hω]

/-! ### Position-Space Weak Solutions for Discrete Sticky Particles -/

/-- For a discrete accelerated sticky-particle configuration admitting a random variable `X₀` of
law `initialMassMeasure cfg`, `(spatialFiniteMassMeasure cfg, eulerVel cfg, eulerAccel cfg)` is a
weak solution on `ℝ × (0, ∞)` of the continuous forced pressureless gas system with initial data
`(spatialFiniteMassMeasure cfg 0, initialVelFn cfg, initialAccelFn cfg)`. -/
theorem sticky_particle_position_gas_solution {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    IsWeakSolutionContinuousGas (spatialFiniteMassMeasure cfg) (eulerVel cfg) (eulerAccel cfg)
      (spatialFiniteMassMeasure cfg 0) (initialVelFn cfg) (initialAccelFn cfg) := by
  let X : ℝ → Ω → ℝ := fun t ω ↦ flowPos cfg (X₀ ω) t
  have hX₀_law' : ℙ.map (X 0) = (spatialFiniteMassMeasure cfg 0 : Measure ℝ) :=
    (map_flowPos_eq_spatialMassMeasure cfg ℙ hX₀_meas hX₀_law 0).trans
      (spatialFiniteMassMeasure_toMeasure cfg 0).symm
  have hu_bdd : ∀ T ≥ 0, ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |eulerVel cfg x t| ≤ C := by
    intro T _
    refine ⟨(∑ j : Fin N, |cfg.vel j|) + T * (∑ j : Fin N, |cfg.accel j|), fun t ht x ↦ ?_⟩
    refine (abs_eulerVel_le cfg x t).trans ?_
    rw [abs_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg (cfg.accel j)))
  have h_int_u₀ : Integrable (fun ω ↦ initialVelFn cfg (X 0 ω)) ℙ :=
    integrable_comp_flowPos_zero cfg ℙ hX₀_meas hX₀_law (measurable_initialVelFn cfg) cfg.vel
      (initialVelFn_pos cfg)
  have h_int_γ₀ : Integrable (fun ω ↦ initialAccelFn cfg (X 0 ω)) ℙ :=
    integrable_comp_flowPos_zero cfg ℙ hX₀_meas hX₀_law (measurable_initialAccelFn cfg) cfg.accel
      (initialAccelFn_pos cfg)
  have hsol := probabilistic_resolution ℙ (spatialFiniteMassMeasure cfg 0)
    (initialVelFn cfg) (initialAccelFn cfg) (eulerVel cfg) (eulerAccel cfg) X
    (measurable_initialVelFn cfg) (measurable_initialAccelFn cfg)
    (fun t _ ↦ measurable_eulerVel cfg t) (fun t _ ↦ measurable_eulerAccel cfg t)
    (fun t _ ↦ (measurable_flowPos cfg t).comp hX₀_meas) hX₀_law'
    (Filter.Eventually.of_forall fun ω ↦ (continuous_flowPos cfg (X₀ ω)).continuousOn)
    (ae_flowPos_hasDerivWithinAt_Ioi cfg ℙ hX₀_meas hX₀_law)
    (ae_eulerVel_flowPos_continuousWithinAt_Ici cfg ℙ hX₀_meas hX₀_law)
    hu_bdd
    (ae_eulerVel_eq_condExp_flowPos_zero cfg ℙ hX₀_meas hX₀_law)
    (ae_eulerAccel_eq_condExp_flowPos_zero cfg ℙ hX₀_meas hX₀_law)
    h_int_u₀ h_int_γ₀
  have hρ_eq : (fun t ↦ (⟨ℙ.map (X t), inferInstance⟩ : FiniteMeasure ℝ)) =
      spatialFiniteMassMeasure cfg :=
    funext fun t ↦ map_flowPos_eq_spatialFiniteMassMeasure cfg ℙ hX₀_meas hX₀_law t
  rwa [hρ_eq] at hsol

/-- The sticky-particle position-space solution `(spatialFiniteMassMeasure cfg, eulerVel cfg,
eulerAccel cfg)` is also a weak solution of the general forced pressureless gas system with zero
congestion `a = 0` and force `ν(·, t) = γ(·, t) ρ(·, t)`. -/
theorem sticky_particle_position_forced_solution {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    IsWeakSolutionForcedGas (spatialFiniteMassMeasure cfg) (spatialFiniteMassMeasure cfg)
      (eulerVel cfg) (eulerVel cfg) (fun _ _ ↦ 0)
      (fun t ↦ (spatialMassMeasure cfg t).withDensityᵥ (fun x ↦ eulerAccel cfg x t))
      (spatialFiniteMassMeasure cfg 0) (initialVelFn cfg) (fun _ ↦ 0)
      ((initialMassMeasure cfg).withDensityᵥ (initialAccelFn cfg)) := by
  have h := (sticky_particle_position_gas_solution cfg ℙ hX₀_meas hX₀_law).toForcedGas
  simp only [spatialFiniteMassMeasure_toMeasure, spatialMassMeasure_zero] at h
  exact h

/-- Canonical instantiation of the sticky-particle position-space gas solution for any
probability configuration `cfg` on `(ℝ, initialMassMeasure cfg, id)`. -/
theorem sticky_particle_position_gas_solution_canonical {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (hprob : IsProbabilityConfig cfg) :
    IsWeakSolutionContinuousGas (spatialFiniteMassMeasure cfg) (eulerVel cfg) (eulerAccel cfg)
      (spatialFiniteMassMeasure cfg 0) (initialVelFn cfg) (initialAccelFn cfg) := by
  have : IsProbabilityMeasure (initialMassMeasure cfg) :=
    isProbabilityMeasure_initialMassMeasure cfg hprob
  exact sticky_particle_position_gas_solution cfg (initialMassMeasure cfg)
    measurable_id Measure.map_id

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness instantiating the sticky-particle position-space continuous gas solution on
the three-particle cascading collision configuration `threeParticleCascadeConfig`. -/
theorem threeParticleCascadeConfig_position_gas_solution :
    IsWeakSolutionContinuousGas
      (spatialFiniteMassMeasure threeParticleCascadeConfig)
      (eulerVel threeParticleCascadeConfig)
      (eulerAccel threeParticleCascadeConfig)
      (spatialFiniteMassMeasure threeParticleCascadeConfig 0)
      (initialVelFn threeParticleCascadeConfig)
      (initialAccelFn threeParticleCascadeConfig) :=
  sticky_particle_position_gas_solution_canonical
    threeParticleCascadeConfig threeParticleCascadeConfig_isProbability

/-- Non-vacuity witness instantiating the forced pressureless gas weak solution on
`threeParticleCascadeConfig`, confirming non-trivial initial velocity and acceleration data. -/
theorem threeParticleCascadeConfig_position_forced_solution :
    initialVelFn threeParticleCascadeConfig 0 ≠ initialVelFn threeParticleCascadeConfig 1 ∧
    initialAccelFn threeParticleCascadeConfig 1 ≠ 0 ∧
    initialAccelFn threeParticleCascadeConfig 4 ≠ 0 ∧
    IsWeakSolutionForcedGas
      (spatialFiniteMassMeasure threeParticleCascadeConfig)
      (spatialFiniteMassMeasure threeParticleCascadeConfig)
      (eulerVel threeParticleCascadeConfig)
      (eulerVel threeParticleCascadeConfig)
      (fun _ _ ↦ 0)
      (fun t ↦ (spatialMassMeasure threeParticleCascadeConfig t).withDensityᵥ
        (fun x ↦ eulerAccel threeParticleCascadeConfig x t))
      (spatialFiniteMassMeasure threeParticleCascadeConfig 0)
      (initialVelFn threeParticleCascadeConfig)
      (fun _ ↦ 0)
      ((initialMassMeasure threeParticleCascadeConfig).withDensityᵥ
        (initialAccelFn threeParticleCascadeConfig)) := by
  have h := threeParticleCascadeConfig_position_gas_solution.toForcedGas
  simp only [spatialFiniteMassMeasure_toMeasure, spatialMassMeasure_zero] at h
  have hv0 : initialVelFn threeParticleCascadeConfig 0 = 2 := by
    simpa using initialVelFn_pos threeParticleCascadeConfig 0
  have hv1 : initialVelFn threeParticleCascadeConfig 1 = 0 := by
    simpa using initialVelFn_pos threeParticleCascadeConfig 1
  have ha1 : initialAccelFn threeParticleCascadeConfig 1 = -1 := by
    simpa using initialAccelFn_pos threeParticleCascadeConfig 1
  have ha2 : initialAccelFn threeParticleCascadeConfig 4 = -2 := by
    simpa using initialAccelFn_pos threeParticleCascadeConfig 2
  refine ⟨?_, ?_, ?_, h⟩ <;> norm_num [hv0, hv1, ha1, ha2]

end Papers.arxiv_2509_07207
