module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mack Dowell Komba Moudoumou, Fulgence Eyi
   Obiang, Octave Moutsinga, "Generalized variational principle for an accelerated pressureless
   gas model", arXiv:2509.07207, https://arxiv.org/abs/2509.07207. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.Order.Cadlag
public import Papers.arxiv_2509_07207.Defs
public import Papers.arxiv_2509_07207.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Flow Maps, Eulerian Fields, and the Generalized Dermoune Equation

Formalization of the Lagrangian flow maps, spatial mass distribution, Eulerian velocity and
acceleration fields, and the generalized Dermoune equation (`arXiv:2509.07207`, Section 4):

- **Flow maps and left limits**: `flowPos`, `flowVel`, `flowAccel`, `flowVelLeft`,
  `flowAccelLeft`.
- **Spatial mass distribution**: `spatialMassMeasure`, its pushforward representation
  `spatialMassMeasure_eq_map` under `flowPos`, and finiteness/probability instances.
- **Eulerian velocity and acceleration fields**: `eulerVel`, `eulerAccel`, well-definedness along
  trajectories (`eulerVel_flowPos`, `eulerAccel_flowPos`), and measurability.
- **Generalized Dermoune equation (Proposition 4.1)**: path regularity
  (`dermoune_path_regularity`), right-hand derivatives (`dermoune_right_deriv_pos`,
  `dermoune_right_deriv_vel`), conditional expectation representations (`dermoune_condExp_pos`,
  `dermoune_condExp_vel`, `dermoune_condExp_accel`), and canonical instantiation
  (`dermoune_canonical_witness`).
- **Unaccelerated specialization (Remark 4.2)**: `dermoune_unaccelerated_remark`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_07207

open MeasureTheory

/-! ### Private Lookup, Measure-Sum, and Measurability Helpers -/

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (A : Set ℝ) : (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def flowLookup {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (traj : Fin N → ℝ → ℝ) (x t : ℝ) : ℝ := by
  classical
  exact if h : ∃ j : Fin N, cfg.pos j = x then traj h.choose t else 0

private lemma flowLookup_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (traj : Fin N → ℝ → ℝ) (j : Fin N) (t : ℝ) :
    flowLookup cfg traj (cfg.pos j) t = traj j t := by
  unfold flowLookup
  split_ifs with h
  · exact congrArg (fun k ↦ traj k t) (cfg.strictMono_pos.injective h.choose_spec)
  · exact absurd ⟨j, rfl⟩ h

private lemma flowLookup_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (traj : Fin N → ℝ → ℝ) {x : ℝ}
    (hx : ¬ ∃ j : Fin N, cfg.pos j = x) (t : ℝ) :
    flowLookup cfg traj x t = 0 := by
  unfold flowLookup
  exact dite_eq_right fun h ↦ absurd h hx

private lemma measurable_of_finite_support {f : ℝ → ℝ} (s : Finset ℝ)
    (hf : ∀ x : ℝ, x ∉ s → f x = 0) : Measurable f := by
  have heq : f = fun x ↦ ∑ y ∈ s, Set.indicator {y} (fun _ ↦ f y) x := by
    ext x
    simp only [Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq s x f]
    by_cases hx : x ∈ s <;> simp [hx, hf]
  rw [heq]
  exact Finset.measurable_sum s fun y _ ↦ measurable_const.indicator (measurableSet_singleton y)

private lemma measurable_flowLookup {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (traj : Fin N → ℝ → ℝ) (t : ℝ) :
    Measurable (fun x ↦ flowLookup cfg traj x t) := by
  refine measurable_of_finite_support (Finset.univ.image cfg.pos) fun x hx ↦ ?_
  apply flowLookup_of_not_exists
  intro ⟨j, hj⟩
  exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)

private noncomputable def eulerLookup {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (traj : Fin N → ℝ → ℝ) (x t : ℝ) : ℝ := by
  classical
  exact if h : ∃ j : Fin N, posAt cfg j t = x then traj h.choose t else 0

private lemma eulerLookup_posAt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (traj : Fin N → ℝ → ℝ)
    (hcluster : ∀ j₁ j₂ : Fin N, ∀ t : ℝ,
      clusterOf cfg j₁ t = clusterOf cfg j₂ t → traj j₁ t = traj j₂ t)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    eulerLookup cfg traj (posAt cfg i t) t = traj i t := by
  unfold eulerLookup
  split_ifs with h
  · exact hcluster h.choose i t ((posAt_eq_iff_clusterOf_eq cfg ht h.choose i).mp h.choose_spec)
  · exact absurd ⟨i, rfl⟩ h

private lemma eulerLookup_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (traj : Fin N → ℝ → ℝ) {x t : ℝ}
    (hx : ¬ ∃ j : Fin N, posAt cfg j t = x) :
    eulerLookup cfg traj x t = 0 := by
  unfold eulerLookup
  exact dite_eq_right fun h ↦ absurd h hx

private lemma measurable_eulerLookup {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (traj : Fin N → ℝ → ℝ) (t : ℝ) :
    Measurable (fun x ↦ eulerLookup cfg traj x t) := by
  refine measurable_of_finite_support (Finset.univ.image fun j ↦ posAt cfg j t) fun x hx ↦ ?_
  apply eulerLookup_of_not_exists
  intro ⟨j, hj⟩
  exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)

/-! ### Lagrangian Flow Maps and Left-Limit Maps -/

/-- Lagrangian flow position `φ(x, t)` equal to `posAt cfg j t` at `x = cfg.pos j` and `0` off
`Set.range cfg.pos`. -/
noncomputable def flowPos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) : ℝ :=
  flowLookup cfg (posAt cfg) x t

/-- Definitional unfolding of `flowPos`. -/
theorem flowPos_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    flowPos cfg x t = by
      classical
      exact if h : ∃ j : Fin N, cfg.pos j = x then posAt cfg h.choose t else 0 := by
  unfold flowPos flowLookup
  rfl

/-- Evaluation of `flowPos` at an initial particle position `cfg.pos j`. -/
@[simp] theorem flowPos_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (j : Fin N) (t : ℝ) :
    flowPos cfg (cfg.pos j) t = posAt cfg j t :=
  flowLookup_pos cfg (posAt cfg) j t

/-- `flowPos` vanishes outside `Set.range cfg.pos`. -/
theorem flowPos_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {x : ℝ} (hx : ¬ ∃ j : Fin N, cfg.pos j = x) (t : ℝ) :
    flowPos cfg x t = 0 :=
  flowLookup_of_not_exists cfg (posAt cfg) hx t

/-- Initial condition `φ(x_j, 0) = x_j`. -/
theorem flowPos_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (j : Fin N) :
    flowPos cfg (cfg.pos j) 0 = cfg.pos j := by
  simp

/-- Cluster integral formula for `flowPos cfg (cfg.pos j) t`. -/
theorem flowPos_eq_integral {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (j : Fin N) (t : ℝ) :
    flowPos cfg (cfg.pos j) t =
      (∫ x in Set.Icc (cfg.pos (clusterOf cfg j t).left) (cfg.pos (clusterOf cfg j t).right),
        (x + t * initialVelFn cfg x + (1 / 2 : ℝ) * t ^ 2 * initialAccelFn cfg x)
        ∂(initialMassMeasure cfg)) /
      (initialMassMeasure cfg).real
        (Set.Icc (cfg.pos (clusterOf cfg j t).left) (cfg.pos (clusterOf cfg j t).right)) := by
  rw [flowPos_pos, posAt_eq_integral]

/-- Measurability of `x ↦ flowPos cfg x t`. -/
theorem measurable_flowPos {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    Measurable (fun x ↦ flowPos cfg x t) :=
  measurable_flowLookup cfg (posAt cfg) t

/-- Continuity of `t ↦ flowPos cfg x t` for every `x : ℝ`. -/
theorem continuous_flowPos {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x : ℝ) :
    Continuous (fun t ↦ flowPos cfg x t) := by
  by_cases hx : ∃ j : Fin N, cfg.pos j = x
  · obtain ⟨j, rfl⟩ := hx
    simpa only [flowPos_pos] using posAt_continuous cfg j
  · simp_rw [flowPos_of_not_exists cfg hx]
    exact continuous_const

/-- Lagrangian flow velocity `v(x, t)` equal to `velAt cfg j t` at `x = cfg.pos j` and `0` off
`Set.range cfg.pos`. -/
noncomputable def flowVel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) : ℝ :=
  flowLookup cfg (velAt cfg) x t

/-- Definitional unfolding of `flowVel`. -/
theorem flowVel_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    flowVel cfg x t = by
      classical
      exact if h : ∃ j : Fin N, cfg.pos j = x then velAt cfg h.choose t else 0 := by
  unfold flowVel flowLookup
  rfl

/-- Evaluation of `flowVel` at an initial particle position `cfg.pos j`. -/
@[simp] theorem flowVel_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (j : Fin N) (t : ℝ) :
    flowVel cfg (cfg.pos j) t = velAt cfg j t :=
  flowLookup_pos cfg (velAt cfg) j t

/-- `flowVel` vanishes outside `Set.range cfg.pos`. -/
theorem flowVel_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {x : ℝ} (hx : ¬ ∃ j : Fin N, cfg.pos j = x) (t : ℝ) :
    flowVel cfg x t = 0 :=
  flowLookup_of_not_exists cfg (velAt cfg) hx t

/-- Initial velocity condition `v(x_j, 0) = v_j`. -/
theorem flowVel_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (j : Fin N) :
    flowVel cfg (cfg.pos j) 0 = cfg.vel j := by
  simp

/-- Cluster integral formula for `flowVel cfg (cfg.pos j) t`. -/
theorem flowVel_eq_integral {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (j : Fin N) (t : ℝ) :
    flowVel cfg (cfg.pos j) t =
      (∫ x in Set.Icc (cfg.pos (clusterOf cfg j t).left) (cfg.pos (clusterOf cfg j t).right),
        (initialVelFn cfg x + t * initialAccelFn cfg x) ∂(initialMassMeasure cfg)) /
      (initialMassMeasure cfg).real
        (Set.Icc (cfg.pos (clusterOf cfg j t).left) (cfg.pos (clusterOf cfg j t).right)) := by
  rw [flowVel_pos, velAt_eq_integral]

/-- Measurability of `x ↦ flowVel cfg x t`. -/
theorem measurable_flowVel {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    Measurable (fun x ↦ flowVel cfg x t) :=
  measurable_flowLookup cfg (velAt cfg) t

/-- Lagrangian flow acceleration `θ(x, t)` equal to `accelAt cfg j t` at `x = cfg.pos j` and
`0` off `Set.range cfg.pos`. -/
noncomputable def flowAccel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) : ℝ :=
  flowLookup cfg (accelAt cfg) x t

/-- Definitional unfolding of `flowAccel`. -/
theorem flowAccel_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    flowAccel cfg x t = by
      classical
      exact if h : ∃ j : Fin N, cfg.pos j = x then accelAt cfg h.choose t else 0 := by
  unfold flowAccel flowLookup
  rfl

/-- Evaluation of `flowAccel` at an initial particle position `cfg.pos j`. -/
@[simp] theorem flowAccel_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (j : Fin N) (t : ℝ) :
    flowAccel cfg (cfg.pos j) t = accelAt cfg j t :=
  flowLookup_pos cfg (accelAt cfg) j t

/-- `flowAccel` vanishes outside `Set.range cfg.pos`. -/
theorem flowAccel_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {x : ℝ} (hx : ¬ ∃ j : Fin N, cfg.pos j = x) (t : ℝ) :
    flowAccel cfg x t = 0 :=
  flowLookup_of_not_exists cfg (accelAt cfg) hx t

/-- Initial acceleration condition `θ(x_j, 0) = θ_j`. -/
theorem flowAccel_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (j : Fin N) :
    flowAccel cfg (cfg.pos j) 0 = cfg.accel j := by
  simp

/-- Cluster integral formula for `flowAccel cfg (cfg.pos j) t`. -/
theorem flowAccel_eq_integral {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (j : Fin N) (t : ℝ) :
    flowAccel cfg (cfg.pos j) t =
      (∫ x in Set.Icc (cfg.pos (clusterOf cfg j t).left) (cfg.pos (clusterOf cfg j t).right),
        initialAccelFn cfg x ∂(initialMassMeasure cfg)) /
      (initialMassMeasure cfg).real
        (Set.Icc (cfg.pos (clusterOf cfg j t).left) (cfg.pos (clusterOf cfg j t).right)) := by
  rw [flowAccel_pos, accelAt_eq_integral]

/-- Measurability of `x ↦ flowAccel cfg x t`. -/
theorem measurable_flowAccel {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    Measurable (fun x ↦ flowAccel cfg x t) :=
  measurable_flowLookup cfg (accelAt cfg) t

/-- Left-limit Lagrangian velocity `v(x, t⁻)` equal to `velLeftAt cfg j t` at `x = cfg.pos j`
and `0` off `Set.range cfg.pos`. -/
noncomputable def flowVelLeft {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) : ℝ :=
  flowLookup cfg (velLeftAt cfg) x t

/-- Definitional unfolding of `flowVelLeft`. -/
theorem flowVelLeft_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    flowVelLeft cfg x t = by
      classical
      exact if h : ∃ j : Fin N, cfg.pos j = x then velLeftAt cfg h.choose t else 0 := by
  unfold flowVelLeft flowLookup
  rfl

/-- Evaluation of `flowVelLeft` at an initial particle position `cfg.pos j`. -/
@[simp] theorem flowVelLeft_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (j : Fin N) (t : ℝ) :
    flowVelLeft cfg (cfg.pos j) t = velLeftAt cfg j t :=
  flowLookup_pos cfg (velLeftAt cfg) j t

/-- `flowVelLeft` vanishes outside `Set.range cfg.pos`. -/
theorem flowVelLeft_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {x : ℝ} (hx : ¬ ∃ j : Fin N, cfg.pos j = x) (t : ℝ) :
    flowVelLeft cfg x t = 0 :=
  flowLookup_of_not_exists cfg (velLeftAt cfg) hx t

/-- Measurability of `x ↦ flowVelLeft cfg x t`. -/
theorem measurable_flowVelLeft {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    Measurable (fun x ↦ flowVelLeft cfg x t) :=
  measurable_flowLookup cfg (velLeftAt cfg) t

/-- Left-limit Lagrangian acceleration `θ(x, t⁻)` equal to `accelLeftAt cfg j t` at
`x = cfg.pos j` and `0` off `Set.range cfg.pos`. -/
noncomputable def flowAccelLeft {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) : ℝ :=
  flowLookup cfg (accelLeftAt cfg) x t

/-- Definitional unfolding of `flowAccelLeft`. -/
theorem flowAccelLeft_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    flowAccelLeft cfg x t = by
      classical
      exact if h : ∃ j : Fin N, cfg.pos j = x then accelLeftAt cfg h.choose t else 0 := by
  unfold flowAccelLeft flowLookup
  rfl

/-- Evaluation of `flowAccelLeft` at an initial particle position `cfg.pos j`. -/
@[simp] theorem flowAccelLeft_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (j : Fin N) (t : ℝ) :
    flowAccelLeft cfg (cfg.pos j) t = accelLeftAt cfg j t :=
  flowLookup_pos cfg (accelLeftAt cfg) j t

/-- `flowAccelLeft` vanishes outside `Set.range cfg.pos`. -/
theorem flowAccelLeft_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {x : ℝ} (hx : ¬ ∃ j : Fin N, cfg.pos j = x) (t : ℝ) :
    flowAccelLeft cfg x t = 0 :=
  flowLookup_of_not_exists cfg (accelLeftAt cfg) hx t

/-- Measurability of `x ↦ flowAccelLeft cfg x t`. -/
theorem measurable_flowAccelLeft {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    Measurable (fun x ↦ flowAccelLeft cfg x t) :=
  measurable_flowLookup cfg (accelLeftAt cfg) t

/-! ### Spatial Mass Measure `P_t` -/

/-- Discrete spatial mass measure `P_t := ∑ j, m_j δ_{x_j(t)}` on `ℝ` at time `t`. -/
noncomputable def spatialMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) : Measure ℝ :=
  ∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • Measure.dirac (posAt cfg j t)

/-- Definitional unfolding of `spatialMassMeasure`. -/
theorem spatialMassMeasure_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) :
    spatialMassMeasure cfg t =
      ∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • Measure.dirac (posAt cfg j t) := by
  unfold spatialMassMeasure
  rfl

/-- At `t = 0`, `spatialMassMeasure cfg 0` equals `initialMassMeasure cfg`. -/
theorem spatialMassMeasure_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    spatialMassMeasure cfg 0 = initialMassMeasure cfg := by
  rw [spatialMassMeasure_def, initialMassMeasure_def]
  simp

/-- Pushforward representation `P_t = (φ(·, t))_* P₀`. -/
theorem spatialMassMeasure_eq_map {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) :
    spatialMassMeasure cfg t = (initialMassMeasure cfg).map (fun x ↦ flowPos cfg x t) := by
  ext s hs
  rw [spatialMassMeasure_def, Measure.map_apply (measurable_flowPos cfg t) hs,
    initialMassMeasure_def, measure_finset_sum_apply, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (measurable_flowPos cfg t hs)]
  by_cases hj : posAt cfg j t ∈ s <;> simp [hj]

/-- `initialMassMeasure cfg` is always a finite measure. -/
instance isFiniteMeasure_initialMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) : IsFiniteMeasure (initialMassMeasure cfg) where
  measure_univ_lt_top := by
    rw [initialMassMeasure_def, measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.ofReal_lt_top

/-- When `cfg` has unit total mass, `initialMassMeasure cfg` is a probability measure. -/
theorem isProbabilityMeasure_initialMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (hprob : IsProbabilityConfig cfg) :
    IsProbabilityMeasure (initialMassMeasure cfg) where
  measure_univ := by
    rw [initialMassMeasure_def, measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (cfg.pos_mass j).le,
      (IsProbabilityConfig_def cfg).mp hprob, ENNReal.ofReal_one]

/-- `spatialMassMeasure cfg t` is always a finite measure. -/
instance isFiniteMeasure_spatialMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) : IsFiniteMeasure (spatialMassMeasure cfg t) where
  measure_univ_lt_top := by
    rw [spatialMassMeasure_def, measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.ofReal_lt_top

/-- When `cfg` has unit total mass, `spatialMassMeasure cfg t` is a probability measure for all
`t : ℝ`. -/
theorem isProbabilityMeasure_spatialMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (hprob : IsProbabilityConfig cfg) (t : ℝ) :
    IsProbabilityMeasure (spatialMassMeasure cfg t) where
  measure_univ := by
    rw [spatialMassMeasure_def, measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (cfg.pos_mass j).le,
      (IsProbabilityConfig_def cfg).mp hprob, ENNReal.ofReal_one]

/-- Any configuration admitting a random variable `X₀` on a probability space with law
`initialMassMeasure cfg` satisfies `IsProbabilityConfig cfg`. -/
theorem isProbabilityConfig_of_map_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    IsProbabilityConfig cfg := by
  rw [IsProbabilityConfig_def]
  have huniv : (initialMassMeasure cfg) Set.univ = 1 := by
    rw [← hX₀_law, Measure.map_apply hX₀_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [initialMassMeasure_def, measure_finset_sum_apply] at huniv
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one] at huniv
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (cfg.pos_mass j).le] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

/-- If `X₀` has law `initialMassMeasure cfg`, then `X_t := flowPos cfg (X₀ ·) t` has law
`spatialMassMeasure cfg t`. -/
theorem map_flowPos_eq_spatialMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) :
    ℙ.map (fun ω ↦ flowPos cfg (X₀ ω) t) = spatialMassMeasure cfg t := by
  change Measure.map ((fun x ↦ flowPos cfg x t) ∘ X₀) ℙ = spatialMassMeasure cfg t
  rw [← Measure.map_map (measurable_flowPos cfg t) hX₀_meas, hX₀_law, spatialMassMeasure_eq_map]

/-! ### Eulerian Velocity and Acceleration Fields `u(x, t)` and `γ(x, t)` -/

/-- Eulerian velocity field `u(x, t)` equal to `velAt cfg j t` when `posAt cfg j t = x` and `0`
otherwise. -/
noncomputable def eulerVel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) : ℝ :=
  eulerLookup cfg (velAt cfg) x t

/-- Definitional unfolding of `eulerVel`. -/
theorem eulerVel_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    eulerVel cfg x t = by
      classical
      exact if h : ∃ j : Fin N, posAt cfg j t = x then velAt cfg h.choose t else 0 := by
  unfold eulerVel eulerLookup
  rfl

/-- Eulerian acceleration field `γ(x, t)` equal to `accelAt cfg j t` when `posAt cfg j t = x` and
`0` otherwise. -/
noncomputable def eulerAccel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) : ℝ :=
  eulerLookup cfg (accelAt cfg) x t

/-- Definitional unfolding of `eulerAccel`. -/
theorem eulerAccel_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    eulerAccel cfg x t = by
      classical
      exact if h : ∃ j : Fin N, posAt cfg j t = x then accelAt cfg h.choose t else 0 := by
  unfold eulerAccel eulerLookup
  rfl

/-- Evaluation of `eulerVel` at particle position `posAt cfg i t` for `t ≥ 0`. -/
theorem eulerVel_posAt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    eulerVel cfg (posAt cfg i t) t = velAt cfg i t :=
  eulerLookup_posAt cfg (velAt cfg)
    (fun j₁ j₂ s h ↦ by rw [velAt_def, velAt_def, h]) i ht

/-- Evaluation of `eulerAccel` at particle position `posAt cfg i t` for `t ≥ 0`. -/
theorem eulerAccel_posAt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    eulerAccel cfg (posAt cfg i t) t = accelAt cfg i t :=
  eulerLookup_posAt cfg (accelAt cfg)
    (fun j₁ j₂ s h ↦ by rw [accelAt_def, accelAt_def, h]) i ht

/-- Compatibility `u(φ(x_i, t), t) = v(x_i, t)` for `t ≥ 0`. -/
theorem eulerVel_flowPos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    eulerVel cfg (flowPos cfg (cfg.pos i) t) t = flowVel cfg (cfg.pos i) t := by
  rw [flowPos_pos, flowVel_pos, eulerVel_posAt cfg i ht]

/-- Compatibility `γ(φ(x_i, t), t) = θ(x_i, t)` for `t ≥ 0`. -/
theorem eulerAccel_flowPos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    eulerAccel cfg (flowPos cfg (cfg.pos i) t) t = flowAccel cfg (cfg.pos i) t := by
  rw [flowPos_pos, flowAccel_pos, eulerAccel_posAt cfg i ht]

/-- Initial Eulerian velocity `u(x_i, 0) = v_i`. -/
theorem eulerVel_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) :
    eulerVel cfg (cfg.pos i) 0 = cfg.vel i := by
  rw [← posAt_zero cfg i, eulerVel_posAt cfg i le_rfl, velAt_zero]

/-- Initial Eulerian acceleration `γ(x_i, 0) = θ_i`. -/
theorem eulerAccel_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) :
    eulerAccel cfg (cfg.pos i) 0 = cfg.accel i := by
  rw [← posAt_zero cfg i, eulerAccel_posAt cfg i le_rfl, accelAt_zero]

/-- `eulerVel` vanishes outside `Set.range (fun j ↦ posAt cfg j t)`. -/
theorem eulerVel_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {x t : ℝ} (hx : ¬ ∃ j : Fin N, posAt cfg j t = x) :
    eulerVel cfg x t = 0 :=
  eulerLookup_of_not_exists cfg (velAt cfg) hx

/-- `eulerAccel` vanishes outside `Set.range (fun j ↦ posAt cfg j t)`. -/
theorem eulerAccel_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {x t : ℝ} (hx : ¬ ∃ j : Fin N, posAt cfg j t = x) :
    eulerAccel cfg x t = 0 :=
  eulerLookup_of_not_exists cfg (accelAt cfg) hx

/-- Measurability of `x ↦ eulerVel cfg x t`. -/
theorem measurable_eulerVel {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    Measurable (fun x ↦ eulerVel cfg x t) :=
  measurable_eulerLookup cfg (velAt cfg) t

/-- Measurability of `x ↦ eulerAccel cfg x t`. -/
theorem measurable_eulerAccel {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    Measurable (fun x ↦ eulerAccel cfg x t) :=
  measurable_eulerLookup cfg (accelAt cfg) t

/-! ### Path Regularity and Càdlàg Helpers -/

private lemma intervalIntegrable_velAt_shockFree {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {p q : ℝ} (hpq : p < q)
    (hshock : ∀ s ∈ shockTimes cfg, ¬ (p < s ∧ s < q)) :
    IntervalIntegrable (velAt cfg i) volume p q := by
  set B := clusterOf cfg i p
  have hintB : IntervalIntegrable (blockVel cfg B) volume p q :=
    (continuous_blockVel cfg B).intervalIntegrable p q
  have hae_ne : ∀ᵐ s ∂volume, s ≠ q := by simp [ae_iff]
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc p q → blockVel cfg B s = velAt cfg i s := by
    rw [Set.uIoc_of_le hpq.le]
    filter_upwards [hae_ne] with s hne hs
    have hs' : s ∈ Set.Ico p q := ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩
    rw [velAt_def, clusterOf_def, clusterPartitionAt_const_on_shockFree cfg hshock s hs',
      ← clusterOf_def]
  exact hintB.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)

/-- On `[0, b]` with `0 ≤ b`, every particle trajectory `t ↦ posAt cfg i t` is absolutely
continuous. -/
theorem posAt_absolutelyContinuousOnInterval {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (b : ℝ) (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ posAt cfg i t) 0 b := by
  have hint : IntervalIntegrable (velAt cfg i) volume 0 b := by
    rcases eq_or_lt_of_le hb with rfl | hb'
    · exact IntervalIntegrable.refl
    · set pts := 0 :: (shockTimes cfg).filter (fun s ↦ decide (s < b)) ++ [b]
      have hpts_ne : pts ≠ [] := List.cons_ne_nil _ _
      have hadj : ∀ p ∈ adjPairs pts, IntervalIntegrable (velAt cfg i) volume p.1 p.2 :=
        fun p hp ↦ intervalIntegrable_velAt_shockFree cfg i
          (adjPairs_pts_shockFree cfg hb' p hp).1 (adjPairs_pts_shockFree cfg hb' p hp).2
      have hres := (adjSum_integral (velAt cfg i) pts hpts_ne hadj).1
      have hhead : pts.head hpts_ne = 0 := rfl
      have hlast : pts.getLast hpts_ne = b := by simp [pts]
      rwa [hhead, hlast] at hres
  have hac_int : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in (0 : ℝ)..t, velAt cfg i s) 0 b :=
    hint.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ cfg.pos i) 0 b :=
    (LipschitzWith.const (cfg.pos i)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hac_sum : AbsolutelyContinuousOnInterval
      (fun t ↦ cfg.pos i + ∫ s in (0 : ℝ)..t, velAt cfg i s) 0 b :=
    hac_const.add hac_int
  refine hac_sum.congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hb, Set.mem_Icc] at ht
  exact (posAt_eq_pos_add_integral_velAt cfg i t ht.1).symm

private lemma isCadlag_subtype_Ioi {f : ℝ → ℝ}
    (hR : ∀ t ≥ 0, ContinuousWithinAt f (Set.Ici t) t)
    (hL : ∀ t > 0, ∃ l, Filter.Tendsto f (nhdsWithin t (Set.Iio t)) (nhds l)) :
    IsCadlag (fun t : Set.Ioi (0 : ℝ) ↦ f t) where
  isRightContinuous a :=
    ((hR a.1 (le_of_lt a.2)).mono Set.Ioi_subset_Ici_self).comp
      continuous_subtype_val.continuousWithinAt (fun _ h ↦ h)
  tendsto_nhdsLT a := by
    obtain ⟨l, hl⟩ := hL a.1 a.2
    exact ⟨l, hl.comp (continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h ↦ h))⟩

private lemma isCadlag_subtype_Ici {f : ℝ → ℝ}
    (hR : ∀ t ≥ 0, ContinuousWithinAt f (Set.Ici t) t)
    (hL : ∀ t > 0, ∃ l, Filter.Tendsto f (nhdsWithin t (Set.Iio t)) (nhds l)) :
    IsCadlag (fun t : Set.Ici (0 : ℝ) ↦ f t) where
  isRightContinuous a :=
    ((hR a.1 a.2).mono Set.Ioi_subset_Ici_self).comp
      continuous_subtype_val.continuousWithinAt (fun _ h ↦ h)
  tendsto_nhdsLT a := by
    rcases eq_or_lt_of_le a.2 with ha0 | ha_pos
    · refine ⟨f 0, ?_⟩
      have hempty : Set.Iio a = ∅ := by
        ext x
        simp only [Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        change (a : ℝ) ≤ (x : ℝ)
        rw [← ha0]
        exact x.2
      rw [hempty, nhdsWithin_empty]
      exact Filter.tendsto_bot
    · obtain ⟨l, hl⟩ := hL a.1 ha_pos
      exact ⟨l, hl.comp (continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
        (fun _ h ↦ h))⟩

private lemma eulerVel_continuousWithinAt_Ici {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s ↦ eulerVel cfg (posAt cfg i s) s) (Set.Ici t) t := by
  refine (velAt_continuousWithinAt_Ici cfg i t).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ ?_) ?_
  · exact eulerVel_posAt cfg i (le_trans ht hs)
  · exact eulerVel_posAt cfg i ht

private lemma eulerAccel_continuousWithinAt_Ici {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s ↦ eulerAccel cfg (posAt cfg i s) s) (Set.Ici t) t := by
  refine (accelAt_continuousWithinAt_Ici cfg i t).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ ?_) ?_
  · exact eulerAccel_posAt cfg i (le_trans ht hs)
  · exact eulerAccel_posAt cfg i ht

private lemma eulerVel_tendsto_left {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun s ↦ eulerVel cfg (posAt cfg i s) s)
      (nhdsWithin t (Set.Iio t)) (nhds (velLeftAt cfg i t)) := by
  have hmem : Set.Ioo (t / 2) t ∈ nhdsWithin t (Set.Iio t) := by
    rw [← Set.Ioi_inter_Iio, Set.inter_comm]
    exact inter_mem_nhdsWithin _ (Ioi_mem_nhds (by linarith))
  refine (velAt_tendsto_left cfg i t).congr'
    (Filter.eventuallyEq_of_mem hmem fun s hs ↦ ?_)
  exact (eulerVel_posAt cfg i (by linarith [hs.1])).symm

private lemma eulerAccel_tendsto_left {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun s ↦ eulerAccel cfg (posAt cfg i s) s)
      (nhdsWithin t (Set.Iio t)) (nhds (accelLeftAt cfg i t)) := by
  have hmem : Set.Ioo (t / 2) t ∈ nhdsWithin t (Set.Iio t) := by
    rw [← Set.Ioi_inter_Iio, Set.inter_comm]
    exact inter_mem_nhdsWithin _ (Ioi_mem_nhds (by linarith))
  refine (accelAt_tendsto_left cfg i t).congr'
    (Filter.eventuallyEq_of_mem hmem fun s hs ↦ ?_)
  exact (eulerAccel_posAt cfg i (by linarith [hs.1])).symm

/-! ### Support, Integrability, and Conditional Expectation Helpers -/

/-- When `X₀` has law `initialMassMeasure cfg`, `X₀ ω` lies in `{cfg.pos j | j : Fin N}` for
`ℙ`-almost every `ω`. -/
theorem ae_exists_pos_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    ∀ᵐ ω ∂ℙ, ∃ j : Fin N, cfg.pos j = X₀ ω := by
  let S : Set ℝ := ↑(Finset.univ.image cfg.pos)
  have hS_meas : MeasurableSet S := (Finset.finite_toSet _).isClosed.measurableSet
  have hzero : ℙ (X₀ ⁻¹' Sᶜ) = 0 := by
    rw [← Measure.map_apply hX₀_meas hS_meas.compl, hX₀_law, initialMassMeasure_def,
      measure_finset_sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_not : cfg.pos j ∉ Sᶜ := by
      simp [S]
    simp [smul_apply, Measure.dirac_apply' _ hS_meas.compl, hj_not]
  rw [ae_iff]
  have heq : {ω : Ω | ¬ ∃ j : Fin N, cfg.pos j = X₀ ω} = X₀ ⁻¹' Sᶜ := by
    ext ω
    simp [S]
  rwa [heq]

private lemma integrable_of_ae_pos_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    {H : Ω → ℝ} (hH_meas : AEStronglyMeasurable H ℙ)
    (h : Fin N → ℝ) (hh : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j → H ω = h j) :
    Integrable H ℙ := by
  refine Integrable.of_bound hH_meas (∑ j : Fin N, |h j|) ?_
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law, hh] with ω ⟨j, hj⟩ hhω
  rw [hhω j hj.symm, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (h k)) (Finset.mem_univ j)

private lemma integrable_initialVelFn_comp {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    Integrable (fun ω ↦ initialVelFn cfg (X₀ ω)) ℙ := by
  have hae : (fun ω ↦ initialVelFn cfg (X₀ ω)) =ᵐ[ℙ] (fun ω ↦ flowVel cfg (X₀ ω) 0) := by
    filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨j, hj⟩
    rw [← hj, initialVelFn_pos, flowVel_zero]
  have hmeas : AEStronglyMeasurable (fun ω ↦ initialVelFn cfg (X₀ ω)) ℙ :=
    ((measurable_flowVel cfg 0).comp hX₀_meas).aestronglyMeasurable.congr hae.symm
  exact integrable_of_ae_pos_eq cfg ℙ hX₀_meas hX₀_law hmeas cfg.vel
    (Filter.Eventually.of_forall fun ω j hj ↦ by rw [hj, initialVelFn_pos])

private lemma integrable_initialAccelFn_comp {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    Integrable (fun ω ↦ initialAccelFn cfg (X₀ ω)) ℙ := by
  have hae : (fun ω ↦ initialAccelFn cfg (X₀ ω)) =ᵐ[ℙ] (fun ω ↦ flowAccel cfg (X₀ ω) 0) := by
    filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨j, hj⟩
    rw [← hj, initialAccelFn_pos, flowAccel_zero]
  have hmeas : AEStronglyMeasurable (fun ω ↦ initialAccelFn cfg (X₀ ω)) ℙ :=
    ((measurable_flowAccel cfg 0).comp hX₀_meas).aestronglyMeasurable.congr hae.symm
  exact integrable_of_ae_pos_eq cfg ℙ hX₀_meas hX₀_law hmeas cfg.accel
    (Filter.Eventually.of_forall fun ω j hj ↦ by rw [hj, initialAccelFn_pos])

private lemma integrable_X₀ {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    Integrable X₀ ℙ :=
  integrable_of_ae_pos_eq cfg ℙ hX₀_meas hX₀_law hX₀_meas.aestronglyMeasurable cfg.pos
    (Filter.Eventually.of_forall fun _ _ hj ↦ hj)

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (hint s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma setIntegral_preimage_eq_sum_of_ae_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (y : Fin N → ℝ)
    (hy : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j → Y ω = y j)
    {H : Ω → ℝ} (_ : Integrable H ℙ) (h : Fin N → ℝ)
    (hh : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j → H ω = h j)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ ω in Y ⁻¹' A, H ω ∂ℙ =
      ∑ j : Fin N, Set.indicator A (fun _ ↦ cfg.mass j * h j) (y j) := by
  classical
  rw [← integral_indicator (hY_meas hA)]
  let ind : Fin N → Ω → ℝ := fun j ↦ {ω' : Ω | X₀ ω' = cfg.pos j}.indicator (fun _ ↦ (1 : ℝ))
  have hae : (Y ⁻¹' A).indicator H =ᵐ[ℙ]
      fun ω ↦ ∑ j : Fin N, (if y j ∈ A then h j else 0) * ind j ω := by
    filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law, hy, hh] with ω ⟨j₀, hj₀⟩ hyω hhω
    simp only [Set.indicator_apply, Set.mem_preimage, hyω j₀ hj₀.symm, hhω j₀ hj₀.symm]
    have hind : ∀ j : Fin N, ind j ω = if j₀ = j then (1 : ℝ) else 0 := by
      intro j
      simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq, ← hj₀,
        cfg.strictMono_pos.injective.eq_iff]
    simp_rw [hind, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ j₀ (fun j ↦ if y j ∈ A then h j else 0)]
    simp
  rw [integral_congr_ae hae]
  have hint_ind : ∀ j : Fin N, Integrable (fun ω ↦ (if y j ∈ A then h j else 0) * ind j ω) ℙ := by
    intro j
    have hm : MeasurableSet {ω' : Ω | X₀ ω' = cfg.pos j} :=
      hX₀_meas (measurableSet_singleton (cfg.pos j))
    exact ((integrableOn_const (measure_ne_top ℙ _)).integrable_indicator hm).const_mul _
  rw [integral_finset_sum_fun Finset.univ fun j _ ↦ hint_ind j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  have hm : MeasurableSet (X₀ ⁻¹' {cfg.pos j}) := hX₀_meas (measurableSet_singleton (cfg.pos j))
  have hind_int : ∫ ω, ind j ω ∂ℙ = cfg.mass j := by
    change ∫ ω, (X₀ ⁻¹' {cfg.pos j}).indicator (fun _ ↦ (1 : ℝ)) ω ∂ℙ = cfg.mass j
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, ← Measure.map_apply hX₀_meas (measurableSet_singleton (cfg.pos j)),
      hX₀_law, initialMassMeasure_def, measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (cfg.pos j)), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply]
    rw [ENNReal.toReal_sum fun k _ ↦ by by_cases hk : cfg.pos k = cfg.pos j <;> simp [hk]]
    simp only [cfg.strictMono_pos.injective.eq_iff, mul_ite, mul_one, mul_zero,
      apply_ite ENNReal.toReal, ENNReal.toReal_ofReal (cfg.pos_mass _).le, ENNReal.toReal_zero]
    rw [Finset.sum_ite_eq' Finset.univ j cfg.mass]
    simp
  rw [hind_int, Set.indicator_apply]
  by_cases hyj : y j ∈ A <;> simp [hyj, mul_comm]

/-- Conditional expectation identity for any `σ(Y)`-measurable discrete functional whose fiber
averages match those of an integrable random variable `Z`. -/
theorem ae_eq_condExp_of_fiber_avg {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (y : Fin N → ℝ)
    (hy : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j → Y ω = y j)
    (g : ℝ → ℝ) (hg_meas : Measurable g)
    (Z : Ω → ℝ) (hZ_int : Integrable Z ℙ) (z : Fin N → ℝ)
    (hz : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j → Z ω = z j)
    (havg : ∀ c ∈ Finset.univ.image y,
      (∑ j ∈ Finset.univ.filter (fun j ↦ y j = c), cfg.mass j) * g c =
        ∑ j ∈ Finset.univ.filter (fun j ↦ y j = c), cfg.mass j * z j) :
    (fun ω ↦ g (Y ω)) =ᵐ[ℙ] ℙ[Z | MeasurableSpace.comap Y inferInstance] := by
  classical
  have hm : MeasurableSpace.comap Y inferInstance ≤ _ := hY_meas.comap_le
  have hgY_meas : Measurable[MeasurableSpace.comap Y inferInstance] (fun ω ↦ g (Y ω)) :=
    hg_meas.comp (Measurable.of_comap_le le_rfl)
  have hgY_int : Integrable (fun ω ↦ g (Y ω)) ℙ :=
    integrable_of_ae_pos_eq cfg ℙ hX₀_meas hX₀_law (hgY_meas.mono hm le_rfl).aestronglyMeasurable
      (fun j ↦ g (y j)) (by filter_upwards [hy] with ω hyω j hj; rw [hyω j hj])
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hZ_int
    (fun _ _ _ ↦ hgY_int.integrableOn) (fun s hs _ ↦ ?_) hgY_meas.aestronglyMeasurable
  rcases hs with ⟨A, hA, rfl⟩
  rw [setIntegral_preimage_eq_sum_of_ae_eq cfg ℙ hX₀_meas hX₀_law hY_meas y hy hgY_int
      (fun j ↦ g (y j)) (by filter_upwards [hy] with ω hyω j hj; rw [hyω j hj]) hA,
    setIntegral_preimage_eq_sum_of_ae_eq cfg ℙ hX₀_meas hX₀_law hY_meas y hy hZ_int z hz hA]
  have hmaps : Set.MapsTo y (Finset.univ : Finset (Fin N)) (Finset.univ.image y) :=
    fun j hj ↦ Finset.mem_image.mpr ⟨j, hj, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun j ↦ Set.indicator A (fun _ ↦ cfg.mass j * g (y j)) (y j)),
    ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun j ↦ Set.indicator A (fun _ ↦ cfg.mass j * z j) (y j))]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  by_cases hcA : c ∈ A
  · have hL : ∑ j ∈ Finset.univ.filter (fun j ↦ y j = c),
        Set.indicator A (fun _ ↦ cfg.mass j * g (y j)) (y j) =
        (∑ j ∈ Finset.univ.filter (fun j ↦ y j = c), cfg.mass j) * g c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
      simp [hcA]
    have hR : ∑ j ∈ Finset.univ.filter (fun j ↦ y j = c),
        Set.indicator A (fun _ ↦ cfg.mass j * z j) (y j) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ y j = c), cfg.mass j * z j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
      simp [hcA]
    rw [hL, hR, havg c hc]
  · have hL : ∑ j ∈ Finset.univ.filter (fun j ↦ y j = c),
        Set.indicator A (fun _ ↦ cfg.mass j * g (y j)) (y j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; simp [hcA]
    have hR : ∑ j ∈ Finset.univ.filter (fun j ↦ y j = c),
        Set.indicator A (fun _ ↦ cfg.mass j * z j) (y j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; simp [hcA]
    rw [hL, hR]

/-- Conditional expectation identity for any `σ(X_t)`-measurable discrete functional whose value on
each cluster `B` at time `t` equals the `cfg.mass`-weighted average of `z` over `B`. -/
theorem ae_eq_condExp_of_cluster_const {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) (g : ℝ → ℝ) (hg_meas : Measurable g)
    (Z : Ω → ℝ) (hZ_int : Integrable Z ℙ) (z : Fin N → ℝ)
    (hz : ∀ᵐ ω ∂ℙ, ∀ i : Fin N, X₀ ω = cfg.pos i → Z ω = z i)
    (havg : ∀ B ∈ (clusterPartitionAt cfg t).blocks,
      g (blockPos cfg B t) =
        (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * z j) / blockMass cfg B) :
    (fun ω ↦ g (flowPos cfg (X₀ ω) t)) =ᵐ[ℙ]
      ℙ[Z | MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] := by
  classical
  let Xt : Ω → ℝ := fun ω ↦ flowPos cfg (X₀ ω) t
  have hXt_meas : Measurable Xt := (measurable_flowPos cfg t).comp hX₀_meas
  have hXt_ae : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j → Xt ω = posAt cfg j t :=
    Filter.Eventually.of_forall fun ω j hj ↦ by simp [Xt, hj]
  have hm : MeasurableSpace.comap Xt inferInstance ≤ _ := hXt_meas.comap_le
  have hgX_meas : Measurable[MeasurableSpace.comap Xt inferInstance] (fun ω ↦ g (Xt ω)) :=
    hg_meas.comp (Measurable.of_comap_le le_rfl)
  have hgX_int : Integrable (fun ω ↦ g (Xt ω)) ℙ :=
    integrable_of_ae_pos_eq cfg ℙ hX₀_meas hX₀_law (hgX_meas.mono hm le_rfl).aestronglyMeasurable
      (fun j ↦ g (posAt cfg j t)) (Filter.Eventually.of_forall fun ω j hj ↦ by simp [Xt, hj])
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hZ_int
    (fun _ _ _ ↦ hgX_int.integrableOn) (fun s hs _ ↦ ?_) hgX_meas.aestronglyMeasurable
  rcases hs with ⟨A, hA, rfl⟩
  rw [setIntegral_preimage_eq_sum_of_ae_eq cfg ℙ hX₀_meas hX₀_law hXt_meas (fun j ↦ posAt cfg j t)
      hXt_ae hgX_int (fun j ↦ g (posAt cfg j t))
      (Filter.Eventually.of_forall fun ω j hj ↦ by simp [Xt, hj]) hA,
    setIntegral_preimage_eq_sum_of_ae_eq cfg ℙ hX₀_meas hX₀_law hXt_meas (fun j ↦ posAt cfg j t)
      hXt_ae hZ_int z hz hA]
  set P := clusterPartitionAt cfg t
  rw [← partition_sum_eq P
      (fun j ↦ Set.indicator A (fun _ ↦ cfg.mass j * g (posAt cfg j t)) (posAt cfg j t)),
    ← partition_sum_eq P (fun j ↦ Set.indicator A (fun _ ↦ cfg.mass j * z j) (posAt cfg j t))]
  refine congrArg List.sum (List.map_congr_left fun B hB ↦ ?_)
  have hpos_B : ∀ j ∈ Finset.Icc B.left B.right, posAt cfg j t = blockPos cfg B t := by
    intro j hj
    rw [posAt_def, clusterOf_def,
      ← P.eq_blockOf_of_mem hB (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]
  by_cases hBA : blockPos cfg B t ∈ A
  · have hL : ∑ j ∈ Finset.Icc B.left B.right,
        Set.indicator A (fun _ ↦ cfg.mass j * g (posAt cfg j t)) (posAt cfg j t) =
        blockMass cfg B * g (blockPos cfg B t) := by
      rw [blockMass_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hpos_B j hj]
      simp [hBA]
    have hR : ∑ j ∈ Finset.Icc B.left B.right,
        Set.indicator A (fun _ ↦ cfg.mass j * z j) (posAt cfg j t) =
        ∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * z j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hpos_B j hj]
      simp [hBA]
    rw [hL, hR, havg B hB, mul_div_cancel₀ _ (blockMass_pos cfg B).ne']
  · have hL : ∑ j ∈ Finset.Icc B.left B.right,
        Set.indicator A (fun _ ↦ cfg.mass j * g (posAt cfg j t)) (posAt cfg j t) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hpos_B j hj]; simp [hBA]
    have hR : ∑ j ∈ Finset.Icc B.left B.right,
        Set.indicator A (fun _ ↦ cfg.mass j * z j) (posAt cfg j t) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hpos_B j hj]; simp [hBA]
    rw [hL, hR]

/-! ### Proposition 4.1: Generalized Dermoune Equation -/

/-- Pointwise path regularity along a single particle `i : Fin N`: absolute continuity of position
on `[0, b]`, càdlàg regularity of Eulerian velocity and acceleration on `(0, ∞)` and `[0, ∞)`,
and right-continuity of all three processes at `t = 0`. -/
theorem particle_path_regularity {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) :
    (∀ b ≥ 0, AbsolutelyContinuousOnInterval (fun t ↦ posAt cfg i t) 0 b) ∧
    IsCadlag (fun t : Set.Ioi (0 : ℝ) ↦ eulerVel cfg (posAt cfg i t) t) ∧
    IsCadlag (fun t : Set.Ioi (0 : ℝ) ↦ eulerAccel cfg (posAt cfg i t) t) ∧
    IsCadlag (fun t : Set.Ici (0 : ℝ) ↦ eulerVel cfg (posAt cfg i t) t) ∧
    IsCadlag (fun t : Set.Ici (0 : ℝ) ↦ eulerAccel cfg (posAt cfg i t) t) ∧
    ContinuousWithinAt (fun t ↦ posAt cfg i t) (Set.Ici 0) 0 ∧
    ContinuousWithinAt (fun t ↦ eulerVel cfg (posAt cfg i t) t) (Set.Ici 0) 0 ∧
    ContinuousWithinAt (fun t ↦ eulerAccel cfg (posAt cfg i t) t) (Set.Ici 0) 0 := by
  refine ⟨fun b hb ↦ posAt_absolutelyContinuousOnInterval cfg i b hb,
    isCadlag_subtype_Ioi (fun t ht ↦ eulerVel_continuousWithinAt_Ici cfg i ht)
      (fun t ht ↦ ⟨velLeftAt cfg i t, eulerVel_tendsto_left cfg i ht⟩),
    isCadlag_subtype_Ioi (fun t ht ↦ eulerAccel_continuousWithinAt_Ici cfg i ht)
      (fun t ht ↦ ⟨accelLeftAt cfg i t, eulerAccel_tendsto_left cfg i ht⟩),
    isCadlag_subtype_Ici (fun t ht ↦ eulerVel_continuousWithinAt_Ici cfg i ht)
      (fun t ht ↦ ⟨velLeftAt cfg i t, eulerVel_tendsto_left cfg i ht⟩),
    isCadlag_subtype_Ici (fun t ht ↦ eulerAccel_continuousWithinAt_Ici cfg i ht)
      (fun t ht ↦ ⟨accelLeftAt cfg i t, eulerAccel_tendsto_left cfg i ht⟩),
    (posAt_continuous cfg i).continuousWithinAt,
    eulerVel_continuousWithinAt_Ici cfg i le_rfl,
    eulerAccel_continuousWithinAt_Ici cfg i le_rfl⟩

/-- Proposition 4.1 (path regularity): for `X_t := φ(X₀, t)`, `ℙ`-almost every sample path of
`X` is absolutely continuous on `[0, b]` for all `b ≥ 0`, the Eulerian velocity and acceleration
processes `t ↦ u(X_t, t)` and `t ↦ γ(X_t, t)` are càdlàg on `(0, ∞)` and `[0, ∞)`, and all
three processes are right-continuous at `0`. -/
theorem dermoune_path_regularity {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    ∀ᵐ ω ∂ℙ,
      (∀ b ≥ 0, AbsolutelyContinuousOnInterval (fun t ↦ flowPos cfg (X₀ ω) t) 0 b) ∧
      IsCadlag (fun t : Set.Ioi (0 : ℝ) ↦ eulerVel cfg (flowPos cfg (X₀ ω) t) t) ∧
      IsCadlag (fun t : Set.Ioi (0 : ℝ) ↦ eulerAccel cfg (flowPos cfg (X₀ ω) t) t) ∧
      IsCadlag (fun t : Set.Ici (0 : ℝ) ↦ eulerVel cfg (flowPos cfg (X₀ ω) t) t) ∧
      IsCadlag (fun t : Set.Ici (0 : ℝ) ↦ eulerAccel cfg (flowPos cfg (X₀ ω) t) t) ∧
      ContinuousWithinAt (fun t ↦ flowPos cfg (X₀ ω) t) (Set.Ici 0) 0 ∧
      ContinuousWithinAt (fun t ↦ eulerVel cfg (flowPos cfg (X₀ ω) t) t) (Set.Ici 0) 0 ∧
      ContinuousWithinAt (fun t ↦ eulerAccel cfg (flowPos cfg (X₀ ω) t) t) (Set.Ici 0) 0 := by
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨i, hi⟩
  simpa only [← hi, flowPos_pos] using particle_path_regularity cfg i

/-- Global càdlàg regularity on `ℝ` of the Lagrangian flow velocity `t ↦ flowVel cfg (X₀ ω) t`
for `ℙ`-almost every `ω`. -/
theorem dermoune_flowVel_isCadlag {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    ∀ᵐ ω ∂ℙ, IsCadlag (fun t : ℝ ↦ flowVel cfg (X₀ ω) t) := by
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨i, hi⟩
  have hfun : (fun t : ℝ ↦ flowVel cfg (X₀ ω) t) = velAt cfg i := by
    ext t
    rw [← hi, flowVel_pos]
  rw [hfun]
  exact ⟨fun t ↦ (velAt_continuousWithinAt_Ici cfg i t).mono Set.Ioi_subset_Ici_self,
    fun t ↦ ⟨velLeftAt cfg i t, velAt_tendsto_left cfg i t⟩⟩

/-- Global càdlàg regularity on `ℝ` of the Lagrangian flow acceleration
`t ↦ flowAccel cfg (X₀ ω) t` for `ℙ`-almost every `ω`. -/
theorem dermoune_flowAccel_isCadlag {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    ∀ᵐ ω ∂ℙ, IsCadlag (fun t : ℝ ↦ flowAccel cfg (X₀ ω) t) := by
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨i, hi⟩
  have hfun : (fun t : ℝ ↦ flowAccel cfg (X₀ ω) t) = accelAt cfg i := by
    ext t
    rw [← hi, flowAccel_pos]
  rw [hfun]
  exact ⟨fun t ↦ (accelAt_continuousWithinAt_Ici cfg i t).mono Set.Ioi_subset_Ici_self,
    fun t ↦ ⟨accelLeftAt cfg i t, accelAt_tendsto_left cfg i t⟩⟩

/-- Proposition 4.1 (unnumbered position conditional expectation): for all `t : ℝ`,
`X_t = 𝔼[X₀ + t u₀(X₀) + (1 / 2) t^2 γ₀(X₀) | X_t]` `ℙ`-almost surely. -/
theorem dermoune_condExp_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) :
    (fun ω ↦ flowPos cfg (X₀ ω) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ X₀ ω + t * initialVelFn cfg (X₀ ω) +
        (1 / 2 : ℝ) * t ^ 2 * initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] := by
  have hX₀_int := integrable_X₀ cfg ℙ hX₀_meas hX₀_law
  have hu₀_int := integrable_initialVelFn_comp cfg ℙ hX₀_meas hX₀_law
  have hγ₀_int := integrable_initialAccelFn_comp cfg ℙ hX₀_meas hX₀_law
  have hZ_int : Integrable (fun ω ↦ X₀ ω + t * initialVelFn cfg (X₀ ω) +
      (1 / 2 : ℝ) * t ^ 2 * initialAccelFn cfg (X₀ ω)) ℙ :=
    (hX₀_int.add (hu₀_int.const_mul t)).add (hγ₀_int.const_mul ((1 / 2 : ℝ) * t ^ 2))
  refine ae_eq_condExp_of_cluster_const cfg ℙ hX₀_meas hX₀_law t id measurable_id _ hZ_int
    (fun j ↦ cfg.pos j + t * cfg.vel j + (1 / 2 : ℝ) * t ^ 2 * cfg.accel j)
    (Filter.Eventually.of_forall fun ω j hj ↦ by simp [hj])
    fun B _ ↦ by simp [blockPos_def]

/-- Proposition 4.1 (`Eq4`, Eulerian velocity conditional expectation): for all `t ≥ 0`,
`u(X_t, t) = 𝔼[u₀(X₀) + t γ₀(X₀) | X_t]` `ℙ`-almost surely. -/
theorem dermoune_condExp_vel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) (ht : 0 ≤ t) :
    (fun ω ↦ eulerVel cfg (flowPos cfg (X₀ ω) t) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ initialVelFn cfg (X₀ ω) + t * initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] := by
  have hu₀_int := integrable_initialVelFn_comp cfg ℙ hX₀_meas hX₀_law
  have hγ₀_int := integrable_initialAccelFn_comp cfg ℙ hX₀_meas hX₀_law
  have hZ_int : Integrable (fun ω ↦ initialVelFn cfg (X₀ ω) + t * initialAccelFn cfg (X₀ ω)) ℙ :=
    hu₀_int.add (hγ₀_int.const_mul t)
  refine ae_eq_condExp_of_cluster_const cfg ℙ hX₀_meas hX₀_law t
    (fun x ↦ eulerVel cfg x t) (measurable_eulerVel cfg t) _ hZ_int
    (fun j ↦ cfg.vel j + t * cfg.accel j)
    (Filter.Eventually.of_forall fun ω j hj ↦ by simp [hj])
    fun B hB ↦ ?_
  have hBeq : B = clusterOf cfg B.left t := by
    rw [clusterOf_def]
    exact (clusterPartitionAt cfg t).eq_blockOf_of_mem hB le_rfl B.le
  rw [hBeq, ← posAt_def, eulerVel_posAt cfg B.left ht, velAt_def, ← hBeq, blockVel_def]

/-- Proposition 4.1 (`Eq6`, Eulerian acceleration conditional expectation): for all `t ≥ 0`,
`γ(X_t, t) = 𝔼[γ₀(X₀) | X_t]` `ℙ`-almost surely. -/
theorem dermoune_condExp_accel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) (ht : 0 ≤ t) :
    (fun ω ↦ eulerAccel cfg (flowPos cfg (X₀ ω) t) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] := by
  have hγ₀_int := integrable_initialAccelFn_comp cfg ℙ hX₀_meas hX₀_law
  refine ae_eq_condExp_of_cluster_const cfg ℙ hX₀_meas hX₀_law t
    (fun x ↦ eulerAccel cfg x t) (measurable_eulerAccel cfg t) _ hγ₀_int cfg.accel
    (Filter.Eventually.of_forall fun ω j hj ↦ by simp [hj])
    fun B hB ↦ ?_
  have hBeq : B = clusterOf cfg B.left t := by
    rw [clusterOf_def]
    exact (clusterPartitionAt cfg t).eq_blockOf_of_mem hB le_rfl B.le
  rw [hBeq, ← posAt_def, eulerAccel_posAt cfg B.left ht, accelAt_def, ← hBeq, blockAccel_def]

/-- Proposition 4.1 (`Eq3`, generalized Dermoune equation for position): for all `t ≥ 0`, `X` has
right-hand derivative `u(X_t, t)` `ℙ`-almost surely and
`u(X_t, t) = 𝔼[u₀(X₀) + t γ₀(X₀) | X_t]` `ℙ`-almost surely. -/
theorem dermoune_right_deriv_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ᵐ ω ∂ℙ, HasDerivWithinAt (fun s ↦ flowPos cfg (X₀ ω) s)
      (eulerVel cfg (flowPos cfg (X₀ ω) t) t) (Set.Ici t) t) ∧
    (fun ω ↦ eulerVel cfg (flowPos cfg (X₀ ω) t) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ initialVelFn cfg (X₀ ω) + t * initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] := by
  refine ⟨?_, dermoune_condExp_vel cfg ℙ hX₀_meas hX₀_law t ht⟩
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨i, hi⟩
  have hfun : (fun s ↦ flowPos cfg (X₀ ω) s) = posAt cfg i := by
    ext s
    rw [← hi, flowPos_pos]
  rw [hfun, ← hi, flowPos_pos, eulerVel_posAt cfg i ht]
  exact posAt_hasDerivWithinAt_Ici cfg i t

/-- Combined conditional-expectation form of `dermoune_right_deriv_pos` (`Eq3`):
`∂₊ X_t / ∂t = 𝔼[u₀(X₀) + t γ₀(X₀) | X_t]` `ℙ`-almost surely for `t ≥ 0`. -/
theorem dermoune_right_deriv_pos_condExp {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ℙ, HasDerivWithinAt (fun s ↦ flowPos cfg (X₀ ω) s)
      (ℙ[fun ω' ↦ initialVelFn cfg (X₀ ω') + t * initialAccelFn cfg (X₀ ω') |
        MeasurableSpace.comap (fun ω' ↦ flowPos cfg (X₀ ω') t) inferInstance] ω)
      (Set.Ici t) t := by
  obtain ⟨hderiv, hcond⟩ := dermoune_right_deriv_pos cfg ℙ hX₀_meas hX₀_law t ht
  filter_upwards [hderiv, hcond] with ω h1 h2
  exact h2 ▸ h1

/-- Proposition 4.1 (`Eq5`, generalized Dermoune equation for velocity): for all `t ≥ 0`,
`s ↦ u(X_s, s)` has right-hand derivative `γ(X_t, t)` `ℙ`-almost surely and
`γ(X_t, t) = 𝔼[γ₀(X₀) | X_t]` `ℙ`-almost surely. -/
theorem dermoune_right_deriv_vel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ᵐ ω ∂ℙ, HasDerivWithinAt (fun s ↦ eulerVel cfg (flowPos cfg (X₀ ω) s) s)
      (eulerAccel cfg (flowPos cfg (X₀ ω) t) t) (Set.Ici t) t) ∧
    (fun ω ↦ eulerAccel cfg (flowPos cfg (X₀ ω) t) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] := by
  refine ⟨?_, dermoune_condExp_accel cfg ℙ hX₀_meas hX₀_law t ht⟩
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨i, hi⟩
  rw [← hi, flowPos_pos, eulerAccel_posAt cfg i ht]
  refine (velAt_hasDerivWithinAt_Ici cfg i t).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ ?_) ?_
  · rw [flowPos_pos, eulerVel_posAt cfg i (le_trans ht hs)]
  · rw [flowPos_pos, eulerVel_posAt cfg i ht]

/-- Combined conditional-expectation form of `dermoune_right_deriv_vel` (`Eq5`):
`∂₊ u(X_t, t) / ∂t = 𝔼[γ₀(X₀) | X_t]` `ℙ`-almost surely for `t ≥ 0`. -/
theorem dermoune_right_deriv_vel_condExp {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ℙ, HasDerivWithinAt (fun s ↦ eulerVel cfg (flowPos cfg (X₀ ω) s) s)
      (ℙ[fun ω' ↦ initialAccelFn cfg (X₀ ω') |
        MeasurableSpace.comap (fun ω' ↦ flowPos cfg (X₀ ω') t) inferInstance] ω)
      (Set.Ici t) t := by
  obtain ⟨hderiv, hcond⟩ := dermoune_right_deriv_vel cfg ℙ hX₀_meas hX₀_law t ht
  filter_upwards [hderiv, hcond] with ω h1 h2
  exact h2 ▸ h1

/-- Canonical instantiation of Proposition 4.1 on `(ℝ, initialMassMeasure cfg, id)` verifying
joint satisfiability on any probability configuration. -/
theorem dermoune_canonical_witness {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (hprob : IsProbabilityConfig cfg) (t : ℝ) (ht : 0 ≤ t) :
    have : IsProbabilityMeasure (initialMassMeasure cfg) :=
      isProbabilityMeasure_initialMassMeasure cfg hprob
    (∀ᵐ x ∂(initialMassMeasure cfg),
      HasDerivWithinAt (fun s ↦ flowPos cfg x s)
        (eulerVel cfg (flowPos cfg x t) t) (Set.Ici t) t) ∧
    (fun x ↦ eulerVel cfg (flowPos cfg x t) t) =ᵐ[initialMassMeasure cfg]
      (initialMassMeasure cfg)[fun x ↦ initialVelFn cfg x + t * initialAccelFn cfg x |
        MeasurableSpace.comap (fun x ↦ flowPos cfg x t) inferInstance] ∧
    (∀ᵐ x ∂(initialMassMeasure cfg),
      HasDerivWithinAt (fun s ↦ eulerVel cfg (flowPos cfg x s) s)
        (eulerAccel cfg (flowPos cfg x t) t) (Set.Ici t) t) ∧
    (fun x ↦ eulerAccel cfg (flowPos cfg x t) t) =ᵐ[initialMassMeasure cfg]
      (initialMassMeasure cfg)[fun x ↦ initialAccelFn cfg x |
        MeasurableSpace.comap (fun x ↦ flowPos cfg x t) inferInstance] := by
  have : IsProbabilityMeasure (initialMassMeasure cfg) :=
    isProbabilityMeasure_initialMassMeasure cfg hprob
  have h1 := dermoune_right_deriv_pos cfg (initialMassMeasure cfg)
    measurable_id Measure.map_id t ht
  have h2 := dermoune_right_deriv_vel cfg (initialMassMeasure cfg)
    measurable_id Measure.map_id t ht
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Non-vacuity witness instantiating Proposition 4.1 on the colliding two-particle
configuration `twoParticleCollisionConfig`. -/
theorem dermoune_twoParticle_witness (t : ℝ) (ht : 0 ≤ t) :
    have : IsProbabilityMeasure (initialMassMeasure twoParticleCollisionConfig) :=
      isProbabilityMeasure_initialMassMeasure
        twoParticleCollisionConfig twoParticleCollisionConfig_isProbability
    (∀ᵐ x ∂(initialMassMeasure twoParticleCollisionConfig),
      HasDerivWithinAt (fun s ↦ flowPos twoParticleCollisionConfig x s)
        (eulerVel twoParticleCollisionConfig (flowPos twoParticleCollisionConfig x t) t)
        (Set.Ici t) t) ∧
    (∀ᵐ x ∂(initialMassMeasure twoParticleCollisionConfig),
      HasDerivWithinAt (fun s ↦ eulerVel twoParticleCollisionConfig
          (flowPos twoParticleCollisionConfig x s) s)
        (eulerAccel twoParticleCollisionConfig (flowPos twoParticleCollisionConfig x t) t)
        (Set.Ici t) t) := by
  have h := dermoune_canonical_witness
    twoParticleCollisionConfig twoParticleCollisionConfig_isProbability t ht
  exact ⟨h.1, h.2.2.1⟩

/-! ### Remark 4.2: Unaccelerated Specialization (`γ₀ ≡ 0`) -/

/-- When `cfg.accel = 0`, `blockAccel cfg B = 0` for every cluster block `B`. -/
theorem blockAccel_eq_zero_of_accel_eq_zero {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (haccel : cfg.accel = 0) (B : ClusterBlock N) :
    blockAccel cfg B = 0 := by
  rw [blockAccel_def]
  simp [haccel]

/-- When `cfg.accel = 0`, `accelAt cfg i t = 0` for all `i` and `t`. -/
theorem accelAt_eq_zero_of_accel_eq_zero {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (haccel : cfg.accel = 0) (i : Fin N) (t : ℝ) :
    accelAt cfg i t = 0 := by
  rw [accelAt_def, blockAccel_eq_zero_of_accel_eq_zero cfg haccel]

/-- When `cfg.accel = 0`, the Eulerian acceleration field `eulerAccel cfg x t` vanishes
identically on `ℝ × ℝ`. -/
theorem eulerAccel_eq_zero_of_accel_eq_zero {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (haccel : cfg.accel = 0) (x t : ℝ) :
    eulerAccel cfg x t = 0 := by
  rw [eulerAccel_def]
  split_ifs
  · exact accelAt_eq_zero_of_accel_eq_zero cfg haccel _ t
  · rfl

/-- Remark 4.2: when `cfg.accel = 0`, `eulerAccel cfg x t = 0` everywhere,
`dermoune_right_deriv_pos` reduces to `∂₊ X_t / ∂t = 𝔼[u₀(X₀) | X_t]` `ℙ`-almost surely,
`dermoune_condExp_vel` reduces to `u(X_t, t) = 𝔼[u₀(X₀) | X_t]` `ℙ`-almost surely, and
`∂₊ u(X_t, t) / ∂t = 0` `ℙ`-almost surely for all `t ≥ 0`. -/
theorem dermoune_unaccelerated_remark {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (haccel : cfg.accel = 0)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ x s : ℝ, eulerAccel cfg x s = 0) ∧
    (∀ᵐ ω ∂ℙ, HasDerivWithinAt (fun s ↦ flowPos cfg (X₀ ω) s)
      (ℙ[fun ω' ↦ initialVelFn cfg (X₀ ω') |
        MeasurableSpace.comap (fun ω' ↦ flowPos cfg (X₀ ω') t) inferInstance] ω)
      (Set.Ici t) t) ∧
    ((fun ω ↦ eulerVel cfg (flowPos cfg (X₀ ω) t) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ initialVelFn cfg (X₀ ω) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance]) ∧
    (∀ᵐ ω ∂ℙ, HasDerivWithinAt (fun s ↦ eulerVel cfg (flowPos cfg (X₀ ω) s) s)
      0 (Set.Ici t) t) := by
  have heuler0 : ∀ x s : ℝ, eulerAccel cfg x s = 0 :=
    eulerAccel_eq_zero_of_accel_eq_zero cfg haccel
  have hcond_eq :
      ℙ[fun ω ↦ initialVelFn cfg (X₀ ω) + t * initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] =ᵐ[ℙ]
      ℙ[fun ω ↦ initialVelFn cfg (X₀ ω) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] := by
    refine condExp_congr_ae ?_
    filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨j, hj⟩
    have hj0 : cfg.accel j = 0 := congrFun haccel j
    rw [← hj, initialAccelFn_pos, hj0, mul_zero, add_zero]
  obtain ⟨hderiv_pos, hcond_vel⟩ := dermoune_right_deriv_pos cfg ℙ hX₀_meas hX₀_law t ht
  obtain ⟨hderiv_vel, _⟩ := dermoune_right_deriv_vel cfg ℙ hX₀_meas hX₀_law t ht
  have hcond_vel' : (fun ω ↦ eulerVel cfg (flowPos cfg (X₀ ω) t) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ initialVelFn cfg (X₀ ω) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) t) inferInstance] :=
    hcond_vel.trans hcond_eq
  refine ⟨heuler0, ?_, hcond_vel', ?_⟩
  · filter_upwards [hderiv_pos, hcond_vel'] with ω h1 h2
    exact h2 ▸ h1
  · filter_upwards [hderiv_vel] with ω h1
    simpa only [heuler0] using h1

end Papers.arxiv_2509_07207

end
