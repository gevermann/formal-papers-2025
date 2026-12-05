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
public import Mathlib.Probability.CondVar
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Velocity-Space Kinematic Processes, Conditional Fields, and Congestion Variance

Formalization of the velocity-space definitions, Lemma 5.4, and Remark 5.7 of Subsection 5.2
(`arXiv:2509.07207`, Section 5.2): velocity-space kinematic and conditional processes, the
discrete velocity mass distributions `μ(·, t)` and `μ⁻(·, t)`, conditional acceleration fields
`w(x, t)` and `w⁻(x, t)`, and the congestion-like conditional variance coefficient
`a(x, t) = Var[Γ_t | V_t = x]`.

## Main declarations
- `velProcess`, `velLeftProcess`, `accelProcess`, `accelLeftProcess`: Eulerian/Lagrangian
  velocity and acceleration processes and their left limits along `X_t = φ(X₀, t)`.
- `velMassMeasure`, `velLeftMassMeasure`, `velInitMassMeasure`: velocity mass measures `μ(·, t)`,
  `μ⁻(·, t)`, and `μ₀`, together with pushforward identities `map_velProcess_eq_velMassMeasure`
  and `map_velLeftProcess_eq_velLeftMassMeasure`.
- `velCondAccel`, `velLeftCondAccel`, `velInitCondAccel`, `congestionCoeff`: conditional
  accelerations `w`, `w⁻`, `w₀` and congestion coefficient `a`.
- `velMassMeasure_weak_limits`, `velCondAccel_ae_eq_condExp`, `velLeftCondAccel_ae_eq_condExp`,
  `accelLeftProcess_ae_eq_condExp_shockFree`, `congestionCoeff_ae_eq_condVar`,
  `congestionCoeff_ae_eq_probCondVar`, `velCondAccel_eq_left_of_measure_eq`,
  `velMomentum_signedMeasure_limits`: Lemma 5.4.
- `congestionCoeff_zero_no_co_collision`, `no_co_collision_of_congestionCoeff_zero`,
  `congestionCoeff_delay_onset`, `congestionCoeff_initial_discontinuity_example`: Remark 5.7.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_07207

open MeasureTheory Filter Topology
open scoped Distributions BoundedContinuousFunction CompactlySupported ENNReal NNReal Interval

/-! ### Private Measure, Fiber-Average, and Partition-Sum Helpers -/

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (A : Set ℝ) : (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (f : ℝ → ℝ) (hint : ∀ j ∈ s, Integrable f (μ j)) : Integrable f (∑ j ∈ s, μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hint a (Finset.mem_insert_self a s)).add_measure
        (ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (f : ℝ → ℝ) (hint : ∀ j ∈ s, Integrable f (μ j)) :
    ∫ x, f x ∂(∑ j ∈ s, μ j) = ∑ j ∈ s, ∫ x, f x ∂(μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure
        (hint a (Finset.mem_insert_self a s)) (integrable_finset_sum_measure s μ f fun j hj ↦
        hint j (Finset.mem_insert_of_mem hj)), ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_finset_sum' {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ) (l : Filter α)
    (c : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (c i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_of_finite_support {f : ℝ → ℝ} (s : Finset ℝ)
    (hf : ∀ x : ℝ, x ∉ s → f x = 0) : Measurable f := by
  have heq : f = fun x ↦ ∑ y ∈ s, Set.indicator {y} (fun _ ↦ f y) x := by
    ext x; simp only [Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq s x f]; by_cases hx : x ∈ s <;> simp [hx, hf]
  rw [heq]
  exact Finset.measurable_sum s fun y _ ↦ measurable_const.indicator (measurableSet_singleton y)

private noncomputable def discreteMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (pts : Fin N → ℝ) : FiniteMeasure ℝ :=
  ⟨∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • Measure.dirac (pts j), ⟨by
    rw [measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.ofReal_lt_top⟩⟩

private lemma discreteMassMeasure_toMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (pts : Fin N → ℝ) :
    (discreteMassMeasure cfg pts : Measure ℝ) =
      ∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • Measure.dirac (pts j) := rfl

private lemma integrable_discreteMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (pts : Fin N → ℝ) (φ : ℝ → ℝ) :
    Integrable φ (discreteMassMeasure cfg pts : Measure ℝ) :=
  integrable_finset_sum_measure Finset.univ _ φ fun j _ ↦
    (integrable_dirac (by simp : ‖φ (pts j)‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_discreteMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (pts : Fin N → ℝ) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂(discreteMassMeasure cfg pts : Measure ℝ) = ∑ j : Fin N, cfg.mass j * φ (pts j) := by
  rw [discreteMassMeasure_toMeasure, integral_finset_sum_measure Finset.univ _ φ fun j _ ↦
    (integrable_dirac (by simp : ‖φ (pts j)‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (cfg.pos_mass j).le, integral_dirac,
    smul_eq_mul]

private lemma initialMassMeasure_singleton_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (j : Fin N) : ℙ (X₀ ⁻¹' {cfg.pos j}) = ENNReal.ofReal (cfg.mass j) := by
  rw [← Measure.map_apply hX₀_meas (measurableSet_singleton (cfg.pos j)), hX₀_law,
    initialMassMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton (cfg.pos j)), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, cfg.strictMono_pos.injective.eq_iff, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq' Finset.univ j (fun k ↦ ENNReal.ofReal (cfg.mass k)),
    Finset.mem_univ, ↓reduceIte]

private lemma map_eq_discreteMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (pts : Fin N → ℝ)
    (hY_ae : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j → Y ω = pts j) :
    ℙ.map Y = (discreteMassMeasure cfg pts : Measure ℝ) := by
  classical
  ext s hs
  rw [Measure.map_apply hY_meas hs, discreteMassMeasure_toMeasure, measure_finset_sum_apply]
  let idxSet : Finset (Fin N) := Finset.univ.filter (fun j ↦ pts j ∈ s)
  have hset : Y ⁻¹' s =ᵐ[ℙ] (⋃ j ∈ idxSet, X₀ ⁻¹' {cfg.pos j} : Set Ω) := by
    filter_upwards [(ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law).and hY_ae] with ω ⟨⟨j₀, hj₀⟩, hYω⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, idxSet, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_singleton_iff]
    rw [hYω j₀ hj₀.symm]
    exact ⟨fun h ↦ ⟨j₀, h, hj₀.symm⟩, fun ⟨j, hj, hxj⟩ ↦ by
      rwa [← cfg.strictMono_pos.injective (hxj.symm.trans hj₀.symm)]⟩
  rw [measure_congr hset, measure_biUnion_finset]
  · simp only [idxSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : pts j ∈ s <;>
      simp [hj, initialMassMeasure_singleton_pos cfg ℙ hX₀_meas hX₀_law j,
        Measure.dirac_apply' _ hs]
  · intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro ω hω₁ hω₂
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω₁ hω₂
    exact hij (cfg.strictMono_pos.injective (hω₁.symm.trans hω₂))
  · exact fun j _ ↦ hX₀_meas (measurableSet_singleton (cfg.pos j))

private noncomputable def fiberAvg {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (key val : Fin N → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if ∃ j : Fin N, key j = x then
    (∑ j ∈ Finset.univ.filter (fun j ↦ key j = x), cfg.mass j * val j) /
      (∑ j ∈ Finset.univ.filter (fun j ↦ key j = x), cfg.mass j)
  else 0

private lemma fiberAvg_filter_mass_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {key : Fin N → ℝ} {x : ℝ} (hx : ∃ j : Fin N, key j = x) :
    0 < ∑ j ∈ Finset.univ.filter (fun j ↦ key j = x), cfg.mass j :=
  let ⟨j, hj⟩ := hx
  Finset.sum_pos (fun k _ ↦ cfg.pos_mass k) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

private lemma fiberAvg_mul_mass {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (key val : Fin N → ℝ) (x : ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ key j = x), cfg.mass j) * fiberAvg cfg key val x =
      ∑ j ∈ Finset.univ.filter (fun j ↦ key j = x), cfg.mass j * val j := by
  classical
  unfold fiberAvg; split_ifs with hx
  · rw [mul_div_cancel₀ _ (fiberAvg_filter_mass_pos cfg hx).ne']
  · simp [Finset.filter_eq_empty_iff.mpr fun j _ hj ↦ hx ⟨j, hj⟩]

private lemma fiberAvg_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (key val : Fin N → ℝ) {x : ℝ}
    (hx : ¬ ∃ j : Fin N, key j = x) : fiberAvg cfg key val x = 0 := by
  classical
  unfold fiberAvg; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma measurable_fiberAvg {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (key val : Fin N → ℝ) :
    Measurable (fiberAvg cfg key val) := by
  classical
  exact measurable_of_finite_support (Finset.univ.image key) fun x hx ↦
    fiberAvg_of_not_exists cfg key val fun ⟨j, hj⟩ ↦
      hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)

private lemma fiberAvg_nonneg {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (key val : Fin N → ℝ) {x : ℝ}
    (hnn : ∀ j : Fin N, key j = x → 0 ≤ val j) : 0 ≤ fiberAvg cfg key val x := by
  classical
  unfold fiberAvg; split_ifs with hx
  · exact div_nonneg (Finset.sum_nonneg fun j hj ↦
      mul_nonneg (cfg.pos_mass j).le (hnn j (Finset.mem_filter.mp hj).2))
      (fiberAvg_filter_mass_pos cfg hx).le
  · exact le_rfl

private lemma fiberAvg_eq_zero_iff {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (key val : Fin N → ℝ) (x : ℝ)
    (hnn : ∀ j : Fin N, key j = x → 0 ≤ val j) :
    fiberAvg cfg key val x = 0 ↔ ∀ j : Fin N, key j = x → val j = 0 := by
  classical
  constructor
  · intro h0 j hj
    have hsum : ∑ k ∈ Finset.univ.filter (fun k ↦ key k = x), cfg.mass k * val k = 0 := by
      rw [← fiberAvg_mul_mass cfg key val x, h0, mul_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
        mul_nonneg (cfg.pos_mass k).le (hnn k (Finset.mem_filter.mp hk).2)] at hsum
    exact (mul_eq_zero.mp (hsum j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))).resolve_left
      (cfg.pos_mass j).ne'
  · intro h0; unfold fiberAvg; split_ifs with hx
    · rw [Finset.sum_eq_zero fun j hj ↦ by rw [h0 j (Finset.mem_filter.mp hj).2, mul_zero],
        zero_div]
    · rfl

private lemma sum_mass_mul_fiberAvg {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (key val : Fin N → ℝ) (g : ℝ → ℝ) :
    ∑ j : Fin N, cfg.mass j * (g (key j) * fiberAvg cfg key val (key j)) =
      ∑ j : Fin N, cfg.mass j * (g (key j) * val j) := by
  classical
  have hmaps : Set.MapsTo key (Finset.univ : Finset (Fin N)) (Finset.univ.image key) :=
    fun j hj ↦ Finset.mem_image.mpr ⟨j, hj, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun j ↦ cfg.mass j * (g (key j) * fiberAvg cfg key val (key j))),
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ cfg.mass j * (g (key j) * val j))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hL : ∑ j ∈ Finset.univ.filter (fun j ↦ key j = c),
      cfg.mass j * (g (key j) * fiberAvg cfg key val (key j)) =
      g c * ((∑ j ∈ Finset.univ.filter (fun j ↦ key j = c), cfg.mass j) *
        fiberAvg cfg key val c) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; ring
  have hR : ∑ j ∈ Finset.univ.filter (fun j ↦ key j = c), cfg.mass j * (g (key j) * val j) =
      g c * ∑ j ∈ Finset.univ.filter (fun j ↦ key j = c), cfg.mass j * val j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; ring
  rw [hL, fiberAvg_mul_mass, hR]

private lemma integral_discreteMassMeasure_mul_fiberAvg {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (key val : Fin N → ℝ) (g : ℝ → ℝ) :
    ∫ x, g x * fiberAvg cfg key val x ∂(discreteMassMeasure cfg key : Measure ℝ) =
      ∑ j : Fin N, cfg.mass j * (g (key j) * val j) := by
  rw [integral_discreteMassMeasure, sum_mass_mul_fiberAvg]

private lemma partition_sum_block_const {N : ℕ} [NeZero N] (P : ClusterPartition N)
    (g : ClusterBlock N → ℝ) (h : Fin N → ℝ) :
    ∑ j : Fin N, g (P.blockOf j) * h j =
      (P.blocks.map fun B ↦ g B * ∑ j ∈ Finset.Icc B.left B.right, h j).sum := by
  rw [← partition_sum_eq P]
  refine congrArg List.sum (List.map_congr_left fun B hB ↦ ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [(P.eq_blockOf_of_mem hB (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).symm]

private lemma partition_filter_sum_blockAccel_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (v : ClusterBlock N → ℝ) (x : ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ v (P.blockOf j) = x),
        cfg.mass j * blockAccel cfg (P.blockOf j) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ v (P.blockOf j) = x), cfg.mass j * cfg.accel j := by
  classical
  have hL : ∑ j ∈ Finset.univ.filter (fun j ↦ v (P.blockOf j) = x),
        cfg.mass j * blockAccel cfg (P.blockOf j) =
      ∑ j : Fin N, (if v (P.blockOf j) = x then blockAccel cfg (P.blockOf j) else 0) *
        cfg.mass j := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hR : ∑ j ∈ Finset.univ.filter (fun j ↦ v (P.blockOf j) = x), cfg.mass j * cfg.accel j =
      ∑ j : Fin N, (if v (P.blockOf j) = x then (1 : ℝ) else 0) *
        (cfg.mass j * cfg.accel j) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hL, hR,
    partition_sum_block_const P (fun B ↦ if v B = x then blockAccel cfg B else 0),
    partition_sum_block_const P (fun B ↦ if v B = x then (1 : ℝ) else 0)]
  refine congrArg List.sum (List.map_congr_left fun B _ ↦ ?_)
  split_ifs with hv
  · rw [← blockMass_def, blockAccel_def, div_mul_cancel₀ _ (blockMass_pos cfg B).ne', one_mul]
  · simp

private lemma partition_sum_accel_mul_eq_sq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (φ : ClusterBlock N → ℝ) :
    ∑ j : Fin N, cfg.mass j * cfg.accel j * (φ (P.blockOf j) * blockAccel cfg (P.blockOf j)) =
      ∑ j : Fin N, cfg.mass j * (φ (P.blockOf j) * blockAccel cfg (P.blockOf j) ^ 2) := by
  have hL : ∑ j : Fin N, cfg.mass j * cfg.accel j *
        (φ (P.blockOf j) * blockAccel cfg (P.blockOf j)) =
      ∑ j : Fin N, (φ (P.blockOf j) * blockAccel cfg (P.blockOf j)) *
        (cfg.mass j * cfg.accel j) := Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : ∑ j : Fin N, cfg.mass j * (φ (P.blockOf j) * blockAccel cfg (P.blockOf j) ^ 2) =
      ∑ j : Fin N, (φ (P.blockOf j) * blockAccel cfg (P.blockOf j) ^ 2) * cfg.mass j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hL, hR,
    partition_sum_block_const P (fun B ↦ φ B * blockAccel cfg B),
    partition_sum_block_const P (fun B ↦ φ B * blockAccel cfg B ^ 2)]
  refine congrArg List.sum (List.map_congr_left fun B _ ↦ ?_)
  have hm_ne : blockMass cfg B ≠ 0 := (blockMass_pos cfg B).ne'
  rw [← blockMass_def, blockAccel_def]; field_simp [hm_ne]

private lemma discreteMassMeasure_eq_of_forall_bcf_integral_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (pts₁ pts₂ : Fin N → ℝ)
    (heq : ∀ g : ℝ →ᵇ ℝ, ∫ x, g x ∂(discreteMassMeasure cfg pts₁ : Measure ℝ) =
      ∫ x, g x ∂(discreteMassMeasure cfg pts₂ : Measure ℝ)) :
    discreteMassMeasure cfg pts₁ = discreteMassMeasure cfg pts₂ := by
  classical
  apply FiniteMeasure.toMeasure_injective
  rw [discreteMassMeasure_toMeasure, discreteMassMeasure_toMeasure]
  let S : Finset ℝ := Finset.univ.image pts₁ ∪ Finset.univ.image pts₂
  have hpt : ∀ c : ℝ,
      ∑ j ∈ Finset.univ.filter (fun j ↦ pts₁ j = c), cfg.mass j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ pts₂ j = c), cfg.mass j := by
    intro c
    let T : Finset ℝ := S.erase c
    let r : ℝ := if h : T.Nonempty then
      (T.image (fun y ↦ |y - c|)).min' (Finset.Nonempty.image h _) else 1
    have hr_pos : 0 < r := by
      dsimp [r]; split_ifs with hT
      · rw [Finset.lt_min'_iff]; intro d hd
        rcases Finset.mem_image.mp hd with ⟨y, hy, rfl⟩
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy))
      · exact zero_lt_one
    let χ : ContDiffBump c := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    let g : ℝ →ᵇ ℝ :=
      { toFun := χ.toFun
        continuous_toFun := χ.continuous
        map_bounded' := ⟨1, fun x y ↦ by
          have h1 : 0 ≤ χ x := χ.nonneg
          have h2 : χ x ≤ 1 := χ.le_one
          have h3 : 0 ≤ χ y := χ.nonneg
          have h4 : χ y ≤ 1 := χ.le_one
          rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith⟩ }
    have hχ_eval : ∀ {pts : Fin N → ℝ}, (∀ j, pts j ∈ S) →
        ∑ j : Fin N, cfg.mass j * g (pts j) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ pts j = c), cfg.mass j := by
      intro pts hpts
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change cfg.mass j * χ.toFun (pts j) = _
      by_cases hj : pts j = c
      · rw [χ.one_of_mem_closedBall (by simp [hj, χ.rIn_pos.le]), hj,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      · have hyT : pts j ∈ T := Finset.mem_erase.mpr ⟨hj, hpts j⟩
        have hle : r ≤ |pts j - c| := by
          dsimp [r]; split_ifs with hTne
          · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨pts j, hyT, rfl⟩)
          · exact absurd ⟨pts j, hyT⟩ hTne
        have hnot : pts j ∉ Metric.ball c χ.rOut := by
          rw [Metric.mem_ball, Real.dist_eq]; exact not_lt.mpr hle
        have hχ0 : χ (pts j) = 0 :=
          Function.notMem_support.mp (by rw [χ.support_eq]; exact hnot)
        change cfg.mass j * χ (pts j) = _
        rw [hχ0, ite_eq_right_iff.mpr fun h ↦ absurd h hj, mul_zero]
    have hg := heq g
    rw [integral_discreteMassMeasure, integral_discreteMassMeasure,
      hχ_eval fun j ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
      hχ_eval fun j ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
      at hg
    exact hg
  ext A hA
  rw [measure_finset_sum_apply, measure_finset_sum_apply]
  have hsum_eq : ∀ pts : Fin N → ℝ, (∀ j, pts j ∈ S) →
      ∑ j : Fin N, (ENNReal.ofReal (cfg.mass j) • Measure.dirac (pts j)) A =
        ∑ c ∈ S, if c ∈ A then
          ENNReal.ofReal (∑ j ∈ Finset.univ.filter (fun j ↦ pts j = c), cfg.mass j) else 0 := by
    intro pts hpts
    rw [← Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hpts j)
        (fun j ↦ (ENNReal.ofReal (cfg.mass j) • Measure.dirac (pts j)) A)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hcA : c ∈ A
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcA h,
        ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (cfg.pos_mass j).le)]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [(Finset.mem_filter.mp hj).2]; simp [Measure.dirac_apply' _ hA, hcA]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcA]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [(Finset.mem_filter.mp hj).2]; simp [Measure.dirac_apply' _ hA, hcA]
  rw [hsum_eq pts₁ fun j ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
    hsum_eq pts₂ fun j ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hpt c]

/-- Pointwise specialization at `cfg.pos j` of an almost-everywhere predicate in `X₀`. -/
theorem ae_of_forall_pos_eq {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (P : ℝ → Prop) (hP : ∀ᵐ ω ∂ℙ, P (X₀ ω)) (j : Fin N) : P (cfg.pos j) := by
  have hpos : 0 < ℙ (X₀ ⁻¹' {cfg.pos j}) := by
    rw [initialMassMeasure_singleton_pos cfg ℙ hX₀_meas hX₀_law j]
    simpa using cfg.pos_mass j
  by_contra hnot
  have hsub : X₀ ⁻¹' {cfg.pos j} ⊆ {ω | ¬ P (X₀ ω)} := by
    intro ω hω hPω
    exact hnot ((Set.mem_singleton_iff.mp hω) ▸ hPω)
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hP))

private lemma integrable_of_ae_pos_bound {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y ℙ) (pts : Fin N → ℝ)
    (hY_pos : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j → Y ω = pts j) :
    Integrable Y ℙ := by
  refine Integrable.of_bound hY_meas (∑ j : Fin N, |pts j|) ?_
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law, hY_pos] with ω ⟨j, hj⟩ hYω
  rw [hYω j hj.symm, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (pts k)) (Finset.mem_univ j)

/-! ### Velocity-Space Kinematic Processes, Mass Measures, and Conditional Fields -/

/-- Eulerian velocity process `V_t := u(X_t, t)` along the sticky particle flow `X_t = φ(X₀, t)`.
-/
noncomputable def velProcess {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  eulerVel cfg (flowPos cfg (X₀ ω) t) t

/-- Definitional characterization of `velProcess`. -/
theorem velProcess_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) :
    velProcess cfg X₀ t = fun ω ↦ eulerVel cfg (flowPos cfg (X₀ ω) t) t := by unfold velProcess; rfl

/-- Evaluation of `velProcess`. -/
@[simp] theorem velProcess_apply {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) (ω : Ω) :
    velProcess cfg X₀ t ω = eulerVel cfg (flowPos cfg (X₀ ω) t) t := by unfold velProcess; rfl

/-- Left-limit velocity process `V_{t⁻} := v(X₀, t⁻)`. -/
noncomputable def velLeftProcess {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  flowVelLeft cfg (X₀ ω) t

/-- Definitional characterization of `velLeftProcess`. -/
theorem velLeftProcess_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) :
    velLeftProcess cfg X₀ t = fun ω ↦ flowVelLeft cfg (X₀ ω) t := by unfold velLeftProcess; rfl

/-- Evaluation of `velLeftProcess`. -/
@[simp] theorem velLeftProcess_apply {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) (ω : Ω) :
    velLeftProcess cfg X₀ t ω = flowVelLeft cfg (X₀ ω) t := by unfold velLeftProcess; rfl

/-- Eulerian acceleration process `Γ_t := γ(X_t, t)` along `X_t = φ(X₀, t)`. -/
noncomputable def accelProcess {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  eulerAccel cfg (flowPos cfg (X₀ ω) t) t

/-- Definitional characterization of `accelProcess`. -/
theorem accelProcess_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) :
    accelProcess cfg X₀ t = fun ω ↦ eulerAccel cfg (flowPos cfg (X₀ ω) t) t := by
  unfold accelProcess; rfl

/-- Evaluation of `accelProcess`. -/
@[simp] theorem accelProcess_apply {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) (ω : Ω) :
    accelProcess cfg X₀ t ω = eulerAccel cfg (flowPos cfg (X₀ ω) t) t := by unfold accelProcess; rfl

/-- Left-limit acceleration process `Γ_{t⁻} := θ(X₀, t⁻)`. -/
noncomputable def accelLeftProcess {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  flowAccelLeft cfg (X₀ ω) t

/-- Definitional characterization of `accelLeftProcess`. -/
theorem accelLeftProcess_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) :
    accelLeftProcess cfg X₀ t = fun ω ↦ flowAccelLeft cfg (X₀ ω) t := by
  unfold accelLeftProcess; rfl

/-- Evaluation of `accelLeftProcess`. -/
@[simp] theorem accelLeftProcess_apply {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (t : ℝ) (ω : Ω) :
    accelLeftProcess cfg X₀ t ω = flowAccelLeft cfg (X₀ ω) t := by
  unfold accelLeftProcess; rfl

/-- Evaluation of `velProcess cfg X₀ t ω` when `X₀ ω = cfg.pos j` and `0 ≤ t`. -/
theorem velProcess_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} {X₀ : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {ω : Ω} {j : Fin N} (hj : X₀ ω = cfg.pos j) : velProcess cfg X₀ t ω = velAt cfg j t := by
  rw [velProcess_apply, hj, flowPos_pos, eulerVel_posAt cfg j ht]

private lemma accelProcess_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} {X₀ : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {ω : Ω} {j : Fin N} (hj : X₀ ω = cfg.pos j) : accelProcess cfg X₀ t ω = accelAt cfg j t := by
  rw [accelProcess_apply, hj, flowPos_pos, eulerAccel_posAt cfg j ht]

/-- Evaluation of `velLeftProcess cfg X₀ t ω` when `X₀ ω = cfg.pos j`. -/
theorem velLeftProcess_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} {X₀ : Ω → ℝ} (t : ℝ)
    {ω : Ω} {j : Fin N} (hj : X₀ ω = cfg.pos j) :
    velLeftProcess cfg X₀ t ω = velLeftAt cfg j t := by
  rw [velLeftProcess_apply, hj, flowVelLeft_pos]

private lemma accelLeftProcess_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} {X₀ : Ω → ℝ} (t : ℝ)
    {ω : Ω} {j : Fin N} (hj : X₀ ω = cfg.pos j) :
    accelLeftProcess cfg X₀ t ω = accelLeftAt cfg j t := by
  rw [accelLeftProcess_apply, hj, flowAccelLeft_pos]

/-- Measurability of `velProcess cfg X₀ t`. -/
theorem measurable_velProcess {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (t : ℝ) : Measurable (velProcess cfg X₀ t) :=
  (measurable_eulerVel cfg t).comp ((measurable_flowPos cfg t).comp hX₀_meas)

/-- Measurability of `velLeftProcess cfg X₀ t`. -/
theorem measurable_velLeftProcess {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (t : ℝ) : Measurable (velLeftProcess cfg X₀ t) :=
  (measurable_flowVelLeft cfg t).comp hX₀_meas

/-- Measurability of `accelProcess cfg X₀ t`. -/
theorem measurable_accelProcess {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (t : ℝ) : Measurable (accelProcess cfg X₀ t) :=
  (measurable_eulerAccel cfg t).comp ((measurable_flowPos cfg t).comp hX₀_meas)

/-- Measurability of `accelLeftProcess cfg X₀ t`. -/
theorem measurable_accelLeftProcess {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω]
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (t : ℝ) : Measurable (accelLeftProcess cfg X₀ t) :=
  (measurable_flowAccelLeft cfg t).comp hX₀_meas

/-- Almost everywhere agreement `Γ₀ = initialAccelFn cfg (X₀ ω)`. -/
theorem accelProcess_zero_ae_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    accelProcess cfg X₀ 0 =ᵐ[ℙ] fun ω ↦ initialAccelFn cfg (X₀ ω) := by
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨j, hj⟩
  rw [accelProcess_pos cfg le_rfl hj.symm, accelAt_zero, ← hj, initialAccelFn_pos]

/-- Velocity mass measure `μ(·, t) = ∑ j, m_j δ_{v_j(t)}` as a `FiniteMeasure ℝ`. -/
noncomputable def velMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) : FiniteMeasure ℝ :=
  discreteMassMeasure cfg (fun j ↦ velAt cfg j t)

/-- Definitional characterization of `velMassMeasure`. -/
theorem velMassMeasure_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    (velMassMeasure cfg t : Measure ℝ) =
      ∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • Measure.dirac (velAt cfg j t) := by
  unfold velMassMeasure; rfl

/-- Integration against `velMassMeasure cfg t`. -/
theorem integral_velMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂(velMassMeasure cfg t : Measure ℝ) = ∑ j : Fin N, cfg.mass j * φ (velAt cfg j t) :=
  integral_discreteMassMeasure cfg (fun j ↦ velAt cfg j t) φ

/-- Every real-valued function is integrable with respect to the finitely supported measure
`velMassMeasure cfg t`. -/
theorem integrable_velMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (φ : ℝ → ℝ) :
    Integrable φ (velMassMeasure cfg t : Measure ℝ) :=
  integrable_discreteMassMeasure cfg (fun j ↦ velAt cfg j t) φ

/-- Left-limit velocity mass measure `μ⁻(·, t) = ∑ j, m_j δ_{v_j(t⁻)}` as a `FiniteMeasure ℝ`. -/
noncomputable def velLeftMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) : FiniteMeasure ℝ :=
  discreteMassMeasure cfg (fun j ↦ velLeftAt cfg j t)

/-- Definitional characterization of `velLeftMassMeasure`. -/
theorem velLeftMassMeasure_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    (velLeftMassMeasure cfg t : Measure ℝ) =
      ∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • Measure.dirac (velLeftAt cfg j t) := by
  unfold velLeftMassMeasure; rfl

/-- Integration against `velLeftMassMeasure cfg t`. -/
theorem integral_velLeftMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂(velLeftMassMeasure cfg t : Measure ℝ) =
      ∑ j : Fin N, cfg.mass j * φ (velLeftAt cfg j t) :=
  integral_discreteMassMeasure cfg (fun j ↦ velLeftAt cfg j t) φ

/-- Every real-valued function is integrable with respect to `velLeftMassMeasure cfg t`. -/
theorem integrable_velLeftMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (φ : ℝ → ℝ) :
    Integrable φ (velLeftMassMeasure cfg t : Measure ℝ) :=
  integrable_discreteMassMeasure cfg (fun j ↦ velLeftAt cfg j t) φ

/-- Initial velocity mass measure `μ₀ := μ(·, 0)`. -/
noncomputable def velInitMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) : FiniteMeasure ℝ :=
  velMassMeasure cfg 0

/-- Definitional characterization of `velInitMassMeasure`. -/
theorem velInitMassMeasure_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    velInitMassMeasure cfg = velMassMeasure cfg 0 := by unfold velInitMassMeasure; rfl

/-- Explicit sum representation of `velInitMassMeasure`. -/
theorem velInitMassMeasure_toMeasure {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    (velInitMassMeasure cfg : Measure ℝ) =
      ∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • Measure.dirac (cfg.vel j) := by
  rw [velInitMassMeasure_def, velMassMeasure_def]; simp_rw [velAt_zero]

/-- Every real-valued function is integrable with respect to `velInitMassMeasure cfg`. -/
theorem integrable_velInitMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (φ : ℝ → ℝ) :
    Integrable φ (velInitMassMeasure cfg : Measure ℝ) :=
  integrable_velMassMeasure cfg 0 φ

/-- For `t ≥ 0`, the pushforward law of `V_t` under `ℙ` equals `velMassMeasure cfg t`. -/
theorem map_velProcess_eq_velMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    {t : ℝ} (ht : 0 ≤ t) :
    ℙ.map (velProcess cfg X₀ t) = (velMassMeasure cfg t : Measure ℝ) :=
  map_eq_discreteMassMeasure cfg ℙ hX₀_meas hX₀_law (measurable_velProcess cfg hX₀_meas t)
    (fun j ↦ velAt cfg j t) (Filter.Eventually.of_forall fun _ _ hj ↦ velProcess_pos cfg ht hj)

/-- The pushforward law of `V_{t⁻}` under `ℙ` equals `velLeftMassMeasure cfg t`. -/
theorem map_velLeftProcess_eq_velLeftMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg)
    (t : ℝ) :
    ℙ.map (velLeftProcess cfg X₀ t) = (velLeftMassMeasure cfg t : Measure ℝ) :=
  map_eq_discreteMassMeasure cfg ℙ hX₀_meas hX₀_law (measurable_velLeftProcess cfg hX₀_meas t)
    (fun j ↦ velLeftAt cfg j t)
    (Filter.Eventually.of_forall fun _ _ hj ↦ velLeftProcess_pos cfg t hj)

/-- Conditional acceleration field `w(x, t) = E[Γ₀ | V_t = x]` over the active velocity fibers. -/
noncomputable def velCondAccel {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) : ℝ :=
  fiberAvg cfg (fun j ↦ velAt cfg j t) cfg.accel x

/-- Definitional unfolding of `velCondAccel`. -/
theorem velCondAccel_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    velCondAccel cfg x t = by
      classical
      exact if ∃ j : Fin N, velAt cfg j t = x then
        (∑ j ∈ Finset.univ.filter (fun j ↦ velAt cfg j t = x), cfg.mass j * cfg.accel j) /
          (∑ j ∈ Finset.univ.filter (fun j ↦ velAt cfg j t = x), cfg.mass j)
      else 0 := by unfold velCondAccel fiberAvg; rfl

private theorem velCondAccel_eq_accelAt_avg {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) :
    velCondAccel cfg x t = fiberAvg cfg (fun j ↦ velAt cfg j t) (fun j ↦ accelAt cfg j t) x := by
  classical
  have hnum := partition_filter_sum_blockAccel_eq cfg (clusterPartitionAt cfg t)
    (fun B ↦ blockVel cfg B t) x
  have hvel : ∀ j : Fin N, blockVel cfg ((clusterPartitionAt cfg t).blockOf j) t = velAt cfg j t :=
    fun j ↦ by rw [velAt_def, clusterOf_def]
  have hacc : ∀ j : Fin N,
      blockAccel cfg ((clusterPartitionAt cfg t).blockOf j) = accelAt cfg j t :=
    fun j ↦ by rw [accelAt_def, clusterOf_def]
  simp_rw [hvel, hacc] at hnum; unfold velCondAccel fiberAvg; split_ifs with hx
  · rw [hnum]
  · rfl

/-- Measurability of `x ↦ velCondAccel cfg x t`. -/
theorem measurable_velCondAccel {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    Measurable (fun x ↦ velCondAccel cfg x t) :=
  measurable_fiberAvg cfg (fun j ↦ velAt cfg j t) cfg.accel

/-- Integral pairing of `g x * velCondAccel cfg x t` against `velMassMeasure cfg t`. -/
theorem integral_velMassMeasure_mul_velCondAccel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x * velCondAccel cfg x t ∂(velMassMeasure cfg t : Measure ℝ) =
      ∑ j : Fin N, cfg.mass j * (g (velAt cfg j t) * cfg.accel j) :=
  integral_discreteMassMeasure_mul_fiberAvg cfg (fun j ↦ velAt cfg j t) cfg.accel g

/-- Left-limit conditional acceleration field `w⁻(x, t) = E[Γ₀ | V_{t⁻} = x]`. -/
noncomputable def velLeftCondAccel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) : ℝ :=
  fiberAvg cfg (fun j ↦ velLeftAt cfg j t) cfg.accel x

/-- Definitional unfolding of `velLeftCondAccel`. -/
theorem velLeftCondAccel_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    velLeftCondAccel cfg x t = by
      classical
      exact if ∃ j : Fin N, velLeftAt cfg j t = x then
        (∑ j ∈ Finset.univ.filter (fun j ↦ velLeftAt cfg j t = x), cfg.mass j * cfg.accel j) /
          (∑ j ∈ Finset.univ.filter (fun j ↦ velLeftAt cfg j t = x), cfg.mass j)
      else 0 := by unfold velLeftCondAccel fiberAvg; rfl

private theorem velLeftCondAccel_eq_accelLeftAt_avg {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) :
    velLeftCondAccel cfg x t =
      fiberAvg cfg (fun j ↦ velLeftAt cfg j t) (fun j ↦ accelLeftAt cfg j t) x := by
  classical
  have hnum := partition_filter_sum_blockAccel_eq cfg (clusterLeftPartitionAt cfg t)
    (fun B ↦ blockVel cfg B t) x
  have hvel : ∀ j : Fin N,
      blockVel cfg ((clusterLeftPartitionAt cfg t).blockOf j) t = velLeftAt cfg j t :=
    fun j ↦ by rw [velLeftAt_def, clusterLeftOf_def]
  have hacc : ∀ j : Fin N,
      blockAccel cfg ((clusterLeftPartitionAt cfg t).blockOf j) = accelLeftAt cfg j t :=
    fun j ↦ by rw [accelLeftAt_def, clusterLeftOf_def]
  simp_rw [hvel, hacc] at hnum; unfold velLeftCondAccel fiberAvg; split_ifs with hx
  · rw [hnum]
  · rfl

/-- Measurability of `x ↦ velLeftCondAccel cfg x t`. -/
theorem measurable_velLeftCondAccel {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    Measurable (fun x ↦ velLeftCondAccel cfg x t) :=
  measurable_fiberAvg cfg (fun j ↦ velLeftAt cfg j t) cfg.accel

/-- Integral pairing of `g x * velLeftCondAccel cfg x t` against `velLeftMassMeasure cfg t`. -/
theorem integral_velLeftMassMeasure_mul_velLeftCondAccel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x * velLeftCondAccel cfg x t ∂(velLeftMassMeasure cfg t : Measure ℝ) =
      ∑ j : Fin N, cfg.mass j * (g (velLeftAt cfg j t) * cfg.accel j) :=
  integral_discreteMassMeasure_mul_fiberAvg cfg (fun j ↦ velLeftAt cfg j t) cfg.accel g

/-- Initial conditional acceleration `w₀(x) := w(x, 0)`. -/
noncomputable def velInitCondAccel {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x : ℝ) : ℝ :=
  velCondAccel cfg x 0

/-- Definitional unfolding of `velInitCondAccel`. -/
theorem velInitCondAccel_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x : ℝ) :
    velInitCondAccel cfg x = velCondAccel cfg x 0 := by unfold velInitCondAccel; rfl

/-- Congestion-like conditional variance coefficient `a(x, t) = Var[Γ_t | V_t = x]`. -/
noncomputable def congestionCoeff {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) : ℝ :=
  fiberAvg cfg (fun j ↦ velAt cfg j t)
    (fun j ↦ (accelAt cfg j t - velCondAccel cfg x t) ^ 2) x

/-- Definitional unfolding of `congestionCoeff`. -/
theorem congestionCoeff_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    congestionCoeff cfg x t = by
      classical
      exact if ∃ j : Fin N, velAt cfg j t = x then
        (∑ j ∈ Finset.univ.filter (fun j ↦ velAt cfg j t = x),
          cfg.mass j * (accelAt cfg j t - velCondAccel cfg x t) ^ 2) /
          (∑ j ∈ Finset.univ.filter (fun j ↦ velAt cfg j t = x), cfg.mass j)
      else 0 := by unfold congestionCoeff fiberAvg; rfl

/-- Measurability of `x ↦ congestionCoeff cfg x t`. -/
theorem measurable_congestionCoeff {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    Measurable (fun x ↦ congestionCoeff cfg x t) := by
  classical
  exact measurable_of_finite_support (Finset.univ.image (fun j ↦ velAt cfg j t)) fun x hx ↦
    fiberAvg_of_not_exists cfg _ _ fun ⟨j, hj⟩ ↦
      hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)

/-- Nonnegativity of `congestionCoeff cfg x t`. -/
theorem congestionCoeff_nonneg {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x t : ℝ) :
    0 ≤ congestionCoeff cfg x t :=
  fiberAvg_nonneg cfg _ _ fun _ _ ↦ sq_nonneg _

/-- Variance identity `a(x, t) = E[Γ_t^2 | V_t = x] - w(x, t)^2`. -/
private lemma congestionCoeff_eq_sub_sq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) :
    congestionCoeff cfg x t =
      fiberAvg cfg (fun j ↦ velAt cfg j t) (fun j ↦ accelAt cfg j t ^ 2) x -
        velCondAccel cfg x t ^ 2 := by
  by_cases hx : ∃ j : Fin N, velAt cfg j t = x
  · let S := Finset.univ.filter (fun j : Fin N ↦ velAt cfg j t = x)
    have hM_pos : 0 < ∑ j ∈ S, cfg.mass j := fiberAvg_filter_mass_pos cfg hx
    have hw : (∑ j ∈ S, cfg.mass j) * velCondAccel cfg x t =
        ∑ j ∈ S, cfg.mass j * accelAt cfg j t := by
      rw [velCondAccel_eq_accelAt_avg, fiberAvg_mul_mass]
    rw [congestionCoeff, fiberAvg, ite_eq_left (c := ∃ j : Fin N, velAt cfg j t = x) hx,
      fiberAvg, ite_eq_left (c := ∃ j : Fin N, velAt cfg j t = x) hx]
    have hexp : ∑ j ∈ S, cfg.mass j * (accelAt cfg j t - velCondAccel cfg x t) ^ 2 =
        (∑ j ∈ S, cfg.mass j * accelAt cfg j t ^ 2) -
          (∑ j ∈ S, cfg.mass j) * velCondAccel cfg x t ^ 2 := by
      have hsub : ∀ j ∈ S, cfg.mass j * (accelAt cfg j t - velCondAccel cfg x t) ^ 2 =
          cfg.mass j * accelAt cfg j t ^ 2 -
            2 * velCondAccel cfg x t * (cfg.mass j * accelAt cfg j t) +
            velCondAccel cfg x t ^ 2 * cfg.mass j := fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← hw]; ring
    rw [hexp, sub_div, mul_div_cancel_left₀ _ hM_pos.ne']
  · simp [congestionCoeff, velCondAccel, fiberAvg_of_not_exists, hx]

/-- Characterization of `congestionCoeff cfg x t = 0` via constant acceleration on the `x`-fiber.
-/
theorem congestionCoeff_eq_zero_iff {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) :
    congestionCoeff cfg x t = 0 ↔
      ∀ j : Fin N, velAt cfg j t = x → accelAt cfg j t = velCondAccel cfg x t := by
  rw [congestionCoeff, fiberAvg_eq_zero_iff _ _ _ _ fun _ _ ↦ sq_nonneg _]
  exact forall₂_congr fun j _ ↦ by rw [sq_eq_zero_iff, sub_eq_zero]

/-- Pairwise characterization of `congestionCoeff cfg x t = 0`: all particles of velocity `x` at
time `t` share the same acceleration. -/
theorem congestionCoeff_eq_zero_iff_pairwise {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (x t : ℝ) :
    congestionCoeff cfg x t = 0 ↔
      ∀ i j : Fin N, velAt cfg i t = x → velAt cfg j t = x → accelAt cfg i t = accelAt cfg j t := by
  rw [congestionCoeff_eq_zero_iff]
  constructor
  · intro h i j hi hj; rw [h i hi, h j hj]
  · intro h j hj
    have hx : ∃ j : Fin N, velAt cfg j t = x := ⟨j, hj⟩
    rw [velCondAccel_eq_accelAt_avg, fiberAvg,
      ite_eq_left (c := ∃ j : Fin N, velAt cfg j t = x) hx]
    have hM_pos := fiberAvg_filter_mass_pos cfg hx
    have hnum : ∑ k ∈ Finset.univ.filter (fun k ↦ velAt cfg k t = x), cfg.mass k * accelAt cfg k t =
        (∑ k ∈ Finset.univ.filter (fun k ↦ velAt cfg k t = x), cfg.mass k) * accelAt cfg j t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [h k j (Finset.mem_filter.mp hk).2 hj]
    rw [hnum, mul_div_cancel_left₀ _ hM_pos.ne']

/-- Second-moment integral identity `∫ g(x) (w(x, t)^2 + a(x, t)) dμ(x, t) = ∑ m_j g(v_j(t))
θ_j(t)^2`. -/
theorem integral_velMassMeasure_mul_congestionCoeff_add_sq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x * (velCondAccel cfg x t ^ 2 + congestionCoeff cfg x t)
        ∂(velMassMeasure cfg t : Measure ℝ) =
      ∑ j : Fin N, cfg.mass j * (g (velAt cfg j t) * accelAt cfg j t ^ 2) := by
  have heq : (fun x ↦ g x * (velCondAccel cfg x t ^ 2 + congestionCoeff cfg x t)) =
      fun x ↦ g x * fiberAvg cfg (fun j ↦ velAt cfg j t) (fun j ↦ accelAt cfg j t ^ 2) x :=
    funext fun x ↦ by rw [congestionCoeff_eq_sub_sq, add_sub_cancel]
  rw [heq, velMassMeasure]
  exact integral_discreteMassMeasure_mul_fiberAvg cfg (fun j ↦ velAt cfg j t)
    (fun j ↦ accelAt cfg j t ^ 2) g

/-! ### Lemma 5.4: Weak Limits, Conditional Expectations, and Coarsening -/

/-- **Lemma 5.4 (Weak measure limits).** The velocity mass measure `velMassMeasure cfg` is weakly
right-continuous on `[0, ∞)` with weak right limit `velMassMeasure cfg t` and admits weak left
limit `velLeftMassMeasure cfg t` for all `t > 0`. -/
theorem velMassMeasure_weak_limits {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    (∀ t ≥ 0, IsWeakRightLimit (velMassMeasure cfg) t (velMassMeasure cfg t) ∧
      ContinuousWithinAt (velMassMeasure cfg) (Set.Ici t) t) ∧
    (∀ t > 0, IsWeakLeftLimit (velMassMeasure cfg) t (velLeftMassMeasure cfg t)) := by
  have hright : ∀ t : ℝ, ContinuousWithinAt (velMassMeasure cfg) (Set.Ici t) t := by
    intro t; rw [ContinuousWithinAt, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro f; simp_rw [integral_velMassMeasure]
    exact tendsto_finset_sum' Finset.univ _ _ _ fun j _ ↦ tendsto_const_nhds.mul
      ((f.continuous.continuousAt.tendsto).comp (velAt_continuousWithinAt_Ici cfg j t))
  refine ⟨fun t _ ↦ ⟨(isWeakRightLimit_self_iff (velMassMeasure cfg) t).mp (hright t), hright t⟩,
    fun t _ ↦ ?_⟩
  rw [isWeakLeftLimit_iff, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f; simp_rw [integral_velMassMeasure, integral_velLeftMassMeasure]
  exact tendsto_finset_sum' Finset.univ _ _ _ fun j _ ↦ tendsto_const_nhds.mul
    ((f.continuous.continuousAt.tendsto).comp (velAt_tendsto_left cfg j t))

/-- **Lemma 5.4 (Right-limit conditional acceleration).** For `t ≥ 0`,
`w(V_t, t) = E[Γ₀ | V_t] = E[Γ_t | V_t]` `ℙ`-almost surely. -/
theorem velCondAccel_ae_eq_condExp {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) {t : ℝ} (ht : 0 ≤ t) :
    ((fun ω ↦ velCondAccel cfg (velProcess cfg X₀ t ω) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (velProcess cfg X₀ t) inferInstance]) ∧
    (ℙ[accelProcess cfg X₀ t | MeasurableSpace.comap (velProcess cfg X₀ t) inferInstance] =ᵐ[ℙ]
      ℙ[fun ω ↦ initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (velProcess cfg X₀ t) inferInstance]) := by
  have hV_meas := measurable_velProcess cfg hX₀_meas t
  have hV_ae : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j →
      velProcess cfg X₀ t ω = velAt cfg j t :=
    Filter.Eventually.of_forall fun _ _ hj ↦ velProcess_pos cfg ht hj
  have hΓ₀_int := integrable_of_ae_pos_bound cfg ℙ hX₀_meas hX₀_law
    ((measurable_initialAccelFn cfg).comp hX₀_meas).aestronglyMeasurable cfg.accel
    (Filter.Eventually.of_forall fun _ _ hj ↦ by
      dsimp only [Function.comp_apply]; rw [hj, initialAccelFn_pos])
  have hΓt_int := integrable_of_ae_pos_bound cfg ℙ hX₀_meas hX₀_law
    (measurable_accelProcess cfg hX₀_meas t).aestronglyMeasurable (fun j ↦ accelAt cfg j t)
    (Filter.Eventually.of_forall fun _ _ hj ↦ accelProcess_pos cfg ht hj)
  have h1 := ae_eq_condExp_of_fiber_avg cfg ℙ hX₀_meas hX₀_law hV_meas (fun j ↦ velAt cfg j t) hV_ae
    (fun x ↦ velCondAccel cfg x t) (measurable_velCondAccel cfg t)
    (fun ω ↦ initialAccelFn cfg (X₀ ω)) hΓ₀_int cfg.accel
    (Filter.Eventually.of_forall fun _ _ hj ↦ by rw [hj, initialAccelFn_pos])
    fun c _ ↦ fiberAvg_mul_mass cfg (fun j ↦ velAt cfg j t) cfg.accel c
  have h2 := ae_eq_condExp_of_fiber_avg cfg ℙ hX₀_meas hX₀_law hV_meas (fun j ↦ velAt cfg j t) hV_ae
    (fun x ↦ velCondAccel cfg x t) (measurable_velCondAccel cfg t)
    (accelProcess cfg X₀ t) hΓt_int (fun j ↦ accelAt cfg j t)
    (Filter.Eventually.of_forall fun _ _ hj ↦ accelProcess_pos cfg ht hj)
    fun c _ ↦ by rw [velCondAccel_eq_accelAt_avg, fiberAvg_mul_mass]
  exact ⟨h1, h2.symm.trans h1⟩

/-- **Lemma 5.4 (Left-limit conditional acceleration).** For all `t : ℝ`,
`w⁻(V_{t⁻}, t) = E[Γ₀ | V_{t⁻}] = E[Γ_{t⁻} | V_{t⁻}]` `ℙ`-almost surely. -/
theorem velLeftCondAccel_ae_eq_condExp {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) (t : ℝ) :
    ((fun ω ↦ velLeftCondAccel cfg (velLeftProcess cfg X₀ t ω) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (velLeftProcess cfg X₀ t) inferInstance]) ∧
    (ℙ[fun ω ↦ initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (velLeftProcess cfg X₀ t) inferInstance] =ᵐ[ℙ]
      ℙ[accelLeftProcess cfg X₀ t |
        MeasurableSpace.comap (velLeftProcess cfg X₀ t) inferInstance]) := by
  have hVL_meas := measurable_velLeftProcess cfg hX₀_meas t
  have hVL_ae : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j →
      velLeftProcess cfg X₀ t ω = velLeftAt cfg j t :=
    Filter.Eventually.of_forall fun _ _ hj ↦ velLeftProcess_pos cfg t hj
  have hΓ₀_int := integrable_of_ae_pos_bound cfg ℙ hX₀_meas hX₀_law
    ((measurable_initialAccelFn cfg).comp hX₀_meas).aestronglyMeasurable cfg.accel
    (Filter.Eventually.of_forall fun _ _ hj ↦ by
      dsimp only [Function.comp_apply]; rw [hj, initialAccelFn_pos])
  have hΓL_int := integrable_of_ae_pos_bound cfg ℙ hX₀_meas hX₀_law
    (measurable_accelLeftProcess cfg hX₀_meas t).aestronglyMeasurable
    (fun j ↦ accelLeftAt cfg j t)
    (Filter.Eventually.of_forall fun _ _ hj ↦ accelLeftProcess_pos cfg t hj)
  have h1 := ae_eq_condExp_of_fiber_avg cfg ℙ hX₀_meas hX₀_law hVL_meas
    (fun j ↦ velLeftAt cfg j t) hVL_ae (fun x ↦ velLeftCondAccel cfg x t)
    (measurable_velLeftCondAccel cfg t) (fun ω ↦ initialAccelFn cfg (X₀ ω)) hΓ₀_int cfg.accel
    (Filter.Eventually.of_forall fun _ _ hj ↦ by rw [hj, initialAccelFn_pos])
    fun c _ ↦ fiberAvg_mul_mass cfg (fun j ↦ velLeftAt cfg j t) cfg.accel c
  have h2 := ae_eq_condExp_of_fiber_avg cfg ℙ hX₀_meas hX₀_law hVL_meas
    (fun j ↦ velLeftAt cfg j t) hVL_ae (fun x ↦ velLeftCondAccel cfg x t)
    (measurable_velLeftCondAccel cfg t) (accelLeftProcess cfg X₀ t) hΓL_int
    (fun j ↦ accelLeftAt cfg j t)
    (Filter.Eventually.of_forall fun _ _ hj ↦ accelLeftProcess_pos cfg t hj)
    fun c _ ↦ by rw [velLeftCondAccel_eq_accelLeftAt_avg, fiberAvg_mul_mass]
  exact ⟨h1, h1.symm.trans h2⟩

/-- **Lemma 5.4 (Shock-free left-limit conditioning).** If `(s₁, t)` with `0 ≤ s₁ < t` contains
no shock times, then `Γ_{t⁻} = E[Γ₀ | X_{s₁}]` `ℙ`-almost surely and `V_{t⁻}` is `ℙ`-almost
surely a measurable function of `X_{s₁}`. -/
theorem accelLeftProcess_ae_eq_condExp_shockFree {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) {s₁ t : ℝ} (hs₁ : 0 ≤ s₁)
    (hst : s₁ < t) (hsf : ∀ s ∈ shockTimes cfg, ¬ (s₁ < s ∧ s < t)) :
    (accelLeftProcess cfg X₀ t =ᵐ[ℙ]
      ℙ[fun ω ↦ initialAccelFn cfg (X₀ ω) |
        MeasurableSpace.comap (fun ω ↦ flowPos cfg (X₀ ω) s₁) inferInstance]) ∧
    (∃ g : ℝ → ℝ, Measurable g ∧
      velLeftProcess cfg X₀ t =ᵐ[ℙ] fun ω ↦ g (flowPos cfg (X₀ ω) s₁)) := by
  have hΓ_eq : accelLeftProcess cfg X₀ t =ᵐ[ℙ] accelProcess cfg X₀ s₁ := by
    filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨j, hj⟩
    rw [accelLeftProcess_pos cfg t hj.symm, accelProcess_pos cfg hs₁ hj.symm,
      accelLeftAt_def, accelAt_def, clusterLeftOf_def, clusterOf_def,
      clusterLeftPartitionAt_eq_of_shockFree cfg hst hsf]
  refine ⟨hΓ_eq.trans (dermoune_condExp_accel cfg ℙ hX₀_meas hX₀_law s₁ hs₁),
    fun x ↦ eulerVel cfg x s₁ + (t - s₁) * eulerAccel cfg x s₁,
    (measurable_eulerVel cfg s₁).add (measurable_const.mul (measurable_eulerAccel cfg s₁)), ?_⟩
  filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨j, hj⟩
  rw [velLeftProcess_pos cfg t hj.symm, ← hj, flowPos_pos, eulerVel_posAt cfg j hs₁,
    eulerAccel_posAt cfg j hs₁, velLeftAt_def, velAt_def, accelAt_def, clusterLeftOf_def,
    clusterLeftPartitionAt_eq_of_shockFree cfg hst hsf, ← clusterOf_def,
    blockVel_eq cfg (clusterOf cfg j s₁) t, blockVel_eq cfg (clusterOf cfg j s₁) s₁]
  ring

/-- **Lemma 5.4 (Congestion conditional variance).** For `t ≥ 0`,
`a(V_t, t) = E[Γ_t^2 | V_t] - (E[Γ_t | V_t])^2` `ℙ`-almost surely. -/
theorem congestionCoeff_ae_eq_condVar {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) {t : ℝ} (ht : 0 ≤ t) :
    (fun ω ↦ congestionCoeff cfg (velProcess cfg X₀ t ω) t) =ᵐ[ℙ]
      fun ω ↦ ℙ[fun ω' ↦ accelProcess cfg X₀ t ω' ^ 2 |
          MeasurableSpace.comap (velProcess cfg X₀ t) inferInstance] ω -
        (ℙ[accelProcess cfg X₀ t |
          MeasurableSpace.comap (velProcess cfg X₀ t) inferInstance] ω) ^ 2 := by
  have hΓ2_int := integrable_of_ae_pos_bound cfg ℙ hX₀_meas hX₀_law
    ((measurable_accelProcess cfg hX₀_meas t).pow_const 2).aestronglyMeasurable
    (fun j ↦ accelAt cfg j t ^ 2)
    (Filter.Eventually.of_forall fun _ _ hj ↦ by rw [accelProcess_pos cfg ht hj])
  let m2 : ℝ → ℝ := fiberAvg cfg (fun j ↦ velAt cfg j t) (fun j ↦ accelAt cfg j t ^ 2)
  have hm2_ae := ae_eq_condExp_of_fiber_avg cfg ℙ hX₀_meas hX₀_law
    (measurable_velProcess cfg hX₀_meas t) (fun j ↦ velAt cfg j t)
    (Filter.Eventually.of_forall fun _ _ hj ↦ velProcess_pos cfg ht hj)
    m2 (measurable_fiberAvg cfg _ _) (fun ω ↦ accelProcess cfg X₀ t ω ^ 2) hΓ2_int
    (fun j ↦ accelAt cfg j t ^ 2)
    (Filter.Eventually.of_forall fun _ _ hj ↦ by rw [accelProcess_pos cfg ht hj])
    fun c _ ↦ fiberAvg_mul_mass cfg (fun j ↦ velAt cfg j t) (fun j ↦ accelAt cfg j t ^ 2) c
  obtain ⟨hw₁, hw₂⟩ := velCondAccel_ae_eq_condExp cfg ℙ hX₀_meas hX₀_law ht
  filter_upwards [hm2_ae, hw₁.trans hw₂.symm] with ω h1 h2
  rw [congestionCoeff_eq_sub_sq]
  change m2 (velProcess cfg X₀ t ω) - velCondAccel cfg (velProcess cfg X₀ t ω) t ^ 2 = _
  rw [h1, h2]

/-- **Lemma 5.4 (Mathlib `condVar` form).** For `t ≥ 0`,
`a(V_t, t) = Var[Γ_t; ℙ | V_t]` `ℙ`-almost surely. -/
theorem congestionCoeff_ae_eq_probCondVar {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) {t : ℝ} (ht : 0 ≤ t) :
    (fun ω ↦ congestionCoeff cfg (velProcess cfg X₀ t ω) t) =ᵐ[ℙ]
      ProbabilityTheory.condVar
        (MeasurableSpace.comap (velProcess cfg X₀ t) inferInstance) (accelProcess cfg X₀ t) ℙ := by
  have hm : MeasurableSpace.comap (velProcess cfg X₀ t) inferInstance ≤ _ :=
    (measurable_velProcess cfg hX₀_meas t).comap_le
  have hΓ_memLp : MemLp (accelProcess cfg X₀ t) 2 ℙ := by
    refine MemLp.of_bound (measurable_accelProcess cfg hX₀_meas t).aestronglyMeasurable
      (∑ j : Fin N, |accelAt cfg j t|) ?_
    filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨j, hj⟩
    rw [accelProcess_pos cfg ht hj.symm, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (accelAt cfg k t)) (Finset.mem_univ j)
  exact (congestionCoeff_ae_eq_condVar cfg ℙ hX₀_meas hX₀_law ht).trans
    (ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp hm hΓ_memLp).symm

/-- Huygens–Steiner / Jensen coarsening identity for velocity left limits at `t > 0`: if
`velMassMeasure cfg t = velLeftMassMeasure cfg t`, then `velLeftAt cfg j t = velAt cfg j t` for
every particle `j`. -/
theorem velLeftAt_eq_velAt_of_velMassMeasure_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {t : ℝ} (ht : 0 < t)
    (heq : velMassMeasure cfg t = velLeftMassMeasure cfg t) (j : Fin N) :
    velLeftAt cfg j t = velAt cfg j t := by
  obtain ⟨runs, hflat, hfa⟩ := clusterPartitionAt_coarsens_left cfg ht
  let P := clusterPartitionAt cfg t
  have hmom : ∀ B ∈ P.blocks,
      ∑ k ∈ Finset.Icc B.left B.right, cfg.mass k * velLeftAt cfg k t =
        blockMass cfg B * blockVel cfg B t := by
    intro B hB
    obtain ⟨idx, hidx, hBk⟩ := List.mem_iff_getElem.mp hB
    have hfa' := List.forall₂_iff_get.mp hfa
    have hidx_r : idx < runs.length := hfa'.1 ▸ hidx
    have hspec := hfa'.2 idx hidx hidx_r
    dsimp only [List.get_eq_getElem] at hspec; rw [hBk] at hspec
    rcases (IsBlockUnion_def B runs[idx]).mp hspec.1 with ⟨hne, hch, hends⟩
    rcases hends hne with ⟨hl, hr⟩
    rw [← hl, ← hr, ← chain_sum_eq runs[idx] hne hch]
    have hsub : ∀ b ∈ runs[idx],
        ∑ k ∈ Finset.Icc b.left b.right, cfg.mass k * velLeftAt cfg k t =
          ∑ k ∈ Finset.Icc b.left b.right, cfg.mass k * (cfg.vel k + t * cfg.accel k) := by
      intro b hb
      have hb_mem : b ∈ (clusterLeftPartitionAt cfg t).blocks :=
        hflat ▸ List.mem_flatten.mpr ⟨runs[idx], List.getElem_mem hidx_r, hb⟩
      have hL : ∑ k ∈ Finset.Icc b.left b.right, cfg.mass k * velLeftAt cfg k t =
          (∑ k ∈ Finset.Icc b.left b.right, cfg.mass k) * blockVel cfg b t := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [velLeftAt_def, clusterLeftOf_def,
            ← (clusterLeftPartitionAt cfg t).eq_blockOf_of_mem hb_mem
              (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]
      rw [hL, blockVel_def, ← blockMass_def, mul_div_cancel₀ _ (blockMass_pos cfg b).ne']
    rw [List.map_congr_left hsub, chain_sum_eq runs[idx] hne hch, hl, hr, blockVel_def,
      mul_div_cancel₀ _ (blockMass_pos cfg B).ne']
  have hvel_B : ∀ k : Fin N, velAt cfg k t = blockVel cfg (P.blockOf k) t :=
    fun k ↦ by rw [velAt_def, clusterOf_def]
  have hmid : ∑ k : Fin N, blockVel cfg (P.blockOf k) t * (cfg.mass k * velLeftAt cfg k t) =
      ∑ k : Fin N, blockVel cfg (P.blockOf k) t ^ 2 * cfg.mass k := by
    rw [partition_sum_block_const P (fun B ↦ blockVel cfg B t),
      partition_sum_block_const P (fun B ↦ blockVel cfg B t ^ 2)]
    exact congrArg List.sum (List.map_congr_left fun B hB ↦ by
      rw [hmom B hB, ← blockMass_def]; ring)
  have hHS : ∑ k : Fin N, cfg.mass k * (velLeftAt cfg k t - velAt cfg k t) ^ 2 =
      ∑ k : Fin N, cfg.mass k * velLeftAt cfg k t ^ 2 -
        ∑ k : Fin N, cfg.mass k * velAt cfg k t ^ 2 := by
    have hexp : ∑ k : Fin N, cfg.mass k * (velLeftAt cfg k t - velAt cfg k t) ^ 2 =
        (∑ k : Fin N, cfg.mass k * velLeftAt cfg k t ^ 2) -
          2 * (∑ k : Fin N, blockVel cfg (P.blockOf k) t * (cfg.mass k * velLeftAt cfg k t)) +
          ∑ k : Fin N, blockVel cfg (P.blockOf k) t ^ 2 * cfg.mass k := by
      have hterm : ∀ k : Fin N, cfg.mass k * (velLeftAt cfg k t - velAt cfg k t) ^ 2 =
          cfg.mass k * velLeftAt cfg k t ^ 2 -
            2 * (blockVel cfg (P.blockOf k) t * (cfg.mass k * velLeftAt cfg k t)) +
            blockVel cfg (P.blockOf k) t ^ 2 * cfg.mass k := fun k ↦ by rw [hvel_B k]; ring
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    have hsq_B : ∑ k : Fin N, cfg.mass k * velAt cfg k t ^ 2 =
        ∑ k : Fin N, blockVel cfg (P.blockOf k) t ^ 2 * cfg.mass k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hvel_B k]; ring
    rw [hexp, hmid, hsq_B]; ring
  have hsq_eq : ∑ k : Fin N, cfg.mass k * velAt cfg k t ^ 2 =
      ∑ k : Fin N, cfg.mass k * velLeftAt cfg k t ^ 2 := by
    have hi := congrArg (fun m : FiniteMeasure ℝ ↦ ∫ x, x ^ 2 ∂(m : Measure ℝ)) heq
    simpa only [integral_velMassMeasure, integral_velLeftMassMeasure] using hi
  rw [← hsq_eq, sub_self] at hHS
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (cfg.pos_mass k).le (sq_nonneg _)] at hHS
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hHS j (Finset.mem_univ j))).resolve_left (cfg.pos_mass j).ne'))

/-- **Lemma 5.4 (Equality of conditional accelerations from equal velocity measures).** For `t > 0`,
if `velMassMeasure cfg t = velLeftMassMeasure cfg t`, then `velCondAccel cfg x t =
velLeftCondAccel cfg x t` for all `x : ℝ`. -/
theorem velCondAccel_eq_left_of_measure_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {t : ℝ} (ht : 0 < t)
    (heq : velMassMeasure cfg t = velLeftMassMeasure cfg t) (x : ℝ) :
    velCondAccel cfg x t = velLeftCondAccel cfg x t := by
  have hvel : (fun j : Fin N ↦ velLeftAt cfg j t) = fun j : Fin N ↦ velAt cfg j t :=
    funext (velLeftAt_eq_velAt_of_velMassMeasure_eq cfg ht heq)
  rw [velCondAccel, velLeftCondAccel, hvel]

/-- **Lemma 5.4 (Radon–Nikodym momentum limits).** The weighted momentum measure field `w μ` is
weakly càdlàg with weak right limit `w μ` and weak left limit `w⁻ μ⁻`, both as `C_c(ℝ, ℝ)`
pairings and as `SignedMeasure ℝ` pairings via `withDensityᵥ`. -/
theorem velMomentum_signedMeasure_limits {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) :
    IsWeaklyCadlagWeightedFieldOn Set.univ (velMassMeasure cfg) (velLeftMassMeasure cfg)
      (velCondAccel cfg) (velLeftCondAccel cfg) ∧
    (∀ (t : ℝ) (g : C_c(ℝ, ℝ)),
      Filter.Tendsto (fun s ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ;
          (velMassMeasure cfg s : Measure ℝ).withDensityᵥ (fun x ↦ velCondAccel cfg x s)])
        (nhdsWithin t (Set.Ioi t))
        (nhds (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ;
          (velMassMeasure cfg t : Measure ℝ).withDensityᵥ (fun x ↦ velCondAccel cfg x t)])) ∧
      Filter.Tendsto (fun s ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ;
          (velMassMeasure cfg s : Measure ℝ).withDensityᵥ (fun x ↦ velCondAccel cfg x s)])
        (nhdsWithin t (Set.Ici t))
        (nhds (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ;
          (velMassMeasure cfg t : Measure ℝ).withDensityᵥ (fun x ↦ velCondAccel cfg x t)])) ∧
      Filter.Tendsto (fun s ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ;
          (velMassMeasure cfg s : Measure ℝ).withDensityᵥ (fun x ↦ velCondAccel cfg x s)])
        (nhdsWithin t (Set.Iio t))
        (nhds (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ;
          (velLeftMassMeasure cfg t : Measure ℝ).withDensityᵥ
            (fun x ↦ velLeftCondAccel cfg x t)]))) := by
  have hlim_Ici : ∀ (g : C_c(ℝ, ℝ)) (t : ℝ),
      Filter.Tendsto (fun s ↦ ∫ x, g x * velCondAccel cfg x s ∂(velMassMeasure cfg s : Measure ℝ))
        (nhdsWithin t (Set.Ici t))
        (nhds (∫ x, g x * velCondAccel cfg x t ∂(velMassMeasure cfg t : Measure ℝ))) := by
    intro g t; simp_rw [integral_velMassMeasure_mul_velCondAccel]
    exact tendsto_finset_sum' Finset.univ _ _ _ fun j _ ↦ tendsto_const_nhds.mul
      (((g.continuous.continuousAt.tendsto).comp (velAt_continuousWithinAt_Ici cfg j t)).mul_const
        _)
  have hlim_Iio : ∀ (g : C_c(ℝ, ℝ)) (t : ℝ),
      Filter.Tendsto (fun s ↦ ∫ x, g x * velCondAccel cfg x s ∂(velMassMeasure cfg s : Measure ℝ))
        (nhdsWithin t (Set.Iio t))
        (nhds (∫ x, g x * velLeftCondAccel cfg x t ∂(velLeftMassMeasure cfg t : Measure ℝ))) := by
    intro g t
    simp_rw [integral_velMassMeasure_mul_velCondAccel,
      integral_velLeftMassMeasure_mul_velLeftCondAccel]
    exact tendsto_finset_sum' Finset.univ _ _ _ fun j _ ↦ tendsto_const_nhds.mul
      (((g.continuous.continuousAt.tendsto).comp (velAt_tendsto_left cfg j t)).mul_const _)
  have hw_int : ∀ s : ℝ, Integrable (fun x ↦ velCondAccel cfg x s)
      (velMassMeasure cfg s : Measure ℝ) :=
    fun s ↦ integrable_discreteMassMeasure cfg (fun j ↦ velAt cfg j s) _
  have hwL_int : ∀ t : ℝ, Integrable (fun x ↦ velLeftCondAccel cfg x t)
      (velLeftMassMeasure cfg t : Measure ℝ) :=
    fun t ↦ integrable_discreteMassMeasure cfg (fun j ↦ velLeftAt cfg j t) _
  refine ⟨(isWeaklyCadlagWeightedFieldOn_iff _ _ _ _ _).mpr
      ⟨fun t _ ↦ ⟨hw_int t, hwL_int t⟩, fun g t _ ↦ ⟨hlim_Ici g t, hlim_Iio g t⟩⟩, fun t g ↦ ?_⟩
  simp_rw [VectorMeasure.integral_mul_withDensityᵥ (hw_int _),
    VectorMeasure.integral_mul_withDensityᵥ (hwL_int t)]
  exact ⟨(hlim_Ici g t).mono_left (nhdsWithin_mono t Set.Ioi_subset_Ici_self),
    hlim_Ici g t, hlim_Iio g t⟩

/-! ### Remark 5.7: Zero Congestion, Delayed Onset, and Initial Discontinuity -/

/-- **Remark 5.7 (1).** If `congestionCoeff cfg v t = 0`, then all particles of velocity `v` at
time `t` have the same acceleration. -/
theorem congestionCoeff_zero_no_co_collision {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {v t : ℝ} (ha : congestionCoeff cfg v t = 0)
    {i j : Fin N} (hi : velAt cfg i t = v) (hj : velAt cfg j t = v) :
    accelAt cfg i t = accelAt cfg j t :=
  (congestionCoeff_eq_zero_iff_pairwise cfg v t).mp ha i j hi hj

/-- **Remark 5.7 (1) (Kinematic non-co-collision).** Distinct clusters sharing velocity `v` at time
`t` with `congestionCoeff cfg v t = 0` maintain constant spatial separation up to the next
collision event `t₁` and therefore cannot merge with each other at `t₁`. -/
theorem no_co_collision_of_congestionCoeff_zero {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {v t t₁ : ℝ} (ht₁ : t < t₁)
    (hshock : ∀ s ∈ shockTimes cfg, ¬ (t < s ∧ s < t₁))
    (ha : congestionCoeff cfg v t = 0) {i j : Fin N}
    (hi : velAt cfg i t = v) (hj : velAt cfg j t = v) (hpos : posAt cfg i t < posAt cfg j t) :
    posAt cfg i t₁ < posAt cfg j t₁ := by
  have hacc : accelAt cfg i t = accelAt cfg j t :=
    congestionCoeff_zero_no_co_collision cfg ha hi hj
  have hpos_eq : ∀ k : Fin N, posAt cfg k t₁ =
      posAt cfg k t + (t₁ - t) * velAt cfg k t + (1 / 2 : ℝ) * (t₁ - t) ^ 2 * accelAt cfg k t := by
    intro k; let B := clusterOf cfg k t
    have hq : posAt cfg k t₁ = blockPos cfg B t₁ := by
      rw [← blockPos_clusterLeftOf_eq cfg k t₁, clusterLeftOf_def,
        clusterLeftPartitionAt_eq_of_shockFree cfg ht₁ hshock, ← clusterOf_def]
    rw [hq, posAt_def, velAt_def, accelAt_def]
    change blockPos cfg B t₁ = blockPos cfg B t + (t₁ - t) * blockVel cfg B t +
      (1 / 2 : ℝ) * (t₁ - t) ^ 2 * blockAccel cfg B
    rw [blockPos_eq cfg B t₁, blockPos_eq cfg B t, blockVel_eq cfg B t]; ring
  rw [hpos_eq i, hpos_eq j, hi, hj, hacc]; linarith

/-- **Remark 5.7 (2) (Delay before onset of congestion).** There exists `δ > 0` such that
`congestionCoeff cfg x t = 0` for all `t ∈ Set.Ioo 0 δ` and all `x : ℝ`. -/
theorem congestionCoeff_delay_onset {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, ∀ x : ℝ, congestionCoeff cfg x t = 0 := by
  classical
  let T₀ : ℝ := match shockTimes cfg with | [] => 1 | s :: _ => s
  have hT₀_pos : 0 < T₀ := by
    dsimp [T₀]; cases hst : shockTimes cfg with
    | nil => exact zero_lt_one
    | cons s _ => exact shockTimes_pos cfg s (hst ▸ List.mem_cons_self)
  have hT₀_sf : ∀ s ∈ shockTimes cfg, ¬ (0 < s ∧ s < T₀) := by
    intro s hs hlt; dsimp [T₀] at hlt
    cases hst : shockTimes cfg with
    | nil => simp [hst] at hs
    | cons s₀ rest =>
        rw [hst] at hs hlt
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact lt_irrefl _ hlt.2
        · have hchain := shockTimes_strictMono cfg; rw [hst] at hchain
          exact (lt_asymm (isChain_lt_head id s₀ rest hchain s hs') hlt.2).elim
  let cross : Finset (Fin N × Fin N) :=
    (Finset.univ.product Finset.univ).filter fun p ↦
      cfg.vel p.1 ≠ cfg.vel p.2 ∧ cfg.accel p.1 ≠ cfg.accel p.2 ∧
        0 < (cfg.vel p.2 - cfg.vel p.1) / (cfg.accel p.1 - cfg.accel p.2)
  let ctimes : Finset ℝ := cross.image fun p ↦
    (cfg.vel p.2 - cfg.vel p.1) / (cfg.accel p.1 - cfg.accel p.2)
  let δ : ℝ := if h : ctimes.Nonempty then min T₀ (ctimes.min' h) else T₀
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hne
    · refine lt_min hT₀_pos ((Finset.lt_min'_iff _ hne).mpr fun t ht ↦ ?_)
      rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2.2.2
    · exact hT₀_pos
  have hδ_le_T₀ : δ ≤ T₀ := by
    dsimp [δ]; split_ifs with hne
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨δ, hδ_pos, fun t ht x ↦ (congestionCoeff_eq_zero_iff_pairwise cfg x t).mpr ?_⟩
  intro i j hi hj
  have hP : clusterPartitionAt cfg t = initialPartition N := by
    rw [← clusterPartitionAt_zero cfg]
    exact clusterPartitionAt_const_on_shockFree cfg hT₀_sf t ⟨ht.1.le, ht.2.trans_le hδ_le_T₀⟩
  have hv : ∀ k : Fin N, velAt cfg k t = cfg.vel k + t * cfg.accel k := fun k ↦ by
    rw [velAt_def, clusterOf_def, hP, ClusterPartition.blockOf_initial, blockVel_singleton]
  have ha : ∀ k : Fin N, accelAt cfg k t = cfg.accel k := fun k ↦ by
    rw [accelAt_def, clusterOf_def, hP, ClusterPartition.blockOf_initial, blockAccel_singleton]
  rw [ha i, ha j]
  by_contra hane
  have hveq : cfg.vel i + t * cfg.accel i = cfg.vel j + t * cfg.accel j := by
    rw [← hv i, ← hv j, hi, hj]
  by_cases hv0 : cfg.vel i = cfg.vel j
  · rw [hv0] at hveq; exact hane (mul_left_cancel₀ ht.1.ne' (by linarith))
  · have ht_eq : t = (cfg.vel j - cfg.vel i) / (cfg.accel i - cfg.accel j) := by
      have hdiff : cfg.accel i - cfg.accel j ≠ 0 := sub_ne_zero.mpr hane
      field_simp [hdiff]; linarith
    have ht_mem : t ∈ ctimes := Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hane, ht_eq ▸ ht.1⟩, ht_eq.symm⟩
    have hmin : δ ≤ t := by
      dsimp [δ]; split_ifs with hne
      · exact (min_le_right _ _).trans (Finset.min'_le _ _ ht_mem)
      · exact absurd ⟨t, ht_mem⟩ hne
    exact (not_le_of_gt ht.2) hmin

/-- **Remark 5.7 (3) (Initial discontinuity of `a μ`).** There exists a probability configuration
with `a(0, 0) = 1 / 4 ≠ 0` and `(a μ)(·, 0) ≠ 0`, yet `(a μ)(·, t) → 0 ≠ (a₀ μ₀)` as `t → 0⁺`. -/
theorem congestionCoeff_initial_discontinuity_example :
    ∃ (cfg : ParticleConfiguration 2),
      IsProbabilityConfig cfg ∧
      congestionCoeff cfg 0 0 = 1 / 4 ∧
      congestionCoeff cfg 0 0 ≠ 0 ∧
      (velInitMassMeasure cfg : Measure ℝ).withDensityᵥ (fun x ↦ congestionCoeff cfg x 0) ≠ 0 ∧
      (∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, ∀ x : ℝ, congestionCoeff cfg x t = 0) ∧
      (∀ g : C_c(ℝ, ℝ),
        Filter.Tendsto (fun t ↦ ∫ x, g x * congestionCoeff cfg x t
            ∂(velMassMeasure cfg t : Measure ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (∃ g : C_c(ℝ, ℝ),
        ∫ x, g x * congestionCoeff cfg x 0 ∂(velInitMassMeasure cfg : Measure ℝ) ≠ 0) := by
  let cfg : ParticleConfiguration 2 :=
    { pos := ![0, 1]
      vel := ![0, 0]
      mass := ![1 / 2, 1 / 2]
      accel := ![-1 / 2, 1 / 2]
      strictMono_pos := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num
      pos_mass := fun i ↦ by fin_cases i <;> norm_num }
  have hprob : IsProbabilityConfig cfg := by
    rw [IsProbabilityConfig_def, Fin.sum_univ_two]; dsimp [cfg]; norm_num
  have hvel0 : ∀ j : Fin 2, velAt cfg j 0 = 0 := fun j ↦ by
    rw [velAt_zero]; fin_cases j <;> simp [cfg]
  have hw0 : velCondAccel cfg 0 0 = 0 := by
    rw [velCondAccel_def]; split_ifs with h
    · rw [Finset.filter_true_of_mem (fun j _ ↦ hvel0 j), Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp [cfg]; norm_num
    · exact absurd ⟨0, hvel0 0⟩ h
  have ha0 : congestionCoeff cfg 0 0 = 1 / 4 := by
    rw [congestionCoeff_def]; split_ifs with h
    · rw [Finset.filter_true_of_mem (fun j _ ↦ hvel0 j), hw0, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [accelAt_zero, sub_zero]; dsimp [cfg]; norm_num
    · exact absurd ⟨0, hvel0 0⟩ h
  have hμ_zero : (velInitMassMeasure cfg : Measure ℝ) = Measure.dirac 0 := by
    rw [velInitMassMeasure_toMeasure, Fin.sum_univ_two]; dsimp [cfg]
    rw [← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hwd_ne :
      (velInitMassMeasure cfg : Measure ℝ).withDensityᵥ (fun x ↦ congestionCoeff cfg x 0) ≠ 0 := by
    intro h0
    have ha_int : Integrable (fun x ↦ congestionCoeff cfg x 0)
        (velInitMassMeasure cfg : Measure ℝ) :=
      integrable_discreteMassMeasure cfg (fun j ↦ velAt cfg j 0) _
    have happ := congrArg (fun ν : SignedMeasure ℝ ↦ ν {0}) h0
    rw [withDensityᵥ_apply ha_int (measurableSet_singleton 0), zero_apply,
      hμ_zero, setIntegral_dirac (fun x ↦ congestionCoeff cfg x 0) 0 {0}] at happ
    simp [ha0] at happ
  obtain ⟨δ, hδ, hdelay⟩ := congestionCoeff_delay_onset cfg
  have hlim : ∀ g : C_c(ℝ, ℝ),
      Filter.Tendsto (fun t ↦ ∫ x, g x * congestionCoeff cfg x t
          ∂(velMassMeasure cfg t : Measure ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro g; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    symm; refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.zero_apply]; rw [hdelay t ht x, mul_zero]
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : C_c(ℝ, ℝ) :=
    { toFun := χ.toFun
      continuous_toFun := χ.continuous
      hasCompactSupport' := χ.hasCompactSupport }
  have hg_ne : ∫ x, g x * congestionCoeff cfg x 0 ∂(velInitMassMeasure cfg : Measure ℝ) ≠ 0 := by
    rw [hμ_zero, integral_dirac,
      show g 0 = 1 from χ.one_of_mem_closedBall (by simp [χ.rIn_pos.le]), one_mul, ha0]
    norm_num
  exact ⟨cfg, hprob, ha0, by rw [ha0]; norm_num, hwd_ne, ⟨δ, hδ, hdelay⟩, hlim, ⟨g, hg_ne⟩⟩

/-- Equality of `velLeftMassMeasure cfg t` and `velMassMeasure cfg t` from identical integrals
against bounded continuous functions. -/
theorem velLeftMassMeasure_eq_velMassMeasure_of_forall_bcf {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ)
    (heq : ∀ g : ℝ →ᵇ ℝ, ∫ x, g x ∂(velLeftMassMeasure cfg t : Measure ℝ) =
      ∫ x, g x ∂(velMassMeasure cfg t : Measure ℝ)) :
    velLeftMassMeasure cfg t = velMassMeasure cfg t :=
  discreteMassMeasure_eq_of_forall_bcf_integral_eq cfg _ _ heq

end Papers.arxiv_2509_07207

end
