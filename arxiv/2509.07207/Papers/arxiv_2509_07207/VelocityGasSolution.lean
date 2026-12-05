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
public import Papers.arxiv_2509_07207.VelocityCongestionGas
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Velocity-Space Weak Solution, Threshold Measure, and Continuity Criteria

Formalization of the main theorem, stochastic threshold-crossing measure, and continuous-solution
corollaries of Subsection 5.2 (`arXiv:2509.07207`, Section 5.2):

## Main declarations
- `velocity_gas_weak_solution`: Proposition 5.5, proving that the
  velocity-space mass distribution `μ(·, t)`, conditional acceleration `w(x, t)`, and congestion
  variance `a(x, t)` form a weak solution of the discontinuous unforced pressureless gas system.
- `stochasticThresholdMeasure`, `jump_velMass_eq_expectation`, `jump_velMomentum_eq_expectation`,
  `dirac_sub_apply_trichotomy`: Remark 5.6 stochastic threshold-crossing signed measure `m` on
  `ℝ × ℝ` and its expectation identities.
- `ae_congestionCoeff_eq_zero`, `ae_condExp_accelProcess_iff_congestionCoeff_zero`,
  `velocity_gas_continuous_iff`, `velocity_gas_continuous_iff_condExp`,
  `velocity_gas_continuous_before_first_shock`: Corollary 5.8 characterization of continuous
  pressureless gas solutions without congestion and before the first shock time.
- `twoParticleVelocityCrossConfig`, `erratum_congestionMeasure_not_weakRightContinuous`:
  counterexample to weak right-continuity of `a μ` in Definition 5.1 vs Proposition 5.5.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_07207

open MeasureTheory Filter Topology
open scoped Distributions BoundedContinuousFunction CompactlySupported ENNReal NNReal Interval

/-! ### Private Finset-Integral and Interval-Integral Helpers -/

private lemma integrable_finset_sum_measure' {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (f : ℝ → ℝ) (hint : ∀ j ∈ s, Integrable f (μ j)) : Integrable f (∑ j ∈ s, μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hint a (Finset.mem_insert_self a s)).add_measure
        (ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure' {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (f : ℝ → ℝ) (hint : ∀ j ∈ s, Integrable f (μ j)) :
    ∫ x, f x ∂(∑ j ∈ s, μ j) = ∑ j ∈ s, ∫ x, f x ∂(μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure
        (hint a (Finset.mem_insert_self a s)) (integrable_finset_sum_measure' s μ f fun j hj ↦
        hint j (Finset.mem_insert_of_mem hj)), ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)]

private lemma integrable_finset_sum_fun' {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hint : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun ω ↦ ∑ j ∈ s, f j ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact (hint b (Finset.mem_insert_self b t)).add
        (ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun' {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hint : ∀ j ∈ s, Integrable (f j) μ) :
    ∫ ω, ∑ j ∈ s, f j ω ∂μ = ∑ j ∈ s, ∫ ω, f j ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hsub : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hint a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun' μ s f hsub), ih hsub]

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hint : ∀ j ∈ s, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y t hy ih =>
      simp_rw [Finset.sum_insert hy]
      exact (hint y (Finset.mem_insert_self y t)).add
        (ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hint : ∀ j ∈ s, IntervalIntegrable (f j) volume a b) :
    ∫ t in a..b, ∑ j ∈ s, f j t = ∑ j ∈ s, ∫ t in a..b, f j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have hsub : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
        fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.sum_insert hx]
      rw [intervalIntegral.integral_add (hint x (Finset.mem_insert_self x s))
        (intervalIntegrable_finset_sum' s f a b hsub), ih hsub]

private lemma partition_sum_block_const' {N : ℕ} [NeZero N] (P : ClusterPartition N)
    (g : ClusterBlock N → ℝ) (h : Fin N → ℝ) :
    ∑ j : Fin N, g (P.blockOf j) * h j =
      (P.blocks.map fun B ↦ g B * ∑ j ∈ Finset.Icc B.left B.right, h j).sum := by
  rw [← partition_sum_eq P]
  refine congrArg List.sum (List.map_congr_left fun B hB ↦ ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [(P.eq_blockOf_of_mem hB (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).symm]

private lemma partition_sum_accel_mul_eq_sq' {N : ℕ} [NeZero N]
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
    partition_sum_block_const' P (fun B ↦ φ B * blockAccel cfg B),
    partition_sum_block_const' P (fun B ↦ φ B * blockAccel cfg B ^ 2)]
  refine congrArg List.sum (List.map_congr_left fun B _ ↦ ?_)
  have hm_ne : blockMass cfg B ≠ 0 := (blockMass_pos cfg B).ne'
  rw [← blockMass_def, blockAccel_def]; field_simp [hm_ne]

/-! ### Proposition 5.5 and Remark 5.6: Weak Solution and Stochastic Threshold Measure -/

private lemma particle_vel_ftc_shockFree {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (f : SpaceTestFn) (i : Fin N) {p q : ℝ} (hpq : p < q)
    (hshock : ∀ s ∈ shockTimes cfg, ¬ (p < s ∧ s < q)) :
    IntervalIntegrable (fun s ↦ deriv f (velAt cfg i s) * accelAt cfg i s) volume p q ∧
      ∫ s in p..q, deriv f (velAt cfg i s) * accelAt cfg i s =
        f (velLeftAt cfg i q) - f (velAt cfg i p) := by
  let B := clusterOf cfg i p
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ f (blockVel cfg B r))
      (deriv f (blockVel cfg B s) * blockAccel cfg B) s := by
    intro s
    have h1 : HasDerivAt f (deriv f (blockVel cfg B s)) (blockVel cfg B s) :=
      (f.contDiff.differentiable (by decide) (blockVel cfg B s)).hasDerivAt
    have h2 : HasDerivAt (fun r ↦ blockVel cfg B r) (blockAccel cfg B) s := by
      rw [show (fun r ↦ blockVel cfg B r) = fun r ↦ blockVel₀ cfg B + r * blockAccel cfg B from
        funext (blockVel_eq cfg B)]
      simpa using ((hasDerivAt_id s).mul_const (blockAccel cfg B)).const_add (blockVel₀ cfg B)
    exact h1.comp s h2
  have hintB : IntervalIntegrable (fun s ↦ deriv f (blockVel cfg B s) * blockAccel cfg B)
      volume p q :=
    (((f.contDiff.continuous_deriv_one).comp (continuous_blockVel cfg B)).mul
      continuous_const).intervalIntegrable p q
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hintB
  have hae_ne : ∀ᵐ s ∂volume, s ≠ q := by simp [ae_iff]
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc p q →
      deriv f (velAt cfg i s) * accelAt cfg i s =
        deriv f (blockVel cfg B s) * blockAccel cfg B := by
    rw [Set.uIoc_of_le hpq.le]; filter_upwards [hae_ne] with s hne hs
    have hP := clusterPartitionAt_const_on_shockFree cfg hshock s ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩
    rw [velAt_def, accelAt_def, clusterOf_def, hP, ← clusterOf_def]
  have hae_res :
      (fun s ↦ deriv f (velAt cfg i s) * accelAt cfg i s) =ᵐ[volume.restrict (Set.uIoc p q)]
        fun s ↦ deriv f (blockVel cfg B s) * blockAccel cfg B :=
    (ae_restrict_iff' measurableSet_uIoc).mpr hae
  have hv_q : velLeftAt cfg i q = blockVel cfg B q := by
    rw [velLeftAt_def, clusterLeftOf_def, clusterLeftPartitionAt_eq_of_shockFree cfg hpq hshock,
      ← clusterOf_def]
  refine ⟨hintB.congr_ae hae_res.symm, (intervalIntegral.integral_congr_ae hae).trans ?_⟩
  rw [hftc, hv_q, velAt_def]

private lemma sum_filter_Ioc_shockTimes {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (J : ℝ → ℝ) (hzero : t₂ ∉ shockTimes cfg → J t₂ = 0) :
    ∑ s ∈ (shockTimes cfg).toFinset.filter (fun s ↦ t₁ < s ∧ s ≤ t₂), J s =
      (((shockTimes cfg).filter (fun s ↦ decide (t₁ < s ∧ s < t₂))).map J).sum + J t₂ := by
  classical
  have hnodup := (shockTimes_strictMono cfg).pairwise.nodup
  let mid := (shockTimes cfg).filter (fun s ↦ decide (t₁ < s ∧ s < t₂))
  have hmid_sum := List.sum_toFinset J (hnodup.filter (fun s ↦ decide (t₁ < s ∧ s < t₂)))
  by_cases hmem : t₂ ∈ shockTimes cfg
  · have hset : (shockTimes cfg).toFinset.filter (fun s ↦ t₁ < s ∧ s ≤ t₂) =
        insert t₂ mid.toFinset := by
      ext s; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, mid,
        List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨hs, h1, h2⟩ ↦ (eq_or_lt_of_le h2).elim Or.inl (fun hlt ↦ Or.inr ⟨hs, h1, hlt⟩),
        fun h ↦ h.elim (fun h ↦ by rw [h]; exact ⟨hmem, ht₁₂, le_rfl⟩)
          fun ⟨hs, h1, hlt⟩ ↦ ⟨hs, h1, hlt.le⟩⟩
    rw [hset, Finset.sum_insert (by simp [mid]), hmid_sum, add_comm]
  · have hset : (shockTimes cfg).toFinset.filter (fun s ↦ t₁ < s ∧ s ≤ t₂) = mid.toFinset := by
      ext s; simp only [Finset.mem_filter, List.mem_toFinset, mid, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨fun ⟨hs, h1, h2⟩ ↦ ⟨hs, h1, lt_of_le_of_ne h2 fun h ↦ hmem (h ▸ hs)⟩,
        fun ⟨hs, h1, hlt⟩ ↦ ⟨hs, h1, hlt.le⟩⟩
    rw [hset, hmid_sum, hzero hmem, add_zero]

private lemma sum_weight_mul_f_velAt_sub {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (f : SpaceTestFn) (w : Fin N → ℝ) {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) :
    IntervalIntegrable
        (fun t ↦ ∑ i : Fin N, w i * (deriv f (velAt cfg i t) * accelAt cfg i t)) volume t₁ t₂ ∧
      ∑ i : Fin N, w i * (f (velAt cfg i t₂) - f (velAt cfg i t₁)) =
        (∫ t in t₁..t₂, ∑ i : Fin N, w i * (deriv f (velAt cfg i t) * accelAt cfg i t)) +
          ∑ s ∈ (shockTimes cfg).toFinset.filter (fun s ↦ t₁ < s ∧ s ≤ t₂),
            ∑ i : Fin N, w i * (f (velAt cfg i s) - f (velLeftAt cfg i s)) := by
  let mid := (shockTimes cfg).filter (fun s ↦ decide (t₁ < s ∧ s < t₂))
  let pts := t₁ :: mid ++ [t₂]
  have hpts_ne : pts ≠ [] := List.cons_ne_nil _ _
  have hpart : ∀ i : Fin N,
      IntervalIntegrable (fun s ↦ deriv f (velAt cfg i s) * accelAt cfg i s) volume t₁ t₂ ∧
      f (velAt cfg i t₂) - f (velAt cfg i t₁) =
        (∫ s in t₁..t₂, deriv f (velAt cfg i s) * accelAt cfg i s) +
          ∑ s ∈ (shockTimes cfg).toFinset.filter (fun s ↦ t₁ < s ∧ s ≤ t₂),
            (f (velAt cfg i s) - f (velLeftAt cfg i s)) := by
    intro i
    have hadj : ∀ p ∈ adjPairs pts,
        IntervalIntegrable (fun s ↦ deriv f (velAt cfg i s) * accelAt cfg i s) volume p.1 p.2 ∧
          ∫ s in p.1..p.2, deriv f (velAt cfg i s) * accelAt cfg i s =
            (f (velAt cfg i p.2) - f (velAt cfg i p.1)) -
              (f (velAt cfg i p.2) - f (velLeftAt cfg i p.2)) := by
      intro p hp
      have hsf := adjPairs_pts_shockFree_Icc cfg ht₁₂ p hp
      obtain ⟨hint, heq⟩ := particle_vel_ftc_shockFree cfg f i hsf.1 hsf.2
      exact ⟨hint, by linarith⟩
    have hint_all := adjSum_integral (fun s ↦ deriv f (velAt cfg i s) * accelAt cfg i s)
      pts hpts_ne fun p hp ↦ (hadj p hp).1
    have hsplit : ∀ l : List ℝ,
        adjSum (fun x y ↦ (f (velAt cfg i y) - f (velAt cfg i x)) -
            (f (velAt cfg i y) - f (velLeftAt cfg i y))) l =
          adjSum (fun x y ↦ f (velAt cfg i y) - f (velAt cfg i x)) l -
            adjSum (fun _ y ↦ f (velAt cfg i y) - f (velLeftAt cfg i y)) l := by
      intro l; induction l with
      | nil => simp
      | cons a l' ih => cases l' with
          | nil => simp | cons b rest => simp only [adjSum_cons_cons, ih]; ring
    have hsum := adjSum_congr (fun x y ↦ ∫ s in x..y, deriv f (velAt cfg i s) * accelAt cfg i s)
      (fun x y ↦ (f (velAt cfg i y) - f (velAt cfg i x)) -
        (f (velAt cfg i y) - f (velLeftAt cfg i y))) pts fun p hp ↦ (hadj p hp).2
    have hint_eq := hint_all.2.symm.trans (hsum.trans (hsplit pts))
    have hh : pts.head hpts_ne = t₁ := rfl
    have hl : pts.getLast hpts_ne = t₂ := by simp [pts]
    rw [hh, hl, adjSum_sub (fun s ↦ f (velAt cfg i s)) pts hpts_ne, hh, hl] at hint_eq
    have hsnd : adjSum (fun _ y ↦ f (velAt cfg i y) - f (velLeftAt cfg i y)) pts =
        (mid.map (fun y ↦ f (velAt cfg i y) - f (velLeftAt cfg i y))).sum +
          (f (velAt cfg i t₂) - f (velLeftAt cfg i t₂)) := by
      simpa [pts] using adjSum_snd (fun y ↦ f (velAt cfg i y) - f (velLeftAt cfg i y))
        t₁ (mid ++ [t₂])
    have hjumps := sum_filter_Ioc_shockTimes cfg ht₁₂
      (fun y ↦ f (velAt cfg i y) - f (velLeftAt cfg i y)) fun hmem ↦ by
        rw [velAt_def, velLeftAt_def, clusterOf_def, clusterLeftOf_def,
          clusterLeftPartitionAt_eq_of_not_mem_shockTimes cfg hmem, sub_self]
    exact ⟨by simpa [hh, hl] using hint_all.1, by linarith⟩
  refine ⟨intervalIntegrable_finset_sum' Finset.univ _ t₁ t₂ fun i _ ↦
      (hpart i).1.const_mul (w i), ?_⟩
  have hsum_eq : ∑ i : Fin N, w i * (f (velAt cfg i t₂) - f (velAt cfg i t₁)) =
      (∑ i : Fin N, w i * ∫ t in t₁..t₂, deriv f (velAt cfg i t) * accelAt cfg i t) +
        ∑ i : Fin N, w i * ∑ s ∈ (shockTimes cfg).toFinset.filter (fun s ↦ t₁ < s ∧ s ≤ t₂),
          (f (velAt cfg i s) - f (velLeftAt cfg i s)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hpart i).2, mul_add]
  rw [hsum_eq]; congr 1
  · simp_rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral_finset_sum' Finset.univ _ t₁ t₂ fun i _ ↦
      (hpart i).1.const_mul (w i)).symm
  · simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- **Proposition 5.5.** The velocity-space mass measure field
`velMassMeasure cfg`, left-limit field `velLeftMassMeasure cfg`, conditional acceleration fields
`velCondAccel cfg` and `velLeftCondAccel cfg`, congestion coefficient `congestionCoeff cfg`, and
zero external force form a weak solution of the discontinuous forced pressureless gas system on
`ℝ × (0, ∞)`. Moreover, before the first shock time `T`, `velLeftMassMeasure` and
`velLeftCondAccel` agree with `velMassMeasure` and `velCondAccel` on `(0, T)`. -/
theorem velocity_gas_weak_solution {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    IsWeakSolutionForcedGas (velMassMeasure cfg) (velLeftMassMeasure cfg)
      (velCondAccel cfg) (velLeftCondAccel cfg) (congestionCoeff cfg) 0
      (velInitMassMeasure cfg) (velInitCondAccel cfg) 0 0 ∧
    ∀ T > 0, (∀ s ∈ shockTimes cfg, ¬ (0 < s ∧ s < T)) →
      ∀ t ∈ Set.Ioo 0 T,
        velLeftMassMeasure cfg t = velMassMeasure cfg t ∧
        ∀ x : ℝ, velLeftCondAccel cfg x t = velCondAccel cfg x t := by
  classical
  have hweak := velMassMeasure_weak_limits cfg
  have hmom := velMomentum_signedMeasure_limits cfg
  have hnot_shock_eq : ∀ {t : ℝ}, t ∉ shockTimes cfg →
      velLeftMassMeasure cfg t = velMassMeasure cfg t ∧
      ∀ x : ℝ, velLeftCondAccel cfg x t = velCondAccel cfg x t := by
    intro t hnt
    have hvel : ∀ j : Fin N, velLeftAt cfg j t = velAt cfg j t := fun j ↦ by
      rw [velLeftAt_def, velAt_def, clusterLeftOf_def, clusterOf_def,
        clusterLeftPartitionAt_eq_of_not_mem_shockTimes cfg hnt]
    exact ⟨FiniteMeasure.toMeasure_injective (by
        rw [velLeftMassMeasure_def, velMassMeasure_def]; simp_rw [hvel]),
      fun x ↦ by rw [velLeftCondAccel_def, velCondAccel_def]; simp_rw [hvel]⟩
  refine ⟨?_, fun T _ hsf t ht ↦ hnot_shock_eq fun hmem ↦ hsf t hmem ht⟩
  rw [isWeakSolutionForcedGas_iff]
  refine ⟨(isWeaklyCadlagMeasureField_iff _ _).mpr fun t ht ↦ ⟨(hweak.1 t ht.le).2, hweak.2 t ht⟩,
    (isWeaklyCadlagWeightedFieldOn_iff _ _ _ _ _).mpr
      ⟨fun t _ ↦ ((isWeaklyCadlagWeightedFieldOn_iff _ _ _ _ _).mp hmom.1).1 t trivial,
       fun g t _ ↦ ((isWeaklyCadlagWeightedFieldOn_iff _ _ _ _ _).mp hmom.1).2 g t trivial⟩,
    (isWeaklyCadlagSignedMeasureFieldOn_iff _ _).mpr ⟨0, fun _ _ _ ↦ by
      simp_rw [Pi.zero_apply, VectorMeasure.integral_zero_vectorMeasure]
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩,
    fun t _ ↦ ⟨integrable_velMassMeasure cfg t _, integrable_velMassMeasure cfg t _⟩,
    ⟨integrable_velInitMassMeasure cfg _, integrable_zero _ _ _⟩, ?_, ?_, ?_⟩
  · -- (E1): mass conservation in velocity space
    intro f t₁ t₂ _ ht₁₂
    obtain ⟨hsum_int, hsum⟩ := sum_weight_mul_f_velAt_sub cfg f cfg.mass ht₁₂
    have hL : ∫ x, f x ∂(velMassMeasure cfg t₂ : Measure ℝ) -
        ∫ x, f x ∂(velMassMeasure cfg t₁ : Measure ℝ) =
        ∑ i : Fin N, cfg.mass i * (f (velAt cfg i t₂) - f (velAt cfg i t₁)) := by
      simp_rw [integral_velMassMeasure, ← Finset.sum_sub_distrib, mul_sub]
    have hI_pt : ∀ t : ℝ,
        ∫ x, deriv f x * velCondAccel cfg x t ∂(velMassMeasure cfg t : Measure ℝ) =
        ∑ i : Fin N, cfg.mass i * (deriv f (velAt cfg i t) * accelAt cfg i t) := by
      intro t
      rw [integral_velMassMeasure_mul_velCondAccel]
      have h1 : ∑ i : Fin N, cfg.mass i * (deriv f (velAt cfg i t) * cfg.accel i) =
          ∑ i : Fin N, deriv f (blockVel cfg ((clusterPartitionAt cfg t).blockOf i) t) *
            (cfg.mass i * cfg.accel i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [velAt_def, clusterOf_def]; ring
      have h2 : ∑ i : Fin N, cfg.mass i * (deriv f (velAt cfg i t) * accelAt cfg i t) =
          ∑ i : Fin N, (deriv f (blockVel cfg ((clusterPartitionAt cfg t).blockOf i) t) *
            blockAccel cfg ((clusterPartitionAt cfg t).blockOf i)) * cfg.mass i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [velAt_def, accelAt_def, clusterOf_def]; ring
      rw [h1, h2,
        partition_sum_block_const' (clusterPartitionAt cfg t)
          (fun B ↦ deriv f (blockVel cfg B t)),
        partition_sum_block_const' (clusterPartitionAt cfg t)
          (fun B ↦ deriv f (blockVel cfg B t) * blockAccel cfg B)]
      refine congrArg List.sum (List.map_congr_left fun B _ ↦ ?_)
      rw [← blockMass_def, blockAccel_def, mul_assoc, div_mul_cancel₀ _ (blockMass_pos cfg B).ne']
    have hJ : jumpMeasureIntegral (velMassMeasure cfg) (velLeftMassMeasure cfg) f t₁ t₂ =
        ∑ s ∈ (shockTimes cfg).toFinset.filter (fun s ↦ t₁ < s ∧ s ≤ t₂),
          ∑ i : Fin N, cfg.mass i * (f (velAt cfg i s) - f (velLeftAt cfg i s)) := by
      rw [jumpMeasureIntegral_eq_sum _ _ (shockTimes cfg).toFinset fun t _ htJ ↦
        (hnot_shock_eq (by simpa using htJ)).1.symm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [integral_velMassMeasure, integral_velLeftMassMeasure, ← Finset.sum_sub_distrib,
        mul_sub]
    refine ⟨summableJumpMeasureIntegral_of_finite _ _ (shockTimes cfg).toFinset
        (fun t _ htJ ↦ (hnot_shock_eq (by simpa using htJ)).1.symm) f fun t _ ↦
          ⟨integrable_velMassMeasure cfg t f, integrable_velLeftMassMeasure cfg t f⟩,
      hsum_int.congr_ae (Eventually.of_forall fun t ↦ (hI_pt t).symm), ?_⟩
    rw [hL, intervalIntegral.integral_congr fun t _ ↦ hI_pt t, hJ, hsum]
  · -- (E2): momentum balance with congestion term
    intro f t₁ t₂ _ ht₁₂
    obtain ⟨hsum_int, hsum⟩ :=
      sum_weight_mul_f_velAt_sub cfg f (fun i ↦ cfg.mass i * cfg.accel i) ht₁₂
    have hL : ∫ x, f x * velCondAccel cfg x t₂ ∂(velMassMeasure cfg t₂ : Measure ℝ) -
        ∫ x, f x * velCondAccel cfg x t₁ ∂(velMassMeasure cfg t₁ : Measure ℝ) =
        ∑ i : Fin N, (cfg.mass i * cfg.accel i) * (f (velAt cfg i t₂) - f (velAt cfg i t₁)) := by
      simp_rw [integral_velMassMeasure_mul_velCondAccel, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hI_pt : ∀ t : ℝ,
        ∫ x, deriv f x * (velCondAccel cfg x t ^ 2 + congestionCoeff cfg x t)
          ∂(velMassMeasure cfg t : Measure ℝ) =
        ∑ i : Fin N,
          (cfg.mass i * cfg.accel i) * (deriv f (velAt cfg i t) * accelAt cfg i t) := by
      intro t
      rw [integral_velMassMeasure_mul_congestionCoeff_add_sq]
      have hsq := partition_sum_accel_mul_eq_sq' cfg (clusterPartitionAt cfg t)
        (fun B ↦ deriv f (blockVel cfg B t))
      have hvel : ∀ j : Fin N,
          deriv f (blockVel cfg ((clusterPartitionAt cfg t).blockOf j) t) =
            deriv f (velAt cfg j t) := fun j ↦ by rw [velAt_def, clusterOf_def]
      have hacc : ∀ j : Fin N,
          blockAccel cfg ((clusterPartitionAt cfg t).blockOf j) = accelAt cfg j t :=
        fun j ↦ by rw [accelAt_def, clusterOf_def]
      simp_rw [hvel, hacc] at hsq; rw [← hsq]
    have hν : ∫ t in t₁..t₂,
          ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; (0 : ℝ → SignedMeasure ℝ) t] = 0 := by
      simp_rw [Pi.zero_apply, VectorMeasure.integral_zero_vectorMeasure,
        intervalIntegral.integral_zero]
    let S : Finset (Set.Ioc t₁ t₂) := (shockTimes cfg).toFinset.subtype (· ∈ Set.Ioc t₁ t₂)
    have hsupp : ∀ t : Set.Ioc t₁ t₂, t ∉ S →
        ∫ x, f x * velCondAccel cfg x t ∂(velMassMeasure cfg t : Measure ℝ) -
          ∫ x, f x * velLeftCondAccel cfg x t ∂(velLeftMassMeasure cfg t : Measure ℝ) = 0 := by
      intro t htS
      obtain ⟨hm, hw⟩ := hnot_shock_eq fun hmem ↦
        htS (Finset.mem_subtype.mpr (List.mem_toFinset.mpr hmem))
      simp_rw [hm, hw, sub_self]
    have hJ : ∑' t : Set.Ioc t₁ t₂,
          (∫ x, f x * velCondAccel cfg x t ∂(velMassMeasure cfg t : Measure ℝ) -
            ∫ x, f x * velLeftCondAccel cfg x t ∂(velLeftMassMeasure cfg t : Measure ℝ)) =
        ∑ s ∈ (shockTimes cfg).toFinset.filter (fun s ↦ t₁ < s ∧ s ≤ t₂),
          ∑ i : Fin N, (cfg.mass i * cfg.accel i) *
            (f (velAt cfg i s) - f (velLeftAt cfg i s)) := by
      refine (tsum_eq_sum hsupp).trans (Finset.sum_bij (fun t _ ↦ (t : ℝ))
        (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp ht, t.2.1, t.2.2⟩)
        (fun _ _ _ _ hab ↦ Subtype.ext hab)
        (fun s hs ↦ let ⟨hsJ, h1, h2⟩ := Finset.mem_filter.mp hs
          ⟨⟨s, h1, h2⟩, Finset.mem_subtype.mpr hsJ, rfl⟩)
        fun t _ ↦ ?_)
      rw [integral_velMassMeasure_mul_velCondAccel,
        integral_velLeftMassMeasure_mul_velLeftCondAccel, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    refine ⟨hsum_int.congr_ae (Eventually.of_forall fun t ↦ (hI_pt t).symm),
      by simp_rw [Pi.zero_apply, VectorMeasure.integral_zero_vectorMeasure]
         exact intervalIntegrable_const,
      summable_of_ne_finset_zero hsupp, ?_⟩
    rw [hL, intervalIntegral.integral_congr fun t _ ↦ hI_pt t, hν, add_zero, hJ, hsum]
  · -- (E3)-(E6): initial convergence at `t → 0⁺`
    intro g; obtain ⟨δ, hδ, hdelay⟩ := congestionCoeff_delay_onset cfg
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [velInitMassMeasure_def]; exact tendsto_integral_of_isWeakRightLimit (hweak.1 0 le_rfl).1 g
    · simp only [Pi.zero_apply, mul_zero, integral_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      symm; refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.zero_apply]; rw [hdelay t ht x, mul_zero]
    · simp_rw [velInitMassMeasure_def, velInitCondAccel_def]
      exact (((isWeaklyCadlagWeightedFieldOn_iff _ _ _ _ _).mp hmom.1).2 g 0 trivial).1.mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    · simp_rw [Pi.zero_apply, VectorMeasure.integral_zero_vectorMeasure]; exact tendsto_const_nhds

/-- **Remark 5.6.** Stochastic threshold-crossing signed measure
`m = ∑_{t ∈ J} (δ_{V_t} - δ_{V_{t⁻}}) ⊗ δ_t` on `ℝ × ℝ`. -/
noncomputable def stochasticThresholdMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (J : Finset ℝ) (ω : Ω) :
    SignedMeasure (ℝ × ℝ) :=
  ∑ t ∈ J,
    (((Measure.dirac (velProcess cfg X₀ t ω)).prod (Measure.dirac t)).toSignedMeasure -
      ((Measure.dirac (velLeftProcess cfg X₀ t ω)).prod (Measure.dirac t)).toSignedMeasure)

/-- Definitional unfolding of `stochasticThresholdMeasure`. -/
theorem stochasticThresholdMeasure_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (J : Finset ℝ) (ω : Ω) :
    stochasticThresholdMeasure cfg X₀ J ω =
      ∑ t ∈ J,
        (((Measure.dirac (velProcess cfg X₀ t ω)).prod (Measure.dirac t)).toSignedMeasure -
          ((Measure.dirac (velLeftProcess cfg X₀ t ω)).prod
            (Measure.dirac t)).toSignedMeasure) := by unfold stochasticThresholdMeasure; rfl

private lemma integral_stochasticThresholdMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} (X₀ : Ω → ℝ) (J : Finset ℝ) (ω : Ω)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    ∫ᵛ p, f p.1 ∂[ContinuousLinearMap.mul ℝ ℝ; stochasticThresholdMeasure cfg X₀ J ω] =
      ∑ t ∈ J, (f (velProcess cfg X₀ t ω) - f (velLeftProcess cfg X₀ t ω)) := by
  classical
  let g : ℝ × ℝ → ℝ := fun p ↦ f p.1
  have hvm_int : ∀ (ν : SignedMeasure (ℝ × ℝ)), ν.Integrable g := fun _ ↦
    Integrable.of_bound (hf_meas.comp measurable_fst).aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ hf_bdd p.1)
  have hm_int : ∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ], Integrable g μ := fun _ _ ↦
    Integrable.of_bound (hf_meas.comp measurable_fst).aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ hf_bdd p.1)
  rw [stochasticThresholdMeasure_def]
  induction J using Finset.induction_on with
  | empty => simp [VectorMeasure.integral_zero_vectorMeasure]
  | insert t J ht ih =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht,
        VectorMeasure.integral_add_vectorMeasure (hvm_int _) (hvm_int _), ih,
        VectorMeasure.integral_mul_toSignedMeasure_sub (hm_int _) (hm_int _),
        Measure.dirac_prod_dirac, Measure.dirac_prod_dirac, integral_dirac, integral_dirac]

/-- **Remark 5.6 (Mass jump expectation).** For any finite set `J` of nonnegative times and
bounded measurable `f : ℝ → ℝ`, `E[∫ f ∂m] = ∑_{t ∈ J} E[f(V_t) - f(V_{t⁻})] = ∫ f ∂Δ(μ)`. -/
theorem jump_velMass_eq_expectation {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) (J : Finset ℝ) (hJ : ∀ t ∈ J, 0 ≤ t)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    ∫ ω, ∫ᵛ p, f p.1 ∂[ContinuousLinearMap.mul ℝ ℝ; stochasticThresholdMeasure cfg X₀ J ω] ∂ℙ =
      ∑ t ∈ J, ∫ ω, (f (velProcess cfg X₀ t ω) - f (velLeftProcess cfg X₀ t ω)) ∂ℙ ∧
    ∑ t ∈ J, ∫ ω, (f (velProcess cfg X₀ t ω) - f (velLeftProcess cfg X₀ t ω)) ∂ℙ =
      ∑ t ∈ J, (∫ x, f x ∂(velMassMeasure cfg t : Measure ℝ) -
        ∫ x, f x ∂(velLeftMassMeasure cfg t : Measure ℝ)) := by
  have h1_int : ∀ t : ℝ, Integrable (fun ω ↦ f (velProcess cfg X₀ t ω)) ℙ := fun t ↦
    Integrable.of_bound (show Measurable fun ω ↦ f (velProcess cfg X₀ t ω) from
      hf_meas.comp (measurable_velProcess cfg hX₀_meas t)).aestronglyMeasurable
      C (Eventually.of_forall fun ω ↦ hf_bdd _)
  have h2_int : ∀ t : ℝ, Integrable (fun ω ↦ f (velLeftProcess cfg X₀ t ω)) ℙ := fun t ↦
    Integrable.of_bound (show Measurable fun ω ↦ f (velLeftProcess cfg X₀ t ω) from
      hf_meas.comp (measurable_velLeftProcess cfg hX₀_meas t)).aestronglyMeasurable
      C (Eventually.of_forall fun ω ↦ hf_bdd _)
  have h1 : ∫ ω, ∫ᵛ p, f p.1
        ∂[ContinuousLinearMap.mul ℝ ℝ; stochasticThresholdMeasure cfg X₀ J ω] ∂ℙ =
      ∑ t ∈ J, ∫ ω, (f (velProcess cfg X₀ t ω) - f (velLeftProcess cfg X₀ t ω)) ∂ℙ := by
    simp_rw [integral_stochasticThresholdMeasure cfg X₀ J _ hf_meas hf_bdd]
    exact integral_finset_sum_fun' ℙ J _ fun t _ ↦ (h1_int t).sub (h2_int t)
  refine ⟨h1, Finset.sum_congr rfl fun t ht ↦ ?_⟩
  rw [integral_sub (h1_int t) (h2_int t),
    ← map_velProcess_eq_velMassMeasure cfg ℙ hX₀_meas hX₀_law (hJ t ht),
    ← map_velLeftProcess_eq_velLeftMassMeasure cfg ℙ hX₀_meas hX₀_law t,
    integral_map (measurable_velProcess cfg hX₀_meas t).aemeasurable hf_meas.aestronglyMeasurable
      (f := f),
    integral_map (measurable_velLeftProcess cfg hX₀_meas t).aemeasurable
      hf_meas.aestronglyMeasurable (f := f)]

/-- **Remark 5.6 (Momentum jump expectation).** For any finite set `J` of nonnegative times and
bounded measurable `f : ℝ → ℝ`, `E[Γ₀ ∫ f ∂m] = ∑_{t ∈ J} E[Γ₀ (f(V_t) - f(V_{t⁻}))] =
∑_{t ∈ J} (∫ f w dμ(t) - ∫ f w⁻ dμ⁻(t))`. -/
theorem jump_velMomentum_eq_expectation {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) (J : Finset ℝ) (hJ : ∀ t ∈ J, 0 ≤ t)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    ∫ ω, initialAccelFn cfg (X₀ ω) *
        (∫ᵛ p, f p.1 ∂[ContinuousLinearMap.mul ℝ ℝ; stochasticThresholdMeasure cfg X₀ J ω]) ∂ℙ =
      ∑ t ∈ J, ∫ ω, initialAccelFn cfg (X₀ ω) *
        (f (velProcess cfg X₀ t ω) - f (velLeftProcess cfg X₀ t ω)) ∂ℙ ∧
    ∑ t ∈ J, ∫ ω, initialAccelFn cfg (X₀ ω) *
        (f (velProcess cfg X₀ t ω) - f (velLeftProcess cfg X₀ t ω)) ∂ℙ =
      ∑ t ∈ J, (∫ x, f x * velCondAccel cfg x t ∂(velMassMeasure cfg t : Measure ℝ) -
        ∫ x, f x * velLeftCondAccel cfg x t ∂(velLeftMassMeasure cfg t : Measure ℝ)) := by
  have hΓ₀_meas : Measurable (fun ω ↦ initialAccelFn cfg (X₀ ω)) :=
    (measurable_initialAccelFn cfg).comp hX₀_meas
  have h_prod_int : ∀ (Z : Ω → ℝ), Measurable Z → (∀ ω, |Z ω| ≤ C) →
      Integrable (fun ω ↦ initialAccelFn cfg (X₀ ω) * Z ω) ℙ := by
    intro Z hZ hZ_bdd
    refine Integrable.of_bound (hΓ₀_meas.mul hZ).aestronglyMeasurable
      ((∑ j : Fin N, |cfg.accel j|) * C) ?_
    filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law] with ω ⟨j, hj⟩
    rw [Real.norm_eq_abs, abs_mul, ← hj, initialAccelFn_pos]
    exact mul_le_mul
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (cfg.accel k)) (Finset.mem_univ j))
      (hZ_bdd ω) (abs_nonneg _) (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
  have hV_int : ∀ t : ℝ, Integrable (fun ω ↦ initialAccelFn cfg (X₀ ω) *
      f (velProcess cfg X₀ t ω)) ℙ := fun t ↦
    h_prod_int _ (show Measurable fun ω ↦ f (velProcess cfg X₀ t ω) from
      hf_meas.comp (measurable_velProcess cfg hX₀_meas t)) fun ω ↦ hf_bdd _
  have hVL_int : ∀ t : ℝ, Integrable (fun ω ↦ initialAccelFn cfg (X₀ ω) *
      f (velLeftProcess cfg X₀ t ω)) ℙ := fun t ↦
    h_prod_int _ (show Measurable fun ω ↦ f (velLeftProcess cfg X₀ t ω) from
      hf_meas.comp (measurable_velLeftProcess cfg hX₀_meas t)) fun ω ↦ hf_bdd _
  have hmul_sub : ∀ t : ℝ, (fun ω ↦ initialAccelFn cfg (X₀ ω) *
        (f (velProcess cfg X₀ t ω) - f (velLeftProcess cfg X₀ t ω))) =
      fun ω ↦ initialAccelFn cfg (X₀ ω) * f (velProcess cfg X₀ t ω) -
        initialAccelFn cfg (X₀ ω) * f (velLeftProcess cfg X₀ t ω) :=
    fun _ ↦ funext fun _ ↦ by ring
  have h1 : ∫ ω, initialAccelFn cfg (X₀ ω) * (∫ᵛ p, f p.1
        ∂[ContinuousLinearMap.mul ℝ ℝ; stochasticThresholdMeasure cfg X₀ J ω]) ∂ℙ =
      ∑ t ∈ J, ∫ ω, initialAccelFn cfg (X₀ ω) *
        (f (velProcess cfg X₀ t ω) - f (velLeftProcess cfg X₀ t ω)) ∂ℙ := by
    simp_rw [integral_stochasticThresholdMeasure cfg X₀ J _ hf_meas hf_bdd, Finset.mul_sum]
    exact integral_finset_sum_fun' ℙ J _ fun t _ ↦ by
      rw [hmul_sub t]; exact (hV_int t).sub (hVL_int t)
  refine ⟨h1, Finset.sum_congr rfl fun t ht ↦ ?_⟩
  rw [hmul_sub t, integral_sub (hV_int t) (hVL_int t)]
  have heval : ∀ (Y : Ω → ℝ) (pts : Fin N → ℝ)
      (hY_pos : ∀ᵐ ω ∂ℙ, ∀ j : Fin N, X₀ ω = cfg.pos j → Y ω = pts j),
      ∫ ω, initialAccelFn cfg (X₀ ω) * f (Y ω) ∂ℙ =
        ∑ j : Fin N, cfg.mass j * (f (pts j) * cfg.accel j) := by
    intro Y pts hY_pos
    let φ : ℝ → ℝ := fun x ↦
      ∑ j : Fin N, Set.indicator {cfg.pos j} (fun _ ↦ cfg.accel j * f (pts j)) x
    have hφ_meas : Measurable φ :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.indicator (measurableSet_singleton (cfg.pos j))
    have hae : (fun ω ↦ initialAccelFn cfg (X₀ ω) * f (Y ω)) =ᵐ[ℙ] fun ω ↦ φ (X₀ ω) := by
      filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law, hY_pos] with ω ⟨j₀, hj₀⟩ hYω
      rw [← hj₀, initialAccelFn_pos, hYω j₀ hj₀.symm]
      dsimp [φ]
      simp only [Set.indicator_apply, Set.mem_singleton_iff, cfg.strictMono_pos.injective.eq_iff,
        Finset.sum_ite_eq Finset.univ j₀ (fun j ↦ cfg.accel j * f (pts j)), Finset.mem_univ,
        ↓reduceIte]
    rw [integral_congr_ae hae,
      ← integral_map hX₀_meas.aemeasurable hφ_meas.aestronglyMeasurable (f := φ), hX₀_law,
      initialMassMeasure_def, integral_finset_sum_measure' Finset.univ _ φ fun j _ ↦
        (integrable_dirac (by simp : ‖φ (cfg.pos j)‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (cfg.pos_mass j).le, integral_dirac,
      smul_eq_mul]
    dsimp [φ]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, cfg.strictMono_pos.injective.eq_iff,
      Finset.sum_ite_eq Finset.univ j (fun k ↦ cfg.accel k * f (pts k)), Finset.mem_univ,
      ↓reduceIte]
    ring
  rw [integral_velMassMeasure_mul_velCondAccel, integral_velLeftMassMeasure_mul_velLeftCondAccel,
    heval (velProcess cfg X₀ t) (fun j ↦ velAt cfg j t)
      (Filter.Eventually.of_forall fun _ _ hj ↦ velProcess_pos cfg (hJ t ht) hj),
    heval (velLeftProcess cfg X₀ t) (fun j ↦ velLeftAt cfg j t)
      (Filter.Eventually.of_forall fun _ _ hj ↦ velLeftProcess_pos cfg t hj)]

/-- **Remark 5.6 (Threshold-crossing trichotomy).** `(δ_{x} - δ_{y})(A)` evaluates to `+1` on entry
(`x ∈ A, y ∉ A`), `-1` on exit (`x ∉ A, y ∈ A`), and `0` when `x ∈ A ↔ y ∈ A`. -/
theorem dirac_sub_apply_trichotomy (x y : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (x ∈ A ∧ y ∉ A →
      ((Measure.dirac x).toSignedMeasure - (Measure.dirac y).toSignedMeasure) A = 1) ∧
    (x ∉ A ∧ y ∈ A →
      ((Measure.dirac x).toSignedMeasure - (Measure.dirac y).toSignedMeasure) A = -1) ∧
    ((x ∈ A ↔ y ∈ A) →
      ((Measure.dirac x).toSignedMeasure - (Measure.dirac y).toSignedMeasure) A = 0) := by
  classical
  rw [sub_apply, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA]
  simp only [Measure.real, Measure.dirac_apply' x hA, Measure.dirac_apply' y hA]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_, fun hiff ↦ ?_⟩
  · simp [hx, hy]
  · simp [hx, hy]
  · by_cases hx : x ∈ A
    · have hy : y ∈ A := hiff.mp hx; simp [hx, hy]
    · have hy : y ∉ A := fun hy ↦ hx (hiff.mpr hy); simp [hx, hy]

/-! ### Corollary 5.8: Continuous Weak Solutions and Zero-Congestion Criterion -/

private lemma congestionCoeff_nonzero_on_shockFree_finite {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (p : ℝ) {I : Set ℝ}
    (hconst : ∀ t ∈ I, clusterPartitionAt cfg t = clusterPartitionAt cfg p) :
    Set.Finite {t : ℝ | t ∈ I ∧ ∃ x : ℝ, congestionCoeff cfg x t ≠ 0} := by
  classical
  let P := clusterPartitionAt cfg p
  let S : Finset ℝ := ((Finset.univ.product Finset.univ).filter fun ij : Fin N × Fin N ↦
      blockAccel cfg (P.blockOf ij.1) ≠ blockAccel cfg (P.blockOf ij.2)).image fun ij ↦
    (blockVel₀ cfg (P.blockOf ij.2) - blockVel₀ cfg (P.blockOf ij.1)) /
      (blockAccel cfg (P.blockOf ij.1) - blockAccel cfg (P.blockOf ij.2))
  refine S.finite_toSet.subset fun t ⟨htI, x, hax⟩ ↦ ?_
  have hne_pair : ∃ i j : Fin N,
      velAt cfg i t = velAt cfg j t ∧ accelAt cfg i t ≠ accelAt cfg j t := by
    by_contra! hpair
    exact hax ((congestionCoeff_eq_zero_iff_pairwise cfg x t).mpr fun i j hi hj ↦
      hpair i j (hi.trans hj.symm))
  rcases hne_pair with ⟨i, j, hv, ha⟩
  have hbi : clusterOf cfg i t = P.blockOf i := by rw [clusterOf_def, hconst t htI]
  have hbj : clusterOf cfg j t = P.blockOf j := by rw [clusterOf_def, hconst t htI]
  rw [accelAt_def, accelAt_def, hbi, hbj] at ha
  rw [velAt_def, velAt_def, hbi, hbj, blockVel_eq, blockVel_eq] at hv
  have hteq : t = (blockVel₀ cfg (P.blockOf j) - blockVel₀ cfg (P.blockOf i)) /
      (blockAccel cfg (P.blockOf i) - blockAccel cfg (P.blockOf j)) := by
    have hdiff : blockAccel cfg (P.blockOf i) - blockAccel cfg (P.blockOf j) ≠ 0 :=
      sub_ne_zero.mpr ha
    field_simp [hdiff]; linarith
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hteq.symm⟩)

private lemma congestionCoeff_nonzero_times_finite {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) :
    Set.Finite {t : ℝ | 0 < t ∧ ∃ x : ℝ, congestionCoeff cfg x t ≠ 0} := by
  have haux : ∀ (l : List ℝ) (p : ℝ),
      l.Pairwise (· < ·) → (∀ s ∈ l, p < s) → (∀ s ∈ shockTimes cfg, p < s → s ∈ l) →
      Set.Finite {t : ℝ | p < t ∧ ∃ x : ℝ, congestionCoeff cfg x t ≠ 0} := by
    intro l; induction l with
    | nil =>
        intro p _ _ hsub
        exact (congestionCoeff_nonzero_on_shockFree_finite cfg p (I := Set.Ioi p) fun t ht ↦
          clusterPartitionAt_const_on_shockFree cfg (fun s hs hlt ↦ by simpa using hsub s hs hlt.1)
            t ⟨le_of_lt ht, lt_add_one t⟩).subset fun t ⟨hpt, hx⟩ ↦ ⟨hpt, hx⟩
    | cons q rest ih =>
        intro p hpw hgt hsub; rw [List.pairwise_cons] at hpw
        have hpq : p < q := hgt q List.mem_cons_self
        have hno_pq : ∀ s ∈ shockTimes cfg, ¬ (p < s ∧ s < q) := by
          intro s hs hlt
          rcases List.mem_cons.mp (hsub s hs hlt.1) with rfl | hrest
          · exact lt_irrefl _ hlt.2
          · exact lt_irrefl _ (lt_trans hlt.2 (hpw.1 s hrest))
        have h1 : Set.Finite {t : ℝ | p < t ∧ t < q ∧ ∃ x : ℝ, congestionCoeff cfg x t ≠ 0} :=
          (congestionCoeff_nonzero_on_shockFree_finite cfg p (I := Set.Ioo p q) fun t ht ↦
            clusterPartitionAt_const_on_shockFree cfg hno_pq t ⟨le_of_lt ht.1, ht.2⟩).subset
            fun t ⟨h1, h2, hx⟩ ↦ ⟨⟨h1, h2⟩, hx⟩
        have h2 := ih q hpw.2 (fun s hs ↦ hpw.1 s hs) fun s hs hqs ↦ by
          rcases List.mem_cons.mp (hsub s hs (hpq.trans hqs)) with rfl | hrest
          · exact absurd hqs (lt_irrefl _)
          · exact hrest
        refine ((h1.union (Set.finite_singleton q)).union h2).subset fun t ⟨hpt, hx⟩ ↦ ?_
        rcases lt_trichotomy t q with htq | rfl | hqt
        · exact Or.inl (Or.inl ⟨hpt, htq, hx⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hqt, hx⟩
  exact haux (shockTimes cfg) 0 (shockTimes_strictMono cfg).pairwise
    (fun s hs ↦ shockTimes_pos cfg s hs) (fun _ hs _ ↦ hs)

/-- Unconditionally, `congestionCoeff cfg x t = 0` for all `x` and Lebesgue-almost every `t > 0`.
-/
theorem ae_congestionCoeff_eq_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ x : ℝ, congestionCoeff cfg x t = 0 := by
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  have hzero : volume {t : ℝ | 0 < t ∧ ∃ x : ℝ, congestionCoeff cfg x t ≠ 0} = 0 :=
    (congestionCoeff_nonzero_times_finite cfg).measure_zero volume
  refine measure_mono_null (fun t ht ↦ ?_) hzero
  push Not at ht
  obtain ⟨ht_pos, x, hne⟩ := ht
  exact ⟨ht_pos, x, hne⟩

/-- Equivalence between `Γ_t = E[Γ_t | V_t]` `ℙ`-a.s. and vanishing of `a(·, t)` on particle
velocities at time `t ≥ 0`. -/
theorem ae_condExp_accelProcess_iff_congestionCoeff_zero {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) {t : ℝ} (ht : 0 ≤ t) :
    (accelProcess cfg X₀ t =ᵐ[ℙ]
      ℙ[accelProcess cfg X₀ t | MeasurableSpace.comap (velProcess cfg X₀ t) inferInstance]) ↔
      ∀ x ∈ Set.range (fun j ↦ velAt cfg j t), congestionCoeff cfg x t = 0 := by
  obtain ⟨hw₁, hw₂⟩ := velCondAccel_ae_eq_condExp cfg ℙ hX₀_meas hX₀_law ht
  have hw_ae := hw₁.trans hw₂.symm
  constructor
  · intro hce x hx; rcases hx with ⟨j, rfl⟩
    rw [congestionCoeff_eq_zero_iff]; intro k hk
    have hae : ∀ᵐ ω ∂ℙ,
        eulerAccel cfg (flowPos cfg (X₀ ω) t) t =
          velCondAccel cfg (eulerVel cfg (flowPos cfg (X₀ ω) t) t) t := by
      filter_upwards [hce, hw_ae] with ω h1 h2
      simpa only [accelProcess_apply, velProcess_apply] using h1.trans h2.symm
    have hval := ae_of_forall_pos_eq cfg ℙ hX₀_meas hX₀_law
      (fun y ↦ eulerAccel cfg (flowPos cfg y t) t =
        velCondAccel cfg (eulerVel cfg (flowPos cfg y t) t) t) hae k
    rwa [flowPos_pos, eulerAccel_posAt cfg k ht, eulerVel_posAt cfg k ht, hk] at hval
  · intro ha
    filter_upwards [ae_exists_pos_eq cfg ℙ hX₀_meas hX₀_law, hw_ae] with ω ⟨j, hj⟩ h2
    rw [← h2, accelProcess_apply, ← hj, flowPos_pos, eulerAccel_posAt cfg j ht,
      velProcess_pos cfg ht hj.symm]
    exact (congestionCoeff_eq_zero_iff cfg (velAt cfg j t) t).mp
      (ha (velAt cfg j t) ⟨j, rfl⟩) j rfl

private lemma isWeakSolutionContinuousGasOn_of_eqOn {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {I : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0)
    (hleft : ∀ t ∈ I, velLeftMassMeasure cfg t = velMassMeasure cfg t)
    (ha_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ∀ x ∈ Set.range (fun j ↦ velAt cfg j t), congestionCoeff cfg x t = 0) :
    IsWeakSolutionContinuousGasOn I (velMassMeasure cfg) (velCondAccel cfg) (fun _ _ ↦ 0)
      (velInitMassMeasure cfg) (velInitCondAccel cfg) (fun _ ↦ 0) := by
  have hweak := velMassMeasure_weak_limits cfg
  have hmom := velMomentum_signedMeasure_limits cfg
  have hprop := (velocity_gas_weak_solution cfg).1
  rw [isWeakSolutionForcedGas_iff] at hprop
  rcases hprop with ⟨_, _, _, _, _, hE1, hE2, hinit⟩
  have htend_fm : ∀ {f : ℝ → FiniteMeasure ℝ} {t : ℝ},
      Filter.Tendsto f (nhdsWithin t (Set.Ici t)) (nhds (f t)) →
      Filter.Tendsto f (nhdsWithin t (Set.Iio t)) (nhds (f t)) → ContinuousAt f t := by
    intro f t hR hL
    rw [ContinuousAt]
    simpa [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ] using hL.sup hR
  have htend_r : ∀ {f : ℝ → ℝ} {t : ℝ},
      Filter.Tendsto f (nhdsWithin t (Set.Ici t)) (nhds (f t)) →
      Filter.Tendsto f (nhdsWithin t (Set.Iio t)) (nhds (f t)) → ContinuousAt f t := by
    intro f t hR hL
    rw [ContinuousAt]
    simpa [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ] using hL.sup hR
  rw [isWeakSolutionContinuousGasOn_iff]
  refine ⟨?_, ?_, fun t _ ↦ ⟨integrable_velMassMeasure cfg t _, integrable_velMassMeasure cfg t _,
        integrable_zero _ _ _⟩,
    fun _ ↦ ⟨integrable_velInitMassMeasure cfg _, integrable_zero _ _ _⟩, ?_, ?_, ?_⟩
  · intro t ht
    have h0 := (isWeakLeftLimit_iff _ _ _).mp (hweak.2 t (hI_pos ht))
    rw [hleft t ht] at h0
    exact htend_fm (hweak.1 t (hI_pos ht).le).2 h0
  · intro g t ht
    have hwa := velCondAccel_eq_left_of_measure_eq cfg (hI_pos ht) (hleft t ht).symm
    have hcad := ((isWeaklyCadlagWeightedFieldOn_iff _ _ _ _ _).mp hmom.1).2 g t trivial
    have hL := hcad.2
    rw [hleft t ht] at hL
    simp_rw [← hwa] at hL
    exact ⟨htend_r hcad.1 hL, by simp only [mul_zero, integral_zero]; exact continuousAt_const⟩
  · intro f t₁ t₂ ht₁₂ hsub
    have ht₁ : 0 < t₁ := hI_pos (hsub ⟨le_rfl, ht₁₂.le⟩)
    obtain ⟨_, hE1_int, hE1_eq⟩ := hE1 f t₁ t₂ ht₁ ht₁₂
    have hJ : jumpMeasureIntegral (velMassMeasure cfg) (velLeftMassMeasure cfg) f t₁ t₂ = 0 :=
      jumpMeasureIntegral_eq_zero_of_eqOn (fun t ht ↦ (hleft t (hsub ⟨ht.1.le, ht.2⟩)).symm) f
    refine ⟨hE1_int, ?_⟩
    rwa [hJ, add_zero] at hE1_eq
  · intro f t₁ t₂ ht₁₂ hsub
    have ht₁ : 0 < t₁ := hI_pos (hsub ⟨le_rfl, ht₁₂.le⟩)
    obtain ⟨hE2_int, _, _, hE2_eq⟩ := hE2 f t₁ t₂ ht₁ ht₁₂
    have hν : ∫ t in t₁..t₂,
          ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; (0 : ℝ → SignedMeasure ℝ) t] = 0 := by
      simp_rw [Pi.zero_apply, VectorMeasure.integral_zero_vectorMeasure,
        intervalIntegral.integral_zero]
    have hγ : ∫ t in t₁..t₂, ∫ x, f x * (0 : ℝ) ∂(velMassMeasure cfg t : Measure ℝ) = 0 := by
      simp_rw [mul_zero, integral_zero, intervalIntegral.integral_zero]
    have hJ : ∑' t : Set.Ioc t₁ t₂,
        (∫ x, f x * velCondAccel cfg x t ∂(velMassMeasure cfg t : Measure ℝ) -
          ∫ x, f x * velLeftCondAccel cfg x t ∂(velLeftMassMeasure cfg t : Measure ℝ)) = 0 := by
      have hterm : ∀ t : Set.Ioc t₁ t₂,
          ∫ x, f x * velCondAccel cfg x t ∂(velMassMeasure cfg t : Measure ℝ) -
            ∫ x, f x * velLeftCondAccel cfg x t ∂(velLeftMassMeasure cfg t : Measure ℝ) = 0 := by
        intro t
        have ht_mem : (t : ℝ) ∈ I := hsub ⟨t.2.1.le, t.2.2⟩
        have hm := hleft t.1 ht_mem
        have hw := velCondAccel_eq_left_of_measure_eq cfg (hI_pos ht_mem) hm.symm
        simp_rw [hm, hw, sub_self]
      simp_rw [hterm, tsum_zero]
    rw [ae_restrict_iff' measurableSet_Ioi] at ha_ae
    have hcongr_pt : ∀ᵐ t ∂volume, t ∈ Set.uIoc t₁ t₂ →
        ∫ x, deriv f x * (velCondAccel cfg x t ^ 2 + congestionCoeff cfg x t)
          ∂(velMassMeasure cfg t : Measure ℝ) =
        ∫ x, deriv f x * velCondAccel cfg x t ^ 2 ∂(velMassMeasure cfg t : Measure ℝ) := by
      filter_upwards [ha_ae] with t ht_ae ht_mem
      rw [Set.uIoc_of_le ht₁₂.le] at ht_mem
      have ha_t := ht_ae (ht₁.trans ht_mem.1)
      simp_rw [integral_velMassMeasure]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ha_t (velAt cfg j t) ⟨j, rfl⟩, add_zero]
    have hcongr : ∫ t in t₁..t₂,
          ∫ x, deriv f x * (velCondAccel cfg x t ^ 2 + congestionCoeff cfg x t)
            ∂(velMassMeasure cfg t : Measure ℝ) =
        ∫ t in t₁..t₂, ∫ x, deriv f x * velCondAccel cfg x t ^ 2
          ∂(velMassMeasure cfg t : Measure ℝ) :=
      intervalIntegral.integral_congr_ae hcongr_pt
    refine ⟨hE2_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hcongr_pt),
      by simp_rw [mul_zero, integral_zero]; exact intervalIntegrable_const, ?_⟩
    rw [hν, hJ, add_zero, add_zero, hcongr] at hE2_eq
    rw [hγ, add_zero]; exact hE2_eq
  · intro _ g
    obtain ⟨h3, _, h5, _⟩ := hinit g
    have hmono := nhdsWithin_mono (0 : ℝ) hI_pos
    exact ⟨h3.mono_left hmono, h5.mono_left hmono,
      by simp_rw [mul_zero, integral_zero]; exact tendsto_const_nhds⟩

/-- **Corollary 5.8 (1) (Continuous pressureless gas equivalence).** `(μ, w μ, 0)` is a weak
solution of the continuous gas system on `ℝ × (0, ∞)` if and only if `μ` is continuous
(`velLeftMassMeasure cfg t = velMassMeasure cfg t` for all `t > 0`) and `a(x, t) = 0` for
Lebesgue-a.e. `t > 0` and all `x ∈ range(v_·(t))`. -/
theorem velocity_gas_continuous_iff {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    IsWeakSolutionContinuousGas (velMassMeasure cfg) (velCondAccel cfg) (fun _ _ ↦ 0)
        (velInitMassMeasure cfg) (velInitCondAccel cfg) (fun _ ↦ 0) ↔
      (∀ t > 0, velLeftMassMeasure cfg t = velMassMeasure cfg t) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        ∀ x ∈ Set.range (fun j ↦ velAt cfg j t), congestionCoeff cfg x t = 0) := by
  have hweak := velMassMeasure_weak_limits cfg
  constructor
  · intro hcont
    rw [isWeakSolutionContinuousGas_iff] at hcont
    have hleft : ∀ t > 0, velLeftMassMeasure cfg t = velMassMeasure cfg t := by
      intro t ht
      refine velLeftMassMeasure_eq_velMassMeasure_of_forall_bcf cfg t fun g ↦ ?_
      have h1 := tendsto_integral_bcf_of_isWeakLeftLimit (hweak.2 t ht) g
      have h2 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
        ((hcont.1 t ht).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio t)))) g
      have : (nhdsWithin t (Set.Iio t)).NeBot := inferInstance
      exact tendsto_nhds_unique h1 h2
    refine ⟨hleft, ?_⟩
    filter_upwards [ae_congestionCoeff_eq_zero cfg] with t ht x _
    exact ht x
  · rintro ⟨hleft, ha_ae⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (isWeakSolutionContinuousGasOn_iff _ _ _ _ _ _ _).mp
      (isWeakSolutionContinuousGasOn_of_eqOn cfg (fun _ ht ↦ ht) hleft ha_ae)
    rw [isWeakSolutionContinuousGas_iff]
    exact ⟨h1, h2, h3, h4 (by simp),
      fun f t₁ t₂ ht₁ ht₁₂ ↦ h5 f t₁ t₂ ht₁₂ fun _ hx ↦ ht₁.trans_le hx.1,
      fun f t₁ t₂ ht₁ ht₁₂ ↦ h6 f t₁ t₂ ht₁₂ fun _ hx ↦ ht₁.trans_le hx.1, h7 (by simp)⟩

/-- **Corollary 5.8 (1) (Conditional expectation form).** Equivalence between continuous weak
solutions and continuity of `μ` together with `Γ_t = E[Γ_t | V_t]` a.s. for a.e. `t > 0`. -/
theorem velocity_gas_continuous_iff_condExp {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_law : ℙ.map X₀ = initialMassMeasure cfg) :
    IsWeakSolutionContinuousGas (velMassMeasure cfg) (velCondAccel cfg) (fun _ _ ↦ 0)
        (velInitMassMeasure cfg) (velInitCondAccel cfg) (fun _ ↦ 0) ↔
      (∀ t > 0, velLeftMassMeasure cfg t = velMassMeasure cfg t) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        accelProcess cfg X₀ t =ᵐ[ℙ]
          ℙ[accelProcess cfg X₀ t |
            MeasurableSpace.comap (velProcess cfg X₀ t) inferInstance]) := by
  rw [velocity_gas_continuous_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [ae_restrict_iff' measurableSet_Ioi, ae_restrict_iff' measurableSet_Ioi]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun t ↦
    imp_congr_right fun ht ↦ (ae_condExp_accelProcess_iff_congestionCoeff_zero cfg ℙ hX₀_meas
      hX₀_law ht.le).symm)

/-- **Corollary 5.8 (2) (Continuous solution before the first shock time).** If particles with the
same initial velocity share the same initial acceleration, and `T > 0` has no shock times in
`(0, T)`, then `(μ, w μ, 0)` solves the continuous pressureless gas system on `ℝ × (0, T)` and
`a(·, 0) ≡ 0`. -/
theorem velocity_gas_continuous_before_first_shock {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N)
    (hinit : ∀ i j : Fin N, cfg.vel i = cfg.vel j → cfg.accel i = cfg.accel j)
    {T : ℝ} (hT : 0 < T) (hsf : ∀ s ∈ shockTimes cfg, ¬ (0 < s ∧ s < T)) :
    IsWeakSolutionContinuousGasOn (Set.Ioo 0 T) (velMassMeasure cfg) (velCondAccel cfg)
        (fun _ _ ↦ 0) (velInitMassMeasure cfg) (velInitCondAccel cfg) (fun _ ↦ 0) ∧
      ∀ x : ℝ, congestionCoeff cfg x 0 = 0 := by
  have ha0 : ∀ x : ℝ, congestionCoeff cfg x 0 = 0 := by
    intro x; rw [congestionCoeff_eq_zero_iff_pairwise]; intro i j hi hj
    rw [accelAt_zero, accelAt_zero]
    exact hinit i j (by rw [← velAt_zero cfg i, ← velAt_zero cfg j, hi, hj])
  refine ⟨isWeakSolutionContinuousGasOn_of_eqOn cfg (fun _ ht ↦ ht.1)
    (fun t ht ↦ ((velocity_gas_weak_solution cfg).2 T hT hsf t ht).1) ?_, ha0⟩
  filter_upwards [ae_congestionCoeff_eq_zero cfg] with t ht x _
  exact ht x

/-! ### Erratum: Non-Càdlàg Congestion Measure Field `(a μ)(·, t)` -/

/-- Two-particle probability configuration with antitone initial accelerations whose particle
velocities cross at `t = 1` before their first collision at `t = 1 + Real.sqrt 11`. -/
noncomputable def twoParticleVelocityCrossConfig : ParticleConfiguration 2 where
  pos := ![0, 10]
  vel := ![0, 2]
  mass := ![1 / 2, 1 / 2]
  accel := ![2, 0]
  strictMono_pos := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num
  pos_mass := fun i ↦ by fin_cases i <;> norm_num

/-- `twoParticleVelocityCrossConfig` position vector. -/
@[simp] theorem twoParticleVelocityCrossConfig_pos :
    twoParticleVelocityCrossConfig.pos = ![0, 10] := by
  unfold twoParticleVelocityCrossConfig; rfl

/-- `twoParticleVelocityCrossConfig` velocity vector. -/
@[simp] theorem twoParticleVelocityCrossConfig_vel :
    twoParticleVelocityCrossConfig.vel = ![0, 2] := by
  unfold twoParticleVelocityCrossConfig; rfl

/-- `twoParticleVelocityCrossConfig` mass vector. -/
@[simp] theorem twoParticleVelocityCrossConfig_mass :
    twoParticleVelocityCrossConfig.mass = ![1 / 2, 1 / 2] := by
  unfold twoParticleVelocityCrossConfig; rfl

/-- `twoParticleVelocityCrossConfig` acceleration vector. -/
@[simp] theorem twoParticleVelocityCrossConfig_accel :
    twoParticleVelocityCrossConfig.accel = ![2, 0] := by
  unfold twoParticleVelocityCrossConfig; rfl

/-- `twoParticleVelocityCrossConfig` has unit total mass. -/
theorem twoParticleVelocityCrossConfig_isProbability :
    IsProbabilityConfig twoParticleVelocityCrossConfig := by
  rw [IsProbabilityConfig_def, Fin.sum_univ_two]
  simp; norm_num

/-- `twoParticleVelocityCrossConfig` has antitone initial accelerations. -/
theorem twoParticleVelocityCrossConfig_antitone_accel :
    Antitone twoParticleVelocityCrossConfig.accel :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i; simp

private lemma mergePartition_blocks_eq' {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ) (bs : List (ClusterBlock N))
    (hP : P.blocks = bs) (hchain : bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val)) :
    (mergePartition cfg P t).blocks = mergeBlocks cfg t bs hchain := by
  rcases P with ⟨blocks, hne, hch, hl, hr⟩; dsimp at hP; subst hP
  exact mergePartition_blocks_def cfg _ t

/-- Counterexample to the literal requirement in Definition 5.1 that `a μ` in `(μ, w μ, a μ, 0)`
be weakly càdlàg in Proposition 5.5: on `twoParticleVelocityCrossConfig`, particle velocities
cross at `t = 1` while separated on `(0, 2)`, so `a(2, 1) = 1` and `(a μ)(·, 1) ≠ 0`, whereas
`(a μ)(·, s) = 0` for all `s ∈ (0, 1) ∪ (1, 2)` and `lim_{s → 1⁺} ∫ g a dμ(s) = 0`. -/
theorem erratum_congestionMeasure_not_weakRightContinuous :
    let cfg := twoParticleVelocityCrossConfig
    congestionCoeff cfg 2 1 = 1 ∧
    (velMassMeasure cfg 1 : Measure ℝ).withDensityᵥ (fun x ↦ congestionCoeff cfg x 1) ≠ 0 ∧
    (∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ, congestionCoeff cfg x s = 0) ∧
    (∀ s ∈ Set.Ioo (1 : ℝ) 2, ∀ x : ℝ, congestionCoeff cfg x s = 0) ∧
    (∀ φ : C_c(ℝ, ℝ),
      Filter.Tendsto (fun s ↦ ∫ x, φ x * congestionCoeff cfg x s
          ∂(velMassMeasure cfg s : Measure ℝ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) ∧
      Filter.Tendsto (fun s ↦ ∫ x, φ x * congestionCoeff cfg x s
          ∂(velMassMeasure cfg s : Measure ℝ))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) ∧
    (∃ g : C_c(ℝ, ℝ),
      ∫ x, g x * congestionCoeff cfg x 1 ∂(velMassMeasure cfg 1 : Measure ℝ) = 1 ∧
      ¬ Filter.Tendsto (fun s ↦ ∫ x, g x * congestionCoeff cfg x s
          ∂(velMassMeasure cfg s : Measure ℝ))
        (nhdsWithin 1 (Set.Ici 1))
        (nhds (∫ x, g x * congestionCoeff cfg x 1 ∂(velMassMeasure cfg 1 : Measure ℝ)))) := by
  classical
  let cfg := twoParticleVelocityCrossConfig
  let t₁ : ℝ := 1 + Real.sqrt 11
  have hsqrt11_gt3 : 3 < Real.sqrt 11 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht₁_gt4 : 4 < t₁ := by dsimp [t₁]; linarith
  have ht₁_pos : 0 < t₁ := by linarith
  let B₀ : ClusterBlock 2 := ⟨0, 0, le_rfl⟩
  let B₁ : ClusterBlock 2 := ⟨1, 1, le_rfl⟩
  let B₀₁ : ClusterBlock 2 := ⟨0, 1, by decide⟩
  have hIcc₀ : Finset.Icc B₀.left B₀.right = {0} := by decide
  have hIcc₁ : Finset.Icc B₁.left B₁.right = {1} := by decide
  have hP₀ : (initialPartition 2).blocks = [B₀, B₁] := by rw [initialPartition_blocks]; rfl
  have hmass₀ : blockMass cfg B₀ = 1 / 2 := by rw [blockMass_def, hIcc₀]; simp [cfg]
  have hmass₁ : blockMass cfg B₁ = 1 / 2 := by rw [blockMass_def, hIcc₁]; simp [cfg]
  have hacc₀ : blockAccel cfg B₀ = 2 := by rw [blockAccel_def, hmass₀, hIcc₀]; simp [cfg]
  have hacc₁ : blockAccel cfg B₁ = 0 := by rw [blockAccel_def, hmass₁, hIcc₁]; simp [cfg]
  have hvel₀ : blockVel₀ cfg B₀ = 0 := by rw [blockVel₀_def, hmass₀, hIcc₀]; simp [cfg]
  have hvel₁ : blockVel₀ cfg B₁ = 2 := by rw [blockVel₀_def, hmass₁, hIcc₁]; simp [cfg]
  have hpos₀ : blockPos₀ cfg B₀ = 0 := by rw [blockPos₀_def, hmass₀, hIcc₀]; simp [cfg]
  have hpos₁ : blockPos₀ cfg B₁ = 10 := by rw [blockPos₀_def, hmass₁, hIcc₁]; simp [cfg]; norm_num
  have hnext₀ : nextCollisionTime cfg (initialPartition 2) 0 = some t₁ := by
    rw [nextCollisionTime_def, candidateCollisionTimes_def, hP₀]
    simp only [adjPairs_cons_cons, adjPairs_singleton, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, pairCollisionTimes_def]
    rw [hacc₀, hacc₁, hvel₀, hvel₁, hpos₀, hpos₁, show (1 / 2 : ℝ) * (0 - 2) = -1 by norm_num,
      show (2 : ℝ) - 0 = 2 by norm_num, show (10 : ℝ) - 0 = 10 by norm_num]
    have hsqrt44 : Real.sqrt 44 = 2 * Real.sqrt 11 := by
      rw [show (44 : ℝ) = 2 ^ 2 * 11 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hroots : quadraticRoots (-1) 2 10 = [t₁, 1 - Real.sqrt 11] := by
      have h1 : (-1 : ℝ) ≠ 0 := by norm_num
      have h2 : ¬ ((2 : ℝ) ^ 2 - 4 * (-1) * 10 < 0) := by norm_num
      simp only [quadraticRoots_def, h1, ↓reduceIte, h2]
      rw [show (2 : ℝ) ^ 2 - 4 * (-1) * 10 = 44 by norm_num, hsqrt44]
      simp only [List.cons.injEq, and_true]
      exact ⟨by dsimp [t₁]; ring, by ring⟩
    rw [hroots]; simp [ht₁_pos, show ¬ (0 < 1 - Real.sqrt 11) by linarith]
  have hpos_eq : blockPos cfg B₀ t₁ = blockPos cfg B₁ t₁ := by
    rw [blockPos_eq cfg B₀ t₁, blockPos_eq cfg B₁ t₁, hpos₀, hvel₀, hacc₀, hpos₁, hvel₁, hacc₁]
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
    have hquad : t₁ ^ 2 - (10 + 2 * t₁) = Real.sqrt 11 ^ 2 - 11 := by dsimp [t₁]; ring
    linarith
  have hmerge : (mergePartition cfg (initialPartition 2) t₁).blocks = [B₀₁] := by
    have hch : [B₀, B₁].IsChain (fun x y ↦ x.right.val + 1 = y.left.val) :=
      List.isChain_cons_cons.mpr ⟨rfl, List.IsChain.singleton B₁⟩
    rw [mergePartition_blocks_eq' cfg (initialPartition 2) t₁ [B₀, B₁] hP₀ hch]
    exact mergeBlocks_two_eq cfg t₁ B₀ B₁ hch hpos_eq
  have hnext₁ : nextCollisionTime cfg (mergePartition cfg (initialPartition 2) t₁) t₁ = none := by
    rw [nextCollisionTime_def, candidateCollisionTimes_def, hmerge]; simp
  have hev : evolutionSteps cfg =
      [(0, initialPartition 2), (t₁, mergePartition cfg (initialPartition 2) t₁)] := by
    rw [evolutionSteps_def, evolutionStepsAux_eq, hnext₀]; dsimp; split_ifs with hlt
    · rw [evolutionStepsAux_eq, hnext₁]
    · exact absurd (by rw [hmerge, hP₀]; simp :
        (mergePartition cfg (initialPartition 2) t₁).blocks.length <
          (initialPartition 2).blocks.length) hlt
  have hshock : shockTimes cfg = [t₁] := by rw [shockTimes_def, hev]; rfl
  have hP_ico : ∀ s ∈ Set.Ico (0 : ℝ) 2, clusterPartitionAt cfg s = initialPartition 2 := by
    intro s hs
    rw [← clusterPartitionAt_zero cfg]
    exact clusterPartitionAt_const_on_shockFree cfg (fun r hr hlt ↦ by
      rw [hshock, List.mem_singleton] at hr; rw [hr] at hlt; linarith) s hs
  have hvel_ico : ∀ s ∈ Set.Ico (0 : ℝ) 2,
      velAt cfg 0 s = 2 * s ∧ velAt cfg 1 s = 2 := by
    intro s hs
    rw [velAt_def, velAt_def, clusterOf_def, clusterOf_def, hP_ico s hs,
      ClusterPartition.blockOf_initial, ClusterPartition.blockOf_initial,
      blockVel_singleton, blockVel_singleton]
    simp [cfg]; ring
  have hacc_ico : ∀ s ∈ Set.Ico (0 : ℝ) 2, accelAt cfg 0 s = 2 ∧ accelAt cfg 1 s = 0 := by
    intro s hs
    rw [accelAt_def, accelAt_def, clusterOf_def, clusterOf_def, hP_ico s hs,
      ClusterPartition.blockOf_initial, ClusterPartition.blockOf_initial,
      blockAccel_singleton, blockAccel_singleton]
    simp [cfg]
  have hv1 : ∀ j : Fin 2, velAt cfg j 1 = 2 := fun j ↦ by
    have hv := hvel_ico 1 ⟨zero_le_one, one_lt_two⟩
    fin_cases j
    · simpa using hv.1
    · exact hv.2
  have ha1_val : accelAt cfg 0 1 = 2 ∧ accelAt cfg 1 1 = 0 := hacc_ico 1 ⟨zero_le_one, one_lt_two⟩
  have hw1 : velCondAccel cfg 2 1 = 1 := by
    rw [velCondAccel_def]; split_ifs with h
    · rw [Finset.filter_true_of_mem (fun j _ ↦ hv1 j), Fin.sum_univ_two, Fin.sum_univ_two]
      simp [cfg]; norm_num
    · exact absurd ⟨0, hv1 0⟩ h
  have ha1 : congestionCoeff cfg 2 1 = 1 := by
    rw [congestionCoeff_def]; split_ifs with h
    · rw [Finset.filter_true_of_mem (fun j _ ↦ hv1 j), hw1, Fin.sum_univ_two, Fin.sum_univ_two,
        ha1_val.1, ha1_val.2]
      simp [cfg]; norm_num
    · exact absurd ⟨0, hv1 0⟩ h
  have hμ1 : (velMassMeasure cfg 1 : Measure ℝ) = Measure.dirac 2 := by
    rw [velMassMeasure_def, Fin.sum_univ_two, hv1 0, hv1 1]
    simp only [cfg, twoParticleVelocityCrossConfig_mass, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hwd_ne : (velMassMeasure cfg 1 : Measure ℝ).withDensityᵥ
      (fun x ↦ congestionCoeff cfg x 1) ≠ 0 := by
    intro h0
    have ha_int : Integrable (fun x ↦ congestionCoeff cfg x 1)
        (velMassMeasure cfg 1 : Measure ℝ) := by
      rw [hμ1]; exact integrable_dirac (by simp : ‖congestionCoeff cfg 2 1‖ₑ < ⊤)
    have happ := congrArg (fun ν : SignedMeasure ℝ ↦ ν {2}) h0
    rw [withDensityᵥ_apply ha_int (measurableSet_singleton 2), zero_apply, hμ1,
      setIntegral_dirac (fun x ↦ congestionCoeff cfg x 1) 2 {2}] at happ
    simp [ha1] at happ
  have hzero_01 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ, congestionCoeff cfg x s = 0 := by
    intro s hs x
    have hv := hvel_ico s ⟨hs.1.le, hs.2.trans one_lt_two⟩
    rw [congestionCoeff_eq_zero_iff_pairwise]; intro i j hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; change velAt cfg 0 s = x at hi; change velAt cfg 1 s = x at hj
      linarith [hi, hj, hv.1, hv.2, hs.2]
    · exfalso; change velAt cfg 1 s = x at hi; change velAt cfg 0 s = x at hj
      linarith [hi, hj, hv.1, hv.2, hs.2]
    · rfl
  have hzero_12 : ∀ s ∈ Set.Ioo (1 : ℝ) 2, ∀ x : ℝ, congestionCoeff cfg x s = 0 := by
    intro s hs x
    have hv := hvel_ico s ⟨zero_le_one.trans hs.1.le, hs.2⟩
    rw [congestionCoeff_eq_zero_iff_pairwise]; intro i j hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; change velAt cfg 0 s = x at hi; change velAt cfg 1 s = x at hj
      linarith [hi, hj, hv.1, hv.2, hs.1]
    · exfalso; change velAt cfg 1 s = x at hi; change velAt cfg 0 s = x at hj
      linarith [hi, hj, hv.1, hv.2, hs.1]
    · rfl
  have hlim_pos : ∀ φ : C_c(ℝ, ℝ),
      Filter.Tendsto (fun s ↦ ∫ x, φ x * congestionCoeff cfg x s
          ∂(velMassMeasure cfg s : Measure ℝ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    intro φ; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_lt_two] with s hs
    symm; refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.zero_apply]; rw [hzero_12 s hs x, mul_zero]
  have hlim_neg : ∀ φ : C_c(ℝ, ℝ),
      Filter.Tendsto (fun s ↦ ∫ x, φ x * congestionCoeff cfg x s
          ∂(velMassMeasure cfg s : Measure ℝ))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    intro φ; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    symm; refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.zero_apply]; rw [hzero_01 s hs x, mul_zero]
  let χ : ContDiffBump (2 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : C_c(ℝ, ℝ) :=
    { toFun := χ.toFun
      continuous_toFun := χ.continuous
      hasCompactSupport' := χ.hasCompactSupport }
  have hg_one : ∫ x, g x * congestionCoeff cfg x 1 ∂(velMassMeasure cfg 1 : Measure ℝ) = 1 := by
    rw [hμ1, integral_dirac,
      show g 2 = 1 from χ.one_of_mem_closedBall (by simp [χ.rIn_pos.le]), one_mul, ha1]
  have hg_not : ¬ Filter.Tendsto (fun s ↦ ∫ x, g x * congestionCoeff cfg x s
        ∂(velMassMeasure cfg s : Measure ℝ))
      (nhdsWithin 1 (Set.Ici 1))
      (nhds (∫ x, g x * congestionCoeff cfg x 1 ∂(velMassMeasure cfg 1 : Measure ℝ))) := by
    intro htend
    have htend' := htend.mono_left (nhdsWithin_mono 1 Set.Ioi_subset_Ici_self)
    have heq := tendsto_nhds_unique htend' (hlim_pos g)
    rw [hg_one] at heq; norm_num at heq
  exact ⟨ha1, hwd_ne, hzero_01, hzero_12, fun φ ↦ ⟨hlim_pos φ, hlim_neg φ⟩, g, hg_one, hg_not⟩

end Papers.arxiv_2509_07207

end
