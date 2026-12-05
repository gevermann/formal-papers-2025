module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mack Dowell Komba Moudoumou, Fulgence Eyi
   Obiang, Octave Moutsinga, "Generalized variational principle for an accelerated pressureless
   gas model", arXiv:2509.07207, https://arxiv.org/abs/2509.07207. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2509_07207.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Accelerated Sticky Particle Dynamics

Formalization of the discrete accelerated sticky particle model on `ℝ` (`arXiv:2509.07207`,
Section 2): active and left-limit cluster partitions, particle trajectories, path regularity,
conservation and integral equations (Proposition 2.1), discrete mass measure representation
(Definition 2.2 and Corollary 2.3), and the velocity-jump counterexample and repaired identity for
Proposition 2.1 `(2i)`.

## Main declarations
- `clusterPartitionAt`, `clusterLeftPartitionAt`, `clusterOf`, `clusterLeftOf`: active and
  left-limit cluster assignments at time `t`.
- `massAt`, `accelAt`, `velAt`, `posAt`, `accelLeftAt`, `velLeftAt`: cluster mass, acceleration,
  velocity, and position trajectories and their left limits.
- `posAt_eq_iff_clusterOf_eq`, `clusterPartitionAt_coarsens_left`: cluster coincidence and
  collision-time coarsening.
- `posAt_continuous`, `velAt_continuousWithinAt_Ici`, `accelAt_continuousWithinAt_Ici`,
  `velAt_tendsto_left`, `accelAt_tendsto_left`: trajectory continuity and one-sided limits.
- `velAt_eq_avg_add_mul_accel`, `posAt_eq_avg_add_mul_vel_sub`, `posAt_eq_pos_add_integral_velAt`,
  `velAt_eq_vel_add_integral_accelAt_add_jumps`, `erratum_velAt_ne_vel_add_integral_accelAt`,
  `sum_mass_mul_velAt_eq`: Proposition 2.1 identities, jump repair, and counterexample.
- `initialMassMeasure`, `initialVelFn`, `initialAccelFn`, `massAt_eq_initialMassMeasure`,
  `accelAt_eq_integral`, `velAt_eq_integral`, `posAt_eq_integral`: Definition 2.2 and
  Corollary 2.3 measure-theoretic cluster formulas.
-/

public section

namespace Papers.arxiv_2509_07207

open MeasureTheory

/-! ### Active Partitions, Left-Limit Partitions, and Particle Trajectories -/

/-- Cluster partition active at time `t` (right-continuous at collision times). -/
noncomputable def clusterPartitionAt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) : ClusterPartition N :=
  stageLookup (· < ·) (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) t

/-- Definitional unfolding of `clusterPartitionAt`. -/
theorem clusterPartitionAt_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    clusterPartitionAt cfg t =
      stageLookup (· < ·) (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) t := by
  unfold clusterPartitionAt; rfl

/-- Cluster partition active immediately before time `t` (left-continuous at collision times). -/
noncomputable def clusterLeftPartitionAt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) : ClusterPartition N :=
  stageLookup (· ≤ ·) (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) t

/-- Definitional unfolding of `clusterLeftPartitionAt`. -/
theorem clusterLeftPartitionAt_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ) :
    clusterLeftPartitionAt cfg t =
      stageLookup (· ≤ ·) (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) t := by
  unfold clusterLeftPartitionAt; rfl

/-- Cluster block containing particle `i` at time `t`. -/
noncomputable def clusterOf {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) : ClusterBlock N :=
  (clusterPartitionAt cfg t).blockOf i

/-- Definitional unfolding of `clusterOf`. -/
theorem clusterOf_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    clusterOf cfg i t = (clusterPartitionAt cfg t).blockOf i := by
  unfold clusterOf; rfl

/-- Cluster block containing particle `i` immediately before time `t`. -/
noncomputable def clusterLeftOf {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) : ClusterBlock N :=
  (clusterLeftPartitionAt cfg t).blockOf i

/-- Definitional unfolding of `clusterLeftOf`. -/
theorem clusterLeftOf_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    clusterLeftOf cfg i t = (clusterLeftPartitionAt cfg t).blockOf i := by
  unfold clusterLeftOf; rfl

/-- Mass of the cluster containing particle `i` at time `t`. -/
noncomputable def massAt {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    ℝ :=
  blockMass cfg (clusterOf cfg i t)

/-- Definitional unfolding of `massAt`. -/
theorem massAt_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    massAt cfg i t = blockMass cfg (clusterOf cfg i t) := by
  unfold massAt; rfl

/-- Acceleration of the cluster containing particle `i` at time `t`. -/
noncomputable def accelAt {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    ℝ :=
  blockAccel cfg (clusterOf cfg i t)

/-- Definitional unfolding of `accelAt`. -/
theorem accelAt_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    accelAt cfg i t = blockAccel cfg (clusterOf cfg i t) := by
  unfold accelAt; rfl

/-- Velocity of the cluster containing particle `i` at time `t`. -/
noncomputable def velAt {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    ℝ :=
  blockVel cfg (clusterOf cfg i t) t

/-- Definitional unfolding of `velAt`. -/
theorem velAt_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    velAt cfg i t = blockVel cfg (clusterOf cfg i t) t := by
  unfold velAt; rfl

/-- Position of the cluster containing particle `i` at time `t`. -/
noncomputable def posAt {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    ℝ :=
  blockPos cfg (clusterOf cfg i t) t

/-- Definitional unfolding of `posAt`. -/
theorem posAt_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    posAt cfg i t = blockPos cfg (clusterOf cfg i t) t := by
  unfold posAt; rfl

/-- Left-limit acceleration of particle `i` immediately before time `t`. -/
noncomputable def accelLeftAt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) : ℝ :=
  blockAccel cfg (clusterLeftOf cfg i t)

/-- Definitional unfolding of `accelLeftAt`. -/
theorem accelLeftAt_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    accelLeftAt cfg i t = blockAccel cfg (clusterLeftOf cfg i t) := by
  unfold accelLeftAt; rfl

/-- Left-limit velocity of particle `i` immediately before time `t`. -/
noncomputable def velLeftAt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) : ℝ :=
  blockVel cfg (clusterLeftOf cfg i t) t

/-- Definitional unfolding of `velLeftAt`. -/
theorem velLeftAt_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    velLeftAt cfg i t = blockVel cfg (clusterLeftOf cfg i t) t := by
  unfold velLeftAt; rfl

/-- Particle `i` lies between the left and right endpoints of `clusterOf cfg i t`. -/
theorem clusterOf_mem {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    (clusterOf cfg i t).left ≤ i ∧ i ≤ (clusterOf cfg i t).right :=
  (clusterPartitionAt cfg t).mem_blockOf i

/-- Particle `i` lies between the left and right endpoints of `clusterLeftOf cfg i t`. -/
theorem clusterLeftOf_mem {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    (clusterLeftOf cfg i t).left ≤ i ∧ i ≤ (clusterLeftOf cfg i t).right :=
  (clusterLeftPartitionAt cfg t).mem_blockOf i

@[simp] theorem clusterPartitionAt_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    clusterPartitionAt cfg 0 = initialPartition N := by
  rw [clusterPartitionAt_def]
  exact stageLookup_nonpos _ (fun _ h ↦ h) cfg

@[simp] theorem clusterLeftPartitionAt_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    clusterLeftPartitionAt cfg 0 = initialPartition N := by
  rw [clusterLeftPartitionAt_def]
  exact stageLookup_nonpos _ (fun _ h ↦ h.le) cfg

@[simp] theorem clusterOf_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) :
    clusterOf cfg i 0 = ⟨i, i, le_rfl⟩ := by
  rw [clusterOf_def, clusterPartitionAt_zero, ClusterPartition.blockOf_initial]

@[simp] theorem clusterLeftOf_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) :
    clusterLeftOf cfg i 0 = ⟨i, i, le_rfl⟩ := by
  rw [clusterLeftOf_def, clusterLeftPartitionAt_zero, ClusterPartition.blockOf_initial]

@[simp] theorem massAt_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) :
    massAt cfg i 0 = cfg.mass i := by
  rw [massAt_def, clusterOf_zero, blockMass_singleton]

@[simp] theorem accelAt_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) :
    accelAt cfg i 0 = cfg.accel i := by
  rw [accelAt_def, clusterOf_zero, blockAccel_singleton]

@[simp] theorem velAt_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) :
    velAt cfg i 0 = cfg.vel i := by
  rw [velAt_def, clusterOf_zero, blockVel_singleton, zero_mul, add_zero]

@[simp] theorem posAt_zero {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) :
    posAt cfg i 0 = cfg.pos i := by
  rw [posAt_def, clusterOf_zero, blockPos_singleton]; ring

/-- Strict spatial separation holds for `clusterPartitionAt cfg t` whenever `0 ≤ t`. -/
theorem strictlySeparated_clusterPartitionAt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {t : ℝ} (ht : 0 ≤ t) :
    StrictlySeparated cfg (clusterPartitionAt cfg t) t := by
  rw [clusterPartitionAt_def]
  exact strictlySeparated_stageLookup_lt cfg (evolutionSteps cfg) (evolutionSteps_ne_nil cfg)
    (evolutionSteps_valid cfg) t (by rw [evolutionSteps_head]; exact ht)

/-- For `0 ≤ t`, two particles occupy the same position at time `t` if and only if they belong
to the same cluster at time `t`. -/
theorem posAt_eq_iff_clusterOf_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    posAt cfg i t = posAt cfg j t ↔ clusterOf cfg i t = clusterOf cfg j t :=
  ⟨fun h ↦ eq_of_isChain_lt (fun B ↦ blockPos cfg B t) (clusterPartitionAt cfg t).blocks
      ((isChain_iff_forall_adjPairs _ _).mpr
        ((StrictlySeparated_def _ _ _).mp (strictlySeparated_clusterPartitionAt cfg ht)))
      ((clusterPartitionAt cfg t).blockOf_mem_blocks i)
      ((clusterPartitionAt cfg t).blockOf_mem_blocks j) h,
    fun h ↦ by simp only [posAt_def, h]⟩

/-- At every positive time `t > 0`, `clusterPartitionAt cfg t` equals
`mergePartition cfg (clusterLeftPartitionAt cfg t) t`. -/
theorem clusterPartitionAt_eq_merge_left {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {t : ℝ} (ht : 0 < t) :
    clusterPartitionAt cfg t = mergePartition cfg (clusterLeftPartitionAt cfg t) t := by
  rw [clusterPartitionAt_def, clusterLeftPartitionAt_def]; by_cases hmem : t ∈ shockTimes cfg
  · rw [shockTimes_def] at hmem
    exact stageLookup_lt_eq_merge_le_of_mem cfg (evolutionSteps cfg)
      (evolutionSteps_ne_nil cfg) (evolutionSteps_valid cfg) t hmem
  · rw [shockTimes_def] at hmem
    rw [stageLookup_le_eq_lt_of_not_mem (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) t hmem]
    exact (mergePartition_eq_self cfg (clusterPartitionAt cfg t) t
      (strictlySeparated_clusterPartitionAt cfg ht.le)).symm

/-- At every positive time `t > 0`, `clusterPartitionAt cfg t` is a coarsening of
`clusterLeftPartitionAt cfg t` obtained by merging consecutive sub-blocks at equal positions. -/
theorem clusterPartitionAt_coarsens_left {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {t : ℝ} (ht : 0 < t) : ∃ runs : List (List (ClusterBlock N)),
      runs.flatten = (clusterLeftPartitionAt cfg t).blocks ∧ List.Forall₂
        (fun B g ↦ IsBlockUnion B g ∧ ∀ b ∈ g, blockPos cfg b t = blockPos cfg B t)
        (clusterPartitionAt cfg t).blocks runs := by
  rw [clusterPartitionAt_eq_merge_left cfg ht]
  exact mergePartition_coarsens cfg (clusterLeftPartitionAt cfg t) t

/-- On any half-open interval `[a, b)` containing no shock times in `(a, b)`, `clusterPartitionAt`
is constant. -/
theorem clusterPartitionAt_const_on_shockFree {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {a b : ℝ} (hshock : ∀ s ∈ shockTimes cfg, ¬ (a < s ∧ s < b)) :
    ∀ t ∈ Set.Ico a b, clusterPartitionAt cfg t = clusterPartitionAt cfg a := by
  rw [clusterPartitionAt_def]; rw [shockTimes_def] at hshock
  exact stageLookup_lt_const_on_shockFree
    (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) a b hshock

/-- Away from shock times, `clusterLeftPartitionAt cfg t` agrees with `clusterPartitionAt cfg t`. -/
theorem clusterLeftPartitionAt_eq_of_not_mem_shockTimes {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {t : ℝ} (ht : t ∉ shockTimes cfg) :
    clusterLeftPartitionAt cfg t = clusterPartitionAt cfg t := by
  rw [clusterLeftPartitionAt_def, clusterPartitionAt_def]; rw [shockTimes_def] at ht
  exact stageLookup_le_eq_lt_of_not_mem (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) t ht

/-- On a shock-free interval `(p, q)` with `p < q`, `clusterLeftPartitionAt cfg q` equals
`clusterPartitionAt cfg p`. -/
theorem clusterLeftPartitionAt_eq_of_shockFree {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {p q : ℝ} (hpq : p < q)
    (hshock : ∀ s ∈ shockTimes cfg, ¬ (p < s ∧ s < q)) :
    clusterLeftPartitionAt cfg q = clusterPartitionAt cfg p := by
  rw [clusterLeftPartitionAt_def, clusterPartitionAt_def]; rw [shockTimes_def] at hshock
  exact stageLookup_le_eq_lt_on_shockFree
    (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) hpq hshock

/-- Local right-constancy of `clusterPartitionAt cfg` at any `t : ℝ`. -/
theorem exists_pos_clusterPartitionAt_const_right {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ico t (t + ε), clusterPartitionAt cfg s = clusterPartitionAt cfg t := by
  simpa [clusterPartitionAt_def] using
    exists_pos_stageLookup_const_right (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) t

/-- Local left-constancy of `clusterPartitionAt cfg` on `(t - δ, t)` with value
`clusterLeftPartitionAt cfg t`. -/
theorem exists_pos_clusterPartitionAt_const_left {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo (t - δ) t, clusterPartitionAt cfg s = clusterLeftPartitionAt cfg t := by
  simpa [clusterPartitionAt_def, clusterLeftPartitionAt_def] using
    exists_pos_stageLookup_const_left (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) t

/-- Center-of-mass position of `clusterLeftOf cfg i t` at time `t` equals `posAt cfg i t`. -/
theorem blockPos_clusterLeftOf_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    blockPos cfg (clusterLeftOf cfg i t) t = posAt cfg i t := by
  rcases le_or_gt t 0 with ht | ht
  · have h1 : clusterLeftPartitionAt cfg t = initialPartition N := by
      rw [clusterLeftPartitionAt_def]
      exact stageLookup_nonpos (· ≤ ·) (fun x hx ↦ le_of_lt (lt_of_le_of_lt ht hx)) cfg
    have h2 : clusterPartitionAt cfg t = initialPartition N := by
      rw [clusterPartitionAt_def]
      exact stageLookup_nonpos (· < ·) (fun x hx ↦ lt_of_le_of_lt ht hx) cfg
    rw [posAt_def, clusterOf_def, clusterLeftOf_def, h1, h2, ClusterPartition.blockOf_initial]
  · rcases clusterPartitionAt_coarsens_left cfg ht with ⟨runs, hflat, hfa⟩
    rcases List.mem_iff_getElem.mp ((clusterPartitionAt cfg t).blockOf_mem_blocks i) with
      ⟨k, hk, hBk⟩
    have hfa' := List.forall₂_iff_get.mp hfa; have hk_runs : k < runs.length := hfa'.1 ▸ hk
    have hspec := hfa'.2 k hk hk_runs; dsimp only [List.get_eq_getElem] at hspec; rw [hBk] at hspec
    rcases hspec with ⟨hunion, hpos_eq⟩; rw [IsBlockUnion_def] at hunion
    rcases hunion with ⟨hne_run, hch_run, hends⟩; rcases hends hne_run with ⟨hl, hr⟩
    have hex : ∃ b ∈ runs[k], b.left ≤ i ∧ i ≤ b.right := by
      rw [← chain_mem_iff runs[k] hne_run hch_run i, hl, hr]
      simpa [clusterOf_def] using clusterOf_mem cfg i t
    rcases hex with ⟨b, hb, hbi⟩
    have hbeq := (clusterLeftPartitionAt cfg t).eq_blockOf_of_mem
      (hflat ▸ List.mem_flatten.mpr ⟨runs[k], List.getElem_mem hk_runs, hb⟩) hbi.1 hbi.2
    rw [clusterLeftOf_def, ← hbeq, posAt_def, clusterOf_def]
    exact hpos_eq b hb

private lemma nhdsWithin_Ico_right (t ε : ℝ) (hε : 0 < ε) :
    Set.Ico t (t + ε) ∈ nhdsWithin t (Set.Ici t) := by
  rw [← Set.Ici_inter_Iio]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith))

private lemma nhdsWithin_Ioc_left (t δ : ℝ) (hδ : 0 < δ) :
    Set.Ioc (t - δ) t ∈ nhdsWithin t (Set.Iic t) := by
  rw [← Set.Ioi_inter_Iic, Set.inter_comm]
  exact inter_mem_nhdsWithin _ (Ioi_mem_nhds (by linarith))

private lemma nhdsWithin_Ioo_left (t δ : ℝ) (hδ : 0 < δ) :
    Set.Ioo (t - δ) t ∈ nhdsWithin t (Set.Iio t) := by
  rw [← Set.Ioi_inter_Iio, Set.inter_comm]
  exact inter_mem_nhdsWithin _ (Ioi_mem_nhds (by linarith))

/-- Every particle position trajectory `t ↦ posAt cfg i t` is continuous on `ℝ`. -/
theorem posAt_continuous {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) :
    Continuous (fun t ↦ posAt cfg i t) := by
  rw [continuous_iff_continuousAt]; intro t
  obtain ⟨ε, hε, hR_eq⟩ := exists_pos_clusterPartitionAt_const_right cfg t
  obtain ⟨δ, hδ, hL_eq⟩ := exists_pos_clusterPartitionAt_const_left cfg t
  have hR : ContinuousWithinAt (fun s ↦ posAt cfg i s) (Set.Ici t) t :=
    (continuous_blockPos cfg (clusterOf cfg i t)).continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (nhdsWithin_Ico_right t ε hε) fun s hs ↦ by
        rw [posAt_def, clusterOf_def, hR_eq s hs, ← clusterOf_def]) rfl
  have hL : ContinuousWithinAt (fun s ↦ posAt cfg i s) (Set.Iic t) t := by
    refine (continuous_blockPos cfg
        (clusterLeftOf cfg i t)).continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (nhdsWithin_Ioc_left t δ hδ) fun s hs ↦ ?_)
      (blockPos_clusterLeftOf_eq cfg i t).symm
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact (blockPos_clusterLeftOf_eq cfg i s).symm
    · rw [posAt_def, clusterOf_def, hL_eq s ⟨hs.1, hlt⟩, ← clusterLeftOf_def]
  have huniv : ContinuousWithinAt (fun s ↦ posAt cfg i s) Set.univ t := by
    simpa [Set.Iic_union_Ici] using hL.union hR
  rw [continuousWithinAt_univ] at huniv; exact huniv

/-- Every particle position trajectory `t ↦ posAt cfg i t` has right-hand derivative `velAt cfg i t`
at every `t : ℝ`. -/
theorem posAt_hasDerivWithinAt_Ici {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ posAt cfg i s) (velAt cfg i t) (Set.Ici t) t := by
  obtain ⟨ε, hε, hR⟩ := exists_pos_clusterPartitionAt_const_right cfg t
  refine (hasDerivAt_blockPos cfg (clusterOf cfg i t) t).hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (nhdsWithin_Ico_right t ε hε) fun s hs ↦ ?_) ?_
  · rw [posAt_def, clusterOf_def, hR s hs, ← clusterOf_def]
  · rw [posAt_def]

/-- Every particle velocity `t ↦ velAt cfg i t` has right-hand derivative `accelAt cfg i t` at
every `t : ℝ`. -/
theorem velAt_hasDerivWithinAt_Ici {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ velAt cfg i s) (accelAt cfg i t) (Set.Ici t) t := by
  obtain ⟨ε, hε, hR⟩ := exists_pos_clusterPartitionAt_const_right cfg t
  set B := clusterOf cfg i t
  have hderiv : HasDerivAt (fun s ↦ blockVel cfg B s) (blockAccel cfg B) t := by
    rw [show (fun s ↦ blockVel cfg B s) = fun s ↦ blockVel₀ cfg B + s * blockAccel cfg B from
      funext (blockVel_eq cfg B)]
    simpa using ((hasDerivAt_id t).mul_const (blockAccel cfg B)).const_add (blockVel₀ cfg B)
  refine hderiv.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (nhdsWithin_Ico_right t ε hε) fun s hs ↦ ?_) ?_
  · rw [velAt_def, clusterOf_def, hR s hs, ← clusterOf_def]
  · rw [velAt_def]

/-- Every particle velocity `t ↦ velAt cfg i t` is right-continuous at every `t : ℝ`. -/
theorem velAt_continuousWithinAt_Ici {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    ContinuousWithinAt (fun s ↦ velAt cfg i s) (Set.Ici t) t :=
  (velAt_hasDerivWithinAt_Ici cfg i t).continuousWithinAt

/-- Every particle acceleration `t ↦ accelAt cfg i t` is right-continuous at every `t : ℝ`. -/
theorem accelAt_continuousWithinAt_Ici {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    ContinuousWithinAt (fun s ↦ accelAt cfg i s) (Set.Ici t) t := by
  obtain ⟨ε, hε, hR⟩ := exists_pos_clusterPartitionAt_const_right cfg t
  exact continuousWithinAt_const.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (nhdsWithin_Ico_right t ε hε) fun s hs ↦ by
      rw [accelAt_def, clusterOf_def, hR s hs, ← clusterOf_def, ← accelAt_def]) rfl

/-- Every particle velocity `s ↦ velAt cfg i s` has left limit `velLeftAt cfg i t` as `s → t⁻`. -/
theorem velAt_tendsto_left {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) : Filter.Tendsto (fun s ↦ velAt cfg i s)
      (nhdsWithin t (Set.Iio t)) (nhds (velLeftAt cfg i t)) := by
  obtain ⟨δ, hδ, hL⟩ := exists_pos_clusterPartitionAt_const_left cfg t
  rw [velLeftAt_def]
  exact ((continuous_blockVel cfg (clusterLeftOf cfg i t)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr'
    (Filter.eventuallyEq_of_mem (nhdsWithin_Ioo_left t δ hδ) fun s hs ↦ by
      rw [velAt_def, clusterOf_def, hL s hs, ← clusterLeftOf_def]).symm

/-- Every particle acceleration `s ↦ accelAt cfg i s` has left limit `accelLeftAt cfg i t` as
`s → t⁻`. -/
theorem accelAt_tendsto_left {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) : Filter.Tendsto (fun s ↦ accelAt cfg i s)
      (nhdsWithin t (Set.Iio t)) (nhds (accelLeftAt cfg i t)) := by
  obtain ⟨δ, hδ, hL⟩ := exists_pos_clusterPartitionAt_const_left cfg t
  exact tendsto_const_nhds.congr'
    (Filter.eventuallyEq_of_mem (nhdsWithin_Ioo_left t δ hδ) fun s hs ↦ by
      rw [accelAt_def, accelLeftAt_def, clusterOf_def, clusterLeftOf_def, hL s hs]).symm

/-! ### Cluster Algebraic Identities, Integral Equations, and Velocity Jump Erratum -/

/-- Cluster velocity decomposition into initial cluster momentum average plus `t * accelAt`. -/
theorem velAt_eq_avg_add_mul_accel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) : velAt cfg i t =
      (∑ j ∈ Finset.Icc (clusterOf cfg i t).left (clusterOf cfg i t).right,
        cfg.mass j * cfg.vel j) / massAt cfg i t + t * accelAt cfg i t := by
  rw [velAt_def, blockVel_eq, blockVel₀_def, massAt_def, accelAt_def]

/-- Cluster position decomposition into initial cluster center-of-mass plus `t * velAt` minus
`(1 / 2) * t ^ 2 * accelAt`. -/
theorem posAt_eq_avg_add_mul_vel_sub {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) : posAt cfg i t =
      (∑ j ∈ Finset.Icc (clusterOf cfg i t).left (clusterOf cfg i t).right,
        cfg.mass j * cfg.pos j) / massAt cfg i t +
        t * velAt cfg i t - (1 / 2 : ℝ) * t ^ 2 * accelAt cfg i t := by
  rw [posAt_def, blockPos_eq_vel_sub, blockPos₀_def, massAt_def, velAt_def, accelAt_def]

private lemma integral_shockFree_eq (f g : ℝ → ℝ) {p q : ℝ} (hpq : p < q) (y : ℝ)
    (hfg : ∀ s ∈ Set.Ico p q, f s = g s) (hint : IntervalIntegrable g volume p q)
    (hint_eq : ∫ s in p..q, g s = y) : IntervalIntegrable f volume p q ∧ ∫ s in p..q, f s = y := by
  have hae_ne : ∀ᵐ s ∂volume, s ≠ q := by simp [ae_iff]
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc p q → f s = g s := by
    rw [Set.uIoc_of_le hpq.le]; filter_upwards [hae_ne] with s hne hs
    exact hfg s ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩
  have hm : MeasurableSet (Set.uIoc p q) := measurableSet_uIoc
  have hae_res : f =ᵐ[volume.restrict (Set.uIoc p q)] g := (ae_restrict_iff' hm).mpr hae
  exact ⟨hint.congr_ae hae_res.symm, (intervalIntegral.integral_congr_ae hae).trans hint_eq⟩

private lemma integral_velAt_shockFree {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {p q : ℝ} (hpq : p < q)
    (hshock : ∀ s ∈ shockTimes cfg, ¬ (p < s ∧ s < q)) :
    IntervalIntegrable (velAt cfg i) volume p q ∧
      ∫ s in p..q, velAt cfg i s = posAt cfg i q - posAt cfg i p := by
  set B := clusterOf cfg i p
  have hintB : IntervalIntegrable (fun s ↦ blockVel cfg B s) volume p q :=
    (continuous_blockVel cfg B).intervalIntegrable p q
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_blockPos cfg B s) hintB
  have hpos_q : posAt cfg i q = blockPos cfg B q := by
    rw [← blockPos_clusterLeftOf_eq cfg i q, clusterLeftOf_def,
      clusterLeftPartitionAt_eq_of_shockFree cfg hpq hshock, ← clusterOf_def]
  exact integral_shockFree_eq (velAt cfg i) (blockVel cfg B) hpq (posAt cfg i q - posAt cfg i p)
    (fun s hs ↦ by
      rw [velAt_def, clusterOf_def, clusterPartitionAt_const_on_shockFree cfg hshock s hs,
        ← clusterOf_def])
    hintB (by rw [hftc, hpos_q, posAt_def])

/-- On a shock-free interval `(p, q)` with `p < q`, `accelAt cfg i` is interval integrable on
`[p, q]` with integral `velLeftAt cfg i q - velAt cfg i p`. -/
theorem integral_accelAt_shockFree {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) {p q : ℝ} (hpq : p < q)
    (hshock : ∀ s ∈ shockTimes cfg, ¬ (p < s ∧ s < q)) :
    IntervalIntegrable (accelAt cfg i) volume p q ∧
      ∫ s in p..q, accelAt cfg i s = velLeftAt cfg i q - velAt cfg i p := by
  set B := clusterOf cfg i p
  have hvel_q : velLeftAt cfg i q = blockVel cfg B q := by
    rw [velLeftAt_def, clusterLeftOf_def, clusterLeftPartitionAt_eq_of_shockFree cfg hpq hshock,
      ← clusterOf_def]
  refine integral_shockFree_eq (accelAt cfg i) (fun _ ↦ blockAccel cfg B) hpq
    (velLeftAt cfg i q - velAt cfg i p) (fun s hs ↦ by
      rw [accelAt_def, clusterOf_def, clusterPartitionAt_const_on_shockFree cfg hshock s hs,
        ← clusterOf_def])
    intervalIntegrable_const ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, hvel_q, velAt_def]
  change (q - p) * blockAccel cfg B = blockVel cfg B q - blockVel cfg B p
  rw [blockVel_eq cfg B q, blockVel_eq cfg B p]; ring

/-- Adjacent-pair sum along a list of real points. -/
@[expose] def adjSum (g : ℝ → ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => g a b + adjSum g (b :: rest)

@[simp] theorem adjSum_nil (g : ℝ → ℝ → ℝ) : adjSum g [] = 0 := rfl

@[simp] theorem adjSum_singleton (g : ℝ → ℝ → ℝ) (a : ℝ) : adjSum g [a] = 0 := rfl

@[simp] theorem adjSum_cons_cons (g : ℝ → ℝ → ℝ) (a b : ℝ) (rest : List ℝ) :
    adjSum g (a :: b :: rest) = g a b + adjSum g (b :: rest) := rfl

/-- Congruence for `adjSum` on adjacent pairs. -/
theorem adjSum_congr (g₁ g₂ : ℝ → ℝ → ℝ) :
    ∀ l : List ℝ, (∀ p ∈ adjPairs l, g₁ p.1 p.2 = g₂ p.1 p.2) → adjSum g₁ l = adjSum g₂ l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    simp only [adjPairs_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [adjSum_cons_cons, h.1, adjSum_congr g₁ g₂ (b :: rest) h.2]

/-- Telescoping identity for `adjSum (fun x y ↦ F y - F x)`. -/
theorem adjSum_sub (F : ℝ → ℝ) :
    ∀ (l : List ℝ) (hl : l ≠ []),
      adjSum (fun x y ↦ F y - F x) l = F (l.getLast hl) - F (l.head hl)
  | [], hl => absurd rfl hl
  | [_], _ => by simp
  | a :: b :: rest, _ => by
    have ih := adjSum_sub F (b :: rest) (List.cons_ne_nil _ _)
    simp only [adjSum_cons_cons, List.head_cons, List.getLast_cons (List.cons_ne_nil _ _)] at ih ⊢
    rw [ih]; ring

/-- Right-endpoint sum formula `adjSum (fun _ y ↦ J y) (a :: l) = (l.map J).sum`. -/
theorem adjSum_snd (J : ℝ → ℝ) :
    ∀ (a : ℝ) (l : List ℝ), adjSum (fun _ y ↦ J y) (a :: l) = (l.map J).sum
  | _, [] => rfl
  | _, b :: rest => by
    simp only [adjSum_cons_cons, List.map_cons, List.sum_cons, adjSum_snd J b rest]

/-- Additivity of interval integrals across adjacent subintervals. -/
theorem adjSum_integral (f : ℝ → ℝ) : ∀ (l : List ℝ) (hl : l ≠ []),
    (∀ p ∈ adjPairs l, IntervalIntegrable f volume p.1 p.2) →
    IntervalIntegrable f volume (l.head hl) (l.getLast hl) ∧
      adjSum (fun x y ↦ ∫ s in x..y, f s) l = ∫ s in (l.head hl)..(l.getLast hl), f s
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => by simp [intervalIntegral.integral_same]
  | a :: b :: rest, _, hint => by
    have hab : IntervalIntegrable f volume a b := hint (a, b) (by simp)
    have ih := adjSum_integral f (b :: rest) (List.cons_ne_nil _ _)
      fun p hp ↦ hint p (by simp [hp])
    simp only [adjSum_cons_cons, List.head_cons, List.getLast_cons (List.cons_ne_nil _ _)] at ih ⊢
    exact ⟨hab.trans ih.1, by rw [ih.2, intervalIntegral.integral_add_adjacent_intervals hab ih.1]⟩

private lemma adjPairs_mem_iff' {α : Type*} :
    ∀ (l : List α) (p : α × α), p ∈ adjPairs l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, hp => by simp at hp
  | [_], _, hp => by simp at hp
  | a :: b :: rest, p, hp => (List.mem_cons.mp hp).elim
      (fun e ↦ e ▸ ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩)
      (fun hp' ↦ let ih := adjPairs_mem_iff' (b :: rest) p hp'
        ⟨List.mem_cons_of_mem a ih.1, List.mem_cons_of_mem a ih.2⟩)

private lemma adjPairs_shockFree_of_pairwise : ∀ l : List ℝ, l.Pairwise (· < ·) →
      ∀ p ∈ adjPairs l, p.1 < p.2 ∧ ∀ s ∈ l, ¬ (p.1 < s ∧ s < p.2)
  | [], _, _, hp => by simp at hp
  | [_], _, _, hp => by simp at hp
  | a :: b :: rest, hpw, p, hp => by
    rw [List.pairwise_cons] at hpw; rcases List.mem_cons.mp hp with rfl | hp'
    · refine ⟨hpw.1 b List.mem_cons_self, fun s hs hlt ↦ ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact lt_irrefl _ hlt.1
      · rcases List.mem_cons.mp hs' with rfl | hs''
        · exact lt_irrefl _ hlt.2
        · have hbw : (b :: rest).Pairwise (· < ·) := hpw.2
          rw [List.pairwise_cons] at hbw; exact lt_irrefl _ (lt_trans hlt.2 (hbw.1 s hs''))
    · obtain ⟨h12, hno⟩ := adjPairs_shockFree_of_pairwise (b :: rest) hpw.2 p hp'
      refine ⟨h12, fun s hs hlt ↦ ?_⟩; rcases List.mem_cons.mp hs with rfl | hs'
      · exact lt_irrefl _ (lt_trans (hpw.1 p.1 (adjPairs_mem_iff' (b :: rest) p hp').1) hlt.1)
      · exact hno s hs' hlt

/-- Partitioning `[a, b]` by shock times in `(a, b)` yields strictly ordered shock-free
subintervals. -/
theorem adjPairs_pts_shockFree_Icc {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {a b : ℝ} (hab : a < b) :
    ∀ p ∈ adjPairs (a :: (shockTimes cfg).filter (fun s ↦ decide (a < s ∧ s < b)) ++ [b]),
      p.1 < p.2 ∧ ∀ s ∈ shockTimes cfg, ¬ (p.1 < s ∧ s < p.2) := by
  let mid := (shockTimes cfg).filter (fun s ↦ decide (a < s ∧ s < b))
  have hmid : mid.Pairwise (· < ·) :=
    (shockTimes_strictMono cfg).pairwise.sublist List.filter_sublist
  have hpts : (a :: (mid ++ [b])).Pairwise (· < ·) := List.pairwise_cons.mpr
    ⟨fun x hx ↦ (List.mem_append.mp hx).elim
      (fun hxm ↦ (of_decide_eq_true (List.mem_filter.mp hxm).2).1)
      (fun hxb ↦ (List.mem_singleton.mp hxb) ▸ hab),
      List.pairwise_append.mpr ⟨hmid, List.pairwise_singleton _ _, fun x hx y hy ↦ by
        rw [List.mem_singleton.mp hy]; exact (of_decide_eq_true (List.mem_filter.mp hx).2).2⟩⟩
  intro p hp; obtain ⟨h12, hno⟩ := adjPairs_shockFree_of_pairwise _ hpts p hp
  refine ⟨h12, fun s hs hlt ↦ ?_⟩
  by_cases hsb : a < s ∧ s < b
  · exact hno s (List.mem_cons_of_mem a
      (List.mem_append_left _ (List.mem_filter.mpr ⟨hs, decide_eq_true hsb⟩))) hlt
  · have hp1_ge : a ≤ p.1 := by
      rcases List.mem_cons.mp (adjPairs_mem_iff' _ p hp).1 with rfl | hm
      · exact le_rfl
      · rcases List.mem_append.mp hm with hm' | hb'
        · exact (of_decide_eq_true (List.mem_filter.mp hm').2).1.le
        · rw [List.mem_singleton.mp hb']; exact hab.le
    have hp2_le : p.2 ≤ b := by
      rcases List.mem_cons.mp (adjPairs_mem_iff' _ p hp).2 with ha | hm
      · rw [ha]; exact hab.le
      · rcases List.mem_append.mp hm with hm' | hb'
        · exact (of_decide_eq_true (List.mem_filter.mp hm').2).2.le
        · rw [List.mem_singleton.mp hb']
    exact hsb ⟨lt_of_le_of_lt hp1_ge hlt.1, lt_of_lt_of_le hlt.2 hp2_le⟩

/-- Partitioning `[0, t]` by shock times in `(0, t)` yields strictly ordered shock-free
subintervals. -/
theorem adjPairs_pts_shockFree {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) {t : ℝ}
    (ht : 0 < t) : ∀ p ∈ adjPairs (0 :: (shockTimes cfg).filter (fun s ↦ decide (s < t)) ++ [t]),
      p.1 < p.2 ∧ ∀ s ∈ shockTimes cfg, ¬ (p.1 < s ∧ s < p.2) := by
  have hfilter : (shockTimes cfg).filter (fun s ↦ decide (s < t)) =
      (shockTimes cfg).filter (fun s ↦ decide (0 < s ∧ s < t)) := by
    refine List.filter_congr fun s hs ↦ ?_
    simp [shockTimes_pos cfg s hs]
  rw [hfilter]
  exact adjPairs_pts_shockFree_Icc cfg ht

/-- Trajectory integral equation `x_i(t) = x_i + ∫_0^t v_i(s) ds` for `0 ≤ t`. -/
theorem posAt_eq_pos_add_integral_velAt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    posAt cfg i t = cfg.pos i + ∫ s in (0 : ℝ)..t, velAt cfg i s := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp
  · set pts := 0 :: (shockTimes cfg).filter (fun s ↦ decide (s < t)) ++ [t]
    have hpts_ne : pts ≠ [] := List.cons_ne_nil _ _
    have hadj : ∀ p ∈ adjPairs pts, IntervalIntegrable (velAt cfg i) volume p.1 p.2 ∧
        ∫ s in p.1..p.2, velAt cfg i s = posAt cfg i p.2 - posAt cfg i p.1 := fun p hp ↦
      integral_velAt_shockFree cfg i
        (adjPairs_pts_shockFree cfg ht' p hp).1 (adjPairs_pts_shockFree cfg ht' p hp).2
    have hfinal := (adjSum_integral (velAt cfg i) pts hpts_ne fun p hp ↦ (hadj p hp).1).2.symm.trans
      ((adjSum_congr _ _ pts fun p hp ↦ (hadj p hp).2).trans (adjSum_sub (posAt cfg i) pts hpts_ne))
    have hhead : pts.head hpts_ne = 0 := rfl; have hlast : pts.getLast hpts_ne = t := by simp [pts]
    rw [hhead, hlast, posAt_zero] at hfinal; linarith

private lemma sum_filter_le_shockTimes {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {t : ℝ} (J : ℝ → ℝ) (hzero : t ∉ shockTimes cfg → J t = 0) :
    ∑ s ∈ (shockTimes cfg).toFinset.filter (· ≤ t), J s =
      (((shockTimes cfg).filter (fun s ↦ decide (s < t))).map J).sum + J t := by
  classical
  have hnodup := (shockTimes_strictMono cfg).pairwise.nodup
  have hset : (shockTimes cfg).toFinset.filter (· ≤ t) =
      ((shockTimes cfg).filter (fun s ↦ decide (s ≤ t))).toFinset := by ext s; simp
  have h₂ := List.sum_toFinset J (hnodup.filter (fun s ↦ decide (s < t)))
  rw [hset]; by_cases hmem : t ∈ shockTimes cfg
  · have hins : ((shockTimes cfg).filter (fun s ↦ decide (s ≤ t))).toFinset =
        insert t ((shockTimes cfg).filter (fun s ↦ decide (s < t))).toFinset := by
      ext s; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_insert]
      exact ⟨fun ⟨hs, hle⟩ ↦ Or.imp id (fun h ↦ ⟨hs, h⟩) (eq_or_lt_of_le hle),
        fun h ↦ h.elim (fun e ↦ ⟨e ▸ hmem, e ▸ le_rfl⟩) (fun ⟨hs, hlt⟩ ↦ ⟨hs, hlt.le⟩)⟩
    rw [hins, Finset.sum_insert (by simp), h₂, add_comm]
  · have heq : ((shockTimes cfg).filter (fun s ↦ decide (s ≤ t))).toFinset =
        ((shockTimes cfg).filter (fun s ↦ decide (s < t))).toFinset := by
      ext s; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨hs, hle⟩ ↦ ⟨hs, lt_of_le_of_ne hle (fun h ↦ hmem (h ▸ hs))⟩,
        fun ⟨hs, hlt⟩ ↦ ⟨hs, hlt.le⟩⟩
    rw [heq, h₂, hzero hmem, add_zero]

/-- Repaired velocity integral identity including jump discontinuities
`velAt cfg i s - velLeftAt cfg i s` at shock times `s ≤ t`. -/
theorem velAt_eq_vel_add_integral_accelAt_add_jumps {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    velAt cfg i t = cfg.vel i + (∫ s in (0 : ℝ)..t, accelAt cfg i s) +
      ∑ s ∈ (shockTimes cfg).toFinset.filter (· ≤ t), (velAt cfg i s - velLeftAt cfg i s) := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have hempty : (shockTimes cfg).toFinset.filter (· ≤ (0 : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; exact fun s hs hle ↦
        absurd (shockTimes_pos cfg s (List.mem_toFinset.mp hs)) (not_lt_of_ge hle)
    simp [hempty]
  · set mid := (shockTimes cfg).filter (fun s ↦ decide (s < t)); set pts := 0 :: mid ++ [t]
    have hpts_ne : pts ≠ [] := List.cons_ne_nil _ _
    have hadj : ∀ p ∈ adjPairs pts, IntervalIntegrable (accelAt cfg i) volume p.1 p.2 ∧
        ∫ s in p.1..p.2, accelAt cfg i s =
          (velAt cfg i p.2 - velAt cfg i p.1) - (velAt cfg i p.2 - velLeftAt cfg i p.2) := by
      intro p hp; obtain ⟨hint, heq⟩ := integral_accelAt_shockFree cfg i
        (adjPairs_pts_shockFree cfg ht' p hp).1 (adjPairs_pts_shockFree cfg ht' p hp).2
      exact ⟨hint, by linarith⟩
    have hsplit : ∀ l : List ℝ,
        adjSum (fun x y ↦ (velAt cfg i y - velAt cfg i x) - (velAt cfg i y - velLeftAt cfg i y)) l =
        adjSum (fun x y ↦ velAt cfg i y - velAt cfg i x) l -
          adjSum (fun _ y ↦ velAt cfg i y - velLeftAt cfg i y) l := by
      intro l; induction l with | nil => simp | cons a l' ih =>
        cases l' with | nil => simp | cons b rest => simp only [adjSum_cons_cons, ih]; ring
    have hint := adjSum_integral (accelAt cfg i) pts hpts_ne fun p hp ↦ (hadj p hp).1
    have hsum := adjSum_congr (fun x y ↦ ∫ s in x..y, accelAt cfg i s)
      (fun x y ↦ (velAt cfg i y - velAt cfg i x) - (velAt cfg i y - velLeftAt cfg i y))
      pts fun p hp ↦ (hadj p hp).2
    have hint_eq := hint.2.symm.trans (hsum.trans (hsplit pts))
    have hh : pts.head hpts_ne = 0 := rfl; have hl : pts.getLast hpts_ne = t := by simp [pts]
    rw [hh, hl, adjSum_sub (velAt cfg i) pts hpts_ne, hh, hl, velAt_zero] at hint_eq
    have hsnd : adjSum (fun _ y ↦ velAt cfg i y - velLeftAt cfg i y) pts =
        (mid.map (fun y ↦ velAt cfg i y - velLeftAt cfg i y)).sum +
          (velAt cfg i t - velLeftAt cfg i t) := by
      simpa [pts] using adjSum_snd (fun y ↦ velAt cfg i y - velLeftAt cfg i y) 0 (mid ++ [t])
    have hjumps : ∑ s ∈ (shockTimes cfg).toFinset.filter (· ≤ t),
        (velAt cfg i s - velLeftAt cfg i s) =
        (mid.map (fun y ↦ velAt cfg i y - velLeftAt cfg i y)).sum +
          (velAt cfg i t - velLeftAt cfg i t) :=
      sum_filter_le_shockTimes cfg (fun y ↦ velAt cfg i y - velLeftAt cfg i y) fun hmem ↦ by
        rw [velAt_def, velLeftAt_def, clusterOf_def, clusterLeftOf_def,
          clusterLeftPartitionAt_eq_of_not_mem_shockTimes cfg hmem]
        ring
    linarith

/-- When no velocity jumps occur at shock times `s ≤ t`, the unadjusted velocity integral identity
`velAt cfg i t = cfg.vel i + ∫ s in 0..t, accelAt cfg i s` holds. -/
theorem velAt_eq_vel_add_integral_accelAt_of_no_jumps {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) (ht : 0 ≤ t)
    (hno : ∀ s ∈ shockTimes cfg, s ≤ t → velAt cfg i s = velLeftAt cfg i s) :
    velAt cfg i t = cfg.vel i + ∫ s in (0 : ℝ)..t, accelAt cfg i s := by
  have h := velAt_eq_vel_add_integral_accelAt_add_jumps cfg i t ht
  have hzero : ∑ s ∈ (shockTimes cfg).toFinset.filter (· ≤ t),
      (velAt cfg i s - velLeftAt cfg i s) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_filter, List.mem_toFinset] at hs
    rw [hno s hs.1 hs.2, sub_self]
  linarith

/-- Global momentum conservation across all `N` particles for all `t : ℝ`. -/
theorem sum_mass_mul_velAt_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) : ∑ i, cfg.mass i * velAt cfg i t =
      ∑ i, cfg.mass i * cfg.vel i + ∫ s in (0 : ℝ)..t, ∑ i, cfg.mass i * accelAt cfg i s := by
  have hacc : ∀ s : ℝ, ∑ i, cfg.mass i * accelAt cfg i s = ∑ i, cfg.mass i * cfg.accel i := by
    intro s; set P := clusterPartitionAt cfg s
    rw [← partition_sum_eq P, ← partition_sum_eq P (fun j ↦ cfg.mass j * cfg.accel j)]
    refine congrArg List.sum (List.map_congr_left fun B hB ↦ ?_)
    rw [show ∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * accelAt cfg j s =
        (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j) * blockAccel cfg B from by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [accelAt_def, clusterOf_def,
          ← P.eq_blockOf_of_mem hB (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]]
    rw [blockAccel_def, ← blockMass_def]
    exact mul_div_cancel₀ _ (blockMass_pos cfg B).ne'
  have hvel : ∑ i, cfg.mass i * velAt cfg i t =
      (∑ i, cfg.mass i * cfg.vel i) + t * ∑ i, cfg.mass i * cfg.accel i := by
    set P := clusterPartitionAt cfg t; rw [← partition_sum_eq P]
    have hbv : ∀ B ∈ P.blocks, ∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * velAt cfg j t =
        ∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * (cfg.vel j + t * cfg.accel j) := by
      intro B hB; rw [show ∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * velAt cfg j t =
          (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j) * blockVel cfg B t from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by
          rw [velAt_def, clusterOf_def,
            ← P.eq_blockOf_of_mem hB (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]]
      rw [blockVel_def, ← blockMass_def]
      exact mul_div_cancel₀ _ (blockMass_pos cfg B).ne'
    rw [List.map_congr_left hbv, partition_sum_eq P]
    simp_rw [show ∀ j, cfg.mass j * (cfg.vel j + t * cfg.accel j) =
        cfg.mass j * cfg.vel j + t * (cfg.mass j * cfg.accel j) from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [hacc]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hvel]

private lemma mergePartition_blocks_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ) (bs : List (ClusterBlock N))
    (hP : P.blocks = bs) (hchain : bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val)) :
    (mergePartition cfg P t).blocks = mergeBlocks cfg t bs hchain := by
  rcases P with ⟨blocks, hne, hch, hl, hr⟩; dsimp at hP; subst hP
  exact mergePartition_blocks_def cfg _ t

/-- Counterexample to the unadjusted velocity integral equation in Proposition 2.1 `(2i)`: on
`twoParticleCollisionConfig`, particle `0` collides with particle `1` at
`t₁ = (Real.sqrt 5 - 1) / 2` and undergoes a nonzero negative velocity jump `-Real.sqrt 5 / 2`. -/
theorem erratum_velAt_ne_vel_add_integral_accelAt : velAt twoParticleCollisionConfig 0 1 ≠
      twoParticleCollisionConfig.vel 0 +
        ∫ s in (0 : ℝ)..1, accelAt twoParticleCollisionConfig 0 s := by
  classical
  set cfg := twoParticleCollisionConfig; set t₁ : ℝ := (Real.sqrt 5 - 1) / 2
  have hsqrt5_gt2 : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt5_lt3 : Real.sqrt 5 < 3 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
  have ht₁_lt1 : t₁ < 1 := by dsimp [t₁]; linarith
  let B₀ : ClusterBlock 2 := ⟨0, 0, le_rfl⟩; let B₁ : ClusterBlock 2 := ⟨1, 1, le_rfl⟩
  let B₀₁ : ClusterBlock 2 := ⟨0, 1, by decide⟩
  have hIcc₀ : Finset.Icc B₀.left B₀.right = {0} := by decide
  have hIcc₁ : Finset.Icc B₁.left B₁.right = {1} := by decide
  have hIcc₀₁ : Finset.Icc B₀₁.left B₀₁.right = {0, 1} := by decide
  have hP₀ : (initialPartition 2).blocks = [B₀, B₁] := by rw [initialPartition_blocks]; rfl
  have hmass₀ : blockMass cfg B₀ = 1 / 2 := by rw [blockMass_def, hIcc₀]; dsimp [cfg]; simp
  have hmass₁ : blockMass cfg B₁ = 1 / 2 := by rw [blockMass_def, hIcc₁]; dsimp [cfg]; simp
  have hacc₀ : blockAccel cfg B₀ = 0 := by rw [blockAccel_def, hmass₀, hIcc₀]; dsimp [cfg]; simp
  have hacc₁ : blockAccel cfg B₁ = -2 := by rw [blockAccel_def, hmass₁, hIcc₁]; dsimp [cfg]; simp
  have hvel₀ : blockVel₀ cfg B₀ = 1 := by rw [blockVel₀_def, hmass₀, hIcc₀]; dsimp [cfg]; simp
  have hvel₁ : blockVel₀ cfg B₁ = 0 := by rw [blockVel₀_def, hmass₁, hIcc₁]; dsimp [cfg]; simp
  have hpos₀ : blockPos₀ cfg B₀ = 0 := by rw [blockPos₀_def, hmass₀, hIcc₀]; dsimp [cfg]; simp
  have hpos₁ : blockPos₀ cfg B₁ = 1 := by rw [blockPos₀_def, hmass₁, hIcc₁]; dsimp [cfg]; simp
  have hnext₀ : nextCollisionTime cfg (initialPartition 2) 0 = some t₁ := by
    rw [nextCollisionTime_def, candidateCollisionTimes_def, hP₀]
    simp only [adjPairs_cons_cons, adjPairs_singleton, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, pairCollisionTimes_def]
    rw [hacc₀, hacc₁, hvel₀, hvel₁, hpos₀, hpos₁, show (1 / 2 : ℝ) * (-2 - 0) = -1 by norm_num,
      show (0 : ℝ) - 1 = -1 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num]
    have hroots : quadraticRoots (-1) (-1) 1 = [t₁, (-1 + -Real.sqrt 5) / 2] := by
      have h1 : (-1 : ℝ) ≠ 0 := by norm_num
      have h2 : ¬ ((-1 : ℝ) ^ 2 - 4 * (-1) * 1 < 0) := by norm_num
      simp only [quadraticRoots_def, h1, ↓reduceIte, h2]
      rw [show (-1 : ℝ) ^ 2 - 4 * (-1) * 1 = 5 by norm_num]
      simp only [List.cons.injEq, and_true]; exact ⟨by dsimp [t₁]; ring, by ring⟩
    rw [hroots]; simp [ht₁_pos, show ¬ (0 < (-1 + -Real.sqrt 5) / 2) by linarith]
  have hpos_eq : blockPos cfg B₀ t₁ = blockPos cfg B₁ t₁ := by
    rw [blockPos_eq cfg B₀ t₁, blockPos_eq cfg B₁ t₁, hpos₀, hvel₀, hacc₀, hpos₁, hvel₁, hacc₁]
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hquad : 4 * t₁ ^ 2 + 4 * t₁ - 4 = Real.sqrt 5 ^ 2 - 5 := by dsimp [t₁]; ring
    linarith
  have hmerge : (mergePartition cfg (initialPartition 2) t₁).blocks = [B₀₁] := by
    have hch : [B₀, B₁].IsChain (fun x y ↦ x.right.val + 1 = y.left.val) :=
      List.isChain_cons_cons.mpr ⟨rfl, List.IsChain.singleton B₁⟩
    rw [mergePartition_blocks_eq cfg (initialPartition 2) t₁ [B₀, B₁] hP₀ hch]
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
  have hvel_eq := velAt_eq_vel_add_integral_accelAt_add_jumps cfg 0 1 zero_le_one
  rw [show shockTimes cfg = [t₁] by rw [shockTimes_def, hev]; rfl] at hvel_eq
  have hfilter : ([t₁].toFinset.filter (· ≤ (1 : ℝ))) = {t₁} := by
    ext s; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_filter,
      Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ ht₁_lt1.le⟩⟩
  rw [hfilter, Finset.sum_singleton] at hvel_eq; have hleft : velLeftAt cfg 0 t₁ = 1 := by
    have hP : clusterLeftPartitionAt cfg t₁ = initialPartition 2 := by
      rw [clusterLeftPartitionAt_def, stageLookup_congr _ hev _ (List.cons_ne_nil _ _),
        stageLookup_cons_cons]
      split_ifs with h <;> [rfl; exact absurd le_rfl h]
    have hcl : clusterLeftOf cfg 0 t₁ = B₀ := by
      rw [clusterLeftOf_def, hP, ClusterPartition.blockOf_initial]
    rw [velLeftAt_def, hcl, blockVel_eq, hvel₀, hacc₀]; ring
  have hright : velAt cfg 0 t₁ = 1 / 2 - t₁ := by
    have hP : clusterPartitionAt cfg t₁ = mergePartition cfg (initialPartition 2) t₁ := by
      rw [clusterPartitionAt_def, stageLookup_congr _ hev _ (List.cons_ne_nil _ _),
        stageLookup_cons_cons]
      split_ifs with h <;> [exact absurd h (lt_irrefl t₁); simp]
    have hcl : clusterOf cfg 0 t₁ = B₀₁ := by
      rw [clusterOf_def]; symm; exact (clusterPartitionAt cfg t₁).eq_blockOf_of_mem
        (by rw [hP, hmerge]; exact List.mem_cons_self) (Fin.zero_le 0) (Fin.zero_le 1)
    rw [velAt_def, hcl, blockVel_def, blockMass_def, hIcc₀₁]
    simp [cfg]; ring
  intro hbad
  exact (by rw [hright, hleft]; dsimp [t₁]; linarith : velAt cfg 0 t₁ - velLeftAt cfg 0 t₁ ≠ 0)
    (by linarith)

/-! ### Discrete Mass Measure Representation (Definition 2.2 and Corollary 2.3) -/

/-- Discrete initial mass measure `P₀ = ∑ j, m_j δ_{x_j}` on `ℝ`. -/
noncomputable def initialMassMeasure {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    Measure ℝ := ∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • Measure.dirac (cfg.pos j)

/-- Definitional unfolding of `initialMassMeasure`. -/
theorem initialMassMeasure_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    initialMassMeasure cfg =
      ∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • Measure.dirac (cfg.pos j) := by
  unfold initialMassMeasure; rfl

private noncomputable def initialLookupFn {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (vals : Fin N → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ j : Fin N, cfg.pos j = x then vals h.choose else 0

private lemma initialLookupFn_pos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (vals : Fin N → ℝ) (j : Fin N) :
    initialLookupFn cfg vals (cfg.pos j) = vals j := by
  unfold initialLookupFn; split_ifs with h
  · exact congrArg vals (cfg.strictMono_pos.injective h.choose_spec)
  · exact absurd ⟨j, rfl⟩ h

private lemma initialLookupFn_of_not_exists {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (vals : Fin N → ℝ) {x : ℝ}
    (hx : ¬ ∃ j : Fin N, cfg.pos j = x) : initialLookupFn cfg vals x = 0 := by
  unfold initialLookupFn; exact dite_eq_right fun h ↦ absurd h hx

private lemma measurable_initialLookupFn {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (vals : Fin N → ℝ) :
    Measurable (initialLookupFn cfg vals) := by
  have heq : initialLookupFn cfg vals =
      fun x ↦ ∑ j : Fin N, Set.indicator {cfg.pos j} (fun _ ↦ vals j) x := by
    ext x
    by_cases hx : ∃ j : Fin N, cfg.pos j = x
    · obtain ⟨j, rfl⟩ := hx
      rw [initialLookupFn_pos, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [cfg.strictMono_pos.injective.eq_iff, hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [initialLookupFn_of_not_exists cfg vals hx]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      have hne : cfg.pos j ≠ x := fun h ↦ hx ⟨j, h⟩
      simp [hne.symm]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.indicator (measurableSet_singleton (cfg.pos j))

/-- Initial velocity function `u₀ : ℝ → ℝ` sending `cfg.pos j` to `cfg.vel j` and `0` elsewhere. -/
noncomputable def initialVelFn {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) : ℝ → ℝ :=
  initialLookupFn cfg cfg.vel

/-- Definitional unfolding of `initialVelFn`. -/
theorem initialVelFn_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x : ℝ) :
    initialVelFn cfg x = by
      classical
      exact if h : ∃ j : Fin N, cfg.pos j = x then cfg.vel h.choose else 0 := by
  unfold initialVelFn initialLookupFn; rfl

/-- Initial acceleration function `γ₀ : ℝ → ℝ` sending `cfg.pos j` to `cfg.accel j` and `0`
elsewhere. -/
noncomputable def initialAccelFn {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) : ℝ → ℝ :=
  initialLookupFn cfg cfg.accel

/-- Definitional unfolding of `initialAccelFn`. -/
theorem initialAccelFn_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (x : ℝ) :
    initialAccelFn cfg x = by
      classical
      exact if h : ∃ j : Fin N, cfg.pos j = x then cfg.accel h.choose else 0 := by
  unfold initialAccelFn initialLookupFn; rfl

@[simp] theorem initialVelFn_pos {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (j : Fin N) :
    initialVelFn cfg (cfg.pos j) = cfg.vel j := initialLookupFn_pos cfg cfg.vel j

@[simp] theorem initialAccelFn_pos {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (j : Fin N) :
    initialAccelFn cfg (cfg.pos j) = cfg.accel j := initialLookupFn_pos cfg cfg.accel j

/-- `initialVelFn` vanishes outside `Set.range cfg.pos`. -/
theorem initialVelFn_of_not_exists {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) {x : ℝ}
    (hx : ¬ ∃ j : Fin N, cfg.pos j = x) : initialVelFn cfg x = 0 :=
  initialLookupFn_of_not_exists cfg cfg.vel hx

/-- `initialAccelFn` vanishes outside `Set.range cfg.pos`. -/
theorem initialAccelFn_of_not_exists {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) {x : ℝ}
    (hx : ¬ ∃ j : Fin N, cfg.pos j = x) : initialAccelFn cfg x = 0 :=
  initialLookupFn_of_not_exists cfg cfg.accel hx

/-- Measurability of `initialVelFn cfg`. -/
theorem measurable_initialVelFn {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    Measurable (initialVelFn cfg) :=
  measurable_initialLookupFn cfg cfg.vel

/-- Measurability of `initialAccelFn cfg`. -/
theorem measurable_initialAccelFn {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    Measurable (initialAccelFn cfg) :=
  measurable_initialLookupFn cfg cfg.accel

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma measure_restrict_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (A : Set ℝ) : (∑ j ∈ s, μ j).restrict A = ∑ j ∈ s, (μ j).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, Measure.restrict_add, ih]

private lemma integrable_finset_sum_measure' {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (f : ℝ → ℝ) (hint : ∀ j ∈ s, Integrable f (μ j)) : Integrable f (∑ j ∈ s, μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hint a
      (Finset.mem_insert_self a s)).add_measure (ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure' {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (f : ℝ → ℝ) (hint : ∀ j ∈ s, Integrable f (μ j)) :
    ∫ x, f x ∂(∑ j ∈ s, μ j) = ∑ j ∈ s, ∫ x, f x ∂(μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure
      (hint a (Finset.mem_insert_self a s)) (integrable_finset_sum_measure' s μ f fun j hj ↦
      hint j (Finset.mem_insert_of_mem hj)), ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)]

private lemma initialMassMeasure_real_Icc {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) :
    (initialMassMeasure cfg).real (Set.Icc (cfg.pos B.left) (cfg.pos B.right)) =
      blockMass cfg B := by
  rw [Measure.real_def, initialMassMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc]
  rw [ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by by_cases hj : cfg.pos j ∈ Set.Icc (cfg.pos B.left) (cfg.pos B.right) <;> simp [hj])]
  simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero,
    apply_ite ENNReal.toReal, ENNReal.toReal_zero, ENNReal.toReal_ofReal (cfg.pos_mass _).le]
  rw [← Finset.sum_filter (p := fun j ↦ cfg.pos j ∈ Set.Icc (cfg.pos B.left) (cfg.pos B.right))]
  rw [blockMass_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc, Finset.mem_Icc,
    cfg.strictMono_pos.le_iff_le]

private lemma setIntegral_initialMassMeasure_Icc {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) (f : ℝ → ℝ) :
    ∫ x in Set.Icc (cfg.pos B.left) (cfg.pos B.right), f x ∂(initialMassMeasure cfg) =
      ∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * f (cfg.pos j) := by
  set s := Set.Icc (cfg.pos B.left) (cfg.pos B.right)
  have hrestrict : (initialMassMeasure cfg).restrict s =
      ∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • (Measure.dirac (cfg.pos j)).restrict s := by
    rw [initialMassMeasure_def, measure_restrict_finset_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Measure.restrict_smul _ _ _
  rw [hrestrict, integral_finset_sum_measure' _ _ f fun j _ ↦
    (integrable_dirac (by simp : ‖f (cfg.pos j)‖ₑ < ⊤)).restrict.smul_measure ENNReal.ofReal_ne_top]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (cfg.pos_mass _).le,
    setIntegral_dirac f _ s, smul_eq_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter (p := fun j ↦ cfg.pos j ∈ Set.Icc (cfg.pos B.left) (cfg.pos B.right))]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc, Finset.mem_Icc,
    cfg.strictMono_pos.le_iff_le]

private lemma block_div_mass_eq_integral {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) (f : ℝ → ℝ) (g : Fin N → ℝ)
    (hfg : ∀ j ∈ Finset.Icc (clusterOf cfg i t).left (clusterOf cfg i t).right,
      f (cfg.pos j) = g j) :
    (∑ j ∈ Finset.Icc (clusterOf cfg i t).left (clusterOf cfg i t).right, cfg.mass j * g j) /
        blockMass cfg (clusterOf cfg i t) =
      (∫ x in Set.Icc (cfg.pos (clusterOf cfg i t).left) (cfg.pos (clusterOf cfg i t).right),
        f x ∂(initialMassMeasure cfg)) /
      (initialMassMeasure cfg).real
        (Set.Icc (cfg.pos (clusterOf cfg i t).left) (cfg.pos (clusterOf cfg i t).right)) := by
  rw [initialMassMeasure_real_Icc, setIntegral_initialMassMeasure_Icc]
  exact congrArg (· / blockMass cfg (clusterOf cfg i t))
    (Finset.sum_congr rfl fun j hj ↦ by rw [hfg j hj])

/-- Cluster mass expressed as the `initialMassMeasure` of `[x_{left}, x_{right}]`. -/
theorem massAt_eq_initialMassMeasure {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) : massAt cfg i t =
      (initialMassMeasure cfg).real
        (Set.Icc (cfg.pos (clusterOf cfg i t).left) (cfg.pos (clusterOf cfg i t).right)) := by
  rw [massAt_def, initialMassMeasure_real_Icc]

/-- Cluster acceleration expressed as the `initialMassMeasure`-weighted average of `initialAccelFn`
over `[x_{left}, x_{right}]`. -/
theorem accelAt_eq_integral {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    accelAt cfg i t =
      (∫ x in Set.Icc (cfg.pos (clusterOf cfg i t).left) (cfg.pos (clusterOf cfg i t).right),
        initialAccelFn cfg x ∂(initialMassMeasure cfg)) /
      (initialMassMeasure cfg).real
        (Set.Icc (cfg.pos (clusterOf cfg i t).left) (cfg.pos (clusterOf cfg i t).right)) := by
  rw [accelAt_def, blockAccel_def]
  exact block_div_mass_eq_integral cfg i t (initialAccelFn cfg) cfg.accel
    fun j _ ↦ initialAccelFn_pos cfg j

/-- Cluster velocity expressed as the `initialMassMeasure`-weighted average of
`x ↦ initialVelFn cfg x + t * initialAccelFn cfg x` over `[x_{left}, x_{right}]`. -/
theorem velAt_eq_integral {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    velAt cfg i t =
      (∫ x in Set.Icc (cfg.pos (clusterOf cfg i t).left) (cfg.pos (clusterOf cfg i t).right),
        (initialVelFn cfg x + t * initialAccelFn cfg x) ∂(initialMassMeasure cfg)) /
      (initialMassMeasure cfg).real
        (Set.Icc (cfg.pos (clusterOf cfg i t).left) (cfg.pos (clusterOf cfg i t).right)) := by
  rw [velAt_def, blockVel_def]
  exact block_div_mass_eq_integral cfg i t (fun x ↦ initialVelFn cfg x + t * initialAccelFn cfg x)
    (fun j ↦ cfg.vel j + t * cfg.accel j) fun j _ ↦ by simp

/-- Cluster position expressed as the `initialMassMeasure`-weighted average of
`x ↦ x + t * initialVelFn cfg x + (1 / 2) * t ^ 2 * initialAccelFn cfg x` over
`[x_{left}, x_{right}]`. -/
theorem posAt_eq_integral {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (i : Fin N) (t : ℝ) :
    posAt cfg i t =
      (∫ x in Set.Icc (cfg.pos (clusterOf cfg i t).left) (cfg.pos (clusterOf cfg i t).right),
        (x + t * initialVelFn cfg x + (1 / 2 : ℝ) * t ^ 2 * initialAccelFn cfg x)
        ∂(initialMassMeasure cfg)) /
      (initialMassMeasure cfg).real
        (Set.Icc (cfg.pos (clusterOf cfg i t).left) (cfg.pos (clusterOf cfg i t).right)) := by
  rw [posAt_def, blockPos_def]
  exact block_div_mass_eq_integral cfg i t
    (fun x ↦ x + t * initialVelFn cfg x + (1 / 2 : ℝ) * t ^ 2 * initialAccelFn cfg x)
    (fun j ↦ cfg.pos j + t * cfg.vel j + (1 / 2 : ℝ) * t ^ 2 * cfg.accel j) fun j _ ↦ by simp

end Papers.arxiv_2509_07207
