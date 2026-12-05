module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, H. R. Carvajal Mora, F. J. López-Martínez, "Understanding the Role of
   Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces", arXiv:2511.18663
   (v1), https://arxiv.org/abs/2511.18663. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.18663/README.md.
-/

public import Papers.arxiv_2511_18663.SystemModel

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Evolutionary Particle Swarm Optimization (E-PSO) for FRIS Position Selection

Formalization of Section 3.2.1 (Evolutionary Particle Swarm Optimization for Position Selection,
Eqs. (5)–(6) and Algorithm 1) of J. D. Vega-Sánchez, V. H. Garzón Pacheco, N. V. Orozco Garzón,
H. R. Carvajal Mora, and F. J. López-Martínez, *Understanding the Role of Phase and Position Design
in Fluid Reconfigurable Intelligent Surfaces* (`main.tex`,
`arXiv:2511.18663v1`), proved in Lean with standard axioms.

## Main declarations

* **E-PSO Velocity, Mutation, and Nearest-Preset Projection**:
  - `Papers.«arxiv-2511.18663».epsoVelocityUpdate`,
    `Papers.«arxiv-2511.18663».epsoVelocityUpdate_of_consensus`: E-PSO velocity update (Eq. (5)) and
    reduction to inertia damping at swarm consensus.
  - `Papers.«arxiv-2511.18663».epsoMutation`,
    `Papers.«arxiv-2511.18663».epsoPositionUpdate`,
    `Papers.«arxiv-2511.18663».epsoPositionUpdate_mem_subarea_of_zero_mutation`,
    `Papers.«arxiv-2511.18663».exists_mutation_not_mem_subarea`: Gaussian perturbation and
    projected position update (Eq. (6)), subarea invariance under zero mutation, and subarea escape
    under nonzero perturbation.
  - `Papers.«arxiv-2511.18663».projectToSubarea`,
    `Papers.«arxiv-2511.18663».projectToSubarea_mem`,
    `Papers.«arxiv-2511.18663».dist_projectToSubarea_le`,
    `Papers.«arxiv-2511.18663».projectToSubarea_eq_self`,
    `Papers.«arxiv-2511.18663».epsoFeasiblePositionUpdate`,
    `Papers.«arxiv-2511.18663».epsoFeasiblePositionUpdate_mem`: nearest-preset Euclidean projection
    onto a finite subarea `𝒮_m`, idempotence on `𝒮_m`, and repaired post-mutation position update.
* **Multi-Particle E-PSO Swarm Dynamics**:
  - `Papers.«arxiv-2511.18663».EpsoParticleState`,
    `Papers.«arxiv-2511.18663».epsoSwarmCoeffs`,
    `Papers.«arxiv-2511.18663».bestMaxParticleIdx`,
    `Papers.«arxiv-2511.18663».epsoInit`,
    `Papers.«arxiv-2511.18663».epsoStep`,
    `Papers.«arxiv-2511.18663».epsoTrajectory`,
    `Papers.«arxiv-2511.18663».epsoTrajectory_pBest_fitness_mono`,
    `Papers.«arxiv-2511.18663».epsoTrajectory_gBest_fitness_mono`,
    `Papers.«arxiv-2511.18663».epsoTrajectory_gBest_fitness_tendsto`,
    `Papers.«arxiv-2511.18663».epsoTrajectory_zero_mutation_eq_swarmTrajectory`: multi-particle
    E-PSO swarm state reusing `ParticleSwarm.SwarmState`, monotone non-decreasing personal- and
    global-best fitness, convergence of bounded global-best fitness, and exact trajectory
    coincidence with `ParticleSwarm.swarmTrajectory` when mutation vanishes.
* **Sequential Subarea Selection and Spacing Re-optimization (Algorithm 1)**:
  - `Papers.«arxiv-2511.18663».spacingFeasibleCandidates`,
    `Papers.«arxiv-2511.18663».epsoSelectOrReoptimize`,
    `Papers.«arxiv-2511.18663».epsoSequentialSelect`,
    `Papers.«arxiv-2511.18663».epsoSequentialSelect_subareaGrid_isFeasible`,
    `Papers.«arxiv-2511.18663».epsoFullAlgorithm`,
    `Papers.«arxiv-2511.18663».epsoFullAlgorithm_isFeasible`,
    `Papers.«arxiv-2511.18663».epsoFullAlgorithm_two_subarea_witness`: outer sequential loop over
    `m = 1, ..., M` with minimum-spacing re-optimization within `𝒮_m` (Algorithm 1, lines 4–18),
    unconditional feasibility guarantee on the FRIS subarea grid, and a non-degenerate 2-subarea
    benchmark witness.

## Source correspondence

* `main.tex` (`arXiv:2511.18663v1`):
  - Section 3.2.1, Eq. (5) (`\eqref{eq:pso_velocity}`): `epsoVelocityUpdate`,
    `epsoVelocityUpdate_of_consensus`, `epsoStep_vel_eq_particleSwarm_nextVel`.
  - Section 3.2.1, Eq. (6) (`\eqref{eq:pso_position}`): `epsoMutation`, `epsoPositionUpdate`,
    `epsoPositionUpdate_mem_subarea_of_zero_mutation`, `exists_mutation_not_mem_subarea`,
    `projectToSubarea`, `epsoFeasiblePositionUpdate`.
  - Section 3.2.1, Algorithm 1 (`\label{alg:epso}`): `EpsoParticleState`, `epsoInit`, `epsoStep`,
    `epsoTrajectory`, `epsoTrajectory_gBest_fitness_mono`, `epsoTrajectory_gBest_fitness_tendsto`,
    `epsoTrajectory_zero_mutation_eq_swarmTrajectory`, `epsoSelectOrReoptimize`,
    `epsoSequentialSelect`, `epsoFullAlgorithm`, `epsoFullAlgorithm_isFeasible`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18663

open Filter Topology

namespace ParticleSwarm

/-- State of a particle swarm over index type `ι` in search space `X`. -/
@[ext]
structure SwarmState (ι X : Type*) where
  pos : ι → X
  vel : ι → X
  pbest : ι → X
  gbest : X

/-- Acceleration and inertia coefficient schedules for particle swarm optimization. -/
structure SwarmCoeffs (ι : Type*) where
  inertia : ℕ → ℝ
  cognitive : ℝ
  social : ℝ
  cogRand : ℕ → ι → ℝ
  socRand : ℕ → ι → ℝ

/-- Deterministic least-index minimizer of `f ∘ P` over a nonempty finite ordered index type. -/
def bestParticleIdx {ι X : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : X → ℝ) (P : ι → X) : ι := by
  classical
  let mins := Finset.univ.filter (fun i ↦ ∀ j, f (P i) ≤ f (P j))
  have hne : mins.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_min_image Finset.univ (fun i ↦ f (P i)) Finset.univ_nonempty
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hi₀ j (Finset.mem_univ _)⟩⟩
  exact mins.min' hne

lemma f_bestParticleIdx_le {ι X : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : X → ℝ) (P : ι → X) (i : ι) :
    f (P (bestParticleIdx f P)) ≤ f (P i) := by
  classical
  dsimp only [bestParticleIdx]
  let mins := Finset.univ.filter (fun i ↦ ∀ j, f (P i) ≤ f (P j))
  have hne : mins.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_min_image Finset.univ (fun i ↦ f (P i)) Finset.univ_nonempty
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hi₀ j (Finset.mem_univ _)⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem mins hne)).2 i

/-- Single-particle personal-best update for minimization of `f`. -/
def nextPBest {X : Type*} (f : X → ℝ) (pNew pBest : X) : X :=
  if f pNew ≤ f pBest then pNew else pBest

lemma f_nextPBest_le_curr {X : Type*} (f : X → ℝ) (pNew pBest : X) :
    f (nextPBest f pNew pBest) ≤ f pBest := by
  dsimp only [nextPBest]
  split_ifs with h
  · exact h
  · exact le_rfl

lemma f_nextPBest_le_cand {X : Type*} (f : X → ℝ) (pNew pBest : X) :
    f (nextPBest f pNew pBest) ≤ f pNew := by
  dsimp only [nextPBest]
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_ge h

/-- Swarm-wide global-best update for minimization of `f`. -/
def nextGBest {ι X : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : X → ℝ) (P : ι → X) (gBest : X) : X :=
  let cand := P (bestParticleIdx f P)
  if f cand ≤ f gBest then cand else gBest

lemma f_nextGBest_le_curr {ι X : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : X → ℝ) (P : ι → X) (gBest : X) :
    f (nextGBest f P gBest) ≤ f gBest := by
  dsimp only [nextGBest]
  split_ifs with h
  · exact h
  · exact le_rfl

lemma f_nextGBest_le_pbest {ι X : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : X → ℝ) (P : ι → X) (gBest : X) (i : ι) :
    f (nextGBest f P gBest) ≤ f (P i) := by
  dsimp only [nextGBest]
  split_ifs with h
  · exact f_bestParticleIdx_le f P i
  · exact (le_of_not_ge h).trans (f_bestParticleIdx_le f P i)

/-- Initial swarm state at `t = 0`. -/
def swarmInit {ι X : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : X → ℝ) (p₀ v₀ : ι → X) : SwarmState ι X :=
  { pos := p₀, vel := v₀, pbest := p₀, gbest := p₀ (bestParticleIdx f p₀) }

/-- Standard PSO velocity update. -/
def nextVel {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (c : SwarmCoeffs ι) (t : ℕ) (s : SwarmState ι X) (i : ι) : X :=
  c.inertia t • s.vel i + (c.cognitive * c.cogRand t i) • (s.pbest i - s.pos i) +
    (c.social * c.socRand t i) • (s.gbest - s.pos i)

/-- Projected PSO position update. -/
def nextPos {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (proj : X → X) (c : SwarmCoeffs ι) (t : ℕ) (s : SwarmState ι X) (i : ι) : X :=
  proj (s.pos i + nextVel c t s i)

lemma nextPos_def {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (proj : X → X) (c : SwarmCoeffs ι) (t : ℕ) (s : SwarmState ι X) (i : ι) :
    nextPos proj c t s i = proj (s.pos i + nextVel c t s i) := by
  rfl

/-- Standard PSO trajectory for minimization of `f`. -/
def swarmTrajectory {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : X → ℝ) (proj : X → X) (c : SwarmCoeffs ι) (p₀ v₀ : ι → X) :
    ℕ → SwarmState ι X
  | 0 => swarmInit f p₀ v₀
  | t + 1 =>
      let s := swarmTrajectory f proj c p₀ v₀ t
      let vNext := fun i ↦ nextVel c t s i
      let pNext := fun i ↦ nextPos proj c t s i
      let pBestNext := fun i ↦ nextPBest f (pNext i) (s.pbest i)
      { pos := pNext, vel := vNext, pbest := pBestNext, gbest := nextGBest f pBestNext s.gbest }

lemma swarmTrajectory_succ {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : X → ℝ) (proj : X → X) (c : SwarmCoeffs ι) (p₀ v₀ : ι → X) (t : ℕ) :
    swarmTrajectory f proj c p₀ v₀ (t + 1) =
      let s := swarmTrajectory f proj c p₀ v₀ t
      let vNext := fun i ↦ nextVel c t s i
      let pNext := fun i ↦ nextPos proj c t s i
      let pBestNext := fun i ↦ nextPBest f (pNext i) (s.pbest i)
      { pos := pNext, vel := vNext, pbest := pBestNext,
        gbest := nextGBest f pBestNext s.gbest } := by
  rfl

end ParticleSwarm

/-! ### 1. E-PSO Velocity, Mutation, and Nearest-Preset Subarea Projection -/

/-- E-PSO velocity update (Eq. (5)):
`v^{(t+1)} = δ v^{(t)} + c₁ r₁ (p_{best} - p^{(t)}) + c₂ r₂ (g_{best} - p^{(t)})`. -/
def epsoVelocityUpdate (δ c₁ c₂ r₁ r₂ : ℝ)
    (v p pBest gBest : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  δ • v + (c₁ * r₁) • (pBest - p) + (c₂ * r₂) • (gBest - p)

/-- Definitional unfolding of `epsoVelocityUpdate`. -/
lemma epsoVelocityUpdate_def (δ c₁ c₂ r₁ r₂ : ℝ)
    (v p pBest gBest : EuclideanSpace ℝ (Fin 2)) :
    epsoVelocityUpdate δ c₁ c₂ r₁ r₂ v p pBest gBest =
      δ • v + (c₁ * r₁) • (pBest - p) + (c₂ * r₂) • (gBest - p) := by
  rfl

/-- At consensus `p = pBest = gBest`, `epsoVelocityUpdate` reduces to inertia damping `δ • v`. -/
theorem epsoVelocityUpdate_of_consensus (δ c₁ c₂ r₁ r₂ : ℝ)
    (v p pBest gBest : EuclideanSpace ℝ (Fin 2))
    (hp : p = pBest) (hg : p = gBest) :
    epsoVelocityUpdate δ c₁ c₂ r₁ r₂ v p pBest gBest = δ • v := by
  simp [epsoVelocityUpdate, ← hp, ← hg]

/-- E-PSO Gaussian mutation operator `ℰ(z) = z + ξ` on 2D coordinates. -/
def epsoMutation (p ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  p + ξ

/-- Definitional unfolding of `epsoMutation`. -/
lemma epsoMutation_def (p ξ : EuclideanSpace ℝ (Fin 2)) :
    epsoMutation p ξ = p + ξ := by
  rfl

/-- Zero mutation leaves a position unchanged. -/
@[simp, grind =]
lemma epsoMutation_zero (p : EuclideanSpace ℝ (Fin 2)) :
    epsoMutation p 0 = p :=
  add_zero p

/-- E-PSO position update `p^{(t+1)} = ℰ(𝒵(p^{(t)} + v^{(t+1)}))` (Eq. (6)), combining the
projection operator `proj` with additive perturbation `ξ`. -/
def epsoPositionUpdate (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p vNext ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  epsoMutation (proj (p + vNext)) ξ

/-- Definitional unfolding of `epsoPositionUpdate`. -/
lemma epsoPositionUpdate_def (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p vNext ξ : EuclideanSpace ℝ (Fin 2)) :
    epsoPositionUpdate proj p vNext ξ = epsoMutation (proj (p + vNext)) ξ := by
  rfl

/-- Under zero mutation `ξ = 0`, `epsoPositionUpdate` reduces to the projected step
`proj (p + vNext)`. -/
@[simp, grind =]
lemma epsoPositionUpdate_zero_mutation
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p vNext : EuclideanSpace ℝ (Fin 2)) :
    epsoPositionUpdate proj p vNext 0 = proj (p + vNext) :=
  add_zero _

/-- When `ξ = 0` and `proj` maps into subarea `S_m`, the updated position `epsoPositionUpdate`
is guaranteed to remain in `S_m`. -/
theorem epsoPositionUpdate_mem_subarea_of_zero_mutation
    {S_m : Finset (EuclideanSpace ℝ (Fin 2))}
    {proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hproj : ∀ z, proj z ∈ S_m) (p vNext : EuclideanSpace ℝ (Fin 2)) :
    epsoPositionUpdate proj p vNext 0 ∈ S_m := by
  rw [epsoPositionUpdate_zero_mutation]
  exact hproj (p + vNext)

/-- For any finite subarea `S_m`, there exists a nonzero perturbation `ξ ∈ ℝ²` such that
`epsoPositionUpdate proj p vNext ξ ∉ S_m`, showing that unconstrained post-projection mutation
can leave `S_m` and requires a feasibility repair step. -/
theorem exists_mutation_not_mem_subarea
    (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p vNext : EuclideanSpace ℝ (Fin 2)) :
    ∃ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 ∧ epsoPositionUpdate proj p vNext ξ ∉ S_m := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := proj (p + vNext)
  let R : ℝ := 1 + ∑ x ∈ S_m, ‖x - z₀‖
  have hR_pos : 0 < R := by
    have hsum : 0 ≤ ∑ x ∈ S_m, ‖x - z₀‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]
  have hξ_norm : ‖ξ‖ = R := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [ξ, Real.norm_eq_abs, abs_of_pos hR_pos, Real.sqrt_sq hR_pos.le]
  have hξ_ne : ξ ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hξ_norm
    linarith
  refine ⟨ξ, hξ_ne, fun hmem ↦ ?_⟩
  have hle : ‖(z₀ + ξ) - z₀‖ ≤ ∑ x ∈ S_m, ‖x - z₀‖ :=
    Finset.single_le_sum (fun x _ ↦ norm_nonneg (x - z₀)) hmem
  rw [add_sub_cancel_left, hξ_norm] at hle
  linarith

/-- Nearest-preset Euclidean projection `𝒵_{𝒮_m}(z)` mapping any 2D point `z` to a preset grid
point in the nonempty finite subarea `S_m` minimizing `dist z c`. -/
def projectToSubarea (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (hne : S_m.Nonempty) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Classical.choose (Finset.exists_min_image S_m (fun c ↦ dist z c) hne)

/-- `projectToSubarea S_m hne z` always belongs to `S_m`. -/
theorem projectToSubarea_mem (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (hne : S_m.Nonempty) (z : EuclideanSpace ℝ (Fin 2)) :
    projectToSubarea S_m hne z ∈ S_m :=
  (Classical.choose_spec (Finset.exists_min_image S_m (fun c ↦ dist z c) hne)).1

/-- `projectToSubarea S_m hne z` minimizes Euclidean distance to `z` over all `c ∈ S_m`. -/
theorem dist_projectToSubarea_le (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (hne : S_m.Nonempty) (z : EuclideanSpace ℝ (Fin 2))
    {c : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ S_m) :
    dist z (projectToSubarea S_m hne z) ≤ dist z c :=
  (Classical.choose_spec (Finset.exists_min_image S_m (fun c ↦ dist z c) hne)).2 c hc

/-- `projectToSubarea S_m hne` fixes every preset point already in `S_m`. -/
theorem projectToSubarea_eq_self {S_m : Finset (EuclideanSpace ℝ (Fin 2))}
    (hne : S_m.Nonempty) {c : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ S_m) :
    projectToSubarea S_m hne c = c := by
  have hle := dist_projectToSubarea_le S_m hne c hc
  rw [dist_self] at hle
  exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

/-- Each linearly indexed subarea `subareaByIndex Mh Mv qh qv dH dV m` is nonempty whenever
`0 < qh` and `0 < qv`. -/
theorem subareaByIndex_nonempty {Mh Mv qh qv : ℕ} (hqh : 0 < qh) (hqv : 0 < qv)
    (dH dV : ℝ) (m : Fin (Mh * Mv)) :
    (subareaByIndex Mh Mv qh qv dH dV m).Nonempty :=
  ⟨conventionalRisConfig Mh Mv qh qv dH dV m,
    conventionalRisConfig_mem_subareaByIndex hqh hqv dH dV m⟩

/-- Repaired E-PSO position update projecting the post-mutation point `ℰ(𝒵(p + vNext))` back
into the finite subarea `S_m`. -/
def epsoFeasiblePositionUpdate (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (hne : S_m.Nonempty) (p vNext ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  projectToSubarea S_m hne
    (epsoPositionUpdate (projectToSubarea S_m hne) p vNext ξ)

/-- Definitional unfolding of `epsoFeasiblePositionUpdate`. -/
lemma epsoFeasiblePositionUpdate_def (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (hne : S_m.Nonempty) (p vNext ξ : EuclideanSpace ℝ (Fin 2)) :
    epsoFeasiblePositionUpdate S_m hne p vNext ξ =
      projectToSubarea S_m hne
        (epsoPositionUpdate (projectToSubarea S_m hne) p vNext ξ) := by
  rfl

/-- `epsoFeasiblePositionUpdate` always remains in `S_m` for every perturbation `ξ`. -/
theorem epsoFeasiblePositionUpdate_mem (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (hne : S_m.Nonempty) (p vNext ξ : EuclideanSpace ℝ (Fin 2)) :
    epsoFeasiblePositionUpdate S_m hne p vNext ξ ∈ S_m :=
  projectToSubarea_mem S_m hne _

/-- Under zero mutation `ξ = 0`, `epsoFeasiblePositionUpdate` coincides with
`projectToSubarea S_m hne (p + vNext)`. -/
@[simp, grind =]
theorem epsoFeasiblePositionUpdate_zero_mutation (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (hne : S_m.Nonempty) (p vNext : EuclideanSpace ℝ (Fin 2)) :
    epsoFeasiblePositionUpdate S_m hne p vNext 0 =
      projectToSubarea S_m hne (p + vNext) := by
  rw [epsoFeasiblePositionUpdate_def, epsoPositionUpdate_zero_mutation]
  exact projectToSubarea_eq_self hne (projectToSubarea_mem S_m hne (p + vNext))

/-! ### 2. Multi-Particle E-PSO Swarm Dynamics -/

/-- Multi-particle E-PSO swarm state over `S_particles` particles in `ℝ²`, instantiating
`ParticleSwarm.SwarmState`. -/
abbrev EpsoParticleState (S_particles : ℕ) :=
  ParticleSwarm.SwarmState (Fin S_particles) (EuclideanSpace ℝ (Fin 2))

/-- Package E-PSO scalar schedules `(δ, c₁, c₂, r₁, r₂)` into `ParticleSwarm.SwarmCoeffs`. -/
def epsoSwarmCoeffs {S_particles : ℕ} (δ c₁ c₂ : ℝ)
    (r₁ r₂ : ℕ → Fin S_particles → ℝ) :
    ParticleSwarm.SwarmCoeffs (Fin S_particles) where
  inertia := fun _ ↦ δ
  cognitive := c₁
  social := c₂
  cogRand := r₁
  socRand := r₂

/-- Definitional unfolding of `epsoSwarmCoeffs`. -/
lemma epsoSwarmCoeffs_def {S_particles : ℕ} (δ c₁ c₂ : ℝ)
    (r₁ r₂ : ℕ → Fin S_particles → ℝ) :
    epsoSwarmCoeffs δ c₁ c₂ r₁ r₂ =
      { inertia := fun _ ↦ δ, cognitive := c₁, social := c₂,
        cogRand := r₁, socRand := r₂ } := by
  rfl

/-- Deterministic least-index maximizer of `fit ∘ P` across `Fin S_particles`
(for `S_particles > 0`), defined via `ParticleSwarm.bestParticleIdx` on `-fit`. -/
def bestMaxParticleIdx {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : Fin S_particles → EuclideanSpace ℝ (Fin 2)) : Fin S_particles :=
  @ParticleSwarm.bestParticleIdx (Fin S_particles) (EuclideanSpace ℝ (Fin 2)) _
    (Fin.pos_iff_nonempty.mp hS) _ (fun x ↦ -fit x) P

/-- Every particle position has fitness at most that of `bestMaxParticleIdx`. -/
theorem fit_le_bestMaxParticleIdx {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : Fin S_particles → EuclideanSpace ℝ (Fin 2)) (i : Fin S_particles) :
    fit (P i) ≤ fit (P (bestMaxParticleIdx hS fit P)) :=
  neg_le_neg_iff.mp
    (@ParticleSwarm.f_bestParticleIdx_le (Fin S_particles) (EuclideanSpace ℝ (Fin 2)) _
      (Fin.pos_iff_nonempty.mp hS) _ (fun x ↦ -fit x) P i)

/-- Single-particle personal-best update maximizing `fit`, defined via `ParticleSwarm.nextPBest`
on `-fit`. -/
def epsoNextPBest (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pNew pBest : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ParticleSwarm.nextPBest (fun x ↦ -fit x) pNew pBest

/-- Personal-best update never decreases fitness relative to the incumbent `pBest`. -/
theorem fit_le_epsoNextPBest_curr (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pNew pBest : EuclideanSpace ℝ (Fin 2)) :
    fit pBest ≤ fit (epsoNextPBest fit pNew pBest) :=
  neg_le_neg_iff.mp (ParticleSwarm.f_nextPBest_le_curr (fun x ↦ -fit x) pNew pBest)

/-- Personal-best update dominates the candidate position `pNew`. -/
theorem fit_le_epsoNextPBest_cand (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pNew pBest : EuclideanSpace ℝ (Fin 2)) :
    fit pNew ≤ fit (epsoNextPBest fit pNew pBest) :=
  neg_le_neg_iff.mp (ParticleSwarm.f_nextPBest_le_cand (fun x ↦ -fit x) pNew pBest)

/-- Swarm-wide global-best update maximizing `fit`, defined via `ParticleSwarm.nextGBest` on
`-fit`. -/
def epsoNextGBest {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (gBest : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  @ParticleSwarm.nextGBest (Fin S_particles) (EuclideanSpace ℝ (Fin 2)) _
    (Fin.pos_iff_nonempty.mp hS) _ (fun x ↦ -fit x) P gBest

/-- Global-best update never decreases fitness relative to the incumbent `gBest`. -/
theorem fit_le_epsoNextGBest_curr {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (gBest : EuclideanSpace ℝ (Fin 2)) :
    fit gBest ≤ fit (epsoNextGBest hS fit P gBest) :=
  neg_le_neg_iff.mp
    (@ParticleSwarm.f_nextGBest_le_curr (Fin S_particles) (EuclideanSpace ℝ (Fin 2)) _
      (Fin.pos_iff_nonempty.mp hS) _ (fun x ↦ -fit x) P gBest)

/-- Global-best update dominates every particle's personal best `P i`. -/
theorem fit_le_epsoNextGBest_pBest {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (gBest : EuclideanSpace ℝ (Fin 2)) (i : Fin S_particles) :
    fit (P i) ≤ fit (epsoNextGBest hS fit P gBest) :=
  neg_le_neg_iff.mp
    (@ParticleSwarm.f_nextGBest_le_pbest (Fin S_particles) (EuclideanSpace ℝ (Fin 2)) _
      (Fin.pos_iff_nonempty.mp hS) _ (fun x ↦ -fit x) P gBest i)

/-- Initial E-PSO swarm state at iteration `t = 0` from initial positions `p₀` and velocities
`v₀`, defined via `ParticleSwarm.swarmInit` on `-fit`. -/
def epsoInit {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p₀ v₀ : Fin S_particles → EuclideanSpace ℝ (Fin 2)) :
    EpsoParticleState S_particles :=
  @ParticleSwarm.swarmInit (Fin S_particles) (EuclideanSpace ℝ (Fin 2)) _
    (Fin.pos_iff_nonempty.mp hS) _ (fun x ↦ -fit x) p₀ v₀

/-- Definitional unfolding of `epsoInit`. -/
lemma epsoInit_def {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p₀ v₀ : Fin S_particles → EuclideanSpace ℝ (Fin 2)) :
    epsoInit hS fit p₀ v₀ =
      { pos := p₀, vel := v₀, pbest := p₀, gbest := p₀ (bestMaxParticleIdx hS fit p₀) } := by
  rfl

/-- Single E-PSO iteration step updating velocities, projected mutated positions,
personal bests, and global best for maximization of `fit`. -/
def epsoStep {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : Fin S_particles → ℝ)
    (ξ : Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (s : EpsoParticleState S_particles) : EpsoParticleState S_particles :=
  let vNext : Fin S_particles → EuclideanSpace ℝ (Fin 2) := fun i ↦
    epsoVelocityUpdate δ c₁ c₂ (r₁ i) (r₂ i) (s.vel i) (s.pos i) (s.pbest i) s.gbest
  let pNext : Fin S_particles → EuclideanSpace ℝ (Fin 2) := fun i ↦
    epsoPositionUpdate proj (s.pos i) (vNext i) (ξ i)
  let pBestNext : Fin S_particles → EuclideanSpace ℝ (Fin 2) := fun i ↦
    epsoNextPBest fit (pNext i) (s.pbest i)
  { pos := pNext
    vel := vNext
    pbest := pBestNext
    gbest := epsoNextGBest hS fit pBestNext s.gbest }

/-- Definitional unfolding of `epsoStep`. -/
lemma epsoStep_def {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : Fin S_particles → ℝ)
    (ξ : Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (s : EpsoParticleState S_particles) :
    epsoStep hS fit proj δ c₁ c₂ r₁ r₂ ξ s =
      let vNext := fun i ↦
        epsoVelocityUpdate δ c₁ c₂ (r₁ i) (r₂ i) (s.vel i) (s.pos i) (s.pbest i) s.gbest
      let pNext := fun i ↦ epsoPositionUpdate proj (s.pos i) (vNext i) (ξ i)
      let pBestNext := fun i ↦ epsoNextPBest fit (pNext i) (s.pbest i)
      { pos := pNext, vel := vNext, pbest := pBestNext,
        gbest := epsoNextGBest hS fit pBestNext s.gbest } := by
  rfl

/-- Multi-particle E-PSO trajectory `t ↦ s_t` initialized at `(p₀, v₀)` via `epsoStep`. -/
def epsoTrajectory {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin S_particles → EuclideanSpace ℝ (Fin 2)) :
    ℕ → EpsoParticleState S_particles
  | 0 => epsoInit hS fit p₀ v₀
  | t + 1 =>
      epsoStep hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) (ξ t)
        (epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ ξ p₀ v₀ t)

/-- Step 0 state of `epsoTrajectory`. -/
@[simp, grind =]
lemma epsoTrajectory_zero {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin S_particles → EuclideanSpace ℝ (Fin 2)) :
    epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ ξ p₀ v₀ 0 = epsoInit hS fit p₀ v₀ := by
  rfl

/-- Step `t + 1` transition of `epsoTrajectory`. -/
@[simp, grind =]
lemma epsoTrajectory_succ {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin S_particles → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ ξ p₀ v₀ (t + 1) =
      epsoStep hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) (ξ t)
        (epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ ξ p₀ v₀ t) := by
  rfl

/-- One-step personal-best fitness non-decrease under `epsoStep`. -/
theorem fit_le_epsoStep_pBest {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : Fin S_particles → ℝ)
    (ξ : Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (s : EpsoParticleState S_particles) (i : Fin S_particles) :
    fit (s.pbest i) ≤ fit ((epsoStep hS fit proj δ c₁ c₂ r₁ r₂ ξ s).pbest i) :=
  fit_le_epsoNextPBest_curr fit _ (s.pbest i)

/-- One-step global-best fitness non-decrease under `epsoStep`. -/
theorem fit_le_epsoStep_gBest {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : Fin S_particles → ℝ)
    (ξ : Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (s : EpsoParticleState S_particles) :
    fit s.gbest ≤ fit ((epsoStep hS fit proj δ c₁ c₂ r₁ r₂ ξ s).gbest) := by
  dsimp only [epsoStep]
  exact fit_le_epsoNextGBest_curr hS fit _ s.gbest

/-- Personal-best fitness is monotone non-decreasing along `epsoTrajectory`. -/
theorem epsoTrajectory_pBest_fitness_mono {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin S_particles → EuclideanSpace ℝ (Fin 2)) (i : Fin S_particles) :
    Monotone fun t ↦ fit ((epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ ξ p₀ v₀ t).pbest i) :=
  monotone_nat_of_le_succ fun t ↦
    fit_le_epsoStep_pBest hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) (ξ t) _ i

/-- Global-best fitness is monotone non-decreasing along `epsoTrajectory` for any mutation
sequence `ξ`. -/
theorem epsoTrajectory_gBest_fitness_mono {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin S_particles → EuclideanSpace ℝ (Fin 2)) :
    Monotone fun t ↦ fit ((epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ ξ p₀ v₀ t).gbest) :=
  monotone_nat_of_le_succ fun t ↦
    fit_le_epsoStep_gBest hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) (ξ t) _

/-- At every iteration `t`, the global-best fitness dominates every particle's personal-best
fitness along `epsoTrajectory`. -/
theorem epsoTrajectory_pBest_fitness_le_gBest {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin S_particles → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (i : Fin S_particles) :
    fit ((epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ ξ p₀ v₀ t).pbest i) ≤
      fit ((epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ ξ p₀ v₀ t).gbest) := by
  cases t with
  | zero => exact fit_le_bestMaxParticleIdx hS fit p₀ i
  | succ t => exact fit_le_epsoNextGBest_pBest hS fit _ _ i

/-- If `fit` is bounded above by `B` across `ℝ²`, the global-best fitness along `epsoTrajectory`
converges to a finite limit as `t → ∞`. -/
theorem epsoTrajectory_gBest_fitness_tendsto {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin S_particles → EuclideanSpace ℝ (Fin 2)) {B : ℝ} (hB : ∀ x, fit x ≤ B) :
    ∃ f_lim, Filter.Tendsto
      (fun t ↦ fit ((epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ ξ p₀ v₀ t).gbest))
      Filter.atTop (nhds f_lim) := by
  refine ⟨_, tendsto_atTop_ciSup
    (epsoTrajectory_gBest_fitness_mono hS fit proj δ c₁ c₂ r₁ r₂ ξ p₀ v₀) ?_⟩
  exact ⟨B, fun y ⟨t, ht⟩ ↦ ht ▸ hB _⟩

/-- Exact velocity equivalence between `epsoStep` and `ParticleSwarm.nextVel`. -/
theorem epsoStep_vel_eq_particleSwarm_nextVel {S_particles : ℕ} (hS : 0 < S_particles)
    (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (s : EpsoParticleState S_particles) (t : ℕ) (i : Fin S_particles) :
    (epsoStep hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) ξ s).vel i =
      ParticleSwarm.nextVel (epsoSwarmCoeffs δ c₁ c₂ r₁ r₂) t s i := by
  rfl

/-- Under zero mutation `ξ = 0`, `epsoStep` position update coincides with
`ParticleSwarm.nextPos`. -/
theorem epsoStep_pos_of_zero_mutation_eq_particleSwarm_nextPos {S_particles : ℕ}
    (hS : 0 < S_particles) (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (s : EpsoParticleState S_particles) (t : ℕ) (i : Fin S_particles) :
    (epsoStep hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) 0 s).pos i =
      ParticleSwarm.nextPos proj (epsoSwarmCoeffs δ c₁ c₂ r₁ r₂) t s i := by
  simp only [epsoStep, Pi.zero_apply, epsoPositionUpdate_zero_mutation, ParticleSwarm.nextPos_def]
  rfl

/-- Under zero mutation `ξ = 0`, the entire multi-particle E-PSO trajectory coincides with
`ParticleSwarm.swarmTrajectory` applied to `-fit`. -/
theorem epsoTrajectory_zero_mutation_eq_swarmTrajectory {S_particles : ℕ}
    (hS : 0 < S_particles) (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (p₀ v₀ : Fin S_particles → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ (fun _ _ ↦ 0) p₀ v₀ t =
      @ParticleSwarm.swarmTrajectory (Fin S_particles) (EuclideanSpace ℝ (Fin 2)) _ _ _
        (Fin.pos_iff_nonempty.mp hS) _
        (fun x ↦ -fit x) proj (epsoSwarmCoeffs δ c₁ c₂ r₁ r₂) p₀ v₀ t := by
  have hne : Nonempty (Fin S_particles) := Fin.pos_iff_nonempty.mp hS
  induction t with
  | zero => rfl
  | succ t ih =>
    let s := epsoTrajectory hS fit proj δ c₁ c₂ r₁ r₂ (fun _ _ ↦ 0) p₀ v₀ t
    have hpos : (epsoStep hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) 0 s).pos =
        ParticleSwarm.nextPos proj (epsoSwarmCoeffs δ c₁ c₂ r₁ r₂) t s :=
      funext fun i ↦ epsoStep_pos_of_zero_mutation_eq_particleSwarm_nextPos
        hS fit proj δ c₁ c₂ r₁ r₂ s t i
    have hpbest : (epsoStep hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) 0 s).pbest =
        fun i ↦ ParticleSwarm.nextPBest (fun x ↦ -fit x)
          (ParticleSwarm.nextPos proj (epsoSwarmCoeffs δ c₁ c₂ r₁ r₂) t s i) (s.pbest i) := by
      funext i
      have hpos_i := congrFun hpos i
      change epsoNextPBest fit ((epsoStep hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) 0 s).pos i)
        (s.pbest i) = _
      rw [hpos_i]
      rfl
    have hgbest : (epsoStep hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) 0 s).gbest =
        @ParticleSwarm.nextGBest (Fin S_particles) (EuclideanSpace ℝ (Fin 2)) _ hne _
          (fun x ↦ -fit x)
          (fun i ↦ ParticleSwarm.nextPBest (fun x ↦ -fit x)
            (ParticleSwarm.nextPos proj (epsoSwarmCoeffs δ c₁ c₂ r₁ r₂) t s i) (s.pbest i))
          s.gbest := by
      change epsoNextGBest hS fit
        (epsoStep hS fit proj δ c₁ c₂ (r₁ t) (r₂ t) 0 s).pbest s.gbest = _
      rw [hpbest]
      rfl
    rw [epsoTrajectory_succ,
      @ParticleSwarm.swarmTrajectory_succ (Fin S_particles) (EuclideanSpace ℝ (Fin 2))
        _ _ _ hne _ (fun x ↦ -fit x) proj (epsoSwarmCoeffs δ c₁ c₂ r₁ r₂) p₀ v₀ t, ← ih]
    exact ParticleSwarm.SwarmState.ext hpos rfl hpbest hgbest

/-! ### 3. Sequential Subarea Selection and Spacing Re-optimization (Algorithm 1) -/

/-- Subset of preset positions in subarea `S_m` separated by at least `D` from every previously
selected element position in `prev`. -/
def spacingFeasibleCandidates (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ) (prev : List (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact S_m.filter fun c ↦ ∀ q ∈ prev, D ≤ dist c q

/-- Membership characterization for `spacingFeasibleCandidates`. -/
@[simp, grind =]
theorem mem_spacingFeasibleCandidates_iff {S_m : Finset (EuclideanSpace ℝ (Fin 2))}
    {D : ℝ} {prev : List (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)} :
    c ∈ spacingFeasibleCandidates S_m D prev ↔ c ∈ S_m ∧ ∀ q ∈ prev, D ≤ dist c q := by
  classical
  simp [spacingFeasibleCandidates]

/-- `spacingFeasibleCandidates S_m D prev` is a subset of `S_m`. -/
theorem spacingFeasibleCandidates_subset (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ) (prev : List (EuclideanSpace ℝ (Fin 2))) :
    spacingFeasibleCandidates S_m D prev ⊆ S_m := by
  intro c hc
  exact (mem_spacingFeasibleCandidates_iff.mp hc).1

/-- Single-element spacing check and re-optimization step (Algorithm 1, lines 12–15): if the
best E-PSO candidate `pCand` belongs to `S_m` and satisfies `D ≤ dist pCand q` for all `q ∈ prev`,
retain `pCand`; otherwise re-optimize `fit` over `spacingFeasibleCandidates S_m D prev` (with
fallback `fallback` if that filtered set is empty). -/
def epsoSelectOrReoptimize (S_m : Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ) (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pCand : EuclideanSpace ℝ (Fin 2))
    (prev : List (EuclideanSpace ℝ (Fin 2)))
    (fallback : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := by
  classical
  let valid := spacingFeasibleCandidates S_m D prev
  exact if hcand : pCand ∈ valid then pCand
    else if hne : valid.Nonempty then
      Classical.choose (Finset.exists_max_image valid fit hne)
    else fallback

/-- Whenever `fallback ∈ S_m`, `epsoSelectOrReoptimize` returns a preset point in `S_m`. -/
theorem epsoSelectOrReoptimize_mem {S_m : Finset (EuclideanSpace ℝ (Fin 2))}
    (D : ℝ) (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pCand : EuclideanSpace ℝ (Fin 2))
    (prev : List (EuclideanSpace ℝ (Fin 2)))
    {fallback : EuclideanSpace ℝ (Fin 2)} (hfb : fallback ∈ S_m) :
    epsoSelectOrReoptimize S_m D fit pCand prev fallback ∈ S_m := by
  classical
  dsimp only [epsoSelectOrReoptimize]
  split_ifs with hcand hne
  · exact (mem_spacingFeasibleCandidates_iff.mp hcand).1
  · exact (mem_spacingFeasibleCandidates_iff.mp
      (Classical.choose_spec (Finset.exists_max_image _ fit hne)).1).1
  · exact hfb

/-- When `pCand` already belongs to `S_m` and satisfies minimum spacing `D` against `prev`,
`epsoSelectOrReoptimize` accepts `pCand` unchanged. -/
theorem epsoSelectOrReoptimize_of_mem_valid {S_m : Finset (EuclideanSpace ℝ (Fin 2))}
    {D : ℝ} (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    {pCand : EuclideanSpace ℝ (Fin 2)} {prev : List (EuclideanSpace ℝ (Fin 2))}
    (hvalid : pCand ∈ spacingFeasibleCandidates S_m D prev)
    (fallback : EuclideanSpace ℝ (Fin 2)) :
    epsoSelectOrReoptimize S_m D fit pCand prev fallback = pCand := by
  classical
  dsimp only [epsoSelectOrReoptimize]
  split_ifs
  rfl

/-- Whenever `spacingFeasibleCandidates S_m D prev` is nonempty, `epsoSelectOrReoptimize` returns
a preset point in `S_m` satisfying `D ≤ dist res q` for every `q ∈ prev`. -/
theorem epsoSelectOrReoptimize_spacing_of_nonempty {S_m : Finset (EuclideanSpace ℝ (Fin 2))}
    {D : ℝ} (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pCand : EuclideanSpace ℝ (Fin 2)) {prev : List (EuclideanSpace ℝ (Fin 2))}
    (hne : (spacingFeasibleCandidates S_m D prev).Nonempty)
    (fallback : EuclideanSpace ℝ (Fin 2)) :
    epsoSelectOrReoptimize S_m D fit pCand prev fallback ∈ S_m ∧
      ∀ q ∈ prev, D ≤ dist (epsoSelectOrReoptimize S_m D fit pCand prev fallback) q := by
  classical
  dsimp only [epsoSelectOrReoptimize]
  split_ifs with hcand
  · exact mem_spacingFeasibleCandidates_iff.mp hcand
  · exact mem_spacingFeasibleCandidates_iff.mp
      (Classical.choose_spec (Finset.exists_max_image _ fit hne)).1

/-- When `pCand` violates subarea membership or minimum spacing against `prev`, and at least one
spacing-compatible preset exists in `S_m`, `epsoSelectOrReoptimize` selects a spacing-compatible
preset maximizing `fit`. -/
theorem epsoSelectOrReoptimize_optimal_of_not_mem {S_m : Finset (EuclideanSpace ℝ (Fin 2))}
    {D : ℝ} (fit : EuclideanSpace ℝ (Fin 2) → ℝ)
    {pCand : EuclideanSpace ℝ (Fin 2)} {prev : List (EuclideanSpace ℝ (Fin 2))}
    (hnot : pCand ∉ spacingFeasibleCandidates S_m D prev)
    (hne : (spacingFeasibleCandidates S_m D prev).Nonempty)
    (fallback : EuclideanSpace ℝ (Fin 2))
    {c : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ S_m) (hsp : ∀ q ∈ prev, D ≤ dist c q) :
    fit c ≤ fit (epsoSelectOrReoptimize S_m D fit pCand prev fallback) := by
  classical
  dsimp only [epsoSelectOrReoptimize]
  split_ifs
  exact (Classical.choose_spec (Finset.exists_max_image _ fit hne)).2 c
    (mem_spacingFeasibleCandidates_iff.mpr ⟨hc, hsp⟩)

/-- Sequential `k`-step partial update implementing Algorithm 1, lines 4–17: starting from
`fallback`, updates coordinates `0, 1, ..., min k M - 1` sequentially with spacing check and
re-optimization against previously selected elements. -/
def epsoSequentialPartial {M : ℕ}
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ)
    (fit : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ)
    (pCand : Fin M → EuclideanSpace ℝ (Fin 2))
    (fallback : Fin M → EuclideanSpace ℝ (Fin 2)) :
    ℕ → (Fin M → EuclideanSpace ℝ (Fin 2))
  | 0 => fallback
  | k + 1 =>
      let curr := epsoSequentialPartial S D fit pCand fallback k
      if hk : k < M then
        let idx : Fin M := ⟨k, hk⟩
        let prev := (List.finRange k).map fun j ↦ curr ⟨j.1, Nat.lt_trans j.isLt hk⟩
        Function.update curr idx
          (epsoSelectOrReoptimize (S idx) D (fit idx) (pCand idx) prev (fallback idx))
      else curr

/-- Unfolding of `epsoSequentialPartial` at step `k + 1` when `k < M`. -/
lemma epsoSequentialPartial_succ_of_lt {M : ℕ}
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ)
    (fit : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ)
    (pCand : Fin M → EuclideanSpace ℝ (Fin 2))
    (fallback : Fin M → EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hk : k < M) :
    epsoSequentialPartial S D fit pCand fallback (k + 1) =
      let curr := epsoSequentialPartial S D fit pCand fallback k
      let idx : Fin M := ⟨k, hk⟩
      let prev := (List.finRange k).map fun j ↦ curr ⟨j.1, Nat.lt_trans j.isLt hk⟩
      Function.update curr idx
        (epsoSelectOrReoptimize (S idx) D (fit idx) (pCand idx) prev (fallback idx)) := by
  dsimp only [epsoSequentialPartial]
  split_ifs
  rfl

/-- Sequential `M`-element FRIS configuration output `𝒫^⋆ = {p_1^⋆, ..., p_M^⋆}` produced by
Algorithm 1 from per-subarea E-PSO candidate positions `pCand` and fallback `fallback`. -/
@[irreducible] def epsoSequentialSelect {M : ℕ}
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ)
    (fit : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ)
    (pCand : Fin M → EuclideanSpace ℝ (Fin 2))
    (fallback : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Fin M → EuclideanSpace ℝ (Fin 2) :=
  epsoSequentialPartial S D fit pCand fallback M

/-- Definitional unfolding of `epsoSequentialSelect`. -/
lemma epsoSequentialSelect_def {M : ℕ}
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ)
    (fit : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ)
    (pCand : Fin M → EuclideanSpace ℝ (Fin 2))
    (fallback : Fin M → EuclideanSpace ℝ (Fin 2)) :
    epsoSequentialSelect S D fit pCand fallback =
      epsoSequentialPartial S D fit pCand fallback M := by
  unfold epsoSequentialSelect
  rfl

private theorem epsoSequentialPartial_invariants {M : ℕ}
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ)
    (fit : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ)
    (pCand : Fin M → EuclideanSpace ℝ (Fin 2))
    (fallback : Fin M → EuclideanSpace ℝ (Fin 2))
    (hnonempty : ∀ (m : Fin M) (prev : List (EuclideanSpace ℝ (Fin 2))),
      (∀ q ∈ prev, ∃ (j : ℕ) (hj : j < m.1), q ∈ S ⟨j, Nat.lt_trans hj m.isLt⟩) →
      (spacingFeasibleCandidates (S m) D prev).Nonempty)
    (k : ℕ) (hk : k ≤ M) :
    (∀ (j : ℕ) (hj : j < k),
      epsoSequentialPartial S D fit pCand fallback k ⟨j, Nat.lt_of_lt_of_le hj hk⟩ ∈
        S ⟨j, Nat.lt_of_lt_of_le hj hk⟩) ∧
    (∀ (j₁ j₂ : ℕ) (hj₁ : j₁ < k) (hj₂ : j₂ < k), j₁ ≠ j₂ →
      D ≤ dist
        (epsoSequentialPartial S D fit pCand fallback k ⟨j₁, Nat.lt_of_lt_of_le hj₁ hk⟩)
        (epsoSequentialPartial S D fit pCand fallback k ⟨j₂, Nat.lt_of_lt_of_le hj₂ hk⟩)) := by
  induction k with
  | zero =>
    exact ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ _ hj₁ _ _ ↦ absurd hj₁ (Nat.not_lt_zero _)⟩
  | succ k ih =>
    have hk' : k ≤ M := Nat.le_of_succ_le hk
    obtain ⟨ih_mem, ih_dist⟩ := ih hk'
    set curr := epsoSequentialPartial S D fit pCand fallback k
    let idx : Fin M := ⟨k, hk⟩
    let prev := (List.finRange k).map fun j ↦ curr ⟨j.1, Nat.lt_trans j.isLt hk⟩
    have hprev_mem : ∀ q ∈ prev,
        ∃ (j : ℕ) (hj : j < k), q ∈ S ⟨j, Nat.lt_trans hj hk⟩ := by
      intro q hq
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      exact ⟨j.1, j.isLt, ih_mem j.1 j.isLt⟩
    have hne_valid : (spacingFeasibleCandidates (S idx) D prev).Nonempty :=
      hnonempty idx prev hprev_mem
    obtain ⟨hnew_mem, hnew_dist⟩ := epsoSelectOrReoptimize_spacing_of_nonempty
      (fit idx) (pCand idx) hne_valid (fallback idx)
    set p_new := epsoSelectOrReoptimize (S idx) D (fit idx) (pCand idx) prev (fallback idx)
    rw [epsoSequentialPartial_succ_of_lt S D fit pCand fallback hk]
    change (∀ (j : ℕ) (hj : j < k + 1),
      Function.update curr idx p_new ⟨j, Nat.lt_of_lt_of_le hj hk⟩ ∈
        S ⟨j, Nat.lt_of_lt_of_le hj hk⟩) ∧
      (∀ (j₁ j₂ : ℕ) (hj₁ : j₁ < k + 1) (hj₂ : j₂ < k + 1), j₁ ≠ j₂ →
        D ≤ dist
          (Function.update curr idx p_new ⟨j₁, Nat.lt_of_lt_of_le hj₁ hk⟩)
          (Function.update curr idx p_new ⟨j₂, Nat.lt_of_lt_of_le hj₂ hk⟩))
    refine ⟨fun j hj ↦ ?_, fun j₁ j₂ hj₁ hj₂ hne ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjk
      · have hne_idx : (⟨j, Nat.lt_of_lt_of_le hj hk⟩ : Fin M) ≠ idx := by
          intro h; have : j = k := congrArg Fin.val h; omega
        rw [Function.update_of_ne hne_idx]
        exact ih_mem j hlt
      · have heq_idx : (⟨j, Nat.lt_of_lt_of_le hj hk⟩ : Fin M) = idx := Fin.ext hjk
        rw [heq_idx, Function.update_self]
        exact hnew_mem
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with hlt₁ | hk₁ <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with hlt₂ | hk₂
      · have hne₁ : (⟨j₁, Nat.lt_of_lt_of_le hj₁ hk⟩ : Fin M) ≠ idx := by
          intro h; have : j₁ = k := congrArg Fin.val h; omega
        have hne₂ : (⟨j₂, Nat.lt_of_lt_of_le hj₂ hk⟩ : Fin M) ≠ idx := by
          intro h; have : j₂ = k := congrArg Fin.val h; omega
        rw [Function.update_of_ne hne₁, Function.update_of_ne hne₂]
        exact ih_dist j₁ j₂ hlt₁ hlt₂ hne
      · have hne₁ : (⟨j₁, Nat.lt_of_lt_of_le hj₁ hk⟩ : Fin M) ≠ idx := by
          intro h; have : j₁ = k := congrArg Fin.val h; omega
        have heq₂ : (⟨j₂, Nat.lt_of_lt_of_le hj₂ hk⟩ : Fin M) = idx := Fin.ext hk₂
        rw [Function.update_of_ne hne₁, heq₂, Function.update_self, dist_comm]
        have hq_mem : curr ⟨j₁, Nat.lt_of_lt_of_le hj₁ hk⟩ ∈ prev :=
          List.mem_map.mpr ⟨⟨j₁, hlt₁⟩, List.mem_finRange _, rfl⟩
        exact hnew_dist _ hq_mem
      · have heq₁ : (⟨j₁, Nat.lt_of_lt_of_le hj₁ hk⟩ : Fin M) = idx := Fin.ext hk₁
        have hne₂ : (⟨j₂, Nat.lt_of_lt_of_le hj₂ hk⟩ : Fin M) ≠ idx := by
          intro h; have : j₂ = k := congrArg Fin.val h; omega
        rw [heq₁, Function.update_self, Function.update_of_ne hne₂]
        have hq_mem : curr ⟨j₂, Nat.lt_of_lt_of_le hj₂ hk⟩ ∈ prev :=
          List.mem_map.mpr ⟨⟨j₂, hlt₂⟩, List.mem_finRange _, rfl⟩
        exact hnew_dist _ hq_mem
      · exact absurd (hk₁.trans hk₂.symm) hne

/-- Whenever `spacingFeasibleCandidates (S m) D prev` is nonempty at every step `m`,
`epsoSequentialSelect` produces a feasible FRIS position configuration
`IsFeasiblePositionConfig S D`. -/
theorem epsoSequentialSelect_isFeasible {M : ℕ}
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ)
    (fit : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ)
    (pCand : Fin M → EuclideanSpace ℝ (Fin 2))
    (fallback : Fin M → EuclideanSpace ℝ (Fin 2))
    (hnonempty : ∀ (m : Fin M) (prev : List (EuclideanSpace ℝ (Fin 2))),
      (∀ q ∈ prev, ∃ (j : ℕ) (hj : j < m.1), q ∈ S ⟨j, Nat.lt_trans hj m.isLt⟩) →
      (spacingFeasibleCandidates (S m) D prev).Nonempty) :
    IsFeasiblePositionConfig S D (epsoSequentialSelect S D fit pCand fallback) := by
  rw [epsoSequentialSelect_def]
  obtain ⟨hmem, hdist⟩ := epsoSequentialPartial_invariants S D fit pCand fallback hnonempty M le_rfl
  exact isFeasiblePositionConfig_iff.mpr ⟨fun m ↦ hmem m.1 m.isLt, fun m₁ m₂ hne ↦
    hdist m₁.1 m₂.1 m₁.isLt m₂.isLt (fun h ↦ hne (Fin.ext h))⟩

private lemma half_ceil_step_le_abs_sub_center {a b q d : ℕ} (hd : d < q) (hne : a ≠ b) :
    (((q + 1) / 2 : ℕ) : ℝ) ≤ |((a * q + d : ℕ) : ℝ) - ((b * q + q / 2 : ℕ) : ℝ)| := by
  have hnat : (q + 1) / 2 ≤ (a * q + d) - (b * q + q / 2) ∨
      (q + 1) / 2 ≤ (b * q + q / 2) - (a * q + d) := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · right
      have hab : a + 1 ≤ b := hlt
      have hmul : (a + 1) * q ≤ b * q := Nat.mul_le_mul_right q hab
      have hstep : a * q + q ≤ b * q := by simpa [Nat.succ_mul] using hmul
      omega
    · exact absurd rfl hne
    · left
      have hba : b + 1 ≤ a := hgt
      have hmul : (b + 1) * q ≤ a * q := Nat.mul_le_mul_right q hba
      have hstep : b * q + q ≤ a * q := by simpa [Nat.succ_mul] using hmul
      omega
  rcases hnat with h1 | h2
  · have hle : (b * q + q / 2) + (q + 1) / 2 ≤ a * q + d := by omega
    have hle' : ((b * q + q / 2 : ℕ) : ℝ) + (((q + 1) / 2 : ℕ) : ℝ) ≤ ((a * q + d : ℕ) : ℝ) := by
      exact_mod_cast hle
    have hcast : (((q + 1) / 2 : ℕ) : ℝ) ≤ ((a * q + d : ℕ) : ℝ) - ((b * q + q / 2 : ℕ) : ℝ) := by
      linarith
    exact hcast.trans (le_abs_self _)
  · have hle : (a * q + d) + (q + 1) / 2 ≤ b * q + q / 2 := by omega
    have hle' : ((a * q + d : ℕ) : ℝ) + (((q + 1) / 2 : ℕ) : ℝ) ≤ ((b * q + q / 2 : ℕ) : ℝ) := by
      exact_mod_cast hle
    have hneg : -(((a * q + d : ℕ) : ℝ) - ((b * q + q / 2 : ℕ) : ℝ)) ≤
        |((a * q + d : ℕ) : ℝ) - ((b * q + q / 2 : ℕ) : ℝ)| := neg_le_abs _
    linarith

/-- Any preset point in subarea `m₁` is separated from the Conventional RIS center of any distinct
subarea `m₂ ≠ m₁` by at least `min (((qh + 1) / 2) * dH) (((qv + 1) / 2) * dV)`. -/
theorem half_subarea_spacing_le_dist_conventionalRisConfig {Mh Mv qh qv : ℕ}
    {dH dV : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    {m₁ m₂ : Fin (Mh * Mv)} (hne : m₁ ≠ m₂)
    {p₁ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ∈ subareaByIndex Mh Mv qh qv dH dV m₁) :
    min ((((qh + 1) / 2 : ℕ) : ℝ) * dH) ((((qv + 1) / 2 : ℕ) : ℝ) * dV) ≤
      dist p₁ (conventionalRisConfig Mh Mv qh qv dH dV m₂) := by
  rw [subareaByIndex_def] at hp₁
  obtain ⟨dr, hdr, dc, hdc, rfl⟩ := mem_subareaBlock_iff.mp hp₁
  rw [conventionalRisConfig_def]
  by_cases hc : (m₁ : ℕ) % Mh = (m₂ : ℕ) % Mh
  · have hr : (m₁ : ℕ) / Mh ≠ (m₂ : ℕ) / Mh := by
      intro hdiv
      apply hne (Fin.ext _)
      rw [← Nat.div_add_mod m₁ Mh, ← Nat.div_add_mod m₂ Mh, hdiv, hc]
    have hstep := half_ceil_step_le_abs_sub_center hdr hr
    have hmul : (((qv + 1) / 2 : ℕ) : ℝ) * dV ≤
        |((((m₁ : ℕ) / Mh * qv + dr : ℕ) : ℝ) -
          (((m₂ : ℕ) / Mh * qv + qv / 2 : ℕ) : ℝ)) * dV| := by
      rw [abs_mul, abs_of_pos hdV]
      exact mul_le_mul_of_nonneg_right hstep hdV.le
    have hdist := abs_sub_vert_le_dist_gridPoint2D dH dV
      ((m₁ : ℕ) / Mh * qv + dr) ((m₁ : ℕ) % Mh * qh + dc)
      ((m₂ : ℕ) / Mh * qv + qv / 2) ((m₂ : ℕ) % Mh * qh + qh / 2)
    exact (min_le_right _ _).trans (hmul.trans hdist)
  · have hstep := half_ceil_step_le_abs_sub_center hdc hc
    have hmul : (((qh + 1) / 2 : ℕ) : ℝ) * dH ≤
        |((((m₁ : ℕ) % Mh * qh + dc : ℕ) : ℝ) -
          (((m₂ : ℕ) % Mh * qh + qh / 2 : ℕ) : ℝ)) * dH| := by
      rw [abs_mul, abs_of_pos hdH]
      exact mul_le_mul_of_nonneg_right hstep hdH.le
    have hdist := abs_sub_horiz_le_dist_gridPoint2D dH dV
      ((m₁ : ℕ) / Mh * qv + dr) ((m₁ : ℕ) % Mh * qh + dc)
      ((m₂ : ℕ) / Mh * qv + qv / 2) ((m₂ : ℕ) % Mh * qh + qh / 2)
    exact (min_le_left _ _).trans (hmul.trans hdist)

private theorem spacingFeasibleCandidates_subareaByIndex_nonempty {Mh Mv qh qv : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((((qh + 1) / 2 : ℕ) : ℝ) * dH) ((((qv + 1) / 2 : ℕ) : ℝ) * dV))
    (m : Fin (Mh * Mv)) (prev : List (EuclideanSpace ℝ (Fin 2)))
    (hprev : ∀ q ∈ prev, ∃ (j : ℕ) (hj : j < m.1),
      q ∈ subareaByIndex Mh Mv qh qv dH dV ⟨j, Nat.lt_trans hj m.isLt⟩) :
    (spacingFeasibleCandidates (subareaByIndex Mh Mv qh qv dH dV m) D prev).Nonempty := by
  refine ⟨conventionalRisConfig Mh Mv qh qv dH dV m,
    mem_spacingFeasibleCandidates_iff.mpr
      ⟨conventionalRisConfig_mem_subareaByIndex hqh hqv dH dV m, fun q hq ↦ ?_⟩⟩
  obtain ⟨j, hjm, hq_mem⟩ := hprev q hq
  have hne : (⟨j, Nat.lt_trans hjm m.isLt⟩ : Fin (Mh * Mv)) ≠ m := by
    intro heq
    have : j = m.1 := congrArg Fin.val heq
    omega
  rw [dist_comm]
  exact hD.trans (half_subarea_spacing_le_dist_conventionalRisConfig hdH hdV hne hq_mem)

/-- Whenever `D ≤ min (((qh + 1) / 2) * dH) (((qv + 1) / 2) * dV)` (in particular whenever
`D ≤ min dH dV`), `epsoSequentialSelect` with `conventionalRisConfig` fallback produces an
unconditionally feasible FRIS position configuration `IsFeasiblePositionConfig` for any candidate
choices `pCand` and fitness functions `fit`. -/
theorem epsoSequentialSelect_subareaGrid_isFeasible {Mh Mv qh qv : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((((qh + 1) / 2 : ℕ) : ℝ) * dH) ((((qv + 1) / 2 : ℕ) : ℝ) * dV))
    (fit : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (pCand : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) :
    IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
      (epsoSequentialSelect (subareaByIndex Mh Mv qh qv dH dV) D fit pCand
        (conventionalRisConfig Mh Mv qh qv dH dV)) :=
  epsoSequentialSelect_isFeasible
    (subareaByIndex Mh Mv qh qv dH dV) D fit pCand
    (conventionalRisConfig Mh Mv qh qv dH dV)
    (spacingFeasibleCandidates_subareaByIndex_nonempty hqh hqv hdH hdV hD)

/-- End-to-end Algorithm 1 position selection combining `T` iterations of inner E-PSO search
`epsoTrajectory` in each subarea `𝒮_m` with `epsoSequentialSelect` and `conventionalRisConfig`
spacing fallback. -/
@[irreducible] def epsoFullAlgorithm {Mh Mv qh qv S_particles : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) (hS : 0 < S_particles)
    (dH dV D : ℝ) (T : ℕ)
    (fit : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin (Mh * Mv) → Fin S_particles → EuclideanSpace ℝ (Fin 2)) :
    Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2) :=
  let S := subareaByIndex Mh Mv qh qv dH dV
  let pCand : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2) := fun m ↦
    (epsoTrajectory hS (fit m)
      (projectToSubarea (S m) (subareaByIndex_nonempty hqh hqv dH dV m))
      δ c₁ c₂ r₁ r₂ ξ (p₀ m) (v₀ m) T).gbest
  epsoSequentialSelect S D fit pCand (conventionalRisConfig Mh Mv qh qv dH dV)

/-- Definitional unfolding of `epsoFullAlgorithm`. -/
lemma epsoFullAlgorithm_def {Mh Mv qh qv S_particles : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) (hS : 0 < S_particles)
    (dH dV D : ℝ) (T : ℕ)
    (fit : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin (Mh * Mv) → Fin S_particles → EuclideanSpace ℝ (Fin 2)) :
    epsoFullAlgorithm hqh hqv hS dH dV D T fit δ c₁ c₂ r₁ r₂ ξ p₀ v₀ =
      let S := subareaByIndex Mh Mv qh qv dH dV
      let pCand : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2) := fun m ↦
        (epsoTrajectory hS (fit m)
          (projectToSubarea (S m) (subareaByIndex_nonempty hqh hqv dH dV m))
          δ c₁ c₂ r₁ r₂ ξ (p₀ m) (v₀ m) T).gbest
      epsoSequentialSelect S D fit pCand (conventionalRisConfig Mh Mv qh qv dH dV) := by
  unfold epsoFullAlgorithm
  rfl

/-- `epsoFullAlgorithm` is unconditionally feasible for Problem (P1) whenever
`D ≤ min (((qh + 1) / 2) * dH) (((qv + 1) / 2) * dV)`. -/
theorem epsoFullAlgorithm_isFeasible {Mh Mv qh qv S_particles : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) (hS : 0 < S_particles)
    {dH dV D : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((((qh + 1) / 2 : ℕ) : ℝ) * dH) ((((qv + 1) / 2 : ℕ) : ℝ) * dV))
    (T : ℕ) (fit : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin (Mh * Mv) → Fin S_particles → EuclideanSpace ℝ (Fin 2)) :
    IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
      (epsoFullAlgorithm hqh hqv hS dH dV D T fit δ c₁ c₂ r₁ r₂ ξ p₀ v₀) := by
  rw [epsoFullAlgorithm_def]
  exact epsoSequentialSelect_subareaGrid_isFeasible hqh hqv hdH hdV hD fit _

/-- Received SNR evaluated at the configuration returned by `epsoFullAlgorithm` is nonnegative
whenever `0 ≤ γ̄`. -/
theorem epsoFullAlgorithm_receivedSNR_nonneg {Mh Mv qh qv S_particles L : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) (hS : 0 < S_particles)
    (dH dV D : ℝ) (T : ℕ)
    (fit : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin (Mh * Mv) → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → Fin (Mh * Mv) → ℂ)
    (φ : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → Fin (Mh * Mv) → ℝ)
    (G : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin (Mh * Mv)) (Fin L) ℂ)
    (w : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → Fin L → ℂ) :
    let P_star := epsoFullAlgorithm hqh hqv hS dH dV D T fit δ c₁ c₂ r₁ r₂ ξ p₀ v₀
    0 ≤ receivedSNR γBar (h P_star) (φ P_star) (G P_star) (w P_star) :=
  receivedSNR_nonneg hγ _ _ _ _

/-- Non-degenerate 2-subarea FRIS witness (`M_h = 2, M_v = 1, q_h = 2, q_v = 2, d_H = d_V = 1,
D = 1`): `epsoSequentialSelect` selects the lower-left preset `(1/2, 1/2)` in subarea `0` and
`(5/2, 1/2)` in subarea `1`, yielding a feasible FRIS configuration strictly distinct from
`conventionalRisConfig 2 1 2 2 1 1`. -/
theorem epsoFullAlgorithm_two_subarea_witness :
    let S := subareaByIndex 2 1 2 2 1 1
    let pCand : Fin (2 * 1) → EuclideanSpace ℝ (Fin 2) := fun m ↦
      gridPoint2D 1 1 0 (((m : ℕ) % 2) * 2)
    let P_star := epsoSequentialSelect S 1 (fun _ x ↦ -(x 0)) pCand
      (conventionalRisConfig 2 1 2 2 1 1)
    IsFeasiblePositionConfig S 1 P_star ∧
      P_star ≠ conventionalRisConfig 2 1 2 2 1 1 := by
  dsimp only
  let S := subareaByIndex 2 1 2 2 1 1
  let pCand : Fin (2 * 1) → EuclideanSpace ℝ (Fin 2) := fun m ↦
    gridPoint2D 1 1 0 (((m : ℕ) % 2) * 2)
  let P_star := epsoSequentialSelect S 1 (fun _ x ↦ -(x 0)) pCand
    (conventionalRisConfig 2 1 2 2 1 1)
  have hfeas : IsFeasiblePositionConfig S 1 P_star := by
    refine epsoSequentialSelect_subareaGrid_isFeasible (by decide) (by decide)
      zero_lt_one zero_lt_one ?_ _ _
    norm_num
  refine ⟨hfeas, fun heq ↦ ?_⟩
  have hpCand0 : pCand ⟨0, by decide⟩ ∈ spacingFeasibleCandidates (S ⟨0, by decide⟩) 1 [] := by
    rw [mem_spacingFeasibleCandidates_iff]
    refine ⟨?_, fun q hq ↦ absurd hq List.not_mem_nil⟩
    dsimp only [S, pCand]
    rw [subareaByIndex_def]
    simpa using
      (gridPoint2D_mem_subareaBlock (qh := 2) (qv := 2) (r₀ := 0) (c₀ := 0)
        (dr := 0) (dc := 0) 1 1 (by decide) (by decide))
  have hP0 : P_star ⟨0, by decide⟩ = gridPoint2D 1 1 0 0 := by
    dsimp only [P_star]
    rw [epsoSequentialSelect_def,
      epsoSequentialPartial_succ_of_lt _ _ _ _ _ (by decide),
      Function.update_of_ne (by decide),
      epsoSequentialPartial_succ_of_lt _ _ _ _ _ (by decide),
      Function.update_self]
    exact epsoSelectOrReoptimize_of_mem_valid _ hpCand0 _
  have h0 : P_star ⟨0, by decide⟩ 0 = conventionalRisConfig 2 1 2 2 1 1 ⟨0, by decide⟩ 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun heq ⟨0, by decide⟩)
  rw [hP0, conventionalRisConfig_def] at h0
  simp at h0

end Papers.arxiv_2511_18663

end
