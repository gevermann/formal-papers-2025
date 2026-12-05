module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mack Dowell Komba Moudoumou, Fulgence Eyi
   Obiang, Octave Moutsinga, "Generalized variational principle for an accelerated pressureless
   gas model", arXiv:2509.07207, https://arxiv.org/abs/2509.07207. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Configurations, Cluster Partitions, and Forward Collision Evolution

Foundational data structures, cluster block functionals, run-merging operators, and forward
collision-stage construction for the discrete accelerated sticky particle model on `ℝ`
(`arXiv:2509.07207`, Section 2).

## Main declarations
- `ParticleConfiguration`, `IsProbabilityConfig`: initial particle positions, velocities,
  positive masses, and constant accelerations.
- `twoParticleCollisionConfig`, `threeParticleCascadeConfig`: concrete probability configurations
  exhibiting single and cascading collisions.
- `ClusterBlock`, `ClusterPartition`, `initialPartition`, `ClusterPartition.blockOf`: contiguous
  ordered partitions of `Fin N` into particle clusters.
- `blockMass`, `blockAccel`, `blockVel`, `blockPos`: conserved cluster mass, acceleration,
  velocity, and center-of-mass position functionals.
- `mergePartition`, `evolutionSteps`, `shockTimes`, `stageLookup`: forward collision-time
  partition evolution and piecewise-constant stage lookup.
-/

@[expose] public section

namespace Papers.arxiv_2509_07207

open MeasureTheory

/-! ### Particle Configurations and Benchmark Examples -/

/-- Initial configuration of `N` sticky particles on `ℝ` with ordered positions and positive
masses. -/
@[ext] structure ParticleConfiguration (N : ℕ) [NeZero N] where
  /-- Initial positions `x_1 < x_2 < ⋯ < x_N`. -/
  pos : Fin N → ℝ
  /-- Initial velocities `v_1, …, v_N`. -/
  vel : Fin N → ℝ
  /-- Positive particle masses `m_1, …, m_N`. -/
  mass : Fin N → ℝ
  /-- Initial constant accelerations `θ_1, …, θ_N`. -/
  accel : Fin N → ℝ
  /-- Strict spatial ordering of initial particle positions. -/
  strictMono_pos : StrictMono pos
  /-- Positivity of every particle mass. -/
  pos_mass : ∀ i, 0 < mass i

/-- Contiguous cluster of particle indices `{left, …, right}` in `Fin N`. -/
@[ext] structure ClusterBlock (N : ℕ) where
  /-- Leftmost particle index in the cluster. -/
  left : Fin N
  /-- Rightmost particle index in the cluster. -/
  right : Fin N
  /-- Ordering invariant `left ≤ right`. -/
  le : left ≤ right
  deriving DecidableEq

/-- Ordered partition of `Fin N` into contiguous cluster blocks covering `0` through `N - 1`. -/
@[ext] structure ClusterPartition (N : ℕ) [NeZero N] where
  /-- Ordered list of contiguous cluster blocks. -/
  blocks : List (ClusterBlock N)
  /-- Nonemptiness of the block list. -/
  nonempty : blocks ≠ []
  /-- Adjacency condition linking consecutive blocks across `Fin N`. -/
  chain_adj : blocks.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val)
  /-- First block begins at particle `0`. -/
  head_left : (blocks.head nonempty).left = ⟨0, NeZero.pos N⟩
  /-- Last block ends at particle `N - 1`. -/
  last_right : (blocks.getLast nonempty).right = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  deriving DecidableEq

end Papers.arxiv_2509_07207

end

public section

namespace Papers.arxiv_2509_07207

open MeasureTheory

/-- Predicate asserting unit total mass `∑ i, cfg.mass i = 1`. -/
def IsProbabilityConfig {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) : Prop :=
  ∑ i, cfg.mass i = 1

/-- Definitional characterization of `IsProbabilityConfig`. -/
theorem IsProbabilityConfig_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    IsProbabilityConfig cfg ↔ ∑ i, cfg.mass i = 1 :=
  Iff.rfl

/-- Two-particle probability configuration colliding at `t = (Real.sqrt 5 - 1) / 2`. -/
noncomputable def twoParticleCollisionConfig : ParticleConfiguration 2 where
  pos := ![0, 1]
  vel := ![1, 0]
  mass := ![1 / 2, 1 / 2]
  accel := ![0, -2]
  strictMono_pos := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num
  pos_mass := fun i ↦ by fin_cases i <;> norm_num

/-- `twoParticleCollisionConfig` position vector. -/
@[simp] theorem twoParticleCollisionConfig_pos :
    twoParticleCollisionConfig.pos = ![0, 1] := by
  unfold twoParticleCollisionConfig; rfl

/-- `twoParticleCollisionConfig` velocity vector. -/
@[simp] theorem twoParticleCollisionConfig_vel :
    twoParticleCollisionConfig.vel = ![1, 0] := by
  unfold twoParticleCollisionConfig; rfl

/-- `twoParticleCollisionConfig` mass vector. -/
@[simp] theorem twoParticleCollisionConfig_mass :
    twoParticleCollisionConfig.mass = ![1 / 2, 1 / 2] := by
  unfold twoParticleCollisionConfig; rfl

/-- `twoParticleCollisionConfig` acceleration vector. -/
@[simp] theorem twoParticleCollisionConfig_accel :
    twoParticleCollisionConfig.accel = ![0, -2] := by
  unfold twoParticleCollisionConfig; rfl

/-- `twoParticleCollisionConfig` has unit total mass. -/
theorem twoParticleCollisionConfig_isProbability :
    IsProbabilityConfig twoParticleCollisionConfig := by
  rw [IsProbabilityConfig_def]
  simp
  norm_num

/-- `twoParticleCollisionConfig` has antitone initial accelerations. -/
theorem twoParticleCollisionConfig_antitone_accel : Antitone twoParticleCollisionConfig.accel :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i; simp

/-- Three-particle probability configuration undergoing two distinct successive collisions. -/
noncomputable def threeParticleCascadeConfig : ParticleConfiguration 3 where
  pos := ![0, 1, 4]
  vel := ![2, 0, -1]
  mass := ![1 / 4, 1 / 4, 1 / 2]
  accel := ![0, -1, -2]
  strictMono_pos := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  pos_mass := fun i ↦ by fin_cases i <;> norm_num

/-- `threeParticleCascadeConfig` position vector. -/
@[simp] theorem threeParticleCascadeConfig_pos :
    threeParticleCascadeConfig.pos = ![0, 1, 4] := by
  unfold threeParticleCascadeConfig; rfl

/-- `threeParticleCascadeConfig` velocity vector. -/
@[simp] theorem threeParticleCascadeConfig_vel :
    threeParticleCascadeConfig.vel = ![2, 0, -1] := by
  unfold threeParticleCascadeConfig; rfl

/-- `threeParticleCascadeConfig` mass vector. -/
@[simp] theorem threeParticleCascadeConfig_mass :
    threeParticleCascadeConfig.mass = ![1 / 4, 1 / 4, 1 / 2] := by
  unfold threeParticleCascadeConfig; rfl

/-- `threeParticleCascadeConfig` acceleration vector. -/
@[simp] theorem threeParticleCascadeConfig_accel :
    threeParticleCascadeConfig.accel = ![0, -1, -2] := by
  unfold threeParticleCascadeConfig; rfl

/-- `threeParticleCascadeConfig` has unit total mass. -/
theorem threeParticleCascadeConfig_isProbability :
    IsProbabilityConfig threeParticleCascadeConfig := by
  rw [IsProbabilityConfig_def]
  simp [Fin.sum_univ_three]
  norm_num

/-- `threeParticleCascadeConfig` has antitone initial accelerations. -/
theorem threeParticleCascadeConfig_antitone_accel : Antitone threeParticleCascadeConfig.accel :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i <;> simp

/-! ### Initial Partition and Chain Algebra -/

/-- Initial singleton cluster partition `{0}, {1}, …, {N - 1}`. -/
def initialPartition (N : ℕ) [NeZero N] : ClusterPartition N where
  blocks := (List.finRange N).map fun i ↦ ⟨i, i, le_rfl⟩
  nonempty := fun h ↦ NeZero.ne N (by simpa using congrArg List.length h)
  chain_adj := by rw [List.isChain_iff_getElem]; intro i _; simp
  head_left := by rw [List.head_eq_getElem_zero]; simp
  last_right := by rw [List.getLast_eq_getElem]; simp

/-- Block list of `initialPartition N`. -/
@[simp] theorem initialPartition_blocks (N : ℕ) [NeZero N] :
    (initialPartition N).blocks = (List.finRange N).map fun i ↦ ⟨i, i, le_rfl⟩ := by
  unfold initialPartition; rfl

/-- Leftmost index of the head of a contiguous chain is at most the rightmost index of its last
element. -/
theorem chain_head_le_getLast {N : ℕ} : ∀ (bs : List (ClusterBlock N)) (hbs : bs ≠ []),
    bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) →
    (bs.head hbs).left ≤ (bs.getLast hbs).right
  | [], hbs, _ => absurd rfl hbs
  | [B], _, _ => B.le
  | B₁ :: B₂ :: rest, _, hchain => by
    rw [List.isChain_cons_cons] at hchain
    have ih := chain_head_le_getLast (B₂ :: rest) (List.cons_ne_nil _ _) hchain.2
    have h1 : B₁.left.val ≤ B₁.right.val := B₁.le
    have h2 : B₁.right.val + 1 = B₂.left.val := hchain.1
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), Fin.le_def] at ih ⊢
    omega

/-- Membership of an index `i : Fin N` in the span of a contiguous chain of cluster blocks. -/
theorem chain_mem_iff {N : ℕ} : ∀ (bs : List (ClusterBlock N)) (hbs : bs ≠ []),
    bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) → ∀ i : Fin N,
      ((bs.head hbs).left ≤ i ∧ i ≤ (bs.getLast hbs).right) ↔ ∃ B ∈ bs, B.left ≤ i ∧ i ≤ B.right
  | [], hbs, _, _ => absurd rfl hbs
  | [_], _, _, _ => by simp
  | B₁ :: B₂ :: rest, _, hchain, i => by
    rw [List.isChain_cons_cons] at hchain
    have ih := chain_mem_iff (B₂ :: rest) (List.cons_ne_nil _ _) hchain.2 i
    have h1 : B₁.left.val ≤ B₁.right.val := B₁.le
    have h3 : B₁.right.val + 1 = B₂.left.val := hchain.1
    have h2 : B₂.left.val ≤ ((B₂ :: rest).getLast (List.cons_ne_nil _ _)).right.val :=
      chain_head_le_getLast (B₂ :: rest) (List.cons_ne_nil _ _) hchain.2
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), List.mem_cons,
      exists_eq_or_imp] at ih ⊢
    rw [← ih]
    simp only [Fin.le_def]
    omega

/-- Distinct blocks in a contiguous chain are disjoint on `Fin N`. -/
theorem chain_disjoint_blocks {N : ℕ} : ∀ (bs : List (ClusterBlock N)),
    bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) → ∀ {B₁ B₂ : ClusterBlock N},
      B₁ ∈ bs → B₂ ∈ bs →
      ∀ i : Fin N, B₁.left ≤ i → i ≤ B₁.right → B₂.left ≤ i → i ≤ B₂.right → B₁ = B₂
  | [], _, _, _, h₁, _, _, _, _, _, _ => by simp at h₁
  | [_], _, _, _, h₁, h₂, _, _, _, _, _ => by simp_all
  | B₁' :: B₂' :: rest, hchain, B₁, B₂, h₁, h₂, i, hi₁l, hi₁r, hi₂l, hi₂r => by
    rw [List.isChain_cons_cons] at hchain
    have htail : ∀ B ∈ B₂' :: rest, B₂'.left ≤ B.left := fun B hB ↦
      ((chain_mem_iff (B₂' :: rest) (List.cons_ne_nil _ _) hchain.2 B.left).mpr
        ⟨B, hB, le_rfl, B.le⟩).1
    have hadj : B₁'.right.val + 1 = B₂'.left.val := hchain.1
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · have := htail B₂ h₂'; simp only [Fin.le_def] at hi₁r hi₂l this; omega
    · have := htail B₁ h₁'; simp only [Fin.le_def] at hi₁l hi₂r this; omega
    · exact chain_disjoint_blocks (B₂' :: rest) hchain.2 h₁' h₂' i hi₁l hi₁r hi₂l hi₂r

/-- Summing a function over each block of a contiguous chain equals summing over the full interval
from the head's left endpoint to the last block's right endpoint. -/
theorem chain_sum_eq {N : ℕ} : ∀ (bs : List (ClusterBlock N)) (hbs : bs ≠ []),
    bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) → ∀ (f : Fin N → ℝ),
      (bs.map fun B ↦ ∑ j ∈ Finset.Icc B.left B.right, f j).sum =
        ∑ j ∈ Finset.Icc (bs.head hbs).left (bs.getLast hbs).right, f j
  | [], hbs, _, _ => absurd rfl hbs
  | [_], _, _, _ => by simp
  | B₁ :: B₂ :: rest, _, hchain, f => by
    rw [List.isChain_cons_cons] at hchain
    have ih := chain_sum_eq (B₂ :: rest) (List.cons_ne_nil _ _) hchain.2 f
    have h1 : B₁.left.val ≤ B₁.right.val := B₁.le
    have h3 : B₁.right.val + 1 = B₂.left.val := hchain.1
    have h2 : B₂.left.val ≤ ((B₂ :: rest).getLast (List.cons_ne_nil _ _)).right.val :=
      chain_head_le_getLast (B₂ :: rest) (List.cons_ne_nil _ _) hchain.2
    simp only [List.map_cons, List.sum_cons, List.head_cons,
      List.getLast_cons (List.cons_ne_nil _ _)] at ih ⊢
    rw [ih, ← Finset.sum_union (Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [Finset.mem_Icc, Fin.le_def] at hj₁ hj₂; omega)]
    congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def]; omega

/-- Summing a function over all blocks of a `ClusterPartition N` equals the total sum over
`Fin N`. -/
theorem partition_sum_eq {N : ℕ} [NeZero N] (P : ClusterPartition N) (f : Fin N → ℝ) :
    (P.blocks.map fun B ↦ ∑ j ∈ Finset.Icc B.left B.right, f j).sum = ∑ j : Fin N, f j := by
  rw [chain_sum_eq P.blocks P.nonempty P.chain_adj f, P.head_left, P.last_right]
  congr 1; ext j; have hj : j.val < N := j.isLt
  simp only [Finset.mem_Icc, Finset.mem_univ, iff_true, Fin.le_def]; omega

/-- Unique cluster block in `P` containing particle `i`. -/
def ClusterPartition.blockOf {N : ℕ} [NeZero N]
    (P : ClusterPartition N) (i : Fin N) : ClusterBlock N :=
  (P.blocks.find? (fun B ↦ decide (B.left ≤ i ∧ i ≤ B.right))).getD (P.blocks.head P.nonempty)

private lemma blockOf_spec {N : ℕ} [NeZero N] (P : ClusterPartition N) (i : Fin N) :
    P.blockOf i ∈ P.blocks ∧ (P.blockOf i).left ≤ i ∧ i ≤ (P.blockOf i).right := by
  unfold ClusterPartition.blockOf
  cases hfind : P.blocks.find? (fun B ↦ decide (B.left ≤ i ∧ i ≤ B.right)) with
  | none =>
    exfalso; have hex : ∃ B ∈ P.blocks, B.left ≤ i ∧ i ≤ B.right := by
      rw [← chain_mem_iff P.blocks P.nonempty P.chain_adj i, P.head_left, P.last_right]
      have hi : i.val < N := i.isLt; simp only [Fin.le_def]; omega
    rcases hex with ⟨B, hB, hle⟩; exact List.find?_eq_none.mp hfind B hB (decide_eq_true hle)
  | some B =>
    exact ⟨List.mem_of_find?_eq_some hfind, of_decide_eq_true
      (List.find?_some (p := fun B : ClusterBlock N ↦ decide (B.left ≤ i ∧ i ≤ B.right)) hfind)⟩

/-- Every particle's assigned block in `P` belongs to `P.blocks`. -/
theorem ClusterPartition.blockOf_mem_blocks {N : ℕ} [NeZero N]
    (P : ClusterPartition N) (i : Fin N) : P.blockOf i ∈ P.blocks := (blockOf_spec P i).1

/-- Every particle `i` lies between the left and right endpoints of `P.blockOf i`. -/
theorem ClusterPartition.mem_blockOf {N : ℕ} [NeZero N] (P : ClusterPartition N) (i : Fin N) :
    (P.blockOf i).left ≤ i ∧ i ≤ (P.blockOf i).right := (blockOf_spec P i).2

/-- Uniqueness of the block in `P` containing `i`. -/
theorem ClusterPartition.eq_blockOf_of_mem {N : ℕ} [NeZero N] (P : ClusterPartition N)
    {B : ClusterBlock N} {i : Fin N} (hB : B ∈ P.blocks) (hl : B.left ≤ i) (hr : i ≤ B.right) :
    B = P.blockOf i :=
  chain_disjoint_blocks P.blocks P.chain_adj hB (P.blockOf_mem_blocks i)
    i hl hr (P.mem_blockOf i).1 (P.mem_blockOf i).2

@[simp] theorem ClusterPartition.blockOf_initial {N : ℕ} [NeZero N] (i : Fin N) :
    (initialPartition N).blockOf i = ⟨i, i, le_rfl⟩ :=
  ((initialPartition N).eq_blockOf_of_mem
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩) le_rfl le_rfl).symm

/-! ### Block Functionals and Algebraic Identities -/

/-- Total mass `∑ j ∈ [B.left, B.right], m_j` of cluster block `B`. -/
def blockMass {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (B : ClusterBlock N) : ℝ :=
  ∑ j ∈ Finset.Icc B.left B.right, cfg.mass j

/-- Definitional unfolding of `blockMass`. -/
theorem blockMass_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (B : ClusterBlock N) :
    blockMass cfg B = ∑ j ∈ Finset.Icc B.left B.right, cfg.mass j := by
  unfold blockMass; rfl

/-- Every cluster block has strictly positive total mass. -/
theorem blockMass_pos {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (B : ClusterBlock N) :
    0 < blockMass cfg B := by
  rw [blockMass_def]
  exact Finset.sum_pos (fun j _ ↦ cfg.pos_mass j) ⟨B.left, Finset.left_mem_Icc.mpr B.le⟩

/-- Effective constant acceleration of cluster block `B` by conservation of force. -/
noncomputable def blockAccel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) : ℝ :=
  (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * cfg.accel j) / blockMass cfg B

/-- Definitional unfolding of `blockAccel`. -/
theorem blockAccel_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (B : ClusterBlock N) :
    blockAccel cfg B =
      (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * cfg.accel j) / blockMass cfg B := by
  unfold blockAccel; rfl

/-- Velocity of cluster block `B` at time `t` by conservation of momentum and force. -/
noncomputable def blockVel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * (cfg.vel j + t * cfg.accel j)) / blockMass cfg B

/-- Definitional unfolding of `blockVel`. -/
theorem blockVel_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) (t : ℝ) :
    blockVel cfg B t =
      (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * (cfg.vel j + t * cfg.accel j)) /
        blockMass cfg B := by
  unfold blockVel; rfl

/-- Center-of-mass position of cluster block `B` at time `t`. -/
noncomputable def blockPos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc B.left B.right,
    cfg.mass j * (cfg.pos j + t * cfg.vel j + (1 / 2 : ℝ) * t ^ 2 * cfg.accel j)) / blockMass cfg B

/-- Definitional unfolding of `blockPos`. -/
theorem blockPos_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) (t : ℝ) :
    blockPos cfg B t =
      (∑ j ∈ Finset.Icc B.left B.right,
        cfg.mass j * (cfg.pos j + t * cfg.vel j + (1 / 2 : ℝ) * t ^ 2 * cfg.accel j)) /
        blockMass cfg B := by
  unfold blockPos; rfl

/-- Initial center-of-mass position of cluster block `B`. -/
noncomputable def blockPos₀ {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) : ℝ :=
  (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * cfg.pos j) / blockMass cfg B

/-- Definitional unfolding of `blockPos₀`. -/
theorem blockPos₀_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) :
    blockPos₀ cfg B =
      (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * cfg.pos j) / blockMass cfg B := by
  unfold blockPos₀; rfl

/-- Initial center-of-mass velocity of cluster block `B`. -/
noncomputable def blockVel₀ {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) : ℝ :=
  (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * cfg.vel j) / blockMass cfg B

/-- Definitional unfolding of `blockVel₀`. -/
theorem blockVel₀_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) :
    blockVel₀ cfg B =
      (∑ j ∈ Finset.Icc B.left B.right, cfg.mass j * cfg.vel j) / blockMass cfg B := by
  unfold blockVel₀; rfl

/-- Linear affine expansion of `blockVel cfg B t` in `t`. -/
theorem blockVel_eq {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (B : ClusterBlock N) (t : ℝ) : blockVel cfg B t = blockVel₀ cfg B + t * blockAccel cfg B := by
  unfold blockVel blockVel₀ blockAccel
  simp_rw [show ∀ j, cfg.mass j * (cfg.vel j + t * cfg.accel j) =
      cfg.mass j * cfg.vel j + t * (cfg.mass j * cfg.accel j) from fun _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]

/-- Quadratic expansion of `blockPos cfg B t` in `t`. -/
theorem blockPos_eq {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (B : ClusterBlock N) (t : ℝ) : blockPos cfg B t =
      blockPos₀ cfg B + t * blockVel₀ cfg B + (1 / 2 : ℝ) * t ^ 2 * blockAccel cfg B := by
  unfold blockPos blockPos₀ blockVel₀ blockAccel
  simp_rw [show ∀ j, cfg.mass j * (cfg.pos j + t * cfg.vel j + (1 / 2 : ℝ) * t ^ 2 * cfg.accel j) =
      cfg.mass j * cfg.pos j + t * (cfg.mass j * cfg.vel j) +
        (1 / 2 : ℝ) * t ^ 2 * (cfg.mass j * cfg.accel j) from fun _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]

/-- Identity expressing `blockPos cfg B t` in terms of `blockVel cfg B t` and `blockAccel cfg B`. -/
theorem blockPos_eq_vel_sub {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (B : ClusterBlock N) (t : ℝ) : blockPos cfg B t =
      blockPos₀ cfg B + t * blockVel cfg B t - (1 / 2 : ℝ) * t ^ 2 * blockAccel cfg B := by
  rw [blockPos_eq, blockVel_eq]
  ring

/-- Continuity of `t ↦ blockPos cfg B t`. -/
theorem continuous_blockPos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) : Continuous (blockPos cfg B) := by
  rw [show blockPos cfg B = fun t ↦ blockPos₀ cfg B + t * blockVel₀ cfg B +
      (1 / 2 : ℝ) * t ^ 2 * blockAccel cfg B from funext (blockPos_eq cfg B)]
  fun_prop

/-- Continuity of `t ↦ blockVel cfg B t`. -/
theorem continuous_blockVel {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B : ClusterBlock N) : Continuous (blockVel cfg B) := by
  rw [show blockVel cfg B = fun t ↦ blockVel₀ cfg B + t * blockAccel cfg B from
    funext (blockVel_eq cfg B)]
  fun_prop

/-- Derivative of `t ↦ blockPos cfg B t` at `t` is `blockVel cfg B t`. -/
theorem hasDerivAt_blockPos {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (B : ClusterBlock N) (t : ℝ) : HasDerivAt (blockPos cfg B) (blockVel cfg B t) t := by
  rw [show blockPos cfg B = fun s ↦ blockPos₀ cfg B + s * blockVel₀ cfg B +
      (1 / 2 : ℝ) * s ^ 2 * blockAccel cfg B from funext (blockPos_eq cfg B),
    blockVel_eq, hasDerivAt_iff_tendsto_slope_zero]
  have heq : (fun k : ℝ ↦ k⁻¹ • ((blockPos₀ cfg B + (t + k) * blockVel₀ cfg B +
      (1 / 2 : ℝ) * (t + k) ^ 2 * blockAccel cfg B) - (blockPos₀ cfg B + t * blockVel₀ cfg B +
      (1 / 2 : ℝ) * t ^ 2 * blockAccel cfg B))) =ᶠ[nhdsWithin 0 {0}ᶜ]
      (fun k : ℝ ↦ blockVel₀ cfg B + t * blockAccel cfg B + (1 / 2 : ℝ) * blockAccel cfg B * k) :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun k hk ↦ by
      have hk0 : k ≠ 0 := hk; rw [smul_eq_mul]; field_simp [hk0]; ring
  simpa using ((by fun_prop : Continuous (fun k : ℝ ↦ blockVel₀ cfg B + t * blockAccel cfg B +
    (1 / 2 : ℝ) * blockAccel cfg B * k)).tendsto 0 |>.mono_left nhdsWithin_le_nhds).congr' heq.symm

@[simp] theorem blockMass_singleton {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (i : Fin N) : blockMass cfg ⟨i, i, le_rfl⟩ = cfg.mass i := by
  unfold blockMass; simp

@[simp] theorem blockPos_singleton {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (i : Fin N) (t : ℝ) : blockPos cfg ⟨i, i, le_rfl⟩ t =
      cfg.pos i + t * cfg.vel i + (1 / 2 : ℝ) * t ^ 2 * cfg.accel i := by
  unfold blockPos blockMass; simp [(cfg.pos_mass i).ne']

@[simp] theorem blockVel_singleton {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (i : Fin N) (t : ℝ) : blockVel cfg ⟨i, i, le_rfl⟩ t = cfg.vel i + t * cfg.accel i := by
  unfold blockVel blockMass; simp [(cfg.pos_mass i).ne']

@[simp] theorem blockAccel_singleton {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (i : Fin N) : blockAccel cfg ⟨i, i, le_rfl⟩ = cfg.accel i := by
  unfold blockAccel blockMass; simp [(cfg.pos_mass i).ne']

/-- If a contiguous chain of sub-blocks all share position `p₀` at time `t`, then their union
block also has position `p₀` at time `t`. -/
theorem blockPos_merged_eq {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (g : List (ClusterBlock N)) (hg : g ≠ [])
    (hchain : g.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val))
    (B : ClusterBlock N) (hl : B.left = (g.head hg).left) (hr : B.right = (g.getLast hg).right)
    (t p₀ : ℝ) (hconst : ∀ b ∈ g, blockPos cfg b t = p₀) : blockPos cfg B t = p₀ := by
  have hpm : ∀ b : ClusterBlock N, blockMass cfg b * blockPos cfg b t =
      ∑ j ∈ Finset.Icc b.left b.right,
        cfg.mass j * (cfg.pos j + t * cfg.vel j + (1 / 2 : ℝ) * t ^ 2 * cfg.accel j) :=
    fun b ↦ mul_div_cancel₀ _ (blockMass_pos cfg b).ne'
  have hm : blockMass cfg B = (g.map (blockMass cfg)).sum := by
    unfold blockMass; rw [hl, hr, ← chain_sum_eq g hg hchain cfg.mass]
  have hn : blockMass cfg B * blockPos cfg B t = (g.map (blockMass cfg)).sum * p₀ := by
    rw [hpm B, hl, hr, ← chain_sum_eq g hg hchain, ← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun b hb ↦ by rw [← hconst b hb, hpm b])
  rw [← hm] at hn
  exact mul_left_cancel₀ (blockMass_pos cfg B).ne' hn

/-! ### Quadratic Collision Roots, Run Grouping, and Forward Evolution -/

/-- Real roots of `a * t ^ 2 + b * t + c = 0` when `(a, b, c) ≠ (0, 0, 0)`. -/
noncomputable def quadraticRoots (a b c : ℝ) : List ℝ :=
  if a = 0 then if b = 0 then [] else [-c / b]
  else let disc := b ^ 2 - 4 * a * c
    if disc < 0 then [] else [(-b - Real.sqrt disc) / (2 * a), (-b + Real.sqrt disc) / (2 * a)]

/-- Definitional unfolding of `quadraticRoots`. -/
theorem quadraticRoots_def (a b c : ℝ) :
    quadraticRoots a b c =
      if a = 0 then if b = 0 then [] else [-c / b]
      else let disc := b ^ 2 - 4 * a * c
        if disc < 0 then []
        else [(-b - Real.sqrt disc) / (2 * a), (-b + Real.sqrt disc) / (2 * a)] := by
  unfold quadraticRoots; rfl

/-- Membership characterization for `quadraticRoots` on nontrivial quadratics. -/
theorem mem_quadraticRoots_iff {a b c : ℝ} (hnonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (t : ℝ) : t ∈ quadraticRoots a b c ↔ a * t ^ 2 + b * t + c = 0 := by
  unfold quadraticRoots; by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]; by_cases hb : b = 0
    · simp only [hb, ↓reduceIte, List.not_mem_nil, zero_mul, zero_add, false_iff]
      exact fun hc ↦ hnonzero ⟨ha, hb, hc⟩
    · simp only [hb, ↓reduceIte, List.mem_singleton, zero_mul, zero_add]
      exact ⟨fun h ↦ by rw [h]; field_simp [hb]; ring, fun h ↦ by field_simp [hb]; linarith⟩
  · simp only [ha, ↓reduceIte]; by_cases hdisc : b ^ 2 - 4 * a * c < 0
    · simp only [hdisc, ↓reduceIte, List.not_mem_nil, false_iff]; intro h
      have hsq : 0 ≤ (2 * a * t + b) ^ 2 := sq_nonneg _; have hid :
          (2 * a * t + b) ^ 2 - (b ^ 2 - 4 * a * c) = 4 * a * (a * t ^ 2 + b * t + c) := by ring
      rw [h, mul_zero] at hid; linarith
    · simp only [hdisc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      set s := Real.sqrt (b ^ 2 - 4 * a * c)
      have hsqrt : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (le_of_not_gt hdisc)
      have hfac : a * t ^ 2 + b * t + c =
          a * (t - (-b - s) / (2 * a)) * (t - (-b + s) / (2 * a)) := by
        field_simp [ha]; linear_combination hsqrt
      rw [hfac, mul_assoc, mul_eq_zero, or_iff_right ha, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Adjacent pairs of a list. -/
@[expose] def adjPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | x :: y :: rest => (x, y) :: adjPairs (y :: rest)

@[simp] theorem adjPairs_nil {α : Type*} : adjPairs ([] : List α) = [] := rfl

@[simp] theorem adjPairs_singleton {α : Type*} (x : α) : adjPairs [x] = [] := rfl

@[simp] theorem adjPairs_cons_cons {α : Type*} (x y : α) (rest : List α) :
    adjPairs (x :: y :: rest) = (x, y) :: adjPairs (y :: rest) := rfl

/-- Characterization of `List.IsChain R` via `adjPairs`. -/
theorem isChain_iff_forall_adjPairs {α : Type*} (R : α → α → Prop) :
    ∀ l : List α, l.IsChain R ↔ ∀ p ∈ adjPairs l, R p.1 p.2
  | [] => by simp
  | [_] => by simp
  | x :: y :: rest => by
    rw [List.isChain_cons_cons, adjPairs_cons_cons, List.forall_mem_cons]
    exact and_congr_right fun _ ↦ isChain_iff_forall_adjPairs R (y :: rest)

/-- Head of a strictly increasing chain is strictly less than every element in its tail. -/
theorem isChain_lt_head {α : Type*} (f : α → ℝ) :
    ∀ (a : α) (l : List α), (a :: l).IsChain (fun u v ↦ f u < f v) → ∀ w ∈ l, f a < f w
  | _, [], _, _, hw => by simp at hw
  | _, b :: rest, hchain, w, hw => by
    rw [List.isChain_cons_cons] at hchain
    exact (List.mem_cons.mp hw).elim (fun h ↦ h ▸ hchain.1)
      (fun hw' ↦ lt_trans hchain.1 (isChain_lt_head f b rest hchain.2 w hw'))

/-- Elements of a strictly ordered chain are uniquely determined by their `f`-values. -/
theorem eq_of_isChain_lt {α : Type*} (f : α → ℝ) :
    ∀ (l : List α), l.IsChain (fun u v ↦ f u < f v) →
      ∀ {u v : α}, u ∈ l → v ∈ l → f u = f v → u = v
  | [], _, _, _, hu, _, _ => by simp at hu
  | [_], _, _, _, hu, hv, _ => by simp_all
  | a :: b :: rest, hchain, u, v, hu, hv, heq => by
    have hlt := isChain_lt_head f a (b :: rest) hchain; rw [List.isChain_cons_cons] at hchain
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · rfl
    · exact absurd heq (ne_of_lt (hlt v hv'))
    · exact absurd heq.symm (ne_of_lt (hlt u hu'))
    · exact eq_of_isChain_lt f (b :: rest) hchain.2 hu' hv' heq

/-- Candidate collision times strictly after `t₀` between blocks `B₁` and `B₂`. -/
noncomputable def pairCollisionTimes {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B₁ B₂ : ClusterBlock N) (t₀ : ℝ) : List ℝ := by
  classical
  exact (quadraticRoots ((1 / 2 : ℝ) * (blockAccel cfg B₂ - blockAccel cfg B₁))
    (blockVel₀ cfg B₂ - blockVel₀ cfg B₁) (blockPos₀ cfg B₂ - blockPos₀ cfg B₁)).filter
    (fun t ↦ decide (t₀ < t))

/-- Definitional unfolding of `pairCollisionTimes`. -/
theorem pairCollisionTimes_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (B₁ B₂ : ClusterBlock N) (t₀ : ℝ) :
    pairCollisionTimes cfg B₁ B₂ t₀ = by
      classical
      exact (quadraticRoots ((1 / 2 : ℝ) * (blockAccel cfg B₂ - blockAccel cfg B₁))
        (blockVel₀ cfg B₂ - blockVel₀ cfg B₁) (blockPos₀ cfg B₂ - blockPos₀ cfg B₁)).filter
        (fun t ↦ decide (t₀ < t)) := by
  unfold pairCollisionTimes; rfl

private lemma mem_pairCollisionTimes_iff {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {B₁ B₂ : ClusterBlock N} {t₀ : ℝ} (hsep : blockPos cfg B₁ t₀ < blockPos cfg B₂ t₀) (t : ℝ) :
    t ∈ pairCollisionTimes cfg B₁ B₂ t₀ ↔ t₀ < t ∧ blockPos cfg B₁ t = blockPos cfg B₂ t := by
  classical
  unfold pairCollisionTimes; set a := (1 / 2 : ℝ) * (blockAccel cfg B₂ - blockAccel cfg B₁)
  set b := blockVel₀ cfg B₂ - blockVel₀ cfg B₁; set c := blockPos₀ cfg B₂ - blockPos₀ cfg B₁
  have hpoly : ∀ s : ℝ, a * s ^ 2 + b * s + c = blockPos cfg B₂ s - blockPos cfg B₁ s := fun s ↦ by
    rw [blockPos_eq cfg B₂ s, blockPos_eq cfg B₁ s]; dsimp [a, b, c]; ring
  have hnonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := fun ⟨ha, hb, hc⟩ ↦ by
    have h0 : a * t₀ ^ 2 + b * t₀ + c = 0 := by rw [ha, hb, hc]; ring
    rw [hpoly t₀] at h0; linarith
  rw [List.mem_filter, decide_eq_true_eq, mem_quadraticRoots_iff hnonzero t, hpoly t, sub_eq_zero,
    eq_comm, and_comm]

/-- Predicate asserting that adjacent blocks in `P` have strictly increasing positions at time
`t`. -/
def StrictlySeparated {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ) : Prop :=
  ∀ p ∈ adjPairs P.blocks, blockPos cfg p.1 t < blockPos cfg p.2 t

/-- Definitional characterization of `StrictlySeparated`. -/
theorem StrictlySeparated_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ) :
    StrictlySeparated cfg P t ↔
      ∀ p ∈ adjPairs P.blocks, blockPos cfg p.1 t < blockPos cfg p.2 t :=
  Iff.rfl

private lemma strictlySeparated_initial {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    StrictlySeparated cfg (initialPartition N) 0 := by
  intro p hp
  refine (isChain_iff_forall_adjPairs (fun b₁ b₂ ↦ blockPos cfg b₁ 0 < blockPos cfg b₂ 0) _).mp
    (List.isChain_iff_getElem.mpr fun i hi ↦ ?_) p hp
  simp only [initialPartition_blocks, List.length_map, List.length_finRange] at hi
  simp only [initialPartition_blocks, List.getElem_map, List.getElem_finRange, blockPos_singleton,
    zero_mul, add_zero, sq, mul_zero]
  exact cfg.strictMono_pos (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))

/-- All candidate collision times strictly after `t₀` across adjacent blocks of `P`. -/
noncomputable def candidateCollisionTimes {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t₀ : ℝ) : List ℝ :=
  (adjPairs P.blocks).flatMap fun p ↦ pairCollisionTimes cfg p.1 p.2 t₀

/-- Definitional unfolding of `candidateCollisionTimes`. -/
theorem candidateCollisionTimes_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t₀ : ℝ) :
    candidateCollisionTimes cfg P t₀ =
      (adjPairs P.blocks).flatMap fun p ↦ pairCollisionTimes cfg p.1 p.2 t₀ := by
  unfold candidateCollisionTimes; rfl

private lemma mem_candidateCollisionTimes_iff {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {P : ClusterPartition N} {t₀ : ℝ} (hsep : StrictlySeparated cfg P t₀) (t : ℝ) :
    t ∈ candidateCollisionTimes cfg P t₀ ↔
      t₀ < t ∧ ∃ p ∈ adjPairs P.blocks, blockPos cfg p.1 t = blockPos cfg p.2 t := by
  unfold candidateCollisionTimes; rw [List.mem_flatMap]
  exact ⟨fun ⟨p, hp, ht⟩ ↦ ⟨((mem_pairCollisionTimes_iff cfg (hsep p hp) t).mp ht).1, p, hp,
      ((mem_pairCollisionTimes_iff cfg (hsep p hp) t).mp ht).2⟩,
    fun ⟨ht₀, p, hp, heq⟩ ↦ ⟨p, hp, (mem_pairCollisionTimes_iff cfg (hsep p hp) t).mpr ⟨ht₀, heq⟩⟩⟩

/-- Earliest collision time strictly after `t₀` among adjacent blocks of `P`. -/
noncomputable def nextCollisionTime {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t₀ : ℝ) : Option ℝ :=
  (candidateCollisionTimes cfg P t₀).min?

/-- Definitional unfolding of `nextCollisionTime`. -/
theorem nextCollisionTime_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t₀ : ℝ) :
    nextCollisionTime cfg P t₀ = (candidateCollisionTimes cfg P t₀).min? := by
  unfold nextCollisionTime; rfl

private lemma ivt_crossing {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {B₁ B₂ : ClusterBlock N} {t₀ t : ℝ} (hlt : t₀ < t)
    (hsep : blockPos cfg B₁ t₀ < blockPos cfg B₂ t₀) (hle : blockPos cfg B₂ t ≤ blockPos cfg B₁ t) :
    ∃ u ∈ Set.Ioc t₀ t, blockPos cfg B₁ u = blockPos cfg B₂ u := by
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' hlt.le
    ((continuous_blockPos cfg B₂).sub (continuous_blockPos cfg B₁)).continuousOn
    ⟨sub_nonpos.mpr hle, le_of_lt (sub_pos.mpr hsep)⟩
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun h ↦ ?_, hu.2⟩, (sub_eq_zero.mp hfu).symm⟩
  have hfu' : blockPos cfg B₂ u - blockPos cfg B₁ u = 0 := hfu; rw [← h] at hfu'; linarith

private lemma strictlySeparated_of_no_collision_on {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {P : ClusterPartition N} {t₀ t : ℝ}
    (hsep : StrictlySeparated cfg P t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ < u → u ≤ t →
      ∀ p ∈ adjPairs P.blocks, blockPos cfg p.1 u ≠ blockPos cfg p.2 u) :
    StrictlySeparated cfg P t := by
  intro p hp; rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hsep p hp
  · by_contra! hle; obtain ⟨u, hu, heq⟩ := ivt_crossing cfg hlt (hsep p hp) hle
    exact hno u hu.1 hu.2 p hp heq

private lemma nextCollisionTime_none_spec {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {P : ClusterPartition N} {t₀ : ℝ} (hsep : StrictlySeparated cfg P t₀)
    (hnone : nextCollisionTime cfg P t₀ = none) : ∀ s ≥ t₀, StrictlySeparated cfg P s := fun s hs ↦
  strictlySeparated_of_no_collision_on cfg hsep hs fun u hu _ p hp heq ↦ by
    have hmem := (mem_candidateCollisionTimes_iff cfg hsep u).mpr ⟨hu, p, hp, heq⟩
    rw [nextCollisionTime_def, List.min?_eq_none_iff] at hnone
    rw [hnone] at hmem; simp at hmem

private lemma nextCollisionTime_some_spec {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {P : ClusterPartition N} {t₀ t₁ : ℝ} (hsep : StrictlySeparated cfg P t₀)
    (hsome : nextCollisionTime cfg P t₀ = some t₁) :
    t₀ < t₁ ∧ (∀ s ∈ Set.Ico t₀ t₁, StrictlySeparated cfg P s) ∧
      (∀ p ∈ adjPairs P.blocks, blockPos cfg p.1 t₁ ≤ blockPos cfg p.2 t₁) ∧
      (∃ p ∈ adjPairs P.blocks, blockPos cfg p.1 t₁ = blockPos cfg p.2 t₁) := by
  rw [nextCollisionTime_def] at hsome
  obtain ⟨hmem₁, hmin₁⟩ := List.min?_eq_some_iff.mp hsome
  obtain ⟨ht₀₁, hex₁⟩ := (mem_candidateCollisionTimes_iff cfg hsep t₁).mp hmem₁
  have hico : ∀ s ∈ Set.Ico t₀ t₁, StrictlySeparated cfg P s := fun s hs ↦
    strictlySeparated_of_no_collision_on cfg hsep hs.1 fun u hu hus p hp heq ↦ by
      linarith [hmin₁ u ((mem_candidateCollisionTimes_iff cfg hsep u).mpr ⟨hu, p, hp, heq⟩), hs.2]
  refine ⟨ht₀₁, hico, fun p hp ↦ ?_, hex₁⟩; by_contra! hgt
  obtain ⟨u, hu, heq⟩ := ivt_crossing cfg ht₀₁ (hsep p hp) hgt.le
  rcases eq_or_lt_of_le hu.2 with rfl | hut₁
  · linarith
  · linarith [heq, hico u ⟨hu.1.le, hut₁⟩ p hp]

private noncomputable def groupRuns {α : Type*} (key : α → ℝ) : List α → List (α × List α)
  | [] => []
  | x :: xs =>
    match groupRuns key xs with
    | [] => [(x, [])]
    | (y, ys) :: gs => by
      classical
      exact if key x = key y then (x, y :: ys) :: gs else (x, []) :: (y, ys) :: gs

private def runList {α : Type*} (r : α × List α) : List α := r.1 :: r.2

private lemma groupRuns_ne_nil {α : Type*} (key : α → ℝ) :
    ∀ xs : List α, xs ≠ [] → groupRuns key xs ≠ []
  | [], h => absurd rfl h
  | _ :: xs, _ => by
    unfold groupRuns; cases groupRuns key xs with
    | nil => exact List.cons_ne_nil _ _
    | cons r₀ _ => rcases r₀ with ⟨y, ys⟩; dsimp only; split_ifs <;> exact List.cons_ne_nil _ _

private lemma groupRuns_flatten {α : Type*} (key : α → ℝ) :
    ∀ xs : List α, ((groupRuns key xs).map runList).flatten = xs
  | [] => rfl
  | _ :: xs => by
    have ih := groupRuns_flatten key xs; unfold groupRuns; cases h : groupRuns key xs with
    | nil => rw [h] at ih; simp only [runList, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil] at ih ⊢; exact congrArg (_ :: ·) ih
    | cons r _ =>
      rcases r with ⟨y, ys⟩; rw [h] at ih; dsimp only; split_ifs
      · simp only [runList, List.map_cons, List.flatten_cons] at ih ⊢; exact congrArg (_ :: ·) ih
      · simp only [runList, List.map_cons, List.flatten_cons, List.cons_append,
          List.nil_append] at ih ⊢; exact congrArg (_ :: ·) ih

private lemma groupRuns_const {α : Type*} (key : α → ℝ) :
    ∀ (xs : List α) {r : α × List α}, r ∈ groupRuns key xs → ∀ z ∈ runList r, key z = key r.1
  | [], _, hr => by simp [groupRuns] at hr
  | _ :: xs, r, hr => by
    unfold groupRuns at hr; cases h : groupRuns key xs with
    | nil => rw [h] at hr; simp only [List.mem_singleton] at hr; subst hr; simp [runList]
    | cons r₀ _ =>
      rcases r₀ with ⟨y, ys⟩; rw [h] at hr; dsimp only at hr
      have hmem : (y, ys) ∈ groupRuns key xs := h ▸ List.mem_cons_self; split_ifs at hr with hxy
      · simp only [List.mem_cons] at hr; rcases hr with rfl | hr'
        · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
          · rfl
          · exact (groupRuns_const key xs hmem z hz').trans hxy.symm
        · exact groupRuns_const key xs (h ▸ List.mem_cons_of_mem _ hr')
      · simp only [List.mem_cons] at hr; rcases hr with rfl | rfl | hr'
        · simp [runList]
        · exact groupRuns_const key xs hmem
        · exact groupRuns_const key xs (h ▸ List.mem_cons_of_mem _ hr')

private lemma groupRuns_adj_ne {α : Type*} (key : α → ℝ) :
    ∀ xs : List α, (groupRuns key xs).IsChain (fun r₁ r₂ ↦ key r₁.1 ≠ key r₂.1)
  | [] => List.IsChain.nil
  | _ :: xs => by
    have ih := groupRuns_adj_ne key xs; unfold groupRuns; cases h : groupRuns key xs with
    | nil => exact List.IsChain.singleton _
    | cons r₀ gs =>
      rcases r₀ with ⟨y, ys⟩; rw [h] at ih; dsimp only; split_ifs with hxy
      · cases gs with
        | nil => exact List.IsChain.singleton _
        | cons _ _ =>
          rw [List.isChain_cons_cons] at ih ⊢; exact ⟨by simpa [hxy] using ih.1, ih.2⟩
      · rw [List.isChain_cons_cons]; exact ⟨hxy, ih⟩

private lemma groupRuns_length_le {α : Type*} (key : α → ℝ) :
    ∀ xs : List α, (groupRuns key xs).length ≤ xs.length
  | [] => le_rfl
  | _ :: xs => by
    have ih := groupRuns_length_le key xs; unfold groupRuns; cases h : groupRuns key xs with
    | nil => simp
    | cons r₀ _ =>
      rcases r₀ with ⟨y, ys⟩; rw [h] at ih; dsimp only; split_ifs <;> simp at ih ⊢ <;> omega

private lemma groupRuns_length_lt_of_eq {α : Type*} (key : α → ℝ) :
    ∀ xs : List α, (∃ p ∈ adjPairs xs, key p.1 = key p.2) → (groupRuns key xs).length < xs.length
  | [], ⟨_, hp, _⟩ => by simp at hp
  | [_], ⟨_, hp, _⟩ => by simp at hp
  | x :: y :: rest, ⟨p, hp, heq⟩ => by
    have hlen := groupRuns_length_le key (y :: rest)
    obtain ⟨y', zs, gs, hgr⟩ : ∃ y' zs gs, groupRuns key (y :: rest) = (y', zs) :: gs := by
      cases h : groupRuns key (y :: rest) with
      | nil => exact absurd h (groupRuns_ne_nil key _ (List.cons_ne_nil _ _))
      | cons r₀ gs => rcases r₀ with ⟨y', zs⟩; exact ⟨y', zs, gs, rfl⟩
    have hy' : y' = y := by
      have hflat := groupRuns_flatten key (y :: rest); rw [hgr] at hflat
      simp only [runList, List.map_cons, List.flatten_cons] at hflat; exact (List.cons.inj hflat).1
    rw [hy'] at hgr; have hlen' : ((y, zs) :: gs).length ≤ (y :: rest).length := hgr ▸ hlen
    unfold groupRuns; rw [hgr]; dsimp only; simp only [adjPairs_cons_cons, List.mem_cons] at hp
    split_ifs with hxy
    · simp at hlen' ⊢; omega
    · rcases hp with rfl | hp'
      · exact absurd heq hxy
      · have ih := groupRuns_length_lt_of_eq key (y :: rest) ⟨p, hp', heq⟩
        rw [hgr] at ih; simp at ih ⊢; omega

private lemma groupRuns_eq_map_singleton {α : Type*} (key : α → ℝ) :
    ∀ xs : List α, (∀ p ∈ adjPairs xs, key p.1 ≠ key p.2) →
      groupRuns key xs = xs.map (fun x ↦ (x, []))
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hne => by
    simp only [adjPairs_cons_cons, List.mem_cons, forall_eq_or_imp] at hne
    have ih := groupRuns_eq_map_singleton key (y :: rest) hne.2
    unfold groupRuns; rw [ih, List.map_cons]; dsimp only; split_ifs with hxy
    · exact absurd hxy hne.1
    · rfl

private lemma isChain_append_cons {α : Type*} {R : α → α → Prop} :
    ∀ (l₁ : List α) (x : α) (l₂ : List α), (l₁ ++ x :: l₂).IsChain R →
      l₁.IsChain R ∧ (x :: l₂).IsChain R ∧ (∀ h : l₁ ≠ [], R (l₁.getLast h) x)
  | [], _, _, h => ⟨List.IsChain.nil, h, fun hne ↦ absurd rfl hne⟩
  | [y], x, _, h => by
    simp only [List.singleton_append, List.isChain_cons_cons] at h
    exact ⟨List.IsChain.singleton y, h.2, fun _ ↦ h.1⟩
  | y :: z :: rest, x, l₂, h => by
    simp only [List.cons_append, List.isChain_cons_cons] at h
    have ih := isChain_append_cons (z :: rest) x l₂ h.2
    refine ⟨List.isChain_cons_cons.mpr ⟨h.1, ih.1⟩, ih.2.1, fun _ ↦ ?_⟩
    simpa [List.getLast_cons (List.cons_ne_nil z rest)] using ih.2.2 (List.cons_ne_nil z rest)

private lemma flatten_isChain_sublists {α : Type*} {R : α → α → Prop} :
    ∀ (gs : List (List α)), (∀ g ∈ gs, g ≠ []) → gs.flatten.IsChain R → (∀ g ∈ gs, g.IsChain R) ∧
        gs.IsChain (fun g₁ g₂ ↦ ∀ (h₁ : g₁ ≠ []) (h₂ : g₂ ≠ []), R (g₁.getLast h₁) (g₂.head h₂))
  | [], _, _ => ⟨fun _ h ↦ by simp at h, List.IsChain.nil⟩
  | [g], _, h => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
    exact ⟨fun g' hg' ↦ by simp_all, List.IsChain.singleton g⟩
  | g₁ :: g₂ :: rest, hne, h => by
    rcases List.exists_cons_of_ne_nil (hne g₂ (List.mem_cons_of_mem g₁ List.mem_cons_self)) with
      ⟨b, bs, rfl⟩
    simp only [List.flatten_cons] at h; have happ := isChain_append_cons g₁ b (bs ++ rest.flatten) h
    have ih := flatten_isChain_sublists ((b :: bs) :: rest)
      (fun g hg ↦ hne g (List.mem_cons_of_mem g₁ hg)) (by simpa using happ.2.1)
    refine ⟨fun g hg ↦ (List.mem_cons.mp hg).elim (fun e ↦ e ▸ happ.1) (ih.1 g),
      List.isChain_cons_cons.mpr ⟨fun h₁ _ ↦ by simpa using happ.2.2 h₁, ih.2⟩⟩

private lemma runList_mem_ne_nil {α : Type*} (rs : List (α × List α)) :
    ∀ g ∈ rs.map runList, g ≠ [] := fun g hg ↦ by
  rcases List.mem_map.mp hg with ⟨r, _, hrg⟩; rw [← hrg]; exact List.cons_ne_nil _ _

private def mergeRunBlock {N : ℕ} (r : ClusterBlock N × List (ClusterBlock N))
    (hchain : (runList r).IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val)) : ClusterBlock N :=
  ⟨r.1.left, ((runList r).getLast (List.cons_ne_nil _ _)).right,
    chain_head_le_getLast (runList r) (List.cons_ne_nil _ _) hchain⟩

private lemma head_map_attach {α β : Type*} (l : List α) (f : {x : α // x ∈ l} → β) (hl : l ≠ []) :
    (l.attach.map f).head (by simp [hl]) = f ⟨l.head hl, List.head_mem hl⟩ := by
  rcases List.exists_cons_of_ne_nil hl with ⟨a, l', rfl⟩; simp

private lemma getLast_map_attach {α β : Type*} (l : List α) (f : {x : α // x ∈ l} → β)
    (hl : l ≠ []) :
    (l.attach.map f).getLast (by simp [hl]) = f ⟨l.getLast hl, List.getLast_mem hl⟩ := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · exact absurd rfl hl
  · simp

private lemma forall₂_map_attach {α β γ : Type*} (l : List α)
    (f : {x : α // x ∈ l} → β) (g : α → γ) (R : β → γ → Prop)
    (h : ∀ (x : α) (hx : x ∈ l), R (f ⟨x, hx⟩) (g x)) :
    List.Forall₂ R (l.attach.map f) (l.map g) := by
  rw [List.forall₂_iff_get]; refine ⟨by simp, fun i hi₁ hi₂ ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_attach]
  exact h _ (List.getElem_mem (by simpa using hi₂))

private lemma isChain_of_forall₂ {α β : Type*} {R : α → β → Prop} {S : β → β → Prop}
    {R' : α → α → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₂.IsChain S →
      (∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₂ → S b₁ b₂ → R' a₁ a₂) → l₁.IsChain R'
  | [], _, _, _, _ => List.IsChain.nil
  | [_], _, _, _, _ => List.IsChain.singleton _
  | _ :: _ :: _, _ :: _ :: _, hfa, hch, himp => by
    rw [List.forall₂_cons] at hfa; obtain ⟨h₁, hfa'⟩ := hfa
    rw [List.forall₂_cons] at hfa'; obtain ⟨h₂, hfa''⟩ := hfa'
    rw [List.isChain_cons_cons] at hch ⊢; exact ⟨himp _ _ _ _ h₁ h₂ hch.1,
      isChain_of_forall₂ (List.forall₂_cons.mpr ⟨h₂, hfa''⟩) hch.2 himp⟩

private lemma groupRuns_cons_cons {α : Type*} (key : α → ℝ) (x : α) (xs : List α)
    {y : α} {ys : List α} {gs : List (α × List α)} (hgr : groupRuns key xs = (y, ys) :: gs) :
    groupRuns key (x :: xs) = by
      classical
      exact if key x = key y then (x, y :: ys) :: gs else (x, []) :: (y, ys) :: gs := by
  unfold groupRuns; rw [hgr]

private lemma groupRuns_head_last {α : Type*} (key : α → ℝ) :
    ∀ (xs : List α) (hxs : xs ≠ []), ∃ hrs : groupRuns key xs ≠ [],
      ((groupRuns key xs).head hrs).1 = xs.head hxs ∧
        (runList ((groupRuns key xs).getLast hrs)).getLast (List.cons_ne_nil _ _) = xs.getLast hxs
  | [], hxs => absurd rfl hxs
  | [x], _ => ⟨List.cons_ne_nil _ _, rfl, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨hrs, hh, hl⟩ := groupRuns_head_last key (y :: rest) (List.cons_ne_nil _ _)
    obtain ⟨r₀, gs, hgr⟩ := List.exists_cons_of_ne_nil hrs; rcases r₀ with ⟨y', ys⟩
    simp only [hgr, List.head_cons] at hh; subst hh
    have hstep := groupRuns_cons_cons key x (y' :: rest) hgr; split_ifs at hstep
    · refine ⟨hstep ▸ List.cons_ne_nil _ _, by simp [hstep], ?_⟩
      cases gs with
      | nil => simp only [hstep, List.getLast_singleton]; simpa [hgr, runList] using hl
      | cons g gs' =>
        simp only [hstep, List.getLast_cons (List.cons_ne_nil _ _)]
        simpa [hgr, List.getLast_cons (List.cons_ne_nil _ _)] using hl
    · refine ⟨hstep ▸ List.cons_ne_nil _ _, by simp [hstep], ?_⟩
      simp only [hstep, List.getLast_cons (List.cons_ne_nil _ _)]
      simpa [hgr, List.getLast_cons (List.cons_ne_nil _ _)] using hl

/-- Merge consecutive runs of `bs` that occupy the same position at time `t`. -/
noncomputable def mergeBlocks {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ)
    (bs : List (ClusterBlock N))
    (hchain : bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val)) : List (ClusterBlock N) :=
  (groupRuns (fun b ↦ blockPos cfg b t) bs).attach.map fun ⟨r, hr⟩ ↦
    mergeRunBlock r ((flatten_isChain_sublists _ (runList_mem_ne_nil _)
      (by rw [groupRuns_flatten]; exact hchain)).1 (runList r) (List.mem_map.mpr ⟨r, hr, rfl⟩))

/-- Coarsen partition `P` at time `t` by merging adjacent clusters that occupy the same position
at time `t`. -/
noncomputable def mergePartition {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ) : ClusterPartition N where
  blocks := mergeBlocks cfg t P.blocks P.chain_adj
  nonempty := fun h ↦ by
    have hlen := congrArg List.length h; dsimp [mergeBlocks] at hlen
    simp only [List.length_map, List.length_attach, List.length_eq_zero_iff] at hlen
    exact groupRuns_ne_nil _ P.blocks P.nonempty hlen
  chain_adj := by
    let rs := groupRuns (fun b ↦ blockPos cfg b t) P.blocks
    have hadj := (flatten_isChain_sublists (rs.map runList) (runList_mem_ne_nil rs)
      (by rw [groupRuns_flatten]; exact P.chain_adj)).2
    have hfa : List.Forall₂
        (fun B g ↦ ∃ h : g ≠ [], B.left = (g.head h).left ∧ B.right = (g.getLast h).right)
        (mergeBlocks cfg t P.blocks P.chain_adj) (rs.map runList) :=
      forall₂_map_attach rs _ runList _ fun r _ ↦ ⟨List.cons_ne_nil _ _, rfl, rfl⟩
    exact isChain_of_forall₂ hfa hadj fun B₁ B₂ g₁ g₂ ⟨h₁, _, hr₁⟩ ⟨h₂, hl₂, _⟩ hadj_g ↦ by
      rw [hr₁, hl₂]; exact hadj_g h₁ h₂
  head_left := by
    obtain ⟨hrs, hh, _⟩ := groupRuns_head_last (fun b ↦ blockPos cfg b t) P.blocks P.nonempty
    dsimp [mergeBlocks]; rw [head_map_attach _ _ hrs]; dsimp only [mergeRunBlock]
    rw [hh]; exact P.head_left
  last_right := by
    obtain ⟨hrs, _, hl⟩ := groupRuns_head_last (fun b ↦ blockPos cfg b t) P.blocks P.nonempty
    dsimp [mergeBlocks]; rw [getLast_map_attach _ _ hrs]; dsimp only [mergeRunBlock]
    rw [hl]; exact P.last_right

/-- Block list of `mergePartition cfg P t`. -/
theorem mergePartition_blocks_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ) :
    (mergePartition cfg P t).blocks = mergeBlocks cfg t P.blocks P.chain_adj := by
  unfold mergePartition; rfl

/-- Predicate asserting that cluster block `B` is the contiguous union of `g`. -/
def IsBlockUnion {N : ℕ} (B : ClusterBlock N) (g : List (ClusterBlock N)) : Prop :=
  g ≠ [] ∧ g.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) ∧
  (∀ h : g ≠ [], (g.head h).left = B.left ∧ (g.getLast h).right = B.right)

/-- Definitional characterization of `IsBlockUnion`. -/
theorem IsBlockUnion_def {N : ℕ} (B : ClusterBlock N) (g : List (ClusterBlock N)) :
    IsBlockUnion B g ↔
      g ≠ [] ∧ g.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) ∧
        (∀ h : g ≠ [], (g.head h).left = B.left ∧ (g.getLast h).right = B.right) :=
  Iff.rfl

private lemma mergePartition_runs_spec {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ) :
    List.Forall₂ (fun B g ↦ IsBlockUnion B g ∧ ∀ b ∈ g, blockPos cfg b t = blockPos cfg B t)
      (mergePartition cfg P t).blocks
      ((groupRuns (fun b ↦ blockPos cfg b t) P.blocks).map runList) := by
  let rs := groupRuns (fun b ↦ blockPos cfg b t) P.blocks; dsimp [mergePartition, mergeBlocks]
  refine forall₂_map_attach rs _ runList _ fun r hr ↦ ?_
  have hchain : (runList r).IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) :=
    (flatten_isChain_sublists (rs.map runList) (runList_mem_ne_nil rs)
      (by rw [groupRuns_flatten]; exact P.chain_adj)).1 (runList r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  let B := mergeRunBlock r hchain
  refine ⟨⟨List.cons_ne_nil _ _, hchain, fun _ ↦ ⟨rfl, rfl⟩⟩, fun b hb ↦ ?_⟩
  exact (blockPos_merged_eq cfg (runList r) (List.cons_ne_nil _ _) hchain B rfl rfl t
    (blockPos cfg b t) fun b' hb' ↦
      (groupRuns_const _ P.blocks hr b' hb').trans (groupRuns_const _ P.blocks hr b hb).symm).symm

/-- Coarsening relation between `P` and `mergePartition cfg P t`. -/
theorem mergePartition_coarsens {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ) :
    ∃ runs : List (List (ClusterBlock N)),
      runs.flatten = P.blocks ∧ List.Forall₂
        (fun B g ↦ IsBlockUnion B g ∧ ∀ b ∈ g, blockPos cfg b t = blockPos cfg B t)
        (mergePartition cfg P t).blocks runs :=
  ⟨(groupRuns (fun b ↦ blockPos cfg b t) P.blocks).map runList,
    groupRuns_flatten _ _, mergePartition_runs_spec cfg P t⟩

private lemma mergePartition_length_lt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ)
    (hex : ∃ p ∈ adjPairs P.blocks, blockPos cfg p.1 t = blockPos cfg p.2 t) :
    (mergePartition cfg P t).blocks.length < P.blocks.length := by
  dsimp [mergePartition, mergeBlocks]; simp only [List.length_map, List.length_attach]
  exact groupRuns_length_lt_of_eq (fun b ↦ blockPos cfg b t) P.blocks hex

private lemma runs_strict_adj {α : Type*} (key : α → ℝ) : ∀ rs : List (α × List α),
    (∀ r ∈ rs, ∀ z ∈ runList r, key z = key r.1) → rs.IsChain (fun r₁ r₂ ↦ key r₁.1 ≠ key r₂.1) →
    (rs.map runList).flatten.IsChain (fun b₁ b₂ ↦ key b₁ ≤ key b₂) →
    (rs.map runList).IsChain (fun g₁ g₂ ↦
      ∀ (h₁ : g₁ ≠ []) (h₂ : g₂ ≠ []), key (g₁.getLast h₁) < key (g₂.head h₂))
  | [], _, _, _ => List.IsChain.nil
  | [_], _, _, _ => List.IsChain.singleton _
  | r₁ :: r₂ :: rest, hconst, hne, hch => by
    have hadj := (flatten_isChain_sublists ((r₁ :: r₂ :: rest).map runList)
      (runList_mem_ne_nil _) hch).2
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons] at hadj ⊢
    rw [List.isChain_cons_cons] at hne
    have hch' : ((r₂ :: rest).map runList).flatten.IsChain (fun b₁ b₂ ↦ key b₁ ≤ key b₂) :=
      (isChain_append_cons (runList r₁) r₂.1 (r₂.2 ++ (rest.map runList).flatten)
        (by simpa [runList] using hch)).2.1
    refine ⟨fun h₁ h₂ ↦ lt_of_le_of_ne (hadj.1 h₁ h₂) ?_, runs_strict_adj key (r₂ :: rest)
        (fun r hr ↦ hconst r (List.mem_cons_of_mem r₁ hr)) hne.2 hch'⟩
    have h1 := hconst r₁ List.mem_cons_self _ (List.getLast_mem h₁)
    have h2 : (runList r₂).head h₂ = r₂.1 := rfl; rw [h1, h2]; exact hne.1

private lemma mergePartition_strictlySeparated {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ)
    (hmono : ∀ p ∈ adjPairs P.blocks, blockPos cfg p.1 t ≤ blockPos cfg p.2 t) :
    StrictlySeparated cfg (mergePartition cfg P t) t := by
  let rs := groupRuns (fun b ↦ blockPos cfg b t) P.blocks
  have hchain_runs : (rs.map runList).flatten.IsChain
      (fun b₁ b₂ ↦ blockPos cfg b₁ t ≤ blockPos cfg b₂ t) := by
    rw [groupRuns_flatten]
    exact (isChain_iff_forall_adjPairs (fun b₁ b₂ ↦ blockPos cfg b₁ t ≤ blockPos cfg b₂ t)
      P.blocks).mpr hmono
  have hlt_runs := runs_strict_adj (fun b ↦ blockPos cfg b t) rs
    (fun r hr z hz ↦ groupRuns_const (fun b ↦ blockPos cfg b t) P.blocks hr z hz)
    (groupRuns_adj_ne (fun b ↦ blockPos cfg b t) P.blocks) hchain_runs
  rw [StrictlySeparated,
    ← isChain_iff_forall_adjPairs (fun b₁ b₂ ↦ blockPos cfg b₁ t < blockPos cfg b₂ t)]
  exact isChain_of_forall₂ (mergePartition_runs_spec cfg P t) hlt_runs
    fun B₁ B₂ g₁ g₂ ⟨⟨h₁, _⟩, hpos₁⟩ ⟨⟨h₂, _⟩, hpos₂⟩ hlt_g ↦ by
      rw [← hpos₁ _ (List.getLast_mem h₁), ← hpos₂ _ (List.head_mem h₂)]; exact hlt_g h₁ h₂

private lemma list_eq_of_forall₂ {α : Type*} (R : α → α → Prop) (h : ∀ a b, R a b → a = b) :
    ∀ {l₁ l₂ : List α}, List.Forall₂ R l₁ l₂ → l₁ = l₂
  | [], [], _ => rfl
  | a :: l₁, b :: l₂, hfa => by
    rw [List.forall₂_cons] at hfa
    exact congrArg₂ List.cons (h a b hfa.1) (list_eq_of_forall₂ R h hfa.2)

/-- Merging a strictly separated partition leaves it unchanged. -/
theorem mergePartition_eq_self {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (P : ClusterPartition N) (t : ℝ)
    (hsep : StrictlySeparated cfg P t) : mergePartition cfg P t = P := by
  ext1
  have hruns := groupRuns_eq_map_singleton (fun b ↦ blockPos cfg b t) P.blocks
    fun p hp ↦ ne_of_lt (hsep p hp)
  have hfa := mergePartition_runs_spec cfg P t
  rw [hruns, List.map_map, List.forall₂_map_right_iff] at hfa
  dsimp only [Function.comp_def, runList] at hfa; exact list_eq_of_forall₂
    (fun B b ↦ IsBlockUnion B [b] ∧ ∀ b' ∈ [b], blockPos cfg b' t = blockPos cfg B t)
    (fun B b h ↦ by
      rcases h.1.2.2 (List.cons_ne_nil b []) with ⟨hl, hr⟩
      simp only [List.head_cons, List.getLast_singleton] at hl hr
      exact ClusterBlock.ext hl.symm hr.symm) hfa

/-- Merging a two-block adjacent chain `[b₁, b₂]` at equal positions produces the single merged
block `[⟨b₁.left, b₂.right, _⟩]`. -/
theorem mergeBlocks_two_eq {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ)
    (b₁ b₂ : ClusterBlock N) (hchain : [b₁, b₂].IsChain (fun x y ↦ x.right.val + 1 = y.left.val))
    (heq : blockPos cfg b₁ t = blockPos cfg b₂ t) : mergeBlocks cfg t [b₁, b₂] hchain =
      [⟨b₁.left, b₂.right, le_trans b₁.le (Fin.le_def.mpr (by
        have h1 : b₁.left.val ≤ b₁.right.val := b₁.le; have h2 : b₂.left.val ≤ b₂.right.val := b₂.le
        rw [List.isChain_cons_cons] at hchain
        have : b₁.right.val + 1 = b₂.left.val := hchain.1; omega))⟩] := by
  have hruns : groupRuns (fun b ↦ blockPos cfg b t) [b₁, b₂] = [(b₁, [b₂])] := by
    have h1 : groupRuns (fun b ↦ blockPos cfg b t) [b₂] = [(b₂, [])] := rfl
    have h2 := groupRuns_cons_cons (fun b ↦ blockPos cfg b t) b₁ [b₂] h1
    by_cases h : blockPos cfg b₁ t = blockPos cfg b₂ t <;> simp_all
  apply List.ext_getElem (by simp [mergeBlocks, hruns])
  intro i hi₁ _; have hi0 : i = 0 := by simp [mergeBlocks, hruns] at hi₁; omega
  subst hi0; apply ClusterBlock.ext <;> simp [mergeBlocks, hruns, mergeRunBlock, runList]

/-- Recursive helper constructing the finite sequence of collision stages from `(t, P)`. -/
noncomputable def evolutionStepsAux {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (P : ClusterPartition N) :
    List (ℝ × ClusterPartition N) :=
  match nextCollisionTime cfg P t with
  | none => [(t, P)]
  | some tNext =>
    let PNext := mergePartition cfg P tNext; if _ : PNext.blocks.length < P.blocks.length then
      (t, P) :: evolutionStepsAux cfg tNext PNext
    else [(t, P)]
termination_by P.blocks.length

/-- Unfolding equation for `evolutionStepsAux`. -/
theorem evolutionStepsAux_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (P : ClusterPartition N) : evolutionStepsAux cfg t P =
      match nextCollisionTime cfg P t with
      | none => [(t, P)]
      | some tNext =>
        let PNext := mergePartition cfg P tNext; if _ : PNext.blocks.length < P.blocks.length then
          (t, P) :: evolutionStepsAux cfg tNext PNext
        else [(t, P)] := by
  conv_lhs => unfold evolutionStepsAux
  dsimp only
  rfl

/-- Validity invariant for a finite sequence of forward collision stages. -/
def ValidEvolutionStages {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (stages : List (ℝ × ClusterPartition N)) : Prop :=
  stages ≠ [] ∧ (∀ p ∈ adjPairs stages, p.1.1 < p.2.1 ∧
    (∀ s ∈ Set.Ico p.1.1 p.2.1, StrictlySeparated cfg p.1.2 s) ∧
    p.2.2 = mergePartition cfg p.1.2 p.2.1) ∧
  (∀ h : stages ≠ [], ∀ s ≥ (stages.getLast h).1, StrictlySeparated cfg (stages.getLast h).2 s)

/-- Definitional characterization of `ValidEvolutionStages`. -/
theorem ValidEvolutionStages_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (stages : List (ℝ × ClusterPartition N)) :
    ValidEvolutionStages cfg stages ↔
      stages ≠ [] ∧ (∀ p ∈ adjPairs stages, p.1.1 < p.2.1 ∧
        (∀ s ∈ Set.Ico p.1.1 p.2.1, StrictlySeparated cfg p.1.2 s) ∧
        p.2.2 = mergePartition cfg p.1.2 p.2.1) ∧
      (∀ h : stages ≠ [], ∀ s ≥ (stages.getLast h).1,
        StrictlySeparated cfg (stages.getLast h).2 s) :=
  Iff.rfl

private lemma evolutionStepsAux_spec {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    ∀ (n : ℕ) (t : ℝ) (P : ClusterPartition N), P.blocks.length = n → StrictlySeparated cfg P t →
      (evolutionStepsAux cfg t P).head? = some (t, P) ∧
        ValidEvolutionStages cfg (evolutionStepsAux cfg t P)
  | n, t, P, hn, hsep => by
    rw [evolutionStepsAux_eq]; cases hnext : nextCollisionTime cfg P t with
    | none =>
      refine ⟨rfl, List.cons_ne_nil _ _, fun p hp ↦ by simp at hp, fun _ s hs ↦ ?_⟩
      simpa using nextCollisionTime_none_spec cfg hsep hnext s hs
    | some tNext =>
      rcases nextCollisionTime_some_spec cfg hsep hnext with ⟨htlt, hico, hle, hex⟩; dsimp only
      have hlen : (mergePartition cfg P tNext).blocks.length < P.blocks.length :=
        mergePartition_length_lt cfg P tNext hex
      split_ifs
      obtain ⟨hhead, hne, hadj, hlast⟩ := evolutionStepsAux_spec cfg
        (mergePartition cfg P tNext).blocks.length tNext (mergePartition cfg P tNext)
        rfl (mergePartition_strictlySeparated cfg P tNext hle)
      rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hcons⟩
      rw [hcons, List.head?_cons, Option.some.injEq] at hhead; subst hhead; rw [hcons] at hadj
      refine ⟨rfl, List.cons_ne_nil _ _, fun p hp ↦ ?_, fun _ s hs ↦ ?_⟩
      · rw [hcons] at hp; rw [adjPairs_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨htlt, hico, rfl⟩
        · exact hadj p hp'
      · have hlast' : ((t, P) :: evolutionStepsAux cfg tNext (mergePartition cfg P tNext)).getLast
            (List.cons_ne_nil _ _) =
            (evolutionStepsAux cfg tNext (mergePartition cfg P tNext)).getLast hne := by
          simp [hcons]
        rw [hlast'] at hs ⊢; exact hlast hne s hs
termination_by n => n
decreasing_by subst hn; exact hlen

/-- Finite sequence of collision stages `(t₀, P₀), (t₁, P₁), …, (t_L, P_L)` starting at
`(0, initialPartition N)`. -/
noncomputable def evolutionSteps {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) : List (ℝ × ClusterPartition N) :=
  evolutionStepsAux cfg 0 (initialPartition N)

/-- Definitional unfolding of `evolutionSteps`. -/
theorem evolutionSteps_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    evolutionSteps cfg = evolutionStepsAux cfg 0 (initialPartition N) := by
  unfold evolutionSteps; rfl

/-- `evolutionSteps cfg` is nonempty. -/
theorem evolutionSteps_ne_nil {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    evolutionSteps cfg ≠ [] :=
  (evolutionStepsAux_spec cfg (initialPartition N).blocks.length 0 (initialPartition N) rfl
    (strictlySeparated_initial cfg)).2.1

/-- `evolutionSteps cfg` satisfies `ValidEvolutionStages`. -/
theorem evolutionSteps_valid {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    ValidEvolutionStages cfg (evolutionSteps cfg) :=
  (evolutionStepsAux_spec cfg (initialPartition N).blocks.length 0 (initialPartition N) rfl
    (strictlySeparated_initial cfg)).2

/-- Head of `evolutionSteps cfg` is `(0, initialPartition N)`. -/
theorem evolutionSteps_head {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    (evolutionSteps cfg).head (evolutionSteps_ne_nil cfg) = (0, initialPartition N) := by
  have h := (evolutionStepsAux_spec cfg (initialPartition N).blocks.length 0 (initialPartition N)
    rfl (strictlySeparated_initial cfg)).1
  rcases List.head?_eq_some_iff.mp (by simpa [evolutionSteps_def] using h) with ⟨tl, hcons⟩
  have hcons' : evolutionSteps cfg = (0, initialPartition N) :: tl := hcons; simp [hcons']

/-- Strictly increasing list of positive collision times `t₁ < t₂ < ⋯ < t_L`. -/
noncomputable def shockTimes {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) : List ℝ :=
  (evolutionSteps cfg).tail.map Prod.fst

/-- Definitional unfolding of `shockTimes`. -/
theorem shockTimes_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    shockTimes cfg = (evolutionSteps cfg).tail.map Prod.fst := by
  unfold shockTimes; rfl

/-- Stage times in a valid evolution sequence are strictly increasing. -/
theorem validStages_map_fst_isChain {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    ∀ stages : List (ℝ × ClusterPartition N),
      (∀ p ∈ adjPairs stages, p.1.1 < p.2.1) → (stages.map Prod.fst).IsChain (· < ·)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, h => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨h (a, b) (by simp),
      validStages_map_fst_isChain cfg (b :: rest) fun q hq ↦ h q (by simp [hq])⟩

/-- Stage times in `evolutionSteps cfg` are strictly increasing. -/
theorem evolutionSteps_map_fst_isChain {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    ((evolutionSteps cfg).map Prod.fst).IsChain (· < ·) :=
  validStages_map_fst_isChain cfg (evolutionSteps cfg) fun p hp ↦
    ((evolutionSteps_valid cfg).2.1 p hp).1

/-- Every shock time in `shockTimes cfg` is strictly positive. -/
theorem shockTimes_pos {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    ∀ s ∈ shockTimes cfg, 0 < s := by
  intro s hs; have hchain := evolutionSteps_map_fst_isChain cfg
  rcases List.exists_cons_of_ne_nil (evolutionSteps_ne_nil cfg) with ⟨hd, tl, heq⟩
  have hhd : hd = (0, initialPartition N) := by simpa [heq] using evolutionSteps_head cfg
  rw [heq, hhd, List.map_cons] at hchain
  exact isChain_lt_head id 0 (tl.map Prod.fst) hchain s
    (by simpa [shockTimes_def, heq] using hs)

/-- The list `shockTimes cfg` is strictly increasing. -/
theorem shockTimes_strictMono {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    (shockTimes cfg).IsChain (· < ·) := by
  have hchain := evolutionSteps_map_fst_isChain cfg
  rcases List.exists_cons_of_ne_nil (evolutionSteps_ne_nil cfg) with ⟨hd, tl, heq⟩
  simp only [shockTimes_def, heq, List.tail_cons]; rw [heq, List.map_cons] at hchain
  exact List.IsChain.tail hchain

/-- Piecewise-constant stage lookup along a nonempty list of `(time, partition)` pairs. -/
noncomputable def stageLookup {N : ℕ} [NeZero N] (rel : ℝ → ℝ → Prop) :
    (stages : List (ℝ × ClusterPartition N)) → stages ≠ [] → ℝ → ClusterPartition N
  | [(_, P)], _, _ => P
  | (_, P) :: (t₂, P₂) :: rest, _, t => by
    classical
    exact if rel t t₂ then P else stageLookup rel ((t₂, P₂) :: rest) (List.cons_ne_nil _ _) t

/-- Evaluation of `stageLookup` on a singleton stage list. -/
@[simp] theorem stageLookup_singleton {N : ℕ} [NeZero N] (rel : ℝ → ℝ → Prop)
    (t₁ : ℝ) (P₁ : ClusterPartition N) (h : [(t₁, P₁)] ≠ []) (t : ℝ) :
    stageLookup rel [(t₁, P₁)] h t = P₁ := by
  unfold stageLookup; rfl

/-- Evaluation of `stageLookup` on a multi-stage list. -/
theorem stageLookup_cons_cons {N : ℕ} [NeZero N] (rel : ℝ → ℝ → Prop)
    (t₁ t₂ : ℝ) (P₁ P₂ : ClusterPartition N) (rest : List (ℝ × ClusterPartition N))
    (h : ((t₁, P₁) :: (t₂, P₂) :: rest) ≠ []) (t : ℝ) :
    stageLookup rel ((t₁, P₁) :: (t₂, P₂) :: rest) h t = by
      classical
      exact if rel t t₂ then P₁
        else stageLookup rel ((t₂, P₂) :: rest) (List.cons_ne_nil _ _) t := by
  split_ifs with hrel
  · rw [stageLookup]; simp [hrel]
  · rw [stageLookup]; simp [hrel]

/-- Proof-irrelevance congruence for `stageLookup`. -/
theorem stageLookup_congr {N : ℕ} [NeZero N] (rel : ℝ → ℝ → Prop)
    {s₁ s₂ : List (ℝ × ClusterPartition N)} (hs : s₁ = s₂) (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) (t : ℝ) :
    stageLookup rel s₁ h₁ t = stageLookup rel s₂ h₂ t := by
  subst hs; cases s₁ with | nil => exact absurd rfl h₁ | cons _ l => cases l <;> rfl

/-- For `t ≤ 0` (or `t < 0` with `<`), `stageLookup` returns `initialPartition N`. -/
theorem stageLookup_nonpos {N : ℕ} [NeZero N] (rel : ℝ → ℝ → Prop)
    {t : ℝ} (hrel : ∀ x : ℝ, 0 < x → rel t x) (cfg : ParticleConfiguration N) :
    stageLookup rel (evolutionSteps cfg) (evolutionSteps_ne_nil cfg) t = initialPartition N := by
  rcases List.exists_cons_of_ne_nil (evolutionSteps_ne_nil cfg) with ⟨hd, tl, heq⟩
  have hhd : hd = (0, initialPartition N) := by simpa [heq] using evolutionSteps_head cfg
  subst hhd; cases tl with
  | nil => rw [stageLookup_congr rel heq _ (List.cons_ne_nil _ _)]; rfl
  | cons s₂ _ =>
    have hs₂ : 0 < s₂.1 := shockTimes_pos cfg s₂.1 (by simp [shockTimes_def, heq])
    rw [stageLookup_congr rel heq _ (List.cons_ne_nil _ _), stageLookup]; split_ifs with h
    · rfl
    · exact absurd (hrel s₂.1 hs₂) h

/-- Tail of a valid evolution sequence is valid. -/
theorem validStages_tail {N : ℕ} [NeZero N] {cfg : ParticleConfiguration N}
    {s : ℝ × ClusterPartition N} {rest : List (ℝ × ClusterPartition N)}
    (hvalid : ValidEvolutionStages cfg (s :: rest)) (hne : rest ≠ []) :
    ValidEvolutionStages cfg rest := by
  rcases List.exists_cons_of_ne_nil hne with ⟨a, l, rfl⟩
  exact ⟨List.cons_ne_nil _ _, fun p hp ↦ hvalid.2.1 p (List.mem_cons_of_mem _ hp),
    fun _ u hu ↦ hvalid.2.2 (List.cons_ne_nil s (a :: l)) u hu⟩

/-- Strict separation holds at `t` for `stageLookup (· < ·)` whenever `t ≥ (stages.head hne).1`. -/
theorem strictlySeparated_stageLookup_lt {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    ∀ (stages : List (ℝ × ClusterPartition N)) (hne : stages ≠ []),
      ValidEvolutionStages cfg stages → ∀ t : ℝ, (stages.head hne).1 ≤ t →
        StrictlySeparated cfg (stageLookup (· < ·) stages hne t) t
  | [], hne, _, _, _ => absurd rfl hne
  | [(_, _)], _, hvalid, t, ht => hvalid.2.2 (List.cons_ne_nil _ _) t ht
  | (t₁, P₁) :: (t₂, P₂) :: rest, _, hvalid, t, ht => by
    simp only [stageLookup]; have hadj₁ := hvalid.2.1 ((t₁, P₁), (t₂, P₂)) (by simp)
    split_ifs with hlt
    · exact hadj₁.2.1 t ⟨ht, hlt⟩
    · exact strictlySeparated_stageLookup_lt cfg ((t₂, P₂) :: rest) (List.cons_ne_nil _ _)
        (validStages_tail hvalid (List.cons_ne_nil _ _)) t (le_of_not_gt hlt)

/-- Away from shock times, left-limit stage lookup agrees with active stage lookup. -/
theorem stageLookup_le_eq_lt_of_not_mem {N : ℕ} [NeZero N] :
    ∀ (stages : List (ℝ × ClusterPartition N)) (hne : stages ≠ []) (t : ℝ),
      t ∉ stages.tail.map Prod.fst →
      stageLookup (· ≤ ·) stages hne t = stageLookup (· < ·) stages hne t
  | [], hne, _, _ => absurd rfl hne
  | [(_, _)], _, _, _ => rfl
  | (_, P) :: (t₂, P₂) :: rest, _, t, ht => by
    simp only [List.tail_cons, List.map_cons, List.mem_cons, not_or] at ht; simp only [stageLookup]
    by_cases h₁ : t ≤ t₂ <;> by_cases h₂ : t < t₂ <;> simp only [h₁, h₂, ↓reduceIte]
    · exact absurd (lt_of_le_of_ne h₁ (fun h ↦ ht.1 h)) h₂
    · linarith
    · exact stageLookup_le_eq_lt_of_not_mem ((t₂, P₂) :: rest) (List.cons_ne_nil _ _) t ht.2

/-- At a shock time `t`, the active stage is `mergePartition` of the left-limit stage. -/
theorem stageLookup_lt_eq_merge_le_of_mem {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    ∀ (stages : List (ℝ × ClusterPartition N)) (hne : stages ≠ []),
      ValidEvolutionStages cfg stages → ∀ t ∈ stages.tail.map Prod.fst,
        stageLookup (· < ·) stages hne t = mergePartition cfg (stageLookup (· ≤ ·) stages hne t) t
  | [], hne, _, _, _ => absurd rfl hne
  | [(_, _)], _, _, _, ht => by simp at ht
  | (t₁, P₁) :: (t₂, P₂) :: rest, _, hvalid, t, ht => by
    have hadj₁ := hvalid.2.1 ((t₁, P₁), (t₂, P₂)) (by simp)
    simp only [List.tail_cons, List.map_cons, List.mem_cons] at ht; rcases ht with rfl | ht'
    · dsimp at hadj₁; simp only [stageLookup, lt_self_iff_false, ↓reduceIte, le_refl, hadj₁.2.2]
      cases rest with
      | nil => simp [stageLookup]
      | cons s₃ _ => simp [stageLookup, (hvalid.2.1 ((t, P₂), s₃) (by simp)).1]
    · have hvalid_tail := validStages_tail hvalid (List.cons_ne_nil _ _)
      have hchain := validStages_map_fst_isChain cfg ((t₂, P₂) :: rest)
        fun p hp ↦ (hvalid_tail.2.1 p hp).1
      have ht_gt : t₂ < t :=
        isChain_lt_head id t₂ (rest.map Prod.fst) (by simpa using hchain) t ht'
      simp only [stageLookup, not_lt.mpr ht_gt.le, ↓reduceIte, not_le.mpr ht_gt]
      exact stageLookup_lt_eq_merge_le_of_mem cfg ((t₂, P₂) :: rest)
        (List.cons_ne_nil _ _) hvalid_tail t ht'

/-- On any half-open interval `[a, b)` containing no shock times in `(a, b)`, `stageLookup (· < ·)`
is constant. -/
theorem stageLookup_lt_const_on_shockFree {N : ℕ} [NeZero N] :
    ∀ (stages : List (ℝ × ClusterPartition N)) (hne : stages ≠ []) (a b : ℝ),
      (∀ s ∈ stages.tail.map Prod.fst, ¬ (a < s ∧ s < b)) →
      ∀ t ∈ Set.Ico a b, stageLookup (· < ·) stages hne t = stageLookup (· < ·) stages hne a
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [(_, _)], _, _, _, _, _, _ => rfl
  | (_, P) :: (t₂, P₂) :: rest, _, a, b, hshock, t, ht => by
    simp only [List.tail_cons, List.map_cons, List.mem_cons, forall_eq_or_imp] at hshock
    simp only [stageLookup]
    by_cases h₁ : t < t₂ <;> by_cases h₂ : a < t₂ <;> simp only [h₁, h₂, ↓reduceIte]
    · linarith [ht.1]
    · exact absurd ⟨h₂, lt_of_le_of_lt (not_lt.mp h₁) ht.2⟩ hshock.1
    · exact stageLookup_lt_const_on_shockFree ((t₂, P₂) :: rest) (List.cons_ne_nil _ _)
        a b hshock.2 t ht

/-- On a shock-free interval `(p, q)` with `p < q`, `stageLookup (· ≤ ·)` at `q` equals
`stageLookup (· < ·)` at `p`. -/
theorem stageLookup_le_eq_lt_on_shockFree {N : ℕ} [NeZero N] :
    ∀ (stages : List (ℝ × ClusterPartition N)) (hne : stages ≠ []) {p q : ℝ},
      p < q → (∀ s ∈ stages.tail.map Prod.fst, ¬ (p < s ∧ s < q)) →
      stageLookup (· ≤ ·) stages hne q = stageLookup (· < ·) stages hne p
  | [], hne, _, _, _, _ => absurd rfl hne
  | [(_, _)], _, _, _, _, _ => rfl
  | (_, P) :: (t₂, P₂) :: rest, _, p, q, hpq, hshock => by
    simp only [List.tail_cons, List.map_cons, List.mem_cons, forall_eq_or_imp] at hshock
    simp only [stageLookup]
    by_cases h₁ : q ≤ t₂ <;> by_cases h₂ : p < t₂ <;> simp only [h₁, h₂, ↓reduceIte]
    · linarith
    · exact absurd ⟨h₂, lt_of_not_ge h₁⟩ hshock.1
    · exact stageLookup_le_eq_lt_on_shockFree ((t₂, P₂) :: rest) (List.cons_ne_nil _ _) hpq hshock.2

/-- Local right-constancy of `stageLookup (· < ·)`. -/
theorem exists_pos_stageLookup_const_right {N : ℕ} [NeZero N] :
    ∀ (stages : List (ℝ × ClusterPartition N)) (hne : stages ≠ []) (t : ℝ),
      ∃ ε > 0, ∀ s ∈ Set.Ico t (t + ε),
        stageLookup (· < ·) stages hne s = stageLookup (· < ·) stages hne t
  | [], hne, _ => absurd rfl hne
  | [(_, _)], _, _ => ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩
  | (_, P) :: (t₂, P₂) :: rest, _, t => by
    simp only [stageLookup]; by_cases ht : t < t₂
    · exact ⟨t₂ - t, sub_pos.mpr ht, fun s hs ↦ by simp [show s < t₂ by linarith [hs.2], ht]⟩
    · obtain ⟨ε, hε, ih⟩ :=
        exists_pos_stageLookup_const_right ((t₂, P₂) :: rest) (List.cons_ne_nil _ _) t
      exact ⟨ε, hε, fun s hs ↦ by simp [not_lt.mpr (le_trans (not_lt.mp ht) hs.1), ht, ih s hs]⟩

/-- Local left-constancy of `stageLookup (· < ·)` on `(t - δ, t)` with value
`stageLookup (· ≤ ·) t`. -/
theorem exists_pos_stageLookup_const_left {N : ℕ} [NeZero N] :
    ∀ (stages : List (ℝ × ClusterPartition N)) (hne : stages ≠ []) (t : ℝ),
      ∃ δ > 0, ∀ s ∈ Set.Ioo (t - δ) t,
        stageLookup (· < ·) stages hne s = stageLookup (· ≤ ·) stages hne t
  | [], hne, _ => absurd rfl hne
  | [(_, _)], _, _ => ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩
  | (_, P) :: (t₂, P₂) :: rest, _, t => by
    simp only [stageLookup]; by_cases ht : t ≤ t₂
    · exact ⟨1, zero_lt_one, fun s hs ↦ by simp [lt_of_lt_of_le hs.2 ht, ht]⟩
    · obtain ⟨δ, hδ, ih⟩ :=
        exists_pos_stageLookup_const_left ((t₂, P₂) :: rest) (List.cons_ne_nil _ _) t
      refine ⟨min δ (t - t₂), lt_min hδ (sub_pos.mpr (lt_of_not_ge ht)), fun s hs ↦ ?_⟩
      have hs₂ : ¬ s < t₂ := not_lt.mpr (by linarith [hs.1, min_le_right δ (t - t₂)])
      simp [hs₂, ht, ih s ⟨by linarith [hs.1, min_le_left δ (t - t₂)], hs.2⟩]

end Papers.arxiv_2509_07207
