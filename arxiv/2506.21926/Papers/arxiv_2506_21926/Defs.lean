module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia Tkachenko, Haitao Wang,
   "Computing Maximum Cliques in Unit Disk Graphs", arXiv:2506.21926,
   https://arxiv.org/abs/2506.21926. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit Disk Graphs, Cliques, Cobipartite Subgraphs, and Algorithmic Interfaces

Core definitions and basic API for the formalization of Anastasiia Tkachenko and Haitao Wang,
*"Computing Maximum Cliques in Unit Disk Graphs"* (`arXiv:2506.21926`, Sections 1--2).

## Main definitions

* `xCoord`, `yCoord`: Cartesian coordinates of planar points in `EuclideanSpace ℝ (Fin 2)`.
* `unitDisk`: closed unit disk `Metric.closedBall p 1` centered at `p`.
* `planarUnitDiskGraph`, `unitDiskGraph`: the unit-disk graph $G(P)$ on a finite planar point set
  $P \subset \mathbb{R}^2$, with edges between distinct points at Euclidean distance at most $1$.
* `IsUDGClique`, `IsMaxUDGClique`, `maxCliqueNum`: cliques, maximum cliques, and maximum clique
  size $K = \omega(G(P))$.
* `IsCobipartite`: cobipartite unit-disk graphs, characterized by partitioning into two cliques.
* `UnitDiskMaxCliqueSolver`, `DynamicCobipartiteDS`: timed algorithmic interfaces built on
  `Cslib.Algorithms.Lean.TimeM` for black-box unit-disk maximum-clique subroutines and dynamic
  cobipartite unit-disk maximum-clique data structures.
* `HasExpLittleOBound`, `HasNLogNUpdateBound`: explicit asymptotic cost bounds for subroutines.

## Main results

* `isUDGClique_iff_isClique`, `isUDGClique_iff_induce`: equivalence with Mathlib's
  `SimpleGraph.IsClique`.
* `exists_isMaxUDGClique`, `IsMaxUDGClique.card_eq_maxCliqueNum`: existence and clique-number
  characterization of maximum cliques.
* `isCobipartite_iff_exists_clique_partition`: cobipartiteness equals partitionability into two
  cliques.
-/

public section

namespace Papers.arxiv_2506_21926

open Cslib.Algorithms.Lean

/-! ### Planar coordinates and unit disks -/

/-- The $x$-coordinate $x(p)$ of a point $p \in \mathbb{R}^2$. -/
@[expose] def xCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0

/-- The $y$-coordinate $y(p)$ of a point $p \in \mathbb{R}^2$. -/
@[expose] def yCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 1

/-- Squared Euclidean distance in terms of Cartesian coordinates. -/
theorem dist_sq_eq_coords (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, xCoord, yCoord]

/-- Distance at most $1$ characterized by squared coordinate differences. -/
theorem dist_le_one_iff_coords (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ≤ 1 ↔ (xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2 ≤ 1 := by
  rw [← dist_sq_eq_coords]
  constructor
  · intro h
    nlinarith [dist_nonneg (x := p) (y := q)]
  · intro h
    nlinarith [dist_nonneg (x := p) (y := q)]

/-- Distance strictly greater than $1$ characterized by squared coordinate differences. -/
theorem one_lt_dist_iff_coords (p q : EuclideanSpace ℝ (Fin 2)) :
    1 < dist p q ↔ 1 < (xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2 := by
  rw [← not_le, ← not_le, dist_le_one_iff_coords]

/-- The closed unit disk $D_p$ of radius $1$ centered at $p \in \mathbb{R}^2$. -/
noncomputable def unitDisk (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall p 1

/-- Membership in the closed unit disk $D_p$. -/
@[simp]
theorem mem_unitDisk_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ unitDisk p ↔ dist q p ≤ 1 :=
  Metric.mem_closedBall

/-- Symmetry of unit-disk membership: $q \in D_p \iff p \in D_q$. -/
theorem mem_unitDisk_comm {p q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ unitDisk p ↔ p ∈ unitDisk q := by
  simp only [mem_unitDisk_iff, dist_comm]

/-- Every point belongs to its own unit disk. -/
theorem self_mem_unitDisk (p : EuclideanSpace ℝ (Fin 2)) : p ∈ unitDisk p := by
  simp

/-! ### Unit-disk graphs and cliques -/

/-- The ambient unit-disk graph on $\mathbb{R}^2$: two distinct points are adjacent iff their
Euclidean distance is at most $1$. -/
def planarUnitDiskGraph : SimpleGraph (EuclideanSpace ℝ (Fin 2)) where
  Adj p q := p ≠ q ∧ dist p q ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `planarUnitDiskGraph`. -/
theorem planarUnitDiskGraph_adj {p q : EuclideanSpace ℝ (Fin 2)} :
    planarUnitDiskGraph.Adj p q ↔ p ≠ q ∧ dist p q ≤ 1 :=
  Iff.rfl

/-- The unit-disk graph $G(P)$ induced on a finite point set $P \subset \mathbb{R}^2$. -/
def unitDiskGraph (P : Finset (EuclideanSpace ℝ (Fin 2))) : SimpleGraph P :=
  planarUnitDiskGraph.induce (P : Set (EuclideanSpace ℝ (Fin 2)))

/-- Adjacency in $G(P)$ between two vertices $u, v \in P$. -/
theorem unitDiskGraph_adj {P : Finset (EuclideanSpace ℝ (Fin 2))} {u v : P} :
    (unitDiskGraph P).Adj u v ↔ (u : EuclideanSpace ℝ (Fin 2)) ≠ v ∧ dist u.1 v.1 ≤ 1 :=
  Iff.rfl

/-- A finite planar point set $M$ is a clique in the unit-disk graph iff every pair of points in
$M$ lies at Euclidean distance at most $1$. -/
def IsUDGClique (M : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, dist p q ≤ 1

/-- Construct `IsUDGClique` from pairwise distance bounds. -/
theorem isUDGClique_of_forall_dist_le {M : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ p ∈ M, ∀ q ∈ M, dist p q ≤ 1) : IsUDGClique M := h

/-- Distance bound for any two points in a unit-disk clique. -/
theorem IsUDGClique.dist_le {M : Finset (EuclideanSpace ℝ (Fin 2))} (hM : IsUDGClique M)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ M) (hq : q ∈ M) : dist p q ≤ 1 :=
  hM p hp q hq

/-- Equivalence between `IsUDGClique` and `SimpleGraph.IsClique` on `planarUnitDiskGraph`. -/
theorem isUDGClique_iff_isClique {M : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsUDGClique M ↔ planarUnitDiskGraph.IsClique (M : Set (EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · intro h p hp q hq hpq
    exact ⟨hpq, h p hp q hq⟩
  · intro h p hp q hq
    by_cases hpq : p = q
    · subst hpq; simp
    · exact (h hp hq hpq).2

/-- Equivalence between `IsUDGClique` and `SimpleGraph.IsClique` on the induced graph $G(P)$. -/
theorem isUDGClique_iff_induce {P M : Finset (EuclideanSpace ℝ (Fin 2))} (hMP : M ⊆ P) :
    IsUDGClique M ↔ (unitDiskGraph P).IsClique {x : P | x.1 ∈ M} := by
  constructor
  · intro h u hu v hv huv
    exact ⟨fun heq ↦ huv (Subtype.ext heq), h u.1 hu v.1 hv⟩
  · intro h p hp q hq
    by_cases hpq : p = q
    · subst hpq; simp
    · have hu : (⟨p, hMP hp⟩ : P) ∈ {x : P | x.1 ∈ M} := hp
      have hv : (⟨q, hMP hq⟩ : P) ∈ {x : P | x.1 ∈ M} := hq
      have huv : (⟨p, hMP hp⟩ : P) ≠ ⟨q, hMP hq⟩ := fun heq ↦ hpq (congrArg Subtype.val heq)
      exact (h hu hv huv).2

/-- The empty point set is a unit-disk clique. -/
@[simp]
theorem isUDGClique_empty : IsUDGClique (∅ : Finset (EuclideanSpace ℝ (Fin 2))) := by
  intro p hp; simp at hp

/-- Every singleton point set is a unit-disk clique. -/
@[simp]
theorem isUDGClique_singleton (p : EuclideanSpace ℝ (Fin 2)) : IsUDGClique ({p} : Finset _) := by
  intro a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst ha; subst hb; simp

/-- Every subset of a unit-disk clique is a unit-disk clique. -/
theorem IsUDGClique.subset {M₁ M₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (h₂ : IsUDGClique M₂) (hsub : M₁ ⊆ M₂) : IsUDGClique M₁ :=
  fun p hp q hq ↦ h₂ p (hsub hp) q (hsub hq)

/-- Insertion characterization for `IsUDGClique`. -/
theorem isUDGClique_insert_iff {p : EuclideanSpace ℝ (Fin 2)}
    {M : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsUDGClique (insert p M) ↔ IsUDGClique M ∧ ∀ q ∈ M, dist p q ≤ 1 := by
  classical
  constructor
  · intro h
    refine ⟨h.subset (Finset.subset_insert p M), fun q hq ↦
      h p (Finset.mem_insert_self p M) q (Finset.mem_insert_of_mem hq)⟩
  · rintro ⟨hM, hp⟩ a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haM <;>
      rcases Finset.mem_insert.mp hb with rfl | hbM
    · simp
    · exact hp b hbM
    · rw [dist_comm]; exact hp a haM
    · exact hM a haM b hbM

/-- Every clique containing $p$ is contained in the closed unit disk $D_p$. -/
theorem IsUDGClique.subset_unitDisk {M : Finset (EuclideanSpace ℝ (Fin 2))}
    (hM : IsUDGClique M) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ M) :
    (M : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitDisk p :=
  fun q hq ↦ mem_unitDisk_iff.mpr (hM q hq p hp)

/-- Isometries of $\mathbb{R}^2$ preserve unit-disk cliques. -/
theorem isUDGClique_image_isometry [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f)
    {M : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsUDGClique (M.image f) ↔ IsUDGClique M := by
  constructor
  · intro h p hp q hq
    have := h (f p) (Finset.mem_image_of_mem f hp) (f q) (Finset.mem_image_of_mem f hq)
    rwa [hf.dist_eq] at this
  · intro h a ha b hb
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    rw [hf.dist_eq]
    exact h p hp q hq

/-! ### Maximum cliques and clique number -/

/-- `IsMaxUDGClique P M` states that $M$ is a maximum clique in $G(P)$. -/
def IsMaxUDGClique (P M : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  M ⊆ P ∧ IsUDGClique M ∧ ∀ C ⊆ P, IsUDGClique C → C.card ≤ M.card

/-- Construct `IsMaxUDGClique` from inclusion, clique property, and maximality. -/
theorem isMaxUDGClique_of {P M : Finset (EuclideanSpace ℝ (Fin 2))}
    (hMP : M ⊆ P) (hM : IsUDGClique M) (hmax : ∀ C ⊆ P, IsUDGClique C → C.card ≤ M.card) :
    IsMaxUDGClique P M :=
  ⟨hMP, hM, hmax⟩

/-- A maximum clique of $G(P)$ is a subset of $P$. -/
theorem IsMaxUDGClique.subset {P M : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsMaxUDGClique P M) : M ⊆ P := h.1

/-- A maximum clique of $G(P)$ is a unit-disk clique. -/
theorem IsMaxUDGClique.isUDGClique {P M : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsMaxUDGClique P M) : IsUDGClique M := h.2.1

/-- Every clique in $P$ has cardinality at most that of a maximum clique. -/
theorem IsMaxUDGClique.card_ge {P M : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsMaxUDGClique P M) {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hCP : C ⊆ P) (hC : IsUDGClique C) : C.card ≤ M.card :=
  h.2.2 C hCP hC

/-- Every finite point set $P \subset \mathbb{R}^2$ has a maximum clique in $G(P)$. -/
theorem exists_isMaxUDGClique (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ M : Finset (EuclideanSpace ℝ (Fin 2)), IsMaxUDGClique P M := by
  classical
  let cliques := P.powerset.filter IsUDGClique
  have hne : cliques.Nonempty := ⟨∅, by simp [cliques]⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image cliques Finset.card hne
  simp only [cliques, Finset.mem_filter, Finset.mem_powerset] at hMmem
  refine ⟨M, hMmem.1, hMmem.2, fun C hCP hC ↦ ?_⟩
  exact hMmax C (by simp [cliques, hCP, hC])

/-- The maximum clique size $K = \omega(G(P))$ of the unit-disk graph $G(P)$. -/
noncomputable def maxCliqueNum (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (unitDiskGraph P).cliqueNum

private lemma isNClique_unitDiskGraph_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} :
    (unitDiskGraph P).CliqueFree k ↔ ∀ C ⊆ P, IsUDGClique C → C.card ≠ k := by
  classical
  constructor
  · intro hcf C hCP hC hcard
    let S : Finset P := P.attach.filter fun x ↦ x.1 ∈ C
    have hS_clique : (unitDiskGraph P).IsClique (S : Set P) := by
      intro u hu v hv huv
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_attach, true_and] at hu hv
      exact ⟨fun heq ↦ huv (Subtype.ext heq), hC u.1 hu v.1 hv⟩
    have hS_card : S.card = k := by
      have himg : S.image Subtype.val = C := by
        ext p
        simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_attach, true_and,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hCP hp, hp⟩⟩
      rw [← hcard, ← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    exact hcf S ⟨hS_clique, hS_card⟩
  · intro h S hS
    let C : Finset (EuclideanSpace ℝ (Fin 2)) := S.image Subtype.val
    have hCP : C ⊆ P := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      exact x.2
    have hC : IsUDGClique C := by
      intro p hp q hq
      rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
      by_cases huv : u = v
      · subst huv; simp
      · exact (hS.1 hu hv huv).2
    have hcard : C.card = k := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hS.2]
    exact h C hCP hC hcard

/-- Every clique $C \subseteq P$ has cardinality at most `maxCliqueNum P`. -/
theorem IsUDGClique.card_le_maxCliqueNum {P C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hCP : C ⊆ P) (hC : IsUDGClique C) : C.card ≤ maxCliqueNum P := by
  classical
  have hnotcf : ¬ (unitDiskGraph P).CliqueFree C.card := by
    rw [isNClique_unitDiskGraph_iff]
    push Not
    exact ⟨C, hCP, hC, rfl⟩
  have hex : ∃ S : Finset P, (unitDiskGraph P).IsNClique C.card S := by
    by_contra h
    push Not at h
    exact hnotcf h
  obtain ⟨S, hS⟩ := hex
  have hle := hS.isClique.card_le_cliqueNum
  simpa [maxCliqueNum, hS.2] using hle

/-- Every maximum clique of $G(P)$ has cardinality equal to `maxCliqueNum P`. -/
theorem IsMaxUDGClique.card_eq_maxCliqueNum {P M : Finset (EuclideanSpace ℝ (Fin 2))}
    (hM : IsMaxUDGClique P M) : M.card = maxCliqueNum P := by
  classical
  apply le_antisymm (hM.2.1.card_le_maxCliqueNum hM.1)
  obtain ⟨S, hS⟩ := (unitDiskGraph P).exists_isNClique_cliqueNum
  let C : Finset (EuclideanSpace ℝ (Fin 2)) := S.image Subtype.val
  have hCP : C ⊆ P := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    exact x.2
  have hC : IsUDGClique C := by
    intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
    by_cases huv : u = v
    · subst huv; simp
    · exact (hS.1 hu hv huv).2
  have hcard : C.card = maxCliqueNum P := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hS.2]
    rfl
  rw [← hcard]
  exact hM.2.2 C hCP hC

/-- A clique $M \subseteq P$ is a maximum clique iff its cardinality equals `maxCliqueNum P`. -/
theorem isMaxUDGClique_iff_card_eq_maxCliqueNum {P M : Finset (EuclideanSpace ℝ (Fin 2))}
    (hMP : M ⊆ P) (hM : IsUDGClique M) :
    IsMaxUDGClique P M ↔ M.card = maxCliqueNum P := by
  refine ⟨fun h ↦ h.card_eq_maxCliqueNum, fun hcard ↦ ⟨hMP, hM, fun C hCP hC ↦ ?_⟩⟩
  rw [hcard]
  exact hC.card_le_maxCliqueNum hCP

/-- Existence of a clique of size $k$ in $G(P)$ is equivalent to $k \le \omega(G(P))$. -/
theorem exists_clique_card_eq_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} :
    (∃ M ⊆ P, IsUDGClique M ∧ M.card = k) ↔ k ≤ maxCliqueNum P := by
  constructor
  · rintro ⟨M, hMP, hM, rfl⟩
    exact hM.card_le_maxCliqueNum hMP
  · intro hk
    obtain ⟨M, hM⟩ := exists_isMaxUDGClique P
    have hkM : k ≤ M.card := by rwa [hM.card_eq_maxCliqueNum]
    obtain ⟨C, hCM, hCcard⟩ := Finset.exists_subset_card_eq hkM
    exact ⟨C, hCM.trans hM.1, hM.2.1.subset hCM, hCcard⟩

/-- The clique number of $G(P)$ is at most $|P|$. -/
theorem maxCliqueNum_le_card (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    maxCliqueNum P ≤ P.card := by
  obtain ⟨M, hM⟩ := exists_isMaxUDGClique P
  rw [← hM.card_eq_maxCliqueNum]
  exact Finset.card_le_card hM.1

/-- Any nonempty finite point set has `maxCliqueNum P ≥ 1`. -/
theorem one_le_maxCliqueNum_of_nonempty {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) : 1 ≤ maxCliqueNum P := by
  obtain ⟨p, hp⟩ := hP
  have := (isUDGClique_singleton p).card_le_maxCliqueNum (Finset.singleton_subset_iff.mpr hp)
  simpa using this

/-- The empty point set has maximum clique size $0$. -/
@[simp]
theorem maxCliqueNum_empty : maxCliqueNum (∅ : Finset (EuclideanSpace ℝ (Fin 2))) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using maxCliqueNum_le_card ∅)

/-- Monotonicity of `maxCliqueNum` under inclusion. -/
@[gcongr]
theorem maxCliqueNum_mono {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (hPQ : P ⊆ Q) :
    maxCliqueNum P ≤ maxCliqueNum Q := by
  obtain ⟨M, hM⟩ := exists_isMaxUDGClique P
  rw [← hM.card_eq_maxCliqueNum]
  exact hM.2.1.card_le_maxCliqueNum (hM.1.trans hPQ)

/-- Isometries preserve `IsMaxUDGClique`. -/
theorem isMaxUDGClique_image_isometry [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f)
    {P M : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsMaxUDGClique (P.image f) (M.image f) ↔ IsMaxUDGClique P M := by
  constructor
  · rintro ⟨hMP, hM, hmax⟩
    have hMP' : M ⊆ P := by
      intro p hp
      have hfp : f p ∈ P.image f := hMP (Finset.mem_image_of_mem f hp)
      rcases Finset.mem_image.mp hfp with ⟨q, hq, hfq⟩
      exact hf.injective hfq ▸ hq
    refine ⟨hMP', (isUDGClique_image_isometry hf).mp hM, fun C hCP hC ↦ ?_⟩
    have hle := hmax (C.image f) (Finset.image_subset_image hCP)
      ((isUDGClique_image_isometry hf).mpr hC)
    rwa [Finset.card_image_of_injective _ hf.injective,
      Finset.card_image_of_injective _ hf.injective] at hle
  · rintro ⟨hMP, hM, hmax⟩
    refine ⟨Finset.image_subset_image hMP, (isUDGClique_image_isometry hf).mpr hM,
      fun C hCP hC ↦ ?_⟩
    let D := P.filter fun p ↦ f p ∈ C
    have hDimg : D.image f = C := by
      ext y
      simp only [Finset.mem_image, D, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hfp⟩, rfl⟩; exact hfp
      · intro hy
        rcases Finset.mem_image.mp (hCP hy) with ⟨p, hp, rfl⟩
        exact ⟨p, ⟨hp, hy⟩, rfl⟩
    have hDclique : IsUDGClique D := (isUDGClique_image_isometry hf).mp (hDimg ▸ hC)
    have hle := hmax D (Finset.filter_subset _ P) hDclique
    rw [← hDimg, Finset.card_image_of_injective _ hf.injective,
      Finset.card_image_of_injective _ hf.injective]
    exact hle

/-- Isometries preserve `maxCliqueNum`. -/
theorem maxCliqueNum_image_isometry [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    maxCliqueNum (P.image f) = maxCliqueNum P := by
  obtain ⟨M, hM⟩ := exists_isMaxUDGClique P
  have hMf : IsMaxUDGClique (P.image f) (M.image f) :=
    (isMaxUDGClique_image_isometry hf).mpr hM
  rw [← hMf.card_eq_maxCliqueNum, ← hM.card_eq_maxCliqueNum,
    Finset.card_image_of_injective _ hf.injective]

/-! ### Cobipartite unit-disk graphs -/

/-- A unit-disk graph $G(P)$ is **cobipartite** if its complement graph is bipartite. -/
def IsCobipartite (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ((unitDiskGraph P)ᶜ).IsBipartite

/-- A unit-disk graph $G(P)$ is cobipartite iff $P$ can be partitioned into two disjoint cliques
(cf. Section 4 of `arXiv:2506.21926`). -/
theorem isCobipartite_iff_exists_clique_partition [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsCobipartite P ↔
      ∃ S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2)),
        S₁ ∪ S₂ = P ∧ Disjoint S₁ S₂ ∧ IsUDGClique S₁ ∧ IsUDGClique S₂ := by
  constructor
  · rintro ⟨col⟩
    let S₁ : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (P.attach.filter fun x ↦ col x = 0).image Subtype.val
    let S₂ : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (P.attach.filter fun x ↦ col x = 1).image Subtype.val
    refine ⟨S₁, S₂, ?_, ?_, ?_, ?_⟩
    · ext p
      simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter,
        Finset.mem_attach, true_and, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        rcases Fin.exists_fin_two.mp ⟨col ⟨p, hp⟩, rfl⟩ with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
    · rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image, S₁, S₂, Finset.mem_filter, Finset.mem_attach, true_and,
        Subtype.exists, exists_and_right, exists_eq_right] at hp₁ hp₂
      rcases hp₁ with ⟨hp, hf⟩
      rcases hp₂ with ⟨_, ht⟩
      rw [hf] at ht
      exact zero_ne_one ht
    · intro p hp q hq
      simp only [Finset.mem_image, S₁, Finset.mem_filter, Finset.mem_attach, true_and,
        Subtype.exists, exists_and_right, exists_eq_right] at hp hq
      rcases hp with ⟨hpP, hpf⟩
      rcases hq with ⟨hqP, hqf⟩
      by_cases hpq : p = q
      · subst hpq; simp
      · by_contra hgt
        have hadj : (unitDiskGraph P)ᶜ.Adj ⟨p, hpP⟩ ⟨q, hqP⟩ := by
          rw [SimpleGraph.compl_adj]
          exact ⟨fun heq ↦ hpq (congrArg Subtype.val heq), fun h ↦ hgt h.2⟩
        exact col.valid hadj (by rw [hpf, hqf])
    · intro p hp q hq
      simp only [Finset.mem_image, S₂, Finset.mem_filter, Finset.mem_attach, true_and,
        Subtype.exists, exists_and_right, exists_eq_right] at hp hq
      rcases hp with ⟨hpP, hpt⟩
      rcases hq with ⟨hqP, hqt⟩
      by_cases hpq : p = q
      · subst hpq; simp
      · by_contra hgt
        have hadj : (unitDiskGraph P)ᶜ.Adj ⟨p, hpP⟩ ⟨q, hqP⟩ := by
          rw [SimpleGraph.compl_adj]
          exact ⟨fun heq ↦ hpq (congrArg Subtype.val heq), fun h ↦ hgt h.2⟩
        exact col.valid hadj (by rw [hpt, hqt])
  · rintro ⟨S₁, S₂, hunion, _, h₁, h₂⟩
    refine ⟨SimpleGraph.Coloring.mk (fun x : P ↦ if x.1 ∈ S₁ then (0 : Fin 2) else 1) ?_⟩
    intro u v hadj
    rw [SimpleGraph.compl_adj] at hadj
    rcases hadj with ⟨huv, hnotadj⟩
    have hgt : ¬ dist u.1 v.1 ≤ 1 := fun hle ↦
      hnotadj ⟨fun heq ↦ huv (Subtype.ext heq), hle⟩
    have hu : u.1 ∈ S₁ ∨ u.1 ∈ S₂ := by
      have : u.1 ∈ S₁ ∪ S₂ := hunion.symm ▸ u.2
      exact Finset.mem_union.mp this
    have hv : v.1 ∈ S₁ ∨ v.1 ∈ S₂ := by
      have : v.1 ∈ S₁ ∪ S₂ := hunion.symm ▸ v.2
      exact Finset.mem_union.mp this
    by_cases hu1 : u.1 ∈ S₁ <;> by_cases hv1 : v.1 ∈ S₁
    · exact absurd (h₁ u.1 hu1 v.1 hv1) hgt
    · simp [hu1, hv1]
    · simp [hu1, hv1]
    · have hu2 : u.1 ∈ S₂ := hu.resolve_left hu1
      have hv2 : v.1 ∈ S₂ := hv.resolve_left hv1
      exact absurd (h₂ u.1 hu2 v.1 hv2) hgt

/-- The union of any two cliques in $\mathbb{R}^2$ induces a cobipartite unit-disk graph. -/
theorem isCobipartite_of_union_cliques [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))} (h₁ : IsUDGClique S₁) (h₂ : IsUDGClique S₂) :
    IsCobipartite (S₁ ∪ S₂) := by
  rw [isCobipartite_iff_exists_clique_partition]
  refine ⟨S₁, S₂ \ S₁, Finset.union_sdiff_self_eq_union, Finset.disjoint_sdiff, h₁,
    h₂.subset Finset.sdiff_subset⟩

/-- Every subset of a cobipartite point set is cobipartite. -/
theorem IsCobipartite.subset
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (hQ : IsCobipartite Q) (hPQ : P ⊆ Q) :
    IsCobipartite P := by
  classical
  rw [isCobipartite_iff_exists_clique_partition] at hQ ⊢
  rcases hQ with ⟨S₁, S₂, hunion, hdisj, h₁, h₂⟩
  refine ⟨P ∩ S₁, P ∩ S₂, ?_, ?_, h₁.subset Finset.inter_subset_right,
    h₂.subset Finset.inter_subset_right⟩
  · rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hPQ]
  · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx₁).2 (Finset.mem_inter.mp hx₂).2

/-- Every singleton point set is cobipartite. -/
theorem isCobipartite_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    IsCobipartite ({p} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have h := isCobipartite_of_union_cliques (isUDGClique_singleton p) isUDGClique_empty
  simpa using h

/-! ### Algorithmic subroutine interfaces and asymptotic bounds -/

/-- A timed maximum-clique solver for planar unit-disk graphs, returning a verified maximum
clique in `Cslib.Algorithms.Lean.TimeM ℕ` together with a worst-case time bound as a function of
the input cardinality. -/
structure UnitDiskMaxCliqueSolver where
  /-- Computes a maximum clique of $G(Q)$ with tracked operation cost. -/
  solve : Finset (EuclideanSpace ℝ (Fin 2)) →
    TimeM ℕ (Finset (EuclideanSpace ℝ (Fin 2)))
  /-- The returned point set is a maximum clique of $G(Q)$. -/
  correct : ∀ Q, IsMaxUDGClique Q (solve Q).ret
  /-- Worst-case running-time bound as a function of $|Q|$. -/
  timeBound : ℕ → ℕ
  /-- Every invocation respects `timeBound`. -/
  time_le : ∀ Q, (solve Q).time ≤ timeBound Q.card

/-- A timed dynamic data structure maintaining a maximum clique of a cobipartite unit-disk graph
under single-point insertions and deletions (abstracting the Eppstein--Erickson data structure
used in Section 4 of `arXiv:2506.21926`). -/
structure DynamicCobipartiteDS where
  /-- Internal data-structure state. -/
  State : Type
  /-- The finite planar point set encoded by state `st`. -/
  points : State → Finset (EuclideanSpace ℝ (Fin 2))
  /-- Maximum clique maintained in the current state. -/
  currentClique : State → Finset (EuclideanSpace ℝ (Fin 2))
  /-- Correctness of the maintained maximum clique whenever the stored set is cobipartite. -/
  maxClique_correct : ∀ st, IsCobipartite (points st) →
    IsMaxUDGClique (points st) (currentClique st)
  /-- Initializes the structure on a singleton `{p}`. -/
  init : EuclideanSpace ℝ (Fin 2) → TimeM ℕ State
  /-- Initialization stores the singleton `{p}`. -/
  init_points : ∀ p, points (init p).ret = {p}
  /-- Inserts a point `p` into a cobipartite set, preserving cobipartiteness. -/
  insertPt : State → EuclideanSpace ℝ (Fin 2) → TimeM ℕ State
  /-- Correctness of point insertion when the resulting set is cobipartite. -/
  insertPt_points : ∀ st p, IsCobipartite (insert p (points st)) →
    points (insertPt st p).ret = insert p (points st)
  /-- Deletes a point `p` from a cobipartite set. -/
  deletePt : State → EuclideanSpace ℝ (Fin 2) → TimeM ℕ State
  /-- Correctness of point deletion. -/
  deletePt_points : ∀ st p, IsCobipartite (points st) →
    points (deletePt st p).ret = (points st).erase p
  /-- Per-update time bound as a function of the maintained set size. -/
  updateTime : ℕ → ℕ
  /-- Initialization time bound. -/
  init_time_le : ∀ p, (init p).time ≤ updateTime 1
  /-- Insertion time bound. -/
  insert_time_le : ∀ st p, IsCobipartite (insert p (points st)) →
    (insertPt st p).time ≤ updateTime (insert p (points st)).card
  /-- Deletion time bound. -/
  delete_time_le : ∀ st p, IsCobipartite (points st) →
    (deletePt st p).time ≤ updateTime (points st).card

/-- `HasExpLittleOBound α f` asserts that $f(m) = O(m^{\alpha + o(1)})$: there exist
$\varepsilon : \mathbb{N} \to \mathbb{R}$ tending to $0$ and $C > 0$ such that
$f(m) \le C \cdot m^{\alpha + \varepsilon(m)}$ for all $m \ge 1$. -/
def HasExpLittleOBound (α : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ (ε : ℕ → ℝ) (C : ℝ),
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧ 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → f m ≤ C * (m : ℝ) ^ (α + ε m)

/-- Characterization of `HasExpLittleOBound`. -/
theorem hasExpLittleOBound_iff {α : ℝ} {f : ℕ → ℝ} :
    HasExpLittleOBound α f ↔
      ∃ (ε : ℕ → ℝ) (C : ℝ),
        Filter.Tendsto ε Filter.atTop (nhds 0) ∧ 0 < C ∧
          ∀ m : ℕ, 1 ≤ m → f m ≤ C * (m : ℝ) ^ (α + ε m) :=
  Iff.rfl

/-- `HasNLogNBound f` asserts that $f(m) = O(m \log m)$ for $m \ge 2$ (and $O(1)$ for $m \le 1$). -/
def HasNLogNBound (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, f m ≤ C * ((m : ℝ) * Real.log (max m 2) + 1)

/-- Characterization of `HasNLogNBound`. -/
theorem hasNLogNBound_iff {f : ℕ → ℝ} :
    HasNLogNBound f ↔
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, f m ≤ C * ((m : ℝ) * Real.log (max m 2) + 1) :=
  Iff.rfl

/-- Monotonicity of `HasExpLittleOBound` in the exponent $\alpha$. -/
theorem HasExpLittleOBound.mono_exp {α β : ℝ} {f : ℕ → ℝ} (h : HasExpLittleOBound α f)
    (hαβ : α ≤ β) : HasExpLittleOBound β f := by
  rcases h with ⟨ε, C, hε, hC, hle⟩
  refine ⟨ε, C, hε, hC, fun m hm ↦ (hle m hm).trans ?_⟩
  gcongr
  exact Nat.one_le_cast.mpr hm

end Papers.arxiv_2506_21926
