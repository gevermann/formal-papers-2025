module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Generalised Reachability Games: Core Definitions, Attractors, and One-Player Characterizations

This module formalizes Section 2 and Remark 1 of
"Generalised Reachability Games Revisited" (arXiv:2509.14091):

* Finite deadlock-free two-player turn-based game arenas and generalised reachability games
  `GenReachGame`, together with threshold instances `MaxGenReachInstance`.
* History-dependent strategies (`EveStrategy`, `AdamStrategy`), induced infinite plays (`play`),
  and winning predicates for `GenReach`, `MaxGenReach`, and `MaxGenReachPromise`.
* Recursive Eve-attractors `attrIter` and `attr`, their fixed-point stabilization at `numVerts`,
  idempotence, monotonicity, and exact characterization of reachability winning regions via
  memoryless Eve attractor strategies and Adam safety strategies.
* One-player characterizations: equivalence of `MaxGenReach` and `MaxGenReachPromise` when Eve
  controls all vertices (`main.tex:656`), attractor characterization of `GenReach` when Adam
  controls all vertices (`main.tex:544`), and the optimal lasso lemma for one-player Adam games
  (Remark 1, `main.tex:647–649`).
-/

public section

namespace Papers.arxiv_2509_14091

/-! ### Game Arenas and Generalised Reachability Games -/

/-- A finite deadlock-free turn-based two-player generalised reachability game
`G = (A, s, F)` on vertex set `Fin numVerts`. -/
@[ext]
structure GenReachGame where
  /-- Number of vertices `|V|`. -/
  numVerts : ℕ
  /-- Directed edge relation: `adj u v = true` iff `(u, v) ∈ E`. -/
  adj : Fin numVerts → Fin numVerts → Bool
  /-- Deadlock-freeness: every vertex has at least one outgoing edge. -/
  deadlockFree : ∀ u : Fin numVerts, ∃ v : Fin numVerts, adj u v = true
  /-- Vertex ownership: `true` for Eve (`V_Eve`), `false` for Adam (`V_Adam`). -/
  isEve : Fin numVerts → Bool
  /-- Initial vertex `s ∈ V`. -/
  start : Fin numVerts
  /-- Number of listed target sets. -/
  numTargets : ℕ
  /-- Target set membership matrix: `targets i v = true` iff `v ∈ F_i`. -/
  targets : Fin numTargets → Fin numVerts → Bool

/-- An instance `(G, k)` of the optimisation decision problems `MaxGenReach` and
`MaxGenReachPromise`. -/
@[ext]
structure MaxGenReachInstance where
  /-- The underlying generalised reachability game. -/
  game : GenReachGame
  /-- The target threshold `k ∈ ℕ`. -/
  threshold : ℕ

namespace GenReachGame

variable (G : GenReachGame)

/-- The vertex set of `G` is nonempty because `G.start : Fin G.numVerts`. -/
theorem numVerts_pos : 0 < G.numVerts := G.start.pos

/-- The directed edge relation `u → v` as a `Prop`. -/
@[expose]
def Edge (u v : Fin G.numVerts) : Prop := G.adj u v = true

/-- The underlying undirected simple graph obtained by forgetting edge directions and self-loops. -/
@[expose]
def simpleGraph : SimpleGraph (Fin G.numVerts) where
  Adj u v := u ≠ v ∧ (G.adj u v = true ∨ G.adj v u = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem simpleGraph_adj {u v : Fin G.numVerts} :
    G.simpleGraph.Adj u v ↔ u ≠ v ∧ (G.adj u v = true ∨ G.adj v u = true) :=
  Iff.rfl

/-- The arena is a directed acyclic graph except for self-loops on sink vertices: there exists
a topological numbering strictly increasing along every non-loop edge, and any vertex with a
self-loop has no other outgoing edge. -/
@[expose]
def IsDAGWithSinkLoops : Prop :=
  (∃ rank : Fin G.numVerts → ℕ,
    ∀ u v, G.adj u v = true → u ≠ v → rank u < rank v) ∧
  (∀ u v, G.adj u u = true → G.adj u v = true → v = u)

/-- The `i`-th target set `F_i ⊆ V` as a `Finset`. -/
@[expose]
def targetSet (i : Fin G.numTargets) : Finset (Fin G.numVerts) :=
  Finset.univ.filter fun v => G.targets i v = true

@[simp]
theorem mem_targetSet {i : Fin G.numTargets} {v : Fin G.numVerts} :
    v ∈ G.targetSet i ↔ G.targets i v = true := by
  simp [targetSet]

theorem targetSet_eq_filter (i : Fin G.numTargets) :
    G.targetSet i = Finset.univ.filter fun v => G.targets i v = true := rfl

/-- The family `F = {F_1, …, F_n}` of distinct target sets. -/
@[expose]
def targetFamily : Finset (Finset (Fin G.numVerts)) :=
  Finset.univ.image G.targetSet

theorem targetFamily_eq_image : G.targetFamily = Finset.univ.image G.targetSet := rfl

theorem mem_targetFamily {F : Finset (Fin G.numVerts)} :
    F ∈ G.targetFamily ↔ ∃ i : Fin G.numTargets, G.targetSet i = F := by
  simp [targetFamily]

theorem targetFamily_card_le : G.targetFamily.card ≤ G.numTargets := by
  calc G.targetFamily.card ≤ (Finset.univ : Finset (Fin G.numTargets)).card :=
        Finset.card_image_le
    _ = G.numTargets := Fintype.card_fin G.numTargets

/-- The subfamily of non-singleton target sets (`|F| ≠ 1`, i.e., empty or of size `≥ 2`). -/
@[expose]
def nonSingletonTargets : Finset (Finset (Fin G.numVerts)) :=
  G.targetFamily.filter fun F => F.card ≠ 1

theorem mem_nonSingletonTargets {F : Finset (Fin G.numVerts)} :
    F ∈ G.nonSingletonTargets ↔ F ∈ G.targetFamily ∧ F.card ≠ 1 := by
  simp [nonSingletonTargets]

/-- The set of vertices that appear as singleton target sets `{t} ∈ F`. -/
@[expose]
def singletonTargetVerts : Finset (Fin G.numVerts) :=
  Finset.univ.filter fun v => ({v} : Finset (Fin G.numVerts)) ∈ G.targetFamily

theorem mem_singletonTargetVerts {v : Fin G.numVerts} :
    v ∈ G.singletonTargetVerts ↔ ({v} : Finset (Fin G.numVerts)) ∈ G.targetFamily := by
  simp [singletonTargetVerts]

/-- Every vertex in the arena is controlled by Eve (`V = V_Eve`). -/
@[expose]
def IsEveOnly : Prop := ∀ u : Fin G.numVerts, G.isEve u = true

theorem isEveOnly_iff : G.IsEveOnly ↔ ∀ u : Fin G.numVerts, G.isEve u = true := Iff.rfl

/-- Every vertex in the arena is controlled by Adam (`V = V_Adam`). -/
@[expose]
def IsAdamOnly : Prop := ∀ u : Fin G.numVerts, G.isEve u = false

theorem isAdamOnly_iff : G.IsAdamOnly ↔ ∀ u : Fin G.numVerts, G.isEve u = false := Iff.rfl

/-- Every target set in `F` has exact cardinality `c`. -/
@[expose]
def AllTargetsCard (c : ℕ) : Prop := ∀ F ∈ G.targetFamily, F.card = c

theorem allTargetsCard_iff {c : ℕ} : G.AllTargetsCard c ↔ ∀ F ∈ G.targetFamily, F.card = c :=
  Iff.rfl

/-- Every target set in `F` is a singleton (`|F| = 1`). -/
@[expose]
def AllTargetsSingleton : Prop := G.AllTargetsCard 1

theorem allTargetsSingleton_iff : G.AllTargetsSingleton ↔ G.AllTargetsCard 1 := Iff.rfl

/-- Number of directed edges `|E|` in the arena. -/
@[expose]
def numEdges : ℕ :=
  (Finset.univ.filter fun p : Fin G.numVerts × Fin G.numVerts => G.adj p.1 p.2 = true).card

theorem numVerts_le_numEdges : G.numVerts ≤ G.numEdges := by
  classical
  have hchoice : ∀ u : Fin G.numVerts, ∃ v : Fin G.numVerts, G.adj u v = true := G.deadlockFree
  let f : Fin G.numVerts → Fin G.numVerts × Fin G.numVerts := fun u => (u, (hchoice u).choose)
  have hf_inj : Function.Injective f := fun u₁ u₂ h => congrArg Prod.fst h
  have hf_mem : ∀ u, f u ∈ Finset.univ.filter
      (fun p : Fin G.numVerts × Fin G.numVerts => G.adj p.1 p.2 = true) := fun u => by
    simp [f, (hchoice u).choose_spec]
  calc G.numVerts = (Finset.univ : Finset (Fin G.numVerts)).card := (Fintype.card_fin _).symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ G.numEdges := Finset.card_le_card (Finset.image_subset_iff.mpr fun u _ => hf_mem u)

/-! ### Strategies and Plays -/

/-- A history-dependent strategy for Eve (`σ_Eve : V^* · V_Eve → V`). -/
structure EveStrategy where
  /-- Chosen successor given the prior vertex history and current vertex. -/
  move : List (Fin G.numVerts) → Fin G.numVerts → Fin G.numVerts
  /-- Every move prescribed at an Eve vertex follows a valid edge. -/
  valid : ∀ h u, G.isEve u = true → G.adj u (move h u) = true

/-- A history-dependent strategy for Adam (`σ_Adam : V^* · V_Adam → V`). -/
structure AdamStrategy where
  /-- Chosen successor given the prior vertex history and current vertex. -/
  move : List (Fin G.numVerts) → Fin G.numVerts → Fin G.numVerts
  /-- Every move prescribed at an Adam vertex follows a valid edge. -/
  valid : ∀ h u, G.isEve u = false → G.adj u (move h u) = true

/-- A memoryless (positional) strategy for Eve. -/
noncomputable def eveStrategyOfPositional (f : Fin G.numVerts → Fin G.numVerts)
    (hf : ∀ u, G.isEve u = true → G.adj u (f u) = true) : G.EveStrategy :=
  ⟨fun _ u => f u, fun _ u hu => hf u hu⟩

/-- A memoryless (positional) strategy for Adam. -/
noncomputable def adamStrategyOfPositional (f : Fin G.numVerts → Fin G.numVerts)
    (hf : ∀ u, G.isEve u = false → G.adj u (f u) = true) : G.AdamStrategy :=
  ⟨fun _ u => f u, fun _ u hu => hf u hu⟩

/-- Every deadlock-free game admits at least one strategy for Eve. -/
noncomputable def defaultEveStrategy : G.EveStrategy :=
  ⟨fun _ u => (G.deadlockFree u).choose, fun _ u _ => (G.deadlockFree u).choose_spec⟩

/-- Every deadlock-free game admits at least one strategy for Adam. -/
noncomputable def defaultAdamStrategy : G.AdamStrategy :=
  ⟨fun _ u => (G.deadlockFree u).choose, fun _ u _ => (G.deadlockFree u).choose_spec⟩

/-- The prefix and current vertex at step `k` of the unique infinite play induced by `(σ, τ)`
from starting vertex `u₀`. -/
@[expose]
def playPrefix (σ : G.EveStrategy) (τ : G.AdamStrategy) (u₀ : Fin G.numVerts) :
    ℕ → List (Fin G.numVerts) × Fin G.numVerts
  | 0 => ([], u₀)
  | k + 1 =>
    let p := playPrefix σ τ u₀ k
    let next := if G.isEve p.2 then σ.move p.1 p.2 else τ.move p.1 p.2
    (p.1 ++ [p.2], next)

theorem playPrefix_zero (σ : G.EveStrategy) (τ : G.AdamStrategy) (u₀ : Fin G.numVerts) :
    G.playPrefix σ τ u₀ 0 = ([], u₀) := rfl

theorem playPrefix_succ (σ : G.EveStrategy) (τ : G.AdamStrategy) (u₀ : Fin G.numVerts) (k : ℕ) :
    G.playPrefix σ τ u₀ (k + 1) =
      let p := G.playPrefix σ τ u₀ k
      (p.1 ++ [p.2], if G.isEve p.2 then σ.move p.1 p.2 else τ.move p.1 p.2) := rfl

/-- The infinite play `π ∈ V^ω` induced by strategies `(σ, τ)` from `u₀`. -/
@[expose]
def play (σ : G.EveStrategy) (τ : G.AdamStrategy) (u₀ : Fin G.numVerts) (k : ℕ) :
    Fin G.numVerts :=
  (G.playPrefix σ τ u₀ k).2

theorem play_eq_playPrefix_snd (σ : G.EveStrategy) (τ : G.AdamStrategy) (u₀ : Fin G.numVerts)
    (k : ℕ) : G.play σ τ u₀ k = (G.playPrefix σ τ u₀ k).2 := rfl

@[simp]
theorem play_zero (σ : G.EveStrategy) (τ : G.AdamStrategy) (u₀ : Fin G.numVerts) :
    G.play σ τ u₀ 0 = u₀ := rfl

theorem play_succ (σ : G.EveStrategy) (τ : G.AdamStrategy) (u₀ : Fin G.numVerts) (k : ℕ) :
    G.play σ τ u₀ (k + 1) =
      if G.isEve (G.play σ τ u₀ k) then
        σ.move (G.playPrefix σ τ u₀ k).1 (G.play σ τ u₀ k)
      else
        τ.move (G.playPrefix σ τ u₀ k).1 (G.play σ τ u₀ k) := rfl

theorem play_adj (σ : G.EveStrategy) (τ : G.AdamStrategy) (u₀ : Fin G.numVerts) (k : ℕ) :
    G.adj (G.play σ τ u₀ k) (G.play σ τ u₀ (k + 1)) = true := by
  rw [play_succ]
  cases h : G.isEve (G.play σ τ u₀ k)
  · simp [τ.valid _ _ h]
  · simp [σ.valid _ _ h]

theorem playPrefix_fst_length (σ : G.EveStrategy) (τ : G.AdamStrategy)
    (u₀ : Fin G.numVerts) (k : ℕ) :
    (G.playPrefix σ τ u₀ k).1.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [playPrefix, ih]

theorem playPrefix_fst_getElem (σ : G.EveStrategy) (τ : G.AdamStrategy)
    (u₀ : Fin G.numVerts) (k j : ℕ) (hj : j < k) :
    (G.playPrefix σ τ u₀ k).1[j]'(by rw [playPrefix_fst_length]; exact hj) =
      G.play σ τ u₀ j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [playPrefix]
    by_cases hjk : j < k
    · rw [List.getElem_append_left (by rw [playPrefix_fst_length]; exact hjk)]
      exact ih hjk
    · have hjeq : j = k := by omega
      subst hjeq
      rw [List.getElem_append_right (by rw [playPrefix_fst_length])]
      simp [playPrefix_fst_length, play]

theorem mem_playPrefix_fst_iff (σ : G.EveStrategy) (τ : G.AdamStrategy)
    (u₀ : Fin G.numVerts) (k : ℕ) (v : Fin G.numVerts) :
    v ∈ (G.playPrefix σ τ u₀ k).1 ↔ ∃ j < k, G.play σ τ u₀ j = v := by
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [playPrefix_fst_length] at hj
    exact ⟨j, hj, (playPrefix_fst_getElem G σ τ u₀ k j hj).symm⟩
  · rintro ⟨j, hj, rfl⟩
    rw [← playPrefix_fst_getElem G σ τ u₀ k j hj]
    exact List.getElem_mem _

/-- An infinite sequence `π : ℕ → Fin G.numVerts` is a valid path from `u₀` if it starts at `u₀`
and follows edges of `G`. -/
@[expose]
def IsPathFrom (u₀ : Fin G.numVerts) (π : ℕ → Fin G.numVerts) : Prop :=
  π 0 = u₀ ∧ ∀ k, G.adj (π k) (π (k + 1)) = true

theorem isPathFrom_play (σ : G.EveStrategy) (τ : G.AdamStrategy) (u₀ : Fin G.numVerts) :
    G.IsPathFrom u₀ (G.play σ τ u₀) :=
  ⟨rfl, G.play_adj σ τ u₀⟩

/-- A play `π` visits a subset `S ⊆ V` if some step lies in `S`. -/
@[expose]
def Visits (π : ℕ → Fin G.numVerts) (S : Finset (Fin G.numVerts)) : Prop :=
  ∃ j : ℕ, π j ∈ S

theorem visits_iff {π : ℕ → Fin G.numVerts} {S : Finset (Fin G.numVerts)} :
    G.Visits π S ↔ ∃ j : ℕ, π j ∈ S := Iff.rfl

/-- The set of target sets in `F` visited by a play `π`. -/
noncomputable def visitedTargets (π : ℕ → Fin G.numVerts) :
    Finset (Finset (Fin G.numVerts)) := by
  classical
  exact G.targetFamily.filter fun F => G.Visits π F

theorem mem_visitedTargets {π : ℕ → Fin G.numVerts} {F : Finset (Fin G.numVerts)} :
    F ∈ G.visitedTargets π ↔ F ∈ G.targetFamily ∧ ∃ j, π j ∈ F := by
  classical
  exact Finset.mem_filter

/-- Eve wins the reachability objective `S` from `u₀`. -/
@[expose]
def EvWinsReachFrom (u₀ : Fin G.numVerts) (S : Finset (Fin G.numVerts)) : Prop :=
  ∃ σ : G.EveStrategy, ∀ τ : G.AdamStrategy, G.Visits (G.play σ τ u₀) S

/-- Eve wins the generalised reachability game from `u₀` for a target family `F'`. -/
@[expose]
def EvWinsGenReachFamilyFrom (u₀ : Fin G.numVerts)
    (F' : Finset (Finset (Fin G.numVerts))) : Prop :=
  ∃ σ : G.EveStrategy, ∀ τ : G.AdamStrategy, ∀ F ∈ F', G.Visits (G.play σ τ u₀) F

/-- Eve wins the generalised reachability game `G` from `u₀`. -/
@[expose]
def EvWinsGenReachFrom (u₀ : Fin G.numVerts) : Prop :=
  G.EvWinsGenReachFamilyFrom u₀ G.targetFamily

theorem evWinsGenReachFrom_iff {u₀ : Fin G.numVerts} :
    G.EvWinsGenReachFrom u₀ ↔ G.EvWinsGenReachFamilyFrom u₀ G.targetFamily := Iff.rfl

/-- Eve wins the generalised reachability game `G` from `G.start`. -/
@[expose]
def EvWinsGenReach : Prop :=
  G.EvWinsGenReachFrom G.start

theorem evWinsGenReach_iff : G.EvWinsGenReach ↔ G.EvWinsGenReachFrom G.start := Iff.rfl

/-- Visiting all target sets in a finite family `F'` along a play is equivalent to visiting them
within a single finite prefix (`main.tex:181–185`). -/
theorem forall_visits_iff_exists_bound {π : ℕ → Fin G.numVerts}
    {F' : Finset (Finset (Fin G.numVerts))} :
    (∀ F ∈ F', G.Visits π F) ↔ ∃ K : ℕ, ∀ F ∈ F', ∃ j ≤ K, π j ∈ F := by
  constructor
  · intro h
    classical
    refine ⟨F'.sup (fun F => if hF : F ∈ F' then (h F hF).choose else 0), fun F hF => ?_⟩
    refine ⟨(h F hF).choose, ?_, (h F hF).choose_spec⟩
    have hle := Finset.le_sup (f := fun F => if hF : F ∈ F' then (h F hF).choose else 0) hF
    simpa [hF] using hle
  · rintro ⟨K, hK⟩ F hF
    obtain ⟨j, -, hj⟩ := hK F hF
    exact ⟨j, hj⟩

/-- Eve wins `MaxGenReach(G, k)` from `u₀`: Eve has a strategy forcing every play from `u₀` to
visit at least `k` target sets from `G.targetFamily`. -/
@[expose]
def EvWinsMaxGenReachFrom (u₀ : Fin G.numVerts) (k : ℕ) : Prop :=
  ∃ σ : G.EveStrategy, ∀ τ : G.AdamStrategy, k ≤ (G.visitedTargets (G.play σ τ u₀)).card

/-- Eve wins `MaxGenReach(G, k)` from `G.start`. -/
@[expose]
def EvWinsMaxGenReach (k : ℕ) : Prop :=
  G.EvWinsMaxGenReachFrom G.start k

theorem evWinsMaxGenReach_iff {k : ℕ} :
    G.EvWinsMaxGenReach k ↔ G.EvWinsMaxGenReachFrom G.start k := Iff.rfl

/-- Eve wins `MaxGenReachPromise(G, k)` from `u₀`: Eve can pledge a subfamily `F' ⊆ F` of size
at least `k` and win the generalised reachability game for `F'` from `u₀`. -/
@[expose]
def EvWinsMaxGenReachPromiseFrom (u₀ : Fin G.numVerts) (k : ℕ) : Prop :=
  ∃ F' ⊆ G.targetFamily, k ≤ F'.card ∧ G.EvWinsGenReachFamilyFrom u₀ F'

theorem evWinsMaxGenReachPromiseFrom_iff {u₀ : Fin G.numVerts} {k : ℕ} :
    G.EvWinsMaxGenReachPromiseFrom u₀ k ↔
      ∃ F' ⊆ G.targetFamily, k ≤ F'.card ∧ G.EvWinsGenReachFamilyFrom u₀ F' := Iff.rfl

/-- Eve wins `MaxGenReachPromise(G, k)` from `G.start`. -/
@[expose]
def EvWinsMaxGenReachPromise (k : ℕ) : Prop :=
  G.EvWinsMaxGenReachPromiseFrom G.start k

theorem evWinsMaxGenReachPromise_iff {k : ℕ} :
    G.EvWinsMaxGenReachPromise k ↔ G.EvWinsMaxGenReachPromiseFrom G.start k := Iff.rfl

theorem evWinsGenReach_iff_maxGenReach_card :
    G.EvWinsGenReach ↔ G.EvWinsMaxGenReach G.targetFamily.card := by
  refine ⟨fun ⟨σ, hσ⟩ => ⟨σ, fun τ => ?_⟩, fun ⟨σ, hσ⟩ => ⟨σ, fun τ F hF => ?_⟩⟩
  · have heq : G.visitedTargets (G.play σ τ G.start) = G.targetFamily := by
      ext F
      simp only [mem_visitedTargets, and_iff_left_iff_imp]
      exact hσ τ F
    rw [heq]
  · have hsub : G.visitedTargets (G.play σ τ G.start) ⊆ G.targetFamily := by
      intro X hX; exact (G.mem_visitedTargets.mp hX).1
    have heq := Finset.eq_of_subset_of_card_le hsub (hσ τ)
    rw [← heq] at hF
    exact (G.mem_visitedTargets.mp hF).2

theorem evWinsGenReach_iff_maxGenReachPromise_card :
    G.EvWinsGenReach ↔ G.EvWinsMaxGenReachPromise G.targetFamily.card := by
  refine ⟨fun h => ⟨G.targetFamily, Finset.Subset.refl _, le_rfl, h⟩, ?_⟩
  rintro ⟨F', hsub, hcard, hwin⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  rwa [heq] at hwin

theorem evWinsMaxGenReach_of_promise {u₀ : Fin G.numVerts} {k : ℕ}
    (h : G.EvWinsMaxGenReachPromiseFrom u₀ k) : G.EvWinsMaxGenReachFrom u₀ k := by
  obtain ⟨F', hsub, hcard, σ, hσ⟩ := h
  refine ⟨σ, fun τ => hcard.trans (Finset.card_le_card fun F hF => ?_)⟩
  exact G.mem_visitedTargets.mpr ⟨hsub hF, hσ τ F hF⟩

/-! ### Recursive Eve-Attractors (`main.tex:252–264`) -/

/-- One step of the Eve-attractor operator `Attr_Eve^{i+1}(S)`. -/
@[expose]
def attrStep (S : Finset (Fin G.numVerts)) : Finset (Fin G.numVerts) :=
  S ∪ Finset.univ.filter fun u =>
    (G.isEve u = true ∧ ∃ v, G.adj u v = true ∧ v ∈ S) ∨
    (G.isEve u = false ∧ ∀ v, G.adj u v = true → v ∈ S)

theorem mem_attrStep {S : Finset (Fin G.numVerts)} {u : Fin G.numVerts} :
    u ∈ G.attrStep S ↔
      u ∈ S ∨
      (G.isEve u = true ∧ ∃ v, G.adj u v = true ∧ v ∈ S) ∨
      (G.isEve u = false ∧ ∀ v, G.adj u v = true → v ∈ S) := by
  simp [attrStep]

/-- The `i`-step Eve-attractor `Attr_Eve^i(S)`. -/
@[expose]
def attrIter (S : Finset (Fin G.numVerts)) : ℕ → Finset (Fin G.numVerts)
  | 0 => S
  | i + 1 => G.attrStep (attrIter S i)

theorem attrIter_zero (S : Finset (Fin G.numVerts)) : G.attrIter S 0 = S := rfl

theorem attrIter_succ (S : Finset (Fin G.numVerts)) (i : ℕ) :
    G.attrIter S (i + 1) = G.attrStep (G.attrIter S i) := rfl

/-- The Eve-attractor `Attr_Eve(S) = Attr_Eve^{|V|}(S)` (proved equal to `⋃_i Attr_Eve^i(S)`). -/
@[expose]
def attr (S : Finset (Fin G.numVerts)) : Finset (Fin G.numVerts) :=
  G.attrIter S G.numVerts

theorem attr_eq_attrIter (S : Finset (Fin G.numVerts)) :
    G.attr S = G.attrIter S G.numVerts := rfl

theorem subset_attrStep (S : Finset (Fin G.numVerts)) : S ⊆ G.attrStep S :=
  Finset.subset_union_left

theorem attrStep_mono {S T : Finset (Fin G.numVerts)} (h : S ⊆ T) :
    G.attrStep S ⊆ G.attrStep T := by
  intro u hu
  simp only [attrStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rcases hu with hu | ⟨he, v, hadj, hv⟩ | ⟨ha, hall⟩
  · exact Or.inl (h hu)
  · exact Or.inr (Or.inl ⟨he, v, hadj, h hv⟩)
  · exact Or.inr (Or.inr ⟨ha, fun v hadj => h (hall v hadj)⟩)

theorem attrIter_mono_step (S : Finset (Fin G.numVerts)) {i j : ℕ} (hij : i ≤ j) :
    G.attrIter S i ⊆ G.attrIter S j := by
  induction hij with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (G.subset_attrStep _)

theorem attrIter_mono_set {S T : Finset (Fin G.numVerts)} (h : S ⊆ T) (i : ℕ) :
    G.attrIter S i ⊆ G.attrIter T i := by
  induction i with
  | zero => exact h
  | succ i ih => exact G.attrStep_mono ih

theorem subset_attr (S : Finset (Fin G.numVerts)) : S ⊆ G.attr S :=
  G.attrIter_mono_step S (Nat.zero_le _)

theorem attr_mono {S T : Finset (Fin G.numVerts)} (h : S ⊆ T) : G.attr S ⊆ G.attr T :=
  G.attrIter_mono_set h G.numVerts

private theorem attrIter_stabilizes_of_eq (S : Finset (Fin G.numVerts)) {i : ℕ}
    (heq : G.attrIter S (i + 1) = G.attrIter S i) (k : ℕ) :
    G.attrIter S (i + k) = G.attrIter S i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, attrIter, ih, ← attrIter, heq]

private theorem exists_le_numVerts_attrIter_eq (S : Finset (Fin G.numVerts)) :
    ∃ i ≤ G.numVerts, G.attrIter S (i + 1) = G.attrIter S i := by
  by_contra h
  push Not at h
  have hcard : ∀ i ≤ G.numVerts + 1, i ≤ (G.attrIter S i).card := by
    intro i hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hss : G.attrIter S i ⊂ G.attrIter S (i + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨G.subset_attrStep _, Ne.symm (h i (by omega))⟩
      have hlt := Finset.card_lt_card hss
      have := ih (by omega)
      omega
  have hle : (G.attrIter S (G.numVerts + 1)).card ≤ G.numVerts := by
    calc (G.attrIter S (G.numVerts + 1)).card
        ≤ (Finset.univ : Finset (Fin G.numVerts)).card := Finset.card_le_univ _
      _ = G.numVerts := Fintype.card_fin G.numVerts
  have := hcard (G.numVerts + 1) le_rfl
  omega

/-- The Eve-attractor stabilizes by step `|V|`: `Attr_Eve^{|V|+1}(S) = Attr_Eve^{|V|}(S)`. -/
theorem attrStep_attr (S : Finset (Fin G.numVerts)) : G.attrStep (G.attr S) = G.attr S := by
  obtain ⟨i, hi, heq⟩ := G.exists_le_numVerts_attrIter_eq S
  have hN : G.attrIter S G.numVerts = G.attrIter S i := by
    have := G.attrIter_stabilizes_of_eq S heq (G.numVerts - i)
    rwa [Nat.add_sub_cancel' hi] at this
  have hN1 : G.attrIter S (G.numVerts + 1) = G.attrIter S i := by
    have := G.attrIter_stabilizes_of_eq S heq (G.numVerts - i + 1)
    rwa [show i + (G.numVerts - i + 1) = G.numVerts + 1 by omega] at this
  exact hN1.trans hN.symm

theorem attrIter_subset_attr (S : Finset (Fin G.numVerts)) (i : ℕ) :
    G.attrIter S i ⊆ G.attr S := by
  by_cases hi : i ≤ G.numVerts
  · exact G.attrIter_mono_step S hi
  · obtain ⟨j, hj, heq⟩ := G.exists_le_numVerts_attrIter_eq S
    have h1 : G.attrIter S i = G.attrIter S j := by
      have := G.attrIter_stabilizes_of_eq S heq (i - j)
      rwa [Nat.add_sub_cancel' (by omega)] at this
    have h2 : G.attrIter S G.numVerts = G.attrIter S j := by
      have := G.attrIter_stabilizes_of_eq S heq (G.numVerts - j)
      rwa [Nat.add_sub_cancel' hj] at this
    rw [attr, h1, h2]

theorem mem_attr_iff_exists_attrIter {S : Finset (Fin G.numVerts)} {u : Fin G.numVerts} :
    u ∈ G.attr S ↔ ∃ i, u ∈ G.attrIter S i :=
  ⟨fun h => ⟨G.numVerts, h⟩, fun ⟨i, hi⟩ => G.attrIter_subset_attr S i hi⟩

theorem attr_idem (S : Finset (Fin G.numVerts)) : G.attr (G.attr S) = G.attr S := by
  have hstep : ∀ k, G.attrIter (G.attr S) k = G.attr S := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [attrIter, ih, G.attrStep_attr]
  exact hstep G.numVerts

theorem attr_empty : G.attr ∅ = ∅ := by
  have hstep : ∀ k, G.attrIter ∅ k = ∅ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      ext u
      simp only [attrIter, ih, attrStep, Finset.empty_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, and_false, exists_false,
        false_or, iff_false, not_and]
      intro _ hall
      obtain ⟨v, hv⟩ := G.deadlockFree u
      exact hall v hv
  exact hstep G.numVerts

theorem attr_univ : G.attr Finset.univ = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun u => G.subset_attr Finset.univ (Finset.mem_univ u)

/-- Closure of `Attr_Eve(S)` under Eve choices: if `u ∈ V_Eve` has an edge into `Attr_Eve(S)`,
then `u ∈ Attr_Eve(S)`. -/
theorem mem_attr_of_isEve_edge {S : Finset (Fin G.numVerts)} {u v : Fin G.numVerts}
    (hu : G.isEve u = true) (hadj : G.adj u v = true) (hv : v ∈ G.attr S) :
    u ∈ G.attr S := by
  rw [← G.attrStep_attr S]
  simp only [attrStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr (Or.inl ⟨hu, v, hadj, hv⟩)

/-- Closure of `Attr_Eve(S)` under Adam vertices: if `u ∈ V_Adam` has all successors in
`Attr_Eve(S)`, then `u ∈ Attr_Eve(S)`. -/
theorem mem_attr_of_isAdam_forall {S : Finset (Fin G.numVerts)} {u : Fin G.numVerts}
    (hu : G.isEve u = false) (hall : ∀ v, G.adj u v = true → v ∈ G.attr S) :
    u ∈ G.attr S := by
  rw [← G.attrStep_attr S]
  simp only [attrStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr ⟨hu, hall⟩)

/-- Safety escape for Adam outside `Attr_Eve(S)`: every Adam vertex outside `Attr_Eve(S)` has
a successor outside `Attr_Eve(S)`. -/
theorem exists_notMem_attr_of_isAdam {S : Finset (Fin G.numVerts)} {u : Fin G.numVerts}
    (hu : u ∉ G.attr S) (ha : G.isEve u = false) :
    ∃ v, G.adj u v = true ∧ v ∉ G.attr S := by
  by_contra h
  push Not at h
  exact hu (G.mem_attr_of_isAdam_forall ha h)

/-- Safety trap for Eve outside `Attr_Eve(S)`: every successor of an Eve vertex outside
`Attr_Eve(S)` stays outside `Attr_Eve(S)`. -/
theorem notMem_attr_of_isEve_edge {S : Finset (Fin G.numVerts)} {u v : Fin G.numVerts}
    (hu : u ∉ G.attr S) (he : G.isEve u = true) (hadj : G.adj u v = true) :
    v ∉ G.attr S :=
  fun hv => hu (G.mem_attr_of_isEve_edge he hadj hv)

/-- Attractor rank `i_u`: the least `i` such that `u ∈ Attr_Eve^i(S)` (defined when `u ∈ Attr(S)`).
-/
noncomputable def attrRank (S : Finset (Fin G.numVerts)) (u : Fin G.numVerts)
    (hu : u ∈ G.attr S) : ℕ := by
  classical
  exact Nat.find (G.mem_attr_iff_exists_attrIter.mp hu)

/-- A vertex `u ∈ Attr_Eve(S)` lies in the `attrRank`-th attractor iterate. -/
theorem mem_attrIter_attrRank {S : Finset (Fin G.numVerts)} {u : Fin G.numVerts}
    (hu : u ∈ G.attr S) : u ∈ G.attrIter S (G.attrRank S u hu) := by
  classical
  exact Nat.find_spec (G.mem_attr_iff_exists_attrIter.mp hu)

/-- A vertex `u ∈ Attr_Eve(S)` does not lie in any strictly earlier attractor iterate than
`attrRank`. -/
theorem notMem_attrIter_lt_attrRank {S : Finset (Fin G.numVerts)} {u : Fin G.numVerts}
    (hu : u ∈ G.attr S) {j : ℕ} (hj : j < G.attrRank S u hu) : u ∉ G.attrIter S j := by
  classical
  exact Nat.find_min (G.mem_attr_iff_exists_attrIter.mp hu) hj

/-- Memoryless Eve attractor strategy forcing the play into `S` from every vertex in
`Attr_Eve(S)` (`main.tex:261–263`). -/
noncomputable def attrEveStrategy (S : Finset (Fin G.numVerts)) : G.EveStrategy := by
  classical
  refine G.eveStrategyOfPositional (fun u => ?_) (fun u he => ?_)
  · by_cases hu : u ∈ G.attr S
    · by_cases h0 : G.attrRank S u hu = 0
      · exact (G.deadlockFree u).choose
      · have hmem := G.mem_attrIter_attrRank hu
        have hprev : u ∉ G.attrIter S (G.attrRank S u hu - 1) :=
          G.notMem_attrIter_lt_attrRank hu (by omega)
        have hstep : u ∈ G.attrStep (G.attrIter S (G.attrRank S u hu - 1)) := by
          have heq : (G.attrRank S u hu - 1).succ = G.attrRank S u hu := by omega
          rw [← attrIter, heq]
          exact hmem
        by_cases he : G.isEve u = true
        · have hex : ∃ v, G.adj u v = true ∧ v ∈ G.attrIter S (G.attrRank S u hu - 1) := by
            simp only [attrStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, hprev, false_or, he, Bool.true_eq_false, false_and, or_false] at hstep
            exact hstep
          exact hex.choose
        · exact (G.deadlockFree u).choose
    · exact (G.deadlockFree u).choose
  · by_cases hu : u ∈ G.attr S
    · simp only [hu, ↓reduceDIte]
      by_cases h0 : G.attrRank S u hu = 0
      · simp only [h0, ↓reduceDIte]
        exact (G.deadlockFree u).choose_spec
      · simp only [h0, ↓reduceDIte, he]
        have hmem := G.mem_attrIter_attrRank hu
        have hprev : u ∉ G.attrIter S (G.attrRank S u hu - 1) :=
          G.notMem_attrIter_lt_attrRank hu (by omega)
        have hstep : u ∈ G.attrStep (G.attrIter S (G.attrRank S u hu - 1)) := by
          have heq : (G.attrRank S u hu - 1).succ = G.attrRank S u hu := by omega
          rw [← attrIter, heq]
          exact hmem
        have hex : ∃ v, G.adj u v = true ∧ v ∈ G.attrIter S (G.attrRank S u hu - 1) := by
          simp only [attrStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, hprev, false_or, he, Bool.true_eq_false, false_and, or_false] at hstep
          exact hstep
        exact hex.choose_spec.1
    · simp only [hu, ↓reduceDIte]
      exact (G.deadlockFree u).choose_spec

/-- Memoryless Adam safety strategy keeping any play starting outside `Attr_Eve(S)` outside
`Attr_Eve(S)` forever. -/
noncomputable def attrAdamSafetyStrategy (S : Finset (Fin G.numVerts)) : G.AdamStrategy := by
  classical
  refine G.adamStrategyOfPositional (fun u => ?_) (fun u ha => ?_)
  · by_cases hu : u ∈ G.attr S
    · exact (G.deadlockFree u).choose
    · by_cases ha : G.isEve u = false
      · exact (G.exists_notMem_attr_of_isAdam hu ha).choose
      · exact (G.deadlockFree u).choose
  · by_cases hu : u ∈ G.attr S
    · simp only [hu, ↓reduceDIte]
      exact (G.deadlockFree u).choose_spec
    · simp only [hu, ↓reduceDIte, ha]
      exact (G.exists_notMem_attr_of_isAdam hu ha).choose_spec.1

/-- From an Adam vertex outside `Attr_Eve(S)`, `attrAdamSafetyStrategy S` picks a successor
outside `Attr_Eve(S)`. -/
theorem attrAdamSafetyStrategy_notMem_attr {S : Finset (Fin G.numVerts)}
    {h : List (Fin G.numVerts)} {u : Fin G.numVerts}
    (hu : u ∉ G.attr S) (ha : G.isEve u = false) :
    (G.attrAdamSafetyStrategy S).move h u ∉ G.attr S := by
  classical
  simp only [attrAdamSafetyStrategy, adamStrategyOfPositional, hu, ha, ↓reduceDIte]
  exact (G.exists_notMem_attr_of_isAdam hu ha).choose_spec.2

/-- One step under `attrEveStrategy S` strictly decreases the attractor rank unless already in `S`.
-/
theorem attrEveStrategy_step_rank {S : Finset (Fin G.numVerts)} {u : Fin G.numVerts}
    (hu : u ∈ G.attr S) (hnot : u ∉ S) (h : List (Fin G.numVerts)) (τ : G.AdamStrategy) :
    let v := if G.isEve u then (G.attrEveStrategy S).move h u else τ.move h u
    ∃ hv : v ∈ G.attr S, G.attrRank S v hv < G.attrRank S u hu := by
  classical
  have hpos : G.attrRank S u hu ≠ 0 := by
    intro h0
    have := G.mem_attrIter_attrRank hu
    rw [h0, attrIter] at this
    exact hnot this
  have hprev : u ∉ G.attrIter S (G.attrRank S u hu - 1) :=
    G.notMem_attrIter_lt_attrRank hu (by omega)
  have hstep : u ∈ G.attrStep (G.attrIter S (G.attrRank S u hu - 1)) := by
    have := G.mem_attrIter_attrRank hu
    rwa [← Nat.sub_add_cancel (show 1 ≤ G.attrRank S u hu by omega), attrIter] at this
  cases he : G.isEve u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hall : ∀ v, G.adj u v = true → v ∈ G.attrIter S (G.attrRank S u hu - 1) := by
      simp only [attrStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, hprev, false_or, he, Bool.false_eq_true, false_and, true_and] at hstep
      exact hstep
    have hv_iter : τ.move h u ∈ G.attrIter S (G.attrRank S u hu - 1) := hall _ (τ.valid h u he)
    have hv : τ.move h u ∈ G.attr S := G.attrIter_subset_attr S _ hv_iter
    refine ⟨hv, ?_⟩
    have hle : G.attrRank S (τ.move h u) hv ≤ G.attrRank S u hu - 1 :=
      Nat.find_min' _ hv_iter
    omega
  · simp only [↓reduceIte]
    have hex : ∃ v, G.adj u v = true ∧ v ∈ G.attrIter S (G.attrRank S u hu - 1) := by
      simp only [attrStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, hprev, false_or, he, Bool.true_eq_false, false_and, or_false] at hstep
      exact hstep
    have hmove : (G.attrEveStrategy S).move h u = hex.choose := by
      simp [attrEveStrategy, eveStrategyOfPositional, hu, hpos, he]
    have hv_iter : (G.attrEveStrategy S).move h u ∈ G.attrIter S (G.attrRank S u hu - 1) := by
      rw [hmove]; exact hex.choose_spec.2
    have hv : (G.attrEveStrategy S).move h u ∈ G.attr S := G.attrIter_subset_attr S _ hv_iter
    refine ⟨hv, ?_⟩
    have hle : G.attrRank S ((G.attrEveStrategy S).move h u) hv ≤ G.attrRank S u hu - 1 :=
      Nat.find_min' _ hv_iter
    omega

/-- From any `u₀ ∈ Attr_Eve(S)`, `attrEveStrategy S` forces every play into `S` within at most
`attrRank S u₀` steps (hence within `|V|` steps). -/
theorem attrEveStrategy_visits_within {S : Finset (Fin G.numVerts)} {u₀ : Fin G.numVerts}
    (hu₀ : u₀ ∈ G.attr S) (τ : G.AdamStrategy) :
    ∃ j ≤ G.numVerts, G.play (G.attrEveStrategy S) τ u₀ j ∈ S := by
  have hgen : ∀ r (k : ℕ) (hk : G.play (G.attrEveStrategy S) τ u₀ k ∈ G.attr S),
      G.attrRank S _ hk ≤ r →
      ∃ j, k ≤ j ∧ j ≤ k + r ∧ G.play (G.attrEveStrategy S) τ u₀ j ∈ S := by
    intro r
    induction r with
    | zero =>
      intro k hk hr
      have h0 : G.attrRank S _ hk = 0 := Nat.eq_zero_of_le_zero hr
      have hmem := G.mem_attrIter_attrRank hk
      rw [h0, attrIter] at hmem
      exact ⟨k, le_rfl, le_rfl, hmem⟩
    | succ r ih =>
      intro k hk hr
      by_cases hS : G.play (G.attrEveStrategy S) τ u₀ k ∈ S
      · exact ⟨k, le_rfl, Nat.le_add_right _ _, hS⟩
      · obtain ⟨hk1, hlt⟩ := G.attrEveStrategy_step_rank hk hS
          (G.playPrefix (G.attrEveStrategy S) τ u₀ k).1 τ
        have hlt' : G.attrRank S (G.play (G.attrEveStrategy S) τ u₀ (k + 1)) hk1 <
            G.attrRank S _ hk := hlt
        obtain ⟨j, hkj, hjle, hjS⟩ := ih (k + 1) hk1 (by omega)
        exact ⟨j, by omega, by omega, hjS⟩
  have hr0 : G.attrRank S u₀ hu₀ ≤ G.numVerts := by
    classical
    exact Nat.find_min' _ hu₀
  obtain ⟨j, -, hjle, hjS⟩ := hgen G.numVerts 0 hu₀ hr0
  exact ⟨j, by omega, hjS⟩

/-- Outside `Attr_Eve(S)`, `attrAdamSafetyStrategy S` keeps every play outside `Attr_Eve(S)`
(and hence outside `S`) forever. -/
theorem attrAdamSafetyStrategy_avoids {S : Finset (Fin G.numVerts)} {u₀ : Fin G.numVerts}
    (hu₀ : u₀ ∉ G.attr S) (σ : G.EveStrategy) (k : ℕ) :
    G.play σ (G.attrAdamSafetyStrategy S) u₀ k ∉ G.attr S := by
  induction k with
  | zero => exact hu₀
  | succ k ih =>
    rw [play_succ]
    set u := G.play σ (G.attrAdamSafetyStrategy S) u₀ k
    set hist := (G.playPrefix σ (G.attrAdamSafetyStrategy S) u₀ k).1
    cases he : G.isEve u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hmove : (G.attrAdamSafetyStrategy S).move hist u =
          (G.exists_notMem_attr_of_isAdam ih he).choose := by
        simp [attrAdamSafetyStrategy, adamStrategyOfPositional, ih, he]
      rw [hmove]
      exact (G.exists_notMem_attr_of_isAdam ih he).choose_spec.2
    · simp only [↓reduceIte]
      exact G.notMem_attr_of_isEve_edge ih he (σ.valid _ _ he)

/-- **Fundamental Attractor Theorem (`main.tex:252–264`)**: Eve has a winning strategy to reach
`S` from `u₀` if and only if `u₀ ∈ Attr_Eve(S)`. -/
theorem mem_attr_iff_evWinsReachFrom {S : Finset (Fin G.numVerts)} {u₀ : Fin G.numVerts} :
    u₀ ∈ G.attr S ↔ G.EvWinsReachFrom u₀ S := by
  constructor
  · intro hu₀
    refine ⟨G.attrEveStrategy S, fun τ => ?_⟩
    obtain ⟨j, -, hj⟩ := G.attrEveStrategy_visits_within hu₀ τ
    exact ⟨j, hj⟩
  · rintro ⟨σ, hσ⟩
    by_contra hu₀
    obtain ⟨j, hj⟩ := hσ (G.attrAdamSafetyStrategy S)
    exact G.attrAdamSafetyStrategy_avoids hu₀ σ j (G.subset_attr S hj)

/-- If `u` can reach `S` via Eve's attractor, and `S ⊆ Attr_Eve(T)`, then `u ∈ Attr_Eve(T)`. -/
theorem mem_attr_trans {S T : Finset (Fin G.numVerts)} {u : Fin G.numVerts}
    (hu : u ∈ G.attr S) (hST : S ⊆ G.attr T) : u ∈ G.attr T := by
  have := G.attr_mono hST hu
  rwa [G.attr_idem] at this

/-! ### One-Player Games: Eve-Only and Adam-Only Characterizations -/

/-- Construct an Eve strategy that follows a prescribed infinite path `π` starting at `u₀`
(for one-player Eve games). -/
noncomputable def eveStrategyOfPath {u₀ : Fin G.numVerts} {π : ℕ → Fin G.numVerts}
    (hπ : G.IsPathFrom u₀ π) : G.EveStrategy := by
  classical
  refine ⟨fun h u => if h.length < G.numVerts ∨ True then
    if hu : u = π h.length then π (h.length + 1) else (G.deadlockFree u).choose
    else (G.deadlockFree u).choose, fun h u _ => ?_⟩
  simp only [or_true, ↓reduceIte]
  split_ifs with hu
  · subst hu; exact hπ.2 h.length
  · exact (G.deadlockFree u).choose_spec

/-- Construct an Adam strategy that follows a prescribed infinite path `π` starting at `u₀`
(for one-player Adam games). -/
noncomputable def adamStrategyOfPath {u₀ : Fin G.numVerts} {π : ℕ → Fin G.numVerts}
    (hπ : G.IsPathFrom u₀ π) : G.AdamStrategy := by
  classical
  refine ⟨fun h u => if u = π h.length then π (h.length + 1) else (G.deadlockFree u).choose,
    fun h u _ => ?_⟩
  split_ifs with hu
  · subst hu; exact hπ.2 h.length
  · exact (G.deadlockFree u).choose_spec

theorem play_eveStrategyOfPath (hEve : G.IsEveOnly) {u₀ : Fin G.numVerts}
    {π : ℕ → Fin G.numVerts} (hπ : G.IsPathFrom u₀ π) (τ : G.AdamStrategy) (k : ℕ) :
    G.play (G.eveStrategyOfPath hπ) τ u₀ k = π k := by
  induction k with
  | zero => exact hπ.1.symm
  | succ k ih =>
    simp only [play_succ, hEve _, ↓reduceIte, ih]
    simp [eveStrategyOfPath, playPrefix_fst_length]

theorem play_adamStrategyOfPath (hAdam : G.IsAdamOnly) {u₀ : Fin G.numVerts}
    {π : ℕ → Fin G.numVerts} (hπ : G.IsPathFrom u₀ π) (σ : G.EveStrategy) (k : ℕ) :
    G.play σ (G.adamStrategyOfPath hπ) u₀ k = π k := by
  induction k with
  | zero => exact hπ.1.symm
  | succ k ih =>
    simp only [play_succ, hAdam _, Bool.false_eq_true, ↓reduceIte, ih]
    simp [adamStrategyOfPath, playPrefix_fst_length]

/-- In a one-player Eve game, the play is independent of Adam's strategy. -/
theorem play_eq_of_isEveOnly (hEve : G.IsEveOnly) (σ : G.EveStrategy)
    (τ₁ τ₂ : G.AdamStrategy) (u₀ : Fin G.numVerts) (k : ℕ) :
    G.playPrefix σ τ₁ u₀ k = G.playPrefix σ τ₂ u₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [playPrefix, ih, hEve _, ite_true]

/-- In a one-player Adam game, the play is independent of Eve's strategy. -/
theorem play_eq_of_isAdamOnly (hAdam : G.IsAdamOnly) (σ₁ σ₂ : G.EveStrategy)
    (τ : G.AdamStrategy) (u₀ : Fin G.numVerts) (k : ℕ) :
    G.playPrefix σ₁ τ u₀ k = G.playPrefix σ₂ τ u₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [playPrefix, ih, hAdam _, Bool.false_eq_true, ite_false]

/-- **One-player Eve equivalence (`main.tex:656`)**: when Eve controls all vertices, `MaxGenReach`
and `MaxGenReachPromise` are equivalent. -/
theorem evWinsMaxGenReach_iff_promise_of_isEveOnly (hEve : G.IsEveOnly)
    (u₀ : Fin G.numVerts) (k : ℕ) :
    G.EvWinsMaxGenReachFrom u₀ k ↔ G.EvWinsMaxGenReachPromiseFrom u₀ k := by
  refine ⟨?_, G.evWinsMaxGenReach_of_promise⟩
  rintro ⟨σ, hσ⟩
  let τ₀ := G.defaultAdamStrategy
  refine ⟨G.visitedTargets (G.play σ τ₀ u₀),
    fun F hF => (G.mem_visitedTargets.mp hF).1, hσ τ₀, σ, fun τ F hF => ?_⟩
  obtain ⟨j, hj⟩ := (G.mem_visitedTargets.mp hF).2
  refine ⟨j, ?_⟩
  have heq : G.play σ τ u₀ j = G.play σ τ₀ u₀ j :=
    congrArg Prod.snd (G.play_eq_of_isEveOnly hEve σ τ τ₀ u₀ j)
  rwa [heq]

/-- In a one-player Eve game, Eve wins `MaxGenReach(G, k)` from `u₀` iff there exists an infinite
path from `u₀` visiting at least `k` target sets. -/
theorem evWinsMaxGenReach_iff_exists_path_of_isEveOnly (hEve : G.IsEveOnly)
    (u₀ : Fin G.numVerts) (k : ℕ) :
    G.EvWinsMaxGenReachFrom u₀ k ↔
      ∃ π : ℕ → Fin G.numVerts, G.IsPathFrom u₀ π ∧ k ≤ (G.visitedTargets π).card := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨G.play σ G.defaultAdamStrategy u₀, G.isPathFrom_play _ _ _, hσ G.defaultAdamStrategy⟩
  · rintro ⟨π, hπ, hcard⟩
    refine ⟨G.eveStrategyOfPath hπ, fun τ => ?_⟩
    have hfun : G.play (G.eveStrategyOfPath hπ) τ u₀ = π :=
      funext (G.play_eveStrategyOfPath hEve hπ τ)
    rwa [hfun]

/-- In a one-player Adam game, Eve wins `GenReach` from `u₀` iff `u₀ ∈ Attr_Eve(F)` for every
target set `F ∈ F` (`main.tex:544`). -/
theorem evWinsGenReachFamily_iff_forall_mem_attr_of_isAdamOnly (hAdam : G.IsAdamOnly)
    (u₀ : Fin G.numVerts) (F' : Finset (Finset (Fin G.numVerts))) :
    G.EvWinsGenReachFamilyFrom u₀ F' ↔ ∀ F ∈ F', u₀ ∈ G.attr F := by
  constructor
  · rintro ⟨σ, hσ⟩ F hF
    rw [G.mem_attr_iff_evWinsReachFrom]
    exact ⟨σ, fun τ => hσ τ F hF⟩
  · intro hall
    refine ⟨G.defaultEveStrategy, fun τ F hF => ?_⟩
    obtain ⟨σ, hσ⟩ := (G.mem_attr_iff_evWinsReachFrom).mp (hall F hF)
    obtain ⟨j, hj⟩ := hσ τ
    have heq : G.play G.defaultEveStrategy τ u₀ j = G.play σ τ u₀ j :=
      congrArg Prod.snd (G.play_eq_of_isAdamOnly hAdam G.defaultEveStrategy σ τ u₀ j)
    exact ⟨j, heq.symm ▸ hj⟩

/-- In a one-player Adam game, Eve wins `MaxGenReach(G, k)` from `u₀` iff every infinite path from
`u₀` visits at least `k` target sets. -/
theorem evWinsMaxGenReach_iff_forall_path_of_isAdamOnly (hAdam : G.IsAdamOnly)
    (u₀ : Fin G.numVerts) (k : ℕ) :
    G.EvWinsMaxGenReachFrom u₀ k ↔
      ∀ π : ℕ → Fin G.numVerts, G.IsPathFrom u₀ π → k ≤ (G.visitedTargets π).card := by
  constructor
  · rintro ⟨σ, hσ⟩ π hπ
    have hfun : G.play σ (G.adamStrategyOfPath hπ) u₀ = π :=
      funext (G.play_adamStrategyOfPath hAdam hπ σ)
    simpa [hfun] using hσ (G.adamStrategyOfPath hπ)
  · intro hall
    exact ⟨G.defaultEveStrategy, fun τ => hall _ (G.isPathFrom_play _ _ _)⟩

/-! ### Lassos and Remark 1 (`main.tex:545, 647–649`) -/

/-- A finite lasso from `u₀`: a finite walk `seq` of length `m + 1` (with `m ≤ |V|`) starting at
`u₀` and repeating `seq[i] = seq[m]` at some `i < m`. -/
structure Lasso (u₀ : Fin G.numVerts) where
  /-- Length `m` of the lasso walk (`1 ≤ m ≤ |V|`). -/
  len : ℕ
  /-- Loop entry index `i < len`. -/
  loopIdx : ℕ
  /-- `loopIdx < len`. -/
  loopIdx_lt : loopIdx < len
  /-- `len ≤ G.numVerts`. -/
  len_le : len ≤ G.numVerts
  /-- Vertex sequence `v_0, …, v_len`. -/
  vert : Fin (len + 1) → Fin G.numVerts
  /-- Starts at `u₀`. -/
  start_eq : vert ⟨0, Nat.zero_lt_succ _⟩ = u₀
  /-- Every consecutive pair is an edge. -/
  step_adj : ∀ j (hj : j < len), G.adj (vert ⟨j, by omega⟩) (vert ⟨j + 1, by omega⟩) = true
  /-- Loop closes: `v_loopIdx = v_len`. -/
  loop_eq : vert ⟨loopIdx, by omega⟩ = vert ⟨len, Nat.lt_succ_self _⟩

/-- The infinite periodic play obtained by unrolling a lasso forever. -/
@[expose]
def Lasso.unroll {G : GenReachGame} {u₀ : Fin G.numVerts} (L : G.Lasso u₀) (k : ℕ) :
    Fin G.numVerts :=
  if hk : k < L.loopIdx then
    L.vert ⟨k, by have := L.loopIdx_lt; omega⟩
  else
    L.vert ⟨L.loopIdx + (k - L.loopIdx) % (L.len - L.loopIdx), by
      have hpos : 0 < L.len - L.loopIdx := Nat.sub_pos_of_lt L.loopIdx_lt
      have hlt := Nat.mod_lt (k - L.loopIdx) hpos
      omega⟩

theorem Lasso.isPathFrom_unroll {G : GenReachGame} {u₀ : Fin G.numVerts} (L : G.Lasso u₀) :
    G.IsPathFrom u₀ L.unroll := by
  have hpos : 0 < L.len - L.loopIdx := Nat.sub_pos_of_lt L.loopIdx_lt
  constructor
  · unfold Lasso.unroll
    split_ifs with h0
    · exact L.start_eq
    · have hl0 : L.loopIdx = 0 := by omega
      have : (⟨L.loopIdx + (0 - L.loopIdx) % (L.len - L.loopIdx),
          by have := Nat.mod_lt (0 - L.loopIdx) hpos; omega⟩ : Fin (L.len + 1)) =
          ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [hl0])
      rw [this, L.start_eq]
  · intro k
    unfold Lasso.unroll
    by_cases hk : k + 1 < L.loopIdx
    · have hk' : k < L.loopIdx := by omega
      simp only [hk, hk', ↓reduceDIte]
      exact L.step_adj k (by have := L.loopIdx_lt; omega)
    · by_cases hk' : k < L.loopIdx
      · have hkeq : k + 1 = L.loopIdx := by omega
        simp only [hk, hk', ↓reduceDIte]
        have heq : (⟨L.loopIdx + (k + 1 - L.loopIdx) % (L.len - L.loopIdx),
            by have := Nat.mod_lt (k + 1 - L.loopIdx) hpos; omega⟩ : Fin (L.len + 1)) =
            ⟨k + 1, by have := L.loopIdx_lt; omega⟩ := Fin.ext (by simp [hkeq])
        rw [heq]
        exact L.step_adj k (by have := L.loopIdx_lt; omega)
      · simp only [hk, hk', ↓reduceDIte]
        set d := L.len - L.loopIdx
        set r := (k - L.loopIdx) % d
        have hr : r < d := Nat.mod_lt _ hpos
        have hstep := L.step_adj (L.loopIdx + r) (by omega)
        by_cases hwrap : r + 1 < d
        · have hmod : (k + 1 - L.loopIdx) % d = r + 1 := by
            have h1 : k + 1 - L.loopIdx = (k - L.loopIdx) + 1 := by omega
            rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d by omega)]
            exact Nat.mod_eq_of_lt hwrap
          have heq : (⟨L.loopIdx + (k + 1 - L.loopIdx) % d,
              by have := Nat.mod_lt (k + 1 - L.loopIdx) hpos; omega⟩ : Fin (L.len + 1)) =
              ⟨L.loopIdx + r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hstep
        · have hreq : r + 1 = d := by omega
          have hmod : (k + 1 - L.loopIdx) % d = 0 := by
            have h1 : k + 1 - L.loopIdx = (k - L.loopIdx) + 1 := by omega
            rw [h1, Nat.add_mod]
            by_cases hd1 : d = 1
            · simp [hd1, Nat.mod_one]
            · rw [Nat.mod_eq_of_lt (show 1 < d by omega)]
              change (r + 1) % d = 0
              rw [hreq, Nat.mod_self]
          have hlast : (⟨L.loopIdx + r + 1, by omega⟩ : Fin (L.len + 1)) =
              ⟨L.len, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
          have hnext : (⟨L.loopIdx + (k + 1 - L.loopIdx) % d,
              by have := Nat.mod_lt (k + 1 - L.loopIdx) hpos; omega⟩ : Fin (L.len + 1)) =
              ⟨L.loopIdx, by have := L.loopIdx_lt; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hnext, L.loop_eq, ← hlast]
          exact hstep

theorem Lasso.mem_range_unroll_iff {G : GenReachGame} {u₀ : Fin G.numVerts} (L : G.Lasso u₀)
    (v : Fin G.numVerts) :
    (∃ k, L.unroll k = v) ↔ ∃ j : Fin L.len, L.vert ⟨j.val, by omega⟩ = v := by
  have hpos : 0 < L.len - L.loopIdx := Nat.sub_pos_of_lt L.loopIdx_lt
  constructor
  · rintro ⟨k, rfl⟩
    unfold Lasso.unroll
    split_ifs with hk
    · exact ⟨⟨k, hk.trans L.loopIdx_lt⟩, rfl⟩
    · refine ⟨⟨L.loopIdx + (k - L.loopIdx) % (L.len - L.loopIdx), ?_⟩, rfl⟩
      have := Nat.mod_lt (k - L.loopIdx) hpos; omega
  · rintro ⟨⟨j, hj⟩, rfl⟩
    refine ⟨j, ?_⟩
    unfold Lasso.unroll
    split_ifs with hjl
    · rfl
    · congr 1
      apply Fin.ext
      simp only [Nat.mod_eq_of_lt (show j - L.loopIdx < L.len - L.loopIdx by omega)]
      omega

/-- **Simple Lasso Extraction (`main.tex:545, 647–649`)**: every infinite path `π` from `u₀`
contains a simple lasso `L` (with `L.len ≤ |V|`, pairwise distinct vertices `v_0, …, v_{len-1}`)
whose visited vertex set is a subset of `range π`. -/
theorem exists_simple_lasso_of_isPathFrom {u₀ : Fin G.numVerts} {π : ℕ → Fin G.numVerts}
    (hπ : G.IsPathFrom u₀ π) :
    ∃ L : G.Lasso u₀,
      (∀ j₁ j₂ : Fin L.len, L.vert ⟨j₁.val, by omega⟩ = L.vert ⟨j₂.val, by omega⟩ → j₁ = j₂) ∧
      (∀ k, ∃ t < L.len, L.unroll k = π t) := by
  classical
  have hrep : ∃ m ≤ G.numVerts, ∃ i < m, π i = π m := by
    have hcard : Fintype.card (Fin G.numVerts) < Fintype.card (Fin (G.numVerts + 1)) := by
      simp
    obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (G.numVerts + 1) => π j.val) hcard
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.val, Nat.le_of_lt_succ b.isLt, a.val, hlt, hab⟩
    · exact ⟨a.val, Nat.le_of_lt_succ a.isLt, b.val, hgt, hab.symm⟩
  let m := Nat.find hrep
  have hm_spec : m ≤ G.numVerts ∧ ∃ i < m, π i = π m := Nat.find_spec hrep
  have hm_min : ∀ m' < m, ¬ (m' ≤ G.numVerts ∧ ∃ i < m', π i = π m') :=
    fun m' hm' => Nat.find_min hrep hm'
  obtain ⟨i, him, hpi⟩ := hm_spec.2
  let L : G.Lasso u₀ :=
    { len := m
      loopIdx := i
      loopIdx_lt := him
      len_le := hm_spec.1
      vert := fun j => π j.val
      start_eq := hπ.1
      step_adj := fun j _ => hπ.2 j
      loop_eq := hpi }
  refine ⟨L, fun j₁ j₂ hjeq => ?_, fun k => ?_⟩
  · have hj₁ : j₁.val < m := j₁.isLt
    have hj₂ : j₂.val < m := j₂.isLt
    have hle := hm_spec.1
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hm_min j₂.val hj₂ ⟨by omega, j₁.val, hlt, hjeq⟩
    · exact hm_min j₁.val hj₁ ⟨by omega, j₂.val, hgt, hjeq.symm⟩
  · obtain ⟨⟨t, ht⟩, hteq⟩ := (L.mem_range_unroll_iff (L.unroll k)).mp ⟨k, rfl⟩
    exact ⟨t, ht, hteq.symm⟩

/-- **Remark 1 (`main.tex:647–649`)**: in any one-player Adam game, for every play `π` of Adam
there exists a lasso play `L.unroll` (with `L.len ≤ |V|`) visiting a subset of the target sets
visited by `π`; consequently Adam has optimal lasso strategies for `GenReach`, `MaxGenReach`,
and `MaxGenReachPromise`. -/
theorem exists_lasso_visitedTargets_subset {u₀ : Fin G.numVerts} {π : ℕ → Fin G.numVerts}
    (hπ : G.IsPathFrom u₀ π) :
    ∃ L : G.Lasso u₀, G.visitedTargets L.unroll ⊆ G.visitedTargets π := by
  obtain ⟨L, -, hsub⟩ := G.exists_simple_lasso_of_isPathFrom hπ
  refine ⟨L, fun F hF => ?_⟩
  obtain ⟨hFm, k, hk⟩ := G.mem_visitedTargets.mp hF
  obtain ⟨t, -, ht⟩ := hsub k
  exact G.mem_visitedTargets.mpr ⟨hFm, t, ht ▸ hk⟩

/-- In a one-player Adam game, Eve wins `GenReach` from `u₀` iff no lasso from `u₀` avoids some
target set `F ∈ F` (`main.tex:544–545`). -/
theorem evWinsGenReach_iff_no_avoiding_lasso_of_isAdamOnly (hAdam : G.IsAdamOnly)
    (u₀ : Fin G.numVerts) :
    G.EvWinsGenReachFrom u₀ ↔
      ¬ ∃ (i : Fin G.numTargets) (L : G.Lasso u₀),
        ∀ j : Fin L.len, G.targets i (L.vert ⟨j.val, by omega⟩) = false := by
  constructor
  · rintro ⟨σ, hσ⟩ ⟨i, L, havoid⟩
    let τ := G.adamStrategyOfPath L.isPathFrom_unroll
    obtain ⟨k, hk⟩ := hσ τ (G.targetSet i) (G.mem_targetFamily.mpr ⟨i, rfl⟩)
    have heq : G.play σ τ u₀ k = L.unroll k :=
      G.play_adamStrategyOfPath hAdam L.isPathFrom_unroll σ k
    rw [heq, G.mem_targetSet] at hk
    obtain ⟨j, hj⟩ := (L.mem_range_unroll_iff (L.unroll k)).mp ⟨k, rfl⟩
    rw [← hj] at hk
    exact Bool.noConfusion ((havoid j).symm.trans hk)
  · intro hno
    rw [EvWinsGenReachFrom, G.evWinsGenReachFamily_iff_forall_mem_attr_of_isAdamOnly hAdam]
    intro F hF
    obtain ⟨i, rfl⟩ := G.mem_targetFamily.mp hF
    by_contra hu₀
    let τ := G.attrAdamSafetyStrategy (G.targetSet i)
    have hpath := G.isPathFrom_play G.defaultEveStrategy τ u₀
    obtain ⟨L, -, hsub⟩ := G.exists_simple_lasso_of_isPathFrom hpath
    apply hno
    refine ⟨i, L, fun j => Bool.eq_false_iff.mpr fun ht => ?_⟩
    obtain ⟨k, hk⟩ := (L.mem_range_unroll_iff (L.vert ⟨j.val, by omega⟩)).mpr ⟨j, rfl⟩
    obtain ⟨t, -, ht'⟩ := hsub k
    have hmem : G.play G.defaultEveStrategy τ u₀ t ∈ G.targetSet i := by
      rw [← ht', hk, G.mem_targetSet]; exact ht
    exact G.attrAdamSafetyStrategy_avoids hu₀ G.defaultEveStrategy t (G.subset_attr _ hmem)

/-- In a one-player Adam game, Eve wins `MaxGenReach(G, k)` from `u₀` iff every lasso from `u₀`
visits at least `k` target sets (`main.tex:647–649, 701`). -/
theorem evWinsMaxGenReach_iff_forall_lasso_of_isAdamOnly (hAdam : G.IsAdamOnly)
    (u₀ : Fin G.numVerts) (k : ℕ) :
    G.EvWinsMaxGenReachFrom u₀ k ↔
      ∀ L : G.Lasso u₀, k ≤ (G.visitedTargets L.unroll).card := by
  rw [G.evWinsMaxGenReach_iff_forall_path_of_isAdamOnly hAdam]
  refine ⟨fun h L => h L.unroll L.isPathFrom_unroll, fun h π hπ => ?_⟩
  obtain ⟨L, hsub⟩ := G.exists_lasso_visitedTargets_subset hπ
  exact (h L).trans (Finset.card_le_card hsub)

end GenReachGame

/-! ### Decision Problems -/

/-- `GenReach`: two-player generalised reachability games won by Eve. -/
@[expose]
def GenReach : Set GenReachGame :=
  {G | G.EvWinsGenReach}

/-- `GenReach` restricted to games where every target set has size `3`. -/
@[expose]
def GenReachSizeThree : Set GenReachGame :=
  {G | G.AllTargetsCard 3 ∧ G.EvWinsGenReach}

/-- `GenReach` restricted to games where every target set is a singleton. -/
@[expose]
def GenReachSingleton : Set GenReachGame :=
  {G | G.AllTargetsSingleton ∧ G.EvWinsGenReach}

/-- `GenReach` restricted to games where at most one target set is non-singleton
(Theorem 3, `thm:genReachSingletons`). -/
@[expose]
def GenReachAllButOneSingleton : Set GenReachGame :=
  {G | G.nonSingletonTargets.card ≤ 1 ∧ G.EvWinsGenReach}

/-- One-player Adam `GenReach` (Theorem 5). -/
@[expose]
def AdamGenReach : Set GenReachGame :=
  {G | G.IsAdamOnly ∧ G.EvWinsGenReach}

/-- One-player Adam `GenReach` with a single target set (`|F| = 1`, Theorem 5). -/
@[expose]
def AdamGenReachOneTarget : Set GenReachGame :=
  {G | G.IsAdamOnly ∧ G.targetFamily.card = 1 ∧ G.EvWinsGenReach}

/-- `MaxGenReach`: two-player maximum generalised reachability. -/
@[expose]
def MaxGenReach : Set MaxGenReachInstance :=
  {x | x.game.EvWinsMaxGenReach x.threshold}

/-- `MaxGenReach` restricted to target sets of size `2` (Theorem 9(1)). -/
@[expose]
def MaxGenReachSizeTwo : Set MaxGenReachInstance :=
  {x | x.game.AllTargetsCard 2 ∧ x.game.EvWinsMaxGenReach x.threshold}

/-- `MaxGenReach` restricted to singleton target sets (Theorem 9(2)). -/
@[expose]
def MaxGenReachSingleton : Set MaxGenReachInstance :=
  {x | x.game.AllTargetsSingleton ∧ x.game.EvWinsMaxGenReach x.threshold}

/-- One-player Eve `MaxGenReach` (Theorem 6, `thm:maxgrev`). -/
@[expose]
def EveMaxGenReach : Set MaxGenReachInstance :=
  {x | x.game.IsEveOnly ∧ x.game.EvWinsMaxGenReach x.threshold}

/-- One-player Eve `MaxGenReach` with singleton target sets (Theorem 6(1)). -/
@[expose]
def EveMaxGenReachSingleton : Set MaxGenReachInstance :=
  {x | x.game.IsEveOnly ∧ x.game.AllTargetsSingleton ∧ x.game.EvWinsMaxGenReach x.threshold}

/-- One-player Eve `MaxGenReach` with target sets of size `2` (Theorem 6(2)). -/
@[expose]
def EveMaxGenReachSizeTwo : Set MaxGenReachInstance :=
  {x | x.game.IsEveOnly ∧ x.game.AllTargetsCard 2 ∧ x.game.EvWinsMaxGenReach x.threshold}

/-- One-player Adam `MaxGenReach` (Theorem 7, `thm:maxgrad`). -/
@[expose]
def AdamMaxGenReach : Set MaxGenReachInstance :=
  {x | x.game.IsAdamOnly ∧ x.game.EvWinsMaxGenReach x.threshold}

/-- One-player Adam `MaxGenReach` with singleton target sets (Theorem 7(1)). -/
@[expose]
def AdamMaxGenReachSingleton : Set MaxGenReachInstance :=
  {x | x.game.IsAdamOnly ∧ x.game.AllTargetsSingleton ∧ x.game.EvWinsMaxGenReach x.threshold}

/-- One-player Adam `MaxGenReach` with target sets of size `2` (Theorem 7(2)). -/
@[expose]
def AdamMaxGenReachSizeTwo : Set MaxGenReachInstance :=
  {x | x.game.IsAdamOnly ∧ x.game.AllTargetsCard 2 ∧ x.game.EvWinsMaxGenReach x.threshold}

/-- `MaxGenReachPromise`: two-player maximum generalised reachability with pledge. -/
@[expose]
def MaxGenReachPromise : Set MaxGenReachInstance :=
  {x | x.game.EvWinsMaxGenReachPromise x.threshold}

/-- One-player Adam `MaxGenReachPromise` (Theorem 8, `thm:maxgrprad`). -/
@[expose]
def AdamMaxGenReachPromise : Set MaxGenReachInstance :=
  {x | x.game.IsAdamOnly ∧ x.game.EvWinsMaxGenReachPromise x.threshold}

/-- Two-player `MaxGenReachPromise` with singleton target sets (Theorem 10(1)). -/
@[expose]
def MaxGenReachPromiseSingleton : Set MaxGenReachInstance :=
  {x | x.game.AllTargetsSingleton ∧ x.game.EvWinsMaxGenReachPromise x.threshold}

/-- Two-player `MaxGenReachPromise` with target sets of size `3` (Theorem 10(2)). -/
@[expose]
def MaxGenReachPromiseSizeThree : Set MaxGenReachInstance :=
  {x | x.game.AllTargetsCard 3 ∧ x.game.EvWinsMaxGenReachPromise x.threshold}

theorem mem_GenReach_iff {G : GenReachGame} : G ∈ GenReach ↔ G.EvWinsGenReach := Iff.rfl

theorem mem_GenReachSizeThree_iff {G : GenReachGame} :
    G ∈ GenReachSizeThree ↔ G.AllTargetsCard 3 ∧ G.EvWinsGenReach := Iff.rfl

theorem mem_GenReachSingleton_iff {G : GenReachGame} :
    G ∈ GenReachSingleton ↔ G.AllTargetsSingleton ∧ G.EvWinsGenReach := Iff.rfl

theorem mem_GenReachAllButOneSingleton_iff {G : GenReachGame} :
    G ∈ GenReachAllButOneSingleton ↔ G.nonSingletonTargets.card ≤ 1 ∧ G.EvWinsGenReach := Iff.rfl

theorem mem_AdamGenReach_iff {G : GenReachGame} :
    G ∈ AdamGenReach ↔ G.IsAdamOnly ∧ G.EvWinsGenReach := Iff.rfl

theorem mem_AdamGenReachOneTarget_iff {G : GenReachGame} :
    G ∈ AdamGenReachOneTarget ↔ G.IsAdamOnly ∧ G.targetFamily.card = 1 ∧ G.EvWinsGenReach := Iff.rfl

theorem mem_MaxGenReach_iff {x : MaxGenReachInstance} :
    x ∈ MaxGenReach ↔ x.game.EvWinsMaxGenReach x.threshold := Iff.rfl

theorem mem_MaxGenReachSizeTwo_iff {x : MaxGenReachInstance} :
    x ∈ MaxGenReachSizeTwo ↔ x.game.AllTargetsCard 2 ∧ x.game.EvWinsMaxGenReach x.threshold :=
  Iff.rfl

theorem mem_MaxGenReachSingleton_iff {x : MaxGenReachInstance} :
    x ∈ MaxGenReachSingleton ↔ x.game.AllTargetsSingleton ∧ x.game.EvWinsMaxGenReach x.threshold :=
  Iff.rfl

theorem mem_EveMaxGenReach_iff {x : MaxGenReachInstance} :
    x ∈ EveMaxGenReach ↔ x.game.IsEveOnly ∧ x.game.EvWinsMaxGenReach x.threshold := Iff.rfl

theorem mem_EveMaxGenReachSingleton_iff {x : MaxGenReachInstance} :
    x ∈ EveMaxGenReachSingleton ↔
      x.game.IsEveOnly ∧ x.game.AllTargetsSingleton ∧ x.game.EvWinsMaxGenReach x.threshold :=
  Iff.rfl

theorem mem_EveMaxGenReachSizeTwo_iff {x : MaxGenReachInstance} :
    x ∈ EveMaxGenReachSizeTwo ↔
      x.game.IsEveOnly ∧ x.game.AllTargetsCard 2 ∧ x.game.EvWinsMaxGenReach x.threshold := Iff.rfl

theorem mem_AdamMaxGenReach_iff {x : MaxGenReachInstance} :
    x ∈ AdamMaxGenReach ↔ x.game.IsAdamOnly ∧ x.game.EvWinsMaxGenReach x.threshold := Iff.rfl

theorem mem_AdamMaxGenReachSingleton_iff {x : MaxGenReachInstance} :
    x ∈ AdamMaxGenReachSingleton ↔
      x.game.IsAdamOnly ∧ x.game.AllTargetsSingleton ∧ x.game.EvWinsMaxGenReach x.threshold :=
  Iff.rfl

theorem mem_AdamMaxGenReachSizeTwo_iff {x : MaxGenReachInstance} :
    x ∈ AdamMaxGenReachSizeTwo ↔
      x.game.IsAdamOnly ∧ x.game.AllTargetsCard 2 ∧ x.game.EvWinsMaxGenReach x.threshold := Iff.rfl

theorem mem_MaxGenReachPromise_iff {x : MaxGenReachInstance} :
    x ∈ MaxGenReachPromise ↔ x.game.EvWinsMaxGenReachPromise x.threshold := Iff.rfl

theorem mem_AdamMaxGenReachPromise_iff {x : MaxGenReachInstance} :
    x ∈ AdamMaxGenReachPromise ↔ x.game.IsAdamOnly ∧ x.game.EvWinsMaxGenReachPromise x.threshold :=
  Iff.rfl

theorem mem_MaxGenReachPromiseSingleton_iff {x : MaxGenReachInstance} :
    x ∈ MaxGenReachPromiseSingleton ↔
      x.game.AllTargetsSingleton ∧ x.game.EvWinsMaxGenReachPromise x.threshold := Iff.rfl

theorem mem_MaxGenReachPromiseSizeThree_iff {x : MaxGenReachInstance} :
    x ∈ MaxGenReachPromiseSizeThree ↔
      x.game.AllTargetsCard 3 ∧ x.game.EvWinsMaxGenReachPromise x.threshold := Iff.rfl

end Papers.arxiv_2509_14091
