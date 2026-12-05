module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2505_11947.Admissibility

/-!
# Zig-Zag Trails, Zig-Zag Graph, and Unique Trail Decomposition

Zig-zag trails, degree-two zig-zag graph decomposition, and existence and uniqueness of the
maximal zig-zag trail decomposition (`arXiv:2505.11947v1`).

## Main declarations

- `AreZigZagAdj`, `IsZigZagTrail`, `edgeInduce_edgeSet_of_connected`, `IsMaximalZigZagTrail`,
  `zigZagGraph`, `connected_maxDegree_le_two_path_or_cycle`, `zigZagDecomp`,
  `IsRootedBinaryPhylogeneticNetwork.isDecomposition_zigZagDecomp`,
  `IsRootedBinaryPhylogeneticNetwork.existsUnique_maximalZigZagDecomposition`,
  `IsRootedBinaryPhylogeneticNetwork.sum_edgeCount_zigZagDecomp`

## Source correspondence

- `takatora-counting.tex`: Section 2.2
  (,  part 1).
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation SimpleGraph

/-! ### 1. Zig-Zag Trails, Zig-Zag Graph, and Unique Maximal Trail Decomposition -/

/-- Finite subdigraph instance on a finite vertex type. -/
noncomputable instance Subdigraph.instFintype {V : Type*} [Fintype V] (N : Digraph V) :
    Fintype (Subdigraph N) :=
  have : Finite (Subdigraph N) := Finite.of_injective (fun Z : Subdigraph N ↦ (Z.verts, Z.adj))
    fun _ _ h ↦ Subdigraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  Fintype.ofFinite (Subdigraph N)

/-- Two distinct ordered pairs of vertices are zig-zag adjacent if they share tail or head. -/
@[expose] def AreZigZagAdj {V : Type*} (e₁ e₂ : V × V) : Prop :=
  e₁ ≠ e₂ ∧ (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2)
lemma areZigZagAdj_def {V : Type*} (e₁ e₂ : V × V) :
    AreZigZagAdj e₁ e₂ = (e₁ ≠ e₂ ∧ (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2)) := by rfl
@[simp, grind =] theorem areZigZagAdj_iff {V : Type*} {e₁ e₂ : V × V} :
    AreZigZagAdj e₁ e₂ ↔ e₁ ≠ e₂ ∧ (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) := .rfl
/-- Symmetry of zig-zag adjacency. -/
theorem AreZigZagAdj.symm {V : Type*} {e₁ e₂ : V × V} (h : AreZigZagAdj e₁ e₂) :
    AreZigZagAdj e₂ e₁ := ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩
/-- Zig-zag adjacent pairs cannot share both their tail and their head. -/
theorem AreZigZagAdj.not_both_eq {V : Type*} {e₁ e₂ : V × V} (h : AreZigZagAdj e₁ e₂) :
    ¬ (e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) := fun ⟨h₁, h₂⟩ ↦ h.1 (Prod.ext h₁ h₂)
/-- A tail-mate and a head-mate of `a : N.arcSet` are necessarily distinct. -/
theorem tailMate_ne_headMate {V : Type*} {N : Digraph V} {a b₁ b₂ : N.arcSet} (hb₁ : b₁ ≠ a)
    (ht : b₁.1.1 = a.1.1) (hh : b₂.1.2 = a.1.2) : b₁ ≠ b₂ :=
  fun heq ↦ hb₁ (Subtype.ext (Prod.ext ht (heq ▸ hh)))

/-- A subdigraph `Z` of `N` is a zig-zag trail if it is weakly connected, has at least one arc,
and admits an ordering of its arcs in which consecutive arcs are zig-zag adjacent. -/
@[expose] def IsZigZagTrail {V : Type*} [Fintype V] (N : Digraph V) (Z : Subdigraph N) : Prop :=
  Z.Connected ∧ 1 ≤ Z.edgeCount ∧ ∃ e : Fin Z.edgeCount ≃ Z.edgeSet,
    ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
      AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1
lemma isZigZagTrail_def {V : Type*} [Fintype V] (N : Digraph V) (Z : Subdigraph N) :
    IsZigZagTrail N Z = (Z.Connected ∧ 1 ≤ Z.edgeCount ∧ ∃ e : Fin Z.edgeCount ≃ Z.edgeSet,
      ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
        AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1) := by rfl
theorem isZigZagTrail_iff {V : Type*} [Fintype V] {N : Digraph V} {Z : Subdigraph N} :
    IsZigZagTrail N Z ↔ Z.Connected ∧ 1 ≤ Z.edgeCount ∧ ∃ e : Fin Z.edgeCount ≃ Z.edgeSet,
      ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
        AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1 := .rfl

/-- Every weakly connected subdigraph with at least one arc equals `edgeInduce N Z.edgeSet`. -/
theorem edgeInduce_edgeSet_of_connected {V : Type*} [Fintype V] {N : Digraph V} {Z : Subdigraph N}
    (hconn : Z.Connected) (hpos : 1 ≤ Z.edgeCount) : Z = edgeInduce N Z.edgeSet := by
  obtain ⟨⟨u₀, v₀⟩, he₀⟩ := Finset.card_pos.mp (Z.edgeCount_def ▸ hpos)
  have hadj₀ : Z.adj u₀ v₀ := Z.mem_edgeFinset_iff.mp he₀
  ext x y; · simp only [verts_edgeInduce, Subdigraph.mem_edgeSet_iff]
             refine ⟨fun hx ↦ ?_,
               by rintro ⟨w, ⟨-, h⟩ | ⟨-, h⟩⟩; exacts [Z.edge_vert h, Z.edge_vert_right h]⟩
             by_cases hxu : x = u₀; · exact hxu ▸ ⟨v₀, .inl ⟨Z.adj_sub hadj₀, hadj₀⟩⟩
             obtain ⟨p⟩ := (Z.connected_iff.mp hconn).preconnected ⟨x, hx⟩ ⟨u₀, Z.edge_vert hadj₀⟩
             cases p with
             | nil => exact absurd rfl hxu
             | @cons _ w _ hs _ =>
               rcases (Z.toSimpleGraph_adj _ _).mp hs with ⟨_, hw | hw⟩
               exacts [⟨w.1, .inl ⟨Z.adj_sub hw, hw⟩⟩, ⟨w.1, .inr ⟨Z.adj_sub hw, hw⟩⟩]
  · simp only [adj_edgeInduce, Subdigraph.mem_edgeSet_iff]
    exact ⟨fun h ↦ ⟨Z.adj_sub h, h⟩, And.right⟩

/-- A maximal zig-zag trail of `N` is a zig-zag trail maximal under subdigraph inclusion. -/
@[expose] def IsMaximalZigZagTrail {V : Type*} [Fintype V] (N : Digraph V) (Z : Subdigraph N) :
    Prop := Maximal (IsZigZagTrail N) Z
lemma isMaximalZigZagTrail_def {V : Type*} [Fintype V] (N : Digraph V) (Z : Subdigraph N) :
    IsMaximalZigZagTrail N Z = Maximal (IsZigZagTrail N) Z := by rfl
theorem isMaximalZigZagTrail_iff {V : Type*} [Fintype V] {N : Digraph V} {Z : Subdigraph N} :
    IsMaximalZigZagTrail N Z ↔ Maximal (IsZigZagTrail N) Z := .rfl

/-- The undirected zig-zag simple graph on `N.arcSet`. -/
@[expose] def zigZagGraph {V : Type*} (N : Digraph V) : SimpleGraph N.arcSet where
  Adj a b := AreZigZagAdj a.1 b.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (areZigZagAdj_iff.mp h).1 rfl⟩
@[simp, grind =] theorem zigZagGraph_adj {V : Type*} {N : Digraph V} (a b : N.arcSet) :
    (zigZagGraph N).Adj a b ↔ AreZigZagAdj a.1 b.1 := .rfl
/-- Finite neighbor-set instance for `zigZagGraph N`. -/
noncomputable instance instFintypeZigZagNeighborSet {V : Type*} [Fintype V] (N : Digraph V)
    (a : N.arcSet) : Fintype ((zigZagGraph N).neighborSet a) :=
  have : Finite N.arcSet := Set.toFinite N.arcSet; Fintype.ofFinite _

private lemma exists_longest_path_from {α : Type*} [Finite α] (G : SimpleGraph α) (x₀ : α) :
    ∃ (k : ℕ) (hk : 1 ≤ k) (v : Fin k → α), v ⟨0, hk⟩ = x₀ ∧ Injective v ∧
      (∀ i : ℕ, (hi : i + 1 < k) → G.Adj (v ⟨i, Nat.lt_of_succ_lt hi⟩) (v ⟨i + 1, hi⟩)) ∧
      ∀ z : α, G.Adj (v ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) z → z ∈ Set.range v := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let P : ℕ → Prop := fun n ↦ ∃ (hn : 1 ≤ n) (v : Fin n → α), v ⟨0, hn⟩ = x₀ ∧ Injective v ∧
    ∀ i : ℕ, (hi : i + 1 < n) → G.Adj (v ⟨i, Nat.lt_of_succ_lt hi⟩) (v ⟨i + 1, hi⟩)
  have hP_le : ∀ n, P n → n ≤ Fintype.card α := fun _ ⟨_, v, _, hi, _⟩ ↦ by
    simpa using Fintype.card_le_of_injective v hi
  have hP1 : P 1 := ⟨le_rfl, fun _ ↦ x₀, rfl, fun i j _ ↦ Subsingleton.elim i j, by omega⟩
  let S := (Finset.Icc 1 (Fintype.card α)).filter P
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hP_le 1 hP1⟩, hP1⟩
  let k := S.max' ⟨1, h1S⟩
  obtain ⟨_, hk, v, hv0, hinj, hchain⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨1, h1S⟩)
  refine ⟨k, hk, v, hv0, hinj, hchain, fun z hz ↦ by_contra fun hnot ↦ ?_⟩
  let v' : Fin (k + 1) → α := fun i ↦ if hi : i.1 < k then v ⟨i.1, hi⟩ else z
  have hPk1 : P (k + 1) := ⟨by omega, v', by
      change (if hi : (0 : ℕ) < k then v ⟨0, hi⟩ else z) = x₀; split_ifs; exacts [hv0, by omega],
    fun i j hij ↦ by
      dsimp only [v'] at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (congrArg (fun x : Fin k ↦ x.val) (hinj hij))
      · exact (hnot ⟨⟨i.1, hi⟩, hij⟩).elim
      · exact (hnot ⟨⟨j.1, hj⟩, hij.symm⟩).elim
      · omega,
    fun i hi ↦ by
      dsimp only [v']; split_ifs with h1 h2 h2; · exact hchain i h2
      · obtain rfl : i = k - 1 := by omega
        exact hz
      all_goals omega⟩
  have := Finset.le_max' S (k + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hP_le (k + 1) hPk1⟩, hPk1⟩); omega

private lemma equiv_of_nb_eq {α : Type*} [Fintype α] {G : SimpleGraph α}
    (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k)
    {v : Fin k → α} (hinj : Injective v) (Step : ℕ → ℕ → Prop)
    (hnb : ∀ i : Fin k, G.neighborSet (v i) = v '' {j : Fin k | Step i.1 j.1}) :
    Fintype.card α = k ∧ ∃ a : Fin (Fintype.card α) ≃ α,
      ∀ i j : Fin (Fintype.card α), G.Adj (a i) (a j) ↔ Step i.1 j.1 := by
  have hsurj : Surjective v := fun w ↦ by
    obtain ⟨p⟩ := hconn.preconnected (v ⟨0, hk⟩) w
    have hmem : ∀ {x y : α}, G.Walk x y → x ∈ Set.range v → y ∈ Set.range v := fun q hx ↦ by
      induction q with
      | nil => exact hx
      | @cons _ b _ hadj _ ih =>
        obtain ⟨i, rfl⟩ := hx; have hb : b ∈ G.neighborSet (v i) := hadj
        rw [hnb i] at hb; obtain ⟨j, -, rfl⟩ := hb; exact ih ⟨j, rfl⟩
    exact hmem p ⟨⟨0, hk⟩, rfl⟩
  let e := Equiv.ofBijective v ⟨hinj, hsurj⟩
  have hcard : Fintype.card α = k := by simpa using (Fintype.card_congr e).symm
  refine ⟨hcard, (finCongr hcard).trans e, fun i j ↦ ?_⟩
  change v (finCongr hcard j) ∈ G.neighborSet (v (finCongr hcard i)) ↔ _
  rw [hnb, hinj.mem_set_image]; rfl

/-- Every finite connected simple graph of maximum degree at most `2` is either a path or a
cycle. -/
theorem connected_maxDegree_le_two_path_or_cycle {α : Type*} [Fintype α] (G : SimpleGraph α)
    [∀ x : α, Fintype (G.neighborSet x)] (hconn : G.Connected) (hdeg : ∀ x : α, G.degree x ≤ 2) :
    ((∃ x : α, G.degree x ≤ 1) ∧ ∃ a : Fin (Fintype.card α) ≃ α,
      ∀ i j : Fin (Fintype.card α), G.Adj (a i) (a j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∨
    (3 ≤ Fintype.card α ∧ (∀ x : α, G.degree x = 2) ∧ ∃ a : Fin (Fintype.card α) ≃ α,
      ∀ i j : Fin (Fintype.card α), G.Adj (a i) (a j) ↔
        (i.1 + 1) % Fintype.card α = j.1 ∨ (j.1 + 1) % Fintype.card α = i.1) := by
  have hint_nb : ∀ {k : ℕ} {v : Fin k → α} (hinj : Injective v)
      (hchain : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (v ⟨i, Nat.lt_of_succ_lt hi⟩) (v ⟨i + 1, hi⟩))
      (j : ℕ) (hj1 : 0 < j) (hj2 : j + 1 < k),
      G.neighborSet (v ⟨j, Nat.lt_of_succ_lt hj2⟩) = {v ⟨j - 1, by omega⟩, v ⟨j + 1, hj2⟩} :=
    fun {k} {v} hinj hchain j hj1 hj2 ↦ by
      have hp : G.Adj (v ⟨j, Nat.lt_of_succ_lt hj2⟩) (v ⟨j - 1, by omega⟩) := by
        have h := (hchain (j - 1) (by omega)).symm
        rwa [show (⟨j - 1 + 1, _⟩ : Fin k) = ⟨j, _⟩ from Fin.ext (Nat.sub_add_cancel hj1)] at h
      have hne : v ⟨j - 1, by omega⟩ ≠ v ⟨j + 1, hj2⟩ := fun h ↦ by
        have hv := congrArg Fin.val (hinj h); dsimp at hv; omega
      exact (Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [hp, hchain j hj2])
        (by rw [G.ncard_neighborSet, Set.ncard_pair hne]; exact hdeg _) (Set.toFinite _)).symm
  by_cases hle1 : ∃ x : α, G.degree x ≤ 1
  · left; obtain ⟨x₀, hx₀⟩ := hle1; refine ⟨⟨x₀, hx₀⟩, ?_⟩
    obtain ⟨k, hk, v, hv0, hinj, hchain, hlast⟩ := exists_longest_path_from G x₀
    refine (equiv_of_nb_eq hconn hk hinj (fun a b ↦ a + 1 = b ∨ b + 1 = a) fun i ↦ ?_).2
    refine Set.Subset.antisymm (fun z hz ↦ ?_) (by
      rintro _ ⟨j, h1 | h2, rfl⟩
      · have h := hchain i.1 (by omega)
        rwa [show (⟨i.1 + 1, _⟩ : Fin k) = j from Fin.ext h1] at h
      · have h := (hchain j.1 (by omega)).symm
        rwa [show (⟨j.1 + 1, _⟩ : Fin k) = i from Fin.ext h2] at h)
    by_cases hk1 : k = 1
    · subst hk1; fin_cases i; obtain ⟨j, rfl⟩ := hlast z hz; fin_cases j
      exact (G.loopless.irrefl _ hz).elim
    · have hk2 : 2 ≤ k := by omega
      have hnb0 : G.neighborSet (v ⟨0, hk⟩) = {v ⟨1, hk2⟩} :=
        (Set.eq_of_subset_of_ncard_le (by rintro _ rfl; exact hchain 0 hk2)
          (by rw [G.ncard_neighborSet, Set.ncard_singleton]; exact hv0 ▸ hx₀)
          (Set.toFinite _)).symm
      by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, hk⟩ from Fin.ext hi0, hnb0, Set.mem_singleton_iff] at hz
        exact ⟨⟨1, hk2⟩, .inl (by dsimp; omega), hz.symm⟩
      · by_cases hik : i.1 = k - 1
        · have hzk : G.Adj (v ⟨k - 1, by omega⟩) z := by
            rwa [← show i = ⟨k - 1, by omega⟩ from Fin.ext hik]
          obtain ⟨j, rfl⟩ := hlast z hzk
          have hjk : j.1 ≠ k - 1 := fun h ↦ G.loopless.irrefl _
            (by rwa [show j = ⟨k - 1, by omega⟩ from Fin.ext h] at hzk)
          by_cases hjk2 : j.1 = k - 2; · exact ⟨j, .inr (by omega), rfl⟩
          by_cases hj0 : j.1 = 0
          · have hm : v ⟨k - 1, by omega⟩ ∈ G.neighborSet (v ⟨0, hk⟩) := by
              have hz' := hzk.symm; rwa [show j = ⟨0, hk⟩ from Fin.ext hj0] at hz'
            rw [hnb0, Set.mem_singleton_iff] at hm
            have hv := congrArg Fin.val (hinj hm); dsimp at hv; omega
          · have hm : v ⟨k - 1, by omega⟩ ∈ G.neighborSet (v ⟨j.1, j.2⟩) := hzk.symm
            rw [hint_nb hinj hchain j.1 (by omega) (by omega)] at hm
            rcases hm with h | h <;> { have hv := congrArg Fin.val (hinj h); dsimp at hv; omega }
        · have hz' : z ∈ G.neighborSet (v ⟨i.1, i.2⟩) := hz
          rw [hint_nb hinj hchain i.1 (by omega) (by omega)] at hz'
          rcases hz' with rfl | rfl
          · exact ⟨⟨i.1 - 1, by omega⟩, .inr (by dsimp; omega), rfl⟩
          · exact ⟨⟨i.1 + 1, by omega⟩, .inl rfl, rfl⟩
  · right
    have hdeg2 : ∀ x : α, G.degree x = 2 := fun x ↦ by
      push Not at hle1; have := hdeg x; have := hle1 x; omega
    obtain ⟨k, hk, v, -, hinj, hchain, hlast⟩ := exists_longest_path_from G hconn.nonempty.some
    obtain ⟨y₁, y₂, hy, hpair⟩ := Set.ncard_eq_two.mp
      ((G.ncard_neighborSet (v ⟨k - 1, by omega⟩)).trans (hdeg2 _))
    have hy₁ : G.Adj (v ⟨k - 1, by omega⟩) y₁ := by change y₁ ∈ G.neighborSet _; rw [hpair]; simp
    have hy₂ : G.Adj (v ⟨k - 1, by omega⟩) y₂ := by change y₂ ∈ G.neighborSet _; rw [hpair]; simp
    obtain ⟨j₁, rfl⟩ := hlast y₁ hy₁; obtain ⟨j₂, rfl⟩ := hlast y₂ hy₂
    have hj₁_ne : j₁.1 ≠ k - 1 := fun h ↦ G.loopless.irrefl _
      (by rwa [show j₁ = ⟨k - 1, by omega⟩ from Fin.ext h] at hy₁)
    have hj₂_ne : j₂.1 ≠ k - 1 := fun h ↦ G.loopless.irrefl _
      (by rwa [show j₂ = ⟨k - 1, by omega⟩ from Fin.ext h] at hy₂)
    have hj₁₂ : j₁.1 ≠ j₂.1 := fun h ↦ hy (congrArg v (Fin.ext h))
    have hk3 : 3 ≤ k := by have := j₁.2; have := j₂.2; omega
    obtain ⟨j₀, hj₀_lt, hj₀_adj⟩ : ∃ j : Fin k, j.1 < k - 2 ∧ G.Adj (v ⟨k - 1, by omega⟩) (v j) :=
      if h1 : j₁.1 < k - 2 then ⟨j₁, h1, hy₁⟩ else ⟨j₂, by omega, hy₂⟩
    have hj₀_zero : j₀.1 = 0 := by_contra fun hj₀_pos ↦ by
      have hm : v ⟨k - 1, by omega⟩ ∈ G.neighborSet (v ⟨j₀.1, j₀.2⟩) := hj₀_adj.symm
      rw [hint_nb hinj hchain j₀.1 (by omega) (by omega)] at hm
      rcases hm with h | h <;> { have hv := congrArg Fin.val (hinj h); dsimp at hv; omega }
    have hadj0 : G.Adj (v ⟨k - 1, by omega⟩) (v ⟨0, hk⟩) := by
      rwa [show j₀ = ⟨0, hk⟩ from Fin.ext hj₀_zero] at hj₀_adj
    have hmod : ∀ m < k, (m + 1) % k = if m + 1 = k then 0 else m + 1 := fun m _ ↦ by
      split_ifs with hm'; exacts [hm' ▸ Nat.mod_self k, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hcard, a, hadj⟩ := equiv_of_nb_eq hconn hk hinj
      (fun x y ↦ (x + 1) % k = y ∨ (y + 1) % k = x) fun i ↦ by
        let jL : Fin k := ⟨if i.1 = 0 then k - 1 else i.1 - 1, by split_ifs <;> omega⟩
        let jR : Fin k := ⟨if i.1 + 1 = k then 0 else i.1 + 1, by split_ifs <;> omega⟩
        have hLR : jL ≠ jR := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [jL, jR] at hv; split_ifs at hv <;> omega
        have hEq : {j : Fin k | (i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1} = {jL, jR} := by
          ext j; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          rw [hmod i.1 i.2, hmod j.1 j.2]
          refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> dsimp [jL, jR] <;> split_ifs <;> omega⟩
          rcases h with h1 | h2
          · exact .inr (Fin.ext (by dsimp [jR]; split_ifs at * <;> omega))
          · exact .inl (Fin.ext (by dsimp [jL]; split_ifs at * <;> omega))
        refine (Set.eq_of_subset_of_ncard_le (by
          rintro _ ⟨j, hj, rfl⟩; simp only [Set.mem_ofPred_eq] at hj
          rw [hmod i.1 i.2, hmod j.1 j.2] at hj; rcases hj with h1 | h2
          · split_ifs at h1 with hi_end
            · have h := hadj0
              rwa [show (⟨k - 1, _⟩ : Fin k) = i from Fin.ext (by dsimp; omega),
                show (⟨0, hk⟩ : Fin k) = j from Fin.ext h1] at h
            · have h := hchain i.1 (by omega)
              rwa [show (⟨i.1 + 1, _⟩ : Fin k) = j from Fin.ext h1] at h
          · split_ifs at h2 with hj_end
            · have h := hadj0.symm
              rwa [show (⟨0, hk⟩ : Fin k) = i from Fin.ext h2,
                show (⟨k - 1, _⟩ : Fin k) = j from Fin.ext (by dsimp; omega)] at h
            · have h := (hchain j.1 (by omega)).symm
              rwa [show (⟨j.1 + 1, _⟩ : Fin k) = i from Fin.ext h2] at h) ?_
          (Set.toFinite _)).symm
        rw [G.ncard_neighborSet, Set.ncard_image_of_injective _ hinj, hEq, Set.ncard_pair hLR]
        exact hdeg _
    exact ⟨hcard ▸ hk3, hdeg2, a, fun i j ↦ by simpa only [hcard] using hadj i j⟩

section DegreeAndComponents
variable {V : Type*} [Fintype V] {N : Digraph V}

private lemma ncard_tailMate {D : Digraph V} (a : D.arcSet) :
    {b : D.arcSet | b ≠ a ∧ b.1.1 = a.1.1}.ncard = D.outDegree a.1.1 - 1 := by
  have ha2 : a.1.2 ∈ D.outNeighborSet a.1.1 := a.2
  have hinj : Set.InjOn (fun b : D.arcSet ↦ b.1.2) {b | b ≠ a ∧ b.1.1 = a.1.1} :=
    fun _ h₁ _ h₂ heq ↦ Subtype.ext (Prod.ext (h₁.2.trans h₂.2.symm) heq)
  have himg : (fun b : D.arcSet ↦ b.1.2) '' {b | b ≠ a ∧ b.1.1 = a.1.1} =
      D.outNeighborSet a.1.1 \ {a.1.2} := by
    ext y; refine ⟨fun ⟨b, hb, h⟩ ↦
      ⟨h ▸ hb.2 ▸ b.2, fun hy ↦ hb.1 (Subtype.ext (Prod.ext hb.2 (h.trans hy)))⟩,
      fun ⟨hy, hne⟩ ↦
        ⟨⟨(a.1.1, y), hy⟩, ⟨fun h ↦ hne (congrArg (fun x : D.arcSet ↦ x.1.2) h), rfl⟩, rfl⟩⟩
  rw [← hinj.ncard_image, himg, Set.ncard_sdiff_singleton_of_mem ha2, ← outDegree_def]

private lemma ncard_headMate (a : N.arcSet) :
    {b : N.arcSet | b ≠ a ∧ b.1.2 = a.1.2}.ncard = N.inDegree a.1.2 - 1 := by
  have ha1 : a.1.1 ∈ N.inNeighborSet a.1.2 := a.2
  have hinj : Set.InjOn (fun b : N.arcSet ↦ b.1.1) {b | b ≠ a ∧ b.1.2 = a.1.2} :=
    fun _ h₁ _ h₂ heq ↦ Subtype.ext (Prod.ext heq (h₁.2.trans h₂.2.symm))
  have himg : (fun b : N.arcSet ↦ b.1.1) '' {b | b ≠ a ∧ b.1.2 = a.1.2} =
      N.inNeighborSet a.1.2 \ {a.1.1} := by
    ext x; refine ⟨fun ⟨b, hb, h⟩ ↦
      ⟨h ▸ hb.2 ▸ b.2, fun hx ↦ hb.1 (Subtype.ext (Prod.ext (h.trans hx) hb.2))⟩,
      fun ⟨hx, hne⟩ ↦
        ⟨⟨(x, a.1.2), hx⟩, ⟨fun h ↦ hne (congrArg (fun z : N.arcSet ↦ z.1.1) h), rfl⟩, rfl⟩⟩
  rw [← hinj.ncard_image, himg, Set.ncard_sdiff_singleton_of_mem ha1, ← inDegree_def]

omit [Fintype V] in
lemma supp_val_sub (c : (zigZagGraph N).ConnectedComponent) :
    Subtype.val '' c.supp ⊆ N.arcSet := by rintro _ ⟨y, -, rfl⟩; exact y.2

lemma degree_connectedComponent_eq (c : (zigZagGraph N).ConnectedComponent) (x : c.supp)
    [Fintype (c.toSimpleGraph.neighborSet x)] :
    c.toSimpleGraph.degree x = (zigZagGraph N).degree x.1 := by
  rw [← c.toSimpleGraph.ncard_neighborSet, ← (zigZagGraph N).ncard_neighborSet,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext y; refine ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz, fun hy ↦ ?_⟩
  refine ⟨⟨y, (SimpleGraph.ConnectedComponent.mem_supp_iff c y).mpr ?_⟩, hy, rfl⟩
  rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff c x.1).mp x.2,
    SimpleGraph.ConnectedComponent.eq]
  exact SimpleGraph.Adj.reachable hy.symm

private lemma isZigZagTrail_edgeInduce_of_seq (hacyc : N.IsAcyclic) {S : Set (V × V)}
    (hS : S ⊆ N.arcSet) {m : ℕ} (hm : 1 ≤ m) (e : Fin m ≃ S)
    (hchain : ∀ i : ℕ, (hi : i + 1 < m) →
      AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1) :
    IsZigZagTrail N (edgeInduce N S) := by
  set Z := edgeInduce N S
  have hedge : Z.edgeSet = S := edgeSet_edgeInduce_of_subset hS
  have hcount : Z.edgeCount = m := by
    let _ : Fintype S := Fintype.ofEquiv (Fin m) e
    rw [Z.edgeCount_eq_ncard, hedge, ← Set.fintypeCard_eq_ncard]
    simpa using (Fintype.card_congr e).symm
  have hadj_e : ∀ i : Fin m, Z.adj (e i).1.1 (e i).1.2 :=
    fun i ↦ Z.mem_edgeSet_iff.mp (hedge.symm ▸ (e i).2)
  have hsg : ∀ i : Fin m, Z.toSimpleGraph.Adj ⟨(e i).1.1, Z.edge_vert (hadj_e i)⟩
      ⟨(e i).1.2, Z.edge_vert_right (hadj_e i)⟩ := fun i ↦
    (Z.toSimpleGraph_adj _ _).mpr ⟨fun h ↦ hacyc _ (.single <| by
      have hn := Z.adj_sub (hadj_e i)
      rwa [show (e i).1.2 = (e i).1.1 from (congrArg Subtype.val h).symm] at hn), .inl (hadj_e i)⟩
  let v₀ : Z.verts := ⟨(e ⟨0, hm⟩).1.1, Z.edge_vert (hadj_e ⟨0, hm⟩)⟩
  let R : V → Prop := fun u ↦ ∀ hu : u ∈ Z.verts, Z.toSimpleGraph.Reachable v₀ ⟨u, hu⟩
  have hR : ∀ (k : ℕ) (hk : k < m), R (e ⟨k, hk⟩).1.1 ∧ R (e ⟨k, hk⟩).1.2 := fun k ↦ by
    induction k with
    | zero => exact fun hk ↦ ⟨fun _ ↦ .refl _, fun _ ↦ (hsg ⟨0, hk⟩).reachable⟩
    | succ k ih =>
      intro hk; obtain ⟨h1, h2⟩ := ih (Nat.lt_of_succ_lt hk)
      rcases (areZigZagAdj_iff.mp (hchain k hk)).2 with ht | hh
      · exact ⟨ht ▸ h1, fun _ ↦ (ht ▸ h1) _ |>.trans (hsg ⟨k + 1, hk⟩).reachable⟩
      · exact ⟨fun _ ↦ (hh ▸ h2) _ |>.trans (hsg ⟨k + 1, hk⟩).symm.reachable, hh ▸ h2⟩
  have hrx : ∀ w : Z.verts, Z.toSimpleGraph.Reachable v₀ w := fun w ↦ by
    have hw : w.1 ∈ {v | ∃ u, (N.Adj v u ∧ (v, u) ∈ S) ∨ (N.Adj u v ∧ (u, v) ∈ S)} := by
      rw [← verts_edgeInduce]; exact w.2
    rcases hw with ⟨u, ⟨-, h1⟩ | ⟨-, h2⟩⟩
    · obtain ⟨i, hi⟩ := e.surjective ⟨(w.1, u), h1⟩
      exact ((congrArg (fun p : S ↦ p.1.1) hi) ▸ (hR i.1 i.2).1) w.2
    · obtain ⟨i, hi⟩ := e.surjective ⟨(u, w.1), h2⟩
      exact ((congrArg (fun p : S ↦ p.1.2) hi) ▸ (hR i.1 i.2).2) w.2
  let eqvE : S ≃ Z.edgeSet := ⟨fun ⟨x, hx⟩ ↦ ⟨x, hedge.symm ▸ hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, hedge ▸ hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨Z.connected_iff.mpr
    { preconnected := fun x y ↦ (hrx x).symm.trans (hrx y), nonempty := ⟨v₀⟩ },
    hcount ▸ hm, ((finCongr hcount).trans e).trans eqvE, fun i hi ↦ hchain i (hcount ▸ hi)⟩

private lemma edgeSet_subset_supp_of_isZigZagTrail {Z : Subdigraph N} (hZ : IsZigZagTrail N Z)
    {a : N.arcSet} (ha : a.1 ∈ Z.edgeSet) :
    Z.edgeSet ⊆ Subtype.val '' ((zigZagGraph N).connectedComponentMk a).supp := by
  obtain ⟨-, hpos, e, hchain⟩ := hZ
  let ea : Fin Z.edgeCount → N.arcSet := fun i ↦ ⟨(e i).1, Z.edgeSet_subset_arcSet (e i).2⟩
  have hr : ∀ (k : ℕ) (hk : k < Z.edgeCount),
      (zigZagGraph N).Reachable (ea ⟨0, hpos⟩) (ea ⟨k, hk⟩) := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ .refl _
    | succ k ih =>
      exact fun hk ↦ (ih (Nat.lt_of_succ_lt hk)).trans
        ((zigZagGraph_adj _ _).mpr (hchain k hk)).reachable
  obtain ⟨i₀, hi₀⟩ := e.surjective ⟨a.1, ha⟩
  have ha_eq : ea i₀ = a := Subtype.ext (congrArg (fun x : Z.edgeSet ↦ x.1) hi₀)
  intro x hx; obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
  refine ⟨ea j, ?_, congrArg (fun x : Z.edgeSet ↦ x.1) hj⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact ha_eq ▸ (hr j.1 j.2).symm.trans (hr i₀.1 i₀.2)

/-- The `Finset` of all maximal zig-zag trails of a finite digraph `N`. -/
noncomputable def zigZagDecomp (N : Digraph V) : Finset (Subdigraph N) :=
  @Finset.filter (Subdigraph N) (IsMaximalZigZagTrail N) (Classical.decPred _) Finset.univ
@[simp, grind =] theorem mem_zigZagDecomp_iff {Z : Subdigraph N} :
    Z ∈ zigZagDecomp N ↔ IsMaximalZigZagTrail N Z := by simp [zigZagDecomp]

namespace IsRootedBinaryPhylogeneticNetwork

/-- At most one other arc in `N` shares its tail with `a`. -/
theorem subsingleton_tailMate (hN : IsRootedBinaryPhylogeneticNetwork N) (a : N.arcSet) :
    {b : N.arcSet | b ≠ a ∧ b.1.1 = a.1.1}.Subsingleton := by
  rw [← Set.ncard_le_one_iff_subsingleton, ncard_tailMate]
  have := hN.outDegree_le_two a.1.1; omega
/-- A tail-mate of `a : N.arcSet` exists if and only if `N.outDegree a.1.1 = 2`. -/
theorem exists_tailMate_iff (hN : IsRootedBinaryPhylogeneticNetwork N) (a : N.arcSet) :
    (∃ b : N.arcSet, b ≠ a ∧ b.1.1 = a.1.1) ↔ N.outDegree a.1.1 = 2 := by
  change {b : N.arcSet | b ≠ a ∧ b.1.1 = a.1.1}.Nonempty ↔ _
  rw [← Set.ncard_pos (Set.toFinite _), ncard_tailMate]
  have := outDegree_pos_iff.mpr ⟨a.1.2, a.2⟩; have := hN.outDegree_le_two a.1.1; omega
/-- At most one other arc in `N` shares its head with `a`. -/
theorem subsingleton_headMate (hN : IsRootedBinaryPhylogeneticNetwork N) (a : N.arcSet) :
    {b : N.arcSet | b ≠ a ∧ b.1.2 = a.1.2}.Subsingleton := by
  rw [← Set.ncard_le_one_iff_subsingleton, ncard_headMate]
  have := hN.inDegree_le_two a.1.2; omega
/-- A head-mate of `a : N.arcSet` exists if and only if `N.inDegree a.1.2 = 2`. -/
theorem exists_headMate_iff (hN : IsRootedBinaryPhylogeneticNetwork N) (a : N.arcSet) :
    (∃ b : N.arcSet, b ≠ a ∧ b.1.2 = a.1.2) ↔ N.inDegree a.1.2 = 2 := by
  change {b : N.arcSet | b ≠ a ∧ b.1.2 = a.1.2}.Nonempty ↔ _
  rw [← Set.ncard_pos (Set.toFinite _), ncard_headMate]
  have := inDegree_pos_iff.mpr ⟨a.1.1, a.2⟩; have := hN.inDegree_le_two a.1.2; omega
/-- Exact degree formula in `zigZagGraph N`. -/
theorem degree_zigZagGraph (_hN : IsRootedBinaryPhylogeneticNetwork N) (a : N.arcSet) :
    (zigZagGraph N).degree a = (N.outDegree a.1.1 - 1) + (N.inDegree a.1.2 - 1) := by
  rw [← SimpleGraph.ncard_neighborSet]
  let T : Set N.arcSet := {b | b ≠ a ∧ b.1.1 = a.1.1}
  let H : Set N.arcSet := {b | b ≠ a ∧ b.1.2 = a.1.2}
  have hunion : (zigZagGraph N).neighborSet a = T ∪ H := by
    ext b; simp [SimpleGraph.mem_neighborSet, AreZigZagAdj, T, H, Subtype.ext_iff]; tauto
  rw [hunion, Set.ncard_union_eq (Set.disjoint_left.mpr fun b (hT : b ∈ T) (hH : b ∈ H) ↦
    tailMate_ne_headMate hT.1 hT.2 hH.2 rfl) (Set.toFinite T) (Set.toFinite H),
    ncard_tailMate, ncard_headMate]
/-- Every vertex of `zigZagGraph N` has degree at most `2`. -/
theorem degree_zigZagGraph_le_two (hN : IsRootedBinaryPhylogeneticNetwork N) (a : N.arcSet) :
    (zigZagGraph N).degree a ≤ 2 := by
  rw [hN.degree_zigZagGraph a]
  have := hN.outDegree_le_two a.1.1; have := hN.inDegree_le_two a.1.2; omega
/-- `(zigZagGraph N).degree a ≤ 1 ↔ N.outDegree a.1.1 = 1 ∨ N.inDegree a.1.2 = 1`. -/
theorem degree_zigZagGraph_le_one_iff (hN : IsRootedBinaryPhylogeneticNetwork N) (a : N.arcSet) :
    (zigZagGraph N).degree a ≤ 1 ↔ N.outDegree a.1.1 = 1 ∨ N.inDegree a.1.2 = 1 := by
  rw [hN.degree_zigZagGraph a]; have := outDegree_pos_iff.mpr ⟨a.1.2, a.2⟩
  have := inDegree_pos_iff.mpr ⟨a.1.1, a.2⟩; have := hN.outDegree_le_two a.1.1
  have := hN.inDegree_le_two a.1.2; omega

/-- Every connected component of `zigZagGraph N` edge-induces a zig-zag trail of `N`. -/
theorem isZigZagTrail_edgeInduce_connectedComponent (hN : IsRootedBinaryPhylogeneticNetwork N)
    (c : (zigZagGraph N).ConnectedComponent) :
    IsZigZagTrail N (edgeInduce N (Subtype.val '' c.supp)) := by
  have : Finite N.arcSet := Set.toFinite N.arcSet
  let _ : Fintype c.supp := Fintype.ofFinite c.supp
  let _ : ∀ x : c.supp, Fintype (c.toSimpleGraph.neighborSet x) := fun _ ↦ Fintype.ofFinite _
  have hdeg_c : ∀ x : c.supp, c.toSimpleGraph.degree x ≤ 2 := fun x ↦
    degree_connectedComponent_eq c x ▸ hN.degree_zigZagGraph_le_two x.1
  have hm : 1 ≤ Fintype.card c.supp := Fintype.card_pos_iff.mpr c.connected_toSimpleGraph.nonempty
  let himg := Equiv.Set.image Subtype.val c.supp Subtype.val_injective
  rcases connected_maxDegree_le_two_path_or_cycle c.toSimpleGraph c.connected_toSimpleGraph hdeg_c
    with ⟨-, a, hadj⟩ | ⟨-, -, a, hadj⟩
  · exact isZigZagTrail_edgeInduce_of_seq hN.isAcyclic (supp_val_sub c) hm (a.trans himg)
      fun i hi ↦ (hadj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩).mpr (.inl rfl)
  · exact isZigZagTrail_edgeInduce_of_seq hN.isAcyclic (supp_val_sub c) hm (a.trans himg)
      fun i hi ↦ (hadj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩).mpr (.inl (Nat.mod_eq_of_lt hi))

/-- Maximal zig-zag trails of `N` are the subdigraphs edge-induced by components of
`zigZagGraph N`. -/
theorem isMaximalZigZagTrail_iff_exists_connectedComponent
    (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N} :
    IsMaximalZigZagTrail N Z ↔
      ∃ c : (zigZagGraph N).ConnectedComponent, Z = edgeInduce N (Subtype.val '' c.supp) := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · obtain ⟨e₀, hx⟩ := Finset.card_pos.mp (Z.edgeCount_def ▸ hmax.prop.2.1)
    have he₀ : e₀ ∈ Z.edgeSet := Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp hx)
    let c := (zigZagGraph N).connectedComponentMk ⟨e₀, Z.edgeSet_subset_arcSet he₀⟩
    have hle : Z ≤ edgeInduce N (Subtype.val '' c.supp) := by
      rw [edgeInduce_edgeSet_of_connected hmax.prop.1 hmax.prop.2.1]
      exact edgeInduce_mono (edgeSet_subset_supp_of_isZigZagTrail hmax.prop
        (a := ⟨e₀, Z.edgeSet_subset_arcSet he₀⟩) he₀)
    exact ⟨c, le_antisymm hle (hmax.2 (hN.isZigZagTrail_edgeInduce_connectedComponent c) hle)⟩
  · rintro ⟨c, rfl⟩
    refine ⟨hN.isZigZagTrail_edgeInduce_connectedComponent c, fun Z' hZ' hle ↦ ?_⟩
    obtain ⟨a₀, ha₀⟩ := c.nonempty_supp
    have h1 : a₀.1 ∈ (edgeInduce N (Subtype.val '' c.supp)).edgeSet := by
      rw [edgeSet_edgeInduce_of_subset (supp_val_sub c)]; exact ⟨a₀, ha₀, rfl⟩
    rw [edgeInduce_edgeSet_of_connected hZ'.1 hZ'.2.1]
    exact edgeInduce_mono (((SimpleGraph.ConnectedComponent.mem_supp_iff c a₀).mp ha₀) ▸
      edgeSet_subset_supp_of_isZigZagTrail hZ'
        (Z'.mem_edgeSet_iff.mpr (hle.2 _ _ (Subdigraph.mem_edgeSet_iff.mp h1))))

/-- `(zigZagDecomp N : Set (Subdigraph N))` forms a decomposition of `N`. -/
theorem isDecomposition_zigZagDecomp (hN : IsRootedBinaryPhylogeneticNetwork N) :
    IsDecomposition N (zigZagDecomp N : Set (Subdigraph N)) := by
  obtain ⟨u, v, huv⟩ := arcCount_pos_iff.mp hN.one_le_arcCount
  refine isDecomposition_iff.mpr ⟨⟨(u, v), huv⟩, fun Z hZ ↦ ?_, fun Z₁ hZ₁ Z₂ hZ₂ hne ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ :=
      hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mp (mem_zigZagDecomp_iff.mp hZ)
    obtain ⟨a, ha⟩ := c.nonempty_supp
    exact ⟨Subtype.val '' c.supp, supp_val_sub c, ⟨a.1, a, ha, rfl⟩, rfl⟩
  · obtain ⟨c₁, rfl⟩ :=
      hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mp (mem_zigZagDecomp_iff.mp hZ₁)
    obtain ⟨c₂, rfl⟩ :=
      hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mp (mem_zigZagDecomp_iff.mp hZ₂)
    refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
    rw [edgeSet_edgeInduce_of_subset (supp_val_sub _)] at he₁ he₂
    obtain ⟨a₁, ha₁, rfl⟩ := he₁; obtain ⟨a₂, ha₂, heq⟩ := he₂; rw [Subtype.ext heq] at ha₂
    rw [((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ a₁).mp ha₁).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff c₂ a₁).mp ha₂)]
  · ext e; simp only [Set.mem_iUnion, Finset.mem_coe, mem_zigZagDecomp_iff]
    refine ⟨by rintro ⟨Z, -, he⟩; exact Z.edgeSet_subset_arcSet he, fun he ↦ ?_⟩
    let c := (zigZagGraph N).connectedComponentMk ⟨e, he⟩
    refine ⟨edgeInduce N (Subtype.val '' c.supp),
      hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mpr ⟨c, rfl⟩, ?_⟩
    rw [edgeSet_edgeInduce_of_subset (supp_val_sub c)]
    exact ⟨⟨e, he⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨e, he⟩).mpr rfl, rfl⟩

/-- Existence and uniqueness of the maximal zig-zag trail decomposition of `N`. -/
theorem existsUnique_maximalZigZagDecomposition (hN : IsRootedBinaryPhylogeneticNetwork N) :
    ∃! 𝒟 : Set (Subdigraph N), IsDecomposition N 𝒟 ∧ ∀ Z ∈ 𝒟, IsMaximalZigZagTrail N Z := by
  refine ⟨(zigZagDecomp N : Set (Subdigraph N)),
    ⟨hN.isDecomposition_zigZagDecomp, fun Z hZ ↦ mem_zigZagDecomp_iff.mp hZ⟩, ?_⟩
  rintro 𝒟 ⟨hD, hmax⟩; ext Z; simp only [Finset.mem_coe, mem_zigZagDecomp_iff]
  refine ⟨fun hZ𝒟 ↦ hmax Z hZ𝒟, fun hZmax ↦ ?_⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Z.edgeCount_def ▸ hZmax.prop.2.1)
  have heZ : x ∈ Z.edgeSet := Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp hx)
  obtain ⟨H, ⟨hH𝒟, heH⟩, -⟩ := hD.existsUnique_mem_edgeSet (Z.edgeSet_subset_arcSet heZ)
  exact (by_contra fun hne ↦ Set.disjoint_left.mp
    (hN.isDecomposition_zigZagDecomp.pairwiseDisjoint_edgeSet
      (mem_zigZagDecomp_iff.mpr hZmax) (mem_zigZagDecomp_iff.mpr (hmax H hH𝒟)) hne)
      heZ heH : Z = H) ▸ hH𝒟

/-- The edge counts of the maximal zig-zag trails in `zigZagDecomp N` sum to `N.arcCount`. -/
theorem sum_edgeCount_zigZagDecomp (hN : IsRootedBinaryPhylogeneticNetwork N) :
    ∑ Z ∈ zigZagDecomp N, Z.edgeCount = N.arcCount := by
  classical
  have hD := hN.isDecomposition_zigZagDecomp
  have hdisj : (zigZagDecomp N : Set (Subdigraph N)).PairwiseDisjoint Subdigraph.edgeFinset :=
    fun Z₁ h₁ Z₂ h₂ hne ↦ Finset.disjoint_coe.mp <| by
      rw [Subdigraph.coe_edgeFinset, Subdigraph.coe_edgeFinset]
      exact hD.pairwiseDisjoint_edgeSet h₁ h₂ hne
  have hbi : (zigZagDecomp N).biUnion Subdigraph.edgeFinset = arcFinset N := by
    rw [← Finset.coe_inj, Finset.coe_biUnion, coe_arcFinset]
    simp_rw [Subdigraph.coe_edgeFinset]; exact hD.biUnion_edgeSet
  rw [← card_arcFinset, ← hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun Z _ ↦ Z.edgeCount_def

end IsRootedBinaryPhylogeneticNetwork
end DegreeAndComponents

end Papers.arxiv_2505_11947
