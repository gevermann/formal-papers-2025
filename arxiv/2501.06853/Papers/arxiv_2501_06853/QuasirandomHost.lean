module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Marcelo
   Sales, Mathias Schacht, "Relative Tur\'an densities of ordered graphs", arXiv:2501.06853,
   https://arxiv.org/abs/2501.06853v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06853.QuasirandomBipartite
public import Papers.arxiv_2501_06853.SimplexInequality

/-!
# Recursive Quasirandom Host Graphs and Partition Forward-Edge Bound

This module formalizes the recursive Arman--Rödl--Sales quasirandom host graphs `G_ε(n, d)` on
`Fin n` from Section 3 of `arXiv:2501.06853v1`, built on top of the bipartite building blocks
`B_ε(n, d)` in `Papers.arxiv_2501_06853.QuasirandomBipartite` and the quadratic simplex
potential `h_d(α)` in `Papers.arxiv_2501_06853.SimplexInequality`. We establish existence for
all sufficiently large multiples of `2^d`, the base-depth identification `G_ε(n, 1) = B_ε(n, 1)`
as the complete half-bipartite graph, the inductive edge-count identity
`e(G_ε(n, d)) = d n² / 2^(d+1)`, and the partition forward-edge upper bound
`(h_d(α) + d ε) n² / 2^(d+2)`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_06853.ARSGraphDefined`, `Papers.arxiv_2501_06853.arsGraph`,
  `Papers.arxiv_2501_06853.exists_arsGraphDefined`,
  `Papers.arxiv_2501_06853.arsGraph_one_eq_completeBipartite`,
  `Papers.arxiv_2501_06853.ncard_edgeSet_arsGraph`, and
  `Papers.arxiv_2501_06853.card_edgeFinset_arsGraph`: recursive construction, existence,
  depth-`1` characterization, and exact edge count of `G_ε(n, d)`.
* `Papers.arxiv_2501_06853.forwardPartitionEdgeCount`,
  `Papers.arxiv_2501_06853.partitionWeights_mem_stdSimplex`,
  `Papers.arxiv_2501_06853.arsGraph_forwardPartitionEdgeCount_le`,
  `Papers.arxiv_2501_06853.arsGraph_forwardFiberEdgeCount_le`,
  `Papers.arxiv_2501_06853.ncard_edgeSet_le_forwardPartitionEdgeCount_of_strictMono`, and
  `Papers.arxiv_2501_06853.card_edgeFinset_le_forwardPartitionEdgeCount_of_strictMono`:
  recursive upper bound on monotone cross-part edges across any `k`-partition of `Fin n`.

## Source correspondence

* Section 3, recursive definition of `G_ε(n, d)`, special case `G_ε(n, 1) = B_ε(n, 1)`, and
  Equation `(3.2)` (`\eqref{eq:2345}`, `main.tex` lines 541--574): `ARSGraphDefined`, `arsGraph`,
  `exists_arsGraphDefined`, `arsGraph_one_eq_completeBipartite`, `ncard_edgeSet_arsGraph`,
  `card_edgeFinset_arsGraph`.
* Section 3, Lemma 3.2 (`main.tex` lines 577--621): `forwardPartitionEdgeCount`,
  `partitionWeights_mem_stdSimplex`, `arsGraph_forwardPartitionEdgeCount_le`,
  `arsGraph_forwardFiberEdgeCount_le`,
  `ncard_edgeSet_le_forwardPartitionEdgeCount_of_strictMono`,
  `card_edgeFinset_le_forwardPartitionEdgeCount_of_strictMono`.
-/

public section

namespace Papers.arxiv_2501_06853

open Convexity Finset

/-! ### Ordered-edge counting helpers -/

private lemma card_edgeFinset_eq_ncard_edgeSet {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] : #G.edgeFinset = G.edgeSet.ncard := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_edgeSet_eq_card_ordered {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard = by
      classical
      exact #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2) := by
  classical
  rw [← card_edgeFinset_eq_ncard_edgeSet G]
  symm
  refine Finset.card_bij (fun (p : Fin n × Fin n) _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact G.mem_edgeFinset.mpr hp.2.2
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_filter] at hp₁ hp₂
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hlt₁ := hp₁.2.1
      have hlt₂ := hp₂.2.1
      rw [h1, h2] at hlt₁
      exact lt_asymm hlt₁ hlt₂
  · intro e he
    rw [G.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.mem_edgeSet] at he
      rcases lt_or_gt_of_ne (G.ne_of_adj he) with huv | hvu
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, he⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, G.adj_symm he⟩,
          Sym2.eq_swap⟩

/-! ### Recursive host graphs `G_ε(n, d)` and edge count -/

/-- Recursive existence predicate for the Arman--Rödl--Sales host graph `G_ε(n, d)`. -/
def ARSGraphDefined (k : ℕ) (ε : ℝ) : ℕ → ℕ → Prop
  | n, 0 => 1 ≤ n
  | n, d + 1 =>
      2 ∣ n ∧ ARSGraphDefined k ε (n / 2) d ∧ ∃ B, IsARSBipartite k ε n (d + 1) B

@[simp]
theorem arsGraphDefined_zero (k : ℕ) (ε : ℝ) (n : ℕ) :
    ARSGraphDefined k ε n 0 ↔ 1 ≤ n := by
  rfl

@[simp]
theorem arsGraphDefined_succ (k : ℕ) (ε : ℝ) (n d : ℕ) :
    ARSGraphDefined k ε n (d + 1) ↔
      2 ∣ n ∧ ARSGraphDefined k ε (n / 2) d ∧ ∃ B, IsARSBipartite k ε n (d + 1) B := by
  rfl

/-- Whenever `ARSGraphDefined k ε n d` holds, the vertex count `n` is positive. -/
theorem ARSGraphDefined.one_le {k n d : ℕ} {ε : ℝ} (h : ARSGraphDefined k ε n d) : 1 ≤ n := by
  induction d generalizing n with
  | zero => exact h
  | succ d ih =>
    have h1 := ih h.2.1
    omega

/-- Whenever `ARSGraphDefined k ε n d` holds, `2 ^ d` divides `n`. -/
theorem ARSGraphDefined.two_pow_dvd {k n d : ℕ} {ε : ℝ} (h : ARSGraphDefined k ε n d) :
    2 ^ d ∣ n := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    obtain ⟨heven, hrec, _⟩ := h
    obtain ⟨m, rfl⟩ := heven
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv] at hrec
    obtain ⟨q, rfl⟩ := ih hrec
    exact ⟨q, by ring⟩

/-- For every `k ≥ 1`, `d : ℕ`, and `ε > 0`, the graph `G_ε(2^d q, d)` is defined for all
sufficiently large `q`. -/
theorem exists_arsGraphDefined {k : ℕ} (hk : 1 ≤ k) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q ≥ q₀, ARSGraphDefined k ε (2 ^ d * q) d := by
  induction d with
  | zero =>
    exact ⟨1, le_rfl, fun q hq ↦ by simpa using hq⟩
  | succ d ih =>
    obtain ⟨q₁, hq₁, hrec⟩ := ih
    obtain ⟨q₂, hq₂, hbip⟩ := exists_isARSBipartite hk (Nat.succ_pos d) hε
    refine ⟨max q₁ q₂, le_trans hq₁ (le_max_left _ _), fun q hq ↦ ?_⟩
    have hge₁ : q₁ ≤ q := le_trans (le_max_left _ _) hq
    have hge₂ : q₂ ≤ q := le_trans (le_max_right _ _) hq
    have heven : 2 ∣ 2 ^ (d + 1) * q := ⟨2 ^ d * q, by ring⟩
    have hdiv : 2 ^ (d + 1) * q / 2 = 2 ^ d * q := by
      have hmul : 2 ^ (d + 1) * q = 2 * (2 ^ d * q) := by ring
      rw [hmul]
      omega
    rw [arsGraphDefined_succ, hdiv]
    exact ⟨heven, hrec q hge₁, hbip q hge₂⟩

private def glueARSGraph {n : ℕ} (G₀ : SimpleGraph (Fin (n / 2))) (B : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v :=
    (∃ i j : Fin (n / 2), u = leftEmb n i ∧ v = leftEmb n j ∧ G₀.Adj i j) ∨
    (∃ i j : Fin (n / 2), u = rightEmb n i ∧ v = rightEmb n j ∧ G₀.Adj i j) ∨
    (((u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n)) ∧ B.Adj u v)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨i, j, hu, hv, hadj⟩ | ⟨i, j, hu, hv, hadj⟩ | ⟨hhalf, hadj⟩
    · exact Or.inl ⟨j, i, hv, hu, G₀.adj_symm hadj⟩
    · exact Or.inr (Or.inl ⟨j, i, hv, hu, G₀.adj_symm hadj⟩)
    · exact Or.inr (Or.inr ⟨hhalf.elim (fun h1 ↦ Or.inr h1.symm) (fun h1 ↦ Or.inl h1.symm),
        B.adj_symm hadj⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨i, j, rfl, heq, hadj⟩ | ⟨i, j, rfl, heq, hadj⟩ | ⟨_, hadj⟩
    · exact G₀.loopless.irrefl i ((leftEmb n).injective heq ▸ hadj)
    · exact G₀.loopless.irrefl i ((rightEmb n).injective heq ▸ hadj)
    · exact B.loopless.irrefl u hadj⟩

@[simp]
private lemma glueARSGraph_adj {n : ℕ} {G₀ : SimpleGraph (Fin (n / 2))}
    {B : SimpleGraph (Fin n)} {u v : Fin n} :
    (glueARSGraph G₀ B).Adj u v ↔
      (∃ i j : Fin (n / 2), u = leftEmb n i ∧ v = leftEmb n j ∧ G₀.Adj i j) ∨
      (∃ i j : Fin (n / 2), u = rightEmb n i ∧ v = rightEmb n j ∧ G₀.Adj i j) ∨
      (((u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n)) ∧ B.Adj u v) :=
  Iff.rfl

private lemma glueARSGraph_adj_left {n : ℕ} {G₀ : SimpleGraph (Fin (n / 2))}
    {B : SimpleGraph (Fin n)} (i j : Fin (n / 2)) :
    (glueARSGraph G₀ B).Adj (leftEmb n i) (leftEmb n j) ↔ G₀.Adj i j := by
  constructor
  · rintro (⟨i', j', hi, hj, hadj⟩ | ⟨i', _, hi, _, _⟩ | ⟨hhalf, _⟩)
    · rwa [(leftEmb n).injective hi, (leftEmb n).injective hj]
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
        (leftEmb_mem_leftHalf i) (hi ▸ rightEmb_mem_rightHalf i')
    · exfalso
      rcases hhalf with ⟨_, hvR⟩ | ⟨huR, _⟩
      · exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
          (leftEmb_mem_leftHalf j) hvR
      · exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
          (leftEmb_mem_leftHalf i) huR
  · exact fun hadj ↦ Or.inl ⟨i, j, rfl, rfl, hadj⟩

private lemma glueARSGraph_adj_right {n : ℕ} {G₀ : SimpleGraph (Fin (n / 2))}
    {B : SimpleGraph (Fin n)} (i j : Fin (n / 2)) :
    (glueARSGraph G₀ B).Adj (rightEmb n i) (rightEmb n j) ↔ G₀.Adj i j := by
  constructor
  · rintro (⟨i', _, hi, _, _⟩ | ⟨i', j', hi, hj, hadj⟩ | ⟨hhalf, _⟩)
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
        (hi ▸ leftEmb_mem_leftHalf i') (rightEmb_mem_rightHalf i)
    · rwa [(rightEmb n).injective hi, (rightEmb n).injective hj]
    · exfalso
      rcases hhalf with ⟨huL, _⟩ | ⟨_, hvL⟩
      · exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
          huL (rightEmb_mem_rightHalf i)
      · exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
          hvL (rightEmb_mem_rightHalf j)
  · exact fun hadj ↦ Or.inr (Or.inl ⟨i, j, rfl, rfl, hadj⟩)

private lemma glueARSGraph_adj_cross {n : ℕ} {G₀ : SimpleGraph (Fin (n / 2))}
    {B : SimpleGraph (Fin n)} {u v : Fin n} (hu : u ∈ leftHalf n) (hv : v ∈ rightHalf n) :
    (glueARSGraph G₀ B).Adj u v ↔ B.Adj u v := by
  constructor
  · rintro (⟨_, j', _, rfl, _⟩ | ⟨i', _, rfl, _, _⟩ | ⟨_, hadj⟩)
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n) (leftEmb_mem_leftHalf j') hv
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n) hu (rightEmb_mem_rightHalf i')
    · exact hadj
  · exact fun hadj ↦ Or.inr (Or.inr ⟨Or.inl ⟨hu, hv⟩, hadj⟩)

/-- Recursive Arman--Rödl--Sales graph `G_ε(n, d)` on `Fin n`. -/
noncomputable def arsGraph (k : ℕ) (ε : ℝ) : (n d : ℕ) → SimpleGraph (Fin n)
  | _, 0 => ⊥
  | n, d + 1 => by
      classical
      exact if h : 2 ∣ n ∧ ∃ B, IsARSBipartite k ε n (d + 1) B then
        glueARSGraph (arsGraph k ε (n / 2) d) (Classical.choose h.2)
      else
        ⊥

@[simp]
theorem arsGraph_zero (k : ℕ) (ε : ℝ) (n : ℕ) : arsGraph k ε n 0 = ⊥ := by rfl

private lemma arsGraph_succ_eq_glue {k n d : ℕ} {ε : ℝ}
    (hdef : ARSGraphDefined k ε n (d + 1)) :
    ∃ B, IsARSBipartite k ε n (d + 1) B ∧
      arsGraph k ε n (d + 1) = glueARSGraph (arsGraph k ε (n / 2) d) B := by
  classical
  have hex : 2 ∣ n ∧ ∃ B, IsARSBipartite k ε n (d + 1) B := ⟨hdef.1, hdef.2.2⟩
  refine ⟨Classical.choose hex.2, Classical.choose_spec hex.2, ?_⟩
  rw [arsGraph]
  split_ifs
  rfl

/-- At depth `d = 1`, for every `k ≥ 1`, `ε > 0`, and even `n ≥ 2`, `G_ε(n, 1)` is defined and
equals the complete bipartite graph between `leftHalf n` and `rightHalf n`. -/
theorem arsGraph_one_eq_completeBipartite {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 2 ≤ n) (heven : 2 ∣ n) :
    ARSGraphDefined k ε n 1 ∧
      ∀ u v : Fin n, (arsGraph k ε n 1).Adj u v ↔
        (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n) := by
  have hdef : ARSGraphDefined k ε n 1 := by
    rw [arsGraphDefined_succ, arsGraphDefined_zero]
    exact ⟨heven, by omega, exists_isARSBipartite_one hk hε hn heven⟩
  refine ⟨hdef, fun u v ↦ ?_⟩
  obtain ⟨B, hB, hglue⟩ := arsGraph_succ_eq_glue hdef
  rw [hglue, arsGraph_zero, glueARSGraph_adj]
  simp only [SimpleGraph.bot_adj, and_false, exists_false, false_or]
  have hB_iff := hB.adj_one_iff u v
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hB_iff.mpr h⟩⟩

private lemma card_ordered_split_halves {n : ℕ} (S : Finset (Fin n × Fin n))
    (hord : ∀ p ∈ S, p.1 < p.2) :
    #S = #(S.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ leftHalf n) +
      #(S.filter fun p ↦ p.1 ∈ rightHalf n ∧ p.2 ∈ rightHalf n) +
      #(S.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ rightHalf n) := by
  set S_L := S.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ leftHalf n
  set S_R := S.filter fun p ↦ p.1 ∈ rightHalf n ∧ p.2 ∈ rightHalf n
  set S_B := S.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ rightHalf n
  have hpart : S = S_L ∪ S_R ∪ S_B := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, S_L, S_R, S_B, Finset.mem_filter, mem_leftHalf, mem_rightHalf]
    refine ⟨fun hS ↦ ?_, fun h ↦ ?_⟩
    · have huv : u.val < v.val := hord (u, v) hS
      by_cases hu : u.val < n / 2
      · by_cases hv : v.val < n / 2
        · exact Or.inl (Or.inl ⟨hS, hu, hv⟩)
        · exact Or.inr ⟨hS, hu, by omega⟩
      · exact Or.inl (Or.inr ⟨hS, by omega, by omega⟩)
    · rcases h with (⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩ <;> exact hS
  have hdisj_LR : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]
    intro ⟨u, _⟩ hL hR
    exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
      (Finset.mem_filter.mp hL).2.1 (Finset.mem_filter.mp hR).2.1
  have hdisj_LR_B : Disjoint (S_L ∪ S_R) S_B := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ hLR hB
    obtain ⟨_, huL, hvR⟩ := Finset.mem_filter.mp hB
    rcases Finset.mem_union.mp hLR with hL | hR
    · exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
        (Finset.mem_filter.mp hL).2.2 hvR
    · exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
        huL (Finset.mem_filter.mp hR).2.1
  rw [hpart, Finset.card_union_of_disjoint hdisj_LR_B, Finset.card_union_of_disjoint hdisj_LR]

private lemma ncard_edgeSet_glueARSGraph {n : ℕ} (heven : 2 ∣ n)
    (G₀ : SimpleGraph (Fin (n / 2))) (B : SimpleGraph (Fin n))
    (hbip : ∀ ⦃u v : Fin n⦄, B.Adj u v →
      (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n)) :
    (glueARSGraph G₀ B).edgeSet.ncard =
      G₀.edgeSet.ncard + G₀.edgeSet.ncard + B.edgeSet.ncard := by
  classical
  set S := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ (glueARSGraph G₀ B).Adj p.1 p.2
  set S₀ := Finset.univ.filter fun p : Fin (n / 2) × Fin (n / 2) ↦ p.1 < p.2 ∧ G₀.Adj p.1 p.2
  have hcard_L :
      #(S.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ leftHalf n) = G₀.edgeSet.ncard := by
    rw [ncard_edgeSet_eq_card_ordered G₀]
    have hmap : S₀.map (Function.Embedding.prodMap (leftEmb n) (leftEmb n)) =
        S.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ leftHalf n := by
      ext ⟨u, v⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S₀, S,
        Function.Embedding.coe_prodMap]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨hij, hadj⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨leftEmb_lt_iff.mpr hij, (glueARSGraph_adj_left i j).mpr hadj⟩,
          leftEmb_mem_leftHalf i, leftEmb_mem_leftHalf j⟩
      · rintro ⟨⟨huv, hadj⟩, huL, hvL⟩
        obtain ⟨i, rfl⟩ := exists_leftEmb_of_mem_leftHalf huL
        obtain ⟨j, rfl⟩ := exists_leftEmb_of_mem_leftHalf hvL
        exact ⟨(i, j), ⟨leftEmb_lt_iff.mp huv, (glueARSGraph_adj_left i j).mp hadj⟩, rfl⟩
    rw [← hmap, Finset.card_map]
  have hcard_R :
      #(S.filter fun p ↦ p.1 ∈ rightHalf n ∧ p.2 ∈ rightHalf n) = G₀.edgeSet.ncard := by
    rw [ncard_edgeSet_eq_card_ordered G₀]
    have hmap : S₀.map (Function.Embedding.prodMap (rightEmb n) (rightEmb n)) =
        S.filter fun p ↦ p.1 ∈ rightHalf n ∧ p.2 ∈ rightHalf n := by
      ext ⟨u, v⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S₀, S,
        Function.Embedding.coe_prodMap]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨hij, hadj⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨rightEmb_lt_iff.mpr hij, (glueARSGraph_adj_right i j).mpr hadj⟩,
          rightEmb_mem_rightHalf i, rightEmb_mem_rightHalf j⟩
      · rintro ⟨⟨huv, hadj⟩, huR, hvR⟩
        obtain ⟨i, rfl⟩ := exists_rightEmb_of_mem_rightHalf heven huR
        obtain ⟨j, rfl⟩ := exists_rightEmb_of_mem_rightHalf heven hvR
        exact ⟨(i, j), ⟨rightEmb_lt_iff.mp huv, (glueARSGraph_adj_right i j).mp hadj⟩, rfl⟩
    rw [← hmap, Finset.card_map]
  have hcard_B :
      #(S.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ rightHalf n) = B.edgeSet.ncard := by
    rw [ncard_edgeSet_eq_crossEdgeCount_halves B hbip, crossEdgeCount_eq_card_filter]
    congr 1
    ext ⟨u, v⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨⟨_, hadj⟩, huL, hvR⟩
      exact ⟨⟨huL, hvR⟩, (glueARSGraph_adj_cross huL hvR).mp hadj⟩
    · rintro ⟨⟨huL, hvR⟩, hB_adj⟩
      have huv : u < v :=
        Fin.lt_def.mpr (lt_of_lt_of_le (mem_leftHalf.mp huL) (mem_rightHalf.mp hvR))
      exact ⟨⟨huv, (glueARSGraph_adj_cross huL hvR).mpr hB_adj⟩, huL, hvR⟩
  rw [ncard_edgeSet_eq_card_ordered (glueARSGraph G₀ B)]
  change #S = _
  rw [card_ordered_split_halves S (fun _ hp ↦ (Finset.mem_filter.mp hp).2.1),
    hcard_L, hcard_R, hcard_B]

/-- Exact edge count `e(G_ε(n, d)) = d n² / 2^(d+1)` whenever `G_ε(n, d)` is defined. -/
theorem ncard_edgeSet_arsGraph {k n d : ℕ} {ε : ℝ} (hdef : ARSGraphDefined k ε n d) :
    ((arsGraph k ε n d).edgeSet.ncard : ℝ) =
      (d : ℝ) * (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 1) := by
  induction d generalizing n with
  | zero =>
    simp
  | succ d ih =>
    obtain ⟨B, hB, hglue⟩ := arsGraph_succ_eq_glue hdef
    have heven : 2 ∣ n := hdef.1
    rw [hglue, ncard_edgeSet_glueARSGraph heven _ B hB.bipartite]
    push_cast
    rw [ih hdef.2.1, hB.ncard_edgeSet]
    obtain ⟨m, rfl⟩ := heven
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    push_cast
    ring

/-- Finset-cardinality form of `ncard_edgeSet_arsGraph`. -/
theorem card_edgeFinset_arsGraph {k n d : ℕ} {ε : ℝ} (hdef : ARSGraphDefined k ε n d)
    [Fintype (arsGraph k ε n d).edgeSet] :
    (#(arsGraph k ε n d).edgeFinset : ℝ) =
      (d : ℝ) * (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 1) := by
  rw [card_edgeFinset_eq_ncard_edgeSet]
  exact ncard_edgeSet_arsGraph hdef

/-! ### Partition forward-edge count and recursive potential bound -/

/-- Number of edges `xy` of `G` with `x < y` and `x ∈ V i`, `y ∈ V j` for some `i < j`. -/
noncomputable def forwardPartitionEdgeCount {n k : ℕ} (G : SimpleGraph (Fin n))
    (V : Fin k → Finset (Fin n)) : ℕ := by
  classical
  exact #(Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ∃ i j : Fin k, i < j ∧ p.1 ∈ V i ∧ p.2 ∈ V j)

/-- Filter characterization of `forwardPartitionEdgeCount` for decidable adjacency. -/
theorem forwardPartitionEdgeCount_eq_card_filter {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (V : Fin k → Finset (Fin n)) :
    forwardPartitionEdgeCount G V =
      #(Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ∃ i j : Fin k, i < j ∧ p.1 ∈ V i ∧ p.2 ∈ V j) := by
  rw [forwardPartitionEdgeCount]
  congr 1
  ext p
  simp

@[simp]
theorem forwardPartitionEdgeCount_bot {n k : ℕ} (V : Fin k → Finset (Fin n)) :
    forwardPartitionEdgeCount (⊥ : SimpleGraph (Fin n)) V = 0 := by
  simp [forwardPartitionEdgeCount]

/-- Normalized part sizes `α_i = |V_i| / n` of a `k`-partition of `Fin n` (`1 ≤ n`) lie in the
standard simplex `Δ_k`. -/
theorem partitionWeights_mem_stdSimplex {n k : ℕ} (hn : 1 ≤ n)
    (V : Fin k → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hcov : Finset.univ.biUnion V = Finset.univ) :
    (fun i : Fin k ↦ (#(V i) : ℝ) / (n : ℝ)) ∈
      Set.range fun t : StdSimplex ℝ (Fin k) ↦ ⇑t.weights := by
  have hn_ne : (n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)).ne'
  refine StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
  rw [← Finset.sum_div]
  have hsum_nat : ∑ i : Fin k, #(V i) = n := by
    have hcard := congrArg Finset.card hcov
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij), Finset.card_univ,
      Fintype.card_fin] at hcard
    exact hcard
  have hsum_real : (∑ i : Fin k, (#(V i) : ℝ)) = (n : ℝ) := by exact_mod_cast hsum_nat
  rw [hsum_real, div_self hn_ne]

private lemma forwardPartitionEdgeCount_glueARSGraph {n k : ℕ} (heven : 2 ∣ n)
    (G₀ : SimpleGraph (Fin (n / 2))) (B : SimpleGraph (Fin n))
    (V : Fin k → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) :
    forwardPartitionEdgeCount (glueARSGraph G₀ B) V =
      forwardPartitionEdgeCount G₀
          (fun i ↦ Finset.univ.filter fun x : Fin (n / 2) ↦ leftEmb n x ∈ V i) +
        forwardPartitionEdgeCount G₀
          (fun i ↦ Finset.univ.filter fun x : Fin (n / 2) ↦ rightEmb n x ∈ V i) +
        ∑ i : Fin k, crossEdgeCount B (V i ∩ leftHalf n)
          ((Finset.univ.filter fun j : Fin k ↦ i < j).biUnion fun j ↦ V j ∩ rightHalf n) := by
  classical
  let V_L : Fin k → Finset (Fin (n / 2)) :=
    fun i ↦ Finset.univ.filter fun x : Fin (n / 2) ↦ leftEmb n x ∈ V i
  let V_R : Fin k → Finset (Fin (n / 2)) :=
    fun i ↦ Finset.univ.filter fun x : Fin (n / 2) ↦ rightEmb n x ∈ V i
  set Ω := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ (glueARSGraph G₀ B).Adj p.1 p.2 ∧
      ∃ i j : Fin k, i < j ∧ p.1 ∈ V i ∧ p.2 ∈ V j
  have hcard_L :
      #(Ω.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ leftHalf n) =
        forwardPartitionEdgeCount G₀ V_L := by
    rw [forwardPartitionEdgeCount_eq_card_filter]
    set Ω₀_L := Finset.univ.filter fun p : Fin (n / 2) × Fin (n / 2) ↦
      p.1 < p.2 ∧ G₀.Adj p.1 p.2 ∧ ∃ i j : Fin k, i < j ∧ p.1 ∈ V_L i ∧ p.2 ∈ V_L j
    have hmap : Ω₀_L.map (Function.Embedding.prodMap (leftEmb n) (leftEmb n)) =
        Ω.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ leftHalf n := by
      ext ⟨u, v⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Ω₀_L, Ω, V_L,
        Function.Embedding.coe_prodMap]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hxy, hadj, i, j, hij, hxV, hyV⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨leftEmb_lt_iff.mpr hxy, (glueARSGraph_adj_left x y).mpr hadj,
          i, j, hij, hxV, hyV⟩, leftEmb_mem_leftHalf x, leftEmb_mem_leftHalf y⟩
      · rintro ⟨⟨huv, hadj, i, j, hij, huV, hvV⟩, huL, hvL⟩
        obtain ⟨x, rfl⟩ := exists_leftEmb_of_mem_leftHalf huL
        obtain ⟨y, rfl⟩ := exists_leftEmb_of_mem_leftHalf hvL
        exact ⟨(x, y), ⟨leftEmb_lt_iff.mp huv, (glueARSGraph_adj_left x y).mp hadj,
          i, j, hij, huV, hvV⟩, rfl⟩
    rw [← hmap, Finset.card_map]
  have hcard_R :
      #(Ω.filter fun p ↦ p.1 ∈ rightHalf n ∧ p.2 ∈ rightHalf n) =
        forwardPartitionEdgeCount G₀ V_R := by
    rw [forwardPartitionEdgeCount_eq_card_filter]
    set Ω₀_R := Finset.univ.filter fun p : Fin (n / 2) × Fin (n / 2) ↦
      p.1 < p.2 ∧ G₀.Adj p.1 p.2 ∧ ∃ i j : Fin k, i < j ∧ p.1 ∈ V_R i ∧ p.2 ∈ V_R j
    have hmap : Ω₀_R.map (Function.Embedding.prodMap (rightEmb n) (rightEmb n)) =
        Ω.filter fun p ↦ p.1 ∈ rightHalf n ∧ p.2 ∈ rightHalf n := by
      ext ⟨u, v⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Ω₀_R, Ω, V_R,
        Function.Embedding.coe_prodMap]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hxy, hadj, i, j, hij, hxV, hyV⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨rightEmb_lt_iff.mpr hxy, (glueARSGraph_adj_right x y).mpr hadj,
          i, j, hij, hxV, hyV⟩, rightEmb_mem_rightHalf x, rightEmb_mem_rightHalf y⟩
      · rintro ⟨⟨huv, hadj, i, j, hij, huV, hvV⟩, huR, hvR⟩
        obtain ⟨x, rfl⟩ := exists_rightEmb_of_mem_rightHalf heven huR
        obtain ⟨y, rfl⟩ := exists_rightEmb_of_mem_rightHalf heven hvR
        exact ⟨(x, y), ⟨rightEmb_lt_iff.mp huv, (glueARSGraph_adj_right x y).mp hadj,
          i, j, hij, huV, hvV⟩, rfl⟩
    rw [← hmap, Finset.card_map]
  have hcard_B :
      #(Ω.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ rightHalf n) =
        ∑ i : Fin k, crossEdgeCount B (V i ∩ leftHalf n)
          ((Finset.univ.filter fun j : Fin k ↦ i < j).biUnion fun j ↦ V j ∩ rightHalf n) := by
    let F : Fin k → Finset (Fin n × Fin n) := fun i ↦
      ((V i ∩ leftHalf n) ×ˢ
        ((Finset.univ.filter fun j : Fin k ↦ i < j).biUnion fun j ↦ V j ∩ rightHalf n)).filter
          fun p ↦ B.Adj p.1 p.2
    have hΩB_eq : (Ω.filter fun p ↦ p.1 ∈ leftHalf n ∧ p.2 ∈ rightHalf n) =
        Finset.univ.biUnion F := by
      ext ⟨u, v⟩
      simp only [Ω, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, F,
        Finset.mem_product, Finset.mem_inter]
      constructor
      · rintro ⟨⟨_, hadj, i, j, hij, huV, hvV⟩, huL, hvR⟩
        exact ⟨i, ⟨⟨huV, huL⟩, j, hij, hvV, hvR⟩, (glueARSGraph_adj_cross huL hvR).mp hadj⟩
      · rintro ⟨i, ⟨⟨huV, huL⟩, j, hij, hvV, hvR⟩, hB_adj⟩
        have huv : u < v :=
          Fin.lt_def.mpr (lt_of_lt_of_le (mem_leftHalf.mp huL) (mem_rightHalf.mp hvR))
        exact ⟨⟨huv, (glueARSGraph_adj_cross huL hvR).mpr hB_adj, i, j, hij, huV, hvV⟩,
          huL, hvR⟩
    have hF_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) F := by
      intro i₁ _ i₂ _ hne
      change Disjoint (F i₁) (F i₂)
      rw [Finset.disjoint_left]
      intro ⟨u, _⟩ h₁ h₂
      have hu₁ : u ∈ V i₁ := (Finset.mem_inter.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp h₁).1).1).1
      have hu₂ : u ∈ V i₂ := (Finset.mem_inter.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp h₂).1).1).1
      exact Finset.disjoint_left.mp (hdisj hne) hu₁ hu₂
    rw [hΩB_eq, Finset.card_biUnion hF_disj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [crossEdgeCount_eq_card_filter]
  rw [forwardPartitionEdgeCount_eq_card_filter]
  change #Ω = _
  rw [card_ordered_split_halves Ω (fun _ hp ↦ (Finset.mem_filter.mp hp).2.1),
    hcard_L, hcard_R, hcard_B]

/-- Recursive upper bound on monotone cross-part edges in `G_ε(n, d)`: for any partition
`V : Fin k → Finset (Fin n)` with `α_i = |V_i| / n`, the number of edges `xy` with `x < y` and
`x ∈ V_i`, `y ∈ V_j` (`i < j`) is at most `(h_d(α) + d ε) n² / 2^(d+2)`. -/
theorem arsGraph_forwardPartitionEdgeCount_le {k n d : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hdef : ARSGraphDefined k ε n d) (V : Fin k → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hcov : Finset.univ.biUnion V = Finset.univ) :
    (forwardPartitionEdgeCount (arsGraph k ε n d) V : ℝ) ≤
      (pathPotential k d (fun i ↦ (#(V i) : ℝ) / (n : ℝ)) + (d : ℝ) * ε) *
        (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 2) := by
  have hk_ne : (k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two hk)).ne'
  induction d generalizing n with
  | zero =>
    rw [arsGraph_zero, forwardPartitionEdgeCount_bot, Nat.cast_zero]
    have hα := partitionWeights_mem_stdSimplex hdef.one_le V hdisj hcov
    have hpot_nn := pathPotential_nonneg_of_mem_stdSimplex (d := 0) hα
    have hε_nn : 0 ≤ (0 : ℝ) * ε := mul_nonneg le_rfl hε.le
    exact div_nonneg (mul_nonneg (add_nonneg hpot_nn hε_nn) (sq_nonneg _))
      (pow_nonneg (by norm_num) _)
  | succ d ih =>
    obtain ⟨B, hB, hglue⟩ := arsGraph_succ_eq_glue hdef
    have heven : 2 ∣ n := hdef.1
    have hrec : ARSGraphDefined k ε (n / 2) d := hdef.2.1
    have hn_half_pos : 1 ≤ n / 2 := hrec.one_le
    have hn_pos : 1 ≤ n := hdef.one_le
    have hnm : n = 2 * (n / 2) := by
      obtain ⟨q, hq⟩ := heven
      omega
    let V_L : Fin k → Finset (Fin (n / 2)) :=
      fun i ↦ Finset.univ.filter fun x : Fin (n / 2) ↦ leftEmb n x ∈ V i
    let V_R : Fin k → Finset (Fin (n / 2)) :=
      fun i ↦ Finset.univ.filter fun x : Fin (n / 2) ↦ rightEmb n x ∈ V i
    have hVL_disj : Pairwise fun i j ↦ Disjoint (V_L i) (V_L j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact Finset.disjoint_left.mp (hdisj hij)
        (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
    have hVR_disj : Pairwise fun i j ↦ Disjoint (V_R i) (V_R j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact Finset.disjoint_left.mp (hdisj hij)
        (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
    have hVL_cov : Finset.univ.biUnion V_L = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, V_L, Finset.mem_filter]
      have hx_univ : leftEmb n x ∈ Finset.univ.biUnion V := by
        rw [hcov]
        exact Finset.mem_univ _
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx_univ
      exact ⟨i, hi⟩
    have hVR_cov : Finset.univ.biUnion V_R = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, V_R, Finset.mem_filter]
      have hx_univ : rightEmb n x ∈ Finset.univ.biUnion V := by
        rw [hcov]
        exact Finset.mem_univ _
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx_univ
      exact ⟨i, hi⟩
    have hcard_VL : ∀ i : Fin k, #(V_L i) = #(V i ∩ leftHalf n) := by
      intro i
      have hmap := map_leftEmb_filter_eq (V i ∩ leftHalf n) Finset.inter_subset_right
      have hfeq :
          (Finset.univ.filter fun x : Fin (n / 2) ↦ leftEmb n x ∈ V i ∩ leftHalf n) = V_L i := by
        ext x
        simp [V_L]
      rw [hfeq] at hmap
      rw [← hmap, Finset.card_map]
    have hcard_VR : ∀ i : Fin k, #(V_R i) = #(V i ∩ rightHalf n) := by
      intro i
      have hmap := map_rightEmb_filter_eq heven (V i ∩ rightHalf n) Finset.inter_subset_right
      have hfeq :
          (Finset.univ.filter fun x : Fin (n / 2) ↦ rightEmb n x ∈ V i ∩ rightHalf n) =
            V_R i := by
        ext x
        simp [V_R]
      rw [hfeq] at hmap
      rw [← hmap, Finset.card_map]
    have hcard_sum : ∀ i : Fin k, #(V_L i) + #(V_R i) = #(V i) := by
      intro i
      have hd_sub : Disjoint (V i ∩ leftHalf n) (V i ∩ rightHalf n) :=
        (disjoint_leftHalf_rightHalf n).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hcard_VL i, hcard_VR i, ← Finset.card_union_of_disjoint hd_sub,
        ← Finset.inter_union_distrib_left, leftHalf_union_rightHalf, Finset.inter_univ]
    set α : Fin k → ℝ := fun i ↦ (#(V i) : ℝ) / (n : ℝ)
    set β : Fin k → ℝ := fun i ↦ (#(V_L i) : ℝ) / ((n / 2 : ℕ) : ℝ)
    set γ : Fin k → ℝ := fun i ↦ (#(V_R i) : ℝ) / ((n / 2 : ℕ) : ℝ)
    have hα_mem := partitionWeights_mem_stdSimplex hn_pos V hdisj hcov
    have hβ_mem := partitionWeights_mem_stdSimplex hn_half_pos V_L hVL_disj hVL_cov
    have hγ_mem := partitionWeights_mem_stdSimplex hn_half_pos V_R hVR_disj hVR_cov
    have hm_ne : ((n / 2 : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn_half_pos)).ne'
    have hn_cast : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnm
    have hmid : 2 • α = β + γ := by
      ext i
      simp only [Pi.smul_apply, two_smul, Pi.add_apply, α, β, γ]
      have hcs : (#(V i) : ℝ) = (#(V_L i) : ℝ) + (#(V_R i) : ℝ) := by
        exact_mod_cast (hcard_sum i).symm
      rw [hcs, hn_cast]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hIH_L := ih hrec V_L hVL_disj hVL_cov
    have hIH_R := ih hrec V_R hVR_disj hVR_cov
    have hcross_le :
        (∑ i : Fin k, (crossEdgeCount B (V i ∩ leftHalf n)
          ((Finset.univ.filter fun j : Fin k ↦ i < j).biUnion fun j ↦ V j ∩ rightHalf n) : ℝ)) ≤
          (4 * ∑ i : Fin k, ∑ j : Fin k with i < j, β i * γ j + 2 * ε) *
            (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4) := by
      have hterm : ∀ i : Fin k,
          (crossEdgeCount B (V i ∩ leftHalf n)
            ((Finset.univ.filter fun j : Fin k ↦ i < j).biUnion
              fun j ↦ V j ∩ rightHalf n) : ℝ) ≤
            (β i * (∑ j : Fin k with i < j, γ j)) * ((n / 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ d +
              ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 3)) := by
        intro i
        set X_i := V i ∩ leftHalf n
        set Y_i := (Finset.univ.filter fun j : Fin k ↦ i < j).biUnion fun j ↦ V j ∩ rightHalf n
        have hXi_sub : X_i ⊆ leftHalf n := Finset.inter_subset_right
        have hYi_sub : Y_i ⊆ rightHalf n := by
          intro y hy
          obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hy
          exact (Finset.mem_inter.mp hyj).2
        have hdisc_i := hB.crossEdgeCount_sub_le hXi_sub hYi_sub
        have hdisc_up :
            (crossEdgeCount B X_i Y_i : ℝ) ≤
              (#X_i : ℝ) * (#Y_i : ℝ) / (2 : ℝ) ^ d +
                ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 3)) := by
          have habs := le_abs_self ((crossEdgeCount B X_i Y_i : ℝ) -
            (#X_i : ℝ) * (#Y_i : ℝ) / (2 : ℝ) ^ d)
          have hdisc_i' : |(crossEdgeCount B X_i Y_i : ℝ) -
              (#X_i : ℝ) * (#Y_i : ℝ) / (2 : ℝ) ^ d| ≤
              ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 3)) := hdisc_i
          linarith
        have hXi_eq : (#X_i : ℝ) = β i * ((n / 2 : ℕ) : ℝ) := by
          have hc : #X_i = #(V_L i) := (hcard_VL i).symm
          rw [hc]
          dsimp [β]
          exact (div_mul_cancel₀ _ hm_ne).symm
        have hYi_card : #Y_i = ∑ j : Fin k with i < j, #(V_R j) := by
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun j _ ↦ (hcard_VR j).symm
          · intro j₁ _ j₂ _ hne
            exact (hdisj hne).mono Finset.inter_subset_left Finset.inter_subset_left
        have hYi_eq : (#Y_i : ℝ) = (∑ j : Fin k with i < j, γ j) * ((n / 2 : ℕ) : ℝ) := by
          rw [hYi_card, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [γ]
          exact (div_mul_cancel₀ _ hm_ne).symm
        calc
          (crossEdgeCount B X_i Y_i : ℝ)
            ≤ (#X_i : ℝ) * (#Y_i : ℝ) / (2 : ℝ) ^ d +
                ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 3)) := hdisc_up
          _ = (β i * (∑ j : Fin k with i < j, γ j)) * ((n / 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ d +
                ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 3)) := by
              rw [hXi_eq, hYi_eq]
              ring
      calc
        (∑ i : Fin k, (crossEdgeCount B (V i ∩ leftHalf n)
            ((Finset.univ.filter fun j : Fin k ↦ i < j).biUnion
              fun j ↦ V j ∩ rightHalf n) : ℝ))
          ≤ ∑ i : Fin k,
              ((β i * (∑ j : Fin k with i < j, γ j)) * ((n / 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ d +
                ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 3))) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (4 * ∑ i : Fin k, ∑ j : Fin k with i < j, β i * γ j + 2 * ε) *
              (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4) := by
            rw [Finset.sum_add_distrib]
            have h1 :
                (∑ i : Fin k,
                    (β i * (∑ j : Fin k with i < j, γ j)) *
                      ((n / 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ d) =
                  (∑ i : Fin k, ∑ j : Fin k with i < j, β i * γ j) *
                    ((n / 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ d := by
              rw [← Finset.sum_div, ← Finset.sum_mul]
              congr 2
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
            have h2 :
                (∑ _i : Fin k, ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 3))) =
                  ε * (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 3) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hk_ne]
            rw [h1, h2, hn_cast]
            ring
    have hpot_rek :
        pathPotential k d β + pathPotential k d γ +
            4 * ∑ i : Fin k, ∑ j : Fin k with i < j, β i * γ j ≤
          2 * pathPotential k (d + 1) α := by
      simpa using pathPotential_midpoint_ineq hα_mem hβ_mem hγ_mem hmid (Nat.succ_pos d)
    have hdecomp :=
      forwardPartitionEdgeCount_glueARSGraph heven (arsGraph k ε (n / 2) d) B V hdisj
    rw [hglue, hdecomp]
    push_cast
    have hscale : 0 ≤ (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4) := by positivity
    have hIH_L' :
        (forwardPartitionEdgeCount (arsGraph k ε (n / 2) d) V_L : ℝ) ≤
          (pathPotential k d β + (d : ℝ) * ε) * (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4) := by
      refine hIH_L.trans_eq ?_
      rw [hn_cast]
      ring
    have hIH_R' :
        (forwardPartitionEdgeCount (arsGraph k ε (n / 2) d) V_R : ℝ) ≤
          (pathPotential k d γ + (d : ℝ) * ε) * (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4) := by
      refine hIH_R.trans_eq ?_
      rw [hn_cast]
      ring
    have hmul_rek := mul_le_mul_of_nonneg_right hpot_rek hscale
    calc
      (forwardPartitionEdgeCount (arsGraph k ε (n / 2) d) V_L : ℝ) +
          (forwardPartitionEdgeCount (arsGraph k ε (n / 2) d) V_R : ℝ) +
          ∑ i : Fin k, (crossEdgeCount B (V i ∩ leftHalf n)
            ((Finset.univ.filter fun j : Fin k ↦ i < j).biUnion
              fun j ↦ V j ∩ rightHalf n) : ℝ)
        ≤ (pathPotential k d β + (d : ℝ) * ε) * (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4) +
            (pathPotential k d γ + (d : ℝ) * ε) * (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4) +
            (4 * ∑ i : Fin k, ∑ j : Fin k with i < j, β i * γ j + 2 * ε) *
              (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4) := by
            linarith [hIH_L', hIH_R', hcross_le]
      _ = (pathPotential k d β + pathPotential k d γ +
              4 * ∑ i : Fin k, ∑ j : Fin k with i < j, β i * γ j) *
            ((n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4)) +
            2 * (((d : ℝ) + 1) * ε) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4)) := by ring
      _ ≤ 2 * pathPotential k (d + 1) α * ((n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4)) +
            2 * (((d : ℝ) + 1) * ε) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 4)) := by
            linarith [hmul_rek]
      _ = (pathPotential k (d + 1) α + ((d : ℝ) + 1) * ε) *
            (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 1 + 2) := by ring

/-- Fiber specialization of `arsGraph_forwardPartitionEdgeCount_le` for any vertex labeling
`f : Fin n → Fin k`, setting `V_i = f⁻¹(i)`. -/
theorem arsGraph_forwardFiberEdgeCount_le {k n d : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hdef : ARSGraphDefined k ε n d) (f : Fin n → Fin k) :
    (fun i : Fin k ↦ (#(Finset.univ.filter fun x : Fin n ↦ f x = i) : ℝ) / (n : ℝ)) ∈
        (Set.range fun t : StdSimplex ℝ (Fin k) ↦ ⇑t.weights) ∧
      (forwardPartitionEdgeCount (arsGraph k ε n d)
          (fun i ↦ Finset.univ.filter fun x : Fin n ↦ f x = i) : ℝ) ≤
        (pathPotential k d
            (fun i ↦ (#(Finset.univ.filter fun x : Fin n ↦ f x = i) : ℝ) / (n : ℝ)) +
          (d : ℝ) * ε) * (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 2) := by
  let V : Fin k → Finset (Fin n) := fun i ↦ Finset.univ.filter fun x : Fin n ↦ f x = i
  have hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j) := by
    intro i j hij
    rw [Finset.disjoint_filter]
    intro x _ hxi hxj
    exact hij (hxi.symm.trans hxj)
  have hcov : Finset.univ.biUnion V = Finset.univ := by
    ext x
    simp [V]
  exact ⟨partitionWeights_mem_stdSimplex hdef.one_le V hdisj hcov,
    arsGraph_forwardPartitionEdgeCount_le hk hε hdef V hdisj hcov⟩

/-- If `G' ≤ G` on `Fin n` and `f : Fin n → Fin k` is strictly increasing along every ordered
edge `x < y` of `G'`, then every edge of `G'` contributes to the fiber forward-edge count of
`G`. -/
theorem ncard_edgeSet_le_forwardPartitionEdgeCount_of_strictMono {n k : ℕ}
    {G' G : SimpleGraph (Fin n)} (hle : G' ≤ G) (f : Fin n → Fin k)
    (hmono : ∀ ⦃x y : Fin n⦄, x < y → G'.Adj x y → f x < f y) :
    G'.edgeSet.ncard ≤
      forwardPartitionEdgeCount G (fun i ↦ Finset.univ.filter fun x : Fin n ↦ f x = i) := by
  classical
  rw [ncard_edgeSet_eq_card_ordered G', forwardPartitionEdgeCount_eq_card_filter]
  refine Finset.card_le_card fun ⟨x, y⟩ hp ↦ ?_
  obtain ⟨_, hxy, hadj⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hle hadj,
    f x, f y, hmono hxy hadj, ?_, ?_⟩ <;> simp

/-- Finset-cardinality form of `ncard_edgeSet_le_forwardPartitionEdgeCount_of_strictMono`. -/
theorem card_edgeFinset_le_forwardPartitionEdgeCount_of_strictMono {n k : ℕ}
    {G' G : SimpleGraph (Fin n)} [Fintype G'.edgeSet] (hle : G' ≤ G) (f : Fin n → Fin k)
    (hmono : ∀ ⦃x y : Fin n⦄, x < y → G'.Adj x y → f x < f y) :
    #G'.edgeFinset ≤
      forwardPartitionEdgeCount G (fun i ↦ Finset.univ.filter fun x : Fin n ↦ f x = i) := by
  rw [card_edgeFinset_eq_ncard_edgeSet]
  exact ncard_edgeSet_le_forwardPartitionEdgeCount_of_strictMono hle f hmono

end Papers.arxiv_2501_06853
