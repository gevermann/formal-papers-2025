module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, "Rankwidth of Graphs with
   Balanced Separations: Expansion for Dense Graphs", arXiv:2511.13528,
   https://arxiv.org/abs/2511.13528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.BrambleDuality
public import PaperLib.Combinatorics.StructuralDecomposition.BalancedCutRank

import Mathlib.Data.Set.Card
import PaperLib.Combinatorics.StructuralDecomposition.ConnectivitySystem.SubmodularDuality

/-!
# Definitions, Rank-Tangle Duality, and Structural Preliminaries (`arXiv:2511.13528`, §§1–2)

Formalizes all definitions and foundational structural properties from Sections 1 and 2 of
Emile Anand, *Rankwidth of Graphs with Balanced Separations: Expansion for Dense Graphs*
(`arXiv:2511.13528`):

* **Definitions 1.1–1.2**: rank decompositions (`IsRankDecomposition`), rankwidth
  (`graphRankwidth`), and rank-expansion (`rankExpansion`), together with clique and complement
  cut-rank/rankwidth properties (`main.tex:91–105`).
* **Definitions 2.1–2.3 & Equation (4) right-hand inequality**: two-set cutrank (`cutrank`),
  `(α, β)`-balanced and canonical `(1/3, 2/3)`-balanced vertex partitions (`IsAlphaBetaBalanced`,
  `IsBalancedPartition`), minimum balanced cutrank (`minBalCutRank`), and the induced-subgraph
  upper bound `minBalCutRank (G.induce U) ≤ G.rankwidth` (`main.tex:117–124, 142–159`).
* **Definition 2.4**: both the literal two-axiom
  formulation (`IsLiteralRankTangle`) with its `Fin 4` edgeless counterexample
  (`not_le_rankwidth_of_isLiteralRankTangle`) and Robertson–Seymour's standard rank-tangle
  (`IsRankTangle`) with full Oum–Seymour duality (`le_rankwidth_of_isRankTangle` and
  `exists_isRankTangle_of_le_rankwidth`, `main.tex:163–166, 236`).
* **Definition 2.5**: `(s, ε)`-well-behaved separations
  (`IsWellBehavedSeparation`, `main.tex:171–172`).
* **Definitions 2.6–2.7**: tree decompositions (`IsTreeDecomposition`), treewidth
  (`graphTreewidth`), and the Seymour–Thomas bramble-order characterization (`main.tex:181–191`).

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_13528

open PaperLib
open _root_.SimpleGraph

section Preliminaries

variable {V I : Type*}

/-- A vertex bipartition (called a *separation* or *partition* in `main.tex:85, 143`) of `V` is a
disjoint pair `(X, Y)` of subsets with `X ∪ Y = Set.univ`. -/
@[expose] def IsVertexBipartition (X Y : Set V) : Prop :=
  Disjoint X Y ∧ X ∪ Y = Set.univ

theorem IsVertexBipartition.symm {X Y : Set V} (h : IsVertexBipartition X Y) :
    IsVertexBipartition Y X :=
  ⟨h.1.symm, Set.union_comm X Y ▸ h.2⟩

theorem IsVertexBipartition.eq_compl_right {X Y : Set V} (h : IsVertexBipartition X Y) :
    Y = Xᶜ := by
  ext v
  simp only [Set.mem_compl_iff]
  exact ⟨fun hvY hvX ↦ Set.disjoint_left.mp h.1 hvX hvY,
    fun hnotX ↦ (h.2 ▸ Set.mem_univ v).resolve_left hnotX⟩

theorem IsVertexBipartition.eq_compl_left {X Y : Set V} (h : IsVertexBipartition X Y) :
    X = Yᶜ :=
  h.symm.eq_compl_right

theorem IsVertexBipartition.ncard_add_ncard [Finite V] {X Y : Set V}
    (h : IsVertexBipartition X Y) :
    X.ncard + Y.ncard = Nat.card V := by
  rw [← Set.ncard_union_eq h.1 (Set.toFinite X) (Set.toFinite Y), h.2, Set.ncard_univ]

/-- **Definition 1.1 (`main.tex:94–98`)**: A rank-decomposition of `G` on `T : SimpleGraph I` via
`γ : V → I` (`SimpleGraph.IsRankLayout`). -/
abbrev IsRankDecomposition (T : SimpleGraph I) (γ : V → I) : Prop :=
  SimpleGraph.IsRankLayout T γ

/-- **Definition 1.1 (`main.tex:94–98`)**: The rankwidth of a finite simple graph `G`
(`SimpleGraph.rankwidth`). -/
noncomputable abbrev graphRankwidth [Finite V] (G : SimpleGraph V) : ℕ :=
  G.rankwidth

/-- Clique rankwidth property (`main.tex:91`): every nontrivial finite complete graph has
rankwidth `1`. -/
theorem rankwidth_clique_eq_one [Finite V] [Nontrivial V] :
    graphRankwidth (⊤ : SimpleGraph V) = 1 :=
  SimpleGraph.rankwidth_top

/-- Graph complementation changes cutrank and rankwidth by at most `1` (`main.tex:91`). -/
theorem cutRank_and_rankwidth_compl_le_add_one [Finite V] (G : SimpleGraph V) (S : Set V) :
    Gᶜ.cutRank S ≤ G.cutRank S + 1 ∧ graphRankwidth Gᶜ ≤ graphRankwidth G + 1 :=
  ⟨G.cutRank_compl_le_add_one S, G.rankwidth_compl_le_add_one⟩

/-- **Definition 1.2 (`\label{def: rank-expansion}`, `main.tex:102–105`)**: Rank-expansion of a
graph `G`, taking the maximum of `cutrank(S, V \ S) / |S|` over subsets `S` with `2 * |S| ≤ |V|`. -/
noncomputable abbrev rankExpansion (G : SimpleGraph V) : ℝ :=
  PaperLib.SimpleGraph.rankExpansion G

/-- **Definition 2.1 (`main.tex:142–147`)**: Binary (`ZMod 2`) cutrank of the cross-adjacency
matrix between `X` and `Y`. -/
noncomputable abbrev cutrank (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  PaperLib.SimpleGraph.cutRankPair G X Y

theorem cutrank_eq_cutRank_of_bipartition (G : SimpleGraph V) {X Y : Set V}
    (h : IsVertexBipartition X Y) :
    cutrank G X Y = G.cutRank X :=
  PaperLib.SimpleGraph.cutRankPair_eq_cutRank_of_isCompl G h.1 h.2

/-- **Definition 2.2 (`main.tex:150–151`)**: A partition `(X, Y)` of `V` is `(α, β)`-balanced if
`|X| ≥ α |V|` and `|Y| ≤ β |V|`. -/
@[expose] def IsAlphaBetaBalanced (α β : ℝ) (X Y : Set V) : Prop :=
  IsVertexBipartition X Y ∧
    α * (Nat.card V : ℝ) ≤ (X.ncard : ℝ) ∧ (Y.ncard : ℝ) ≤ β * (Nat.card V : ℝ)

/-- **Definition 2.2 (`main.tex:152–154`)**: Canonical `(1/3, 2/3)`-balanced vertex partition
`X ∪ Y = V`, `X ∩ Y = ∅`, and `|V|/3 ≤ |X|, |Y| ≤ 2|V|/3`
(`PaperLib.SimpleGraph.IsBalancedBipartition`). -/
abbrev IsBalancedPartition (X Y : Set V) : Prop :=
  PaperLib.SimpleGraph.IsBalancedBipartition X Y

/-- Equivalence between `IsBalancedPartition X Y` and symmetric `(1/3, 2/3)`-balance in `ℝ`
(`main.tex:151–154`). -/
theorem isBalancedPartition_iff_alphaBeta [Finite V] {X Y : Set V} :
    IsBalancedPartition X Y ↔
      IsAlphaBetaBalanced (1 / 3) (2 / 3) X Y ∧ IsAlphaBetaBalanced (1 / 3) (2 / 3) Y X := by
  unfold IsBalancedPartition
  rw [PaperLib.SimpleGraph.isBalancedBipartition_iff_lower_and_upper]
  refine ⟨fun ⟨hd, hu, hXlo, hXhi, hYlo, hYhi⟩ ↦ ?_,
    fun ⟨⟨⟨hd, hu⟩, hXlo, hYhi⟩, ⟨_, hYlo, hXhi⟩⟩ ↦ ⟨hd, hu, ?_, ?_, ?_, ?_⟩⟩
  · have hXlo' : (Nat.card V : ℝ) ≤ 3 * (X.ncard : ℝ) := by exact_mod_cast hXlo
    have hXhi' : 3 * (X.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) := by exact_mod_cast hXhi
    have hYlo' : (Nat.card V : ℝ) ≤ 3 * (Y.ncard : ℝ) := by exact_mod_cast hYlo
    have hYhi' : 3 * (Y.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) := by exact_mod_cast hYhi
    exact ⟨⟨⟨hd, hu⟩, by linarith, by linarith⟩, ⟨⟨hd.symm, Set.union_comm X Y ▸ hu⟩,
      by linarith, by linarith⟩⟩
  · exact_mod_cast (by linarith : (Nat.card V : ℝ) ≤ 3 * (X.ncard : ℝ))
  · exact_mod_cast (by linarith : 3 * (X.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ))
  · exact_mod_cast (by linarith : (Nat.card V : ℝ) ≤ 3 * (Y.ncard : ℝ))
  · exact_mod_cast (by linarith : 3 * (Y.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ))

/-- **Definition 2.3 & Equation (1) (`main.tex:86, 156–159`)**: Minimum balanced cutrank of `G`
(`PaperLib.SimpleGraph.minBalancedCutRank`). -/
noncomputable abbrev minBalCutRank (G : SimpleGraph V) : ℕ :=
  PaperLib.SimpleGraph.minBalancedCutRank G

/-- **Equation (4), right-hand inequality (`main.tex:117–124`)**: For every induced subgraph
`G.induce U` of a finite graph `G`, `minBalCutRank (G.induce U) ≤ graphRankwidth G`. -/
theorem minBalCutRank_induce_le_rankwidth [Finite V] (G : SimpleGraph V) (U : Set V) :
    minBalCutRank (G.induce U) ≤ graphRankwidth G :=
  PaperLib.SimpleGraph.minBalancedCutRank_induce_le_rankwidth G U

end Preliminaries

/-! ### Definition 2.4: Literal vs. Robertson–Seymour Rank-Tangles and Rankwidth Duality -/

section RankTangles

variable {V : Type*}

/-- **Literal Definition 2.4 (`\label{def: rank-tangle of order k}`, `main.tex:163–165`)**:
the literal two-axiom statement omitting Robertson–Seymour's `< k` cutrank membership cap and
co-singleton exclusion (`∀ v, {v}ᶜ ∉ 𝒯`). -/
@[expose] def IsLiteralRankTangle (G : SimpleGraph V) (k : ℕ) (𝒯 : Set (Set V)) : Prop :=
  (∀ X Y : Set V, IsVertexBipartition X Y → cutrank G X Y < k →
    (X ∈ 𝒯 ∧ Y ∉ 𝒯) ∨ (X ∉ 𝒯 ∧ Y ∈ 𝒯)) ∧
  (∀ S₁ ∈ 𝒯, ∀ S₂ ∈ 𝒯, ∀ S₃ ∈ 𝒯, S₁ ∪ S₂ ∪ S₃ ≠ Set.univ)

/-- **Source-note counterexample on literal Definition 2.4 (`main.tex:163–166`)**: on the
4-vertex edgeless graph `(⊥ : SimpleGraph (Fin 4))` (which has `rankwidth = 0`), the principal
co-dictator family `𝒯₀ = {S | 0 ∉ S}` satisfies `IsLiteralRankTangle` for every `k ≥ 1`, refuting
`k ≤ rankwidth G` without Robertson–Seymour's co-singleton exclusion. -/
theorem not_le_rankwidth_of_isLiteralRankTangle :
    ∃ (G : SimpleGraph (Fin 4)) (𝒯 : Set (Set (Fin 4))),
      (∀ k : ℕ, IsLiteralRankTangle G k 𝒯) ∧ graphRankwidth G = 0 ∧
      ¬ (1 ≤ graphRankwidth G) := by
  refine ⟨⊥, {S : Set (Fin 4) | (0 : Fin 4) ∉ S}, fun k ↦ ⟨?_, ?_⟩,
    SimpleGraph.rankwidth_bot, by simp [graphRankwidth]⟩
  · intro X Y hXY _
    by_cases h0 : (0 : Fin 4) ∈ X
    · right
      refine ⟨fun hn ↦ hn h0, fun h0Y ↦ Set.disjoint_left.mp hXY.1 h0 h0Y⟩
    · left
      refine ⟨h0, fun hnY ↦ ?_⟩
      have hall : (0 : Fin 4) ∈ X ∪ Y := hXY.2 ▸ Set.mem_univ 0
      exact hall.elim h0 hnY
  · intro S₁ h₁ S₂ h₂ S₃ h₃ huniv
    have h0 : (0 : Fin 4) ∈ S₁ ∪ S₂ ∪ S₃ := huniv ▸ Set.mem_univ 0
    rcases h0 with (h0 | h0) | h0
    · exact h₁ h0
    · exact h₂ h0
    · exact h₃ h0

/-- **Repaired Definition 2.4 (`\label{def: rank-tangle of order k}`, `main.tex:163–166`,
following Robertson–Seymour [RS91])**: a *rank-tangle of order `k`* on `G` is a collection `𝒯` of
subsets of `V` of cutrank `< k` orienting every low-rank bipartition toward a unique small side,
having no three members with union `V`, and containing no co-singleton `{v}ᶜ` (the complement-dual
of Robertson–Seymour's singleton-exclusion axiom `{v} ∉ 𝒯*`). -/
@[expose] def IsRankTangle (G : SimpleGraph V) (k : ℕ) (𝒯 : Set (Set V)) : Prop :=
  (∀ S ∈ 𝒯, G.cutRank S < k) ∧
  (∀ X Y : Set V, IsVertexBipartition X Y → cutrank G X Y < k →
    (X ∈ 𝒯 ∧ Y ∉ 𝒯) ∨ (X ∉ 𝒯 ∧ Y ∈ 𝒯)) ∧
  (∀ S₁ ∈ 𝒯, ∀ S₂ ∈ 𝒯, ∀ S₃ ∈ 𝒯, S₁ ∪ S₂ ∪ S₃ ≠ Set.univ) ∧
  (∀ v : V, ({v} : Set V)ᶜ ∉ 𝒯)

theorem IsRankTangle.isLiteralRankTangle {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V)}
    (h𝒯 : IsRankTangle G k 𝒯) : IsLiteralRankTangle G k 𝒯 :=
  ⟨h𝒯.2.1, h𝒯.2.2.1⟩

theorem IsRankTangle.empty_mem {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V)}
    [Finite V] (hk : 1 ≤ k) (h𝒯 : IsRankTangle G k 𝒯) : (∅ : Set V) ∈ 𝒯 := by
  have hb : IsVertexBipartition (∅ : Set V) Set.univ := ⟨Set.empty_disjoint _, Set.empty_union _⟩
  have hrk : cutrank G ∅ Set.univ < k := by
    rw [cutrank, PaperLib.SimpleGraph.cutRankPair_empty_left]
    omega
  rcases h𝒯.2.1 ∅ Set.univ hb hrk with ⟨h, _⟩ | ⟨_, huniv⟩
  · exact h
  · exfalso
    exact h𝒯.2.2.1 Set.univ huniv Set.univ huniv Set.univ huniv (by simp)

theorem IsRankTangle.not_univ_mem {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V)}
    (h𝒯 : IsRankTangle G k 𝒯) : (Set.univ : Set V) ∉ 𝒯 :=
  fun huniv ↦ h𝒯.2.2.1 Set.univ huniv Set.univ huniv Set.univ huniv (by simp)

theorem IsRankTangle.subset_mem {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V)}
    (h𝒯 : IsRankTangle G k 𝒯) {A B : Set V} (hB : B ∈ 𝒯) (hAB : A ⊆ B)
    (hrk : G.cutRank A < k) : A ∈ 𝒯 := by
  have hb : IsVertexBipartition A Aᶜ := ⟨disjoint_compl_right, Set.union_compl_self A⟩
  have hrk' : cutrank G A Aᶜ < k := by simpa using hrk
  rcases h𝒯.2.1 A Aᶜ hb hrk' with ⟨hA, _⟩ | ⟨_, hAc⟩
  · exact hA
  · exfalso
    have huniv : B ∪ Aᶜ ∪ B = Set.univ := by
      ext v
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hv : v ∈ A
      · exact Or.inl (Or.inl (hAB hv))
      · exact Or.inl (Or.inr hv)
    exact h𝒯.2.2.1 B hB Aᶜ hAc B hB huniv

/-- Every small side `S ∈ 𝒯` of a rank-tangle has complement cardinality `2 ≤ Sᶜ.ncard`, ensuring
that every induced subgraph `G[Y]` on `Y = Sᶜ` has at least two vertices (and hence admits
`(1/3, 2/3)`-balanced partitions). -/
theorem IsRankTangle.two_le_compl_ncard [Finite V] {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V)}
    (h𝒯 : IsRankTangle G k 𝒯) {S : Set V} (hS : S ∈ 𝒯) : 2 ≤ (Sᶜ : Set V).ncard := by
  by_contra hlt
  have hle : (Sᶜ : Set V).ncard ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hemp : (Sᶜ : Set V) = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp h0
    have huniv : S = Set.univ := by rw [← compl_compl S, hemp, Set.compl_empty]
    exact h𝒯.not_univ_mem (huniv ▸ hS)
  · obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp h1
    have hS_eq : S = ({v} : Set V)ᶜ := by
      rw [← compl_compl S, hv]
    exact h𝒯.2.2.2 v (hS_eq ▸ hS)

private noncomputable def cutConn (G : SimpleGraph V) (X : Finset V) : ℝ :=
  (G.cutRank (X : Set V) : ℝ)

private lemma isSymmetric_cutConn [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Connectivity.IsSymmetric (cutConn G) := by
  rw [Connectivity.isSymmetric_iff]
  intro X
  simp only [cutConn, Finset.coe_compl, SimpleGraph.cutRank_compl_set]

private lemma isSubmodular_cutConn [Finite V] [DecidableEq V] (G : SimpleGraph V) :
    TauCeti.IsSubmodular (cutConn G) := by
  rw [TauCeti.isSubmodular_def]
  intro X Y
  simp only [cutConn, Finset.coe_union, Finset.coe_inter]
  exact_mod_cast G.cutRank_union_add_inter_le (X : Set V) (Y : Set V)

/-- **Soundness of Definition 2.4 (`main.tex:165`)**: the existence of a rank-tangle of order `k`
on `G` witnesses `k ≤ graphRankwidth G`. -/
theorem le_rankwidth_of_isRankTangle [Finite V] {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V)}
    (h𝒯 : IsRankTangle G k 𝒯) : k ≤ graphRankwidth G := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact Nat.zero_le _
  · by_contra hlt
    push Not at hlt
    have hemp : (∅ : Set V) ∈ 𝒯 := h𝒯.empty_mem hk_pos
    rcases SimpleGraph.rankwidth_le_iff.mp (Nat.le_sub_one_of_lt hlt) with
      hsub | ⟨m, T, lam, hL, hcut⟩
    · have h2 := h𝒯.two_le_compl_ncard hemp
      rw [Set.compl_empty, Set.ncard_univ] at h2
      have h1 : Nat.card V ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
      omega
    · have hTr : T.IsTree := hL.1.2.1
      let TowardsLarge : Fin m → Fin m → Prop := fun s u ↦
        T.Adj s u ∧ lam ⁻¹' T.treeEdgeSide s u ∈ 𝒯
      have hex_sink : ∃ s : Fin m, ∀ w : Fin m, ¬ TowardsLarge s w := by
        by_cases hex : ∃ s u : Fin m, TowardsLarge s u
        · let Q : ℕ → Prop := fun d ↦
            ∃ s u : Fin m, TowardsLarge s u ∧ (T.treeEdgeSide u s).ncard = d
          obtain ⟨s₀, u₀, hO₀⟩ := hex
          obtain ⟨s, u, hO_su, hmin_su⟩ :=
            Nat.sInf_mem (s := {d : ℕ | Q d}) ⟨(T.treeEdgeSide u₀ s₀).ncard, s₀, u₀, hO₀, rfl⟩
          refine ⟨u, fun w hO_uw ↦ ?_⟩
          by_cases hws : w = s
          · have hcompl : lam ⁻¹' T.treeEdgeSide u w = (lam ⁻¹' T.treeEdgeSide s u)ᶜ := by
              rw [hws, ← Set.preimage_compl, hTr.compl_treeEdgeSide hO_su.1]
            exact h𝒯.2.2.1 _ hO_su.2 _ hO_uw.2 _ hO_su.2
              (by rw [hcompl]; ext x; simp only [Set.mem_union, Set.mem_compl_iff,
                Set.mem_univ]; tauto)
          · have hssub := hTr.treeEdgeSide_ssubset_of_adj hO_uw.1.symm hws
            have hlt_d : (T.treeEdgeSide w u).ncard < (T.treeEdgeSide u s).ncard :=
              Set.ncard_lt_ncard hssub (Set.toFinite _)
            have hle_min := Nat.sInf_le (s := {d : ℕ | Q d}) ⟨u, w, hO_uw, rfl⟩
            omega
        · push Not at hex
          have h2 := h𝒯.two_le_compl_ncard hemp
          rw [Set.compl_empty, Set.ncard_univ] at h2
          have hpos : 0 < Nat.card V := by omega
          have hne : Nonempty V := (Nat.card_pos_iff.mp hpos).1
          exact ⟨lam hne.some, hex (lam hne.some)⟩
      obtain ⟨s, hsink⟩ := hex_sink
      have hbranch_mem : ∀ w : Fin m, T.Adj s w → lam ⁻¹' T.treeEdgeSide w s ∈ 𝒯 := by
        intro w hadj
        have hb : IsVertexBipartition (lam ⁻¹' T.treeEdgeSide s w)
            (lam ⁻¹' T.treeEdgeSide w s) :=
          ⟨(hTr.disjoint_treeEdgeSide hadj).preimage lam,
            by rw [← hTr.compl_treeEdgeSide hadj, Set.preimage_compl, Set.union_compl_self]⟩
        have hrk : cutrank G (lam ⁻¹' T.treeEdgeSide s w) (lam ⁻¹' T.treeEdgeSide w s) < k := by
          rw [cutrank_eq_cutRank_of_bipartition G hb]
          exact (hcut hadj).trans_lt (by omega)
        rcases h𝒯.2.1 _ _ hb hrk with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (hsink w ⟨hadj, h1⟩).elim
        · exact h2
      have h2 := h𝒯.two_le_compl_ncard hemp
      rw [Set.compl_empty, Set.ncard_univ] at h2
      have hntI : Nontrivial (Fin m) := by
        let _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne V
        exact ⟨lam v₁, lam v₂, hL.2.1.ne hne⟩
      obtain ⟨u₀, hadj₀⟩ := hTr.connected.preconnected.exists_adj_of_nontrivial s
      by_cases hs_img : s ∈ Set.range lam
      · obtain ⟨v₀, hv₀⟩ := hs_img
        have hsub1 : (T.neighborSet s).Subsingleton :=
          Set.ncard_le_one_iff_subsingleton.mp (hv₀ ▸ hL.2.2 v₀)
        have hemp_nb : T.neighborSet s \ {u₀} = ∅ := by
          ext z
          simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          exact fun hz hzu ↦ hzu (hsub1 hz hadj₀)
        have hpre_s : lam ⁻¹' T.treeEdgeSide s u₀ = {v₀} := by
          rw [hTr.treeEdgeSide_eq_singleton_union_biUnion hadj₀, hemp_nb]
          ext x
          simp [← hv₀, hL.2.1.eq_iff]
        have hpre_u₀ : lam ⁻¹' T.treeEdgeSide u₀ s = ({v₀} : Set V)ᶜ := by
          rw [← hTr.compl_treeEdgeSide hadj₀, Set.preimage_compl, hpre_s]
        exact h𝒯.2.2.2 v₀ (hpre_u₀ ▸ hbranch_mem u₀ hadj₀)
      · have hunion_I : {s} ∪ ⋃ w ∈ T.neighborSet s, T.treeEdgeSide w s = Set.univ := by
          have h1 := hTr.treeEdgeSide_eq_singleton_union_biUnion hadj₀
          have h2' := hTr.compl_treeEdgeSide hadj₀
          ext x
          simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop,
            Set.mem_univ, iff_true]
          by_cases hx : x ∈ T.treeEdgeSide u₀ s
          · exact Or.inr ⟨u₀, hadj₀, hx⟩
          · have hxs : x ∈ T.treeEdgeSide s u₀ := by
              by_contra hnot
              exact hx (h2' ▸ hnot)
            rw [h1] at hxs
            rcases hxs with hxs | hbi
            · exact Or.inl (Set.mem_singleton_iff.mp hxs)
            · obtain ⟨w, ⟨hw, _⟩, hxw⟩ := Set.mem_iUnion₂.mp hbi
              exact Or.inr ⟨w, hw, hxw⟩
        have hunion_V : ⋃ w ∈ T.neighborSet s, lam ⁻¹' T.treeEdgeSide w s = Set.univ := by
          ext v
          simp only [Set.mem_iUnion, exists_prop, Set.mem_preimage, Set.mem_univ, iff_true]
          have hv : lam v ∈ {s} ∪ ⋃ w ∈ T.neighborSet s, T.treeEdgeSide w s :=
            hunion_I ▸ Set.mem_univ (lam v)
          rcases hv with hvs | hvU
          · exact (hs_img ⟨v, Set.mem_singleton_iff.mp hvs⟩).elim
          · obtain ⟨w, hw, hvw⟩ := Set.mem_iUnion₂.mp hvU
            exact ⟨w, hw, hvw⟩
        let hNfin := Set.toFinite (T.neighborSet s)
        let N : Finset (Fin m) := hNfin.toFinset
        have hN_le : N.card ≤ 3 := by
          rw [← Set.ncard_coe_finset, hNfin.coe_toFinset]
          exact hL.1.2.2 s
        obtain ⟨L, hLN, hLlen⟩ : ∃ L : List (Fin m), (∀ w, w ∈ N ↔ w ∈ L) ∧ L.length = N.card :=
          ⟨N.toList, fun w ↦ (Finset.mem_toList).symm, Finset.length_toList N⟩
        have hL_mem : ∀ w ∈ L, lam ⁻¹' T.treeEdgeSide w s ∈ 𝒯 := fun w hw ↦
          hbranch_mem w (hNfin.mem_toFinset.mp ((hLN w).mpr hw))
        have hcov_L : (⋃ w ∈ L, lam ⁻¹' T.treeEdgeSide w s) = Set.univ := by
          rw [← hunion_V]
          ext v
          simp only [Set.mem_iUnion, exists_prop]
          exact ⟨fun ⟨w, hw, hv⟩ ↦ ⟨w, hNfin.mem_toFinset.mp ((hLN w).mpr hw), hv⟩,
            fun ⟨w, hw, hv⟩ ↦ ⟨w, (hLN w).mp (hNfin.mem_toFinset.mpr hw), hv⟩⟩
        rcases L with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | _⟩⟩⟩
        · have hemp_univ : (∅ : Set V) = Set.univ := by simpa using hcov_L
          exact h𝒯.not_univ_mem (hemp_univ ▸ hemp)
        · simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left] at hcov_L
          exact h𝒯.2.2.1 _ (hL_mem w₁ (by simp)) _ hemp _ hemp (by simp [hcov_L])
        · have hu2 : (lam ⁻¹' T.treeEdgeSide w₁ s) ∪ (lam ⁻¹' T.treeEdgeSide w₂ s) ∪ ∅ =
              Set.univ := by
            rw [← hcov_L]
            ext v
            simp
          exact h𝒯.2.2.1 _ (hL_mem w₁ (by simp)) _ (hL_mem w₂ (by simp)) _ hemp hu2
        · have hu3 : (lam ⁻¹' T.treeEdgeSide w₁ s) ∪ (lam ⁻¹' T.treeEdgeSide w₂ s) ∪
              (lam ⁻¹' T.treeEdgeSide w₃ s) = Set.univ := by
            rw [← hcov_L]
            ext v
            simp [Set.union_assoc]
          exact h𝒯.2.2.1 _ (hL_mem w₁ (by simp)) _ (hL_mem w₂ (by simp))
            _ (hL_mem w₃ (by simp)) hu3
        · simp only [List.length_cons] at hLlen
          omega

/-- **Converse Rank-Tangle Duality (`main.tex:236`)**: for every `1 ≤ k`, if
`k ≤ graphRankwidth G`, then `G` admits a rank-tangle `𝒯` of order `k` (`IsRankTangle G k 𝒯`). -/
theorem exists_isRankTangle_of_le_rankwidth [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hrw : k ≤ graphRankwidth G) :
    ∃ 𝒯 : Set (Set V), IsRankTangle G k 𝒯 := by
  classical
  dsimp only [graphRankwidth] at hrw
  let _ : Fintype V := Fintype.ofFinite V
  have hcard2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hrw0 : G.rankwidth ≤ 0 := SimpleGraph.rankwidth_le_iff.mpr (Or.inl hsub)
    omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let 𝒜 : Set (Finset V) := {A : Finset V | A.card ≤ 1}
  have h𝒜_down : ∀ ⦃X Y : Finset V⦄, X ∈ 𝒜 → Y ⊆ X → Y ∈ 𝒜 :=
    fun _ _ hX hYX ↦ (Finset.card_le_card hYX).trans hX
  have h𝒜_single : ∀ v : V, {v} ∈ 𝒜 := fun v ↦ by simp [𝒜]
  have hnot_decomp : ¬ ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset V),
      Connectivity.IsDecomposition T γ ∧ Connectivity.IsOver T γ 𝒜 ∧
      Connectivity.decompWidth (cutConn G) T γ < (k : ℝ) := by
    rintro ⟨m, T, γ, hD, hO, hwd⟩
    obtain ⟨m', T', γ', hB', _, hwd'⟩ :=
      hD.exists_branchDecomposition_of_card_le_one hcard2
        (fun ℓ hℓ ↦ Connectivity.isOver_iff.mp hO ℓ hℓ)
    have hwd_lt : Connectivity.decompWidth (cutConn G) T' γ' < (k : ℝ) :=
      (hwd' (cutConn G)).trans_lt hwd
    have hleaf_ex : ∀ v : V, ∃ ℓ : Fin m', (T'.neighborSet ℓ).ncard = 1 ∧
        v ∈ Connectivity.leafAtom T' γ' ℓ :=
      hB'.isDecomposition.isPreDecomposition.exists_leafAtom_mem
    let lam : V → Fin m' := fun v ↦ (hleaf_ex v).choose
    have hlam_deg : ∀ v : V, (T'.neighborSet (lam v)).ncard = 1 :=
      fun v ↦ (hleaf_ex v).choose_spec.1
    have hlam_atom : ∀ v : V, Connectivity.leafAtom T' γ' (lam v) = {v} := by
      intro v
      have hcard1 : (Connectivity.leafAtom T' γ' (lam v)).card = 1 :=
        hB'.isComplete.card_leafAtom_eq_one (hlam_deg v)
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      have hv_mem := (hleaf_ex v).choose_spec.2
      rw [hw, Finset.mem_singleton] at hv_mem
      exact hv_mem ▸ hw
    have hlam_inj : Function.Injective lam := by
      intro v₁ v₂ heq
      have h1 := hlam_atom v₁
      rw [heq, hlam_atom v₂, Finset.singleton_inj] at h1
      exact h1.symm
    have hT'_sub : T'.IsSubcubicTree := by
      refine SimpleGraph.isSubcubicTree_iff.mpr
        ⟨hB'.isTernaryTree.finite, hB'.isTernaryTree.isTree, fun x ↦ ?_⟩
      rcases hB'.isTernaryTree.ncard_neighborSet x with h1 | h3 <;> omega
    have hL : SimpleGraph.IsRankLayout T' lam :=
      ⟨hT'_sub, hlam_inj, fun v ↦ (hlam_deg v).le⟩
    have hside_eq : ∀ {s t : Fin m'}, T'.Adj s t →
        lam ⁻¹' T'.treeEdgeSide t s = (γ' s t : Set V) := by
      intro s t hadj
      have hfwd : ∀ {a b : Fin m'}, T'.Adj a b →
          lam ⁻¹' T'.treeEdgeSide b a ⊆ (γ' a b : Set V) := by
        intro a b hab v hv
        rw [Finset.mem_coe, hB'.isDecomposition.mem_iff_exists_leafAtom_reachable hab]
        refine ⟨lam v, hlam_deg v, ?_, ?_⟩
        · rw [Set.mem_preimage, SimpleGraph.mem_treeEdgeSide_iff, Sym2.eq_swap] at hv
          exact hv
        · rw [hlam_atom v]
          exact Finset.mem_singleton_self v
      apply Set.Subset.antisymm (hfwd hadj)
      intro v hv
      by_contra hnot_v
      have hv_other : v ∈ lam ⁻¹' T'.treeEdgeSide s t := by
        rwa [← hB'.isTernaryTree.isTree.compl_treeEdgeSide hadj.symm, Set.preimage_compl]
      have hv_γts : v ∈ γ' t s := hfwd hadj.symm hv_other
      rw [hB'.isDecomposition.compl_adj hadj, Finset.mem_compl] at hv_γts
      exact hv_γts hv
    have hrw_le : G.HasRankwidthLe (k - 1) := by
      refine Or.inr ⟨m', T', lam, hL, fun s t hadj ↦ ?_⟩
      have h_edge := Connectivity.apply_le_decompWidth_of_isTernaryTree
        (κ := cutConn G) (γ := γ') hB'.isTernaryTree hadj.symm
      have hlt_edge : (G.cutRank (γ' t s : Set V) : ℝ) < (k : ℝ) := h_edge.trans_lt hwd_lt
      have hnat_lt : G.cutRank (γ' t s : Set V) < k := by exact_mod_cast hlt_edge
      rw [hside_eq hadj.symm]
      omega
    have hrw_lt : G.rankwidth ≤ k - 1 := SimpleGraph.rankwidth_le_iff.mpr hrw_le
    omega
  have hex_dual : ∃ 𝒯_dual, Connectivity.IsTangle (cutConn G) (k : ℝ) 𝒯_dual ∧
      Disjoint 𝒯_dual 𝒜 := by
    by_contra hnone
    exact hnot_decomp ((Connectivity.duality_submodular_of_nonempty
      (isSymmetric_cutConn G) (isSubmodular_cutConn G) (Nat.cast_nonneg k)
      h𝒜_down h𝒜_single).mpr hnone)
  obtain ⟨𝒯_dual, hT_dual, _⟩ := hex_dual
  let 𝒯 : Set (Set V) := {S : Set V | Sᶜ.toFinset ∈ 𝒯_dual}
  refine ⟨𝒯, ?_, ?_, ?_, ?_⟩
  · intro S hS
    have hlt := hT_dual.lt_order hS
    simp only [cutConn, Set.coe_toFinset, SimpleGraph.cutRank_compl_set] at hlt
    exact_mod_cast hlt
  · intro X Y hXY hrk
    rw [cutrank_eq_cutRank_of_bipartition G hXY] at hrk
    have hlt : cutConn G Xᶜ.toFinset < (k : ℝ) := by
      simp only [cutConn, Set.coe_toFinset, SimpleGraph.cutRank_compl_set]
      exact_mod_cast hrk
    have hYc_eq : Yᶜ.toFinset = (Xᶜ.toFinset)ᶜ := by
      ext v
      simp [hXY.eq_compl_right]
    rcases hT_dual.mem_or_compl_mem hlt with hXc | hXcc
    · left
      refine ⟨hXc, ?_⟩
      change Yᶜ.toFinset ∉ 𝒯_dual
      rw [hYc_eq]
      exact hT_dual.not_compl_mem hXc
    · right
      refine ⟨fun hXc ↦ hT_dual.not_compl_mem hXc hXcc, ?_⟩
      change Yᶜ.toFinset ∈ 𝒯_dual
      rwa [hYc_eq]
  · intro S₁ h₁ S₂ h₂ S₃ h₃ huniv
    obtain ⟨v, hv⟩ := hT_dual.inter_three_nonempty h₁ h₂ h₃
    simp only [Finset.mem_inter, Set.mem_toFinset, Set.mem_compl_iff] at hv
    have hv_u : v ∈ S₁ ∪ S₂ ∪ S₃ := huniv ▸ Set.mem_univ v
    rcases hv_u with (hv1 | hv2) | hv3
    · exact hv.1.1 hv1
    · exact hv.1.2 hv2
    · exact hv.2 hv3
  · intro v hv
    dsimp only [𝒯, Set.mem_ofPred_eq] at hv
    refine hT_dual.singleton_notMem v ?_
    convert hv using 1
    ext x
    simp

/-- Non-degenerate witness on `cycleGraph 5`: `{S | S.ncard ≤ 1}` is a rank-tangle of order `2`. -/
theorem isRankTangle_cycleGraph_five_two :
    IsRankTangle (cycleGraph 5) 2 {S : Set (Fin 5) | S.ncard ≤ 1} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    dsimp at hS
    exact ((cycleGraph 5).cutRank_le_ncard S).trans_lt (by omega)
  · intro X Y hXY hrk
    rw [cutrank_eq_cutRank_of_bipartition _ hXY] at hrk
    have hsum := hXY.ncard_add_ncard
    rw [Nat.card_fin] at hsum
    have hnot2 : X.ncard ≠ 2 ∧ X.ncard ≠ 3 := by
      refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩
      · have := SimpleGraph.cutRank_cycleGraph_five_of_ncard_eq_two h2
        omega
      · have hXc2 : Xᶜ.ncard = 2 := by
          have hs := Set.ncard_add_ncard_compl X
          rw [Nat.card_fin] at hs
          omega
        have := SimpleGraph.cutRank_cycleGraph_five_of_ncard_eq_two hXc2
        rw [SimpleGraph.cutRank_compl_set] at this
        omega
    rcases (show X.ncard ≤ 1 ∨ 4 ≤ X.ncard by omega) with hle1 | hge4
    · exact Or.inl ⟨hle1, by dsimp; omega⟩
    · exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩
  · intro S₁ h₁ S₂ h₂ S₃ h₃ huniv
    have hu := (Set.ncard_union_le (S₁ ∪ S₂) S₃).trans
      (Nat.add_le_add_right (Set.ncard_union_le S₁ S₂) _)
    rw [huniv, Set.ncard_univ, Nat.card_fin] at hu
    dsimp at h₁ h₂ h₃
    omega
  · intro v hv
    dsimp at hv
    have hs := Set.ncard_add_ncard_compl ({v} : Set (Fin 5))
    rw [Set.ncard_singleton, Nat.card_fin] at hs
    omega

end RankTangles

/-! ### Definition 2.5–2.7: Well-Behaved Separations, Tree Decompositions, and Treewidth -/

section WellBehavedAndTreewidth

variable {V I : Type*}

/-- **Definition 2.5 (`\label{def: well-behaved separations}`, `main.tex:171–172`)**:
A partition `(X, Y)` of `V` is `(s, ε)`-well-behaved at parameter `r` if for every partition
`(A, B)` of `X` with `cutrank G A Y ≤ 70 * r` and `|A| ≤ 6 * s`, one has
`cutrank G (A ∪ Y) B ≥ 6 * ε * (70 * r)`. -/
@[expose] def IsWellBehavedSeparation (G : SimpleGraph V) (r : ℕ) (s ε : ℝ)
    (X Y : Set V) : Prop :=
  IsVertexBipartition X Y ∧
    ∀ A B : Set V, Disjoint A B → A ∪ B = X →
      cutrank G A Y ≤ 70 * r → (A.ncard : ℝ) ≤ 6 * s →
      6 * ε * (70 * (r : ℝ)) ≤ (cutrank G (A ∪ Y) B : ℝ)

/-- Specialization of `IsWellBehavedSeparation` at `(s, ε) = (3 * |Y|, 1 / 7)` (`main.tex:172,
244`), where `6 * (1 / 7) * (70 * r) = 60 * r` and `6 * (3 * |Y|) = 18 * |Y|`. -/
theorem isWellBehavedSeparation_three_mul_one_seventh_iff (G : SimpleGraph V) (r : ℕ)
    (X Y : Set V) :
    IsWellBehavedSeparation G r (3 * (Y.ncard : ℝ)) (1 / 7) X Y ↔
      IsVertexBipartition X Y ∧
        ∀ A B : Set V, Disjoint A B → A ∪ B = X →
          cutrank G A Y ≤ 70 * r → A.ncard ≤ 18 * Y.ncard →
          60 * r ≤ cutrank G (A ∪ Y) B := by
  unfold IsWellBehavedSeparation
  refine and_congr_right fun _ ↦ forall₂_congr fun A B ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hA : ((A.ncard : ℝ) ≤ 6 * (3 * (Y.ncard : ℝ))) ↔ A.ncard ≤ 18 * Y.ncard := by
    constructor
    · intro h
      have h' : (A.ncard : ℝ) ≤ ((18 * Y.ncard : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_le.mp h'
    · intro h
      have h' : (A.ncard : ℝ) ≤ (18 * Y.ncard : ℕ) := by exact_mod_cast h
      push_cast at h'
      linarith
  have hB : (6 * (1 / 7 : ℝ) * (70 * (r : ℝ)) ≤ (cutrank G (A ∪ Y) B : ℝ)) ↔
      60 * r ≤ cutrank G (A ∪ Y) B := by
    have heq : 6 * (1 / 7 : ℝ) * (70 * (r : ℝ)) = ((60 * r : ℕ) : ℝ) := by
      push_cast
      ring
    rw [heq, Nat.cast_le]
  rw [hA, hB]

/-- **Definition 2.6 (`main.tex:181–187`)**: Tree decomposition of a graph `G`
(`SimpleGraph.IsTreeDecomposition`). -/
abbrev IsTreeDecomposition (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) : Prop :=
  G.IsTreeDecomposition T X

/-- **Definition 2.7 (`main.tex:189–191`)**: Treewidth `tw(G)` of a finite simple graph `G`
(`SimpleGraph.treewidth`). -/
noncomputable abbrev graphTreewidth [Finite V] (G : SimpleGraph V) : ℕ :=
  G.treewidth

/-- **Definition 2.7 footnote (`main.tex:190`)**: Seymour–Thomas equivalence between
`k - 1 ≤ tw(G)` and the existence of a bramble of order at least `k` (`1 ≤ k`). -/
theorem treewidth_ge_sub_one_iff_exists_bramble [Finite V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    k - 1 ≤ graphTreewidth G ↔
      ∃ ℬ : Set (Set V), PaperLib.SimpleGraph.IsBramble G ℬ ∧
        k ≤ PaperLib.SimpleGraph.brambleOrder ℬ := by
  have hk_eq : k - 1 + 1 = k := by omega
  simpa [hk_eq] using
    PaperLib.SimpleGraph.le_treewidth_iff_exists_isBramble (G := G) (k := k - 1)

end WellBehavedAndTreewidth

end Papers.arxiv_2511_13528
