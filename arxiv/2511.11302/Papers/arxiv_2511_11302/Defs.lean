module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302 (v2), https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import PaperLib.Combinatorics.Digraph.RobustExpander

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Ore-Type Antidirected Hamiltonicity in Oriented Graphs

Foundational definitions and basic algebraic/counting lemmas for *Ore-type condition for
antidirected Hamilton cycles in oriented graphs* (`arXiv:2511.11302`):

1. **Ore-type degree invariant and antidirected Hamilton cycles**:
   `oreSum` (`σ_{+-}(G)`), `alternatingCycleDirs`, and `HasAntiDirectedHamiltonCycle`.
2. **Restricted neighborhoods and degrees in vertex subsets**:
   `outNeighborsIn`, `inNeighborsIn`, `outDegreeIn`, `inDegreeIn`, `degreeIn`, with arc-count
   identities and oriented-graph upper bounds.
3. **4-partitions, nice partitions, good/bad vertices, special arcs, and `D`-proper paths**:
   `IsPartition4`, `IsNicePartition`, `IsGoodVertex`, `IsBadVertex`, `IsSpecialArc`,
   `IsAcceptable`, and `IsDProperPath`, together with exact converse-reversal duality under
   `(D, A, B, C, D_part) ↦ (D.reverse, C, B, A, D_part)`.

## Main declarations

- `Papers.arxiv_2511_11302.oreSum`
- `Papers.arxiv_2511_11302.HasAntiDirectedHamiltonCycle`
- `Papers.arxiv_2511_11302.outNeighborsIn`, `Papers.arxiv_2511_11302.inNeighborsIn`,
  `Papers.arxiv_2511_11302.outDegreeIn`, `Papers.arxiv_2511_11302.inDegreeIn`,
  `Papers.arxiv_2511_11302.degreeIn`
- `Papers.arxiv_2511_11302.IsPartition4`, `Papers.arxiv_2511_11302.IsNicePartition`,
  `Papers.arxiv_2511_11302.IsGoodVertex`, `Papers.arxiv_2511_11302.IsBadVertex`,
  `Papers.arxiv_2511_11302.IsSpecialArc`, `Papers.arxiv_2511_11302.IsAcceptable`,
  `Papers.arxiv_2511_11302.IsDProperPath`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 1: `oreSum` (`σ_{+-}(G)`),
    `HasAntiDirectedHamiltonCycle`.
  - Section 2: `outNeighborsIn`, `inNeighborsIn`,
    `outDegreeIn`, `inDegreeIn`, `degreeIn`.
  - Section 4: `IsPartition4`, `IsNicePartition`, `IsGoodVertex`, `IsBadVertex`,
    `IsSpecialArc`, `IsAcceptable`, `IsDProperPath`.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

/-! ### Section 1: Ore-Type Parameter and Antidirected Hamilton Cycles -/

section OreAndAntiDirected

/-- The Ore-type degree parameter `σ_{+-}(D) = min {d^+(x) + d^-(y) | x ≠ y, ¬ D.Adj x y}`
for a finite digraph `D`. -/
@[expose] noncomputable def oreSum {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  sInf ((fun p : V × V ↦ D.outDegree p.1 + D.inDegree p.2) ''
    {p : V × V | p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2})

/-- Definitional unfolding of `oreSum`. -/
lemma oreSum_def {V : Type*} [Fintype V] (D : Digraph V) :
    oreSum D = sInf ((fun p : V × V ↦ D.outDegree p.1 + D.inDegree p.2) ''
      {p : V × V | p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2}) := rfl

/-- Any non-adjacent pair of distinct vertices `x ≠ y` bounds `oreSum D` from above by
`d^+(x) + d^-(y)`. -/
theorem oreSum_le {V : Type*} [Fintype V] {D : Digraph V} {x y : V}
    (hne : x ≠ y) (hadj : ¬ D.Adj x y) :
    oreSum D ≤ D.outDegree x + D.inDegree y :=
  Nat.sInf_le ⟨(x, y), ⟨hne, hadj⟩, rfl⟩

/-- Lower-bound characterization of `oreSum D` when at least one non-arc pair exists. -/
theorem le_oreSum_iff {V : Type*} [Fintype V] {D : Digraph V}
    (hex : ∃ x y : V, x ≠ y ∧ ¬ D.Adj x y) {k : ℕ} :
    k ≤ oreSum D ↔ ∀ x y : V, x ≠ y → ¬ D.Adj x y → k ≤ D.outDegree x + D.inDegree y := by
  have hne : ((fun p : V × V ↦ D.outDegree p.1 + D.inDegree p.2) ''
      {p : V × V | p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2}).Nonempty := by
    obtain ⟨x, y, hxy, hadj⟩ := hex
    exact ⟨_, ⟨(x, y), ⟨hxy, hadj⟩, rfl⟩⟩
  rw [oreSum_def, le_csInf_iff (OrderBot.bddBelow _) hne]
  refine ⟨fun h x y hxy hadj ↦ h _ ⟨(x, y), ⟨hxy, hadj⟩, rfl⟩, ?_⟩
  rintro h _ ⟨⟨x, y⟩, ⟨hxy, hadj⟩, rfl⟩
  exact h x y hxy hadj

/-- Every oriented graph on at least `2` vertices has a non-arc pair of distinct vertices. -/
theorem exists_non_adj_of_isOriented {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hcard : 2 ≤ Fintype.card V) :
    ∃ x y : V, x ≠ y ∧ ¬ D.Adj x y := by
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  by_cases hadj : D.Adj x y
  · exact ⟨y, x, hxy.symm, hD.not_adj_symm hadj⟩
  · exact ⟨x, y, hxy, hadj⟩

/-- Arc reversal preserves `oreSum`. -/
@[simp] theorem oreSum_reverse {V : Type*} [Fintype V] (D : Digraph V) :
    oreSum D.reverse = oreSum D := by
  rw [oreSum_def, oreSum_def]
  congr 1; ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq, Digraph.reverse_adj, Digraph.outDegree_reverse,
    Digraph.inDegree_reverse, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hne, hadj⟩, hm⟩; exact ⟨y, x, ⟨hne.symm, hadj⟩, by omega⟩
  · rintro ⟨x, y, ⟨hne, hadj⟩, hm⟩; exact ⟨y, x, ⟨hne.symm, hadj⟩, by omega⟩

/-- A finite digraph `D` contains an antidirected Hamilton cycle if it contains a copy of
`Digraph.orientedCycle (Fintype.card V) dirs` for some antidirected orientation `dirs`. -/
@[expose] def HasAntiDirectedHamiltonCycle {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  ∃ dirs : ZMod (Fintype.card V) → Bool,
    (Digraph.orientedCycle (Fintype.card V) dirs).IsAntiDirected ∧
      (Digraph.orientedCycle (Fintype.card V) dirs).ContainsCopy D

/-- Definitional unfolding of `HasAntiDirectedHamiltonCycle`. -/
lemma hasAntiDirectedHamiltonCycle_def {V : Type*} [Fintype V] (D : Digraph V) :
    HasAntiDirectedHamiltonCycle D =
      ∃ dirs : ZMod (Fintype.card V) → Bool,
        (Digraph.orientedCycle (Fintype.card V) dirs).IsAntiDirected ∧
          (Digraph.orientedCycle (Fintype.card V) dirs).ContainsCopy D := rfl

/-- Characterization of `HasAntiDirectedHamiltonCycle`. -/
@[grind =] theorem hasAntiDirectedHamiltonCycle_iff {V : Type*} [Fintype V] {D : Digraph V} :
    HasAntiDirectedHamiltonCycle D ↔
      ∃ dirs : ZMod (Fintype.card V) → Bool,
        (Digraph.orientedCycle (Fintype.card V) dirs).IsAntiDirected ∧
          (Digraph.orientedCycle (Fintype.card V) dirs).ContainsCopy D := .rfl

/-- Arc reversal preserves and reflects `HasAntiDirectedHamiltonCycle`. -/
@[simp] theorem hasAntiDirectedHamiltonCycle_reverse_iff {V : Type*} [Fintype V] (D : Digraph V) :
    HasAntiDirectedHamiltonCycle D.reverse ↔ HasAntiDirectedHamiltonCycle D := by
  suffices h : ∀ {E : Digraph V},
      HasAntiDirectedHamiltonCycle E → HasAntiDirectedHamiltonCycle E.reverse from
    ⟨fun hr ↦ by simpa using h hr, h⟩
  rintro E ⟨dirs, hanti, ⟨f⟩⟩
  refine ⟨fun i ↦ !dirs i, ?_, ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, f.injective⟩⟩⟩
  · rw [← Digraph.orientedCycle_reverse]
    exact hanti.reverse
  · apply f.map_adj
    rw [← Digraph.orientedCycle_reverse] at hij
    exact hij

/-- Standard alternating direction tuple on `ZMod n` (`true` on even values, `false` on odd). -/
@[expose] def alternatingCycleDirs (n : ℕ) : ZMod n → Bool := fun i ↦ decide (Even i.val)

/-- For positive even `n`, `Digraph.orientedCycle n (alternatingCycleDirs n)` is antidirected. -/
theorem isAntiDirected_orientedCycle_alternating {n : ℕ} (hn0 : 0 < n) (heven : Even n) :
    (Digraph.orientedCycle n (alternatingCycleDirs n)).IsAntiDirected := by
  have : NeZero n := ⟨hn0.ne'⟩
  have halt : ∀ i : ZMod n, alternatingCycleDirs n (i + 1) = !alternatingCycleDirs n i := by
    intro i
    simp only [alternatingCycleDirs]
    have hval : (i + 1).val = (i.val + 1) % n := by
      have h1 := ZMod.val_add i 1
      by_cases hn1 : n = 1
      · subst hn1; rcases heven with ⟨k, hk⟩; omega
      · have : Fact (1 < n) := ⟨by omega⟩
        simpa [ZMod.val_one] using h1
    rw [hval]
    have hmod : Even ((i.val + 1) % n) ↔ Even (i.val + 1) := by
      rcases heven with ⟨k, rfl⟩
      rw [Nat.even_iff, Nat.even_iff, Nat.mod_mod_of_dvd (i.val + 1) ⟨k, by omega⟩]
    by_cases hi : Even i.val
    · have hnot : ¬ Even (i.val + 1) := by
        rw [Nat.even_add_one]; exact not_not.mpr hi
      simp [hi, show ¬ Even ((i.val + 1) % n) from fun h ↦ hnot (hmod.mp h)]
    · have hyes : Even (i.val + 1) := by rw [Nat.even_add_one]; exact hi
      simp [hi, show Even ((i.val + 1) % n) from hmod.mpr hyes]
  intro u v w ⟨huv, hvw⟩
  rw [Digraph.orientedCycle_adj] at huv hvw
  rcases huv with ⟨rfl, hdu⟩ | ⟨rfl, hdv⟩ <;> rcases hvw with ⟨rfl, hdv'⟩ | ⟨hvu, hdw⟩
  · rw [halt u, hdu] at hdv'; simp at hdv'
  · have h1 : w = u := (add_right_cancel hvu).symm
    subst h1; rw [hdu] at hdw; simp at hdw
  · rw [hdv] at hdv'; simp at hdv'
  · subst hvu; rw [halt w, hdw] at hdv; simp at hdv

/-- Standard alternating direction tuple on `Fin k` (`true` at even indices, `false` at odd). -/
@[expose] def alternatingPathDirs (k : ℕ) : Fin k → Bool := fun i ↦ decide (Even i.val)

@[simp] theorem alternatingPathDirs_apply (k : ℕ) (i : Fin k) :
    alternatingPathDirs k i = decide (Even i.val) := rfl

/-- `Digraph.orientedPath k (alternatingPathDirs k)` is antidirected for every `k`. -/
theorem isAntiDirected_orientedPath_alternating (k : ℕ) :
    (Digraph.orientedPath k (alternatingPathDirs k)).IsAntiDirected := by
  rw [Digraph.isAntiDirected_orientedPath_iff]
  intro i hi heq
  simp only [alternatingPathDirs, Nat.even_add_one, decide_not, Bool.eq_not_self] at heq

end OreAndAntiDirected

/-! ### Section 2: Restricted Neighborhoods and Degrees in Vertex Subsets -/

section SubsetDegrees

variable {V : Type*}

/-- The finset of out-neighbors of `v` lying inside `S : Finset V`. -/
@[expose] noncomputable def outNeighborsIn (D : Digraph V) (v : V) (S : Finset V) : Finset V := by
  classical exact S.filter (fun w ↦ D.Adj v w)

/-- The finset of in-neighbors of `v` lying inside `S : Finset V`. -/
@[expose] noncomputable def inNeighborsIn (D : Digraph V) (v : V) (S : Finset V) : Finset V := by
  classical exact S.filter (fun u ↦ D.Adj u v)

/-- The out-degree `d^+(v, S)` of `v` into `S : Finset V`. -/
@[expose] noncomputable def outDegreeIn (D : Digraph V) (v : V) (S : Finset V) : ℕ :=
  #(outNeighborsIn D v S)

/-- The in-degree `d^-(v, S)` of `v` from `S : Finset V`. -/
@[expose] noncomputable def inDegreeIn (D : Digraph V) (v : V) (S : Finset V) : ℕ :=
  #(inNeighborsIn D v S)

/-- The total degree `d(v, S) = d^+(v, S) + d^-(v, S)` of `v` in `S : Finset V`. -/
@[expose] noncomputable def degreeIn (D : Digraph V) (v : V) (S : Finset V) : ℕ :=
  outDegreeIn D v S + inDegreeIn D v S

@[simp] theorem mem_outNeighborsIn_iff {D : Digraph V} {v w : V} {S : Finset V} :
    w ∈ outNeighborsIn D v S ↔ w ∈ S ∧ D.Adj v w := by
  classical simp [outNeighborsIn]

@[simp] theorem mem_inNeighborsIn_iff {D : Digraph V} {u v : V} {S : Finset V} :
    u ∈ inNeighborsIn D v S ↔ u ∈ S ∧ D.Adj u v := by
  classical simp [inNeighborsIn]

@[simp] theorem outNeighborsIn_empty (D : Digraph V) (v : V) :
    outNeighborsIn D v ∅ = ∅ := by classical simp [outNeighborsIn]

@[simp] theorem inNeighborsIn_empty (D : Digraph V) (v : V) :
    inNeighborsIn D v ∅ = ∅ := by classical simp [inNeighborsIn]

@[simp] theorem outDegreeIn_empty (D : Digraph V) (v : V) : outDegreeIn D v ∅ = 0 := by
  simp [outDegreeIn]

@[simp] theorem inDegreeIn_empty (D : Digraph V) (v : V) : inDegreeIn D v ∅ = 0 := by
  simp [inDegreeIn]

/-- Definitional unfolding of `outDegreeIn`. -/
lemma outDegreeIn_def (D : Digraph V) (v : V) (S : Finset V) :
    outDegreeIn D v S = #(outNeighborsIn D v S) := rfl

/-- Definitional unfolding of `inDegreeIn`. -/
lemma inDegreeIn_def (D : Digraph V) (v : V) (S : Finset V) :
    inDegreeIn D v S = #(inNeighborsIn D v S) := rfl

@[simp] theorem outDegreeIn_univ [Fintype V] (D : Digraph V) (v : V) :
    outDegreeIn D v univ = D.outDegree v := by
  classical
  rw [D.outDegree_eq_card_filter v]
  simp only [outDegreeIn_def, outNeighborsIn]

@[simp] theorem inDegreeIn_univ [Fintype V] (D : Digraph V) (v : V) :
    inDegreeIn D v univ = D.inDegree v := by
  classical
  rw [D.inDegree_eq_card_filter v]
  simp only [inDegreeIn_def, inNeighborsIn]

@[simp] theorem outNeighborsIn_reverse (D : Digraph V) (v : V) (S : Finset V) :
    outNeighborsIn D.reverse v S = inNeighborsIn D v S := by
  classical ext u; simp only [mem_outNeighborsIn_iff, mem_inNeighborsIn_iff, Digraph.reverse_adj]

@[simp] theorem inNeighborsIn_reverse (D : Digraph V) (v : V) (S : Finset V) :
    inNeighborsIn D.reverse v S = outNeighborsIn D v S := by
  classical ext u; simp only [mem_inNeighborsIn_iff, mem_outNeighborsIn_iff, Digraph.reverse_adj]

@[simp] theorem outDegreeIn_reverse (D : Digraph V) (v : V) (S : Finset V) :
    outDegreeIn D.reverse v S = inDegreeIn D v S := by
  classical simp only [outDegreeIn, inDegreeIn]; rfl

@[simp] theorem inDegreeIn_reverse (D : Digraph V) (v : V) (S : Finset V) :
    inDegreeIn D.reverse v S = outDegreeIn D v S := by
  classical simp only [outDegreeIn, inDegreeIn]; rfl

theorem outDegreeIn_le_card (D : Digraph V) (v : V) (S : Finset V) :
    outDegreeIn D v S ≤ #S := by
  classical exact card_filter_le _ _

theorem inDegreeIn_le_card (D : Digraph V) (v : V) (S : Finset V) :
    inDegreeIn D v S ≤ #S := by
  classical exact card_filter_le _ _

theorem outDegreeIn_mono {D : Digraph V} (v : V) {S T : Finset V} (hST : S ⊆ T) :
    outDegreeIn D v S ≤ outDegreeIn D v T := by
  refine card_le_card fun w hw ↦ ?_
  rw [mem_outNeighborsIn_iff] at hw ⊢
  exact ⟨hST hw.1, hw.2⟩

theorem inDegreeIn_mono {D : Digraph V} (v : V) {S T : Finset V} (hST : S ⊆ T) :
    inDegreeIn D v S ≤ inDegreeIn D v T := by
  refine card_le_card fun u hu ↦ ?_
  rw [mem_inNeighborsIn_iff] at hu ⊢
  exact ⟨hST hu.1, hu.2⟩

theorem outDegreeIn_union_of_disjoint [DecidableEq V] (D : Digraph V) (v : V)
    {S T : Finset V} (hdisj : Disjoint S T) :
    outDegreeIn D v (S ∪ T) = outDegreeIn D v S + outDegreeIn D v T := by
  have h1 : outNeighborsIn D v (S ∪ T) = outNeighborsIn D v S ∪ outNeighborsIn D v T := by
    ext w; simp only [mem_outNeighborsIn_iff, mem_union]; tauto
  have h2 : Disjoint (outNeighborsIn D v S) (outNeighborsIn D v T) :=
    disjoint_left.mpr fun w hwS hwT ↦
      disjoint_left.mp hdisj (mem_outNeighborsIn_iff.mp hwS).1 (mem_outNeighborsIn_iff.mp hwT).1
  rw [outDegreeIn, h1, card_union_of_disjoint h2]; rfl

theorem inDegreeIn_union_of_disjoint [DecidableEq V] (D : Digraph V) (v : V)
    {S T : Finset V} (hdisj : Disjoint S T) :
    inDegreeIn D v (S ∪ T) = inDegreeIn D v S + inDegreeIn D v T := by
  simpa using outDegreeIn_union_of_disjoint D.reverse v hdisj

theorem outDegreeIn_sdiff_le [DecidableEq V] (D : Digraph V) (v : V) (S T : Finset V) :
    outDegreeIn D v S ≤ outDegreeIn D v (S \ T) + #T := by
  have hsub : outNeighborsIn D v S ⊆ outNeighborsIn D v (S \ T) ∪ T := by
    intro w hw
    rw [mem_outNeighborsIn_iff] at hw
    by_cases hwT : w ∈ T
    · exact mem_union_right _ hwT
    · exact mem_union_left _ (mem_outNeighborsIn_iff.mpr ⟨mem_sdiff.mpr ⟨hw.1, hwT⟩, hw.2⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem inDegreeIn_sdiff_le [DecidableEq V] (D : Digraph V) (v : V) (S T : Finset V) :
    inDegreeIn D v S ≤ inDegreeIn D v (S \ T) + #T := by
  simpa using outDegreeIn_sdiff_le D.reverse v S T

/-- `D.arcCountBetween A B` equals the sum of `outDegreeIn D u B` over `u ∈ A`. -/
theorem arcCountBetween_eq_sum_outDegreeIn (D : Digraph V) (A B : Finset V) :
    D.arcCountBetween A B = ∑ u ∈ A, outDegreeIn D u B := by
  rw [D.arcCountBetween_eq_sum_outNeighbor A B]
  refine sum_congr rfl fun u _ ↦ ?_
  classical
  rw [outDegreeIn, outNeighborsIn, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [and_comm]

/-- `D.arcCountBetween A B` equals the sum of `inDegreeIn D v A` over `v ∈ B`. -/
theorem arcCountBetween_eq_sum_inDegreeIn (D : Digraph V) (A B : Finset V) :
    D.arcCountBetween A B = ∑ v ∈ B, inDegreeIn D v A := by
  rw [← D.arcCountBetween_reverse, arcCountBetween_eq_sum_outDegreeIn]
  refine sum_congr rfl fun v _ ↦ outDegreeIn_reverse D v A

/-- In an oriented graph `D`, `d^+(v, S) + d^-(v, S) ≤ #(S \ {v})`. -/
theorem outDegreeIn_add_inDegreeIn_le_card_sdiff [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (v : V) (S : Finset V) :
    outDegreeIn D v S + inDegreeIn D v S ≤ #(S \ {v}) := by
  have hdisj : Disjoint (outNeighborsIn D v S) (inNeighborsIn D v S) :=
    disjoint_left.mpr fun w hw1 hw2 ↦
      hD (mem_outNeighborsIn_iff.mp hw1).2 (mem_inNeighborsIn_iff.mp hw2).2
  have hsub : outNeighborsIn D v S ∪ inNeighborsIn D v S ⊆ S \ {v} := by
    intro w hw
    rcases mem_union.mp hw with hw1 | hw2
    · obtain ⟨hwS, hvw⟩ := mem_outNeighborsIn_iff.mp hw1
      refine mem_sdiff.mpr ⟨hwS, fun hmem ↦ ?_⟩
      rw [mem_singleton] at hmem; subst hmem; exact hD.isLoopless w hvw
    · obtain ⟨hwS, hwv⟩ := mem_inNeighborsIn_iff.mp hw2
      refine mem_sdiff.mpr ⟨hwS, fun hmem ↦ ?_⟩
      rw [mem_singleton] at hmem; subst hmem; exact hD.isLoopless w hwv
  rw [outDegreeIn, inDegreeIn, ← card_union_of_disjoint hdisj]
  exact card_le_card hsub

/-- In an oriented graph `D`, `d^+(v, S) + d^-(v, S) ≤ #S`. -/
theorem outDegreeIn_add_inDegreeIn_le {D : Digraph V}
    (hD : D.IsOriented) (v : V) (S : Finset V) :
    outDegreeIn D v S + inDegreeIn D v S ≤ #S := by
  classical
  exact (outDegreeIn_add_inDegreeIn_le_card_sdiff hD v S).trans (card_le_card sdiff_subset)

/-- In an oriented graph `D`, `2 * e(S, S) ≤ #S * (#S - 1)`. -/
theorem two_mul_arcCountBetween_self_le {D : Digraph V}
    (hD : D.IsOriented) (S : Finset V) :
    2 * D.arcCountBetween S S ≤ #S * (#S - 1) := by
  classical
  have h1 : 2 * D.arcCountBetween S S =
      ∑ v ∈ S, (outDegreeIn D v S + inDegreeIn D v S) := by
    rw [two_mul, sum_add_distrib, ← arcCountBetween_eq_sum_outDegreeIn,
      ← arcCountBetween_eq_sum_inDegreeIn]
  rw [h1]
  calc ∑ v ∈ S, (outDegreeIn D v S + inDegreeIn D v S)
      ≤ ∑ v ∈ S, #(S \ {v}) := sum_le_sum fun v _ ↦
        outDegreeIn_add_inDegreeIn_le_card_sdiff hD v S
    _ = ∑ _v ∈ S, (#S - 1) := sum_congr rfl fun v hv ↦ by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hv), card_singleton]
    _ = #S * (#S - 1) := by rw [sum_const, smul_eq_mul]

/-- Every nonempty vertex subset `S` in an oriented graph contains a vertex `v ∈ S` with
`2 * d^+(v, S) ≤ #S - 1`. -/
theorem exists_outDegreeIn_le_half {D : Digraph V}
    (hD : D.IsOriented) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, 2 * outDegreeIn D v S ≤ #S - 1 := by
  by_contra hall
  push Not at hall
  have hsum_gt : #S * (#S - 1) < ∑ v ∈ S, 2 * outDegreeIn D v S := by
    calc #S * (#S - 1) = ∑ _v ∈ S, (#S - 1) := by rw [sum_const, smul_eq_mul]
      _ < ∑ v ∈ S, 2 * outDegreeIn D v S := sum_lt_sum_of_nonempty hS hall
  have hsum_eq : ∑ v ∈ S, 2 * outDegreeIn D v S = 2 * D.arcCountBetween S S := by
    rw [← mul_sum, arcCountBetween_eq_sum_outDegreeIn]
  have hle := two_mul_arcCountBetween_self_le hD S
  omega

/-- Every nonempty vertex subset `S` in an oriented graph contains a vertex `v ∈ S` with
`2 * d^-(v, S) ≤ #S - 1`. -/
theorem exists_inDegreeIn_le_half {D : Digraph V}
    (hD : D.IsOriented) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, 2 * inDegreeIn D v S ≤ #S - 1 := by
  obtain ⟨v, hv, hle⟩ :=
    exists_outDegreeIn_le_half (D := D.reverse) (fun _ _ huv hvu ↦ hD hvu huv) hS
  refine ⟨v, hv, ?_⟩
  rwa [outDegreeIn_reverse] at hle

end SubsetDegrees

/-! ### Section 3: 4-Partitions, Nice Partitions, Good Vertices, Special Arcs, Proper Paths -/

section PartitionDefs

variable {V : Type*}

/-- A 4-partition `(A, B, C, D_part)` of the finite vertex set `univ : Finset V`. -/
structure IsPartition4 [Fintype V] [DecidableEq V] (A B C D_part : Finset V) : Prop where
  /-- `A` and `B` are disjoint. -/
  disj_AB : Disjoint A B
  /-- `A` and `C` are disjoint. -/
  disj_AC : Disjoint A C
  /-- `A` and `D_part` are disjoint. -/
  disj_AD : Disjoint A D_part
  /-- `B` and `C` are disjoint. -/
  disj_BC : Disjoint B C
  /-- `B` and `D_part` are disjoint. -/
  disj_BD : Disjoint B D_part
  /-- `C` and `D_part` are disjoint. -/
  disj_CD : Disjoint C D_part
  /-- The four parts cover `univ`. -/
  union_eq : A ∪ B ∪ C ∪ D_part = univ

theorem IsPartition4.card_sum [Fintype V] [DecidableEq V] {A B C D_part : Finset V}
    (hP : IsPartition4 A B C D_part) :
    #A + #B + #C + #D_part = Fintype.card V := by
  have h1 : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hP.disj_AC, hP.disj_BC⟩
  have h2 : Disjoint (A ∪ B ∪ C) D_part :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hP.disj_AD, hP.disj_BD⟩, hP.disj_CD⟩
  have hcard : #(A ∪ B ∪ C ∪ D_part) = Fintype.card V := by rw [hP.union_eq, card_univ]
  rw [card_union_of_disjoint h2, card_union_of_disjoint h1,
    card_union_of_disjoint hP.disj_AB] at hcard
  exact hcard

theorem IsPartition4.swapAC [Fintype V] [DecidableEq V] {A B C D_part : Finset V}
    (hP : IsPartition4 A B C D_part) :
    IsPartition4 C B A D_part where
  disj_AB := hP.disj_BC.symm
  disj_AC := hP.disj_AC.symm
  disj_AD := hP.disj_CD
  disj_BC := hP.disj_AB.symm
  disj_BD := hP.disj_BD
  disj_CD := hP.disj_AD
  union_eq := by
    rw [← hP.union_eq]; ext v; simp only [mem_union]; tauto

theorem IsPartition4.mem_cases [Fintype V] [DecidableEq V] {A B C D_part : Finset V}
    (hP : IsPartition4 A B C D_part) (v : V) :
    v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D_part := by
  have hv : v ∈ A ∪ B ∪ C ∪ D_part := by rw [hP.union_eq]; exact mem_univ v
  simp only [mem_union] at hv
  tauto

/-- An `(ε, K)`-nice partition `(A, B, C, D_part)` of `D` (Definition 2). -/
structure IsNicePartition [Fintype V] [DecidableEq V] (D : Digraph V) (ε K : ℝ)
    (A B C D_part : Finset V) : Prop where
  /-- `(A, B, C, D_part)` is a partition of `univ`. -/
  part : IsPartition4 A B C D_part
  /-- `|A| ≤ |C|`. -/
  card_A_le_C : #A ≤ #C
  /-- `|A| + |C| = n / 2 ± K * ε * n`. -/
  card_AC_close :
    |((#A : ℝ) + (#C : ℝ)) - (Fintype.card V : ℝ) / 2| ≤ K * ε * (Fintype.card V : ℝ)
  /-- `|B| = n / 4 ± K * ε * n`. -/
  card_B_close :
    |(#B : ℝ) - (Fintype.card V : ℝ) / 4| ≤ K * ε * (Fintype.card V : ℝ)
  /-- `|D| = n / 4 ± K * ε * n`. -/
  card_D_close :
    |(#D_part : ℝ) - (Fintype.card V : ℝ) / 4| ≤ K * ε * (Fintype.card V : ℝ)
  /-- `e(A ∪ D, C ∪ D) ≤ ε ^ 2 * n ^ 2`. -/
  arcCount_AD_CD_le :
    (D.arcCountBetween (A ∪ D_part) (C ∪ D_part) : ℝ) ≤
      ε ^ 2 * (Fintype.card V : ℝ) ^ 2

/-- A vertex `v` is `δ`-good relative to `(A, B, C, D_part)`
(Definition 3). -/
@[expose] def IsGoodVertex [Fintype V] (D : Digraph V) (δ : ℝ) (A B C D_part : Finset V)
    (v : V) : Prop :=
  let n : ℝ := (Fintype.card V : ℝ)
  (v ∈ A →
    (#A : ℝ) / 2 - δ * n ≤ (outDegreeIn D v A : ℝ) ∧
    (#A : ℝ) / 2 - δ * n ≤ (inDegreeIn D v A : ℝ) ∧
    (#B : ℝ) - δ * n ≤ (outDegreeIn D v B : ℝ) ∧
    (#D_part : ℝ) - δ * n ≤ (inDegreeIn D v D_part : ℝ)) ∧
  (v ∈ B →
    (#C : ℝ) - δ * n ≤ (outDegreeIn D v C : ℝ) ∧
    (#A : ℝ) - δ * n ≤ (inDegreeIn D v A : ℝ)) ∧
  (v ∈ C →
    (#C : ℝ) / 2 - δ * n ≤ (outDegreeIn D v C : ℝ) ∧
    (#C : ℝ) / 2 - δ * n ≤ (inDegreeIn D v C : ℝ) ∧
    (#D_part : ℝ) - δ * n ≤ (outDegreeIn D v D_part : ℝ) ∧
    (#B : ℝ) - δ * n ≤ (inDegreeIn D v B : ℝ)) ∧
  (v ∈ D_part →
    (#C : ℝ) / 2 - δ * n ≤ (outDegreeIn D v B : ℝ) ∧
    (#A : ℝ) / 2 - δ * n ≤ (inDegreeIn D v B : ℝ) ∧
    (#A : ℝ) - δ * n ≤ (outDegreeIn D v A : ℝ) ∧
    (#C : ℝ) - δ * n ≤ (inDegreeIn D v C : ℝ))

/-- A vertex is `δ`-bad if it is not `δ`-good. -/
@[expose] def IsBadVertex [Fintype V] (D : Digraph V) (δ : ℝ) (A B C D_part : Finset V)
    (v : V) : Prop :=
  ¬ IsGoodVertex D δ A B C D_part v

/-- Converse reversal swaps `A` and `C` in `IsGoodVertex`. -/
@[simp] theorem isGoodVertex_reverse_swapAC [Fintype V] (D : Digraph V) (δ : ℝ)
    (A B C D_part : Finset V) (v : V) :
    IsGoodVertex D.reverse δ C B A D_part v ↔ IsGoodVertex D δ A B C D_part v := by
  simp only [IsGoodVertex, outDegreeIn_reverse, inDegreeIn_reverse]
  tauto

/-- Converse reversal swaps `A` and `C` in `IsBadVertex`. -/
@[simp] theorem isBadVertex_reverse_swapAC [Fintype V] (D : Digraph V) (δ : ℝ)
    (A B C D_part : Finset V) (v : V) :
    IsBadVertex D.reverse δ C B A D_part v ↔ IsBadVertex D δ A B C D_part v := by
  simp only [IsBadVertex, isGoodVertex_reverse_swapAC]

/-- An arc `u → v` is special for `(A, B, C, D_part)` if `(u, v) ∈ (A ∪ D) × (C ∪ D)` or
`(u, v) ∈ (B ∪ C) × (A ∪ B)` (Section 4, line 536). -/
@[expose] def IsSpecialArc [DecidableEq V] (D : Digraph V) (A B C D_part : Finset V)
    (u v : V) : Prop :=
  D.Adj u v ∧ ((u ∈ A ∪ D_part ∧ v ∈ C ∪ D_part) ∨ (u ∈ B ∪ C ∧ v ∈ A ∪ B))

@[simp] theorem isSpecialArc_reverse_swapAC [DecidableEq V] (D : Digraph V)
    (A B C D_part : Finset V) (u v : V) :
    IsSpecialArc D.reverse C B A D_part v u ↔ IsSpecialArc D A B C D_part u v := by
  simp only [IsSpecialArc, Digraph.reverse_adj, mem_union]
  tauto

/-- A vertex `v` is acceptable for `(U₁, U₂)` if `d^-(v, U₁) ≥ n / 100` and `d^+(v, U₂) ≥ n / 100`
(Definition 4). -/
@[expose] def IsAcceptable [Fintype V] (D : Digraph V) (U₁ U₂ : Finset V) (v : V) : Prop :=
  (Fintype.card V : ℝ) / 100 ≤ (inDegreeIn D v U₁ : ℝ) ∧
    (Fintype.card V : ℝ) / 100 ≤ (outDegreeIn D v U₂ : ℝ)

/-- A `D`-proper path of length `k` (`k + 1` vertices): an antidirected path of order at most `10`
starting and ending with forward arcs whose endpoints are `δ`-good vertices in `D_part`
(Definition 5). -/
structure IsDProperPath [Fintype V] (D : Digraph V) (δ : ℝ) (A B C D_part : Finset V)
    (k : ℕ) (P : Fin (k + 1) → V) : Prop where
  /-- The path vertices are pairwise distinct. -/
  injective : Function.Injective P
  /-- The order `k + 1` is at least `2` and at most `10`. -/
  one_le_k : 1 ≤ k
  /-- The order `k + 1` is at most `10`. -/
  order_le_ten : k + 1 ≤ 10
  /-- Even-indexed steps point forward and odd-indexed steps point backward (`P_1 → P_2` and
  `P_{d-1} → P_d`). -/
  step_adj : ∀ i : Fin k,
    if Even i.val then D.Adj (P i.castSucc) (P i.succ) else D.Adj (P i.succ) (P i.castSucc)
  /-- The last step points forward (`v_{d-1} v_d ∈ E(G)`). -/
  last_forward : D.Adj (P ⟨k - 1, by omega⟩) (P (Fin.last k))
  /-- The start vertex belongs to `D_part` and is `δ`-good. -/
  start_good : P 0 ∈ D_part ∧ IsGoodVertex D δ A B C D_part (P 0)
  /-- The end vertex belongs to `D_part` and is `δ`-good. -/
  end_good : P (Fin.last k) ∈ D_part ∧ IsGoodVertex D δ A B C D_part (P (Fin.last k))

end PartitionDefs

end Papers.arxiv_2511_11302
