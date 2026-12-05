module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Hamed-Labbafian, Mostafa Tavakoli,
   Mojgan Afkhami, Sandi Klavžar, "Packing chromatic number of unitary Cayley graphs of $\Bbb Z_n$
   and algorithmic approaches to it", arXiv:2505.06099 (v1), https://arxiv.org/abs/2505.06099v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.VertexSpan.Metric
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Packing Colorings, the Diameter-Two Formula, and Exact Benchmark Evaluations

This module formalizes under standard Lean axioms the foundational definitions, partition vs.
color-assignment equivalences, general bounds, diameter-two exact formula, complete multipartite
evaluations, and benchmark graph evaluations from `arXiv:2505.06099v1`:

1. **$i$-packings (`IsIPacking`)**: vertex subsets $S \subseteq V$ whose distinct elements lie at
   extended graph distance at least $i + 1$ (`SimpleGraph.IsDistIndepSet`), together with the
   connected finite-distance bridge, subset/index/subgraph antitonicity, isomorphism transport,
   $k$-independence cardinality bounds, and subsingleton bounds when $\mathrm{ediam}(G) \le i$.
2. **Packing $k$-colorings (`PackingPartition`, `AdmitsPackingPartition`, `IsPackingColoring`,
   `PackingColorable`)**: both the partition formulation into $k$ pairwise disjoint nonempty
   $(i + 1)$-packings and the functional color-assignment formulation $c : V \to \mathrm{Fin}\;k$,
   unused-color compression for non-surjective assignments, and finite class-splitting expansion
   (`AdmitsPackingPartition G k ↔ PackingColorable G k ∧ k ≤ Nat.card V`).
3. **Packing chromatic number (`packingChromaticNumber`)**: unconditional equality between the
   partition infimum and the color-assignment infimum, finite attainment, order characterizations,
   isomorphism invariance, monotonicity along injective graph homomorphisms and spanning subgraphs,
   and exact values on empty, singleton, edgeless, and complete graphs.
4. **General independence-number upper bound, diameter-two exact formula, and complete
   multipartite graphs**: $\chi_\rho(G) \le |V(G)| - \alpha(G) + 1$ for every finite graph $G$ with
   equality whenever $\mathrm{diam}(G) = 2$ (or $\mathrm{ediam}(G) = 2$), plus general diameter,
   independence-number, and packing-chromatic-number formulas for `completeMultipartiteGraph` and
   `completeEquipartiteGraph`.
5. **Exact benchmark evaluations**: proofs of all five exact $\chi_\rho$ values reported in the
   experimental benchmark table of `arXiv:2505.06099v1` ($C_{15}$, $C_{20}$, $P_{20}$, $S_{10}$,
   and $K_{3,5,7}$).

## Main declarations

* **$i$-packings**: `Papers.arxiv_2505_06099.IsIPacking`,
  `Papers.arxiv_2505_06099.isIPacking_iff`,
  `Papers.arxiv_2505_06099.isIPacking_iff_dist_of_connected`,
  `Papers.arxiv_2505_06099.IsIPacking.subsingleton_of_ediam_le`,
  `Papers.arxiv_2505_06099.IsIPacking.ncard_le_one_of_ediam_le`.
* **Partition & assignment colorings**: `Papers.arxiv_2505_06099.PackingPartition`,
  `Papers.arxiv_2505_06099.AdmitsPackingPartition`,
  `Papers.arxiv_2505_06099.IsPackingColoring`,
  `Papers.arxiv_2505_06099.isPackingColoring_iff_preimage`,
  `Papers.arxiv_2505_06099.PackingColorable`,
  `Papers.arxiv_2505_06099.PackingPartition.toColoring`,
  `Papers.arxiv_2505_06099.PackingPartition.ofSurjectiveColoring`,
  `Papers.arxiv_2505_06099.PackingColorable.of_not_surjective`,
  `Papers.arxiv_2505_06099.admitsPackingPartition_iff_packingColorable_and_le_natCard`.
* **Packing chromatic number**: `Papers.arxiv_2505_06099.packingChromaticNumber`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_eq_sInf_packingColorable`,
  `Papers.arxiv_2505_06099.admitsPackingPartition_packingChromaticNumber`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_congr`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_mono`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_bot`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_top`.
* **Diameter-two formula & multipartite graphs**:
  `Papers.arxiv_2505_06099.packingChromaticNumber_le_card_sub_indepNum_add_one`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_eq_card_sub_indepNum_add_one_of_diam_eq_two`,
  `Papers.arxiv_2505_06099.diam_completeEquipartiteGraph`,
  `Papers.arxiv_2505_06099.indepNum_completeEquipartiteGraph`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_completeEquipartiteGraph`.
* **Benchmark evaluations**:
  `Papers.arxiv_2505_06099.packingChromaticNumber_completeBipartiteGraph_one_left`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_star_ten`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_star_nine`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_completeMultipartiteGraph_three_five_seven`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_pathGraph_twenty`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_cycleGraph_twenty`,
  `Papers.arxiv_2505_06099.packingChromaticNumber_cycleGraph_fifteen`.

## Source correspondence

Corresponds to `pc-Cayley-algorithms-submit.tex`
(`arXiv:2505.06099v1`):

* Abstract & Section 1 (lines 86–109): $i$-packings (`IsIPacking`), packing $k$-colorings in
  partition form (`PackingPartition`, `AdmitsPackingPartition`) and assignment form
  (`IsPackingColoring`, `PackingColorable`), and the packing chromatic number $\chi_\rho(G)$
  (`packingChromaticNumber`).
* Section 2, Proposition 2.5 (`\label{diam2}`, lines 170–176) & Remark 2.3 / prime-power case
  (lines 149–184): `packingChromaticNumber_le_card_sub_indepNum_add_one`,
  `packingChromaticNumber_eq_card_sub_indepNum_add_one_of_diam_eq_two`, and complete
  multipartite/equipartite evaluations (`diam_completeEquipartiteGraph`,
  `indepNum_completeEquipartiteGraph`, `packingChromaticNumber_completeEquipartiteGraph`).
* Section 4.1, Table 1 (`\label{Tab1}`, lines 359–372): exact values $\chi_\rho(C_{15}) = 4$,
  $\chi_\rho(C_{20}) = 3$, $\chi_\rho(P_{20}) = 3$, $\chi_\rho(S_{10}) = 2$, and
  $\chi_\rho(K_{3,5,7}) = 9$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_06099

/-! ### 1. $i$-Packings (`IsIPacking`) -/

section IPacking

variable {V W : Type*}

private lemma enat_add_one_le_iff {i : ℕ} {x : ℕ∞} : (i : ℕ∞) + 1 ≤ x ↔ (i : ℕ∞) < x := by
  cases x with
  | top => simp
  | coe n => norm_cast

/-- A vertex subset $S \subseteq V$ is an *$i$-packing* in a simple graph $G$ if every two distinct
vertices $u, v \in S$ satisfy $\mathrm{edist}_G(u, v) \ge i + 1$ (equivalently, $S$ is an
$i$-distance independent set `SimpleGraph.IsDistIndepSet G i S`). -/
def IsIPacking (G : SimpleGraph V) (i : ℕ) (S : Set V) : Prop :=
  G.IsDistIndepSet i S

/-- Definitional unfolding of `IsIPacking`. -/
theorem isIPacking_def (G : SimpleGraph V) (i : ℕ) (S : Set V) :
    IsIPacking G i S = G.IsDistIndepSet i S := rfl

/-- Extended-distance characterization of an $i$-packing via $\mathrm{edist}_G(u, v) \ge i + 1$. -/
@[grind =]
theorem isIPacking_iff {G : SimpleGraph V} {i : ℕ} {S : Set V} :
    IsIPacking G i S ↔ ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → (i : ℕ∞) + 1 ≤ G.edist u v := by
  rw [isIPacking_def, SimpleGraph.isDistIndepSet_iff]
  refine ⟨fun h u hu v hv hne ↦ enat_add_one_le_iff.mpr (h hu hv hne),
    fun h u hu v hv hne ↦ enat_add_one_le_iff.mp (h hu hv hne)⟩

/-- Strict-inequality extended-distance characterization of an $i$-packing:
$\mathrm{edist}_G(u, v) > i$ for distinct $u, v \in S$. -/
theorem isIPacking_iff_lt_edist {G : SimpleGraph V} {i : ℕ} {S : Set V} :
    IsIPacking G i S ↔ ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → (i : ℕ∞) < G.edist u v :=
  G.isDistIndepSet_iff

/-- Distinct vertices in an $i$-packing lie at extended distance at least $i + 1$. -/
theorem IsIPacking.edist_ge {G : SimpleGraph V} {i : ℕ} {S : Set V} (hs : IsIPacking G i S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) : (i : ℕ∞) + 1 ≤ G.edist u v :=
  isIPacking_iff.mp hs hu hv hne

/-- Distinct vertices in an $i$-packing lie at extended distance strictly greater than $i$. -/
theorem IsIPacking.lt_edist {G : SimpleGraph V} {i : ℕ} {S : Set V} (hs : IsIPacking G i S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) : (i : ℕ∞) < G.edist u v :=
  isIPacking_iff_lt_edist.mp hs hu hv hne

/-- In a connected graph, distinct vertices of an $i$-packing satisfy
$\mathrm{dist}_G(u, v) \ge i + 1$. -/
theorem IsIPacking.dist_ge_of_connected {G : SimpleGraph V} {i : ℕ} {S : Set V}
    (hG : G.Connected) (hs : IsIPacking G i S) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) : i + 1 ≤ G.dist u v := by
  have hed : ((i + 1 : ℕ) : ℕ∞) ≤ (G.dist u v : ℕ∞) := by
    rw [(hG u v).coe_dist_eq_edist]
    simpa [Nat.cast_add] using hs.edist_ge hu hv hne
  exact Nat.cast_le.mp hed

/-- On a connected graph, $S$ is an $i$-packing if and only if $\mathrm{dist}_G(u, v) \ge i + 1$
for all distinct $u, v \in S$. -/
theorem isIPacking_iff_dist_of_connected {G : SimpleGraph V} {i : ℕ} {S : Set V}
    (hG : G.Connected) :
    IsIPacking G i S ↔ ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → i + 1 ≤ G.dist u v := by
  refine ⟨fun hs _ hu _ hv hne ↦ hs.dist_ge_of_connected hG hu hv hne, fun h ↦ ?_⟩
  rw [isIPacking_iff]
  intro u hu v hv hne
  have hcast : ((i + 1 : ℕ) : ℕ∞) ≤ (G.dist u v : ℕ∞) := Nat.cast_le.mpr (h hu hv hne)
  rwa [(hG u v).coe_dist_eq_edist, Nat.cast_add, Nat.cast_one] at hcast

/-- A $1$-packing is precisely an ordinary independent set (`SimpleGraph.IsIndepSet`). -/
@[simp, grind =]
theorem isIPacking_one_iff {G : SimpleGraph V} {S : Set V} :
    IsIPacking G 1 S ↔ G.IsIndepSet S :=
  G.isDistIndepSet_one_iff

/-- Every subset is a $0$-packing in every simple graph. -/
@[simp]
theorem isIPacking_zero (G : SimpleGraph V) (S : Set V) : IsIPacking G 0 S :=
  G.isDistIndepSet_zero S

/-- The empty set is an $i$-packing in every simple graph. -/
@[simp]
theorem isIPacking_empty (G : SimpleGraph V) (i : ℕ) : IsIPacking G i ∅ :=
  G.isDistIndepSet_empty i

/-- Every singleton vertex set is an $i$-packing in every simple graph. -/
@[simp]
theorem isIPacking_singleton (G : SimpleGraph V) (i : ℕ) (v : V) : IsIPacking G i {v} :=
  G.isDistIndepSet_singleton i v

/-- Any subset of an $i$-packing is an $i$-packing. -/
theorem IsIPacking.subset {G : SimpleGraph V} {i : ℕ} {S T : Set V} (hTS : T ⊆ S)
    (hs : IsIPacking G i S) : IsIPacking G i T :=
  SimpleGraph.IsDistIndepSet.subset hTS hs

/-- Monotonicity in the packing parameter: if $i \le j$, every $j$-packing is an $i$-packing. -/
theorem IsIPacking.anti_index {G : SimpleGraph V} {i j : ℕ} {S : Set V} (hij : i ≤ j)
    (hs : IsIPacking G j S) : IsIPacking G i S :=
  SimpleGraph.IsDistIndepSet.anti hij hs

/-- Spanning-subgraph antitonicity: if $G \le H$, every $i$-packing in $H$ is an $i$-packing
in $G$. -/
theorem IsIPacking.anti_graph {G H : SimpleGraph V} {i : ℕ} {S : Set V} (hGH : G ≤ H)
    (hs : IsIPacking H i S) : IsIPacking G i S :=
  SimpleGraph.IsDistIndepSet.anti_graph hGH hs

/-- Graph isomorphisms preserve $i$-packings under direct image. -/
theorem IsIPacking.image_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {i : ℕ}
    {S : Set V} (hs : IsIPacking G i S) : IsIPacking H i (e '' S) := by
  rw [isIPacking_iff]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
  have huv : u ≠ v := fun h ↦ hne (congrArg e h)
  rw [e.edist_eq]
  exact hs.edist_ge hu hv huv

/-- On a finite vertex type, the cardinality of any $i$-packing is at most `G.distIndepNum i`. -/
theorem IsIPacking.ncard_le_distIndepNum [Finite V] {G : SimpleGraph V} {i : ℕ} {S : Set V}
    (hs : IsIPacking G i S) : S.ncard ≤ G.distIndepNum i := by
  have := Fintype.ofFinite V
  classical
  have hfin : G.IsDistIndepSet i (S.toFinset : Set V) := by simpa [isIPacking_def] using hs
  simpa [Set.ncard_eq_toFinset_card'] using hfin.card_le_distIndepNum

/-- On a finite vertex type, for $i \ge 1$, every $i$-packing has cardinality at most
`G.indepNum`. -/
theorem IsIPacking.ncard_le_indepNum [Finite V] {G : SimpleGraph V} {i : ℕ} (hi : 1 ≤ i)
    {S : Set V} (hs : IsIPacking G i S) : S.ncard ≤ G.indepNum := by
  simpa using (hs.anti_index hi).ncard_le_distIndepNum

/-- If $\mathrm{ediam}(G) \le d$ and $d \le i$, then every $i$-packing in $G$ is a subsingleton. -/
theorem IsIPacking.subsingleton_of_ediam_le {G : SimpleGraph V} {d i : ℕ}
    (hd : G.ediam ≤ d) (hdi : d ≤ i) {S : Set V} (hs : IsIPacking G i S) : S.Subsingleton := by
  intro u hu v hv
  by_contra hne
  have hlt : (i : ℕ∞) < G.edist u v := hs.lt_edist hu hv hne
  have hle : G.edist u v ≤ (i : ℕ∞) :=
    G.edist_le_ediam.trans (hd.trans (Nat.cast_le.mpr hdi))
  exact hlt.not_ge hle

/-- If $\mathrm{ediam}(G) \le d$ and $d \le i$, then every $i$-packing in $G$ has `ncard` at most
$1$. -/
theorem IsIPacking.ncard_le_one_of_ediam_le {G : SimpleGraph V} {d i : ℕ}
    (hd : G.ediam ≤ d) (hdi : d ≤ i) {S : Set V} (hs : IsIPacking G i S) : S.ncard ≤ 1 := by
  have hsub : S.Subsingleton := hs.subsingleton_of_ediam_le hd hdi
  exact (Set.ncard_le_one hsub.finite).mpr hsub

/-- If $\mathrm{ediam}(G) \ne \top$ and $\mathrm{diam}(G) \le i$, every $i$-packing in $G$ has
`ncard` at most $1$. -/
theorem IsIPacking.ncard_le_one_of_diam_le {G : SimpleGraph V} {i : ℕ}
    (hd0 : G.ediam ≠ ⊤) (hdi : G.diam ≤ i) {S : Set V} (hs : IsIPacking G i S) : S.ncard ≤ 1 :=
  hs.ncard_le_one_of_ediam_le (G.natCast_diam_eq_ediam_iff.mpr hd0).symm.le hdi

end IPacking

/-! ### 2. Packing $k$-Colorings: Partition and Assignment Views -/

section PackingColorings

variable {V W : Type*}

/-- A packing $k$-coloring of a simple graph $G$ in partition form: a partition of $V$ into $k$
pairwise disjoint nonempty color classes `parts i` ($i \in \mathrm{Fin}\;k$) such that `parts i`
is an $(i + 1)$-packing in $G$. -/
@[ext]
structure PackingPartition (G : SimpleGraph V) (k : ℕ) where
  /-- The $k$ color classes $V_1, \dots, V_k$, indexed by `Fin k`. -/
  parts : Fin k → Set V
  /-- Every color class is nonempty. -/
  nonempty : ∀ i : Fin k, (parts i).Nonempty
  /-- Distinct color classes are disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (parts i) (parts j)
  /-- The color classes cover the entire vertex set. -/
  iUnion_eq_univ : (⋃ i : Fin k, parts i) = Set.univ
  /-- The $i$-th class (`0`-indexed) is an $(i + 1)$-packing in $G$. -/
  isIPacking : ∀ i : Fin k, IsIPacking G (i.val + 1) (parts i)

/-- Existence of a packing $k$-coloring in partition form (`Nonempty (PackingPartition G k)`). -/
def AdmitsPackingPartition (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty (PackingPartition G k)

/-- Definitional unfolding of `AdmitsPackingPartition`. -/
theorem admitsPackingPartition_def (G : SimpleGraph V) (k : ℕ) :
    AdmitsPackingPartition G k = Nonempty (PackingPartition G k) := rfl

/-- Functional color-assignment formulation of a packing $k$-coloring: distinct monochromatic
vertices $u \ne v$ of color $c(u) = c(v)$ lie at extended distance strictly greater than
$c(u) + 1$. -/
def IsPackingColoring (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → c u = c v → ((c u : ℕ) : ℕ∞) + 1 < G.edist u v

/-- Definitional unfolding of `IsPackingColoring`. -/
theorem isPackingColoring_def (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    IsPackingColoring G c =
      (∀ ⦃u v : V⦄, u ≠ v → c u = c v → ((c u : ℕ) : ℕ∞) + 1 < G.edist u v) := rfl

/-- Preimage characterization of `IsPackingColoring`: a map $c : V \to \mathrm{Fin}\;k$ is a
packing coloring if and only if each color fiber $c^{-1}(\{i\})$ is an $(i + 1)$-packing in $G$. -/
@[simp, grind =]
theorem isPackingColoring_iff_preimage {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} :
    IsPackingColoring G c ↔ ∀ i : Fin k, IsIPacking G (i.val + 1) (c ⁻¹' {i}) := by
  refine ⟨fun hc i ↦ ?_, fun h u v hne hcol ↦ ?_⟩
  · rw [isIPacking_iff_lt_edist]
    intro u hu v hv hne
    have hcu : c u = i := hu
    have hcol : c u = c v := hu.trans hv.symm
    have hlt := hc hne hcol
    rw [hcu] at hlt
    simpa [Nat.cast_add] using hlt
  · have hi := (h (c u)).lt_edist (Set.mem_singleton (c u)) (hcol.symm ▸ Set.mem_singleton (c u))
      hne
    simpa [Nat.cast_add] using hi

/-- On a connected graph, $c : V \to \mathrm{Fin}\;k$ is a packing coloring if and only if
$\mathrm{dist}_G(u, v) > c(u) + 1$ for all distinct $u, v$ with $c(u) = c(v)$. -/
theorem isPackingColoring_iff_dist_of_connected {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (hG : G.Connected) :
    IsPackingColoring G c ↔ ∀ ⦃u v : V⦄, u ≠ v → c u = c v → (c u).val + 1 < G.dist u v := by
  rw [isPackingColoring_def]
  refine ⟨fun hc u v hne hcol ↦ ?_, fun hc u v hne hcol ↦ ?_⟩
  · have hlt := hc hne hcol
    rw [← (hG u v).coe_dist_eq_edist] at hlt
    exact_mod_cast hlt
  · rw [← (hG u v).coe_dist_eq_edist]
    exact_mod_cast hc hne hcol

/-- Existence of a functional packing $k$-coloring $c : V \to \mathrm{Fin}\;k$ (without requiring
surjectivity). -/
def PackingColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsPackingColoring G c

/-- Definitional unfolding of `PackingColorable`. -/
theorem packingColorable_def (G : SimpleGraph V) (k : ℕ) :
    PackingColorable G k = ∃ c : V → Fin k, IsPackingColoring G c := rfl

/-- Extending the color codomain via `Fin.castLE` preserves `IsPackingColoring`. -/
theorem IsPackingColoring.castLE {G : SimpleGraph V} {k l : ℕ} (hkl : k ≤ l) {c : V → Fin k}
    (hc : IsPackingColoring G c) : IsPackingColoring G (Fin.castLE hkl ∘ c) := by
  intro u v hne hcol
  have hcu : c u = c v := (Fin.castLE_injective hkl) hcol
  simpa using hc hne hcu

/-- Monotonicity of `PackingColorable` in the number of available colors. -/
theorem PackingColorable.mono {G : SimpleGraph V} {k l : ℕ} (hkl : k ≤ l)
    (h : PackingColorable G k) : PackingColorable G l := by
  obtain ⟨c, hc⟩ := h
  exact ⟨Fin.castLE hkl ∘ c, hc.castLE hkl⟩

/-- Pulling back a packing coloring along an injective graph homomorphism preserves the packing
distance condition. -/
theorem IsPackingColoring.comp_hom_injective {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {k : ℕ} {c : W → Fin k}
    (hc : IsPackingColoring H c) : IsPackingColoring G (c ∘ f) := by
  intro u v hne hcol
  exact (hc (hf.ne hne) hcol).trans_le (f.edist_le u v)

/-- Every packing coloring is a proper vertex coloring: adjacent vertices receive distinct
colors. -/
theorem IsPackingColoring.ne_of_adj {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (hc : IsPackingColoring G c) {u v : V} (hadj : G.Adj u v) : c u ≠ c v := by
  intro hcol
  have hlt := hc hadj.ne hcol
  rw [G.edist_eq_one_iff_adj.mpr hadj] at hlt
  exact hlt.not_ge le_add_self

/-- Every vertex belongs to a unique part of a `PackingPartition`. -/
theorem PackingPartition.existsUnique_mem {G : SimpleGraph V} {k : ℕ}
    (P : PackingPartition G k) (v : V) : ∃! i : Fin k, v ∈ P.parts i := by
  have hv : v ∈ ⋃ i : Fin k, P.parts i := P.iUnion_eq_univ.symm ▸ Set.mem_univ v
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
  refine ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ ?_⟩
  exact Set.disjoint_left.mp (P.pairwiseDisjoint hji) hj hi

/-- On a nonempty vertex set, any `PackingPartition` has at least one color class. -/
theorem PackingPartition.pos_of_nonempty [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (P : PackingPartition G k) : 0 < k := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨i, -⟩ := (P.existsUnique_mem v).exists
  exact i.pos

/-- A `0`-part `PackingPartition` forces the vertex type to be empty. -/
theorem PackingPartition.isEmpty_of_zero {G : SimpleGraph V} (P : PackingPartition G 0) :
    IsEmpty V :=
  ⟨fun v ↦ by
    obtain ⟨i, -⟩ := (P.existsUnique_mem v).exists
    exact i.elim0⟩

/-- On a finite vertex set, the number of parts in a `PackingPartition` is at most `Nat.card V`. -/
theorem PackingPartition.le_natCard [Finite V] {G : SimpleGraph V} {k : ℕ}
    (P : PackingPartition G k) : k ≤ Nat.card V := by
  let f : Fin k → V := fun i ↦ (P.nonempty i).some
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hmem_i : f i ∈ P.parts i := (P.nonempty i).some_mem
    have hmem_j : f i ∈ P.parts j := by
      rw [hij]
      exact (P.nonempty j).some_mem
    exact Set.disjoint_left.mp (P.pairwiseDisjoint hne) hmem_i hmem_j
  simpa using Nat.card_le_card_of_injective f hf

/-- On a finite vertex set, the cardinalities of the parts of a `PackingPartition` sum to
`Nat.card V`. -/
theorem PackingPartition.sum_ncard_parts [Finite V] {G : SimpleGraph V} {k : ℕ}
    (P : PackingPartition G k) : (∑ i : Fin k, (P.parts i).ncard) = Nat.card V := by
  have := Fintype.ofFinite V
  classical
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i ↦ (P.parts i).toFinset) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_toFinset]
    exact P.pairwiseDisjoint hij
  have huniv : (Finset.univ : Finset (Fin k)).biUnion (fun i ↦ (P.parts i).toFinset) =
      Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, Set.mem_toFinset, true_and, iff_true]
    exact (P.existsUnique_mem v).exists
  calc
    (∑ i : Fin k, (P.parts i).ncard)
      = ∑ i : Fin k, (P.parts i).toFinset.card := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Set.ncard_eq_toFinset_card']
    _ = ((Finset.univ : Finset (Fin k)).biUnion (fun i ↦ (P.parts i).toFinset)).card :=
          (Finset.card_biUnion hdisj).symm
    _ = Fintype.card V := by rw [huniv, Finset.card_univ]
    _ = Nat.card V := Nat.card_eq_fintype_card.symm

/-- The color assignment `V → Fin k` induced by a `PackingPartition`. -/
noncomputable def PackingPartition.toColoring {G : SimpleGraph V} {k : ℕ}
    (P : PackingPartition G k) (v : V) : Fin k :=
  (P.existsUnique_mem v).exists.choose

/-- Every vertex belongs to the part indexed by `P.toColoring v`. -/
theorem PackingPartition.mem_parts_toColoring {G : SimpleGraph V} {k : ℕ}
    (P : PackingPartition G k) (v : V) : v ∈ P.parts (P.toColoring v) :=
  (P.existsUnique_mem v).exists.choose_spec

/-- `P.toColoring v = i` if and only if `v ∈ P.parts i`. -/
@[simp]
theorem PackingPartition.toColoring_mem_iff {G : SimpleGraph V} {k : ℕ}
    (P : PackingPartition G k) {v : V} {i : Fin k} :
    P.toColoring v = i ↔ v ∈ P.parts i := by
  refine ⟨fun h ↦ h ▸ P.mem_parts_toColoring v, fun h ↦ ?_⟩
  exact (P.existsUnique_mem v).unique (P.mem_parts_toColoring v) h

/-- The color assignment of a `PackingPartition` is surjective. -/
theorem PackingPartition.toColoring_surjective {G : SimpleGraph V} {k : ℕ}
    (P : PackingPartition G k) : Function.Surjective P.toColoring := by
  intro i
  obtain ⟨v, hv⟩ := P.nonempty i
  exact ⟨v, P.toColoring_mem_iff.mpr hv⟩

/-- The color assignment of a `PackingPartition` satisfies `IsPackingColoring`. -/
theorem PackingPartition.isPackingColoring_toColoring {G : SimpleGraph V} {k : ℕ}
    (P : PackingPartition G k) : IsPackingColoring G P.toColoring := by
  rw [isPackingColoring_iff_preimage]
  intro i
  have hpre : P.toColoring ⁻¹' {i} = P.parts i := by
    ext v
    simp
  rw [hpre]
  exact P.isIPacking i

/-- Every `AdmitsPackingPartition G k` witness yields `PackingColorable G k`. -/
theorem AdmitsPackingPartition.packingColorable {G : SimpleGraph V} {k : ℕ}
    (h : AdmitsPackingPartition G k) : PackingColorable G k := by
  obtain ⟨P⟩ := h
  exact ⟨P.toColoring, P.isPackingColoring_toColoring⟩

/-- Construct a `PackingPartition` from a surjective packing color assignment. -/
def PackingPartition.ofSurjectiveColoring {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (hc : IsPackingColoring G c) (hsurj : Function.Surjective c) : PackingPartition G k where
  parts i := c ⁻¹' {i}
  nonempty i := by
    obtain ⟨v, hv⟩ := hsurj i
    exact ⟨v, hv⟩
  pairwiseDisjoint i j hij := by
    exact Set.disjoint_left.mpr fun v hvi hvj ↦ hij (hvi.symm.trans hvj)
  iUnion_eq_univ := by
    ext v
    simp
  isIPacking i := by
    exact (isPackingColoring_iff_preimage.mp hc) i

/-- Transport a `PackingPartition` along a graph isomorphism `e : G ≃g H`. -/
def PackingPartition.mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (P : PackingPartition G k) : PackingPartition H k where
  parts i := e '' P.parts i
  nonempty i := by
    exact (P.nonempty i).image e
  pairwiseDisjoint i j hij := by
    exact Set.disjoint_image_of_injective e.injective (P.pairwiseDisjoint hij)
  iUnion_eq_univ := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := (P.existsUnique_mem (e.symm w)).exists
    exact ⟨i, e.symm w, hi, e.apply_symm_apply w⟩
  isIPacking i := by
    exact (P.isIPacking i).image_iso e

private def shiftDownFin {k : ℕ} (i₀ j : Fin (k + 1)) (hj : j ≠ i₀) : Fin k :=
  if hlt : j.val < i₀.val then
    ⟨j.val, by omega⟩
  else
    ⟨j.val - 1, by
      have hne : j.val ≠ i₀.val := Fin.val_ne_of_ne hj
      omega⟩

private lemma shiftDownFin_val {k : ℕ} (i₀ j : Fin (k + 1)) (hj : j ≠ i₀) :
    (shiftDownFin i₀ j hj).val = if j.val < i₀.val then j.val else j.val - 1 := by
  unfold shiftDownFin
  split_ifs <;> rfl

private lemma shiftDownFin_val_le {k : ℕ} (i₀ j : Fin (k + 1)) (hj : j ≠ i₀) :
    (shiftDownFin i₀ j hj).val ≤ j.val := by
  rw [shiftDownFin_val]
  split_ifs <;> omega

private lemma shiftDownFin_injective {k : ℕ} (i₀ j₁ j₂ : Fin (k + 1))
    (hj₁ : j₁ ≠ i₀) (hj₂ : j₂ ≠ i₀)
    (heq : shiftDownFin i₀ j₁ hj₁ = shiftDownFin i₀ j₂ hj₂) : j₁ = j₂ := by
  have hval : (shiftDownFin i₀ j₁ hj₁).val = (shiftDownFin i₀ j₂ hj₂).val :=
    congrArg Fin.val heq
  rw [shiftDownFin_val, shiftDownFin_val] at hval
  have hne₁ : j₁.val ≠ i₀.val := Fin.val_ne_of_ne hj₁
  have hne₂ : j₂.val ≠ i₀.val := Fin.val_ne_of_ne hj₂
  ext
  split_ifs at hval <;> omega

/-- Unused-color compression: any non-surjective packing $(k + 1)$-coloring compresses to a
packing $k$-coloring by deleting an unused color and shifting larger colors down by $1$. -/
theorem PackingColorable.of_not_surjective {G : SimpleGraph V} {k : ℕ} {c : V → Fin (k + 1)}
    (hc : IsPackingColoring G c) (hnsurj : ¬ Function.Surjective c) : PackingColorable G k := by
  unfold Function.Surjective at hnsurj
  push Not at hnsurj
  obtain ⟨i₀, hi₀⟩ := hnsurj
  refine ⟨fun v ↦ shiftDownFin i₀ (c v) (hi₀ v), fun u v hne hcol ↦ ?_⟩
  have hcuv : c u = c v := shiftDownFin_injective i₀ (c u) (c v) (hi₀ u) (hi₀ v) hcol
  have hle : ((shiftDownFin i₀ (c u) (hi₀ u) : ℕ) : ℕ∞) + 1 ≤ ((c u : ℕ) : ℕ∞) + 1 :=
    add_le_add_left (Nat.cast_le.mpr (shiftDownFin_val_le i₀ (c u) (hi₀ u))) 1
  exact hle.trans_lt (hc hne hcuv)

/-- Every functional packing $k$-coloring compresses to a `PackingPartition` with at most $k$
nonempty classes. -/
theorem PackingColorable.exists_admitsPackingPartition_le {G : SimpleGraph V} {k : ℕ}
    (h : PackingColorable G k) : ∃ m ≤ k, AdmitsPackingPartition G m := by
  induction k with
  | zero =>
    obtain ⟨c, -⟩ := h
    refine ⟨0, le_rfl, ⟨{
      parts := Fin.elim0
      nonempty := fun i ↦ i.elim0
      pairwiseDisjoint := fun i ↦ i.elim0
      iUnion_eq_univ := by
        ext v
        exact (c v).elim0
      isIPacking := fun i ↦ i.elim0 }⟩⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := h
    by_cases hsurj : Function.Surjective c
    · exact ⟨k + 1, le_rfl, ⟨PackingPartition.ofSurjectiveColoring hc hsurj⟩⟩
    · obtain ⟨m, hm, hadm⟩ := ih (PackingColorable.of_not_surjective hc hsurj)
      exact ⟨m, hm.trans (Nat.le_succ k), hadm⟩

/-- Class-splitting step: on a finite vertex set, if $m < \mathrm{Nat.card}\;V$, any
`PackingPartition G m` can be split into a `PackingPartition G (m + 1)` by isolating one vertex
from a multi-element class as a singleton $(m + 1)$-packing. -/
theorem AdmitsPackingPartition.succ_of_lt_natCard [Finite V] {G : SimpleGraph V} {m : ℕ}
    (hm : m < Nat.card V) (h : AdmitsPackingPartition G m) : AdmitsPackingPartition G (m + 1) := by
  obtain ⟨P⟩ := h
  have hex : ∃ i₀ : Fin m, 1 < (P.parts i₀).ncard := by
    by_contra! hall
    have hsum : Nat.card V ≤ m := by
      calc
        Nat.card V = ∑ i : Fin m, (P.parts i).ncard := P.sum_ncard_parts.symm
        _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ hall i
        _ = m := by simp
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨u₀, hu₀, v₀, hv₀, huv⟩ := (Set.one_lt_ncard_iff_nontrivial_and_finite.mp hi₀).1
  classical
  let parts' : Fin (m + 1) → Set V := fun a ↦
    if ha : a.val < m then P.parts ⟨a.val, ha⟩ \ {v₀} else {v₀}
  refine ⟨{
    parts := parts'
    nonempty := by
      intro a
      dsimp [parts']
      split_ifs with ha
      · by_cases hi : (⟨a.val, ha⟩ : Fin m) = i₀
        · rw [hi]
          exact ⟨u₀, hu₀, huv⟩
        · obtain ⟨w, hw⟩ := P.nonempty ⟨a.val, ha⟩
          refine ⟨w, hw, fun hwv ↦ ?_⟩
          rw [Set.mem_singleton_iff] at hwv
          subst hwv
          exact Set.disjoint_left.mp (P.pairwiseDisjoint hi) hw hv₀
      · exact Set.singleton_nonempty v₀
    pairwiseDisjoint := by
      intro a b hab
      refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
      dsimp [parts'] at hxa hxb
      split_ifs at hxa hxb with ha hb hb
      · have hij : (⟨a.val, ha⟩ : Fin m) ≠ ⟨b.val, hb⟩ :=
          fun h ↦ hab (Fin.ext (Fin.mk.inj h))
        exact Set.disjoint_left.mp (P.pairwiseDisjoint hij) hxa.1 hxb.1
      · exact hxa.2 hxb
      · exact hxb.2 hxa
      · have heq : a = b := by ext; omega
        exact hab heq
    iUnion_eq_univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x = v₀
      · exact ⟨Fin.last m, by simp [parts', hx]⟩
      · obtain ⟨i, hi⟩ := (P.existsUnique_mem x).exists
        exact ⟨i.castSucc, by simp [parts', Fin.val_castSucc, i.isLt, hi, hx]⟩
    isIPacking := by
      intro a
      dsimp [parts']
      split_ifs with ha
      · exact (P.isIPacking ⟨a.val, ha⟩).subset Set.sdiff_subset
      · exact isIPacking_singleton G (a.val + 1) v₀ }⟩

/-- Finite equivalence between the partition and color-assignment formulations: a finite graph $G$
admits a packing $k$-partition if and only if $G$ is packing $k$-colorable and
$k \le \mathrm{Nat.card}\;V$. -/
theorem admitsPackingPartition_iff_packingColorable_and_le_natCard [Finite V]
    {G : SimpleGraph V} {k : ℕ} :
    AdmitsPackingPartition G k ↔ PackingColorable G k ∧ k ≤ Nat.card V := by
  refine ⟨fun h ↦ ⟨h.packingColorable, h.elim fun P ↦ P.le_natCard⟩, fun ⟨hcol, hk⟩ ↦ ?_⟩
  obtain ⟨m, hmk, hadm⟩ := hcol.exists_admitsPackingPartition_le
  have hstep : ∀ n : ℕ, m ≤ n → n ≤ Nat.card V → AdmitsPackingPartition G n := by
    intro n
    induction n with
    | zero =>
      intro hm0 _
      have hm_eq : m = 0 := Nat.eq_zero_of_le_zero hm0
      exact hm_eq ▸ hadm
    | succ n ih =>
      intro hmn hnc
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact hadm
      · exact (ih (Nat.le_of_lt_succ hlt) (by omega)).succ_of_lt_natCard (by omega)
  exact hstep k hmk hk

/-- `Fintype.card` version of `admitsPackingPartition_iff_packingColorable_and_le_natCard`. -/
theorem admitsPackingPartition_iff_packingColorable_and_le_card [Fintype V]
    {G : SimpleGraph V} {k : ℕ} :
    AdmitsPackingPartition G k ↔ PackingColorable G k ∧ k ≤ Fintype.card V := by
  rw [admitsPackingPartition_iff_packingColorable_and_le_natCard, Nat.card_eq_fintype_card]

end PackingColorings

/-! ### 3. Packing Chromatic Number (`packingChromaticNumber`) -/

section PackingChromaticNumber

variable {V W : Type*}

/-- The packing chromatic number $\chi_\rho(G)$ of a simple graph $G$, defined as the least $k$
such that $G$ admits a packing $k$-coloring in partition form (`AdmitsPackingPartition G k`), with
Mathlib's `sInf ∅ = 0` convention when no finite packing coloring exists. -/
noncomputable def packingChromaticNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | AdmitsPackingPartition G k}

/-- Definitional unfolding of `packingChromaticNumber`. -/
theorem packingChromaticNumber_def (G : SimpleGraph V) :
    packingChromaticNumber G = sInf {k : ℕ | AdmitsPackingPartition G k} := rfl

/-- Unconditional coincidence of the partition infimum and the functional color-assignment infimum,
valid for arbitrary (finite or infinite) graphs without finiteness assumptions. -/
theorem packingChromaticNumber_eq_sInf_packingColorable (G : SimpleGraph V) :
    packingChromaticNumber G = sInf {k : ℕ | PackingColorable G k} := by
  rw [packingChromaticNumber_def]
  let A : Set ℕ := {k : ℕ | AdmitsPackingPartition G k}
  let B : Set ℕ := {k : ℕ | PackingColorable G k}
  have hAB : A ⊆ B := fun _ hk ↦ hk.packingColorable
  by_cases hB : B.Nonempty
  · have hk₀ : sInf B ∈ B := Nat.sInf_mem hB
    obtain ⟨m, hm, hadm⟩ := hk₀.exists_admitsPackingPartition_le
    have hA : A.Nonempty := ⟨m, hadm⟩
    exact le_antisymm ((Nat.sInf_le hadm).trans hm) (Nat.sInf_le (hAB (Nat.sInf_mem hA)))
  · rw [Set.not_nonempty_iff_eq_empty] at hB
    have hA : A = ∅ := Set.eq_empty_of_subset hAB hB
    simp [A, B, hA, hB]

/-- Every finite graph admits a singleton-class packing partition into `Nat.card V` classes. -/
theorem admitsPackingPartition_natCard [Finite V] (G : SimpleGraph V) :
    AdmitsPackingPartition G (Nat.card V) := by
  have := Fintype.ofFinite V
  let e : V ≃ Fin (Nat.card V) := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  refine ⟨{
    parts := fun i ↦ {e.symm i}
    nonempty := fun i ↦ Set.singleton_nonempty (e.symm i)
    pairwiseDisjoint := fun i j hij ↦ by
      simp [e.symm.injective.ne hij]
    iUnion_eq_univ := by
      ext v
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact ⟨e v, (e.symm_apply_apply v).symm⟩
    isIPacking := fun i ↦ isIPacking_singleton G (i.val + 1) (e.symm i) }⟩

/-- Every finite graph attains its packing chromatic number with a `PackingPartition`. -/
theorem admitsPackingPartition_packingChromaticNumber [Finite V] (G : SimpleGraph V) :
    AdmitsPackingPartition G (packingChromaticNumber G) :=
  Nat.sInf_mem (s := {k : ℕ | AdmitsPackingPartition G k})
    ⟨Nat.card V, admitsPackingPartition_natCard G⟩

/-- Every finite graph admits a functional packing coloring with `packingChromaticNumber G`
colors. -/
theorem packingColorable_packingChromaticNumber [Finite V] (G : SimpleGraph V) :
    PackingColorable G (packingChromaticNumber G) :=
  (admitsPackingPartition_packingChromaticNumber G).packingColorable

/-- Any `AdmitsPackingPartition G k` witness gives `packingChromaticNumber G ≤ k`. -/
theorem packingChromaticNumber_le_of_admitsPackingPartition {G : SimpleGraph V} {k : ℕ}
    (h : AdmitsPackingPartition G k) : packingChromaticNumber G ≤ k :=
  Nat.sInf_le h

/-- Any `PackingColorable G k` witness gives the upper bound `packingChromaticNumber G ≤ k`. -/
theorem packingChromaticNumber_le_of_packingColorable {G : SimpleGraph V} {k : ℕ}
    (h : PackingColorable G k) : packingChromaticNumber G ≤ k := by
  rw [packingChromaticNumber_eq_sInf_packingColorable]
  exact Nat.sInf_le h

/-- On a finite vertex type, $\chi_\rho(G) \le k$ if and only if $G$ is packing $k$-colorable. -/
theorem packingChromaticNumber_le_iff_packingColorable [Finite V] {G : SimpleGraph V} {k : ℕ} :
    packingChromaticNumber G ≤ k ↔ PackingColorable G k :=
  ⟨fun h ↦ (packingColorable_packingChromaticNumber G).mono h,
    packingChromaticNumber_le_of_packingColorable⟩

/-- On a finite vertex type, $k < \chi_\rho(G)$ if and only if $G$ is not packing $k$-colorable. -/
theorem lt_packingChromaticNumber_iff_not_packingColorable [Finite V] {G : SimpleGraph V}
    {k : ℕ} : k < packingChromaticNumber G ↔ ¬ PackingColorable G k := by
  rw [← not_le, packingChromaticNumber_le_iff_packingColorable]

/-- For every finite graph $G$, $\chi_\rho(G) \le \mathrm{Nat.card}\;V$. -/
theorem packingChromaticNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    packingChromaticNumber G ≤ Nat.card V :=
  packingChromaticNumber_le_of_admitsPackingPartition (admitsPackingPartition_natCard G)

/-- For every finite graph $G$, $\chi_\rho(G) \le |V|$. -/
theorem packingChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    packingChromaticNumber G ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact packingChromaticNumber_le_natCard G

/-- Every nonempty finite graph has positive packing chromatic number. -/
theorem packingChromaticNumber_pos [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < packingChromaticNumber G := by
  obtain ⟨P⟩ := admitsPackingPartition_packingChromaticNumber G
  exact P.pos_of_nonempty

/-- On an empty vertex type, the packing chromatic number is $0$. -/
@[simp]
theorem packingChromaticNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    packingChromaticNumber G = 0 := by
  simpa using packingChromaticNumber_le_natCard G

/-- On a one-vertex graph, the packing chromatic number is $1$. -/
@[simp]
theorem packingChromaticNumber_of_unique [Unique V] (G : SimpleGraph V) :
    packingChromaticNumber G = 1 :=
  le_antisymm ((packingChromaticNumber_le_natCard G).trans_eq Nat.card_unique)
    (packingChromaticNumber_pos G)

/-- Isomorphic graphs have identical packing chromatic numbers. -/
theorem packingChromaticNumber_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    packingChromaticNumber G = packingChromaticNumber H := by
  rw [packingChromaticNumber_def, packingChromaticNumber_def]
  congr 1
  ext k
  exact ⟨fun ⟨P⟩ ↦ ⟨P.mapIso e⟩, fun ⟨Q⟩ ↦ ⟨Q.mapIso e.symm⟩⟩

/-- Monotonicity of `packingChromaticNumber` along any injective graph homomorphism into a finite
graph. -/
theorem packingChromaticNumber_le_of_hom_injective [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) :
    packingChromaticNumber G ≤ packingChromaticNumber H := by
  obtain ⟨c, hc⟩ := packingColorable_packingChromaticNumber H
  exact packingChromaticNumber_le_of_packingColorable ⟨c ∘ f, hc.comp_hom_injective f hf⟩

/-- Monotonicity of `packingChromaticNumber` along graph embeddings into a finite graph. -/
theorem packingChromaticNumber_le_of_embedding [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) :
    packingChromaticNumber G ≤ packingChromaticNumber H :=
  packingChromaticNumber_le_of_hom_injective f.toHom f.injective

/-- Spanning-subgraph monotonicity: if $G \le H$ on a finite vertex type, then
$\chi_\rho(G) \le \chi_\rho(H)$. -/
theorem packingChromaticNumber_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    packingChromaticNumber G ≤ packingChromaticNumber H :=
  packingChromaticNumber_le_of_hom_injective (SimpleGraph.Hom.ofLE h) Function.injective_id

/-- On a nonempty finite vertex set, the edgeless graph $\bot$ has packing chromatic number $1$. -/
@[simp]
theorem packingChromaticNumber_bot [Finite V] [Nonempty V] :
    packingChromaticNumber (⊥ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (packingChromaticNumber_pos (⊥ : SimpleGraph V))
  refine packingChromaticNumber_le_of_packingColorable ⟨fun _ ↦ 0, ?_⟩
  intro u v hne _
  rw [SimpleGraph.edist_bot_of_ne hne]
  exact ENat.natCast_lt_top 1

/-- On any finite vertex type, the complete graph $\top$ has packing chromatic number
`Nat.card V`. -/
theorem packingChromaticNumber_top_natCard [Finite V] :
    packingChromaticNumber (⊤ : SimpleGraph V) = Nat.card V := by
  refine le_antisymm (packingChromaticNumber_le_natCard (⊤ : SimpleGraph V)) ?_
  obtain ⟨P⟩ := admitsPackingPartition_packingChromaticNumber (⊤ : SimpleGraph V)
  calc
    Nat.card V = ∑ i : Fin (packingChromaticNumber (⊤ : SimpleGraph V)), (P.parts i).ncard :=
      P.sum_ncard_parts.symm
    _ ≤ ∑ _i : Fin (packingChromaticNumber (⊤ : SimpleGraph V)), 1 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsub : (P.parts i).Subsingleton :=
        (SimpleGraph.isDistIndepSet_top_iff (Nat.succ_pos i.val)).mp (P.isIPacking i)
      exact (Set.ncard_le_one hsub.finite).mpr hsub
    _ = packingChromaticNumber (⊤ : SimpleGraph V) := by simp

/-- On any `Fintype` vertex set, the complete graph $\top$ has packing chromatic number $|V|$. -/
@[simp]
theorem packingChromaticNumber_top [Fintype V] :
    packingChromaticNumber (⊤ : SimpleGraph V) = Fintype.card V :=
  (packingChromaticNumber_top_natCard (V := V)).trans Nat.card_eq_fintype_card

end PackingChromaticNumber

/-! ### 4. General Independence Bound, Diameter-Two Formula, and Multipartite Graphs
(Proposition 2.5) -/

section DiameterTwoAndMultipartite

variable {V : Type*}

/-- For every finite simple graph $G$, $\chi_\rho(G) \le \mathrm{Nat.card}\;V - \alpha(G) + 1$. -/
theorem packingChromaticNumber_le_natCard_sub_indepNum_add_one [Finite V] (G : SimpleGraph V) :
    packingChromaticNumber G ≤ Nat.card V - G.indepNum + 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have := Fintype.ofFinite V
    classical
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    let T : Finset V := sᶜ
    have hcardT : Fintype.card T = Nat.card V - G.indepNum := by
      rw [Fintype.card_coe, Finset.card_compl, hs.card_eq, Nat.card_eq_fintype_card]
    let e : T ≃ Fin (Nat.card V - G.indepNum) := Fintype.equivFinOfCardEq hcardT
    let c : V → Fin (Nat.card V - G.indepNum + 1) := fun v ↦
      if hv : v ∈ s then 0 else (e ⟨v, Finset.mem_compl.mpr hv⟩).succ
    refine packingChromaticNumber_le_of_packingColorable ⟨c, ?_⟩
    intro u v hne hcol
    dsimp [c] at hcol ⊢
    split_ifs at hcol with hu hv hv
    · simp only [hu, ↓reduceDIte, Fin.val_zero, CharP.cast_eq_zero, zero_add]
      have hnadj : ¬ G.Adj u v :=
        hs.isIndepSet (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hne
      by_contra! hle
      rcases G.edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
      · exact hnadj hadj
      · exact hne rfl
    · exact False.elim ((Fin.succ_ne_zero _) hcol.symm)
    · exact False.elim ((Fin.succ_ne_zero _) hcol)
    · have hinj : (⟨u, Finset.mem_compl.mpr hu⟩ : T) = ⟨v, Finset.mem_compl.mpr hv⟩ :=
        e.injective (Fin.succ_injective _ hcol)
      exact False.elim (hne (congrArg Subtype.val hinj))

/-- For every finite simple graph $G$, $\chi_\rho(G) \le |V| - \alpha(G) + 1$. -/
theorem packingChromaticNumber_le_card_sub_indepNum_add_one [Fintype V] (G : SimpleGraph V) :
    packingChromaticNumber G ≤ Fintype.card V - G.indepNum + 1 := by
  rw [← Nat.card_eq_fintype_card]
  exact packingChromaticNumber_le_natCard_sub_indepNum_add_one G

/-- On a nonempty finite graph of extended diameter at most $2$,
$\chi_\rho(G) = \mathrm{Nat.card}\;V - \alpha(G) + 1$. -/
theorem packingChromaticNumber_eq_natCard_sub_indepNum_add_one_of_ediam_le_two
    [Finite V] [Nonempty V] (G : SimpleGraph V) (hd : G.ediam ≤ 2) :
    packingChromaticNumber G = Nat.card V - G.indepNum + 1 := by
  refine le_antisymm (packingChromaticNumber_le_natCard_sub_indepNum_add_one G) ?_
  have hpos : 0 < packingChromaticNumber G := packingChromaticNumber_pos G
  obtain ⟨m, hm⟩ : ∃ m, packingChromaticNumber G = m + 1 :=
    ⟨packingChromaticNumber G - 1, by omega⟩
  obtain ⟨P⟩ := hm ▸ admitsPackingPartition_packingChromaticNumber G
  have h0 : (P.parts 0).ncard ≤ G.indepNum :=
    (P.isIPacking 0).ncard_le_indepNum (Nat.succ_pos _)
  have hsucc : ∀ j : Fin m, (P.parts j.succ).ncard ≤ 1 := fun j ↦
    (P.isIPacking j.succ).ncard_le_one_of_ediam_le (d := 2) hd (by simp)
  have hsum : Nat.card V ≤ G.indepNum + m := by
    calc
      Nat.card V = ∑ i : Fin (m + 1), (P.parts i).ncard := P.sum_ncard_parts.symm
      _ = (P.parts 0).ncard + ∑ j : Fin m, (P.parts j.succ).ncard := Fin.sum_univ_succ _
      _ ≤ G.indepNum + ∑ _j : Fin m, 1 :=
        add_le_add h0 (Finset.sum_le_sum fun j _ ↦ hsucc j)
      _ = G.indepNum + m := by simp
  omega

/-- If $\mathrm{ediam}(G) = 2$ on a finite vertex set, then
$\chi_\rho(G) = |V| - \alpha(G) + 1$. -/
theorem packingChromaticNumber_eq_card_sub_indepNum_add_one_of_ediam_eq_two
    [Fintype V] (G : SimpleGraph V) (hd : G.ediam = 2) :
    packingChromaticNumber G = Fintype.card V - G.indepNum + 1 := by
  have : Nontrivial V := G.nontrivial_of_ediam_ne_zero (by rw [hd]; decide)
  rw [← Nat.card_eq_fintype_card]
  exact packingChromaticNumber_eq_natCard_sub_indepNum_add_one_of_ediam_le_two G hd.le

/-- If $\mathrm{diam}(G) = 2$ on a finite vertex set, then
$\chi_\rho(G) = |V| - \alpha(G) + 1$. -/
theorem packingChromaticNumber_eq_card_sub_indepNum_add_one_of_diam_eq_two
    [Fintype V] (G : SimpleGraph V) (hd : G.diam = 2) :
    packingChromaticNumber G = Fintype.card V - G.indepNum + 1 := by
  have hne : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
  have hed : G.ediam = 2 := by
    rw [← G.natCast_diam_eq_ediam_iff.mpr hne, hd]
    rfl
  exact packingChromaticNumber_eq_card_sub_indepNum_add_one_of_ediam_eq_two G hed

/-- `Nat.card` version of `packingChromaticNumber_eq_card_sub_indepNum_add_one_of_diam_eq_two`. -/
theorem packingChromaticNumber_eq_natCard_sub_indepNum_add_one_of_diam_eq_two
    [Finite V] (G : SimpleGraph V) (hd : G.diam = 2) :
    packingChromaticNumber G = Nat.card V - G.indepNum + 1 := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact packingChromaticNumber_eq_card_sub_indepNum_add_one_of_diam_eq_two G hd

/-- Extended distance between two distinct vertices in the same part of a
`completeMultipartiteGraph` over a nontrivial index type of nonempty parts is $2$. -/
theorem edist_completeMultipartiteGraph_same_part {ι : Type*} [Nontrivial ι] (P : ι → Type*)
    [∀ i, Nonempty (P i)] {i : ι} {a b : P i} (hab : a ≠ b) :
    (SimpleGraph.completeMultipartiteGraph P).edist ⟨i, a⟩ ⟨i, b⟩ = 2 := by
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨w⟩ := ‹∀ k, Nonempty (P k)› j
  refine SimpleGraph.edist_eq_two_iff.mpr
    ⟨fun h ↦ hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2), by simp, ⟨⟨j, w⟩, ?_⟩⟩
  rw [SimpleGraph.mem_commonNeighbors]
  simp [hj.symm]

/-- A `completeMultipartiteGraph` with at least two nonempty parts, at least one of which has two
or more vertices, has extended diameter $2$. -/
theorem ediam_completeMultipartiteGraph {ι : Type*} [Nontrivial ι] (P : ι → Type*)
    [∀ i, Nonempty (P i)] (hnt : ∃ i : ι, Nontrivial (P i)) :
    (SimpleGraph.completeMultipartiteGraph P).ediam = 2 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_) ?_
  · rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      rcases eq_or_ne a b with rfl | hab
      · simp
      · rw [edist_completeMultipartiteGraph_same_part P hab]
    · have hadj : (SimpleGraph.completeMultipartiteGraph P).Adj ⟨i, a⟩ ⟨j, b⟩ := hij
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      decide
  · obtain ⟨i₀, hi₀⟩ := hnt
    obtain ⟨a, b, hab⟩ := hi₀
    calc
      (2 : ℕ∞) = (SimpleGraph.completeMultipartiteGraph P).edist ⟨i₀, a⟩ ⟨i₀, b⟩ :=
        (edist_completeMultipartiteGraph_same_part P hab).symm
      _ ≤ (SimpleGraph.completeMultipartiteGraph P).ediam := SimpleGraph.edist_le_ediam

/-- A `completeMultipartiteGraph` with at least two nonempty parts, at least one of which is
nontrivial, has diameter $2$. -/
theorem diam_completeMultipartiteGraph {ι : Type*} [Nontrivial ι] (P : ι → Type*)
    [∀ i, Nonempty (P i)] (hnt : ∃ i : ι, Nontrivial (P i)) :
    (SimpleGraph.completeMultipartiteGraph P).diam = 2 := by
  rw [SimpleGraph.diam, ediam_completeMultipartiteGraph P hnt]
  rfl

/-- Exact independence number of a finite `completeMultipartiteGraph`: the maximum part size
`Finset.univ.sup (fun i ↦ Fintype.card (P i))`. -/
theorem indepNum_completeMultipartiteGraph {ι : Type*} [Fintype ι] (P : ι → Type*)
    [∀ i, Fintype (P i)] :
    (SimpleGraph.completeMultipartiteGraph P).indepNum =
      Finset.univ.sup (fun i : ι ↦ Fintype.card (P i)) := by
  classical
  rw [← SimpleGraph.distIndepNum_one]
  refine le_antisymm ?_ (Finset.sup_le fun i _ ↦ ?_)
  · rw [SimpleGraph.distIndepNum_le_iff]
    intro s hs
    rw [SimpleGraph.isDistIndepSet_one_iff] at hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨⟨i₀, a₀⟩, hx₀⟩
    · simp
    · have hsub : s ⊆ (Finset.univ : Finset (P i₀)).map ⟨Sigma.mk i₀, sigma_mk_injective⟩ := by
        intro ⟨j, b⟩ hy
        have hij : j = i₀ := by
          by_contra hji
          exact hs (Finset.mem_coe.mpr hx₀) (Finset.mem_coe.mpr hy)
            (fun h ↦ hji (congrArg Sigma.fst h).symm) (Ne.symm hji)
        subst hij
        simp
      exact (Finset.card_le_card hsub).trans
        (by simpa using Finset.le_sup (f := fun i : ι ↦ Fintype.card (P i)) (Finset.mem_univ i₀))
  · let fib : Finset (Sigma P) :=
      (Finset.univ : Finset (P i)).map ⟨Sigma.mk i, sigma_mk_injective⟩
    have hfib :
        (SimpleGraph.completeMultipartiteGraph P).IsDistIndepSet 1 (fib : Set (Sigma P)) := by
      rw [SimpleGraph.isDistIndepSet_one_iff, SimpleGraph.isIndepSet_iff]
      rintro ⟨i₁, a₁⟩ h₁ ⟨i₂, a₂⟩ h₂ _ hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp h₁) with ⟨_, -, hmk₁⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp h₂) with ⟨_, -, hmk₂⟩
      have hi₁ : i₁ = i := (congrArg Sigma.fst hmk₁).symm
      have hi₂ : i₂ = i := (congrArg Sigma.fst hmk₂).symm
      exact hadj (hi₁.trans hi₂.symm)
    simpa [fib] using hfib.card_le_distIndepNum

/-- For $r \ge 2$ and $t \ge 2$, the complete equipartite graph $K_r(t)$
(`SimpleGraph.completeEquipartiteGraph r t`) has diameter $2$. -/
theorem diam_completeEquipartiteGraph {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    (SimpleGraph.completeEquipartiteGraph r t).diam = 2 := by
  have hnt_r : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  have hnt_t : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
  rw [← SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph.diam_eq]
  exact @diam_completeMultipartiteGraph (Fin r) hnt_r (Function.const (Fin r) (Fin t))
    (fun _ ↦ ⟨⟨0, by omega⟩⟩) ⟨⟨0, by omega⟩, hnt_t⟩

/-- For $r \ge 1$, the complete equipartite graph $K_r(t)$ has independence number $t$. -/
theorem indepNum_completeEquipartiteGraph {r t : ℕ} (hr : 1 ≤ r) :
    (SimpleGraph.completeEquipartiteGraph r t).indepNum = t := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [← SimpleGraph.distIndepNum_one,
    SimpleGraph.distIndepNum_congr SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph 1,
    SimpleGraph.distIndepNum_one,
    @indepNum_completeMultipartiteGraph (Fin r) _ (Function.const (Fin r) (Fin t))
      (fun _ ↦ inferInstanceAs (Fintype (Fin t)))]
  simp only [Function.const_apply]
  exact (Finset.sup_const (Finset.univ_nonempty (α := Fin r)) _).trans (Fintype.card_fin t)

/-- For $r \ge 2$ and $t \ge 2$, the packing chromatic number of the complete equipartite graph
$K_r(t)$ is $r t - t + 1$. -/
theorem packingChromaticNumber_completeEquipartiteGraph {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    packingChromaticNumber (SimpleGraph.completeEquipartiteGraph r t) = r * t - t + 1 := by
  rw [packingChromaticNumber_eq_card_sub_indepNum_add_one_of_diam_eq_two _
      (diam_completeEquipartiteGraph hr ht),
    indepNum_completeEquipartiteGraph (by omega)]
  simp

end DiameterTwoAndMultipartite

/-! ### 5. Exact Benchmark Evaluations (Table 1) -/

section TableOneBenchmarks

/-- Every nontrivial star graph $K_{1, m}$ (`completeBipartiteGraph (Fin 1) (Fin m)` for
$m \ge 1$) has packing chromatic number $2$. -/
theorem packingChromaticNumber_completeBipartiteGraph_one_left {m : ℕ} (hm : 1 ≤ m) :
    packingChromaticNumber (completeBipartiteGraph (Fin 1) (Fin m)) = 2 := by
  have : Nonempty (Fin 1) := inferInstance
  refine le_antisymm ?_ ?_
  · let c : Fin 1 ⊕ Fin m → Fin 2 := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    refine packingChromaticNumber_le_of_packingColorable ⟨c, ?_⟩
    intro u v hne hcol
    cases u with
    | inl a =>
      cases v with
      | inl b => exact False.elim (hne (congrArg Sum.inl (Subsingleton.elim a b)))
      | inr _ => exact False.elim (by simp [c] at hcol)
    | inr a =>
      cases v with
      | inl _ => exact False.elim (by simp [c] at hcol)
      | inr b =>
        have hab : a ≠ b := fun h ↦ hne (congrArg Sum.inr h)
        rw [SimpleGraph.edist_completeBipartiteGraph_inr_inr_of_ne hab]
        simp [c]
  · rw [← Nat.lt_iff_add_one_le, lt_packingChromaticNumber_iff_not_packingColorable]
    rintro ⟨c, hc⟩
    let u : Fin 1 ⊕ Fin m := Sum.inl 0
    let v : Fin 1 ⊕ Fin m := Sum.inr ⟨0, hm⟩
    have huv : u ≠ v := Sum.inl_ne_inr
    have hlt := hc huv (Subsingleton.elim (c u) (c v))
    simp [u, v] at hlt

/-- Exact packing chromatic number of the star graph $K_{1, 10}$: $\chi_\rho(K_{1, 10}) = 2$. -/
theorem packingChromaticNumber_star_ten :
    packingChromaticNumber (completeBipartiteGraph (Fin 1) (Fin 10)) = 2 :=
  packingChromaticNumber_completeBipartiteGraph_one_left (by decide)

/-- Exact packing chromatic number of the $10$-vertex star graph $K_{1, 9}$:
$\chi_\rho(K_{1, 9}) = 2$. -/
theorem packingChromaticNumber_star_nine :
    packingChromaticNumber (completeBipartiteGraph (Fin 1) (Fin 9)) = 2 :=
  packingChromaticNumber_completeBipartiteGraph_one_left (by decide)

/-- The complete tripartite graph $K_{3,5,7}$ has diameter $2$. -/
theorem diam_completeMultipartiteGraph_three_five_seven :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![3, 5, 7] i))).diam = 2 :=
  @diam_completeMultipartiteGraph (Fin 3) inferInstance (fun i : Fin 3 ↦ Fin (![3, 5, 7] i))
    (fun i ↦ ⟨⟨0, by fin_cases i <;> decide⟩⟩)
    ⟨0, ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩

/-- The complete tripartite graph $K_{3,5,7}$ has independence number $7$. -/
theorem indepNum_completeMultipartiteGraph_three_five_seven :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![3, 5, 7] i))).indepNum = 7 := by
  rw [indepNum_completeMultipartiteGraph]
  decide

/-- Exact packing chromatic number of the complete tripartite graph $K_{3,5,7}$:
$\chi_\rho(K_{3,5,7}) = 9$. -/
theorem packingChromaticNumber_completeMultipartiteGraph_three_five_seven :
    packingChromaticNumber
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![3, 5, 7] i))) = 9 := by
  rw [packingChromaticNumber_eq_card_sub_indepNum_add_one_of_diam_eq_two _
      diam_completeMultipartiteGraph_three_five_seven,
    indepNum_completeMultipartiteGraph_three_five_seven]
  decide

private def periodicThreeColor (m : ℕ) : Fin 3 :=
  if m % 2 = 0 then 0
  else if m % 4 = 1 then 1
  else 2

private lemma periodicThreeColor_gap {a b : ℕ} (hab : a < b)
    (hcol : periodicThreeColor a = periodicThreeColor b) :
    (periodicThreeColor a).val + 2 ≤ b - a := by
  unfold periodicThreeColor at hcol ⊢
  split_ifs at hcol ⊢ <;> omega

/-- The $4$-vertex path $P_4$ is not packing $2$-colorable. -/
theorem not_packingColorable_pathGraph_four_two :
    ¬ PackingColorable (SimpleGraph.pathGraph 4) 2 := by
  rintro ⟨c, hc⟩
  have hne01 : (c 0).val ≠ (c 1).val := Fin.val_ne_of_ne (hc.ne_of_adj (by decide))
  have hne12 : (c 1).val ≠ (c 2).val := Fin.val_ne_of_ne (hc.ne_of_adj (by decide))
  have hne23 : (c 2).val ≠ (c 3).val := Fin.val_ne_of_ne (hc.ne_of_adj (by decide))
  have h0lt := (c 0).isLt; have h1lt := (c 1).isLt
  have h2lt := (c 2).isLt; have h3lt := (c 3).isLt
  have h02 : c 0 = c 2 := by ext; omega
  have h13 : c 1 = c 3 := by ext; omega
  rcases Fin.exists_fin_two.mp ⟨c 0, rfl⟩ with h0 | h0
  · have h1 : c 1 = 1 := by rw [h0] at hne01; ext; omega
    have hlt := hc (by decide : (1 : Fin 4) ≠ 3) h13
    rw [h1, SimpleGraph.edist_pathGraph] at hlt
    exact absurd hlt (by decide)
  · have hlt := hc (by decide : (0 : Fin 4) ≠ 2) h02
    rw [h0, SimpleGraph.edist_pathGraph] at hlt
    exact absurd hlt (by decide)

private def pathGraphEmbeddingOfLE {m n : ℕ} (h : m ≤ n) :
    SimpleGraph.pathGraph m ↪g SimpleGraph.pathGraph n where
  toFun := Fin.castLE h
  inj' := Fin.castLE_injective h
  map_rel_iff' := by intro i j; simp [SimpleGraph.pathGraph_adj]

private def pathGraphToCycleGraphHom {m n : ℕ} (h : m ≤ n) (hn : 3 ≤ n) :
    SimpleGraph.pathGraph m →g SimpleGraph.cycleGraph n where
  toFun := Fin.castLE h
  map_rel' {i j} hadj := by
    have : NeZero n := ⟨by omega⟩
    have hstep : ∀ a b : Fin m, a.val + 1 = b.val →
        (SimpleGraph.cycleGraph n).Adj (Fin.castLE h a) (Fin.castLE h b) := fun a b hab ↦ by
      have heq : Fin.castLE h b = Fin.castLE h a + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), ← hab,
          Nat.mod_eq_of_lt (by omega : a.val + 1 < n)]
      exact heq ▸ TauCeti.cycleGraph_adj_add_one hn (Fin.castLE h a)
    rcases SimpleGraph.pathGraph_adj.mp hadj with hij | hji
    · exact hstep i j hij
    · exact (hstep j i hji).symm

/-- Every path graph `pathGraph n` with $n \ge 4$ has packing chromatic number $3$. -/
theorem packingChromaticNumber_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    packingChromaticNumber (SimpleGraph.pathGraph n) = 3 := by
  refine le_antisymm ?_ ?_
  · refine packingChromaticNumber_le_of_packingColorable ⟨fun i ↦ periodicThreeColor i.val, ?_⟩
    intro u v hne hcol
    rw [SimpleGraph.edist_pathGraph]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hgap := periodicThreeColor_gap hlt hcol
      exact_mod_cast (show (periodicThreeColor u.val).val + 1 <
        Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) by omega)
    · have hgap := periodicThreeColor_gap hgt hcol.symm
      rw [hcol]
      exact_mod_cast (show (periodicThreeColor v.val).val + 1 <
        Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) by omega)
  · have h4 : 3 ≤ packingChromaticNumber (SimpleGraph.pathGraph 4) := by
      rw [← Nat.lt_iff_add_one_le, lt_packingChromaticNumber_iff_not_packingColorable]
      exact not_packingColorable_pathGraph_four_two
    exact h4.trans (packingChromaticNumber_le_of_embedding (pathGraphEmbeddingOfLE hn))

/-- Exact packing chromatic number of the $20$-vertex path $P_{20}$: $\chi_\rho(P_{20}) = 3$. -/
theorem packingChromaticNumber_pathGraph_twenty :
    packingChromaticNumber (SimpleGraph.pathGraph 20) = 3 :=
  packingChromaticNumber_pathGraph (by decide)

/-- Every cycle graph `cycleGraph n` with $n \ge 4$ has packing chromatic number at least $3$. -/
theorem three_le_packingChromaticNumber_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    3 ≤ packingChromaticNumber (SimpleGraph.cycleGraph n) := by
  calc
    3 = packingChromaticNumber (SimpleGraph.pathGraph 4) :=
      (packingChromaticNumber_pathGraph le_rfl).symm
    _ ≤ packingChromaticNumber (SimpleGraph.cycleGraph n) :=
      packingChromaticNumber_le_of_hom_injective
        (pathGraphToCycleGraphHom hn (by omega)) (Fin.castLE_injective hn)

/-- Every cycle graph `cycleGraph n` with $n \ge 4$ and $4 \mid n$ has packing chromatic number
$3$. -/
theorem packingChromaticNumber_cycleGraph_of_four_dvd {n : ℕ} (hn : 4 ≤ n) (hdvd : 4 ∣ n) :
    packingChromaticNumber (SimpleGraph.cycleGraph n) = 3 := by
  refine le_antisymm ?_ (three_le_packingChromaticNumber_cycleGraph hn)
  refine packingChromaticNumber_le_of_packingColorable ⟨fun i ↦ periodicThreeColor i.val, ?_⟩
  intro u v hne hcol
  rw [SimpleGraph.edist_cycleGraph, SimpleGraph.cycleDist_def]
  have hwrap : ∀ {a b : ℕ}, a < b → b < n → periodicThreeColor a = periodicThreeColor b →
      (periodicThreeColor a).val + 2 ≤ n - (b - a) := by
    intro a b hab hbn hc
    unfold periodicThreeColor at hc ⊢
    split_ifs at hc ⊢ <;> omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub1 := Fin.coe_sub_iff_le.mpr hlt.le
    have hsub2 := Fin.coe_sub_iff_lt.mpr hlt
    have hg1 := periodicThreeColor_gap hlt hcol
    have hg2 := hwrap hlt v.isLt hcol
    exact_mod_cast (show (periodicThreeColor u.val).val + 1 <
      min (v - u).val (u - v).val by omega)
  · have hsub1 := Fin.coe_sub_iff_lt.mpr hgt
    have hsub2 := Fin.coe_sub_iff_le.mpr hgt.le
    have hg1 := periodicThreeColor_gap hgt hcol.symm
    have hg2 := hwrap hgt u.isLt hcol.symm
    rw [hcol]
    exact_mod_cast (show (periodicThreeColor v.val).val + 1 <
      min (v - u).val (u - v).val by omega)

/-- Exact packing chromatic number of the $20$-cycle $C_{20}$: $\chi_\rho(C_{20}) = 3$. -/
theorem packingChromaticNumber_cycleGraph_twenty :
    packingChromaticNumber (SimpleGraph.cycleGraph 20) = 3 :=
  packingChromaticNumber_cycleGraph_of_four_dvd (by decide) (by decide)

private def cycleFifteenBlock (d : ℕ) (u : Fin 15) : Finset (Fin 15) :=
  (Finset.range d).image (fun r : ℕ ↦ u + Fin.ofNat 15 r)

private lemma fin_ofNat_fifteen_add (a b : ℕ) :
    Fin.ofNat 15 a + Fin.ofNat 15 b = Fin.ofNat 15 (a + b) := by
  ext; simp [Fin.val_add]

private lemma card_cycleFifteenBlock {d : ℕ} (hd : d ≤ 15) (u : Fin 15) :
    (cycleFifteenBlock d u).card = d := by
  rw [cycleFifteenBlock, Finset.card_image_of_injOn, Finset.card_range]
  intro r₁ hr₁ r₂ hr₂ heq
  simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  have hval := congrArg Fin.val (add_left_cancel heq)
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (hr₁.trans_le hd),
    Nat.mod_eq_of_lt (hr₂.trans_le hd)] at hval
  exact hval

private lemma cycleFifteen_sub_of_add_eq {u v : Fin 15} {r₁ r₂ d : ℕ}
    (hlt : r₁ < r₂) (hr₂ : r₂ < d) (hd : d ≤ 15)
    (heq : v + Fin.ofNat 15 r₂ = u + Fin.ofNat 15 r₁) :
    SimpleGraph.cycleDist 15 u v < d := by
  have hsum : v + (Fin.ofNat 15 r₁ + Fin.ofNat 15 (r₂ - r₁)) = u + Fin.ofNat 15 r₁ := by
    rw [fin_ofNat_fifteen_add, Nat.add_sub_of_le hlt.le]; exact heq
  have hdiff : u - v = Fin.ofNat 15 (r₂ - r₁) := by
    calc u - v = (u + Fin.ofNat 15 r₁) - (v + Fin.ofNat 15 r₁) := by abel
      _ = (v + (Fin.ofNat 15 r₁ + Fin.ofNat 15 (r₂ - r₁))) - (v + Fin.ofNat 15 r₁) := by rw [hsum]
      _ = Fin.ofNat 15 (r₂ - r₁) := by abel
  have hval : (u - v).val = r₂ - r₁ := by rw [hdiff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [SimpleGraph.cycleDist_def]; omega

private lemma pairwiseDisjoint_cycleFifteenBlock {d : ℕ} (hd : d ≤ 15) {S : Finset (Fin 15)}
    (hS : ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → d ≤ SimpleGraph.cycleDist 15 u v) :
    (S : Set (Fin 15)).PairwiseDisjoint (cycleFifteenBlock d) := by
  intro u hu v hv huv
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxu hxv
  simp only [cycleFifteenBlock, Finset.mem_image, Finset.mem_range] at hxu hxv
  obtain ⟨r₁, hr₁, rfl⟩ := hxu
  obtain ⟨r₂, hr₂, heq⟩ := hxv
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (cycleFifteen_sub_of_add_eq hlt hr₂ hd heq).not_ge (hS hu hv huv)
  · exact huv (add_right_cancel heq.symm)
  · exact (cycleFifteen_sub_of_add_eq hgt hr₁ hd heq.symm).not_ge (hS hv hu huv.symm)

private lemma mul_card_le_fifteen_of_cycleDist {d : ℕ} (hd : d ≤ 15) {S : Finset (Fin 15)}
    (hS : ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → d ≤ SimpleGraph.cycleDist 15 u v) :
    d * S.card ≤ 15 := by
  have hbi : (S.biUnion (cycleFifteenBlock d)).card = d * S.card := by
    rw [Finset.card_biUnion (pairwiseDisjoint_cycleFifteenBlock hd hS)]
    simp [card_cycleFifteenBlock hd, Nat.mul_comm]
  calc d * S.card = (S.biUnion (cycleFifteenBlock d)).card := hbi.symm
    _ ≤ (Finset.univ : Finset (Fin 15)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 15 := by simp

/-- The $15$-cycle $C_{15}$ is not packing $3$-colorable. -/
theorem not_packingColorable_cycleGraph_fifteen_three :
    ¬ PackingColorable (SimpleGraph.cycleGraph 15) 3 := by
  rintro ⟨c, hc⟩
  let S : Fin 3 → Finset (Fin 15) := fun i ↦ Finset.univ.filter (fun v ↦ c v = i)
  have hsep : ∀ (i : Fin 3), ∀ ⦃u⦄, u ∈ S i → ∀ ⦃v⦄, v ∈ S i → u ≠ v →
      i.val + 2 ≤ SimpleGraph.cycleDist 15 u v := by
    intro i u hu v hv hne
    have hcu : c u = i := (Finset.mem_filter.mp hu).2
    have hcv : c v = i := (Finset.mem_filter.mp hv).2
    have hlt := hc hne (hcu.trans hcv.symm)
    rw [hcu, SimpleGraph.edist_cycleGraph] at hlt
    have hlt' : i.val + 1 < SimpleGraph.cycleDist 15 u v := by exact_mod_cast hlt
    omega
  have hsum : (S 0).card + (S 1).card + (S 2).card = 15 := by
    have hpart : (Finset.univ : Finset (Fin 3)).biUnion S = Finset.univ := by ext v; simp [S]
    have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun v hvi hvj ↦
        hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
    have hc15 : ((Finset.univ : Finset (Fin 3)).biUnion S).card = 15 := by simp [hpart]
    rwa [Finset.card_biUnion hdisj, Fin.sum_univ_three] at hc15
  have hsep0 : ∀ ⦃u⦄, u ∈ S 0 → ∀ ⦃v⦄, v ∈ S 0 → u ≠ v → 2 ≤ SimpleGraph.cycleDist 15 u v :=
    hsep 0
  have hsep1 : ∀ ⦃u⦄, u ∈ S 1 → ∀ ⦃v⦄, v ∈ S 1 → u ≠ v → 3 ≤ SimpleGraph.cycleDist 15 u v :=
    hsep 1
  have hsep2 : ∀ ⦃u⦄, u ∈ S 2 → ∀ ⦃v⦄, v ∈ S 2 → u ≠ v → 4 ≤ SimpleGraph.cycleDist 15 u v :=
    hsep 2
  have hc0 : 2 * (S 0).card ≤ 15 := mul_card_le_fifteen_of_cycleDist (by decide) hsep0
  have hc1 : 3 * (S 1).card ≤ 15 := mul_card_le_fifteen_of_cycleDist (by decide) hsep1
  have hc2 : 4 * (S 2).card ≤ 15 := mul_card_le_fifteen_of_cycleDist (by decide) hsep2
  have hs1_eq : (S 1).card = 5 := by omega
  have hcover : (S 1).biUnion (cycleFifteenBlock 3) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_biUnion (pairwiseDisjoint_cycleFifteenBlock (by decide) hsep1)]
    simp [card_cycleFifteenBlock (by decide : 3 ≤ 15), hs1_eq]
  have hs0_piece : ∀ u ∈ S 1, ((S 0) ∩ cycleFifteenBlock 3 u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    have hsub : ∀ x ∈ (S 0) ∩ cycleFifteenBlock 3 u, x = u + 1 ∨ x = u + 2 := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx0, hxb⟩
      simp only [cycleFifteenBlock, Finset.mem_image, Finset.mem_range] at hxb
      obtain ⟨r, hr, rfl⟩ := hxb
      have hr0 : r ≠ 0 := by
        rintro rfl
        have hcu0 : c u = 0 := by simpa using (Finset.mem_filter.mp hx0).2
        have hcu1 : c u = 1 := (Finset.mem_filter.mp hu).2
        exact absurd (hcu0.symm.trans hcu1) (by decide)
      have hr12 : r = 1 ∨ r = 2 := by omega
      rcases hr12 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hnotboth : ¬ (u + 1 ∈ S 0 ∧ u + 2 ∈ S 0) := by
      rintro ⟨h1, h2⟩
      have hne12 : u + 1 ≠ u + 2 := fun heq ↦ absurd (add_left_cancel heq : (1 : Fin 15) = 2)
        (by decide)
      have hcd := hsep0 h1 h2 hne12
      have hsub1 : (u + 2 - (u + 1)).val = 1 := by
        rw [show u + 2 - (u + 1) = (1 : Fin 15) by abel]; rfl
      have hle1 : SimpleGraph.cycleDist 15 (u + 1) (u + 2) ≤ 1 := by
        rw [SimpleGraph.cycleDist_def, hsub1]; exact Nat.min_le_left _ _
      omega
    rcases hsub a ha with rfl | rfl <;> rcases hsub b hb with rfl | rfl
    · rfl
    · exact False.elim (hnotboth ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩)
    · exact False.elim (hnotboth ⟨(Finset.mem_inter.mp hb).1, (Finset.mem_inter.mp ha).1⟩)
    · rfl
  have hs0_le : (S 0).card ≤ 5 := by
    have hinter : S 0 = (S 1).biUnion (fun u ↦ S 0 ∩ cycleFifteenBlock 3 u) := by
      rw [← Finset.inter_biUnion, hcover, Finset.inter_univ]
    calc
      (S 0).card = ((S 1).biUnion (fun u ↦ S 0 ∩ cycleFifteenBlock 3 u)).card :=
        congrArg Finset.card hinter
      _ ≤ ∑ u ∈ S 1, (S 0 ∩ cycleFifteenBlock 3 u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S 1, 1 := Finset.sum_le_sum hs0_piece
      _ = 5 := by simp [hs1_eq]
  omega

private def cycleFifteenColoring : Fin 15 → Fin 4 :=
  ![0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 2]

/-- Exact packing chromatic number of the $15$-cycle $C_{15}$: $\chi_\rho(C_{15}) = 4$. -/
theorem packingChromaticNumber_cycleGraph_fifteen :
    packingChromaticNumber (SimpleGraph.cycleGraph 15) = 4 := by
  refine le_antisymm ?_ ?_
  · refine packingChromaticNumber_le_of_packingColorable ⟨cycleFifteenColoring, ?_⟩
    intro u v hne hcol
    rw [SimpleGraph.edist_cycleGraph]
    have hcheck : ∀ a b : Fin 15, a ≠ b → cycleFifteenColoring a = cycleFifteenColoring b →
        (cycleFifteenColoring a).val + 1 < SimpleGraph.cycleDist 15 a b := by
      decide
    exact_mod_cast hcheck u v hne hcol
  · rw [← Nat.lt_iff_add_one_le, lt_packingChromaticNumber_iff_not_packingColorable]
    exact not_packingColorable_cycleGraph_fifteen_three

end TableOneBenchmarks

end Papers.arxiv_2505_06099
