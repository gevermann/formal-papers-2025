module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ramesh Prasad Panda, "On finite groups whose power graphs satisfy certain connectivity
conditions", arXiv:2504.00571 (v1), https://arxiv.org/abs/2504.00571v1. Original paper copyright
(c) 2025 Ramesh Prasad Panda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2504_00571/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CyclicConnectivity
public import PaperLib.Combinatorics.SimpleGraph.VertexCutset
public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cyclic Separability of Power Graphs of Finite Cyclic Groups

This module formalizes the structural preliminaries and the complete characterization of cyclic
separability for power graphs of finite cyclic groups from Sections 1 and 2.1 of Ramesh Prasad
Panda, *"On finite groups whose power graphs satisfy certain connectivity conditions"*
(`arXiv:2504.00571v1`):

1. **Positive-power adjacency and generator equivalence classes**: establishes the positive-power
   characterization of adjacency in `Group.powerGraph G` for finite groups, defines the generator
   class `generatorSet x` ($[x]$), proves that each `[x]` is a true-twin clique of
   cardinality $\phi(\mathrm{o}(x))$, and proves the neighborhood intersection identity
   $N([x]) = \bigcap_{v \in [x]} N(v)$.
2. **Order subsets $O_d$ and subgroups $H_d$ in finite cyclic groups**: defines `orderSet G d`
   and `cyclicOrderSubgroup G d`, establishes cyclic subgroup containment and equality via
   element orders, proves $|O_d| = \phi(d)$ and $|H_d| = d$ for divisors $d \mid |G|$, characterizes
   edges between $O_c$ and $O_d$ by divisibility, and shows that divisibility chains of order sets
   form cliques.
3. **Universal vertices $O_n \cup O_1$ and the reduced power graph $\mathcal{P}'(G)$**: proves that
   every vertex cutset of $\mathcal{P}(G)$ contains $O_n \cup O_1$, defines `properCarrier`
   and `properPowerGraph`, proves the dominating-deletion equivalences for vertex cutsets,
   cyclic vertex cutsets, cyclic separability, and cyclic vertex connectivity, and provides
   concrete witnesses on $C_6$ and $C_{35}$ showing that the cutset and cyclic-cutset converses
   require $O_n \cup O_1 \subseteq X$.
4. **Cyclic separability of $\mathcal{P}(C_n)$**: proves that for a finite cyclic group $G$ of
   order $n$ (and canonically $G = \mathrm{Multiplicative}(\mathrm{ZMod}\ n)$ for $n > 0$),
   $\mathcal{P}(G)$ is cyclically separable if and only if $n$ has at least two distinct prime
   factors, $n \neq p_1 p_2$ for primes $p_1 < p_2$ with $p_1 \in \{2, 3\}$, and $n \neq 12$.

## Main declarations

- **Generator classes and positive-power adjacency**:
  `powerGraph_adj_iff_exists_pos_pow`, `generatorSet`, `generatorSet_def`,
  `mem_generatorSet_iff`, `self_mem_generatorSet`, `generatorSet_eq_of_mem`,
  `disjoint_generatorSet_of_zpowers_ne`, `isClique_powerGraph_generatorSet`,
  `powerGraph_adj_iff_of_mem_generatorSet`, `ncard_generatorSet_eq_totient_orderOf`,
  `encard_generatorSet_eq_totient_orderOf`,
  `externalNeighborSet_generatorSet_eq_biInter`.
- **Order subsets and subgroups of cyclic groups**:
  `orderSet`, `orderSet_def`, `mem_orderSet_iff`, `disjoint_orderSet_of_ne`,
  `orderSet_one`, `cyclicOrderSubgroup`, `cyclicOrderSubgroup_def`,
  `mem_cyclicOrderSubgroup_iff`, `mem_zpowers_iff_orderOf_dvd`,
  `zpowers_eq_zpowers_iff_orderOf_eq`, `generatorSet_eq_orderSet`,
  `ncard_orderSet_eq_totient`, `encard_orderSet_eq_totient`,
  `orderSet_nonempty_of_dvd`, `zpowers_eq_cyclicOrderSubgroup`,
  `natCard_cyclicOrderSubgroup`, `ncard_coe_cyclicOrderSubgroup`,
  `isClique_powerGraph_orderSet`, `powerGraph_adj_iff_of_mem_orderSet`,
  `powerGraph_adj_of_mem_orderSet_of_dvd`, `powerGraph_adj_iff_dvd_of_mem_orderSet`,
  `isClique_powerGraph_biUnion_orderSet_of_isChain`.
- **Universal deletion and $\mathcal{P}'(G)$**:
  `powerGraph_adj_of_mem_orderSet_card_union_one`,
  `orderSet_card_union_one_subset_of_isVertexCutset`,
  `orderSet_union_one_subset_of_isVertexCutset_zmod`,
  `properCarrier`, `properCarrier_def`, `mem_properCarrier_iff`,
  `properPowerGraph`, `properPowerGraph_def`, `properPowerGraph_adj`,
  `isVertexCutset_powerGraph_iff_properPowerGraph`,
  `isCyclicVertexCutset_powerGraph_iff_properPowerGraph`,
  `isCyclicallySeparable_powerGraph_iff_properPowerGraph`,
  `cyclicVertexConnectivity_powerGraph_eq_properPowerGraph`,
  `isVertexCutset_properPowerGraph_empty_zmod_six`,
  `isCyclicVertexCutset_properPowerGraph_empty_zmod_thirtyFive`.
- **Cyclic separability characterization**:
  `isCyclicallySeparable_iff_of_iso`,
  `isCyclicallySeparable_powerGraph_iff_of_isCyclic`,
  `isCyclicallySeparable_powerGraph_iff_of_isCyclic'`,
  `isCyclicallySeparable_powerGraph_zmod_iff`,
  `isCyclicallySeparable_powerGraph_zmod_iff'`.

## Source correspondence

- `main.tex` (`arXiv:2504.00571v1`):
  - Section 1 (lines 68–69, 83, 86): `powerGraph_adj_iff_exists_pos_pow`,
    `generatorSet`, `externalNeighborSet_generatorSet_eq_biInter`.
  - Section 1 (lines 94–102): `orderSet`, `cyclicOrderSubgroup`,
    `zpowers_eq_cyclicOrderSubgroup`, `generatorSet_eq_orderSet`,
    `ncard_orderSet_eq_totient`, `natCard_cyclicOrderSubgroup`,
    `isClique_powerGraph_orderSet`, `powerGraph_adj_iff_dvd_of_mem_orderSet`.
  - Section 1, Lemma 1.1 (lines 103–107): `powerGraph_adj_of_mem_orderSet_card_union_one`,
    `orderSet_card_union_one_subset_of_isVertexCutset`,
    `orderSet_union_one_subset_of_isVertexCutset_zmod`.
  - Section 1 (lines 110–113): `properCarrier`, `properPowerGraph`,
    `isVertexCutset_powerGraph_iff_properPowerGraph`,
    `isCyclicVertexCutset_powerGraph_iff_properPowerGraph`,
    `isCyclicallySeparable_powerGraph_iff_properPowerGraph`,
    `cyclicVertexConnectivity_powerGraph_eq_properPowerGraph`.
  - Section 2, Lemma 2.1 (lines 140–142): `isCyclicallySeparable_iff_of_iso` (via
    `SimpleGraph.Iso.isCyclicallySeparable_iff`).
  - Section 2.1, Theorem 2.4 (`\label{thm1}`, lines 167–232):
    `isCyclicallySeparable_powerGraph_iff_of_isCyclic`,
    `isCyclicallySeparable_powerGraph_iff_of_isCyclic'`,
    `isCyclicallySeparable_powerGraph_zmod_iff`,
    `isCyclicallySeparable_powerGraph_zmod_iff'`.

## Formalization notes

- In `arXiv:2504.00571v1`, Section 1 (`main.tex`, lines 112–113) states that a subset
  $X \subseteq C_n$ is a cutset (respectively, cyclic cutset) of $\mathcal{P}(C_n)$ if and only if
  $X \setminus (O_n \cup O_1)$ is a cutset (respectively, cyclic cutset) of $\mathcal{P}'(C_n)$,
  leaving the containment $O_n \cup O_1 \subseteq X$ from Lemma 1.1 implicit in the reverse
  implication. Without $O_n \cup O_1 \subseteq X$, $X = \emptyset$ satisfies
  $X \setminus (O_n \cup O_1) = \emptyset$, which is a vertex cutset of $\mathcal{P}'(C_6)$
  (`isVertexCutset_properPowerGraph_empty_zmod_six`) and a cyclic vertex cutset of
  $\mathcal{P}'(C_{35})$ (`isCyclicVertexCutset_properPowerGraph_empty_zmod_thirtyFive`),
  whereas $\emptyset$ is never a cutset of the connected graph $\mathcal{P}(C_n)$. Including
  $O_n \cup O_1 \subseteq X$ gives the exact equivalences
  `isVertexCutset_powerGraph_iff_properPowerGraph` and
  `isCyclicVertexCutset_powerGraph_iff_properPowerGraph`, and cyclic separability transfers
  without side conditions (`isCyclicallySeparable_powerGraph_iff_properPowerGraph`).
-/

@[expose] public section

namespace Papers.arxiv_2504_00571

open Group

/-! ### 1. Positive-Power Adjacency and Generator Equivalence Classes -/

section GeneratorSet

variable {G : Type*} [Group G]

/-- In a finite group `G`, two vertices `u` and `v` are adjacent in `Group.powerGraph G` if and
only if they are distinct and one is a positive natural-number power of the other. -/
theorem powerGraph_adj_iff_exists_pos_pow [Finite G] {u v : G} :
    (powerGraph G).Adj u v ↔
      u ≠ v ∧ ((∃ m : ℕ, 0 < m ∧ v ^ m = u) ∨ (∃ m : ℕ, 0 < m ∧ u ^ m = v)) := by
  rw [powerGraph_adj_iff_exists_pow]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · left
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨orderOf v, orderOf_pos v, by simp [pow_orderOf_eq_one]⟩
      · exact ⟨n, hn, rfl⟩
    · right
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨orderOf u, orderOf_pos u, by simp [pow_orderOf_eq_one]⟩
      · exact ⟨n, hn, rfl⟩
  · rintro (⟨m, -, hm⟩ | ⟨m, -, hm⟩)
    · exact Or.inl ⟨m, hm⟩
    · exact Or.inr ⟨m, hm⟩

/-- The generator equivalence class `[x]` of an element `x : G`, consisting of all elements of `G`
that generate the same cyclic subgroup as `x`. -/
def generatorSet (x : G) : Set G :=
  {y : G | Subgroup.zpowers y = Subgroup.zpowers x}

/-- Definitional expansion of `generatorSet`. -/
lemma generatorSet_def (x : G) :
    generatorSet x = {y : G | Subgroup.zpowers y = Subgroup.zpowers x} := rfl

/-- Membership characterization for `generatorSet`. -/
@[simp, grind =]
theorem mem_generatorSet_iff {x y : G} :
    y ∈ generatorSet x ↔ Subgroup.zpowers y = Subgroup.zpowers x := Iff.rfl

/-- Every element belongs to its own generator equivalence class. -/
theorem self_mem_generatorSet (x : G) : x ∈ generatorSet x := rfl

/-- If `y` belongs to `generatorSet x`, then `y` and `x` have the same generator class. -/
theorem generatorSet_eq_of_mem {x y : G} (hy : y ∈ generatorSet x) :
    generatorSet y = generatorSet x := by
  ext z
  simp only [mem_generatorSet_iff] at hy ⊢
  rw [hy]

/-- Generator equivalence classes of elements generating distinct cyclic subgroups are disjoint. -/
theorem disjoint_generatorSet_of_zpowers_ne {x y : G}
    (h : Subgroup.zpowers x ≠ Subgroup.zpowers y) :
    Disjoint (generatorSet x) (generatorSet y) :=
  Set.disjoint_left.mpr fun _ hzx hzy ↦
    h ((mem_generatorSet_iff.mp hzx).symm.trans (mem_generatorSet_iff.mp hzy))

/-- For every `x : G`, `generatorSet x` forms a clique in `Group.powerGraph G`. -/
theorem isClique_powerGraph_generatorSet (x : G) :
    (powerGraph G).IsClique (generatorSet x) := by
  intro y₁ hy₁ y₂ hy₂ hne
  rw [powerGraph_adj]
  refine ⟨hne, Or.inl ?_⟩
  have heq : Subgroup.zpowers y₁ = Subgroup.zpowers y₂ :=
    (mem_generatorSet_iff.mp hy₁).trans (mem_generatorSet_iff.mp hy₂).symm
  exact heq ▸ Subgroup.mem_zpowers y₁

/-- Elements of `generatorSet x` are true twins in `Group.powerGraph G`: any vertex outside
`generatorSet x` is adjacent to one member if and only if it is adjacent to every member. -/
theorem powerGraph_adj_iff_of_mem_generatorSet {x y₁ y₂ z : G}
    (hy₁ : y₁ ∈ generatorSet x) (hy₂ : y₂ ∈ generatorSet x) (hz : z ∉ generatorSet x) :
    (powerGraph G).Adj y₁ z ↔ (powerGraph G).Adj y₂ z := by
  have hy₁z : y₁ ≠ z := fun h ↦ hz (h ▸ hy₁)
  have hy₂z : y₂ ≠ z := fun h ↦ hz (h ▸ hy₂)
  rw [mem_generatorSet_iff] at hy₁ hy₂
  rw [powerGraph_adj, powerGraph_adj, ← Subgroup.zpowers_le, ← Subgroup.zpowers_le,
    ← Subgroup.zpowers_le, ← Subgroup.zpowers_le, hy₁, hy₂]
  exact ⟨fun h ↦ ⟨hy₂z, h.2⟩, fun h ↦ ⟨hy₁z, h.2⟩⟩

/-- In a finite group `G`, the extended cardinality of `generatorSet x` equals
`(orderOf x).totient`. -/
theorem encard_generatorSet_eq_totient_orderOf [Finite G] (x : G) :
    (generatorSet x).encard = (orderOf x).totient := by
  classical
  let H : Subgroup G := Subgroup.zpowers x
  let _ : Fintype H := Fintype.ofFinite H
  have hHcard : Fintype.card H = orderOf x := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
  let S : Finset H := Finset.univ.filter fun u : H ↦ orderOf u = orderOf x
  have hS_card : S.card = (orderOf x).totient :=
    IsCyclic.card_orderOf_eq_totient (hHcard ▸ dvd_rfl)
  have himg : Subtype.val '' (S : Set H) = generatorSet x := by
    ext y
    constructor
    · rintro ⟨⟨y, hyH⟩, hyS, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, Subgroup.orderOf_mk] at hyS
      rw [mem_generatorSet_iff]
      have hle : Subgroup.zpowers y ≤ H := Subgroup.zpowers_le.mpr hyH
      have hcard : Nat.card H ≤ Nat.card (Subgroup.zpowers y) := by
        rw [Nat.card_zpowers, Nat.card_zpowers, hyS.2]
      exact Subgroup.eq_of_le_of_card_ge hle hcard
    · intro hy
      rw [mem_generatorSet_iff] at hy
      have hyH : y ∈ H := by
        change y ∈ Subgroup.zpowers x
        rw [← hy]
        exact Subgroup.mem_zpowers y
      refine ⟨⟨y, hyH⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, Subgroup.orderOf_mk]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← Nat.card_zpowers, ← Nat.card_zpowers x, hy]
  rw [← himg, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hS_card]

/-- In a finite group `G`, the cardinality of `generatorSet x` equals
`(orderOf x).totient`. -/
theorem ncard_generatorSet_eq_totient_orderOf [Finite G] (x : G) :
    (generatorSet x).ncard = (orderOf x).totient := by
  rw [Set.ncard_def, encard_generatorSet_eq_totient_orderOf, ENat.toNat_natCast]

/-- For every `x : G`, the external neighborhood of `generatorSet x` in `Group.powerGraph G`
coincides with the intersection of the open neighborhoods of all vertices in
`generatorSet x`. -/
theorem externalNeighborSet_generatorSet_eq_biInter (x : G) :
    (powerGraph G).externalNeighborSet (generatorSet x) =
      ⋂ v ∈ generatorSet x, (powerGraph G).neighborSet v := by
  ext z
  simp only [SimpleGraph.mem_externalNeighborSet_iff, Set.mem_iInter, SimpleGraph.mem_neighborSet]
  constructor
  · rintro ⟨hz, u, hu, huz⟩ v hv
    exact (powerGraph_adj_iff_of_mem_generatorSet hv hu hz).mpr huz
  · intro hall
    have hz : z ∉ generatorSet x := fun hz ↦ (powerGraph G).loopless.irrefl z (hall z hz)
    exact ⟨hz, x, self_mem_generatorSet x, hall x (self_mem_generatorSet x)⟩

end GeneratorSet

/-! ### 2. Order Subsets `O_d` and Subgroups `H_d` in Cyclic Groups -/

section OrderSetsBase

/-- The subset `O_d` of a group `G` consisting of all elements of exact order `d`. -/
def orderSet (G : Type*) [Group G] (d : ℕ) : Set G :=
  {x : G | orderOf x = d}

/-- Definitional expansion of `orderSet`. -/
lemma orderSet_def (G : Type*) [Group G] (d : ℕ) :
    orderSet G d = {x : G | orderOf x = d} := rfl

/-- Membership characterization for `orderSet`. -/
@[simp, grind =]
theorem mem_orderSet_iff {G : Type*} [Group G] {d : ℕ} {x : G} :
    x ∈ orderSet G d ↔ orderOf x = d := Iff.rfl

/-- Distinct target orders yield disjoint `orderSet` subsets. -/
theorem disjoint_orderSet_of_ne {G : Type*} [Group G] {c d : ℕ} (h : c ≠ d) :
    Disjoint (orderSet G c) (orderSet G d) :=
  Set.disjoint_left.mpr fun _ hxc hxd ↦ h (hxc.symm.trans hxd)

/-- The subset of elements of order `1` in `G` is `{1}`. -/
@[simp]
theorem orderSet_one {G : Type*} [Group G] : orderSet G 1 = {1} := by
  ext x
  simp

/-- The subgroup `H_d` of a cyclic group `G` consisting of all elements whose order divides `d`
(which is the unique subgroup of order `d` when `G` is finite and `d ∣ Nat.card G`). -/
def cyclicOrderSubgroup (G : Type*) [Group G] [IsCyclic G] (d : ℕ) : Subgroup G where
  carrier := {x : G | orderOf x ∣ d}
  mul_mem' {a b} ha hb := by
    let _ : CommGroup G := IsCyclic.commGroup
    rw [Set.mem_ofPred_eq, orderOf_dvd_iff_pow_eq_one] at ha hb ⊢
    rw [mul_pow, ha, hb, mul_one]
  one_mem' := by simp
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rwa [orderOf_inv]

/-- Definitional carrier expansion of `cyclicOrderSubgroup`. -/
lemma cyclicOrderSubgroup_def (G : Type*) [Group G] [IsCyclic G] (d : ℕ) :
    (cyclicOrderSubgroup G d : Set G) = {x : G | orderOf x ∣ d} := rfl

/-- Membership characterization for `cyclicOrderSubgroup`. -/
@[simp, grind =]
theorem mem_cyclicOrderSubgroup_iff {G : Type*} [Group G] [IsCyclic G] {d : ℕ} {x : G} :
    x ∈ cyclicOrderSubgroup G d ↔ orderOf x ∣ d := Iff.rfl

end OrderSetsBase

section FiniteCyclicOrderSets

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

/-- In a finite cyclic group `G`, an element `u` belongs to `Subgroup.zpowers v` if and only if
`orderOf u` divides `orderOf v`. -/
theorem mem_zpowers_iff_orderOf_dvd {u v : G} :
    u ∈ Subgroup.zpowers v ↔ orderOf u ∣ orderOf v := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← orderOf_pow_natAbs]
    exact orderOf_pow_dvd k.natAbs
  · intro hdvd
    classical
    let _ : Fintype G := Fintype.ofFinite G
    have hsub : (Subgroup.zpowers v : Set G).toFinset ⊆
        Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1) := by
      intro a ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ a, ?_⟩
      rw [Set.mem_toFinset] at ha
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_pow_natAbs]
      exact orderOf_pow_dvd k.natAbs
    have hcard : (Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1)).card ≤
        (Subgroup.zpowers v : Set G).toFinset.card := by
      calc
        (Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1)).card ≤ orderOf v :=
          IsCyclic.card_pow_eq_one_le (orderOf_pos v)
        _ = Nat.card (Subgroup.zpowers v) := (Nat.card_zpowers v).symm
        _ = (Subgroup.zpowers v : Set G).toFinset.card := by
          rw [Nat.card_eq_fintype_card, Set.toFinset_card]
          exact Fintype.card_congr (Equiv.refl _)
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hu : u ∈ Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
    rwa [← heq, Set.mem_toFinset] at hu

/-- In a finite cyclic group `G`, two elements generate the same cyclic subgroup if and only if
they have the same order. -/
theorem zpowers_eq_zpowers_iff_orderOf_eq {u v : G} :
    Subgroup.zpowers u = Subgroup.zpowers v ↔ orderOf u = orderOf v := by
  rw [le_antisymm_iff, Subgroup.zpowers_le, Subgroup.zpowers_le,
    mem_zpowers_iff_orderOf_dvd, mem_zpowers_iff_orderOf_dvd]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ Nat.dvd_antisymm h₁ h₂, fun h ↦ ⟨h ▸ dvd_rfl, h ▸ dvd_rfl⟩⟩

/-- In a finite cyclic group `G`, the generator equivalence class of `x` equals the set of all
elements of `G` having order `orderOf x`. -/
theorem generatorSet_eq_orderSet (x : G) :
    generatorSet x = orderSet G (orderOf x) := by
  ext y
  simp [zpowers_eq_zpowers_iff_orderOf_eq]

/-- In a finite cyclic group `G`, for every divisor `d ∣ Nat.card G`, the extended cardinality of
`orderSet G d` equals `d.totient`. -/
theorem encard_orderSet_eq_totient {d : ℕ} (hd : d ∣ Nat.card G) :
    (orderSet G d).encard = d.totient := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hd' : d ∣ Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
  have hset : orderSet G d = ↑(Finset.univ.filter fun a : G ↦ orderOf a = d) := by
    ext x
    simp
  rw [hset, Set.encard_coe_eq_coe_finsetCard, IsCyclic.card_orderOf_eq_totient hd']

/-- In a finite cyclic group `G`, for every divisor `d ∣ Nat.card G`, the cardinality of
`orderSet G d` equals `d.totient`. -/
theorem ncard_orderSet_eq_totient {d : ℕ} (hd : d ∣ Nat.card G) :
    (orderSet G d).ncard = d.totient := by
  rw [Set.ncard_def, encard_orderSet_eq_totient hd, ENat.toNat_natCast]

/-- In a finite cyclic group `G`, `orderSet G d` is nonempty for every divisor
`d ∣ Nat.card G`. -/
theorem orderSet_nonempty_of_dvd {d : ℕ} (hd : d ∣ Nat.card G) :
    (orderSet G d).Nonempty := by
  rw [← Set.ncard_pos, ncard_orderSet_eq_totient hd, Nat.totient_pos]
  exact Nat.pos_of_dvd_of_pos hd Nat.card_pos

/-- In a finite cyclic group `G`, the cyclic subgroup generated by `x` coincides with
`cyclicOrderSubgroup G (orderOf x)`. -/
theorem zpowers_eq_cyclicOrderSubgroup (x : G) :
    Subgroup.zpowers x = cyclicOrderSubgroup G (orderOf x) := by
  ext y
  simp [mem_zpowers_iff_orderOf_dvd]

/-- In a finite cyclic group `G`, for every divisor `d ∣ Nat.card G`, the subgroup
`cyclicOrderSubgroup G d` has cardinality `d`. -/
theorem natCard_cyclicOrderSubgroup {d : ℕ} (hd : d ∣ Nat.card G) :
    Nat.card (cyclicOrderSubgroup G d) = d := by
  obtain ⟨x, hx⟩ := orderSet_nonempty_of_dvd hd
  rw [mem_orderSet_iff] at hx
  rw [← hx, ← zpowers_eq_cyclicOrderSubgroup x, Nat.card_zpowers]

/-- In a finite cyclic group `G`, for every divisor `d ∣ Nat.card G`, the underlying carrier set of
`cyclicOrderSubgroup G d` has `Set.ncard` equal to `d`. -/
theorem ncard_coe_cyclicOrderSubgroup {d : ℕ} (hd : d ∣ Nat.card G) :
    ((cyclicOrderSubgroup G d : Set G)).ncard = d := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_cyclicOrderSubgroup hd

/-- In a finite cyclic group `G`, `orderSet G d` forms a clique in `Group.powerGraph G`. -/
theorem isClique_powerGraph_orderSet (d : ℕ) :
    (powerGraph G).IsClique (orderSet G d) := by
  intro x hx y hy hne
  rw [mem_orderSet_iff] at hx hy
  exact powerGraph_adj.mpr ⟨hne, Or.inl (mem_zpowers_iff_orderOf_dvd.mpr (hx ▸ hy ▸ dvd_rfl))⟩

/-- In a finite cyclic group `G`, `orderSet G d` satisfies the true-twin property in
`Group.powerGraph G`. -/
theorem powerGraph_adj_iff_of_mem_orderSet {d : ℕ} {x y z : G}
    (hx : x ∈ orderSet G d) (hy : y ∈ orderSet G d) (hz : z ∉ orderSet G d) :
    (powerGraph G).Adj x z ↔ (powerGraph G).Adj y z := by
  have hgen : generatorSet x = orderSet G d := by
    rw [generatorSet_eq_orderSet, mem_orderSet_iff.mp hx]
  rw [← hgen] at hx hy hz
  exact powerGraph_adj_iff_of_mem_generatorSet hx hy hz

/-- In a finite cyclic group `G`, if `c ≠ d` and `c ∣ d`, every vertex of `orderSet G c` is
adjacent to every vertex of `orderSet G d` in `Group.powerGraph G`. -/
theorem powerGraph_adj_of_mem_orderSet_of_dvd {c d : ℕ} (hne : c ≠ d) (hdvd : c ∣ d) {x y : G}
    (hx : x ∈ orderSet G c) (hy : y ∈ orderSet G d) :
    (powerGraph G).Adj x y := by
  rw [mem_orderSet_iff] at hx hy
  have hxy : x ≠ y := fun h ↦ hne (hx ▸ hy ▸ congrArg orderOf h)
  exact powerGraph_adj.mpr ⟨hxy, Or.inl (mem_zpowers_iff_orderOf_dvd.mpr (hx ▸ hy ▸ hdvd))⟩

/-- In a finite cyclic group `G`, for distinct target orders `c ≠ d`, an element `x ∈ orderSet G c`
is adjacent to `y ∈ orderSet G d` in `Group.powerGraph G` if and only if `c ∣ d` or `d ∣ c`. -/
theorem powerGraph_adj_iff_dvd_of_mem_orderSet {c d : ℕ} {x y : G}
    (hx : x ∈ orderSet G c) (hy : y ∈ orderSet G d) (hne : c ≠ d) :
    (powerGraph G).Adj x y ↔ c ∣ d ∨ d ∣ c := by
  have hxy : x ≠ y := fun h ↦
    hne ((mem_orderSet_iff.mp hx).symm.trans ((congrArg orderOf h).trans (mem_orderSet_iff.mp hy)))
  rw [powerGraph_adj, mem_zpowers_iff_orderOf_dvd, mem_zpowers_iff_orderOf_dvd,
    mem_orderSet_iff.mp hx, mem_orderSet_iff.mp hy]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxy, h⟩⟩

/-- In a finite cyclic group `G`, any union of order sets indexed by a divisibility chain `S` forms
a clique in `Group.powerGraph G`. -/
theorem isClique_powerGraph_biUnion_orderSet_of_isChain {S : Set ℕ} (hS : IsChain (· ∣ ·) S) :
    (powerGraph G).IsClique (⋃ d ∈ S, orderSet G d) := by
  intro x hx y hy hxy
  simp only [Set.mem_iUnion] at hx hy
  obtain ⟨c, hcS, hxc⟩ := hx
  obtain ⟨d, hdS, hyd⟩ := hy
  rcases eq_or_ne c d with rfl | hcd
  · exact isClique_powerGraph_orderSet c hxc hyd hxy
  · exact (powerGraph_adj_iff_dvd_of_mem_orderSet hxc hyd hcd).mpr (hS hcS hdS hcd)

end FiniteCyclicOrderSets

/-! ### 3. Universal Vertices `O_n ∪ O_1` and the Reduced Power Graph `properPowerGraph` -/

section ProperPowerGraphBase

/-- The reduced carrier `G \ (O_{|G|} ∪ O_1)` obtained by removing elements of order `Nat.card G`
and the identity element. -/
noncomputable abbrev properCarrier (G : Type*) [Group G] : Set G :=
  (orderSet G (Nat.card G) ∪ orderSet G 1)ᶜ

/-- Definitional expansion of `properCarrier`. -/
lemma properCarrier_def (G : Type*) [Group G] :
    properCarrier G = (orderSet G (Nat.card G) ∪ orderSet G 1)ᶜ := rfl

/-- Membership characterization for `properCarrier`. -/
theorem mem_properCarrier_iff {G : Type*} [Group G] {x : G} :
    x ∈ properCarrier G ↔ orderOf x ≠ Nat.card G ∧ orderOf x ≠ 1 := by
  rw [properCarrier_def, Set.mem_compl_iff, Set.mem_union, mem_orderSet_iff, mem_orderSet_iff,
    not_or]

/-- The reduced power graph $\mathcal{P}'(G)$, induced on `properCarrier G` by deleting
elements of order `Nat.card G` and `1` from `Group.powerGraph G`. -/
noncomputable def properPowerGraph (G : Type*) [Group G] : SimpleGraph (properCarrier G) :=
  (powerGraph G).induce (properCarrier G)

/-- Definitional expansion of `properPowerGraph`. -/
lemma properPowerGraph_def (G : Type*) [Group G] :
    properPowerGraph G = (powerGraph G).induce (properCarrier G) := rfl

/-- Adjacency characterization for `properPowerGraph`. -/
@[simp, grind =]
theorem properPowerGraph_adj {G : Type*} [Group G] {u v : properCarrier G} :
    (properPowerGraph G).Adj u v ↔ (powerGraph G).Adj u.1 v.1 := Iff.rfl

end ProperPowerGraphBase

section ProperPowerGraphCyclic

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

/-- In a finite cyclic group `G`, every element of `orderSet G (Nat.card G) ∪ orderSet G 1`
(every generator of `G` and the identity `1`) is universal in `Group.powerGraph G`. -/
theorem powerGraph_adj_of_mem_orderSet_card_union_one {u v : G}
    (hu : u ∈ orderSet G (Nat.card G) ∪ orderSet G 1) (hvu : v ≠ u) :
    (powerGraph G).Adj u v := by
  rcases hu with hu | hu
  · rw [mem_orderSet_iff] at hu
    refine powerGraph_adj.mpr ⟨hvu.symm, Or.inr (mem_zpowers_iff_orderOf_dvd.mpr ?_)⟩
    rw [hu]
    exact orderOf_dvd_natCard v
  · rw [orderSet_one, Set.mem_singleton_iff] at hu
    subst hu
    exact powerGraph_adj_one_left.mpr hvu

/-- In a finite cyclic group `G`, every vertex cutset of `Group.powerGraph G` contains all
generators of `G` and the identity `1` (`orderSet G (Nat.card G) ∪ orderSet G 1 ⊆ X`). -/
theorem orderSet_card_union_one_subset_of_isVertexCutset {X : Set G}
    (hX : (powerGraph G).IsVertexCutset X) :
    orderSet G (Nat.card G) ∪ orderSet G 1 ⊆ X :=
  fun _ hu ↦ SimpleGraph.mem_of_isVertexCutset_of_forall_adj
    (fun _ hvu ↦ powerGraph_adj_of_mem_orderSet_card_union_one hu hvu) hX

/-- In a finite cyclic group `G`, a subset `X : Set G` is a vertex cutset of `Group.powerGraph G`
if and only if `orderSet G (Nat.card G) ∪ orderSet G 1 ⊆ X` and the restriction of `X` to
`properCarrier G` is a vertex cutset of `properPowerGraph G`. -/
theorem isVertexCutset_powerGraph_iff_properPowerGraph (X : Set G) :
    (powerGraph G).IsVertexCutset X ↔
      orderSet G (Nat.card G) ∪ orderSet G 1 ⊆ X ∧
        (properPowerGraph G).IsVertexCutset ((Subtype.val : properCarrier G → G) ⁻¹' X) := by
  rw [properPowerGraph_def]
  exact SimpleGraph.isVertexCutset_iff_subset_and_induce_compl
    fun _ hd _ hvd ↦ powerGraph_adj_of_mem_orderSet_card_union_one hd hvd

/-- In a finite cyclic group `G`, a subset `X : Set G` is a cyclic vertex cutset of
`Group.powerGraph G` if and only if `orderSet G (Nat.card G) ∪ orderSet G 1 ⊆ X` and the
restriction of `X` to `properCarrier G` is a cyclic vertex cutset of
`properPowerGraph G`. -/
theorem isCyclicVertexCutset_powerGraph_iff_properPowerGraph (X : Set G) :
    (powerGraph G).IsCyclicVertexCutset X ↔
      orderSet G (Nat.card G) ∪ orderSet G 1 ⊆ X ∧
        (properPowerGraph G).IsCyclicVertexCutset ((Subtype.val : properCarrier G → G) ⁻¹' X) := by
  rw [properPowerGraph_def]
  exact SimpleGraph.isCyclicVertexCutset_iff_subset_and_induce_compl
    fun _ hd _ hvd ↦ powerGraph_adj_of_mem_orderSet_card_union_one hd hvd

/-- For any finite cyclic group `G`, `Group.powerGraph G` is cyclically separable if and only if
`properPowerGraph G` is cyclically separable. -/
theorem isCyclicallySeparable_powerGraph_iff_properPowerGraph :
    (powerGraph G).IsCyclicallySeparable ↔ (properPowerGraph G).IsCyclicallySeparable := by
  rw [properPowerGraph_def]
  exact (SimpleGraph.isCyclicallySeparable_induce_compl_iff_of_universal
    fun _ hd _ hvd ↦ powerGraph_adj_of_mem_orderSet_card_union_one hd hvd.symm).symm

/-- For any finite nontrivial cyclic group `G` (`1 < Nat.card G`), the cyclic vertex connectivity
of `Group.powerGraph G` equals `(Nat.card G).totient + 1` plus the cyclic vertex connectivity of
`properPowerGraph G`. -/
theorem cyclicVertexConnectivity_powerGraph_eq_properPowerGraph (hcard : 1 < Nat.card G) :
    (powerGraph G).cyclicVertexConnectivity =
      ((Nat.card G).totient + 1 : ℕ) + (properPowerGraph G).cyclicVertexConnectivity := by
  rw [properPowerGraph_def,
    SimpleGraph.cyclicVertexConnectivity_eq_encard_add_induce_compl_dominating
      (fun _ hd _ hvd ↦ powerGraph_adj_of_mem_orderSet_card_union_one hd hvd)]
  have hdisj : Disjoint (orderSet G (Nat.card G)) (orderSet G 1) :=
    disjoint_orderSet_of_ne (ne_of_gt hcard)
  have hdom :
      (orderSet G (Nat.card G) ∪ orderSet G 1).encard = ((Nat.card G).totient + 1 : ℕ) := by
    rw [Set.encard_union_eq hdisj, encard_orderSet_eq_totient dvd_rfl, orderSet_one,
      Set.encard_singleton, Nat.cast_add, Nat.cast_one]
  rw [hdom]

end ProperPowerGraphCyclic

section ZModReductionAndCounterexamples

private lemma natCard_multiplicative_zmod {n : ℕ} [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

private lemma finite_multiplicative_zmod (n : ℕ) [NeZero n] :
    Finite (Multiplicative (ZMod n)) :=
  Finite.of_equiv (ZMod n) Multiplicative.ofAdd

private lemma isCyclic_multiplicative_zmod (n : ℕ) [NeZero n] :
    IsCyclic (Multiplicative (ZMod n)) := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨Multiplicative.ofAdd (1 : ZMod n), (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_⟩
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod n)) = x
  simp

private lemma not_isVertexCutset_powerGraph_empty {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    ¬ (powerGraph G).IsVertexCutset ∅ := by
  intro h
  have h1 : (1 : G) ∈ orderSet G (Nat.card G) ∪ orderSet G 1 := Or.inr (by simp)
  exact orderSet_card_union_one_subset_of_isVertexCutset h h1

private lemma dvd_mul_primes_eq {p₁ p₂ d : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hd : d ∣ p₁ * p₂) (hd1 : d ≠ 1) (hdpq : d ≠ p₁ * p₂) : d = p₁ ∨ d = p₂ := by
  rcases (Nat.dvd_prime hp₁).mp (Nat.gcd_dvd_right d p₁) with hcop | hdvd₁
  · have hd₂ : d ∣ p₂ := Nat.Coprime.dvd_of_dvd_mul_left hcop hd
    exact Or.inr (((Nat.dvd_prime hp₂).mp hd₂).resolve_left hd1)
  · have hp₁d : p₁ ∣ d := hdvd₁ ▸ Nat.gcd_dvd_left d p₁
    obtain ⟨k, rfl⟩ := hp₁d
    have hk₂ : k ∣ p₂ := Nat.dvd_of_mul_dvd_mul_left hp₁.pos hd
    rcases (Nat.dvd_prime hp₂).mp hk₂ with rfl | rfl
    · exact Or.inl (mul_one p₁)
    · exact (hdpq rfl).elim

private lemma mem_orderSet_union_of_properCarrier_mul_primes {G : Type*} [Group G]
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hcard : Nat.card G = p₁ * p₂)
    (z : properCarrier G) : z.1 ∈ orderSet G p₁ ∪ orderSet G p₂ := by
  obtain ⟨hne_n, hne_1⟩ := mem_properCarrier_iff.mp z.2
  rw [hcard] at hne_n
  have hdvd : orderOf z.1 ∣ p₁ * p₂ := hcard ▸ orderOf_dvd_natCard z.1
  exact dvd_mul_primes_eq hp₁ hp₂ hdvd hne_1 hne_n

private lemma not_dvd_prime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    ¬ p ∣ q ∧ ¬ q ∣ p := by
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.not_le_of_gt hlt (Nat.le_of_dvd hp.pos h)⟩
  rcases (Nat.dvd_prime hq).mp h with rfl | rfl
  · exact hp.ne_one rfl
  · exact (lt_irrefl _ hlt).elim

private lemma ne_mul_of_pos_of_one_lt {a b : ℕ} (ha : 0 < a) (hb : 1 < b) : a ≠ a * b := by
  intro h
  have h1 : a * 1 = a * b := by simpa using h
  have h2 : 1 = b := Nat.eq_of_mul_eq_mul_left ha h1
  omega

private lemma isVertexCutset_properPowerGraph_empty_of_mul_primes {G : Type*} [Group G]
    [Finite G] [IsCyclic G] {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁₂ : p₁ < p₂)
    (hcard : Nat.card G = p₁ * p₂) :
    (properPowerGraph G).IsVertexCutset (Subtype.val ⁻¹' (∅ : Set G)) := by
  obtain ⟨u, hu⟩ := orderSet_nonempty_of_dvd (G := G) (hcard ▸ dvd_mul_right p₁ p₂)
  obtain ⟨v, hv⟩ := orderSet_nonempty_of_dvd (G := G) (hcard ▸ dvd_mul_left p₂ p₁)
  have hu' : u ∈ properCarrier G := by
    rw [mem_properCarrier_iff, mem_orderSet_iff.mp hu, hcard]
    exact ⟨ne_mul_of_pos_of_one_lt hp₁.pos hp₂.one_lt, hp₁.ne_one⟩
  have hv' : v ∈ properCarrier G := by
    rw [mem_properCarrier_iff, mem_orderSet_iff.mp hv, hcard, mul_comm]
    exact ⟨ne_mul_of_pos_of_one_lt hp₂.pos hp₁.one_lt, hp₂.ne_one⟩
  let S₀ : Set (properCarrier G) := Subtype.val ⁻¹' (∅ : Set G)
  refine (SimpleGraph.isVertexCutset_iff_exists_not_reachable _ S₀).mpr
    ⟨⟨⟨u, hu'⟩, by simp [S₀]⟩, ⟨⟨v, hv'⟩, by simp [S₀]⟩, ?_⟩
  rintro ⟨p⟩
  obtain ⟨hnd₁, hnd₂⟩ := not_dvd_prime_of_lt hp₁ hp₂ hp₁₂
  have hstay : ∀ {x y : (S₀ᶜ : Set (properCarrier G))},
      ((properPowerGraph G).induce S₀ᶜ).Walk x y →
        x.1.1 ∈ orderSet G p₁ → y.1.1 ∈ orderSet G p₁ := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons a b c hab q' ih =>
      intro ha₁
      have hadj : (powerGraph G).Adj a.1.1 b.1.1 := hab
      have hb12 : b.1.1 ∈ orderSet G p₁ ∪ orderSet G p₂ :=
        mem_orderSet_union_of_properCarrier_mul_primes hp₁ hp₂ hcard b.1
      refine ih (hb12.resolve_right fun hb₂ ↦ ?_)
      rcases (powerGraph_adj_iff_dvd_of_mem_orderSet ha₁ hb₂ hp₁₂.ne).mp hadj with h | h
      · exact hnd₁ h
      · exact hnd₂ h
  have hv₁ : v ∈ orderSet G p₁ := hstay p hu
  exact hp₁₂.ne ((mem_orderSet_iff.mp hv₁).symm.trans (mem_orderSet_iff.mp hv))

private lemma isCyclicVertexCutset_properPowerGraph_empty_of_mul_primes_five_le {G : Type*}
    [Group G] [Finite G] [IsCyclic G] {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ < p₂) (hp₁_ge : 5 ≤ p₁) (hcard : Nat.card G = p₁ * p₂) :
    (properPowerGraph G).IsCyclicVertexCutset (Subtype.val ⁻¹' (∅ : Set G)) := by
  let A' : Set (properCarrier G) := Subtype.val ⁻¹' orderSet G p₁
  let B' : Set (properCarrier G) := Subtype.val ⁻¹' orderSet G p₂
  have hcompl : (A' ∪ B')ᶜ = Subtype.val ⁻¹' (∅ : Set G) := by
    ext z
    simp only [A', B', Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, Set.mem_empty_iff_false,
      iff_false, not_not]
    exact mem_orderSet_union_of_properCarrier_mul_primes hp₁ hp₂ hcard z
  rw [← hcompl]
  have himgA : Subtype.val '' A' = orderSet G p₁ := by
    ext x
    simp only [A', Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨mem_properCarrier_iff.mpr ?_, hx⟩⟩
    rw [mem_orderSet_iff.mp hx, hcard]
    exact ⟨ne_mul_of_pos_of_one_lt hp₁.pos hp₂.one_lt, hp₁.ne_one⟩
  have himgB : Subtype.val '' B' = orderSet G p₂ := by
    ext x
    simp only [B', Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨mem_properCarrier_iff.mpr ?_, hx⟩⟩
    rw [mem_orderSet_iff.mp hx, hcard, mul_comm]
    exact ⟨ne_mul_of_pos_of_one_lt hp₂.pos hp₁.one_lt, hp₂.ne_one⟩
  obtain ⟨hnd₁, hnd₂⟩ := not_dvd_prime_of_lt hp₁ hp₂ hp₁₂
  refine SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy hne
    exact isClique_powerGraph_orderSet p₁ hx hy (Subtype.coe_ne_coe.mpr hne)
  · intro x hx y hy hne
    exact isClique_powerGraph_orderSet p₂ hx hy (Subtype.coe_ne_coe.mpr hne)
  · rw [← Subtype.val_injective.encard_image A', himgA,
      encard_orderSet_eq_totient (hcard ▸ dvd_mul_right p₁ p₂), Nat.totient_prime hp₁]
    exact_mod_cast (show 3 ≤ p₁ - 1 by omega)
  · rw [← Subtype.val_injective.encard_image B', himgB,
      encard_orderSet_eq_totient (hcard ▸ dvd_mul_left p₂ p₁), Nat.totient_prime hp₂]
    exact_mod_cast (show 3 ≤ p₂ - 1 by omega)
  · intro x hx y hy hadj
    rcases (powerGraph_adj_iff_dvd_of_mem_orderSet hx hy hp₁₂.ne).mp hadj with h | h
    · exact hnd₁ h
    · exact hnd₂ h

/-- For every positive integer `n`, every vertex cutset `X` of
`Group.powerGraph (Multiplicative (ZMod n))` contains both `O_n` and `O_1`. -/
theorem orderSet_union_one_subset_of_isVertexCutset_zmod {n : ℕ} (hn : 0 < n)
    {X : Set (Multiplicative (ZMod n))}
    (hX : (powerGraph (Multiplicative (ZMod n))).IsVertexCutset X) :
    orderSet (Multiplicative (ZMod n)) n ∪ orderSet (Multiplicative (ZMod n)) 1 ⊆ X := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (Multiplicative (ZMod n)) := finite_multiplicative_zmod n
  have : IsCyclic (Multiplicative (ZMod n)) := isCyclic_multiplicative_zmod n
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := natCard_multiplicative_zmod
  simpa [hcard] using orderSet_card_union_one_subset_of_isVertexCutset hX

/-- Counterexample on $C_6$ (`Multiplicative (ZMod 6)`): for `X = ∅`, the restriction
`Subtype.val ⁻¹' X = ∅` disconnects `properPowerGraph (Multiplicative (ZMod 6))` into `O_2` and
`O_3`, whereas `∅` is not a vertex cutset of `powerGraph (Multiplicative (ZMod 6))`, showing that
`orderSet G (Nat.card G) ∪ orderSet G 1 ⊆ X` is required in
`isVertexCutset_powerGraph_iff_properPowerGraph`. -/
theorem isVertexCutset_properPowerGraph_empty_zmod_six :
    (properPowerGraph (Multiplicative (ZMod 6))).IsVertexCutset
      (Subtype.val ⁻¹' (∅ : Set (Multiplicative (ZMod 6)))) ∧
      ¬ (powerGraph (Multiplicative (ZMod 6))).IsVertexCutset ∅ := by
  have : Finite (Multiplicative (ZMod 6)) := finite_multiplicative_zmod 6
  have : IsCyclic (Multiplicative (ZMod 6)) := isCyclic_multiplicative_zmod 6
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 2 * 3 := natCard_multiplicative_zmod
  exact ⟨isVertexCutset_properPowerGraph_empty_of_mul_primes Nat.prime_two Nat.prime_three
    (by decide) hcard, not_isVertexCutset_powerGraph_empty⟩

/-- Counterexample on $C_{35}$ (`Multiplicative (ZMod 35)`): for `X = ∅`, the restriction
`Subtype.val ⁻¹' X = ∅` is a cyclic vertex cutset of `properPowerGraph (Multiplicative (ZMod 35))`
(leaving disjoint cliques `O_5` of size `4` and `O_7` of size `6`), whereas `∅` is not a cyclic
vertex cutset of `powerGraph (Multiplicative (ZMod 35))`, showing that
`orderSet G (Nat.card G) ∪ orderSet G 1 ⊆ X` is required in
`isCyclicVertexCutset_powerGraph_iff_properPowerGraph`. -/
theorem isCyclicVertexCutset_properPowerGraph_empty_zmod_thirtyFive :
    (properPowerGraph (Multiplicative (ZMod 35))).IsCyclicVertexCutset
      (Subtype.val ⁻¹' (∅ : Set (Multiplicative (ZMod 35)))) ∧
      ¬ (powerGraph (Multiplicative (ZMod 35))).IsCyclicVertexCutset ∅ := by
  have : Finite (Multiplicative (ZMod 35)) := finite_multiplicative_zmod 35
  have : IsCyclic (Multiplicative (ZMod 35)) := isCyclic_multiplicative_zmod 35
  have hcard : Nat.card (Multiplicative (ZMod 35)) = 5 * 7 := natCard_multiplicative_zmod
  exact ⟨isCyclicVertexCutset_properPowerGraph_empty_of_mul_primes_five_le
    (by decide : Nat.Prime 5) (by decide : Nat.Prime 7) (by decide) (by decide) hcard,
    fun h ↦ not_isVertexCutset_powerGraph_empty h.isVertexCutset⟩

end ZModReductionAndCounterexamples

/-! ### 4. Cyclic Separability Characterization for Finite Cyclic Groups -/

section CyclicSeparabilityHelpers

private lemma not_isCyclicVertexCutset_of_clique_and_small_part {V : Type*} {Γ : SimpleGraph V}
    {T P Q : Set V} (hcov : ∀ v, v ∉ T → v ∈ P ∪ Q) (hP : Γ.IsClique P) (hQ : Q.encard ≤ 2)
    (hnoedge : ∀ u ∈ Q, ∀ v ∈ P, ¬ Γ.Adj u v) :
    ¬ Γ.IsCyclicVertexCutset T := by
  let U : Set (Tᶜ : Set V) := {x | x.1 ∈ P}
  refine SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set (U := U) ?_ ?_
  · intro x hx y hy
    rcases eq_or_ne x y with rfl | hne
    · exact .rfl
    · exact SimpleGraph.Adj.reachable (G := Γ.induce Tᶜ) (hP hx hy (Subtype.coe_ne_coe.mpr hne))
  · intro x hxU
    have hxQ : x.1 ∈ Q := (hcov x.1 x.2).resolve_left hxU
    have hstay : ∀ {a b : (Tᶜ : Set V)}, (Γ.induce Tᶜ).Walk a b → a.1 ∈ Q → b.1 ∈ Q := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons u v w huv q' ih =>
        intro huQ
        have hvPQ : v.1 ∈ P ∪ Q := hcov v.1 v.2
        exact ih (hvPQ.resolve_left fun hvP ↦ hnoedge u.1 huQ v.1 hvP huv)
    have hsub : Subtype.val '' {w : (Tᶜ : Set V) | (Γ.induce Tᶜ).Reachable x w} ⊆ Q := by
      rintro _ ⟨w, ⟨q⟩, rfl⟩
      exact hstay q hxQ
    have hle : {w : (Tᶜ : Set V) | (Γ.induce Tᶜ).Reachable x w}.encard ≤ 2 := by
      rw [← Subtype.val_injective.encard_image]
      exact (Set.encard_le_encard hsub).trans hQ
    exact SimpleGraph.not_exists_isCycle_of_encard_le_two hle

private lemma isClique_powerGraph_orderSet_union {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {c d : ℕ} (hdvd : c ∣ d) :
    (powerGraph G).IsClique (orderSet G c ∪ orderSet G d) := by
  have hchain : IsChain (· ∣ ·) ({c, d} : Set ℕ) := by
    rintro x (rfl | rfl) y (rfl | rfl) hne
    · exact (hne rfl).elim
    · exact Or.inl hdvd
    · exact Or.inr hdvd
    · exact (hne rfl).elim
  have hbi : (⋃ k ∈ ({c, d} : Set ℕ), orderSet G k) = orderSet G c ∪ orderSet G d := by
    simp
  exact hbi ▸ isClique_powerGraph_biUnion_orderSet_of_isChain hchain

private lemma encard_orderSet_union_eq {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {c d : ℕ} (hne : c ≠ d) (hc : c ∣ Nat.card G) (hd : d ∣ Nat.card G) :
    (orderSet G c ∪ orderSet G d).encard = (c.totient + d.totient : ℕ) := by
  rw [Set.encard_union_eq (disjoint_orderSet_of_ne hne), encard_orderSet_eq_totient hc,
    encard_orderSet_eq_totient hd, Nat.cast_add]

private lemma not_powerGraph_adj_of_mem_orderSet {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {c d : ℕ} {x y : G} (hx : x ∈ orderSet G c) (hy : y ∈ orderSet G d)
    (hcd : ¬ c ∣ d) (hdc : ¬ d ∣ c) :
    ¬ (powerGraph G).Adj x y := by
  have hne : c ≠ d := by rintro rfl; exact hcd dvd_rfl
  intro hadj
  rcases (powerGraph_adj_iff_dvd_of_mem_orderSet hx hy hne).mp hadj with h | h
  · exact hcd h
  · exact hdc h

private lemma not_isCyclicallySeparable_of_card_primeFactors_lt_two {G : Type*} [Group G]
    [Finite G] [IsCyclic G] (hlt : (Nat.card G).primeFactors.card < 2) :
    ¬ (powerGraph G).IsCyclicallySeparable := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have htop : powerGraph G = ⊤ := by
    rw [powerGraph_eq_top_iff]
    refine ⟨inferInstance, ?_⟩
    have hcases : (Nat.card G).primeFactors.card = 0 ∨ (Nat.card G).primeFactors.card = 1 := by
      omega
    rcases hcases with h0 | h1
    · left
      rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0
      have hcard1 : Nat.card G = 1 := h0.resolve_left hpos.ne'
      exact (Nat.card_eq_one_iff_unique.mp hcard1).1
    · right
      exact isPrimePow_iff_card_primeFactors_eq_one.mpr h1
  rw [htop]
  exact SimpleGraph.not_isCyclicallySeparable_top

private lemma not_isCyclicallySeparable_of_mul_primes_le_three {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁₂ : p₁ < p₂)
    (hp₁_small : p₁ = 2 ∨ p₁ = 3) (hcard : Nat.card G = p₁ * p₂) :
    ¬ (powerGraph G).IsCyclicallySeparable := by
  rw [isCyclicallySeparable_powerGraph_iff_properPowerGraph, SimpleGraph.isCyclicallySeparable_iff]
  rintro ⟨T, hT⟩
  let P : Set (properCarrier G) := Subtype.val ⁻¹' orderSet G p₂
  let Q : Set (properCarrier G) := Subtype.val ⁻¹' orderSet G p₁
  refine not_isCyclicVertexCutset_of_clique_and_small_part (P := P) (Q := Q) ?_ ?_ ?_ ?_ hT
  · intro v _
    rcases mem_orderSet_union_of_properCarrier_mul_primes hp₁ hp₂ hcard v with hv₁ | hv₂
    · exact Or.inr hv₁
    · exact Or.inl hv₂
  · intro x hx y hy hne
    exact isClique_powerGraph_orderSet p₂ hx hy (Subtype.coe_ne_coe.mpr hne)
  · have hsub : Subtype.val '' Q ⊆ orderSet G p₁ := Set.image_preimage_subset _ _
    have htot : p₁.totient ≤ 2 := by
      rw [Nat.totient_prime hp₁]
      omega
    calc
      Q.encard = (Subtype.val '' Q).encard := (Subtype.val_injective.encard_image Q).symm
      _ ≤ (orderSet G p₁).encard := Set.encard_le_encard hsub
      _ = p₁.totient := encard_orderSet_eq_totient (hcard ▸ dvd_mul_right p₁ p₂)
      _ ≤ 2 := by exact_mod_cast htot
  · intro u hu v hv hadj
    obtain ⟨hnd₁, hnd₂⟩ := not_dvd_prime_of_lt hp₁ hp₂ hp₁₂
    exact not_powerGraph_adj_of_mem_orderSet hu hv hnd₁ hnd₂ hadj

private lemma dvd_twelve_cases {d : ℕ} (hpos : 0 < d) (hdvd : d ∣ 12) (hne1 : d ≠ 1)
    (hne12 : d ≠ 12) : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := by
  have hle : d ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  have hmod : 12 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11
      by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma mem_orderSet_twelve_properCarrier {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 12) (z : properCarrier G) :
    z.1 ∈ orderSet G 2 ∪ orderSet G 3 ∪ orderSet G 4 ∪ orderSet G 6 := by
  obtain ⟨hne12, hne1⟩ := mem_properCarrier_iff.mp z.2
  rw [hcard] at hne12
  have hdvd : orderOf z.1 ∣ 12 := hcard ▸ orderOf_dvd_natCard z.1
  rcases dvd_twelve_cases (orderOf_pos z.1) hdvd hne1 hne12 with h2 | h3 | h4 | h6
  · exact Or.inl (Or.inl (Or.inl h2))
  · exact Or.inl (Or.inl (Or.inr h3))
  · exact Or.inl (Or.inr h4)
  · exact Or.inr h6

private lemma preimage_orderSet_encard_le_two {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {d : ℕ} (hd : d ∣ Nat.card G) (htot : d.totient ≤ 2) :
    ((Subtype.val : properCarrier G → G) ⁻¹' orderSet G d).encard ≤ 2 := by
  let Q : Set (properCarrier G) := Subtype.val ⁻¹' orderSet G d
  calc
    Q.encard = (Subtype.val '' Q).encard := (Subtype.val_injective.encard_image Q).symm
    _ ≤ (orderSet G d).encard := Set.encard_le_encard (Set.image_preimage_subset _ _)
    _ = d.totient := encard_orderSet_eq_totient hd
    _ ≤ 2 := by exact_mod_cast htot

private lemma totient_four_le_two : (4 : ℕ).totient ≤ 2 := by
  have h : (2 ^ 2).totient = 2 := by
    rw [Nat.totient_prime_pow Nat.prime_two (by decide)]
    rfl
  exact h.le

private lemma totient_three_le_two : (3 : ℕ).totient ≤ 2 := by
  rw [Nat.totient_prime Nat.prime_three]

private lemma not_isCyclicallySeparable_of_card_eq_twelve {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hcard : Nat.card G = 12) :
    ¬ (powerGraph G).IsCyclicallySeparable := by
  rw [isCyclicallySeparable_powerGraph_iff_properPowerGraph, SimpleGraph.isCyclicallySeparable_iff]
  rintro ⟨T, hT⟩
  obtain ⟨u₂, hu₂⟩ := orderSet_nonempty_of_dvd (G := G) (hcard ▸ (by decide : 2 ∣ 12))
  have hu₂_prop : u₂ ∈ properCarrier G :=
    mem_properCarrier_iff.mpr ⟨by rw [mem_orderSet_iff.mp hu₂, hcard]; decide,
      by rw [mem_orderSet_iff.mp hu₂]; decide⟩
  let v₂ : properCarrier G := ⟨u₂, hu₂_prop⟩
  have huniq₂ : ∀ w : properCarrier G, w.1 ∈ orderSet G 2 → w = v₂ := by
    intro w hw
    have hcard₂ : (orderSet G 2).ncard = 1 := by
      rw [ncard_orderSet_eq_totient (hcard ▸ (by decide : 2 ∣ 12)),
        Nat.totient_prime Nat.prime_two]
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard₂
    have hw_eq : w.1 = a := by rwa [ha, Set.mem_singleton_iff] at hw
    have hu_eq : u₂ = a := by
      have hu₂' : u₂ ∈ orderSet G 2 := hu₂
      rwa [ha, Set.mem_singleton_iff] at hu₂'
    exact Subtype.ext (hw_eq.trans hu_eq.symm)
  by_cases hv₂T : v₂ ∈ T
  · let P : Set (properCarrier G) := Subtype.val ⁻¹' (orderSet G 3 ∪ orderSet G 6)
    let Q : Set (properCarrier G) := Subtype.val ⁻¹' orderSet G 4
    refine not_isCyclicVertexCutset_of_clique_and_small_part (P := P) (Q := Q) ?_ ?_ ?_ ?_ hT
    · intro w hwT
      rcases mem_orderSet_twelve_properCarrier hcard w with (((hw2 | hw3) | hw4) | hw6)
      · exact (hwT (huniq₂ w hw2 ▸ hv₂T)).elim
      · exact Or.inl (Or.inl hw3)
      · exact Or.inr hw4
      · exact Or.inl (Or.inr hw6)
    · intro x hx y hy hne
      exact isClique_powerGraph_orderSet_union (by decide : 3 ∣ 6) hx hy
        (Subtype.coe_ne_coe.mpr hne)
    · exact preimage_orderSet_encard_le_two (hcard ▸ (by decide : 4 ∣ 12)) totient_four_le_two
    · rintro u hu v (hv3 | hv6) hadj
      · exact not_powerGraph_adj_of_mem_orderSet hu hv3 (by decide) (by decide) hadj
      · exact not_powerGraph_adj_of_mem_orderSet hu hv6 (by decide) (by decide) hadj
  · by_cases hO6 : ∀ w : properCarrier G, w.1 ∈ orderSet G 6 → w ∈ T
    · let P : Set (properCarrier G) := Subtype.val ⁻¹' (orderSet G 2 ∪ orderSet G 4)
      let Q : Set (properCarrier G) := Subtype.val ⁻¹' orderSet G 3
      refine not_isCyclicVertexCutset_of_clique_and_small_part (P := P) (Q := Q) ?_ ?_ ?_ ?_ hT
      · intro w hwT
        rcases mem_orderSet_twelve_properCarrier hcard w with (((hw2 | hw3) | hw4) | hw6)
        · exact Or.inl (Or.inl hw2)
        · exact Or.inr hw3
        · exact Or.inl (Or.inr hw4)
        · exact (hwT (hO6 w hw6)).elim
      · intro x hx y hy hne
        exact isClique_powerGraph_orderSet_union (by decide : 2 ∣ 4) hx hy
          (Subtype.coe_ne_coe.mpr hne)
      · exact preimage_orderSet_encard_le_two (hcard ▸ (by decide : 3 ∣ 12)) totient_three_le_two
      · rintro u hu v (hv2 | hv4) hadj
        · exact not_powerGraph_adj_of_mem_orderSet hu hv2 (by decide) (by decide) hadj
        · exact not_powerGraph_adj_of_mem_orderSet hu hv4 (by decide) (by decide) hadj
    · push Not at hO6
      obtain ⟨w₆, hw₆, hw₆T⟩ := hO6
      apply (SimpleGraph.isVertexCutset_iff _ T).mp hT.isVertexCutset
      let x₂ : (Tᶜ : Set (properCarrier G)) := ⟨v₂, hv₂T⟩
      let x₆ : (Tᶜ : Set (properCarrier G)) := ⟨w₆, hw₆T⟩
      have hadj₂₆ : ((properPowerGraph G).induce Tᶜ).Adj x₂ x₆ :=
        powerGraph_adj_of_mem_orderSet_of_dvd (by decide) (by decide) hu₂ hw₆
      have hreach_x₂ : ∀ z : (Tᶜ : Set (properCarrier G)),
          ((properPowerGraph G).induce Tᶜ).Reachable x₂ z := by
        intro z
        rcases mem_orderSet_twelve_properCarrier hcard z.1 with (((hz2 | hz3) | hz4) | hz6)
        · have heq : z = x₂ := Subtype.ext (huniq₂ z.1 hz2)
          exact heq ▸ .rfl
        · have hadj : ((properPowerGraph G).induce Tᶜ).Adj x₆ z :=
            (powerGraph_adj_of_mem_orderSet_of_dvd (by decide) (by decide) hz3 hw₆).symm
          exact hadj₂₆.reachable.trans hadj.reachable
        · have hadj : ((properPowerGraph G).induce Tᶜ).Adj x₂ z :=
            powerGraph_adj_of_mem_orderSet_of_dvd (by decide) (by decide) hu₂ hz4
          exact hadj.reachable
        · rcases eq_or_ne z x₆ with rfl | hne
          · exact hadj₂₆.reachable
          · have hadj : ((properPowerGraph G).induce Tᶜ).Adj x₆ z :=
              isClique_powerGraph_orderSet 6 hw₆ hz6
                (Subtype.coe_ne_coe.mpr (Subtype.coe_ne_coe.mpr hne.symm))
            exact hadj₂₆.reachable.trans hadj.reachable
      exact fun a b ↦ (hreach_x₂ a).symm.trans (hreach_x₂ b)

private lemma exists_three_primes_of_three_le_card_primeFactors {n : ℕ}
    (h3 : 3 ≤ n.primeFactors.card) :
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      p₁ < p₂ ∧ p₂ < p₃ ∧ p₁ ∣ n ∧ p₂ ∣ n ∧ p₃ ∣ n := by
  set s := n.primeFactors
  have hs₁ : s.Nonempty := Finset.card_pos.mp (by omega)
  let p₁ := s.min' hs₁
  have hp₁s : p₁ ∈ s := Finset.min'_mem s hs₁
  have hcard₁ : 2 ≤ (s.erase p₁).card := by
    rw [Finset.card_erase_of_mem hp₁s]
    omega
  have hs₂ : (s.erase p₁).Nonempty := Finset.card_pos.mp (by omega)
  let p₂ := (s.erase p₁).min' hs₂
  have hp₂e : p₂ ∈ s.erase p₁ := Finset.min'_mem _ hs₂
  have hp₂s : p₂ ∈ s := Finset.mem_of_mem_erase hp₂e
  have hp₁₂ : p₁ < p₂ :=
    lt_of_le_of_ne (Finset.min'_le s p₂ hp₂s) (Finset.ne_of_mem_erase hp₂e).symm
  have hcard₂ : 1 ≤ ((s.erase p₁).erase p₂).card := by
    rw [Finset.card_erase_of_mem hp₂e]
    omega
  obtain ⟨p₃, hp₃e⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase p₁).erase p₂).card)
  have hp₃e₁ : p₃ ∈ s.erase p₁ := Finset.mem_of_mem_erase hp₃e
  have hp₃s : p₃ ∈ s := Finset.mem_of_mem_erase hp₃e₁
  have hp₂₃ : p₂ < p₃ :=
    lt_of_le_of_ne (Finset.min'_le _ p₃ hp₃e₁) (Finset.ne_of_mem_erase hp₃e).symm
  obtain ⟨hp₁, hp₁n, -⟩ := Nat.mem_primeFactors.mp hp₁s
  obtain ⟨hp₂, hp₂n, -⟩ := Nat.mem_primeFactors.mp hp₂s
  obtain ⟨hp₃, hp₃n, -⟩ := Nat.mem_primeFactors.mp hp₃s
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁₂, hp₂₃, hp₁n, hp₂n, hp₃n⟩

private lemma five_le_of_prime_of_three_lt {p : ℕ} (hp : p.Prime) (h : 3 < p) : 5 ≤ p := by
  have hne4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
  omega

private lemma three_le_totient_sum_mul {p₁ p₂ : ℕ} (hp₁ : 2 ≤ p₁) (hp₂ : 3 ≤ p₂) :
    3 ≤ (p₁ - 1) + (p₁ - 1) * (p₂ - 1) := by
  have h1 : 1 ≤ p₁ - 1 := by omega
  have h2 : 2 ≤ p₂ - 1 := by omega
  have hmul : 2 ≤ (p₁ - 1) * (p₂ - 1) := by simpa using Nat.mul_le_mul h1 h2
  omega

private lemma isCyclicallySeparable_of_three_le_card_primeFactors {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (h3 : 3 ≤ (Nat.card G).primeFactors.card) :
    (powerGraph G).IsCyclicallySeparable := by
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁₂, hp₂₃, hp₁n, hp₂n, hp₃n⟩ :=
    exists_three_primes_of_three_le_card_primeFactors h3
  have hp₁_ge : 2 ≤ p₁ := hp₁.two_le
  have hp₂_ge : 3 ≤ p₂ := by omega
  have hp₃_ge : 5 ≤ p₃ := five_le_of_prime_of_three_lt hp₃ (by omega)
  have hcop₁₂ : p₁.Coprime p₂ := (hp₁.coprime_iff_not_dvd).mpr (not_dvd_prime_of_lt hp₁ hp₂ hp₁₂).1
  have hp₁₂n : p₁ * p₂ ∣ Nat.card G := hcop₁₂.mul_dvd_of_dvd_of_dvd hp₁n hp₂n
  have hne₁₂ : p₁ ≠ p₁ * p₂ := ne_mul_of_pos_of_one_lt hp₁.pos hp₂.one_lt
  refine ⟨_, SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique
    (A := orderSet G p₁ ∪ orderSet G (p₁ * p₂)) (B := orderSet G p₃)
    (isClique_powerGraph_orderSet_union (dvd_mul_right p₁ p₂))
    (isClique_powerGraph_orderSet p₃) ?_ ?_ ?_⟩
  · rw [encard_orderSet_union_eq hne₁₂ hp₁n hp₁₂n, Nat.totient_mul hcop₁₂,
      Nat.totient_prime hp₁, Nat.totient_prime hp₂]
    exact_mod_cast three_le_totient_sum_mul hp₁_ge hp₂_ge
  · rw [encard_orderSet_eq_totient hp₃n, Nat.totient_prime hp₃]
    exact_mod_cast (show 3 ≤ p₃ - 1 by omega)
  · rintro a (ha₁ | ha₁₂) b hb₃
    · obtain ⟨hnd₁, hnd₂⟩ := not_dvd_prime_of_lt hp₁ hp₃ (hp₁₂.trans hp₂₃)
      exact not_powerGraph_adj_of_mem_orderSet ha₁ hb₃ hnd₁ hnd₂
    · refine not_powerGraph_adj_of_mem_orderSet ha₁₂ hb₃ ?_ ?_
      · intro hdvd
        exact (not_dvd_prime_of_lt hp₁ hp₃ (hp₁₂.trans hp₂₃)).1 ((dvd_mul_right p₁ p₂).trans hdvd)
      · intro hdvd
        rcases hp₃.dvd_mul.mp hdvd with h | h
        · exact (not_dvd_prime_of_lt hp₁ hp₃ (hp₁₂.trans hp₂₃)).2 h
        · exact (not_dvd_prime_of_lt hp₂ hp₃ hp₂₃).2 h

private lemma exists_prime_pow_mul_of_card_primeFactors_eq_two {n : ℕ} (hn : 0 < n)
    (h2 : n.primeFactors.card = 2) :
    ∃ p₁ p₂ α₁ α₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ 1 ≤ α₁ ∧ 1 ≤ α₂ ∧
      n = p₁ ^ α₁ * p₂ ^ α₂ := by
  set s := n.primeFactors
  have hs₁ : s.Nonempty := Finset.card_pos.mp (by omega)
  let p₁ := s.min' hs₁
  have hp₁s : p₁ ∈ s := Finset.min'_mem s hs₁
  have hcard₁ : (s.erase p₁).card = 1 := by
    rw [Finset.card_erase_of_mem hp₁s, h2]
  obtain ⟨p₂, hp₂eq⟩ := Finset.card_eq_one.mp hcard₁
  have hp₂e : p₂ ∈ s.erase p₁ := hp₂eq ▸ Finset.mem_singleton_self p₂
  have hp₂s : p₂ ∈ s := Finset.mem_of_mem_erase hp₂e
  have hp₁₂ : p₁ < p₂ :=
    lt_of_le_of_ne (Finset.min'_le s p₂ hp₂s) (Finset.ne_of_mem_erase hp₂e).symm
  have hs_pair : n.primeFactors = {p₁, p₂} := by
    change s = {p₁, p₂}
    rw [← Finset.insert_erase hp₁s, hp₂eq]
  obtain ⟨hp₁, -, -⟩ := Nat.mem_primeFactors.mp hp₁s
  obtain ⟨hp₂, -, -⟩ := Nat.mem_primeFactors.mp hp₂s
  have hα₁ : 1 ≤ n.factorization p₁ := by
    have hmem : p₁ ∈ n.factorization.support := by rwa [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have hα₂ : 1 ≤ n.factorization p₂ := by
    have hmem : p₂ ∈ n.factorization.support := by rwa [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have hprod : n = p₁ ^ n.factorization p₁ * p₂ ^ n.factorization p₂ := by
    have hf := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod, Nat.support_factorization, hs_pair, Finset.prod_pair hp₁₂.ne] at hf
    exact hf.symm
  exact ⟨p₁, p₂, n.factorization p₁, n.factorization p₂, hp₁, hp₂, hp₁₂, hα₁, hα₂, hprod⟩

private lemma isCyclicallySeparable_two_primes_five_le {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p₁ p₂ α₁ α₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁₂ : p₁ < p₂)
    (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) (hp₁_ge : 5 ≤ p₁)
    (hcard : Nat.card G = p₁ ^ α₁ * p₂ ^ α₂) :
    (powerGraph G).IsCyclicallySeparable := by
  have hp₁n : p₁ ∣ Nat.card G :=
    hcard ▸ (dvd_pow_self p₁ (by omega)).trans (dvd_mul_right _ _)
  have hp₂n : p₂ ∣ Nat.card G :=
    hcard ▸ (dvd_pow_self p₂ (by omega)).trans (dvd_mul_left _ _)
  obtain ⟨hnd₁, hnd₂⟩ := not_dvd_prime_of_lt hp₁ hp₂ hp₁₂
  refine ⟨_, SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique
    (A := orderSet G p₁) (B := orderSet G p₂)
    (isClique_powerGraph_orderSet p₁) (isClique_powerGraph_orderSet p₂) ?_ ?_ ?_⟩
  · rw [encard_orderSet_eq_totient hp₁n, Nat.totient_prime hp₁]
    exact_mod_cast (show 3 ≤ p₁ - 1 by omega)
  · rw [encard_orderSet_eq_totient hp₂n, Nat.totient_prime hp₂]
    exact_mod_cast (show 3 ≤ p₂ - 1 by omega)
  · exact fun _ ha _ hb ↦ not_powerGraph_adj_of_mem_orderSet ha hb hnd₁ hnd₂

private lemma isCyclicallySeparable_two_primes_two_le_exp_right {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p₁ p₂ α₁ α₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁₂ : p₁ < p₂)
    (hα₁ : 1 ≤ α₁) (hα₂ : 2 ≤ α₂) (hcard : Nat.card G = p₁ ^ α₁ * p₂ ^ α₂) :
    (powerGraph G).IsCyclicallySeparable := by
  have hp₁_ge : 2 ≤ p₁ := hp₁.two_le
  have hp₂_ge : 3 ≤ p₂ := by omega
  obtain ⟨hnd₁, hnd₂⟩ := not_dvd_prime_of_lt hp₁ hp₂ hp₁₂
  have hcop : p₁.Coprime p₂ := (hp₁.coprime_iff_not_dvd).mpr hnd₁
  have hp₁n : p₁ ∣ Nat.card G :=
    hcard ▸ (dvd_pow_self p₁ (by omega)).trans (dvd_mul_right _ _)
  have hp₁₂n : p₁ * p₂ ∣ Nat.card G :=
    hcard ▸ mul_dvd_mul (dvd_pow_self p₁ (by omega)) (dvd_pow_self p₂ (by omega))
  have hp₂pow_n : p₂ ^ α₂ ∣ Nat.card G := hcard ▸ dvd_mul_left _ _
  have hne₁₂ : p₁ ≠ p₁ * p₂ := ne_mul_of_pos_of_one_lt hp₁.pos hp₂.one_lt
  refine ⟨_, SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique
    (A := orderSet G p₁ ∪ orderSet G (p₁ * p₂)) (B := orderSet G (p₂ ^ α₂))
    (isClique_powerGraph_orderSet_union (dvd_mul_right p₁ p₂))
    (isClique_powerGraph_orderSet (p₂ ^ α₂)) ?_ ?_ ?_⟩
  · rw [encard_orderSet_union_eq hne₁₂ hp₁n hp₁₂n, Nat.totient_mul hcop,
      Nat.totient_prime hp₁, Nat.totient_prime hp₂]
    exact_mod_cast three_le_totient_sum_mul hp₁_ge hp₂_ge
  · rw [encard_orderSet_eq_totient hp₂pow_n, Nat.totient_prime_pow hp₂ (by omega)]
    have hpow : 3 ≤ p₂ ^ (α₂ - 1) := calc
      3 ≤ p₂ ^ 1 := by simpa using hp₂_ge
      _ ≤ p₂ ^ (α₂ - 1) := Nat.pow_le_pow_right hp₂.pos (by omega)
    have hmul : 6 ≤ p₂ ^ (α₂ - 1) * (p₂ - 1) :=
      Nat.mul_le_mul hpow (show 2 ≤ p₂ - 1 by omega)
    exact_mod_cast (show 3 ≤ p₂ ^ (α₂ - 1) * (p₂ - 1) by omega)
  · rintro a (ha₁ | ha₁₂) b hb
    · refine not_powerGraph_adj_of_mem_orderSet ha₁ hb
        (fun h ↦ hnd₁ (hp₁.dvd_of_dvd_pow h))
        (fun h ↦ hnd₂ ((dvd_pow_self p₂ (by omega)).trans h))
    · refine not_powerGraph_adj_of_mem_orderSet ha₁₂ hb
        (fun h ↦ hnd₁ (hp₁.dvd_of_dvd_pow ((dvd_mul_right p₁ p₂).trans h))) ?_
      intro h
      have hsq : p₂ * p₂ ∣ p₁ * p₂ := by
        simpa [sq] using (Nat.pow_dvd_pow p₂ hα₂).trans h
      exact hnd₂ (Nat.dvd_of_mul_dvd_mul_right hp₂.pos hsq)

private lemma isCyclicallySeparable_two_primes_sq_left {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁₂ : p₁ < p₂)
    (hp₁_small : p₁ = 2 ∨ p₁ = 3) (hne12 : Nat.card G ≠ 12)
    (hcard : Nat.card G = p₁ ^ 2 * p₂) :
    (powerGraph G).IsCyclicallySeparable := by
  have hp₂_ge : 5 ≤ p₂ := by
    have hne3 : p₂ ≠ 3 := by
      rintro rfl
      rcases hp₁_small with rfl | rfl
      · exact hne12 (by omega)
      · omega
    exact five_le_of_prime_of_three_lt hp₂ (by omega)
  obtain ⟨hnd₁, hnd₂⟩ := not_dvd_prime_of_lt hp₁ hp₂ hp₁₂
  have hp₁_ge : 2 ≤ p₁ := hp₁.two_le
  have hp₁n : p₁ ∣ Nat.card G :=
    hcard ▸ (dvd_pow_self p₁ (by decide)).trans (dvd_mul_right _ _)
  have hp₁sq_n : p₁ ^ 2 ∣ Nat.card G := hcard ▸ dvd_mul_right _ _
  have hp₂n : p₂ ∣ Nat.card G := hcard ▸ dvd_mul_left _ _
  have hne_sq : p₁ ≠ p₁ ^ 2 := by
    rw [sq]
    exact ne_mul_of_pos_of_one_lt hp₁.pos hp₁.one_lt
  refine ⟨_, SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique
    (A := orderSet G p₁ ∪ orderSet G (p₁ ^ 2)) (B := orderSet G p₂)
    (isClique_powerGraph_orderSet_union (by simp [sq]))
    (isClique_powerGraph_orderSet p₂) ?_ ?_ ?_⟩
  · rw [encard_orderSet_union_eq hne_sq hp₁n hp₁sq_n, Nat.totient_prime hp₁,
      Nat.totient_prime_pow hp₁ (by decide)]
    have hmul : 2 ≤ p₁ ^ 1 * (p₁ - 1) := by
      rw [pow_one]
      simpa using Nat.mul_le_mul hp₁_ge (show 1 ≤ p₁ - 1 by omega)
    exact_mod_cast (show 3 ≤ (p₁ - 1) + p₁ ^ 1 * (p₁ - 1) by omega)
  · rw [encard_orderSet_eq_totient hp₂n, Nat.totient_prime hp₂]
    exact_mod_cast (show 3 ≤ p₂ - 1 by omega)
  · rintro a (ha₁ | hasq) b hb
    · exact not_powerGraph_adj_of_mem_orderSet ha₁ hb hnd₁ hnd₂
    · exact not_powerGraph_adj_of_mem_orderSet hasq hb
        (fun h ↦ hnd₁ ((dvd_pow_self p₁ (by decide)).trans h))
        (fun h ↦ hnd₂ (hp₂.dvd_of_dvd_pow h))

private lemma isCyclicallySeparable_two_primes_three_le_exp_left {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p₁ p₂ α₁ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁₂ : p₁ < p₂)
    (hα₁ : 3 ≤ α₁) (hcard : Nat.card G = p₁ ^ α₁ * p₂) :
    (powerGraph G).IsCyclicallySeparable := by
  have hp₁_ge : 2 ≤ p₁ := hp₁.two_le
  have hp₂_ge : 3 ≤ p₂ := by omega
  obtain ⟨hnd₁, hnd₂⟩ := not_dvd_prime_of_lt hp₁ hp₂ hp₁₂
  have hcop : p₁.Coprime p₂ := (hp₁.coprime_iff_not_dvd).mpr hnd₁
  have hp₁pow_n : p₁ ^ α₁ ∣ Nat.card G := hcard ▸ dvd_mul_right _ _
  have hp₂n : p₂ ∣ Nat.card G := hcard ▸ dvd_mul_left _ _
  have hp₁₂n : p₁ * p₂ ∣ Nat.card G :=
    hcard ▸ mul_dvd_mul_right (dvd_pow_self p₁ (by omega)) p₂
  have hne₂ : p₂ ≠ p₁ * p₂ := by
    rw [mul_comm]
    exact ne_mul_of_pos_of_one_lt hp₂.pos hp₁.one_lt
  refine ⟨_, SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique
    (A := orderSet G (p₁ ^ α₁)) (B := orderSet G p₂ ∪ orderSet G (p₁ * p₂))
    (isClique_powerGraph_orderSet (p₁ ^ α₁))
    (isClique_powerGraph_orderSet_union (dvd_mul_left p₂ p₁)) ?_ ?_ ?_⟩
  · rw [encard_orderSet_eq_totient hp₁pow_n, Nat.totient_prime_pow hp₁ (by omega)]
    have hpow : 4 ≤ p₁ ^ (α₁ - 1) := calc
      4 = 2 ^ 2 := by decide
      _ ≤ p₁ ^ 2 := Nat.pow_le_pow_left hp₁_ge 2
      _ ≤ p₁ ^ (α₁ - 1) := Nat.pow_le_pow_right hp₁.pos (by omega)
    have hmul : 4 ≤ p₁ ^ (α₁ - 1) * (p₁ - 1) := by
      simpa using Nat.mul_le_mul hpow (show 1 ≤ p₁ - 1 by omega)
    exact_mod_cast (show 3 ≤ p₁ ^ (α₁ - 1) * (p₁ - 1) by omega)
  · rw [encard_orderSet_union_eq hne₂ hp₂n hp₁₂n, Nat.totient_mul hcop,
      Nat.totient_prime hp₁, Nat.totient_prime hp₂]
    have hmul : 2 ≤ (p₁ - 1) * (p₂ - 1) := by
      simpa using Nat.mul_le_mul (show 1 ≤ p₁ - 1 by omega) (show 2 ≤ p₂ - 1 by omega)
    exact_mod_cast (show 3 ≤ (p₂ - 1) + (p₁ - 1) * (p₂ - 1) by omega)
  · rintro a ha b (hb₂ | hb₁₂)
    · exact not_powerGraph_adj_of_mem_orderSet ha hb₂
        (fun h ↦ hnd₁ ((dvd_pow_self p₁ (by omega)).trans h))
        (fun h ↦ hnd₂ (hp₂.dvd_of_dvd_pow h))
    · refine not_powerGraph_adj_of_mem_orderSet ha hb₁₂ ?_
        (fun h ↦ hnd₂ (hp₂.dvd_of_dvd_pow ((dvd_mul_left p₂ p₁).trans h)))
      intro h
      have hsq : p₁ * p₁ ∣ p₁ * p₂ := by
        simpa [sq] using (Nat.pow_dvd_pow p₁ (by omega : 2 ≤ α₁)).trans h
      exact hnd₁ (Nat.dvd_of_mul_dvd_mul_left hp₁.pos hsq)

end CyclicSeparabilityHelpers

section CyclicSeparabilityMain

/-- Graph isomorphism preserves and reflects cyclic separability (Lemma 2.1). -/
theorem isCyclicallySeparable_iff_of_iso {V W : Type*} {Γ₁ : SimpleGraph V}
    {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) :
    Γ₁.IsCyclicallySeparable ↔ Γ₂.IsCyclicallySeparable :=
  e.isCyclicallySeparable_iff.symm

/-- For any finite cyclic group `G`, `Group.powerGraph G` is cyclically separable if and only if
`Nat.card G` has at least two distinct prime factors, `Nat.card G ≠ p₁ * p₂` for any primes
`p₁ < p₂` with `p₁ ∈ {2, 3}`, and `Nat.card G ≠ 12`. -/
theorem isCyclicallySeparable_powerGraph_iff_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] :
    (powerGraph G).IsCyclicallySeparable ↔
      2 ≤ (Nat.card G).primeFactors.card ∧
      (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ < p₂ → (p₁ = 2 ∨ p₁ = 3) →
        Nat.card G ≠ p₁ * p₂) ∧
      Nat.card G ≠ 12 := by
  constructor
  · intro hsep
    refine ⟨?_, ?_, ?_⟩
    · by_contra! hlt
      exact not_isCyclicallySeparable_of_card_primeFactors_lt_two hlt hsep
    · intro p₁ p₂ hp₁ hp₂ hp₁₂ hp₁_small hcard
      exact not_isCyclicallySeparable_of_mul_primes_le_three hp₁ hp₂ hp₁₂ hp₁_small hcard hsep
    · intro h12
      exact not_isCyclicallySeparable_of_card_eq_twelve h12 hsep
  · rintro ⟨h2, hnot_pq, hne12⟩
    rcases lt_or_eq_of_le h2 with h3 | heq2
    · exact isCyclicallySeparable_of_three_le_card_primeFactors h3
    · obtain ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁₂, hα₁, hα₂, hcard⟩ :=
        exists_prime_pow_mul_of_card_primeFactors_eq_two Nat.card_pos heq2.symm
      by_cases hp₁_small : p₁ = 2 ∨ p₁ = 3
      · rcases eq_or_lt_of_le hα₂ with rfl | hα₂_ge2
        · have hα₁_ne1 : α₁ ≠ 1 := fun h1 ↦
            hnot_pq p₁ p₂ hp₁ hp₂ hp₁₂ hp₁_small (by simpa [h1] using hcard)
          have hα₁_ge2 : 2 ≤ α₁ := by omega
          rcases eq_or_lt_of_le hα₁_ge2 with rfl | hα₁_ge3
          · exact isCyclicallySeparable_two_primes_sq_left hp₁ hp₂ hp₁₂ hp₁_small hne12
              (by simpa using hcard)
          · exact isCyclicallySeparable_two_primes_three_le_exp_left hp₁ hp₂ hp₁₂ hα₁_ge3
              (by simpa using hcard)
        · exact isCyclicallySeparable_two_primes_two_le_exp_right hp₁ hp₂ hp₁₂ hα₁ hα₂_ge2 hcard
      · have hp₁_ge5 : 5 ≤ p₁ := by
          have hp₁_ge2 : 2 ≤ p₁ := hp₁.two_le
          have hp₁_ne4 : p₁ ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp₁ (by decide)
          omega
        exact isCyclicallySeparable_two_primes_five_le hp₁ hp₂ hp₁₂ hα₁ hα₂ hp₁_ge5 hcard

/-- Equivalent formulation of `isCyclicallySeparable_powerGraph_iff_of_isCyclic` writing the
small-prime condition as `p₁ ≤ 3`. -/
theorem isCyclicallySeparable_powerGraph_iff_of_isCyclic' {G : Type*} [Group G] [Finite G]
    [IsCyclic G] :
    (powerGraph G).IsCyclicallySeparable ↔
      2 ≤ (Nat.card G).primeFactors.card ∧
      (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ < p₂ → p₁ ≤ 3 → Nat.card G ≠ p₁ * p₂) ∧
      Nat.card G ≠ 12 := by
  rw [isCyclicallySeparable_powerGraph_iff_of_isCyclic]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall_congr' fun p₁ ↦ forall_congr' fun p₂ ↦ imp_congr_right fun hp₁ ↦ ?_
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hp₁_ge : 2 ≤ p₁ := hp₁.two_le
  exact imp_congr_left (by omega)

/-- For every positive integer `n`, the power graph `Group.powerGraph (Multiplicative (ZMod n))`
of the cyclic group of order `n` is cyclically separable if and only if `n` has at least two
distinct prime factors, `n ≠ p₁ * p₂` for any primes `p₁ < p₂` with `p₁ ∈ {2, 3}`, and
`n ≠ 12`. -/
theorem isCyclicallySeparable_powerGraph_zmod_iff {n : ℕ} (hn : 0 < n) :
    (powerGraph (Multiplicative (ZMod n))).IsCyclicallySeparable ↔
      2 ≤ n.primeFactors.card ∧
      (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ < p₂ → (p₁ = 2 ∨ p₁ = 3) → n ≠ p₁ * p₂) ∧
      n ≠ 12 := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (Multiplicative (ZMod n)) := finite_multiplicative_zmod n
  have : IsCyclic (Multiplicative (ZMod n)) := isCyclic_multiplicative_zmod n
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := natCard_multiplicative_zmod
  simpa [hcard] using
    isCyclicallySeparable_powerGraph_iff_of_isCyclic (G := Multiplicative (ZMod n))

/-- Equivalent formulation of `isCyclicallySeparable_powerGraph_zmod_iff` writing the
small-prime condition as `p₁ ≤ 3`. -/
theorem isCyclicallySeparable_powerGraph_zmod_iff' {n : ℕ} (hn : 0 < n) :
    (powerGraph (Multiplicative (ZMod n))).IsCyclicallySeparable ↔
      2 ≤ n.primeFactors.card ∧
      (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ < p₂ → p₁ ≤ 3 → n ≠ p₁ * p₂) ∧
      n ≠ 12 := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (Multiplicative (ZMod n)) := finite_multiplicative_zmod n
  have : IsCyclic (Multiplicative (ZMod n)) := isCyclic_multiplicative_zmod n
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := natCard_multiplicative_zmod
  simpa [hcard] using
    isCyclicallySeparable_powerGraph_iff_of_isCyclic' (G := Multiplicative (ZMod n))

end CyclicSeparabilityMain

end Papers.arxiv_2504_00571
