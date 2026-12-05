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
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cyclic Separability and Connectivity of Power Graphs of Dicyclic Groups

This module formalizes the dicyclic (generalized quaternion) group part of Section 2.2
("Noncyclic groups") of Ramesh Prasad Panda, *On finite groups whose power graphs satisfy certain
connectivity conditions* (`arXiv:2504.00571v1`), analyzing the power graphs of dicyclic groups
$Q_{4n}$ (`QuaternionGroup n`):

1. **Dicyclic subgroup and power-graph structure**: proves `(xa i) ^ 3 = xa (n + i)`
   (`quaternion_xa_pow_three`), the order-$4$ cyclic subgroup identities
   `quaternion_mem_zpowers_xa_iff`, `quaternion_coe_zpowers_xa`, and
   `quaternion_zpowers_xa_eq_zpowers_xa_add`, the covering decomposition
   `quaternion_univ_eq_rotations_union_iUnion_zpowers_xa`, maximality of
   `Subgroup.zpowers (xa i)` (`quaternion_isMaximalCyclicSubgroup_zpowers_xa`), and the open
   neighborhood formula `quaternion_neighborSet_powerGraph_xa`.
2. **Cyclic separability of dicyclic power graphs**: provides a compiling counterexample on $Q_{20}$
   (`isCyclicallySeparable_powerGraph_quaternionGroup_five`), explicitly disproves the literal
   statement of `\label{thmdicyclic}` (`not_literal_thmdicyclic`), and proves the sharp
   characterizations `isCyclicallySeparable_powerGraph_quaternionGroup_iff_of_two_le` and
   `isCyclicallySeparable_powerGraph_quaternionGroup_iff` ($\mathcal{P}(Q_{4n})$ is cyclically
   separable iff $n$ is not a power of $2$, $n \neq 3$, and $n \neq 6$).
3. **Strict separation $\kappa(\mathcal{P}(Q_{4n})) \neq c\kappa(\mathcal{P}(Q_{4n}))$**: proves
   that `{1, a n}` is a vertex cutset (`isVertexCutset_powerGraph_quaternionGroup_one_a`),
   $\kappa(\mathcal{P}(Q_{4n})) = 2$ (`vertexConnectivity_powerGraph_quaternionGroup`), and
   $\kappa(\mathcal{P}(Q_{4n})) \neq c\kappa(\mathcal{P}(Q_{4n}))$
   (`vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_quaternionGroup`), alongside
   concrete witnesses on `QuaternionGroup 3`, `4`, `6`, and `9`.

All results are proved under standard Lean axioms.

## Main declarations

- **Dicyclic structure**: `quaternion_xa_pow_three`, `quaternion_mem_zpowers_xa_iff`,
  `quaternion_coe_zpowers_xa`, `quaternion_zpowers_xa_eq_zpowers_xa_add`,
  `quaternion_univ_eq_rotations_union_iUnion_zpowers_xa`,
  `quaternion_isMaximalCyclicSubgroup_zpowers_xa`, `quaternion_neighborSet_powerGraph_xa`.
- **Cyclic separability and disproof**:
  `isCyclicallySeparable_powerGraph_quaternionGroup_iff_of_two_le`,
  `isCyclicallySeparable_powerGraph_quaternionGroup_iff`,
  `isCyclicallySeparable_powerGraph_quaternionGroup_five`, `not_literal_thmdicyclic`.
- **Connectivity separation and witnesses**:
  `isVertexCutset_powerGraph_quaternionGroup_one_a`,
  `vertexConnectivity_powerGraph_quaternionGroup`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_quaternionGroup`,
  `not_isCyclicallySeparable_powerGraph_quaternionGroup_three`,
  `not_isCyclicallySeparable_powerGraph_quaternionGroup_four`,
  `not_isCyclicallySeparable_powerGraph_quaternionGroup_six`,
  `isCyclicallySeparable_powerGraph_quaternionGroup_nine`.

## Source correspondence

Section 2.2 (`arXiv:2504.00571v1`, `main.tex` lines 622–685): `\label{DicyclicEq}`,
`\label{EqQn2}` (`quaternion_coe_zpowers_xa`,
`quaternion_univ_eq_rotations_union_iUnion_zpowers_xa`), disproof and repair of Theorem 2.12
`\label{thmdicyclic}` (`isCyclicallySeparable_powerGraph_quaternionGroup_five`,
`not_literal_thmdicyclic`, `isCyclicallySeparable_powerGraph_quaternionGroup_iff`), and the
dicyclic part of Theorem 2.13 ($\kappa(\mathcal{P}(Q_{4n})) = 2 \neq c\kappa(\mathcal{P}(Q_{4n}))$,
`vertexConnectivity_powerGraph_quaternionGroup`,
`vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_quaternionGroup`).

## Formalization notes

In `arXiv:2504.00571v1` (`\label{thmdicyclic}`, lines 640–665), condition (ii) is stated as "$n$ is
not a prime number" because line 662 treats the involution $a^n$ as adjacent to every vertex of
$\mathcal{P}(Q_{4n})$, whereas $a^n$ is non-adjacent to rotations of odd order greater than $1$.
For any prime $p \ge 5$, the $(p - 1)$-clique of order-$p$ rotations and the $3$-clique
$\{a^p, b, a^p b\}$ have no edges between them, making $\mathcal{P}(Q_{4p})$ cyclically separable
(`isCyclicallySeparable_powerGraph_quaternionGroup_five`, `not_literal_thmdicyclic`). Replacing
condition (ii) by "$n \neq 3$" gives the exact characterization proved in
`isCyclicallySeparable_powerGraph_quaternionGroup_iff`.
See `Papers/arxiv_2504_00571/README.md`.
-/

public section

namespace Papers.arxiv_2504_00571

open scoped SimpleGraph

/-! ### 1. Dicyclic Group Subgroup and Power-Graph Structure -/

section DicyclicStructure

variable {n : ℕ}

private lemma natCast_add_self_eq_zero (n : ℕ) : (n : ZMod (2 * n)) + n = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

private lemma sub_natCast_eq_natCast_add (i : ZMod (2 * n)) :
    i - (n : ZMod (2 * n)) = (n : ZMod (2 * n)) + i := by
  rw [sub_eq_iff_eq_add, add_assoc, add_comm i, ← add_assoc, natCast_add_self_eq_zero, zero_add]

/-- For every `i : ZMod (2 * n)`, cubing `QuaternionGroup.xa i` shifts the rotation index by
`n`. -/
theorem quaternion_xa_pow_three (i : ZMod (2 * n)) :
    QuaternionGroup.xa i ^ 3 = QuaternionGroup.xa ((n : ZMod (2 * n)) + i) := by
  calc
    QuaternionGroup.xa i ^ 3 = QuaternionGroup.xa i ^ 2 * QuaternionGroup.xa i :=
      pow_succ (QuaternionGroup.xa i) 2
    _ = QuaternionGroup.a n * QuaternionGroup.xa i := by rw [QuaternionGroup.xa_sq]
    _ = QuaternionGroup.xa (i - (n : ZMod (2 * n))) :=
      QuaternionGroup.a_mul_xa (n : ZMod (2 * n)) i
    _ = QuaternionGroup.xa ((n : ZMod (2 * n)) + i) := by rw [sub_natCast_eq_natCast_add]

/-- Membership characterization for the cyclic subgroup generated by `QuaternionGroup.xa i`. -/
theorem quaternion_mem_zpowers_xa_iff {i : ZMod (2 * n)} {g : QuaternionGroup n} :
    g ∈ Subgroup.zpowers (QuaternionGroup.xa i) ↔
      g = 1 ∨ g = QuaternionGroup.xa i ∨ g = QuaternionGroup.a n ∨
        g = QuaternionGroup.xa ((n : ZMod (2 * n)) + i) := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have h4 : (QuaternionGroup.xa i) ^ (4 : ℤ) = 1 := by
      exact_mod_cast QuaternionGroup.xa_pow_four i
    have hk : k = 4 * (k / 4) + k % 4 := by omega
    have hmod : (QuaternionGroup.xa i) ^ k = (QuaternionGroup.xa i) ^ (k % 4) := by
      conv_lhs => rw [hk]
      rw [zpow_add, zpow_mul, h4, one_zpow, one_mul]
    rw [hmod]
    have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
    have hlt : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
    · left; rw [h]; rfl
    · right; left; rw [h]; exact zpow_one _
    · right; right; left; rw [h]; exact_mod_cast QuaternionGroup.xa_sq i
    · right; right; right; rw [h]; exact_mod_cast quaternion_xa_pow_three i
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, zpow_zero _⟩, ⟨1, zpow_one _⟩, ⟨2, by exact_mod_cast QuaternionGroup.xa_sq i⟩,
      ⟨3, by exact_mod_cast quaternion_xa_pow_three i⟩]

/-- The underlying set of `Subgroup.zpowers (QuaternionGroup.xa i)` is
`{1, xa i, a n, xa (n + i)}`. -/
theorem quaternion_coe_zpowers_xa (i : ZMod (2 * n)) :
    (Subgroup.zpowers (QuaternionGroup.xa i) : Set (QuaternionGroup n)) =
      {1, QuaternionGroup.xa i, QuaternionGroup.a n,
        QuaternionGroup.xa ((n : ZMod (2 * n)) + i)} := by
  ext g; simp [quaternion_mem_zpowers_xa_iff]

/-- In `QuaternionGroup n`, `xa i` and `xa (n + i)` generate the same cyclic subgroup. -/
theorem quaternion_zpowers_xa_eq_zpowers_xa_add (i : ZMod (2 * n)) :
    Subgroup.zpowers (QuaternionGroup.xa i) =
      Subgroup.zpowers (QuaternionGroup.xa ((n : ZMod (2 * n)) + i)) := by
  refine le_antisymm (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
  · rw [quaternion_mem_zpowers_xa_iff, ← add_assoc, natCast_add_self_eq_zero, zero_add]
    exact Or.inr (Or.inr (Or.inr rfl))
  · rw [quaternion_mem_zpowers_xa_iff]; exact Or.inr (Or.inr (Or.inr rfl))

/-- Every element of `QuaternionGroup n` belongs either to the rotation subgroup
`TauCeti.quaternionRotations n` or to one of the cyclic subgroups
`Subgroup.zpowers (QuaternionGroup.xa i)`. -/
theorem quaternion_univ_eq_rotations_union_iUnion_zpowers_xa (n : ℕ) :
    (Set.univ : Set (QuaternionGroup n)) =
      (TauCeti.quaternionRotations n : Set (QuaternionGroup n)) ∪
        ⋃ i : ZMod (2 * n),
          (Subgroup.zpowers (QuaternionGroup.xa i) : Set (QuaternionGroup n)) := by
  ext g
  simp only [Set.mem_univ, Set.mem_union, SetLike.mem_coe, Set.mem_iUnion, true_iff]
  rcases g with i | i
  · exact Or.inl (TauCeti.a_mem_quaternionRotations i)
  · exact Or.inr ⟨i, Subgroup.mem_zpowers _⟩

/-- For every `n : ℕ` and `i : ZMod (2 * n)`, `Subgroup.zpowers (QuaternionGroup.xa i)` is a
maximal cyclic subgroup of `QuaternionGroup n`. -/
theorem quaternion_isMaximalCyclicSubgroup_zpowers_xa (i : ZMod (2 * n)) :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers (QuaternionGroup.xa i)) := by
  refine Group.isMaximalCyclicSubgroup_iff.mpr ⟨Subgroup.isCyclic_zpowers _, fun K hK hle ↦ ?_⟩
  obtain ⟨y, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  have hmem : QuaternionGroup.xa i ∈ Subgroup.zpowers y := hle (Subgroup.mem_zpowers _)
  rcases y with j | j
  · have hrot : Subgroup.zpowers (QuaternionGroup.a j) ≤ TauCeti.quaternionRotations n :=
      Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations j)
    exact (TauCeti.xa_notMem_quaternionRotations i (hrot hmem)).elim
  · rcases quaternion_mem_zpowers_xa_iff.mp hmem with h1 | heq | han | hadd
    · rw [QuaternionGroup.one_def] at h1; exact (nomatch h1)
    · rw [heq]
    · exact (nomatch han)
    · rw [hadd, ← quaternion_zpowers_xa_eq_zpowers_xa_add]

private lemma natCast_n_ne_zero [NeZero n] : (n : ZMod (2 * n)) ≠ 0 := by
  have hpos : 0 < n := NeZero.pos n
  have hlt : n < 2 * n := by omega
  intro h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  exact NeZero.ne n hval

private lemma orderOf_a_natCast_self [NeZero n] :
    orderOf (QuaternionGroup.a (n : ZMod (2 * n))) = 2 := by
  have hpos : 0 < n := NeZero.pos n
  have hlt : n < 2 * n := by omega
  rw [QuaternionGroup.orderOf_a, ZMod.val_natCast_of_lt hlt,
    Nat.gcd_eq_right ⟨2, by ring⟩, Nat.mul_div_cancel _ hpos]

private lemma a_natCast_ne_one [NeZero n] : QuaternionGroup.a (n : ZMod (2 * n)) ≠ 1 := by
  rw [QuaternionGroup.one_def, ne_eq, QuaternionGroup.a.injEq]
  exact natCast_n_ne_zero

/-- For nonzero `n`, the open neighborhood of `QuaternionGroup.xa i` in
`Group.powerGraph (QuaternionGroup n)` is `{1, QuaternionGroup.a n, QuaternionGroup.xa (n + i)}`.
-/
theorem quaternion_neighborSet_powerGraph_xa [NeZero n] (i : ZMod (2 * n)) :
    (Group.powerGraph (QuaternionGroup n)).neighborSet (QuaternionGroup.xa i) =
      {1, QuaternionGroup.a n, QuaternionGroup.xa ((n : ZMod (2 * n)) + i)} := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hadj
    have hmem : y ∈ Subgroup.zpowers (QuaternionGroup.xa i) :=
      Group.mem_zpowers_of_isMaximalCyclicSubgroup_of_enhancedPowerGraph_adj
        (quaternion_isMaximalCyclicSubgroup_zpowers_xa i)
        (Group.powerGraph_le_enhancedPowerGraph _ hadj)
    rcases quaternion_mem_zpowers_xa_iff.mp hmem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hadj.1 rfl).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · refine Group.powerGraph_adj_one_right.mpr ?_
      rw [QuaternionGroup.one_def]
      exact fun h ↦ (nomatch h)
    · exact Group.powerGraph_adj.mpr ⟨fun h ↦ (nomatch h),
        Or.inr (quaternion_mem_zpowers_xa_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · refine Group.powerGraph_adj.mpr ⟨?_,
        Or.inr (quaternion_mem_zpowers_xa_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))⟩
      intro h
      have h' := congrArg (· - i) (QuaternionGroup.xa.inj h.symm)
      simp only [add_sub_cancel_right, sub_self] at h'
      exact natCast_n_ne_zero h'

end DicyclicStructure

/-! ### 2. Repaired Characterization of Dicyclic Power-Graph Cyclic Separability -/

section DicyclicSeparability

private lemma orderOf_dvd_of_mem_zpowers_group {G : Type*} [Group G] {u v : G}
    (h : u ∈ Subgroup.zpowers v) : orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

private lemma natCard_quaternionRotations (n : ℕ) [NeZero n] :
    Nat.card (TauCeti.quaternionRotations n) = 2 * n := by
  have h := (TauCeti.quaternionRotations n).card_mul_index
  rw [TauCeti.index_quaternionRotations, Nat.card_eq_fintype_card (α := QuaternionGroup n),
    QuaternionGroup.card] at h
  omega

private lemma orderOf_dvd_two_mul_of_mem_quaternionRotations {n : ℕ} [NeZero n]
    {g : QuaternionGroup n} (hg : g ∈ TauCeti.quaternionRotations n) :
    orderOf g ∣ 2 * n := by
  have h := orderOf_dvd_natCard (⟨g, hg⟩ : TauCeti.quaternionRotations n)
  rwa [Subgroup.orderOf_mk, natCard_quaternionRotations] at h

private lemma powerGraph_adj_a_natCast_xa {n : ℕ} (i : ZMod (2 * n)) :
    (Group.powerGraph (QuaternionGroup n)).Adj (QuaternionGroup.a n) (QuaternionGroup.xa i) :=
  Group.powerGraph_adj.mpr ⟨fun h ↦ (nomatch h),
    Or.inl (quaternion_mem_zpowers_xa_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))⟩

private lemma encard_preimage_coe_le {α : Type*} (S P : Set α) :
    (Subtype.val ⁻¹' P : Set S).encard ≤ P.encard := by
  rw [← Subtype.val_injective.encard_image (Subtype.val ⁻¹' P)]
  exact Set.encard_le_encard (Set.image_preimage_subset Subtype.val P)

private lemma mem_zpowers_quaternionRotations_iff_orderOf_dvd {n : ℕ} [NeZero n]
    {u v : QuaternionGroup n} (hu : u ∈ TauCeti.quaternionRotations n)
    (hv : v ∈ TauCeti.quaternionRotations n) :
    u ∈ Subgroup.zpowers v ↔ orderOf u ∣ orderOf v := by
  refine ⟨orderOf_dvd_of_mem_zpowers_group, fun hdvd ↦ ?_⟩
  classical
  let _ : Fintype (TauCeti.quaternionRotations n) := Fintype.ofFinite _
  let u' : TauCeti.quaternionRotations n := ⟨u, hu⟩
  let v' : TauCeti.quaternionRotations n := ⟨v, hv⟩
  have hdvd' : orderOf u' ∣ orderOf v' := by
    rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
    exact hdvd
  have hsub : (Subgroup.zpowers v' : Set (TauCeti.quaternionRotations n)).toFinset ⊆
      Finset.univ.filter (fun x : TauCeti.quaternionRotations n ↦ x ^ orderOf v' = 1) := by
    intro x hx
    rw [Set.mem_toFinset] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers_group hx)⟩
  have hcard : (Finset.univ.filter
      (fun x : TauCeti.quaternionRotations n ↦ x ^ orderOf v' = 1)).card ≤
        (Subgroup.zpowers v' : Set (TauCeti.quaternionRotations n)).toFinset.card := by
    calc
      (Finset.univ.filter (fun x : TauCeti.quaternionRotations n ↦ x ^ orderOf v' = 1)).card
        ≤ orderOf v' := IsCyclic.card_pow_eq_one_le (orderOf_pos v')
      _ = Nat.card (Subgroup.zpowers v') := (Nat.card_zpowers v').symm
      _ = (Subgroup.zpowers v' : Set (TauCeti.quaternionRotations n)).toFinset.card := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]
        exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu' : u' ∈ Finset.univ.filter
      (fun x : TauCeti.quaternionRotations n ↦ x ^ orderOf v' = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u', orderOf_dvd_iff_pow_eq_one.mp hdvd'⟩
  rw [← heq, Set.mem_toFinset] at hu'
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu'
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩

private lemma powerGraph_adj_quaternionRotations_iff {n : ℕ} [NeZero n]
    {u v : QuaternionGroup n} (hu : u ∈ TauCeti.quaternionRotations n)
    (hv : v ∈ TauCeti.quaternionRotations n) :
    (Group.powerGraph (QuaternionGroup n)).Adj u v ↔
      u ≠ v ∧ (orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u) := by
  rw [Group.powerGraph_adj, mem_zpowers_quaternionRotations_iff_orderOf_dvd hu hv,
    mem_zpowers_quaternionRotations_iff_orderOf_dvd hv hu]

private lemma encard_quaternionRotations_orderOf_eq_totient {n d : ℕ} [NeZero n]
    (hd : d ∣ 2 * n) :
    ({g : QuaternionGroup n | g ∈ TauCeti.quaternionRotations n ∧ orderOf g = d}).encard =
      d.totient := by
  classical
  let _ : Fintype (TauCeti.quaternionRotations n) := Fintype.ofFinite _
  have hfintype : Fintype.card (TauCeti.quaternionRotations n) = 2 * n := by
    rw [← Nat.card_eq_fintype_card, natCard_quaternionRotations]
  let F : Finset (TauCeti.quaternionRotations n) :=
    Finset.univ.filter (fun x : TauCeti.quaternionRotations n ↦ orderOf x = d)
  have hcard : F.card = d.totient := IsCyclic.card_orderOf_eq_totient (hfintype.symm ▸ hd)
  have himg : Subtype.val '' (F : Set (TauCeti.quaternionRotations n)) =
      {g : QuaternionGroup n | g ∈ TauCeti.quaternionRotations n ∧ orderOf g = d} := by
    ext g
    constructor
    · rintro ⟨⟨x, hx⟩, hF, rfl⟩
      have hord : orderOf (⟨x, hx⟩ : TauCeti.quaternionRotations n) = d :=
        (Finset.mem_filter.mp hF).2
      rw [Subgroup.orderOf_mk] at hord
      exact ⟨hx, hord⟩
    · rintro ⟨hg, hord⟩
      refine ⟨⟨g, hg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rwa [Subgroup.orderOf_mk]
  rw [← himg, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hcard]

private lemma walk_xa_pair_stay {n : ℕ} [NeZero n] {T : Set (QuaternionGroup n)}
    (h1 : 1 ∈ T) (han : QuaternionGroup.a n ∈ T) (i : ZMod (2 * n))
    {u v : (Tᶜ : Set (QuaternionGroup n))}
    (p : ((Group.powerGraph (QuaternionGroup n)).induce Tᶜ).Walk u v)
    (hu : u.1 ∈ ({QuaternionGroup.xa i, QuaternionGroup.xa ((n : ZMod (2 * n)) + i)} :
      Set (QuaternionGroup n))) :
    v.1 ∈ ({QuaternionGroup.xa i, QuaternionGroup.xa ((n : ZMod (2 * n)) + i)} :
      Set (QuaternionGroup n)) := by
  induction p with
  | nil => exact hu
  | @cons a b c hab rest ih =>
    have hadj : (Group.powerGraph (QuaternionGroup n)).Adj a.1 b.1 := hab
    refine ih ?_
    rcases hu with ha | ha
    · rw [ha] at hadj
      have hmem : b.1 ∈ (Group.powerGraph (QuaternionGroup n)).neighborSet
          (QuaternionGroup.xa i) := hadj
      rw [quaternion_neighborSet_powerGraph_xa] at hmem
      rcases hmem with hb1 | hban | hbxa
      · exact (b.2 (hb1 ▸ h1)).elim
      · exact (b.2 (hban ▸ han)).elim
      · exact Or.inr hbxa
    · rw [ha] at hadj
      have hmem : b.1 ∈ (Group.powerGraph (QuaternionGroup n)).neighborSet
          (QuaternionGroup.xa ((n : ZMod (2 * n)) + i)) := hadj
      rw [quaternion_neighborSet_powerGraph_xa, ← add_assoc,
        natCast_add_self_eq_zero, zero_add] at hmem
      rcases hmem with hb1 | hban | hbxa
      · exact (b.2 (hb1 ▸ h1)).elim
      · exact (b.2 (hban ▸ han)).elim
      · exact Or.inl hbxa

private lemma not_exists_isCycle_of_notMem_quaternionRotations {n : ℕ} [NeZero n]
    {T : Set (QuaternionGroup n)} (h1 : 1 ∈ T) (han : QuaternionGroup.a n ∈ T)
    {x : (Tᶜ : Set (QuaternionGroup n))} (hx : x.1 ∉ TauCeti.quaternionRotations n) :
    ¬ ∃ c : ((Group.powerGraph (QuaternionGroup n)).induce Tᶜ).Walk x x, c.IsCycle := by
  rcases hxa : x.1 with i | i
  · exact (hx (hxa ▸ TauCeti.a_mem_quaternionRotations i)).elim
  · apply SimpleGraph.not_exists_isCycle_of_encard_le_two
    let P : Set (QuaternionGroup n) :=
      {QuaternionGroup.xa i, QuaternionGroup.xa ((n : ZMod (2 * n)) + i)}
    have hsub : {w : (Tᶜ : Set (QuaternionGroup n)) |
        ((Group.powerGraph (QuaternionGroup n)).induce Tᶜ).Reachable x w} ⊆
          Subtype.val ⁻¹' P := fun _ ⟨p⟩ ↦ walk_xa_pair_stay h1 han i p (Or.inl hxa)
    have hcardP : P.encard ≤ 2 :=
      (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num)
    exact (Set.encard_le_encard hsub).trans ((encard_preimage_coe_le Tᶜ P).trans hcardP)

private lemma not_adj_rotations_nonrotations_of_mem {n : ℕ} [NeZero n]
    {T : Set (QuaternionGroup n)} (h1 : 1 ∈ T) (han : QuaternionGroup.a n ∈ T)
    {u v : (Tᶜ : Set (QuaternionGroup n))}
    (hu : u.1 ∈ TauCeti.quaternionRotations n) (hv : v.1 ∉ TauCeti.quaternionRotations n) :
    ¬ ((Group.powerGraph (QuaternionGroup n)).induce Tᶜ).Adj u v := by
  intro hadj
  rcases hvb : v.1 with j | j
  · exact hv (hvb ▸ TauCeti.a_mem_quaternionRotations j)
  · have hadj' : (Group.powerGraph (QuaternionGroup n)).Adj (QuaternionGroup.xa j) u.1 :=
      (hvb ▸ SimpleGraph.induce_adj.mp hadj).symm
    have hmem : u.1 ∈ (Group.powerGraph (QuaternionGroup n)).neighborSet
        (QuaternionGroup.xa j) := hadj'
    rw [quaternion_neighborSet_powerGraph_xa] at hmem
    rcases hmem with hu1 | huan | huxa
    · exact u.2 (hu1 ▸ h1)
    · exact u.2 (huan ▸ han)
    · exact TauCeti.xa_notMem_quaternionRotations _ (huxa ▸ hu)

private lemma not_isCyclicallySeparable_powerGraph_quaternionGroup_pow_two {n k : ℕ}
    (hn : 2 ≤ n) (hnk : n = 2 ^ k) :
    ¬ (Group.powerGraph (QuaternionGroup n)).IsCyclicallySeparable := by
  have : NeZero n := ⟨by omega⟩
  rintro ⟨T, hT⟩
  have h1 : 1 ∈ T :=
    SimpleGraph.mem_of_isCyclicVertexCutset_of_forall_adj
      (fun _ hv ↦ Group.powerGraph_adj_one_left.mpr hv) hT
  have h2n_dvd : 2 * n ∣ 2 ^ (k + 1) := by rw [hnk, pow_succ']
  have han_univ : ∀ v : QuaternionGroup n, v ≠ QuaternionGroup.a n →
      (Group.powerGraph (QuaternionGroup n)).Adj (QuaternionGroup.a n) v := by
    intro v hv
    rcases v with i | i
    · by_cases hv1 : QuaternionGroup.a i = 1
      · rw [hv1]
        exact Group.powerGraph_adj_one_right.mpr a_natCast_ne_one
      · have hdvd2n : orderOf (QuaternionGroup.a i) ∣ 2 ^ (k + 1) :=
          (orderOf_dvd_two_mul_of_mem_quaternionRotations
            (TauCeti.a_mem_quaternionRotations i)).trans h2n_dvd
        obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2n
        have hm0 : m ≠ 0 := fun hr ↦ hv1 (by simpa [hr] using hm)
        have hdvd2 : orderOf (QuaternionGroup.a (n : ZMod (2 * n))) ∣
            orderOf (QuaternionGroup.a i) := by
          rw [orderOf_a_natCast_self, hm]
          exact dvd_pow_self 2 hm0
        exact (powerGraph_adj_quaternionRotations_iff
          (TauCeti.a_mem_quaternionRotations n) (TauCeti.a_mem_quaternionRotations i)).mpr
          ⟨hv.symm, Or.inl hdvd2⟩
    · exact powerGraph_adj_a_natCast_xa i
  have han : QuaternionGroup.a n ∈ T :=
    SimpleGraph.mem_of_isCyclicVertexCutset_of_forall_adj han_univ hT
  let U : Set (Tᶜ : Set (QuaternionGroup n)) := {x | x.1 ∈ TauCeti.quaternionRotations n}
  refine SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set (U := U) ?_ ?_ hT
  · intro x hx y hy
    rcases eq_or_ne x y with rfl | hne
    · exact .rfl
    · obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        ((orderOf_dvd_two_mul_of_mem_quaternionRotations hx).trans h2n_dvd)
      obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        ((orderOf_dvd_two_mul_of_mem_quaternionRotations hy).trans h2n_dvd)
      have hadj : (Group.powerGraph (QuaternionGroup n)).Adj x.1 y.1 := by
        refine (powerGraph_adj_quaternionRotations_iff hx hy).mpr
          ⟨Subtype.coe_ne_coe.mpr hne, ?_⟩
        rcases le_total a b with hab | hba
        · exact Or.inl (ha ▸ hb ▸ Nat.pow_dvd_pow 2 hab)
        · exact Or.inr (ha ▸ hb ▸ Nat.pow_dvd_pow 2 hba)
      exact SimpleGraph.Adj.reachable
        (G := (Group.powerGraph (QuaternionGroup n)).induce Tᶜ) hadj
  · intro x hx
    exact not_exists_isCycle_of_notMem_quaternionRotations h1 han hx

private lemma eq_a_natCast_of_mem_rotations_of_orderOf_eq_two {n : ℕ} [NeZero n]
    {g : QuaternionGroup n} (hg : g ∈ TauCeti.quaternionRotations n) (hord : orderOf g = 2) :
    g = QuaternionGroup.a n := by
  let S : Set (QuaternionGroup n) :=
    {x | x ∈ TauCeti.quaternionRotations n ∧ orderOf x = 2}
  have hcard : S.encard = 1 := by
    have h := encard_quaternionRotations_orderOf_eq_totient (n := n) (d := 2) ⟨n, rfl⟩
    simpa [S] using h
  exact Set.encard_le_one_iff.mp hcard.le g (QuaternionGroup.a n) ⟨hg, hord⟩
    ⟨TauCeti.a_mem_quaternionRotations n, orderOf_a_natCast_self⟩

private lemma not_isCyclicVertexCutset_of_notMem_a_natCast {n : ℕ} (hn : n = 3 ∨ n = 6)
    {T : Set (QuaternionGroup n)} (h1 : 1 ∈ T) (han : QuaternionGroup.a n ∉ T) :
    ¬ (Group.powerGraph (QuaternionGroup n)).IsCyclicVertexCutset T := by
  have : NeZero n := ⟨by rcases hn with rfl | rfl <;> omega⟩
  let G' := (Group.powerGraph (QuaternionGroup n)).induce Tᶜ
  let v₀ : (Tᶜ : Set (QuaternionGroup n)) := ⟨QuaternionGroup.a n, han⟩
  let O3 : Set (QuaternionGroup n) := {g | g ∈ TauCeti.quaternionRotations n ∧ orderOf g = 3}
  let U : Set (Tᶜ : Set (QuaternionGroup n)) := {x | G'.Reachable v₀ x}
  have hreach_not_O3 : ∀ x : (Tᶜ : Set (QuaternionGroup n)), x.1 ∉ O3 → x ∈ U := by
    intro x hxO3
    rcases eq_or_ne x v₀ with rfl | hne
    · exact .rfl
    · rcases hxg : x.1 with i | i
      · have hxrot : QuaternionGroup.a i ∈ TauCeti.quaternionRotations n :=
          TauCeti.a_mem_quaternionRotations i
        have hne1 : orderOf (QuaternionGroup.a i) ≠ 1 :=
          fun h ↦ x.2 (hxg ▸ orderOf_eq_one_iff.mp h ▸ h1)
        have hne3 : orderOf (QuaternionGroup.a i) ≠ 3 := fun h ↦ hxO3 (hxg ▸ ⟨hxrot, h⟩)
        have hdvd2 : 2 ∣ orderOf (QuaternionGroup.a i) := by
          have hdvd2n : orderOf (QuaternionGroup.a i) ∣ 2 * n :=
            orderOf_dvd_two_mul_of_mem_quaternionRotations hxrot
          have hpos : 0 < orderOf (QuaternionGroup.a i) := orderOf_pos _
          rcases hn with rfl | rfl
          · have hle : orderOf (QuaternionGroup.a i) ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd2n
            interval_cases ho : orderOf (QuaternionGroup.a i) <;> simp_all
          · have hle : orderOf (QuaternionGroup.a i) ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd2n
            interval_cases ho : orderOf (QuaternionGroup.a i) <;> simp_all
        have hdvd_ord : orderOf (QuaternionGroup.a (n : ZMod (2 * n))) ∣
            orderOf (QuaternionGroup.a i) := by
          rwa [orderOf_a_natCast_self]
        have hadj : (Group.powerGraph (QuaternionGroup n)).Adj v₀.1 x.1 := by
          rw [hxg]
          exact (powerGraph_adj_quaternionRotations_iff
            (TauCeti.a_mem_quaternionRotations n) hxrot).mpr
            ⟨fun h ↦ hne (Subtype.ext (hxg.trans h.symm)), Or.inl hdvd_ord⟩
        exact SimpleGraph.Adj.reachable (G := G') hadj
      · exact SimpleGraph.Adj.reachable (G := G')
          (SimpleGraph.induce_adj.mpr (by rw [hxg]; exact powerGraph_adj_a_natCast_xa i))
  refine SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set (U := U)
    (fun _ hx _ hy ↦ hx.symm.trans hy) ?_
  intro x hxU
  apply SimpleGraph.not_exists_isCycle_of_encard_le_two
  have hsub : {w : (Tᶜ : Set (QuaternionGroup n)) | G'.Reachable x w} ⊆ Subtype.val ⁻¹' O3 := by
    rintro w hxw
    by_contra hwO3
    exact hxU ((hreach_not_O3 w hwO3).trans hxw.symm)
  have h3dvd : 3 ∣ 2 * n := by rcases hn with rfl | rfl <;> norm_num
  have hO3 : O3.encard ≤ 2 := le_of_eq (by
    simpa [O3, show (3 : ℕ).totient = 2 by decide] using
      encard_quaternionRotations_orderOf_eq_totient (n := n) h3dvd)
  exact (Set.encard_le_encard hsub).trans ((encard_preimage_coe_le Tᶜ O3).trans hO3)

private lemma not_isCyclicallySeparable_powerGraph_quaternionGroup_three_or_six {n : ℕ}
    (hn : n = 3 ∨ n = 6) :
    ¬ (Group.powerGraph (QuaternionGroup n)).IsCyclicallySeparable := by
  have : NeZero n := ⟨by rcases hn with rfl | rfl <;> omega⟩
  rintro ⟨T, hT⟩
  have h1 : 1 ∈ T := SimpleGraph.mem_of_isCyclicVertexCutset_of_forall_adj
    (fun _ hv ↦ Group.powerGraph_adj_one_left.mpr hv) hT
  by_cases han : QuaternionGroup.a n ∈ T
  · let G' := (Group.powerGraph (QuaternionGroup n)).induce Tᶜ
    rcases hn with rfl | rfl
    · let U : Set (Tᶜ : Set (QuaternionGroup 3)) := {x | x.1 ∈ TauCeti.quaternionRotations 3}
      have hord36 : ∀ z : (Tᶜ : Set (QuaternionGroup 3)),
          z.1 ∈ TauCeti.quaternionRotations 3 →
            orderOf z.1 = 3 ∨ orderOf z.1 = 6 := fun z hz ↦ by
        have hdvd : orderOf z.1 ∣ 6 := orderOf_dvd_two_mul_of_mem_quaternionRotations hz
        have hpos : 0 < orderOf z.1 := orderOf_pos z.1
        have hle : orderOf z.1 ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
        have hne1 : orderOf z.1 ≠ 1 := fun h ↦ z.2 (orderOf_eq_one_iff.mp h ▸ h1)
        have hne2 : orderOf z.1 ≠ 2 :=
          fun h ↦ z.2 (eq_a_natCast_of_mem_rotations_of_orderOf_eq_two hz h ▸ han)
        interval_cases ho : orderOf z.1 <;> simp_all
      refine SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set (U := U) ?_
        (fun _ hx ↦ not_exists_isCycle_of_notMem_quaternionRotations h1 han hx) hT
      intro x hx y hy
      rcases eq_or_ne x y with rfl | hne
      · exact .rfl
      · refine SimpleGraph.Adj.reachable (G := G')
          ((powerGraph_adj_quaternionRotations_iff hx hy).mpr
            ⟨Subtype.coe_ne_coe.mpr hne, ?_⟩)
        rcases hord36 x hx with hox | hox <;>
          rcases hord36 y hy with hoy | hoy <;> simp [hox, hoy]
    · by_cases h12 : ∃ g₀ : QuaternionGroup 6,
          g₀ ∈ TauCeti.quaternionRotations 6 ∧ orderOf g₀ = 12 ∧ g₀ ∉ T
      · obtain ⟨g₀, hg₀rot, hg₀12, hg₀T⟩ := h12
        let v₀ : (Tᶜ : Set (QuaternionGroup 6)) := ⟨g₀, hg₀T⟩
        let U : Set (Tᶜ : Set (QuaternionGroup 6)) := {x | x.1 ∈ TauCeti.quaternionRotations 6}
        refine SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set (U := U) ?_
          (fun _ hx ↦ not_exists_isCycle_of_notMem_quaternionRotations h1 han hx) hT
        have hreach : ∀ z : (Tᶜ : Set (QuaternionGroup 6)),
            z.1 ∈ TauCeti.quaternionRotations 6 → G'.Reachable z v₀ := fun z hz ↦ by
          rcases eq_or_ne z v₀ with rfl | hne
          · exact .rfl
          · exact SimpleGraph.Adj.reachable (G := G')
              ((powerGraph_adj_quaternionRotations_iff hz hg₀rot).mpr
                ⟨Subtype.coe_ne_coe.mpr hne,
                  Or.inl (hg₀12.symm ▸ orderOf_dvd_two_mul_of_mem_quaternionRotations hz)⟩)
        exact fun x hx y hy ↦ (hreach x hx).trans (hreach y hy).symm
      · push Not at h12
        let U : Set (Tᶜ : Set (QuaternionGroup 6)) :=
          {x | x.1 ∈ TauCeti.quaternionRotations 6 ∧ (orderOf x.1 = 3 ∨ orderOf x.1 = 6)}
        refine SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set (U := U) ?_ ?_ hT
        · intro x hx y hy
          rcases eq_or_ne x y with rfl | hne
          · exact .rfl
          · refine SimpleGraph.Adj.reachable (G := G')
              ((powerGraph_adj_quaternionRotations_iff hx.1 hy.1).mpr
                ⟨Subtype.coe_ne_coe.mpr hne, ?_⟩)
            rcases hx.2 with hox | hox <;> rcases hy.2 with hoy | hoy <;> simp [hox, hoy]
        · intro x hxU
          by_cases hxrot : x.1 ∈ TauCeti.quaternionRotations 6
          · have hord_cases : ∀ z : (Tᶜ : Set (QuaternionGroup 6)),
                z.1 ∈ TauCeti.quaternionRotations 6 →
                  orderOf z.1 = 3 ∨ orderOf z.1 = 4 ∨ orderOf z.1 = 6 := fun z hz ↦ by
              have hdvd : orderOf z.1 ∣ 12 := orderOf_dvd_two_mul_of_mem_quaternionRotations hz
              have hpos : 0 < orderOf z.1 := orderOf_pos z.1
              have hle : orderOf z.1 ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
              have hne1 : orderOf z.1 ≠ 1 := fun h ↦ z.2 (orderOf_eq_one_iff.mp h ▸ h1)
              have hne2 : orderOf z.1 ≠ 2 :=
                fun h ↦ z.2 (eq_a_natCast_of_mem_rotations_of_orderOf_eq_two hz h ▸ han)
              have hne12 : orderOf z.1 ≠ 12 := fun h ↦ z.2 (h12 z.1 hz h)
              interval_cases ho : orderOf z.1 <;> simp_all
            have hx4 : orderOf x.1 = 4 :=
              (hord_cases x hxrot).elim (fun h3 ↦ (hxU ⟨hxrot, Or.inl h3⟩).elim)
                (fun h46 ↦ h46.elim id fun h6 ↦ (hxU ⟨hxrot, Or.inr h6⟩).elim)
            let O4 : Set (QuaternionGroup 6) :=
              {g | g ∈ TauCeti.quaternionRotations 6 ∧ orderOf g = 4}
            have hstay : ∀ {u v : (Tᶜ : Set (QuaternionGroup 6))},
                G'.Walk u v → u.1 ∈ O4 → v.1 ∈ O4 := by
              intro u v p
              induction p with
              | nil => exact id
              | @cons a b c hab _ ih =>
                intro ha4
                have hb_rot : b.1 ∈ TauCeti.quaternionRotations 6 := by
                  by_contra hb_nrot
                  exact not_adj_rotations_nonrotations_of_mem h1 han ha4.1 hb_nrot hab
                obtain ⟨-, hdvd⟩ := (powerGraph_adj_quaternionRotations_iff ha4.1 hb_rot).mp hab
                rw [ha4.2] at hdvd
                rcases hord_cases b hb_rot with hb3 | hb4 | hb6
                · rw [hb3] at hdvd; norm_num at hdvd
                · exact ih ⟨hb_rot, hb4⟩
                · rw [hb6] at hdvd; norm_num at hdvd
            apply SimpleGraph.not_exists_isCycle_of_encard_le_two
            have hsub : {w : (Tᶜ : Set (QuaternionGroup 6)) | G'.Reachable x w} ⊆
                Subtype.val ⁻¹' O4 := fun _ ⟨p⟩ ↦ hstay p ⟨hxrot, hx4⟩
            have hO4 : O4.encard ≤ 2 := le_of_eq (by
              simpa [O4, show (4 : ℕ).totient = 2 by decide] using
                encard_quaternionRotations_orderOf_eq_totient (n := 6) (d := 4) ⟨3, rfl⟩)
            exact (Set.encard_le_encard hsub).trans ((encard_preimage_coe_le Tᶜ O4).trans hO4)
          · exact not_exists_isCycle_of_notMem_quaternionRotations h1 han hxrot
  · exact not_isCyclicVertexCutset_of_notMem_a_natCast hn h1 han hT

private lemma isCyclicallySeparable_of_odd_dvd_quaternionGroup {n d : ℕ} [NeZero n]
    (hodd : Odd d) (hdvd : d ∣ n) (htot : 3 ≤ d.totient) :
    (Group.powerGraph (QuaternionGroup n)).IsCyclicallySeparable := by
  let A : Set (QuaternionGroup n) :=
    {g | g ∈ TauCeti.quaternionRotations n ∧ orderOf g = d}
  let B : Set (QuaternionGroup n) :=
    {QuaternionGroup.a n, QuaternionGroup.xa 0, QuaternionGroup.xa n}
  refine ⟨(A ∪ B)ᶜ, SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique
    (G := Group.powerGraph (QuaternionGroup n)) ?_ ?_ ?_ ?_ ?_⟩
  · intro x hx y hy hne
    exact (powerGraph_adj_quaternionRotations_iff hx.1 hy.1).mpr
      ⟨hne, Or.inl (hx.2 ▸ hy.2 ▸ dvd_rfl)⟩
  · intro x hx y hy hne
    have h_xa0_xan : (Group.powerGraph (QuaternionGroup n)).Adj
        (QuaternionGroup.xa 0) (QuaternionGroup.xa n) :=
      Group.powerGraph_adj.mpr ⟨fun h ↦ natCast_n_ne_zero
        (QuaternionGroup.xa.inj h).symm,
        Or.inr (by rw [quaternion_mem_zpowers_xa_iff]; simp)⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [(hne rfl).elim, powerGraph_adj_a_natCast_xa 0, powerGraph_adj_a_natCast_xa n,
      (powerGraph_adj_a_natCast_xa 0).symm, (hne rfl).elim, h_xa0_xan,
      (powerGraph_adj_a_natCast_xa n).symm, h_xa0_xan.symm, (hne rfl).elim]
  · rw [show A = {g | g ∈ TauCeti.quaternionRotations n ∧ orderOf g = d} from rfl,
      encard_quaternionRotations_orderOf_eq_totient (hdvd.trans (dvd_mul_left n 2))]
    exact_mod_cast htot
  · have hnotMem : QuaternionGroup.a (n : ZMod (2 * n)) ∉
        ({QuaternionGroup.xa 0, QuaternionGroup.xa n} : Set (QuaternionGroup n)) := by simp
    have hne_xa : (QuaternionGroup.xa 0 : QuaternionGroup n) ≠ QuaternionGroup.xa n :=
      fun h ↦ natCast_n_ne_zero (QuaternionGroup.xa.inj h).symm
    rw [Set.encard_insert_of_notMem hnotMem, Set.encard_pair hne_xa]
    norm_num
  · intro x hx y hy hadj
    have hy_ord : orderOf y = 2 ∨ orderOf y = 4 := by
      rcases hy with rfl | rfl | rfl
      exacts [Or.inl orderOf_a_natCast_self, Or.inr (QuaternionGroup.orderOf_xa 0),
        Or.inr (QuaternionGroup.orderOf_xa n)]
    rcases (Group.powerGraph_adj.mp hadj).2 with hxy | hyx
    · have hd4 : d ∣ 4 :=
        (hx.2 ▸ orderOf_dvd_of_mem_zpowers_group hxy).trans
          (hy_ord.elim (fun hy2 ↦ hy2 ▸ by norm_num) (fun hy4 ↦ hy4 ▸ dvd_rfl))
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd4 (by norm_num)
      have hle : d ≤ 4 := Nat.le_of_dvd (by norm_num) hd4
      interval_cases d
      · rw [Nat.totient_one] at htot; omega
      · exact hodd.not_two_dvd_nat (by norm_num)
      · norm_num at hd4
      · exact hodd.not_two_dvd_nat (by norm_num)
    · have h2y : 2 ∣ orderOf y := by rcases hy_ord with h | h <;> rw [h]; norm_num
      exact hodd.not_two_dvd_nat (h2y.trans (hx.2 ▸ orderOf_dvd_of_mem_zpowers_group hyx))

private lemma isCyclicallySeparable_of_eq_pow_two_mul_three {n k : ℕ}
    (hk : 2 ≤ k) (hn : n = 2 ^ k * 3) :
    (Group.powerGraph (QuaternionGroup n)).IsCyclicallySeparable := by
  have : NeZero n := ⟨by rw [hn]; exact (Nat.mul_pos (Nat.two_pow_pos k) (by norm_num)).ne'⟩
  let A : Set (QuaternionGroup n) :=
    {g | g ∈ TauCeti.quaternionRotations n ∧ orderOf g = 2 ^ (k + 1)}
  let B6 : Set (QuaternionGroup n) := {g | g ∈ TauCeti.quaternionRotations n ∧ orderOf g = 6}
  let B3 : Set (QuaternionGroup n) := {g | g ∈ TauCeti.quaternionRotations n ∧ orderOf g = 3}
  refine ⟨(A ∪ (B6 ∪ B3))ᶜ, SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique
    (G := Group.powerGraph (QuaternionGroup n)) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun x hx y hy hne ↦ (powerGraph_adj_quaternionRotations_iff hx.1 hy.1).mpr
      ⟨hne, Or.inl (hx.2 ▸ hy.2 ▸ dvd_rfl)⟩
  · intro x hx y hy hne
    refine (powerGraph_adj_quaternionRotations_iff (hx.elim And.left And.left)
      (hy.elim And.left And.left)).mpr ⟨hne, ?_⟩
    rcases hx with ⟨-, hox⟩ | ⟨-, hox⟩ <;> rcases hy with ⟨-, hoy⟩ | ⟨-, hoy⟩ <;> simp [hox, hoy]
  · rw [show A = {g | g ∈ TauCeti.quaternionRotations n ∧ orderOf g = 2 ^ (k + 1)} from rfl,
      encard_quaternionRotations_orderOf_eq_totient ⟨3, by rw [hn]; ring⟩,
      Nat.totient_prime_pow_succ Nat.prime_two k]
    have hpow : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast (show 3 ≤ 2 ^ k * (2 - 1) by omega)
  · have h6dvd : 6 ∣ 2 * n := ⟨2 ^ k, by rw [hn]; ring⟩
    have hdisj : Disjoint B6 B3 :=
      Set.disjoint_left.mpr fun _ hx6 hx3 ↦ by have := hx6.2; have := hx3.2; omega
    have hB6 : B6.encard = 2 := by
      simpa [B6, show (6 : ℕ).totient = 2 by decide] using
        encard_quaternionRotations_orderOf_eq_totient (n := n) h6dvd
    have hB3 : B3.encard = 2 := by
      simpa [B3, show (3 : ℕ).totient = 2 by decide] using
        encard_quaternionRotations_orderOf_eq_totient (n := n)
          ((show 3 ∣ 6 by norm_num).trans h6dvd)
    rw [Set.encard_union_eq hdisj, hB6, hB3]; norm_num
  · intro x hx y hy hadj
    obtain ⟨-, hdvd⟩ := (powerGraph_adj_quaternionRotations_iff hx.1
      (hy.elim And.left And.left)).mp hadj
    have hy_bounds : 3 ∣ orderOf y ∧ orderOf y ∣ 6 :=
      hy.elim (fun ⟨_, h6⟩ ↦ ⟨by rw [h6]; norm_num, by rw [h6]⟩)
        (fun ⟨_, h3⟩ ↦ ⟨by rw [h3], by rw [h3]; norm_num⟩)
    rcases hdvd with hxy | hyx
    · exact absurd
        (((show 8 = 2 ^ 3 by norm_num) ▸ Nat.pow_dvd_pow 2 (by omega : 3 ≤ k + 1)).trans
          (hx.2 ▸ hxy.trans hy_bounds.2)) (by norm_num)
    · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three (hy_bounds.1.trans (hx.2 ▸ hyx)))
        (by norm_num)

/-- For every integer `n ≥ 2`, the power graph `Group.powerGraph (QuaternionGroup n)` is cyclically
separable if and only if `n` is not a power of `2`, `n ≠ 3`, and `n ≠ 6`. -/
theorem isCyclicallySeparable_powerGraph_quaternionGroup_iff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (Group.powerGraph (QuaternionGroup n)).IsCyclicallySeparable ↔
      (¬ ∃ k : ℕ, n = 2 ^ k) ∧ n ≠ 3 ∧ n ≠ 6 := by
  constructor
  · exact fun hsep ↦
      ⟨fun ⟨k, hnk⟩ ↦ not_isCyclicallySeparable_powerGraph_quaternionGroup_pow_two hn hnk hsep,
       fun h3 ↦ not_isCyclicallySeparable_powerGraph_quaternionGroup_three_or_six
         (Or.inl rfl) (h3 ▸ hsep),
       fun h6 ↦ not_isCyclicallySeparable_powerGraph_quaternionGroup_three_or_six
         (Or.inr rfl) (h6 ▸ hsep)⟩
  · rintro ⟨hpow2, hn3, hn6⟩
    have : NeZero n := ⟨by omega⟩
    set k := n.factorization 2
    set m := n / 2 ^ k
    have hpow_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
    have hmul : 2 ^ k * m = n := Nat.mul_div_cancel' hpow_dvd
    have hm_ne_one : m ≠ 1 := fun h1 ↦ hpow2 ⟨k, by simpa [h1] using hmul.symm⟩
    have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    obtain ⟨p₀, hp₀, hp₀_dvd⟩ := Nat.exists_prime_and_dvd hm_ne_one
    have hp₀_ne2 : p₀ ≠ 2 := fun h2 ↦ hm_odd (h2 ▸ hp₀_dvd)
    by_cases hp5 : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n
    · obtain ⟨p, hp, hp_ge5, hpdvd⟩ := hp5
      have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
      have htot : 3 ≤ p.totient := by rw [Nat.totient_prime hp]; omega
      exact isCyclicallySeparable_of_odd_dvd_quaternionGroup hp_odd hpdvd htot
    · by_cases h9 : 9 ∣ n
      · exact isCyclicallySeparable_of_odd_dvd_quaternionGroup
          (by decide : Odd 9) h9 (by decide)
      · push Not at hp5
        have hp₀_lt5 : p₀ < 5 :=
          not_le.mp fun hge5 ↦ hp5 p₀ hp₀ hge5 (hp₀_dvd.trans (Nat.div_dvd_of_dvd hpow_dvd))
        have hp₀_ge2 : 2 ≤ p₀ := hp₀.two_le
        have hp₀_eq3 : p₀ = 3 := by
          interval_cases p₀
          exacts [(hp₀_ne2 rfl).elim, rfl, absurd hp₀ (by decide)]
        rw [hp₀_eq3] at hp₀_dvd
        obtain ⟨q, hmq⟩ := hp₀_dvd
        have hq_eq_one : q = 1 := by
          by_contra hq1
          obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hq1
          have hrm : r ∣ m := hrdvd.trans ⟨3, by rw [hmq]; ring⟩
          have hr_lt5 : r < 5 :=
            not_le.mp fun hge5 ↦ hp5 r hr hge5 (hrm.trans (Nat.div_dvd_of_dvd hpow_dvd))
          have hr_ge2 : 2 ≤ r := hr.two_le
          have hr_eq3 : r = 3 := by
            interval_cases r
            exacts [(hm_odd hrm).elim, rfl, absurd hr (by decide)]
          rw [hr_eq3] at hrdvd
          obtain ⟨t, hqt⟩ := hrdvd
          exact h9 ((show 9 ∣ m from ⟨t, by rw [hmq, hqt]; ring⟩).trans
            (Nat.div_dvd_of_dvd hpow_dvd))
        have hn_eq : n = 2 ^ k * 3 := by rw [← hmul, hmq, hq_eq_one, mul_one]
        have hk2 : 2 ≤ k := by
          by_contra! hklt
          rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
          · exact hn3 (by rw [hn_eq, hk0]; norm_num)
          · exact hn6 (by rw [hn_eq, hk1]; norm_num)
        exact isCyclicallySeparable_of_eq_pow_two_mul_three hk2 hn_eq

/-- For every integer `n ≥ 3`, the power graph `Group.powerGraph (QuaternionGroup n)` is cyclically
separable if and only if `n` is not a power of `2`, `n ≠ 3`, and `n ≠ 6`. -/
theorem isCyclicallySeparable_powerGraph_quaternionGroup_iff {n : ℕ} (hn : 3 ≤ n) :
    (Group.powerGraph (QuaternionGroup n)).IsCyclicallySeparable ↔
      (¬ ∃ k : ℕ, n = 2 ^ k) ∧ n ≠ 3 ∧ n ≠ 6 :=
  isCyclicallySeparable_powerGraph_quaternionGroup_iff_of_two_le (by omega)

/-- Counterexample for prime `n ≥ 5` on `QuaternionGroup 5` ($Q_{20}$): `5` is prime and the power
graph of `QuaternionGroup 5` is cyclically separable. -/
theorem isCyclicallySeparable_powerGraph_quaternionGroup_five :
    Nat.Prime 5 ∧ (Group.powerGraph (QuaternionGroup 5)).IsCyclicallySeparable := by
  refine ⟨by decide, (isCyclicallySeparable_powerGraph_quaternionGroup_iff (by norm_num)).mpr ?_⟩
  refine ⟨?_, by norm_num, by norm_num⟩
  rintro ⟨k, hk⟩
  have hlt : k < 3 := by
    by_contra! hk3
    have h8 : 8 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk3)
    omega
  interval_cases k <;> norm_num at hk

/-- Disproof of the literal cyclic-separability criterion for dicyclic power graphs requiring `n`
not to be prime: at `n = 5 ≥ 3`, `5` is prime yet `Group.powerGraph (QuaternionGroup 5)` is
cyclically separable. -/
theorem not_literal_thmdicyclic :
    ¬ ∀ n : ℕ, 3 ≤ n →
        ((Group.powerGraph (QuaternionGroup n)).IsCyclicallySeparable ↔
          (¬ ∃ k : ℕ, n = 2 ^ k) ∧ ¬ n.Prime ∧ n ≠ 6) := by
  intro h
  have h5 := (h 5 (by norm_num)).mp isCyclicallySeparable_powerGraph_quaternionGroup_five.2
  exact h5.2.1 isCyclicallySeparable_powerGraph_quaternionGroup_five.1

end DicyclicSeparability

/-! ### 3. Vertex Connectivity vs. Cyclic Vertex Connectivity for Dicyclic Groups -/

section DicyclicConnectivitySeparation

private lemma a_one_notMem_pair_one_a {n : ℕ} (hn : 2 ≤ n) :
    QuaternionGroup.a (1 : ZMod (2 * n)) ∉
      ({1, QuaternionGroup.a n} : Set (QuaternionGroup n)) := by
  have : NeZero n := ⟨by omega⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hord := congrArg orderOf h
    rw [QuaternionGroup.orderOf_a_one, orderOf_one] at hord
    omega
  · have hord := congrArg orderOf h
    rw [QuaternionGroup.orderOf_a_one, orderOf_a_natCast_self] at hord
    omega

/-- For `n ≥ 2`, `{1, QuaternionGroup.a n}` is a vertex cutset of
`Group.powerGraph (QuaternionGroup n)`. -/
theorem isVertexCutset_powerGraph_quaternionGroup_one_a {n : ℕ} (hn : 2 ≤ n) :
    (Group.powerGraph (QuaternionGroup n)).IsVertexCutset
      ({1, QuaternionGroup.a n} : Set (QuaternionGroup n)) := by
  have : NeZero n := ⟨by omega⟩
  let S₀ : Set (QuaternionGroup n) := {1, QuaternionGroup.a n}
  have hxa0 : QuaternionGroup.xa (0 : ZMod (2 * n)) ∉ S₀ := by
    simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff, QuaternionGroup.one_def, not_or]
    exact ⟨fun h ↦ (nomatch h), fun h ↦ (nomatch h)⟩
  refine (SimpleGraph.isVertexCutset_iff_exists_not_reachable _ _).mpr
    ⟨⟨QuaternionGroup.xa 0, hxa0⟩, ⟨QuaternionGroup.a 1, a_one_notMem_pair_one_a hn⟩, ?_⟩
  rintro ⟨p⟩
  have hmem := walk_xa_pair_stay (T := S₀) (Or.inl rfl) (Or.inr rfl) 0 p (Or.inl rfl)
  rcases hmem with h | h <;> exact (nomatch h)

private lemma eq_pair_one_a_of_isVertexCutset_of_encard_le_two {n : ℕ} (hn : 2 ≤ n)
    {S : Set (QuaternionGroup n)}
    (hcut : (Group.powerGraph (QuaternionGroup n)).IsVertexCutset S) (hcard : S.encard ≤ 2) :
    S = {1, QuaternionGroup.a n} := by
  have : NeZero n := ⟨by omega⟩
  have h1 : 1 ∈ S :=
    SimpleGraph.mem_of_isVertexCutset_of_forall_adj
      (fun _ hv ↦ Group.powerGraph_adj_one_left.mpr hv) hcut
  let g₁ : QuaternionGroup n := QuaternionGroup.a 1
  let g₂ : QuaternionGroup n := g₁⁻¹
  have hg₁_ne1 : g₁ ≠ 1 := fun h ↦ by
    have hord := congrArg orderOf h
    rw [QuaternionGroup.orderOf_a_one, orderOf_one] at hord
    omega
  have hg₂_ne1 : g₂ ≠ 1 := inv_ne_one.mpr hg₁_ne1
  have hg₁_ne_g₂ : g₁ ≠ g₂ := fun h ↦ by
    have hdvd : orderOf g₁ ∣ 2 :=
      orderOf_dvd_of_pow_eq_one (by rw [sq, mul_eq_one_iff_eq_inv]; exact h)
    rw [QuaternionGroup.orderOf_a_one] at hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hex_gen : ∃ g₀ : QuaternionGroup n, g₀ ∉ S ∧ orderOf g₀ = 2 * n ∧
      ∀ i : ZMod (2 * n), QuaternionGroup.a i ∈ Subgroup.zpowers g₀ := by
    have hnot_both : ¬ (g₁ ∈ S ∧ g₂ ∈ S) := by
      rintro ⟨hg₁S, hg₂S⟩
      have hsub : ({1, g₁, g₂} : Set (QuaternionGroup n)) ⊆ S := by
        rintro x (rfl | rfl | rfl) <;> assumption
      have hnot1 : (1 : QuaternionGroup n) ∉ ({g₁, g₂} : Set (QuaternionGroup n)) := by
        simp [hg₁_ne1.symm, hg₂_ne1.symm]
      have h3 : (3 : ℕ∞) = ({1, g₁, g₂} : Set (QuaternionGroup n)).encard := by
        rw [Set.encard_insert_of_notMem hnot1, Set.encard_pair hg₁_ne_g₂]; norm_num
      have hle32 : (3 : ℕ∞) ≤ 2 := (h3.trans_le (Set.encard_le_encard hsub)).trans hcard
      norm_num at hle32
    have hgen₁ : ∀ i : ZMod (2 * n), QuaternionGroup.a i ∈ Subgroup.zpowers g₁ := fun i ↦
      Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), by
        change (QuaternionGroup.a (1 : ZMod (2 * n))) ^ (i.val : ℤ) = QuaternionGroup.a i
        rw [zpow_natCast, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]⟩
    by_cases hg₁S : g₁ ∈ S
    · refine ⟨g₂, fun hg₂S ↦ hnot_both ⟨hg₁S, hg₂S⟩, ?_, fun i ↦ ?_⟩
      · rw [orderOf_inv, QuaternionGroup.orderOf_a_one]
      · rw [Subgroup.zpowers_inv]; exact hgen₁ i
    · exact ⟨g₁, hg₁S, QuaternionGroup.orderOf_a_one, hgen₁⟩
  obtain ⟨g₀, hg₀S, hg₀_ord, hg₀_gen⟩ := hex_gen
  have han : QuaternionGroup.a n ∈ S := by
    by_contra hanS
    apply (SimpleGraph.isVertexCutset_iff _ _).mp hcut
    let G' := (Group.powerGraph (QuaternionGroup n)).induce Sᶜ
    let v_an : (Sᶜ : Set (QuaternionGroup n)) := ⟨QuaternionGroup.a n, hanS⟩
    let v_g : (Sᶜ : Set (QuaternionGroup n)) := ⟨g₀, hg₀S⟩
    have hg_adj_an : G'.Adj v_g v_an := by
      refine SimpleGraph.induce_adj.mpr
        (Group.powerGraph_adj.mpr ⟨fun h ↦ ?_, Or.inr (hg₀_gen n)⟩)
      have hord := congrArg orderOf h
      change orderOf g₀ = orderOf (QuaternionGroup.a (n : ZMod (2 * n))) at hord
      rw [hg₀_ord, orderOf_a_natCast_self] at hord
      omega
    have hreach_an : ∀ x : (Sᶜ : Set (QuaternionGroup n)), G'.Reachable x v_an := by
      intro x
      rcases hxg : x.1 with i | i
      · have hreach_g : G'.Reachable x v_g := by
          rcases eq_or_ne x v_g with rfl | hne
          · exact .rfl
          · have hmem_g : x.1 ∈ Subgroup.zpowers g₀ := by rw [hxg]; exact hg₀_gen i
            exact SimpleGraph.Adj.reachable (G := G')
              (SimpleGraph.induce_adj.mpr
                (Group.powerGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hne, Or.inl hmem_g⟩))
        exact hreach_g.trans hg_adj_an.reachable
      · exact SimpleGraph.Adj.reachable (G := G')
          (SimpleGraph.induce_adj.mpr (hxg ▸ powerGraph_adj_a_natCast_xa i).symm)
    exact fun x y ↦ (hreach_an x).trans (hreach_an y).symm
  have hsub : ({1, QuaternionGroup.a n} : Set (QuaternionGroup n)) ⊆ S := by
    rintro x (rfl | rfl) <;> assumption
  have hpair_card : ({1, QuaternionGroup.a n} : Set (QuaternionGroup n)).encard = 2 :=
    Set.encard_pair a_natCast_ne_one.symm
  refine Set.Subset.antisymm ?_ hsub
  by_contra hnot_sub
  have hssub : ({1, QuaternionGroup.a n} : Set (QuaternionGroup n)) ⊂ S :=
    hsub.ssubset_of_ne (Ne.symm (fun heq ↦ hnot_sub heq.subset))
  exact (((Set.toFinite _).encard_lt_encard hssub).trans_le hcard).ne hpair_card

/-- For every `n ≥ 2`, the power graph `Group.powerGraph (QuaternionGroup n)` has vertex
connectivity `2`. -/
theorem vertexConnectivity_powerGraph_quaternionGroup {n : ℕ} (hn : 2 ≤ n) :
    (Group.powerGraph (QuaternionGroup n)).vertexConnectivity = 2 := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · exact (SimpleGraph.vertexConnectivity_le_encard_of_isVertexCutset
      (isVertexCutset_powerGraph_quaternionGroup_one_a hn)).trans_eq
      (Set.encard_pair a_natCast_ne_one.symm)
  · have h2 : (Group.powerGraph (QuaternionGroup n)).IsVertexConnected 2 := by
      refine SimpleGraph.isVertexConnected_iff.mpr ⟨?_, fun s hs ↦ ?_⟩
      · rw [ENat.card_eq_coe_fintype_card, QuaternionGroup.card]
        exact_mod_cast (show 2 + 1 ≤ 4 * n by omega)
      · by_contra hnot_pre
        have hs_eq := eq_pair_one_a_of_isVertexCutset_of_encard_le_two hn
          ((SimpleGraph.isVertexCutset_iff _ _).mpr hnot_pre) hs.le
        rw [hs_eq, Set.encard_pair a_natCast_ne_one.symm] at hs
        exact lt_irrefl _ hs
    exact_mod_cast (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 2).mp h2

/-- For every `n ≥ 2`, the vertex connectivity and cyclic vertex connectivity of
`Group.powerGraph (QuaternionGroup n)` are distinct. -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_quaternionGroup
    {n : ℕ} (hn : 2 ≤ n) :
    (Group.powerGraph (QuaternionGroup n)).vertexConnectivity ≠
      (Group.powerGraph (QuaternionGroup n)).cyclicVertexConnectivity := by
  have : NeZero n := ⟨by omega⟩
  intro heq
  obtain ⟨S, hmin, hcyc⟩ :=
    (SimpleGraph.vertexConnectivity_eq_cyclicVertexConnectivity_iff
      (Group.powerGraph (QuaternionGroup n))).mp heq
  have hScard : S.encard = 2 := by
    rw [hmin.encard_eq_vertexConnectivity, vertexConnectivity_powerGraph_quaternionGroup hn]
  rw [eq_pair_one_a_of_isVertexCutset_of_encard_le_two hn hmin.isVertexCutset hScard.le] at hcyc
  let S₀ : Set (QuaternionGroup n) := {1, QuaternionGroup.a n}
  let G' := (Group.powerGraph (QuaternionGroup n)).induce S₀ᶜ
  let v₀ : (S₀ᶜ : Set (QuaternionGroup n)) := ⟨QuaternionGroup.a 1, a_one_notMem_pair_one_a hn⟩
  let U : Set (S₀ᶜ : Set (QuaternionGroup n)) := {x | x.1 ∈ TauCeti.quaternionRotations n}
  refine SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set (U := U) ?_
    (fun _ hx ↦ not_exists_isCycle_of_notMem_quaternionRotations (Or.inl rfl) (Or.inr rfl) hx) hcyc
  intro x hx y hy
  have hreach : ∀ z : (S₀ᶜ : Set (QuaternionGroup n)),
      z.1 ∈ TauCeti.quaternionRotations n → G'.Reachable z v₀ := by
    intro z hz
    rcases eq_or_ne z v₀ with rfl | hne
    · exact .rfl
    · obtain ⟨i, hzi⟩ := TauCeti.mem_quaternionRotations_iff.mp hz
      have hpow : z.1 ∈ Subgroup.zpowers v₀.1 :=
        Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), by
          change (QuaternionGroup.a (1 : ZMod (2 * n))) ^ (i.val : ℤ) = z.1
          rw [zpow_natCast, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val, ← hzi]⟩
      exact SimpleGraph.Adj.reachable (G := G')
        (Group.powerGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hne, Or.inl hpow⟩)
  exact (hreach x hx).trans (hreach y hy).symm

end DicyclicConnectivitySeparation

/-! ### 4. Concrete Intended-Domain Witnesses -/

section DicyclicWitnesses

/-- `QuaternionGroup 3` ($Q_{12}$) has a non-cyclically-separable power graph (`n = 3`). -/
theorem not_isCyclicallySeparable_powerGraph_quaternionGroup_three :
    ¬ (Group.powerGraph (QuaternionGroup 3)).IsCyclicallySeparable := by
  rw [isCyclicallySeparable_powerGraph_quaternionGroup_iff (by norm_num)]; simp

/-- `QuaternionGroup 4` ($Q_{16}$) has a non-cyclically-separable power graph (`n = 2 ^ 2`). -/
theorem not_isCyclicallySeparable_powerGraph_quaternionGroup_four :
    ¬ (Group.powerGraph (QuaternionGroup 4)).IsCyclicallySeparable := by
  rw [isCyclicallySeparable_powerGraph_quaternionGroup_iff (by norm_num)]
  exact fun h ↦ h.1 ⟨2, rfl⟩

/-- `QuaternionGroup 6` ($Q_{24}$) has a non-cyclically-separable power graph (`n = 6`). -/
theorem not_isCyclicallySeparable_powerGraph_quaternionGroup_six :
    ¬ (Group.powerGraph (QuaternionGroup 6)).IsCyclicallySeparable := by
  rw [isCyclicallySeparable_powerGraph_quaternionGroup_iff (by norm_num)]; simp

/-- Intended-domain witness on `QuaternionGroup 9` ($Q_{36}$): the power graph is cyclically
separable while `vertexConnectivity = 2 ≠ cyclicVertexConnectivity`. -/
theorem isCyclicallySeparable_powerGraph_quaternionGroup_nine :
    (Group.powerGraph (QuaternionGroup 9)).IsCyclicallySeparable ∧
      (Group.powerGraph (QuaternionGroup 9)).vertexConnectivity = 2 ∧
      (Group.powerGraph (QuaternionGroup 9)).vertexConnectivity ≠
        (Group.powerGraph (QuaternionGroup 9)).cyclicVertexConnectivity := by
  refine ⟨(isCyclicallySeparable_powerGraph_quaternionGroup_iff (by norm_num)).mpr
      ⟨?_, by norm_num, by norm_num⟩,
    vertexConnectivity_powerGraph_quaternionGroup (by norm_num),
    vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_quaternionGroup (by norm_num)⟩
  rintro ⟨k, hk⟩
  have hlt : k < 4 := not_le.mp fun hk4 ↦ by
    have h16 : 16 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk4)
    omega
  interval_cases k <;> norm_num at hk

end DicyclicWitnesses

end Papers.arxiv_2504_00571
