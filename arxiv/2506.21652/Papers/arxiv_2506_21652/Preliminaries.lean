module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iffat Jahan, Ananya Manas, "Pronormal
   L-subgroups of an L-group", arXiv:2506.21652 (v1), https://arxiv.org/abs/2506.21652, DOI:
   https://doi.org/10.5391/IJFIS.2024.24.1.61. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.LatticeSubgroup.Basic

/-!
# Preliminaries on $L$-Subsets, $L$-Subgroups, and Level Cuts

This module records the Section 2 preliminaries of Iffat Jahan and Ananya Manas,
*Pronormal $L$-subgroups of an $L$-group* (`arXiv:2506.21652v1`, DOI
`10.5391/IJFIS.2024.24.1.61`), mapping every definition, remark, and theorem directly onto
`PaperLib.GroupTheory.LatticeSubgroup.Basic`.

While the source paper assumes throughout that $L$ is a complete and completely distributive
lattice (`CompletelyDistribLattice L`), the Section 2 characterizations and generation formulas
already hold over arbitrary complete lattices (`CompleteLattice L`) or frames (`Order.Frame L`),
which strictly generalize `CompletelyDistribLattice L`. Each theorem below is stated in this
natural generality and specializes directly to any `CompletelyDistribLattice L`.

## Main declarations

- Section 2 notions from `PaperLib.GroupTheory.LatticeSubgroup.Basic`:
  `LSubset.tip`, `LSubset.tail`, `LSubset.level`, `LSubset.point`, `LSubset.setProd`,
  `LSubset.map`, `LSubset.comap`, `LSubset.char`, `LSubset.HasSupProperty`, `IsLSubgroup`,
  `LSubgroup`, `LSubgroup.gen`, `LSubgroup.levelSubgroup`, `LSubgroup.ofSubgroup`,
  `LSubgroup.trivialSubgroup`, `LSubgroup.IsProperIn`, `LSubgroup.IsNormalIn`.
- Section 2 remarks and structural lemmas:
  `level_subset_of_le`, `setProd_assoc`, `tip_eq_apply_one`, `apply_le_one`,
  `isLSubgroup_sInf`, `isLSubgroup_iInf`, `isLSubgroup_iff_le_ofSubgroup_top`,
  `isProperIn_iff_tip_ne_tail`, `sInf_isNormalIn`, `iInf_isNormalIn`,
  `lev_norsgp_nonempty_level`.
- Section 2 named theorems:
  `lev_gp`, `lev_sgp`, `lev_norsgp`, `gen_form`, `gen_sup`.

## Source correspondence

Formalizes Section 2 (`Preliminaries`, lines 76–215) of
`Pronormal_L-subgroups_of_an_L-group.tex`:
- Lattice-valued subsets, tip, tail, level subsets, $L$-points, set product, image, preimage,
  characteristic function, and sup-property (lines 79–118, 121, Definition 2.9 lines 195–197):
  `LSubset.tip`, `LSubset.tail`, `LSubset.level`, `LSubset.point`, `LSubset.setProd`,
  `LSubset.map`, `LSubset.comap`, `LSubset.char`, `LSubset.HasSupProperty`.
- Monotonicity of level subsets (line 92) and associativity of set product on a semigroup
  (line 110): `level_subset_of_le`, `setProd_assoc`.
- $L$-subgroups, attainment of tip at the identity, arbitrary intersections, generated
  $L$-subgroups, and equivalence with $L$-subgroups of $1_G$ (Definitions 2.1, 2.3, lines 125–155):
  `IsLSubgroup`, `LSubgroup`, `tip_eq_apply_one`, `apply_le_one`, `isLSubgroup_sInf`,
  `isLSubgroup_iInf`, `LSubgroup.gen`, `isLSubgroup_iff_le_ofSubgroup_top`.
- Proper and trivial $L$-subgroups and tip-tail characterization (Definitions 2.4–2.5,
  lines 157–169): `LSubgroup.IsProperIn`, `LSubgroup.trivialSubgroup`,
  `isProperIn_iff_tip_ne_tail`.
- Normal $L$-subgroups and closure under nonempty intersections (Definition 2.7, lines 179–188):
  `LSubgroup.IsNormalIn`, `sInf_isNormalIn`, `iInf_isNormalIn`.
- Theorem 2.2 (lines 135–138): `lev_gp` (via `isLSubgroup_iff_forall_nonempty_level`).
- Theorem 2.6 (lines 171–175): `lev_sgp` (via `LSubgroup.IsLSubgroupOf_iff_level`).
- Theorem 2.8 (lines 190–193): `lev_norsgp` (via
  `LSubgroup.isNormalIn_iff_forall_levelSubgroup_normal`) and `lev_norsgp_nonempty_level` (via
  `LSubgroup.isNormalIn_iff_forall_nonempty_level`).
- Theorem 2.10 (lines 201–209): `gen_form` (via `LSubgroup.gen_le` and
  `LSubgroup.gen_form`).
- Theorem 2.11 (lines 211–214): `gen_sup` (via `LSubgroup.gen_le` and `LSubgroup.gen_sup`).

## Formalization Notes

- Section 2's standing `CompletelyDistribLattice L` assumption (`line 79`) is relaxed to
  `CompleteLattice L` or `Order.Frame L` wherever distributivity is not needed; every theorem
  specializes verbatim to any `CompletelyDistribLattice L`.
-/

public section

namespace Papers.arxiv_2506_21652

section LSubsets

/-- Containment of $L$-subsets implies containment of all level subsets `LSubset.level`. -/
lemma level_subset_of_le {X L : Type*} [CompleteLattice L] {μ ν : X → L} (h : μ ≤ ν) (a : L) :
    LSubset.level μ a ⊆ LSubset.level ν a :=
  LSubset.level_mono h a

/-- Over a frame `L`, the set product `LSubset.setProd` on a semigroup `S` is associative. -/
theorem setProd_assoc {S L : Type*} [Semigroup S] [Order.Frame L] (μ η θ : S → L) :
    LSubset.setProd (LSubset.setProd μ η) θ = LSubset.setProd μ (LSubset.setProd η θ) :=
  LSubset.setProd_assoc μ η θ

end LSubsets

section LSubgroups

variable {G L : Type*} [Group G] [CompleteLattice L]

/-- Every $L$-subgroup attains its maximum value at the group identity `1`. -/
theorem apply_le_one {μ : G → L} (hμ : IsLSubgroup μ) (x : G) : μ x ≤ μ 1 :=
  hμ.le_one x

/-- The tip of an $L$-subgroup is attained at the group identity `1`. -/
theorem tip_eq_apply_one {μ : G → L} (hμ : IsLSubgroup μ) : LSubset.tip μ = μ 1 :=
  hμ.tip_eq_apply_one

/-- Level-cut characterization of $L$-subgroups of `G`: `μ : G → L` is an $L$-subgroup iff
every nonempty level subset `LSubset.level μ a` is the carrier of a subgroup of `G`. -/
theorem lev_gp (μ : G → L) :
    IsLSubgroup μ ↔
      ∀ a : L, (LSubset.level μ a).Nonempty →
        ∃ K : Subgroup G, (K : Set G) = LSubset.level μ a :=
  isLSubgroup_iff_forall_nonempty_level

/-- The infimum of any family `S : Set (G → L)` of $L$-subgroups of `G` is an $L$-subgroup. -/
theorem isLSubgroup_sInf {S : Set (G → L)} (hS : ∀ μ ∈ S, IsLSubgroup μ) :
    IsLSubgroup (sInf S) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [sInf_apply]
    exact le_iInf fun μ ↦ (inf_le_inf (iInf_le _ μ) (iInf_le _ μ)).trans ((hS μ μ.2).1 x y)
  · simp only [sInf_apply]
    exact iInf_congr fun μ ↦ (hS μ μ.2).2 x

/-- The indexed intersection of an arbitrary family of $L$-subgroups is an $L$-subgroup. -/
theorem isLSubgroup_iInf {ι : Sort*} {μ : ι → G → L} (hμ : ∀ i : ι, IsLSubgroup (μ i)) :
    IsLSubgroup (⨅ i : ι, μ i) := by
  rw [iInf]
  exact isLSubgroup_sInf (by rintro _ ⟨i, rfl⟩; exact hμ i)

/-- An $L$-subset `μ : G → L` is an $L$-subgroup of `G` iff it is an $L$-subgroup of the
characteristic $L$-subgroup `LSubgroup.ofSubgroup (⊤ : Subgroup G)`. -/
theorem isLSubgroup_iff_le_ofSubgroup_top (μ : G → L) :
    IsLSubgroup μ ↔
      ∃ ν : LSubgroup G L, (ν : G → L) = μ ∧ ν ≤ LSubgroup.ofSubgroup (⊤ : Subgroup G) := by
  constructor
  · intro hμ
    refine ⟨LSubgroup.ofIsLSubgroup hμ, rfl, fun x ↦ ?_⟩
    rw [LSubgroup.coe_ofIsLSubgroup, LSubgroup.ofSubgroup_apply_of_mem (Subgroup.mem_top x)]
    exact le_top
  · rintro ⟨ν, rfl, _⟩
    exact ν.isLSubgroup

/-- An $L$-subgroup `η` of `μ` is proper in `μ` iff `η` has distinct tip and tail and
`η ≠ μ`. -/
theorem isProperIn_iff_tip_ne_tail {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    η.IsProperIn μ ↔ LSubset.tip (η : G → L) ≠ LSubset.tail (η : G → L) ∧ η ≠ μ := by
  rw [LSubgroup.isProperIn_iff_tip_ne_tail]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hημ, h⟩⟩

/-- Level-cut characterization of $L$-subgroups of `μ`: for `η ≤ μ`, `η` is an $L$-subgroup iff
every nonempty level subset `LSubset.level η a` is the image of a subgroup of
`μ.levelSubgroup a ha`. -/
theorem lev_sgp (μ : LSubgroup G L) {η : G → L} (hημ : η ≤ μ) :
    IsLSubgroup η ↔
      ∀ a : L, (LSubset.level η a).Nonempty →
        ∃ ha : a ≤ μ 1, ∃ K : Subgroup (μ.levelSubgroup a ha),
          Subtype.val '' (K : Set (μ.levelSubgroup a ha)) = LSubset.level η a :=
  LSubgroup.IsLSubgroupOf_iff_level hημ

/-- The intersection of any nonempty family `S` of normal $L$-subgroups of `μ` is normal in
`μ`. -/
theorem sInf_isNormalIn {μ : LSubgroup G L} {S : Set (LSubgroup G L)}
    (hSne : S.Nonempty) (hS : ∀ η ∈ S, η.IsNormalIn μ) :
    (sInf S).IsNormalIn μ :=
  LSubgroup.IsNormalIn.sInf hSne hS

/-- The indexed intersection of any nonempty family of normal $L$-subgroups of `μ` is normal in
`μ`. -/
theorem iInf_isNormalIn {ι : Sort*} [Nonempty ι] {μ : LSubgroup G L} {η : ι → LSubgroup G L}
    (hη : ∀ i : ι, (η i).IsNormalIn μ) :
    (⨅ i : ι, η i).IsNormalIn μ := by
  rw [iInf]
  exact sInf_isNormalIn (Set.range_nonempty η) (by rintro _ ⟨i, rfl⟩; exact hη i)

/-- Level-subgroup characterization of normality: for `η ≤ μ`, `η` is normal in `μ` iff for
every `a ≤ η 1`, the level subgroup `η.levelSubgroup a ha` is normal in
`μ.levelSubgroup a _`. -/
theorem lev_norsgp (μ η : LSubgroup G L) (hημ : η ≤ μ) :
    η.IsNormalIn μ ↔
      ∀ (a : L) (ha : a ≤ η 1),
        ((η.levelSubgroup a ha).subgroupOf (μ.levelSubgroup a (ha.trans (hημ 1)))).Normal :=
  LSubgroup.isNormalIn_iff_forall_levelSubgroup_normal hημ

/-- Level-set conjugation characterization of normality: for `η ≤ μ`, `η` is normal in `μ`
iff every nonempty level subset of `η` is closed under conjugation by the corresponding level
subset of `μ`. -/
theorem lev_norsgp_nonempty_level (μ η : LSubgroup G L) (hημ : η ≤ μ) :
    η.IsNormalIn μ ↔
      ∀ a : L, (LSubset.level η a).Nonempty →
        ∀ x ∈ LSubset.level η a, ∀ y ∈ LSubset.level μ a,
          y * x * y⁻¹ ∈ LSubset.level η a := by
  rw [LSubgroup.isNormalIn_iff_forall_nonempty_level]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hημ, h⟩⟩

end LSubgroups

section Generation

variable {G L : Type*} [Group G] [Order.Frame L]

/-- Explicit level-cut formula for the $L$-subgroup `LSubgroup.gen η` generated by an
$L$-subset `η ≤ μ` over a frame `L`, together with `LSubgroup.gen η ≤ μ`. -/
theorem gen_form (μ : LSubgroup G L) {η : G → L} (hημ : η ≤ μ) :
    LSubgroup.gen η ≤ μ ∧
      ∀ x : G, (LSubgroup.gen η) x =
        ⨆ a ≤ LSubset.tip η, ⨆ (_ : x ∈ Subgroup.closure (LSubset.level η a)), a :=
  ⟨LSubgroup.gen_le hημ, LSubgroup.gen_form η⟩

/-- When `η ≤ μ` has the sup-property over a frame `L`, `LSubgroup.gen η ≤ μ` and the level
subsets of `LSubgroup.gen η` at thresholds `b ≤ LSubset.tip η` agree with the subgroup
closures of `LSubset.level η b`. -/
theorem gen_sup (μ : LSubgroup G L) {η : G → L} (hημ : η ≤ μ)
    (hsup : LSubset.HasSupProperty η) :
    LSubgroup.gen η ≤ μ ∧
      ∀ b : L, b ≤ LSubset.tip η →
        LSubset.level (LSubgroup.gen η) b = (Subgroup.closure (LSubset.level η b) : Set G) :=
  ⟨LSubgroup.gen_le hημ, fun b hb ↦ LSubgroup.gen_sup hsup b hb⟩

end Generation

end Papers.arxiv_2506_21652
