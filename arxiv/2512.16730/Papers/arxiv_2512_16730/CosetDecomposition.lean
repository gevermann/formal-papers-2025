module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep R. Murthy, "A note on the triple
   product property for finite groups with abelian normal subgroups of prime index",
   arXiv:2512.16730 (2026-01-09), https://arxiv.org/abs/2512.16730v7.
   Original paper copyright (c) 2025-2026 Sandeep R. Murthy, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensors is implied.
   See README.md. -/

public import PaperLib.GroupTheory.Finite.TripleProduct.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.Finite.TripleProduct.Capacity

/-!
# Coset Decomposition, Support Bounds, and Disjoint Coset Families for TPP Triples

This module formalizes the coset-decomposition machinery for subsets and subgroups satisfying the
triple product property (TPP) relative to a subgroup `H ≤ G`, together with concrete witnesses on
`Equiv.Perm (Fin 3)`, following Sections 2 and 3 of Sandeep R. Murthy, *A note on the triple
product property for finite groups with abelian normal subgroups of prime index*
(`arXiv:2512.16730v7`):

1. **Coset slices and `H`-supports**: `cosetSlice H S c = S ∩ (QuotientGroup.mk ⁻¹' {c})` and
   `cosetSupport H S = {c : G ⧸ H | (cosetSlice H S c).Nonempty}`, together with left-coset
   rewrite rules, image characterization `cosetSupport H S = QuotientGroup.mk '' S`, and unit
   coset membership.
2. **Cardinality, quotient-subgroup structure, and size bounds via `H`-supports**: the canonical
   bijection `quotientSubgroupOfEquivCosetSupport H S : (S ⧸ H.subgroupOf S) ≃ cosetSupport H S`,
   the unconditional index identities `Nat.card (cosetSupport H S) = H.relIndex S` and
   `Nat.card S = Nat.card (cosetSupport H S) * Nat.card (S ⊓ H : Subgroup G)`, the image subgroup
   `cosetSupportSubgroup H S ≤ G ⧸ H` when `[H.Normal]`, and the triple size bounds in `ℕ` and `ℝ`
   when `H` is abelian and normal.
3. **Restricted join subgroup and pairwise disjoint left cosets in `H`**: the subgroup
   `restrictionJoin H S T U = S.subgroupOf H ⊔ T.subgroupOf H ⊔ U.subgroupOf H ≤ H`, its ambient
   carrier `((S ⊓ H) : Set G) * (T ⊓ H) * (U ⊓ H)` and cardinality under `[IsMulCommutative H]`,
   the coset-translate identity for `(cosetSlice H S c)⁻¹ * cosetSlice H T c * (U ⊓ H)` and its
   quotient class `leftCosetOfSupport H U hc : H ⧸ restrictionJoin H S T U`, non-triviality for
   `c ≠ 1`, pairwise disjointness along `cosetSupport H S ∩ cosetSupport H T` when
   `[(U ⊓ H).Normal]`, and cross-family disjointness between `(S, T, U)` and `(S, U, T)` whenever
   `c₁ ≠ 1 ∨ c₂ ≠ 1` (as well as the dichotomy under `c₂ ∈ cosetSupport H T ∩ cosetSupport H U`
   and `c₁ ≠ c₂`).
4. **Concrete witnesses on `Equiv.Perm (Fin 3)`**:
   - `exists_basicTripleProduct_natCard_mul_eq_four_and_six` and
     `exists_basicTripleProduct_natCard_mul_ne` give a basic subset TPP triple `(S, T, U)` in
     `Equiv.Perm (Fin 3)` with `S ≠ T` and `Nat.card (S * T) = 4 ≠ 6 = Nat.card S * Nat.card T`,
     witnessing that Proposition 2.5(1) (`\label{PairSizes}`, lines 207–213) yields
     `|X⁻¹Y| = |X||Y|` rather than `|XY| = |X||Y|` for general basic subset TPP triples (for
     subgroups, `X⁻¹ = X`, so `|XY| = |X||Y|` holds unconditionally).
   - `exists_isTripleProduct_cosetSlice_cross_eq_empty` (together with
     `inv_cosetSlice_mul_cross_dichotomy_of_mem_mid_right`) gives a concrete sharpness witness for
     Lemma 3.3(3) (`\label{DisjTPPSets}`, line 277), showing why the hypothesis
     `c₂ ∈ cosetSupport H S` (stated in `arXiv:2512.16730v7` as `yH ∈ S̄ ∩ Ū` with at least one
     of `xH, yH` non-trivial) cannot be replaced by `c₂ ∈ cosetSupport H T ∩ cosetSupport H U`:
     with `H = alternatingGroup (Fin 3)`, `(cosetSlice H S c₂)⁻¹ * cosetSlice H U c₂ * (T ⊓ H)`
     can be empty and hence not a coset of `restrictionJoin H S T U` in `H`.

## Main declarations

- **Coset slices and `H`-supports**:
  `Papers.arxiv_2512_16730.cosetSlice`, `Papers.arxiv_2512_16730.cosetSlice_def`,
  `Papers.arxiv_2512_16730.mem_cosetSlice_iff`, `Papers.arxiv_2512_16730.cosetSlice_mk`,
  `Papers.arxiv_2512_16730.cosetSlice_mk_one`, `Papers.arxiv_2512_16730.cosetSlice_one`,
  `Papers.arxiv_2512_16730.cosetSupport`, `Papers.arxiv_2512_16730.cosetSupport_def`,
  `Papers.arxiv_2512_16730.mem_cosetSupport_iff`,
  `Papers.arxiv_2512_16730.cosetSupport_eq_image`,
  `Papers.arxiv_2512_16730.mem_cosetSupport_mk_iff`,
  `Papers.arxiv_2512_16730.one_mem_cosetSupport_of_one_mem`.
- **`H`-support cardinality, subgroup structure, and size bounds**:
  `Papers.arxiv_2512_16730.quotientSubgroupOfEquivCosetSupport`,
  `Papers.arxiv_2512_16730.quotientSubgroupOfEquivCosetSupport_apply_mk`,
  `Papers.arxiv_2512_16730.coe_quotientSubgroupOfEquivCosetSupport_mk`,
  `Papers.arxiv_2512_16730.natCard_cosetSupport_eq_relIndex`,
  `Papers.arxiv_2512_16730.natCard_eq_natCard_cosetSupport_mul_natCard_inf`,
  `Papers.arxiv_2512_16730.cosetSupportSubgroup`,
  `Papers.arxiv_2512_16730.cosetSupportSubgroup_def`,
  `Papers.arxiv_2512_16730.coe_cosetSupportSubgroup`,
  `Papers.arxiv_2512_16730.natCard_cosetSupportSubgroup`,
  `Papers.arxiv_2512_16730.natCard_triple_mul_le_relIndex_mul_natCard`,
  `Papers.arxiv_2512_16730.natCard_triple_mul_le_relIndex_div_index_mul_natCard`.
- **Restricted join and disjoint coset families in `H`**:
  `Papers.arxiv_2512_16730.restrictionJoin`, `Papers.arxiv_2512_16730.restrictionJoin_def`,
  `Papers.arxiv_2512_16730.restrictionJoin_swap_mid_right`,
  `Papers.arxiv_2512_16730.coe_map_subtype_restrictionJoin`,
  `Papers.arxiv_2512_16730.natCard_restrictionJoin`,
  `Papers.arxiv_2512_16730.inv_mul_mem_of_mem_cosetSlice`,
  `Papers.arxiv_2512_16730.inv_cosetSlice_mul_cosetSlice_mul_inf_eq_smul`,
  `Papers.arxiv_2512_16730.leftCosetOfSupport`,
  `Papers.arxiv_2512_16730.leftCosetOfSupport_def`,
  `Papers.arxiv_2512_16730.leftCosetOfSupport_eq_mk`,
  `Papers.arxiv_2512_16730.mk_eq_leftCosetOfSupport_iff`,
  `Papers.arxiv_2512_16730.disjoint_inv_cosetSlice_mul_of_ne_one`,
  `Papers.arxiv_2512_16730.inv_cosetSlice_mul_ne_of_ne_one`,
  `Papers.arxiv_2512_16730.leftCosetOfSupport_ne_one`,
  `Papers.arxiv_2512_16730.disjoint_inv_cosetSlice_mul_of_ne`,
  `Papers.arxiv_2512_16730.inv_cosetSlice_mul_ne_of_ne`,
  `Papers.arxiv_2512_16730.leftCosetOfSupport_ne_of_ne`,
  `Papers.arxiv_2512_16730.disjoint_inv_cosetSlice_mul_cross_of_ne_one`,
  `Papers.arxiv_2512_16730.inv_cosetSlice_mul_cross_ne_of_ne_one`,
  `Papers.arxiv_2512_16730.leftCosetOfSupport_ne_quotientEquivOfEq_of_ne_one`,
  `Papers.arxiv_2512_16730.disjoint_inv_cosetSlice_mul_cross_of_ne`,
  `Papers.arxiv_2512_16730.inv_cosetSlice_mul_cross_ne_of_ne`,
  `Papers.arxiv_2512_16730.leftCosetOfSupport_ne_quotientEquivOfEq_of_ne`,
  `Papers.arxiv_2512_16730.inv_cosetSlice_mul_cross_dichotomy_of_mem_mid_right`.
- **Concrete witnesses on `Equiv.Perm (Fin 3)`**:
  `Papers.arxiv_2512_16730.exists_basicTripleProduct_natCard_mul_ne`,
  `Papers.arxiv_2512_16730.exists_basicTripleProduct_natCard_mul_eq_four_and_six`,
  `Papers.arxiv_2512_16730.exists_isTripleProduct_cosetSlice_cross_eq_empty`.

## Source correspondence

- `subgroup-tpp-ratio-paper.tex` (`arXiv:2512.16730v7`):
  - Section 2, Proposition 2.5 (`\label{PairSizes}`, lines 207–213): concrete `Equiv.Perm (Fin 3)`
    witness for part (1) (`|X⁻¹Y| = |X||Y|` vs. `|XY| = |X||Y|` for general basic subset TPP
    triples).
  - Section 3, Definition 3.1 (`\label{CosetDecomp}`, lines 221–222): left-coset slices and
    `H`-supports.
  - Section 3, Observation 3.2 (`\label{CosetM}`, lines 224–257): parts (1)–(3), support index
    identity, quotient subgroup structure, and subgroup TPP triple size bound.
  - Section 3, Lemma 3.3 (`\label{DisjTPPSets}`, lines 265–312): parts (1)–(3), coset translates of
    `S₀T₀U₀` in `H` and their mutual distinctness. Note that in `arXiv:2512.16730v7`, Lemma 3.3(3)
    (line 277) states `yH ∈ S̄ ∩ Ū` and "at least one of them is non-trivial";
    `exists_isTripleProduct_cosetSlice_cross_eq_empty` and
    `inv_cosetSlice_mul_cross_dichotomy_of_mem_mid_right` record the sharpness of requiring
    `c₂ ∈ cosetSupport H S` rather than `c₂ ∈ cosetSupport H T ∩ cosetSupport H U`.
-/

public section

namespace Papers.arxiv_2512_16730

open scoped Pointwise

open PaperLib

/-! ### 1. Coset Slices and `H`-Support -/

section CosetDecomp

open Subgroup

variable {G : Type*} [Group G]

/-- The *`c`-slice* `S ∩ π⁻¹({c})` of a subset `S ⊆ G` along a left coset `c : G ⧸ H`. -/
def cosetSlice (H : Subgroup G) (S : Set G) (c : G ⧸ H) : Set G :=
  S ∩ (QuotientGroup.mk ⁻¹' {c})

/-- Definitional unfolding of `cosetSlice`. -/
theorem cosetSlice_def (H : Subgroup G) (S : Set G) (c : G ⧸ H) :
    cosetSlice H S c = S ∩ (QuotientGroup.mk ⁻¹' {c}) := by
  rfl

@[simp, grind =]
theorem mem_cosetSlice_iff {H : Subgroup G} {S : Set G} {c : G ⧸ H} {g : G} :
    g ∈ cosetSlice H S c ↔ g ∈ S ∧ (g : G ⧸ H) = c := by
  rfl

/-- For any `x : G`, the coset slice of `S` along `(x : G ⧸ H)` equals `S ∩ (x • H)`. -/
theorem cosetSlice_mk (H : Subgroup G) (S : Set G) (x : G) :
    cosetSlice H S (x : G ⧸ H) = S ∩ (x • (H : Set G)) := by
  ext g
  rw [mem_cosetSlice_iff, Set.mem_inter_iff, ← QuotientGroup.eq_class_eq_leftCoset]
  rfl

/-- Along the base coset `((1 : G) : G ⧸ H)`, the coset slice of `S` equals `S ∩ H`. -/
theorem cosetSlice_mk_one (H : Subgroup G) (S : Set G) :
    cosetSlice H S ((1 : G) : G ⧸ H) = S ∩ (H : Set G) := by
  rw [cosetSlice_mk, one_smul]

/-- When `H` is normal in `G`, the coset slice of `S` at `1 : G ⧸ H` equals `S ∩ H`. -/
@[simp]
theorem cosetSlice_one (H : Subgroup G) [H.Normal] (S : Set G) :
    cosetSlice H S 1 = S ∩ (H : Set G) := by
  rw [← QuotientGroup.mk_one, cosetSlice_mk_one]

/-- The *`H`-support* of a subset `S ⊆ G`, consisting of all left cosets `c : G ⧸ H` whose slice
`cosetSlice H S c` is nonempty. -/
def cosetSupport (H : Subgroup G) (S : Set G) : Set (G ⧸ H) :=
  { c : G ⧸ H | (cosetSlice H S c).Nonempty }

/-- Definitional unfolding of `cosetSupport`. -/
theorem cosetSupport_def (H : Subgroup G) (S : Set G) :
    cosetSupport H S = { c : G ⧸ H | (cosetSlice H S c).Nonempty } := by
  rfl

@[simp, grind =]
theorem mem_cosetSupport_iff {H : Subgroup G} {S : Set G} {c : G ⧸ H} :
    c ∈ cosetSupport H S ↔ (cosetSlice H S c).Nonempty := by
  rfl

/-- The `H`-support of `S` equals the image of `S` under the canonical quotient map `G → G ⧸ H`. -/
theorem cosetSupport_eq_image (H : Subgroup G) (S : Set G) :
    cosetSupport H S = QuotientGroup.mk '' S := by
  ext c
  rw [mem_cosetSupport_iff, Set.mem_image]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, (mem_cosetSlice_iff.mp hg).1, (mem_cosetSlice_iff.mp hg).2⟩,
    fun ⟨g, hgS, hgc⟩ ↦ ⟨g, mem_cosetSlice_iff.mpr ⟨hgS, hgc⟩⟩⟩

/-- A left coset `(x : G ⧸ H)` belongs to `cosetSupport H S` if and only if `S ∩ (x • H)` is
nonempty. -/
theorem mem_cosetSupport_mk_iff {H : Subgroup G} {S : Set G} {x : G} :
    (x : G ⧸ H) ∈ cosetSupport H S ↔ (S ∩ (x • (H : Set G))).Nonempty := by
  rw [mem_cosetSupport_iff, cosetSlice_mk]

/-- When `H` is normal in `G` and `(1 : G) ∈ S`, the identity coset `1 : G ⧸ H` belongs to
`cosetSupport H S`. -/
theorem one_mem_cosetSupport_of_one_mem {H : Subgroup G} [H.Normal] {S : Set G}
    (h1 : (1 : G) ∈ S) : (1 : G ⧸ H) ∈ cosetSupport H S :=
  mem_cosetSupport_iff.mpr ⟨1, mem_cosetSlice_iff.mpr ⟨h1, QuotientGroup.mk_one H⟩⟩

end CosetDecomp

/-! ### 2. `H`-Support Cardinality, Quotient Subgroups, and Size Bounds -/

section CosetM

open Subgroup

variable {G : Type*} [Group G]

private def quotientSubgroupOfToCosetSupport (H S : Subgroup G)
    (q : S ⧸ H.subgroupOf S) : cosetSupport H (S : Set G) :=
  Quotient.liftOn' q
    (fun s : S ↦ ⟨((s : G) : G ⧸ H), ⟨(s : G), s.2, rfl⟩⟩)
    fun a b hab ↦ Subtype.ext <| QuotientGroup.eq.mpr <| by
      simpa only [QuotientGroup.leftRel_apply, mem_subgroupOf, Subgroup.coe_mul,
        Subgroup.coe_inv] using hab

private lemma bijective_quotientSubgroupOfToCosetSupport (H S : Subgroup G) :
    Function.Bijective (quotientSubgroupOfToCosetSupport H S) := by
  refine ⟨?_, ?_⟩
  · intro q₁ q₂
    refine QuotientGroup.induction_on q₁ fun a ↦ QuotientGroup.induction_on q₂ fun b hq ↦ ?_
    have hab : ((a : G) : G ⧸ H) = ((b : G) : G ⧸ H) := congr_arg Subtype.val hq
    exact QuotientGroup.eq.mpr (mem_subgroupOf.mpr (QuotientGroup.eq.mp hab))
  · rintro ⟨c, ⟨g, hgS, rfl⟩⟩
    exact ⟨(⟨g, hgS⟩ : S), rfl⟩

/-- Canonical bijection between the left coset space `S ⧸ H.subgroupOf S` and the `H`-support
`cosetSupport H (S : Set G)` of a subgroup `S ≤ G`. -/
noncomputable def quotientSubgroupOfEquivCosetSupport (H S : Subgroup G) :
    (S ⧸ H.subgroupOf S) ≃ cosetSupport H (S : Set G) :=
  Equiv.ofBijective (quotientSubgroupOfToCosetSupport H S)
    (bijective_quotientSubgroupOfToCosetSupport H S)

/-- Evaluation of `quotientSubgroupOfEquivCosetSupport H S` on `(s : S ⧸ H.subgroupOf S)`. -/
theorem quotientSubgroupOfEquivCosetSupport_apply_mk (H S : Subgroup G) (s : S) :
    quotientSubgroupOfEquivCosetSupport H S (s : S ⧸ H.subgroupOf S) =
      ⟨((s : G) : G ⧸ H),
        mem_cosetSupport_iff.mpr ⟨(s : G), mem_cosetSlice_iff.mpr ⟨s.2, rfl⟩⟩⟩ := by
  rfl

@[simp]
theorem coe_quotientSubgroupOfEquivCosetSupport_mk (H S : Subgroup G) (s : S) :
    (quotientSubgroupOfEquivCosetSupport H S (s : S ⧸ H.subgroupOf S) : G ⧸ H) =
      ((s : G) : G ⧸ H) := by
  rfl

/-- For any subgroups `H, S ≤ G`, the cardinality of `cosetSupport H (S : Set G)` equals the
relative index `H.relIndex S` (`|S : S ∩ H|`). -/
theorem natCard_cosetSupport_eq_relIndex (H S : Subgroup G) :
    Nat.card (cosetSupport H (S : Set G)) = H.relIndex S :=
  (Nat.card_congr (quotientSubgroupOfEquivCosetSupport H S)).symm

/-- For any subgroups `H, S ≤ G`, `Nat.card S` factors as the cardinality of the `H`-support of `S`
times `Nat.card (S ⊓ H : Subgroup G)`. -/
theorem natCard_eq_natCard_cosetSupport_mul_natCard_inf (H S : Subgroup G) :
    Nat.card S = Nat.card (cosetSupport H (S : Set G)) * Nat.card (S ⊓ H : Subgroup G) := by
  rw [natCard_cosetSupport_eq_relIndex, inf_comm]
  exact (H.relIndex_mul_card S).symm

/-- When `H` is normal in `G`, the `H`-support of a subgroup `S ≤ G` carries a canonical subgroup
structure `S.map (QuotientGroup.mk' H)` in `G ⧸ H`. -/
def cosetSupportSubgroup (H : Subgroup G) [H.Normal] (S : Subgroup G) : Subgroup (G ⧸ H) :=
  S.map (QuotientGroup.mk' H)

/-- Definitional unfolding of `cosetSupportSubgroup`. -/
theorem cosetSupportSubgroup_def (H : Subgroup G) [H.Normal] (S : Subgroup G) :
    cosetSupportSubgroup H S = S.map (QuotientGroup.mk' H) := by
  rfl

@[simp]
theorem coe_cosetSupportSubgroup (H : Subgroup G) [H.Normal] (S : Subgroup G) :
    (cosetSupportSubgroup H S : Set (G ⧸ H)) = cosetSupport H (S : Set G) := by
  rw [cosetSupportSubgroup_def, coe_map, QuotientGroup.coe_mk', cosetSupport_eq_image]

@[simp]
theorem natCard_cosetSupportSubgroup (H : Subgroup G) [H.Normal] (S : Subgroup G) :
    Nat.card (cosetSupportSubgroup H S) = H.relIndex S := by
  change Nat.card (cosetSupportSubgroup H S : Set (G ⧸ H)) = H.relIndex S
  rw [coe_cosetSupportSubgroup, natCard_cosetSupport_eq_relIndex]

private def subgroupOfEquivInf (H K : Subgroup G) : K.subgroupOf H ≃ (K ⊓ H : Subgroup G) where
  toFun x := ⟨x.1.1, x.2, x.1.2⟩
  invFun y := ⟨⟨y.1, y.2.2⟩, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma natCard_subgroupOf_eq_natCard_inf (H K : Subgroup G) :
    Nat.card (K.subgroupOf H) = Nat.card (K ⊓ H : Subgroup G) :=
  Nat.card_congr (subgroupOfEquivInf H K)

/-- For any subgroup TPP triple `(S, T, U)` of `G` and any finite abelian normal subgroup `H ≤ G`,
the triple size `Nat.card S * Nat.card T * Nat.card U` is at most
`H.relIndex S * H.relIndex T * H.relIndex U * Nat.card H`. -/
theorem natCard_triple_mul_le_relIndex_mul_natCard {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    [Finite H] :
    Nat.card S * Nat.card T * Nat.card U ≤
      H.relIndex S * H.relIndex T * H.relIndex U * Nat.card H := by
  have hcard : ∀ K : Subgroup G, Nat.card K = H.relIndex K * Nat.card (K.subgroupOf H) := fun K ↦ by
    rw [natCard_eq_natCard_cosetSupport_mul_natCard_inf H K, ← coe_cosetSupportSubgroup,
      ← natCard_subgroupOf_eq_natCard_inf]
    exact congr_arg (· * Nat.card (K.subgroupOf H)) (natCard_cosetSupportSubgroup H K)
  have hle : Nat.card (S.subgroupOf H) * Nat.card (T.subgroupOf H) * Nat.card (U.subgroupOf H) ≤
      Nat.card H :=
    (h.subgroupOf H).natCard_triple_mul_le
  calc Nat.card S * Nat.card T * Nat.card U
      = H.relIndex S * H.relIndex T * H.relIndex U *
          (Nat.card (S.subgroupOf H) * Nat.card (T.subgroupOf H) * Nat.card (U.subgroupOf H)) := by
          rw [hcard S, hcard T, hcard U]
          ring
    _ ≤ H.relIndex S * H.relIndex T * H.relIndex U * Nat.card H :=
          Nat.mul_le_mul_left _ hle

/-- In a finite group `G` with an abelian normal subgroup `H`, every subgroup TPP triple `(S, T, U)`
satisfies `(|S| * |T| * |U| : ℝ) ≤ (|S : S ∩ H| * |T : T ∩ H| * |U : U ∩ H|) / |G : H| * |G|`. -/
theorem natCard_triple_mul_le_relIndex_div_index_mul_natCard [Finite G]
    {S T U : Subgroup G} (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal]
    [IsMulCommutative H] :
    (Nat.card S * Nat.card T * Nat.card U : ℝ) ≤
      (H.relIndex S * H.relIndex T * H.relIndex U : ℝ) / (H.index : ℝ) * (Nat.card G : ℝ) := by
  have hnat := natCard_triple_mul_le_relIndex_mul_natCard h H
  have hcast : ((Nat.card S * Nat.card T * Nat.card U : ℕ) : ℝ) ≤
      ((H.relIndex S * H.relIndex T * H.relIndex U * Nat.card H : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  have hidx_ne : (H.index : ℝ) ≠ 0 := by
    exact_mod_cast H.index_ne_zero_of_finite
  have hG : (H.index : ℝ) * (Nat.card H : ℝ) = (Nat.card G : ℝ) := by
    exact_mod_cast H.index_mul_card
  have hH_eq : (Nat.card H : ℝ) = (Nat.card G : ℝ) / (H.index : ℝ) := by
    rw [← hG, mul_div_cancel_left₀ _ hidx_ne]
  push_cast at hcast
  calc (Nat.card S * Nat.card T * Nat.card U : ℝ)
      ≤ (H.relIndex S * H.relIndex T * H.relIndex U : ℝ) * (Nat.card H : ℝ) := hcast
    _ = (H.relIndex S * H.relIndex T * H.relIndex U : ℝ) / (H.index : ℝ) * (Nat.card G : ℝ) := by
        rw [hH_eq]
        ring

end CosetM

/-! ### 3. Restricted Join and Disjoint Coset Families in `H` -/

section DisjTPPSets

open Subgroup

variable {G : Type*} [Group G]

/-- The subgroup `(S.subgroupOf H) ⊔ (T.subgroupOf H) ⊔ (U.subgroupOf H)` of `H` generated by the
restrictions of `S`, `T`, and `U` to `H`. -/
def restrictionJoin (H S T U : Subgroup G) : Subgroup H :=
  S.subgroupOf H ⊔ T.subgroupOf H ⊔ U.subgroupOf H

/-- Definitional unfolding of `restrictionJoin`. -/
theorem restrictionJoin_def (H S T U : Subgroup G) :
    restrictionJoin H S T U = S.subgroupOf H ⊔ T.subgroupOf H ⊔ U.subgroupOf H := by
  rfl

/-- Swapping `T` and `U` leaves `restrictionJoin H S T U` unchanged. -/
theorem restrictionJoin_swap_mid_right (H S T U : Subgroup G) :
    restrictionJoin H S U T = restrictionJoin H S T U :=
  sup_right_comm (S.subgroupOf H) (U.subgroupOf H) (T.subgroupOf H)

private lemma image_subtype_subgroupOf (H K : Subgroup G) :
    (H.subtype : H → G) '' (K.subgroupOf H : Set H) = ((K ⊓ H : Subgroup G) : Set G) := by
  ext g
  simp only [Set.mem_image, SetLike.mem_coe, mem_subgroupOf, mem_inf, coe_subtype]
  exact ⟨fun ⟨x, hxK, hx_eq⟩ ↦ hx_eq ▸ ⟨hxK, x.2⟩, fun ⟨hgK, hgH⟩ ↦ ⟨⟨g, hgH⟩, hgK, rfl⟩⟩

/-- When `H` has commutative multiplication, the image in `G` of `restrictionJoin H S T U` equals
the pointwise product `((S ⊓ H) : Set G) * (T ⊓ H) * (U ⊓ H)`. -/
theorem coe_map_subtype_restrictionJoin (H : Subgroup G) [IsMulCommutative H]
    (S T U : Subgroup G) :
    (((restrictionJoin H S T U).map H.subtype : Subgroup G) : Set G) =
      ((S ⊓ H : Subgroup G) : Set G) * ((T ⊓ H : Subgroup G) : Set G) *
        ((U ⊓ H : Subgroup G) : Set G) := by
  rw [coe_map, restrictionJoin_def, coe_sup_three_of_isMulCommutative,
    Set.image_mul (H.subtype : H →* G), Set.image_mul (H.subtype : H →* G),
    image_subtype_subgroupOf, image_subtype_subgroupOf, image_subtype_subgroupOf]

/-- For any subgroup TPP triple `(S, T, U)` in `G` and any abelian subgroup `H ≤ G`, the restricted
join `restrictionJoin H S T U` has cardinality
`Nat.card (S ⊓ H : Subgroup G) * Nat.card (T ⊓ H : Subgroup G) * Nat.card (U ⊓ H : Subgroup G)`. -/
theorem natCard_restrictionJoin {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [IsMulCommutative H] :
    Nat.card (restrictionJoin H S T U) =
      Nat.card (S ⊓ H : Subgroup G) * Nat.card (T ⊓ H : Subgroup G) *
        Nat.card (U ⊓ H : Subgroup G) := by
  rw [restrictionJoin_def, (h.subgroupOf H).natCard_sup_three,
    natCard_subgroupOf_eq_natCard_inf, natCard_subgroupOf_eq_natCard_inf,
    natCard_subgroupOf_eq_natCard_inf]

/-- Elements `s ∈ cosetSlice H S c` and `t ∈ cosetSlice H T c` lying over the same left coset
`c : G ⧸ H` satisfy `s⁻¹ * t ∈ H`. -/
theorem inv_mul_mem_of_mem_cosetSlice {H : Subgroup G} {S T : Set G} {c : G ⧸ H} {s t : G}
    (hs : s ∈ cosetSlice H S c) (ht : t ∈ cosetSlice H T c) :
    s⁻¹ * t ∈ H :=
  QuotientGroup.eq.mp ((mem_cosetSlice_iff.mp hs).2.trans (mem_cosetSlice_iff.mp ht).2.symm)

private lemma mul_comm_of_mem_isMulCommutative {H : Subgroup G} [IsMulCommutative H] {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) : x * y = y * x :=
  congr_arg Subtype.val (mul_comm' (⟨x, hx⟩ : H) ⟨y, hy⟩)

/-- If `H ≤ G` has commutative multiplication and `s ∈ cosetSlice H S c`, `t ∈ cosetSlice H T c`,
then `(cosetSlice H S c)⁻¹ * cosetSlice H T c * (U ⊓ H)` equals the left translate of
`(S ⊓ H) * (T ⊓ H) * (U ⊓ H)` by `s⁻¹ * t ∈ H`. -/
theorem inv_cosetSlice_mul_cosetSlice_mul_inf_eq_smul {H : Subgroup G} [IsMulCommutative H]
    {S T : Subgroup G} (U : Subgroup G) {c : G ⧸ H} {s t : G}
    (hs : s ∈ cosetSlice H (S : Set G) c) (ht : t ∈ cosetSlice H (T : Set G) c) :
    (cosetSlice H (S : Set G) c)⁻¹ * cosetSlice H (T : Set G) c *
        ((U ⊓ H : Subgroup G) : Set G) =
      (s⁻¹ * t) • (((S ⊓ H : Subgroup G) : Set G) * ((T ⊓ H : Subgroup G) : Set G) *
        ((U ⊓ H : Subgroup G) : Set G)) := by
  have hstH : s⁻¹ * t ∈ H := inv_mul_mem_of_mem_cosetSlice hs ht
  rcases mem_cosetSlice_iff.mp hs with ⟨hsS, hsc⟩
  rcases mem_cosetSlice_iff.mp ht with ⟨htT, htc⟩
  ext g
  constructor
  · rintro ⟨xy, ⟨x, hx, t', ht', rfl⟩, u₀, hu₀, rfl⟩
    have hs' : x⁻¹ ∈ cosetSlice H (S : Set G) c := Set.mem_inv.mp hx
    let a : G := s⁻¹ * x⁻¹
    let b : G := t⁻¹ * t'
    have haH : a ∈ H := inv_mul_mem_of_mem_cosetSlice hs hs'
    have haS : a ∈ S := S.mul_mem (S.inv_mem hsS) (mem_cosetSlice_iff.mp hs').1
    have hbH : b ∈ H := inv_mul_mem_of_mem_cosetSlice ht ht'
    have hbT : b ∈ T := T.mul_mem (T.inv_mem htT) (mem_cosetSlice_iff.mp ht').1
    have hx_eq : x = a⁻¹ * s⁻¹ := by
      dsimp [a]
      simp [mul_assoc]
    have ht'_eq : t' = t * b := by
      dsimp [b]
      simp
    refine Set.mem_smul_set.mpr ⟨a⁻¹ * b * u₀, ?_, ?_⟩
    · exact Set.mul_mem_mul
        (Set.mul_mem_mul ((S ⊓ H).inv_mem ⟨haS, haH⟩) ⟨hbT, hbH⟩) hu₀
    · rw [hx_eq, ht'_eq]
      calc (s⁻¹ * t) * (a⁻¹ * b * u₀)
          = ((s⁻¹ * t) * a⁻¹) * b * u₀ := by simp [mul_assoc]
        _ = (a⁻¹ * (s⁻¹ * t)) * b * u₀ := by
            rw [mul_comm_of_mem_isMulCommutative hstH (H.inv_mem haH)]
        _ = a⁻¹ * s⁻¹ * (t * b) * u₀ := by simp [mul_assoc]
  · rintro ⟨w, ⟨ab, ⟨a, ha, b, hb, rfl⟩, u₀, hu₀, rfl⟩, rfl⟩
    let s' : G := s * a⁻¹
    let t' : G := t * b
    have hs' : s' ∈ cosetSlice H (S : Set G) c :=
      mem_cosetSlice_iff.mpr ⟨S.mul_mem hsS (S.inv_mem ha.1),
        (QuotientGroup.mk_mul_of_mem s (H.inv_mem ha.2)).trans hsc⟩
    have ht' : t' ∈ cosetSlice H (T : Set G) c :=
      mem_cosetSlice_iff.mpr ⟨T.mul_mem htT hb.1,
        (QuotientGroup.mk_mul_of_mem t hb.2).trans htc⟩
    have hmem : s'⁻¹ * t' * u₀ ∈
        (cosetSlice H (S : Set G) c)⁻¹ * cosetSlice H (T : Set G) c *
          ((U ⊓ H : Subgroup G) : Set G) :=
      Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr hs') ht') hu₀
    have heq : (s⁻¹ * t) * (a * b * u₀) = s'⁻¹ * t' * u₀ := by
      dsimp [s', t']
      calc (s⁻¹ * t) * (a * b * u₀)
          = ((s⁻¹ * t) * a) * b * u₀ := by simp [mul_assoc]
        _ = (a * (s⁻¹ * t)) * b * u₀ := by rw [mul_comm_of_mem_isMulCommutative hstH ha.2]
        _ = (s * a⁻¹)⁻¹ * (t * b) * u₀ := by simp [mul_assoc]
    change (s⁻¹ * t) * (a * b * u₀) ∈ _
    rwa [heq]

/-- Given a common support coset `c ∈ cosetSupport H S ∩ cosetSupport H T`, the associated left
coset in `H ⧸ restrictionJoin H S T U` represented by `s⁻¹ * t ∈ H` for chosen
`s ∈ cosetSlice H S c` and `t ∈ cosetSlice H T c`. -/
noncomputable def leftCosetOfSupport (H : Subgroup G) {S T : Subgroup G} (U : Subgroup G)
    {c : G ⧸ H} (hc : c ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G)) :
    H ⧸ restrictionJoin H S T U :=
  ((⟨(mem_cosetSupport_iff.mp hc.1).some⁻¹ * (mem_cosetSupport_iff.mp hc.2).some,
      inv_mul_mem_of_mem_cosetSlice (mem_cosetSupport_iff.mp hc.1).some_mem
        (mem_cosetSupport_iff.mp hc.2).some_mem⟩ : H) :
    H ⧸ restrictionJoin H S T U)

/-- Definitional unfolding of `leftCosetOfSupport`. -/
theorem leftCosetOfSupport_def (H : Subgroup G) {S T : Subgroup G} (U : Subgroup G)
    {c : G ⧸ H} (hc : c ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G)) :
    leftCosetOfSupport H U hc =
      ((⟨(mem_cosetSupport_iff.mp hc.1).some⁻¹ * (mem_cosetSupport_iff.mp hc.2).some,
          inv_mul_mem_of_mem_cosetSlice (mem_cosetSupport_iff.mp hc.1).some_mem
            (mem_cosetSupport_iff.mp hc.2).some_mem⟩ : H) :
        H ⧸ restrictionJoin H S T U) := by
  rfl

/-- When `H` has commutative multiplication, `leftCosetOfSupport H U hc` equals the class of
`s⁻¹ * t` in `H ⧸ restrictionJoin H S T U` for *every* choice of `s ∈ cosetSlice H S c` and
`t ∈ cosetSlice H T c`. -/
theorem leftCosetOfSupport_eq_mk {H : Subgroup G} [IsMulCommutative H] {S T : Subgroup G}
    (U : Subgroup G) {c : G ⧸ H}
    (hc : c ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G))
    {s t : G} (hs : s ∈ cosetSlice H (S : Set G) c) (ht : t ∈ cosetSlice H (T : Set G) c) :
    leftCosetOfSupport H U hc =
      ((⟨s⁻¹ * t, inv_mul_mem_of_mem_cosetSlice hs ht⟩ : H) : H ⧸ restrictionJoin H S T U) := by
  rw [leftCosetOfSupport_def, QuotientGroup.eq]
  let s₀ : G := (mem_cosetSupport_iff.mp hc.1).some
  let t₀ : G := (mem_cosetSupport_iff.mp hc.2).some
  have hs₀ : s₀ ∈ cosetSlice H (S : Set G) c := (mem_cosetSupport_iff.mp hc.1).some_mem
  have ht₀ : t₀ ∈ cosetSlice H (T : Set G) c := (mem_cosetSupport_iff.mp hc.2).some_mem
  have haH : s⁻¹ * s₀ ∈ H := inv_mul_mem_of_mem_cosetSlice hs hs₀
  have haS : s⁻¹ * s₀ ∈ S :=
    S.mul_mem (S.inv_mem (mem_cosetSlice_iff.mp hs).1) (mem_cosetSlice_iff.mp hs₀).1
  have hbH : t₀⁻¹ * t ∈ H := inv_mul_mem_of_mem_cosetSlice ht₀ ht
  have hbT : t₀⁻¹ * t ∈ T :=
    T.mul_mem (T.inv_mem (mem_cosetSlice_iff.mp ht₀).1) (mem_cosetSlice_iff.mp ht).1
  let a : H := ⟨s⁻¹ * s₀, haH⟩
  let b : H := ⟨t₀⁻¹ * t, hbH⟩
  have ha_mem : a ∈ restrictionJoin H S T U :=
    mem_sup_left (mem_sup_left (mem_subgroupOf.mpr haS))
  have hb_mem : b ∈ restrictionJoin H S T U :=
    mem_sup_left (mem_sup_right (mem_subgroupOf.mpr hbT))
  have hprod : (⟨s₀⁻¹ * t₀, inv_mul_mem_of_mem_cosetSlice hs₀ ht₀⟩ : H)⁻¹ *
      ⟨s⁻¹ * t, inv_mul_mem_of_mem_cosetSlice hs ht⟩ = a * b := by
    apply Subtype.ext
    dsimp [a, b]
    have hcomm := mul_comm_of_mem_isMulCommutative (inv_mul_mem_of_mem_cosetSlice ht₀ hs₀) haH
    calc (s₀⁻¹ * t₀)⁻¹ * (s⁻¹ * t)
        = (t₀⁻¹ * s₀) * (s⁻¹ * t) := by simp [mul_inv_rev]
      _ = ((t₀⁻¹ * s₀) * (s⁻¹ * s₀)) * (s₀⁻¹ * t) := by simp [mul_assoc]
      _ = ((s⁻¹ * s₀) * (t₀⁻¹ * s₀)) * (s₀⁻¹ * t) := by rw [hcomm]
      _ = (s⁻¹ * s₀) * (t₀⁻¹ * t) := by simp [mul_assoc]
  rw [restrictionJoin_def] at ha_mem hb_mem ⊢
  rw [hprod]
  exact (S.subgroupOf H ⊔ T.subgroupOf H ⊔ U.subgroupOf H).mul_mem ha_mem hb_mem

/-- Membership characterization of `leftCosetOfSupport H U hc`: for `x : H`, its quotient class in
`H ⧸ restrictionJoin H S T U` equals `leftCosetOfSupport H U hc` if and only if `(x : G)` lies in
`(cosetSlice H S c)⁻¹ * cosetSlice H T c * (U ⊓ H)`. -/
@[simp]
theorem mk_eq_leftCosetOfSupport_iff {H : Subgroup G} [IsMulCommutative H] {S T : Subgroup G}
    (U : Subgroup G) {c : G ⧸ H}
    (hc : c ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G)) {x : H} :
    (x : H ⧸ restrictionJoin H S T U) = leftCosetOfSupport H U hc ↔
      (x : G) ∈ (cosetSlice H (S : Set G) c)⁻¹ * cosetSlice H (T : Set G) c *
        ((U ⊓ H : Subgroup G) : Set G) := by
  let s : G := (mem_cosetSupport_iff.mp hc.1).some
  let t : G := (mem_cosetSupport_iff.mp hc.2).some
  have hs : s ∈ cosetSlice H (S : Set G) c := (mem_cosetSupport_iff.mp hc.1).some_mem
  have ht : t ∈ cosetSlice H (T : Set G) c := (mem_cosetSupport_iff.mp hc.2).some_mem
  let hst : H := ⟨s⁻¹ * t, inv_mul_mem_of_mem_cosetSlice hs ht⟩
  rw [leftCosetOfSupport_eq_mk U hc hs ht,
    inv_cosetSlice_mul_cosetSlice_mul_inf_eq_smul U hs ht,
    ← coe_map_subtype_restrictionJoin H S T U, eq_comm, QuotientGroup.eq]
  constructor
  · intro hmem
    refine Set.mem_smul_set.mpr ⟨(hst⁻¹ * x : H), ?_, ?_⟩
    · exact mem_map.mpr ⟨hst⁻¹ * x, hmem, rfl⟩
    · simp [hst, smul_eq_mul, mul_assoc]
  · rintro ⟨g, hg, hg_eq⟩
    rcases mem_map.mp hg with ⟨y, hy, rfl⟩
    have hy_eq : hst⁻¹ * x = y := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← hg_eq]
      simp [hst, smul_eq_mul, mul_assoc]
    exact hy_eq ▸ hy

private lemma nonempty_inv_cosetSlice_mul {H S T : Subgroup G} (U : Subgroup G) {c : G ⧸ H}
    (hc : c ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G)) :
    ((cosetSlice H (S : Set G) c)⁻¹ * cosetSlice H (T : Set G) c *
      ((U ⊓ H : Subgroup G) : Set G)).Nonempty := by
  rcases mem_cosetSupport_iff.mp hc.1 with ⟨s, hs⟩
  rcases mem_cosetSupport_iff.mp hc.2 with ⟨t, ht⟩
  exact ⟨s⁻¹ * t * 1,
    Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr hs) ht) (U ⊓ H).one_mem⟩

private lemma ne_one_or_ne_one_of_ne {H : Subgroup G} [H.Normal] {c₁ c₂ : G ⧸ H}
    (hc : c₁ ≠ c₂) : c₁ ≠ 1 ∨ c₂ ≠ 1 := by
  by_cases h1 : c₁ = 1
  · exact Or.inr fun h2 ↦ hc (h1.trans h2.symm)
  · exact Or.inl h1

/-- For any subgroup `H ≤ G` and any subgroup TPP triple `(S, T, U)` such that `U ⊓ H` is normal in
`G`, distinct cosets `c₁ ≠ c₂` in `G ⧸ H` yield disjoint sets
`(cosetSlice H S c₁)⁻¹ * cosetSlice H T c₁ * (U ⊓ H)` and
`(cosetSlice H S c₂)⁻¹ * cosetSlice H T c₂ * (U ⊓ H)`. -/
theorem disjoint_inv_cosetSlice_mul_of_ne {H S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) [(U ⊓ H : Subgroup G).Normal]
    {c₁ c₂ : G ⧸ H} (hc : c₁ ≠ c₂) :
    Disjoint
      ((cosetSlice H (S : Set G) c₁)⁻¹ * cosetSlice H (T : Set G) c₁ *
        ((U ⊓ H : Subgroup G) : Set G))
      ((cosetSlice H (S : Set G) c₂)⁻¹ * cosetSlice H (T : Set G) c₂ *
        ((U ⊓ H : Subgroup G) : Set G)) := by
  rw [Set.disjoint_left]
  rintro g ⟨_, ⟨x₁, hx₁, t₁, ht₁, rfl⟩, u₁, hu₁, rfl⟩ ⟨_, ⟨x₂, hx₂, t₂, ht₂, rfl⟩, u₂, hu₂, heq⟩
  rcases mem_cosetSlice_iff.mp (Set.mem_inv.mp hx₁) with ⟨hs₁S, hs₁c⟩
  rcases mem_cosetSlice_iff.mp (Set.mem_inv.mp hx₂) with ⟨hs₂S, hs₂c⟩
  rcases mem_cosetSlice_iff.mp ht₁ with ⟨ht₁T, -⟩
  rcases mem_cosetSlice_iff.mp ht₂ with ⟨ht₂T, -⟩
  let s₁ : G := x₁⁻¹
  let s₂ : G := x₂⁻¹
  have hrel : s₁⁻¹ * t₁ * u₁ = s₂⁻¹ * t₂ * u₂ := by
    simpa [s₁, s₂] using heq.symm
  have hmul : (s₁ * s₂⁻¹) * (t₂ * t₁⁻¹) * (t₁ * (u₂ * u₁⁻¹) * t₁⁻¹) = 1 := by
    have hstep : t₁ * u₁ = s₁ * (s₂⁻¹ * t₂ * u₂) := by
      rw [← hrel]
      simp [mul_assoc]
    calc (s₁ * s₂⁻¹) * (t₂ * t₁⁻¹) * (t₁ * (u₂ * u₁⁻¹) * t₁⁻¹)
        = (s₁ * (s₂⁻¹ * t₂ * u₂)) * u₁⁻¹ * t₁⁻¹ := by simp [mul_assoc]
      _ = (t₁ * u₁) * u₁⁻¹ * t₁⁻¹ := by rw [← hstep]
      _ = 1 := by simp
  have hu_conj : t₁ * (u₂ * u₁⁻¹) * t₁⁻¹ ∈ (U ⊓ H : Subgroup G) :=
    Subgroup.Normal.conj_mem (u₂ * u₁⁻¹) ((U ⊓ H).mul_mem hu₂ ((U ⊓ H).inv_mem hu₁)) t₁
  have hs_one : s₁ * s₂⁻¹ = 1 :=
    (isTripleProduct_iff.mp h
      (S.mul_mem hs₁S (S.inv_mem hs₂S))
      (T.mul_mem ht₂T (T.inv_mem ht₁T))
      hu_conj.1 hmul).1
  have hs_eq : s₁ = s₂ := mul_inv_eq_one.mp hs_one
  exact hc (hs₁c.symm.trans ((congr_arg (QuotientGroup.mk (s := H)) hs_eq).trans hs₂c))

/-- For any subgroup `H ≤ G`, a subgroup TPP triple `(S, T, U)` with `U ⊓ H` normal in `G`, and
distinct cosets `c₁, c₂ : G ⧸ H` with `c₁ ∈ cosetSupport H S ∩ cosetSupport H T`, the sets
`(cosetSlice H S c₁)⁻¹ * cosetSlice H T c₁ * (U ⊓ H)` and
`(cosetSlice H S c₂)⁻¹ * cosetSlice H T c₂ * (U ⊓ H)` are unequal. -/
theorem inv_cosetSlice_mul_ne_of_ne {H S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) [(U ⊓ H : Subgroup G).Normal]
    {c₁ c₂ : G ⧸ H}
    (hc₁ : c₁ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G))
    (hc : c₁ ≠ c₂) :
    (cosetSlice H (S : Set G) c₁)⁻¹ * cosetSlice H (T : Set G) c₁ *
        ((U ⊓ H : Subgroup G) : Set G) ≠
      (cosetSlice H (S : Set G) c₂)⁻¹ * cosetSlice H (T : Set G) c₂ *
        ((U ⊓ H : Subgroup G) : Set G) := by
  intro heq
  rcases nonempty_inv_cosetSlice_mul U hc₁ with ⟨g, hg⟩
  exact Set.disjoint_left.mp (disjoint_inv_cosetSlice_mul_of_ne h hc) hg (heq ▸ hg)

/-- For an abelian subgroup `H ≤ G`, a subgroup TPP triple `(S, T, U)` with `U ⊓ H` normal in `G`,
and distinct common support cosets `c₁, c₂ ∈ cosetSupport H S ∩ cosetSupport H T`, the quotient
elements `leftCosetOfSupport H U hc₁` and `leftCosetOfSupport H U hc₂` are distinct. -/
theorem leftCosetOfSupport_ne_of_ne {H : Subgroup G} [IsMulCommutative H]
    {S T U : Subgroup G} (h : Subgroup.IsTripleProduct S T U) [(U ⊓ H : Subgroup G).Normal]
    {c₁ c₂ : G ⧸ H}
    (hc₁ : c₁ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G))
    (hc₂ : c₂ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G))
    (hc : c₁ ≠ c₂) :
    leftCosetOfSupport H U hc₁ ≠ leftCosetOfSupport H U hc₂ := by
  intro heq
  rcases QuotientGroup.mk_surjective (leftCosetOfSupport H U hc₁) with ⟨x, hx⟩
  have hx₁ : (x : G) ∈ (cosetSlice H (S : Set G) c₁)⁻¹ * cosetSlice H (T : Set G) c₁ *
      ((U ⊓ H : Subgroup G) : Set G) :=
    (mk_eq_leftCosetOfSupport_iff U hc₁).mp hx
  have hx₂ : (x : G) ∈ (cosetSlice H (S : Set G) c₂)⁻¹ * cosetSlice H (T : Set G) c₂ *
      ((U ⊓ H : Subgroup G) : Set G) :=
    (mk_eq_leftCosetOfSupport_iff U hc₂).mp (hx.trans heq)
  exact Set.disjoint_left.mp (disjoint_inv_cosetSlice_mul_of_ne h hc) hx₁ hx₂

section NormalAbelian

variable {H : Subgroup G} [H.Normal] [IsMulCommutative H]

/-- For an abelian normal subgroup `H ≤ G` and a subgroup TPP triple `(S, T, U)`, if `c : G ⧸ H` is
non-trivial (`c ≠ 1`), then `(cosetSlice H S c)⁻¹ * cosetSlice H T c * (U ⊓ H)` is disjoint from
`(S ⊓ H) * (T ⊓ H) * (U ⊓ H)`. -/
theorem disjoint_inv_cosetSlice_mul_of_ne_one {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) {c : G ⧸ H} (hc1 : c ≠ 1) :
    Disjoint
      ((cosetSlice H (S : Set G) c)⁻¹ * cosetSlice H (T : Set G) c *
        ((U ⊓ H : Subgroup G) : Set G))
      (((S ⊓ H : Subgroup G) : Set G) * ((T ⊓ H : Subgroup G) : Set G) *
        ((U ⊓ H : Subgroup G) : Set G)) := by
  rw [Set.disjoint_left]
  rintro g ⟨_, ⟨x, hx, t, ht, rfl⟩, u₀, hu₀, rfl⟩ ⟨_, ⟨s₀, hs₀, t₀, ht₀, rfl⟩, u₀', hu₀', heq⟩
  rcases mem_cosetSlice_iff.mp (Set.mem_inv.mp hx) with ⟨hsS, hsc⟩
  rcases mem_cosetSlice_iff.mp ht with ⟨htT, -⟩
  let s : G := x⁻¹
  have hrel : s⁻¹ * t * u₀ = s₀ * t₀ * u₀' := by
    simpa [s] using heq.symm
  have hcomm : t₀ * (u₀' * u₀⁻¹) = (u₀' * u₀⁻¹) * t₀ :=
    mul_comm_of_mem_isMulCommutative ht₀.2 (H.mul_mem hu₀'.2 (H.inv_mem hu₀.2))
  have hmul : (s * s₀) * (u₀' * u₀⁻¹) * (t₀ * t⁻¹) = 1 := by
    have hstep1 : t * u₀ = s * (s₀ * t₀ * u₀') := by
      rw [← hrel]
      simp [mul_assoc]
    have hstep2 : t = s * s₀ * (t₀ * (u₀' * u₀⁻¹)) := by
      calc t = (t * u₀) * u₀⁻¹ := by simp
        _ = s * (s₀ * t₀ * u₀') * u₀⁻¹ := by rw [hstep1]
        _ = s * s₀ * (t₀ * (u₀' * u₀⁻¹)) := by simp [mul_assoc]
    rw [hcomm] at hstep2
    calc (s * s₀) * (u₀' * u₀⁻¹) * (t₀ * t⁻¹)
        = (s * s₀ * ((u₀' * u₀⁻¹) * t₀)) * t⁻¹ := by simp [mul_assoc]
      _ = t * t⁻¹ := by rw [← hstep2]
      _ = 1 := mul_inv_cancel t
  have hs_one : s * s₀ = 1 :=
    (isTripleProduct_iff.mp h.swap_mid_right
      (S.mul_mem hsS hs₀.1) (U.mul_mem hu₀'.1 (U.inv_mem hu₀.1))
      (T.mul_mem ht₀.1 (T.inv_mem htT)) hmul).1
  have hs_in_H : s ∈ H := by
    have hs_eq : s = s₀⁻¹ := eq_inv_of_mul_eq_one_left hs_one
    rw [hs_eq]
    exact H.inv_mem hs₀.2
  exact hc1 (hsc.symm.trans ((QuotientGroup.eq_one_iff s).mpr hs_in_H))

/-- For an abelian normal subgroup `H ≤ G`, a subgroup TPP triple `(S, T, U)`, and a non-trivial
common support coset `c ∈ cosetSupport H S ∩ cosetSupport H T` (`c ≠ 1`), the coset
`(cosetSlice H S c)⁻¹ * cosetSlice H T c * (U ⊓ H)` does not equal `(S ⊓ H) * (T ⊓ H) * (U ⊓ H)`. -/
theorem inv_cosetSlice_mul_ne_of_ne_one {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) {c : G ⧸ H}
    (hc : c ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G)) (hc1 : c ≠ 1) :
    (cosetSlice H (S : Set G) c)⁻¹ * cosetSlice H (T : Set G) c *
        ((U ⊓ H : Subgroup G) : Set G) ≠
      ((S ⊓ H : Subgroup G) : Set G) * ((T ⊓ H : Subgroup G) : Set G) *
        ((U ⊓ H : Subgroup G) : Set G) := by
  intro heq
  rcases nonempty_inv_cosetSlice_mul U hc with ⟨g, hg⟩
  exact Set.disjoint_left.mp (disjoint_inv_cosetSlice_mul_of_ne_one h hc1) hg (heq ▸ hg)

/-- For an abelian normal subgroup `H ≤ G`, a subgroup TPP triple `(S, T, U)`, and a non-trivial
common support coset `c ∈ cosetSupport H S ∩ cosetSupport H T` (`c ≠ 1`), the quotient element
`leftCosetOfSupport H U hc` in `H ⧸ restrictionJoin H S T U` is non-trivial (`≠ 1`). -/
theorem leftCosetOfSupport_ne_one {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) {c : G ⧸ H}
    (hc : c ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G)) (hc1 : c ≠ 1) :
    leftCosetOfSupport H U hc ≠ 1 := by
  intro hone
  have h1mem : ((1 : H) : G) ∈
      (cosetSlice H (S : Set G) c)⁻¹ * cosetSlice H (T : Set G) c *
        ((U ⊓ H : Subgroup G) : Set G) :=
    (mk_eq_leftCosetOfSupport_iff U hc (x := 1)).mp
      ((QuotientGroup.mk_one (restrictionJoin H S T U)).trans hone.symm)
  have h1base : ((1 : H) : G) ∈
      ((S ⊓ H : Subgroup G) : Set G) * ((T ⊓ H : Subgroup G) : Set G) *
        ((U ⊓ H : Subgroup G) : Set G) := by
    change (1 : G) ∈ _
    exact ⟨1, ⟨1, (S ⊓ H).one_mem, 1, (T ⊓ H).one_mem, mul_one 1⟩, 1, (U ⊓ H).one_mem, mul_one 1⟩
  exact Set.disjoint_left.mp (disjoint_inv_cosetSlice_mul_of_ne_one h hc1) h1mem h1base

/-- For an abelian normal subgroup `H ≤ G` and a subgroup TPP triple `(S, T, U)`, whenever
`c₁ ≠ 1 ∨ c₂ ≠ 1` in `G ⧸ H`, the cross-family sets
`(cosetSlice H S c₁)⁻¹ * cosetSlice H T c₁ * (U ⊓ H)` and
`(cosetSlice H S c₂)⁻¹ * cosetSlice H U c₂ * (T ⊓ H)` are disjoint. -/
theorem disjoint_inv_cosetSlice_mul_cross_of_ne_one {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) {c₁ c₂ : G ⧸ H} (hc : c₁ ≠ 1 ∨ c₂ ≠ 1) :
    Disjoint
      ((cosetSlice H (S : Set G) c₁)⁻¹ * cosetSlice H (T : Set G) c₁ *
        ((U ⊓ H : Subgroup G) : Set G))
      ((cosetSlice H (S : Set G) c₂)⁻¹ * cosetSlice H (U : Set G) c₂ *
        ((T ⊓ H : Subgroup G) : Set G)) := by
  rw [Set.disjoint_left]
  rintro g ⟨_, ⟨x₁, hx₁, t₁, ht₁, rfl⟩, u₀, hu₀, rfl⟩ ⟨_, ⟨x₂, hx₂, u₂, hu₂, rfl⟩, t₀, ht₀, heq⟩
  rcases mem_cosetSlice_iff.mp (Set.mem_inv.mp hx₁) with ⟨hs₁S, -⟩
  rcases mem_cosetSlice_iff.mp (Set.mem_inv.mp hx₂) with ⟨hs₂S, -⟩
  rcases mem_cosetSlice_iff.mp ht₁ with ⟨ht₁T, ht₁c⟩
  rcases mem_cosetSlice_iff.mp hu₂ with ⟨hu₂U, hu₂c⟩
  let s₁ : G := x₁⁻¹
  let s₂ : G := x₂⁻¹
  have hrel : s₁⁻¹ * t₁ * u₀ = s₂⁻¹ * u₂ * t₀ := by
    simpa [s₁, s₂] using heq.symm
  have hcomm : t₀ * u₀⁻¹ = u₀⁻¹ * t₀ :=
    mul_comm_of_mem_isMulCommutative ht₀.2 (H.inv_mem hu₀.2)
  have hmul : (s₁ * s₂⁻¹) * (u₂ * u₀⁻¹) * (t₀ * t₁⁻¹) = 1 := by
    have hstep1 : t₁ * u₀ = s₁ * (s₂⁻¹ * u₂ * t₀) := by
      rw [← hrel]
      simp [mul_assoc]
    have hstep2 : t₁ = s₁ * s₂⁻¹ * u₂ * (t₀ * u₀⁻¹) := by
      calc t₁ = (t₁ * u₀) * u₀⁻¹ := by simp
        _ = s₁ * (s₂⁻¹ * u₂ * t₀) * u₀⁻¹ := by rw [hstep1]
        _ = s₁ * s₂⁻¹ * u₂ * (t₀ * u₀⁻¹) := by simp [mul_assoc]
    rw [hcomm] at hstep2
    calc (s₁ * s₂⁻¹) * (u₂ * u₀⁻¹) * (t₀ * t₁⁻¹)
        = (s₁ * s₂⁻¹ * u₂ * (u₀⁻¹ * t₀)) * t₁⁻¹ := by simp [mul_assoc]
      _ = t₁ * t₁⁻¹ := by rw [← hstep2]
      _ = 1 := mul_inv_cancel t₁
  rcases isTripleProduct_iff.mp h.swap_mid_right
    (S.mul_mem hs₁S (S.inv_mem hs₂S))
    (U.mul_mem hu₂U (U.inv_mem hu₀.1))
    (T.mul_mem ht₀.1 (T.inv_mem ht₁T)) hmul with ⟨-, hu_one, ht_one⟩
  have hc₁_eq : c₁ = 1 := by
    have ht_eq : t₁ = t₀ := (mul_inv_eq_one.mp ht_one).symm
    exact ht₁c.symm.trans ((QuotientGroup.eq_one_iff t₁).mpr (ht_eq ▸ ht₀.2))
  have hc₂_eq : c₂ = 1 := by
    have hu_eq : u₂ = u₀ := mul_inv_eq_one.mp hu_one
    exact hu₂c.symm.trans ((QuotientGroup.eq_one_iff u₂).mpr (hu_eq ▸ hu₀.2))
  rcases hc with hc₁_ne | hc₂_ne
  · exact hc₁_ne hc₁_eq
  · exact hc₂_ne hc₂_eq

/-- For an abelian normal subgroup `H ≤ G`, a subgroup TPP triple `(S, T, U)`, and cosets
`c₁ ∈ cosetSupport H S ∩ cosetSupport H T` and `c₂ : G ⧸ H` satisfying `c₁ ≠ 1 ∨ c₂ ≠ 1`, the sets
`(cosetSlice H S c₁)⁻¹ * cosetSlice H T c₁ * (U ⊓ H)` and
`(cosetSlice H S c₂)⁻¹ * cosetSlice H U c₂ * (T ⊓ H)` are unequal. -/
theorem inv_cosetSlice_mul_cross_ne_of_ne_one {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) {c₁ c₂ : G ⧸ H}
    (hc₁ : c₁ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G))
    (hc : c₁ ≠ 1 ∨ c₂ ≠ 1) :
    (cosetSlice H (S : Set G) c₁)⁻¹ * cosetSlice H (T : Set G) c₁ *
        ((U ⊓ H : Subgroup G) : Set G) ≠
      (cosetSlice H (S : Set G) c₂)⁻¹ * cosetSlice H (U : Set G) c₂ *
        ((T ⊓ H : Subgroup G) : Set G) := by
  intro heq
  rcases nonempty_inv_cosetSlice_mul U hc₁ with ⟨g, hg⟩
  exact Set.disjoint_left.mp (disjoint_inv_cosetSlice_mul_cross_of_ne_one h hc) hg (heq ▸ hg)

/-- Under `c₁ ∈ cosetSupport H S ∩ cosetSupport H T`, `c₂ ∈ cosetSupport H S ∩ cosetSupport H U`,
and `c₁ ≠ 1 ∨ c₂ ≠ 1`, the corresponding quotient elements in `H ⧸ restrictionJoin H S T U` are
distinct. -/
theorem leftCosetOfSupport_ne_quotientEquivOfEq_of_ne_one {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) {c₁ c₂ : G ⧸ H}
    (hc₁ : c₁ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G))
    (hc₂ : c₂ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (U : Set G))
    (hc : c₁ ≠ 1 ∨ c₂ ≠ 1) :
    leftCosetOfSupport H U hc₁ ≠
      Subgroup.quotientEquivOfEq (restrictionJoin_swap_mid_right H S T U)
        (leftCosetOfSupport H T hc₂) := by
  intro heq
  rcases QuotientGroup.mk_surjective (leftCosetOfSupport H T hc₂) with ⟨x, hx⟩
  have hx₂ : (x : G) ∈ (cosetSlice H (S : Set G) c₂)⁻¹ * cosetSlice H (U : Set G) c₂ *
      ((T ⊓ H : Subgroup G) : Set G) :=
    (mk_eq_leftCosetOfSupport_iff T hc₂).mp hx
  have hx_eq : (x : H ⧸ restrictionJoin H S T U) = leftCosetOfSupport H U hc₁ := by
    calc (x : H ⧸ restrictionJoin H S T U)
        = Subgroup.quotientEquivOfEq (restrictionJoin_swap_mid_right H S T U)
            (x : H ⧸ restrictionJoin H S U T) := rfl
      _ = Subgroup.quotientEquivOfEq (restrictionJoin_swap_mid_right H S T U)
            (leftCosetOfSupport H T hc₂) := congr_arg _ hx
      _ = leftCosetOfSupport H U hc₁ := heq.symm
  have hx₁ : (x : G) ∈ (cosetSlice H (S : Set G) c₁)⁻¹ * cosetSlice H (T : Set G) c₁ *
      ((U ⊓ H : Subgroup G) : Set G) :=
    (mk_eq_leftCosetOfSupport_iff U hc₁).mp hx_eq
  exact Set.disjoint_left.mp (disjoint_inv_cosetSlice_mul_cross_of_ne_one h hc) hx₁ hx₂

/-- For an abelian normal subgroup `H ≤ G` and a subgroup TPP triple `(S, T, U)`, distinct cosets
`c₁ ≠ c₂` in `G ⧸ H` yield disjoint cross-family sets
`(cosetSlice H S c₁)⁻¹ * cosetSlice H T c₁ * (U ⊓ H)` and
`(cosetSlice H S c₂)⁻¹ * cosetSlice H U c₂ * (T ⊓ H)`. -/
theorem disjoint_inv_cosetSlice_mul_cross_of_ne {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) {c₁ c₂ : G ⧸ H} (hc : c₁ ≠ c₂) :
    Disjoint
      ((cosetSlice H (S : Set G) c₁)⁻¹ * cosetSlice H (T : Set G) c₁ *
        ((U ⊓ H : Subgroup G) : Set G))
      ((cosetSlice H (S : Set G) c₂)⁻¹ * cosetSlice H (U : Set G) c₂ *
        ((T ⊓ H : Subgroup G) : Set G)) :=
  disjoint_inv_cosetSlice_mul_cross_of_ne_one h (ne_one_or_ne_one_of_ne hc)

/-- For an abelian normal subgroup `H ≤ G`, a subgroup TPP triple `(S, T, U)`, and distinct cosets
`c₁ ∈ cosetSupport H S ∩ cosetSupport H T` and `c₂ : G ⧸ H` (`c₁ ≠ c₂`), the sets
`(cosetSlice H S c₁)⁻¹ * cosetSlice H T c₁ * (U ⊓ H)` and
`(cosetSlice H S c₂)⁻¹ * cosetSlice H U c₂ * (T ⊓ H)` are unequal. -/
theorem inv_cosetSlice_mul_cross_ne_of_ne {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) {c₁ c₂ : G ⧸ H}
    (hc₁ : c₁ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G))
    (hc : c₁ ≠ c₂) :
    (cosetSlice H (S : Set G) c₁)⁻¹ * cosetSlice H (T : Set G) c₁ *
        ((U ⊓ H : Subgroup G) : Set G) ≠
      (cosetSlice H (S : Set G) c₂)⁻¹ * cosetSlice H (U : Set G) c₂ *
        ((T ⊓ H : Subgroup G) : Set G) :=
  inv_cosetSlice_mul_cross_ne_of_ne_one h hc₁ (ne_one_or_ne_one_of_ne hc)

/-- Under `c₁ ∈ cosetSupport H S ∩ cosetSupport H T`, `c₂ ∈ cosetSupport H S ∩ cosetSupport H U`,
and `c₁ ≠ c₂`, the corresponding quotient elements in `H ⧸ restrictionJoin H S T U` are distinct. -/
theorem leftCosetOfSupport_ne_quotientEquivOfEq_of_ne {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) {c₁ c₂ : G ⧸ H}
    (hc₁ : c₁ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G))
    (hc₂ : c₂ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (U : Set G))
    (hc : c₁ ≠ c₂) :
    leftCosetOfSupport H U hc₁ ≠
      Subgroup.quotientEquivOfEq (restrictionJoin_swap_mid_right H S T U)
        (leftCosetOfSupport H T hc₂) :=
  leftCosetOfSupport_ne_quotientEquivOfEq_of_ne_one h hc₁ hc₂ (ne_one_or_ne_one_of_ne hc)

/-- Under `c₁ ∈ cosetSupport H S ∩ cosetSupport H T`, `c₂ ∈ cosetSupport H T ∩ cosetSupport H U`,
and `c₁ ≠ c₂`, the sets `(cosetSlice H S c₁)⁻¹ * cosetSlice H T c₁ * (U ⊓ H)` and
`(cosetSlice H S c₂)⁻¹ * cosetSlice H U c₂ * (T ⊓ H)` are unequal, and either
`c₂ ∉ cosetSupport H S` (making the second set empty) or `c₂ ∈ cosetSupport H S ∩ cosetSupport H U`
(making both sets distinct left cosets of `restrictionJoin H S T U` in `H`). -/
theorem inv_cosetSlice_mul_cross_dichotomy_of_mem_mid_right {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) {c₁ c₂ : G ⧸ H}
    (hc₁ : c₁ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G))
    (hc₂ : c₂ ∈ cosetSupport H (T : Set G) ∩ cosetSupport H (U : Set G))
    (hc : c₁ ≠ c₂) :
    (cosetSlice H (S : Set G) c₁)⁻¹ * cosetSlice H (T : Set G) c₁ *
        ((U ⊓ H : Subgroup G) : Set G) ≠
      (cosetSlice H (S : Set G) c₂)⁻¹ * cosetSlice H (U : Set G) c₂ *
        ((T ⊓ H : Subgroup G) : Set G) ∧
      (c₂ ∉ cosetSupport H (S : Set G) ∧
          (cosetSlice H (S : Set G) c₂)⁻¹ * cosetSlice H (U : Set G) c₂ *
            ((T ⊓ H : Subgroup G) : Set G) = ∅ ∨
        ∃ hc₂' : c₂ ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (U : Set G),
          leftCosetOfSupport H U hc₁ ≠
            Subgroup.quotientEquivOfEq (restrictionJoin_swap_mid_right H S T U)
              (leftCosetOfSupport H T hc₂')) := by
  refine ⟨inv_cosetSlice_mul_cross_ne_of_ne h hc₁ hc, ?_⟩
  by_cases hc₂S : c₂ ∈ cosetSupport H (S : Set G)
  · exact Or.inr ⟨⟨hc₂S, hc₂.2⟩,
      leftCosetOfSupport_ne_quotientEquivOfEq_of_ne h hc₁ ⟨hc₂S, hc₂.2⟩ hc⟩
  · refine Or.inl ⟨hc₂S, ?_⟩
    have hempty : cosetSlice H (S : Set G) c₂ = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hc₂S (mem_cosetSupport_iff.mpr hne)
    rw [hempty, Set.inv_empty, Set.empty_mul, Set.empty_mul]

end NormalAbelian

end DisjTPPSets

/-! ### 4. Concrete Witnesses on `Equiv.Perm (Fin 3)` -/

private lemma coe_zpowers_of_mul_self_eq_one {G : Type*} [Group G] {g : G} (hg : g * g = 1) :
    (Subgroup.zpowers g : Set G) = {1, g} := by
  let K : Subgroup G :=
    { carrier := {1, g}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact Or.inl (mul_one 1)
        · rw [Set.mem_singleton_iff.mp hb]
          exact Or.inr (one_mul g)
        · rw [Set.mem_singleton_iff.mp ha]
          exact Or.inr (mul_one g)
        · rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
          exact Or.inl hg
      inv_mem' := by
        intro a ha
        rcases ha with rfl | ha
        · exact Or.inl inv_one
        · rw [Set.mem_singleton_iff.mp ha]
          exact Or.inr (inv_eq_of_mul_eq_one_right hg) }
  refine Set.Subset.antisymm (Subgroup.zpowers_le.mpr (Or.inr rfl) : Subgroup.zpowers g ≤ K) ?_
  intro x hx
  rcases hx with rfl | hx
  · exact (Subgroup.zpowers g).one_mem
  · rw [Set.mem_singleton_iff.mp hx]
    exact Subgroup.mem_zpowers g

section PairSizesCounterexample

open Set

/-- Concrete basic subset TPP triple `(S, T, U)` in `Equiv.Perm (Fin 3)` with `S ≠ T`,
`Nat.card (S * T) = 4`, and `Nat.card S * Nat.card T = 6`, showing that injectivity of
`(x, y) ↦ x⁻¹ * y` gives `|X⁻¹Y| = |X||Y|` rather than `|XY| = |X||Y|` for general basic subset TPP
triples. -/
theorem exists_basicTripleProduct_natCard_mul_eq_four_and_six :
    ∃ (S T U : Set (Equiv.Perm (Fin 3))),
      Set.IsBasicTripleProduct S T U ∧ S ≠ T ∧
        Nat.card (S * T) = 4 ∧ Nat.card S * Nat.card T = 6 := by
  classical
  let τ₀₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ₁₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ : Equiv.Perm (Fin 3) := τ₀₁ * τ₁₂
  let S : Set (Equiv.Perm (Fin 3)) := {1, σ, τ₀₁}
  let T : Set (Equiv.Perm (Fin 3)) := {1, τ₁₂}
  let U : Set (Equiv.Perm (Fin 3)) := {1}
  have hS_ne : S.Nonempty := ⟨1, Or.inl rfl⟩
  have hT_ne : T.Nonempty := ⟨1, Or.inl rfl⟩
  have hU_ne : U.Nonempty := ⟨1, rfl⟩
  have hT_quot : T.quotientSet = T := by
    have hT_sub : T = (Subgroup.zpowers τ₁₂ : Set (Equiv.Perm (Fin 3))) :=
      (coe_zpowers_of_mul_self_eq_one (Equiv.swap_mul_self 1 2)).symm
    rw [hT_sub, Subgroup.coe_quotientSet]
  have hU_quot : U.quotientSet = {1} := by
    have hU_sub : U = ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
      simp [U]
    rw [hU_sub, Subgroup.coe_quotientSet]
    simp
  have hnot_mem : τ₁₂ ∉ S.quotientSet := by
    rw [mem_quotientSet_iff]
    rintro ⟨x, hx, y, hy, hxy⟩
    rcases hx with rfl | rfl | hx' <;> rcases hy with rfl | rfl | hy'
    · exact absurd (DFunLike.congr_fun hxy 1) (by decide)
    · exact absurd (DFunLike.congr_fun hxy 0) (by decide)
    · rw [Set.mem_singleton_iff.mp hy'] at hxy
      exact absurd (DFunLike.congr_fun hxy 0) (by decide)
    · exact absurd (DFunLike.congr_fun hxy 0) (by decide)
    · exact absurd (DFunLike.congr_fun hxy 1) (by decide)
    · rw [Set.mem_singleton_iff.mp hy'] at hxy
      exact absurd (DFunLike.congr_fun hxy 0) (by decide)
    · rw [Set.mem_singleton_iff.mp hx'] at hxy
      exact absurd (DFunLike.congr_fun hxy 0) (by decide)
    · rw [Set.mem_singleton_iff.mp hx'] at hxy
      exact absurd (DFunLike.congr_fun hxy 0) (by decide)
    · rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy'] at hxy
      exact absurd (DFunLike.congr_fun hxy 1) (by decide)
  have htpp : Set.IsTripleProduct S T U := by
    rw [isTripleProduct_iff_quotientSet_inter hS_ne hT_ne hU_ne, hT_quot, hU_quot]
    have hmul_one : T * ({1} : Set (Equiv.Perm (Fin 3))) = T := by simp
    rw [hmul_one]
    refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
    · rintro g ⟨hgS, rfl | hgT⟩
      · rfl
      · rw [Set.mem_singleton_iff.mp hgT] at hgS
        exact False.elim (hnot_mem hgS)
    · exact singleton_subset_iff.mpr ⟨one_mem_quotientSet hS_ne, Or.inl rfl⟩
    · exact inter_subset_right
    · exact singleton_subset_iff.mpr ⟨Or.inl rfl, rfl⟩
  have hbas : Set.IsBasicTripleProduct S T U :=
    isBasicTripleProduct_iff_one_mem.mpr ⟨htpp, ⟨⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩⟩
  have hST_ne : S ≠ T := by
    intro h_eq
    have hmem : σ ∈ T := h_eq ▸ Or.inr (Or.inl rfl)
    rcases hmem with h1 | h2
    · exact absurd (DFunLike.congr_fun h1 0) (by decide)
    · have hσ : σ = τ₁₂ := Set.mem_singleton_iff.mp h2
      exact absurd (DFunLike.congr_fun hσ 0) (by decide)
  have hmul_eq : S * T = ({1, τ₁₂, σ, τ₀₁} : Set (Equiv.Perm (Fin 3))) := by
    ext g
    simp only [Set.mem_mul, S, T, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | rfl | rfl, b, rfl | rfl, rfl⟩
      · exact Or.inl (mul_one 1)
      · exact Or.inr (Or.inl (one_mul τ₁₂))
      · exact Or.inr (Or.inr (Or.inl (mul_one σ)))
      · refine Or.inr (Or.inr (Or.inr ?_))
        ext i
        fin_cases i <;> decide
      · exact Or.inr (Or.inr (Or.inr (mul_one τ₀₁)))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, mul_one 1⟩
      · exact ⟨1, Or.inl rfl, τ₁₂, Or.inr rfl, one_mul τ₁₂⟩
      · exact ⟨σ, Or.inr (Or.inl rfl), 1, Or.inl rfl, mul_one σ⟩
      · exact ⟨τ₀₁, Or.inr (Or.inr rfl), 1, Or.inl rfl, mul_one τ₀₁⟩
  have hcardS : Nat.card S = 3 := by
    have hfin : S = (({1, σ, τ₀₁} : Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
      simp [S]
    rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hcardT : Nat.card T = 2 := by
    have hfin : T = (({1, τ₁₂} : Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
      simp [T]
    rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hcardST : Nat.card (S * T) = 4 := by
    have hfin : S * T =
        (({1, τ₁₂, σ, τ₀₁} : Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
      rw [hmul_eq]
      simp
    rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  refine ⟨S, T, U, hbas, hST_ne, hcardST, ?_⟩
  rw [hcardS, hcardT]

/-- There exists a basic subset TPP triple `(S, T, U)` in `Equiv.Perm (Fin 3)` with `S ≠ T` and
`Nat.card (S * T) ≠ Nat.card S * Nat.card T`. -/
theorem exists_basicTripleProduct_natCard_mul_ne :
    ∃ (S T U : Set (Equiv.Perm (Fin 3))),
      Set.IsBasicTripleProduct S T U ∧ S ≠ T ∧ Nat.card (S * T) ≠ Nat.card S * Nat.card T := by
  rcases exists_basicTripleProduct_natCard_mul_eq_four_and_six with
    ⟨S, T, U, hbas, hne, hST, hmul⟩
  exact ⟨S, T, U, hbas, hne, by omega⟩

end PairSizesCounterexample

section DisjTPPSetsCounterexample

open Subgroup

/-- Concrete sharpness witness on `G = Equiv.Perm (Fin 3)` with the abelian normal subgroup
`H = alternatingGroup (Fin 3)`: there exist a subgroup TPP triple `(S, T, U)` and distinct cosets
`c₁, c₂ : G ⧸ H` with `c₁ ∈ cosetSupport H S ∩ cosetSupport H T` and
`c₂ ∈ cosetSupport H T ∩ cosetSupport H U` such that
`(cosetSlice H S c₂)⁻¹ * cosetSlice H U c₂ * (T ⊓ H) = ∅`, so no element of `H` translates
`(S ⊓ H) * (T ⊓ H) * (U ⊓ H)` to `(cosetSlice H S c₂)⁻¹ * cosetSlice H U c₂ * (T ⊓ H)`. Thus the
hypothesis `c₂ ∈ cosetSupport H S` cannot be replaced by
`c₂ ∈ cosetSupport H T ∩ cosetSupport H U`. -/
theorem exists_isTripleProduct_cosetSlice_cross_eq_empty :
    let H : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
    H.Normal ∧ IsMulCommutative H ∧
      ∃ (S T U : Subgroup (Equiv.Perm (Fin 3))) (c₁ c₂ : Equiv.Perm (Fin 3) ⧸ H),
        Subgroup.IsTripleProduct S T U ∧
        c₁ ∈ cosetSupport H (S : Set (Equiv.Perm (Fin 3))) ∩
          cosetSupport H (T : Set (Equiv.Perm (Fin 3))) ∧
        c₂ ∈ cosetSupport H (T : Set (Equiv.Perm (Fin 3))) ∩
          cosetSupport H (U : Set (Equiv.Perm (Fin 3))) ∧
        c₁ ≠ c₂ ∧
        (cosetSlice H (S : Set (Equiv.Perm (Fin 3))) c₂)⁻¹ *
            cosetSlice H (U : Set (Equiv.Perm (Fin 3))) c₂ *
            ((T ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) = ∅ ∧
        ∀ h ∈ H,
          h • (((S ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) *
              ((T ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) *
              ((U ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))) ≠
            (cosetSlice H (S : Set (Equiv.Perm (Fin 3))) c₂)⁻¹ *
              cosetSlice H (U : Set (Equiv.Perm (Fin 3))) c₂ *
              ((T ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
  let H : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  have hnorm : H.Normal := inferInstance
  have hcomm : IsMulCommutative H :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  let τ₀₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ₁₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let S : Subgroup (Equiv.Perm (Fin 3)) := ⊥
  let T : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers τ₀₁
  let U : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers τ₁₂
  let c₁ : Equiv.Perm (Fin 3) ⧸ H := 1
  let c₂ : Equiv.Perm (Fin 3) ⧸ H := (τ₀₁ : Equiv.Perm (Fin 3) ⧸ H)
  have hc₁_ne_c₂ : c₁ ≠ c₂ := by
    intro hc_eq
    have hmem : τ₀₁ ∈ H := (QuotientGroup.eq_one_iff τ₀₁).mp hc_eq.symm
    rw [Equiv.Perm.mem_alternatingGroup] at hmem
    exact absurd hmem (by decide)
  have hempty : cosetSlice H (S : Set (Equiv.Perm (Fin 3))) c₂ = ∅ := by
    ext g
    simp only [mem_cosetSlice_iff, S, coe_bot, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl hc_eq
    exact hc₁_ne_c₂ ((QuotientGroup.mk_one H).symm.trans hc_eq)
  refine ⟨hnorm, hcomm, S, T, U, c₁, c₂, ?_, ?_, ?_, hc₁_ne_c₂, ?_, ?_⟩
  · rw [isTripleProduct_iff]
    intro s hs t ht u hu hstu
    have hs1 : s = 1 := Subgroup.mem_bot.mp hs
    have ht_cases : t = 1 ∨ t = τ₀₁ := by
      have hmem : t ∈ (T : Set (Equiv.Perm (Fin 3))) := ht
      rw [coe_zpowers_of_mul_self_eq_one (Equiv.swap_mul_self 0 1)] at hmem
      simpa using hmem
    have hu_cases : u = 1 ∨ u = τ₁₂ := by
      have hmem : u ∈ (U : Set (Equiv.Perm (Fin 3))) := hu
      rw [coe_zpowers_of_mul_self_eq_one (Equiv.swap_mul_self 1 2)] at hmem
      simpa using hmem
    subst hs1
    rcases ht_cases with rfl | rfl <;> rcases hu_cases with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact absurd (DFunLike.congr_fun hstu 1) (by decide)
    · exact absurd (DFunLike.congr_fun hstu 0) (by decide)
    · exact absurd (DFunLike.congr_fun hstu 0) (by decide)
  · exact ⟨one_mem_cosetSupport_of_one_mem S.one_mem,
      one_mem_cosetSupport_of_one_mem T.one_mem⟩
  · refine ⟨mem_cosetSupport_iff.mpr ⟨τ₀₁, mem_cosetSlice_iff.mpr ⟨Subgroup.mem_zpowers τ₀₁, rfl⟩⟩,
      mem_cosetSupport_iff.mpr ⟨τ₁₂, mem_cosetSlice_iff.mpr ⟨Subgroup.mem_zpowers τ₁₂, ?_⟩⟩⟩
    change (τ₁₂ : Equiv.Perm (Fin 3) ⧸ H) = (τ₀₁ : Equiv.Perm (Fin 3) ⧸ H)
    rw [QuotientGroup.eq, Equiv.Perm.mem_alternatingGroup]
    decide
  · rw [hempty, Set.inv_empty, Set.empty_mul, Set.empty_mul]
  · intro h hh heq
    rw [hempty, Set.inv_empty, Set.empty_mul, Set.empty_mul] at heq
    have h1 : (1 : Equiv.Perm (Fin 3)) ∈
        ((S ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) *
          ((T ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) *
          ((U ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) :=
      ⟨1, ⟨1, (S ⊓ H).one_mem, 1, (T ⊓ H).one_mem, mul_one 1⟩, 1, (U ⊓ H).one_mem, mul_one 1⟩
    have hh_mem : h ∈ h • (((S ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) *
        ((T ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) *
        ((U ⊓ H : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))) :=
      ⟨1, h1, mul_one (⟨h, hh⟩ : H).1⟩
    rw [heq] at hh_mem
    exact hh_mem

end DisjTPPSetsCounterexample

end Papers.arxiv_2512_16730
