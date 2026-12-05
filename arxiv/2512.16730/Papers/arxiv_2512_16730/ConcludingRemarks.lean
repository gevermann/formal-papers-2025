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
public import PaperLib.GroupTheory.Finite.TripleProduct.Capacity
public import PaperLib.GroupTheory.Finite.TripleProduct.Conjectures
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Concrete Benchmark Groups and Sharpness Counterexamples for Prime-Index TPP Bounds

This module constructs the concrete finite groups discussed in Section 5 of Sandeep R. Murthy,
*A note on the triple product property for finite groups with abelian normal subgroups of prime
index* (`arXiv:2512.16730v7`), verifying their structural subgroup properties and triple product
property (TPP) bounds under standard Lean axioms:

1. **Non-abelian metacyclic group `C₇ ⋊ C₃` of order `21` (GAP ID `[21, 1]`)**: realized as the
   index-`2` subgroup `metacyclicOrder21Subgroup ≤ TauCeti.AffineGroup (ZMod 7)` of affine
   maps `x ↦ b + a * x` with `a ∈ {1, 2, 4}`. Its translation subgroup
   `metacyclicOrder21NormalSeven` is cyclic and normal of prime index `p = 3` (with
   `(2 * 3 - 1) = 5 ∤ 21`), and three Sylow-`3` subgroups form a `(3, 3, 3)` subgroup TPP triple of
   size `27`, witnessing `27 ≤ Group.subgroupTppCapacity G`, `9 / 7 ≤ Group.subgroupTppRatio G`
   (strictly exceeding `1`), and `27 / 21 < 3 ^ 2 / (2 * 3 - 1)`.
2. **Order-`32` non-cyclic abelian-index-`2` counterexample `(C₂)⁴ ⋊ C₂` (GAP ID `[32, 27]`)**:
   `elementaryFourSemidirectTwo` realizes `Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 ×
   ZMod 2)) ⋊ Multiplicative (ZMod 2)` via coordinate swaps on both `ZMod 2 × ZMod 2` factors.
   Every element has order dividing `4`, so the translation subgroup `elementaryFourSubgroup`
   is an abelian normal non-cyclic subgroup of index `2`, no subgroup of index `2` is cyclic, and
   an explicit `(6, 4, 2)` basic subset TPP triple of size `48` witnesses
   `3 / 2 ≤ Group.tppRatio G` and `4 / 3 < Group.tppRatio G`, showing that
   `Group.CyclicPrimeIndexTppConjecture` cannot be generalized from cyclic normal subgroups of
   prime index to arbitrary abelian normal subgroups of prime index.
3. **Minimal prime cyclic-subgroup index normality counterexample `AGL₁(𝔽₅)` of order `20`**: in
   `TauCeti.AffineGroup (ZMod 5)`, the linear point stabilizer `TauCeti.affineLinearSubgroup
   (ZMod 5)` is cyclic of order `4` and prime index `5`, every cyclic subgroup of prime index `q`
   has `5 ≤ q` (in fact `q = 5`), yet `TauCeti.affineLinearSubgroup (ZMod 5)` is not normal.

## Main declarations

- **Metacyclic group `C₇ ⋊ C₃` of order `21`**:
  `Papers.arxiv_2512_16730.metacyclicOrder21Subgroup`,
  `Papers.arxiv_2512_16730.metacyclicOrder21Subgroup_def`,
  `Papers.arxiv_2512_16730.mem_metacyclicOrder21Subgroup_iff`,
  `Papers.arxiv_2512_16730.natCard_metacyclicOrder21Subgroup`,
  `Papers.arxiv_2512_16730.not_isMulCommutative_metacyclicOrder21Subgroup`,
  `Papers.arxiv_2512_16730.metacyclicOrder21NormalSeven`,
  `Papers.arxiv_2512_16730.metacyclicOrder21NormalSeven_def`,
  `Papers.arxiv_2512_16730.mem_metacyclicOrder21NormalSeven_iff`,
  `Papers.arxiv_2512_16730.normal_metacyclicOrder21NormalSeven`,
  `Papers.arxiv_2512_16730.natCard_metacyclicOrder21NormalSeven`,
  `Papers.arxiv_2512_16730.isCyclic_metacyclicOrder21NormalSeven`,
  `Papers.arxiv_2512_16730.isMulCommutative_metacyclicOrder21NormalSeven`,
  `Papers.arxiv_2512_16730.index_metacyclicOrder21NormalSeven`,
  `Papers.arxiv_2512_16730.not_two_mul_three_sub_one_dvd_natCard_metacyclicOrder21Subgroup`,
  `Papers.arxiv_2512_16730.exists_isTripleProduct_three_three_three_metacyclicOrder21Subgroup`,
  `Papers.arxiv_2512_16730.twenty_seven_le_subgroupTppCapacity_metacyclicOrder21Subgroup`,
  `Papers.arxiv_2512_16730.nine_sevenths_le_subgroupTppRatio_metacyclicOrder21Subgroup`,
  `Papers.arxiv_2512_16730.one_lt_subgroupTppRatio_metacyclicOrder21Subgroup`,
  `Papers.arxiv_2512_16730.twenty_seven_div_twenty_one_lt_primeIndexTppBound_three`,
  `Papers.arxiv_2512_16730.exists_metacyclic_order_twenty_one_subgroupTppRatio_gt_one`.
- **Order-`32` counterexample `(C₂)⁴ ⋊ C₂` for non-cyclic abelian index `2`**:
  `Papers.arxiv_2512_16730.elementaryFourSwapAction`,
  `Papers.arxiv_2512_16730.elementaryFourSemidirectTwo`,
  `Papers.arxiv_2512_16730.finite_elementaryFourSemidirectTwo`,
  `Papers.arxiv_2512_16730.natCard_elementaryFourSemidirectTwo`,
  `Papers.arxiv_2512_16730.pow_four_eq_one_elementaryFourSemidirectTwo`,
  `Papers.arxiv_2512_16730.elementaryFourSubgroup`,
  `Papers.arxiv_2512_16730.elementaryFourSubgroup_def`,
  `Papers.arxiv_2512_16730.mem_elementaryFourSubgroup_iff`,
  `Papers.arxiv_2512_16730.normal_elementaryFourSubgroup`,
  `Papers.arxiv_2512_16730.natCard_elementaryFourSubgroup`,
  `Papers.arxiv_2512_16730.index_elementaryFourSubgroup`,
  `Papers.arxiv_2512_16730.isMulCommutative_elementaryFourSubgroup`,
  `Papers.arxiv_2512_16730.not_isCyclic_elementaryFourSubgroup`,
  `Papers.arxiv_2512_16730.not_isCyclic_of_index_eq_two_elementaryFourSemidirectTwo`,
  `Papers.arxiv_2512_16730.exists_isBasicTripleProduct_six_four_two_elementaryFourSemidirectTwo`,
  `Papers.arxiv_2512_16730.forty_eight_le_tppCapacity_elementaryFourSemidirectTwo`,
  `Papers.arxiv_2512_16730.three_halves_le_tppRatio_elementaryFourSemidirectTwo`,
  `Papers.arxiv_2512_16730.four_thirds_lt_tppRatio_elementaryFourSemidirectTwo`,
  `Papers.arxiv_2512_16730.exists_abelian_normal_index_two_tppRatio_gt_four_thirds`,
  `Papers.arxiv_2512_16730.not_forall_abelian_normal_prime_index_tppRatio_le`.
- **Minimal prime cyclic-subgroup index normality counterexample `AGL₁(𝔽₅)` of order `20`**:
  `Papers.arxiv_2512_16730.natCard_affineGroup_zmod_five`,
  `Papers.arxiv_2512_16730.isCyclic_affineLinearSubgroup_zmod_five`,
  `Papers.arxiv_2512_16730.index_affineLinearSubgroup_zmod_five`,
  `Papers.arxiv_2512_16730.not_normal_affineLinearSubgroup_zmod_five`,
  `Papers.arxiv_2512_16730.index_eq_five_of_isCyclic_of_prime_index_affineGroup_zmod_five`,
  `Papers.arxiv_2512_16730.five_le_index_of_isCyclic_of_prime_index_affineGroup_zmod_five`,
  `Papers.arxiv_2512_16730.exists_isCyclic_min_prime_index_not_normal`.

## Source correspondence

- `subgroup-tpp-ratio-paper.tex` (`arXiv:2512.16730v7`):
  - Section 4, Corollary 4.3(1) (line 397): `ρ₀(G) > 1` is possible only if `p ≥ 3` when
    `(2p - 1) ∤ |G|`, realized for `p = 3` on `C₇ ⋊ C₃`.
  - Section 5, Concluding Remarks (line 416): non-abelian group `C₇ ⋊ C₃` of order `21`
    (GAP ID `[21, 1]`) with cyclic normal subgroup `C₇` of index `p = 3`, `(3, 3, 3)` TPP triple
    of size `27`, and `27 / 21 < 3 ^ 2 / (2 * 3 - 1) = 9 / 5`.
  - Section 5, Conjecture 5.1 (lines 416 & 418–420): smallest prime index of a cyclic subgroup
    vs. smallest prime factor of `|G|`
    (`Papers.arxiv_2512_16730.exists_isCyclic_min_prime_index_not_normal`). See
    `Papers/arxiv_2512_16730/README.md` (`## Formalization Notes`) for the formalization note
    on cyclic subgroups of smallest prime cyclic-subgroup index vs. `(Nat.card G).minFac`.
  - Section 5, Concluding Remarks (line 422): `(C₂ × C₂ × C₂ × C₂) ⋊ C₂` of order `32`
    (GAP ID `[32, 27]`) with non-cyclic abelian normal subgroup of index `2`, no cyclic subgroup
    of index `2`, and `(6, 4, 2)` subset TPP triple of size `48` giving `ρ(G) ≥ 3 / 2 > 4 / 3`.
-/

public section

namespace Papers.arxiv_2512_16730

open scoped Pointwise

open PaperLib Group

/-! ### 1. Non-Abelian Metacyclic Group `C₇ ⋊ C₃` of Order `21` -/

section MetacyclicOrder21

private def unitTwoModSeven : (ZMod 7)ˣ :=
  Units.mkOfMulEqOne 2 4 (by decide)

private lemma val_unitTwoModSeven : (unitTwoModSeven : ZMod 7) = 2 :=
  rfl

private lemma unitTwoModSeven_pow_three : unitTwoModSeven ^ 3 = 1 := by
  decide

private def orderThreeSubgroupUnitsSeven : Subgroup (ZMod 7)ˣ :=
  Subgroup.zpowers unitTwoModSeven

private lemma card_orderThreeSubgroupUnitsSeven :
    Nat.card orderThreeSubgroupUnitsSeven = 3 := by
  rw [orderThreeSubgroupUnitsSeven, Nat.card_zpowers]
  refine orderOf_eq_prime unitTwoModSeven_pow_three ?_
  decide

/-- The non-abelian metacyclic group `C₇ ⋊ C₃` of order `21` (GAP ID `[21, 1]`), realized inside
the one-dimensional affine group `TauCeti.AffineGroup (ZMod 7)` as the preimage of the unique
order-`3` subgroup `{1, 2, 4} ≤ (ZMod 7)ˣ` along `SemidirectProduct.rightHom`. -/
def metacyclicOrder21Subgroup : Subgroup (TauCeti.AffineGroup (ZMod 7)) :=
  orderThreeSubgroupUnitsSeven.comap SemidirectProduct.rightHom

/-- Explicit unfolding of `metacyclicOrder21Subgroup`. -/
theorem metacyclicOrder21Subgroup_def :
    metacyclicOrder21Subgroup =
      (Subgroup.zpowers (Units.mkOfMulEqOne (2 : ZMod 7) 4 (by decide))).comap
        SemidirectProduct.rightHom := by
  rfl

/-- An affine transformation `g : TauCeti.AffineGroup (ZMod 7)` belongs to
`metacyclicOrder21Subgroup` if and only if its linear factor `(g.right : ZMod 7)` lies in
`{1, 2, 4}`. -/
@[simp, grind =]
theorem mem_metacyclicOrder21Subgroup_iff {g : TauCeti.AffineGroup (ZMod 7)} :
    g ∈ metacyclicOrder21Subgroup ↔
      (g.right : ZMod 7) = 1 ∨ (g.right : ZMod 7) = 2 ∨ (g.right : ZMod 7) = 4 := by
  change g.right ∈ Subgroup.zpowers unitTwoModSeven ↔ _
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
  · have h3 : unitTwoModSeven ^ (3 : ℤ) = 1 := by
      exact_mod_cast unitTwoModSeven_pow_three
    have hmod : unitTwoModSeven ^ n = unitTwoModSeven ^ (n % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 3]
      rw [zpow_add, zpow_mul, h3, one_zpow, mul_one]
    rw [← hn, hmod]
    have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · rw [h0]
      exact Or.inl rfl
    · rw [h1]
      exact Or.inr (Or.inl rfl)
    · rw [h2]
      exact Or.inr (Or.inr rfl)
  · rintro (h1 | h2 | h4)
    · exact ⟨0, Units.ext h1.symm⟩
    · exact ⟨1, Units.ext h2.symm⟩
    · exact ⟨2, Units.ext h4.symm⟩

/-- The metacyclic subgroup `metacyclicOrder21Subgroup` has order `21`. -/
theorem natCard_metacyclicOrder21Subgroup :
    Nat.card metacyclicOrder21Subgroup = 21 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard7 : Nat.card (ZMod 7) = 7 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hidx_units : orderThreeSubgroupUnitsSeven.index = 2 := by
    have hmul := orderThreeSubgroupUnitsSeven.index_mul_card
    rw [card_orderThreeSubgroupUnitsSeven, Nat.card_units, hcard7] at hmul
    omega
  have hidx : metacyclicOrder21Subgroup.index = 2 := by
    rw [metacyclicOrder21Subgroup,
      Subgroup.index_comap_of_surjective _ SemidirectProduct.rightHom_surjective, hidx_units]
  have hmul := metacyclicOrder21Subgroup.index_mul_card
  rw [hidx, TauCeti.card_affineGroup (ZMod 7), hcard7] at hmul
  omega

/-- The metacyclic group `metacyclicOrder21Subgroup` of order `21` is non-abelian. -/
theorem not_isMulCommutative_metacyclicOrder21Subgroup :
    ¬ IsMulCommutative metacyclicOrder21Subgroup := by
  intro hcomm
  let x : metacyclicOrder21Subgroup :=
    ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1), by simp⟩
  let y : metacyclicOrder21Subgroup :=
    ⟨SemidirectProduct.inr unitTwoModSeven, by simp [val_unitTwoModSeven]⟩
  have hxy : x * y = y * x := mul_comm' x y
  have hval : (x.1 * y.1).left.toAdd = (y.1 * x.1).left.toAdd :=
    congrArg (fun z : metacyclicOrder21Subgroup ↦ z.1.left.toAdd) hxy
  simp only [x, y, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    map_one, mul_one, one_mul, TauCeti.affineAction_apply_toAdd, val_unitTwoModSeven,
    toAdd_ofAdd] at hval
  exact absurd hval (by decide)

/-- The cyclic normal translation subgroup `C₇` inside `metacyclicOrder21Subgroup`. -/
def metacyclicOrder21NormalSeven : Subgroup metacyclicOrder21Subgroup :=
  (TauCeti.affineTranslationSubgroup (ZMod 7)).subgroupOf metacyclicOrder21Subgroup

/-- Explicit unfolding of `metacyclicOrder21NormalSeven`. -/
theorem metacyclicOrder21NormalSeven_def :
    metacyclicOrder21NormalSeven =
      (TauCeti.affineTranslationSubgroup (ZMod 7)).subgroupOf metacyclicOrder21Subgroup := by
  rfl

/-- An element of `metacyclicOrder21Subgroup` belongs to `metacyclicOrder21NormalSeven` if and only
if its linear coordinate equals `1`. -/
@[simp, grind =]
theorem mem_metacyclicOrder21NormalSeven_iff {x : metacyclicOrder21Subgroup} :
    x ∈ metacyclicOrder21NormalSeven ↔ x.1.right = 1 := by
  rw [metacyclicOrder21NormalSeven_def, Subgroup.mem_subgroupOf,
    TauCeti.mem_affineTranslationSubgroup_iff]

/-- `metacyclicOrder21NormalSeven` is a normal subgroup of `metacyclicOrder21Subgroup`. -/
theorem normal_metacyclicOrder21NormalSeven : metacyclicOrder21NormalSeven.Normal := by
  rw [metacyclicOrder21NormalSeven_def]
  infer_instance

/-- `metacyclicOrder21NormalSeven` has order `7`. -/
theorem natCard_metacyclicOrder21NormalSeven :
    Nat.card metacyclicOrder21NormalSeven = 7 := by
  have hle : TauCeti.affineTranslationSubgroup (ZMod 7) ≤ metacyclicOrder21Subgroup := by
    intro g hg
    rw [TauCeti.mem_affineTranslationSubgroup_iff] at hg
    simp [hg]
  rw [metacyclicOrder21NormalSeven_def,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
    TauCeti.card_affineTranslationSubgroup, Nat.card_eq_fintype_card, ZMod.card]

/-- `metacyclicOrder21NormalSeven` is cyclic (of prime order `7`). -/
theorem isCyclic_metacyclicOrder21NormalSeven : IsCyclic metacyclicOrder21NormalSeven := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact isCyclic_of_prime_card natCard_metacyclicOrder21NormalSeven

/-- `metacyclicOrder21NormalSeven` is commutative. -/
theorem isMulCommutative_metacyclicOrder21NormalSeven :
    IsMulCommutative metacyclicOrder21NormalSeven := by
  have : IsCyclic metacyclicOrder21NormalSeven := isCyclic_metacyclicOrder21NormalSeven
  exact inferInstance

/-- `metacyclicOrder21NormalSeven` has prime index `3` in `metacyclicOrder21Subgroup`. -/
theorem index_metacyclicOrder21NormalSeven :
    metacyclicOrder21NormalSeven.index = 3 := by
  have hmul := metacyclicOrder21NormalSeven.index_mul_card
  rw [natCard_metacyclicOrder21NormalSeven, natCard_metacyclicOrder21Subgroup] at hmul
  omega

/-- For prime index `p = 3`, `2 * 3 - 1 = 5` does not divide the order `21` of
`metacyclicOrder21Subgroup`. -/
theorem not_two_mul_three_sub_one_dvd_natCard_metacyclicOrder21Subgroup :
    ¬ (2 * 3 - 1) ∣ Nat.card metacyclicOrder21Subgroup := by
  rw [natCard_metacyclicOrder21Subgroup]
  decide

private def sylowThreeGen (b : ZMod 7) : metacyclicOrder21Subgroup :=
  ⟨⟨Multiplicative.ofAdd b, unitTwoModSeven⟩, by simp [val_unitTwoModSeven]⟩

@[simp]
private lemma left_toAdd_sylowThreeGen (b : ZMod 7) :
    (sylowThreeGen b).1.left.toAdd = b :=
  rfl

@[simp]
private lemma right_sylowThreeGen (b : ZMod 7) :
    (sylowThreeGen b).1.right = unitTwoModSeven :=
  rfl

private lemma left_toAdd_sylowThreeGen_sq (b : ZMod 7) :
    ((sylowThreeGen b ^ 2).1).left.toAdd = 3 * b := by
  simp only [sq, Subgroup.coe_mul, SemidirectProduct.mul_left, toAdd_mul,
    TauCeti.affineAction_apply_toAdd, left_toAdd_sylowThreeGen, right_sylowThreeGen,
    val_unitTwoModSeven]
  ring

private lemma right_sylowThreeGen_sq (b : ZMod 7) :
    ((sylowThreeGen b ^ 2).1).right = unitTwoModSeven ^ 2 := by
  simp [sq]

private lemma sylowThreeGen_pow_three (b : ZMod 7) :
    sylowThreeGen b ^ 3 = 1 := by
  apply Subtype.ext
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    have hcalc : (sylowThreeGen b ^ 3).1.left.toAdd = (7 : ZMod 7) * b := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one]
      simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, toAdd_mul,
        TauCeti.affineAction_apply_toAdd, left_toAdd_sylowThreeGen_sq, right_sylowThreeGen_sq,
        left_toAdd_sylowThreeGen, Units.val_pow_eq_pow_val, val_unitTwoModSeven]
      ring
    rw [hcalc]
    have h7 : (7 : ZMod 7) = 0 := by decide
    rw [h7, zero_mul]
    rfl
  · change (unitTwoModSeven ^ 3 : (ZMod 7)ˣ) = 1
    exact unitTwoModSeven_pow_three

private lemma mem_zpowers_sylowThreeGen_iff {b : ZMod 7} {x : metacyclicOrder21Subgroup} :
    x ∈ Subgroup.zpowers (sylowThreeGen b) ↔
      x = 1 ∨ x = sylowThreeGen b ∨ x = sylowThreeGen b ^ 2 := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
  · have h3 : sylowThreeGen b ^ (3 : ℤ) = 1 := by
      exact_mod_cast sylowThreeGen_pow_three b
    have hmod : sylowThreeGen b ^ n = sylowThreeGen b ^ (n % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 3]
      rw [zpow_add, zpow_mul, h3, one_zpow, mul_one]
    rw [← hn, hmod]
    have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · rw [h0, zpow_zero]
      exact Or.inl rfl
    · rw [h1, zpow_one]
      exact Or.inr (Or.inl rfl)
    · rw [h2]
      exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩
    · exact ⟨2, rfl⟩

private lemma natCard_zpowers_sylowThreeGen (b : ZMod 7) :
    Nat.card (Subgroup.zpowers (sylowThreeGen b)) = 3 := by
  rw [Nat.card_zpowers]
  refine orderOf_eq_prime (sylowThreeGen_pow_three b) ?_
  intro h1
  have hr : unitTwoModSeven = 1 :=
    congrArg (fun z : metacyclicOrder21Subgroup ↦ z.1.right) h1
  exact absurd hr (by decide)

/-- The metacyclic group `metacyclicOrder21Subgroup` of order `21` realizes a subgroup TPP
triple `(S, T, U)` of parameter type `(3, 3, 3)` and size `27` via three Sylow-`3` subgroups. -/
theorem exists_isTripleProduct_three_three_three_metacyclicOrder21Subgroup :
    ∃ S T U : Subgroup metacyclicOrder21Subgroup,
      Subgroup.IsTripleProduct S T U ∧
        Nat.card S = 3 ∧ Nat.card T = 3 ∧ Nat.card U = 3 ∧
        Nat.card S * Nat.card T * Nat.card U = 27 := by
  let S : Subgroup metacyclicOrder21Subgroup := Subgroup.zpowers (sylowThreeGen 0)
  let T : Subgroup metacyclicOrder21Subgroup := Subgroup.zpowers (sylowThreeGen 1)
  let U : Subgroup metacyclicOrder21Subgroup := Subgroup.zpowers (sylowThreeGen 2)
  refine ⟨S, T, U, ?_, natCard_zpowers_sylowThreeGen 0, natCard_zpowers_sylowThreeGen 1,
    natCard_zpowers_sylowThreeGen 2, ?_⟩
  · rw [Subgroup.isTripleProduct_iff]
    intro s hs t ht u hu hstu
    have hs_c := mem_zpowers_sylowThreeGen_iff.mp hs
    have ht_c := mem_zpowers_sylowThreeGen_iff.mp ht
    have hu_c := mem_zpowers_sylowThreeGen_iff.mp hu
    have hl : (s * t * u).1.left.toAdd = 0 :=
      congrArg (fun z : metacyclicOrder21Subgroup ↦ z.1.left.toAdd) hstu
    have hr : ((s * t * u).1.right : ZMod 7) = 1 :=
      congrArg (fun z : metacyclicOrder21Subgroup ↦ (z.1.right : ZMod 7)) hstu
    rcases hs_c with rfl | rfl | rfl <;>
      rcases ht_c with rfl | rfl | rfl <;>
      rcases hu_c with rfl | rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    all_goals
      simp only [Subgroup.coe_mul, Subgroup.coe_one, SemidirectProduct.mul_left,
        SemidirectProduct.mul_right, SemidirectProduct.one_left, SemidirectProduct.one_right,
        toAdd_mul, toAdd_one, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one,
        TauCeti.affineAction_apply_toAdd, left_toAdd_sylowThreeGen, right_sylowThreeGen,
        left_toAdd_sylowThreeGen_sq, right_sylowThreeGen_sq, val_unitTwoModSeven] at hl hr
      first
      | exact absurd hr (by decide)
      | exact absurd hl (by decide)
  · rw [natCard_zpowers_sylowThreeGen 0, natCard_zpowers_sylowThreeGen 1,
      natCard_zpowers_sylowThreeGen 2]

/-- The subgroup TPP capacity of `metacyclicOrder21Subgroup` is at least `27`. -/
theorem twenty_seven_le_subgroupTppCapacity_metacyclicOrder21Subgroup :
    27 ≤ subgroupTppCapacity metacyclicOrder21Subgroup := by
  rcases exists_isTripleProduct_three_three_three_metacyclicOrder21Subgroup with
    ⟨S, T, U, hSTU, -, -, -, hsize⟩
  exact hsize ▸ hSTU.natCard_mul_le_subgroupTppCapacity

/-- On `metacyclicOrder21Subgroup`, the subgroup TPP ratio satisfies `9 / 7 ≤ ρ₀(G)`. -/
theorem nine_sevenths_le_subgroupTppRatio_metacyclicOrder21Subgroup :
    (9 : ℝ) / 7 ≤ subgroupTppRatio metacyclicOrder21Subgroup := by
  have hcap : (27 : ℝ) ≤ (subgroupTppCapacity metacyclicOrder21Subgroup : ℝ) := by
    exact_mod_cast twenty_seven_le_subgroupTppCapacity_metacyclicOrder21Subgroup
  rw [subgroupTppRatio_def, natCard_metacyclicOrder21Subgroup]
  push_cast
  linarith

/-- On `metacyclicOrder21Subgroup`, the subgroup TPP ratio strictly exceeds `1`:
`1 < subgroupTppRatio metacyclicOrder21Subgroup`, witnessing that `ρ₀(G) > 1` occurs at prime
index `p = 3` even when `(2 * p - 1) ∤ |G|`. -/
theorem one_lt_subgroupTppRatio_metacyclicOrder21Subgroup :
    1 < subgroupTppRatio metacyclicOrder21Subgroup :=
  lt_of_lt_of_le (by norm_num) nine_sevenths_le_subgroupTppRatio_metacyclicOrder21Subgroup

/-- The ratio `27 / 21 = 9 / 7` realized by the `(3, 3, 3)` triple in `C₇ ⋊ C₃` satisfies the
strict prime-index bound `27 / 21 < 3 ^ 2 / (2 * 3 - 1) = 9 / 5`. -/
theorem twenty_seven_div_twenty_one_lt_primeIndexTppBound_three :
    (27 : ℝ) / 21 < (3 : ℝ) ^ 2 / (2 * (3 : ℝ) - 1) := by
  norm_num

/-- Packaging of the order-`21` non-abelian metacyclic benchmark `C₇ ⋊ C₃` (GAP ID `[21, 1]`):
there exists a finite non-abelian group `G` of order `21` containing a cyclic normal subgroup `H`
of prime index `3` with `¬ (2 * 3 - 1) ∣ Nat.card G` that realizes a `(3, 3, 3)` subgroup TPP
triple of size `27` and satisfies `(9 : ℝ) / 7 ≤ subgroupTppRatio G` (hence `1 < subgroupTppRatio
G`). -/
theorem exists_metacyclic_order_twenty_one_subgroupTppRatio_gt_one :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      Nat.card G = 21 ∧
        ¬ IsMulCommutative G ∧
        H.Normal ∧
        IsCyclic H ∧
        H.index = 3 ∧
        ¬ (2 * 3 - 1) ∣ Nat.card G ∧
        27 ≤ subgroupTppCapacity G ∧
        (9 : ℝ) / 7 ≤ subgroupTppRatio G ∧
        1 < subgroupTppRatio G :=
  ⟨metacyclicOrder21Subgroup, inferInstance, inferInstance, metacyclicOrder21NormalSeven,
    natCard_metacyclicOrder21Subgroup,
    not_isMulCommutative_metacyclicOrder21Subgroup,
    normal_metacyclicOrder21NormalSeven,
    isCyclic_metacyclicOrder21NormalSeven,
    index_metacyclicOrder21NormalSeven,
    not_two_mul_three_sub_one_dvd_natCard_metacyclicOrder21Subgroup,
    twenty_seven_le_subgroupTppCapacity_metacyclicOrder21Subgroup,
    nine_sevenths_le_subgroupTppRatio_metacyclicOrder21Subgroup,
    one_lt_subgroupTppRatio_metacyclicOrder21Subgroup⟩

end MetacyclicOrder21

/-! ### 2. Order-`32` Non-Cyclic Abelian-Index-`2` Counterexample `(C₂)⁴ ⋊ C₂` -/

section ElementaryFourSemidirectTwo

private def swapElemFour (v : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
  ((v.1.2, v.1.1), (v.2.2, v.2.1))

@[simp]
private lemma swapElemFour_swapElemFour (v : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    swapElemFour (swapElemFour v) = v :=
  rfl

private def swapMulAutFour :
    MulAut (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))) where
  toFun x := Multiplicative.ofAdd (swapElemFour x.toAdd)
  invFun x := Multiplicative.ofAdd (swapElemFour x.toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
private lemma toAdd_swapMulAutFour_apply
    (x : Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))) :
    (swapMulAutFour x).toAdd = swapElemFour x.toAdd :=
  rfl

/-- The involutive `Multiplicative (ZMod 2)` action on
`Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))` in which `1 ∈ ZMod 2` swaps both
coordinate pairs `(b₀, b₁) ↦ (b₁, b₀)` and `(b₂, b₃) ↦ (b₃, b₂)`. -/
def elementaryFourSwapAction :
    Multiplicative (ZMod 2) →*
      MulAut (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))) where
  toFun a := if a.toAdd = 0 then 1 else swapMulAutFour
  map_one' := rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    rcases a with a
    rcases b with b
    rcases x with ⟨⟨b₀, b₁⟩, ⟨b₂, b₃⟩⟩
    fin_cases a <;> fin_cases b <;> rfl

/-- The `2`-group `(C₂ × C₂ × C₂ × C₂) ⋊ C₂` of order `32` (GAP ID `[32, 27]`). -/
abbrev elementaryFourSemidirectTwo : Type :=
  Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ⋊[elementaryFourSwapAction]
    Multiplicative (ZMod 2)

/-- `elementaryFourSemidirectTwo` is finite. -/
theorem finite_elementaryFourSemidirectTwo : Finite elementaryFourSemidirectTwo :=
  Finite.of_equiv
    (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) × Multiplicative (ZMod 2))
    SemidirectProduct.equivProd.symm

/-- `elementaryFourSemidirectTwo` has order `32`. -/
theorem natCard_elementaryFourSemidirectTwo :
    Nat.card elementaryFourSemidirectTwo = 32 := by
  have hcard2 : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, hcard2]

private lemma two_add_self_zmod_two (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma two_add_self_elemFour (v : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) : v + v = 0 := by
  rcases v with ⟨⟨b₀, b₁⟩, ⟨b₂, b₃⟩⟩
  exact Prod.ext
    (Prod.ext (two_add_self_zmod_two b₀) (two_add_self_zmod_two b₁))
    (Prod.ext (two_add_self_zmod_two b₂) (two_add_self_zmod_two b₃))

private lemma sq_right_elementaryFourSemidirectTwo (g : elementaryFourSemidirectTwo) :
    (g ^ 2).right = 1 := by
  rw [sq, SemidirectProduct.mul_right]
  exact Multiplicative.toAdd.injective (two_add_self_zmod_two g.right.toAdd)

/-- Every element of `elementaryFourSemidirectTwo` has order dividing `4` (`g ^ 4 = 1`). -/
theorem pow_four_eq_one_elementaryFourSemidirectTwo (g : elementaryFourSemidirectTwo) :
    g ^ 4 = 1 := by
  have hpow : g ^ 4 = (g ^ 2) * (g ^ 2) := by
    rw [← pow_add]
  rw [hpow]
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    rw [SemidirectProduct.mul_left, sq_right_elementaryFourSemidirectTwo, map_one,
      MulAut.one_apply, toAdd_mul]
    exact two_add_self_elemFour (g ^ 2).left.toAdd
  · rw [SemidirectProduct.mul_right, sq_right_elementaryFourSemidirectTwo, mul_one]
    rfl

/-- The normal elementary abelian translation subgroup `(C₂)⁴` of index `2` in
`elementaryFourSemidirectTwo`. -/
def elementaryFourSubgroup : Subgroup elementaryFourSemidirectTwo :=
  SemidirectProduct.rightHom.ker

/-- Explicit unfolding of `elementaryFourSubgroup`. -/
theorem elementaryFourSubgroup_def :
    elementaryFourSubgroup = SemidirectProduct.rightHom.ker := by
  rfl

/-- An element of `elementaryFourSemidirectTwo` lies in `elementaryFourSubgroup` if and only if
its `Multiplicative (ZMod 2)` coordinate is `1`. -/
@[simp, grind =]
theorem mem_elementaryFourSubgroup_iff {g : elementaryFourSemidirectTwo} :
    g ∈ elementaryFourSubgroup ↔ g.right = 1 := by
  rfl

/-- `elementaryFourSubgroup` is normal in `elementaryFourSemidirectTwo`. -/
theorem normal_elementaryFourSubgroup : elementaryFourSubgroup.Normal := by
  rw [elementaryFourSubgroup_def]
  infer_instance

/-- `elementaryFourSubgroup` has order `16`. -/
theorem natCard_elementaryFourSubgroup :
    Nat.card elementaryFourSubgroup = 16 := by
  have hcard2 : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [elementaryFourSubgroup_def, ← SemidirectProduct.range_inl_eq_ker_rightHom]
  have hinj : Function.Injective
      (SemidirectProduct.inl :
        Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) →* elementaryFourSemidirectTwo) :=
    SemidirectProduct.inl_injective
  rw [(Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm,
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, hcard2]

/-- `elementaryFourSubgroup` has index `2` in `elementaryFourSemidirectTwo`. -/
theorem index_elementaryFourSubgroup :
    elementaryFourSubgroup.index = 2 := by
  have hmul := elementaryFourSubgroup.index_mul_card
  rw [natCard_elementaryFourSubgroup, natCard_elementaryFourSemidirectTwo] at hmul
  omega

/-- `elementaryFourSubgroup` is commutative (`IsMulCommutative`). -/
theorem isMulCommutative_elementaryFourSubgroup :
    IsMulCommutative elementaryFourSubgroup := by
  rw [elementaryFourSubgroup_def, ← SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

/-- No subgroup of index `2` in `elementaryFourSemidirectTwo` is cyclic, since every subgroup of
index `2` has order `16` while every element satisfies `g ^ 4 = 1`. -/
theorem not_isCyclic_of_index_eq_two_elementaryFourSemidirectTwo
    (K : Subgroup elementaryFourSemidirectTwo) (hidx : K.index = 2) :
    ¬ IsCyclic K := by
  intro hcyc
  have hcardK : Nat.card K = 16 := by
    have hmul := K.index_mul_card
    rw [hidx, natCard_elementaryFourSemidirectTwo] at hmul
    omega
  rcases hcyc.exists_generator with ⟨x, hx⟩
  have hpow4 : x ^ 4 = 1 :=
    Subtype.ext (pow_four_eq_one_elementaryFourSemidirectTwo x.1)
  have hle4 : orderOf x ≤ 4 := orderOf_le_of_pow_eq_one (by decide) hpow4
  have htop : Subgroup.zpowers x = ⊤ := eq_top_iff.mpr fun y _ ↦ hx y
  have hord : orderOf x = 16 := by
    calc orderOf x
        = Nat.card (Subgroup.zpowers x) := (Nat.card_zpowers x).symm
      _ = Nat.card (⊤ : Subgroup K) := by rw [htop]
      _ = Nat.card K := Nat.card_congr Subgroup.topEquiv.toEquiv
      _ = 16 := hcardK
  omega

/-- `elementaryFourSubgroup` is not cyclic. -/
theorem not_isCyclic_elementaryFourSubgroup :
    ¬ IsCyclic elementaryFourSubgroup :=
  not_isCyclic_of_index_eq_two_elementaryFourSemidirectTwo
    elementaryFourSubgroup index_elementaryFourSubgroup

private def mkElem32 (b₀ b₁ b₂ b₃ c : ZMod 2) : elementaryFourSemidirectTwo :=
  ⟨Multiplicative.ofAdd ((b₀, b₁), (b₂, b₃)), Multiplicative.ofAdd c⟩

private def encodeElem32 (g : elementaryFourSemidirectTwo) : Fin 32 :=
  let v := g.left.toAdd
  let c := g.right.toAdd
  ⟨16 * v.1.1.val + 8 * v.1.2.val + 4 * v.2.1.val + 2 * v.2.2.val + c.val, by
    have h0 : v.1.1.val < 2 := ZMod.val_lt _
    have h1 : v.1.2.val < 2 := ZMod.val_lt _
    have h2 : v.2.1.val < 2 := ZMod.val_lt _
    have h3 : v.2.2.val < 2 := ZMod.val_lt _
    have hc : c.val < 2 := ZMod.val_lt _
    omega⟩

private lemma bit_eq_of_val_lt_two {a b : ZMod 2} (h : a.val = b.val) : a = b :=
  ZMod.val_injective 2 h

private lemma encodeElem32_injective : Function.Injective encodeElem32 := by
  intro g h e
  have he : (encodeElem32 g).val = (encodeElem32 h).val := congrArg Fin.val e
  dsimp only [encodeElem32] at he
  have hg0 : g.left.toAdd.1.1.val < 2 := ZMod.val_lt _
  have hg1 : g.left.toAdd.1.2.val < 2 := ZMod.val_lt _
  have hg2 : g.left.toAdd.2.1.val < 2 := ZMod.val_lt _
  have hg3 : g.left.toAdd.2.2.val < 2 := ZMod.val_lt _
  have hgc : g.right.toAdd.val < 2 := ZMod.val_lt _
  have hh0 : h.left.toAdd.1.1.val < 2 := ZMod.val_lt _
  have hh1 : h.left.toAdd.1.2.val < 2 := ZMod.val_lt _
  have hh2 : h.left.toAdd.2.1.val < 2 := ZMod.val_lt _
  have hh3 : h.left.toAdd.2.2.val < 2 := ZMod.val_lt _
  have hhc : h.right.toAdd.val < 2 := ZMod.val_lt _
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact bit_eq_of_val_lt_two (by omega)
    · exact bit_eq_of_val_lt_two (by omega)
    · exact bit_eq_of_val_lt_two (by omega)
    · exact bit_eq_of_val_lt_two (by omega)
  · apply Multiplicative.toAdd.injective
    exact bit_eq_of_val_lt_two (by omega)

private def finsetS32 : Finset elementaryFourSemidirectTwo :=
  {mkElem32 0 0 0 0 0, mkElem32 0 0 0 1 1, mkElem32 0 1 1 0 1,
   mkElem32 1 0 1 0 0, mkElem32 1 1 0 0 1, mkElem32 1 1 0 1 0}

private def finsetT32 : Finset elementaryFourSemidirectTwo :=
  {mkElem32 0 0 0 0 0, mkElem32 0 1 0 1 0, mkElem32 1 0 1 1 0, mkElem32 1 1 1 0 0}

private def finsetU32 : Finset elementaryFourSemidirectTwo :=
  {mkElem32 0 0 0 0 0, mkElem32 0 0 0 0 1}

private lemma finset_eq_singleton_one_of_map_encode {X : Finset elementaryFourSemidirectTwo}
    (hmap : X.image encodeElem32 = {0}) :
    X = {1} := by
  have h1 : encodeElem32 1 = 0 := rfl
  refine Finset.ext fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have himg : encodeElem32 g ∈ X.image encodeElem32 := Finset.mem_image_of_mem encodeElem32 hg
    rw [hmap, Finset.mem_singleton, ← h1] at himg
    exact Finset.mem_singleton.mpr (encodeElem32_injective himg)
  · rw [Finset.mem_singleton.mp hg]
    have hmem0 : (0 : Fin 32) ∈ X.image encodeElem32 := by simp [hmap]
    rcases Finset.mem_image.mp hmem0 with ⟨x, hx, hx0⟩
    have hx1 : x = 1 := encodeElem32_injective (hx0.trans h1.symm)
    exact hx1 ▸ hx

/-- `elementaryFourSemidirectTwo` realizes an explicit basic subset TPP triple `(S, T, U)` of
parameter type `(6, 4, 2)` and triple size `48`. -/
theorem exists_isBasicTripleProduct_six_four_two_elementaryFourSemidirectTwo :
    ∃ S T U : Set elementaryFourSemidirectTwo,
      Set.IsBasicTripleProduct S T U ∧
        Nat.card S = 6 ∧ Nat.card T = 4 ∧ Nat.card U = 2 ∧
        Nat.card S * Nat.card T * Nat.card U = 48 := by
  let S : Set elementaryFourSemidirectTwo := (finsetS32 : Set elementaryFourSemidirectTwo)
  let T : Set elementaryFourSemidirectTwo := (finsetT32 : Set elementaryFourSemidirectTwo)
  let U : Set elementaryFourSemidirectTwo := (finsetU32 : Set elementaryFourSemidirectTwo)
  have h1_mk : mkElem32 0 0 0 0 0 = 1 := rfl
  have h1S : (1 : elementaryFourSemidirectTwo) ∈ S := by
    rw [← h1_mk]
    exact Finset.mem_coe.mpr (by simp [finsetS32])
  have h1T : (1 : elementaryFourSemidirectTwo) ∈ T := by
    rw [← h1_mk]
    exact Finset.mem_coe.mpr (by simp [finsetT32])
  have h1U : (1 : elementaryFourSemidirectTwo) ∈ U := by
    rw [← h1_mk]
    exact Finset.mem_coe.mpr (by simp [finsetU32])
  have hqTU_fin :
      (finsetT32 * finsetT32⁻¹) ∩ (finsetU32 * finsetU32⁻¹) = {1} :=
    finset_eq_singleton_one_of_map_encode (by decide)
  have hqSTU_fin :
      (finsetS32 * finsetS32⁻¹) ∩ ((finsetT32 * finsetT32⁻¹) * (finsetU32 * finsetU32⁻¹)) =
        {1} :=
    finset_eq_singleton_one_of_map_encode (by decide)
  have htpp : Set.IsTripleProduct S T U := by
    rw [Set.isTripleProduct_iff_quotientSet_inter ⟨1, h1S⟩ ⟨1, h1T⟩ ⟨1, h1U⟩]
    refine ⟨?_, ?_⟩
    · have hcoe := congrArg (fun X : Finset elementaryFourSemidirectTwo ↦
        (X : Set elementaryFourSemidirectTwo)) hqSTU_fin
      simpa only [S, T, U, Set.quotientSet_def, Finset.coe_inter, Finset.coe_mul, Finset.coe_inv,
        Finset.coe_singleton] using hcoe
    · have hcoe := congrArg (fun X : Finset elementaryFourSemidirectTwo ↦
        (X : Set elementaryFourSemidirectTwo)) hqTU_fin
      simpa only [T, U, Set.quotientSet_def, Finset.coe_inter, Finset.coe_mul, Finset.coe_inv,
        Finset.coe_singleton] using hcoe
  have hbas : Set.IsBasicTripleProduct S T U :=
    Set.isBasicTripleProduct_iff_one_mem.mpr ⟨htpp, ⟨⟨h1S, h1T⟩, h1U⟩⟩
  have hcardS : Nat.card S = 6 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,
      ← Finset.card_image_of_injective finsetS32 encodeElem32_injective]
    decide
  have hcardT : Nat.card T = 4 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,
      ← Finset.card_image_of_injective finsetT32 encodeElem32_injective]
    decide
  have hcardU : Nat.card U = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,
      ← Finset.card_image_of_injective finsetU32 encodeElem32_injective]
    decide
  refine ⟨S, T, U, hbas, hcardS, hcardT, hcardU, ?_⟩
  rw [hcardS, hcardT, hcardU]

/-- The subset TPP capacity of `elementaryFourSemidirectTwo` is at least `48`. -/
theorem forty_eight_le_tppCapacity_elementaryFourSemidirectTwo :
    48 ≤ tppCapacity elementaryFourSemidirectTwo := by
  have : Finite elementaryFourSemidirectTwo := finite_elementaryFourSemidirectTwo
  rcases exists_isBasicTripleProduct_six_four_two_elementaryFourSemidirectTwo with
    ⟨S, T, U, hbas, -, -, -, hsize⟩
  exact hsize ▸ hbas.isTripleProduct.natCard_mul_le_tppCapacity

/-- On `elementaryFourSemidirectTwo` of order `32`, `3 / 2 ≤ Group.tppRatio G`. -/
theorem three_halves_le_tppRatio_elementaryFourSemidirectTwo :
    (3 : ℝ) / 2 ≤ tppRatio elementaryFourSemidirectTwo := by
  have hcap : (48 : ℝ) ≤ (tppCapacity elementaryFourSemidirectTwo : ℝ) := by
    exact_mod_cast forty_eight_le_tppCapacity_elementaryFourSemidirectTwo
  rw [tppRatio_def, natCard_elementaryFourSemidirectTwo]
  push_cast
  linarith

/-- On `elementaryFourSemidirectTwo`, `Group.tppRatio` strictly exceeds the index-`2` bound
`4 / 3`. -/
theorem four_thirds_lt_tppRatio_elementaryFourSemidirectTwo :
    (4 : ℝ) / 3 < tppRatio elementaryFourSemidirectTwo :=
  lt_of_lt_of_le (by norm_num) three_halves_le_tppRatio_elementaryFourSemidirectTwo

/-- Counterexample showing that `Group.CyclicPrimeIndexTppConjecture` does not extend from cyclic
normal subgroups of prime index to arbitrary abelian normal subgroups of prime index: there exists
a finite group `G` of order `32` containing an abelian normal non-cyclic subgroup `H` of index `2`,
having no cyclic subgroup of index `2`, and satisfying `3 / 2 ≤ Group.tppRatio G` (hence
`4 / 3 < Group.tppRatio G`). -/
theorem exists_abelian_normal_index_two_tppRatio_gt_four_thirds :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      H.Normal ∧
        IsMulCommutative H ∧
        ¬ IsCyclic H ∧
        (∀ K : Subgroup G, K.index = 2 → ¬ IsCyclic K) ∧
        H.index = 2 ∧
        (3 : ℝ) / 2 ≤ tppRatio G ∧
        (4 : ℝ) / 3 < tppRatio G :=
  ⟨elementaryFourSemidirectTwo, inferInstance, finite_elementaryFourSemidirectTwo,
    elementaryFourSubgroup, normal_elementaryFourSubgroup,
    isMulCommutative_elementaryFourSubgroup,
    not_isCyclic_elementaryFourSubgroup,
    not_isCyclic_of_index_eq_two_elementaryFourSemidirectTwo,
    index_elementaryFourSubgroup,
    three_halves_le_tppRatio_elementaryFourSemidirectTwo,
    four_thirds_lt_tppRatio_elementaryFourSemidirectTwo⟩

/-- Negation of the naive generalization of `Group.CyclicPrimeIndexTppConjecture` replacing
`IsCyclic H` by `IsMulCommutative H`: it is false that every finite group `G` with an abelian
normal subgroup `H` of prime index `p` satisfies `Group.tppRatio G ≤ p ^ 2 / (2 * p - 1)`. -/
theorem not_forall_abelian_normal_prime_index_tppRatio_le :
    ¬ ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) [H.Normal] {p : ℕ},
        IsMulCommutative H → p.Prime → H.index = p →
          tppRatio G ≤ (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) := by
  intro hall
  have : Finite elementaryFourSemidirectTwo := finite_elementaryFourSemidirectTwo
  have : elementaryFourSubgroup.Normal := normal_elementaryFourSubgroup
  have hle : tppRatio elementaryFourSemidirectTwo ≤ (2 : ℝ) ^ 2 / (2 * (2 : ℝ) - 1) :=
    hall elementaryFourSemidirectTwo elementaryFourSubgroup
      isMulCommutative_elementaryFourSubgroup Nat.prime_two index_elementaryFourSubgroup
  have hgt := four_thirds_lt_tppRatio_elementaryFourSemidirectTwo
  norm_num at hle
  linarith

end ElementaryFourSemidirectTwo

/-! ### 3. Minimal Prime Cyclic-Subgroup Index Normality Counterexample `AGL₁(𝔽₅)` of Order `20` -/

section AffineFiveNormalityCounterexample

/-- The one-dimensional affine group `TauCeti.AffineGroup (ZMod 5)` over `𝔽₅` has order `20`. -/
theorem natCard_affineGroup_zmod_five :
    Nat.card (TauCeti.AffineGroup (ZMod 5)) = 20 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [TauCeti.card_affineGroup (ZMod 5), Nat.card_eq_fintype_card, ZMod.card]

/-- The linear point stabilizer `TauCeti.affineLinearSubgroup (ZMod 5)` in
`TauCeti.AffineGroup (ZMod 5)` is cyclic (isomorphic to `(ZMod 5)ˣ` of order `4`). -/
theorem isCyclic_affineLinearSubgroup_zmod_five :
    IsCyclic (TauCeti.affineLinearSubgroup (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : TauCeti.affineLinearSubgroup (ZMod 5) →* (ZMod 5)ˣ :=
    SemidirectProduct.rightHom.comp (TauCeti.affineLinearSubgroup (ZMod 5)).subtype
  have hinj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hx0 : x.left.toAdd = 0 := (TauCeti.mem_affineLinearSubgroup_iff x).mp hx
    have hy0 : y.left.toAdd = 0 := (TauCeti.mem_affineLinearSubgroup_iff y).mp hy
    apply Subtype.ext
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (hx0.trans hy0.symm)) hxy
  exact isCyclic_of_injective f hinj

/-- `TauCeti.affineLinearSubgroup (ZMod 5)` has prime index `5` in
`TauCeti.AffineGroup (ZMod 5)`. -/
theorem index_affineLinearSubgroup_zmod_five :
    (TauCeti.affineLinearSubgroup (ZMod 5)).index = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul := (TauCeti.affineLinearSubgroup (ZMod 5)).index_mul_card
  rw [TauCeti.card_affineLinearSubgroup (ZMod 5), natCard_affineGroup_zmod_five,
    Nat.card_eq_fintype_card, ZMod.card] at hmul
  omega

/-- `TauCeti.affineLinearSubgroup (ZMod 5)` is not normal in `TauCeti.AffineGroup (ZMod 5)`
(conjugating `x ↦ 2 * x` by `x ↦ x + 1` produces a nonzero translation term). -/
theorem not_normal_affineLinearSubgroup_zmod_five :
    ¬ (TauCeti.affineLinearSubgroup (ZMod 5)).Normal := by
  intro hnorm
  let u₂ : (ZMod 5)ˣ := Units.mkOfMulEqOne 2 3 (by decide)
  let h : TauCeti.AffineGroup (ZMod 5) := SemidirectProduct.inr u₂
  let g : TauCeti.AffineGroup (ZMod 5) := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  have hh : h ∈ TauCeti.affineLinearSubgroup (ZMod 5) := by
    simp [h]
  have hconj : g * h * g⁻¹ ∈ TauCeti.affineLinearSubgroup (ZMod 5) :=
    hnorm.conj_mem h hh g
  rw [TauCeti.mem_affineLinearSubgroup_iff] at hconj
  simp only [g, h, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
    inv_one, map_one, MulAut.one_apply, mul_one, toAdd_mul, toAdd_inv, toAdd_ofAdd,
    TauCeti.affineAction_apply_toAdd] at hconj
  have hval : (1 : ZMod 5) + ((u₂ : ZMod 5) * (-1)) = 0 := by
    simpa using hconj
  change (1 : ZMod 5) + (2 : ZMod 5) * (-1) = 0 at hval
  exact absurd hval (by decide)

private lemma pow_four_or_pow_five_eq_one_affineGroup_zmod_five
    (g : TauCeti.AffineGroup (ZMod 5)) :
    g ^ 4 = 1 ∨ g ^ 5 = 1 := by
  by_cases hr : g.right = 1
  · right
    have hg_inl : g = SemidirectProduct.inl g.left :=
      SemidirectProduct.ext rfl (hr.trans (SemidirectProduct.right_inl g.left).symm)
    rw [hg_inl, ← map_pow]
    have h5 : g.left ^ 5 = 1 := by
      apply Multiplicative.toAdd.injective
      have hval : (g.left ^ 5).toAdd = 5 • g.left.toAdd := toAdd_pow g.left 5
      rw [hval]
      have b_eq : ∀ b : ZMod 5, 5 • b = 0 := by decide
      exact b_eq g.left.toAdd
    rw [h5, map_one]
  · left
    have hu1 : (g.right : ZMod 5) ≠ 1 := fun hv ↦ hr (Units.ext hv)
    have hu4 : g.right ^ 4 = 1 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hcard_u : Nat.card (ZMod 5)ˣ = 4 := by
        rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
      rw [← hcard_u, ← Fintype.card_eq_nat_card]
      exact pow_card_eq_one
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      have hgeom :
          (g ^ 4).left.toAdd =
            (1 + (g.right : ZMod 5) + (g.right : ZMod 5) ^ 2 + (g.right : ZMod 5) ^ 3) *
              g.left.toAdd := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
          TauCeti.affineAction_apply_toAdd, Units.val_mul]
        ring
      rw [hgeom]
      have hsum :
          1 + (g.right : ZMod 5) + (g.right : ZMod 5) ^ 2 + (g.right : ZMod 5) ^ 3 = 0 := by
        have hfac :
            ((g.right : ZMod 5) - 1) *
              (1 + (g.right : ZMod 5) + (g.right : ZMod 5) ^ 2 + (g.right : ZMod 5) ^ 3) =
              (g.right : ZMod 5) ^ 4 - 1 := by
          ring
        have hpow4_val : (g.right : ZMod 5) ^ 4 = 1 := by
          rw [← Units.val_pow_eq_pow_val, hu4, Units.val_one]
        rw [hpow4_val, sub_self] at hfac
        have : Fact (Nat.Prime 5) := ⟨by decide⟩
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1)
      rw [hsum, zero_mul]
      rfl
    · have hr4 : (g ^ 4).right = g.right ^ 4 :=
        SemidirectProduct.rightHom.map_pow g 4
      rw [hr4, hu4, SemidirectProduct.one_right]

/-- Every cyclic subgroup `K` of prime index in `TauCeti.AffineGroup (ZMod 5)` has `K.index = 5`:
since `|G| = 20` has prime divisors `2` and `5`, the only other candidate prime index is `2`, which
would require an element of order `10`, contradicting `g ^ 4 = 1 ∨ g ^ 5 = 1`. -/
theorem index_eq_five_of_isCyclic_of_prime_index_affineGroup_zmod_five
    (K : Subgroup (TauCeti.AffineGroup (ZMod 5))) (hcyc : IsCyclic K) (hq : K.index.Prime) :
    K.index = 5 := by
  have hmul := K.index_mul_card
  rw [natCard_affineGroup_zmod_five] at hmul
  have hdvd20 : K.index ∣ 20 := ⟨Nat.card K, hmul.symm⟩
  have hle : K.index ≤ 20 := Nat.le_of_dvd (by decide) hdvd20
  have hp2 : 2 ≤ K.index := hq.two_le
  have h2or5 : K.index = 2 ∨ K.index = 5 := by
    interval_cases hidx : K.index <;>
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact absurd hq (by decide)
      | exact absurd hdvd20 (by decide)
  rcases h2or5 with hidx2 | hidx5
  · exfalso
    rw [hidx2] at hmul
    have hcardK : Nat.card K = 10 := by omega
    rcases hcyc.exists_generator with ⟨x, hx⟩
    have htop : Subgroup.zpowers x = ⊤ := eq_top_iff.mpr fun y _ ↦ hx y
    have hord : orderOf x = 10 := by
      calc orderOf x
          = Nat.card (Subgroup.zpowers x) := (Nat.card_zpowers x).symm
        _ = Nat.card (⊤ : Subgroup K) := by rw [htop]
        _ = Nat.card K := Nat.card_congr Subgroup.topEquiv.toEquiv
        _ = 10 := hcardK
    rcases pow_four_or_pow_five_eq_one_affineGroup_zmod_five x.1 with h4 | h5
    · have hx4 : x ^ 4 = 1 := Subtype.ext h4
      have hle4 : orderOf x ≤ 4 := orderOf_le_of_pow_eq_one (by decide) hx4
      omega
    · have hx5 : x ^ 5 = 1 := Subtype.ext h5
      have hle5 : orderOf x ≤ 5 := orderOf_le_of_pow_eq_one (by decide) hx5
      omega
  · exact hidx5

/-- Every cyclic subgroup of prime index in `TauCeti.AffineGroup (ZMod 5)` has index at least `5`.
-/
theorem five_le_index_of_isCyclic_of_prime_index_affineGroup_zmod_five
    (K : Subgroup (TauCeti.AffineGroup (ZMod 5))) (hcyc : IsCyclic K) (hq : K.index.Prime) :
    5 ≤ K.index := by
  rw [index_eq_five_of_isCyclic_of_prime_index_affineGroup_zmod_five K hcyc hq]

/-- Counterexample contrasting smallest prime cyclic-subgroup index with `(Nat.card G).minFac`:
there exists a finite group `G` (namely `TauCeti.AffineGroup (ZMod 5)` of order `20`) and a cyclic
subgroup `H ≤ G` of prime index `H.index` such that `H.index ≤ K.index` for every cyclic subgroup
`K ≤ G` of prime index, yet `H` is not normal in `G`. -/
theorem exists_isCyclic_min_prime_index_not_normal :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      IsCyclic H ∧
        Nat.Prime H.index ∧
        (∀ K : Subgroup G, IsCyclic K → Nat.Prime K.index → H.index ≤ K.index) ∧
        ¬ H.Normal :=
  ⟨TauCeti.AffineGroup (ZMod 5), inferInstance, inferInstance,
    TauCeti.affineLinearSubgroup (ZMod 5),
    isCyclic_affineLinearSubgroup_zmod_five,
    index_affineLinearSubgroup_zmod_five.symm ▸ (by decide : Nat.Prime 5),
    fun K hcyc hq ↦ by
      rw [index_affineLinearSubgroup_zmod_five]
      exact five_le_index_of_isCyclic_of_prime_index_affineGroup_zmod_five K hcyc hq,
    not_normal_affineLinearSubgroup_zmod_five⟩

end AffineFiveNormalityCounterexample

end Papers.arxiv_2512_16730
