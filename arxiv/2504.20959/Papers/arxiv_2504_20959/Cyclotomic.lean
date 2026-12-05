module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Christopher Jefferson,
   Struan McCartney, "Digraph-defined external difference families and new circular external
   difference families", arXiv:2504.20959, https://arxiv.org/abs/2504.20959v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20959.Defs

/-!
# Cyclotomic External Difference Families: Complete Graphs, Tournaments, and Cycles

This module formalizes the cyclotomic external difference family constructions, tournament
orientations, circular external difference families, and undirected-cycle counterexamples to the
CEDF converse from Section 4 and Section 5.2 of Huczynska, Jefferson, and McCartney
(`arXiv:2504.20959`), under standard Lean axioms.

## Main declarations

- Primitive elements and cyclotomic classes in arbitrary finite fields:
  `IsPrimitiveElement`, `IsPrimitiveElement.zpowers_eq_top`, `exists_isPrimitiveElement`,
  `cyclotomicClass`, `cyclotomicBlocks`, `zero_notMem_cyclotomicClass`, `card_cyclotomicClass`,
  `pairwise_disjoint_cyclotomicBlocks`, `biUnion_cyclotomicBlocks`,
  `mem_cyclotomicClass_zero_iff`, `image_mul_pow_cyclotomicClass`,
  `image_mul_of_mem_cyclotomicClass_zero`.
- Complete-graph and tournament-defined cyclotomic EDFs:
  `isDigraphEDF_cyclotomicBlocks_complete`, `isEDF_cyclotomicBlocks`, `primElemZMod13`,
  `isPrimitiveElement_primElemZMod13`, `cyclotomicBlocks_zmod13_eq_gf13Blocks`,
  `isDigraphEDF_cyclotomicBlocks_zmod13_complete`, `neg_one_mem_cyclotomicClass_zero`,
  `isDigraphEDF_cyclotomicBlocks_tournament`,
  `isDigraphEDF_cyclotomicBlocks_zmod13_tournament`.
- Cyclotomic CEDFs and undirected-cycle EDFs that are not CEDFs:
  `IsCEDF.counting_eq`, `isCEDF_cyclotomicBlocks`, `isDigraphEDF_cyclotomicBlocks_cycle`,
  `evenCyclotomicBlocks`, `isDigraphEDF_evenCyclotomicBlocks_cycle`,
  `not_isCEDF_evenCyclotomicBlocks_comp`, `not_isCEDF_evenCyclotomicBlocks`,
  `isDigraphEDF_evenCyclotomicBlocks_cycle_and_not_isCEDF`, `primElemZMod19`,
  `evenCyclotomicBlocks_zmod19_eq`, `isDigraphEDF_evenCyclotomicBlocks_zmod19`,
  `not_isCEDF_evenCyclotomicBlocks_zmod19`, `zmod13CycleExampleBlocks`,
  `isDigraphEDF_zmod13CycleExampleBlocks`, `not_isCEDF_zmod13CycleExampleBlocks`,
  `not_isDigraphEDF_zmod13CycleExampleBlocks_of_isOrientationOf`, `zmod11CycleExampleBlocks`,
  `isDigraphEDF_zmod11CycleExampleBlocks`, `not_isCEDF_zmod11CycleExampleBlocks`.

## Source correspondence

- `HucJefMcCPaper_revArxiv.tex`:
  - Section 4 (`H-defined EDFs when H is complete`, lines 196–249):
    - `\label{def:cclass}` (lines 205–209): `IsPrimitiveElement`, `cyclotomicClass`,
      `cyclotomicBlocks`, `mem_cyclotomicClass_zero_iff`, and coset-partition properties.
    - `\label{thm:cycEDF}` (lines 213–215): `isDigraphEDF_cyclotomicBlocks_complete`,
      `isEDF_cyclotomicBlocks`.
    - `\label{ex:K_3EDF}` (lines 217–219): `primElemZMod13`,
      `cyclotomicBlocks_zmod13_eq_gf13Blocks`, `isDigraphEDF_cyclotomicBlocks_zmod13_complete`.
    - `\label{lem:SophieLaura}` (lines 229–231): `neg_one_mem_cyclotomicClass_zero`.
    - `\label{thm:cyc_tournament}` (lines 234–241): `isDigraphEDF_cyclotomicBlocks_tournament`.
    - Tournament example in `GF(13)` (lines 243–245):
      `isDigraphEDF_cyclotomicBlocks_zmod13_tournament`.
  - Section 5.2 (`EDFs defined by undirected cycles`, lines 617–655):
    - Cyclotomic CEDF theorem (lines 622–624): `isCEDF_cyclotomicBlocks`.
    - Even cyclotomic `C_a`-EDF not a CEDF (lines 630–639): `evenCyclotomicBlocks`,
      `isDigraphEDF_evenCyclotomicBlocks_cycle_and_not_isCEDF`.
    - `GF(19)` example with `a = b = 3` (lines 641–643): `primElemZMod19`,
      `evenCyclotomicBlocks_zmod19_eq`, `isDigraphEDF_evenCyclotomicBlocks_zmod19`,
      `not_isCEDF_evenCyclotomicBlocks_zmod19`.
    - Computational examples in `ZMod 13` and `ZMod 11` (lines 647–652):
      `zmod13CycleExampleBlocks`, `isDigraphEDF_zmod13CycleExampleBlocks`,
      `not_isCEDF_zmod13CycleExampleBlocks`,
      `not_isDigraphEDF_zmod13CycleExampleBlocks_of_isOrientationOf`,
      `zmod11CycleExampleBlocks`, `isDigraphEDF_zmod11CycleExampleBlocks`,
      `not_isCEDF_zmod11CycleExampleBlocks`.

## Formalization Notes

None in Section 4 or Section 5.2.
-/

@[expose] public section

namespace Papers.arxiv_2504_20959

open Finset

/-! ### 1. Primitive Elements and Cyclotomic Classes in Finite Fields -/

section CyclotomicClasses

/-- A unit `α : Fˣ` of a finite field `F` is a primitive element if its multiplicative order
equals `|F| - 1` (so `α` generates `Fˣ`). -/
def IsPrimitiveElement {F : Type*} [Field F] [Fintype F] (α : Fˣ) : Prop :=
  orderOf α = Fintype.card F - 1

/-- Propositional unfolding of `IsPrimitiveElement`. -/
lemma isPrimitiveElement_def {F : Type*} [Field F] [Fintype F] (α : Fˣ) :
    IsPrimitiveElement α = (orderOf α = Fintype.card F - 1) := rfl

/-- Characterization of `IsPrimitiveElement α` via `orderOf α = Fintype.card F - 1`. -/
@[simp, grind =] lemma isPrimitiveElement_iff {F : Type*} [Field F] [Fintype F] {α : Fˣ} :
    IsPrimitiveElement α ↔ orderOf α = Fintype.card F - 1 := Iff.rfl

/-- For a primitive element `α : Fˣ`, `orderOf α = Nat.card Fˣ`. -/
theorem IsPrimitiveElement.orderOf_eq_natCard_units {F : Type*} [Field F] [Fintype F] {α : Fˣ}
    (hα : IsPrimitiveElement α) : orderOf α = Nat.card Fˣ := by
  classical rw [isPrimitiveElement_iff.mp hα, ← Fintype.card_units, Nat.card_eq_fintype_card]

/-- Canonical power bijection `Fin (Fintype.card F - 1) ≃ Fˣ` induced by a primitive element `α`.
-/
noncomputable def IsPrimitiveElement.powEquiv {F : Type*} [Field F] [Fintype F] {α : Fˣ}
    (hα : IsPrimitiveElement α) : Fin (Fintype.card F - 1) ≃ Fˣ := by
  classical
  refine Equiv.ofBijective (fun k : Fin (Fintype.card F - 1) ↦ α ^ k.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro k₁ k₂ heq
    have hmod : k₁.val ≡ k₂.val [MOD orderOf α] := (pow_eq_pow_iff_modEq).mp heq
    rw [isPrimitiveElement_iff.mp hα] at hmod
    exact Fin.ext (hmod.eq_of_lt_of_lt k₁.isLt k₂.isLt)
  · rw [Fintype.card_fin, Fintype.card_units]

@[simp] lemma IsPrimitiveElement.powEquiv_apply {F : Type*} [Field F] [Fintype F] {α : Fˣ}
    (hα : IsPrimitiveElement α) (k : Fin (Fintype.card F - 1)) :
    hα.powEquiv k = α ^ k.val := rfl

/-- Every unit `u : Fˣ` is a power `α ^ k` with `k < Fintype.card F - 1` of a primitive element
`α`. -/
theorem IsPrimitiveElement.exists_pow_eq {F : Type*} [Field F] [Fintype F] {α : Fˣ}
    (hα : IsPrimitiveElement α) (u : Fˣ) : ∃ k < Fintype.card F - 1, α ^ k = u :=
  ⟨(hα.powEquiv.symm u).val, (hα.powEquiv.symm u).isLt, hα.powEquiv.apply_symm_apply u⟩

/-- Every primitive element `α : Fˣ` generates the full multiplicative group `Fˣ`. -/
theorem IsPrimitiveElement.zpowers_eq_top {F : Type*} [Field F] [Fintype F] {α : Fˣ}
    (hα : IsPrimitiveElement α) : Subgroup.zpowers α = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro u
  obtain ⟨k, _, rfl⟩ := hα.exists_pow_eq u
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, zpow_natCast α k⟩

/-- A unit `α : Fˣ` is a primitive element if and only if `Subgroup.zpowers α = ⊤`. -/
theorem isPrimitiveElement_iff_zpowers_eq_top {F : Type*} [Field F] [Fintype F] {α : Fˣ} :
    IsPrimitiveElement α ↔ Subgroup.zpowers α = ⊤ := by
  classical
  refine ⟨IsPrimitiveElement.zpowers_eq_top, fun h ↦ ?_⟩
  rw [isPrimitiveElement_iff, ← Fintype.card_units, ← Nat.card_eq_fintype_card,
    ← Subgroup.card_top (G := Fˣ), ← h, Nat.card_zpowers]

/-- Every finite field `F` admits a primitive element `α : Fˣ`. -/
theorem exists_isPrimitiveElement (F : Type*) [Field F] [Fintype F] :
    ∃ α : Fˣ, IsPrimitiveElement α := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨α, isPrimitiveElement_iff_zpowers_eq_top.mpr (by rw [Subgroup.eq_top_iff']; exact hα)⟩

/-- The `i`-th cyclotomic class `C_i^e = {α^{e * s + i} : 0 ≤ s < f}` of order `e` in `F`. -/
noncomputable def cyclotomicClass {F : Type*} [Field F] (e f : ℕ) (α : Fˣ) (i : ℕ) : Finset F := by
  classical exact (Finset.range f).image fun s : ℕ ↦ ((α ^ (e * s + i) : Fˣ) : F)

/-- Explicit `Finset.image` formula for `cyclotomicClass` when `[DecidableEq F]` is available. -/
lemma cyclotomicClass_def {F : Type*} [Field F] [DecidableEq F] (e f : ℕ) (α : Fˣ) (i : ℕ) :
    cyclotomicClass e f α i =
      (Finset.range f).image fun s : ℕ ↦ ((α ^ (e * s + i) : Fˣ) : F) := by
  rw [cyclotomicClass]; ext x; simp

/-- Membership in `cyclotomicClass e f α i` holds iff `x = α ^ (e * s + i)` for some `s < f`. -/
@[simp, grind =]
theorem mem_cyclotomicClass_iff {F : Type*} [Field F] {e f : ℕ} {α : Fˣ} {i : ℕ} {x : F} :
    x ∈ cyclotomicClass e f α i ↔ ∃ s < f, ((α ^ (e * s + i) : Fˣ) : F) = x := by
  classical simp [cyclotomicClass_def]

/-- The indexed family `(C_0^e, ..., C_{e-1}^e)` of cyclotomic classes of order `e` in `F`. -/
noncomputable def cyclotomicBlocks {F : Type*} [Field F] (e f : ℕ) (α : Fˣ) : Fin e → Finset F :=
  fun i ↦ cyclotomicClass e f α i.val

/-- Definitional unfolding of `cyclotomicBlocks`. -/
lemma cyclotomicBlocks_def {F : Type*} [Field F] (e f : ℕ) (α : Fˣ) :
    cyclotomicBlocks e f α = fun i ↦ cyclotomicClass e f α i.val := rfl

@[simp, grind =] lemma cyclotomicBlocks_apply {F : Type*} [Field F] (e f : ℕ) (α : Fˣ) (i : Fin e) :
    cyclotomicBlocks e f α i = cyclotomicClass e f α i.val := rfl

/-- Zero never belongs to any cyclotomic class `cyclotomicClass e f α i`. -/
theorem zero_notMem_cyclotomicClass {F : Type*} [Field F] (e f : ℕ) (α : Fˣ) (i : ℕ) :
    (0 : F) ∉ cyclotomicClass e f α i := by
  rw [mem_cyclotomicClass_iff]; rintro ⟨_, _, hs⟩; exact Units.ne_zero _ hs

/-- Every element of `cyclotomicClass e f α i` is nonzero. -/
lemma ne_zero_of_mem_cyclotomicClass {F : Type*} [Field F] {e f : ℕ} {α : Fˣ} {i : ℕ} {x : F}
    (hx : x ∈ cyclotomicClass e f α i) : x ≠ 0 := by
  rintro rfl; exact zero_notMem_cyclotomicClass e f α i hx

private lemma pos_and_orderOf_of_card_eq {F : Type*} [Field F] [Fintype F] {e f : ℕ} {α : Fˣ}
    (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) :
    0 < e ∧ 0 < f ∧ orderOf α = e * f := by
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  have hef : 0 < e * f := by omega
  refine ⟨Nat.pos_of_mul_pos_right hef, Nat.pos_of_mul_pos_left hef, ?_⟩
  rw [isPrimitiveElement_iff.mp hα, hq]; omega

/-- Exponent congruence characterization of `cyclotomicClass`: when `|F| = e * f + 1` and `α` is
primitive, `α ^ k ∈ C_i^e` iff `k % e = i % e`. -/
theorem mem_cyclotomicClass_pow_iff {F : Type*} [Field F] [Fintype F] {e f : ℕ} {α : Fˣ}
    (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) (k i : ℕ) :
    ((α ^ k : Fˣ) : F) ∈ cyclotomicClass e f α i ↔ k % e = i % e := by
  obtain ⟨_, hf, hord⟩ := pos_and_orderOf_of_card_eq hq hα
  rw [mem_cyclotomicClass_iff]
  refine ⟨?_, fun hmod ↦ ?_⟩
  · rintro ⟨s, _, hs⟩
    have hm : e * s + i ≡ k [MOD e * f] := hord ▸ (pow_eq_pow_iff_modEq).mp (Units.ext hs)
    have hme : (e * s + i) % e = k % e := hm.of_dvd (dvd_mul_right e f)
    rw [Nat.mul_add_mod] at hme; exact hme.symm
  · let s := (k / e + f - (i / e) % f) % f
    refine ⟨s, Nat.mod_lt _ hf, congrArg Units.val ((pow_eq_pow_iff_modEq).mpr ?_)⟩
    rw [hord]
    have hle : (i / e) % f ≤ k / e + f :=
      le_trans (le_of_lt (Nat.mod_lt _ hf)) (Nat.le_add_left f (k / e))
    have hsf : (s + i / e) % f = (k / e) % f := by
      rw [Nat.add_mod s (i / e) f, show s % f = s from Nat.mod_eq_of_lt (Nat.mod_lt _ hf),
        Nat.mod_add_mod, Nat.sub_add_cancel hle, Nat.add_mod_right]
    have hm_mul : e * (s + i / e) ≡ e * (k / e) [MOD e * f] := by
      change e * (s + i / e) % (e * f) = e * (k / e) % (e * f)
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hsf]
    calc
      e * s + i = e * s + (e * (i / e) + i % e) := by rw [Nat.div_add_mod]
      _ = e * (s + i / e) + i % e := by ring
      _ ≡ e * (k / e) + i % e [MOD e * f] := hm_mul.add_right (i % e)
      _ = e * (k / e) + k % e := by rw [← hmod]
      _ = k := Nat.div_add_mod k e

/-- Periodicity of `cyclotomicClass e f α i` in the index `i` modulo `e`. -/
theorem cyclotomicClass_mod_eq {F : Type*} [Field F] [Fintype F] {e f : ℕ} {α : Fˣ}
    (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) (i : ℕ) :
    cyclotomicClass e f α (i % e) = cyclotomicClass e f α i := by
  ext x; by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨k, _, hk⟩ := hα.exists_pow_eq (Units.mk0 x hx)
    have hxk : ((α ^ k : Fˣ) : F) = x := by simpa using congrArg Units.val hk
    rw [← hxk, mem_cyclotomicClass_pow_iff hq hα, mem_cyclotomicClass_pow_iff hq hα, Nat.mod_mod]

/-- Every cyclotomic class `C_i^e` has cardinality `f`. -/
theorem card_cyclotomicClass {F : Type*} [Field F] [Fintype F] {e f : ℕ} {α : Fˣ}
    (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) (i : ℕ) :
    #(cyclotomicClass e f α i) = f := by
  classical
  obtain ⟨he, _, hord⟩ := pos_and_orderOf_of_card_eq hq hα
  rw [cyclotomicClass_def, Finset.card_image_of_injOn, Finset.card_range]
  intro s₁ hs₁ s₂ hs₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
  have hm : e * s₁ + i ≡ e * s₂ + i [MOD e * f] :=
    hord ▸ (pow_eq_pow_iff_modEq).mp (Units.ext heq)
  have hmod : (e * s₁) % (e * f) = (e * s₂) % (e * f) := Nat.ModEq.add_right_cancel' i hm
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
  have hsf : s₁ % f = s₂ % f := Nat.eq_of_mul_eq_mul_left he hmod
  rwa [Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at hsf

/-- The `e` cyclotomic blocks `C_0^e, ..., C_{e-1}^e` are pairwise disjoint. -/
theorem pairwise_disjoint_cyclotomicBlocks {F : Type*} [Field F] [Fintype F] {e f : ℕ} {α : Fˣ}
    (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) :
    Pairwise fun i j : Fin e ↦ Disjoint (cyclotomicBlocks e f α i) (cyclotomicBlocks e f α j) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij (Fin.ext ?_)
  obtain ⟨k, _, hk⟩ := hα.exists_pow_eq (Units.mk0 x (ne_zero_of_mem_cyclotomicClass hxi))
  have hxk : ((α ^ k : Fˣ) : F) = x := by simpa using congrArg Units.val hk
  rw [cyclotomicBlocks_apply, ← hxk, mem_cyclotomicClass_pow_iff hq hα,
    Nat.mod_eq_of_lt i.isLt] at hxi
  rw [cyclotomicBlocks_apply, ← hxk, mem_cyclotomicClass_pow_iff hq hα,
    Nat.mod_eq_of_lt j.isLt] at hxj
  exact hxi.symm.trans hxj

/-- The disjoint union of all `e` cyclotomic blocks `C_0^e, ..., C_{e-1}^e` is `F \ {0}`. -/
theorem biUnion_cyclotomicBlocks {F : Type*} [Field F] [Fintype F] [DecidableEq F] {e f : ℕ}
    {α : Fˣ} (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) :
    Finset.univ.biUnion (cyclotomicBlocks e f α) = (Finset.univ : Finset F).erase 0 := by
  obtain ⟨he, _, _⟩ := pos_and_orderOf_of_card_eq hq hα
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cyclotomicBlocks_apply,
    Finset.mem_erase]
  refine ⟨fun ⟨_, hi⟩ ↦ ⟨ne_zero_of_mem_cyclotomicClass hi, trivial⟩, fun ⟨hx0, _⟩ ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := hα.exists_pow_eq (Units.mk0 x hx0)
  have hxk : ((α ^ k : Fˣ) : F) = x := by simpa using congrArg Units.val hk
  refine ⟨⟨k % e, Nat.mod_lt k he⟩, ?_⟩
  rw [← hxk, mem_cyclotomicClass_pow_iff hq hα, Nat.mod_eq_of_lt (Nat.mod_lt k he)]

/-- Subgroup characterization of `C_0^e`: when `|F| = e * f + 1` and `α` is primitive, `x ∈ C_0^e`
iff `x ≠ 0` and `x ^ f = 1` (hence `C_0^e` is independent of the choice of primitive element `α`).
-/
theorem mem_cyclotomicClass_zero_iff {F : Type*} [Field F] [Fintype F] {e f : ℕ} {α : Fˣ}
    (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) {x : F} :
    x ∈ cyclotomicClass e f α 0 ↔ x ≠ 0 ∧ x ^ f = 1 := by
  obtain ⟨_, hf, hord⟩ := pos_and_orderOf_of_card_eq hq hα
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨k, _, hk⟩ := hα.exists_pow_eq (Units.mk0 x hx)
    have hxk : ((α ^ k : Fˣ) : F) = x := congrArg Units.val hk
    rw [← hxk, mem_cyclotomicClass_pow_iff hq hα, Nat.zero_mod, and_iff_right (hxk ▸ hx),
      ← Units.val_pow_eq_pow_val, ← pow_mul, Units.val_eq_one, ← orderOf_dvd_iff_pow_eq_one,
      hord, mul_dvd_mul_iff_right hf.ne', Nat.dvd_iff_mod_eq_zero]

/-- Independence of `C_0^e` from the primitive generator `α`. -/
theorem cyclotomicClass_zero_congr {F : Type*} [Field F] [Fintype F] {e f : ℕ} {α β : Fˣ}
    (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) (hβ : IsPrimitiveElement β) :
    cyclotomicClass e f α 0 = cyclotomicClass e f β 0 := by
  ext x; rw [mem_cyclotomicClass_zero_iff hq hα, mem_cyclotomicClass_zero_iff hq hβ]

/-- `1` belongs to `C_0^e`. -/
theorem one_mem_cyclotomicClass_zero {F : Type*} [Field F] [Fintype F] {e f : ℕ} {α : Fˣ}
    (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) :
    (1 : F) ∈ cyclotomicClass e f α 0 :=
  (mem_cyclotomicClass_zero_iff hq hα).mpr ⟨one_ne_zero, one_pow f⟩

/-- `C_0^e` is closed under field multiplication. -/
theorem mul_mem_cyclotomicClass_zero {F : Type*} [Field F] [Fintype F] {e f : ℕ} {α : Fˣ}
    (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) {x y : F}
    (hx : x ∈ cyclotomicClass e f α 0) (hy : y ∈ cyclotomicClass e f α 0) :
    x * y ∈ cyclotomicClass e f α 0 := by
  rw [mem_cyclotomicClass_zero_iff hq hα] at hx hy ⊢
  exact ⟨mul_ne_zero hx.1 hy.1, by rw [mul_pow, hx.2, hy.2, one_mul]⟩

/-- `C_0^e` is closed under multiplicative inversion. -/
theorem inv_mem_cyclotomicClass_zero {F : Type*} [Field F] [Fintype F] {e f : ℕ} {α : Fˣ}
    (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) {x : F}
    (hx : x ∈ cyclotomicClass e f α 0) : x⁻¹ ∈ cyclotomicClass e f α 0 := by
  rw [mem_cyclotomicClass_zero_iff hq hα] at hx ⊢
  exact ⟨inv_ne_zero hx.1, by rw [inv_pow, hx.2, inv_one]⟩

/-- Scaling `C_i^e` on the left by `α ^ k` yields `C_{(i + k) % e}^e`. -/
theorem image_mul_pow_cyclotomicClass {F : Type*} [Field F] [Fintype F] [DecidableEq F] {e f : ℕ}
    {α : Fˣ} (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α) (i k : ℕ) :
    (cyclotomicClass e f α i).image (fun x ↦ ((α ^ k : Fˣ) : F) * x) =
      cyclotomicClass e f α ((i + k) % e) := by
  obtain ⟨_, _, hord⟩ := pos_and_orderOf_of_card_eq hq hα
  ext y; rw [Finset.mem_image]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨m, _, hm⟩ := hα.exists_pow_eq (Units.mk0 x (ne_zero_of_mem_cyclotomicClass hx))
    have hxm : ((α ^ m : Fˣ) : F) = x := congrArg Units.val hm
    rw [← hxm, mem_cyclotomicClass_pow_iff hq hα] at hx
    rw [← hxm, ← Units.val_mul, ← pow_add, mem_cyclotomicClass_pow_iff hq hα, Nat.mod_mod,
      Nat.add_mod k m e, hx, ← Nat.add_mod, add_comm]
  · obtain ⟨m, _, hm⟩ := hα.exists_pow_eq (Units.mk0 y (ne_zero_of_mem_cyclotomicClass hy))
    have hym : ((α ^ m : Fˣ) : F) = y := congrArg Units.val hm
    rw [← hym, mem_cyclotomicClass_pow_iff hq hα, Nat.mod_mod] at hy
    obtain ⟨n, _, hn⟩ := hα.exists_pow_eq ((α ^ k)⁻¹ * α ^ m)
    refine ⟨((α ^ n : Fˣ) : F), (mem_cyclotomicClass_pow_iff hq hα _ _).mpr ?_, ?_⟩
    · have hkn : α ^ (k + n) = α ^ m := by rw [pow_add, hn, mul_inv_cancel_left]
      have hmod_ef : k + n ≡ m [MOD e * f] := hord ▸ (pow_eq_pow_iff_modEq).mp hkn
      have hmod_e : n + k ≡ i + k [MOD e] := by
        change (n + k) % e = (i + k) % e
        rw [add_comm n k, (hmod_ef.of_dvd (dvd_mul_right e f) : (k + n) % e = m % e), hy]
      exact Nat.ModEq.add_right_cancel' k hmod_e
    · rw [← Units.val_mul, ← hym, hn, mul_inv_cancel_left]

/-- Every cyclotomic class `C_i^e` is invariant under left multiplication by any element
`u ∈ C_0^e`. -/
theorem image_mul_of_mem_cyclotomicClass_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e f : ℕ} {α : Fˣ} (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α)
    {u : F} (hu : u ∈ cyclotomicClass e f α 0) (i : ℕ) :
    (cyclotomicClass e f α i).image (u * ·) = cyclotomicClass e f α i := by
  obtain ⟨k, _, hk⟩ := hα.exists_pow_eq (Units.mk0 u (ne_zero_of_mem_cyclotomicClass hu))
  have huk : ((α ^ k : Fˣ) : F) = u := congrArg Units.val hk
  rw [← huk, mem_cyclotomicClass_pow_iff hq hα, Nat.zero_mod] at hu
  have himg := image_mul_pow_cyclotomicClass hq hα i k
  rw [huk, show (i + k) % e = i % e by rw [Nat.add_mod, hu, add_zero, Nat.mod_mod],
    cyclotomicClass_mod_eq hq hα] at himg
  exact himg

end CyclotomicClasses

/-! ### 2. Complete-Graph and Tournament Cyclotomic EDFs -/

section CompleteAndTournamentCyclotomic

private def mulLeftAddEquiv {F : Type*} [Field F] (u : Fˣ) : F ≃+ F where
  toFun x := (u : F) * x
  invFun x := ((u⁻¹ : Fˣ) : F) * x
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' x y := mul_add (u : F) x y

private lemma addDiffCount_image_mul_units {F : Type*} [Field F] [DecidableEq F] (u : Fˣ)
    (A B : Finset F) (g : F) :
    Finset.addDiffCount (A.image ((u : F) * ·)) (B.image ((u : F) * ·)) g =
      Finset.addDiffCount A B (((u⁻¹ : Fˣ) : F) * g) := by
  have hmapA : A.image ((u : F) * ·) = A.map (mulLeftAddEquiv u).toEmbedding := by
    rw [Finset.map_eq_image]; rfl
  have hmapB : B.image ((u : F) * ·) = B.map (mulLeftAddEquiv u).toEmbedding := by
    rw [Finset.map_eq_image]; rfl
  have hg : g = mulLeftAddEquiv u (((u⁻¹ : Fˣ) : F) * g) := by
    change g = (u : F) * (((u⁻¹ : Fˣ) : F) * g)
    rw [← mul_assoc, Units.mul_inv, one_mul]
  rw [hmapA, hmapB]
  conv_lhs => rw [hg]
  exact Finset.addDiffCount_map_addEquiv (mulLeftAddEquiv u) A B _

/-- Master coset-scaling identity for cyclotomic difference counts: for any shift `d : ℕ` and
nonzero `g : F`, `f` times the cyclic sum of `addDiffCount (C_{(i + d) % e}^e) (C_i^e) g` equals
the sum of `addDiffCount (C_d^e) (C_0^e) z` over all nonzero `z ∈ F`. -/
private theorem mul_sum_addDiffCount_cyclotomicBlocks_finShift {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {e f : ℕ} {α : Fˣ} (hq : Fintype.card F = e * f + 1)
    (hα : IsPrimitiveElement α) (d : ℕ) {g : F} (hg : g ≠ 0) :
    f * (∑ i : Fin e,
        Finset.addDiffCount (cyclotomicBlocks e f α (finShift d i)) (cyclotomicBlocks e f α i) g) =
      ∑ z ∈ (Finset.univ : Finset F).erase 0,
        Finset.addDiffCount (cyclotomicClass e f α d) (cyclotomicClass e f α 0) z := by
  obtain ⟨he, _, hord⟩ := pos_and_orderOf_of_card_eq hq hα
  have hterm : ∀ (s : ℕ) (i : Fin e),
      Finset.addDiffCount (cyclotomicBlocks e f α (finShift d i)) (cyclotomicBlocks e f α i) g =
        Finset.addDiffCount (cyclotomicClass e f α d) (cyclotomicClass e f α 0)
          ((((α ^ (e * s + i.val))⁻¹ : Fˣ) : F) * g) := by
    intro s i
    have h0 : (cyclotomicClass e f α 0).image (fun x ↦ ((α ^ (e * s + i.val) : Fˣ) : F) * x) =
        cyclotomicBlocks e f α i := by
      rw [image_mul_pow_cyclotomicClass hq hα 0 (e * s + i.val), zero_add, Nat.mul_add_mod,
        Nat.mod_eq_of_lt i.isLt, cyclotomicBlocks_apply]
    have hd : (cyclotomicClass e f α d).image (fun x ↦ ((α ^ (e * s + i.val) : Fˣ) : F) * x) =
        cyclotomicBlocks e f α (finShift d i) := by
      rw [image_mul_pow_cyclotomicClass hq hα d (e * s + i.val), cyclotomicBlocks_apply,
        val_finShift]
      congr 1
      rw [show d + (e * s + i.val) = e * s + (i.val + d) by ring, Nat.mul_add_mod]
    rw [← h0, ← hd, addDiffCount_image_mul_units (α ^ (e * s + i.val))]
  have hlhs : f * (∑ i : Fin e,
      Finset.addDiffCount (cyclotomicBlocks e f α (finShift d i)) (cyclotomicBlocks e f α i) g) =
      ∑ p ∈ Finset.range f ×ˢ (Finset.univ : Finset (Fin e)),
        Finset.addDiffCount (cyclotomicClass e f α d) (cyclotomicClass e f α 0)
          ((((α ^ (e * p.1 + p.2.val))⁻¹ : Fˣ) : F) * g) := by
    rw [Finset.sum_product]
    simp_rw [← hterm]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hlhs]
  refine Finset.sum_bij (fun p _ ↦ ((((α ^ (e * p.1 + p.2.val))⁻¹ : Fˣ) : F) * g)) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · intro _ _; exact Finset.mem_erase.mpr ⟨mul_ne_zero (Units.ne_zero _) hg, Finset.mem_univ _⟩
  · rintro ⟨s₁, i₁⟩ hp₁ ⟨s₂, i₂⟩ hp₂ heq
    rw [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    dsimp only at heq
    have hpow : α ^ (e * s₁ + i₁.val) = α ^ (e * s₂ + i₂.val) :=
      inv_inj.mp (Units.ext (mul_right_cancel₀ hg heq))
    have hlt₁ : e * s₁ + i₁.val < e * f := calc
      e * s₁ + i₁.val < e * s₁ + e := Nat.add_lt_add_left i₁.isLt _
      _ = e * (s₁ + 1) := by ring
      _ ≤ e * f := Nat.mul_le_mul_left e hp₁.1
    have hlt₂ : e * s₂ + i₂.val < e * f := calc
      e * s₂ + i₂.val < e * s₂ + e := Nat.add_lt_add_left i₂.isLt _
      _ = e * (s₂ + 1) := by ring
      _ ≤ e * f := Nat.mul_le_mul_left e hp₂.1
    have hm : e * s₁ + i₁.val = e * s₂ + i₂.val :=
      (hord ▸ (pow_eq_pow_iff_modEq).mp hpow).eq_of_lt_of_lt hlt₁ hlt₂
    have hi : i₁.val = i₂.val := by
      have hmod := congrArg (· % e) hm
      rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt i₁.isLt, Nat.mul_add_mod,
        Nat.mod_eq_of_lt i₂.isLt] at hmod
    have he_mul : e * s₁ = e * s₂ := Nat.add_right_cancel (hi ▸ hm)
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left he he_mul) (Fin.ext hi)
  · intro z hz
    rw [Finset.mem_erase] at hz
    obtain ⟨m, hm_lt, hm⟩ := hα.exists_pow_eq (Units.mk0 g hg * (Units.mk0 z hz.1)⁻¹)
    rw [hq, Nat.add_sub_cancel] at hm_lt
    have hdiv_lt : m / e < f := (Nat.div_lt_iff_lt_mul he).mpr (mul_comm f e ▸ hm_lt)
    refine ⟨(m / e, ⟨m % e, Nat.mod_lt m he⟩),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hdiv_lt, Finset.mem_univ _⟩, ?_⟩
    dsimp only
    rw [Nat.div_add_mod m e, hm, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mk0,
      Units.val_inv_eq_inv_val, Units.val_mk0, mul_assoc, inv_mul_cancel₀ hg, mul_one]

private lemma addDiffCount_biUnion_biUnion {G : Type*} [AddGroup G] [DecidableEq G] {m : ℕ}
    {A : Fin m → Finset G} (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) (g : G) :
    Finset.addDiffCount (Finset.univ.biUnion A) (Finset.univ.biUnion A) g =
      ∑ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)),
        Finset.addDiffCount (A p.2) (A p.1) g := by
  have hdb : ∀ {j : Fin m} {s : Finset (Fin m)}, j ∉ s → Disjoint (A j) (s.biUnion A) :=
    fun hj ↦ Finset.disjoint_left.mpr fun _ hxj hxs ↦ by
      rcases Finset.mem_biUnion.mp hxs with ⟨k, hk, hxk⟩
      exact Finset.disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hk hj).symm) hxj hxk
  have hleft : ∀ (s : Finset (Fin m)) (B : Finset G),
      addDiffMultiset (s.biUnion A) B = ∑ j ∈ s, addDiffMultiset (A j) B := fun s B ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.biUnion_insert, ← Finset.disjUnion_eq_union _ _ (hdb hj),
        addDiffMultiset_disjUnion_left, Finset.sum_insert hj, ih]
  have hright : ∀ (C : Finset G) (s : Finset (Fin m)),
      addDiffMultiset C (s.biUnion A) = ∑ i ∈ s, addDiffMultiset C (A i) := fun C s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.biUnion_insert, ← Finset.disjUnion_eq_union _ _ (hdb hi),
        addDiffMultiset_disjUnion_right, Finset.sum_insert hi, ih]
  have hmult : addDiffMultiset (Finset.univ.biUnion A) (Finset.univ.biUnion A) =
      ∑ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)),
        addDiffMultiset (A p.2) (A p.1) := by
    rw [hright, Finset.sum_product]; exact Finset.sum_congr rfl fun i _ ↦ hleft Finset.univ (A i)
  have hcnt := congrArg (fun M : Multiset G ↦ M.count g) hmult
  rw [count_addDiffMultiset] at hcnt; rw [hcnt]
  induction ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)))
      using Finset.induction_on with
  | empty => simp
  | insert p s hp ih => simp [Finset.sum_insert hp, ih]

/-- All cyclotomic classes `(C_0^e, ..., C_{e-1}^e)` of order `e` in a finite field `F` of order
`q = e * f + 1` form a `(q, e, f, (e - 1) * f; K_e)`-digraph-defined EDF. -/
theorem isDigraphEDF_cyclotomicBlocks_complete {F : Type*} [Field F] [Fintype F]
    {q e f : ℕ} {α : Fˣ} (hq_card : Fintype.card F = q) (hq : q = e * f + 1)
    (hα : IsPrimitiveElement α) :
    IsDigraphEDF q e f ((e - 1) * f) (completeDigraphFin e) (cyclotomicBlocks e f α) := by
  classical
  have hq' : Fintype.card F = e * f + 1 := hq_card.trans hq
  obtain ⟨he, hf, _⟩ := pos_and_orderOf_of_card_eq hq' hα
  have hdisj := pairwise_disjoint_cyclotomicBlocks hq' hα
  rw [isDigraphEDF_iff_count]
  refine ⟨hq_card, fun i ↦ card_cyclotomicClass hq' hα i.val, hdisj,
    (⊤ : SimpleGraph (Fin e)).isLoopless_toDigraph, fun g hg ↦ ?_⟩
  have hdiag_mul := mul_sum_addDiffCount_cyclotomicBlocks_finShift hq' hα 0 hg
  simp only [finShift_zero] at hdiag_mul
  rw [Finset.sum_addDiffCount_erase_zero, card_cyclotomicClass hq' hα 0] at hdiag_mul
  have hdiag : (∑ i : Fin e,
      Finset.addDiffCount (cyclotomicBlocks e f α i) (cyclotomicBlocks e f α i) g) = f - 1 :=
    Nat.eq_of_mul_eq_mul_left hf hdiag_mul
  have htotal : (∑ p ∈ (Finset.univ : Finset (Fin e)) ×ˢ (Finset.univ : Finset (Fin e)),
      Finset.addDiffCount (cyclotomicBlocks e f α p.2) (cyclotomicBlocks e f α p.1) g) =
      e * f - 1 := by
    rw [← addDiffCount_biUnion_biUnion hdisj g, biUnion_cyclotomicBlocks hq' hα]
    have hcnt := (Finset.isDifferenceSet_iff_addDiffCount.mp
      (Finset.isDifferenceSet_univ_erase (G := F) 0)).2.2 g hg
    rw [hq'] at hcnt; omega
  have hsplit : (Finset.univ : Finset (Fin e)) ×ˢ (Finset.univ : Finset (Fin e)) =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin e × Fin e ↦ p.1 = p.2) ∪
        ((Finset.univ ×ˢ Finset.univ).filter
          fun p : Fin e × Fin e ↦ (completeDigraphFin e).Adj p.1 p.2) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      completeDigraphFin_adj, true_and]
    exact iff_of_true trivial (em (p.1 = p.2))
  have hsplit_disj : Disjoint
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin e × Fin e ↦ p.1 = p.2)
      ((Finset.univ ×ˢ Finset.univ).filter
        fun p : Fin e × Fin e ↦ (completeDigraphFin e).Adj p.1 p.2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hdiag_prod : (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin e × Fin e ↦ p.1 = p.2),
      Finset.addDiffCount (cyclotomicBlocks e f α p.2) (cyclotomicBlocks e f α p.1) g) = f - 1 := by
    rw [← hdiag]
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ (rfl : i₁ = i₂)
      exact Prod.ext rfl ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, rfl⟩
    · rintro ⟨i, j⟩ hp; rw [(Finset.mem_filter.mp hp).2]
  rw [hsplit, Finset.sum_union hsplit_disj, hdiag_prod] at htotal
  have hsub : (e - 1) * f = e * f - f := Nat.sub_one_mul e f
  have hle : f ≤ e * f := Nat.le_mul_of_pos_left f he
  omega

/-- Classical external difference family form of the cyclotomic construction (`1 < e`):
`(C_0^e, ..., C_{e-1}^e)` is a `(q, e, f, (e - 1) * f)`-EDF in `F`. -/
theorem isEDF_cyclotomicBlocks {F : Type*} [Field F] [Fintype F]
    {q e f : ℕ} {α : Fˣ} (hq_card : Fintype.card F = q) (hq : q = e * f + 1)
    (he : 1 < e) (hα : IsPrimitiveElement α) :
    IsEDF q e f ((e - 1) * f) (cyclotomicBlocks e f α) :=
  (isEDF_iff_isDigraphEDF_complete he).mpr
    (isDigraphEDF_cyclotomicBlocks_complete hq_card hq hα)

/-- Canonical `Fact (Nat.Prime 13)` instance scoped to `Papers.arxiv_2504_20959`. -/
scoped instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The primitive element `2` in `(ZMod 13)ˣ`. -/
def primElemZMod13 : (ZMod 13)ˣ := Units.mk0 2 (by decide)

/-- Underlying value of `primElemZMod13` in `ZMod 13`. -/
@[simp] lemma val_primElemZMod13 : (primElemZMod13 : ZMod 13) = 2 := rfl

/-- `primElemZMod13` (`2 ∈ (ZMod 13)ˣ`) is a primitive element of `ZMod 13`. -/
theorem isPrimitiveElement_primElemZMod13 : IsPrimitiveElement primElemZMod13 := by
  rw [isPrimitiveElement_iff, ZMod.card 13, orderOf_eq_iff (by decide : 0 < 12)]; decide

/-- In `ZMod 13`, the cyclotomic classes of order `3` generated by `2` agree with
`gf13Blocks = ![\{1, 5, 8, 12\}, \{2, 3, 10, 11\}, \{4, 6, 7, 9\}]`. -/
theorem cyclotomicBlocks_zmod13_eq_gf13Blocks :
    cyclotomicBlocks 3 4 primElemZMod13 = gf13Blocks := by
  funext i; rw [cyclotomicBlocks_apply, cyclotomicClass_def]; revert i; decide

/-- `(C_0^3, C_1^3, C_2^3)` in `ZMod 13` forms a `(13, 3, 4, 8; K_3)`-EDF. -/
theorem isDigraphEDF_cyclotomicBlocks_zmod13_complete :
    IsDigraphEDF 13 3 4 8 (completeDigraphFin 3) (cyclotomicBlocks 3 4 primElemZMod13) :=
  isDigraphEDF_cyclotomicBlocks_complete (ZMod.card 13) rfl isPrimitiveElement_primElemZMod13

/-- Criterion for `-1 ∈ C_0^e`: in a finite field `F` of order `q = e * f + 1`, if either `e` is
odd, or `e` is even and `q ≡ 1 (mod 2 * e)`, then `-1 ∈ C_0^e`. -/
theorem neg_one_mem_cyclotomicClass_zero {F : Type*} [Field F] [Fintype F]
    {q e f : ℕ} {α : Fˣ} (hq_card : Fintype.card F = q) (hq : q = e * f + 1)
    (hα : IsPrimitiveElement α) (hparity : Odd e ∨ (Even e ∧ q % (2 * e) = 1)) :
    (-1 : F) ∈ cyclotomicClass e f α 0 := by
  have hq' : Fintype.card F = e * f + 1 := hq_card.trans hq
  obtain ⟨he, _, _⟩ := pos_and_orderOf_of_card_eq hq' hα
  rw [mem_cyclotomicClass_zero_iff hq' hα]
  refine ⟨neg_ne_zero.mpr one_ne_zero, ?_⟩
  by_cases hchar : ringChar F = 2
  · have htwo : ((2 : ℕ) : F) = 0 :=
      (CharP.cast_eq_zero_iff F (ringChar F) 2).mpr (hchar ▸ dvd_rfl)
    have hneg : (-1 : F) = 1 :=
      neg_eq_of_add_eq_zero_left (by simpa [one_add_one_eq_two] using htwo)
    rw [hneg, one_pow]
  · have hodd_q : Odd q := Nat.not_even_iff_odd.mp
      (hq_card ▸ fun h ↦ hchar (FiniteField.even_card_iff_char_two.mpr (Nat.even_iff.mp h)))
    have hf_even : Even f := by
      by_contra hf_not_even
      obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.mp hf_not_even
      rcases hparity with ⟨m, rfl⟩ | ⟨⟨m, rfl⟩, hmod⟩
      · obtain ⟨k, hk⟩ := hodd_q
        have hq_even : q = 2 * (2 * m * n + m + n + 1) := by rw [hq]; ring
        omega
      · have hlt : (m + m) + 1 < 2 * (m + m) := by omega
        have hrem : q % (2 * (m + m)) = (m + m) + 1 := by
          rw [hq, show (m + m) * (2 * n + 1) + 1 = ((m + m) + 1) + n * (2 * (m + m)) by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        omega
    exact hf_even.neg_one_pow

/-- When `-1 ∈ C_0^e`, every cyclotomic class `C_i^e` is closed under additive negation. -/
theorem isNegClosed_cyclotomicClass_of_neg_one_mem {F : Type*} [Field F] [Fintype F]
    {e f : ℕ} {α : Fˣ} (hq : Fintype.card F = e * f + 1) (hα : IsPrimitiveElement α)
    (hneg : (-1 : F) ∈ cyclotomicClass e f α 0) (i : ℕ) :
    (cyclotomicClass e f α i).IsNegClosed := by
  classical
  rw [Finset.isNegClosed_iff]; intro x hx
  rw [← image_mul_of_mem_cyclotomicClass_zero hq hα hneg i, Finset.mem_image]
  exact ⟨x, hx, neg_one_mul x⟩

/-- Any two negation-closed finite subsets `A, B` of an additive commutative group satisfy
`addDiffMultiset A B = addDiffMultiset B A`. -/
theorem addDiffMultiset_comm_of_isNegClosed {G : Type*} [AddCommGroup G] {A B : Finset G}
    (hA : A.IsNegClosed) (hB : B.IsNegClosed) :
    addDiffMultiset A B = addDiffMultiset B A := by
  have hmap : ∀ {S : Finset G}, S.IsNegClosed → S.map (AddEquiv.neg G).toEmbedding = S := by
    intro S hS; ext x; simp only [Finset.mem_map_equiv]
    exact ⟨fun hx ↦ neg_neg x ▸ hS hx, fun hx ↦ hS hx⟩
  calc
    addDiffMultiset A B = (addDiffMultiset B A).map (AddEquiv.neg G) :=
      (addDiffMultiset_map_neg B A).symm
    _ = addDiffMultiset (B.map (AddEquiv.neg G).toEmbedding)
          (A.map (AddEquiv.neg G).toEmbedding) :=
        (addDiffMultiset_map_addEquiv (AddEquiv.neg G) B A).symm
    _ = addDiffMultiset B A := by rw [hmap hB, hmap hA]

/-- **Tournament cyclotomic EDF construction**: in a finite field `F` of order `q = e * f + 1`
such that either `e` is odd, or `e` is even and `q ≡ 1 (mod 2 * e)`, for every tournament `T` on
`Fin e` (with arbitrary orientation), `(C_0^e, ..., C_{e-1}^e)` forms a
`(q, e, f, (e - 1) * f / 2; T)`-EDF in `F`. -/
theorem isDigraphEDF_cyclotomicBlocks_tournament {F : Type*} [Field F] [Fintype F]
    {q e f : ℕ} {α : Fˣ} (hq_card : Fintype.card F = q) (hq : q = e * f + 1)
    (hα : IsPrimitiveElement α) (hparity : Odd e ∨ (Even e ∧ q % (2 * e) = 1))
    (T : Digraph (Fin e)) (hT : T.IsTournament) :
    IsDigraphEDF q e f ((e - 1) * f / 2) T (cyclotomicBlocks e f α) := by
  have hq' : Fintype.card F = e * f + 1 := hq_card.trans hq
  have hq_gt : 1 < q := hq_card ▸ Fintype.one_lt_card
  have hneg := neg_one_mem_cyclotomicClass_zero hq_card hq hα hparity
  have htop : (⊤ : SimpleGraph (Fin e)).toDigraph = completeDigraphFin e := by ext i j; simp
  have hK : IsDigraphEDF q e f ((e - 1) * f) (⊤ : SimpleGraph (Fin e)).toDigraph
      (cyclotomicBlocks e f α) :=
    htop.symm ▸ isDigraphEDF_cyclotomicBlocks_complete hq_card hq hα
  exact (hK.even_and_orientation_of_addDiffMultiset_comm hq_gt hT.isOrientationOf_top
    (fun i j _ ↦ addDiffMultiset_comm_of_isNegClosed
      (isNegClosed_cyclotomicClass_of_neg_one_mem hq' hα hneg i.val)
      (isNegClosed_cyclotomicClass_of_neg_one_mem hq' hα hneg j.val))).2

/-- In `ZMod 13`, `(C_0^3, C_1^3, C_2^3)` forms a `(13, 3, 4, 4; T)`-EDF for every tournament `T`
on `Fin 3`. -/
theorem isDigraphEDF_cyclotomicBlocks_zmod13_tournament (T : Digraph (Fin 3))
    (hT : T.IsTournament) :
    IsDigraphEDF 13 3 4 4 T (cyclotomicBlocks 3 4 primElemZMod13) :=
  isDigraphEDF_cyclotomicBlocks_tournament (ZMod.card 13) rfl isPrimitiveElement_primElemZMod13
    (Or.inl ⟨1, rfl⟩) T hT

end CompleteAndTournamentCyclotomic

/-! ### 3. Cyclotomic CEDFs and Undirected-Cycle EDFs That Are Not CEDFs -/

section CycleCyclotomic

/-- Counting identity for an `(n, m, l, lam)`-`c`-CEDF: `m * (l * l) = lam * (n - 1)`. -/
@[to_additive] theorem IsMulCEDF.counting_eq {G : Type*} [Group G] [Fintype G] {n m l lam c : ℕ}
    {A : Fin m → Finset G} (h : IsMulCEDF n m l lam c A) : m * (l * l) = lam * (n - 1) := by
  rcases h with ⟨_, _, _, hn, hl, _, hsum⟩
  have hcard := congrArg Multiset.card hsum
  have hlhs : Multiset.card (∑ i : Fin m, mulDiffMultiset (A (finShift c i)) (A i)) =
      m * (l * l) := by
    have hmap : ∀ s : Finset (Fin m),
        Multiset.card (∑ i ∈ s, mulDiffMultiset (A (finShift c i)) (A i)) =
          ∑ i ∈ s, Multiset.card (mulDiffMultiset (A (finShift c i)) (A i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [Finset.sum_insert hi, ih]
    rw [hmap Finset.univ]; simp_rw [card_mulDiffMultiset, hl]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rwa [hlhs, Multiset.card_nsmul, card_nonIdentityMultiset, hn] at hcard

private lemma sum_filter_orientedCycleFin {m : ℕ} {β : Type*} [AddCommMonoid β]
    (F : Fin m × Fin m → β) :
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin m × Fin m ↦ (orientedCycleFin m).Adj p.1 p.2), F p) =
      ∑ i : Fin m, F (i, finShift 1 i) := by
  refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ (rfl : i₁ = i₂)
    rw [Finset.mem_filter, orientedCycleFin_adj] at hp₁ hp₂
    exact Prod.ext rfl (Fin.ext (hp₁.2.symm.trans hp₂.2))
  · intro i _; exact ⟨(i, finShift 1 i), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        (orientedCycleFin_adj i (finShift 1 i)).mpr rfl⟩, rfl⟩
  · rintro ⟨i, j⟩ hp; rw [Finset.mem_filter, orientedCycleFin_adj] at hp
    rw [show j = finShift 1 i from Fin.ext hp.2.symm]

/-- **Cyclotomic CEDF theorem**: for `1 < e` in a finite field `F` of order `q = e * f + 1`, the
sequence `(C_0^e, C_1^e, ..., C_{e-1}^e)` of cyclotomic classes of order `e` forms a
`(q, e, f, f)`-`1`-CEDF in `F`. -/
theorem isCEDF_cyclotomicBlocks {F : Type*} [Field F] [Fintype F]
    {q e f : ℕ} {α : Fˣ} (hq_card : Fintype.card F = q) (hq : q = e * f + 1)
    (he : 1 < e) (hα : IsPrimitiveElement α) :
    IsCEDF q e f f 1 (cyclotomicBlocks e f α) := by
  classical
  have hq' : Fintype.card F = e * f + 1 := hq_card.trans hq
  obtain ⟨_, hf, _⟩ := pos_and_orderOf_of_card_eq hq' hα
  have hdisj := pairwise_disjoint_cyclotomicBlocks hq' hα
  rw [isCEDF_one_iff_isDigraphEDF_orientedCycle he, isDigraphEDF_iff_count]
  refine ⟨hq_card, fun i ↦ card_cyclotomicClass hq' hα i.val, hdisj,
    isLoopless_orientedCycleFin (by omega), fun g hg ↦ ?_⟩
  rw [sum_filter_orientedCycleFin]
  have hmul := mul_sum_addDiffCount_cyclotomicBlocks_finShift hq' hα 1 hg
  have hd10 : Disjoint (cyclotomicClass e f α 1) (cyclotomicClass e f α 0) :=
    hdisj (fun h : (⟨1, he⟩ : Fin e) = ⟨0, by omega⟩ ↦ by simpa using congrArg Fin.val h)
  have htot := Finset.sum_addDiffCount (cyclotomicClass e f α 1) (cyclotomicClass e f α 0)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
    Finset.addDiffCount_zero_eq_zero_of_disjoint hd10, zero_add,
    card_cyclotomicClass hq' hα 1, card_cyclotomicClass hq' hα 0] at htot
  rw [htot] at hmul
  exact Nat.eq_of_mul_eq_mul_left hf hmul

/-- For `3 ≤ e`, `(C_0^e, ..., C_{e-1}^e)` forms a `(q, e, f, 2 * f; C_e)`-EDF on the undirected
cycle `cycleDigraphFin e`. -/
theorem isDigraphEDF_cyclotomicBlocks_cycle {F : Type*} [Field F] [Fintype F]
    {q e f : ℕ} {α : Fˣ} (hq_card : Fintype.card F = q) (hq : q = e * f + 1)
    (he : 3 ≤ e) (hα : IsPrimitiveElement α) :
    IsDigraphEDF q e f (2 * f) (cycleDigraphFin e) (cyclotomicBlocks e f α) := by
  have horient := (isCEDF_one_iff_isDigraphEDF_orientedCycle (by omega : 1 < e)).mp
    (isCEDF_cyclotomicBlocks hq_card hq (by omega) hα)
  have hcyc : (SimpleGraph.cycleGraph e).toDigraph = cycleDigraphFin e := by ext i j; simp
  exact hcyc ▸ horient.toDigraph_of_isOrientationOf (isOrientationOf_orientedCycleFin he)

/-- The sequence `(C_0^{2a}, C_2^{2a}, ..., C_{2(a-1)}^{2a})` of even-indexed cyclotomic classes
of order `2 * a` and block size `b` in `F`. -/
noncomputable def evenCyclotomicBlocks {F : Type*} [Field F] (a b : ℕ) (α : Fˣ) :
    Fin a → Finset F :=
  fun i ↦ cyclotomicClass (2 * a) b α (2 * i.val)

/-- Definitional unfolding of `evenCyclotomicBlocks`. -/
lemma evenCyclotomicBlocks_def {F : Type*} [Field F] (a b : ℕ) (α : Fˣ) :
    evenCyclotomicBlocks a b α = fun i ↦ cyclotomicClass (2 * a) b α (2 * i.val) := rfl

@[simp, grind =]
lemma evenCyclotomicBlocks_apply {F : Type*} [Field F] (a b : ℕ) (α : Fˣ) (i : Fin a) :
    evenCyclotomicBlocks a b α i = cyclotomicClass (2 * a) b α (2 * i.val) := rfl

/-- In a finite field of odd order `|F| = 2 * m + 1`, `C_0^2` coincides with the quadratic
residues `FiniteField.quadraticResidues F`. -/
theorem cyclotomicClass_two_zero_eq_quadraticResidues {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} {α : Fˣ} (hq : Fintype.card F = 2 * m + 1)
    (hα : IsPrimitiveElement α) :
    cyclotomicClass 2 m α 0 = FiniteField.quadraticResidues F := by
  obtain ⟨_, _, hord⟩ := pos_and_orderOf_of_card_eq hq hα
  ext x; by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨k, _, hk⟩ := hα.exists_pow_eq (Units.mk0 x hx)
    have hxk : ((α ^ k : Fˣ) : F) = x := by simpa using congrArg Units.val hk
    rw [← hxk, mem_cyclotomicClass_pow_iff hq hα, Nat.zero_mod,
      FiniteField.mem_quadraticResidues_iff, and_iff_right (hxk ▸ hx)]
    refine ⟨fun hk2 ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hk_eq : k = 2 * (k / 2) := by omega
      exact ⟨((α ^ (k / 2) : Fˣ) : F), by rw [← Units.val_mul, ← pow_add, ← two_mul, ← hk_eq]⟩
    · have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hy; exact (hxk ▸ hx) hy
      obtain ⟨r, _, hr⟩ := hα.exists_pow_eq (Units.mk0 y hy0)
      have hyr : ((α ^ r : Fˣ) : F) = y := by simpa using congrArg Units.val hr
      have hpow : α ^ k = α ^ (2 * r) :=
        Units.ext (by rw [hy, ← hyr, ← Units.val_mul, ← pow_add, two_mul])
      have hmod2 : k % 2 = (2 * r) % 2 :=
        ((hord ▸ (pow_eq_pow_iff_modEq).mp hpow).of_dvd (dvd_mul_right 2 m))
      simpa using hmod2

private lemma mul_count_orientedCycle_evenCyclotomicBlocks {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {a b : ℕ} {α : Fˣ} (hq : Fintype.card F = 2 * a * b + 1)
    (ha : 1 < a) (hα : IsPrimitiveElement α) {h : F} (hh : h ≠ 0) :
    b * (addDigraphDiffMultiset (orientedCycleFin a) (evenCyclotomicBlocks a b α)).count h =
      ∑ z ∈ (FiniteField.quadraticResidues F).image (· * h),
        Finset.addDiffCount (cyclotomicClass (2 * a) b α 2) (cyclotomicClass (2 * a) b α 0) z := by
  have hq_2a : Fintype.card F = (2 * a) * b + 1 := hq
  have hq_2 : Fintype.card F = 2 * (a * b) + 1 := by rw [hq]; ring
  obtain ⟨_, _, hord⟩ := pos_and_orderOf_of_card_eq hq_2a hα
  have ha_pos : 0 < a := by omega
  have hterm : ∀ (s : ℕ) (i : Fin a),
      Finset.addDiffCount (evenCyclotomicBlocks a b α (finShift 1 i))
        (evenCyclotomicBlocks a b α i) h =
      Finset.addDiffCount (cyclotomicClass (2 * a) b α 2) (cyclotomicClass (2 * a) b α 0)
        ((((α ^ (2 * (a * s + i.val)))⁻¹ : Fˣ) : F) * h) := fun s i ↦ by
    have h0 : (cyclotomicClass (2 * a) b α 0).image
        (fun x ↦ ((α ^ (2 * (a * s + i.val)) : Fˣ) : F) * x) =
        evenCyclotomicBlocks a b α i := by
      rw [image_mul_pow_cyclotomicClass hq_2a hα 0 (2 * (a * s + i.val)), zero_add,
        show 2 * (a * s + i.val) = (2 * a) * s + 2 * i.val by ring, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : 2 * i.val < 2 * a), evenCyclotomicBlocks_apply]
    have h2 : (cyclotomicClass (2 * a) b α 2).image
        (fun x ↦ ((α ^ (2 * (a * s + i.val)) : Fˣ) : F) * x) =
        evenCyclotomicBlocks a b α (finShift 1 i) := by
      rw [image_mul_pow_cyclotomicClass hq_2a hα 2 (2 * (a * s + i.val)),
        evenCyclotomicBlocks_apply, val_finShift]
      congr 1
      rw [show 2 + 2 * (a * s + i.val) = (2 * a) * s + 2 * (i.val + 1) by ring,
        Nat.mul_add_mod, Nat.mul_mod_mul_left]
    rw [← h0, ← h2, addDiffCount_image_mul_units (α ^ (2 * (a * s + i.val)))]
  rw [count_addDigraphDiffMultiset, sum_filter_orientedCycleFin]
  have hlhs : b * (∑ i : Fin a,
      Finset.addDiffCount (evenCyclotomicBlocks a b α (finShift 1 i))
        (evenCyclotomicBlocks a b α i) h) =
      ∑ p ∈ Finset.range b ×ˢ (Finset.univ : Finset (Fin a)),
        Finset.addDiffCount (cyclotomicClass (2 * a) b α 2) (cyclotomicClass (2 * a) b α 0)
          ((((α ^ (2 * (a * p.1 + p.2.val)))⁻¹ : Fˣ) : F) * h) := by
    rw [Finset.sum_product]; simp_rw [← hterm]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hlhs]
  refine Finset.sum_bij (fun p _ ↦ ((((α ^ (2 * (a * p.1 + p.2.val)))⁻¹ : Fˣ) : F) * h))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨s, i⟩ _
    refine Finset.mem_image.mpr ⟨(((α ^ (2 * (a * s + i.val)))⁻¹ : Fˣ) : F), ?_, rfl⟩
    rw [← cyclotomicClass_two_zero_eq_quadraticResidues hq_2 hα, Units.val_inv_eq_inv_val]
    exact inv_mem_cyclotomicClass_zero hq_2 hα
      ((mem_cyclotomicClass_pow_iff hq_2 hα _ _).mpr (Nat.mul_mod_right 2 _))
  · rintro ⟨s₁, i₁⟩ hp₁ ⟨s₂, i₂⟩ hp₂ heq
    rw [Finset.mem_product, Finset.mem_range] at hp₁ hp₂; dsimp only at heq
    have hpow : α ^ (2 * (a * s₁ + i₁.val)) = α ^ (2 * (a * s₂ + i₂.val)) :=
      inv_inj.mp (Units.ext (mul_right_cancel₀ hh heq))
    have hlt₁ : 2 * (a * s₁ + i₁.val) < 2 * a * b := by
      have : a * s₁ + i₁.val < a * b := lt_of_lt_of_le
        (by rw [show a * (s₁ + 1) = a * s₁ + a by ring]; exact Nat.add_lt_add_left i₁.isLt _)
        (Nat.mul_le_mul_left a hp₁.1)
      rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left this (by decide : 0 < 2)
    have hlt₂ : 2 * (a * s₂ + i₂.val) < 2 * a * b := by
      have : a * s₂ + i₂.val < a * b := lt_of_lt_of_le
        (by rw [show a * (s₂ + 1) = a * s₂ + a by ring]; exact Nat.add_lt_add_left i₂.isLt _)
        (Nat.mul_le_mul_left a hp₂.1)
      rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left this (by decide : 0 < 2)
    have hm2 : 2 * (a * s₁ + i₁.val) = 2 * (a * s₂ + i₂.val) :=
      (hord ▸ (pow_eq_pow_iff_modEq).mp hpow).eq_of_lt_of_lt hlt₁ hlt₂
    have hm : a * s₁ + i₁.val = a * s₂ + i₂.val :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hm2
    have hi : i₁.val = i₂.val := by
      have hmod := congrArg (· % a) hm
      rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt i₁.isLt, Nat.mul_add_mod,
        Nat.mod_eq_of_lt i₂.isLt] at hmod
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left ha_pos (Nat.add_right_cancel (hi ▸ hm))) (Fin.ext hi)
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
    rw [← cyclotomicClass_two_zero_eq_quadraticResidues hq_2 hα] at hr
    obtain ⟨m, hm_lt, hm⟩ := mem_cyclotomicClass_iff.mp (inv_mem_cyclotomicClass_zero hq_2 hα hr)
    rw [add_zero] at hm
    have hdiv_lt : m / a < b := (Nat.div_lt_iff_lt_mul ha_pos).mpr (mul_comm b a ▸ hm_lt)
    refine ⟨(m / a, ⟨m % a, Nat.mod_lt m ha_pos⟩),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hdiv_lt, Finset.mem_univ _⟩, ?_⟩
    dsimp only; rw [Nat.div_add_mod m a, Units.val_inv_eq_inv_val, hm, inv_inv]

/-- When `|F| = q = 2 * a * b + 1` with `1 < a`, `a` odd, and `b` odd, the even cyclotomic blocks
`(C_0^{2a}, C_2^{2a}, ..., C_{2(a-1)}^{2a})` form a `(q, a, b, b; C_a)`-EDF on the undirected
cycle `cycleDigraphFin a`. -/
theorem isDigraphEDF_evenCyclotomicBlocks_cycle {F : Type*} [Field F] [Fintype F]
    {q a b : ℕ} {α : Fˣ} (hq_card : Fintype.card F = q) (hq : q = 2 * a * b + 1)
    (ha : 1 < a) (ha_odd : Odd a) (hb_odd : Odd b) (hα : IsPrimitiveElement α) :
    IsDigraphEDF q a b b (cycleDigraphFin a) (evenCyclotomicBlocks a b α) := by
  classical
  have hq_2a : Fintype.card F = (2 * a) * b + 1 := hq_card.trans hq
  have ha3 : 3 ≤ a := by obtain ⟨k, rfl⟩ := ha_odd; omega
  have hmod4 : Fintype.card F % 4 = 3 := by
    obtain ⟨ka, rfl⟩ := ha_odd; obtain ⟨kb, rfl⟩ := hb_odd
    rw [hq_card, hq,
      show 2 * (2 * ka + 1) * (2 * kb + 1) + 1 = 3 + (2 * ka * kb + ka + kb) * 4 by ring,
      Nat.add_mul_mod_self_right]
  have hdisj : Pairwise fun i j : Fin a ↦
      Disjoint (evenCyclotomicBlocks a b α i) (evenCyclotomicBlocks a b α j) := fun i j hij ↦
    pairwise_disjoint_cyclotomicBlocks hq_2a hα (fun h : (⟨2 * i.val, by omega⟩ : Fin (2 * a)) =
      ⟨2 * j.val, by omega⟩ ↦ hij (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)))
  obtain ⟨hinf, hsup⟩ := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp
    (isOrientationOf_orientedCycleFin ha3)
  have hcyc : cycleDigraphFin a = orientedCycleFin a ⊔ (orientedCycleFin a).reverse := by
    rw [hsup]; ext i j; simp
  rw [isDigraphEDF_iff_count]
  refine ⟨hq_card, fun i ↦ card_cyclotomicClass hq_2a hα (2 * i.val), hdisj,
    (SimpleGraph.cycleGraph a).isLoopless_toDigraph, fun g hg ↦ ?_⟩
  rw [← count_addDigraphDiffMultiset, hcyc, addDigraphDiffMultiset_sup_of_inf_eq_bot hinf,
    ← addDigraphDiffMultiset_map_neg, Multiset.count_add]
  let M := addDigraphDiffMultiset (orientedCycleFin a) (evenCyclotomicBlocks a b α)
  have hrev_cnt : (M.map (- ·)).count g = M.count (-g) := by
    conv_lhs => rw [← neg_neg g]
    exact Multiset.count_map_eq_count' (- ·) _ neg_injective (-g)
  rw [hrev_cnt]
  have hcnt_pos := mul_count_orientedCycle_evenCyclotomicBlocks hq_2a ha hα hg
  have hcnt_neg := mul_count_orientedCycle_evenCyclotomicBlocks hq_2a ha hα (neg_ne_zero.mpr hg)
  have hdisj_qr : Disjoint ((FiniteField.quadraticResidues F).image (· * g))
      ((FiniteField.quadraticResidues F).image (· * (-g))) := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rcases Finset.mem_image.mp hz1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨u₂, hu₂, heq⟩
    have hu_eq : u₁ = -u₂ := mul_right_cancel₀ hg (by simpa [mul_neg, neg_mul] using heq.symm)
    exact Finset.disjoint_left.mp FiniteField.disjoint_quadraticResidues_quadraticNonResidues hu₂
      ((FiniteField.mem_quadraticResidues_neg_iff_mem_quadraticNonResidues hmod4 u₂).mp
        (hu_eq ▸ hu₁))
  have hunion_qr : (FiniteField.quadraticResidues F).image (· * g) ∪
      (FiniteField.quadraticResidues F).image (· * (-g)) =
      (Finset.univ : Finset F).erase 0 := by
    ext z; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact mul_ne_zero (FiniteField.mem_quadraticResidues_iff.mp hu).1 hg
      · exact mul_ne_zero (FiniteField.mem_quadraticResidues_iff.mp hu).1 (neg_ne_zero.mpr hg)
    · have hzg : z * g⁻¹ ∈ (Finset.univ : Finset F).erase 0 :=
        Finset.mem_erase.mpr ⟨mul_ne_zero hz (inv_ne_zero hg), Finset.mem_univ _⟩
      rw [← FiniteField.union_quadraticResidues_quadraticNonResidues, Finset.mem_union] at hzg
      rcases hzg with hqr | hnr
      · exact .inl ⟨z * g⁻¹, hqr, inv_mul_cancel_right₀ hg z⟩
      · exact .inr ⟨-(z * g⁻¹),
          (FiniteField.mem_quadraticResidues_neg_iff_mem_quadraticNonResidues hmod4 _).mpr hnr,
          by rw [neg_mul_neg, inv_mul_cancel_right₀ hg z]⟩
  have hd20 : Disjoint (cyclotomicClass (2 * a) b α 2) (cyclotomicClass (2 * a) b α 0) :=
    pairwise_disjoint_cyclotomicBlocks hq_2a hα
      (fun h : (⟨2, by omega⟩ : Fin (2 * a)) = ⟨0, by omega⟩ ↦ by simpa using congrArg Fin.val h)
  have htot := Finset.sum_addDiffCount (cyclotomicClass (2 * a) b α 2)
    (cyclotomicClass (2 * a) b α 0)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
    Finset.addDiffCount_zero_eq_zero_of_disjoint hd20, zero_add,
    card_cyclotomicClass hq_2a hα 2, card_cyclotomicClass hq_2a hα 0] at htot
  have hadd : b * (M.count g + M.count (-g)) = b * b := by
    rw [Nat.mul_add, hcnt_pos, hcnt_neg, ← Finset.sum_union hdisj_qr, hunion_qr, htot]
  exact Nat.eq_of_mul_eq_mul_left hb_odd.pos hadd

/-- For odd `b` and `q = 2 * a * b + 1`, no permutation `evenCyclotomicBlocks a b α ∘ σ` of the
even cyclotomic blocks can form a `(q, a, b, lam)`-`c`-CEDF for any `c` and `lam`. -/
theorem not_isCEDF_evenCyclotomicBlocks_comp {F : Type*} [Field F] [Fintype F]
    {q a b : ℕ} (hq : q = 2 * a * b + 1) (hb_odd : Odd b) (α : Fˣ)
    (σ : Equiv.Perm (Fin a)) (c lam : ℕ) :
    ¬ IsCEDF q a b lam c (evenCyclotomicBlocks a b α ∘ σ) := by
  intro hcedf
  have hcnt := hcedf.counting_eq
  have hab_pos : 0 < a * b := Nat.mul_pos (by have := hcedf.1; omega) hb_odd.pos
  rw [hq, Nat.add_sub_cancel] at hcnt
  have hb_eq : b = 2 * lam := Nat.eq_of_mul_eq_mul_right hab_pos
    (by calc b * (a * b) = a * (b * b) := by ring
      _ = lam * (2 * a * b) := hcnt
      _ = (2 * lam) * (a * b) := by ring)
  obtain ⟨k, rfl⟩ := hb_odd; omega

/-- For odd `b` and `q = 2 * a * b + 1`, `evenCyclotomicBlocks a b α` is not a
`(q, a, b, lam)`-`c`-CEDF for any `c` and `lam`. -/
theorem not_isCEDF_evenCyclotomicBlocks {F : Type*} [Field F] [Fintype F]
    {q a b : ℕ} (hq : q = 2 * a * b + 1) (hb_odd : Odd b) (α : Fˣ) (c lam : ℕ) :
    ¬ IsCEDF q a b lam c (evenCyclotomicBlocks a b α) :=
  not_isCEDF_evenCyclotomicBlocks_comp hq hb_odd α (Equiv.refl (Fin a)) c lam

/-- **Even cyclotomic undirected-cycle EDF theorem**: in a finite field `F` of order
`q = 2 * a * b + 1` with `1 < a`, `a` odd, and `b` odd (in particular for `a, b > 1` both odd),
`(C_0^{2a}, C_2^{2a}, ..., C_{2(a-1)}^{2a})` is a `(q, a, b, b; C_a)`-EDF that is not a `c`-CEDF
under any permutation of its blocks or choice of `c, lam`. -/
theorem isDigraphEDF_evenCyclotomicBlocks_cycle_and_not_isCEDF {F : Type*} [Field F] [Fintype F]
    {q a b : ℕ} {α : Fˣ} (hq_card : Fintype.card F = q) (hq : q = 2 * a * b + 1)
    (ha : 1 < a) (ha_odd : Odd a) (hb_odd : Odd b) (hα : IsPrimitiveElement α) :
    IsDigraphEDF q a b b (cycleDigraphFin a) (evenCyclotomicBlocks a b α) ∧
      ∀ (σ : Equiv.Perm (Fin a)) (c lam : ℕ),
        ¬ IsCEDF q a b lam c (evenCyclotomicBlocks a b α ∘ σ) :=
  ⟨isDigraphEDF_evenCyclotomicBlocks_cycle hq_card hq ha ha_odd hb_odd hα,
    not_isCEDF_evenCyclotomicBlocks_comp hq hb_odd α⟩

/-- Canonical `Fact (Nat.Prime 19)` instance scoped to `Papers.arxiv_2504_20959`. -/
scoped instance instFactPrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The primitive element `2` in `(ZMod 19)ˣ`. -/
def primElemZMod19 : (ZMod 19)ˣ := Units.mk0 2 (by decide)

/-- Underlying value of `primElemZMod19` in `ZMod 19`. -/
@[simp] lemma val_primElemZMod19 : (primElemZMod19 : ZMod 19) = 2 := rfl

/-- `primElemZMod19` (`2 ∈ (ZMod 19)ˣ`) is a primitive element of `ZMod 19`. -/
theorem isPrimitiveElement_primElemZMod19 : IsPrimitiveElement primElemZMod19 := by
  rw [isPrimitiveElement_iff, ZMod.card 19, orderOf_eq_iff (by decide : 0 < 18)]; decide

/-- In `ZMod 19`, the even cyclotomic classes `(C_0^6, C_2^6, C_4^6)` generated by `2` equal
`![\{1, 7, 11\}, \{4, 9, 6\}, \{16, 17, 5\}]`. -/
theorem evenCyclotomicBlocks_zmod19_eq :
    evenCyclotomicBlocks 3 3 primElemZMod19 =
      ![({1, 7, 11} : Finset (ZMod 19)), {4, 9, 6}, {16, 17, 5}] := by
  funext i; rw [evenCyclotomicBlocks_apply, cyclotomicClass_def]; revert i; decide

/-- `(C_0^6, C_2^6, C_4^6)` in `ZMod 19` forms a `(19, 3, 3, 3; C_3)`-EDF. -/
theorem isDigraphEDF_evenCyclotomicBlocks_zmod19 :
    IsDigraphEDF 19 3 3 3 (cycleDigraphFin 3) (evenCyclotomicBlocks 3 3 primElemZMod19) :=
  (isDigraphEDF_evenCyclotomicBlocks_cycle_and_not_isCEDF (ZMod.card 19) rfl
    (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩ isPrimitiveElement_primElemZMod19).1

/-- `(C_0^6, C_2^6, C_4^6)` in `ZMod 19` is not a `(19, 3, 3, lam)`-`c`-CEDF for any `c, lam`
under any block permutation `σ`. -/
theorem not_isCEDF_evenCyclotomicBlocks_zmod19 (σ : Equiv.Perm (Fin 3)) (c lam : ℕ) :
    ¬ IsCEDF 19 3 3 lam c (evenCyclotomicBlocks 3 3 primElemZMod19 ∘ σ) :=
  (isDigraphEDF_evenCyclotomicBlocks_cycle_and_not_isCEDF (ZMod.card 19) rfl
    (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩ isPrimitiveElement_primElemZMod19).2 σ c lam

/-- Computational example `(i)` in `ZMod 13`: `(\{0, 6\}, \{1, 2\}, \{9, 12\})`. -/
def zmod13CycleExampleBlocks : Fin 3 → Finset (ZMod 13) := ![{0, 6}, {1, 2}, {9, 12}]

/-- Definitional unfolding of `zmod13CycleExampleBlocks`. -/
lemma zmod13CycleExampleBlocks_def :
    zmod13CycleExampleBlocks = ![({0, 6} : Finset (ZMod 13)), {1, 2}, {9, 12}] := rfl

/-- `zmod13CycleExampleBlocks` is a `(13, 3, 2, 2; C_3)`-EDF in `ZMod 13`. -/
theorem isDigraphEDF_zmod13CycleExampleBlocks :
    IsDigraphEDF 13 3 2 2 (cycleDigraphFin 3) zmod13CycleExampleBlocks := by
  rw [isDigraphEDF_iff_count, ZMod.card 13]
  exact ⟨rfl, by decide, fun i j hij ↦ by revert i j hij; decide,
    (SimpleGraph.cycleGraph 3).isLoopless_toDigraph, fun g hg ↦ by revert g hg; decide⟩

/-- `zmod13CycleExampleBlocks` is not a `(13, 3, 2, 1)`-`1`-CEDF in `ZMod 13`. -/
theorem not_isCEDF_zmod13CycleExampleBlocks :
    ¬ IsCEDF 13 3 2 1 1 zmod13CycleExampleBlocks := by
  rintro ⟨_, _, _, _, _, _, hsum⟩
  exact absurd ((eq_nsmul_nonZeroMultiset_iff.mp hsum).2 1 (by decide)) (by decide)

private def orientCycleThree (b01 b12 b20 : Bool) : Digraph (Fin 3) where
  Adj i j :=
    (i = 0 ∧ j = 1 ∧ b01 = true) ∨ (i = 1 ∧ j = 0 ∧ b01 = false) ∨
      (i = 1 ∧ j = 2 ∧ b12 = true) ∨ (i = 2 ∧ j = 1 ∧ b12 = false) ∨
      (i = 2 ∧ j = 0 ∧ b20 = true) ∨ (i = 0 ∧ j = 2 ∧ b20 = false)

private instance (b01 b12 b20 : Bool) : DecidableRel (orientCycleThree b01 b12 b20).Adj := by
  intro i j; unfold orientCycleThree; dsimp; infer_instance

private lemma not_isDigraphEDF_orientCycleThree (b01 b12 b20 : Bool) :
    ¬ IsDigraphEDF 13 3 2 1 (orientCycleThree b01 b12 b20) zmod13CycleExampleBlocks := by
  intro hEDF
  have hall := (isDigraphEDF_iff_count.mp hEDF).2.2.2.2
  cases b01 <;> cases b12 <;> cases b20
  · exact absurd (hall 12 (by decide)) (by decide)
  · exact absurd (hall 5 (by decide)) (by decide)
  · exact absurd (hall 11 (by decide)) (by decide)
  · exact absurd (hall 11 (by decide)) (by decide)
  · exact absurd (hall 2 (by decide)) (by decide)
  · exact absurd (hall 2 (by decide)) (by decide)
  · exact absurd (hall 8 (by decide)) (by decide)
  · exact absurd (hall 1 (by decide)) (by decide)

/-- `zmod13CycleExampleBlocks` is not a `(13, 3, 2, 1; Hstar)`-EDF for any orientation `Hstar` of
`SimpleGraph.cycleGraph 3`. -/
theorem not_isDigraphEDF_zmod13CycleExampleBlocks_of_isOrientationOf
    (Hstar : Digraph (Fin 3)) (hH : Hstar.IsOrientationOf (SimpleGraph.cycleGraph 3)) :
    ¬ IsDigraphEDF 13 3 2 1 Hstar zmod13CycleExampleBlocks := by
  classical
  have heq : Hstar = orientCycleThree (decide (Hstar.Adj 0 1)) (decide (Hstar.Adj 1 2))
      (decide (Hstar.Adj 2 0)) := by
    have h01 := hH.adj_or_adj_of_adj (by decide : (SimpleGraph.cycleGraph 3).Adj 0 1)
    have h12 := hH.adj_or_adj_of_adj (by decide : (SimpleGraph.cycleGraph 3).Adj 1 2)
    have h20 := hH.adj_or_adj_of_adj (by decide : (SimpleGraph.cycleGraph 3).Adj 2 0)
    have hasym := hH.isOriented; have hloop := hH.isLoopless
    ext i j; fin_cases i <;> fin_cases j <;> simp only [orientCycleThree, Fin.isValue]
    · simp [hloop 0]
    · simp [decide_eq_true_eq]
    · simpa [decide_eq_false_iff_not] using
        (⟨fun hn ↦ h20.resolve_left hn, fun h ↦ hasym h⟩ : ¬ Hstar.Adj 2 0 ↔ Hstar.Adj 0 2).symm
    · simpa [decide_eq_false_iff_not] using
        (⟨fun hn ↦ h01.resolve_left hn, fun h ↦ hasym h⟩ : ¬ Hstar.Adj 0 1 ↔ Hstar.Adj 1 0).symm
    · simp [hloop 1]
    · simp [decide_eq_true_eq]
    · simp [decide_eq_true_eq]
    · simpa [decide_eq_false_iff_not] using
        (⟨fun hn ↦ h12.resolve_left hn, fun h ↦ hasym h⟩ : ¬ Hstar.Adj 1 2 ↔ Hstar.Adj 2 1).symm
    · simp [hloop 2]
  rw [heq]; exact not_isDigraphEDF_orientCycleThree _ _ _

/-- Computational example `(ii)` in `ZMod 11`:
`(\{0, 7\}, \{1, 2\}, \{4, 9\}, \{5, 8\}, \{3, 10\})`. -/
def zmod11CycleExampleBlocks : Fin 5 → Finset (ZMod 11) :=
  ![{0, 7}, {1, 2}, {4, 9}, {5, 8}, {3, 10}]

/-- Definitional unfolding of `zmod11CycleExampleBlocks`. -/
lemma zmod11CycleExampleBlocks_def :
    zmod11CycleExampleBlocks =
      ![({0, 7} : Finset (ZMod 11)), {1, 2}, {4, 9}, {5, 8}, {3, 10}] := rfl

/-- `zmod11CycleExampleBlocks` is an `(11, 5, 2, 4; C_5)`-EDF in `ZMod 11`. -/
theorem isDigraphEDF_zmod11CycleExampleBlocks :
    IsDigraphEDF 11 5 2 4 (cycleDigraphFin 5) zmod11CycleExampleBlocks := by
  rw [isDigraphEDF_iff_count, ZMod.card 11]
  exact ⟨rfl, by decide, fun i j hij ↦ by revert i j hij; decide,
    (SimpleGraph.cycleGraph 5).isLoopless_toDigraph, fun g hg ↦ by revert g hg; decide⟩

/-- `zmod11CycleExampleBlocks` is not an `(11, 5, 2, 2)`-`1`-CEDF in `ZMod 11`. -/
theorem not_isCEDF_zmod11CycleExampleBlocks :
    ¬ IsCEDF 11 5 2 2 1 zmod11CycleExampleBlocks := by
  rintro ⟨_, _, _, _, _, _, hsum⟩
  exact absurd ((eq_nsmul_nonZeroMultiset_iff.mp hsum).2 3 (by decide)) (by decide)

/-- Stronger non-CEDF verification for `zmod11CycleExampleBlocks`: it is not an
`(11, 5, 2, lam)`-`c`-CEDF for any shift `c` and multiplicity `lam`. -/
theorem not_isCEDF_zmod11CycleExampleBlocks_any (c lam : ℕ) :
    ¬ IsCEDF 11 5 2 lam c zmod11CycleExampleBlocks := by
  rintro ⟨_, hc1, hc2, _, _, _, hsum⟩
  have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  have hcnt1 := (eq_nsmul_nonZeroMultiset_iff.mp hsum).2 1 (by decide)
  have hcnt3 := (eq_nsmul_nonZeroMultiset_iff.mp hsum).2 3 (by decide)
  clear hsum; subst hcnt1
  rcases hc_cases with rfl | rfl | rfl | rfl <;> exact absurd hcnt3 (by decide)

end CycleCyclotomic

end Papers.arxiv_2504_20959
