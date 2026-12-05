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

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Nat.ModEq

/-!
# Digraph-Defined External Difference Families: Foundations and Orientation Theorems

This module formalizes the foundational definitions, structural lemmas, standard labelled graph
and digraph families, framework equivalences, concrete examples, and orientation theorems from
Sections 2 and 3 of Huczynska, Jefferson, and McCartney (`arXiv:2504.20959`), in Lean with
standard axioms.

## Main declarations

- Difference multisets, circular intervals, and modular shifts: `mulDiffMultiset`,
  `addDiffMultiset`, `nonIdentityMultiset`, `nonZeroMultiset`, `mulInternalDiffMultiset`,
  `addInternalDiffMultiset`, `addInternalDiffMultiset_eq_map_sub`, `zmodInterval`, `finShift`.
- Classical families and orbit decomposition: `IsMulEDF`, `IsEDF`, `IsMulSEDF`, `IsSEDF`,
  `IsMulCEDF`, `IsCEDF`, `cedf_diffMultiset_eq_gcd_sum`, `IsMulSCEDF`, `IsSCEDF`.
- Digraph-defined EDFs and standard digraphs: `mulDigraphDiffMultiset`, `addDigraphDiffMultiset`,
  `IsMulDigraphEDF`, `IsDigraphEDF`, `completeDigraphFin`, `stdTournamentFin`, `cycleDigraphFin`,
  `orientedCycleFin`, `completeBipartiteSimpleGraph`, `completeBipartiteDigraph`,
  `orientedCompleteBipartiteDigraph`, `disjointUnionPairDigraph`, `disjointCycleUnionDigraph`.
- Framework equivalences and orientation theorems: `isMulEDF_iff_isMulDigraphEDF_complete`,
  `isMulSEDF_iff_forall_isMulDigraphEDF_star`, `isMulCEDF_one_iff_isMulDigraphEDF_orientedCycle`,
  `isMulCEDF_coprime_iff_isMulDigraphEDF_orientedCycle`,
  `isMulCEDF_iff_isMulDigraphEDF_disjointCycleUnion`,
  `IsMulDigraphEDF.toDigraph_of_isOrientationOf`,
  `IsMulDigraphEDF.even_and_orientation_of_mulDiffMultiset_comm`.

## Source correspondence

- `HucJefMcCPaper_revArxiv.tex`:
  - Section 2: `\label{def:EDF}`, `c`-CEDF, `c`-SCEDF, and `ZMod 17` `2`-SCEDF
    (`isSCEDF_zmod17SCEDFBlocks`).
  - Section 3 (`A new viewpoint`): `K_3` arcs (`arcSet_completeDigraphFin_three`), standard
    digraphs, `\label{ex:Z13}` (`gf13Blocks`),
    `\label{main:EDFs}` (all five iff bridges), `ZMod 17` digraph example
    (`isDigraphEDF_zmod17SCEDFBlocks`), and
    `\label{general:ij=ji}`.

## Formalization Notes

None in Sections 2 and 3.
-/

@[expose] public section

namespace Papers.arxiv_2504_20959

open Finset

private lemma multiset_map_sum {ι α β : Type*} (s : Finset ι) (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma multiset_count_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Multiset α) (a : α) : (∑ i ∈ s, f i).count a = ∑ i ∈ s, (f i).count a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-! ### 1. Difference Multisets, Circular Intervals, and Cyclic Index Shifts -/

section DiffMultiset

/-- Multiplicative external difference multiset `{a * b⁻¹ | a ∈ A, b ∈ B}` of `A, B ⊆ G`. -/
@[to_additive /-- Additive external difference multiset `{a - b | a ∈ A, b ∈ B}` of `A, B ⊆ G`. -/]
def mulDiffMultiset {G : Type*} [Group G] (A B : Finset G) : Multiset G :=
  (A.val ×ˢ B.val).map fun p ↦ p.1 * p.2⁻¹

@[to_additive] lemma mulDiffMultiset_def {G : Type*} [Group G] (A B : Finset G) :
    mulDiffMultiset A B = (A.val ×ˢ B.val).map fun p ↦ p.1 * p.2⁻¹ := rfl

/-- The additive difference multiset `addDiffMultiset A B` maps `(a, b) ∈ A ×ˢ B` to `a - b`. -/
lemma addDiffMultiset_eq_map_sub {G : Type*} [AddGroup G] (A B : Finset G) :
    addDiffMultiset A B = (A.val ×ˢ B.val).map fun p ↦ p.1 - p.2 := by
  simp_rw [addDiffMultiset, sub_eq_add_neg]

/-- The multiset of all non-identity elements `G \ {1}` of a finite type `G` with `1`. -/
@[to_additive nonZeroMultiset
/-- The multiset of all nonzero elements `G \ {0}` of a finite type `G` with `0`. -/]
noncomputable def nonIdentityMultiset (G : Type*) [One G] [Fintype G] : Multiset G := by
  classical exact ((Finset.univ : Finset G).erase 1).val

@[to_additive nonZeroMultiset_def]
lemma nonIdentityMultiset_def (G : Type*) [One G] [Fintype G] [DecidableEq G] :
    nonIdentityMultiset G = ((Finset.univ : Finset G).erase 1).val := by
  rw [nonIdentityMultiset]; congr 1; ext x; simp [Finset.mem_erase]

/-- Multiplicative internal difference multiset `{x * y⁻¹ | x ∈ D, y ∈ D, x ≠ y}` of `D ⊆ G`. -/
@[to_additive
/-- Additive internal difference multiset `{x - y | x ∈ D, y ∈ D, x ≠ y}` of `D ⊆ G`. -/]
noncomputable def mulInternalDiffMultiset {G : Type*} [Group G] (D : Finset G) : Multiset G := by
  classical exact ((D ×ˢ D).filter fun p ↦ p.1 ≠ p.2).val.map fun p ↦ p.1 * p.2⁻¹

@[to_additive] lemma mulInternalDiffMultiset_def {G : Type*} [Group G] [DecidableEq G]
    (D : Finset G) : mulInternalDiffMultiset D =
      ((D ×ˢ D).filter fun p ↦ p.1 ≠ p.2).val.map fun p ↦ p.1 * p.2⁻¹ := by
  rw [mulInternalDiffMultiset]; congr 2; ext p; simp [Finset.mem_filter]

lemma addInternalDiffMultiset_eq_map_sub {G : Type*} [AddGroup G] [DecidableEq G] (D : Finset G) :
    addInternalDiffMultiset D =
      ((D ×ˢ D).filter fun p ↦ p.1 ≠ p.2).val.map fun p ↦ p.1 - p.2 := by
  rw [addInternalDiffMultiset_def]; simp_rw [sub_eq_add_neg]

@[to_additive (attr := simp)] lemma mulDiffMultiset_empty_left {G : Type*} [Group G]
    (B : Finset G) : mulDiffMultiset ∅ B = 0 := by simp [mulDiffMultiset]

@[to_additive (attr := simp)] lemma mulDiffMultiset_empty_right {G : Type*} [Group G]
    (A : Finset G) : mulDiffMultiset A ∅ = 0 := by simp [mulDiffMultiset]

@[to_additive (attr := simp)] lemma mulDiffMultiset_singleton {G : Type*} [Group G] (a b : G) :
    mulDiffMultiset {a} {b} = {a * b⁻¹} := by simp [mulDiffMultiset]

@[to_additive] lemma mulDiffMultiset_disjUnion_left {G : Type*} [Group G] (A₁ A₂ B : Finset G)
    (h : Disjoint A₁ A₂) :
    mulDiffMultiset (A₁.disjUnion A₂ h) B = mulDiffMultiset A₁ B + mulDiffMultiset A₂ B := by
  simp [mulDiffMultiset, Finset.disjUnion_val, Multiset.add_product]

@[to_additive] lemma mulDiffMultiset_disjUnion_right {G : Type*} [Group G] (A B₁ B₂ : Finset G)
    (h : Disjoint B₁ B₂) :
    mulDiffMultiset A (B₁.disjUnion B₂ h) = mulDiffMultiset A B₁ + mulDiffMultiset A B₂ := by
  simp [mulDiffMultiset, Finset.disjUnion_val, Multiset.product_add]

@[to_additive (attr := simp)] lemma card_mulDiffMultiset {G : Type*} [Group G] (A B : Finset G) :
    Multiset.card (mulDiffMultiset A B) = #A * #B := by simp [mulDiffMultiset]

@[to_additive (attr := simp) card_nonZeroMultiset]
lemma card_nonIdentityMultiset (G : Type*) [One G] [Fintype G] :
    Multiset.card (nonIdentityMultiset G) = Fintype.card G - 1 := by
  classical
  rw [nonIdentityMultiset_def, Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ 1),
    Finset.card_univ]

@[to_additive (attr := simp)] lemma mem_mulDiffMultiset_iff {G : Type*} [Group G] {A B : Finset G}
    {g : G} : g ∈ mulDiffMultiset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b⁻¹ = g := by
  simp only [mulDiffMultiset, Multiset.mem_map, Multiset.mem_product, Finset.mem_val, Prod.exists]
  tauto

@[to_additive (attr := simp) mem_nonZeroMultiset_iff]
lemma mem_nonIdentityMultiset_iff {G : Type*} [One G] [Fintype G] {g : G} :
    g ∈ nonIdentityMultiset G ↔ g ≠ 1 := by
  classical rw [nonIdentityMultiset_def, Finset.mem_val, Finset.mem_erase]; simp

@[to_additive (attr := simp)] lemma mem_mulInternalDiffMultiset_iff {G : Type*} [Group G]
    {D : Finset G} {g : G} :
    g ∈ mulInternalDiffMultiset D ↔ ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ x * y⁻¹ = g := by
  classical
  simp only [mulInternalDiffMultiset_def, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_product, Prod.exists]
  tauto

/-- Multiplicity in `mulDiffMultiset A B` agrees with `Finset.mulDiffCount A B`. -/
@[to_additive (attr := simp)] theorem count_mulDiffMultiset {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (g : G) : (mulDiffMultiset A B).count g = Finset.mulDiffCount A B g := by
  rw [mulDiffMultiset, Finset.mulDiffCount_def, Finset.card_def, Finset.filter_val,
    Finset.product_val, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

@[to_additive (attr := simp) count_nonZeroMultiset]
theorem count_nonIdentityMultiset (G : Type*) [One G] [Fintype G] [DecidableEq G] (g : G) :
    (nonIdentityMultiset G).count g = if g = 1 then 0 else 1 := by
  split_ifs with hg
  · subst hg; simp [nonIdentityMultiset_def]
  · rw [nonIdentityMultiset_def, Multiset.count_eq_of_nodup (Finset.nodup _)]
    split_ifs with hmem
    · rfl
    · exact absurd (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩) hmem

@[to_additive (attr := simp)] theorem count_mulInternalDiffMultiset {G : Type*} [Group G]
    [DecidableEq G] (D : Finset G) (g : G) :
    (mulInternalDiffMultiset D).count g = if g = 1 then 0 else Finset.mulDiffCount D D g := by
  rw [mulInternalDiffMultiset_def, Multiset.count_map]
  split_ifs with hg
  · subst hg; rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    rintro ⟨x, y⟩ hp; rw [Finset.mem_val, Finset.mem_filter] at hp
    exact fun h1 ↦ hp.2 (mul_inv_eq_one.mp h1.symm)
  · rw [Finset.mulDiffCount_def, Finset.card_def, Finset.filter_val, Finset.filter_val,
      Multiset.filter_filter]
    refine congrArg Multiset.card (Multiset.filter_congr fun ⟨x, y⟩ _ ↦ ?_)
    dsimp only; refine ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, fun hxy ↦ hg ?_⟩⟩
    rw [hxy, mul_inv_cancel] at h; exact h.symm

/-- Decomposition of the self-difference multiset into internal differences and `#A` copies of `1`.
-/
@[to_additive] theorem mulDiffMultiset_self_eq {G : Type*} [Group G] (A : Finset G) :
    mulDiffMultiset A A = mulInternalDiffMultiset A + #A • ({1} : Multiset G) := by
  classical ext g
  simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton,
    count_mulDiffMultiset, count_mulInternalDiffMultiset]
  split_ifs with hg
  · subst hg; simp [Finset.mulDiffCount_self_one]
  · simp

@[to_additive (attr := simp)] lemma card_mulInternalDiffMultiset {G : Type*} [Group G]
    (D : Finset G) : Multiset.card (mulInternalDiffMultiset D) = #D * (#D - 1) := by
  have hcard := congrArg Multiset.card (mulDiffMultiset_self_eq D)
  simp only [card_mulDiffMultiset, Multiset.card_add, Multiset.card_nsmul,
    Multiset.card_singleton, mul_one] at hcard
  have hsub : #D * #D - #D = #D * (#D - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  omega

/-- Mapping `(·⁻¹)` across `mulDiffMultiset A B` swaps `A` and `B`. -/
@[to_additive (attr := simp)]
theorem mulDiffMultiset_map_inv {G : Type*} [Group G] (A B : Finset G) :
    (mulDiffMultiset A B).map (·⁻¹) = mulDiffMultiset B A := by
  classical
  ext g; conv_lhs => rw [← inv_inv g]
  rw [Multiset.count_map_eq_count' (·⁻¹) _ inv_injective, count_mulDiffMultiset,
    count_mulDiffMultiset, Finset.mulDiffCount_inv_comm]

/-- Mapping `(·⁻¹)` preserves `nonIdentityMultiset G` for any finite group `G`. -/
@[to_additive (attr := simp) nonZeroMultiset_map_neg]
theorem nonIdentityMultiset_map_inv (G : Type*) [Group G] [Fintype G] :
    (nonIdentityMultiset G).map (·⁻¹) = nonIdentityMultiset G := by
  classical
  ext g; conv_lhs => rw [← inv_inv g]
  rw [Multiset.count_map_eq_count' (·⁻¹) _ inv_injective, count_nonIdentityMultiset,
    count_nonIdentityMultiset, inv_eq_one]

@[to_additive (attr := simp)]
theorem mulInternalDiffMultiset_map_inv {G : Type*} [Group G] (D : Finset G) :
    (mulInternalDiffMultiset D).map (·⁻¹) = mulInternalDiffMultiset D := by
  classical
  ext g; conv_lhs => rw [← inv_inv g]
  rw [Multiset.count_map_eq_count' (·⁻¹) _ inv_injective, count_mulInternalDiffMultiset,
    count_mulInternalDiffMultiset, inv_eq_one, Finset.mulDiffCount_inv]

/-- Simultaneous right translation preserves `mulDiffMultiset`. -/
@[to_additive]
theorem mulDiffMultiset_image_mul_right {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (x : G) :
    mulDiffMultiset (A.image (· * x)) (B.image (· * x)) = mulDiffMultiset A B := by
  ext g; rw [count_mulDiffMultiset, count_mulDiffMultiset, Finset.mulDiffCount_image_mul_right]

@[to_additive]
theorem mulInternalDiffMultiset_image_mul_right {G : Type*} [Group G] [DecidableEq G]
    (D : Finset G) (x : G) :
    mulInternalDiffMultiset (D.image (· * x)) = mulInternalDiffMultiset D := by
  ext g
  rw [count_mulInternalDiffMultiset, count_mulInternalDiffMultiset,
    Finset.mulDiffCount_image_mul_right]

/-- Left translation of the first argument translates `mulDiffMultiset` on the left. -/
@[to_additive]
theorem mulDiffMultiset_image_mul_left_left {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (x : G) :
    mulDiffMultiset (A.image (x * ·)) B = (mulDiffMultiset A B).map (x * ·) := by
  ext g
  have hcnt : ((mulDiffMultiset A B).map (x * ·)).count g =
      (mulDiffMultiset A B).count (x⁻¹ * g) := by
    conv_lhs => rw [← mul_inv_cancel_left x g]
    exact Multiset.count_map_eq_count' (x * ·) _ (mul_right_injective x) (x⁻¹ * g)
  rw [hcnt, count_mulDiffMultiset, count_mulDiffMultiset, Finset.mulDiffCount_def,
    Finset.mulDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ (x⁻¹ * p.1, p.2)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (mul_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2) ?_
  · rintro ⟨a', b⟩ hp; rw [mem_filter, mem_product] at hp ⊢
    rcases mem_image.mp hp.1.1 with ⟨a, ha, rfl⟩
    exact ⟨⟨by simpa using ha, hp.1.2⟩,
      by dsimp at hp ⊢; rw [inv_mul_cancel_left, ← hp.2, mul_assoc, inv_mul_cancel_left]⟩
  · rintro ⟨a, b⟩ hp; rw [mem_filter, mem_product] at hp
    exact ⟨(x * a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hp.1.1, hp.1.2⟩,
      by dsimp at hp ⊢; rw [mul_assoc, hp.2, mul_inv_cancel_left]⟩, by simp⟩

/-- Left translation of the second argument translates `mulDiffMultiset` on the right by `x⁻¹`. -/
@[to_additive]
theorem mulDiffMultiset_image_mul_left_right {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (x : G) :
    mulDiffMultiset A (B.image (x * ·)) = (mulDiffMultiset A B).map (· * x⁻¹) := by
  rw [← mulDiffMultiset_map_inv (B.image (x * ·)) A, mulDiffMultiset_image_mul_left_left,
    Multiset.map_map]
  have hcomp : ((·⁻¹) ∘ (x * ·) : G → G) = (· * x⁻¹) ∘ (·⁻¹) := by ext y; simp [mul_inv_rev]
  rw [hcomp, ← Multiset.map_map, mulDiffMultiset_map_inv]

/-- Transporting `mulDiffMultiset` along a group isomorphism `e : G ≃* H`. -/
@[to_additive]
theorem mulDiffMultiset_map_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (A B : Finset G) :
    mulDiffMultiset (A.map e.toEmbedding) (B.map e.toEmbedding) =
      (mulDiffMultiset A B).map e := by
  classical
  ext h; conv_rhs => rw [← e.apply_symm_apply h]
  rw [Multiset.count_map_eq_count' e _ e.injective, count_mulDiffMultiset, count_mulDiffMultiset]
  conv_lhs => rw [← e.apply_symm_apply h]
  exact Finset.mulDiffCount_map_mulEquiv e A B (e.symm h)

@[to_additive nonZeroMultiset_map_addEquiv]
theorem nonIdentityMultiset_map_mulEquiv {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃* H) : (nonIdentityMultiset G).map e = nonIdentityMultiset H := by
  classical
  ext h; conv_lhs => rw [← e.apply_symm_apply h]
  rw [Multiset.count_map_eq_count' e _ e.injective, count_nonIdentityMultiset,
    count_nonIdentityMultiset, map_eq_one_iff e.symm e.symm.injective]

@[to_additive]
theorem mulInternalDiffMultiset_map_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (D : Finset G) :
    mulInternalDiffMultiset (D.map e.toEmbedding) = (mulInternalDiffMultiset D).map e := by
  classical
  ext h; conv_rhs => rw [← e.apply_symm_apply h]
  rw [Multiset.count_map_eq_count' e _ e.injective, count_mulInternalDiffMultiset,
    count_mulInternalDiffMultiset, map_eq_one_iff e.symm e.symm.injective]
  split_ifs with hh
  · rfl
  · conv_lhs => rw [← e.apply_symm_apply h]
    exact Finset.mulDiffCount_map_mulEquiv e D D (e.symm h)

/-- Count-based characterization of `M = lam • nonIdentityMultiset G`. -/
@[to_additive eq_nsmul_nonZeroMultiset_iff]
theorem eq_nsmul_nonIdentityMultiset_iff {G : Type*} [One G] [Fintype G] [DecidableEq G]
    {M : Multiset G} {lam : ℕ} :
    M = lam • nonIdentityMultiset G ↔ M.count 1 = 0 ∧ ∀ g : G, g ≠ 1 → M.count g = lam := by
  rw [Multiset.ext]
  refine ⟨fun h ↦ ⟨by simpa [Multiset.count_nsmul] using h 1,
    fun g hg ↦ by simpa [Multiset.count_nsmul, hg] using h g⟩, fun ⟨h1, hne⟩ g ↦ ?_⟩
  rw [Multiset.count_nsmul, count_nonIdentityMultiset]
  split_ifs with hg
  · subst hg; simpa using h1
  · simpa using hne g hg

end DiffMultiset

section IntervalsAndShifts

/-- The circular interval `[a, b] = {a, a + 1, ..., b}` in `ZMod n` (`n > 0`). -/
def zmodInterval {n : ℕ} (a b : ZMod n) : Finset (ZMod n) :=
  (Finset.Icc 0 (b - a).val).image fun t : ℕ ↦ a + (t : ZMod n)

lemma zmodInterval_def {n : ℕ} (a b : ZMod n) :
    zmodInterval a b = (Finset.Icc 0 (b - a).val).image fun t : ℕ ↦ a + (t : ZMod n) := rfl

@[simp, grind =] theorem mem_zmodInterval_iff {n : ℕ} [NeZero n] {a b x : ZMod n} :
    x ∈ zmodInterval a b ↔ (x - a).val ≤ (b - a).val := by
  rw [zmodInterval, Finset.mem_image]
  refine ⟨?_, fun hle ↦ ⟨(x - a).val, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩,
    by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩⟩
  rintro ⟨t, ht, rfl⟩; rw [Finset.mem_Icc] at ht
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (lt_of_le_of_lt ht.2 (ZMod.val_lt (b - a)))]
  exact ht.2

@[simp] theorem card_zmodInterval {n : ℕ} [NeZero n] (a b : ZMod n) :
    #(zmodInterval a b) = (b - a).val + 1 := by
  rw [zmodInterval, Finset.card_image_of_injOn]
  · simp
  · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
    have hval := congrArg ZMod.val (add_left_cancel heq)
    rwa [ZMod.val_natCast_of_lt (lt_of_le_of_lt ht₁.2 (ZMod.val_lt (b - a))),
      ZMod.val_natCast_of_lt (lt_of_le_of_lt ht₂.2 (ZMod.val_lt (b - a)))] at hval

lemma left_mem_zmodInterval {n : ℕ} (a b : ZMod n) : a ∈ zmodInterval a b :=
  Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, by simp⟩
lemma right_mem_zmodInterval {n : ℕ} [NeZero n] (a b : ZMod n) : b ∈ zmodInterval a b := by
  simp [mem_zmodInterval_iff]
@[simp] lemma zmodInterval_self {n : ℕ} (a : ZMod n) : zmodInterval a a = {a} := by
  simp [zmodInterval]

/-- When `a ≤ b < n`, `zmodInterval (a : ZMod n) (b : ZMod n)` equals `(Icc a b).image Nat.cast`. -/
theorem zmodInterval_natCast_eq_image_Icc {n a b : ℕ} (hab : a ≤ b)
    (hbn : b < n) :
    zmodInterval (a : ZMod n) (b : ZMod n) = (Finset.Icc a b).image Nat.cast := by
  have hba : ((b : ZMod n) - (a : ZMod n)).val = b - a := by
    rw [← Nat.cast_sub hab, ZMod.val_natCast_of_lt (by omega)]
  rw [zmodInterval, hba]; ext x; simp only [Finset.mem_image, Finset.mem_Icc]
  refine ⟨fun ⟨t, ⟨_, ht⟩, hx⟩ ↦ ⟨a + t, ⟨by omega, by omega⟩, by push_cast; exact hx⟩, ?_⟩
  rintro ⟨k, ⟨hak, hkb⟩, rfl⟩
  exact ⟨k - a, ⟨Nat.zero_le _, by omega⟩, by rw [← Nat.cast_add, Nat.add_sub_of_le hak]⟩

/-- Forward modular shift `i ↦ (i + c) mod m` on `Fin m`. -/
def finShift {m : ℕ} (c : ℕ) (i : Fin m) : Fin m := ⟨(i.val + c) % m, Nat.mod_lt _ i.pos⟩
lemma finShift_def {m : ℕ} (c : ℕ) (i : Fin m) :
    finShift c i = ⟨(i.val + c) % m, Nat.mod_lt _ i.pos⟩ := rfl
@[simp, grind =] lemma val_finShift {m : ℕ} (c : ℕ) (i : Fin m) :
    (finShift c i).val = (i.val + c) % m := rfl
@[simp] lemma finShift_zero {m : ℕ} (i : Fin m) : finShift 0 i = i := by
  ext; simp [Nat.mod_eq_of_lt i.isLt]
@[simp] lemma finShift_mod {m : ℕ} (c : ℕ) (i : Fin m) : finShift (c % m) i = finShift c i := by
  ext; simp
@[simp] lemma finShift_add {m : ℕ} (c₁ c₂ : ℕ) (i : Fin m) :
    finShift c₂ (finShift c₁ i) = finShift (c₁ + c₂) i := by ext; simp [Nat.add_assoc]

lemma finShift_injective {m : ℕ} (c : ℕ) : Function.Injective (finShift c : Fin m → Fin m) :=
  fun i j hij ↦ Fin.ext ((Nat.ModEq.add_right_cancel' c (congrArg Fin.val hij)).eq_of_lt_of_lt
    i.isLt j.isLt)

/-- Modular shift `finShift c` as a permutation of `Fin m`. -/
noncomputable def finShiftEquiv {m : ℕ} (c : ℕ) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (finShift c) (Finite.injective_iff_bijective.mp (finShift_injective c))
@[simp] lemma finShiftEquiv_apply {m : ℕ} (c : ℕ) (i : Fin m) :
    finShiftEquiv c i = finShift c i := rfl

end IntervalsAndShifts

/-! ### 2. Classical EDF, SEDF, `c`-CEDF, Orbit Decomposition, and `c`-SCEDF -/

section ClassicalFamilies

/-- Multiplicative `(n, m, l, lam)`-external difference family (EDF) in a finite group `G`. -/
@[to_additive IsEDF
/-- Additive `(n, m, l, lam)`-external difference family (EDF) in a finite additive group `G`. -/]
def IsMulEDF {G : Type*} [Group G] [Fintype G] (n m l lam : ℕ) (A : Fin m → Finset G) : Prop :=
  1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
      mulDiffMultiset (A i) (A j)) = lam • nonIdentityMultiset G

@[to_additive isEDF_def]
lemma isMulEDF_def {G : Type*} [Group G] [Fintype G] (n m l lam : ℕ) (A : Fin m → Finset G) :
    IsMulEDF n m l lam A = (1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        mulDiffMultiset (A i) (A j)) = lam • nonIdentityMultiset G) := rfl

@[to_additive (attr := simp, grind =) isEDF_iff]
lemma isMulEDF_iff {G : Type*} [Group G] [Fintype G] {n m l lam : ℕ} {A : Fin m → Finset G} :
    IsMulEDF n m l lam A ↔ 1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        mulDiffMultiset (A i) (A j)) = lam • nonIdentityMultiset G := Iff.rfl

/-- Bridge between `IsMulEDF` and `Finset.IsMulExternalDifferenceFamily`. -/
@[to_additive isEDF_iff_isExternalDifferenceFamily]
theorem isMulEDF_iff_isMulExternalDifferenceFamily {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n m l lam : ℕ} {A : Fin m → Finset G} :
    IsMulEDF n m l lam A ↔ 1 < m ∧ Finset.IsMulExternalDifferenceFamily n m l lam A := by
  rw [isMulEDF_iff, Finset.isMulExternalDifferenceFamily_iff, Fintype.card_fin]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨hl, hdisj, hsum⟩ ↦ ⟨rfl, hl, hdisj, fun g hg ↦ ?_⟩,
    fun ⟨_, hl, hdisj, hcnt⟩ ↦
      ⟨hl, hdisj, eq_nsmul_nonIdentityMultiset_iff.mpr ⟨?_, fun g hg ↦ ?_⟩⟩⟩
  · simpa only [multiset_count_sum, count_mulDiffMultiset] using
      (eq_nsmul_nonIdentityMultiset_iff.mp hsum).2 g hg
  · simp only [multiset_count_sum, count_mulDiffMultiset]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
      Finset.mulDiffCount_one_eq_zero_of_disjoint (hdisj (Finset.mem_erase.mp hj).1.symm)
  · simpa only [multiset_count_sum, count_mulDiffMultiset] using hcnt g hg

/-- Counting identity for an `(n, m, l, lam)`-EDF: `m * (m - 1) * (l * l) = lam * (n - 1)`. -/
@[to_additive] theorem IsMulEDF.counting_eq {G : Type*} [Group G] [Fintype G] {n m l lam : ℕ}
    {A : Fin m → Finset G} (h : IsMulEDF n m l lam A) :
    m * (m - 1) * (l * l) = lam * (n - 1) := by
  classical exact (isMulEDF_iff_isMulExternalDifferenceFamily.mp h).2.counting_eq

/-- Multiplicative `(n, m, l, lam)`-strong external difference family (SEDF) in `G`. -/
@[to_additive IsSEDF
/-- Additive `(n, m, l, lam)`-strong external difference family (SEDF) in `G`. -/]
def IsMulSEDF {G : Type*} [Group G] [Fintype G] (n m l lam : ℕ) (A : Fin m → Finset G) : Prop :=
  1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    ∀ i : Fin m, (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
      mulDiffMultiset (A i) (A j)) = lam • nonIdentityMultiset G

@[to_additive isSEDF_def]
lemma isMulSEDF_def {G : Type*} [Group G] [Fintype G] (n m l lam : ℕ) (A : Fin m → Finset G) :
    IsMulSEDF n m l lam A = (1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      ∀ i : Fin m, (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        mulDiffMultiset (A i) (A j)) = lam • nonIdentityMultiset G) := rfl

@[to_additive (attr := simp, grind =) isSEDF_iff]
lemma isMulSEDF_iff {G : Type*} [Group G] [Fintype G] {n m l lam : ℕ} {A : Fin m → Finset G} :
    IsMulSEDF n m l lam A ↔ 1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      ∀ i : Fin m, (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        mulDiffMultiset (A i) (A j)) = lam • nonIdentityMultiset G := Iff.rfl

/-- Every `(n, m, l, lam)`-SEDF is an `(n, m, l, m * lam)`-EDF. -/
@[to_additive IsSEDF.isEDF]
theorem IsMulSEDF.isMulEDF {G : Type*} [Group G] [Fintype G] {n m l lam : ℕ}
    {A : Fin m → Finset G} (h : IsMulSEDF n m l lam A) : IsMulEDF n m l (m * lam) A := by
  rcases h with ⟨hm, hn, hl, hdisj, hsedf⟩
  refine ⟨hm, hn, hl, hdisj, ?_⟩
  rw [Finset.sum_congr rfl fun i _ ↦ hsedf i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    mul_smul]

/-- Three singleton subsets `{0}, {1}, {2}` in `ZMod 4` forming a `(4, 3, 1, 2)`-EDF that is not an
SEDF for any `lam'`. -/
def edfNotSEDFBlocks : Fin 3 → Finset (ZMod 4) := ![{0}, {1}, {2}]

private lemma isEDF_edfNotSEDFBlocks : IsEDF 4 3 1 2 edfNotSEDFBlocks := by
  rw [isEDF_iff_isExternalDifferenceFamily]
  refine ⟨by decide, ?_⟩
  rw [Finset.isExternalDifferenceFamily_iff, ZMod.card 4, Fintype.card_fin]
  exact ⟨rfl, rfl, by decide, fun i j hij ↦ by revert i j hij; decide,
    fun g hg ↦ by revert g hg; decide⟩

private lemma not_isSEDF_edfNotSEDFBlocks (lam' : ℕ) : ¬ IsSEDF 4 3 1 lam' edfNotSEDFBlocks := by
  rintro ⟨_, _, _, _, hsedf⟩
  have h1 := (eq_nsmul_nonZeroMultiset_iff.mp (hsedf 0)).2 1 (by decide)
  have h2 := (eq_nsmul_nonZeroMultiset_iff.mp (hsedf 0)).2 2 (by decide)
  have hc1 : (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0,
      addDiffMultiset (edfNotSEDFBlocks 0) (edfNotSEDFBlocks j)).count 1 = 0 := by decide
  have hc2 : (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0,
      addDiffMultiset (edfNotSEDFBlocks 0) (edfNotSEDFBlocks j)).count 2 = 1 := by decide
  omega

/-- Concrete counterexample confirming that an EDF need not be an SEDF for any `lam'`. -/
theorem exists_isEDF_not_isSEDF :
    ∃ A : Fin 3 → Finset (ZMod 4), IsEDF 4 3 1 2 A ∧ ∀ lam' : ℕ, ¬ IsSEDF 4 3 1 lam' A :=
  ⟨edfNotSEDFBlocks, isEDF_edfNotSEDFBlocks, not_isSEDF_edfNotSEDFBlocks⟩

/-- Multiplicative `(n, m, l, lam)`-`c`-circular external difference family (`c`-CEDF) in `G`. -/
@[to_additive IsCEDF
/-- Additive `(n, m, l, lam)`-`c`-circular external difference family (`c`-CEDF) in `G`. -/]
def IsMulCEDF {G : Type*} [Group G] [Fintype G] (n m l lam c : ℕ) (A : Fin m → Finset G) : Prop :=
  1 < m ∧ 1 ≤ c ∧ c ≤ m - 1 ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    (∑ i : Fin m, mulDiffMultiset (A (finShift c i)) (A i)) = lam • nonIdentityMultiset G

@[to_additive isCEDF_def]
lemma isMulCEDF_def {G : Type*} [Group G] [Fintype G] (n m l lam c : ℕ) (A : Fin m → Finset G) :
    IsMulCEDF n m l lam c A = (1 < m ∧ 1 ≤ c ∧ c ≤ m - 1 ∧ Fintype.card G = n ∧
      (∀ i : Fin m, #(A i) = l) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∑ i : Fin m, mulDiffMultiset (A (finShift c i)) (A i)) =
        lam • nonIdentityMultiset G) := rfl

@[to_additive (attr := simp, grind =) isCEDF_iff]
lemma isMulCEDF_iff {G : Type*} [Group G] [Fintype G] {n m l lam c : ℕ}
    {A : Fin m → Finset G} :
    IsMulCEDF n m l lam c A ↔ 1 < m ∧ 1 ≤ c ∧ c ≤ m - 1 ∧ Fintype.card G = n ∧
      (∀ i : Fin m, #(A i) = l) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∑ i : Fin m, mulDiffMultiset (A (finShift c i)) (A i)) =
        lam • nonIdentityMultiset G := Iff.rfl

/-- Every `(n, 3, l, lam)`-`c`-CEDF (in particular when `c = 1`) is an `(n, 3, l, 2 * lam)`-EDF. -/
@[to_additive IsCEDF.isEDF_three]
theorem IsMulCEDF.isMulEDF_three {G : Type*} [Group G] [Fintype G] {n l lam c : ℕ}
    {A : Fin 3 → Finset G} (h : IsMulCEDF n 3 l lam c A) : IsMulEDF n 3 l (2 * lam) A := by
  rcases h with ⟨hm, hc₁, hc₂, hn, hl, hdisj, hcedf⟩
  refine ⟨hm, hn, hl, hdisj, ?_⟩
  have hinv : (∑ i : Fin 3, mulDiffMultiset (A i) (A (finShift c i))) =
      lam • nonIdentityMultiset G := by
    simpa only [multiset_map_sum, mulDiffMultiset_map_inv, Multiset.map_nsmul,
      nonIdentityMultiset_map_inv] using congrArg (Multiset.map (·⁻¹)) hcedf
  have h0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have hpair : (∑ i : Fin 3, ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i,
      mulDiffMultiset (A i) (A j)) =
      (∑ i : Fin 3, mulDiffMultiset (A (finShift c i)) (A i)) +
        (∑ i : Fin 3, mulDiffMultiset (A i) (A (finShift c i))) := by
    have hc_cases : c = 1 ∨ c = 2 := by omega
    rcases hc_cases with rfl | rfl
    · have hs : finShift 1 (0 : Fin 3) = 1 ∧ finShift 1 (1 : Fin 3) = 2 ∧
          finShift 1 (2 : Fin 3) = 0 := by decide
      simp only [Fin.sum_univ_three, Fin.isValue, h0, h1, h2, hs.1, hs.2.1, hs.2.2,
        sum_pair (by decide : (1 : Fin 3) ≠ 2), sum_pair (by decide : (0 : Fin 3) ≠ 2),
        sum_pair (by decide : (0 : Fin 3) ≠ 1)]; abel
    · have hs : finShift 2 (0 : Fin 3) = 2 ∧ finShift 2 (1 : Fin 3) = 0 ∧
          finShift 2 (2 : Fin 3) = 1 := by decide
      simp only [Fin.sum_univ_three, Fin.isValue, h0, h1, h2, hs.1, hs.2.1, hs.2.2,
        sum_pair (by decide : (1 : Fin 3) ≠ 2), sum_pair (by decide : (0 : Fin 3) ≠ 2),
        sum_pair (by decide : (0 : Fin 3) ≠ 1)]; abel
  rw [hpair, hcedf, hinv, ← add_smul, two_mul]

/-- The orbit-indexing bijection `(j, i) ↦ (i * c + j) mod m` from
`Fin (gcd c m) × Fin (m / gcd c m)` to `Fin m`. -/
noncomputable def cedfOrbitEquiv {m : ℕ} (c : ℕ) (hm : 0 < m) :
    Fin (Nat.gcd c m) × Fin (m / Nat.gcd c m) ≃ Fin m := by
  let d := Nat.gcd c m
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right c hm
  have hdvd_m : d ∣ m := Nat.gcd_dvd_right c m
  have hdvd_c : d ∣ c := Nat.gcd_dvd_left c m
  let f : Fin d × Fin (m / d) → Fin m := fun p ↦ ⟨(p.2.val * c + p.1.val) % m, Nat.mod_lt _ hm⟩
  have hinj : Function.Injective f := by
    rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
    have hmod_m : i₁.val * c + j₁.val ≡ i₂.val * c + j₂.val [MOD m] := congrArg Fin.val heq
    have hc_zero : ∀ k : ℕ, k * c ≡ 0 [MOD d] := fun k ↦
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd_c k)
    have hj_mod : j₁.val ≡ j₂.val [MOD d] := by
      simpa using ((hc_zero i₁.val).symm.add_right j₁.val).trans
        ((hmod_m.of_dvd hdvd_m).trans ((hc_zero i₂.val).add_right j₂.val))
    have hj_eq : j₁ = j₂ := Fin.ext (hj_mod.eq_of_lt_of_lt j₁.isLt j₂.isLt)
    subst hj_eq
    have hic_mod : i₁.val * c ≡ i₂.val * c [MOD m] := Nat.ModEq.add_right_cancel' j₁.val hmod_m
    have hic_div : i₁.val * (c / d) ≡ i₂.val * (c / d) [MOD m / d] := by
      change (i₁.val * (c / d)) % (m / d) = (i₂.val * (c / d)) % (m / d)
      refine Nat.eq_of_mul_eq_mul_right hd_pos ?_
      rw [← Nat.mul_mod_mul_right, ← Nat.mul_mod_mul_right, Nat.mul_assoc, Nat.mul_assoc,
        Nat.div_mul_cancel hdvd_c, Nat.div_mul_cancel hdvd_m]
      exact hic_mod
    have hi_mod : i₁.val ≡ i₂.val [MOD m / d] :=
      Nat.ModEq.cancel_right_of_coprime (Nat.coprime_div_gcd_div_gcd hd_pos).symm hic_div
    exact Prod.ext rfl (Fin.ext (hi_mod.eq_of_lt_of_lt i₁.isLt i₂.isLt))
  have hcard : Fintype.card (Fin d × Fin (m / d)) = Fintype.card (Fin m) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_div_cancel' hdvd_m]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

@[simp] lemma cedfOrbitEquiv_apply {m : ℕ} (c : ℕ) (hm : 0 < m)
    (p : Fin (Nat.gcd c m) × Fin (m / Nat.gcd c m)) :
    cedfOrbitEquiv c hm p = ⟨(p.2.val * c + p.1.val) % m, Nat.mod_lt _ hm⟩ := rfl

/-- Cycle decomposition of the `c`-CEDF difference multiset into `d = gcd(c, m)` orbits of length
`m / d`. -/
@[to_additive cedf_addDiffMultiset_eq_gcd_sum]
theorem cedf_diffMultiset_eq_gcd_sum {G : Type*} [Group G] {m c : ℕ}
    (hm : 1 < m) (A : Fin m → Finset G) :
    (∑ i : Fin m, mulDiffMultiset (A (finShift c i)) (A i)) =
      ∑ j ∈ Finset.range (Nat.gcd c m),
        ∑ i ∈ Finset.range (m / Nat.gcd c m),
          mulDiffMultiset
            (A ⟨((i + 1) * c + j) % m, Nat.mod_lt _ (by omega)⟩)
            (A ⟨(i * c + j) % m, Nat.mod_lt _ (by omega)⟩) := by
  have hm_pos : 0 < m := by omega
  rw [← (cedfOrbitEquiv c hm_pos).sum_comp
    (fun k : Fin m ↦ mulDiffMultiset (A (finShift c k)) (A k)), Fintype.sum_prod_type]
  have hterm : ∀ (j : Fin (Nat.gcd c m)) (i : Fin (m / Nat.gcd c m)),
      mulDiffMultiset (A (finShift c (cedfOrbitEquiv c hm_pos (j, i))))
        (A (cedfOrbitEquiv c hm_pos (j, i))) =
      mulDiffMultiset (A ⟨((i.val + 1) * c + j.val) % m, Nat.mod_lt _ hm_pos⟩)
        (A ⟨(i.val * c + j.val) % m, Nat.mod_lt _ hm_pos⟩) := by
    intro j i
    have hshift : finShift c (cedfOrbitEquiv c hm_pos (j, i)) =
        ⟨((i.val + 1) * c + j.val) % m, Nat.mod_lt _ hm_pos⟩ := by
      ext; simp only [val_finShift, cedfOrbitEquiv_apply, Nat.mod_add_mod]; congr 1; ring
    rw [hshift, cedfOrbitEquiv_apply]
  simp_rw [hterm]
  let g : ℕ → ℕ → Multiset G := fun j i ↦
    mulDiffMultiset (A ⟨((i + 1) * c + j) % m, Nat.mod_lt _ hm_pos⟩)
      (A ⟨(i * c + j) % m, Nat.mod_lt _ hm_pos⟩)
  change (∑ j : Fin (Nat.gcd c m), ∑ i : Fin (m / Nat.gcd c m), g j.val i.val) =
    ∑ j ∈ Finset.range (Nat.gcd c m), ∑ i ∈ Finset.range (m / Nat.gcd c m), g j i
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i : Fin (m / Nat.gcd c m), g j i.val)]
  exact Finset.sum_congr rfl fun j _ ↦ Fin.sum_univ_eq_sum_range (g j) (m / Nat.gcd c m)

/-- For any `(n, m, l, lam)`-`c`-CEDF, the `gcd(c, m)`-orbit decomposition equals
`lam • nonIdentityMultiset G`. -/
@[to_additive]
theorem IsMulCEDF.gcd_sum_eq {G : Type*} [Group G] [Fintype G] {n m l lam c : ℕ}
    {A : Fin m → Finset G} (h : IsMulCEDF n m l lam c A) :
    (∑ j ∈ Finset.range (Nat.gcd c m),
      ∑ i ∈ Finset.range (m / Nat.gcd c m),
        mulDiffMultiset
          (A ⟨((i + 1) * c + j) % m, Nat.mod_lt _ (by have := h.1; omega)⟩)
          (A ⟨(i * c + j) % m, Nat.mod_lt _ (by have := h.1; omega)⟩)) =
      lam • nonIdentityMultiset G := by
  rw [← cedf_diffMultiset_eq_gcd_sum h.1 A]; exact h.2.2.2.2.2.2

/-- Multiplicative `(n, m, l, lam)`-`c`-strong circular external difference family (`c`-SCEDF). -/
@[to_additive IsSCEDF
/-- Additive `(n, m, l, lam)`-`c`-strong circular external difference family (`c`-SCEDF). -/]
def IsMulSCEDF {G : Type*} [Group G] [Fintype G] (n m l lam c : ℕ) (A : Fin m → Finset G) : Prop :=
  2 ≤ m ∧ 1 ≤ c ∧ c ≤ m - 1 ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    ∀ i : Fin m, mulDiffMultiset (A (finShift c i)) (A i) = lam • nonIdentityMultiset G

@[to_additive isSCEDF_def]
lemma isMulSCEDF_def {G : Type*} [Group G] [Fintype G] (n m l lam c : ℕ)
    (A : Fin m → Finset G) :
    IsMulSCEDF n m l lam c A = (2 ≤ m ∧ 1 ≤ c ∧ c ≤ m - 1 ∧ Fintype.card G = n ∧
      (∀ i : Fin m, #(A i) = l) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      ∀ i : Fin m, mulDiffMultiset (A (finShift c i)) (A i) =
        lam • nonIdentityMultiset G) := rfl

@[to_additive (attr := simp, grind =) isSCEDF_iff]
lemma isMulSCEDF_iff {G : Type*} [Group G] [Fintype G] {n m l lam c : ℕ}
    {A : Fin m → Finset G} :
    IsMulSCEDF n m l lam c A ↔ 2 ≤ m ∧ 1 ≤ c ∧ c ≤ m - 1 ∧ Fintype.card G = n ∧
      (∀ i : Fin m, #(A i) = l) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      ∀ i : Fin m, mulDiffMultiset (A (finShift c i)) (A i) =
        lam • nonIdentityMultiset G := Iff.rfl

/-- Every `(n, m, l, lam)`-`c`-SCEDF is an `(n, m, l, m * lam)`-`c`-CEDF. -/
@[to_additive IsSCEDF.isCEDF]
theorem IsMulSCEDF.isMulCEDF {G : Type*} [Group G] [Fintype G] {n m l lam c : ℕ}
    {A : Fin m → Finset G} (h : IsMulSCEDF n m l lam c A) : IsMulCEDF n m l (m * lam) c A := by
  rcases h with ⟨hm, hc₁, hc₂, hn, hl, hdisj, hscedf⟩
  refine ⟨by omega, hc₁, hc₂, hn, hl, hdisj, ?_⟩
  rw [Finset.sum_congr rfl fun i _ ↦ hscedf i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    mul_smul]

/-- The four `4`-subsets `{1, 13, 16, 4}`, `{3, 5, 14, 12}`, `{9, 15, 8, 2}`, `{10, 11, 7, 6}` in
`ZMod 17`. -/
def zmod17SCEDFBlocks : Fin 4 → Finset (ZMod 17) :=
  ![{1, 13, 16, 4}, {3, 5, 14, 12}, {9, 15, 8, 2}, {10, 11, 7, 6}]

/-- `zmod17SCEDFBlocks` forms a `(17, 4, 4, 1)`-`2`-SCEDF in `ZMod 17`. -/
theorem isSCEDF_zmod17SCEDFBlocks : IsSCEDF 17 4 4 1 2 zmod17SCEDFBlocks := by
  rw [isSCEDF_iff, ZMod.card 17]
  exact ⟨by decide, by decide, by decide, rfl, by decide,
    fun i j hij ↦ by revert i j hij; decide,
    fun i ↦ eq_nsmul_nonZeroMultiset_iff.mpr (by revert i; decide)⟩

/-- The even-indexed pair `(A_0, A_2)` of `zmod17SCEDFBlocks` is a `(17, 2, 4, 1)`-`1`-SCEDF. -/
theorem isSCEDF_zmod17SCEDFBlocks_even :
    IsSCEDF 17 2 4 1 1 ![zmod17SCEDFBlocks 0, zmod17SCEDFBlocks 2] := by
  rw [isSCEDF_iff, ZMod.card 17]
  exact ⟨by decide, by decide, by decide, rfl, by decide,
    fun i j hij ↦ by revert i j hij; decide,
    fun i ↦ eq_nsmul_nonZeroMultiset_iff.mpr (by revert i; decide)⟩

/-- The odd-indexed pair `(A_1, A_3)` of `zmod17SCEDFBlocks` is a `(17, 2, 4, 1)`-`1`-SCEDF
disjoint from `(A_0, A_2)`. -/
theorem isSCEDF_zmod17SCEDFBlocks_odd :
    IsSCEDF 17 2 4 1 1 ![zmod17SCEDFBlocks 1, zmod17SCEDFBlocks 3] ∧
      ∀ i j : Fin 2, Disjoint (![zmod17SCEDFBlocks 0, zmod17SCEDFBlocks 2] i)
        (![zmod17SCEDFBlocks 1, zmod17SCEDFBlocks 3] j) := by
  refine ⟨?_, by decide⟩
  rw [isSCEDF_iff, ZMod.card 17]
  exact ⟨by decide, by decide, by decide, rfl, by decide,
    fun i j hij ↦ by revert i j hij; decide,
    fun i ↦ eq_nsmul_nonZeroMultiset_iff.mpr (by revert i; decide)⟩

end ClassicalFamilies

/-! ### 3. Digraph-Defined EDFs, Standard Digraphs, Framework Bridges, and Orientation Theorems -/

section DigraphEDF

/-- Multiplicative difference multiset `∑_{(i, j) ∈ E(H)} mulDiffMultiset (A j) (A i)` associated
to a digraph `H` on `Fin m` and block family `A : Fin m → Finset G`. -/
@[to_additive
/-- Additive difference multiset `∑_{(i, j) ∈ E(H)} addDiffMultiset (A j) (A i)` associated to a
digraph `H` on `Fin m` and block family `A : Fin m → Finset G`. -/]
noncomputable def mulDigraphDiffMultiset {G : Type*} [Group G] {m : ℕ}
    (H : Digraph (Fin m)) (A : Fin m → Finset G) : Multiset G := by
  classical
  exact ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ H.Adj p.1 p.2),
    mulDiffMultiset (A p.2) (A p.1)

@[to_additive] lemma mulDigraphDiffMultiset_def {G : Type*} [Group G] {m : ℕ} (H : Digraph (Fin m))
    [DecidableRel H.Adj] (A : Fin m → Finset G) :
    mulDigraphDiffMultiset H A =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ H.Adj p.1 p.2),
        mulDiffMultiset (A p.2) (A p.1) := by
  rw [mulDigraphDiffMultiset]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext p; simp [mem_filter]

@[to_additive (attr := simp)] theorem count_mulDigraphDiffMultiset {G : Type*} [Group G]
    [DecidableEq G] {m : ℕ} (H : Digraph (Fin m)) [DecidableRel H.Adj] (A : Fin m → Finset G)
    (g : G) : (mulDigraphDiffMultiset H A).count g =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ H.Adj p.1 p.2),
        Finset.mulDiffCount (A p.2) (A p.1) g := by
  rw [mulDigraphDiffMultiset_def, multiset_count_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ count_mulDiffMultiset _ _ g

/-- Mapping `(·⁻¹)` across `mulDigraphDiffMultiset H A` yields `mulDigraphDiffMultiset H.reverse A`.
-/
@[to_additive]
theorem mulDigraphDiffMultiset_map_inv {G : Type*} [Group G] {m : ℕ}
    (H : Digraph (Fin m)) (A : Fin m → Finset G) :
    (mulDigraphDiffMultiset H A).map (·⁻¹) = mulDigraphDiffMultiset H.reverse A := by
  classical
  rw [mulDigraphDiffMultiset_def, mulDigraphDiffMultiset_def, multiset_map_sum]
  simp_rw [mulDiffMultiset_map_inv]
  refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
    (fun _ _ ↦ rfl)
  · intro p hp; rw [mem_filter] at hp ⊢
    exact ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hp.2⟩
  · intro p hp; rw [mem_filter] at hp
    exact ⟨p.swap, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hp.2⟩, p.swap_swap⟩

/-- Additivity of `mulDigraphDiffMultiset` across arc-disjoint digraph suprema. -/
@[to_additive]
theorem mulDigraphDiffMultiset_sup_of_inf_eq_bot {G : Type*} [Group G] {m : ℕ}
    {H₁ H₂ : Digraph (Fin m)} (hdisj : H₁ ⊓ H₂ = ⊥) (A : Fin m → Finset G) :
    mulDigraphDiffMultiset (H₁ ⊔ H₂) A =
      mulDigraphDiffMultiset H₁ A + mulDigraphDiffMultiset H₂ A := by
  classical
  rw [mulDigraphDiffMultiset_def, mulDigraphDiffMultiset_def, mulDigraphDiffMultiset_def]
  have hunion : (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ (H₁ ⊔ H₂).Adj p.1 p.2)
      = (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ H₁.Adj p.1 p.2) ∪
        (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ H₂.Adj p.1 p.2) := by
    ext p; simp [mem_filter, Digraph.sup_adj]
  have hd : Disjoint
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m ↦ H₁.Adj p.1 p.2)
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m ↦ H₂.Adj p.1 p.2) := by
    refine Finset.disjoint_filter.mpr fun p _ h₁ h₂ ↦ ?_
    have hboth : (H₁ ⊓ H₂).Adj p.1 p.2 := ⟨h₁, h₂⟩; rwa [hdisj] at hboth
  rw [hunion, Finset.sum_union hd]

/-- Multiplicative `(n, m, l, lam; H)`-digraph-defined external difference family in `G`. -/
@[to_additive IsDigraphEDF
/-- Additive `(n, m, l, lam; H)`-digraph-defined external difference family in `G`. -/]
def IsMulDigraphEDF {G : Type*} [Group G] [Fintype G] (n m l lam : ℕ)
    (H : Digraph (Fin m)) (A : Fin m → Finset G) : Prop :=
  Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ H.IsLoopless ∧
    mulDigraphDiffMultiset H A = lam • nonIdentityMultiset G

@[to_additive isDigraphEDF_def]
lemma isMulDigraphEDF_def {G : Type*} [Group G] [Fintype G] (n m l lam : ℕ)
    (H : Digraph (Fin m)) (A : Fin m → Finset G) :
    IsMulDigraphEDF n m l lam H A = (Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ H.IsLoopless ∧
      mulDigraphDiffMultiset H A = lam • nonIdentityMultiset G) := rfl

@[to_additive (attr := simp, grind =) isDigraphEDF_iff]
lemma isMulDigraphEDF_iff {G : Type*} [Group G] [Fintype G] {n m l lam : ℕ}
    {H : Digraph (Fin m)} {A : Fin m → Finset G} :
    IsMulDigraphEDF n m l lam H A ↔ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ H.IsLoopless ∧
      mulDigraphDiffMultiset H A = lam • nonIdentityMultiset G := Iff.rfl

/-- Count-based characterization of `IsMulDigraphEDF` under decidable group equality and digraph
adjacency. -/
@[to_additive isDigraphEDF_iff_count]
theorem isMulDigraphEDF_iff_count {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n m l lam : ℕ} {H : Digraph (Fin m)} [DecidableRel H.Adj] {A : Fin m → Finset G} :
    IsMulDigraphEDF n m l lam H A ↔
      Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧
        Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ H.IsLoopless ∧
        ∀ g : G, g ≠ 1 →
          (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ H.Adj p.1 p.2),
            Finset.mulDiffCount (A p.2) (A p.1) g) = lam := by
  rw [isMulDigraphEDF_iff, eq_nsmul_nonIdentityMultiset_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hdisj ↦
    and_congr_right fun hloop ↦ ?_
  simp_rw [count_mulDigraphDiffMultiset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.sum_eq_zero fun p hp ↦
    Finset.mulDiffCount_one_eq_zero_of_disjoint
      (hdisj (hloop.ne_of_adj (Finset.mem_filter.mp hp).2).symm), h⟩⟩

end DigraphEDF

section StandardDigraphs

/-- The complete loopless digraph `K_m` on `Fin m`. -/
def completeDigraphFin (m : ℕ) : Digraph (Fin m) := (⊤ : SimpleGraph (Fin m)).toDigraph
@[simp, grind =] lemma completeDigraphFin_adj {m : ℕ} (i j : Fin m) :
    (completeDigraphFin m).Adj i j ↔ i ≠ j := Iff.rfl
instance (m : ℕ) : DecidableRel (completeDigraphFin m).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j))

/-- Directed arc set of `K_3` (`completeDigraphFin 3`). -/
theorem arcSet_completeDigraphFin_three :
    (completeDigraphFin 3).arcSet = {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)} := by
  ext ⟨i, j⟩
  simp only [Digraph.mem_arcSet_iff, completeDigraphFin_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> decide

/-- The standard transitive tournament `K_m^*` on `Fin m` with arcs `{(i, j) | i < j}`. -/
def stdTournamentFin (m : ℕ) : Digraph (Fin m) where Adj i j := i < j
@[simp, grind =] lemma stdTournamentFin_adj {m : ℕ} (i j : Fin m) :
    (stdTournamentFin m).Adj i j ↔ i < j := Iff.rfl
instance (m : ℕ) : DecidableRel (stdTournamentFin m).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i < j))

/-- `stdTournamentFin m` is a tournament on `Fin m`. -/
theorem isTournament_stdTournamentFin (m : ℕ) : (stdTournamentFin m).IsTournament :=
  Digraph.isTournament_ofLinearOrder inferInstance

/-- The bidirected cycle `C_m` on `Fin m` associated to `SimpleGraph.cycleGraph m`. -/
def cycleDigraphFin (m : ℕ) : Digraph (Fin m) := (SimpleGraph.cycleGraph m).toDigraph
@[simp, grind =] lemma cycleDigraphFin_adj {m : ℕ} (i j : Fin m) :
    (cycleDigraphFin m).Adj i j ↔ (SimpleGraph.cycleGraph m).Adj i j := Iff.rfl
instance (m : ℕ) : DecidableRel (cycleDigraphFin m).Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((SimpleGraph.cycleGraph m).Adj i j))

/-- The standard oriented cycle `C_m^*` on `Fin m` with arcs `(i, (i + 1) mod m)`. -/
def orientedCycleFin (m : ℕ) : Digraph (Fin m) := Digraph.directedCycle m
@[simp, grind =] lemma orientedCycleFin_adj {m : ℕ} (i j : Fin m) :
    (orientedCycleFin m).Adj i j ↔ (i.val + 1) % m = j.val := Digraph.directedCycle_adj i j
instance (m : ℕ) : DecidableRel (orientedCycleFin m).Adj :=
  fun i j ↦ decidable_of_iff' _ (orientedCycleFin_adj i j)

/-- For `2 ≤ m`, `orientedCycleFin m` is loopless. -/
theorem isLoopless_orientedCycleFin {m : ℕ} (hm : 2 ≤ m) : (orientedCycleFin m).IsLoopless :=
  Digraph.isLoopless_directedCycle hm

/-- On `2` vertices, `orientedCycleFin 2` equals `completeDigraphFin 2` (bidirected `P_1`). -/
theorem orientedCycleFin_two_eq_completeDigraphFin :
    orientedCycleFin 2 = completeDigraphFin 2 := by
  ext i j; rw [orientedCycleFin_adj, completeDigraphFin_adj]; fin_cases i <;> fin_cases j <;> decide

/-- For `3 ≤ m`, `orientedCycleFin m` is an orientation of `SimpleGraph.cycleGraph m`. -/
theorem isOrientationOf_orientedCycleFin {m : ℕ} (hm : 3 ≤ m) :
    (orientedCycleFin m).IsOrientationOf (SimpleGraph.cycleGraph m) := by
  match m, hm with
  | n + 3, _ =>
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    have hshift : ∀ a b : Fin (n + 3), b - a = 1 ↔ (a.val + 1) % (n + 3) = b.val := by
      intro a b
      rw [sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add, Fin.val_one, eq_comm]
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Digraph.inf_adj, Digraph.reverse_adj, orientedCycleFin_adj, Digraph.bot_adj,
        iff_false, not_and]
      intro hij hji
      have hmod : (i.val + 2) % (n + 3) = i.val := by
        calc
          (i.val + 2) % (n + 3) = ((i.val + 1) % (n + 3) + 1) % (n + 3) := by simp [Nat.add_assoc]
          _ = i.val := by rw [hij, hji]
      by_cases hlt : i.val + 2 < n + 3
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · have hlt2 : i.val + 2 - (n + 3) < n + 3 := by omega
        have heq : (i.val + 2) % (n + 3) = i.val + 2 - (n + 3) := by
          conv_lhs => rw [show i.val + 2 = (i.val + 2 - (n + 3)) + (n + 3) by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [heq] at hmod; omega
    · ext i j
      simp only [Digraph.sup_adj, Digraph.reverse_adj, orientedCycleFin_adj,
        SimpleGraph.toDigraph_adj, SimpleGraph.cycleGraph_adj, hshift, or_comm]

/-- Complete bipartite simple graph `K_{a,b}` on `Fin (a + b)` with parts `{0, ..., a - 1}` and
`{a, ..., a + b - 1}`. -/
def completeBipartiteSimpleGraph (a b : ℕ) : SimpleGraph (Fin (a + b)) where
  Adj i j := (i.val < a ∧ a ≤ j.val) ∨ (a ≤ i.val ∧ j.val < a)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ .inr ⟨h1.2, h1.1⟩) (fun h2 ↦ .inl ⟨h2.2, h2.1⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

@[simp, grind =] lemma completeBipartiteSimpleGraph_adj {a b : ℕ} (i j : Fin (a + b)) :
    (completeBipartiteSimpleGraph a b).Adj i j ↔
      (i.val < a ∧ a ≤ j.val) ∨ (a ≤ i.val ∧ j.val < a) := Iff.rfl

instance (a b : ℕ) : DecidableRel (completeBipartiteSimpleGraph a b).Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i.val < a ∧ a ≤ j.val) ∨ (a ≤ i.val ∧ j.val < a)))

/-- Canonical graph isomorphism `completeBipartiteSimpleGraph a b ≃g completeBipartiteGraph`. -/
def completeBipartiteSimpleGraphIso (a b : ℕ) :
    completeBipartiteSimpleGraph a b ≃g completeBipartiteGraph (Fin a) (Fin b) where
  toEquiv := finSumFinEquiv.symm
  map_rel_iff' {i j} := by
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
    simp only [Equiv.symm_apply_apply, completeBipartiteGraph_adj, completeBipartiteSimpleGraph_adj]
    rcases u with u | u <;> rcases v with v | v
    · simp
    · have := u.isLt; simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd]
      exact ⟨fun _ ↦ .inl ⟨by omega, by omega⟩, fun _ ↦ .inl ⟨rfl, rfl⟩⟩
    · have := v.isLt; simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd]
      exact ⟨fun _ ↦ .inr ⟨by omega, by omega⟩, fun _ ↦ .inr ⟨rfl, rfl⟩⟩
    · simp

/-- The bidirected complete bipartite digraph `K_{a,b}` on `Fin (a + b)`. -/
def completeBipartiteDigraph (a b : ℕ) : Digraph (Fin (a + b)) :=
  (completeBipartiteSimpleGraph a b).toDigraph

instance (a b : ℕ) : DecidableRel (completeBipartiteDigraph a b).Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((completeBipartiteSimpleGraph a b).Adj i j))

/-- The standard oriented complete bipartite digraph `K_{a,b}^*` on `Fin (a + b)`. -/
def orientedCompleteBipartiteDigraph (a b : ℕ) : Digraph (Fin (a + b)) where
  Adj i j := i.val < a ∧ a ≤ j.val

@[simp, grind =] lemma orientedCompleteBipartiteDigraph_adj {a b : ℕ} (i j : Fin (a + b)) :
    (orientedCompleteBipartiteDigraph a b).Adj i j ↔ i.val < a ∧ a ≤ j.val := Iff.rfl

instance (a b : ℕ) : DecidableRel (orientedCompleteBipartiteDigraph a b).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val < a ∧ a ≤ j.val))

/-- `orientedCompleteBipartiteDigraph a b` is an orientation of `completeBipartiteSimpleGraph a b`.
-/
theorem isOrientationOf_orientedCompleteBipartiteDigraph (a b : ℕ) :
    (orientedCompleteBipartiteDigraph a b).IsOrientationOf (completeBipartiteSimpleGraph a b) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext i j; simp only [Digraph.inf_adj, Digraph.reverse_adj, orientedCompleteBipartiteDigraph_adj,
      Digraph.bot_adj, iff_false, not_and]; omega
  · ext i j; simp only [Digraph.sup_adj, Digraph.reverse_adj, orientedCompleteBipartiteDigraph_adj,
      SimpleGraph.toDigraph_adj, completeBipartiteSimpleGraph_adj, and_comm]

/-- Concatenation `(A_0, ..., A_{a-1}; B_0, ..., B_{b-1})` of two block families on `Fin (a + b)`.
-/
def bipartiteBlocks {α : Type*} {a b : ℕ} (A : Fin a → α) (B : Fin b → α) : Fin (a + b) → α :=
  Fin.append A B

@[simp] lemma bipartiteBlocks_left {α : Type*} {a b : ℕ} (A : Fin a → α) (B : Fin b → α)
    (i : Fin a) : bipartiteBlocks A B (Fin.castAdd b i) = A i := Fin.append_left A B i

@[simp] lemma bipartiteBlocks_right {α : Type*} {a b : ℕ} (A : Fin a → α) (B : Fin b → α)
    (j : Fin b) : bipartiteBlocks A B (Fin.natAdd a j) = B j := Fin.append_right A B j

/-- Disjoint union `H₁ ⊔ H₂` of two digraphs on `Fin a` and `Fin b` inside `Fin (a + b)`. -/
def disjointUnionPairDigraph {a b : ℕ} (H₁ : Digraph (Fin a)) (H₂ : Digraph (Fin b)) :
    Digraph (Fin (a + b)) where
  Adj i j :=
    if hi : i.val < a then
      if hj : j.val < a then H₁.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩ else False
    else
      if hj : j.val < a then False
      else H₂.Adj ⟨i.val - a, by omega⟩ ⟨j.val - a, by omega⟩

instance {a b : ℕ} (H₁ : Digraph (Fin a)) (H₂ : Digraph (Fin b))
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] :
    DecidableRel (disjointUnionPairDigraph H₁ H₂).Adj := by
  intro i j; unfold disjointUnionPairDigraph; dsimp; infer_instance

lemma isLoopless_disjointUnionPairDigraph {a b : ℕ} {H₁ : Digraph (Fin a)} {H₂ : Digraph (Fin b)}
    (h₁ : H₁.IsLoopless) (h₂ : H₂.IsLoopless) :
    (disjointUnionPairDigraph H₁ H₂).IsLoopless := by
  intro i; simp only [disjointUnionPairDigraph]; split_ifs with hi
  · exact h₁ ⟨i.val, hi⟩
  · exact h₂ ⟨i.val - a, by omega⟩

/-- Disjoint union of `d` copies of `orientedCycleFin k` on consecutive blocks of `Fin (d * k)`. -/
def disjointCycleUnionDigraph (d k : ℕ) : Digraph (Fin (d * k)) where
  Adj u v := u.val / k = v.val / k ∧ (u.val % k + 1) % k = v.val % k

@[simp, grind =] lemma disjointCycleUnionDigraph_adj {d k : ℕ} (u v : Fin (d * k)) :
    (disjointCycleUnionDigraph d k).Adj u v ↔
      u.val / k = v.val / k ∧ (u.val % k + 1) % k = v.val % k := Iff.rfl

instance (d k : ℕ) : DecidableRel (disjointCycleUnionDigraph d k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val / k = v.val / k ∧ (u.val % k + 1) % k = v.val % k))

/-- For `2 ≤ k`, `disjointCycleUnionDigraph d k` has no self-loops. -/
theorem isLoopless_disjointCycleUnionDigraph {d k : ℕ} (hk : 2 ≤ k) :
    (disjointCycleUnionDigraph d k).IsLoopless := by
  intro u ⟨_, hmod⟩
  have hadj : (orientedCycleFin k).Adj ⟨u.val % k, Nat.mod_lt _ (by omega)⟩
      ⟨u.val % k, Nat.mod_lt _ (by omega)⟩ := (orientedCycleFin_adj _ _).mpr hmod
  exact isLoopless_orientedCycleFin hk _ hadj

/-- Transport a digraph across an equality of `Fin` vertex cardinalities. -/
def castDigraph {a b : ℕ} (h : a = b) (H : Digraph (Fin a)) : Digraph (Fin b) where
  Adj i j := H.Adj (i.cast h.symm) (j.cast h.symm)

@[simp, grind =] lemma castDigraph_adj {a b : ℕ} (h : a = b) (H : Digraph (Fin a))
    (i j : Fin b) : (castDigraph h H).Adj i j ↔ H.Adj (i.cast h.symm) (j.cast h.symm) := Iff.rfl

lemma isLoopless_castDigraph_iff {a b : ℕ} (h : a = b) (H : Digraph (Fin a)) :
    (castDigraph h H).IsLoopless ↔ H.IsLoopless := by subst h; rfl

end StandardDigraphs

section ExamplesAndFrameworkBridges

/-- The three cyclotomic `4`-subsets `{1, 5, 8, 12}`, `{2, 3, 10, 11}`, `{4, 6, 7, 9}` in
`ZMod 13`. -/
def gf13Blocks : Fin 3 → Finset (ZMod 13) := ![{1, 5, 8, 12}, {2, 3, 10, 11}, {4, 6, 7, 9}]

/-- `gf13Blocks` forms a `(13, 3, 4, 8; C_3)`-EDF in `ZMod 13`. -/
theorem isDigraphEDF_gf13Blocks_cycle : IsDigraphEDF 13 3 4 8 (cycleDigraphFin 3) gf13Blocks := by
  rw [isDigraphEDF_iff_count, ZMod.card 13]
  exact ⟨rfl, by decide, fun i j hij ↦ by revert i j hij; decide,
    (SimpleGraph.cycleGraph 3).isLoopless_toDigraph, fun g hg ↦ by revert g hg; decide⟩

/-- `gf13Blocks` forms a `(13, 3, 4, 4; C_3^*)`-EDF in `ZMod 13`. -/
theorem isDigraphEDF_gf13Blocks_orientedCycle :
    IsDigraphEDF 13 3 4 4 (orientedCycleFin 3) gf13Blocks := by
  rw [isDigraphEDF_iff_count, ZMod.card 13]
  exact ⟨rfl, by decide, fun i j hij ↦ by revert i j hij; decide,
    isLoopless_orientedCycleFin (by decide), fun g hg ↦ by revert g hg; decide⟩

/-- `gf13Blocks` forms a `(13, 3, 4, 8; K_3)`-EDF in `ZMod 13`. -/
theorem isDigraphEDF_gf13Blocks_complete :
    IsDigraphEDF 13 3 4 8 (completeDigraphFin 3) gf13Blocks := by
  rw [isDigraphEDF_iff_count, ZMod.card 13]
  exact ⟨rfl, by decide, fun i j hij ↦ by revert i j hij; decide,
    (⊤ : SimpleGraph (Fin 3)).isLoopless_toDigraph, fun g hg ↦ by revert g hg; decide⟩

/-- `gf13Blocks` forms a `(13, 3, 4, 4; K_3^*)`-EDF in `ZMod 13`. -/
theorem isDigraphEDF_gf13Blocks_stdTournament :
    IsDigraphEDF 13 3 4 4 (stdTournamentFin 3) gf13Blocks := by
  rw [isDigraphEDF_iff_count, ZMod.card 13]
  exact ⟨rfl, by decide, fun i j hij ↦ by revert i j hij; decide,
    (isTournament_stdTournamentFin 3).isLoopless, fun g hg ↦ by revert g hg; decide⟩

/-- Framework equivalence 1: for `1 < m`, `A` is an `(n, m, l, lam)`-EDF iff `A` is an
`(n, m, l, lam; K_m)`-EDF. -/
@[to_additive isEDF_iff_isDigraphEDF_complete]
theorem isMulEDF_iff_isMulDigraphEDF_complete {G : Type*} [Group G] [Fintype G]
    {n m l lam : ℕ} (hm : 1 < m) {A : Fin m → Finset G} :
    IsMulEDF n m l lam A ↔ IsMulDigraphEDF n m l lam (completeDigraphFin m) A := by
  have hloop : (completeDigraphFin m).IsLoopless := (⊤ : SimpleGraph (Fin m)).isLoopless_toDigraph
  rw [isMulEDF_iff, isMulDigraphEDF_iff, and_iff_right hm]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [and_iff_right hloop, mulDigraphDiffMultiset_def]
  have hsum : (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin m × Fin m ↦ (completeDigraphFin m).Adj p.1 p.2),
        mulDiffMultiset (A p.2) (A p.1)) =
      ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        mulDiffMultiset (A i) (A j) := by
    symm
    rw [Finset.sum_sigma (Finset.univ : Finset (Fin m))
      (fun i ↦ (Finset.univ : Finset (Fin m)).erase i)
      (fun x ↦ mulDiffMultiset (A x.1) (A x.2)) |>.symm]
    refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨i, j⟩ hij; rw [mem_sigma, mem_erase] at hij
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hij.2.1⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      injection h with h1 h2; exact Sigma.ext h2 (heq_of_eq h1)
    · rintro ⟨j, i⟩ hp; rw [mem_filter] at hp
      exact ⟨⟨i, j⟩, mem_sigma.mpr ⟨mem_univ _, mem_erase.mpr ⟨hp.2, mem_univ _⟩⟩, rfl⟩
  rw [hsum]

/-- Index map sending `{0, ..., m - 2}` to `(0, ..., i - 1, i + 1, ..., m - 1)` and `m - 1 ↦ i`. -/
def starIndex {m : ℕ} (i : Fin m) (u : Fin (m - 1 + 1)) : Fin m :=
  if h1 : u.val < i.val then ⟨u.val, lt_trans h1 i.isLt⟩
  else if _ : u.val < m - 1 then ⟨u.val + 1, by have := i.pos; omega⟩
  else i

/-- Reordered family `(A_0, ..., A_{i-1}, A_{i+1}, ..., A_{m-1}; A_i)` on `Fin (m - 1 + 1)`. -/
def starBlocksAt {α : Type*} {m : ℕ} (A : Fin m → α) (i : Fin m) : Fin (m - 1 + 1) → α :=
  fun u ↦ A (starIndex i u)

private def starIndexEquiv {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : Fin (m - 1 + 1) ≃ Fin m where
  toFun := starIndex i
  invFun j :=
    if j.val < i.val then ⟨j.val, by omega⟩
    else if j = i then ⟨m - 1, by omega⟩
    else ⟨j.val - 1, by omega⟩
  left_inv u := by
    have := i.isLt; have := u.isLt
    apply Fin.ext; dsimp only [starIndex]
    split_ifs with h1 h2 h3 h4 <;> dsimp only at *
    all_goals try (have := congrArg Fin.val h4; dsimp only at this)
    all_goals omega
  right_inv j := by
    have := i.isLt; have := j.isLt; dsimp only
    by_cases hj1 : j.val < i.val
    · have hu : (if j.val < i.val then (⟨j.val, by omega⟩ : Fin (m - 1 + 1))
          else if j = i then ⟨m - 1, by omega⟩ else ⟨j.val - 1, by omega⟩) = ⟨j.val, by omega⟩ :=
        ite_eq_left hj1
      rw [hu]; apply Fin.ext; dsimp only [starIndex]; rw [dite_eq_left hj1]
    · by_cases hj2 : j = i
      · subst hj2
        have hu : (if j.val < j.val then (⟨j.val, by omega⟩ : Fin (m - 1 + 1))
            else if j = j then ⟨m - 1, by omega⟩ else ⟨j.val - 1, by omega⟩) =
            ⟨m - 1, by omega⟩ := by rw [ite_eq_right hj1, ite_eq_left rfl]
        rw [hu]; apply Fin.ext; dsimp only [starIndex]; split_ifs <;> dsimp only at * <;> omega
      · have hgt : i.val < j.val := by have := Fin.val_ne_of_ne hj2; omega
        have hu : (if j.val < i.val then (⟨j.val, by omega⟩ : Fin (m - 1 + 1))
            else if j = i then ⟨m - 1, by omega⟩ else ⟨j.val - 1, by omega⟩) =
            ⟨j.val - 1, by omega⟩ := by rw [ite_eq_right hj1, ite_eq_right hj2]
        rw [hu]; apply Fin.ext; dsimp only [starIndex]
        split_ifs with h1 h2
        · omega
        · dsimp only at *; omega
        · omega
@[simp] private lemma starIndexEquiv_apply {m : ℕ} (hm : 1 ≤ m) (i : Fin m)
    (u : Fin (m - 1 + 1)) : starIndexEquiv hm i u = starIndex i u := rfl

/-- Framework equivalence 2: for `1 < m`, `A` is an `(n, m, l, lam)`-SEDF iff for every `i : Fin m`,
`starBlocksAt A i` is an `(n, m - 1 + 1, l, lam; K_{m-1, 1}^*)`-EDF. -/
@[to_additive isSEDF_iff_forall_isDigraphEDF_star]
theorem isMulSEDF_iff_forall_isMulDigraphEDF_star {G : Type*} [Group G] [Fintype G]
    {n m l lam : ℕ} (hm : 1 < m) {A : Fin m → Finset G} :
    IsMulSEDF n m l lam A ↔
      ∀ i : Fin m, IsMulDigraphEDF n (m - 1 + 1) l lam
        (orientedCompleteBipartiteDigraph (m - 1) 1) (starBlocksAt A i) := by
  have hm1 : 1 ≤ m := by omega
  have hloop : (orientedCompleteBipartiteDigraph (m - 1) 1).IsLoopless :=
    (isOrientationOf_orientedCompleteBipartiteDigraph (m - 1) 1).isLoopless
  have hsum_eq : ∀ i : Fin m,
      mulDigraphDiffMultiset (orientedCompleteBipartiteDigraph (m - 1) 1) (starBlocksAt A i) =
        ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, mulDiffMultiset (A i) (A j) := by
    intro i; rw [mulDigraphDiffMultiset_def]
    refine Finset.sum_bij (fun p _ ↦ starIndex i p.1) ?_ ?_ ?_ ?_
    · intro p hp; rw [mem_filter, orientedCompleteBipartiteDigraph_adj] at hp
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      dsimp only [starIndex]; split_ifs <;> intro heq
      · have := congrArg Fin.val heq; dsimp only at this; omega
      · have := congrArg Fin.val heq; dsimp only at this; omega
      · have := hp.2.1; omega
    · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
      rw [mem_filter, orientedCompleteBipartiteDigraph_adj] at hp₁ hp₂
      have hu : u₁ = u₂ := (starIndexEquiv hm1 i).injective heq
      have hv : v₁ = v₂ := by
        apply Fin.ext
        have := v₁.isLt; have := v₂.isLt; have := hp₁.2.2; have := hp₂.2.2
        dsimp only at *; omega
      exact Prod.ext hu hv
    · intro j hj; rw [mem_erase] at hj
      let u := (starIndexEquiv hm1 i).symm j
      have hu_lt : u.val < m - 1 := by
        by_contra hge
        have hu_eq : u = ⟨m - 1, by omega⟩ := by
          apply Fin.ext; have := u.isLt; dsimp only; omega
        have hj_eq : j = i := by
          calc
            j = starIndexEquiv hm1 i u := ((starIndexEquiv hm1 i).apply_symm_apply j).symm
            _ = starIndex i ⟨m - 1, by omega⟩ := by rw [hu_eq]; rfl
            _ = i := by
              apply Fin.ext; dsimp only [starIndex]; split_ifs <;> dsimp only at * <;> omega
        exact hj.1 hj_eq
      exact ⟨(u, ⟨m - 1, by omega⟩), mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hu_lt, le_rfl⟩,
        (starIndexEquiv hm1 i).apply_symm_apply j⟩
    · rintro ⟨u, v⟩ hp
      rw [mem_filter, orientedCompleteBipartiteDigraph_adj] at hp
      have hv_eq : starIndex i v = i := by
        have := v.isLt; have := hp.2.2; apply Fin.ext; dsimp only [starIndex] at *
        split_ifs <;> dsimp only at * <;> omega
      dsimp [starBlocksAt]; rw [hv_eq]
  constructor
  · rintro ⟨_, hn, hl, hdisj, hsedf⟩ i
    refine ⟨hn, fun u ↦ hl (starIndex i u),
      fun u v huv ↦ hdisj ((starIndexEquiv hm1 i).injective.ne huv), hloop, ?_⟩
    rw [hsum_eq i, hsedf i]
  · intro hall; have h0 := hall ⟨0, by omega⟩
    refine ⟨hm, h0.1, fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_, fun i ↦ ?_⟩
    · have hj_eq := (starIndexEquiv hm1 ⟨0, by omega⟩).apply_symm_apply j
      simpa only [starBlocksAt, ← starIndexEquiv_apply hm1, hj_eq] using
        h0.2.1 ((starIndexEquiv hm1 ⟨0, by omega⟩).symm j)
    · have hne : (starIndexEquiv hm1 ⟨0, by omega⟩).symm j₁ ≠
          (starIndexEquiv hm1 ⟨0, by omega⟩).symm j₂ :=
        (starIndexEquiv hm1 ⟨0, by omega⟩).symm.injective.ne hj
      have hj₁ := (starIndexEquiv hm1 ⟨0, by omega⟩).apply_symm_apply j₁
      have hj₂ := (starIndexEquiv hm1 ⟨0, by omega⟩).apply_symm_apply j₂
      simpa only [starBlocksAt, ← starIndexEquiv_apply hm1, hj₁, hj₂] using h0.2.2.1 hne
    · rw [← hsum_eq i]; exact (hall i).2.2.2.2

/-- Framework equivalence 3: for `1 < m`, `A` is an `(n, m, l, lam)`-`1`-CEDF iff `A` is an
`(n, m, l, lam; C_m^*)`-EDF. -/
@[to_additive isCEDF_one_iff_isDigraphEDF_orientedCycle]
theorem isMulCEDF_one_iff_isMulDigraphEDF_orientedCycle {G : Type*} [Group G] [Fintype G]
    {n m l lam : ℕ} (hm : 1 < m) {A : Fin m → Finset G} :
    IsMulCEDF n m l lam 1 A ↔ IsMulDigraphEDF n m l lam (orientedCycleFin m) A := by
  rw [isMulCEDF_iff, isMulDigraphEDF_iff, and_iff_right hm, and_iff_right (le_refl 1),
    and_iff_right (by omega : 1 ≤ m - 1)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [and_iff_right (isLoopless_orientedCycleFin (by omega)), mulDigraphDiffMultiset_def]
  have hsum : (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin m × Fin m ↦ (orientedCycleFin m).Adj p.1 p.2),
        mulDiffMultiset (A p.2) (A p.1)) =
      ∑ i : Fin m, mulDiffMultiset (A (finShift 1 i)) (A i) := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
    · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ (rfl : i₁ = i₂)
      rw [mem_filter, orientedCycleFin_adj] at hp₁ hp₂
      exact Prod.ext rfl (Fin.ext (hp₁.2.symm.trans hp₂.2))
    · intro i _
      exact ⟨(i, finShift 1 i), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        (orientedCycleFin_adj i (finShift 1 i)).mpr rfl⟩, rfl⟩
    · rintro ⟨i, j⟩ hp; rw [mem_filter, orientedCycleFin_adj] at hp
      rw [show j = finShift 1 i from Fin.ext hp.2.symm]
  rw [hsum]

/-- Framework equivalence 4: when `1 < m`, `1 ≤ c ≤ m - 1`, and `Nat.Coprime c m`, `A` is an
`(n, m, l, lam)`-`c`-CEDF iff `k ↦ A ((k * c) mod m)` is an `(n, m, l, lam; C_m^*)`-EDF. -/
@[to_additive isCEDF_coprime_iff_isDigraphEDF_orientedCycle]
theorem isMulCEDF_coprime_iff_isMulDigraphEDF_orientedCycle {G : Type*} [Group G] [Fintype G]
    {n m l lam c : ℕ} (hm : 1 < m) (hc₁ : 1 ≤ c) (hc₂ : c ≤ m - 1) (hcop : Nat.Coprime c m)
    {A : Fin m → Finset G} :
    IsMulCEDF n m l lam c A ↔
      IsMulDigraphEDF n m l lam (orientedCycleFin m)
        (fun k : Fin m ↦ A ⟨(k.val * c) % m, Nat.mod_lt _ k.pos⟩) := by
  rw [← isMulCEDF_one_iff_isMulDigraphEDF_orientedCycle hm]
  let f : Fin m → Fin m := fun k ↦ ⟨(k.val * c) % m, Nat.mod_lt _ k.pos⟩
  have hinj : Function.Injective f := fun k₁ k₂ h ↦ Fin.ext
    ((Nat.ModEq.cancel_right_of_coprime hcop.symm (congrArg Fin.val h)).eq_of_lt_of_lt
      k₁.isLt k₂.isLt)
  let σ : Fin m ≃ Fin m := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hσ_val : ∀ k : Fin m, σ k = f k := fun _ ↦ rfl
  have hshift : ∀ k : Fin m, σ (finShift 1 k) = finShift c (σ k) := by
    intro k; ext; simp only [hσ_val, f, val_finShift]
    calc
      ((k.val + 1) % m * c) % m = ((k.val + 1) * c) % m :=
        (Nat.mod_modEq (k.val + 1) m).mul_right c
      _ = (k.val * c + c) % m := by ring_nf
      _ = ((k.val * c) % m + c) % m := (Nat.mod_add_mod _ m c).symm
  change IsMulCEDF n m l lam c A ↔ IsMulCEDF n m l lam 1 (fun k ↦ A (σ k))
  rw [isMulCEDF_iff, isMulCEDF_iff]
  refine ⟨fun ⟨_, _, _, hn, hl, hdisj, hsum⟩ ↦
      ⟨hm, le_rfl, by omega, hn, fun k ↦ hl (σ k), fun k₁ k₂ hk ↦ hdisj (σ.injective.ne hk), ?_⟩,
    fun ⟨_, _, _, hn, hl, hdisj, hsum⟩ ↦
      ⟨hm, hc₁, hc₂, hn, fun i ↦ by simpa using hl (σ.symm i),
        fun i₁ i₂ hi ↦ by simpa using hdisj (σ.symm.injective.ne hi), ?_⟩⟩
  · simp_rw [hshift]; rwa [σ.sum_comp (fun i ↦ mulDiffMultiset (A (finShift c i)) (A i))]
  · simp_rw [hshift] at hsum
    rwa [σ.sum_comp (fun i ↦ mulDiffMultiset (A (finShift c i)) (A i))] at hsum

/-- Orbit-ordered block family `(A_0, A_c, ..., A_{(m/d - 1)c}; A_1, ...; A_{d-1}, ...)` on `Fin m`
for `d = Nat.gcd c m`. -/
def cedfOrbitBlocks {α : Type*} {m : ℕ} (c : ℕ) (A : Fin m → α) : Fin m → α :=
  fun u ↦ A ⟨((u.val % (m / Nat.gcd c m)) * c + u.val / (m / Nat.gcd c m)) % m,
    Nat.mod_lt _ u.pos⟩

/-- Framework equivalence 5: for `1 < m` and `1 ≤ c ≤ m - 1` (`d = Nat.gcd c m`), `A` is an
`(n, m, l, lam)`-`c`-CEDF iff `cedfOrbitBlocks c A` is an `(n, m, l, lam; H)`-EDF for the disjoint
union `H` of `d` copies of `orientedCycleFin (m / d)`. -/
@[to_additive isCEDF_iff_isDigraphEDF_disjointCycleUnion]
theorem isMulCEDF_iff_isMulDigraphEDF_disjointCycleUnion {G : Type*} [Group G] [Fintype G]
    {n m l lam c : ℕ} (hm : 1 < m) (hc₁ : 1 ≤ c) (hc₂ : c ≤ m - 1) {A : Fin m → Finset G} :
    IsMulCEDF n m l lam c A ↔
      IsMulDigraphEDF n m l lam
        (castDigraph (Nat.mul_div_cancel' (Nat.gcd_dvd_right c m))
          (disjointCycleUnionDigraph (Nat.gcd c m) (m / Nat.gcd c m)))
        (cedfOrbitBlocks c A) := by
  let d := Nat.gcd c m; let k := m / d
  have hm_pos : 0 < m := by omega
  have hdvd_m : d ∣ m := Nat.gcd_dvd_right c m
  have hdvd_c : d ∣ c := Nat.gcd_dvd_left c m
  have hdk : d * k = m := Nat.mul_div_cancel' hdvd_m
  have hk₂ : 2 ≤ k := by
    have hd_le_c : d ≤ c := Nat.le_of_dvd (by omega) hdvd_c
    by_contra hlt; have hk_le : k ≤ 1 := by omega
    have hm_le : m ≤ d := by rw [← hdk]; exact le_trans (Nat.mul_le_mul_left d hk_le) (by simp)
    omega
  have hk_pos : 0 < k := by omega
  have hloop : (castDigraph hdk (disjointCycleUnionDigraph d k)).IsLoopless :=
    (isLoopless_castDigraph_iff hdk _).mpr (isLoopless_disjointCycleUnionDigraph hk₂)
  let τ : Fin m ≃ Fin m :=
    (finCongr hdk.symm).trans (finProdFinEquiv.symm.trans (cedfOrbitEquiv c hm_pos))
  have hτ_eq : ∀ u : Fin m, cedfOrbitBlocks c A u = A (τ u) := fun _ ↦ rfl
  let nextVert : Fin m → Fin m := fun u ↦
    ⟨k * (u.val / k) + (u.val % k + 1) % k, by
      have h1 : u.val / k < d := by rw [Nat.div_lt_iff_lt_mul hk_pos, hdk]; exact u.isLt
      have h2 : (u.val % k + 1) % k < k := Nat.mod_lt _ hk_pos
      calc
        k * (u.val / k) + (u.val % k + 1) % k < k * (u.val / k) + k := Nat.add_lt_add_left h2 _
        _ = (u.val / k + 1) * k := by ring
        _ ≤ d * k := Nat.mul_le_mul_right k h1
        _ = m := hdk⟩
  have hdiv_next : ∀ u : Fin m, (nextVert u).val / k = u.val / k := fun u ↦ by
    dsimp [nextVert]; rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hk_pos), add_zero]
  have hmod_next : ∀ u : Fin m, (nextVert u).val % k = (u.val % k + 1) % k := fun u ↦ by
    dsimp [nextVert]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hk_pos)]
  have hadj_iff : ∀ u v : Fin m,
      (castDigraph hdk (disjointCycleUnionDigraph d k)).Adj u v ↔ v = nextVert u := by
    intro u v; rw [castDigraph_adj, disjointCycleUnionDigraph_adj]; simp only [Fin.val_cast]
    refine ⟨fun ⟨hq, hr⟩ ↦ Fin.ext ?_, ?_⟩
    · calc
        v.val = k * (v.val / k) + v.val % k := (Nat.div_add_mod v.val k).symm
        _ = k * (u.val / k) + (u.val % k + 1) % k := by rw [← hq, ← hr]
    · rintro rfl; exact ⟨(hdiv_next u).symm, (hmod_next u).symm⟩
  have hτ_val : ∀ w : Fin m, (τ w).val = (w.val % k * c + w.val / k) % m := fun _ ↦ rfl
  have hτ_next : ∀ u : Fin m, τ (nextVert u) = finShift c (τ u) := by
    intro u; apply Fin.ext
    rw [hτ_val (nextVert u), hdiv_next u, hmod_next u, val_finShift, hτ_val u]
    conv_rhs => rw [Nat.mod_add_mod]
    have hkc : k * c ≡ 0 [MOD m] := by
      obtain ⟨q, hcq⟩ := hdvd_c
      exact Nat.modEq_zero_iff_dvd.mpr ⟨q, by calc k * c = k * (d * q) := by rw [hcq]
        _ = (d * k) * q := by ring
        _ = m * q := by rw [hdk]⟩
    by_cases hwrap : u.val % k + 1 = k
    · rw [hwrap, Nat.mod_self, zero_mul, zero_add]
      rw [show u.val % k * c + u.val / k + c = k * c + u.val / k by
        calc u.val % k * c + u.val / k + c = (u.val % k + 1) * c + u.val / k := by ring
          _ = k * c + u.val / k := by rw [hwrap]]
      have hcong : (0 + u.val / k) % m = (k * c + u.val / k) % m :=
        (hkc.add_right (u.val / k)).symm
      rwa [zero_add] at hcong
    · have hlt' : u.val % k + 1 < k := by have := Nat.mod_lt u.val hk_pos; omega
      rw [Nat.mod_eq_of_lt hlt']; congr 1; ring
  have hsum_eq : mulDigraphDiffMultiset (castDigraph hdk (disjointCycleUnionDigraph d k))
      (cedfOrbitBlocks c A) = ∑ i : Fin m, mulDiffMultiset (A (finShift c i)) (A i) := by
    classical
    rw [mulDigraphDiffMultiset_def]
    have h1 : (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin m × Fin m ↦ (castDigraph hdk (disjointCycleUnionDigraph d k)).Adj p.1 p.2),
          mulDiffMultiset (cedfOrbitBlocks c A p.2) (cedfOrbitBlocks c A p.1)) =
        ∑ u : Fin m, mulDiffMultiset (A (finShift c (τ u))) (A (τ u)) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ (rfl : u₁ = u₂)
        rw [mem_filter, hadj_iff] at hp₁ hp₂; exact Prod.ext rfl (hp₁.2.trans hp₂.2.symm)
      · intro u _; exact ⟨(u, nextVert u), mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (hadj_iff u (nextVert u)).mpr rfl⟩, rfl⟩
      · rintro ⟨u, v⟩ hp; rw [mem_filter, hadj_iff] at hp
        rw [hp.2, hτ_eq, hτ_eq, hτ_next]
    rw [h1, τ.sum_comp (fun i ↦ mulDiffMultiset (A (finShift c i)) (A i))]
  rw [isMulCEDF_iff, isMulDigraphEDF_iff, and_iff_right hm, and_iff_right hc₁,
    and_iff_right hc₂, hsum_eq]
  simp_rw [hτ_eq]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hl, hdisj, hs⟩ ↦
      ⟨fun u ↦ hl (τ u), fun u₁ u₂ hu ↦ hdisj (τ.injective.ne hu), hloop, hs⟩,
    fun ⟨hl, hdisj, _, hs⟩ ↦
      ⟨fun i ↦ by simpa using hl (τ.symm i),
        fun i₁ i₂ hi ↦ by simpa using hdisj (τ.symm.injective.ne hi), hs⟩⟩

/-- `zmod17SCEDFBlocks` is a `(17, 4, 4, 4)`-`2`-CEDF in `ZMod 17`. -/
theorem isCEDF_zmod17SCEDFBlocks : IsCEDF 17 4 4 4 2 zmod17SCEDFBlocks := by
  simpa using isSCEDF_zmod17SCEDFBlocks.isCEDF

/-- Digraph on `Fin 4` with directed edge set `{(0, 2), (2, 0), (1, 3), (3, 1)}`. -/
def zmod17ExampleDigraph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)

instance : DecidableRel zmod17ExampleDigraph.Adj := by
  intro i j; unfold zmod17ExampleDigraph; dsimp; infer_instance

/-- `zmod17SCEDFBlocks` is a `(17, 4, 4, 4; H)`-EDF for `zmod17ExampleDigraph`. -/
theorem isDigraphEDF_zmod17SCEDFBlocks :
    IsDigraphEDF 17 4 4 4 zmod17ExampleDigraph zmod17SCEDFBlocks := by
  rw [isDigraphEDF_iff_count, ZMod.card 17]
  exact ⟨rfl, by decide, fun i j hij ↦ by revert i j hij; decide,
    fun i ↦ by fin_cases i <;> decide, fun g hg ↦ by revert g hg; decide⟩

end ExamplesAndFrameworkBridges

section OrientationTheorems

/-- **Directed-to-undirected orientation theorem**: if `Hstar` is any orientation of a simple graph
`H` on `Fin m` and `A` is an `(n, m, l, lam; Hstar)`-EDF in `G`, then `A` is an
`(n, m, l, 2 * lam; H.toDigraph)`-EDF in `G`. -/
@[to_additive]
theorem IsMulDigraphEDF.toDigraph_of_isOrientationOf {G : Type*} [Group G] [Fintype G]
    {n m l lam : ℕ} {H : SimpleGraph (Fin m)} {Hstar : Digraph (Fin m)}
    (horient : Hstar.IsOrientationOf H) {A : Fin m → Finset G}
    (hA : IsMulDigraphEDF n m l lam Hstar A) :
    IsMulDigraphEDF n m l (2 * lam) H.toDigraph A := by
  rcases hA with ⟨hn, hl, hdisj, _, hsum⟩
  obtain ⟨hinf, hsup⟩ := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp horient
  refine ⟨hn, hl, hdisj, H.isLoopless_toDigraph, ?_⟩
  have hrev : mulDigraphDiffMultiset Hstar.reverse A = lam • nonIdentityMultiset G := by
    rw [← mulDigraphDiffMultiset_map_inv, hsum, Multiset.map_nsmul, nonIdentityMultiset_map_inv]
  rw [← hsup, mulDigraphDiffMultiset_sup_of_inf_eq_bot hinf, hsum, hrev, ← add_smul, two_mul]

/-- **Symmetric-difference partial converse (`1 < n` form)**: if `Hstar` is any orientation of a
simple graph `H` on `Fin m`, `A` is an `(n, m, l, lam; H.toDigraph)`-EDF in a group `G` of order
`n > 1`, and `mulDiffMultiset (A i) (A j) = mulDiffMultiset (A j) (A i)` for every edge `{i, j}` of
`H`, then `lam` is even and `A` is an `(n, m, l, lam / 2; Hstar)`-EDF. -/
@[to_additive]
theorem IsMulDigraphEDF.even_and_orientation_of_mulDiffMultiset_comm
    {G : Type*} [Group G] [Fintype G] {n m l lam : ℕ} (hn_gt : 1 < n)
    {H : SimpleGraph (Fin m)} {Hstar : Digraph (Fin m)} (horient : Hstar.IsOrientationOf H)
    {A : Fin m → Finset G} (hA : IsMulDigraphEDF n m l lam H.toDigraph A)
    (hcomm : ∀ i j : Fin m, H.Adj i j →
      mulDiffMultiset (A i) (A j) = mulDiffMultiset (A j) (A i)) :
    Even lam ∧ IsMulDigraphEDF n m l (lam / 2) Hstar A := by
  classical
  rcases hA with ⟨hn, hl, hdisj, _, hsum⟩
  obtain ⟨hinf, hsup⟩ := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp horient
  have hrev_eq : mulDigraphDiffMultiset Hstar.reverse A = mulDigraphDiffMultiset Hstar A := by
    rw [mulDigraphDiffMultiset_def, mulDigraphDiffMultiset_def]
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_ ?_
    · intro p hp; rw [mem_filter] at hp ⊢
      exact ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hp.2⟩
    · intro p hp; rw [mem_filter] at hp
      exact ⟨p.swap, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hp.2⟩, p.swap_swap⟩
    · rintro ⟨i, j⟩ hp; rw [mem_filter, Digraph.reverse_adj] at hp
      exact (hcomm i j (horient.adj_of_adj hp.2).symm).symm
  have htwice : 2 • mulDigraphDiffMultiset Hstar A = lam • nonIdentityMultiset G := calc
    2 • mulDigraphDiffMultiset Hstar A
      = mulDigraphDiffMultiset Hstar A + mulDigraphDiffMultiset Hstar.reverse A := by
          rw [two_smul, hrev_eq]
    _ = mulDigraphDiffMultiset (Hstar ⊔ Hstar.reverse) A :=
          (mulDigraphDiffMultiset_sup_of_inf_eq_bot hinf A).symm
    _ = lam • nonIdentityMultiset G := by rw [hsup, hsum]
  have hex_ne : ∃ g : G, g ≠ 1 := by
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (hn.symm ▸ hn_gt)
    exact exists_ne 1
  obtain ⟨g₀, hg₀⟩ := hex_ne
  have heven : Even lam := by
    have hcnt := congrArg (fun M : Multiset G ↦ M.count g₀) htwice
    simp only [Multiset.count_nsmul, count_nonIdentityMultiset, hg₀, ↓reduceIte, mul_one] at hcnt
    exact ⟨(mulDigraphDiffMultiset Hstar A).count g₀, by omega⟩
  refine ⟨heven, hn, hl, hdisj, horient.isLoopless, ?_⟩
  ext g
  have hcnt := congrArg (fun M : Multiset G ↦ M.count g) htwice
  simp only [Multiset.count_nsmul] at hcnt ⊢
  obtain ⟨k, rfl⟩ := heven
  have hk : (k + k) / 2 = k := by omega
  rw [hk]; rw [Nat.add_mul] at hcnt; omega

/-- Corollary of `IsMulDigraphEDF.even_and_orientation_of_mulDiffMultiset_comm` deducing `1 < n`
automatically when `1 < m` and `0 < l`. -/
@[to_additive]
theorem IsMulDigraphEDF.even_and_orientation_of_mulDiffMultiset_comm'
    {G : Type*} [Group G] [Fintype G] {n m l lam : ℕ} (hm : 1 < m) (hl_pos : 0 < l)
    {H : SimpleGraph (Fin m)} {Hstar : Digraph (Fin m)} (horient : Hstar.IsOrientationOf H)
    {A : Fin m → Finset G} (hA : IsMulDigraphEDF n m l lam H.toDigraph A)
    (hcomm : ∀ i j : Fin m, H.Adj i j →
      mulDiffMultiset (A i) (A j) = mulDiffMultiset (A j) (A i)) :
    Even lam ∧ IsMulDigraphEDF n m l (lam / 2) Hstar A := by
  classical
  have hn_gt : 1 < n := by
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    have hcard_u : #(A i₀ ∪ A i₁) = l + l := by
      rw [Finset.card_union_of_disjoint (hA.2.2.1 hne), hA.2.1 i₀, hA.2.1 i₁]
    have hle : #(A i₀ ∪ A i₁) ≤ n := hA.1 ▸ Finset.card_le_univ _
    omega
  exact hA.even_and_orientation_of_mulDiffMultiset_comm hn_gt horient hcomm

end OrientationTheorems

end Papers.arxiv_2504_20959
