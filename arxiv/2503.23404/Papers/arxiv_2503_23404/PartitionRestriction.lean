module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.FourierDecay
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition Refinements, Compatible Subsets `𝒯(S)`, and Lemma 3.7

This module formalizes Subsection 3.2.5 from *Multi-Pass Streaming Lower Bounds for Approximating
Max-Cut* (`arXiv:2503.23404`, `global_rectangle.tex:338-470`):

* The induced block-merging surjection `mergeMap`, child fibers `childBlocks`, and non-singleton
  mass `nonSingletonMass` (`m = ∑_{|B_ℓ| ≥ 2} |B_ℓ|`).
* The compatible subset family `𝒯(S)` (`compatSubsets`), Equation (3.2)
  (`partFourierCoeff_restrict`, `eq:refine_fourier`), Properties 1–3 of `𝒯(S)` (including the
  tight block-product cardinality bound `card_compatSubsets_diff_le_block_prod`), the standalone
  high-degree restriction bound (`levelWeight_restrict_high_degree_le`), and Lemma 3.7
  (`override_constraint`, `lem:override-constraint`).
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

section MergeBasics

variable {U : Type*}

/-- Induced surjection `[k'] → [k]` sending each block of a refining partition `B'` to the
enclosing block of `B`. -/
noncomputable def mergeMap {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (_hRef : B'.Refines B) : Fin k' → Fin k :=
  fun j => B.blockOf (B'.surjective j).choose

theorem mergeMap_blockOf {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) (u : U) : mergeMap hRef (B'.blockOf u) = B.blockOf u :=
  VertexPartition.refines_iff.mp hRef _ _ (B'.surjective (B'.blockOf u)).choose_spec

theorem mergeMap_surjective {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) : Function.Surjective (mergeMap hRef) := by
  intro ℓ
  obtain ⟨u, hu⟩ := B.surjective ℓ
  exact ⟨B'.blockOf u, (mergeMap_blockOf hRef u).trans hu⟩

/-- The blocks of `B'` contained in block `ℓ` of `B`. -/
noncomputable def childBlocks {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) (ℓ : Fin k) : Finset (Fin k') :=
  univ.filter fun j => mergeMap hRef j = ℓ

theorem mem_childBlocks {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) {ℓ : Fin k} {j : Fin k'} :
    j ∈ childBlocks hRef ℓ ↔ mergeMap hRef j = ℓ := by
  simp [childBlocks]

theorem card_childBlocks_pos {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) (ℓ : Fin k) : 0 < (childBlocks hRef ℓ).card := by
  obtain ⟨j, hj⟩ := mergeMap_surjective hRef ℓ
  exact card_pos.mpr ⟨j, (mem_childBlocks hRef).mpr hj⟩

theorem card_le_of_refines {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) : k ≤ k' := by
  have := Fintype.card_le_of_surjective _ (mergeMap_surjective hRef)
  simpa using this

/-- The set of blocks `ℓ ∈ [k]` receiving an odd number of indices from `T ⊆ [k']`. -/
noncomputable def oddImage {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) (T : Finset (Fin k')) : Finset (Fin k) :=
  univ.filter fun ℓ => Odd (T.filter fun j => mergeMap hRef j = ℓ).card

/-- The compatible subset family `𝒯(S)` (`global_rectangle.tex:371-376`): all `T ⊆ [k']` whose
intersection with each fiber `childBlocks hRef ℓ` has odd parity iff `ℓ ∈ S`. -/
noncomputable def compatSubsets {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) (S : Finset (Fin k)) : Finset (Finset (Fin k')) :=
  univ.filter fun T => oddImage hRef T = S

theorem mem_compatSubsets {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) {S : Finset (Fin k)} {T : Finset (Fin k')} :
    T ∈ compatSubsets hRef S ↔
      ∀ ℓ : Fin k, Odd (T.filter fun j => mergeMap hRef j = ℓ).card ↔ ℓ ∈ S := by
  simp only [compatSubsets, mem_filter, mem_univ, true_and, Finset.ext_iff, oddImage]

/-- **Equation (3.2)** (`global_rectangle.tex:387-394`, `eq:refine_fourier`):
restricting `g` from `V^{B', b}` to `V^{B, b}` sums the Fourier coefficients over `𝒯(S)`:
`ĥ(S) = ∑_{T ∈ 𝒯(S)} ĝ(T)`. -/
theorem partFourierCoeff_restrict {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (b : U → Bool)
    (g : (U → Bool) → ℝ) (S : Finset (Fin k)) :
    partFourierCoeff B b g S = ∑ T ∈ compatSubsets hRef S, partFourierCoeff B' b g T := by
  have hcomp (z : Fin k → Bool) : fromCube B b z = fromCube B' b (z ∘ mergeMap hRef) := by
    funext u
    simp only [fromCube_apply, Function.comp_apply, mergeMap_blockOf hRef u]
  have hchi (T : Finset (Fin k')) (z : Fin k → Bool) :
      Cslib.BitString.chi ℝ T (z ∘ mergeMap hRef) =
        Cslib.BitString.chi ℝ (oddImage hRef T) z := by
    simp only [Cslib.BitString.chi, Function.comp_apply]
    rw [← Finset.prod_fiberwise_of_maps_to (g := mergeMap hRef) (t := univ)
      (fun _ _ => mem_univ _)]
    have hfib (ℓ : Fin k) :
        ∏ j ∈ T.filter (fun j => mergeMap hRef j = ℓ), (-1 : ℝ) ^ (z (mergeMap hRef j)).toNat =
          if ℓ ∈ oddImage hRef T then (-1 : ℝ) ^ (z ℓ).toNat else 1 := by
      have hconst : ∏ j ∈ T.filter (fun j => mergeMap hRef j = ℓ),
          (-1 : ℝ) ^ (z (mergeMap hRef j)).toNat =
          ((-1 : ℝ) ^ (z ℓ).toNat) ^ (T.filter (fun j => mergeMap hRef j = ℓ)).card := by
        rw [← prod_const]
        exact prod_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [hconst]
      by_cases ho : Odd (T.filter (fun j => mergeMap hRef j = ℓ)).card
      · have hm : ℓ ∈ oddImage hRef T := mem_filter.mpr ⟨mem_univ _, ho⟩
        simp only [hm, ↓reduceIte]
        cases z ℓ
        · simp
        · simp [ho.neg_one_pow]
      · have hm : ℓ ∉ oddImage hRef T := by simp [oddImage, ho]
        simp only [hm, ↓reduceIte]
        have he : Even (T.filter (fun j => mergeMap hRef j = ℓ)).card :=
          Nat.not_odd_iff_even.mp ho
        cases z ℓ
        · simp
        · simp [he.neg_one_pow]
    simp_rw [hfib, Finset.prod_ite_mem, Finset.univ_inter]
  have hexp (z : Fin k → Bool) :
      g (fromCube B b z) =
        ∑ T : Finset (Fin k'), partFourierCoeff B' b g T *
          Cslib.BitString.chi ℝ (oddImage hRef T) z := by
    rw [hcomp z, ← Cslib.BitString.sum_fourierCoeff_mul_chi (fun w => g (fromCube B' b w))]
    refine sum_congr rfl fun T _ => by rw [partFourierCoeff_eq, hchi T z]
  rw [partFourierCoeff_eq, Cslib.BitString.fourierCoeff]
  simp_rw [hexp, Finset.sum_mul]
  rw [Finset.expect_sum_comm]
  have hterm (T : Finset (Fin k')) :
      𝔼 z : Fin k → Bool, partFourierCoeff B' b g T *
        Cslib.BitString.chi ℝ (oddImage hRef T) z * Cslib.BitString.chi ℝ S z =
        if T ∈ compatSubsets hRef S then partFourierCoeff B' b g T else 0 := by
    have hfac : (𝔼 z : Fin k → Bool, partFourierCoeff B' b g T *
        Cslib.BitString.chi ℝ (oddImage hRef T) z * Cslib.BitString.chi ℝ S z) =
        partFourierCoeff B' b g T *
          Cslib.BitString.fourierCoeff (Cslib.BitString.chi ℝ (oddImage hRef T)) S := by
      rw [Cslib.BitString.fourierCoeff, Finset.mul_expect]
      refine expect_congr rfl fun z _ => by ring
    rw [hfac, Cslib.BitString.fourierCoeff_chi]
    simp only [compatSubsets, mem_filter, mem_univ, true_and]
    split_ifs <;> ring
  rw [sum_congr rfl fun T _ => hterm T, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- **Property 1 of `𝒯(S)`** (`global_rectangle.tex:400`): distinct `S₁ ≠ S₂` have disjoint
compatible families `𝒯(S₁) ∩ 𝒯(S₂) = ∅`. -/
theorem disjoint_compatSubsets {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) {S₁ S₂ : Finset (Fin k)} (hne : S₁ ≠ S₂) :
    Disjoint (compatSubsets hRef S₁) (compatSubsets hRef S₂) := by
  rw [Finset.disjoint_left]
  intro T h1 h2
  exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

end MergeBasics

section PartitionUnrefinement

variable {U : Type*} [Fintype U]

theorem card_childBlocks_le_card_block {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (ℓ : Fin k) :
    (childBlocks hRef ℓ).card ≤ (B.block ℓ).card := by
  refine Finset.card_le_card_of_injOn (fun j => (B'.surjective j).choose) ?_ ?_
  · intro j hj
    exact B.mem_block.mpr ((mem_childBlocks hRef).mp hj)
  · intro j₁ _ j₂ _ heq
    dsimp only at heq
    have h1 := (B'.surjective j₁).choose_spec
    have h2 := (B'.surjective j₂).choose_spec
    rw [heq] at h1
    exact h1.symm.trans h2

/-- Blocks of `B` of size at least `2`. -/
def nonSingletonSet {k : ℕ} (B : VertexPartition U k) : Finset (Fin k) :=
  univ.filter fun ℓ => 2 ≤ (B.block ℓ).card

theorem mem_nonSingletonSet {k : ℕ} {B : VertexPartition U k} {ℓ : Fin k} :
    ℓ ∈ nonSingletonSet B ↔ 2 ≤ (B.block ℓ).card := by
  simp [nonSingletonSet]

/-- Total number of vertices in non-singleton blocks:
`m = ∑_{ℓ : |B_ℓ| ≥ 2} |B_ℓ|` (`global_rectangle.tex:366,397`). -/
def nonSingletonMass {k : ℕ} (B : VertexPartition U k) : ℕ :=
  ∑ ℓ ∈ nonSingletonSet B, (B.block ℓ).card

theorem nonSingletonMass_eq {k : ℕ} (B : VertexPartition U k) :
    nonSingletonMass B = ∑ ℓ ∈ nonSingletonSet B, (B.block ℓ).card := by
  rfl

/-- The subset `Q ⊆ [k']` of blocks of `B'` contained inside non-singleton blocks of `B`
(`global_rectangle.tex:403-404`). -/
noncomputable def nonSingletonChildren {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) : Finset (Fin k') :=
  univ.filter fun j => mergeMap hRef j ∈ nonSingletonSet B

theorem card_nonSingletonChildren_le_mass {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) :
    (nonSingletonChildren hRef).card ≤ nonSingletonMass B := by
  have hpart : nonSingletonChildren hRef = (nonSingletonSet B).biUnion (childBlocks hRef) := by
    ext j
    simp only [nonSingletonChildren, mem_filter, mem_univ, true_and, mem_biUnion,
      mem_childBlocks]
    exact ⟨fun h => ⟨mergeMap hRef j, h, rfl⟩, fun ⟨ℓ, hℓ, heq⟩ => heq ▸ hℓ⟩
  rw [hpart, nonSingletonMass]
  refine (Finset.card_biUnion_le).trans ?_
  exact sum_le_sum fun ℓ _ => card_childBlocks_le_card_block hRef ℓ

theorem card_le_card_add_nonSingletonMass {k : ℕ} (B : VertexPartition U k) :
    Fintype.card U ≤ k + nonSingletonMass B := by
  classical
  have hsum : ∑ ℓ : Fin k, (B.block ℓ).card = Fintype.card U := by
    have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin k)) B.block := by
      intro a _ b _ hne
      change Disjoint (B.block a) (B.block b)
      rw [Finset.disjoint_left]; intro u ha hb
      exact hne ((B.mem_block.mp ha).symm.trans (B.mem_block.mp hb))
    have hcov : (univ : Finset (Fin k)).biUnion B.block = univ := by
      ext u; simp [VertexPartition.mem_block]
    rw [← Finset.card_biUnion hdisj, hcov, card_univ]
  rw [← hsum]
  have hle (ℓ : Fin k) : (B.block ℓ).card ≤
      1 + if ℓ ∈ nonSingletonSet B then (B.block ℓ).card else 0 := by
    by_cases h : ℓ ∈ nonSingletonSet B
    · simp only [h, ↓reduceIte]; omega
    · have hlt : (B.block ℓ).card < 2 := by
        simp only [nonSingletonSet, mem_filter, mem_univ, true_and, not_le] at h; exact h
      simp only [h, ↓reduceIte, add_zero]; omega
  calc ∑ ℓ : Fin k, (B.block ℓ).card
      ≤ ∑ ℓ : Fin k, (1 + if ℓ ∈ nonSingletonSet B then (B.block ℓ).card else 0) :=
        sum_le_sum fun ℓ _ => hle ℓ
    _ = k + nonSingletonMass B := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          ← Finset.sum_filter]
        congr 1
        simp only [nonSingletonMass, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- For any singleton block `ℓ ∉ nonSingletonSet B`, there is a unique child block in `B'`. -/
private theorem card_childBlocks_eq_one_of_not_mem {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) {ℓ : Fin k} (hℓ : ℓ ∉ nonSingletonSet B) :
    (childBlocks hRef ℓ).card = 1 := by
  have h1 := card_childBlocks_pos hRef ℓ
  have h2 := card_childBlocks_le_card_block hRef ℓ
  have hlt : (B.block ℓ).card < 2 := by
    simp only [nonSingletonSet, mem_filter, mem_univ, true_and, not_le] at hℓ; exact hℓ
  omega

/-- **Property 2 of `𝒯(S)`** (`global_rectangle.tex:408-410`): for `T ∈ 𝒯(S)`,
`|T| ≥ |S|`, `|T| - |S|` is even, `|T| - |S| = |T ∩ Q| - |S ∩ nonSingletonSet B|`,
and `|T| - |S| ≤ |Q| ≤ m`. -/
theorem compatSubsets_card_sub {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) {S : Finset (Fin k)} {T : Finset (Fin k')}
    (hT : T ∈ compatSubsets hRef S) :
    S.card ≤ T.card ∧
      Even (T.card - S.card) ∧
      T.card - S.card + (S ∩ nonSingletonSet B).card = (T ∩ nonSingletonChildren hRef).card ∧
      T.card - S.card ≤ (nonSingletonChildren hRef).card := by
  have hodd := (mem_compatSubsets hRef).mp hT
  have hfib_sum : ∑ ℓ : Fin k, (T.filter fun j => mergeMap hRef j = ℓ).card = T.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := mergeMap hRef) (s := T) (t := univ)
      (fun _ _ => mem_univ _)
    exact this.symm
  have hsing (ℓ : Fin k) (hℓ : ℓ ∉ nonSingletonSet B) :
      (T.filter fun j => mergeMap hRef j = ℓ).card = if ℓ ∈ S then 1 else 0 := by
    have hsub : T.filter (fun j => mergeMap hRef j = ℓ) ⊆ childBlocks hRef ℓ := fun j hj =>
      (mem_childBlocks hRef).mpr (mem_filter.mp hj).2
    have hle1 : (T.filter fun j => mergeMap hRef j = ℓ).card ≤ 1 :=
      (card_le_card hsub).trans_eq (card_childBlocks_eq_one_of_not_mem hRef hℓ)
    by_cases hS : ℓ ∈ S
    · simp only [hS, ↓reduceIte]
      rcases (hodd ℓ).mpr hS with ⟨m, hm⟩; omega
    · simp only [hS, ↓reduceIte]
      have he : Even (T.filter fun j => mergeMap hRef j = ℓ).card :=
        Nat.not_odd_iff_even.mp (fun ho => hS ((hodd ℓ).mp ho))
      rcases he with ⟨m, hm⟩; omega
  have hge_one (ℓ : Fin k) : (if ℓ ∈ S then 1 else 0) ≤
      (T.filter fun j => mergeMap hRef j = ℓ).card := by
    by_cases hS : ℓ ∈ S
    · simp only [hS, ↓reduceIte]
      rcases (hodd ℓ).mpr hS with ⟨m, hm⟩; omega
    · simp [hS]
  have hS_le_T : S.card ≤ T.card := by
    rw [← hfib_sum]
    have hScard : S.card = ∑ ℓ : Fin k, if ℓ ∈ S then 1 else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [hScard]
    exact sum_le_sum fun ℓ _ => hge_one ℓ
  have hdiff_sum : T.card - S.card =
      ∑ ℓ : Fin k, ((T.filter fun j => mergeMap hRef j = ℓ).card - if ℓ ∈ S then 1 else 0) := by
    have hScard : S.card = ∑ ℓ : Fin k, if ℓ ∈ S then 1 else 0 := by
      rw [← Finset.sum_filter]; simp
    have hadd : (∑ ℓ : Fin k, ((T.filter fun j => mergeMap hRef j = ℓ).card -
        if ℓ ∈ S then 1 else 0)) + S.card = T.card := by
      rw [hScard, ← sum_add_distrib, ← hfib_sum]
      exact sum_congr rfl fun ℓ _ => Nat.sub_add_cancel (hge_one ℓ)
    omega
  have heven : Even (T.card - S.card) := by
    rw [hdiff_sum]
    have hterm_even (ℓ : Fin k) :
        Even ((T.filter fun j => mergeMap hRef j = ℓ).card - if ℓ ∈ S then 1 else 0) := by
      by_cases hS : ℓ ∈ S
      · simp only [hS, ↓reduceIte]
        rcases (hodd ℓ).mpr hS with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      · simp only [hS, ↓reduceIte, Nat.sub_zero]
        exact Nat.not_odd_iff_even.mp (fun ho => hS ((hodd ℓ).mp ho))
    refine Finset.induction_on (univ : Finset (Fin k)) ?_ ?_
    · exact Even.zero
    · intro a s ha ih
      rw [sum_insert ha]
      exact (hterm_even a).add ih
  have hQ_sum : (T ∩ nonSingletonChildren hRef).card =
      ∑ ℓ ∈ nonSingletonSet B, (T.filter fun j => mergeMap hRef j = ℓ).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := mergeMap hRef)
      (s := T ∩ nonSingletonChildren hRef) (t := nonSingletonSet B)
      fun j hj => (mem_filter.mp (mem_inter.mp hj).2).2
    rw [hpart]
    refine sum_congr rfl fun ℓ hℓ => congrArg Finset.card ?_
    ext j
    simp only [mem_filter, mem_inter, nonSingletonChildren, mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hℓ⟩, h2⟩⟩
  have hTQ : T.card - S.card + (S ∩ nonSingletonSet B).card =
      (T ∩ nonSingletonChildren hRef).card := by
    rw [hdiff_sum, hQ_sum]
    have hzero : ∑ ℓ : Fin k,
        ((T.filter fun j => mergeMap hRef j = ℓ).card - if ℓ ∈ S then 1 else 0) =
        ∑ ℓ ∈ nonSingletonSet B,
          ((T.filter fun j => mergeMap hRef j = ℓ).card - if ℓ ∈ S then 1 else 0) := by
      rw [← Finset.sum_filter_of_ne (p := fun ℓ => ℓ ∈ nonSingletonSet B) fun ℓ _ hne => by
        by_contra hnot; apply hne; rw [hsing ℓ hnot, Nat.sub_self]]
      simp
    rw [hzero]
    have hSns : (S ∩ nonSingletonSet B).card =
        ∑ ℓ ∈ nonSingletonSet B, if ℓ ∈ S then 1 else 0 := by
      rw [← Finset.sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext ℓ; simp [and_comm]
    rw [hSns, ← sum_add_distrib]
    exact sum_congr rfl fun ℓ _ => Nat.sub_add_cancel (hge_one ℓ)
  have hleQ : T.card - S.card ≤ (nonSingletonChildren hRef).card := by
    have : (T ∩ nonSingletonChildren hRef).card ≤ (nonSingletonChildren hRef).card :=
      card_le_card inter_subset_right
    omega
  exact ⟨hS_le_T, heven, hTQ, hleQ⟩

/-- `T ∈ 𝒯(S)` is uniquely determined by `T ∩ Q`. -/
theorem compatSubsets_inter_Q_inj {k k' : ℕ} {B' : VertexPartition U k'} {B : VertexPartition U k}
    (hRef : B'.Refines B) {S : Finset (Fin k)} {T₁ T₂ : Finset (Fin k')}
    (h1 : T₁ ∈ compatSubsets hRef S) (h2 : T₂ ∈ compatSubsets hRef S)
    (heq : T₁ ∩ nonSingletonChildren hRef = T₂ ∩ nonSingletonChildren hRef) : T₁ = T₂ := by
  ext j
  by_cases hj : j ∈ nonSingletonChildren hRef
  · have := Finset.ext_iff.mp heq j
    simpa [mem_inter, hj] using this
  · set ℓ := mergeMap hRef j
    have hℓ : ℓ ∉ nonSingletonSet B := by
      simpa [nonSingletonChildren, ℓ] using hj
    have huniq : childBlocks hRef ℓ = {j} := by
      have hcard := card_childBlocks_eq_one_of_not_mem hRef hℓ
      have hmem : j ∈ childBlocks hRef ℓ := (mem_childBlocks hRef).mpr rfl
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun j' hj' => by
        rcases Finset.card_eq_one.mp hcard with ⟨j₀, hj₀⟩
        rw [hj₀, mem_singleton] at hmem hj'
        exact hj'.trans hmem.symm⟩
    have hmem_iff (T : Finset (Fin k')) (hT : T ∈ compatSubsets hRef S) : j ∈ T ↔ ℓ ∈ S := by
      have hflt : T.filter (fun j' => mergeMap hRef j' = ℓ) = if j ∈ T then {j} else ∅ := by
        ext j'
        have hj'_iff : mergeMap hRef j' = ℓ ↔ j' = j := by
          rw [← mem_childBlocks hRef, huniq, mem_singleton]
        split_ifs with hjT
        · simp only [mem_filter, hj'_iff, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hjT, h⟩⟩
        · simp only [mem_filter, hj'_iff, notMem_empty, iff_false]
          rintro ⟨h1', rfl⟩; exact hjT h1'
      have ho := ((mem_compatSubsets hRef).mp hT ℓ).symm
      rw [hflt] at ho
      by_cases hjT : j ∈ T
      · simp only [hjT, ↓reduceIte, card_singleton, true_iff] at ho ⊢
        exact ho.mpr odd_one
      · simp only [hjT, ↓reduceIte, card_empty, false_iff] at ho ⊢
        intro hS; exact absurd (ho.mp hS) (by decide)
    rw [hmem_iff T₁ h1, hmem_iff T₂ h2]

/-- Total cardinality bound `|𝒯(S)| ≤ 2^{|Q|} ≤ 2^m`. -/
theorem card_compatSubsets_le_two_pow {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (S : Finset (Fin k)) :
    (compatSubsets hRef S).card ≤ 2 ^ nonSingletonMass B := by
  have h1 : (compatSubsets hRef S).card ≤ (nonSingletonChildren hRef).powerset.card := by
    refine Finset.card_le_card_of_injOn (fun T => T ∩ nonSingletonChildren hRef) ?_ ?_
    · intro T _; exact mem_powerset.mpr inter_subset_right
    · intro T₁ h1 T₂ h2 heq; exact compatSubsets_inter_Q_inj hRef h1 h2 heq
  rw [card_powerset] at h1
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (card_nonSingletonChildren_le_mass hRef))

/-- **Tight Property 3 of `𝒯(S)`** (block-product bound, used for both Lemma 3.7 and
unconditional Lemma 3.2):
`#{T ∈ 𝒯(S) : |T| - |S| = 2j} ≤ C(|Q|, 2j) * ∏_{ℓ ∈ S ∩ nonSingletonSet B} |childBlocks hRef ℓ|`. -/
theorem card_compatSubsets_diff_le_block_prod {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (S : Finset (Fin k)) (j : ℕ) :
    ((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card ≤
      (nonSingletonChildren hRef).card.choose (2 * j) *
        ∏ ℓ ∈ S ∩ nonSingletonSet B, (childBlocks hRef ℓ).card := by
  classical
  set Q := nonSingletonChildren hRef
  set Sn := S ∩ nonSingletonSet B
  set F := (compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j
  let target : Finset (Finset (Fin k') × (∀ ℓ : Sn, Fin k')) :=
    Q.powersetCard (2 * j) ×ˢ Fintype.piFinset (fun ℓ : Sn => childBlocks hRef ℓ.1)
  have htarget_card : target.card =
      Q.card.choose (2 * j) * ∏ ℓ ∈ Sn, (childBlocks hRef ℓ).card := by
    rw [card_product, card_powersetCard, Fintype.card_piFinset,
      Finset.prod_coe_sort Sn (fun ℓ => (childBlocks hRef ℓ).card)]
  rw [← htarget_card]
  have hpick_ex (T : Finset (Fin k')) (hT : T ∈ F) (ℓ : Sn) :
      ∃ x : Fin k', x ∈ T ∧ mergeMap hRef x = ℓ.1 := by
    have ho := ((mem_compatSubsets hRef).mp (mem_filter.mp hT).1 ℓ.1).mpr (mem_inter.mp ℓ.2).1
    have hpos : 0 < (T.filter fun x => mergeMap hRef x = ℓ.1).card := by
      rcases ho with ⟨m, hm⟩; omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  let pick' (T : Finset (Fin k')) (ℓ : Sn) : Fin k' :=
    if hT : T ∈ F then (hpick_ex T hT ℓ).choose else (mergeMap_surjective hRef ℓ.1).choose
  let imgP (T : Finset (Fin k')) : Finset (Fin k') := univ.image (pick' T)
  have hpick'_spec (T : Finset (Fin k')) (hT : T ∈ F) (ℓ : Sn) :
      pick' T ℓ ∈ T ∧ mergeMap hRef (pick' T ℓ) = ℓ.1 := by
    simp only [pick', dite_eq_left hT]
    exact (hpick_ex T hT ℓ).choose_spec
  have hpick'_inj (T : Finset (Fin k')) (hT : T ∈ F) : Function.Injective (pick' T) := by
    intro a b heq
    have ha := (hpick'_spec T hT a).2
    have hb := (hpick'_spec T hT b).2
    rw [heq] at ha
    exact Subtype.ext (ha.symm.trans hb)
  have himg_sub (T : Finset (Fin k')) (hT : T ∈ F) : imgP T ⊆ T ∩ Q := by
    intro x hx
    rcases mem_image.mp hx with ⟨ℓ, _, rfl⟩
    refine mem_inter.mpr ⟨(hpick'_spec T hT ℓ).1, ?_⟩
    simp only [Q, nonSingletonChildren, mem_filter, mem_univ, true_and, (hpick'_spec T hT ℓ).2]
    exact (mem_inter.mp ℓ.2).2
  refine Finset.card_le_card_of_injOn (fun T => ((T ∩ Q) \ imgP T, pick' T)) ?_ ?_
  · intro T hT
    have hT' : T ∈ F := hT
    change ((T ∩ Q) \ imgP T, pick' T) ∈ target
    rw [mem_product, mem_powersetCard, Fintype.mem_piFinset]
    refine ⟨⟨sdiff_subset.trans inter_subset_right, ?_⟩, fun ℓ =>
      (mem_childBlocks hRef).mpr (hpick'_spec T hT' ℓ).2⟩
    have hcard_img : (imgP T).card = (S ∩ nonSingletonSet B).card := by
      rw [Finset.card_image_of_injective _ (hpick'_inj T hT'), card_univ, Fintype.card_coe]
    have hTQ := (compatSubsets_card_sub hRef (mem_filter.mp hT').1).2.2.1
    rw [card_sdiff_of_subset (himg_sub T hT'), hcard_img, ← hTQ, (mem_filter.mp hT').2]
    omega
  · intro T₁ h1 T₂ h2 heq
    have h1' : T₁ ∈ F := h1
    have h2' : T₂ ∈ F := h2
    have hR : (T₁ ∩ Q) \ imgP T₁ = (T₂ ∩ Q) \ imgP T₂ := congrArg Prod.fst heq
    have hP : pick' T₁ = pick' T₂ := congrArg Prod.snd heq
    have himg : imgP T₁ = imgP T₂ := by simp only [imgP, hP]
    have hQeq : T₁ ∩ Q = T₂ ∩ Q := by
      rw [← Finset.union_sdiff_of_subset (himg_sub T₁ h1'),
        ← Finset.union_sdiff_of_subset (himg_sub T₂ h2'), hR, himg]
    exact compatSubsets_inter_Q_inj hRef (mem_filter.mp h1').1 (mem_filter.mp h2').1 hQeq

/-- **Property 3 of `𝒯(S)`** (`global_rectangle.tex:411-412`):
`#{T ∈ 𝒯(S) : |T| - |S| = 2j} ≤ C(m, 2j) * (max 1 m)^{|S|}` (hence `≤ C(m, 2j) * m^{|S|}`
whenever `m ≥ 1`). -/
theorem card_compatSubsets_diff_le {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (S : Finset (Fin k)) (j : ℕ) :
    ((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card ≤
      (nonSingletonMass B).choose (2 * j) * (max 1 (nonSingletonMass B)) ^ S.card := by
  refine (card_compatSubsets_diff_le_block_prod hRef S j).trans ?_
  have hQle : (nonSingletonChildren hRef).card ≤ nonSingletonMass B :=
    card_nonSingletonChildren_le_mass hRef
  have hc1 : (nonSingletonChildren hRef).card.choose (2 * j) ≤
      (nonSingletonMass B).choose (2 * j) := Nat.choose_le_choose (2 * j) hQle
  have hprod : ∏ ℓ ∈ S ∩ nonSingletonSet B, (childBlocks hRef ℓ).card ≤
      (max 1 (nonSingletonMass B)) ^ S.card := by
    calc ∏ ℓ ∈ S ∩ nonSingletonSet B, (childBlocks hRef ℓ).card
        ≤ ∏ _ℓ ∈ S ∩ nonSingletonSet B, max 1 (nonSingletonMass B) := by
          refine Finset.prod_le_prod fun ℓ hℓ => ?_
          have hle : (B.block ℓ).card ≤ nonSingletonMass B :=
            Finset.single_le_sum (f := fun x => (B.block x).card)
              (fun _ _ => Nat.zero_le _) (mem_inter.mp hℓ).2
          exact ((card_childBlocks_le_card_block hRef ℓ).trans hle).trans (le_max_right 1 _)
      _ = (max 1 (nonSingletonMass B)) ^ (S ∩ nonSingletonSet B).card := prod_const _
      _ ≤ (max 1 (nonSingletonMass B)) ^ S.card :=
          Nat.pow_le_pow_right (le_max_left 1 _) (card_le_card inter_subset_left)
  exact Nat.mul_le_mul hc1 hprod

/-- Standalone high-degree restriction bound (`global_rectangle.tex:452-465`):
if `g ∘ fromCube B' b` is `(w, 0, 1)`-decaying (`w > 0`) and `d > w` with `2 d ≤ k`, then
`W^{2d}[g ∘ fromCube B b] ≤ 2^{m + 1} * F(k', d, w)`. -/
theorem levelWeight_restrict_high_degree_le {k k' d : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (b : U → Bool)
    {w : ℝ} (hw0 : 0 < w) {g : (U → Bool) → ℝ}
    (hg : IsDecaying w 0 1 (fun z => g (fromCube B' b z)))
    (hdw : w < (d : ℝ)) (h2dk : 2 * d ≤ k) :
    Cslib.BitString.levelWeight (2 * d) (fun z => g (fromCube B b z)) ≤
      (2 : ℝ) ^ (nonSingletonMass B + 1) * decayBoundF k' d w := by
  have hkk' : k ≤ k' := card_le_of_refines hRef
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.cast_zero] at hdw
    linarith
  have hk'pos : 0 < k' := by omega
  rcases isDecaying_iff.mp hg with ⟨_, _, hgeven⟩
  set h : (Fin k → Bool) → ℝ := fun z => g (fromCube B b z)
  set g' : (Fin k' → Bool) → ℝ := fun z => g (fromCube B' b z)
  have hS_sq (S : Finset (Fin k)) :
      Cslib.BitString.fourierCoeff h S ^ 2 ≤
        (2 : ℝ) ^ nonSingletonMass B *
          ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T ^ 2 := by
    have heq : Cslib.BitString.fourierCoeff h S =
        ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T := by
      simpa only [partFourierCoeff_eq] using partFourierCoeff_restrict hRef b g S
    rw [heq]
    have hcs : (∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T) ^ 2 ≤
        ((compatSubsets hRef S).card : ℝ) *
          ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (compatSubsets hRef S)
        (fun _ => (1 : ℝ)) (fun T => Cslib.BitString.fourierCoeff g' T)
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using h1
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    exact_mod_cast card_compatSubsets_le_two_pow hRef S
  set M := nonSingletonMass B / 2
  have hsum_le : Cslib.BitString.levelWeight (2 * d) h ≤
      (2 : ℝ) ^ nonSingletonMass B *
        ∑ j ∈ range (M + 1), Cslib.BitString.levelWeight (2 * (d + j)) g' := by
    rw [Cslib.BitString.levelWeight]
    calc ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d),
            Cslib.BitString.fourierCoeff h S ^ 2
        ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d),
            (2 : ℝ) ^ nonSingletonMass B *
              ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T ^ 2 :=
          sum_le_sum fun S _ => hS_sq S
      _ = (2 : ℝ) ^ nonSingletonMass B *
            ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d),
              ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ nonSingletonMass B *
            ∑ j ∈ range (M + 1), Cslib.BitString.levelWeight (2 * (d + j)) g' := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdisj : Set.PairwiseDisjoint
              ((univ.filter fun S : Finset (Fin k) => S.card = 2 * d) : Set (Finset (Fin k)))
              (compatSubsets hRef) := fun _ _ _ _ hne => disjoint_compatSubsets hRef hne
          rw [← Finset.sum_biUnion hdisj]
          have hdisj2 : Set.PairwiseDisjoint (range (M + 1) : Set ℕ)
              (fun j => univ.filter fun T : Finset (Fin k') => T.card = 2 * (d + j)) := by
            intro a _ b _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro T h1 h2
            have ha := (mem_filter.mp h1).2; have hb := (mem_filter.mp h2).2; omega
          simp_rw [Cslib.BitString.levelWeight]
          rw [← Finset.sum_biUnion hdisj2]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
          intro T hT
          rcases mem_biUnion.mp hT with ⟨S, hS, hTS⟩
          have hScard := (mem_filter.mp hS).2
          have hprop := compatSubsets_card_sub hRef hTS
          rcases hprop.2.1 with ⟨j, hj⟩
          have hj_le : j ≤ M := by
            have := card_nonSingletonChildren_le_mass hRef
            have := hprop.2.2.2
            omega
          refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          omega
  have hgeom : ∑ j ∈ range (M + 1), Cslib.BitString.levelWeight (2 * (d + j)) g' ≤
      2 * decayBoundF k' d w := by
    have hterm (j : ℕ) : Cslib.BitString.levelWeight (2 * (d + j)) g' ≤
        (1 / 2 : ℝ) ^ j * decayBoundF k' d w := by
      by_cases hle : 2 * (d + j) ≤ k'
      · have hW := hgeven (d + j) (by omega) (by rwa [Fintype.card_fin])
        rw [Fintype.card_fin, inv_one, one_pow, one_mul] at hW
        refine hW.trans (decayBoundF_add_le hk'pos hw0 (by norm_num) fun i hi => ?_)
        rw [div_le_iff₀ (by exact_mod_cast hk'pos)]
        refine max_le ?_ ?_
        · have : 2 * (d + i + 1) ≤ k' := by omega
          have hR : (2 : ℝ) * ((d + i + 1 : ℕ) : ℝ) ≤ (k' : ℝ) := by exact_mod_cast this
          linarith
        · have hR : (2 * d : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 2 * d ≤ k' by omega)
          linarith
      · rw [Cslib.BitString.levelWeight_eq_zero_of_card_lt (by rw [Fintype.card_fin]; omega)]
        exact mul_nonneg (by positivity) (decayBoundF_nonneg hw0.le)
    have hsum2 : ∑ j ∈ range (M + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
      have htel (N : ℕ) : ∑ j ∈ range N, ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ N := by
        induction N with
        | zero => simp
        | succ r ihr => rw [sum_range_succ, ihr, pow_succ]; ring
      rw [htel]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (M + 1)]
    calc ∑ j ∈ range (M + 1), Cslib.BitString.levelWeight (2 * (d + j)) g'
        ≤ ∑ j ∈ range (M + 1), (1 / 2 : ℝ) ^ j * decayBoundF k' d w :=
          sum_le_sum fun j _ => hterm j
      _ = (∑ j ∈ range (M + 1), (1 / 2 : ℝ) ^ j) * decayBoundF k' d w := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * decayBoundF k' d w :=
          mul_le_mul_of_nonneg_right hsum2 (decayBoundF_nonneg hw0.le)
  calc Cslib.BitString.levelWeight (2 * d) h
      ≤ (2 : ℝ) ^ nonSingletonMass B *
          ∑ j ∈ range (M + 1), Cslib.BitString.levelWeight (2 * (d + j)) g' := hsum_le
    _ ≤ (2 : ℝ) ^ nonSingletonMass B * (2 * decayBoundF k' d w) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (2 : ℝ) ^ (nonSingletonMass B + 1) * decayBoundF k' d w := by rw [pow_succ]; ring

/-- Low-degree Cauchy-Schwarz restriction bound (`global_rectangle.tex:413-450`). -/
private theorem levelWeight_restrict_low_degree_le {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (b : U → Bool)
    {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 10) (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hn1 : 1 ≤ Fintype.card U)
    (hm : (nonSingletonMass B : ℝ) ≤ γ * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ))
    {g : (U → Bool) → ℝ}
    (hg : IsDecaying (η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ)) 0 1 (fun z => g (fromCube B' b z)))
    (d : ℕ) (hdw : (d : ℝ) ≤ η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ)) :
    Cslib.BitString.levelWeight (2 * d) (fun z => g (fromCube B b z)) ≤
      Real.exp γ * (max 1 (nonSingletonMass B : ℝ)) ^ (2 * d) *
        (Cslib.BitString.levelWeight (2 * d) (fun z => g (fromCube B' b z)) +
          ((2 * η + γ) / (1 - (2 * η + γ))) *
            decayBoundF k' d (η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ))) := by
  set n := Fintype.card U
  set m := nonSingletonMass B
  set h : (Fin k → Bool) → ℝ := fun z => g (fromCube B b z)
  set g' : (Fin k' → Bool) → ℝ := fun z => g (fromCube B' b z)
  set w := η * (n : ℝ) ^ (1 / 3 : ℝ)
  set M := m / 2
  set u : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hn13_le : u ≤ (n : ℝ) := by
    calc (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1R (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hkk' : k ≤ k' := card_le_of_refines hRef
  have hk_half : (n : ℝ) / 2 ≤ (k : ℝ) := by
    have hnk : (n : ℝ) ≤ (k : ℝ) + (m : ℝ) := by
      exact_mod_cast card_le_card_add_nonSingletonMass B
    have hm_half : (m : ℝ) ≤ (n : ℝ) / 2 := by nlinarith
    linarith
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero] at hk_half
    linarith
  have hk'_pos : 0 < k' := by omega
  rcases isDecaying_iff.mp hg with ⟨_, _, hgeven⟩
  have hS_bd (S : Finset (Fin k)) (hScard : S.card = 2 * d) :
      Cslib.BitString.fourierCoeff h S ^ 2 ≤
        Real.exp γ * (max 1 (m : ℝ)) ^ (2 * d) *
          ∑ T ∈ compatSubsets hRef S,
            Cslib.BitString.fourierCoeff g' T ^ 2 * u ^ (T.card - S.card) := by
    have heq : Cslib.BitString.fourierCoeff h S =
        ∑ T ∈ compatSubsets hRef S,
          (u ^ (-(((T.card - S.card : ℕ) : ℝ) / 2))) *
            (Cslib.BitString.fourierCoeff g' T *
              u ^ (((T.card - S.card : ℕ) : ℝ) / 2)) := by
      have hr : Cslib.BitString.fourierCoeff h S =
          ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T := by
        simpa only [partFourierCoeff_eq] using partFourierCoeff_restrict hRef b g S
      rw [hr]
      refine sum_congr rfl fun T _ => ?_
      have hc : u ^ (-(((T.card - S.card : ℕ) : ℝ) / 2)) *
          u ^ (((T.card - S.card : ℕ) : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero]
      calc Cslib.BitString.fourierCoeff g' T
          = 1 * Cslib.BitString.fourierCoeff g' T := (one_mul _).symm
        _ = (u ^ (-(((T.card - S.card : ℕ) : ℝ) / 2)) *
              u ^ (((T.card - S.card : ℕ) : ℝ) / 2)) *
              Cslib.BitString.fourierCoeff g' T := by rw [← hc]
        _ = _ := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (compatSubsets hRef S)
      (fun T => u ^ (-(((T.card - S.card : ℕ) : ℝ) / 2)))
      (fun T => Cslib.BitString.fourierCoeff g' T *
        u ^ (((T.card - S.card : ℕ) : ℝ) / 2))
    rw [← heq] at hcs
    have hsq_pos (T : Finset (Fin k')) :
        (Cslib.BitString.fourierCoeff g' T * u ^ (((T.card - S.card : ℕ) : ℝ) / 2)) ^ 2 =
          Cslib.BitString.fourierCoeff g' T ^ 2 * u ^ (T.card - S.card) := by
      rw [mul_pow]
      congr 1
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu_pos.le,
        show ((T.card - S.card : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((T.card - S.card : ℕ) : ℝ) by
          push_cast; ring,
        Real.rpow_natCast]
    have hsq_neg (T : Finset (Fin k')) :
        (u ^ (-(((T.card - S.card : ℕ) : ℝ) / 2))) ^ 2 = (u⁻¹) ^ (T.card - S.card) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu_pos.le,
        show -(((T.card - S.card : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) =
            -((T.card - S.card : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hu_pos.le, Real.rpow_natCast, inv_pow]
    simp_rw [hsq_pos, hsq_neg] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by positivity))
    have hfib : ∑ T ∈ compatSubsets hRef S, (u⁻¹) ^ (T.card - S.card) =
        ∑ j ∈ range (M + 1),
          (((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card : ℝ) *
            (u⁻¹) ^ (2 * j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => (T.card - S.card) / 2)
        (t := range (M + 1)) fun T hT => by
          have hle := (compatSubsets_card_sub hRef hT).2.2.2.trans
            (card_nonSingletonChildren_le_mass hRef)
          exact mem_range.mpr (by omega)]
      refine sum_congr rfl fun j _ => ?_
      have hfeq : (compatSubsets hRef S).filter (fun T => (T.card - S.card) / 2 = j) =
          (compatSubsets hRef S).filter (fun T => T.card - S.card = 2 * j) := by
        ext T; simp only [mem_filter]
        refine and_congr_right fun hT => ?_
        rcases (compatSubsets_card_sub hRef hT).2.1 with ⟨r, hr⟩
        omega
      rw [hfeq, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2]
    rw [hfib]
    have hcard_bd (j : ℕ) :
        (((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card : ℝ) ≤
          (m.choose (2 * j) : ℝ) * (max 1 (m : ℝ)) ^ (2 * d) := by
      have hnat : ((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card ≤
          m.choose (2 * j) * (max 1 m) ^ (2 * d) := by
        calc ((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card
            ≤ m.choose (2 * j) * (max 1 m) ^ S.card := card_compatSubsets_diff_le hRef S j
          _ = m.choose (2 * j) * (max 1 m) ^ (2 * d) := by rw [hScard]
      have hR : (((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card : ℝ) ≤
          (m.choose (2 * j) : ℝ) * ((max 1 m : ℕ) : ℝ) ^ (2 * d) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_max, Nat.cast_one] using hR
    calc ∑ j ∈ range (M + 1),
            (((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card : ℝ) *
              (u⁻¹) ^ (2 * j)
        ≤ ∑ j ∈ range (M + 1),
            ((m.choose (2 * j) : ℝ) * (max 1 (m : ℝ)) ^ (2 * d)) * (u⁻¹) ^ (2 * j) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcard_bd j) (by positivity)
      _ = (max 1 (m : ℝ)) ^ (2 * d) *
            ∑ j ∈ range (M + 1), (m.choose (2 * j) : ℝ) * (u⁻¹) ^ (2 * j) := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => by ring
      _ ≤ (max 1 (m : ℝ)) ^ (2 * d) * (1 + u⁻¹) ^ m := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [add_comm 1 _, add_pow]
          have hinj : ∑ j ∈ range (M + 1), (m.choose (2 * j) : ℝ) * (u⁻¹) ^ (2 * j) =
              ∑ i ∈ (range (M + 1)).image (fun j => 2 * j),
                (u⁻¹) ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ) := by
            rw [Finset.sum_image (fun _ _ _ _ heq => by omega)]
            refine sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
          rw [hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => by
              rcases mem_image.mp hi with ⟨j, hj, rfl⟩
              exact mem_range.mpr (by have := mem_range.mp hj; omega))
            fun _ _ _ => by positivity
      _ ≤ Real.exp γ * (max 1 (m : ℝ)) ^ (2 * d) := by
          rw [mul_comm (Real.exp γ)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (1 + u⁻¹) ^ m
              ≤ (Real.exp (u⁻¹)) ^ m :=
                pow_le_pow_left₀ (by positivity)
                  (by linarith [Real.add_one_le_exp (u⁻¹)]) m
            _ = Real.exp ((m : ℝ) * u⁻¹) := (Real.exp_nat_mul _ m).symm
            _ ≤ Real.exp γ := by
                refine Real.exp_le_exp.mpr ?_
                rw [← div_eq_mul_inv, div_le_iff₀ hu_pos]; exact hm
  rw [Cslib.BitString.levelWeight]
  have hagg : ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d),
        Cslib.BitString.fourierCoeff h S ^ 2 ≤
      Real.exp γ * (max 1 (m : ℝ)) ^ (2 * d) *
        ∑ j ∈ range (M + 1),
          u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g' := by
    calc ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d),
            Cslib.BitString.fourierCoeff h S ^ 2
        ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d),
            Real.exp γ * (max 1 (m : ℝ)) ^ (2 * d) *
              ∑ T ∈ compatSubsets hRef S,
                Cslib.BitString.fourierCoeff g' T ^ 2 * u ^ (T.card - 2 * d) :=
          sum_le_sum fun S hS => by
            have hc := (mem_filter.mp hS).2
            simpa only [hc] using hS_bd S hc
      _ = Real.exp γ * (max 1 (m : ℝ)) ^ (2 * d) *
            ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d),
              ∑ T ∈ compatSubsets hRef S,
                Cslib.BitString.fourierCoeff g' T ^ 2 * u ^ (T.card - 2 * d) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp γ * (max 1 (m : ℝ)) ^ (2 * d) *
            ∑ j ∈ range (M + 1),
              u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g' := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdisj : Set.PairwiseDisjoint
              ((univ.filter fun S : Finset (Fin k) => S.card = 2 * d) : Set (Finset (Fin k)))
              (compatSubsets hRef) := fun _ _ _ _ hne => disjoint_compatSubsets hRef hne
          rw [← Finset.sum_biUnion hdisj]
          have hdisj2 : Set.PairwiseDisjoint (range (M + 1) : Set ℕ)
              (fun j => univ.filter fun T : Finset (Fin k') => T.card = 2 * (d + j)) := by
            intro a _ b _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro T h1 h2
            have ha := (mem_filter.mp h1).2; have hb := (mem_filter.mp h2).2; omega
          have hrhs_rew : ∑ j ∈ range (M + 1),
                u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g' =
              ∑ T ∈ (range (M + 1)).biUnion
                  (fun j => univ.filter fun T : Finset (Fin k') => T.card = 2 * (d + j)),
                Cslib.BitString.fourierCoeff g' T ^ 2 * u ^ (T.card - 2 * d) := by
            rw [Finset.sum_biUnion hdisj2]
            refine sum_congr rfl fun j _ => ?_
            rw [Cslib.BitString.levelWeight, Finset.mul_sum]
            refine sum_congr rfl fun T hT => ?_
            have hcard := (mem_filter.mp hT).2
            rw [show T.card - 2 * d = 2 * j by omega, mul_comm]
          rw [hrhs_rew]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro T hT
          rcases mem_biUnion.mp hT with ⟨S, hS, hTS⟩
          have hScard := (mem_filter.mp hS).2
          have hprop := compatSubsets_card_sub hRef hTS
          rcases hprop.2.1 with ⟨j, hj⟩
          have hj_le : j ≤ M := by
            have := hprop.2.2.2.trans (card_nonSingletonChildren_le_mass hRef)
            omega
          refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          omega
  refine hagg.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsp : range (M + 1) = insert 0 (Icc 1 M) := by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsp, sum_insert (by simp)]
  simp only [mul_zero, pow_zero, one_mul, add_zero]
  refine add_le_add le_rfl ?_
  set r : ℝ := 2 * η + γ
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by simp only [r]; linarith
  have hterm_j (j : ℕ) (hj : j ∈ Icc 1 M) :
      u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g' ≤
        r ^ j * decayBoundF k' d w := by
    rcases mem_Icc.mp hj with ⟨hj1, hjM⟩
    by_cases hle : 2 * (d + j) ≤ k'
    · have hW := hgeven (d + j) (by omega) (by rwa [Fintype.card_fin])
      rw [Fintype.card_fin, inv_one, one_pow, one_mul] at hW
      have hFstep : decayBoundF k' (d + j) w ≤
          (r * u ^ (-(2 : ℝ))) ^ j * decayBoundF k' d w :=
        decayBoundF_add_le hk'_pos (by positivity : 0 < w)
          (by positivity : 0 ≤ r * u ^ (-(2 : ℝ))) fun i hi => by
          have hk'_ge : (n : ℝ) / 2 ≤ (k' : ℝ) := hk_half.trans (by exact_mod_cast hkk')
          have hj_bd : ((i + 1 : ℕ) : ℝ) ≤ (γ / 2) * u := by
            have : 2 * (i + 1) ≤ m := by omega
            have hR : (2 : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
            linarith
          have hmax : max ((d + i + 1 : ℕ) : ℝ) w ≤ (η + γ / 2) * u := by
            refine max_le ?_ (by simp only [w, u]; nlinarith)
            push_cast at hj_bd ⊢; linarith
          have hn23 : u / (n : ℝ) = u ^ (-(2 : ℝ)) := by
            simp only [u]
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos,
              ← Real.rpow_mul hn_pos.le]
            congr 1; norm_num
          calc max ((d + i + 1 : ℕ) : ℝ) w / (k' : ℝ)
              ≤ ((η + γ / 2) * u) / ((n : ℝ) / 2) :=
                div_le_div₀ (by positivity) hmax (by positivity) hk'_ge
            _ = r * (u / (n : ℝ)) := by simp only [r]; ring
            _ = r * u ^ (-(2 : ℝ)) := by rw [hn23]
      have hcancel : u ^ (2 * j) * (u ^ (-(2 : ℝ))) ^ j = 1 := by
        rw [pow_mul, ← mul_pow]
        have : u ^ 2 * u ^ (-(2 : ℝ)) = 1 := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; norm_num
        rw [this, one_pow]
      calc u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g'
          ≤ u ^ (2 * j) * ((r * u ^ (-(2 : ℝ))) ^ j * decayBoundF k' d w) :=
            mul_le_mul_of_nonneg_left (hW.trans hFstep) (by positivity)
        _ = r ^ j * (u ^ (2 * j) * (u ^ (-(2 : ℝ))) ^ j) * decayBoundF k' d w := by
            rw [mul_pow]; ring
        _ = r ^ j * decayBoundF k' d w := by rw [hcancel, mul_one]
    · rw [Cslib.BitString.levelWeight_eq_zero_of_card_lt (by rw [Fintype.card_fin]; omega),
        mul_zero]
      exact mul_nonneg (by positivity) (decayBoundF_nonneg (by positivity))
  have hgeom_r : ∑ j ∈ Icc 1 M, r ^ j ≤ r / (1 - r) := by
    have htel (N : ℕ) : (1 - r) * ∑ j ∈ Icc 1 N, r ^ j = r - r ^ (N + 1) := by
      induction N with
      | zero => simp
      | succ t iht =>
        have hsp2 : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hsp2, sum_insert (by simp), mul_add, iht, pow_succ]; ring
    rw [le_div_iff₀ (by linarith), mul_comm, htel M]
    linarith [pow_nonneg hr0.le (M + 1)]
  calc ∑ j ∈ Icc 1 M, u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g'
      ≤ ∑ j ∈ Icc 1 M, r ^ j * decayBoundF k' d w := sum_le_sum hterm_j
    _ = (∑ j ∈ Icc 1 M, r ^ j) * decayBoundF k' d w := (Finset.sum_mul _ _ _).symm
    _ ≤ (r / (1 - r)) * decayBoundF k' d w :=
        mul_le_mul_of_nonneg_right hgeom_r (decayBoundF_nonneg (by positivity))

/-- **Lemma 3.7** (`global_rectangle.tex:363-470`, `lem:override-constraint`):
if `B'` refines `B`, `γ, η ∈ (0, 1/10)`, the non-singleton mass satisfies `m ≤ γ n^{1/3}`,
`n` satisfies the asymptotic threshold `2^{(γ + 1) / η} ≤ 2 γ² n^{2/3}`, and `g` on `V^{B', b}` is
`(η n^{1/3}, 0, 1)`-decaying, then its restriction `h = g|_{V^{B, b}}` is
`(4 η γ² k, 8 η + 2 γ, 1)`-decaying. -/
theorem override_constraint {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (b : U → Bool)
    {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 10) (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hn1 : 1 ≤ Fintype.card U)
    (hm : (nonSingletonMass B : ℝ) ≤ γ * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ))
    (hn_large : (2 : ℝ) ^ ((γ + 1) / η) ≤ 2 * γ ^ 2 * (Fintype.card U : ℝ) ^ (2 / 3 : ℝ))
    {g : (U → Bool) → ℝ}
    (hg : IsDecaying (η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ)) 0 1 (fun z => g (fromCube B' b z))) :
    IsDecaying (4 * η * γ ^ 2 * (k : ℝ)) (8 * η + 2 * γ) 1 (fun z => g (fromCube B b z)) := by
  set n := Fintype.card U
  set m := nonSingletonMass B
  set h : (Fin k → Bool) → ℝ := fun z => g (fromCube B b z)
  set g' : (Fin k' → Bool) → ℝ := fun z => g (fromCube B' b z)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn13_pos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hn13_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hn1R (by norm_num)
  have hn13_le : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1R (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hkk' : k ≤ k' := card_le_of_refines hRef
  have hk_half : (n : ℝ) / 2 ≤ (k : ℝ) := by
    have hnk : (n : ℝ) ≤ (k : ℝ) + (m : ℝ) := by
      exact_mod_cast card_le_card_add_nonSingletonMass B
    have hm_half : (m : ℝ) ≤ (n : ℝ) / 2 := by nlinarith
    linarith
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero] at hk_half
    linarith
  have h1_lt_2g : 1 < 2 * γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ ((γ + 1) / η) :=
      Real.one_lt_rpow (by norm_num) (by positivity)
    linarith
  rcases isDecaying_iff.mp hg with ⟨hg0, hgodd, hgeven⟩
  have hodd_g (S : Finset (Fin k')) (ho : Odd S.card) : Cslib.BitString.fourierCoeff g' S = 0 := by
    rcases ho with ⟨r, hr⟩
    have hlv := hgodd (r + 1) (by omega)
    have hfc := Cslib.BitString.fourierCoeff_levelPart (2 * (r + 1) - 1) g' S
    rw [hlv] at hfc
    have h0 : Cslib.BitString.fourierCoeff (0 : (Fin k' → Bool) → ℝ) S = 0 := by
      simp [Cslib.BitString.fourierCoeff]
    rw [h0] at hfc
    have hcard : S.card = 2 * (r + 1) - 1 := by omega
    simpa [hcard] using hfc.symm
  have hcase1 (d : ℕ) (hdw : (d : ℝ) ≤ η * (n : ℝ) ^ (1 / 3 : ℝ)) :=
    levelWeight_restrict_low_degree_le hRef b hγ0 hγ1 hη0 hη1 hn1 hm hg d hdw
  -- Verify all three conditions of `IsDecaying (4 η γ² k) (8 η + 2 γ) 1 h`
  rw [isDecaying_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `ĥ(∅)² ≤ 8 η + 2 γ`
    have hc0 := hcase1 0 (by rw [Nat.cast_zero]; positivity)
    rw [mul_zero, pow_zero, mul_one, decayBoundF_zero, mul_one,
      Cslib.BitString.levelWeight_zero, ← Cslib.BitString.fourierCoeff_empty,
      Cslib.BitString.levelWeight_zero, ← Cslib.BitString.fourierCoeff_empty] at hc0
    have hg0_eq : Cslib.BitString.fourierCoeff g' ∅ ^ 2 = 0 :=
      le_antisymm hg0 (sq_nonneg _)
    rw [hg0_eq, zero_add] at hc0
    have hexp_le : Real.exp γ ≤ 6 / 5 := by
      have h1 : Real.exp γ ≤ (1 - γ)⁻¹ := by
        have hle := Real.add_one_le_exp (-γ)
        have hpos : 0 < 1 - γ := by linarith
        rw [Real.exp_neg] at hle
        rw [le_inv_comm₀ (Real.exp_pos γ) hpos]
        linarith
      have h2 : (1 - γ)⁻¹ ≤ 6 / 5 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      exact h1.trans h2
    have hdenom : (7 : ℝ) / 10 ≤ 1 - (2 * η + γ) := by linarith
    have hdiv : (2 * η + γ) / (1 - (2 * η + γ)) ≤ (10 / 7 : ℝ) * (2 * η + γ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc Cslib.BitString.fourierCoeff h ∅ ^ 2
        ≤ Real.exp γ * ((2 * η + γ) / (1 - (2 * η + γ))) := hc0
      _ ≤ (6 / 5 : ℝ) * ((10 / 7 : ℝ) * (2 * η + γ)) :=
          mul_le_mul hexp_le hdiv (by positivity) (by norm_num)
      _ ≤ 8 * η + 2 * γ := by linarith
  · -- (2) odd levels vanish
    intro d hd
    funext z
    rw [Cslib.BitString.levelPart]
    refine sum_eq_zero fun S hS => ?_
    have hcard : S.card = 2 * d - 1 := (mem_filter.mp hS).2
    have hoddS : Odd S.card := by rw [hcard]; exact ⟨d - 1, by omega⟩
    have hzero : Cslib.BitString.fourierCoeff h S = 0 := by
      have heq : Cslib.BitString.fourierCoeff h S =
          ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T := by
        simpa only [partFourierCoeff_eq] using partFourierCoeff_restrict hRef b g S
      rw [heq]
      refine sum_eq_zero fun T hT => hodd_g T ?_
      have hprop := compatSubsets_card_sub hRef hT
      rcases hprop.2.1 with ⟨r, hr⟩
      rcases hoddS with ⟨s, hs⟩
      exact ⟨s + r, by omega⟩
    rw [hzero, zero_mul]
  · -- (3) even levels `1 ≤ d`, `2d ≤ k`
    intro d hd1 h2dk
    rw [Fintype.card_fin, inv_one, one_pow, one_mul]
    rw [Fintype.card_fin] at h2dk
    by_cases hdw : (d : ℝ) ≤ η * (n : ℝ) ^ (1 / 3 : ℝ)
    · have hc1 := hcase1 d hdw
      have hW_g : Cslib.BitString.levelWeight (2 * d) g' ≤
          decayBoundF k' d (η * (n : ℝ) ^ (1 / 3 : ℝ)) := by
        have h := hgeven d hd1 (by rw [Fintype.card_fin]; omega)
        simpa only [Fintype.card_fin, inv_one, one_pow, one_mul] using h
      have hexp_le : Real.exp γ ≤ 6 / 5 := by
        have h1 : Real.exp γ ≤ (1 - γ)⁻¹ := by
          have hle := Real.add_one_le_exp (-γ)
          rw [Real.exp_neg] at hle
          rw [le_inv_comm₀ (Real.exp_pos γ) (by linarith)]
          linarith
        exact h1.trans (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
      have hconst : Real.exp γ * (1 + (2 * η + γ) / (1 - (2 * η + γ))) ≤ 2 := by
        have hne : 1 - (2 * η + γ) ≠ 0 := by linarith
        have hrew : 1 + (2 * η + γ) / (1 - (2 * η + γ)) = (1 - (2 * η + γ))⁻¹ := by
          field_simp; ring
        rw [hrew]
        have hinv : (1 - (2 * η + γ))⁻¹ ≤ 10 / 7 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        calc Real.exp γ * (1 - (2 * η + γ))⁻¹
            ≤ (6 / 5 : ℝ) * (10 / 7 : ℝ) :=
              mul_le_mul hexp_le hinv (inv_nonneg.mpr (by linarith)) (by norm_num)
          _ ≤ 2 := by norm_num
      have hfactor : 2 * (max 1 (m : ℝ)) ^ (2 * d) ≤
          (2 * γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ d := by
        have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
        have hbase : (max 1 (m : ℝ)) ^ 2 ≤ max 1 (γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) := by
          rcases le_total 1 (m : ℝ) with h1m | hm1
          · rw [max_eq_right h1m]
            refine le_trans ?_ (le_max_right 1 _)
            calc (m : ℝ) ^ 2 ≤ (γ * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
              _ = γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
                  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2,
                    ← Real.rpow_mul hn_pos.le]
                  congr 2; norm_num
          · rw [max_eq_left hm1, one_pow]; exact le_max_left 1 _
        have h2max : 2 * max 1 (γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) ≤
            2 * γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
          have hge1 : 1 ≤ γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
            have h10 : (10 : ℝ) ≤ (γ + 1) / η := by
              rw [le_div_iff₀ hη0]; linarith
            have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ ((γ + 1) / η) := by
              calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
                _ ≤ (2 : ℝ) ^ ((γ + 1) / η) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            linarith
          rw [max_eq_right hge1]; ring_nf; rfl
        calc 2 * (max 1 (m : ℝ)) ^ (2 * d)
            ≤ (2 : ℝ) ^ d * ((max 1 (m : ℝ)) ^ 2) ^ d := by
              rw [← pow_mul]; exact mul_le_mul_of_nonneg_right h2d (by positivity)
          _ ≤ (2 : ℝ) ^ d * (max 1 (γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ))) ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by positivity)
          _ = (2 * max 1 (γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ))) ^ d := (mul_pow _ _ _).symm
          _ ≤ (2 * γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ d :=
              pow_le_pow_left₀ (by positivity) h2max d
      have hprod_w : (2 * γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) * (η * (n : ℝ) ^ (1 / 3 : ℝ)) =
          2 * η * γ ^ 2 * (n : ℝ) := by
        have hn1 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        calc (2 * γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) * (η * (n : ℝ) ^ (1 / 3 : ℝ))
            = 2 * η * γ ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
          _ = 2 * η * γ ^ 2 * (n : ℝ) := by rw [hn1]
      have hF_le : (2 * γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ d *
            decayBoundF k' d (η * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
          decayBoundF k d (4 * η * γ ^ 2 * (k : ℝ)) := by
        have hstep := decayBoundF_mul_w_ge (n := k') (d := d)
          (w := η * (n : ℝ) ^ (1 / 3 : ℝ)) (t := 2 * γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ))
          (by positivity) h1_lt_2g.le
        rw [min_eq_left hdw, Real.rpow_natCast, hprod_w] at hstep
        refine hstep.trans ?_
        calc decayBoundF k' d (2 * η * γ ^ 2 * (n : ℝ))
            ≤ decayBoundF k' d (4 * η * γ ^ 2 * (k : ℝ)) :=
              decayBoundF_mono_w (by positivity) (by nlinarith [mul_pos hη0 (sq_pos_of_pos hγ0)])
          _ ≤ decayBoundF k d (4 * η * γ ^ 2 * (k : ℝ)) :=
              decayBoundF_anti_n hk_pos hkk' (by positivity)
      calc Cslib.BitString.levelWeight (2 * d) h
          ≤ Real.exp γ * (max 1 (m : ℝ)) ^ (2 * d) *
              (Cslib.BitString.levelWeight (2 * d) g' +
                ((2 * η + γ) / (1 - (2 * η + γ))) *
                  decayBoundF k' d (η * (n : ℝ) ^ (1 / 3 : ℝ))) := hc1
        _ ≤ Real.exp γ * (max 1 (m : ℝ)) ^ (2 * d) *
              ((1 + (2 * η + γ) / (1 - (2 * η + γ))) *
                decayBoundF k' d (η * (n : ℝ) ^ (1 / 3 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
        _ = (Real.exp γ * (1 + (2 * η + γ) / (1 - (2 * η + γ)))) *
              (max 1 (m : ℝ)) ^ (2 * d) * decayBoundF k' d (η * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ ≤ 2 * (max 1 (m : ℝ)) ^ (2 * d) * decayBoundF k' d (η * (n : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hconst (by positivity))
              (decayBoundF_nonneg (by positivity))
        _ ≤ (2 * γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ d *
              decayBoundF k' d (η * (n : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hfactor (decayBoundF_nonneg (by positivity))
        _ ≤ decayBoundF k d (4 * η * γ ^ 2 * (k : ℝ)) := hF_le
    · push Not at hdw
      have hhi := levelWeight_restrict_high_degree_le hRef b (by positivity) hg hdw h2dk
      set w := η * (n : ℝ) ^ (1 / 3 : ℝ)
      have hw_pos : 0 < w := by positivity
      set t : ℝ := (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / w)
      have ht1 : 1 ≤ t := Real.one_le_rpow (by norm_num) (by positivity)
      have h2m_eq : (2 : ℝ) ^ (m + 1) = t ^ min (d : ℝ) w := by
        rw [min_eq_right hdw.le]
        simp only [t]
        rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hw_pos.ne', Real.rpow_natCast]
      have ht_le : t ≤ (2 : ℝ) ^ ((γ + 1) / η) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [div_le_div_iff₀ hw_pos hη0]
        simp only [w]
        push_cast
        nlinarith [hm, hn13_ge1]
      have htw_le : t * w ≤ 4 * η * γ ^ 2 * (k : ℝ) := by
        have hn1 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        calc t * w
            ≤ (2 : ℝ) ^ ((γ + 1) / η) * (η * (n : ℝ) ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right ht_le hw_pos.le
          _ ≤ (2 * γ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) * (η * (n : ℝ) ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right hn_large hw_pos.le
          _ = 2 * η * γ ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
          _ = 2 * η * γ ^ 2 * (n : ℝ) := by rw [hn1]
          _ ≤ 4 * η * γ ^ 2 * (k : ℝ) := by nlinarith [mul_pos hη0 (sq_pos_of_pos hγ0)]
      calc Cslib.BitString.levelWeight (2 * d) h
          ≤ (2 : ℝ) ^ (m + 1) * decayBoundF k' d w := hhi
        _ = t ^ min (d : ℝ) w * decayBoundF k' d w := by rw [h2m_eq]
        _ ≤ decayBoundF k' d (t * w) := decayBoundF_mul_w_ge hw_pos ht1
        _ ≤ decayBoundF k' d (4 * η * γ ^ 2 * (k : ℝ)) :=
            decayBoundF_mono_w (by positivity) htw_le
        _ ≤ decayBoundF k d (4 * η * γ ^ 2 * (k : ℝ)) :=
            decayBoundF_anti_n hk_pos hkk' (by positivity)

end PartitionUnrefinement

end Papers.arxiv_2503_23404
