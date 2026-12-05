module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2501_07646.NoExampleCriteria

/-!
# Non-Vacuity Witnesses and Non-Triggerability for Section 5.1 Criteria

Matching non-vacuity witnesses (`IsMatchingSubstructure`,
`noExampleCriterion_min_nonvacuous_matching_fin5`,
`noExampleCriterion_right_nonvacuous_matching_fin5`, `matchingWitness6x6`), the sharp `(1, 1)`
boundary witness (`noExampleCriterion_one_one_boundary`), and explicit non-triggerability proofs
for unrestricted `IsValid` via `oddRightWitness` (`exists_even_valid_card_eq_add_one_div_two`,
`exists_even_valid_card_eq_min_div_two`, `exists_even_valid_card_eq_right_div_two`,
`not_exists_noExampleCriterion_min_of_isValid`, `not_exists_noExampleCriterion_right_of_isValid`,
`not_exists_dfsSearchOutputs_min_of_isValid`, `not_exists_dfsSearchOutputs_right_of_isValid`),
following Section 5.1 of Manisha Garg and Igor Mineyev, *"On zero-divisors and units in group
rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Matching non-vacuity and boundary witnesses**:
  `Papers.arxiv_2501_07646.IsMatchingSubstructure`,
  `Papers.arxiv_2501_07646.isMatchingSubstructure_def`,
  `Papers.arxiv_2501_07646.isDecreasingCondition_isMatchingSubstructure`,
  `Papers.arxiv_2501_07646.card_cells_le_two_of_isMatchingSubstructure_fin5`,
  `Papers.arxiv_2501_07646.matchingWitness6x6`,
  `Papers.arxiv_2501_07646.card_cells_matchingWitness6x6`,
  `Papers.arxiv_2501_07646.isMatchingSubstructure_matchingWitness6x6`,
  `Papers.arxiv_2501_07646.noExampleCriterion_min_nonvacuous_matching_fin5`,
  `Papers.arxiv_2501_07646.noExampleCriterion_right_nonvacuous_matching_fin5`,
  `Papers.arxiv_2501_07646.noExampleCriterion_one_one_boundary`.
- **Unrestricted `IsValid` non-triggerability**:
  `Papers.arxiv_2501_07646.exists_even_valid_card_eq_add_one_div_two`,
  `Papers.arxiv_2501_07646.exists_even_valid_card_eq_min_div_two`,
  `Papers.arxiv_2501_07646.exists_even_valid_card_eq_right_div_two`,
  `Papers.arxiv_2501_07646.not_exists_noExampleCriterion_min_of_isValid`,
  `Papers.arxiv_2501_07646.not_exists_noExampleCriterion_right_of_isValid`,
  `Papers.arxiv_2501_07646.not_exists_dfsSearchOutputs_min_of_isValid`,
  `Papers.arxiv_2501_07646.not_exists_dfsSearchOutputs_right_of_isValid`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 5.1 (lines 1739--1754, line 1761): `IsMatchingSubstructure`,
    `noExampleCriterion_min_nonvacuous_matching_fin5`,
    `noExampleCriterion_right_nonvacuous_matching_fin5`, `noExampleCriterion_one_one_boundary`,
    `not_exists_noExampleCriterion_min_of_isValid`,
    `not_exists_noExampleCriterion_right_of_isValid`.

## Source discrepancies

- See `NoExampleCriteria.lean` for the sharp `(1, 1)` (`h = 0`) boundary case witnessed by
  `noExampleCriterion_one_one_boundary`.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

section NoExampleWitnesses

/-- Decreasing matching condition on `ProductSubstructure A B`: a valid `2`-cell subpartition
whose cells have pairwise disjoint `A`- and `B`-projections. -/
def IsMatchingSubstructure {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : ProductSubstructure A B) : Prop :=
  P.IsEven ∧ P.IsValid ∧
    (P.cells : Set (Finset (A × B))).Pairwise fun C D ↦
      Disjoint (C.image Prod.fst) (D.image Prod.fst) ∧
        Disjoint (C.image Prod.snd) (D.image Prod.snd)

/-- Unfolding lemma for `IsMatchingSubstructure`. -/
lemma isMatchingSubstructure_def {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : ProductSubstructure A B) :
    IsMatchingSubstructure P =
      (P.IsEven ∧ P.IsValid ∧
        (P.cells : Set (Finset (A × B))).Pairwise fun C D ↦
          Disjoint (C.image Prod.fst) (D.image Prod.fst) ∧
            Disjoint (C.image Prod.snd) (D.image Prod.snd)) := by rfl

/-- `IsMatchingSubstructure` is a decreasing condition on `ProductSubstructure A B`. -/
theorem isDecreasingCondition_isMatchingSubstructure {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    IsDecreasingCondition (A := A) (B := B) IsMatchingSubstructure :=
  isDecreasingCondition_iff.mpr fun _ _ hle h ↦ ⟨h.1.mono hle, h.2.1.mono hle, h.2.2.mono hle⟩

/-- On `Fin 5 × Fin 5`, every `IsMatchingSubstructure` has height at most `h = 2` (`2 * h < 5`). -/
theorem card_cells_le_two_of_isMatchingSubstructure_fin5
    {P : ProductSubstructure (Fin 5) (Fin 5)} (hP : IsMatchingSubstructure P) :
    P.cells.card ≤ 2 := by
  have hsum : ∑ C ∈ P.cells, (C.image Prod.fst).card = 2 * P.cells.card := by
    have hterm : ∀ C ∈ P.cells, (C.image Prod.fst).card = 2 := fun C hC ↦ by
      have hinj : Set.InjOn Prod.fst (C : Set (Fin 5 × Fin 5)) := fun _ h1 _ h2 heq ↦
        by_contra fun hne ↦ (P.disjointVertex hC h1 h2 hne).1 heq
      rw [Finset.card_image_of_injOn hinj, hP.1 C hC]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisj : (P.cells : Set (Finset (Fin 5 × Fin 5))).PairwiseDisjoint
      (fun C ↦ C.image Prod.fst) := fun C hC D hD hne ↦ (hP.2.2 hC hD hne).1
  have hle : (P.cells.biUnion fun C ↦ C.image Prod.fst).card ≤ 5 := by
    simpa [Fintype.card_fin] using
      Finset.card_le_univ (P.cells.biUnion fun C ↦ C.image Prod.fst)
  rw [Finset.card_biUnion hdisj, hsum] at hle; omega

/-- Concrete `3`-cell valid matching subpartition on `Fin 6 × Fin 6` showing that for *partial*
substructure extensions under `IsMatchingSubstructure`, `2 * h < min m n` (`2 * 2 < min 5 5`)
does not prevent partial `3`-cell matchings on `Fin 6 × Fin 6`, whereas full even-or-odd
`IsMatchingSubstructure` partitions are ruled out by `noExampleCriterion_min`. -/
def matchingWitness6x6 : ProductSubstructure (Fin 6) (Fin 6) where
  cells := {{(0, 0), (1, 1)}, {(2, 2), (3, 3)}, {(4, 4), (5, 5)}}
  pairwiseDisjoint X hX Y hY hne := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  nonempty_of_mem C hC := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> simp
  disjointVertex C hC := by
    rw [isDisjointVertexCell_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> decide

/-- `matchingWitness6x6` has `3` cells. -/
theorem card_cells_matchingWitness6x6 : matchingWitness6x6.cells.card = 3 := by decide

/-- `matchingWitness6x6` satisfies `IsMatchingSubstructure` (hence is valid and even). -/
theorem isMatchingSubstructure_matchingWitness6x6 :
    IsMatchingSubstructure matchingWitness6x6 := by
  have heven : matchingWitness6x6.IsEven := fun C hC ↦ by
    simp only [matchingWitness6x6, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> decide
  have hpair : (matchingWitness6x6.cells : Set (Finset (Fin 6 × Fin 6))).Pairwise fun C D ↦
      Disjoint (C.image Prod.fst) (D.image Prod.fst) ∧
        Disjoint (C.image Prod.snd) (D.image Prod.snd) := fun X hX Y hY hne ↦ by
    simp only [matchingWitness6x6, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  exact ⟨heven, isValid_of_matching heven hpair, hpair⟩

private lemma isMatchingSubstructure_subpartitionIso {k l : ℕ}
    {P₁ P₂ : ProductSubstructure (Fin k) (Fin l)}
    (hiso : P₁.SubpartitionIso P₂) (h : IsMatchingSubstructure P₁) :
    IsMatchingSubstructure P₂ := by
  rw [ProductSubstructure.subpartitionIso_iff] at hiso
  obtain ⟨σ, τ, rfl⟩ := hiso
  refine ⟨(P₁.isEven_mapEquiv_iff σ τ).mpr h.1, (P₁.isValid_mapEquiv_iff σ τ).mpr h.2.1, ?_⟩
  intro C' hC' D' hD' hne'
  rw [Finset.mem_coe, ProductSubstructure.mem_cells_mapEquiv_iff] at hC' hD'
  let e := σ.symm.prodCongr τ.symm
  have hne : e.finsetCongr C' ≠ e.finsetCongr D' := fun eq ↦ hne' (e.finsetCongr.injective eq)
  have hp := h.2.2 hC' hD' hne
  refine ⟨Finset.disjoint_left.mpr fun a haC haD ↦ ?_,
    Finset.disjoint_left.mpr fun b hbC hbD ↦ ?_⟩
  · rcases Finset.mem_image.mp haC with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp haD with ⟨p₂, hp₂, hpeq⟩
    have ha1 : σ.symm p₁.1 ∈ (e.finsetCongr C').image Prod.fst :=
      Finset.mem_image.mpr
        ⟨e p₁, (mem_finsetCongr_iff e).mpr ((Equiv.symm_apply_apply e p₁).symm ▸ hp₁), rfl⟩
    have ha2 : σ.symm p₁.1 ∈ (e.finsetCongr D').image Prod.fst :=
      Finset.mem_image.mpr
        ⟨e p₂, (mem_finsetCongr_iff e).mpr ((Equiv.symm_apply_apply e p₂).symm ▸ hp₂),
          by simp [e, hpeq]⟩
    exact Finset.disjoint_left.mp hp.1 ha1 ha2
  · rcases Finset.mem_image.mp hbC with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hbD with ⟨p₂, hp₂, hpeq⟩
    have hb1 : τ.symm p₁.2 ∈ (e.finsetCongr C').image Prod.snd :=
      Finset.mem_image.mpr
        ⟨e p₁, (mem_finsetCongr_iff e).mpr ((Equiv.symm_apply_apply e p₁).symm ▸ hp₁), rfl⟩
    have hb2 : τ.symm p₁.2 ∈ (e.finsetCongr D').image Prod.snd :=
      Finset.mem_image.mpr
        ⟨e p₂, (mem_finsetCongr_iff e).mpr ((Equiv.symm_apply_apply e p₂).symm ▸ hp₂),
          by simp [e, hpeq]⟩
    exact Finset.disjoint_left.mp hp.2 hb1 hb2

private lemma isMatchingSubstructure_of_embedCoords {k l k' l' : ℕ} (hk : k ≤ k') (hl : l ≤ l')
    {P : ProductSubstructure (Fin k) (Fin l)} (h : IsMatchingSubstructure (P.embedCoords hk hl)) :
    IsMatchingSubstructure P := by
  refine ⟨isEven_of_embedCoords h.1, isValid_of_embedCoords hk hl h.2.1, ?_⟩
  intro C hC D hD hne
  let f := prodCastLE hk hl
  have hC' := (mem_cells_embedCoords_iff hk hl).mpr ⟨C, hC, rfl⟩
  have hD' := (mem_cells_embedCoords_iff hk hl).mpr ⟨D, hD, rfl⟩
  have hne' : C.map f ≠ D.map f := fun heq ↦ hne (Finset.map_injective f heq)
  have hp := h.2.2 hC' hD' hne'
  refine ⟨Finset.disjoint_left.mpr fun a haC haD ↦ ?_,
    Finset.disjoint_left.mpr fun b hbC hbD ↦ ?_⟩
  · rcases Finset.mem_image.mp haC with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp haD with ⟨p₂, hp₂, hpeq⟩
    have ha1 : Fin.castLE hk p₁.1 ∈ (C.map f).image Prod.fst :=
      Finset.mem_image.mpr ⟨f p₁, Finset.mem_map.mpr ⟨p₁, hp₁, rfl⟩,
        congrArg Prod.fst (prodCastLE_apply hk hl p₁)⟩
    have ha2 : Fin.castLE hk p₁.1 ∈ (D.map f).image Prod.fst :=
      Finset.mem_image.mpr ⟨f p₂, Finset.mem_map.mpr ⟨p₂, hp₂, rfl⟩,
        (congrArg Prod.fst (prodCastLE_apply hk hl p₂)).trans (congrArg (Fin.castLE hk) hpeq)⟩
    exact Finset.disjoint_left.mp hp.1 ha1 ha2
  · rcases Finset.mem_image.mp hbC with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hbD with ⟨p₂, hp₂, hpeq⟩
    have hb1 : Fin.castLE hl p₁.2 ∈ (C.map f).image Prod.snd :=
      Finset.mem_image.mpr ⟨f p₁, Finset.mem_map.mpr ⟨p₁, hp₁, rfl⟩,
        congrArg Prod.snd (prodCastLE_apply hk hl p₁)⟩
    have hb2 : Fin.castLE hl p₁.2 ∈ (D.map f).image Prod.snd :=
      Finset.mem_image.mpr ⟨f p₂, Finset.mem_map.mpr ⟨p₂, hp₂, rfl⟩,
        (congrArg Prod.snd (prodCastLE_apply hk hl p₂)).trans (congrArg (Fin.castLE hl) hpeq)⟩
    exact Finset.disjoint_left.mp hp.2 hb1 hb2

private def matchingWitness5x5 : ProductSubstructure (Fin 5) (Fin 5) where
  cells := {{(0, 0), (1, 1)}, {(2, 2), (3, 3)}}
  pairwiseDisjoint X hX Y hY hne := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> first | exact (hne rfl).elim | decide
  nonempty_of_mem C hC := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> simp
  disjointVertex C hC := by
    rw [isDisjointVertexCell_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> decide

/-- Non-vacuity witness for `noExampleCriterion_min` and
`noExampleCriterion_min_of_dfsSearchOutputs` at `(m, n, h) = (5, 5, 2)` using
`Φ := IsMatchingSubstructure`: all criterion hypotheses hold jointly on `Fin 5 × Fin 5`, the height
bound `2` is attained (`matchingWitness5x5`), and no full even-or-odd structure of size `(m', n')`
(`5 ≤ m'`, `5 ≤ n'`) has matching `2`-cells. -/
theorem noExampleCriterion_min_nonvacuous_matching_fin5 :
    (∀ P : ProductSubstructure (Fin 5) (Fin 5), IsMatchingSubstructure P → P.cells.card ≤ 2) ∧
    (∀ v ∈ dfsSearchOutputs 5 5, IsMatchingSubstructure v.1 → v.1.cells.card ≤ 2) ∧
    (∃ P : ProductSubstructure (Fin 5) (Fin 5), IsMatchingSubstructure P ∧ P.cells.card = 2) ∧
    2 * 2 < min 5 5 ∧
    ∀ {m' n' : ℕ}, 5 ≤ m' → 5 ≤ n' →
      ¬ ∃ P' : ProductSubstructure (Fin m') (Fin n'),
        P'.IsFullPartition ∧ P'.IsEvenOrOdd ∧ IsMatchingSubstructure P'.twoCellSubstructure := by
  have hmax : ∀ P : ProductSubstructure (Fin 5) (Fin 5),
      IsMatchingSubstructure P → P.cells.card ≤ 2 :=
    fun _ hP ↦ card_cells_le_two_of_isMatchingSubstructure_fin5 hP
  have hdfs : ∀ v ∈ dfsSearchOutputs 5 5, IsMatchingSubstructure v.1 → v.1.cells.card ≤ 2 :=
    fun v _ hv ↦ hmax v.1 hv
  have heven5 : matchingWitness5x5.IsEven := fun C hC ↦ by
    simp only [matchingWitness5x5, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> decide
  have hpair5 : (matchingWitness5x5.cells : Set (Finset (Fin 5 × Fin 5))).Pairwise fun C D ↦
      Disjoint (C.image Prod.fst) (D.image Prod.fst) ∧
        Disjoint (C.image Prod.snd) (D.image Prod.snd) := fun X hX Y hY hne ↦ by
    simp only [matchingWitness5x5, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> first | exact (hne rfl).elim | decide
  have hw5 : IsMatchingSubstructure matchingWitness5x5 :=
    ⟨heven5, isValid_of_matching heven5 hpair5, hpair5⟩
  refine ⟨hmax, hdfs, ⟨matchingWitness5x5, hw5, by decide⟩, by decide, ?_⟩
  exact noExampleCriterion_min_of_dfsSearchOutputs (fun {_ _} P ↦ IsMatchingSubstructure P)
    (fun h ↦ ⟨h.1, h.2.1⟩)
    (fun hle h ↦ (isDecreasingCondition_iff.mp isDecreasingCondition_isMatchingSubstructure) hle h)
    (fun hiso h ↦ isMatchingSubstructure_subpartitionIso hiso h)
    (fun {k l k' l'} hk hl {P} h ↦ isMatchingSubstructure_of_embedCoords hk hl h)
    (by decide) (by decide) hdfs (by decide)

/-- Non-vacuity witness for `noExampleCriterion_right` and
`noExampleCriterion_right_of_dfsSearchOutputs` at `(m, n, h) = (5, 5, 2)` using
`Φ := IsMatchingSubstructure`. -/
theorem noExampleCriterion_right_nonvacuous_matching_fin5 :
    (∀ P : ProductSubstructure (Fin 5) (Fin 5), IsMatchingSubstructure P → P.cells.card ≤ 2) ∧
    (∀ v ∈ dfsSearchOutputs 5 5, IsMatchingSubstructure v.1 → v.1.cells.card ≤ 2) ∧
    2 * 2 < 5 ∧
    ∀ {n' : ℕ}, 5 ≤ n' →
      ¬ ∃ P' : ProductSubstructure (Fin 5) (Fin n'),
        P'.IsFullPartition ∧ P'.IsEvenOrOdd ∧ IsMatchingSubstructure P'.twoCellSubstructure := by
  obtain ⟨hmax, hdfs, _, _, _⟩ := noExampleCriterion_min_nonvacuous_matching_fin5
  refine ⟨hmax, hdfs, by decide, ?_⟩
  exact noExampleCriterion_right_of_dfsSearchOutputs (fun {_ _} P ↦ IsMatchingSubstructure P)
    (fun h ↦ ⟨h.1, h.2.1⟩)
    (fun hle h ↦ (isDecreasingCondition_iff.mp isDecreasingCondition_isMatchingSubstructure) hle h)
    (fun hiso h ↦ isMatchingSubstructure_subpartitionIso hiso h)
    (fun {k l k' l'} hk hl {P} h ↦ isMatchingSubstructure_of_embedCoords hk hl h)
    (by decide) (by decide) hdfs (by decide)

/-- Sharp `(1, 1)` boundary witness for Section 5.1 (`main.tex:1747--1752`): on `Fin 1 × Fin 1`,
the maximum height is `h = 0` and `2 * 0 < min 1 1` holds, yet `HasCounterexampleOfType 1 1`
holds via `singletonOddPartition`, showing why `2 ≤ m ∧ 2 ≤ n` in `noExampleCriterion_min` and
`2 ≤ n` in `noExampleCriterion_right` are necessary. -/
theorem noExampleCriterion_one_one_boundary :
    (∀ P : ProductSubstructure (Fin 1) (Fin 1), P.IsEven → P.IsValid → P.cells.card ≤ 0) ∧
    2 * 0 < min 1 1 ∧ 2 * 0 < 1 ∧ HasCounterexampleOfType 1 1 := by
  refine ⟨fun P heven _ ↦ Nat.le_zero.mpr (Finset.card_eq_zero.mpr ?_), by decide, by decide,
    hasCounterexampleOfType_one_one⟩
  by_contra hne
  obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 := P.card_cell_le_card_left hC
  have h2 := heven C hC
  rw [Fintype.card_fin] at h1
  omega

private lemma egirth_eq_top_of_bipartite_at_most_one_hub {V : Type*} (G : SimpleGraph V)
    (side : V → Bool) (v₀ : V)
    (hbip : ∀ ⦃u v : V⦄, G.Adj u v → side u ≠ side v)
    (huniq : ∀ ⦃u w₁ w₂ : V⦄, side u = false → u ≠ v₀ → G.Adj u w₁ → G.Adj u w₂ → w₁ = w₂) :
    G.egirth = ⊤ := by
  classical
  have hno {x : V} (hx : side x = true) (w : G.Walk x x) (hw : w.IsCycle) : False := by
    have hside : ∀ k ≤ w.length, side (w.getVert k) = decide (k % 2 = 0) := fun k hk ↦ by
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        have hadj := w.adj_getVert_succ (by omega : k < w.length)
        have hne := hbip hadj
        have ihk := ih (by omega)
        cases h1 : side (w.getVert k) <;> cases h2 : side (w.getVert (k + 1))
        · exact absurd (h1.trans h2.symm) hne
        · have hk0 : decide (k % 2 = 0) = false := ihk.symm.trans h1
          rw [decide_eq_false_iff_not] at hk0
          simp [show (k + 1) % 2 = 0 by omega]
        · have hk0 : decide (k % 2 = 0) = true := ihk.symm.trans h1
          rw [decide_eq_true_eq] at hk0
          simp [show (k + 1) % 2 ≠ 0 by omega]
        · exact absurd (h1.trans h2.symm) hne
    have hlen3 := hw.three_le_length
    have hlen4 : 4 ≤ w.length := by
      by_contra hlt; have hw3 : w.length = 3 := by omega
      have hs := hside 3 (by omega)
      have hv : w.getVert 3 = x := by rw [← hw3, w.getVert_length]
      rw [hv, hx] at hs; simp at hs
    have h13 : w.getVert 1 ≠ w.getVert 3 := fun heq ↦ by
      have h := hw.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq; omega
    by_cases hy1 : w.getVert 1 = v₀
    · have hy3 : w.getVert 3 ≠ v₀ := fun h ↦ h13 (hy1.trans h.symm)
      have hs3 : side (w.getVert 3) = false := by simpa using hside 3 (by omega)
      have heq := huniq hs3 hy3 (w.adj_getVert_succ (by omega : 2 < w.length)).symm
        (w.adj_getVert_succ (by omega : 3 < w.length))
      have h := hw.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq
      omega
    · have hs1 : side (w.getVert 1) = false := by simpa using hside 1 (by omega)
      have heq := huniq hs1 hy1 (w.adj_getVert_succ (by omega : 0 < w.length)).symm
        (w.adj_getVert_succ (by omega : 1 < w.length))
      have heq' : w.getVert 2 = w.getVert w.length :=
        heq.symm.trans (w.getVert_zero.trans w.getVert_length.symm)
      have h := hw.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ heq'
      omega
  rw [egirth_eq_top]; intro x w hw
  rcases hx : side x
  · have hlen := hw.three_le_length
    rcases w with _ | @⟨_, y, _, hxy, w₁⟩; · simp at hlen
    have hy : side y = true := by
      cases hy' : side y
      · exact (hbip hxy (hx.trans hy'.symm)).elim
      · rfl
    exact hno hy ((SimpleGraph.Walk.cons hxy w₁).rotate y (by simp)) (hw.rotate (by simp))
  · exact hno hx w hw

private def oddRightBLeft (n i : ℕ) : ℕ :=
  if n % 2 = 1 ∧ 0 < i then 2 * i - 1 else 2 * i

private lemma oddRightBLeft_strictMono {n i j : ℕ} (hij : i < j) :
    oddRightBLeft n i < oddRightBLeft n j := by
  dsimp only [oddRightBLeft]; split_ifs <;> omega

private lemma oddRightBLeft_succ_lt {n i : ℕ} (hn : 2 ≤ n) (hi : i < (n + 1) / 2) :
    oddRightBLeft n i + 1 < n := by
  dsimp only [oddRightBLeft]; split_ifs <;> omega

private def oddRightCell {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin ((n + 1) / 2)) :
    Finset (Fin m × Fin n) :=
  {(⟨0, by omega⟩, ⟨oddRightBLeft n i.val, by
      have := oddRightBLeft_succ_lt hn i.isLt; omega⟩),
   (⟨1, by omega⟩, ⟨oddRightBLeft n i.val + 1, oddRightBLeft_succ_lt hn i.isLt⟩)}

private lemma mem_oddRightCell_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (i : Fin ((n + 1) / 2)) (p : Fin m × Fin n) :
    p ∈ oddRightCell hm hn i ↔
      (p.1.val = 0 ∧ p.2.val = oddRightBLeft n i.val) ∨
      (p.1.val = 1 ∧ p.2.val = oddRightBLeft n i.val + 1) := by
  simp only [oddRightCell, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]

private lemma oddRightCell_inj {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Function.Injective (oddRightCell (m := m) (n := n) hm hn) := by
  intro i j heq
  have hb := oddRightBLeft_succ_lt hn i.isLt
  have hmem : (⟨0, by omega⟩, ⟨oddRightBLeft n i.val, by omega⟩) ∈
      oddRightCell (m := m) (n := n) hm hn j := by
    rw [← heq]; exact (mem_oddRightCell_iff hm hn i _).mpr (.inl ⟨rfl, rfl⟩)
  rw [mem_oddRightCell_iff] at hmem
  rcases hmem with ⟨_, hb⟩ | ⟨h01, _⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact (oddRightBLeft_strictMono (n := n) h).ne hb
    · exact (oddRightBLeft_strictMono (n := n) h).ne hb.symm
  · dsimp only at h01; omega

private def oddRightWitness {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ProductSubstructure (Fin m) (Fin n) where
  cells := (Finset.univ : Finset (Fin ((n + 1) / 2))).image (oddRightCell hm hn)
  pairwiseDisjoint X hX Y hY hne := by
    rw [Finset.mem_coe, Finset.mem_image] at hX hY
    rcases hX with ⟨i, _, rfl⟩; rcases hY with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg _ h)
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
    change p ∈ oddRightCell hm hn i at hp1; change p ∈ oddRightCell hm hn j at hp2
    rw [mem_oddRightCell_iff] at hp1 hp2
    rcases hp1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hp2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · apply hij (Fin.ext _); by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact (oddRightBLeft_strictMono (n := n) hlt).ne (by omega)
      · exact (oddRightBLeft_strictMono (n := n) hlt).ne (by omega)
    · omega
    · omega
    · apply hij (Fin.ext _); by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact (oddRightBLeft_strictMono (n := n) hlt).ne (by omega)
      · exact (oddRightBLeft_strictMono (n := n) hlt).ne (by omega)
  nonempty_of_mem C hC := by
    rw [Finset.mem_image] at hC; rcases hC with ⟨i, _, rfl⟩
    have hb := oddRightBLeft_succ_lt hn i.isLt
    exact ⟨(⟨0, by omega⟩, ⟨oddRightBLeft n i.val, by omega⟩),
      (mem_oddRightCell_iff hm hn i _).mpr (.inl ⟨rfl, rfl⟩)⟩
  disjointVertex C hC := by
    rw [Finset.mem_image] at hC; rcases hC with ⟨i, _, rfl⟩
    refine isDisjointVertexCell_pair (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

private lemma oddRightWitness_isEven {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (oddRightWitness hm hn).IsEven := fun C hC ↦ by
  change C ∈ Finset.image (oddRightCell hm hn) Finset.univ at hC
  rw [Finset.mem_image] at hC; rcases hC with ⟨i, _, rfl⟩
  refine Finset.card_pair ?_
  intro h
  have h1 := congrArg (fun x : Fin m × Fin n ↦ x.1.val) h
  dsimp only at h1; omega

private lemma card_cells_oddRightWitness {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (oddRightWitness hm hn).cells.card = (n + 1) / 2 := by
  change (Finset.image (oddRightCell (m := m) (n := n) hm hn) Finset.univ).card = (n + 1) / 2
  rw [Finset.card_image_of_injective _ (oddRightCell_inj hm hn), Finset.card_fin]

private lemma oddRightBLeft_not_both_in_out {n i₁ i₂ : ℕ}
    (h : oddRightBLeft n i₁ + 1 = oddRightBLeft n i₂) : oddRightBLeft n i₂ = 1 := by
  dsimp only [oddRightBLeft] at h ⊢; split_ifs at h ⊢ <;> omega

private lemma oddRightWitness_isValid {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (oddRightWitness hm hn).IsValid := by
  let P := oddRightWitness hm hn
  have hcell_iff {a a' : Fin m} {b b' : Fin n} {C : Finset (Fin m × Fin n)}
      (hC : C ∈ P.cells) (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')) :
      (a.val = 0 ∧ a'.val = 1 ∧
        ∃ i : Fin ((n + 1) / 2), b.val = oddRightBLeft n i.val ∧ b'.val = b.val + 1) ∨
      (a.val = 1 ∧ a'.val = 0 ∧
        ∃ i : Fin ((n + 1) / 2), b'.val = oddRightBLeft n i.val ∧ b.val = b'.val + 1) := by
    change C ∈ Finset.image (oddRightCell hm hn) Finset.univ at hC
    rw [Finset.mem_image] at hC; rcases hC with ⟨i, _, rfl⟩
    rw [mem_oddRightCell_iff] at h1 h2
    dsimp only at h1 h2
    rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact (hne (Prod.ext (Fin.ext (ha1.trans ha2.symm)) (Fin.ext (hb1.trans hb2.symm)))).elim
    · exact .inl ⟨ha1, ha2, i, hb1, by omega⟩
    · exact .inr ⟨ha1, ha2, i, hb2, by omega⟩
    · exact (hne (Prod.ext (Fin.ext (ha1.trans ha2.symm)) (Fin.ext (hb1.trans hb2.symm)))).elim
  have hadjA {a a' : Fin m} : P.undirHorizGraphA.Adj a a' ↔
      (a.val = 0 ∧ a'.val = 1) ∨ (a.val = 1 ∧ a'.val = 0) := by
    constructor
    · rintro ⟨b, b', C, hC, _, h1, h2, hne⟩
      rcases hcell_iff hC h1 h2 hne with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      exacts [.inl ⟨h1, h2⟩, .inr ⟨h1, h2⟩]
    · have hm0 : oddRightCell (m := m) (n := n) hm hn ⟨0, by omega⟩ ∈ P.cells :=
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hb0 := oddRightBLeft_succ_lt hn (i := 0) (by omega)
      rintro (⟨ha, ha'⟩ | ⟨ha, ha'⟩)
      · exact ⟨⟨oddRightBLeft n 0, by omega⟩, ⟨oddRightBLeft n 0 + 1, hb0⟩, _, hm0,
          oddRightWitness_isEven hm hn _ hm0,
          (mem_oddRightCell_iff hm hn _ _).mpr (.inl ⟨ha, rfl⟩),
          (mem_oddRightCell_iff hm hn _ _).mpr (.inr ⟨ha', rfl⟩),
          fun h ↦ by simp [Fin.ext_iff, ha, ha'] at h⟩
      · exact ⟨⟨oddRightBLeft n 0 + 1, hb0⟩, ⟨oddRightBLeft n 0, by omega⟩, _, hm0,
          oddRightWitness_isEven hm hn _ hm0,
          (mem_oddRightCell_iff hm hn _ _).mpr (.inr ⟨ha, rfl⟩),
          (mem_oddRightCell_iff hm hn _ _).mpr (.inl ⟨ha', rfl⟩),
          fun h ↦ by simp [Fin.ext_iff, ha, ha'] at h⟩
  have hadjB {b b' : Fin n} : P.undirHorizGraphB.Adj b b' ↔
      (∃ i : Fin ((n + 1) / 2), b.val = oddRightBLeft n i.val ∧ b'.val = b.val + 1) ∨
      (∃ i : Fin ((n + 1) / 2), b'.val = oddRightBLeft n i.val ∧ b.val = b'.val + 1) := by
    constructor
    · rintro ⟨a, a', C, hC, _, h1, h2, hne⟩
      rcases hcell_iff hC h1 h2 hne with ⟨_, _, hi⟩ | ⟨_, _, hi⟩
      exacts [.inl hi, .inr hi]
    · rintro (⟨i, hbi, hbb'⟩ | ⟨i, hb'i, hb'b⟩)
      · have hm_i : oddRightCell (m := m) (n := n) hm hn i ∈ P.cells :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, _, hm_i, oddRightWitness_isEven hm hn _ hm_i,
          (mem_oddRightCell_iff hm hn i _).mpr (.inl ⟨rfl, hbi⟩),
          (mem_oddRightCell_iff hm hn i _).mpr (.inr ⟨rfl, by dsimp only; omega⟩),
          fun h ↦ by simp [Fin.ext_iff] at h⟩
      · have hm_i : oddRightCell (m := m) (n := n) hm hn i ∈ P.cells :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, _, hm_i, oddRightWitness_isEven hm hn _ hm_i,
          (mem_oddRightCell_iff hm hn i _).mpr (.inr ⟨rfl, by dsimp only; omega⟩),
          (mem_oddRightCell_iff hm hn i _).mpr (.inl ⟨rfl, hb'i⟩),
          fun h ↦ by simp [Fin.ext_iff] at h⟩
  let dA : Digraph (Fin m) := ⟨fun a a' ↦ a.val = 0 ∧ a'.val = 1⟩
  let dB : Digraph (Fin n) :=
    ⟨fun b b' ↦ ∃ i : Fin ((n + 1) / 2), b.val = oddRightBLeft n i.val ∧ b'.val = b.val + 1⟩
  let O : P.Orientation :=
    { horizA := dA
      horizB := dB
      isOrientationA := by
        rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
        refine ⟨by ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
            iff_false, not_and]; rintro ⟨h1, h2⟩ ⟨h3, h4⟩; omega, by
          ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, hadjA]
          simp [dA, and_comm]⟩
      isOrientationB := by
        rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
        refine ⟨by ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
            iff_false, not_and]; rintro ⟨_, _, h1⟩ ⟨_, _, h2⟩; omega, by
          ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, hadjB]
          simp [dB, and_comm]⟩
      compat C hC _ a a' b b' h1 h2 hne := by
        rcases hcell_iff hC h1 h2 hne with ⟨ha, ha', hi⟩ | ⟨ha, ha', hi⟩
        · exact .inl ⟨⟨ha, ha'⟩, hi⟩
        · exact .inr ⟨⟨ha', ha⟩, hi⟩ }
  have huniqA_out : ∀ a a₁ a₂ : Fin m, O.horizA.Adj a a₁ → O.horizA.Adj a a₂ → a₁ = a₂ :=
    fun _ _ _ h1 h2 ↦ Fin.ext (h1.2.trans h2.2.symm)
  have huniqA_in : ∀ a a₁ a₂ : Fin m, O.horizA.Adj a₁ a → O.horizA.Adj a₂ a → a₁ = a₂ :=
    fun _ _ _ h1 h2 ↦ Fin.ext (h1.1.trans h2.1.symm)
  have huniqB_out : ∀ b b₁ b₂ : Fin n, O.horizB.Adj b b₁ → O.horizB.Adj b b₂ → b₁ = b₂ :=
    fun _ _ _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Fin.ext (h1.trans h2.symm)
  have huniqB_in : ∀ b b₁ b₂ : Fin n, O.horizB.Adj b₁ b → O.horizB.Adj b₂ b → b₁ = b₂ :=
    fun _ _ _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Fin.ext (by omega)
  have hnf : O.HasNoFold :=
    ⟨fun a a₁ a₂ _ _ ha₁ ha₂ _ ↦ huniqA_out a a₁ a₂ ha₁ ha₂,
     fun a a₁ a₂ _ _ ha₁ ha₂ _ ↦ huniqA_in a a₁ a₂ ha₁ ha₂,
     fun b b₁ b₂ _ _ hb₁ hb₂ _ ↦ huniqB_out b b₁ b₂ hb₁ hb₂,
     fun b b₁ b₂ _ _ hb₁ hb₂ _ ↦ huniqB_in b b₁ b₂ hb₁ hb₂⟩
  have hegA : P.undirHorizGraphA.egirth = ⊤ :=
    egirth_eq_top_of_deg_le_one fun a a₁ a₂ h1 h2 ↦ by
      rw [hadjA] at h1 h2; rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact Fin.ext (by omega)
  have hegB : P.undirHorizGraphB.egirth = ⊤ :=
    egirth_eq_top_of_bipartite_unique _ (fun b : Fin n ↦ decide (b.val % 2 = 1))
      (fun u v huv ↦ by
        rw [hadjB] at huv; rcases huv with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
          simp only [ne_eq, decide_eq_decide] <;> omega)
      (fun u w₁ w₂ hu h1 h2 ↦ by
        have hu0 : u.val % 2 = 0 := by simpa using hu
        rw [hadjB] at h1 h2
        rcases h1 with ⟨i₁, hi₁, hw₁⟩ | ⟨j₁, hj₁, hw₁⟩ <;>
          rcases h2 with ⟨i₂, hi₂, hw₂⟩ | ⟨j₂, hj₂, hw₂⟩
        · exact Fin.ext (by omega)
        · have h1eq : oddRightBLeft n j₂.val + 1 = oddRightBLeft n i₁.val := by omega
          have h1 := oddRightBLeft_not_both_in_out h1eq
          omega
        · have h1eq : oddRightBLeft n j₁.val + 1 = oddRightBLeft n i₂.val := by omega
          have h1 := oddRightBLeft_not_both_in_out h1eq
          omega
        · exact Fin.ext (by omega))
  have hegML : O.middleLink.egirth = ⊤ := by
    refine egirth_eq_top_of_bipartite_at_most_one_hub _
      (fun x ↦ match x with | Sum.inl _ => false | Sum.inr _ => true)
      (Sum.inl (Sum.inr ⟨1, by omega⟩))
      (by rintro (v₁ | m₁) (v₂ | m₂) h <;> simp at h ⊢) ?_
    rintro (v | _) (v₁ | ⟨c₁, d₁⟩) (v₂ | ⟨c₂, d₂⟩) hfalse hne h₁ h₂
    · exact h₁.elim
    · exact h₁.elim
    · exact h₂.elim
    · rcases v with a | b <;> rcases d₁ with _ | _ <;> rcases d₂ with _ | _ <;>
        simp only [ProductSubstructure.Orientation.middleLink_adj_inl_inr,
          ProductSubstructure.Orientation.middleAdj_inl_outDir,
          ProductSubstructure.Orientation.middleAdj_inl_inDir,
          ProductSubstructure.Orientation.middleAdj_inr_outDir,
          ProductSubstructure.Orientation.middleAdj_inr_inDir] at h₁ h₂
      · obtain ⟨a₁, _, ha₁, rfl⟩ := h₁; obtain ⟨a₂, _, ha₂, rfl⟩ := h₂
        obtain rfl := huniqA_in a a₁ a₂ ha₁ ha₂; rfl
      · obtain ⟨a₁, _, ha₁, _⟩ := h₁; obtain ⟨a₂, _, ha₂, _⟩ := h₂
        have h1 : a.val = 1 := ha₁.2; have h0 : a.val = 0 := ha₂.1; omega
      · obtain ⟨a₁, _, ha₁, _⟩ := h₁; obtain ⟨a₂, _, ha₂, _⟩ := h₂
        have h0 : a.val = 0 := ha₁.1; have h1 : a.val = 1 := ha₂.2; omega
      · obtain ⟨a₁, _, ha₁, rfl⟩ := h₁; obtain ⟨a₂, _, ha₂, rfl⟩ := h₂
        obtain rfl := huniqA_out a a₁ a₂ ha₁ ha₂; rfl
      · obtain ⟨b₁, _, hb₁, rfl⟩ := h₁; obtain ⟨b₂, _, hb₂, rfl⟩ := h₂
        obtain rfl := huniqB_in b b₁ b₂ hb₁ hb₂; rfl
      · obtain ⟨b₁, _, ⟨i₁, hi₁, hb₁⟩, _⟩ := h₁; obtain ⟨b₂, _, ⟨i₂, hi₂, _⟩, _⟩ := h₂
        have h1eq : oddRightBLeft n i₁.val + 1 = oddRightBLeft n i₂.val := by omega
        have hb1 : b.val = 1 := by have := oddRightBLeft_not_both_in_out h1eq; omega
        exact (hne (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext hb1))).elim
      · obtain ⟨b₁, _, ⟨i₁, hi₁, _⟩, _⟩ := h₁; obtain ⟨b₂, _, ⟨i₂, hi₂, hb₂⟩, _⟩ := h₂
        have h1eq : oddRightBLeft n i₂.val + 1 = oddRightBLeft n i₁.val := by omega
        have hb1 : b.val = 1 := by have := oddRightBLeft_not_both_in_out h1eq; omega
        exact (hne (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext hb1))).elim
      · obtain ⟨b₁, _, hb₁, rfl⟩ := h₁; obtain ⟨b₂, _, hb₂, rfl⟩ := h₂
        obtain rfl := huniqB_out b b₁ b₂ hb₁ hb₂; rfl
    all_goals exact Bool.noConfusion hfalse
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨O, hnf, .inl ?_⟩
  rw [ProductSubstructure.Orientation.hasGirthPair_def, O.ugirth_horizAB, hegA, hegB, halfGirth_def,
    hegML, ENat.toENNReal_top, ENNReal.top_div_of_ne_top (by simp)]
  simp

/-- For all `m ≥ 2` and `n ≥ 2`, there exists a valid `2`-cell subpartition on `Fin m × Fin n`
with `(n + 1) / 2` cells (`n ≤ 2 * cells.card`). -/
theorem exists_even_valid_card_eq_add_one_div_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ P : ProductSubstructure (Fin m) (Fin n),
      P.IsEven ∧ P.IsValid ∧ P.cells.card = (n + 1) / 2 :=
  ⟨oddRightWitness hm hn, oddRightWitness_isEven hm hn, oddRightWitness_isValid hm hn,
    card_cells_oddRightWitness hm hn⟩

/-- For all `m, n : ℕ`, there exists a valid `2`-cell subpartition on `Fin m × Fin n` with
`min m n / 2` cells, showing why `2 * h < min m n` never triggers for unrestricted `IsValid`
when `2 ≤ m` and `2 ≤ n`. -/
theorem exists_even_valid_card_eq_min_div_two (m n : ℕ) :
    ∃ P : ProductSubstructure (Fin m) (Fin n),
      P.IsEven ∧ P.IsValid ∧ P.cells.card = min m n / 2 := by
  classical
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h0 : min m n / 2 = 0 := by omega
    refine ⟨⊥, by simp [ProductSubstructure.isEven_iff], ProductSubstructure.isValid_bot, ?_⟩
    simp [h0]
  · rcases Nat.lt_or_ge n 2 with hn | hn
    · have h0 : min m n / 2 = 0 := by omega
      refine ⟨⊥, by simp [ProductSubstructure.isEven_iff], ProductSubstructure.isValid_bot, ?_⟩
      simp [h0]
    · have hle : min m n / 2 ≤ (oddRightWitness hm hn).cells.card := by
        rw [card_cells_oddRightWitness hm hn]; omega
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle
      let Q : ProductSubstructure (Fin m) (Fin n) :=
        { cells := S
          pairwiseDisjoint := (oddRightWitness hm hn).pairwiseDisjoint.subset hS_sub
          nonempty_of_mem _ hC := (oddRightWitness hm hn).nonempty_of_mem (hS_sub hC)
          disjointVertex _ hC := (oddRightWitness hm hn).disjointVertex (hS_sub hC) }
      exact ⟨Q, (oddRightWitness_isEven hm hn).mono hS_sub,
        (oddRightWitness_isValid hm hn).mono hS_sub, hS_card⟩

/-- For all `m ≥ 2` and `n : ℕ`, there exists a valid `2`-cell subpartition on `Fin m × Fin n` with
`n / 2` cells. -/
theorem exists_even_valid_card_eq_right_div_two {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∃ P : ProductSubstructure (Fin m) (Fin n),
      P.IsEven ∧ P.IsValid ∧ P.cells.card = n / 2 := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : n / 2 = 0 := by omega
    refine ⟨⊥, by simp [ProductSubstructure.isEven_iff], ProductSubstructure.isValid_bot, ?_⟩
    simp [h0]
  · have hle : n / 2 ≤ (oddRightWitness hm hn).cells.card := by
      rw [card_cells_oddRightWitness hm hn]; omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle
    let Q : ProductSubstructure (Fin m) (Fin n) :=
      { cells := S
        pairwiseDisjoint := (oddRightWitness hm hn).pairwiseDisjoint.subset hS_sub
        nonempty_of_mem _ hC := (oddRightWitness hm hn).nonempty_of_mem (hS_sub hC)
        disjointVertex _ hC := (oddRightWitness hm hn).disjointVertex (hS_sub hC) }
    exact ⟨Q, (oddRightWitness_isEven hm hn).mono hS_sub,
      (oddRightWitness_isValid hm hn).mono hS_sub, hS_card⟩

/-- Non-triggerability of `noExampleCriterion_min` under unrestricted `IsValid`: whenever `2 ≤ m`
and `2 ≤ n`, no `h` satisfies both the cell-count bound over valid `2`-cell subpartitions and
`2 * h < min m n`. -/
theorem not_exists_noExampleCriterion_min_of_isValid {m n h : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmax : ∀ P : ProductSubstructure (Fin m) (Fin n), P.IsEven → P.IsValid → P.cells.card ≤ h) :
    ¬ (2 * h < min m n) := by
  obtain ⟨P, heven, hval, hcard⟩ := exists_even_valid_card_eq_add_one_div_two hm hn
  have hle := hmax P heven hval
  omega

/-- Non-triggerability of `noExampleCriterion_right` under unrestricted `IsValid`: whenever
`2 ≤ m` and `2 ≤ n`, no `h` satisfies both the cell-count bound over valid `2`-cell subpartitions
and `2 * h < n`. -/
theorem not_exists_noExampleCriterion_right_of_isValid {m n h : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmax : ∀ P : ProductSubstructure (Fin m) (Fin n), P.IsEven → P.IsValid → P.cells.card ≤ h) :
    ¬ (2 * h < n) := by
  obtain ⟨P, heven, hval, hcard⟩ := exists_even_valid_card_eq_add_one_div_two hm hn
  have hle := hmax P heven hval
  omega

/-- Non-triggerability of `noExampleCriterion_min` on unfiltered `dfsSearchOutputs m n`. -/
theorem not_exists_dfsSearchOutputs_min_of_isValid {m n h : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmax : ∀ v ∈ dfsSearchOutputs m n, v.1.cells.card ≤ h) : ¬ (2 * h < min m n) :=
  not_exists_noExampleCriterion_min_of_isValid hm hn (forall_dfsSearchOutputs_card_le_iff.mp hmax)

/-- Non-triggerability of `noExampleCriterion_right` on unfiltered `dfsSearchOutputs m n`. -/
theorem not_exists_dfsSearchOutputs_right_of_isValid {m n h : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmax : ∀ v ∈ dfsSearchOutputs m n, v.1.cells.card ≤ h) : ¬ (2 * h < n) :=
  not_exists_noExampleCriterion_right_of_isValid hm hn (forall_dfsSearchOutputs_card_le_iff.mp hmax)

end NoExampleWitnesses

end Papers.arxiv_2501_07646
