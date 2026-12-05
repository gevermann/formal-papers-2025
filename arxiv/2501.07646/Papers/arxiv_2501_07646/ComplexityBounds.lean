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
# Search DAG Complexity Bounds

Formalization of baseline and per-depth left-aligned candidate-count complexity bounds on the
search DAG, including used-index growth bounds (`usedLeftCount_le_two_mul_card`,
`usedRightCount_le_two_mul_card`), the sharp aligned candidate bound (`alignedCandidatesBound`),
branch-product comparison against the naive baseline
(`prod_alignedCandidatesBound_le_baseline_pow`), the polynomial `O(k^4)` bound in the small-depth
regime, and concrete `Fin 2 × Fin 2` and `Fin 3 × Fin 3` sharpness witnesses, following Section 5.3
of Manisha Garg and Igor Mineyev, *"On zero-divisors and units in group rings of torsion-free CAT(0)
groups"*, `arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Baseline and aligned candidate bounds**:
  `Papers.arxiv_2501_07646.baselineCandidates`,
  `Papers.arxiv_2501_07646.baselineCandidates_eq_card_twoCells`,
  `Papers.arxiv_2501_07646.ProductSubstructure.usedLeftCount_le_two_mul_card`,
  `Papers.arxiv_2501_07646.ProductSubstructure.usedRightCount_le_two_mul_card`,
  `Papers.arxiv_2501_07646.alignedCandidatesBound`,
  `Papers.arxiv_2501_07646.alignedCellCandidates_card_le`,
  `Papers.arxiv_2501_07646.alignedChildrenFinset_card_le`,
  `Papers.arxiv_2501_07646.searchDAGChildren_card_le`,
  `Papers.arxiv_2501_07646.alignedCandidatesBound_le_baseline`,
  `Papers.arxiv_2501_07646.prod_alignedCandidatesBound_le_baseline_pow`,
  `Papers.arxiv_2501_07646.alignedCandidatesBound_le_of_two_mul_add_two_le`.
- **Sharpness witnesses**:
  `Papers.arxiv_2501_07646.one_le_card_searchDAGChildren_root_fin2`,
  `Papers.arxiv_2501_07646.nine_lt_card_alignedCellCandidates_fin3`,
  `Papers.arxiv_2501_07646.one_lt_card_alignedCellCandidates_fin3`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 5.3 (Complexity bounds, lines 1877--1897):
    `baselineCandidates`, `usedLeftCount_le_two_mul_card`, `usedRightCount_le_two_mul_card`,
    `alignedCandidatesBound`, `alignedCellCandidates_card_le`, `alignedChildrenFinset_card_le`,
    `prod_alignedCandidatesBound_le_baseline_pow`,
    `alignedCandidatesBound_le_of_two_mul_add_two_le`.

## Source discrepancies

- Section 5.3 (lines 1882--1895) omits the `+ 2` index allowance and leading factor `2`:
  `searchDAGRoot 2 2` has `1 > 0` valid child at `k = 0`, and on `Fin 3 × Fin 3` at `k = 1`,
  `main.tex` line 1884 evaluates to `1 < 11` (and even with `+ 2` without the leading factor
  `2` evaluates to `9 < 11`). The sharp universal bound is
  `2 * choose (min (2*k + 2) m) 2 * choose (min (2*k + 2) n) 2`.
-/

public section

namespace Papers.arxiv_2501_07646

section ComplexityBounds

/-- Baseline candidate count `2 * m.choose 2 * n.choose 2` per expansion. -/
def baselineCandidates (m n : ℕ) : ℕ := 2 * m.choose 2 * n.choose 2

/-- Unfolding lemma for `baselineCandidates`. -/
lemma baselineCandidates_def (m n : ℕ) :
    baselineCandidates m n = 2 * m.choose 2 * n.choose 2 := by rfl

/-- `baselineCandidates m n` equals the total number of `2`-cells in `Fin m × Fin n`. -/
theorem baselineCandidates_eq_card_twoCells (m n : ℕ) :
    baselineCandidates m n =
      ((Finset.univ : Finset (Finset (Fin m × Fin n))).filter fun C ↦ IsKCell 2 C).card :=
  (card_twoCells m n).symm

/-- Along a sequentially left-aligned subpartition `P`, `P.usedLeftCount ≤ 2 * P.cells.card`. -/
theorem ProductSubstructure.usedLeftCount_le_two_mul_card {m n : ℕ}
    {P : ProductSubstructure (Fin m) (Fin n)} (hseq : P.IsSequentiallyLeftAligned) :
    P.usedLeftCount ≤ 2 * P.cells.card := by
  induction hseq with
  | bot => simp
  | @step P₀ _ C hdisj h2 hla ih =>
    have hnot : C ∉ P₀.cells := fun hmem ↦ by
      have hbot : C = ∅ := disjoint_self.mp (hdisj _ hmem)
      have hc : C.card = 2 := h2.2; rw [hbot, Finset.card_empty] at hc; omega
    have hcard : (P₀.addTwoCell C hdisj h2).cells.card = P₀.cells.card + 1 := by
      rw [ProductSubstructure.cells_addTwoCell, Finset.card_insert_of_notMem hnot]
    have hused : (P₀.addTwoCell C hdisj h2).usedLeftCount ≤ P₀.usedLeftCount + 2 := by
      rw [ProductSubstructure.usedLeftCount_le_iff]; intro D hD p hp
      rw [ProductSubstructure.mem_cells_addTwoCell_iff] at hD
      rcases hD with rfl | hD
      · obtain ⟨h2', halign⟩ := ProductSubstructure.isLeftAlignedCell_iff.mp hla
        rw [← halign] at hp; exact (P₀.mem_leftAlignCell_lt_add_two D h2' hp).1
      · exact (ProductSubstructure.lt_usedLeftCount_of_mem_cells hD hp).trans (by omega)
    omega

/-- Along a sequentially left-aligned subpartition `P`, `P.usedRightCount ≤ 2 * P.cells.card`. -/
theorem ProductSubstructure.usedRightCount_le_two_mul_card {m n : ℕ}
    {P : ProductSubstructure (Fin m) (Fin n)} (hseq : P.IsSequentiallyLeftAligned) :
    P.usedRightCount ≤ 2 * P.cells.card := by
  induction hseq with
  | bot => simp
  | @step P₀ _ C hdisj h2 hla ih =>
    have hnot : C ∉ P₀.cells := fun hmem ↦ by
      have hbot : C = ∅ := disjoint_self.mp (hdisj _ hmem)
      have hc : C.card = 2 := h2.2; rw [hbot, Finset.card_empty] at hc; omega
    have hcard : (P₀.addTwoCell C hdisj h2).cells.card = P₀.cells.card + 1 := by
      rw [ProductSubstructure.cells_addTwoCell, Finset.card_insert_of_notMem hnot]
    have hused : (P₀.addTwoCell C hdisj h2).usedRightCount ≤ P₀.usedRightCount + 2 := by
      rw [ProductSubstructure.usedRightCount_le_iff]; intro D hD p hp
      rw [ProductSubstructure.mem_cells_addTwoCell_iff] at hD
      rcases hD with rfl | hD
      · obtain ⟨h2', halign⟩ := ProductSubstructure.isLeftAlignedCell_iff.mp hla
        rw [← halign] at hp; exact (P₀.mem_leftAlignCell_lt_add_two D h2' hp).2
      · exact (ProductSubstructure.lt_usedRightCount_of_mem_cells hD hp).trans (by omega)
    omega

/-- Sharp aligned candidate bound `2 * (min (2 * k + 2) m).choose 2 * (min (2 * k + 2) n).choose 2`
at depth `k`. -/
def alignedCandidatesBound (m n k : ℕ) : ℕ :=
  2 * (min (2 * k + 2) m).choose 2 * (min (2 * k + 2) n).choose 2

/-- Unfolding lemma for `alignedCandidatesBound`. -/
lemma alignedCandidatesBound_def (m n k : ℕ) :
    alignedCandidatesBound m n k =
      2 * (min (2 * k + 2) m).choose 2 * (min (2 * k + 2) n).choose 2 := by rfl

/-- At depth `k = P.cells.card`, every element of `P.alignedCellCandidates` lies in
`Fin (min (2 * k + 2) m) × Fin (min (2 * k + 2) n)`, giving
`P.alignedCellCandidates.card ≤ alignedCandidatesBound m n P.cells.card`. -/
theorem alignedCellCandidates_card_le {m n : ℕ} {P : ProductSubstructure (Fin m) (Fin n)}
    (hseq : P.IsSequentiallyLeftAligned) :
    P.alignedCellCandidates.card ≤ alignedCandidatesBound m n P.cells.card := by
  classical
  let m₀ := min (2 * P.cells.card + 2) m; let n₀ := min (2 * P.cells.card + 2) n
  let hm₀ : m₀ ≤ m := min_le_right _ _; let hn₀ : n₀ ≤ n := min_le_right _ _
  let f := prodCastLE hm₀ hn₀
  let S₀ := (Finset.univ : Finset (Finset (Fin m₀ × Fin n₀))).filter fun C ↦ IsKCell 2 C
  have hS₀_card : S₀.card = alignedCandidatesBound m n P.cells.card := card_twoCells m₀ n₀
  rw [← hS₀_card]
  have hsub : P.alignedCellCandidates ⊆ S₀.map (Finset.mapEmbedding f).toEmbedding := by
    intro C' hC'; obtain ⟨C, _, h2, rfl⟩ := P.mem_alignedCellCandidates_iff.mp hC'
    have hbounds : ∀ p ∈ P.leftAlignCell C h2, p.1.val < m₀ ∧ p.2.val < n₀ := by
      intro p hp; obtain ⟨hb1, hb2⟩ := P.mem_leftAlignCell_lt_add_two C h2 hp
      have hu1 := P.usedLeftCount_le_two_mul_card hseq
      have hu2 := P.usedRightCount_le_two_mul_card hseq
      exact ⟨lt_min (by omega) p.1.isLt, lt_min (by omega) p.2.isLt⟩
    let C₀ : Finset (Fin m₀ × Fin n₀) := (P.leftAlignCell C h2).preimage f f.injective.injOn
    have hmap : C₀.map f = P.leftAlignCell C h2 := by
      ext p; simp only [C₀, Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ let ⟨h1, h2'⟩ := hbounds p hp
        ⟨(⟨p.1.val, h1⟩, ⟨p.2.val, h2'⟩), by rw [prodCastLE_mk]; exact hp, prodCastLE_mk h1 h2'⟩⟩
    have h2₀ : IsKCell 2 C₀ := by
      rw [isKCell_iff, isDisjointVertexCell_iff]
      refine ⟨fun q₁ hq₁ q₂ hq₂ hne ↦ ?_, ?_⟩
      · rw [Finset.mem_preimage] at hq₁ hq₂
        have hdv := isDisjointVertexCell_iff.mp (P.isKCell_leftAlignCell h2).1 hq₁ hq₂
          fun h ↦ hne (f.injective h)
        exact ⟨fun h ↦ hdv.1 (by simp only [f, prodCastLE_apply]
                                 exact congrArg (Fin.castLE hm₀) h),
          fun h ↦ hdv.2 (by simp only [f, prodCastLE_apply]
                            exact congrArg (Fin.castLE hn₀) h)⟩
      · rw [← Finset.card_map f, hmap]; exact (P.isKCell_leftAlignCell h2).2
    rw [Finset.mem_map]; exact ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2₀⟩, hmap⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_map _).le

/-- At depth `k = P.cells.card`, the number of valid left-aligned children of `P` is at most
`alignedCandidatesBound m n P.cells.card`. -/
theorem alignedChildrenFinset_card_le {m n : ℕ} {P : ProductSubstructure (Fin m) (Fin n)}
    (hseq : P.IsSequentiallyLeftAligned) :
    P.alignedChildrenFinset.card ≤ alignedCandidatesBound m n P.cells.card := by
  classical
  have hle : P.alignedChildrenFinset.card ≤ P.alignedCellCandidates.card := by
    rw [ProductSubstructure.alignedChildrenFinset_def]
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans Finset.card_attach.le)
  exact hle.trans (alignedCellCandidates_card_le hseq)

/-- For every search DAG vertex `u`, `(searchDAGChildren u).card ≤ alignedCandidatesBound m n
u.1.cells.card`. -/
theorem searchDAGChildren_card_le {m n : ℕ} (u : SearchDAGVertex m n) :
    (searchDAGChildren u).card ≤ alignedCandidatesBound m n u.1.cells.card := by
  classical
  have hle : (searchDAGChildren u).card ≤ u.1.alignedChildrenFinset.card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ v.1) (fun v hv ↦ ?_) fun _ _ _ _ h ↦
      SearchDAGVertex.ext h
    rw [Finset.mem_coe, mem_searchDAGChildren_iff, searchDAG_adj_iff] at hv
    exact u.1.mem_alignedChildrenFinset_iff.mpr hv
  exact hle.trans
    (alignedChildrenFinset_card_le (ProductSubstructure.isValidLeftAligned_iff.mp u.2).2)

/-- Every per-step aligned bound is at most the baseline candidate count. -/
theorem alignedCandidatesBound_le_baseline (m n k : ℕ) :
    alignedCandidatesBound m n k ≤ baselineCandidates m n := by
  rw [alignedCandidatesBound_def, baselineCandidates_def]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 2 (min_le_right _ m)))
    (Nat.choose_le_choose 2 (min_le_right _ n))

/-- Product complexity bound along a branch of length `t`:
`∏ k ∈ Finset.range t, alignedCandidatesBound m n k ≤ baselineCandidates m n ^ t`. -/
theorem prod_alignedCandidatesBound_le_baseline_pow (m n t : ℕ) :
    ∏ k ∈ Finset.range t, alignedCandidatesBound m n k ≤ baselineCandidates m n ^ t := by
  calc ∏ k ∈ Finset.range t, alignedCandidatesBound m n k
      ≤ ∏ _k ∈ Finset.range t, baselineCandidates m n :=
        Finset.prod_le_prod fun k _ ↦ alignedCandidatesBound_le_baseline m n k
    _ = baselineCandidates m n ^ t := by rw [Finset.prod_const, Finset.card_range]

/-- Polynomial `O(k^4)` bound in the small-depth regime `2 * k + 2 ≤ min m n`:
`alignedCandidatesBound m n k ≤ 2 * ((k + 1) * (2 * k + 1)) ^ 2 ≤ 8 * (k + 1) ^ 4`. -/
theorem alignedCandidatesBound_le_of_two_mul_add_two_le {m n k : ℕ}
    (hk : 2 * k + 2 ≤ min m n) :
    alignedCandidatesBound m n k ≤ 2 * ((k + 1) * (2 * k + 1)) ^ 2 ∧
      2 * ((k + 1) * (2 * k + 1)) ^ 2 ≤ 8 * (k + 1) ^ 4 := by
  have hm : min (2 * k + 2) m = 2 * k + 2 := min_eq_left (hk.trans (min_le_left m n))
  have hn : min (2 * k + 2) n = 2 * k + 2 := min_eq_left (hk.trans (min_le_right m n))
  have hch : (2 * k + 2).choose 2 = (k + 1) * (2 * k + 1) := by
    rw [Nat.choose_two_right]
    have hmul : (2 * k + 2) * (2 * k + 2 - 1) = 2 * ((k + 1) * (2 * k + 1)) := by
      have : 2 * k + 2 - 1 = 2 * k + 1 := by omega
      rw [this]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  rw [alignedCandidatesBound_def, hm, hn, hch]
  refine ⟨by nlinarith, ?_⟩
  have hle : 2 * k + 1 ≤ 2 * (k + 1) := by omega
  nlinarith [sq_nonneg ((k + 1) * (2 * k + 1)), sq_nonneg ((k + 1) * (2 * (k + 1)))]

/-- Witness for the candidate-bound discrepancy at `k = 0`: on `Fin 2 × Fin 2`, the root vertex has
`1` valid child (`{(0, 0), (1, 1)}`), strictly exceeding
`(min (2 * 0) 2).choose 2 * (min (2 * 0) 2).choose 2 = 0`. -/
theorem one_le_card_searchDAGChildren_root_fin2 :
    1 ≤ (searchDAGChildren (searchDAGRoot 2 2)).card ∧
      (min (2 * 0) 2).choose 2 * (min (2 * 0) 2).choose 2 = 0 := by
  refine ⟨Finset.card_pos.mpr ?_, by simp⟩
  let C : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  have h2 : IsKCell 2 C := ⟨isDisjointVertexCell_pair (by decide) (by decide), by decide⟩
  have hdisj : ∀ D ∈ (searchDAGRoot 2 2).1.cells, Disjoint C D := by simp [searchDAGRoot_val]
  let P₁ := (searchDAGRoot 2 2).1.addTwoCell C hdisj h2
  have heven : P₁.IsEven := fun D hD ↦ by
    simp only [P₁, searchDAGRoot_val, ProductSubstructure.cells_addTwoCell,
      ProductSubstructure.cells_bot, Finset.mem_insert, Finset.notMem_empty, or_false] at hD
    rw [hD]; decide
  have hpair : (P₁.cells : Set (Finset (Fin 2 × Fin 2))).Pairwise fun X Y ↦
      Disjoint (X.image Prod.fst) (Y.image Prod.fst) ∧
        Disjoint (X.image Prod.snd) (Y.image Prod.snd) := fun X hX Y hY hne ↦ by
    simp only [P₁, searchDAGRoot_val, ProductSubstructure.cells_addTwoCell,
      ProductSubstructure.cells_bot, Finset.coe_insert, Finset.coe_empty, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false] at hX hY
    subst hX; subst hY; exact (hne rfl).elim
  have hval : P₁.IsValid := isValid_of_matching heven hpair
  have hla : (searchDAGRoot 2 2).1.IsLeftAlignedCell C :=
    ProductSubstructure.isLeftAlignedCell_iff.mpr
      ⟨h2, by simpa [searchDAGRoot_val, C] using ProductSubstructure.leftAlignCell_bot h2⟩
  have hseq₁ : P₁.IsSequentiallyLeftAligned := by
    have hstep : ((⊥ : ProductSubstructure (Fin 2) (Fin 2)).addTwoCell C
        (searchDAGRoot_val 2 2 ▸ hdisj) h2).IsSequentiallyLeftAligned :=
      .step .bot C (searchDAGRoot_val 2 2 ▸ hdisj) h2 (searchDAGRoot_val 2 2 ▸ hla)
    have hPeq : (⊥ : ProductSubstructure (Fin 2) (Fin 2)).addTwoCell C
        (searchDAGRoot_val 2 2 ▸ hdisj) h2 = P₁ := by
      ext D; simp [P₁, searchDAGRoot_val]
    exact hPeq ▸ hstep
  let v : SearchDAGVertex 2 2 :=
    ⟨P₁, ProductSubstructure.isValidLeftAligned_iff.mpr ⟨hval, hseq₁⟩⟩
  refine ⟨v, mem_searchDAGChildren_iff.mpr (searchDAG_adj_iff_eq.mpr ⟨C, hdisj, h2, ?_⟩)⟩
  exact addTwoCell_eq_of_eq (ProductSubstructure.isLeftAlignedCell_iff.mp hla).2.symm

/-- Witness at `k = 1` on `Fin 3 × Fin 3` that `alignedCellCandidates` can exceed
`(min (2 * 1 + 2) 3).choose 2 * (min (2 * 1 + 2) 3).choose 2 = 9` (`11` aligned candidates). -/
theorem nine_lt_card_alignedCellCandidates_fin3 :
    let P₁ : ProductSubstructure (Fin 3) (Fin 3) :=
      { cells := {{(0, 0), (1, 1)}}
        pairwiseDisjoint := by simp
        nonempty_of_mem := fun _ h ↦ by simp only [Finset.mem_singleton] at h; subst h; simp
        disjointVertex := fun _ h ↦ by
          simp only [Finset.mem_singleton] at h; subst h
          exact isDisjointVertexCell_pair (by decide) (by decide) }
    (min (2 * 1 + 2) 3).choose 2 * (min (2 * 1 + 2) 3).choose 2 <
      P₁.alignedCellCandidates.card := by
  intro P₁
  let L : Finset (Finset (Fin 3 × Fin 3)) :=
    {{(0, 1), (1, 0)}, {(0, 2), (1, 0)}, {(0, 1), (1, 2)},
     {(0, 1), (2, 0)}, {(0, 2), (2, 0)}, {(0, 1), (2, 2)}, {(0, 2), (2, 1)},
     {(1, 0), (2, 1)}, {(1, 0), (2, 2)}, {(1, 2), (2, 0)}, {(1, 2), (2, 1)}}
  have hLcard : L.card = 11 := by decide
  have huL : P₁.usedLeftCount = 2 := by simp [P₁, ProductSubstructure.usedLeftCount_def]
  have huR : P₁.usedRightCount = 2 := by simp [P₁, ProductSubstructure.usedRightCount_def]
  have hsub : L ⊆ P₁.alignedCellCandidates := by
    intro C hC
    have h2 : IsKCell 2 C := by
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨isDisjointVertexCell_pair (by decide) (by decide), by decide⟩
    have hdisj : ∀ D ∈ P₁.cells, Disjoint C D := fun D hD ↦ by
      simp only [P₁, Finset.mem_singleton] at hD; subst hD
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine P₁.mem_alignedCellCandidates_iff_isLeftAlignedCell.mpr ⟨?_, hdisj⟩
    rw [P₁.isLeftAlignedCell_iff_refl h2, P₁.isLeftAlignPerm_def, huL, huR]
    have ha1 := (orderedPairOfTwoCell C h2).1.1.isLt
    have ha2 := (orderedPairOfTwoCell C h2).2.1.isLt
    have hb1 := (orderedPairOfTwoCell C h2).1.2.isLt
    have hb2 := (orderedPairOfTwoCell C h2).2.2.isLt
    have hlt : (orderedPairOfTwoCell C h2).1.1.val < (orderedPairOfTwoCell C h2).2.1.val :=
      orderedPairOfTwoCell_fst_lt C h2
    have hne : (orderedPairOfTwoCell C h2).1.2.val ≠ (orderedPairOfTwoCell C h2).2.2.val :=
      fun e ↦ orderedPairOfTwoCell_snd_ne C h2 (Fin.ext e)
    dsimp only [Equiv.refl_apply]
    refine ⟨fun _ _ ↦ rfl, fun h ↦ by omega, fun h ↦ by split_ifs <;> omega,
      fun _ _ ↦ rfl, fun h ↦ by omega, fun h ↦ by split_ifs <;> omega⟩
  have h9 : (min (2 * 1 + 2) 3).choose 2 * (min (2 * 1 + 2) 3).choose 2 = 9 := by decide
  have hle := Finset.card_le_card hsub
  omega

/-- Witness at `k = 1` on `Fin 3 × Fin 3` for the literal `main.tex` line 1884 formula without
`+ 2` or factor `2`: `(min (2 * 1) 3).choose 2 * (min (2 * 1) 3).choose 2 = 1 < 11 ≤ card`. -/
theorem one_lt_card_alignedCellCandidates_fin3 :
    let P₁ : ProductSubstructure (Fin 3) (Fin 3) :=
      { cells := {{(0, 0), (1, 1)}}
        pairwiseDisjoint := by simp
        nonempty_of_mem := fun _ h ↦ by simp only [Finset.mem_singleton] at h; subst h; simp
        disjointVertex := fun _ h ↦ by
          simp only [Finset.mem_singleton] at h; subst h
          exact isDisjointVertexCell_pair (by decide) (by decide) }
    (min (2 * 1) 3).choose 2 * (min (2 * 1) 3).choose 2 < P₁.alignedCellCandidates.card := by
  intro P₁
  have h9 := nine_lt_card_alignedCellCandidates_fin3
  dsimp only at h9
  have hPeq :
      ({ cells := {{(0, 0), (1, 1)}},
         pairwiseDisjoint := by simp,
         nonempty_of_mem := fun _ h ↦ by simp only [Finset.mem_singleton] at h; subst h; simp,
         disjointVertex := fun _ h ↦ by
           simp only [Finset.mem_singleton] at h; subst h
           exact isDisjointVertexCell_pair (by decide) (by decide) } :
        ProductSubstructure (Fin 3) (Fin 3)) = P₁ := ProductSubstructure.ext rfl
  rw [hPeq] at h9
  have h1 : (min (2 * 1) 3).choose 2 * (min (2 * 1) 3).choose 2 = 1 := by decide
  have h9v : (min (2 * 1 + 2) 3).choose 2 * (min (2 * 1 + 2) 3).choose 2 = 9 := by decide
  omega

end ComplexityBounds

end Papers.arxiv_2501_07646
