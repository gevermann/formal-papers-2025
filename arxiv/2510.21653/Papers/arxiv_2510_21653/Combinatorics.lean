module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.VerticalStrip

import TauCeti.Data.Fin.StrictMono

/-!
# Partitions, `k`-Subsets, Rook Strips, and Pieri Boundary Operations

Combinatorial foundations for the quantum cohomology and quantum K-theory of the Grassmannian
$\mathrm{Gr}(k, n)$: the lattice-path bijection between partitions in the $k \times (n - k)$
rectangle and $k$-element subsets of $\{0, \dots, n - 1\}$, rook strips (skew diagrams that are
simultaneously horizontal and vertical strips), and the boundary operations governing the
cohomological and K-theoretic Pieri rules. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_21653.subsetEmb`, `Papers.arxiv_2510_21653.subsetFinset`,
  `Papers.arxiv_2510_21653.boxDiagramEquivPowersetCard`.
- `Papers.arxiv_2510_21653.fig1Partition`, `Papers.arxiv_2510_21653.subsetFinset_fig1Partition`,
  `Papers.arxiv_2510_21653.gr24Part00`–`gr24Part22`.
- `Papers.arxiv_2510_21653.IsRookStrip`, `Papers.arxiv_2510_21653.isRookStrip_iff`,
  `Papers.arxiv_2510_21653.rookStrips`, `Papers.arxiv_2510_21653.boxRookStrips`.
- `Papers.arxiv_2510_21653.stripFirstRowCol`,
  `Papers.arxiv_2510_21653.fitsInBox_stripFirstRowCol`,
  `Papers.arxiv_2510_21653.extendFirstRow`, `Papers.arxiv_2510_21653.card_extendFirstRow`,
  `Papers.arxiv_2510_21653.boxRookStripsEquivOutside`,
  `Papers.arxiv_2510_21653.addBoxShapes`, `Papers.arxiv_2510_21653.rimRemoveShapes`.

## Source correspondence

- `maindraft.tex`:
  - Section 2, Equation `\eqref{orderings}` and Figure
    `\ref{fig: convert partition to subset}`: `subsetEmb`, `subsetFinset`,
    `boxDiagramEquivPowersetCard`, `fig1Partition`, `subsetFinset_fig1Partition`.
  - Section 2, Example 2.1: `gr24Part00`–`gr24Part22`,
    `subsetFinset_gr24Part00`–`subsetFinset_gr24Part22`, `card_boxDiagram_two_two`.
  - Section 2, rook strips: `IsRookStrip`, `isRookStrip_iff`,
    `rookStrips`, `boxRookStrips`.
  - Section 3.1, Proposition `\ref{cpieri}`: `addBoxShapes`, `rimRemoveShapes`.
  - Section 4.1, Proposition `\ref{kpieri}` and Section 4.3, Lemma `\ref{gkpieri}`:
    `stripFirstRowCol`, `fitsInBox_stripFirstRowCol`, `extendFirstRow`, `card_extendFirstRow`,
    `boxRookStripsEquivOutside`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_21653

open YoungDiagram

/-- Decidability of `lam.FitsInBox k m`. -/
local instance instDecidableFitsInBox (k m : ℕ) (lam : YoungDiagram) :
    Decidable (lam.FitsInBox k m) :=
  decidable_of_iff (lam.colLen 0 ≤ k ∧ lam.rowLen 0 ≤ m) fitsInBox_iff.symm

/-- Decidability of `μ ≤ lam` on `YoungDiagram`. -/
local instance instDecidableLeYoungDiagram (μ lam : YoungDiagram) : Decidable (μ ≤ lam) :=
  decidable_of_iff (μ.cells ⊆ lam.cells) Iff.rfl

/-! ### Partitions in the `k × (n - k)` rectangle and `k`-subsets -/

private def boxDiagramOfFin {k m : ℕ} (f : Fin k → ℕ) (hf : Antitone f) (hm : ∀ i, f i ≤ m) :
    BoxDiagram k m :=
  ⟨ofRowLensFin f hf,
   fitsInBox_iff.mpr ⟨colLen_zero_ofRowLensFin_le f hf, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (rowLen_ofRowLensFin_eq_zero_of_le f hf le_rfl).trans_le (Nat.zero_le m)
      · exact (rowLen_ofRowLensFin f hf ⟨0, hk⟩).trans_le (hm ⟨0, hk⟩)⟩⟩

@[simp] private theorem rowLen_boxDiagramOfFin_of_lt {k m : ℕ} (f : Fin k → ℕ) (hf : Antitone f)
    (hm : ∀ i, f i ≤ m) {i : ℕ} (hi : i < k) :
    (boxDiagramOfFin f hf hm).1.rowLen i = f ⟨i, hi⟩ :=
  rowLen_ofRowLensFin f hf ⟨i, hi⟩

private theorem rowLen_boxDiagramOfFin_of_le {k m : ℕ} (f : Fin k → ℕ) (hf : Antitone f)
    (hm : ∀ i, f i ≤ m) {i : ℕ} (hi : k ≤ i) :
    (boxDiagramOfFin f hf hm).1.rowLen i = 0 :=
  rowLen_ofRowLensFin_eq_zero_of_le f hf hi

/-- The strictly increasing `k`-subset embedding `Fin k ↪o Fin n` attached to a partition
`lam ∈ BoxDiagram k (n - k)`, sending `i` to `lam_{k - 1 - i} + i` (the 0-indexed form of
`r_i = λ_{k + 1 - i} + i`). -/
def subsetEmb {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k)) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨lam.1.rowLen (k - 1 - i.val) + i.val, by
      have hi := i.isLt
      have hle := lam.rowLen_le (k - 1 - i.val)
      omega⟩)
    (fun i j hij ↦ by
      rw [Fin.lt_def] at hij ⊢
      simp only
      have hanti := lam.1.rowLen_anti (k - 1 - j.val) (k - 1 - i.val) (by omega)
      omega)

/-- Explicit natural-number value `lam_{k - 1 - i} + i` of `subsetEmb`. -/
@[simp, grind =] theorem coe_subsetEmb_apply {k n : ℕ} (hk : k ≤ n)
    (lam : BoxDiagram k (n - k)) (i : Fin k) :
    (subsetEmb hk lam i : ℕ) = lam.1.rowLen (k - 1 - i.val) + i.val := (rfl)

/-- The `k`-element finset `r ⊆ Fin n` corresponding to `lam ∈ BoxDiagram k (n - k)`. -/
def subsetFinset {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k)) : Finset (Fin n) :=
  Finset.univ.map (subsetEmb hk lam).toEmbedding

/-- Unfolds `subsetFinset`. -/
theorem subsetFinset_def {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k)) :
    subsetFinset hk lam = Finset.univ.map (subsetEmb hk lam).toEmbedding := (rfl)

/-- The `k`-subset `subsetFinset hk lam` has cardinality `k`. -/
@[simp] theorem card_subsetFinset {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k)) :
    (subsetFinset hk lam).card = k := by
  simp [subsetFinset]

/-- Membership characterization for `subsetFinset hk lam`. -/
@[simp, grind =] theorem mem_subsetFinset_iff {k n : ℕ} (hk : k ≤ n)
    {lam : BoxDiagram k (n - k)} {x : Fin n} :
    x ∈ subsetFinset hk lam ↔ ∃ i : Fin k, subsetEmb hk lam i = x := by
  simp [subsetFinset]

/-- Expresses `subsetFinset hk lam` as `Finset.univ.image (subsetEmb hk lam)`. -/
theorem subsetFinset_eq_image {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k)) :
    subsetFinset hk lam = Finset.univ.image (subsetEmb hk lam) := by
  rw [subsetFinset, Finset.map_eq_image]; rfl

private theorem antitone_ofSubsetOrderEmb {k n : ℕ} (r : Fin k ↪o Fin n) :
    Antitone fun i : Fin k ↦ (r ⟨k - 1 - i.val, by omega⟩ : ℕ) - (k - 1 - i.val) := by
  intro i₁ i₂ hi
  dsimp only
  have hr : StrictMono fun j : Fin k ↦ (r j : ℕ) := Fin.val_strictMono.comp r.strictMono
  have hstep : (r ⟨k - 1 - i₂.val, by omega⟩ : ℕ) + ((k - 1 - i₁.val) - (k - 1 - i₂.val)) ≤
      (r ⟨k - 1 - i₁.val, by omega⟩ : ℕ) := by
    simpa only [Fin.val_mk] using hr.add_sub_le_nat
      (Fin.le_def.mpr (by dsimp only; omega) :
        (⟨k - 1 - i₂.val, by omega⟩ : Fin k) ≤ ⟨k - 1 - i₁.val, by omega⟩)
  omega

private theorem le_sub_ofSubsetOrderEmb {k n : ℕ} (hk : k ≤ n) (r : Fin k ↪o Fin n) (i : Fin k) :
    (r ⟨k - 1 - i.val, by omega⟩ : ℕ) - (k - 1 - i.val) ≤ n - k := by
  have hk0 : 0 < k := i.pos
  have hr : StrictMono fun j : Fin k ↦ (r j : ℕ) := Fin.val_strictMono.comp r.strictMono
  have hstep : (r ⟨k - 1 - i.val, by omega⟩ : ℕ) + ((k - 1) - (k - 1 - i.val)) ≤
      (r ⟨k - 1, by omega⟩ : ℕ) := by
    simpa only [Fin.val_mk] using hr.add_sub_le_nat
      (Fin.le_def.mpr (by dsimp only; omega) :
        (⟨k - 1 - i.val, by omega⟩ : Fin k) ≤ ⟨k - 1, by omega⟩)
  have htop : (r ⟨k - 1, by omega⟩ : ℕ) < n := (r ⟨k - 1, by omega⟩).isLt
  omega

private def ofSubsetOrderEmb {k n : ℕ} (hk : k ≤ n) (r : Fin k ↪o Fin n) :
    BoxDiagram k (n - k) :=
  boxDiagramOfFin
    (fun i : Fin k ↦ (r ⟨k - 1 - i.val, by omega⟩ : ℕ) - (k - 1 - i.val))
    (antitone_ofSubsetOrderEmb r)
    (le_sub_ofSubsetOrderEmb hk r)

@[simp] private theorem rowLen_ofSubsetOrderEmb {k n : ℕ} (hk : k ≤ n) (r : Fin k ↪o Fin n)
    (i : ℕ) :
    (ofSubsetOrderEmb hk r).1.rowLen i =
      if hi : i < k then (r ⟨k - 1 - i, by omega⟩ : ℕ) - (k - 1 - i) else 0 := by
  split_ifs with hi
  · exact rowLen_boxDiagramOfFin_of_lt _ _ _ hi
  · exact rowLen_boxDiagramOfFin_of_le _ _ _ (Nat.not_lt.mp hi)

/-- The bijection `lam ↦ subsetFinset hk lam` from `BoxDiagram k (n - k)` onto the `k`-element
subsets `Set.powersetCard (Fin n) k`. -/
def boxDiagramEquivPowersetCard {k n : ℕ} (hk : k ≤ n) :
    BoxDiagram k (n - k) ≃ Set.powersetCard (Fin n) k where
  toFun lam := ⟨subsetFinset hk lam, Set.powersetCard.mem_iff.mpr (card_subsetFinset hk lam)⟩
  invFun S := ofSubsetOrderEmb hk (S.1.orderEmbOfFin (Set.powersetCard.mem_iff.mp S.2))
  left_inv lam := by
    have hr : (subsetFinset hk lam).orderEmbOfFin (card_subsetFinset hk lam) = subsetEmb hk lam :=
      (Finset.orderEmbOfFin_unique' (card_subsetFinset hk lam)
        fun i ↦ (mem_subsetFinset_iff hk).mpr ⟨i, rfl⟩).symm
    refine Subtype.ext (rowLen_injective (funext fun i ↦ ?_))
    rw [rowLen_ofSubsetOrderEmb]
    split_ifs with hi
    · rw [hr, coe_subsetEmb_apply]
      dsimp only
      have hsub : k - 1 - (k - 1 - i) = i := by omega
      rw [hsub]; omega
    · exact (rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.not_lt.mp hi))).symm
  right_inv S := by
    let r : Fin k ↪o Fin n := S.1.orderEmbOfFin (Set.powersetCard.mem_iff.mp S.2)
    refine Subtype.ext ?_
    change subsetFinset hk (ofSubsetOrderEmb hk r) = S.1
    rw [subsetFinset_eq_image,
      ← Finset.image_orderEmbOfFin_univ S.1 (Set.powersetCard.mem_iff.mp S.2)]
    congr 1; funext i; apply Fin.ext
    rw [coe_subsetEmb_apply, rowLen_ofSubsetOrderEmb]
    split_ifs
    · change (r ⟨k - 1 - (k - 1 - i.val), by omega⟩ : ℕ) - (k - 1 - (k - 1 - i.val)) + i.val =
        (r i : ℕ)
      have hr : StrictMono fun j : Fin k ↦ (r j : ℕ) := Fin.val_strictMono.comp r.strictMono
      have h0 : (r ⟨0, i.pos⟩ : ℕ) + i.val ≤ (r i : ℕ) := by
        simpa only [Fin.val_mk, Nat.sub_zero] using
          hr.add_sub_le_nat (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, i.pos⟩ : Fin k) ≤ i)
      have hfin : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]; omega
    · omega

/-- The underlying finset of `boxDiagramEquivPowersetCard hk lam` is `subsetFinset hk lam`. -/
@[simp] theorem coe_boxDiagramEquivPowersetCard_apply {k n : ℕ} (hk : k ≤ n)
    (lam : BoxDiagram k (n - k)) :
    ((boxDiagramEquivPowersetCard hk lam : Set.powersetCard (Fin n) k) : Finset (Fin n)) =
      subsetFinset hk lam := (rfl)

/-- The `k`-subset of `(boxDiagramEquivPowersetCard hk).symm S` recovers `S.1`. -/
@[simp] theorem subsetFinset_boxDiagramEquivPowersetCard_symm {k n : ℕ} (hk : k ≤ n)
    (S : Set.powersetCard (Fin n) k) :
    subsetFinset hk ((boxDiagramEquivPowersetCard hk).symm S) = S.1 := by
  simpa only [coe_boxDiagramEquivPowersetCard_apply] using
    congrArg Subtype.val ((boxDiagramEquivPowersetCard hk).apply_symm_apply S)

/-- For `i < k`, the `i`-th row length of `(boxDiagramEquivPowersetCard hk).symm S` equals
`r_{k - 1 - i} - (k - 1 - i)`. -/
@[simp, grind =] theorem rowLen_boxDiagramEquivPowersetCard_symm_of_lt {k n : ℕ} (hk : k ≤ n)
    (S : Set.powersetCard (Fin n) k) {i : ℕ} (hi : i < k) :
    ((boxDiagramEquivPowersetCard hk).symm S).1.rowLen i =
      (S.1.orderEmbOfFin (Set.powersetCard.card_eq S) ⟨k - 1 - i, by omega⟩ : ℕ) -
        (k - 1 - i) := by
  change (ofSubsetOrderEmb hk _).1.rowLen i = _
  rw [rowLen_ofSubsetOrderEmb]; split_ifs; rfl

/-- For `k ≤ i`, the `i`-th row length of `(boxDiagramEquivPowersetCard hk).symm S` vanishes. -/
@[simp, grind =] theorem rowLen_boxDiagramEquivPowersetCard_symm_of_le {k n : ℕ} (hk : k ≤ n)
    (S : Set.powersetCard (Fin n) k) {i : ℕ} (hi : k ≤ i) :
    ((boxDiagramEquivPowersetCard hk).symm S).1.rowLen i = 0 := by
  change (ofSubsetOrderEmb hk _).1.rowLen i = 0
  rw [rowLen_ofSubsetOrderEmb]; split_ifs with hlt; · omega
  · rfl

/-- The map `lam ↦ subsetFinset hk lam` is injective on `BoxDiagram k (n - k)`. -/
theorem subsetFinset_injective {k n : ℕ} (hk : k ≤ n) :
    Function.Injective (subsetFinset (k := k) (n := n) hk) := fun _ _ h ↦
  (boxDiagramEquivPowersetCard hk).injective (Subtype.ext h)

/-! #### Concrete `k`-subset checks -/

/-- The partition `(4, 2, 1, 1, 0)` in the `5 × 4` rectangle (`k = 5`, `n = 9`). -/
def fig1Partition : BoxDiagram 5 (9 - 5) :=
  boxDiagramOfFin ![4, 2, 1, 1, 0]
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i; fin_cases i <;> decide)

private theorem rowLen_fig1Partition {i : ℕ} (hi : i < 5) :
    fig1Partition.1.rowLen i = (![4, 2, 1, 1, 0] ⟨i, hi⟩ : ℕ) :=
  rowLen_boxDiagramOfFin_of_lt _ _ _ hi

/-- For `k = 5, n = 9`, `(4, 2, 1, 1, 0)` corresponds to the 0-indexed `5`-subset
`{0, 2, 3, 5, 8}` (1-indexed `{1, 3, 4, 6, 9}`). -/
theorem subsetFinset_fig1Partition :
    subsetFinset (by omega : 5 ≤ 9) fig1Partition = {0, 2, 3, 5, 8} := by
  have hiff : ∀ x : Fin 9, x ∈ subsetFinset (by omega : 5 ≤ 9) fig1Partition ↔
      ∃ i : Fin 5, (![4, 2, 1, 1, 0] ⟨4 - i.val, by omega⟩ : ℕ) + i.val = x.val := by
    intro x
    simp only [mem_subsetFinset_iff, Fin.ext_iff, coe_subsetEmb_apply]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
    · rw [rowLen_fig1Partition (by omega)] at hi; exact hi
    · rw [rowLen_fig1Partition (by omega)]; exact hi
  ext x; rw [hiff]; fin_cases x <;> decide

private def mkGr24 (a b : ℕ) (hab : b ≤ a) (ha : a ≤ 2) : BoxDiagram 2 (4 - 2) :=
  boxDiagramOfFin ![a, b]
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i; fin_cases i <;> simp [ha, hab.trans ha])

private theorem rowLen_mkGr24 {a b : ℕ} (hab : b ≤ a) (ha : a ≤ 2) {i : ℕ} (hi : i < 2) :
    (mkGr24 a b hab ha).1.rowLen i = (![a, b] ⟨i, hi⟩ : ℕ) :=
  rowLen_boxDiagramOfFin_of_lt _ _ _ hi

private theorem mem_subsetFinset_mkGr24_iff {a b : ℕ} (hab : b ≤ a) (ha : a ≤ 2) (x : Fin 4) :
    x ∈ subsetFinset (by omega : 2 ≤ 4) (mkGr24 a b hab ha) ↔
      ∃ i : Fin 2, (![a, b] ⟨1 - i.val, by omega⟩ : ℕ) + i.val = x.val := by
  simp only [mem_subsetFinset_iff, Fin.ext_iff, coe_subsetEmb_apply]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
  · rw [rowLen_mkGr24 hab ha (by omega)] at hi; exact hi
  · rw [rowLen_mkGr24 hab ha (by omega)]; exact hi

/-- Partition `(0, 0)` in `BoxDiagram 2 (4 - 2)`. -/
def gr24Part00 : BoxDiagram 2 (4 - 2) := mkGr24 0 0 le_rfl (by decide)

/-- Partition `(1, 0)` in `BoxDiagram 2 (4 - 2)`. -/
def gr24Part10 : BoxDiagram 2 (4 - 2) := mkGr24 1 0 (by decide) (by decide)

/-- Partition `(1, 1)` in `BoxDiagram 2 (4 - 2)`. -/
def gr24Part11 : BoxDiagram 2 (4 - 2) := mkGr24 1 1 le_rfl (by decide)

/-- Partition `(2, 0)` in `BoxDiagram 2 (4 - 2)`. -/
def gr24Part20 : BoxDiagram 2 (4 - 2) := mkGr24 2 0 (by decide) le_rfl

/-- Partition `(2, 1)` in `BoxDiagram 2 (4 - 2)`. -/
def gr24Part21 : BoxDiagram 2 (4 - 2) := mkGr24 2 1 (by decide) le_rfl

/-- Partition `(2, 2)` in `BoxDiagram 2 (4 - 2)`. -/
def gr24Part22 : BoxDiagram 2 (4 - 2) := mkGr24 2 2 le_rfl le_rfl

/-- In `Gr(2, 4)`, `(0, 0)` maps to `{0, 1}` (1-indexed `{1, 2}`). -/
theorem subsetFinset_gr24Part00 : subsetFinset (by omega : 2 ≤ 4) gr24Part00 = {0, 1} := by
  ext x; rw [gr24Part00, mem_subsetFinset_mkGr24_iff]; fin_cases x <;> decide

/-- In `Gr(2, 4)`, `(1, 0)` maps to `{0, 2}` (1-indexed `{1, 3}`). -/
theorem subsetFinset_gr24Part10 : subsetFinset (by omega : 2 ≤ 4) gr24Part10 = {0, 2} := by
  ext x; rw [gr24Part10, mem_subsetFinset_mkGr24_iff]; fin_cases x <;> decide

/-- In `Gr(2, 4)`, `(1, 1)` maps to `{1, 2}` (1-indexed `{2, 3}`). -/
theorem subsetFinset_gr24Part11 : subsetFinset (by omega : 2 ≤ 4) gr24Part11 = {1, 2} := by
  ext x; rw [gr24Part11, mem_subsetFinset_mkGr24_iff]; fin_cases x <;> decide

/-- In `Gr(2, 4)`, `(2, 0)` maps to `{0, 3}` (1-indexed `{1, 4}`). -/
theorem subsetFinset_gr24Part20 : subsetFinset (by omega : 2 ≤ 4) gr24Part20 = {0, 3} := by
  ext x; rw [gr24Part20, mem_subsetFinset_mkGr24_iff]; fin_cases x <;> decide

/-- In `Gr(2, 4)`, `(2, 1)` maps to `{1, 3}` (1-indexed `{2, 4}`). -/
theorem subsetFinset_gr24Part21 : subsetFinset (by omega : 2 ≤ 4) gr24Part21 = {1, 3} := by
  ext x; rw [gr24Part21, mem_subsetFinset_mkGr24_iff]; fin_cases x <;> decide

/-- In `Gr(2, 4)`, `(2, 2)` maps to `{2, 3}` (1-indexed `{3, 4}`). -/
theorem subsetFinset_gr24Part22 : subsetFinset (by omega : 2 ≤ 4) gr24Part22 = {2, 3} := by
  ext x; rw [gr24Part22, mem_subsetFinset_mkGr24_iff]; fin_cases x <;> decide

/-- There are `6 = Nat.choose 4 2` partitions in the `2 × 2` rectangle for `Gr(2, 4)`. -/
theorem card_boxDiagram_two_two : Fintype.card (BoxDiagram 2 (4 - 2)) = 6 := by
  simp only [Nat.reduceSub, BoxDiagram.card_boxDiagram, Nat.reduceAdd]; decide

/-! ### Rook strips -/

/-- The skew diagram `ν / lam` is a **rook strip**: `lam ≤ ν` and every row and column of
`ν / lam` contains at most one box (equivalently, `ν` is interlaced by `lam` and forms a vertical
strip over `lam`). -/
def IsRookStrip (ν lam : YoungDiagram) : Prop := ν.InterlacedBy lam ∧ ν.IsVerticalStrip lam

/-- Unfolds `IsRookStrip`. -/
theorem isRookStrip_def (ν lam : YoungDiagram) :
    IsRookStrip ν lam = (ν.InterlacedBy lam ∧ ν.IsVerticalStrip lam) := (rfl)

/-- Row-length characterization of a rook strip `ν / lam`. -/
@[simp, grind =] theorem isRookStrip_iff {ν lam : YoungDiagram} :
    IsRookStrip ν lam ↔
      ∀ i, lam.rowLen i ≤ ν.rowLen i ∧ ν.rowLen i ≤ lam.rowLen i + 1 ∧
        ν.rowLen (i + 1) ≤ lam.rowLen i := by
  rw [isRookStrip_def, interlacedBy_iff, isVerticalStrip_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨(h1 i).2, (h2 i).2, (h1 i).1⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h i).2.2, (h i).1⟩, fun i ↦ ⟨(h i).1, (h i).2.1⟩⟩⟩

/-- If `ν / lam` is a rook strip, then `lam ≤ ν`. -/
theorem IsRookStrip.le {ν lam : YoungDiagram} (h : IsRookStrip ν lam) : lam ≤ ν := h.1.le

/-- Every diagram forms an empty rook strip over itself. -/
theorem IsRookStrip.refl (lam : YoungDiagram) : IsRookStrip lam lam :=
  isRookStrip_iff.mpr fun i ↦ ⟨le_rfl, Nat.le_succ _, lam.rowLen_anti i (i + 1) (Nat.le_succ i)⟩

/-- Adding a rook strip increases the number of rows by at most `1`. -/
theorem IsRookStrip.colLen_zero_le_succ {ν lam : YoungDiagram} (h : IsRookStrip ν lam) :
    ν.colLen 0 ≤ lam.colLen 0 + 1 := by
  by_contra hlt
  have hpos : 0 < ν.rowLen (lam.colLen 0 + 1) :=
    mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt))
  have hle : ν.rowLen (lam.colLen 0 + 1) ≤ lam.rowLen (lam.colLen 0) :=
    (isRookStrip_iff.mp h (lam.colLen 0)).2.2
  rw [rowLen_eq_zero_of_colLen_le le_rfl] at hle; omega

/-- Decidability of `μ.IsVerticalStrip ν`. -/
local instance instDecidableIsVerticalStrip (μ ν : YoungDiagram) :
    Decidable (μ.IsVerticalStrip ν) :=
  decidable_of_iff (∀ i < max (μ.colLen 0) (ν.colLen 0),
      ν.rowLen i ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i + 1) <| by
    rw [isVerticalStrip_iff]
    refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
    by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
    · exact h i hi
    · rw [not_lt, max_le_iff] at hi
      rw [rowLen_eq_zero_of_colLen_le hi.1, rowLen_eq_zero_of_colLen_le hi.2]
      exact ⟨le_rfl, Nat.zero_le 1⟩

/-- Decidability of `IsRookStrip ν lam`. -/
local instance instDecidableIsRookStrip (ν lam : YoungDiagram) :
    Decidable (IsRookStrip ν lam) :=
  inferInstanceAs (Decidable (ν.InterlacedBy lam ∧ ν.IsVerticalStrip lam))

/-- The finite set of Young diagrams `ν` with at most `k` rows such that `ν / lam` is a rook
strip. -/
def rookStrips (k : ℕ) (lam : YoungDiagram) : Finset YoungDiagram :=
  (Finset.univ.filter fun ν : BoxDiagram k (lam.rowLen 0 + 1) ↦ IsRookStrip ν.1 lam).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership characterization for `rookStrips k lam`. -/
@[simp, grind =] theorem mem_rookStrips_iff {k : ℕ} {lam ν : YoungDiagram} :
    ν ∈ rookStrips k lam ↔ IsRookStrip ν lam ∧ ν.colLen 0 ≤ k := by
  simp only [rookStrips, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  refine ⟨?_, fun ⟨hrook, hcol⟩ ↦ ?_⟩
  · rintro ⟨⟨ν', hfits⟩, hrook, rfl⟩
    exact ⟨hrook, (fitsInBox_iff.mp hfits).1⟩
  · refine ⟨⟨ν, fitsInBox_iff.mpr ⟨hcol, (isRookStrip_iff.mp hrook 0).2.1⟩⟩, hrook, rfl⟩

/-- The finite set of box diagrams `ν ∈ BoxDiagram k m` such that `ν / lam` is a rook strip. -/
def boxRookStrips (k m : ℕ) (lam : BoxDiagram k m) : Finset (BoxDiagram k m) :=
  Finset.univ.filter fun ν : BoxDiagram k m ↦ IsRookStrip ν.1 lam.1

/-- Membership characterization for `boxRookStrips k m lam`. -/
@[simp, grind =] theorem mem_boxRookStrips_iff {k m : ℕ} {lam ν : BoxDiagram k m} :
    ν ∈ boxRookStrips k m lam ↔ IsRookStrip ν.1 lam.1 := by
  simp [boxRookStrips]

/-- Every element of `boxRookStrips k m lam` has underlying diagram in `rookStrips k lam.1`. -/
theorem val_mem_rookStrips_of_mem_boxRookStrips {k m : ℕ} {lam ν : BoxDiagram k m}
    (h : ν ∈ boxRookStrips k m lam) : ν.1 ∈ rookStrips k lam.1 :=
  mem_rookStrips_iff.mpr ⟨mem_boxRookStrips_iff.mp h, ν.colLen_zero_le⟩

/-! ### Boundary operations for Pieri rules -/

private theorem antitone_stripFirstRowCol (ν : YoungDiagram) :
    Antitone fun i : Fin (ν.colLen 0) ↦ ν.rowLen (i.val + 1) - 1 := fun i j hij ↦
  Nat.sub_le_sub_right (ν.rowLen_anti (i.val + 1) (j.val + 1) (Nat.add_le_add_right hij 1)) 1

/-- The Young diagram obtained by removing the first row and first column from `ν`: its `i`-th
row has length `ν.rowLen (i + 1) - 1`. -/
def stripFirstRowCol (ν : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (ν.colLen 0) ↦ ν.rowLen (i.val + 1) - 1) (antitone_stripFirstRowCol ν)

/-- For every `i : ℕ`, the `i`-th row length of `stripFirstRowCol ν` is `ν.rowLen (i + 1) - 1`. -/
@[simp, grind =] theorem rowLen_stripFirstRowCol (ν : YoungDiagram) (i : ℕ) :
    (stripFirstRowCol ν).rowLen i = ν.rowLen (i + 1) - 1 := by
  by_cases hi : i < ν.colLen 0
  · simpa [stripFirstRowCol] using
      rowLen_ofRowLensFin (fun j : Fin (ν.colLen 0) ↦ ν.rowLen (j.val + 1) - 1)
        (antitone_stripFirstRowCol ν) ⟨i, hi⟩
  · have hge : ν.colLen 0 ≤ i := Nat.not_lt.mp hi
    rw [stripFirstRowCol, rowLen_ofRowLensFin_eq_zero_of_le _ _ hge,
      rowLen_eq_zero_of_colLen_le (hge.trans (Nat.le_succ i)), Nat.zero_sub]

/-- Removing the first row and column does not increase the number of rows. -/
theorem colLen_zero_stripFirstRowCol_le (ν : YoungDiagram) :
    (stripFirstRowCol ν).colLen 0 ≤ ν.colLen 0 :=
  colLen_zero_ofRowLensFin_le _ _

/-- Removing the first row and column preserves membership in the `k × m` rectangle. -/
theorem fitsInBox_stripFirstRowCol {k m : ℕ} {ν : YoungDiagram} (hν : ν.FitsInBox k m) :
    (stripFirstRowCol ν).FitsInBox k m := by
  rw [fitsInBox_iff] at hν ⊢
  refine ⟨(colLen_zero_stripFirstRowCol_le ν).trans hν.1, ?_⟩
  rw [rowLen_stripFirstRowCol]
  exact (Nat.sub_le _ 1).trans ((ν.rowLen_anti 0 1 (Nat.zero_le 1)).trans hν.2)

/-- The box-diagram version of `stripFirstRowCol`. -/
def boxStripFirstRowCol {k m : ℕ} (ν : BoxDiagram k m) : BoxDiagram k m :=
  ⟨stripFirstRowCol ν.1, fitsInBox_stripFirstRowCol ν.2⟩

private theorem antitone_extendFirstRow (k : ℕ) (ν : YoungDiagram) :
    Antitone fun i : Fin k ↦ if i.val = 0 then ν.rowLen 0 + 1 else ν.rowLen i.val := by
  intro i j hij
  dsimp only
  split_ifs with hj hi hi
  · exact le_rfl
  · omega
  · exact (ν.rowLen_anti 0 j.val (Nat.zero_le _)).trans (Nat.le_succ _)
  · exact ν.rowLen_anti i.val j.val hij

/-- Extending the first row of `ν` by one box within `k` rows, producing
`(ν_0 + 1, ν_1, …, ν_{k - 1})`. -/
def extendFirstRow (k : ℕ) (ν : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin k ↦ if i.val = 0 then ν.rowLen 0 + 1 else ν.rowLen i.val)
    (antitone_extendFirstRow k ν)

/-- Row-length formula for `extendFirstRow k ν`. -/
@[simp, grind =] theorem rowLen_extendFirstRow (k : ℕ) (ν : YoungDiagram) (i : ℕ) :
    (extendFirstRow k ν).rowLen i =
      if i < k then (if i = 0 then ν.rowLen 0 + 1 else ν.rowLen i) else 0 := by
  rw [extendFirstRow]
  by_cases hi : i < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    exact rowLen_ofRowLensFin
      (fun j : Fin k ↦ if j.val = 0 then ν.rowLen 0 + 1 else ν.rowLen j.val)
      (antitone_extendFirstRow k ν) ⟨i, hi⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

/-- `extendFirstRow k ν` has at most `k` rows. -/
theorem colLen_zero_extendFirstRow_le (k : ℕ) (ν : YoungDiagram) :
    (extendFirstRow k ν).colLen 0 ≤ k :=
  colLen_zero_ofRowLensFin_le _ _

/-- For `1 ≤ k` and `ν.colLen 0 ≤ k`, `extendFirstRow k ν` adds exactly `1` box to `ν`. -/
theorem card_extendFirstRow {k : ℕ} {ν : YoungDiagram} (hk : 1 ≤ k) (hν : ν.colLen 0 ≤ k) :
    (extendFirstRow k ν).card = ν.card + 1 := by
  rw [extendFirstRow, card_ofRowLensFin, card_eq_sum_range_rowLen ν hν,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ ν.rowLen i) k]
  have hterm : ∀ i : Fin k,
      (if i.val = 0 then ν.rowLen 0 + 1 else ν.rowLen i.val) =
        ν.rowLen i.val + if i = ⟨0, hk⟩ then 1 else 0 := fun i ↦ by
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hk⟩ := Fin.ext hi
      simp [hi0]
    · have hi0 : i ≠ ⟨0, hk⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [hi, hi0]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- When `1 ≤ k` and `lam.1.rowLen 0 = m`, extending the first row of `ν ∈ boxRookStrips k m lam`
yields a rook strip over `lam.1` with at most `k` rows that does not fit inside `k × m`. -/
theorem extendFirstRow_mem_rookStrips_and_not_fitsInBox {k m : ℕ} (hk : 1 ≤ k)
    {lam ν : BoxDiagram k m} (hlam : lam.1.rowLen 0 = m) (hν : ν ∈ boxRookStrips k m lam) :
    extendFirstRow k ν.1 ∈ rookStrips k lam.1 ∧ ¬ (extendFirstRow k ν.1).FitsInBox k m := by
  have hrook := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν)
  have hν0 : ν.1.rowLen 0 = m := by
    have h1 := (hrook 0).1
    have h2 := ν.rowLen_le 0
    omega
  refine ⟨mem_rookStrips_iff.mpr
    ⟨isRookStrip_iff.mpr fun i ↦ ?_, colLen_zero_extendFirstRow_le k ν.1⟩, ?_⟩
  · rw [rowLen_extendFirstRow, rowLen_extendFirstRow]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 := (hrook 0).2.2
      simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hk, ↓reduceIte, Nat.add_eq_zero_iff,
        one_ne_zero, and_false]
      split_ifs <;> omega
    · by_cases hik : i < k
      · have h1 := hrook i
        simp only [hik, ↓reduceIte, hi0, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        split_ifs <;> omega
      · have hlam0 : lam.1.rowLen i = 0 :=
          rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.not_lt.mp hik))
        simp only [hik, ↓reduceIte, show ¬ i + 1 < k by omega]
        omega
  · intro hfits
    have hrow := (fitsInBox_iff.mp hfits).2
    rw [rowLen_extendFirstRow] at hrow
    simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hk, ↓reduceIte] at hrow
    omega

private theorem antitone_shrinkFirstRow {k m : ℕ} {lam : BoxDiagram k m}
    (hlam : lam.1.rowLen 0 = m) {σ : YoungDiagram} (hrook : IsRookStrip σ lam.1) :
    Antitone fun i : Fin k ↦ if i.val = 0 then m else σ.rowLen i.val := by
  intro i j hij
  dsimp only
  split_ifs with hj hi hi
  · exact le_rfl
  · omega
  · have h1 := (isRookStrip_iff.mp hrook 0).2.2
    exact (σ.rowLen_anti 1 j.val (by omega)).trans (h1.trans hlam.le)
  · exact σ.rowLen_anti i.val j.val hij

private def shrinkFirstRowBox {k m : ℕ} {lam : BoxDiagram k m} (hlam : lam.1.rowLen 0 = m)
    {σ : YoungDiagram} (hrook : IsRookStrip σ lam.1) : BoxDiagram k m :=
  boxDiagramOfFin (fun i : Fin k ↦ if i.val = 0 then m else σ.rowLen i.val)
    (antitone_shrinkFirstRow hlam hrook) (fun i ↦ by
      split_ifs with hi
      · exact le_rfl
      · exact (σ.rowLen_anti 1 i.val (by omega)).trans
          ((isRookStrip_iff.mp hrook 0).2.2.trans hlam.le))

@[simp] private theorem rowLen_shrinkFirstRowBox {k m : ℕ} {lam : BoxDiagram k m}
    (hlam : lam.1.rowLen 0 = m) {σ : YoungDiagram} (hrook : IsRookStrip σ lam.1) (i : ℕ) :
    (shrinkFirstRowBox hlam hrook).1.rowLen i =
      if i < k then (if i = 0 then m else σ.rowLen i) else 0 := by
  rw [shrinkFirstRowBox]
  by_cases hi : i < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; exact rowLen_boxDiagramOfFin_of_lt _ _ _ hi
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    exact rowLen_boxDiagramOfFin_of_le _ _ _ (Nat.not_lt.mp hi)

/-- For `1 ≤ k` and `lam.1.rowLen 0 = m`, `ν ↦ extendFirstRow k ν.1` is a bijection from
`boxRookStrips k m lam` onto `{σ ∈ rookStrips k lam.1 | ¬ σ.FitsInBox k m}`. -/
def boxRookStripsEquivOutside {k m : ℕ} (hk : 1 ≤ k) (lam : BoxDiagram k m)
    (hlam : lam.1.rowLen 0 = m) :
    boxRookStrips k m lam ≃ {σ ∈ rookStrips k lam.1 | ¬ σ.FitsInBox k m} where
  toFun ν :=
    ⟨extendFirstRow k ν.1,
     Finset.mem_filter.mpr (extendFirstRow_mem_rookStrips_and_not_fitsInBox hk hlam ν.2)⟩
  invFun σ := by
    obtain ⟨hrook, -⟩ := mem_rookStrips_iff.mp (Finset.mem_filter.mp σ.2).1
    refine ⟨shrinkFirstRowBox hlam hrook,
      mem_boxRookStrips_iff.mpr (isRookStrip_iff.mpr fun i ↦ ?_)⟩
    rw [rowLen_shrinkFirstRowBox, rowLen_shrinkFirstRowBox]
    have hr := isRookStrip_iff.mp hrook i
    have h0 := (isRookStrip_iff.mp hrook 0).2.2
    simp only [Nat.zero_add] at h0
    by_cases hi0 : i = 0
    · subst hi0; simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hk, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]; split_ifs <;> omega
    · by_cases hik : i < k
      · simp only [hik, ↓reduceIte, hi0, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        split_ifs <;> omega
      · have hlam0 : lam.1.rowLen i = 0 :=
          rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.not_lt.mp hik))
        simp only [hik, ↓reduceIte, show ¬ i + 1 < k by omega]; omega
  left_inv ν := by
    apply Subtype.ext; apply Subtype.ext
    refine rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_shrinkFirstRowBox, rowLen_extendFirstRow]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 := (isRookStrip_iff.mp (mem_boxRookStrips_iff.mp ν.2) 0).1
      have h2 := ν.1.rowLen_le 0
      simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hk, ↓reduceIte]; omega
    · by_cases hik : i < k
      · simp [hi0, hik]
      · simp only [hik, ↓reduceIte]
        exact (rowLen_eq_zero_of_colLen_le (ν.1.colLen_zero_le.trans (Nat.not_lt.mp hik))).symm
  right_inv σ := by
    have hmem := Finset.mem_filter.mp σ.2
    obtain ⟨hrook, hcol⟩ := mem_rookStrips_iff.mp hmem.1
    have hσ0 : σ.1.rowLen 0 = m + 1 := by
      have hnot := hmem.2; rw [fitsInBox_iff] at hnot
      have hgt : m < σ.1.rowLen 0 := by omega
      have hle := (isRookStrip_iff.mp hrook 0).2.1; omega
    apply Subtype.ext
    refine rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_extendFirstRow, rowLen_shrinkFirstRowBox]
    by_cases hi0 : i = 0
    · subst hi0; simp [Nat.lt_of_lt_of_le Nat.zero_lt_one hk, hσ0]
    · by_cases hik : i < k
      · simp [hik, hi0]
      · simp only [hik, ↓reduceIte]
        exact (rowLen_eq_zero_of_colLen_le (hcol.trans (Nat.not_lt.mp hik))).symm

/-- The underlying diagram of `boxRookStripsEquivOutside hk lam hlam ν` is
`extendFirstRow k ν.1.1`. -/
@[simp] theorem coe_boxRookStripsEquivOutside_apply {k m : ℕ} (hk : 1 ≤ k)
    (lam : BoxDiagram k m) (hlam : lam.1.rowLen 0 = m) (ν : boxRookStrips k m lam) :
    (boxRookStripsEquivOutside hk lam hlam ν : YoungDiagram) = extendFirstRow k ν.1.1 := (rfl)

/-- Shapes `lam ∈ BoxDiagram k m` obtained from `μ` by adding a single box (`μ ≤ lam` and
`|lam| = |μ| + 1`). -/
def addBoxShapes (k m : ℕ) (μ : BoxDiagram k m) : Finset (BoxDiagram k m) :=
  Finset.univ.filter fun lam : BoxDiagram k m ↦ μ.1 ≤ lam.1 ∧ lam.1.card = μ.1.card + 1

/-- Membership characterization for `addBoxShapes k m μ`. -/
@[simp, grind =] theorem mem_addBoxShapes_iff {k m : ℕ} {μ lam : BoxDiagram k m} :
    lam ∈ addBoxShapes k m μ ↔ μ.1 ≤ lam.1 ∧ lam.1.card = μ.1.card + 1 := by
  simp [addBoxShapes]

/-- Any shape obtained from `μ` by adding a single box interlaces `μ` (in particular, its row
lengths alternate with those of `μ`). -/
theorem interlacedBy_of_mem_addBoxShapes {k m : ℕ} {μ lam : BoxDiagram k m}
    (h : lam ∈ addBoxShapes k m μ) : lam.1.InterlacedBy μ.1 := by
  obtain ⟨hle, hcard⟩ := mem_addBoxShapes_iff.mp h
  rw [interlacedBy_iff]
  intro i
  refine ⟨?_, rowLen_le_of_le hle i⟩
  by_contra hlt
  have hgt : μ.1.rowLen i < lam.1.rowLen (i + 1) := Nat.lt_of_not_le hlt
  have hgt0 : μ.1.rowLen i < lam.1.rowLen i :=
    hgt.trans_le (lam.1.rowLen_anti i (i + 1) (Nat.le_succ i))
  have hgt1 : μ.1.rowLen (i + 1) < lam.1.rowLen (i + 1) :=
    (μ.1.rowLen_anti i (i + 1) (Nat.le_succ i)).trans_lt hgt
  have hi1k : i + 1 < k :=
    (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 0 < lam.1.rowLen (i + 1)))).trans_le
      lam.colLen_zero_le
  rw [card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le,
    card_eq_sum_range_rowLen μ.1 μ.colLen_zero_le,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : i < k)),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : i < k)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hi1k⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hi1k⟩)]
    at hcard
  have hrest : ∑ j ∈ ((Finset.range k).erase i).erase (i + 1), μ.1.rowLen j ≤
      ∑ j ∈ ((Finset.range k).erase i).erase (i + 1), lam.1.rowLen j :=
    Finset.sum_le_sum fun j _ ↦ rowLen_le_of_le hle j
  omega
/-- Shapes `ν ∈ BoxDiagram k m` appearing in the quantum term of the cohomological Pieri rule:
`|ν| + (k + m) = |μ| + 1` and `μ_{i + 1} - 1 ≤ ν_i ≤ μ_i - 1` for all `i < k`. -/
def rimRemoveShapes (k m : ℕ) (μ : BoxDiagram k m) : Finset (BoxDiagram k m) :=
  Finset.univ.filter fun ν : BoxDiagram k m ↦
    ν.1.card + (k + m) = μ.1.card + 1 ∧
      ∀ i < k, μ.1.rowLen (i + 1) - 1 ≤ ν.1.rowLen i ∧ ν.1.rowLen i ≤ μ.1.rowLen i - 1
/-- Membership characterization for `rimRemoveShapes k m μ`. -/
@[simp, grind =] theorem mem_rimRemoveShapes_iff {k m : ℕ} {μ ν : BoxDiagram k m} :
    ν ∈ rimRemoveShapes k m μ ↔
      ν.1.card + (k + m) = μ.1.card + 1 ∧
        ∀ i < k, μ.1.rowLen (i + 1) - 1 ≤ ν.1.rowLen i ∧ ν.1.rowLen i ≤ μ.1.rowLen i - 1 := by
  simp [rimRemoveShapes]
/-- Every shape `ν ∈ rimRemoveShapes k m μ` contains `stripFirstRowCol μ.1`. -/
theorem stripFirstRowCol_le_of_mem_rimRemoveShapes {k m : ℕ} {μ ν : BoxDiagram k m}
    (h : ν ∈ rimRemoveShapes k m μ) : stripFirstRowCol μ.1 ≤ ν.1 :=
  le_of_forall_rowLen_le fun i ↦ by
    rw [rowLen_stripFirstRowCol]
    by_cases hi : i < k
    · exact ((mem_rimRemoveShapes_iff.mp h).2 i hi).1
    · rw [rowLen_eq_zero_of_colLen_le (μ.colLen_zero_le.trans (by omega)), Nat.zero_sub]
      exact Nat.zero_le _

/-- Standard Schubert basis vector `σ_μ` (or `O_μ`) in the free `R`-module
`BoxDiagram k m → R`. -/
def basisVec {R : Type*} [Zero R] [One R] {k m : ℕ} (μ : BoxDiagram k m) :
    BoxDiagram k m → R :=
  Pi.single (M := fun _ ↦ R) μ 1

/-- Unfolds `basisVec`. -/
theorem basisVec_def {R : Type*} [Zero R] [One R] {k m : ℕ} (μ : BoxDiagram k m) :
    (basisVec μ : BoxDiagram k m → R) = Pi.single (M := fun _ ↦ R) μ 1 := (rfl)

@[simp] theorem basisVec_self {R : Type*} [Zero R] [One R] {k m : ℕ} (μ : BoxDiagram k m) :
    basisVec (R := R) μ μ = 1 :=
  Pi.single_eq_same (M := fun _ ↦ R) μ (1 : R)

@[simp] theorem basisVec_of_ne {R : Type*} [Zero R] [One R] {k m : ℕ}
    {μ ν : BoxDiagram k m} (h : ν ≠ μ) :
    basisVec (R := R) μ ν = 0 :=
  Pi.single_eq_of_ne (M := fun _ ↦ R) h (1 : R)

end Papers.arxiv_2510_21653
