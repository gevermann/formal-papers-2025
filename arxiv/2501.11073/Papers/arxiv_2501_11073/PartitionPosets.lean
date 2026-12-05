module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albin Jaldevik, Jan Snellman, "Poset
   probability in two-row partition posets", arXiv:2501.11073 (v5),
   https://arxiv.org/abs/2501.11073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.LatticeChain
public import PaperLib.Combinatorics.Young.SkewAitken
public import PaperLib.Combinatorics.Young.SkewDecomposition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2501_11073.BlockingIdeals
public import Papers.arxiv_2501_11073.Defs
public import Papers.arxiv_2501_11073.TwoRowLimits
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.HookLength.Formula

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partition Posets, Blocking Diagrams, and Hook-Length Expansions

Formalization of Sections 1.4, 3.1–3.5 (`blocking_ideals.tex:653-1029`), and 4.3
(`blocking_ideals.tex:1412`) of Albin Jaldevik and Jan Snellman, "Poset probability in two-row
partition posets" (`arXiv:2501.11073v5`):

* **Section 1.4 & Section 3.2** (`blocking_ideals.tex:351-463, 829-852`): Equivalences between
  linear extensions of `CellPoset lam`, standard Young tableaux, and saturated chains in Young's
  lattice (`linExtCellPosetEquivStandardTableau`, `linExtCount_cellPoset`,
  `linExtBeforeCount_cellPoset_eq_card`, `linExtCount_skewCellPoset`,
  `linExtCellPosetEquivLatticeChain`).
* **Section 3.1** (`blocking_ideals.tex:655-820`, `fig-part`, `def-decorated`,
  `example-lam-small`): Order isomorphism between order ideals of `CellPoset lam` and subdiagrams
  (`lowerSetCellPosetOrderIsoSubdiagram`), cell insertion (`insertCellDiagram`), blocking
  diagrams (`BlockingDiagrams`, `blockingDiagramsEquiv`), skew complement isomorphism
  (`sdiffInsertCellOrderIsoSkewCellPoset`), decorated tableaux (`DecoratedMark`,
  `decoratedTableau`), the partition diagram `fig-part` (`example_fig_part_disjoint`), and
  Example `example-lam-small` (`example_decoratedTableau_fourThreeThree`,
  `example_fourThreeThree_card_blockingIdeals` for `λ = (4, 3, 3)`).
* **Section 3.2 & Section 4.3** (`blocking_ideals.tex:829-916, 1412`, `cor-part-refine`):
  Blocking expansion and splitting for partition posets (`cor_part_refine`,
  `cor_part_prob_refine`, `cor_part_split`) and the `λ = (4, 3, 3)` calculation
  (`example_fourThreeThree_prob`).
* **Section 3.3** (`blocking_ideals.tex:917-932`, `thm-hook-length`): Hook-length
  characterizations and the Frame–Robinson–Thrall hook-length formula (`thm_hook_length`).
* **Section 3.4** (`blocking_ideals.tex:933-954`, `thm-aitken`): Jacobi–Trudi–Aitken
  determinantal formula (`thm_aitken`).
* **Section 3.5** (`blocking_ideals.tex:955-1029`, `def-reduced`, `lemma-reduce`,
  `example-reduce`): Column reduction (`reducedDiagram`, `card_sdiff_reducedDiagram`,
  `hookLength_reducedDiagram`, `skewStandardCount_reducedDiagram`) and Example `example-reduce`
  (`example_skewStandardCount_fourThreeTwo`).

All declarations live inside `namespace Papers.arxiv_2501_11073` under standard Lean axioms.
-/

namespace Papers.arxiv_2501_11073

open scoped Nat

public section

/-! ### Section 1.4 & Section 3.2: Linear Extensions of Partition Posets -/

/-- Section 1.4 (`blocking_ideals.tex:353-355`) and Section 3.2 (`blocking_ideals.tex:840-842`):
canonical bijection between linear extensions of `CellPoset lam` and standard Young tableaux of
shape `lam`. -/
def linExtCellPosetEquivStandardTableau (lam : YoungDiagram) :
    LinExt (CellPoset lam) ≃ TauCeti.StandardYoungTableau lam :=
  (YoungDiagram.standardYoungTableauEquivLinearExtension lam).symm

@[simp] lemma linExtCellPosetEquivStandardTableau_symm_apply_symm (lam : YoungDiagram)
    (T : TauCeti.StandardYoungTableau lam) (c : CellPoset lam) :
    ((linExtCellPosetEquivStandardTableau lam).symm T).1.symm c =
      finCongr (Fintype.card_coe lam.cells).symm (T c) :=
  YoungDiagram.standardYoungTableauEquivLinearExtension_apply_symm lam T c

@[simp] lemma linExtCellPosetEquivStandardTableau_apply (lam : YoungDiagram)
    (e : LinExt (CellPoset lam)) (c : CellPoset lam) :
    linExtCellPosetEquivStandardTableau lam e c =
      finCongr (Fintype.card_coe lam.cells) (e.1.symm c) := by
  have h := linExtCellPosetEquivStandardTableau_symm_apply_symm lam
    (linExtCellPosetEquivStandardTableau lam e) c
  rw [(linExtCellPosetEquivStandardTableau lam).symm_apply_apply] at h
  exact (finCongr (Fintype.card_coe lam.cells).symm).injective (by simpa using h.symm)

/-- Section 3.2 (`blocking_ideals.tex:832-838`): `e(P_λ) = f^λ`. -/
theorem linExtCount_cellPoset (lam : YoungDiagram) :
    linExtCount (CellPoset lam) = TauCeti.standardCount lam := by
  rw [linExtCount_def, YoungDiagram.linearExtensionCount_cell_eq_standardCount]

/-- Section 1.4 (`blocking_ideals.tex:357-359`): `e(P_λ; α < β)` equals the number of standard
Young tableaux of shape `λ` with a smaller entry at `α` than at `β`. -/
theorem linExtBeforeCount_cellPoset_eq_card (lam : YoungDiagram) (α β : CellPoset lam) :
    linExtBeforeCount (CellPoset lam) α β =
      Fintype.card {T : TauCeti.StandardYoungTableau lam // T α < T β} := by
  have heq : LinExtBefore (CellPoset lam) α β ≃
      {T : TauCeti.StandardYoungTableau lam // T α < T β} :=
    Equiv.subtypeEquiv (linExtCellPosetEquivStandardTableau lam) fun e ↦ by
      simp only [linExtCellPosetEquivStandardTableau_apply, Fin.lt_def, finCongr_apply,
        Fin.val_cast]
  rw [linExtBeforeCount_def, Nat.card_congr heq, Nat.card_eq_fintype_card]

/-- Section 3.2 (`blocking_ideals.tex:834-838`): `e(P_{λ / μ}) = f^{λ / μ}` when `μ ≤ λ`. -/
theorem linExtCount_skewCellPoset {μ lam : YoungDiagram} (h : μ ≤ lam) :
    linExtCount (SkewCellPoset μ lam) = μ.skewStandardCount lam := by
  have hcard : Fintype.card (SkewCellPoset μ lam) = lam.card - μ.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h)]
  let toFun : LinExt (SkewCellPoset μ lam) → TauCeti.SkewStandardYoungTableau μ lam := fun e ↦
    { le := h
      labeling := e.1.symm.trans (finCongr hcard)
      row_strict' := fun a b hi hj ↦ by
        have hlt : a < b := lt_of_le_of_ne (Prod.le_def.mpr ⟨hi.le, hj.le⟩)
          fun heq ↦ hj.ne (congrArg (fun x : SkewCellPoset μ lam ↦ x.1.2) heq)
        exact Fin.lt_def.mpr (Fin.lt_def.mp (e.2.symm_lt_of_lt hlt))
      col_strict' := fun a b hj hi ↦ by
        have hlt : a < b := lt_of_le_of_ne (Prod.le_def.mpr ⟨hi.le, hj.le⟩)
          fun heq ↦ hi.ne (congrArg (fun x : SkewCellPoset μ lam ↦ x.1.1) heq)
        exact Fin.lt_def.mpr (Fin.lt_def.mp (e.2.symm_lt_of_lt hlt)) }
  let invFun : TauCeti.SkewStandardYoungTableau μ lam → LinExt (SkewCellPoset μ lam) := fun T ↦
    ⟨(T.labeling.trans (finCongr hcard.symm)).symm,
      Equiv.isLinearExtension_iff_monotone_symm.mpr fun a b hab ↦ by
        obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp a.2
        obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.mp b.2
        have hle1 : a.1.1 ≤ b.1.1 := (Prod.le_def.mp hab).1
        have hle2 : a.1.2 ≤ b.1.2 := (Prod.le_def.mp hab).2
        have hc_lam : (a.1.1, b.1.2) ∈ lam.cells :=
          (YoungDiagram.mem_cells _).mpr
            (lam.isLowerSet (Prod.le_def.mpr ⟨hle1, le_rfl⟩) ((YoungDiagram.mem_cells _).mp hb1))
        have hc_not_mu : (a.1.1, b.1.2) ∉ μ.cells := fun hcm ↦ by
          have hle : a.1 ≤ (a.1.1, b.1.2) := Prod.le_def.mpr ⟨le_rfl, hle2⟩
          exact ha2 ((YoungDiagram.mem_cells a.1).mpr
            (μ.isLowerSet hle ((YoungDiagram.mem_cells (a.1.1, b.1.2)).mp hcm)))
        let c : SkewCellPoset μ lam := ⟨(a.1.1, b.1.2), Finset.mem_sdiff.mpr ⟨hc_lam, hc_not_mu⟩⟩
        have h1 : T.labeling a ≤ T.labeling c := by
          rcases eq_or_lt_of_le hle2 with heq | hlt
          · have : a = c := Subtype.ext (Prod.ext rfl heq)
            rw [this]
          · exact (T.row_strict' a c rfl hlt).le
        have h2 : T.labeling c ≤ T.labeling b := by
          rcases eq_or_lt_of_le hle1 with heq | hlt
          · have : c = b := Subtype.ext (Prod.ext heq rfl)
            rw [this]
          · exact (T.col_strict' c b rfl hlt).le
        exact Fin.le_def.mpr (Fin.le_def.mp (h1.trans h2))⟩
  have heq : LinExt (SkewCellPoset μ lam) ≃ TauCeti.SkewStandardYoungTableau μ lam :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun e ↦ Subtype.ext (Equiv.ext fun i ↦ by simp [toFun, invFun])
      right_inv := fun ⟨_, _, _, _⟩ ↦ by congr 1 }
  rw [linExtCount_eq_natCard, YoungDiagram.skewStandardCount_def, Nat.card_congr heq,
    Nat.card_eq_fintype_card]

/-- Section 1.4 (`blocking_ideals.tex:363-369`) and Section 3.2 (`blocking_ideals.tex:843-844`):
canonical bijection between linear extensions of `CellPoset lam` and saturated chains in Young's
lattice from `⊥` to `lam`. -/
def linExtCellPosetEquivLatticeChain (lam : YoungDiagram) :
    LinExt (CellPoset lam) ≃ YoungDiagram.LatticeChain lam :=
  (linExtCellPosetEquivStandardTableau lam).trans
    (TauCeti.StandardYoungTableau.equivLatticeChain lam)

/-! ### Section 3.1: Blocking Ideals for Partition Posets -/

/-- Section 3.1 (`blocking_ideals.tex:662-669`): order isomorphism between order ideals of
`CellPoset lam` and Young subdiagrams `ν ≤ lam`. -/
noncomputable def lowerSetCellPosetOrderIsoSubdiagram (lam : YoungDiagram) :
    LowerSet (CellPoset lam) ≃o {ν : YoungDiagram // ν ≤ lam} where
  toFun I := by
    classical
    refine ⟨{ cells := lam.cells.filter fun c ↦ ∃ h : c ∈ lam, (⟨c, h⟩ : CellPoset lam) ∈ I
              isLowerSet := by
                intro x y hyx hx
                rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hx ⊢
                obtain ⟨hx_lam, h, hxI⟩ := hx
                have hy_lam : y ∈ lam := (YoungDiagram.mem_cells _).mpr
                  (lam.isLowerSet hyx (Finset.mem_coe.mpr ((YoungDiagram.mem_cells _).mp hx_lam)))
                exact ⟨hy_lam, hy_lam, SetLike.mem_coe.mp (I.lower
                  (show (⟨y, hy_lam⟩ : CellPoset lam) ≤ ⟨x, h⟩ from hyx)
                  (SetLike.mem_coe.mpr hxI))⟩ },
      fun c hc ↦ (Finset.mem_filter.mp hc).1⟩
  invFun ν :=
    ⟨{x : CellPoset lam | x.1 ∈ ν.1}, fun _ _ hyx hx ↦
      (YoungDiagram.mem_cells _).mpr
        (ν.1.isLowerSet hyx (Finset.mem_coe.mpr ((YoungDiagram.mem_cells _).mp hx)))⟩
  left_inv I := by
    classical
    ext x
    change x.1 ∈ (lam.cells.filter fun c ↦ ∃ h : c ∈ lam, (⟨c, h⟩ : CellPoset lam) ∈ I) ↔
      x ∈ I
    rw [Finset.mem_filter, YoungDiagram.mem_cells]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨x.2, x.2, hx⟩⟩
  right_inv ν := by
    classical
    ext c
    change c ∈ (lam.cells.filter fun c ↦ ∃ h : c ∈ lam, (⟨c, h⟩ : CellPoset lam) ∈
      (⟨{x : CellPoset lam | x.1 ∈ ν.1}, fun _ _ hyx hx ↦ ν.1.isLowerSet hyx hx⟩ :
        LowerSet (CellPoset lam))) ↔ c ∈ ν.1.cells
    rw [Finset.mem_filter, YoungDiagram.mem_cells]
    exact ⟨fun ⟨_, _, hc⟩ ↦ hc, fun hc ↦ ⟨ν.2 hc, ν.2 hc, hc⟩⟩
  map_rel_iff' {I₁ I₂} := by
    classical
    change (∀ c, c ∈ lam.cells.filter (fun c ↦ ∃ h : c ∈ lam, (⟨c, h⟩ : CellPoset lam) ∈ I₁) →
      c ∈ lam.cells.filter (fun c ↦ ∃ h : c ∈ lam, (⟨c, h⟩ : CellPoset lam) ∈ I₂)) ↔ I₁ ≤ I₂
    simp only [Finset.mem_filter, YoungDiagram.mem_cells]
    exact ⟨fun h x hx ↦ (h x.1 ⟨x.2, x.2, hx⟩).2.2,
      fun h _ ⟨hc, _, hx⟩ ↦ ⟨hc, hc, h hx⟩⟩

@[simp] lemma mem_lowerSetCellPosetOrderIsoSubdiagram (lam : YoungDiagram)
    (I : LowerSet (CellPoset lam)) (c : ℕ × ℕ) :
    c ∈ (lowerSetCellPosetOrderIsoSubdiagram lam I).1 ↔
      ∃ h : c ∈ lam, (⟨c, h⟩ : CellPoset lam) ∈ I := by
  classical
  change c ∈ (lam.cells.filter fun c ↦ ∃ h : c ∈ lam, (⟨c, h⟩ : CellPoset lam) ∈ I) ↔ _
  rw [Finset.mem_filter, YoungDiagram.mem_cells]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

@[simp] lemma mem_lowerSetCellPosetOrderIsoSubdiagram_symm (lam : YoungDiagram)
    (ν : {ν : YoungDiagram // ν ≤ lam}) (x : CellPoset lam) :
    x ∈ (lowerSetCellPosetOrderIsoSubdiagram lam).symm ν ↔ x.1 ∈ ν.1 := by
  rw [lowerSetCellPosetOrderIsoSubdiagram]
  rfl

/-- Adjoining a cell `α` to a Young diagram `T` when `T ∪ {α}` is a lower set produces a
Young diagram. -/
def insertCellDiagram (T : YoungDiagram) (α : ℕ × ℕ)
    (h : IsLowerSet (insert α (T : Set (ℕ × ℕ)))) : YoungDiagram where
  cells := insert α T.cells
  isLowerSet := fun x _ hyx hx ↦ by
    have hx' : x ∈ insert α (T : Set (ℕ × ℕ)) := by
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ hxT
    rcases h hyx hx' with rfl | hyT
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hyT

@[simp] lemma mem_insertCellDiagram (T : YoungDiagram) (α : ℕ × ℕ)
    (h : IsLowerSet (insert α (T : Set (ℕ × ℕ)))) (c : ℕ × ℕ) :
    c ∈ insertCellDiagram T α h ↔ c = α ∨ c ∈ T := by
  rw [insertCellDiagram]
  exact Finset.mem_insert

lemma insertCellDiagram_le_of_mem {T lam : YoungDiagram} {α : ℕ × ℕ}
    (hT : T ≤ lam) (hα : α ∈ lam) (h : IsLowerSet (insert α (T : Set (ℕ × ℕ)))) :
    insertCellDiagram T α h ≤ lam := by
  intro c hc
  rcases (mem_insertCellDiagram T α h c).mp hc with rfl | hcT
  · exact hα
  · exact hT hcT

/-- Section 3.1 (`blocking_ideals.tex:662`): blocking diagrams for `(α, β)` inside a Young
diagram `λ`: subdiagrams `T ≤ λ` omitting `α` and `β` such that `T ∪ {α}` is again a Young
diagram. -/
def BlockingDiagrams (lam : YoungDiagram) (α β : ℕ × ℕ) : Set YoungDiagram :=
  {T : YoungDiagram | T ≤ lam ∧ α ∉ T ∧ β ∉ T ∧ IsLowerSet (insert α (T : Set (ℕ × ℕ)))}

@[simp] lemma mem_blockingDiagrams_iff {lam : YoungDiagram} {α β : ℕ × ℕ} {T : YoungDiagram} :
    T ∈ BlockingDiagrams lam α β ↔
      T ≤ lam ∧ α ∉ T ∧ β ∉ T ∧ IsLowerSet (insert α (T : Set (ℕ × ℕ))) := by
  rw [BlockingDiagrams]
  rfl

lemma finite_blockingDiagrams (lam : YoungDiagram) (α β : ℕ × ℕ) :
    (BlockingDiagrams lam α β).Finite := by
  have hsub : BlockingDiagrams lam α β ⊆
      Subtype.val '' (Set.univ : Set {ν : YoungDiagram // ν ≤ lam}) := by
    intro T hT
    exact ⟨⟨T, ((mem_blockingDiagrams_iff).mp hT).1⟩, Set.mem_univ _, rfl⟩
  exact Set.Finite.subset (Set.toFinite _) hsub

/-- Section 3.1 (`blocking_ideals.tex:662`): canonical bijection between blocking ideals of
`CellPoset lam` and blocking subdiagrams of `lam`. -/
noncomputable def blockingDiagramsEquiv (lam : YoungDiagram) (α β : CellPoset lam) :
    BlockingIdeals (CellPoset lam) α β ≃ ↥(BlockingDiagrams lam α.1 β.1) where
  toFun I := by
    refine ⟨(lowerSetCellPosetOrderIsoSubdiagram lam I.1).1, (mem_blockingDiagrams_iff).mpr ?_⟩
    obtain ⟨hα, hβ, hins⟩ := (mem_blockingIdeals_iff).mp I.2
    refine ⟨(lowerSetCellPosetOrderIsoSubdiagram lam I.1).2,
      fun h ↦ hα ((mem_lowerSetCellPosetOrderIsoSubdiagram lam I.1 α.1).mp h).2,
      fun h ↦ hβ ((mem_lowerSetCellPosetOrderIsoSubdiagram lam I.1 β.1).mp h).2, ?_⟩
    intro x y hyx hx
    rcases hx with rfl | hxT
    · have hy_lam : y ∈ lam := lam.isLowerSet hyx α.2
      rcases hins (show (⟨y, hy_lam⟩ : CellPoset lam) ≤ α from hyx)
          (Set.mem_insert α (I.1 : Set (CellPoset lam))) with hya | hyI
      · exact Or.inl (congrArg Subtype.val hya)
      · exact Or.inr ((mem_lowerSetCellPosetOrderIsoSubdiagram lam I.1 y).mpr ⟨hy_lam, hyI⟩)
    · obtain ⟨hx_lam, hxI⟩ := (mem_lowerSetCellPosetOrderIsoSubdiagram lam I.1 x).mp hxT
      have hy_lam : y ∈ lam := lam.isLowerSet hyx hx_lam
      rcases hins (show (⟨y, hy_lam⟩ : CellPoset lam) ≤ ⟨x, hx_lam⟩ from hyx)
          (Set.mem_insert_of_mem α hxI) with hya | hyI
      · exact Or.inl (congrArg Subtype.val hya)
      · exact Or.inr ((mem_lowerSetCellPosetOrderIsoSubdiagram lam I.1 y).mpr ⟨hy_lam, hyI⟩)
  invFun T := by
    have hT := (mem_blockingDiagrams_iff).mp T.2
    refine ⟨(lowerSetCellPosetOrderIsoSubdiagram lam).symm ⟨T.1, hT.1⟩,
      (mem_blockingIdeals_iff).mpr ⟨?_, ?_, fun x y hyx hx ↦ ?_⟩⟩
    · rw [mem_lowerSetCellPosetOrderIsoSubdiagram_symm]; exact hT.2.1
    · rw [mem_lowerSetCellPosetOrderIsoSubdiagram_symm]; exact hT.2.2.1
    · rcases hx with hxα | hxI
      · have hxa : x.1 = α.1 := congrArg Subtype.val hxα
        have hyx' : y.1 ≤ α.1 := hxa ▸ hyx
        rcases hT.2.2.2 hyx' (Set.mem_insert α.1 (T.1 : Set (ℕ × ℕ))) with hya | hyT
        · exact Or.inl (Subtype.ext hya)
        · refine Or.inr ?_
          change y ∈ (lowerSetCellPosetOrderIsoSubdiagram lam).symm ⟨T.1, hT.1⟩
          rw [mem_lowerSetCellPosetOrderIsoSubdiagram_symm]
          exact hyT
      · rw [SetLike.mem_coe, mem_lowerSetCellPosetOrderIsoSubdiagram_symm] at hxI
        rcases hT.2.2.2 hyx (Set.mem_insert_of_mem α.1 hxI) with hya | hyT
        · exact Or.inl (Subtype.ext hya)
        · refine Or.inr ?_
          change y ∈ (lowerSetCellPosetOrderIsoSubdiagram lam).symm ⟨T.1, hT.1⟩
          rw [mem_lowerSetCellPosetOrderIsoSubdiagram_symm]
          exact hyT
  left_inv I := Subtype.ext ((lowerSetCellPosetOrderIsoSubdiagram lam).symm_apply_apply I.1)
  right_inv T := Subtype.ext
    (congrArg (Subtype.val : {ν : YoungDiagram // ν ≤ lam} → YoungDiagram)
      ((lowerSetCellPosetOrderIsoSubdiagram lam).apply_symm_apply
        ⟨T.1, ((mem_blockingDiagrams_iff).mp T.2).1⟩))

@[simp] lemma blockingDiagramsEquiv_apply_val (lam : YoungDiagram) (α β : CellPoset lam)
    (I : BlockingIdeals (CellPoset lam) α β) :
    (blockingDiagramsEquiv lam α β I).1 = (lowerSetCellPosetOrderIsoSubdiagram lam I.1).1 := by
  rw [blockingDiagramsEquiv]
  rfl

/-- Section 3.1 (`blocking_ideals.tex:663`): order isomorphism identifying `P_λ \ (T ∪ {α})` with
`SkewCellPoset (T ∪ {α}) λ`. -/
def sdiffInsertCellOrderIsoSkewCellPoset (lam : YoungDiagram) (T : YoungDiagram) (α : ℕ × ℕ)
    (_hT : T ≤ lam) (hα : α ∈ lam) (hlow : IsLowerSet (insert α (T : Set (ℕ × ℕ)))) :
    ↥((insert (⟨α, hα⟩ : CellPoset lam) {x : CellPoset lam | x.1 ∈ T})ᶜ) ≃o
      SkewCellPoset (insertCellDiagram T α hlow) lam where
  toFun x :=
    ⟨x.1.1, Finset.mem_sdiff.mpr ⟨x.1.2, fun hx ↦ by
      rcases (mem_insertCellDiagram T α hlow x.1.1).mp hx with hxα | hxT
      · exact x.2 (Or.inl (Subtype.ext hxα))
      · exact x.2 (Or.inr hxT)⟩⟩
  invFun y :=
    ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, fun hy ↦ by
      have hnot := (Finset.mem_sdiff.mp y.2).2
      rcases hy with hyα | hyT
      · exact hnot ((mem_insertCellDiagram T α hlow y.1).mpr (Or.inl (congrArg Subtype.val hyα)))
      · exact hnot ((mem_insertCellDiagram T α hlow y.1).mpr (Or.inr hyT))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Section 3.1 (`def-decorated`, `blocking_ideals.tex:677-683`): cell labels for the decorated
tableau of a partition poset `P_λ` relative to `(α, β)`. -/
inductive DecoratedMark : Type
  | F
  | V
  | alpha
  | beta
  | o
  deriving DecidableEq, Repr

/-- Computable membership decision for `constantIdeal (CellPoset lam) α`. -/
scoped instance instDecidableMemConstantIdealCellPoset (lam : YoungDiagram)
    (α c : CellPoset lam) : Decidable (c ∈ constantIdeal (CellPoset lam) α) :=
  decidable_of_iff (c ≤ α ∧ ¬ α ≤ c)
    (by simp only [mem_constantIdeal_iff, lt_iff_le_not_ge])

/-- Computable membership decision for `variablePart (CellPoset lam) α β`. -/
scoped instance instDecidableMemVariablePartCellPoset (lam : YoungDiagram)
    (α β c : CellPoset lam) : Decidable (c ∈ variablePart (CellPoset lam) α β) :=
  decidable_of_iff (¬ α ≤ c ∧ ¬ β ≤ c ∧ ¬ c ≤ α)
    (mem_variablePart_iff (P := CellPoset lam)).symm

/-- Section 3.1 (`def-decorated`, `blocking_ideals.tex:677-683`): the decorated tableau of `lam`
relative to `(α, β)`, marking `α` as `.alpha` (`'1'`), `β` as `.beta` (`'2'`), the fixed part
`constantIdeal (CellPoset lam) α` as `.F`, the variable part `variablePart (CellPoset lam) α β`
as `.V`, and remaining cells as `.o`. -/
def decoratedTableau (lam : YoungDiagram) (α β : CellPoset lam)
    (c : CellPoset lam) : DecoratedMark :=
  if c = α then .alpha
  else if c = β then .beta
  else if c ∈ constantIdeal (CellPoset lam) α then .F
  else if c ∈ variablePart (CellPoset lam) α β then .V
  else .o

lemma decoratedTableau_def (lam : YoungDiagram) (α β c : CellPoset lam) :
    decoratedTableau lam α β c =
      if c = α then .alpha
      else if c = β then .beta
      else if c ∈ constantIdeal (CellPoset lam) α then .F
      else if c ∈ variablePart (CellPoset lam) α β then .V
      else .o := by
  rw [decoratedTableau]

@[simp] lemma decoratedTableau_alpha (lam : YoungDiagram) (α β : CellPoset lam) :
    decoratedTableau lam α β α = .alpha := by
  rw [decoratedTableau_def]
  simp

@[simp] lemma decoratedTableau_beta (lam : YoungDiagram) {α β : CellPoset lam} (h : α ≠ β) :
    decoratedTableau lam α β β = .beta := by
  rw [decoratedTableau_def]
  simp [h.symm]

/-- Section 3.1 (`def-decorated`, `blocking_ideals.tex:677-683`): for incomparable `α, β`, a cell
of `P_λ` carries mark `.F` iff it lies in the fixed part `A_{P_λ}(α)`. -/
lemma decoratedTableau_eq_F_iff (lam : YoungDiagram) {α β : CellPoset lam}
    (h : Incomparable α β) (c : CellPoset lam) :
    decoratedTableau lam α β c = .F ↔ c ∈ constantIdeal (CellPoset lam) α := by
  rw [decoratedTableau_def]
  split_ifs with hcα hcβ hcF hcV
  · subst hcα
    simp
  · subst hcβ
    exact ⟨fun heq ↦ absurd heq (by decide),
      fun hlt ↦ h.not_ge ((mem_constantIdeal_iff).mp hlt).le⟩
  · simp [hcF]
  · simp [hcF]
  · simp [hcF]

/-- Section 3.1 (`def-decorated`, `blocking_ideals.tex:677-683`): for incomparable `α, β`, a cell
of `P_λ` carries mark `.V` iff it lies in the variable part `G_{P_λ}(α, β)`. -/
lemma decoratedTableau_eq_V_iff (lam : YoungDiagram) {α β : CellPoset lam}
    (_h : Incomparable α β) (c : CellPoset lam) :
    decoratedTableau lam α β c = .V ↔ c ∈ variablePart (CellPoset lam) α β := by
  rw [decoratedTableau_def]
  split_ifs with hcα hcβ hcF hcV
  · subst hcα
    simp
  · subst hcβ
    simp
  · rw [mem_constantIdeal_iff] at hcF
    rw [mem_variablePart_iff]
    exact ⟨fun heq ↦ absurd heq (by decide), fun ⟨_, _, hnc⟩ ↦ absurd hcF.le hnc⟩
  · simp [hcV]
  · simp [hcV]

/-- Section 3.1 (`def-decorated`, `blocking_ideals.tex:677-683`): for incomparable `α, β`, a cell
of `P_λ` carries mark `.o` iff it lies in `(V_{P_λ}(α) ∪ V_{P_λ}(β)) \ {α, β}`. -/
lemma decoratedTableau_eq_o_iff (lam : YoungDiagram) {α β : CellPoset lam}
    (h : Incomparable α β) (c : CellPoset lam) :
    decoratedTableau lam α β c = .o ↔ (α ≤ c ∨ β ≤ c) ∧ c ≠ α ∧ c ≠ β := by
  rw [decoratedTableau_def]
  split_ifs with hcα hcβ hcF hcV
  · simp [hcα]
  · simp [hcβ]
  · rw [mem_constantIdeal_iff] at hcF
    refine ⟨fun heq ↦ absurd heq (by decide), fun ⟨hge, _⟩ ↦ ?_⟩
    rcases hge with hαc | hβc
    · exact absurd (lt_of_le_of_lt hαc hcF) (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt hβc hcF).le h.not_ge
  · rw [mem_variablePart_iff] at hcV
    refine ⟨fun heq ↦ absurd heq (by decide), fun ⟨hge, _⟩ ↦ ?_⟩
    rcases hge with hαc | hβc
    · exact absurd hαc hcV.1
    · exact absurd hβc hcV.2.1
  · rw [mem_constantIdeal_iff] at hcF
    rw [mem_variablePart_iff] at hcV
    have hncα : ¬ c ≤ α := fun hcα' ↦ hcF (lt_of_le_of_ne hcα' hcα)
    refine ⟨fun _ ↦ ⟨?_, hcα, hcβ⟩, fun _ ↦ rfl⟩
    by_contra hnot
    rw [not_or] at hnot
    exact hcV ⟨hnot.1, hnot.2, hncα⟩

/-- Section 3.1 (`fig-part`, `blocking_ideals.tex:671-675`): for `λ = (9, 9, 8, 7, 5, 5, 2, 1)`,
`α = (2, 3)` (1-indexed `(3, 4)`), and `β = (1, 6)` (1-indexed `(2, 7)`), `α` and `β` are
incomparable, `A_{P_λ}(α)` and `G_{P_λ}(α, β)` are disjoint with union `D_{P_λ}(α, β)`, and
the cells marked `'o'` are precisely `(V_{P_λ}(α) ∪ V_{P_λ}(β)) \ {α, β}`. -/
theorem example_fig_part_disjoint :
    let lam := YoungDiagram.ofRowLens [9, 9, 8, 7, 5, 5, 2, 1] (by decide)
    let α : CellPoset lam := ⟨(2, 3), by decide⟩
    let β : CellPoset lam := ⟨(1, 6), by decide⟩
    Incomparable α β ∧
      Disjoint (constantIdeal (CellPoset lam) α) (variablePart (CellPoset lam) α β) ∧
      completeIdeal (CellPoset lam) α β =
        constantIdeal (CellPoset lam) α ∪ variablePart (CellPoset lam) α β ∧
      (∀ c : CellPoset lam,
        decoratedTableau lam α β c = .o ↔ (α ≤ c ∨ β ≤ c) ∧ c ≠ α ∧ c ≠ β) := by
  intro lam α β
  have hinc : Incomparable α β := by rw [incomparable_iff]; decide
  have hdisj : Disjoint (constantIdeal (CellPoset lam) α) (variablePart (CellPoset lam) α β) := by
    rw [Set.disjoint_left]
    intro z hzA hzV
    rw [mem_constantIdeal_iff] at hzA
    rw [mem_variablePart_iff] at hzV
    exact hzV.2.2 hzA.le
  have hunion : completeIdeal (CellPoset lam) α β =
      constantIdeal (CellPoset lam) α ∪ variablePart (CellPoset lam) α β := by
    rw [variablePart_eq_sdiff]
    refine (Set.union_sdiff_cancel fun z hzA ↦ ?_).symm
    rw [mem_constantIdeal_iff] at hzA
    rw [mem_completeIdeal_iff]
    exact ⟨not_le_of_gt hzA, fun hβz ↦ hinc.not_ge (hβz.trans hzA.le)⟩
  exact ⟨hinc, hdisj, hunion, fun c ↦ decoratedTableau_eq_o_iff lam hinc c⟩

private def cellPosetSubdiagramOrderIso {T lam : YoungDiagram} (hT : T ≤ lam) :
    ↥({x : CellPoset lam | x.1 ∈ T}) ≃o CellPoset T where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hT y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem le_ofRowLens {w₁ w₂ : List ℕ} {hw₁ : w₁.SortedGE} {hw₂ : w₂.SortedGE}
    (hlen : w₁.length ≤ w₂.length)
    (hrows : ∀ i : Fin w₁.length, w₁[i.1] ≤ w₂[i.1]'(lt_of_lt_of_le i.2 hlen)) :
    YoungDiagram.ofRowLens w₁ hw₁ ≤ YoungDiagram.ofRowLens w₂ hw₂ := fun ⟨_, _⟩ hij ↦
  YoungDiagram.mem_ofRowLens.mpr
    ⟨lt_of_lt_of_le (YoungDiagram.mem_ofRowLens.mp hij).1 hlen,
      lt_of_lt_of_le (YoungDiagram.mem_ofRowLens.mp hij).2
        (hrows ⟨_, (YoungDiagram.mem_ofRowLens.mp hij).1⟩)⟩

private lemma isLowerSet_insert_one_two_of_sub (T : YoungDiagram)
    (h00 : (0, 0) ∈ T) (h01 : (0, 1) ∈ T) (h02 : (0, 2) ∈ T)
    (h10 : (1, 0) ∈ T) (h11 : (1, 1) ∈ T) :
    IsLowerSet (insert (1, 2) (T : Set (ℕ × ℕ))) := by
  rintro x ⟨r, c⟩ hyx hx
  rcases hx with rfl | hxT
  · obtain ⟨hr, hc⟩ := Prod.le_def.mp hyx
    dsimp only at hr hc
    rcases (by omega : (r = 1 ∧ c = 2) ∨ (r = 0 ∧ c = 0) ∨ (r = 0 ∧ c = 1) ∨
        (r = 0 ∧ c = 2) ∨ (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ h00
    · exact Set.mem_insert_of_mem _ h01
    · exact Set.mem_insert_of_mem _ h02
    · exact Set.mem_insert_of_mem _ h10
    · exact Set.mem_insert_of_mem _ h11
  · exact Set.mem_insert_of_mem _ (T.isLowerSet hyx hxT)

private noncomputable def fourThreeThreeDiagrams : Finset YoungDiagram := by
  classical
  exact {YoungDiagram.ofRowLens [4, 2, 1] (by decide),
         YoungDiagram.ofRowLens [4, 2] (by decide),
         YoungDiagram.ofRowLens [3, 2] (by decide),
         YoungDiagram.ofRowLens [3, 2, 1] (by decide)}

private lemma fourThreeThree_blockingDiagrams_eq :
    (finite_blockingDiagrams (YoungDiagram.ofRowLens [4, 3, 3] (by decide)) (1, 2) (2,
      1)).toFinset = fourThreeThreeDiagrams := by
  classical
  let lam := YoungDiagram.ofRowLens [4, 3, 3] (by decide)
  let T₁ := YoungDiagram.ofRowLens [4, 2, 1] (by decide)
  let T₂ := YoungDiagram.ofRowLens [4, 2] (by decide)
  let T₃ := YoungDiagram.ofRowLens [3, 2] (by decide)
  let T₄ := YoungDiagram.ofRowLens [3, 2, 1] (by decide)
  ext T
  rw [Set.Finite.mem_toFinset, mem_blockingDiagrams_iff]
  have hmem : T ∈ fourThreeThreeDiagrams ↔ T = T₁ ∨ T = T₂ ∨ T = T₃ ∨ T = T₄ := by
    simp [fourThreeThreeDiagrams, T₁, T₂, T₃, T₄]
  rw [hmem]
  constructor
  · rintro ⟨hT, h12, h21, hins⟩
    have h00 : (0, 0) ∈ T :=
      (hins (by decide : (0, 0) ≤ (1, 2)) (Set.mem_insert _ _)).resolve_left (by decide)
    have h01 : (0, 1) ∈ T :=
      (hins (by decide : (0, 1) ≤ (1, 2)) (Set.mem_insert _ _)).resolve_left (by decide)
    have h02 : (0, 2) ∈ T :=
      (hins (by decide : (0, 2) ≤ (1, 2)) (Set.mem_insert _ _)).resolve_left (by decide)
    have h10 : (1, 0) ∈ T :=
      (hins (by decide : (1, 0) ≤ (1, 2)) (Set.mem_insert _ _)).resolve_left (by decide)
    have h11 : (1, 1) ∈ T :=
      (hins (by decide : (1, 1) ≤ (1, 2)) (Set.mem_insert _ _)).resolve_left (by decide)
    have h22 : (2, 2) ∉ T :=
      fun h ↦ h21 (T.isLowerSet (by decide : (2, 1) ≤ (2, 2)) h)
    have h13 : (1, 3) ∉ T := fun h ↦ absurd (hT h) (by decide)
    have h23 : (2, 3) ∉ T := fun h ↦ absurd (hT h) (by decide)
    have hbd : ∀ r c : ℕ, 3 ≤ r ∨ 4 ≤ c → (r, c) ∉ T := fun r c hrc h ↦ by
      rcases YoungDiagram.mem_ofRowLens.mp (hT h) with ⟨hr, hc⟩
      have hr' : r < 3 := hr
      rcases hrc with hr3 | hc4
      · exact absurd hr' (by omega)
      · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
          (simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc; omega)
    have finish : ∀ U : YoungDiagram, (∀ r c : ℕ, 3 ≤ r ∨ 4 ≤ c → (r, c) ∉ U) →
        ((0, 3) ∈ T ↔ (0, 3) ∈ U) → ((2, 0) ∈ T ↔ (2, 0) ∈ U) →
        ((0, 0) ∈ U ∧ (0, 1) ∈ U ∧ (0, 2) ∈ U ∧ (1, 0) ∈ U ∧ (1, 1) ∈ U ∧
         (1, 2) ∉ U ∧ (1, 3) ∉ U ∧ (2, 1) ∉ U ∧ (2, 2) ∉ U ∧ (2, 3) ∉ U) → T = U := by
      rintro U hU H03 H20 ⟨U00, U01, U02, U10, U11, U12, U13, U21, U22, U23⟩
      ext ⟨r, c⟩
      by_cases hrc : 3 ≤ r ∨ 4 ≤ c
      · exact ⟨fun h ↦ absurd h (hbd r c hrc), fun h ↦ absurd h (hU r c hrc)⟩
      · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
          rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
        · exact ⟨fun _ ↦ U00, fun _ ↦ h00⟩
        · exact ⟨fun _ ↦ U01, fun _ ↦ h01⟩
        · exact ⟨fun _ ↦ U02, fun _ ↦ h02⟩
        · exact H03
        · exact ⟨fun _ ↦ U10, fun _ ↦ h10⟩
        · exact ⟨fun _ ↦ U11, fun _ ↦ h11⟩
        · exact ⟨fun h ↦ absurd h h12, fun h ↦ absurd h U12⟩
        · exact ⟨fun h ↦ absurd h h13, fun h ↦ absurd h U13⟩
        · exact H20
        · exact ⟨fun h ↦ absurd h h21, fun h ↦ absurd h U21⟩
        · exact ⟨fun h ↦ absurd h h22, fun h ↦ absurd h U22⟩
        · exact ⟨fun h ↦ absurd h h23, fun h ↦ absurd h U23⟩
    have hbdU : ∀ (w : List ℕ) (hw : w.SortedGE), w.length ≤ 3 → (∀ x ∈ w, x ≤ 4) →
        ∀ r c : ℕ, 3 ≤ r ∨ 4 ≤ c → (r, c) ∉ YoungDiagram.ofRowLens w hw := by
      intro w hw hwl hwx r c hrc h
      rcases YoungDiagram.mem_ofRowLens.mp h with ⟨hr, hc⟩
      rcases hrc with hr3 | hc4
      · exact absurd hr (by omega)
      · exact absurd (lt_of_lt_of_le hc (hwx w[r] (List.getElem_mem hr))) (by omega)
    by_cases h03 : (0, 3) ∈ T <;> by_cases h20 : (2, 0) ∈ T
    · left; exact finish T₁ (hbdU [4, 2, 1] (by decide) (by decide) (by decide))
        (by simp only [h03]; decide) (by simp only [h20]; decide) (by decide)
    · right; left; exact finish T₂ (hbdU [4, 2] (by decide) (by decide) (by decide))
        (by simp only [h03]; decide) (by simp only [h20]; decide) (by decide)
    · right; right; right; exact finish T₄ (hbdU [3, 2, 1] (by decide) (by decide) (by decide))
        (by simp only [h03]; decide) (by simp only [h20]; decide) (by decide)
    · right; right; left; exact finish T₃ (hbdU [3, 2] (by decide) (by decide) (by decide))
        (by simp only [h03]; decide) (by simp only [h20]; decide) (by decide)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨le_ofRowLens (by decide) (by decide), by decide, by decide,
        isLowerSet_insert_one_two_of_sub _ (by decide) (by decide) (by decide) (by decide)
          (by decide)⟩
    · exact ⟨le_ofRowLens (by decide) (by decide), by decide, by decide,
        isLowerSet_insert_one_two_of_sub _ (by decide) (by decide) (by decide) (by decide)
          (by decide)⟩
    · exact ⟨le_ofRowLens (by decide) (by decide), by decide, by decide,
        isLowerSet_insert_one_two_of_sub _ (by decide) (by decide) (by decide) (by decide)
          (by decide)⟩
    · exact ⟨le_ofRowLens (by decide) (by decide), by decide, by decide,
        isLowerSet_insert_one_two_of_sub _ (by decide) (by decide) (by decide) (by decide)
          (by decide)⟩

/-- Section 3.1 (`example-lam-small`, `blocking_ideals.tex:685-730`): for `λ = (4, 3, 3)`,
`α = (1, 2)` (1-indexed `(2, 3)`), and `β = (2, 1)` (1-indexed `(3, 2)`), there are `4` blocking
ideals for `(α, β)`. -/
theorem example_fourThreeThree_card_blockingIdeals :
    let lam := YoungDiagram.ofRowLens [4, 3, 3] (by decide)
    Fintype.card (BlockingIdeals (CellPoset lam) ⟨(1, 2), by decide⟩ ⟨(2, 1), by decide⟩) = 4 := by
  classical
  intro lam
  have heq : ↥(BlockingDiagrams lam (1, 2) (2, 1)) ≃
      ↥(finite_blockingDiagrams lam (1, 2) (2, 1)).toFinset :=
    { toFun := fun T ↦ ⟨T.1, (finite_blockingDiagrams lam (1, 2) (2, 1)).mem_toFinset.mpr T.2⟩
      invFun := fun T ↦ ⟨T.1, (finite_blockingDiagrams lam (1, 2) (2, 1)).mem_toFinset.mp T.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr
      ((blockingDiagramsEquiv lam ⟨(1, 2), by decide⟩ ⟨(2, 1), by decide⟩).trans heq),
    Fintype.card_coe]
  change (finite_blockingDiagrams
      (YoungDiagram.ofRowLens [4, 3, 3] (by decide)) (1, 2) (2, 1)).toFinset.card = 4
  rw [fourThreeThree_blockingDiagrams_eq, fourThreeThreeDiagrams]
  let T₁ := YoungDiagram.ofRowLens [4, 2, 1] (by decide)
  let T₂ := YoungDiagram.ofRowLens [4, 2] (by decide)
  let T₃ := YoungDiagram.ofRowLens [3, 2] (by decide)
  let T₄ := YoungDiagram.ofRowLens [3, 2, 1] (by decide)
  have hn1 : T₁ ∉ ({T₂, T₃, T₄} : Finset YoungDiagram) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> exact absurd (congrArg YoungDiagram.cells h) (by decide)
  have hn2 : T₂ ∉ ({T₃, T₄} : Finset YoungDiagram) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> exact absurd (congrArg YoungDiagram.cells h) (by decide)
  have hn3 : T₃ ≠ T₄ := fun h ↦ absurd (congrArg YoungDiagram.cells h) (by decide)
  rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
    Finset.card_pair hn3]

/-- Section 3.1 (`example-lam-small`, `blocking_ideals.tex:685-700`): decorated tableau marks
for `λ = (4, 3, 3)`, `α = (1, 2)` (1-indexed `(2, 3)`), and `β = (2, 1)` (1-indexed `(3, 2)`). -/
theorem example_decoratedTableau_fourThreeThree :
    let lam := YoungDiagram.ofRowLens [4, 3, 3] (by decide)
    let α : CellPoset lam := ⟨(1, 2), by decide⟩
    let β : CellPoset lam := ⟨(2, 1), by decide⟩
    decoratedTableau lam α β ⟨(0, 0), by decide⟩ = .F ∧
      decoratedTableau lam α β ⟨(0, 1), by decide⟩ = .F ∧
      decoratedTableau lam α β ⟨(0, 2), by decide⟩ = .F ∧
      decoratedTableau lam α β ⟨(0, 3), by decide⟩ = .V ∧
      decoratedTableau lam α β ⟨(1, 0), by decide⟩ = .F ∧
      decoratedTableau lam α β ⟨(1, 1), by decide⟩ = .F ∧
      decoratedTableau lam α β ⟨(1, 2), by decide⟩ = .alpha ∧
      decoratedTableau lam α β ⟨(2, 0), by decide⟩ = .V ∧
      decoratedTableau lam α β ⟨(2, 1), by decide⟩ = .beta ∧
      decoratedTableau lam α β ⟨(2, 2), by decide⟩ = .o := by
  intro lam α β
  have hinc : Incomparable α β := by rw [incomparable_iff]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (decoratedTableau_eq_F_iff lam hinc ⟨(0, 0), by decide⟩).mpr (by decide)
  · exact (decoratedTableau_eq_F_iff lam hinc ⟨(0, 1), by decide⟩).mpr (by decide)
  · exact (decoratedTableau_eq_F_iff lam hinc ⟨(0, 2), by decide⟩).mpr (by decide)
  · exact (decoratedTableau_eq_V_iff lam hinc ⟨(0, 3), by decide⟩).mpr (by decide)
  · exact (decoratedTableau_eq_F_iff lam hinc ⟨(1, 0), by decide⟩).mpr (by decide)
  · exact (decoratedTableau_eq_F_iff lam hinc ⟨(1, 1), by decide⟩).mpr (by decide)
  · exact decoratedTableau_alpha lam α β
  · exact (decoratedTableau_eq_V_iff lam hinc ⟨(2, 0), by decide⟩).mpr (by decide)
  · exact decoratedTableau_beta lam hinc.ne
  · exact (decoratedTableau_eq_o_iff lam hinc ⟨(2, 2), by decide⟩).mpr (by decide)

/-! ### Sections 3.3–3.5: Hook-Length, Jacobi–Trudi–Aitken, and Column Reduction -/

/-- Section 3.3 (`blocking_ideals.tex:925-928`): the hook length of a cell `c ∈ λ` equals the
number of cells `d ∈ λ` directly to the right of or directly below `c` (including `c` itself). -/
theorem hookLength_eq_card_hookCells (lam : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ lam) :
    lam.hookLength c =
      (lam.cells.filter fun d : ℕ × ℕ ↦
        (c.1 = d.1 ∧ c.2 ≤ d.2) ∨ (c.2 = d.2 ∧ c.1 ≤ d.1)).card := by
  rw [← YoungDiagram.card_hook]
  congr 1
  ext d
  simp only [YoungDiagram.mem_hook, YoungDiagram.mem_cells, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨hd, h1, h2⟩ | ⟨hd, h1, h2⟩)
    · exact ⟨hc, Or.inl ⟨rfl, le_rfl⟩⟩
    · exact ⟨hd, Or.inl ⟨h1.symm, h2.le⟩⟩
    · exact ⟨hd, Or.inr ⟨h1.symm, h2.le⟩⟩
  · rintro ⟨hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rcases eq_or_lt_of_le h2 with h2eq | hlt
      · exact Or.inl (Prod.ext h1.symm h2eq.symm)
      · exact Or.inr (Or.inl ⟨hd, h1.symm, hlt⟩)
    · rcases eq_or_lt_of_le h2 with h2eq | hlt
      · exact Or.inl (Prod.ext h2eq.symm h1.symm)
      · exact Or.inr (Or.inr ⟨hd, h1.symm, hlt⟩)

/-- Section 3.3 (`blocking_ideals.tex:931-932`): hook length in terms of row lengths of `λ` and
its conjugate `λ'`. -/
theorem hookLength_eq_rowLen_add_transpose (lam : YoungDiagram) {i j : ℕ} (h : (i, j) ∈ lam) :
    lam.hookLength (i, j) = lam.rowLen i - j + lam.transpose.rowLen j - i - 1 := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    YoungDiagram.rowLen_transpose]
  dsimp only
  have hj : j < lam.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).mp h
  have hi : i < lam.colLen j := (YoungDiagram.mem_iff_lt_colLen).mp h
  omega

/-- Section 3.3 (`thm-hook-length`, eq. `(HL)`, `blocking_ideals.tex:919-930`):
Frame–Robinson–Thrall hook-length formula `f^λ = |λ|! / H_λ(λ)`. -/
theorem thm_hook_length {K : Type*} [Semifield K] [CharZero K] (lam : YoungDiagram) :
    (TauCeti.standardCount lam : K) = (lam.card ! : K) / (hookProd lam lam.cells : K) := by
  rw [TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength, hookProd_def, Nat.cast_prod]

/-- Section 3.4 (`thm-aitken`, eq. `(JTA)`, `blocking_ideals.tex:935-954`): Jacobi–Trudi–Aitken
determinant formula for skew standard Young tableaux. -/
theorem thm_aitken {K : Type*} [Field K] [CharZero K] {μ lam : YoungDiagram} (h : μ ≤ lam)
    {n : ℕ} (hn : lam.colLen 0 ≤ n) :
    (μ.skewStandardCount lam : K) =
      ((lam.card - μ.card)! : K) * ((μ.aitkenMatrix lam n).map (Rat.castHom K)).det :=
  YoungDiagram.skewStandardCount_eq_aitken_cast h hn

private theorem colLen_zero_ofRowLens_le (w : List ℕ) (hw : w.SortedGE) :
    (YoungDiagram.ofRowLens w hw).colLen 0 ≤ w.length := by
  by_contra hc
  exact lt_irrefl _ (YoungDiagram.mem_ofRowLens.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.not_le.mp hc))).1

private theorem rowLen_ofRowLens_eq (w : List ℕ) (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  refine le_antisymm (not_lt.mp fun h ↦ ?_) (not_lt.mp fun h ↦ ?_)
  · rcases YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h) with ⟨hi, hj⟩
    rw [List.getD_eq_getElem w 0 hi] at hj
    exact (lt_irrefl _ hj).elim
  · have hi : i < w.length := by_contra fun hni ↦ by
      rw [List.getD_eq_default w 0 (not_lt.mp hni)] at h
      exact Nat.not_lt_zero _ h
    rw [List.getD_eq_getElem w 0 hi] at h
    exact (lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_ofRowLens.mpr ⟨hi, h⟩))).elim

private lemma skewStandardCount_ofRowLens_three (wμ wlam : List ℕ)
    (hwμ : wμ.SortedGE) (hwlam : wlam.SortedGE)
    (hlen : wμ.length ≤ wlam.length)
    (hrows : ∀ i : Fin wμ.length, wμ[i.1] ≤ wlam[i.1]'(lt_of_lt_of_le i.2 hlen))
    (hwlam_len : wlam.length ≤ 3) (k val : ℕ)
    (hcard : (YoungDiagram.ofRowLens wlam hwlam).cells.card -
        (YoungDiagram.ofRowLens wμ hwμ).cells.card = k)
    (hdet : (k ! : ℚ) *
      (Matrix.of fun i j : Fin 3 ↦ YoungDiagram.aitkenEntry
        ((wlam.getD i.1 0 : ℤ) - (wμ.getD j.1 0 : ℤ) - i.1 + j.1)).det = (val : ℚ)) :
    (YoungDiagram.ofRowLens wμ hwμ).skewStandardCount (YoungDiagram.ofRowLens wlam hwlam) =
      val := by
  let μ := YoungDiagram.ofRowLens wμ hwμ
  let lam := YoungDiagram.ofRowLens wlam hwlam
  have hle : μ ≤ lam := le_ofRowLens hlen hrows
  have hn : lam.colLen 0 ≤ 3 := (colLen_zero_ofRowLens_le wlam hwlam).trans hwlam_len
  have hait := thm_aitken (K := ℚ) hle hn
  have hmat : (μ.aitkenMatrix lam 3).map (Rat.castHom ℚ) =
      Matrix.of fun i j : Fin 3 ↦ YoungDiagram.aitkenEntry
        ((wlam.getD i.1 0 : ℤ) - (wμ.getD j.1 0 : ℤ) - i.1 + j.1) := by
    ext i j
    dsimp only [μ, lam]
    rw [Matrix.map_apply, Rat.coe_castHom, Rat.cast_id, YoungDiagram.aitkenMatrix_apply,
      Matrix.of_apply, rowLen_ofRowLens_eq, rowLen_ofRowLens_eq]
  have hcard' : lam.card - μ.card = k := hcard
  rw [hmat, hcard'] at hait
  exact Nat.cast_injective (hait.trans hdet)

/-- Section 3.5 (`def-reduced`, `blocking_ideals.tex:958-974`): column reduction `λ̃` obtained
by dropping the first `k` columns from `λ`. -/
noncomputable def reducedDiagram (lam : YoungDiagram) (k : ℕ) : YoungDiagram :=
  lam.dropCols k

lemma reducedDiagram_def (lam : YoungDiagram) (k : ℕ) :
    reducedDiagram lam k = lam.dropCols k := by
  rw [reducedDiagram]

/-- Section 3.5 (`blocking_ideals.tex:976`): column reduction preserves the number of skew cells
`|λ̃ / μ̃| = |λ / μ|`. -/
theorem card_sdiff_reducedDiagram {μ lam : YoungDiagram} (h : μ ≤ lam) {k : ℕ}
    (hk : ∀ i < lam.colLen 0, k ≤ μ.rowLen i) :
    (reducedDiagram lam k).card - (reducedDiagram μ k).card = lam.card - μ.card := by
  rw [reducedDiagram_def, reducedDiagram_def]
  rw [← Finset.card_sdiff_of_subset
      (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.dropCols_mono k h)),
    ← Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h),
    ← Fintype.card_coe, ← Fintype.card_coe]
  have hmem : ∀ {c : ℕ × ℕ}, c ∈ lam.cells \ μ.cells →
      k ≤ c.2 ∧ (c.1, c.2 - k) ∈ (lam.dropCols k).cells \ (μ.dropCols k).cells := by
    intro c hc
    have hlam : c ∈ lam := (YoungDiagram.mem_cells c).mp (Finset.mem_sdiff.mp hc).1
    have hnotμ : c ∉ μ := fun hm ↦ (Finset.mem_sdiff.mp hc).2 ((YoungDiagram.mem_cells c).mpr hm)
    have hcol : (c.1, 0) ∈ lam := (YoungDiagram.mem_cells _).mpr
      (lam.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩)
        (Finset.mem_coe.mpr ((YoungDiagram.mem_cells _).mp hlam)))
    have hkj : k ≤ c.2 := le_trans
      (hk c.1 ((YoungDiagram.mem_iff_lt_colLen (μ := lam) (i := c.1) (j := 0)).mp hcol))
      (not_lt.mp fun hlt ↦ hnotμ ((YoungDiagram.mem_iff_lt_rowLen).mpr hlt))
    refine ⟨hkj, Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr ?_, fun hm ↦ hnotμ ?_⟩⟩
    · rw [YoungDiagram.mem_dropCols, Nat.sub_add_cancel hkj]; exact hlam
    · have hm' := (YoungDiagram.mem_dropCols (lam := μ) (k := k) (c := (c.1, c.2 - k))).mp
        ((YoungDiagram.mem_cells _).mp hm)
      rwa [Nat.sub_add_cancel hkj] at hm'
  refine Fintype.card_congr (Equiv.symm
    { toFun := fun c ↦ ⟨(c.1.1, c.1.2 - k), (hmem c.2).2⟩
      invFun := fun c ↦ ⟨(c.1.1, c.1.2 + k), Finset.mem_sdiff.mpr
        ⟨(YoungDiagram.mem_cells _).mpr
            ((YoungDiagram.mem_dropCols (lam := lam) (k := k) (c := c.1)).mp
              ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp c.2).1)),
          fun hm ↦ (Finset.mem_sdiff.mp c.2).2 ((YoungDiagram.mem_cells _).mpr
            ((YoungDiagram.mem_dropCols (lam := μ) (k := k) (c := c.1)).mpr
              ((YoungDiagram.mem_cells _).mp hm)))⟩⟩
      left_inv := fun c ↦ Subtype.ext (Prod.ext rfl (Nat.sub_add_cancel (hmem c.2).1))
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (Nat.add_sub_cancel _ _)) })

/-- Section 3.5 (`blocking_ideals.tex:977-979`): hook lengths are invariant under column
reduction: `h_{λ̃}(i, j) = h_λ(i, j + k)`. -/
theorem hookLength_reducedDiagram (lam : YoungDiagram) (k : ℕ) (c : ℕ × ℕ) :
    (reducedDiagram lam k).hookLength c = lam.hookLength (c.1, c.2 + k) := by
  rw [reducedDiagram_def]
  exact YoungDiagram.hookLength_dropCols lam k c

/-- Section 3.5 (`lemma-reduce`, `blocking_ideals.tex:982-986`): column reduction preserves skew
standard Young tableau counts: `f^{λ̃ / μ̃} = f^{λ / μ}`. -/
theorem skewStandardCount_reducedDiagram {μ lam : YoungDiagram} (h : μ ≤ lam) {k : ℕ}
    (hk : ∀ i < lam.colLen 0, k ≤ μ.rowLen i) :
    (reducedDiagram μ k).skewStandardCount (reducedDiagram lam k) = μ.skewStandardCount lam := by
  rw [reducedDiagram_def, reducedDiagram_def]
  exact YoungDiagram.skewStandardCount_dropCols h hk

/-- Section 3.5 (`example-reduce`, `blocking_ideals.tex:992-1029`):
`f^{(4, 3, 2) / (2, 1, 1)} = f^{(3, 2, 1) / (1)} = 16`. -/
theorem example_skewStandardCount_fourThreeTwo :
    (YoungDiagram.ofRowLens [2, 1, 1] (by decide)).skewStandardCount
        (YoungDiagram.ofRowLens [4, 3, 2] (by decide)) = 16 ∧
      (YoungDiagram.ofRowLens [1] (by decide)).skewStandardCount
        (YoungDiagram.ofRowLens [3, 2, 1] (by decide)) = 16 :=
  YoungDiagram.skewStandardCount_dropCols_witness

/-! ### Section 3.2 & Section 4.3: Blocking Expansion for Partition Posets -/

private def subtypeOrderIsoOfEq {P : Type*} [PartialOrder P] {s t : Set P} (h : s = t) :
    ↥s ≃o ↥t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Section 3.2 (`cor-part-refine`, eq. `(BE)` / `eq:e-part-refine`,
`blocking_ideals.tex:874-880`):
`e(P_λ; α < β) = ∑_{T ∈ B_{P_λ}(α, β)} f^T * f^{λ / (T ∪ {α})}`. -/
theorem cor_part_refine (lam : YoungDiagram) {α β : CellPoset lam} (h : Incomparable α β) :
    linExtBeforeCount (CellPoset lam) α β =
      ∑ T ∈ (finite_blockingDiagrams lam α.1 β.1).toFinset.attach,
        TauCeti.standardCount T.1 *
          (insertCellDiagram T.1 α.1
            ((mem_blockingDiagrams_iff).mp
              ((finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mp T.2)).2.2.2).skewStandardCount
            lam := by
  rw [cor_refine h]
  let SB := (finite_blockingIdeals α β).toFinset
  rw [← Finset.sum_attach SB]
  refine Finset.sum_nbij'
    (fun I ↦ ⟨(blockingDiagramsEquiv lam α β
        ⟨I.1, (finite_blockingIdeals α β).mem_toFinset.mp I.2⟩).1,
      (finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mpr
        (blockingDiagramsEquiv lam α β
          ⟨I.1, (finite_blockingIdeals α β).mem_toFinset.mp I.2⟩).2⟩)
    (fun D ↦ ⟨((blockingDiagramsEquiv lam α β).symm
        ⟨D.1, (finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mp D.2⟩).1,
      (finite_blockingIdeals α β).mem_toFinset.mpr
        ((blockingDiagramsEquiv lam α β).symm
          ⟨D.1, (finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mp D.2⟩).2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun I _ ↦ by
      apply Subtype.ext
      exact congrArg
        (Subtype.val : BlockingIdeals (CellPoset lam) α β → LowerSet (CellPoset lam))
        ((blockingDiagramsEquiv lam α β).symm_apply_apply
          ⟨I.1, (finite_blockingIdeals α β).mem_toFinset.mp I.2⟩))
    (fun D _ ↦ by
      apply Subtype.ext
      exact congrArg (Subtype.val : ↥(BlockingDiagrams lam α.1 β.1) → YoungDiagram)
        ((blockingDiagramsEquiv lam α β).apply_symm_apply
          ⟨D.1, (finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mp D.2⟩))
    (fun I _ ↦ ?_)
  let I' : BlockingIdeals (CellPoset lam) α β :=
    ⟨I.1, (finite_blockingIdeals α β).mem_toFinset.mp I.2⟩
  let D' : ↥(BlockingDiagrams lam α.1 β.1) := blockingDiagramsEquiv lam α β I'
  have hD'mem : D'.1 = (lowerSetCellPosetOrderIsoSubdiagram lam I.1).1 :=
    blockingDiagramsEquiv_apply_val lam α β I'
  have hsetI : (I.1 : Set (CellPoset lam)) = {x : CellPoset lam | x.1 ∈ D'.1} := by
    ext x
    rw [hD'mem]
    exact ⟨fun hx ↦ (mem_lowerSetCellPosetOrderIsoSubdiagram lam I.1 x.1).mpr ⟨x.2, hx⟩,
      fun hx ↦ ((mem_lowerSetCellPosetOrderIsoSubdiagram lam I.1 x.1).mp hx).2⟩
  have hD'prop := (mem_blockingDiagrams_iff).mp D'.2
  have h1 : linExtCount ↥(I.1 : Set (CellPoset lam)) = TauCeti.standardCount D'.1 := by
    rw [linExtCount_def,
      OrderIso.linearExtensionCount_eq
        ((subtypeOrderIsoOfEq hsetI).trans (cellPosetSubdiagramOrderIso hD'prop.1)),
      ← linExtCount_def, linExtCount_cellPoset]
  have hsetComp : ((insert α (I.1 : Set (CellPoset lam)))ᶜ) =
      ((insert α {x : CellPoset lam | x.1 ∈ D'.1})ᶜ) := by
    rw [hsetI]
  have h2 : linExtCount ↥((insert α (I.1 : Set (CellPoset lam)))ᶜ) =
      (insertCellDiagram D'.1 α.1 hD'prop.2.2.2).skewStandardCount lam := by
    rw [linExtCount_def,
      OrderIso.linearExtensionCount_eq
        ((subtypeOrderIsoOfEq hsetComp).trans
          (sdiffInsertCellOrderIsoSkewCellPoset lam D'.1 α.1 hD'prop.1 α.2 hD'prop.2.2.2)),
      ← linExtCount_def,
      linExtCount_skewCellPoset (insertCellDiagram_le_of_mem hD'prop.1 α.2 hD'prop.2.2.2)]
  rw [h1, h2]

/-- Section 3.2 (`cor-part-refine`, eq. `(eq:e-prob-refine)`, `blocking_ideals.tex:881-887`):
`Pr(P_λ; α < β) = ∑_{T ∈ B_{P_λ}(α, β)} f^T * (f^{λ / (T ∪ {α})} / f^λ)`. -/
theorem cor_part_prob_refine (lam : YoungDiagram) {α β : CellPoset lam} (h : Incomparable α β) :
    posetProb (CellPoset lam) α β =
      ∑ T ∈ (finite_blockingDiagrams lam α.1 β.1).toFinset.attach,
        (TauCeti.standardCount T.1 : ℝ) *
          (((insertCellDiagram T.1 α.1
            ((mem_blockingDiagrams_iff).mp
              ((finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mp T.2)).2.2.2).skewStandardCount
            lam : ℝ) / (TauCeti.standardCount lam : ℝ)) := by
  rw [posetProb_def, cor_part_refine lam h, linExtCount_cellPoset, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Nat.cast_mul, mul_div_assoc]

/-- Section 4.3 (`blocking_ideals.tex:1412`) and Section 3.2 (`cor-part-refine`):
`f^λ = ∑_{T ∈ B_{P_λ}(α, β)} f^T * f^{λ / (T ∪ {α})} +`
`∑_{S ∈ B_{P_λ}(β, α)} f^S * f^{λ / (S ∪ {β})}`. -/
theorem cor_part_split (lam : YoungDiagram) {α β : CellPoset lam} (h : Incomparable α β) :
    TauCeti.standardCount lam =
      (∑ T ∈ (finite_blockingDiagrams lam α.1 β.1).toFinset.attach,
        TauCeti.standardCount T.1 *
          (insertCellDiagram T.1 α.1
            ((mem_blockingDiagrams_iff).mp
              ((finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mp T.2)).2.2.2).skewStandardCount
            lam) +
      (∑ S ∈ (finite_blockingDiagrams lam β.1 α.1).toFinset.attach,
        TauCeti.standardCount S.1 *
          (insertCellDiagram S.1 β.1
            ((mem_blockingDiagrams_iff).mp
              ((finite_blockingDiagrams lam β.1 α.1).mem_toFinset.mp S.2)).2.2.2).skewStandardCount
            lam) := by
  rw [← linExtCount_cellPoset, linExtCount_eq_add_incomparable h, cor_part_refine lam h,
    cor_part_refine lam h.symm]

private def compHookProd (lam : YoungDiagram) : ℕ :=
  ∏ c ∈ lam.cells,
    (lam.cells.filter fun d : ℕ × ℕ ↦
      (c.1 = d.1 ∧ c.2 ≤ d.2) ∨ (c.2 = d.2 ∧ c.1 ≤ d.1)).card

private lemma hookProd_eq_compHookProd (lam : YoungDiagram) :
    hookProd lam lam.cells = compHookProd lam := by
  rw [hookProd_def, compHookProd]
  exact Finset.prod_congr rfl fun c hc ↦
    hookLength_eq_card_hookCells lam ((YoungDiagram.mem_cells c).mp hc)

private lemma standardCount_ofRowLens_eq (w : List ℕ) (hw : w.SortedGE) (c p n : ℕ)
    (hc : (YoungDiagram.ofRowLens w hw).cells.card = c)
    (hp : compHookProd (YoungDiagram.ofRowLens w hw) = p)
    (hn : (c ! : ℚ) / (p : ℚ) = (n : ℚ)) :
    TauCeti.standardCount (YoungDiagram.ofRowLens w hw) = n := by
  have h := thm_hook_length (K := ℚ) (YoungDiagram.ofRowLens w hw)
  have hcard : (YoungDiagram.ofRowLens w hw).card = c := hc
  rw [hookProd_eq_compHookProd, hp, hcard] at h
  exact Nat.cast_injective (h.trans hn)

private lemma insertCellDiagram_eq_ofRowLens (T : YoungDiagram) (α : ℕ × ℕ)
    (h : IsLowerSet (insert α (T : Set (ℕ × ℕ)))) (w : List ℕ) (hw : w.SortedGE)
    (hcells : insert α T.cells = (YoungDiagram.ofRowLens w hw).cells) :
    insertCellDiagram T α h = YoungDiagram.ofRowLens w hw := by
  ext c
  rw [insertCellDiagram]
  exact Finset.ext_iff.mp hcells c

private noncomputable def diagramTerm (lam : YoungDiagram) (α : ℕ × ℕ) (T : YoungDiagram) : ℕ := by
  classical
  exact if h : IsLowerSet (insert α (T : Set (ℕ × ℕ))) then
    TauCeti.standardCount T * (insertCellDiagram T α h).skewStandardCount lam
  else 0

private lemma diagramTerm_eq (lam : YoungDiagram) (α : ℕ × ℕ) (T : YoungDiagram)
    (h : IsLowerSet (insert α (T : Set (ℕ × ℕ)))) :
    diagramTerm lam α T =
      TauCeti.standardCount T * (insertCellDiagram T α h).skewStandardCount lam := by
  classical
  simp only [diagramTerm, h, ↓reduceDIte]

/-- Section 3.2 (`blocking_ideals.tex:891-916`, continuing `example-lam-small`): for
`λ = (4, 3, 3)`, `α = (1, 2)`, and `β = (2, 1)`, `f^λ = 210`, `e(P_λ; α < β) = 112`,
`Pr(P_λ; α < β) = 8 / 15`, `e(P_λ; β < α) = 98`, and `Pr(P_λ; β < α) = 7 / 15`. -/
theorem example_fourThreeThree_prob :
    let lam := YoungDiagram.ofRowLens [4, 3, 3] (by decide)
    let α : CellPoset lam := ⟨(1, 2), by decide⟩
    let β : CellPoset lam := ⟨(2, 1), by decide⟩
    TauCeti.standardCount lam = 210 ∧
      linExtBeforeCount (CellPoset lam) α β = 112 ∧
      posetProb (CellPoset lam) α β = 8 / 15 ∧
      linExtBeforeCount (CellPoset lam) β α = 98 ∧
      posetProb (CellPoset lam) β α = 7 / 15 := by
  intro lam α β
  have hflam : TauCeti.standardCount lam = 210 :=
    standardCount_ofRowLens_eq [4, 3, 3] (by decide) 10 17280 210 (by decide) (by decide)
      (by norm_num)
  have hinc : Incomparable α β := by rw [incomparable_iff]; decide
  let T₁ := YoungDiagram.ofRowLens [4, 2, 1] (by decide)
  let T₂ := YoungDiagram.ofRowLens [4, 2] (by decide)
  let T₃ := YoungDiagram.ofRowLens [3, 2] (by decide)
  let T₄ := YoungDiagram.ofRowLens [3, 2, 1] (by decide)
  have hf1 : TauCeti.standardCount T₁ = 35 :=
    standardCount_ofRowLens_eq [4, 2, 1] (by decide) 7 144 35 (by decide) (by decide) (by norm_num)
  have hf2 : TauCeti.standardCount T₂ = 9 :=
    standardCount_ofRowLens_eq [4, 2] (by decide) 6 80 9 (by decide) (by decide) (by norm_num)
  have hf3 : TauCeti.standardCount T₃ = 5 :=
    standardCount_ofRowLens_eq [3, 2] (by decide) 5 24 5 (by decide) (by decide) (by norm_num)
  have hf4 : TauCeti.standardCount T₄ = 16 :=
    standardCount_ofRowLens_eq [3, 2, 1] (by decide) 6 45 16 (by decide) (by decide) (by norm_num)
  have hs1 : (YoungDiagram.ofRowLens [4, 3, 1] (by decide)).skewStandardCount lam = 1 := by
    refine skewStandardCount_ofRowLens_three [4, 3, 1] [4, 3, 3] (by decide) (by decide)
      (by decide) (by decide) (by decide) 2 1 (by decide) ?_
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      YoungDiagram.aitkenEntry_def]
    norm_num
  have hs2 : (YoungDiagram.ofRowLens [4, 3] (by decide)).skewStandardCount lam = 1 := by
    refine skewStandardCount_ofRowLens_three [4, 3] [4, 3, 3] (by decide) (by decide)
      (by decide) (by decide) (by decide) 3 1 (by decide) ?_
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      YoungDiagram.aitkenEntry_def]
    norm_num
  have hs3 : (YoungDiagram.ofRowLens [3, 3] (by decide)).skewStandardCount lam = 4 := by
    refine skewStandardCount_ofRowLens_three [3, 3] [4, 3, 3] (by decide) (by decide)
      (by decide) (by decide) (by decide) 4 4 (by decide) ?_
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      YoungDiagram.aitkenEntry_def]
    norm_num
  have hs4 : (YoungDiagram.ofRowLens [3, 3, 1] (by decide)).skewStandardCount lam = 3 := by
    refine skewStandardCount_ofRowLens_three [3, 3, 1] [4, 3, 3] (by decide) (by decide)
      (by decide) (by decide) (by decide) 3 3 (by decide) ?_
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      YoungDiagram.aitkenEntry_def]
    norm_num
  have ht1 : diagramTerm lam (1, 2) T₁ = 35 := by
    have hlow : IsLowerSet (insert (1, 2) (T₁ : Set (ℕ × ℕ))) :=
      isLowerSet_insert_one_two_of_sub _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [diagramTerm_eq lam (1, 2) T₁ hlow,
      insertCellDiagram_eq_ofRowLens T₁ (1, 2) hlow [4, 3, 1] (by decide) (by decide), hf1, hs1]
  have ht2 : diagramTerm lam (1, 2) T₂ = 9 := by
    have hlow : IsLowerSet (insert (1, 2) (T₂ : Set (ℕ × ℕ))) :=
      isLowerSet_insert_one_two_of_sub _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [diagramTerm_eq lam (1, 2) T₂ hlow,
      insertCellDiagram_eq_ofRowLens T₂ (1, 2) hlow [4, 3] (by decide) (by decide), hf2, hs2]
  have ht3 : diagramTerm lam (1, 2) T₃ = 20 := by
    have hlow : IsLowerSet (insert (1, 2) (T₃ : Set (ℕ × ℕ))) :=
      isLowerSet_insert_one_two_of_sub _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [diagramTerm_eq lam (1, 2) T₃ hlow,
      insertCellDiagram_eq_ofRowLens T₃ (1, 2) hlow [3, 3] (by decide) (by decide), hf3, hs3]
  have ht4 : diagramTerm lam (1, 2) T₄ = 48 := by
    have hlow : IsLowerSet (insert (1, 2) (T₄ : Set (ℕ × ℕ))) :=
      isLowerSet_insert_one_two_of_sub _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [diagramTerm_eq lam (1, 2) T₄ hlow,
      insertCellDiagram_eq_ofRowLens T₄ (1, 2) hlow [3, 3, 1] (by decide) (by decide), hf4, hs4]
  have hab : linExtBeforeCount (CellPoset lam) α β = 112 := by
    rw [cor_part_refine lam hinc]
    have hcongr :
        (∑ T ∈ (finite_blockingDiagrams lam α.1 β.1).toFinset.attach,
          TauCeti.standardCount T.1 *
            YoungDiagram.skewStandardCount
              (insertCellDiagram T.1 α.1
                ((mem_blockingDiagrams_iff).mp
                  ((finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mp T.2)).2.2.2)
              lam) =
        ∑ T ∈ (finite_blockingDiagrams lam α.1 β.1).toFinset.attach,
          diagramTerm lam α.1 T.1 :=
      Finset.sum_congr rfl fun T _ ↦ (diagramTerm_eq lam α.1 T.1 _).symm
    rw [hcongr, Finset.sum_attach (finite_blockingDiagrams lam α.1 β.1).toFinset
      (diagramTerm lam α.1)]
    change ∑ T ∈ (finite_blockingDiagrams
        (YoungDiagram.ofRowLens [4, 3, 3] (by decide)) (1, 2) (2, 1)).toFinset,
      diagramTerm lam (1, 2) T = 112
    rw [fourThreeThree_blockingDiagrams_eq]
    classical
    have hn1 : T₁ ∉ ({T₂, T₃, T₄} : Finset YoungDiagram) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> exact absurd (congrArg YoungDiagram.cells h) (by decide)
    have hn2 : T₂ ∉ ({T₃, T₄} : Finset YoungDiagram) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> exact absurd (congrArg YoungDiagram.cells h) (by decide)
    have hn3 : T₃ ≠ T₄ := fun h ↦ absurd (congrArg YoungDiagram.cells h) (by decide)
    rw [fourThreeThreeDiagrams, Finset.sum_insert hn1, Finset.sum_insert hn2,
      Finset.sum_pair hn3, ht1, ht2, ht3, ht4]
    norm_num
  have hpab : posetProb (CellPoset lam) α β = 8 / 15 := by
    rw [posetProb_def, linExtCount_cellPoset, hflam, hab]
    norm_num
  have hba : linExtBeforeCount (CellPoset lam) β α = 98 := by
    have hsplit := linExtCount_eq_add_incomparable hinc
    rw [linExtCount_cellPoset, hflam, hab] at hsplit
    omega
  have hpba : posetProb (CellPoset lam) β α = 7 / 15 := by
    rw [posetProb_def, linExtCount_cellPoset, hflam, hba]
    norm_num
  exact ⟨hflam, hab, hpab, hba, hpba⟩

end

end Papers.arxiv_2501_11073
