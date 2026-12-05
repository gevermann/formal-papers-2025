module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16872.AbacusPetrie
public import Papers.arxiv_2509_16872.PetrieGraph
public import TauCeti.Combinatorics.Young.Interlacing

import Mathlib.Data.List.Chain
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith

/-!
# Left-Justified Ribbon Tilings, Good Pairs, and Base-Graph Characterization

Formalizes left-justified $k$-ribbon steps and chains, good pairs $(\nu, \Theta)$ for arbitrary
skew shapes $\lambda / \mu$, canonical sorting of unordered left-justified chains, finiteness and
uniqueness of good pairs, and the base-graph / base-tree characterization (`prop:initial`).

## Main declarations

- `rimHookBottomRow`, `ribbonHeight`,
  `IsLeftJustifiedRimHook`, `IsLeftJustifiedChain`,
  `IsUnorderedLeftJustifiedChain`,
  `exists_isLeftJustifiedChain_of_isUnordered`,
  `IsGoodPair`, `GoodPair`: left-justified $k$-ribbons,
  ordered/unordered chains, canonical sorting, and good pairs.
- `IsBaseGraph`, `isBaseGraph_iff_skewPetrieEndpoints_fst_eq`,
  `isBaseGraph_iff_interlacedBy`,
  `isTree_petrieBlockMatrix_iff_of_interlacedBy`,
  `isTree_petrieBlockMatrix_and_isBaseGraph_iff`,
  `isTree_petrieGraphOfEndpoints_and_isBaseGraph_iff`: horizontal-strip and
  base-tree characterizations.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):

- `sec:intro` (`§1.1`): `IsLeftJustifiedRimHook`, `GoodPair`.
- `prop:initial` (`§5`): `IsBaseGraph`,
  `isBaseGraph_iff_interlacedBy`,
  `isTree_petrieBlockMatrix_iff_of_interlacedBy`,
  `isTree_petrieBlockMatrix_and_isBaseGraph_iff`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset

section LeftJustifiedRibbons
/-! ### 1. Left-Justified $k$-Ribbons, Chains, and Good Pairs -/

/-- The bottom row index of a rim hook `lam / nu` (or `0` if `lam.rimHookRows nu` is empty). -/
def rimHookBottomRow (lam nu : YoungDiagram) : ℕ :=
  if h : (lam.rimHookRows nu).Nonempty then (lam.rimHookRows nu).max' h else 0

/-- Definitional formula for `rimHookBottomRow`. -/
theorem rimHookBottomRow_def (lam nu : YoungDiagram) :
    rimHookBottomRow lam nu =
      if h : (lam.rimHookRows nu).Nonempty then (lam.rimHookRows nu).max' h else 0 := (rfl)

/-- For `lam.rimHookRows nu = Finset.Icc a b` with `lam.IsRimHook nu`,
`rimHookBottomRow lam nu = b`. -/
theorem rimHookBottomRow_eq_of_rimHookRows_eq_Icc {lam nu : YoungDiagram} {a b : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) :
    rimHookBottomRow lam nu = b := by
  rw [rimHookBottomRow_def, dite_eq_left h.rimHookRows_nonempty]
  exact (Finset.max'_eq_iff _ _ b).mpr
    ⟨hab ▸ Finset.mem_Icc.mpr ⟨h.le_of_rimHookRows_eq_Icc hab, le_rfl⟩,
      fun y hy ↦ (Finset.mem_Icc.mp (hab ▸ hy)).2⟩

/-- Starting content of a rim hook equals `nu.intBetaNumber (rimHookBottomRow lam nu)`. -/
theorem rimHookStartContent_eq_intBetaNumber_rimHookBottomRow {lam nu : YoungDiagram}
    (h : lam.IsRimHook nu) :
    rimHookStartContent lam nu = nu.intBetaNumber (rimHookBottomRow lam nu) := by
  obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  rw [rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab,
    rimHookBottomRow_eq_of_rimHookRows_eq_Icc h hab]

/-- Row lengths strictly below `rimHookBottomRow lam nu` are unchanged across `lam / nu`. -/
theorem rowLen_eq_of_rimHookBottomRow_lt {lam nu : YoungDiagram} (h : lam.IsRimHook nu)
    {i : ℕ} (hi : rimHookBottomRow lam nu < i) : nu.rowLen i = lam.rowLen i := by
  obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  rw [rimHookBottomRow_eq_of_rimHookRows_eq_Icc h hab] at hi
  exact YoungDiagram.rowLen_eq_of_notMem_rimHookRows h.le (by rw [hab, Finset.mem_Icc]; omega)

/-- The height of a finite cell set `θ : Finset (ℕ × ℕ)` (one less than the number of rows it
meets). -/
def ribbonHeight (θ : Finset (ℕ × ℕ)) : ℕ := (θ.image Prod.fst).card - 1

/-- Definitional formula for `ribbonHeight`. -/
theorem ribbonHeight_def (θ : Finset (ℕ × ℕ)) :
    ribbonHeight θ = (θ.image Prod.fst).card - 1 := (rfl)

/-- For any two Young diagrams, the row projection of `lam.cells \ nu.cells` equals
`lam.rimHookRows nu`. -/
theorem image_fst_sdiff_eq_rimHookRows (lam nu : YoungDiagram) :
    (lam.cells \ nu.cells).image Prod.fst = lam.rimHookRows nu := by
  ext i; simp only [Finset.mem_image, Finset.mem_sdiff, YoungDiagram.mem_cells,
    YoungDiagram.mem_rimHookRows]
  refine ⟨fun ⟨⟨_, j⟩, ⟨h1, h2⟩, rfl⟩ ↦ ?_,
    fun h ↦ ⟨(i, nu.rowLen i), ⟨YoungDiagram.mem_iff_lt_rowLen.mpr h,
      mt YoungDiagram.mem_iff_lt_rowLen.mp (lt_irrefl _)⟩, rfl⟩⟩
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2; omega

/-- When `lam.IsRimHook nu`, `ribbonHeight (lam.cells \ nu.cells) = lam.rimHookHeight nu`. -/
@[simp, grind =]
theorem ribbonHeight_sdiff_eq_rimHookHeight {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    ribbonHeight (lam.cells \ nu.cells) = lam.rimHookHeight nu := by
  obtain ⟨a, b, hab_le, hab⟩ := h.exists_rimHookRows_eq_Icc
  rw [ribbonHeight_def, image_fst_sdiff_eq_rimHookRows, hab, Nat.card_Icc,
    YoungDiagram.rimHookHeight_eq_sub hab]
  omega

/-- A ribbon step `cur / prev` is a **left-justified $k$-ribbon relative to `base`** when
`cur.IsRimHook prev`, `cur.card = prev.card + k`, and its starting cell lies on the left border of
`• / base` (`prev.rowLen b = base.rowLen b` at `b = rimHookBottomRow cur prev`). -/
def IsLeftJustifiedRimHook (k : ℕ) (base prev cur : YoungDiagram) : Prop :=
  cur.IsRimHook prev ∧ cur.card = prev.card + k ∧
    prev.rowLen (rimHookBottomRow cur prev) = base.rowLen (rimHookBottomRow cur prev)

/-- Unfolding characterization of `IsLeftJustifiedRimHook`. -/
theorem isLeftJustifiedRimHook_iff (k : ℕ) (base prev cur : YoungDiagram) :
    IsLeftJustifiedRimHook k base prev cur ↔
      cur.IsRimHook prev ∧ cur.card = prev.card + k ∧
        prev.rowLen (rimHookBottomRow cur prev) = base.rowLen (rimHookBottomRow cur prev) :=
  Iff.rfl

/-- Under `base ≤ prev`, `cur / prev` is left-justified relative to `base` iff `(b, base.rowLen b)`
belongs to `cur.cells \ prev.cells` at `b = rimHookBottomRow cur prev`. -/
theorem isLeftJustifiedRimHook_iff_bottomLeft_mem {k : ℕ} {base prev cur : YoungDiagram}
    (hbase : base ≤ prev) :
    IsLeftJustifiedRimHook k base prev cur ↔
      cur.IsRimHook prev ∧ cur.card = prev.card + k ∧
        (rimHookBottomRow cur prev, base.rowLen (rimHookBottomRow cur prev)) ∈
          cur.cells \ prev.cells := by
  rw [isLeftJustifiedRimHook_iff]
  refine and_congr_right fun hrim ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨a, b, _, hab⟩ := hrim.exists_rimHookRows_eq_Icc
  rw [rimHookBottomRow_eq_of_rimHookRows_eq_Icc hrim hab, Finset.mem_sdiff, YoungDiagram.mem_cells,
    YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  have hb := YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hab (hrim.le_of_rimHookRows_eq_Icc hab)
    le_rfl
  have hle := YoungDiagram.rowLen_le_of_le hbase b
  omega

/-- Starting content of a left-justified ribbon step relative to `base` equals
`base.intBetaNumber (rimHookBottomRow cur prev)`. -/
theorem rimHookStartContent_of_isLeftJustified {k : ℕ} {base prev cur : YoungDiagram}
    (h : IsLeftJustifiedRimHook k base prev cur) :
    rimHookStartContent cur prev = base.intBetaNumber (rimHookBottomRow cur prev) := by
  rw [rimHookStartContent_eq_intBetaNumber_rimHookBottomRow h.1,
    YoungDiagram.intBetaNumber_apply, YoungDiagram.intBetaNumber_apply, h.2.2]

/-- Predicate on `cur :: steps` saying `steps` is a sequence of left-justified $k$-ribbons relative
to `base` ending at `lam`, with strictly decreasing starting content (equivalently strictly
increasing bottom row). -/
def IsLeftJustifiedChain (k : ℕ) (base lam : YoungDiagram) :
    YoungDiagram → List YoungDiagram → Prop
  | cur, [] => cur = lam
  | cur, next :: rest =>
    IsLeftJustifiedRimHook k base cur next ∧
      (∀ next' ∈ rest.head?, rimHookStartContent next' next < rimHookStartContent next cur) ∧
      IsLeftJustifiedChain k base lam next rest

/-- Evaluation of `IsLeftJustifiedChain` on the empty step list. -/
@[simp, grind =]
theorem isLeftJustifiedChain_nil (k : ℕ) (base lam cur : YoungDiagram) :
    IsLeftJustifiedChain k base lam cur [] ↔ cur = lam := by
  rw [IsLeftJustifiedChain]

/-- Evaluation of `IsLeftJustifiedChain` on a nonempty step list. -/
@[simp, grind =]
theorem isLeftJustifiedChain_cons (k : ℕ) (base lam cur next : YoungDiagram)
    (rest : List YoungDiagram) :
    IsLeftJustifiedChain k base lam cur (next :: rest) ↔
      IsLeftJustifiedRimHook k base cur next ∧
        (∀ next' ∈ rest.head?, rimHookStartContent next' next < rimHookStartContent next cur) ∧
        IsLeftJustifiedChain k base lam next rest := by
  rw [IsLeftJustifiedChain]

/-- Unordered variant of `IsLeftJustifiedChain`, omitting the monotone starting-content order. -/
def IsUnorderedLeftJustifiedChain (k : ℕ) (base lam : YoungDiagram) :
    YoungDiagram → List YoungDiagram → Prop
  | cur, [] => cur = lam
  | cur, next :: rest =>
    IsLeftJustifiedRimHook k base cur next ∧ IsUnorderedLeftJustifiedChain k base lam next rest

/-- Evaluation of `IsUnorderedLeftJustifiedChain` on the empty step list. -/
@[simp, grind =]
theorem isUnorderedLeftJustifiedChain_nil (k : ℕ) (base lam cur : YoungDiagram) :
    IsUnorderedLeftJustifiedChain k base lam cur [] ↔ cur = lam := by
  rw [IsUnorderedLeftJustifiedChain]

/-- Evaluation of `IsUnorderedLeftJustifiedChain` on a nonempty step list. -/
@[simp, grind =]
theorem isUnorderedLeftJustifiedChain_cons (k : ℕ) (base lam cur next : YoungDiagram)
    (rest : List YoungDiagram) :
    IsUnorderedLeftJustifiedChain k base lam cur (next :: rest) ↔
      IsLeftJustifiedRimHook k base cur next ∧
        IsUnorderedLeftJustifiedChain k base lam next rest := by
  rw [IsUnorderedLeftJustifiedChain]

/-- Every `IsLeftJustifiedChain` is in particular an `IsUnorderedLeftJustifiedChain`. -/
theorem IsLeftJustifiedChain.isUnordered {k : ℕ} {base lam cur : YoungDiagram}
    {ds : List YoungDiagram} (h : IsLeftJustifiedChain k base lam cur ds) :
    IsUnorderedLeftJustifiedChain k base lam cur ds := by
  induction ds generalizing cur with
  | nil => simpa using h
  | cons next rest ih =>
    rw [isLeftJustifiedChain_cons] at h
    rw [isUnorderedLeftJustifiedChain_cons]
    exact ⟨h.1, ih h.2.2⟩

/-- Along any unordered left-justified chain, `cur ≤ lam`. -/
theorem IsUnorderedLeftJustifiedChain.le {k : ℕ} {base lam cur : YoungDiagram}
    {ds : List YoungDiagram} (h : IsUnorderedLeftJustifiedChain k base lam cur ds) : cur ≤ lam := by
  induction ds generalizing cur with
  | nil => rw [isUnorderedLeftJustifiedChain_nil] at h; exact h.le
  | cons next rest ih =>
    rw [isUnorderedLeftJustifiedChain_cons] at h
    exact h.1.1.le.trans (ih h.2)

/-- List-level characterization of `IsLeftJustifiedChain`: every consecutive pair is a
left-justified $k$-ribbon, starting contents strictly decrease, and the final diagram is `lam`. -/
theorem isLeftJustifiedChain_iff_pairwise (k : ℕ) (base lam cur : YoungDiagram)
    (ds : List YoungDiagram) :
    IsLeftJustifiedChain k base lam cur ds ↔
      (cur :: ds).getLast (List.cons_ne_nil _ _) = lam ∧
        (∀ xy ∈ (cur :: ds).zip ds, IsLeftJustifiedRimHook k base xy.1 xy.2) ∧
        (((cur :: ds).zip ds).map fun xy ↦ rimHookStartContent xy.2 xy.1).Pairwise (· > ·) := by
  rw [← List.isChain_iff_pairwise]
  induction ds generalizing cur with
  | nil => simp
  | cons next rest ih =>
    rw [isLeftJustifiedChain_cons, ih next]
    cases rest with
    | nil =>
      simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
        List.getLast_cons (List.cons_ne_nil next []), List.mem_singleton, forall_eq,
        List.isChain_singleton, and_true]
      tauto
    | cons next' rest' =>
      simp [List.getLast_cons (List.cons_ne_nil next _),
        List.zip_cons_cons, List.isChain_cons_cons, and_assoc, and_left_comm, and_comm]

/-- On `IsUnorderedLeftJustifiedChain`, the step cell sets are pairwise disjoint with union
`lam.cells \ cur.cells`. -/
theorem IsUnorderedLeftJustifiedChain.tilings_disjoint_and_foldr {k : ℕ}
    {base lam cur : YoungDiagram} {ds : List YoungDiagram}
    (h : IsUnorderedLeftJustifiedChain k base lam cur ds) :
    let θs := ((cur :: ds).zip ds).map fun xy ↦ xy.2.cells \ xy.1.cells
    θs.Pairwise Disjoint ∧ θs.foldr (· ∪ ·) ∅ = lam.cells \ cur.cells := by
  induction ds generalizing cur with
  | nil =>
    rw [isUnorderedLeftJustifiedChain_nil] at h; subst h; simp
  | cons next rest ih =>
    rw [isUnorderedLeftJustifiedChain_cons] at h
    obtain ⟨hpw, hfold⟩ := ih h.2
    have hle1 : cur.cells ⊆ next.cells := YoungDiagram.cells_subset_iff.mpr h.1.1.le
    have hle2 : next.cells ⊆ lam.cells := YoungDiagram.cells_subset_iff.mpr h.2.le
    have hzip : ((cur :: next :: rest).zip (next :: rest)).map (fun xy ↦ xy.2.cells \ xy.1.cells) =
        (next.cells \ cur.cells) ::
          (((next :: rest).zip rest).map fun xy ↦ xy.2.cells \ xy.1.cells) := rfl
    dsimp only at hpw hfold ⊢
    rw [hzip]
    refine ⟨List.pairwise_cons.mpr ⟨fun S hS ↦ ?_, hpw⟩, ?_⟩
    · rw [Finset.disjoint_left]
      intro c hc1 hcS
      have hmem : c ∈ (((next :: rest).zip rest).map fun xy ↦ xy.2.cells \ xy.1.cells).foldr
          (· ∪ ·) ∅ := by
        generalize hl : (((next :: rest).zip rest).map fun xy ↦ xy.2.cells \ xy.1.cells) = L
        rw [hl] at hS
        clear hfold hl
        induction L with
        | nil => simp at hS
        | cons x xs ihxs =>
          rcases List.mem_cons.mp hS with rfl | hx
          · exact Finset.mem_union_left _ hcS
          · exact Finset.mem_union_right _ (ihxs hx)
      rw [hfold, Finset.mem_sdiff] at hmem
      exact hmem.2 (Finset.mem_sdiff.mp hc1).1
    · rw [List.foldr_cons, hfold]
      ext c; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨hle2 h1, h2⟩
        · exact ⟨h1, fun hc ↦ h2 (hle1 hc)⟩
      · rintro ⟨h1, h2⟩
        by_cases hcn : c ∈ next.cells
        · exact Or.inl ⟨hcn, h2⟩
        · exact Or.inr ⟨h1, hcn⟩

private theorem swap_leftJustified_step {k : ℕ} {base cur next next2 : YoungDiagram}
    (h1 : IsLeftJustifiedRimHook k base cur next)
    (h2 : IsLeftJustifiedRimHook k base next next2)
    (hba : base ≤ cur)
    (hb : rimHookBottomRow next2 next ≤ rimHookBottomRow next cur) :
    ∃ mid : YoungDiagram,
      IsLeftJustifiedRimHook k base cur mid ∧
      IsLeftJustifiedRimHook k base mid next2 ∧
      rimHookBottomRow mid cur = rimHookBottomRow next2 next ∧
      rimHookBottomRow next2 mid = rimHookBottomRow next cur ∧
      rimHookBottomRow mid cur < rimHookBottomRow next2 mid ∧
      mid.cells \ cur.cells = next2.cells \ next.cells ∧
      next2.cells \ mid.cells = next.cells \ cur.cells := by
  obtain ⟨a1, b1, ha1b1, hab1⟩ := h1.1.exists_rimHookRows_eq_Icc
  obtain ⟨a2, b2, ha2b2, hab2⟩ := h2.1.exists_rimHookRows_eq_Icc
  have hb1 : rimHookBottomRow next cur = b1 := rimHookBottomRow_eq_of_rimHookRows_eq_Icc h1.1 hab1
  have hb2 : rimHookBottomRow next2 next = b2 :=
    rimHookBottomRow_eq_of_rimHookRows_eq_Icc h2.1 hab2
  rw [hb1, hb2] at hb
  have hcur_le : cur.rowLen b2 ≤ next.rowLen b2 := YoungDiagram.rowLen_le_of_le h1.1.le b2
  have hbase_le : base.rowLen b2 ≤ cur.rowLen b2 := YoungDiagram.rowLen_le_of_le hba b2
  have h2eq := h2.2.2; rw [hb2] at h2eq
  have hnot1 : b2 ∉ next.rimHookRows cur := by
    rw [YoungDiagram.mem_rimHookRows]; omega
  rw [hab1, Finset.mem_Icc] at hnot1
  have hb2a1 : b2 < a1 := by omega
  let S : Finset (ℕ × ℕ) := cur.cells ∪ (next2.cells \ next.cells)
  have hS_lower : IsLowerSet (S : Set (ℕ × ℕ)) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hle hmem
    have hle1 : i₂ ≤ i₁ := hle.1
    have hle2 : j₂ ≤ j₁ := hle.2
    simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_sdiff, YoungDiagram.mem_cells]
      at hmem ⊢
    rcases hmem with hcur | ⟨hn2, hnn⟩
    · exact Or.inl (cur.up_left_mem hle1 hle2 hcur)
    · have hi1 : i₁ ≤ b2 := by
        have := YoungDiagram.mem_iff_lt_rowLen.mp hn2
        have := mt YoungDiagram.mem_iff_lt_rowLen.mpr hnn
        have hm : i₁ ∈ next2.rimHookRows next := YoungDiagram.mem_rimHookRows.mpr (by omega)
        rw [hab2, Finset.mem_Icc] at hm; exact hm.2
      have hi2 : i₂ < a1 := by omega
      have hneq_i2 : cur.rowLen i₂ = next.rowLen i₂ :=
        YoungDiagram.rowLen_eq_of_notMem_rimHookRows h1.1.le
          (by rw [hab1, Finset.mem_Icc]; omega)
      have hn2' : (i₂, j₂) ∈ next2 := next2.up_left_mem hle1 hle2 hn2
      by_cases hcn : (i₂, j₂) ∈ next
      · left; rwa [YoungDiagram.mem_iff_lt_rowLen, hneq_i2, ← YoungDiagram.mem_iff_lt_rowLen]
      · exact Or.inr ⟨hn2', hcn⟩
  let mid : YoungDiagram := ⟨S, hS_lower⟩
  have hmid_cells : mid.cells = cur.cells ∪ (next2.cells \ next.cells) := rfl
  have hdisj : Disjoint cur.cells (next2.cells \ next.cells) := by
    rw [Finset.disjoint_left]; intro c hc1 hc2
    exact (Finset.mem_sdiff.mp hc2).2 (YoungDiagram.cells_subset_iff.mpr h1.1.le hc1)
  have hmid_sdiff : mid.cells \ cur.cells = next2.cells \ next.cells := by
    rw [hmid_cells, Finset.union_sdiff_cancel_left hdisj]
  have hnext2_sdiff : next2.cells \ mid.cells = next.cells \ cur.cells := by
    have h2sub : next.cells ⊆ next2.cells := YoungDiagram.cells_subset_iff.mpr h2.1.le
    ext c; simp only [hmid_cells, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hc2, hnot⟩
      by_cases hcn : c ∈ next.cells
      · exact ⟨hcn, fun hc ↦ hnot (Or.inl hc)⟩
      · exact False.elim (hnot (Or.inr ⟨hc2, hcn⟩))
    · rintro ⟨hcn, hnc⟩
      exact ⟨h2sub hcn, fun h ↦ h.elim hnc fun hc ↦ hc.2 hcn⟩
  have hmid_rowLen : ∀ i, mid.rowLen i =
      if i < a1 then next2.rowLen i else cur.rowLen i := fun i ↦ by
    have hcur_not : ∀ j, (i, j) ∈ cur ↔ j < cur.rowLen i :=
      fun j ↦ YoungDiagram.mem_iff_lt_rowLen
    have hn2_mem : ∀ j, (i, j) ∈ next2 ↔ j < next2.rowLen i :=
      fun j ↦ YoungDiagram.mem_iff_lt_rowLen
    have hmid_mem : ∀ j, (i, j) ∈ mid ↔
        (i, j) ∈ cur ∨ ((i, j) ∈ next2 ∧ (i, j) ∉ next) := fun j ↦ by
      change (i, j) ∈ mid.cells ↔ _; simp [hmid_cells]
    by_cases hi : i < a1
    · rw [ite_eq_left hi]
      have hcn : cur.rowLen i = next.rowLen i :=
        YoungDiagram.rowLen_eq_of_notMem_rimHookRows h1.1.le (by rw [hab1, Finset.mem_Icc]; omega)
      have hle_n2 := YoungDiagram.rowLen_le_of_le h2.1.le i
      apply le_antisymm
      · by_contra! hlt
        have hmem := (hmid_mem (next2.rowLen i)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
        rcases hmem with hc | ⟨hn2, _⟩
        · have := (hcur_not _).mp hc; omega
        · exact lt_irrefl _ ((hn2_mem _).mp hn2)
      · exact YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ by
          rw [hmid_mem]
          by_cases hjn : j < next.rowLen i
          · left; rw [hcur_not, hcn]; exact hjn
          · right; exact ⟨(hn2_mem j).mpr hj, mt YoungDiagram.mem_iff_lt_rowLen.mp hjn⟩
    · rw [ite_eq_right hi]
      have hn2n : next2.rowLen i = next.rowLen i :=
        (YoungDiagram.rowLen_eq_of_notMem_rimHookRows h2.1.le (i := i)
          (by rw [hab2, Finset.mem_Icc]; omega)).symm
      apply le_antisymm
      · by_contra! hlt
        have hmem := (hmid_mem (cur.rowLen i)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
        rcases hmem with hc | ⟨hn2, hnn⟩
        · exact lt_irrefl _ ((hcur_not _).mp hc)
        · exact hnn (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [← hn2n]; exact (hn2_mem _).mp hn2))
      · exact YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ (hmid_mem j).mpr
          (Or.inl ((hcur_not j).mpr hj))
  have hmid_rim : mid.IsRimHook cur :=
    { le := fun c hc ↦ Finset.mem_union_left _ hc
      ne := fun h ↦ by
        have hempty : next2.cells \ next.cells = ∅ := by
          rw [← hmid_sdiff, h, Finset.sdiff_self]
        refine h2.1.ne (YoungDiagram.ext (Finset.Subset.antisymm
          (YoungDiagram.cells_subset_iff.mpr h2.1.le)
          (fun c hc ↦ by
            by_contra hnot
            have hm : c ∈ next2.cells \ next.cells := Finset.mem_sdiff.mpr ⟨hc, hnot⟩
            rw [hempty] at hm; exact Finset.notMem_empty _ hm)))
      ordConnected := by
        have hrows : {i | cur.rowLen i < mid.rowLen i} = Set.Icc a2 b2 := by
          ext i; simp only [Set.mem_ofPred_eq, hmid_rowLen, Set.mem_Icc]
          by_cases hi : i < a1
          · rw [ite_eq_left hi]
            have hcn : cur.rowLen i = next.rowLen i :=
              YoungDiagram.rowLen_eq_of_notMem_rimHookRows h1.1.le
                (by rw [hab1, Finset.mem_Icc]; omega)
            rw [hcn, ← YoungDiagram.mem_rimHookRows, hab2, Finset.mem_Icc]
          · rw [ite_eq_right hi]; exact ⟨fun h ↦ False.elim (lt_irrefl _ h), fun h ↦ by omega⟩
        rw [hrows]; exact Set.ordConnected_Icc
      rowLen_succ := fun i hi hi' ↦ by
        have hib2 : i < b2 := by
          have hmem : i + 1 ∈ mid.rimHookRows cur := YoungDiagram.mem_rimHookRows.mpr hi'
          rw [← image_fst_sdiff_eq_rimHookRows, hmid_sdiff,
            image_fst_sdiff_eq_rimHookRows, hab2, Finset.mem_Icc] at hmem
          omega
        have hi1 : i < a1 := by omega
        have hi2 : i + 1 < a1 := by omega
        rw [hmid_rowLen i, ite_eq_left hi1] at hi
        rw [hmid_rowLen (i + 1), ite_eq_left hi2] at hi' ⊢
        have hcn : cur.rowLen i = next.rowLen i :=
          YoungDiagram.rowLen_eq_of_notMem_rimHookRows h1.1.le (by rw [hab1, Finset.mem_Icc]; omega)
        have hcn' : cur.rowLen (i + 1) = next.rowLen (i + 1) :=
          YoungDiagram.rowLen_eq_of_notMem_rimHookRows h1.1.le
            (by rw [hab1, Finset.mem_Icc]; omega)
        rw [hcn] at hi ⊢; rw [hcn'] at hi'
        exact h2.1.rowLen_succ i hi hi' }
  have hnext2_rim : next2.IsRimHook mid :=
    { le := fun c hc ↦ by
        rcases Finset.mem_union.mp hc with hcc | hcn2
        · exact YoungDiagram.cells_subset_iff.mpr (h1.1.le.trans h2.1.le) hcc
        · exact (Finset.mem_sdiff.mp hcn2).1
      ne := fun h ↦ by
        have hempty : next.cells \ cur.cells = ∅ := by
          rw [← hnext2_sdiff, h, Finset.sdiff_self]
        refine h1.1.ne (YoungDiagram.ext (Finset.Subset.antisymm
          (YoungDiagram.cells_subset_iff.mpr h1.1.le)
          (fun c hc ↦ by
            by_contra hnot
            have hm : c ∈ next.cells \ cur.cells := Finset.mem_sdiff.mpr ⟨hc, hnot⟩
            rw [hempty] at hm; exact Finset.notMem_empty _ hm)))
      ordConnected := by
        have hrows : {i | mid.rowLen i < next2.rowLen i} = Set.Icc a1 b1 := by
          ext i; simp only [Set.mem_ofPred_eq, hmid_rowLen, Set.mem_Icc]
          by_cases hi : i < a1
          · rw [ite_eq_left hi]; exact ⟨fun h ↦ False.elim (lt_irrefl _ h), fun h ↦ by omega⟩
          · rw [ite_eq_right hi]
            have hnn2 : next2.rowLen i = next.rowLen i :=
              (YoungDiagram.rowLen_eq_of_notMem_rimHookRows h2.1.le (i := i)
                (by rw [hab2, Finset.mem_Icc]; omega)).symm
            rw [hnn2, ← YoungDiagram.mem_rimHookRows, hab1, Finset.mem_Icc]
        rw [hrows]; exact Set.ordConnected_Icc
      rowLen_succ := fun i hi hi' ↦ by
        have hia1 : a1 ≤ i := by
          have hmem : i ∈ next2.rimHookRows mid := YoungDiagram.mem_rimHookRows.mpr hi
          rw [← image_fst_sdiff_eq_rimHookRows, hnext2_sdiff,
            image_fst_sdiff_eq_rimHookRows, hab1, Finset.mem_Icc] at hmem
          exact hmem.1
        have hi1 : ¬ i < a1 := by omega
        have hi2 : ¬ i + 1 < a1 := by omega
        rw [hmid_rowLen i, ite_eq_right hi1] at hi ⊢
        rw [hmid_rowLen (i + 1), ite_eq_right hi2] at hi'
        have hnn2 : next2.rowLen i = next.rowLen i :=
          (YoungDiagram.rowLen_eq_of_notMem_rimHookRows h2.1.le (i := i)
            (by rw [hab2, Finset.mem_Icc]; omega)).symm
        have hnn2' : next2.rowLen (i + 1) = next.rowLen (i + 1) :=
          (YoungDiagram.rowLen_eq_of_notMem_rimHookRows h2.1.le (i := i + 1)
            (by rw [hab2, Finset.mem_Icc]; omega)).symm
        rw [hnn2] at hi; rw [hnn2'] at hi' ⊢
        exact h1.1.rowLen_succ i hi hi' }
  have hmid_rows : mid.rimHookRows cur = Finset.Icc a2 b2 := by
    rw [← image_fst_sdiff_eq_rimHookRows, hmid_sdiff, image_fst_sdiff_eq_rimHookRows, hab2]
  have hnext2_rows : next2.rimHookRows mid = Finset.Icc a1 b1 := by
    rw [← image_fst_sdiff_eq_rimHookRows, hnext2_sdiff, image_fst_sdiff_eq_rimHookRows, hab1]
  have hbot_mid : rimHookBottomRow mid cur = b2 :=
    rimHookBottomRow_eq_of_rimHookRows_eq_Icc hmid_rim hmid_rows
  have hbot_next2 : rimHookBottomRow next2 mid = b1 :=
    rimHookBottomRow_eq_of_rimHookRows_eq_Icc hnext2_rim hnext2_rows
  have hcard1 : mid.card = cur.card + k := by
    have h1s := Finset.card_sdiff_add_card_eq_card (YoungDiagram.cells_subset_iff.mpr hmid_rim.le)
    have h2s := Finset.card_sdiff_add_card_eq_card (YoungDiagram.cells_subset_iff.mpr h2.1.le)
    rw [hmid_sdiff] at h1s
    change (next2.cells \ next.cells).card + cur.card = mid.card at h1s
    change (next2.cells \ next.cells).card + next.card = next2.card at h2s
    have hk2 := h2.2.1; change next2.card = next.card + k at hk2
    change mid.card = cur.card + k; omega
  have hcard2 : next2.card = mid.card + k := by
    have hk1 := h1.2.1; have hk2 := h2.2.1; omega
  have hlj1 : IsLeftJustifiedRimHook k base cur mid := by
    refine ⟨hmid_rim, hcard1, ?_⟩
    rw [hbot_mid]; exact (le_antisymm hcur_le (h2eq ▸ hbase_le)).trans h2eq
  have hlj2 : IsLeftJustifiedRimHook k base mid next2 := by
    refine ⟨hnext2_rim, hcard2, ?_⟩
    rw [hbot_next2, hmid_rowLen b1, ite_eq_right (by omega : ¬ b1 < a1), ← hb1]
    exact h1.2.2
  refine ⟨mid, hlj1, hlj2, hbot_mid.trans hb2.symm, hbot_next2.trans hb1.symm, ?_,
    hmid_sdiff, hnext2_sdiff⟩
  rw [hbot_mid, hbot_next2]; omega

private def stepBottomRows : YoungDiagram → List YoungDiagram → List ℕ
  | _, [] => []
  | cur, next :: rest => rimHookBottomRow next cur :: stepBottomRows next rest

private theorem stepBottomRows_length (cur : YoungDiagram) (ds : List YoungDiagram) :
    (stepBottomRows cur ds).length = ds.length := by
  induction ds generalizing cur with
  | nil => rfl
  | cons next rest ih => simp [stepBottomRows, ih]

private theorem isLeftJustifiedChain_iff_stepBottomRows_pairwise {k : ℕ}
    {base lam cur : YoungDiagram} {ds : List YoungDiagram} (hbase : base ≤ cur)
    (hu : IsUnorderedLeftJustifiedChain k base lam cur ds) :
    IsLeftJustifiedChain k base lam cur ds ↔ (stepBottomRows cur ds).Pairwise (· < ·) := by
  rw [← List.isChain_iff_pairwise]
  induction ds generalizing cur with
  | nil =>
    rw [isUnorderedLeftJustifiedChain_nil] at hu
    simp [stepBottomRows, hu]
  | cons next rest ih =>
    rw [isUnorderedLeftJustifiedChain_cons] at hu
    rw [isLeftJustifiedChain_cons, stepBottomRows]
    cases rest with
    | nil =>
      obtain ⟨h1, h2⟩ := hu
      rw [isUnorderedLeftJustifiedChain_nil] at h2
      subst h2
      simp [stepBottomRows, h1]
    | cons next' rest' =>
      rw [ih (hbase.trans hu.1.1.le) hu.2]
      have hsc : rimHookStartContent next' next < rimHookStartContent next cur ↔
          rimHookBottomRow next cur < rimHookBottomRow next' next := by
        rw [rimHookStartContent_of_isLeftJustified hu.1,
          rimHookStartContent_of_isLeftJustified
            ((isUnorderedLeftJustifiedChain_cons _ _ _ _ _ _).mp hu.2).1]
        exact ⟨fun h ↦ by_contra fun hle ↦ by
            have := base.strictAnti_intBetaNumber.antitone (not_lt.mp hle); omega,
          fun h ↦ base.strictAnti_intBetaNumber h⟩
      simp [stepBottomRows, hsc, hu.1]

private def listInvCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y ↦ decide (y ≤ x)) + listInvCount xs

/-- Any unordered left-justified $k$-ribbon chain canonically sorts into a strictly decreasing
starting-content `IsLeftJustifiedChain` with the same multiset of ribbon cell sets. -/
theorem exists_isLeftJustifiedChain_of_isUnordered {k : ℕ} {base lam cur : YoungDiagram}
    {ds : List YoungDiagram} (hbase : base ≤ cur)
    (hu : IsUnorderedLeftJustifiedChain k base lam cur ds) :
    ∃ ds' : List YoungDiagram,
      IsLeftJustifiedChain k base lam cur ds' ∧
      (((cur :: ds').zip ds').map fun xy ↦ xy.2.cells \ xy.1.cells).Perm
        (((cur :: ds).zip ds).map fun xy ↦ xy.2.cells \ xy.1.cells) := by
  suffices H : ∀ m (cur : YoungDiagram) (ds : List YoungDiagram),
      listInvCount (stepBottomRows cur ds) = m → base ≤ cur →
      IsUnorderedLeftJustifiedChain k base lam cur ds →
      ∃ ds' : List YoungDiagram, IsLeftJustifiedChain k base lam cur ds' ∧
        (((cur :: ds').zip ds').map fun xy ↦ xy.2.cells \ xy.1.cells).Perm
          (((cur :: ds).zip ds).map fun xy ↦ xy.2.cells \ xy.1.cells) by
    exact H (listInvCount (stepBottomRows cur ds)) cur ds rfl hbase hu
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro cur ds hm hbase hu
    by_cases hsorted : (stepBottomRows cur ds).Pairwise (· < ·)
    · exact ⟨ds, (isLeftJustifiedChain_iff_stepBottomRows_pairwise hbase hu).mpr hsorted,
        List.Perm.refl _⟩
    · rw [← List.isChain_iff_pairwise] at hsorted
      have hex : ∃ (i : ℕ) (hi : i + 1 < ds.length),
          ¬ ((stepBottomRows cur ds)[i]'(by rw [stepBottomRows_length]; omega) <
            (stepBottomRows cur ds)[i + 1]'(by rw [stepBottomRows_length]; exact hi)) := by
        by_contra! hall
        exact hsorted (List.isChain_iff_getElem.mpr fun i hi ↦ by
          rw [stepBottomRows_length] at hi; exact hall i hi)
      obtain ⟨i, hi, hnot⟩ := hex
      have hswap_step : ∀ (i : ℕ) (cur : YoungDiagram) (ds : List YoungDiagram)
          (hi : i + 1 < ds.length),
          base ≤ cur → IsUnorderedLeftJustifiedChain k base lam cur ds →
          ¬ ((stepBottomRows cur ds)[i]'(by rw [stepBottomRows_length]; omega) <
            (stepBottomRows cur ds)[i + 1]'(by rw [stepBottomRows_length]; exact hi)) →
          ∃ ds1 : List YoungDiagram,
            IsUnorderedLeftJustifiedChain k base lam cur ds1 ∧
            (((cur :: ds1).zip ds1).map fun xy ↦ xy.2.cells \ xy.1.cells).Perm
              (((cur :: ds).zip ds).map fun xy ↦ xy.2.cells \ xy.1.cells) ∧
            (stepBottomRows cur ds1).Perm (stepBottomRows cur ds) ∧
            listInvCount (stepBottomRows cur ds1) < listInvCount (stepBottomRows cur ds) := by
        intro idx; induction idx with
        | zero =>
          intro cur ds hi hbase hu hnot
          rcases ds with _ | ⟨next, _ | ⟨next2, rest⟩⟩
          · simp at hi
          · simp at hi
          · rw [isUnorderedLeftJustifiedChain_cons, isUnorderedLeftJustifiedChain_cons] at hu
            simp only [stepBottomRows, List.getElem_cons_zero, List.getElem_cons_succ, not_lt]
              at hnot
            obtain ⟨mid, hm1, hm2, hbm1, hbm2, hlt, hs1, hs2⟩ :=
              swap_leftJustified_step hu.1 hu.2.1 hbase hnot
            refine ⟨mid :: next2 :: rest, ?_, ?_, ?_, ?_⟩
            · rw [isUnorderedLeftJustifiedChain_cons, isUnorderedLeftJustifiedChain_cons]
              exact ⟨hm1, hm2, hu.2.2⟩
            · simp only [List.zip_cons_cons, List.map_cons, hs1, hs2]
              exact List.Perm.swap _ _ _
            · simp only [stepBottomRows, hbm1, hbm2]
              exact List.Perm.swap _ _ _
            · simp only [stepBottomRows, listInvCount, List.countP_cons, hbm1, hbm2]
              have hc1 : decide (rimHookBottomRow next cur ≤ rimHookBottomRow next2 next) =
                  false := decide_eq_false (not_le.mpr (by rw [← hbm1, ← hbm2]; exact hlt))
              have hc2 : decide (rimHookBottomRow next2 next ≤ rimHookBottomRow next cur) =
                  true := decide_eq_true hnot
              rw [hc1, hc2]; simp; omega
        | succ idx ihidx =>
          intro cur ds hi hbase hu hnot
          rcases ds with _ | ⟨next, rest⟩
          · simp at hi
          · rw [isUnorderedLeftJustifiedChain_cons] at hu
            have hi' : idx + 1 < rest.length := by simpa using hi
            have hnot' : ¬ ((stepBottomRows next rest)[idx]'(by
                rw [stepBottomRows_length]; omega) <
                (stepBottomRows next rest)[idx + 1]'(by
                  rw [stepBottomRows_length]; exact hi')) := by
              simpa [stepBottomRows] using hnot
            obtain ⟨rest1, hrest1_u, hrest1_perm, hbot_perm, hrest1_inv⟩ :=
              ihidx next rest hi' (hbase.trans hu.1.1.le) hu.2 hnot'
            refine ⟨next :: rest1, ?_, ?_, ?_, ?_⟩
            · rw [isUnorderedLeftJustifiedChain_cons]; exact ⟨hu.1, hrest1_u⟩
            · simp only [List.zip_cons_cons, List.map_cons]
              exact List.Perm.cons _ hrest1_perm
            · simp only [stepBottomRows]; exact List.Perm.cons _ hbot_perm
            · simp only [stepBottomRows, listInvCount]
              rw [hbot_perm.countP_eq (fun y ↦ decide (y ≤ rimHookBottomRow next cur))]
              omega
      obtain ⟨ds1, hds1_u, hds1_perm, _, hds1_inv⟩ := hswap_step i cur ds hi hbase hu hnot
      obtain ⟨ds', hds'_ch, hds'_perm⟩ :=
        ih (listInvCount (stepBottomRows cur ds1)) (hm ▸ hds1_inv) cur ds1 rfl hbase hds1_u
      exact ⟨ds', hds'_ch, hds'_perm.trans hds1_perm⟩

/-- Predicate defining when `(nu, ds)` is a $k$-good pair for `lam / mu`: `nu / mu` is a
horizontal strip (`nu.InterlacedBy mu`) and `nu :: ds` is a left-justified $k$-ribbon chain ending
at `lam` with strictly decreasing starting content. -/
def IsGoodPair (k : ℕ) (lam mu nu : YoungDiagram) (ds : List YoungDiagram) : Prop :=
  nu.InterlacedBy mu ∧ IsLeftJustifiedChain k nu lam nu ds

/-- Unfolding characterization of `IsGoodPair`. -/
theorem isGoodPair_iff (k : ℕ) (lam mu nu : YoungDiagram) (ds : List YoungDiagram) :
    IsGoodPair k lam mu nu ds ↔
      nu.InterlacedBy mu ∧
        (nu :: ds).getLast (List.cons_ne_nil _ _) = lam ∧
        (∀ xy ∈ (nu :: ds).zip ds, IsLeftJustifiedRimHook k nu xy.1 xy.2) ∧
        (((nu :: ds).zip ds).map fun xy ↦ rimHookStartContent xy.2 xy.1).Pairwise (· > ·) := by
  rw [IsGoodPair, isLeftJustifiedChain_iff_pairwise]

/-- A **$k$-good pair** $(\nu, \Theta)$ for the skew shape $\lambda / \mu$. -/
abbrev GoodPair (k : ℕ) (lam mu : YoungDiagram) : Type :=
  { p : YoungDiagram × List YoungDiagram // IsGoodPair k lam mu p.1 p.2 }

namespace GoodPair

/-- The intermediate base Young diagram `ν` of a good pair `p`. -/
def nu {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) : YoungDiagram := p.1.1

/-- The list of strictly growing intermediate Young diagrams `[λ₁, …, λ_q]` above `p.nu`. -/
def ds {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) : List YoungDiagram := p.1.2

/-- The full chain `[λ₀, λ₁, …, λ_q]` starting at `p.nu`. -/
def chain {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) : List YoungDiagram :=
  p.nu :: p.ds

/-- The consecutive diagram pairs `(λ_{i-1}, λ_i)` along the chain of `p`. -/
def stepPairs {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    List (YoungDiagram × YoungDiagram) :=
  p.chain.zip p.ds

/-- The list of disjoint $k$-ribbon cell sets `Θ_i = λ_i \ λ_{i-1}` tiling `lam / p.nu`. -/
def tilings {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) : List (Finset (ℕ × ℕ)) :=
  p.stepPairs.map fun xy ↦ xy.2.cells \ xy.1.cells

/-- The total height `∑ ht(Θ_i)` of all ribbons in `p`. -/
def totalHeight {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) : ℕ :=
  (p.tilings.map ribbonHeight).sum

/-- Unfolding equation for `GoodPair.chain`. -/
theorem chain_def {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    p.chain = p.nu :: p.ds := by rw [chain]

/-- Unfolding equation for `GoodPair.stepPairs`. -/
theorem stepPairs_def {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    p.stepPairs = p.chain.zip p.ds := by rw [stepPairs]

/-- Unfolding equation for `GoodPair.tilings`. -/
theorem tilings_def {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    p.tilings = p.stepPairs.map fun xy ↦ xy.2.cells \ xy.1.cells := by rw [tilings]

/-- Unfolding equation for `GoodPair.totalHeight`. -/
theorem totalHeight_def {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    p.totalHeight = (p.tilings.map ribbonHeight).sum := by rw [totalHeight]

/-- The signed weight `∏ (-1)^(ht(Θ_i) + 1)` of a good pair `p`. -/
def signWeight {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) : ℤ :=
  (p.tilings.map fun θ ↦ (-1 : ℤ) ^ (ribbonHeight θ + 1)).prod

/-- Construct a `GoodPair k lam mu` from `nu`, `ds`, interlacing, and chain witnesses. -/
def mk {k : ℕ} {lam mu : YoungDiagram} (nu : YoungDiagram) (ds : List YoungDiagram)
    (hinter : nu.InterlacedBy mu) (hchain : IsLeftJustifiedChain k nu lam nu ds) :
    GoodPair k lam mu :=
  ⟨(nu, ds), hinter, hchain⟩

@[simp, grind =]
theorem nu_mk {k : ℕ} {lam mu : YoungDiagram} (nu : YoungDiagram) (ds : List YoungDiagram)
    (hinter : nu.InterlacedBy mu) (hchain : IsLeftJustifiedChain k nu lam nu ds) :
    (mk nu ds hinter hchain).nu = nu := (rfl)

@[simp, grind =]
theorem ds_mk {k : ℕ} {lam mu : YoungDiagram} (nu : YoungDiagram) (ds : List YoungDiagram)
    (hinter : nu.InterlacedBy mu) (hchain : IsLeftJustifiedChain k nu lam nu ds) :
    (mk nu ds hinter hchain).ds = ds := (rfl)

/-- Extensionality for `GoodPair`. -/
theorem ext {k : ℕ} {lam mu : YoungDiagram} {p q : GoodPair k lam mu}
    (hnu : p.nu = q.nu) (hds : p.ds = q.ds) : p = q :=
  Subtype.ext (Prod.ext hnu hds)

/-- `p.nu` interlaces `mu` (`p.nu / mu` is a horizontal strip). -/
theorem interlaced {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    p.nu.InterlacedBy mu := p.2.1

/-- `p.chain` is a left-justified $k$-ribbon chain ending at `lam`. -/
theorem isLeftJustifiedChain {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    IsLeftJustifiedChain k p.nu lam p.nu p.ds := p.2.2

/-- Ordering chain `mu ≤ p.nu ≤ lam`. -/
theorem le_nu_and_nu_le {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    mu ≤ p.nu ∧ p.nu ≤ lam :=
  ⟨p.interlaced.le, p.isLeftJustifiedChain.isUnordered.le⟩

/-- `p.tilings.length = p.ds.length`. -/
@[simp, grind =]
theorem length_tilings {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    p.tilings.length = p.ds.length := by
  simp [tilings, stepPairs, chain]

/-- `p.signWeight = (-1 : ℤ) ^ (p.tilings.length + p.totalHeight)`. -/
theorem signWeight_eq_neg_one_pow {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    p.signWeight = (-1 : ℤ) ^ (p.tilings.length + p.totalHeight) := by
  rw [signWeight, totalHeight]
  induction p.tilings with
  | nil => simp
  | cons θ θs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih]
    rw [← pow_add]; ring_nf

/-- Pairwise disjointness and total union `lam.cells \ p.nu.cells` for `p.tilings`. -/
theorem tilings_disjoint_and_foldr {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    p.tilings.Pairwise Disjoint ∧ p.tilings.foldr (· ∪ ·) ∅ = lam.cells \ p.nu.cells :=
  p.isLeftJustifiedChain.isUnordered.tilings_disjoint_and_foldr

private theorem chain_card_lt {k : ℕ} {base lam cur : YoungDiagram} {ds : List YoungDiagram}
    (h : IsUnorderedLeftJustifiedChain k base lam cur ds) :
    cur.card + ds.length ≤ lam.card ∧
      ∀ d ∈ ds, d ≤ lam := by
  induction ds generalizing cur with
  | nil =>
    rw [isUnorderedLeftJustifiedChain_nil] at h; subst h; simp
  | cons next rest ih =>
    rw [isUnorderedLeftJustifiedChain_cons] at h
    obtain ⟨hcard, hmem⟩ := ih h.2
    have hlt := h.1.1.card_lt
    refine ⟨by simp; omega, fun d hd ↦ ?_⟩
    rcases List.mem_cons.mp hd with rfl | hdr
    · exact h.2.le
    · exact hmem d hdr

/-- Every `GoodPair k lam mu` inhabits a finite type. -/
theorem finite_goodPair (k : ℕ) (lam mu : YoungDiagram) : Finite (GoodPair k lam mu) := by
  classical
  have : Finite (Set.Iic lam) := YoungDiagram.finite_Iic lam
  let f : GoodPair k lam mu →
      Set.Iic lam × Fin (lam.card + 1) × (Fin lam.card → Set.Iic lam) := fun p ↦
    have h := chain_card_lt p.isLeftJustifiedChain.isUnordered
    have hlen : p.ds.length ≤ lam.card := by omega
    (⟨p.nu, p.le_nu_and_nu_le.2⟩, ⟨p.ds.length, Nat.lt_succ_of_le hlen⟩,
      fun i ↦ if hi : i.1 < p.ds.length then
        ⟨p.ds[i.1], h.2 _ (List.getElem_mem hi)⟩ else ⟨lam, Set.mem_Iic.mpr le_rfl⟩)
  refine Finite.of_injective f fun p q hpq ↦ ?_
  have hnu : p.nu = q.nu := congrArg (fun x ↦ (x.1 : YoungDiagram)) hpq
  have hlen : p.ds.length = q.ds.length := congrArg (fun x ↦ (x.2.1 : ℕ)) hpq
  have hds : p.ds = q.ds := List.ext_getElem hlen fun i hi1 hi2 ↦ by
    have hp_bound := chain_card_lt p.isLeftJustifiedChain.isUnordered
    have hcard_lt : i < lam.card := by omega
    have hfn := congrFun (congrArg (fun x ↦ x.2.2) hpq) ⟨i, hcard_lt⟩
    have hval := congrArg Subtype.val hfn
    dsimp only [f] at hval
    rw [dite_eq_left hi1, dite_eq_left hi2] at hval
    exact hval
  exact GoodPair.ext hnu hds

/-- Canonical `Fintype` instance on `GoodPair`. -/
noncomputable scoped instance instFintype (k : ℕ) (lam mu : YoungDiagram) :
    Fintype (GoodPair k lam mu) :=
  have := finite_goodPair k lam mu
  Fintype.ofFinite _

/-- Uniqueness of canonical chain reconstruction from `p.nu` and `p.tilings.toFinset`. -/
theorem eq_of_nu_eq_of_tilings_toFinset_eq {k : ℕ} {lam mu : YoungDiagram}
    {p q : GoodPair k lam mu} (hnu : p.nu = q.nu)
    (hset : p.tilings.toFinset = q.tilings.toFinset) :
    p = q := by
  classical
  have hsort_list : ∀ (base cur : YoungDiagram) (ds : List YoungDiagram),
      base ≤ cur → IsLeftJustifiedChain k base lam cur ds →
      ((((cur :: ds).zip ds).map fun xy ↦ xy.2.cells \ xy.1.cells).map
        (fun θ ↦ if h : (θ.image Prod.fst).Nonempty then (θ.image Prod.fst).max' h else 0)) =
        stepBottomRows cur ds := fun base cur ds hbase hch ↦ by
    induction ds generalizing cur with
    | nil => rfl
    | cons next rest ih =>
      rw [isLeftJustifiedChain_cons] at hch
      simp only [List.zip_cons_cons, List.map_cons, stepBottomRows,
        ih next (hbase.trans hch.1.1.le) hch.2.2]
      congr 1
      rw [image_fst_sdiff_eq_rimHookRows, rimHookBottomRow_def]
  have hbot_strict : ∀ (r : GoodPair k lam mu),
      ((r.tilings.map fun θ ↦ if h : (θ.image Prod.fst).Nonempty then
        (θ.image Prod.fst).max' h else 0)).Pairwise (· < ·) := fun r ↦ by
    rw [tilings, stepPairs, chain, hsort_list r.nu r.nu r.ds le_rfl r.isLeftJustifiedChain]
    exact (isLeftJustifiedChain_iff_stepBottomRows_pairwise le_rfl
      r.isLeftJustifiedChain.isUnordered).mp r.isLeftJustifiedChain
  have hperm_list : p.tilings = q.tilings := by
    let key (θ : Finset (ℕ × ℕ)) : ℕ :=
      if h : (θ.image Prod.fst).Nonempty then (θ.image Prod.fst).max' h else 0
    have hkey_p : (p.tilings.map key).Pairwise (· < ·) := hbot_strict p
    have hkey_q : (q.tilings.map key).Pairwise (· < ·) := hbot_strict q
    have hnodup_p : p.tilings.Nodup :=
      (hkey_p.imp ne_of_lt).of_map key (fun _ _ hab heq ↦ hab (congrArg key heq))
    have hnodup_q : q.tilings.Nodup :=
      (hkey_q.imp ne_of_lt).of_map key (fun _ _ hab heq ↦ hab (congrArg key heq))
    have hperm_til : p.tilings.Perm q.tilings :=
      (List.perm_iff_count.mpr fun θ ↦ by
        rw [List.Nodup.count hnodup_p, List.Nodup.count hnodup_q]
        have hmem_iff : θ ∈ p.tilings ↔ θ ∈ q.tilings := by
          rw [← List.mem_toFinset, ← List.mem_toFinset, hset]
        simp [hmem_iff])
    have hsort : ∀ (l₁ l₂ : List (Finset (ℕ × ℕ))),
        l₁.Perm l₂ → (l₁.map key).Pairwise (· < ·) → (l₂.map key).Pairwise (· < ·) → l₁ = l₂ := by
      intro l₁; induction l₁ with
      | nil => intro l₂ hp _ _; exact (List.perm_nil.mp hp.symm).symm
      | cons a as iha =>
        intro l₂ hp hl₁ hl₂
        cases l₂ with
        | nil => simp at hp
        | cons b bs =>
          rw [List.map_cons, List.pairwise_cons] at hl₁ hl₂
          have ha_mem : a ∈ b :: bs := hp.subset List.mem_cons_self
          have hb_mem : b ∈ a :: as := hp.symm.subset List.mem_cons_self
          have hab_le : key a ≤ key b := by
            rcases List.mem_cons.mp hb_mem with rfl | hb'
            · exact le_rfl
            · exact (hl₁.1 (key b) (List.mem_map_of_mem hb')).le
          have hba_le : key b ≤ key a := by
            rcases List.mem_cons.mp ha_mem with rfl | ha'
            · exact le_rfl
            · exact (hl₂.1 (key a) (List.mem_map_of_mem ha')).le
          have hka : key a = key b := le_antisymm hab_le hba_le
          have hab : a = b := by
            rcases List.mem_cons.mp hb_mem with rfl | hb'
            · rfl
            · exact False.elim (ne_of_lt (hl₁.1 (key b) (List.mem_map_of_mem hb')) hka)
          subst hab
          congr 1; exact iha bs ((List.perm_cons a).mp hp) hl₁.2 hl₂.2
    exact hsort p.tilings q.tilings hperm_til hkey_p hkey_q
  have hds_eq : ∀ (base cur : YoungDiagram) (ds₁ ds₂ : List YoungDiagram),
      IsUnorderedLeftJustifiedChain k base lam cur ds₁ →
      IsUnorderedLeftJustifiedChain k base lam cur ds₂ →
      (((cur :: ds₁).zip ds₁).map fun xy ↦ xy.2.cells \ xy.1.cells) =
        (((cur :: ds₂).zip ds₂).map fun xy ↦ xy.2.cells \ xy.1.cells) →
      ds₁ = ds₂ := fun base cur ds₁ ds₂ h₁ h₂ heq ↦ by
    induction ds₁ generalizing cur ds₂ with
    | nil =>
      cases ds₂ with
      | nil => rfl
      | cons _ _ => simp at heq
    | cons x₁ xs₁ ih₁ =>
      cases ds₂ with
      | nil => simp at heq
      | cons x₂ xs₂ =>
        rw [isUnorderedLeftJustifiedChain_cons] at h₁ h₂
        simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq] at heq
        have hx : x₁ = x₂ := YoungDiagram.ext (by
          have h1 := YoungDiagram.cells_subset_iff.mpr h₁.1.1.le
          have h2 := YoungDiagram.cells_subset_iff.mpr h₂.1.1.le
          ext c; simp only [YoungDiagram.mem_cells]
          have hdiff := Finset.ext_iff.mp heq.1 c
          simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hdiff
          by_cases hcur : c ∈ cur.cells
          · exact ⟨fun _ ↦ h2 hcur, fun _ ↦ h1 hcur⟩
          · exact ⟨fun hx1 ↦ (hdiff.mp ⟨hx1, hcur⟩).1, fun hx2 ↦ (hdiff.mpr ⟨hx2, hcur⟩).1⟩)
        subst hx
        congr 1; exact ih₁ x₁ xs₂ h₁.2 h₂.2 heq.2
  have htil_eq : (((q.nu :: p.ds).zip p.ds).map fun xy ↦ xy.2.cells \ xy.1.cells) =
      (((q.nu :: q.ds).zip q.ds).map fun xy ↦ xy.2.cells \ xy.1.cells) := by
    change _ = q.tilings
    rw [← hperm_list, tilings, stepPairs, chain, hnu]
  have hp_unord : IsUnorderedLeftJustifiedChain k q.nu lam q.nu p.ds := by
    have := p.isLeftJustifiedChain.isUnordered
    rwa [hnu] at this
  exact GoodPair.ext hnu (hds_eq q.nu q.nu p.ds q.ds hp_unord q.isLeftJustifiedChain.isUnordered
    htil_eq)

end GoodPair

end LeftJustifiedRibbons

section BaseGraph
/-! ### 2. Base Graphs and `prop:initial` -/

/-- A $k$-Petrie graph `skewPetrieEndpoints k nu mu n` is a **base graph** if its all-downward
orientation `fun _ ↦ false` is a good orientation. -/
def IsBaseGraph (k : ℕ) (nu mu : YoungDiagram) (n : ℕ) : Prop :=
  IsGoodOrientation (skewPetrieEndpoints k nu mu n) (fun _ ↦ false)

/-- Monotonicity of `i ↦ (skewPetrieEndpoints k nu mu n i).1 = clusterOfCell mu n (rowCell nu i)`.
-/
theorem monotone_skewPetrieEndpoints_fst (k : ℕ) (nu mu : YoungDiagram) (n : ℕ) :
    Monotone (fun i : Fin n ↦ (skewPetrieEndpoints k nu mu n i).1) := by
  intro i j hij
  simp only [skewPetrieEndpoints_def]
  exact monotone_clusterOfCell mu n
    ((strictMono_rowCell nu).monotone (Fin.le_iff_val_le_val.mp hij))

/-- `IsBaseGraph k nu mu n` holds iff `(skewPetrieEndpoints k nu mu n i).1 = Fin.castSucc i` for
every `i : Fin n`. -/
theorem isBaseGraph_iff_skewPetrieEndpoints_fst_eq (k : ℕ) (nu mu : YoungDiagram) (n : ℕ) :
    IsBaseGraph k nu mu n ↔
      ∀ i : Fin n, (skewPetrieEndpoints k nu mu n i).1 = Fin.castSucc i := by
  rw [IsBaseGraph, isGoodOrientation_iff_exists_perm]
  simp only [orientTail_false]
  constructor
  · rintro ⟨τ, hτ⟩
    have hsm : StrictMono τ := fun i j hij ↦ by
      have hm := monotone_skewPetrieEndpoints_fst k nu mu n hij.le
      dsimp only at hm
      rw [hτ i, hτ j, Fin.castSucc_le_castSucc_iff] at hm
      exact lt_of_le_of_ne hm (fun heq ↦ hij.ne (τ.injective heq))
    have hτ_id : ∀ i : Fin n, τ i = i := fun i ↦ by
      have hge : i ≤ τ i := hsm.id_le i
      have hle : τ i ≤ i := by
        by_contra! hlt
        have hcard1 : (Finset.univ.filter fun j : Fin n ↦ i ≤ j).card ≤
            (Finset.univ.filter fun j : Fin n ↦ i < τ j).card := by
          refine Finset.card_le_card_of_injOn id (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ h)
          rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases eq_or_lt_of_le hj.2 with rfl | hlt'
          · exact hlt
          · exact hlt.trans (hsm hlt')
        have himg : (Finset.univ.filter fun j : Fin n ↦ i < τ j) =
            (Finset.univ.filter fun k : Fin n ↦ i < k).map
              ⟨τ.symm, τ.symm.injective⟩ := by
          ext j; simp [Finset.mem_filter]
        rw [himg, Finset.card_map] at hcard1
        have hlt_card : (Finset.univ.filter fun k : Fin n ↦ i < k).card <
            (Finset.univ.filter fun j : Fin n ↦ i ≤ j).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx ↦ by rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2.le⟩,
            fun h ↦ by
              have hm : i ∈ Finset.univ.filter fun k : Fin n ↦ i < k := by
                rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
              exact lt_irrefl i (Finset.mem_filter.mp hm).2⟩)
        omega
      exact le_antisymm hle hge
    intro i; rw [hτ i, hτ_id i]
  · intro h; exact ⟨Equiv.refl (Fin n), fun i ↦ h i⟩

/-- **Base graph characterization**: for `nu.colLen 0 ≤ n` and `mu.colLen 0 ≤ n`,
`IsBaseGraph k nu mu n ↔ nu.InterlacedBy mu`. -/
theorem isBaseGraph_iff_interlacedBy (k : ℕ) {nu mu : YoungDiagram} {n : ℕ}
    (hnu : nu.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) :
    IsBaseGraph k nu mu n ↔ nu.InterlacedBy mu := by
  rw [isBaseGraph_iff_skewPetrieEndpoints_fst_eq, YoungDiagram.interlacedBy_iff]
  constructor
  · intro h i
    rcases lt_or_ge i n with hi | hi
    · have hi_eq := congrArg Fin.val (h ⟨i, hi⟩)
      simp only [skewPetrieEndpoints_def, Fin.val_castSucc] at hi_eq
      have hle1 : (clusterOfCell mu n (rowCell nu i) : ℕ) ≤ ((⟨i, hi⟩ : Fin n) : ℕ) :=
        hi_eq.le
      rw [coe_clusterOfCell_le_iff, Fin.val_mk, rowCell_apply, YoungDiagram.intBetaNumber_apply]
        at hle1
      refine ⟨?_, by omega⟩
      by_cases hi1 : i + 1 < n
      · have hhi1 := congrArg Fin.val (h ⟨i + 1, hi1⟩)
        simp only [skewPetrieEndpoints_def, Fin.val_castSucc] at hhi1
        have hlt1 : ((⟨i, hi⟩ : Fin n) : ℕ) <
            (clusterOfCell mu n (rowCell nu (i + 1)) : ℕ) := by dsimp; omega
        rw [lt_coe_clusterOfCell_iff, Fin.val_mk, rowCell_apply, YoungDiagram.intBetaNumber_apply]
          at hlt1
        omega
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hnu.trans (by omega))]
        exact Nat.zero_le _
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hnu.trans (by omega)),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hmu.trans hi)]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · intro hint i
    apply Fin.ext; rw [Fin.val_castSucc, skewPetrieEndpoints_def]
    have h1 : (clusterOfCell mu n (rowCell nu i) : ℕ) ≤ (i : ℕ) := by
      rw [coe_clusterOfCell_le_iff, rowCell_apply, YoungDiagram.intBetaNumber_apply]
      have := (hint i.1).2; omega
    have h2 : i.1 ≤ (clusterOfCell mu n (rowCell nu i) : ℕ) := by
      rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      · let i' : Fin n := ⟨i.1 - 1, by omega⟩
        suffices (i' : ℕ) < (clusterOfCell mu n (rowCell nu i) : ℕ) by dsimp [i'] at this; omega
        rw [lt_coe_clusterOfCell_iff, rowCell_apply, YoungDiagram.intBetaNumber_apply]
        have := (hint (i.1 - 1)).1
        rw [show i.1 - 1 + 1 = i.1 by omega] at this
        dsimp [i']; omega
    exact le_antisymm h1 h2

/-- Row-wise upper-triangular Petrie-matrix equivalence for base trees: under `1 ≤ k`,
`nu.colLen 0 ≤ n`, and `nu.InterlacedBy mu`,
`(petrieGraph (petrieBlockMatrix k nu mu n)).IsTree ↔ ∀ i, nu.rowLen i < mu.rowLen i + k`. -/
theorem isTree_petrieBlockMatrix_iff_of_interlacedBy {k : ℕ} (hk : 1 ≤ k)
    {nu mu : YoungDiagram} {n : ℕ} (hnu : nu.colLen 0 ≤ n)
    (hint : nu.InterlacedBy mu) :
    (petrieGraph (petrieBlockMatrix k nu mu n)).IsTree ↔
      ∀ i, nu.rowLen i < mu.rowLen i + k := by
  have hP : IsPetrieMatrix (petrieBlockMatrix k nu mu n) := (isPetrieMatrix_iff _).mpr fun i ↦
    (isPetrieRow_iff _).mpr ⟨(skewPetrieEndpoints k nu mu n i).1,
      (skewPetrieEndpoints k nu mu n i).2, skewPetrieEndpoints_fst_le_snd k nu mu n i,
      funext fun j ↦ by rw [petrieBlockMatrix_apply_eq_interval, intervalVec_of_le
        (skewPetrieEndpoints_fst_le_snd k nu mu n i)]⟩
  rw [← det_petrieMatrix_ne_zero_iff_isTree hP]
  constructor
  · intro hne i
    by_contra! hge
    have hin : i < n := by
      by_contra! hni
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hnu.trans hni)] at hge
      omega
    exact hne (det_petrieBlockMatrix_eq_zero_of_rowLen_ge k hge hin)
  · intro hlt
    have htri : (petrieBlockMatrix k nu mu n).BlockTriangular id := fun i j hji ↦ by
      rw [petrieBlockMatrix_apply, ite_eq_right]
      have hj_le : j.1 + 1 ≤ i.1 := Fin.lt_def.mp hji
      have h1 : nu.rowLen i.1 ≤ nu.rowLen (j.1 + 1) := nu.rowLen_anti _ _ hj_le
      have h2 : nu.rowLen (j.1 + 1) ≤ mu.rowLen j.1 := hint.rowLen_succ_le j.1
      simp only [YoungDiagram.intBetaNumber_apply]; omega
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ i : Fin n, petrieBlockMatrix k nu mu n i i = 1 := fun i ↦ by
      rw [petrieBlockMatrix_apply, ite_eq_left]
      simp only [YoungDiagram.intBetaNumber_apply]
      have := hint.rowLen_le i.1; have := hlt i.1; omega
    rw [Finset.prod_congr rfl fun i _ ↦ hdiag i, Finset.prod_const_one]
    exact one_ne_zero

/-- **Initial base-graph and base-tree theorem** (`prop:initial`): for `1 ≤ k`, `nu.colLen 0 ≤ n`,
and `mu.colLen 0 ≤ n`, `(petrieGraph (petrieBlockMatrix k nu mu n)).IsTree ∧ IsBaseGraph k nu mu n`
holds iff `nu.InterlacedBy mu` and every row of `nu / mu` has size `< k`. -/
theorem isTree_petrieBlockMatrix_and_isBaseGraph_iff {k : ℕ} (hk : 1 ≤ k)
    {nu mu : YoungDiagram} {n : ℕ} (hnu : nu.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) :
    (petrieGraph (petrieBlockMatrix k nu mu n)).IsTree ∧ IsBaseGraph k nu mu n ↔
      nu.InterlacedBy mu ∧ ∀ i, nu.rowLen i < mu.rowLen i + k := by
  rw [isBaseGraph_iff_interlacedBy k hnu hmu]
  exact ⟨fun ⟨hT, hint⟩ ↦ ⟨hint, (isTree_petrieBlockMatrix_iff_of_interlacedBy hk hnu hint).mp hT⟩,
    fun ⟨hint, hlt⟩ ↦ ⟨(isTree_petrieBlockMatrix_iff_of_interlacedBy hk hnu hint).mpr hlt, hint⟩⟩

/-- Endpoint-graph version of `isTree_petrieBlockMatrix_and_isBaseGraph_iff`. -/
theorem isTree_petrieGraphOfEndpoints_and_isBaseGraph_iff {k : ℕ} (hk : 1 ≤ k)
    {nu mu : YoungDiagram} {n : ℕ} (hnu : nu.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) :
    (petrieGraphOfEndpoints (skewPetrieEndpoints k nu mu n)).IsTree ∧ IsBaseGraph k nu mu n ↔
      nu.InterlacedBy mu ∧ ∀ i, nu.rowLen i < mu.rowLen i + k := by
  have hrow : ∀ i : Fin n, petrieBlockMatrix k nu mu n i =
      intervalVec (skewPetrieEndpoints k nu mu n i).1 (skewPetrieEndpoints k nu mu n i).2 :=
    fun i ↦ funext fun j ↦ by
      rw [petrieBlockMatrix_apply_eq_interval,
        intervalVec_of_le (skewPetrieEndpoints_fst_le_snd k nu mu n i)]
  constructor
  · rintro ⟨hT, hbase⟩
    have hgraph := petrieGraphOfEndpoints_eq_petrieGraph_of_loopless
      (skewPetrieEndpoints_fst_le_snd k nu mu n) hrow (Or.inl hT.loopless)
    rw [hgraph] at hT
    exact (isTree_petrieBlockMatrix_and_isBaseGraph_iff hk hnu hmu).mp ⟨hT, hbase⟩
  · intro h
    obtain ⟨hT, hbase⟩ := (isTree_petrieBlockMatrix_and_isBaseGraph_iff hk hnu hmu).mpr h
    have hgraph := petrieGraphOfEndpoints_eq_petrieGraph_of_loopless
      (skewPetrieEndpoints_fst_le_snd k nu mu n) hrow (Or.inr hT.loopless)
    exact ⟨hgraph ▸ hT, hbase⟩

end BaseGraph

end Papers.arxiv_2509_16872

