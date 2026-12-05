module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chih-Cheng Rex Yuan, Bow-Yaw Wang,
   "SAT-Solving the Poset Cover Problem", arXiv:2505.04013, https://arxiv.org/abs/2505.04013.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04013/README.md.
-/

public import Papers.arxiv_2505_04013.Posets
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Chain
import Mathlib.Logic.Equiv.Defs

/-!
# Swap Graphs, Moats, Inversions, and Swapping Sequences

This module formalizes the adjacent-transposition (swap) relation, swap graphs, moats
(Section 3.2.2, `main.tex:341-362`), and the inversion and swapping-sequence lemmas of
Appendix A (Lemmas 1–6, `main.tex:480-510`) of Chih-Cheng Rex Yuan and Bow-Yaw Wang,
*"SAT-Solving the Poset Cover Problem"* (`arXiv:2505.04013`).

## Main definitions

- `Papers.arxiv_2505_04013.SwapAt`, `Papers.arxiv_2505_04013.SwapAdj`: adjacent transposition
  `L₁ ↔_{x,y} L₂` and `L₁ ↔ L₂` (`main.tex:341`).
- `Papers.arxiv_2505_04013.swapFn`: the swapping function `L[x, y]` (`main.tex:480`).
- `Papers.arxiv_2505_04013.fullSwapGraph`, `Papers.arxiv_2505_04013.swapGraph`: the swap
  graph `G(Υ)` (`main.tex:343`).
- `Papers.arxiv_2505_04013.moatComp`, `Papers.arxiv_2505_04013.moat`: component moats and
  `moat(Υ)` (`main.tex:362`).
- `Papers.arxiv_2505_04013.dirInversions`, `Papers.arxiv_2505_04013.unordInversions`,
  `Papers.arxiv_2505_04013.invCount`: directed/unordered inversion sets and inversion number
  `inv(L, L')` (`main.tex:484`).
- `Papers.arxiv_2505_04013.IsSwapSeq`, `Papers.arxiv_2505_04013.IsMinSwapSeq`: swapping
  sequences and minimal swapping sequences (`main.tex:482-484`).

## Main results

- `Papers.arxiv_2505_04013.mem_moat_iff` & `Papers.arxiv_2505_04013.moat_subset_compl`:
  characterization and complement inclusion of `moat(Υ)`.
- `Papers.arxiv_2505_04013.exists_incomp_covered_of_nonempty`: Appendix Lemma 1 (`main.tex:488`).
- `Papers.arxiv_2505_04013.exists_linearExt_covered_swap`: Appendix Lemma 2 (`main.tex:492`).
- `Papers.arxiv_2505_04013.appendix_lemma3_repaired_dir`,
  `Papers.arxiv_2505_04013.appendix_lemma3_repaired_incomp`,
  `Papers.arxiv_2505_04013.card_complInterLe`, and
  `Papers.arxiv_2505_04013.counterexample_appendix_lemma3_literal`: sharp repairs and literal
  counterexample for Appendix Lemma 3 (`main.tex:496-498`).
- `Papers.arxiv_2505_04013.dirInversions_eq_diff_inter` &
  `Papers.arxiv_2505_04013.unordInversions_eq_incomp_inter`: Appendix Lemma 4 (`main.tex:500`).
- `Papers.arxiv_2505_04013.swapGraph_lang_dist_eq_invCount`: Appendix Lemma 5 (`main.tex:504`).
- `Papers.arxiv_2505_04013.linearExt_of_mem_minSwapSeq`: Appendix Lemma 6 (`main.tex:508`).
-/

public section

universe u

namespace Papers.arxiv_2505_04013

/-! ### Adjacent Transposition (Swap) Relation and Swapping Function -/

section SwapRelation

variable {Ω : Type u}

/-- The order-pair set of a poset `P`, `{ (x, y) | x ≤_P y }`. -/
def Poset.orderSet (P : Poset Ω) : Set (Ω × Ω) :=
  { p | P.le p.1 p.2 }

@[simp]
theorem Poset.mem_orderSet_iff (P : Poset Ω) (p : Ω × Ω) : p ∈ P.orderSet ↔ P.le p.1 p.2 :=
  Iff.rfl

/-- The labeled adjacent-transposition (swap) relation `L₁ ↔_{x,y} L₂` (Section 3.2.2,
`main.tex:341`):
`≤_{L₁} ∩ ≤_{L₂} = (≤_{L₁} ∪ ≤_{L₂}) \ {(x, y), (y, x)}`. -/
def SwapAt (x y : Ω) (L₁ L₂ : LinearPoset Ω) : Prop :=
  L₁.toPoset.orderSet ∩ L₂.toPoset.orderSet =
    (L₁.toPoset.orderSet ∪ L₂.toPoset.orderSet) \ {(x, y), (y, x)}

/-- The unlabeled adjacent-transposition (swap) relation `L₁ ↔ L₂` (Section 3.2.2,
`main.tex:341`). -/
def SwapAdj (L₁ L₂ : LinearPoset Ω) : Prop :=
  ∃ x y : Ω, SwapAt x y L₁ L₂

/-- Symmetry of `SwapAt` in the two linear posets. -/
theorem SwapAt.symm {x y : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂) :
    SwapAt x y L₂ L₁ := by
  unfold SwapAt at h ⊢
  rw [Set.inter_comm, Set.union_comm]
  exact h

/-- Symmetry of `SwapAt` in the swapped pair `(x, y)`. -/
theorem SwapAt.swap_xy {x y : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂) :
    SwapAt y x L₁ L₂ := by
  unfold SwapAt at h ⊢
  rw [Set.pair_comm]
  exact h

/-- Swapped elements are distinct (`x ≠ y`). -/
theorem SwapAt.ne_elem {x y : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂) : x ≠ y := by
  intro heq
  subst heq
  have hmem : (x, x) ∈ L₁.toPoset.orderSet ∩ L₂.toPoset.orderSet := ⟨L₁.le_refl x, L₂.le_refl x⟩
  rw [h] at hmem
  exact hmem.2 (Set.mem_insert (x, x) _)

/-- Swapped linear posets are distinct (`L₁ ≠ L₂`). -/
theorem SwapAt.ne {x y : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂) : L₁ ≠ L₂ := by
  intro heq
  subst heq
  rcases L₁.le_total x y with hxy | hyx
  · have hmem : (x, y) ∈ L₁.toPoset.orderSet ∩ L₁.toPoset.orderSet := ⟨hxy, hxy⟩
    rw [h] at hmem
    exact hmem.2 (Set.mem_insert (x, y) _)
  · have hmem : (y, x) ∈ L₁.toPoset.orderSet ∩ L₁.toPoset.orderSet := ⟨hyx, hyx⟩
    rw [h] at hmem
    exact hmem.2 (Set.mem_insert_of_mem _ (Set.mem_singleton (y, x)))

/-- Outside `{(x, y), (y, x)}`, `L₁` and `L₂` have identical order relations. -/
theorem SwapAt.le_iff_of_ne {x y a b : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂)
    (h1 : (a, b) ≠ (x, y)) (h2 : (a, b) ≠ (y, x)) : L₁.le a b ↔ L₂.le a b := by
  have hnotin : (a, b) ∉ ({(x, y), (y, x)} : Set (Ω × Ω)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h1, h2⟩
  constructor
  · intro hab
    have hmem : (a, b) ∈ (L₁.toPoset.orderSet ∪ L₂.toPoset.orderSet) \ {(x, y), (y, x)} :=
      ⟨Or.inl hab, hnotin⟩
    rw [← h] at hmem
    exact hmem.2
  · intro hab
    have hmem : (a, b) ∈ (L₁.toPoset.orderSet ∪ L₂.toPoset.orderSet) \ {(x, y), (y, x)} :=
      ⟨Or.inr hab, hnotin⟩
    rw [← h] at hmem
    exact hmem.1

/-- Outside `{(x, y), (y, x)}`, `L₁` and `L₂` have identical strict orders. -/
theorem SwapAt.lt_iff_of_ne {x y a b : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂)
    (h1 : (a, b) ≠ (x, y)) (h2 : (a, b) ≠ (y, x)) : L₁.lt a b ↔ L₂.lt a b := by
  simp only [Poset.lt_iff, h.le_iff_of_ne h1 h2]

/-- `L₁` and `L₂` cannot both satisfy `x ≤ y` when `SwapAt x y L₁ L₂`. -/
theorem SwapAt.not_le_and_le {x y : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂) :
    ¬ (L₁.le x y ∧ L₂.le x y) := by
  intro hboth
  have hmem : (x, y) ∈ L₁.toPoset.orderSet ∩ L₂.toPoset.orderSet := hboth
  rw [h] at hmem
  exact hmem.2 (Set.mem_insert (x, y) _)

/-- If `SwapAt x y L₁ L₂` and `x <_{L₁} y`, then `y <_{L₂} x`. -/
theorem SwapAt.lt_swap_of_lt {x y : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂)
    (hxy : L₁.lt x y) : L₂.lt y x := by
  rw [L₂.lt_iff_not_ge]
  intro hle
  exact h.not_le_and_le ⟨hxy.le, hle⟩

/-- If `SwapAt x y L₁ L₂` and `x <_{L₁} y`, then `x ≺_{L₁} y` and `y ≺_{L₂} x`. -/
theorem SwapAt.covered_of_lt {x y : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂)
    (hxy : L₁.lt x y) : L₁.covered x y ∧ L₂.covered y x := by
  have hyx : L₂.lt y x := h.lt_swap_of_lt hxy
  have hcov1 : L₁.covered x y := Poset.covered.mk hxy fun z hxz hzy ↦ by
    have hzx : z ≠ x := Ne.symm hxz.ne
    have hzy_ne : z ≠ y := hzy.ne
    have hxz2 : L₂.lt x z := (h.lt_iff_of_ne (by simp [hzy_ne]) (by simp [h.ne_elem])).mp hxz
    have hzy2 : L₂.lt z y := (h.lt_iff_of_ne (by simp [hzx]) (by simp [h.ne_elem.symm])).mp hzy
    exact L₂.lt_asymm hyx (L₂.lt_trans hxz2 hzy2)
  have hcov2 : L₂.covered y x := Poset.covered.mk hyx fun z hyz hzx ↦ by
    have hzy_ne : z ≠ y := Ne.symm hyz.ne
    have hzx_ne : z ≠ x := hzx.ne
    have hyz1 : L₁.lt y z :=
      (h.lt_iff_of_ne (by simp [h.ne_elem.symm]) (by simp [hzx_ne])).mpr hyz
    have hzx1 : L₁.lt z x :=
      (h.lt_iff_of_ne (by simp [h.ne_elem]) (by simp [hzy_ne])).mpr hzx
    exact L₁.lt_asymm hxy (L₁.lt_trans hyz1 hzx1)
  exact ⟨hcov1, hcov2⟩

/-- Any `SwapAt x y L₁ L₂` witness can be oriented so that `x ≺_{L₁} y` and `y ≺_{L₂} x`. -/
theorem SwapAt.covered_or_covered {x y : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂) :
    (L₁.covered x y ∧ L₂.covered y x) ∨ (L₁.covered y x ∧ L₂.covered x y) := by
  rcases L₁.lt_or_eq_or_gt x y with hxy | rfl | hyx
  · exact Or.inl (h.covered_of_lt hxy)
  · exact (h.ne_elem rfl).elim
  · exact Or.inr (h.swap_xy.covered_of_lt hyx)

/-- `SwapAdj` is symmetric. -/
theorem SwapAdj.symm {L₁ L₂ : LinearPoset Ω} (h : SwapAdj L₁ L₂) : SwapAdj L₂ L₁ :=
  let ⟨x, y, hxy⟩ := h
  ⟨x, y, hxy.symm⟩

/-- `SwapAdj` is irreflexive. -/
theorem SwapAdj.irrefl (L : LinearPoset Ω) : ¬ SwapAdj L L := by
  rintro ⟨x, y, h⟩
  exact h.ne rfl

/-- Adjacent linear posets in the swap relation are distinct. -/
theorem SwapAdj.ne {L₁ L₂ : LinearPoset Ω} (h : SwapAdj L₁ L₂) : L₁ ≠ L₂ :=
  let ⟨_, _, hxy⟩ := h
  hxy.ne

/-- Every `SwapAdj L₁ L₂` has an oriented pair `(x, y)` with `x ≺_{L₁} y`, `y ≺_{L₂} x`, and
`SwapAt x y L₁ L₂`. -/
theorem SwapAdj.exists_covered {L₁ L₂ : LinearPoset Ω} (h : SwapAdj L₁ L₂) :
    ∃ x y : Ω, SwapAt x y L₁ L₂ ∧ L₁.covered x y ∧ L₂.covered y x := by
  rcases h with ⟨x, y, hxy⟩
  rcases hxy.covered_or_covered with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨x, y, hxy, h1, h2⟩
  · exact ⟨y, x, hxy.swap_xy, h1, h2⟩

/-- The swapping function `L[x, y]` (Appendix A, `main.tex:480`): pulling back `L` along the
transposition `Equiv.swap x y`. When `x ≺_L y`, this is the unique linear poset `L'` satisfying
`L ↔_{x,y} L'`. -/
noncomputable def swapFn (L : LinearPoset Ω) (x y : Ω) : LinearPoset Ω := by
  classical
  exact L.comap (Equiv.swap x y).injective

/-- Order relation of `swapFn L x y` in terms of `Equiv.swap x y`. -/
theorem swapFn_le_iff (L : LinearPoset Ω) (x y a b : Ω) [DecidableEq Ω] :
    (swapFn L x y).le a b ↔ L.le (Equiv.swap x y a) (Equiv.swap x y b) := by
  classical
  simp only [swapFn, LinearPoset.comap_le, Equiv.swap_apply_def]
  split_ifs <;> rfl

/-- Applying `swapFn` twice on the same pair recovers `L`. -/
theorem swapFn_swapFn (L : LinearPoset Ω) (x y : Ω) : swapFn (swapFn L x y) x y = L := by
  classical
  apply LinearPoset.ext
  funext a b
  simp only [swapFn_le_iff, Equiv.swap_apply_self]

/-- `swapFn` is symmetric in `x` and `y`. -/
theorem swapFn_comm (L : LinearPoset Ω) (x y : Ω) : swapFn L x y = swapFn L y x := by
  classical
  apply LinearPoset.ext
  funext a b
  simp only [swapFn_le_iff, Equiv.swap_comm]

/-- When `x ≺_L y`, `swapFn L x y` agrees with `L` on every pair outside `{(x, y), (y, x)}`. -/
theorem swapFn_le_iff_of_ne {L : LinearPoset Ω} {x y a b : Ω} (hcov : L.covered x y)
    (h1 : (a, b) ≠ (x, y)) (h2 : (a, b) ≠ (y, x)) : (swapFn L x y).le a b ↔ L.le a b := by
  classical
  rw [swapFn_le_iff]
  have hbetween : ∀ z, z ≠ x → z ≠ y → (L.le x z ↔ L.le y z) ∧ (L.le z x ↔ L.le z y) := by
    intro z hzx hzy
    constructor
    · refine ⟨fun hxz ↦ ?_, fun hyz ↦ L.le_trans hcov.lt.le hyz⟩
      by_contra hnyz
      have hzy' : L.lt z y := L.not_le_iff_lt.mp hnyz
      exact hcov.not_between (Poset.lt.mk hxz hzx.symm) hzy'
    · refine ⟨fun hzx' ↦ L.le_trans hzx' hcov.lt.le, fun hzy' ↦ ?_⟩
      by_contra hnzx
      have hxz' : L.lt x z := L.not_le_iff_lt.mp hnzx
      exact hcov.not_between hxz' (Poset.lt.mk hzy' hzy)
  by_cases hax : a = x
  · rcases hax with rfl
    have hby : b ≠ y := fun hb ↦ h1 (by simp [hb])
    by_cases hbx : b = a
    · rcases hbx with rfl
      simp only [Equiv.swap_apply_left, L.le_refl]
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbx hby]
      exact (hbetween b hbx hby).1.symm
  · by_cases hay : a = y
    · rcases hay with rfl
      have hbx : b ≠ x := fun hb ↦ h2 (by simp [hb])
      by_cases hby : b = a
      · rcases hby with rfl
        simp only [Equiv.swap_apply_right, L.le_refl]
      · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbx hby]
        exact (hbetween b hbx hby).1
    · rw [Equiv.swap_apply_of_ne_of_ne hax hay]
      by_cases hbx : b = x
      · rcases hbx with rfl
        rw [Equiv.swap_apply_left]
        exact (hbetween a hax hay).2.symm
      · by_cases hby : b = y
        · rcases hby with rfl
          rw [Equiv.swap_apply_right]
          exact (hbetween a hax hay).2
        · rw [Equiv.swap_apply_of_ne_of_ne hbx hby]

/-- When `x ≺_L y`, `L` and `swapFn L x y` are related by `SwapAt x y`. -/
theorem swapAt_swapFn {L : LinearPoset Ω} {x y : Ω} (hcov : L.covered x y) :
    SwapAt x y L (swapFn L x y) := by
  classical
  ext ⟨a, b⟩
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union, Poset.mem_orderSet_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  by_cases h1 : (a, b) = (x, y)
  · cases h1
    have hnot : ¬ (swapFn L x y).le x y := by
      rw [swapFn_le_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact (L.lt_iff_le_not_ge.mp hcov.lt).2
    simp only [hnot, and_false, not_true_eq_false, false_and, and_false]
  · by_cases h2 : (a, b) = (y, x)
    · cases h2
      have hnot : ¬ L.le y x := (L.lt_iff_le_not_ge.mp hcov.lt).2
      simp only [hnot, false_and, not_true_eq_false, and_false]
    · have hiff := swapFn_le_iff_of_ne hcov h1 h2
      simp only [hiff, h1, h2, not_false_eq_true, and_self, and_true, or_self]

/-- When `x ≺_L y`, `swapFn L x y` satisfies `y ≺_{L[x,y]} x`. -/
theorem swapFn_covered {L : LinearPoset Ω} {x y : Ω} (hcov : L.covered x y) :
    (swapFn L x y).covered y x :=
  ((swapAt_swapFn hcov).covered_of_lt hcov.lt).2

/-- When `x ≺_L y`, `L` and `swapFn L x y` are adjacent in the swap relation. -/
theorem swapAdj_swapFn {L : LinearPoset Ω} {x y : Ω} (hcov : L.covered x y) :
    SwapAdj L (swapFn L x y) :=
  ⟨x, y, swapAt_swapFn hcov⟩

/-- Uniqueness of the swapped linear poset: if `SwapAt x y L₁ L₂`, then `L₂ = swapFn L₁ x y`. -/
theorem eq_swapFn_of_swapAt {x y : Ω} {L₁ L₂ : LinearPoset Ω} (h : SwapAt x y L₁ L₂) :
    L₂ = swapFn L₁ x y := by
  rcases h.covered_or_covered with ⟨hcov, _⟩ | ⟨hcov, _⟩
  · have hswap := swapAt_swapFn hcov
    apply LinearPoset.ext
    funext a b
    apply propext
    by_cases h1 : (a, b) = (x, y)
    · cases h1
      have hL2 : ¬ L₂.le x y := fun hle ↦ h.not_le_and_le ⟨hcov.lt.le, hle⟩
      have hS : ¬ (swapFn L₁ x y).le x y := fun hle ↦ hswap.not_le_and_le ⟨hcov.lt.le, hle⟩
      exact iff_of_false hL2 hS
    · by_cases h2 : (a, b) = (y, x)
      · cases h2
        have hL2 : L₂.le y x := (h.lt_swap_of_lt hcov.lt).le
        have hS : (swapFn L₁ x y).le y x := (hswap.lt_swap_of_lt hcov.lt).le
        exact iff_of_true hL2 hS
      · rw [← h.le_iff_of_ne h1 h2, ← hswap.le_iff_of_ne h1 h2]
  · rw [swapFn_comm]
    have hswap := swapAt_swapFn hcov
    have h' := h.swap_xy
    apply LinearPoset.ext
    funext a b
    apply propext
    by_cases h1 : (a, b) = (y, x)
    · cases h1
      have hL2 : ¬ L₂.le y x := fun hle ↦ h'.not_le_and_le ⟨hcov.lt.le, hle⟩
      have hS : ¬ (swapFn L₁ y x).le y x := fun hle ↦ hswap.not_le_and_le ⟨hcov.lt.le, hle⟩
      exact iff_of_false hL2 hS
    · by_cases h2 : (a, b) = (x, y)
      · cases h2
        have hL2 : L₂.le x y := (h'.lt_swap_of_lt hcov.lt).le
        have hS : (swapFn L₁ y x).le x y := (hswap.lt_swap_of_lt hcov.lt).le
        exact iff_of_true hL2 hS
      · rw [← h'.le_iff_of_ne h1 h2, ← hswap.le_iff_of_ne h1 h2]

end SwapRelation

/-! ### Swap Graph and Moat Construction -/

section SwapGraphAndMoat

variable {Ω : Type u}

/-- The full swap graph on all linear posets over `Ω` (permutohedron graph). -/
def fullSwapGraph (Ω : Type u) : SimpleGraph (LinearPoset Ω) where
  Adj := SwapAdj
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun L h ↦ SwapAdj.irrefl L h⟩

@[simp]
theorem fullSwapGraph_adj (L₁ L₂ : LinearPoset Ω) :
    (fullSwapGraph Ω).Adj L₁ L₂ ↔ SwapAdj L₁ L₂ :=
  Iff.rfl

/-- The swap graph `G(Υ) = (Υ, ↔)` of a set of linear posets `Υ` (Section 3.2.2, `main.tex:343`),
defined as the induced subgraph of `fullSwapGraph Ω` on `Υ`. -/
def swapGraph (Υ : Set (LinearPoset Ω)) : SimpleGraph Υ :=
  (fullSwapGraph Ω).induce Υ

@[simp]
theorem swapGraph_adj {Υ : Set (LinearPoset Ω)} (u v : Υ) :
    (swapGraph Υ).Adj u v ↔ SwapAdj u.1 v.1 :=
  Iff.rfl

/-- The moat `moat(υ)` around a connected component `υ ∈ comp(Υ)` of `G(Υ)` (Section 3.2.2,
`main.tex:362`): `{ L ∉ υ | ∃ L' ∈ υ, L' ↔ L }`. -/
def moatComp (Υ : Set (LinearPoset Ω)) (c : (swapGraph Υ).ConnectedComponent) :
    Set (LinearPoset Ω) :=
  { L | (∀ hL : L ∈ Υ, (swapGraph Υ).connectedComponentMk ⟨L, hL⟩ ≠ c) ∧
    ∃ L' : Υ, (swapGraph Υ).connectedComponentMk L' = c ∧ SwapAdj L'.1 L }

/-- The moat `moat(Υ) = ⋃_{υ ∈ comp(Υ)} moat(υ)` of `Υ` (Section 3.2.2, `main.tex:362`). -/
def moat (Υ : Set (LinearPoset Ω)) : Set (LinearPoset Ω) :=
  ⋃ c : (swapGraph Υ).ConnectedComponent, moatComp Υ c

/-- Characterization of `moat(Υ)`: `L ∈ moat(Υ)` iff `L ∉ Υ` and `L` is swap-adjacent to some
element of `Υ`. -/
theorem mem_moat_iff (Υ : Set (LinearPoset Ω)) (L : LinearPoset Ω) :
    L ∈ moat Υ ↔ L ∉ Υ ∧ ∃ L' ∈ Υ, SwapAdj L' L := by
  constructor
  · intro hL
    rw [moat, Set.mem_iUnion] at hL
    rcases hL with ⟨c, hnotc, ⟨L', hcL', hadj⟩⟩
    refine ⟨fun hmem ↦ ?_, L'.1, L'.2, hadj⟩
    have hreach : (swapGraph Υ).Reachable L' ⟨L, hmem⟩ :=
      SimpleGraph.Adj.reachable hadj
    have hcomp : (swapGraph Υ).connectedComponentMk ⟨L, hmem⟩ = c := by
      rw [← hcL']
      exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
    exact hnotc hmem hcomp
  · rintro ⟨hnot, L', hL', hadj⟩
    rw [moat, Set.mem_iUnion]
    refine ⟨(swapGraph Υ).connectedComponentMk ⟨L', hL'⟩, fun hmem ↦ (hnot hmem).elim,
      ⟨L', hL'⟩, rfl, hadj⟩

/-- `moat(Υ) ⊆ Υᶜ` (used in Proposition 1, `main.tex:396`). -/
theorem moat_subset_compl (Υ : Set (LinearPoset Ω)) : moat Υ ⊆ Υᶜ :=
  fun _ hL ↦ ((mem_moat_iff Υ _).mp hL).1

end SwapGraphAndMoat

/-! ### Inversions and Swapping Sequences -/

section InversionsAndSequences

variable {Ω : Type u}

/-- The directed inversion set `{(x, y) | x <_L y ∧ y <_{L'} x}` between two linear posets
`L, L'` on a finite universe `Ω` (Appendix A, `main.tex:484, 501`). -/
noncomputable def dirInversions [Fintype Ω] (L L' : LinearPoset Ω) : Finset (Ω × Ω) := by
  classical
  exact Finset.univ.filter (fun p : Ω × Ω ↦ L.lt p.1 p.2 ∧ L'.lt p.2 p.1)

/-- Membership in `dirInversions L L'`. -/
theorem mem_dirInversions_iff [Fintype Ω] (L L' : LinearPoset Ω) (p : Ω × Ω) :
    p ∈ dirInversions L L' ↔ L.lt p.1 p.2 ∧ L'.lt p.2 p.1 := by
  classical
  simp only [dirInversions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The unordered inversion set `{{x, y} | (x <_L y ∧ y <_{L'} x) ∨ (y <_L x ∧ x <_{L'} y)}`
between `L` and `L'`. -/
noncomputable def unordInversions [Fintype Ω] (L L' : LinearPoset Ω) : Finset (Sym2 Ω) := by
  classical
  exact Finset.univ.filter (fun e : Sym2 Ω ↦
    Sym2.lift ⟨fun x y ↦ (L.lt x y ∧ L'.lt y x) ∨ (L.lt y x ∧ L'.lt x y),
      fun _ _ ↦ propext or_comm⟩ e)

/-- Membership of `s(x, y)` in `unordInversions L L'`. -/
theorem mem_unordInversions_iff [Fintype Ω] (L L' : LinearPoset Ω) (x y : Ω) :
    s(x, y) ∈ unordInversions L L' ↔ (L.lt x y ∧ L'.lt y x) ∨ (L.lt y x ∧ L'.lt x y) := by
  classical
  simp only [unordInversions, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk]

/-- The inversion number `inv(L, L')` (Kendall tau / bubble-sort distance) between two linear
posets `L, L'` (Appendix A, `main.tex:484`). -/
noncomputable def invCount [Fintype Ω] (L L' : LinearPoset Ω) : ℕ :=
  (dirInversions L L').card

/-- The directed inversion set has cardinality `inv(L, L')`. -/
theorem card_dirInversions_eq_invCount [Fintype Ω] (L L' : LinearPoset Ω) :
    (dirInversions L L').card = invCount L L' := by
  rfl

/-- The inversion number of a linear poset with itself is `0`. -/
@[simp]
theorem invCount_self [Fintype Ω] (L : LinearPoset Ω) : invCount L L = 0 := by
  rw [invCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_dirInversions_iff] at hp
  exact L.lt_asymm hp.1 hp.2

/-- `inv(L, L') = 0` iff `L = L'`. -/
theorem invCount_eq_zero_iff [Fintype Ω] (L L' : LinearPoset Ω) :
    invCount L L' = 0 ↔ L = L' := by
  constructor
  · intro h
    rw [invCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h
    apply LinearPoset.ext_lt
    intro x y
    constructor
    · intro hxy
      by_contra hnot
      rcases L'.lt_or_eq_or_gt x y with h1 | rfl | h2
      · exact hnot h1
      · exact L.lt_irrefl x hxy
      · exact h (x, y) ((mem_dirInversions_iff L L' (x, y)).mpr ⟨hxy, h2⟩)
    · intro hxy
      by_contra hnot
      rcases L.lt_or_eq_or_gt x y with h1 | rfl | h2
      · exact hnot h1
      · exact L'.lt_irrefl x hxy
      · exact h (y, x) ((mem_dirInversions_iff L L' (y, x)).mpr ⟨h2, hxy⟩)
  · rintro rfl
    exact invCount_self L

/-- Symmetry of the inversion number: `inv(L, L') = inv(L', L)`. -/
theorem invCount_comm [Fintype Ω] (L L' : LinearPoset Ω) : invCount L L' = invCount L' L := by
  unfold invCount
  refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
  · intro p hp
    rw [mem_dirInversions_iff] at hp ⊢
    exact ⟨hp.2, hp.1⟩
  · intro _ _ _ _ h
    exact Prod.swap_injective h
  · intro p hp
    refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
    rw [mem_dirInversions_iff] at hp ⊢
    exact ⟨hp.2, hp.1⟩

/-- The unordered and directed inversion sets have the same cardinality `inv(L, L')`. -/
theorem card_unordInversions_eq_invCount [Fintype Ω] (L L' : LinearPoset Ω) :
    (unordInversions L L').card = invCount L L' := by
  unfold invCount
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_dirInversions_iff] at hp
    rw [mem_unordInversions_iff]
    exact Or.inl hp
  · intro p hp q hq heq
    rw [mem_dirInversions_iff] at hp hq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      exact L.lt_asymm hp.1 (h1 ▸ h2 ▸ hq.1)
  · intro e he
    refine Sym2.ind (fun x y hxy ↦ ?_) e he
    rw [mem_unordInversions_iff] at hxy
    rcases hxy with h | h
    · exact ⟨(x, y), (mem_dirInversions_iff L L' _).mpr h, rfl⟩
    · exact ⟨(y, x), (mem_dirInversions_iff L L' _).mpr h, Sym2.eq_swap⟩

/-- Swapping an inverted adjacent pair decreases `inv(·, L')` by `1` (`main.tex:484`). -/
theorem invCount_swap_dec [Fintype Ω] {x y : Ω} {L₁ L₂ L' : LinearPoset Ω}
    (hswap : SwapAt x y L₁ L₂) (hxy₁ : L₁.lt x y) (hyx' : L'.lt y x) :
    invCount L₂ L' + 1 = invCount L₁ L' := by
  classical
  have hyx₂ : L₂.lt y x := hswap.lt_swap_of_lt hxy₁
  have hnotin : (x, y) ∉ dirInversions L₂ L' := by
    rw [mem_dirInversions_iff]
    intro h
    exact L₂.lt_asymm hyx₂ h.1
  have heq : dirInversions L₁ L' = insert (x, y) (dirInversions L₂ L') := by
    ext ⟨a, b⟩
    simp only [Finset.mem_insert, mem_dirInversions_iff]
    by_cases h1 : (a, b) = (x, y)
    · cases h1
      simp only [true_or, iff_true]
      exact ⟨hxy₁, hyx'⟩
    · by_cases h2 : (a, b) = (y, x)
      · cases h2
        have hL1 : ¬ L₁.lt y x := L₁.lt_asymm hxy₁
        have hL' : ¬ L'.lt x y := L'.lt_asymm hyx'
        refine iff_of_false (fun h ↦ hL1 h.1) ?_
        rintro (heq | ⟨_, h'⟩)
        · exact h1 heq
        · exact hL' h'
      · simp only [h1, false_or, hswap.lt_iff_of_ne h1 h2]
  rw [invCount, invCount, heq, Finset.card_insert_of_notMem hnotin]

/-- Swapping a concordant adjacent pair increases `inv(·, L')` by `1` (`main.tex:484`). -/
theorem invCount_swap_inc [Fintype Ω] {x y : Ω} {L₁ L₂ L' : LinearPoset Ω}
    (hswap : SwapAt x y L₁ L₂) (hxy₁ : L₁.lt x y) (hxy' : L'.lt x y) :
    invCount L₂ L' = invCount L₁ L' + 1 := by
  have hyx₂ : L₂.lt y x := hswap.lt_swap_of_lt hxy₁
  exact (invCount_swap_dec hswap.symm.swap_xy hyx₂ hxy').symm

/-- Every swap step changes `inv(·, L')` by exactly `±1` (`main.tex:484`, Ruskey 1992). -/
theorem invCount_swapAdj_cases [Fintype Ω] {L₁ L₂ L' : LinearPoset Ω} (hadj : SwapAdj L₁ L₂) :
    invCount L₂ L' + 1 = invCount L₁ L' ∨ invCount L₂ L' = invCount L₁ L' + 1 := by
  obtain ⟨x, y, hswap, hcov₁, _⟩ := hadj.exists_covered
  rcases L'.lt_or_eq_or_gt x y with hxy' | heq | hyx'
  · exact Or.inr (invCount_swap_inc hswap hcov₁.lt hxy')
  · exact (hcov₁.lt.ne heq).elim
  · exact Or.inl (invCount_swap_dec hswap hcov₁.lt hyx')

/-- Any walk in `fullSwapGraph Ω` from `L` to `L'` has length at least `inv(L, L')`. -/
theorem invCount_le_walk_length [Fintype Ω] {L L' : LinearPoset Ω}
    (w : (fullSwapGraph Ω).Walk L L') : invCount L L' ≤ w.length := by
  induction w with
  | nil => simp only [invCount_self, SimpleGraph.Walk.length_nil, le_refl]
  | @cons u v target hadj w' ih =>
    simp only [SimpleGraph.Walk.length_cons]
    rcases invCount_swapAdj_cases (L' := target) hadj with hdec | hinc
    · omega
    · omega

/-- A *swapping sequence* from `L` to `L'` (Appendix A, `main.tex:482`): a nonempty list
`π = [L₀, L₁, ..., Lₙ]` with `L₀ = L`, `Lₙ = L'`, and consecutive entries related by `SwapAdj`. -/
def IsSwapSeq (L L' : LinearPoset Ω) (π : List (LinearPoset Ω)) : Prop :=
  π.head? = some L ∧ π.getLast? = some L' ∧ π.IsChain SwapAdj

/-- Characterization of `IsSwapSeq L L' π`. -/
theorem isSwapSeq_iff (L L' : LinearPoset Ω) (π : List (LinearPoset Ω)) :
    IsSwapSeq L L' π ↔ π.head? = some L ∧ π.getLast? = some L' ∧ π.IsChain SwapAdj :=
  Iff.rfl

/-- A *minimal swapping sequence* from `L` to `L'` (Appendix A, `main.tex:484`): a swapping
sequence of step-length `inv(L, L')` (i.e. `π.length = inv(L, L') + 1`). -/
def IsMinSwapSeq [Fintype Ω] (L L' : LinearPoset Ω) (π : List (LinearPoset Ω)) : Prop :=
  IsSwapSeq L L' π ∧ π.length = invCount L L' + 1

/-- Characterization of `IsMinSwapSeq L L' π`. -/
theorem isMinSwapSeq_iff [Fintype Ω] (L L' : LinearPoset Ω) (π : List (LinearPoset Ω)) :
    IsMinSwapSeq L L' π ↔ IsSwapSeq L L' π ∧ π.length = invCount L L' + 1 :=
  Iff.rfl

/-- Any swapping sequence has length at least `inv(L, L') + 1`. -/
theorem invCount_add_one_le_length_of_isSwapSeq [Fintype Ω] {L L' : LinearPoset Ω}
    {π : List (LinearPoset Ω)} (hπ : IsSwapSeq L L' π) : invCount L L' + 1 ≤ π.length := by
  rcases hπ with ⟨hhead, hlast, hchain⟩
  induction π generalizing L with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp only [invCount_self, List.length_singleton, zero_add, le_refl]
    | cons b t' =>
      have hadj : SwapAdj a b := List.IsChain.rel hchain
      have htail : List.IsChain SwapAdj (b :: t') := List.IsChain.tail hchain
      have hlast' : (b :: t').getLast? = some L' := by
        simpa only [List.getLast?_cons_cons] using hlast
      have hih := ih rfl hlast' htail
      rcases invCount_swapAdj_cases (L' := L') hadj with hdec | hinc
      · simp only [List.length_cons] at hih ⊢
        omega
      · simp only [List.length_cons] at hih ⊢
        omega

/-- Along any swapping sequence whose length equals `inv(L, L') + 1`, the inversion number to `L'`
strictly decreases by `1` at every step (`main.tex:484`). -/
theorem isMinSwapSeq_iff_invCount_dec [Fintype Ω] {L L' : LinearPoset Ω}
    {π : List (LinearPoset Ω)} :
    IsMinSwapSeq L L' π ↔
      IsSwapSeq L L' π ∧
        ∀ (i : ℕ) (hi : i + 1 < π.length),
          invCount (π[i + 1]'hi) L' + 1 = invCount (π[i]'(Nat.lt_of_succ_lt hi)) L' := by
  constructor
  · rintro ⟨hseq, hlen⟩
    refine ⟨hseq, ?_⟩
    rcases hseq with ⟨hhead, hlast, hchain⟩
    induction π generalizing L with
    | nil => simp at hhead
    | cons a t ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases t with
      | nil =>
        intro i hi
        simp at hi
      | cons b t' =>
        have hadj : SwapAdj a b := List.IsChain.rel hchain
        have htail : List.IsChain SwapAdj (b :: t') := List.IsChain.tail hchain
        have hlast' : (b :: t').getLast? = some L' := by
          simpa only [List.getLast?_cons_cons] using hlast
        have hlb := invCount_add_one_le_length_of_isSwapSeq ⟨rfl, hlast', htail⟩
        have hdec : invCount b L' + 1 = invCount a L' := by
          rcases invCount_swapAdj_cases (L' := L') hadj with h | h
          · exact h
          · simp only [List.length_cons] at hlen hlb
            omega
        have hlen' : (b :: t').length = invCount b L' + 1 := by
          simp only [List.length_cons] at hlen ⊢
          omega
        intro i hi
        cases i with
        | zero => exact hdec
        | succ j =>
          have hj : j + 1 < (b :: t').length := by
            simp only [List.length_cons] at hi ⊢
            omega
          exact ih hlen' rfl hlast' htail j hj
  · rintro ⟨hseq, hdec⟩
    refine ⟨hseq, ?_⟩
    rcases hseq with ⟨hhead, hlast, hchain⟩
    induction π generalizing L with
    | nil => simp at hhead
    | cons a t ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        simp only [invCount_self, List.length_singleton, zero_add]
      | cons b t' =>
        have htail : List.IsChain SwapAdj (b :: t') := List.IsChain.tail hchain
        have hlast' : (b :: t').getLast? = some L' := by
          simpa only [List.getLast?_cons_cons] using hlast
        have hstep0 : invCount b L' + 1 = invCount a L' :=
          hdec 0 (by simp only [List.length_cons]; omega)
        have hih := ih (fun j hj ↦ hdec (j + 1) (by
          simp only [List.length_cons] at hj ⊢; omega)) rfl hlast' htail
        simp only [List.length_cons] at hih ⊢
        omega

/-- Every walk in `fullSwapGraph Ω` yields a swapping sequence via its support list. -/
theorem isSwapSeq_support {L L' : LinearPoset Ω} (w : (fullSwapGraph Ω).Walk L L') :
    IsSwapSeq L L' w.support := by
  induction w with
  | nil =>
    refine ⟨rfl, rfl, List.isChain_singleton _⟩
  | cons hadj w' ih =>
    rcases ih with ⟨hhead, hlast, hchain⟩
    refine ⟨rfl, ?_, ?_⟩
    · cases hsup : w'.support with
      | nil =>
        rw [hsup] at hhead
        simp at hhead
      | cons b t =>
        rw [SimpleGraph.Walk.support_cons, hsup]
        rw [hsup] at hlast
        simpa only [List.getLast?_cons_cons] using hlast
    · cases hsup : w'.support with
      | nil =>
        rw [hsup] at hhead
        simp at hhead
      | cons b t =>
        rw [hsup] at hhead hchain
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rw [SimpleGraph.Walk.support_cons, hsup]
        exact List.IsChain.cons_cons hadj hchain

/-- Every swapping sequence `π` from `L` to `L'` comes from a walk `w` in `fullSwapGraph Ω` with
`w.support = π` and `w.length + 1 = π.length`. -/
theorem exists_walk_of_isSwapSeq {L L' : LinearPoset Ω} {π : List (LinearPoset Ω)}
    (hπ : IsSwapSeq L L' π) :
    ∃ w : (fullSwapGraph Ω).Walk L L', w.support = π ∧ w.length + 1 = π.length := by
  rcases hπ with ⟨hhead, hlast, hchain⟩
  induction π generalizing L with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
    | cons b t' =>
      have hadj : (fullSwapGraph Ω).Adj a b := List.IsChain.rel hchain
      have htail : List.IsChain SwapAdj (b :: t') := List.IsChain.tail hchain
      have hlast' : (b :: t').getLast? = some L' := by
        simpa only [List.getLast?_cons_cons] using hlast
      obtain ⟨w', hw'sup, hw'len⟩ := ih rfl hlast' htail
      refine ⟨SimpleGraph.Walk.cons hadj w', ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons, hw'sup]
      · simp only [SimpleGraph.Walk.length_cons, List.length_cons] at hw'len ⊢
        omega

end InversionsAndSequences

/-! ### Appendix A: Lemmas 1–6 -/

section AppendixLemmas

variable {Ω : Type u}

/-- **Appendix Lemma 1** (`main.tex:488-490`): For a poset `P` and a linear extension `L` of `P`
on a finite universe `Ω`, if `P` has at least one incomparable pair (`∥_P ≠ ∅`), then there exist
`x, y ∈ Ω` such that `x ∥_P y` and `x ≺_L y`. -/
theorem exists_incomp_covered_of_nonempty [Finite Ω] {P : Poset Ω} {L : LinearPoset Ω}
    (hPL : LinearExt P L) (hne : ∃ a b : Ω, P.incomp a b) :
    ∃ x y : Ω, P.incomp x y ∧ L.covered x y := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  -- Open `L`-interval between `a` and `b`.
  let between (a b : Ω) : Finset Ω := Finset.univ.filter (fun z ↦ L.lt a z ∧ L.lt z b)
  let Q (n : ℕ) : Prop := ∃ a b : Ω, P.incomp a b ∧ L.lt a b ∧ (between a b).card = n
  have hex : ∃ n, Q n := by
    rcases hne with ⟨a, b, hab⟩
    rcases L.lt_or_eq_or_gt a b with hlt | heq | hgt
    · exact ⟨(between a b).card, a, b, hab, hlt, rfl⟩
    · exact (P.incomp_ne hab heq).elim
    · exact ⟨(between b a).card, b, a, P.incomp_symm hab, hgt, rfl⟩
  let m := Nat.find hex
  obtain ⟨x, y, hxy_inc, hxy_lt, hcard⟩ := Nat.find_spec hex
  refine ⟨x, y, hxy_inc, Poset.covered.mk hxy_lt fun z hxz hzy ↦ ?_⟩
  have hz_mem : z ∈ between x y := by
    simp only [between, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hxz, hzy⟩
  have hnot_zx : ¬ P.le z x := fun h ↦ L.lt_asymm hxz (Poset.lt.mk (hPL.le h) hxz.ne.symm)
  have hnot_yz : ¬ P.le y z := fun h ↦ L.lt_asymm hzy (Poset.lt.mk (hPL.le h) hzy.ne.symm)
  by_cases hPxz : P.le x z
  · have hnot_Pzy : ¬ P.le z y := fun h ↦ hxy_inc.not_le (P.le_trans hPxz h)
    have hsub : between z y ⊂ between x y := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨z, hz_mem, ?_⟩
        simp only [between, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h ↦ L.lt_irrefl z h.1
      · intro w hw
        simp only [between, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨L.lt_trans hxz hw.1, hw.2⟩
    have hlt_card : (between z y).card < Nat.find hex := by
      rw [← hcard]
      exact Finset.card_lt_card hsub
    exact Nat.find_min hex hlt_card ⟨z, y, Poset.incomp.mk hnot_Pzy hnot_yz, hzy, rfl⟩
  · have hsub : between x z ⊂ between x y := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨z, hz_mem, ?_⟩
        simp only [between, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h ↦ L.lt_irrefl z h.2
      · intro w hw
        simp only [between, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨hw.1, L.lt_trans hw.2 hzy⟩
    have hlt_card : (between x z).card < Nat.find hex := by
      rw [← hcard]
      exact Finset.card_lt_card hsub
    exact Nat.find_min hex hlt_card ⟨x, z, Poset.incomp.mk hPxz hnot_zx, hxz, rfl⟩

/-- Swapping an adjacent `P`-incomparable pair preserves `LinearExt P`. -/
theorem linearExt_swapFn {P : Poset Ω} {L : LinearPoset Ω} {x y : Ω}
    (hPL : LinearExt P L) (hinc : P.incomp x y) (hcov : L.covered x y) :
    LinearExt P (swapFn L x y) := by
  refine LinearExt.mk fun a b hab ↦ ?_
  by_cases h1 : (a, b) = (x, y)
  · cases h1
    exact (hinc.not_le hab).elim
  · by_cases h2 : (a, b) = (y, x)
    · cases h2
      exact (hinc.not_ge hab).elim
    · exact (swapFn_le_iff_of_ne hcov h1 h2).mpr (hPL.le hab)

/-- **Appendix Lemma 2** (`main.tex:492-494`, citing Heath–Nema 2013): If `P ⊑ L`, `x ∥_P y`, and
`x ≺_L y`, then there exists `L'` (namely `swapFn L x y`) such that `P ⊑ L'` and `y ≺_{L'} x`. -/
theorem exists_linearExt_covered_swap {P : Poset Ω} {L : LinearPoset Ω} {x y : Ω}
    (hPL : LinearExt P L) (hinc : P.incomp x y) (hcov : L.covered x y) :
    ∃ L' : LinearPoset Ω, LinearExt P L' ∧ L'.covered y x :=
  ⟨swapFn L x y, linearExt_swapFn hPL hinc hcov, swapFn_covered hcov⟩

/-- The intersection poset of two linear posets `L` and `L'`. -/
def interTwo (L L' : LinearPoset Ω) : Poset Ω where
  le x y := L.le x y ∧ L'.le x y
  le_refl x := ⟨L.le_refl x, L'.le_refl x⟩
  le_trans _ _ _ h1 h2 := ⟨L.le_trans h1.1 h2.1, L'.le_trans h1.2 h2.2⟩
  le_antisymm _ _ h1 h2 := L.le_antisymm h1.1 h2.1

/-- Characterization of the order relation of `interTwo L L'`. -/
theorem interTwo_le_iff (L L' : LinearPoset Ω) (x y : Ω) :
    (interTwo L L').le x y ↔ L.le x y ∧ L'.le x y :=
  Iff.rfl

/-- **Appendix Lemma 4 (directed form)** (`main.tex:500-502`): the directed inversion set of `L`
and `L'` equals the relative complement `≤_L \ (≤_L ∩ ≤_{L'})`. -/
theorem dirInversions_eq_diff_inter [Fintype Ω] (L L' : LinearPoset Ω) :
    (dirInversions L L' : Set (Ω × Ω)) =
      L.toPoset.orderSet \ (L.toPoset.orderSet ∩ L'.toPoset.orderSet) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_coe, mem_dirInversions_iff, Set.mem_sdiff, Set.mem_inter_iff,
    Poset.mem_orderSet_iff]
  constructor
  · rintro ⟨hxy, hyx'⟩
    exact ⟨hxy.le, fun h ↦ (L'.lt_iff_le_not_ge.mp hyx').2 h.2⟩
  · rintro ⟨hxy, hnot⟩
    have hnle' : ¬ L'.le x y := fun h ↦ hnot ⟨hxy, h⟩
    have hyx' : L'.lt y x := L'.not_le_iff_lt.mp hnle'
    exact ⟨Poset.lt.mk hxy hyx'.ne.symm, hyx'⟩

/-- **Appendix Lemma 4 (unordered form)** (`main.tex:500-502`): the unordered inversion set of `L`
and `L'` equals the incomparability set of their intersection poset `interTwo L L'`. -/
theorem unordInversions_eq_incomp_inter [Fintype Ω] (L L' : LinearPoset Ω) (x y : Ω) :
    s(x, y) ∈ unordInversions L L' ↔ (interTwo L L').incomp x y := by
  rw [mem_unordInversions_iff, Poset.incomp_iff]
  simp only [interTwo_le_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun h ↦ (L'.lt_iff_le_not_ge.mp h2).2 h.2,
        fun h ↦ (L.lt_iff_le_not_ge.mp h1).2 h.1⟩
    · exact ⟨fun h ↦ (L.lt_iff_le_not_ge.mp h1).2 h.1,
        fun h ↦ (L'.lt_iff_le_not_ge.mp h2).2 h.2⟩
  · rintro ⟨hnot1, hnot2⟩
    rcases L.lt_or_eq_or_gt x y with hlt | rfl | hgt
    · refine Or.inl ⟨hlt, ?_⟩
      rw [L'.lt_iff_not_ge]
      exact fun hle' ↦ hnot1 ⟨hlt.le, hle'⟩
    · exact (hnot1 ⟨L.le_refl x, L'.le_refl x⟩).elim
    · refine Or.inr ⟨hgt, ?_⟩
      rw [L'.lt_iff_not_ge]
      exact fun hle' ↦ hnot2 ⟨hgt.le, hle'⟩

/-- **Appendix Lemma 3 (sharp repair, directed relative complement)** (`main.tex:496-498`):
for `P ⊑ L, L'`, the relative complement `≤_L \ (≤_L ∩ ≤_{L'})` is contained in `∥_P` and has
cardinality `inv(L, L')`. -/
theorem appendix_lemma3_repaired_dir [Fintype Ω] {P : Poset Ω} {L L' : LinearPoset Ω}
    (hPL : LinearExt P L) (hPL' : LinearExt P L') :
    (L.toPoset.orderSet \ (L.toPoset.orderSet ∩ L'.toPoset.orderSet)) ⊆
      { p : Ω × Ω | P.incomp p.1 p.2 } ∧
    (dirInversions L L').card = invCount L L' := by
  refine ⟨fun ⟨x, y⟩ hxy ↦ ?_, rfl⟩
  rw [← dirInversions_eq_diff_inter] at hxy
  rw [Finset.mem_coe, mem_dirInversions_iff] at hxy
  refine Poset.incomp.mk (fun hP ↦ ?_) (fun hP ↦ ?_)
  · exact (L'.lt_iff_le_not_ge.mp hxy.2).2 (hPL'.le hP)
  · exact (L.lt_iff_le_not_ge.mp hxy.1).2 (hPL.le hP)

/-- **Appendix Lemma 3 (sharp repair, intersection incomparability)** (`main.tex:496-498`):
for `P ⊑ L, L'`, every incomparable pair of `L ∩ L'` is incomparable in `P`, and the number of
unordered incomparable pairs of `L ∩ L'` equals `inv(L, L')`. -/
theorem appendix_lemma3_repaired_incomp [Fintype Ω] {P : Poset Ω} {L L' : LinearPoset Ω}
    (hPL : LinearExt P L) (hPL' : LinearExt P L') :
    (∀ x y : Ω, (interTwo L L').incomp x y → P.incomp x y) ∧
    (unordInversions L L').card = invCount L L' := by
  refine ⟨fun x y h ↦ ?_, card_unordInversions_eq_invCount L L'⟩
  refine Poset.incomp.mk (fun hP ↦ h.not_le ⟨hPL.le hP, hPL'.le hP⟩)
    (fun hP ↦ h.not_ge ⟨hPL.le hP, hPL'.le hP⟩)

/-- The full ordered-pair complement `(Ω × Ω) \ (≤_L ∩ ≤_{L'})` as a `Finset`. -/
noncomputable def complInterLe [Fintype Ω] (L L' : LinearPoset Ω) : Finset (Ω × Ω) := by
  classical
  exact Finset.univ.filter (fun p : Ω × Ω ↦ ¬ (L.le p.1 p.2 ∧ L'.le p.1 p.2))

/-- Membership in `complInterLe L L'`. -/
theorem mem_complInterLe_iff [Fintype Ω] (L L' : LinearPoset Ω) (p : Ω × Ω) :
    p ∈ complInterLe L L' ↔ ¬ (L.le p.1 p.2 ∧ L'.le p.1 p.2) := by
  classical
  simp only [complInterLe, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact cardinality of the full ordered-pair complement `(Ω × Ω) \ (≤_L ∩ ≤_{L'})`:
it equals `C(|Ω|, 2) + inv(L, L')`, explaining why the literal identity
`|(Ω × Ω) \ (≤_L ∩ ≤_{L'})| = inv(L, L')` fails whenever `|Ω| ≥ 2`. -/
theorem card_complInterLe [Fintype Ω] (L L' : LinearPoset Ω) :
    (complInterLe L L').card = (Fintype.card Ω).choose 2 + invCount L L' := by
  classical
  let A : Finset (Ω × Ω) := Finset.univ.filter (fun p : Ω × Ω ↦ L.lt p.2 p.1)
  let B : Finset (Ω × Ω) := dirInversions L L'
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hpA
    rw [mem_dirInversions_iff] at hpB
    exact L.lt_asymm hpA hpB.1
  have hunion : complInterLe L L' = A ∪ B := by
    ext ⟨x, y⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_complInterLe_iff, mem_dirInversions_iff]
    constructor
    · intro hnot
      by_cases hxy : L.le x y
      · right
        have hn' : ¬ L'.le x y := fun h ↦ hnot ⟨hxy, h⟩
        have hyx' : L'.lt y x := L'.not_le_iff_lt.mp hn'
        exact ⟨Poset.lt.mk hxy hyx'.ne.symm, hyx'⟩
      · left
        exact L.not_le_iff_lt.mp hxy
    · rintro (hyx | ⟨_, hyx'⟩)
      · exact fun h ↦ (L.lt_iff_le_not_ge.mp hyx).2 h.1
      · exact fun h ↦ (L'.lt_iff_le_not_ge.mp hyx').2 h.2
  have hA : A.card = (Fintype.card Ω).choose 2 := by
    let S : Finset (Finset Ω) := (Finset.univ : Finset Ω).powersetCard 2
    have hScard : S.card = (Fintype.card Ω).choose 2 := by
      simp only [S, Finset.card_powersetCard, Finset.card_univ]
    rw [← hScard]
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact Finset.card_pair hp.ne.symm
    · intro p hp q hq heq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hp1 : p.1 ∈ ({q.1, q.2} : Finset Ω) := heq ▸ Finset.mem_insert_self p.1 {p.2}
      have hp2 : p.2 ∈ ({q.1, q.2} : Finset Ω) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact (hp.ne (h2.trans h1.symm)).elim
      · exact Prod.ext h1 h2
      · exfalso
        exact L.lt_asymm hp (h1 ▸ h2 ▸ hq)
      · exact (hp.ne (h2.trans h1.symm)).elim
    · intro s hs
      simp only [S, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      rw [Finset.card_eq_two] at hs
      rcases hs with ⟨a, b, hab, rfl⟩
      rcases L.lt_or_eq_or_gt a b with hlt | rfl | hgt
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      · exact (hab rfl).elim
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hgt
  rw [hunion, Finset.card_union_of_disjoint hdisj, hA]
  rfl

/-- Concrete counterexample to both literal conjuncts of Appendix Lemma 3 (`main.tex:496-498`)
under all standing and local hypotheses (`Ω = Fin 4`, `P` from Example 1, `L = 0123`,
`L' = 0213`):
1. `≤_L ∩ ≤_{L'} ⊆ ∥_P` fails (even restricted to strict pairs `x ≠ y`, since `0 <_P 1` lies in
   `≤_L ∩ ≤_{L'}` yet `0` and `1` are comparable in `P`);
2. `|(Ω × Ω) \ (≤_L ∩ ≤_{L'})| = 7 ≠ 1 = inv(L, L')`. -/
theorem counterexample_appendix_lemma3_literal :
    ∃ (P : Poset (Fin 4)) (L L' : LinearPoset (Fin 4)),
      L ≠ L' ∧ LinearExt P L ∧ LinearExt P L' ∧
      ¬ (∀ x y : Fin 4, x ≠ y → L.le x y → L'.le x y → P.incomp x y) ∧
      (complInterLe L L').card ≠ invCount L L' := by
  let L : LinearPoset (Fin 4) := LinearPoset.ofLinearOrder inferInstance
  let L' : LinearPoset (Fin 4) := swapFn L (1 : Fin 4) (2 : Fin 4)
  let P : Poset (Fin 4) := interTwo L L'
  have hcov : L.covered (1 : Fin 4) (2 : Fin 4) := by
    refine Poset.covered.mk
      (Poset.lt.mk ((LinearPoset.ofLinearOrder_le inferInstance 1 2).mpr (by decide)) (by decide))
      fun z h1z hz2 ↦ ?_
    have h1le : (1 : Fin 4) ≤ z := (LinearPoset.ofLinearOrder_le inferInstance 1 z).mp h1z.le
    have h2le : z ≤ (2 : Fin 4) := (LinearPoset.ofLinearOrder_le inferInstance z 2).mp hz2.le
    have h1 : (1 : Fin 4) < z := lt_of_le_of_ne h1le h1z.ne
    have h2 : z < (2 : Fin 4) := lt_of_le_of_ne h2le hz2.ne
    omega
  have hswap : SwapAt (1 : Fin 4) (2 : Fin 4) L L' := swapAt_swapFn hcov
  refine ⟨P, L, L', hswap.ne, LinearExt.mk fun _ _ h ↦ h.1, LinearExt.mk fun _ _ h ↦ h.2, ?_, ?_⟩
  · intro hinc
    have h01L : L.le (0 : Fin 4) (1 : Fin 4) :=
      (LinearPoset.ofLinearOrder_le inferInstance 0 1).mpr (by decide)
    have h01L' : L'.le (0 : Fin 4) (1 : Fin 4) :=
      (swapFn_le_iff_of_ne hcov (by decide) (by decide)).mpr h01L
    have hP01 : P.le (0 : Fin 4) (1 : Fin 4) := ⟨h01L, h01L'⟩
    exact (hinc 0 1 (by decide) h01L h01L').not_le hP01
  · rw [card_complInterLe L L']
    have hchoose : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
    rw [hchoose]
    omega

/-- Strong induction step proving that there exists a walk of length `inv(L, L')` inside
`swapGraph (lang P)` from `L` to `L'` whenever `P ⊑ L, L'`. -/
theorem exists_walk_swapGraph_lang_length_eq_invCount [Fintype Ω] {P : Poset Ω}
    {L L' : LinearPoset Ω} (hL : L ∈ lang P) (hL' : L' ∈ lang P) :
    ∃ w : (swapGraph (lang P)).Walk ⟨L, hL⟩ ⟨L', hL'⟩, w.length = invCount L L' := by
  suffices h : ∀ n (L : LinearPoset Ω) (hL : L ∈ lang P), invCount L L' = n →
      ∃ w : (swapGraph (lang P)).Walk ⟨L, hL⟩ ⟨L', hL'⟩, w.length = n by
    exact h (invCount L L') L hL rfl
  intro n
  induction n with
  | zero =>
    intro L hL hinv
    have heq : L = L' := (invCount_eq_zero_iff L L').mp hinv
    subst heq
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro L hL hinv
    let Q : Poset Ω := interTwo L L'
    have hQL : LinearExt Q L := LinearExt.mk fun _ _ h ↦ h.1
    have hQinc : ∃ a b : Ω, Q.incomp a b := by
      have hpos : 0 < (dirInversions L L').card := by
        rw [← invCount, hinv]
        omega
      obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
      rw [mem_dirInversions_iff] at hab
      refine ⟨a, b, ?_⟩
      exact (unordInversions_eq_incomp_inter L L' a b).mp
        ((mem_unordInversions_iff L L' a b).mpr (Or.inl hab))
    obtain ⟨x, y, hxyQ, hcov⟩ := exists_incomp_covered_of_nonempty hQL hQinc
    have hPL : LinearExt P L := (mem_lang_iff P L).mp hL
    have hPL' : LinearExt P L' := (mem_lang_iff P L').mp hL'
    have hxyP : P.incomp x y := (appendix_lemma3_repaired_incomp hPL hPL').1 x y hxyQ
    have hyx' : L'.lt y x := by
      rw [L'.lt_iff_not_ge]
      intro hle'
      exact hxyQ.not_le ⟨hcov.lt.le, hle'⟩
    let L₁ : LinearPoset Ω := swapFn L x y
    have hL₁ : L₁ ∈ lang P := (mem_lang_iff P L₁).mpr (linearExt_swapFn hPL hxyP hcov)
    have hswap : SwapAt x y L L₁ := swapAt_swapFn hcov
    have hinv₁ : invCount L₁ L' = k := by
      have hdec := invCount_swap_dec hswap hcov.lt hyx'
      omega
    obtain ⟨w', hw'⟩ := ih L₁ hL₁ hinv₁
    have hadj : (swapGraph (lang P)).Adj ⟨L, hL⟩ ⟨L₁, hL₁⟩ := ⟨x, y, hswap⟩
    exact ⟨SimpleGraph.Walk.cons hadj w', by simp only [SimpleGraph.Walk.length_cons, hw']⟩

/-- **Appendix Lemma 5** (`main.tex:504-506`, citing Ruskey 1992): For `P ⊑ L, L'` on a finite
universe `Ω`, the graph distance between `L` and `L'` in `G(L(P))` equals `inv(L, L')` (the length
of a minimal swapping sequence from `L` to `L'`). -/
theorem swapGraph_lang_dist_eq_invCount [Fintype Ω] {P : Poset Ω}
    {L L' : LinearPoset Ω} (hL : L ∈ lang P) (hL' : L' ∈ lang P) :
    (swapGraph (lang P)).dist ⟨L, hL⟩ ⟨L', hL'⟩ = invCount L L' := by
  obtain ⟨w, hwlen⟩ := exists_walk_swapGraph_lang_length_eq_invCount hL hL'
  have hle : (swapGraph (lang P)).dist ⟨L, hL⟩ ⟨L', hL'⟩ ≤ invCount L L' := by
    rw [← hwlen]
    exact SimpleGraph.dist_le w
  have hreach : (swapGraph (lang P)).Reachable ⟨L, hL⟩ ⟨L', hL'⟩ := ⟨w⟩
  obtain ⟨wmin, hwmin⟩ := hreach.exists_walk_length_eq_dist
  let f : swapGraph (lang P) →g fullSwapGraph Ω :=
    ⟨Subtype.val, fun h ↦ h⟩
  have hge : invCount L L' ≤ (swapGraph (lang P)).dist ⟨L, hL⟩ ⟨L', hL'⟩ := by
    rw [← hwmin, ← SimpleGraph.Walk.length_map f wmin]
    exact invCount_le_walk_length (wmin.map f)
  exact le_antisymm hle hge

/-- Existence of a minimal swapping sequence between any two linear posets on a finite universe. -/
theorem exists_isMinSwapSeq [Fintype Ω] (L L' : LinearPoset Ω) :
    ∃ π : List (LinearPoset Ω), IsMinSwapSeq L L' π := by
  let Q : Poset Ω := interTwo L L'
  have hL : L ∈ lang Q := (mem_lang_iff Q L).mpr (LinearExt.mk fun _ _ h ↦ h.1)
  have hL' : L' ∈ lang Q := (mem_lang_iff Q L').mpr (LinearExt.mk fun _ _ h ↦ h.2)
  obtain ⟨w, hwlen⟩ := exists_walk_swapGraph_lang_length_eq_invCount hL hL'
  let f : swapGraph (lang Q) →g fullSwapGraph Ω := ⟨Subtype.val, fun h ↦ h⟩
  let w' : (fullSwapGraph Ω).Walk L L' := w.map f
  refine ⟨w'.support, isSwapSeq_support w', ?_⟩
  rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_map, hwlen]

/-- Characterization of minimal swapping sequences by minimum length among all swapping sequences
(`main.tex:484`). -/
theorem isMinSwapSeq_iff_min_length [Fintype Ω] {L L' : LinearPoset Ω}
    {π : List (LinearPoset Ω)} :
    IsMinSwapSeq L L' π ↔
      IsSwapSeq L L' π ∧ ∀ π', IsSwapSeq L L' π' → π.length ≤ π'.length := by
  constructor
  · rintro ⟨hseq, hlen⟩
    refine ⟨hseq, fun π' hseq' ↦ ?_⟩
    rw [hlen]
    exact invCount_add_one_le_length_of_isSwapSeq hseq'
  · rintro ⟨hseq, hmin⟩
    obtain ⟨π₀, hseq₀, hlen₀⟩ := exists_isMinSwapSeq L L'
    have h1 : invCount L L' + 1 ≤ π.length := invCount_add_one_le_length_of_isSwapSeq hseq
    have h2 : π.length ≤ invCount L L' + 1 := hlen₀ ▸ hmin π₀ hseq₀
    exact ⟨hseq, le_antisymm h2 h1⟩

/-- **Appendix Lemma 6** (`main.tex:508-510`): If `P ⊑ L, L'` and `π` is any minimal swapping
sequence from `L` to `L'`, then every linear poset `L'' ∈ π` satisfies `P ⊑ L''`. -/
theorem linearExt_of_mem_minSwapSeq [Fintype Ω] {P : Poset Ω} {L L' : LinearPoset Ω}
    (hPL : LinearExt P L) (hPL' : LinearExt P L') {π : List (LinearPoset Ω)}
    (hπ : IsMinSwapSeq L L' π) : ∀ L'' ∈ π, LinearExt P L'' := by
  rw [isMinSwapSeq_iff_invCount_dec] at hπ
  rcases hπ with ⟨⟨hhead, hlast, hchain⟩, hdec⟩
  induction π generalizing L with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    intro L'' hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hPL
    · cases t with
      | nil => simp at hmem'
      | cons b t' =>
        have hadj : SwapAdj a b := List.IsChain.rel hchain
        have htail : List.IsChain SwapAdj (b :: t') := List.IsChain.tail hchain
        have hlast' : (b :: t').getLast? = some L' := by
          simpa only [List.getLast?_cons_cons] using hlast
        have hstep0 : invCount b L' + 1 = invCount a L' :=
          hdec 0 (by simp only [List.length_cons]; omega)
        have hPb : LinearExt P b := by
          obtain ⟨x, y, hswap, hcov, _⟩ := hadj.exists_covered
          have hyx' : L'.lt y x := by
            rcases L'.lt_or_eq_or_gt x y with hxy' | heq | hyx'
            · have hinc := invCount_swap_inc hswap hcov.lt hxy'
              omega
            · exact (hcov.lt.ne heq).elim
            · exact hyx'
          have hincP : P.incomp x y :=
            Poset.incomp.mk (fun hP ↦ (L'.lt_iff_le_not_ge.mp hyx').2 (hPL'.le hP))
              (fun hP ↦ (a.lt_iff_le_not_ge.mp hcov.lt).2 (hPL.le hP))
          rw [eq_swapFn_of_swapAt hswap]
          exact linearExt_swapFn hPL hincP hcov
        exact ih hPb (fun j hj ↦ hdec (j + 1) (by
          simp only [List.length_cons] at hj ⊢; omega)) rfl hlast' htail L'' hmem'

end AppendixLemmas

end Papers.arxiv_2505_04013
