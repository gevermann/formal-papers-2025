module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Bartłomiej Pawlik,
   Andrzej Ruciński, "Shuffle squares and ordered nest-free graphs", arXiv:2503.22043,
   https://arxiv.org/abs/2503.22043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22043.Words

/-!
# Canonical Twins: Swapping, Rewiring, Shifting, and Concrete Examples

This module formalizes Section 1.4 (`\label{cantwins}`) and concrete small examples of
`Shuffle_Squares_final.tex` under standard Lean axioms, proving
monotone normalization, $(g, h)$-rewiring, left-shifting, the run-support interval
characterization of canonical twins, existence of canonical twins preserving cardinality and
subword, and concrete deletion-distance computations.

## Main declarations

- `IsMonotoneTwins`, `swapToMonotoneLeft`, `swapToMonotoneRight`,
  `isMonotoneTwins_swapToMonotone`, `exists_isMonotoneTwins_of_isTwins`: monotone twins and
  normalization by pairwise swapping out-of-order matched indices.
- `CanRewire`, `rewireTwins`, `CanRewire.rewireTwins_spec`, `lt_in_runSupport_of_not_canRewire`:
  $(g, h)$-rewiring on monotone twins and strict potential decrease.
- `shiftTwins`, `CanShift`, `CanShift.shiftTwins_spec`, `lt_gaps_in_runSupport_of_not_canShift`:
  left-shifting of twin positions into adjacent gaps within the same run.
- `IsCanonicalTwins`, `isCanonicalTwins_iff_runSupport_intervals`,
  `exists_isCanonicalTwins_of_isTwins`, `exists_isCanonicalTwins_maxTwinLen`,
  `isShuffleSquare_iff_exists_canonicalPerfectTwins`: canonical twins, exact interval
  characterization within runs, and existence of canonical twins.
- `twelveBitWord`, `nineBitWord`, `isTwins_twelveBitWord`, `deletionDist_twelveBitWord_le_two`,
  `example_rewire_twelveBitWord`, `example_shift_and_rewire_nineBitWord`,
  `deletionDist_false_false_true_true`, `deletionDist_false_true_true_false`: concrete
  benchmark twins, deletion distances, and rewiring/shifting normalizations from Sections 1.1,
  1.2, and 1.4.

## Source correspondence

- `Shuffle_Squares_final.tex`:
  - Section 1.1: Example 1 (`twelveBitWord`, `isTwins_twelveBitWord`).
  - Section 1.2: concrete deletion distances $g(0011) = 0$ and $g(0110) = 2$.
  - Section 1.4 (`\label{cantwins}`, Example 4 `\label{oper}`, Figures 1–2): `IsMonotoneTwins`,
    `swapToMonotoneLeft`, `swapToMonotoneRight`, `CanRewire`, `rewireTwins`, `CanShift`,
    `shiftTwins`, `IsCanonicalTwins`, `isCanonicalTwins_iff_runSupport_intervals`,
    `exists_isCanonicalTwins_of_isTwins`, `example_rewire_twelveBitWord`, and
    `example_shift_and_rewire_nineBitWord`.
-/

public section

namespace Papers.arxiv_2503_22043

open Combinatorics

/-! ### Monotone twins and pairwise swapping -/

/-- Twins $(I, J)$ in $w$ are monotone if every position in $I$ strictly precedes its matched
position in $J$. -/
def IsMonotoneTwins {α : Type*} (w : List α) (I J : Finset (Fin w.length)) : Prop :=
  ∃ hJI : J.card = I.card, IsTwins w I J ∧
    ∀ k : Fin I.card, I.orderEmbOfFin rfl k < J.orderEmbOfFin hJI k

theorem isMonotoneTwins_def {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    IsMonotoneTwins w I J ↔ ∃ hJI : J.card = I.card, IsTwins w I J ∧
      ∀ k : Fin I.card, I.orderEmbOfFin rfl k < J.orderEmbOfFin hJI k := by rfl

@[simp, grind =]
theorem isMonotoneTwins_iff {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    IsMonotoneTwins w I J ↔ ∃ hJI : J.card = I.card, IsTwins w I J ∧
      ∀ k : Fin I.card, I.orderEmbOfFin rfl k < J.orderEmbOfFin hJI k := by rfl

theorem IsMonotoneTwins.isTwins {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsMonotoneTwins w I J) : IsTwins w I J :=
  let ⟨_, hIJ, _⟩ := h; hIJ

theorem IsMonotoneTwins.card_eq {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsMonotoneTwins w I J) : I.card = J.card := h.isTwins.card_eq

theorem IsMonotoneTwins.orderEmbOfFin_lt {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsMonotoneTwins w I J) (hJI : J.card = I.card) (k : Fin I.card) :
    I.orderEmbOfFin rfl k < J.orderEmbOfFin hJI k := by
  obtain ⟨_, _, hlt⟩ := h
  exact hlt k

theorem isMonotoneTwins_iff_of_isTwins {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) :
    IsMonotoneTwins w I J ↔
      ∀ k : Fin I.card, I.orderEmbOfFin rfl k < J.orderEmbOfFin h.card_eq.symm k :=
  ⟨fun hm k ↦ hm.orderEmbOfFin_lt h.card_eq.symm k, fun hlt ↦ ⟨h.card_eq.symm, h, hlt⟩⟩

/-- Empty supports always form monotone twins. -/
theorem isMonotoneTwins_empty {α : Type*} (w : List α) : IsMonotoneTwins w ∅ ∅ :=
  ⟨rfl, isTwins_empty w, fun k ↦ Fin.elim0 k⟩

private theorem getElem_orderEmbOfFin_eq_of_isTwins {α : Type*} {w : List α}
    {I J : Finset (Fin w.length)} (h : IsTwins w I J) (hJI : J.card = I.card) (k : Fin I.card) :
    w[(I.orderEmbOfFin rfl k).1] = w[(J.orderEmbOfFin hJI k).1] := by
  have hkI : k.1 < (subword w I).length := by simp
  have hkJ : k.1 < (subword w J).length := by simp [hJI]
  have hsub : (subword w I)[k.1]'hkI = (subword w J)[k.1]'hkJ := by simp [h.subword_eq]
  rw [getElem_subword, getElem_subword] at hsub
  have heqJ := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := J) (h := rfl) (h' := hJI)
    (i := ⟨k.1, by simpa using hkJ⟩) (j := k)).mpr rfl
  simpa [heqJ] using hsub

private theorem subword_image_of_strictMono {α : Type*} (w : List α) {t : ℕ}
    {f : Fin t → Fin w.length} (hf : StrictMono f) :
    subword w (Finset.univ.image f) = List.ofFn (fun k : Fin t ↦ w[(f k).1]) := by
  let I := Finset.univ.image f
  change subword w I = List.ofFn (fun k : Fin t ↦ w[(f k).1])
  have hcard : I.card = t := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hord : f = I.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)) hf
  refine List.ext_getElem (by simp [hcard]) fun k hk₁ hk₂ ↦ ?_
  have hk_t : k < t := by simpa using hk₂
  have heq := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := I) (h := rfl) (h' := hcard)
    (i := ⟨k, by simpa using hk₁⟩) (j := ⟨k, hk_t⟩)).mpr rfl
  simp [heq, ← hord]

private theorem isMonotoneTwins_image_of_strictMono {α : Type*} (w : List α) {t : ℕ}
    {f g : Fin t → Fin w.length} (hf : StrictMono f) (hg : StrictMono g)
    (hlt : ∀ k : Fin t, f k < g k)
    (hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g))
    (hw : ∀ k : Fin t, w[(f k).1] = w[(g k).1]) :
    IsMonotoneTwins w (Finset.univ.image f) (Finset.univ.image g) := by
  let I' := Finset.univ.image f
  let J' := Finset.univ.image g
  have hI : I'.card = t := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hJ : J'.card = t := by
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin]
  have hf_ord : f = I'.orderEmbOfFin hI :=
    Finset.orderEmbOfFin_unique hI (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)) hf
  have hg_ord : g = J'.orderEmbOfFin hJ :=
    Finset.orderEmbOfFin_unique hJ (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)) hg
  have hdisj' : IsTwins w (Finset.univ.image f) (Finset.univ.image g) := by
    rw [isTwins_iff]
    refine ⟨hdisj, ?_⟩
    rw [subword_image_of_strictMono w hf, subword_image_of_strictMono w hg]
    exact congrArg List.ofFn (funext hw)
  have hord_lt : ∀ k : Fin I'.card,
      I'.orderEmbOfFin rfl k < J'.orderEmbOfFin (hJ.trans hI.symm) k := fun k ↦ by
    have hk_t : k.1 < t := hI ▸ k.2
    have heqI := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := I') (h := rfl) (h' := hI)
      (i := k) (j := ⟨k.1, hk_t⟩)).mpr rfl
    have heqJ := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := J') (h := hJ.trans hI.symm)
      (h' := hJ) (i := k) (j := ⟨k.1, hk_t⟩)).mpr rfl
    rw [heqI, heqJ, ← hf_ord, ← hg_ord]
    exact hlt ⟨k.1, hk_t⟩
  exact ⟨hJ.trans hI.symm, hdisj', hord_lt⟩

/-- Left twin support produced by pairwise swapping out-of-order matched indices of $(I, J)$. -/
def swapToMonotoneLeft {n : ℕ} (I J : Finset (Fin n)) : Finset (Fin n) :=
  if h : J.card = I.card then
    Finset.univ.image (fun k : Fin I.card ↦ min (I.orderEmbOfFin rfl k) (J.orderEmbOfFin h k))
  else I

theorem swapToMonotoneLeft_def {n : ℕ} (I J : Finset (Fin n)) :
    swapToMonotoneLeft I J = if h : J.card = I.card then
      Finset.univ.image (fun k : Fin I.card ↦ min (I.orderEmbOfFin rfl k) (J.orderEmbOfFin h k))
    else I := by rfl

/-- Right twin support produced by pairwise swapping out-of-order matched indices of $(I, J)$. -/
def swapToMonotoneRight {n : ℕ} (I J : Finset (Fin n)) : Finset (Fin n) :=
  if h : J.card = I.card then
    Finset.univ.image (fun k : Fin I.card ↦ max (I.orderEmbOfFin rfl k) (J.orderEmbOfFin h k))
  else J

theorem swapToMonotoneRight_def {n : ℕ} (I J : Finset (Fin n)) :
    swapToMonotoneRight I J = if h : J.card = I.card then
      Finset.univ.image (fun k : Fin I.card ↦ max (I.orderEmbOfFin rfl k) (J.orderEmbOfFin h k))
    else J := by rfl

theorem isMonotoneTwins_swapToMonotone {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) :
    IsMonotoneTwins w (swapToMonotoneLeft I J) (swapToMonotoneRight I J) ∧
      swapToMonotoneLeft I J ∪ swapToMonotoneRight I J = I ∪ J ∧
      (swapToMonotoneLeft I J).card = I.card ∧
      subword w (swapToMonotoneLeft I J) = subword w I := by
  have hJI : J.card = I.card := h.card_eq.symm
  let f : Fin I.card → Fin w.length :=
    fun k ↦ min (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k)
  let g : Fin I.card → Fin w.length :=
    fun k ↦ max (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k)
  have hL : swapToMonotoneLeft I J = Finset.univ.image f := by
    rw [swapToMonotoneLeft_def]; split_ifs; rfl
  have hR : swapToMonotoneRight I J = Finset.univ.image g := by
    rw [swapToMonotoneRight_def]; split_ifs; rfl
  have hf : StrictMono f := fun a b hab ↦ lt_min
    ((min_le_left _ _).trans_lt ((I.orderEmbOfFin rfl).strictMono hab))
    ((min_le_right _ _).trans_lt ((J.orderEmbOfFin hJI).strictMono hab))
  have hg : StrictMono g := fun a b hab ↦ max_lt
    (((I.orderEmbOfFin rfl).strictMono hab).trans_le (le_max_left _ _))
    (((J.orderEmbOfFin hJI).strictMono hab).trans_le (le_max_right _ _))
  have hne : ∀ k : Fin I.card, I.orderEmbOfFin rfl k ≠ J.orderEmbOfFin hJI k := fun k heq ↦
    Finset.disjoint_left.mp h.disjoint (Finset.orderEmbOfFin_mem I rfl k)
      (heq ▸ Finset.orderEmbOfFin_mem J hJI k)
  have hlt : ∀ k : Fin I.card, f k < g k := fun k ↦ by
    rcases lt_or_gt_of_ne (hne k) with h1 | h2
    · simp [f, g, min_eq_left h1.le, max_eq_right h1.le, h1]
    · simp [f, g, min_eq_right h2.le, max_eq_left h2.le, h2]
  have hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    rw [Finset.disjoint_left]
    rintro x hxF hxG
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxF
    obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hxG
    rcases min_choice (I.orderEmbOfFin rfl a) (J.orderEmbOfFin hJI a) with ha | ha <;>
      rcases max_choice (I.orderEmbOfFin rfl b) (J.orderEmbOfFin hJI b) with hb | hb
    · have hab : a = b := (I.orderEmbOfFin rfl).injective (ha.symm.trans (heq.symm.trans hb))
      subst hab; exact (lt_irrefl _ (heq ▸ hlt a)).elim
    · have hxI : f a ∈ I := by
        change min (I.orderEmbOfFin rfl a) (J.orderEmbOfFin hJI a) ∈ I
        rw [ha]; exact Finset.orderEmbOfFin_mem I rfl a
      have hxJ : f a ∈ J := by
        rw [← heq]
        change max (I.orderEmbOfFin rfl b) (J.orderEmbOfFin hJI b) ∈ J
        rw [hb]; exact Finset.orderEmbOfFin_mem J hJI b
      exact Finset.disjoint_left.mp h.disjoint hxI hxJ
    · have hxI : g b ∈ I := by
        change max (I.orderEmbOfFin rfl b) (J.orderEmbOfFin hJI b) ∈ I
        rw [hb]; exact Finset.orderEmbOfFin_mem I rfl b
      have hxJ : g b ∈ J := by
        rw [heq]
        change min (I.orderEmbOfFin rfl a) (J.orderEmbOfFin hJI a) ∈ J
        rw [ha]; exact Finset.orderEmbOfFin_mem J hJI a
      exact Finset.disjoint_left.mp h.disjoint hxI hxJ
    · have hab : a = b := (J.orderEmbOfFin hJI).injective (ha.symm.trans (heq.symm.trans hb))
      subst hab; exact (lt_irrefl _ (heq ▸ hlt a)).elim
  have hwI : ∀ k : Fin I.card, w[(f k).1] = w[(I.orderEmbOfFin rfl k).1] := fun k ↦ by
    rcases min_choice (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) with hk | hk
    · simp [f, hk]
    · simp [f, hk, getElem_orderEmbOfFin_eq_of_isTwins h hJI k]
  have hwFG : ∀ k : Fin I.card, w[(f k).1] = w[(g k).1] := fun k ↦ by
    rw [hwI k]
    rcases max_choice (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) with hk | hk
    · simp [g, hk]
    · simp [g, hk, getElem_orderEmbOfFin_eq_of_isTwins h hJI k]
  rw [hL, hR]
  refine ⟨isMonotoneTwins_image_of_strictMono w hf hg hlt hdisj hwFG, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · rcases min_choice (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) with hk | hk
        · refine Or.inl ?_
          change min (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) ∈ I
          rw [hk]; exact Finset.orderEmbOfFin_mem I rfl k
        · refine Or.inr ?_
          change min (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) ∈ J
          rw [hk]; exact Finset.orderEmbOfFin_mem J hJI k
      · rcases max_choice (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) with hk | hk
        · refine Or.inl ?_
          change max (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) ∈ I
          rw [hk]; exact Finset.orderEmbOfFin_mem I rfl k
        · refine Or.inr ?_
          change max (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) ∈ J
          rw [hk]; exact Finset.orderEmbOfFin_mem J hJI k
    · rintro (hxI | hxJ)
      · have hm : x ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hxI
        obtain ⟨k, rfl⟩ := hm
        rcases le_total (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) with hk | hk
        · exact Or.inl ⟨k, min_eq_left hk⟩
        · exact Or.inr ⟨k, max_eq_left hk⟩
      · have hm : x ∈ Set.range (J.orderEmbOfFin hJI) := by
          rw [Finset.range_orderEmbOfFin]; exact hxJ
        obtain ⟨k, rfl⟩ := hm
        rcases le_total (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hJI k) with hk | hk
        · exact Or.inr ⟨k, max_eq_right hk⟩
        · exact Or.inl ⟨k, min_eq_right hk⟩
  · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  · rw [subword_image_of_strictMono w hf, subword_def]
    exact congrArg List.ofFn (funext hwI)

theorem exists_isMonotoneTwins_of_isTwins {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    (h : IsTwins w I J) :
    ∃ I' J' : Finset (Fin w.length), IsMonotoneTwins w I' J' ∧ I' ∪ J' = I ∪ J ∧
      I'.card = I.card ∧ subword w I' = subword w I :=
  ⟨swapToMonotoneLeft I J, swapToMonotoneRight I J, isMonotoneTwins_swapToMonotone h⟩

/-! ### Rewiring, shifting, and canonical twins -/

private theorem image_update_orderEmbOfFin {α : Type*} [LinearOrder α] (S : Finset α)
    {t : ℕ} (hS : S.card = t) (r : Fin t) (b : α) :
    Finset.univ.image (fun k : Fin t ↦ if k = r then b else S.orderEmbOfFin hS k) =
      insert b (S.erase (S.orderEmbOfFin hS r)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hkr : k = r
    · exact Or.inl (by simp [hkr])
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [hkr, ↓reduceIte]
        exact fun heq ↦ hkr ((S.orderEmbOfFin hS).injective heq)
      · simp only [hkr, ↓reduceIte]
        exact Finset.orderEmbOfFin_mem S hS k
  · rintro (rfl | ⟨hne, hxS⟩)
    · exact ⟨r, by simp⟩
    · have hm : x ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hxS
      obtain ⟨k, rfl⟩ := hm
      have hkr : k ≠ r := fun h ↦ hne (congrArg _ h)
      exact ⟨k, by simp [hkr]⟩

private theorem sum_insert_erase_val {n : ℕ} (S : Finset (Fin n)) {a b : Fin n}
    (ha : a ∈ S) (hb : b ∉ S) :
    (∑ x ∈ insert b (S.erase a), x.1) + a.1 = (∑ x ∈ S, x.1) + b.1 := by
  have hb' : b ∉ S.erase a := fun h ↦ hb (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hb']
  have hsum := Finset.add_sum_erase S (fun x ↦ x.1) ha
  omega

/-- Applicability of a $(g, h)$-rewiring on monotone twins $(I, J)$ in $w$. -/
def CanRewire {α : Type*} (w : List α) (I J : Finset (Fin w.length)) (g h : Fin I.card) : Prop :=
  ∃ hJI : J.card = I.card, IsMonotoneTwins w I J ∧ g < h ∧
    J.orderEmbOfFin hJI g < I.orderEmbOfFin rfl h ∧
    w[(I.orderEmbOfFin rfl h).1] = w[(J.orderEmbOfFin hJI g).1] ∧
    ∀ z : Fin w.length, J.orderEmbOfFin hJI g < z → z < I.orderEmbOfFin rfl h → z ∉ I ∪ J

theorem canRewire_def {α : Type*} (w : List α) (I J : Finset (Fin w.length)) (g h : Fin I.card) :
    CanRewire w I J g h ↔ ∃ hJI : J.card = I.card, IsMonotoneTwins w I J ∧ g < h ∧
      J.orderEmbOfFin hJI g < I.orderEmbOfFin rfl h ∧
      w[(I.orderEmbOfFin rfl h).1] = w[(J.orderEmbOfFin hJI g).1] ∧
      ∀ z : Fin w.length, J.orderEmbOfFin hJI g < z → z < I.orderEmbOfFin rfl h →
        z ∉ I ∪ J := by rfl

@[simp, grind =]
theorem canRewire_iff {α : Type*} (w : List α) (I J : Finset (Fin w.length)) (g h : Fin I.card) :
    CanRewire w I J g h ↔ ∃ hJI : J.card = I.card, IsMonotoneTwins w I J ∧ g < h ∧
      J.orderEmbOfFin hJI g < I.orderEmbOfFin rfl h ∧
      w[(I.orderEmbOfFin rfl h).1] = w[(J.orderEmbOfFin hJI g).1] ∧
      ∀ z : Fin w.length, J.orderEmbOfFin hJI g < z → z < I.orderEmbOfFin rfl h →
        z ∉ I ∪ J := by rfl

/-- Support pair produced by exchanging $i_h \in I$ and $j_g \in J$ in a rewiring step. -/
def rewireTwins {n : ℕ} (I J : Finset (Fin n)) (ih jg : Fin n) :
    Finset (Fin n) × Finset (Fin n) :=
  (insert jg (I.erase ih), insert ih (J.erase jg))

theorem rewireTwins_def {n : ℕ} (I J : Finset (Fin n)) (ih jg : Fin n) :
    rewireTwins I J ih jg = (insert jg (I.erase ih), insert ih (J.erase jg)) := by rfl

@[simp, grind =]
theorem fst_rewireTwins {n : ℕ} (I J : Finset (Fin n)) (ih jg : Fin n) :
    (rewireTwins I J ih jg).1 = insert jg (I.erase ih) := by rfl

@[simp, grind =]
theorem snd_rewireTwins {n : ℕ} (I J : Finset (Fin n)) (ih jg : Fin n) :
    (rewireTwins I J ih jg).2 = insert ih (J.erase jg) := by rfl

theorem CanRewire.rewireTwins_spec {α : Type*} {w : List α} {I J : Finset (Fin w.length)}
    {g h : Fin I.card} (hrew : CanRewire w I J g h) :
    let hJI : J.card = I.card := Exists.choose ((canRewire_iff w I J g h).mp hrew)
    let p := rewireTwins I J (I.orderEmbOfFin rfl h) (J.orderEmbOfFin hJI g)
    IsMonotoneTwins w p.1 p.2 ∧ p.1 ∪ p.2 = I ∪ J ∧ p.1.card = I.card ∧
      subword w p.1 = subword w I ∧ (∑ x ∈ p.1, x.1) < (∑ x ∈ I, x.1) ∧
      2 * (∑ x ∈ p.1, x.1) + (∑ y ∈ p.2, y.1) < 2 * (∑ x ∈ I, x.1) + (∑ y ∈ J, y.1) := by
  let hJI : J.card = I.card := Exists.choose ((canRewire_iff w I J g h).mp hrew)
  obtain ⟨hm, hgh, hjg_ih, hw_eq, hgap⟩ := Exists.choose_spec ((canRewire_iff w I J g h).mp hrew)
  let i := I.orderEmbOfFin rfl
  let j := J.orderEmbOfFin hJI
  let ih := i h
  let jg := j g
  have hihI : ih ∈ I := Finset.orderEmbOfFin_mem I rfl h
  have hjgJ : jg ∈ J := Finset.orderEmbOfFin_mem J hJI g
  have hjgI : jg ∉ I := Finset.disjoint_right.mp hm.isTwins.disjoint hjgJ
  have hihJ : ih ∉ J := Finset.disjoint_left.mp hm.isTwins.disjoint hihI
  let f' : Fin I.card → Fin w.length := fun k ↦ if k = h then jg else i k
  let g' : Fin I.card → Fin w.length := fun k ↦ if k = g then ih else j k
  have hf' : StrictMono f' := by
    intro a b hab
    by_cases hah : a = h
    · subst hah; simp only [f', ↓reduceIte, (ne_of_gt hab)]
      exact hjg_ih.trans (i.strictMono hab)
    · by_cases hbh : b = h
      · subst hbh; simp only [f', hah, ↓reduceIte]
        have ha_ih : i a < ih := i.strictMono hab
        have hne : i a ≠ jg := fun heq ↦ hjgI (heq ▸ Finset.orderEmbOfFin_mem I rfl a)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt
        · exact (hgap (i a) hgt ha_ih (Finset.mem_union_left _
            (Finset.orderEmbOfFin_mem I rfl a))).elim
      · simp only [f', hah, hbh, ↓reduceIte]; exact i.strictMono hab
  have hg' : StrictMono g' := by
    intro a b hab
    by_cases hag : a = g
    · subst hag; simp only [g', ↓reduceIte, (ne_of_gt hab)]
      have hjg_jb : jg < j b := j.strictMono hab
      have hne : ih ≠ j b := fun heq ↦ hihJ (heq ▸ Finset.orderEmbOfFin_mem J hJI b)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exact (hgap (j b) hjg_jb hgt (Finset.mem_union_right _
          (Finset.orderEmbOfFin_mem J hJI b))).elim
    · by_cases hbg : b = g
      · subst hbg; simp only [g', hag, ↓reduceIte]
        exact (j.strictMono hab).trans hjg_ih
      · simp only [g', hag, hbg, ↓reduceIte]; exact j.strictMono hab
  have hlt' : ∀ k : Fin I.card, f' k < g' k := fun k ↦ by
    by_cases hkg : k = g
    · subst hkg; simp only [f', g', (ne_of_lt hgh), ↓reduceIte]; exact i.strictMono hgh
    · by_cases hkh : k = h
      · subst hkh; simp only [f', g', (ne_of_gt hgh), ↓reduceIte]; exact j.strictMono hgh
      · simp only [f', g', hkg, hkh, ↓reduceIte]; exact hm.orderEmbOfFin_lt hJI k
  have hI'_eq : Finset.univ.image f' = insert jg (I.erase ih) :=
    image_update_orderEmbOfFin I rfl h jg
  have hJ'_eq : Finset.univ.image g' = insert ih (J.erase jg) :=
    image_update_orderEmbOfFin J hJI g ih
  have hdisj' : Disjoint (insert jg (I.erase ih)) (insert ih (J.erase jg)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_insert.mp hx1 with rfl | hx1' <;>
      rcases Finset.mem_insert.mp hx2 with heq | hx2'
    · exact hjgI (heq ▸ hihI)
    · exact (Finset.ne_of_mem_erase hx2') rfl
    · exact (Finset.ne_of_mem_erase hx1') heq
    · exact Finset.disjoint_left.mp hm.isTwins.disjoint
        (Finset.mem_of_mem_erase hx1') (Finset.mem_of_mem_erase hx2')
  have hwF : ∀ k : Fin I.card, w[(f' k).1] = w[(i k).1] := fun k ↦ by
    by_cases hkh : k = h
    · subst hkh; simp only [f', ↓reduceIte]; exact hw_eq.symm
    · simp [f', hkh]
  have hwFG : ∀ k : Fin I.card, w[(f' k).1] = w[(g' k).1] := fun k ↦ by
    rw [hwF k, getElem_orderEmbOfFin_eq_of_isTwins hm.isTwins hJI k]
    by_cases hkg : k = g
    · subst hkg; simp only [g', ↓reduceIte]; exact hw_eq.symm
    · simp [g', hkg, j]
  have hm' : IsMonotoneTwins w (insert jg (I.erase ih)) (insert ih (J.erase jg)) := by
    rw [← hI'_eq, ← hJ'_eq]
    exact isMonotoneTwins_image_of_strictMono w hf' hg' hlt' (by rwa [hI'_eq, hJ'_eq]) hwFG
  have hunion : insert jg (I.erase ih) ∪ insert ih (J.erase jg) = I ∪ J := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨_, hxI⟩) | (rfl | ⟨_, hxJ⟩))
      · exact Or.inr hjgJ
      · exact Or.inl hxI
      · exact Or.inl hihI
      · exact Or.inr hxJ
    · rintro (hxI | hxJ)
      · by_cases hxh : x = ih
        · exact Or.inr (Or.inl hxh)
        · exact Or.inl (Or.inr ⟨hxh, hxI⟩)
      · by_cases hxg : x = jg
        · exact Or.inl (Or.inl hxg)
        · exact Or.inr (Or.inr ⟨hxg, hxJ⟩)
  have hsumI := sum_insert_erase_val I hihI hjgI
  have hsumJ := sum_insert_erase_val J hjgJ hihJ
  have hjg_lt_ih_val : jg.1 < ih.1 := hjg_ih
  refine ⟨hm', hunion, ?_, ?_, ?_, ?_⟩
  · rw [fst_rewireTwins, ← hI'_eq, Finset.card_image_of_injective _ hf'.injective, Finset.card_univ,
      Fintype.card_fin]
  · rw [fst_rewireTwins, ← hI'_eq, subword_image_of_strictMono w hf', subword_def]
    exact congrArg List.ofFn (funext hwF)
  · rw [fst_rewireTwins]; change (∑ x ∈ insert jg (I.erase ih), x.1) < ∑ x ∈ I, x.1; omega
  · rw [fst_rewireTwins, snd_rewireTwins]
    change 2 * (∑ x ∈ insert jg (I.erase ih), x.1) + ∑ y ∈ insert ih (J.erase jg), y.1 <
      2 * (∑ x ∈ I, x.1) + ∑ y ∈ J, y.1
    omega

theorem lt_in_runSupport_of_not_canRewire {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J)
    (hno : ¬ ∃ g h : Fin I.card, CanRewire w I J g h) (u : Fin (runs w).length) :
    ∀ x ∈ I ∩ runSupport w u, ∀ y ∈ J ∩ runSupport w u, x < y := by
  intro x₀ hx₀ y₀ hy₀
  by_contra hnot
  obtain ⟨hx₀I, hx₀U⟩ := Finset.mem_inter.mp hx₀
  obtain ⟨hy₀J, hy₀U⟩ := Finset.mem_inter.mp hy₀
  have hyx₀ : y₀ < x₀ := lt_of_le_of_ne (le_of_not_gt hnot) fun heq ↦
    Finset.disjoint_left.mp hm.isTwins.disjoint hx₀I (heq ▸ hy₀J)
  let SJ := (J ∩ runSupport w u).filter (· < x₀)
  have hSJ : SJ.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, hyx₀⟩⟩
  let y := SJ.max' hSJ
  have hy_mem : y ∈ SJ := Finset.max'_mem SJ hSJ
  obtain ⟨hyJU, hy_lt_x₀⟩ := Finset.mem_filter.mp hy_mem
  obtain ⟨hyJ, hyU⟩ := Finset.mem_inter.mp hyJU
  let SI := (I ∩ runSupport w u).filter (y < ·)
  have hSI : SI.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hy_lt_x₀⟩⟩
  let x := SI.min' hSI
  have hx_mem : x ∈ SI := Finset.min'_mem SI hSI
  obtain ⟨hxIU, hy_lt_x⟩ := Finset.mem_filter.mp hx_mem
  obtain ⟨hxI, hxU⟩ := Finset.mem_inter.mp hxIU
  have hx_le_x₀ : x ≤ x₀ := Finset.min'_le SI x₀ (Finset.mem_filter.mpr ⟨hx₀, hy_lt_x₀⟩)
  have hJI : J.card = I.card := hm.card_eq.symm
  have hmJ : y ∈ Set.range (J.orderEmbOfFin hJI) := by rw [Finset.range_orderEmbOfFin]; exact hyJ
  have hmI : x ∈ Set.range (I.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hxI
  obtain ⟨g, hg_eq⟩ := hmJ
  obtain ⟨h, hh_eq⟩ := hmI
  have hgh : g < h := (I.orderEmbOfFin rfl).lt_iff_lt.mp <|
    (hm.orderEmbOfFin_lt hJI g).trans (by rwa [hg_eq, hh_eq])
  apply hno
  refine ⟨g, h, hJI, hm, hgh, by rwa [hg_eq, hh_eq], ?_, ?_⟩
  · have hlet : w[x.1] = w[y.1] := by
      rw [getElem_eq_runLetter_of_mem_runSupport hxU,
        getElem_eq_runLetter_of_mem_runSupport hyU]
    simpa [hh_eq, hg_eq] using hlet
  · rw [hg_eq, hh_eq]
    intro z hyz hzx hzIJ
    have hzU : z ∈ runSupport w u :=
      (isBlock_iff _).mp (isBlock_runSupport w u) hyU hxU hyz.le hzx.le
    rcases Finset.mem_union.mp hzIJ with hzI | hzJ
    · exact not_lt_of_ge (Finset.min'_le SI z (Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨hzI, hzU⟩, hyz⟩)) hzx
    · exact not_lt_of_ge (Finset.le_max' SJ z (Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨hzJ, hzU⟩, hzx.trans_le hx_le_x₀⟩)) hyz

/-- Support pair produced by shifting a twin element at $q$ left into an adjacent gap $p$. -/
def shiftTwins {n : ℕ} (I J : Finset (Fin n)) (p q : Fin n) :
    Finset (Fin n) × Finset (Fin n) :=
  (if q ∈ I then insert p (I.erase q) else I, if q ∈ J then insert p (J.erase q) else J)

theorem shiftTwins_def {n : ℕ} (I J : Finset (Fin n)) (p q : Fin n) :
    shiftTwins I J p q =
      (if q ∈ I then insert p (I.erase q) else I,
        if q ∈ J then insert p (J.erase q) else J) := by rfl

@[simp, grind =]
theorem fst_shiftTwins {n : ℕ} (I J : Finset (Fin n)) (p q : Fin n) :
    (shiftTwins I J p q).1 = if q ∈ I then insert p (I.erase q) else I := by rfl

@[simp, grind =]
theorem snd_shiftTwins {n : ℕ} (I J : Finset (Fin n)) (p q : Fin n) :
    (shiftTwins I J p q).2 = if q ∈ J then insert p (J.erase q) else J := by rfl

/-- Applicability of a left-shift of $q \in I \cup J$ into an adjacent gap $p$ in the same run. -/
def CanShift {α : Type*} [DecidableEq α] (w : List α) (I J : Finset (Fin w.length))
    (p q : Fin w.length) : Prop :=
  IsMonotoneTwins w I J ∧ q.1 = p.1 + 1 ∧ runIndexOf w p = runIndexOf w q ∧
    p ∈ twinGaps w I J ∧ q ∈ I ∪ J

theorem canShift_def {α : Type*} [DecidableEq α] (w : List α) (I J : Finset (Fin w.length))
    (p q : Fin w.length) :
    CanShift w I J p q ↔ IsMonotoneTwins w I J ∧ q.1 = p.1 + 1 ∧
      runIndexOf w p = runIndexOf w q ∧ p ∈ twinGaps w I J ∧ q ∈ I ∪ J := by rfl

@[simp, grind =]
theorem canShift_iff {α : Type*} [DecidableEq α] (w : List α) (I J : Finset (Fin w.length))
    (p q : Fin w.length) :
    CanShift w I J p q ↔ IsMonotoneTwins w I J ∧ q.1 = p.1 + 1 ∧
      runIndexOf w p = runIndexOf w q ∧ p ∈ twinGaps w I J ∧ q ∈ I ∪ J := by rfl

theorem CanShift.shiftTwins_spec {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} {p q : Fin w.length} (hsh : CanShift w I J p q) :
    let s := shiftTwins I J p q
    IsMonotoneTwins w s.1 s.2 ∧ s.1.card = I.card ∧ subword w s.1 = subword w I ∧
      2 * (∑ x ∈ s.1, x.1) + (∑ y ∈ s.2, y.1) < 2 * (∑ x ∈ I, x.1) + (∑ y ∈ J, y.1) := by
  obtain ⟨hm, hqp, hrun, hp_gap, hq_mem⟩ := hsh
  obtain ⟨hpI, hpJ⟩ := mem_twinGaps.mp hp_gap
  have hJI : J.card = I.card := hm.card_eq.symm
  have hw_pq : w[p.1] = w[q.1] := (runIndexOf_eq_iff_of_succ w hqp).mp hrun
  have hp_lt_q : p < q := by change p.1 < q.1; omega
  rcases Finset.mem_union.mp hq_mem with hqI | hqJ
  · have hqJ : q ∉ J := Finset.disjoint_left.mp hm.isTwins.disjoint hqI
    have hmI : q ∈ Set.range (I.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hqI
    obtain ⟨idx, hr_eq⟩ := hmI
    let f' : Fin I.card → Fin w.length := fun k ↦ if k = idx then p else I.orderEmbOfFin rfl k
    let g' : Fin I.card → Fin w.length := J.orderEmbOfFin hJI
    have hf' : StrictMono f' := by
      intro a b hab
      by_cases har : a = idx
      · subst har; simp only [f', ↓reduceIte, (ne_of_gt hab)]
        exact hp_lt_q.trans (hr_eq ▸ (I.orderEmbOfFin rfl).strictMono hab)
      · by_cases hbr : b = idx
        · subst hbr; simp only [f', har, ↓reduceIte]
          have ha_lt_q : I.orderEmbOfFin rfl a < q := hr_eq ▸ (I.orderEmbOfFin rfl).strictMono hab
          have hne : I.orderEmbOfFin rfl a ≠ p :=
            fun heq ↦ hpI (heq ▸ Finset.orderEmbOfFin_mem I rfl a)
          change (I.orderEmbOfFin rfl a).1 < p.1
          change (I.orderEmbOfFin rfl a).1 < q.1 at ha_lt_q
          have : (I.orderEmbOfFin rfl a).1 ≠ p.1 := fun hv ↦ hne (Fin.ext hv)
          omega
        · simp only [f', har, hbr, ↓reduceIte]; exact (I.orderEmbOfFin rfl).strictMono hab
    have hg' : StrictMono g' := (J.orderEmbOfFin hJI).strictMono
    have hlt' : ∀ k : Fin I.card, f' k < g' k := fun k ↦ by
      by_cases hkr : k = idx
      · rw [hkr]; simp only [f', g', ↓reduceIte]
        exact hp_lt_q.trans (hr_eq ▸ hm.orderEmbOfFin_lt hJI idx)
      · simp only [f', g', hkr, ↓reduceIte]; exact hm.orderEmbOfFin_lt hJI k
    have hI'_eq : Finset.univ.image f' = insert p (I.erase q) := by
      simpa [hr_eq] using image_update_orderEmbOfFin I rfl idx p
    have hJ'_eq : Finset.univ.image g' = J := Finset.image_orderEmbOfFin_univ J hJI
    have hdisj' : Disjoint (insert p (I.erase q)) J := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_insert.mp hx1 with rfl | hx1'
      · exact hpJ hx2
      · exact Finset.disjoint_left.mp hm.isTwins.disjoint (Finset.mem_of_mem_erase hx1') hx2
    have hwF : ∀ k : Fin I.card, w[(f' k).1] = w[(I.orderEmbOfFin rfl k).1] := fun k ↦ by
      by_cases hkr : k = idx
      · subst hkr; simp [f', hr_eq, hw_pq]
      · simp [f', hkr]
    have hwFG : ∀ k : Fin I.card, w[(f' k).1] = w[(g' k).1] := fun k ↦
      (hwF k).trans (getElem_orderEmbOfFin_eq_of_isTwins hm.isTwins hJI k)
    simp only [shiftTwins, hqI, hqJ, ↓reduceIte]
    have hm' : IsMonotoneTwins w (insert p (I.erase q)) J := by
      rw [← hI'_eq, ← hJ'_eq]
      exact isMonotoneTwins_image_of_strictMono w hf' hg' hlt' (by rwa [hI'_eq, hJ'_eq]) hwFG
    have hsumI := sum_insert_erase_val I hqI hpI
    refine ⟨hm', ?_, ?_, by omega⟩
    · rw [← hI'_eq, Finset.card_image_of_injective _ hf'.injective, Finset.card_univ,
        Fintype.card_fin]
    · rw [← hI'_eq, subword_image_of_strictMono w hf', subword_def]
      exact congrArg List.ofFn (funext hwF)
  · have hqI : q ∉ I := Finset.disjoint_right.mp hm.isTwins.disjoint hqJ
    have hmJ : q ∈ Set.range (J.orderEmbOfFin hJI) := by rw [Finset.range_orderEmbOfFin]; exact hqJ
    obtain ⟨idx, hr_eq⟩ := hmJ
    let f' : Fin I.card → Fin w.length := I.orderEmbOfFin rfl
    let g' : Fin I.card → Fin w.length := fun k ↦ if k = idx then p else J.orderEmbOfFin hJI k
    have hf' : StrictMono f' := (I.orderEmbOfFin rfl).strictMono
    have hg' : StrictMono g' := by
      intro a b hab
      by_cases har : a = idx
      · subst har; simp only [g', ↓reduceIte, (ne_of_gt hab)]
        exact hp_lt_q.trans (hr_eq ▸ (J.orderEmbOfFin hJI).strictMono hab)
      · by_cases hbr : b = idx
        · subst hbr; simp only [g', har, ↓reduceIte]
          have ha_lt_q : J.orderEmbOfFin hJI a < q := hr_eq ▸ (J.orderEmbOfFin hJI).strictMono hab
          have hne : J.orderEmbOfFin hJI a ≠ p :=
            fun heq ↦ hpJ (heq ▸ Finset.orderEmbOfFin_mem J hJI a)
          change (J.orderEmbOfFin hJI a).1 < p.1
          change (J.orderEmbOfFin hJI a).1 < q.1 at ha_lt_q
          have : (J.orderEmbOfFin hJI a).1 ≠ p.1 := fun hv ↦ hne (Fin.ext hv)
          omega
        · simp only [g', har, hbr, ↓reduceIte]; exact (J.orderEmbOfFin hJI).strictMono hab
    have hlt' : ∀ k : Fin I.card, f' k < g' k := fun k ↦ by
      by_cases hkr : k = idx
      · rw [hkr]; simp only [f', g', ↓reduceIte]
        have hir_lt_q : I.orderEmbOfFin rfl idx < q := hr_eq ▸ hm.orderEmbOfFin_lt hJI idx
        have hne : I.orderEmbOfFin rfl idx ≠ p :=
          fun heq ↦ hpI (heq ▸ Finset.orderEmbOfFin_mem I rfl idx)
        change (I.orderEmbOfFin rfl idx).1 < p.1
        change (I.orderEmbOfFin rfl idx).1 < q.1 at hir_lt_q
        have : (I.orderEmbOfFin rfl idx).1 ≠ p.1 := fun hv ↦ hne (Fin.ext hv)
        omega
      · simp only [f', g', hkr, ↓reduceIte]; exact hm.orderEmbOfFin_lt hJI k
    have hI'_eq : Finset.univ.image f' = I := Finset.image_orderEmbOfFin_univ I rfl
    have hJ'_eq : Finset.univ.image g' = insert p (J.erase q) := by
      simpa [hr_eq] using image_update_orderEmbOfFin J hJI idx p
    have hdisj' : Disjoint I (insert p (J.erase q)) := by
      rw [Finset.disjoint_right]
      intro x hx1 hx2
      rcases Finset.mem_insert.mp hx1 with rfl | hx1'
      · exact hpI hx2
      · exact Finset.disjoint_right.mp hm.isTwins.disjoint (Finset.mem_of_mem_erase hx1') hx2
    have hwFG : ∀ k : Fin I.card, w[(f' k).1] = w[(g' k).1] := fun k ↦ by
      rw [getElem_orderEmbOfFin_eq_of_isTwins hm.isTwins hJI k]
      by_cases hkr : k = idx
      · rw [hkr]; simp [g', hr_eq, hw_pq]
      · simp [g', hkr]
    simp only [shiftTwins, hqI, hqJ, ↓reduceIte]
    have hm' : IsMonotoneTwins w I (insert p (J.erase q)) := by
      rw [← hI'_eq, ← hJ'_eq]
      exact isMonotoneTwins_image_of_strictMono w hf' hg' hlt' (by rwa [hI'_eq, hJ'_eq]) hwFG
    have hsumJ := sum_insert_erase_val J hqJ hpJ
    refine ⟨hm', trivial, trivial, by omega⟩

theorem lt_gaps_in_runSupport_of_not_canShift {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (hm : IsMonotoneTwins w I J)
    (hno : ¬ ∃ p q : Fin w.length, CanShift w I J p q) (u : Fin (runs w).length) :
    ∀ x ∈ (I ∪ J) ∩ runSupport w u, ∀ z ∈ runSupport w u \ (I ∪ J), x < z := by
  intro x₀ hx₀ z hz
  by_contra hnot
  obtain ⟨hzU, hzIJ⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hx₀IJ, hx₀U⟩ := Finset.mem_inter.mp hx₀
  have hzx₀ : z < x₀ := lt_of_le_of_ne (le_of_not_gt hnot) fun heq ↦ hzIJ (heq ▸ hx₀IJ)
  let S := ((I ∪ J) ∩ runSupport w u).filter (z < ·)
  have hS : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hzx₀⟩⟩
  let q := S.min' hS
  have hq_mem : q ∈ S := Finset.min'_mem S hS
  obtain ⟨hqIJU, hzq⟩ := Finset.mem_filter.mp hq_mem
  obtain ⟨hqIJ, hqU⟩ := Finset.mem_inter.mp hqIJU
  have hzq_val : z.1 < q.1 := hzq
  let p : Fin w.length := ⟨q.1 - 1, by omega⟩
  have hpU : p ∈ runSupport w u :=
    (isBlock_iff _).mp (isBlock_runSupport w u) hzU hqU (by change z.1 ≤ q.1 - 1; omega)
      (by change q.1 - 1 ≤ q.1; omega)
  have hpIJ : p ∉ I ∪ J := fun hp_in ↦ by
    have hzp : z < p := lt_of_le_of_ne (by change z.1 ≤ q.1 - 1; omega)
      (fun heq ↦ hzIJ (heq ▸ hp_in))
    have hq_le_p : q ≤ p := Finset.min'_le S p
      (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hp_in, hpU⟩, hzp⟩)
    change q.1 ≤ q.1 - 1 at hq_le_p; omega
  apply hno
  refine ⟨p, q, hm, by dsimp [p]; omega, ?_, ?_, hqIJ⟩
  · rw [mem_runSupport_iff_runIndexOf_eq.mp hpU, mem_runSupport_iff_runIndexOf_eq.mp hqU]
  · rw [mem_twinGaps]
    exact ⟨fun h ↦ hpIJ (Finset.mem_union_left _ h), fun h ↦ hpIJ (Finset.mem_union_right _ h)⟩

/-- Monotone twins $(I, J)$ in $w$ are canonical if within every run of $w$, all positions of $I$
precede all positions of $J$, and all positions of $I \cup J$ precede all gaps. -/
def IsCanonicalTwins {α : Type*} [DecidableEq α] (w : List α)
    (I J : Finset (Fin w.length)) : Prop :=
  IsMonotoneTwins w I J ∧ ∀ u : Fin (runs w).length,
    (∀ x ∈ I ∩ runSupport w u, ∀ y ∈ J ∩ runSupport w u, x < y) ∧
    (∀ x ∈ (I ∪ J) ∩ runSupport w u, ∀ z ∈ runSupport w u \ (I ∪ J), x < z)

theorem isCanonicalTwins_def {α : Type*} [DecidableEq α] (w : List α)
    (I J : Finset (Fin w.length)) :
    IsCanonicalTwins w I J ↔ IsMonotoneTwins w I J ∧ ∀ u : Fin (runs w).length,
      (∀ x ∈ I ∩ runSupport w u, ∀ y ∈ J ∩ runSupport w u, x < y) ∧
      (∀ x ∈ (I ∪ J) ∩ runSupport w u, ∀ z ∈ runSupport w u \ (I ∪ J), x < z) := by rfl

@[simp, grind =]
theorem isCanonicalTwins_iff {α : Type*} [DecidableEq α] (w : List α)
    (I J : Finset (Fin w.length)) :
    IsCanonicalTwins w I J ↔ IsMonotoneTwins w I J ∧ ∀ u : Fin (runs w).length,
      (∀ x ∈ I ∩ runSupport w u, ∀ y ∈ J ∩ runSupport w u, x < y) ∧
      (∀ x ∈ (I ∪ J) ∩ runSupport w u, ∀ z ∈ runSupport w u \ (I ∪ J), x < z) := by rfl

theorem IsCanonicalTwins.isMonotoneTwins {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (h : IsCanonicalTwins w I J) : IsMonotoneTwins w I J := h.1

theorem IsCanonicalTwins.isTwins {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (h : IsCanonicalTwins w I J) : IsTwins w I J := h.1.isTwins

/-- Empty supports always form canonical twins. -/
theorem isCanonicalTwins_empty {α : Type*} [DecidableEq α] (w : List α) :
    IsCanonicalTwins w ∅ ∅ :=
  ⟨isMonotoneTwins_empty w, fun _ ↦ ⟨by simp, by simp⟩⟩

private theorem card_filter_fin_interval {n s r : ℕ} (hbound : s + r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ s ≤ i.1 ∧ i.1 < s + r)).card = r := by
  symm; rw [← Fintype.card_fin r, ← Finset.card_univ]
  refine Finset.card_bij (fun k _ ↦ (⟨s + k.1, by omega⟩ : Fin n)) (fun k _ ↦ by simp)
    (fun k₁ _ k₂ _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; ext; omega)
    fun i hi ↦ ⟨⟨i.1 - s, by simp at hi; omega⟩, Finset.mem_univ _,
      by simp at hi; ext; dsimp; omega⟩

private theorem eq_prefix_interval_of_lt_sdiff {n s L : ℕ} (hbound : s + L ≤ n)
    {S : Finset (Fin n)}
    (hsub : S ⊆ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.1 ∧ i.1 < s + L))
    (hprec : ∀ x ∈ S,
      ∀ z ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.1 ∧ i.1 < s + L) \ S, x < z) :
    S = Finset.univ.filter (fun i : Fin n ↦ s ≤ i.1 ∧ i.1 < s + S.card) := by
  let U := Finset.univ.filter (fun i : Fin n ↦ s ≤ i.1 ∧ i.1 < s + L)
  let T := Finset.univ.filter (fun i : Fin n ↦ s ≤ i.1 ∧ i.1 < s + S.card)
  have hScard : S.card ≤ L := by
    simpa [U, card_filter_fin_interval hbound] using Finset.card_le_card hsub
  have hTcard : T.card = S.card := card_filter_fin_interval (by omega)
  refine Finset.eq_of_subset_of_card_le (fun x hxS ↦ ?_) (by rw [hTcard])
  have hxU : s ≤ x.1 ∧ x.1 < s + L := by simpa [U] using hsub hxS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hxU.1, ?_⟩
  by_contra hnot
  let P := Finset.univ.filter (fun i : Fin n ↦ s ≤ i.1 ∧ i.1 < x.1)
  have hPcard : P.card = x.1 - s := by
    have hxeq : s + (x.1 - s) = x.1 := by omega
    have hcf := card_filter_fin_interval (n := n) (s := s) (r := x.1 - s) (by omega)
    simpa [P, hxeq] using hcf
  have hPS : insert x P ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzP
    · exact hxS
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hzP
      have hzU : z ∈ U := by simp [U]; omega
      by_contra hzS
      have hxz : x < z := hprec x hxS z (Finset.mem_sdiff.mpr ⟨hzU, hzS⟩)
      change x.1 < z.1 at hxz; omega
  have hxP : x ∉ P := by simp [P]
  have hle := Finset.card_le_card hPS
  rw [Finset.card_insert_of_notMem hxP, hPcard] at hle
  omega

theorem isCanonicalTwins_iff_runSupport_intervals {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} :
    IsCanonicalTwins w I J ↔ IsMonotoneTwins w I J ∧ ∀ u : Fin (runs w).length,
      I ∩ runSupport w u = Finset.univ.filter (fun i : Fin w.length ↦
        runStart w u ≤ i.1 ∧ i.1 < runStart w u + (I ∩ runSupport w u).card) ∧
      J ∩ runSupport w u = Finset.univ.filter (fun i : Fin w.length ↦
        runStart w u + (I ∩ runSupport w u).card ≤ i.1 ∧
          i.1 < runStart w u + (I ∩ runSupport w u).card + (J ∩ runSupport w u).card) := by
  refine ⟨fun ⟨hm, hcan⟩ ↦ ⟨hm, fun u ↦ ?_⟩, fun ⟨hm, hint⟩ ↦ ⟨hm, fun u ↦ ?_⟩⟩
  · obtain ⟨hIJ_lt, hgap_lt⟩ := hcan u
    have hbound := runStart_add_runLen_le_length w u
    let A := I ∩ runSupport w u
    let B := J ∩ runSupport w u
    have hA : A = Finset.univ.filter
        (fun i : Fin w.length ↦ runStart w u ≤ i.1 ∧ i.1 < runStart w u + A.card) := by
      refine eq_prefix_interval_of_lt_sdiff hbound
        (by rw [← runSupport_def]; exact Finset.inter_subset_right) fun x hxA z hz ↦ ?_
      rw [← runSupport_def] at hz
      obtain ⟨hzU, hzA⟩ := Finset.mem_sdiff.mp hz
      by_cases hzJ : z ∈ J
      · exact hIJ_lt x hxA z (Finset.mem_inter.mpr ⟨hzJ, hzU⟩)
      · have hzI : z ∉ I := fun hzI ↦ hzA (Finset.mem_inter.mpr ⟨hzI, hzU⟩)
        exact hgap_lt x (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hxA).1,
          (Finset.mem_inter.mp hxA).2⟩) z
          (Finset.mem_sdiff.mpr ⟨hzU, fun h ↦ (Finset.mem_union.mp h).elim hzI hzJ⟩)
    have hAB_eq : (I ∪ J) ∩ runSupport w u = A ∪ B := Finset.union_inter_distrib_right I J _
    have hAB_disj : Disjoint A B :=
      hm.isTwins.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
    have hAB_card : ((I ∪ J) ∩ runSupport w u).card = A.card + B.card := by
      rw [hAB_eq, Finset.card_union_of_disjoint hAB_disj]
    have hAB : (I ∪ J) ∩ runSupport w u = Finset.univ.filter (fun i : Fin w.length ↦
        runStart w u ≤ i.1 ∧ i.1 < runStart w u + (A.card + B.card)) := by
      rw [← hAB_card]
      refine eq_prefix_interval_of_lt_sdiff hbound
        (by rw [← runSupport_def]; exact Finset.inter_subset_right) fun x hxAB z hz ↦ ?_
      rw [← runSupport_def] at hz
      obtain ⟨hzU, hzAB⟩ := Finset.mem_sdiff.mp hz
      exact hgap_lt x hxAB z (Finset.mem_sdiff.mpr ⟨hzU, fun hzIJ ↦
        hzAB (Finset.mem_inter.mpr ⟨hzIJ, hzU⟩)⟩)
    refine ⟨hA, ?_⟩
    have hB_sdiff : B = (A ∪ B) \ A := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun hxB ↦ ⟨Or.inr hxB, Finset.disjoint_right.mp hAB_disj hxB⟩,
        fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
    change B = _
    rw [hB_sdiff, ← hAB_eq, hAB]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    change (runStart w u ≤ i.1 ∧ i.1 < runStart w u + (A.card + B.card)) ∧
        ¬ (i ∈ A) ↔
      runStart w u + A.card ≤ i.1 ∧ i.1 < runStart w u + A.card + B.card
    have hiA : i ∈ A ↔ runStart w u ≤ i.1 ∧ i.1 < runStart w u + A.card := by
      conv_lhs => rw [hA]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hiA]
    omega
  · obtain ⟨hA, hB⟩ := hint u
    refine ⟨fun x hx y hy ↦ ?_, fun x hx z hz ↦ ?_⟩
    · rw [hA] at hx; rw [hB] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      change x.1 < y.1; omega
    · obtain ⟨hzU, hzIJ⟩ := Finset.mem_sdiff.mp hz
      have hzA : z ∉ I ∩ runSupport w u :=
        fun h ↦ hzIJ (Finset.mem_union_left _ (Finset.mem_inter.mp h).1)
      have hzB : z ∉ J ∩ runSupport w u :=
        fun h ↦ hzIJ (Finset.mem_union_right _ (Finset.mem_inter.mp h).1)
      rw [hA] at hzA; rw [hB] at hzB; rw [mem_runSupport_iff] at hzU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzA hzB
      rw [Finset.union_inter_distrib_right, Finset.mem_union, hA, hB] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change x.1 < z.1; omega

theorem exists_isCanonicalTwins_of_isTwins {α : Type*} [DecidableEq α] {w : List α}
    {I J : Finset (Fin w.length)} (h : IsTwins w I J) :
    ∃ I' J' : Finset (Fin w.length), IsCanonicalTwins w I' J' ∧ I'.card = I.card ∧
      subword w I' = subword w I := by
  classical
  obtain ⟨I₀, J₀, hm₀, _, hcard₀, hsub₀⟩ := exists_isMonotoneTwins_of_isTwins h
  suffices ∀ m : ℕ, ∀ A B : Finset (Fin w.length), IsMonotoneTwins w A B →
      2 * (∑ x ∈ A, x.1) + (∑ y ∈ B, y.1) = m →
      ∃ I' J' : Finset (Fin w.length), IsCanonicalTwins w I' J' ∧ I'.card = A.card ∧
        subword w I' = subword w A by
    obtain ⟨I', J', hcan, hcard', hsub'⟩ := this _ I₀ J₀ hm₀ rfl
    exact ⟨I', J', hcan, hcard'.trans hcard₀, hsub'.trans hsub₀⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A B hmAB hpot
    by_cases hrew : ∃ g h : Fin A.card, CanRewire w A B g h
    · obtain ⟨g, h_idx, hcr⟩ := hrew
      obtain ⟨hm', _, hcard', hsub', _, hlt_pot⟩ := hcr.rewireTwins_spec
      obtain ⟨I', J', hcan, hc, hs⟩ := ih _ (hpot ▸ hlt_pot) _ _ hm' rfl
      exact ⟨I', J', hcan, hc.trans hcard', hs.trans hsub'⟩
    · by_cases hsh : ∃ p q : Fin w.length, CanShift w A B p q
      · obtain ⟨p, q, hcs⟩ := hsh
        obtain ⟨hm', hcard', hsub', hlt_pot⟩ := hcs.shiftTwins_spec
        obtain ⟨I', J', hcan, hc, hs⟩ := ih _ (hpot ▸ hlt_pot) _ _ hm' rfl
        exact ⟨I', J', hcan, hc.trans hcard', hs.trans hsub'⟩
      · exact ⟨A, B, ⟨hmAB, fun u ↦ ⟨lt_in_runSupport_of_not_canRewire hmAB hrew u,
          lt_gaps_in_runSupport_of_not_canShift hmAB hsh u⟩⟩, rfl, rfl⟩

theorem exists_isCanonicalTwins_maxTwinLen {α : Type*} [DecidableEq α] (w : List α) :
    ∃ I J : Finset (Fin w.length), IsCanonicalTwins w I J ∧ I.card = maxTwinLen w := by
  obtain ⟨I, J, hIJ, hcard⟩ := exists_isTwins_card_eq_maxTwinLen w
  obtain ⟨I', J', hcan, hcard', _⟩ := exists_isCanonicalTwins_of_isTwins hIJ
  exact ⟨I', J', hcan, hcard'.trans hcard⟩

theorem isShuffleSquare_iff_exists_canonicalPerfectTwins {α : Type*} [DecidableEq α]
    (w : List α) :
    IsShuffleSquare w ↔ ∃ I J : Finset (Fin w.length),
      IsCanonicalTwins w I J ∧ IsPerfectTwins w I J := by
  rw [isShuffleSquare_iff]
  refine ⟨fun ⟨I, J, hperf⟩ ↦ ?_, fun ⟨I, J, _, hperf⟩ ↦ ⟨I, J, hperf⟩⟩
  rw [isPerfectTwins_iff] at hperf
  obtain ⟨I', J', hcan, hcard', _⟩ := exists_isCanonicalTwins_of_isTwins hperf.1
  exact ⟨I', J', hcan, (isPerfectTwins_iff w I' J').mpr ⟨hcan.isTwins, by rw [hcard', hperf.2]⟩⟩

/-! ### Concrete benchmark words and deletion distances -/

/-- The length-12 binary word $111001000110$ admitting twins $11000$ of length $5$. -/
def twelveBitWord : List Bool :=
  [true, true, true, false, false, true, false, false, false, true, true, false]

theorem twelveBitWord_def :
    twelveBitWord =
      [true, true, true, false, false, true, false, false, false, true, true, false] := by rfl

@[simp, grind =]
theorem length_twelveBitWord : twelveBitWord.length = 12 := by rfl

/-- Left support $\{0, 5, 7, 8, 11\}$ of length-5 twins $11000$ in `twelveBitWord`. -/
def twelveBitTwinsLeft : Finset (Fin 12) :=
  {0, 5, 7, 8, 11}

theorem twelveBitTwinsLeft_def :
    twelveBitTwinsLeft = ({0, 5, 7, 8, 11} : Finset (Fin 12)) := by rfl

/-- Right support $\{1, 2, 3, 4, 6\}$ of length-5 twins $11000$ in `twelveBitWord`. -/
def twelveBitTwinsRight : Finset (Fin 12) :=
  {1, 2, 3, 4, 6}

theorem twelveBitTwinsRight_def :
    twelveBitTwinsRight = ({1, 2, 3, 4, 6} : Finset (Fin 12)) := by rfl

theorem isTwins_twelveBitWord :
    IsTwins twelveBitWord
        (twelveBitTwinsLeft.map (Fin.castOrderIso length_twelveBitWord.symm).toEquiv.toEmbedding)
        (twelveBitTwinsRight.map
          (Fin.castOrderIso length_twelveBitWord.symm).toEquiv.toEmbedding) ∧
      twelveBitTwinsLeft.card = 5 ∧
      subword twelveBitWord
        (twelveBitTwinsLeft.map (Fin.castOrderIso length_twelveBitWord.symm).toEquiv.toEmbedding) =
        [true, true, false, false, false] := by
  let e : Fin 12 ↪ Fin twelveBitWord.length :=
    (Fin.castOrderIso length_twelveBitWord.symm).toEquiv.toEmbedding
  have hL : subword twelveBitWord (twelveBitTwinsLeft.map e) =
      [true, true, false, false, false] := by
    rw [subword_eq_map_filter_finRange]
    decide
  have hR : subword twelveBitWord (twelveBitTwinsRight.map e) =
      [true, true, false, false, false] := by
    rw [subword_eq_map_filter_finRange]
    decide
  refine ⟨(isTwins_iff _ _ _).mpr ⟨by decide, hL.trans hR.symm⟩, by decide, hL⟩

theorem deletionDist_twelveBitWord_le_two : shuffleDeletionDist twelveBitWord ≤ 2 := by
  have h := shuffleDeletionDist_le_of_isTwins isTwins_twelveBitWord.1
  have hc : twelveBitTwinsLeft.card = 5 := isTwins_twelveBitWord.2.1
  have hl : twelveBitWord.length = 12 := length_twelveBitWord
  simp only [Finset.card_map] at h
  omega

theorem deletionDist_false_false_true_true :
    shuffleDeletionDist [false, false, true, true] = 0 := by
  rw [shuffleDeletionDist_eq_zero_iff]
  have hdull : IsDullWord [false, false, true, true] := by
    have hruns : runs [false, false, true, true] = [[false, false], [true, true]] := by
      rw [runs_def]
      decide
    rw [isDullWord_iff, hruns]
    simp
  exact hdull.isShuffleSquare

theorem deletionDist_false_true_true_false :
    shuffleDeletionDist [false, true, true, false] = 2 := by
  let w : List Bool := [false, true, true, false]
  have hle : shuffleDeletionDist w ≤ 2 := by
    have hsub : subword w ({1} : Finset (Fin 4)) = subword w ({2} : Finset (Fin 4)) := by
      rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange]
      decide
    have htw : IsTwins w ({1} : Finset (Fin 4)) ({2} : Finset (Fin 4)) :=
      (isTwins_iff w _ _).mpr ⟨by decide, hsub⟩
    simpa [w] using shuffleDeletionDist_le_of_isTwins htw
  have hnot_ss : ¬ IsShuffleSquare w := by
    rw [isShuffleSquare_iff]
    rintro ⟨I, J, hperf⟩
    rw [isPerfectTwins_iff, isTwins_iff] at hperf
    obtain ⟨⟨hdisj, hsub⟩, hlen⟩ := hperf
    rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange] at hsub
    have hfin : ∀ A B : Finset (Fin 4),
        ¬ (Disjoint A B ∧
          ((List.finRange 4).filter (· ∈ A)).map (fun j ↦ w[j.1]) =
            ((List.finRange 4).filter (· ∈ B)).map (fun j ↦ w[j.1]) ∧ 2 * A.card = 4) := by
      decide
    exact hfin I J ⟨hdisj, hsub, hlen⟩
  have hne0 : shuffleDeletionDist w ≠ 0 := mt (shuffleDeletionDist_eq_zero_iff w).mp hnot_ss
  have heven : Even (shuffleDeletionDist w) := by
    rw [shuffleDeletionDist_def]
    have hbound := two_mul_maxTwinLen_le_length w
    change Even (4 - 2 * maxTwinLen w)
    exact ⟨2 - maxTwinLen w, by omega⟩
  obtain ⟨k, hk⟩ := heven
  change shuffleDeletionDist w = 2
  omega

private theorem orderEmbOfFin_eq_getElem_of_isChain {n : ℕ} (S : Finset (Fin n)) (l : List (Fin n))
    (hl : l.IsChain (· < ·)) (hmem : ∀ x ∈ l, x ∈ S) (hcard : S.card = l.length) :
    ∀ k : Fin l.length, S.orderEmbOfFin hcard k = l[k.1] := fun k ↦ by
  have hpw := List.isChain_iff_pairwise.mp hl
  have hsm : StrictMono (fun i : Fin l.length ↦ l[i.1]) :=
    fun i j hij ↦ List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hij
  exact (congrFun (Finset.orderEmbOfFin_unique hcard (fun i ↦ hmem _ (List.getElem_mem i.2)) hsm)
    k).symm

private theorem isMonotoneTwins_of_chain {α : Type*} (w : List α)
    (I J : Finset (Fin w.length)) (lI lJ : List (Fin w.length))
    (hdisj : Disjoint I J)
    (hsub : ((List.finRange w.length).filter (· ∈ I)).map (fun j ↦ w[j.1]) =
      ((List.finRange w.length).filter (· ∈ J)).map (fun j ↦ w[j.1]))
    (hcI : lI.IsChain (· < ·)) (hmI : ∀ x ∈ lI, x ∈ I) (hcardI : I.card = lI.length)
    (hcJ : lJ.IsChain (· < ·)) (hmJ : ∀ x ∈ lJ, x ∈ J) (hcardJ : J.card = lJ.length)
    (hlen : lJ.length = lI.length)
    (hlt : ∀ k ∈ List.finRange lI.length, lI[k.1] < lJ[k.1]'(by rw [hlen]; exact k.2)) :
    IsMonotoneTwins w I J := by
  have htw : IsTwins w I J := (isTwins_iff w I J).mpr ⟨hdisj, by
    rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange]; exact hsub⟩
  have hJI : J.card = I.card := hcardJ.trans (hlen.trans hcardI.symm)
  refine ⟨hJI, htw, fun k ↦ ?_⟩
  let k' : Fin lI.length := ⟨k.1, by rw [← hcardI]; exact k.2⟩
  let kJ : Fin lJ.length := ⟨k.1, by rw [hlen, ← hcardI]; exact k.2⟩
  have heI : I.orderEmbOfFin rfl k = lI[k'.1] := by
    have h1 := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := I) (h := rfl) (h' := hcardI)
      (i := k) (j := k')).mpr rfl
    exact h1.trans (orderEmbOfFin_eq_getElem_of_isChain I lI hcI hmI hcardI k')
  have heJ : J.orderEmbOfFin hJI k = lJ[kJ.1] := by
    have h1 := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := J) (h := hJI) (h' := hcardJ)
      (i := k) (j := kJ)).mpr rfl
    exact h1.trans (orderEmbOfFin_eq_getElem_of_isChain J lJ hcJ hmJ hcardJ kJ)
  rw [heI, heJ]; exact hlt k' (List.mem_finRange k')

private theorem isCanonicalTwins_of_runs_eq {α : Type*} [DecidableEq α] (w : List α)
    (I J : Finset (Fin w.length)) (rs : List (List α)) (hrs : runs w = rs)
    (hm : IsMonotoneTwins w I J)
    (hchk : (List.finRange rs.length).all (fun k ↦
      let s := ((rs.take k.1).map List.length).sum
      let L := rs[k.1].length
      (List.finRange w.length).all (fun x ↦
        (!(decide (x ∈ I ∧ s ≤ x.1 ∧ x.1 < s + L)) ||
          (List.finRange w.length).all (fun y ↦
            !(decide (y ∈ J ∧ s ≤ y.1 ∧ y.1 < s + L)) || decide (x < y))) &&
        (!(decide (x ∈ I ∪ J ∧ s ≤ x.1 ∧ x.1 < s + L)) ||
          (List.finRange w.length).all (fun z ↦
            !(decide (z ∉ I ∪ J ∧ s ≤ z.1 ∧ z.1 < s + L)) || decide (x < z))))) = true) :
    IsCanonicalTwins w I J := by
  refine ⟨hm, fun u ↦ ?_⟩
  let k : Fin rs.length := ⟨u.1, by rw [← hrs]; exact u.2⟩
  have hs : runStart w u = ((rs.take k.1).map List.length).sum := by
    rw [runStart_def]
    exact congrArg (fun l : List (List α) ↦ ((l.take u.1).map List.length).sum) hrs
  have hL : runLen w u = rs[k.1].length := by
    rw [runLen_def]
    exact congrArg List.length (List.getElem_of_eq hrs u.2)
  have hk := List.all_eq_true.mp hchk k (List.mem_finRange k)
  refine ⟨fun x hx y hy ↦ ?_, fun x hx z hz ↦ ?_⟩
  · have hx' := mem_runSupport_iff.mp (Finset.mem_inter.mp hx).2
    have hy' := mem_runSupport_iff.mp (Finset.mem_inter.mp hy).2
    rw [hs, hL] at hx' hy'
    have hkx := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hk x (List.mem_finRange x))
    have h1 := hkx.1
    rw [decide_eq_true ⟨(Finset.mem_inter.mp hx).1, hx'⟩, Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 y (List.mem_finRange y)
    rw [decide_eq_true ⟨(Finset.mem_inter.mp hy).1, hy'⟩, Bool.not_true, Bool.false_or] at h2
    exact of_decide_eq_true h2
  · have hx' := mem_runSupport_iff.mp (Finset.mem_inter.mp hx).2
    have hz' := mem_runSupport_iff.mp (Finset.mem_sdiff.mp hz).1
    rw [hs, hL] at hx' hz'
    have hkx := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hk x (List.mem_finRange x))
    have h1 := hkx.2
    rw [decide_eq_true ⟨(Finset.mem_inter.mp hx).1, hx'⟩, Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 z (List.mem_finRange z)
    rw [decide_eq_true ⟨(Finset.mem_sdiff.mp hz).2, hz'⟩, Bool.not_true, Bool.false_or] at h2
    exact of_decide_eq_true h2

/-- In `twelveBitWord = 111001000110`, the monotone twins with $0$-indexed supports
$\{0, 2, 3, 4, 6\}$ and $\{1, 5, 7, 8, 11\}$ are not canonical, and a single $(0, 1)$-rewiring
exchanges positions $2$ and $1$ to produce the canonical twins $\{0, 1, 3, 4, 6\}$ and
$\{2, 5, 7, 8, 11\}$. -/
theorem example_rewire_twelveBitWord :
    let e : Fin 12 → Fin twelveBitWord.length := Fin.cast length_twelveBitWord.symm
    let I₀ : Finset (Fin twelveBitWord.length) :=
      ({0, 2, 3, 4, 6} : Finset (Fin 12)).image e
    let J₀ : Finset (Fin twelveBitWord.length) :=
      ({1, 5, 7, 8, 11} : Finset (Fin 12)).image e
    let I₁ : Finset (Fin twelveBitWord.length) :=
      ({0, 1, 3, 4, 6} : Finset (Fin 12)).image e
    let J₁ : Finset (Fin twelveBitWord.length) :=
      ({2, 5, 7, 8, 11} : Finset (Fin 12)).image e
    IsMonotoneTwins twelveBitWord I₀ J₀ ∧ ¬ IsCanonicalTwins twelveBitWord I₀ J₀ ∧
      CanRewire twelveBitWord I₀ J₀ ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      rewireTwins I₀ J₀ (e 2) (e 1) = (I₁, J₁) ∧
      IsCanonicalTwins twelveBitWord I₁ J₁ := by
  intro e I₀ J₀ I₁ J₁
  have hrs : runs twelveBitWord =
      [[true, true, true], [false, false], [true], [false, false, false], [true, true], [false]] :=
    by rw [runs_def, twelveBitWord_def]; decide
  have hm₀ : IsMonotoneTwins twelveBitWord I₀ J₀ :=
    isMonotoneTwins_of_chain twelveBitWord I₀ J₀
      ([0, 2, 3, 4, 6].map e) ([1, 5, 7, 8, 11].map e)
      (by dsimp [I₀, J₀, e]; decide) (by dsimp [I₀, J₀, e]; decide)
      (by dsimp [e]; decide) (by dsimp [I₀, e]; decide) (by dsimp [I₀, e]; decide)
      (by dsimp [e]; decide) (by dsimp [J₀, e]; decide) (by dsimp [J₀, e]; decide) rfl
      (by dsimp [e]; decide)
  have hn₀ : ¬ IsCanonicalTwins twelveBitWord I₀ J₀ := fun hc ↦ by
    let u₀ : Fin (runs twelveBitWord).length := ⟨0, by rw [hrs]; decide⟩
    have hL : (runs twelveBitWord)[u₀.1].length = 3 :=
      congrArg List.length (List.getElem_of_eq hrs u₀.2)
    have h := (hc.2 u₀).1 (e 2)
      (by rw [Finset.mem_inter, mem_runSupport_iff, runStart_def, runLen_def, hL]
          change e 2 ∈ I₀ ∧ 0 ≤ (e 2).1 ∧ (e 2).1 < 0 + 3
          dsimp [I₀, e]; decide)
      (e 1)
      (by rw [Finset.mem_inter, mem_runSupport_iff, runStart_def, runLen_def, hL]
          change e 1 ∈ J₀ ∧ 0 ≤ (e 1).1 ∧ (e 1).1 < 0 + 3
          dsimp [J₀, e]; decide)
    dsimp [e] at h; exact absurd h (by decide)
  have hJI : J₀.card = I₀.card := by dsimp [I₀, J₀, e]; decide
  have hI1 : I₀.orderEmbOfFin rfl ⟨1, by dsimp [I₀, e]; decide⟩ = e 2 :=
    orderEmbOfFin_eq_getElem_of_isChain I₀ ([0, 2, 3, 4, 6].map e)
      (by dsimp [e]; decide) (by dsimp [I₀, e]; decide) (by dsimp [I₀, e]; decide) ⟨1, by decide⟩
  have hJ0 : J₀.orderEmbOfFin hJI ⟨0, by dsimp [I₀, e]; decide⟩ = e 1 :=
    orderEmbOfFin_eq_getElem_of_isChain J₀ ([1, 5, 7, 8, 11].map e)
      (by dsimp [e]; decide) (by dsimp [J₀, e]; decide) (by dsimp [J₀, e]; decide) ⟨0, by decide⟩
  have hrew : CanRewire twelveBitWord I₀ J₀ ⟨0, by dsimp [I₀, e]; decide⟩
      ⟨1, by dsimp [I₀, e]; decide⟩ :=
    ⟨hJI, hm₀, by decide, by rw [hJ0, hI1]; dsimp [e]; decide,
      (congrArg (fun idx : Fin twelveBitWord.length ↦ twelveBitWord[idx.1]) hI1).trans
        ((by simp [e, twelveBitWord_def] : twelveBitWord[(e 2).1] = twelveBitWord[(e 1).1]).trans
          (congrArg (fun idx : Fin twelveBitWord.length ↦ twelveBitWord[idx.1]) hJ0).symm),
      fun z hz₁ hz₂ ↦ by
        rw [hJ0] at hz₁; rw [hI1] at hz₂
        dsimp [I₀, J₀, e] at hz₁ hz₂ ⊢
        revert z hz₁ hz₂; decide⟩
  have hcan : IsCanonicalTwins twelveBitWord I₁ J₁ :=
    isCanonicalTwins_of_runs_eq twelveBitWord I₁ J₁ _ hrs
      (isMonotoneTwins_of_chain twelveBitWord I₁ J₁
        ([0, 1, 3, 4, 6].map e) ([2, 5, 7, 8, 11].map e)
        (by dsimp [I₁, J₁, e]; decide) (by dsimp [I₁, J₁, e]; decide)
        (by dsimp [e]; decide) (by dsimp [I₁, e]; decide) (by dsimp [I₁, e]; decide)
        (by dsimp [e]; decide) (by dsimp [J₁, e]; decide) (by dsimp [J₁, e]; decide) rfl
        (by dsimp [e]; decide))
      (by dsimp [I₁, J₁, e]; decide)
  exact ⟨hm₀, hn₀, hrew, by dsimp [I₀, J₀, I₁, J₁, e]; decide, hcan⟩

/-- The length-$9$ binary word $011011100$ illustrating combined shifting and rewiring. -/
def nineBitWord : List Bool :=
  [false, true, true, false, true, true, true, false, false]

theorem nineBitWord_def :
    nineBitWord = [false, true, true, false, true, true, true, false, false] := by rfl

@[simp, grind =]
theorem length_nineBitWord : nineBitWord.length = 9 := by rfl

/-- In `nineBitWord = 011011100`, the monotone twins with $0$-indexed supports $\{0, 2, 5, 7\}$ and
$\{3, 4, 6, 8\}$ are normalized to the canonical twins $\{0, 1, 4, 7\}$ and $\{3, 5, 6, 8\}$ by one
left-shift at positions $(1, 2)$ followed by one $(1, 2)$-rewiring exchanging positions $5$ and
$4$. -/
theorem example_shift_and_rewire_nineBitWord :
    let e : Fin 9 → Fin nineBitWord.length := Fin.cast length_nineBitWord.symm
    let I₀ : Finset (Fin nineBitWord.length) := ({0, 2, 5, 7} : Finset (Fin 9)).image e
    let J₀ : Finset (Fin nineBitWord.length) := ({3, 4, 6, 8} : Finset (Fin 9)).image e
    let I₁ : Finset (Fin nineBitWord.length) := ({0, 1, 5, 7} : Finset (Fin 9)).image e
    let I₂ : Finset (Fin nineBitWord.length) := ({0, 1, 4, 7} : Finset (Fin 9)).image e
    let J₂ : Finset (Fin nineBitWord.length) := ({3, 5, 6, 8} : Finset (Fin 9)).image e
    IsMonotoneTwins nineBitWord I₀ J₀ ∧ ¬ IsCanonicalTwins nineBitWord I₀ J₀ ∧
      CanShift nineBitWord I₀ J₀ (e 1) (e 2) ∧
      shiftTwins I₀ J₀ (e 1) (e 2) = (I₁, J₀) ∧
      CanRewire nineBitWord I₁ J₀ ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
      rewireTwins I₁ J₀ (e 5) (e 4) = (I₂, J₂) ∧
      IsCanonicalTwins nineBitWord I₂ J₂ := by
  intro e I₀ J₀ I₁ I₂ J₂
  have hrs : runs nineBitWord =
      [[false], [true, true], [false], [true, true, true], [false, false]] := by
    rw [runs_def, nineBitWord_def]; decide
  have hm₀ : IsMonotoneTwins nineBitWord I₀ J₀ :=
    isMonotoneTwins_of_chain nineBitWord I₀ J₀
      ([0, 2, 5, 7].map e) ([3, 4, 6, 8].map e)
      (by dsimp [I₀, J₀, e]; decide) (by dsimp [I₀, J₀, e]; decide)
      (by dsimp [e]; decide) (by dsimp [I₀, e]; decide) (by dsimp [I₀, e]; decide)
      (by dsimp [e]; decide) (by dsimp [J₀, e]; decide) (by dsimp [J₀, e]; decide) rfl
      (by dsimp [e]; decide)
  have hn₀ : ¬ IsCanonicalTwins nineBitWord I₀ J₀ := fun hc ↦ by
    let u₁ : Fin (runs nineBitWord).length := ⟨1, by rw [hrs]; decide⟩
    have hs : (((runs nineBitWord).take u₁.1).map List.length).sum = 1 :=
      congrArg (fun l : List (List Bool) ↦ ((l.take 1).map List.length).sum) hrs
    have hL : (runs nineBitWord)[u₁.1].length = 2 :=
      congrArg List.length (List.getElem_of_eq hrs u₁.2)
    have h := (hc.2 u₁).2 (e 2)
      (by rw [Finset.mem_inter, mem_runSupport_iff, runStart_def, runLen_def, hs, hL]
          dsimp [I₀, J₀, e]; decide)
      (e 1)
      (by rw [Finset.mem_sdiff, mem_runSupport_iff, runStart_def, runLen_def, hs, hL]
          dsimp [I₀, J₀, e]; decide)
    dsimp [e] at h; exact absurd h (by decide)
  have hsh : CanShift nineBitWord I₀ J₀ (e 1) (e 2) :=
    ⟨hm₀, rfl,
      (runIndexOf_eq_iff_of_succ nineBitWord rfl).mpr (by simp [e, nineBitWord_def]),
      by rw [mem_twinGaps]; dsimp [I₀, J₀, e]; decide, by dsimp [I₀, J₀, e]; decide⟩
  have hm₁ : IsMonotoneTwins nineBitWord I₁ J₀ :=
    isMonotoneTwins_of_chain nineBitWord I₁ J₀
      ([0, 1, 5, 7].map e) ([3, 4, 6, 8].map e)
      (by dsimp [I₁, J₀, e]; decide) (by dsimp [I₁, J₀, e]; decide)
      (by dsimp [e]; decide) (by dsimp [I₁, e]; decide) (by dsimp [I₁, e]; decide)
      (by dsimp [e]; decide) (by dsimp [J₀, e]; decide) (by dsimp [J₀, e]; decide) rfl
      (by dsimp [e]; decide)
  have hJI : J₀.card = I₁.card := by dsimp [I₁, J₀, e]; decide
  have hI2 : I₁.orderEmbOfFin rfl ⟨2, by dsimp [I₁, e]; decide⟩ = e 5 :=
    orderEmbOfFin_eq_getElem_of_isChain I₁ ([0, 1, 5, 7].map e)
      (by dsimp [e]; decide) (by dsimp [I₁, e]; decide) (by dsimp [I₁, e]; decide) ⟨2, by decide⟩
  have hJ1 : J₀.orderEmbOfFin hJI ⟨1, by dsimp [I₁, e]; decide⟩ = e 4 :=
    orderEmbOfFin_eq_getElem_of_isChain J₀ ([3, 4, 6, 8].map e)
      (by dsimp [e]; decide) (by dsimp [J₀, e]; decide) (by dsimp [J₀, e]; decide) ⟨1, by decide⟩
  have hrew : CanRewire nineBitWord I₁ J₀ ⟨1, by dsimp [I₁, e]; decide⟩
      ⟨2, by dsimp [I₁, e]; decide⟩ :=
    ⟨hJI, hm₁, by decide, by rw [hJ1, hI2]; dsimp [e]; decide,
      (congrArg (fun idx : Fin nineBitWord.length ↦ nineBitWord[idx.1]) hI2).trans
        ((by simp [e, nineBitWord_def] : nineBitWord[(e 5).1] = nineBitWord[(e 4).1]).trans
          (congrArg (fun idx : Fin nineBitWord.length ↦ nineBitWord[idx.1]) hJ1).symm),
      fun z hz₁ hz₂ ↦ by
        rw [hJ1] at hz₁; rw [hI2] at hz₂
        dsimp [I₁, J₀, e] at hz₁ hz₂ ⊢
        revert z hz₁ hz₂; decide⟩
  have hcan : IsCanonicalTwins nineBitWord I₂ J₂ :=
    isCanonicalTwins_of_runs_eq nineBitWord I₂ J₂ _ hrs
      (isMonotoneTwins_of_chain nineBitWord I₂ J₂
        ([0, 1, 4, 7].map e) ([3, 5, 6, 8].map e)
        (by dsimp [I₂, J₂, e]; decide) (by dsimp [I₂, J₂, e]; decide)
        (by dsimp [e]; decide) (by dsimp [I₂, e]; decide) (by dsimp [I₂, e]; decide)
        (by dsimp [e]; decide) (by dsimp [J₂, e]; decide) (by dsimp [J₂, e]; decide) rfl
        (by dsimp [e]; decide))
      (by dsimp [I₂, J₂, e]; decide)
  exact ⟨hm₀, hn₀, hsh, by dsimp [I₀, J₀, I₁, e]; decide, hrew,
    by dsimp [I₁, J₀, I₂, J₂, e]; decide, hcan⟩

end Papers.arxiv_2503_22043
