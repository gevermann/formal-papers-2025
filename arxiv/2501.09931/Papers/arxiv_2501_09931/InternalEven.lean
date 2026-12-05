module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2501_09931.Defs

/-!
# Internal-Even Compositions and Combinatorial Proofs of Generating Formulas

Combinatorial enumeration of the set $\mathcal{D}_n$ of internal-even compositions of `n` and its
parity-refined subsets $\mathcal{D}_n^{(e)}$ and $\mathcal{D}_n^{(o)}$ for Mark Shattuck,
*Further Results for the Capacity Statistic Distribution on Compositions of 1's and 2's*
(`arXiv:2501.09931v1`), formalized under standard Lean axioms.

A composition $\pi = (a_1, \dots, a_r)$ of `n` belongs to $\mathcal{D}_n$ when either $r \le 2$ or
$r \ge 3$ and every internal part $a_2, \dots, a_{r-1}$ is even. Setting $d(n) = |\mathcal{D}_n|$
(with $d(0) = 1$), direct bijective decompositions on $\mathcal{D}_n$ establish both linear
recurrences for $d(n)$ as well as the rational generating series of $\mathcal{D}_n^{(e)}$,
$\mathcal{D}_n^{(o)}$, and $\mathcal{D}_n$.

## Main declarations

* `IsInternalEven`, `isInternalEven_iff_length_le_two_or`, `internalEvenCompositions`, `d`:
  internal-even compositions $\mathcal{D}_n$, structural characterizations, and counts $d(n)$
  with initial values $d(0) = 1$, $d(1) = 1$, $d(2) = 2$, $d(3) = 3$, $d(4) = 5$.
* `card_internalEvenCompositions_last_gt_one`, `card_internalEvenCompositions_last_eq_one`,
  `d_mono`, `d_rec_four_int`, `d_rec_four`: bijective decomposition of $\mathcal{D}_n$ by whether
  the final part exceeds `1` or equals `1`, monotonicity of $d$, and the fourth-order recurrence
  $d(n) = d(n - 1) + 2 d(n - 2) - 2 d(n - 3)$ for $n \ge 4$.
* `d_rec_three`, `d_two_ne_two_mul_d_zero_add_one`: parity-sensitive two-to-one extension from
  $\mathcal{D}_{n-2}$ to $\mathcal{D}_n$ missing a single two-part composition, proving
  $d(n) = 2 d(n - 2) + 1$ for $n \ge 3$ and recording sharpness at $n = 2$.
* `internalEvenCompositionsEvenLast`, `internalEvenCompositionsOddLast`,
  `card_internalEvenCompositionsEvenLast`, `card_internalEvenCompositionsOddLast_eq`:
  multi-part subsets $\mathcal{D}_n^{(e)}$ and $\mathcal{D}_n^{(o)}$, doubled-composition fiber
  enumeration, and the final-part decrement bijection
  $|\mathcal{D}_n^{(o)}| = |\mathcal{D}_{n+1}^{(e)}|$.
* `internalEvenEvenLastGenSeries`, `internalEvenOddLastGenSeries`, `internalEvenGenSeries`,
  `internalEvenEvenLastGenSeries_eq`, `internalEvenOddLastGenSeries_eq`,
  `internalEvenGenSeries_mul_denom`, `internalEvenGenSeries_eq`, `internalEvenGenSeries_eq_div`:
  formal power series identities over arbitrary commutative rings and fields.

## Source correspondence

* Section 2.1 (`main.tex`, line 137): `IsInternalEven`, `isInternalEven_iff_length_le_two_or`,
  `internalEvenCompositions`, `d`, `d_zero`, `d_one`, `d_two`, `d_three`, `d_four`.
* Section 2.1, Recurrence `(1)` (`main.tex`, lines 139–153):
  `card_internalEvenCompositions_last_gt_one`, `card_internalEvenCompositions_last_eq_one`,
  `d_mono`, `d_rec_four_int`, `d_rec_four`.
* Section 2.1, Recurrence `(2)` (`main.tex`, lines 144–146, 154–155):
  `d_rec_three`, `d_two_ne_two_mul_d_zero_add_one`.
* Section 2.1, Formula `(3)` (`main.tex`, lines 156–173):
  `internalEvenCompositionsEvenLast`, `internalEvenCompositionsOddLast`,
  `card_internalEvenCompositionsEvenLast`, `card_internalEvenCompositionsOddLast_eq`,
  `internalEvenEvenLastGenSeries_eq`, `internalEvenOddLastGenSeries_eq`,
  `internalEvenGenSeries_mul_denom`, `internalEvenGenSeries_eq`, `internalEvenGenSeries_eq_div`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_09931

/-! ### Internal-even compositions $\mathcal{D}_n$ and sequence $d(n)$ -/
/-- Predicate asserting that every internal part of a composition `π` is even: for each index `i`
satisfying `0 < i` and `i + 1 < π.length`, the block `π.blocks[i]` is even. -/
def IsInternalEven {n : ℕ} (π : Composition n) : Prop :=
  ∀ (i : ℕ) (hi : i < π.length), 0 < i → i + 1 < π.length → Even π.blocks[i]
/-- Propositional unfolding equation for `IsInternalEven`. -/
theorem isInternalEven_def {n : ℕ} (π : Composition n) :
    IsInternalEven π =
      (∀ (i : ℕ) (hi : i < π.length), 0 < i → i + 1 < π.length → Even π.blocks[i]) := rfl
/-- Logical equivalence unfolding `IsInternalEven`. -/
@[simp, grind =] theorem isInternalEven_iff {n : ℕ} (π : Composition n) :
    IsInternalEven π ↔
      ∀ (i : ℕ) (hi : i < π.length), 0 < i → i + 1 < π.length → Even π.blocks[i] := Iff.rfl
/-- Computable decidability of `IsInternalEven` on `Composition n`. -/
instance instDecidablePredIsInternalEven {n : ℕ} : DecidablePred (@IsInternalEven n) := fun π ↦
  decidable_of_iff (∀ i : Fin π.length, 0 < (i : ℕ) → (i : ℕ) + 1 < π.length → Even π.blocks[i.1])
    ⟨fun h i hi h0 h1 ↦ h ⟨i, hi⟩ h0 h1, fun h i h0 h1 ↦ h i.1 i.2 h0 h1⟩
/-- Every composition with at most two parts is internal-even. -/
theorem isInternalEven_of_length_le_two {n : ℕ} {π : Composition n} (h : π.length ≤ 2) :
    IsInternalEven π := by intro i _ h0 h1; omega
/-- A composition `π` is internal-even if and only if either `π.length ≤ 2` or `3 ≤ π.length` and
all internal parts `π.blocks[i]` (`0 < i` and `i + 1 < π.length`) are even. -/
theorem isInternalEven_iff_length_le_two_or {n : ℕ} (π : Composition n) :
    IsInternalEven π ↔ π.length ≤ 2 ∨
      (3 ≤ π.length ∧ ∀ (i : ℕ) (hi : i < π.length),
        0 < i → i + 1 < π.length → Even π.blocks[i]) := by
  by_cases h : π.length ≤ 2
  · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ isInternalEven_of_length_le_two h⟩
  · have h3 : 3 ≤ π.length := by omega
    simp [isInternalEven_iff, h, h3]

private def ListIsInternalEven (l : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < l.length), 0 < i → i + 1 < l.length → Even l[i]
private lemma isInternalEven_iff_blocks {n : ℕ} (π : Composition n) :
    IsInternalEven π ↔ ListIsInternalEven π.blocks := Iff.rfl
private lemma listIsInternalEven_of_length_le_two {l : List ℕ} (hl : l.length ≤ 2) :
    ListIsInternalEven l := by intro i _ h0 h1; omega
private lemma listIsInternalEven_cons_append_singleton (a z : ℕ) (mid : List ℕ) :
    ListIsInternalEven (a :: (mid ++ [z])) ↔ ∀ x ∈ mid, Even x := by
  have hlen : (a :: (mid ++ [z])).length = mid.length + 2 := by simp
  refine ⟨fun h x hx ↦ ?_, fun hmid i hi h0 h1 ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hev := h (j + 1) (by omega) (by omega) (by omega)
    simpa [List.getElem_cons_succ, List.getElem_append_left hj] using hev
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < mid.length := by omega
    simpa [List.getElem_cons_succ, List.getElem_append_left hj] using
      hmid mid[j] (List.getElem_mem hj)
private lemma listIsInternalEven_append_singleton_iff (init : List ℕ) (z₁ z₂ : ℕ) :
    ListIsInternalEven (init ++ [z₁]) ↔ ListIsInternalEven (init ++ [z₂]) := by
  rcases init with _ | ⟨a, mid⟩
  · exact ⟨fun _ ↦ listIsInternalEven_of_length_le_two (by simp),
      fun _ ↦ listIsInternalEven_of_length_le_two (by simp)⟩
  · simp only [List.cons_append, listIsInternalEven_cons_append_singleton]
private lemma listIsInternalEven_append_pair_iff_of_ne_nil {init : List ℕ} (hne : init ≠ [])
    (p z : ℕ) :
    ListIsInternalEven (init ++ [p, z]) ↔ ListIsInternalEven (init ++ [p]) ∧ Even p := by
  rcases init with _ | ⟨a, mid⟩
  · exact absurd rfl hne
  · rw [show a :: mid ++ [p, z] = a :: ((mid ++ [p]) ++ [z]) by simp,
      show a :: mid ++ [p] = a :: (mid ++ [p]) by simp,
      listIsInternalEven_cons_append_singleton, listIsInternalEven_cons_append_singleton]
    exact ⟨fun h ↦ ⟨fun x hx ↦ h x (List.mem_append_left _ hx),
        h p (List.mem_append_right _ (List.mem_singleton_self p))⟩,
      fun ⟨hm, hp⟩ x hx ↦ (List.mem_append.mp hx).elim (hm x)
        (fun h ↦ List.mem_singleton.mp h ▸ hp)⟩
private lemma listIsInternalEven_append_pair_of_even {init : List ℕ} {p z : ℕ}
    (h : ListIsInternalEven (init ++ [p])) (hp : Even p) :
    ListIsInternalEven (init ++ [p, z]) := by
  rcases init with _ | ⟨a, mid⟩
  · exact listIsInternalEven_of_length_le_two (by simp)
  · exact (listIsInternalEven_append_pair_iff_of_ne_nil (List.cons_ne_nil a mid) p z).mpr ⟨h, hp⟩

/-- The finite set $\mathcal{D}_n$ of internal-even compositions of `n`. -/
def internalEvenCompositions (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter IsInternalEven
/-- Unfolding equation for `internalEvenCompositions`. -/
theorem internalEvenCompositions_def (n : ℕ) :
    internalEvenCompositions n = Finset.univ.filter IsInternalEven := rfl
/-- Membership characterization for `internalEvenCompositions n`. -/
@[simp, grind =] theorem mem_internalEvenCompositions_iff {n : ℕ} (π : Composition n) :
    π ∈ internalEvenCompositions n ↔ IsInternalEven π := by simp [internalEvenCompositions]

private lemma internalEvenCompositions_eq_univ_of_le_two {n : ℕ} (hn : n ≤ 2) :
    internalEvenCompositions n = Finset.univ := by
  ext π; simp only [mem_internalEvenCompositions_iff, Finset.mem_univ, iff_true]
  exact isInternalEven_of_length_le_two (le_trans π.length_le hn)
private lemma blocks_eq_singleton_of_len_one {m : ℕ} {π : Composition m} (h : π.length = 1) :
    π.blocks = [m] := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
  have hsum := π.blocks_sum; rw [ha, List.sum_singleton] at hsum; rw [ha, hsum]
private lemma blocks_of_len_three {m : ℕ} {π : Composition m} (h : π.length = 3) :
    ∃ a b c, π.blocks = [a, b, c] := by
  have hb : π.blocks.length = 3 := h
  refine ⟨π.blocks[0], π.blocks[1], π.blocks[2],
    List.ext_getElem (by simp [hb]) fun i hi _ ↦ ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
private lemma blocks_of_len_four {m : ℕ} {π : Composition m} (h : π.length = 4) :
    ∃ a b c e, π.blocks = [a, b, c, e] := by
  have hb : π.blocks.length = 4 := h
  refine ⟨π.blocks[0], π.blocks[1], π.blocks[2], π.blocks[3],
    List.ext_getElem (by simp [hb]) fun i hi _ ↦ ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

/-- The number $d(n) = |\mathcal{D}_n|$ of internal-even compositions of `n`. -/
def d (n : ℕ) : ℕ := (internalEvenCompositions n).card
/-- Unfolding equation for `d`. -/
theorem d_def (n : ℕ) : d n = (internalEvenCompositions n).card := rfl
/-- Initial value $d(0) = 1$, counting the empty composition. -/
@[simp, grind =] theorem d_zero : d 0 = 1 := by
  rw [d_def, internalEvenCompositions_eq_univ_of_le_two (by omega), Finset.card_univ,
    composition_card]; rfl
/-- Initial value $d(1) = 1$. -/
@[simp, grind =] theorem d_one : d 1 = 1 := by
  rw [d_def, internalEvenCompositions_eq_univ_of_le_two (by omega), Finset.card_univ,
    composition_card]; rfl
/-- Small value $d(2) = 2$. -/
theorem d_two : d 2 = 2 := by
  rw [d_def, internalEvenCompositions_eq_univ_of_le_two (by omega), Finset.card_univ,
    composition_card]; rfl
/-- Small value $d(3) = 3$: every composition of `3` except `(1, 1, 1)` is internal-even. -/
theorem d_three : d 3 = 3 := by
  have herase : internalEvenCompositions 3 = Finset.univ.erase (Composition.ones 3) := by
    ext π; simp only [mem_internalEvenCompositions_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h h1 ↦ ?_, fun hne ↦ ?_⟩
    · subst h1; have hev := h 1 (by simp) (by omega) (by simp); simp [Composition.ones] at hev
    · by_contra hnot; rw [isInternalEven_iff_length_le_two_or] at hnot; push Not at hnot
      obtain ⟨a, b, c, h1⟩ := blocks_of_len_three (π := π) (by have := π.length_le; omega)
      have := π.one_le_blocks (by simp [h1] : a ∈ π.blocks)
      have := π.one_le_blocks (by simp [h1] : b ∈ π.blocks)
      have := π.one_le_blocks (by simp [h1] : c ∈ π.blocks)
      have hsum : a + (b + c) = 3 := by simpa [h1] using π.blocks_sum
      have hvals : a = 1 ∧ b = 1 ∧ c = 1 := by omega
      exact hne (Composition.ext (by simp [h1, hvals.1, hvals.2.1, hvals.2.2, Composition.ones]))
  rw [d_def, herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    composition_card]; rfl
/-- Small value $d(4) = 5$: out of the $8$ compositions of `4`, only `(1, 1, 1, 1)`, `(1, 1, 2)`,
and `(2, 1, 1)` have an odd internal part. -/
theorem d_four : d 4 = 5 := by
  let c1 : Composition 4 := mkComposition [1, 1, 1, 1] (by decide) (by decide)
  let c2 : Composition 4 := mkComposition [1, 1, 2] (by decide) (by decide)
  let c3 : Composition 4 := mkComposition [2, 1, 1] (by decide) (by decide)
  have hcompl : internalEvenCompositions 4 = Finset.univ \ {c1, c2, c3} := by
    ext π; simp only [mem_internalEvenCompositions_iff, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h hmem ↦ ?_, fun hnot ↦ ?_⟩
    · rcases hmem with rfl | rfl | rfl
      · have hev := h 1 (by simp [c1]) (by omega) (by simp [c1]); simp [c1] at hev
      · have hev := h 1 (by simp [c2]) (by omega) (by simp [c2]); simp [c2] at hev
      · have hev := h 1 (by simp [c3]) (by omega) (by simp [c3]); simp [c3] at hev
    · by_contra hni; rw [isInternalEven_iff_length_le_two_or] at hni; push Not at hni
      obtain ⟨i, hi, hi0, hi1, hodd⟩ := hni.2 (by omega)
      have hle4 : π.length ≤ 4 := π.length_le
      rcases (show π.length = 3 ∨ π.length = 4 by omega) with hlen3 | hlen4
      · obtain ⟨a, b, c, hb⟩ := blocks_of_len_three hlen3
        have := π.one_le_blocks (by simp [hb] : a ∈ π.blocks)
        have := π.one_le_blocks (by simp [hb] : b ∈ π.blocks)
        have := π.one_le_blocks (by simp [hb] : c ∈ π.blocks)
        have hsum : a + (b + c) = 4 := by simpa [hb] using π.blocks_sum
        have hi_eq : i = 1 := by omega
        subst hi_eq
        have hnb : ¬ Even b := by simpa [hb] using hodd
        have hb_eq : b = 1 :=
          (show b = 1 ∨ b = 2 by omega).elim id fun h2 ↦ absurd (h2 ▸ by decide) hnb
        subst hb_eq
        rcases (show (a = 1 ∧ c = 2) ∨ (a = 2 ∧ c = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot (Or.inr (Or.inl (Composition.ext (by simp [hb, c2]))))
        · exact hnot (Or.inr (Or.inr (Composition.ext (by simp [hb, c3]))))
      · obtain ⟨a, b, c, e, hb⟩ := blocks_of_len_four hlen4
        have := π.one_le_blocks (by simp [hb] : a ∈ π.blocks)
        have := π.one_le_blocks (by simp [hb] : b ∈ π.blocks)
        have := π.one_le_blocks (by simp [hb] : c ∈ π.blocks)
        have := π.one_le_blocks (by simp [hb] : e ∈ π.blocks)
        have hsum : a + (b + (c + e)) = 4 := by simpa [hb] using π.blocks_sum
        have hvals : a = 1 ∧ b = 1 ∧ c = 1 ∧ e = 1 := by omega
        exact hnot (Or.inl (Composition.ext
          (by simp [hb, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2, c1])))
  have hne12 : c1 ≠ c2 := fun h ↦ by have := congr_arg Composition.blocks h; simp [c1, c2] at this
  have hne13 : c1 ≠ c3 := fun h ↦ by have := congr_arg Composition.blocks h; simp [c1, c3] at this
  have hne23 : c2 ≠ c3 := fun h ↦ by have := congr_arg Composition.blocks h; simp [c2, c3] at this
  have hcard3 : ({c1, c2, c3} : Finset (Composition 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  rw [d_def, hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    composition_card, hcard3]; rfl
/-- For every `n`, the set of internal-even compositions of `n` is nonempty (`0 < d n`). -/
theorem d_pos (n : ℕ) : 0 < d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [d_def, Finset.card_pos]
    exact ⟨Composition.single n (Nat.pos_of_ne_zero hn),
      (mem_internalEvenCompositions_iff _).mpr (isInternalEven_of_length_le_two (by simp))⟩

/-! ### Combinatorial decompositions and proof of the fourth-order recurrence -/
private lemma blocks_ne_nil_of_pos {m : ℕ} (hm : 1 ≤ m) (π : Composition m) : π.blocks ≠ [] :=
  List.ne_nil_of_length_pos (π.length_pos_of_pos hm)
private lemma dropLast_ne_nil_of_len {m : ℕ} {π : Composition m} (h2 : 2 ≤ π.length) :
    π.blocks.dropLast ≠ [] :=
  List.ne_nil_of_length_pos (by rw [List.length_dropLast, Composition.blocks_length]; omega)
private lemma getLast?_append_pair (l : List ℕ) (a b : ℕ) : (l ++ [a, b]).getLast? = some b := by
  rw [show l ++ [a, b] = (l ++ [a]) ++ [b] by simp, List.getLast?_concat]
private lemma dropLast_append_pair (l : List ℕ) (a b : ℕ) : (l ++ [a, b]).dropLast = l ++ [a] := by
  rw [show l ++ [a, b] = (l ++ [a]) ++ [b] by simp, List.dropLast_concat]
private lemma cons_append_dropLast (a p : ℕ) (mid : List ℕ) :
    (a :: (mid ++ [p])).dropLast = a :: mid := by rw [← List.cons_append, List.dropLast_concat]
private lemma eq_dropLast_dropLast_append_pair {m : ℕ} {π : Composition m} (hl : 2 ≤ π.length) :
    π.blocks = π.blocks.dropLast.dropLast ++
      [π.blocks.dropLast.getLast (dropLast_ne_nil_of_len hl),
       π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hl))] := by
  have hne : π.blocks ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hl)
  have hdl : π.blocks.dropLast ≠ [] := dropLast_ne_nil_of_len hl
  conv_lhs => rw [← List.dropLast_append_getLast hne, ← List.dropLast_append_getLast hdl]
  simp [List.append_assoc]
private lemma sum_dropLast_add_getLast {m : ℕ} (hm : 1 ≤ m) (π : Composition m) :
    π.blocks.dropLast.sum + π.blocks.getLast (blocks_ne_nil_of_pos hm π) = m := by
  have hsum : (π.blocks.dropLast ++ [π.blocks.getLast (blocks_ne_nil_of_pos hm π)]).sum = m := by
    rw [List.dropLast_append_getLast]; exact π.blocks_sum
  simpa using hsum
private lemma sum_dropLast_dropLast {m : ℕ} {π : Composition m} (h2 : 2 ≤ π.length) :
    π.blocks.dropLast.dropLast.sum + π.blocks.dropLast.getLast (dropLast_ne_nil_of_len h2) +
      π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h2)) = m := by
  have hsum : (π.blocks.dropLast.dropLast ++
      [π.blocks.dropLast.getLast (dropLast_ne_nil_of_len h2),
       π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h2))]).sum = m := by
    rw [← eq_dropLast_dropLast_append_pair h2]; exact π.blocks_sum
  simp only [List.sum_append, List.sum_cons, List.sum_nil] at hsum; omega
private def mkCompAppendSingleton {m : ℕ} (init : List ℕ) (a : ℕ)
    (hinit : ∀ b ∈ init, 0 < b) (ha : 0 < a) (hsum : init.sum + a = m) : Composition m :=
  mkComposition (init ++ [a])
    (fun b hb ↦ (List.mem_append.mp hb).elim (hinit b) (fun h ↦ List.mem_singleton.mp h ▸ ha))
    (by simp [hsum])
private def mkCompAppendPair {m : ℕ} (init : List ℕ) (a c : ℕ)
    (hinit : ∀ b ∈ init, 0 < b) (ha : 0 < a) (hc : 0 < c)
    (hsum : init.sum + a + c = m) : Composition m :=
  mkComposition (init ++ [a, c])
    (fun b hb ↦ by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with h1 | rfl | rfl
      · exact hinit b h1
      · exact ha
      · exact hc)
    (by simp only [List.sum_append, List.sum_cons, List.sum_nil]; omega)

private def incLastComp {m : ℕ} (hm : 1 ≤ m) (ρ : Composition m) : Composition (m + 1) :=
  let hne := blocks_ne_nil_of_pos hm ρ
  mkCompAppendSingleton ρ.blocks.dropLast (ρ.blocks.getLast hne + 1)
    (fun _ hb ↦ ρ.blocks_pos (List.dropLast_subset _ hb)) (by omega)
    (by have := sum_dropLast_add_getLast hm ρ; omega)
private lemma incLastComp_inj {m : ℕ} (hm : 1 ≤ m) : Function.Injective (incLastComp hm) := by
  intro ρ₁ ρ₂ h
  have hb := congr_arg Composition.blocks h
  simp only [incLastComp, mkCompAppendSingleton, blocks_mkComposition] at hb
  obtain ⟨hd, hl⟩ := List.append_inj' hb rfl
  simp only [List.cons.injEq, and_true] at hl
  ext1
  rw [← List.dropLast_append_getLast (blocks_ne_nil_of_pos hm ρ₁),
    ← List.dropLast_append_getLast (blocks_ne_nil_of_pos hm ρ₂), hd, Nat.add_right_cancel hl]

/-- For `2 ≤ n`, adding `1` to the final part bijects `internalEvenCompositions (n - 1)` onto the
subset of `π ∈ internalEvenCompositions n` whose final part is strictly greater than `1`. -/
theorem card_internalEvenCompositions_last_gt_one {n : ℕ} (hn : 2 ≤ n) :
    ((internalEvenCompositions n).filter fun π ↦
      1 < π.blocks.getLast (List.ne_nil_of_length_pos (π.length_pos_of_pos (by omega)))).card =
      d (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [Nat.add_sub_cancel, d_def, eq_comm]
  refine Finset.card_bij (fun ρ _ ↦ incLastComp hm ρ) ?_ (fun _ _ _ _ h ↦ incLastComp_inj hm h) ?_
  · intro ρ hρ
    rw [mem_internalEvenCompositions_iff, isInternalEven_iff_blocks] at hρ
    rw [Finset.mem_filter, mem_internalEvenCompositions_iff, isInternalEven_iff_blocks]
    let hne := blocks_ne_nil_of_pos hm ρ
    refine ⟨?_, ?_⟩
    · simp only [incLastComp, mkCompAppendSingleton, blocks_mkComposition]
      rw [listIsInternalEven_append_singleton_iff _ _ (ρ.blocks.getLast hne),
        List.dropLast_append_getLast]
      exact hρ
    · have hpos : 1 ≤ ρ.blocks.getLast hne := ρ.one_le_blocks (List.getLast_mem _)
      have hlast : (incLastComp hm ρ).blocks.getLast
          (List.ne_nil_of_length_pos ((incLastComp hm ρ).length_pos_of_pos (by omega))) =
          ρ.blocks.getLast hne + 1 := by simp [incLastComp, mkCompAppendSingleton]
      omega
  · intro π hπ
    rw [Finset.mem_filter, mem_internalEvenCompositions_iff, isInternalEven_iff_blocks] at hπ
    let hne := List.ne_nil_of_length_pos (π.length_pos_of_pos (by omega))
    let w := π.blocks.getLast hne
    have hw : 1 < w := hπ.2
    let ρ : Composition m := mkCompAppendSingleton π.blocks.dropLast (w - 1)
      (fun _ hb ↦ π.blocks_pos (List.dropLast_subset _ hb)) (by omega)
      (by have := sum_dropLast_add_getLast (by omega) π; change _ + w = _ at this; omega)
    refine ⟨ρ, ?_, ?_⟩
    · rw [mem_internalEvenCompositions_iff, isInternalEven_iff_blocks]
      simp only [ρ, mkCompAppendSingleton, blocks_mkComposition]
      rw [listIsInternalEven_append_singleton_iff _ _ w, List.dropLast_append_getLast]
      exact hπ.1
    · ext1
      simp only [incLastComp, ρ, mkCompAppendSingleton, blocks_mkComposition, List.dropLast_concat,
        List.getLast_append_singleton, show w - 1 + 1 = w by omega]
      exact List.dropLast_append_getLast hne

/-- Sharpness at `n = 1` for `card_internalEvenCompositions_last_gt_one`: the unique composition
`(1)` of `1` has final part `1`, whereas `d 0 = 1`. -/
theorem card_internalEvenCompositions_last_gt_one_one :
    ((internalEvenCompositions 1).filter fun π ↦
      1 < π.blocks.getLast (List.ne_nil_of_length_pos (π.length_pos_of_pos (by omega)))).card =
      0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro π _
  have := π.blocks_le (List.getLast_mem
    (List.ne_nil_of_length_pos (π.length_pos_of_pos (by omega))))
  omega

/-- Monotonicity of $d(n) = |\mathcal{D}_n|$ across all nonnegative integers. -/
theorem d_mono : Monotone d := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases n with _ | m
  · simp
  · change d (m + 1) ≤ d (m + 2)
    have h := card_internalEvenCompositions_last_gt_one (n := m + 2) (by omega)
    have hle := Finset.card_filter_le (internalEvenCompositions (m + 2)) fun π ↦
      1 < π.blocks.getLast (List.ne_nil_of_length_pos (π.length_pos_of_pos (by omega)))
    rw [h, show m + 2 - 1 = m + 1 by omega, ← d_def] at hle; exact hle

/-- For `2 ≤ n`, the number of internal-even compositions of `n` ending in `1` equals
`d n - d (n - 1)`. -/
theorem card_internalEvenCompositions_last_eq_one_sub {n : ℕ} (hn : 2 ≤ n) :
    ((internalEvenCompositions n).filter fun π ↦ π.blocks.getLast? = some 1).card =
      d n - d (n - 1) := by
  let P : Composition n → Prop := fun π ↦
    1 < π.blocks.getLast (List.ne_nil_of_length_pos (π.length_pos_of_pos (by omega)))
  have hpart : ((internalEvenCompositions n).filter P).card +
      ((internalEvenCompositions n).filter fun π ↦ ¬ P π).card = d n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1), d_def]
    congr 1; ext π; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hneg : ((internalEvenCompositions n).filter fun π ↦ ¬ P π) =
      (internalEvenCompositions n).filter fun π ↦ π.blocks.getLast? = some 1 := by
    ext π; simp only [Finset.mem_filter, P]; refine and_congr_right fun _ ↦ ?_
    let hne := List.ne_nil_of_length_pos (π.length_pos_of_pos (by omega))
    have := π.one_le_blocks (List.getLast_mem hne)
    rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq]; omega
  rw [card_internalEvenCompositions_last_gt_one hn, hneg] at hpart; omega

private lemma length_ge_two_of_getLast?_eq_one {m : ℕ} (hm : 2 ≤ m) {ρ : Composition m}
    (h1 : ρ.blocks.getLast? = some 1) : 2 ≤ ρ.length := by
  by_contra hlt
  have hpos := ρ.length_pos_of_pos (by omega)
  have hb := blocks_eq_singleton_of_len_one (π := ρ) (by omega)
  simp [hb] at h1; omega
private def opInsertTwoBeforeLast {m : ℕ} (hm : 2 ≤ m) (ρ : Composition m) :
    Composition (m + 2) :=
  let hne := blocks_ne_nil_of_pos (by omega) ρ
  mkCompAppendPair ρ.blocks.dropLast 2 (ρ.blocks.getLast hne)
    (fun _ hb ↦ ρ.blocks_pos (List.dropLast_subset _ hb)) (by omega)
    (ρ.blocks_pos (List.getLast_mem hne))
    (by have := sum_dropLast_add_getLast (by omega) ρ; omega)
private def opAddTwoPenult {m : ℕ} (hm : 2 ≤ m) (ρ : Composition m) : Composition (m + 2) :=
  if h2 : 2 ≤ ρ.length then
    let hne : ρ.blocks ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h2)
    let hdl : ρ.blocks.dropLast ≠ [] := dropLast_ne_nil_of_len h2
    mkCompAppendPair ρ.blocks.dropLast.dropLast (ρ.blocks.dropLast.getLast hdl + 2)
      (ρ.blocks.getLast hne)
      (fun _ hb ↦ ρ.blocks_pos (List.dropLast_subset _ (List.dropLast_subset _ hb))) (by omega)
      (ρ.blocks_pos (List.getLast_mem hne)) (by have := sum_dropLast_dropLast h2; omega)
  else Composition.single (m + 2) (by omega)

/-- For `4 ≤ n`, the subset of `internalEvenCompositions n` with final part `1` has cardinality
`2 * (d (n - 2) - d (n - 3))`, realized by either inserting `2` immediately before the terminal `1`
or adding `2` to the penultimate part of a member of `internalEvenCompositions (n - 2)` ending in
`1`. -/
theorem card_internalEvenCompositions_last_eq_one {n : ℕ} (hn : 4 ≤ n) :
    ((internalEvenCompositions n).filter fun π ↦ π.blocks.getLast? = some 1).card =
      2 * (d (n - 2) - d (n - 3)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 2 ≤ m := by omega
  let S : ∀ k, Finset (Composition k) := fun k ↦
    (internalEvenCompositions k).filter fun π ↦ π.blocks.getLast? = some 1
  change (S (m + 2)).card = 2 * (d (m + 2 - 2) - d (m + 2 - 3))
  rw [show m + 2 - 2 = m by omega, show m + 2 - 3 = m - 1 by omega,
    ← card_internalEvenCompositions_last_eq_one_sub hm]
  change (S (m + 2)).card = 2 * (S m).card
  have himg1_sub : (S m).image (opInsertTwoBeforeLast hm) ⊆ S (m + 2) := by
    intro π hπ; obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hπ
    rw [Finset.mem_filter, mem_internalEvenCompositions_iff, isInternalEven_iff_blocks] at hρ ⊢
    let hne := blocks_ne_nil_of_pos (by omega) ρ
    have hlast1 : ρ.blocks.getLast hne = 1 := by
      simpa [List.getLast?_eq_getLast_of_ne_nil hne] using hρ.2
    refine ⟨?_, by simp only [opInsertTwoBeforeLast, mkCompAppendPair, blocks_mkComposition,
      getLast?_append_pair, hlast1]⟩
    simp only [opInsertTwoBeforeLast, mkCompAppendPair, blocks_mkComposition]
    apply listIsInternalEven_append_pair_of_even _ (by decide)
    rw [listIsInternalEven_append_singleton_iff _ 2 (ρ.blocks.getLast hne),
      List.dropLast_append_getLast]
    exact hρ.1
  have himg2_sub : (S m).image (opAddTwoPenult hm) ⊆ S (m + 2) := by
    intro π hπ; obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hπ
    have h2 : 2 ≤ ρ.length := length_ge_two_of_getLast?_eq_one hm (Finset.mem_filter.mp hρ).2
    rw [Finset.mem_filter, mem_internalEvenCompositions_iff, isInternalEven_iff_blocks] at hρ ⊢
    let hne : ρ.blocks ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h2)
    let hdl : ρ.blocks.dropLast ≠ [] := dropLast_ne_nil_of_len h2
    have hlast1 : ρ.blocks.getLast hne = 1 := by
      simpa [List.getLast?_eq_getLast_of_ne_nil hne] using hρ.2
    refine ⟨?_, by simp only [opAddTwoPenult, dite_eq_left h2, mkCompAppendPair,
      blocks_mkComposition, getLast?_append_pair, hlast1]⟩
    simp only [opAddTwoPenult, dite_eq_left h2, mkCompAppendPair, blocks_mkComposition]
    rcases hinit : ρ.blocks.dropLast.dropLast with _ | ⟨a, mid⟩
    · exact listIsInternalEven_of_length_le_two (by simp)
    · have hρ_cat : ListIsInternalEven (a :: mid ++ [ρ.blocks.dropLast.getLast hdl,
          ρ.blocks.getLast hne]) := by
        rw [← hinit, ← eq_dropLast_dropLast_append_pair h2]; exact hρ.1
      obtain ⟨hmid, hevp⟩ := (listIsInternalEven_append_pair_iff_of_ne_nil
        (List.cons_ne_nil a mid) _ _).mp hρ_cat
      refine listIsInternalEven_append_pair_of_even ?_ (hevp.add (by decide))
      rwa [listIsInternalEven_append_singleton_iff _ _ (ρ.blocks.dropLast.getLast hdl)]
  have hinj1 : Set.InjOn (opInsertTwoBeforeLast hm) (S m) := by
    intro ρ₁ _ ρ₂ _ heq; have hb := congr_arg Composition.blocks heq
    simp only [opInsertTwoBeforeLast, mkCompAppendPair, blocks_mkComposition] at hb
    obtain ⟨hd, hl⟩ := List.append_inj' hb rfl
    simp only [List.cons.injEq, true_and, and_true] at hl
    ext1; rw [← List.dropLast_append_getLast (blocks_ne_nil_of_pos (by omega) ρ₁),
      ← List.dropLast_append_getLast (blocks_ne_nil_of_pos (by omega) ρ₂), hd, hl]
  have hinj2 : Set.InjOn (opAddTwoPenult hm) (S m) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    have h2₁ := length_ge_two_of_getLast?_eq_one hm (Finset.mem_filter.mp hρ₁).2
    have h2₂ := length_ge_two_of_getLast?_eq_one hm (Finset.mem_filter.mp hρ₂).2
    have hb := congr_arg Composition.blocks heq
    simp only [opAddTwoPenult, dite_eq_left h2₁, dite_eq_left h2₂, mkCompAppendPair,
      blocks_mkComposition] at hb
    obtain ⟨hdd, hl⟩ := List.append_inj' hb rfl; simp only [List.cons.injEq, and_true] at hl
    ext1; rw [eq_dropLast_dropLast_append_pair h2₁, eq_dropLast_dropLast_append_pair h2₂, hdd,
      Nat.add_right_cancel hl.1, hl.2]
  have hdisj : Disjoint ((S m).image (opInsertTwoBeforeLast hm))
      ((S m).image (opAddTwoPenult hm)) := by
    rw [Finset.disjoint_left]; intro π h1 h2
    obtain ⟨ρ₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨ρ₂, hρ₂, heq⟩ := Finset.mem_image.mp h2
    have h2₂ := length_ge_two_of_getLast?_eq_one hm (Finset.mem_filter.mp hρ₂).2
    let hdl₂ : ρ₂.blocks.dropLast ≠ [] := dropLast_ne_nil_of_len h2₂
    have := ρ₂.one_le_blocks (List.dropLast_subset _ (List.getLast_mem hdl₂))
    have hb := congr_arg (fun c ↦ c.blocks.dropLast.getLast?) heq
    simp only [opAddTwoPenult, dite_eq_left h2₂, opInsertTwoBeforeLast, mkCompAppendPair,
      blocks_mkComposition, dropLast_append_pair, List.getLast?_concat] at hb
    have := Option.some.inj hb; omega
  have hunion : S (m + 2) =
      (S m).image (opInsertTwoBeforeLast hm) ∪ (S m).image (opAddTwoPenult hm) := by
    refine le_antisymm (fun π hπ ↦ ?_) (Finset.union_subset himg1_sub himg2_sub)
    have hlen2 := length_ge_two_of_getLast?_eq_one (by omega) (Finset.mem_filter.mp hπ).2
    rw [Finset.mem_filter, mem_internalEvenCompositions_iff, isInternalEven_iff_blocks] at hπ
    let hne : π.blocks ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hlen2)
    let hdl : π.blocks.dropLast ≠ [] := dropLast_ne_nil_of_len hlen2
    have hlast1 : π.blocks.getLast hne = 1 := by
      simpa [List.getLast?_eq_getLast_of_ne_nil hne] using hπ.2
    let init₀ := π.blocks.dropLast.dropLast
    obtain ⟨u, hu_eq⟩ : ∃ u, π.blocks.dropLast.getLast hdl = u := ⟨_, rfl⟩
    have hu_pos : 1 ≤ u := hu_eq ▸ π.one_le_blocks (List.dropLast_subset _ (List.getLast_mem hdl))
    have hπ_blocks : π.blocks = init₀ ++ [u, 1] := by
      have hcat := eq_dropLast_dropLast_append_pair hlen2; rw [hu_eq, hlast1] at hcat; exact hcat
    have hsum_init : init₀.sum + u + 1 = m + 2 := by
      have := sum_dropLast_dropLast hlen2; rw [hu_eq, hlast1] at this; exact this
    have hu_ne_one : u ≠ 1 := by
      rintro rfl; rcases hinit : init₀ with _ | ⟨a, mid⟩
      · simp [hinit] at hsum_init; omega
      · have hπ_ev : ListIsInternalEven (a :: mid ++ [1, 1]) := by
          rw [← hinit, ← hπ_blocks]; exact hπ.1
        exact absurd ((listIsInternalEven_append_pair_iff_of_ne_nil
          (List.cons_ne_nil a mid) 1 1).mp hπ_ev).2 (by decide)
    rcases (show u = 2 ∨ 3 ≤ u by omega) with rfl | hu3
    · have hinit_ne : init₀ ≠ [] := by intro hnil; simp [hnil] at hsum_init; omega
      let ρ : Composition m := mkCompAppendSingleton init₀ 1
        (fun _ hb ↦ π.blocks_pos (List.dropLast_subset _ (List.dropLast_subset _ hb)))
        (by omega) (by omega)
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨ρ, ?_, ?_⟩))
      · rw [Finset.mem_filter, mem_internalEvenCompositions_iff, isInternalEven_iff_blocks]
        refine ⟨?_, by simp [ρ, mkCompAppendSingleton]⟩
        simp only [ρ, mkCompAppendSingleton, blocks_mkComposition]
        have hπ_ev : ListIsInternalEven (init₀ ++ [2, 1]) := by rw [← hπ_blocks]; exact hπ.1
        have h2 := ((listIsInternalEven_append_pair_iff_of_ne_nil hinit_ne 2 1).mp hπ_ev).1
        rwa [listIsInternalEven_append_singleton_iff _ 1 2]
      · ext1; simp [opInsertTwoBeforeLast, mkCompAppendPair, ρ, mkCompAppendSingleton, hπ_blocks]
    · let ρ : Composition m := mkCompAppendPair init₀ (u - 2) 1
        (fun _ hb ↦ π.blocks_pos (List.dropLast_subset _ (List.dropLast_subset _ hb)))
        (by omega) (by omega) (by omega)
      have hρ2 : 2 ≤ ρ.length := by simp [ρ, mkCompAppendPair]
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨ρ, ?_, ?_⟩))
      · rw [Finset.mem_filter, mem_internalEvenCompositions_iff, isInternalEven_iff_blocks]
        refine ⟨?_, by simp [ρ, mkCompAppendPair]⟩
        simp only [ρ, mkCompAppendPair, blocks_mkComposition]
        rcases hinit : init₀ with _ | ⟨a, mid⟩
        · exact listIsInternalEven_of_length_le_two (by simp)
        · have hπ_ev : ListIsInternalEven (a :: mid ++ [u, 1]) := by
            rw [← hinit, ← hπ_blocks]; exact hπ.1
          obtain ⟨hmid, hevu⟩ := (listIsInternalEven_append_pair_iff_of_ne_nil
            (List.cons_ne_nil a mid) u 1).mp hπ_ev
          refine listIsInternalEven_append_pair_of_even ?_
            (by obtain ⟨k, hk⟩ := hevu; exact ⟨k - 1, by omega⟩)
          rwa [listIsInternalEven_append_singleton_iff _ (u - 2) u]
      · ext1; rw [opAddTwoPenult, dite_eq_left hρ2]
        have hsub_u : u - 2 + 2 = u := by omega
        simp [mkCompAppendPair, ρ, hπ_blocks, hsub_u]
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2, two_mul]

/-- Fourth-order linear recurrence $d(n) = d(n - 1) + 2 d(n - 2) - 2 d(n - 3)$ in `ℤ` for
`4 ≤ n`, proved combinatorially by partitioning $\mathcal{D}_n$ by whether the last part exceeds
`1` or equals `1`. -/
theorem d_rec_four_int {n : ℕ} (hn : 4 ≤ n) :
    (d n : ℤ) = d (n - 1) + 2 * d (n - 2) - 2 * d (n - 3) := by
  have := card_internalEvenCompositions_last_eq_one_sub (n := n) (by omega)
  have := card_internalEvenCompositions_last_eq_one hn
  have : d (n - 1) ≤ d n := d_mono (by omega)
  have : d (n - 3) ≤ d (n - 2) := d_mono (by omega)
  omega

/-- Fourth-order linear recurrence $d(n) = d(n - 1) + 2 d(n - 2) - 2 d(n - 3)$ in `ℕ` for
`4 ≤ n`. -/
theorem d_rec_four {n : ℕ} (hn : 4 ≤ n) :
    d n = d (n - 1) + 2 * d (n - 2) - 2 * d (n - 3) := by
  have := d_rec_four_int hn; have : d (n - 3) ≤ d (n - 2) := d_mono (by omega); omega

/-- Sharpness at `n = 3` for `d_rec_four`: $d(3) = 3 \ne 2 = d(2) + 2 d(1) - 2 d(0)$. -/
theorem d_three_ne_rec_four : d 3 ≠ d 2 + 2 * d 1 - 2 * d 0 := by
  rw [d_three, d_two, d_one, d_zero]; decide

/-! ### Combinatorial proof of $d(n) = 2 d(n - 2) + 1$ for $n \ge 3$ -/
private def opReplaceLastAddTwo {m : ℕ} (hm : 1 ≤ m) (ρ : Composition m) : Composition (m + 2) :=
  let hne := blocks_ne_nil_of_pos hm ρ
  mkCompAppendSingleton ρ.blocks.dropLast (ρ.blocks.getLast hne + 2)
    (fun _ hb ↦ ρ.blocks_pos (List.dropLast_subset _ hb)) (by omega)
    (by have := sum_dropLast_add_getLast hm ρ; omega)
private def opParityExtend {m : ℕ} (hm : 1 ≤ m) (ρ : Composition m) : Composition (m + 2) :=
  let hne := blocks_ne_nil_of_pos hm ρ
  let z := ρ.blocks.getLast hne
  if Even z then
    mkCompAppendPair ρ.blocks.dropLast z 2 (fun _ hb ↦ ρ.blocks_pos (List.dropLast_subset _ hb))
      (ρ.blocks_pos (List.getLast_mem hne)) (by omega)
      (by have := sum_dropLast_add_getLast hm ρ; omega)
  else
    mkCompAppendPair ρ.blocks.dropLast (z + 1) 1
      (fun _ hb ↦ ρ.blocks_pos (List.dropLast_subset _ hb)) (by omega) (by omega)
      (by have := sum_dropLast_add_getLast hm ρ; omega)
private def missedTwoPartComp {m : ℕ} (hm : 1 ≤ m) : Composition (m + 2) :=
  if Even m then mkCompAppendPair [] (m + 1) 1 (by simp) (by omega) (by omega) (by simp)
  else mkCompAppendPair [] m 2 (by simp) hm (by omega) (by simp)

/-- Combinatorial recurrence $d(n) = 2 d(n - 2) + 1$ for `3 ≤ n`: applying the two parity-guided
final-part operations to each `ρ ∈ internalEvenCompositions (n - 2)` produces every composition in
`internalEvenCompositions n` uniquely except `(n - 1, 1)` when `n` is even and `(n - 2, 2)` when
`n` is odd. -/
theorem d_rec_three {n : ℕ} (hn : 3 ≤ n) : d n = 2 * d (n - 2) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [Nat.add_sub_cancel, d_def, d_def]
  let D := internalEvenCompositions
  change (D (m + 2)).card = 2 * (D m).card + 1
  have himgA : (D m).image (opReplaceLastAddTwo hm) ⊆ D (m + 2) := by
    intro π hπ; obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hπ
    rw [mem_internalEvenCompositions_iff, isInternalEven_iff_blocks] at hρ ⊢
    simp only [opReplaceLastAddTwo, mkCompAppendSingleton, blocks_mkComposition]
    rw [listIsInternalEven_append_singleton_iff _ _ (ρ.blocks.getLast (blocks_ne_nil_of_pos hm ρ)),
      List.dropLast_append_getLast]
    exact hρ
  have himgB : (D m).image (opParityExtend hm) ⊆ D (m + 2) := by
    intro π hπ; obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hπ
    rw [mem_internalEvenCompositions_iff, isInternalEven_iff_blocks] at hρ ⊢
    let hne := blocks_ne_nil_of_pos hm ρ; let z := ρ.blocks.getLast hne
    have hρ_cat : ListIsInternalEven (ρ.blocks.dropLast ++ [z]) := by
      rw [List.dropLast_append_getLast]; exact hρ
    simp only [opParityExtend]; split_ifs with hevz
    · simp only [mkCompAppendPair, blocks_mkComposition]
      exact listIsInternalEven_append_pair_of_even hρ_cat hevz
    · simp only [mkCompAppendPair, blocks_mkComposition]
      refine listIsInternalEven_append_pair_of_even ?_ (Nat.not_even_iff_odd.mp hevz).add_one
      rwa [listIsInternalEven_append_singleton_iff _ (z + 1) z]
  have hmiss_mem : missedTwoPartComp hm ∈ D (m + 2) := by
    rw [mem_internalEvenCompositions_iff]; refine isInternalEven_of_length_le_two ?_
    unfold missedTwoPartComp; split_ifs <;> simp [mkCompAppendPair]
  have hinjA : Set.InjOn (opReplaceLastAddTwo hm) (D m) := by
    intro ρ₁ _ ρ₂ _ heq; have hb := congr_arg Composition.blocks heq
    simp only [opReplaceLastAddTwo, mkCompAppendSingleton, blocks_mkComposition] at hb
    obtain ⟨hd, hl⟩ := List.append_inj' hb rfl; simp only [List.cons.injEq, and_true] at hl
    ext1; rw [← List.dropLast_append_getLast (blocks_ne_nil_of_pos hm ρ₁),
      ← List.dropLast_append_getLast (blocks_ne_nil_of_pos hm ρ₂), hd, Nat.add_right_cancel hl]
  have hinjB : Set.InjOn (opParityExtend hm) (D m) := by
    intro ρ₁ _ ρ₂ _ heq; have hb := congr_arg Composition.blocks heq
    let hne₁ := blocks_ne_nil_of_pos hm ρ₁; let hne₂ := blocks_ne_nil_of_pos hm ρ₂
    simp only [opParityExtend] at hb
    split_ifs at hb with hev₁ hev₂ hev₂ <;>
      simp only [mkCompAppendPair, blocks_mkComposition] at hb <;>
      obtain ⟨hd, hl⟩ := List.append_inj' hb rfl
    · simp only [List.cons.injEq, and_true] at hl
      ext1; rw [← List.dropLast_append_getLast hne₁, ← List.dropLast_append_getLast hne₂, hd, hl]
    · simp at hl
    · simp at hl
    · simp only [List.cons.injEq, and_true] at hl
      ext1; rw [← List.dropLast_append_getLast hne₁, ← List.dropLast_append_getLast hne₂, hd,
        Nat.add_right_cancel hl]
  have hlastA : ∀ ρ, ∃ w, (opReplaceLastAddTwo hm ρ).blocks.getLast? = some w ∧ 3 ≤ w := fun ρ ↦ by
    let hne := blocks_ne_nil_of_pos hm ρ
    refine ⟨ρ.blocks.getLast hne + 2, by simp [opReplaceLastAddTwo, mkCompAppendSingleton], ?_⟩
    have := ρ.one_le_blocks (List.getLast_mem hne); omega
  have hlastB : ∀ ρ, ∃ w, (opParityExtend hm ρ).blocks.getLast? = some w ∧ w ≤ 2 := fun ρ ↦ by
    simp only [opParityExtend]; split_ifs
    · exact ⟨2, by simp [mkCompAppendPair], le_rfl⟩
    · exact ⟨1, by simp [mkCompAppendPair], by omega⟩
  have hdisjAB : Disjoint ((D m).image (opReplaceLastAddTwo hm))
      ((D m).image (opParityExtend hm)) := by
    rw [Finset.disjoint_left]; intro π hA hB
    obtain ⟨ρ₁, _, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨ρ₂, _, heq⟩ := Finset.mem_image.mp hB
    obtain ⟨w₁, hw₁, _⟩ := hlastA ρ₁; obtain ⟨w₂, hw₂, _⟩ := hlastB ρ₂
    rw [heq, hw₁, Option.some.injEq] at hw₂; omega
  have hmiss_notA : missedTwoPartComp hm ∉ (D m).image (opReplaceLastAddTwo hm) := by
    intro hA; obtain ⟨ρ, _, heq⟩ := Finset.mem_image.mp hA; obtain ⟨w, hw, _⟩ := hlastA ρ
    have hm_last : ∃ v, (missedTwoPartComp hm).blocks.getLast? = some v ∧ v ≤ 2 := by
      unfold missedTwoPartComp; split_ifs
      · exact ⟨1, by simp [mkCompAppendPair], by omega⟩
      · exact ⟨2, by simp [mkCompAppendPair], le_rfl⟩
    obtain ⟨v, hv, _⟩ := hm_last; rw [heq, hv, Option.some.injEq] at hw; omega
  have hmiss_notB : missedTwoPartComp hm ∉ (D m).image (opParityExtend hm) := by
    intro hB; obtain ⟨ρ, _, heq⟩ := Finset.mem_image.mp hB
    have hb := congr_arg Composition.blocks heq
    simp only [opParityExtend, missedTwoPartComp] at hb
    split_ifs at hb with hevz hevm hevm <;>
      simp only [mkCompAppendPair, blocks_mkComposition] at hb <;>
      obtain ⟨_, hl⟩ := List.append_inj' hb rfl
    · simp at hl
    · simp only [List.cons.injEq, and_true] at hl; exact hevm (hl ▸ hevz)
    · simp only [List.cons.injEq, and_true] at hl
      exact hevz ((Nat.add_right_cancel hl).symm ▸ hevm)
    · simp at hl
  have hcover : D (m + 2) = insert (missedTwoPartComp hm)
      ((D m).image (opReplaceLastAddTwo hm) ∪ (D m).image (opParityExtend hm)) := by
    refine le_antisymm (fun π hπ ↦ ?_)
      (Finset.insert_subset_iff.mpr ⟨hmiss_mem, Finset.union_subset himgA himgB⟩)
    rw [mem_internalEvenCompositions_iff, isInternalEven_iff_blocks] at hπ
    let hne := blocks_ne_nil_of_pos (by omega) π
    obtain ⟨w, hw_eq⟩ : ∃ w, π.blocks.getLast hne = w := ⟨_, rfl⟩
    have hw_pos : 1 ≤ w := hw_eq ▸ π.one_le_blocks (List.getLast_mem hne)
    rcases (show 3 ≤ w ∨ w = 2 ∨ w = 1 by omega) with hw3 | rfl | rfl
    · let ρ : Composition m := mkCompAppendSingleton π.blocks.dropLast (w - 2)
        (fun _ hb ↦ π.blocks_pos (List.dropLast_subset _ hb)) (by omega)
        (by have := sum_dropLast_add_getLast (by omega) π; rw [hw_eq] at this; omega)
      refine Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨ρ, ?_, ?_⟩)))
      · rw [mem_internalEvenCompositions_iff, isInternalEven_iff_blocks]
        simp only [ρ, mkCompAppendSingleton, blocks_mkComposition]
        rw [listIsInternalEven_append_singleton_iff _ (w - 2) (π.blocks.getLast hne),
          List.dropLast_append_getLast]
        exact hπ
      · ext1
        have hw_sub : w - 2 + 2 = π.blocks.getLast hne := by omega
        simp only [opReplaceLastAddTwo, ρ, mkCompAppendSingleton, blocks_mkComposition,
          List.dropLast_concat, List.getLast_append_singleton, hw_sub]
        exact List.dropLast_append_getLast hne
    · have hlen2 : 2 ≤ π.length := by
        by_contra hlt; have hpos := π.length_pos_of_pos (by omega)
        have hb := blocks_eq_singleton_of_len_one (π := π) (by omega)
        simp [hb] at hw_eq; omega
      let hdl : π.blocks.dropLast ≠ [] := dropLast_ne_nil_of_len hlen2
      let init₀ := π.blocks.dropLast.dropLast; let p := π.blocks.dropLast.getLast hdl
      have hπ_blocks : π.blocks = init₀ ++ [p, 2] := by
        have hcat := eq_dropLast_dropLast_append_pair hlen2; rw [hw_eq] at hcat; exact hcat
      have hsum_init : init₀.sum + p + 2 = m + 2 := by
        have := sum_dropLast_dropLast hlen2; rw [hw_eq] at this; exact this
      rcases hinit : init₀ with _ | ⟨a, mid⟩
      · have hp_eq : p = m := by simp [hinit] at hsum_init; omega
        by_cases hevm : Even m
        · let ρ : Composition m := Composition.single m hm
          refine Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr
            (Finset.mem_image.mpr ⟨ρ, ?_, ?_⟩)))
          · rw [mem_internalEvenCompositions_iff]
            exact isInternalEven_of_length_le_two (by simp [ρ])
          · ext1; simp [opParityExtend, mkCompAppendPair, ρ, hevm, hπ_blocks, hinit, hp_eq]
        · refine Finset.mem_insert.mpr (Or.inl (Composition.ext ?_))
          simp [missedTwoPartComp, mkCompAppendPair, hevm, hπ_blocks, hinit, hp_eq]
      · have hπ_ev : ListIsInternalEven (a :: mid ++ [p, 2]) := by
          rw [← hinit, ← hπ_blocks]; exact hπ
        obtain ⟨hmid, hevp⟩ := (listIsInternalEven_append_pair_iff_of_ne_nil
          (List.cons_ne_nil a mid) p 2).mp hπ_ev
        let ρ : Composition m := mkCompAppendSingleton (a :: mid) p
          (fun _ hb ↦ π.blocks_pos (by rw [hπ_blocks, hinit]; exact List.mem_append_left _ hb))
          (π.blocks_pos (List.dropLast_subset _ (List.getLast_mem hdl)))
          (by simp [hinit] at hsum_init ⊢; omega)
        refine Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr
          (Finset.mem_image.mpr ⟨ρ, ?_, ?_⟩)))
        · rw [mem_internalEvenCompositions_iff, isInternalEven_iff_blocks]; exact hmid
        · ext1; simp [opParityExtend, mkCompAppendPair, ρ, mkCompAppendSingleton, hevp, hπ_blocks,
            hinit, cons_append_dropLast]
    · have hlen2 := length_ge_two_of_getLast?_eq_one (m := m + 2) (ρ := π) (by omega)
        (by simpa [List.getLast?_eq_getLast_of_ne_nil hne] using hw_eq)
      let hdl : π.blocks.dropLast ≠ [] := dropLast_ne_nil_of_len hlen2
      let init₀ := π.blocks.dropLast.dropLast; let q := π.blocks.dropLast.getLast hdl
      have hπ_blocks : π.blocks = init₀ ++ [q, 1] := by
        have hcat := eq_dropLast_dropLast_append_pair hlen2; rw [hw_eq] at hcat; exact hcat
      have hsum_init : init₀.sum + q + 1 = m + 2 := by
        have := sum_dropLast_dropLast hlen2; rw [hw_eq] at this; exact this
      rcases hinit : init₀ with _ | ⟨a, mid⟩
      · have hq_eq : q = m + 1 := by simp [hinit] at hsum_init; omega
        by_cases hevm : Even m
        · refine Finset.mem_insert.mpr (Or.inl (Composition.ext ?_))
          simp [missedTwoPartComp, mkCompAppendPair, hevm, hπ_blocks, hinit, hq_eq]
        · let ρ : Composition m := Composition.single m hm
          refine Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr
            (Finset.mem_image.mpr ⟨ρ, ?_, ?_⟩)))
          · rw [mem_internalEvenCompositions_iff]
            exact isInternalEven_of_length_le_two (by simp [ρ])
          · ext1; simp [opParityExtend, mkCompAppendPair, ρ, hevm, hπ_blocks, hinit, hq_eq]
      · have hπ_ev : ListIsInternalEven (a :: mid ++ [q, 1]) := by
          rw [← hinit, ← hπ_blocks]; exact hπ
        obtain ⟨hmid, hevq⟩ := (listIsInternalEven_append_pair_iff_of_ne_nil
          (List.cons_ne_nil a mid) q 1).mp hπ_ev
        have hq_pos : 1 ≤ q := π.one_le_blocks (List.dropLast_subset _ (List.getLast_mem hdl))
        have hq2 : 2 ≤ q := by obtain ⟨k, hk⟩ := hevq; omega
        have hnot_ev : ¬ Even (q - 1) := by
          intro hev1; obtain ⟨k₁, hk₁⟩ := hevq; obtain ⟨k₂, hk₂⟩ := hev1; omega
        let ρ : Composition m := mkCompAppendSingleton (a :: mid) (q - 1)
          (fun _ hb ↦ π.blocks_pos (by rw [hπ_blocks, hinit]; exact List.mem_append_left _ hb))
          (by omega) (by simp [hinit] at hsum_init ⊢; omega)
        refine Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr
          (Finset.mem_image.mpr ⟨ρ, ?_, ?_⟩)))
        · rw [mem_internalEvenCompositions_iff, isInternalEven_iff_blocks]
          simp only [ρ, mkCompAppendSingleton, blocks_mkComposition]
          rwa [listIsInternalEven_append_singleton_iff _ (q - 1) q]
        · ext1; simp [opParityExtend, mkCompAppendPair, ρ, mkCompAppendSingleton, hnot_ev,
            hπ_blocks, hinit, cons_append_dropLast, show q - 1 + 1 = q by omega]
  have hmiss_not : missedTwoPartComp hm ∉
      (D m).image (opReplaceLastAddTwo hm) ∪ (D m).image (opParityExtend hm) := by
    simp [Finset.mem_union, hmiss_notA, hmiss_notB]
  rw [hcover, Finset.card_insert_of_notMem hmiss_not, Finset.card_union_of_disjoint hdisjAB,
    Finset.card_image_of_injOn hinjA, Finset.card_image_of_injOn hinjB]; omega

/-- Sharpness at `n = 2` for `d_rec_three`: $d(2) = 2 \ne 3 = 2 d(0) + 1$. -/
theorem d_two_ne_two_mul_d_zero_add_one : d 2 ≠ 2 * d 0 + 1 := by rw [d_two, d_zero]; decide

/-! ### Parity-refined subsets $\mathcal{D}_n^{(e)}$, $\mathcal{D}_n^{(o)}$, and Formula (3) -/
/-- The subset $\mathcal{D}_n^{(e)}$ of internal-even compositions of `n` having at least two parts
and ending in an even part. -/
def internalEvenCompositionsEvenLast (n : ℕ) : Finset (Composition n) :=
  (internalEvenCompositions n).filter fun π ↦
    ∃ h : 2 ≤ π.length,
      Even (π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h)))
/-- Unfolding equation for `internalEvenCompositionsEvenLast`. -/
theorem internalEvenCompositionsEvenLast_def (n : ℕ) :
    internalEvenCompositionsEvenLast n =
      ((internalEvenCompositions n).filter fun π ↦
        ∃ h : 2 ≤ π.length,
          Even (π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h)))) := rfl
/-- Membership characterization for `internalEvenCompositionsEvenLast n`. -/
@[simp, grind =] theorem mem_internalEvenCompositionsEvenLast_iff {n : ℕ} (π : Composition n) :
    π ∈ internalEvenCompositionsEvenLast n ↔
      π ∈ internalEvenCompositions n ∧
        ∃ h : 2 ≤ π.length,
          Even (π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h))) := by
  rw [internalEvenCompositionsEvenLast_def, Finset.mem_filter]

/-- The subset $\mathcal{D}_n^{(o)}$ of internal-even compositions of `n` having at least two parts
and ending in an odd part. -/
def internalEvenCompositionsOddLast (n : ℕ) : Finset (Composition n) :=
  (internalEvenCompositions n).filter fun π ↦
    ∃ h : 2 ≤ π.length,
      Odd (π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h)))
/-- Unfolding equation for `internalEvenCompositionsOddLast`. -/
theorem internalEvenCompositionsOddLast_def (n : ℕ) :
    internalEvenCompositionsOddLast n =
      ((internalEvenCompositions n).filter fun π ↦
        ∃ h : 2 ≤ π.length,
          Odd (π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h)))) := rfl
/-- Membership characterization for `internalEvenCompositionsOddLast n`. -/
@[simp, grind =] theorem mem_internalEvenCompositionsOddLast_iff {n : ℕ} (π : Composition n) :
    π ∈ internalEvenCompositionsOddLast n ↔
      π ∈ internalEvenCompositions n ∧
        ∃ h : 2 ≤ π.length,
          Odd (π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h))) := by
  rw [internalEvenCompositionsOddLast_def, Finset.mem_filter]

private lemma listIsInternalEven_cons_even_last_iff (p : ℕ) {tail : List ℕ} (htail : tail ≠ []) :
    ListIsInternalEven (p :: tail) ∧ Even (tail.getLast htail) ↔ ∀ x ∈ tail, Even x := by
  induction tail using List.reverseRecOn with
  | nil => exact absurd rfl htail
  | append_singleton mid z _ =>
    rw [listIsInternalEven_cons_append_singleton, List.getLast_append_singleton]
    exact ⟨fun ⟨hm, hz⟩ x hx ↦ (List.mem_append.mp hx).elim (hm x)
        (fun h ↦ List.mem_singleton.mp h ▸ hz),
      fun h ↦ ⟨fun x hx ↦ h x (List.mem_append_left _ hx),
        h z (List.mem_append_right _ (List.mem_singleton_self z))⟩⟩
private lemma sum_map_two_mul (l : List ℕ) : (l.map (2 * ·)).sum = 2 * l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega
private lemma even_list_div_two {tail : List ℕ} (hpos : ∀ x ∈ tail, 0 < x)
    (hev : ∀ x ∈ tail, Even x) :
    (∀ y ∈ tail.map (· / 2), 0 < y) ∧ 2 * (tail.map (· / 2)).sum = tail.sum ∧
      (tail.map (· / 2)).map (2 * ·) = tail := by
  induction tail with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hev x (List.mem_cons_of_mem _ hx))
    obtain ⟨k, hk⟩ := hev a List.mem_cons_self
    have hk_pos : 0 < k := by have := hpos a List.mem_cons_self; omega
    have hdiv : a / 2 = k := by omega
    refine ⟨fun y hy ↦ ?_, ?_, ?_⟩
    · rw [List.map_cons] at hy
      exact (List.mem_cons.mp hy).elim (fun h ↦ by subst h; omega) (ih1 y)
    · simp only [List.map_cons, List.sum_cons, hdiv]; omega
    · simp only [List.map_cons, hdiv, show 2 * k = a by omega, ih3]
private lemma mem_evenLast_decomp {n : ℕ} {π : Composition n}
    (hπ : π ∈ internalEvenCompositionsEvenLast n) :
    ∃ a tail, π.blocks = a :: tail ∧ 1 ≤ a ∧ tail ≠ [] ∧ 2 ≤ tail.sum ∧ Even tail.sum ∧
      (∀ x ∈ tail, 0 < x) ∧ (∀ x ∈ tail, Even x) := by
  rw [mem_internalEvenCompositionsEvenLast_iff] at hπ
  obtain ⟨hπ_in, hlen, hlast_ev⟩ := hπ
  rw [mem_internalEvenCompositions_iff, isInternalEven_iff_blocks] at hπ_in
  have hlen' : 2 ≤ π.blocks.length := hlen
  rcases hb : π.blocks with _ | ⟨a, tail⟩
  · simp [hb] at hlen'
  · have htail_ne : tail ≠ [] := by intro hnil; simp [hb, hnil] at hlen'
    have hlast_eq : π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hlen)) =
        tail.getLast htail_ne := by simp [hb, List.getLast_cons htail_ne]
    rw [hlast_eq] at hlast_ev; rw [hb] at hπ_in
    have hall_ev := (listIsInternalEven_cons_even_last_iff a htail_ne).mp ⟨hπ_in, hlast_ev⟩
    have hall_pos : ∀ x ∈ tail, 0 < x := fun x hx ↦
      π.blocks_pos (by rw [hb]; exact List.mem_cons_of_mem _ hx)
    obtain ⟨_, hd_sum, _⟩ := even_list_div_two hall_pos hall_ev
    have htsum_ge2 : 2 ≤ tail.sum := by
      rcases tail with _ | ⟨b, _⟩
      · exact absurd rfl htail_ne
      · obtain ⟨k, hk⟩ := hall_ev b List.mem_cons_self
        have := hall_pos b List.mem_cons_self; simp only [List.sum_cons]; omega
    exact ⟨a, tail, rfl, π.one_le_blocks (by simp [hb]), htail_ne, htsum_ge2,
      ⟨(tail.map (· / 2)).sum, by omega⟩, hall_pos, hall_ev⟩

/-- For `n < 3`, no internal-even composition of `n` has at least two parts ending in an even part,
so `internalEvenCompositionsEvenLast n` is empty. -/
theorem internalEvenCompositionsEvenLast_eq_empty_of_lt_three {n : ℕ} (hn : n < 3) :
    internalEvenCompositionsEvenLast n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
  obtain ⟨a, tail, hb, _, _, _, _, _, _⟩ := mem_evenLast_decomp hπ
  have hsum := π.blocks_sum; rw [hb, List.sum_cons] at hsum; omega
/-- Vanishing of `(internalEvenCompositionsEvenLast n).card` for `n < 3`. -/
theorem card_internalEvenCompositionsEvenLast_of_lt_three {n : ℕ} (hn : n < 3) :
    (internalEvenCompositionsEvenLast n).card = 0 := by
  rw [internalEvenCompositionsEvenLast_eq_empty_of_lt_three hn, Finset.card_empty]
/-- For `n < 2`, no composition of `n` has at least two parts, so
`internalEvenCompositionsOddLast n` is empty. -/
theorem internalEvenCompositionsOddLast_eq_empty_of_lt_two {n : ℕ} (hn : n < 2) :
    internalEvenCompositionsOddLast n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
  obtain ⟨_, hlen, _⟩ := (mem_internalEvenCompositionsOddLast_iff π).mp hπ
  have := π.length_le; omega
/-- Vanishing of `(internalEvenCompositionsOddLast n).card` for `n < 2`. -/
theorem card_internalEvenCompositionsOddLast_of_lt_two {n : ℕ} (hn : n < 2) :
    (internalEvenCompositionsOddLast n).card = 0 := by
  rw [internalEvenCompositionsOddLast_eq_empty_of_lt_two hn, Finset.card_empty]

private lemma card_evenLast_firstPart_fiber {n p q : ℕ} (hpq : p + q = n) (hp : 1 ≤ p)
    (hq : 2 ≤ q) (hevq : Even q) :
    ((internalEvenCompositionsEvenLast n).filter fun π ↦ π.blocks.head? = some p).card =
      (compositions (q / 2)).card := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k := by obtain ⟨k, hk⟩ := hevq; exact ⟨k, by omega⟩
  have hk_pos : 1 ≤ k := by omega
  rw [Nat.mul_div_cancel_left k (by decide : 0 < 2), eq_comm]
  let mkDoubled : Composition k → Composition n := fun γ ↦
    mkComposition (p :: γ.blocks.map (2 * ·))
      (fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ by omega) fun htl ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp htl; have := γ.blocks_pos hx; omega)
      (by simp [sum_map_two_mul, γ.blocks_sum, hpq])
  refine Finset.card_bij (fun γ _ ↦ mkDoubled γ) ?_ ?_ ?_
  · intro γ _
    have hγ_ne : γ.blocks ≠ [] := blocks_ne_nil_of_pos hk_pos γ
    have hmap_ne : γ.blocks.map (2 * ·) ≠ [] := by simp [hγ_ne]
    have hlen : 2 ≤ (mkDoubled γ).length := by
      simp only [mkDoubled, length_mkComposition, List.length_cons, List.length_map]
      have hγ_pos : 0 < γ.blocks.length := γ.length_pos_of_pos hk_pos; omega
    rw [Finset.mem_filter, mem_internalEvenCompositionsEvenLast_iff,
      mem_internalEvenCompositions_iff, isInternalEven_iff_blocks]
    have hpair : ListIsInternalEven (p :: γ.blocks.map (2 * ·)) ∧
        Even ((γ.blocks.map (2 * ·)).getLast hmap_ne) := by
      rw [listIsInternalEven_cons_even_last_iff p hmap_ne]
      intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact ⟨y, by ring⟩
    refine ⟨⟨hpair.1, ⟨hlen, ?_⟩⟩, by simp [mkDoubled]⟩
    simp [mkDoubled, blocks_mkComposition, List.getLast_cons hmap_ne]
  · intro γ₁ _ γ₂ _ heq
    have hb := congr_arg Composition.blocks heq
    simp only [mkDoubled, blocks_mkComposition, List.cons.injEq, true_and] at hb
    ext1; exact List.map_injective_iff.mpr (fun _ _ hxy ↦ by omega) hb
  · intro π hπ
    obtain ⟨hπ_in, hhead⟩ := Finset.mem_filter.mp hπ
    obtain ⟨a, tail, hb, _, _, _, _, hall_pos, hall_ev⟩ := mem_evenLast_decomp hπ_in
    simp only [hb, List.head?_cons, Option.some.injEq] at hhead; subst a
    obtain ⟨hd_pos, hd_sum, hd_inv⟩ := even_list_div_two hall_pos hall_ev
    have htsum : tail.sum = 2 * k := by
      have hsum := π.blocks_sum; rw [hb, List.sum_cons] at hsum; omega
    let γ : Composition k := mkComposition (tail.map (· / 2)) hd_pos (by omega)
    exact ⟨γ, by simp, Composition.ext (by simp [mkDoubled, γ, hb, hd_inv])⟩

private lemma card_internalEvenCompositionsEvenLast_antidiagonal (n : ℕ) :
    (internalEvenCompositionsEvenLast n).card =
      ∑ pq ∈ Finset.antidiagonal n,
        (if 1 ≤ pq.1 then 1 else 0) *
          (if 2 ≤ pq.2 ∧ Even pq.2 then (compositions (pq.2 / 2)).card else 0) := by
  let f : Composition n → ℕ × ℕ := fun π ↦ (π.blocks.headD 0, n - π.blocks.headD 0)
  have hmaps : ∀ π ∈ internalEvenCompositionsEvenLast n, f π ∈ Finset.antidiagonal n := by
    intro π hπ; obtain ⟨a, _, hb, _, _, _, _, _, _⟩ := mem_evenLast_decomp hπ
    have := π.blocks_le (by simp [hb] : a ∈ π.blocks)
    simp only [f, hb, List.headD_cons, Finset.mem_antidiagonal]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  by_cases hcond : 1 ≤ p ∧ 2 ≤ q ∧ Even q
  · obtain ⟨hp, hq, hevq⟩ := hcond
    simp only [hp, hq, hevq, and_self, ite_true, one_mul]
    have hfib_eq : ((internalEvenCompositionsEvenLast n).filter fun π ↦ f π = (p, q)) =
        (internalEvenCompositionsEvenLast n).filter fun π ↦ π.blocks.head? = some p := by
      ext π; simp only [Finset.mem_filter]; refine and_congr_right fun hπ ↦ ?_
      obtain ⟨a, _, hb, _, _, _, _, _, _⟩ := mem_evenLast_decomp hπ
      simp only [f, hb, List.headD_cons, List.head?_cons, Prod.mk.injEq, Option.some.injEq]; omega
    rw [hfib_eq]; exact card_evenLast_firstPart_fiber hpq hp hq hevq
  · have hzero : (if 1 ≤ p then 1 else 0) *
        (if 2 ≤ q ∧ Even q then (compositions (q / 2)).card else 0) = 0 := by
      by_cases hp : 1 ≤ p
      · have hnq : ¬ (2 ≤ q ∧ Even q) := fun h ↦ hcond ⟨hp, h⟩
        simp [hp, hnq]
      · simp [hp]
    rw [hzero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π hπ hfeq
    obtain ⟨a, tail, hb, hp1, _, hq2, hqev, _, _⟩ := mem_evenLast_decomp hπ
    simp only [f, hb, List.headD_cons, Prod.mk.injEq] at hfeq; obtain ⟨rfl, hq_eq⟩ := hfeq
    have htsum : q = tail.sum := by
      have hsum := π.blocks_sum; rw [hb, List.sum_cons] at hsum; omega
    exact hcond ⟨hp1, htsum ▸ hq2, htsum ▸ hqev⟩

private lemma sum_two_pow_Icc (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, 2 ^ (k - 1) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- Explicit count for $\mathcal{D}_n^{(e)}$: for `3 ≤ n`, `internalEvenCompositionsEvenLast n`
has cardinality `2 ^ ((n - 1) / 2) - 1` (and `0` for `n < 3`, where both expressions agree). -/
theorem card_internalEvenCompositionsEvenLast (n : ℕ) :
    (internalEvenCompositionsEvenLast n).card = 2 ^ ((n - 1) / 2) - 1 := by
  rw [card_internalEvenCompositionsEvenLast_antidiagonal, ← sum_two_pow_Icc ((n - 1) / 2)]
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ ↦ (n - 2 * k, 2 * k)) ?_ ?_ ?_ ?_
  · intro k hk _; rw [Finset.mem_Icc] at hk; rw [Finset.mem_antidiagonal]; omega
  · intro k₁ _ _ k₂ _ _ heq; simp only [Prod.mk.injEq] at heq; omega
  · intro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    have hp1 : 1 ≤ p := by by_contra hp; simp [hp] at hne
    have hq : 2 ≤ q ∧ Even q := by by_contra hq; simp [hq] at hne
    obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k := by obtain ⟨k, hk⟩ := hq.2; exact ⟨k, by omega⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by positivity,
      Prod.ext (by simp; omega) (by simp)⟩
  · intro k hk _; rw [Finset.mem_Icc] at hk
    have hp : 1 ≤ n - 2 * k := by omega
    have hq : 2 ≤ 2 * k ∧ Even (2 * k) := ⟨by omega, ⟨k, by ring⟩⟩
    simp only [hp, hq, and_self, ite_true, one_mul]
    rw [Nat.mul_div_cancel_left k (by decide : 0 < 2)]
    exact (card_compositions_pos hk.1).symm

/-- Subtracting `1` from the final part of a composition in
`internalEvenCompositionsEvenLast (n + 1)` yields a bijection with
`internalEvenCompositionsOddLast n` (in particular for `2 ≤ n`). -/
theorem card_internalEvenCompositionsOddLast_eq (n : ℕ) :
    (internalEvenCompositionsOddLast n).card =
      (internalEvenCompositionsEvenLast (n + 1)).card := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [card_internalEvenCompositionsOddLast_of_lt_two (by omega),
      card_internalEvenCompositionsEvenLast_of_lt_three (by omega)]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    refine Finset.card_bij (fun ρ _ ↦ incLastComp hn1 ρ) ?_
      (fun _ _ _ _ h ↦ incLastComp_inj hn1 h) ?_
    · intro ρ hρ
      rw [mem_internalEvenCompositionsOddLast_iff, mem_internalEvenCompositions_iff,
        isInternalEven_iff_blocks] at hρ
      obtain ⟨hρ_ev, hlen, hodd⟩ := hρ; let hne := blocks_ne_nil_of_pos hn1 ρ
      have hlen' : 2 ≤ (incLastComp hn1 ρ).length := by
        simp only [incLastComp, mkCompAppendSingleton, length_mkComposition, List.length_append,
          List.length_dropLast, List.length_singleton, Composition.blocks_length]; omega
      rw [mem_internalEvenCompositionsEvenLast_iff, mem_internalEvenCompositions_iff,
        isInternalEven_iff_blocks]
      refine ⟨?_, ⟨hlen', ?_⟩⟩
      · simp only [incLastComp, mkCompAppendSingleton, blocks_mkComposition]
        rw [listIsInternalEven_append_singleton_iff _ _ (ρ.blocks.getLast hne),
          List.dropLast_append_getLast]; exact hρ_ev
      · have hlast_eq : (incLastComp hn1 ρ).blocks.getLast
            (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hlen')) = ρ.blocks.getLast hne + 1 := by
          simp [incLastComp, mkCompAppendSingleton]
        rw [hlast_eq]; exact hodd.add_one
    · intro π hπ
      rw [mem_internalEvenCompositionsEvenLast_iff, mem_internalEvenCompositions_iff,
        isInternalEven_iff_blocks] at hπ
      obtain ⟨hπ_ev, hlen, hev⟩ := hπ
      let hne : π.blocks ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hlen)
      let z := π.blocks.getLast hne
      have hz2 : 2 ≤ z := by
        have := π.one_le_blocks (List.getLast_mem hne); obtain ⟨k, hk⟩ := hev; omega
      let ρ : Composition n := mkCompAppendSingleton π.blocks.dropLast (z - 1)
        (fun _ hb ↦ π.blocks_pos (List.dropLast_subset _ hb)) (by omega)
        (by have := sum_dropLast_add_getLast (by omega) π; change _ + z = _ at this; omega)
      have hρ_len : 2 ≤ ρ.length := by
        simp only [ρ, mkCompAppendSingleton, length_mkComposition, List.length_append,
          List.length_dropLast, List.length_singleton, Composition.blocks_length]; omega
      refine ⟨ρ, ?_, ?_⟩
      · rw [mem_internalEvenCompositionsOddLast_iff, mem_internalEvenCompositions_iff,
          isInternalEven_iff_blocks]
        refine ⟨?_, ⟨hρ_len, ?_⟩⟩
        · simp only [ρ, mkCompAppendSingleton, blocks_mkComposition]
          rw [listIsInternalEven_append_singleton_iff _ (z - 1) z, List.dropLast_append_getLast]
          exact hπ_ev
        · have hlast_ρ : ρ.blocks.getLast
              (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hρ_len)) = z - 1 := by
            simp [ρ, mkCompAppendSingleton]
          rw [hlast_ρ]; obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
      · ext1
        simp only [incLastComp, ρ, mkCompAppendSingleton, blocks_mkComposition,
          List.dropLast_concat, List.getLast_append_singleton, show z - 1 + 1 = z by omega]
        exact List.dropLast_append_getLast hne

/-- Explicit count for $\mathcal{D}_n^{(o)}$: `(internalEvenCompositionsOddLast n).card =
2 ^ (n / 2) - 1`. -/
theorem card_internalEvenCompositionsOddLast (n : ℕ) :
    (internalEvenCompositionsOddLast n).card = 2 ^ (n / 2) - 1 := by
  rw [card_internalEvenCompositionsOddLast_eq, card_internalEvenCompositionsEvenLast,
    Nat.add_sub_cancel]

/-- Partitioning $\mathcal{D}_n$ into compositions of length at most `1`, $\mathcal{D}_n^{(e)}$,
and $\mathcal{D}_n^{(o)}$ gives $d(n) = 1 + |\mathcal{D}_n^{(e)}| + |\mathcal{D}_n^{(o)}|$ for all
`n`. -/
theorem d_eq_one_add_card_evenLast_add_oddLast (n : ℕ) :
    d n = 1 + (internalEvenCompositionsEvenLast n).card +
      (internalEvenCompositionsOddLast n).card := by
  let S₁ : Finset (Composition n) := (internalEvenCompositions n).filter fun π ↦ π.length ≤ 1
  have hcard1 : S₁.card = 1 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · have hS₀ : S₁ = {Composition.ones 0} := by
        ext π; simp only [S₁, Finset.mem_filter, mem_internalEvenCompositions_iff,
          Finset.mem_singleton]
        exact ⟨fun _ ↦ Composition.ext (by simp [π.blocks_eq_nil.mpr rfl]),
          fun h ↦ by subst h; exact ⟨isInternalEven_of_length_le_two (by simp), by simp⟩⟩
      rw [hS₀, Finset.card_singleton]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hS₁ : S₁ = {Composition.single n hn1} := by
        ext π; simp only [S₁, Finset.mem_filter, mem_internalEvenCompositions_iff,
          Finset.mem_singleton]
        refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun h ↦ by
          subst h; exact ⟨isInternalEven_of_length_le_two (by simp), by simp⟩⟩
        have hpos := π.length_pos_of_pos hn1
        have hb := blocks_eq_singleton_of_len_one (π := π) (by omega)
        ext1; simp [hb, Composition.single]
      rw [hS₁, Finset.card_singleton]
  have hdisj12 : Disjoint S₁ (internalEvenCompositionsEvenLast n) :=
    Finset.disjoint_left.mpr fun π h1 h2 ↦ by
      obtain ⟨_, hlen, _⟩ := (mem_internalEvenCompositionsEvenLast_iff π).mp h2
      have := (Finset.mem_filter.mp h1).2; omega
  have hdisj13 : Disjoint S₁ (internalEvenCompositionsOddLast n) :=
    Finset.disjoint_left.mpr fun π h1 h2 ↦ by
      obtain ⟨_, hlen, _⟩ := (mem_internalEvenCompositionsOddLast_iff π).mp h2
      have := (Finset.mem_filter.mp h1).2; omega
  have hdisj23 : Disjoint (internalEvenCompositionsEvenLast n)
      (internalEvenCompositionsOddLast n) :=
    Finset.disjoint_left.mpr fun π h2 h3 ↦ by
      obtain ⟨_, _, hev⟩ := (mem_internalEvenCompositionsEvenLast_iff π).mp h2
      obtain ⟨_, _, hodd⟩ := (mem_internalEvenCompositionsOddLast_iff π).mp h3
      exact Nat.not_odd_iff_even.mpr hev hodd
  have hunion : internalEvenCompositions n =
      S₁ ∪ internalEvenCompositionsEvenLast n ∪ internalEvenCompositionsOddLast n := by
    ext π; simp only [S₁, Finset.mem_union, Finset.mem_filter,
      mem_internalEvenCompositionsEvenLast_iff, mem_internalEvenCompositionsOddLast_iff]
    refine ⟨fun hπ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hle : π.length ≤ 1
      · exact Or.inl (Or.inl ⟨hπ, hle⟩)
      · have hlen2 : 2 ≤ π.length := by omega
        rcases Nat.even_or_odd
            (π.blocks.getLast (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hlen2))) with
          hev | hodd
        · exact Or.inl (Or.inr ⟨hπ, ⟨hlen2, hev⟩⟩)
        · exact Or.inr ⟨hπ, ⟨hlen2, hodd⟩⟩
    · rcases h with (⟨hπ, _⟩ | ⟨hπ, _⟩) | ⟨hπ, _⟩ <;> exact hπ
  rw [d_def, hunion,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
    Finset.card_union_of_disjoint hdisj12, hcard1]

/-- Closed-form expression $d(n) = 2^{\lfloor n / 2 \rfloor} + 2^{\lfloor (n - 1) / 2 \rfloor} - 1$
valid for all `n : ℕ`. -/
theorem d_eq_two_pow_add_two_pow_sub_one (n : ℕ) :
    d n = 2 ^ (n / 2) + 2 ^ ((n - 1) / 2) - 1 := by
  rw [d_eq_one_add_card_evenLast_add_oddLast, card_internalEvenCompositionsEvenLast,
    card_internalEvenCompositionsOddLast]
  have : 1 ≤ 2 ^ ((n - 1) / 2) := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ (n / 2) := Nat.one_le_two_pow
  omega

/-! ### Formal power series identities for $\mathcal{D}_n^{(e)}$, $\mathcal{D}_n^{(o)}$, and
$d(n)$ -/
/-- Formal power series $\sum_{n \ge 0} |\mathcal{D}_n^{(e)}| x^n$ over a commutative semiring
`R`. -/
def internalEvenEvenLastGenSeries (R : Type*) [CommSemiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ ((internalEvenCompositionsEvenLast n).card : R)
/-- Unfolding equation for `internalEvenEvenLastGenSeries`. -/
theorem internalEvenEvenLastGenSeries_def (R : Type*) [CommSemiring R] :
    internalEvenEvenLastGenSeries R =
      PowerSeries.mk fun n ↦ ((internalEvenCompositionsEvenLast n).card : R) := rfl
/-- Extracting `[x^n]` from `internalEvenEvenLastGenSeries R` yields
`(internalEvenCompositionsEvenLast n).card` cast to `R`. -/
@[simp, grind =] theorem coeff_internalEvenEvenLastGenSeries (R : Type*) [CommSemiring R]
    (n : ℕ) :
    PowerSeries.coeff n (internalEvenEvenLastGenSeries R) =
      ((internalEvenCompositionsEvenLast n).card : R) := PowerSeries.coeff_mk n _

/-- Formal power series $\sum_{n \ge 0} |\mathcal{D}_n^{(o)}| x^n$ over a commutative semiring
`R`. -/
def internalEvenOddLastGenSeries (R : Type*) [CommSemiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ ((internalEvenCompositionsOddLast n).card : R)
/-- Unfolding equation for `internalEvenOddLastGenSeries`. -/
theorem internalEvenOddLastGenSeries_def (R : Type*) [CommSemiring R] :
    internalEvenOddLastGenSeries R =
      PowerSeries.mk fun n ↦ ((internalEvenCompositionsOddLast n).card : R) := rfl
/-- Extracting `[x^n]` from `internalEvenOddLastGenSeries R` yields
`(internalEvenCompositionsOddLast n).card` cast to `R`. -/
@[simp, grind =] theorem coeff_internalEvenOddLastGenSeries (R : Type*) [CommSemiring R]
    (n : ℕ) :
    PowerSeries.coeff n (internalEvenOddLastGenSeries R) =
      ((internalEvenCompositionsOddLast n).card : R) := PowerSeries.coeff_mk n _

/-- Formal power series $\sum_{n \ge 0} d(n) x^n$ over a commutative semiring `R`. -/
def internalEvenGenSeries (R : Type*) [CommSemiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (d n : R)
/-- Unfolding equation for `internalEvenGenSeries`. -/
theorem internalEvenGenSeries_def (R : Type*) [CommSemiring R] :
    internalEvenGenSeries R = PowerSeries.mk fun n ↦ (d n : R) := rfl
/-- Extracting `[x^n]` from `internalEvenGenSeries R` yields `d n` cast to `R`. -/
@[simp, grind =] theorem coeff_internalEvenGenSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (internalEvenGenSeries R) = (d n : R) := PowerSeries.coeff_mk n _

private def posPartGenSeries (R : Type*) [CommSemiring R] : PowerSeries R :=
  PowerSeries.mk fun p ↦ if 1 ≤ p then 1 else 0
private def doubledCompGenSeries (R : Type*) [CommSemiring R] : PowerSeries R :=
  PowerSeries.mk fun q ↦ if 2 ≤ q ∧ Even q then ((compositions (q / 2)).card : R) else 0
private lemma internalEvenEvenLastGenSeries_eq_mul_factors (R : Type*) [CommSemiring R] :
    internalEvenEvenLastGenSeries R = posPartGenSeries R * doubledCompGenSeries R := by
  ext n
  rw [coeff_internalEvenEvenLastGenSeries, card_internalEvenCompositionsEvenLast_antidiagonal,
    PowerSeries.coeff_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ⟨p, q⟩ _ ↦ ?_
  simp only [posPartGenSeries, doubledCompGenSeries, PowerSeries.coeff_mk, Nat.cast_mul]
  congr 1 <;> split_ifs <;> simp
private lemma posPartGenSeries_mul_one_sub_X (R : Type*) [CommRing R] :
    posPartGenSeries R * (1 - PowerSeries.X) = PowerSeries.X := by
  ext n; rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_X]
  rcases n with _ | _ | m
  · simp [posPartGenSeries]
  · simp [posPartGenSeries]
  · rw [PowerSeries.coeff_succ_mul_X]; simp [posPartGenSeries]
private lemma doubledCompGenSeries_mul_one_sub_two_X_sq (R : Type*) [CommRing R] :
    doubledCompGenSeries R * (1 - 2 * PowerSeries.X ^ 2) = PowerSeries.X ^ 2 := by
  ext n
  have hrew : doubledCompGenSeries R * (1 - 2 * PowerSeries.X ^ 2) =
      doubledCompGenSeries R - 2 * (doubledCompGenSeries R * PowerSeries.X ^ 2) := by ring
  rw [hrew, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | _ | m
  · simp [doubledCompGenSeries]
  · simp [doubledCompGenSeries]
  · simp [doubledCompGenSeries, card_compositions_pos (n := 1) (by omega)]
  · simp [doubledCompGenSeries, (by decide : ¬ Even 3)]
  · change PowerSeries.coeff (m + 4) (doubledCompGenSeries R) -
      2 * (if 2 ≤ m + 4 then PowerSeries.coeff (m + 4 - 2) (doubledCompGenSeries R) else 0) =
      if m + 4 = 2 then 1 else 0
    simp only [doubledCompGenSeries, PowerSeries.coeff_mk, show 2 ≤ m + 4 by omega,
      show 2 ≤ m + 2 by omega, show m + 4 - 2 = m + 2 by omega, true_and, ite_true,
      show m + 4 ≠ 2 by omega, ite_false]
    by_cases hev : Even (m + 2)
    · have hev4 : Even (m + 4) := by
        rw [show m + 4 = (m + 2) + 2 by omega]; exact hev.add (by decide)
      have ⟨k, hk⟩ := hev
      rw [ite_eq_left hev4, ite_eq_left hev, show (m + 2) / 2 = k by omega,
        show (m + 4) / 2 = k + 1 by omega, card_compositions_pos (show 1 ≤ k by omega),
        card_compositions_pos (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel,
        show 2 ^ k = 2 * 2 ^ (k - 1) by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]
      push_cast; ring
    · have hnev4 : ¬ Even (m + 4) := fun h4 ↦ hev (by obtain ⟨k, hk⟩ := h4; exact ⟨k - 1, by omega⟩)
      simp [hev, hnev4]

/-- Clearing the denominator of `internalEvenEvenLastGenSeries R` yields $X^3$. -/
theorem internalEvenEvenLastGenSeries_mul_denom (R : Type*) [CommRing R] :
    internalEvenEvenLastGenSeries R * ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) =
      PowerSeries.X ^ 3 := by
  rw [internalEvenEvenLastGenSeries_eq_mul_factors,
    show posPartGenSeries R * doubledCompGenSeries R *
        ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) =
      (posPartGenSeries R * (1 - PowerSeries.X)) *
        (doubledCompGenSeries R * (1 - 2 * PowerSeries.X ^ 2)) by ring,
    posPartGenSeries_mul_one_sub_X, doubledCompGenSeries_mul_one_sub_two_X_sq]; ring

/-- Rational generating function $\sum_{n \ge 3} |\mathcal{D}_n^{(e)}| X^n =
X^3 / ((1 - X)(1 - 2 X^2))$ over any commutative ring `R`. -/
theorem internalEvenEvenLastGenSeries_eq (R : Type*) [CommRing R] :
    internalEvenEvenLastGenSeries R =
      PowerSeries.X ^ 3 *
        PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) 1 := by
  have hunit : PowerSeries.constantCoeff
      ((1 - PowerSeries.X : PowerSeries R) * (1 - 2 * PowerSeries.X ^ 2)) = ((1 : Rˣ) : R) := by
    simp
  calc internalEvenEvenLastGenSeries R
      = internalEvenEvenLastGenSeries R * 1 := (mul_one _).symm
    _ = internalEvenEvenLastGenSeries R *
          (((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) *
            PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 hunit]
    _ = (internalEvenEvenLastGenSeries R * ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2))) *
          PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) 1 := by ring
    _ = PowerSeries.X ^ 3 *
          PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) 1 := by
        rw [internalEvenEvenLastGenSeries_mul_denom]

/-- Shifting `internalEvenOddLastGenSeries R` by `X` yields `internalEvenEvenLastGenSeries R`,
reflecting the final-part decrement bijection $|\mathcal{D}_n^{(o)}| =
|\mathcal{D}_{n+1}^{(e)}|$. -/
theorem X_mul_internalEvenOddLastGenSeries (R : Type*) [CommSemiring R] :
    PowerSeries.X * internalEvenOddLastGenSeries R = internalEvenEvenLastGenSeries R := by
  ext n; rcases n with _ | m
  · simp [card_internalEvenCompositionsEvenLast_of_lt_three (n := 0) (by omega)]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_internalEvenOddLastGenSeries,
      coeff_internalEvenEvenLastGenSeries, card_internalEvenCompositionsOddLast_eq]

/-- Clearing the denominator of `internalEvenOddLastGenSeries R` yields $X^2$. -/
theorem internalEvenOddLastGenSeries_mul_denom (R : Type*) [CommRing R] :
    internalEvenOddLastGenSeries R * ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) =
      PowerSeries.X ^ 2 := by
  apply PowerSeries.X_mul_cancel
  rw [← mul_assoc, X_mul_internalEvenOddLastGenSeries, internalEvenEvenLastGenSeries_mul_denom]
  ring

/-- Rational generating function $\sum_{n \ge 2} |\mathcal{D}_n^{(o)}| X^n =
X^2 / ((1 - X)(1 - 2 X^2))$ over any commutative ring `R`. -/
theorem internalEvenOddLastGenSeries_eq (R : Type*) [CommRing R] :
    internalEvenOddLastGenSeries R =
      PowerSeries.X ^ 2 *
        PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) 1 := by
  apply PowerSeries.X_mul_cancel
  rw [X_mul_internalEvenOddLastGenSeries, internalEvenEvenLastGenSeries_eq]; ring

private lemma onesGenSeries_mul_one_sub_X (R : Type*) [CommRing R] :
    (PowerSeries.mk fun _ ↦ (1 : R)) * (1 - PowerSeries.X) = 1 := by
  ext n; rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one]
  rcases n with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_mul_X]; simp

/-- Generating-function denominator identity
$(\sum_{n \ge 0} d(n) X^n)(1 - X - 2 X^2 + 2 X^3) = 1 - X^2 + X^3$ over any commutative ring `R`,
proved combinatorially by summing the length-at-most-one, even-last, and odd-last contributions. -/
theorem internalEvenGenSeries_mul_denom (R : Type*) [CommRing R] :
    internalEvenGenSeries R *
        (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) =
      1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
  have hsplit : internalEvenGenSeries R =
      (PowerSeries.mk fun _ ↦ (1 : R)) + internalEvenEvenLastGenSeries R +
        internalEvenOddLastGenSeries R := by
    ext n; simp [d_eq_one_add_card_evenLast_add_oddLast]
  have hfac : (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 :
      PowerSeries R) = (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2) := by ring
  have hone : (PowerSeries.mk fun _ ↦ (1 : R)) *
      ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) = 1 - 2 * PowerSeries.X ^ 2 := by
    rw [← mul_assoc, onesGenSeries_mul_one_sub_X, one_mul]
  rw [hsplit, hfac, add_mul, add_mul, hone, internalEvenEvenLastGenSeries_mul_denom,
    internalEvenOddLastGenSeries_mul_denom]; ring

/-- Rational generating function $\sum_{n \ge 0} d(n) X^n =
(1 - X^2 + X^3)(1 - X - 2 X^2 + 2 X^3)^{-1}$ over any commutative ring `R`. -/
theorem internalEvenGenSeries_eq (R : Type*) [CommRing R] :
    internalEvenGenSeries R =
      (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) 1 := by
  have hunit : PowerSeries.constantCoeff
      (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 : PowerSeries R) =
      ((1 : Rˣ) : R) := by simp
  calc internalEvenGenSeries R
      = internalEvenGenSeries R * 1 := (mul_one _).symm
    _ = internalEvenGenSeries R *
          ((1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) *
            PowerSeries.invOfUnit
              (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 hunit]
    _ = (internalEvenGenSeries R *
          (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3)) *
          PowerSeries.invOfUnit
            (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) 1 := by ring
    _ = (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
          PowerSeries.invOfUnit
            (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) 1 := by
        rw [internalEvenGenSeries_mul_denom]

/-- Field-valued rational generating function
$\sum_{n \ge 0} d(n) X^n = (1 - X^2 + X^3)(1 - X - 2 X^2 + 2 X^3)^{-1}$ over any field `K`. -/
theorem internalEvenGenSeries_eq_div (K : Type*) [Field K] :
    internalEvenGenSeries K =
      (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
        (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3)⁻¹ := by
  have hunit : PowerSeries.constantCoeff
      (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 : PowerSeries K) =
      ((1 : Kˣ) : K) := by simp
  rw [internalEvenGenSeries_eq K, PowerSeries.invOfUnit_eq' _ 1 hunit]

end Papers.arxiv_2501_09931
