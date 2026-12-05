module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Shafi Alshammari, Sergey Kitaev,
   Artem Pyatkin, "On the representation number of grid graphs and cylindric grid graphs",
   arXiv:2507.16469 (arXiv:2507.16469v1), https://arxiv.org/abs/2507.16469v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2507_16469.Defs

/-!
# Counterexample to Simultaneous Row-Factor Realizability on `gridGraph 6 6`

This module proves that no word `w : List (Fin 6 × Fin 6)` representing the $6 \times 6$ grid
graph $\mathrm{Gr}_{6,6}$ can simultaneously restrict on *every* row `j : Fin 6` to the base path
word `pathWord 6` and preserve all contiguous two-letter factors
$x_{j,2t+1}^2 x_{j,2t}^3$ ($t = 1, 2$) and $x_{j,6}^2 x_{j,5}^3$ (1-indexed) in every row.

The proof proceeds by four steps:
1. Within each row `j`, `rowSubword w j = pathWord 6` forces 3-uniformity and the exact linear
   order of the 18 occurrences, while the contiguous two-letter factors fuse adjacent pairs.
2. Between any two adjacent rows `r` and `s`, the interleaving orientation across columns
   `1, 2, 3, 4, 5` is uniform: either `RowPrec w r s` or `RowPrec w s r`.
3. No middle row `b` can be preceded on columns `1..5` by two distinct adjacent rows `a` and `c`
   (`¬ (RowPrec w a b ∧ RowPrec w c b)`).
4. Consequently, rows `0..5` force a monotone 4-row chain `r₀, r₁, r₂, r₃` with
   `RowPrec w r₀ r₁`, `RowPrec w r₁ r₂`, and `RowPrec w r₂ r₃`, which yields an alternating
   non-edge contradiction on `(r₃, 4)` and `(r₂, 5)`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_16469

open SimpleGraph

/-! ### Row Adjacency, Intra-Row Order, and Fused-Factor Helpers -/

private def RowAdj (r s : Fin 6) : Prop :=
  r.val + 1 = s.val ∨ s.val + 1 = r.val

private lemma RowAdj.symm {r s : Fin 6} (h : RowAdj r s) : RowAdj s r :=
  Or.symm h

private lemma RowAdj.ne {r s : Fin 6} (h : RowAdj r s) : r ≠ s := by
  intro heq
  subst heq
  rcases h with h1 | h1 <;> omega

private lemma prod_ne_of_fst {α β : Type*} {a₁ a₂ : α} {b₁ b₂ : β} (h : a₁ ≠ a₂) :
    (a₁, b₁) ≠ (a₂, b₂) :=
  fun heq ↦ h (congrArg Prod.fst heq)

private lemma gridGraph_adj_row {r s x : Fin 6} (h : RowAdj r s) :
    (gridGraph 6 6).Adj (r, x) (s, x) := by
  rw [gridGraph_adj_iff]
  exact Or.inl ⟨h, rfl⟩

private lemma gridGraph_not_adj_ne_col {r s : Fin 6} (x y : Fin 6)
    (hrs : r ≠ s) (hxy : x ≠ y) :
    ¬ (gridGraph 6 6).Adj (r, x) (s, y) := by
  rw [gridGraph_adj_iff]
  rintro (⟨_, heq⟩ | ⟨_, heq⟩)
  · exact hxy heq
  · exact hrs heq

private lemma gridGraph_not_adj_not_rowAdj {r s : Fin 6} (x y : Fin 6)
    (hrs : r ≠ s) (hn : ¬ RowAdj r s) :
    ¬ (gridGraph 6 6).Adj (r, x) (s, y) := by
  rw [gridGraph_adj_iff]
  rintro (⟨hadj, _⟩ | ⟨_, heq⟩)
  · exact hn hadj
  · exact hrs heq

private lemma count_eq_three {w : List (Fin 6 × Fin 6)}
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6) (j x : Fin 6) :
    w.count (j, x) = 3 := by
  rw [← count_rowSubword, hrow j, count_pathWord (by omega)]

private lemma occPos_ne {w : List (Fin 6 × Fin 6)}
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {u v : Fin 6 × Fin 6} (huv : u ≠ v) (a b : ℕ) (ha : a < 3) (hb : b < 3) :
    occPos w u a ≠ occPos w v b := by
  intro heq
  have hua : a < w.count u := by
    rcases u with ⟨r, x⟩
    rw [hcnt r x]
    exact ha
  have hvb : b < w.count v := by
    rcases v with ⟨r, x⟩
    rw [hcnt r x]
    exact hb
  have h1 := getElem_occPos hua
  have h2 := getElem_occPos hvb
  have h12 : w[occPos w u a]'(occPos_lt_length_iff.mpr hua) =
      w[occPos w v b]'(occPos_lt_length_iff.mpr hvb) := by
    simp only [heq]
  exact huv (h1.symm.trans (h12.trans h2))

private lemma occPos_lt_left_fused {w : List (Fin 6 × Fin 6)}
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {r s u y z : Fin 6} {a b c : ℕ}
    (ha : a < 3) (hzy : HasOccFactor w (s, z) b (s, y) c)
    (huy : occPos w (r, u) a < occPos w (s, y) c) (hrs : r ≠ s) :
    occPos w (r, u) a < occPos w (s, z) b := by
  have hua : a < w.count (r, u) := by rw [hcnt r u]; exact ha
  have hne : ¬ ((r, u) = (s, z) ∧ a = b) := fun h ↦ hrs (congrArg Prod.fst h.1)
  exact occPos_lt_of_lt_of_hasOccFactor hua hzy huy hne

private lemma occPos_right_lt_fused {w : List (Fin 6 × Fin 6)}
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {r s u y z : Fin 6} {a b c : ℕ}
    (ha : a < 3) (hzy : HasOccFactor w (s, z) b (s, y) c)
    (hzu : occPos w (s, z) b < occPos w (r, u) a) (hrs : r ≠ s) :
    occPos w (s, y) c < occPos w (r, u) a := by
  have hyc : c < w.count (s, y) := hzy.right_lt_count
  have hua : a < w.count (r, u) := by rw [hcnt r u]; exact ha
  have hpos : occPos w (s, z) b + 1 = occPos w (s, y) c := hzy.occPos_eq
  have hne : occPos w (s, y) c ≠ occPos w (r, u) a := by
    intro heq
    have h1 := getElem_occPos hyc
    have h2 := getElem_occPos hua
    have h12 : w[occPos w (s, y) c]'(occPos_lt_length_iff.mpr hyc) =
        w[occPos w (r, u) a]'(occPos_lt_length_iff.mpr hua) := by
      simp only [heq]
    exact hrs (congrArg Prod.fst (h1.symm.trans (h12.trans h2)).symm)
  omega

private lemma row_occ_lt {w : List (Fin 6 × Fin 6)}
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (j : Fin 6) {a b : Fin 6} {c d : ℕ}
    (h : occPos (pathWord 6) a c < occPos (pathWord 6) b d) :
    occPos w (j, a) c < occPos w (j, b) d := by
  rw [← occPos_rowSubword_lt_iff, hrow j]
  exact h

private lemma row_chain {w : List (Fin 6 × Fin 6)}
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6) (j : Fin 6) :
    occPos w (j, 1) 0 < occPos w (j, 2) 0 ∧
    occPos w (j, 2) 0 < occPos w (j, 1) 1 ∧
    occPos w (j, 1) 1 < occPos w (j, 3) 0 ∧
    occPos w (j, 3) 0 < occPos w (j, 2) 1 ∧
    occPos w (j, 2) 1 < occPos w (j, 1) 2 ∧
    occPos w (j, 1) 2 < occPos w (j, 4) 0 ∧
    occPos w (j, 4) 0 < occPos w (j, 3) 1 ∧
    occPos w (j, 3) 1 < occPos w (j, 2) 2 ∧
    occPos w (j, 2) 2 < occPos w (j, 5) 0 ∧
    occPos w (j, 5) 0 < occPos w (j, 4) 1 ∧
    occPos w (j, 4) 1 < occPos w (j, 3) 2 ∧
    occPos w (j, 3) 2 < occPos w (j, 5) 1 ∧
    occPos w (j, 5) 1 < occPos w (j, 4) 2 ∧
    occPos w (j, 4) 2 < occPos w (j, 5) 2 := by
  have p0 := occPos_pathWord_zero (n := 6) (by omega)
  have p1 := occPos_pathWord_one (n := 6) (by omega)
  have p2 := occPos_pathWord_two (n := 6) (by omega)
  have h10 : occPos (pathWord 6) 1 0 = 1 := by rw [p0]; decide
  have h20 : occPos (pathWord 6) 2 0 = 3 := by rw [p0]; decide
  have h11 : occPos (pathWord 6) 1 1 = 4 := by rw [p1]; decide
  have h30 : occPos (pathWord 6) 3 0 = 6 := by rw [p0]; decide
  have h21 : occPos (pathWord 6) 2 1 = 7 := by rw [p1]; decide
  have h12 : occPos (pathWord 6) 1 2 = 8 := by rw [p2]; decide
  have h40 : occPos (pathWord 6) 4 0 = 9 := by rw [p0]; decide
  have h31 : occPos (pathWord 6) 3 1 = 10 := by rw [p1]; decide
  have h22 : occPos (pathWord 6) 2 2 = 11 := by rw [p2]; decide
  have h50 : occPos (pathWord 6) 5 0 = 12 := by rw [p0]; decide
  have h41 : occPos (pathWord 6) 4 1 = 13 := by rw [p1]; decide
  have h32 : occPos (pathWord 6) 3 2 = 14 := by rw [p2]; decide
  have h51 : occPos (pathWord 6) 5 1 = 15 := by rw [p1]; decide
  have h42 : occPos (pathWord 6) 4 2 = 16 := by rw [p2]; decide
  have h52 : occPos (pathWord 6) 5 2 = 17 := by rw [p2]; decide
  refine ⟨row_occ_lt hrow j (by omega), row_occ_lt hrow j (by omega),
    row_occ_lt hrow j (by omega), row_occ_lt hrow j (by omega),
    row_occ_lt hrow j (by omega), row_occ_lt hrow j (by omega),
    row_occ_lt hrow j (by omega), row_occ_lt hrow j (by omega),
    row_occ_lt hrow j (by omega), row_occ_lt hrow j (by omega),
    row_occ_lt hrow j (by omega), row_occ_lt hrow j (by omega),
    row_occ_lt hrow j (by omega), row_occ_lt hrow j (by omega)⟩

/-! ### Non-Edge Alternation Elimination Helpers -/

private lemma not_alt_ord {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {u v : Fin 6 × Fin 6} (hne : u ≠ v) (hnadj : ¬ (gridGraph 6 6).Adj u v) :
    ¬ (occPos w u 0 < occPos w v 0 ∧ occPos w v 0 < occPos w u 1 ∧
       occPos w u 1 < occPos w v 1 ∧ occPos w v 1 < occPos w u 2 ∧
       occPos w u 2 < occPos w v 2) := by
  intro hord
  apply hnadj
  rw [← hw.alternatesIn_iff hne,
    alternatesIn_iff_occPos_three (hcnt u.1 u.2) (hcnt v.1 v.2)]
  exact ⟨hne, Or.inl hord⟩

private lemma alt_force_0 {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {u v : Fin 6 × Fin 6} (hne : u ≠ v) (hnadj : ¬ (gridGraph 6 6).Adj u v)
    (h1 : occPos w v 0 < occPos w u 1) (h2 : occPos w u 1 < occPos w v 1)
    (h3 : occPos w v 1 < occPos w u 2) (h4 : occPos w u 2 < occPos w v 2) :
    occPos w v 0 < occPos w u 0 := by
  have hne0 := occPos_ne hcnt hne 0 0 (by omega) (by omega)
  have hnot := not_alt_ord hw hcnt hne hnadj
  by_contra h
  exact hnot ⟨by omega, h1, h2, h3, h4⟩

private lemma alt_force_1 {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {u v : Fin 6 × Fin 6} (hne : u ≠ v) (hnadj : ¬ (gridGraph 6 6).Adj u v)
    (h0 : occPos w u 0 < occPos w v 0) (h2 : occPos w u 1 < occPos w v 1)
    (h3 : occPos w v 1 < occPos w u 2) (h4 : occPos w u 2 < occPos w v 2) :
    occPos w u 1 < occPos w v 0 := by
  have hne1 := occPos_ne hcnt hne 1 0 (by omega) (by omega)
  have hnot := not_alt_ord hw hcnt hne hnadj
  by_contra h
  exact hnot ⟨h0, by omega, h2, h3, h4⟩

private lemma alt_force_2 {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {u v : Fin 6 × Fin 6} (hne : u ≠ v) (hnadj : ¬ (gridGraph 6 6).Adj u v)
    (h0 : occPos w u 0 < occPos w v 0) (h1 : occPos w v 0 < occPos w u 1)
    (h3 : occPos w v 1 < occPos w u 2) (h4 : occPos w u 2 < occPos w v 2) :
    occPos w v 1 < occPos w u 1 := by
  have hne2 := occPos_ne hcnt hne 1 1 (by omega) (by omega)
  have hnot := not_alt_ord hw hcnt hne hnadj
  by_contra h
  exact hnot ⟨h0, h1, by omega, h3, h4⟩

private lemma alt_force_3 {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {u v : Fin 6 × Fin 6} (hne : u ≠ v) (hnadj : ¬ (gridGraph 6 6).Adj u v)
    (h0 : occPos w u 0 < occPos w v 0) (h1 : occPos w v 0 < occPos w u 1)
    (h2 : occPos w u 1 < occPos w v 1) (h4 : occPos w u 2 < occPos w v 2) :
    occPos w u 2 < occPos w v 1 := by
  have hne3 := occPos_ne hcnt hne 2 1 (by omega) (by omega)
  have hnot := not_alt_ord hw hcnt hne hnadj
  by_contra h
  exact hnot ⟨h0, h1, h2, by omega, h4⟩

private lemma alt_force_4 {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {u v : Fin 6 × Fin 6} (hne : u ≠ v) (hnadj : ¬ (gridGraph 6 6).Adj u v)
    (h0 : occPos w u 0 < occPos w v 0) (h1 : occPos w v 0 < occPos w u 1)
    (h2 : occPos w u 1 < occPos w v 1) (h3 : occPos w v 1 < occPos w u 2) :
    occPos w v 2 < occPos w u 2 := by
  have hne4 := occPos_ne hcnt hne 2 2 (by omega) (by omega)
  have hnot := not_alt_ord hw hcnt hne hnadj
  by_contra h
  exact hnot ⟨h0, h1, h2, h3, by omega⟩

/-! ### Step A: Uniform Inter-Row Orientation Across Columns `1..5` -/

private def ColPrec (w : List (Fin 6 × Fin 6)) (r s x : Fin 6) : Prop :=
  occPos w (r, x) 0 < occPos w (s, x) 0 ∧ occPos w (s, x) 0 < occPos w (r, x) 1 ∧
  occPos w (r, x) 1 < occPos w (s, x) 1 ∧ occPos w (s, x) 1 < occPos w (r, x) 2 ∧
  occPos w (r, x) 2 < occPos w (s, x) 2

private def RowPrec (w : List (Fin 6 × Fin 6)) (r s : Fin 6) : Prop :=
  ColPrec w r s 1 ∧ ColPrec w r s 2 ∧ ColPrec w r s 3 ∧ ColPrec w r s 4 ∧ ColPrec w r s 5

private lemma colPrec_or_of_rowAdj {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {r s : Fin 6} (hadj : RowAdj r s) (x : Fin 6) :
    ColPrec w r s x ∨ ColPrec w s r x := by
  have halt := hw.alternatesIn_of_adj (gridGraph_adj_row (x := x) hadj)
  rw [alternatesIn_iff_occPos_three (hcnt r x) (hcnt s x)] at halt
  exact halt.2

private lemma colPrec_not_symm {w : List (Fin 6 × Fin 6)} {r s x : Fin 6}
    (hrs : ColPrec w r s x) (hsr : ColPrec w s r x) : False := by
  rcases hrs with ⟨h0, _⟩
  rcases hsr with ⟨h0', _⟩
  omega

private lemma colPrec_of_fused {w : List (Fin 6 × Fin 6)}
    {r s x y : Fin 6}
    (hfr : HasOccFactor w (r, x) 1 (r, y) 2) (hfs : HasOccFactor w (s, x) 1 (s, y) 2)
    (hcx : ColPrec w r s x) (hcy_or : ColPrec w r s y ∨ ColPrec w s r y) :
    ColPrec w r s y := by
  rcases hcy_or with hcy | hcy
  · exact hcy
  · exfalso
    have h1 := hfr.occPos_eq
    have h2 := hfs.occPos_eq
    rcases hcx with ⟨_, _, hx2, _, _⟩
    rcases hcy with ⟨_, _, _, _, hy4⟩
    omega

private lemma colPrec_three_of_two {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    {r s : Fin 6} (hadj : RowAdj r s)
    (hc2 : ColPrec w r s 2) (hc3_or : ColPrec w r s 3 ∨ ColPrec w s r 3) :
    ColPrec w r s 3 := by
  rcases hc3_or with hc3 | hc3
  · exact hc3
  · exfalso
    have hrr := row_chain hrow r
    have hrs := row_chain hrow s
    have hne : (r, (2 : Fin 6)) ≠ (s, 3) := prod_ne_of_fst hadj.ne
    have hnadj := gridGraph_not_adj_ne_col 2 3 hadj.ne (by decide)
    have hnot := not_alt_ord hw hcnt hne hnadj
    rcases hc2 with ⟨h20, _, h22, _, h24⟩
    rcases hc3 with ⟨h30, _, h32, _, _⟩
    exact hnot ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma rowPrec_or_of_rowAdj {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf21 : ∀ j : Fin 6, HasOccFactor w (j, 2) 1 (j, 1) 2)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {r s : Fin 6} (hadj : RowAdj r s) :
    RowPrec w r s ∨ RowPrec w s r := by
  rcases colPrec_or_of_rowAdj hw hcnt hadj 2 with hc2 | hc2
  · have hc1 := colPrec_of_fused (hf21 r) (hf21 s) hc2
      (colPrec_or_of_rowAdj hw hcnt hadj 1)
    have hc3 := colPrec_three_of_two hw hrow hcnt hadj hc2
      (colPrec_or_of_rowAdj hw hcnt hadj 3)
    have hc4 : ColPrec w r s 4 := by
      rcases colPrec_or_of_rowAdj hw hcnt hadj 4 with h4 | h4
      · exact h4
      · exact False.elim (colPrec_not_symm hc3
          (colPrec_of_fused (hf43 s) (hf43 r) h4 (colPrec_or_of_rowAdj hw hcnt hadj.symm 3)))
    have hc5 : ColPrec w r s 5 := by
      rcases colPrec_or_of_rowAdj hw hcnt hadj 5 with h5 | h5
      · exact h5
      · exact False.elim (colPrec_not_symm hc4
          (colPrec_of_fused (hf54 s) (hf54 r) h5 (colPrec_or_of_rowAdj hw hcnt hadj.symm 4)))
    exact Or.inl ⟨hc1, hc2, hc3, hc4, hc5⟩
  · have hadj' := hadj.symm
    have hc1 := colPrec_of_fused (hf21 s) (hf21 r) hc2
      (colPrec_or_of_rowAdj hw hcnt hadj' 1)
    have hc3 := colPrec_three_of_two hw hrow hcnt hadj' hc2
      (colPrec_or_of_rowAdj hw hcnt hadj' 3)
    have hc4 : ColPrec w s r 4 := by
      rcases colPrec_or_of_rowAdj hw hcnt hadj' 4 with h4 | h4
      · exact h4
      · exact False.elim (colPrec_not_symm hc3
          (colPrec_of_fused (hf43 r) (hf43 s) h4 (colPrec_or_of_rowAdj hw hcnt hadj 3)))
    have hc5 : ColPrec w s r 5 := by
      rcases colPrec_or_of_rowAdj hw hcnt hadj' 5 with h5 | h5
      · exact h5
      · exact False.elim (colPrec_not_symm hc4
          (colPrec_of_fused (hf54 r) (hf54 s) h5 (colPrec_or_of_rowAdj hw hcnt hadj 4)))
    exact Or.inr ⟨hc1, hc2, hc3, hc4, hc5⟩

/-! ### Reusable 1-Step `RowPrec` Inequalities -/

private lemma rowPrec_two_zero_lt_one_zero {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf21 : ∀ j : Fin 6, HasOccFactor w (j, 2) 1 (j, 1) 2)
    {r s : Fin 6} (hrs : r ≠ s) (hp : RowPrec w r s) :
    occPos w (r, 2) 0 < occPos w (s, 1) 0 := by
  have hrr := row_chain hrow r
  have hss := row_chain hrow s
  rcases hp with ⟨⟨_, _, _, h13, _⟩, ⟨_, _, _, h23, _⟩, _, _, _⟩
  have hne : (s, (1 : Fin 6)) ≠ (r, 2) := prod_ne_of_fst hrs.symm
  have hnadj := gridGraph_not_adj_ne_col 1 2 hrs.symm (by decide)
  have ha1 : occPos w (r, 2) 0 < occPos w (s, 1) 1 := by omega
  have ha2 : occPos w (s, 1) 1 < occPos w (r, 2) 1 :=
    occPos_lt_left_fused hcnt (by omega) (hf21 r) h13 hrs.symm
  have ha3 : occPos w (r, 2) 1 < occPos w (s, 1) 2 := by omega
  have ha4 : occPos w (s, 1) 2 < occPos w (r, 2) 2 :=
    occPos_right_lt_fused hcnt (by omega) (hf21 s) h23 hrs
  exact alt_force_0 hw hcnt hne hnadj ha1 ha2 ha3 ha4

private lemma rowPrec_four_zero_lt_three_zero {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    {r s : Fin 6} (hrs : r ≠ s) (hp : RowPrec w r s) :
    occPos w (r, 4) 0 < occPos w (s, 3) 0 := by
  have hrr := row_chain hrow r
  have hss := row_chain hrow s
  rcases hp with ⟨_, _, ⟨_, _, _, h33, _⟩, ⟨_, _, _, h43, _⟩, _⟩
  have hne : (s, (3 : Fin 6)) ≠ (r, 4) := prod_ne_of_fst hrs.symm
  have hnadj := gridGraph_not_adj_ne_col 3 4 hrs.symm (by decide)
  have ha1 : occPos w (r, 4) 0 < occPos w (s, 3) 1 := by omega
  have ha2 : occPos w (s, 3) 1 < occPos w (r, 4) 1 :=
    occPos_lt_left_fused hcnt (by omega) (hf43 r) h33 hrs.symm
  have ha3 : occPos w (r, 4) 1 < occPos w (s, 3) 2 := by omega
  have ha4 : occPos w (s, 3) 2 < occPos w (r, 4) 2 :=
    occPos_right_lt_fused hcnt (by omega) (hf43 s) h43 hrs
  exact alt_force_0 hw hcnt hne hnadj ha1 ha2 ha3 ha4

private lemma rowPrec_five_zero_lt_four_zero {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {r s : Fin 6} (hrs : r ≠ s) (hp : RowPrec w r s) :
    occPos w (r, 5) 0 < occPos w (s, 4) 0 := by
  have hrr := row_chain hrow r
  have hss := row_chain hrow s
  rcases hp with ⟨_, _, _, ⟨_, _, _, h43, _⟩, ⟨_, _, _, h53, _⟩⟩
  have hne : (s, (4 : Fin 6)) ≠ (r, 5) := prod_ne_of_fst hrs.symm
  have hnadj := gridGraph_not_adj_ne_col 4 5 hrs.symm (by decide)
  have ha1 : occPos w (r, 5) 0 < occPos w (s, 4) 1 := by omega
  have ha2 : occPos w (s, 4) 1 < occPos w (r, 5) 1 :=
    occPos_lt_left_fused hcnt (by omega) (hf54 r) h43 hrs.symm
  have ha3 : occPos w (r, 5) 1 < occPos w (s, 4) 2 := by omega
  have ha4 : occPos w (s, 4) 2 < occPos w (r, 5) 2 :=
    occPos_right_lt_fused hcnt (by omega) (hf54 s) h53 hrs
  exact alt_force_0 hw hcnt hne hnadj ha1 ha2 ha3 ha4

private lemma rowPrec_two_two_lt_four_one {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    {r s : Fin 6} (hrs : r ≠ s) (hp : RowPrec w r s) :
    occPos w (s, 2) 2 < occPos w (r, 4) 1 := by
  have hrr := row_chain hrow r
  have hss := row_chain hrow s
  have h40_30 := rowPrec_four_zero_lt_three_zero hw hrow hcnt hf43 hrs hp
  rcases hp with ⟨⟨_, h11, _, _, _⟩, _, _, ⟨_, _, _, _, h44⟩, _⟩
  have hne : (s, (2 : Fin 6)) ≠ (r, 4) := prod_ne_of_fst hrs.symm
  have hnadj := gridGraph_not_adj_ne_col 2 4 hrs.symm (by decide)
  exact alt_force_3 hw hcnt hne hnadj (by omega) (by omega) (by omega) (by omega)

/-! ### Step B: Elimination of Row Peaks `RowPrec w a b ∧ RowPrec w c b` -/

private lemma not_rowPrec_peak_wlog {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {a b c : Fin 6} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) (hnac : ¬ RowAdj a c)
    (hpa : RowPrec w a b) (hpc : RowPrec w c b) (hwlog : occPos w (a, 5) 1 < occPos w (c, 5) 1) :
    False := by
  have hra := row_chain hrow a
  have hrb := row_chain hrow b
  have hrc := row_chain hrow c
  have h50_b40 := rowPrec_five_zero_lt_four_zero hw hrow hcnt hf54 hab hpa
  rcases hpa with ⟨_, _, ⟨_, ha31, _, ha33, _⟩, ⟨_, ha41, _, ha43, _⟩, ⟨_, _, _, ha53, ha54⟩⟩
  rcases hpc with ⟨_, _, ⟨_, _, _, hc33, hc34⟩, ⟨hc40, hc41, hc42, hc43, _⟩, ⟨_, _, hc52, _, _⟩⟩
  have hne_ca : (c, (4 : Fin 6)) ≠ (a, 5) := prod_ne_of_fst hac.symm
  have hnadj_ca := gridGraph_not_adj_not_rowAdj 4 5 hac.symm (fun h ↦ hnac h.symm)
  have ha1 : occPos w (c, 4) 1 < occPos w (a, 5) 1 :=
    occPos_lt_left_fused hcnt (by omega) (hf54 a) (by omega) hac.symm
  have ha3 : occPos w (c, 4) 2 < occPos w (a, 5) 2 :=
    occPos_right_lt_fused hcnt (by omega) (hf54 c) (by omega) hac
  have h50_c40 : occPos w (a, 5) 0 < occPos w (c, 4) 0 :=
    alt_force_0 hw hcnt hne_ca hnadj_ca (by omega) ha1 (by omega) ha3
  have hne_bc : (b, (3 : Fin 6)) ≠ (c, 4) := prod_ne_of_fst hcb.symm
  have hnadj_bc := gridGraph_not_adj_ne_col 3 4 hcb.symm (by decide)
  have hnot := not_alt_ord hw hcnt hne_bc hnadj_bc
  have hb2 : occPos w (b, 3) 1 < occPos w (c, 4) 1 :=
    occPos_lt_left_fused hcnt (by omega) (hf43 c) hc33 hcb.symm
  have hb4 : occPos w (b, 3) 2 < occPos w (c, 4) 2 :=
    occPos_right_lt_fused hcnt (by omega) (hf43 b) hc43 hcb
  exact hnot ⟨by omega, by omega, hb2, by omega, hb4⟩

private lemma not_rowPrec_peak {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {a b c : Fin 6} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) (hnac : ¬ RowAdj a c)
    (hpa : RowPrec w a b) (hpc : RowPrec w c b) :
    False := by
  have hne : occPos w (a, 5) 1 ≠ occPos w (c, 5) 1 :=
    occPos_ne hcnt (prod_ne_of_fst hac) 1 1 (by omega) (by omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_rowPrec_peak_wlog hw hrow hcnt hf43 hf54 hab hcb hac hnac hpa hpc hlt
  · exact not_rowPrec_peak_wlog hw hrow hcnt hf43 hf54 hcb hab hac.symm
      (fun h ↦ hnac h.symm) hpc hpa hgt

/-! ### Reusable 2-Step `RowPrec` Inequalities -/

private lemma twoStep_one_one_lt_two_one {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf21 : ∀ j : Fin 6, HasOccFactor w (j, 2) 1 (j, 1) 2)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hnac : ¬ RowAdj a c)
    (hpab : RowPrec w a b) (hpbc : RowPrec w b c) :
    occPos w (c, 1) 1 < occPos w (a, 2) 1 := by
  have hra := row_chain hrow a
  have hrc := row_chain hrow c
  have h1 := rowPrec_two_zero_lt_one_zero hw hrow hcnt hf21 hbc hpbc
  have h2 := rowPrec_five_zero_lt_four_zero hw hrow hcnt hf54 hab hpab
  have h3 := rowPrec_four_zero_lt_three_zero hw hrow hcnt hf43 hbc hpbc
  rcases hpab with ⟨⟨_, _, _, ha13, _⟩, ⟨ha20, _, _, ha23, _⟩, _, _, _⟩
  rcases hpbc with ⟨⟨_, hb11, _, hb13, _⟩, _, _, _, _⟩
  have hne : (a, (2 : Fin 6)) ≠ (c, 1) := prod_ne_of_fst hac
  have hnadj := gridGraph_not_adj_not_rowAdj 2 1 hac hnac
  have hl1 : occPos w (c, 1) 0 < occPos w (a, 2) 1 :=
    occPos_lt_left_fused hcnt (by omega) (hf21 a) (by omega) hac.symm
  have hc11_b21 : occPos w (c, 1) 1 < occPos w (b, 2) 1 :=
    occPos_lt_left_fused hcnt (by omega) (hf21 b) hb13 hbc.symm
  have hl3 : occPos w (c, 1) 1 < occPos w (a, 2) 2 := by omega
  exact alt_force_2 hw hcnt hne hnadj (by omega) hl1 hl3 (by omega)

private lemma twoStep_two_two_lt_five_one {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hnac : ¬ RowAdj a c)
    (hpab : RowPrec w a b) (hpbc : RowPrec w b c) :
    occPos w (c, 2) 2 < occPos w (a, 5) 1 := by
  have hra := row_chain hrow a
  have hrb := row_chain hrow b
  have hrc := row_chain hrow c
  have h1 := rowPrec_five_zero_lt_four_zero hw hrow hcnt hf54 hab hpab
  have h2 := rowPrec_four_zero_lt_three_zero hw hrow hcnt hf43 hbc hpbc
  rcases hpab with ⟨_, ⟨_, _, _, ha23, _⟩, _, _, ⟨_, ha51, _, ha53, _⟩⟩
  rcases hpbc with ⟨_, ⟨_, _, _, _, hb24⟩, _, _, ⟨_, hb51, _, hb53, _⟩⟩
  have hne : (c, (2 : Fin 6)) ≠ (a, 5) := prod_ne_of_fst hac.symm
  have hnadj := gridGraph_not_adj_not_rowAdj 2 5 hac.symm (fun h ↦ hnac h.symm)
  exact alt_force_3 hw hcnt hne hnadj (by omega) (by omega) (by omega) (by omega)

private lemma twoStep_two_two_lt_four_one {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf21 : ∀ j : Fin 6, HasOccFactor w (j, 2) 1 (j, 1) 2)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hnac : ¬ RowAdj a c)
    (hpab : RowPrec w a b) (hpbc : RowPrec w b c) :
    occPos w (c, 2) 2 < occPos w (a, 4) 1 := by
  have hra := row_chain hrow a
  have hrc := row_chain hrow c
  have h11_21 := twoStep_one_one_lt_two_one hw hrow hcnt hf21 hf43 hf54
    hab hbc hac hnac hpab hpbc
  have h40_30 := rowPrec_four_zero_lt_three_zero hw hrow hcnt hf43 hbc hpbc
  have hb22_a41 := rowPrec_two_two_lt_four_one hw hrow hcnt hf43 hab hpab
  have hc22_a51 := twoStep_two_two_lt_five_one hw hrow hcnt hf43 hf54
    hab hbc hac hnac hpab hpbc
  rcases hpab with ⟨_, _, _, ⟨ha40, _, _, _, _⟩, _⟩
  rcases hpbc with ⟨_, ⟨_, _, _, _, hb24⟩, _, _, _⟩
  have hne : (c, (2 : Fin 6)) ≠ (a, 4) := prod_ne_of_fst hac.symm
  have hnadj := gridGraph_not_adj_not_rowAdj 2 4 hac.symm (fun h ↦ hnac h.symm)
  exact alt_force_3 hw hcnt hne hnadj (by omega) (by omega) (by omega) (by omega)

private lemma twoStep_four_two_lt_four_one {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf21 : ∀ j : Fin 6, HasOccFactor w (j, 2) 1 (j, 1) 2)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hnac : ¬ RowAdj a c)
    (hpab : RowPrec w a b) (hpbc : RowPrec w b c) :
    occPos w (a, 4) 2 < occPos w (c, 4) 1 := by
  have hrc := row_chain hrow c
  have hc22_a41 := twoStep_two_two_lt_four_one hw hrow hcnt hf21 hf43 hf54
    hab hbc hac hnac hpab hpbc
  rcases hpab with ⟨_, _, _, ⟨ha40, _, ha42, _, ha44⟩, _⟩
  rcases hpbc with ⟨_, _, _, ⟨hb40, _, hb42, _, hb44⟩, _⟩
  have hne : (a, (4 : Fin 6)) ≠ (c, 4) := prod_ne_of_fst hac
  have hnadj := gridGraph_not_adj_not_rowAdj 4 4 hac hnac
  exact alt_force_3 hw hcnt hne hnadj (by omega) (by omega) (by omega) (by omega)

private lemma twoStep_four_two_lt_five_two {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf21 : ∀ j : Fin 6, HasOccFactor w (j, 2) 1 (j, 1) 2)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hnac : ¬ RowAdj a c)
    (hpab : RowPrec w a b) (hpbc : RowPrec w b c) :
    occPos w (c, 4) 2 < occPos w (a, 5) 2 := by
  have hra := row_chain hrow a
  have hrc := row_chain hrow c
  have h50_40 := rowPrec_five_zero_lt_four_zero hw hrow hcnt hf54 hab hpab
  have hc22_a51 := twoStep_two_two_lt_five_one hw hrow hcnt hf43 hf54
    hab hbc hac hnac hpab hpbc
  have ha42_c41 := twoStep_four_two_lt_four_one hw hrow hcnt hf21 hf43 hf54
    hab hbc hac hnac hpab hpbc
  rcases hpab with ⟨_, _, _, _, ⟨_, _, _, ha53, ha54⟩⟩
  rcases hpbc with ⟨_, _, _, ⟨hb40, _, hb42, hb43, _⟩, _⟩
  have hne : (a, (5 : Fin 6)) ≠ (c, 4) := prod_ne_of_fst hac
  have hnadj := gridGraph_not_adj_not_rowAdj 5 4 hac hnac
  have hc41_b51 : occPos w (c, 4) 1 < occPos w (b, 5) 1 :=
    occPos_lt_left_fused hcnt (by omega) (hf54 b) hb43 hbc.symm
  have hl3 : occPos w (c, 4) 1 < occPos w (a, 5) 2 := by omega
  exact alt_force_4 hw hcnt hne hnadj (by omega) (by omega) (by omega) hl3

private lemma twoStep_five_one_lt_five_zero {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf21 : ∀ j : Fin 6, HasOccFactor w (j, 2) 1 (j, 1) 2)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hnac : ¬ RowAdj a c)
    (hpab : RowPrec w a b) (hpbc : RowPrec w b c) :
    occPos w (a, 5) 1 < occPos w (c, 5) 0 := by
  have hrc := row_chain hrow c
  have hc42_a52 := twoStep_four_two_lt_five_two hw hrow hcnt hf21 hf43 hf54
    hab hbc hac hnac hpab hpbc
  rcases hpab with ⟨_, _, _, _, ⟨ha50, _, ha52, _, ha54⟩⟩
  rcases hpbc with ⟨_, _, _, _, ⟨hb50, _, hb52, _, hb54⟩⟩
  have hne : (a, (5 : Fin 6)) ≠ (c, 5) := prod_ne_of_fst hac
  have hnadj := gridGraph_not_adj_not_rowAdj 5 5 hac hnac
  exact alt_force_1 hw hcnt hne hnadj (by omega) (by omega) (by omega) (by omega)

/-! ### Step D: Contradiction from a 4-Row Monotone `RowPrec` Chain -/

private lemma not_rowPrec_four_chain {w : List (Fin 6 × Fin 6)}
    (hw : (gridGraph 6 6).Represents w)
    (hrow : ∀ j : Fin 6, rowSubword w j = pathWord 6)
    (hcnt : ∀ j x : Fin 6, w.count (j, x) = 3)
    (hf21 : ∀ j : Fin 6, HasOccFactor w (j, 2) 1 (j, 1) 2)
    (hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2)
    (hf54 : ∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2)
    {r₀ r₁ r₂ r₃ : Fin 6}
    (h01 : r₀ ≠ r₁) (h12 : r₁ ≠ r₂) (h23 : r₂ ≠ r₃)
    (h02 : r₀ ≠ r₂) (hn02 : ¬ RowAdj r₀ r₂)
    (h13 : r₁ ≠ r₃) (hn13 : ¬ RowAdj r₁ r₃)
    (h03 : r₀ ≠ r₃) (hn03 : ¬ RowAdj r₀ r₃)
    (hp01 : RowPrec w r₀ r₁) (hp12 : RowPrec w r₁ r₂) (hp23 : RowPrec w r₂ r₃) :
    False := by
  have hr0 := row_chain hrow r₀
  have hr2 := row_chain hrow r₂
  have hr3 := row_chain hrow r₃
  have h050_140 := rowPrec_five_zero_lt_four_zero hw hrow hcnt hf54 h01 hp01
  have h150_240 := rowPrec_five_zero_lt_four_zero hw hrow hcnt hf54 h12 hp12
  have h240_330 := rowPrec_four_zero_lt_three_zero hw hrow hcnt hf43 h23 hp23
  have h222_051 := twoStep_two_two_lt_five_one hw hrow hcnt hf43 hf54
    h01 h12 h02 hn02 hp01 hp12
  have h242_052 := twoStep_four_two_lt_five_two hw hrow hcnt hf21 hf43 hf54
    h01 h12 h02 hn02 hp01 hp12
  have h051_250 := twoStep_five_one_lt_five_zero hw hrow hcnt hf21 hf43 hf54
    h01 h12 h02 hn02 hp01 hp12
  have h311_121 := twoStep_one_one_lt_two_one hw hrow hcnt hf21 hf43 hf54
    h12 h23 h13 hn13 hp12 hp23
  rcases hp01 with ⟨_, ⟨_, _, _, ha23, _⟩, _, _, ⟨ha50, _, _, _, _⟩⟩
  rcases hp23 with ⟨_, ⟨_, _, _, hc23, _⟩, _, ⟨_, _, hc42, hc43, _⟩, ⟨_, _, _, hc53, _⟩⟩
  have hne03 : (r₃, (2 : Fin 6)) ≠ (r₀, 5) := prod_ne_of_fst h03.symm
  have hnadj03 := gridGraph_not_adj_not_rowAdj 2 5 h03.symm (fun h ↦ hn03 h.symm)
  have h322_051 : occPos w (r₃, 2) 2 < occPos w (r₀, 5) 1 :=
    alt_force_3 hw hcnt hne03 hnadj03 (by omega) (by omega) (by omega) (by omega)
  have hne23 : (r₃, (4 : Fin 6)) ≠ (r₂, 5) := prod_ne_of_fst h23.symm
  have hnadj23 := gridGraph_not_adj_ne_col 4 5 h23.symm (by decide)
  have hnot := not_alt_ord hw hcnt hne23 hnadj23
  have hf_b : occPos w (r₃, 4) 1 < occPos w (r₂, 5) 1 :=
    occPos_lt_left_fused hcnt (by omega) (hf54 r₂) hc43 h23.symm
  have hf_d : occPos w (r₃, 4) 2 < occPos w (r₂, 5) 2 :=
    occPos_right_lt_fused hcnt (by omega) (hf54 r₃) hc53 h23
  exact hnot ⟨by omega, by omega, hf_b, by omega, hf_d⟩

/-! ### Main Errata Counterexample on `gridGraph 6 6` -/

/-- No word representing `gridGraph 6 6` can simultaneously make every row's induced subword
equal to `pathWord 6` and contain all specified contiguous two-letter occurrence factors in
every row. -/
theorem not_exists_represents_gridGraph_six_six_all_rows_factors :
    ¬ ∃ w : List (Fin 6 × Fin 6),
      (gridGraph 6 6).Represents w ∧
      (∀ j : Fin 6, rowSubword w j = pathWord 6) ∧
      (∀ j : Fin 6, ∀ t : ℕ, 1 ≤ t → ∀ ht : t < 6 / 2,
        HasOccFactor w (j, ⟨2 * t, by omega⟩) 1 (j, ⟨2 * t - 1, by omega⟩) 2) ∧
      (∀ j : Fin 6, HasOccFactor w (j, 5) 1 (j, 4) 2) := by
  rintro ⟨w, hw, hrow, hf, hf54⟩
  have hcnt : ∀ j x : Fin 6, w.count (j, x) = 3 := count_eq_three hrow
  have hf21 : ∀ j : Fin 6, HasOccFactor w (j, 2) 1 (j, 1) 2 := by
    intro j
    simpa using hf j 1 (by omega) (by omega)
  have hf43 : ∀ j : Fin 6, HasOccFactor w (j, 4) 1 (j, 3) 2 := by
    intro j
    simpa using hf j 2 (by omega) (by omega)
  have h01 := rowPrec_or_of_rowAdj hw hrow hcnt hf21 hf43 hf54
    (r := 0) (s := 1) (Or.inl rfl)
  have h12 := rowPrec_or_of_rowAdj hw hrow hcnt hf21 hf43 hf54
    (r := 1) (s := 2) (Or.inl rfl)
  have h23 := rowPrec_or_of_rowAdj hw hrow hcnt hf21 hf43 hf54
    (r := 2) (s := 3) (Or.inl rfl)
  have h34 := rowPrec_or_of_rowAdj hw hrow hcnt hf21 hf43 hf54
    (r := 3) (s := 4) (Or.inl rfl)
  have h45 := rowPrec_or_of_rowAdj hw hrow hcnt hf21 hf43 hf54
    (r := 4) (s := 5) (Or.inl rfl)
  rcases h23 with hp23 | hp32
  · have hp34 : RowPrec w 3 4 := h34.resolve_right (fun hp43 ↦
      not_rowPrec_peak hw hrow hcnt hf43 hf54
        (by decide) (by decide) (by decide) (by simp [RowAdj]) hp23 hp43)
    have hp45 : RowPrec w 4 5 := h45.resolve_right (fun hp54 ↦
      not_rowPrec_peak hw hrow hcnt hf43 hf54
        (by decide) (by decide) (by decide) (by simp [RowAdj]) hp34 hp54)
    exact not_rowPrec_four_chain hw hrow hcnt hf21 hf43 hf54
      (by decide) (by decide) (by decide)
      (by decide) (by simp [RowAdj])
      (by decide) (by simp [RowAdj])
      (by decide) (by simp [RowAdj])
      hp23 hp34 hp45
  · have hp21 : RowPrec w 2 1 := h12.resolve_left (fun hp12 ↦
      not_rowPrec_peak hw hrow hcnt hf43 hf54
        (by decide) (by decide) (by decide) (by simp [RowAdj]) hp12 hp32)
    have hp10 : RowPrec w 1 0 := h01.resolve_left (fun hp01 ↦
      not_rowPrec_peak hw hrow hcnt hf43 hf54
        (by decide) (by decide) (by decide) (by simp [RowAdj]) hp01 hp21)
    exact not_rowPrec_four_chain hw hrow hcnt hf21 hf43 hf54
      (by decide) (by decide) (by decide)
      (by decide) (by simp [RowAdj])
      (by decide) (by simp [RowAdj])
      (by decide) (by simp [RowAdj])
      hp32 hp21 hp10

end Papers.arxiv_2507_16469
