module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaipattana Juntarapomdach, Teeradej
   Kittipassorn, "Transparent Rectangle Visibility Graphs", arXiv:2506.14522,
   https://arxiv.org/abs/2506.14522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2506_14522.BipartitePlane
public import Papers.arxiv_2506_14522.CyclePowers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complements of Cycle Powers, $D^2_9$, Torus $D^2_{10}$, and Section 7 Open Problems

This module completes Section 6 (Theorem 6(iii)–(iv)) and formalizes Section 7 (Concluding Remarks:
concrete plane and torus representations of $D^2_9$ and $D^2_{10}$, plus the open question and three
conjectures with unconditional sharpness and conditional classification companions) of
`TRVGs.tex` (`arXiv:2506.14522v1`), proved under standard Lean
axioms.

## Main declarations

- **Theorem 6(iii) ($D^a_n$ non-TRVG for $a \ge 3$, $n \ge 2a + 8$)**:
  `k44CyclePowerComplEmbedding`, `not_isTRVG_cyclePowerCompl_of_ge`.
- **Theorem 6(iv) ($D^a_n$ TRVG for $a \ge 2$, $n \le 2a + 4$)**:
  `cyclePowerComplTwoAddTwoRect`, `isTRVG_cyclePowerCompl_two_mul_add_two`,
  `cyclePowerComplTwoAddThreeIso`, `isTRVG_cyclePowerCompl_two_mul_add_three`,
  `cyclePowerComplOddFourRect`, `isTRVG_cyclePowerCompl_odd_two_mul_add_four`,
  `cyclePowerComplEvenFourRect`, `isTRVG_cyclePowerCompl_even_two_mul_add_four`,
  `isTRVG_cyclePowerCompl_two_mul_add_four`, `isTRVG_cyclePowerCompl_of_le`.
- **Section 7 concrete constructions ($D^2_9$ in the plane, $D^2_{10}$ on the torus)**:
  `fig18Rect`, `pairwise_nonOverlapping_fig18Rect`, `trvgGraph_fig18Rect`,
  `isTRVG_cyclePowerCompl_nine_two`, `fig19Rect`, `pairwise_nonOverlapping_fig19Rect`,
  `torusTrvgGraph_fig19Rect`, `isTorusTRVG_cyclePowerCompl_ten_two`.
- **Section 7 open question, conjectures, and companions**:
  `PlanarNonTRVGQuestion`, `planarNonTRVGQuestion_iff_fintype`,
  `MinEdgeNonTRVGConjecture`, `not_isTRVG_and_card_edgeFinset_k35`,
  `CyclePowerComplGapConjecture`, `isTRVG_cyclePowerCompl_iff_of_gapConjecture`,
  `CycleSquareComplNonTRVGConjecture`, `isTRVG_cyclePowerCompl_two_iff_of_conjecture`.

## Source correspondence

- `TRVGs.tex` (`arXiv:2506.14522v1`):
  - Theorem 6(iii) (`\label{thm:poc}`, lines 1229–1238): `k44CyclePowerComplEmbedding`,
    `not_isTRVG_cyclePowerCompl_of_ge`.
  - Theorem 6(iv) (`\label{thm:poc}`, Figures 16–17 `\label{fig:d^a_2a+4_1}`, lines 1242–1343):
    `isTRVG_cyclePowerCompl_of_le`.
  - Section 7 (`\label{sec:conclude}`, Figures 18–19 `\label{fig:9k2reg}`, lines 1349–1518):
    `isTRVG_cyclePowerCompl_nine_two`,
    `isTorusTRVG_cyclePowerCompl_ten_two`, `PlanarNonTRVGQuestion`, `MinEdgeNonTRVGConjecture`,
    `CyclePowerComplGapConjecture`, `CycleSquareComplNonTRVGConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14522

open SimpleGraph

/-! ### Coordinate helpers for half-integer grid and integer-denominator plane/torus boxes -/

private noncomputable def halfRect (x₁ x₂ y₁ y₂ : ℕ) (hx : x₁ < x₂) (hy : y₁ < y₂) :
    PlaneRect where
  xMin := (x₁ : ℝ) / 2
  xMax := (x₂ : ℝ) / 2
  yMin := (y₁ : ℝ) / 2
  yMax := (y₂ : ℝ) / 2
  hx := div_lt_div_of_pos_right (Nat.cast_lt.mpr hx) zero_lt_two
  hy := div_lt_div_of_pos_right (Nat.cast_lt.mpr hy) zero_lt_two

private lemma nonOverlapping_halfRect_iff {x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ℕ}
    {hx : x₁ < x₂} {hy : y₁ < y₂} {hx' : x₁' < x₂'} {hy' : y₁' < y₂'} :
    (halfRect x₁ x₂ y₁ y₂ hx hy).NonOverlapping (halfRect x₁' x₂' y₁' y₂' hx' hy') ↔
      x₂ ≤ x₁' ∨ x₂' ≤ x₁ ∨ y₂ ≤ y₁' ∨ y₂' ≤ y₁ := by
  rw [PlaneRect.nonOverlapping_iff]
  simp only [halfRect, div_le_div_iff_of_pos_right (zero_lt_two' ℝ), Nat.cast_le]

private lemma see_halfRect_iff {x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ℕ}
    {hx : x₁ < x₂} {hy : y₁ < y₂} {hx' : x₁' < x₂'} {hy' : y₁' < y₂'} :
    (halfRect x₁ x₂ y₁ y₂ hx hy).See (halfRect x₁' x₂' y₁' y₂' hx' hy') ↔
      (y₁ < y₂' ∧ y₁' < y₂) ∨ (x₁ < x₂' ∧ x₁' < x₂) := by
  rw [PlaneRect.see_iff]
  simp only [halfRect, div_lt_div_iff_of_pos_right (zero_lt_two' ℝ), Nat.cast_lt]

private noncomputable def twentiethRect (c : ℤ × ℤ × ℤ × ℤ)
    (hx : c.1 < c.2.1) (hy : c.2.2.1 < c.2.2.2) : PlaneRect where
  xMin := (c.1 : ℝ) / 20
  xMax := (c.2.1 : ℝ) / 20
  yMin := (c.2.2.1 : ℝ) / 20
  yMax := (c.2.2.2 : ℝ) / 20
  hx := div_lt_div_of_pos_right (Int.cast_lt.mpr hx) (by norm_num)
  hy := div_lt_div_of_pos_right (Int.cast_lt.mpr hy) (by norm_num)

private lemma nonOverlapping_twentiethRect_iff {c₁ c₂ : ℤ × ℤ × ℤ × ℤ}
    {hx₁ : c₁.1 < c₁.2.1} {hy₁ : c₁.2.2.1 < c₁.2.2.2}
    {hx₂ : c₂.1 < c₂.2.1} {hy₂ : c₂.2.2.1 < c₂.2.2.2} :
    (twentiethRect c₁ hx₁ hy₁).NonOverlapping (twentiethRect c₂ hx₂ hy₂) ↔
      c₁.2.1 ≤ c₂.1 ∨ c₂.2.1 ≤ c₁.1 ∨ c₁.2.2.2 ≤ c₂.2.2.1 ∨ c₂.2.2.2 ≤ c₁.2.2.1 := by
  have h20 : (0 : ℝ) < 20 := by norm_num
  rw [PlaneRect.nonOverlapping_iff]
  simp only [twentiethRect, div_le_div_iff_of_pos_right h20, Int.cast_le]

private lemma see_twentiethRect_iff {c₁ c₂ : ℤ × ℤ × ℤ × ℤ}
    {hx₁ : c₁.1 < c₁.2.1} {hy₁ : c₁.2.2.1 < c₁.2.2.2}
    {hx₂ : c₂.1 < c₂.2.1} {hy₂ : c₂.2.2.1 < c₂.2.2.2} :
    (twentiethRect c₁ hx₁ hy₁).See (twentiethRect c₂ hx₂ hy₂) ↔
      (c₁.2.2.1 < c₂.2.2.2 ∧ c₂.2.2.1 < c₁.2.2.2) ∨ (c₁.1 < c₂.2.1 ∧ c₂.1 < c₁.2.1) := by
  have h20 : (0 : ℝ) < 20 := by norm_num
  rw [PlaneRect.see_iff]
  simp only [twentiethRect, div_lt_div_iff_of_pos_right h20, Int.cast_lt]

private def intArcOverlap (P a w b w' : ℤ) : Prop :=
  (a < b - P + w' ∧ b - P < a + w) ∨ (a < b + w' ∧ b < a + w) ∨
    (a < b + P + w' ∧ b + P < a + w)

private instance instDecidableIntArcOverlap (P a w b w' : ℤ) :
    Decidable (intArcOverlap P a w b w') := by
  unfold intArcOverlap; infer_instance

private lemma exists_int_shift_div_iff {P a w b w' : ℤ} (hP : 0 < P)
    (ha0 : 0 ≤ a) (haw : a + w ≤ 2 * P) (hb0 : 0 ≤ b) (hbw : b + w' ≤ 2 * P) :
    (∃ k : ℤ, (a : ℝ) / P < (b : ℝ) / P + k + (w' : ℝ) / P ∧
        (b : ℝ) / P + k < (a : ℝ) / P + (w : ℝ) / P) ↔
      intArcOverlap P a w b w' := by
  have hP_pos : (0 : ℝ) < P := Int.cast_pos.mpr hP
  have ha0' : 0 ≤ (a : ℝ) / P := div_nonneg (by exact_mod_cast ha0) hP_pos.le
  have haw' : (a : ℝ) / P + (w : ℝ) / P ≤ 2 := by
    rw [← add_div, div_le_iff₀ hP_pos]; exact_mod_cast haw
  have hb0' : 0 ≤ (b : ℝ) / P := div_nonneg (by exact_mod_cast hb0) hP_pos.le
  have hbw' : (b : ℝ) / P + (w' : ℝ) / P ≤ 2 := by
    rw [← add_div, div_le_iff₀ hP_pos]; exact_mod_cast hbw
  have hlt1 : ∀ (x y c : ℤ),
      (x : ℝ) / P < (y : ℝ) / P + c + (w' : ℝ) / P ↔ x < y + c * P + w' := fun x y c ↦ by
    have heq : (y : ℝ) / P + c + (w' : ℝ) / P = ((y + c * P + w' : ℤ) : ℝ) / P := by
      push_cast; rw [add_div, add_div, mul_div_cancel_right₀ _ hP_pos.ne']
    rw [heq, div_lt_div_iff_of_pos_right hP_pos, Int.cast_lt]
  have hlt2 : ∀ (x y c : ℤ),
      (y : ℝ) / P + c < (x : ℝ) / P + (w : ℝ) / P ↔ y + c * P < x + w := fun x y c ↦ by
    have heq1 : (y : ℝ) / P + c = ((y + c * P : ℤ) : ℝ) / P := by
      push_cast; rw [add_div, mul_div_cancel_right₀ _ hP_pos.ne']
    have heq2 : (x : ℝ) / P + (w : ℝ) / P = ((x + w : ℤ) : ℝ) / P := by
      push_cast; rw [add_div]
    rw [heq1, heq2, div_lt_div_iff_of_pos_right hP_pos, Int.cast_lt]
  unfold intArcOverlap
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk_ge : (-1 : ℤ) ≤ k := by
      by_contra! hlt
      have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    have hk_le : k ≤ 1 := by
      by_contra! hgt
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hgt
      linarith
    have h1' := (hlt1 a b k).mp h1
    have h2' := (hlt2 a b k).mp h2
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
    · left; omega
    · right; left; omega
    · right; right; omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨-1, (hlt1 a b (-1)).mpr (by omega), (hlt2 a b (-1)).mpr (by omega)⟩
    · exact ⟨0, (hlt1 a b 0).mpr (by omega), (hlt2 a b 0).mpr (by omega)⟩
    · exact ⟨1, (hlt1 a b 1).mpr (by omega), (hlt2 a b 1).mpr (by omega)⟩

/-! ### Theorem 6(iii): $D^a_n$ is not a TRVG for $a \ge 3$ and $n \ge 2a + 8$ -/

private def k44EmbFun {n a : ℕ} (hn : 2 * a + 8 ≤ n) : Fin 4 ⊕ Fin 4 → Fin n
  | .inl i => ⟨i.1, by omega⟩
  | .inr j => ⟨a + 4 + j.1, by omega⟩

/-- Induced subgraph embedding of `K_{4,4}` into `cyclePowerCompl n a` for `3 ≤ a` and
`2 * a + 8 ≤ n`, mapping the two parts to `{0, 1, 2, 3}` and `{a + 4, a + 5, a + 6, a + 7}`
(`TRVGs.tex:1229–1237`). -/
def k44CyclePowerComplEmbedding {n a : ℕ} (ha : 3 ≤ a) (hn : 2 * a + 8 ≤ n) :
    completeBipartiteGraph (Fin 4) (Fin 4) ↪g cyclePowerCompl n a where
  toFun := k44EmbFun hn
  inj' x y hxy := by
    rcases x with i | j <;> rcases y with i' | j' <;>
      simp only [k44EmbFun, Fin.ext_iff] at hxy
    · exact congrArg Sum.inl (Fin.ext hxy)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  map_rel_iff' := by
    intro x y
    change (cyclePowerCompl n a).Adj (k44EmbFun hn x) (k44EmbFun hn y) ↔
      (completeBipartiteGraph (Fin 4) (Fin 4)).Adj x y
    rw [cyclePowerCompl_adj, completeBipartiteGraph_adj]
    rcases x with i | j <;> rcases y with i' | j'
    · simp only [k44EmbFun, cyclicDist_eq_min_sub, ne_eq, Fin.ext_iff]
      refine ⟨fun ⟨_, hlt⟩ ↦ ?_, by simp⟩
      exfalso; split_ifs at hlt <;> omega
    · simp only [k44EmbFun, cyclicDist_eq_min_sub, ne_eq, Fin.ext_iff]
      refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by omega, ?_⟩⟩
      split_ifs <;> omega
    · simp only [k44EmbFun, cyclicDist_eq_min_sub, ne_eq, Fin.ext_iff]
      refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by omega, ?_⟩⟩
      split_ifs <;> omega
    · simp only [k44EmbFun, cyclicDist_eq_min_sub, ne_eq, Fin.ext_iff]
      refine ⟨fun ⟨_, hlt⟩ ↦ ?_, by simp⟩
      exfalso; split_ifs at hlt <;> omega

/-- **Theorem 6(iii)** (`\label{thm:poc}`, `TRVGs.tex:179`, `1229–1238`): for `3 ≤ a` and
`2 * a + 8 ≤ n`, `cyclePowerCompl n a` ($D^a_n$) is not a transparent rectangle visibility graph. -/
theorem not_isTRVG_cyclePowerCompl_of_ge {n a : ℕ} (ha : 3 ≤ a) (hn : 2 * a + 8 ≤ n) :
    ¬ IsTRVG (cyclePowerCompl n a) := fun htrvg ↦
  not_isTRVG_completeBipartiteGraph_four_four
    (htrvg.of_embedding (k44CyclePowerComplEmbedding ha hn))

/-! ### Theorem 6(iv): $D^a_n$ is a TRVG for $a \ge 2$ and $n \le 2a + 4$ -/

/-- Antipodal-matching plane rectangle representation of `cyclePowerCompl (2 * a + 2) a`:
each antipodal pair `{k, k + a + 1}` (`0 ≤ k ≤ a`) is placed as horizontally adjacent unit squares
`[2k, 2k + 1] × [2k, 2k + 1]` and `[2k + 1, 2k + 2] × [2k, 2k + 1]`. -/
noncomputable def cyclePowerComplTwoAddTwoRect (a : ℕ) (u : Fin (2 * a + 2)) : PlaneRect :=
  if u.1 < a + 1 then
    halfRect (4 * u.1) (4 * u.1 + 2) (4 * u.1) (4 * u.1 + 2) (by omega) (by omega)
  else
    let k := u.1 - (a + 1)
    halfRect (4 * k + 2) (4 * k + 4) (4 * k) (4 * k + 2) (by omega) (by omega)

/-- For every `a : ℕ`, `cyclePowerCompl (2 * a + 2) a` is a plane TRVG. -/
theorem isTRVG_cyclePowerCompl_two_mul_add_two (a : ℕ) :
    IsTRVG (cyclePowerCompl (2 * a + 2) a) := by
  rw [isTRVG_def]
  refine ⟨cyclePowerComplTwoAddTwoRect a, fun u v huv ↦ ?_, ?_⟩
  · have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
    dsimp only [cyclePowerComplTwoAddTwoRect]
    split_ifs <;> rw [nonOverlapping_halfRect_iff] <;> omega
  · ext u v
    rw [cyclePowerCompl_adj, trvgGraph_adj]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
      simp only [huv, ne_eq, not_false_eq_true, true_and, cyclicDist_eq_min_sub]
      dsimp only [cyclePowerComplTwoAddTwoRect]
      split_ifs <;> rw [see_halfRect_iff] <;> omega

private def strideVal (a u : ℕ) : ℕ :=
  if u = 0 then 0
  else if u ≤ a + 1 then 2 * a + 3 - 2 * u
  else 2 * (2 * a + 3 - u)

private def strideInvVal (a x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x % 2 = 1 then a + 1 - x / 2
  else 2 * a + 3 - x / 2

private lemma strideVal_lt {a : ℕ} (u : Fin (2 * a + 3)) : strideVal a u.1 < 2 * a + 3 := by
  dsimp only [strideVal]; split_ifs <;> omega

private lemma strideInvVal_lt {a : ℕ} (x : Fin (2 * a + 3)) : strideInvVal a x.1 < 2 * a + 3 := by
  dsimp only [strideInvVal]; split_ifs <;> omega

/-- Explicit graph isomorphism `cyclePowerCompl (2 * a + 3) a ≃g cycleGraph (2 * a + 3)` for
`1 ≤ a`, whose inverse acts on `Fin (2 * a + 3)` as multiplication by `a + 1` modulo `2 * a + 3`
(`2 * (a + 1) ≡ -1 [MOD 2 * a + 3]`, sending cyclic distance `1` to `a + 1`). -/
def cyclePowerComplTwoAddThreeIso (a : ℕ) (ha : 1 ≤ a) :
    cyclePowerCompl (2 * a + 3) a ≃g cycleGraph (2 * a + 3) where
  toFun u := ⟨strideVal a u.1, strideVal_lt u⟩
  invFun x := ⟨strideInvVal a x.1, strideInvVal_lt x⟩
  left_inv u := by
    ext
    dsimp only [strideVal, strideInvVal]
    split_ifs <;> omega
  right_inv x := by
    ext
    dsimp only [strideVal, strideInvVal]
    split_ifs <;> omega
  map_rel_iff' := by
    intro u v
    rw [← graphPower_one (cycleGraph (2 * a + 3))]
    change (cyclePower (2 * a + 3) 1).Adj ⟨strideVal a u.1, strideVal_lt u⟩
        ⟨strideVal a v.1, strideVal_lt v⟩ ↔
      (cyclePowerCompl (2 * a + 3) a).Adj u v
    rw [cyclePower_adj, cyclePowerCompl_adj, cyclicDist_eq_min_sub, cyclicDist_eq_min_sub]
    simp only [ne_eq, Fin.ext_iff]
    dsimp only [strideVal]
    split_ifs <;> omega

/-- For `1 ≤ a`, `cyclePowerCompl (2 * a + 3) a` is a plane TRVG (`TRVGs.tex:1243`). -/
theorem isTRVG_cyclePowerCompl_two_mul_add_three {a : ℕ} (ha : 1 ≤ a) :
    IsTRVG (cyclePowerCompl (2 * a + 3) a) :=
  IsTRVG.of_iso (cyclePowerComplTwoAddThreeIso a ha) (isTRVG_cycleGraph (2 * a + 3))

private def oddFourCoords (m u : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if u ≤ 2 * m + 1 then
    (2 * u + 1, 2 * u + 3, 2 * u, 2 * u + 2)
  else if u = 2 * m + 2 then
    (0, 2, 4 * m + 4, 4 * m + 6)
  else if u = 2 * m + 3 then
    (2, 4, 4 * m + 6, 4 * m + 8)
  else if u = 4 * m + 5 then
    (4 * m + 4, 4 * m + 5, 4 * m + 5, 4 * m + 7)
  else if u % 2 = 0 then
    (u + 2 * m + 1, u + 2 * m + 3, 2 * (u - (2 * m + 4)) + 1, 2 * (u - (2 * m + 4)) + 5)
  else
    (2 * (u - (2 * m + 3)), 2 * (u - (2 * m + 3)) + 4, u + 2 * m + 3, u + 2 * m + 5)

private lemma oddFourCoords_wf (m u : ℕ) :
    (oddFourCoords m u).1 < (oddFourCoords m u).2.1 ∧
      (oddFourCoords m u).2.2.1 < (oddFourCoords m u).2.2.2 := by
  dsimp only [oddFourCoords]; split_ifs <;> dsimp only <;> omega

/-- Explicit Figure 16 plane rectangle representation of `cyclePowerCompl (2 * a + 4) a` for odd
`a = 2 * m + 1` (`1 ≤ m`, `TRVGs.tex:1264–1304`). -/
noncomputable def cyclePowerComplOddFourRect (m : ℕ) (u : Fin (2 * (2 * m + 1) + 4)) :
    PlaneRect :=
  let c := oddFourCoords m u.1
  have hc := oddFourCoords_wf m u.1
  halfRect c.1 c.2.1 c.2.2.1 c.2.2.2 hc.1 hc.2

/-- For every `1 ≤ m`, `cyclePowerCompl (2 * (2 * m + 1) + 4) (2 * m + 1)` is a plane TRVG. -/
theorem isTRVG_cyclePowerCompl_odd_two_mul_add_four {m : ℕ} (hm : 1 ≤ m) :
    IsTRVG (cyclePowerCompl (2 * (2 * m + 1) + 4) (2 * m + 1)) := by
  have nonOv_lt : ∀ u v : Fin (2 * (2 * m + 1) + 4), u.1 < v.1 →
      (cyclePowerComplOddFourRect m u).NonOverlapping (cyclePowerComplOddFourRect m v) := by
    intro u v hlt
    dsimp only [cyclePowerComplOddFourRect]
    rw [nonOverlapping_halfRect_iff]
    dsimp only [oddFourCoords]
    split_ifs <;> dsimp only <;> omega
  have see_lt : ∀ u v : Fin (2 * (2 * m + 1) + 4), u.1 < v.1 →
      ((cyclePowerComplOddFourRect m u).See (cyclePowerComplOddFourRect m v) ↔
        2 * m + 1 < cyclicDist (2 * (2 * m + 1) + 4) u v) := by
    intro u v hlt
    rw [cyclicDist_eq_min_sub, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    dsimp only [cyclePowerComplOddFourRect]
    rw [see_halfRect_iff]
    dsimp only [oddFourCoords]
    split_ifs <;> dsimp only <;> omega
  rw [isTRVG_def]
  refine ⟨cyclePowerComplOddFourRect m, fun u v huv ↦ ?_, ?_⟩
  · rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · exact nonOv_lt u v hlt
    · exact absurd (Fin.ext heq) huv
    · exact (nonOv_lt v u hgt).symm
  · ext u v
    rw [cyclePowerCompl_adj, trvgGraph_adj]
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · have hne : u ≠ v := fun h ↦ by subst h; omega
      simp [hne, see_lt u v hlt]
    · have heq' : u = v := Fin.ext heq
      subst heq'; simp
    · have hne : u ≠ v := fun h ↦ by subst h; omega
      rw [cyclicDist_comm]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨hne, ((see_lt v u hgt).mpr h).symm⟩,
        fun ⟨_, h⟩ ↦ ⟨hne, (see_lt v u hgt).mp h.symm⟩⟩

private def evenFourCoords (m u : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if u ≤ 2 * m then
    (2 * u + 1, 2 * u + 3, 2 * u, 2 * u + 2)
  else if u = 2 * m + 1 then
    (0, 2, 4 * m + 2, 4 * m + 4)
  else if u = 2 * m + 2 then
    (4 * m + 3, 4 * m + 5, 1, 3)
  else if u = 4 * m + 3 then
    (4 * m + 2, 4 * m + 4, 4 * m + 3, 4 * m + 4)
  else if u % 2 = 0 then
    (u + 2 * m + 1, u + 2 * m + 3, 2 * (u - (2 * m + 2)) - 1, 2 * (u - (2 * m + 2)) + 3)
  else
    (2 * (u - (2 * m + 3)) + 2, 2 * (u - (2 * m + 3)) + 6, u + 2 * m + 1, u + 2 * m + 3)

private lemma evenFourCoords_wf (m u : ℕ) :
    (evenFourCoords m u).1 < (evenFourCoords m u).2.1 ∧
      (evenFourCoords m u).2.2.1 < (evenFourCoords m u).2.2.2 := by
  dsimp only [evenFourCoords]; split_ifs <;> dsimp only <;> omega

/-- Explicit Figure 17 plane rectangle representation of `cyclePowerCompl (2 * a + 4) a` for even
`a = 2 * m` (`1 ≤ m`, `TRVGs.tex:1305–1343`). -/
noncomputable def cyclePowerComplEvenFourRect (m : ℕ) (u : Fin (2 * (2 * m) + 4)) :
    PlaneRect :=
  let c := evenFourCoords m u.1
  have hc := evenFourCoords_wf m u.1
  halfRect c.1 c.2.1 c.2.2.1 c.2.2.2 hc.1 hc.2

/-- For every `1 ≤ m`, `cyclePowerCompl (2 * (2 * m) + 4) (2 * m)` is a plane TRVG. -/
theorem isTRVG_cyclePowerCompl_even_two_mul_add_four {m : ℕ} (hm : 1 ≤ m) :
    IsTRVG (cyclePowerCompl (2 * (2 * m) + 4) (2 * m)) := by
  have nonOv_lt : ∀ u v : Fin (2 * (2 * m) + 4), u.1 < v.1 →
      (cyclePowerComplEvenFourRect m u).NonOverlapping (cyclePowerComplEvenFourRect m v) := by
    intro u v hlt
    dsimp only [cyclePowerComplEvenFourRect]
    rw [nonOverlapping_halfRect_iff]
    dsimp only [evenFourCoords]
    split_ifs <;> dsimp only <;> omega
  have see_lt : ∀ u v : Fin (2 * (2 * m) + 4), u.1 < v.1 →
      ((cyclePowerComplEvenFourRect m u).See (cyclePowerComplEvenFourRect m v) ↔
        2 * m < cyclicDist (2 * (2 * m) + 4) u v) := by
    intro u v hlt
    rw [cyclicDist_eq_min_sub, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    dsimp only [cyclePowerComplEvenFourRect]
    rw [see_halfRect_iff]
    dsimp only [evenFourCoords]
    split_ifs <;> dsimp only <;> omega
  rw [isTRVG_def]
  refine ⟨cyclePowerComplEvenFourRect m, fun u v huv ↦ ?_, ?_⟩
  · rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · exact nonOv_lt u v hlt
    · exact absurd (Fin.ext heq) huv
    · exact (nonOv_lt v u hgt).symm
  · ext u v
    rw [cyclePowerCompl_adj, trvgGraph_adj]
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · have hne : u ≠ v := fun h ↦ by subst h; omega
      simp [hne, see_lt u v hlt]
    · have heq' : u = v := Fin.ext heq
      subst heq'; simp
    · have hne : u ≠ v := fun h ↦ by subst h; omega
      rw [cyclicDist_comm]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨hne, ((see_lt v u hgt).mpr h).symm⟩,
        fun ⟨_, h⟩ ↦ ⟨hne, (see_lt v u hgt).mp h.symm⟩⟩

/-- For `2 ≤ a`, `cyclePowerCompl (2 * a + 4) a` ($D^a_{2a+4}$) is a plane TRVG
(`TRVGs.tex:1244–1343`). -/
theorem isTRVG_cyclePowerCompl_two_mul_add_four {a : ℕ} (ha : 2 ≤ a) :
    IsTRVG (cyclePowerCompl (2 * a + 4) a) := by
  rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
  · exact isTRVG_cyclePowerCompl_even_two_mul_add_four (by omega)
  · exact isTRVG_cyclePowerCompl_odd_two_mul_add_four (by omega)

/-- **Theorem 6(iv)** (`\label{thm:poc}`, `TRVGs.tex:180`, `1242–1343`): for `2 ≤ a` and
`n ≤ 2 * a + 4`, `cyclePowerCompl n a` ($D^a_n$) is a transparent rectangle visibility graph. -/
theorem isTRVG_cyclePowerCompl_of_le {n a : ℕ} (ha : 2 ≤ a) (hn : n ≤ 2 * a + 4) :
    IsTRVG (cyclePowerCompl n a) := by
  by_cases h1 : n ≤ 2 * a + 1
  · rw [cyclePowerCompl_eq_bot_of_le h1]
    exact isTRVG_bot_of_finite
  · rcases (show n = 2 * a + 2 ∨ n = 2 * a + 3 ∨ n = 2 * a + 4 by omega) with rfl | rfl | rfl
    · exact isTRVG_cyclePowerCompl_two_mul_add_two a
    · exact isTRVG_cyclePowerCompl_two_mul_add_three (by omega)
    · exact isTRVG_cyclePowerCompl_two_mul_add_four ha

/-! ### Section 7: Concrete plane representation of $D^2_9$ (Figure 18) -/

/-- Twentieth-unit integer coordinates `20 * (xMin, xMax, yMin, yMax)` for the nine rectangles of
Figure 18 (`\label{fig:9k2reg}`, `TRVGs.tex:1386–1442`), matching `[-4.4, -3] × [0.1, 0.75]`, etc.
exactly upon division by `20`. -/
private def fig18Coords : Fin 9 → ℤ × ℤ × ℤ × ℤ
  | ⟨0, _⟩ => (-88, -60, 2, 15)
  | ⟨1, _⟩ => (-60, -45, 15, 45)
  | ⟨2, _⟩ => (-45, -32, 45, 75)
  | ⟨3, _⟩ => (-88, -75, 75, 105)
  | ⟨4, _⟩ => (-75, -45, 105, 118)
  | ⟨5, _⟩ => (-45, -32, 2, 30)
  | ⟨6, _⟩ => (-88, -75, 30, 60)
  | ⟨7, _⟩ => (-60, -45, 60, 90)
  | ⟨8, _⟩ => (-45, -32, 90, 118)

private lemma fig18Coords_wf :
    ∀ u : Fin 9, (fig18Coords u).1 < (fig18Coords u).2.1 ∧
      (fig18Coords u).2.2.1 < (fig18Coords u).2.2.2 := by decide

/-- Exact Figure 18 plane rectangle configuration realizing `cyclePowerCompl 9 2` ($D^2_9$,
`TRVGs.tex:1386–1442`). -/
noncomputable def fig18Rect (u : Fin 9) : PlaneRect :=
  twentiethRect (fig18Coords u) (fig18Coords_wf u).1 (fig18Coords_wf u).2

/-- The nine plane rectangles in `fig18Rect` are pairwise non-overlapping. -/
theorem pairwise_nonOverlapping_fig18Rect :
    Pairwise fun u v : Fin 9 ↦ (fig18Rect u).NonOverlapping (fig18Rect v) := by
  have hdec : ∀ u v : Fin 9, u ≠ v →
      ((fig18Coords u).2.1 ≤ (fig18Coords v).1 ∨ (fig18Coords v).2.1 ≤ (fig18Coords u).1 ∨
        (fig18Coords u).2.2.2 ≤ (fig18Coords v).2.2.1 ∨
        (fig18Coords v).2.2.2 ≤ (fig18Coords u).2.2.1) := by decide
  intro u v huv
  dsimp only [fig18Rect]
  rw [nonOverlapping_twentiethRect_iff]
  exact hdec u v huv

/-- The transparent rectangle visibility graph of `fig18Rect` is `cyclePowerCompl 9 2` ($D^2_9$). -/
theorem trvgGraph_fig18Rect : trvgGraph fig18Rect = cyclePowerCompl 9 2 := by
  have hdec : ∀ u v : Fin 9,
      (u ≠ v ∧ (((fig18Coords u).2.2.1 < (fig18Coords v).2.2.2 ∧
          (fig18Coords v).2.2.1 < (fig18Coords u).2.2.2) ∨
        ((fig18Coords u).1 < (fig18Coords v).2.1 ∧
          (fig18Coords v).1 < (fig18Coords u).2.1))) ↔
        (u ≠ v ∧ 2 < min ((u.1 + 9 - v.1) % 9) ((v.1 + 9 - u.1) % 9)) := by decide
  ext u v
  rw [trvgGraph_adj, cyclePowerCompl_adj, cyclicDist_def]
  dsimp only [fig18Rect]
  rw [see_twentiethRect_iff]
  exact hdec u v

/-- `cyclePowerCompl 9 2` ($D^2_9$) is a plane transparent rectangle visibility graph
(`TRVGs.tex:1375`, Figure 18 `\label{fig:9k2reg}`). -/
theorem isTRVG_cyclePowerCompl_nine_two : IsTRVG (cyclePowerCompl 9 2) := by
  rw [isTRVG_def]
  exact ⟨fig18Rect, pairwise_nonOverlapping_fig18Rect, trvgGraph_fig18Rect.symm⟩

/-! ### Section 7: Concrete torus representation of $D^2_{10}$ (Figure 19) -/

/-- Tenth-unit raw coordinates `(10 * x0_raw, 10 * w_raw, 10 * y0_raw, 10 * h_raw)` of
`v_1, ..., v_{10}` inside `[-4.4, -1.1] × [0.1, 4.4]` in Figure 19 (`\label{fig:10k2regtorus}`,
`TRVGs.tex:1448–1476`), where `v_7` (`⟨6, _⟩`) wraps across `-1.1 ≡ -4.4` with `x0_raw = -1.5`
and width `0.4 + 0.4 = 0.8`. -/
private def fig19RawTenths : Fin 10 → ℤ × ℤ × ℤ × ℤ
  | ⟨0, _⟩ => (-40, 10, 1, 9)
  | ⟨1, _⟩ => (-30, 10, 10, 10)
  | ⟨2, _⟩ => (-20, 9, 20, 10)
  | ⟨3, _⟩ => (-44, 9, 30, 10)
  | ⟨4, _⟩ => (-35, 10, 40, 4)
  | ⟨5, _⟩ => (-25, 10, 1, 4)
  | ⟨6, _⟩ => (-15, 8, 5, 10)
  | ⟨7, _⟩ => (-40, 10, 15, 10)
  | ⟨8, _⟩ => (-30, 10, 25, 10)
  | ⟨9, _⟩ => (-20, 9, 35, 9)

/-- Integer numerators `(33 * x0, 33 * w, 43 * y0, 43 * h)` after normalizing Figure 19 by
`(x + 4.4) / 3.3` and `(y - 0.1) / 4.3`. -/
private def fig19Coords (u : Fin 10) : ℤ × ℤ × ℤ × ℤ :=
  let r := fig19RawTenths u
  (r.1 + 44, r.2.1, r.2.2.1 - 1, r.2.2.2)

private lemma fig19Coords_bounds :
    ∀ u : Fin 10,
      0 ≤ (fig19Coords u).1 ∧ 0 < (fig19Coords u).2.1 ∧ (fig19Coords u).2.1 < 33 ∧
        (fig19Coords u).1 + (fig19Coords u).2.1 ≤ 2 * 33 ∧
      0 ≤ (fig19Coords u).2.2.1 ∧ 0 < (fig19Coords u).2.2.2 ∧ (fig19Coords u).2.2.2 < 43 ∧
        (fig19Coords u).2.2.1 + (fig19Coords u).2.2.2 ≤ 2 * 43 := by decide

/-- Exact Figure 19 torus rectangle configuration on `(ℝ/ℤ)²` realizing `cyclePowerCompl 10 2`
($D^2_{10}$, `TRVGs.tex:1444–1518`), obtained by normalizing
`[-4.4, -1.1] × [0.1, 4.4]` via `(x + 4.4) / 3.3` and `(y - 0.1) / 4.3`. -/
noncomputable def fig19Rect (u : Fin 10) : TorusRect where
  x0 := ((fig19Coords u).1 : ℝ) / 33
  w := ((fig19Coords u).2.1 : ℝ) / 33
  y0 := ((fig19Coords u).2.2.1 : ℝ) / 43
  h := ((fig19Coords u).2.2.2 : ℝ) / 43
  hw_pos := div_pos (Int.cast_pos.mpr (fig19Coords_bounds u).2.1) (by norm_num)
  hw_lt := (div_lt_one (by norm_num)).mpr (by exact_mod_cast (fig19Coords_bounds u).2.2.1)
  hh_pos := div_pos (Int.cast_pos.mpr (fig19Coords_bounds u).2.2.2.2.2.1) (by norm_num)
  hh_lt := (div_lt_one (by norm_num)).mpr
    (by exact_mod_cast (fig19Coords_bounds u).2.2.2.2.2.2.1)

private lemma fig19Rect_seeHoriz_iff (u v : Fin 10) :
    (fig19Rect u).SeeHoriz (fig19Rect v) ↔
      intArcOverlap 43 (fig19Coords u).2.2.1 (fig19Coords u).2.2.2
        (fig19Coords v).2.2.1 (fig19Coords v).2.2.2 := by
  have hu := fig19Coords_bounds u
  have hv := fig19Coords_bounds v
  rw [TorusRect.seeHoriz_iff]
  dsimp only [fig19Rect]
  exact exists_int_shift_div_iff (P := 43) (by decide)
    hu.2.2.2.2.1 hu.2.2.2.2.2.2.2 hv.2.2.2.2.1 hv.2.2.2.2.2.2.2

private lemma fig19Rect_seeVert_iff (u v : Fin 10) :
    (fig19Rect u).SeeVert (fig19Rect v) ↔
      intArcOverlap 33 (fig19Coords u).1 (fig19Coords u).2.1
        (fig19Coords v).1 (fig19Coords v).2.1 := by
  have hu := fig19Coords_bounds u
  have hv := fig19Coords_bounds v
  rw [TorusRect.seeVert_iff]
  dsimp only [fig19Rect]
  exact exists_int_shift_div_iff (P := 33) (by decide)
    hu.1 hu.2.2.2.1 hv.1 hv.2.2.2.1

/-- The ten torus rectangles in `fig19Rect` are pairwise non-overlapping on `(ℝ/ℤ)²`. -/
theorem pairwise_nonOverlapping_fig19Rect :
    Pairwise fun u v : Fin 10 ↦ (fig19Rect u).NonOverlapping (fig19Rect v) := by
  have hdec : ∀ u v : Fin 10, u ≠ v →
      ¬ (intArcOverlap 43 (fig19Coords u).2.2.1 (fig19Coords u).2.2.2
          (fig19Coords v).2.2.1 (fig19Coords v).2.2.2 ∧
        intArcOverlap 33 (fig19Coords u).1 (fig19Coords u).2.1
          (fig19Coords v).1 (fig19Coords v).2.1) := by decide
  intro u v huv
  rw [TorusRect.nonOverlapping_iff_not_seeHoriz_or_not_seeVert, fig19Rect_seeHoriz_iff,
    fig19Rect_seeVert_iff]
  exact hdec u v huv

/-- The torus transparent rectangle visibility graph of `fig19Rect` is `cyclePowerCompl 10 2`
($D^2_{10}$). -/
theorem torusTrvgGraph_fig19Rect : torusTrvgGraph fig19Rect = cyclePowerCompl 10 2 := by
  have hdec : ∀ u v : Fin 10,
      (u ≠ v ∧ (intArcOverlap 43 (fig19Coords u).2.2.1 (fig19Coords u).2.2.2
          (fig19Coords v).2.2.1 (fig19Coords v).2.2.2 ∨
        intArcOverlap 33 (fig19Coords u).1 (fig19Coords u).2.1
          (fig19Coords v).1 (fig19Coords v).2.1)) ↔
        (u ≠ v ∧ 2 < min ((u.1 + 10 - v.1) % 10) ((v.1 + 10 - u.1) % 10)) := by decide
  ext u v
  rw [torusTrvgGraph_adj, TorusRect.see_def, fig19Rect_seeHoriz_iff, fig19Rect_seeVert_iff,
    cyclePowerCompl_adj, cyclicDist_def]
  exact hdec u v

/-- `cyclePowerCompl 10 2` ($D^2_{10}$) is a transparent rectangle visibility graph with respect to
the torus (`TRVGs.tex:1376`, Figure 19 `\label{fig:10k2regtorus}`). -/
theorem isTorusTRVG_cyclePowerCompl_ten_two : IsTorusTRVG (cyclePowerCompl 10 2) := by
  rw [isTorusTRVG_def]
  exact ⟨fig19Rect, pairwise_nonOverlapping_fig19Rect, torusTrvgGraph_fig19Rect.symm⟩

/-! ### Section 7: Open question, three conjectures, and companion characterizations -/

/-- **Section 7 Open Question** (`TRVGs.tex:1355–1358`): is there a finite planar simple graph that
is not a transparent rectangle visibility graph? -/
def PlanarNonTRVGQuestion : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsWagnerPlanar ∧ ¬ IsTRVG G

/-- Definitional unfolding of `PlanarNonTRVGQuestion`. -/
lemma planarNonTRVGQuestion_def :
    PlanarNonTRVGQuestion =
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsWagnerPlanar ∧ ¬ IsTRVG G := by rfl

/-- Unfolding characterization of `PlanarNonTRVGQuestion`. -/
@[simp]
theorem planarNonTRVGQuestion_iff :
    PlanarNonTRVGQuestion ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsWagnerPlanar ∧ ¬ IsTRVG G := by rfl

/-- `PlanarNonTRVGQuestion` is equivalent to the existence of an arbitrary finite vertex type `V`
and a Wagner-planar graph `G : SimpleGraph V` that is not a TRVG. -/
theorem planarNonTRVGQuestion_iff_fintype :
    PlanarNonTRVGQuestion ↔
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.IsWagnerPlanar ∧ ¬ IsTRVG G := by
  constructor
  · rintro ⟨n, G, hplan, hnot⟩
    exact ⟨Fin n, inferInstance, G, hplan, hnot⟩
  · rintro ⟨V, _, G, hplan, hnot⟩
    let e := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    have he : G ≃g G' := ⟨e, by intro u v; simp [G']⟩
    exact ⟨Fintype.card V, G', he.isWagnerPlanar_iff.mp hplan,
      fun htrvg ↦ hnot ((Iso.isTRVG_iff he).mpr htrvg)⟩

/-- **Section 7 Conjecture 1** (`TRVGs.tex:1362–1365`): every finite simple graph with fewer than
`15` edges is a TRVG (equivalently, `K_{3,5}` has the minimum number of edges among all finite
non-TRVGs). -/
def MinEdgeNonTRVGConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.edgeFinset.card < 15 → IsTRVG G

/-- Definitional unfolding of `MinEdgeNonTRVGConjecture`. -/
lemma minEdgeNonTRVGConjecture_def :
    MinEdgeNonTRVGConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.edgeFinset.card < 15 → IsTRVG G := by rfl

/-- Unfolding characterization of `MinEdgeNonTRVGConjecture`. -/
@[simp]
theorem minEdgeNonTRVGConjecture_iff :
    MinEdgeNonTRVGConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.edgeFinset.card < 15 → IsTRVG G := by rfl

/-- Unconditional sharpness companion for `MinEdgeNonTRVGConjecture` (`TRVGs.tex:1360–1365`):
`K_{3,5}` is not a plane TRVG and has exactly `15` edges. -/
theorem not_isTRVG_and_card_edgeFinset_k35 :
    ¬ IsTRVG (completeBipartiteGraph (Fin 3) (Fin 5)) ∧
      (completeBipartiteGraph (Fin 3) (Fin 5)).edgeSet.encard = 15 ∧
      ∀ [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 5)).Adj],
        (completeBipartiteGraph (Fin 3) (Fin 5)).edgeFinset.card = 15 := by
  have henc := encard_edgeSet_completeBipartiteGraph (W₁ := Fin 3) (W₂ := Fin 5)
  rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at henc
  refine ⟨not_isTRVG_completeBipartiteGraph_three_five, ?_, fun {_} ↦ ?_⟩
  · rw [henc]; norm_num
  · rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard] at henc
    have hnat : (completeBipartiteGraph (Fin 3) (Fin 5)).edgeFinset.card =
        Fintype.card (Fin 3) * Fintype.card (Fin 5) := by exact_mod_cast henc
    simpa using hnat

/-- **Section 7 Conjecture 2** (`TRVGs.tex:1369–1371`): for `3 ≤ a` and `2 * a + 5 ≤ n ≤ 2 * a + 7`,
`cyclePowerCompl n a` ($D^a_n$) is not a transparent rectangle visibility graph. -/
def CyclePowerComplGapConjecture : Prop :=
  ∀ n a : ℕ, 3 ≤ a → 2 * a + 5 ≤ n → n ≤ 2 * a + 7 → ¬ IsTRVG (cyclePowerCompl n a)

/-- Definitional unfolding of `CyclePowerComplGapConjecture`. -/
lemma cyclePowerComplGapConjecture_def :
    CyclePowerComplGapConjecture =
      ∀ n a : ℕ, 3 ≤ a → 2 * a + 5 ≤ n → n ≤ 2 * a + 7 →
        ¬ IsTRVG (cyclePowerCompl n a) := by rfl

/-- Unfolding characterization of `CyclePowerComplGapConjecture`. -/
@[simp]
theorem cyclePowerComplGapConjecture_iff :
    CyclePowerComplGapConjecture ↔
      ∀ n a : ℕ, 3 ≤ a → 2 * a + 5 ≤ n → n ≤ 2 * a + 7 →
        ¬ IsTRVG (cyclePowerCompl n a) := by rfl

/-- Conditional on `CyclePowerComplGapConjecture`, Theorem 6(iii)–(iv) completely characterizes
when `cyclePowerCompl n a` ($D^a_n$, `3 ≤ a`) is a plane TRVG: `IsTRVG (cyclePowerCompl n a)` holds
if and only if `n ≤ 2 * a + 4`. -/
theorem isTRVG_cyclePowerCompl_iff_of_gapConjecture (h : CyclePowerComplGapConjecture)
    {n a : ℕ} (ha : 3 ≤ a) :
    IsTRVG (cyclePowerCompl n a) ↔ n ≤ 2 * a + 4 := by
  refine ⟨fun htrvg ↦ ?_, isTRVG_cyclePowerCompl_of_le (by omega)⟩
  by_contra! hgt
  rcases (show n ≤ 2 * a + 7 ∨ 2 * a + 8 ≤ n by omega) with hmid | hge
  · exact h n a ha (by omega) hmid htrvg
  · exact not_isTRVG_cyclePowerCompl_of_ge ha hge htrvg

/-- **Section 7 Conjecture 3** (`TRVGs.tex:1382–1384`): for `10 ≤ n`, `cyclePowerCompl n 2`
($D^2_n$) is not a plane transparent rectangle visibility graph. -/
def CycleSquareComplNonTRVGConjecture : Prop :=
  ∀ n : ℕ, 10 ≤ n → ¬ IsTRVG (cyclePowerCompl n 2)

/-- Definitional unfolding of `CycleSquareComplNonTRVGConjecture`. -/
lemma cycleSquareComplNonTRVGConjecture_def :
    CycleSquareComplNonTRVGConjecture =
      ∀ n : ℕ, 10 ≤ n → ¬ IsTRVG (cyclePowerCompl n 2) := by rfl

/-- Unfolding characterization of `CycleSquareComplNonTRVGConjecture`. -/
@[simp]
theorem cycleSquareComplNonTRVGConjecture_iff :
    CycleSquareComplNonTRVGConjecture ↔
      ∀ n : ℕ, 10 ≤ n → ¬ IsTRVG (cyclePowerCompl n 2) := by rfl

/-- Conditional on `CycleSquareComplNonTRVGConjecture`, Theorem 6(iv) (`n ≤ 8`) together with
Figure 18 (`n = 9`) completely characterizes when `cyclePowerCompl n 2` ($D^2_n$) is a plane TRVG:
`IsTRVG (cyclePowerCompl n 2)` holds if and only if `n ≤ 9`. -/
theorem isTRVG_cyclePowerCompl_two_iff_of_conjecture (h : CycleSquareComplNonTRVGConjecture)
    (n : ℕ) :
    IsTRVG (cyclePowerCompl n 2) ↔ n ≤ 9 := by
  refine ⟨fun htrvg ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hgt
    exact h n (by omega) htrvg
  · rcases (show n ≤ 8 ∨ n = 9 by omega) with h8 | rfl
    · exact isTRVG_cyclePowerCompl_of_le (by decide) h8
    · exact isTRVG_cyclePowerCompl_nine_two

end Papers.arxiv_2506_14522
