module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Diophantine approximation of
   multiple zeta-star values", arXiv:2503.23286, https://arxiv.org/abs/2503.23286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23286.ZetaStarCorrespondence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Zeta-Star Half-Open Cells, Partition Identities, and Divergent Dyadic Products

This module formalizes, under standard Lean axioms, Lemma `\label{prod}`, the half-open multiple
zeta-star cells $Z_{k_1, \dots, k_r}$, their pairwise disjointness, prefix-refinement and bounded
partition identities, coordinate characterization under $\eta$, and Lemma `\label{z}` from
Section 4 (`lines 800–880, 1073–1076`) of Jiangtao Li, *Diophantine approximation of multiple
zeta-star values*
(`Diophantine_approximation_of_multiple_zeta-star_values.tex`,
`arXiv:2503.23286`).

## Main declarations

- `Papers.arxiv_2503_23286.not_neg_lt_log_one_sub_half`,
  `Papers.arxiv_2503_23286.log_one_sub_lt_neg`,
  `Papers.arxiv_2503_23286.tendsto_prod_one_sub_two_rpow_neg_zero`,
  `Papers.arxiv_2503_23286.tendsto_prod_Icc_one_sub_two_rpow_neg_zero`: Lemma `\label{prod}`
  (`lines 800–814`), together with the $x = 1/2$ counterexample and sharp upper bound
  $\log(1 - x) < -x$ for the intermediate display at `line 812`.
- `Papers.arxiv_2503_23286.cellUpperIndex`,
  `Papers.arxiv_2503_23286.zetaStarCell`,
  `Papers.arxiv_2503_23286.disjoint_zetaStarCell`,
  `Papers.arxiv_2503_23286.biUnion_zetaStarCell_eq_Ioc`,
  `Papers.arxiv_2503_23286.biUnion_zetaStarCell_append_eq`,
  `Papers.arxiv_2503_23286.zetaStarCorrespondence_mem_zetaStarCell_iff`,
  `Papers.arxiv_2503_23286.mem_zetaStarCell_iff_prefixList_zetaStarSeq`: half-open cells
  $Z_{k_1, \dots, k_r}$, disjointness, partition and refinement identities, and coordinate
  characterization (`lines 816–842, 1073–1076`).
- `Papers.arxiv_2503_23286.summable_zetaStarCell_series`,
  `Papers.arxiv_2503_23286.multipleZetaStar_cellUpperIndex_sub`,
  `Papers.arxiv_2503_23286.volume_zetaStarCell`,
  `Papers.arxiv_2503_23286.volume_real_zetaStarCell`: Lemma `\label{z}` (`lines 843–880`).

## Source correspondence

Corresponds to Section 4 (`lines 800–880, 1073–1076`) of
`Diophantine_approximation_of_multiple_zeta-star_values.tex`:
- **Lemma `\label{prod}` (`lines 800–814`)**: `not_neg_lt_log_one_sub_half`, `log_one_sub_lt_neg`,
  `tendsto_prod_one_sub_two_rpow_neg_zero`, `tendsto_prod_Icc_one_sub_two_rpow_neg_zero`.
- **Half-open cells $Z_{k_1, \dots, k_r}$ (`lines 816–842, 1073–1076`)**: `cellUpperIndex`,
  `zetaStarCell`, `disjoint_zetaStarCell`, `biUnion_zetaStarCell_eq_Ioc`,
  `biUnion_zetaStarCell_append_eq`, `zetaStarCorrespondence_mem_zetaStarCell_iff`,
  `mem_zetaStarCell_iff_prefixList_zetaStarSeq`.
- **Lemma `\label{z}` (`lines 843–880`)**: `summable_zetaStarCell_series`,
  `multipleZetaStar_cellUpperIndex_sub`, `volume_zetaStarCell`, `volume_real_zetaStarCell`.

## Formalization Notes

In the proof of Lemma `\label{prod}` (`line 812`), the displayed inequality
$-\frac{x}{2} > \log(1 - x) > -x$ for $x \in (0, 1)$ reverses the lower comparison: for every
$x \in (0, 1)$, strict concavity gives $\log(1 - x) < -x < -\frac{x}{2}$ (`log_one_sub_lt_neg`),
with concrete counterexample at $x = 1/2$ (`not_neg_lt_log_one_sub_half`). Only the upper bound
$1 - x \le e^{-x}$ is needed for Lemma `\label{prod}`, which holds as stated.
-/

public section

namespace Papers.arxiv_2503_23286

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

private abbrev AntiSeqC (r : ℕ) := {n : Fin r → ℕ // Antitone n}

/-! ### Divergent Dyadic Products (Lemma `\label{prod}`) -/

section DivergentDyadicProducts

/-- Counterexample at $x = \frac{1}{2} \in (0, 1)$ to the lower inequality $\log(1 - x) > -x$
displayed at `line 812`. -/
theorem not_neg_lt_log_one_sub_half :
    ¬ (-(1 / 2 : ℝ) < Real.log (1 - 1 / 2)) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)
  linarith

/-- Sharp upper bound $\log(1 - x) < -x$ for every $x \in (0, 1)$ (`line 812` repaired). -/
theorem log_one_sub_lt_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log (1 - x) < -x := by
  have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - x) (by linarith : 1 - x ≠ 1)
  linarith

/-- **Lemma `\label{prod}`** (`Finset.range` form, `lines 800–808`): for
$f : \mathbb{N} \to [1, +\infty)$, if $\sum_{r \ge 1} \frac{1}{2^{f(r)}}$ diverges, then
$\lim_{l \to +\infty} \prod_{r=0}^{l-1} \left(1 - \frac{1}{2^{f(r+1)}}\right) = 0$. -/
theorem tendsto_prod_one_sub_two_rpow_neg_zero {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))) :
    Tendsto (fun l : ℕ ↦ ∏ r ∈ Finset.range l, (1 - 1 / (2 : ℝ) ^ f (r + 1)))
      atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun r ↦ 1 / (2 : ℝ) ^ f (r + 1)
  have hg_nn : ∀ r : ℕ, 0 ≤ g r := fun _ ↦ by dsimp [g]; positivity
  have hg_le_half : ∀ r : ℕ, g r ≤ 1 / 2 := fun r ↦ by
    dsimp [g]
    have hf1 : (1 : ℝ) ≤ f (r + 1) := hf (r + 1) (Nat.succ_pos r)
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ f (r + 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hf1
    exact one_div_le_one_div_of_le zero_lt_two hpow
  have hsum_atTop : Tendsto (fun l : ℕ ↦ ∑ r ∈ Finset.range l, g r) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hg_nn).mp hdiv
  have hexp_zero : Tendsto (fun l : ℕ ↦ Real.exp (-(∑ r ∈ Finset.range l, g r)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
    (fun l ↦ Finset.prod_nonneg fun r _ ↦ by linarith [hg_le_half r]) fun l ↦ ?_
  calc
    (∏ r ∈ Finset.range l, (1 - g r)) ≤ ∏ r ∈ Finset.range l, Real.exp (-(g r)) :=
      Finset.prod_le_prod₀ (fun r _ ↦ by linarith [hg_le_half r]) fun r _ ↦ by
        linarith [Real.add_one_le_exp (-(g r))]
    _ = Real.exp (-(∑ r ∈ Finset.range l, g r)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- **Lemma `\label{prod}`** ($1$-indexed `Finset.Icc 1 l` form, `lines 800–808`): for
$f : \mathbb{N} \to [1, +\infty)$, if $\sum_{r \ge 1} \frac{1}{2^{f(r)}}$ diverges, then
$\lim_{l \to +\infty} \prod_{r=1}^l \left(1 - \frac{1}{2^{f(r)}}\right) = 0$. -/
theorem tendsto_prod_Icc_one_sub_two_rpow_neg_zero {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))) :
    Tendsto (fun l : ℕ ↦ ∏ r ∈ Finset.Icc 1 l, (1 - 1 / (2 : ℝ) ^ f r))
      atTop (𝓝 0) := by
  refine (tendsto_prod_one_sub_two_rpow_neg_zero hf hdiv).congr fun l ↦ ?_
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (Nat.succ_pos l), ih]

end DivergentDyadicProducts

/-! ### Half-Open Multiple Zeta-Star Cells $Z_{k_1, \dots, k_r}$ -/

section HalfOpenCells

/-- Upper-endpoint index tuple of the half-open cell $Z_{k_1, \dots, k_r}$ (`lines 821–827`):
decrements the last entry $\ge 2$ of $s$ by $1$ and drops any trailing $1$s. -/
def cellUpperIndex : List ℕ → List ℕ
  | [] => []
  | [c] => [c - 1]
  | c :: d :: cs =>
    if ∀ x ∈ d :: cs, x ≤ 1 then [c - 1]
    else c :: cellUpperIndex (d :: cs)

/-- Explicit unfolding of `cellUpperIndex` on `[c]`. -/
@[simp]
theorem cellUpperIndex_singleton (c : ℕ) : cellUpperIndex [c] = [c - 1] := by
  unfold cellUpperIndex; rfl

/-- Explicit unfolding of `cellUpperIndex` on `[]`. -/
@[simp]
theorem cellUpperIndex_nil : cellUpperIndex [] = [] := by
  unfold cellUpperIndex; rfl

/-- Appending a trailing $1$ to any nonempty tuple leaves `cellUpperIndex` unchanged. -/
@[simp]
theorem cellUpperIndex_append_one {s : List ℕ} (hs : s ≠ []) :
    cellUpperIndex (s ++ [1]) = cellUpperIndex s := by
  induction s with
  | nil => exact (hs rfl).elim
  | cons c tl ih =>
    cases tl with
    | nil =>
      change (if ∀ x ∈ ([1] : List ℕ), x ≤ 1 then [c - 1] else c :: cellUpperIndex [1]) = [c - 1]
      simp
    | cons d cs =>
      have hcond : (∀ x ∈ d :: (cs ++ [1]), x ≤ 1) ↔ (∀ x ∈ d :: cs, x ≤ 1) := by
        simp only [List.mem_cons, List.mem_append]
        refine ⟨fun h x hx ↦ h x (hx.imp id Or.inl), fun h x hx ↦ ?_⟩
        rcases hx with rfl | hxcs | hx1
        · exact h x (Or.inl rfl)
        · exact h x (Or.inr hxcs)
        · simp at hx1; omega
      rw [List.cons_append, List.cons_append, cellUpperIndex.eq_3, cellUpperIndex.eq_3]
      simp only [hcond]
      rw [← List.cons_append, ih (List.cons_ne_nil d cs)]

/-- Appending $m$ trailing $1$s to any nonempty tuple leaves `cellUpperIndex` unchanged. -/
theorem cellUpperIndex_append_replicate_one {s : List ℕ} (hs : s ≠ []) (m : ℕ) :
    cellUpperIndex (s ++ List.replicate m 1) = cellUpperIndex s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc,
      cellUpperIndex_append_one (List.append_ne_nil_of_left_ne_nil hs _), ih]

/-- When $b \ge 2$, `cellUpperIndex (u ++ [b])` equals `u ++ [b - 1]` (`line 822`). -/
theorem cellUpperIndex_append_singleton_of_two_le (u : List ℕ) {b : ℕ} (hb : 2 ≤ b) :
    cellUpperIndex (u ++ [b]) = u ++ [b - 1] := by
  induction u with
  | nil => simp
  | cons c tl ih =>
    cases tl with
    | nil =>
      have hnot : ¬ (∀ x ∈ ([b] : List ℕ), x ≤ 1) := fun h ↦ by
        have := h b List.mem_cons_self; omega
      rw [List.cons_append, List.nil_append]
      unfold cellUpperIndex
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      simp
    | cons d cs =>
      have hmem : b ∈ d :: (cs ++ [b]) :=
        List.mem_cons_of_mem d (List.mem_append_right _ (by simp))
      have hnot : ¬ (∀ x ∈ d :: (cs ++ [b]), x ≤ 1) := fun h ↦ by have := h b hmem; omega
      rw [List.cons_append, List.cons_append]
      unfold cellUpperIndex
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      exact congrArg (c :: ·) ih

/-- When $b \ge 2$, `cellUpperIndex (u ++ b :: List.replicate m 1)` equals `u ++ [b - 1]`
(`lines 826–827`). -/
theorem cellUpperIndex_append_cons_replicate_one (u : List ℕ) {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    cellUpperIndex (u ++ b :: List.replicate m 1) = u ++ [b - 1] := by
  have heq : u ++ b :: List.replicate m 1 = (u ++ [b]) ++ List.replicate m 1 := by simp
  rw [heq, cellUpperIndex_append_replicate_one (by simp),
    cellUpperIndex_append_singleton_of_two_le u hb]

/-- Half-open cell $Z_{k_1, \dots, k_r} = (\zeta^\star(k_1, \dots, k_r),
\zeta^\star(\mathrm{cellUpperIndex}(k_1, \dots, k_r))]$ (`lines 821–827`). -/
noncomputable def zetaStarCell (s : List ℕ) : Set ℝ :=
  Set.Ioc (MultipleZeta.multipleZetaStar s)
    (MultipleZeta.multipleZetaStar (cellUpperIndex s))

/-- Explicit definition of `zetaStarCell`. -/
theorem zetaStarCell_def (s : List ℕ) :
    zetaStarCell s = Set.Ioc (MultipleZeta.multipleZetaStar s)
      (MultipleZeta.multipleZetaStar (cellUpperIndex s)) := by
  unfold zetaStarCell; rfl

/-- Membership characterization for `zetaStarCell`. -/
@[simp]
theorem mem_zetaStarCell_iff {s : List ℕ} {x : ℝ} :
    x ∈ zetaStarCell s ↔ MultipleZeta.multipleZetaStar s < x ∧
      x ≤ MultipleZeta.multipleZetaStar (cellUpperIndex s) := by
  rw [zetaStarCell_def]; rfl

/-- Every `zetaStarCell s` is Lebesgue measurable. -/
theorem measurableSet_zetaStarCell (s : List ℕ) : MeasurableSet (zetaStarCell s) := by
  rw [zetaStarCell_def]; exact measurableSet_Ioc

/-- Decomposition of any admissible index $s \ne (2, \{1\}^{r-1})$ at its last entry $\ge 2$. -/
private lemma exists_last_two_le_decomp {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    ∃ (u : List ℕ) (b m : ℕ), s = u ++ b :: List.replicate m 1 ∧ 2 ≤ b ∧
      (u = [] → 3 ≤ b) ∧ (u ≠ [] → IsAdmissibleIndex u) := by
  have hlen : 1 ≤ s.length := hs.one_le_length
  let F : Finset (Fin s.length) := Finset.univ.filter (fun i : Fin s.length ↦ 2 ≤ s[i.1])
  have h0_mem : (⟨0, hlen⟩ : Fin s.length) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [List.head_eq_getElem_zero hs.ne_nil] using hs.two_le_head hs.ne_nil
  let j : Fin s.length := F.max' ⟨⟨0, hlen⟩, h0_mem⟩
  have hj2 : 2 ≤ s[j.1] := (Finset.mem_filter.mp (Finset.max'_mem F ⟨⟨0, hlen⟩, h0_mem⟩)).2
  have hafter : ∀ (i : ℕ) (hi : i < s.length), j.1 < i → s[i]'hi = 1 := fun i hi hji ↦ by
    have h1 : 1 ≤ s[i]'hi := hs.one_le_mem (List.getElem_mem _)
    by_contra hne1
    have hge2 : 2 ≤ s[(⟨i, hi⟩ : Fin s.length).1] := by dsimp only; omega
    have hmem : (⟨i, hi⟩ : Fin s.length) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge2⟩
    have hle : i ≤ j.1 := Fin.le_iff_val_le_val.mp (Finset.le_max' F ⟨i, hi⟩ hmem)
    omega
  set u := s.take j.1
  set b := s[j.1]
  set m := s.length - (j.1 + 1)
  have hs_eq : s = u ++ b :: List.replicate m 1 := by
    have hlen_u : u.length = j.1 := List.length_take_of_le j.2.le
    refine List.ext_getElem (by simp [hlen_u, m]; omega) fun i h1 h2 ↦ ?_
    rcases lt_trichotomy i j.1 with hij | rfl | hij
    · rw [List.getElem_append_left (by omega)]; simp [u]
    · rw [List.getElem_append_right (by omega)]; simp [hlen_u, b]
    · rw [List.getElem_append_right (by omega)]
      have hpos : i - u.length = (i - j.1 - 1) + 1 := by omega
      simp only [hpos, List.getElem_cons_succ, List.getElem_replicate]
      exact hafter i h1 hij
  refine ⟨u, b, m, hs_eq, hj2, fun hu_nil ↦ ?_, fun hu_ne ↦ ?_⟩
  · have hj0 : j.1 = 0 := by
      have : u.length = 0 := by simp [hu_nil]
      rw [List.length_take_of_le j.2.le] at this; exact this
    by_contra hlt3
    have hb2 : b = 2 := by omega
    apply hne
    conv_lhs => rw [hs_eq]
    simp only [hu_nil, List.nil_append, hb2, hj0, Nat.zero_add, m]
  · have hj_pos : 1 ≤ j.1 := by
      by_contra h0; simp [show j.1 = 0 by omega, u] at hu_ne
    exact hs.take hj_pos

/-- For $s \in \mathcal{S}$ with $s \ne (2, \{1\}^{r-1})$, `cellUpperIndex s` is admissible and has
length at most `s.length`. -/
theorem isAdmissibleIndex_cellUpperIndex {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    IsAdmissibleIndex (cellUpperIndex s) ∧ (cellUpperIndex s).length ≤ s.length := by
  obtain ⟨u, b, m, rfl, hb2, hnil, hne_u⟩ := exists_last_two_le_decomp hs hne
  rw [cellUpperIndex_append_cons_replicate_one u hb2 m]
  refine ⟨?_, by simp⟩
  by_cases hu : u = []
  · subst hu; simp only [List.nil_append, isAdmissibleIndex_cons_iff]
    exact ⟨by have := hnil rfl; omega, fun _ hx ↦ nomatch hx⟩
  · exact (hne_u hu).append_singleton (by omega)

/-- For $s \in \mathcal{S}$ with $s \ne (2, \{1\}^{r-1})$, `IndexGt (cellUpperIndex s) s`. -/
theorem indexGt_cellUpperIndex {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    IndexGt (cellUpperIndex s) s := by
  obtain ⟨u, b, m, rfl, hb2, _, _⟩ := exists_last_two_le_decomp hs hne
  rw [cellUpperIndex_append_cons_replicate_one u hb2 m]
  refine Or.inr ⟨u.length, by simp, by simp, fun i hi ↦ ?_, ?_⟩
  · rw [List.getElem_append_left hi, List.getElem_append_left hi]
  · rw [List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]
    simp; omega

/-- Strict endpoint ordering $\zeta^\star(s) < \zeta^\star(\mathrm{cellUpperIndex}(s))$ for
$s \in \mathcal{S}$ with $s \ne (2, \{1\}^{r-1})$. -/
theorem multipleZetaStar_lt_cellUpperIndex {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    MultipleZeta.multipleZetaStar s < MultipleZeta.multipleZetaStar (cellUpperIndex s) :=
  multipleZetaStar_gt_of_indexGt (isAdmissibleIndex_cellUpperIndex hs hne).1 hs
    (indexGt_cellUpperIndex hs hne)

/-- Every admissible tuple $v \in \mathcal{S}$ of length $\le r$ ($r \ge 1$) satisfies
$\zeta^\star(v) \le \zeta^\star(2, \{1\}^{r-1})$. -/
private lemma multipleZetaStar_le_two_cons_replicate_one_of_length_le {v : List ℕ}
    (hv : IsAdmissibleIndex v) {r : ℕ} (hl : v.length ≤ r) :
    MultipleZeta.multipleZetaStar v ≤
      MultipleZeta.multipleZetaStar (2 :: List.replicate (r - 1) 1) := by
  have hr : 1 ≤ r := le_trans hv.one_le_length hl
  set w := 2 :: List.replicate (r - 1) 1
  have hw_len : w.length = r := by simp [w]; omega
  have hw_adm : IsAdmissibleIndex w := isAdmissibleIndex_cons_replicate_one le_rfl (r - 1)
  have hle_take : MultipleZeta.multipleZetaStar v ≤
      MultipleZeta.multipleZetaStar (w.take v.length) := by
    by_cases heq : v = w.take v.length
    · conv_lhs => rw [heq]
    · have htake_len : (w.take v.length).length = v.length :=
        List.length_take_of_le (hw_len ▸ hl)
      obtain ⟨j, hjv, hjwt, hpref, hdiff⟩ := exists_first_diff_of_ne heq htake_len.symm
      have hgt : IndexGt (w.take v.length) v := by
        refine Or.inr ⟨j, hjwt, hjv, fun i hij ↦ (hpref i hij).symm, ?_⟩
        have hwt_j : (w.take v.length)[j]'hjwt = if j = 0 then 2 else 1 := by
          rw [List.getElem_take]; rcases j with _ | _ <;> simp [w]
        have hv_ge : (if j = 0 then 2 else 1) ≤ v[j]'hjv := by
          split_ifs with hj0
          · simpa [hj0, List.head_eq_getElem_zero hv.ne_nil] using hv.two_le_head hv.ne_nil
          · exact hv.one_le_mem (List.getElem_mem _)
        rw [hwt_j] at hdiff ⊢; omega
      exact (multipleZetaStar_gt_of_indexGt (hw_adm.take hv.one_le_length) hv hgt).le
  have hdrop : ∀ x ∈ w.drop v.length, 1 ≤ x :=
    fun x hx ↦ hw_adm.one_le_mem (List.mem_of_mem_drop hx)
  calc
    MultipleZeta.multipleZetaStar v ≤ MultipleZeta.multipleZetaStar (w.take v.length) := hle_take
    _ ≤ MultipleZeta.multipleZetaStar (w.take v.length ++ w.drop v.length) :=
      multipleZetaStar_le_append (hw_adm.take hv.one_le_length) hdrop
    _ = MultipleZeta.multipleZetaStar w := by rw [List.take_append_drop]

/-- Every cell $Z_s$ ($s \in \mathcal{S}_r$, $s \ne (2, \{1\}^{r-1})$) lies inside
$(1, \zeta^\star(2, \{1\}^{r-1})]$. -/
theorem zetaStarCell_subset_Ioc {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    zetaStarCell s ⊆
      Set.Ioc 1 (MultipleZeta.multipleZetaStar (2 :: List.replicate (s.length - 1) 1)) := by
  intro x hx
  rcases mem_zetaStarCell_iff.mp hx with ⟨hlow, hhigh⟩
  have h1 : 1 < MultipleZeta.multipleZetaStar s := by
    rw [← zetaStarCorrespondence_seqOfAdmissibleIndex s hs]
    exact one_lt_zetaStarCorrespondence _
  obtain ⟨hv, hlen⟩ := isAdmissibleIndex_cellUpperIndex hs hne
  exact ⟨lt_trans h1 hlow,
    hhigh.trans (multipleZetaStar_le_two_cons_replicate_one_of_length_le hv hlen)⟩

private lemma multipleZetaStar_cellUpperIndex_le_of_indexGt {s t : List ℕ}
    (hs : IsAdmissibleIndex s) (ht : IsAdmissibleIndex t)
    (ht_ne : t ≠ 2 :: List.replicate (t.length - 1) 1)
    (hlen : s.length = t.length) (hgt : IndexGt s t) :
    MultipleZeta.multipleZetaStar (cellUpperIndex t) ≤ MultipleZeta.multipleZetaStar s := by
  obtain ⟨u, b, m, rfl, hb2, hnil, hne_u⟩ := exists_last_two_le_decomp ht ht_ne
  rcases hgt with ⟨hbad, _⟩ | ⟨j, hjs, hjt, heq, hlt⟩
  · omega
  · have hcu : cellUpperIndex (u ++ b :: List.replicate m 1) = u ++ [b - 1] :=
      cellUpperIndex_append_cons_replicate_one u hb2 m
    have hv_adm : IsAdmissibleIndex (u ++ [b - 1]) := by
      rw [← hcu]; exact (isAdmissibleIndex_cellUpperIndex ht ht_ne).1
    have h1sj : 1 ≤ s[j]'hjs := hs.one_le_mem (List.getElem_mem _)
    have h2tj : 2 ≤ (u ++ b :: List.replicate m 1)[j]'hjt := by omega
    have hj_le_u : j ≤ u.length := by
      by_contra hgt_u
      have htj_eq : (u ++ b :: List.replicate m 1)[j]'hjt = 1 := by
        rw [List.getElem_append_right (by omega)]
        obtain ⟨k, hk⟩ : ∃ k, j - u.length = k + 1 := ⟨j - u.length - 1, by omega⟩
        simp [hk]
      omega
    rw [hcu]
    rcases lt_or_eq_of_le hj_le_u with hj_lt | rfl
    · refine (multipleZetaStar_gt_of_indexGt hs hv_adm
        (Or.inr ⟨j, hjs, by simp; omega, fun i hij ↦ ?_, ?_⟩)).le
      · rw [heq i hij, List.getElem_append_left (hij.trans hj_lt),
          List.getElem_append_left (hij.trans hj_lt)]
      · rw [List.getElem_append_left hj_lt]
        rw [List.getElem_append_left hj_lt] at hlt
        exact hlt
    · have ht_u : (u ++ b :: List.replicate m 1)[u.length]'hjt = b := by
        rw [List.getElem_append_right le_rfl]; simp
      rw [ht_u] at hlt
      rcases lt_or_eq_of_le (by omega : s[u.length]'hjs ≤ b - 1) with hslt | hseq
      · refine (multipleZetaStar_gt_of_indexGt hs hv_adm
          (Or.inr ⟨u.length, hjs, by simp, fun i hij ↦ ?_, ?_⟩)).le
        · rw [heq i hij, List.getElem_append_left hij, List.getElem_append_left hij]
        · simpa using hslt
      · have htake : s.take (u.length + 1) = u ++ [b - 1] := by
          refine List.ext_getElem (by simp [Nat.succ_le_of_lt hjs]) fun i h1 h2 ↦ ?_
          rw [List.getElem_take]
          rcases lt_or_eq_of_le (by simp at h2; omega : i ≤ u.length) with hi | rfl
          · rw [heq i hi, List.getElem_append_left hi, List.getElem_append_left hi]
          · simp [hseq]
        have hdrop : ∀ x ∈ s.drop (u.length + 1), 1 ≤ x :=
          fun x hx ↦ hs.one_le_mem (List.mem_of_mem_drop hx)
        calc
          MultipleZeta.multipleZetaStar (u ++ [b - 1]) =
              MultipleZeta.multipleZetaStar (s.take (u.length + 1)) := by rw [htake]
          _ ≤ MultipleZeta.multipleZetaStar
              (s.take (u.length + 1) ++ s.drop (u.length + 1)) :=
            multipleZetaStar_le_append (hs.take (Nat.succ_pos _)) hdrop
          _ = MultipleZeta.multipleZetaStar s := by rw [List.take_append_drop]

/-- Pairwise disjointness of equal-depth cells $Z_s$ and $Z_t$ (`line 830`). -/
theorem disjoint_zetaStarCell {s t : List ℕ} (hs : IsAdmissibleIndex s)
    (ht : IsAdmissibleIndex t) (hs_ne : s ≠ 2 :: List.replicate (s.length - 1) 1)
    (ht_ne : t ≠ 2 :: List.replicate (t.length - 1) 1) (hlen : s.length = t.length)
    (hne : s ≠ t) :
    Disjoint (zetaStarCell s) (zetaStarCell t) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x; simp only [mem_inter_iff, mem_zetaStarCell_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩
  rcases indexGt_trichotomy s t with hgt | heq | hgt
  · linarith [multipleZetaStar_cellUpperIndex_le_of_indexGt hs ht ht_ne hlen hgt]
  · exact hne heq
  · linarith [multipleZetaStar_cellUpperIndex_le_of_indexGt ht hs hs_ne hlen.symm hgt]

private lemma prefixList_take_of_le (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (prefixList f b).take a = prefixList f a :=
  List.ext_getElem (by simp [hab]) fun i _ _ ↦ by
    rw [List.getElem_take, getElem_prefixList, getElem_prefixList]

private lemma zetaStarCorrespondence_mem_zetaStarCell_of_prefixList (l : AdmissibleInfSeq)
    {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1)
    (hpref : prefixList l.1 s.length = s) :
    zetaStarCorrespondence l ∈ zetaStarCell s := by
  have hr : 1 ≤ s.length := hs.one_le_length
  have hlow : MultipleZeta.multipleZetaStar s < zetaStarCorrespondence l := by
    have h1 : prefixList l.1 ((s.length - 1) + 1) = s := by rwa [Nat.sub_add_cancel hr]
    rw [← h1]
    exact multipleZetaStar_prefixList_lt_zetaStarCorrespondence l (s.length - 1)
  obtain ⟨u, b, m, rfl, hb2, hnil, _⟩ := exists_last_two_le_decomp hs hne
  have hu_lt : u.length < (u ++ b :: List.replicate m 1).length := by simp
  have hpref_u : prefixList l.1 u.length = u := by
    rw [← prefixList_take_of_le l.1 hu_lt.le, hpref, List.take_append_of_le_length le_rfl,
      List.take_length]
  have hl_u : l.1 u.length = b := by
    have htake := congrArg (List.take (u.length + 1)) hpref
    rw [prefixList_take_of_le l.1 (by simp), prefixList_succ, hpref_u] at htake
    have hrhs : (u ++ b :: List.replicate m 1).take (u.length + 1) = u ++ [b] := by
      rw [show u ++ b :: List.replicate m 1 = (u ++ [b]) ++ List.replicate m 1 by simp,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [hrhs] at htake
    exact List.singleton_inj.mp ((List.append_right_inj u).mp htake)
  have hhead : u.length = 0 → 3 ≤ l.1 0 := fun hu0 ↦ by
    have h3 := hnil (List.eq_nil_of_length_eq_zero hu0)
    rwa [← hu0, hl_u]
  have hdec := zetaStarCorrespondence_le_multipleZetaStar_decrement l (j := u.length)
    (hl_u ▸ hb2) hhead
  rw [hpref_u, hl_u] at hdec
  rw [mem_zetaStarCell_iff, cellUpperIndex_append_cons_replicate_one u hb2 m]
  exact ⟨hlow, hdec⟩

/-- Exact coordinate characterization under $\eta$ (`line 1075`): for $\mathbf{l} \in \mathcal{T}$
and $s \in \mathcal{S}_r$ with $s \ne (2, \{1\}^{r-1})$,
$\eta(\mathbf{l}) \in Z_s \iff (l_1, \dots, l_r) = s$. -/
theorem zetaStarCorrespondence_mem_zetaStarCell_iff (l : AdmissibleInfSeq) {s : List ℕ}
    (hs : IsAdmissibleIndex s) (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    zetaStarCorrespondence l ∈ zetaStarCell s ↔ prefixList l.1 s.length = s := by
  refine ⟨fun hmem ↦ ?_, zetaStarCorrespondence_mem_zetaStarCell_of_prefixList l hs hne⟩
  have hr : 1 ≤ s.length := hs.one_le_length
  let p := prefixList l.1 s.length
  have hp_len : p.length = s.length := length_prefixList l.1 s.length
  have hp_pref : prefixList l.1 p.length = p := by rw [hp_len]
  have hp_adm : IsAdmissibleIndex p := by
    have heq : p = prefixList l.1 ((s.length - 1) + 1) := by simp [p, Nat.sub_add_cancel hr]
    rw [heq]; exact l.2.isAdmissibleIndex_prefixList (s.length - 1)
  have hle_two : zetaStarCorrespondence l ≤
      MultipleZeta.multipleZetaStar (2 :: List.replicate (s.length - 1) 1) :=
    (zetaStarCell_subset_Ioc hs hne hmem).2
  have hp_ne : p ≠ 2 :: List.replicate (p.length - 1) 1 := by
    intro hp_eq
    have hlt := multipleZetaStar_prefixList_lt_zetaStarCorrespondence l (s.length - 1)
    rw [Nat.sub_add_cancel hr] at hlt
    change MultipleZeta.multipleZetaStar p < _ at hlt
    rw [hp_eq, hp_len] at hlt
    linarith
  have hp_mem : zetaStarCorrespondence l ∈ zetaStarCell p :=
    zetaStarCorrespondence_mem_zetaStarCell_of_prefixList l hp_adm hp_ne hp_pref
  by_contra hps
  exact Set.disjoint_left.mp (disjoint_zetaStarCell hp_adm hs hp_ne hne hp_len hps) hp_mem hmem

/-- Coordinate characterization of $Z_s$ in terms of `zetaStarSeq α hα` (`line 1075`). -/
theorem mem_zetaStarCell_iff_prefixList_zetaStarSeq {α : ℝ} (hα : 1 < α) {s : List ℕ}
    (hs : IsAdmissibleIndex s) (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    α ∈ zetaStarCell s ↔ prefixList (zetaStarSeq α hα).1 s.length = s := by
  conv_lhs => rw [← zetaStarCorrespondence_zetaStarSeq hα]
  exact zetaStarCorrespondence_mem_zetaStarCell_iff (zetaStarSeq α hα) hs hne

/-- Partition of $(1, \zeta^\star(2, \{1\}^{t-1})]$ into depth-$t$ cells (`line 838`). -/
theorem biUnion_zetaStarCell_eq_Ioc {t : ℕ} (ht : 1 ≤ t) :
    (⋃ (s : List ℕ) (_ : IsAdmissibleIndex s ∧ s.length = t ∧
        s ≠ 2 :: List.replicate (t - 1) 1), zetaStarCell s) =
      Set.Ioc 1 (MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1)) := by
  ext α; simp only [mem_iUnion, exists_prop, Set.mem_Ioc]
  refine ⟨?_, fun ⟨hα1, hα_le⟩ ↦ ?_⟩
  · rintro ⟨s, ⟨hs, rfl, hne⟩, hmem⟩
    exact zetaStarCell_subset_Ioc hs hne hmem
  · let l := zetaStarSeq α hα1
    let s := prefixList l.1 t
    have hs_len : s.length = t := length_prefixList l.1 t
    have hs_pref : prefixList l.1 s.length = s := by rw [hs_len]
    have hs_adm : IsAdmissibleIndex s := by
      have heq : s = prefixList l.1 ((t - 1) + 1) := by simp [s, Nat.sub_add_cancel ht]
      rw [heq]; exact l.2.isAdmissibleIndex_prefixList (t - 1)
    have hs_ne : s ≠ 2 :: List.replicate (t - 1) 1 := by
      intro hs_eq
      have hlt := multipleZetaStar_prefixList_lt_zetaStarCorrespondence l (t - 1)
      rw [Nat.sub_add_cancel ht, zetaStarCorrespondence_zetaStarSeq hα1] at hlt
      change MultipleZeta.multipleZetaStar s < α at hlt
      rw [hs_eq] at hlt; linarith
    exact ⟨s, ⟨hs_adm, hs_len, hs_ne⟩,
      (mem_zetaStarCell_iff_prefixList_zetaStarSeq hα1 hs_adm (hs_len ▸ hs_ne)).mpr hs_pref⟩

private lemma append_ne_two_cons_replicate_one {k w : List ℕ}
    (hne : k ≠ 2 :: List.replicate (k.length - 1) 1) (hk : IsAdmissibleIndex k) :
    k ++ w ≠ 2 :: List.replicate ((k ++ w).length - 1) 1 := by
  intro heq
  apply hne
  have htake : (k ++ w).take k.length = (2 :: List.replicate ((k ++ w).length - 1) 1).take
      k.length := congrArg (List.take k.length) heq
  rw [List.take_append_of_le_length le_rfl, List.take_length] at htake
  obtain ⟨r', hr'⟩ : ∃ r', k.length = r' + 1 :=
    ⟨k.length - 1, (Nat.sub_add_cancel hk.one_le_length).symm⟩
  rw [hr', List.length_append, hr'] at htake
  simp only [Nat.add_right_comm _ 1 w.length, Nat.add_sub_cancel, List.take_succ_cons,
    List.take_replicate, Nat.min_eq_left (Nat.le_add_right r' w.length)] at htake
  simpa [hr'] using htake

private lemma isAdmissibleIndex_append_of_one_le {k w : List ℕ} (hk : IsAdmissibleIndex k)
    (hw : ∀ x ∈ w, 1 ≤ x) : IsAdmissibleIndex (k ++ w) := by
  induction w generalizing k with
  | nil => simpa using hk
  | cons a tl ih =>
    have ha : 1 ≤ a := hw a List.mem_cons_self
    have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    simpa using ih (hk.append_singleton ha) htl

/-- Refinement partition of $Z_{k_1, \dots, k_t}$ into depth-$(t + s)$ subcells (`line 841`). -/
theorem biUnion_zetaStarCell_append_eq {k : List ℕ} (hk : IsAdmissibleIndex k)
    (hne : k ≠ 2 :: List.replicate (k.length - 1) 1) (s : ℕ) :
    (⋃ (w : List ℕ) (_ : w.length = s ∧ ∀ x ∈ w, 1 ≤ x), zetaStarCell (k ++ w)) =
      zetaStarCell k := by
  ext α; simp only [mem_iUnion, exists_prop]
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨w, ⟨_, hw1⟩, hmem⟩
    have hkw_adm := isAdmissibleIndex_append_of_one_le hk hw1
    have hkw_ne := append_ne_two_cons_replicate_one hne hk (w := w)
    have hα1 : 1 < α := (zetaStarCell_subset_Ioc hkw_adm hkw_ne hmem).1
    have hpref := (mem_zetaStarCell_iff_prefixList_zetaStarSeq hα1 hkw_adm hkw_ne).mp hmem
    refine (mem_zetaStarCell_iff_prefixList_zetaStarSeq hα1 hk hne).mpr ?_
    have htake := congrArg (List.take k.length) hpref
    rwa [prefixList_take_of_le _ (by simp), List.take_append_of_le_length le_rfl,
      List.take_length] at htake
  · have hα1 : 1 < α := (zetaStarCell_subset_Ioc hk hne hmem).1
    have hpref := (mem_zetaStarCell_iff_prefixList_zetaStarSeq hα1 hk hne).mp hmem
    let l := zetaStarSeq α hα1
    let w := List.ofFn (fun i : Fin s ↦ l.1 (k.length + i.1))
    have hw_len : w.length = s := List.length_ofFn
    have hw1 : ∀ x ∈ w, 1 ≤ x := by
      intro x hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact l.2.one_le _
    have hkw_adm := isAdmissibleIndex_append_of_one_le hk hw1
    have hkw_ne := append_ne_two_cons_replicate_one hne hk (w := w)
    refine ⟨w, ⟨hw_len, hw1⟩,
      (mem_zetaStarCell_iff_prefixList_zetaStarSeq hα1 hkw_adm hkw_ne).mpr ?_⟩
    refine List.ext_getElem (by simp [hw_len]) fun i h1 _ ↦ ?_
    rw [getElem_prefixList]
    by_cases hik : i < k.length
    · rw [List.getElem_append_left hik]
      have hget : (prefixList l.1 k.length)[i]'(by simpa using hik) = l.1 i :=
        getElem_prefixList l.1 _
      have hcongr : (prefixList l.1 k.length)[i]'(by simpa using hik) = k[i]'hik := by
        simp [l, hpref]
      exact hget.symm.trans hcongr
    · rw [List.getElem_append_right (by omega)]
      simp only [w, List.getElem_ofFn]
      exact congrArg l.1 (by omega)

end HalfOpenCells

/-! ### Lebesgue Measure of $Z_{k_1, \dots, k_r}$ (Lemma `\label{z}`) -/

section CellMeasure

private def antitoneSnocEquivCell (r : ℕ) :
    AntiSeqC (r + 1) ≃ AntiSeqC r ⊕ AntiSeqC (r + 1) where
  toFun n := if _ : n.1 (Fin.last r) = 0 then
      Sum.inl ⟨fun i ↦ n.1 i.castSucc, fun _ _ hij ↦ n.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
    else Sum.inr ⟨fun i ↦ n.1 i - 1, fun _ _ hij ↦ Nat.sub_le_sub_right (n.2 hij) 1⟩
  invFun
    | Sum.inl m => ⟨fun i ↦ if h : i = Fin.last r then 0 else m.1 (i.castPred h), fun i j hij ↦ by
        by_cases hj : j = Fin.last r
        · simp [hj]
        · simp only [show i ≠ Fin.last r from fun h ↦ hj (le_antisymm (Fin.le_last j) (h ▸ hij)),
            hj, ↓reduceDIte]
          exact m.2 (Fin.le_def.mpr hij)⟩
    | Sum.inr m => ⟨fun i ↦ m.1 i + 1, fun _ _ hij ↦ Nat.add_le_add_right (m.2 hij) 1⟩
  left_inv n := by
    dsimp only; by_cases h : n.1 (Fin.last r) = 0
    · rw [dite_eq_left_of_eq_true (eq_true h)]; exact Subtype.ext (funext fun i ↦ by
        dsimp only; split_ifs with hi
        · exact (hi ▸ h).symm
        · exact congrArg n.1 (Fin.castSucc_castPred i hi))
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      refine Subtype.ext (funext fun i ↦ Nat.sub_add_cancel ?_)
      have := n.2 (Fin.le_last i); omega
  right_inv
    | Sum.inl _ => by
      dsimp only; simp only [↓reduceDIte]
      exact congrArg Sum.inl (Subtype.ext (funext fun i ↦ by simp [Fin.castSucc_ne_last i]))
    | Sum.inr _ => by
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero _))]
      exact congrArg Sum.inr (Subtype.ext (funext fun _ ↦ Nat.add_sub_cancel _ 1))

private def antitoneLastFiberEquivCell (m : ℕ) :
    AntiSeqC (m + 2) ≃ Σ p : AntiSeqC (m + 1), Fin (p.1 (Fin.last m) + 1) where
  toFun n :=
    ⟨⟨fun i ↦ n.1 i.castSucc, fun _ _ hij ↦ n.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩,
      ⟨n.1 (Fin.last (m + 1)), Nat.lt_succ_of_le (n.2 (Fin.le_def.mpr (Nat.le_succ m)))⟩⟩
  invFun q :=
    ⟨fun i ↦ if h : i = Fin.last (m + 1) then q.2.1 else q.1.1 (i.castPred h), fun i j hij ↦ by
      by_cases hj : j = Fin.last (m + 1)
      · by_cases hi : i = Fin.last (m + 1)
        · simp [hi, hj]
        · simp only [hi, hj, ↓reduceDIte]
          exact le_trans (Nat.le_of_lt_succ q.2.2) (q.1.2 (Fin.le_last _))
      · simp only [show i ≠ Fin.last (m + 1) from
          fun h ↦ hj (le_antisymm (Fin.le_last j) (h ▸ hij)), hj, ↓reduceDIte]
        exact q.1.2 (Fin.le_def.mpr hij)⟩
  left_inv n := Subtype.ext (funext fun i ↦ by
    dsimp only; split_ifs with hi
    · exact congrArg n.1 hi.symm
    · exact congrArg n.1 (Fin.castSucc_castPred i hi))
  right_inv := fun ⟨p, k⟩ ↦ by
    suffices ∀ (p' : AntiSeqC (m + 1)) (k' : Fin (p'.1 (Fin.last m) + 1)),
        p' = p → (k' : ℕ) = (k : ℕ) →
        (⟨p', k'⟩ : Σ x : AntiSeqC (m + 1), Fin (x.1 (Fin.last m) + 1)) = ⟨p, k⟩ from
      this _ _ (Subtype.ext (funext fun _ ↦ by dsimp only; simp [Fin.castSucc_ne_last]))
        (by dsimp only; simp)
    rintro p' _ rfl hk; exact congrArg (Sigma.mk p') (Fin.ext hk)

private noncomputable def cellTermFn (r : ℕ) (f : Fin (r + 1) → ℕ) (n : AntiSeqC (r + 1)) : ℝ :=
  (((n.1 (Fin.last r) + 2 : ℕ) : ℝ) - 1) *
    ∏ i : Fin (r + 1), 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ f i)

private lemma multipleZetaStar_ofFn_eq {r : ℕ} (f : Fin r → ℕ)
    (hadm : IsAdmissibleIndex (List.ofFn f)) :
    Summable (fun n : AntiSeqC r ↦ ∏ i : Fin r, 1 / ((n.1 i + 1 : ℝ) ^ f i)) ∧
      MultipleZeta.multipleZetaStar (List.ofFn f) =
        ∑' n : AntiSeqC r, ∏ i : Fin r, 1 / ((n.1 i + 1 : ℝ) ^ f i) := by
  have hlen : (List.ofFn f).length = r := List.length_ofFn
  let e : AntiSeqC (List.ofFn f).length ≃ AntiSeqC r :=
    { toFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen.symm), fun _ _ hij ↦ n.2 hij⟩
      invFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen), fun _ _ hij ↦ n.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum0 := MultipleZeta.summable_multipleZetaStar
    (fun c hc ↦ hadm.one_le_mem hc) (fun hne ↦ hadm.two_le_head hne)
  have hterm : ∀ n : AntiSeqC r,
      (∏ i : Fin (List.ofFn f).length, 1 / (((e.symm n).1 i + 1 : ℝ) ^ (List.ofFn f)[i])) =
        ∏ i : Fin r, 1 / ((n.1 i + 1 : ℝ) ^ f i) := fun n ↦ by
    rw [← (finCongr hlen).symm.prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by
      change 1 / ((n.1 ((i.cast hlen.symm).cast hlen) + 1 : ℝ) ^
        (List.ofFn f)[(i.cast hlen.symm).1]) = _
      have hc : (i.cast hlen.symm).cast hlen = i := Fin.ext (by simp)
      rw [hc]; simp
  refine ⟨(e.symm.summable_iff.mpr hsum0).congr hterm, ?_⟩
  rw [MultipleZeta.multipleZetaStar_def, ← e.symm.tsum_eq]
  exact tsum_congr hterm

private lemma unsignedZetaStarFrom_two_ofFn_eq {r : ℕ} (f : Fin r → ℕ)
    (hadm : IsAdmissibleIndex (List.ofFn f)) :
    Summable (fun n : AntiSeqC r ↦ ∏ i : Fin r, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ f i)) ∧
      MultipleZeta.unsignedZetaStarFrom 2 (List.ofFn f) =
        ∑' n : AntiSeqC r, ∏ i : Fin r, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ f i) := by
  have hlen : (List.ofFn f).length = r := List.length_ofFn
  let e : AntiSeqC (List.ofFn f).length ≃ AntiSeqC r :=
    { toFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen.symm), fun _ _ hij ↦ n.2 hij⟩
      invFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen), fun _ _ hij ↦ n.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum0 := MultipleZeta.summable_unsignedZetaStarFrom (m := 2) (by decide)
    (fun c hc ↦ hadm.one_le_mem hc) (fun hne ↦ hadm.two_le_head hne)
  have hterm : ∀ n : AntiSeqC r,
      (∏ i : Fin (List.ofFn f).length, 1 / ((((e.symm n).1 i + 2 : ℕ) : ℝ) ^ (List.ofFn f)[i])) =
        ∏ i : Fin r, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ f i) := fun n ↦ by
    rw [← (finCongr hlen).symm.prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by
      change 1 / (((n.1 ((i.cast hlen.symm).cast hlen) + 2 : ℕ) : ℝ) ^
        (List.ofFn f)[(i.cast hlen.symm).1]) = _
      have hc : (i.cast hlen.symm).cast hlen = i := Fin.ext (by simp)
      rw [hc]; simp
  refine ⟨(e.symm.summable_iff.mpr hsum0).congr hterm, ?_⟩
  rw [MultipleZeta.unsignedZetaStarFrom_def, ← e.symm.tsum_eq]
  exact tsum_congr hterm

private lemma ofFn_snoc {r : ℕ} (f : Fin r → ℕ) (x : ℕ) :
    List.ofFn (Fin.snoc (α := fun _ ↦ ℕ) f x) = List.ofFn f ++ [x] := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  rw [List.getElem_ofFn]
  by_cases hi : i < r
  · have hcast : (⟨i, by simpa using h1⟩ : Fin (r + 1)) = (⟨i, hi⟩ : Fin r).castSucc :=
      Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc (α := fun _ ↦ ℕ), List.getElem_append_left (by simpa using hi),
      List.getElem_ofFn]
  · have hi_eq : i = r := by simp at h1; omega
    subst i
    have hlast : (⟨r, by simp⟩ : Fin (r + 1)) = Fin.last r := Fin.ext rfl
    rw [hlast, Fin.snoc_last (α := fun _ ↦ ℕ), List.getElem_append_right (by simp)]
    simp

private lemma summable_and_cellTermFn_base {r : ℕ} (f : Fin r → ℕ) {b : ℕ} (hb : 2 ≤ b)
    (hadm_s : IsAdmissibleIndex (List.ofFn f ++ [b]))
    (hadm_v : IsAdmissibleIndex (List.ofFn f ++ [b - 1])) :
    Summable (cellTermFn r (Fin.snoc (α := fun _ ↦ ℕ) f b)) ∧
      MultipleZeta.multipleZetaStar (List.ofFn f ++ [b - 1]) -
          MultipleZeta.multipleZetaStar (List.ofFn f ++ [b]) =
        ∑' n : AntiSeqC (r + 1), cellTermFn r (Fin.snoc (α := fun _ ↦ ℕ) f b) n := by
  let fs := Fin.snoc (α := fun _ ↦ ℕ) f b
  let fv := Fin.snoc (α := fun _ ↦ ℕ) f (b - 1)
  rw [← ofFn_snoc f b] at hadm_s ⊢
  rw [← ofFn_snoc f (b - 1)] at hadm_v ⊢
  obtain ⟨hsum_s, heq_s⟩ := multipleZetaStar_ofFn_eq fs hadm_s
  obtain ⟨hsum_v, heq_v⟩ := multipleZetaStar_ofFn_eq fv hadm_v
  let diff : AntiSeqC (r + 1) → ℝ := fun n ↦
    (∏ i : Fin (r + 1), 1 / ((n.1 i + 1 : ℝ) ^ fv i)) -
      (∏ i : Fin (r + 1), 1 / ((n.1 i + 1 : ℝ) ^ fs i))
  have hsum_diff : Summable diff := hsum_v.sub hsum_s
  let eqv := antitoneSnocEquivCell r
  have hsum_eqv : Summable (fun x ↦ diff (eqv.symm x)) := eqv.symm.summable_iff.mpr hsum_diff
  have hinl_zero : ∀ m : AntiSeqC r, diff (eqv.symm (Sum.inl m)) = 0 := fun m ↦ by
    dsimp only [diff]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hlast0 : (eqv.symm (Sum.inl m)).1 (Fin.last r) = 0 := by
      dsimp only [eqv, antitoneSnocEquivCell, Equiv.coe_fn_symm_mk]
      simp
    have hpref :
        (∏ i : Fin r, 1 / (((eqv.symm (Sum.inl m)).1 i.castSucc + 1 : ℝ) ^ fv i.castSucc)) =
          ∏ i : Fin r, 1 / (((eqv.symm (Sum.inl m)).1 i.castSucc + 1 : ℝ) ^ fs i.castSucc) :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp only [fv, fs, Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
    rw [hpref, hlast0]; simp
  let inrTerm : AntiSeqC (r + 1) → ℝ := fun p ↦ diff (eqv.symm (Sum.inr p))
  have hsum_inr : Summable inrTerm := hsum_eqv.comp_injective Sum.inr_injective
  have hinr_eq : ∀ p : AntiSeqC (r + 1), inrTerm p = cellTermFn r fs p := fun p ↦ by
    have happ : ∀ i : Fin (r + 1), ((eqv.symm (Sum.inr p)).1 i + 1 : ℝ) =
        ((p.1 i + 2 : ℕ) : ℝ) := fun i ↦ by
      dsimp only [eqv, antitoneSnocEquivCell, Equiv.coe_fn_symm_mk]; push_cast; ring
    dsimp only [inrTerm, diff, cellTermFn]
    simp_rw [happ]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [fv, fs, Fin.snoc_castSucc (α := fun _ ↦ ℕ), Fin.snoc_last (α := fun _ ↦ ℕ)]
    set P := ∏ i : Fin r, 1 / (((p.1 i.castSucc + 2 : ℕ) : ℝ) ^ f i)
    set X : ℝ := ((p.1 (Fin.last r) + 2 : ℕ) : ℝ)
    have hX_ne : X ≠ 0 := by dsimp [X]; positivity
    have hpow : X ^ b = X ^ (b - 1) * X := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ b), pow_succ]
    rw [hpow]; field_simp [hX_ne]
  refine ⟨hsum_inr.congr hinr_eq, ?_⟩
  rw [heq_v, heq_s, ← hsum_v.tsum_sub hsum_s, ← eqv.symm.tsum_eq,
    Summable.tsum_sum (hsum_eqv.comp_injective Sum.inl_injective) hsum_inr,
    tsum_congr hinl_zero, tsum_zero, zero_add]
  exact tsum_congr hinr_eq

private lemma summable_and_cellTermFn_snoc_one {r : ℕ} (f : Fin (r + 1) → ℕ)
    (hadm : IsAdmissibleIndex (List.ofFn f)) (hsum : Summable (cellTermFn r f)) :
    let f1 := Fin.snoc (α := fun _ ↦ ℕ) f 1
    Summable (cellTermFn (r + 1) f1) ∧
      (∑' n, cellTermFn (r + 1) f1 n) +
        MultipleZeta.unsignedZetaStarFrom 2 (List.ofFn f ++ [1]) =
      ∑' p, cellTermFn r f p := by
  intro f1
  have hadm1 : IsAdmissibleIndex (List.ofFn f1) := by
    rw [ofFn_snoc]; exact hadm.append_singleton le_rfl
  obtain ⟨huz_sum, huz_eq⟩ := unsignedZetaStarFrom_two_ofFn_eq f1 hadm1
  let uzTerm : AntiSeqC (r + 2) → ℝ := fun n ↦
    ∏ i : Fin (r + 2), 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ f1 i)
  let comb : AntiSeqC (r + 2) → ℝ := fun n ↦ cellTermFn (r + 1) f1 n + uzTerm n
  let fib := antitoneLastFiberEquivCell r
  have hcomb_nn : ∀ n, 0 ≤ comb n := fun n ↦ by
    dsimp only [comb, cellTermFn, uzTerm]
    refine add_nonneg (mul_nonneg ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
    have : (2 : ℝ) ≤ ((n.1 (Fin.last (r + 1)) + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 2 _
    linarith
  have hfiber_sum : ∀ p : AntiSeqC (r + 1),
      (∑ j : Fin (p.1 (Fin.last r) + 1), comb (fib.symm ⟨p, j⟩)) = cellTermFn r f p := fun p ↦ by
    have hterm : ∀ j : Fin (p.1 (Fin.last r) + 1),
        comb (fib.symm ⟨p, j⟩) =
          ∏ i : Fin (r + 1), 1 / (((p.1 i + 2 : ℕ) : ℝ) ^ f i) := fun j ↦ by
      have hlast : (fib.symm ⟨p, j⟩).1 (Fin.last (r + 1)) = j.1 := by
        dsimp only [fib, antitoneLastFiberEquivCell, Equiv.coe_fn_symm_mk]; simp
      have hcast : ∀ i : Fin (r + 1), (fib.symm ⟨p, j⟩).1 i.castSucc = p.1 i := fun i ↦ by
        dsimp only [fib, antitoneLastFiberEquivCell, Equiv.coe_fn_symm_mk]
        simp [Fin.castSucc_ne_last]
      have hprod : (∏ i : Fin (r + 2), 1 / ((((fib.symm ⟨p, j⟩).1 i + 2 : ℕ) : ℝ) ^ f1 i)) =
          (∏ i : Fin (r + 1), 1 / (((p.1 i + 2 : ℕ) : ℝ) ^ f i)) *
            (1 / ((j.1 + 2 : ℕ) : ℝ)) := by
        rw [Fin.prod_univ_castSucc]
        simp only [f1, Fin.snoc_castSucc (α := fun _ ↦ ℕ), Fin.snoc_last (α := fun _ ↦ ℕ),
          hcast, hlast, pow_one]
      dsimp only [comb, cellTermFn, uzTerm]
      rw [hlast, hprod]
      have hj_ne : ((j.1 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hj_ne]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [cellTermFn]
    congr 1; push_cast; ring
  have hfin : ∀ p : AntiSeqC (r + 1),
      Summable (fun j : Fin (p.1 (Fin.last r) + 1) ↦ comb (fib.symm ⟨p, j⟩)) :=
    fun _ ↦ (hasSum_fintype _).summable
  have hsig : Summable (fun q : Σ p : AntiSeqC (r + 1), Fin (p.1 (Fin.last r) + 1) ↦
      comb (fib.symm q)) :=
    (summable_sigma_of_nonneg fun q ↦ hcomb_nn (fib.symm q)).mpr
      ⟨hfin, hsum.congr fun p ↦ by rw [tsum_fintype, hfiber_sum]⟩
  have hcomb_sum : Summable comb := fib.symm.summable_iff.mp hsig
  have hcell1_sum : Summable (cellTermFn (r + 1) f1) := by
    refine hcomb_sum.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · dsimp only [cellTermFn]
      refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
      have : (2 : ℝ) ≤ ((n.1 (Fin.last (r + 1)) + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left 2 _
      linarith
    · have : 0 ≤ uzTerm n := Finset.prod_nonneg fun _ _ ↦ by positivity
      dsimp only [comb]; linarith
  refine ⟨hcell1_sum, ?_⟩
  rw [← ofFn_snoc f 1, huz_eq]
  change (∑' n, cellTermFn (r + 1) f1 n) + (∑' n, uzTerm n) = _
  rw [← hcell1_sum.tsum_add huz_sum]
  change (∑' n, comb n) = _
  rw [← fib.symm.tsum_eq, hsig.tsum_sigma' hfin]
  exact tsum_congr fun p ↦ by rw [tsum_fintype, hfiber_sum]

private def cellTrailFn {r : ℕ} (f0 : Fin r → ℕ) (b : ℕ) : (d : ℕ) → Fin ((r + d) + 1) → ℕ
  | 0 => Fin.snoc (α := fun _ ↦ ℕ) f0 b
  | d + 1 => Fin.snoc (α := fun _ ↦ ℕ) (cellTrailFn f0 b d) 1

private lemma ofFn_cellTrailFn {r : ℕ} (f0 : Fin r → ℕ) (b : ℕ) :
    ∀ d : ℕ, List.ofFn (cellTrailFn f0 b d) = List.ofFn f0 ++ b :: List.replicate d 1
  | 0 => by rw [cellTrailFn, ofFn_snoc]; simp
  | d + 1 => by
    rw [cellTrailFn, ofFn_snoc, ofFn_cellTrailFn f0 b d, List.replicate_succ']
    simp

private lemma summable_and_sub_cellUpperIndex_aux {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    Summable (fun n : {n : Fin s.length → ℕ // Antitone n} ↦
      (((n.1 ⟨s.length - 1, Nat.sub_lt hs.one_le_length zero_lt_one⟩ + 2 : ℕ) : ℝ) - 1) *
        ∏ i : Fin s.length, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ s[i])) ∧
      MultipleZeta.multipleZetaStar (cellUpperIndex s) - MultipleZeta.multipleZetaStar s =
        ∑' n : {n : Fin s.length → ℕ // Antitone n},
          (((n.1 ⟨s.length - 1, Nat.sub_lt hs.one_le_length zero_lt_one⟩ + 2 : ℕ) : ℝ) - 1) *
            ∏ i : Fin s.length, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ s[i]) := by
  obtain ⟨u, b, m, hs_eq, hb2, hnil, hne_u⟩ := exists_last_two_le_decomp hs hne
  let f0 : Fin u.length → ℕ := fun i ↦ u[i.1]
  have hof_u : List.ofFn f0 = u := List.ext_getElem (by simp [f0]) fun _ _ _ ↦ by simp [f0]
  have hadm_ub : IsAdmissibleIndex (List.ofFn f0 ++ [b]) := by
    rw [hof_u]
    by_cases h0 : u = []
    · subst h0; exact (isAdmissibleIndex_cons_iff b []).mpr ⟨hb2, fun _ hx ↦ nomatch hx⟩
    · exact (hne_u h0).append_singleton (by omega)
  have hadm_v : IsAdmissibleIndex (List.ofFn f0 ++ [b - 1]) := by
    rw [hof_u]
    by_cases h0 : u = []
    · subst h0; have := hnil rfl
      exact (isAdmissibleIndex_cons_iff _ []).mpr ⟨by omega, fun _ hx ↦ nomatch hx⟩
    · exact (hne_u h0).append_singleton (by omega)
  have hind : ∀ d : ℕ,
      Summable (cellTermFn (u.length + d) (cellTrailFn f0 b d)) ∧
        MultipleZeta.multipleZetaStar (u ++ [b - 1]) -
            MultipleZeta.multipleZetaStar (List.ofFn (cellTrailFn f0 b d)) =
          ∑' n : AntiSeqC ((u.length + d) + 1),
            cellTermFn (u.length + d) (cellTrailFn f0 b d) n := by
    intro d; induction d with
    | zero =>
      have hb0 := summable_and_cellTermFn_base f0 hb2 hadm_ub hadm_v
      rw [cellTrailFn, ofFn_snoc, hof_u]
      simpa only [Nat.add_zero, hof_u] using hb0
    | succ d ih =>
      have hadm_d : IsAdmissibleIndex (List.ofFn (cellTrailFn f0 b d)) := by
        rw [ofFn_cellTrailFn, hof_u]
        have hrew : u ++ b :: List.replicate d 1 = (u ++ [b]) ++ List.replicate d 1 := by simp
        rw [hrew]
        exact isAdmissibleIndex_append_of_one_le (by rwa [hof_u] at hadm_ub)
          fun x hx ↦ by rw [List.eq_of_mem_replicate hx]
      obtain ⟨hsum1, hadd1⟩ := summable_and_cellTermFn_snoc_one (cellTrailFn f0 b d) hadm_d ih.1
      have hsub1 := multipleZetaStar_append_singleton_sub hadm_d (k := 1) le_rfl
      have hof1 : List.ofFn (cellTrailFn f0 b (d + 1)) =
          List.ofFn (cellTrailFn f0 b d) ++ [1] := ofFn_snoc _ 1
      change Summable (cellTermFn ((u.length + d) + 1)
          (Fin.snoc (α := fun _ ↦ ℕ) (cellTrailFn f0 b d) 1)) ∧
        MultipleZeta.multipleZetaStar (u ++ [b - 1]) -
            MultipleZeta.multipleZetaStar (List.ofFn (cellTrailFn f0 b (d + 1))) =
          ∑' n, cellTermFn ((u.length + d) + 1)
            (Fin.snoc (α := fun _ ↦ ℕ) (cellTrailFn f0 b d) 1) n
      refine ⟨hsum1, ?_⟩
      rw [hof1]
      linarith [ih.2]
  obtain ⟨hsum_m, heq_m⟩ := hind m
  have hs_ofFn : s = List.ofFn (cellTrailFn f0 b m) := by
    rw [ofFn_cellTrailFn, hof_u, ← hs_eq]
  have hlen_m : s.length = (u.length + m) + 1 := by rw [hs_ofFn, List.length_ofFn]
  let e : AntiSeqC s.length ≃ AntiSeqC ((u.length + m) + 1) :=
    { toFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen_m.symm), fun _ _ hij ↦ n.2 hij⟩
      invFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen_m), fun _ _ hij ↦ n.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hterm : ∀ n : AntiSeqC s.length,
      cellTermFn (u.length + m) (cellTrailFn f0 b m) (e n) =
        (((n.1 ⟨s.length - 1, Nat.sub_lt hs.one_le_length zero_lt_one⟩ + 2 : ℕ) : ℝ) - 1) *
          ∏ i : Fin s.length, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ s[i]) := fun n ↦ by
    dsimp only [cellTermFn]
    congr 1
    · have hidx : ((Fin.last (u.length + m)).cast hlen_m.symm) =
          ⟨s.length - 1, Nat.sub_lt hs.one_le_length zero_lt_one⟩ := by
        refine Fin.ext ?_; simp [hlen_m]
      change (((n.1 ((Fin.last (u.length + m)).cast hlen_m.symm) + 2 : ℕ) : ℝ) - 1) = _
      rw [hidx]
    · rw [← (finCongr hlen_m).prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change 1 / (((n.1 (((finCongr hlen_m) i).cast hlen_m.symm) + 2 : ℕ) : ℝ) ^
        cellTrailFn f0 b m ((finCongr hlen_m) i)) =
        1 / (((n.1 i + 2 : ℕ) : ℝ) ^ s[i.1])
      have hc : ((finCongr hlen_m) i).cast hlen_m.symm = i := Fin.ext (by simp)
      have hs_get : s[i.1]'i.2 = cellTrailFn f0 b m ((finCongr hlen_m) i) := by
        have haux : ∀ (w : List ℕ) (_ : w = List.ofFn (cellTrailFn f0 b m))
            (hj : i.1 < w.length) (hj' : i.1 < (u.length + m) + 1),
            w[i.1]'hj = cellTrailFn f0 b m ⟨i.1, hj'⟩ := by
          rintro _ rfl _ _; rw [List.getElem_ofFn]
        exact haux s hs_ofFn i.2 (hlen_m ▸ i.2)
      rw [hc, hs_get]
  have hcu : cellUpperIndex s = u ++ [b - 1] := by
    rw [hs_eq, cellUpperIndex_append_cons_replicate_one u hb2 m]
  refine ⟨(e.summable_iff.mpr hsum_m).congr hterm, ?_⟩
  calc
    MultipleZeta.multipleZetaStar (cellUpperIndex s) - MultipleZeta.multipleZetaStar s =
        MultipleZeta.multipleZetaStar (u ++ [b - 1]) -
          MultipleZeta.multipleZetaStar (List.ofFn (cellTrailFn f0 b m)) := by
      rw [hcu, ← hs_ofFn]
    _ = ∑' n, cellTermFn (u.length + m) (cellTrailFn f0 b m) n := heq_m
    _ = ∑' n, cellTermFn (u.length + m) (cellTrailFn f0 b m) (e n) := (e.tsum_eq _).symm
    _ = _ := tsum_congr hterm

/-- Summability of the series in **Lemma `\label{z}`** (`lines 843–849`). -/
theorem summable_zetaStarCell_series {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    Summable (fun n : {n : Fin s.length → ℕ // Antitone n} ↦
      (((n.1 ⟨s.length - 1, Nat.sub_lt hs.one_le_length zero_lt_one⟩ + 2 : ℕ) : ℝ) - 1) *
        ∏ i : Fin s.length, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ s[i])) :=
  (summable_and_sub_cellUpperIndex_aux hs hne).1

/-- Real endpoint difference identity for **Lemma `\label{z}`** (`lines 843–880`): for
$s = (k_1, \dots, k_r) \in \mathcal{S}$ with $s \ne (2, \{1\}^{r-1})$,
$\zeta^\star(\mathrm{cellUpperIndex}(s)) - \zeta^\star(s) =
\sum_{n_1 \ge \cdots \ge n_r \ge 2} \frac{n_r - 1}{n_1^{k_1} \cdots n_r^{k_r}}$. -/
theorem multipleZetaStar_cellUpperIndex_sub {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    MultipleZeta.multipleZetaStar (cellUpperIndex s) - MultipleZeta.multipleZetaStar s =
      ∑' n : {n : Fin s.length → ℕ // Antitone n},
        (((n.1 ⟨s.length - 1, Nat.sub_lt hs.one_le_length zero_lt_one⟩ + 2 : ℕ) : ℝ) - 1) *
          ∏ i : Fin s.length, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ s[i]) :=
  (summable_and_sub_cellUpperIndex_aux hs hne).2

/-- **Lemma `\label{z}`** (`ENNReal` Lebesgue measure form, `lines 843–849`): for
$s = (k_1, \dots, k_r) \in \mathcal{S}$ with $s \ne (2, \{1\}^{r-1})$,
$m(Z_{k_1, \dots, k_r}) = \sum_{n_1 \ge \cdots \ge n_r \ge 2}
\frac{n_r - 1}{n_1^{k_1} \cdots n_r^{k_r}}$. -/
theorem volume_zetaStarCell {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    volume (zetaStarCell s) =
      ENNReal.ofReal (∑' n : {n : Fin s.length → ℕ // Antitone n},
        (((n.1 ⟨s.length - 1, Nat.sub_lt hs.one_le_length zero_lt_one⟩ + 2 : ℕ) : ℝ) - 1) *
          ∏ i : Fin s.length, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ s[i])) := by
  rw [zetaStarCell_def, Real.volume_Ioc, multipleZetaStar_cellUpperIndex_sub hs hne]

/-- **Lemma `\label{z}`** (`Measure.real` form, `lines 843–849`): real Lebesgue measure evaluation
of $Z_{k_1, \dots, k_r}$. -/
theorem volume_real_zetaStarCell {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hne : s ≠ 2 :: List.replicate (s.length - 1) 1) :
    volume.real (zetaStarCell s) =
      ∑' n : {n : Fin s.length → ℕ // Antitone n},
        (((n.1 ⟨s.length - 1, Nat.sub_lt hs.one_le_length zero_lt_one⟩ + 2 : ℕ) : ℝ) - 1) *
          ∏ i : Fin s.length, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ s[i]) := by
  rw [Measure.real, volume_zetaStarCell hs hne, ENNReal.toReal_ofReal]
  exact tsum_nonneg fun n ↦ mul_nonneg
    (by
      have : (2 : ℝ) ≤
          ((n.1 ⟨s.length - 1, Nat.sub_lt hs.one_le_length zero_lt_one⟩ + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left 2 _
      linarith)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

end CellMeasure

end Papers.arxiv_2503_23286
