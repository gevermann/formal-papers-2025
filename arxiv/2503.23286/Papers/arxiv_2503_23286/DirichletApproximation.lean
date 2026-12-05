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

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dirichlet-Type Approximation Criterion for Multiple Zeta-Star Values

This module formalizes, under standard Lean axioms, Theorem `\label{diri}` and its proof from
Sections 1 and 3 (`lines 146–155, 534–625`) of Jiangtao Li, *Diophantine approximation of
multiple zeta-star values* (`arXiv:2503.23286`), characterizing real numbers
$\alpha \in (1, +\infty) \setminus \mathcal{Z}^\star$ via infinitely many admissible depth-$r$
approximations within the unit-appended zeta-star tail.

## Main declarations

- `Papers.arxiv_2503_23286.unsignedZetaStarFrom_lt_one_of_two_le_length`,
  `Papers.arxiv_2503_23286.unsignedZetaStarFrom_append_one_lt_take`: tail-splitting inequalities
  bounding $\sum_{n_1 \ge \cdots \ge n_{r+1} \ge 2} \frac{1}{n_1^{k_1} \cdots n_r^{k_r} n_{r+1}}$
  strictly below $\sum_{n_1 \ge \cdots \ge n_{j_0} \ge 2} \frac{1}{n_1^{k_1} \cdots
  n_{j_0}^{k_{j_0}}}$ whenever $k_{j_0 + 1} \ge 2$ (`lines 598–607`).
- `Papers.arxiv_2503_23286.multipleZetaStar_take_sub_take`,
  `Papers.arxiv_2503_23286.multipleZetaStar_sub_take`: telescoping expansion of
  $\zeta^\star(k_1, \dots, k_r) - \zeta^\star(k_1, \dots, k_{s_0})$ into a finite sum of
  `MultipleZeta.unsignedZetaStarFrom 2` prefix tails (`line 585`).
- `Papers.arxiv_2503_23286.not_mem_multipleZetaStarSet_iff_frequently_lt_tail`,
  `Papers.arxiv_2503_23286.not_mem_multipleZetaStarSet_iff_frequently_lt_sub`,
  `Papers.arxiv_2503_23286.mem_multipleZetaStarSet_iff_eventually_le_tail`: Theorem
  `\label{diri}` (`lines 146–155, 534–624`).
- `Papers.arxiv_2503_23286.constTwoSeq`,
  `Papers.arxiv_2503_23286.frequently_lt_tail_zetaStarCorrespondence_constTwoSeq`,
  `Papers.arxiv_2503_23286.finite_depths_lt_tail_multipleZetaStar_singleton_two`: concrete
  non-vacuity benchmarks for $\eta(2, 2, \dots) \notin \mathcal{Z}^\star$ and
  $\zeta^\star(2) \in \mathcal{Z}^\star$.

## Source correspondence

Corresponds to Section 1 (`lines 146–155`) and Section 3 (`lines 534–625`) of
`Diophantine_approximation_of_multiple_zeta-star_values.tex`.

## Formalization Notes

None for Theorem `\label{diri}`.
-/

public section

namespace Papers.arxiv_2503_23286

open Filter Finset Set
open scoped Topology

section TailSplittingBounds

private lemma summable_unsignedZetaStarFrom_two_ofFn {r : ℕ} {s : List ℕ}
    (hs : IsAdmissibleIndex s) (hlen : s.length = r) :
    Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
      ∏ i : Fin r,
        1 / (((n.1 i + 2 : ℕ) : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)))) := by
  subst hlen
  exact MultipleZeta.summable_unsignedZetaStarFrom (m := 2) (by decide)
    (fun c hc ↦ hs.one_le_mem hc) (fun hne ↦ hs.two_le_head hne)

private lemma unsignedZetaStarFrom_two_eq_ofFn {r : ℕ} {s : List ℕ} (hlen : s.length = r) :
    MultipleZeta.unsignedZetaStarFrom 2 s = ∑' n : {n : Fin r → ℕ // Antitone n},
      ∏ i : Fin r,
        1 / (((n.1 i + 2 : ℕ) : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm))) := by
  subst hlen; rfl

/-- Every tail sum `MultipleZeta.unsignedZetaStarFrom 2 s` is nonnegative. -/
theorem unsignedZetaStarFrom_two_nonneg (s : List ℕ) :
    0 ≤ MultipleZeta.unsignedZetaStarFrom 2 s := by
  rw [MultipleZeta.unsignedZetaStarFrom_def]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- For every admissible index tuple $s \in \mathcal{S}$,
`MultipleZeta.unsignedZetaStarFrom 2 s` is strictly positive. -/
theorem unsignedZetaStarFrom_two_pos {s : List ℕ} (hs : IsAdmissibleIndex s) :
    0 < MultipleZeta.unsignedZetaStarFrom 2 s := by
  have hsum := MultipleZeta.summable_unsignedZetaStarFrom (m := 2) (by decide)
    (fun c hc ↦ hs.one_le_mem hc) (fun hne ↦ hs.two_le_head hne)
  let z₀ : {n : Fin s.length → ℕ // Antitone n} := ⟨fun _ ↦ 0, antitone_const⟩
  rw [MultipleZeta.unsignedZetaStarFrom_def]
  exact lt_of_lt_of_le (Finset.prod_pos fun _ _ ↦ by positivity)
    (hsum.le_tsum z₀ fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- Majorization of an admissible tail series by $(2, 1, \dots, 1)$ of the same depth
(`line 603`). -/
theorem unsignedZetaStarFrom_le_two_cons_replicate_one {v : List ℕ} (hv : IsAdmissibleIndex v) :
    MultipleZeta.unsignedZetaStarFrom 2 v ≤
      MultipleZeta.unsignedZetaStarFrom 2 (2 :: List.replicate (v.length - 1) 1) := by
  rcases hv with ⟨c, cs, rfl, hc, hcs⟩
  simp only [List.length_cons, Nat.add_sub_cancel]
  have hv_adm : IsAdmissibleIndex (c :: cs) := (isAdmissibleIndex_cons_iff c cs).mpr ⟨hc, hcs⟩
  have hw_adm : IsAdmissibleIndex (2 :: List.replicate cs.length 1) :=
    isAdmissibleIndex_cons_replicate_one le_rfl cs.length
  have hlen_v : (c :: cs).length = cs.length + 1 := rfl
  have hlen_w : (2 :: List.replicate cs.length 1).length = cs.length + 1 := by simp
  rw [unsignedZetaStarFrom_two_eq_ofFn hlen_v, unsignedZetaStarFrom_two_eq_ofFn hlen_w]
  refine (summable_unsignedZetaStarFrom_two_ofFn hv_adm hlen_v).tsum_le_tsum (fun n ↦ ?_)
    (summable_unsignedZetaStarFrom_two_ofFn hw_adm hlen_w)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  have hbase : (1 : ℝ) ≤ ((n.1 i + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 (n.1 i + 1)
  have hexp : (2 :: List.replicate cs.length 1)[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_w.symm) ≤
      (c :: cs)[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_v.symm) :=
    Fin.cases (by simp [hc]) (fun j ↦ by
      simp only [Fin.val_succ, List.getElem_cons_succ, List.getElem_replicate]
      exact hcs cs[j.1] (List.getElem_mem _)) i
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hbase hexp)

/-- Every admissible index tuple $v \in \mathcal{S}$ of depth at least $2$ satisfies
$\sum_{n_1 \ge \cdots \ge n_p \ge 2} \frac{1}{n_1^{v_1} \cdots n_p^{v_p}} < 1$
(`lines 603–605`). -/
theorem unsignedZetaStarFrom_lt_one_of_two_le_length {v : List ℕ} (hv : IsAdmissibleIndex v)
    (hlen : 2 ≤ v.length) : MultipleZeta.unsignedZetaStarFrom 2 v < 1 :=
  (unsignedZetaStarFrom_le_two_cons_replicate_one hv).trans_lt
    (unsignedZetaStarFrom_two_cons_replicate_one_lt_one hlen)

/-- Tail-splitting bound (`lines 598–607`): if $k \in \mathcal{S}$ has $k[j_0] \ge 2$ at some
index $1 \le j_0 < k.\mathrm{length}$, then the unit-appended tail of $k$ is strictly smaller
than the prefix tail at depth $j_0$. -/
theorem unsignedZetaStarFrom_append_one_lt_take {k : List ℕ} (hk : IsAdmissibleIndex k)
    {j₀ : ℕ} (hj₁ : 1 ≤ j₀) (hj₀ : j₀ < k.length) (hkj : 2 ≤ k[j₀]) :
    MultipleZeta.unsignedZetaStarFrom 2 (k ++ [1]) <
      MultipleZeta.unsignedZetaStarFrom 2 (k.take j₀) := by
  have hu : IsAdmissibleIndex (k.take j₀) := hk.take hj₁
  have hdrop_adm : IsAdmissibleIndex (k.drop j₀) := by
    rw [List.drop_eq_getElem_cons hj₀, isAdmissibleIndex_cons_iff]
    exact ⟨hkj, fun x hx ↦ hk.one_le_mem (List.mem_of_mem_drop hx)⟩
  have hv : IsAdmissibleIndex (k.drop j₀ ++ [1]) := hdrop_adm.append_singleton le_rfl
  have hv_len : 2 ≤ (k.drop j₀ ++ [1]).length := by
    simp only [List.length_append, List.length_drop, List.length_singleton]; omega
  rw [show k ++ [1] = k.take j₀ ++ (k.drop j₀ ++ [1]) by
    rw [← List.append_assoc, List.take_append_drop]]
  nlinarith [unsignedZetaStarFrom_append_le hu hv,
    unsignedZetaStarFrom_lt_one_of_two_le_length hv hv_len, unsignedZetaStarFrom_two_pos hu]

end TailSplittingBounds

section PrefixOrderAndTelescoping

/-- Order Sandwich Lemma (`lines 567–571`): if $(k ++ [c]) \succ l \succ k$, then $k$ is a
strict prefix of $l$. -/
theorem lt_length_of_indexGt_append_of_indexGt {k l : List ℕ} {c : ℕ}
    (h1 : IndexGt (k ++ [c]) l) (h2 : IndexGt l k) :
    ∃ h : k.length < l.length, ∀ (i : ℕ) (hi : i < k.length),
      l[i]'(Nat.lt_trans hi h) = k[i] := by
  rcases h2 with hpref | ⟨j, hjl, hjk, heq, hlt⟩
  · exact hpref
  · refine (indexGt_irrefl _ (indexGt_trans h1 (Or.inr ⟨j, hjl, by simp; omega, ?_, ?_⟩))).elim
    · exact fun i hij ↦ by rw [heq i hij, List.getElem_append_left (Nat.lt_trans hij hjk)]
    · rw [List.getElem_append_left hjk]; exact hlt

/-- When $l.\mathrm{length} < k.\mathrm{length}$, $(k ++ [c]) \succ l$ forces $k \succ l$
(`lines 562–572`). -/
theorem indexGt_of_indexGt_append_of_length_lt {k l : List ℕ} {c : ℕ}
    (h1 : IndexGt (k ++ [c]) l) (hlen : l.length < k.length) : IndexGt k l := by
  rcases indexGt_trichotomy k l with hgt | rfl | hlt
  · exact hgt
  · exact (Nat.lt_irrefl _ hlen).elim
  · exact (Nat.lt_asymm hlen (lt_length_of_indexGt_append_of_indexGt h1 hlt).1).elim

/-- When $k \succ l$ and $l.\mathrm{length} < k.\mathrm{length}$, the length-$l.\mathrm{length}$
prefix of $k$ satisfies $(k.\mathrm{take}\; l.\mathrm{length}) \succ l$ or equals $l$
(`lines 573–580`). -/
theorem indexGt_or_eq_take_of_indexGt {k l : List ℕ} (hkl : IndexGt k l)
    (hlen : l.length < k.length) : IndexGt (k.take l.length) l ∨ k.take l.length = l := by
  have htake_len : (k.take l.length).length = l.length :=
    List.length_take_of_le (Nat.le_of_lt hlen)
  rcases indexGt_trichotomy (k.take l.length) l with
      hgt | heq | (⟨hbad, _⟩ | ⟨j, hjl, _, heq, hlt⟩)
  · exact Or.inl hgt
  · exact Or.inr heq
  · omega
  · refine (indexGt_irrefl _ (indexGt_trans hkl
      (Or.inr ⟨j, hjl, Nat.lt_trans hjl hlen, ?_, ?_⟩))).elim
    · exact fun i hij ↦ by simpa [List.getElem_take] using heq i hij
    · simpa [List.getElem_take] using hlt

private lemma take_succ_eq_take_append_getElem {k : List ℕ} {m : ℕ} (hm : m < k.length) :
    k.take (m + 1) = k.take m ++ [k[m]] := by
  refine List.ext_getElem (by simp [Nat.succ_le_of_lt hm]) fun i h1 _ ↦ ?_
  rw [List.getElem_take]
  by_cases hi : i < m
  · rw [List.getElem_append_left (by simp [Nat.le_of_lt hm, hi]), List.getElem_take]
  · have hi_eq : i = m := by simp [Nat.succ_le_of_lt hm] at h1; omega
    subst hi_eq; rw [List.getElem_append_right (by simp [Nat.le_of_lt hm])]
    simp [Nat.le_of_lt hm]

/-- Telescoping expansion of $\zeta^\star(k.\mathrm{take}\; n) -
\zeta^\star(k.\mathrm{take}\; s_0)$ across intermediate prefixes (`line 585`). -/
theorem multipleZetaStar_take_sub_take {k : List ℕ} (hk : IsAdmissibleIndex k)
    {s₀ n : ℕ} (hs₀ : 1 ≤ s₀) (hsn : s₀ ≤ n) (hn : n ≤ k.length) :
    MultipleZeta.multipleZetaStar (k.take n) -
        MultipleZeta.multipleZetaStar (k.take s₀) =
      ∑ m ∈ Finset.Icc (s₀ + 1) n, MultipleZeta.unsignedZetaStarFrom 2 (k.take m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsn
  induction d with
  | zero =>
    simp only [Nat.add_zero, sub_self, Finset.Icc_eq_empty (by omega : ¬ s₀ + 1 ≤ s₀),
      Finset.sum_empty]
  | succ d ih =>
    have hd_lt : s₀ + d < k.length := by omega
    have hstep : MultipleZeta.multipleZetaStar (k.take (s₀ + d + 1)) -
        MultipleZeta.multipleZetaStar (k.take (s₀ + d)) =
        MultipleZeta.unsignedZetaStarFrom 2 (k.take (s₀ + d + 1)) := by
      rw [take_succ_eq_take_append_getElem hd_lt]
      exact multipleZetaStar_append_singleton_sub (hk.take (by omega))
        (hk.one_le_mem (List.getElem_mem _))
    rw [show s₀ + (d + 1) = s₀ + d + 1 by omega,
      Finset.sum_Icc_succ_top (by omega) (fun m ↦ MultipleZeta.unsignedZetaStarFrom 2 (k.take m)),
      ← ih (by omega) (by omega), ← hstep]
    ring

/-- Telescoping expansion of $\zeta^\star(k) - \zeta^\star(k.\mathrm{take}\; s_0)$
(`line 585`). -/
theorem multipleZetaStar_sub_take {k : List ℕ} (hk : IsAdmissibleIndex k)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hsk : s₀ ≤ k.length) :
    MultipleZeta.multipleZetaStar k - MultipleZeta.multipleZetaStar (k.take s₀) =
      ∑ m ∈ Finset.Icc (s₀ + 1) k.length, MultipleZeta.unsignedZetaStarFrom 2 (k.take m) := by
  simpa only [List.take_length] using multipleZetaStar_take_sub_take hk hs₀ hsk le_rfl

end PrefixOrderAndTelescoping

section DirichletCriterion

private lemma multipleZetaStar_append_le_append_one {s : List ℕ} (hs : IsAdmissibleIndex s)
    {c : ℕ} (hc : 1 ≤ c) :
    MultipleZeta.multipleZetaStar (s ++ [c]) ≤ MultipleZeta.multipleZetaStar (s ++ [1]) := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact le_rfl
  · exact (multipleZetaStar_gt_of_indexGt (hs.append_singleton le_rfl)
      (hs.append_singleton hc) (Or.inr ⟨s.length, by simp, by simp,
        fun i hij ↦ by rw [List.getElem_append_left hij, List.getElem_append_left hij],
        by simp [hlt]⟩)).le

private lemma frequently_lt_tail_of_not_mem {α : ℝ} (hα : 1 < α)
    (hnot : α ∉ multipleZetaStarSet) :
    ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
      IsAdmissibleIndex s ∧ s.length = r ∧
        |α - MultipleZeta.multipleZetaStar s| <
          MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]) := by
  set l := zetaStarSeq α hα
  have hα_eq : zetaStarCorrespondence l = α := zetaStarCorrespondence_zetaStarSeq hα
  have hfreq2 : ∃ᶠ r : ℕ in atTop, 2 ≤ l.1 r :=
    (zetaStarCorrespondence_not_mem_multipleZetaStarSet_iff l).mp (hα_eq.symm ▸ hnot)
  refine (hfreq2.and_eventually (eventually_ge_atTop 1)).mono fun r ⟨hr2, hr1⟩ ↦ ?_
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr1).symm⟩
  set s := prefixList l.1 (r' + 1)
  have hs : IsAdmissibleIndex s := l.2.isAdmissibleIndex_prefixList r'
  have hlow : MultipleZeta.multipleZetaStar s < α :=
    hα_eq ▸ multipleZetaStar_prefixList_lt_zetaStarCorrespondence l r'
  obtain ⟨t, hr_lt_t, ht2⟩ : ∃ t : ℕ, r' + 1 < t ∧ 2 ≤ l.1 t := by
    obtain ⟨t, ht2, hgt⟩ := (hfreq2.and_eventually (eventually_gt_atTop (r' + 1))).exists
    exact ⟨t, hgt, ht2⟩
  have hhigh_dec : α < MultipleZeta.multipleZetaStar (s ++ [l.1 (r' + 1) - 1]) :=
    hα_eq ▸ zetaStarCorrespondence_lt_multipleZetaStar_decrement_of_exists hr2 (by omega)
      ⟨t, hr_lt_t, ht2⟩
  have hhigh : α < MultipleZeta.multipleZetaStar (s ++ [1]) :=
    hhigh_dec.trans_le (multipleZetaStar_append_le_append_one hs (by omega))
  refine ⟨s, hs, length_prefixList l.1 (r' + 1), ?_⟩
  rw [abs_of_pos (sub_pos.mpr hlow), ← multipleZetaStar_append_singleton_sub hs le_rfl]
  linarith

private lemma not_mem_of_frequently_lt_tail {α : ℝ}
    (hfreq : ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
      IsAdmissibleIndex s ∧ s.length = r ∧
        |α - MultipleZeta.multipleZetaStar s| <
          MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1])) :
    α ∉ multipleZetaStarSet := by
  intro hmem
  obtain ⟨l, hl, rfl⟩ := mem_multipleZetaStarSet_iff.mp hmem
  set s₀ := l.length
  have hs₀ : 1 ≤ s₀ := hl.one_le_length
  obtain ⟨r, ⟨k, hk, hlen, habs⟩, hr_ge⟩ :=
    (hfreq.and_eventually (eventually_ge_atTop (s₀ + 2))).exists
  have hs₀_lt : s₀ < k.length := by omega
  have hlt_app : MultipleZeta.multipleZetaStar l < MultipleZeta.multipleZetaStar (k ++ [1]) := by
    have h1 := le_abs_self (MultipleZeta.multipleZetaStar l - MultipleZeta.multipleZetaStar k)
    have h2 := multipleZetaStar_append_singleton_sub hk le_rfl
    linarith
  have hgt_ext : IndexGt (k ++ [1]) l :=
    (indexGt_iff_multipleZetaStar_lt (hk.append_singleton le_rfl) hl).mpr hlt_app
  have hkl : IndexGt k l := indexGt_of_indexGt_append_of_length_lt hgt_ext hs₀_lt
  have hle_take : MultipleZeta.multipleZetaStar l ≤
      MultipleZeta.multipleZetaStar (k.take s₀) := by
    rcases indexGt_or_eq_take_of_indexGt hkl hs₀_lt with hgt_take | heq_take
    · exact (multipleZetaStar_gt_of_indexGt (hk.take hs₀) hl hgt_take).le
    · rw [heq_take]
  have hsub_le_abs : MultipleZeta.multipleZetaStar k - MultipleZeta.multipleZetaStar (k.take s₀) ≤
      |MultipleZeta.multipleZetaStar l - MultipleZeta.multipleZetaStar k| := by
    have hneg := neg_le_abs (MultipleZeta.multipleZetaStar l - MultipleZeta.multipleZetaStar k)
    linarith
  have hsum_lt : (∑ m ∈ Finset.Icc (s₀ + 1) r, MultipleZeta.unsignedZetaStarFrom 2 (k.take m)) <
      MultipleZeta.unsignedZetaStarFrom 2 (k ++ [1]) := by
    have htel := multipleZetaStar_sub_take hk hs₀ (Nat.le_of_lt hs₀_lt)
    rw [hlen] at htel
    linarith
  by_cases hex : ∃ (j₀ : ℕ) (hj₀ : j₀ < k.length), s₀ + 1 ≤ j₀ ∧ 2 ≤ k[j₀]
  · obtain ⟨j₀, hj₀, hj_ge, hkj⟩ := hex
    have hsplit_lt := unsignedZetaStarFrom_append_one_lt_take hk (by omega) hj₀ hkj
    have hj_mem : j₀ ∈ Finset.Icc (s₀ + 1) r := Finset.mem_Icc.mpr ⟨hj_ge, by omega⟩
    have hj_le_sum : MultipleZeta.unsignedZetaStarFrom 2 (k.take j₀) ≤
        ∑ m ∈ Finset.Icc (s₀ + 1) r, MultipleZeta.unsignedZetaStarFrom 2 (k.take m) :=
      Finset.single_le_sum (fun m _ ↦ unsignedZetaStarFrom_two_nonneg (k.take m)) hj_mem
    linarith
  · push Not at hex
    have hkr1_lt : r - 1 < k.length := by omega
    have hkr1_eq : k[r - 1] = 1 := by
      have h1 := hk.one_le_mem (List.getElem_mem hkr1_lt)
      have hlt2 := hex (r - 1) hkr1_lt (by omega)
      omega
    set u := k.take (r - 1)
    have hu : IsAdmissibleIndex u := hk.take (by omega)
    have hk_eq : k = u ++ [1] := by
      have htake_r : k.take r = k := hlen ▸ List.take_length
      have hr_succ : r = (r - 1) + 1 := by omega
      conv_lhs => rw [← htake_r, hr_succ]
      rw [take_succ_eq_take_append_getElem hkr1_lt, hkr1_eq]
    have hpair_sub : ({r - 1, r} : Finset ℕ) ⊆ Finset.Icc (s₀ + 1) r := fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [Finset.mem_singleton.mp hm']; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hpair_le : MultipleZeta.unsignedZetaStarFrom 2 (k.take (r - 1)) +
        MultipleZeta.unsignedZetaStarFrom 2 (k.take r) ≤
        ∑ m ∈ Finset.Icc (s₀ + 1) r, MultipleZeta.unsignedZetaStarFrom 2 (k.take m) := by
      rw [← Finset.sum_pair (f := fun m ↦ MultipleZeta.unsignedZetaStarFrom 2 (k.take m))
        (by omega : r - 1 ≠ r)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
        fun m _ _ ↦ unsignedZetaStarFrom_two_nonneg (k.take m)
    have htake_r : k.take r = u ++ [1] := by rw [← hlen, List.take_length, hk_eq]
    have happ_eq : k ++ [1] = u ++ [1, 1] := by rw [hk_eq, List.append_assoc]; rfl
    change MultipleZeta.unsignedZetaStarFrom 2 u +
      MultipleZeta.unsignedZetaStarFrom 2 (k.take r) ≤ _ at hpair_le
    rw [htake_r] at hpair_le; rw [happ_eq] at hsum_lt
    linarith [unsignedZetaStarFrom_append_one_one_lt hu]

/-- **Theorem `\label{diri}`** (`lines 146–151, 534–624`): for $\alpha > 1$,
$\alpha \notin \mathcal{Z}^\star$ if and only if infinitely many depths $r$ admit an admissible
tuple $s = (k_1, \dots, k_r) \in \mathcal{S}_r$ satisfying
$|\alpha - \zeta^\star(k_1, \dots, k_r)| < \sum_{n_1 \ge \cdots \ge n_{r+1} \ge 2}
\frac{1}{n_1^{k_1} \cdots n_r^{k_r} n_{r+1}}$. -/
theorem not_mem_multipleZetaStarSet_iff_frequently_lt_tail {α : ℝ} (hα : 1 < α) :
    α ∉ multipleZetaStarSet ↔
      ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
        IsAdmissibleIndex s ∧ s.length = r ∧
          |α - MultipleZeta.multipleZetaStar s| <
            MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]) :=
  ⟨frequently_lt_tail_of_not_mem hα, not_mem_of_frequently_lt_tail⟩

/-- Difference form of **Theorem `\label{diri}`** (`line 154`): for $\alpha > 1$,
$\alpha \notin \mathcal{Z}^\star$ if and only if infinitely many depths $r$ admit an admissible
tuple $s \in \mathcal{S}_r$ with
$|\alpha - \zeta^\star(s)| < \zeta^\star(s ++ [1]) - \zeta^\star(s)$. -/
theorem not_mem_multipleZetaStarSet_iff_frequently_lt_sub {α : ℝ} (hα : 1 < α) :
    α ∉ multipleZetaStarSet ↔
      ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
        IsAdmissibleIndex s ∧ s.length = r ∧
          |α - MultipleZeta.multipleZetaStar s| <
            MultipleZeta.multipleZetaStar (s ++ [1]) - MultipleZeta.multipleZetaStar s := by
  rw [not_mem_multipleZetaStarSet_iff_frequently_lt_tail hα]
  refine Filter.frequently_congr (Eventually.of_forall fun r ↦ ?_)
  refine exists_congr fun s ↦ and_congr_right fun hs ↦ and_congr_right fun _ ↦ ?_
  rw [multipleZetaStar_append_singleton_sub hs le_rfl]

/-- Contrapositive membership criterion for $\mathcal{Z}^\star$ (`lines 144–151`): for
$\alpha > 1$, $\alpha \in \mathcal{Z}^\star$ if and only if for all sufficiently large depths
$r$, every $s \in \mathcal{S}_r$ satisfies
$\sum_{n_1 \ge \cdots \ge n_{r+1} \ge 2} \frac{1}{n_1^{s_1} \cdots n_r^{s_r} n_{r+1}} \le
|\alpha - \zeta^\star(s)|$. -/
theorem mem_multipleZetaStarSet_iff_eventually_le_tail {α : ℝ} (hα : 1 < α) :
    α ∈ multipleZetaStarSet ↔
      ∀ᶠ r : ℕ in atTop, ∀ s : List ℕ,
        IsAdmissibleIndex s → s.length = r →
          MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]) ≤
            |α - MultipleZeta.multipleZetaStar s| := by
  rw [← not_iff_not, not_mem_multipleZetaStarSet_iff_frequently_lt_tail hα,
    Filter.not_eventually]
  refine Filter.frequently_congr (Eventually.of_forall fun r ↦ ?_)
  push Not; rfl

end DirichletCriterion

section IntendedDomainBenchmarks

/-- The constant-$2$ admissible infinite sequence $(2, 2, 2, \dots) \in \mathcal{T}$. -/
@[expose] def constTwoSeq : AdmissibleInfSeq :=
  ⟨fun _ ↦ 2, ⟨le_rfl, fun _ _ ↦ Nat.le_succ 1, fun _ ↦ ⟨1, le_rfl, le_rfl⟩⟩⟩

/-- Explicit definition of `constTwoSeq`. -/
theorem constTwoSeq_def :
    constTwoSeq = ⟨fun _ ↦ 2, ⟨le_rfl, fun _ _ ↦ Nat.le_succ 1, fun _ ↦ ⟨1, le_rfl, le_rfl⟩⟩⟩ :=
  rfl

/-- Every coordinate of `constTwoSeq` equals $2$. -/
@[simp, grind =]
theorem constTwoSeq_apply (r : ℕ) : constTwoSeq.1 r = 2 :=
  rfl

/-- Concrete domain bound $1 < \eta(2, 2, 2, \dots)$. -/
theorem one_lt_zetaStarCorrespondence_constTwoSeq :
    1 < zetaStarCorrespondence constTwoSeq :=
  one_lt_zetaStarCorrespondence constTwoSeq

/-- Concrete non-membership witness $\eta(2, 2, 2, \dots) \notin \mathcal{Z}^\star$. -/
theorem zetaStarCorrespondence_constTwoSeq_not_mem :
    zetaStarCorrespondence constTwoSeq ∉ multipleZetaStarSet :=
  (zetaStarCorrespondence_not_mem_multipleZetaStarSet_iff constTwoSeq).mpr
    (Eventually.frequently (Eventually.of_forall fun _ ↦ le_rfl))

/-- Non-vacuity benchmark for the `→` direction of Theorem `\label{diri}`:
$\eta(2, 2, 2, \dots) > 1$ admits infinitely many Dirichlet-type multiple zeta-star
approximations. -/
theorem frequently_lt_tail_zetaStarCorrespondence_constTwoSeq :
    ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
      IsAdmissibleIndex s ∧ s.length = r ∧
        |zetaStarCorrespondence constTwoSeq - MultipleZeta.multipleZetaStar s| <
          MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]) :=
  (not_mem_multipleZetaStarSet_iff_frequently_lt_tail
    one_lt_zetaStarCorrespondence_constTwoSeq).mp zetaStarCorrespondence_constTwoSeq_not_mem

/-- `[2]` is an admissible finite index tuple. -/
theorem isAdmissibleIndex_singleton_two : IsAdmissibleIndex [2] :=
  ⟨2, [], rfl, le_rfl, fun _ hx ↦ nomatch hx⟩

/-- Concrete domain bound $1 < \zeta^\star(2)$. -/
theorem one_lt_multipleZetaStar_singleton_two :
    1 < MultipleZeta.multipleZetaStar [2] := by
  rw [← zetaStarCorrespondence_seqOfAdmissibleIndex [2] isAdmissibleIndex_singleton_two]
  exact one_lt_zetaStarCorrespondence _

/-- Concrete membership witness $\zeta^\star(2) \in \mathcal{Z}^\star$. -/
theorem multipleZetaStar_singleton_two_mem :
    MultipleZeta.multipleZetaStar [2] ∈ multipleZetaStarSet :=
  mem_multipleZetaStarSet_iff.mpr ⟨[2], isAdmissibleIndex_singleton_two, rfl⟩

/-- Non-vacuity benchmark for the `←` direction of Theorem `\label{diri}`: $\zeta^\star(2)$ does
not admit infinitely many depths satisfying the Dirichlet-type inequality. -/
theorem not_frequently_lt_tail_multipleZetaStar_singleton_two :
    ¬ ∃ᶠ r : ℕ in atTop, ∃ s : List ℕ,
        IsAdmissibleIndex s ∧ s.length = r ∧
          |MultipleZeta.multipleZetaStar [2] - MultipleZeta.multipleZetaStar s| <
            MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]) := by
  intro hfreq
  exact ((not_mem_multipleZetaStarSet_iff_frequently_lt_tail
    one_lt_multipleZetaStar_singleton_two).mpr hfreq) multipleZetaStar_singleton_two_mem

/-- Only finitely many depths $r$ satisfy the Dirichlet-type inequality for
$\alpha = \zeta^\star(2) \in \mathcal{Z}^\star$. -/
theorem finite_depths_lt_tail_multipleZetaStar_singleton_two :
    {r : ℕ | ∃ s : List ℕ,
      IsAdmissibleIndex s ∧ s.length = r ∧
        |MultipleZeta.multipleZetaStar [2] - MultipleZeta.multipleZetaStar s| <
          MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1])}.Finite := by
  have hev := not_frequently.mp not_frequently_lt_tail_multipleZetaStar_singleton_two
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact (Set.finite_Iio N).subset fun r hr ↦ lt_of_not_ge fun hge ↦ hN r hge hr

end IntendedDomainBenchmarks

end Papers.arxiv_2503_23286
