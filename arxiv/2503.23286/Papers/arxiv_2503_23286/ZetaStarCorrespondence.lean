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

public import Papers.arxiv_2503_23286.TailEstimates

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The Zeta-Star Correspondence: Bijection and Order Isomorphism

This module formalizes, under standard Lean axioms, the zeta-star correspondence
$\eta : \mathcal{T} \to (1, +\infty)$, its strict order equivalence
$\mathbf{k} \succ \mathbf{m} \iff \eta(\mathbf{k}) > \eta(\mathbf{m})$ on $\mathcal{T}$, its
canonical bijection onto $(1, +\infty)$, the $1$-indexed coordinate functions $k_r(\alpha)$ for
$\alpha > 1$, and the characterization of $\mathcal{Z}^\star \subseteq (1, +\infty)$ via eventual
stabilization at $1$, from Jiangtao Li, *Diophantine approximation of multiple zeta-star values*
(`Diophantine_approximation_of_multiple_zeta-star_values.tex`,
`arXiv:2503.23286`).

## Main declarations

- `Papers.arxiv_2503_23286.zetaStarCorrespondence`,
  `Papers.arxiv_2503_23286.tendsto_multipleZetaStar_prefixList`,
  `Papers.arxiv_2503_23286.one_lt_zetaStarCorrespondence`: limit definition and convergence of
  the zeta-star correspondence $\eta : \mathcal{T} \to (1, +\infty)$.
- `Papers.arxiv_2503_23286.zetaStarCorrespondence_gt_of_infSeqGt`,
  `Papers.arxiv_2503_23286.infSeqGt_iff_zetaStarCorrespondence_lt`,
  `Papers.arxiv_2503_23286.zetaStarCorrespondence_seqOfAdmissibleIndex`: order equivalence on
  $\mathcal{T}$ and compatibility with finite indices $\mathcal{S}$.
- `Papers.arxiv_2503_23286.exists_admissibleInfSeq_zetaStarCorrespondence_eq`,
  `Papers.arxiv_2503_23286.zetaStarCorrespondenceEquiv`,
  `Papers.arxiv_2503_23286.zetaStarSeq`,
  `Papers.arxiv_2503_23286.zetaStarCoord`,
  `Papers.arxiv_2503_23286.add_one_le_zetaStarCoord_succ_iff`: bijection
  $\eta : \mathcal{T} \simeq (1, +\infty)$, inverse sequence, and $1$-indexed coordinates
  $k_r(\alpha)$.
- `Papers.arxiv_2503_23286.zetaStarCorrespondence_mem_multipleZetaStarSet_iff`,
  `Papers.arxiv_2503_23286.zetaStarCorrespondence_not_mem_multipleZetaStarSet_iff`:
  characterization of $\mathcal{Z}^\star$ inside $(1, +\infty)$.

## Source correspondence

Corresponds to Section 1 (`lines 124–136`), Section 2 (`lines 345–355`), Section 3 (`lines
537–545`), and Section 4 (`lines 1004–1008, 1134–1139`) of
`Diophantine_approximation_of_multiple_zeta-star_values.tex`.

## Formalization Notes

None for the zeta-star correspondence.
-/

public section

namespace Papers.arxiv_2503_23286

open Filter Finset Set
open scoped Topology

section Convergence

/-- Indexing into `prefixList k r` at $i < r$ returns $k(i)$. -/
theorem getElem_prefixList (k : ℕ → ℕ) {r i : ℕ} (hi : i < (prefixList k r).length) :
    (prefixList k r)[i] = k i := by simp only [prefixList_def, List.getElem_ofFn]

private lemma prefixList_congr {k m : ℕ → ℕ} {r : ℕ} (h : ∀ i < r, k i = m i) :
    prefixList k r = prefixList m r :=
  List.ext_getElem (by simp) fun i h1 _ ↦ by
    rw [getElem_prefixList, getElem_prefixList]; exact h i (by simpa using h1)

private lemma isAdmissibleIndex_prefixList_append_decrement {k : ℕ → ℕ}
    (hk : IsAdmissibleInfSeq k) {j : ℕ} (h2 : 2 ≤ k j) (hhead : j = 0 → 3 ≤ k 0) :
    IsAdmissibleIndex (prefixList k j ++ [k j - 1]) := by
  rcases j with _ | j
  · have := hhead rfl
    exact (isAdmissibleIndex_cons_iff _ []).mpr ⟨by omega, fun _ hx ↦ nomatch hx⟩
  · exact (hk.isAdmissibleIndex_prefixList j).append_singleton (by omega)

/-- For $\mathbf{k} \in \mathcal{T}$, $r \mapsto \zeta^\star(k_1, \dots, k_{r+1})$ is strictly
increasing. -/
theorem strictMono_multipleZetaStar_prefixList {k : ℕ → ℕ} (hk : IsAdmissibleInfSeq k) :
    StrictMono (fun r : ℕ ↦ MultipleZeta.multipleZetaStar (prefixList k (r + 1))) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rw [prefixList_succ k (r + 1)]
    exact multipleZetaStar_lt_append_singleton (hk.isAdmissibleIndex_prefixList r) (hk.one_le _)

private lemma multipleZetaStar_prefixList_lt_decrement {k : ℕ → ℕ} (hk : IsAdmissibleInfSeq k)
    {j : ℕ} (h2 : 2 ≤ k j) (hhead : j = 0 → 3 ≤ k 0) (r : ℕ) :
    MultipleZeta.multipleZetaStar (prefixList k (r + 1)) <
      MultipleZeta.multipleZetaStar (prefixList k j ++ [k j - 1]) := by
  have hadm := isAdmissibleIndex_prefixList_append_decrement hk h2 hhead
  suffices hge : ∀ m ≥ j, MultipleZeta.multipleZetaStar (prefixList k (m + 1)) <
      MultipleZeta.multipleZetaStar (prefixList k j ++ [k j - 1]) from
    if hjr : j ≤ r then hge r hjr
    else (strictMono_multipleZetaStar_prefixList hk (by omega : r < j)).trans (hge j le_rfl)
  intro m hjm; refine multipleZetaStar_gt_of_indexGt hadm (hk.isAdmissibleIndex_prefixList m)
    (Or.inr ⟨j, by simp, by simp; omega, fun i hij ↦ ?_, ?_⟩)
  · rw [List.getElem_append_left (by simpa using hij), getElem_prefixList, getElem_prefixList]
  · rw [List.getElem_append_right (by simp), getElem_prefixList]
    simp only [length_prefixList, Nat.sub_self, List.getElem_cons_zero]; omega

/-- For $\mathbf{k} \in \mathcal{T}$, $r \mapsto \zeta^\star(k_1, \dots, k_{r+1})$ is bounded
above. -/
theorem bddAbove_multipleZetaStar_prefixList {k : ℕ → ℕ} (hk : IsAdmissibleInfSeq k) :
    BddAbove (Set.range (fun r : ℕ ↦ MultipleZeta.multipleZetaStar (prefixList k (r + 1)))) := by
  by_cases hk0 : 3 ≤ k 0
  · refine ⟨MultipleZeta.multipleZetaStar (prefixList k 0 ++ [k 0 - 1]), ?_⟩
    rintro _ ⟨r, rfl⟩; exact (multipleZetaStar_prefixList_lt_decrement hk hk.1 (fun _ ↦ hk0) r).le
  · obtain ⟨s, hs1, hs2⟩ := hk.2.2 (by have := hk.1; omega)
    refine ⟨MultipleZeta.multipleZetaStar (prefixList k s ++ [k s - 1]), ?_⟩
    rintro _ ⟨r, rfl⟩; exact (multipleZetaStar_prefixList_lt_decrement hk hs2 (by omega) r).le

/-- The zeta-star correspondence $\eta(\mathbf{k}) = \lim_{r \to +\infty} \zeta^\star(k_1, \dots,
k_r)$. -/
noncomputable def zetaStarCorrespondence (k : AdmissibleInfSeq) : ℝ :=
  limUnder atTop (fun r : ℕ ↦ MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1)))

/-- Explicit limit definition of `zetaStarCorrespondence`. -/
theorem zetaStarCorrespondence_def (k : AdmissibleInfSeq) : zetaStarCorrespondence k =
    limUnder atTop (fun r : ℕ ↦ MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1))) := by rfl

/-- `zetaStarCorrespondence k` equals the supremum over finite prefixes. -/
theorem zetaStarCorrespondence_eq_iSup (k : AdmissibleInfSeq) : zetaStarCorrespondence k =
    ⨆ r : ℕ, MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1)) := by
  rw [zetaStarCorrespondence_def]
  exact (tendsto_atTop_ciSup (strictMono_multipleZetaStar_prefixList k.2).monotone
    (bddAbove_multipleZetaStar_prefixList k.2)).limUnder_eq

/-- Convergence $\zeta^\star(k_1, \dots, k_{r+1}) \to \eta(\mathbf{k})$ as $r \to +\infty$. -/
theorem tendsto_multipleZetaStar_prefixList (k : AdmissibleInfSeq) :
    Tendsto (fun r : ℕ ↦ MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1)))
      atTop (𝓝 (zetaStarCorrespondence k)) := by
  rw [zetaStarCorrespondence_eq_iSup]
  exact tendsto_atTop_ciSup (strictMono_multipleZetaStar_prefixList k.2).monotone
    (bddAbove_multipleZetaStar_prefixList k.2)

/-- Every finite prefix value $\zeta^\star(k_1, \dots, k_{r+1})$ is strictly below
$\eta(\mathbf{k})$. -/
theorem multipleZetaStar_prefixList_lt_zetaStarCorrespondence (k : AdmissibleInfSeq) (r : ℕ) :
    MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1)) < zetaStarCorrespondence k := by
  rw [zetaStarCorrespondence_eq_iSup]
  exact lt_of_lt_of_le (strictMono_multipleZetaStar_prefixList k.2 (Nat.lt_succ_self r))
    (le_ciSup (bddAbove_multipleZetaStar_prefixList k.2) (r + 1))

private lemma summable_inv_add_one_pow {c : ℕ} (hc : 2 ≤ c) :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ c)) := by
  simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using
    ((Real.summable_nat_pow_inv (p := c)).mpr (by omega)).comp_injective (add_left_injective 1)
private lemma one_le_multipleZetaStar_singleton {c : ℕ} (hc : 2 ≤ c) :
    1 ≤ MultipleZeta.multipleZetaStar [c] := by
  rw [MultipleZeta.multipleZetaStar_singleton, (summable_inv_add_one_pow hc).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_pow, div_one, le_add_iff_nonneg_right]
  exact tsum_nonneg fun _ ↦ by positivity

/-- Every value of the zeta-star correspondence satisfies $1 < \eta(\mathbf{k})$. -/
theorem one_lt_zetaStarCorrespondence (k : AdmissibleInfSeq) : 1 < zetaStarCorrespondence k := by
  have h1 : 1 ≤ MultipleZeta.multipleZetaStar (prefixList k.1 1) := by
    simpa using one_le_multipleZetaStar_singleton k.2.1
  exact lt_of_le_of_lt h1 (multipleZetaStar_prefixList_lt_zetaStarCorrespondence k 0)

/-- Bound $\eta(\mathbf{k}) \le \zeta^\star(k_1, \dots, k_j, k_{j+1} - 1)$ for $k_j \ge 2$. -/
theorem zetaStarCorrespondence_le_multipleZetaStar_decrement (k : AdmissibleInfSeq) {j : ℕ}
    (h2 : 2 ≤ k.1 j) (hhead : j = 0 → 3 ≤ k.1 0) :
    zetaStarCorrespondence k ≤ MultipleZeta.multipleZetaStar (prefixList k.1 j ++ [k.1 j - 1]) :=
  le_of_tendsto (tendsto_multipleZetaStar_prefixList k)
    (Eventually.of_forall fun r ↦ (multipleZetaStar_prefixList_lt_decrement k.2 h2 hhead r).le)

end Convergence

section OrderEquivalence

private lemma multipleZetaStar_append_le_append_of_ge {s : List ℕ} (hs : IsAdmissibleIndex s)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    MultipleZeta.multipleZetaStar (s ++ [b]) ≤ MultipleZeta.multipleZetaStar (s ++ [a]) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (multipleZetaStar_gt_of_indexGt (hs.append_singleton ha)
      (hs.append_singleton (by omega)) (Or.inr ⟨s.length, by simp, by simp,
        fun i hij ↦ by rw [List.getElem_append_left hij, List.getElem_append_left hij],
        by simp [hlt]⟩)).le

/-- Strict order monotonicity of $\eta$ on $\mathcal{T}$ (`lines 346–351`):
$\mathbf{k} \succ \mathbf{m} \Rightarrow \eta(\mathbf{m}) < \eta(\mathbf{k})$. -/
theorem zetaStarCorrespondence_gt_of_infSeqGt {k m : AdmissibleInfSeq} (hgt : InfSeqGt k.1 m.1) :
    zetaStarCorrespondence m < zetaStarCorrespondence k := by
  rcases hgt with ⟨j, heq, hlt⟩; have h1kj := k.2.one_le j
  have hdec := zetaStarCorrespondence_le_multipleZetaStar_decrement m (j := j) (by omega)
    (by rintro rfl; have := k.2.1; omega)
  have hmid : MultipleZeta.multipleZetaStar (prefixList m.1 j ++ [m.1 j - 1]) ≤
      MultipleZeta.multipleZetaStar (prefixList k.1 (j + 1)) := by
    rw [prefixList_congr fun i hij ↦ (heq i hij).symm, prefixList_succ]
    rcases j with _ | j
    · simp only [prefixList_zero, List.nil_append]
      rcases eq_or_lt_of_le (by omega : k.1 0 ≤ m.1 0 - 1) with heq0 | hlt0
      · rw [heq0]
      · exact (multipleZetaStar_gt_of_indexGt
          ((isAdmissibleIndex_cons_iff (k.1 0) []).mpr ⟨k.2.1, fun _ hx ↦ nomatch hx⟩)
          ((isAdmissibleIndex_cons_iff (m.1 0 - 1) []).mpr ⟨by omega, fun _ hx ↦ nomatch hx⟩)
          (Or.inr ⟨0, Nat.zero_lt_one, Nat.zero_lt_one,
            fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by simpa using hlt0⟩)).le
    · exact multipleZetaStar_append_le_append_of_ge (k.2.isAdmissibleIndex_prefixList j)
        h1kj (by omega)
  exact lt_of_le_of_lt (hdec.trans hmid)
    (multipleZetaStar_prefixList_lt_zetaStarCorrespondence k j)

/-- Order equivalence on $\mathcal{T}$ (`lines 346–351`):
$\mathbf{k} \succ \mathbf{m} \iff \eta(\mathbf{m}) < \eta(\mathbf{k})$. -/
theorem infSeqGt_iff_zetaStarCorrespondence_lt (k m : AdmissibleInfSeq) :
    InfSeqGt k.1 m.1 ↔ zetaStarCorrespondence m < zetaStarCorrespondence k := by
  refine ⟨zetaStarCorrespondence_gt_of_infSeqGt, fun hlt ↦ ?_⟩
  rcases infSeqGt_trichotomy k.1 m.1 with h | heq | h'
  · exact h
  · exact (lt_irrefl _ (Subtype.ext heq ▸ hlt)).elim
  · exact (lt_asymm hlt (zetaStarCorrespondence_gt_of_infSeqGt h')).elim

/-- The zeta-star correspondence $\eta : \mathcal{T} \to \mathbb{R}$ is injective. -/
theorem zetaStarCorrespondence_injective : Function.Injective zetaStarCorrespondence := by
  intro k m hkm; rcases infSeqGt_trichotomy k.1 m.1 with h | heq | h
  · linarith [zetaStarCorrespondence_gt_of_infSeqGt h]
  · exact Subtype.ext heq
  · linarith [zetaStarCorrespondence_gt_of_infSeqGt h]

/-- Evaluation of $\eta$ on the sequence lift of $s \in \mathcal{S}$ (`lines 352–355`). -/
theorem zetaStarCorrespondence_seqOfAdmissibleIndex (s : List ℕ) (hs : IsAdmissibleIndex s) :
    zetaStarCorrespondence (seqOfAdmissibleIndex s hs) = MultipleZeta.multipleZetaStar s := by
  have hne := hs.ne_nil; set init := s.dropLast; set a := s.getLast hne
  have hs_eq : s = init ++ [a] := (List.dropLast_append_getLast hne).symm
  have hlen_s : s.length = init.length + 1 := by simp [hs_eq]
  have hpref : ∀ r : ℕ, prefixList (seqOfAdmissibleIndex s hs).1 ((r + init.length) + 1) =
      init ++ (a + 1) :: List.replicate r 1 := fun r ↦ by
    induction r with
    | zero =>
      simp only [Nat.zero_add, List.replicate_zero]
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_; rw [getElem_prefixList]
      by_cases hi : i < init.length
      · rw [seqOfAdmissibleIndex_apply_of_succ_lt s hs (by omega), List.getElem_append_left hi]
        simp only [hs_eq, List.getElem_append_left hi]
      · have hi_eq : i = init.length := by simp at h1; omega
        subst i; have hlast := seqOfAdmissibleIndex_apply_last s hs
        have hidx : s.length - 1 = init.length := by omega
        simp only [hidx] at hlast; rw [hlast, List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero, hs_eq,
          List.getElem_append_right (le_rfl : init.length ≤ init.length)]
    | succ r ih =>
      rw [Nat.succ_add, prefixList_succ, ih,
        seqOfAdmissibleIndex_apply_of_ge s hs (by simp [hlen_s])]; simp [List.replicate_succ']
  have hlim1 := ((tendsto_multipleZetaStar_prefixList (seqOfAdmissibleIndex s hs)).comp
    (tendsto_add_atTop_nat init.length)).congr
    fun r ↦ congrArg MultipleZeta.multipleZetaStar (hpref r)
  by_cases hinit : init = []
  · have hsa : s = [a] := by simpa [hinit] using hs_eq
    have ha2 : 2 ≤ a := by rw [hsa, isAdmissibleIndex_cons_iff] at hs; exact hs.1
    simp only [hinit, List.nil_append] at hlim1; conv_rhs => rw [hsa]
    exact tendsto_nhds_unique hlim1 (tendsto_multipleZetaStar_singleton_succ_replicate_one ha2)
  · have htake : init = s.take init.length := by
      conv_rhs => rw [hs_eq, List.take_append_of_le_length le_rfl]; simp
    have ht_adm : IsAdmissibleIndex init := htake ▸ hs.take (List.length_pos_of_ne_nil hinit)
    have hlim2 := tendsto_multipleZetaStar_append_succ_replicate_one ht_adm
      (hs.one_le_mem (List.getLast_mem hne))
    rw [← hs_eq] at hlim2; exact tendsto_nhds_unique hlim1 hlim2

private lemma seqOfAdmissibleIndex_decrement_apply {k : ℕ → ℕ} (hk : IsAdmissibleInfSeq k)
    {j : ℕ} (h2 : 2 ≤ k j) (hhead : j = 0 → 3 ≤ k 0) (i : ℕ) :
    (seqOfAdmissibleIndex (prefixList k j ++ [k j - 1])
      (isAdmissibleIndex_prefixList_append_decrement hk h2 hhead)).1 i =
      if i ≤ j then k i else 1 := by
  set u := prefixList k j ++ [k j - 1]
  have hu := isAdmissibleIndex_prefixList_append_decrement hk h2 hhead
  have hlen_u : u.length = j + 1 := by simp [u]
  split_ifs with hij
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · have hlast := seqOfAdmissibleIndex_apply_last u hu
      simp only [hlen_u, Nat.add_sub_cancel] at hlast; rw [hlast]
      simp only [u, List.getElem_append_right (by simp : (prefixList k i).length ≤ i),
        length_prefixList, Nat.sub_self, List.getElem_cons_zero]; omega
    · rw [seqOfAdmissibleIndex_apply_of_succ_lt u hu (by omega)]
      simp only [u, List.getElem_append_left (by simpa using hlt : i < (prefixList k j).length),
        getElem_prefixList]
  · exact seqOfAdmissibleIndex_apply_of_ge u hu (by omega)

/-- Strict upper bound when a further entry $\ge 2$ occurs beyond $j$ (`line 545`). -/
theorem zetaStarCorrespondence_lt_multipleZetaStar_decrement_of_exists {k : AdmissibleInfSeq}
    {j : ℕ} (h2 : 2 ≤ k.1 j) (hhead : j = 0 → 3 ≤ k.1 0) (hex : ∃ s : ℕ, j < s ∧ 2 ≤ k.1 s) :
    zetaStarCorrespondence k <
      MultipleZeta.multipleZetaStar (prefixList k.1 j ++ [k.1 j - 1]) := by
  classical
  have hu := isAdmissibleIndex_prefixList_append_decrement k.2 h2 hhead
  rw [← zetaStarCorrespondence_seqOfAdmissibleIndex _ hu]
  refine zetaStarCorrespondence_gt_of_infSeqGt ?_
  set s := Nat.find hex; obtain ⟨hjs, h2s⟩ := Nat.find_spec hex; have h2s' : 2 ≤ k.1 s := h2s
  refine ⟨s, fun i his ↦ ?_, ?_⟩
  · rw [seqOfAdmissibleIndex_decrement_apply k.2 h2 hhead i]; split_ifs with hij
    · rfl
    · have hnot2 : ¬ 2 ≤ k.1 i := fun h2i ↦ Nat.find_min hex his ⟨by omega, h2i⟩
      have := k.2.one_le i; omega
  · rw [seqOfAdmissibleIndex_decrement_apply k.2 h2 hhead s]; split_ifs <;> omega

end OrderEquivalence

section Surjectivity

private noncomputable def uzTerm (u : List ℕ) (a : {a : Fin u.length → ℕ // Antitone a}) : ℝ :=
  ∏ i : Fin u.length, 1 / (((a.1 i + 2 : ℕ) : ℝ) ^ u[i.1])
private lemma summable_uzTerm {u : List ℕ} (hu : IsAdmissibleIndex u) : Summable (uzTerm u) :=
  MultipleZeta.summable_unsignedZetaStarFrom (m := 2) (by decide)
    (fun c hc ↦ hu.one_le_mem hc) (fun hne ↦ hu.two_le_head hne)
private lemma summable_uz_ofFn {r : ℕ} {s : List ℕ} (hs : IsAdmissibleIndex s)
    (h : s.length = r) : Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
      ∏ i : Fin r, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 h.symm)))) := by
  subst h; exact summable_uzTerm hs
private lemma uz_eq_ofFn {r : ℕ} {s : List ℕ} (h : s.length = r) :
    MultipleZeta.unsignedZetaStarFrom 2 s = ∑' n : {n : Fin r → ℕ // Antitone n},
      ∏ i : Fin r, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 h.symm))) := by
  subst h; rfl
private lemma one_div_pow_le_half_pow {x : ℝ} (hx : 2 ≤ x) (d q : ℕ) :
    1 / x ^ (d + q) ≤ (1 / 2 : ℝ) ^ d * (1 / x ^ q) := by
  rw [pow_add, ← one_div_mul_one_div, ← one_div_pow]; have : 0 < x := by linarith
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le zero_lt_two hx) d) (by positivity)

/-- Geometric tail bound in the last coordinate for $s \in \mathcal{S}$ and $c \ge 1$. -/
theorem unsignedZetaStarFrom_append_singleton_le {s : List ℕ} (hs : IsAdmissibleIndex s) {c : ℕ}
    (hc : 1 ≤ c) : MultipleZeta.unsignedZetaStarFrom 2 (s ++ [c]) ≤
      (1 / 2 : ℝ) ^ (c - 1) * MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]) := by
  let sc : List ℕ := s ++ [c]; let s1 : List ℕ := s ++ [1]
  have hlen_c : sc.length = s.length + 1 := List.length_append
  have hlen_1 : s1.length = s.length + 1 := List.length_append
  have hsum_c := summable_uz_ofFn (hs.append_singleton hc) hlen_c
  have hsum_1 := (summable_uz_ofFn (hs.append_singleton le_rfl) hlen_1).mul_left
    ((1 / 2 : ℝ) ^ (c - 1))
  change MultipleZeta.unsignedZetaStarFrom 2 sc ≤
    (1 / 2 : ℝ) ^ (c - 1) * MultipleZeta.unsignedZetaStarFrom 2 s1
  rw [uz_eq_ofFn hlen_c, uz_eq_ofFn hlen_1, ← tsum_mul_left]
  refine hsum_c.tsum_le_tsum (fun n ↦ ?_) hsum_1
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hpref : (∏ i : Fin s.length, 1 / (((n.1 i.castSucc + 2 : ℕ) : ℝ) ^
        (sc[i.castSucc.1]'(Nat.lt_of_lt_of_eq i.castSucc.2 hlen_c.symm)))) =
      ∏ i : Fin s.length, 1 / (((n.1 i.castSucc + 2 : ℕ) : ℝ) ^
        (s1[i.castSucc.1]'(Nat.lt_of_lt_of_eq i.castSucc.2 hlen_1.symm))) :=
    Finset.prod_congr rfl fun i _ ↦ by
      simp only [sc, s1, Fin.val_castSucc, List.getElem_append_left i.2]
  rw [hpref, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hlast_c : sc[(Fin.last s.length).1]'(by omega) = c := by simp [sc]
  have hlast_1 : s1[(Fin.last s.length).1]'(by omega) = 1 := by simp [s1]
  rw [hlast_c, hlast_1, ← Nat.sub_add_cancel hc]
  exact one_div_pow_le_half_pow (by exact_mod_cast Nat.le_add_left 2 _) (c - 1) 1

/-- For $s \in \mathcal{S}$, $\lim_{c \to +\infty} \zeta^\star(s, c) = \zeta^\star(s)$. -/
theorem tendsto_multipleZetaStar_append_atTop {s : List ℕ} (hs : IsAdmissibleIndex s) :
    Tendsto (fun c : ℕ ↦ MultipleZeta.multipleZetaStar (s ++ [c]))
      atTop (𝓝 (MultipleZeta.multipleZetaStar s)) := by
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by positivity) (by norm_num)).comp (tendsto_sub_atTop_nat 1)
  have hgeom : Tendsto (fun c : ℕ ↦ MultipleZeta.multipleZetaStar s +
      (1 / 2 : ℝ) ^ (c - 1) * MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]))
      atTop (𝓝 (MultipleZeta.multipleZetaStar s)) := by
    simpa using tendsto_const_nhds.add (h0.mul_const _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with c hc
    exact (multipleZetaStar_lt_append_singleton hs hc).le
  · filter_upwards [eventually_ge_atTop 1] with c hc
    linarith [multipleZetaStar_append_singleton_sub hs hc,
      unsignedZetaStarFrom_append_singleton_le hs hc]

/-- Depth-$1$ limit $\lim_{c \to +\infty} \zeta^\star(c) = 1$. -/
theorem tendsto_multipleZetaStar_singleton_atTop :
    Tendsto (fun c : ℕ ↦ MultipleZeta.multipleZetaStar [c]) atTop (𝓝 1) := by
  have hsum2 : Summable (fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) ^ 2)) := by
    simpa only [Function.comp_def, one_div] using
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).comp_injective (add_left_injective 2)
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by positivity) (by norm_num)).comp (tendsto_sub_atTop_nat 2)
  have hgeom : Tendsto (fun c : ℕ ↦
      (1 : ℝ) + (1 / 2 : ℝ) ^ (c - 2) * ∑' n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (h0.mul_const _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with c hc
    exact one_le_multipleZetaStar_singleton hc
  · filter_upwards [eventually_ge_atTop 2] with c hc
    rw [MultipleZeta.multipleZetaStar_singleton, (summable_inv_add_one_pow hc).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    have hshift : (∑' b : ℕ, 1 / (((b + 1 : ℕ) + 1 : ℝ) ^ c)) =
        ∑' n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) ^ c) := tsum_congr fun _ ↦ by push_cast; ring_nf
    rw [hshift, ← tsum_mul_left]
    have hsc : Summable (fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) ^ c)) :=
      ((summable_inv_add_one_pow hc).comp_injective (add_left_injective 1)).congr
        fun _ ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
    refine add_le_add le_rfl (hsc.tsum_le_tsum (fun n ↦ ?_) (hsum2.mul_left _))
    rw [show c = (c - 2) + 2 by omega]
    exact one_div_pow_le_half_pow (by exact_mod_cast Nat.le_add_left 2 n) (c - 2) 2

private def antitoneAppendSplit (p q : ℕ) (n : {n : Fin (p + q) → ℕ // Antitone n}) :
    {a : Fin p → ℕ // Antitone a} × {b : Fin q → ℕ // Antitone b} :=
  (⟨fun i ↦ n.1 (Fin.castAdd q i), fun _ _ hij ↦ n.2 (Fin.le_iff_val_le_val.mpr hij)⟩,
    ⟨fun j ↦ n.1 (Fin.natAdd p j),
      fun _ _ hij ↦ n.2 (Fin.le_iff_val_le_val.mpr (Nat.add_le_add_left hij p))⟩)

/-- Submultiplicativity of `MultipleZeta.unsignedZetaStarFrom 2` under list concatenation
(`lines 598–605`). -/
theorem unsignedZetaStarFrom_append_le {u v : List ℕ} (hu : IsAdmissibleIndex u)
    (hv : IsAdmissibleIndex v) : MultipleZeta.unsignedZetaStarFrom 2 (u ++ v) ≤
      MultipleZeta.unsignedZetaStarFrom 2 u * MultipleZeta.unsignedZetaStarFrom 2 v := by
  have hlen : (u ++ v).length = u.length + v.length := List.length_append
  have hF := summable_uzTerm hu; have hG := summable_uzTerm hv
  have hnn_u : ∀ a, 0 ≤ uzTerm u a := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have hnn_v : ∀ b, 0 ≤ uzTerm v b := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have hinj : Function.Injective (antitoneAppendSplit u.length v.length) := fun _ _ h ↦
    Subtype.ext (funext fun k ↦ Fin.addCases (fun i ↦ congrFun (congrArg (fun x ↦ x.1.1) h) i)
      (fun j ↦ congrFun (congrArg (fun x ↦ x.2.1) h) j) k)
  have hFG : Summable (fun p : {a : Fin u.length → ℕ // Antitone a} ×
      {b : Fin v.length → ℕ // Antitone b} ↦ uzTerm u p.1 * uzTerm v p.2) :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (hnn_u p.1) (hnn_v p.2)).mpr
      ⟨fun a ↦ hG.mul_left (uzTerm u a),
        (hF.mul_right (∑' b, uzTerm v b)).congr fun _ ↦ tsum_mul_left.symm⟩
  have hprod_eq : (∑' p : {a : Fin u.length → ℕ // Antitone a} ×
        {b : Fin v.length → ℕ // Antitone b}, uzTerm u p.1 * uzTerm v p.2) =
      MultipleZeta.unsignedZetaStarFrom 2 u * MultipleZeta.unsignedZetaStarFrom 2 v := by
    rw [hFG.tsum_prod' fun a ↦ hG.mul_left (uzTerm u a)]; dsimp only
    rw [tsum_congr fun _ ↦ tsum_mul_left, tsum_mul_right]; rfl
  have hterm : ∀ n : {n : Fin (u.length + v.length) → ℕ // Antitone n},
      (∏ k : Fin (u.length + v.length),
        1 / (((n.1 k + 2 : ℕ) : ℝ) ^ ((u ++ v)[k.1]'(Nat.lt_of_lt_of_eq k.2 hlen.symm)))) =
      ((fun p ↦ uzTerm u p.1 * uzTerm v p.2) ∘ antitoneAppendSplit u.length v.length) n :=
    fun n ↦ by
      dsimp only [Function.comp_def, uzTerm]; rw [Fin.prod_univ_add]; congr 1
      · exact Finset.prod_congr rfl fun i _ ↦ by
          simp only [antitoneAppendSplit, Fin.val_castAdd, List.getElem_append_left i.2]
      · exact Finset.prod_congr rfl fun j _ ↦ by
          simp only [antitoneAppendSplit, Fin.val_natAdd,
            List.getElem_append_right (Nat.le_add_right u.length j.1), Nat.add_sub_cancel_left]
  rw [uz_eq_ofFn hlen, tsum_congr hterm, ← hprod_eq]
  exact tsum_comp_le_tsum_of_inj hFG (fun p ↦ mul_nonneg (hnn_u p.1) (hnn_v p.2)) hinj

private lemma unsignedZetaStarFrom_two_pair_one_le {a : ℕ} (ha : 2 ≤ a) :
    MultipleZeta.unsignedZetaStarFrom 2 [a, 1] ≤ MultipleZeta.unsignedZetaStarFrom 2 [2, 1] := by
  have hadm_a : IsAdmissibleIndex [a, 1] :=
    (isAdmissibleIndex_cons_iff a [1]).mpr ⟨ha, fun x hx ↦ by simp_all⟩
  have hadm_2 : IsAdmissibleIndex [2, 1] :=
    (isAdmissibleIndex_cons_iff 2 [1]).mpr ⟨le_rfl, fun x hx ↦ by simp_all⟩
  rw [MultipleZeta.unsignedZetaStarFrom_def, MultipleZeta.unsignedZetaStarFrom_def]
  refine (summable_uzTerm hadm_a).tsum_le_tsum (fun n ↦ ?_) (summable_uzTerm hadm_2)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_; fin_cases i
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 (n.1 0 + 1)) ha)
  · exact le_rfl

private lemma unsignedZetaStarFrom_prefixList_append_one_lt_sub (k : AdmissibleInfSeq) (r : ℕ) :
    MultipleZeta.unsignedZetaStarFrom 2 (prefixList k.1 (r + 3) ++ [1]) <
      MultipleZeta.multipleZetaStar (prefixList k.1 (r + 3)) -
        MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1)) := by
  set s := prefixList k.1 (r + 2); have hs0 := k.2.isAdmissibleIndex_prefixList r
  have hs : IsAdmissibleIndex s := k.2.isAdmissibleIndex_prefixList (r + 1)
  have hdiff1 := multipleZetaStar_append_singleton_sub hs0 (k.2.one_le (r + 1))
  have hdiff2 := multipleZetaStar_append_singleton_sub hs (k.2.one_le (r + 2))
  rw [← prefixList_succ k.1 (r + 1)] at hdiff1; rw [← prefixList_succ k.1 (r + 2)] at hdiff2
  have h1 := k.2.one_le (r + 2)
  by_cases ha2 : 2 ≤ k.1 (r + 2)
  · have hrew : prefixList k.1 (r + 3) ++ [1] = s ++ [k.1 (r + 2), 1] := by
      rw [prefixList_succ k.1 (r + 2), List.append_assoc]; rfl
    have hadm_tail : IsAdmissibleIndex [k.1 (r + 2), 1] :=
      (isAdmissibleIndex_cons_iff _ [1]).mpr ⟨ha2, fun x hx ↦ by simp_all⟩
    have hlt1 : MultipleZeta.unsignedZetaStarFrom 2 [2, 1] < 1 :=
      unsignedZetaStarFrom_two_cons_replicate_one_lt_one (p := 2) le_rfl
    have hs_pos : 0 < MultipleZeta.unsignedZetaStarFrom 2 s := by
      linarith [strictMono_multipleZetaStar_prefixList k.2 (Nat.lt_succ_self r)]
    have h2_pos : 0 < MultipleZeta.unsignedZetaStarFrom 2 (prefixList k.1 (r + 3)) := by
      linarith [strictMono_multipleZetaStar_prefixList k.2 (Nat.lt_succ_self (r + 1))]
    rw [hrew]; nlinarith [unsignedZetaStarFrom_append_le hs hadm_tail,
      unsignedZetaStarFrom_two_pair_one_le ha2]
  · have ha_eq : k.1 (r + 2) = 1 := by omega
    have hrew : prefixList k.1 (r + 3) ++ [1] = s ++ [1, 1] := by
      rw [prefixList_succ k.1 (r + 2), ha_eq, List.append_assoc]; rfl
    have hmzv := unsignedZetaStarFrom_append_one_one_lt hs
    have hs1_eq : s ++ [1] = prefixList k.1 (r + 3) := by rw [prefixList_succ k.1 (r + 2), ha_eq]
    rw [hrew]; rw [hs1_eq] at hmzv; linarith

/-- Vanishing of unit-appended tails along prefixes of $\mathbf{k} \in \mathcal{T}$. -/
theorem tendsto_unsignedZetaStarFrom_prefixList_append_one_zero (k : AdmissibleInfSeq) :
    Tendsto (fun r : ℕ ↦ MultipleZeta.unsignedZetaStarFrom 2 (prefixList k.1 (r + 1) ++ [1]))
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  have hdiff : Tendsto (fun r : ℕ ↦ MultipleZeta.multipleZetaStar (prefixList k.1 (r + 3)) -
      MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1))) atTop (𝓝 0) := by
    simpa [sub_self] using
      ((tendsto_multipleZetaStar_prefixList k).comp (tendsto_add_atTop_nat 2)).sub
        (tendsto_multipleZetaStar_prefixList k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff (fun _ ↦ ?_)
    (fun r ↦ (unsignedZetaStarFrom_prefixList_append_one_lt_sub k r).le)
  rw [MultipleZeta.unsignedZetaStarFrom_def]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

private lemma exists_seqOfAdmissibleIndex_of_eventually_one (k : AdmissibleInfSeq) {N : ℕ}
    (hN : ∀ r ≥ N, k.1 r = 1) : ∃ (j : ℕ) (h2 : 2 ≤ k.1 j) (hhead : j = 0 → 3 ≤ k.1 0),
      (∀ i > j, k.1 i = 1) ∧ seqOfAdmissibleIndex (prefixList k.1 j ++ [k.1 j - 1])
        (isAdmissibleIndex_prefixList_append_decrement k.2 h2 hhead) = k := by
  have hN_pos : 0 < N := by by_contra h0; have := hN 0 (by omega); have := k.2.1; omega
  let S := (Finset.range N).filter (fun i ↦ 2 ≤ k.1 i)
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_pos, k.2.1⟩
  let j := S.max' ⟨0, h0_mem⟩
  have h2 : 2 ≤ k.1 j := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0_mem⟩)).2
  have hall : ∀ i > j, k.1 i = 1 := fun i hi ↦ by
    by_cases hiN : i < N
    · by_contra hne1; have := k.2.one_le i
      have := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, by omega⟩)
      omega
    · exact hN i (by omega)
  have hhead : j = 0 → 3 ≤ k.1 0 := fun hj0 ↦ by
    by_contra hlt3; obtain ⟨s, hs1, hs2⟩ := k.2.2.2 (by have := k.2.1; omega)
    have := hall s (by omega); omega
  refine ⟨j, h2, hhead, hall, Subtype.ext (funext fun i ↦ ?_)⟩
  rw [seqOfAdmissibleIndex_decrement_apply k.2 h2 hhead i]
  split_ifs with hij <;> [rfl; exact (hall i (by omega)).symm]

private lemma exists_greedyStep {α : ℝ} (hα : 1 < α) (s : List ℕ)
    (hs : s = [] ∨ (IsAdmissibleIndex s ∧ MultipleZeta.multipleZetaStar s < α)) :
    ∃ c : ℕ, (if s = [] then 2 else 1) ≤ c ∧ MultipleZeta.multipleZetaStar (s ++ [c]) < α := by
  rcases hs with rfl | ⟨hadm, hlt⟩
  · simpa using ((eventually_ge_atTop 2).and
      ((tendsto_order.mp tendsto_multipleZetaStar_singleton_atTop).2 α hα)).exists
  · simpa [hadm.ne_nil] using ((eventually_ge_atTop 1).and
      ((tendsto_order.mp (tendsto_multipleZetaStar_append_atTop hadm)).2 α hlt)).exists
private noncomputable def greedyFind {α : ℝ} (hα : 1 < α) (s : List ℕ)
    (hs : s = [] ∨ (IsAdmissibleIndex s ∧ MultipleZeta.multipleZetaStar s < α)) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_greedyStep hα s hs)
private lemma greedyFind_spec {α : ℝ} (hα : 1 < α) (s : List ℕ)
    (hs : s = [] ∨ (IsAdmissibleIndex s ∧ MultipleZeta.multipleZetaStar s < α)) :
    (if s = [] then 2 else 1) ≤ greedyFind hα s hs ∧
      MultipleZeta.multipleZetaStar (s ++ [greedyFind hα s hs]) < α :=
  @Nat.find_spec _ (Classical.decPred _) (exists_greedyStep hα s hs)
private lemma greedyFind_min {α : ℝ} (hα : 1 < α) (s : List ℕ)
    (hs : s = [] ∨ (IsAdmissibleIndex s ∧ MultipleZeta.multipleZetaStar s < α)) {m : ℕ}
    (hm : m < greedyFind hα s hs) :
    ¬ ((if s = [] then 2 else 1) ≤ m ∧ MultipleZeta.multipleZetaStar (s ++ [m]) < α) :=
  @Nat.find_min _ (Classical.decPred _) (exists_greedyStep hα s hs) m hm
private noncomputable def greedyState (α : ℝ) (hα : 1 < α) : ∀ r : ℕ,
    {s : List ℕ // s.length = r ∧
      (s = [] ∨ (IsAdmissibleIndex s ∧ MultipleZeta.multipleZetaStar s < α))}
  | 0 => ⟨[], rfl, Or.inl rfl⟩
  | r + 1 =>
    let st := greedyState α hα r; let hc := greedyFind_spec hα st.1 st.2.2
    ⟨st.1 ++ [greedyFind hα st.1 st.2.2], by simp [st.2.1], Or.inr ⟨by
      rcases st.2.2 with hnil | ⟨hadm, _⟩
      · have h1 := hc.1; simp only [hnil, ↓reduceIte] at h1
        simpa [hnil] using (isAdmissibleIndex_cons_iff _ []).mpr ⟨h1, fun _ hx ↦ nomatch hx⟩
      · exact hadm.append_singleton (by have := hc.1; split_ifs at this <;> omega), hc.2⟩⟩
private noncomputable def greedySeqFun (α : ℝ) (hα : 1 < α) (r : ℕ) : ℕ :=
  greedyFind hα (greedyState α hα r).1 (greedyState α hα r).2.2
private lemma prefixList_greedySeqFun (α : ℝ) (hα : 1 < α) (r : ℕ) :
    prefixList (greedySeqFun α hα) r = (greedyState α hα r).1 := by
  induction r with | zero => rfl | succ r ih => rw [prefixList_succ, ih]; rfl
private lemma greedySeqFun_min_decrement {α : ℝ} (hα : 1 < α) {j : ℕ}
    (h2 : 2 ≤ greedySeqFun α hα j) (hhead : j = 0 → 3 ≤ greedySeqFun α hα 0) :
    α ≤ MultipleZeta.multipleZetaStar
      (prefixList (greedySeqFun α hα) j ++ [greedySeqFun α hα j - 1]) := by
  rw [prefixList_greedySeqFun α hα j]; dsimp only [greedySeqFun] at h2 ⊢
  by_contra hlt; push Not at hlt
  refine greedyFind_min hα (greedyState α hα j).1 (greedyState α hα j).2.2 (by omega) ⟨?_, hlt⟩
  split_ifs with hemp
  · have hj0 : j = 0 := by have := (greedyState α hα j).2.1; simp [hemp] at this; omega
    subst hj0; have h3 : 3 ≤ greedyFind hα _ _ := hhead rfl; omega
  · omega
private lemma isAdmissibleInfSeq_greedySeqFun {α : ℝ} (hα : 1 < α) :
    IsAdmissibleInfSeq (greedySeqFun α hα) := by
  have h1_all : ∀ r : ℕ, 1 ≤ greedySeqFun α hα r := fun r ↦ by
    have := (greedyFind_spec hα (greedyState α hα r).1 (greedyState α hα r).2.2).1
    dsimp only [greedySeqFun]; split_ifs at this <;> omega
  refine ⟨by simpa [greedySeqFun, greedyState] using
    (greedyFind_spec hα [] (Or.inl rfl)).1, fun i _ ↦ h1_all i, fun hk0 ↦ ?_⟩
  by_contra hall; push Not at hall
  have hrep : ∀ r : ℕ, prefixList (greedySeqFun α hα) (r + 1) = 2 :: List.replicate r 1 := by
    intro r; induction r with
    | zero => simp [hk0]
    | succ r ih =>
      have hr1 : greedySeqFun α hα (r + 1) = 1 := by
        have := h1_all (r + 1); have := hall (r + 1) (Nat.succ_pos r); omega
      rw [prefixList_succ, ih, hr1, List.cons_append, ← List.replicate_succ']
  let p := ⌊α⌋₊ + 1
  have hp_lt : MultipleZeta.multipleZetaStar (2 :: List.replicate (p - 1) 1) < α := by
    rcases (greedyState α hα p).2.2 with hemp | ⟨_, hlt⟩
    · have := (greedyState α hα p).2.1; simp [hemp, p] at this
    · rwa [← prefixList_greedySeqFun α hα p, hrep ⌊α⌋₊] at hlt
  have hfloor : α < (p : ℝ) := by dsimp only [p]; push_cast; exact Nat.lt_floor_add_one α
  linarith [le_multipleZetaStar_two_cons_replicate_one (p := p) (Nat.succ_pos _)]

/-- Surjectivity of $\eta$ onto $(1, +\infty)$ (`lines 130–134`). -/
theorem exists_admissibleInfSeq_zetaStarCorrespondence_eq {α : ℝ} (hα : 1 < α) :
    ∃ k : AdmissibleInfSeq, zetaStarCorrespondence k = α := by
  set k : AdmissibleInfSeq := ⟨greedySeqFun α hα, isAdmissibleInfSeq_greedySeqFun hα⟩
  refine ⟨k, le_antisymm ?_ ?_⟩
  · refine le_of_tendsto (tendsto_multipleZetaStar_prefixList k) (Eventually.of_forall fun r ↦ ?_)
    rcases (greedyState α hα (r + 1)).2.2 with hemp | ⟨_, hlt⟩
    · have := (greedyState α hα (r + 1)).2.1; simp [hemp] at this
    · rw [← prefixList_greedySeqFun α hα (r + 1)] at hlt; exact hlt.le
  · by_cases hfreq : ∃ᶠ r : ℕ in atTop, 2 ≤ k.1 (r + 1)
    · have hupper : Tendsto
          (fun r : ℕ ↦ MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1) ++ [1]))
          atTop (𝓝 (zetaStarCorrespondence k)) := by
        have hrew : (fun r : ℕ ↦ MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1) ++ [1])) =
            fun r : ℕ ↦ MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1)) +
              MultipleZeta.unsignedZetaStarFrom 2 (prefixList k.1 (r + 1) ++ [1]) :=
          funext fun r ↦ by
            have := multipleZetaStar_append_singleton_sub (k.2.isAdmissibleIndex_prefixList r)
              (le_rfl : 1 ≤ 1)
            linarith
        rw [hrew]; simpa using (tendsto_multipleZetaStar_prefixList k).add
          (tendsto_unsignedZetaStarFrom_prefixList_append_one_zero k)
      have hfreq_le : ∃ᶠ r : ℕ in atTop,
          α ≤ MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1) ++ [1]) :=
        hfreq.mono fun r hr ↦ by
          have hr' : 2 ≤ greedySeqFun α hα (r + 1) := hr
          exact (greedySeqFun_min_decrement hα (j := r + 1) hr' (by omega)).trans
            (multipleZetaStar_append_le_append_of_ge (k.2.isAdmissibleIndex_prefixList r)
              le_rfl (by omega))
      by_contra hlt; push Not at hlt
      obtain ⟨_, hr1, hr2⟩ := (hfreq_le.and_eventually ((tendsto_order.mp hupper).2 α hlt)).exists
      linarith
    · rw [Filter.not_frequently, Filter.eventually_atTop] at hfreq; obtain ⟨N, hN⟩ := hfreq
      have hN1 : ∀ r ≥ N + 1, k.1 r = 1 := fun r hr ↦ by
        have hnot2 : ¬ 2 ≤ k.1 ((r - 1) + 1) := hN (r - 1) (by omega)
        have := k.2.one_le r; rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hnot2; omega
      obtain ⟨j, h2, hhead, _, hseq_eq⟩ := exists_seqOfAdmissibleIndex_of_eventually_one k hN1
      rw [← hseq_eq, zetaStarCorrespondence_seqOfAdmissibleIndex]
      exact greedySeqFun_min_decrement hα h2 hhead

/-- Canonical bijection $\eta : \mathcal{T} \simeq (1, +\infty)$ (`lines 129–134`). -/
noncomputable def zetaStarCorrespondenceEquiv : AdmissibleInfSeq ≃ Set.Ioi (1 : ℝ) :=
  Equiv.ofBijective (fun k ↦ ⟨zetaStarCorrespondence k, one_lt_zetaStarCorrespondence k⟩)
    ⟨fun _ _ h ↦ zetaStarCorrespondence_injective (congrArg Subtype.val h),
      fun x ↦ let ⟨k, hk⟩ := exists_admissibleInfSeq_zetaStarCorrespondence_eq x.2
        ⟨k, Subtype.ext hk⟩⟩

/-- Explicit subtype value of `zetaStarCorrespondenceEquiv`. -/
theorem zetaStarCorrespondenceEquiv_apply (k : AdmissibleInfSeq) : zetaStarCorrespondenceEquiv k =
    ⟨zetaStarCorrespondence k, one_lt_zetaStarCorrespondence k⟩ := by rfl

/-- Coercing `zetaStarCorrespondenceEquiv k` to `ℝ` yields `zetaStarCorrespondence k`. -/
@[simp] theorem zetaStarCorrespondenceEquiv_apply_coe (k : AdmissibleInfSeq) :
    (zetaStarCorrespondenceEquiv k : ℝ) = zetaStarCorrespondence k := by rfl

/-- Evaluating `zetaStarCorrespondence` on `zetaStarCorrespondenceEquiv.symm ⟨α, hα⟩` is `α`. -/
@[simp] theorem zetaStarCorrespondence_symm_apply {α : ℝ} (hα : 1 < α) :
    zetaStarCorrespondence (zetaStarCorrespondenceEquiv.symm ⟨α, hα⟩) = α := by
  simpa only [zetaStarCorrespondenceEquiv_apply_coe] using
    congrArg Subtype.val (zetaStarCorrespondenceEquiv.apply_symm_apply ⟨α, hα⟩)

/-- The unique sequence $\mathbf{k} \in \mathcal{T}$ with $\eta(\mathbf{k}) = \alpha$. -/
noncomputable def zetaStarSeq (α : ℝ) (hα : 1 < α) : AdmissibleInfSeq :=
  zetaStarCorrespondenceEquiv.symm ⟨α, hα⟩

/-- Explicit definition of `zetaStarSeq`. -/
theorem zetaStarSeq_def (α : ℝ) (hα : 1 < α) :
    zetaStarSeq α hα = zetaStarCorrespondenceEquiv.symm ⟨α, hα⟩ := by rfl

/-- Applying `zetaStarCorrespondence` to `zetaStarSeq α hα` recovers $\alpha$. -/
@[simp] theorem zetaStarCorrespondence_zetaStarSeq {α : ℝ} (hα : 1 < α) :
    zetaStarCorrespondence (zetaStarSeq α hα) = α := by
  rw [zetaStarSeq_def, zetaStarCorrespondence_symm_apply]

/-- `zetaStarSeq` is left-inverse to `zetaStarCorrespondence`. -/
@[simp] theorem zetaStarSeq_zetaStarCorrespondence (k : AdmissibleInfSeq) :
    zetaStarSeq (zetaStarCorrespondence k) (one_lt_zetaStarCorrespondence k) = k :=
  zetaStarCorrespondence_injective (by simp)

/-- Uniqueness characterization of `zetaStarSeq α hα`. -/
theorem zetaStarSeq_eq_iff {α : ℝ} (hα : 1 < α) (k : AdmissibleInfSeq) :
    zetaStarSeq α hα = k ↔ zetaStarCorrespondence k = α :=
  ⟨fun h ↦ h ▸ zetaStarCorrespondence_zetaStarSeq hα,
    fun h ↦ zetaStarCorrespondence_injective (by simp [h])⟩

/-- The $1$-indexed zeta-star coordinate function $k_r(\alpha)$ (`lines 1004–1008`). -/
noncomputable def zetaStarCoord (α : ℝ) (hα : 1 < α) (r : ℕ) : ℕ :=
  (zetaStarSeq α hα).1 (r - 1)

/-- Explicit definition of `zetaStarCoord`. -/
theorem zetaStarCoord_def (α : ℝ) (hα : 1 < α) (r : ℕ) :
    zetaStarCoord α hα r = (zetaStarSeq α hα).1 (r - 1) := by rfl

/-- At $r + 1$, `zetaStarCoord α hα (r + 1)` evaluates `(zetaStarSeq α hα).1 r`. -/
@[simp] theorem zetaStarCoord_succ (α : ℝ) (hα : 1 < α) (r : ℕ) :
    zetaStarCoord α hα (r + 1) = (zetaStarSeq α hα).1 r := by simp [zetaStarCoord]

/-- At $r = 1$, `zetaStarCoord α hα 1` evaluates $k_1(\alpha) \ge 2$. -/
theorem zetaStarCoord_one (α : ℝ) (hα : 1 < α) :
    zetaStarCoord α hα 1 = (zetaStarSeq α hα).1 0 := by rfl

/-- The leading coordinate satisfies $2 \le k_1(\alpha)$. -/
theorem two_le_zetaStarCoord_one {α : ℝ} (hα : 1 < α) : 2 ≤ zetaStarCoord α hα 1 := by
  rw [zetaStarCoord_one]; exact (zetaStarSeq α hα).2.1

/-- Every coordinate entry of `zetaStarCoord α hα` is at least $1$. -/
theorem one_le_zetaStarCoord {α : ℝ} (hα : 1 < α) (r : ℕ) : 1 ≤ zetaStarCoord α hα r := by
  rw [zetaStarCoord_def]; exact (zetaStarSeq α hα).2.one_le (r - 1)

/-- Collecting $k_1(\alpha), \dots, k_r(\alpha)$ gives `prefixList (zetaStarSeq α hα).1 r`. -/
theorem ofFn_zetaStarCoord_succ (α : ℝ) (hα : 1 < α) (r : ℕ) :
    List.ofFn (fun i : Fin r ↦ zetaStarCoord α hα (i.1 + 1)) =
      prefixList (zetaStarSeq α hα).1 r := by simp [prefixList_def]

/-- Order characterization of $k_{r+1}(\alpha)$ (`lines 1134–1139`): for $r, m \ge 1$,
$m + 1 \le k_{r+1}(\alpha) \iff \alpha \le \zeta^\star(k_1(\alpha), \dots, k_r(\alpha), m)$. -/
theorem add_one_le_zetaStarCoord_succ_iff {α : ℝ} (hα : 1 < α) {r m : ℕ} (hr : 1 ≤ r)
    (hm : 1 ≤ m) : m + 1 ≤ zetaStarCoord α hα (r + 1) ↔
      α ≤ MultipleZeta.multipleZetaStar (prefixList (zetaStarSeq α hα).1 r ++ [m]) := by
  rw [zetaStarCoord_succ]; set k := zetaStarSeq α hα
  have hα_eq : zetaStarCorrespondence k = α := zetaStarCorrespondence_zetaStarSeq hα
  have hs : IsAdmissibleIndex (prefixList k.1 r) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
    exact k.2.isAdmissibleIndex_prefixList r'
  refine ⟨fun hge ↦ ?_, fun hle ↦ ?_⟩
  · have hdec := zetaStarCorrespondence_le_multipleZetaStar_decrement k (j := r)
      (by omega) (by omega)
    rw [hα_eq] at hdec
    exact hdec.trans (multipleZetaStar_append_le_append_of_ge hs hm (by omega))
  · by_contra hlt
    have hle' : MultipleZeta.multipleZetaStar (prefixList k.1 r ++ [m]) ≤
        MultipleZeta.multipleZetaStar (prefixList k.1 (r + 1)) := by
      rw [prefixList_succ]
      exact multipleZetaStar_append_le_append_of_ge hs (k.2.one_le r) (by omega)
    linarith [multipleZetaStar_prefixList_lt_zetaStarCorrespondence k r]

end Surjectivity

section MultipleZetaStarCharacterization

/-- Characterization of $\mathcal{Z}^\star$ under $\eta$ (`lines 537–543`):
$\eta(\mathbf{k}) \in \mathcal{Z}^\star \iff \exists N,\, \forall r \ge N,\, k_r = 1$. -/
theorem zetaStarCorrespondence_mem_multipleZetaStarSet_iff (k : AdmissibleInfSeq) :
    zetaStarCorrespondence k ∈ multipleZetaStarSet ↔ ∃ N : ℕ, ∀ r ≥ N, k.1 r = 1 := by
  rw [mem_multipleZetaStarSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, hval⟩; rw [← zetaStarCorrespondence_seqOfAdmissibleIndex s hs] at hval
    have heq := zetaStarCorrespondence_injective hval
    exact ⟨s.length, fun r hr ↦ heq ▸ seqOfAdmissibleIndex_apply_of_ge s hs hr⟩
  · rintro ⟨N, hN⟩
    obtain ⟨j, h2, hhead, _, hseq_eq⟩ := exists_seqOfAdmissibleIndex_of_eventually_one k hN
    have hu := isAdmissibleIndex_prefixList_append_decrement k.2 h2 hhead
    exact ⟨_, hu, by rw [← zetaStarCorrespondence_seqOfAdmissibleIndex _ hu, hseq_eq]⟩

/-- Complement characterization (`lines 537–543`): $\eta(\mathbf{k}) \notin \mathcal{Z}^\star \iff
\exists^\infty r,\, 2 \le k_r$. -/
theorem zetaStarCorrespondence_not_mem_multipleZetaStarSet_iff (k : AdmissibleInfSeq) :
    zetaStarCorrespondence k ∉ multipleZetaStarSet ↔ ∃ᶠ r : ℕ in atTop, 2 ≤ k.1 r := by
  rw [zetaStarCorrespondence_mem_multipleZetaStarSet_iff, ← Filter.eventually_atTop,
    Filter.not_eventually]
  refine Filter.frequently_congr (Eventually.of_forall fun r ↦ ?_)
  have := k.2.one_le r; omega

end MultipleZetaStarCharacterization

end Papers.arxiv_2503_23286
