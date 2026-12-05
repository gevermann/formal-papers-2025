module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuefan Cao, Xiaoyu Li, Yingyu Liang,
   Zhizhou Sha, Zhenmei Shi, Zhao Song, Jiahao Zhang, "Dissecting Submission Limit in
   Desk-Rejections: A Mathematical Analysis of Fairness in AI Conference Policies",
   arXiv:2502.00690v1, https://arxiv.org/abs/2502.00690v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00690.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Desk-Rejection Dilemma (Section 4 and Appendix A)

This module formalizes Theorem 4.3 (`thm:main_res_general`, `main.tex:440-451`) and all supporting
positive and negative lemmas in Appendix A (`main.tex:743-969`) from `arXiv:2502.00690`.

## Main definitions

- `idealDeskRejectOne`, `idealDeskRejectTwo`, `idealDeskRejectLeTwo`: explicit computable
  algorithms achieving ideal desk-rejection whenever `n ≤ 2`.
- `triangleInstance`: the `n = 3, m = 3, x = 1` pairwise-coauthored counterexample instance
  (Lemma A.6, `lem:n_eq_3_negative`, `main.tex:874-927`).
- `completeMinusOneInstance`: the `n ≥ 3, m = n, x = n - 2` family of counterexample instances
  where paper `p_j` is authored by `A \ {a_j}` (Lemma A.7, `lem:n_geq_3_negative`,
  `main.tex:931-968`).

## Main results

- `lemma_n_eq_1_positive_general`: Lemma A.3 (`lem:n_eq_1_positive_general`, `main.tex:782-801`).
- `lemma_n_eq_2_positive`: Lemma A.4 (`lem:n_eq_2_positive`, `main.tex:805-835`).
- `lemma_n_eq_2_positive_general`: Lemma A.5 (`lem:n_eq_2_positive_general`, `main.tex:839-869`).
- `lemma_n_eq_3_negative`: Lemma A.6 (`lem:n_eq_3_negative`, `main.tex:874-927`).
- `lemma_n_geq_3_negative`: Lemma A.7 (`lem:n_geq_3_negative`, `main.tex:931-968`).
- `thm_main_res_general_part1`, `thm_main_res_general_part2`, `thm_main_res_general`:
  Theorem 4.3 (`thm:main_res_general`, `main.tex:440-451`).
-/

public section

namespace Papers.arxiv_2502_00690

/-! ### Constructive subset selection helper -/

/-- Computably select the first `k` elements of a finset `s ⊆ Fin m` in index order. -/
def takeFinset {m : ℕ} (s : Finset (Fin m)) (k : ℕ) : Finset (Fin m) :=
  (((List.finRange m).filter (· ∈ s)).take k).toFinset

private theorem filter_finRange_nodup {m : ℕ} (s : Finset (Fin m)) :
    ((List.finRange m).filter (· ∈ s)).Nodup :=
  (List.nodup_finRange m).filter _

private theorem filter_finRange_toFinset {m : ℕ} (s : Finset (Fin m)) :
    ((List.finRange m).filter (· ∈ s)).toFinset = s := by
  ext j
  simp

private theorem filter_finRange_length {m : ℕ} (s : Finset (Fin m)) :
    ((List.finRange m).filter (· ∈ s)).length = s.card := by
  rw [← List.toFinset_card_of_nodup (filter_finRange_nodup s), filter_finRange_toFinset]

/-- `takeFinset s k` is always a subset of `s`. -/
theorem takeFinset_subset {m : ℕ} (s : Finset (Fin m)) (k : ℕ) :
    takeFinset s k ⊆ s := by
  intro j hj
  rw [takeFinset, List.mem_toFinset] at hj
  have hmem := List.mem_of_mem_take hj
  exact of_decide_eq_true (List.mem_filter.1 hmem).2

/-- When `k ≤ s.card`, `takeFinset s k` has cardinality exactly `k`. -/
theorem card_takeFinset {m : ℕ} (s : Finset (Fin m)) {k : ℕ} (hk : k ≤ s.card) :
    (takeFinset s k).card = k := by
  rw [takeFinset, List.toFinset_card_of_nodup ((filter_finRange_nodup s).take), List.length_take,
    filter_finRange_length, min_eq_left hk]

/-! ### Appendix A.2: Positive Results (`n ≤ 2`) -/

/-- For `n = 1`, the sole author has no coauthors and can never be vulnerable
(Lemma A.3 proof, Case 2, `main.tex:796`). -/
theorem not_isVulnerable_of_n_eq_1 {m : ℕ} (inst : SubmissionLimitInstance 1 m) (i : Fin 1) :
    ¬inst.IsVulnerable i := by
  rw [inst.isVulnerable_iff]
  rintro ⟨_, k, hk, _⟩
  rw [inst.mem_coauthors_iff] at hk
  exact hk.1 (Subsingleton.elim k i)

/-- Explicit computable algorithm achieving ideal desk-rejection for `n = 1`
(Lemma A.3, `lem:n_eq_1_positive_general`, `main.tex:782-801`). -/
def idealDeskRejectOne {m : ℕ} (inst : SubmissionLimitInstance 1 m) : Finset (Fin m) :=
  takeFinset (inst.papers 0) (min inst.limit (inst.papers 0).card)

/-- `idealDeskRejectOne` always achieves an ideal desk-rejection. -/
theorem isIdealDeskRejection_idealDeskRejectOne {m : ℕ} (inst : SubmissionLimitInstance 1 m) :
    inst.IsIdealDeskRejection (idealDeskRejectOne inst) := by
  rw [inst.isIdealDeskRejection_iff]
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hsub : idealDeskRejectOne inst ⊆ inst.papers 0 := takeFinset_subset _ _
  have heq : inst.remainingPapers (idealDeskRejectOne inst) 0 = idealDeskRejectOne inst := by
    rw [SubmissionLimitInstance.remainingPapers_eq_inter, Finset.inter_eq_left.2 hsub]
  rw [heq, idealDeskRejectOne, card_takeFinset _ (min_le_right _ _)]

/-- Lemma A.3 (`lem:n_eq_1_positive_general`, `main.tex:782-801`): for `n = 1` and any
`x ∈ ℕ₊`, there exists an ideal desk-rejection (witnessed constructively by
`idealDeskRejectOne`). -/
theorem lemma_n_eq_1_positive_general {m : ℕ} (inst : SubmissionLimitInstance 1 m) :
    inst.HasIdealDeskRejection :=
  (inst.hasIdealDeskRejection_iff).2
    ⟨idealDeskRejectOne inst, isIdealDeskRejection_idealDeskRejectOne inst⟩

/-- For `n = 2`, it is impossible for one author to be vulnerable and the other safe
(Lemma A.5 proof, `main.tex:850`). -/
theorem not_vulnerable_and_safe_of_n_eq_2 {m : ℕ} (inst : SubmissionLimitInstance 2 m)
    {i j : Fin 2} (hij : i ≠ j) :
    ¬(inst.IsVulnerable i ∧ inst.IsSafe j) := by
  rw [inst.isVulnerable_iff, inst.isSafe_iff]
  rintro ⟨⟨_, k, hk, hnc⟩, ⟨hle, _⟩⟩
  rw [inst.mem_coauthors_iff] at hk
  rw [inst.isNonCompliant_iff] at hnc
  have hkj : k = j := by omega
  subst hkj
  exact Nat.not_lt_of_ge hle hnc

/-- Explicit computable algorithm achieving ideal desk-rejection for `n = 2`
(Lemmas A.4 and A.5, `main.tex:805-869`). Let `shared = P_0 ∩ P_1`, `solo_0 = P_0 \ P_1`, and
`solo_1 = P_1 \ P_0`. If `|shared| ≤ x`, retain all shared papers together with
`min x |P_i| - |shared|` solo papers for each author `i`; if `|shared| > x`, retain `x` shared
papers and reject all solo papers. -/
def idealDeskRejectTwo {m : ℕ} (inst : SubmissionLimitInstance 2 m) : Finset (Fin m) :=
  let p0 := inst.papers 0
  let p1 := inst.papers 1
  let shared := p0 ∩ p1
  let solo0 := p0 \ p1
  let solo1 := p1 \ p0
  if shared.card ≤ inst.limit then
    shared ∪ takeFinset solo0 (min inst.limit p0.card - shared.card) ∪
      takeFinset solo1 (min inst.limit p1.card - shared.card)
  else
    takeFinset shared inst.limit

/-- `idealDeskRejectTwo` always achieves an ideal desk-rejection for any `n = 2` instance. -/
theorem isIdealDeskRejection_idealDeskRejectTwo {m : ℕ} (inst : SubmissionLimitInstance 2 m) :
    inst.IsIdealDeskRejection (idealDeskRejectTwo inst) := by
  rw [inst.isIdealDeskRejection_iff]
  let p0 := inst.papers 0
  let p1 := inst.papers 1
  let shared := p0 ∩ p1
  let solo0 := p0 \ p1
  let solo1 := p1 \ p0
  have hcard0 : solo0.card + shared.card = p0.card := by
    simp [solo0, shared]
  have hcard1 : solo1.card + shared.card = p1.card := by
    have h := Finset.card_sdiff_add_card_inter p1 p0
    simpa [solo1, shared, Finset.inter_comm] using h
  have hle0 : shared.card ≤ p0.card := Finset.card_le_card Finset.inter_subset_left
  have hle1 : shared.card ≤ p1.card := Finset.card_le_card Finset.inter_subset_right
  unfold idealDeskRejectTwo
  dsimp only
  split_ifs with hc
  · have hc' : shared.card ≤ inst.limit := hc
    let t0 := takeFinset solo0 (min inst.limit p0.card - shared.card)
    let t1 := takeFinset solo1 (min inst.limit p1.card - shared.card)
    have ht0_sub : t0 ⊆ solo0 := takeFinset_subset _ _
    have ht1_sub : t1 ⊆ solo1 := takeFinset_subset _ _
    have ht0_card : t0.card = min inst.limit p0.card - shared.card :=
      card_takeFinset solo0 (by omega)
    have ht1_card : t1.card = min inst.limit p1.card - shared.card :=
      card_takeFinset solo1 (by omega)
    intro i
    fin_cases i
    · have hrem : inst.remainingPapers (shared ∪ t0 ∪ t1) 0 = shared ∪ t0 := by
        ext j
        simp only [SubmissionLimitInstance.mem_remainingPapers_iff, Finset.mem_union]
        constructor
        · rintro ⟨(hj | hj) | hj, hjp0⟩
          · exact Or.inl hj
          · exact Or.inr hj
          · exfalso
            exact (Finset.mem_sdiff.1 (ht1_sub hj)).2 hjp0
        · rintro (hj | hj)
          · exact ⟨Or.inl (Or.inl hj), (Finset.mem_inter.1 hj).1⟩
          · exact ⟨Or.inl (Or.inr hj), (Finset.mem_sdiff.1 (ht0_sub hj)).1⟩
      have hdisj : Disjoint shared t0 := by
        rw [Finset.disjoint_left]
        intro j hjs hjt
        exact (Finset.mem_sdiff.1 (ht0_sub hjt)).2 (Finset.mem_inter.1 hjs).2
      change (inst.remainingPapers (shared ∪ t0 ∪ t1) 0).card = min inst.limit p0.card
      rw [hrem, Finset.card_union_of_disjoint hdisj, ht0_card]
      omega
    · have hrem : inst.remainingPapers (shared ∪ t0 ∪ t1) 1 = shared ∪ t1 := by
        ext j
        simp only [SubmissionLimitInstance.mem_remainingPapers_iff, Finset.mem_union]
        constructor
        · rintro ⟨(hj | hj) | hj, hjp1⟩
          · exact Or.inl hj
          · exfalso
            exact (Finset.mem_sdiff.1 (ht0_sub hj)).2 hjp1
          · exact Or.inr hj
        · rintro (hj | hj)
          · exact ⟨Or.inl (Or.inl hj), (Finset.mem_inter.1 hj).2⟩
          · exact ⟨Or.inr hj, (Finset.mem_sdiff.1 (ht1_sub hj)).1⟩
      have hdisj : Disjoint shared t1 := by
        rw [Finset.disjoint_left]
        intro j hjs hjt
        exact (Finset.mem_sdiff.1 (ht1_sub hjt)).2 (Finset.mem_inter.1 hjs).1
      change (inst.remainingPapers (shared ∪ t0 ∪ t1) 1).card = min inst.limit p1.card
      rw [hrem, Finset.card_union_of_disjoint hdisj, ht1_card]
      omega
  · push Not at hc
    have hc' : inst.limit < shared.card := hc
    let t := takeFinset shared inst.limit
    have ht_sub : t ⊆ shared := takeFinset_subset _ _
    have ht_card : t.card = inst.limit := card_takeFinset shared hc'.le
    intro i
    fin_cases i
    · have hsub0 : t ⊆ p0 := ht_sub.trans Finset.inter_subset_left
      have hrem : inst.remainingPapers t 0 = t := by
        rw [SubmissionLimitInstance.remainingPapers_eq_inter, Finset.inter_eq_left.2 hsub0]
      change (inst.remainingPapers t 0).card = min inst.limit p0.card
      rw [hrem, ht_card, min_eq_left (by omega)]
    · have hsub1 : t ⊆ p1 := ht_sub.trans Finset.inter_subset_right
      have hrem : inst.remainingPapers t 1 = t := by
        rw [SubmissionLimitInstance.remainingPapers_eq_inter, Finset.inter_eq_left.2 hsub1]
      change (inst.remainingPapers t 1).card = min inst.limit p1.card
      rw [hrem, ht_card, min_eq_left (by omega)]

/-- Lemma A.4 (`lem:n_eq_2_positive`, `main.tex:805-835`): for `n = 2` and any `x ∈ ℕ₊`, when
both authors are non-compliant, an ideal desk-rejection exists (with both authors retaining `x`
papers). -/
theorem lemma_n_eq_2_positive {m : ℕ} (inst : SubmissionLimitInstance 2 m)
    (hnc : ∀ i : Fin 2, inst.IsNonCompliant i) :
    ∃ S : Finset (Fin m), inst.IsIdealDeskRejection S ∧
      ∀ i : Fin 2, (inst.remainingPapers S i).card = inst.limit := by
  refine ⟨idealDeskRejectTwo inst, isIdealDeskRejection_idealDeskRejectTwo inst, fun i ↦ ?_⟩
  have hideal :=
    (inst.isIdealDeskRejection_iff _).1 (isIdealDeskRejection_idealDeskRejectTwo inst) i
  have hlt := (inst.isNonCompliant_iff i).1 (hnc i)
  rw [hideal, min_eq_left hlt.le]

/-- Lemma A.5 (`lem:n_eq_2_positive_general`, `main.tex:839-869`): for `n = 2` and any `x ∈ ℕ₊`,
every submission limit instance admits an ideal desk-rejection. -/
theorem lemma_n_eq_2_positive_general {m : ℕ} (inst : SubmissionLimitInstance 2 m) :
    inst.HasIdealDeskRejection :=
  (inst.hasIdealDeskRejection_iff).2
    ⟨idealDeskRejectTwo inst, isIdealDeskRejection_idealDeskRejectTwo inst⟩

/-- Unified computable ideal desk-rejection algorithm for every `n ≤ 2`. -/
def idealDeskRejectLeTwo {n m : ℕ} (hn : n ≤ 2) (inst : SubmissionLimitInstance n m) :
    Finset (Fin m) :=
  match n, inst with
  | 0, _ => Finset.univ
  | 1, inst => idealDeskRejectOne inst
  | 2, inst => idealDeskRejectTwo inst
  | n + 3, _ => absurd hn (by omega)

/-- `idealDeskRejectLeTwo` achieves ideal desk-rejection for every instance with `n ≤ 2`. -/
theorem isIdealDeskRejection_idealDeskRejectLeTwo {n m : ℕ} (hn : n ≤ 2)
    (inst : SubmissionLimitInstance n m) :
    inst.IsIdealDeskRejection (idealDeskRejectLeTwo hn inst) := by
  match n, inst with
  | 0, inst =>
    rw [inst.isIdealDeskRejection_iff]
    intro i
    exact Fin.elim0 i
  | 1, inst => exact isIdealDeskRejection_idealDeskRejectOne inst
  | 2, inst => exact isIdealDeskRejection_idealDeskRejectTwo inst
  | n + 3, _ => exact absurd hn (by omega)

/-! ### Appendix A.3: Negative Results (`n ≥ 3`) -/

/-- The `n = 3, m = 3, x = 1` triangle instance (Lemma A.6, `lem:n_eq_3_negative`,
`main.tex:874-927`): `p_0 = {a_0, a_1}`, `p_1 = {a_0, a_2}`, `p_2 = {a_1, a_2}`, equivalently
`P_0 = {p_0, p_1}`, `P_1 = {p_0, p_2}`, `P_2 = {p_1, p_2}`. -/
def triangleInstance : SubmissionLimitInstance 3 3 where
  papers i :=
    match i with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {0, 2}
    | ⟨2, _⟩ => {1, 2}
  limit := 1
  limit_pos := Nat.one_pos

/-- The submission limit of `triangleInstance` is `1`. -/
@[simp]
theorem triangleInstance_limit : triangleInstance.limit = 1 := by rfl

/-- Papers of author `0` in `triangleInstance`. -/
@[simp]
theorem triangleInstance_papers_0 : triangleInstance.papers 0 = {0, 1} := by rfl

/-- Papers of author `1` in `triangleInstance`. -/
@[simp]
theorem triangleInstance_papers_1 : triangleInstance.papers 1 = {0, 2} := by rfl

/-- Papers of author `2` in `triangleInstance`. -/
@[simp]
theorem triangleInstance_papers_2 : triangleInstance.papers 2 = {1, 2} := by rfl

/-- Each author in `triangleInstance` submits exactly 2 papers and is non-compliant (`2 > 1`). -/
theorem triangleInstance_card_papers (i : Fin 3) :
    (triangleInstance.papers i).card = 2 := by
  fin_cases i <;> decide

/-- Each author in `triangleInstance` has a nonempty paper set. -/
theorem triangleInstance_papers_nonempty (i : Fin 3) :
    (triangleInstance.papers i).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc := triangleInstance_card_papers i
  rw [h, Finset.card_empty] at hc
  omega

/-- Each paper in `triangleInstance` has exactly 2 coauthors. -/
theorem triangleInstance_card_paperAuthors (j : Fin 3) :
    (triangleInstance.paperAuthors j).card = 2 := by
  rw [triangleInstance.card_paperAuthors_eq]
  fin_cases j <;> decide

/-- Each paper in `triangleInstance` has at least one author. -/
theorem triangleInstance_paperAuthors_nonempty (j : Fin 3) :
    (triangleInstance.paperAuthors j).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc := triangleInstance_card_paperAuthors j
  rw [h, Finset.card_empty] at hc
  omega

/-- All authors in `triangleInstance` are non-compliant. -/
theorem triangleInstance_all_nonCompliant (i : Fin 3) :
    triangleInstance.IsNonCompliant i := by
  rw [triangleInstance.isNonCompliant_iff, triangleInstance_card_papers]
  decide

/-- Lemma A.6 (`lem:n_eq_3_negative`, `main.tex:874-927`): for `n = 3` and `x = 1`,
`triangleInstance` admits no ideal desk-rejection. -/
theorem lemma_n_eq_3_negative : ¬triangleInstance.HasIdealDeskRejection := by
  rw [triangleInstance.hasIdealDeskRejection_iff]
  rintro ⟨S, hS⟩
  rw [triangleInstance.isIdealDeskRejection_iff] at hS
  have hsum_left : ∑ i : Fin 3, (triangleInstance.remainingPapers S i).card = 3 := by
    calc
      ∑ i : Fin 3, (triangleInstance.remainingPapers S i).card
          = ∑ _i : Fin 3, 1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hS i, triangleInstance_card_papers]
            rfl
      _ = 3 := by simp
  have hsum_right : ∑ i : Fin 3, (triangleInstance.remainingPapers S i).card = 2 * S.card := by
    rw [triangleInstance.sum_card_remainingPapers]
    calc
      ∑ j ∈ S, (triangleInstance.paperAuthors j).card
          = ∑ _j ∈ S, 2 := Finset.sum_congr rfl fun j _ ↦ triangleInstance_card_paperAuthors j
      _ = 2 * S.card := by simp [mul_comm]
  omega

/-- The `n ≥ 3, m = n, x = n - 2` counterexample family (Lemma A.7, `lem:n_geq_3_negative`,
`main.tex:931-968`): paper `p_j` is coauthored by all `n - 1` authors except `a_j`, so
`P_i = Finset.univ.erase i`. -/
def completeMinusOneInstance (n : ℕ) (hn : 3 ≤ n) : SubmissionLimitInstance n n where
  papers i := Finset.univ.erase i
  limit := n - 2
  limit_pos := by omega

/-- The submission limit of `completeMinusOneInstance n hn` is `n - 2`. -/
@[simp]
theorem completeMinusOneInstance_limit {n : ℕ} (hn : 3 ≤ n) :
    (completeMinusOneInstance n hn).limit = n - 2 := by rfl

/-- Paper set of author `i` in `completeMinusOneInstance n hn`. -/
@[simp]
theorem completeMinusOneInstance_papers {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (completeMinusOneInstance n hn).papers i = Finset.univ.erase i := by rfl

/-- Each author in `completeMinusOneInstance n hn` submits `n - 1` papers. -/
theorem completeMinusOneInstance_card_papers {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((completeMinusOneInstance n hn).papers i).card = n - 1 := by
  simp [completeMinusOneInstance]

/-- Each author in `completeMinusOneInstance n hn` has a nonempty paper set. -/
theorem completeMinusOneInstance_papers_nonempty {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((completeMinusOneInstance n hn).papers i).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc := completeMinusOneInstance_card_papers hn i
  rw [h, Finset.card_empty] at hc
  omega

/-- Each paper in `completeMinusOneInstance n hn` has `n - 1` authors. -/
theorem completeMinusOneInstance_card_paperAuthors {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ((completeMinusOneInstance n hn).paperAuthors j).card = n - 1 := by
  have heq : (completeMinusOneInstance n hn).paperAuthors j = Finset.univ.erase j := by
    ext i
    simp [SubmissionLimitInstance.mem_paperAuthors_iff, completeMinusOneInstance, ne_comm]
  rw [heq]
  simp

/-- All authors in `completeMinusOneInstance n hn` are non-compliant (`n - 1 > n - 2`). -/
theorem completeMinusOneInstance_all_nonCompliant {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (completeMinusOneInstance n hn).IsNonCompliant i := by
  rw [(completeMinusOneInstance n hn).isNonCompliant_iff,
    completeMinusOneInstance_card_papers hn i]
  dsimp [completeMinusOneInstance]
  omega

/-- Lemma A.7 (`lem:n_geq_3_negative`, `main.tex:931-968`): for every `n ≥ 3` and `x = n - 2`,
`completeMinusOneInstance n hn` admits no ideal desk-rejection. -/
theorem lemma_n_geq_3_negative {n : ℕ} (hn : 3 ≤ n) :
    ¬(completeMinusOneInstance n hn).HasIdealDeskRejection := by
  rw [(completeMinusOneInstance n hn).hasIdealDeskRejection_iff]
  rintro ⟨S, hS⟩
  rw [(completeMinusOneInstance n hn).isIdealDeskRejection_iff] at hS
  have hsum_left :
      ∑ i : Fin n, ((completeMinusOneInstance n hn).remainingPapers S i).card = n * (n - 2) := by
    calc
      ∑ i : Fin n, ((completeMinusOneInstance n hn).remainingPapers S i).card
          = ∑ _i : Fin n, (n - 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hS i, completeMinusOneInstance_card_papers hn i]
            dsimp [completeMinusOneInstance]
            omega
      _ = n * (n - 2) := by simp
  have hsum_right :
      ∑ i : Fin n, ((completeMinusOneInstance n hn).remainingPapers S i).card =
        (n - 1) * S.card := by
    rw [(completeMinusOneInstance n hn).sum_card_remainingPapers]
    calc
      ∑ j ∈ S, ((completeMinusOneInstance n hn).paperAuthors j).card
          = ∑ _j ∈ S, (n - 1) :=
            Finset.sum_congr rfl fun j _ ↦ completeMinusOneInstance_card_paperAuthors hn j
      _ = (n - 1) * S.card := by simp [mul_comm]
  have heq : (n - 1) * S.card = n * (n - 2) := hsum_right.symm.trans hsum_left
  have hcard_le : S.card ≤ n - 2 ∨ n - 1 ≤ S.card := by omega
  rcases hcard_le with hle | hge
  · have h1 : (n - 1) * S.card ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_left (n - 1) hle
    have h2 : (n - 1) * (n - 2) < n * (n - 2) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  · have h1 : (n - 1) * (n - 1) ≤ (n - 1) * S.card := Nat.mul_le_mul_left (n - 1) hge
    have h2 : n * (n - 2) < (n - 1) * (n - 1) := by
      set k := n - 2
      have hnk : n = k + 2 := by omega
      have hn1k : n - 1 = k + 1 := by omega
      rw [hn1k, hnk]
      nlinarith
    omega

/-! ### Section 4.2: Theorem 4.3 (Hardness of Ideal Desk-Rejection) -/

/-- Theorem 4.3, Part 1 (`thm:main_res_general`, `main.tex:440-447`): for `n ≤ 2`, there exists a
computable algorithm (`idealDeskRejectLeTwo`) achieving ideal desk-rejection for every instance. -/
theorem thm_main_res_general_part1 {n m : ℕ} (hn : n ≤ 2) :
    ∃ alg : SubmissionLimitInstance n m → Finset (Fin m),
      ∀ inst : SubmissionLimitInstance n m, inst.IsIdealDeskRejection (alg inst) :=
  ⟨idealDeskRejectLeTwo hn, isIdealDeskRejection_idealDeskRejectLeTwo hn⟩

/-- Theorem 4.3, Part 2 (`thm:main_res_general`, `main.tex:440-447`): for every `n ≥ 3`, there
exists a submission limit instance (with every author having at least one paper) where no
algorithm can achieve ideal desk-rejection. -/
theorem thm_main_res_general_part2 {n : ℕ} (hn : 3 ≤ n) :
    ∃ (m : ℕ) (inst : SubmissionLimitInstance n m),
      (∀ i : Fin n, (inst.papers i).Nonempty) ∧ ¬inst.HasIdealDeskRejection :=
  ⟨n, completeMinusOneInstance n hn, completeMinusOneInstance_papers_nonempty hn,
    lemma_n_geq_3_negative hn⟩

/-- Theorem 4.3 (`thm:main_res_general`, `main.tex:440-451`): complete dichotomy for ideal
desk-rejection between `n ≤ 2` and `n ≥ 3`. -/
theorem thm_main_res_general :
    (∀ (n m : ℕ), n ≤ 2 →
      ∃ alg : SubmissionLimitInstance n m → Finset (Fin m),
        ∀ inst : SubmissionLimitInstance n m, inst.IsIdealDeskRejection (alg inst)) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ (m : ℕ) (inst : SubmissionLimitInstance n m),
        (∀ i : Fin n, (inst.papers i).Nonempty) ∧ ¬inst.HasIdealDeskRejection) :=
  ⟨fun _ _ hn ↦ thm_main_res_general_part1 hn, fun _ hn ↦ thm_main_res_general_part2 hn⟩

end Papers.arxiv_2502_00690
