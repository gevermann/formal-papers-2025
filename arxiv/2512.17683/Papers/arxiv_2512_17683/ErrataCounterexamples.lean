module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Upper Bounds for Sequence
   Saturation", arXiv:2512.17683, https://arxiv.org/abs/2512.17683. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17683.LinearProgram
public import Papers.arxiv_2512_17683.ThreeLetterSaturation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Verified Source Discrepancy Counterexamples for `arXiv:2512.17683`

Genuine-carrier counterexamples verifying every source discrepancy found across
`kanungo-paper.tex`:

1. **Infinite-sequence theorem (`\label{thm: infinite sequences}`, L736)**:
   `not_exists_isSeqSaturatedBi_nil` shows that the empty word `[]` satisfies strong
   irreducibility and the repeated-letter hypothesis vacuously, yet no doubly infinite word over any
   alphabet is `[]`-saturated (`not_exists_isSeqSaturatedBi_nil_canonical_alphabet` specializes to
   `Fin (distinctLetterCount [] - 1) ⊕ ℤ`). Thus `u ≠ []` (`1 ≤ r`) is required.
2. **Three-letter cyclic length (`\label{eqn: length of s_3}`, L827)**:
   `eqn_length_s3_counterexample` wraps `greedyCyclicLength_abccab_counterexample` for `abccab`,
   showing `seqSat 3 u = greedyCyclicLength u = 7 ≠ 6`.
3. **Integer linear program (`\label{thm: linear program}`, L981, L985, L989–992, L996)**:
   * `lp_printed_rows_r_counterexample` (L981): restricting `x` to `r = 2` rows for `u = aba` and
     `n = 3, N = 4` achieves objective `2 < 3 = seqSat 3 u`, while zero-padding to `Fin 3 × Fin 4`
     is infeasible in `IsSatLPFeasible`.
   * `IsSatLPPrintedRelaxedY`, `lp_printed_relaxed_y_counterexample` (L985): omitting `y ∈ {0, 1}`
     on `𝒫⁺ ∪ 𝒫⁻` permits a fractional solution `(x, y)` with `y = 1/2` on four placements for
     `u = aba, n = 2, N = 3`, achieving objective `1 < 2 = seqSat 2 u`.
   * `IsSatLPPrintedChangeOne`, `printedChangeOne_abca_counterexample_canonical`,
     `printedChangeOne_abca_lower_bound` (L989–992): with the printed swapped `A⁺`/`A⁻` sets and
     sparsity windows on `u = abca, n = 3, N = 4`, the optimal word `[0, 1, 2]` fails printed
     L991 at `(0, 2)` and every printed-feasible solution has `4 ≤ ∑ x`, whereas `seqSat 3 u = 3`.
   * `nontrivial_r_eq_one_counterexample`, `nontrivial_n_lt_r_sub_one_counterexample` (L996):
     `x_{i, i} = 1` over `i ∈ [r - 1]` permits `(x, y) = (0, 0)` with sum `0 < 1 = seqSat 1 aa`
     when `r = 1`, and indexes out of bounds when `n = 1 < 2 = r - 1` on `u = abca`.
4. **Table 1 (`\label{tab: linear program}`, L1018–1050)**:
   Disproves all six false printed entries (L1023, L1035, L1041, L1043, L1049, L1050) and verifies
   representative true rows (`aba` for `n = 2, 3, 4` and `abca` for `n = 3`).

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_17683

open Combinatorics.SequenceSaturation
open scoped List

/-! ### Helper Lemmas -/

private lemma isSeqSaturated_univ_of_eq {n : ℕ} {β : Type*}
    {u : List β} {s : List (Fin n)} {r₀ : ℕ} (hr : distinctLetterCount u = r₀)
    (h : IsRSparse r₀ s ∧
      (∀ (i : Fin (s.length + 1)) (a : Fin n),
        ¬ IsRSparse r₀ (insertAt s i a) ∨ ContainsSeqCopy (insertAt s i a) u) ∧
      AvoidsSeq s u) : IsSeqSaturated Set.univ u s :=
  ⟨⟨hr ▸ h.1, fun _ _ ↦ trivial, fun i a _ ↦ hr ▸ h.2.1 i a⟩, h.2.2⟩

private lemma not_isSeqSaturated_univ_of_witness {n : ℕ} {β : Type*}
    {u : List β} {s : List (Fin n)} {r₀ : ℕ} (hr : distinctLetterCount u = r₀)
    (i : Fin (s.length + 1)) (a : Fin n) (hsp : IsRSparse r₀ (insertAt s i a))
    (hav : AvoidsSeq (insertAt s i a) u) : ¬ IsSeqSaturated Set.univ u s := by
  intro hs
  rcases hs.1.2.2 i a trivial with h1 | h2
  · exact h1 (hr ▸ hsp)
  · exact hav h2

private lemma distinctLetterCount_aba_nat :
    distinctLetterCount ([0, 1, 0] : List (Fin 2)) = 2 := by
  rw [distinctLetterCount_eq_toFinset_card]; decide

private lemma distinctLetterCount_abca_nat :
    distinctLetterCount ([0, 1, 2, 0] : List (Fin 3)) = 3 := by
  rw [distinctLetterCount_eq_toFinset_card]; decide

private lemma le_seqSat_aba (n : ℕ) : n ≤ seqSat n ([0, 1, 0] : List (Fin 2)) := by
  refine le_seqSat_of_forall (by decide) fun s hs ↦ ?_
  by_contra hlt; push Not at hlt
  have hsp : IsRSparse 2 s := distinctLetterCount_aba_nat ▸ hs.1.1
  have hnd : s.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hex : ∃ p q : Fin s.length, p < q ∧ s[p] = s[q] := by
      rcases lt_or_gt_of_ne hne with h12 | h21
      · exact ⟨i, j, h12, hij⟩
      · exact ⟨j, i, h21, hij.symm⟩
    obtain ⟨p, q, hpq, heq⟩ := hex
    by_cases hdiff : q.1 - p.1 < 2
    · exact (isRSparse_iff_forall_lt.mp hsp) p q hpq hdiff heq
    · have hk_lt : p.1 + 1 < s.length := by have := q.isLt; have : p.1 < q.1 := hpq; omega
      let k : Fin s.length := ⟨p.1 + 1, hk_lt⟩
      have hne_pk : s[p] ≠ s[k] :=
        (isRSparse_iff_forall_lt.mp hsp) p k (Fin.lt_def.mpr (by dsimp [k]; omega))
          (by dsimp [k]; omega)
      have hne_kq : s[k] ≠ s[q] := fun h ↦ hne_pk (heq.trans h.symm)
      let e₀ : Fin 3 → Fin s.length := ![p, k, q]
      have he₀ : StrictMono e₀ := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
        fin_cases a
        · exact Fin.lt_def.mpr (by dsimp [e₀, k]; omega)
        · exact Fin.lt_def.mpr (by dsimp [e₀, k]; have : p.1 < q.1 := hpq; omega)
      refine hs.2 (containsSeqCopy_iff_exists_orderEmbedding.mpr
        ⟨OrderEmbedding.ofStrictMono e₀ he₀, fun a b ↦ ?_⟩)
      fin_cases a <;> fin_cases b <;>
        first
        | exact iff_of_true rfl rfl
        | (dsimp [e₀]; exact iff_of_true (by decide) heq)
        | (dsimp [e₀]; exact iff_of_true (by decide) heq.symm)
        | (dsimp [e₀]; exact iff_of_false (by decide) hne_pk)
        | (dsimp [e₀]; exact iff_of_false (by decide) hne_pk.symm)
        | (dsimp [e₀]; exact iff_of_false (by decide) hne_kq)
        | (dsimp [e₀]; exact iff_of_false (by decide) hne_kq.symm)
  have hcard_lt : s.toFinset.card < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact lt_of_le_of_lt (List.toFinset_card_le s) hlt
  have hne_univ : s.toFinset ≠ Finset.univ := fun h ↦ by rw [h, Finset.card_univ] at hcard_lt; omega
  obtain ⟨a, ha_not⟩ : ∃ a : Fin n, a ∉ s := by
    by_contra hall; push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr fun x ↦ List.mem_toFinset.mpr (hall x))
  have hnd_app : (s ++ [a]).Nodup :=
    List.nodup_append.mpr ⟨hnd, List.nodup_singleton a, fun x hx y hy heq' ↦ by
      simp only [List.mem_singleton] at hy; subst hy; exact ha_not (heq' ▸ hx)⟩
  have hsp_app : IsRSparse (distinctLetterCount ([0, 1, 0] : List (Fin 2)))
      (insertAt s (Fin.last s.length) a) := by
    rw [distinctLetterCount_aba_nat, insertAt_last, isRSparse_iff_forall_lt]
    intro i j hij _ heq
    exact hij.ne ((List.nodup_iff_injective_getElem.mp hnd_app) heq)
  have hav_app : AvoidsSeq (insertAt s (Fin.last s.length) a) ([0, 1, 0] : List (Fin 2)) := by
    rw [insertAt_last]; intro hcont
    obtain ⟨e, he⟩ := containsSeqCopy_iff_exists_orderEmbedding.mp hcont
    have h02 : (s ++ [a])[e 0] = (s ++ [a])[e 2] := (he 0 2).mp rfl
    have he0_lt : (e 0).1 < s.length := by
      have h1 : (e 0).1 < (e 2).1 := e.strictMono (by decide)
      have h2 : (e 2).1 < s.length + 1 := by simpa using (e 2).isLt
      omega
    have he2_lt : (e 2).1 < s.length := by
      by_contra hge
      have he2_len : (e 2).1 < s.length + 1 := by simpa using (e 2).isLt
      have he2_eq : (e 2).1 = s.length := by omega
      have hget0 : (s ++ [a])[e 0] = s[(e 0).1]'he0_lt := by
        simp [List.getElem_append_left he0_lt]
      have hget2 : (s ++ [a])[e 2] = a := by simp [he2_eq]
      have hs0a : s[(e 0).1]'he0_lt = a := hget0.symm.trans (h02.trans hget2)
      exact ha_not (hs0a ▸ List.getElem_mem he0_lt)
    let e' : Fin 3 ↪o Fin s.length :=
      OrderEmbedding.ofStrictMono
        (fun t ↦ ⟨(e t).1, lt_of_le_of_lt (Fin.le_def.mp (e.monotone (by fin_cases t <;> decide)))
          he2_lt⟩)
        (fun _ _ h ↦ e.strictMono h)
    have he'_val : ∀ t : Fin 3, (e' t).1 = (e t).1 := fun _ ↦ rfl
    refine hs.2 (containsSeqCopy_iff_exists_orderEmbedding.mpr ⟨e', fun i j ↦ ?_⟩)
    refine (he i j).trans ?_
    have hi : (e i).1 < s.length := lt_of_le_of_lt
      (Fin.le_def.mp (e.monotone (by fin_cases i <;> decide))) he2_lt
    have hj : (e j).1 < s.length := lt_of_le_of_lt
      (Fin.le_def.mp (e.monotone (by fin_cases j <;> decide))) he2_lt
    simp only [Fin.getElem_fin, he'_val, List.getElem_append_left hi, List.getElem_append_left hj]
  exact (hs.1.2.2 (Fin.last s.length) a trivial).elim (· hsp_app) hav_app

/-! ### 1. Infinite-Sequence Theorem (`\label{thm: infinite sequences}`, L736) -/

/-- Counterexample to `\label{thm: infinite sequences}` without `u ≠ []` (`1 ≤ r`): the empty
word `[]` satisfies strong irreducibility and the repeated-letter hypothesis vacuously, yet no
doubly infinite sequence over any alphabet is `[]`-saturated. -/
theorem not_exists_isSeqSaturatedBi_nil :
    IsSeqStronglyIrreducible ([] : List ℕ) ∧
      (∀ x ∈ ([] : List ℕ), ∃ i j : Fin ([] : List ℕ).length,
        i < j ∧ ([] : List ℕ)[i] = x ∧ ([] : List ℕ)[j] = x) ∧
      ∀ (α : Type*) (S : Set α) (w : ℤ → α), ¬ IsSeqSaturatedBi S ([] : List ℕ) w := by
  refine ⟨fun a ha ↦ by simp at ha, fun x hx ↦ by simp at hx, fun α S w hw ↦ ?_⟩
  apply hw.2.2.1
  exact ⟨OrderEmbedding.ofStrictMono (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i),
    fun i ↦ Fin.elim0 i⟩

/-- Canonical-alphabet specialization of `not_exists_isSeqSaturatedBi_nil`: over
`Fin (distinctLetterCount [] - 1) ⊕ ℤ` (`= Fin 0 ⊕ ℤ`), no `[]`-saturated doubly infinite sequence
exists. -/
theorem not_exists_isSeqSaturatedBi_nil_canonical_alphabet :
    ¬ ∃ w : ℤ → Fin (distinctLetterCount ([] : List ℕ) - 1) ⊕ ℤ,
      IsSeqSaturatedBi Set.univ ([] : List ℕ) w := by
  rintro ⟨w, hw⟩
  exact not_exists_isSeqSaturatedBi_nil.2.2 _ Set.univ w hw

/-! ### 2. Three-Letter Cyclic Length (`\label{eqn: length of s_3}`, L827) -/

/-- Counterexample to `\label{eqn: length of s_3}` (L827), where `2 * f_2(u)` was printed as
`f_2(u)`: for `abccab` (`[0, 1, 2, 2, 0, 1]`), `seqSat 3 u = greedyCyclicLength u = 7 ≠ 6`. -/
theorem eqn_length_s3_counterexample :
    let u : List (Fin 3) := [0, 1, 2, 2, 0, 1]
    seqSat 3 u = 7 ∧
      u.length - 1 + equalPairCount u + min (cyclicForwardCount u) (cyclicBackwardCount u) = 6 ∧
      seqSat 3 u ≠
        u.length - 1 + equalPairCount u + min (cyclicForwardCount u) (cyclicBackwardCount u) := by
  dsimp only
  have hdist : distinctLetterCount ([0, 1, 2, 2, 0, 1] : List (Fin 3)) = 3 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  have hsat : seqSat 3 ([0, 1, 2, 2, 0, 1] : List (Fin 3)) =
      greedyCyclicLength ([0, 1, 2, 2, 0, 1] : List (Fin 3)) := by
    have h := seqSat_distinctLetterCount_eq ([0, 1, 2, 2, 0, 1] : List (Fin 3))
    rwa [hdist] at h
  obtain ⟨h1, h2, h3⟩ := greedyCyclicLength_abccab_counterexample
  rw [← hsat] at h1 h3
  exact ⟨h1, h2, h3⟩

/-! ### 3. Integer Linear Program Errata -/

private lemma seqSat_aba_two : seqSat 2 ([0, 1, 0] : List (Fin 2)) = 2 := by
  refine le_antisymm ?_ (le_seqSat_aba 2)
  refine seqSat_le_length_of_isSeqSaturated (s := ([0, 1] : List (Fin 2))) ?_
  refine isSeqSaturated_univ_of_eq distinctLetterCount_aba_nat ⟨?_, fun i a ↦ ?_, by decide⟩
  · decide
  · fin_cases i <;> fin_cases a <;> decide

private lemma seqSat_aba_three : seqSat 3 ([0, 1, 0] : List (Fin 2)) = 3 := by
  refine le_antisymm ?_ (le_seqSat_aba 3)
  refine seqSat_le_length_of_isSeqSaturated (s := ([0, 1, 2] : List (Fin 3))) ?_
  refine isSeqSaturated_univ_of_eq distinctLetterCount_aba_nat ⟨?_, fun i a ↦ ?_, by decide⟩
  · decide
  · fin_cases i <;> fin_cases a <;> decide

/-- Counterexample to `\label{thm: linear program}` L981 (`1 ≤ i ≤ r` rows instead of
`1 ≤ i ≤ n`): for `u = aba` (`r = 2`), `n = 3`, and `N = 4`, the `2`-row LP admits a feasible
solution with objective `2 < 3 = seqSat 3 u`, whereas its zero-padding to `Fin 3 × Fin 4` is
infeasible in `IsSatLPFeasible`. -/
theorem lp_printed_rows_r_counterexample :
    let u : List (Fin 2) := [0, 1, 0]
    distinctLetterCount u = 2 ∧
      seqSat 3 u = 3 ∧
      ∃ (x₀ : Matrix (Fin 2) (Fin 4) ℝ) (y₀ : Finset (Fin 2 × Fin 4) → ℝ),
        IsSatLPFeasible u 2 4 x₀ y₀ ∧
        ∑ i : Fin 2, ∑ j : Fin 4, x₀ i j = 2 ∧
        ∑ i : Fin 2, ∑ j : Fin 4, x₀ i j < (seqSat 3 u : ℝ) ∧
        let xPad : Matrix (Fin 3) (Fin 4) ℝ :=
          Matrix.of fun i j ↦ if h : i.1 < 2 then x₀ ⟨i.1, h⟩ j else 0
        ∀ yPad : Finset (Fin 3 × Fin 4) → ℝ, ¬ IsSatLPFeasible u 3 4 xPad yPad := by
  dsimp only
  have hr : distinctLetterCount ([0, 1, 0] : List (Fin 2)) = 2 := distinctLetterCount_aba_nat
  have hsat3 : seqSat 3 ([0, 1, 0] : List (Fin 2)) = 3 := seqSat_aba_three
  have hsat2 : seqSat 2 ([0, 1, 0] : List (Fin 2)) = 2 := seqSat_aba_two
  obtain ⟨x₀, y₀, hLP₀, hsum₀⟩ :=
    exists_isSatLPFeasible_sum_eq_seqSat (u := ([0, 1, 0] : List (Fin 2))) (n := 2) (N := 4)
      (by omega) (by omega) (by omega)
  rw [hsat2] at hsum₀
  refine ⟨hr, hsat3, x₀, y₀, hLP₀, by simpa using hsum₀, by rw [hsat3]; norm_num [hsum₀], ?_⟩
  intro yPad hPad
  have hle := seqSat_le_sum_of_isSatLPFeasible (u := ([0, 1, 0] : List (Fin 2))) (n := 3) (N := 4)
    (by omega) (by omega) hPad
  have hsum_pad :
      ∑ i : Fin 3, ∑ j : Fin 4,
          (if h : i.1 < 2 then x₀ ⟨i.1, h⟩ j else 0) =
        ∑ i : Fin 2, ∑ j : Fin 4, x₀ i j := by
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    simp
  rw [hsat3] at hle
  change (3 : ℝ) ≤ ∑ i : Fin 3, ∑ j : Fin 4, (if h : i.1 < 2 then x₀ ⟨i.1, h⟩ j else 0) at hle
  rw [hsum_pad] at hle
  norm_num [hsum₀] at hle

/-- Printed LP predicate from `\label{thm: linear program}` L984–996 with `y_{P'} ∈ {0, 1}`
restricted to `𝒫` (omitting `𝒫⁺ ∪ 𝒫⁻`, L985). -/
def IsSatLPPrintedRelaxedY {β : Type*} (u : List β) (n N : ℕ)
    (x : Matrix (Fin n) (Fin N) ℝ) (y : Finset (Fin n × Fin N) → ℝ) : Prop :=
  let r : ℕ := distinctLetterCount u
  let ell : ℝ := (u.length : ℝ)
  let f : Finset (Fin n × Fin N) → ℝ := fun P' ↦ ∑ p ∈ P', x p.1 p.2
  (∀ (i : Fin n) (j : Fin N), x i j = 0 ∨ x i j = 1) ∧
  (∀ P' ∈ uPatternPlacements u n N, y P' = 0 ∨ y P' = 1) ∧
  (∀ P' ∈ uPatternPlacements u n N, f P' < ell) ∧
  (∀ P' ∈ uAllPatternPlacements u n N, (ell - 1) * y P' - f P' ≤ 0) ∧
  (∀ P' ∈ uAllPatternPlacements u n N, -ell + 2 ≤ y P' - f P') ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
  (∀ j : Fin N, ∑ i : Fin n, x i j ≤ 1) ∧
  (∀ j : Fin (N - 1), ∑ i : Fin n, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin n, x i ⟨j.1, by omega⟩) ∧
  (∀ (i : Fin n) (j : Fin N),
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ t.1 < j.1 + r), x i t ≤ 1) ∧
  (∀ i : ℕ, i < min n (r - 1) → ∃ (hin : i < n) (hiN : i < N), x ⟨i, hin⟩ ⟨i, hiN⟩ = 1)

/-- Definitional unfolding of `IsSatLPPrintedRelaxedY`. -/
theorem isSatLPPrintedRelaxedY_def {β : Type*} (u : List β) (n N : ℕ)
    (x : Matrix (Fin n) (Fin N) ℝ) (y : Finset (Fin n × Fin N) → ℝ) :
    IsSatLPPrintedRelaxedY u n N x y =
      (let r : ℕ := distinctLetterCount u
      let ell : ℝ := (u.length : ℝ)
      let f : Finset (Fin n × Fin N) → ℝ := fun P' ↦ ∑ p ∈ P', x p.1 p.2
      (∀ (i : Fin n) (j : Fin N), x i j = 0 ∨ x i j = 1) ∧
      (∀ P' ∈ uPatternPlacements u n N, y P' = 0 ∨ y P' = 1) ∧
      (∀ P' ∈ uPatternPlacements u n N, f P' < ell) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, (ell - 1) * y P' - f P' ≤ 0) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, -ell + 2 ≤ y P' - f P') ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ j : Fin N, ∑ i : Fin n, x i j ≤ 1) ∧
      (∀ j : Fin (N - 1), ∑ i : Fin n, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin n, x i ⟨j.1, by omega⟩) ∧
      (∀ (i : Fin n) (j : Fin N),
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ t.1 < j.1 + r), x i t ≤ 1) ∧
      (∀ i : ℕ, i < min n (r - 1) →
        ∃ (hin : i < n) (hiN : i < N), x ⟨i, hin⟩ ⟨i, hiN⟩ = 1)) := by
  unfold IsSatLPPrintedRelaxedY; rfl

/-- Unfolding equivalence for `IsSatLPPrintedRelaxedY`. -/
theorem isSatLPPrintedRelaxedY_iff {β : Type*} {u : List β} {n N : ℕ}
    {x : Matrix (Fin n) (Fin N) ℝ} {y : Finset (Fin n × Fin N) → ℝ} :
    IsSatLPPrintedRelaxedY u n N x y ↔
      (let r : ℕ := distinctLetterCount u
      let ell : ℝ := (u.length : ℝ)
      let f : Finset (Fin n × Fin N) → ℝ := fun P' ↦ ∑ p ∈ P', x p.1 p.2
      (∀ (i : Fin n) (j : Fin N), x i j = 0 ∨ x i j = 1) ∧
      (∀ P' ∈ uPatternPlacements u n N, y P' = 0 ∨ y P' = 1) ∧
      (∀ P' ∈ uPatternPlacements u n N, f P' < ell) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, (ell - 1) * y P' - f P' ≤ 0) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, -ell + 2 ≤ y P' - f P') ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ j : Fin N, ∑ i : Fin n, x i j ≤ 1) ∧
      (∀ j : Fin (N - 1), ∑ i : Fin n, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin n, x i ⟨j.1, by omega⟩) ∧
      (∀ (i : Fin n) (j : Fin N),
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ t.1 < j.1 + r), x i t ≤ 1) ∧
      (∀ i : ℕ, i < min n (r - 1) →
        ∃ (hin : i < n) (hiN : i < N), x ⟨i, hin⟩ ⟨i, hiN⟩ = 1)) := by
  rw [isSatLPPrintedRelaxedY_def]

private lemma aba_twoRow_placements_mem (j₂ : Fin 3) (hj₂ : (0 : Fin 3) < j₂) (b : Fin 2) :
    let u : List (Fin 2) := [0, 1, 0]
    let Q' : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (b, j₂)}
    (b = 1 → Q' ∈ uPlusPatternPlacements u 2 3) ∧
      (b = 0 → Q' ∈ uMinusPatternPlacements u 2 3) := by
  dsimp only
  let u : List (Fin 2) := [0, 1, 0]
  have hdlc : distinctLetterCount u = 2 := distinctLetterCount_aba_nat
  let eR : Fin (distinctLetterCount u) ≃o Fin 2 := Fin.castOrderIso hdlc
  let c₀ : Fin (u.length - 1) := ⟨0, by decide⟩
  let c₁ : Fin (u.length - 1) := ⟨1, by decide⟩
  let κ : Fin (u.length - 1) ↪o Fin 3 :=
    OrderEmbedding.ofStrictMono (fun j ↦ if j = c₀ then 0 else j₂) fun j₁ j₂' hj ↦ by
      fin_cases j₁ <;> fin_cases j₂' <;> simp_all [c₀]
  let Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ :=
    Matrix.of fun i j ↦ if j = c₀ ∨ eR i = b then 1 else 0
  have hQ01 : Q.IsZeroOneValued := fun i j ↦ by simp only [Q, Matrix.of_apply]; split_ifs <;> simp
  have hQcol : ∀ i, Q i c₀ = 1 ↔ i = eR.symm 0 ∨ i = eR.symm 1 := fun i ↦ by
    simp only [Q, Matrix.of_apply, ↓reduceIte, true_or, true_iff]
    rcases (by have := (eR i).isLt; omega : (eR i).1 = 0 ∨ (eR i).1 = 1) with h0 | h1
    · exact Or.inl (eR.injective (by ext; simp [h0]))
    · exact Or.inr (eR.injective (by ext; simp [h1]))
  have hQother : ∀ j, j ≠ c₀ → ∑ i, Q i j = 1 := fun j hj ↦ by
    rw [← Fintype.sum_equiv eR.symm.toEquiv (fun i ↦ Q (eR.symm i) j) (fun i ↦ Q i j)
        (fun _ ↦ rfl),
      Fin.sum_univ_two]
    simp only [Q, Matrix.of_apply, hj, false_or, OrderIso.apply_symm_apply]
    fin_cases b <;> simp
  have hQrow : ∀ j, j ≠ c₀ → Q (eR.symm b) j = 1 := fun j _ ↦ by simp [Q]
  have hκ0 : κ c₀ = 0 := by
    change (if c₀ = c₀ then (0 : Fin 3) else j₂) = 0
    simp
  have hκ1 : κ c₁ = j₂ := by
    change (if c₁ = c₀ then (0 : Fin 3) else j₂) = j₂
    simp [show c₁ ≠ c₀ by decide]
  have hQimg : (matrixSupport Q).image (fun p ↦ (eR.toOrderEmbedding p.1, κ p.2)) =
      {(0, 0), (1, 0), (b, j₂)} := by
    ext ⟨r, c⟩
    simp only [Finset.mem_image, mem_matrixSupport_iff, Prod.exists, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨i, j, hQ1, rfl, rfl⟩
      rcases (by fin_cases j <;> simp [c₀, c₁] : j = c₀ ∨ j = c₁) with rfl | rfl
      · rcases (by have := (eR i).isLt; omega : (eR i).1 = 0 ∨ (eR i).1 = 1) with hi | hi
        · left; exact ⟨Fin.ext hi, hκ0⟩
        · right; left; exact ⟨Fin.ext hi, hκ0⟩
      · have hne : c₁ ≠ c₀ := by decide
        have hQ1' : eR i = b := by by_contra hne'; simp [Q, hne, hne'] at hQ1
        right; right; exact ⟨hQ1', hκ1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hr, hc⟩)
      · exact ⟨eR.symm 0, c₀, by simp [Q], by simp, hκ0⟩
      · exact ⟨eR.symm 1, c₀, by simp [Q], by simp, hκ0⟩
      · exact ⟨eR.symm b, c₁, by simp [Q], by simp [hr], by rw [hc, hκ1]⟩
  constructor
  · rintro rfl
    refine mem_uPlusPatternPlacements_iff.mpr ⟨Q, eR.toOrderEmbedding, κ, isUPlusPattern_iff.mpr
      ⟨by decide, hQ01, c₀, eR.symm 0, eR.symm 1, Fin.lt_def.mpr (by simp [eR]), hQcol, hQother,
        fun _ ↦ eR.symm 1, hQrow, ?_⟩, hQimg.symm⟩
    have hexp : expandTwoRowColumn c₀ (eR.symm 1) (eR.symm 0) (fun _ ↦ eR.symm 1) =
        u.map (fun x ↦ if x = 0 then eR.symm 1 else eR.symm 0) := by
      rw [expandTwoRowColumn_def]
      simp [c₀, u]
    rw [hexp]
    exact isSeqIso_of_injOn fun x _ y _ hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all
  · rintro rfl
    refine mem_uMinusPatternPlacements_iff.mpr ⟨Q, eR.toOrderEmbedding, κ, isUMinusPattern_iff.mpr
      ⟨by decide, hQ01, c₀, eR.symm 0, eR.symm 1, Fin.lt_def.mpr (by simp [eR]), hQcol, hQother,
        fun _ ↦ eR.symm 0, hQrow, ?_⟩, hQimg.symm⟩
    have hexp : expandTwoRowColumn c₀ (eR.symm 0) (eR.symm 1) (fun _ ↦ eR.symm 0) =
        u.map (fun x ↦ if x = 0 then eR.symm 0 else eR.symm 1) := by
      rw [expandTwoRowColumn_def]
      simp [c₀, u]
    rw [hexp]
    exact isSeqIso_of_injOn fun x _ y _ hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all

/-- Counterexample to `\label{thm: linear program}` L985 (omitting `y_{P'} ∈ {0, 1}` on `𝒫^±`):
for `u = aba`, `n = 2`, and `N = 3`, `x = seqToZeroOneMatrix 2 3 [0]` and `y = 1/2` on
`{(0,0),(1,0),(1,1)}`, `{(0,0),(1,0),(1,2)}`, `{(0,0),(1,0),(0,1)}`, `{(0,0),(1,0),(0,2)}`
satisfy every printed constraint (and `0 ≤ y P' ≤ 1`), achieving objective `1 < 2 = seqSat 2 u`.
-/
theorem lp_printed_relaxed_y_counterexample :
    let u : List (Fin 2) := [0, 1, 0]
    let x : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ (seqToZeroOneMatrix 2 3 ([0] : List (Fin 2)) i j : ℝ)
    let q₁ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (1, 1)}
    let q₂ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (1, 2)}
    let q₃ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (0, 1)}
    let q₄ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (0, 2)}
    let y : Finset (Fin 2 × Fin 3) → ℝ := fun P' ↦
      if P' = q₁ ∨ P' = q₂ ∨ P' = q₃ ∨ P' = q₄ then 1 / 2 else 0
    IsSatLPPrintedRelaxedY u 2 3 x y ∧
      (∀ P', 0 ≤ y P' ∧ y P' ≤ 1) ∧
      ∑ i : Fin 2, ∑ j : Fin 3, x i j = 1 ∧
      seqSat 2 u = 2 ∧
      ∑ i : Fin 2, ∑ j : Fin 3, x i j < (seqSat 2 u : ℝ) := by
  dsimp only
  let u : List (Fin 2) := [0, 1, 0]
  let x : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ (seqToZeroOneMatrix 2 3 ([0] : List (Fin 2)) i j : ℝ)
  let q₁ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (1, 1)}
  let q₂ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (1, 2)}
  let q₃ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (0, 1)}
  let q₄ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (0, 2)}
  let y : Finset (Fin 2 × Fin 3) → ℝ := fun P' ↦
    if P' = q₁ ∨ P' = q₂ ∨ P' = q₃ ∨ P' = q₄ then 1 / 2 else 0
  have hx_eq : ∀ (i : Fin 2) (j : Fin 3), x i j = if i = 0 ∧ j = 0 then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [x, seqToZeroOneMatrix_apply]
  have hsum_x : ∑ i : Fin 2, ∑ j : Fin 3, x i j = 1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_three]
    simp [hx_eq]
  have hsum_le_one : ∀ S : Finset (Fin 2 × Fin 3), ∑ p ∈ S, x p.1 p.2 ≤ 1 := fun S ↦ by
    have hx_nn : ∀ p : Fin 2 × Fin 3, 0 ≤ x p.1 p.2 := fun p ↦ by
      rw [hx_eq p.1 p.2]; split_ifs <;> norm_num
    calc ∑ p ∈ S, x p.1 p.2 ≤ ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 3)), x p.1 p.2 :=
          Finset.sum_le_univ_sum_of_nonneg hx_nn
      _ = ∑ i : Fin 2, ∑ j : Fin 3, x i j := Fintype.sum_prod_type _
      _ = 1 := hsum_x
  have hnot_u : ∀ P' ∈ uPatternPlacements u 2 3, P' ≠ q₁ ∧ P' ≠ q₂ ∧ P' ≠ q₃ ∧ P' ≠ q₄ := by
    intro P' hP'
    have hno_both : ¬ ((0, 0) ∈ P' ∧ (1, 0) ∈ P') := by
      rintro ⟨h00, h10⟩
      obtain ⟨P, ρ, κ, hP, rfl⟩ := mem_uPatternPlacements_iff.mp hP'
      obtain ⟨⟨r₁, c₁⟩, hr₁, hpair₁⟩ := Finset.mem_image.mp h00
      obtain ⟨⟨r₂, c₂⟩, hr₂, hpair₂⟩ := Finset.mem_image.mp h10
      have hc_eq : c₁ = c₂ :=
        κ.injective ((congrArg Prod.snd hpair₁).trans (congrArg Prod.snd hpair₂).symm)
      subst hc_eq
      have hr_eq : r₁ = r₂ := (hP.existsUnique_row c₁).unique (mem_matrixSupport_iff.mp hr₁)
        (mem_matrixSupport_iff.mp hr₂)
      have h01_eq : (0 : Fin 2) = 1 :=
        (congrArg Prod.fst hpair₁).symm.trans (by rw [hr_eq]; exact congrArg Prod.fst hpair₂)
      exact absurd h01_eq (by decide)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hq <;> subst hq <;> apply hno_both <;> decide
  have hq₁ : q₁ ∈ uPlusPatternPlacements u 2 3 := (aba_twoRow_placements_mem 1 (by decide) 1).1 rfl
  have hq₂ : q₂ ∈ uPlusPatternPlacements u 2 3 := (aba_twoRow_placements_mem 2 (by decide) 1).1 rfl
  have hq₃ : q₃ ∈ uMinusPatternPlacements u 2 3 := (aba_twoRow_placements_mem 1 (by decide) 0).2 rfl
  have hq₄ : q₄ ∈ uMinusPatternPlacements u 2 3 := (aba_twoRow_placements_mem 2 (by decide) 0).2 rfl
  have hy_nn : ∀ P', 0 ≤ y P' := fun P' ↦ by dsimp only [y]; split_ifs <;> norm_num
  have hcol_le : ∀ j : Fin 3, ∑ i : Fin 2, x i j ≤ 1 := fun j ↦ by
    fin_cases j <;> rw [Fin.sum_univ_two] <;> simp [hx_eq]
  have hsub0_gt : ∀ (i : Fin 2) (j : Fin 3), ∑ t ∈ Finset.univ.filter (i < ·), x t j = 0 :=
    fun i j ↦ by
      fin_cases i
      · fin_cases j <;> simp [hx_eq]
      · refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [Finset.mem_filter] at ht
        exfalso; have := ht.2; fin_cases t <;> simp_all
  have hsub0_lt : ∀ (i : Fin 2) (j : Fin 3), ¬ (i = 1 ∧ j = 0) →
      ∑ t ∈ Finset.univ.filter (· < i), x t j = 0 := fun i j hij ↦ by
    fin_cases i
    · simp
    · fin_cases j
      · exact absurd ⟨rfl, rfl⟩ hij
      · simp [hx_eq]
      · simp [hx_eq]
  have hLP : IsSatLPPrintedRelaxedY u 2 3 x y := by
    rw [isSatLPPrintedRelaxedY_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcol_le, ?_, ?_, ?_⟩
    · intro i j; rw [hx_eq i j]; split_ifs <;> simp
    · intro P' hP'; obtain ⟨h1, h2, h3, h4⟩ := hnot_u P' hP'
      left; dsimp only [y]; simp [h1, h2, h3, h4]
    · intro P' _; exact lt_of_le_of_lt (hsum_le_one P') (by norm_num [u])
    · intro P' _
      dsimp only [u, y]; norm_num
      split_ifs with hq
      · have h00 : (0, 0) ∈ P' := by
          rcases hq with rfl | rfl | rfl | rfl <;> decide
        have h1_le : 1 ≤ ∑ p ∈ P', x p.1 p.2 := by
          have hnn : ∀ p ∈ P', 0 ≤ x p.1 p.2 := fun p _ ↦ by
            rw [hx_eq p.1 p.2]; split_ifs <;> norm_num
          calc (1 : ℝ) = x 0 0 := (hx_eq 0 0).symm.trans (by simp)
            _ ≤ ∑ p ∈ P', x p.1 p.2 := Finset.single_le_sum hnn h00
        linarith
      · have hnn : 0 ≤ ∑ p ∈ P', x p.1 p.2 :=
          Finset.sum_nonneg fun p _ ↦ by rw [hx_eq p.1 p.2]; split_ifs <;> norm_num
        linarith
    · intro P' _; dsimp only [u]; norm_num
      linarith [hy_nn P', hsum_le_one P']
    · intro i j
      have hy0 : 0 ≤ ∑ P' ∈ uPatternPlacementsAt u 2 3 (i, j) ∪
          uMinusPatternPlacementsAt u 2 3 (i, j), y P' := Finset.sum_nonneg fun P' _ ↦ hy_nn P'
      have hw0 : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦
          (j.1 : ℤ) - (distinctLetterCount u : ℤ) + 1 ≤ t.1 ∧
            (t.1 : ℤ) ≤ j.1 + distinctLetterCount u - 2), x i t :=
        Finset.sum_nonneg fun t _ ↦ by rw [hx_eq i t]; split_ifs <;> norm_num
      have hsub0 := hsub0_gt i j
      linarith
    · intro i j
      have hw0 : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦
          (j.1 : ℤ) - (distinctLetterCount u : ℤ) + 1 ≤ t.1 ∧
            (t.1 : ℤ) ≤ j.1 + distinctLetterCount u - 2), x i t :=
        Finset.sum_nonneg fun t _ ↦ by rw [hx_eq i t]; split_ifs <;> norm_num
      by_cases hij : i = 1 ∧ j = 0
      · rcases hij with ⟨rfl, rfl⟩
        have hsub1 : ∑ t ∈ Finset.univ.filter (· < (1 : Fin 2)), x t 0 = 1 := by
          have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by
            ext t; fin_cases t <;> decide
          rw [hfilt, Finset.sum_singleton, hx_eq 0 0]; simp
        let S := uPatternPlacementsAt u 2 3 (1, 0) ∪ uPlusPatternPlacementsAt u 2 3 (1, 0)
        have hq1_mem : q₁ ∈ S :=
          Finset.mem_union_right _ (mem_uPlusPatternPlacementsAt_iff.mpr ⟨hq₁, by decide⟩)
        have hq2_mem : q₂ ∈ S :=
          Finset.mem_union_right _ (mem_uPlusPatternPlacementsAt_iff.mpr ⟨hq₂, by decide⟩)
        have hq12 : q₁ ≠ q₂ := by decide
        have hy_ge : 1 ≤ ∑ P' ∈ S, y P' := by
          have hnn : ∀ P' ∈ (S.erase q₁).erase q₂, 0 ≤ y P' := fun P' _ ↦ hy_nn P'
          have h12 : y q₁ + y q₂ ≤ ∑ P' ∈ S, y P' := by
            rw [← Finset.add_sum_erase S y hq1_mem,
              ← Finset.add_sum_erase (S.erase q₁) y (Finset.mem_erase.mpr ⟨hq12.symm, hq2_mem⟩)]
            linarith [Finset.sum_nonneg hnn]
          have hy1 : y q₁ = 1 / 2 := by dsimp only [y]; simp
          have hy2 : y q₂ = 1 / 2 := by dsimp only [y]; simp [q₁, q₂]
          linarith
        linarith
      · have hsub0 := hsub0_lt i j hij
        have hy0 : 0 ≤ ∑ P' ∈ uPatternPlacementsAt u 2 3 (i, j) ∪
            uPlusPatternPlacementsAt u 2 3 (i, j), y P' := Finset.sum_nonneg fun P' _ ↦ hy_nn P'
        linarith
    · intro i j
      have hy0 : 0 ≤ ∑ P' ∈ uPatternPlacementsAt u 2 3 (i, j) ∪
          uPlusPatternPlacementsAt u 2 3 (i, j), y P' := Finset.sum_nonneg fun P' _ ↦ hy_nn P'
      have hw0 : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦
          (j.1 : ℤ) - (distinctLetterCount u : ℤ) + 2 ≤ t.1 ∧
            (t.1 : ℤ) ≤ j.1 + distinctLetterCount u - 1), x i t :=
        Finset.sum_nonneg fun t _ ↦ by rw [hx_eq i t]; split_ifs <;> norm_num
      have hsub0 := hsub0_gt i j
      linarith
    · intro i j
      have hw0 : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦
          (j.1 : ℤ) - (distinctLetterCount u : ℤ) + 2 ≤ t.1 ∧
            (t.1 : ℤ) ≤ j.1 + distinctLetterCount u - 1), x i t :=
        Finset.sum_nonneg fun t _ ↦ by rw [hx_eq i t]; split_ifs <;> norm_num
      by_cases hij : i = 1 ∧ j = 0
      · rcases hij with ⟨rfl, rfl⟩
        have hsub1 : ∑ t ∈ Finset.univ.filter (· < (1 : Fin 2)), x t 0 = 1 := by
          have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by
            ext t; fin_cases t <;> decide
          rw [hfilt, Finset.sum_singleton, hx_eq 0 0]; simp
        let S := uPatternPlacementsAt u 2 3 (1, 0) ∪ uMinusPatternPlacementsAt u 2 3 (1, 0)
        have hq3_mem : q₃ ∈ S :=
          Finset.mem_union_right _ (mem_uMinusPatternPlacementsAt_iff.mpr ⟨hq₃, by decide⟩)
        have hq4_mem : q₄ ∈ S :=
          Finset.mem_union_right _ (mem_uMinusPatternPlacementsAt_iff.mpr ⟨hq₄, by decide⟩)
        have hq34 : q₃ ≠ q₄ := by decide
        have hy_ge : 1 ≤ ∑ P' ∈ S, y P' := by
          have hnn : ∀ P' ∈ (S.erase q₃).erase q₄, 0 ≤ y P' := fun P' _ ↦ hy_nn P'
          have h34 : y q₃ + y q₄ ≤ ∑ P' ∈ S, y P' := by
            rw [← Finset.add_sum_erase S y hq3_mem,
              ← Finset.add_sum_erase (S.erase q₃) y (Finset.mem_erase.mpr ⟨hq34.symm, hq4_mem⟩)]
            linarith [Finset.sum_nonneg hnn]
          have hy3 : y q₃ = 1 / 2 := by dsimp only [y]; simp [q₁, q₂, q₃]
          have hy4 : y q₄ = 1 / 2 := by dsimp only [y]; simp [q₁, q₂, q₃, q₄]
          linarith
        linarith
      · have hsub0 := hsub0_lt i j hij
        have hy0 : 0 ≤ ∑ P' ∈ uPatternPlacementsAt u 2 3 (i, j) ∪
            uMinusPatternPlacementsAt u 2 3 (i, j), y P' := Finset.sum_nonneg fun P' _ ↦ hy_nn P'
        linarith
    · intro j; fin_cases j <;> rw [Fin.sum_univ_two, Fin.sum_univ_two] <;> simp [hx_eq]
    · intro i j
      calc ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦
            j.1 ≤ t.1 ∧ t.1 < j.1 + distinctLetterCount u), x i t
          ≤ ∑ t ∈ (Finset.univ : Finset (Fin 3)), x i t :=
            Finset.sum_le_univ_sum_of_nonneg fun t ↦ by rw [hx_eq i t]; split_ifs <;> norm_num
        _ ≤ 1 := by fin_cases i <;> rw [Fin.sum_univ_three] <;> simp [hx_eq]
    · intro i hi
      have hmin : min 2 (distinctLetterCount u - 1) = 1 := by rw [distinctLetterCount_aba_nat]; rfl
      rw [hmin] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨by decide, by decide, ?_⟩
      simp [hx_eq]
  refine ⟨hLP, fun P' ↦ ⟨hy_nn P', ?_⟩, hsum_x, seqSat_aba_two, ?_⟩
  · split_ifs <;> norm_num
  · rw [hsum_x, seqSat_aba_two]; norm_num
/-- Printed LP predicate from `\label{thm: linear program}` L984–996 with the printed swapped
`A⁺`/`A⁻` sets and sparsity windows in L989–992 (`eqn:changeone+above`..`eqn:changeone-under`).
-/
def IsSatLPPrintedChangeOne {β : Type*} (u : List β) (n N : ℕ)
    (x : Matrix (Fin n) (Fin N) ℝ) (y : Finset (Fin n × Fin N) → ℝ) : Prop :=
  let r : ℕ := distinctLetterCount u
  let ell : ℝ := (u.length : ℝ)
  let f : Finset (Fin n × Fin N) → ℝ := fun P' ↦ ∑ p ∈ P', x p.1 p.2
  (∀ (i : Fin n) (j : Fin N), x i j = 0 ∨ x i j = 1) ∧
  (∀ P' ∈ uAllPatternPlacements u n N, y P' = 0 ∨ y P' = 1) ∧
  (∀ P' ∈ uPatternPlacements u n N, f P' < ell) ∧
  (∀ P' ∈ uAllPatternPlacements u n N, (ell - 1) * y P' - f P' ≤ 0) ∧
  (∀ P' ∈ uAllPatternPlacements u n N, -ell + 2 ≤ y P' - f P') ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
  (∀ j : Fin N, ∑ i : Fin n, x i j ≤ 1) ∧
  (∀ j : Fin (N - 1), ∑ i : Fin n, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin n, x i ⟨j.1, by omega⟩) ∧
  (∀ (i : Fin n) (j : Fin N),
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ t.1 < j.1 + r), x i t ≤ 1) ∧
  (∀ i : ℕ, i < min n (r - 1) → ∃ (hin : i < n) (hiN : i < N), x ⟨i, hin⟩ ⟨i, hiN⟩ = 1)

/-- Definitional unfolding of `IsSatLPPrintedChangeOne`. -/
theorem isSatLPPrintedChangeOne_def {β : Type*} (u : List β) (n N : ℕ)
    (x : Matrix (Fin n) (Fin N) ℝ) (y : Finset (Fin n × Fin N) → ℝ) :
    IsSatLPPrintedChangeOne u n N x y =
      (let r : ℕ := distinctLetterCount u
      let ell : ℝ := (u.length : ℝ)
      let f : Finset (Fin n × Fin N) → ℝ := fun P' ↦ ∑ p ∈ P', x p.1 p.2
      (∀ (i : Fin n) (j : Fin N), x i j = 0 ∨ x i j = 1) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, y P' = 0 ∨ y P' = 1) ∧
      (∀ P' ∈ uPatternPlacements u n N, f P' < ell) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, (ell - 1) * y P' - f P' ≤ 0) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, -ell + 2 ≤ y P' - f P') ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ j : Fin N, ∑ i : Fin n, x i j ≤ 1) ∧
      (∀ j : Fin (N - 1),
        ∑ i : Fin n, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin n, x i ⟨j.1, by omega⟩) ∧
      (∀ (i : Fin n) (j : Fin N),
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ t.1 < j.1 + r), x i t ≤ 1) ∧
      (∀ i : ℕ, i < min n (r - 1) →
        ∃ (hin : i < n) (hiN : i < N), x ⟨i, hin⟩ ⟨i, hiN⟩ = 1)) := by
  unfold IsSatLPPrintedChangeOne; rfl

/-- Unfolding equivalence for `IsSatLPPrintedChangeOne`. -/
theorem isSatLPPrintedChangeOne_iff {β : Type*} {u : List β} {n N : ℕ}
    {x : Matrix (Fin n) (Fin N) ℝ} {y : Finset (Fin n × Fin N) → ℝ} :
    IsSatLPPrintedChangeOne u n N x y ↔
      (let r : ℕ := distinctLetterCount u
      let ell : ℝ := (u.length : ℝ)
      let f : Finset (Fin n × Fin N) → ℝ := fun P' ↦ ∑ p ∈ P', x p.1 p.2
      (∀ (i : Fin n) (j : Fin N), x i j = 0 ∨ x i j = 1) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, y P' = 0 ∨ y P' = 1) ∧
      (∀ P' ∈ uPatternPlacements u n N, f P' < ell) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, (ell - 1) * y P' - f P' ≤ 0) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, -ell + 2 ≤ y P' - f P') ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ j : Fin N, ∑ i : Fin n, x i j ≤ 1) ∧
      (∀ j : Fin (N - 1),
        ∑ i : Fin n, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin n, x i ⟨j.1, by omega⟩) ∧
      (∀ (i : Fin n) (j : Fin N),
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ t.1 < j.1 + r), x i t ≤ 1) ∧
      (∀ i : ℕ, i < min n (r - 1) →
        ∃ (hin : i < n) (hiN : i < N), x ⟨i, hin⟩ ⟨i, hiN⟩ = 1)) := by
  rw [isSatLPPrintedChangeOne_def]

private lemma seqSat_abca_three : seqSat 3 ([0, 1, 2, 0] : List (Fin 3)) = 3 := by
  have hdist : distinctLetterCount ([0, 1, 2, 0] : List (Fin 3)) = 3 := distinctLetterCount_abca_nat
  have hle : 3 ≤ seqSat 3 ([0, 1, 2, 0] : List (Fin 3)) := by
    have hsat : seqSat 3 ([0, 1, 2, 0] : List (Fin 3)) =
        greedyCyclicLength ([0, 1, 2, 0] : List (Fin 3)) := by
      have h := seqSat_distinctLetterCount_eq ([0, 1, 2, 0] : List (Fin 3))
      rwa [hdist] at h
    have hlen := length_le_greedyCyclicLength_add_one ([0, 1, 2, 0] : List (Fin 3))
    rw [← hsat] at hlen
    dsimp [List.length] at hlen
    omega
  refine le_antisymm ?_ hle
  refine seqSat_le_length_of_isSeqSaturated (s := ([0, 1, 2] : List (Fin 3))) ?_
  refine isSeqSaturated_univ_of_eq hdist ⟨?_, fun i a ↦ ?_, by decide⟩
  · rw [isRSparse_iff_nodup_of_length_le (by decide)]; decide
  · fin_cases i <;> fin_cases a <;> decide

private lemma printedChangeOne_abca_012_fails_at_02 :
    let u : List (Fin 3) := [0, 1, 2, 0]
    let x : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ (seqToZeroOneMatrix 3 4 ([0, 1, 2] : List (Fin 3)) i j : ℝ)
    ∀ y : Finset (Fin 3 × Fin 4) → ℝ, ¬ IsSatLPPrintedChangeOne u 3 4 x y := by
  dsimp only
  intro y hLP
  obtain ⟨_, hy01, _, hy_cond1, _, _, _, hda, _⟩ := isSatLPPrintedChangeOne_iff.mp hLP
  let u : List (Fin 3) := [0, 1, 2, 0]
  let s : List (Fin 3) := [0, 1, 2]
  let A := seqToZeroOneMatrix 3 4 s
  let x : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j ↦ (A i j : ℝ)
  have hA01 := isZeroOneValued_seqToZeroOneMatrix 3 4 s
  have hsupp : matrixSupport A = {(0, 0), (1, 1), (2, 2)} := by
    ext ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> simp [A, s, mem_matrixSupport_iff, seqToZeroOneMatrix_apply]
  have hda02 := hda 0 2
  have hsub1 : ∑ t ∈ Finset.univ.filter ((0 : Fin 3) < ·), x t 2 = 1 := by
    have hfilt : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by
      ext t; fin_cases t <;> decide
    rw [hfilt, Finset.sum_pair (by decide)]
    simp [x, A, s, seqToZeroOneMatrix_apply]
  have hwin0 : ∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦
      ((2 : Fin 4).1 : ℤ) - (distinctLetterCount u : ℤ) + 2 ≤ t.1 ∧
        (t.1 : ℤ) ≤ (2 : Fin 4).1 + distinctLetterCount u - 1), x 0 t = 0 := by
    rw [distinctLetterCount_abca_nat]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.mem_filter] at ht
    fin_cases t
    · exfalso; simp only [Fin.coe_ofNat_eq_mod, Nat.cast_ofNat] at ht; omega
    · simp [x, A, s, seqToZeroOneMatrix_apply]
    · simp [x, A, s, seqToZeroOneMatrix_apply]
    · simp [x, A, s, seqToZeroOneMatrix_apply]
  have hy_zero : ∀ P' ∈ uPatternPlacementsAt u 3 4 (0, 2) ∪
      uMinusPatternPlacementsAt u 3 4 (0, 2), y P' = 0 := by
    intro P' hP'
    have hP'_all : P' ∈ uAllPatternPlacements u 3 4 := by
      rcases Finset.mem_union.mp hP' with h1 | h2
      · exact mem_uAllPatternPlacements_iff.mpr (Or.inl (mem_uPatternPlacementsAt_iff.mp h1).1)
      · exact mem_uAllPatternPlacements_iff.mpr
          (Or.inr (Or.inr (mem_uMinusPatternPlacementsAt_iff.mp h2).1))
    rcases hy01 P' hP'_all with hy0 | hy1
    · exact hy0
    · exfalso
      have hge := hy_cond1 P' hP'_all
      rw [hy1, mul_one] at hge
      have hle_sum : ∑ p ∈ P', x p.1 p.2 ≤
          ((P'.filter (· ∈ matrixSupport A)).card : ℝ) := by
        have hsumA : ∑ p ∈ P', x p.1 p.2 = ∑ p ∈ P', (A p.1 p.2 : ℝ) := by simp [x]
        have hfilter_eq : ∑ p ∈ P', (A p.1 p.2 : ℝ) =
            ∑ p ∈ P'.filter (· ∈ matrixSupport A), (A p.1 p.2 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs with hp
          · rfl
          · rcases hA01 p.1 p.2 with h0 | h1
            · change (seqToZeroOneMatrix 3 4 s p.1 p.2 : ℝ) = 0; rw [h0]; simp
            · exact absurd (mem_matrixSupport_iff.mpr h1) hp
        rw [hsumA, hfilter_eq]
        have hconst : ∑ p ∈ P'.filter (· ∈ matrixSupport A), (A p.1 p.2 : ℝ) =
            ∑ _p ∈ P'.filter (· ∈ matrixSupport A), (1 : ℝ) :=
          Finset.sum_congr rfl fun p hp ↦ by
            rw [Finset.mem_filter] at hp; simp [mem_matrixSupport_iff.mp hp.2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_le : (P'.filter (· ∈ matrixSupport A)).card ≤ 3 :=
        (Finset.card_le_card fun _ hp ↦ (Finset.mem_filter.mp hp).2).trans_eq
          (by rw [hsupp]; decide)
      have hcard_eq : (P'.filter (· ∈ matrixSupport A)).card = 3 := by
        have h3_le : (3 : ℝ) ≤ ((P'.filter (· ∈ matrixSupport A)).card : ℝ) := by
          have hge' : (3 : ℝ) ≤ ∑ p ∈ P', x p.1 p.2 := by
            have hsum_eq : ∑ p ∈ P', (seqToZeroOneMatrix 3 4 [0, 1, 2] p.1 p.2 : ℝ) =
                ∑ p ∈ P', x p.1 p.2 := by simp [x, A, s]
            have hlen4 : (([0, 1, 2, 0] : List (Fin 3)).length : ℝ) = 4 := by norm_num
            dsimp [u] at hge; linarith
          exact hge'.trans hle_sum
        exact_mod_cast le_antisymm (by exact_mod_cast hcard_le) h3_le
      have hsub_supp : matrixSupport A ⊆ P' := by
        have heq_f : P'.filter (· ∈ matrixSupport A) = matrixSupport A :=
          Finset.eq_of_subset_of_card_le (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
            (by rw [hcard_eq, hsupp]; decide)
        intro p hp; rw [← heq_f, Finset.mem_filter] at hp; exact hp.1
      have hP_card : P'.card = 4 := card_mem_uAllPatternPlacements hP'_all
      have h02_mem : (0, 2) ∈ P' := (Finset.mem_union.mp hP').elim
        (fun h ↦ (mem_uPatternPlacementsAt_iff.mp h).2)
        (fun h ↦ (mem_uMinusPatternPlacementsAt_iff.mp h).2)
      have hP'_eq : P' = {(0, 0), (1, 1), (2, 2), (0, 2)} := by
        refine (Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) (by rw [hP_card]; decide)).symm
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hsub_supp (by rw [hsupp]; decide)
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hsub_supp (by rw [hsupp]; decide)
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hsub_supp (by rw [hsupp]; decide)
        rw [Finset.mem_singleton.mp hp]; exact h02_mem
      rcases Finset.mem_union.mp hP' with hU | hM
      · obtain ⟨P, ρ, κ, hP_pat, hP_im⟩ := mem_uPatternPlacements_iff.mp
          (mem_uPatternPlacementsAt_iff.mp hU).1
        have h02_im : (0, 2) ∈ (matrixSupport P).image (fun q ↦ (ρ q.1, κ q.2)) := by
          rw [← hP_im, hP'_eq]; decide
        have h22_im : (2, 2) ∈ (matrixSupport P).image (fun q ↦ (ρ q.1, κ q.2)) := by
          rw [← hP_im, hP'_eq]; decide
        obtain ⟨⟨r₁, c₁⟩, hr₁, hp₁⟩ := Finset.mem_image.mp h02_im
        obtain ⟨⟨r₂, c₂⟩, hr₂, hp₂⟩ := Finset.mem_image.mp h22_im
        have hc_eq : c₁ = c₂ :=
          κ.injective ((congrArg Prod.snd hp₁).trans (congrArg Prod.snd hp₂).symm)
        subst hc_eq
        have hr_eq : r₁ = r₂ := (hP_pat.existsUnique_row c₁).unique
          (mem_matrixSupport_iff.mp hr₁) (mem_matrixSupport_iff.mp hr₂)
        have h02_eq : (0 : Fin 3) = 2 :=
          (congrArg Prod.fst hp₁).symm.trans (by rw [hr_eq]; exact congrArg Prod.fst hp₂)
        exact absurd h02_eq (by decide)
      · obtain ⟨Q, ρ, κ, hQ_pat, hQ_im⟩ := mem_uMinusPatternPlacements_iff.mp
          (mem_uMinusPatternPlacementsAt_iff.mp hM).1
        have hdlc : distinctLetterCount u = 3 := distinctLetterCount_abca_nat
        have hρ_id : ∀ a : Fin (distinctLetterCount u), (ρ a).1 = a.1 := by
          have hinj : ∀ a b : Fin (distinctLetterCount u), a < b → (ρ a).1 < (ρ b).1 :=
            fun a b hab ↦ ρ.strictMono hab
          have h01 := hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
          have h12 := hinj ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
          have ha2 : (ρ ⟨2, by omega⟩).1 < 3 := (ρ ⟨2, by omega⟩).isLt
          intro a; rcases (by omega : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2) with h0 | h1 | h2
          · have ha' : a = ⟨0, by omega⟩ := Fin.ext h0; rw [ha']; omega
          · have ha' : a = ⟨1, by omega⟩ := Fin.ext h1; rw [ha']; omega
          · have ha' : a = ⟨2, by omega⟩ := Fin.ext h2; rw [ha']; omega
        obtain ⟨_, _, c, i_lo, i_hi, hlt_i, hcol, hother, rowOf, hrowOf, hiso⟩ :=
          isUMinusPattern_iff.mp hQ_pat
        have hκ_cols : ∀ t : Fin (u.length - 1), (κ t).1 ≤ 2 := fun t ↦ by
          have hex_i : ∃ i, Q i t = 1 := by
            by_cases htc : t = c
            · subst htc; exact ⟨i_lo, (hcol i_lo).mpr (Or.inl rfl)⟩
            · exact ⟨rowOf t, hrowOf t htc⟩
          obtain ⟨i, hi1⟩ := hex_i
          have him : (ρ i, κ t) ∈ P' := by
            rw [hQ_im]; exact Finset.mem_image.mpr ⟨(i, t), mem_matrixSupport_iff.mpr hi1, rfl⟩
          rw [hP'_eq] at him
          rcases Finset.mem_insert.mp him with h | h
          · have h' := congrArg Fin.val (Prod.ext_iff.mp h).2; dsimp at h'; omega
          rcases Finset.mem_insert.mp h with h | h
          · have h' := congrArg Fin.val (Prod.ext_iff.mp h).2; dsimp at h'; omega
          rcases Finset.mem_insert.mp h with h | h
          · have h' := congrArg Fin.val (Prod.ext_iff.mp h).2; dsimp at h'; omega
          · have h' := congrArg Fin.val (Prod.ext_iff.mp (Finset.mem_singleton.mp h)).2
            dsimp at h'; omega
        have hκ_id : ∀ t : Fin (u.length - 1), (κ t).1 = t.1 := by
          have hinj : ∀ a b : Fin (u.length - 1), a < b → (κ a).1 < (κ b).1 :=
            fun a b hab ↦ κ.strictMono hab
          have h0 := hinj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
          have h1 := hinj ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
          have h2 : (κ ⟨2, by decide⟩).1 ≤ 2 := hκ_cols ⟨2, by decide⟩
          intro t
          have htu : t.1 < 3 := t.isLt
          rcases (by omega : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2) with ht | ht | ht
          · have ht' : t = ⟨0, by decide⟩ := Fin.ext ht; rw [ht']; omega
          · have ht' : t = ⟨1, by decide⟩ := Fin.ext ht; rw [ht']; omega
          · have ht' : t = ⟨2, by decide⟩ := Fin.ext ht; rw [ht']; omega
        have hc2 : c.1 = 2 := by
          have h02_im : (0, 2) ∈ (matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2)) := by
            rw [← hQ_im, hP'_eq]; decide
          have h22_im : (2, 2) ∈ (matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2)) := by
            rw [← hQ_im, hP'_eq]; decide
          obtain ⟨⟨r₁, c₁⟩, hr₁, hp₁⟩ := Finset.mem_image.mp h02_im
          obtain ⟨⟨r₂, c₂⟩, hr₂, hp₂⟩ := Finset.mem_image.mp h22_im
          have hc₁2 : (κ c₁).1 = 2 := congrArg Fin.val (congrArg Prod.snd hp₁)
          have hc₂2 : (κ c₂).1 = 2 := congrArg Fin.val (congrArg Prod.snd hp₂)
          have hc₁_eq : c₁ = c₂ := κ.injective (Fin.ext (hc₁2.trans hc₂2.symm))
          subst hc₁_eq
          have hr₁₂ : r₁ ≠ r₂ := fun h ↦ by
            have h02 : (0 : Fin 3) = 2 := (congrArg Prod.fst hp₁).symm.trans
              (by rw [h]; exact congrArg Prod.fst hp₂)
            exact absurd h02 (by decide)
          by_contra hne_c
          have hsum_c : ∑ i, Q i c₁ = 1 :=
            hother c₁ (fun h ↦ hne_c (h ▸ (hκ_id c₁).symm.trans hc₁2))
          have hle2 : Q r₁ c₁ + Q r₂ c₁ ≤ ∑ i, Q i c₁ := by
            rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Q i c₁) (Finset.mem_univ r₁),
              ← Finset.add_sum_erase (Finset.univ.erase r₁) (fun i ↦ Q i c₁)
                (Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_univ r₂⟩)]; omega
          have hq1 : Q r₁ c₁ = 1 := mem_matrixSupport_iff.mp hr₁
          have hq2 : Q r₂ c₁ = 1 := mem_matrixSupport_iff.mp hr₂
          omega
        have hi_lo0 : i_lo.1 = 0 := by
          have him : (ρ i_lo, κ c) ∈ P' := by
            rw [hQ_im]; exact Finset.mem_image.mpr
              ⟨(i_lo, c), mem_matrixSupport_iff.mpr ((hcol i_lo).mpr (Or.inl rfl)), rfl⟩
          rw [hP'_eq] at him
          have hκc : (κ c).1 = 2 := (hκ_id c).trans hc2; have hρlo := hρ_id i_lo
          rcases Finset.mem_insert.mp him with h | h
          · exfalso; have hsnd := congrArg Fin.val (Prod.ext_iff.mp h).2; dsimp at hsnd; omega
          rcases Finset.mem_insert.mp h with h | h
          · exfalso; have hsnd := congrArg Fin.val (Prod.ext_iff.mp h).2; dsimp at hsnd; omega
          rcases Finset.mem_insert.mp h with h | h
          · have h2 := congrArg Fin.val (Prod.ext_iff.mp h).1; dsimp at h2
            have : i_lo.1 < i_hi.1 := hlt_i; have : i_hi.1 < 3 := by have := i_hi.isLt; omega
            omega
          · have h0 := congrArg Fin.val (Prod.ext_iff.mp (Finset.mem_singleton.mp h)).1
            dsimp at h0; omega
        have hrow0 : (rowOf ⟨0, by omega⟩).1 = 0 := by
          let c0 : Fin (u.length - 1) := ⟨0, by omega⟩
          have hc0_val : c0.1 = 0 := rfl
          have hne0 : c0 ≠ c := fun h ↦ by have := congrArg Fin.val h; rw [hc0_val] at this; omega
          have him : (ρ (rowOf c0), κ c0) ∈ P' := by
            rw [hQ_im]; exact Finset.mem_image.mpr
              ⟨(rowOf c0, c0), mem_matrixSupport_iff.mpr (hrowOf c0 hne0), rfl⟩
          rw [hP'_eq] at him
          have hκ0 : (κ c0).1 = 0 := (hκ_id c0).trans hc0_val
          have hρ0 : (ρ (rowOf c0)).1 = (rowOf c0).1 := hρ_id (rowOf c0)
          change (rowOf c0).1 = 0
          rcases Finset.mem_insert.mp him with h | h
          · have h0 := congrArg Fin.val (Prod.ext_iff.mp h).1; dsimp at h0; omega
          rcases Finset.mem_insert.mp h with h | h
          · exfalso; have hsnd := congrArg Fin.val (Prod.ext_iff.mp h).2; dsimp at hsnd; omega
          rcases Finset.mem_insert.mp h with h | h
          · exfalso; have hsnd := congrArg Fin.val (Prod.ext_iff.mp h).2; dsimp at hsnd; omega
          · exfalso
            have hsnd := congrArg Fin.val (Prod.ext_iff.mp (Finset.mem_singleton.mp h)).2
            dsimp at hsnd; omega
        have heq02 := (hiso.2 ⟨0, by decide⟩ ⟨2, by decide⟩).mpr (by
          simp only [Fin.getElem_fin, Fin.val_cast]
          rw [getElem_expandTwoRowColumn_lt c i_lo i_hi rowOf (by omega)]
          have h2_eq : (expandTwoRowColumn c i_lo i_hi rowOf)[2]'(by simp; omega) = i_lo := by
            have hc2' : c.1 = 2 := hc2; simp only [← hc2']
            exact getElem_expandTwoRowColumn_eq c i_lo i_hi rowOf
          rw [h2_eq]; exact Fin.ext (hrow0.trans hi_lo0.symm))
        dsimp [u] at heq02; exact absurd heq02 (by decide)
  rw [Finset.sum_eq_zero hy_zero] at hda02; linarith

private lemma abca_lp_cols_012 (x : Matrix (Fin 3) (Fin 4) ℝ)
    (hx01 : ∀ (i : Fin 3) (j : Fin 4), x i j = 0 ∨ x i j = 1)
    (hcol : ∀ j : Fin 4, ∑ i : Fin 3, x i j ≤ 1)
    (hleft : ∀ j : Fin 3, ∑ i : Fin 3, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin 3, x i ⟨j.1, by omega⟩)
    (hsp : ∀ (i : Fin 3) (j : Fin 4), ∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦
      j.1 ≤ t.1 ∧ t.1 < j.1 + distinctLetterCount ([0, 1, 2, 0] : List (Fin 3))), x i t ≤ 1)
    (hnontriv : ∀ i : ℕ, i < min 3 (distinctLetterCount ([0, 1, 2, 0] : List (Fin 3)) - 1) →
      ∃ (hin : i < 3) (hiN : i < 4), x ⟨i, hin⟩ ⟨i, hiN⟩ = 1)
    (hsum_lt4 : ∑ i : Fin 3, ∑ j : Fin 4, x i j < 4) :
    x 0 0 = 1 ∧ x 1 1 = 1 ∧ (∀ i : Fin 3, i ≠ 0 → x i 0 = 0) ∧
      (∀ i : Fin 3, i ≠ 1 → x i 1 = 0) ∧ x 0 2 = 0 ∧ x 1 2 = 0 ∧
      (∀ i : Fin 3, x i 3 = 0) ∧
      ∑ i : Fin 3, x i 0 = 1 ∧ ∑ i : Fin 3, x i 1 = 1 ∧ ∑ i : Fin 3, x i 3 = 0 := by
  have hmin : min 3 (distinctLetterCount ([0, 1, 2, 0] : List (Fin 3)) - 1) = 2 := by
    rw [distinctLetterCount_abca_nat]; rfl
  obtain ⟨_, _, hx00⟩ := hnontriv 0 (by omega)
  obtain ⟨_, _, hx11⟩ := hnontriv 1 (by omega)
  have hx00' : x 0 0 = 1 := by simpa using hx00
  have hx11' : x 1 1 = 1 := by simpa using hx11
  have hcol0_eq : ∀ i : Fin 3, i ≠ 0 → x i 0 = 0 := fun i hi ↦ by
    have hc := hcol 0; rw [Fin.sum_univ_three, hx00'] at hc
    rcases hx01 1 0 with h | h <;> rcases hx01 2 0 with h' | h' <;>
      fin_cases i <;> simp at hi ⊢ <;> linarith
  have hcol1_eq : ∀ i : Fin 3, i ≠ 1 → x i 1 = 0 := fun i hi ↦ by
    have hc := hcol 1; rw [Fin.sum_univ_three, hx11'] at hc
    rcases hx01 0 1 with h | h <;> rcases hx01 2 1 with h' | h' <;>
      fin_cases i <;> simp at hi ⊢ <;> linarith
  have hfilt012 : (Finset.univ.filter fun t : Fin 4 ↦
      (0 : Fin 4).1 ≤ t.1 ∧ t.1 < (0 : Fin 4).1 +
        distinctLetterCount ([0, 1, 2, 0] : List (Fin 3))) = {0, 1, 2} := by
    rw [distinctLetterCount_abca_nat]; ext t; fin_cases t <;> decide
  have hsum_012 : ∀ r : Fin 3,
      ∑ t ∈ ({0, 1, 2} : Finset (Fin 4)), x r t = x r 0 + x r 1 + x r 2 := fun r ↦ by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
  have hsp0 : x 0 2 = 0 := by
    have h0 := hsp 0 0
    rw [hfilt012, hsum_012 0, hx00', hcol1_eq 0 (by decide)] at h0
    rcases hx01 0 2 with h | h <;> linarith
  have hsp1 : x 1 2 = 0 := by
    have h1 := hsp 1 0
    rw [hfilt012, hsum_012 1, hcol0_eq 1 (by decide), hx11'] at h1
    rcases hx01 1 2 with h | h <;> linarith
  have hx_nn : ∀ i j, 0 ≤ x i j := fun i j ↦ by rcases hx01 i j with h | h <;> linarith
  have hcs0 : ∑ i : Fin 3, x i 0 = 1 := by
    rw [Fin.sum_univ_three, hx00', hcol0_eq 1 (by decide), hcol0_eq 2 (by decide)]; ring
  have hcs1 : ∑ i : Fin 3, x i 1 = 1 := by
    rw [Fin.sum_univ_three, hcol1_eq 0 (by decide), hx11', hcol1_eq 2 (by decide)]; ring
  have hcs3_le2 : ∑ i : Fin 3, x i 3 ≤ ∑ i : Fin 3, x i 2 := hleft 2
  have hcs3_val : ∑ i : Fin 3, x i 3 = 0 ∨ ∑ i : Fin 3, x i 3 = 1 := by
    have h0 := hx01 0 3; have h1 := hx01 1 3; have h2 := hx01 2 3
    have hc3 := hcol 3; rw [Fin.sum_univ_three] at hc3 ⊢
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; linarith
    · right; linarith
    · right; linarith
    · exfalso; linarith
    · right; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
  have hcs3 : ∑ i : Fin 3, x i 3 = 0 := by
    rcases hcs3_val with h | h
    · exact h
    · exfalso
      have hsum_exp : ∑ i : Fin 3, ∑ j : Fin 4, x i j =
          (∑ i : Fin 3, x i 0) + (∑ i : Fin 3, x i 1) +
            (∑ i : Fin 3, x i 2) + (∑ i : Fin 3, x i 3) := by
        rw [Finset.sum_comm (f := fun i j ↦ x i j)]; exact Fin.sum_univ_four _
      linarith
  have hx_col3 : ∀ i : Fin 3, x i 3 = 0 := fun i ↦ by
    have hc := hcs3; rw [Fin.sum_univ_three] at hc
    have hnn0 := hx_nn 0 3; have hnn1 := hx_nn 1 3; have hnn2 := hx_nn 2 3
    have hx03 : x 0 3 = 0 := by linarith
    have hx13 : x 1 3 = 0 := by linarith
    have hx23 : x 2 3 = 0 := by linarith
    fin_cases i
    · exact hx03
    · exact hx13
    · exact hx23
  exact ⟨hx00', hx11', hcol0_eq, hcol1_eq, hsp0, hsp1, hx_col3, hcs0, hcs1, hcs3⟩

private lemma abca_matrix_eq_012 (x : Matrix (Fin 3) (Fin 4) ℝ)
    (hx00 : x 0 0 = 1) (hx11 : x 1 1 = 1) (hx22 : x 2 2 = 1)
    (hcol0 : ∀ i : Fin 3, i ≠ 0 → x i 0 = 0) (hcol1 : ∀ i : Fin 3, i ≠ 1 → x i 1 = 0)
    (hx02 : x 0 2 = 0) (hx12 : x 1 2 = 0) (hcol3 : ∀ i : Fin 3, x i 3 = 0) :
    x = Matrix.of fun i j ↦ (seqToZeroOneMatrix 3 4 ([0, 1, 2] : List (Fin 3)) i j : ℝ) := by
  ext i j
  rw [Matrix.of_apply, seqToZeroOneMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hx00.trans (by norm_num) | exact hx11.trans (by norm_num)
    | exact hx22.trans (by norm_num) | exact hx02.trans (by norm_num)
    | exact hx12.trans (by norm_num) | exact (hcol0 _ (by decide)).trans (by norm_num)
    | exact (hcol1 _ (by decide)).trans (by norm_num) | exact (hcol3 _).trans (by norm_num)

/-- Counterexample to `\label{thm: linear program}` L989–992 (`eqn:changeone+above`..
`eqn:changeone-under`): for `u = abca` (`r = 3`), `n = 3`, and `N = 4`, the optimal word
`[0, 1, 2]` gives a solution to the repaired ILP `IsSatLPFeasible` with objective `3 = seqSat 3 u`,
yet fails the printed constraint L991 at `(0, 2)` for every choice of `y`. -/
theorem printedChangeOne_abca_counterexample_canonical :
    let u : List (Fin 3) := [0, 1, 2, 0]
    let x : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ (seqToZeroOneMatrix 3 4 ([0, 1, 2] : List (Fin 3)) i j : ℝ)
    seqSat 3 u = 3 ∧
      (∃ y : Finset (Fin 3 × Fin 4) → ℝ,
        IsSatLPFeasible u 3 4 x y ∧ ∑ i : Fin 3, ∑ j : Fin 4, x i j = 3) ∧
      (∀ y : Finset (Fin 3 × Fin 4) → ℝ, ¬ IsSatLPPrintedChangeOne u 3 4 x y) := by
  dsimp only
  refine ⟨seqSat_abca_three, ?_, printedChangeOne_abca_012_fails_at_02⟩
  obtain ⟨x', y', hLP', hsum'⟩ :=
    exists_isSatLPFeasible_sum_eq_seqSat (u := ([0, 1, 2, 0] : List (Fin 3))) (n := 3) (N := 4)
      (by rw [distinctLetterCount_abca_nat]; omega)
      (by rw [distinctLetterCount_abca_nat]; omega)
      (by rw [seqSat_abca_three]; omega)
  have hsum_3 : ∑ i : Fin 3, ∑ j : Fin 4, x' i j = 3 := by rw [hsum', seqSat_abca_three]; norm_num
  obtain ⟨hx01, _, _, _, _, _, _, _, _, hcol, hleft, hsp, hnontriv⟩ := isSatLPFeasible_iff.mp hLP'
  obtain ⟨hx00', hx11', hcol0_eq, hcol1_eq, hsp0, hsp1, hx_col3, hcs0, hcs1, hcs3⟩ :=
    abca_lp_cols_012 x' hx01 hcol hleft hsp hnontriv (by linarith)
  have hsum_exp : ∑ i : Fin 3, ∑ j : Fin 4, x' i j =
      (∑ i : Fin 3, x' i 0) + (∑ i : Fin 3, x' i 1) +
        (∑ i : Fin 3, x' i 2) + (∑ i : Fin 3, x' i 3) := by
    rw [Finset.sum_comm (f := fun i j ↦ x' i j)]; exact Fin.sum_univ_four _
  have hx22 : x' 2 2 = 1 := by
    rw [hsum_exp, hcs0, hcs1, hcs3, Fin.sum_univ_three, hsp0, hsp1] at hsum_3; linarith
  have hx_eq := abca_matrix_eq_012 x' hx00' hx11' hx22 hcol0_eq hcol1_eq hsp0 hsp1 hx_col3
  rw [hx_eq] at hLP' hsum_3
  exact ⟨y', hLP', hsum_3⟩

/-- Strict objective distortion under `IsSatLPPrintedChangeOne` (L989–992): for `u = abca`,
`n = 3`, and `N = 4`, every feasible solution of `IsSatLPPrintedChangeOne` has objective at least
`4 > 3 = seqSat 3 u`. -/
theorem printedChangeOne_abca_lower_bound :
    let u : List (Fin 3) := [0, 1, 2, 0]
    ∀ (x : Matrix (Fin 3) (Fin 4) ℝ) (y : Finset (Fin 3 × Fin 4) → ℝ),
      IsSatLPPrintedChangeOne u 3 4 x y →
        4 ≤ ∑ i : Fin 3, ∑ j : Fin 4, x i j := by
  dsimp only
  intro x y hLP
  by_contra hlt; push Not at hlt
  obtain ⟨hx01, hy01, _, hy_cond1, _, _, hcu, _, _, hcol, hleft, hsp, hnontriv⟩ :=
    isSatLPPrintedChangeOne_iff.mp hLP
  obtain ⟨hx00', hx11', hcol0_eq, hcol1_eq, hsp0, hsp1, hx_col3, hcs0, hcs1, hcs3⟩ :=
    abca_lp_cols_012 x hx01 hcol hleft hsp hnontriv hlt
  have hx_nn : ∀ i j, 0 ≤ x i j := fun i j ↦ by rcases hx01 i j with h | h <;> linarith
  have hsum_exp : ∑ i : Fin 3, ∑ j : Fin 4, x i j =
      (∑ i : Fin 3, x i 0) + (∑ i : Fin 3, x i 1) +
        (∑ i : Fin 3, x i 2) + (∑ i : Fin 3, x i 3) := by
    rw [Finset.sum_comm (f := fun i j ↦ x i j)]; exact Fin.sum_univ_four _
  rcases hx01 2 2 with hx22 | hx22
  · have hf_le : ∀ P' : Finset (Fin 3 × Fin 4), ∑ p ∈ P', x p.1 p.2 ≤ 2 := fun P' ↦ by
      calc ∑ p ∈ P', x p.1 p.2
          ≤ ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 4)), x p.1 p.2 :=
            Finset.sum_le_univ_sum_of_nonneg fun p ↦ hx_nn p.1 p.2
        _ = ∑ i : Fin 3, ∑ j : Fin 4, x i j := Fintype.sum_prod_type _
        _ = 2 := by rw [hsum_exp, hcs0, hcs1, hcs3, Fin.sum_univ_three, hsp0, hsp1, hx22]; ring
    have hy0 : ∀ P' ∈ uAllPatternPlacements ([0, 1, 2, 0] : List (Fin 3)) 3 4, y P' = 0 := by
      intro P' hP'
      rcases hy01 P' hP' with h0 | h1
      · exact h0
      · exfalso
        have hcond := hy_cond1 P' hP'
        rw [h1, mul_one, show ([0, 1, 2, 0] : List (Fin 3)).length = 4 from rfl] at hcond
        norm_num at hcond
        linarith [hf_le P']
    have hcu21 := hcu 2 1
    have hysum : ∑ P' ∈ uPatternPlacementsAt ([0, 1, 2, 0] : List (Fin 3)) 3 4 (2, 1) ∪
        uPlusPatternPlacementsAt ([0, 1, 2, 0] : List (Fin 3)) 3 4 (2, 1), y P' = 0 :=
      Finset.sum_eq_zero fun P' hP' ↦ hy0 P' ((Finset.mem_union.mp hP').elim
        (fun h ↦ mem_uAllPatternPlacements_iff.mpr (Or.inl (mem_uPatternPlacementsAt_iff.mp h).1))
        (fun h ↦ mem_uAllPatternPlacements_iff.mpr
          (Or.inr (Or.inl (mem_uPlusPatternPlacementsAt_iff.mp h).1))))
    have hsub1 : ∑ t ∈ Finset.univ.filter (· < (2 : Fin 3)), x t 1 = 1 := by
      have hfilt : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by
        ext t; fin_cases t <;> decide
      rw [hfilt, Finset.sum_pair (by decide), hcol1_eq 0 (by decide), hx11']; ring
    have hwin2 : ∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦
        ((1 : Fin 4).1 : ℤ) - (distinctLetterCount ([0, 1, 2, 0] : List (Fin 3)) : ℤ) + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ (1 : Fin 4).1 + distinctLetterCount ([0, 1, 2, 0] : List (Fin 3)) - 1),
        x 2 t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        fin_cases t
        · exact hcol0_eq 2 (by decide)
        · exact hcol1_eq 2 (by decide)
        · exact hx22
        · exact hx_col3 2
    rw [hysum, hsub1, hwin2] at hcu21
    linarith
  · rw [abca_matrix_eq_012 x hx00' hx11' hx22 hcol0_eq hcol1_eq hsp0 hsp1 hx_col3] at hLP
    exact printedChangeOne_abca_012_fails_at_02 y hLP

/-- Counterexample to `\label{thm: linear program}` L996 (`x_{i, i} = 1` for `i ∈ [r - 1]`) when
`r = 1`: for `u = [0, 0]`, `n = 1`, `N = 2`, the all-zero matrix `(x, y) = (0, 0)` is feasible in
`IsSatLPFeasible` with objective `0 < 1 = seqSat 1 [0, 0]`. -/
theorem nontrivial_r_eq_one_counterexample :
    let u : List (Fin 1) := [0, 0]
    distinctLetterCount u = 1 ∧
      seqSat 1 u = 1 ∧
      IsSatLPFeasible u 1 2 0 0 ∧
      ∑ i : Fin 1, ∑ j : Fin 2, (0 : Matrix (Fin 1) (Fin 2) ℝ) i j = 0 ∧
      ∑ i : Fin 1, ∑ j : Fin 2, (0 : Matrix (Fin 1) (Fin 2) ℝ) i j < (seqSat 1 u : ℝ) := by
  dsimp only
  have hdist : distinctLetterCount ([0, 0] : List (Fin 1)) = 1 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  have hsat1 : seqSat 1 ([0, 0] : List (Fin 1)) = 1 := by
    refine le_antisymm ?_ (le_seqSat_of_forall (by decide) fun s hs ↦ ?_)
    · refine seqSat_le_length_of_isSeqSaturated (s := ([0] : List (Fin 1))) ?_
      refine isSeqSaturated_univ_of_eq hdist ⟨isRSparse_one [0], fun i a ↦ ?_, by decide⟩
      fin_cases i <;> fin_cases a <;> decide
    · by_contra hlt; push Not at hlt
      have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs0
      have hr1 : IsRSparse (distinctLetterCount ([0, 0] : List (Fin 1)))
          (insertAt [] 0 (0 : Fin 1)) := by
        rw [hdist, insertAt_zero]; exact isRSparse_one [0]
      have hav1 : AvoidsSeq (insertAt [] 0 (0 : Fin 1)) ([0, 0] : List (Fin 1)) :=
        avoidsSeq_of_length_lt (by decide)
      exact (hs.1.2.2 0 0 trivial).elim (· hr1) hav1
  have hLP : IsSatLPFeasible ([0, 0] : List (Fin 1)) 1 2 0 0 := by
    rw [isSatLPFeasible_iff]
    refine ⟨fun _ _ ↦ Or.inl rfl, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
      fun _ _ ↦ by simp, fun i hi ↦ by rw [hdist] at hi; simp at hi⟩
  refine ⟨hdist, hsat1, hLP, by simp, ?_⟩
  rw [hsat1]; simp

/-- Counterexample to `\label{thm: linear program}` L996 (`x_{i, i} = 1` for `i ∈ [r - 1]`) when
`n < r - 1`: for `u = abca` (`r = 3`) and `n = 1`, `seqSat 1 u = 1` (witnessed by `[0]`), while
`n = 1 < 2 = r - 1` so `x_{i, i}` for `i ∈ [r - 1]` indexes out of bounds on `Fin n`. -/
theorem nontrivial_n_lt_r_sub_one_counterexample :
    let u : List (Fin 3) := [0, 1, 2, 0]
    distinctLetterCount u = 3 ∧
      1 < distinctLetterCount u - 1 ∧
      seqSat 1 u = 1 := by
  dsimp only
  have hdist : distinctLetterCount ([0, 1, 2, 0] : List (Fin 3)) = 3 := distinctLetterCount_abca_nat
  have hsat1 : seqSat 1 ([0, 1, 2, 0] : List (Fin 3)) = 1 := by
    refine le_antisymm ?_ (le_seqSat_of_forall (by decide) fun s hs ↦ ?_)
    · refine seqSat_le_length_of_isSeqSaturated (s := ([0] : List (Fin 1))) ?_
      refine isSeqSaturated_univ_of_eq hdist ⟨?_, fun i a ↦ ?_, avoidsSeq_of_length_lt (by decide)⟩
      · rw [isRSparse_iff_nodup_of_length_le (by decide)]; decide
      · left; fin_cases i <;> fin_cases a <;> decide
    · by_contra hlt; push Not at hlt
      have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs0
      have hsp1 : IsRSparse (distinctLetterCount ([0, 1, 2, 0] : List (Fin 3)))
          (insertAt [] 0 (0 : Fin 1)) := by
        rw [hdist, isRSparse_iff_nodup_of_length_le (by decide)]; decide
      have hav1 : AvoidsSeq (insertAt [] 0 (0 : Fin 1)) ([0, 1, 2, 0] : List (Fin 3)) :=
        avoidsSeq_of_length_lt (by decide)
      exact (hs.1.2.2 0 0 trivial).elim (· hsp1) hav1
  refine ⟨hdist, ?_, hsat1⟩
  rw [distinctLetterCount_abca_nat]; decide

/-! ### 4. Table 1 Discrepancies (`\label{tab: linear program}`, L1018–1050) -/

/-- Disproof of Table 1 row L1023 (`abab`, `n = 2`, printed `5` with `12321`):
`seqSat 2 abab = 3 ≠ 5` (witnessed by `[0, 1, 0]`), and the printed word `12321` uses `3` distinct
letters rather than `2`. -/
theorem table1_L1023_abab_two :
    let u : List (Fin 2) := [0, 1, 0, 1]
    seqSat 2 u = 3 ∧
      seqSat 2 u ≠ 5 ∧
      3 ≤ distinctLetterCount ([0, 1, 2, 1, 0] : List (Fin 3)) := by
  dsimp only
  have hdist : distinctLetterCount ([0, 1, 0, 1] : List (Fin 2)) = 2 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  have hsat_le : seqSat 2 ([0, 1, 0, 1] : List (Fin 2)) ≤ 3 := by
    refine seqSat_le_length_of_isSeqSaturated (s := ([0, 1, 0] : List (Fin 2))) ?_
    refine isSeqSaturated_univ_of_eq hdist ⟨?_, fun i a ↦ ?_, by decide⟩
    · decide
    · fin_cases i <;> fin_cases a <;> decide
  have hle_sat : 3 ≤ seqSat 2 ([0, 1, 0, 1] : List (Fin 2)) := by
    refine le_seqSat_of_forall (by decide) fun s hs ↦ ?_
    by_contra hlt; push Not at hlt
    have hsp : IsRSparse 2 s := by have := hs.1.1; rwa [hdist] at this
    rcases (by omega : s.length = 0 ∨ s.length = 1 ∨ s.length = 2) with hlen | hlen | hlen
    · obtain rfl := List.eq_nil_of_length_eq_zero hlen
      exact not_isSeqSaturated_univ_of_witness hdist 0 0 (by decide) (by decide) hs
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      let b : Fin 2 := 1 - a
      have hab : a ≠ b := by fin_cases a <;> decide
      let p : Fin ([a].length + 1) := Fin.last [a].length
      have hsp_ins : IsRSparse 2 (insertAt [a] p b) := by
        rw [insertAt_last, isRSparse_iff_nodup_of_length_le (by simp)]
        simp [hab]
      exact not_isSeqSaturated_univ_of_witness hdist p b hsp_ins
        (avoidsSeq_of_length_lt (by rw [insertAt_last]; simp)) hs
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
      have hab : a ≠ b := (isRSparse_iff_forall_lt.mp hsp) ⟨0, by simp⟩ ⟨1, by simp⟩
        (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)
      let p : Fin ([a, b].length + 1) := Fin.last [a, b].length
      have hsp_ins : IsRSparse 2 (insertAt [a, b] p a) := by
        rw [insertAt_last, isRSparse_two_iff_isChain]
        simp [List.isChain_cons_cons, hab, hab.symm]
      exact not_isSeqSaturated_univ_of_witness hdist p a hsp_ins
        (avoidsSeq_of_length_lt (by rw [insertAt_last]; simp)) hs
  have hsat3 : seqSat 2 ([0, 1, 0, 1] : List (Fin 2)) = 3 := le_antisymm hsat_le hle_sat
  refine ⟨hsat3, by omega, ?_⟩
  rw [distinctLetterCount_eq_toFinset_card]; decide

/-- Disproof of Table 1 row L1035 (`ababb`, `n = 3`, printed `1212313`): `[0, 1, 0, 1, 2, 0, 2]` is
not `ababb`-saturated over `Fin 3`, because inserting `2` at position `0` preserves `2`-sparsity
and avoids `ababb`. -/
theorem table1_L1035_ababb_not_saturated :
    ¬ IsSeqSaturated Set.univ ([0, 1, 0, 1, 1] : List (Fin 2))
      ([0, 1, 0, 1, 2, 0, 2] : List (Fin 3)) := by
  have hdist : distinctLetterCount ([0, 1, 0, 1, 1] : List (Fin 2)) = 2 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  refine not_isSeqSaturated_univ_of_witness hdist 0 (2 : Fin 3) ?_ ?_ <;> decide

/-- Disproof of Table 1 row L1041 (`ababa`, `n = 4`, printed `4` with `1234`): `[0, 1, 2, 3]` is
not `ababa`-saturated over `Fin 4`, and `5 ≤ seqSat 4 ababa`. -/
theorem table1_L1041_ababa_four :
    let u : List (Fin 2) := [0, 1, 0, 1, 0]
    ¬ IsSeqSaturated Set.univ u ([0, 1, 2, 3] : List (Fin 4)) ∧ 5 ≤ seqSat 4 u := by
  dsimp only
  have hdist : distinctLetterCount ([0, 1, 0, 1, 0] : List (Fin 2)) = 2 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  refine ⟨?_, ?_⟩
  · refine not_isSeqSaturated_univ_of_witness hdist (Fin.last 4) (0 : Fin 4) ?_ ?_ <;> decide
  · refine le_seqSat_of_forall (by decide) fun s hs ↦ ?_
    by_contra hlt; push Not at hlt
    have hsp : IsRSparse 2 s := hdist ▸ hs.1.1
    rcases (by omega : s.length = 0 ∨ (1 ≤ s.length ∧ s.length ≤ 3) ∨ s.length = 4)
      with h0 | ⟨h1, h3⟩ | h4
    · obtain rfl := List.eq_nil_of_length_eq_zero h0
      exact not_isSeqSaturated_univ_of_witness hdist 0 (0 : Fin 4) (by decide)
        (avoidsSeq_of_length_lt (by decide)) hs
    · let last := s[s.length - 1]'(by omega)
      let a : Fin 4 := if last = 0 then 1 else 0
      have ha_ne : a ≠ last := by
        dsimp [a]; split_ifs with h
        · simp [h]
        · exact Ne.symm h
      have hsp_app : IsRSparse (distinctLetterCount ([0, 1, 0, 1, 0] : List (Fin 2)))
          (insertAt s (Fin.last s.length) a) := by
        rw [hdist, insertAt_last, isRSparse_iff_forall_lt]
        intro i j hij hdiff heq
        have hj_lt : j.1 < s.length + 1 := by simpa using j.isLt
        by_cases hj : j.1 < s.length
        · have hi : i.1 < s.length := lt_trans hij hj
          rw [Fin.getElem_fin, Fin.getElem_fin, List.getElem_append_left hi,
            List.getElem_append_left hj] at heq
          exact (isRSparse_iff_forall_lt.mp hsp) ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij hdiff heq
        · have hj_eq : j.1 = s.length := by omega
          have hi_eq : i.1 = s.length - 1 := by
            have : i.1 < j.1 := hij; have : j.1 - i.1 < 2 := hdiff; omega
          rw [Fin.getElem_fin, Fin.getElem_fin, List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)] at heq
          simp only [hj_eq, Nat.sub_self, List.getElem_singleton] at heq
          have hlast_eq : s[i.1]'(by omega) = last := by dsimp [last]; congr 1
          exact ha_ne (heq.symm.trans hlast_eq)
      have hav_app :
          AvoidsSeq (insertAt s (Fin.last s.length) a) ([0, 1, 0, 1, 0] : List (Fin 2)) :=
        avoidsSeq_of_length_lt (by rw [length_insertAt]; dsimp; omega)
      exact (hs.1.2.2 (Fin.last s.length) a trivial).elim (· hsp_app) hav_app
    · have h01 : s[0]'(by omega) ≠ s[1]'(by omega) :=
        (isRSparse_iff_forall_lt.mp hsp) ⟨0, by omega⟩ ⟨1, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)
      let S₃ : Finset (Fin 4) := {s[0]'(by omega), s[1]'(by omega), s[3]'(by omega)}
      have hS₃_card : S₃.card < Fintype.card (Fin 4) := by
        calc S₃.card ≤ 3 := Finset.card_le_three
          _ < Fintype.card (Fin 4) := by simp
      have hS₃_ne : S₃ ≠ Finset.univ := fun h ↦ by rw [h, Finset.card_univ] at hS₃_card; omega
      obtain ⟨a, ha_not⟩ : ∃ a : Fin 4, a ∉ S₃ := by
        by_contra hall; push Not at hall
        exact hS₃_ne (Finset.eq_univ_iff_forall.mpr hall)
      have ha0 : a ≠ s[0]'(by omega) := fun h ↦ ha_not (by simp [S₃, h])
      have ha1 : a ≠ s[1]'(by omega) := fun h ↦ ha_not (by simp [S₃, h])
      have ha3 : a ≠ s[3]'(by omega) := fun h ↦ ha_not (by simp [S₃, h])
      have hsp_app : IsRSparse (distinctLetterCount ([0, 1, 0, 1, 0] : List (Fin 2)))
          (insertAt s (Fin.last s.length) a) := by
        rw [hdist, insertAt_last, isRSparse_iff_forall_lt]
        intro i j hij hdiff heq
        have hj_lt : j.1 < s.length + 1 := by simpa using j.isLt
        by_cases hj : j.1 < s.length
        · have hi : i.1 < s.length := lt_trans hij hj
          rw [Fin.getElem_fin, Fin.getElem_fin, List.getElem_append_left hi,
            List.getElem_append_left hj] at heq
          exact (isRSparse_iff_forall_lt.mp hsp) ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij hdiff heq
        · have hj_eq : j.1 = s.length := by omega
          have hi_eq : i.1 = 3 := by have : i.1 < j.1 := hij; have : j.1 - i.1 < 2 := hdiff; omega
          rw [Fin.getElem_fin, Fin.getElem_fin, List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)] at heq
          simp only [hj_eq, h4, Nat.sub_self, List.getElem_singleton] at heq
          have hs3_eq : s[i.1]'(by omega) = s[3]'(by omega) := by congr 1
          exact ha3 (heq.symm.trans hs3_eq)
      have hav_app :
          AvoidsSeq (insertAt s (Fin.last s.length) a) ([0, 1, 0, 1, 0] : List (Fin 2)) := by
        rw [insertAt_last]
        intro hcont
        obtain ⟨v, hv_sub, hiso⟩ := hcont
        have hv_len : v.length = (s ++ [a]).length := by
          rw [← hiso.length_eq, List.length_append, List.length_singleton, h4]; decide
        have hv_eq : v = s ++ [a] := hv_sub.eq_of_length hv_len
        have hsub_fin : ({s[0]'(by omega), s[1]'(by omega), a} : Finset (Fin 4)) ⊆
            (s ++ [a]).toFinset := fun x hx ↦ by
          rw [List.mem_toFinset, List.mem_append, List.mem_singleton]
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Or.inl (List.getElem_mem _)
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Or.inl (List.getElem_mem _)
          · rw [Finset.mem_singleton.mp hx]; exact Or.inr rfl
        have hcard3 : 3 ≤ (s ++ [a]).toFinset.card := by
          have h3 : ({s[0]'(by omega), s[1]'(by omega), a} : Finset (Fin 4)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h01, ha0.symm]), Finset.card_pair ha1.symm]
          exact h3 ▸ Finset.card_le_card hsub_fin
        have hdc : distinctLetterCount (s ++ [a]) = 2 := by
          rw [← hv_eq, ← hiso.distinctLetterCount_eq, hdist]
        rw [distinctLetterCount_eq_toFinset_card] at hdc
        omega
      exact (hs.1.2.2 (Fin.last s.length) a trivial).elim (· hsp_app) hav_app

/-- Disproof of Table 1 row L1043 (`abcb`, `n = 3`, printed `3` with `1231`): the printed witness
`[0, 1, 2, 0]` has length `4 ≠ 3`, and `seqSat 3 [0, 1, 2, 1] = 4 ≠ 3`. -/
theorem table1_L1043_abcb_three :
    ([0, 1, 2, 0] : List (Fin 3)).length = 4 ∧
      seqSat 3 ([0, 1, 2, 1] : List (Fin 3)) = 4 ∧
      seqSat 3 ([0, 1, 2, 1] : List (Fin 3)) ≠ 3 := by
  have hdist : distinctLetterCount ([0, 1, 2, 1] : List (Fin 3)) = 3 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  have hsat : seqSat 3 ([0, 1, 2, 1] : List (Fin 3)) =
      greedyCyclicLength ([0, 1, 2, 1] : List (Fin 3)) := by
    have h := seqSat_distinctLetterCount_eq ([0, 1, 2, 1] : List (Fin 3))
    rwa [hdist] at h
  have hge4 : 4 ≤ greedyCyclicLength ([0, 1, 2, 1] : List (Fin 3)) := by
    rw [← avoidsSeq_cyclicWordNat_iff (by decide) 4, hdist, cyclicWordNat_def]
    decide
  have hlt5 : ¬ 5 ≤ greedyCyclicLength ([0, 1, 2, 1] : List (Fin 3)) := by
    rw [← avoidsSeq_cyclicWordNat_iff (by decide) 5, hdist, cyclicWordNat_def]
    decide
  have hsat4 : seqSat 3 ([0, 1, 2, 1] : List (Fin 3)) = 4 := by omega
  exact ⟨rfl, hsat4, by omega⟩

/-- Disproof of Table 1 row L1049 (`abcba`, `n = 3`, printed `3` with `1231`): `[0, 1, 2, 0]` is
not `abcba`-saturated over `Fin 3`, and `6 ≤ seqSat 3 abcba`. -/
theorem table1_L1049_abcba_three :
    let u : List (Fin 3) := [0, 1, 2, 1, 0]
    ¬ IsSeqSaturated Set.univ u ([0, 1, 2, 0] : List (Fin 3)) ∧ 6 ≤ seqSat 3 u := by
  dsimp only
  have hdist : distinctLetterCount ([0, 1, 2, 1, 0] : List (Fin 3)) = 3 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  refine ⟨?_, ?_⟩
  · refine not_isSeqSaturated_univ_of_witness hdist (Fin.last 4) (1 : Fin 3) ?_ ?_ <;> decide
  · have hsat : seqSat 3 ([0, 1, 2, 1, 0] : List (Fin 3)) =
        greedyCyclicLength ([0, 1, 2, 1, 0] : List (Fin 3)) := by
      have h := seqSat_distinctLetterCount_eq ([0, 1, 2, 1, 0] : List (Fin 3))
      rwa [hdist] at h
    have hge6 : 6 ≤ greedyCyclicLength ([0, 1, 2, 1, 0] : List (Fin 3)) := by
      rw [← avoidsSeq_cyclicWordNat_iff (by decide) 6, hdist, cyclicWordNat_def]
      decide
    omega

/-- Disproof of Table 1 row L1050 (`abcba`, `n = 4`, printed `5` with `12341`): `[0, 1, 2, 3, 0]`
is not `abcba`-saturated over `Fin 4` because inserting `1` at position `5` preserves
`3`-sparsity and avoids `abcba`. -/
theorem table1_L1050_abcba_four :
    ¬ IsSeqSaturated Set.univ ([0, 1, 2, 1, 0] : List (Fin 3))
      ([0, 1, 2, 3, 0] : List (Fin 4)) := by
  have hdist : distinctLetterCount ([0, 1, 2, 1, 0] : List (Fin 3)) = 3 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  refine not_isSeqSaturated_univ_of_witness hdist (Fin.last 5) (1 : Fin 4) ?_ ?_ <;> decide

/-- Verification of representative true rows of Table 1 (`aba` for `n = 2, 3, 4` and `abca` for
`n = 3`). -/
theorem table1_representative_true_rows :
    seqSat 2 ([0, 1, 0] : List (Fin 2)) = 2 ∧
      seqSat 3 ([0, 1, 0] : List (Fin 2)) = 3 ∧
      seqSat 4 ([0, 1, 0] : List (Fin 2)) = 4 ∧
      seqSat 3 ([0, 1, 2, 0] : List (Fin 3)) = 3 := by
  have hsat4 : seqSat 4 ([0, 1, 0] : List (Fin 2)) = 4 := by
    refine le_antisymm ?_ (le_seqSat_aba 4)
    refine seqSat_le_length_of_isSeqSaturated (s := ([0, 1, 2, 3] : List (Fin 4))) ?_
    refine isSeqSaturated_univ_of_eq distinctLetterCount_aba_nat ⟨?_, fun i a ↦ ?_, by decide⟩
    · decide
    · fin_cases i <;> fin_cases a <;> decide
  exact ⟨seqSat_aba_two, seqSat_aba_three, hsat4, seqSat_abca_three⟩

end Papers.arxiv_2512_17683
