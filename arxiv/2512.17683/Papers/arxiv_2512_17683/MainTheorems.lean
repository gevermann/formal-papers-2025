module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Upper Bounds for Sequence
   Saturation", arXiv:2512.17683, https://arxiv.org/abs/2512.17683. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17683.Algorithm
public import Papers.arxiv_2512_17683.FiniteBlockConstructions
public import Papers.arxiv_2512_17683.ThreeLetterAvoidance

import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Saturation Theorems, Generalized Alternations, and Example Families

Formalization of the explicit $(abc)^t$-saturated sequence construction (Section 3.1), the
linear saturation proposition for generalized alternations $abcabc\dots$, the concrete and
infinite example families (`\begin{exam}`), and the unified
main theorem in Shihan Kanungo, *Upper Bounds for Sequence Saturation*
(`arXiv:2512.17683`).

## Main declarations

* `Papers.arxiv_2512_17683.seqAbcRep`, `Papers.arxiv_2512_17683.isSeqSaturated_seqAbcRep`:
  explicit $(abc)^t$-saturated sequence $(12n)^{t-1} \dots (123)^{t-1} 12$ of length
  $3(t - 1)(n - 2) + 2$ for $t \ge 2$ and $n \ge 2$.
* `Papers.arxiv_2512_17683.seqSat_patternAbcacbcabca_isBigO`,
  `Papers.arxiv_2512_17683.seqSat_patternAbcbabcabc_isBigO`,
  `Papers.arxiv_2512_17683.seqSat_patternAbcbcbacbabcabcabc_isBigO`,
  `Papers.arxiv_2512_17683.seqSat_cyclicWord_three_mul_add_isBigO`,
  `Papers.arxiv_2512_17683.seqSat_prefix_append_cyclicWord_isBigO`: linear saturation bounds
  for all concrete patterns and parameterized families in `\begin{exam}`.
* `Papers.arxiv_2512_17683.seqSat_cyclicWord_isBigO`,
  `Papers.arxiv_2512_17683.seqSat_cyclicWordNat_isBigO`: linear saturation
  $\mathrm{Sat}(n, abcabc\dots) = O(n)$ for all lengths $k \in \mathbb{N}$.
* `Papers.arxiv_2512_17683.seqSat_isBigO_main_cases`: unified main theorem combining cases
  (1), (2), and (3).

## Source correspondence

* `kanungo-paper.tex` (`\label{thm: main}`, Section 3.1, `\begin{exam}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17683

open Combinatorics.SequenceSaturation
open scoped List

/-! ### 1. Explicit Section 3.1 Family for `(abc)^t` (`L473-475`) -/

/-- Auxiliary descending block concatenation `(0,1,m+1)^{t-1} ... (0,1,2)^{t-1} (0,1)`. -/
def seqAbcRepAux (t n : ℕ) (hn : 2 ≤ n) : ℕ → List (Fin n)
  | 0 => [⟨0, by omega⟩, ⟨1, by omega⟩]
  | m + 1 =>
    (List.replicate (t - 1) [⟨0, by omega⟩, ⟨1, by omega⟩,
      ⟨min (m + 2) (n - 1), by omega⟩]).flatten ++ seqAbcRepAux t n hn m

/-- Explicit `(abc)^t`-saturated sequence `(0,1,n-1)^{t-1} ... (0,1,2)^{t-1} (0,1)` over `Fin n`
for `n ≥ 2` (1-indexed `(12n)^{t-1} ... (123)^{t-1} 12` in Section 3.1). -/
def seqAbcRep (t n : ℕ) : List (Fin n) :=
  if hn : 2 ≤ n then seqAbcRepAux t n hn (n - 2) else []

theorem length_seqAbcRepAux (t n : ℕ) (hn : 2 ≤ n) (m : ℕ) :
    (seqAbcRepAux t n hn m).length = 3 * (t - 1) * m + 2 := by
  induction m with
  | zero => simp [seqAbcRepAux]
  | succ m ih =>
    simp [seqAbcRepAux, List.length_flatten, List.map_replicate, List.sum_replicate, ih]
    ring

/-- Exact length `3 * (t - 1) * (n - 2) + 2` of `seqAbcRep t n` for `n ≥ 2`. -/
theorem length_seqAbcRep (t n : ℕ) (hn : 2 ≤ n) :
    (seqAbcRep t n).length = 3 * (t - 1) * (n - 2) + 2 := by
  simp [seqAbcRep, hn, length_seqAbcRepAux]

private lemma getElem_eq_of_eq {α : Type*} {a b : List α} (h : a = b)
    {i : ℕ} (ha : i < a.length) (hb : i < b.length) : a[i]'ha = b[i]'hb := by
  subst h; rfl

private lemma getElem_congr_idx {α : Type*} {s : List α} {i j : ℕ} (h : i = j)
    (hi : i < s.length) (hj : j < s.length) : s[i]'hi = s[j]'hj := by
  subst h; rfl

private lemma length_flatten_replicate_triple {α : Type*} (k : ℕ) (a b c : α) :
    ((List.replicate k [a, b, c]).flatten).length = 3 * k := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate, Nat.mul_comm]

private lemma getElem_flatten_replicate_triple {α : Type*} (k i : ℕ) (a b c : α)
    (hi : i < ((List.replicate k [a, b, c]).flatten).length) :
    ((List.replicate k [a, b, c]).flatten)[i]'hi =
      if i % 3 = 0 then a else if i % 3 = 1 then b else c := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    have hdef : (List.replicate (k + 1) [a, b, c]).flatten =
        [a, b, c] ++ (List.replicate k [a, b, c]).flatten := by
      rw [List.replicate_succ, List.flatten_cons]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi3
    · rw [getElem_eq_of_eq hdef hi (by rw [← hdef]; exact hi)]; rfl
    · rw [getElem_eq_of_eq hdef hi (by rw [← hdef]; exact hi)]; rfl
    · rw [getElem_eq_of_eq hdef hi (by rw [← hdef]; exact hi)]; rfl
    · have hlt : i - 3 < ((List.replicate k [a, b, c]).flatten).length := by
        have := hi; rw [length_flatten_replicate_triple] at this ⊢; omega
      have hget : ([a, b, c] ++ (List.replicate k [a, b, c]).flatten)[i]'(hdef ▸ hi) =
          ((List.replicate k [a, b, c]).flatten)[i - 3]'hlt :=
        List.getElem_append_right (by simp; omega)
      rw [getElem_eq_of_eq hdef hi (hdef ▸ hi), hget, ih (i - 3) hlt]
      simp [show (i - 3) % 3 = i % 3 by omega]

private lemma seqAbcRepAux_mod_three (t n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n - 2) (i : ℕ)
    (hi : i < (seqAbcRepAux t n hn m).length) :
    (i % 3 = 0 → ((seqAbcRepAux t n hn m)[i]'hi).1 = 0) ∧
    (i % 3 = 1 → ((seqAbcRepAux t n hn m)[i]'hi).1 = 1) ∧
    (i % 3 = 2 → 2 ≤ ((seqAbcRepAux t n hn m)[i]'hi).1) := by
  induction m generalizing i with
  | zero =>
    have hi2 : i < 2 := by simpa [seqAbcRepAux] using hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp [seqAbcRepAux] at h ⊢
  | succ m ih =>
    let B : List (Fin n) := (List.replicate (t - 1) [(⟨0, by omega⟩ : Fin n),
      (⟨1, by omega⟩ : Fin n), (⟨min (m + 2) (n - 1), by omega⟩ : Fin n)]).flatten
    have hB_len : B.length = 3 * (t - 1) := length_flatten_replicate_triple _ _ _ _
    have hdef : seqAbcRepAux t n hn (m + 1) = B ++ seqAbcRepAux t n hn m := rfl
    by_cases hiB : i < B.length
    · have heq : (seqAbcRepAux t n hn (m + 1))[i]'hi = B[i]'hiB :=
        (getElem_eq_of_eq hdef hi (hdef ▸ hi)).trans (List.getElem_append_left hiB)
      have hg := getElem_flatten_replicate_triple (t - 1) i
        (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨min (m + 2) (n - 1), by omega⟩ hiB
      change B[i]'hiB = _ at hg
      rw [heq, hg]
      refine ⟨fun h ↦ by simp [h], fun h ↦ by simp [h], fun h ↦ ?_⟩
      rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with hi3 | hi3 | hi3 <;>
        simp [hi3, Nat.le_min] <;> omega
    · have hge : B.length ≤ i := Nat.le_of_not_lt hiB
      have hi_rest : i - B.length < (seqAbcRepAux t n hn m).length := by
        have := hi; rw [hdef, List.length_append] at this; omega
      have heq : (seqAbcRepAux t n hn (m + 1))[i]'hi =
          (seqAbcRepAux t n hn m)[i - B.length]'hi_rest :=
        (getElem_eq_of_eq hdef hi (hdef ▸ hi)).trans (List.getElem_append_right hge)
      have hmod : (i - B.length) % 3 = i % 3 := by omega
      obtain ⟨h0, h1, h2⟩ := ih (by omega) (i - B.length) hi_rest
      rw [heq, ← hmod]; exact ⟨h0, h1, h2⟩

private lemma count_seqAbcRepAux_of_two_le (t n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n - 2)
    {x : Fin n} (hx : 2 ≤ x.1) :
    (seqAbcRepAux t n hn m).count x = if x.1 < m + 2 then t - 1 else 0 := by
  induction m with
  | zero =>
    have h0 : (⟨0, by omega⟩ : Fin n) ≠ x := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have h1 : (⟨1, by omega⟩ : Fin n) ≠ x := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp [seqAbcRepAux, h0, h1, show ¬ x.1 < 2 by omega]
  | succ m ih =>
    rw [seqAbcRepAux, List.count_append, ih (by omega), List.count_flatten,
      List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hmin : min (m + 2) (n - 1) = m + 2 := Nat.min_eq_left (by omega)
    have h0' : ((⟨0, by omega⟩ : Fin n) == x) = false :=
      beq_false_of_ne fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
    have h1' : ((⟨1, by omega⟩ : Fin n) == x) = false :=
      beq_false_of_ne fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
    have hc_triple : ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨min (m + 2) (n - 1), by omega⟩] :
        List (Fin n)).count x = if x.1 = m + 2 then 1 else 0 := by
      simp only [List.count_cons, List.count_nil, h0', h1']
      by_cases hxm : x.1 = m + 2
      · have heq : ((⟨min (m + 2) (n - 1), by omega⟩ : Fin n) == x) = true :=
          beq_iff_eq.mpr (Fin.ext (by dsimp only; omega))
        simp [heq, hxm]
      · have hne : ((⟨min (m + 2) (n - 1), by omega⟩ : Fin n) == x) = false :=
          beq_false_of_ne fun h ↦ hxm (by have := congrArg Fin.val h; dsimp only at this; omega)
        simp [hne, hxm]
    rw [hc_triple]
    split_ifs <;> omega

private lemma split_seqAbcRepAux (t n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n - 2)
    {x : Fin n} (hx : 2 ≤ x.1) (hxm : x.1 < m + 2) :
    ∃ P Q : List (Fin n),
      seqAbcRepAux t n hn m =
        P ++ (List.replicate (t - 1) [⟨0, by omega⟩, ⟨1, by omega⟩, x]).flatten ++ Q ∧
      ∃ (hq : 2 ≤ Q.length), Q[0]'(by omega) = ⟨0, by omega⟩ ∧
        Q[1]'(by omega) = ⟨1, by omega⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hmin : min (m + 2) (n - 1) = m + 2 := Nat.min_eq_left (by omega)
    by_cases hxeq : x.1 = m + 2
    · have hx_eq : (⟨min (m + 2) (n - 1), by omega⟩ : Fin n) = x :=
        Fin.ext (by dsimp only; omega)
      refine ⟨[], seqAbcRepAux t n hn m, by simp [seqAbcRepAux, hx_eq], ?_⟩
      have hlen : 2 ≤ (seqAbcRepAux t n hn m).length := by rw [length_seqAbcRepAux]; omega
      have h0 : ((seqAbcRepAux t n hn m)[0]'(by omega)).1 = 0 :=
        (seqAbcRepAux_mod_three t n hn m (by omega) 0 (by omega)).1 rfl
      have h1 : ((seqAbcRepAux t n hn m)[1]'(by omega)).1 = 1 :=
        (seqAbcRepAux_mod_three t n hn m (by omega) 1 (by omega)).2.1 rfl
      exact ⟨hlen, Fin.ext h0, Fin.ext h1⟩
    · obtain ⟨P, Q, hsplit, hq, hq0, hq1⟩ := ih (by omega) (by omega)
      let head : List (Fin n) := (List.replicate (t - 1) [(⟨0, by omega⟩ : Fin n),
        (⟨1, by omega⟩ : Fin n), (⟨min (m + 2) (n - 1), by omega⟩ : Fin n)]).flatten
      refine ⟨head ++ P, Q, ?_, hq, hq0, hq1⟩
      change head ++ seqAbcRepAux t n hn m = _
      rw [hsplit, List.append_assoc, List.append_assoc, List.append_assoc]

private lemma flatten_replicate_cyclic_front {α : Type*} (a b c : α) :
    ∀ k : ℕ, [c] ++ (List.replicate k [a, b, c]).flatten ++ [a, b] =
      (List.replicate (k + 1) [c, a, b]).flatten
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc]
    calc [c] ++ ([a, b, c] ++ ((List.replicate k [a, b, c]).flatten ++ [a, b]))
        = [c, a, b] ++ ([c] ++ (List.replicate k [a, b, c]).flatten ++ [a, b]) := by
          simp
      _ = [c, a, b] ++ (List.replicate (k + 1) [c, a, b]).flatten := by
          rw [flatten_replicate_cyclic_front a b c k]
      _ = (List.replicate (k + 1 + 1) [c, a, b]).flatten := by
          conv_rhs => rw [List.replicate_succ, List.flatten_cons]

private lemma flatten_replicate_cyclic_back {α : Type*} (a b c : α) (k : ℕ) :
    (List.replicate k [a, b, c]).flatten ++ [a, b, c] =
      (List.replicate (k + 1) [a, b, c]).flatten := by
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]

private lemma isSeqIso_flatten_replicate_triple {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : ℕ) :
    IsSeqIso (cyclicWord 3 (3 * t)) ((List.replicate t [a, b, c]).flatten) := by
  let f : Fin 3 → α := fun i ↦ if i = 0 then a else if i = 1 then b else c
  have hf : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  have hmap : (cyclicWord 3 (3 * t)).map f = (List.replicate t [a, b, c]).flatten := by
    refine List.ext_getElem (by
        rw [List.length_map, length_cyclicWord, length_flatten_replicate_triple]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_map, getElem_cyclicWord, getElem_flatten_replicate_triple t i a b c hi₂]
    have hlt3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h
    · have h0 : (⟨i % 3, hlt3⟩ : Fin 3) = 0 := Fin.ext h
      simp [f, h]
    · have h1 : (⟨i % 3, hlt3⟩ : Fin 3) = 1 := Fin.ext h
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      simp [f, h10, h]
    · have h2 : (⟨i % 3, hlt3⟩ : Fin 3) = 2 := Fin.ext h
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp [f, h20, h21, h]
  exact hmap ▸ isSeqIso_map_of_injective hf _

private lemma not_isRSparse_three_insertAt_of_eq {n : ℕ} {s : List (Fin n)}
    (i : Fin (s.length + 1)) (x : Fin n) {p : ℕ} (hp : p < s.length) (hsp : s[p]'hp = x)
    (hclose : (p < i.1 ∧ i.1 ≤ p + 2) ∨ (i.1 ≤ p ∧ p ≤ i.1 + 1)) :
    ¬ IsRSparse 3 (insertAt s i x) := by
  rw [isRSparse_iff_forall_lt]
  intro hsp3
  have hlen : (insertAt s i x).length = s.length + 1 := length_insertAt s i x
  have htake : (s.take i.1).length = i.1 := List.length_take_of_le (by have := i.isLt; omega)
  have hins_def : insertAt s i x = s.take i.1 ++ x :: s.drop i.1 := insertAt_def s i x
  have hself : (insertAt s i x)[i.1]'(by omega) = x := by
    refine (getElem_eq_of_eq hins_def (by omega) (by simp; omega)).trans ?_
    rw [List.getElem_append_right (by omega), getElem_congr_idx (by rw [htake]; omega) _
      (by simp : 0 < (x :: s.drop i.1).length)]
    rfl
  rcases hclose with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hleft : (insertAt s i x)[p]'(by omega) = x := by
      refine (getElem_eq_of_eq hins_def (by omega) (by simp; omega)).trans ?_
      rw [List.getElem_append_left (by omega), List.getElem_take]
      exact hsp
    exact hsp3 ⟨p, by omega⟩ ⟨i.1, by omega⟩ (Fin.mk_lt_mk.mpr h1) (by dsimp; omega)
      (hleft.trans hself.symm)
  · have hright : (insertAt s i x)[p + 1]'(by omega) = x := by
      refine (getElem_eq_of_eq hins_def (by omega) (by simp; omega)).trans ?_
      rw [List.getElem_append_right (by omega), getElem_congr_idx (by rw [htake]) _
        (by simp; omega)]
      have hidx : p + 1 - i.1 = (p - i.1) + 1 := by omega
      rw [getElem_congr_idx hidx _ (by simp; omega), List.getElem_cons_succ, List.getElem_drop]
      exact (getElem_congr_idx (by omega) _ hp).trans hsp
    exact hsp3 ⟨i.1, by omega⟩ ⟨p + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega)
      (hself.trans hright.symm)

private lemma count_cyclicWord_three_mul (t : ℕ) (a : Fin 3) :
    (cyclicWord 3 (3 * t)).count a = t := by
  have hcw : cyclicWord 3 (3 * t) = (List.replicate t [(0 : Fin 3), 1, 2]).flatten := by
    refine List.ext_getElem (by
        rw [length_cyclicWord, length_flatten_replicate_triple]) fun i hi1 hi2 ↦ ?_
    rw [getElem_cyclicWord, getElem_flatten_replicate_triple t i 0 1 2 hi2]
    rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
  rw [hcw, List.count_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  fin_cases a <;> simp

private lemma count_eq_card_filter {γ : Type*} [DecidableEq γ] (w : List γ) (a : γ) :
    w.count a = (Finset.univ.filter fun k : Fin w.length ↦ w[k] = a).card := by
  have hmap : w = (List.finRange w.length).map fun k ↦ w[k] := by
    refine List.ext_getElem (by simp) fun m hm1 hm2 ↦ ?_; simp
  conv_lhs => rw [hmap, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange w.length).filter _)]
  congr 1; ext k; simp

private lemma count_eq_of_isSeqIso {α β : Type*} [DecidableEq α] [DecidableEq β]
    {u : List α} {v : List β} (hiso : IsSeqIso u v) (i : Fin u.length) :
    u.count u[i] = v.count v[i.cast hiso.length_eq] := by
  have hlen := hiso.length_eq
  rw [count_eq_card_filter u u[i], count_eq_card_filter v v[i.cast hlen]]
  refine Finset.card_equiv (finCongr hlen) fun j ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply]
  exact hiso.2 j i

/-- For all `t ≥ 2` and `n ≥ 2`, `seqAbcRep t n` is `(abc)^t`-saturated over `Fin n`. -/
theorem isSeqSaturated_seqAbcRep {t n : ℕ} (ht : 2 ≤ t) (hn : 2 ≤ n) :
    IsSeqSaturated Set.univ (cyclicWord 3 (3 * t)) (seqAbcRep t n) := by
  have hdist : distinctLetterCount (cyclicWord 3 (3 * t)) = 3 := by
    have hsub : {x : Fin 3 | x ∈ cyclicWord 3 (3 * t)} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hx : x.1 < (cyclicWord 3 (3 * t)).length := by rw [length_cyclicWord]; omega
      have hget : (cyclicWord 3 (3 * t))[x.1]'hx = x := by
        rw [getElem_cyclicWord]; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
      rw [← hget]; exact List.getElem_mem hx
    have hnc : ({x : Fin 3 | x ∈ cyclicWord 3 (3 * t)}).ncard = 3 := by
      rw [hsub, Set.ncard_univ]; simp
    exact hnc
  let s := seqAbcRep t n
  have hs_eq : s = seqAbcRepAux t n hn (n - 2) := by simp [s, seqAbcRep, hn]
  have hs_len : s.length = 3 * (t - 1) * (n - 2) + 2 := length_seqAbcRep t n hn
  have hsp : IsRSparse 3 s := by
    rw [isRSparse_iff_forall_lt]
    intro i j hij hdiff heq
    have hs_mod : ∀ k (hk : k < s.length),
        (k % 3 = 0 → (s[k]'hk).1 = 0) ∧ (k % 3 = 1 → (s[k]'hk).1 = 1) ∧
          (k % 3 = 2 → 2 ≤ (s[k]'hk).1) := fun k hk ↦ by
      have hm := seqAbcRepAux_mod_three t n hn (n - 2) le_rfl k (hs_eq ▸ hk)
      simpa only [← getElem_eq_of_eq hs_eq hk (hs_eq ▸ hk)] using hm
    have hval : (s[i.1]'i.isLt).1 = (s[j.1]'j.isLt).1 := congrArg Fin.val heq
    obtain ⟨hi0, hi1, hi2⟩ := hs_mod i.1 i.isLt
    obtain ⟨hj0, hj1, hj2⟩ := hs_mod j.1 j.isLt
    have hij' : i.1 < j.1 := hij
    have hdiff' : j.1 - i.1 < 3 := hdiff
    rcases (by omega : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2) with h0 | h1 | h2 <;>
      rcases (by omega : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2) with g0 | g1 | g2 <;>
      omega
  have hav : AvoidsSeq s (cyclicWord 3 (3 * t)) := by
    intro ⟨v, hv_sub, hv_iso⟩
    have hv_len : v.length = 3 * t := hv_iso.length_eq.symm.trans (length_cyclicWord 3 (3 * t))
    have hcount_v : ∀ i : Fin v.length, v.count v[i] = t := fun i ↦ by
      have hi_cw : i.1 < (cyclicWord 3 (3 * t)).length := by rw [length_cyclicWord]; omega
      let i₀ : Fin (cyclicWord 3 (3 * t)).length := ⟨i.1, hi_cw⟩
      have hcnt := count_eq_of_isSeqIso hv_iso i₀
      have hic : i₀.cast hv_iso.length_eq = i := Fin.ext rfl
      have hvc : v[i₀.cast hv_iso.length_eq] = v[i] := by simp [hic]
      rw [hvc] at hcnt
      rw [← hcnt, count_cyclicWord_three_mul]
    have hv3 : 3 ≤ v.length := by omega
    have hv01 : (v[0]'(by omega)).1 ≠ (v[1]'(by omega)).1 := fun h ↦ by
      have hc0 : (0 : ℕ) < (cyclicWord 3 (3 * t)).length := by rw [length_cyclicWord]; omega
      have hc1 : (1 : ℕ) < (cyclicWord 3 (3 * t)).length := by rw [length_cyclicWord]; omega
      have hcw_01 : (cyclicWord 3 (3 * t))[0]'hc0 ≠ (cyclicWord 3 (3 * t))[1]'hc1 := by
        simp [getElem_cyclicWord]
      exact hcw_01 ((hv_iso.2 ⟨0, hc0⟩ ⟨1, hc1⟩).mpr (Fin.ext h))
    have hv02 : (v[0]'(by omega)).1 ≠ (v[2]'(by omega)).1 := fun h ↦ by
      have hc0 : (0 : ℕ) < (cyclicWord 3 (3 * t)).length := by rw [length_cyclicWord]; omega
      have hc2 : (2 : ℕ) < (cyclicWord 3 (3 * t)).length := by rw [length_cyclicWord]; omega
      have hcw_02 : (cyclicWord 3 (3 * t))[0]'hc0 ≠ (cyclicWord 3 (3 * t))[2]'hc2 := by
        simp [getElem_cyclicWord]
      exact hcw_02 ((hv_iso.2 ⟨0, hc0⟩ ⟨2, hc2⟩).mpr (Fin.ext h))
    have hv12 : (v[1]'(by omega)).1 ≠ (v[2]'(by omega)).1 := fun h ↦ by
      have hc1 : (1 : ℕ) < (cyclicWord 3 (3 * t)).length := by rw [length_cyclicWord]; omega
      have hc2 : (2 : ℕ) < (cyclicWord 3 (3 * t)).length := by rw [length_cyclicWord]; omega
      have hcw_12 : (cyclicWord 3 (3 * t))[1]'hc1 ≠ (cyclicWord 3 (3 * t))[2]'hc2 := by
        simp [getElem_cyclicWord]
      exact hcw_12 ((hv_iso.2 ⟨1, hc1⟩ ⟨2, hc2⟩).mpr (Fin.ext h))
    have hex_ge2 : ∃ k : Fin v.length, 2 ≤ v[k].1 := by
      by_contra hlt2; push Not at hlt2
      have h0 : (v[0]'(by omega)).1 < 2 := hlt2 ⟨0, by omega⟩
      have h1 : (v[1]'(by omega)).1 < 2 := hlt2 ⟨1, by omega⟩
      have h2 : (v[2]'(by omega)).1 < 2 := hlt2 ⟨2, by omega⟩
      omega
    obtain ⟨k, hk2⟩ := hex_ge2
    have hcnt_le : v.count v[k] ≤ s.count v[k] := hv_sub.count_le _
    have hs_cnt : s.count v[k] ≤ t - 1 := by
      rw [hs_eq, count_seqAbcRepAux_of_two_le t n hn (n - 2) le_rfl hk2]; split_ifs <;> omega
    rw [hcount_v k] at hcnt_le; omega
  have hsp' : IsRSparse (distinctLetterCount (cyclicWord 3 (3 * t))) s := by
    rw [hdist]; exact hsp
  refine ⟨⟨hsp', fun _ _ ↦ trivial, fun i x _ ↦ ?_⟩, hav⟩
  rw [hdist]
  have hs_mod : ∀ k (hk : k < s.length),
      (k % 3 = 0 → (s[k]'hk).1 = 0) ∧ (k % 3 = 1 → (s[k]'hk).1 = 1) := fun k hk ↦ by
    have hm := seqAbcRepAux_mod_three t n hn (n - 2) le_rfl k (hs_eq ▸ hk)
    exact ⟨fun h0 ↦ by rw [getElem_eq_of_eq hs_eq hk (hs_eq ▸ hk)]; exact hm.1 h0,
      fun h1 ↦ by rw [getElem_eq_of_eq hs_eq hk (hs_eq ▸ hk)]; exact hm.2.1 h1⟩
  have hs_len_mod : s.length % 3 = 2 := by rw [hs_len, Nat.mul_assoc]; omega
  have hi_lt_s : i.1 < s.length + 1 := i.isLt
  by_cases hx0 : x.1 = 0
  · left
    rcases (by omega : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2) with h0 | h1 | h2
    · have hi_lt : i.1 < s.length := by omega
      exact not_isRSparse_three_insertAt_of_eq i x hi_lt
        (Fin.ext ((hs_mod i.1 hi_lt).1 h0 |>.trans hx0.symm)) (Or.inr ⟨le_rfl, by omega⟩)
    · have hi_lt : i.1 - 1 < s.length := by omega
      exact not_isRSparse_three_insertAt_of_eq i x hi_lt
        (Fin.ext ((hs_mod (i.1 - 1) hi_lt).1 (by omega) |>.trans hx0.symm))
        (Or.inl ⟨by omega, by omega⟩)
    · have hi_lt : i.1 - 2 < s.length := by omega
      exact not_isRSparse_three_insertAt_of_eq i x hi_lt
        (Fin.ext ((hs_mod (i.1 - 2) hi_lt).1 (by omega) |>.trans hx0.symm))
        (Or.inl ⟨by omega, by omega⟩)
  · by_cases hx1 : x.1 = 1
    · left
      rcases (by omega : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2) with h0 | h1 | h2
      · have hi_lt : i.1 + 1 < s.length := by omega
        exact not_isRSparse_three_insertAt_of_eq i x hi_lt
          (Fin.ext ((hs_mod (i.1 + 1) hi_lt).2 (by omega) |>.trans hx1.symm))
          (Or.inr ⟨by omega, by omega⟩)
      · have hi_lt : i.1 < s.length := by omega
        exact not_isRSparse_three_insertAt_of_eq i x hi_lt
          (Fin.ext ((hs_mod i.1 hi_lt).2 h1 |>.trans hx1.symm)) (Or.inr ⟨le_rfl, by omega⟩)
      · have hi_lt : i.1 - 1 < s.length := by omega
        exact not_isRSparse_three_insertAt_of_eq i x hi_lt
          (Fin.ext ((hs_mod (i.1 - 1) hi_lt).2 (by omega) |>.trans hx1.symm))
          (Or.inl ⟨by omega, by omega⟩)
    · have hx2 : 2 ≤ x.1 := by omega
      have hxm : x.1 < (n - 2) + 2 := by have := x.isLt; omega
      obtain ⟨P, Q, hsplit, hq, hq0, hq1⟩ :=
        split_seqAbcRepAux t n hn (n - 2) le_rfl hx2 hxm
      let B := (List.replicate (t - 1) [⟨0, by omega⟩, ⟨1, by omega⟩, x]).flatten
      have hB_len : B.length = 3 * (t - 1) := length_flatten_replicate_triple _ _ _ _
      have hs_split : s = P ++ B ++ Q := hs_eq.trans hsplit
      have hs_len_split : s.length = (P ++ B ++ Q).length := congrArg List.length hs_split
      by_cases hi_left : i.1 ≤ P.length
      · right
        have hsub1 : [x] ++ B ++ [⟨0, by omega⟩, ⟨1, by omega⟩] <+ insertAt s i x := by
          have hs_len_assoc : s.length = (P ++ (B ++ Q)).length := by
            rw [hs_len_split, List.append_assoc]
          let i' : Fin ((P ++ (B ++ Q)).length + 1) := ⟨i.1, by omega⟩
          have ha : [x] ++ (B ++ Q) <+ insertAt (P ++ (B ++ Q)) i' x := by
            rw [insertAt_append_left (i := ⟨i.1, Nat.lt_succ_of_le hi_left⟩)]
            exact (List.cons_sublist_cons.mpr (List.nil_sublist _)).trans
              (List.sublist_append_right _ _) |>.append (List.Sublist.refl (B ++ Q))
          have hq_sub : [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩] <+ Q := by
            conv_rhs => rw [← List.take_append_drop 2 Q]
            have htake : Q.take 2 = [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩] := by
              refine List.ext_getElem (by simp [hq]) fun k hk1 hk2 ↦ ?_
              simp only [List.length_cons, List.length_nil] at hk2
              rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
                simp [hq0, hq1]
            rw [htake]; exact List.sublist_append_left _ _
          have hmain : [x] ++ B ++ [⟨0, by omega⟩, ⟨1, by omega⟩] <+ [x] ++ (B ++ Q) := by
            rw [List.append_assoc]
            exact (List.Sublist.refl [x]).append ((List.Sublist.refl B).append hq_sub)
          have hins_eq : insertAt s i x = insertAt (P ++ (B ++ Q)) i' x := by
            simp [insertAt_def, hs_split, List.append_assoc, i']
          exact hins_eq ▸ hmain.trans ha
        have hrep : [x] ++ B ++ [⟨0, by omega⟩, ⟨1, by omega⟩] =
            (List.replicate t [x, ⟨0, by omega⟩, ⟨1, by omega⟩]).flatten := by
          have := flatten_replicate_cyclic_front (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ x (t - 1)
          rwa [show (t - 1) + 1 = t by omega] at this
        rw [hrep] at hsub1
        refine ⟨_, hsub1, isSeqIso_flatten_replicate_triple ?_ ?_ ?_ t⟩ <;>
          intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
      · by_cases hi_right : P.length + B.length + 2 ≤ i.1
        · right
          have hq_take : Q.take 2 = [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩] := by
            refine List.ext_getElem (by simp [hq]) fun k hk1 hk2 ↦ ?_
            simp only [List.length_cons, List.length_nil] at hk2
            rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [hq0, hq1]
          have hsplit2 : s = (P ++ B ++ [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩]) ++
              Q.drop 2 := by
            have hQ : Q = [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩] ++ Q.drop 2 := by
              conv_lhs => rw [← List.take_append_drop 2 Q, hq_take]
            rw [hs_split, List.append_assoc P B Q]
            conv_lhs => rw [hQ]
            simp [List.append_assoc]
          have hs_len_split2 : s.length =
              ((P ++ B ++ [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩]) ++ Q.drop 2).length :=
            congrArg List.length hsplit2
          have hpre_len : (P ++ B ++ [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩]).length ≤ i.1 := by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          have hs_len_drop : s.length =
              (P ++ B ++ [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩]).length +
                (Q.drop 2).length := by
            rw [hs_len_split2, List.length_append]
          let j : Fin ((Q.drop 2).length + 1) :=
            ⟨i.1 - (P ++ B ++ [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩]).length, by omega⟩
          have hins_eq : insertAt s i x =
              (P ++ B ++ [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩]) ++
                insertAt (Q.drop 2) j x := by
            have h1 := insertAt_append_right
              (s₁ := P ++ B ++ [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩])
              (s₂ := Q.drop 2) (i := j) x
            have hidx : (P ++ B ++ [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩]).length + j.1 =
                i.1 := by
              dsimp [j]; omega
            rw [← h1]
            simp only [insertAt_def, hsplit2, hidx]
          have hsub2 : B ++ [⟨0, by omega⟩, ⟨1, by omega⟩, x] <+ insertAt s i x := by
            rw [hins_eq]
            have h1 : B ++ [(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩] <+
                P ++ B ++ [⟨0, by omega⟩, ⟨1, by omega⟩] := by
              rw [List.append_assoc]; exact List.sublist_append_right P _
            have h2 : [x] <+ insertAt (Q.drop 2) j x := by
              rw [insertAt_def]
              exact (List.cons_sublist_cons.mpr (List.nil_sublist _)).trans
                (List.sublist_append_right _ _)
            have h12 := h1.append h2
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using h12
          have hrep : B ++ [⟨0, by omega⟩, ⟨1, by omega⟩, x] =
              (List.replicate t [⟨0, by omega⟩, ⟨1, by omega⟩, x]).flatten := by
            have := flatten_replicate_cyclic_back (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ x (t - 1)
            rwa [show (t - 1) + 1 = t by omega] at this
          rw [hrep] at hsub2
          refine ⟨_, hsub2, isSeqIso_flatten_replicate_triple ?_ ?_ ?_ t⟩ <;>
            intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
        · left
          have hi_mid : P.length + 1 ≤ i.1 ∧ i.1 ≤ P.length + B.length + 1 := by omega
          by_cases hi_end : i.1 = P.length + B.length + 1
          · have hp_lt : P.length + (B.length - 1) < s.length := by
              rw [hs_split, List.length_append, List.length_append]; omega
            have hBx : s[P.length + (B.length - 1)]'hp_lt = x := by
              have h1 : s[P.length + (B.length - 1)]'hp_lt =
                  (P ++ B)[P.length + (B.length - 1)]'(by
                    rw [List.length_append, hB_len]; omega) := by
                rw [getElem_eq_of_eq hs_split hp_lt (by
                      rw [List.length_append, List.length_append]; omega),
                  List.getElem_append_left (by rw [List.length_append, hB_len]; omega)]
              have h2 : (P ++ B)[P.length + (B.length - 1)]'(by
                    rw [List.length_append, hB_len]; omega) =
                  B[B.length - 1]'(by omega) :=
                (List.getElem_append_right (Nat.le_add_right P.length _)).trans
                  (by congr 1; omega)
              have h3 := getElem_flatten_replicate_triple (t - 1) (B.length - 1)
                (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ x
                (by rw [length_flatten_replicate_triple]; omega)
              have hm3 : (B.length - 1) % 3 = 2 := by omega
              rw [h1, h2]; change B[B.length - 1]'_ = x; rw [h3]; simp [hm3]
            exact not_isRSparse_three_insertAt_of_eq i x hp_lt hBx (Or.inl ⟨by omega, by omega⟩)
          · let k := i.1 - P.length - 1
            have hk_lt : k < B.length := by omega
            let j := k / 3
            have hp_lt_B : 3 * j + 2 < B.length := by omega
            have hp_lt : P.length + (3 * j + 2) < s.length := by
              rw [hs_split, List.length_append, List.length_append]; omega
            have hBx : s[P.length + (3 * j + 2)]'hp_lt = x := by
              have h1 : s[P.length + (3 * j + 2)]'hp_lt =
                  (P ++ B)[P.length + (3 * j + 2)]'(by
                    rw [List.length_append, hB_len]; omega) := by
                rw [getElem_eq_of_eq hs_split hp_lt (by
                      rw [List.length_append, List.length_append]; omega),
                  List.getElem_append_left (by rw [List.length_append, hB_len]; omega)]
              have h2 : (P ++ B)[P.length + (3 * j + 2)]'(by
                    rw [List.length_append, hB_len]; omega) =
                  B[3 * j + 2]'hp_lt_B :=
                (List.getElem_append_right (Nat.le_add_right P.length _)).trans
                  (by congr 1; omega)
              have h3 := getElem_flatten_replicate_triple (t - 1) (3 * j + 2)
                (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ x hp_lt_B
              rw [h1, h2]; change B[3 * j + 2]'hp_lt_B = x; rw [h3]
              simp [show (3 * j + 2) % 3 = 2 by omega]
            refine not_isRSparse_three_insertAt_of_eq i x hp_lt hBx ?_
            rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inl ⟨by omega, by omega⟩

/-- Explicit linear bound `Sat(n, (abc)^t) ≤ 3 * (t - 1) * (n - 2) + 2` for `t ≥ 2` and `n ≥ 2`. -/
theorem seqSat_cyclicWord_three_mul_le {t n : ℕ} (ht : 2 ≤ t) (hn : 2 ≤ n) :
    seqSat n (cyclicWord 3 (3 * t)) ≤ 3 * (t - 1) * (n - 2) + 2 := by
  simpa [length_seqAbcRep t n hn] using
    seqSat_le_length_of_isSeqSaturated (isSeqSaturated_seqAbcRep ht hn)

/-! ### 2. Concrete and Parameterized Examples (`\begin{exam}`, L922-926) -/

private lemma ncard_fin_eq_card_filter {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    Set.ncard {i : Fin m | P i} = (Finset.univ.filter P).card := by
  have heq : ({i : Fin m | P i} : Set (Fin m)) = ↑(Finset.univ.filter P) := by ext i; simp
  rw [heq, Set.ncard_coe_finset]

private lemma seqSat_isBigO_of_fin3_decide (u : List (Fin 3))
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (Fin 3 × Fin 3 × Fin 3)))
    (hf01 : cyclicBackwardCount u + 5 ≤ cyclicForwardCount u) :
    (fun n : ℕ ↦ (seqSat n u : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  seqSat_isBigO_of_threeLetter_cyclicEnds hdist hlen hnd hend hf01

/-- Concrete pattern `abcacbcabca` (`[0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 0]`) from `\begin{exam}`. -/
def patternAbcacbcabca : List (Fin 3) := [0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 0]

/-- Concrete pattern `abcbabcabc` (`[0, 1, 2, 1, 0, 1, 2, 0, 1, 2]`) from `\begin{exam}`. -/
def patternAbcbabcabc : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 0, 1, 2]

/-- Concrete pattern `abcbcbacbabcabcabc` from `\begin{exam}`. -/
def patternAbcbcbacbabcabcabc : List (Fin 3) :=
  [0, 1, 2, 1, 2, 1, 0, 2, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2]

/-- `\begin{exam}` (L924): `Sat(n, abcacbcabca) = O(n)`. -/
theorem seqSat_patternAbcacbcabca_isBigO :
    (fun n : ℕ ↦ (seqSat n patternAbcacbcabca : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine seqSat_isBigO_of_fin3_decide patternAbcacbcabca ?_ (by decide) (by decide)
    (by simp [patternAbcacbcabca]) ?_
  · rw [distinctLetterCount_eq_toFinset_card]; decide
  · rw [cyclicBackwardCount_def, cyclicForwardCount_def]
    simp only [show 3 ≤ patternAbcacbcabca.length by decide, ↓reduceDIte,
      cyclicPairCountAux_def, ncard_fin_eq_card_filter]
    decide

/-- `\begin{exam}` (L924): `Sat(n, abcbabcabc) = O(n)`. -/
theorem seqSat_patternAbcbabcabc_isBigO :
    (fun n : ℕ ↦ (seqSat n patternAbcbabcabc : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine seqSat_isBigO_of_fin3_decide patternAbcbabcabc ?_ (by decide) (by decide)
    (by simp [patternAbcbabcabc]) ?_
  · rw [distinctLetterCount_eq_toFinset_card]; decide
  · rw [cyclicBackwardCount_def, cyclicForwardCount_def]
    simp only [show 3 ≤ patternAbcbabcabc.length by decide, ↓reduceDIte,
      cyclicPairCountAux_def, ncard_fin_eq_card_filter]
    decide

/-- `\begin{exam}` (L924): `Sat(n, abcbcbacbabcabcabc) = O(n)`. -/
theorem seqSat_patternAbcbcbacbabcabcabc_isBigO :
    (fun n : ℕ ↦ (seqSat n patternAbcbcbacbabcabcabc : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine seqSat_isBigO_of_fin3_decide patternAbcbcbacbabcabcabc ?_ (by decide) (by decide)
    (by simp [patternAbcbcbacbabcabcabc]) ?_
  · rw [distinctLetterCount_eq_toFinset_card]; decide
  · rw [cyclicBackwardCount_def, cyclicForwardCount_def]
    simp only [show 3 ≤ patternAbcbcbacbabcabcabc.length by decide, ↓reduceDIte,
      cyclicPairCountAux_def, ncard_fin_eq_card_filter]
    decide

private lemma distinctLetterCount_cyclicWord_three {k : ℕ} (hk : 3 ≤ k) :
    distinctLetterCount (cyclicWord 3 k) = 3 := by
  have hsub : {x : Fin 3 | x ∈ cyclicWord 3 k} = Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hx : x.1 < (cyclicWord 3 k).length := by rw [length_cyclicWord]; omega
    have hget : (cyclicWord 3 k)[x.1]'hx = x := by
      rw [getElem_cyclicWord]; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
    rw [← hget]; exact List.getElem_mem hx
  have hnc : ({x : Fin 3 | x ∈ cyclicWord 3 k}).ncard = 3 := by rw [hsub, Set.ncard_univ]; simp
  exact hnc

private lemma cyclicEnds_cyclicWord_three {k : ℕ} (hk : 3 ≤ k) :
    ((cyclicWord 3 k)[k - 3]'(by rw [length_cyclicWord]; omega),
     (cyclicWord 3 k)[k - 2]'(by rw [length_cyclicWord]; omega),
     (cyclicWord 3 k)[k - 1]'(by rw [length_cyclicWord]; omega)) ∈
      ({((cyclicWord 3 k)[0]'(by rw [length_cyclicWord]; omega),
         (cyclicWord 3 k)[1]'(by rw [length_cyclicWord]; omega),
         (cyclicWord 3 k)[2]'(by rw [length_cyclicWord]; omega)),
        ((cyclicWord 3 k)[1]'(by rw [length_cyclicWord]; omega),
         (cyclicWord 3 k)[2]'(by rw [length_cyclicWord]; omega),
         (cyclicWord 3 k)[0]'(by rw [length_cyclicWord]; omega)),
        ((cyclicWord 3 k)[2]'(by rw [length_cyclicWord]; omega),
         (cyclicWord 3 k)[0]'(by rw [length_cyclicWord]; omega),
         (cyclicWord 3 k)[1]'(by rw [length_cyclicWord]; omega))} :
        Set (Fin 3 × Fin 3 × Fin 3)) := by
  simp only [getElem_cyclicWord, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    Fin.ext_iff]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · left; omega
  · right; left; omega
  · right; right; omega

private lemma seqSat_cyclicWord_ge_six_isBigO {k : ℕ} (hk : 6 ≤ k) :
    (fun n : ℕ ↦ (seqSat n (cyclicWord 3 k) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hk3 : 3 ≤ k := by omega
  have hlen : 3 ≤ (cyclicWord 3 k).length := by simpa using hk3
  have hdist := distinctLetterCount_cyclicWord_three hk3
  have hnd : [(cyclicWord 3 k)[0]'(by omega), (cyclicWord 3 k)[1]'(by omega),
      (cyclicWord 3 k)[2]'(by omega)].Nodup := by
    simp [getElem_cyclicWord]
  have hf0 : cyclicForwardCount (cyclicWord 3 k) = k - 1 := by
    rw [cyclicForwardCount_def]
    simp only [hlen, ↓reduceDIte, cyclicPairCountAux_def, ncard_fin_eq_card_filter]
    have h0 : (cyclicWord 3 k)[0]'(by omega) = 0 := by simp [getElem_cyclicWord]
    have h1 : (cyclicWord 3 k)[1]'(by omega) = 1 := by simp [getElem_cyclicWord]
    have h2 : (cyclicWord 3 k)[2]'(by omega) = 2 := by simp [getElem_cyclicWord]
    have huniv : (Finset.univ.filter fun i : Fin ((cyclicWord 3 k).length - 1) ↦
        ((cyclicWord 3 k)[i.1]'(by omega) = (cyclicWord 3 k)[0]'(by omega) ∧
          (cyclicWord 3 k)[i.1 + 1]'(by omega) = (cyclicWord 3 k)[1]'(by omega)) ∨
        ((cyclicWord 3 k)[i.1]'(by omega) = (cyclicWord 3 k)[1]'(by omega) ∧
          (cyclicWord 3 k)[i.1 + 1]'(by omega) = (cyclicWord 3 k)[2]'(by omega)) ∨
        ((cyclicWord 3 k)[i.1]'(by omega) = (cyclicWord 3 k)[2]'(by omega) ∧
          (cyclicWord 3 k)[i.1 + 1]'(by omega) = (cyclicWord 3 k)[0]'(by omega))) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, h0, h1, h2,
        getElem_cyclicWord, Fin.ext_iff]
      omega
    rw [huniv, Finset.card_univ, Fintype.card_fin, length_cyclicWord]
  have hf1 : cyclicBackwardCount (cyclicWord 3 k) = 0 := by
    have hsum := f0_add_f1_add_f2_eq hdist hlen hnd
    rw [hf0, length_cyclicWord] at hsum; omega
  exact seqSat_isBigO_of_threeLetter_cyclicEnds hdist hlen hnd
    (by simpa [length_cyclicWord] using cyclicEnds_cyclicWord_three hk3) (by omega)

/-- `\begin{exam}` (L925): every `(abc)^t`, `(abc)^t a`, `(abc)^t ab` (`t ≥ 2`, `r < 3`) has
$\mathrm{Sat}(n, u) = O(n)$. -/
theorem seqSat_cyclicWord_three_mul_add_isBigO {t r : ℕ} (ht : 2 ≤ t) (_hr : r < 3) :
    (fun n : ℕ ↦ (seqSat n (cyclicWord 3 (3 * t + r)) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
  seqSat_cyclicWord_ge_six_isBigO (by omega)

/-- `\begin{exam}` (L925-926): for any word `w : List (Fin 3)` and sufficiently large `t`
(`w.length + 3 ≤ t`), `Sat(n, [0, 1, 2] ++ w ++ cyclicWord 3 (3 * t)) = O(n)`. -/
theorem seqSat_prefix_append_cyclicWord_isBigO (w : List (Fin 3)) {t : ℕ}
    (ht : w.length + 3 ≤ t) :
    (fun n : ℕ ↦ (seqSat n ([0, 1, 2] ++ w ++ cyclicWord 3 (3 * t)) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  let u := [0, 1, 2] ++ w ++ cyclicWord 3 (3 * t)
  have hu_len : u.length = 3 + w.length + 3 * t := by simp [u]; omega
  have hlen : 3 ≤ u.length := by omega
  have hu0 : u[0]'(by omega) = 0 := rfl
  have hu1 : u[1]'(by omega) = 1 := rfl
  have hu2 : u[2]'(by omega) = 2 := rfl
  have hdist : distinctLetterCount u = 3 := by
    have hsub : {x : Fin 3 | x ∈ u} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      fin_cases x
      · change (0 : Fin 3) ∈ u; rw [← hu0]; exact List.getElem_mem _
      · change (1 : Fin 3) ∈ u; rw [← hu1]; exact List.getElem_mem _
      · change (2 : Fin 3) ∈ u; rw [← hu2]; exact List.getElem_mem _
    have hnc : ({x : Fin 3 | x ∈ u}).ncard = 3 := by rw [hsub, Set.ncard_univ]; simp
    exact hnc
  have hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup := by
    rw [hu0, hu1, hu2]; decide
  have hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (Fin 3 × Fin 3 × Fin 3)) := by
    have hge_cw : ∀ c : ℕ, 1 ≤ c → c ≤ 3 → ([0, 1, 2] ++ w).length ≤ u.length - c := fun c _ hc ↦ by
      simp [u]; omega
    have hcw_at : ∀ c (hc1 : 1 ≤ c) (hc3 : c ≤ 3),
        u[u.length - c]'(by omega) =
          (cyclicWord 3 (3 * t))[3 * t - c]'(by rw [length_cyclicWord]; omega) := fun c hc1 hc3 ↦ by
      have h1 : u[u.length - c]'(by omega) =
          (cyclicWord 3 (3 * t))[u.length - c - ([0, 1, 2] ++ w).length]'(by
            rw [length_cyclicWord]; simp [u]; omega) := by
        simp only [u]; exact List.getElem_append_right (hge_cw c hc1 hc3)
      rw [h1]; congr 1; simp [u]; omega
    rw [hcw_at 3 (by omega) (by omega), hcw_at 2 (by omega) (by omega),
      hcw_at 1 (by omega) (by omega), hu0, hu1, hu2]
    left
    simp only [getElem_cyclicWord, Prod.mk.injEq, Fin.ext_iff]
    omega
  have hf0_ge : 3 * t + 1 ≤ cyclicForwardCount u := by
    rw [cyclicForwardCount_def]
    simp only [hlen, ↓reduceDIte, hu0, hu1, hu2, cyclicPairCountAux_def, ncard_fin_eq_card_filter]
    let base := ([0, 1, 2] ++ w).length
    have hbase : base = 3 + w.length := by simp [base]
    let g : Fin (3 * t - 1) → Fin (u.length - 1) := fun j ↦
      ⟨base + j.1, by simp [u, base]; omega⟩
    have hg_inj : Function.Injective g := fun a b hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp [g] at this; omega)
    let F := Finset.univ.filter fun i : Fin (u.length - 1) ↦
      (u[i.1]'(by omega) = 0 ∧ u[i.1 + 1]'(by omega) = 1) ∨
      (u[i.1]'(by omega) = 1 ∧ u[i.1 + 1]'(by omega) = 2) ∨
      (u[i.1]'(by omega) = 2 ∧ u[i.1 + 1]'(by omega) = 0)
    have hget : ∀ d (hd : base + d < u.length),
        u[base + d]'hd = ⟨d % 3, Nat.mod_lt d (by omega)⟩ := fun d hd ↦ by
      have h1 : u[base + d]'hd =
          (cyclicWord 3 (3 * t))[d]'(by rw [length_cyclicWord]; simp [u, base] at hd; omega) := by
        simp only [u, base]
        exact (List.getElem_append_right (Nat.le_add_right _ _)).trans (by congr 1; omega)
      rw [h1, getElem_cyclicWord]
    have hfront : (⟨0, by omega⟩ : Fin (u.length - 1)) ∉ Finset.univ.image g ∧
        (⟨1, by omega⟩ : Fin (u.length - 1)) ∉ Finset.univ.image g := by
      simp [g, base]; omega
    have hin0 : (⟨0, by omega⟩ : Fin (u.length - 1)) ∈ F := by simp [F, hu0, hu1]
    have hin1 : (⟨1, by omega⟩ : Fin (u.length - 1)) ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      right; left; exact ⟨hu1, hu2⟩
    have hsub_plus : insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (Finset.univ.image g)) ⊆ F := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hin0
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact hin1
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, g]
          have h1 : base + j.1 < u.length := by simp [u, base]; omega
          have h2 : base + j.1 + 1 < u.length := by simp [u, base]; omega
          have h3 : base + (j.1 + 1) < u.length := by simp [u, base]; omega
          have hidx : base + j.1 + 1 = base + (j.1 + 1) := by omega
          rw [hget j.1 h1, getElem_congr_idx hidx h2 h3, hget (j.1 + 1) h3]
          rcases (by omega : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2) with h | h | h
          · left; exact ⟨Fin.ext (by simp [h]), Fin.ext (by simp [Nat.add_mod, h])⟩
          · right; left; exact ⟨Fin.ext (by simp [h]), Fin.ext (by simp [Nat.add_mod, h])⟩
          · right; right; exact ⟨Fin.ext (by simp [h]), Fin.ext (by simp [Nat.add_mod, h])⟩
    have hcard_ins : (insert (⟨0, by omega⟩ : Fin (u.length - 1))
        (insert ⟨1, by omega⟩ (Finset.univ.image g))).card = 3 * t + 1 := by
      have h0ne1 : (⟨0, by omega⟩ : Fin (u.length - 1)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hn0 : (⟨0, by omega⟩ : Fin (u.length - 1)) ∉
          insert ⟨1, by omega⟩ (Finset.univ.image g) := by
        simp only [Finset.mem_insert, h0ne1, false_or]; exact hfront.1
      rw [Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hfront.2,
        Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
      omega
    exact hcard_ins ▸ Finset.card_le_card hsub_plus
  have hsum := f0_add_f1_add_f2_eq hdist hlen hnd
  have hf01 : cyclicBackwardCount u + 5 ≤ cyclicForwardCount u := by omega
  exact seqSat_isBigO_of_threeLetter_cyclicEnds hdist hlen hnd hend hf01

/-! ### 3. Generalized Alternations -/

private lemma cyclicWord_three_one : cyclicWord 3 1 = [0] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have : i = 0 := by simp only [List.length_cons, List.length_nil] at hi2; omega
  subst this; simp [getElem_cyclicWord]

private lemma cyclicWord_three_two : cyclicWord 3 2 = [0, 1] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have : i < 2 := by simp only [List.length_cons, List.length_nil] at hi2; exact hi2
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [getElem_cyclicWord]

private lemma cyclicWord_three_three : cyclicWord 3 3 = [0, 1, 2] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have : i < 3 := by simp only [List.length_cons, List.length_nil] at hi2; exact hi2
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp [getElem_cyclicWord]

private lemma cyclicWord_three_four : cyclicWord 3 4 = [0, 1, 2, 0] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have : i < 4 := by simp only [List.length_cons, List.length_nil] at hi2; exact hi2
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp [getElem_cyclicWord]

private lemma cyclicWord_three_five : cyclicWord 3 5 = [0, 1, 2, 0, 1] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have : i < 5 := by simp only [List.length_cons, List.length_nil] at hi2; exact hi2
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [getElem_cyclicWord] <;> rfl

private lemma seqSat_nil_pattern {α : Type*} (n : ℕ) : seqSat n ([] : List α) = 0 := by
  refine Nat.eq_zero_of_le_zero (le_of_not_gt fun hpos ↦ ?_)
  obtain ⟨s, _, _, hav⟩ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
  exact hav (containsSeqCopy_nil_right s)

private lemma seqSat_cyclicWord_three_le_three {k : ℕ} (hk : k ≤ 3) :
    ∀ n : ℕ, seqSat n (cyclicWord 3 k) ≤ 2 := by
  intro n
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · have hcw : cyclicWord 3 0 = [] := by simp
    rw [hcw, seqSat_nil_pattern n]; exact Nat.zero_le 2
  · have hsat : IsSeqSaturated Set.univ (cyclicWord 3 1) ([] : List (Fin n)) := by
      have hdist : distinctLetterCount (cyclicWord 3 1) = 1 := by
        rw [cyclicWord_three_one, distinctLetterCount_singleton]
      refine ⟨⟨by rw [hdist]; exact isRSparse_one _, fun _ hx ↦ by simp at hx,
        fun i a _ ↦ Or.inr ?_⟩, avoidsSeq_of_length_lt (by simp)⟩
      refine ⟨[a], by simp [insertAt_def], ⟨by simp, fun p q ↦ ?_⟩⟩
      have hlen1 : (cyclicWord 3 1).length = 1 := length_cyclicWord 3 1
      have hp0 : p.1 = 0 := by have := p.isLt; omega
      have hq0 : q.1 = 0 := by have := q.isLt; omega
      have hpq : p = q := Fin.ext (hp0.trans hq0.symm)
      subst hpq; exact iff_of_true rfl rfl
    exact (seqSat_le_length_of_isSeqSaturated hsat).trans (by simp)
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · let h0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      have hsat : IsSeqSaturated Set.univ (cyclicWord 3 2) [h0] := by
        have hcw := cyclicWord_three_two
        have hdist : distinctLetterCount (cyclicWord 3 2) = 2 := by
          rw [hcw, distinctLetterCount_eq_toFinset_card]; decide
        refine ⟨⟨by rw [hdist, isRSparse_iff_nodup_of_length_le (by simp)]; simp,
          fun _ _ ↦ trivial, fun i a _ ↦ ?_⟩, avoidsSeq_of_length_lt (by simp)⟩
        rw [hdist]
        by_cases ha : a = h0
        · left; rw [ha, isRSparse_iff_nodup_of_length_le (by simp [length_insertAt])]
          fin_cases i <;> simp [insertAt_def]
        · right
          refine ⟨insertAt [h0] i a, List.Sublist.refl _, ?_⟩
          have hiso : IsSeqIso ([0, 1] : List (Fin 3)) (insertAt [h0] i a) := by
            let f : Fin 3 → Fin n :=
              if i.1 = 0 then fun x ↦ if x = 0 then a else h0
              else fun x ↦ if x = 0 then h0 else a
            have hinj : Set.InjOn f {x | x ∈ ([0, 1] : List (Fin 3))} := fun x hx y hy hxy ↦ by
              fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all [f, Ne.symm]
            have hmap : ([0, 1] : List (Fin 3)).map f = insertAt [h0] i a := by
              fin_cases i <;> simp [insertAt_def, f]
            exact hmap ▸ isSeqIso_of_injOn hinj
          exact hcw ▸ hiso
      exact (seqSat_le_length_of_isSeqSaturated hsat).trans (by simp)
  · rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · simp
    · have hdist : distinctLetterCount (cyclicWord 3 3) = 3 :=
        distinctLetterCount_cyclicWord_three (le_refl 3)
      have hsat1 : IsSeqSaturated Set.univ (cyclicWord 3 3) [(0 : Fin 1)] := by
        refine ⟨⟨by rw [hdist, isRSparse_iff_nodup_of_length_le (by simp)]; simp,
          fun _ _ ↦ trivial, fun j b _ ↦ ?_⟩, avoidsSeq_of_length_lt (by simp)⟩
        left; rw [hdist, isRSparse_iff_nodup_of_length_le (by simp [length_insertAt])]
        have hb : b = (0 : Fin 1) := Subsingleton.elim b 0
        fin_cases j <;> simp [insertAt_def, hb]
      exact (seqSat_le_length_of_isSeqSaturated hsat1).trans (by simp)
    · let h0 : Fin n := ⟨0, by omega⟩
      let h1 : Fin n := ⟨1, by omega⟩
      have h01 : h0 ≠ h1 := fun h ↦ by have := congrArg Fin.val h; dsimp [h0, h1] at this; omega
      have hsat : IsSeqSaturated Set.univ (cyclicWord 3 3) [h0, h1] := by
        have hdist : distinctLetterCount (cyclicWord 3 3) = 3 :=
          distinctLetterCount_cyclicWord_three (le_refl 3)
        have hcw := cyclicWord_three_three
        refine ⟨⟨by rw [hdist, isRSparse_iff_nodup_of_length_le (by simp)]; simp [h01],
          fun _ _ ↦ trivial, fun i a _ ↦ ?_⟩, avoidsSeq_of_length_lt (by simp)⟩
        rw [hdist]
        by_cases ha0 : a = h0
        · left; rw [ha0, isRSparse_iff_nodup_of_length_le (by simp [length_insertAt])]
          fin_cases i <;> simp [insertAt_def, h01, h01.symm]
        · by_cases ha1 : a = h1
          · left; rw [ha1, isRSparse_iff_nodup_of_length_le (by simp [length_insertAt])]
            fin_cases i <;> simp [insertAt_def, h01, h01.symm]
          · right
            refine ⟨insertAt [h0, h1] i a, List.Sublist.refl _, ?_⟩
            have hiso : IsSeqIso ([0, 1, 2] : List (Fin 3)) (insertAt [h0, h1] i a) := by
              let f : Fin 3 → Fin n :=
                if i.1 = 0 then fun x ↦ if x = 0 then a else if x = 1 then h0 else h1
                else if i.1 = 1 then fun x ↦ if x = 0 then h0 else if x = 1 then a else h1
                else fun x ↦ if x = 0 then h0 else if x = 1 then h1 else a
              have hf : Function.Injective f := fun x y hxy ↦ by
                fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all [f, Ne.symm]
              have hmap : ([0, 1, 2] : List (Fin 3)).map f = insertAt [h0, h1] i a := by
                fin_cases i <;> simp [insertAt_def, f]
              exact hmap ▸ isSeqIso_map_of_injective hf _
            exact hcw ▸ hiso
      exact (seqSat_le_length_of_isSeqSaturated hsat).trans (by simp)

private lemma seqSat_cyclicWord_four_le (n : ℕ) : seqSat n (cyclicWord 3 4) ≤ n := by
  have hcw := cyclicWord_three_four
  have hdist : distinctLetterCount (cyclicWord 3 4) = 3 :=
    distinctLetterCount_cyclicWord_three (by omega)
  have hsp : IsRSparse 3 (List.finRange n) := fun i ↦
    (List.nodup_finRange n).sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have hav : AvoidsSeq (List.finRange n) (cyclicWord 3 4) := by
    intro hcont
    rw [containsSeqCopy_iff_exists_orderEmbedding] at hcont
    obtain ⟨e, he⟩ := hcont
    have h03 : (cyclicWord 3 4)[0]'(by simp) = (cyclicWord 3 4)[3]'(by simp) := by
      simp [getElem_cyclicWord]
    have heq := (he ⟨0, by simp⟩ ⟨3, by simp⟩).mp h03
    have hinj : e ⟨0, by simp⟩ = e ⟨3, by simp⟩ :=
      List.nodup_iff_injective_getElem.mp (List.nodup_finRange n) heq
    have hlt := e.strictMono
      (show (⟨0, by simp⟩ : Fin (cyclicWord 3 4).length) < ⟨3, by simp⟩ from
        Fin.mk_lt_mk.mpr (by omega))
    exact ne_of_lt hlt hinj
  have hsat : IsSeqSaturated Set.univ (cyclicWord 3 4) (List.finRange n) := by
    have hsp' : IsRSparse (distinctLetterCount (cyclicWord 3 4)) (List.finRange n) := by
      rw [hdist]; exact hsp
    refine ⟨⟨hsp', fun _ _ ↦ trivial, fun i a _ ↦ ?_⟩, hav⟩
    rw [hdist]
    let t := insertAt (List.finRange n) i a
    have ht_len : t.length = n + 1 := by
      dsimp [t]; rw [length_insertAt, List.length_finRange]
    have ht_len' : (insertAt (List.finRange n) i a).length = n + 1 := ht_len
    have hfr_len : (List.finRange n).length = n := List.length_finRange
    have ha_lt : a.1 < n := a.isLt
    have hi_le : i.1 ≤ n := Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq i.isLt (by rw [hfr_len]))
    have htake_len : ((List.finRange n).take i.1).length = i.1 :=
      List.length_take_of_le (by have := i.isLt; omega)
    have ht_def : t = (List.finRange n).take i.1 ++ a :: (List.finRange n).drop i.1 :=
      insertAt_def (List.finRange n) i a
    have hget_lt : ∀ k (hk : k < i.1), t[k]'(by omega) = ⟨k, by omega⟩ :=
      fun k hk ↦ by
        refine (getElem_eq_of_eq ht_def (by omega) (by simp [htake_len]; omega)).trans ?_
        rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_finRange]
        exact Fin.ext (by simp)
    have hget_self : t[i.1]'(by omega) = a := by
      refine (getElem_eq_of_eq ht_def (by omega) (by simp [htake_len])).trans ?_
      rw [List.getElem_append_right (by omega),
        getElem_congr_idx (by rw [htake_len, Nat.sub_self]) _
          (by simp : 0 < (a :: (List.finRange n).drop i.1).length)]
      rfl
    have hget_gt : ∀ k (hk1 : i.1 < k) (hk2 : k < t.length),
        t[k]'hk2 = ⟨k - 1, by omega⟩ := fun k hk1 hk2 ↦ by
      refine (getElem_eq_of_eq ht_def hk2 (by simp [htake_len]; omega)).trans ?_
      rw [List.getElem_append_right (by omega)]
      have hidx : k - ((List.finRange n).take i.1).length = (k - 1 - i.1) + 1 := by
        rw [htake_len]; omega
      rw [getElem_congr_idx hidx _ (by simp; omega), List.getElem_cons_succ,
        List.getElem_drop, List.getElem_finRange]
      exact Fin.ext (by simp; omega)
    by_cases hai : a.1 < i.1
    · by_cases hclose : i.1 - a.1 < 3
      · left; rw [isRSparse_iff_forall_lt]; intro hsp3
        exact hsp3 ⟨a.1, ht_len' ▸ by omega⟩ ⟨i.1, ht_len' ▸ by omega⟩
          (Fin.mk_lt_mk.mpr hai) (by dsimp; omega) ((hget_lt a.1 hai).trans hget_self.symm)
      · right
        rw [hcw, containsSeqCopy_iff_exists_orderEmbedding]
        let f : Fin ([0, 1, 2, 0] : List (Fin 3)).length → Fin t.length := fun k ↦
          if k = 0 then ⟨a.1, ht_len' ▸ by omega⟩
          else if k = 1 then ⟨a.1 + 1, ht_len' ▸ by omega⟩
          else if k = 2 then ⟨a.1 + 2, ht_len' ▸ by omega⟩
          else ⟨i.1, ht_len' ▸ by omega⟩
        have hf : StrictMono f := fun u v huv ↦ by
          fin_cases u <;> fin_cases v <;> simp_all [f, Fin.lt_def] <;> omega
        refine ⟨OrderEmbedding.ofStrictMono f hf, fun u v ↦ ?_⟩
        have hget_f : ∀ k : Fin 4,
            t[(OrderEmbedding.ofStrictMono f hf) k] =
              match k with
              | 0 => ⟨a.1, ha_lt⟩
              | 1 => ⟨a.1 + 1, by omega⟩
              | 2 => ⟨a.1 + 2, by omega⟩
              | 3 => ⟨a.1, ha_lt⟩ := fun k ↦ by
          fin_cases k
          · change t[a.1]'(ht_len' ▸ by omega) = _; exact hget_lt a.1 hai
          · change t[a.1 + 1]'(ht_len' ▸ by omega) = _; exact hget_lt (a.1 + 1) (by omega)
          · change t[a.1 + 2]'(ht_len' ▸ by omega) = _; exact hget_lt (a.1 + 2) (by omega)
          · change t[i.1]'(ht_len' ▸ by omega) = _; exact hget_self
        rw [hget_f u, hget_f v]
        fin_cases u <;> fin_cases v <;> simp [Fin.ext_iff]
    · have hia : i.1 ≤ a.1 := Nat.le_of_not_lt hai
      by_cases hclose : (a.1 + 1) - i.1 < 3
      · left; rw [isRSparse_iff_forall_lt]; intro hsp3
        exact hsp3 ⟨i.1, ht_len' ▸ by omega⟩ ⟨a.1 + 1, ht_len' ▸ by omega⟩
          (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega)
          (hget_self.trans (hget_gt (a.1 + 1) (by omega) (by omega)).symm)
      · right
        rw [hcw, containsSeqCopy_iff_exists_orderEmbedding]
        let f : Fin ([0, 1, 2, 0] : List (Fin 3)).length → Fin t.length := fun k ↦
          if k = 0 then ⟨i.1, ht_len' ▸ by omega⟩
          else if k = 1 then ⟨i.1 + 1, ht_len' ▸ by omega⟩
          else if k = 2 then ⟨i.1 + 2, ht_len' ▸ by omega⟩
          else ⟨a.1 + 1, ht_len' ▸ by omega⟩
        have hf : StrictMono f := fun u v huv ↦ by
          fin_cases u <;> fin_cases v <;> simp_all [f, Fin.lt_def] <;> omega
        refine ⟨OrderEmbedding.ofStrictMono f hf, fun u v ↦ ?_⟩
        have hget_f : ∀ k : Fin 4,
            t[(OrderEmbedding.ofStrictMono f hf) k] =
              match k with
              | 0 => a
              | 1 => ⟨i.1, by omega⟩
              | 2 => ⟨i.1 + 1, by omega⟩
              | 3 => a := fun k ↦ by
          fin_cases k
          · change t[i.1]'(ht_len' ▸ by omega) = _; exact hget_self
          · change t[i.1 + 1]'(ht_len' ▸ by omega) = _
            exact hget_gt (i.1 + 1) (by omega) (by omega)
          · change t[i.1 + 2]'(ht_len' ▸ by omega) = _
            exact hget_gt (i.1 + 2) (by omega) (by omega)
          · change t[a.1 + 1]'(ht_len' ▸ by omega) = _
            exact (hget_gt (a.1 + 1) (by omega) (by omega)).trans (Fin.ext rfl)
        rw [hget_f u, hget_f v]
        fin_cases u <;> fin_cases v <;> simp [Fin.ext_iff] <;> omega
  simpa using seqSat_le_length_of_isSeqSaturated hsat

private def val5 (i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i = 1 then 1
  else if i = 3 then 0
  else if i % 2 = 0 then i / 2 + 1
  else (i - 1) / 2

private lemma val5_eq_imp {p q : ℕ} (hpq : p < q) (heq : val5 p = val5 q) :
    q = p + 3 ∧ (p = 0 ∨ (2 ≤ p ∧ p % 2 = 0)) := by
  dsimp only [val5] at heq; split_ifs at heq <;> omega

private lemma greedyCyclicLength_cyclicWord_five :
    greedyCyclicLength (cyclicWord 3 5) = 4 := by
  have hav4 : AvoidsSeq (cyclicWordNat 3 4) (cyclicWord 3 5) :=
    avoidsSeq_of_length_lt (by simp)
  have hcont5 : ContainsSeqCopy (cyclicWordNat 3 5) (cyclicWord 3 5) :=
    ⟨cyclicWordNat 3 5, List.Sublist.refl _, isSeqIso_cyclicWord_cyclicWordNat 3 5⟩
  have hdist : distinctLetterCount (cyclicWord 3 5) = 3 :=
    distinctLetterCount_cyclicWord_three (by omega)
  have hu_ne : (cyclicWord 3 5) ≠ [] := List.ne_nil_of_length_pos (by simp)
  have hav4' : AvoidsSeq (cyclicWordNat (distinctLetterCount (cyclicWord 3 5)) 4)
      (cyclicWord 3 5) := by rw [hdist]; exact hav4
  have hcont5' : ContainsSeqCopy (cyclicWordNat (distinctLetterCount (cyclicWord 3 5)) 5)
      (cyclicWord 3 5) := by rw [hdist]; exact hcont5
  have hle : 4 ≤ greedyCyclicLength (cyclicWord 3 5) :=
    (avoidsSeq_cyclicWordNat_iff hu_ne 4).mp hav4'
  have hnot : ¬ 5 ≤ greedyCyclicLength (cyclicWord 3 5) := fun h ↦
    ((avoidsSeq_cyclicWordNat_iff hu_ne 5).mpr h) hcont5'
  omega

private lemma threeLetterSatSeq_five_formula :
    ∀ n : ℕ, 3 ≤ n →
      (threeLetterSatSeq (cyclicWord 3 5) n).length = 2 * n - 2 ∧
      ∀ i (hi : i < (threeLetterSatSeq (cyclicWord 3 5) n).length),
        (threeLetterSatSeq (cyclicWord 3 5) n)[i]'hi = val5 i := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    have hlen : (threeLetterSatSeq (cyclicWord 3 5) 3).length = 4 := by
      rw [length_threeLetterSatSeq _ (le_refl 3), greedyCyclicLength_cyclicWord_five]
    refine ⟨hlen, fun i hi ↦ ?_⟩
    have h3 : threeLetterSatSeq (cyclicWord 3 5) (3 + 0) = cyclicWordNat 3 4 := by
      simp [greedyCyclicLength_cyclicWord_five]
    have hi4 : i < 4 := hlen ▸ hi
    rw [getElem_eq_of_eq h3 hi (by rw [length_cyclicWordNat]; exact hi4), getElem_cyclicWordNat]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [val5]
  | succ k ih =>
    have hk3 : 3 ≤ 3 + k := by omega
    obtain ⟨ih_len, ih_val⟩ := ih hk3
    let prev := threeLetterSatSeq (cyclicWord 3 5) (3 + k)
    have hsucc : threeLetterSatSeq (cyclicWord 3 5) (3 + (k + 1)) =
        prev ++ ((cyclicWord 3 4).drop 2).map
          (threeLetterSubst ((prev[prev.length - 2]?).getD 0)
            ((prev[prev.length - 1]?).getD 0) (3 + k)) := by
      rw [show 3 + (k + 1) = (3 + k) + 1 by omega,
        threeLetterSatSeq_succ (cyclicWord 3 5) hk3, greedyCyclicLength_cyclicWord_five]
    have hdrop : (cyclicWord 3 4).drop 2 = [2, 0] := by rw [cyclicWord_three_four]; rfl
    have hx : (prev[prev.length - 2]?).getD 0 = k + 2 := by
      rw [List.getElem?_eq_getElem (by dsimp [prev]; omega), Option.getD_some,
        ih_val _ (by dsimp [prev]; omega)]
      have hlen_eq : prev.length - 2 = 2 * k + 2 := by dsimp [prev]; omega
      rw [hlen_eq]; dsimp [val5]; split_ifs <;> omega
    have hy : (prev[prev.length - 1]?).getD 0 = if k = 0 then 0 else k + 1 := by
      rw [List.getElem?_eq_getElem (by dsimp [prev]; omega), Option.getD_some,
        ih_val _ (by dsimp [prev]; omega)]
      have hlen_eq : prev.length - 1 = 2 * k + 3 := by dsimp [prev]; omega
      rw [hlen_eq]; dsimp [val5]
      rcases eq_or_ne k 0 with rfl | hk0
      · decide
      · split_ifs <;> omega
    have hmap : ((cyclicWord 3 4).drop 2).map
        (threeLetterSubst ((prev[prev.length - 2]?).getD 0)
          ((prev[prev.length - 1]?).getD 0) (3 + k)) = [3 + k, k + 2] := by
      rw [hdrop, List.map_cons, List.map_singleton, hx, threeLetterSubst_two, threeLetterSubst_zero]
    have hlen_new : (threeLetterSatSeq (cyclicWord 3 5) (3 + (k + 1))).length =
        2 * (3 + (k + 1)) - 2 := by
      rw [hsucc, List.length_append, hmap, ih_len]; simp; omega
    refine ⟨hlen_new, fun i hi ↦ ?_⟩
    have hfull : threeLetterSatSeq (cyclicWord 3 5) (3 + (k + 1)) = prev ++ [3 + k, k + 2] :=
      hsucc.trans (congrArg (prev ++ ·) hmap)
    by_cases hip : i < prev.length
    · rw [getElem_eq_of_eq hfull hi (by rw [← hfull]; exact hi), List.getElem_append_left hip]
      exact ih_val i hip
    · have hprev_len : prev.length = 2 * k + 4 := by dsimp [prev]; omega
      have hi' : i < prev.length + 2 := by
        have h := hi; rw [hfull, List.length_append] at h; simpa using h
      rcases (by omega : i = prev.length ∨ i = prev.length + 1) with rfl | rfl
      · have h0 : (prev ++ [3 + k, k + 2])[prev.length]'(by simp) = 3 + k := by simp
        rw [getElem_eq_of_eq hfull hi (by simp), h0, hprev_len]
        dsimp [val5]; split_ifs <;> omega
      · have h1 : (prev ++ [3 + k, k + 2])[prev.length + 1]'(by simp) = k + 2 := by simp
        rw [getElem_eq_of_eq hfull hi (by simp), h1, hprev_len]
        dsimp [val5]; split_ifs <;> omega

private lemma seqSat_cyclicWord_five_le (n : ℕ) : seqSat n (cyclicWord 3 5) ≤ 2 * n := by
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · simp
    · have hsat : IsSeqSaturated Set.univ (cyclicWord 3 5) [(0 : Fin 1)] := by
        have hdist : distinctLetterCount (cyclicWord 3 5) = 3 :=
          distinctLetterCount_cyclicWord_three (by omega)
        refine ⟨⟨by rw [hdist, isRSparse_iff_nodup_of_length_le (by simp)]; simp,
          fun _ _ ↦ trivial, fun i a _ ↦ Or.inl ?_⟩, avoidsSeq_of_length_lt (by simp)⟩
        rw [hdist, isRSparse_iff_nodup_of_length_le (by simp [length_insertAt])]
        have ha : a = (0 : Fin 1) := Subsingleton.elim a 0
        fin_cases i <;> simp [insertAt_def, ha]
      exact (seqSat_le_length_of_isSeqSaturated hsat).trans (by simp)
    · have hsat : IsSeqSaturated Set.univ (cyclicWord 3 5) [(0 : Fin 2), 1] := by
        have hdist : distinctLetterCount (cyclicWord 3 5) = 3 :=
          distinctLetterCount_cyclicWord_three (by omega)
        refine ⟨⟨by rw [hdist, isRSparse_iff_nodup_of_length_le (by simp)]; decide,
          fun _ _ ↦ trivial, fun i a _ ↦ Or.inl ?_⟩, avoidsSeq_of_length_lt (by simp)⟩
        rw [hdist, isRSparse_iff_nodup_of_length_le (by simp [length_insertAt])]
        fin_cases i <;> fin_cases a <;> decide
      exact (seqSat_le_length_of_isSeqSaturated hsat).trans (by simp)
  · have hdist : distinctLetterCount (cyclicWord 3 5) = 3 :=
      distinctLetterCount_cyclicWord_three (by omega)
    have hav : AvoidsSeq (threeLetterSatSeq (cyclicWord 3 5) n) (cyclicWord 3 5) := by
      intro hcont
      rw [containsSeqCopy_iff_exists_orderEmbedding] at hcont
      obtain ⟨e, he⟩ := hcont
      obtain ⟨_, hval⟩ := threeLetterSatSeq_five_formula n hn3
      have he03 : (threeLetterSatSeq (cyclicWord 3 5) n)[e ⟨0, by simp⟩] =
          (threeLetterSatSeq (cyclicWord 3 5) n)[e ⟨3, by simp⟩] :=
        (he ⟨0, by simp⟩ ⟨3, by simp⟩).mp (by simp [getElem_cyclicWord])
      have he14 : (threeLetterSatSeq (cyclicWord 3 5) n)[e ⟨1, by simp⟩] =
          (threeLetterSatSeq (cyclicWord 3 5) n)[e ⟨4, by simp⟩] :=
        (he ⟨1, by simp⟩ ⟨4, by simp⟩).mp (by simp [getElem_cyclicWord])
      rw [Fin.getElem_fin, Fin.getElem_fin, hval _ (e _).isLt, hval _ (e _).isLt] at he03 he14
      have h03 := val5_eq_imp (e.strictMono (Fin.mk_lt_mk.mpr (by omega : 0 < 3))) he03
      have h14 := val5_eq_imp (e.strictMono (Fin.mk_lt_mk.mpr (by omega : 1 < 4))) he14
      have h01 : (e ⟨0, by simp⟩).1 < (e ⟨1, by simp⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h12 : (e ⟨1, by simp⟩).1 < (e ⟨2, by simp⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h23 : (e ⟨2, by simp⟩).1 < (e ⟨3, by simp⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      omega
    have hsat : IsSeqSaturated Set.univ (cyclicWord 3 5)
        (threeLetterSatSeqFin (cyclicWord 3 5) n) :=
      ⟨isSeqSemisaturated_threeLetterSatSeqFin hdist n,
        (AvoidsSeq.congr_left (isSeqIso_threeLetterSatSeqFin _ n)).mpr hav⟩
    have hle := seqSat_le_length_of_isSeqSaturated hsat
    rw [length_threeLetterSatSeqFin, (threeLetterSatSeq_five_formula n hn3).1] at hle
    omega

/-- Proposition: for every `k : ℕ`, the cyclic
three-letter alternation `cyclicWord 3 k` (`abcabc...`) satisfies `Sat(n, u) = O(n)`. -/
theorem seqSat_cyclicWord_isBigO (k : ℕ) :
    (fun n : ℕ ↦ (seqSat n (cyclicWord 3 k) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  by_cases hk3 : k ≤ 3
  · rw [isBigO_nat_iff_exists_linear_bound (seqSat_zero _)]
    refine ⟨2, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact (seqSat_cyclicWord_three_le_three hk3 n).trans
        (Nat.le_mul_of_pos_right 2 (Nat.pos_of_ne_zero hn0))
  · rcases eq_or_ne k 4 with rfl | hk4
    · rw [isBigO_nat_iff_exists_linear_bound (seqSat_zero _)]
      exact ⟨1, fun n ↦ by simpa using seqSat_cyclicWord_four_le n⟩
    · rcases eq_or_ne k 5 with rfl | hk5
      · rw [isBigO_nat_iff_exists_linear_bound (seqSat_zero _)]
        exact ⟨2, seqSat_cyclicWord_five_le⟩
      · exact seqSat_cyclicWord_ge_six_isBigO (by omega)

/-- `ℕ`-valued cyclic word formulation of Proposition `\label{prop: generalized alternations}`. -/
theorem seqSat_cyclicWordNat_isBigO (k : ℕ) :
    (fun n : ℕ ↦ (seqSat n (cyclicWordNat 3 k) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have heq : (fun n : ℕ ↦ (seqSat n (cyclicWordNat 3 k) : ℝ)) =
      (fun n : ℕ ↦ (seqSat n (cyclicWord 3 k) : ℝ)) := by
    ext n; exact congrArg Nat.cast (seqSat_congr (isSeqIso_cyclicWord_cyclicWordNat 3 k).symm)
  exact heq ▸ seqSat_cyclicWord_isBigO k

/-! ### 4. Main Theorem -/

/-- Theorem: `Sat(n, u) = O(n)` holds whenever `u` falls into any of the
three families established in the paper:
1. generalized three-letter alternations `abcabc...` (`IsSeqIso u (cyclicWord 3 k)`),
2. irreducible double-ended patterns `aa...bb` of length at least `2`, or
3. strongly unbalanced three-letter patterns `abc...xyz` with cyclic ends and
   `cyclicBackwardCount u + 5 ≤ cyclicForwardCount u`. -/
theorem seqSat_isBigO_main_cases {β : Type*} {u : List β}
    (hu :
      (∃ k : ℕ, IsSeqIso u (cyclicWord 3 k)) ∨
      (IsSeqIrreducible u ∧ ∃ h : 2 ≤ u.length,
        u[0]'(by omega) = u[1]'(by omega) ∧
        u[u.length - 2]'(by omega) = u[u.length - 1]'(by omega)) ∨
      (distinctLetterCount u = 3 ∧ ∃ h : 3 ≤ u.length,
        [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup ∧
        (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
          ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
            (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
            (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (β × β × β)) ∧
        cyclicBackwardCount u + 5 ≤ cyclicForwardCount u)) :
    (fun n : ℕ ↦ (seqSat n u : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rcases hu with ⟨k, hiso⟩ | ⟨hu_irr, hlen2, hhead, hlast⟩ | ⟨hdist, hlen3, hnd, hend, hf01⟩
  · have heq : (fun n : ℕ ↦ (seqSat n u : ℝ)) = (fun n : ℕ ↦ (seqSat n (cyclicWord 3 k) : ℝ)) := by
      ext n; exact congrArg Nat.cast (seqSat_congr hiso)
    exact heq ▸ seqSat_cyclicWord_isBigO k
  · exact seqSat_isBigO_of_irreducible_doubleEnds hu_irr hlen2 hhead hlast
  · exact seqSat_isBigO_of_threeLetter_cyclicEnds hdist hlen3 hnd hend hf01

end Papers.arxiv_2512_17683
