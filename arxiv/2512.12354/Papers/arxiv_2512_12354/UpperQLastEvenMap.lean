module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354, https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12354.AuxiliaryBijections

import Mathlib.Data.Fintype.Sum

/-!
# Trailing-Part Decomposition and Bijection Maps for `Q_{\le k}(n)`

Formalizes the trailing-run list decomposition, the trailing-`1` bijection `\eqref{last1}`,
and the forward and inverse maps of the trailing-even bijection `\eqref{laste}` from Section 4 of
Brian Hopkins and Aram Tangboonduangjit, *"Arndt and Carlitz Compositions"*
(`ArndtCarlitz.tex`, `arXiv:2512.12354`):

- **Trailing-run list operations**:
  - `Papers.arxiv_2512_12354.eq_dropLast_append_of_getLast?`
  - `Papers.arxiv_2512_12354.stripLeading`
  - `Papers.arxiv_2512_12354.stripLeading_def`
  - `Papers.arxiv_2512_12354.stripLeading_nil`
  - `Papers.arxiv_2512_12354.stripLeading_cons`
  - `Papers.arxiv_2512_12354.splitTrailing`
  - `Papers.arxiv_2512_12354.splitTrailing_def`
  - `Papers.arxiv_2512_12354.splitTrailing_append_replicate`
  - `Papers.arxiv_2512_12354.splitTrailing_spec`
  - `Papers.arxiv_2512_12354.one_le_splitTrailing_of_getLast?`
- **Trailing-`1` bijection `\eqref{last1}`**:
  - `Papers.arxiv_2512_12354.upperQLastOneEquiv`
  - `Papers.arxiv_2512_12354.upperQLastOneEquiv_apply_blocks`
  - `Papers.arxiv_2512_12354.upperQLastOneEquiv_symm_apply_blocks`
  - `Papers.arxiv_2512_12354.upperQLastOneCount_succ`
- **Trailing-even bijection `\eqref{laste}` maps**:
  - `Papers.arxiv_2512_12354.upperQLastEvenSumFwd`
  - `Papers.arxiv_2512_12354.upperQLastEvenSumFwd_inr_inl_blocks`
  - `Papers.arxiv_2512_12354.upperQLastEvenSumFwd_inr_inr_blocks`
  - `Papers.arxiv_2512_12354.upperQLastEvenSumBwd`

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`), Section 4
(`\label{lek}`, `\eqref{last1}`, `\eqref{laste}`).
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

/-! ### List and suffix helpers -/

section Helpers

/-- Decompose a list whose last element is `some a` as `l.dropLast ++ [a]`. -/
theorem eq_dropLast_append_of_getLast? {α : Type*} :
    ∀ {l : List α} {a : α}, l.getLast? = some a → l = l.dropLast ++ [a]
  | [], _, h => by simp at h
  | [_], a, h => by simp_all
  | x :: y :: t, a, h => by
    have ih := eq_dropLast_append_of_getLast? (l := y :: t) (by simpa using h)
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_append]
    exact congrArg (x :: ·) ih

private lemma evenOne_sum_eq_sum_add_one {l : List EvenOnePart} :
    ((l ++ [EvenOnePart.one]).map EvenOnePart.val).sum = (l.map EvenOnePart.val).sum + 1 := by
  simp

private lemma evenOne_sum_append_replicate_one {l : List EvenOnePart} (v : ℕ) :
    ((l ++ List.replicate v EvenOnePart.one).map EvenOnePart.val).sum =
      (l.map EvenOnePart.val).sum + v := by
  simp [List.map_replicate, List.sum_replicate]

private lemma evenOne_sum_append_evenSucc {l : List EvenOnePart} (m : ℕ) :
    ((l ++ [EvenOnePart.evenSucc m]).map EvenOnePart.val).sum =
      (l.map EvenOnePart.val).sum + 2 * (m + 1) := by
  simp

end Helpers

/-! ### Trailing-run decomposition and `\eqref{last1}` -/

section UpperRecurrence

/-- Strip the maximal leading run of `x` from a list, returning `(rest, count)`. -/
def stripLeading (x : EvenOnePart) : List EvenOnePart → List EvenOnePart × ℕ
  | [] => ([], 0)
  | a :: t =>
      if a = x then
        let p := stripLeading x t
        (p.1, p.2 + 1)
      else (a :: t, 0)

theorem stripLeading_def (x : EvenOnePart) (l : List EvenOnePart) :
    stripLeading x l =
      match l with
      | [] => ([], 0)
      | a :: t =>
          if a = x then
            let p := stripLeading x t
            (p.1, p.2 + 1)
          else (a :: t, 0) := by
  cases l <;> rfl

@[simp, grind =] theorem stripLeading_nil (x : EvenOnePart) :
    stripLeading x [] = ([], 0) := rfl

@[simp, grind =] theorem stripLeading_cons (x a : EvenOnePart) (t : List EvenOnePart) :
    stripLeading x (a :: t) =
      if a = x then
        let p := stripLeading x t
        (p.1, p.2 + 1)
      else (a :: t, 0) := rfl

/-- Split a list at its maximal trailing run of `x`, returning `(prefix, count)`. -/
def splitTrailing (x : EvenOnePart) (l : List EvenOnePart) : List EvenOnePart × ℕ :=
  let p := stripLeading x l.reverse
  (p.1.reverse, p.2)

theorem splitTrailing_def (x : EvenOnePart) (l : List EvenOnePart) :
    splitTrailing x l = let p := stripLeading x l.reverse; (p.1.reverse, p.2) := rfl

private lemma stripLeading_replicate_append (x : EvenOnePart) :
    ∀ (v : ℕ) {r : List EvenOnePart}, r.head? ≠ some x →
      stripLeading x (List.replicate v x ++ r) = (r, v)
  | 0, [], _ => rfl
  | 0, a :: t, hr => by
    have hax : a ≠ x := fun h ↦ hr (by simp [h])
    simp [hax]
  | v + 1, r, hr => by
    rw [List.replicate_succ, List.cons_append, stripLeading_cons, ite_eq_left rfl,
      stripLeading_replicate_append x v hr]

@[simp] theorem splitTrailing_append_replicate (x : EvenOnePart)
    {c : List EvenOnePart} (hc : c.getLast? ≠ some x) (v : ℕ) :
    splitTrailing x (c ++ List.replicate v x) = (c, v) := by
  rw [splitTrailing_def, List.reverse_append, List.reverse_replicate,
    stripLeading_replicate_append x v (by simpa [List.head?_reverse] using hc)]
  simp

private lemma stripLeading_spec (x : EvenOnePart) :
    ∀ r : List EvenOnePart,
      r = List.replicate (stripLeading x r).2 x ++ (stripLeading x r).1 ∧
        (stripLeading x r).1.head? ≠ some x
  | [] => by simp
  | a :: t => by
    rw [stripLeading_cons]
    split_ifs with hax
    · subst hax
      obtain ⟨ih1, ih2⟩ := stripLeading_spec a t
      exact ⟨by conv_lhs => rw [ih1, ← List.cons_append, ← List.replicate_succ], ih2⟩
    · exact ⟨by simp, by simpa using hax⟩

/-- Characterization of `splitTrailing x l`: `l` splits as `prefix ++ replicate count x`
where `prefix` does not end with `x`. -/
theorem splitTrailing_spec (x : EvenOnePart) (l : List EvenOnePart) :
    l = (splitTrailing x l).1 ++ List.replicate (splitTrailing x l).2 x ∧
      (splitTrailing x l).1.getLast? ≠ some x := by
  obtain ⟨h1, h2⟩ := stripLeading_spec x l.reverse
  have h1' := congrArg List.reverse h1
  rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at h1'
  exact ⟨h1', by simpa [splitTrailing_def, List.getLast?_reverse] using h2⟩

/-- If `l` ends with `x`, then `splitTrailing x l` counts at least one trailing `x`. -/
theorem one_le_splitTrailing_of_getLast? {x : EvenOnePart} {l : List EvenOnePart}
    (h : l.getLast? = some x) : 1 ≤ (splitTrailing x l).2 := by
  obtain ⟨h1, h2⟩ := splitTrailing_spec x l
  by_contra h0
  have hz : (splitTrailing x l).2 = 0 := by omega
  rw [hz, List.replicate_zero, List.append_nil] at h1
  exact h2 (h1 ▸ h)

/-- Bijection `\eqref{last1}`: `Q^1_{\le k}(n + 1) ≃ Q_{\le k}(n)`. -/
def upperQLastOneEquiv (k n : ℕ) : UpperQLastOne k (n + 1) ≃ UpperQComposition k n where
  toFun q :=
    have hq := (isUpperQ_iff k q.1.1).mp q.1.2
    have heq := eq_dropLast_append_of_getLast? q.2
    have hdrop := upperQCond_dropLast_of_append_one (heq ▸ hq.1) (heq ▸ hq.2.1)
    have hsum : (q.1.1.blocks.dropLast.map EvenOnePart.val).sum = n := by
      have hs := q.1.1.blocks_sum
      conv_lhs at hs => rw [heq]
      rw [evenOne_sum_eq_sum_add_one] at hs
      omega
    ⟨⟨q.1.1.blocks.dropLast, hsum⟩, (isUpperQ_iff k _).mpr ⟨hdrop.1, hdrop.2.1, hdrop.2.2⟩⟩
  invFun q :=
    have hq := (isUpperQ_iff k q.1).mp q.2
    have hadd := upperQCond_append_one hq.1 hq.2.1 hq.2.2
    have hsum : ((q.1.blocks ++ [EvenOnePart.one]).map EvenOnePart.val).sum = n + 1 := by
      rw [evenOne_sum_eq_sum_add_one, q.1.blocks_sum]
    ⟨⟨⟨q.1.blocks ++ [EvenOnePart.one], hsum⟩,
      (isUpperQ_iff k _).mpr ⟨hadd.1, hadd.2.1, hadd.2.2⟩⟩, by simp⟩
  left_inv q := Subtype.ext (Subtype.ext (EvenOneComposition.ext
    (eq_dropLast_append_of_getLast? q.2).symm))
  right_inv q := Subtype.ext (EvenOneComposition.ext (by simp))

@[simp] theorem upperQLastOneEquiv_apply_blocks (k n : ℕ) (q : UpperQLastOne k (n + 1)) :
    (upperQLastOneEquiv k n q).1.blocks = q.1.1.blocks.dropLast := by rfl

@[simp] theorem upperQLastOneEquiv_symm_apply_blocks (k n : ℕ) (q : UpperQComposition k n) :
    ((upperQLastOneEquiv k n).symm q).1.1.blocks = q.1.blocks ++ [EvenOnePart.one] := by rfl

/-- Cardinality consequence of `\eqref{last1}`: `|Q^1_{\le k}(n + 1)| = q_{\le k}(n)`. -/
theorem upperQLastOneCount_succ (k n : ℕ) :
    upperQLastOneCount k (n + 1) = upperQCount k n := by
  rw [upperQLastOneCount_def, upperQCount_def, Fintype.card_congr (upperQLastOneEquiv k n)]

/-! ### Forward and inverse maps of `\eqref{laste}` -/

/-- Helper lemma for `\eqref{laste}` forward map when last part is `2` preceded by `1'`. -/
theorem lastEven_zero_prime_proofs {k n : ℕ} {q : UpperQLastEven k (n + k + 3)}
    (hlast : q.1.1.blocks.getLast? = some (EvenOnePart.evenSucc 0))
    (hprime : q.1.1.blocks.dropLast.getLast? = some EvenOnePart.onePrime) :
    let pre := q.1.1.blocks.dropLast
    let cu := splitTrailing EvenOnePart.onePrime pre
    ((cu.1 ++ List.replicate cu.2 EvenOnePart.one).map EvenOnePart.val).sum = n + k + 1 ∧
      upperQCondA (cu.1 ++ List.replicate cu.2 EvenOnePart.one) ∧
      upperQCondB k (cu.1 ++ List.replicate cu.2 EvenOnePart.one) ∧
      upperQCondC (cu.1 ++ List.replicate cu.2 EvenOnePart.one) := by
  intro pre cu
  have hq := (isUpperQ_iff k q.1.1).mp q.1.2
  have heq := eq_dropLast_append_of_getLast? hlast
  obtain ⟨c, u, _, _, _, hc', hc_eq, _, _, _, hA, hB, hC⟩ :=
    upperQCond_swap_trailing_onePrime_of_append_evenSucc (heq ▸ hq.1) (heq ▸ hq.2.1) hprime
  have hcu : splitTrailing EvenOnePart.onePrime q.1.1.blocks.dropLast = (c, u) := by
    rw [hc_eq]; exact splitTrailing_append_replicate EvenOnePart.onePrime hc' u
  have hsum_pre : (q.1.1.blocks.dropLast.map EvenOnePart.val).sum = n + k + 1 := by
    have hs := q.1.1.blocks_sum
    conv_lhs at hs => rw [heq]
    rw [evenOne_sum_append_evenSucc] at hs; omega
  have hsum :
      ((c ++ List.replicate u EvenOnePart.one).map EvenOnePart.val).sum = n + k + 1 := by
    simpa [hc_eq, List.map_replicate, List.sum_replicate] using hsum_pre
  dsimp only [cu, pre]; rw [hcu]; exact ⟨hsum, hA, hB, hC⟩

/-- Helper lemma for `\eqref{laste}` forward map when last part is `2` not preceded by `1'`. -/
theorem lastEven_zero_nonPrime_proofs {k n : ℕ} {q : UpperQLastEven k (n + k + 3)}
    (hlast : q.1.1.blocks.getLast? = some (EvenOnePart.evenSucc 0))
    (hnprime : q.1.1.blocks.dropLast.getLast? ≠ some EvenOnePart.onePrime) :
    (q.1.1.blocks.dropLast.map EvenOnePart.val).sum = n + k + 1 ∧
      upperQCondA q.1.1.blocks.dropLast ∧ upperQCondB k q.1.1.blocks.dropLast ∧
        upperQCondC q.1.1.blocks.dropLast := by
  have hq := (isUpperQ_iff k q.1.1).mp q.1.2
  have heq := eq_dropLast_append_of_getLast? hlast
  have hdrop := upperQCond_of_append_evenSucc_nonPrime (heq ▸ hq.1) (heq ▸ hq.2.1) hnprime
  have hsum : (q.1.1.blocks.dropLast.map EvenOnePart.val).sum = n + k + 1 := by
    have hs := q.1.1.blocks_sum
    conv_lhs at hs => rw [heq]
    rw [evenOne_sum_append_evenSucc] at hs; omega
  exact ⟨hsum, hdrop.1, hdrop.2.1, hdrop.2.2.1⟩

/-- Helper lemma for `\eqref{laste}` forward map when last part is `2 * (m' + 2) > 2`. -/
theorem lastEven_succ_proofs {k n m' : ℕ} {q : UpperQLastEven k (n + k + 3)}
    (hlast : q.1.1.blocks.getLast? = some (EvenOnePart.evenSucc (m' + 1))) :
    ((q.1.1.blocks.dropLast ++ [EvenOnePart.evenSucc m']).map EvenOnePart.val).sum = n + k + 1 ∧
      upperQCondA (q.1.1.blocks.dropLast ++ [EvenOnePart.evenSucc m']) ∧
      upperQCondB k (q.1.1.blocks.dropLast ++ [EvenOnePart.evenSucc m']) ∧
      upperQCondC (q.1.1.blocks.dropLast ++ [EvenOnePart.evenSucc m']) := by
  have hq := (isUpperQ_iff k q.1.1).mp q.1.2
  have heq := eq_dropLast_append_of_getLast? hlast
  have hrep := upperQCond_append_evenSucc_of_append_evenSucc (m' := m') (heq ▸ hq.1) (heq ▸ hq.2.1)
  have hsum :
      ((q.1.1.blocks.dropLast ++ [EvenOnePart.evenSucc m']).map EvenOnePart.val).sum =
        n + k + 1 := by
    have hs := q.1.1.blocks_sum
    conv_lhs at hs => rw [heq]
    rw [evenOne_sum_append_evenSucc] at hs
    rw [evenOne_sum_append_evenSucc]; omega
  exact ⟨hsum, hrep⟩

/-- Helper lemma for `\eqref{laste}` forward map appending `(k + 1)` copies of `1`. -/
theorem append_rep_ones_proofs {k n : ℕ} (q : UpperQComposition k n) :
    ((q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one).map EvenOnePart.val).sum =
        n + k + 1 ∧
      upperQCondA (q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one) ∧
      upperQCondB k (q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one) ∧
      upperQCondC (q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one) := by
  have hq := (isUpperQ_iff k q.1).mp q.2
  have hsum :
      ((q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one).map EvenOnePart.val).sum =
        n + k + 1 := by
    rw [evenOne_sum_append_replicate_one, q.1.blocks_sum]; omega
  exact ⟨hsum, upperQCond_append_replicate_one (by omega) hq.1 hq.2.1 hq.2.2⟩

/-- Helper lemma for `\eqref{laste}` inverse map appending `2` to an even-ending list. -/
theorem bwd_even_append_zero_proofs {k n m : ℕ} {q : UpperQComposition k (n + k + 1)}
    (hlast : q.1.blocks.getLast? = some (EvenOnePart.evenSucc m)) :
    ((q.1.blocks ++ [EvenOnePart.evenSucc 0]).map EvenOnePart.val).sum = n + k + 3 ∧
      upperQCondA (q.1.blocks ++ [EvenOnePart.evenSucc 0]) ∧
      upperQCondB k (q.1.blocks ++ [EvenOnePart.evenSucc 0]) ∧
      upperQCondC (q.1.blocks ++ [EvenOnePart.evenSucc 0]) := by
  have hq := (isUpperQ_iff k q.1).mp q.2
  have heq := eq_dropLast_append_of_getLast? hlast
  have happ := upperQCond_append_evenSucc_of_even (m' := 0) (heq ▸ hq.1) (heq ▸ hq.2.1)
  have hsum :
      ((q.1.blocks ++ [EvenOnePart.evenSucc 0]).map EvenOnePart.val).sum = n + k + 3 := by
    rw [evenOne_sum_append_evenSucc, q.1.blocks_sum]
  exact ⟨hsum, by simpa [← heq] using happ⟩

/-- Prefix before trailing `1`s in an `UpperQComposition` cannot end in `1'`. -/
theorem splitTrailing_one_nonPrime {k n : ℕ} {q : UpperQComposition k n} :
    (splitTrailing EvenOnePart.one q.1.blocks).1.getLast? ≠ some EvenOnePart.onePrime := by
  have hq := (isUpperQ_iff k q.1).mp q.2
  obtain ⟨heq, _⟩ := splitTrailing_spec EvenOnePart.one q.1.blocks
  cases hv : (splitTrailing EvenOnePart.one q.1.blocks).2 with
  | zero =>
    rw [hv, List.replicate_zero, List.append_nil] at heq
    exact heq ▸ hq.2.2
  | succ v' =>
    intro hprime
    rw [heq, upperQCondA_append_iff] at hq
    exact hq.1.2.2 EvenOnePart.onePrime EvenOnePart.one hprime
      (by simp [hv, List.replicate_succ]) (Or.inr ⟨rfl, rfl⟩)

/-- Helper lemma for `\eqref{laste}` inverse map when trailing run of `1`s has length `≤ k`. -/
theorem bwd_ones_le_proofs {k n : ℕ} {q : UpperQComposition k (n + k + 1)}
    (hlast : q.1.blocks.getLast? = some EvenOnePart.one)
    (hv : (splitTrailing EvenOnePart.one q.1.blocks).2 ≤ k) :
    ((q.1.blocks ++ [EvenOnePart.evenSucc 0]).map EvenOnePart.val).sum = n + k + 3 ∧
      upperQCondA (q.1.blocks ++ [EvenOnePart.evenSucc 0]) ∧
      upperQCondB k (q.1.blocks ++ [EvenOnePart.evenSucc 0]) ∧
      upperQCondC (q.1.blocks ++ [EvenOnePart.evenSucc 0]) ∧
      upperQCondA (((splitTrailing EvenOnePart.one q.1.blocks).1 ++
        List.replicate (splitTrailing EvenOnePart.one q.1.blocks).2 EvenOnePart.onePrime) ++
          [EvenOnePart.evenSucc 0]) ∧
      upperQCondB k (((splitTrailing EvenOnePart.one q.1.blocks).1 ++
        List.replicate (splitTrailing EvenOnePart.one q.1.blocks).2 EvenOnePart.onePrime) ++
          [EvenOnePart.evenSucc 0]) ∧
      upperQCondC (((splitTrailing EvenOnePart.one q.1.blocks).1 ++
        List.replicate (splitTrailing EvenOnePart.one q.1.blocks).2 EvenOnePart.onePrime) ++
          [EvenOnePart.evenSucc 0]) := by
  have hq := (isUpperQ_iff k q.1).mp q.2
  obtain ⟨heq, hc1⟩ := splitTrailing_spec EvenOnePart.one q.1.blocks
  have hboth := upperQCond_append_evenSucc_of_trailing_ones_le (m := 0)
    (one_le_splitTrailing_of_getLast? hlast) hv hc1 splitTrailing_one_nonPrime
    (heq ▸ hq.1) (heq ▸ hq.2.1)
  have hsum :
      ((q.1.blocks ++ [EvenOnePart.evenSucc 0]).map EvenOnePart.val).sum = n + k + 3 := by
    rw [evenOne_sum_append_evenSucc, q.1.blocks_sum]
  exact ⟨hsum, by simpa [← heq] using hboth.1.1, by simpa [← heq] using hboth.1.2.1,
    by simpa [← heq] using hboth.1.2.2, hboth.2⟩

/-- Helper lemma for `\eqref{laste}` inverse map when trailing run of `1`s has length `> k`. -/
theorem bwd_ones_gt_proofs {k n : ℕ} {q : UpperQComposition k (n + k + 1)}
    (hlast : q.1.blocks.getLast? = some EvenOnePart.one)
    (hv : ¬ (splitTrailing EvenOnePart.one q.1.blocks).2 ≤ k) :
    let cv := splitTrailing EvenOnePart.one q.1.blocks
    ((cv.1 ++ List.replicate (cv.2 - (k + 1)) EvenOnePart.one).map EvenOnePart.val).sum = n ∧
      upperQCondA (cv.1 ++ List.replicate (cv.2 - (k + 1)) EvenOnePart.one) ∧
      upperQCondB k (cv.1 ++ List.replicate (cv.2 - (k + 1)) EvenOnePart.one) ∧
      upperQCondC (cv.1 ++ List.replicate (cv.2 - (k + 1)) EvenOnePart.one) := by
  have hq := (isUpperQ_iff k q.1).mp q.2
  obtain ⟨heq, hc1⟩ := splitTrailing_spec EvenOnePart.one q.1.blocks
  have hrep := upperQCond_replace_trailing_ones (one_le_splitTrailing_of_getLast? hlast)
    ((splitTrailing EvenOnePart.one q.1.blocks).2 - (k + 1)) hc1 splitTrailing_one_nonPrime
    (heq ▸ hq.1) (heq ▸ hq.2.1)
  have hsum_q : ((splitTrailing EvenOnePart.one q.1.blocks).1.map EvenOnePart.val).sum +
      (splitTrailing EvenOnePart.one q.1.blocks).2 = n + k + 1 := by
    have hs := q.1.blocks_sum
    conv_lhs at hs => rw [heq]
    rwa [evenOne_sum_append_replicate_one] at hs
  refine ⟨?_, hrep⟩
  rw [evenOne_sum_append_replicate_one]; omega

/-- Helper lemma for `\eqref{laste}` inverse map incrementing the final even part by `2`. -/
theorem bwd_inr_even_proofs {k n m : ℕ} {q : UpperQComposition k (n + k + 1)}
    (hlast : q.1.blocks.getLast? = some (EvenOnePart.evenSucc m)) :
    ((q.1.blocks.dropLast ++ [EvenOnePart.evenSucc (m + 1)]).map EvenOnePart.val).sum =
        n + k + 3 ∧
      upperQCondA (q.1.blocks.dropLast ++ [EvenOnePart.evenSucc (m + 1)]) ∧
      upperQCondB k (q.1.blocks.dropLast ++ [EvenOnePart.evenSucc (m + 1)]) ∧
      upperQCondC (q.1.blocks.dropLast ++ [EvenOnePart.evenSucc (m + 1)]) := by
  have hq := (isUpperQ_iff k q.1).mp q.2
  have heq := eq_dropLast_append_of_getLast? hlast
  have hrep := upperQCond_append_evenSucc_of_append_evenSucc (m' := m + 1)
    (heq ▸ hq.1) (heq ▸ hq.2.1)
  have hsum : ((q.1.blocks.dropLast ++ [EvenOnePart.evenSucc (m + 1)]).map EvenOnePart.val).sum =
      n + k + 3 := by
    have hs := q.1.blocks_sum
    conv_lhs at hs => rw [heq]
    rw [evenOne_sum_append_evenSucc] at hs
    rw [evenOne_sum_append_evenSucc]; omega
  exact ⟨hsum, hrep⟩

/-- Sum preservation for replacing trailing `1^v` with `(1')^v` followed by `2`. -/
theorem bwd_inr_ones_le_sum {k n : ℕ} {q : UpperQComposition k (n + k + 1)}
    (hsum_all : ((q.1.blocks ++ [EvenOnePart.evenSucc 0]).map EvenOnePart.val).sum = n + k + 3) :
    (((splitTrailing EvenOnePart.one q.1.blocks).1 ++
      List.replicate (splitTrailing EvenOnePart.one q.1.blocks).2 EvenOnePart.onePrime ++
      [EvenOnePart.evenSucc 0]).map EvenOnePart.val).sum = n + k + 3 := by
  obtain ⟨heq, _⟩ := splitTrailing_spec EvenOnePart.one q.1.blocks
  have h1 := evenOne_sum_append_replicate_one
    (l := (splitTrailing EvenOnePart.one q.1.blocks).1)
    (splitTrailing EvenOnePart.one q.1.blocks).2
  rw [← heq] at h1
  rw [evenOne_sum_append_evenSucc] at hsum_all ⊢
  rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    EvenOnePart.val_onePrime, smul_eq_mul, mul_one]
  omega

/-- Forward map of `\eqref{laste}` sending `Q^e_{\le k}(n + k + 3) ⊕ 2 Q_{\le k}(n)` into
`2 Q_{\le k}(n + k + 1)`. -/
def upperQLastEvenSumFwd (k n : ℕ) :
    UpperQLastEven k (n + k + 3) ⊕ (UpperQComposition k n ⊕ UpperQComposition k n) →
      UpperQComposition k (n + k + 1) ⊕ UpperQComposition k (n + k + 1)
  | Sum.inl q =>
    match hlast : q.1.1.blocks.getLast? with
    | some (EvenOnePart.evenSucc 0) =>
      if hp : q.1.1.blocks.dropLast.getLast? = some EvenOnePart.onePrime then
        let p := lastEven_zero_prime_proofs hlast hp
        Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩
      else
        let p := lastEven_zero_nonPrime_proofs hlast hp
        Sum.inl ⟨⟨q.1.1.blocks.dropLast, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩
    | some (EvenOnePart.evenSucc (m' + 1)) =>
      let p := lastEven_succ_proofs hlast
      Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩
    | some EvenOnePart.one => absurd hlast (by obtain ⟨m, hm⟩ := q.2; simp [hm])
    | some EvenOnePart.onePrime => absurd hlast (by obtain ⟨m, hm⟩ := q.2; simp [hm])
    | none => absurd hlast (by obtain ⟨m, hm⟩ := q.2; simp [hm])
  | Sum.inr (Sum.inl q) =>
    let p := append_rep_ones_proofs q
    Sum.inl ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩
  | Sum.inr (Sum.inr q) =>
    let p := append_rep_ones_proofs q
    Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩

/-- Branch equation lemma for `upperQLastEvenSumFwd` on `Sum.inl`. -/
theorem upperQLastEvenSumFwd_inl (k n : ℕ) (q : UpperQLastEven k (n + k + 3)) :
    upperQLastEvenSumFwd k n (Sum.inl q) =
      match hlast : q.1.1.blocks.getLast? with
      | some (EvenOnePart.evenSucc 0) =>
        if hp : q.1.1.blocks.dropLast.getLast? = some EvenOnePart.onePrime then
          let p := lastEven_zero_prime_proofs hlast hp
          Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩
        else
          let p := lastEven_zero_nonPrime_proofs hlast hp
          Sum.inl ⟨⟨q.1.1.blocks.dropLast, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩
      | some (EvenOnePart.evenSucc (m' + 1)) =>
        let p := lastEven_succ_proofs hlast
        Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩
      | some EvenOnePart.one => absurd hlast (by obtain ⟨m, hm⟩ := q.2; simp [hm])
      | some EvenOnePart.onePrime => absurd hlast (by obtain ⟨m, hm⟩ := q.2; simp [hm])
      | none => absurd hlast (by obtain ⟨m, hm⟩ := q.2; simp [hm]) := rfl

/-- Branch equation lemma for `upperQLastEvenSumFwd` on `Sum.inr (Sum.inl _)`. -/
theorem upperQLastEvenSumFwd_inr_inl (k n : ℕ) (q : UpperQComposition k n) :
    upperQLastEvenSumFwd k n (Sum.inr (Sum.inl q)) =
      let p := append_rep_ones_proofs q
      Sum.inl ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩ := rfl

/-- Branch equation lemma for `upperQLastEvenSumFwd` on `Sum.inr (Sum.inr _)`. -/
theorem upperQLastEvenSumFwd_inr_inr (k n : ℕ) (q : UpperQComposition k n) :
    upperQLastEvenSumFwd k n (Sum.inr (Sum.inr q)) =
      let p := append_rep_ones_proofs q
      Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩ := rfl

@[simp] theorem upperQLastEvenSumFwd_inr_inl_blocks (k n : ℕ) (q : UpperQComposition k n) :
    ((upperQLastEvenSumFwd k n (Sum.inr (Sum.inl q))).elim
      (fun x ↦ x.1.blocks) (fun x ↦ x.1.blocks)) =
      q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one := by rfl

@[simp] theorem upperQLastEvenSumFwd_inr_inr_blocks (k n : ℕ) (q : UpperQComposition k n) :
    ((upperQLastEvenSumFwd k n (Sum.inr (Sum.inr q))).elim
      (fun x ↦ x.1.blocks) (fun x ↦ x.1.blocks)) =
      q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one := by rfl

/-- Inverse map of `\eqref{laste}` sending `2 Q_{\le k}(n + k + 1)` into
`Q^e_{\le k}(n + k + 3) ⊕ 2 Q_{\le k}(n)`. -/
def upperQLastEvenSumBwd (k n : ℕ) :
    UpperQComposition k (n + k + 1) ⊕ UpperQComposition k (n + k + 1) →
      UpperQLastEven k (n + k + 3) ⊕ (UpperQComposition k n ⊕ UpperQComposition k n)
  | Sum.inl q =>
    match hlast : q.1.blocks.getLast? with
    | some (EvenOnePart.evenSucc _) =>
      let p := bwd_even_append_zero_proofs hlast
      Sum.inl ⟨⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩, ⟨0, by simp⟩⟩
    | some EvenOnePart.one =>
      if hv : (splitTrailing EvenOnePart.one q.1.blocks).2 ≤ k then
        let p := bwd_ones_le_proofs hlast hv
        Sum.inl ⟨⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩⟩, ⟨0, by simp⟩⟩
      else
        let p := bwd_ones_gt_proofs hlast hv
        Sum.inr (Sum.inl ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩)
    | some EvenOnePart.onePrime => absurd hlast ((isUpperQ_iff k q.1).mp q.2).2.2
    | none => absurd (List.getLast?_eq_none_iff.mp hlast) (q.1.blocks_ne_nil_of_pos (by omega))
  | Sum.inr q =>
    match hlast : q.1.blocks.getLast? with
    | some (EvenOnePart.evenSucc m) =>
      let p := bwd_inr_even_proofs hlast
      Sum.inl ⟨⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩, ⟨m + 1, by simp⟩⟩
    | some EvenOnePart.one =>
      if hv : (splitTrailing EvenOnePart.one q.1.blocks).2 ≤ k then
        let p := bwd_ones_le_proofs hlast hv
        Sum.inl ⟨⟨⟨_, bwd_inr_ones_le_sum p.1⟩, (isUpperQ_iff k _).mpr p.2.2.2.2⟩, ⟨0, by simp⟩⟩
      else
        let p := bwd_ones_gt_proofs hlast hv
        Sum.inr (Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩)
    | some EvenOnePart.onePrime => absurd hlast ((isUpperQ_iff k q.1).mp q.2).2.2
    | none => absurd (List.getLast?_eq_none_iff.mp hlast) (q.1.blocks_ne_nil_of_pos (by omega))

/-- Branch equation lemma for `upperQLastEvenSumBwd` on `Sum.inl`. -/
theorem upperQLastEvenSumBwd_inl (k n : ℕ) (q : UpperQComposition k (n + k + 1)) :
    upperQLastEvenSumBwd k n (Sum.inl q) =
      match hlast : q.1.blocks.getLast? with
      | some (EvenOnePart.evenSucc _) =>
        let p := bwd_even_append_zero_proofs hlast
        Sum.inl ⟨⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩, ⟨0, by simp⟩⟩
      | some EvenOnePart.one =>
        if hv : (splitTrailing EvenOnePart.one q.1.blocks).2 ≤ k then
          let p := bwd_ones_le_proofs hlast hv
          Sum.inl ⟨⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩⟩, ⟨0, by simp⟩⟩
        else
          let p := bwd_ones_gt_proofs hlast hv
          Sum.inr (Sum.inl ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩)
      | some EvenOnePart.onePrime => absurd hlast ((isUpperQ_iff k q.1).mp q.2).2.2
      | none =>
        absurd (List.getLast?_eq_none_iff.mp hlast) (q.1.blocks_ne_nil_of_pos (by omega)) := rfl

/-- Branch equation lemma for `upperQLastEvenSumBwd` on `Sum.inr`. -/
theorem upperQLastEvenSumBwd_inr (k n : ℕ) (q : UpperQComposition k (n + k + 1)) :
    upperQLastEvenSumBwd k n (Sum.inr q) =
      match hlast : q.1.blocks.getLast? with
      | some (EvenOnePart.evenSucc m) =>
        let p := bwd_inr_even_proofs hlast
        Sum.inl ⟨⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩, ⟨m + 1, by simp⟩⟩
      | some EvenOnePart.one =>
        if hv : (splitTrailing EvenOnePart.one q.1.blocks).2 ≤ k then
          let p := bwd_ones_le_proofs hlast hv
          Sum.inl ⟨⟨⟨_, bwd_inr_ones_le_sum p.1⟩, (isUpperQ_iff k _).mpr p.2.2.2.2⟩, ⟨0, by simp⟩⟩
        else
          let p := bwd_ones_gt_proofs hlast hv
          Sum.inr (Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩)
      | some EvenOnePart.onePrime => absurd hlast ((isUpperQ_iff k q.1).mp q.2).2.2
      | none =>
        absurd (List.getLast?_eq_none_iff.mp hlast) (q.1.blocks_ne_nil_of_pos (by omega)) := rfl

end UpperRecurrence

end Papers.arxiv_2512_12354
