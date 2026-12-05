module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Ernest Bognini, Hamdi Ammar, "A new
   factorization of the generalized period-doubling sequences through kernel words and gaps
   sequences", arXiv:2511.20881 (v1), https://arxiv.org/abs/2511.20881. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20881.Defs

/-!
# Longest Common Prefixes of Shifted Word Products and Mirror-Word Factorization

Longest common prefix formulas for shifted descending products of finite generalized
period-doubling words and the infinite mirror-word product factorization of `genPeriodDoublingSeq`,
formalizing K. Ernest Bognini and Hamdi Ammar, *A new factorization of the generalized
period-doubling sequences through kernel words and gaps sequences* (`arXiv:2511.20881v1`),
Section 3 (`\label{sec3}`, lines 350–398), under standard Lean axioms.

## Main declarations

- `genPeriodDoublingSubst_append_cons`, `commonPrefix_genPeriodDoublingSubst_of_divergent_prefix`,
  `zero_cons_tail_genPeriodDoublingWord`: boundary-letter expansion under `genPeriodDoublingSubst`,
  longest common prefix propagation across divergent letters, and leading-zero decomposition of
  `genPeriodDoublingWord`.
- `commonPrefix_descWordProd_append_genPeriodDoublingWord`,
  `not_isPrefix_descWordProd_genPeriodDoublingWord`,
  `commonPrefix_descWordProd_genPeriodDoublingWord`,
  `commonPrefix_descWordProd_genPeriodDoublingWord_of_add_one_le`: longest common prefix identities
  and non-prefix property for shifted descending products of period-doubling words against `W_n`.
- `isPrefix_genPeriodDoublingWord_three_one_two`, `commonPrefix_genPeriodDoublingWord_three_two_ne`,
  `isPrefix_genPeriodDoublingWord_sub_two_sub_one`,
  `commonPrefix_genPeriodDoublingWord_sub_two_append_ne`: boundary counterexamples at `n = k - 1`,
  `i = k - 1`.
- `reverse_genPeriodDoublingWord`, `genPeriodDoublingPalPrefix_succ_eq_append_reverse`,
  `palPrefix_eq_flatMap_reverse_genPeriodDoublingWord`,
  `flatMap_reverse_genPeriodDoublingWord_eq_infPrefix`,
  `infSlice_two_pow_sub_one_genPeriodDoublingSeq`, `genPeriodDoublingSeq_two_pow_sub_one_add`,
  `infWordProd_reverse_genPeriodDoublingWord`, `genPeriodDoublingSeq_eq_mirror_product`: finite and
  infinite mirror-word product factorizations of `genPeriodDoublingSeq`.

## Source correspondence

- `\label{T1}` (Section 3, Theorem 3, lines 350–386):
  `genPeriodDoublingSubst_append_cons`, `commonPrefix_genPeriodDoublingSubst_of_divergent_prefix`,
  `zero_cons_tail_genPeriodDoublingWord`,
  `commonPrefix_descWordProd_append_genPeriodDoublingWord`,
  `not_isPrefix_descWordProd_genPeriodDoublingWord`,
  `commonPrefix_descWordProd_genPeriodDoublingWord`,
  `commonPrefix_descWordProd_genPeriodDoublingWord_of_add_one_le`.
- Section 3, Theorem 4 (lines 387–398):
  `reverse_genPeriodDoublingWord`, `reverse_genPeriodDoublingWord_ne_nil`,
  `genPeriodDoublingPalPrefix_succ_eq_append_reverse`,
  `palPrefix_eq_flatMap_reverse_genPeriodDoublingWord`,
  `genPeriodDoublingPalPrefix_isPrefix_genPeriodDoublingWord_succ`,
  `flatMap_reverse_genPeriodDoublingWord_eq_infPrefix`,
  `infSlice_two_pow_sub_one_genPeriodDoublingSeq`, `genPeriodDoublingSeq_two_pow_sub_one_add`,
  `infWordProd_reverse_genPeriodDoublingWord`, `genPeriodDoublingSeq_eq_mirror_product`.

## Formalization Notes

- In Section 3, Theorem 3 (`\label{T1}`, lines 350–376), the hypothesis is stated as $n \ge k - 1$
  for $i \in \{1, \ldots, k - 1\}$. At $n = k - 1$, the lower index $n - k = -1$ of
  $\prod_{j = n - (i + 1)}^{n - k} W_j$ references an undefined word $W_{-1}$ (lines 372–376), and
  when $i = k - 1$ ($n - i = 0$), neither omitting negative indices nor truncating indices in `ℕ`
  yields $p_0 = \varepsilon$: $W_{k - 2}$ is already a nonempty prefix of $W_{k - 1}$
  (`isPrefix_genPeriodDoublingWord_three_one_two`,
  `commonPrefix_genPeriodDoublingWord_three_two_ne`,
  `isPrefix_genPeriodDoublingWord_sub_two_sub_one`,
  `commonPrefix_genPeriodDoublingWord_sub_two_append_ne`). All product indices are nonnegative and
  the identity holds unconditionally for $n \ge k$
  (`commonPrefix_descWordProd_genPeriodDoublingWord`), and also at $n = k - 1$ for
  $1 \le i \le k - 2$ when the negative index is omitted
  (`commonPrefix_descWordProd_genPeriodDoublingWord_of_add_one_le`).
-/

public section

namespace Papers.arxiv_2511_20881

open List InfiniteWord TauCeti

/-! ### 1. Longest Common Prefixes of Shifted Word Products -/

section LongestCommonPrefix

/-- Action of `genPeriodDoublingSubst k` on `p ++ a :: u` isolating the boundary letter `a`. -/
theorem genPeriodDoublingSubst_append_cons (k : ℕ) [NeZero k] (p : List (Fin k)) (a : Fin k)
    (u : List (Fin k)) :
    genPeriodDoublingSubst k (p ++ a :: u) =
      (genPeriodDoublingSubst k p ++ [0]) ++
        genPeriodDoublingExchange a :: genPeriodDoublingSubst k u := by
  rw [genPeriodDoublingSubst_append, genPeriodDoublingSubst_cons]; simp [List.append_assoc]

/-- Longest common prefix law for `genPeriodDoublingSubst k` on words diverging after `p`. -/
theorem commonPrefix_genPeriodDoublingSubst_of_divergent_prefix {k : ℕ} [NeZero k] {a b : Fin k}
    (hab : a ≠ b) (p u w : List (Fin k)) :
    commonPrefix (genPeriodDoublingSubst k (p ++ a :: u))
        (genPeriodDoublingSubst k (p ++ b :: w)) = genPeriodDoublingSubst k p ++ [0] := by
  rw [genPeriodDoublingSubst_append_cons, genPeriodDoublingSubst_append_cons]
  exact commonPrefix_append_cons_ne (genPeriodDoublingExchange_injective.ne hab) _ _ _

private lemma iterate_genPeriodDoublingSubst_palPrefix_cons (k : ℕ) [NeZero k] (m l : ℕ)
    (a : Fin k) (u : List (Fin k)) :
    ∃ r : List (Fin k),
      (genPeriodDoublingSubst k)^[m] (genPeriodDoublingPalPrefix k l ++ a :: u) =
        genPeriodDoublingPalPrefix k (l + m) ++ (@genPeriodDoublingExchange k)^[m] a :: r := by
  induction m with
  | zero => exact ⟨u, rfl⟩
  | succ m ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨genPeriodDoublingSubst k r, ?_⟩
    rw [Function.iterate_succ_apply', hr, genPeriodDoublingSubst_append_cons,
      ← genPeriodDoublingPalPrefix_succ_eq_subst_append_zero, Function.iterate_succ_apply']
    rfl

private lemma iterate_genPeriodDoublingSubst_nil (k : ℕ) [NeZero k] (m : ℕ) :
    (genPeriodDoublingSubst k)^[m] [] = [] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, genPeriodDoublingSubst_nil]

private lemma iterate_genPeriodDoublingSubst_word (k : ℕ) [NeZero k] (m j : ℕ) :
    (genPeriodDoublingSubst k)^[m] (genPeriodDoublingWord k j) =
      genPeriodDoublingWord k (j + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, genPeriodDoublingSubst_genPeriodDoublingWord,
      Nat.add_assoc]

private lemma iterate_genPeriodDoublingSubst_descWordProd (k : ℕ) [NeZero k] (m hi lo : ℕ) :
    (genPeriodDoublingSubst k)^[m] (descWordProd (genPeriodDoublingWord k) hi lo) =
      descWordProd (genPeriodDoublingWord k) (hi + m) (lo + m) := by
  induction hi with
  | zero =>
    rcases eq_or_ne lo 0 with rfl | hlo
    · rw [Nat.zero_add, descWordProd_self, descWordProd_self,
        iterate_genPeriodDoublingSubst_word, Nat.zero_add]
    · rw [descWordProd_of_lt _ (by omega), descWordProd_of_lt _ (by omega),
        iterate_genPeriodDoublingSubst_nil]
  | succ hi ih =>
    by_cases hle : lo ≤ hi + 1
    · rw [descWordProd_succ_left _ hle, iterate_genPeriodDoublingSubst_append,
        iterate_genPeriodDoublingSubst_word, ih, Nat.add_right_comm hi 1 m,
        ← descWordProd_succ_left _ (by omega)]
    · rw [descWordProd_of_lt _ (by omega), descWordProd_of_lt _ (by omega),
        iterate_genPeriodDoublingSubst_nil]

/-- Every finite period-doubling word `genPeriodDoublingWord k n` is nonempty. -/
theorem genPeriodDoublingWord_ne_nil (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingWord k n ≠ [] :=
  List.length_pos_iff.mp (by rw [length_genPeriodDoublingWord]; exact Nat.two_pow_pos n)

/-- Every period-doubling word `genPeriodDoublingWord k n` begins with `0`. -/
theorem zero_cons_tail_genPeriodDoublingWord (k : ℕ) [NeZero k] (n : ℕ) :
    (0 : Fin k) :: (genPeriodDoublingWord k n).tail = genPeriodDoublingWord k n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← genPeriodDoublingSubst_genPeriodDoublingWord]
    exact zero_cons_tail_genPeriodDoublingSubst (genPeriodDoublingWord_ne_nil k n)

private lemma commonPrefix_descWordProd_append_extra {k n i : ℕ} [NeZero k]
    (hn : k ≤ n) (hi1 : 1 ≤ i) (hik : i ≤ k - 1) (extra : List (Fin k)) :
    commonPrefix
        (descWordProd (genPeriodDoublingWord k) (n - (i + 1)) (n - k) ++
          genPeriodDoublingWord k (n - 1) ++ (genPeriodDoublingSubst k)^[n - k] extra)
        (genPeriodDoublingWord k n) = genPeriodDoublingPalPrefix k (n - i) := by
  let m := n - k
  have hpal : descWordProd (genPeriodDoublingWord k) (k - (i + 1)) 0 =
      genPeriodDoublingPalPrefix k (k - i) := by
    rw [show k - (i + 1) = k - i - 1 by omega,
      ← genPeriodDoublingPalPrefix_succ_eq_descWordProd, show k - i - 1 + 1 = k - i by omega]
  have hbase_lhs :
      (descWordProd (genPeriodDoublingWord k) (k - (i + 1)) 0 ++
          genPeriodDoublingWord k (k - 1)) ++ extra =
      genPeriodDoublingPalPrefix k (k - i) ++
        (0 : Fin k) :: ((genPeriodDoublingWord k (k - 1)).tail ++ extra) := by
    conv_lhs => rw [hpal, ← zero_cons_tail_genPeriodDoublingWord k (k - 1)]
    rw [List.append_assoc, List.cons_append]
  have hpref : genPeriodDoublingPalPrefix k (k - i + 1) <+: genPeriodDoublingWord k k := by
    rw [genPeriodDoublingPalPrefix_eq_infPrefix, genPeriodDoublingWord_eq_infPrefix]
    exact List.infPrefix_prefix_of_le
      ((Nat.sub_le _ 1).trans (Nat.pow_le_pow_right (by omega) (by omega : k - i + 1 ≤ k)))
  rcases hpref with ⟨s, hs⟩
  have hbase_rhs : genPeriodDoublingWord k k =
      genPeriodDoublingPalPrefix k (k - i) ++
        pdLetter k (k - i) :: (genPeriodDoublingPalPrefix k (k - i) ++ s) := by
    rw [← hs, genPeriodDoublingPalPrefix_succ]; simp [List.append_assoc]
  have hlhs_iter :
      descWordProd (genPeriodDoublingWord k) (n - (i + 1)) (n - k) ++
          genPeriodDoublingWord k (n - 1) ++ (genPeriodDoublingSubst k)^[m] extra =
      (genPeriodDoublingSubst k)^[m]
        ((descWordProd (genPeriodDoublingWord k) (k - (i + 1)) 0 ++
            genPeriodDoublingWord k (k - 1)) ++ extra) := by
    rw [iterate_genPeriodDoublingSubst_append, iterate_genPeriodDoublingSubst_append,
      iterate_genPeriodDoublingSubst_descWordProd, iterate_genPeriodDoublingSubst_word,
      show k - (i + 1) + m = n - (i + 1) by omega, Nat.zero_add, show k - 1 + m = n - 1 by omega]
  have hrhs_iter :
      genPeriodDoublingWord k n = (genPeriodDoublingSubst k)^[m] (genPeriodDoublingWord k k) := by
    rw [iterate_genPeriodDoublingSubst_word, show k + m = n by omega]
  obtain ⟨r₁, hr₁⟩ := iterate_genPeriodDoublingSubst_palPrefix_cons k m (k - i) 0
    ((genPeriodDoublingWord k (k - 1)).tail ++ extra)
  obtain ⟨r₂, hr₂⟩ := iterate_genPeriodDoublingSubst_palPrefix_cons k m (k - i)
    (pdLetter k (k - i)) (genPeriodDoublingPalPrefix k (k - i) ++ s)
  have hne_iter : (@genPeriodDoublingExchange k)^[m] 0 ≠
      (@genPeriodDoublingExchange k)^[m] (pdLetter k (k - i)) :=
    (genPeriodDoublingExchange_injective.iterate m).ne
      (pdLetter_ne_zero_of_pos_of_lt (by omega) (by omega)).symm
  rw [hlhs_iter, hbase_lhs, hr₁, hrhs_iter, hbase_rhs, hr₂, show k - i + m = n - i by omega]
  exact commonPrefix_append_cons_ne hne_iter _ _ _

/-- For `k ≤ n` and `1 ≤ i ≤ k - 1`, the longest common prefix of
`(∏_{l=n-(i+1)}^{n-k} W_l) ++ W_{n-1}` and `W_n` is `genPeriodDoublingPalPrefix k (n - i)`. -/
theorem commonPrefix_descWordProd_append_genPeriodDoublingWord {k n i : ℕ} [NeZero k]
    (hn : k ≤ n) (hi1 : 1 ≤ i) (hik : i ≤ k - 1) :
    commonPrefix
        (descWordProd (genPeriodDoublingWord k) (n - (i + 1)) (n - k) ++
          genPeriodDoublingWord k (n - 1))
        (genPeriodDoublingWord k n) = genPeriodDoublingPalPrefix k (n - i) := by
  simpa only [iterate_genPeriodDoublingSubst_nil, List.append_nil] using
    commonPrefix_descWordProd_append_extra hn hi1 hik []

/-- For `k ≤ n` and `1 ≤ i ≤ k - 1`, `(∏_{l=n-(i+1)}^{n-k} W_l) ++ W_{n-1}` is not a prefix of
`W_n`. -/
theorem not_isPrefix_descWordProd_genPeriodDoublingWord {k n i : ℕ} [NeZero k]
    (hn : k ≤ n) (hi1 : 1 ≤ i) (hik : i ≤ k - 1) :
    ¬ (descWordProd (genPeriodDoublingWord k) (n - (i + 1)) (n - k) ++
        genPeriodDoublingWord k (n - 1) <+: genPeriodDoublingWord k n) := by
  intro hpref
  have hle := (isPrefix_commonPrefix_iff.mpr ⟨List.prefix_refl _, hpref⟩).length_le
  rw [commonPrefix_descWordProd_append_genPeriodDoublingWord hn hi1 hik,
    length_genPeriodDoublingPalPrefix, List.length_append, length_genPeriodDoublingWord] at hle
  have hpow : 2 ^ (n - i) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ 2 ^ (n - i) := Nat.one_le_two_pow
  omega

/-- For `k ≤ n` and `1 ≤ i ≤ k - 1`, the longest common prefix of
`(∏_{j=n-(i+1)}^{n-k} W_j) ++ W_{n-1} ++ (∏_{j=n-2}^{n-i} W_j)` and `W_n` is
`genPeriodDoublingPalPrefix k (n - i)`. -/
theorem commonPrefix_descWordProd_genPeriodDoublingWord {k n i : ℕ} [NeZero k]
    (hn : k ≤ n) (hi1 : 1 ≤ i) (hik : i ≤ k - 1) :
    commonPrefix
        (descWordProd (genPeriodDoublingWord k) (n - (i + 1)) (n - k) ++
          genPeriodDoublingWord k (n - 1) ++
          descWordProd (genPeriodDoublingWord k) (n - 2) (n - i))
        (genPeriodDoublingWord k n) = genPeriodDoublingPalPrefix k (n - i) := by
  have htail : (genPeriodDoublingSubst k)^[n - k]
      (descWordProd (genPeriodDoublingWord k) (k - 2) (k - i)) =
      descWordProd (genPeriodDoublingWord k) (n - 2) (n - i) := by
    rw [iterate_genPeriodDoublingSubst_descWordProd, show k - 2 + (n - k) = n - 2 by omega,
      show k - i + (n - k) = n - i by omega]
  simpa only [htail] using commonPrefix_descWordProd_append_extra hn hi1 hik
    (descWordProd (genPeriodDoublingWord k) (k - 2) (k - i))

/-- Extended longest common prefix formula covering `k - 1 ≤ n` whenever `i + 1 ≤ n` (including
`n = k - 1` with `1 ≤ i ≤ k - 2` when the negative lower index `-1` is replaced by `0`). -/
theorem commonPrefix_descWordProd_genPeriodDoublingWord_of_add_one_le {k n i : ℕ} [NeZero k]
    (hn : k - 1 ≤ n) (hi1 : 1 ≤ i) (hik : i ≤ k - 1) (hin : i + 1 ≤ n) :
    commonPrefix
        (descWordProd (genPeriodDoublingWord k) (n - (i + 1)) (n - k) ++
          genPeriodDoublingWord k (n - 1) ++
          descWordProd (genPeriodDoublingWord k) (n - 2) (n - i))
        (genPeriodDoublingWord k n) = genPeriodDoublingPalPrefix k (n - i) := by
  rcases le_or_gt k n with hkn | hnk
  · exact commonPrefix_descWordProd_genPeriodDoublingWord hkn hi1 hik
  · have hneq : n = k - 1 := by omega
    subst hneq
    have hnk0 : (k - 1) - k = 0 := by omega
    have hpal : descWordProd (genPeriodDoublingWord k) (k - 1 - (i + 1)) 0 =
        genPeriodDoublingPalPrefix k (k - 1 - i) := by
      rw [show k - 1 - (i + 1) = k - 1 - i - 1 by omega,
        ← genPeriodDoublingPalPrefix_succ_eq_descWordProd,
        show k - 1 - i - 1 + 1 = k - 1 - i by omega]
    have hlhs :
        descWordProd (genPeriodDoublingWord k) (k - 1 - (i + 1)) ((k - 1) - k) ++
            genPeriodDoublingWord k (k - 1 - 1) ++
            descWordProd (genPeriodDoublingWord k) (k - 1 - 2) (k - 1 - i) =
          genPeriodDoublingPalPrefix k (k - 1 - i) ++
            (0 : Fin k) :: ((genPeriodDoublingWord k (k - 1 - 1)).tail ++
              descWordProd (genPeriodDoublingWord k) (k - 1 - 2) (k - 1 - i)) := by
      rw [hnk0, hpal, List.append_assoc]
      conv_lhs => rw [← zero_cons_tail_genPeriodDoublingWord k (k - 1 - 1)]
      rw [List.cons_append]
    have hpref :
        genPeriodDoublingPalPrefix k (k - 1 - i + 1) <+: genPeriodDoublingWord k (k - 1) := by
      rw [genPeriodDoublingPalPrefix_eq_infPrefix, genPeriodDoublingWord_eq_infPrefix]
      exact List.infPrefix_prefix_of_le
        ((Nat.sub_le _ 1).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    rcases hpref with ⟨s, hs⟩
    have hrhs : genPeriodDoublingWord k (k - 1) =
        genPeriodDoublingPalPrefix k (k - 1 - i) ++
          pdLetter k (k - 1 - i) :: (genPeriodDoublingPalPrefix k (k - 1 - i) ++ s) := by
      rw [← hs, genPeriodDoublingPalPrefix_succ]; simp [List.append_assoc]
    have hne : (0 : Fin k) ≠ pdLetter k (k - 1 - i) :=
      (pdLetter_ne_zero_of_pos_of_lt (by omega) (by omega)).symm
    rw [hlhs, hrhs]
    exact commonPrefix_append_cons_ne hne _ _ _

/-- For every `k ≥ 1`, `W_{k - 2}` is a prefix of `W_{k - 1}`. -/
theorem isPrefix_genPeriodDoublingWord_sub_two_sub_one (k : ℕ) [NeZero k] :
    genPeriodDoublingWord k (k - 2) <+: genPeriodDoublingWord k (k - 1) := by
  rw [genPeriodDoublingWord_eq_infPrefix, genPeriodDoublingWord_eq_infPrefix]
  exact List.infPrefix_prefix_of_le (Nat.pow_le_pow_right (by omega) (by omega))

/-- For every `k ≥ 1` and trailing suffix `extra`, `W_{k - 2} ++ extra` and `W_{k - 1}` both begin
with `0`, so their longest common prefix is never `genPeriodDoublingPalPrefix k 0 = []`. -/
theorem commonPrefix_genPeriodDoublingWord_sub_two_append_ne (k : ℕ) [NeZero k]
    (extra : List (Fin k)) :
    commonPrefix (genPeriodDoublingWord k (k - 2) ++ extra) (genPeriodDoublingWord k (k - 1)) ≠
      genPeriodDoublingPalPrefix k 0 := by
  rw [← zero_cons_tail_genPeriodDoublingWord k (k - 2),
    ← zero_cons_tail_genPeriodDoublingWord k (k - 1), List.cons_append]
  simp

/-- At the boundary `n = k - 1` (`k = 3`, `n = 2`, `i = 2`), `W_1 = [0, 1]` is a prefix of
`W_2 = [0, 1, 0, 2]`. -/
theorem isPrefix_genPeriodDoublingWord_three_one_two :
    genPeriodDoublingWord 3 1 <+: genPeriodDoublingWord 3 2 :=
  isPrefix_genPeriodDoublingWord_sub_two_sub_one 3

/-- Boundary counterexample at `n = k - 1` (`k = 3`, `n = 2`, `i = 2`): neither omitting negative
indices (`W_1 ++ W_0`) nor evaluating `ℕ`-truncated bounds reproduces
`genPeriodDoublingPalPrefix 3 0 = []` as the longest common prefix with `W_2`. -/
theorem commonPrefix_genPeriodDoublingWord_three_two_ne :
    commonPrefix (genPeriodDoublingWord 3 1 ++ genPeriodDoublingWord 3 0)
        (genPeriodDoublingWord 3 2) ≠ genPeriodDoublingPalPrefix 3 0 ∧
      commonPrefix
        (descWordProd (genPeriodDoublingWord 3) (2 - 3) (2 - 3) ++
          genPeriodDoublingWord 3 1 ++
          descWordProd (genPeriodDoublingWord 3) (2 - 2) (2 - 2))
        (genPeriodDoublingWord 3 2) ≠ genPeriodDoublingPalPrefix 3 0 := by
  refine ⟨commonPrefix_genPeriodDoublingWord_sub_two_append_ne 3 (genPeriodDoublingWord 3 0), ?_⟩
  rw [show 2 - 3 = 0 by rfl, descWordProd_self, genPeriodDoublingWord_zero,
    ← zero_cons_tail_genPeriodDoublingWord 3 2]
  simp

end LongestCommonPrefix

/-! ### 2. Infinite Mirror-Word Product Factorization -/

section MirrorWordProduct

/-- Reversal `(genPeriodDoublingWord k n).reverse = pdLetter k n :: genPeriodDoublingPalPrefix k n`.
-/
theorem reverse_genPeriodDoublingWord (k : ℕ) [NeZero k] (n : ℕ) :
    (genPeriodDoublingWord k n).reverse = pdLetter k n :: genPeriodDoublingPalPrefix k n := by
  rw [genPeriodDoublingWord_eq_palPrefix_append, List.reverse_append, List.reverse_singleton,
    List.singleton_append,
    List.Palindrome.iff_reverse_eq.mp (palindrome_genPeriodDoublingPalPrefix k n)]

/-- Every reversed period-doubling word `(genPeriodDoublingWord k i).reverse` is nonempty. -/
theorem reverse_genPeriodDoublingWord_ne_nil (k : ℕ) [NeZero k] (i : ℕ) :
    (genPeriodDoublingWord k i).reverse ≠ [] := by
  rw [reverse_genPeriodDoublingWord]
  exact List.cons_ne_nil _ _

/-- Recurrence `p_{n+1} = p_n ++ (W_n).reverse` appending the mirror of `W_n`. -/
theorem genPeriodDoublingPalPrefix_succ_eq_append_reverse (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingPalPrefix k (n + 1) =
      genPeriodDoublingPalPrefix k n ++ (genPeriodDoublingWord k n).reverse := by
  rw [reverse_genPeriodDoublingWord, genPeriodDoublingPalPrefix_succ, List.append_assoc,
    List.singleton_append]

/-- Finite mirror-word product identity `W_0.reverse ++ ... ++ W_{n-1}.reverse = p_n`. -/
theorem palPrefix_eq_flatMap_reverse_genPeriodDoublingWord (k : ℕ) [NeZero k] (n : ℕ) :
    (List.range n).flatMap (fun i ↦ (genPeriodDoublingWord k i).reverse) =
      genPeriodDoublingPalPrefix k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      genPeriodDoublingPalPrefix_succ_eq_append_reverse]

@[grind =] lemma length_flatMap_reverse_genPeriodDoublingWord (k : ℕ) [NeZero k] (n : ℕ) :
    ((List.range n).flatMap (fun i ↦ (genPeriodDoublingWord k i).reverse)).length = 2 ^ n - 1 := by
  rw [palPrefix_eq_flatMap_reverse_genPeriodDoublingWord, length_genPeriodDoublingPalPrefix]

/-- For every `n : ℕ`, the palindromic prefix `genPeriodDoublingPalPrefix k n` is a prefix of
`genPeriodDoublingWord k (n + 1)`. -/
theorem genPeriodDoublingPalPrefix_isPrefix_genPeriodDoublingWord_succ (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingPalPrefix k n <+: genPeriodDoublingWord k (n + 1) := by
  rw [genPeriodDoublingWord_succ, genPeriodDoublingWord_eq_palPrefix_append, List.append_assoc]
  exact List.prefix_append _ _

/-- The partial mirror-word product `∏_{i=0}^{n-1} W_i.reverse` equals the length-`(2 ^ n - 1)`
prefix of `genPeriodDoublingSeq k`. -/
theorem flatMap_reverse_genPeriodDoublingWord_eq_infPrefix (k : ℕ) [NeZero k] (n : ℕ) :
    (List.range n).flatMap (fun i ↦ (genPeriodDoublingWord k i).reverse) =
      List.infPrefix (genPeriodDoublingSeq k) (2 ^ n - 1) := by
  rw [palPrefix_eq_flatMap_reverse_genPeriodDoublingWord, genPeriodDoublingPalPrefix_eq_infPrefix]

/-- On `[2 ^ i - 1, 2 ^ (i + 1) - 1)`, the slice of `genPeriodDoublingSeq k` of length `2 ^ i`
equals `(W_i).reverse`. -/
theorem infSlice_two_pow_sub_one_genPeriodDoublingSeq (k : ℕ) [NeZero k] (i : ℕ) :
    List.infSlice (genPeriodDoublingSeq k) (2 ^ i - 1) (2 ^ i) =
      (genPeriodDoublingWord k i).reverse := by
  apply List.append_cancel_left (as := List.infPrefix (genPeriodDoublingSeq k) (2 ^ i - 1))
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [← List.infPrefix_add, show 2 ^ i - 1 + 2 ^ i = 2 ^ (i + 1) - 1 by rw [pow_succ']; omega,
    ← genPeriodDoublingPalPrefix_eq_infPrefix, ← genPeriodDoublingPalPrefix_eq_infPrefix,
    genPeriodDoublingPalPrefix_succ_eq_append_reverse]

/-- Block-coordinate mirror-product formula: for `r < 2 ^ i`,
`genPeriodDoublingSeq k ((2 ^ i - 1) + r) = ((W_i).reverse)[r]`. -/
theorem genPeriodDoublingSeq_two_pow_sub_one_add (k : ℕ) [NeZero k] (i : ℕ) {r : ℕ}
    (hr : r < 2 ^ i) :
    genPeriodDoublingSeq k ((2 ^ i - 1) + r) =
      ((genPeriodDoublingWord k i).reverse)[r]'(by simp [hr]) := by
  have h := congrArg (·[r]?) (infSlice_two_pow_sub_one_genPeriodDoublingSeq k i)
  rwa [List.getElem?_eq_getElem (by simp [hr]), List.getElem?_eq_getElem (by simp [hr]),
    Option.some.injEq, List.getElem_infSlice] at h

/-- Infinite mirror-word product factorization `∏_{i=0}^∞ W_i.reverse = 𝐏_k`. -/
theorem infWordProd_reverse_genPeriodDoublingWord (k : ℕ) [NeZero k] :
    infWordProd (fun i ↦ (genPeriodDoublingWord k i).reverse)
        (reverse_genPeriodDoublingWord_ne_nil k) = genPeriodDoublingSeq k :=
  infWordProd_eq_iff.mpr fun n ↦ by
    rw [length_flatMap_reverse_genPeriodDoublingWord,
      flatMap_reverse_genPeriodDoublingWord_eq_infPrefix]

/-- Pointwise partial-product lookup: at every index `t < 2 ^ n - 1`, `genPeriodDoublingSeq k t`
agrees with entry `t` of `(List.range n).flatMap (fun i ↦ (genPeriodDoublingWord k i).reverse)`. -/
theorem genPeriodDoublingSeq_eq_mirror_product (k : ℕ) [NeZero k] {n t : ℕ}
    (ht : t < 2 ^ n - 1) :
    genPeriodDoublingSeq k t =
      ((List.range n).flatMap (fun i ↦ (genPeriodDoublingWord k i).reverse))[t]'(by
        rw [length_flatMap_reverse_genPeriodDoublingWord]; exact ht) := by
  simp only [flatMap_reverse_genPeriodDoublingWord_eq_infPrefix, List.getElem_infPrefix]

end MirrorWordProduct

end Papers.arxiv_2511_20881
