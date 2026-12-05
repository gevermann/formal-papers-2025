module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Curtright, "Bernoulli
   Partitions", arXiv:2502.09633, https://arxiv.org/abs/2502.09633. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09633.PartitionMatrix

/-!
# Explicit $6 \times 6$ Principal Matrices and First Ten Partitions of $|B_{2m}|$

This module formalizes the concrete rational computations in Thomas L. Curtright's
preprint *Bernoulli Partitions* (`arXiv:2502.09633`, lines 229–280 and 300–323):

* the explicit leading $6 \times 6$ lower-triangular blocks $\mathbf{M}_6$
  (`partitionMatrixFin_six_entries`) and $\mathbf{M}_6^{-1}$ (`partitionMatrixInvFin_six_entries`);
* the explicit rational values of $|B_2|, |B_4|, \dots, |B_{20}|$ together with the ordered
  unsigned Bernoulli partition lists $(b_m(2), \dots, b_m(m))$ and their exact sums
  $|B_{2m}| = \sum_{n=2}^m b_m(n)$ for $1 \le m \le 10$ (`abs_bernoulli_first_ten_partitions`).

## Main declarations

* `Papers.arxiv_2502_09633.partitionMatrixFin_six_entries`,
  `Papers.arxiv_2502_09633.partitionMatrixInvFin_six_entries`: explicit rational entries of
  $\mathbf{M}_6$ and $\mathbf{M}_6^{-1}$.
* `Papers.arxiv_2502_09633.abs_bernoulli_first_ten_partitions`: explicit rational verification
  of $|B_{2m}| = \sum_{n=2}^m b_m(n)$ and ordered partition lists for $1 \le m \le 10$.

## Source correspondence

* `main.tex` (`arXiv:2502.09633`, lines 229–280 and 300–323):
  - First ten partitions table (lines 229–280): `abs_bernoulli_first_ten_partitions`.
  - Explicit $6 \times 6$ matrices $\mathbf{M}_6$ and $\mathbf{M}_6^{-1}$ (lines 300–323):
    `partitionMatrixFin_six_entries`, `partitionMatrixInvFin_six_entries`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09633

open Finset Matrix
open scoped Nat BigOperators

private def fastChoose (n k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc i ↦ acc * (n - i) / (i + 1)) 1

private lemma fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    simp only [fastChoose, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change fastChoose n k * (n - k) / (k + 1) = n.choose (k + 1)
    rw [ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def fastDescFactorial (n k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc i ↦ acc * (n - i)) 1

private lemma fastDescFactorial_eq (n k : ℕ) : fastDescFactorial n k = n.descFactorial k := by
  induction k with
  | zero => simp [fastDescFactorial]
  | succ k ih =>
    simp only [fastDescFactorial, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change fastDescFactorial n k * (n - k) = n.descFactorial (k + 1)
    rw [ih, Nat.descFactorial_succ, mul_comm]

private def fastFactorial (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc i ↦ acc * (i + 1)) 1

private lemma fastFactorial_eq (n : ℕ) : fastFactorial n = n ! := by
  induction n with
  | zero => simp [fastFactorial]
  | succ n ih =>
    simp only [fastFactorial, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change fastFactorial n * (n + 1) = (n + 1)!
    rw [ih, Nat.factorial_succ, mul_comm]

private def qadd (x y : ℤ × ℕ) : ℤ × ℕ :=
  let num := x.1 * y.2 + y.1 * x.2
  let den := x.2 * y.2
  let g := num.natAbs.gcd den
  if g = 0 then (0, 1) else (num / (g : ℤ), den / g)

private def qmul (x y : ℤ × ℕ) : ℤ × ℕ := (x.1 * y.1, x.2 * y.2)
private def qval (x : ℤ × ℕ) : ℚ := (x.1 : ℚ) / (x.2 : ℚ)

private lemma qadd_pos {x y : ℤ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (qadd x y).2 := by
  dsimp only [qadd]
  split_ifs with hg
  · exact Nat.one_pos
  · exact Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hx hy) (Nat.gcd_dvd_right _ _))
      (Nat.pos_of_ne_zero hg)

private lemma qadd_val {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    qval (qadd x y) = qval x + qval y := by
  dsimp only [qadd, qval]
  set num := x.1 * y.2 + y.1 * x.2
  set den := x.2 * y.2
  set g := num.natAbs.gcd den
  have hden : den ≠ 0 := Nat.mul_ne_zero hx hy
  split_ifs with hg
  · have hdvd : 0 ∣ den := hg ▸ Nat.gcd_dvd_right num.natAbs den
    exact absurd (Nat.zero_dvd.mp hdvd) hden
  · have h1 : ((num / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (num : ℚ) := by
      exact_mod_cast Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
    have h2 : ((den / g : ℕ) : ℚ) * (g : ℚ) = (den : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg
    have hdiv1 : ((num / (g : ℤ) : ℤ) : ℚ) = (num : ℚ) / (g : ℚ) := (eq_div_iff hgq).mpr h1
    have hdiv2 : ((den / g : ℕ) : ℚ) = (den : ℚ) / (g : ℚ) := (eq_div_iff hgq).mpr h2
    change ((num / (g : ℤ) : ℤ) : ℚ) / ((den / g : ℕ) : ℚ) =
      (x.1 : ℚ) / (x.2 : ℚ) + (y.1 : ℚ) / (y.2 : ℚ)
    rw [hdiv1, hdiv2]
    simp only [num, den, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr hx, Nat.cast_ne_zero.mpr hy, hgq]

private lemma qmul_val (x y : ℤ × ℕ) : qval (qmul x y) = qval x * qval y := by
  simp only [qval, qmul, Int.cast_mul, Nat.cast_mul]; ring

private lemma qeq_val {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0)
    (h : x.1 * y.2 = y.1 * x.2) : qval x = qval y := by
  simp only [qval]
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hx) (Nat.cast_ne_zero.mpr hy)]
  exact_mod_cast h

private def qaddRaw (x y : ℤ × ℕ) : ℤ × ℕ := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)

private lemma qaddRaw_pos {x y : ℤ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (qaddRaw x y).2 :=
  Nat.mul_pos hx hy

private lemma qaddRaw_val {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    qval (qaddRaw x y) = qval x + qval y := by
  simp only [qval, qaddRaw, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr hx, Nat.cast_ne_zero.mpr hy]

private lemma qsumRaw_spec : ∀ (l : List (ℤ × ℕ)), (∀ x ∈ l, 0 < x.2) →
    0 < (l.foldr qaddRaw (0, 1)).2 ∧ qval (l.foldr qaddRaw (0, 1)) = (l.map qval).sum
  | [], _ => ⟨Nat.one_pos, by simp [qval]⟩
  | a :: t, h => by
    have ha : 0 < a.2 := h a (by simp)
    have ht := qsumRaw_spec t (fun x hx ↦ h x (by simp [hx]))
    exact ⟨qaddRaw_pos ha ht.1, by
      rw [List.foldr_cons, qaddRaw_val ha.ne' ht.1.ne', ht.2, List.map_cons, List.sum_cons]⟩

private lemma qsum_spec : ∀ (l : List (ℤ × ℕ)), (∀ x ∈ l, 0 < x.2) →
    0 < (l.foldr qadd (0, 1)).2 ∧ qval (l.foldr qadd (0, 1)) = (l.map qval).sum
  | [], _ => ⟨Nat.one_pos, by simp [qval]⟩
  | a :: t, h => by
    have ha : 0 < a.2 := h a (by simp)
    have ht := qsum_spec t (fun x hx ↦ h x (by simp [hx]))
    exact ⟨qadd_pos ha ht.1, by
      rw [List.foldr_cons, qadd_val ha.ne' ht.1.ne', ht.2, List.map_cons, List.sum_cons]⟩

private lemma sum_range_eq_list_sum (k : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.range k, f i = ((List.range k).map f).sum := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

private def qpairEq (x y : ℤ × ℕ) : Bool := x.1 * y.2 == y.1 * x.2

private lemma qval_eq_of_qpairEq {x y : ℤ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2)
    (h : qpairEq x y = true) : qval x = qval y :=
  qeq_val hx.ne' hy.ne' (by simpa [qpairEq] using h)

private def bernoulliPair : ℕ → ℤ × ℕ
  | 0 => (1, 1) | 1 => (-1, 2) | 2 => (1, 6) | 4 => (-1, 30) | 6 => (1, 42)
  | 8 => (-1, 30) | 10 => (5, 66) | 12 => (-691, 2730) | 14 => (7, 6)
  | 16 => (-3617, 510) | 18 => (43867, 798) | 20 => (-174611, 330) | _ => (0, 1)

private lemma bernoulliPair_pos (j : ℕ) : 0 < (bernoulliPair j).2 := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals simp [bernoulliPair]

private def checkBernoulliRec (n : ℕ) : Bool :=
  let s := ((List.range (n + 2)).map fun k ↦
    let bp := bernoulliPair k
    (((fastChoose (n + 2) k : ℕ) : ℤ) * bp.1, bp.2)).foldr qaddRaw (0, 1)
  s.1 == 0

private lemma bernoulliPair_eq_bernoulli :
    ∀ n : ℕ, n ≤ 20 → qval (bernoulliPair n) = _root_.bernoulli n
  | 0, _ => by simp [bernoulliPair, qval]
  | n + 1, hn => by
    have ih : ∀ k, k < n + 1 → qval (bernoulliPair k) = _root_.bernoulli k :=
      fun k hk ↦ bernoulliPair_eq_bernoulli k (by omega)
    have hchk : checkBernoulliRec n = true := by
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
          n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
          n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
      rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let pairs := (List.range (n + 2)).map fun k ↦
      let bp := bernoulliPair k
      (((fastChoose (n + 2) k : ℕ) : ℤ) * bp.1, bp.2)
    have hp_pos : ∀ x ∈ pairs, 0 < x.2 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; exact bernoulliPair_pos k
    have hs := qsumRaw_spec pairs hp_pos
    have hzero : qval (pairs.foldr qaddRaw (0, 1)) = 0 := by
      have h1 : (pairs.foldr qaddRaw (0, 1)).1 = 0 := by
        simpa [checkBernoulliRec, pairs] using hchk
      simp [qval, h1]
    have hsum_q : (pairs.map qval).sum =
        ∑ k ∈ Finset.range (n + 2), (((n + 2).choose k : ℕ) : ℚ) * qval (bernoulliPair k) := by
      rw [sum_range_eq_list_sum, List.map_map]; congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      dsimp only [Function.comp_apply, qval]; rw [fastChoose_eq]; push_cast; ring
    have hsum_bp : ∑ k ∈ Finset.range (n + 2),
        (((n + 2).choose k : ℕ) : ℚ) * qval (bernoulliPair k) = 0 := by
      rw [← hsum_q, ← hs.2, hzero]
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at hsum_bp
    have hsum_true := _root_.sum_bernoulli (n + 2)
    rw [ite_eq_right (by omega), Finset.sum_range_succ, Nat.choose_succ_self_right]
      at hsum_true
    have hprefix :
        ∑ k ∈ Finset.range (n + 1), (((n + 2).choose k : ℕ) : ℚ) * qval (bernoulliPair k) =
          ∑ k ∈ Finset.range (n + 1), (((n + 2).choose k : ℕ) : ℚ) * _root_.bernoulli k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [ih k (by rw [Finset.mem_range] at hk; omega)]
    rw [hprefix] at hsum_bp
    have hcast : ((n + 1 + 1 : ℕ) : ℚ) = (n : ℚ) + 2 := by push_cast; ring
    rw [hcast] at hsum_bp hsum_true
    have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
    exact mul_left_cancel₀ hn2 (by linear_combination hsum_bp - hsum_true)

private lemma bernoulli_even_values_le_twenty :
    _root_.bernoulli 2 = 1 / 6 ∧ _root_.bernoulli 4 = -1 / 30 ∧
    _root_.bernoulli 6 = 1 / 42 ∧ _root_.bernoulli 8 = -1 / 30 ∧
    _root_.bernoulli 10 = 5 / 66 ∧ _root_.bernoulli 12 = -691 / 2730 ∧
    _root_.bernoulli 14 = 7 / 6 ∧ _root_.bernoulli 16 = -3617 / 510 ∧
    _root_.bernoulli 18 = 43867 / 798 ∧ _root_.bernoulli 20 = -174611 / 330 := by
  have step (n : ℕ) (hn : n ≤ 20) : _root_.bernoulli n = qval (bernoulliPair n) :=
    (bernoulliPair_eq_bernoulli n hn).symm
  exact ⟨by rw [step 2 (by omega)]; norm_num [qval, bernoulliPair],
    by rw [step 4 (by omega)]; norm_num [qval, bernoulliPair],
    by rw [step 6 (by omega)]; norm_num [qval, bernoulliPair],
    by rw [step 8 (by omega)]; norm_num [qval, bernoulliPair],
    by rw [step 10 (by omega)]; norm_num [qval, bernoulliPair],
    by rw [step 12 (by omega)]; norm_num [qval, bernoulliPair],
    by rw [step 14 (by omega)]; norm_num [qval, bernoulliPair],
    by rw [step 16 (by omega)]; norm_num [qval, bernoulliPair],
    by rw [step 18 (by omega)]; norm_num [qval, bernoulliPair],
    by rw [step 20 (by omega)]; norm_num [qval, bernoulliPair]⟩

private lemma bernoulliPair_spec :
    ∀ j, j ≤ 18 → Even j → 2 ≤ j → qval (bernoulliPair j) = _root_.bernoulli j :=
  fun j hj _ _ ↦ bernoulliPair_eq_bernoulli j (by omega)

private def rowPair (m n : ℕ) : ℤ × ℕ :=
  let sgn : ℤ := if (m + 1) % 2 = 0 then 1 else -1
  let outer : ℤ × ℕ :=
    (-sgn * (fastFactorial (n - 2) : ℤ), 4 * (4 * n ^ 2 - 1) * fastFactorial (2 * n - 3))
  let inner := (List.range (n / 2)).map fun k ↦
    let bp := bernoulliPair (2 * m - 2 * k - 2)
    (((fastDescFactorial (2 * n - 3 - 2 * k) (n - 1) * fastFactorial (2 * m) : ℕ) : ℤ) * bp.1,
      fastFactorial (2 * k + 1) * fastFactorial (2 * m - 2 * k - 2) * bp.2)
  qmul outer (inner.foldr qadd (0, 1))

private lemma sgn_cast_eq (m : ℕ) :
    ((if (m + 1) % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℚ) = (-1 : ℚ) ^ (m + 1) := by
  split_ifs with h
  · obtain ⟨K, hK⟩ : ∃ K, m + 1 = 2 * K := ⟨(m + 1) / 2, by omega⟩
    rw [hK, pow_mul, neg_one_sq, one_pow]; norm_num
  · obtain ⟨K, hK⟩ : ∃ K, m + 1 = 2 * K + 1 := ⟨(m + 1) / 2, by omega⟩
    rw [hK, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]; norm_num

private lemma rowPair_spec {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) (hm10 : m ≤ 10) :
    0 < (rowPair m n).2 ∧
      qval (rowPair m n) = (-1 : ℚ) ^ (m + 1) * partitionMatrixInvEntry m n := by
  dsimp only [rowPair]
  simp only [fastFactorial_eq, fastDescFactorial_eq]
  have h4n : 1 ≤ 4 * n ^ 2 := by nlinarith
  have h4n_sq : 4 ≤ n ^ 2 := by nlinarith
  have hout_pos : 0 < 4 * (4 * n ^ 2 - 1) * (2 * n - 3)! :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.factorial_pos _)
  let termP : ℕ → ℤ × ℕ := fun k ↦
    let bp := bernoulliPair (2 * m - 2 * k - 2)
    ((((2 * n - 3 - 2 * k).descFactorial (n - 1) * (2 * m)! : ℕ) : ℤ) * bp.1,
      (2 * k + 1)! * (2 * m - 2 * k - 2)! * bp.2)
  have hinner_pos : ∀ x ∈ (List.range (n / 2)).map termP, 0 < x.2 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (bernoulliPair_pos _)
  have hs := qsum_spec _ hinner_pos
  refine ⟨Nat.mul_pos hout_pos hs.1, ?_⟩
  rw [qmul_val, hs.2, List.map_map, partitionMatrixInvEntry_def,
    ite_eq_right (by omega : ¬ (m = 0 ∨ n = 0 ∨ m < n)), ite_eq_right (by omega : n ≠ 1)]
  have hout_val :
      qval (-(if (m + 1) % 2 = 0 then (1 : ℤ) else -1) * ((n - 2)! : ℤ),
          4 * (4 * n ^ 2 - 1) * (2 * n - 3)!) =
        (-1 : ℚ) ^ (m + 1) *
          (-((n - 2)! : ℚ) / (4 * (4 * (n : ℚ) ^ 2 - 1) * ((2 * n - 3)! : ℚ))) := by
    simp only [qval, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_sub h4n, Nat.cast_pow, sgn_cast_eq]
    push_cast; ring
  have hsum_val :
      ((List.range (n / 2)).map (qval ∘ termP)).sum =
        ∑ k ∈ Finset.range (n / 2),
          (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℚ) / (((2 * k + 1)! : ℕ) : ℚ) *
            (((2 * m)! : ℕ) : ℚ) / (((2 * m - 2 * k - 2)! : ℕ) : ℚ) *
              _root_.bernoulli (2 * m - 2 * k - 2) := by
    rw [sum_range_eq_list_sum]; congr 1
    refine List.map_congr_left fun k hk ↦ ?_
    have hk' := List.mem_range.mp hk
    dsimp only [Function.comp_apply, termP, qval]
    rw [← bernoulliPair_spec (2 * m - 2 * k - 2) (by omega) ⟨m - k - 1, by omega⟩ (by omega)]
    dsimp only [qval]; push_cast; ring
  rw [hout_val, hsum_val, mul_assoc]

private def invEntryPair (m n : ℕ) : ℤ × ℕ :=
  if m = 0 ∨ n = 0 ∨ m < n then (0, 1)
  else if n = 1 then if m = 1 then (1, 6) else (0, 1)
  else ((if (m + 1) % 2 = 0 then (1 : ℤ) else -1) * (rowPair m n).1, (rowPair m n).2)

private lemma invEntryPair_spec {m n : ℕ} (hm10 : m ≤ 10) :
    0 < (invEntryPair m n).2 ∧ qval (invEntryPair m n) = partitionMatrixInvEntry m n := by
  by_cases h1 : m = 0 ∨ n = 0 ∨ m < n
  · simp only [invEntryPair, ite_eq_left h1]
    exact ⟨Nat.one_pos, by rw [partitionMatrixInvEntry_def, ite_eq_left h1]; simp [qval]⟩
  · by_cases h2 : n = 1
    · by_cases h3 : m = 1
      · subst h3 h2
        simp only [invEntryPair, ite_eq_right h1]
        exact ⟨by decide, by rw [partitionMatrixInvEntry_one_one]; norm_num [qval]⟩
      · simp only [invEntryPair, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
        exact ⟨Nat.one_pos, by
          rw [partitionMatrixInvEntry_def, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
          simp [qval]⟩
    · simp only [invEntryPair, ite_eq_right h1, ite_eq_right h2]
      have hr := rowPair_spec (by omega : 2 ≤ n) (by omega : n ≤ m) hm10
      refine ⟨hr.1, ?_⟩
      have hq : qval ((if (m + 1) % 2 = 0 then (1 : ℤ) else -1) * (rowPair m n).1,
          (rowPair m n).2) = (-1 : ℚ) ^ (m + 1) * qval (rowPair m n) := by
        simp only [qval, Int.cast_mul, sgn_cast_eq]; ring
      rw [hq, hr.2, ← mul_assoc, ← sq,
        show ((-1 : ℚ) ^ (m + 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul]

/-- Explicit leading $6 \times 6$ principal block $\mathbf{M}_6$. -/
theorem partitionMatrixFin_six_entries :
    partitionMatrixFin 6 =
      Matrix.of
        ![![6, 0, 0, 0, 0, 0],
          ![0, -30, 0, 0, 0, 0],
          ![0, 70, 140, 0, 0, 0],
          ![0, 0, -840, -630, 0, 0],
          ![0, 0, 924, 6930, 2772, 0],
          ![0, 0, 0, -18018, -48048, -12012]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [partitionMatrixFin_apply, partitionMatrixEntry_def, Matrix.of_apply, Nat.choose] <;>
    norm_num

private def sixInvTarget : Fin 6 → Fin 6 → ℤ × ℕ :=
  ![![(1, 6), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)],
    ![(0, 1), (-1, 30), (0, 1), (0, 1), (0, 1), (0, 1)],
    ![(0, 1), (1, 60), (1, 140), (0, 1), (0, 1), (0, 1)],
    ![(0, 1), (-1, 45), (-1, 105), (-1, 630), (0, 1), (0, 1)],
    ![(0, 1), (1, 20), (3, 140), (1, 252), (1, 2772), (0, 1)],
    ![(0, 1), (-1, 6), (-1, 14), (-17, 1260), (-1, 693), (-1, 12012)]]

/-- Explicit leading $6 \times 6$ inverse principal block $\mathbf{M}_6^{-1}$. -/
theorem partitionMatrixInvFin_six_entries :
    partitionMatrixInvFin 6 =
      Matrix.of
        ![![1 / 6, 0, 0, 0, 0, 0],
          ![0, -1 / 30, 0, 0, 0, 0],
          ![0, 1 / 60, 1 / 140, 0, 0, 0],
          ![0, -1 / 45, -1 / 105, -1 / 630, 0, 0],
          ![0, 1 / 20, 3 / 140, 1 / 252, 1 / 2772, 0],
          ![0, -1 / 6, -1 / 14, -17 / 1260, -1 / 693, -1 / 12012]] := by
  have hpos : (List.finRange 6).all (fun i ↦ (List.finRange 6).all fun j ↦
      0 < (sixInvTarget i j).2) = true := by decide
  have heq : (List.finRange 6).all (fun i ↦ (List.finRange 6).all fun j ↦
      qpairEq (invEntryPair (i.1 + 1) (j.1 + 1)) (sixInvTarget i j)) = true := by decide
  ext i j
  have hi_pos : 0 < (sixInvTarget i j).2 := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hpos i (List.mem_finRange i)) j
      (List.mem_finRange j)
  have hij_eq : qpairEq (invEntryPair (i.1 + 1) (j.1 + 1)) (sixInvTarget i j) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp heq i (List.mem_finRange i)) j (List.mem_finRange j)
  have inv_sp := invEntryPair_spec (m := i.1 + 1) (n := j.1 + 1) (by omega)
  rw [partitionMatrixInvFin_apply, ← inv_sp.2, qval_eq_of_qpairEq inv_sp.1 hi_pos hij_eq]
  fin_cases i <;> fin_cases j <;> norm_num [sixInvTarget, qval]

private def checkRowPair (m : ℕ) (target : List (ℤ × ℕ)) : Bool :=
  ((List.range' 2 (m - 1)).map (rowPair m)).length == target.length &&
  (((List.range' 2 (m - 1)).map (rowPair m)).zip target).all fun (p, t) ↦
    (p.1 * t.2 == t.1 * p.2) && decide (0 ≤ t.1) && decide (0 < t.2)

private lemma list_qval_eq_of_zip_check :
    ∀ (ps ts : List (ℤ × ℕ)),
      (∀ p ∈ ps, 0 < p.2) →
      (ps.length == ts.length &&
        (ps.zip ts).all fun (p, t) ↦
          (p.1 * t.2 == t.1 * p.2) && decide (0 ≤ t.1) && decide (0 < t.2)) = true →
      ps.map qval = ts.map qval ∧ ∀ t ∈ ts, 0 ≤ qval t
  | [], [], _, _ => ⟨rfl, fun _ h ↦ by simp at h⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: ps, t :: ts, hp, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨hlen, heq, ht1, ht2, hrest⟩
    have hp0 : 0 < p.2 := hp p (by simp)
    have ih := list_qval_eq_of_zip_check ps ts (fun x hx ↦ hp x (by simp [hx]))
      (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hlen, hrest⟩)
    refine ⟨by rw [List.map_cons, List.map_cons, qeq_val hp0.ne' ht2.ne' heq, ih.1], fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact div_nonneg (Int.cast_nonneg ht1) (Nat.cast_nonneg _)
    · exact ih.2 x hx

private lemma row_partition_of_check (m : ℕ) (hm2 : 2 ≤ m) (hm10 : m ≤ 10)
    (target : List (ℤ × ℕ)) (hchk : checkRowPair m target = true) :
    ((Finset.Icc 2 m).sort (· ≤ ·)).map (bernoulliPartition m) = target.map qval ∧
      ∑ n ∈ Finset.Icc 2 m, bernoulliPartition m n = (target.map qval).sum := by
  let l := List.range' 2 (m - 1)
  have hps_pos : ∀ p ∈ l.map (rowPair m), 0 < p.2 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨n, hn, rfl⟩
    rcases List.mem_range'.mp hn with ⟨i, hi, rfl⟩
    exact (rowPair_spec (n := 2 + 1 * i) (by omega) (by omega) hm10).1
  obtain ⟨hmap_q, hts_nn⟩ := list_qval_eq_of_zip_check (l.map (rowPair m)) target hps_pos hchk
  rw [List.map_map] at hmap_q
  have hmap_b : l.map (bernoulliPartition m) = target.map qval := by
    rw [← hmap_q]; refine List.map_congr_left fun n hn ↦ ?_
    rcases List.mem_range'.mp hn with ⟨i, hi, rfl⟩
    have hsp := (rowPair_spec (n := 2 + 1 * i) (by omega) (by omega) hm10).2
    have hmem_map : (qval ∘ rowPair m) (2 + 1 * i) ∈ target.map qval :=
      hmap_q ▸ List.mem_map_of_mem hn
    rcases List.mem_map.mp hmem_map with ⟨t, ht, hqt⟩
    have hnn : 0 ≤ (-1 : ℚ) ^ (m + 1) * partitionMatrixInvEntry m (2 + 1 * i) := by
      rw [← hsp]; change 0 ≤ (qval ∘ rowPair m) (2 + 1 * i); rw [← hqt]; exact hts_nn t ht
    rw [bernoulliPartition_def, ← one_mul |partitionMatrixInvEntry m (2 + 1 * i)|,
      ← show |(-1 : ℚ) ^ (m + 1)| = 1 by simp, ← abs_mul, abs_of_nonneg hnn]
    exact hsp.symm
  have hnd : l.Nodup := List.nodup_range'
  have hmem : ∀ x, x ∈ Finset.Icc 2 m ↔ x ∈ l := fun x ↦ by
    simp only [l, Finset.mem_Icc, List.mem_range']
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 2, by omega, by omega⟩, fun ⟨i, hi, hix⟩ ↦ ⟨by omega, by omega⟩⟩
  have hsort : (Finset.Icc 2 m).sort (· ≤ ·) = l := by
    have hp : List.Perm ((Finset.Icc 2 m).sort (· ≤ ·)) l := by
      rw [← Multiset.coe_eq_coe]; refine Multiset.ext.mpr fun x ↦ ?_
      simp only [Multiset.coe_count, (Finset.sort_nodup _ _).count, hnd.count,
        Finset.mem_sort, hmem]
    exact hp.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) (Finset.pairwise_sort _ _)
      (List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
        simp only [l, List.getElem_range']; omega)
  have heq_set : Finset.Icc 2 m = l.toFinset := by ext x; rw [List.mem_toFinset]; exact hmem x
  exact ⟨by rw [hsort, hmap_b], by rw [heq_set, List.sum_toFinset _ hnd, ← hmap_b]⟩

/-- Explicit ordered rational partition lists $(b_m(2), \dots, b_m(m))$ and their sums
$|B_{2m}| = \sum_{n=2}^m b_m(n)$ for the first ten rows $1 \le m \le 10$. -/
theorem abs_bernoulli_first_ten_partitions :
    (|_root_.bernoulli 2| = 1 / 6 ∧
      (∑ n ∈ Finset.Icc 1 1, |partitionMatrixInvEntry 1 n| = 1 / 6)) ∧
    (|_root_.bernoulli 4| = 1 / 30 ∧
      [bernoulliPartition 2 2] = [1 / 30] ∧
      ∑ n ∈ Finset.Icc 2 2, bernoulliPartition 2 n = 1 / 30) ∧
    (|_root_.bernoulli 6| = 1 / 42 ∧
      ((Finset.Icc 2 3).sort (· ≤ ·)).map (bernoulliPartition 3) = [1 / 60, 1 / 140] ∧
      ∑ n ∈ Finset.Icc 2 3, bernoulliPartition 3 n = 1 / 42) ∧
    (|_root_.bernoulli 8| = 1 / 30 ∧
      ((Finset.Icc 2 4).sort (· ≤ ·)).map (bernoulliPartition 4) =
        [1 / 45, 1 / 105, 1 / 630] ∧
      ∑ n ∈ Finset.Icc 2 4, bernoulliPartition 4 n = 1 / 30) ∧
    (|_root_.bernoulli 10| = 5 / 66 ∧
      ((Finset.Icc 2 5).sort (· ≤ ·)).map (bernoulliPartition 5) =
        [1 / 20, 3 / 140, 1 / 252, 1 / 2772] ∧
      ∑ n ∈ Finset.Icc 2 5, bernoulliPartition 5 n = 5 / 66) ∧
    (|_root_.bernoulli 12| = 691 / 2730 ∧
      ((Finset.Icc 2 6).sort (· ≤ ·)).map (bernoulliPartition 6) =
        [1 / 6, 1 / 14, 17 / 1260, 1 / 693, 1 / 12012] ∧
      ∑ n ∈ Finset.Icc 2 6, bernoulliPartition 6 n = 691 / 2730) ∧
    (|_root_.bernoulli 14| = 7 / 6 ∧
      ((Finset.Icc 2 7).sort (· ≤ ·)).map (bernoulliPartition 7) =
        [691 / 900, 691 / 2100, 59 / 945, 41 / 5940, 5 / 10296, 1 / 51480] ∧
      ∑ n ∈ Finset.Icc 2 7, bernoulliPartition 7 n = 7 / 6) ∧
    (|_root_.bernoulli 16| = 3617 / 510 ∧
      ((Finset.Icc 2 8).sort (· ≤ ·)).map (bernoulliPartition 8) =
        [14 / 3, 2, 359 / 945, 8 / 189, 4 / 1287, 1 / 6435, 1 / 218790] ∧
      ∑ n ∈ Finset.Icc 2 8, bernoulliPartition 8 n = 3617 / 510) ∧
    (|_root_.bernoulli 18| = 43867 / 798 ∧
      ((Finset.Icc 2 9).sort (· ≤ ·)).map (bernoulliPartition 9) =
        [3617 / 100, 10851 / 700, 1237 / 420, 217 / 660, 293 / 12012, 1 / 780,
         7 / 145860, 1 / 923780] ∧
      ∑ n ∈ Finset.Icc 2 9, bernoulliPartition 9 n = 43867 / 798) ∧
    (|_root_.bernoulli 20| = 174611 / 330 ∧
      ((Finset.Icc 2 10).sort (· ≤ ·)).map (bernoulliPartition 10) =
        [43867 / 126, 43867 / 294, 750167 / 26460, 6583 / 2079, 943 / 4004,
         1129 / 90090, 217 / 437580, 2 / 138567, 1 / 3879876] ∧
      ∑ n ∈ Finset.Icc 2 10, bernoulliPartition 10 n = 174611 / 330) := by
  rcases bernoulli_even_values_le_twenty with ⟨h2, h4, h6, h8, h10, h12, h14, h16, h18, h20⟩
  obtain ⟨hr2, hs2⟩ := row_partition_of_check 2 (by omega) (by omega) [(1, 30)] (by decide)
  obtain ⟨hr3, hs3⟩ := row_partition_of_check 3 (by omega) (by omega)
    [(1, 60), (1, 140)] (by decide)
  obtain ⟨hr4, hs4⟩ := row_partition_of_check 4 (by omega) (by omega)
    [(1, 45), (1, 105), (1, 630)] (by decide)
  obtain ⟨hr5, hs5⟩ := row_partition_of_check 5 (by omega) (by omega)
    [(1, 20), (3, 140), (1, 252), (1, 2772)] (by decide)
  obtain ⟨hr6, hs6⟩ := row_partition_of_check 6 (by omega) (by omega)
    [(1, 6), (1, 14), (17, 1260), (1, 693), (1, 12012)] (by decide)
  obtain ⟨hr7, hs7⟩ := row_partition_of_check 7 (by omega) (by omega)
    [(691, 900), (691, 2100), (59, 945), (41, 5940), (5, 10296), (1, 51480)] (by decide)
  obtain ⟨hr8, hs8⟩ := row_partition_of_check 8 (by omega) (by omega)
    [(14, 3), (2, 1), (359, 945), (8, 189), (4, 1287), (1, 6435), (1, 218790)] (by decide)
  obtain ⟨hr9, hs9⟩ := row_partition_of_check 9 (by omega) (by omega)
    [(3617, 100), (10851, 700), (1237, 420), (217, 660), (293, 12012), (1, 780),
      (7, 145860), (1, 923780)] (by decide)
  obtain ⟨hr10, hs10⟩ := row_partition_of_check 10 (by omega) (by omega)
    [(43867, 126), (43867, 294), (750167, 26460), (6583, 2079), (943, 4004),
      (1129, 90090), (217, 437580), (2, 138567), (1, 3879876)] (by decide)
  have hr2' : [bernoulliPartition 2 2] = [1 / 30] := by simpa [qval] using hr2
  simp only [qval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    at hs2 hr3 hs3 hr4 hs4 hr5 hs5 hr6 hs6 hr7 hs7 hr8 hs8 hr9 hs9 hr10 hs10
  rw [hr2', hs2, hr3, hs3, hr4, hs4, hr5, hs5, hr6, hs6, hr7, hs7, hr8, hs8, hr9, hs9, hr10, hs10]
  norm_num [partitionMatrixInvEntry_one_one, h2, h4, h6, h8, h10, h12, h14, h16, h18, h20]

end Papers.arxiv_2502_09633
