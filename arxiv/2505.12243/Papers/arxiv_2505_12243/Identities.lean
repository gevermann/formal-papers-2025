module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilan Adler, Richard M. Karp, Sheldon M.
   Ross, "Improved Bounds on the Probability of a Union and on the Number of Events that Occur",
   arXiv:2505.12243 (v1), https://arxiv.org/abs/2505.12243v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonFactorialLimit
public import Papers.arxiv_2505_12243.Defs

/-!
# Combinatorial Identities and Exact Bonferroni Remainder Formulas (`arXiv:2505.12243v1` Section 2)

Formalizes Section 2 of Ilan Adler, Richard M. Karp, and Sheldon M. Ross, *Improved Bounds on the
Probability of a Union and on the Number of Events that Occur* (`arXiv:2505.12243v1`):

- `lem:idendity` / `eq:id1`: the alternating binomial indicator identity
  $\mathbf{1}\{m \ge r\} = \sum_{j=r}^m (-1)^{r+j} \binom{j-1}{r-1} \binom{m}{j}$ for $r > 0$,
  $m \ge 0$.
- Unlabeled Section 2 Theorem: exact inclusion-exclusion formula
  $P(X \ge r) = \sum_{j=r}^n (-1)^{r+j} \binom{j-1}{r-1} S_j$.
- `lem:basic_identity`: the truncated alternating binomial tail identity
  $\sum_{j=k+1}^m (-1)^j \binom{j-1}{r-1} \binom{m}{j} = (-1)^{k+1} \sum_{i=1}^r
  \binom{k-i}{r-i} \binom{m-i}{k-i+1}$ for nonnegative $m, k, r$ with $k \ge r$ (proved in both
  `intChoose` generality for all $r \ge 0$ and `Nat.choose` form for $1 \le r \le k$).
- `thm:bounds_k`: exact truncated inclusion-exclusion identity with remainder
  $P(X \ge r) = \sum_{j=r}^k (-1)^{r+j} \binom{j-1}{r-1} S_j + (-1)^{r+k+1} \sum_{i=1}^r
  \binom{k-i}{r-i} \mathbb{E}[\binom{X-i}{k-i+1}]$ for $1 \le r \le k$.
- Classical Bonferroni inequalities (`eq:inc_exc` and Section 2 Remark).

## Main declarations

- `Papers.arxiv_2505_12243.indicator_ge_eq_alternating_choose`
- `Papers.arxiv_2505_12243.prob_eventCount_ge_eq_inclusion_exclusion`
- `Papers.arxiv_2505_12243.alternating_choose_tail_eq_intChoose`
- `Papers.arxiv_2505_12243.alternating_choose_tail_eq`
- `Papers.arxiv_2505_12243.indicator_ge_eq_partial_add_remainder`
- `Papers.arxiv_2505_12243.prob_eventCount_ge_eq_partial_add_remainder`
- `Papers.arxiv_2505_12243.bonferroniPartialSum_le_prob_eventCount_ge`
- `Papers.arxiv_2505_12243.prob_eventCount_ge_le_bonferroniPartialSum`

## Source correspondence

- `lem:idendity` / `eq:id1` (`main.tex:67-74`): `indicator_ge_eq_alternating_choose`
- Theorem (unlabeled, `main.tex:91-94`): `prob_eventCount_ge_eq_inclusion_exclusion`
- `lem:basic_identity` (`main.tex:100-106`): `alternating_choose_tail_eq_intChoose`,
  `alternating_choose_tail_eq`
- `thm:bounds_k` (`main.tex:126-133`): `prob_eventCount_ge_eq_partial_add_remainder`
- `eq:inc_exc` and Remark (`main.tex:51-55, 134-135`):
  `bonferroniPartialSum_le_prob_eventCount_ge`, `prob_eventCount_ge_le_bonferroniPartialSum`

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2505_12243

section CombinatorialIdentities

/-- **Lemma 1** (`lem:idendity`, `eq:id1`): For all integers $r > 0$ and $m \ge 0$,
$\mathbf{1}\{m \ge r\} = \sum_{j=r}^m (-1)^{r+j} \binom{j-1}{r-1} \binom{m}{j}$. -/
theorem indicator_ge_eq_alternating_choose {R : Type*} [CommRing R] {r : ℕ} (hr : 0 < r)
    (m : ℕ) :
    (if r ≤ m then (1 : R) else 0) =
      ∑ j ∈ Finset.Icc r m,
        (-1 : R) ^ (r + j) * ((j - 1).choose (r - 1) : R) * (m.choose j : R) := by
  by_cases hm : m < r
  · rw [ite_eq_right (fun h ↦ absurd h (not_le.mpr hm)),
      Finset.Icc_eq_empty (not_le.mpr hm), Finset.sum_empty]
  · have hrm : r ≤ m := le_of_not_gt hm
    clear hm
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrm h)]
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    clear hr
    induction r' generalizing m with
    | zero =>
      have hbin : (∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * (m.choose j : R)) = 0 := by
        have h := Int.alternating_sum_range_choose (n := m)
        have hmpos : 0 < m := hrm
        have h0 : (∑ k ∈ Finset.range (m + 1), ((-1 : ℤ) ^ k * (m.choose k : ℤ))) = 0 := by
          simpa [hmpos.ne'] using h
        have hcast := congrArg (Int.cast : ℤ → R) h0
        simpa [Int.cast_sum, mul_comm] using hcast
      have hsplit : (Finset.range (m + 1)) = insert 0 (Finset.Icc 1 m) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert (by simp)] at hbin
      have hIcc : ∑ j ∈ Finset.Icc 1 m, (-1 : R) ^ (1 + j) * ((j - 1).choose 0 : R) *
          (m.choose j : R) =
          -(∑ j ∈ Finset.Icc 1 m, (-1 : R) ^ j * (m.choose j : R)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [pow_add]
      rw [hIcc]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
      exact eq_neg_of_add_eq_zero_left hbin
    | succ r' ih =>
      -- Paper's exact induction step (main.tex:81-89)
      have hstep : ∀ j ∈ Finset.Icc (r' + 2) m,
          (-1 : R) ^ (r' + 2 + j) * ((j - 1).choose (r' + 1) : R) * (m.choose j : R) =
            (-1 : R) ^ (r' + 2 + j) * (j.choose (r' + 1) : R) * (m.choose j : R) +
              (-1 : R) ^ (r' + 1 + j) * ((j - 1).choose r' : R) * (m.choose j : R) := by
        intro j hj
        have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
        have hpas : j.choose (r' + 1) = (j - 1).choose r' + (j - 1).choose (r' + 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hj1, Nat.choose_succ_succ]
        have heq : ((j - 1).choose (r' + 1) : R) = (j.choose (r' + 1) : R) -
            ((j - 1).choose r' : R) := by
          have h := congrArg (Nat.cast : ℕ → R) hpas
          push_cast at h
          linear_combination -h
        rw [heq]
        have hp : (-1 : R) ^ (r' + 2 + j) = -((-1 : R) ^ (r' + 1 + j)) := by
          rw [show r' + 2 + j = (r' + 1 + j) + 1 by omega, pow_succ]
          ring
        rw [mul_sub, sub_mul, sub_eq_add_neg]
        congr 1
        rw [hp]
        ring
      have hsum_step : ∑ j ∈ Finset.Icc (r' + 2) m,
          (-1 : R) ^ (r' + 2 + j) * ((j - 1).choose (r' + 1) : R) * (m.choose j : R) =
          (∑ j ∈ Finset.Icc (r' + 2) m,
            (-1 : R) ^ (r' + 2 + j) * (j.choose (r' + 1) : R) * (m.choose j : R)) +
          ∑ j ∈ Finset.Icc (r' + 2) m,
            (-1 : R) ^ (r' + 1 + j) * ((j - 1).choose r' : R) * (m.choose j : R) := by
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      change (1 : R) = ∑ j ∈ Finset.Icc (r' + 2) m,
        (-1 : R) ^ (r' + 2 + j) * ((j - 1).choose (r' + 1) : R) * (m.choose j : R)
      rw [hsum_step]
      have hS1 : ∑ j ∈ Finset.Icc (r' + 2) m,
          (-1 : R) ^ (r' + 2 + j) * (j.choose (r' + 1) : R) * (m.choose j : R) =
          (m.choose (r' + 1) : R) * ∑ k ∈ Finset.Icc 1 (m - (r' + 1)),
            (-1 : R) ^ (k + 1) * ((m - (r' + 1)).choose k : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ j - (r' + 1)) ?_ ?_ ?_ ?_
        · intro j hj
          have := Finset.mem_Icc.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 := (Finset.mem_Icc.mp hj₁).1
          have h2 := (Finset.mem_Icc.mp hj₂).1
          omega
        · intro k hk
          have := Finset.mem_Icc.mp hk
          exact ⟨k + (r' + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hjge : r' + 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
          have hmul : (m.choose j : R) * (j.choose (r' + 1) : R) =
              (m.choose (r' + 1) : R) * ((m - (r' + 1)).choose (j - (r' + 1)) : R) := by
            have hnat := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := m) hjge)
            push_cast at hnat
            exact hnat
          have hpow : (-1 : R) ^ (r' + 2 + j) = (-1 : R) ^ (j - (r' + 1) + 1) := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hjge
            subst hk
            rw [Nat.add_sub_cancel_right, show r' + 2 + (k + (r' + 1)) =
              2 * (r' + 1) + (k + 1) by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
          rw [hpow]
          calc
            (-1 : R) ^ (j - (r' + 1) + 1) * (j.choose (r' + 1) : R) * (m.choose j : R)
              = (-1 : R) ^ (j - (r' + 1) + 1) *
                  ((m.choose j : R) * (j.choose (r' + 1) : R)) := by ring
            _ = (-1 : R) ^ (j - (r' + 1) + 1) *
                  ((m.choose (r' + 1) : R) * ((m - (r' + 1)).choose (j - (r' + 1)) : R)) := by
                  rw [hmul]
            _ = (m.choose (r' + 1) : R) * ((-1 : R) ^ (j - (r' + 1) + 1) *
                  ((m - (r' + 1)).choose (j - (r' + 1)) : R)) := by ring
      have hS1_val : ∑ k ∈ Finset.Icc 1 (m - (r' + 1)),
          (-1 : R) ^ (k + 1) * ((m - (r' + 1)).choose k : R) = 1 := by
        have hpos : 0 < m - (r' + 1) := by omega
        have h0 : (∑ k ∈ Finset.range (m - (r' + 1) + 1),
            ((-1 : ℤ) ^ k * ((m - (r' + 1)).choose k : ℤ))) = 0 := by
          simpa [hpos.ne'] using Int.alternating_sum_range_choose (n := m - (r' + 1))
        have hsplit : Finset.range (m - (r' + 1) + 1) =
            insert 0 (Finset.Icc 1 (m - (r' + 1))) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)] at h0
        have hcast := congrArg (Int.cast : ℤ → R) h0
        push_cast at hcast
        have hneg : ∑ k ∈ Finset.Icc 1 (m - (r' + 1)),
            (-1 : R) ^ (k + 1) * ((m - (r' + 1)).choose k : R) =
            -(∑ k ∈ Finset.Icc 1 (m - (r' + 1)),
              (-1 : R) ^ k * ((m - (r' + 1)).choose k : R)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ]; ring
        rw [hneg]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at hcast
        exact (eq_neg_of_add_eq_zero_left hcast).symm
      have hIcc_split : Finset.Icc (r' + 1) m = insert (r' + 1) (Finset.Icc (r' + 2) m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hih := ih m (by omega)
      dsimp only [Nat.succ_eq_add_one] at hih
      rw [hIcc_split, Finset.sum_insert (by simp)] at hih
      have hS2 : ∑ j ∈ Finset.Icc (r' + 2) m,
          (-1 : R) ^ (r' + 1 + j) * ((j - 1).choose r' : R) * (m.choose j : R) =
          1 - (m.choose (r' + 1) : R) := by
        have hfirst : (-1 : R) ^ (r' + 1 + (r' + 1)) * ((r' + 1 - 1).choose (r' + 1 - 1) : R) *
            (m.choose (r' + 1) : R) = (m.choose (r' + 1) : R) := by
          have : r' + 1 + (r' + 1) = 2 * (r' + 1) := by omega
          rw [this, pow_mul, neg_one_sq, one_pow, Nat.choose_self]
          simp
        rw [hfirst, Nat.add_sub_cancel] at hih
        exact eq_sub_of_add_eq' hih.symm
      rw [hS1, hS1_val, mul_one, hS2]
      ring

/-- **Lemma 2** (`lem:basic_identity`, integer binomial form): For all nonnegative integers
`m, k, r` with `r ≤ k`,
$$\sum_{j=k+1}^m (-1)^j \binom{j-1}{r-1} \binom{m}{j}
  = (-1)^{k+1} \sum_{i=1}^r \binom{k-i}{r-i} \binom{m-i}{k-i+1}.$$
This holds for every `r ≥ 0`, including `r = 0`, using `intChoose`. -/
theorem alternating_choose_tail_eq_intChoose {R : Type*} [CommRing R] :
    ∀ m k r : ℕ, r ≤ k →
      ∑ j ∈ Finset.Icc (k + 1) m,
        (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) ((r : ℤ) - 1) : R) * (m.choose j : R) =
      (-1 : R) ^ (k + 1) * ∑ i ∈ Finset.Icc 1 r,
        (intChoose ((k : ℤ) - i) ((r : ℤ) - i) : R) *
          (intChoose ((m : ℤ) - i) ((k : ℤ) - i + 1) : R) := by
  intro m
  induction m with
  | zero =>
    intro k r hrk
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hzero : ∀ i ∈ Finset.Icc 1 r,
        intChoose ((0 : ℕ) - (i : ℤ)) ((k : ℤ) - i + 1) = 0 := fun i hi ↦ by
      have hi1 := (Finset.mem_Icc.mp hi).1
      exact intChoose_of_neg_left (by omega) _
    have hsum0 : ∑ i ∈ Finset.Icc 1 r, (intChoose ((k : ℤ) - i) ((r : ℤ) - i) : R) *
        (intChoose ((0 : ℕ) - (i : ℤ)) ((k : ℤ) - i + 1) : R) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Nat.cast_zero, mul_zero]
    rw [hsum0, mul_zero]
  | succ m' ih =>
    intro k r hrk
    by_cases hmk : m' + 1 < k
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have hzero : ∀ i ∈ Finset.Icc 1 r,
          intChoose (((m' + 1 : ℕ) : ℤ) - i) ((k : ℤ) - i + 1) = 0 := fun i hi ↦ by
        exact intChoose_of_lt (by omega)
      have hsum0 : ∑ i ∈ Finset.Icc 1 r, (intChoose ((k : ℤ) - i) ((r : ℤ) - i) : R) *
          (intChoose (((m' + 1 : ℕ) : ℤ) - i) ((k : ℤ) - i + 1) : R) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Nat.cast_zero, mul_zero]
      rw [hsum0, mul_zero]
    · by_cases hmeq : m' + 1 = k
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        have hzero : ∀ i ∈ Finset.Icc 1 r,
            intChoose (((m' + 1 : ℕ) : ℤ) - i) ((k : ℤ) - i + 1) = 0 := fun i hi ↦ by
          exact intChoose_of_lt (by omega)
        have hsum0 : ∑ i ∈ Finset.Icc 1 r, (intChoose ((k : ℤ) - i) ((r : ℤ) - i) : R) *
            (intChoose (((m' + 1 : ℕ) : ℤ) - i) ((k : ℤ) - i + 1) : R) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Nat.cast_zero, mul_zero]
        rw [hsum0, mul_zero]
      · have hmk' : k ≤ m' := by omega
        cases r with
        | zero =>
          simp only [CharP.cast_eq_zero, zero_sub, Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)),
            Finset.sum_empty, mul_zero]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [intChoose_of_neg_right _ (by omega)]
            simp
        | succ r' =>
          cases k with
          | zero => omega
          | succ k' =>
            -- Paper's exact induction step (main.tex:110-124)
            have hrk' : r' ≤ k' := by omega
            have hstep1 : ∑ j ∈ Finset.Icc (k' + 2) (m' + 1),
                (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) ((r' + 1 : ℕ) - 1) : R) *
                  ((m' + 1).choose j : R) =
                ∑ j ∈ Finset.Icc (k' + 2) (m' + 1),
                  (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) r' : R) * (m'.choose (j - 1) : R) +
                ∑ j ∈ Finset.Icc (k' + 2) m',
                  (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) r' : R) * (m'.choose j : R) := by
              have hterm : ∀ j ∈ Finset.Icc (k' + 2) (m' + 1),
                  (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) ((r' + 1 : ℕ) - 1) : R) *
                    ((m' + 1).choose j : R) =
                  (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) r' : R) * (m'.choose (j - 1) : R) +
                  (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) r' : R) * (m'.choose j : R) := by
                intro j hj
                have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
                have hpas : (m' + 1).choose j = m'.choose (j - 1) + m'.choose j := by
                  conv_lhs => rw [← Nat.sub_add_cancel hj1, Nat.choose_succ_succ]
                  simp [Nat.sub_add_cancel hj1]
                rw [show ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ) by omega, hpas]
                push_cast
                ring
              rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
              congr 1
              have hsplit : Finset.Icc (k' + 2) (m' + 1) =
                  insert (m' + 1) (Finset.Icc (k' + 2) m') := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsplit, Finset.sum_insert (by simp),
                Nat.choose_eq_zero_of_lt (by omega : m' < m' + 1)]
              simp
            have hshift : ∑ j ∈ Finset.Icc (k' + 2) (m' + 1),
                (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) r' : R) * (m'.choose (j - 1) : R) =
                ∑ j ∈ Finset.Icc (k' + 1) m',
                  (-1 : R) ^ (j + 1) * (intChoose (j : ℤ) r' : R) * (m'.choose j : R) := by
              refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
              · intro j hj
                have := Finset.mem_Icc.mp hj
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              · intro j₁ hj₁ j₂ hj₂ h
                have := (Finset.mem_Icc.mp hj₁).1
                have := (Finset.mem_Icc.mp hj₂).1
                omega
              · intro j hj
                have := Finset.mem_Icc.mp hj
                exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j hj
                have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
                rw [show ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 by omega,
                  show j - 1 + 1 = j by omega]
            have hsplit2 : Finset.Icc (k' + 1) m' =
                insert (k' + 1) (Finset.Icc (k' + 2) m') := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hstep1, hshift, hsplit2, Finset.sum_insert (by simp)]
            have hcombine : (∑ j ∈ Finset.Icc (k' + 2) m',
                (-1 : R) ^ (j + 1) * (intChoose (j : ℤ) r' : R) * (m'.choose j : R)) +
                (∑ j ∈ Finset.Icc (k' + 2) m',
                  (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) r' : R) * (m'.choose j : R)) =
                ∑ j ∈ Finset.Icc (k' + 2) m',
                  (-1 : R) ^ (j + 1) * (intChoose ((j : ℤ) - 1) ((r' : ℤ) - 1) : R) *
                    (m'.choose j : R) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
              have hpas : intChoose (j : ℤ) r' =
                  intChoose ((j : ℤ) - 1) ((r' : ℤ) - 1) + intChoose ((j : ℤ) - 1) r' := by
                have h := intChoose_succ_succ (t := (j : ℤ) - 1) (s := (r' : ℤ) - 1) (by omega)
                simpa [sub_add_cancel] using h
              have heq : (intChoose ((j : ℤ) - 1) ((r' : ℤ) - 1) : R) =
                  (intChoose (j : ℤ) r' : R) - (intChoose ((j : ℤ) - 1) r' : R) := by
                have h := congrArg (Nat.cast : ℕ → R) hpas
                push_cast at h
                linear_combination -h
              rw [heq, pow_succ]
              ring
            have hk_pas : intChoose ((k' + 1 : ℕ) : ℤ) r' =
                intChoose (k' : ℤ) ((r' : ℤ) - 1) + intChoose (k' : ℤ) r' := by
              have h := intChoose_succ_succ (t := (k' : ℤ)) (s := (r' : ℤ) - 1) (by omega)
              simpa [sub_add_cancel] using h
            have hhead : (-1 : R) ^ (k' + 1 + 1) * (intChoose ((k' + 1 : ℕ) : ℤ) r' : R) *
                (m'.choose (k' + 1) : R) =
                (-1 : R) ^ (k' + 1 + 1) * (intChoose (k' : ℤ) ((r' : ℤ) - 1) : R) *
                  (m'.choose (k' + 1) : R) +
                (-1 : R) ^ (k' + 1 + 1) * (intChoose (k' : ℤ) r' : R) *
                  (m'.choose (k' + 1) : R) := by
              rw [hk_pas]
              push_cast
              ring
            have hH_rec : ∑ j ∈ Finset.Icc (k' + 1) m',
                (-1 : R) ^ (j + 1) * (intChoose ((j : ℤ) - 1) ((r' : ℤ) - 1) : R) *
                  (m'.choose j : R) =
                -(∑ j ∈ Finset.Icc (k' + 1) m',
                  (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) ((r' : ℤ) - 1) : R) *
                    (m'.choose j : R)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [pow_succ]; ring
            have hcomb2 : (-1 : R) ^ (k' + 1 + 1) * (intChoose (k' : ℤ) r' : R) *
                (m'.choose (k' + 1) : R) +
                (-1 : R) ^ (k' + 1 + 1) * (intChoose (k' : ℤ) ((r' : ℤ) - 1) : R) *
                  (m'.choose (k' + 1) : R) +
                ∑ j ∈ Finset.Icc (k' + 2) m',
                  (-1 : R) ^ (j + 1) * (intChoose ((j : ℤ) - 1) ((r' : ℤ) - 1) : R) *
                    (m'.choose j : R) =
                (-1 : R) ^ (k' + 2) * (intChoose (k' : ℤ) r' : R) * (m'.choose (k' + 1) : R) +
                ∑ j ∈ Finset.Icc (k' + 1) m',
                  (-1 : R) ^ (j + 1) * (intChoose ((j : ℤ) - 1) ((r' : ℤ) - 1) : R) *
                    (m'.choose j : R) := by
              rw [hsplit2, Finset.sum_insert (by simp)]
              simp only [show k' + 1 + 1 = k' + 2 by omega,
                show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by omega]
              ring
            rw [add_assoc, hcombine, hhead]
            have hrearr :
                (-1 : R) ^ (k' + 1 + 1) * (intChoose (k' : ℤ) ((r' : ℤ) - 1) : R) *
                    (m'.choose (k' + 1) : R) +
                  (-1 : R) ^ (k' + 1 + 1) * (intChoose (k' : ℤ) r' : R) *
                    (m'.choose (k' + 1) : R) +
                  ∑ j ∈ Finset.Icc (k' + 2) m',
                    (-1 : R) ^ (j + 1) * (intChoose ((j : ℤ) - 1) ((r' : ℤ) - 1) : R) *
                      (m'.choose j : R) =
                (-1 : R) ^ (k' + 2) * (intChoose (k' : ℤ) r' : R) * (m'.choose (k' + 1) : R) +
                  ∑ j ∈ Finset.Icc (k' + 1) m',
                    (-1 : R) ^ (j + 1) * (intChoose ((j : ℤ) - 1) ((r' : ℤ) - 1) : R) *
                      (m'.choose j : R) := by
              rw [hsplit2, Finset.sum_insert (by simp)]
              simp only [show k' + 1 + 1 = k' + 2 by omega,
                show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by omega]
              ring
            rw [hrearr, hH_rec, ih k' r' hrk']
            have hshift_rhs : (-1 : R) ^ (k' + 2) *
                ∑ i ∈ Finset.Icc 1 (r' + 1),
                  (intChoose (((k' + 1 : ℕ) : ℤ) - i) (((r' + 1 : ℕ) : ℤ) - i) : R) *
                    (intChoose (((m' + 1 : ℕ) : ℤ) - i) (((k' + 1 : ℕ) : ℤ) - i + 1) : R) =
                (-1 : R) ^ (k' + 2) * (intChoose (k' : ℤ) r' : R) * (m'.choose (k' + 1) : R) -
                (-1 : R) ^ (k' + 1) * ∑ i ∈ Finset.Icc 1 r',
                  (intChoose ((k' : ℤ) - i) ((r' : ℤ) - i) : R) *
                    (intChoose ((m' : ℤ) - i) ((k' : ℤ) - i + 1) : R) := by
              have hIcc_r : Finset.Icc 1 (r' + 1) = insert 1 (Finset.Icc 2 (r' + 1)) := by
                ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc_r, Finset.sum_insert (by simp), mul_add]
              have h1 : (intChoose (((k' + 1 : ℕ) : ℤ) - (1 : ℕ))
                  (((r' + 1 : ℕ) : ℤ) - (1 : ℕ)) : R) *
                  (intChoose (((m' + 1 : ℕ) : ℤ) - (1 : ℕ))
                    (((k' + 1 : ℕ) : ℤ) - (1 : ℕ) + 1) : R) =
                  (intChoose (k' : ℤ) r' : R) * (m'.choose (k' + 1) : R) := by
                simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
                rw [show (k' : ℤ) + 1 = ((k' + 1 : ℕ) : ℤ) by omega, intChoose_of_natCast,
                  intChoose_of_natCast]
              have h2 : ∑ i ∈ Finset.Icc 2 (r' + 1),
                  (intChoose (((k' + 1 : ℕ) : ℤ) - i) (((r' + 1 : ℕ) : ℤ) - i) : R) *
                    (intChoose (((m' + 1 : ℕ) : ℤ) - i) (((k' + 1 : ℕ) : ℤ) - i + 1) : R) =
                  ∑ i ∈ Finset.Icc 1 r',
                    (intChoose ((k' : ℤ) - i) ((r' : ℤ) - i) : R) *
                      (intChoose ((m' : ℤ) - i) ((k' : ℤ) - i + 1) : R) := by
                refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
                · intro i hi
                  have := Finset.mem_Icc.mp hi
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                · intro i₁ hi₁ i₂ hi₂ h
                  have := (Finset.mem_Icc.mp hi₁).1
                  have := (Finset.mem_Icc.mp hi₂).1
                  omega
                · intro i hi; have := Finset.mem_Icc.mp hi
                  exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro i hi
                  have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
                  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hi1]
                  congr 2 <;> congr 1 <;> omega
              rw [h1, h2]
              rw [show k' + 2 = (k' + 1) + 1 by omega, pow_succ]
              ring
            rw [hshift_rhs, sub_eq_add_neg]

/-- **Lemma 2** (`lem:basic_identity`, `Nat.choose` form): For `1 ≤ r ≤ k` and any `m : ℕ`,
$$\sum_{j=k+1}^m (-1)^j \binom{j-1}{r-1} \binom{m}{j}
  = (-1)^{k+1} \sum_{i=1}^r \binom{k-i}{r-i} \binom{m-i}{k-i+1}.$$ -/
theorem alternating_choose_tail_eq {R : Type*} [CommRing R] (m : ℕ) {k r : ℕ}
    (hr : 0 < r) (hrk : r ≤ k) :
    ∑ j ∈ Finset.Icc (k + 1) m,
      (-1 : R) ^ j * ((j - 1).choose (r - 1) : R) * (m.choose j : R) =
    (-1 : R) ^ (k + 1) * ∑ i ∈ Finset.Icc 1 r,
      ((k - i).choose (r - i) : R) * ((m - i).choose (k - i + 1) : R) := by
  have h := alternating_choose_tail_eq_intChoose (R := R) m k r hrk
  have hlhs : ∑ j ∈ Finset.Icc (k + 1) m,
      (-1 : R) ^ j * (intChoose ((j : ℤ) - 1) ((r : ℤ) - 1) : R) * (m.choose j : R) =
      ∑ j ∈ Finset.Icc (k + 1) m,
        (-1 : R) ^ j * ((j - 1).choose (r - 1) : R) * (m.choose j : R) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega,
      show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega, intChoose_of_natCast]
  have hrhs : ∑ i ∈ Finset.Icc 1 r,
      (intChoose ((k : ℤ) - i) ((r : ℤ) - i) : R) *
        (intChoose ((m : ℤ) - i) ((k : ℤ) - i + 1) : R) =
      ∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : R) * ((m - i).choose (k - i + 1) : R) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := (Finset.mem_Icc.mp hi).2
    have hik : i ≤ k := hir.trans hrk
    rw [show (k : ℤ) - i + 1 = (((k + 1 : ℕ) : ℤ) - i) by omega,
      intChoose_sub_eq_natChoose m i (k + 1) (by omega),
      show k + 1 - i = k - i + 1 by omega,
      show (k : ℤ) - i = ((k - i : ℕ) : ℤ) by omega,
      show (r : ℤ) - i = ((r - i : ℕ) : ℤ) by omega, intChoose_of_natCast]
  rw [hlhs, hrhs] at h
  exact h

/-- Pointwise truncated inclusion-exclusion identity for `1 ≤ r ≤ k` and any `m : ℕ`:
$$\mathbf{1}\{m \ge r\} = \sum_{j=r}^k (-1)^{r+j} \binom{j-1}{r-1} \binom{m}{j}
  + (-1)^{r+k+1} \sum_{i=1}^r \binom{k-i}{r-i} \binom{m-i}{k-i+1}.$$ -/
theorem indicator_ge_eq_partial_add_remainder {R : Type*} [CommRing R] (m : ℕ) {k r : ℕ}
    (hr : 0 < r) (hrk : r ≤ k) :
    (if r ≤ m then (1 : R) else 0) =
      (∑ j ∈ Finset.Icc r k,
        (-1 : R) ^ (r + j) * ((j - 1).choose (r - 1) : R) * (m.choose j : R)) +
      (-1 : R) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : R) * ((m - i).choose (k - i + 1) : R) := by
  rw [indicator_ge_eq_alternating_choose hr m]
  by_cases hmk : m ≤ k
  · have hzero2 : ∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : R) * ((m - i).choose (k - i + 1) : R) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hik : i ≤ k := (Finset.mem_Icc.mp hi).2.trans hrk
        rw [Nat.choose_eq_zero_of_lt (by omega : m - i < k - i + 1), Nat.cast_zero, mul_zero]
    rw [hzero2, mul_zero, add_zero]
    by_cases hrm : r ≤ m
    · have hpart : Finset.Icc r k = Finset.Icc r m ∪ Finset.Icc (m + 1) k := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc r m) (Finset.Icc (m + 1) k) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          have := (Finset.mem_Icc.mp h1).2
          have := (Finset.mem_Icc.mp h2).1
          omega
      have hzero1 : ∑ j ∈ Finset.Icc (m + 1) k,
          (-1 : R) ^ (r + j) * ((j - 1).choose (r - 1) : R) * (m.choose j : R) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hm : m < j := (Finset.mem_Icc.mp hj).1
          rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, mul_zero]
      rw [hpart, Finset.sum_union hdisj, hzero1, add_zero]
    · have hmr : m < r := Nat.lt_of_not_ge hrm
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      symm
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hmj : m < j := lt_of_lt_of_le hmr (Finset.mem_Icc.mp hj).1
        rw [Nat.choose_eq_zero_of_lt hmj, Nat.cast_zero, mul_zero]
  · have hkm : k < m := Nat.lt_of_not_ge hmk
    have hpart : Finset.Icc r m = Finset.Icc r k ∪ Finset.Icc (k + 1) m := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc r k) (Finset.Icc (k + 1) m) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2
        have := (Finset.mem_Icc.mp h2).1
        omega
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    have hfac : ∑ j ∈ Finset.Icc (k + 1) m,
        (-1 : R) ^ (r + j) * ((j - 1).choose (r - 1) : R) * (m.choose j : R) =
        (-1 : R) ^ r * ∑ j ∈ Finset.Icc (k + 1) m,
          (-1 : R) ^ j * ((j - 1).choose (r - 1) : R) * (m.choose j : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]; ring
    rw [hfac, alternating_choose_tail_eq m hr hrk]
    rw [← mul_assoc, ← pow_add, show r + (k + 1) = r + k + 1 by omega]

end CombinatorialIdentities

section ProbabilityFormulas

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- When $A_0, \ldots, A_{n-1}$ are measurable events in a finite measure space, `sumInterProb`
equals $\frac{1}{j!} \mathbb{E}[X_{(j)}]$ where $X = \mathrm{eventCount}\,A$. -/
theorem factorial_mul_sumInterProb_eq_factorialMoment {n : ℕ} {A : Fin n → Set Ω}
    (hA : ∀ a, MeasurableSet (A a)) (j : ℕ) :
    (Nat.factorial j : ℝ) * sumInterProb P A j =
      factorialMoment (fun ω ↦ (eventCount A ω : ℝ)) j P := by
  rw [sumInterProb_def, ← factorialMoment_sum_indicator_eq_powersetCard Finset.univ
    (fun a _ ↦ hA a) j]
  congr 1

/-- Helper expressing the expectation of $\binom{X}{j}$ for $X = \mathrm{eventCount}\,A$
as $S_j$. -/
lemma integral_eventCount_choose_eq_sumInterProb {n : ℕ} {A : Fin n → Set Ω}
    (hA : ∀ a, MeasurableSet (A a)) (j : ℕ) :
    ∫ ω, (Nat.choose (eventCount A ω) j : ℝ) ∂P = sumInterProb P A j := by
  have hid : ∀ ω, (Nat.choose (eventCount A ω) j : ℝ) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (⋂ a ∈ t, A a).indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    have hdesc := descPochhammer_eval_sum_indicator Finset.univ A j ω
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul] at hdesc
    have hev : (∑ a ∈ (Finset.univ : Finset (Fin n)), (A a).indicator (1 : Ω → ℕ) ω) =
        eventCount A ω := by
      simp [eventCount_apply]
    rw [hev] at hdesc
    have hne : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne hdesc
  simp_rw [hid]
  rw [integral_finsetSum]
  · rw [sumInterProb_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simpa only [Pi.one_def] using
      integral_indicator_one (Finset.measurableSet_biInter t fun a _ ↦ hA a)
  · intro t _
    exact (integrable_const (1 : ℝ)).indicator (Finset.measurableSet_biInter t fun a _ ↦ hA a)

/-- Measurability of `eventCount A`. -/
lemma measurable_eventCount {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a)) :
    Measurable (eventCount A) := by
  have heq : eventCount A = fun ω ↦ ∑ a : Fin n, (A a).indicator (1 : Ω → ℕ) ω := by
    ext ω; simp [eventCount_apply]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.indicator (hA a)

/-- Integrability of any bounded-domain natural binomial expression of `eventCount A` on a finite
measure space. -/
lemma integrable_natCast_comp_eventCount {n : ℕ} {A : Fin n → Set Ω}
    (hA : ∀ a, MeasurableSet (A a)) (f : ℕ → ℕ) :
    Integrable (fun ω ↦ (f (eventCount A ω) : ℝ)) P := by
  have hmeas : Measurable (fun ω ↦ (f (eventCount A ω) : ℝ)) :=
    measurable_from_top.comp (measurable_from_top.comp (measurable_eventCount hA))
  have hbound : ∀ ω, ‖(f (eventCount A ω) : ℝ)‖ ≤
      (((Finset.range (n + 1)).sup f : ℕ) : ℝ) := fun ω ↦ by
    have hle : eventCount A ω ≤ n := by
      rw [eventCount_apply]
      calc
        ∑ a : Fin n, (A a).indicator 1 ω
          ≤ ∑ _a : Fin n, 1 := Finset.sum_le_sum fun a _ ↦ by
            by_cases h : ω ∈ A a <;> simp [h]
        _ = n := by simp
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  exact Integrable.of_bound hmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)

/-- **Theorem 1** (unlabeled Section 2 theorem, `main.tex:91-94`): With $X = \mathrm{eventCount}\,A$
the number of events $A_0, \ldots, A_{n-1}$ that occur, for every $r > 0$,
$$P(X \ge r) = \sum_{j=r}^n (-1)^{r+j} \binom{j-1}{r-1} S_j.$$ -/
theorem prob_eventCount_ge_eq_inclusion_exclusion {n : ℕ} {A : Fin n → Set Ω}
    (hA : ∀ a, MeasurableSet (A a)) {r : ℕ} (hr : 0 < r) :
    P.real {ω | r ≤ eventCount A ω} = bonferroniPartialSum P A r n := by
  have hmeas_set : MeasurableSet {ω | r ≤ eventCount A ω} :=
    (measurable_eventCount hA) measurableSet_Ici
  have hind : ∀ ω, {ω | r ≤ eventCount A ω}.indicator (1 : Ω → ℝ) ω =
      ∑ j ∈ Finset.Icc r n,
        (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
          (Nat.choose (eventCount A ω) j : ℝ) := fun ω ↦ by
    have hid := indicator_ge_eq_alternating_choose (R := ℝ) hr (eventCount A ω)
    have hle : eventCount A ω ≤ n := by
      rw [eventCount_apply]
      calc
        ∑ a : Fin n, (A a).indicator 1 ω
          ≤ ∑ _a : Fin n, 1 := Finset.sum_le_sum fun a _ ↦ by
            by_cases h : ω ∈ A a <;> simp [h]
        _ = n := by simp
    have htrunc : ∑ j ∈ Finset.Icc r (eventCount A ω),
          (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
            (Nat.choose (eventCount A ω) j : ℝ) =
        ∑ j ∈ Finset.Icc r n,
          (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
            (Nat.choose (eventCount A ω) j : ℝ) := by
      by_cases hrm : r ≤ eventCount A ω
      · have hpart : Finset.Icc r n =
            Finset.Icc r (eventCount A ω) ∪ Finset.Icc (eventCount A ω + 1) n := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc r (eventCount A ω))
            (Finset.Icc (eventCount A ω + 1) n) :=
          Finset.disjoint_left.mpr fun j h1 h2 ↦ by
            have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
        rw [hpart, Finset.sum_union hdisj]
        have hzero : ∑ j ∈ Finset.Icc (eventCount A ω + 1) n,
            (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
              (Nat.choose (eventCount A ω) j : ℝ) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hlt : eventCount A ω < j := (Finset.mem_Icc.mp hj).1
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
        rw [hzero, add_zero]
      · have hzero1 : Finset.Icc r (eventCount A ω) = ∅ := Finset.Icc_eq_empty hrm
        have hzero2 : ∑ j ∈ Finset.Icc r n,
            (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
              (Nat.choose (eventCount A ω) j : ℝ) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hlt : eventCount A ω < j := lt_of_lt_of_le (not_le.mp hrm) (Finset.mem_Icc.mp hj).1
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
        rw [hzero1, Finset.sum_empty, hzero2]
    rw [← htrunc, ← hid]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  calc
    P.real {ω | r ≤ eventCount A ω}
      = ∫ ω, {ω | r ≤ eventCount A ω}.indicator (1 : Ω → ℝ) ω ∂P :=
          (integral_indicator_one hmeas_set).symm
    _ = ∫ ω, ∑ j ∈ Finset.Icc r n,
          (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
            (Nat.choose (eventCount A ω) j : ℝ) ∂P := by simp_rw [hind]
    _ = ∑ j ∈ Finset.Icc r n,
          ∫ ω, (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
            (Nat.choose (eventCount A ω) j : ℝ) ∂P := by
          refine integral_finsetSum _ fun j _ ↦ ?_
          exact (integrable_natCast_comp_eventCount hA (fun m ↦ m.choose j)).const_mul _
    _ = bonferroniPartialSum P A r n := by
          rw [bonferroniPartialSum_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, integral_eventCount_choose_eq_sumInterProb hA j]

omit [MeasurableSpace Ω] in
/-- Pointwise indicator decomposition behind Theorem 2 (`main.tex:131`). -/
theorem indicator_ge_eq_partial_add_remainder_eventCount {n : ℕ} (A : Fin n → Set Ω)
    {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) (ω : Ω) :
    {ω' | r ≤ eventCount A ω'}.indicator (1 : Ω → ℝ) ω =
      (∑ j ∈ Finset.Icc r k,
        (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
          (Nat.choose (eventCount A ω) j : ℝ)) +
      (-1 : ℝ) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : ℝ) *
          (Nat.choose (eventCount A ω - i) (k - i + 1) : ℝ) := by
  have hid := indicator_ge_eq_partial_add_remainder (R := ℝ) (eventCount A ω) hr hrk
  rw [← hid]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

/-- **Theorem 2** (`thm:bounds_k`, `main.tex:126-133`): For $1 \le r \le k$,
$$P(X \ge r) = \sum_{j=r}^k (-1)^{r+j} \binom{j-1}{r-1} S_j
  + (-1)^{r+k+1} \sum_{i=1}^r \binom{k-i}{r-i} \mathbb{E}\!\left[\binom{X-i}{k-i+1}\right].$$ -/
theorem prob_eventCount_ge_eq_partial_add_remainder {n : ℕ} {A : Fin n → Set Ω}
    (hA : ∀ a, MeasurableSet (A a)) {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) :
    P.real {ω | r ≤ eventCount A ω} = bonferroniPartialSum P A r k +
      (-1 : ℝ) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
        ((k - i).choose (r - i) : ℝ) *
          ∫ ω, (Nat.choose (eventCount A ω - i) (k - i + 1) : ℝ) ∂P := by
  have hmeas_set : MeasurableSet {ω | r ≤ eventCount A ω} :=
    (measurable_eventCount hA) measurableSet_Ici
  have hInt1 : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc r k,
      (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
        (Nat.choose (eventCount A ω) j : ℝ)) P :=
    integrable_finsetSum _ fun j _ ↦
      (integrable_natCast_comp_eventCount hA (fun m ↦ m.choose j)).const_mul _
  have hInt2 : Integrable (fun ω ↦ (-1 : ℝ) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
      ((k - i).choose (r - i) : ℝ) *
        (Nat.choose (eventCount A ω - i) (k - i + 1) : ℝ)) P :=
    (integrable_finsetSum _ fun i _ ↦
      (integrable_natCast_comp_eventCount hA
        (fun m ↦ (m - i).choose (k - i + 1))).const_mul _).const_mul _
  calc
    P.real {ω | r ≤ eventCount A ω}
      = ∫ ω, {ω' | r ≤ eventCount A ω'}.indicator (1 : Ω → ℝ) ω ∂P :=
          (integral_indicator_one hmeas_set).symm
    _ = ∫ ω, ((∑ j ∈ Finset.Icc r k,
            (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
              (Nat.choose (eventCount A ω) j : ℝ)) +
          (-1 : ℝ) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
            ((k - i).choose (r - i) : ℝ) *
              (Nat.choose (eventCount A ω - i) (k - i + 1) : ℝ)) ∂P := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          exact indicator_ge_eq_partial_add_remainder_eventCount A hr hrk ω
    _ = (∫ ω, ∑ j ∈ Finset.Icc r k,
            (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) *
              (Nat.choose (eventCount A ω) j : ℝ) ∂P) +
          ∫ ω, (-1 : ℝ) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
            ((k - i).choose (r - i) : ℝ) *
              (Nat.choose (eventCount A ω - i) (k - i + 1) : ℝ) ∂P :=
          integral_add hInt1 hInt2
    _ = bonferroniPartialSum P A r k +
          (-1 : ℝ) ^ (r + k + 1) * ∑ i ∈ Finset.Icc 1 r,
            ((k - i).choose (r - i) : ℝ) *
              ∫ ω, (Nat.choose (eventCount A ω - i) (k - i + 1) : ℝ) ∂P := by
          congr 1
          · rw [integral_finsetSum _ fun j _ ↦
              (integrable_natCast_comp_eventCount hA (fun m ↦ m.choose j)).const_mul _]
            rw [bonferroniPartialSum_def]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_const_mul, integral_eventCount_choose_eq_sumInterProb hA j]
          · rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
              (integrable_natCast_comp_eventCount hA
                (fun m ↦ (m - i).choose (k - i + 1))).const_mul _]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- Classical Bonferroni lower bound (`eq:inc_exc` and Section 2 Remark): when `r + k` is odd
(e.g. `k = r + i` with `i` odd), `bonferroniPartialSum P A r k ≤ P(X ≥ r)`. -/
theorem bonferroniPartialSum_le_prob_eventCount_ge {n : ℕ} {A : Fin n → Set Ω}
    (hA : ∀ a, MeasurableSet (A a)) {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (hodd : Odd (r + k)) :
    bonferroniPartialSum P A r k ≤ P.real {ω | r ≤ eventCount A ω} := by
  rw [prob_eventCount_ge_eq_partial_add_remainder hA hr hrk]
  have hpow : (-1 : ℝ) ^ (r + k + 1) = 1 := by
    obtain ⟨m, hm⟩ := hodd
    rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
  rw [hpow, one_mul, le_add_iff_nonneg_right]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Classical Bonferroni upper bound (`eq:inc_exc` and Section 2 Remark): when `r + k` is even
(e.g. `k = r + i + 1` with `i` odd), `P(X ≥ r) ≤ bonferroniPartialSum P A r k`. -/
theorem prob_eventCount_ge_le_bonferroniPartialSum {n : ℕ} {A : Fin n → Set Ω}
    (hA : ∀ a, MeasurableSet (A a)) {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (heven : Even (r + k)) :
    P.real {ω | r ≤ eventCount A ω} ≤ bonferroniPartialSum P A r k := by
  rw [prob_eventCount_ge_eq_partial_add_remainder hA hr hrk]
  have hpow : (-1 : ℝ) ^ (r + k + 1) = -1 := by
    obtain ⟨m, hm⟩ := heven
    rw [hm, show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow, neg_one_mul, add_le_iff_nonpos_right, neg_nonpos]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

end ProbabilityFormulas

end Papers.arxiv_2505_12243
