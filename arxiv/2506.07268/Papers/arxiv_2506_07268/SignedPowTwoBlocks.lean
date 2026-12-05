module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   Kuldeep S. Meel, "CNFs and DNFs with Exactly $k$ Solutions", arXiv:2506.07268,
   https://arxiv.org/abs/2506.07268, DOI: https://doi.org/10.4230/LIPIcs.SAT.2025.9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07268.IdealsAndDNF

/-!
# Signed Power-of-Two Block Bounds

This module formalizes Observation 3.4 and the signed power-of-two
block-count inequalities from Section 3 of Chandran, Gajjala, and Meel (`arXiv:2506.07268`):

1. **Single power-of-two perturbations**: Adding or subtracting $1$ or a single power of two $2^y$
   changes the binary block count $bl(\cdot)$ by at most $1$ (`blockCount_succ_le`,
   `blockCount_le_succ`, `blockCount_add_two_pow_le`, `blockCount_le_add_two_pow`, and
   `blockCount_two_pow_sub_le`).
2. **Signed power-of-two sum bound (Observation 3.4, )**:
   `Papers.arxiv_2506_07268.blockCount_le_of_signed_pow_two_sum`, showing that if a positive
   integer $k = \mathrm{evalSignedPow2}(ts) \ge 1$ is expressed as a signed sum of $t$ powers of
   two $\sum_{i=1}^t (-1)^{x_i} 2^{y_i}$, then $bl(k) \le t$.
3. **Paired positive/negative power-of-two bound**:
   `Papers.arxiv_2506_07268.blockCount_le_sumPow2_sub`, showing that for $P$ positive powers of
   two (`sumPow2 pos`) and $N \ge 1$ negative powers of two (`sumPow2 neg`) with positive
   difference, $bl(\sum_{i=1}^P 2^{a_i} - \sum_{j=1}^N 2^{b_j}) \le P + N - 1$.

## Main declarations

- `Papers.arxiv_2506_07268.sumPow2`: Sum $\sum_{y \in ys} 2^y$ of a list of exponents.
- `Papers.arxiv_2506_07268.evalSignedPow2`: Signed integer sum of powers of two
  $\sum_{(s, y)} (\text{if } s \text{ then } 2^y \text{ else } -2^y)$.
- `Papers.arxiv_2506_07268.blockCount_add_two_pow_le`,
  `Papers.arxiv_2506_07268.blockCount_le_add_two_pow`: Single power-of-two block-count bounds.
- `Papers.arxiv_2506_07268.blockCount_le_of_signed_pow_two_sum`: Observation 3.4.
- `Papers.arxiv_2506_07268.blockCount_le_sumPow2_sub`: Paired positive/negative power-of-two
  block-count bound.

## Source correspondence

- Section 3: `blockCount_add_two_pow_le`, `blockCount_le_add_two_pow`,
  `sumPow2`, `evalSignedPow2`, `blockCount_le_of_signed_pow_two_sum`, `blockCount_le_sumPow2_sub`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07268

section BlockLowerBounds

/-- Adding $1$ changes the block count by at most $1$: $bl(m + 1) \le bl(m) + 1$. -/
lemma blockCount_succ_le (m : ℕ) : blockCount (m + 1) ≤ blockCount m + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with hm0 | hm1
    · have hm_eq : m = 2 * (m / 2) := by omega
      have hsucc_eq : m + 1 = 2 * (m / 2) + 1 := by omega
      have hm_block : blockCount m = blockCount (m / 2) := by
        conv_lhs => rw [hm_eq, blockCount_two_mul]
      calc blockCount (m + 1) = blockCount (2 * (m / 2) + 1) := by rw [hsucc_eq]
        _ = blockCount (m / 2) + if (m / 2) % 2 = 0 then 1 else 0 :=
              blockCount_two_mul_add_one _
        _ ≤ blockCount (m / 2) + 1 := by split_ifs <;> omega
        _ = blockCount m + 1 := by rw [hm_block]
    · have hm_eq : m = 2 * (m / 2) + 1 := by omega
      have hsucc_eq : m + 1 = 2 * (m / 2 + 1) := by omega
      have hlt : m / 2 < m := by omega
      have hih := ih (m / 2) hlt
      calc blockCount (m + 1) = blockCount (2 * (m / 2 + 1)) := by rw [hsucc_eq]
        _ = blockCount (m / 2 + 1) := blockCount_two_mul _
        _ ≤ blockCount (m / 2) + 1 := hih
        _ ≤ blockCount (2 * (m / 2) + 1) + 1 := by
              rw [blockCount_two_mul_add_one]
              split_ifs <;> omega
        _ = blockCount m + 1 := by rw [← hm_eq]

/-- Subtracting $1$ changes the block count by at most $1$: $bl(m) \le bl(m + 1) + 1$. -/
lemma blockCount_le_succ (m : ℕ) : blockCount m ≤ blockCount (m + 1) + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with hm0 | hm1
    · have hm_eq : m = 2 * (m / 2) := by omega
      have hsucc_eq : m + 1 = 2 * (m / 2) + 1 := by omega
      have hm_block : blockCount m = blockCount (m / 2) := by
        conv_lhs => rw [hm_eq, blockCount_two_mul]
      calc blockCount m = blockCount (m / 2) := hm_block
        _ ≤ blockCount (m / 2) + (if (m / 2) % 2 = 0 then 1 else 0) + 1 := by split_ifs <;> omega
        _ = blockCount (m + 1) + 1 := by rw [hsucc_eq, blockCount_two_mul_add_one]
    · have hm2_mod : (m / 2) % 2 = 0 ∨ (m / 2) % 2 = 1 := by omega
      rcases hm2_mod with h20 | h21
      · let q := m / 4
        have hm_eq : m = 2 * (2 * q) + 1 := by omega
        have hsucc_eq : m + 1 = 2 * (2 * q + 1) := by omega
        calc blockCount m = blockCount (2 * (2 * q) + 1) := by rw [hm_eq]
          _ = blockCount q + 1 := by
                rw [blockCount_two_mul_add_one, blockCount_two_mul]
                have hev : (2 * q) % 2 = 0 := by omega
                simp [hev]
          _ ≤ blockCount (2 * q + 1) + 1 := by
                rw [blockCount_two_mul_add_one]
                split_ifs <;> omega
          _ = blockCount (m + 1) + 1 := by rw [hsucc_eq, blockCount_two_mul]
      · have hm_eq : m = 2 * (m / 2) + 1 := by omega
        have hsucc_eq : m + 1 = 2 * (m / 2 + 1) := by omega
        have hm_block : blockCount m = blockCount (m / 2) := by
          conv_lhs => rw [hm_eq, blockCount_two_mul_add_one]
          simp [h21]
        have hih := ih (m / 2) (by omega)
        calc blockCount m = blockCount (m / 2) := hm_block
          _ ≤ blockCount (m / 2 + 1) + 1 := hih
          _ = blockCount (m + 1) + 1 := by rw [hsucc_eq, blockCount_two_mul]

/-- Adding $1$ to an odd integer does not increase its block count:
$bl(m + 1) \le bl(m)$ whenever $m \equiv 1 \pmod 2$. -/
lemma blockCount_succ_le_of_odd : ∀ m : ℕ, m % 2 = 1 → blockCount (m + 1) ≤ blockCount m
  | 0, h => by omega
  | m + 1, h => by
    let q := (m + 1) / 2
    have hm_eq : m + 1 = 2 * q + 1 := by omega
    have hsucc_eq : m + 1 + 1 = 2 * (q + 1) := by omega
    have hq_lt : q < m + 1 := by omega
    have hq_mod : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases hq_mod with hq0 | hq1
    · have hb1 : blockCount (m + 1) = blockCount q + 1 := by
        conv_lhs => rw [hm_eq, blockCount_two_mul_add_one]
        simp [hq0]
      have hb2 : blockCount (m + 1 + 1) = blockCount (q + 1) := by
        rw [hsucc_eq, blockCount_two_mul]
      have hle := blockCount_succ_le q
      omega
    · have hb1 : blockCount (m + 1) = blockCount q := by
        conv_lhs => rw [hm_eq, blockCount_two_mul_add_one]
        simp [hq1]
      have hb2 : blockCount (m + 1 + 1) = blockCount (q + 1) := by
        rw [hsucc_eq, blockCount_two_mul]
      have hle := blockCount_succ_le_of_odd q hq1
      omega

/-- Adding a single power of two $2^y$ changes the block count by at most $1$:
$bl(m + 2^y) \le bl(m) + 1$. -/
theorem blockCount_add_two_pow_le (m y : ℕ) : blockCount (m + 2 ^ y) ≤ blockCount m + 1 := by
  induction y generalizing m with
  | zero =>
    simpa using blockCount_succ_le m
  | succ y ih =>
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with hm0 | hm1
    · have hm_eq : m = 2 * (m / 2) := by omega
      have hsum_eq : m + 2 ^ (y + 1) = 2 * (m / 2 + 2 ^ y) := by
        rw [pow_succ']
        omega
      have hm_block : blockCount m = blockCount (m / 2) := by
        conv_lhs => rw [hm_eq, blockCount_two_mul]
      calc blockCount (m + 2 ^ (y + 1)) = blockCount (m / 2 + 2 ^ y) := by
              rw [hsum_eq, blockCount_two_mul]
        _ ≤ blockCount (m / 2) + 1 := ih (m / 2)
        _ = blockCount m + 1 := by rw [hm_block]
    · have hm_eq : m = 2 * (m / 2) + 1 := by omega
      have hsum_eq : m + 2 ^ (y + 1) = 2 * (m / 2 + 2 ^ y) + 1 := by
        rw [pow_succ']
        omega
      have hm2_mod : (m / 2) % 2 = 0 ∨ (m / 2) % 2 = 1 := by omega
      rcases hm2_mod with h20 | h21
      · have hm_block : blockCount m = blockCount (m / 2) + 1 := by
          conv_lhs => rw [hm_eq, blockCount_two_mul_add_one]
          simp [h20]
        calc blockCount (m + 2 ^ (y + 1))
              = blockCount (m / 2 + 2 ^ y) + if (m / 2 + 2 ^ y) % 2 = 0 then 1 else 0 := by
                  rw [hsum_eq, blockCount_two_mul_add_one]
            _ ≤ (blockCount (m / 2) + 1) + 1 := by
                  have := ih (m / 2)
                  split_ifs <;> omega
            _ = blockCount m + 1 := by rw [hm_block]
      · have hm_block : blockCount m = blockCount (m / 2) := by
          conv_lhs => rw [hm_eq, blockCount_two_mul_add_one]
          simp [h21]
        cases y with
        | zero =>
          have hev : (m / 2 + 1) % 2 = 0 := by omega
          calc blockCount (m + 2 ^ 1)
              = blockCount (m / 2 + 2 ^ 0) + 1 := by
                  rw [hsum_eq, blockCount_two_mul_add_one]
                  simp [hev]
            _ ≤ blockCount (m / 2) + 1 := by
                  have hle := blockCount_succ_le_of_odd (m / 2) h21
                  simp only [pow_zero]
                  omega
            _ = blockCount m + 1 := by rw [hm_block]
        | succ y' =>
          have h2pow_even : 2 ^ (y' + 1) % 2 = 0 := by
            rw [pow_succ']
            omega
          have hodd_sum : ¬ (m / 2 + 2 ^ (y' + 1)) % 2 = 0 := by omega
          calc blockCount (m + 2 ^ (y' + 2))
              = blockCount (m / 2 + 2 ^ (y' + 1)) := by
                  rw [hsum_eq, blockCount_two_mul_add_one]
                  simp [hodd_sum]
            _ ≤ blockCount (m / 2) + 1 := ih (m / 2)
            _ = blockCount m + 1 := by rw [hm_block]

/-- Subtracting a single power of two $2^y$ changes the block count by at most $1$:
$bl(d) \le bl(d + 2^y) + 1$. -/
theorem blockCount_le_add_two_pow (d y : ℕ) : blockCount d ≤ blockCount (d + 2 ^ y) + 1 := by
  induction y generalizing d with
  | zero =>
    simpa using blockCount_le_succ d
  | succ y ih =>
    have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hmod with hd0 | hd1
    · have hd_eq : d = 2 * (d / 2) := by omega
      have hsum_eq : d + 2 ^ (y + 1) = 2 * (d / 2 + 2 ^ y) := by
        rw [pow_succ']
        omega
      have hd_block : blockCount d = blockCount (d / 2) := by
        conv_lhs => rw [hd_eq, blockCount_two_mul]
      calc blockCount d = blockCount (d / 2) := hd_block
        _ ≤ blockCount (d / 2 + 2 ^ y) + 1 := ih (d / 2)
        _ = blockCount (d + 2 ^ (y + 1)) + 1 := by rw [hsum_eq, blockCount_two_mul]
    · have hd_eq : d = 2 * (d / 2) + 1 := by omega
      have hsum_eq : d + 2 ^ (y + 1) = 2 * (d / 2 + 2 ^ y) + 1 := by
        rw [pow_succ']
        omega
      have hd2_mod : (d / 2) % 2 = 0 ∨ (d / 2) % 2 = 1 := by omega
      rcases hd2_mod with h21 | h20
      · cases y with
        | zero =>
          let q := d / 4
          have hd_q : d = 2 * (2 * q) + 1 := by omega
          have hsum_q : d + 2 ^ 1 = 2 * (2 * q + 1) + 1 := by omega
          have hd_block : blockCount d = blockCount q + 1 := by
            conv_lhs => rw [hd_q, blockCount_two_mul_add_one, blockCount_two_mul]
            have hev : (2 * q) % 2 = 0 := by omega
            simp [hev]
          have hsum_block : blockCount (d + 2 ^ 1) = blockCount (2 * q + 1) := by
            conv_lhs => rw [hsum_q, blockCount_two_mul_add_one]
            simp
          calc blockCount d = blockCount q + 1 := hd_block
            _ ≤ blockCount (2 * q + 1) + 1 := by
                rw [blockCount_two_mul_add_one]
                split_ifs <;> omega
            _ = blockCount (d + 2 ^ 1) + 1 := by rw [hsum_block]
        | succ y' =>
          have h2pow_even : 2 ^ (y' + 1) % 2 = 0 := by
            rw [pow_succ']
            omega
          have hev_sum : (d / 2 + 2 ^ (y' + 1)) % 2 = 0 := by omega
          have hd_block : blockCount d = blockCount (d / 2) + 1 := by
            conv_lhs => rw [hd_eq, blockCount_two_mul_add_one]
            simp [h21]
          calc blockCount d = blockCount (d / 2) + 1 := hd_block
            _ ≤ (blockCount (d / 2 + 2 ^ (y' + 1)) + 1) + 1 := by
                have := ih (d / 2)
                omega
            _ = blockCount (d + 2 ^ (y' + 2)) + 1 := by
                rw [hsum_eq, blockCount_two_mul_add_one]
                simp [hev_sum]
      · have hd_block : blockCount d = blockCount (d / 2) := by
          conv_lhs => rw [hd_eq, blockCount_two_mul_add_one]
          simp [h20]
        calc blockCount d = blockCount (d / 2) := hd_block
          _ ≤ blockCount (d / 2 + 2 ^ y) + 1 := ih (d / 2)
          _ ≤ blockCount (d + 2 ^ (y + 1)) + 1 := by
              rw [hsum_eq, blockCount_two_mul_add_one]
              split_ifs <;> omega

/-- Bitwise complement on $y$ bits with parity refinement:
$bl(2^y - 1 - m) \le bl(m) + [m \text{ even}]$ for every $m < 2^y$. -/
lemma blockCount_two_pow_sub_one_sub_le_aux : ∀ (y m : ℕ), m < 2 ^ y →
    blockCount (2 ^ y - 1 - m) ≤ blockCount m + if m % 2 = 0 then 1 else 0
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp
  | y + 1, m, hm => by
    have hpow : 2 ^ (y + 1) = 2 * 2 ^ y := by rw [pow_succ']
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with hm0 | hm1
    · have hm_eq : m = 2 * (m / 2) := by omega
      have hcomp_eq : 2 ^ (y + 1) - 1 - m = 2 * (2 ^ y - 1 - m / 2) + 1 := by omega
      have hih := blockCount_two_pow_sub_one_sub_le_aux y (m / 2) (by omega)
      have hm_block : blockCount m = blockCount (m / 2) := by
        conv_lhs => rw [hm_eq, blockCount_two_mul]
      rcases y with _ | y'
      · have hm_zero : m = 0 := by omega
        subst hm_zero
        simp
      · have hpow' : 2 ^ (y' + 1) = 2 * 2 ^ y' := by rw [pow_succ']
        have hm_lt : m < 2 * (2 * 2 ^ y') := by
          rw [pow_succ', pow_succ'] at hm
          exact hm
        have hm2_mod : (m / 2) % 2 = 0 ∨ (m / 2) % 2 = 1 := by omega
        rcases hm2_mod with h20 | h21
        · have h2y_odd : (2 ^ (y' + 1) - 1 - m / 2) % 2 = 1 := by omega
          calc blockCount (2 ^ (y' + 2) - 1 - m)
                = blockCount (2 * (2 ^ (y' + 1) - 1 - m / 2) + 1) := by rw [hcomp_eq]
              _ = blockCount (2 ^ (y' + 1) - 1 - m / 2) := by
                    rw [blockCount_two_mul_add_one]
                    simp [h2y_odd]
              _ ≤ blockCount (m / 2) + 1 := by
                    simp only [h20, ↓reduceIte] at hih
                    exact hih
              _ = blockCount m + if m % 2 = 0 then 1 else 0 := by
                    rw [hm_block]
                    simp [hm0]
        · have h2y_even : (2 ^ (y' + 1) - 1 - m / 2) % 2 = 0 := by omega
          calc blockCount (2 ^ (y' + 2) - 1 - m)
                = blockCount (2 * (2 ^ (y' + 1) - 1 - m / 2) + 1) := by rw [hcomp_eq]
              _ = blockCount (2 ^ (y' + 1) - 1 - m / 2) + 1 := by
                    rw [blockCount_two_mul_add_one]
                    simp [h2y_even]
              _ ≤ blockCount (m / 2) + 1 := by
                    simp only [h21, Nat.one_ne_zero, ↓reduceIte, add_zero] at hih
                    omega
              _ = blockCount m + if m % 2 = 0 then 1 else 0 := by
                    rw [hm_block]
                    simp [hm0]
    · have hm_eq : m = 2 * (m / 2) + 1 := by omega
      have hcomp_eq : 2 ^ (y + 1) - 1 - m = 2 * (2 ^ y - 1 - m / 2) := by omega
      have hih := blockCount_two_pow_sub_one_sub_le_aux y (m / 2) (by omega)
      have hm_block : blockCount m =
          blockCount (m / 2) + if (m / 2) % 2 = 0 then 1 else 0 := by
        conv_lhs => rw [hm_eq, blockCount_two_mul_add_one]
      calc blockCount (2 ^ (y + 1) - 1 - m)
            = blockCount (2 ^ y - 1 - m / 2) := by rw [hcomp_eq, blockCount_two_mul]
          _ ≤ blockCount (m / 2) + if (m / 2) % 2 = 0 then 1 else 0 := hih
          _ = blockCount m + if m % 2 = 0 then 1 else 0 := by
                rw [hm_block]
                simp [hm1]

/-- Bitwise complement on $y$ bits: $bl(2^y - 1 - m) \le bl(m) + 1$ for every $m < 2^y$. -/
lemma blockCount_two_pow_sub_one_sub_le (y m : ℕ) (hm : m < 2 ^ y) :
    blockCount (2 ^ y - 1 - m) ≤ blockCount m + 1 := by
  have h := blockCount_two_pow_sub_one_sub_le_aux y m hm
  split_ifs at h <;> omega

/-- Subtracting $1 \le d < 2^y$ from $2^y$ satisfies $bl(2^y - d) \le bl(d) + 1$. -/
lemma blockCount_two_pow_sub_le : ∀ (y d : ℕ), 1 ≤ d → d < 2 ^ y →
    blockCount (2 ^ y - d) ≤ blockCount d + 1
  | 0, d, hd1, hdy => by omega
  | y + 1, d, hd1, hdy => by
    have hpow : 2 ^ (y + 1) = 2 * 2 ^ y := by rw [pow_succ']
    have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hmod with hd0 | hd1'
    · have hd_eq : d = 2 * (d / 2) := by omega
      have hd_block : blockCount d = blockCount (d / 2) := by
        conv_lhs => rw [hd_eq, blockCount_two_mul]
      have hsub_eq : 2 ^ (y + 1) - d = 2 * (2 ^ y - d / 2) := by omega
      calc blockCount (2 ^ (y + 1) - d)
            = blockCount (2 ^ y - d / 2) := by rw [hsub_eq, blockCount_two_mul]
          _ ≤ blockCount (d / 2) + 1 := blockCount_two_pow_sub_le y (d / 2) (by omega) (by omega)
          _ = blockCount d + 1 := by rw [hd_block]
    · have hd_eq : d = 2 * (d / 2) + 1 := by omega
      have hd_prev : d - 1 = 2 * (d / 2) := by omega
      have hsub_eq : 2 ^ (y + 1) - d = 2 ^ (y + 1) - 1 - (d - 1) := by omega
      have hcomp := blockCount_two_pow_sub_one_sub_le (y + 1) (d - 1) (by omega)
      calc blockCount (2 ^ (y + 1) - d)
            = blockCount (2 ^ (y + 1) - 1 - (d - 1)) := by rw [hsub_eq]
          _ ≤ blockCount (d - 1) + 1 := hcomp
          _ = blockCount (d / 2) + 1 := by rw [hd_prev, blockCount_two_mul]
          _ ≤ blockCount (2 * (d / 2) + 1) + 1 := by
                rw [blockCount_two_mul_add_one]
                split_ifs <;> omega
          _ = blockCount d + 1 := by rw [← hd_eq]

/-- Sum of powers of two `∑_{y ∈ ys} 2^y`. -/
def sumPow2 : List ℕ → ℕ
  | [] => 0
  | y :: ys => 2 ^ y + sumPow2 ys

@[simp]
lemma sumPow2_nil : sumPow2 [] = 0 := rfl

@[simp]
lemma sumPow2_cons (y : ℕ) (ys : List ℕ) : sumPow2 (y :: ys) = 2 ^ y + sumPow2 ys := rfl

/-- Evaluates a signed list of powers of two `∑_{(s, y)} (if s then +2^y else -2^y)`. -/
def evalSignedPow2 : List (Bool × ℕ) → ℤ
  | [] => 0
  | (true, y) :: ts => (2 : ℤ) ^ y + evalSignedPow2 ts
  | (false, y) :: ts => -(2 : ℤ) ^ y + evalSignedPow2 ts

@[simp]
lemma evalSignedPow2_nil : evalSignedPow2 [] = 0 := rfl

@[simp]
lemma evalSignedPow2_cons_true (y : ℕ) (ts : List (Bool × ℕ)) :
    evalSignedPow2 ((true, y) :: ts) = (2 : ℤ) ^ y + evalSignedPow2 ts := rfl

@[simp]
lemma evalSignedPow2_cons_false (y : ℕ) (ts : List (Bool × ℕ)) :
    evalSignedPow2 ((false, y) :: ts) = -(2 : ℤ) ^ y + evalSignedPow2 ts := rfl

/-- **Observation 3.4**: If a positive integer $k \ge 1$ is written
as the signed sum of $t$ powers of two, then $bl(k) \le t$. -/
theorem blockCount_le_of_signed_pow_two_sum (ts : List (Bool × ℕ))
    (hpos : 1 ≤ evalSignedPow2 ts) :
    blockCount (evalSignedPow2 ts).toNat ≤ ts.length := by
  have hflip_eval_gen : ∀ l : List (Bool × ℕ),
      evalSignedPow2 (l.map fun q ↦ (!q.1, q.2)) = -evalSignedPow2 l := by
    intro l
    induction l with
    | nil => simp [evalSignedPow2]
    | cons q qs ihq =>
      rcases q with ⟨sq, yq⟩
      cases sq <;> simp [evalSignedPow2, ihq] <;> omega
  suffices h : ∀ (n : ℕ) (ts : List (Bool × ℕ)), ts.length = n → 1 ≤ evalSignedPow2 ts →
      blockCount (evalSignedPow2 ts).toNat ≤ n from h ts.length ts rfl hpos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ts hlen hpos
    rcases ts with _ | ⟨⟨s, y⟩, ts⟩
    · simp [evalSignedPow2] at hpos
    · have h2y_cast : ((2 : ℤ) ^ y).toNat = 2 ^ y := by norm_cast
      have h2y_pos : (0 : ℤ) < (2 : ℤ) ^ y := pow_pos (by omega) y
      rcases ts with _ | ⟨p', ts'⟩
      · cases s with
        | true =>
          simp only [evalSignedPow2, add_zero] at hlen ⊢
          rw [h2y_cast, blockCount_two_pow, ← hlen]
          simp
        | false =>
          simp only [evalSignedPow2, add_zero] at hpos
          omega
      · have hrest_lt : (p' :: ts').length < n := by
          simp only [List.length_cons] at hlen ⊢
          omega
        have hrest_pos_or_neg : 1 ≤ evalSignedPow2 (p' :: ts') ∨ evalSignedPow2 (p' :: ts') ≤ 0 :=
          by omega
        rcases hrest_pos_or_neg with hrest_pos | hrest_nonpos
        · have hih := ih (p' :: ts').length hrest_lt (p' :: ts') rfl hrest_pos
          cases s with
          | true =>
            have hnat : ((2 : ℤ) ^ y + evalSignedPow2 (p' :: ts')).toNat =
                (evalSignedPow2 (p' :: ts')).toNat + 2 ^ y := by omega
            simp only [evalSignedPow2] at hih ⊢
            rw [hnat, ← hlen]
            simp only [List.length_cons] at hih ⊢
            exact le_trans (blockCount_add_two_pow_le _ y) (Nat.add_le_add_right hih 1)
          | false =>
            have hnat : (-(2 : ℤ) ^ y + evalSignedPow2 (p' :: ts')).toNat + 2 ^ y =
                (evalSignedPow2 (p' :: ts')).toNat := by
              simp only [evalSignedPow2] at hpos
              omega
            simp only [evalSignedPow2] at hih ⊢
            have hsub_le :=
              blockCount_le_add_two_pow (-(2 : ℤ) ^ y + evalSignedPow2 (p' :: ts')).toNat y
            rw [hnat] at hsub_le
            simp only [List.length_cons] at hlen hih
            omega
        · have hs_true : s = true := by
            cases s with
            | true => rfl
            | false =>
              simp only [evalSignedPow2] at hpos
              omega
          subst hs_true
          let flipped := (p' :: ts').map fun q ↦ (!q.1, q.2)
          have hflip_eval : evalSignedPow2 flipped = -evalSignedPow2 (p' :: ts') :=
            hflip_eval_gen (p' :: ts')
          have hrem_zero_or_pos : evalSignedPow2 (p' :: ts') = 0 ∨ 1 ≤ evalSignedPow2 flipped := by
            omega
          rcases hrem_zero_or_pos with hrem0 | hflip_pos
          · simp only [evalSignedPow2, hrem0, add_zero, ← hlen, List.length_cons]
            rw [h2y_cast, blockCount_two_pow]
            omega
          · have hflip_lt : flipped.length < n := by
              simp only [flipped, List.length_map]
              exact hrest_lt
            have hih_flip := ih flipped.length hflip_lt flipped rfl hflip_pos
            let d := (evalSignedPow2 flipped).toNat
            have hd1 : 1 ≤ d := by omega
            have hdy : d < 2 ^ y := by
              simp only [evalSignedPow2] at hpos
              omega
            have hnat : ((2 : ℤ) ^ y + evalSignedPow2 (p' :: ts')).toNat = 2 ^ y - d := by omega
            simp only [evalSignedPow2]
            rw [hnat, ← hlen]
            simp only [flipped, List.length_cons, List.length_map] at hih_flip ⊢
            exact le_trans (blockCount_two_pow_sub_le y d hd1 hdy)
              (Nat.add_le_add_right hih_flip 1)

/-- Every natural number $m$ satisfies $bl(m) \le m$. -/
lemma blockCount_le_self : ∀ m : ℕ, blockCount m ≤ m
  | 0 => by simp
  | m + 1 => le_trans (blockCount_succ_le m) (Nat.add_le_add_right (blockCount_le_self m) 1)

/-- Subtracting a single power of two $2^b$ from a sum of $P$ powers of two gives at most $P$
blocks whenever the difference is positive: $bl(\sum_{i=1}^P 2^{a_i} - 2^b) \le P$. -/
lemma blockCount_sumPow2_sub_two_pow_le : ∀ (b : ℕ) (pos : List ℕ),
    2 ^ b < sumPow2 pos → blockCount (sumPow2 pos - 2 ^ b) ≤ pos.length
  | 0, pos, hgt => by
    induction pos with
    | nil => simp at hgt
    | cons a pos' ih =>
      rcases pos' with _ | ⟨a', pos''⟩
      · simp only [sumPow2_cons, sumPow2_nil, add_zero, pow_zero] at hgt ⊢
        have ha1 : 1 ≤ a := by
          by_contra ha0
          have : a = 0 := by omega
          subst this
          simp at hgt
        rw [blockCount_two_pow_sub_one ha1]
        simp
      · have ha_pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        by_cases htail : 1 < sumPow2 (a' :: pos'')
        · have hsub_eq : sumPow2 (a :: a' :: pos'') - 2 ^ 0 =
              (sumPow2 (a' :: pos'') - 2 ^ 0) + 2 ^ a := by
            simp only [sumPow2_cons, pow_zero] at htail ⊢
            omega
          rw [hsub_eq]
          exact le_trans (blockCount_add_two_pow_le _ a)
            (Nat.add_le_add_right (ih htail) 1)
        · have htail_ge1 : 1 ≤ sumPow2 (a' :: pos'') := by
            simp only [sumPow2_cons]
            have : 1 ≤ 2 ^ a' := Nat.one_le_two_pow
            omega
          have htail1 : sumPow2 (a' :: pos'') = 1 := by omega
          have hsub_eq : sumPow2 (a :: a' :: pos'') - 2 ^ 0 = 2 ^ a := by
            simp only [sumPow2_cons, pow_zero] at htail1 ⊢
            omega
          rw [hsub_eq, blockCount_two_pow]
          simp
  | b + 1, pos, hgt => by
    have hlen_split : ∀ l : List ℕ,
        (l.filter fun x ↦ x == 0).length +
          ((l.filter fun x ↦ !(x == 0)).map fun x ↦ x - 1).length = l.length := by
      intro l
      rw [List.length_map]
      induction l with
      | nil => simp
      | cons a ps ih =>
        cases a with
        | zero =>
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, Bool.not_true,
            Bool.false_eq_true, List.length_cons] at ih ⊢
          omega
        | succ a =>
          have hne0 : (a + 1 == 0) = false := by simp
          simp only [List.filter_cons, hne0, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            List.length_cons] at ih ⊢
          omega
    have hsum_split : ∀ l : List ℕ,
        sumPow2 l = (l.filter fun x ↦ x == 0).length +
          2 * sumPow2 ((l.filter fun x ↦ !(x == 0)).map fun x ↦ x - 1) := by
      intro l
      induction l with
      | nil => simp
      | cons a ps ih =>
        cases a with
        | zero =>
          simp only [sumPow2_cons, pow_zero, List.filter_cons, beq_self_eq_true, ↓reduceIte,
            Bool.not_true, Bool.false_eq_true, List.length_cons] at ih ⊢
          omega
        | succ a =>
          have hne0 : (a + 1 == 0) = false := by simp
          simp only [sumPow2_cons, List.filter_cons, hne0, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false, List.map_cons, Nat.add_sub_cancel] at ih ⊢
          rw [pow_succ']
          omega
    let zeros := pos.filter (fun x ↦ x == 0)
    let pos_pos := pos.filter (fun x ↦ !(x == 0))
    let pos' := pos_pos.map (fun x ↦ x - 1)
    have hlen_pos : zeros.length + pos'.length = pos.length := hlen_split pos
    have hsum_pos : sumPow2 pos = zeros.length + 2 * sumPow2 pos' := hsum_split pos
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
    by_cases hgt' : 2 ^ b < sumPow2 pos'
    · have hsub_eq : sumPow2 pos - 2 ^ (b + 1) = 2 * (sumPow2 pos' - 2 ^ b) + zeros.length := by
        omega
      have hih := blockCount_sumPow2_sub_two_pow_le b pos' hgt'
      have hadd_zeros : ∀ k m : ℕ, blockCount (m + k) ≤ blockCount m + k := by
        intro k
        induction k with
        | zero => intro m; simp
        | succ k ihk =>
          intro m
          rw [← Nat.add_assoc]
          exact le_trans (blockCount_succ_le _) (Nat.add_le_add_right (ihk m) 1)
      rw [hsub_eq]
      calc blockCount (2 * (sumPow2 pos' - 2 ^ b) + zeros.length)
            ≤ blockCount (2 * (sumPow2 pos' - 2 ^ b)) + zeros.length := hadd_zeros _ _
          _ = blockCount (sumPow2 pos' - 2 ^ b) + zeros.length := by rw [blockCount_two_mul]
          _ ≤ pos'.length + zeros.length := Nat.add_le_add_right hih _
          _ = pos.length := by omega
    · have hsub_le_z : sumPow2 pos - 2 ^ (b + 1) ≤ zeros.length := by omega
      exact le_trans (blockCount_le_self _) (le_trans hsub_le_z (by omega))

/-- Paired positive/negative power-of-two block bound from Section 3:
$bl(\sum_{i=1}^P 2^{a_i} - \sum_{j=1}^N 2^{b_j}) \le P + N - 1$ whenever $P, N \ge 1$ and the
difference is positive. -/
theorem blockCount_le_sumPow2_sub (pos neg : List ℕ) (hneg : 1 ≤ neg.length)
    (hdiff : sumPow2 neg < sumPow2 pos) :
    blockCount (sumPow2 pos - sumPow2 neg) ≤ pos.length + neg.length - 1 := by
  rcases neg with _ | ⟨b, neg'⟩
  · simp at hneg
  · have hb_lt : 2 ^ b < sumPow2 pos := by
      simp only [sumPow2_cons] at hdiff
      omega
    have hbase := blockCount_sumPow2_sub_two_pow_le b pos hb_lt
    suffices hsub_list : ∀ (ys : List ℕ) (M : ℕ), sumPow2 ys < M →
        blockCount (M - sumPow2 ys) ≤ blockCount M + ys.length by
      have h1 := hsub_list neg' (sumPow2 pos - 2 ^ b) (by simp only [sumPow2_cons] at hdiff; omega)
      have heq : sumPow2 pos - sumPow2 (b :: neg') = (sumPow2 pos - 2 ^ b) - sumPow2 neg' := by
        simp only [sumPow2_cons]
        omega
      rw [heq]
      simp only [List.length_cons]
      omega
    intro ys
    induction ys with
    | nil =>
      intro M _
      simp
    | cons c ys ih =>
      intro M hM
      simp only [sumPow2_cons] at hM ⊢
      have hc_pos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      have hM' : sumPow2 ys < M := by omega
      have hsub_eq : M - (2 ^ c + sumPow2 ys) + 2 ^ c = M - sumPow2 ys := by omega
      have hstep := blockCount_le_add_two_pow (M - (2 ^ c + sumPow2 ys)) c
      rw [hsub_eq] at hstep
      have hih := ih M hM'
      simp only [List.length_cons]
      omega

end BlockLowerBounds

end Papers.arxiv_2506_07268
