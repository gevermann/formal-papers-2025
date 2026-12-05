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

public import Papers.arxiv_2506_07268.BaseCaseIdeal

/-!
# Base Case Upper Bound

This module completes the proof of **Theorem 4.5** from
Sections 4.3 and 4.4 of Chandran, Gajjala, and Meel (`arXiv:2506.07268`), establishing the
base-case upper bound
$$\alpha(2^{3q^2} + \beta) \le (q + 1) \lceil \log_2 q \rceil + 4q + 6 \qquad (\beta < 2^{q^2})$$
from the ideal cardinality identity in `Papers.arxiv_2506_07268.BaseCaseIdeal`.

## Main declarations

- `Papers.arxiv_2506_07268.baseT1`, `Papers.arxiv_2506_07268.baseT2`: Auxiliary integers
  $t_1$ and $t_2$ decomposing $2^{3q^2} + \beta = t_1 + t_2$.
- `Papers.arxiv_2506_07268.alpha_system2_le`: **Observation 4.20**.
- `Papers.arxiv_2506_07268.baseT1_add_baseT2`: **Observation 4.21**.
- `Papers.arxiv_2506_07268.alpha_baseT1_le`: **Observation 4.22**.
- `Papers.arxiv_2506_07268.alpha_signed_grid_sum_le`: **Lemma 4.24**.
- `Papers.arxiv_2506_07268.exists_coeff_baseT2_eq`: **Observation 4.23**.
- `Papers.arxiv_2506_07268.alpha_baseT2_add_one_le`: **Corollary 4.25**.
- `Papers.arxiv_2506_07268.alpha_two_pow_three_sq_add_le`,
  `Papers.arxiv_2506_07268.alpha_two_pow_three_sq_add_le_ceil_logb`: **Theorem 4.5**.

## Source correspondence

- Section 4.4:
  `alpha_system2_le`, `baseT1`, `baseT2`, `baseT1_add_baseT2`, `alpha_baseT1_le`,
  `exists_coeff_baseT2_eq`, `alpha_signed_grid_sum_le`, `alpha_baseT2_add_one_le`.
- Section 4.3: `alpha_two_pow_three_sq_add_le`,
  `alpha_two_pow_three_sq_add_le_ceil_logb`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07268

section BaseCaseBound

/-! ### Auxiliary Values $t_1, t_2$ and Elimination of $\sum 2^{|S_i|} + \sum 2^{|T_j|}$ -/

/-- Auxiliary quantity $t_1$. -/
def baseT1 (q β : ℕ) : ℕ :=
  (2 ^ (3 * q ^ 2 - 1) + 2 ^ (q ^ 2) - 1 -
    ∑ p : Fin q × Fin q, 2 ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)) +
    (q - 1) * (∑ j : Fin q, 2 ^ (j.1 * q)) - (q - 1) * 2 ^ (q ^ 2)

/-- Auxiliary quantity $t_2$. -/
def baseT2 (q β : ℕ) : ℕ :=
  (2 ^ (3 * q ^ 2 - 1) +
    (∑ p : Fin q × Fin q, if β.testBit (p.2.1 * q + p.1.1) then 2 ^ (p.2.1 * q) else 0) +
    (q - 1) * 2 ^ (q ^ 2)) - (q - 1) * (∑ j : Fin q, 2 ^ (j.1 * q))

lemma sum_basePrefix_two_pow_lt {q : ℕ} (hq : 1 ≤ q) :
    (∑ j : Fin q, 2 ^ (j.1 * q)) < 2 ^ (q ^ 2) := by
  calc ∑ j : Fin q, 2 ^ (j.1 * q)
      ≤ ∑ j : Fin q, 2 ^ ((q - 1) * q) := by
        refine Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_right (by omega) ?_
        exact Nat.mul_le_mul_right q (by omega)
    _ = q * 2 ^ ((q - 1) * q) := by simp
    _ < 2 ^ q * 2 ^ ((q - 1) * q) := by
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (Nat.two_pow_pos _)
    _ = 2 ^ (q + (q - 1) * q) := (pow_add 2 q ((q - 1) * q)).symm
    _ = 2 ^ (q ^ 2) := by
        congr 1
        have hq1 : q = (q - 1) + 1 := by omega
        calc q + (q - 1) * q = ((q - 1) + 1) * q := by ring
          _ = q * q := by rw [← hq1]
          _ = q ^ 2 := (sq q).symm

lemma sum_F_two_pow_lt {q : ℕ} (hq : 1 ≤ q) (β : ℕ) :
    (∑ p : Fin q × Fin q, 2 ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)) <
      2 ^ (2 * q ^ 2) := by
  have hexp_le : ∀ p : Fin q × Fin q, p.2.1 * q + (baseBlockSet q β p.1 p.2).card ≤ q ^ 2 - 1 := by
    intro p
    rw [card_baseBlockSet]
    have hp1 : p.1.1 ≤ q - 1 := by omega
    have hp2 : p.2.1 ≤ q - 1 := by omega
    have hmul : p.2.1 * q ≤ (q - 1) * q := Nat.mul_le_mul_right q hp2
    have hq_sub_mul : (q - 1) * q + (q - 1) = q ^ 2 - 1 := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring
    split_ifs <;> omega
  calc ∑ p : Fin q × Fin q, 2 ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)
      ≤ ∑ _p : Fin q × Fin q, 2 ^ (q ^ 2 - 1) :=
        Finset.sum_le_sum fun p _ ↦ Nat.pow_le_pow_right (by omega) (hexp_le p)
    _ = q ^ 2 * 2 ^ (q ^ 2 - 1) := by simp [sq]
    _ < 2 ^ (q ^ 2) * 2 ^ (q ^ 2 - 1) :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ ≤ 2 ^ (q ^ 2) * 2 ^ (q ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = 2 ^ (2 * q ^ 2) := by
        rw [← pow_add]
        congr 1
        omega

lemma sum_baseS_add_sum_baseT_lt {q : ℕ} (hq : 1 ≤ q) (β : ℕ) :
    (∑ i : Fin q, 2 ^ (baseS q β i).card) + (∑ j : Fin q, 2 ^ (baseT q β j).card) <
      2 ^ (3 * q ^ 2 - 1) := by
  rcases eq_or_ne q 1 with rfl | hq1
  · have hS0 : (baseS 1 β 0).card = 1 := by
      rw [card_baseS]
      simp [card_baseBlockSet]
    have hT0 : (baseT 1 β 0).card = 0 := by
      rw [card_baseT]
      simp [card_baseBlockSet]
    simp [hS0, hT0]
  have hq2 : 2 ≤ q := by omega
  have hS_le : ∀ i : Fin q, (baseS q β i).card ≤ 2 * q ^ 2 := by
    intro i
    rw [card_baseS]
    have hsum : ∑ j : Fin q, (baseBlockSet q β i j).card ≤ q ^ 2 := by
      calc ∑ j : Fin q, (baseBlockSet q β i j).card
          ≤ ∑ _j : Fin q, q := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [card_baseBlockSet]
            split_ifs <;> omega
        _ = q ^ 2 := by simp [sq]
    omega
  have hT_le : ∀ j : Fin q, (baseT q β j).card ≤ 2 * q ^ 2 := by
    intro j
    rw [card_baseT]
    have hsum : ∑ i : Fin q, (baseBlockSet q β i j).card ≤ q ^ 2 := by
      calc ∑ i : Fin q, (baseBlockSet q β i j).card
          ≤ ∑ _i : Fin q, q := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [card_baseBlockSet]
            split_ifs <;> omega
        _ = q ^ 2 := by simp [sq]
    have hjq : j.1 * q ≤ q ^ 2 := by
      calc j.1 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
        _ = q ^ 2 := (sq q).symm
    omega
  have h2q_lt : 2 * q < 2 ^ (q ^ 2 - 1) := by
    have hq_lt : q < 2 ^ q := Nat.lt_two_pow_self
    have h1 : 2 * q < 2 ^ (q + 1) := by
      rw [pow_succ']
      omega
    have hq2_ge : 4 ≤ q ^ 2 := by nlinarith
    have hq2_sub : (q ^ 2 - 1) + 1 = q ^ 2 := Nat.sub_add_cancel (by omega)
    have h2 : q + 1 ≤ q ^ 2 - 1 := by nlinarith
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  calc (∑ i : Fin q, 2 ^ (baseS q β i).card) + (∑ j : Fin q, 2 ^ (baseT q β j).card)
      ≤ (∑ _i : Fin q, 2 ^ (2 * q ^ 2)) + (∑ _j : Fin q, 2 ^ (2 * q ^ 2)) := by
        refine add_le_add (Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right (by omega) (hS_le i))
          (Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_right (by omega) (hT_le j))
    _ = (2 * q) * 2 ^ (2 * q ^ 2) := by simp; ring
    _ < 2 ^ (q ^ 2 - 1) * 2 ^ (2 * q ^ 2) :=
        Nat.mul_lt_mul_of_pos_right h2q_lt (Nat.two_pow_pos _)
    _ = 2 ^ (3 * q ^ 2 - 1) := by
        rw [← pow_add]
        congr 1
        have hq2 : 1 ≤ q ^ 2 := by nlinarith
        omega

/-- **Observation 4.20**: For $q \ge 1$,
$\alpha(2^{3q^2 - 1} - \sum_{i=0}^{q-1} 2^{|S_i|} - \sum_{j=0}^{q-1} 2^{|T_j|} + 2^{q^2})
\le 2q + 3$. -/
lemma alpha_system2_le {q : ℕ} (hq : 1 ≤ q) (β : ℕ) :
    alpha (2 ^ (3 * q ^ 2 - 1) + 2 ^ (q ^ 2) -
      (∑ i : Fin q, 2 ^ (baseS q β i).card) -
      (∑ j : Fin q, 2 ^ (baseT q β j).card)) ≤ 2 * q + 3 := by
  have hsumPow2_append : ∀ l₁ l₂ : List ℕ, sumPow2 (l₁ ++ l₂) = sumPow2 l₁ + sumPow2 l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  let pos : List ℕ := [3 * q ^ 2 - 1, q ^ 2]
  let neg : List ℕ :=
    (List.finRange q).map (fun i ↦ (baseS q β i).card) ++
    (List.finRange q).map (fun j ↦ (baseT q β j).card)
  have hpos_val : sumPow2 pos = 2 ^ (3 * q ^ 2 - 1) + 2 ^ (q ^ 2) := by
    simp [pos]
  have hneg_val : sumPow2 neg =
      (∑ i : Fin q, 2 ^ (baseS q β i).card) + (∑ j : Fin q, 2 ^ (baseT q β j).card) := by
    have hmap : ∀ (f : Fin q → ℕ) (l : List (Fin q)),
        sumPow2 (l.map f) = (l.map fun i ↦ 2 ^ (f i)).sum := by
      intro f l
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih]
    simp [neg, hsumPow2_append, hmap, ← Fin.sum_univ_def]
  have hlt := sum_baseS_add_sum_baseT_lt hq β
  have hdiff_pos : 1 ≤ sumPow2 pos - sumPow2 neg := by
    have : 1 ≤ 2 ^ (q ^ 2) := Nat.one_le_two_pow
    omega
  have hlen_pos : pos.length = 2 := by simp [pos]
  have hlen_neg : neg.length = 2 * q := by simp [neg]; omega
  have hneg_pos : 1 ≤ neg.length := by omega
  have hbc := blockCount_le_sumPow2_sub pos neg hneg_pos (by omega)
  have hval_eq : sumPow2 pos - sumPow2 neg =
      2 ^ (3 * q ^ 2 - 1) + 2 ^ (q ^ 2) -
        (∑ i : Fin q, 2 ^ (baseS q β i).card) - (∑ j : Fin q, 2 ^ (baseT q β j).card) := by
    omega
  rw [← hval_eq]
  refine le_trans (alpha_le_blockCount_add_one _) ?_
  omega

private lemma two_mul_two_pow_two_sq_le_three_sq_sub_one {q : ℕ} (hq : 2 ≤ q) :
    2 * 2 ^ (2 * q ^ 2) ≤ 2 ^ (3 * q ^ 2 - 1) := by
  have hq2_ge : 4 ≤ q ^ 2 := by nlinarith
  have hexp : 2 * q ^ 2 + 1 ≤ 3 * q ^ 2 - 1 := by omega
  calc 2 * 2 ^ (2 * q ^ 2) = 2 ^ (2 * q ^ 2 + 1) := (pow_succ' 2 _).symm
    _ ≤ 2 ^ (3 * q ^ 2 - 1) := Nat.pow_le_pow_right (by omega) hexp

private lemma q_sub_one_mul_two_pow_sq_le {q : ℕ} (hq : 2 ≤ q) :
    (q - 1) * 2 ^ (q ^ 2) ≤ 2 ^ (2 * q ^ 2) := by
  have hq2_ge : 4 ≤ q ^ 2 := by nlinarith
  have hq_sub_lt : q - 1 < q ^ 2 := by
    have : q ≤ q ^ 2 := by nlinarith
    omega
  calc (q - 1) * 2 ^ (q ^ 2) ≤ 2 ^ (q ^ 2) * 2 ^ (q ^ 2) :=
        Nat.mul_le_mul_right _ (le_of_lt (lt_trans hq_sub_lt Nat.lt_two_pow_self))
    _ = 2 ^ (2 * q ^ 2) := by rw [← pow_add]; congr 1; omega

private lemma baseT1_sub_le {q : ℕ} (hq : 1 ≤ q) (β : ℕ) :
    (q - 1) * 2 ^ (q ^ 2) ≤
      2 ^ (3 * q ^ 2 - 1) + 2 ^ (q ^ 2) - 1 -
        (∑ p : Fin q × Fin q, 2 ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)) +
        (q - 1) * ∑ j : Fin q, 2 ^ (j.1 * q) := by
  rcases eq_or_ne q 1 with rfl | hq1
  · simp
  have hq2 : 2 ≤ q := by omega
  have h1_pow : 1 ≤ 2 ^ (q ^ 2) := Nat.one_le_two_pow
  have h2x := two_mul_two_pow_two_sq_le_three_sq_sub_one hq2
  have hmul := q_sub_one_mul_two_pow_sq_le hq2
  have hF_lt := sum_F_two_pow_lt hq β
  have h0 : 0 ≤ (q - 1) * ∑ j : Fin q, 2 ^ (j.1 * q) := Nat.zero_le _
  omega

/-- **Observation 4.21**: For $q \ge 1$ and $\beta < 2^{q^2}$,
$t_1 + t_2 = 2^{3q^2} + \beta$. -/
lemma baseT1_add_baseT2 {q β : ℕ} (hq : 1 ≤ q) (hβ : β < 2 ^ (q ^ 2)) :
    baseT1 q β + baseT2 q β = 2 ^ (3 * q ^ 2) + β := by
  rcases eq_or_ne q 1 with rfl | hq1
  · have hβ2 : β < 2 := by simpa using hβ
    rcases eq_or_ne β 0 with rfl | hβ0
    · simp [baseT1, baseT2, card_baseBlockSet]
    · have hβ1 : β = 1 := by omega
      subst hβ1
      simp [baseT1, baseT2, card_baseBlockSet]
  have hq2 : 2 ≤ q := by omega
  have hq2_ge : 4 ≤ q ^ 2 := by nlinarith
  have h1_pow : 1 ≤ 2 ^ (q ^ 2) := Nat.one_le_two_pow
  have h1_pow3 : 1 ≤ 2 ^ (3 * q ^ 2 - 1) := Nat.one_le_two_pow
  have h2x := two_mul_two_pow_two_sq_le_three_sq_sub_one hq2
  have hpref_lt := sum_basePrefix_two_pow_lt hq
  have hF_lt := sum_F_two_pow_lt hq β
  have h2pow3 : (2 : ℤ) ^ (3 * q ^ 2) = (2 : ℤ) ^ (3 * q ^ 2 - 1) + (2 : ℤ) ^ (3 * q ^ 2 - 1) := by
    have hc : 3 * q ^ 2 = (3 * q ^ 2 - 1) + 1 := by omega
    conv_lhs => rw [hc, pow_succ']
    ring
  have ht1_cast : (baseT1 q β : ℤ) =
      (2 : ℤ) ^ (3 * q ^ 2 - 1) + (2 : ℤ) ^ (q ^ 2) - 1 -
        (∑ p : Fin q × Fin q, (2 : ℤ) ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)) +
        ((q : ℤ) - 1) * ((∑ j : Fin q, (2 : ℤ) ^ (j.1 * q)) - (2 : ℤ) ^ (q ^ 2)) := by
    unfold baseT1
    have hq_sub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    have hsub1 := baseT1_sub_le hq β
    have hsub2 : (∑ p : Fin q × Fin q, 2 ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)) ≤
        2 ^ (3 * q ^ 2 - 1) + 2 ^ (q ^ 2) - 1 := by omega
    rw [Nat.cast_sub hsub1, Nat.cast_add, Nat.cast_sub hsub2,
      Nat.cast_sub (by omega : 1 ≤ 2 ^ (3 * q ^ 2 - 1) + 2 ^ (q ^ 2)),
      Nat.cast_mul, Nat.cast_mul, hq_sub]
    push_cast
    ring
  have ht2_cast : (baseT2 q β : ℤ) =
      (2 : ℤ) ^ (3 * q ^ 2 - 1) +
        (∑ p : Fin q × Fin q, if β.testBit (p.2.1 * q + p.1.1) then (2 : ℤ) ^ (p.2.1 * q) else 0) -
        ((q : ℤ) - 1) * ((∑ j : Fin q, (2 : ℤ) ^ (j.1 * q)) - (2 : ℤ) ^ (q ^ 2)) := by
    unfold baseT2
    have hq_sub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    have hmul2 : (q - 1) * (∑ j : Fin q, 2 ^ (j.1 * q)) ≤ (q - 1) * 2 ^ (q ^ 2) :=
      Nat.mul_le_mul_left _ (le_of_lt hpref_lt)
    have hsub : (q - 1) * (∑ j : Fin q, 2 ^ (j.1 * q)) ≤
        2 ^ (3 * q ^ 2 - 1) +
          (∑ p : Fin q × Fin q, if β.testBit (p.2.1 * q + p.1.1) then 2 ^ (p.2.1 * q) else 0) +
          (q - 1) * 2 ^ (q ^ 2) := by
      omega
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hq_sub]
    push_cast
    ring
  have hfij := fij_beta_identity hβ
  have hsum_z : ((baseT1 q β + baseT2 q β : ℕ) : ℤ) = ((2 ^ (3 * q ^ 2) + β : ℕ) : ℤ) := by
    push_cast
    linarith
  exact Nat.cast_injective hsum_z

/-- **Observation 4.22**: For $q \ge 1$, $\alpha(t_1) \le 4q + 3$. -/
lemma alpha_baseT1_le {q : ℕ} (hq : 1 ≤ q) (β : ℕ) :
    alpha (baseT1 q β) ≤ 4 * q + 3 := by
  rcases eq_or_ne q 1 with rfl | hq1
  · have ht1_eq : baseT1 1 β = 4 := by
      simp [baseT1, card_baseBlockSet]
    rw [ht1_eq]
    exact le_trans (alpha_le_self 4) (by omega)
  have hq2 : 2 ≤ q := by omega
  have h1_pow : 1 ≤ 2 ^ (q ^ 2) := Nat.one_le_two_pow
  have h1_pow3 : 1 ≤ 2 ^ (3 * q ^ 2 - 1) := Nat.one_le_two_pow
  have h2x := two_mul_two_pow_two_sq_le_three_sq_sub_one hq2
  let idCard := (idealGen (Finset.univ.image (baseGenST q β))).card
  let sys2 := 2 ^ (3 * q ^ 2 - 1) + 2 ^ (q ^ 2) -
    (∑ i : Fin q, 2 ^ (baseS q β i).card) - (∑ j : Fin q, 2 ^ (baseT q β j).card)
  have hsplit_eq : baseT1 q β = idCard + (sys2 - 1) := by
    have hid_z := card_idealGen_baseST hq β
    have hlt := sum_baseS_add_sum_baseT_lt hq β
    have hF_lt := sum_F_two_pow_lt hq β
    have hq_sub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    have ht1_cast : (baseT1 q β : ℤ) =
        (2 : ℤ) ^ (3 * q ^ 2 - 1) + (2 : ℤ) ^ (q ^ 2) - 1 -
          (∑ p : Fin q × Fin q, (2 : ℤ) ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)) +
          ((q : ℤ) - 1) * ((∑ j : Fin q, (2 : ℤ) ^ (j.1 * q)) - (2 : ℤ) ^ (q ^ 2)) := by
      unfold baseT1
      have hsub1 := baseT1_sub_le hq β
      have hsub2 : (∑ p : Fin q × Fin q, 2 ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)) ≤
          2 ^ (3 * q ^ 2 - 1) + 2 ^ (q ^ 2) - 1 := by omega
      rw [Nat.cast_sub hsub1, Nat.cast_add, Nat.cast_sub hsub2,
        Nat.cast_sub (by omega : 1 ≤ 2 ^ (3 * q ^ 2 - 1) + 2 ^ (q ^ 2)),
        Nat.cast_mul, Nat.cast_mul, hq_sub]
      push_cast
      ring
    have hsys2_pos : 1 ≤ sys2 := by
      dsimp [sys2]
      omega
    have hsys2_z : ((sys2 - 1 : ℕ) : ℤ) =
        (2 : ℤ) ^ (3 * q ^ 2 - 1) + (2 : ℤ) ^ (q ^ 2) -
          (∑ i : Fin q, (2 : ℤ) ^ (baseS q β i).card) -
          (∑ j : Fin q, (2 : ℤ) ^ (baseT q β j).card) - 1 := by
      rw [Nat.cast_sub hsys2_pos]
      dsimp [sys2]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]
      push_cast
      ring
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add]
    linarith
  have hid_pos : 1 ≤ idCard := by
    refine Finset.card_pos.mpr ⟨∅, ?_⟩
    rw [mem_idealGen_iff]
    exact ⟨baseGenST q β (Fin.castAdd q ⟨0, by omega⟩),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.empty_subset _⟩
  have hsys2_pos : 1 ≤ sys2 := by
    have hlt := sum_baseS_add_sum_baseT_lt hq β
    dsimp [sys2]
    omega
  rw [hsplit_eq]
  have h1 := alpha_add_le hid_pos (sys2 - 1)
  have hsub_add : sys2 - 1 + 1 = sys2 := Nat.sub_add_cancel hsys2_pos
  rw [hsub_add] at h1
  have h2 : alpha idCard ≤ 2 * q := alpha_card_idealGen_baseST_le q β
  have h3 : alpha sys2 ≤ 2 * q + 3 := alpha_system2_le hq β
  omega

/-! ### Binary Representation of Grid Coefficients and Lemma 4.24 -/

lemma sumPow2_map_add (c : ℕ) (l : List ℕ) :
    sumPow2 (l.map (· + c)) = 2 ^ c * sumPow2 l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, sumPow2_cons, ih, pow_add, mul_comm (2 ^ x) (2 ^ c)]
    ring

/-- Sum of $2^r$ over the set-bit indices $r < c$ of any $n < 2^c$ equals $n$. -/
lemma sumPow2_bitPositions : ∀ (c n : ℕ), n < 2 ^ c →
    sumPow2 ((List.range c).filter fun r ↦ n.testBit r) = n
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  | c + 1, n, hn => by
    rw [List.range_succ_eq_map, List.filter_cons]
    have hrest :
        ((List.range c).map (· + 1)).filter (fun r ↦ n.testBit r) =
        ((List.range c).filter (fun r ↦ (n / 2).testBit r)).map (· + 1) := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun r _ ↦ ?_
      simp [Nat.testBit_succ]
    have hdiv_lt : n / 2 < 2 ^ c := by
      rw [pow_succ'] at hn
      omega
    have ih := sumPow2_bitPositions c (n / 2) hdiv_lt
    by_cases h0 : n.testBit 0 = true
    · simp only [h0, ↓reduceIte, sumPow2_cons, pow_zero, hrest, sumPow2_map_add, pow_one, ih]
      simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
      omega
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, hrest, sumPow2_map_add, pow_one, ih]
      simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
      omega

lemma sum_filter_add_sum_filter_not_list {α : Type*} (l : List α) (p : α → Bool) (w : α → ℕ) :
    ((l.filter p).map w).sum + ((l.filter fun x ↦ !p x).map w).sum = (l.map w).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons]
    cases hx : p x <;> simp <;> omega

lemma sum_map_filter_list {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map fun x ↦ if p x then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons]
    cases hx : p x <;> simp [ih]

/-- **Lemma 4.24**: For $q \ge 1$ and any integers
$a_0, \dots, a_q$ with $|a_j| \le q - 1$,
$$\alpha\!\left(2^{3q^2 - 1} - \sum_{j=0}^q a_j 2^{jq} + 1\right) \le
(q + 1)\,\mathrm{clog}_2(q) + 3.$$ -/
theorem alpha_signed_grid_sum_le {q : ℕ} (hq : 1 ≤ q) (a : Fin (q + 1) → ℤ)
    (ha : ∀ j : Fin (q + 1), |a j| ≤ (q : ℤ) - 1) :
    alpha ((2 ^ (3 * q ^ 2 - 1) + 1 : ℤ) - ∑ j : Fin (q + 1), a j * (2 : ℤ) ^ (j.1 * q)).toNat ≤
      (q + 1) * Nat.clog 2 q + 3 := by
  have hq2_pos : 1 ≤ q ^ 2 := by nlinarith
  have hsumPow2_append : ∀ l₁ l₂ : List ℕ, sumPow2 (l₁ ++ l₂) = sumPow2 l₁ + sumPow2 l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  let c := Nat.clog 2 q
  have hq_le_pow : q ≤ 2 ^ c := Nat.le_pow_clog (by omega) q
  let exps : Fin (q + 1) → List ℕ := fun j ↦
    ((List.range c).filter fun r ↦ (a j).natAbs.testBit r).map (· + j.1 * q)
  have hexps_len : ∀ j : Fin (q + 1), (exps j).length ≤ Nat.clog 2 q := by
    intro j
    dsimp [exps, c]
    rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hexps_sum : ∀ j : Fin (q + 1), sumPow2 (exps j) = (a j).natAbs * 2 ^ (j.1 * q) := by
    intro j
    have habs_lt : (a j).natAbs < 2 ^ c := by
      have h1 : ((a j).natAbs : ℤ) ≤ (q : ℤ) - 1 := by
        simpa [Int.natCast_natAbs] using ha j
      omega
    dsimp [exps]
    rw [sumPow2_map_add, sumPow2_bitPositions c (a j).natAbs habs_lt, mul_comm]
  let posGrid : List ℕ := ((List.finRange (q + 1)).filter fun j ↦ decide (a j < 0)).flatMap exps
  let negGrid : List ℕ := ((List.finRange (q + 1)).filter fun j ↦ decide (0 ≤ a j)).flatMap exps
  let pos : List ℕ := (3 * q ^ 2 - 1) :: 0 :: posGrid
  have hgrid_len : posGrid.length + negGrid.length ≤ (q + 1) * Nat.clog 2 q := by
    dsimp [posGrid, negGrid]
    rw [List.length_flatMap, List.length_flatMap]
    have hnot : (fun j : Fin (q + 1) ↦ decide (0 ≤ a j)) =
        (fun j : Fin (q + 1) ↦ !decide (a j < 0)) := by
      ext j
      by_cases hj : a j < 0 <;> simp [hj, not_lt.mp]
    rw [hnot, sum_filter_add_sum_filter_not_list]
    have hsum_le_const : ∀ l : List (Fin (q + 1)),
        (l.map fun j ↦ (exps j).length).sum ≤ l.length * Nat.clog 2 q := by
      intro l
      induction l with
      | nil => simp
      | cons j js ih =>
        have hlenj := hexps_len j
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.succ_mul]
        omega
    simpa using hsum_le_const (List.finRange (q + 1))
  have hflat_sum : ∀ l : List (Fin (q + 1)),
      sumPow2 (l.flatMap exps) = (l.map fun j ↦ sumPow2 (exps j)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih => simp [hsumPow2_append, ih]
  have hgrid_diff : (sumPow2 posGrid : ℤ) - (sumPow2 negGrid : ℤ) =
      - ∑ j : Fin (q + 1), a j * (2 : ℤ) ^ (j.1 * q) := by
    have hsplit_j : ∀ j : Fin (q + 1),
        (if decide (a j < 0) then ((sumPow2 (exps j) : ℕ) : ℤ) else 0) -
        (if decide (0 ≤ a j) then ((sumPow2 (exps j) : ℕ) : ℤ) else 0) =
        - (a j * (2 : ℤ) ^ (j.1 * q)) := by
      intro j
      rw [hexps_sum j, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      by_cases hj : a j < 0
      · have hnot : ¬ (0 ≤ a j) := not_le.mpr hj
        have habs : ((a j).natAbs : ℤ) = - a j := Int.ofNat_natAbs_of_nonpos (le_of_lt hj)
        simp [hj, hnot, habs]
      · have hle : 0 ≤ a j := not_lt.mp hj
        have habs : ((a j).natAbs : ℤ) = a j := Int.natAbs_of_nonneg hle
        simp [hj, hle, habs]
    have hpos_eq : (sumPow2 posGrid : ℤ) =
        ∑ j : Fin (q + 1), if decide (a j < 0) then ((sumPow2 (exps j) : ℕ) : ℤ) else 0 := by
      dsimp [posGrid]
      rw [hflat_sum, sum_map_filter_list, ← Fin.sum_univ_def]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    have hneg_eq : (sumPow2 negGrid : ℤ) =
        ∑ j : Fin (q + 1), if decide (0 ≤ a j) then ((sumPow2 (exps j) : ℕ) : ℤ) else 0 := by
      dsimp [negGrid]
      rw [hflat_sum, sum_map_filter_list, ← Fin.sum_univ_def]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hpos_eq, hneg_eq, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ hsplit_j j
  have hsum_bound :
      |∑ j : Fin (q + 1), a j * (2 : ℤ) ^ (j.1 * q)| < (2 : ℤ) ^ (3 * q ^ 2 - 1) := by
    have h1 : |∑ j : Fin (q + 1), a j * (2 : ℤ) ^ (j.1 * q)| ≤
        ∑ j : Fin (q + 1), |a j * (2 : ℤ) ^ (j.1 * q)| := Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ j : Fin (q + 1), |a j * (2 : ℤ) ^ (j.1 * q)|) ≤
        ∑ _j : Fin (q + 1), ((q : ℤ) - 1) * (2 : ℤ) ^ (q ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) _)]
      have hj_le : j.1 * q ≤ q ^ 2 := by
        have hj1 : j.1 ≤ q := Nat.le_of_lt_succ j.2
        calc j.1 * q ≤ q * q := Nat.mul_le_mul_right q hj1
          _ = q ^ 2 := (sq q).symm
      refine mul_le_mul (ha j) (pow_le_pow_right₀ (by omega) hj_le) (by positivity) (by omega)
    have h3 : ((q + 1 : ℤ) * ((q : ℤ) - 1)) * (2 : ℤ) ^ (q ^ 2) < (2 : ℤ) ^ (3 * q ^ 2 - 1) := by
      have hq_sq_lt : (q + 1 : ℤ) * ((q : ℤ) - 1) < (2 : ℤ) ^ (q ^ 2) := by
        have hnat : q ^ 2 < 2 ^ (q ^ 2) := Nat.lt_two_pow_self
        have hz : ((q ^ 2 : ℕ) : ℤ) < ((2 ^ (q ^ 2) : ℕ) : ℤ) := Nat.cast_lt.mpr hnat
        push_cast at hz
        nlinarith
      have hmul : ((q + 1 : ℤ) * ((q : ℤ) - 1)) * (2 : ℤ) ^ (q ^ 2) <
          (2 : ℤ) ^ (q ^ 2) * (2 : ℤ) ^ (q ^ 2) :=
        mul_lt_mul_of_pos_right hq_sq_lt (by positivity)
      have h3q : q ^ 2 + q ^ 2 ≤ 3 * q ^ 2 - 1 := by omega
      have hpow_le : (2 : ℤ) ^ (q ^ 2) * (2 : ℤ) ^ (q ^ 2) ≤ (2 : ℤ) ^ (3 * q ^ 2 - 1) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by omega) h3q
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at h2
    linarith
  have htarget_eq : (sumPow2 pos : ℤ) - (sumPow2 negGrid : ℤ) =
      (2 ^ (3 * q ^ 2 - 1) + 1 : ℤ) - ∑ j : Fin (q + 1), a j * (2 : ℤ) ^ (j.1 * q) := by
    simp only [pos, sumPow2_cons, pow_zero, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
    linarith
  have hpos_val : 1 ≤ sumPow2 pos - sumPow2 negGrid := by
    have hlt := (abs_lt.mp hsum_bound).2
    omega
  have htoNat : ((2 ^ (3 * q ^ 2 - 1) + 1 : ℤ) -
      ∑ j : Fin (q + 1), a j * (2 : ℤ) ^ (j.1 * q)).toNat = sumPow2 pos - sumPow2 negGrid := by
    omega
  rw [htoNat]
  refine le_trans (alpha_le_blockCount_add_one _) ?_
  rcases hneg_cases : negGrid with _ | ⟨b, negTail⟩
  · have hsum_neg : sumPow2 negGrid = 0 := by simp [hneg_cases]
    have hneg_grid_len : negGrid.length = 0 := by simp [hneg_cases]
    let posSigned := pos.map fun x ↦ (true, x)
    have heval_pos : evalSignedPow2 posSigned = (sumPow2 pos : ℤ) := by
      dsimp [posSigned]
      induction pos with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, evalSignedPow2_cons_true, sumPow2_cons, Nat.cast_add,
          Nat.cast_pow, Nat.cast_ofNat] at ih ⊢
        omega
    have hbc := blockCount_le_of_signed_pow_two_sum posSigned (by omega)
    have hnat : (evalSignedPow2 posSigned).toNat = sumPow2 pos := by
      rw [heval_pos, Int.toNat_natCast]
    rw [hnat] at hbc
    have hpos_len : posSigned.length ≤ 2 + (q + 1) * Nat.clog 2 q := by
      simp only [posSigned, pos, List.length_map, List.length_cons]
      omega
    simp only [sumPow2_nil, Nat.sub_zero] at hbc ⊢
    omega
  · have hdiff_sub : 1 ≤ sumPow2 pos - sumPow2 (b :: negTail) := by
      rw [← hneg_cases]
      exact hpos_val
    have hneg_pos : 1 ≤ (b :: negTail).length := by simp
    have hbc := blockCount_le_sumPow2_sub pos (b :: negTail) hneg_pos (by omega)
    have hpos_len : pos.length = 2 + posGrid.length := by simp [pos]; omega
    have hneg_len : 1 ≤ (b :: negTail).length ∧ (b :: negTail).length = negGrid.length := by
      simp [hneg_cases]
    rw [← hneg_cases] at hbc ⊢
    omega

/-- **Observation 4.23**: For $q \ge 1$ and
$\beta \in \mathbb{N}$, there exist integers $a_0, \dots, a_q$ with $-1 \le a_j \le q - 1$ for
$j < q$ and $a_q = -(q - 1)$ such that $t_2 = 2^{3q^2 - 1} - \sum_{j=0}^q a_j 2^{jq}$. -/
lemma exists_coeff_baseT2_eq {q : ℕ} (hq : 1 ≤ q) (β : ℕ) :
    ∃ a : Fin (q + 1) → ℤ,
      (∀ j : Fin q, -1 ≤ a j.castSucc ∧ a j.castSucc ≤ (q : ℤ) - 1) ∧
      a (Fin.last q) = -((q : ℤ) - 1) ∧
      (baseT2 q β : ℤ) =
        (2 : ℤ) ^ (3 * q ^ 2 - 1) - ∑ j : Fin (q + 1), a j * (2 : ℤ) ^ (j.1 * q) := by
  let b : Fin q → ℤ := fun j ↦
    ((Finset.univ.filter fun i : Fin q ↦ β.testBit (j.1 * q + i.1)).card : ℤ)
  have hb_bounds : ∀ j : Fin q, 0 ≤ b j ∧ b j ≤ (q : ℤ) := by
    intro j
    refine ⟨by positivity, ?_⟩
    have hle : (Finset.univ.filter fun i : Fin q ↦ β.testBit (j.1 * q + i.1)).card ≤ q :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    dsimp [b]
    exact_mod_cast hle
  let a : Fin (q + 1) → ℤ := fun j ↦
    if hj : j.1 < q then (q : ℤ) - 1 - b ⟨j.1, hj⟩ else -((q : ℤ) - 1)
  have hF0_sum :
      (∑ p : Fin q × Fin q, if β.testBit (p.2.1 * q + p.1.1) then (2 : ℤ) ^ (p.2.1 * q) else 0) =
      ∑ j : Fin q, b j * (2 : ℤ) ^ (j.1 * q) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (∑ i : Fin q, if β.testBit (j.1 * q + i.1) = true then (2 : ℤ) ^ (j.1 * q) else 0) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin q ↦ β.testBit (j.1 * q + i.1) = true),
          (2 : ℤ) ^ (j.1 * q) := (Finset.sum_filter _ _).symm
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  have ha_sum :
      (∑ j : Fin (q + 1), a j * (2 : ℤ) ^ (j.1 * q)) =
      ((q : ℤ) - 1) * (∑ j : Fin q, (2 : ℤ) ^ (j.1 * q)) -
        (∑ j : Fin q, b j * (2 : ℤ) ^ (j.1 * q)) -
        ((q : ℤ) - 1) * (2 : ℤ) ^ (q ^ 2) := by
    rw [Fin.sum_univ_castSucc]
    have hcast :
        (∑ j : Fin q, a j.castSucc * (2 : ℤ) ^ (j.castSucc.1 * q)) =
        ((q : ℤ) - 1) * (∑ j : Fin q, (2 : ℤ) ^ (j.1 * q)) -
          (∑ j : Fin q, b j * (2 : ℤ) ^ (j.1 * q)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [a, Fin.val_castSucc, j.2, ↓reduceDIte]
      ring
    have hlast : a (Fin.last q) * (2 : ℤ) ^ ((Fin.last q).1 * q) =
        -((q : ℤ) - 1) * (2 : ℤ) ^ (q ^ 2) := by
      simp only [a, Fin.val_last, lt_irrefl, ↓reduceDIte, sq]
    rw [hcast, hlast]
    ring
  have hpref_lt := sum_basePrefix_two_pow_lt hq
  have ht2_cast : (baseT2 q β : ℤ) =
      (2 : ℤ) ^ (3 * q ^ 2 - 1) +
        (∑ p : Fin q × Fin q, if β.testBit (p.2.1 * q + p.1.1) then (2 : ℤ) ^ (p.2.1 * q) else 0) -
        ((q : ℤ) - 1) * ((∑ j : Fin q, (2 : ℤ) ^ (j.1 * q)) - (2 : ℤ) ^ (q ^ 2)) := by
    unfold baseT2
    have hq_sub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    have hmul : (q - 1) * (∑ j : Fin q, 2 ^ (j.1 * q)) ≤ (q - 1) * 2 ^ (q ^ 2) :=
      Nat.mul_le_mul_left _ (le_of_lt hpref_lt)
    have hsub : (q - 1) * (∑ j : Fin q, 2 ^ (j.1 * q)) ≤
        2 ^ (3 * q ^ 2 - 1) +
          (∑ p : Fin q × Fin q, if β.testBit (p.2.1 * q + p.1.1) then 2 ^ (p.2.1 * q) else 0) +
          (q - 1) * 2 ^ (q ^ 2) :=
      le_trans hmul (Nat.le_add_left _ _)
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hq_sub]
    push_cast
    ring
  refine ⟨a, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨hb0, hbq⟩ := hb_bounds ⟨j.1, j.2⟩
    simp only [a, Fin.val_castSucc, j.2, ↓reduceDIte]
    omega
  · simp [a]
  · linarith

/-- **Corollary 4.25**: For $q \ge 1$ and any $\beta : \mathbb{N}$,
$\alpha(t_2 + 1) \le (q + 1)\,\mathrm{clog}_2(q) + 3$. -/
lemma alpha_baseT2_add_one_le {q : ℕ} (hq : 1 ≤ q) (β : ℕ) :
    alpha (baseT2 q β + 1) ≤ (q + 1) * Nat.clog 2 q + 3 := by
  rcases eq_or_ne q 1 with rfl | hq1
  · have ht2_eq : baseT2 1 β = 4 + if β.testBit 0 then 1 else 0 := by
      simp [baseT2]
    rw [ht2_eq]
    have hclog1 : Nat.clog 2 1 = 0 := by simp
    rw [hclog1]
    by_cases hb : β.testBit 0 = true
    · simp only [hb, ↓reduceIte]
      have h6 : alpha (2 ^ 1 * 3) ≤ alpha 3 := alpha_two_pow_mul_le 1 3
      rw [show (2 ^ 1 * 3 : ℕ) = 4 + 1 + 1 by norm_num] at h6
      exact le_trans h6 (le_trans (alpha_le_self 3) (by omega))
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hbc5 : blockCount 5 = 2 := by
        rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, blockCount_two_mul_add_one,
          show (2 : ℕ) = 2 ^ 1 by rfl, blockCount_two_pow]
        rfl
      have h5 := alpha_le_blockCount_add_one 5
      rw [hbc5] at h5
      omega
  have : 2 ≤ q := by omega
  obtain ⟨a, ha_range, ha_last, ht2_eq⟩ := exists_coeff_baseT2_eq hq β
  have ha_bounds : ∀ j : Fin (q + 1), |a j| ≤ (q : ℤ) - 1 := by
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [ha_last, abs_neg, abs_of_nonneg (by omega)]
    · obtain ⟨hlo, hhi⟩ := ha_range k
      rw [abs_le]
      omega
  have heq_toNat : baseT2 q β + 1 =
      ((2 ^ (3 * q ^ 2 - 1) + 1 : ℤ) - ∑ j : Fin (q + 1), a j * (2 : ℤ) ^ (j.1 * q)).toNat := by
    apply Nat.cast_injective (R := ℤ)
    have hpos_z : (0 : ℤ) ≤ (2 ^ (3 * q ^ 2 - 1) + 1 : ℤ) -
        ∑ j : Fin (q + 1), a j * (2 : ℤ) ^ (j.1 * q) := by
      linarith [show (0 : ℤ) ≤ (baseT2 q β : ℤ) by positivity]
    rw [Int.toNat_of_nonneg hpos_z, Nat.cast_add, Nat.cast_one]
    linarith
  rw [heq_toNat]
  exact alpha_signed_grid_sum_le hq a ha_bounds

/-! ### Main Base-Case Theorem -/

/-- **Theorem 4.5**: For every $q, \beta \in \mathbb{N}$ with
$\beta < 2^{q^2}$,
$$\alpha(2^{3q^2} + \beta) \le (q + 1)\,\mathrm{clog}_2(q) + 4q + 6.$$ -/
theorem alpha_two_pow_three_sq_add_le (q β : ℕ) (hβ : β < 2 ^ (q ^ 2)) :
    alpha (2 ^ (3 * q ^ 2) + β) ≤ (q + 1) * Nat.clog 2 q + 4 * q + 6 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hβ0' : β = 0 := by simpa using hβ
    subst hβ0'
    simp [alpha_one]
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
  have hsum := baseT1_add_baseT2 hq1 hβ
  have ht1 := alpha_baseT1_le hq1 β
  have ht2 := alpha_baseT2_add_one_le hq1 β
  have ht1_pos : 1 ≤ baseT1 q β := by
    rcases eq_or_ne q 1 with rfl | hq1'
    · simp [baseT1, card_baseBlockSet]
    · have hq2 : 2 ≤ q := by omega
      have h1_pow : 1 ≤ 2 ^ (q ^ 2) := Nat.one_le_two_pow
      have h1_pow3 : 1 ≤ 2 ^ (3 * q ^ 2 - 1) := Nat.one_le_two_pow
      have h2x := two_mul_two_pow_two_sq_le_three_sq_sub_one hq2
      have hmul := q_sub_one_mul_two_pow_sq_le hq2
      have hF_lt := sum_F_two_pow_lt hq1 β
      unfold baseT1
      omega
  rw [← hsum]
  have hsplit := alpha_add_le ht1_pos (baseT2 q β)
  omega

/-- Real-logarithm ceiling form of **Theorem 4.5**:
for every $q, \beta \in \mathbb{N}$ with $\beta < 2^{q^2}$,
$\alpha(2^{3q^2} + \beta) \le (q + 1) \lceil \log_2 q \rceil_+ + 4q + 6$. -/
theorem alpha_two_pow_three_sq_add_le_ceil_logb {q β : ℕ} (hβ : β < 2 ^ (q ^ 2)) :
    alpha (2 ^ (3 * q ^ 2) + β) ≤ (q + 1) * ⌈Real.logb 2 (q : ℝ)⌉₊ + 4 * q + 6 := by
  have hclog : Nat.clog 2 q = ⌈Real.logb 2 (q : ℝ)⌉₊ := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by omega)]
      have hle : Real.logb 2 (q : ℝ) ≤ (⌈Real.logb 2 (q : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)] at hle
      exact_mod_cast hle
    · rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      have hpow : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog (by omega) q
      exact_mod_cast hpow
  rw [← hclog]
  exact alpha_two_pow_three_sq_add_le q β hβ

end BaseCaseBound
end Papers.arxiv_2506_07268
