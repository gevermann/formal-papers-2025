module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "$q$-analogues of
   $\pi$-formulas due to Ramanujan and Guillera", arXiv:2509.05897,
   https://arxiv.org/abs/2509.05897v1. Original paper copyright (c) 2025 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05897.QGeneratorShared

/-!
# Second $q$-Generator Identity: Theorem 6

Formalization of Theorem 6 (`\label{Theoremposquart2}` in Section 5)
of John M. Campbell's paper *$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera*
(`arXiv:2509.05897`):

1. **Summand and `EKHAD`-normalization seed**:
   `qGenTwoTerm`, `qGenTwoSeedF`, `qGenTwoP₁`, `qGenTwoP₂`, `qGenTwoSeedG`, the first-order
   Zeilberger recurrence `qGenTwoSeed_zeilberger`, and `isWZPair_ekhadNormalize_qGenTwo`.
2. **Analytic $q$-WZ pair, Carlson specialization, and full unit-disk identity**:
   `qGenTwoKPoch`, `qGenTwoF`, `qGenTwoG`, the complex-`k` WZ identity `qGenTwo_wz_eq`,
   `isWZPair_qGenTwo`, right-half-plane decay `tendsto_qGenTwoF_atTop`, Carlson evaluation
   `hasSum_qGenTwoG_zero`, analytic continuation across `0 < ‖q‖ ∧ ‖q‖ < 1`, and direct evaluation
   at `q = 0` establishing `theorem_posquart2` on the entire open unit disk `‖q‖ < 1`.

## Main declarations

* `Papers.arxiv_2509_05897.qGenTwoTerm`, `Papers.arxiv_2509_05897.qGenTwoTerm_def`:
  $n$-th series summand in Theorem 6 and its definitional expansion.
* `Papers.arxiv_2509_05897.qGenTwoSeedF`, `Papers.arxiv_2509_05897.qGenTwoP₁`,
  `Papers.arxiv_2509_05897.qGenTwoP₂`, `Papers.arxiv_2509_05897.qGenTwoSeedG`,
  `Papers.arxiv_2509_05897.qGenTwoSeed_zeilberger`,
  `Papers.arxiv_2509_05897.isWZPair_ekhadNormalize_qGenTwo`: `EKHAD` input seed and normalization.
* `Papers.arxiv_2509_05897.qGenTwoKPoch`, `Papers.arxiv_2509_05897.qGenTwoF`,
  `Papers.arxiv_2509_05897.qGenTwoG`, `Papers.arxiv_2509_05897.qGenTwo_wz_eq`,
  `Papers.arxiv_2509_05897.isWZPair_qGenTwo`, `Papers.arxiv_2509_05897.tendsto_qGenTwoF_atTop`,
  `Papers.arxiv_2509_05897.hasSum_qGenTwoG_zero`,
  `Papers.arxiv_2509_05897.theorem_posquart2`: analytic $q$-WZ proof of Theorem 6 on `‖q‖ < 1`.

## Source correspondence

* Section 5 (`\label{Theoremposquart2}`, lines 1146--1167):
  `qGenTwoTerm`, `qGenTwoSeedF`, `qGenTwoP₁`, `qGenTwoP₂`, `qGenTwoSeedG`,
  `qGenTwoSeed_zeilberger`, `isWZPair_ekhadNormalize_qGenTwo`, `qGenTwoF`, `qGenTwoG`,
  `qGenTwo_wz_eq`, `hasSum_qGenTwoG_zero`, `theorem_posquart2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Set Topology

/-! ### Theorem 6 -/

section Theorem6QGenTwo

/-- The $n$-th series summand in Theorem 6. -/
noncomputable def qGenTwoTerm (n : ℕ) (q : ℂ) : ℂ :=
  q ^ (2 * n ^ 2) *
    ((q - q ^ (2 * n)) * (2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
      ((1 + q ^ (2 * n)) * (1 + q ^ (1 + 2 * n)))) *
    (TauCeti.qPochhammer q⁻¹ (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2 /
      (TauCeti.qPochhammer (-1) (q ^ 2) n * TauCeti.qPochhammer (-q) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3))

/-- Definitional expansion of `qGenTwoTerm`. -/
theorem qGenTwoTerm_def (n : ℕ) (q : ℂ) :
    qGenTwoTerm n q =
      q ^ (2 * n ^ 2) *
        ((q - q ^ (2 * n)) * (2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
          ((1 + q ^ (2 * n)) * (1 + q ^ (1 + 2 * n)))) *
        (TauCeti.qPochhammer q⁻¹ (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 2 /
          (TauCeti.qPochhammer (-1) (q ^ 2) n * TauCeti.qPochhammer (-q) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3)) := by rfl

/-- Unnormalized `EKHAD` input seed for Theorem 6 under $q \mapsto q^2$. -/
noncomputable def qGenTwoSeedF (n k : ℕ) (q : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | n =>
    q ^ (2 * k) *
      (TauCeti.qPochhammer q (q ^ 2) k * TauCeti.qPochhammer (q ^ (1 + 2 * n)) (q ^ 2) k /
        (TauCeti.qPochhammer (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) k *
          TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) k))

/-- Leading polynomial coefficient $p_1(n, q)$ in the `EKHAD`-normalization for Theorem 6. -/
noncomputable def qGenTwoP₁ (n : ℕ) (q : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | n => q ^ (6 * n + 1) * (1 - q ^ (2 * n + 1))

/-- Trailing polynomial coefficient $p_2(n, q)$ in the `EKHAD`-normalization for Theorem 6. -/
noncomputable def qGenTwoP₂ (n : ℕ) (q : ℂ) : ℂ :=
  -(1 - q ^ (2 * n)) ^ 2 * (1 + q ^ (2 * n)) * (1 + q ^ (2 * n + 1))

/-- Unnormalized `EKHAD` companion $\mathscr{G}(n, k; q)$ for Theorem 6. -/
noncomputable def qGenTwoSeedG (n k : ℕ) (q : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | n =>
    ∑ j ∈ Finset.range k,
      (qGenTwoP₁ n q * qGenTwoSeedF (n + 1) j q + qGenTwoP₂ n q * qGenTwoSeedF n j q)

/-- First-order $q$-Zeilberger recurrence satisfied by `(qGenTwoSeedF, qGenTwoSeedG)` with
polynomials `(qGenTwoP₁, qGenTwoP₂)`. -/
theorem qGenTwoSeed_zeilberger (n k : ℕ) (q : ℂ) :
    qGenTwoP₁ n q * qGenTwoSeedF (n + 1) k q + qGenTwoP₂ n q * qGenTwoSeedF n k q =
      qGenTwoSeedG n (k + 1) q - qGenTwoSeedG n k q := by
  cases n with
  | zero => simp [qGenTwoP₁, qGenTwoSeedF, qGenTwoSeedG]
  | succ m => simp only [qGenTwoSeedG, Finset.sum_range_succ]; ring

/-- Application of `isWZPair_ekhadNormalize` to `(qGenTwoSeedF, qGenTwoSeedG)` for `1 ≤ n`
when `‖q‖ < 1`. -/
theorem isWZPair_ekhadNormalize_qGenTwo {q : ℂ} (hq1 : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF (fun i ↦ qGenTwoP₁ i q) (fun i ↦ qGenTwoP₂ i q)
        (fun i j ↦ qGenTwoSeedF i j q) (n + 1) k -
      ekhadNormalizeF (fun i ↦ qGenTwoP₁ i q) (fun i ↦ qGenTwoP₂ i q)
        (fun i j ↦ qGenTwoSeedF i j q) n k =
    ekhadNormalizeG (fun i ↦ qGenTwoP₁ i q) (fun i ↦ qGenTwoP₂ i q)
        (fun i j ↦ qGenTwoSeedG i j q) n (k + 1) -
      ekhadNormalizeG (fun i ↦ qGenTwoP₁ i q) (fun i ↦ qGenTwoP₂ i q)
        (fun i j ↦ qGenTwoSeedG i j q) n k := by
  refine isWZPair_ekhadNormalize (fun i j ↦ qGenTwoSeed_zeilberger i j q) (fun i hi ↦ ?_) hn k
  simp only [qGenTwoP₂]
  exact mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (qGen_one_sub_pow_ne_zero hq1 (by omega))))
      (qGen_one_add_pow_ne_zero hq1 (by omega)))
    (qGen_one_add_pow_ne_zero hq1 (by omega))

/-- Analytic complex-order $k$-Pochhammer factor
$\left[\begin{smallmatrix} q, q^{1 + 2n} \\ q^{3 - 2n}, q^{2 + 2n}
\end{smallmatrix} \mid q^2\right]_k$ for Theorem 6. -/
noncomputable def qGenTwoKPoch (n : ℕ) (k : ℂ) (q : ℂ) : ℂ :=
  ((TauCeti.qPochhammerInf q (q ^ 2) /
      TauCeti.qPochhammerInf (q * q ^ (2 * k)) (q ^ 2)) *
    (TauCeti.qPochhammerInf (q ^ (1 + 2 * n)) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ (1 + 2 * n) * q ^ (2 * k)) (q ^ 2))) /
    ((TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ)) * q ^ (2 * k)) (q ^ 2)) *
      (TauCeti.qPochhammerInf (q ^ (2 + 2 * n)) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (2 + 2 * n) * q ^ (2 * k)) (q ^ 2)))

/-- Analytic $F$-component of the Theorem 6 $q$-WZ pair. -/
noncomputable def qGenTwoF (n : ℕ) (k : ℂ) (q : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | m + 1 =>
    (1 - q) * q ^ (2 * (m + 1) ^ 2) *
      ((1 - q ^ (2 * (m + 1))) ^ 2 / (1 - q ^ (2 * (m + 1) - 1))) *
      (TauCeti.qPochhammer q (q ^ 2) (m + 1) ^ 3 /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) ^ 3 *
          TauCeti.qPochhammer (-1) (q ^ 2) (m + 1) *
          TauCeti.qPochhammer (-q) (q ^ 2) (m + 1))) *
      q ^ (2 * k) * qGenTwoKPoch (m + 1) k q

/-- Analytic $G$-component of the Theorem 6 $q$-WZ pair. -/
noncomputable def qGenTwoG (n : ℕ) (k : ℂ) (q : ℂ) : ℂ :=
  (1 - q) * q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) *
    ((q ^ (2 * k + 4 * n + 1) + q ^ (4 * n + 1) - q ^ (2 * n + 1) - 1) /
      ((1 - q ^ (2 * (n : ℤ) - 1)) * (1 + q ^ (2 * n)) * (1 + q ^ (2 * n + 1)))) *
    (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (-1) (q ^ 2) n * TauCeti.qPochhammer (-q) (q ^ 2) n)) *
    ((TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ (1 + 2 * n)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (1 - 2 * (n : ℤ)) * q ^ (2 * k)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 + 2 * n) * q ^ (2 * k)) (q ^ 2)) /
      (TauCeti.qPochhammerInf (q * q ^ (2 * k)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (1 + 2 * n) * q ^ (2 * k)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 + 2 * n)) (q ^ 2)))

/-- Vanishing of `qGenTwoF` at `n = 0`. -/
@[simp]
theorem qGenTwoF_zero_left (k : ℂ) (q : ℂ) : qGenTwoF 0 k q = 0 := by rfl

private lemma qGenTwoG_succ_one_half {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) :
    qGenTwoG (n + 1) (1 / 2) q = 0 := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have hpow : q ^ (1 - 2 * ((n + 1 : ℕ) : ℤ)) * q ^ (2 * (1 / 2 : ℂ)) =
      (q ^ 2) ^ (-(n : ℤ)) := by
    rw [show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, Complex.cpow_one, ← zpow_add_one₀ hq_ne,
      ← zpow_natCast q 2, ← zpow_mul]
    congr 1; push_cast; ring
  have hinf0 : TauCeti.qPochhammerInf
      (q ^ (1 - 2 * ((n + 1 : ℕ) : ℤ)) * q ^ (2 * (1 / 2 : ℂ))) (q ^ 2) = 0 := by
    rw [hpow, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 _ n]
    have hexp1 : (q ^ 2) ^ (-(n : ℤ)) * (q ^ 2) ^ n = 1 := by
      rw [← zpow_natCast (q ^ 2) n, ← zpow_add₀ (pow_ne_zero 2 hq_ne), neg_add_cancel, zpow_zero]
    rw [hexp1, TauCeti.qPochhammerInf_one_left, mul_zero]
  rw [qGenTwoG, hinf0]; ring

private lemma qGenTwoG_zero_one_half {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    qGenTwoG 0 (1 / 2) q = ((1 - q) ^ 2 * (1 + q) / 2) * rhsRatioTwo q := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have hp1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq1
  have hp2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hp3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
    (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by norm_num : 3 ≠ 0))
  have h1q : 1 - q ≠ 0 := by simpa using qGen_one_sub_pow_ne_zero hq1 one_pos
  have h1q2 : 1 - q ^ 2 ≠ 0 := qGen_one_sub_pow_ne_zero hq1 (by norm_num)
  have h1pq : 1 + q ≠ 0 := by simpa using qGen_one_add_pow_ne_zero hq1 one_pos
  have h2k : q ^ (2 * (1 / 2 : ℂ)) = q := by
    rw [show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, Complex.cpow_one]
  have h2k' : q ^ (2 * (1 / 2 : ℂ) + 4 * (0 : ℕ) + 1) = q ^ 2 := by
    rw [show (2 : ℂ) * (1 / 2 : ℂ) + 4 * (0 : ℕ) + 1 = 2 by norm_num, Complex.cpow_two]
  have h1qinv : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦
    h1q (by rw [inv_eq_one.mp h.symm, sub_self])
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ h1q (by rw [h, sub_self])
  have hexp0 : 2 * ((0 : ℕ) : ℤ) ^ 2 + 2 * ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
  rw [qGenTwoG, rhsRatioTwo_eq_qPochhammerInf hq1, h2k', h2k, hexp0]
  simp only [Nat.cast_zero, pow_zero, pow_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
    zpow_neg, zpow_ofNat, TauCeti.qPochhammer_zero]
  rw [show q * q = q ^ 2 by ring, show q ^ 2 * q = q ^ 3 by ring,
    show (1 : ℂ) + 1 = 2 by norm_num]
  have hsq : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
  rw [hsq] at h1q2 ⊢
  field_simp [hq_ne, h1q, hq1_ne, h1q2, h1pq, h1qinv, hp1, hp2, hp3]; ring

private lemma qGenTwoKPoch_cleared {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖q ^ (2 * k)‖ ≤ 1) :
    qGenTwoKPoch n k q =
      (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ (1 + 2 * n)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ)) * q ^ (2 * k)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 + 2 * n) * q ^ (2 * k)) (q ^ 2)) /
      (TauCeti.qPochhammerInf (q * q ^ (2 * k)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (1 + 2 * n) * q ^ (2 * k)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 + 2 * n)) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have h1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := q * q ^ (2 * k)) hq2
    (by rw [norm_mul]; nlinarith [norm_nonneg q])
  have h2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := q ^ (1 + 2 * n) * q ^ (2 * k)) hq2
    (by rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (pow_nonneg hq0.le _) hk).trans_lt
          (pow_lt_one₀ hq0.le hq1 (by omega)))
  have h3 : TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) ≠ 0 := by
    rw [show (3 - 2 * (n : ℤ)) = 2 * (1 - (n : ℤ)) + 1 by ring]
    exact qGen_qPochhammerInf_odd_zpow_ne_zero hq0 hq1 (1 - (n : ℤ))
  have h4 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := q ^ (2 + 2 * n)) hq2
    (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by omega))
  have h5 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := q ^ (2 + 2 * n) * q ^ (2 * k)) hq2
    (by rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (pow_nonneg hq0.le _) hk).trans_lt
          (pow_lt_one₀ hq0.le hq1 (by omega)))
  rw [qGenTwoKPoch]; field_simp [h1, h2, h3, h4, h5]

private lemma qGenTwoG_eq_mul_KPoch {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖q ^ (2 * k)‖ ≤ 1) :
    qGenTwoG n k q =
      (1 - q) * q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) *
        ((q ^ (2 * k + 4 * n + 1) + q ^ (4 * n + 1) - q ^ (2 * n + 1) - 1) /
          ((1 - q ^ (2 * (n : ℤ) - 1)) * (1 + q ^ (2 * n)) * (1 + q ^ (2 * n + 1)))) *
        (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (-1) (q ^ 2) n * TauCeti.qPochhammer (-q) (q ^ 2) n)) *
        (1 - q ^ (1 - 2 * (n : ℤ)) * q ^ (2 * k)) * qGenTwoKPoch n k q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have hshift : TauCeti.qPochhammerInf (q ^ (1 - 2 * (n : ℤ)) * q ^ (2 * k)) (q ^ 2) =
      (1 - q ^ (1 - 2 * (n : ℤ)) * q ^ (2 * k)) *
        TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ)) * q ^ (2 * k)) (q ^ 2) := by
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2]
    congr 2
    calc q ^ (1 - 2 * (n : ℤ)) * q ^ (2 * k) * q ^ 2
        = (q ^ (1 - 2 * (n : ℤ)) * q ^ (2 : ℤ)) * q ^ (2 * k) := by rw [zpow_two, sq]; ring
      _ = q ^ (3 - 2 * (n : ℤ)) * q ^ (2 * k) := by rw [← zpow_add₀ hq_ne]; congr 2; ring
  rw [qGenTwoG, qGenTwoKPoch_cleared hq0 hq1 n hk, hshift]; ring

/-- The exact Wilf--Zeilberger difference equation
`qGenTwoF (n + 1) k q - qGenTwoF n k q = qGenTwoG n (k + 1) q - qGenTwoG n k q`
for all `n : ℕ` and complex `k` with `‖q ^ (2 * k)‖ ≤ 1` whenever `0 < ‖q‖ < 1`. -/
theorem qGenTwo_wz_eq {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖q ^ (2 * k)‖ ≤ 1) :
    qGenTwoF (n + 1) k q - qGenTwoF n k q = qGenTwoG n (k + 1) q - qGenTwoG n k q := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have h2k1 : q ^ (2 * (k + 1)) = q ^ (2 * k) * q ^ 2 := by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Complex.cpow_add _ _ hq_ne, Complex.cpow_two]
  have hk1 : ‖q ^ (2 * (k + 1))‖ ≤ 1 := by
    rw [h2k1, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hq2.le).trans hk
  let W : ℂ := q ^ (2 * k)
  have hW_ne : W ≠ 0 := by
    dsimp only [W]; rw [Complex.cpow_def_of_ne_zero hq_ne]; exact Complex.exp_ne_zero _
  have h1q : 1 - q ≠ 0 := by simpa using qGen_one_sub_pow_ne_zero hq1 one_pos
  have h1q2 : 1 - q ^ 2 ≠ 0 := qGen_one_sub_pow_ne_zero hq1 (by norm_num)
  have h1pq : 1 + q ≠ 0 := by simpa using qGen_one_add_pow_ne_zero hq1 one_pos
  have h1qW : 1 - q * W ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖q * W‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg q]
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1q2W : 1 - q ^ 2 * W ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖q ^ 2 * W‖ < 1 := by rw [norm_mul, norm_pow]; nlinarith [norm_nonneg q, hq2]
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hd1 : TauCeti.qPochhammerInf (q * W) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rw [norm_mul]; nlinarith [norm_nonneg q])
  have h1aW : ∀ m : ℕ, 1 - q ^ (1 + 2 * m) * W ≠ 0 := fun m ↦ sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖q ^ (1 + 2 * m) * W‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) hk).trans_lt (pow_lt_one₀ hq0.le hq1 (by omega))
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hK_shift_k : ∀ m : ℕ,
      qGenTwoKPoch m (k + 1) q *
          ((1 - q ^ (3 - 2 * (m : ℤ)) * W) * (1 - q ^ (2 + 2 * m) * W)) =
        (1 - q * W) * (1 - q ^ (1 + 2 * m) * W) * qGenTwoKPoch m k q := by
    intro m
    have hd1' := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := q * q ^ (2 * k) * q ^ 2) hq2
      (by rw [norm_mul, norm_mul, norm_pow]
          have h1 : ‖q‖ * ‖q ^ (2 * k)‖ ≤ 1 := (mul_le_of_le_one_right hq0.le hk).trans hq1.le
          nlinarith [norm_nonneg q, hq2])
    have hd2' := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
      (a := q ^ (1 + 2 * m) * q ^ (2 * k) * q ^ 2) hq2 (by
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        have h1 : ‖q‖ ^ (1 + 2 * m) * ‖q ^ (2 * k)‖ ≤ 1 :=
          (mul_le_of_le_one_right (by positivity) hk).trans (pow_le_one₀ hq0.le hq1.le)
        nlinarith [norm_nonneg q, hq2])
    have hd3 : TauCeti.qPochhammerInf (q ^ (3 - 2 * (m : ℤ))) (q ^ 2) ≠ 0 := by
      rw [show (3 - 2 * (m : ℤ)) = 2 * (1 - (m : ℤ)) + 1 by ring]
      exact qGen_qPochhammerInf_odd_zpow_ne_zero hq0 hq1 (1 - (m : ℤ))
    have hd4 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := q ^ (2 + 2 * m)) hq2
      (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by omega))
    have h1amW := h1aW m
    rw [qGenTwoKPoch_cleared hq0 hq1 m hk1, qGenTwoKPoch_cleared hq0 hq1 m hk]
    dsimp only [W] at h1qW h1amW ⊢
    rw [h2k1, ← mul_assoc q, TauCeti.qPochhammerInf_eq_mul_shift hq2 (q * q ^ (2 * k)),
      ← mul_assoc (q ^ (1 + 2 * m)),
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (1 + 2 * m) * q ^ (2 * k)),
      ← mul_assoc (q ^ (3 - 2 * (m : ℤ))),
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (3 - 2 * (m : ℤ)) * q ^ (2 * k)),
      ← mul_assoc (q ^ (2 + 2 * m)),
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (2 + 2 * m) * q ^ (2 * k))]
    field_simp [hd1', hd2', hd3, hd4, h1qW, h1amW]
  have hK_shift_n : ∀ m : ℕ,
      qGenTwoKPoch (m + 1) k q *
           ((1 - q ^ (1 + 2 * m)) * (1 - q ^ (1 - 2 * (m : ℤ))) * (1 - q ^ (2 + 2 * m) * W)) =
        (1 - q ^ (1 + 2 * m) * W) * (1 - q ^ (1 - 2 * (m : ℤ)) * W) *
          (1 - q ^ (2 + 2 * m)) * qGenTwoKPoch m k q := by
    intro m
    have hd3 : TauCeti.qPochhammerInf (q ^ (1 + 2 * (m + 1)) * W) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (pow_nonneg hq0.le _) hk).trans_lt
          (pow_lt_one₀ hq0.le hq1 (by omega)))
    have hd4 : TauCeti.qPochhammerInf (q ^ (3 - 2 * (m : ℤ))) (q ^ 2) ≠ 0 := by
      rw [show (3 - 2 * (m : ℤ)) = 2 * (1 - (m : ℤ)) + 1 by ring]
      exact qGen_qPochhammerInf_odd_zpow_ne_zero hq0 hq1 (1 - (m : ℤ))
    have hd6 : TauCeti.qPochhammerInf (q ^ (2 + 2 * (m + 1))) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by omega))
    have h1a : 1 - q ^ (1 + 2 * m) ≠ 0 := qGen_one_sub_pow_ne_zero hq1 (by omega)
    have h1amW := h1aW m
    have h1m : 1 - q ^ (1 - 2 * (m : ℤ)) ≠ 0 := by
      rw [show (1 - 2 * (m : ℤ)) = 2 * (-(m : ℤ)) + 1 by ring]
      exact qGen_one_sub_odd_zpow_ne_zero hq0 hq1 (-(m : ℤ))
    have h2m : 1 - q ^ (2 + 2 * m) ≠ 0 := qGen_one_sub_pow_ne_zero hq1 (by omega)
    have hs0 : q ^ (1 + 2 * (m + 1)) = q ^ (1 + 2 * m) * q ^ 2 := by rw [← pow_add]; rfl
    have hs0w : q ^ (1 + 2 * (m + 1)) * W = q ^ (1 + 2 * m) * W * q ^ 2 := by rw [hs0]; ring
    have hs1 : q ^ (3 - 2 * ((m + 1 : ℕ) : ℤ)) = q ^ (1 - 2 * (m : ℤ)) := by
      congr 1; push_cast; ring
    have hs2 : q ^ (1 - 2 * (m : ℤ)) * q ^ 2 = q ^ (3 - 2 * (m : ℤ)) := by
      rw [← zpow_natCast q 2, ← zpow_add₀ hq_ne]; congr 1; ring
    have hs3 : q ^ (1 - 2 * (m : ℤ)) * W * q ^ 2 = q ^ (3 - 2 * (m : ℤ)) * W := by
      calc q ^ (1 - 2 * (m : ℤ)) * W * q ^ 2 = (q ^ (1 - 2 * (m : ℤ)) * q ^ 2) * W := by ring
        _ = q ^ (3 - 2 * (m : ℤ)) * W := by rw [hs2]
    have hs4 : q ^ (2 + 2 * (m + 1)) = q ^ (2 + 2 * m) * q ^ 2 := by rw [← pow_add]; rfl
    have hs5 : q ^ (2 + 2 * (m + 1)) * W = q ^ (2 + 2 * m) * W * q ^ 2 := by rw [hs4]; ring
    rw [hs0w] at hd3; rw [hs4] at hd6
    rw [qGenTwoKPoch_cleared hq0 hq1 (m + 1) hk, qGenTwoKPoch_cleared hq0 hq1 m hk]
    dsimp only [W] at hd1 hd3 h1amW hs0w hs3 hs5 ⊢
    rw [hs0w, hs0, hs1, hs5, hs4,
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (1 + 2 * m)),
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (1 + 2 * m) * q ^ (2 * k)),
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (1 - 2 * (m : ℤ))), hs2,
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (1 - 2 * (m : ℤ)) * q ^ (2 * k)), hs3,
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (2 + 2 * m)),
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (2 + 2 * m) * q ^ (2 * k))]
    field_simp [hd1, hd3, hd4, hd6, h1a, h1amW, h1m, h2m]
  cases n with
  | zero =>
    have h3W : 1 - q ^ 3 * W ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hq3_lt : ‖q‖ ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num : 3 ≠ 0)
      have hlt : ‖q ^ 3 * W‖ < 1 := by
        rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (by positivity) hk).trans_lt hq3_lt
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hK0_k1 : qGenTwoKPoch 0 (k + 1) q =
        ((1 - q * W) ^ 2 / ((1 - q ^ 3 * W) * (1 - q ^ 2 * W))) * qGenTwoKPoch 0 k q := by
      rw [div_mul_eq_mul_div]; refine eq_div_of_mul_eq (mul_ne_zero h3W h1q2W) ?_
      have hs := hK_shift_k 0
      simp only [Nat.cast_zero, mul_zero, add_zero, pow_one, sub_zero, zpow_ofNat] at hs
      linear_combination hs
    have hK1_k : qGenTwoKPoch 1 k q =
        ((1 - q * W) ^ 2 * (1 - q ^ 2) / ((1 - q) ^ 2 * (1 - q ^ 2 * W))) *
          qGenTwoKPoch 0 k q := by
      rw [div_mul_eq_mul_div]
      refine eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 h1q) h1q2W) ?_
      have hs := hK_shift_n 0
      simp only [Nat.cast_zero, mul_zero, add_zero, pow_one, sub_zero, zpow_one] at hs
      linear_combination hs
    have h1qinv : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦
      h1q (by rw [inv_eq_one.mp h.symm, sub_self])
    have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ h1q (by rw [h, sub_self])
    have he2k1 : q ^ (2 * (k + 1) + 4 * (0 : ℕ) + 1) = q ^ 3 * W := by
      rw [show 2 * (k + 1) + 4 * (0 : ℕ) + 1 = 2 * k + 3 by ring,
        Complex.cpow_add _ _ hq_ne, Complex.cpow_ofNat]; dsimp only [W]; ring
    have he2k0 : q ^ (2 * k + 4 * (0 : ℕ) + 1) = q * W := by
      rw [show 2 * k + 4 * (0 : ℕ) + 1 = 2 * k + 1 by ring,
        Complex.cpow_add _ _ hq_ne, Complex.cpow_one]; dsimp only [W]; ring
    rw [qGenTwoF_zero_left, sub_zero, qGenTwoG_eq_mul_KPoch hq0 hq1 0 hk1,
      qGenTwoG_eq_mul_KPoch hq0 hq1 0 hk, he2k1, he2k0]
    simp only [qGenTwoF, Nat.cast_zero, zero_add, add_zero, mul_zero, mul_one, sub_zero, zero_sub,
      pow_zero, pow_one, zpow_neg, zpow_one, TauCeti.qPochhammer_zero,
      TauCeti.qPochhammer_one, h2k1, hK0_k1, hK1_k]
    rw [show 2 * (1 : ℕ) ^ 2 = 2 by norm_num, show (2 : ℕ) - 1 = 1 by norm_num, pow_one,
      show 2 * (0 : ℤ) ^ 2 - 1 = -1 by norm_num, zpow_neg, zpow_one,
      show (1 : ℂ) - -1 = 2 by norm_num, show (1 : ℂ) + 1 = 2 by norm_num,
      show 1 - -q = 1 + q by ring]
    dsimp only [W] at h1q2W h3W ⊢
    generalize qGenTwoKPoch 0 k q = kp
    field_simp [hq_ne, h1q, hq1_ne, h1q2, h1pq, h1qinv, h1q2W, h3W]; ring
  | succ m =>
    let X : ℂ := q ^ (2 * (m + 1))
    have hX_ne : X ≠ 0 := pow_ne_zero _ hq_ne
    have h1X : 1 - X ≠ 0 := qGen_one_sub_pow_ne_zero hq1 (by omega)
    have h1pX : 1 + X ≠ 0 := qGen_one_add_pow_ne_zero hq1 (by omega)
    have h1qX : 1 - q * X ≠ 0 := by
      have hp : q * X = q ^ (2 * (m + 1) + 1) := by dsimp only [X]; ring
      rw [hp]; exact qGen_one_sub_pow_ne_zero hq1 (by omega)
    have h1pqX : 1 + q * X ≠ 0 := by
      have hp : q * X = q ^ (2 * (m + 1) + 1) := by dsimp only [X]; ring
      rw [hp]; exact qGen_one_add_pow_ne_zero hq1 (by omega)
    have h1q2X : 1 - q ^ 2 * X ≠ 0 := by
      have hp : q ^ 2 * X = q ^ (2 * (m + 1) + 2) := by dsimp only [X]; ring
      rw [hp]; exact qGen_one_sub_pow_ne_zero hq1 (by omega)
    have h1q2XW : 1 - q ^ 2 * X * W ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖q ^ 2 * X * W‖ < 1 := by
        rw [norm_mul, norm_mul, norm_pow, mul_assoc]
        have hleX : ‖X‖ ≤ 1 := by dsimp only [X]; rw [norm_pow]; exact pow_le_one₀ hq0.le hq1.le
        have hXW : ‖X‖ * ‖W‖ ≤ 1 := (mul_le_of_le_one_right (norm_nonneg X) hk).trans hleX
        nlinarith [norm_nonneg q, hq2]
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1m : 1 - q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) ≠ 0 := by
      rw [show (1 - 2 * ((m + 1 : ℕ) : ℤ)) = 2 * (-((m + 1 : ℕ) : ℤ)) + 1 by ring]
      exact qGen_one_sub_odd_zpow_ne_zero hq0 hq1 (-((m + 1 : ℕ) : ℤ))
    have h1m_prev : 1 - q ^ (2 * (m + 1) - 1) ≠ 0 := qGen_one_sub_pow_ne_zero hq1 (by omega)
    have hneg_eq : q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) = q / X := by
      rw [div_eq_mul_inv]; dsimp only [X]
      rw [← zpow_natCast q (2 * (m + 1)), ← zpow_neg, ← zpow_one_add₀ hq_ne]; congr 1
    have hneg_W : q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * W = q * W / X := by
      rw [hneg_eq, div_mul_eq_mul_div]
    have h1_prev : (1 - q ^ (2 * (m + 1) - 1)) / (1 - q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ))) =
        -X / q := by
      have hpos : q ^ (2 * (m + 1) - 1) = X / q := by rw [eq_div_iff hq_ne, ← pow_succ]; rfl
      have hx_q : X - q ≠ 0 := fun h ↦ h1m (by
        rw [hneg_eq, sub_eq_zero, eq_comm, div_eq_one_iff_eq hX_ne]; linear_combination -h)
      rw [hpos, hneg_eq]
      generalize hX_eq : X = x at hX_ne hx_q ⊢
      field_simp [hq_ne, hX_ne, hx_q]; ring
    have hK_n : qGenTwoKPoch (m + 1 + 1) k q =
        ((1 - q * X * W) * (1 - q * W / X) * (1 - q ^ 2 * X) /
          ((1 - q * X) * (1 - q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ))) * (1 - q ^ 2 * X * W))) *
        qGenTwoKPoch (m + 1) k q := by
      rw [div_mul_eq_mul_div]
      refine eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero h1qX h1m) h1q2XW) ?_
      have hs := hK_shift_n (m + 1)
      rw [hneg_W, pow_add, pow_one, pow_add] at hs; dsimp only [X] at hs ⊢; linear_combination hs
    have hK_k : (1 - q ^ (3 - 2 * ((m + 1 : ℕ) : ℤ)) * W) * qGenTwoKPoch (m + 1) (k + 1) q =
        ((1 - q * W) * (1 - q * X * W) / (1 - q ^ 2 * X * W)) * qGenTwoKPoch (m + 1) k q := by
      rw [div_mul_eq_mul_div]; refine eq_div_of_mul_eq h1q2XW ?_
      have hs := hK_shift_k (m + 1)
      rw [pow_add, pow_add, pow_one] at hs; dsimp only [X] at hs ⊢; linear_combination hs
    have hd1_p := qGen_qPochhammer_even_sq_ne_zero hq1 (m + 1)
    have hd2_p := qGen_qPochhammer_neg_one_sq_ne_zero hq1 (m + 1)
    have hd3_p := qGen_qPochhammer_neg_q_sq_ne_zero hq1 (m + 1)
    let B : ℂ := (1 - q) * q ^ (2 * (m + 1) ^ 2) *
      ((1 - X) ^ 2 / (1 - q ^ (2 * (m + 1) - 1))) *
      (TauCeti.qPochhammer q (q ^ 2) (m + 1) ^ 3 /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) ^ 3 *
          TauCeti.qPochhammer (-1) (q ^ 2) (m + 1) *
          TauCeti.qPochhammer (-q) (q ^ 2) (m + 1))) *
      W * qGenTwoKPoch (m + 1) k q
    have hFn : qGenTwoF (m + 1) k q = B := rfl
    have hFn1 : qGenTwoF (m + 1 + 1) k q =
        (-q * X ^ 3 * (1 - q * X) * (1 - q * X * W) * (1 - q * W / X) /
          ((1 - X) ^ 2 * (1 + X) * (1 + q * X) * (1 - q ^ 2 * X * W))) * B := by
      have hp2 : q ^ (2 * (m + 1 + 1) ^ 2) = q ^ 2 * X ^ 2 * q ^ (2 * (m + 1) ^ 2) := by
        rw [show 2 * (m + 1 + 1) ^ 2 = 2 + 4 * (m + 1) + 2 * (m + 1) ^ 2 by ring,
          pow_add, pow_add, show 4 * (m + 1) = 2 * (m + 1) * 2 by ring, pow_mul]
      have h1_2m1 : 1 - q ^ (2 * (m + 1 + 1) - 1) = 1 - q * X := by
        rw [show 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 by omega, pow_succ']
      have h1_2m2 : 1 - q ^ (2 * (m + 1 + 1)) = 1 - q ^ 2 * X := by
        rw [show 2 * (m + 1 + 1) = 2 + 2 * (m + 1) by omega, pow_add]
      have hp_num : TauCeti.qPochhammer q (q ^ 2) (m + 1 + 1) =
          TauCeti.qPochhammer q (q ^ 2) (m + 1) * (1 - q * X) := by
        rw [TauCeti.qPochhammer_succ, ← pow_mul]
      have hp_den : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1 + 1) =
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) * (1 - q ^ 2 * X) := by
        rw [TauCeti.qPochhammer_succ, ← pow_mul]
      have hp_n1 : TauCeti.qPochhammer (-1) (q ^ 2) (m + 1 + 1) =
          TauCeti.qPochhammer (-1) (q ^ 2) (m + 1) * (1 + X) := by
        rw [TauCeti.qPochhammer_succ, ← pow_mul]; dsimp only [X]; ring
      have hp_nq : TauCeti.qPochhammer (-q) (q ^ 2) (m + 1 + 1) =
          TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) * (1 + q * X) := by
        rw [TauCeti.qPochhammer_succ, ← pow_mul]; dsimp only [X]; ring
      have hcancel :
          ((1 - q * X * W) * (1 - q * W / X) * (1 - q ^ 2 * X) /
            ((1 - q * X) * (1 - q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ))) * (1 - q ^ 2 * X * W))) =
          ((1 - q * X * W) * (1 - q * W / X) * (1 - q ^ 2 * X) /
            ((1 - q * X) * (1 - q ^ (2 * (m + 1) - 1)) * (1 - q ^ 2 * X * W))) * (-X / q) := by
        rw [← h1_prev]
        generalize hX_eq : X = x, hW_eq : W = y at h1qX h1q2XW ⊢
        field_simp [h1m, h1m_prev, h1qX, h1q2XW]
      simp only [qGenTwoF]
      rw [hp2, h1_2m1, h1_2m2, hp_num, hp_den, hp_n1, hp_nq, hK_n, hcancel]
      dsimp only [B, W] at h1q2XW ⊢
      generalize q ^ (2 * k) = y at h1q2XW ⊢
      generalize hX_eq : X = x at hX_ne h1X h1pX h1qX h1pqX h1q2X h1q2XW ⊢
      generalize q ^ (2 * (m + 1) ^ 2) = p0, TauCeti.qPochhammer q (q ^ 2) (m + 1) = pn,
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) = pd1,
        TauCeti.qPochhammer (-1) (q ^ 2) (m + 1) = pd2,
        TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) = pd3, qGenTwoKPoch (m + 1) k q = kp
        at hd1_p hd2_p hd3_p ⊢
      field_simp [hq_ne, hX_ne, h1X, h1pX, h1qX, h1pqX, h1q2X, h1m_prev, h1q2XW,
        hd1_p, hd2_p, hd3_p]
    have hzpow_merge : q ^ (2 * ((m + 1 : ℕ) : ℤ) ^ 2 + 2 * ((m + 1 : ℕ) : ℤ) - 1) =
        q ^ (2 * (m + 1) ^ 2) * (X / q) := by
      dsimp only [X]
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_natCast q (2 * (m + 1) ^ 2),
        ← zpow_natCast q (2 * (m + 1)), ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
      congr 1; push_cast; ring
    have h4m1 : q ^ (4 * (m + 1) + 1) = q * X ^ 2 := by
      rw [pow_succ', show 4 * (m + 1) = 2 * (m + 1) * 2 by ring, pow_mul]
    have h2m1' : q ^ (2 * (m + 1) + 1) = q * X := by rw [pow_succ']
    have hzpow_2m1 : q ^ (2 * ((m + 1 : ℕ) : ℤ) - 1) = q ^ (2 * (m + 1) - 1) := by
      rw [← zpow_natCast q (2 * (m + 1) - 1)]; congr 1; omega
    have h2k4m1 : q ^ (2 * k + 4 * ((m + 1 : ℕ) : ℂ) + 1) = q * X ^ 2 * W := by
      rw [show (2 : ℂ) * k + 4 * ((m + 1 : ℕ) : ℂ) + 1 =
          2 * k + ((4 * (m + 1) + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ hq_ne, Complex.cpow_natCast, h4m1]; dsimp only [W]; ring
    have h2k1_4m1 : q ^ (2 * (k + 1) + 4 * ((m + 1 : ℕ) : ℂ) + 1) = q ^ 3 * X ^ 2 * W := by
      rw [show (2 : ℂ) * (k + 1) + 4 * ((m + 1 : ℕ) : ℂ) + 1 =
          2 * (k + 1) + ((4 * (m + 1) + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ hq_ne, Complex.cpow_natCast, h2k1, h4m1]; dsimp only [W]; ring
    have hGn : qGenTwoG (m + 1) k q =
        ((X * (q * X ^ 2 * W + q * X ^ 2 - q * X - 1) * (1 - q * W / X)) /
          (q * W * (1 - X) ^ 2 * (1 + X) * (1 + q * X))) * B := by
      rw [qGenTwoG_eq_mul_KPoch hq0 hq1 (m + 1) hk, hzpow_merge, h2k4m1, h4m1, h2m1', hzpow_2m1]
      change _ * (1 - q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * W) * _ = _
      rw [hneg_W]
      dsimp only [B, X] at hX_ne h1X h1pX h1pqX ⊢
      generalize q ^ (2 * (m + 1)) = x at hX_ne h1X h1pX h1pqX ⊢
      generalize hW_eq : W = y at hW_ne ⊢
      generalize q ^ (2 * (m + 1) ^ 2) = p0, TauCeti.qPochhammer q (q ^ 2) (m + 1) = pn,
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) = pd1,
        TauCeti.qPochhammer (-1) (q ^ 2) (m + 1) = pd2,
        TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) = pd3, qGenTwoKPoch (m + 1) k q = kp
        at hd1_p hd2_p hd3_p ⊢
      field_simp [hq_ne, hX_ne, h1X, h1pX, h1pqX, h1m_prev, hW_ne, hd1_p, hd2_p, hd3_p]
    have hGn1 : qGenTwoG (m + 1) (k + 1) q =
        ((X * (q ^ 3 * X ^ 2 * W + q * X ^ 2 - q * X - 1) * (1 - q * W) * (1 - q * X * W)) /
          (q * W * (1 - X) ^ 2 * (1 + X) * (1 + q * X) * (1 - q ^ 2 * X * W))) * B := by
      have hshift_arg : q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * q ^ (2 * (k + 1)) =
          q ^ (3 - 2 * ((m + 1 : ℕ) : ℤ)) * W := by
        rw [h2k1]
        calc q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * (W * q ^ 2)
            = (q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * q ^ 2) * W := by ring
          _ = q ^ (3 - 2 * ((m + 1 : ℕ) : ℤ)) * W := by
              rw [← zpow_natCast q 2, ← zpow_add₀ hq_ne]; congr 2; push_cast; ring
      rw [qGenTwoG_eq_mul_KPoch hq0 hq1 (m + 1) hk1, hshift_arg, mul_assoc _ (1 - _ * W),
        hK_k, hzpow_merge, h2k1_4m1, h4m1, h2m1', hzpow_2m1]
      dsimp only [B, X] at hX_ne h1X h1pX h1pqX h1q2XW ⊢
      generalize q ^ (2 * (m + 1)) = x at hX_ne h1X h1pX h1pqX h1q2XW ⊢
      generalize hW_eq : W = y at hW_ne h1q2XW ⊢
      generalize q ^ (2 * (m + 1) ^ 2) = p0, TauCeti.qPochhammer q (q ^ 2) (m + 1) = pn,
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) = pd1,
        TauCeti.qPochhammer (-1) (q ^ 2) (m + 1) = pd2,
        TauCeti.qPochhammer (-q) (q ^ 2) (m + 1) = pd3, qGenTwoKPoch (m + 1) k q = kp
        at hd1_p hd2_p hd3_p ⊢
      field_simp [hq_ne, hX_ne, h1X, h1pX, h1pqX, h1m_prev, hW_ne, h1q2XW, hd1_p, hd2_p, hd3_p]
    rw [hFn1, hFn, hGn1, hGn]
    have hrat :
        -q * X ^ 3 * (1 - q * X) * (1 - q * X * W) * (1 - q * W / X) /
            ((1 - X) ^ 2 * (1 + X) * (1 + q * X) * (1 - q ^ 2 * X * W)) - 1 =
          (X * (q ^ 3 * X ^ 2 * W + q * X ^ 2 - q * X - 1) * (1 - q * W) * (1 - q * X * W)) /
              (q * W * (1 - X) ^ 2 * (1 + X) * (1 + q * X) * (1 - q ^ 2 * X * W)) -
            (X * (q * X ^ 2 * W + q * X ^ 2 - q * X - 1) * (1 - q * W / X)) /
              (q * W * (1 - X) ^ 2 * (1 + X) * (1 + q * X)) := by
      generalize hX_eq : X = x at hX_ne h1X h1pX h1pqX h1q2XW ⊢
      generalize hW_eq : W = y at hW_ne h1q2XW ⊢
      field_simp [hq_ne, hX_ne, hW_ne, h1X, h1pX, h1pqX, h1q2XW]; ring
    generalize hB : B = b
    clear hFn hFn1 hGn hGn1 hB B
    linear_combination b * hrat

/-- `IsWZPair` instance on `ℕ × ℕ` for `(qGenTwoF, qGenTwoG)` when `0 < ‖q‖ < 1`. -/
theorem isWZPair_qGenTwo {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    IsWZPair (fun n k : ℕ ↦ qGenTwoF n (k : ℂ) q) (fun n k : ℕ ↦ qGenTwoG n (k : ℂ) q) := by
  rw [isWZPair_iff]
  intro n k; rw [Nat.cast_add, Nat.cast_one]
  refine qGenTwo_wz_eq hq0 hq1 n ?_
  have h2k : (2 : ℂ) * (k : ℂ) = ((2 * k : ℕ) : ℂ) := by push_cast; ring
  rw [h2k, Complex.cpow_natCast, norm_pow]
  exact pow_le_one₀ hq0.le hq1.le

private lemma norm_qGenTwo_nPoch_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C > 0, ∀ n : ℕ,
      ‖TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) n ^ 3 /
        (TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) n ^ 3 *
          TauCeti.qPochhammer (-1) ((q : ℂ) ^ 2) n *
          TauCeti.qPochhammer (-(q : ℂ)) ((q : ℂ) ^ 2) n)‖ ≤ C := by
  obtain ⟨CN, hCN_pos, hCN⟩ := qGen_norm_qPochhammer_odd_even_cube_le hq0 hq1
  refine ⟨CN, hCN_pos, fun n ↦ ?_⟩
  let qc : ℂ := (q : ℂ)
  have hge : ∀ {a : ℝ}, 0 ≤ a → 1 ≤ ‖TauCeti.qPochhammer (-(a : ℂ)) (qc ^ 2) n‖ := by
    intro a ha; induction n with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ, norm_mul]
      have heq : 1 - (-(a : ℂ)) * (qc ^ 2) ^ m = ((1 + a * (q ^ 2) ^ m : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_nonneg ha (pow_nonneg (sq_nonneg q) m)]
  have h1_ge : 1 ≤ ‖TauCeti.qPochhammer (-1) (qc ^ 2) n‖ := by simpa using hge zero_le_one
  have hq_ge : 1 ≤ ‖TauCeti.qPochhammer (-qc) (qc ^ 2) n‖ := hge hq0.le
  rw [norm_div, norm_mul, norm_mul]
  calc
    ‖TauCeti.qPochhammer qc (qc ^ 2) n ^ 3‖ /
        (‖TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) n ^ 3‖ *
          ‖TauCeti.qPochhammer (-1) (qc ^ 2) n‖ *
          ‖TauCeti.qPochhammer (-qc) (qc ^ 2) n‖)
      ≤ ‖TauCeti.qPochhammer qc (qc ^ 2) n ^ 3‖ /
          (‖TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) n ^ 3‖ * 1 * 1) :=
        div_le_div_of_nonneg_left (norm_nonneg _)
          (mul_pos (mul_pos (norm_pos_iff.mpr (pow_ne_zero 3 (qGen_qPochhammer_even_sq_ne_zero
            (by rw [Complex.norm_of_nonneg hq0.le]; exact hq1) n))) zero_lt_one) zero_lt_one)
          (mul_le_mul (mul_le_mul_of_nonneg_left h1_ge (norm_nonneg _)) hq_ge zero_le_one
            (by positivity))
    _ = ‖TauCeti.qPochhammer qc (qc ^ 2) n ^ 3 /
          TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) n ^ 3‖ := by rw [norm_div]; ring
    _ ≤ CN := hCN n

private lemma norm_qGenTwoKPoch_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖qGenTwoKPoch n k (q : ℂ)‖ ≤ C * B ^ n := by
  let qc : ℂ := (q : ℂ)
  have hqc_ne : qc ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hqc2 : ‖qc ^ 2‖ < 1 := by rw [norm_pow, hqc_norm]; exact hq2_lt
  let C1 : ℝ := (2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf q (q ^ 2)) ^ 2
  let C2 : ℝ := 2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
  let C3 : ℝ := 4 * Real.exp (q ^ 2 / (1 - q ^ 2)) /
    ((1 - q) * q * TauCeti.qPochhammerInf q (q ^ 2))
  let B0 : ℝ := max 1 (2 / ((1 - q) * q ^ 2))
  have hq1_pos : 0 < TauCeti.qPochhammerInf q (q ^ 2) :=
    qGen_qPochhammerInf_real_pos hq0.le (by positivity) hq1 hq2_lt
  have hq2_pos : 0 < TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
    qGen_qPochhammerInf_real_pos (by positivity) (by positivity) hq2_lt hq2_lt
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  refine ⟨C1 * C2 * C3, B0, by positivity, le_max_left _ _, fun n k hk ↦ ?_⟩
  let w : ℂ := qc ^ (2 * k)
  have hw : ‖w‖ ≤ 1 := qGen_norm_qc_cpow_two_mul_le_one hq0 hq1 hk
  have hq1_2n : q ^ (1 + 2 * n) ≤ q := by
    rw [pow_add, pow_one]
    exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
  have hb1 : ‖TauCeti.qPochhammerInf qc (qc ^ 2) /
      TauCeti.qPochhammerInf (qc * w) (qc ^ 2)‖ *
      ‖TauCeti.qPochhammerInf (qc ^ (1 + 2 * n)) (qc ^ 2) /
        TauCeti.qPochhammerInf (qc ^ (1 + 2 * n) * w) (qc ^ 2)‖ ≤ C1 := by
    have h1 : ‖TauCeti.qPochhammerInf qc (qc ^ 2) /
        TauCeti.qPochhammerInf (qc * w) (qc ^ 2)‖ ≤
        2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf q (q ^ 2) :=
      qGen_norm_qPochhammer_pos_k_ratio_le hq0 hq1 hq0.le hq1 (by rw [hqc_norm])
        (by rw [norm_mul, hqc_norm]; exact mul_le_of_le_one_right hq0.le hw)
    have h2 : ‖TauCeti.qPochhammerInf (qc ^ (1 + 2 * n)) (qc ^ 2) /
        TauCeti.qPochhammerInf (qc ^ (1 + 2 * n) * w) (qc ^ 2)‖ ≤
        2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf q (q ^ 2) :=
      qGen_norm_qPochhammer_pos_k_ratio_le hq0 hq1 hq0.le hq1
        (by rw [norm_pow, hqc_norm]; exact hq1_2n)
        (by rw [norm_mul, norm_pow, hqc_norm]
            exact (mul_le_of_le_one_right (by positivity) hw).trans hq1_2n)
    calc _ ≤ (2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf q (q ^ 2)) *
              (2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf q (q ^ 2)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C1 := by dsimp only [C1]; ring
  have hq2_2n : q ^ (2 + 2 * n) ≤ q ^ 2 := by
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)
  have hb2 : ‖TauCeti.qPochhammerInf (qc ^ (2 + 2 * n) * w) (qc ^ 2) /
      TauCeti.qPochhammerInf (qc ^ (2 + 2 * n)) (qc ^ 2)‖ ≤ C2 :=
    qGen_norm_qPochhammer_pos_k_ratio_le hq0 hq1 (by positivity) hq2_lt
      (by rw [norm_mul, norm_pow, hqc_norm]
          exact (mul_le_of_le_one_right (by positivity) hw).trans hq2_2n)
      (by rw [norm_pow, hqc_norm]; exact hq2_2n)
  have hb3 : ‖TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ)) * w) (qc ^ 2) /
      TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ))) (qc ^ 2)‖ ≤ C3 * B0 ^ n := by
    cases n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one, zpow_ofNat]
      have hq3_le : q ^ 3 ≤ q := by nlinarith
      have h0 : ‖TauCeti.qPochhammerInf (qc ^ 3 * w) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ 3) (qc ^ 2)‖ ≤
          2 * Real.exp (q ^ 2 / (1 - q ^ 2)) / TauCeti.qPochhammerInf q (q ^ 2) :=
        qGen_norm_qPochhammer_pos_k_ratio_le hq0 hq1 hq0.le hq1
          (by rw [norm_mul, norm_pow, hqc_norm]
              exact (mul_le_of_le_one_right (by positivity) hw).trans hq3_le)
          (by rw [norm_pow, hqc_norm]; exact hq3_le)
      refine h0.trans (div_le_div₀ (by positivity) ?_ (by positivity) ?_)
      · linarith [Real.exp_pos (q ^ 2 / (1 - q ^ 2))]
      · have hle1 : (1 - q) * q ≤ 1 := by nlinarith
        calc (1 - q) * q * TauCeti.qPochhammerInf q (q ^ 2)
            ≤ 1 * TauCeti.qPochhammerInf q (q ^ 2) :=
              mul_le_mul_of_nonneg_right hle1 hq1_pos.le
          _ = TauCeti.qPochhammerInf q (q ^ 2) := one_mul _
    | succ m =>
      have he : (3 : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) = 1 - 2 * (m : ℤ) := by push_cast; ring
      have hsh : TauCeti.qPochhammerInf (qc ^ (1 - 2 * (m : ℤ))) (qc ^ 2) =
          TauCeti.qPochhammerInf (qc ^ (3 - 2 * (m : ℤ))) (qc ^ 2) *
            (1 - qc ^ (1 - 2 * (m : ℤ))) := by
        rw [TauCeti.qPochhammerInf_eq_mul_shift hqc2, mul_comm]
        congr 2; rw [← zpow_natCast qc 2, ← zpow_add₀ hqc_ne]; congr 1; ring
      have h1m : 1 - q ≤ ‖1 - qc ^ (1 - 2 * (m : ℤ))‖ :=
        qGen_one_sub_le_norm_one_sub_zpow hq0 hq1 (by omega)
      have hneg := qGen_norm_qPochhammer_neg_ratio_le hq0 hq1 m hw
      have hBm : B0 ^ m ≤ B0 ^ (m + 1) :=
        pow_le_pow_right₀ (le_max_left _ _) (Nat.le_succ m)
      rw [he, hsh, ← div_div, norm_div]
      calc ‖TauCeti.qPochhammerInf (qc ^ (1 - 2 * (m : ℤ)) * w) (qc ^ 2) /
              TauCeti.qPochhammerInf (qc ^ (3 - 2 * (m : ℤ))) (qc ^ 2)‖ /
            ‖1 - qc ^ (1 - 2 * (m : ℤ))‖
          ≤ ((4 * Real.exp (q ^ 2 / (1 - q ^ 2)) / (q * TauCeti.qPochhammerInf q (q ^ 2))) *
              B0 ^ m) / (1 - q) :=
            div_le_div₀ (by positivity) hneg h1q_pos h1m
        _ = C3 * B0 ^ m := by
            dsimp only [C3]
            rw [mul_div_right_comm, div_div,
              show q * TauCeti.qPochhammerInf q (q ^ 2) * (1 - q) =
                (1 - q) * q * TauCeti.qPochhammerInf q (q ^ 2) by ring]
        _ ≤ C3 * B0 ^ (m + 1) := mul_le_mul_of_nonneg_left hBm (by positivity)
  have hrew : qGenTwoKPoch n k qc =
      ((TauCeti.qPochhammerInf qc (qc ^ 2) / TauCeti.qPochhammerInf (qc * w) (qc ^ 2)) *
        (TauCeti.qPochhammerInf (qc ^ (1 + 2 * n)) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ (1 + 2 * n) * w) (qc ^ 2))) *
        (TauCeti.qPochhammerInf (qc ^ (2 + 2 * n) * w) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ (2 + 2 * n)) (qc ^ 2)) *
        (TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ)) * w) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ))) (qc ^ 2)) := by
    rw [qGenTwoKPoch]
    dsimp only [w]
    rw [div_eq_mul_inv (_ * _), mul_inv, inv_div, inv_div]
    ring
  rw [hrew, norm_mul, norm_mul, norm_mul]
  calc
    (‖TauCeti.qPochhammerInf qc (qc ^ 2) / TauCeti.qPochhammerInf (qc * w) (qc ^ 2)‖ *
        ‖TauCeti.qPochhammerInf (qc ^ (1 + 2 * n)) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ (1 + 2 * n) * w) (qc ^ 2)‖) *
        ‖TauCeti.qPochhammerInf (qc ^ (2 + 2 * n) * w) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ (2 + 2 * n)) (qc ^ 2)‖ *
        ‖TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ)) * w) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ))) (qc ^ 2)‖
      ≤ C1 * C2 * (C3 * B0 ^ n) :=
        mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)) hb3 (norm_nonneg _)
          (by positivity)
    _ = (C1 * C2 * C3) * B0 ^ n := by ring

private lemma norm_qGenTwoF_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖qGenTwoF n k (q : ℂ)‖ ≤ C * B ^ n * q ^ (2 * n ^ 2) := by
  let qc : ℂ := (q : ℂ)
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  obtain ⟨CN, hCN_pos, hCN⟩ := norm_qGenTwo_nPoch_le hq0 hq1
  obtain ⟨CK, B0, hCK_pos, hB0, hCK⟩ := norm_qGenTwoKPoch_le hq0 hq1
  refine ⟨4 * CN * CK, B0, by positivity, hB0, fun n k hk ↦ ?_⟩
  cases n with
  | zero => rw [qGenTwoF_zero_left, norm_zero]; positivity
  | succ m =>
    have hw : ‖qc ^ (2 * k)‖ ≤ 1 := qGen_norm_qc_cpow_two_mul_le_one hq0 hq1 hk
    have h1q_norm : ‖1 - qc‖ = 1 - q := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.mpr hq1).le]
    have hnum_le : ‖1 - qc ^ (2 * (m + 1))‖ ^ 2 ≤ 4 := by
      have h1 : ‖1 - qc ^ (2 * (m + 1))‖ ≤ 2 := by
        calc ‖1 - qc ^ (2 * (m + 1))‖ ≤ ‖(1 : ℂ)‖ + ‖qc ^ (2 * (m + 1))‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              rw [norm_one, norm_pow, hqc_norm]
              linarith [pow_le_one₀ hq0.le hq1.le (n := 2 * (m + 1))]
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (1 - qc ^ (2 * (m + 1)))]
    have hden_ge : 1 - q ≤ ‖1 - qc ^ ((2 * (m + 1) - 1 : ℕ) : ℤ)‖ :=
      qGen_one_sub_le_norm_one_sub_zpow hq0 hq1 (by omega)
    rw [zpow_natCast] at hden_ge
    have hpre : ‖(1 - qc) * qc ^ (2 * (m + 1) ^ 2) *
        ((1 - qc ^ (2 * (m + 1))) ^ 2 / (1 - qc ^ (2 * (m + 1) - 1)))‖ ≤
        4 * q ^ (2 * (m + 1) ^ 2) := by
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, hqc_norm, h1q_norm]
      calc (1 - q) * q ^ (2 * (m + 1) ^ 2) *
            (‖1 - qc ^ (2 * (m + 1))‖ ^ 2 / ‖1 - qc ^ (2 * (m + 1) - 1)‖)
          ≤ (1 - q) * q ^ (2 * (m + 1) ^ 2) * (4 / (1 - q)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hnum_le (sub_pos.mpr hq1) hden_ge) (by positivity)
        _ = 4 * q ^ (2 * (m + 1) ^ 2) := by field_simp [(sub_pos.mpr hq1).ne']
    simp only [qGenTwoF]
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ (4 * q ^ (2 * (m + 1) ^ 2)) * CN * 1 * (CK * B0 ^ (m + 1)) :=
          mul_le_mul (mul_le_mul (mul_le_mul hpre (hCN (m + 1)) (norm_nonneg _) (by positivity))
            hw (norm_nonneg _) (by positivity)) (hCK (m + 1) hk) (norm_nonneg _) (by positivity)
      _ = (4 * CN * CK) * B0 ^ (m + 1) * q ^ (2 * (m + 1) ^ 2) := by ring

private lemma norm_qGenTwoG_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖qGenTwoG n k (q : ℂ)‖ ≤ C * B ^ n * q ^ (2 * n ^ 2) := by
  let qc : ℂ := (q : ℂ)
  have hqc_ne : qc ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  obtain ⟨CN, hCN_pos, hCN⟩ := norm_qGenTwo_nPoch_le hq0 hq1
  obtain ⟨CK, B0, hCK_pos, hB0, hCK⟩ := norm_qGenTwoKPoch_le hq0 hq1
  refine ⟨(8 / q) * CN * CK, B0, by positivity, hB0, fun n k hk ↦ ?_⟩
  have hw : ‖qc ^ (2 * k)‖ ≤ 1 := qGen_norm_qc_cpow_two_mul_le_one hq0 hq1 hk
  have h1q_norm : ‖1 - qc‖ = 1 - q := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr hq1).le]
  have hnum_le : ‖qc ^ (2 * k + 4 * n + 1) + qc ^ (4 * n + 1) - qc ^ (2 * n + 1) - 1‖ ≤ 4 := by
    have hk4 : ‖qc ^ (2 * k + 4 * n + 1)‖ ≤ 1 := by
      rw [show (2 : ℂ) * k + 4 * (n : ℂ) + 1 = 2 * k + ((4 * n + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ hqc_ne, Complex.cpow_natCast, norm_mul, norm_pow, hqc_norm]
      exact (mul_le_of_le_one_left (by positivity) hw).trans
        (pow_le_one₀ hq0.le hq1.le)
    have h4n : ‖qc ^ (4 * n + 1)‖ ≤ 1 := by
      rw [norm_pow, hqc_norm]; exact pow_le_one₀ hq0.le hq1.le
    have h2n : ‖qc ^ (2 * n + 1)‖ ≤ 1 := by
      rw [norm_pow, hqc_norm]; exact pow_le_one₀ hq0.le hq1.le
    calc ‖qc ^ (2 * k + 4 * n + 1) + qc ^ (4 * n + 1) - qc ^ (2 * n + 1) - 1‖
        ≤ ‖qc ^ (2 * k + 4 * n + 1) + qc ^ (4 * n + 1) - qc ^ (2 * n + 1)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ ‖qc ^ (2 * k + 4 * n + 1) + qc ^ (4 * n + 1)‖ + ‖qc ^ (2 * n + 1)‖ + 1 := by
          rw [norm_one]; linarith [norm_sub_le (qc ^ (2 * k + 4 * n + 1) + qc ^ (4 * n + 1))
            (qc ^ (2 * n + 1))]
      _ ≤ 1 + 1 + 1 + 1 := by
          linarith [norm_add_le (qc ^ (2 * k + 4 * n + 1)) (qc ^ (4 * n + 1)), hk4, h4n, h2n]
      _ = 4 := by norm_num
  have hden1 : 1 - q ≤ ‖1 - qc ^ (2 * (n : ℤ) - 1)‖ :=
    qGen_one_sub_le_norm_one_sub_zpow hq0 hq1 (by omega)
  have hden2 : 1 ≤ ‖1 + qc ^ (2 * n)‖ := by
    have heq : 1 + qc ^ (2 * n) = ((1 + q ^ (2 * n) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [pow_nonneg hq0.le (2 * n)]
  have hden3 : 1 ≤ ‖1 + qc ^ (2 * n + 1)‖ := by
    have heq : 1 + qc ^ (2 * n + 1) = ((1 + q ^ (2 * n + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [pow_nonneg hq0.le (2 * n + 1)]
  have hq_exp : q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) *
      ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ ≤ (2 / q) * q ^ (2 * n ^ 2) := by
    have htri : ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ ≤ 1 + q ^ (1 - 2 * (n : ℤ)) := by
      calc ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖
          ≤ ‖(1 : ℂ)‖ + ‖qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ := norm_sub_le _ _
        _ ≤ 1 + q ^ (1 - 2 * (n : ℤ)) := by
            rw [norm_one, norm_mul, norm_zpow, hqc_norm]
            linarith [mul_le_of_le_one_right (zpow_nonneg hq0.le (1 - 2 * (n : ℤ))) hw]
    have h1 : q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) ≤ q ^ (2 * n ^ 2) / q := by
      rw [← zpow_natCast q (2 * n ^ 2), div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hq0.ne']
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by push_cast; omega)
    have h2 : q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) * q ^ (1 - 2 * (n : ℤ)) ≤
        q ^ (2 * n ^ 2) / q := by
      rw [← zpow_add₀ hq0.ne', ← zpow_natCast q (2 * n ^ 2), div_eq_mul_inv, ← zpow_neg_one,
        ← zpow_add₀ hq0.ne']
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by push_cast; omega)
    calc q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) *
          ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖
        ≤ q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) * (1 + q ^ (1 - 2 * (n : ℤ))) :=
          mul_le_mul_of_nonneg_left htri (zpow_nonneg hq0.le _)
      _ = q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) +
            q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) * q ^ (1 - 2 * (n : ℤ)) := by ring
      _ ≤ q ^ (2 * n ^ 2) / q + q ^ (2 * n ^ 2) / q := add_le_add h1 h2
      _ = (2 / q) * q ^ (2 * n ^ 2) := by ring
  rw [qGenTwoG_eq_mul_KPoch (by rwa [hqc_norm]) (by rwa [hqc_norm]) n hw,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_zpow,
    hqc_norm, h1q_norm]
  have hpre :
      (1 - q) * q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) *
        (‖qc ^ (2 * k + 4 * n + 1) + qc ^ (4 * n + 1) - qc ^ (2 * n + 1) - 1‖ /
          (‖1 - qc ^ (2 * (n : ℤ) - 1)‖ * ‖1 + qc ^ (2 * n)‖ * ‖1 + qc ^ (2 * n + 1)‖)) *
        ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ ≤ (8 / q) * q ^ (2 * n ^ 2) := by
    have hden_tot : (1 - q) * 1 * 1 ≤
        ‖1 - qc ^ (2 * (n : ℤ) - 1)‖ * ‖1 + qc ^ (2 * n)‖ * ‖1 + qc ^ (2 * n + 1)‖ :=
      mul_le_mul (mul_le_mul hden1 hden2 zero_le_one (by positivity)) hden3 zero_le_one
        (by positivity)
    have h1q_pos : 0 < (1 - q) * 1 * 1 := by linarith
    calc _ ≤ (1 - q) * q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) * (4 / ((1 - q) * 1 * 1)) *
            ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hnum_le h1q_pos hden_tot) (by positivity))
            (norm_nonneg _)
      _ = 4 * (q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) *
            ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖) := by
          field_simp [(sub_pos.mpr hq1).ne']
      _ ≤ 4 * ((2 / q) * q ^ (2 * n ^ 2)) := mul_le_mul_of_nonneg_left hq_exp (by norm_num)
      _ = (8 / q) * q ^ (2 * n ^ 2) := by ring
  calc
    (1 - q) * q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) *
        (‖qc ^ (2 * k + 4 * n + 1) + qc ^ (4 * n + 1) - qc ^ (2 * n + 1) - 1‖ /
          (‖1 - qc ^ (2 * (n : ℤ) - 1)‖ * ‖1 + qc ^ (2 * n)‖ * ‖1 + qc ^ (2 * n + 1)‖)) *
        ‖TauCeti.qPochhammer qc (qc ^ 2) n ^ 3 /
          (TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) n ^ 3 *
            TauCeti.qPochhammer (-1) (qc ^ 2) n *
            TauCeti.qPochhammer (-qc) (qc ^ 2) n)‖ *
        ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ * ‖qGenTwoKPoch n k qc‖
      = ((1 - q) * q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) *
          (‖qc ^ (2 * k + 4 * n + 1) + qc ^ (4 * n + 1) - qc ^ (2 * n + 1) - 1‖ /
            (‖1 - qc ^ (2 * (n : ℤ) - 1)‖ * ‖1 + qc ^ (2 * n)‖ * ‖1 + qc ^ (2 * n + 1)‖)) *
          ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖) *
        ‖TauCeti.qPochhammer qc (qc ^ 2) n ^ 3 /
          (TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) n ^ 3 *
            TauCeti.qPochhammer (-1) (qc ^ 2) n *
            TauCeti.qPochhammer (-qc) (qc ^ 2) n)‖ * ‖qGenTwoKPoch n k qc‖ := by ring
    _ ≤ ((8 / q) * q ^ (2 * n ^ 2)) * CN * (CK * B0 ^ n) :=
        mul_le_mul (mul_le_mul hpre (hCN n) (norm_nonneg _) (by positivity)) (hCK n hk)
          (norm_nonneg _) (by positivity)
    _ = ((8 / q) * CN * CK) * B0 ^ n * q ^ (2 * n ^ 2) := by ring

/-- Row-wise vanishing `qGenTwoF N k q → 0` as `N → ∞` for `q : ℝ` with `0 < q < 1` and
`0 ≤ k.re`. -/
theorem tendsto_qGenTwoF_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℂ} (hk : 0 ≤ k.re) :
    Tendsto (fun N : ℕ ↦ qGenTwoF N k (q : ℂ)) atTop (nhds 0) := by
  obtain ⟨C, B, hC, hB, hbound⟩ := norm_qGenTwoF_le hq0 hq1
  refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ hbound N hk) ?_
  simpa [mul_assoc] using (tendsto_const_nhds (x := C)).mul
    (qGen_tendsto_pow_mul_rpow_sq_zero (by norm_num : 0 < 2) hq0 hq1 (zero_le_one.trans hB))

private lemma differentiableOn_qGenTwoG_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    DifferentiableOn ℂ (fun k : ℂ ↦ qGenTwoG n k (q : ℂ)) {k : ℂ | 0 ≤ k.re} := by
  let qc : ℂ := (q : ℂ)
  have hqc_ne : qc ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  have hq2 : ‖qc ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one (by rwa [hqc_norm])
  have hw : Differentiable ℂ (fun k : ℂ ↦ qc ^ (2 * k)) := by
    have hfun : (fun k : ℂ ↦ qc ^ (2 * k)) =
        fun k ↦ Complex.exp (Complex.log qc * (2 * k)) :=
      funext fun k ↦ Complex.cpow_def_of_ne_zero hqc_ne (2 * k)
    rw [hfun]
    exact ((differentiable_id.const_mul (2 : ℂ)).const_mul (Complex.log qc)).cexp
  have hinf : ∀ a : ℂ, DifferentiableOn ℂ
      (fun k : ℂ ↦ TauCeti.qPochhammerInf (a * qc ^ (2 * k)) (qc ^ 2)) {k : ℂ | 0 ≤ k.re} :=
    fun a ↦
      ((TauCeti.differentiable_qPochhammerInf_left hq2).comp (hw.const_mul a)).differentiableOn
  have hpow_k : DifferentiableOn ℂ (fun k : ℂ ↦ qc ^ (2 * k + 4 * (n : ℂ) + 1))
      {k : ℂ | 0 ≤ k.re} := by
    have hfun : (fun k : ℂ ↦ qc ^ (2 * k + 4 * (n : ℂ) + 1)) =
        fun k ↦ qc ^ (2 * k) * qc ^ (4 * n + 1) := funext fun k ↦ by
      rw [show (2 : ℂ) * k + 4 * (n : ℂ) + 1 = 2 * k + ((4 * n + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ hqc_ne, Complex.cpow_natCast]
    rw [hfun]; exact hw.differentiableOn.mul (differentiableOn_const _)
  have hrat : DifferentiableOn ℂ (fun k : ℂ ↦
      (qc ^ (2 * k + 4 * (n : ℂ) + 1) + qc ^ (4 * n + 1) - qc ^ (2 * n + 1) - 1) /
        ((1 - qc ^ (2 * (n : ℤ) - 1)) * (1 + qc ^ (2 * n)) * (1 + qc ^ (2 * n + 1))))
      {k : ℂ | 0 ≤ k.re} :=
    (((hpow_k.add (differentiableOn_const _)).sub (differentiableOn_const _)).sub
      (differentiableOn_const _)).div_const _
  have hnum : DifferentiableOn ℂ (fun k : ℂ ↦
      TauCeti.qPochhammerInf qc (qc ^ 2) * TauCeti.qPochhammerInf (qc ^ (1 + 2 * n)) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (2 + 2 * n) * qc ^ (2 * k)) (qc ^ 2)) {k : ℂ | 0 ≤ k.re} :=
    ((differentiableOn_const _).mul (hinf _)).mul (hinf _)
  have hden : DifferentiableOn ℂ (fun k : ℂ ↦
      TauCeti.qPochhammerInf (qc * qc ^ (2 * k)) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (1 + 2 * n) * qc ^ (2 * k)) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ))) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (2 + 2 * n)) (qc ^ 2)) {k : ℂ | 0 ≤ k.re} :=
    ((((hinf qc).mul (hinf _)).mul (differentiableOn_const _)).mul (differentiableOn_const _))
  have hdiv : DifferentiableOn ℂ (fun k : ℂ ↦
      (TauCeti.qPochhammerInf qc (qc ^ 2) * TauCeti.qPochhammerInf (qc ^ (1 + 2 * n)) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (2 + 2 * n) * qc ^ (2 * k)) (qc ^ 2)) /
      (TauCeti.qPochhammerInf (qc * qc ^ (2 * k)) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (1 + 2 * n) * qc ^ (2 * k)) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ))) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (2 + 2 * n)) (qc ^ 2))) {k : ℂ | 0 ≤ k.re} := by
    refine hnum.div hden fun k hk ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 ?_
      rw [norm_mul, hqc_norm]; nlinarith [qGen_norm_qc_cpow_two_mul_le_one hq0 hq1 hk]
    · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 ?_
      rw [norm_mul, norm_pow, hqc_norm]
      exact (mul_le_of_le_one_right (by positivity)
        (qGen_norm_qc_cpow_two_mul_le_one hq0 hq1 hk)).trans_lt (pow_lt_one₀ hq0.le hq1 (by omega))
    · rw [show (3 - 2 * (n : ℤ)) = 2 * (1 - (n : ℤ)) + 1 by ring]
      exact qGen_qPochhammerInf_odd_zpow_ne_zero (by rwa [hqc_norm]) (by rwa [hqc_norm])
        (1 - (n : ℤ))
    · exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_pow, hqc_norm]; exact pow_lt_one₀ hq0.le hq1 (by omega))
  exact (((differentiableOn_const _).mul hrat).mul (differentiableOn_const _)).mul hdiv

/-- Carlson specialization of `qGenTwoG` at `k = 0` for `q : ℝ` with `0 < q < 1`. -/
theorem hasSum_qGenTwoG_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ qGenTwoG n 0 (q : ℂ)) (qGenTwoG 0 (1 / 2) (q : ℂ)) := by
  let qc : ℂ := (q : ℂ)
  have hqc0 : 0 < ‖qc‖ := by rw [Complex.norm_of_nonneg hq0.le]; exact hq0
  have hqc1 : ‖qc‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  obtain ⟨C, B, hC, hB, hG_bound⟩ := norm_qGenTwoG_le hq0 hq1
  refine hasSum_G_zero_eq_G_zero_one_half_of_wz
    (fun n k hk ↦ qGenTwo_wz_eq hqc0 hqc1 n (qGen_norm_qc_cpow_two_mul_le_one hq0 hq1 hk))
    (fun _ ↦ qGenTwoF_zero_left _ _)
    (fun hk ↦ tendsto_qGenTwoF_atTop hq0 hq1 hk)
    (M := fun n : ℕ ↦ C * (B ^ n * q ^ (2 * n ^ 2)))
    ((qGen_summable_pow_mul_rpow_sq (by norm_num : 0 < 2) hq0 hq1
      (zero_le_one.trans hB)).mul_left C)
    (fun n k hk ↦ by simpa [mul_assoc] using hG_bound n hk)
    (fun n ↦ (differentiableOn_qGenTwoG_real hq0 hq1 n).mono fun _ (hk : 0 < _) ↦ le_of_lt hk)
    (fun n ↦ (differentiableOn_qGenTwoG_real hq0 hq1 n).continuousOn)
    (fun n ↦ qGenTwoG_succ_one_half hqc0 hqc1 n)

private lemma qGenTwoG_zero_eq_qGenTwoTerm {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) :
    qGenTwoG n 0 q = qGenTwoTerm n q := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have h1m : 1 - q ^ (2 * (n : ℤ) - 1) ≠ 0 := by
    rw [show (2 * (n : ℤ) - 1) = 2 * ((n : ℤ) - 1) + 1 by ring]
    exact qGen_one_sub_odd_zpow_ne_zero hq0 hq1 ((n : ℤ) - 1)
  have h1p1 : 1 + q ^ (2 * n) ≠ 0 := by
    rcases n with _ | m
    · norm_num
    · exact qGen_one_add_pow_ne_zero hq1 (by omega)
  have h1p2 : 1 + q ^ (1 + 2 * n) ≠ 0 := qGen_one_add_pow_ne_zero hq1 (by omega)
  have hp2 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := qGen_qPochhammer_even_sq_ne_zero hq1 n
  have hpn1 : TauCeti.qPochhammer (-1) (q ^ 2) n ≠ 0 := qGen_qPochhammer_neg_one_sq_ne_zero hq1 n
  have hpnq : TauCeti.qPochhammer (-q) (q ^ 2) n ≠ 0 := qGen_qPochhammer_neg_q_sq_ne_zero hq1 n
  have hinf3 : TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) ≠ 0 := by
    rw [show (3 - 2 * (n : ℤ)) = 2 * (1 - (n : ℤ)) + 1 by ring]
    exact qGen_qPochhammerInf_odd_zpow_ne_zero hq0 hq1 (1 - (n : ℤ))
  have hsh : TauCeti.qPochhammerInf (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) =
      (1 - q ^ (1 - 2 * (n : ℤ))) *
        TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2]
    congr 2; rw [← zpow_natCast q 2, ← zpow_add₀ hq_ne]; congr 1; ring
  have hPinv := eq_div_of_mul_eq h1m (qGen_qPochhammer_inv_mul_one_sub hq_ne n)
  have hexp_rel : (1 - q) * q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) *
      (1 - q ^ (1 - 2 * (n : ℤ))) =
      q ^ (2 * n ^ 2) * (q - q ^ (2 * n)) * (-(1 - q) / q) := by
    have h1 : q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) * q ^ (1 - 2 * (n : ℤ)) =
        q ^ (2 * n ^ 2) := by
      rw [← zpow_add₀ hq_ne, ← zpow_natCast q (2 * n ^ 2)]; congr 1; push_cast; ring
    have h2 : q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) =
        q ^ (2 * n ^ 2) * q ^ (2 * n) / q := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_natCast q (2 * n ^ 2),
        ← zpow_natCast q (2 * n), ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]; congr 1
    calc (1 - q) * q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) * (1 - q ^ (1 - 2 * (n : ℤ)))
        = (1 - q) * (q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) -
            q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) * q ^ (1 - 2 * (n : ℤ))) := by ring
      _ = (1 - q) * (q ^ (2 * n ^ 2) * q ^ (2 * n) / q - q ^ (2 * n ^ 2)) := by rw [h1, h2]
      _ = q ^ (2 * n ^ 2) * (q - q ^ (2 * n)) * (-(1 - q) / q) := by field_simp [hq_ne]; ring
  have h4n1 : q ^ (4 * n + 1) = q ^ (1 + 4 * n) := by congr 1; ring
  have h2n1 : q ^ (2 * n + 1) = q ^ (1 + 2 * n) := by congr 1; ring
  have h4n1_c : q ^ ((4 * (n : ℂ) + 1 : ℂ)) = q ^ (1 + 4 * n) := by
    rw [show (4 * (n : ℂ) + 1 : ℂ) = ((1 + 4 * n : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
  rw [qGenTwoG, qGenTwoTerm, hPinv]
  simp only [mul_zero, zero_add, Complex.cpow_zero, mul_one, hsh, h4n1, h4n1_c, h2n1]
  have hinf_cancel :
      (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ (1 + 2 * n)) (q ^ 2) *
          ((1 - q ^ (1 - 2 * (n : ℤ))) *
            TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2)) *
          TauCeti.qPochhammerInf (q ^ (2 + 2 * n)) (q ^ 2)) /
        (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ (1 + 2 * n)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 + 2 * n)) (q ^ 2)) =
      1 - q ^ (1 - 2 * (n : ℤ)) := by
    have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq1
    have h12_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := q ^ (1 + 2 * n)) hq2
      (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by omega))
    have h22_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := q ^ (2 + 2 * n)) hq2
      (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by omega))
    field_simp [hq_inf, h12_inf, hinf3, h22_inf]
  rw [hinf_cancel]
  calc
    (1 - q) * q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) *
        ((q ^ (1 + 4 * n) + q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
          ((1 - q ^ (2 * (n : ℤ) - 1)) * (1 + q ^ (2 * n)) * (1 + q ^ (1 + 2 * n)))) *
        (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (-1) (q ^ 2) n * TauCeti.qPochhammer (-q) (q ^ 2) n)) *
        (1 - q ^ (1 - 2 * (n : ℤ)))
      = ((1 - q) * q ^ (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 1) * (1 - q ^ (1 - 2 * (n : ℤ)))) *
          ((2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
            ((1 - q ^ (2 * (n : ℤ) - 1)) * (1 + q ^ (2 * n)) * (1 + q ^ (1 + 2 * n)))) *
          (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
              TauCeti.qPochhammer (-1) (q ^ 2) n * TauCeti.qPochhammer (-q) (q ^ 2) n)) := by ring
    _ = (q ^ (2 * n ^ 2) * (q - q ^ (2 * n)) * (-(1 - q) / q)) *
          ((2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
            ((1 - q ^ (2 * (n : ℤ) - 1)) * (1 + q ^ (2 * n)) * (1 + q ^ (1 + 2 * n)))) *
          (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
              TauCeti.qPochhammer (-1) (q ^ 2) n * TauCeti.qPochhammer (-q) (q ^ 2) n)) := by
        rw [hexp_rel]
    _ = q ^ (2 * n ^ 2) *
          ((q - q ^ (2 * n)) * (2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
            ((1 + q ^ (2 * n)) * (1 + q ^ (1 + 2 * n)))) *
          ((-(1 - q) / q * TauCeti.qPochhammer q (q ^ 2) n / (1 - q ^ (2 * (n : ℤ) - 1))) *
            TauCeti.qPochhammer q (q ^ 2) n ^ 2 /
            (TauCeti.qPochhammer (-1) (q ^ 2) n * TauCeti.qPochhammer (-q) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3)) := by
        field_simp [hq_ne, h1m, h1p1, h1p2, hp2, hpn1, hpnq]

private lemma differentiableOn_tsum_qGenTwoTerm :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, qGenTwoTerm n q)
      {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} ∧
      ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 → Summable (fun n : ℕ ↦ qGenTwoTerm n q) := by
  have hsimp : ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 → ∀ n : ℕ,
      q * qGenTwoTerm n q =
        -(1 - q) * (q - q ^ (2 * n)) * q ^ (2 * n ^ 2) *
          ((2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
            ((1 - q ^ (2 * (n : ℤ) - 1)) * (1 + q ^ (2 * n)) * (1 + q ^ (1 + 2 * n)))) *
          (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
            (TauCeti.qPochhammer (-1) (q ^ 2) n * TauCeti.qPochhammer (-q) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3)) := by
    intro q hq0 hq1 n
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
    have h1m : 1 - q ^ (2 * (n : ℤ) - 1) ≠ 0 := by
      rw [show (2 * (n : ℤ) - 1) = 2 * ((n : ℤ) - 1) + 1 by ring]
      exact qGen_one_sub_odd_zpow_ne_zero hq0 hq1 ((n : ℤ) - 1)
    have h1p1 : 1 + q ^ (2 * n) ≠ 0 := by
      rcases n with _ | m
      · norm_num
      · exact qGen_one_add_pow_ne_zero hq1 (by omega)
    have h1p2 : 1 + q ^ (1 + 2 * n) ≠ 0 := qGen_one_add_pow_ne_zero hq1 (by omega)
    have hp2 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := qGen_qPochhammer_even_sq_ne_zero hq1 n
    have hpn1 : TauCeti.qPochhammer (-1) (q ^ 2) n ≠ 0 := qGen_qPochhammer_neg_one_sq_ne_zero hq1 n
    have hpnq : TauCeti.qPochhammer (-q) (q ^ 2) n ≠ 0 := qGen_qPochhammer_neg_q_sq_ne_zero hq1 n
    rw [qGenTwoTerm, eq_div_of_mul_eq h1m (qGen_qPochhammer_inv_mul_one_sub hq_ne n)]
    field_simp [hq_ne, h1m, h1p1, h1p2, hp2, hpn1, hpnq]
  let g : ℕ → ℂ → ℂ := fun n q ↦
    -(1 - q) * (q - q ^ (2 * n)) * q ^ (2 * n ^ 2) *
      ((2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
        ((1 - q ^ (2 * (n : ℤ) - 1)) * (1 + q ^ (2 * n)) * (1 + q ^ (1 + 2 * n)))) *
      (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
        (TauCeti.qPochhammer (-1) (q ^ 2) n * TauCeti.qPochhammer (-q) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3))
  have hg_diff : ∀ n : ℕ, DifferentiableOn ℂ (g n) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
    intro n
    let U : Set ℂ := {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}
    have hp1 := (qGen_differentiableOn_qPochhammer (U := U) differentiableOn_id
      (differentiableOn_id.pow 2) n).pow 3
    have hp2 := (qGen_differentiableOn_qPochhammer (U := U)
      (differentiableOn_id.pow 2) (differentiableOn_id.pow 2) n).pow 3
    have hpn1 := qGen_differentiableOn_qPochhammer (U := U)
      (differentiableOn_const (-1)) (differentiableOn_id.pow 2) n
    have hpnq := qGen_differentiableOn_qPochhammer (U := U) differentiableOn_id.neg
      (differentiableOn_id.pow 2) n
    have hzpow : DifferentiableOn ℂ (fun q : ℂ ↦ 1 - q ^ (2 * (n : ℤ) - 1)) U :=
      (differentiableOn_const 1).sub
        (differentiableOn_id.zpow (Or.inl fun _ (hq : _ ∈ U) ↦ norm_pos_iff.mp hq.1))
    refine ((((((differentiableOn_const 1).sub differentiableOn_id).neg).mul
        (differentiableOn_id.sub (differentiableOn_id.pow (2 * n)))).mul
        (differentiableOn_id.pow (2 * n ^ 2))).mul ?_).mul
      (hp1.div ((hpn1.mul hpnq).mul hp2) fun _ hq ↦
        mul_ne_zero (mul_ne_zero (qGen_qPochhammer_neg_one_sq_ne_zero hq.2 n)
          (qGen_qPochhammer_neg_q_sq_ne_zero hq.2 n))
          (pow_ne_zero 3 (qGen_qPochhammer_even_sq_ne_zero hq.2 n)))
    refine DifferentiableOn.div ?_
      ((hzpow.mul ((differentiableOn_const 1).add (differentiableOn_id.pow (2 * n)))).mul
        ((differentiableOn_const 1).add (differentiableOn_id.pow (1 + 2 * n))))
      fun _ hq ↦ mul_ne_zero (mul_ne_zero (by
        rw [show (2 * (n : ℤ) - 1) = 2 * ((n : ℤ) - 1) + 1 by ring]
        exact qGen_one_sub_odd_zpow_ne_zero hq.1 hq.2 ((n : ℤ) - 1))
        (Nat.casesOn n (by norm_num) fun m ↦ qGen_one_add_pow_ne_zero hq.2 (by omega)))
        (qGen_one_add_pow_ne_zero hq.2 (by omega))
    exact (((differentiableOn_const 2).mul (differentiableOn_id.pow (1 + 4 * n))).sub
      (differentiableOn_id.pow (1 + 2 * n))).sub (differentiableOn_const 1)
  have hg_bound : ∀ {r : ℝ}, 0 < r → r < 1 →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ (n : ℕ) {q : ℂ}, 0 < ‖q‖ → ‖q‖ ≤ r → ‖g n q‖ ≤ M n := by
    intro r hr0 hr1
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hr2_norm : ‖r ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hr2
    have hden_r2 : 0 < TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) :=
      qGen_qPochhammerInf_real_pos (by positivity) (by positivity) hr2 hr2
    have hden_r1 : 0 < TauCeti.qPochhammerInf r (r ^ 2) :=
      qGen_qPochhammerInf_real_pos hr0.le (by positivity) hr1 hr2
    let C : ℝ := 4 * (4 / ((1 - r) ^ 3)) *
      (Real.exp (r / (1 - r ^ 2)) ^ 3 /
        (TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ^ 4 * TauCeti.qPochhammerInf r (r ^ 2)))
    refine ⟨fun n ↦ C * ((1 : ℝ) ^ n * r ^ (2 * n ^ 2)),
      (qGen_summable_pow_mul_rpow_sq (by norm_num : 0 < 2) hr0 hr1 zero_le_one).mul_left C,
      fun n q hq0 hqr ↦ ?_⟩
    have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hqr hr1
    have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
    have hnum_p : ‖TauCeti.qPochhammer q (q ^ 2) n‖ ≤ Real.exp (r / (1 - r ^ 2)) :=
      (QCalculus.norm_qPochhammer_le_exp q hq2 n).trans
        (Real.exp_le_exp.mpr (div_le_div₀ (by positivity) hqr (sub_pos.mpr hr2)
          (by rw [norm_pow]; nlinarith [norm_nonneg q])))
    have hden_le : ∀ {m : ℕ} {r₀ : ℝ} {a : ℂ}, 0 ≤ r₀ → r₀ < 1 →
        (∀ j : ℕ, 1 - r₀ * (r ^ 2) ^ j ≤ ‖1 - a * (q ^ 2) ^ j‖) →
        TauCeti.qPochhammerInf r₀ (r ^ 2) ≤ ‖TauCeti.qPochhammer a (q ^ 2) m‖ := by
      intro m r₀ a hr₀_nn hr₀ hterm
      have hinf_eq := TauCeti.qPochhammerInf_eq_qPochhammer_mul hr2_norm r₀ m
      have htail : TauCeti.qPochhammerInf (r₀ * (r ^ 2) ^ m) (r ^ 2) ≤ 1 := by
        refine le_of_tendsto' (TauCeti.tendsto_qPochhammer hr2_norm _) fun l ↦ ?_
        rw [TauCeti.qPochhammer_def]
        refine Finset.prod_le_one₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
        · have hle : r₀ * (r ^ 2) ^ m * (r ^ 2) ^ j ≤ 1 := by
            calc r₀ * (r ^ 2) ^ m * (r ^ 2) ^ j ≤ 1 * 1 * 1 :=
                  mul_le_mul (mul_le_mul hr₀.le (pow_le_one₀ (by positivity) hr2.le)
                    (by positivity) zero_le_one) (pow_le_one₀ (by positivity) hr2.le)
                    (by positivity) (by positivity)
              _ = 1 := by norm_num
          linarith
        · have hpos : 0 ≤ r₀ * (r ^ 2) ^ m * (r ^ 2) ^ j := by positivity
          linarith
      have hfin_nonneg : 0 ≤ TauCeti.qPochhammer r₀ (r ^ 2) m :=
        (TauCeti.qPochhammer_pos hr₀ (by positivity) hr2.le m).le
      have hfin_le : TauCeti.qPochhammer r₀ (r ^ 2) m ≤ ‖TauCeti.qPochhammer a (q ^ 2) m‖ := by
        rw [TauCeti.qPochhammer_def, qGen_norm_qPochhammer_eq_prod]
        refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ hterm j)
        have hle : r₀ * (r ^ 2) ^ j ≤ 1 := by
          calc r₀ * (r ^ 2) ^ j ≤ 1 * 1 :=
                mul_le_mul hr₀.le (pow_le_one₀ (by positivity) hr2.le) (by positivity) zero_le_one
            _ = 1 := mul_one 1
        linarith
      nlinarith
    have hpn1_le : TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ≤
        ‖TauCeti.qPochhammer (-1) (q ^ 2) n‖ := by
      rcases n with _ | m
      · simpa using hden_le (m := 0) (a := 0) (by positivity) hr2 fun j ↦ by
          simp only [zero_mul, sub_zero, norm_one]
          linarith [mul_nonneg (sq_nonneg r) (pow_nonneg (sq_nonneg r) j)]
      · rw [TauCeti.qPochhammer_succ_left, norm_mul,
          show (1 : ℂ) - -1 = 2 by ring, show (-1 : ℂ) * q ^ 2 = -(q ^ 2) by ring,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
        have hm : TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ≤
            ‖TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m‖ := by
          refine hden_le (by positivity) hr2 fun j ↦ ?_
          have hrev := norm_sub_norm_le (1 : ℂ) ((-(q ^ 2)) * (q ^ 2) ^ j)
          rw [norm_one, norm_mul, norm_neg, norm_pow, norm_pow, norm_pow] at hrev
          have hle : ‖q‖ ^ 2 * (‖q‖ ^ 2) ^ j ≤ r ^ 2 * (r ^ 2) ^ j :=
            mul_le_mul (by nlinarith [norm_nonneg q])
              (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg q]) _)
              (by positivity) (by positivity)
          linarith
        linarith
    have hpnq_le : TauCeti.qPochhammerInf r (r ^ 2) ≤
        ‖TauCeti.qPochhammer (-q) (q ^ 2) n‖ := by
      refine hden_le hr0.le hr1 fun j ↦ ?_
      have hrev := norm_sub_norm_le (1 : ℂ) ((-q) * (q ^ 2) ^ j)
      rw [norm_one, norm_mul, norm_neg, norm_pow, norm_pow] at hrev
      have hle : ‖q‖ * (‖q‖ ^ 2) ^ j ≤ r * (r ^ 2) ^ j :=
        mul_le_mul hqr (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg q]) _)
          (by positivity) hr0.le
      linarith
    have hp2_le : TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ≤
        ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ := by
      refine hden_le (by positivity) hr2 fun j ↦ ?_
      have hrev := norm_sub_norm_le (1 : ℂ) (q ^ 2 * (q ^ 2) ^ j)
      rw [norm_one, norm_mul, norm_pow, norm_pow, norm_pow] at hrev
      have hle : ‖q‖ ^ 2 * (‖q‖ ^ 2) ^ j ≤ r ^ 2 * (r ^ 2) ^ j :=
        mul_le_mul (by nlinarith [norm_nonneg q])
          (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg q]) _)
          (by positivity) (by positivity)
      linarith
    have h1q : ‖-(1 - q) * (q - q ^ (2 * n))‖ ≤ 4 := by
      rw [norm_mul, norm_neg]
      have h1 : ‖1 - q‖ ≤ 2 := by
        calc ‖1 - q‖ ≤ ‖(1 : ℂ)‖ + ‖q‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; linarith
          _ = 2 := by norm_num
      have h2 : ‖q - q ^ (2 * n)‖ ≤ 2 := by
        calc ‖q - q ^ (2 * n)‖ ≤ ‖q‖ + ‖q ^ (2 * n)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by rw [norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq1.le (n := 2 * n)]
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (1 - q), norm_nonneg (q - q ^ (2 * n))]
    have hrat_num : ‖2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1‖ ≤ 4 := by
      calc ‖2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1‖
          ≤ ‖2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖(2 : ℂ)‖ * ‖q ^ (1 + 4 * n)‖ + ‖q ^ (1 + 2 * n)‖ + 1 := by
            rw [norm_one, ← norm_mul]
            linarith [norm_sub_le (2 * q ^ (1 + 4 * n)) (q ^ (1 + 2 * n))]
        _ ≤ 2 * 1 + 1 + 1 := by
            rw [norm_pow, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
            linarith [pow_le_one₀ (norm_nonneg q) hq1.le (n := 1 + 4 * n),
              pow_le_one₀ (norm_nonneg q) hq1.le (n := 1 + 2 * n)]
        _ = 4 := by norm_num
    have hd_a : 1 - r ≤ ‖1 - q ^ (2 * (n : ℤ) - 1)‖ := by
      rcases n with _ | m
      · simp only [Nat.cast_zero, mul_zero, zero_sub, zpow_neg_one]
        have hrev := norm_sub_norm_le (q⁻¹) (1 : ℂ)
        rw [norm_one, norm_inv, norm_sub_rev] at hrev
        have hinv_le : r⁻¹ ≤ ‖q‖⁻¹ := inv_anti₀ hq0 hqr
        have hdiff : 0 ≤ (1 - r) ^ 2 / r := by positivity
        have hinv_r : 1 - r ≤ r⁻¹ - 1 := by
          have heq : r⁻¹ - 1 - (1 - r) = (1 - r) ^ 2 / r := by field_simp [hr0.ne']
          linarith
        linarith
      · have hpos_e : (2 * ((m + 1 : ℕ) : ℤ) - 1) = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hpos_e, zpow_natCast]
        have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (2 * m + 1))
        rw [norm_one, norm_pow] at hrev
        have hle : ‖q‖ ^ (2 * m + 1) ≤ r := by
          rw [add_comm, pow_add, pow_one]
          exact (mul_le_mul hqr (pow_le_one₀ (norm_nonneg q) hq1.le)
            (pow_nonneg (norm_nonneg q) _) hr0.le).trans (by rw [mul_one])
        linarith
    have hd_b : 1 - r ≤ ‖1 + q ^ (2 * n)‖ := by
      rcases n with _ | m
      · simp only [mul_zero, pow_zero]
        rw [show (1 : ℂ) + 1 = 2 by ring, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
      · have hrev := norm_sub_norm_le (1 : ℂ) (-q ^ (2 * (m + 1)))
        rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at hrev
        have hle : ‖q‖ ^ (2 * (m + 1)) ≤ r := by
          rw [show 2 * (m + 1) = 1 + (2 * m + 1) by omega, pow_add, pow_one]
          exact (mul_le_mul hqr (pow_le_one₀ (norm_nonneg q) hq1.le)
            (pow_nonneg (norm_nonneg q) _) hr0.le).trans (by rw [mul_one])
        linarith
    have hd_c : 1 - r ≤ ‖1 + q ^ (1 + 2 * n)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (-q ^ (1 + 2 * n))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at hrev
      have hle : ‖q‖ ^ (1 + 2 * n) ≤ r := by
        rw [pow_add, pow_one]
        exact (mul_le_mul hqr (pow_le_one₀ (norm_nonneg q) hq1.le)
          (pow_nonneg (norm_nonneg q) _) hr0.le).trans (by rw [mul_one])
      linarith
    have hnorm_g : ‖g n q‖ =
        ‖-(1 - q) * (q - q ^ (2 * n))‖ * ‖q‖ ^ (2 * n ^ 2) *
          (‖2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1‖ /
            (‖1 - q ^ (2 * (n : ℤ) - 1)‖ * ‖1 + q ^ (2 * n)‖ * ‖1 + q ^ (1 + 2 * n)‖)) *
          (‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 3 /
            (‖TauCeti.qPochhammer (-1) (q ^ 2) n‖ * ‖TauCeti.qPochhammer (-q) (q ^ 2) n‖ *
              ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3)) := by
      dsimp only [g]; simp only [norm_mul, norm_div, norm_pow]
    rw [hnorm_g]
    have h1mr_pos : 0 < (1 - r) ^ 3 := pow_pos (sub_pos.mpr hr1) 3
    calc
      ‖-(1 - q) * (q - q ^ (2 * n))‖ * ‖q‖ ^ (2 * n ^ 2) *
          (‖2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1‖ /
            (‖1 - q ^ (2 * (n : ℤ) - 1)‖ * ‖1 + q ^ (2 * n)‖ * ‖1 + q ^ (1 + 2 * n)‖)) *
          (‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 3 /
            (‖TauCeti.qPochhammer (-1) (q ^ 2) n‖ * ‖TauCeti.qPochhammer (-q) (q ^ 2) n‖ *
              ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3))
        ≤ 4 * r ^ (2 * n ^ 2) * (4 / ((1 - r) ^ 3)) *
            (Real.exp (r / (1 - r ^ 2)) ^ 3 /
              (TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) * TauCeti.qPochhammerInf r (r ^ 2) *
                TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ^ 3)) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul h1q (pow_le_pow_left₀ (norm_nonneg q) hqr _) (by positivity)
              (by norm_num))
              (div_le_div₀ (by positivity) hrat_num h1mr_pos (by
                have h3 : (1 - r) ^ 3 = (1 - r) * (1 - r) * (1 - r) := by ring
                rw [h3]
                exact mul_le_mul (mul_le_mul hd_a hd_b (sub_pos.mpr hr1).le (by positivity))
                  hd_c (sub_pos.mpr hr1).le (by positivity)))
              (by positivity) (by positivity))
            (div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hnum_p 3)
              (by positivity) (mul_le_mul (mul_le_mul hpn1_le hpnq_le hden_r1.le
                (by positivity)) (pow_le_pow_left₀ hden_r2.le hp2_le 3) (by positivity)
                (by positivity)))
            (by positivity) (by positivity)
      _ = C * ((1 : ℝ) ^ n * r ^ (2 * n ^ 2)) := by dsimp only [C]; ring
  obtain ⟨hg_tsum_diff, hg_sum⟩ := qGen_differentiableOn_tsum_puncturedUnitDisk hg_diff hg_bound
  have htsum_eq : Set.EqOn (fun q : ℂ ↦ ∑' n : ℕ, qGenTwoTerm n q)
      (fun q : ℂ ↦ q⁻¹ * ∑' n : ℕ, g n q) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
    intro q hq
    dsimp only
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq.1
    have hcongr : (fun n : ℕ ↦ g n q) = fun n ↦ q * qGenTwoTerm n q :=
      funext fun n ↦ (hsimp hq.1 hq.2 n).symm
    rw [hcongr, tsum_mul_left, inv_mul_cancel_left₀ hq_ne]
  refine ⟨?_, ?_⟩
  · exact ((differentiableOn_id.inv
        fun _ (hq : _ ∈ {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}) ↦ norm_pos_iff.mp hq.1).mul
      hg_tsum_diff).congr htsum_eq
  · intro q hq0 hq1
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
    have hcongr : (fun n : ℕ ↦ qGenTwoTerm n q) = fun n ↦ q⁻¹ * g n q :=
      funext fun n ↦ by dsimp only [g]; rw [← hsimp hq0 hq1 n, inv_mul_cancel_left₀ hq_ne]
    rw [hcongr]
    exact (hg_sum hq0 hq1).mul_left q⁻¹

private lemma qGenTwoTerm_zero_zero : qGenTwoTerm 0 0 = 1 / 2 := by
  rw [qGenTwoTerm]
  norm_num [TauCeti.qPochhammer_zero]

private lemma qGenTwoTerm_succ_zero (n : ℕ) : qGenTwoTerm (n + 1) 0 = 0 := by
  have hne : 2 * (n + 1) ^ 2 ≠ 0 := by positivity
  rw [qGenTwoTerm, zero_pow hne]
  ring

/-- **Theorem 6**:
For all complex `q` in the open unit disk `‖q‖ < 1`,
$$\sum_{n=0}^{\infty} q^{2n^2}
\frac{(q - q^{2n})(2q^{4n+1} - q^{2n+1} - 1)}{(1 + q^{2n})(1 + q^{2n+1})}
\frac{(q^{-1}; q^2)_n (q; q^2)_n^2}{(-1; q^2)_n (-q; q^2)_n (q^2; q^2)_n^3}
= \frac{(1 - q)^2 (1 + q)}{2}
\left[\begin{smallmatrix} q, q \\ q^2, q^3 \end{smallmatrix} \mid q^2\right]_{1/2}.$$ -/
theorem theorem_posquart2 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ qGenTwoTerm n q) (((1 - q) ^ 2 * (1 + q) / 2) * rhsRatioTwo q) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hval : (((1 - (0 : ℂ)) ^ 2 * (1 + (0 : ℂ)) / 2) * rhsRatioTwo 0) = 1 / 2 := by
      rw [rhsRatioTwo_zero]; norm_num
    rw [hval, ← qGenTwoTerm_zero_zero]
    refine hasSum_single 0 fun n hn ↦ ?_
    cases n with
    | zero => exact absurd rfl hn
    | succ m => exact qGenTwoTerm_succ_zero m
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    let U : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
    have hrhs_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ ((1 - z) ^ 2 * (1 + z) / 2) * rhsRatioTwo z) U := by
      refine (((((differentiableOn_const 1).sub differentiableOn_id).pow 2).mul
        ((differentiableOn_const 1).add differentiableOn_id)).div_const 2).mul ?_
      exact differentiableOn_rhsRatioTwo.mono fun _ (hz : _ ∈ U) ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hz.2
    have heq_Ioo : ∀ r : ℝ, 0 < r → r < 1 →
        (∑' n : ℕ, qGenTwoTerm n (r : ℂ)) =
          ((1 - (r : ℂ)) ^ 2 * (1 + (r : ℂ)) / 2) * rhsRatioTwo (r : ℂ) := by
      intro r hr0 hr1
      let rc : ℂ := (r : ℂ)
      have hrc0 : 0 < ‖rc‖ := by rw [Complex.norm_of_nonneg hr0.le]; exact hr0
      have hrc1 : ‖rc‖ < 1 := by rw [Complex.norm_of_nonneg hr0.le]; exact hr1
      have hG := hasSum_qGenTwoG_zero hr0 hr1
      rw [qGenTwoG_zero_one_half hrc0 hrc1] at hG
      have hT := hG.congr_fun fun n ↦ (qGenTwoG_zero_eq_qGenTwoTerm hrc0 hrc1 n).symm
      exact hT.tsum_eq
    have heq_q := eqOn_puncturedUnitDisk_of_eqOn_Ioo differentiableOn_tsum_qGenTwoTerm.1 hrhs_diff
      heq_Ioo hq_pos hq
    rw [← heq_q]
    exact (differentiableOn_tsum_qGenTwoTerm.2 hq_pos hq).hasSum

end Theorem6QGenTwo

end Papers.arxiv_2509_05897
