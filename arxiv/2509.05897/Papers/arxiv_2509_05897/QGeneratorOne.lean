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
# First $q$-Generator Identity: Theorem 5 and Section 1.2

Formalization of Section 1.2 and Theorem 5
(`\label{Theoremposquart1}` in Section 5) of John M. Campbell's
paper *$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897`):

1. **Summand and `EKHAD`-normalization seed**:
   `qGenOneTerm`, `qGenOneSeedF`, `qGenOneP₁`, `qGenOneP₂`, `qGenOneSeedG`, the first-order
   Zeilberger recurrence `qGenOneSeed_zeilberger`, and `isWZPair_ekhadNormalize_qGenOne`.
2. **Analytic $q$-WZ pair and Carlson specialization**:
   `qGenOneKPoch`, `qGenOneF`, `qGenOneG`, the complex-`k` WZ identity `qGenOne_wz_eq`,
   `isWZPair_qGenOne`, right-half-plane decay `tendsto_qGenOneF_atTop`, Carlson evaluation
   `hasSum_qGenOneG_zero`, diagonal companion evaluation `hasSum_qGenOneH_zero`, and analytic
   continuation across `0 < ‖q‖ ∧ ‖q‖ < 1` (`theorem_posquart1`).
3. **Origin counterexample (`q = 0`)**:
   `qGenOneTerm_zero_zero`, `qGenOneTerm_succ_zero`, `hasSum_qGenOneTerm_zero`,
   `not_hasSum_qGenOneTerm_zero`, and `qGenOne_zero_counterexample`.

## Main declarations

* `Papers.arxiv_2509_05897.qGenOneTerm`, `Papers.arxiv_2509_05897.qGenOneTerm_def`:
  $n$-th series summand in Section 1.2 and Theorem 5 and its definitional expansion.
* `Papers.arxiv_2509_05897.qGenOneSeedF`, `Papers.arxiv_2509_05897.qGenOneP₁`,
  `Papers.arxiv_2509_05897.qGenOneP₂`, `Papers.arxiv_2509_05897.qGenOneSeedG`,
  `Papers.arxiv_2509_05897.qGenOneSeed_zeilberger`,
  `Papers.arxiv_2509_05897.isWZPair_ekhadNormalize_qGenOne`: `EKHAD` input seed and normalization.
* `Papers.arxiv_2509_05897.qGenOneKPoch`, `Papers.arxiv_2509_05897.qGenOneF`,
  `Papers.arxiv_2509_05897.qGenOneG`, `Papers.arxiv_2509_05897.qGenOne_wz_eq`,
  `Papers.arxiv_2509_05897.isWZPair_qGenOne`, `Papers.arxiv_2509_05897.tendsto_qGenOneF_atTop`,
  `Papers.arxiv_2509_05897.hasSum_qGenOneG_zero`,
  `Papers.arxiv_2509_05897.hasSum_qGenOneH_zero`,
  `Papers.arxiv_2509_05897.theorem_posquart1`: analytic $q$-WZ proof of Theorem 5 on
  `0 < ‖q‖ ∧ ‖q‖ < 1`.
* `Papers.arxiv_2509_05897.not_hasSum_qGenOneTerm_zero`,
  `Papers.arxiv_2509_05897.qGenOne_zero_counterexample`: genuine-carrier counterexample at
  `q = 0` to the unpunctured domain `‖q‖ < 1`.

## Source correspondence

* Section 1.2 (`\label{subsectionmotivating}`, lines 207--215) and Section 5
  (`\label{Theoremposquart1}`, lines 1133--1144): `qGenOneTerm`, `qGenOneSeedF`, `qGenOneP₁`,
  `qGenOneP₂`, `qGenOneSeedG`, `qGenOneSeed_zeilberger`, `isWZPair_ekhadNormalize_qGenOne`,
  `qGenOneF`, `qGenOneG`, `qGenOne_wz_eq`, `hasSum_qGenOneG_zero`, `hasSum_qGenOneH_zero`,
  `theorem_posquart1`.

## Formalization Notes

* Section 1.2 & Theorem 5 (`\label{Theoremposquart1}`, `arXiv:2509.05897v1`): the source states
  `|q| < 1`, whereas at `q = 0` both the $n = 0$ factor $1 - q^{-1}$ and the right-hand side
  factor $\frac{(1 - q)^2 (1 + q)}{q}$ divide by zero (`not_hasSum_qGenOneTerm_zero`);
  `theorem_posquart1` holds on the punctured open unit disk `0 < ‖q‖ ∧ ‖q‖ < 1`.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Set Topology

/-! ### Theorem 5 (`\label{Theoremposquart1}` and Section 1.2) -/

section Theorem5QGenOne

/-- The $n$-th series summand in Theorem 5 and Section 1.2. -/
noncomputable def qGenOneTerm (n : ℕ) (q : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n ^ 2) *
    ((1 - q ^ (-1 + 2 * (n : ℤ))) * (2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
      (1 + q ^ (1 + 2 * n))) *
    (TauCeti.qPochhammer q⁻¹ (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 4 /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n))

/-- Definitional expansion of `qGenOneTerm`. -/
theorem qGenOneTerm_def (n : ℕ) (q : ℂ) :
    qGenOneTerm n q =
      (-1 : ℂ) ^ n * q ^ (n ^ 2) *
        ((1 - q ^ (-1 + 2 * (n : ℤ))) * (2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
          (1 + q ^ (1 + 2 * n))) *
        (TauCeti.qPochhammer q⁻¹ (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n ^ 4 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n)) := by
  rfl

/-- Unnormalized `EKHAD` input seed for Theorem 5 under $q \mapsto q^2$. -/
noncomputable def qGenOneSeedF (n k : ℕ) (q : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | n =>
    q ^ (2 * k) *
      (TauCeti.qPochhammer q (q ^ 2) k ^ 2 /
        (TauCeti.qPochhammer (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) k *
          TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) k))

/-- Leading polynomial coefficient $p_1(n, q)$ in the `EKHAD`-normalization for Theorem 5. -/
noncomputable def qGenOneP₁ (n : ℕ) (q : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | n => q ^ (4 * n) * (1 - q ^ (2 * n + 1)) ^ 2

/-- Trailing polynomial coefficient $p_2(n, q)$ in the `EKHAD`-normalization for Theorem 5. -/
noncomputable def qGenOneP₂ (n : ℕ) (q : ℂ) : ℂ :=
  -(1 - q ^ (2 * n)) ^ 2

/-- Unnormalized `EKHAD` companion $\mathscr{G}(n, k; q)$ for Theorem 5. -/
noncomputable def qGenOneSeedG (n k : ℕ) (q : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | n =>
    ∑ j ∈ Finset.range k,
      (qGenOneP₁ n q * qGenOneSeedF (n + 1) j q + qGenOneP₂ n q * qGenOneSeedF n j q)

/-- First-order $q$-Zeilberger recurrence satisfied by `(qGenOneSeedF, qGenOneSeedG)` with
polynomials `(qGenOneP₁, qGenOneP₂)`. -/
theorem qGenOneSeed_zeilberger (n k : ℕ) (q : ℂ) :
    qGenOneP₁ n q * qGenOneSeedF (n + 1) k q + qGenOneP₂ n q * qGenOneSeedF n k q =
      qGenOneSeedG n (k + 1) q - qGenOneSeedG n k q := by
  cases n with
  | zero => simp [qGenOneP₁, qGenOneSeedF, qGenOneSeedG]
  | succ m => simp only [qGenOneSeedG, Finset.sum_range_succ]; ring

/-- Application of `isWZPair_ekhadNormalize` to `(qGenOneSeedF, qGenOneSeedG)` for `1 ≤ n`
when `‖q‖ < 1`. -/
theorem isWZPair_ekhadNormalize_qGenOne {q : ℂ} (hq1 : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF (fun i ↦ qGenOneP₁ i q) (fun i ↦ qGenOneP₂ i q)
        (fun i j ↦ qGenOneSeedF i j q) (n + 1) k -
      ekhadNormalizeF (fun i ↦ qGenOneP₁ i q) (fun i ↦ qGenOneP₂ i q)
        (fun i j ↦ qGenOneSeedF i j q) n k =
    ekhadNormalizeG (fun i ↦ qGenOneP₁ i q) (fun i ↦ qGenOneP₂ i q)
        (fun i j ↦ qGenOneSeedG i j q) n (k + 1) -
      ekhadNormalizeG (fun i ↦ qGenOneP₁ i q) (fun i ↦ qGenOneP₂ i q)
        (fun i j ↦ qGenOneSeedG i j q) n k := by
  refine isWZPair_ekhadNormalize (fun i j ↦ qGenOneSeed_zeilberger i j q) (fun i hi ↦ ?_) hn k
  simp only [qGenOneP₂, neg_ne_zero]
  exact pow_ne_zero 2 (qGen_one_sub_pow_ne_zero hq1 (by omega))

/-- Analytic complex-order $k$-Pochhammer factor
$\left[\begin{smallmatrix} q, q \\ q^{3 - 2n}, q^{2 + 2n} \end{smallmatrix} \mid q^2\right]_k$
for Theorem 5. -/
noncomputable def qGenOneKPoch (n : ℕ) (k : ℂ) (q : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf q (q ^ 2) /
      TauCeti.qPochhammerInf (q * q ^ (2 * k)) (q ^ 2)) ^ 2 /
    ((TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ)) * q ^ (2 * k)) (q ^ 2)) *
      (TauCeti.qPochhammerInf (q ^ (2 + 2 * n)) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (2 + 2 * n) * q ^ (2 * k)) (q ^ 2)))

/-- Analytic $F$-component of the Theorem 5 $q$-WZ pair. -/
noncomputable def qGenOneF (n : ℕ) (k : ℂ) (q : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | m + 1 =>
    (-1 : ℂ) ^ (m + 1) * (1 - q) * q ^ ((m + 1) ^ 2 - 1) *
      ((1 - q ^ (2 * (m + 1))) ^ 2 / (1 - q ^ (2 * (m + 1) - 1))) *
      (TauCeti.qPochhammer q (q ^ 2) (m + 1) ^ 3 /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) ^ 3) *
      q ^ (2 * k) * qGenOneKPoch (m + 1) k q

/-- Analytic $G$-component of the Theorem 5 $q$-WZ pair, with $(1 - q^{2n})^2$ cancelled so
`qGenOneG 0 k q` is regular at $n = 0$ and $(1 - q^{1 - 2n + 2k})$ absorbed into
`TauCeti.qPochhammerInf (q ^ (1 - 2 * (n : ℤ)) * q ^ (2 * k)) (q ^ 2)` so
`qGenOneG (n + 1) (1 / 2) q = 0` automatically. -/
noncomputable def qGenOneG (n : ℕ) (k : ℂ) (q : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * (1 - q) * q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) *
    ((q ^ (4 * n + 1) - 1) / (1 - q ^ (2 * (n : ℤ) - 1))) *
    (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3) *
    ((TauCeti.qPochhammerInf q (q ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (q ^ (1 - 2 * (n : ℤ)) * q ^ (2 * k)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 + 2 * n) * q ^ (2 * k)) (q ^ 2)) /
      (TauCeti.qPochhammerInf (q * q ^ (2 * k)) (q ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 + 2 * n)) (q ^ 2)))

/-- Vanishing of `qGenOneF` at `n = 0`. -/
@[simp]
theorem qGenOneF_zero_left (k : ℂ) (q : ℂ) : qGenOneF 0 k q = 0 := by
  rfl

private lemma qGenOneG_succ_one_half {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) :
    qGenOneG (n + 1) (1 / 2) q = 0 := by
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
  rw [qGenOneG, hinf0]; ring

private lemma qGenOneG_zero_one_half {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    qGenOneG 0 (1 / 2) q = ((1 - q) ^ 2 * (1 + q) / q) * rhsRatioTwo q := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have hp1 : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq1
  have hp2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hp3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
      (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by norm_num : 3 ≠ 0))
  have h1q : 1 - q ≠ 0 := by simpa using qGen_one_sub_pow_ne_zero hq1 one_pos
  have h1q2 : 1 - q ^ 2 ≠ 0 := qGen_one_sub_pow_ne_zero hq1 (by norm_num)
  have h2k : q ^ (2 * (1 / 2 : ℂ)) = q := by
    rw [show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, Complex.cpow_one]
  have h1pq : 1 + q ≠ 0 := by simpa using qGen_one_add_pow_ne_zero hq1 one_pos
  have h1qinv : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦
    h1q (by rw [inv_eq_one.mp h.symm, sub_self])
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ h1q (by rw [h, sub_self])
  have hexp0 : ((0 : ℕ) : ℤ) ^ 2 + 2 * ((0 : ℕ) : ℤ) - 2 = -2 := by norm_num
  rw [qGenOneG, rhsRatioTwo_eq_qPochhammerInf hq1, h2k, hexp0]
  simp only [Nat.cast_zero, pow_zero, pow_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
    one_mul, zpow_neg, zpow_ofNat, TauCeti.qPochhammer_zero]
  rw [show q * q = q ^ 2 by ring, show q ^ 2 * q = q ^ 3 by ring]
  have hsq : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
  rw [hsq] at h1q2 ⊢
  field_simp [hq_ne, h1q, hq1_ne, h1q2, h1pq, h1qinv, hp1, hp2, hp3]

private lemma qGenOneKPoch_cleared {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖q ^ (2 * k)‖ ≤ 1) :
    qGenOneKPoch n k q =
      (TauCeti.qPochhammerInf q (q ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ)) * q ^ (2 * k)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 + 2 * n) * q ^ (2 * k)) (q ^ 2)) /
      (TauCeti.qPochhammerInf (q * q ^ (2 * k)) (q ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 + 2 * n)) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have h1 : TauCeti.qPochhammerInf (q * q ^ (2 * k)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rw [norm_mul]; nlinarith [norm_nonneg q])
  have h2 : TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) ≠ 0 := by
    rw [show (3 - 2 * (n : ℤ)) = 2 * (1 - (n : ℤ)) + 1 by ring]
    exact qGen_qPochhammerInf_odd_zpow_ne_zero hq0 hq1 (1 - (n : ℤ))
  have h3 : TauCeti.qPochhammerInf (q ^ (2 + 2 * n)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
      (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by omega))
  have h4 : TauCeti.qPochhammerInf (q ^ (2 + 2 * n) * q ^ (2 * k)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (pow_nonneg hq0.le _) hk).trans_lt
        (pow_lt_one₀ hq0.le hq1 (by omega)))
  rw [qGenOneKPoch]; field_simp [h1, h2, h3, h4]

private lemma qGenOneG_eq_mul_KPoch {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖q ^ (2 * k)‖ ≤ 1) :
    qGenOneG n k q =
      (-1 : ℂ) ^ n * (1 - q) * q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) *
        ((q ^ (4 * n + 1) - 1) / (1 - q ^ (2 * (n : ℤ) - 1))) *
        (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3) *
        (1 - q ^ (1 - 2 * (n : ℤ)) * q ^ (2 * k)) * qGenOneKPoch n k q := by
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
  rw [qGenOneG, qGenOneKPoch_cleared hq0 hq1 n hk, hshift]; ring

/-- The exact Wilf--Zeilberger difference equation
`qGenOneF (n + 1) k q - qGenOneF n k q = qGenOneG n (k + 1) q - qGenOneG n k q`
for all `n : ℕ` and complex `k` with `‖q ^ (2 * k)‖ ≤ 1` whenever `0 < ‖q‖ < 1`. -/
theorem qGenOne_wz_eq {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖q ^ (2 * k)‖ ≤ 1) :
    qGenOneF (n + 1) k q - qGenOneF n k q = qGenOneG n (k + 1) q - qGenOneG n k q := by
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
  have h1qW : 1 - q * W ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖q * W‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg q]
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1q2W : 1 - q ^ 2 * W ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖q ^ 2 * W‖ < 1 := by
      rw [norm_mul, norm_pow]; nlinarith [norm_nonneg q, hq2]
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hd1 : TauCeti.qPochhammerInf (q * W) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rw [norm_mul]; nlinarith [norm_nonneg q])
  have hK_shift_k : ∀ m : ℕ,
      qGenOneKPoch m (k + 1) q *
          ((1 - q ^ (3 - 2 * (m : ℤ)) * W) * (1 - q ^ (2 + 2 * m) * W)) =
        (1 - q * W) ^ 2 * qGenOneKPoch m k q := by
    intro m
    have hd1' : TauCeti.qPochhammerInf (q * q ^ (2 * k) * q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by
        rw [norm_mul, norm_mul, norm_pow]
        have h1 : ‖q‖ * ‖q ^ (2 * k)‖ ≤ 1 :=
          (mul_le_of_le_one_right hq0.le hk).trans hq1.le
        nlinarith [norm_nonneg q, hq2])
    have hd2 : TauCeti.qPochhammerInf (q ^ (3 - 2 * (m : ℤ))) (q ^ 2) ≠ 0 := by
      rw [show (3 - 2 * (m : ℤ)) = 2 * (1 - (m : ℤ)) + 1 by ring]
      exact qGen_qPochhammerInf_odd_zpow_ne_zero hq0 hq1 (1 - (m : ℤ))
    have hd3 : TauCeti.qPochhammerInf (q ^ (2 + 2 * m)) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by omega))
    rw [qGenOneKPoch_cleared hq0 hq1 m hk1, qGenOneKPoch_cleared hq0 hq1 m hk]
    dsimp only [W] at h1qW ⊢
    rw [h2k1, ← mul_assoc q, TauCeti.qPochhammerInf_eq_mul_shift hq2 (q * q ^ (2 * k)),
      ← mul_assoc (q ^ (3 - 2 * (m : ℤ))),
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (3 - 2 * (m : ℤ)) * q ^ (2 * k)),
      ← mul_assoc (q ^ (2 + 2 * m)),
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (2 + 2 * m) * q ^ (2 * k))]
    field_simp [hd1', hd2, hd3, h1qW]
  have hK_shift_n : ∀ m : ℕ,
      qGenOneKPoch (m + 1) k q *
          ((1 - q ^ (1 - 2 * (m : ℤ))) * (1 - q ^ (2 + 2 * m) * W)) =
        (1 - q ^ (1 - 2 * (m : ℤ)) * W) * (1 - q ^ (2 + 2 * m)) * qGenOneKPoch m k q := by
    intro m
    have hd2 : TauCeti.qPochhammerInf (q ^ (3 - 2 * (m : ℤ))) (q ^ 2) ≠ 0 := by
      rw [show (3 - 2 * (m : ℤ)) = 2 * (1 - (m : ℤ)) + 1 by ring]
      exact qGen_qPochhammerInf_odd_zpow_ne_zero hq0 hq1 (1 - (m : ℤ))
    have hd4 : TauCeti.qPochhammerInf (q ^ (2 + 2 * (m + 1))) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by omega))
    have h1m : 1 - q ^ (1 - 2 * (m : ℤ)) ≠ 0 := by
      rw [show (1 - 2 * (m : ℤ)) = 2 * (-(m : ℤ)) + 1 by ring]
      exact qGen_one_sub_odd_zpow_ne_zero hq0 hq1 (-(m : ℤ))
    have h2m : 1 - q ^ (2 + 2 * m) ≠ 0 := qGen_one_sub_pow_ne_zero hq1 (by omega)
    have hs1 : q ^ (3 - 2 * ((m + 1 : ℕ) : ℤ)) = q ^ (1 - 2 * (m : ℤ)) := by
      congr 1; push_cast; ring
    have hs2 : q ^ (1 - 2 * (m : ℤ)) * q ^ 2 = q ^ (3 - 2 * (m : ℤ)) := by
      rw [← zpow_natCast q 2, ← zpow_add₀ hq_ne]; congr 1; ring
    have hs3 : q ^ (1 - 2 * (m : ℤ)) * W * q ^ 2 = q ^ (3 - 2 * (m : ℤ)) * W := by
      calc q ^ (1 - 2 * (m : ℤ)) * W * q ^ 2 = (q ^ (1 - 2 * (m : ℤ)) * q ^ 2) * W := by ring
        _ = q ^ (3 - 2 * (m : ℤ)) * W := by rw [hs2]
    have hs4 : q ^ (2 + 2 * (m + 1)) = q ^ (2 + 2 * m) * q ^ 2 := by
      rw [← pow_add]; rfl
    have hs5 : q ^ (2 + 2 * (m + 1)) * W = q ^ (2 + 2 * m) * W * q ^ 2 := by rw [hs4]; ring
    rw [hs4] at hd4
    rw [qGenOneKPoch_cleared hq0 hq1 (m + 1) hk, qGenOneKPoch_cleared hq0 hq1 m hk]
    dsimp only [W] at hd1 hs3 hs5 ⊢
    rw [hs1, hs5, hs4,
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (1 - 2 * (m : ℤ))), hs2,
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (1 - 2 * (m : ℤ)) * q ^ (2 * k)), hs3,
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (2 + 2 * m)),
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (2 + 2 * m) * q ^ (2 * k))]
    field_simp [hd1, hd2, hd4, h1m, h2m]
  cases n with
  | zero =>
    have h3W : 1 - q ^ 3 * W ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hq3_lt : ‖q‖ ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num : 3 ≠ 0)
      have hlt : ‖q ^ 3 * W‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (by positivity) hk).trans_lt hq3_lt
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hK0_k1 : qGenOneKPoch 0 (k + 1) q =
        ((1 - q * W) ^ 2 / ((1 - q ^ 3 * W) * (1 - q ^ 2 * W))) * qGenOneKPoch 0 k q := by
      rw [div_mul_eq_mul_div]; refine eq_div_of_mul_eq (mul_ne_zero h3W h1q2W) ?_
      simpa using hK_shift_k 0
    have hK1_k : qGenOneKPoch 1 k q =
        ((1 - q * W) * (1 - q ^ 2) / ((1 - q) * (1 - q ^ 2 * W))) * qGenOneKPoch 0 k q := by
      rw [div_mul_eq_mul_div]; refine eq_div_of_mul_eq (mul_ne_zero h1q h1q2W) ?_
      simpa using hK_shift_n 0
    have h1qinv : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦
      h1q (by rw [inv_eq_one.mp h.symm, sub_self])
    have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ h1q (by rw [h, sub_self])
    rw [qGenOneF_zero_left, sub_zero,
      qGenOneG_eq_mul_KPoch hq0 hq1 0 hk1, qGenOneG_eq_mul_KPoch hq0 hq1 0 hk]
    simp only [qGenOneF, Nat.cast_zero, zero_add, add_zero, mul_zero, mul_one, sub_zero, zero_sub,
      pow_zero, pow_one, one_mul, zpow_neg, zpow_one, TauCeti.qPochhammer_zero,
      TauCeti.qPochhammer_one, h2k1, hK0_k1, hK1_k]
    rw [show (1 : ℕ) ^ 2 - 1 = 0 by norm_num, pow_zero,
      show (0 : ℤ) ^ 2 - 2 = -2 by norm_num, zpow_neg, zpow_ofNat,
      show (2 : ℕ) - 1 = 1 by norm_num, pow_one]
    dsimp only [W] at h1q2W h3W ⊢
    generalize qGenOneKPoch 0 k q = kp
    field_simp [hq_ne, h1q, hq1_ne, h1q2, h1qinv, h1q2W, h3W]; ring
  | succ m =>
    let X : ℂ := q ^ (2 * (m + 1))
    have hX_ne : X ≠ 0 := pow_ne_zero _ hq_ne
    have h1X : 1 - X ≠ 0 := qGen_one_sub_pow_ne_zero hq1 (by omega)
    have h1qX : 1 - q * X ≠ 0 := by
      have hp : q * X = q ^ (2 * (m + 1) + 1) := by dsimp only [X]; ring
      rw [hp]; exact qGen_one_sub_pow_ne_zero hq1 (by omega)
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
      rw [← zpow_natCast q (2 * (m + 1)), ← zpow_neg, ← zpow_one_add₀ hq_ne]
      congr 1
    have hneg_W : q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * W = q * W / X := by
      rw [hneg_eq, div_mul_eq_mul_div]
    have h1_prev : (1 - q ^ (2 * (m + 1) - 1)) / (1 - q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ))) =
        -X / q := by
      have hpos : q ^ (2 * (m + 1) - 1) = X / q := by
        rw [eq_div_iff hq_ne, ← pow_succ]; rfl
      have hx_q : X - q ≠ 0 := fun h ↦ h1m (by
        rw [hneg_eq, sub_eq_zero, eq_comm, div_eq_one_iff_eq hX_ne]; linear_combination -h)
      rw [hpos, hneg_eq]
      generalize hX_eq : X = x at hX_ne hx_q ⊢
      field_simp [hq_ne, hX_ne, hx_q]; ring
    have hK_n : qGenOneKPoch (m + 1 + 1) k q =
        ((1 - q * W / X) * (1 - q ^ 2 * X) /
          ((1 - q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ))) * (1 - q ^ 2 * X * W))) *
        qGenOneKPoch (m + 1) k q := by
      rw [div_mul_eq_mul_div]
      refine eq_div_of_mul_eq (mul_ne_zero h1m h1q2XW) ?_
      have hs := hK_shift_n (m + 1)
      rw [hneg_W, pow_add] at hs; dsimp only [X] at hs ⊢; linear_combination hs
    have hK_k : (1 - q ^ (3 - 2 * ((m + 1 : ℕ) : ℤ)) * W) * qGenOneKPoch (m + 1) (k + 1) q =
        ((1 - q * W) ^ 2 / (1 - q ^ 2 * X * W)) * qGenOneKPoch (m + 1) k q := by
      rw [div_mul_eq_mul_div]; refine eq_div_of_mul_eq h1q2XW ?_
      have hs := hK_shift_k (m + 1)
      rw [pow_add] at hs; dsimp only [X] at hs ⊢; linear_combination hs
    have hd_poch : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) ≠ 0 :=
      qGen_qPochhammer_even_sq_ne_zero hq1 (m + 1)
    let B : ℂ := (-1 : ℂ) ^ (m + 1) * (1 - q) * q ^ ((m + 1) ^ 2 - 1) *
      ((1 - X) ^ 2 / (1 - q ^ (2 * (m + 1) - 1))) *
      (TauCeti.qPochhammer q (q ^ 2) (m + 1) ^ 3 /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) ^ 3) *
      W * qGenOneKPoch (m + 1) k q
    have hFn : qGenOneF (m + 1) k q = B := rfl
    have hFn1 : qGenOneF (m + 1 + 1) k q =
        (X ^ 2 * (1 - q * X) ^ 2 * (1 - q * W / X) /
          ((1 - X) ^ 2 * (1 - q ^ 2 * X * W))) * B := by
      have hp1 : (-1 : ℂ) ^ (m + 1 + 1) = -(-1 : ℂ) ^ (m + 1) := by rw [pow_succ]; ring
      have hp2 : q ^ ((m + 1 + 1) ^ 2 - 1) = q * X * q ^ ((m + 1) ^ 2 - 1) := by
        have hge : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (by omega)
        have hsq : (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + 2 * (m + 1) + 1 := by ring
        rw [show (m + 1 + 1) ^ 2 - 1 = 1 + 2 * (m + 1) + ((m + 1) ^ 2 - 1) by omega,
          pow_add, pow_add, pow_one]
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
      have hcancel :
          ((1 - q * W / X) * (1 - q ^ 2 * X) /
            ((1 - q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ))) * (1 - q ^ 2 * X * W))) =
          ((1 - q * W / X) * (1 - q ^ 2 * X) /
            ((1 - q ^ (2 * (m + 1) - 1)) * (1 - q ^ 2 * X * W))) * (-X / q) := by
        rw [← h1_prev]
        generalize hX_eq : X = x, hW_eq : W = y at h1q2XW ⊢
        field_simp [h1m, h1m_prev, h1q2XW]
      simp only [qGenOneF]
      rw [hp1, hp2, h1_2m1, h1_2m2, hp_num, hp_den, hK_n, hcancel]
      dsimp only [B, W] at h1q2XW ⊢
      generalize q ^ (2 * k) = y at h1q2XW ⊢
      generalize hX_eq : X = x at hX_ne h1X h1qX h1q2X h1q2XW ⊢
      generalize q ^ ((m + 1) ^ 2 - 1) = p0, TauCeti.qPochhammer q (q ^ 2) (m + 1) = pn,
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) = pd, qGenOneKPoch (m + 1) k q = kp
        at hd_poch ⊢
      field_simp [hq_ne, hX_ne, h1X, h1qX, h1q2X, h1m_prev, h1q2XW, hd_poch]
    have hzpow_merge : q ^ (((m + 1 : ℕ) : ℤ) ^ 2 + 2 * ((m + 1 : ℕ) : ℤ) - 2) =
        q ^ ((m + 1) ^ 2 - 1) * (X / q) := by
      have hge : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (by omega)
      have hsq : (((m + 1) ^ 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) ^ 2 := by push_cast; ring
      dsimp only [X]
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_natCast q ((m + 1) ^ 2 - 1),
        ← zpow_natCast q (2 * (m + 1)), ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
      congr 1; rw [Nat.cast_sub hge, hsq]; push_cast; ring
    have h4m1 : q ^ (4 * (m + 1) + 1) = q * X ^ 2 := by
      rw [pow_succ', show 4 * (m + 1) = 2 * (m + 1) * 2 by ring, pow_mul]
    have hzpow_2m1 : q ^ (2 * ((m + 1 : ℕ) : ℤ) - 1) = q ^ (2 * (m + 1) - 1) := by
      rw [← zpow_natCast q (2 * (m + 1) - 1)]; congr 1; omega
    have hGn : qGenOneG (m + 1) k q =
        ((X * (q * X ^ 2 - 1) * (1 - q * W / X)) / (q * W * (1 - X) ^ 2)) * B := by
      rw [qGenOneG_eq_mul_KPoch hq0 hq1 (m + 1) hk, hzpow_merge, h4m1, hzpow_2m1]
      dsimp only [B]
      change _ * (1 - q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * W) * _ = _
      rw [hneg_W]
      generalize hW_eq : W = y at hW_ne ⊢
      generalize hX_eq : X = x at hX_ne h1X ⊢
      generalize q ^ ((m + 1) ^ 2 - 1) = p0, TauCeti.qPochhammer q (q ^ 2) (m + 1) = pn,
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) = pd, qGenOneKPoch (m + 1) k q = kp
        at hd_poch ⊢
      field_simp [hq_ne, hX_ne, h1X, h1m_prev, hW_ne, hd_poch]
    have hGn1 : qGenOneG (m + 1) (k + 1) q =
        ((X * (q * X ^ 2 - 1) * (1 - q * W) ^ 2) /
          (q * W * (1 - X) ^ 2 * (1 - q ^ 2 * X * W))) * B := by
      have hshift_arg : q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * q ^ (2 * (k + 1)) =
          q ^ (3 - 2 * ((m + 1 : ℕ) : ℤ)) * W := by
        rw [h2k1]
        calc q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * (W * q ^ 2)
            = (q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * q ^ 2) * W := by ring
          _ = q ^ (3 - 2 * ((m + 1 : ℕ) : ℤ)) * W := by
              rw [← zpow_natCast q 2, ← zpow_add₀ hq_ne]; congr 2; push_cast; ring
      rw [qGenOneG_eq_mul_KPoch hq0 hq1 (m + 1) hk1, hshift_arg, mul_assoc _ (1 - _ * W),
        hK_k, hzpow_merge, h4m1, hzpow_2m1]
      dsimp only [B]
      generalize hW_eq : W = y at hW_ne h1q2XW ⊢
      generalize hX_eq : X = x at hX_ne h1X h1q2XW ⊢
      generalize q ^ ((m + 1) ^ 2 - 1) = p0, TauCeti.qPochhammer q (q ^ 2) (m + 1) = pn,
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) = pd, qGenOneKPoch (m + 1) k q = kp
        at hd_poch ⊢
      field_simp [hq_ne, hX_ne, h1X, h1m_prev, hW_ne, h1q2XW, hd_poch]
    rw [hFn1, hFn, hGn1, hGn]
    have hrat :
        X ^ 2 * (1 - q * X) ^ 2 * (1 - q * W / X) / ((1 - X) ^ 2 * (1 - q ^ 2 * X * W)) - 1 =
          (X * (q * X ^ 2 - 1) * (1 - q * W) ^ 2) /
              (q * W * (1 - X) ^ 2 * (1 - q ^ 2 * X * W)) -
            (X * (q * X ^ 2 - 1) * (1 - q * W / X)) / (q * W * (1 - X) ^ 2) := by
      have hd1 : (1 - X) ^ 2 * (1 - q ^ 2 * X * W) ≠ 0 := mul_ne_zero (pow_ne_zero 2 h1X) h1q2XW
      have hd2 : q * W * (1 - X) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hq_ne hW_ne) (pow_ne_zero 2 h1X)
      have hd3 : q * W * (1 - X) ^ 2 * (1 - q ^ 2 * X * W) ≠ 0 := mul_ne_zero hd2 h1q2XW
      rw [div_sub_one hd1, div_sub_div _ _ hd3 hd2, div_eq_div_iff hd1 (mul_ne_zero hd3 hd2)]
      generalize hX_eq : X = x at hX_ne ⊢
      field_simp [hX_ne]; ring
    generalize hB : B = b
    clear hFn hFn1 hGn hGn1 hB B
    linear_combination b * hrat

/-- `IsWZPair` instance on `ℕ × ℕ` for `(qGenOneF, qGenOneG)` when `0 < ‖q‖ < 1`. -/
theorem isWZPair_qGenOne {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    IsWZPair (fun n k : ℕ ↦ qGenOneF n (k : ℂ) q) (fun n k : ℕ ↦ qGenOneG n (k : ℂ) q) := by
  rw [isWZPair_iff]
  intro n k; rw [Nat.cast_add, Nat.cast_one]
  refine qGenOne_wz_eq hq0 hq1 n ?_
  have h2k : (2 : ℂ) * (k : ℂ) = ((2 * k : ℕ) : ℂ) := by push_cast; ring
  rw [h2k, Complex.cpow_natCast, norm_pow]
  exact pow_le_one₀ hq0.le hq1.le

private lemma norm_qGenOneKPoch_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖qGenOneKPoch n k (q : ℂ)‖ ≤ C * B ^ n := by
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
  have hb1 : ‖TauCeti.qPochhammerInf qc (qc ^ 2) /
      TauCeti.qPochhammerInf (qc * w) (qc ^ 2)‖ ^ 2 ≤ C1 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact qGen_norm_qPochhammer_pos_k_ratio_le hq0 hq1 hq0.le hq1 (by rw [hqc_norm])
      (by rw [norm_mul, hqc_norm]; exact mul_le_of_le_one_right hq0.le hw)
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
  have hrew : qGenOneKPoch n k qc =
      (TauCeti.qPochhammerInf qc (qc ^ 2) / TauCeti.qPochhammerInf (qc * w) (qc ^ 2)) ^ 2 *
        (TauCeti.qPochhammerInf (qc ^ (2 + 2 * n) * w) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ (2 + 2 * n)) (qc ^ 2)) *
        (TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ)) * w) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ))) (qc ^ 2)) := by
    rw [qGenOneKPoch]
    dsimp only [w]
    rw [div_eq_mul_inv (_ ^ 2), mul_inv, inv_div, inv_div]
    ring
  rw [hrew, norm_mul, norm_mul, norm_pow]
  calc
    ‖TauCeti.qPochhammerInf qc (qc ^ 2) / TauCeti.qPochhammerInf (qc * w) (qc ^ 2)‖ ^ 2 *
        ‖TauCeti.qPochhammerInf (qc ^ (2 + 2 * n) * w) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ (2 + 2 * n)) (qc ^ 2)‖ *
        ‖TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ)) * w) (qc ^ 2) /
          TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ))) (qc ^ 2)‖
      ≤ C1 * C2 * (C3 * B0 ^ n) :=
        mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)) hb3 (norm_nonneg _)
          (by positivity)
    _ = (C1 * C2 * C3) * B0 ^ n := by ring

private lemma norm_qGenOneF_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖qGenOneF n k (q : ℂ)‖ ≤ C * B ^ n * q ^ (n ^ 2) := by
  let qc : ℂ := (q : ℂ)
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  obtain ⟨CN, hCN_pos, hCN⟩ := qGen_norm_qPochhammer_odd_even_cube_le hq0 hq1
  obtain ⟨CK, B0, hCK_pos, hB0, hCK⟩ := norm_qGenOneKPoch_le hq0 hq1
  refine ⟨(4 / q) * CN * CK, B0, by positivity, hB0, fun n k hk ↦ ?_⟩
  cases n with
  | zero => rw [qGenOneF_zero_left, norm_zero]; positivity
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
    have hq_exp : q ^ ((m + 1) ^ 2 - 1) = q ^ ((m + 1) ^ 2) / q := by
      rw [eq_div_iff hq0.ne', ← pow_succ]; congr 1
    have hpre : ‖(-1 : ℂ) ^ (m + 1) * (1 - qc) * qc ^ ((m + 1) ^ 2 - 1) *
        ((1 - qc ^ (2 * (m + 1))) ^ 2 / (1 - qc ^ (2 * (m + 1) - 1)))‖ ≤
        (4 / q) * q ^ ((m + 1) ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, norm_pow, hqc_norm, h1q_norm, hq_exp]
      calc (1 - q) * (q ^ ((m + 1) ^ 2) / q) *
            (‖1 - qc ^ (2 * (m + 1))‖ ^ 2 / ‖1 - qc ^ (2 * (m + 1) - 1)‖)
          ≤ (1 - q) * (q ^ ((m + 1) ^ 2) / q) * (4 / (1 - q)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hnum_le (sub_pos.mpr hq1) hden_ge) (by positivity)
        _ = (4 / q) * q ^ ((m + 1) ^ 2) := by field_simp [hq0.ne', (sub_pos.mpr hq1).ne']
    simp only [qGenOneF]
    rw [norm_mul, norm_mul, norm_mul]
    calc
      ‖(-1 : ℂ) ^ (m + 1) * (1 - qc) * qc ^ ((m + 1) ^ 2 - 1) *
          ((1 - qc ^ (2 * (m + 1))) ^ 2 / (1 - qc ^ (2 * (m + 1) - 1)))‖ *
        ‖TauCeti.qPochhammer qc (qc ^ 2) (m + 1) ^ 3 /
          TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) (m + 1) ^ 3‖ *
        ‖qc ^ (2 * k)‖ * ‖qGenOneKPoch (m + 1) k qc‖
        ≤ ((4 / q) * q ^ ((m + 1) ^ 2)) * CN * 1 * (CK * B0 ^ (m + 1)) :=
          mul_le_mul (mul_le_mul (mul_le_mul hpre (hCN (m + 1)) (norm_nonneg _) (by positivity))
            hw (norm_nonneg _) (by positivity)) (hCK (m + 1) hk) (norm_nonneg _) (by positivity)
      _ = ((4 / q) * CN * CK) * B0 ^ (m + 1) * q ^ ((m + 1) ^ 2) := by ring

private lemma norm_qGenOneG_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖qGenOneG n k (q : ℂ)‖ ≤ C * B ^ n * q ^ (n ^ 2) := by
  let qc : ℂ := (q : ℂ)
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  obtain ⟨CN, hCN_pos, hCN⟩ := qGen_norm_qPochhammer_odd_even_cube_le hq0 hq1
  obtain ⟨CK, B0, hCK_pos, hB0, hCK⟩ := norm_qGenOneKPoch_le hq0 hq1
  refine ⟨(4 / q ^ 2) * CN * CK, B0, by positivity, hB0, fun n k hk ↦ ?_⟩
  have hw : ‖qc ^ (2 * k)‖ ≤ 1 := qGen_norm_qc_cpow_two_mul_le_one hq0 hq1 hk
  have h1q_norm : ‖1 - qc‖ = 1 - q := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr hq1).le]
  have hnum_le : ‖qc ^ (4 * n + 1) - 1‖ ≤ 2 := by
    calc ‖qc ^ (4 * n + 1) - 1‖ ≤ ‖qc ^ (4 * n + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one, norm_pow, hqc_norm]
          linarith [pow_le_one₀ hq0.le hq1.le (n := 4 * n + 1)]
      _ = 2 := by norm_num
  have hden_ge : 1 - q ≤ ‖1 - qc ^ (2 * (n : ℤ) - 1)‖ :=
    qGen_one_sub_le_norm_one_sub_zpow hq0 hq1 (by omega)
  have hq_exp : q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) *
      ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ ≤ (2 / q ^ 2) * q ^ (n ^ 2) := by
    have htri : ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ ≤ 1 + q ^ (1 - 2 * (n : ℤ)) := by
      calc ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖
          ≤ ‖(1 : ℂ)‖ + ‖qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ := norm_sub_le _ _
        _ ≤ 1 + q ^ (1 - 2 * (n : ℤ)) := by
            rw [norm_one, norm_mul, norm_zpow, hqc_norm]
            linarith [mul_le_of_le_one_right (zpow_nonneg hq0.le (1 - 2 * (n : ℤ))) hw]
    have hle_sum : q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) * (1 + q ^ (1 - 2 * (n : ℤ))) ≤
        (2 / q ^ 2) * q ^ (n ^ 2) := by
      have h1 : q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) ≤ q ^ (n ^ 2) / q ^ 2 := by
        rw [← zpow_natCast q (n ^ 2), div_eq_mul_inv, ← zpow_natCast q 2,
          ← zpow_neg, ← zpow_add₀ hq0.ne']
        exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by push_cast; omega)
      have h2 : q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) * q ^ (1 - 2 * (n : ℤ)) ≤
          q ^ (n ^ 2) / q ^ 2 := by
        rw [← zpow_add₀ hq0.ne', ← zpow_natCast q (n ^ 2), div_eq_mul_inv, ← zpow_natCast q 2,
          ← zpow_neg, ← zpow_add₀ hq0.ne']
        exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by push_cast; omega)
      calc q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) * (1 + q ^ (1 - 2 * (n : ℤ)))
          = q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) +
              q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) * q ^ (1 - 2 * (n : ℤ)) := by ring
        _ ≤ q ^ (n ^ 2) / q ^ 2 + q ^ (n ^ 2) / q ^ 2 := add_le_add h1 h2
        _ = (2 / q ^ 2) * q ^ (n ^ 2) := by ring
    exact (mul_le_mul_of_nonneg_left htri (zpow_nonneg hq0.le _)).trans hle_sum
  rw [qGenOneG_eq_mul_KPoch (by rwa [hqc_norm]) (by rwa [hqc_norm]) n hw,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, norm_zpow, hqc_norm, h1q_norm]
  have hpre :
      (1 - q) * q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) *
        (‖qc ^ (4 * n + 1) - 1‖ / ‖1 - qc ^ (2 * (n : ℤ) - 1)‖) *
        ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ ≤ (4 / q ^ 2) * q ^ (n ^ 2) := by
    calc
      (1 - q) * q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) *
          (‖qc ^ (4 * n + 1) - 1‖ / ‖1 - qc ^ (2 * (n : ℤ) - 1)‖) *
          ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖
        ≤ (1 - q) * q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) * (2 / (1 - q)) *
            ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hnum_le (sub_pos.mpr hq1) hden_ge) (by positivity))
            (norm_nonneg _)
      _ = 2 * (q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) *
            ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖) := by
          field_simp [(sub_pos.mpr hq1).ne']
      _ ≤ 2 * ((2 / q ^ 2) * q ^ (n ^ 2)) :=
          mul_le_mul_of_nonneg_left hq_exp zero_le_two
      _ = (4 / q ^ 2) * q ^ (n ^ 2) := by ring
  calc
    (1 - q) * q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) *
        (‖qc ^ (4 * n + 1) - 1‖ / ‖1 - qc ^ (2 * (n : ℤ) - 1)‖) *
        ‖TauCeti.qPochhammer qc (qc ^ 2) n ^ 3 /
          TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) n ^ 3‖ *
        ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖ * ‖qGenOneKPoch n k qc‖
      = ((1 - q) * q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) *
          (‖qc ^ (4 * n + 1) - 1‖ / ‖1 - qc ^ (2 * (n : ℤ) - 1)‖) *
          ‖1 - qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)‖) *
        ‖TauCeti.qPochhammer qc (qc ^ 2) n ^ 3 /
          TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) n ^ 3‖ * ‖qGenOneKPoch n k qc‖ := by ring
    _ ≤ ((4 / q ^ 2) * q ^ (n ^ 2)) * CN * (CK * B0 ^ n) :=
        mul_le_mul (mul_le_mul hpre (hCN n) (norm_nonneg _) (by positivity)) (hCK n hk)
          (norm_nonneg _) (by positivity)
    _ = ((4 / q ^ 2) * CN * CK) * B0 ^ n * q ^ (n ^ 2) := by ring

/-- Row-wise vanishing `qGenOneF N k q → 0` as `N → ∞` for `q : ℝ` with `0 < q < 1` and
`0 ≤ k.re`. -/
theorem tendsto_qGenOneF_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℂ} (hk : 0 ≤ k.re) :
    Tendsto (fun N : ℕ ↦ qGenOneF N k (q : ℂ)) atTop (nhds 0) := by
  obtain ⟨C, B, hC, hB, hbound⟩ := norm_qGenOneF_le hq0 hq1
  refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ hbound N hk) ?_
  simpa [mul_assoc] using (tendsto_const_nhds (x := C)).mul
    (qGen_tendsto_pow_mul_rpow_sq_zero one_pos hq0 hq1 (zero_le_one.trans hB))

private lemma tendsto_sum_qGenOneF_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, qGenOneF N (k : ℂ) (q : ℂ)) atTop (nhds 0) := by
  obtain ⟨C, B, hC, hB, hbound⟩ := norm_qGenOneF_le hq0 hq1
  have hle : ∀ N : ℕ,
      ‖∑ k ∈ Finset.range N, qGenOneF N (k : ℂ) (q : ℂ)‖ ≤
        C * ((2 * B) ^ N * q ^ (1 * N ^ 2)) := fun N ↦ by
    calc ‖∑ k ∈ Finset.range N, qGenOneF N (k : ℂ) (q : ℂ)‖
        ≤ ∑ _k ∈ Finset.range N, (C * B ^ N * q ^ (N ^ 2)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hbound N (by simp))
      _ = (N : ℝ) * (C * B ^ N * q ^ (N ^ 2)) := by simp
      _ ≤ (2 : ℝ) ^ N * (C * B ^ N * q ^ (N ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)
            (by positivity)
      _ = C * ((2 * B) ^ N * q ^ (1 * N ^ 2)) := by rw [mul_pow]; ring
  refine squeeze_zero_norm' (Eventually.of_forall hle) ?_
  simpa using (tendsto_const_nhds (x := C)).mul
    (qGen_tendsto_pow_mul_rpow_sq_zero one_pos hq0 hq1 (by positivity))

private lemma differentiableOn_qGenOneG_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    DifferentiableOn ℂ (fun k : ℂ ↦ qGenOneG n k (q : ℂ)) {k : ℂ | 0 ≤ k.re} := by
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
  have hnum : DifferentiableOn ℂ (fun k : ℂ ↦
      TauCeti.qPochhammerInf qc (qc ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (2 + 2 * n) * qc ^ (2 * k)) (qc ^ 2)) {k : ℂ | 0 ≤ k.re} :=
    ((differentiableOn_const _).mul (hinf _)).mul (hinf _)
  have hden : DifferentiableOn ℂ (fun k : ℂ ↦
      TauCeti.qPochhammerInf (qc * qc ^ (2 * k)) (qc ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ))) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (2 + 2 * n)) (qc ^ 2)) {k : ℂ | 0 ≤ k.re} :=
    (((hinf qc).pow 2).mul (differentiableOn_const _)).mul (differentiableOn_const _)
  have hdiv : DifferentiableOn ℂ (fun k : ℂ ↦
      (TauCeti.qPochhammerInf qc (qc ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (qc ^ (1 - 2 * (n : ℤ)) * qc ^ (2 * k)) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (2 + 2 * n) * qc ^ (2 * k)) (qc ^ 2)) /
      (TauCeti.qPochhammerInf (qc * qc ^ (2 * k)) (qc ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (qc ^ (3 - 2 * (n : ℤ))) (qc ^ 2) *
        TauCeti.qPochhammerInf (qc ^ (2 + 2 * n)) (qc ^ 2))) {k : ℂ | 0 ≤ k.re} := by
    refine hnum.div hden fun k hk ↦ mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · refine pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 ?_)
      rw [norm_mul, hqc_norm]
      nlinarith [qGen_norm_qc_cpow_two_mul_le_one hq0 hq1 hk]
    · rw [show (3 - 2 * (n : ℤ)) = 2 * (1 - (n : ℤ)) + 1 by ring]
      exact qGen_qPochhammerInf_odd_zpow_ne_zero (by rwa [hqc_norm]) (by rwa [hqc_norm])
        (1 - (n : ℤ))
    · exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_pow, hqc_norm]; exact pow_lt_one₀ hq0.le hq1 (by omega))
  exact (differentiableOn_const _).mul hdiv

/-- Carlson specialization of `qGenOneG` at `k = 0` for `q : ℝ` with `0 < q < 1`. -/
theorem hasSum_qGenOneG_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ qGenOneG n 0 (q : ℂ)) (qGenOneG 0 (1 / 2) (q : ℂ)) := by
  let qc : ℂ := (q : ℂ)
  have hqc0 : 0 < ‖qc‖ := by rw [Complex.norm_of_nonneg hq0.le]; exact hq0
  have hqc1 : ‖qc‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  obtain ⟨C, B, hC, hB, hG_bound⟩ := norm_qGenOneG_le hq0 hq1
  refine hasSum_G_zero_eq_G_zero_one_half_of_wz
    (fun n k hk ↦ qGenOne_wz_eq hqc0 hqc1 n (qGen_norm_qc_cpow_two_mul_le_one hq0 hq1 hk))
    (fun _ ↦ qGenOneF_zero_left _ _)
    (fun hk ↦ tendsto_qGenOneF_atTop hq0 hq1 hk)
    (M := fun n : ℕ ↦ C * (B ^ n * q ^ (1 * n ^ 2)))
    ((qGen_summable_pow_mul_rpow_sq one_pos hq0 hq1 (zero_le_one.trans hB)).mul_left C)
    (fun n k hk ↦ by simpa [mul_assoc] using hG_bound n hk)
    (fun n ↦ (differentiableOn_qGenOneG_real hq0 hq1 n).mono fun _ (hk : 0 < _) ↦ le_of_lt hk)
    (fun n ↦ (differentiableOn_qGenOneG_real hq0 hq1 n).continuousOn)
    (fun n ↦ qGenOneG_succ_one_half hqc0 hqc1 n)

private lemma wzCompanionH_qGenOne_zero_eq_qGenOneTerm {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (n : ℕ) :
    wzCompanionH (fun i j : ℕ ↦ qGenOneF i (j : ℂ) q)
      (fun i j : ℕ ↦ qGenOneG i (j : ℂ) q) n 0 = qGenOneTerm n q := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have h2n : q ^ (2 * ((n : ℕ) : ℂ)) = (q ^ 2) ^ n := by
    rw [show (2 : ℂ) * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast, pow_mul]
  let X : ℂ := q ^ (2 * n)
  have hX_ne : X ≠ 0 := pow_ne_zero _ hq_ne
  have h1qX : 1 - q * X ≠ 0 := by
    have hp : q * X = q ^ (2 * n + 1) := by dsimp only [X]; ring
    rw [hp]; exact qGen_one_sub_pow_ne_zero hq1 (by omega)
  have h1q2X : 1 - q ^ 2 * X ≠ 0 := by
    have hp : q ^ 2 * X = q ^ (2 * n + 2) := by dsimp only [X]; ring
    rw [hp]; exact qGen_one_sub_pow_ne_zero hq1 (by omega)
  have h1qX2 : 1 - q ^ 2 * X ^ 2 ≠ 0 := by
    have hp : q ^ 2 * X ^ 2 = q ^ (4 * n + 2) := by dsimp only [X]; ring
    rw [hp]; exact qGen_one_sub_pow_ne_zero hq1 (by omega)
  have h1m : 1 - q ^ (2 * (n : ℤ) - 1) ≠ 0 := by
    rw [show (2 * (n : ℤ) - 1) = 2 * ((n : ℤ) - 1) + 1 by ring]
    exact qGen_one_sub_odd_zpow_ne_zero hq0 hq1 ((n : ℤ) - 1)
  have h1m_neg : 1 - q ^ (1 - 2 * (n : ℤ)) ≠ 0 := by
    rw [show (1 - 2 * (n : ℤ)) = 2 * (-(n : ℤ)) + 1 by ring]
    exact qGen_one_sub_odd_zpow_ne_zero hq0 hq1 (-(n : ℤ))
  have hp1 : TauCeti.qPochhammer q (q ^ 2) n ≠ 0 := by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
    have hp : q ^ (2 * j + 1) = 1 := by rw [pow_succ', pow_mul]; exact h
    exact qGen_one_sub_pow_ne_zero hq1 (by omega : 0 < 2 * j + 1) (by rw [hp, sub_self])
  have hp2 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := qGen_qPochhammer_even_sq_ne_zero hq1 n
  have hp3 : TauCeti.qPochhammer (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n ≠ 0 := by
    rw [qPochhammer_one_sub_two_mul hq_ne n]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hq_ne)) hp1
  have hp4 : TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n ≠ 0 := by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
    have hp : q ^ (2 + 2 * n + 2 * j) = 1 := by rw [pow_add, pow_mul]; exact h
    exact qGen_one_sub_pow_ne_zero hq1 (by omega : 0 < 2 + 2 * n + 2 * j) (by rw [hp, sub_self])
  have hp_inf_q : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq1
  have hp_inf_3 : TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) ≠ 0 := by
    rw [show (3 - 2 * (n : ℤ)) = 2 * (1 - (n : ℤ)) + 1 by ring]
    exact qGen_qPochhammerInf_odd_zpow_ne_zero hq0 hq1 (1 - (n : ℤ))
  have hp4' : TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n ≠ 0 := by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
    have hp : q ^ (4 + 2 * n + 2 * j) = 1 := by rw [pow_add, pow_mul]; exact h
    exact qGen_one_sub_pow_ne_zero hq1 (by omega : 0 < 4 + 2 * n + 2 * j) (by rw [hp, sub_self])
  have harg1 : q ^ (1 - 2 * (n : ℤ)) * (q ^ 2) ^ n = q := by
    rw [← pow_mul, ← zpow_natCast q (2 * n), ← zpow_add₀ hq_ne,
      show 1 - 2 * (n : ℤ) + ((2 * n : ℕ) : ℤ) = 1 by omega, zpow_one]
  have hK_n1 : qGenOneKPoch (n + 1) (n : ℂ) q =
      TauCeti.qPochhammer q (q ^ 2) n ^ 2 /
        (TauCeti.qPochhammer (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n) := by
    have h3 : (3 : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) = 1 - 2 * (n : ℤ) := by push_cast; ring
    have h4 : 2 + 2 * (n + 1) = 4 + 2 * n := by omega
    rw [qGenOneKPoch, h2n, h3, h4,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q n,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ (1 - 2 * (n : ℤ))) n,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ (4 + 2 * n)) n, harg1]
    have hq_n : TauCeti.qPochhammerInf (q * (q ^ 2) ^ n) (q ^ 2) ≠ 0 := by
      refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 ?_
      rw [norm_mul, norm_pow, norm_pow, ← pow_mul]
      nlinarith [norm_nonneg q, pow_le_one₀ (norm_nonneg q) hq1.le (n := 2 * n)]
    have h4_n : TauCeti.qPochhammerInf ((q ^ 2) ^ n * q ^ (4 + 2 * n)) (q ^ 2) ≠ 0 := by
      refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 ?_
      rw [mul_comm, ← pow_mul, ← pow_add, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    field_simp [hp1, hp3, hp4', hq_n, hp_inf_q, h4_n]
  have hP4_shift : TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n * (1 - q ^ 2 * X) =
      TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n * (1 - q ^ 2 * X ^ 2) := by
    have h1 : TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) (n + 1) =
        (1 - q ^ 2 * X) * TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n := by
      rw [TauCeti.qPochhammer_succ_left]
      congr 2
      · rw [pow_add]
      · rw [← pow_add]; congr 1; omega
    have h2 : TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) (n + 1) =
        TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n * (1 - q ^ 2 * X ^ 2) := by
      rw [TauCeti.qPochhammer_succ]
      congr 2
      rw [pow_add, ← pow_mul]; dsimp only [X]; ring
    calc TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n * (1 - q ^ 2 * X)
        = (1 - q ^ 2 * X) * TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n := by ring
      _ = TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) (n + 1) := h1.symm
      _ = TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n * (1 - q ^ 2 * X ^ 2) := h2
  have hG_nn : qGenOneG n (n : ℂ) q =
      (-1 : ℂ) ^ n * (1 - q) * q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) *
        ((q ^ (4 * n + 1) - 1) / (1 - q ^ (2 * (n : ℤ) - 1))) *
        (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3) *
        ((TauCeti.qPochhammer q (q ^ 2) n ^ 2 * (1 - q ^ (1 - 2 * (n : ℤ)))) /
          (TauCeti.qPochhammer (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n)) := by
    have hsh_neg : TauCeti.qPochhammerInf (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) =
        (1 - q ^ (1 - 2 * (n : ℤ))) *
          TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) := by
      rw [TauCeti.qPochhammerInf_eq_mul_shift hq2]
      congr 2; rw [← zpow_natCast q 2, ← zpow_add₀ hq_ne]; congr 1; ring
    have h3_eq : TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) =
        TauCeti.qPochhammer (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n *
          TauCeti.qPochhammerInf q (q ^ 2) / (1 - q ^ (1 - 2 * (n : ℤ))) := by
      refine eq_div_of_mul_eq h1m_neg ?_
      calc TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) * (1 - q ^ (1 - 2 * (n : ℤ)))
          = (1 - q ^ (1 - 2 * (n : ℤ))) *
              TauCeti.qPochhammerInf (q ^ (3 - 2 * (n : ℤ))) (q ^ 2) := mul_comm _ _
        _ = TauCeti.qPochhammerInf (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) := hsh_neg.symm
        _ = TauCeti.qPochhammer (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n *
              TauCeti.qPochhammerInf q (q ^ 2) := by
            rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ (1 - 2 * (n : ℤ))) n, harg1]
    have h1_eq : TauCeti.qPochhammerInf q (q ^ 2) ^ 2 =
        (TauCeti.qPochhammer q (q ^ 2) n *
          TauCeti.qPochhammerInf (q * (q ^ 2) ^ n) (q ^ 2)) ^ 2 := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q n]
    rw [qGenOneG, h2n, harg1, h1_eq, h3_eq,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ (2 + 2 * n)) n]
    have hq_n : TauCeti.qPochhammerInf (q * (q ^ 2) ^ n) (q ^ 2) ≠ 0 := by
      refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 ?_
      rw [norm_mul, norm_pow, norm_pow, ← pow_mul]
      nlinarith [norm_nonneg q, pow_le_one₀ (norm_nonneg q) hq1.le (n := 2 * n)]
    have h4_n : TauCeti.qPochhammerInf ((q ^ 2) ^ n * q ^ (2 + 2 * n)) (q ^ 2) ≠ 0 := by
      refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 ?_
      rw [mul_comm, ← pow_mul, ← pow_add, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    field_simp [hp2, hp3, hp4, h1m, h1m_neg, hp_inf_q, hq_n, h4_n]
  have hinv_sub := qGen_qPochhammer_inv_mul_one_sub hq_ne n
  have hexp_f : q ^ ((n + 1) ^ 2 - 1) = q ^ (n ^ 2) * X := by
    have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    rw [show (n + 1) ^ 2 - 1 = n ^ 2 + 2 * n by omega, pow_add]
  have hexp_g : q ^ ((n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) = q ^ (n ^ 2) * X / q ^ 2 := by
    dsimp only [X]
    rw [div_eq_mul_inv, ← zpow_natCast q (n ^ 2), ← zpow_natCast q (2 * n),
      ← zpow_natCast q 2, ← zpow_neg, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
    congr 1
  have hneg_rel : (1 - q ^ (1 - 2 * (n : ℤ))) / (1 - q ^ (2 * (n : ℤ) - 1)) = -q / X := by
    have h1 : q ^ (1 - 2 * (n : ℤ)) = q / X := by
      rw [div_eq_mul_inv]; dsimp only [X]
      rw [← zpow_natCast q (2 * n), ← zpow_neg, ← zpow_one_add₀ hq_ne]; congr 1
    have h2 : q ^ (2 * (n : ℤ) - 1) = X / q := by
      rw [div_eq_mul_inv]; dsimp only [X]
      rw [← zpow_natCast q (2 * n), ← zpow_neg_one, ← zpow_add₀ hq_ne]; congr 1
    rw [div_eq_iff h1m, h1, h2, mul_sub, mul_one, neg_div, neg_mul, div_mul_div_comm,
      mul_comm q X, div_self (mul_ne_zero hX_ne hq_ne)]
    ring
  have h2n1 : q ^ (1 + 2 * n) = q * X := by rw [pow_add, pow_one]
  have h1qX_add : 1 + q ^ (1 + 2 * n) = 1 + q * X := by rw [h2n1]
  have h4n1 : q ^ (1 + 4 * n) = q * X ^ 2 := by
    rw [pow_add, pow_one, show 4 * n = 2 * n * 2 by ring, pow_mul]
  have h4n1' : q ^ (4 * n + 1) = q * X ^ 2 := by rw [add_comm]; exact h4n1
  have h2n1_sub : 1 - q ^ (2 * (n + 1) - 1) = 1 - q * X := by
    rw [show 2 * (n + 1) - 1 = 1 + 2 * n by omega, h2n1]
  have h2n2 : 1 - q ^ (2 * (n + 1)) = 1 - q ^ 2 * X := by
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
  have hp1_s : TauCeti.qPochhammer q (q ^ 2) (n + 1) =
      TauCeti.qPochhammer q (q ^ 2) n * (1 - q * X) := by
    rw [TauCeti.qPochhammer_succ, ← pow_mul]
  have hp2_s : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ 2 * X) := by
    rw [TauCeti.qPochhammer_succ, ← pow_mul]
  have h2nX : q ^ (2 * (n : ℂ)) = X := by rw [h2n, ← pow_mul]
  have h1_prev_eq : (1 - q ^ (-1 + 2 * (n : ℤ))) = (1 - q ^ (2 * (n : ℤ) - 1)) := by
    rw [show (-1 + 2 * (n : ℤ)) = 2 * (n : ℤ) - 1 by ring]
  have h1qX_p : 1 + q * X ≠ 0 := by
    rw [← h1qX_add]; exact qGen_one_add_pow_ne_zero hq1 (by omega)
  rw [wzCompanionH_def, add_zero, hG_nn]
  simp only [qGenOneF]
  rw [pow_succ (-1 : ℂ) n, h2nX, hK_n1, hexp_f, h2n1_sub, h2n2, hp1_s, hp2_s, hexp_g, h4n1',
    qGenOneTerm, h1_prev_eq, h1qX_add, h4n1, h2n1]
  have hP4_eq : TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n =
      TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n * (1 - q ^ 2 * X ^ 2) / (1 - q ^ 2 * X) :=
    eq_div_of_mul_eq h1q2X hP4_shift
  have hPinv_eq : TauCeti.qPochhammer q⁻¹ (q ^ 2) n =
      -(1 - q) / q * TauCeti.qPochhammer q (q ^ 2) n / (1 - q ^ (2 * (n : ℤ) - 1)) :=
    eq_div_of_mul_eq h1m hinv_sub
  have h1m_neg_eq : 1 - q ^ (1 - 2 * (n : ℤ)) =
      (-q / X) * (1 - q ^ (2 * (n : ℤ) - 1)) :=
    (div_eq_iff h1m).mp hneg_rel
  rw [hP4_eq, hPinv_eq, h1m_neg_eq]
  have h1qX2_fac : 1 - q ^ 2 * X ^ 2 = (1 - q * X) * (1 + q * X) := by ring
  rw [h1qX2_fac]
  generalize hX_eq : X = x at hX_ne h1qX h1q2X h1qX_p ⊢
  generalize (-1 : ℂ) ^ n = s, q ^ (n ^ 2) = qn2,
    TauCeti.qPochhammer q (q ^ 2) n = p1, TauCeti.qPochhammer (q ^ 2) (q ^ 2) n = p2,
    TauCeti.qPochhammer (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n = p3,
    TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n = p4,
    q ^ (2 * (n : ℤ) - 1) = qm
    at h1m hp1 hp2 hp3 hp4 ⊢
  field_simp [hq_ne, hX_ne, h1qX, h1q2X, h1qX_p, h1m, hp1, hp2, hp3, hp4]; ring

private lemma differentiableOn_tsum_qGenOneTerm :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, qGenOneTerm n q)
      {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} ∧
      ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 → Summable (fun n : ℕ ↦ qGenOneTerm n q) := by
  have hsimp : ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 → ∀ n : ℕ,
      q * qGenOneTerm n q =
        -(1 - q) * q ^ (2 * n ^ 2) *
          ((2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) / (1 + q ^ (1 + 2 * n))) *
          (TauCeti.qPochhammer q (q ^ 2) n ^ 4 /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
              TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n)) := by
    intro q hq0 hq1 n
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
    have h1m : 1 - q ^ (2 * (n : ℤ) - 1) ≠ 0 := by
      rw [show (2 * (n : ℤ) - 1) = 2 * ((n : ℤ) - 1) + 1 by ring]
      exact qGen_one_sub_odd_zpow_ne_zero hq0 hq1 ((n : ℤ) - 1)
    have h1m' : 1 - q ^ (-1 + 2 * (n : ℤ)) = 1 - q ^ (2 * (n : ℤ) - 1) := by
      rw [show (-1 + 2 * (n : ℤ)) = 2 * (n : ℤ) - 1 by ring]
    have hp1 : TauCeti.qPochhammer q (q ^ 2) n ≠ 0 := by
      refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
      have hp : q ^ (2 * j + 1) = 1 := by rw [pow_succ', pow_mul]; exact h
      exact qGen_one_sub_pow_ne_zero hq1 (by omega : 0 < 2 * j + 1) (by rw [hp, sub_self])
    have hp2 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := qGen_qPochhammer_even_sq_ne_zero hq1 n
    have hp4 : TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n ≠ 0 := by
      refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
      have hp : q ^ (2 + 2 * n + 2 * j) = 1 := by rw [pow_add, pow_mul]; exact h
      exact qGen_one_sub_pow_ne_zero hq1 (by omega : 0 < 2 + 2 * n + 2 * j) (by rw [hp, sub_self])
    have hs_neg : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hqn2 : q ^ (-(n : ℤ) ^ 2) ≠ 0 := zpow_ne_zero _ hq_ne
    have hq_pow : q ^ (n ^ 2) / q ^ (-(n : ℤ) ^ 2) = q ^ (2 * n ^ 2) := by
      rw [← zpow_natCast q (n ^ 2), ← zpow_sub₀ hq_ne, ← zpow_natCast q (2 * n ^ 2)]
      congr 1; push_cast; ring
    rw [qGenOneTerm, h1m',
      eq_div_of_mul_eq h1m (qGen_qPochhammer_inv_mul_one_sub hq_ne n),
      qPochhammer_one_sub_two_mul hq_ne n]
    have h1a : 1 + q ^ (1 + 2 * n) ≠ 0 := qGen_one_add_pow_ne_zero hq1 (by omega)
    calc q * ((-1 : ℂ) ^ n * q ^ (n ^ 2) *
          ((1 - q ^ (2 * (n : ℤ) - 1)) * (2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) /
            (1 + q ^ (1 + 2 * n))) *
          ((-(1 - q) / q * TauCeti.qPochhammer q (q ^ 2) n / (1 - q ^ (2 * (n : ℤ) - 1))) *
            TauCeti.qPochhammer q (q ^ 2) n ^ 4 /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
              ((-1 : ℂ) ^ n * q ^ (-(n : ℤ) ^ 2) * TauCeti.qPochhammer q (q ^ 2) n) *
              TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n)))
        = -(1 - q) * (q ^ (n ^ 2) / q ^ (-(n : ℤ) ^ 2)) *
            ((2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) / (1 + q ^ (1 + 2 * n))) *
            (TauCeti.qPochhammer q (q ^ 2) n ^ 4 /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
                TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n)) := by
          field_simp [hq_ne, h1m, h1a, hp1, hp2, hp4, hs_neg, hqn2]
      _ = -(1 - q) * q ^ (2 * n ^ 2) *
            ((2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) / (1 + q ^ (1 + 2 * n))) *
            (TauCeti.qPochhammer q (q ^ 2) n ^ 4 /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
                TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n)) := by rw [hq_pow]
  let g : ℕ → ℂ → ℂ := fun n q ↦
    -(1 - q) * q ^ (2 * n ^ 2) *
      ((2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1) / (1 + q ^ (1 + 2 * n))) *
      (TauCeti.qPochhammer q (q ^ 2) n ^ 4 /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
          TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n))
  have hg_diff : ∀ n : ℕ, DifferentiableOn ℂ (g n) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
    intro n
    let U : Set ℂ := {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}
    have hp1 :=
      (qGen_differentiableOn_qPochhammer (U := U) differentiableOn_id
        (differentiableOn_id.pow 2) n).pow 4
    have hp2 :=
      (qGen_differentiableOn_qPochhammer (U := U)
        (differentiableOn_id.pow 2) (differentiableOn_id.pow 2) n).pow 3
    have hp4 := qGen_differentiableOn_qPochhammer (U := U)
      (differentiableOn_id.pow (2 + 2 * n)) (differentiableOn_id.pow 2) n
    refine (((((differentiableOn_const 1).sub differentiableOn_id).neg).mul
        (differentiableOn_id.pow (2 * n ^ 2))).mul ?_).mul (hp1.div (hp2.mul hp4) fun q hq ↦ ?_)
    · refine DifferentiableOn.div ?_
          ((differentiableOn_const 1).add (differentiableOn_id.pow (1 + 2 * n)))
          fun q hq ↦ qGen_one_add_pow_ne_zero hq.2 (by omega)
      exact (((differentiableOn_const 2).mul (differentiableOn_id.pow (1 + 4 * n))).sub
        (differentiableOn_id.pow (1 + 2 * n))).sub (differentiableOn_const 1)
    · refine mul_ne_zero (pow_ne_zero 3 (qGen_qPochhammer_even_sq_ne_zero hq.2 n)) ?_
      refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
      have hp : q ^ (2 + 2 * n + 2 * j) = 1 := by rw [pow_add, pow_mul]; exact h
      exact qGen_one_sub_pow_ne_zero hq.2 (by omega : 0 < 2 + 2 * n + 2 * j) (by rw [hp, sub_self])
  have hg_bound : ∀ {r : ℝ}, 0 < r → r < 1 →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ (n : ℕ) {q : ℂ}, 0 < ‖q‖ → ‖q‖ ≤ r → ‖g n q‖ ≤ M n := by
    intro r hr0 hr1
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hr2_norm : ‖r ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hr2
    have hden_pos : 0 < TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) :=
      qGen_qPochhammerInf_real_pos (by positivity) (by positivity) hr2 hr2
    let C : ℝ := 2 * (4 / (1 - r)) *
      (Real.exp (r / (1 - r ^ 2)) ^ 4 / TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ^ 4)
    refine ⟨fun n ↦ C * ((1 : ℝ) ^ n * r ^ (2 * n ^ 2)),
      (qGen_summable_pow_mul_rpow_sq (by norm_num : 0 < 2) hr0 hr1 zero_le_one).mul_left C,
      fun n q hq0 hqr ↦ ?_⟩
    have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hqr hr1
    have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
    have hnum_p : ‖TauCeti.qPochhammer q (q ^ 2) n‖ ≤ Real.exp (r / (1 - r ^ 2)) := by
      refine (QCalculus.norm_qPochhammer_le_exp q hq2 n).trans
        (Real.exp_le_exp.mpr (div_le_div₀ (by positivity) hqr (sub_pos.mpr hr2) ?_))
      rw [norm_pow]; nlinarith [norm_nonneg q]
    have hden_le : ∀ a : ℂ, ‖a‖ ≤ r ^ 2 →
        TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ≤ ‖TauCeti.qPochhammer a (q ^ 2) n‖ := by
      intro a ha
      have hinf_eq := TauCeti.qPochhammerInf_eq_qPochhammer_mul hr2_norm (r ^ 2) n
      have htail : TauCeti.qPochhammerInf (r ^ 2 * (r ^ 2) ^ n) (r ^ 2) ≤ 1 := by
        refine le_of_tendsto' (TauCeti.tendsto_qPochhammer hr2_norm _) fun m ↦ ?_
        rw [TauCeti.qPochhammer_def]
        refine Finset.prod_le_one₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
        · have hle : r ^ 2 * (r ^ 2) ^ n * (r ^ 2) ^ j ≤ 1 := by
            calc r ^ 2 * (r ^ 2) ^ n * (r ^ 2) ^ j ≤ 1 * 1 * 1 :=
                  mul_le_mul (mul_le_mul hr2.le (pow_le_one₀ (by positivity) hr2.le)
                    (by positivity) zero_le_one) (pow_le_one₀ (by positivity) hr2.le)
                    (by positivity) (by positivity)
              _ = 1 := by norm_num
          linarith
        · have hpos : 0 ≤ r ^ 2 * (r ^ 2) ^ n * (r ^ 2) ^ j := by positivity
          linarith
      have hfin_nonneg : 0 ≤ TauCeti.qPochhammer (r ^ 2) (r ^ 2) n :=
        (TauCeti.qPochhammer_pos hr2 (by positivity) hr2.le n).le
      have hfin_le : TauCeti.qPochhammer (r ^ 2) (r ^ 2) n ≤
          ‖TauCeti.qPochhammer a (q ^ 2) n‖ := by
        rw [TauCeti.qPochhammer_def, qGen_norm_qPochhammer_eq_prod]
        refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
        · have hle : r ^ 2 * (r ^ 2) ^ j ≤ 1 := by
            calc r ^ 2 * (r ^ 2) ^ j ≤ 1 * 1 :=
                  mul_le_mul hr2.le (pow_le_one₀ (by positivity) hr2.le)
                    (by positivity) zero_le_one
              _ = 1 := mul_one 1
          linarith
        · have hrev := norm_sub_norm_le (1 : ℂ) (a * (q ^ 2) ^ j)
          have hmul : ‖a * (q ^ 2) ^ j‖ ≤ r ^ 2 * (r ^ 2) ^ j := by
            rw [norm_mul, norm_pow, norm_pow]
            exact mul_le_mul ha
              (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg q]) j)
              (by positivity) (by positivity)
          rw [norm_one] at hrev; linarith
      nlinarith
    have h1q : ‖-(1 - q)‖ ≤ 2 := by
      rw [norm_neg]
      calc ‖1 - q‖ ≤ ‖(1 : ℂ)‖ + ‖q‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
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
    have hrat_den : 1 - r ≤ ‖1 + q ^ (1 + 2 * n)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (-q ^ (1 + 2 * n))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at hrev
      have hle : ‖q‖ ^ (1 + 2 * n) ≤ r := by
        rw [pow_add, pow_one]
        exact (mul_le_mul hqr (pow_le_one₀ (norm_nonneg q) hq1.le)
          (pow_nonneg (norm_nonneg q) _) hr0.le).trans (by rw [mul_one])
      linarith
    have hp4_le : TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ≤
        ‖TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n‖ :=
      hden_le _ (by
        rw [norm_pow, pow_add]
        calc ‖q‖ ^ 2 * ‖q‖ ^ (2 * n) ≤ ‖q‖ ^ 2 :=
              mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq1.le)
          _ ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg q) hqr 2)
    have hp2_le : TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ≤
        ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ :=
      hden_le _ (by rw [norm_pow]; nlinarith [norm_nonneg q])
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_div, norm_mul, norm_pow, norm_pow, norm_pow]
    calc
      ‖-(1 - q)‖ * ‖q‖ ^ (2 * n ^ 2) *
          (‖2 * q ^ (1 + 4 * n) - q ^ (1 + 2 * n) - 1‖ / ‖1 + q ^ (1 + 2 * n)‖) *
          (‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 4 /
            (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3 *
              ‖TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n‖))
        ≤ 2 * r ^ (2 * n ^ 2) * (4 / (1 - r)) *
            (Real.exp (r / (1 - r ^ 2)) ^ 4 /
              (TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ^ 3 *
                TauCeti.qPochhammerInf (r ^ 2) (r ^ 2))) :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul h1q (pow_le_pow_left₀ (norm_nonneg q) hqr _) (by positivity) zero_le_two)
              (div_le_div₀ (by positivity) hrat_num (sub_pos.mpr hr1) hrat_den)
              (by positivity) (by positivity))
            (div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hnum_p 4)
              (by positivity) (mul_le_mul (pow_le_pow_left₀ hden_pos.le hp2_le 3) hp4_le
                hden_pos.le (by positivity)))
            (by positivity) (by positivity)
      _ = C * ((1 : ℝ) ^ n * r ^ (2 * n ^ 2)) := by dsimp only [C]; ring
  obtain ⟨hg_tsum_diff, hg_sum⟩ := qGen_differentiableOn_tsum_puncturedUnitDisk hg_diff hg_bound
  have htsum_eq : Set.EqOn (fun q : ℂ ↦ ∑' n : ℕ, qGenOneTerm n q)
      (fun q : ℂ ↦ q⁻¹ * ∑' n : ℕ, g n q) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
    intro q hq
    dsimp only
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq.1
    have hcongr : (fun n : ℕ ↦ g n q) = fun n ↦ q * qGenOneTerm n q :=
      funext fun n ↦ (hsimp hq.1 hq.2 n).symm
    rw [hcongr, tsum_mul_left, inv_mul_cancel_left₀ hq_ne]
  refine ⟨?_, ?_⟩
  · refine ((differentiableOn_id.inv
        fun _ (hq : _ ∈ {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}) ↦ norm_pos_iff.mp hq.1).mul
      hg_tsum_diff).congr htsum_eq
  · intro q hq0 hq1
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
    have hcongr : (fun n : ℕ ↦ qGenOneTerm n q) = fun n ↦ q⁻¹ * g n q :=
      funext fun n ↦ by dsimp only [g]; rw [← hsimp hq0 hq1 n, inv_mul_cancel_left₀ hq_ne]
    rw [hcongr]
    exact (hg_sum hq0 hq1).mul_left q⁻¹

/-- Diagonal companion series evaluation for Theorem 5 on the real interval `(0, 1)`. -/
theorem hasSum_qGenOneH_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ qGenOneTerm n (q : ℂ))
      (((1 - (q : ℂ)) ^ 2 * (1 + (q : ℂ)) / (q : ℂ)) * rhsRatioTwo (q : ℂ)) := by
  let qc : ℂ := (q : ℂ)
  have hqc0 : 0 < ‖qc‖ := by rw [Complex.norm_of_nonneg hq0.le]; exact hq0
  have hqc1 : ‖qc‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have hG := hasSum_qGenOneG_zero hq0 hq1
  rw [qGenOneG_zero_one_half hqc0 hqc1] at hG
  have hH := hasSum_wzCompanionH_of_hasSum_G (isWZPair_qGenOne hqc0 hqc1)
    (by simpa only [Nat.cast_zero] using hG)
    ((differentiableOn_tsum_qGenOneTerm.2 hqc0 hqc1).congr fun n ↦
      (wzCompanionH_qGenOne_zero_eq_qGenOneTerm hqc0 hqc1 n).symm)
    (tendsto_sum_qGenOneF_atTop hq0 hq1)
  exact hH.congr_fun fun n ↦ (wzCompanionH_qGenOne_zero_eq_qGenOneTerm hqc0 hqc1 n).symm

/-- **Theorem 5 (`\label{Theoremposquart1}` and Section 1.2)**:
For all complex `q` in the punctured open unit disk `0 < ‖q‖ ∧ ‖q‖ < 1`,
$$\sum_{n=0}^{\infty} (-1)^n q^{n^2} \frac{(1 - q^{2n-1})(2q^{4n+1} - q^{2n+1} - 1)}{1 + q^{2n+1}}
\frac{(q^{-1}; q^2)_n (q; q^2)_n^4}{(q^2; q^2)_n^3 (q^{1-2n}; q^2)_n (q^{2+2n}; q^2)_n}
= \frac{(1 - q)^2 (1 + q)}{q}
\left[\begin{smallmatrix} q, q \\ q^2, q^3 \end{smallmatrix} \mid q^2\right]_{1/2}.$$ -/
theorem theorem_posquart1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ qGenOneTerm n q) (((1 - q) ^ 2 * (1 + q) / q) * rhsRatioTwo q) := by
  let U : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
  have hrhs_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ ((1 - z) ^ 2 * (1 + z) / z) * rhsRatioTwo z) U := by
    refine (((((differentiableOn_const 1).sub differentiableOn_id).pow 2).mul
      ((differentiableOn_const 1).add differentiableOn_id)).div
      differentiableOn_id fun _ (hz : _ ∈ U) ↦ norm_pos_iff.mp hz.1).mul ?_
    exact differentiableOn_rhsRatioTwo.mono fun _ (hz : _ ∈ U) ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hz.2
  have heq_Ioo : ∀ r : ℝ, 0 < r → r < 1 →
      (∑' n : ℕ, qGenOneTerm n (r : ℂ)) =
        ((1 - (r : ℂ)) ^ 2 * (1 + (r : ℂ)) / (r : ℂ)) * rhsRatioTwo (r : ℂ) :=
    fun r hr0 hr1 ↦ (hasSum_qGenOneH_zero hr0 hr1).tsum_eq
  have heq_q := eqOn_puncturedUnitDisk_of_eqOn_Ioo differentiableOn_tsum_qGenOneTerm.1 hrhs_diff
    heq_Ioo hq0 hq1
  rw [← heq_q]
  exact (differentiableOn_tsum_qGenOneTerm.2 hq0 hq1).hasSum

/-! ### Genuine-Carrier Counterexample at `q = 0` (Erratum 1) -/

/-- Evaluation of `qGenOneTerm 0 0` at `q = 0`. -/
theorem qGenOneTerm_zero_zero : qGenOneTerm 0 0 = -1 := by
  rw [qGenOneTerm]
  norm_num [TauCeti.qPochhammer_zero]

/-- Vanishing of `qGenOneTerm (m + 1) 0` for every `m : ℕ` at `q = 0`. -/
theorem qGenOneTerm_succ_zero (m : ℕ) : qGenOneTerm (m + 1) 0 = 0 := by
  have hne : (m + 1) ^ 2 ≠ 0 := by positivity
  rw [qGenOneTerm, zero_pow hne]
  ring

/-- At `q = 0`, the left-hand side series `∑_{n=0}^∞ qGenOneTerm n 0` converges to `-1`. -/
theorem hasSum_qGenOneTerm_zero : HasSum (fun n : ℕ ↦ qGenOneTerm n 0) (-1) := by
  rw [← qGenOneTerm_zero_zero]
  refine hasSum_single 0 fun n hn ↦ ?_
  cases n with
  | zero => exact absurd rfl hn
  | succ m => exact qGenOneTerm_succ_zero m

/-- At `q = 0` (which satisfies `‖(0 : ℂ)‖ < 1`), the series `∑_{n=0}^∞ qGenOneTerm n 0` does not
converge to the right-hand side `((1 - 0) ^ 2 * (1 + 0) / 0) * rhsRatioTwo 0`. -/
theorem not_hasSum_qGenOneTerm_zero :
    ¬ HasSum (fun n : ℕ ↦ qGenOneTerm n 0)
        (((1 - (0 : ℂ)) ^ 2 * (1 + (0 : ℂ)) / (0 : ℂ)) * rhsRatioTwo 0) := by
  intro h
  have hrhs : (((1 - (0 : ℂ)) ^ 2 * (1 + (0 : ℂ)) / (0 : ℂ)) * rhsRatioTwo 0) = 0 := by
    rw [div_zero, zero_mul]
  rw [hrhs] at h
  have heq : (-1 : ℂ) = 0 := hasSum_qGenOneTerm_zero.unique h
  norm_num at heq

/-- Complete origin counterexample witness at `q = 0` for Section 1.2 and Theorem 5: `‖(0 : ℂ)‖
< 1`, the `n = 0` summand equals `-1`, all `n ≥ 1`
summands vanish, `HasSum (fun n ↦ qGenOneTerm n 0) (-1)`, the right-hand side evaluates to `0`,
and the Theorem 5 identity fails at `q = 0`. -/
theorem qGenOne_zero_counterexample :
    ‖(0 : ℂ)‖ < 1 ∧
      (qGenOneTerm 0 0 = -1 ∧ ∀ m : ℕ, qGenOneTerm (m + 1) 0 = 0) ∧
      HasSum (fun n : ℕ ↦ qGenOneTerm n 0) (-1) ∧
      (((1 - (0 : ℂ)) ^ 2 * (1 + (0 : ℂ)) / (0 : ℂ)) * rhsRatioTwo 0) = 0 ∧
      ¬ HasSum (fun n : ℕ ↦ qGenOneTerm n 0)
          (((1 - (0 : ℂ)) ^ 2 * (1 + (0 : ℂ)) / (0 : ℂ)) * rhsRatioTwo 0) :=
  ⟨by simp, ⟨qGenOneTerm_zero_zero, qGenOneTerm_succ_zero⟩, hasSum_qGenOneTerm_zero,
    by rw [div_zero, zero_mul], not_hasSum_qGenOneTerm_zero⟩

end Theorem5QGenOne

end Papers.arxiv_2509_05897
