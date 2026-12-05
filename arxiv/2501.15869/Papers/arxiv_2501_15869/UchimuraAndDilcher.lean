module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare, "A divisor generating $q$-series and
   cumulants arising from random graphs", arXiv:2501.15869, https://arxiv.org/abs/2501.15869.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15869.DivisorQSeries
public import Papers.arxiv_2501_15869.EulerianBernoulli

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Ramanujan--Uchimura Identity, Dilcher's Identity, and Andrews--Crippa--Simon Limits

Formalization of the Uchimura, Ramanujan-type, Dilcher, and Andrews--Crippa--Simon $q$-series
identities from Agarwal--Bhoria--Eyyunni--Maji--Wakhare (`ABEMW1.tex`, `arXiv:2501.15869`):

1. **Ramanujan-type Uchimura identity**: for all $k \in \mathbb{N}$ and $\lVert q \rVert < 1$,
   `QSeries.uchimuraMomentSeries k q` equals the alternating Eulerian $q$-series of
   `[ABEM24, Cor. 2.14]`.
2. **Dilcher's nested sum and three-way identity**: `QSeries.dilcherPrefixSum`,
   `QSeries.dilcherNestedSum`, convergence `QSeries.tendsto_dilcherPrefixSum`, the analytic
   generating-function and iterated-derivative bridge establishing Dilcher's three-way identity
   for $k \ge 1$, and its $k = 1$ specializations to Kluyver's and Uchimura's identities.
3. **Power-sum moment $q$-series identity**: for all $k \in \mathbb{N}$ and $\lVert q \rVert < 1$,
   expressing $\sum_{n=1}^\infty (\sum_{m=1}^n m^k) q^n (q^{n+1}; q)_\infty$ as an alternating
   Eulerian $q$-series.
4. **Andrews--Crippa--Simon limits**: `QSeries.acsSeq`, `QSeries.tendsto_sum_sub_acsSeq`, the
   repaired moment limit corollary for $k \ge 1$ together with a $k = 0$ sharpness witness, and
   Dilcher's binomial limit corollary for all $k \in \mathbb{N}$.

## Main declarations

* `QSeries.hasSum_uchimuraMomentSeries_ramanujan`, `QSeries.uchimuraMomentSeries_eq_tsum_ramanujan`.
* `QSeries.dilcherPrefixSum`, `QSeries.dilcherPrefixSum_def`, `QSeries.dilcherPrefixSum_zero`,
  `QSeries.dilcherPrefixSum_succ`, `QSeries.norm_dilcherPrefixSum_le`,
  `QSeries.dilcherNestedSum`, `QSeries.dilcherNestedSum_zero`, `QSeries.dilcherNestedSum_succ`,
  `QSeries.tendsto_dilcherPrefixSum`, `QSeries.dilcher_three_way_identity`,
  `QSeries.tsum_kluyver`, `QSeries.uchimura_identity`.
* `QSeries.hasSum_uchimuraSumPow_ramanujan`, `QSeries.tsum_uchimuraSumPow_eq_ramanujan`.
* `QSeries.acsSeq`, `QSeries.acsSeq_def`, `QSeries.acsSeq_zero`, `QSeries.acsSeq_succ`,
  `QSeries.acsSeq_eq_sum`, `QSeries.acsSeq_map`, `QSeries.tendsto_sum_sub_acsSeq`,
  `QSeries.powerDiffPoly`, `QSeries.tendsto_pow_sub_acsSeq_uchimura`,
  `QSeries.tendsto_pow_zero_sub_acsSeq_ne_uchimuraMomentSeries`,
  `QSeries.dilcherRecCoeff`, `QSeries.tendsto_choose_sub_acsSeq_dilcher`,
  `QSeries.dilcher_four_way_limit`.

## Source correspondence

* `ABEMW1.tex`:
  - `\eqref{Kluyver}` and `\eqref{uchimura's identity}` (lines 145--152):
    `QSeries.tsum_kluyver`, `QSeries.uchimura_identity`.
  - `\eqref{Ramanujan-type for Uchimura}` (line 266):
    `QSeries.hasSum_uchimuraMomentSeries_ramanujan`,
    `QSeries.uchimuraMomentSeries_eq_tsum_ramanujan`.
  - Theorem `\ref{a new q-series identity}` (lines 273--278):
    `QSeries.hasSum_uchimuraSumPow_ramanujan`, `QSeries.tsum_uchimuraSumPow_eq_ramanujan`.
  - Theorem `\ref{new expression to Andrews Crippa Simon}` (lines 281--286):
    `QSeries.acsSeq`, `QSeries.tendsto_sum_sub_acsSeq`.
  - Corollary `\ref{a new term of limit to our generalization}` (lines 288--297):
    `QSeries.powerDiffPoly`, `QSeries.tendsto_pow_sub_acsSeq_uchimura`,
    `QSeries.tendsto_pow_zero_sub_acsSeq_ne_uchimuraMomentSeries`.
  - `\eqref{dilcher 1}` (lines 298--301): `QSeries.dilcherPrefixSum`, `QSeries.dilcherNestedSum`,
    `QSeries.dilcher_three_way_identity`.
  - Corollary `\ref{Limiting exp for Dilcher}` (`\eqref{limit form_Dilcher}`, lines 303--316) and
    `\eqref{4 term for Dilcher}` (lines 751--754): `QSeries.dilcherRecCoeff`,
    `QSeries.tendsto_choose_sub_acsSeq_dilcher`, `QSeries.dilcher_four_way_limit`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15869

namespace QSeries

/-! ### Part 1: Ramanujan-type Uchimura identity -/

section RamanujanUchimura

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]

private lemma one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    1 - q ^ (n + 1) ≠ 0 := by
  intro h
  have hlt : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma summable_norm_succ_pow_mul_norm {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * ‖q‖ ^ (n + 1) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ k * ‖q‖ ^ n) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one (r := ‖q‖) k
      (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq))

private lemma summable_prod_of_mul_nonneg {f g : ℕ → ℝ} (hf0 : ∀ r, 0 ≤ f r)
    (hg0 : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) :
    Summable fun p : ℕ × ℕ ↦ f p.1 * g p.2 := by
  refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2)).2
    ⟨fun r ↦ hg.mul_left (f r), ?_⟩
  simpa only [tsum_mul_left] using hf.mul_right (∑' n : ℕ, g n)

private lemma summable_norm_euler_qPochhammer_ratio {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ ‖q‖ ^ r.choose 2 / ‖TauCeti.qPochhammer q q r‖ :=
  (QCalculus.summable_norm_euler_qPochhammerInf hq (1 : ℂ)).congr fun r ↦ by simp [norm_pow]

/-- Ramanujan-type Eulerian series identity (`tsum` form) for Uchimura's moment series: for every
$k \in \mathbb{N}$ and $\lVert q \rVert < 1$,
$\sum_{n=1}^\infty n^k q^n (q^{n+1}; q)_\infty =
\sum_{n=1}^\infty \frac{(-1)^{n-1} q^{\binom{n+1}{2}} A_k(q^n)}{(1 - q^n)^k (q; q)_n}$. -/
theorem uchimuraMomentSeries_eq_tsum_ramanujan (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    uchimuraMomentSeries k q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) *
        Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
          ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    ((-1 : ℂ) ^ p.1 * q ^ (p.1.choose 2) * (q ^ (p.2 + 2)) ^ p.1 /
      TauCeti.qPochhammer q q p.1) * (((p.2 + 1 : ℕ) : ℂ) ^ k * q ^ (p.2 + 1))
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
    have hmaj := summable_prod_of_mul_nonneg
      (fun r ↦ div_nonneg (pow_nonneg (norm_nonneg q) _) (norm_nonneg _))
      (fun n ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (norm_nonneg q) _))
      (summable_norm_euler_qPochhammer_ratio hq) (summable_norm_succ_pow_mul_norm hq k)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨r, n⟩ ↦ ?_) hmaj
    have hq_pow : (‖q‖ ^ (n + 2)) ^ r ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg q) _) (pow_le_one₀ (norm_nonneg q) hq.le)
    dsimp only [F]
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) _) hq_pow) (norm_nonneg _))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (norm_nonneg q) _))
  have hF : Summable F := hF_norm.of_norm
  have hcol : ∀ n : ℕ, (∑' r : ℕ, F (r, n)) =
      ((n + 1 : ℕ) : ℂ) ^ k * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q := fun n ↦ by
    dsimp only [F]
    rw [tsum_mul_right, QCalculus.tsum_euler_qPochhammerInf hq (q ^ (n + 2)), mul_comm]
  have hrow : ∀ r : ℕ, (∑' n : ℕ, F (r, n)) =
      (-1 : ℂ) ^ r * q ^ ((r + 2).choose 2) * Equiv.Perm.eulerianPoly (q ^ (r + 1)) 1 k /
        ((1 - q ^ (r + 1)) ^ k * TauCeti.qPochhammer q q (r + 1)) := fun r ↦ by
    have hqr : ‖q ^ (r + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero r)
    have hrew : (fun n : ℕ ↦ F (r, n)) = fun n : ℕ ↦
        ((-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) / TauCeti.qPochhammer q q r) *
          (((n + 1 : ℕ) : ℂ) ^ k * (q ^ (r + 1)) ^ (n + 1)) := by
      ext n; dsimp only [F]
      have hexp : (r + 1).choose 2 + (r + 1) * (n + 1) = r.choose 2 + (n + 2) * r + (n + 1) := by
        rw [choose_two_succ]; ring
      have hq_exp : q ^ r.choose 2 * (q ^ (n + 2)) ^ r * q ^ (n + 1) =
          q ^ (r + 1).choose 2 * (q ^ (r + 1)) ^ (n + 1) := by
        simp only [← pow_mul, ← pow_add, hexp]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      refine congrArg (· / TauCeti.qPochhammer q q r) ?_
      calc (-1 : ℂ) ^ r * q ^ r.choose 2 * (q ^ (n + 2)) ^ r *
              (((n + 1 : ℕ) : ℂ) ^ k * q ^ (n + 1))
          = (-1 : ℂ) ^ r * ((n + 1 : ℕ) : ℂ) ^ k *
              (q ^ r.choose 2 * (q ^ (n + 2)) ^ r * q ^ (n + 1)) := by ring
        _ = (-1 : ℂ) ^ r * q ^ (r + 1).choose 2 *
              (((n + 1 : ℕ) : ℂ) ^ k * (q ^ (r + 1)) ^ (n + 1)) := by rw [hq_exp]; ring
    rw [hrew, tsum_mul_left, tsum_pow_mul_pow_eq_eulerianPoly k hqr,
      TauCeti.qPochhammer_succ q q r, ← pow_succ' q r, choose_two_succ (r + 1),
      pow_add q ((r + 1).choose 2) (r + 1)]
    field_simp [one_sub_pow_succ_ne_zero hq r,
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq r]
    ring
  rw [uchimuraMomentSeries_def, ← tsum_congr hcol, hF.tsum_comm, tsum_congr hrow]

/-- Ramanujan-type Eulerian series identity (`HasSum` form) for Uchimura's moment series for
all $k \in \mathbb{N}$ and $\lVert q \rVert < 1$. -/
theorem hasSum_uchimuraMomentSeries_ramanujan (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) *
        Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
          ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)))
      (uchimuraMomentSeries k q) := by
  rw [uchimuraMomentSeries_eq_tsum_ramanujan k hq]
  refine (summable_ramanujanUchimura_term k hq (C := (k.factorial : ℝ)) fun n ↦ ?_).hasSum
  exact norm_eulerianPoly_le_of_norm_le_one
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le) k

end RamanujanUchimura

/-! ### Part 2: Dilcher nested sums, three-way identity, Kluyver, and Uchimura -/

section DilcherIdentity

/-- Finite prefix of Dilcher's $k$-fold nested Lambert sum. -/
noncomputable def dilcherPrefixSum : ℕ → ℕ → ℂ → ℂ
  | 0, _, _ => 1
  | k + 1, m, q => ∑ j ∈ Finset.Icc 1 m, (q ^ j / (1 - q ^ j)) * dilcherPrefixSum k j q

/-- Recursive specification of `QSeries.dilcherPrefixSum`. -/
theorem dilcherPrefixSum_def (k m : ℕ) (q : ℂ) :
    dilcherPrefixSum k m q = match k with
      | 0 => 1
      | k' + 1 => ∑ j ∈ Finset.Icc 1 m, (q ^ j / (1 - q ^ j)) * dilcherPrefixSum k' j q := by
  cases k <;> rfl

/-- Base case $k = 0$ of `QSeries.dilcherPrefixSum`. -/
@[simp, grind =]
theorem dilcherPrefixSum_zero (m : ℕ) (q : ℂ) : dilcherPrefixSum 0 m q = 1 := rfl

/-- Recursive step in $k$ for `QSeries.dilcherPrefixSum`. -/
theorem dilcherPrefixSum_succ (k m : ℕ) (q : ℂ) :
    dilcherPrefixSum (k + 1) m q =
      ∑ j ∈ Finset.Icc 1 m, (q ^ j / (1 - q ^ j)) * dilcherPrefixSum k j q := rfl

/-- Empty-prefix vanishing of `QSeries.dilcherPrefixSum` for positive depth $k + 1$. -/
@[simp, grind =]
theorem dilcherPrefixSum_succ_zero (k : ℕ) (q : ℂ) : dilcherPrefixSum (k + 1) 0 q = 0 := by
  simp [dilcherPrefixSum_succ]

/-- Vanishing of `QSeries.dilcherPrefixSum` at $q = 0$ for positive depth $k + 1$. -/
@[simp, grind =]
theorem dilcherPrefixSum_succ_at_zero (k m : ℕ) : dilcherPrefixSum (k + 1) m 0 = 0 := by
  rw [dilcherPrefixSum_succ]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  rw [zero_pow hj0, zero_div, zero_mul]

private lemma dilcherPrefixSum_succ_succ (k m : ℕ) (q : ℂ) :
    dilcherPrefixSum (k + 1) (m + 1) q =
      dilcherPrefixSum (k + 1) m q +
        (q ^ (m + 1) / (1 - q ^ (m + 1))) * dilcherPrefixSum k (m + 1) q := by
  rw [dilcherPrefixSum_succ, dilcherPrefixSum_succ, Finset.sum_Icc_succ_top (by omega)]

/-- Uniform norm bound on `QSeries.dilcherPrefixSum k m q` for $\lVert q \rVert < 1$. -/
theorem norm_dilcherPrefixSum_le (k m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖dilcherPrefixSum k m q‖ ≤ (∑' r : ℕ, ‖q ^ (r + 1) / (1 - q ^ (r + 1))‖) ^ k := by
  set C : ℝ := ∑' r : ℕ, ‖q ^ (r + 1) / (1 - q ^ (r + 1))‖
  have hsum : Summable fun r : ℕ ↦ ‖q ^ (r + 1) / (1 - q ^ (r + 1))‖ := by
    simpa using summable_norm_lambertTerm 0 hq
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [dilcherPrefixSum_succ, pow_succ']
    calc ‖∑ j ∈ Finset.Icc 1 m, (q ^ j / (1 - q ^ j)) * dilcherPrefixSum k j q‖
        ≤ ∑ j ∈ Finset.Icc 1 m, ‖(q ^ j / (1 - q ^ j)) * dilcherPrefixSum k j q‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 m, ‖q ^ j / (1 - q ^ j)‖ * C ^ k := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _)
      _ = (∑ j ∈ Finset.Icc 1 m, ‖q ^ j / (1 - q ^ j)‖) * C ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ C * C ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) k)
          have hrew : (∑ j ∈ Finset.Icc 1 m, ‖q ^ j / (1 - q ^ j)‖) =
              ∑ r ∈ Finset.range m, ‖q ^ (r + 1) / (1 - q ^ (r + 1))‖ := by
            rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]; simp [add_comm]
          rw [hrew]
          exact hsum.sum_le_tsum (Finset.range m) fun _ _ ↦ norm_nonneg _

/-- Dilcher's $k$-fold nested Lambert sum: `1` for $k = 0$, and the $k$-fold nested Lambert
series for $k \ge 1$. -/
noncomputable def dilcherNestedSum : ℕ → ℂ → ℂ
  | 0, _ => 1
  | k + 1, q => ∑' j : ℕ, (q ^ (j + 1) / (1 - q ^ (j + 1))) * dilcherPrefixSum k (j + 1) q

/-- Base case $k = 0$ of `QSeries.dilcherNestedSum`. -/
@[simp, grind =]
theorem dilcherNestedSum_zero (q : ℂ) : dilcherNestedSum 0 q = 1 := rfl

/-- Recursive series formula for `QSeries.dilcherNestedSum` at depth $k + 1$. -/
theorem dilcherNestedSum_succ (k : ℕ) (q : ℂ) :
    dilcherNestedSum (k + 1) q =
      ∑' j : ℕ, (q ^ (j + 1) / (1 - q ^ (j + 1))) * dilcherPrefixSum k (j + 1) q := rfl

/-- Series formula for `QSeries.dilcherNestedSum` for any $k \ge 1$. -/
theorem dilcherNestedSum_eq_of_pos {k : ℕ} (hk : 1 ≤ k) (q : ℂ) :
    dilcherNestedSum k q =
      ∑' j : ℕ, (q ^ (j + 1) / (1 - q ^ (j + 1))) * dilcherPrefixSum (k - 1) (j + 1) q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Vanishing of `QSeries.dilcherNestedSum` at $q = 0$ for positive depth $k + 1$. -/
@[simp, grind =]
theorem dilcherNestedSum_succ_at_zero (k : ℕ) : dilcherNestedSum (k + 1) 0 = 0 := by
  simp [dilcherNestedSum_succ]

/-- At depth $k = 1$, `QSeries.dilcherNestedSum 1 q` reduces to
$\sum_{n=1}^\infty q^n / (1 - q^n)$. -/
theorem dilcherNestedSum_one (q : ℂ) :
    dilcherNestedSum 1 q = ∑' j : ℕ, q ^ (j + 1) / (1 - q ^ (j + 1)) := by
  simp [dilcherNestedSum_succ]

/-- Summability of the outer series defining `QSeries.dilcherNestedSum (k + 1) q` for
$\lVert q \rVert < 1$. -/
theorem summable_dilcherNestedSum_term (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦ (q ^ (j + 1) / (1 - q ^ (j + 1))) * dilcherPrefixSum k (j + 1) q := by
  set C : ℝ := ∑' r : ℕ, ‖q ^ (r + 1) / (1 - q ^ (r + 1))‖
  have hsum : Summable fun r : ℕ ↦ ‖q ^ (r + 1) / (1 - q ^ (r + 1))‖ := by
    simpa using summable_norm_lambertTerm 0 hq
  refine (hsum.mul_left (C ^ k)).of_norm_bounded fun j ↦ ?_
  rw [norm_mul, mul_comm (C ^ k)]
  exact mul_le_mul_of_nonneg_left (norm_dilcherPrefixSum_le k (j + 1) hq) (norm_nonneg _)

/-- Convergence of `QSeries.dilcherPrefixSum k m q` to `QSeries.dilcherNestedSum k q` as
$m \to \infty$ for all $k \in \mathbb{N}$ and $\lVert q \rVert < 1$. -/
theorem tendsto_dilcherPrefixSum (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun m : ℕ ↦ dilcherPrefixSum k m q) Filter.atTop
      (nhds (dilcherNestedSum k q)) := by
  cases k with
  | zero => exact tendsto_const_nhds
  | succ k =>
    refine ((summable_dilcherNestedSum_term k hq).hasSum.tendsto_sum_nat).congr fun m ↦ ?_
    rw [dilcherPrefixSum_succ, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]

private lemma choose_two_add_left (n k : ℕ) :
    (n + k).choose 2 = k.choose 2 + n.choose 2 + k * n := by
  have h2 (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have hmul : 2 * (n + k).choose 2 = 2 * (k.choose 2 + n.choose 2 + k * n) := by
    have hnk := h2 (n + k); have hk := h2 k; have hn := h2 n
    rcases n with _ | n <;> rcases k with _ | k
    · simp
    · simp [add_comm]
    · simp
    · rw [show n + 1 + (k + 1) - 1 = n + k + 1 by omega] at hnk
      rw [Nat.add_sub_cancel] at hk hn; linarith
  exact Nat.eq_of_mul_eq_mul_left two_pos hmul

/-- Index-shift equivalence between Dilcher's $n \ge k$ binomial Uchimura series and its $n \ge 0$
form for all $k \in \mathbb{N}$ and $\lVert q \rVert < 1$. -/
theorem tsum_dilcher_uchimura_eq_tsum_choose (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
        TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) =
      ∑' n : ℕ, (n.choose k : ℂ) * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
  have hs : Summable fun n : ℕ ↦ (n.choose k : ℂ) * q ^ n *
      TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
    rw [← summable_nat_add_iff k]
    exact (summable_dilcher_uchimura_term k hq).congr fun n ↦ by rw [add_assoc]
  rw [← hs.sum_add_tsum_nat_add k, Finset.sum_eq_zero (fun n hn ↦ by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn), Nat.cast_zero, zero_mul, zero_mul]),
    zero_add]

/-- Equivalence between Dilcher's shifted binomial Uchimura series and Dilcher's alternating
$q$-series (combined-exponent form) for all $k \in \mathbb{N}$ and $\lVert q \rVert < 1$. -/
theorem tsum_dilcher_uchimura_eq_tsum_alt (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
        TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2 - k.choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) := by
  let G : ℕ × ℕ → ℂ := fun p ↦
    ((-1 : ℂ) ^ p.1 * q ^ (p.1.choose 2) * (q ^ (p.2 + k + 1)) ^ p.1 /
      TauCeti.qPochhammer q q p.1) * (((p.2 + k).choose k : ℂ) * q ^ (p.2 + k))
  have hn_sum : Summable fun n : ℕ ↦ ((n + k).choose k : ℝ) * ‖q‖ ^ (n + k) := by
    have hmaj : Summable fun n : ℕ ↦ ((n + k : ℕ) : ℝ) ^ k * ‖q‖ ^ (n + k) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ k * ‖q‖ ^ n) k).mpr
        (summable_pow_mul_geometric_of_norm_lt_one (r := ‖q‖) k
          (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq))
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow (n + k) k)
      (pow_nonneg (norm_nonneg q) _)
  have hG_norm : Summable fun p : ℕ × ℕ ↦ ‖G p‖ := by
    have hmaj := summable_prod_of_mul_nonneg
      (fun r ↦ div_nonneg (pow_nonneg (norm_nonneg q) _) (norm_nonneg _))
      (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) _))
      (summable_norm_euler_qPochhammer_ratio hq) hn_sum
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨r, n⟩ ↦ ?_) hmaj
    have hq_pow : (‖q‖ ^ (n + k + 1)) ^ r ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg q) _) (pow_le_one₀ (norm_nonneg q) hq.le)
    dsimp only [G]
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) _) hq_pow) (norm_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) _))
  have hG : Summable G := hG_norm.of_norm
  have hcol : ∀ n : ℕ, (∑' r : ℕ, G (r, n)) =
      ((n + k).choose k : ℂ) * q ^ (n + k) *
        TauCeti.qPochhammerInf (q ^ (n + k + 1)) q := fun n ↦ by
    dsimp only [G]
    rw [tsum_mul_right, QCalculus.tsum_euler_qPochhammerInf hq (q ^ (n + k + 1)), mul_comm]
  have hrow : ∀ r : ℕ, (∑' n : ℕ, G (r, n)) =
      (-1 : ℂ) ^ r * q ^ ((r + 1 + k).choose 2 - k.choose 2) /
        ((1 - q ^ (r + 1)) ^ k * TauCeti.qPochhammer q q (r + 1)) := fun r ↦ by
    have hqr : ‖q ^ (r + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero r)
    have hmem : q ^ (r + 1) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
      simpa [Metric.mem_ball, dist_zero_right] using hqr
    have hbin : (∑' n : ℕ, ((n + k).choose k : ℂ) * (q ^ (r + 1)) ^ (n + k)) =
        (q ^ (r + 1)) ^ k / (1 - q ^ (r + 1)) ^ (k + 1) := by
      have hs := (Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero k).hasSum hmem
      simp only [zero_add] at hs
      have hs' : HasSum (fun n : ℕ ↦ ((n + k).choose k : ℂ) * (q ^ (r + 1)) ^ n)
          (1 / (1 - q ^ (r + 1)) ^ (k + 1)) := hs.congr_fun fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_comm k n]
      rw [← one_div_mul_eq_div, ← (hs'.mul_right ((q ^ (r + 1)) ^ k)).tsum_eq]
      exact tsum_congr fun n ↦ by rw [pow_add]; ring
    have hrew : (fun n : ℕ ↦ G (r, n)) = fun n : ℕ ↦
        ((-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) / TauCeti.qPochhammer q q r) *
          (((n + k).choose k : ℂ) * (q ^ (r + 1)) ^ (n + k)) := by
      ext n; dsimp only [G]
      have hexp : (r + 1).choose 2 + (r + 1) * (n + k) =
          r.choose 2 + (n + k + 1) * r + (n + k) := by rw [choose_two_succ]; ring
      have hq_exp : q ^ r.choose 2 * (q ^ (n + k + 1)) ^ r * q ^ (n + k) =
          q ^ (r + 1).choose 2 * (q ^ (r + 1)) ^ (n + k) := by
        simp only [← pow_mul, ← pow_add, hexp]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      refine congrArg (· / TauCeti.qPochhammer q q r) ?_
      calc (-1 : ℂ) ^ r * q ^ r.choose 2 * (q ^ (n + k + 1)) ^ r *
              (((n + k).choose k : ℂ) * q ^ (n + k))
          = (-1 : ℂ) ^ r * ((n + k).choose k : ℂ) *
              (q ^ r.choose 2 * (q ^ (n + k + 1)) ^ r * q ^ (n + k)) := by ring
        _ = (-1 : ℂ) ^ r * q ^ (r + 1).choose 2 *
              (((n + k).choose k : ℂ) * (q ^ (r + 1)) ^ (n + k)) := by rw [hq_exp]; ring
    have hch_diff : (r + 1 + k).choose 2 - k.choose 2 = (r + 1).choose 2 + k * (r + 1) := by
      rw [choose_two_add_left (r + 1) k]; omega
    rw [hrew, tsum_mul_left, hbin, TauCeti.qPochhammer_succ q q r, ← pow_succ' q r, hch_diff,
      pow_add q ((r + 1).choose 2), ← pow_mul q (r + 1) k, pow_succ]
    field_simp [one_sub_pow_succ_ne_zero hq r,
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq r]
    ring
  rw [← tsum_congr hcol, hG.tsum_comm, tsum_congr hrow]

/-- Equivalence between the combined-exponent and prefactor forms of Dilcher's alternating
$q$-series for $k \ge 1$ and $\lVert q \rVert < 1$. -/
theorem tsum_dilcher_uchimura_eq_zpow_mul_tsum_alt {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
        TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) =
      q ^ (-(k.choose 2 : ℤ)) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2) /
          ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) := by
  rw [tsum_dilcher_uchimura_eq_tsum_alt k hq, ← tsum_mul_left]
  by_cases hq0 : q = 0
  · subst hq0; refine tsum_congr fun n ↦ ?_
    have hpos : 1 ≤ k * (n + 1) := Nat.succ_le_of_lt (Nat.mul_pos hk (Nat.succ_pos n))
    have h1 : (n + 1 + k).choose 2 - k.choose 2 ≠ 0 := by rw [choose_two_add_left (n + 1) k]; omega
    have h2 : (n + 1 + k).choose 2 ≠ 0 := by rw [choose_two_add_left (n + 1) k]; omega
    simp [zero_pow h1, zero_pow h2]
  · refine tsum_congr fun n ↦ ?_
    have hle : k.choose 2 ≤ (n + 1 + k).choose 2 := by rw [choose_two_add_left (n + 1) k]; omega
    have hpow : q ^ (-(k.choose 2 : ℤ)) * q ^ ((n + 1 + k).choose 2) =
        q ^ ((n + 1 + k).choose 2 - k.choose 2) := by
      rw [zpow_neg, zpow_natCast, mul_comm, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hq0),
        ← pow_add, Nat.sub_add_cancel hle]
    calc (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2 - k.choose 2) /
          ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))
        = (-1 : ℂ) ^ n * (q ^ (-(k.choose 2 : ℤ)) * q ^ ((n + 1 + k).choose 2)) /
            ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) := by rw [hpow]
      _ = q ^ (-(k.choose 2 : ℤ)) *
            ((-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2) /
              ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) := by ring

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF_diff : ∀ M, DifferentiableOn ℂ (F M) U)
    (hF_tend : TendstoLocallyUniformlyOn F f Filter.atTop U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun M ↦ iteratedDeriv k (F M)) (iteratedDeriv k f)
      Filter.atTop U := by
  have hFk_diff : ∀ k M, DifferentiableOn ℂ (iteratedDeriv k (F M)) U := fun k ↦ by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hF_diff
    | succ k ih => intro M; rw [iteratedDeriv_succ]; exact (ih M).deriv hU
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hF_tend
  | succ k ih =>
    simpa only [Function.comp_def, iteratedDeriv_succ] using
      ih.deriv (Filter.Eventually.of_forall (hFk_diff k)) hU

private lemma dilcherBridge_radius_props {q : ℂ} (hq : ‖q‖ < 1) :
    let r : ℝ := (1 - ‖q‖) / 2
    0 < r ∧ (1 + r) * ‖q‖ < 1 ∧ r * (‖q‖ / (1 - ‖q‖)) < 1 / 2 := by
  intro r
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have h1rq : (1 + r) * ‖q‖ < 1 := by
    have hdiff : 1 - (1 + r) * ‖q‖ = (1 - ‖q‖) * (2 - ‖q‖) / 2 := by dsimp [r]; ring
    have hpos : 0 < (1 - ‖q‖) * (2 - ‖q‖) / 2 := by nlinarith
    linarith
  have hrq : r * (‖q‖ / (1 - ‖q‖)) < 1 / 2 := by
    have heq : r * (‖q‖ / (1 - ‖q‖)) = ‖q‖ / 2 := by dsimp [r]; field_simp [h1q.ne']
    linarith
  exact ⟨half_pos h1q, h1rq, hrq⟩

private lemma dilcherWeight_norm_le {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    ‖q ^ (m + 1) / (1 - q ^ (m + 1))‖ ≤ ‖q‖ / (1 - ‖q‖) := by
  rw [norm_div, norm_pow]
  have hnum : ‖q‖ ^ (m + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero m)
  have hden : 1 - ‖q‖ ≤ ‖1 - q ^ (m + 1)‖ := by
    have hpow : ‖q ^ (m + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero m)
    calc 1 - ‖q‖ ≤ 1 - ‖q ^ (m + 1)‖ := sub_le_sub_left hpow 1
      _ = ‖(1 : ℂ)‖ - ‖q ^ (m + 1)‖ := by rw [norm_one]
      _ ≤ ‖1 - q ^ (m + 1)‖ := norm_sub_norm_le _ _
  exact div_le_div₀ (norm_nonneg q) hnum (sub_pos.mpr hq) hden

private lemma one_sub_mul_dilcherWeight_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) ((1 - ‖q‖) / 2)) :
    1 - z * (q ^ (m + 1) / (1 - q ^ (m + 1))) ≠ 0 := by
  have hzn : ‖z‖ < (1 - ‖q‖) / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hmul : ‖z * (q ^ (m + 1) / (1 - q ^ (m + 1)))‖ < 1 / 2 := by
    rw [norm_mul]
    calc ‖z‖ * ‖q ^ (m + 1) / (1 - q ^ (m + 1))‖
        ≤ ‖z‖ * (‖q‖ / (1 - ‖q‖)) :=
          mul_le_mul_of_nonneg_left (dilcherWeight_norm_le hq m) (norm_nonneg z)
      _ ≤ ((1 - ‖q‖) / 2) * (‖q‖ / (1 - ‖q‖)) :=
          mul_le_mul_of_nonneg_right hzn.le (div_nonneg (norm_nonneg q) (sub_pos.mpr hq).le)
      _ < 1 / 2 := (dilcherBridge_radius_props hq).2.2
  intro h0
  have h1 : ‖z * (q ^ (m + 1) / (1 - q ^ (m + 1)))‖ = 1 := by
    rw [← sub_eq_zero.mp h0, norm_one]
  linarith

private lemma differentiableOn_dilcherProd {q : ℂ} (hq : ‖q‖ < 1) (M : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦
      ∏ m ∈ Finset.range M, (1 - z * (q ^ (m + 1) / (1 - q ^ (m + 1))))⁻¹)
      (Metric.ball 0 ((1 - ‖q‖) / 2)) := by
  have hfac : ∀ m : ℕ, DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 - z * (q ^ (m + 1) / (1 - q ^ (m + 1))))⁻¹)
      (Metric.ball 0 ((1 - ‖q‖) / 2)) := fun m ↦
    DifferentiableOn.inv (𝕜 := ℂ)
      ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.mul (differentiableOn_const _)))
      fun z hz ↦ one_sub_mul_dilcherWeight_ne_zero hq m hz
  have hp := DifferentiableOn.finsetProd (u := Finset.range M) fun m _ ↦ hfac m
  have hfun : (∏ m ∈ Finset.range M,
      fun z : ℂ ↦ (1 - z * (q ^ (m + 1) / (1 - q ^ (m + 1))))⁻¹) =
      fun z : ℂ ↦ ∏ m ∈ Finset.range M, (1 - z * (q ^ (m + 1) / (1 - q ^ (m + 1))))⁻¹ := by
    ext z; exact Finset.prod_apply z _ _
  rwa [hfun] at hp

private lemma dilcherProd_iteratedDeriv_zero {q : ℂ} (hq : ‖q‖ < 1) (k M : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k
      (fun z ↦ ∏ m ∈ Finset.range M, (1 - z * (q ^ (m + 1) / (1 - q ^ (m + 1))))⁻¹) 0 =
        dilcherPrefixSum k M q := by
  let w : ℕ → ℂ := fun m ↦ q ^ (m + 1) / (1 - q ^ (m + 1))
  let F : ℕ → ℂ → ℂ := fun M z ↦ ∏ m ∈ Finset.range M, (1 - z * w m)⁻¹
  change ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (F M) 0 = dilcherPrefixSum k M q
  set r : ℝ := (1 - ‖q‖) / 2
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r :=
    Metric.mem_ball_self (dilcherBridge_radius_props hq).1
  have hlin_deriv : ∀ m i : ℕ, iteratedDeriv i (fun z : ℂ ↦ 1 - z * w m) 0 =
      if i = 0 then 1 else if i = 1 then -w m else 0 := fun m i ↦ by
    rw [show (fun z : ℂ ↦ 1 - z * w m) = (fun z : ℂ ↦ (1 : ℂ) + (-w m) * z) by ext z; ring]
    rcases i with _ | _ | i
    · simp
    · simp [iteratedDeriv_one]
    · rw [iteratedDeriv_const_add (Nat.succ_pos _), iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_id_zero]; simp
  induction k generalizing M with
  | zero => simp [F]
  | succ k ih =>
    induction M with
    | zero =>
      have hF0 : F 0 = fun _ ↦ (1 : ℂ) := by ext z; simp [F]
      rw [hF0, iteratedDeriv_const]; simp
    | succ M ihM =>
      have hEq : Set.EqOn (fun z : ℂ ↦ (1 - z * w M) * F (M + 1) z) (F M) (Metric.ball 0 r) :=
        fun z hz ↦ by
          dsimp only [F]; rw [Finset.prod_range_succ, mul_left_comm,
            mul_inv_cancel₀ (one_sub_mul_dilcherWeight_ne_zero hq M hz), mul_one]
      have hId := hEq.iteratedDeriv_of_isOpen Metric.isOpen_ball (k + 1) h0_mem
      have hcd1 : ContDiffAt ℂ (k + 1) (fun z : ℂ ↦ 1 - z * w M) 0 :=
        contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)
      have hcd2 : ContDiffAt ℂ (k + 1) (F (M + 1)) 0 :=
        (((differentiableOn_dilcherProd hq (M + 1)).contDiffOn Metric.isOpen_ball (n := ⊤)).of_le
          le_top).contDiffAt (Metric.isOpen_ball.mem_nhds h0_mem)
      have hmul := iteratedDeriv_fun_mul (n := k + 1) (x := (0 : ℂ)) hcd1 hcd2
      rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ k] at hmul
      have htail : (∑ i ∈ Finset.range k, ((k + 1).choose (i + 2) : ℂ) *
            iteratedDeriv (i + 2) (fun z : ℂ ↦ 1 - z * w M) 0 *
            iteratedDeriv (k + 1 - (i + 2)) (F (M + 1)) 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hlin_deriv M (i + 2)]; simp
      rw [htail, zero_add, hlin_deriv M 0, hlin_deriv M 1] at hmul
      simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.one_ne_zero, Nat.zero_add, Nat.choose_one_right, Nat.add_sub_cancel] at hmul
      rw [← hId, hmul] at ihM
      have hfact : (((k + 1).factorial : ℂ))⁻¹ * (((k + 1 : ℕ) : ℂ) * (-w M) *
          iteratedDeriv k (F (M + 1)) 0) =
          -(w M * ((k.factorial : ℂ)⁻¹ * iteratedDeriv k (F (M + 1)) 0)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by norm_cast
        have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
      have hstep : (((k + 1).factorial : ℂ))⁻¹ * iteratedDeriv (k + 1) (F (M + 1)) 0 =
          dilcherPrefixSum (k + 1) M q +
            w M * ((k.factorial : ℂ)⁻¹ * iteratedDeriv k (F (M + 1)) 0) := by
        linear_combination ihM - hfact
      rw [hstep, ih (M + 1), dilcherPrefixSum_succ_succ]

/-- Equivalence between Dilcher's binomial Uchimura series and Dilcher's nested Lambert sum
`QSeries.dilcherNestedSum` for all $k \in \mathbb{N}$ and $\lVert q \rVert < 1$. -/
theorem tsum_dilcher_uchimura_eq_dilcherNestedSum (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (n.choose k : ℂ) * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q) =
      dilcherNestedSum k q := by
  have hrad := dilcherBridge_radius_props hq
  set r : ℝ := (1 - ‖q‖) / 2
  let U : Set ℂ := Metric.ball 0 r
  have hU : IsOpen U := Metric.isOpen_ball
  have h0_mem : (0 : ℂ) ∈ U := Metric.mem_ball_self hrad.1
  have hxz_lt : ∀ z ∈ U, ‖(1 + z) * q‖ < 1 := fun z hz ↦ by
    have hzn : ‖z‖ < r := by simpa [U, Metric.mem_ball, dist_zero_right] using hz
    rw [norm_mul]
    calc ‖1 + z‖ * ‖q‖ ≤ (1 + ‖z‖) * ‖q‖ :=
          mul_le_mul_of_nonneg_right ((norm_add_le 1 z).trans (by rw [norm_one])) (norm_nonneg q)
      _ ≤ (1 + r) * ‖q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q)
      _ < 1 := hrad.2.1
  let G : ℂ → ℂ := fun z ↦
    ∑' n : ℕ, (1 + z) ^ n * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q
  let F : ℕ → ℂ → ℂ := fun M z ↦
    ∏ m ∈ Finset.range M, (1 - z * (q ^ (m + 1) / (1 - q ^ (m + 1))))⁻¹
  have hnum_tend : TendstoLocallyUniformlyOn
      (fun M _ ↦ ∏ m ∈ Finset.range M, (1 - q ^ (m + 1) * (1 : ℂ)))
      (fun _ ↦ TauCeti.qPochhammerInf q q) Filter.atTop U := by
    refine ((TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul hU
      (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ q) U) (fun _ _ ↦ hq)
      (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (1 : ℂ))
        U)).tendstoLocallyUniformlyOn_finsetRange).congr_right fun z _ ↦ ?_
    rw [TauCeti.tprod_one_sub_pow_mul_eq hq 1, mul_one, TauCeti.qPochhammerInf_def]
  have hden_tend : TendstoLocallyUniformlyOn
      (fun M z ↦ ∏ m ∈ Finset.range M, (1 - q ^ (m + 1) * (1 + z)))
      (fun z ↦ TauCeti.qPochhammerInf ((1 + z) * q) q) Filter.atTop U := by
    refine ((TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul hU
      (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ q) U) (fun _ _ ↦ hq)
      (continuous_const.add
        continuous_id).continuousOn).tendstoLocallyUniformlyOn_finsetRange).congr_right
      fun z _ ↦ ?_
    simp only [Pi.add_apply, id_eq]
    rw [TauCeti.tprod_one_sub_pow_mul_eq hq (1 + z), mul_comm q (1 + z), TauCeti.qPochhammerInf_def]
  have hF_tend : TendstoLocallyUniformlyOn F G Filter.atTop U := by
    have hdiv : TendstoLocallyUniformlyOn
        (fun M z ↦ (∏ m ∈ Finset.range M, (1 - q ^ (m + 1) * (1 : ℂ))) /
          (∏ m ∈ Finset.range M, (1 - q ^ (m + 1) * (1 + z))))
        (fun z ↦ TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf ((1 + z) * q) q)
        Filter.atTop U :=
      hnum_tend.fun_div₀ hden_tend continuousOn_const
        ((TauCeti.continuous_qPochhammerInf_left hq).comp
          ((continuous_const.add continuous_id).mul continuous_const)).continuousOn
        fun z hz ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (hxz_lt z hz)
    refine (hdiv.congr fun M z _ ↦ ?_).congr_right fun z hz ↦ ?_
    · dsimp only [F]; rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun m _ ↦ by
        field_simp [one_sub_pow_succ_ne_zero hq m]; ring
    · exact (tsum_uchimura_pgf hq (hxz_lt z hz)).symm
  have hG_val : ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0 = dilcherNestedSum k q :=
    tendsto_nhds_unique
      ((((tendstoLocallyUniformlyOn_iteratedDeriv hU (differentiableOn_dilcherProd hq)
        hF_tend k).tendsto_at h0_mem).const_mul ((k.factorial : ℂ)⁻¹)).congr fun M ↦
          dilcherProd_iteratedDeriv_zero hq k M)
      (tendsto_dilcherPrefixSum k hq)
  let GN : ℕ → ℂ → ℂ := fun N z ↦
    ∑ n ∈ Finset.range N, (1 + z) ^ n * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q
  let C : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖))
  have hGN_tend : TendstoLocallyUniformlyOn GN G Filter.atTop U := by
    refine (tendstoUniformlyOn_tsum_nat (s := U)
      ((summable_geometric_of_lt_one (mul_nonneg (by linarith [hrad.1]) (norm_nonneg q))
        hrad.2.1).mul_left C) fun n z hz ↦ ?_).tendstoLocallyUniformlyOn
    have hzn : ‖z‖ < r := by simpa [U, Metric.mem_ball, dist_zero_right] using hz
    rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_comm C]
    have h1 : ‖1 + z‖ ^ n * ‖q‖ ^ n ≤ ((1 + r) * ‖q‖) ^ n := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      calc ‖1 + z‖ * ‖q‖ ≤ (1 + ‖z‖) * ‖q‖ :=
            mul_le_mul_of_nonneg_right ((norm_add_le 1 z).trans (by rw [norm_one])) (norm_nonneg q)
        _ ≤ (1 + r) * ‖q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q)
    exact mul_le_mul h1 (norm_qPochhammerInf_pow_le hq n) (norm_nonneg _) (by positivity)
  have hGN_diff : ∀ N : ℕ, DifferentiableOn ℂ (GN N) U := fun N ↦
    DifferentiableOn.fun_sum fun n _ ↦ by fun_prop
  have hGN_k := ((tendstoLocallyUniformlyOn_iteratedDeriv hU hGN_diff hGN_tend k).tendsto_at
    h0_mem).const_mul ((k.factorial : ℂ)⁻¹)
  have hGN_eq : ∀ N : ℕ, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (GN N) 0 =
      ∑ n ∈ Finset.range N, (n.choose k : ℂ) * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
    intro N
    have heq : GN N = fun z : ℂ ↦ ∑ n ∈ Finset.range N,
        (1 + z) ^ n * (q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q) := by
      ext z; exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [heq, iteratedDeriv_fun_sum fun n _ ↦ by fun_prop, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [iteratedDeriv_mul_const_field]
    have hpow : iteratedDeriv k (fun z : ℂ ↦ (1 + z) ^ n) 0 =
        (k.factorial : ℂ) * (n.choose k : ℂ) := by
      have heq' := congrArg (fun f : ℂ → ℂ ↦ f 0)
        (iteratedDeriv_comp_const_add k (fun z : ℂ ↦ z ^ n) (1 : ℂ))
      rw [heq', iteratedDeriv_pow n k, add_zero, one_pow, mul_one]
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hpow]; field_simp [hkf]
  have hs_choose : Summable fun n : ℕ ↦
      (n.choose k : ℂ) * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
    rw [← summable_nat_add_iff k]
    exact (summable_dilcher_uchimura_term k hq).congr fun n ↦ by rw [add_assoc]
  simp_rw [hGN_eq] at hGN_k
  rw [tendsto_nhds_unique hs_choose.hasSum.tendsto_sum_nat hGN_k, hG_val]

/-- **Dilcher's three-way $q$-series identity** (including combined-exponent and $n \ge 0$ forms)
for all $k \ge 1$ and $\lVert q \rVert < 1$. -/
theorem dilcher_three_way_identity {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
        TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) =
      q ^ (-(k.choose 2 : ℤ)) *
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2) /
          ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) ∧
    (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
        TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2 - k.choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) ∧
    (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
        TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) = dilcherNestedSum k q ∧
    (∑' n : ℕ, (n.choose k : ℂ) * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q) =
      dilcherNestedSum k q :=
  ⟨tsum_dilcher_uchimura_eq_zpow_mul_tsum_alt hk hq,
   tsum_dilcher_uchimura_eq_tsum_alt k hq,
   (tsum_dilcher_uchimura_eq_tsum_choose k hq).trans
     (tsum_dilcher_uchimura_eq_dilcherNestedSum k hq),
   tsum_dilcher_uchimura_eq_dilcherNestedSum k hq⟩

/-- **Kluyver's identity**: for $\lVert q \rVert < 1$,
$\sum_{n=1}^\infty \frac{(-1)^{n-1} q^{\binom{n+1}{2}}}{(1 - q^n)(q; q)_n} =
\sum_{n=1}^\infty \frac{q^n}{1 - q^n}$. -/
theorem tsum_kluyver {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1)) := by
  have hd := dilcher_three_way_identity (k := 1) le_rfl hq
  have h1 : q ^ (-(Nat.choose 1 2 : ℤ)) = 1 := by simp
  have h2 : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + 1).choose 2) /
        ((1 - q ^ (n + 1)) ^ 1 * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)) :=
    tsum_congr fun n ↦ by simp [add_assoc]
  rw [← dilcherNestedSum_one, ← hd.2.2.1, hd.1, h1, one_mul, h2]

/-- Kluyver's identity equated to `QSeries.divisorGenSeries 1 q` for $\lVert q \rVert < 1$. -/
theorem tsum_kluyver_eq_divisorGenSeries {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
      divisorGenSeries 1 q := by
  rw [tsum_kluyver hq, ← tsum_divisorGenSeries_lambert (m := 1) le_rfl hq]; simp

/-- **Uchimura's identity** for $\lVert q \rVert < 1$, equating $M_1(q)$, Kluyver's series,
the Lambert series $\sum_{n=1}^\infty q^n / (1 - q^n)$, and $K_1(q)$. -/
theorem uchimura_identity {q : ℂ} (hq : ‖q‖ < 1) :
    uchimuraMomentSeries 1 q =
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
      (∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))) ∧
    (∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))) = divisorGenSeries 1 q := by
  have h1' : uchimuraMomentSeries 1 q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)) := by
    rw [uchimuraMomentSeries_eq_tsum_ramanujan 1 hq]; exact tsum_congr fun n ↦ by simp
  have hk := tsum_kluyver hq
  exact ⟨h1', hk, hk.symm.trans (tsum_kluyver_eq_divisorGenSeries hq)⟩

end DilcherIdentity

/-! ### Part 3: Power-sum moment q-series identity -/

section PowerSumIdentity

/-- Absolute summability of the power-sum Uchimura series for $k \in \mathbb{N}$ and
$\lVert q \rVert < 1$. -/
theorem summable_norm_uchimuraSumPow (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖(∑ m ∈ Finset.Icc 1 (n + 1), (m : ℂ) ^ k) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_uchimuraMomentSeries (k + 1) hq)
  have hsum_le : ‖∑ m ∈ Finset.Icc 1 (n + 1), (m : ℂ) ^ k‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by
    calc ‖∑ m ∈ Finset.Icc 1 (n + 1), (m : ℂ) ^ k‖
        ≤ ∑ m ∈ Finset.Icc 1 (n + 1), ‖(m : ℂ) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 (n + 1), ((n + 1 : ℕ) : ℝ) ^ k :=
          Finset.sum_le_sum fun m hm ↦ by
            rw [norm_pow, Complex.norm_natCast]
            exact pow_le_pow_left₀ (Nat.cast_nonneg m)
              (by exact_mod_cast (Finset.mem_Icc.mp hm).2) k
      _ = ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, pow_succ']
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsum_le (pow_nonneg (norm_nonneg q) _)) (norm_nonneg _)

/-- Summability of the power-sum Uchimura series for $k \in \mathbb{N}$ and
$\lVert q \rVert < 1$. -/
theorem summable_uchimuraSumPow (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (∑ m ∈ Finset.Icc 1 (n + 1), (m : ℂ) ^ k) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q :=
  (summable_norm_uchimuraSumPow k hq).of_norm

private lemma summable_ramanujanUchimura_eulerian (k r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) * Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
        ((1 - q ^ (n + 1)) ^ r * TauCeti.qPochhammer q q (n + 1)) :=
  summable_ramanujanUchimura_term r hq (C := (k.factorial : ℝ)) fun n ↦
    norm_eulerianPoly_le_of_norm_le_one
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le) k

/-- Power-sum moment $q$-series identity (`tsum` form) for all $k \in \mathbb{N}$ and
$\lVert q \rVert < 1$. -/
theorem tsum_uchimuraSumPow_eq_ramanujan (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (∑ m ∈ Finset.Icc 1 (n + 1), (m : ℂ) ^ k) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) *
        Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
          ((1 - q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q (n + 1)) := by
  cases k with
  | zero =>
    have hlhs : (∑' n : ℕ, (∑ m ∈ Finset.Icc 1 (n + 1), (m : ℂ) ^ 0) * q ^ (n + 1) *
          TauCeti.qPochhammerInf (q ^ (n + 2)) q) = uchimuraMomentSeries 1 q := by
      rw [uchimuraMomentSeries_def]; exact tsum_congr fun n ↦ by simp
    rw [hlhs, uchimuraMomentSeries_eq_tsum_ramanujan 1 hq]
    exact tsum_congr fun n ↦ by simp
  | succ m =>
    set k : ℕ := m + 1
    have hk : 1 ≤ k := Nat.succ_pos m
    let T₁ : ℕ → ℕ → ℂ := fun j n ↦
      (1 / ((k + 1 : ℕ) : ℂ)) * ((k + 1).choose j : ℂ) * (bernoulli j : ℂ) *
        (((n + 1 : ℕ) : ℂ) ^ (k + 1 - j) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q)
    let R₁ : ℕ → ℕ → ℂ := fun j n ↦
      (1 / ((k + 1 : ℕ) : ℂ)) * ((k + 1).choose j : ℂ) * (bernoulli j : ℂ) *
        ((-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) *
          Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 (k + 1 - j) /
            ((1 - q ^ (n + 1)) ^ (k + 1 - j) * TauCeti.qPochhammer q q (n + 1)))
    have hT₁_sum : ∀ j ∈ Finset.range (k + 1), Summable (T₁ j) := fun j _ ↦
      (summable_uchimuraMomentSeries (k + 1 - j) hq).mul_left _
    have hR₁_sum : ∀ j ∈ Finset.range (k + 1), Summable (R₁ j) := fun j _ ↦
      (summable_ramanujanUchimura_eulerian (k + 1 - j) (k + 1 - j) hq).mul_left _
    have hsplit : (∑' n : ℕ, (∑ r ∈ Finset.Icc 1 (n + 1), (r : ℂ) ^ k) * q ^ (n + 1) *
          TauCeti.qPochhammerInf (q ^ (n + 2)) q) =
        (∑' n : ℕ, ∑ j ∈ Finset.range (k + 1), T₁ j n) + uchimuraMomentSeries k q := by
      rw [uchimuraMomentSeries_def,
        ← (summable_sum hT₁_sum).tsum_add (summable_uchimuraMomentSeries k hq)]
      refine tsum_congr fun n ↦ ?_
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
        sum_Ico_one_pow_eq_bernoulli_of_field hk (n + 1), Finset.mul_sum, add_mul, add_mul,
        Finset.sum_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [T₁]; ring
    have hTR : ∀ j ∈ Finset.range (k + 1), (∑' n : ℕ, T₁ j n) = ∑' n : ℕ, R₁ j n := fun j _ ↦ by
      dsimp only [T₁, R₁]
      rw [tsum_mul_left, tsum_mul_left, ← uchimuraMomentSeries_def,
        uchimuraMomentSeries_eq_tsum_ramanujan (k + 1 - j) hq]
    have hterm1 : (∑' n : ℕ, ∑ j ∈ Finset.range (k + 1), T₁ j n) =
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) * q ^ (n + 1) *
          Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
            ((1 - q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q (n + 1)) := by
      rw [(hasSum_sum fun j hj ↦ (hT₁_sum j hj).hasSum).tsum_eq,
        Finset.sum_congr rfl hTR, ← (hasSum_sum fun j hj ↦ (hR₁_sum j hj).hasSum).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      have h1q := one_sub_pow_succ_ne_zero hq n
      have hbe := bernoulliEulerianSum_eq_of_pos hk (q ^ (n + 1))
      rw [bernoulliEulerianSum_eq_div] at hbe
      have hinner : (∑ j ∈ Finset.range (k + 1), R₁ j n) =
          ((-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
            ((1 - q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q (n + 1))) *
            ((1 / ((k + 1 : ℕ) : ℂ)) * ∑ j ∈ Finset.range (k + 1),
              ((k + 1).choose j : ℂ) * (bernoulli j : ℂ) * (1 - q ^ (n + 1)) ^ j *
                Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 (k + 1 - j)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : (1 - q ^ (n + 1)) ^ (k + 1) =
            (1 - q ^ (n + 1)) ^ (k + 1 - j) * (1 - q ^ (n + 1)) ^ j := by
          rw [← pow_add]; congr 1; omega
        dsimp only [R₁]; rw [hpow]; field_simp [h1q]
      rw [hinner, hbe]; ring
    have hs_part1 : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) * q ^ (n + 1) *
        Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
          ((1 - q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q (n + 1)) := by
      refine (summable_ramanujanUchimura_eulerian k (k + 1) hq).norm.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) |>.of_norm
      have hq1 : ‖q ^ (n + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
      have hrew : (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) * q ^ (n + 1) *
            Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
            ((1 - q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q (n + 1)) =
          q ^ (n + 1) * ((-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) *
            Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
            ((1 - q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q (n + 1))) := by ring
      rw [hrew, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hq1
    rw [hsplit, hterm1, uchimuraMomentSeries_eq_tsum_ramanujan k hq,
      ← hs_part1.tsum_add (summable_ramanujanUchimura_eulerian k k hq)]
    refine tsum_congr fun n ↦ ?_
    have h1q := one_sub_pow_succ_ne_zero hq n
    have hqp := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
    rw [TauCeti.qPochhammer_succ q q n, ← pow_succ' q n]
    field_simp [h1q, hqp]; ring

/-- Power-sum moment $q$-series identity (`HasSum` form) for all $k \in \mathbb{N}$ and
$\lVert q \rVert < 1$. -/
theorem hasSum_uchimuraSumPow_ramanujan (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) *
        Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
          ((1 - q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q (n + 1)))
      (∑' n : ℕ, (∑ m ∈ Finset.Icc 1 (n + 1), (m : ℂ) ^ k) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q) := by
  rw [tsum_uchimuraSumPow_eq_ramanujan k hq]
  exact (summable_ramanujanUchimura_eulerian k (k + 1) hq).hasSum

end PowerSumIdentity

/-! ### Part 4: Andrews--Crippa--Simon recurrence and limit theorems -/

section AndrewsCrippaSimon

/-- Andrews--Crippa--Simon recurrence sequence `a_0 = a₀` and
`a_{n+1} = f(n + 1) + (1 - q^n) * a_n` over a commutative ring `R`. -/
def acsSeq {R : Type*} [CommRing R] (a₀ : R) (f : ℕ → R) (q : R) : ℕ → R
  | 0 => a₀
  | n + 1 => f (n + 1) + (1 - q ^ n) * acsSeq a₀ f q n

/-- Recursive specification of `QSeries.acsSeq`. -/
theorem acsSeq_def {R : Type*} [CommRing R] (a₀ : R) (f : ℕ → R) (q : R) (n : ℕ) :
    acsSeq a₀ f q n = match n with
      | 0 => a₀
      | m + 1 => f (m + 1) + (1 - q ^ m) * acsSeq a₀ f q m := by
  cases n <;> rfl

/-- Base value of `QSeries.acsSeq` at $n = 0$. -/
@[simp, grind =]
theorem acsSeq_zero {R : Type*} [CommRing R] (a₀ : R) (f : ℕ → R) (q : R) :
    acsSeq a₀ f q 0 = a₀ := rfl

/-- Recurrence step of `QSeries.acsSeq` at $n + 1$. -/
theorem acsSeq_succ {R : Type*} [CommRing R] (a₀ : R) (f : ℕ → R) (q : R) (n : ℕ) :
    acsSeq a₀ f q (n + 1) = f (n + 1) + (1 - q ^ n) * acsSeq a₀ f q n := rfl

/-- First positive-index value $a_1(q) = f(1)$, independent of $a_0$. -/
@[simp, grind =]
theorem acsSeq_one {R : Type*} [CommRing R] (a₀ : R) (f : ℕ → R) (q : R) :
    acsSeq a₀ f q 1 = f 1 := by
  rw [acsSeq_succ, pow_zero, sub_self, zero_mul, add_zero]

/-- Closed-form sum formula for `QSeries.acsSeq` when $n \ge 1$. -/
theorem acsSeq_eq_sum {R : Type*} [CommRing R] (a₀ : R) (f : ℕ → R) (q : R) {n : ℕ}
    (hn : 1 ≤ n) :
    acsSeq a₀ f q n = ∑ i ∈ Finset.Icc 1 n, f i * ∏ j ∈ Finset.Ico i n, (1 - q ^ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [acsSeq_succ, ih, Finset.mul_sum, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    rw [add_comm (f (m + 2))]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_left_comm, mul_comm (1 - q ^ (m + 1)),
      ← Finset.prod_Ico_succ_top (Finset.mem_Icc.mp hi).2]

/-- Independence of `QSeries.acsSeq` from $a_0$ for $n \ge 1$. -/
theorem acsSeq_eq_of_pos {R : Type*} [CommRing R] (a₀ b₀ : R) (f : ℕ → R) (q : R) {n : ℕ}
    (hn : 1 ≤ n) : acsSeq a₀ f q n = acsSeq b₀ f q n := by
  rw [acsSeq_eq_sum a₀ f q hn, acsSeq_eq_sum b₀ f q hn]

/-- Positive-index congruence for `QSeries.acsSeq` when $f$ and $g$ agree on indices $\ge 1$. -/
theorem acsSeq_congr {R : Type*} [CommRing R] (a₀ b₀ : R) {f g : ℕ → R}
    (hfg : ∀ i, 1 ≤ i → f i = g i) (q : R) {n : ℕ} (hn : 1 ≤ n) :
    acsSeq a₀ f q n = acsSeq b₀ g q n := by
  rw [acsSeq_eq_sum a₀ f q hn, acsSeq_eq_sum b₀ g q hn]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hfg i (Finset.mem_Icc.mp hi).1]

/-- Ring homomorphisms commute with `QSeries.acsSeq`. -/
theorem acsSeq_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a₀ : R)
    (f : ℕ → R) (q : R) (n : ℕ) :
    φ (acsSeq a₀ f q n) = acsSeq (φ a₀) (φ ∘ f) (φ q) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [acsSeq_succ, ih]

private lemma sum_Icc_sub_acsSeq {R : Type*} [CommRing R] (a₀ : R) (f : ℕ → R) (q : R) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 (n + 1), f i) - acsSeq a₀ f q (n + 1) =
      ∑ i ∈ Finset.Ico 1 (n + 1), acsSeq a₀ f q i * q ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), acsSeq_succ,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ← ih]; ring

private lemma summable_norm_acsSeq_mul_pow (f : Polynomial ℂ) (a₀ : ℂ) {q x : ℂ}
    (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    Summable fun n : ℕ ↦ ‖acsSeq a₀ (fun i ↦ f.eval (i : ℂ)) q (n + 1) * x ^ (n + 1)‖ := by
  let D : ℕ := f.support.sup id
  let Cf : ℝ := ∑ k ∈ f.support, ‖f.coeff k‖
  let M : ℝ := Cf * Real.exp (1 - ‖q‖)⁻¹
  have hprod : ∀ i m : ℕ, ‖∏ j ∈ Finset.Ico i m, (1 - q ^ j)‖ ≤ Real.exp (1 - ‖q‖)⁻¹ := fun i m ↦ by
    calc ‖∏ j ∈ Finset.Ico i m, (1 - q ^ j)‖
        = ∏ j ∈ Finset.Ico i m, ‖1 - q ^ j‖ := norm_prod _ _
      _ ≤ ∏ j ∈ Finset.Ico i m, Real.exp (‖q‖ ^ j) := Finset.prod_le_prod₀
          (fun _ _ ↦ norm_nonneg _) fun j _ ↦ (norm_sub_le _ _).trans
            (by rw [norm_one, norm_pow, add_comm]; exact Real.add_one_le_exp _)
      _ = Real.exp (∑ j ∈ Finset.Ico i m, ‖q‖ ^ j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 - ‖q‖)⁻¹ := Real.exp_le_exp.mpr <| by
          rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq]
          exact (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum _
            fun _ _ ↦ pow_nonneg (norm_nonneg q) _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_succ_pow_mul_norm hx (D + 1)).mul_left M)
  have heval_le : ∀ i ∈ Finset.Icc 1 (n + 1), ‖f.eval (i : ℂ)‖ ≤ Cf * ((n + 1 : ℕ) : ℝ) ^ D := by
    intro i hi; rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    calc ‖∑ k ∈ f.support, f.coeff k * (i : ℂ) ^ k‖
        ≤ ∑ k ∈ f.support, ‖f.coeff k * (i : ℂ) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ f.support, ‖f.coeff k‖ * ((n + 1 : ℕ) : ℝ) ^ D := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg i)
            (by exact_mod_cast (Finset.mem_Icc.mp hi).2) k).trans
            (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) (Finset.le_sup (f := id) hk)))
            (norm_nonneg _)
      _ = Cf * ((n + 1 : ℕ) : ℝ) ^ D := (Finset.sum_mul _ _ _).symm
  have hacs_le : ‖acsSeq a₀ (fun i ↦ f.eval (i : ℂ)) q (n + 1)‖ ≤
      M * ((n + 1 : ℕ) : ℝ) ^ (D + 1) := by
    rw [acsSeq_eq_sum _ _ _ (Nat.succ_pos n)]
    calc ‖∑ i ∈ Finset.Icc 1 (n + 1), f.eval (i : ℂ) * ∏ j ∈ Finset.Ico i (n + 1), (1 - q ^ j)‖
        ≤ ∑ i ∈ Finset.Icc 1 (n + 1),
            ‖f.eval (i : ℂ) * ∏ j ∈ Finset.Ico i (n + 1), (1 - q ^ j)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.Icc 1 (n + 1), (Cf * ((n + 1 : ℕ) : ℝ) ^ D) * Real.exp (1 - ‖q‖)⁻¹ :=
          Finset.sum_le_sum fun i hi ↦ by
            rw [norm_mul]
            exact mul_le_mul (heval_le i hi) (hprod i (n + 1)) (norm_nonneg _) (by positivity)
      _ = M * ((n + 1 : ℕ) : ℝ) ^ (D + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, pow_succ']
          dsimp only [M]; ring
  rw [norm_mul, norm_pow]
  calc ‖acsSeq a₀ (fun i ↦ f.eval (i : ℂ)) q (n + 1)‖ * ‖x‖ ^ (n + 1)
      ≤ (M * ((n + 1 : ℕ) : ℝ) ^ (D + 1)) * ‖x‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hacs_le (pow_nonneg (norm_nonneg x) _)
    _ = M * (((n + 1 : ℕ) : ℝ) ^ (D + 1) * ‖x‖ ^ (n + 1)) := by ring

private lemma acsSeq_genFun_tendsto_partial (f : Polynomial ℂ) (a₀ : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    let F : ℂ → ℂ := fun x ↦ ∑' n : ℕ, f.eval ((n + 1 : ℕ) : ℂ) * x ^ (n + 1)
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m * F (q ^ (m + 1)) *
        q ^ (m + 1).choose 2 / TauCeti.qPochhammer q q (m + 1)) Filter.atTop
      (nhds (∑' n : ℕ, acsSeq a₀ (fun i ↦ f.eval (i : ℂ)) q (n + 1) * q ^ (n + 1))) := by
  intro F
  let g : ℕ → ℂ := fun i ↦ f.eval (i : ℂ)
  let A : ℂ → ℂ := fun x ↦ ∑' n : ℕ, acsSeq a₀ g q (n + 1) * x ^ (n + 1)
  have hF_sum : ∀ {x : ℂ}, ‖x‖ < 1 → Summable fun n : ℕ ↦ g (n + 1) * x ^ (n + 1) := fun hx ↦ by
    refine (summable_sum (s := f.support) fun k _ ↦
      (hasSum_pow_mul_pow_eq_eulerianPoly k hx).summable.mul_left (f.coeff k)).congr fun n ↦ ?_
    dsimp only [g]; rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hA_step : ∀ {x : ℂ}, ‖x‖ < 1 → A x = F x / (1 - x) - (x / (1 - x)) * A (q * x) := by
    intro x hx
    have hqx : ‖q * x‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg x) hq.le).trans_lt hx
    have hAx := (summable_norm_acsSeq_mul_pow f a₀ hq hx).of_norm
    have hAqx := (summable_norm_acsSeq_mul_pow f a₀ hq hqx).of_norm
    have hrem_sum : Summable fun n : ℕ ↦ (1 - q ^ n) * acsSeq a₀ g q n * x ^ (n + 1) := by
      rw [← summable_nat_add_iff 1]
      exact ((hAx.mul_left x).sub (hAqx.mul_left x)).congr fun m ↦ by
        rw [mul_pow, pow_succ' x (m + 1)]; ring
    have hshift : (∑' n : ℕ, (1 - q ^ n) * acsSeq a₀ g q n * x ^ (n + 1)) =
        x * A x - x * A (q * x) := by
      rw [hrem_sum.tsum_eq_zero_add, pow_zero, sub_self, zero_mul, zero_mul, zero_add,
        ← hAx.tsum_mul_left, ← hAqx.tsum_mul_left, ← (hAx.mul_left x).tsum_sub (hAqx.mul_left x)]
      exact tsum_congr fun m ↦ by rw [mul_pow, pow_succ' x (m + 1)]; ring
    have hAeq : A x = F x + (x * A x - x * A (q * x)) := by
      rw [← hshift, ← (hF_sum hx).tsum_add hrem_sum]
      exact tsum_congr fun n ↦ by rw [acsSeq_succ, add_mul]
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hx; exact lt_irrefl 1 hx
    apply mul_left_cancel₀ h1x
    calc (1 - x) * A x = A x - x * A x := by ring
      _ = F x - x * A (q * x) := by linear_combination hAeq
      _ = (1 - x) * (F x / (1 - x) - (x / (1 - x)) * A (q * x)) := by field_simp [h1x]
  have hiter : ∀ N : ℕ, A q =
      (∑ m ∈ Finset.range N, (-1 : ℂ) ^ m * F (q ^ (m + 1)) * q ^ (m + 1).choose 2 /
        TauCeti.qPochhammer q q (m + 1)) +
      ((-1 : ℂ) ^ N * q ^ (N + 1).choose 2 / TauCeti.qPochhammer q q N) * A (q ^ (N + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hqN : ‖q ^ (N + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero N)
      have hst := hA_step hqN
      rw [← pow_succ' q (N + 1)] at hst
      rw [ih, Finset.sum_range_succ, TauCeti.qPochhammer_succ q q N, ← pow_succ' q N, hst,
        choose_two_succ (N + 1), pow_add q ((N + 1).choose 2) (N + 1)]
      field_simp [one_sub_pow_succ_ne_zero hq N,
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq N]
      ring
  have hR_tend : Filter.Tendsto
      (fun N : ℕ ↦ ((-1 : ℂ) ^ N * q ^ (N + 1).choose 2 / TauCeti.qPochhammer q q N) *
        A (q ^ (N + 1))) Filter.atTop (nhds 0) := by
    let MA : ℝ := ∑' m : ℕ, ‖acsSeq a₀ g q (m + 1) * q ^ (m + 1)‖
    let K : ℝ := MA * (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹
    have hMA : ∀ N : ℕ, ‖A (q ^ (N + 1))‖ ≤ MA := fun N ↦ by
      have hqN : ‖q ^ (N + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero N)
      refine (norm_tsum_le_tsum_norm (summable_norm_acsSeq_mul_pow f a₀ hq hqN)).trans
        ((summable_norm_acsSeq_mul_pow f a₀ hq hqN).tsum_le_tsum (fun m ↦ ?_)
          (summable_norm_acsSeq_mul_pow f a₀ hq hq))
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (norm_nonneg q) _)
        (pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero N)) _) (norm_nonneg _)
    have hbound : Filter.Tendsto (fun N : ℕ ↦ K * ‖q‖ ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa using hq : ‖‖q‖‖ < 1))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbound)
    have hch : N ≤ (N + 1).choose 2 := by
      cases N with
      | zero => exact Nat.zero_le _
      | succ m =>
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact (Nat.mul_div_cancel_left (m + 1) two_pos).symm.trans_le
          (Nat.div_le_div_right (Nat.mul_le_mul_right (m + 1) (by omega)))
    have hden :=
      inv_anti₀ (qPochhammerInf_norm_pos hq) (qPochhammerInf_norm_le_norm_qPochhammer hq N)
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      div_eq_mul_inv]
    calc ‖q‖ ^ (N + 1).choose 2 * ‖TauCeti.qPochhammer q q N‖⁻¹ * ‖A (q ^ (N + 1))‖
        ≤ ‖q‖ ^ N * (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ * MA :=
          mul_le_mul (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hch) hden
            (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg (norm_nonneg q) N))
            (hMA N) (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg q) N)
              (inv_nonneg.mpr (qPochhammerInf_norm_pos hq).le))
      _ = K * ‖q‖ ^ N := by dsimp only [K]; ring
  have hsub : (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m * F (q ^ (m + 1)) *
        q ^ (m + 1).choose 2 / TauCeti.qPochhammer q q (m + 1)) =
      fun N : ℕ ↦ A q - ((-1 : ℂ) ^ N * q ^ (N + 1).choose 2 /
        TauCeti.qPochhammer q q N) * A (q ^ (N + 1)) :=
    funext fun N ↦ eq_sub_of_add_eq (hiter N).symm
  rw [hsub]; simpa using tendsto_const_nhds.sub hR_tend

private lemma tsum_acsSeq_mul_pow_eq (f : Polynomial ℂ) (a₀ : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, acsSeq a₀ (fun i ↦ f.eval (i : ℂ)) q (n + 1) * q ^ (n + 1)) =
      ∑' n : ℕ, (∑ i ∈ Finset.Icc 1 (n + 1), f.eval (i : ℂ)) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q := by
  let g : ℕ → ℂ := fun i ↦ f.eval (i : ℂ)
  let F : ℂ → ℂ := fun x ↦ ∑' n : ℕ, g (n + 1) * x ^ (n + 1)
  have hF_eq : ∀ {x : ℂ}, ‖x‖ < 1 →
      F x = ∑ k ∈ f.support,
        f.coeff k * (x * Equiv.Perm.eulerianPoly x 1 k / (1 - x) ^ (k + 1)) := by
    intro x hx
    have hs := hasSum_sum (s := f.support) fun k _ ↦
      (hasSum_pow_mul_pow_eq_eulerianPoly k hx).mul_left (f.coeff k)
    rw [← hs.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [g]; rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  let T : ℕ → ℕ → ℂ := fun k m ↦
    f.coeff k * ((-1 : ℂ) ^ m * q ^ ((m + 2).choose 2) *
      Equiv.Perm.eulerianPoly (q ^ (m + 1)) 1 k /
        ((1 - q ^ (m + 1)) ^ (k + 1) * TauCeti.qPochhammer q q (m + 1)))
  have hT_sum : ∀ k ∈ f.support, Summable (T k) := fun k _ ↦
    (summable_ramanujanUchimura_eulerian k (k + 1) hq).mul_left _
  have hF_term : ∀ m : ℕ, (-1 : ℂ) ^ m * F (q ^ (m + 1)) * q ^ (m + 1).choose 2 /
      TauCeti.qPochhammer q q (m + 1) = ∑ k ∈ f.support, T k m := fun m ↦ by
    have hqm : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    rw [hF_eq hqm, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [T]; rw [choose_two_succ (m + 1), pow_add q ((m + 1).choose 2) (m + 1)]
    have h1q := one_sub_pow_succ_ne_zero hq m
    have hqp := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
    rw [TauCeti.qPochhammer_succ q q m, ← pow_succ' q m]
    field_simp [h1q, hqp]
  have hsum_part : Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * F (q ^ (m + 1)) *
      q ^ (m + 1).choose 2 / TauCeti.qPochhammer q q (m + 1) := by
    simp_rw [hF_term]; exact summable_sum hT_sum
  rw [tendsto_nhds_unique (acsSeq_genFun_tendsto_partial f a₀ hq)
    hsum_part.hasSum.tendsto_sum_nat]
  simp_rw [hF_term]
  rw [(hasSum_sum fun k hk ↦ (hT_sum k hk).hasSum).tsum_eq]
  have hS_eq : ∀ k : ℕ, (∑' m : ℕ, T k m) = ∑' n : ℕ,
      f.coeff k * ((∑ i ∈ Finset.Icc 1 (n + 1), (i : ℂ) ^ k) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q) := fun k ↦ by
    dsimp only [T]; rw [tsum_mul_left, tsum_mul_left, tsum_uchimuraSumPow_eq_ramanujan k hq]
  have hS_sum : ∀ k ∈ f.support, Summable fun n : ℕ ↦
      f.coeff k * ((∑ i ∈ Finset.Icc 1 (n + 1), (i : ℂ) ^ k) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q) :=
    fun k _ ↦ (summable_uchimuraSumPow k hq).mul_left _
  rw [Finset.sum_congr rfl fun k _ ↦ hS_eq k,
    ← (hasSum_sum fun k hk ↦ (hS_sum k hk).hasSum).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Andrews--Crippa--Simon limit theorem**: for any polynomial $f \in \mathbb{C}[X]$, any
initial value $a_0 \in \mathbb{C}$, and $\lVert q \rVert < 1$,
$\lim_{n \to \infty} (\sum_{i=1}^n f(i) - a_n(q)) =
\sum_{n=1}^\infty (\sum_{i=1}^n f(i)) q^n (q^{n+1}; q)_\infty$. -/
theorem tendsto_sum_sub_acsSeq (f : Polynomial ℂ) (a₀ : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (∑ i ∈ Finset.Icc 1 n, f.eval (i : ℂ)) - acsSeq a₀ (fun i ↦ f.eval (i : ℂ)) q n)
      Filter.atTop
      (nhds (∑' n : ℕ, (∑ i ∈ Finset.Icc 1 (n + 1), f.eval (i : ℂ)) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q)) := by
  rw [← tsum_acsSeq_mul_pow_eq f a₀ hq]
  refine (((summable_norm_acsSeq_mul_pow f a₀ hq hq).of_norm.hasSum.tendsto_sum_nat).comp
    (Filter.tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.comp_apply, Nat.add_sub_cancel, sum_Icc_sub_acsSeq, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j]

/-- Difference polynomial $f_k(X) = \sum_{j=1}^k \binom{k}{j} (-1)^{j-1} X^{k-j}$. -/
noncomputable def powerDiffPoly (k : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.Icc 1 k,
    Polynomial.C ((k.choose j : ℂ) * (-1 : ℂ) ^ (j - 1)) * Polynomial.X ^ (k - j)

/-- Explicit defining formula for `QSeries.powerDiffPoly`. -/
theorem powerDiffPoly_def (k : ℕ) :
    powerDiffPoly k =
      ∑ j ∈ Finset.Icc 1 k,
        Polynomial.C ((k.choose j : ℂ) * (-1 : ℂ) ^ (j - 1)) * Polynomial.X ^ (k - j) := rfl

/-- Zero value `powerDiffPoly 0 = 0`. -/
@[simp, grind =]
theorem powerDiffPoly_zero : powerDiffPoly 0 = 0 := by simp [powerDiffPoly_def]

/-- Evaluation of `QSeries.powerDiffPoly`: `(powerDiffPoly k).eval x = x^k - (x - 1)^k`. -/
theorem powerDiffPoly_eval (k : ℕ) (x : ℂ) :
    (powerDiffPoly k).eval x = x ^ k - (x - 1) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    have hbin : (x - 1) ^ (k + 1) = x ^ (k + 1) + ∑ j ∈ Finset.range (k + 1),
        ((k + 1).choose (j + 1) : ℂ) * (-1 : ℂ) ^ (j + 1) * x ^ (k - j) := by
      rw [sub_eq_add_neg, add_pow, ← Finset.sum_range_reflect, Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one]
      rw [add_comm _ (x ^ (k + 1))]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hkj : k + 1 - (j + 1) = k - j := by omega
      have hkj2 : k + 1 - (k - j) = j + 1 := by omega
      have hch : (k + 1).choose (k - j) = (k + 1).choose (j + 1) := by
        rw [← Nat.choose_symm (by omega : k - j ≤ k + 1), hkj2]
      rw [hkj, hkj2, hch]; ring
    rw [hbin, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib,
      powerDiffPoly_def, Polynomial.eval_finsetSum, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [show 1 + j - 1 = j by omega, show (k + 1) - (1 + j) = k - j by omega,
      show 1 + j = j + 1 by omega, pow_succ (-1 : ℂ) j]
    ring

/-- Binomial identity `powerDiffPoly k = X^k - (X - 1)^k` in `Polynomial ℂ`. -/
theorem powerDiffPoly_eq_sub (k : ℕ) :
    powerDiffPoly k = Polynomial.X ^ k - (Polynomial.X - 1) ^ k :=
  Polynomial.funext fun x ↦ by simp [powerDiffPoly_eval]

/-- Telescoping sum $\sum_{i=1}^n f_k(i) = n^k$ for $k \ge 1$. -/
theorem sum_Icc_powerDiffPoly {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (powerDiffPoly k).eval (i : ℂ) = (n : ℂ) ^ k := by
  induction n with
  | zero => simp [zero_pow (Nat.ne_of_gt hk)]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, powerDiffPoly_eval]
    push_cast; ring

/-- Repaired moment-limit corollary for all $k \ge 1$ and $\lVert q \rVert < 1$:
$\lim_{n \to \infty} (n^k - a_{n,k}(q)) = M_k(q)$. -/
theorem tendsto_pow_sub_acsSeq_uchimura {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℂ) ^ k - acsSeq 1 (fun i ↦ (powerDiffPoly k).eval (i : ℂ)) q n)
      Filter.atTop (nhds (uchimuraMomentSeries k q)) := by
  have h := tendsto_sum_sub_acsSeq (powerDiffPoly k) 1 hq
  simp_rw [sum_Icc_powerDiffPoly hk] at h
  rwa [← uchimuraMomentSeries_def] at h

/-- Sharpness witness at $k = 0$: $n^0 - a_{n,0}(q) \to 1$, whereas
$M_0(q) = 1 - (q; q)_\infty \ne 1$ for every $\lVert q \rVert < 1$. -/
theorem tendsto_pow_zero_sub_acsSeq_ne_uchimuraMomentSeries {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto
        (fun n : ℕ ↦ (n : ℂ) ^ 0 - acsSeq 1 (fun i ↦ (powerDiffPoly 0).eval (i : ℂ)) q n)
        Filter.atTop (nhds 1) ∧
      uchimuraMomentSeries 0 q = 1 - TauCeti.qPochhammerInf q q ∧
      uchimuraMomentSeries 0 q ≠ 1 := by
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℂ) ^ 0 - acsSeq 1 (fun i ↦ (powerDiffPoly 0).eval (i : ℂ)) q n)
      Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hacs : acsSeq 1 (fun i ↦ (powerDiffPoly 0).eval (i : ℂ)) q n = 0 := by
      rw [acsSeq_eq_sum _ _ _ hn]; exact Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hacs, pow_zero, sub_zero]
  have h1 := tsum_uchimura_prob_eq_one hq
  have hsum : Summable fun n : ℕ ↦ q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
    simpa using summable_uchimuraPGFTerm (x := (1 : ℂ)) hq (by simpa using hq)
  rw [hsum.tsum_eq_zero_add, pow_zero, one_mul, zero_add, pow_one] at h1
  have hm0 : uchimuraMomentSeries 0 q = 1 - TauCeti.qPochhammerInf q q := by
    rw [uchimuraMomentSeries_def]
    have heq : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 0 * q ^ (n + 1) *
          TauCeti.qPochhammerInf (q ^ (n + 2)) q) =
        ∑' n : ℕ, q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 1 + 1)) q :=
      tsum_congr fun n ↦ by simp
    rw [heq]; linear_combination h1
  have hne : uchimuraMomentSeries 0 q ≠ 1 := fun h ↦
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq (by rw [hm0] at h; linear_combination -h)
  exact ⟨htend, hm0, hne⟩

/-- Combined limit form of Uchimura's and Ramanujan's moment identities for $k \ge 1$ and
$\lVert q \rVert < 1$. -/
theorem uchimura_four_way_limit {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto
        (fun n : ℕ ↦ (n : ℂ) ^ k - acsSeq 1 (fun i ↦ (powerDiffPoly k).eval (i : ℂ)) q n)
        Filter.atTop (nhds (uchimuraMomentSeries k q)) ∧
      uchimuraMomentSeries k q =
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) *
          Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
            ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) :=
  ⟨tendsto_pow_sub_acsSeq_uchimura hk hq, uchimuraMomentSeries_eq_tsum_ramanujan k hq⟩

/-- Recurrence coefficient sequence for Dilcher's binomial limit:
`0` when $k = 0$ and $\binom{n - 1}{k - 1}$ when $k \ge 1$. -/
def dilcherRecCoeff (k n : ℕ) : ℂ :=
  if k = 0 then 0 else ((n - 1).choose (k - 1) : ℂ)

/-- Defining formula for `QSeries.dilcherRecCoeff`. -/
theorem dilcherRecCoeff_def (k n : ℕ) :
    dilcherRecCoeff k n = if k = 0 then 0 else ((n - 1).choose (k - 1) : ℂ) := rfl

/-- Zero-order specialization `dilcherRecCoeff 0 n = 0`. -/
@[simp, grind =]
theorem dilcherRecCoeff_zero (n : ℕ) : dilcherRecCoeff 0 n = 0 := rfl

/-- Positive-order specialization `dilcherRecCoeff (m + 1) (i + 1) = (i.choose m : ℂ)`. -/
@[simp, grind =]
theorem dilcherRecCoeff_succ (m i : ℕ) :
    dilcherRecCoeff (m + 1) (i + 1) = (i.choose m : ℂ) := by
  simp [dilcherRecCoeff_def]

private noncomputable def chooseShiftPoly (m : ℕ) : Polynomial ℂ :=
  Polynomial.C ((m.factorial : ℂ)⁻¹) *
    ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : ℂ))

private lemma chooseShiftPoly_eval_succ (m i : ℕ) :
    (chooseShiftPoly m).eval ((i + 1 : ℕ) : ℂ) = (i.choose m : ℂ) := by
  simp only [chooseShiftPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]
  by_cases him : m ≤ i
  · have hprod : (∏ j ∈ Finset.range m, (((i + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ))) =
        (i.descFactorial m : ℂ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Nat.cast_sub ((Finset.mem_range.mp hj).le.trans him)]; push_cast; ring
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]
  · have hlt : i < m := Nat.lt_of_not_le him
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _), mul_zero,
      Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

private lemma sum_Icc_choose_succ (m n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (((i - 1).choose m : ℕ) : ℂ) = (n.choose (m + 1) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.add_sub_cancel,
      Nat.choose_succ_succ n m, Nat.cast_add, add_comm]

/-- Dilcher's binomial limit corollary for all $k \in \mathbb{N}$ and $\lVert q \rVert < 1$:
$\lim_{n \to \infty} (\binom{n}{k} - a_{n,k}(q)) =
\sum_{n=0}^\infty \binom{n}{k} q^n (q^{n+1}; q)_\infty$. -/
theorem tendsto_choose_sub_acsSeq_dilcher (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n.choose k : ℂ) - acsSeq 1 (dilcherRecCoeff k) q n)
      Filter.atTop
      (nhds (∑' n : ℕ, (n.choose k : ℂ) * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q)) := by
  cases k with
  | zero =>
    have hrhs : (∑' n : ℕ, (n.choose 0 : ℂ) * q ^ n *
          TauCeti.qPochhammerInf (q ^ (n + 1)) q) = 1 := by simpa using tsum_uchimura_prob_eq_one hq
    rw [hrhs]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hacs : acsSeq 1 (dilcherRecCoeff 0) q n = 0 := by
      rw [acsSeq_eq_sum _ _ _ hn]; exact Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hacs, Nat.choose_zero_right, Nat.cast_one, sub_zero]
  | succ m =>
    have h := tendsto_sum_sub_acsSeq (chooseShiftPoly m) 1 hq
    have heval : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (chooseShiftPoly m).eval (i : ℂ) =
        (n.choose (m + 1) : ℂ) := fun n ↦ by
      rw [← sum_Icc_choose_succ m n]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
      rw [chooseShiftPoly_eval_succ, Nat.add_sub_cancel]
    have heq_pos : ∀ i : ℕ, 1 ≤ i →
        (chooseShiftPoly m).eval (i : ℂ) = dilcherRecCoeff (m + 1) i := fun i hi ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [chooseShiftPoly_eval_succ, dilcherRecCoeff_succ]
    have hlhs : (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, (chooseShiftPoly m).eval (i : ℂ)) -
          acsSeq 1 (fun i ↦ (chooseShiftPoly m).eval (i : ℂ)) q n) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ (n.choose (m + 1) : ℂ) - acsSeq 1 (dilcherRecCoeff (m + 1)) q n := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [heval n, acsSeq_congr 1 1 heq_pos q hn]
    have hrhs : (∑' n : ℕ, (∑ i ∈ Finset.Icc 1 (n + 1), (chooseShiftPoly m).eval (i : ℂ)) *
          q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q) =
        ∑' n : ℕ, (n.choose (m + 1) : ℂ) * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
      have hs : Summable fun n : ℕ ↦ (n.choose (m + 1) : ℂ) * q ^ n *
          TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
        rw [← summable_nat_add_iff (m + 1)]
        exact (summable_dilcher_uchimura_term (m + 1) hq).congr fun n ↦ by rw [add_assoc]
      rw [hs.tsum_eq_zero_add, Nat.choose_zero_succ, Nat.cast_zero, zero_mul, zero_mul, zero_add]
      exact tsum_congr fun n ↦ by rw [heval (n + 1)]
    rw [hrhs] at h
    exact h.congr' hlhs

/-- Four-term Dilcher identity combining the Andrews--Crippa--Simon limit with all three
$q$-series representations of Dilcher's identity for $k \ge 1$ and $\lVert q \rVert < 1$. -/
theorem dilcher_four_way_limit {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun n : ℕ ↦ (n.choose k : ℂ) - acsSeq 1 (dilcherRecCoeff k) q n)
        Filter.atTop
        (nhds (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
          TauCeti.qPochhammerInf (q ^ (n + k + 1)) q)) ∧
      (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
          TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) =
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2 - k.choose 2) /
          ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) ∧
      (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
          TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) =
        q ^ (-(k.choose 2 : ℤ)) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2) /
            ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) ∧
      (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
          TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) = dilcherNestedSum k q := by
  have hd := dilcher_three_way_identity hk hq
  have ht := tendsto_choose_sub_acsSeq_dilcher k hq
  rw [← tsum_dilcher_uchimura_eq_tsum_choose k hq] at ht
  exact ⟨ht, hd.2.1, hd.1, hd.2.2.1⟩

end AndrewsCrippaSimon

/-! ### Part 5: Concrete non-vacuity witness -/

section Witnesses

/-- Concrete non-vacuity witness at $q = 1 / 2$ for Uchimura's and Dilcher's identities together
with the Andrews--Crippa--Simon limit at $k = 1$. -/
theorem uchimuraAndDilcher_one_half_witness :
    uchimuraMomentSeries 1 (1 / 2) = divisorGenSeries 1 (1 / 2) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℂ) ^ 1 - acsSeq 1 (fun i ↦ (powerDiffPoly 1).eval (i : ℂ)) (1 / 2) n)
        Filter.atTop (nhds (divisorGenSeries 1 (1 / 2))) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hu := uchimura_identity hq
  have heq : uchimuraMomentSeries 1 (1 / 2) = divisorGenSeries 1 (1 / 2) :=
    hu.1.trans (hu.2.1.trans hu.2.2)
  exact ⟨heq, heq ▸ tendsto_pow_sub_acsSeq_uchimura (k := 1) le_rfl hq⟩

end Witnesses

end QSeries

end Papers.arxiv_2501_15869
