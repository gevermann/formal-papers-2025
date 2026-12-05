module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Mircea Merca, "From
   crank to congruences", arXiv:2505.19991, https://arxiv.org/abs/2505.19991. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QuintupleProduct
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Papers.arxiv_2505_19991.FineCooper

import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Analytic Quintuple Product, Fine, Cooper, and $5$-Dissection Identities

This module establishes the analytic $\lVert q \rVert < 1$ evaluations over any complete normed
field `𝕜` (including $\mathbb{C}$) for `arXiv:2505.19991v1` ("From crank to congruences" by
T. Amdeberhan and M. Merca), building on `FineCooper` and proved with standard Lean axioms:

1. **Analytic Quintuple Product Identity**: `quintuple_product_analytic`.
2. **Analytic Fine & Cooper Identities**: `qPochhammerInf_pow_five_div_sq_eq_tsum_fine` and
   `qPochhammerInf_sq_pow_five_div_sq_eq_tsum_cooper`.
3. **Analytic $5$-Dissection & Quintisections**: `qPochhammerInf_eq_five_dissection`,
   `qPochhammerInf_sq_quintisection`, and `qPochhammerInf_cube_quintisection`.

## Main declarations

* `Papers.«arxiv-2505.19991».quintuple_product_analytic`.
* `Papers.«arxiv-2505.19991».qPochhammerInf_pow_five_div_sq_eq_tsum_fine`,
  `Papers.«arxiv-2505.19991».qPochhammerInf_sq_pow_five_div_sq_eq_tsum_cooper`.
* `Papers.«arxiv-2505.19991».qPochhammerInf_eq_five_dissection`,
  `Papers.«arxiv-2505.19991».qPochhammerInf_sq_quintisection`,
  `Papers.«arxiv-2505.19991».qPochhammerInf_cube_quintisection`.

## Source correspondence

* Section 1 (`Lemma 1` (a)--(b) and Ramanujan's $5$-dissection of $\phi(q)$, lines 139--160 of
  `main.tex`): `qPochhammerInf_eq_five_dissection`, `qPochhammerInf_sq_quintisection`,
  `qPochhammerInf_cube_quintisection` (formal versions in `QuintupleDissection`).
* Section 4 & Section 7.4: `qPochhammerInf_pow_five_div_sq_eq_tsum_fine` and
  `qPochhammerInf_sq_pow_five_div_sq_eq_tsum_cooper` (formal versions in `FineCooper`).
-/

@[expose] public section

namespace Papers.arxiv_2505_19991

open QAnalogue
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Analytic Evaluations on $\lVert q \rVert < 1$ -/

section AnalyticIdentities

private lemma norm_pow_lt_one_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {n : ℕ} (hn : 0 < n) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn.ne'

private lemma norm_natCast_le_self {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (k : 𝕜) 1).trans (by rw [norm_one]; linarith)

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- **Analytic Quintuple Product Identity** in $(z; q)_\infty$ sign convention over any complete
normed field `𝕜` (including $\mathbb{C}$): for $\lVert q \rVert < 1$ and $z \ne 0$,
$(q; q)_\infty (z; q)_\infty (q / z; q)_\infty (q z^2; q^2)_\infty (q / z^2; q^2)_\infty =
\sum_{n \in \mathbb{Z}} (z^{3n} - z^{1 - 3n}) q^{n(3n-1)/2}$. -/
theorem quintuple_product_analytic {z q : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
        TauCeti.qPochhammerInf (q / z) q *
        TauCeti.qPochhammerInf (q * z ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q / z ^ 2) (q ^ 2) =
      ∑' n : ℤ, (z ^ (3 * n) - z ^ (1 - 3 * n)) * q ^ (n * (3 * n - 1) / 2) := by
  have hw := QCalculus.tsum_quintuple_product hq (neg_ne_zero.mpr hz)
  rw [QCalculus.quintupleProduct_def, neg_div_neg_eq, neg_neg, neg_sq] at hw
  have hLHS : TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
      TauCeti.qPochhammerInf (q / z) q * TauCeti.qPochhammerInf (q * z ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (q / z ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf (q / z) q * TauCeti.qPochhammerInf z q *
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q / z ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q * z ^ 2) (q ^ 2) := by ring
  rw [hLHS, ← hw]
  refine tsum_congr fun n ↦ ?_
  have h1 : (-1 : 𝕜) ^ n * (-z) ^ (3 * n) = z ^ (3 * n) := by
    rw [show -z = (-1 : 𝕜) * z by ring, mul_zpow, ← mul_assoc,
      ← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), show n + 3 * n = 2 * (2 * n) by omega,
      zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, one_mul]
  have h2 : (-1 : 𝕜) ^ n * (-z) ^ (1 - 3 * n) = -(z ^ (1 - 3 * n)) := by
    rw [show -z = (-1 : 𝕜) * z by ring, mul_zpow, ← mul_assoc,
      ← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), show n + (1 - 3 * n) = 1 + 2 * (-n) by omega,
      zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_one, zpow_mul, zpow_two, neg_mul_neg,
      one_mul, one_zpow, mul_one, neg_one_mul]
  calc (-1 : 𝕜) ^ n * q ^ (n * (3 * n - 1) / 2) * ((-z) ^ (3 * n) + (-z) ^ (1 - 3 * n))
      = ((-1 : 𝕜) ^ n * (-z) ^ (3 * n) + (-1 : 𝕜) ^ n * (-z) ^ (1 - 3 * n)) *
          q ^ (n * (3 * n - 1) / 2) := by ring
    _ = (z ^ (3 * n) - z ^ (1 - 3 * n)) * q ^ (n * (3 * n - 1) / 2) := by
      rw [h1, h2, ← sub_eq_add_neg]

omit [CompleteSpace 𝕜] in
private lemma summable_evalZ_of_linear_bound {F : ℤ⟦X⟧} {q : 𝕜} (hq : ‖q‖ < 1) (C : ℝ)
    (hC : ∀ n : ℕ, ‖((PowerSeries.coeff n F : ℤ) : 𝕜)‖ ≤ C * (n : ℝ) + C) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n‖ := by
  have hg0 : Summable fun n : ℕ ↦ C * ‖q‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hg1 : Summable fun n : ℕ ↦ C * ((n : ℝ) * ‖q‖ ^ n) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (r := ‖q‖) 1 (by simpa using hq)
    simpa only [pow_one] using h1.mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hg1.add hg0)
  rw [norm_mul, norm_pow]
  calc ‖((PowerSeries.coeff n F : ℤ) : 𝕜)‖ * ‖q‖ ^ n
      ≤ (C * (n : ℝ) + C) * ‖q‖ ^ n :=
        mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg q) n)
    _ = C * ((n : ℝ) * ‖q‖ ^ n) + C * ‖q‖ ^ n := by ring

private lemma evalZ_mul {F G : ℤ⟦X⟧} {q : 𝕜}
    (hF : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n‖)
    (hG : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n G : ℤ) : 𝕜) * q ^ n‖) :
    (Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (F * G) : ℤ) : 𝕜) * q ^ n‖) ∧
      (∑' n : ℕ, ((PowerSeries.coeff n (F * G) : ℤ) : 𝕜) * q ^ n) =
        (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n) *
          (∑' n : ℕ, ((PowerSeries.coeff n G : ℤ) : 𝕜) * q ^ n) := by
  have hterm : ∀ n : ℕ, ((PowerSeries.coeff n (F * G) : ℤ) : 𝕜) * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n,
        (((PowerSeries.coeff kl.1 F : ℤ) : 𝕜) * q ^ kl.1) *
          (((PowerSeries.coeff kl.2 G : ℤ) : 𝕜) * q ^ kl.2) := fun n ↦ by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl; rw [Int.cast_mul, ← hkl, pow_add]; ring
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG)
    simp only [hterm]
    exact le_rfl
  · rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG]
    exact tsum_congr fun n ↦ hterm n

private lemma evalZ_pow {F : ℤ⟦X⟧} {q : 𝕜}
    (hF : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n‖) (k : ℕ) :
    (Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (F ^ k) : ℤ) : 𝕜) * q ^ n‖) ∧
      (∑' n : ℕ, ((PowerSeries.coeff n (F ^ k) : ℤ) : 𝕜) * q ^ n) =
        (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hn; simp [PowerSeries.coeff_one, hn]
    · rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [PowerSeries.coeff_one, hn]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨hFk, heval⟩ := ih
    obtain ⟨hF1, hm⟩ := evalZ_mul hFk hF
    exact ⟨hF1, hm.trans (by rw [heval])⟩

private lemma evalZ_pentagonalSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦
        ‖((PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ) : ℤ) : 𝕜) * q ^ n‖) ∧
      (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ) : ℤ) : 𝕜) * q ^ n) =
        TauCeti.qPochhammerInf q q := by
  have hs : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ) : ℤ) : 𝕜) * q ^ n‖ := by
    refine summable_evalZ_of_linear_bound hq 1 fun n ↦ ?_
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
        Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
      have : (0 : ℝ) ≤ (pentagonal k : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn, Int.cast_zero, norm_zero]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
  refine ⟨hs, ?_⟩
  have h0 : ∀ n : ℕ, n ∉ Set.range pentagonal →
      ((PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ) : ℤ) : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn, Int.cast_zero, zero_mul]
  rw [← ((pentagonal_injective.hasSum_iff h0).mpr hs.of_norm.hasSum).tsum_eq,
    ← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  have hexp : k * (3 * k - 1) / 2 = (pentagonal k : ℤ) := by
    have := two_mul_natCast_pentagonal k; omega
  have hsign : (-1 : 𝕜) ^ k = (-1 : 𝕜) ^ k.natAbs := by
    cases k with
    | ofNat m => simp
    | negSucc m =>
      change (-1 : 𝕜) ^ Int.negSucc m = (-1 : 𝕜) ^ (m + 1)
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hsign, hexp, zpow_natCast]

private lemma evalZ_expand {F : ℤ⟦X⟧} {q : 𝕜} {k : ℕ} (hk : k ≠ 0)
    (hF : Summable fun m : ℕ ↦ ‖((PowerSeries.coeff m F : ℤ) : 𝕜) * (q ^ k) ^ m‖) :
    (Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (PowerSeries.expand k hk F) : ℤ) : 𝕜) * q ^ n‖) ∧
      (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.expand k hk F) : ℤ) : 𝕜) * q ^ n) =
        ∑' m : ℕ, ((PowerSeries.coeff m F : ℤ) : 𝕜) * (q ^ k) ^ m := by
  have hinj : Function.Injective (fun m : ℕ ↦ k * m) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  have h0n : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ k * m) →
      ‖((PowerSeries.coeff n (PowerSeries.expand k hk F) : ℤ) : 𝕜) * q ^ n‖ = 0 := fun n hn ↦ by
    rw [PowerSeries.coeff_expand_of_not_dvd k hk F fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩,
      Int.cast_zero, zero_mul, norm_zero]
  have h0 : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ k * m) →
      ((PowerSeries.coeff n (PowerSeries.expand k hk F) : ℤ) : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    rw [PowerSeries.coeff_expand_of_not_dvd k hk F fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩,
      Int.cast_zero, zero_mul]
  have hsn : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (PowerSeries.expand k hk F) : ℤ) : 𝕜) * q ^ n‖ := by
    refine (hinj.summable_iff h0n).mp (hF.congr fun m ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  refine ⟨hsn, ?_⟩
  rw [← ((hinj.hasSum_iff h0).mpr hsn.of_norm.hasSum).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  rw [PowerSeries.coeff_expand_mul, pow_mul]

/-- **Analytic Fine Identity** (`main.tex` Section 4 & Section 7.4) for $\lVert q \rVert < 1$ over
any complete normed field `𝕜`:
$\frac{(q; q)_\infty^5}{(q^2; q^2)_\infty^2} = \sum_{n \in \mathbb{Z}} (1 - 6n) q^{n(3n-1)/2}$. -/
theorem qPochhammerInf_pow_five_div_sq_eq_tsum_fine {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q ^ 5 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 =
      ∑' n : ℤ, (1 - 6 * (n : 𝕜)) * q ^ pentagonal n := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hne2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
  obtain ⟨hP, hP_val⟩ := evalZ_pentagonalSeries hq
  obtain ⟨hP2, hP2_val⟩ := evalZ_pentagonalSeries hq2
  obtain ⟨hE2, hE2_val⟩ := evalZ_expand (NeZero.ne 2) hP2
  obtain ⟨hP5, hP5_val⟩ := evalZ_pow hP 5
  obtain ⟨hE2_sq, hE2_sq_val⟩ := evalZ_pow hE2 2
  have hfine_norm : Summable fun m : ℕ ↦
      ‖((PowerSeries.coeff m (fineSeries ℤ) : ℤ) : 𝕜) * q ^ m‖ := by
    refine summable_evalZ_of_linear_bound hq 7 fun m ↦ ?_
    by_cases hm : m ∈ Set.range pentagonal
    · obtain ⟨n, rfl⟩ := hm
      rw [coeff_fineSeries_pentagonal]
      have hp := two_mul_natCast_pentagonal n
      have hle_int : ((1 - 6 * n).natAbs : ℝ) ≤ 7 * (pentagonal n : ℝ) + 7 := by
        have h1 : ((1 - 6 * n).natAbs : ℤ) ≤ 7 * (pentagonal n : ℤ) + 7 := by
          rcases Int.natAbs_eq (1 - 6 * n) with ha | ha <;>
            (rcases le_or_gt 0 n with hn0 | hn0 <;> nlinarith)
        exact_mod_cast h1
      calc ‖((1 - 6 * n : ℤ) : 𝕜)‖
          = ‖(((1 - 6 * n).natAbs : ℕ) : 𝕜)‖ := by
            rcases Int.natAbs_eq (1 - 6 * n) with heq | heq
            · conv_lhs => rw [heq]
              rw [Int.cast_natCast]
            · conv_lhs => rw [heq, Int.cast_neg, norm_neg, Int.cast_natCast]
        _ ≤ ((1 - 6 * n).natAbs : ℝ) := norm_natCast_le_self (𝕜 := 𝕜) _
        _ ≤ 7 * (pentagonal n : ℝ) + 7 := hle_int
    · rw [coeff_fineSeries_eq_zero ℤ hm, Int.cast_zero, norm_zero]
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
  obtain ⟨_, hmul_val⟩ := evalZ_mul hE2_sq hfine_norm
  have hf_id := pentagonalSeries_pow_five_eq_mul_fineSeries ℤ
  have heq_eval : TauCeti.qPochhammerInf q q ^ 5 =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
        (∑' m : ℕ, ((PowerSeries.coeff m (fineSeries ℤ) : ℤ) : 𝕜) * q ^ m) := by
    have hf5 : (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ ^ 5) : ℤ) : 𝕜) *
        q ^ n) =
        ∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.pentagonalSeries ℤ) ^ 2 * fineSeries ℤ) : ℤ) : 𝕜) * q ^ n := by
      rw [hf_id]
    rw [hP5_val, hP_val] at hf5
    rw [hf5, hmul_val, hE2_sq_val, hE2_val, hP2_val]
  rw [div_eq_iff hne2, heq_eval, mul_comm]; congr 1
  have h0 : ∀ m : ℕ, m ∉ Set.range pentagonal →
      ((PowerSeries.coeff m (fineSeries ℤ) : ℤ) : 𝕜) * q ^ m = 0 := fun m hm ↦ by
    rw [coeff_fineSeries_eq_zero ℤ hm, Int.cast_zero, zero_mul]
  rw [← ((pentagonal_injective.hasSum_iff h0).mpr hfine_norm.of_norm.hasSum).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [coeff_fineSeries_pentagonal]; push_cast; rfl

/-- **Analytic Cooper Identity** (`main.tex` Section 7.4) for $\lVert q \rVert < 1$ over any
complete normed field `𝕜`:
$\frac{(q^2; q^2)_\infty^5}{(q; q)_\infty^2} =
\sum_{n \in \mathbb{Z}} (-1)^n (3n + 1) q^{3n^2 + 2n}$. -/
theorem qPochhammerInf_sq_pow_five_div_sq_eq_tsum_cooper {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 / TauCeti.qPochhammerInf q q ^ 2 =
      ∑' n : ℤ, (-1 : 𝕜) ^ n * (3 * (n : 𝕜) + 1) * q ^ cooperExp n := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hne : TauCeti.qPochhammerInf q q ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  obtain ⟨hP, hP_val⟩ := evalZ_pentagonalSeries hq
  obtain ⟨hP2, hP2_val⟩ := evalZ_pentagonalSeries hq2
  obtain ⟨hE2, hE2_val⟩ := evalZ_expand (NeZero.ne 2) hP2
  obtain ⟨hE2_5, hE2_5_val⟩ := evalZ_pow hE2 5
  obtain ⟨hP_sq, hP_sq_val⟩ := evalZ_pow hP 2
  have hcoop_norm : Summable fun m : ℕ ↦
      ‖((PowerSeries.coeff m (cooperSeries ℤ) : ℤ) : 𝕜) * q ^ m‖ := by
    refine summable_evalZ_of_linear_bound hq 4 fun m ↦ ?_
    by_cases hm : m ∈ Set.range cooperExp
    · obtain ⟨n, rfl⟩ := hm
      rw [coeff_cooperSeries_cooperExp, Int.cast_id, Int.cast_mul, Int.coe_negOnePow]
      push_cast
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hc := natCast_cooperExp n
      have h1 : ((3 * n + 1).natAbs : ℤ) ≤ 4 * (cooperExp n : ℤ) + 4 := by
        rcases Int.natAbs_eq (3 * n + 1) with ha | ha <;>
          (rcases le_or_gt 0 n with hn0 | hn0 <;> nlinarith)
      calc ‖3 * (n : 𝕜) + 1‖
          = ‖((3 * n + 1 : ℤ) : 𝕜)‖ := by push_cast; rfl
        _ = ‖(((3 * n + 1).natAbs : ℕ) : 𝕜)‖ := by
            rcases Int.natAbs_eq (3 * n + 1) with heq | heq
            · conv_lhs => rw [heq]
              rw [Int.cast_natCast]
            · conv_lhs => rw [heq, Int.cast_neg, norm_neg, Int.cast_natCast]
        _ ≤ ((3 * n + 1).natAbs : ℝ) := norm_natCast_le_self (𝕜 := 𝕜) _
        _ ≤ 4 * (cooperExp n : ℝ) + 4 := by exact_mod_cast h1
    · rw [coeff_cooperSeries_eq_zero ℤ hm, Int.cast_zero, norm_zero]
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
  obtain ⟨_, hmul_val⟩ := evalZ_mul hP_sq hcoop_norm
  have hc_id := expand_two_pentagonalSeries_pow_five_eq_mul_cooperSeries ℤ
  have heq_eval : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 =
      TauCeti.qPochhammerInf q q ^ 2 *
        (∑' m : ℕ, ((PowerSeries.coeff m (cooperSeries ℤ) : ℤ) : 𝕜) * q ^ m) := by
    rw [← hP2_val, ← hE2_val, ← hE2_5_val, hc_id, hmul_val, hP_sq_val, hP_val]
  rw [div_eq_iff hne, heq_eval, mul_comm]; congr 1
  have h0 : ∀ m : ℕ, m ∉ Set.range cooperExp →
      ((PowerSeries.coeff m (cooperSeries ℤ) : ℤ) : 𝕜) * q ^ m = 0 := fun m hm ↦ by
    rw [coeff_cooperSeries_eq_zero ℤ hm, Int.cast_zero, zero_mul]
  rw [← ((cooperExp_injective.hasSum_iff h0).mpr hcoop_norm.of_norm.hasSum).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [coeff_cooperSeries_cooperExp, Int.cast_id, Int.cast_mul, Int.coe_negOnePow]
  push_cast
  have hsign : (-1 : 𝕜) ^ n.natAbs = (-1 : 𝕜) ^ n := by
    cases n with
    | ofNat r => simp
    | negSucc r =>
      change (-1 : 𝕜) ^ (r + 1) = (-1 : 𝕜) ^ Int.negSucc r
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hsign]

/-- **Analytic Ramanujan $5$-dissection of $\phi(q) = (q; q)_\infty$** (`main.tex` line 156) for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem qPochhammerInf_eq_five_dissection {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
          TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) /
          (TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) *
            TauCeti.qPochhammerInf (q ^ 5) (q ^ 25)) -
        q * TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) -
        q ^ 2 * (TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) *
          TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) /
          (TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) *
            TauCeti.qPochhammerInf (q ^ 10) (q ^ 25))) := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hq25 : ‖q ^ 25‖ < 1 := norm_pow_lt_one_pos hq (by decide)
    have hne5 : TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq25 (norm_pow_lt_one_pos hq (by decide))
    have hne10 : TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq25 (norm_pow_lt_one_pos hq (by decide))
    have hne15 : TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq25 (norm_pow_lt_one_pos hq (by decide))
    have hne20 : TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq25 (norm_pow_lt_one_pos hq (by decide))
    have hQ1 := QCalculus.quintupleProduct_eq_div_qPochhammerInf hq25 (pow_ne_zero 5 hq0) hne5
      (by rw [show q ^ 25 / q ^ 5 = q ^ 20 by field_simp [hq0]]; exact hne20)
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring, show q ^ 25 / q ^ 10 = q ^ 15 by field_simp [hq0],
      show q ^ 25 / q ^ 5 = q ^ 20 by field_simp [hq0],
      mul_comm (TauCeti.qPochhammerInf (q ^ 5) _) (TauCeti.qPochhammerInf (q ^ 20) _),
      mul_right_comm (TauCeti.qPochhammerInf (q ^ 25) _) (TauCeti.qPochhammerInf (q ^ 10) _)] at hQ1
    have hQ2 := QCalculus.quintupleProduct_eq_div_qPochhammerInf hq25 (pow_ne_zero 10 hq0) hne10
      (by rw [show q ^ 25 / q ^ 10 = q ^ 15 by field_simp [hq0]]; exact hne15)
    rw [show (q ^ 10) ^ 2 = q ^ 20 by ring, show q ^ 25 / q ^ 20 = q ^ 5 by field_simp [hq0],
      show q ^ 25 / q ^ 10 = q ^ 15 by field_simp [hq0],
      mul_comm (TauCeti.qPochhammerInf (q ^ 10) _) (TauCeti.qPochhammerInf (q ^ 15) _),
      mul_right_comm (TauCeti.qPochhammerInf (q ^ 25) _) (TauCeti.qPochhammerInf (q ^ 20) _)] at hQ2
    rw [← hQ1, ← hQ2, ← QCalculus.tsum_quintuple_product_add hq25 (pow_ne_zero 5 hq0),
      ← QCalculus.tsum_quintuple_product_add hq25 (pow_ne_zero 10 hq0),
      ← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq,
      ← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq25]
    have hsum : Summable fun n : ℤ ↦ (-1 : 𝕜) ^ n * q ^ (n * (3 * n - 1) / 2) := by
      have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos hq (by decide)
      refine (QCalculus.summable_norm_jacobi_triple_product hq3 hq0).of_norm.congr fun n ↦ ?_
      have hexp : 3 * (n * (n - 1) / 2) + n = n * (3 * n - 1) / 2 := by
        obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
        rw [show n * (n - 1) / 2 = m by omega,
          show n * (3 * n - 1) = 2 * (3 * m + n) by linear_combination 3 * hm,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [mul_assoc, ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat, hexp]
    rw [TauCeti.tsum_int_eq_sum_fin_tsum hsum 5, Fin.sum_univ_five]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one, Fin.val_two,
      Nat.cast_ofNat]
    have hc0 : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 5) * q ^ ((k * 5) * (3 * (k * 5) - 1) / 2)) =
        ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 5) ^ (3 * k) := by
      rw [← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun k ↦ ?_; rw [Equiv.neg_apply]
      have hexp : (-k * 5) * (3 * (-k * 5) - 1) / 2 =
          25 * (k * (3 * k - 1) / 2) + 15 * k := by
        obtain ⟨m, hm⟩ := (Int.even_mul_pred_self (3 * k)).two_dvd
        have h1 : k * (3 * k - 1) = 2 * (3 * (k * (k - 1) / 2) + k) := by
          obtain ⟨t, ht⟩ := (Int.even_mul_pred_self k).two_dvd
          rw [show k * (k - 1) / 2 = t by omega]
          linear_combination 3 * ht
        obtain ⟨a, ha⟩ : 2 ∣ k * (3 * k - 1) := ⟨3 * (k * (k - 1) / 2) + k, h1⟩
        rw [show k * (3 * k - 1) / 2 = a by omega,
          show (-k * 5) * (3 * (-k * 5) - 1) = 2 * (25 * a + 15 * k) by
            linear_combination 25 * ha, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hsign : (-1 : 𝕜) ^ (-k * 5) = (-1 : 𝕜) ^ k := by
        rw [show -k * 5 = k + 2 * (-3 * k) by omega, zpow_add₀ (by norm_num), zpow_mul, zpow_two,
          neg_mul_neg, one_mul, one_zpow, mul_one]
      rw [hsign, hexp, zpow_add₀ hq0, ← zpow_natCast q 25, ← zpow_mul, Nat.cast_ofNat,
        ← zpow_natCast q 5, ← zpow_mul, show ((5 : ℕ) : ℤ) * (3 * k) = 15 * k by omega, mul_assoc]
    have hc2 : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 5 + 2) *
          q ^ ((k * 5 + 2) * (3 * (k * 5 + 2) - 1) / 2)) =
        ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 25) ^ (k * (3 * k + 1) / 2) * (q ^ 5) ^ (3 * k + 1) := by
      refine tsum_congr fun k ↦ ?_
      have hexp : (k * 5 + 2) * (3 * (k * 5 + 2) - 1) / 2 =
          25 * (k * (3 * k + 1) / 2) + 5 * (3 * k + 1) := by
        have h1 : k * (3 * k + 1) = 2 * (3 * (k * (k + 1) / 2) - k) := by
          have he := Int.even_mul_succ_self k
          obtain ⟨t, ht⟩ := he.two_dvd
          rw [show k * (k + 1) / 2 = t by omega]
          linear_combination 3 * ht
        obtain ⟨a, ha⟩ : 2 ∣ k * (3 * k + 1) := ⟨3 * (k * (k + 1) / 2) - k, h1⟩
        rw [show k * (3 * k + 1) / 2 = a by omega,
          show (k * 5 + 2) * (3 * (k * 5 + 2) - 1) = 2 * (25 * a + 5 * (3 * k + 1)) by
            linear_combination 25 * ha, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hsign : (-1 : 𝕜) ^ (k * 5 + 2) = (-1 : 𝕜) ^ k := by
        rw [show k * 5 + 2 = k + 2 * (2 * k + 1) by omega, zpow_add₀ (by norm_num), zpow_mul,
          zpow_two, neg_mul_neg, one_mul, one_zpow, mul_one]
      rw [hsign, hexp, zpow_add₀ hq0, ← zpow_natCast q 25, ← zpow_mul, Nat.cast_ofNat,
        ← zpow_natCast q 5, ← zpow_mul, Nat.cast_ofNat, mul_assoc]
    have hc1' : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 5 + 1) *
          q ^ ((k * 5 + 1) * (3 * (k * 5 + 1) - 1) / 2)) =
        -(q * ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2)) := by
      rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left, ← tsum_neg]; refine tsum_congr fun k ↦ ?_
      rw [Equiv.neg_apply]
      have hexp : (-k * 5 + 1) * (3 * (-k * 5 + 1) - 1) / 2 =
          1 + 25 * (k * (3 * k - 1) / 2) := by
        have h1 : k * (3 * k - 1) = 2 * (3 * (k * (k - 1) / 2) + k) := by
          obtain ⟨t, ht⟩ := (Int.even_mul_pred_self k).two_dvd
          rw [show k * (k - 1) / 2 = t by omega]; linear_combination 3 * ht
        obtain ⟨a, ha⟩ : 2 ∣ k * (3 * k - 1) := ⟨3 * (k * (k - 1) / 2) + k, h1⟩
        rw [show k * (3 * k - 1) / 2 = a by omega,
          show (-k * 5 + 1) * (3 * (-k * 5 + 1) - 1) = 2 * (1 + 25 * a) by
            linear_combination 25 * ha, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hsign : (-1 : 𝕜) ^ (-k * 5 + 1) = -((-1 : 𝕜) ^ k) := by
        rw [show -k * 5 + 1 = 1 + k + 2 * (-3 * k) by omega, zpow_add₀ (by norm_num), zpow_mul,
          zpow_two, neg_mul_neg, one_mul, one_zpow, mul_one, zpow_add₀ (by norm_num), zpow_one,
          neg_one_mul]
      rw [hsign, hexp, zpow_add₀ hq0, zpow_one, ← zpow_natCast q 25, ← zpow_mul, Nat.cast_ofNat]
      ring
    have hc4 : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 5 + 4) *
          q ^ ((k * 5 + 4) * (3 * (k * 5 + 4) - 1) / 2)) =
        -(q ^ 2 * ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) *
          (q ^ 10) ^ (3 * k)) := by
      rw [← (Equiv.subLeft (-1 : ℤ)).tsum_eq, ← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun k ↦ ?_; rw [Equiv.subLeft_apply]
      have hk4 : (-1 - k) * 5 + 4 = -5 * k - 1 := by omega
      have hexp : (-5 * k - 1) * (3 * (-5 * k - 1) - 1) / 2 =
          2 + 25 * (k * (3 * k - 1) / 2) + 30 * k := by
        have h1 : k * (3 * k - 1) = 2 * (3 * (k * (k - 1) / 2) + k) := by
          obtain ⟨t, ht⟩ := (Int.even_mul_pred_self k).two_dvd
          rw [show k * (k - 1) / 2 = t by omega]; linear_combination 3 * ht
        obtain ⟨a, ha⟩ : 2 ∣ k * (3 * k - 1) := ⟨3 * (k * (k - 1) / 2) + k, h1⟩
        rw [show k * (3 * k - 1) / 2 = a by omega,
          show (-5 * k - 1) * (3 * (-5 * k - 1) - 1) = 2 * (2 + 25 * a + 30 * k) by
            linear_combination 25 * ha, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hsign : (-1 : 𝕜) ^ (-5 * k - 1) = -((-1 : 𝕜) ^ k) := by
        rw [show -5 * k - 1 = 1 + k + 2 * (-3 * k - 1) by omega, zpow_add₀ (by norm_num), zpow_mul,
          zpow_two, neg_mul_neg, one_mul, one_zpow, mul_one, zpow_add₀ (by norm_num), zpow_one,
          neg_one_mul]
      rw [hk4, hsign, hexp, zpow_add₀ hq0, zpow_add₀ hq0, zpow_two, ← zpow_natCast q 25,
        ← zpow_mul, Nat.cast_ofNat, ← zpow_natCast q 10, ← zpow_mul,
        show ((10 : ℕ) : ℤ) * (3 * k) = 30 * k by omega]
      ring
    have hc3 : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 5 + 3) *
          q ^ ((k * 5 + 3) * (3 * (k * 5 + 3) - 1) / 2)) =
        -(q ^ 2 * ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 25) ^ (k * (3 * k + 1) / 2) *
          (q ^ 10) ^ (3 * k + 1)) := by
      rw [← tsum_mul_left, ← tsum_neg]; refine tsum_congr fun k ↦ ?_
      have hexp : (k * 5 + 3) * (3 * (k * 5 + 3) - 1) / 2 =
          2 + 25 * (k * (3 * k + 1) / 2) + 10 * (3 * k + 1) := by
        have h1 : k * (3 * k + 1) = 2 * (3 * (k * (k + 1) / 2) - k) := by
          have he := Int.even_mul_succ_self k
          obtain ⟨t, ht⟩ := he.two_dvd
          rw [show k * (k + 1) / 2 = t by omega]; linear_combination 3 * ht
        obtain ⟨a, ha⟩ : 2 ∣ k * (3 * k + 1) := ⟨3 * (k * (k + 1) / 2) - k, h1⟩
        rw [show k * (3 * k + 1) / 2 = a by omega,
          show (k * 5 + 3) * (3 * (k * 5 + 3) - 1) = 2 * (2 + 25 * a + 10 * (3 * k + 1)) by
            linear_combination 25 * ha, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hsign : (-1 : 𝕜) ^ (k * 5 + 3) = -((-1 : 𝕜) ^ k) := by
        rw [show k * 5 + 3 = 1 + k + 2 * (2 * k + 1) by omega, zpow_add₀ (by norm_num), zpow_mul,
          zpow_two, neg_mul_neg, one_mul, one_zpow, mul_one, zpow_add₀ (by norm_num), zpow_one,
          neg_one_mul]
      rw [hsign, hexp, zpow_add₀ hq0, zpow_add₀ hq0, zpow_two, ← zpow_natCast q 25, ← zpow_mul,
        Nat.cast_ofNat, ← zpow_natCast q 10, ← zpow_mul, Nat.cast_ofNat]
      ring
    rw [show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
    norm_num
    rw [hc0, hc1', hc2, hc3, hc4]; ring

/-- **Analytic quintisection of $\phi(q^2)^2$** (`Lemma 1 (a)` of `arXiv:2505.19991`) for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem qPochhammerInf_sq_quintisection {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 =
      TauCeti.qPochhammerInf (q ^ 50) (q ^ 50) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 20) (q ^ 50) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 30) (q ^ 50) ^ 2 /
          (TauCeti.qPochhammerInf (q ^ 10) (q ^ 50) ^ 2 *
            TauCeti.qPochhammerInf (q ^ 40) (q ^ 50) ^ 2) +
        2 * q ^ 6 * (TauCeti.qPochhammerInf (q ^ 50) (q ^ 50) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 50) *
          TauCeti.qPochhammerInf (q ^ 40) (q ^ 50) /
          (TauCeti.qPochhammerInf (q ^ 20) (q ^ 50) *
            TauCeti.qPochhammerInf (q ^ 30) (q ^ 50))) -
        2 * q ^ 2 * (TauCeti.qPochhammerInf (q ^ 50) (q ^ 50) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 20) (q ^ 50) *
          TauCeti.qPochhammerInf (q ^ 30) (q ^ 50) /
          (TauCeti.qPochhammerInf (q ^ 10) (q ^ 50) *
            TauCeti.qPochhammerInf (q ^ 40) (q ^ 50))) +
        q ^ 8 * (TauCeti.qPochhammerInf (q ^ 50) (q ^ 50) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 50) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 40) (q ^ 50) ^ 2 /
          (TauCeti.qPochhammerInf (q ^ 20) (q ^ 50) ^ 2 *
            TauCeti.qPochhammerInf (q ^ 30) (q ^ 50) ^ 2)) -
        q ^ 4 * TauCeti.qPochhammerInf (q ^ 50) (q ^ 50) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hq50 : ‖q ^ 50‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have h5 := qPochhammerInf_eq_five_dissection hq2
  rw [show (q ^ 2) ^ 25 = q ^ 50 by ring, show (q ^ 2) ^ 15 = q ^ 30 by ring,
    show (q ^ 2) ^ 10 = q ^ 20 by ring, show (q ^ 2) ^ 20 = q ^ 40 by ring,
    show (q ^ 2) ^ 5 = q ^ 10 by ring] at h5
  have h10 : TauCeti.qPochhammerInf (q ^ 10) (q ^ 50) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq50 (norm_pow_lt_one_pos hq (by decide))
  have h20 : TauCeti.qPochhammerInf (q ^ 20) (q ^ 50) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq50 (norm_pow_lt_one_pos hq (by decide))
  have h30 : TauCeti.qPochhammerInf (q ^ 30) (q ^ 50) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq50 (norm_pow_lt_one_pos hq (by decide))
  have h40 : TauCeti.qPochhammerInf (q ^ 40) (q ^ 50) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq50 (norm_pow_lt_one_pos hq (by decide))
  rw [h5]; field_simp [h10, h20, h30, h40]; ring

/-- **Analytic quintisection of $\phi(q)^3$** (`Lemma 1 (b)` of `arXiv:2505.19991`) for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem qPochhammerInf_cube_quintisection {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q ^ 3 =
      TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) ^ 3 *
          TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) ^ 3 *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) ^ 3 /
          (TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) ^ 3 *
            TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) ^ 3) -
        3 * q ^ 5 * (TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) ^ 3 *
          TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) ^ 2 /
          (TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) ^ 2 *
            TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) ^ 2)) -
        3 * q * (TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) ^ 3 *
          TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) ^ 2 /
          (TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) ^ 2 *
            TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) ^ 2)) -
        q ^ 6 * (TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) ^ 3 *
          TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) ^ 3 *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) ^ 3 /
          (TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) ^ 3 *
            TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) ^ 3)) +
        5 * q ^ 3 * TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) ^ 3 := by
  have hq25 : ‖q ^ 25‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have h5 := qPochhammerInf_eq_five_dissection hq
  have hn5 : TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq25 (norm_pow_lt_one_pos hq (by decide))
  have hn10 : TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq25 (norm_pow_lt_one_pos hq (by decide))
  have hn15 : TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq25 (norm_pow_lt_one_pos hq (by decide))
  have hn20 : TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq25 (norm_pow_lt_one_pos hq (by decide))
  rw [h5]; field_simp [hn5, hn10, hn15, hn20]; ring

end AnalyticIdentities

end Papers.arxiv_2505_19991
