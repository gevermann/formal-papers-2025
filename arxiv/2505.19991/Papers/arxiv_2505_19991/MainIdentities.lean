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

public import Papers.arxiv_2505_19991.Defs
public import Papers.arxiv_2505_19991.EtaLevel10
public import Papers.arxiv_2505_19991.EtaLevel14

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic

/-!
# Main Identities and Congruences of Amdeberhan--Merca

Main formal dissection identities, analytic $\lVert q \rVert < 1$ identities over any complete
normed field `𝕜` (and $\mathbb{C}$), and congruences of Tewodros Amdeberhan and Mircea Merca,
*From crank to congruences* (`arXiv:2505.19991v1`), proved in Lean with standard Lean axioms:

* Ramanujan's $p(5n+4)$ identity & congruence (`dissect_five_four_partitionSeries`,
  `hasSum_partition_five_mul_add_four`, `five_dvd_card_partition_five_mul_add_four`,
  `partition_five_mul_add_four_modEq`).
* `Theorem 1` (`dissect_five_four_crankParitySeries`,
  `hasSum_crankParityDiff_five_mul_add_four_pow`).
* `Corollary 2` (a)--(c) (`five_dvd_crankParityDiff_five_mul_add_four`,
  `five_dvd_evenCrankCount_five_mul_add_four`, `five_dvd_oddCrankCount_five_mul_add_four`).
* `Theorem 3` (`qPochhammerInf_level_ten_identity`),
  `Theorem 6` (`dissect_seven_two_seqASeries`, `hasSum_seqANat_seven_mul_add_two`),
  `Corollary 7` (`seven_dvd_seqANat_seven_mul_add_two`),
  `Theorem 8` (`qPochhammerInf_level_fourteen_identity`).

## Source correspondence

`main.tex` (`arXiv:2505.19991v1`), Section 1: line 72 &
lines 122--126 ($p(5n+4)$), 130--137 (`Theorem 1`), 167--175 (`Corollary 2`),
181--186 (`Theorem 3`), 265--282 (`Theorem 6`), 288--291 (`Corollary 7`),
297--304 (`Theorem 8`).
-/

public section

namespace Papers.arxiv_2505_19991

open scoped BigOperators PowerSeries

/-! ### Private Analytic Evaluation Infrastructure -/

private noncomputable def kEval (𝕜 : Type*) [NormedField 𝕜] (f : ℤ⟦X⟧) (q : 𝕜) (n : ℕ) : 𝕜 :=
  ((PowerSeries.coeff n f : ℤ) : 𝕜) * q ^ n

private abbrev IsKEval {𝕜 : Type*} [NormedField 𝕜] (f : ℤ⟦X⟧) (q A : 𝕜) : Prop :=
  (Summable fun n : ℕ ↦ ‖kEval 𝕜 f q n‖) ∧ (∑' n : ℕ, kEval 𝕜 f q n) = A

private lemma norm_pow_lt_one_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (n : ℕ) (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma qPochhammerInf_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (m : ℕ) (hm : m ≠ 0) : TauCeti.qPochhammerInf (q ^ m) (q ^ m) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (norm_pow_lt_one_pos hq m hm) (norm_pow_lt_one_pos hq m hm)

private lemma norm_natCast_le_self {𝕜 : Type*} [NormedField 𝕜] (m : ℕ) : ‖(m : 𝕜)‖ ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)

private lemma norm_intCast_le_natAbs {𝕜 : Type*} [NormedField 𝕜] (z : ℤ) :
    ‖(z : 𝕜)‖ ≤ (z.natAbs : ℝ) := by
  cases z with
  | ofNat m => simpa using norm_natCast_le_self (𝕜 := 𝕜) m
  | negSucc m =>
    change ‖((Int.negSucc m : ℤ) : 𝕜)‖ ≤ ((m + 1 : ℕ) : ℝ)
    rw [Int.negSucc_eq, ← Nat.cast_succ, Int.cast_neg, Int.cast_natCast, norm_neg]
    exact norm_natCast_le_self (𝕜 := 𝕜) (m + 1)

private lemma kEval_mul {𝕜 : Type*} [NormedField 𝕜] (f g : ℤ⟦X⟧) (q : 𝕜) (n : ℕ) :
    kEval 𝕜 (f * g) q n =
      ∑ kl ∈ Finset.antidiagonal n, kEval 𝕜 f q kl.1 * kEval 𝕜 g q kl.2 := by
  dsimp only [kEval]; rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [Int.cast_mul, ← Finset.mem_antidiagonal.mp hkl, pow_add]; ring

private lemma kEval_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f g : ℤ⟦X⟧} {q A B : 𝕜} (hf : IsKEval f q A) (hg : IsKEval g q B) :
    IsKEval (f * g) q (A * B) :=
  ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hf.1 hg.1).congr fun _ ↦ by rw [kEval_mul],
    (tsum_congr (kEval_mul f g q)).trans <|
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.1 hg.1).symm.trans <|
        by rw [hf.2, hg.2]⟩

private lemma kEval_C_mul_X_pow {𝕜 : Type*} [NormedField 𝕜] (c s : ℕ) (q : 𝕜) :
    IsKEval ((c : ℤ⟦X⟧) * PowerSeries.X ^ s) q ((c : 𝕜) * q ^ s) := by
  have h : ∀ n : ℕ, kEval 𝕜 ((c : ℤ⟦X⟧) * PowerSeries.X ^ s) q n =
      if n = s then (c : 𝕜) * q ^ s else 0 := fun n ↦ by
    dsimp only [kEval]
    rw [show (c : ℤ⟦X⟧) = PowerSeries.C (c : ℤ) by simp, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with hn <;> simp [hn]
  refine ⟨summable_of_ne_finset_zero (s := {s}) fun n hn ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton] at hn; simp [h n, hn]
  · rw [tsum_congr h, tsum_eq_single s (fun b hb ↦ by simp [hb])]; simp

private lemma kEval_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f : ℤ⟦X⟧} {q A : 𝕜} (hf : IsKEval f q A) (k : ℕ) : IsKEval (f ^ k) q (A ^ k) := by
  induction k with
  | zero => simpa only [pow_zero, Nat.cast_one, mul_one] using kEval_C_mul_X_pow 1 0 q
  | succ k ih => rw [pow_succ, pow_succ]; exact kEval_prod ih hf

private lemma kEval_add {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f g : ℤ⟦X⟧} {q A B : 𝕜} (hf : IsKEval f q A) (hg : IsKEval g q B) :
    IsKEval (f + g) q (A + B) := by
  have hadd : ∀ n : ℕ, kEval 𝕜 (f + g) q n = kEval 𝕜 f q n + kEval 𝕜 g q n := fun n ↦ by
    dsimp only [kEval]; rw [map_add, Int.cast_add, add_mul]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hf.1.add hg.1),
    (tsum_congr hadd).trans ((hf.1.of_norm.tsum_add hg.1.of_norm).trans (by rw [hf.2, hg.2]))⟩
  rw [hadd]; exact norm_add_le _ _

private lemma kEval_sub {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f g : ℤ⟦X⟧} {q A B : 𝕜} (hf : IsKEval f q A) (hg : IsKEval g q B) :
    IsKEval (f - g) q (A - B) := by
  have hsub : ∀ n : ℕ, kEval 𝕜 (f - g) q n = kEval 𝕜 f q n - kEval 𝕜 g q n := fun n ↦ by
    dsimp only [kEval]; rw [map_sub, Int.cast_sub, sub_mul]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hf.1.add hg.1),
    (tsum_congr hsub).trans ((hf.1.of_norm.tsum_sub hg.1.of_norm).trans (by rw [hf.2, hg.2]))⟩
  rw [hsub]; exact norm_sub_le _ _

private lemma kEval_ofNat_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (c : ℕ) {f : ℤ⟦X⟧} {q A : 𝕜} (hf : IsKEval f q A) :
    IsKEval ((c : ℤ⟦X⟧) * f) q ((c : 𝕜) * A) := by
  simpa only [pow_zero, mul_one] using kEval_prod (kEval_C_mul_X_pow c 0 q) hf

private lemma kEval_X_pow_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (c s : ℕ) {f : ℤ⟦X⟧} {q A : 𝕜} (hf : IsKEval f q A) :
    IsKEval (((c : ℤ⟦X⟧) * PowerSeries.X ^ s) * f) q ((c : 𝕜) * q ^ s * A) :=
  kEval_prod (kEval_C_mul_X_pow c s q) hf

private lemma kEval_X {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) :
    IsKEval (PowerSeries.X : ℤ⟦X⟧) q q := by
  simpa using kEval_C_mul_X_pow 1 1 q

private lemma kEval_pent {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    IsKEval (PowerSeries.pentagonalSeries ℤ) q (TauCeti.qPochhammerInf q q) := by
  have hn : Summable fun n ↦ ‖kEval 𝕜 (PowerSeries.pentagonalSeries ℤ) q n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      dsimp only [kEval]; rw [norm_mul, norm_pow]
      refine mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n) ?_
      by_cases hm : n ∈ Set.range pentagonal
      · obtain ⟨k, rfl⟩ := hm
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
          Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm, Int.cast_zero, norm_zero]
        exact zero_le_one) (summable_geometric_of_lt_one (norm_nonneg q) hq)
  have h0 : ∀ n, n ∉ Set.range pentagonal →
      kEval 𝕜 (PowerSeries.pentagonalSeries ℤ) q n = 0 := fun n hm ↦ by
    dsimp only [kEval]; rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm]; simp
  refine ⟨hn, ?_⟩
  rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq,
    ← ((pentagonal_injective.hasSum_iff h0).mpr hn.of_norm.hasSum).tsum_eq]
  refine tsum_congr fun k ↦ ?_; dsimp only [Function.comp_def, kEval]
  rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  have hsign : (-1 : 𝕜) ^ k = (-1 : 𝕜) ^ k.natAbs := by
    cases k with
    | ofNat m => simp
    | negSucc m =>
      rw [show (Int.negSucc m).natAbs = m + 1 from rfl, Int.negSucc_eq, zpow_neg,
        ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hsign, ← natCast_pentagonal k, zpow_natCast]

private lemma kEval_expand_pent {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (m : ℕ) (hm : m ≠ 0) {q : 𝕜} (hq : ‖q‖ < 1) :
    IsKEval (PowerSeries.expand m hm (PowerSeries.pentagonalSeries ℤ)) q
      (TauCeti.qPochhammerInf (q ^ m) (q ^ m)) := by
  obtain ⟨hnm, htsm⟩ := kEval_pent (𝕜 := 𝕜) (norm_pow_lt_one_pos hq m hm)
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) := mul_right_injective₀ hm
  have hsupp_n : ∀ n ∉ Set.range (fun k : ℕ ↦ m * k),
      ‖kEval 𝕜 (PowerSeries.expand m hm (PowerSeries.pentagonalSeries ℤ)) q n‖ = 0 :=
    fun n hn ↦ by
      dsimp only [kEval]
      rw [PowerSeries.coeff_expand_of_not_dvd m hm _ (fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩)]; simp
  have hn : Summable fun n ↦
      ‖kEval 𝕜 (PowerSeries.expand m hm (PowerSeries.pentagonalSeries ℤ)) q n‖ :=
    (hinj.summable_iff hsupp_n).mp <| hnm.congr fun k ↦ by
      dsimp only [Function.comp_apply, kEval]; rw [PowerSeries.coeff_expand_mul, pow_mul]
  refine ⟨hn, ?_⟩
  rw [← htsm, ← ((hinj.hasSum_iff fun n hn' ↦
    norm_eq_zero.mp (hsupp_n n hn')).mpr hn.of_norm.hasSum).tsum_eq]
  exact tsum_congr fun k ↦ by
    dsimp only [Function.comp_apply, kEval]; rw [PowerSeries.coeff_expand_mul, pow_mul]

private lemma kEval_expand {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {m : ℕ} (hm : m ≠ 0) {q : 𝕜} (hq : ‖q‖ < 1) :
    IsKEval (qPochInf ℤ m hm) q (TauCeti.qPochhammerInf (q ^ m) (q ^ m)) := by
  rw [qPochInf_def]; exact kEval_expand_pent m hm hq

private lemma summable_dissect_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    {m : ℕ} (hm : 0 < m) (r : ℕ) {f : ℕ → ℤ}
    (hf : ∀ t : ℝ, 0 ≤ t → t < 1 → Summable fun k : ℕ ↦ ‖(f k : 𝕜)‖ * t ^ k)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(f (m * n + r) : 𝕜) * q ^ n‖ := by
  by_cases hq0 : q = 0
  · subst hq0; refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn; simp [hn]
  · set t : ℝ := ‖q‖ ^ ((1 : ℝ) / m)
    have htpos : 0 < t := Real.rpow_pos_of_pos (norm_pos_iff.mpr hq0) _
    have htm : t ^ m = ‖q‖ := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg q)]; simp [hm.ne']
    have hinj : Function.Injective (fun n : ℕ ↦ m * n + r) := fun a b h ↦
      Nat.mul_left_cancel hm (Nat.add_right_cancel h)
    have hs := ((hf t htpos.le (Real.rpow_lt_one (norm_nonneg q) hq (by positivity))).comp_injective
      hinj).mul_left (t ^ r)⁻¹
    refine hs.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; rw [norm_mul, norm_pow, pow_add, pow_mul, htm]
    calc (t ^ r)⁻¹ * (‖(f (m * n + r) : 𝕜)‖ * (‖q‖ ^ n * t ^ r))
        = ((t ^ r)⁻¹ * t ^ r) * (‖(f (m * n + r) : 𝕜)‖ * ‖q‖ ^ n) := by ring
      _ = ‖(f (m * n + r) : 𝕜)‖ * ‖q‖ ^ n := by
        rw [inv_mul_cancel₀ (pow_ne_zero r htpos.ne'), one_mul]

private lemma summable_card_part_real {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable fun k : ℕ ↦ (Fintype.card k.Partition : ℝ) * t ^ k := by
  simpa only [Combinatorics.weightedPartitionCount_const_one] using
    Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one (by rwa [abs_of_nonneg ht0])

private lemma summable_dissect_partition {𝕜 : Type*} [NormedField 𝕜]
    (m : ℕ) (hm : 0 < m) (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(Fintype.card (m * n + r).Partition : 𝕜) * q ^ n‖ := by
  simpa only [Int.cast_natCast] using
    summable_dissect_of_norm_lt_one (𝕜 := 𝕜) hm r
      (f := fun k ↦ (Fintype.card k.Partition : ℤ))
      (fun t ht0 ht1 ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ by
          rw [Int.cast_natCast]
          exact mul_le_mul_of_nonneg_right (norm_natCast_le_self (𝕜 := 𝕜) _) (pow_nonneg ht0 k))
        (summable_card_part_real ht0 ht1)) hq

private lemma summable_dissect_crankParityDiff {𝕜 : Type*} [NormedField 𝕜]
    (m : ℕ) (hm : 0 < m) (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(crankParityDiff (m * n + r) : 𝕜) * q ^ n‖ :=
  summable_dissect_of_norm_lt_one (𝕜 := 𝕜) hm r (f := crankParityDiff)
    (fun t ht0 ht1 ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by
        have habs : (crankParityDiff k).natAbs ≤ Fintype.card k.Partition := by
          rw [crankParityDiff_def, ← evenCrankCount_add_oddCrankCount k]; omega
        exact mul_le_mul_of_nonneg_right
          ((norm_intCast_le_natAbs _).trans (by exact_mod_cast habs)) (pow_nonneg ht0 k))
      (summable_card_part_real ht0 ht1)) hq

private lemma summable_dissect_seqANat {𝕜 : Type*} [NormedField 𝕜]
    (m : ℕ) (hm : 0 < m) (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(seqANat (m * n + r) : 𝕜) * q ^ n‖ := by
  simpa only [Int.cast_natCast] using
    summable_dissect_of_norm_lt_one (𝕜 := 𝕜) hm r (f := fun k ↦ (seqANat k : ℤ))
      (fun t ht0 ht1 ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ by
          rw [Int.cast_natCast]
          exact mul_le_mul_of_nonneg_right (norm_natCast_le_self (𝕜 := 𝕜) _) (pow_nonneg ht0 k))
        (summable_seqANat (𝕜 := ℝ) (q := t) (by rwa [Real.norm_eq_abs, abs_of_nonneg ht0]))) hq

private lemma isKEval_dissect {𝕜 : Type*} [NormedField 𝕜] {m r : ℕ} (F : ℤ⟦X⟧) (f : ℕ → ℤ)
    {q : 𝕜} (hcoeff : ∀ n : ℕ, PowerSeries.coeff n F = f n)
    (hs : Summable fun n : ℕ ↦ ‖(f (m * n + r) : 𝕜) * q ^ n‖) :
    IsKEval (PowerSeries.dissect m r F) q (∑' n : ℕ, (f (m * n + r) : 𝕜) * q ^ n) := by
  have hc : ∀ n : ℕ, kEval 𝕜 (PowerSeries.dissect m r F) q n =
      (f (m * n + r) : 𝕜) * q ^ n := fun n ↦ by
    dsimp only [kEval]; rw [PowerSeries.coeff_dissect, hcoeff]
  exact ⟨hs.congr fun n ↦ by rw [hc n], tsum_congr hc⟩

private lemma field_level_ten {𝕜 : Type*} [Field 𝕜] {q f₁ f₂ f₅ f₁₀ : 𝕜}
    (hn1 : f₁ ≠ 0) (hn2 : f₂ ≠ 0) (hn5 : f₅ ≠ 0)
    (h : f₂ ^ 4 * f₅ ^ 2 * f₁₀ - q * f₁ ^ 2 * f₁₀ ^ 5 = f₁ * f₂ * f₅ ^ 5) :
    f₂ ^ 3 * f₁₀ / (f₁ * f₅ ^ 3) - q * (f₁ * f₁₀ ^ 5 / (f₂ * f₅ ^ 5)) = 1 := by
  field_simp; linear_combination h

private lemma field_thm6 {𝕜 : Type*} [Field 𝕜] {q f₁ f₂ f₇ f₁₄ S : 𝕜}
    (hn1 : f₁ ≠ 0) (hn7 : f₇ ≠ 0) (hn14 : f₁₄ ≠ 0)
    (h : S * (f₁ ^ 26 * f₇ ^ 7 * f₁₄ ^ 10) =
      7 * (1024 * q ^ 8 * f₁ ^ 6 * f₂ ^ 8 * f₁₄ ^ 28 +
        1344 * q ^ 6 * f₁ ^ 5 * f₂ ^ 9 * f₇ ^ 7 * f₁₄ ^ 21 -
        1024 * q ^ 5 * f₁ ^ 2 * f₂ ^ 16 * f₇ ^ 4 * f₁₄ ^ 20 +
        72 * q ^ 4 * f₁ ^ 4 * f₂ ^ 10 * f₇ ^ 14 * f₁₄ ^ 14 -
        320 * q ^ 3 * f₁ * f₂ ^ 17 * f₇ ^ 11 * f₁₄ ^ 13 -
        40 * q ^ 2 * f₁ ^ 3 * f₂ ^ 11 * f₇ ^ 21 * f₁₄ ^ 7 +
        56 * q * f₂ ^ 18 * f₇ ^ 18 * f₁₄ ^ 6 + f₁ ^ 2 * f₂ ^ 12 * f₇ ^ 28)) :
    S = 7 * (1024 * f₂ ^ 8 * f₁₄ ^ 18 / (f₁ ^ 20 * f₇ ^ 7) * q ^ 8 +
      1344 * f₂ ^ 9 * f₁₄ ^ 11 / f₁ ^ 21 * q ^ 6 -
      1024 * f₂ ^ 16 * f₁₄ ^ 10 / (f₁ ^ 24 * f₇ ^ 3) * q ^ 5 +
      72 * f₂ ^ 10 * f₇ ^ 7 * f₁₄ ^ 4 / f₁ ^ 22 * q ^ 4 -
      320 * f₂ ^ 17 * f₇ ^ 4 * f₁₄ ^ 3 / f₁ ^ 25 * q ^ 3 -
      40 * f₂ ^ 11 * f₇ ^ 14 / (f₁ ^ 23 * f₁₄ ^ 3) * q ^ 2 +
      56 * f₂ ^ 18 * f₇ ^ 11 / (f₁ ^ 26 * f₁₄ ^ 4) * q +
      f₂ ^ 12 * f₇ ^ 21 / (f₁ ^ 24 * f₁₄ ^ 10)) := by
  have hden : f₁ ^ 26 * f₇ ^ 7 * f₁₄ ^ 10 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 26 hn1) (pow_ne_zero 7 hn7)) (pow_ne_zero 10 hn14)
  rw [eq_div_of_mul_eq hden h]; field_simp

private lemma field_level_fourteen {𝕜 : Type*} [Field 𝕜] {q f₁ f₂ f₇ f₁₄ : 𝕜}
    (hn1 : f₁ ≠ 0) (hn2 : f₂ ≠ 0) (hn7 : f₇ ≠ 0) (hn14 : f₁₄ ≠ 0)
    (h : f₂ ^ 8 * f₇ ^ 4 - 7 * q * f₁ ^ 3 * f₂ * f₇ ^ 7 * f₁₄ + 7 * q ^ 3 * f₁ ^ 4 * f₁₄ ^ 8 =
      f₁ ^ 7 * f₂ * f₇ ^ 3 * f₁₄) :
    f₂ ^ 7 * f₇ / (f₁ ^ 7 * f₁₄) - 7 * q * (f₇ ^ 4 / f₁ ^ 4) +
      7 * q ^ 3 * (f₁₄ ^ 7 / (f₁ ^ 3 * f₂ * f₇ ^ 3)) = 1 := by
  field_simp; linear_combination h

/-! ### Ramanujan's $p(5n+4)$ Identity and Congruence -/

/-- Formal $5$-dissection identity for the partition generating series (`main.tex` line 125)
in `R⟦X⟧`: $\mathrm{dissect}_5(4, P) \cdot (X; X)_\infty^6 = 5 (X^5; X^5)_\infty^5$. -/
theorem dissect_five_four_partitionSeries (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 4 (Nat.Partition.partitionSeries R) * qPochInf R 1 ^ 6 =
      5 * qPochInf R 5 ^ 5 := by
  have hpart : Nat.Partition.partitionSeries R =
      PowerSeries.invOfUnit (PowerSeries.pentagonalSeries R) 1 := by
    refine (PowerSeries.isUnit_pentagonalSeries R).mul_left_cancel ?_
    rw [Nat.Partition.pentagonalSeries_mul_partitionSeries,
      PowerSeries.mul_invOfUnit _ 1 (PowerSeries.constantCoeff_pentagonalSeries R)]
  rw [hpart, qPochInf_one, qPochInf_def R 5]
  exact dissect_five_four_partition R

/-- Analytic Ramanujan $p(5n+4)$ identity ($\lVert q \rVert < 1$) over complete normed field `𝕜`:
$\sum_{n=0}^\infty p(5n+4) q^n = 5 (q^5; q^5)_\infty^5 / (q; q)_\infty^6$. -/
theorem hasSum_partition_five_mul_add_four_normedField
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Fintype.card (5 * n + 4).Partition : 𝕜) * q ^ n)
      (5 * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 5 / TauCeti.qPochhammerInf q q ^ 6) := by
  have hs := summable_dissect_partition (𝕜 := 𝕜) 5 (by decide) 4 hq
  have hL : IsKEval (PowerSeries.dissect 5 4 (Nat.Partition.partitionSeries ℤ)) q
      (∑' n : ℕ, (Fintype.card (5 * n + 4).Partition : 𝕜) * q ^ n) := by
    simpa only [Int.cast_natCast] using isKEval_dissect (Nat.Partition.partitionSeries ℤ)
      (fun k ↦ (Fintype.card k.Partition : ℤ)) (Nat.Partition.coeff_partitionSeries ℤ)
      (by simpa only [Int.cast_natCast] using hs)
  have hf1 : IsKEval (qPochInf ℤ 1) q (TauCeti.qPochhammerInf q q) := by
    simpa only [pow_one] using kEval_expand (𝕜 := 𝕜) one_ne_zero hq
  have hLHS := kEval_prod hL (kEval_pow hf1 6)
  have hRHS := kEval_ofNat_mul 5 (kEval_pow (kEval_expand (𝕜 := 𝕜) (by decide : 5 ≠ 0) hq) 5)
  rw [Nat.cast_ofNat] at hRHS; rw [dissect_five_four_partitionSeries ℤ] at hLHS
  have hne : TauCeti.qPochhammerInf q q ^ 6 ≠ 0 :=
    pow_ne_zero 6 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  exact (eq_div_of_mul_eq hne (hLHS.2.symm.trans hRHS.2)) ▸ hs.of_norm.hasSum

/-- Analytic Ramanujan $p(5n+4)$ generating-function identity (`tsum` form over `𝕜`). -/
theorem tsum_partition_five_mul_add_four_normedField
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (5 * n + 4).Partition : 𝕜) * q ^ n) =
      5 * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 5 / TauCeti.qPochhammerInf q q ^ 6 :=
  (hasSum_partition_five_mul_add_four_normedField hq).tsum_eq

/-- Complex analytic Ramanujan $p(5n+4)$ identity (`HasSum` form). -/
theorem hasSum_partition_five_mul_add_four {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Fintype.card (5 * n + 4).Partition : ℂ) * q ^ n)
      (5 * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 5 / TauCeti.qPochhammerInf q q ^ 6) :=
  hasSum_partition_five_mul_add_four_normedField hq

/-- Complex analytic Ramanujan $p(5n+4)$ identity (`tsum` form). -/
theorem tsum_partition_five_mul_add_four {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (5 * n + 4).Partition : ℂ) * q ^ n) =
      5 * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 5 / TauCeti.qPochhammerInf q q ^ 6 :=
  (hasSum_partition_five_mul_add_four hq).tsum_eq

/-- Ramanujan's congruence $5 \mid p(5n+4)$ (`main.tex` line 72). -/
theorem five_dvd_card_partition_five_mul_add_four (n : ℕ) :
    5 ∣ Fintype.card (5 * n + 4).Partition := by
  have hz := dissect_five_four_partitionSeries (ZMod 5)
  rw [show (5 : (ZMod 5)⟦X⟧) = 0 by
    simpa only [map_ofNat, map_zero] using congrArg PowerSeries.C (by decide : (5 : ZMod 5) = 0),
    zero_mul] at hz
  have hd : PowerSeries.dissect 5 4 (Nat.Partition.partitionSeries (ZMod 5)) = 0 :=
    ((isUnit_qPochInf (ZMod 5) 1).pow 6).mul_right_cancel (by simpa only [zero_mul] using hz)
  have hc := congrArg (PowerSeries.coeff n) hd
  rw [PowerSeries.coeff_dissect, Nat.Partition.coeff_partitionSeries, map_zero] at hc
  exact (ZMod.natCast_eq_zero_iff (Fintype.card (5 * n + 4).Partition) 5).mp hc

/-- Ramanujan's congruence $p(5n+4) \equiv 0 \pmod 5$ (`main.tex` line 72). -/
theorem partition_five_mul_add_four_modEq (n : ℕ) :
    Fintype.card (5 * n + 4).Partition ≡ 0 [MOD 5] :=
  Nat.modEq_zero_iff_dvd.mpr (five_dvd_card_partition_five_mul_add_four n)

/-! ### Theorem 1: 5-Dissection of the Crank Parity Generating Function -/

/-- Formal $5$-dissection identity for `crankParitySeries R` (`Theorem 1` of `arXiv:2505.19991` /
`main.tex` line 135) in `R⟦X⟧`. -/
theorem dissect_five_four_crankParitySeries (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 4 (crankParitySeries R) * qPochInf R 2 ^ 4 =
      5 * (qPochInf R 1 ^ 2 * qPochInf R 5 * qPochInf R 10 ^ 2) := by
  have hx : PowerSeries.dissect 5 4 (2 * (PowerSeries.X : R⟦X⟧)) = 0 := by
    ext n
    rw [PowerSeries.coeff_dissect, map_zero,
      show (2 : R⟦X⟧) * PowerSeries.X = PowerSeries.C 2 * PowerSeries.X ^ 1 by
        rw [map_ofNat, pow_one],
      PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  rw [crankParitySeries_eq, PowerSeries.dissect_add, hx, zero_add,
    qPochInf_one, qPochInf_def R 2, qPochInf_def R 5, qPochInf_def R 10]
  exact dissect_five_four_crank_core R

/-- Analytic $q^n$ form of `Theorem 1` over `𝕜` for $\lVert q \rVert < 1$. -/
theorem hasSum_crankParityDiff_five_mul_add_four_normedField
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (crankParityDiff (5 * n + 4) : 𝕜) * q ^ n)
      (5 * (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 4)) := by
  have hs := summable_dissect_crankParityDiff (𝕜 := 𝕜) 5 (by decide) 4 hq
  have hL := isKEval_dissect (crankParitySeries ℤ) crankParityDiff (coeff_crankParitySeries ℤ) hs
  have hf1 : IsKEval (qPochInf ℤ 1) q (TauCeti.qPochhammerInf q q) := by
    simpa only [pow_one] using kEval_expand (𝕜 := 𝕜) one_ne_zero hq
  have hf2 := kEval_expand (𝕜 := 𝕜) (by decide : 2 ≠ 0) hq
  have hf5 := kEval_expand (𝕜 := 𝕜) (by decide : 5 ≠ 0) hq
  have hf10 := kEval_expand (𝕜 := 𝕜) (by decide : 10 ≠ 0) hq
  have hLHS := kEval_prod hL (kEval_pow hf2 4)
  have hRHS := kEval_ofNat_mul 5 (kEval_prod (kEval_prod (kEval_pow hf1 2) hf5) (kEval_pow hf10 2))
  rw [Nat.cast_ofNat] at hRHS; rw [dissect_five_four_crankParitySeries ℤ] at hLHS
  have hne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (qPochhammerInf_pow_ne_zero hq 2 (by decide))
  have hdiv := eq_div_of_mul_eq hne (hLHS.2.symm.trans hRHS.2)
  rw [mul_div_assoc] at hdiv; exact hdiv ▸ hs.of_norm.hasSum

/-- Analytic $q^n$ `tsum` form of `Theorem 1` over any complete normed field `𝕜`. -/
theorem tsum_crankParityDiff_five_mul_add_four_normedField
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (crankParityDiff (5 * n + 4) : 𝕜) * q ^ n) =
      5 * (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 4) :=
  (hasSum_crankParityDiff_five_mul_add_four_normedField hq).tsum_eq

/-- **Theorem 1** (`arXiv:2505.19991` / `main.tex` lines 133--135) over any complete normed field
`𝕜`: for $\lVert q \rVert < 1$, $\sum_{n=0}^\infty C(5n+4) q^{5n+4} =
5 q^4 (q^5;q^5)_\infty^2 (q^{25};q^{25})_\infty (q^{50};q^{50})_\infty^2 /
(q^{10};q^{10})_\infty^4$. -/
theorem hasSum_crankParityDiff_five_mul_add_four_pow_normedField
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (crankParityDiff (5 * n + 4) : 𝕜) * q ^ (5 * n + 4))
      (5 * q ^ 4 * (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
        TauCeti.qPochhammerInf (q ^ 50) (q ^ 50) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) ^ 4)) := by
  have h5 := (hasSum_crankParityDiff_five_mul_add_four_normedField
    (norm_pow_lt_one_pos hq 5 (by decide))).mul_left (q ^ 4)
  simp only [← pow_mul, show 5 * 2 = 10 by decide, show 5 * 5 = 25 by decide,
    show 5 * 10 = 50 by decide] at h5
  convert h5.congr_fun (fun n ↦ ?_) using 1
  · ring
  · rw [mul_left_comm (q ^ 4), ← pow_add, add_comm 4 (5 * n)]

/-- **Theorem 1** (`tsum` form over any complete normed field `𝕜`). -/
theorem tsum_crankParityDiff_five_mul_add_four_pow_normedField
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (crankParityDiff (5 * n + 4) : 𝕜) * q ^ (5 * n + 4)) =
      5 * q ^ 4 * (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
        TauCeti.qPochhammerInf (q ^ 50) (q ^ 50) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) ^ 4) :=
  (hasSum_crankParityDiff_five_mul_add_four_pow_normedField hq).tsum_eq

/-- Complex analytic **Theorem 1** (`HasSum` form). -/
theorem hasSum_crankParityDiff_five_mul_add_four_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (crankParityDiff (5 * n + 4) : ℂ) * q ^ (5 * n + 4))
      (5 * q ^ 4 * (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
        TauCeti.qPochhammerInf (q ^ 50) (q ^ 50) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) ^ 4)) :=
  hasSum_crankParityDiff_five_mul_add_four_pow_normedField hq

/-- Complex analytic **Theorem 1** (`tsum` form). -/
theorem tsum_crankParityDiff_five_mul_add_four_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (crankParityDiff (5 * n + 4) : ℂ) * q ^ (5 * n + 4)) =
      5 * q ^ 4 * (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
        TauCeti.qPochhammerInf (q ^ 50) (q ^ 50) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) ^ 4) :=
  (hasSum_crankParityDiff_five_mul_add_four_pow hq).tsum_eq

/-! ### Corollary 2 (a)--(c): Congruences Modulo 5 -/

/-- **Corollary 2 (a)** (`main.tex` line 171): $(5 : \mathbb{Z}) \mid C(5n+4)$. -/
theorem five_dvd_crankParityDiff_five_mul_add_four (n : ℕ) :
    (5 : ℤ) ∣ crankParityDiff (5 * n + 4) := by
  have hz := dissect_five_four_crankParitySeries (ZMod 5)
  rw [show (5 : (ZMod 5)⟦X⟧) = 0 by
    simpa only [map_ofNat, map_zero] using congrArg PowerSeries.C (by decide : (5 : ZMod 5) = 0),
    zero_mul] at hz
  have hd : PowerSeries.dissect 5 4 (crankParitySeries (ZMod 5)) = 0 :=
    ((isUnit_qPochInf (ZMod 5) 2).pow 4).mul_right_cancel (by simpa only [zero_mul] using hz)
  have hc := congrArg (PowerSeries.coeff n) hd
  rw [PowerSeries.coeff_dissect, coeff_crankParitySeries, map_zero] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (crankParityDiff (5 * n + 4)) 5).mp hc

/-- **Corollary 2 (a)** (`main.tex` line 171): $C(5n+4) \equiv 0 \pmod 5$. -/
theorem crankParityDiff_five_mul_add_four_modEq (n : ℕ) :
    crankParityDiff (5 * n + 4) ≡ 0 [ZMOD 5] :=
  Int.modEq_zero_iff_dvd.mpr (five_dvd_crankParityDiff_five_mul_add_four n)

/-- **Corollary 2 (b)** (`main.tex` line 172): $5 \mid c_e(5n+4)$. -/
theorem five_dvd_evenCrankCount_five_mul_add_four (n : ℕ) :
    5 ∣ evenCrankCount (5 * n + 4) := by
  have hdvd2 : (5 : ℤ) ∣ 2 * (evenCrankCount (5 * n + 4) : ℤ) := by
    rw [two_mul_evenCrankCount]
    exact dvd_add (Int.natCast_dvd_natCast.mpr (five_dvd_card_partition_five_mul_add_four n))
      (five_dvd_crankParityDiff_five_mul_add_four n)
  exact (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left
    (Int.ofNat_dvd.mp (by exact_mod_cast hdvd2))

/-- **Corollary 2 (b)** (`main.tex` line 172): $c_e(5n+4) \equiv 0 \pmod 5$. -/
theorem evenCrankCount_five_mul_add_four_modEq (n : ℕ) :
    evenCrankCount (5 * n + 4) ≡ 0 [MOD 5] :=
  Nat.modEq_zero_iff_dvd.mpr (five_dvd_evenCrankCount_five_mul_add_four n)

/-- **Corollary 2 (c)** (`main.tex` line 173): $5 \mid c_o(5n+4)$. -/
theorem five_dvd_oddCrankCount_five_mul_add_four (n : ℕ) :
    5 ∣ oddCrankCount (5 * n + 4) := by
  have hdvd2 : (5 : ℤ) ∣ 2 * (oddCrankCount (5 * n + 4) : ℤ) := by
    rw [two_mul_oddCrankCount]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr (five_dvd_card_partition_five_mul_add_four n))
      (five_dvd_crankParityDiff_five_mul_add_four n)
  exact (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left
    (Int.ofNat_dvd.mp (by exact_mod_cast hdvd2))

/-- **Corollary 2 (c)** (`main.tex` line 173): $c_o(5n+4) \equiv 0 \pmod 5$. -/
theorem oddCrankCount_five_mul_add_four_modEq (n : ℕ) :
    oddCrankCount (5 * n + 4) ≡ 0 [MOD 5] :=
  Nat.modEq_zero_iff_dvd.mpr (five_dvd_oddCrankCount_five_mul_add_four n)

/-! ### Theorem 3: Analytic Level-10 Eta-Quotient Identity -/

/-- **Theorem 3** (`arXiv:2505.19991` / `main.tex` lines 181--186) over any complete normed field
`𝕜`: for $\lVert q \rVert < 1$,
$\frac{(q^2;q^2)_\infty^3 (q^{10};q^{10})_\infty}{(q;q)_\infty (q^5;q^5)_\infty^3} -
q \frac{(q;q)_\infty (q^{10};q^{10})_\infty^5}{(q^2;q^2)_\infty (q^5;q^5)_\infty^5} = 1$. -/
theorem qPochhammerInf_level_ten_identity_normedField
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 * TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 3) -
      q * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) ^ 5 /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 5)) = 1 := by
  have hf1 := kEval_pent (𝕜 := 𝕜) hq
  have hf2 := kEval_expand_pent (𝕜 := 𝕜) 2 (by decide) hq
  have hf5 := kEval_expand_pent (𝕜 := 𝕜) 5 (by decide) hq
  have hf10 := kEval_expand_pent (𝕜 := 𝕜) 10 (by decide) hq
  have hLHS := kEval_sub
    (kEval_prod (kEval_prod (kEval_pow hf2 4) (kEval_pow hf5 2)) hf10)
    (kEval_prod (kEval_prod (kEval_X q) (kEval_pow hf1 2)) (kEval_pow hf10 5))
  have hRHS := kEval_prod (kEval_prod hf1 hf2) (kEval_pow hf5 5)
  rw [eta_identity_level_ten ℤ] at hLHS
  exact field_level_ten (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (qPochhammerInf_pow_ne_zero hq 2 (by decide)) (qPochhammerInf_pow_ne_zero hq 5 (by decide))
    (hLHS.2.symm.trans hRHS.2)

/-- Complex analytic **Theorem 3** (`arXiv:2505.19991` / `main.tex` lines 181--186). -/
theorem qPochhammerInf_level_ten_identity {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 * TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 3) -
      q * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) ^ 5 /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 5)) = 1 :=
  qPochhammerInf_level_ten_identity_normedField hq

/-! ### Theorem 6 & Corollary 7: 7-Dissection and Congruence Modulo 7 for $a(7n+2)$ -/

/-- Formal $7$-dissection identity for `seqASeries R` (`Theorem 6` of `arXiv:2505.19991` /
`main.tex` lines 267--277) in `R⟦X⟧`. -/
theorem dissect_seven_two_seqASeries (R : Type*) [CommRing R] :
    PowerSeries.dissect 7 2 (seqASeries R) *
        (qPochInf R 1 ^ 26 * qPochInf R 7 ^ 7 * qPochInf R 14 ^ 10) =
      7 *
        (1024 * PowerSeries.X ^ 8 * qPochInf R 1 ^ 6 * qPochInf R 2 ^ 8 * qPochInf R 14 ^ 28 +
          1344 * PowerSeries.X ^ 6 * qPochInf R 1 ^ 5 * qPochInf R 2 ^ 9 * qPochInf R 7 ^ 7 *
            qPochInf R 14 ^ 21 -
          1024 * PowerSeries.X ^ 5 * qPochInf R 1 ^ 2 * qPochInf R 2 ^ 16 * qPochInf R 7 ^ 4 *
            qPochInf R 14 ^ 20 +
          72 * PowerSeries.X ^ 4 * qPochInf R 1 ^ 4 * qPochInf R 2 ^ 10 * qPochInf R 7 ^ 14 *
            qPochInf R 14 ^ 14 -
          320 * PowerSeries.X ^ 3 * qPochInf R 1 * qPochInf R 2 ^ 17 * qPochInf R 7 ^ 11 *
            qPochInf R 14 ^ 13 -
          40 * PowerSeries.X ^ 2 * qPochInf R 1 ^ 3 * qPochInf R 2 ^ 11 * qPochInf R 7 ^ 21 *
            qPochInf R 14 ^ 7 +
          56 * PowerSeries.X * qPochInf R 2 ^ 18 * qPochInf R 7 ^ 18 * qPochInf R 14 ^ 6 +
          qPochInf R 1 ^ 2 * qPochInf R 2 ^ 12 * qPochInf R 7 ^ 28) := by
  rw [seqASeries_eq, mul_comm (qPochInf R 2 ^ 2), qPochInf_one, qPochInf_def R 2,
    qPochInf_def R 7, qPochInf_def R 14]
  exact dissect_seven_two_seqA R

/-- **Theorem 6** (`arXiv:2505.19991` / `main.tex` lines 265--282) over any complete normed field
`𝕜`: generating-function identity for $\sum_{n=0}^\infty a(7n+2) q^n$ on $\lVert q \rVert < 1$. -/
theorem hasSum_seqANat_seven_mul_add_two_normedField
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (seqANat (7 * n + 2) : 𝕜) * q ^ n)
      (7 * (1024 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 8 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 18 /
          (TauCeti.qPochhammerInf q q ^ 20 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 7) * q ^ 8 +
        1344 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 9 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 11 / TauCeti.qPochhammerInf q q ^ 21 * q ^ 6 -
        1024 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 16 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 10 /
          (TauCeti.qPochhammerInf q q ^ 24 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 3) * q ^ 5 +
        72 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 10 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 7 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 4 / TauCeti.qPochhammerInf q q ^ 22 * q ^ 4 -
        320 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 17 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 4 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 3 / TauCeti.qPochhammerInf q q ^ 25 * q ^ 3 -
        40 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 11 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 14 /
          (TauCeti.qPochhammerInf q q ^ 23 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 3) * q ^ 2 +
        56 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 18 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 11 /
          (TauCeti.qPochhammerInf q q ^ 26 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 4) * q +
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 12 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 21 /
          (TauCeti.qPochhammerInf q q ^ 24 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 10))) := by
  have hs := summable_dissect_seqANat (𝕜 := 𝕜) 7 (by decide) 2 hq
  have hL : IsKEval (PowerSeries.dissect 7 2 (seqASeries ℤ)) q
      (∑' n : ℕ, (seqANat (7 * n + 2) : 𝕜) * q ^ n) := by
    simpa only [Int.cast_natCast] using isKEval_dissect (seqASeries ℤ)
      (fun k ↦ (seqANat k : ℤ)) (coeff_seqASeries ℤ) (by simpa only [Int.cast_natCast] using hs)
  have hf1 : IsKEval (qPochInf ℤ 1) q (TauCeti.qPochhammerInf q q) := by
    simpa only [pow_one] using kEval_expand (𝕜 := 𝕜) one_ne_zero hq
  have hf2 := kEval_expand (𝕜 := 𝕜) (by decide : 2 ≠ 0) hq
  have hf7 := kEval_expand (𝕜 := 𝕜) (by decide : 7 ≠ 0) hq
  have hf14 := kEval_expand (𝕜 := 𝕜) (by decide : 14 ≠ 0) hq
  have ht1 := kEval_prod (kEval_prod (kEval_X_pow_mul 1024 8 (kEval_pow hf1 6))
    (kEval_pow hf2 8)) (kEval_pow hf14 28)
  have ht2 := kEval_prod (kEval_prod (kEval_prod (kEval_X_pow_mul 1344 6 (kEval_pow hf1 5))
    (kEval_pow hf2 9)) (kEval_pow hf7 7)) (kEval_pow hf14 21)
  have ht3 := kEval_prod (kEval_prod (kEval_prod (kEval_X_pow_mul 1024 5 (kEval_pow hf1 2))
    (kEval_pow hf2 16)) (kEval_pow hf7 4)) (kEval_pow hf14 20)
  have ht4 := kEval_prod (kEval_prod (kEval_prod (kEval_X_pow_mul 72 4 (kEval_pow hf1 4))
    (kEval_pow hf2 10)) (kEval_pow hf7 14)) (kEval_pow hf14 14)
  have ht5 := kEval_prod (kEval_prod (kEval_prod (kEval_X_pow_mul 320 3 hf1)
    (kEval_pow hf2 17)) (kEval_pow hf7 11)) (kEval_pow hf14 13)
  have ht6 := kEval_prod (kEval_prod (kEval_prod (kEval_X_pow_mul 40 2 (kEval_pow hf1 3))
    (kEval_pow hf2 11)) (kEval_pow hf7 21)) (kEval_pow hf14 7)
  have ht7 := kEval_prod (kEval_prod (kEval_X_pow_mul 56 1 (kEval_pow hf2 18))
    (kEval_pow hf7 18)) (kEval_pow hf14 6)
  have ht8 := kEval_prod (kEval_prod (kEval_pow hf1 2) (kEval_pow hf2 12)) (kEval_pow hf7 28)
  have hRHS := kEval_ofNat_mul 7 (kEval_add (kEval_add (kEval_sub (kEval_sub (kEval_add
    (kEval_sub (kEval_add ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8)
  have hLHS := kEval_prod hL
    (kEval_prod (kEval_prod (kEval_pow hf1 26) (kEval_pow hf7 7)) (kEval_pow hf14 10))
  simp only [Nat.cast_ofNat, pow_one] at hRHS
  rw [dissect_seven_two_seqASeries ℤ] at hLHS
  have hval := field_thm6 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (qPochhammerInf_pow_ne_zero hq 7 (by decide))
    (qPochhammerInf_pow_ne_zero hq 14 (by decide)) (hLHS.2.symm.trans hRHS.2)
  exact hval ▸ hs.of_norm.hasSum

/-- **Theorem 6** (`tsum` form over any complete normed field `𝕜`). -/
theorem tsum_seqANat_seven_mul_add_two_normedField
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (seqANat (7 * n + 2) : 𝕜) * q ^ n) =
      7 * (1024 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 8 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 18 /
          (TauCeti.qPochhammerInf q q ^ 20 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 7) * q ^ 8 +
        1344 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 9 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 11 / TauCeti.qPochhammerInf q q ^ 21 * q ^ 6 -
        1024 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 16 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 10 /
          (TauCeti.qPochhammerInf q q ^ 24 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 3) * q ^ 5 +
        72 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 10 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 7 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 4 / TauCeti.qPochhammerInf q q ^ 22 * q ^ 4 -
        320 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 17 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 4 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 3 / TauCeti.qPochhammerInf q q ^ 25 * q ^ 3 -
        40 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 11 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 14 /
          (TauCeti.qPochhammerInf q q ^ 23 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 3) * q ^ 2 +
        56 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 18 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 11 /
          (TauCeti.qPochhammerInf q q ^ 26 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 4) * q +
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 12 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 21 /
          (TauCeti.qPochhammerInf q q ^ 24 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 10)) :=
  (hasSum_seqANat_seven_mul_add_two_normedField hq).tsum_eq

/-- Complex analytic **Theorem 6** (`HasSum` form). -/
theorem hasSum_seqANat_seven_mul_add_two {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (seqANat (7 * n + 2) : ℂ) * q ^ n)
      (7 * (1024 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 8 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 18 /
          (TauCeti.qPochhammerInf q q ^ 20 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 7) * q ^ 8 +
        1344 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 9 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 11 / TauCeti.qPochhammerInf q q ^ 21 * q ^ 6 -
        1024 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 16 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 10 /
          (TauCeti.qPochhammerInf q q ^ 24 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 3) * q ^ 5 +
        72 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 10 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 7 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 4 / TauCeti.qPochhammerInf q q ^ 22 * q ^ 4 -
        320 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 17 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 4 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 3 / TauCeti.qPochhammerInf q q ^ 25 * q ^ 3 -
        40 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 11 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 14 /
          (TauCeti.qPochhammerInf q q ^ 23 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 3) * q ^ 2 +
        56 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 18 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 11 /
          (TauCeti.qPochhammerInf q q ^ 26 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 4) * q +
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 12 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 21 /
          (TauCeti.qPochhammerInf q q ^ 24 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 10))) :=
  hasSum_seqANat_seven_mul_add_two_normedField hq

/-- Complex analytic **Theorem 6** (`tsum` form). -/
theorem tsum_seqANat_seven_mul_add_two {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (seqANat (7 * n + 2) : ℂ) * q ^ n) =
      7 * (1024 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 8 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 18 /
          (TauCeti.qPochhammerInf q q ^ 20 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 7) * q ^ 8 +
        1344 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 9 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 11 / TauCeti.qPochhammerInf q q ^ 21 * q ^ 6 -
        1024 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 16 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 10 /
          (TauCeti.qPochhammerInf q q ^ 24 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 3) * q ^ 5 +
        72 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 10 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 7 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 4 / TauCeti.qPochhammerInf q q ^ 22 * q ^ 4 -
        320 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 17 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 4 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 3 / TauCeti.qPochhammerInf q q ^ 25 * q ^ 3 -
        40 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 11 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 14 /
          (TauCeti.qPochhammerInf q q ^ 23 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 3) * q ^ 2 +
        56 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 18 *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 11 /
          (TauCeti.qPochhammerInf q q ^ 26 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 4) * q +
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 12 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 21 /
          (TauCeti.qPochhammerInf q q ^ 24 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 10)) :=
  (hasSum_seqANat_seven_mul_add_two hq).tsum_eq

/-- **Corollary 7** (`main.tex` line 290): $7 \mid a(7n+2)$. -/
theorem seven_dvd_seqANat_seven_mul_add_two (n : ℕ) : 7 ∣ seqANat (7 * n + 2) := by
  have hz := dissect_seven_two_seqASeries (ZMod 7)
  rw [show (7 : (ZMod 7)⟦X⟧) = 0 by
    simpa only [map_ofNat, map_zero] using congrArg PowerSeries.C (by decide : (7 : ZMod 7) = 0),
    zero_mul] at hz
  have hu : IsUnit (qPochInf (ZMod 7) 1 ^ 26 * qPochInf (ZMod 7) 7 ^ 7 *
      qPochInf (ZMod 7) 14 ^ 10) :=
    (((isUnit_qPochInf (ZMod 7) 1).pow 26).mul ((isUnit_qPochInf (ZMod 7) 7).pow 7)).mul
      ((isUnit_qPochInf (ZMod 7) 14).pow 10)
  have hd : PowerSeries.dissect 7 2 (seqASeries (ZMod 7)) = 0 :=
    hu.mul_right_cancel (by simpa only [zero_mul] using hz)
  have hc := congrArg (PowerSeries.coeff n) hd
  rw [PowerSeries.coeff_dissect, coeff_seqASeries, map_zero] at hc
  exact (ZMod.natCast_eq_zero_iff (seqANat (7 * n + 2)) 7).mp hc

/-- **Corollary 7** (`main.tex` line 290): $a(7n+2) \equiv 0 \pmod 7$. -/
theorem seqANat_seven_mul_add_two_modEq (n : ℕ) : seqANat (7 * n + 2) ≡ 0 [MOD 7] :=
  Nat.modEq_zero_iff_dvd.mpr (seven_dvd_seqANat_seven_mul_add_two n)

/-! ### Theorem 8: Analytic Level-14 Eta-Quotient Identity -/

/-- **Theorem 8** (`arXiv:2505.19991` / `main.tex` lines 297--304) over any complete normed field
`𝕜`: for $\lVert q \rVert < 1$,
$\frac{(q^2;q^2)_\infty^7 (q^7;q^7)_\infty}{(q;q)_\infty^7 (q^{14};q^{14})_\infty} -
7 q \frac{(q^7;q^7)_\infty^4}{(q;q)_\infty^4} +
7 q^3 \frac{(q^{14};q^{14})_\infty^7}{(q;q)_\infty^3 (q^2;q^2)_\infty (q^7;q^7)_\infty^3} = 1$. -/
theorem qPochhammerInf_level_fourteen_identity_normedField
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 7 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) /
        (TauCeti.qPochhammerInf q q ^ 7 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14)) -
      7 * q * (TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 4 / TauCeti.qPochhammerInf q q ^ 4) +
      7 * q ^ 3 * (TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 7 /
        (TauCeti.qPochhammerInf q q ^ 3 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 3)) = 1 := by
  have hf1 := kEval_pent (𝕜 := 𝕜) hq
  have hf2 := kEval_expand_pent (𝕜 := 𝕜) 2 (by decide) hq
  have hf7 := kEval_expand_pent (𝕜 := 𝕜) 7 (by decide) hq
  have hf14 := kEval_expand_pent (𝕜 := 𝕜) 14 (by decide) hq
  have h1 := kEval_prod (kEval_pow hf2 8) (kEval_pow hf7 4)
  have h2 := kEval_prod
    (kEval_prod (kEval_prod (kEval_X_pow_mul 7 1 (kEval_pow hf1 3)) hf2) (kEval_pow hf7 7)) hf14
  have h3 := kEval_prod (kEval_X_pow_mul 7 3 (kEval_pow hf1 4)) (kEval_pow hf14 8)
  have hLHS := kEval_add (kEval_sub h1 h2) h3
  have hRHS := kEval_prod (kEval_prod (kEval_prod (kEval_pow hf1 7) hf2) (kEval_pow hf7 3)) hf14
  simp only [Nat.cast_ofNat, pow_one] at hLHS
  rw [eta_identity_level_fourteen ℤ] at hLHS
  exact field_level_fourteen (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (qPochhammerInf_pow_ne_zero hq 2 (by decide)) (qPochhammerInf_pow_ne_zero hq 7 (by decide))
    (qPochhammerInf_pow_ne_zero hq 14 (by decide)) (hLHS.2.symm.trans hRHS.2)

/-- Complex analytic **Theorem 8** (`arXiv:2505.19991` / `main.tex` lines 297--304). -/
theorem qPochhammerInf_level_fourteen_identity {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 7 * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) /
        (TauCeti.qPochhammerInf q q ^ 7 * TauCeti.qPochhammerInf (q ^ 14) (q ^ 14)) -
      7 * q * (TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 4 / TauCeti.qPochhammerInf q q ^ 4) +
      7 * q ^ 3 * (TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 7 /
        (TauCeti.qPochhammerInf q q ^ 3 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 3)) = 1 :=
  qPochhammerInf_level_fourteen_identity_normedField hq

end Papers.arxiv_2505_19991
