module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Rohit Chatterjee, Yunqi
   Li, Prashant Nalini Vasudevan, "Decoding Balanced Linear Codes With Preprocessing",
   arXiv:2510.14347, https://arxiv.org/abs/2510.14347. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2510_14347.Defs
public import Papers.arxiv_2510_14347.Distributions

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Algebra.CharP.Two
import TauCeti.InformationTheory.Hamming

/-!
# Search Fourier-Gap Analysis and Welch Blocklength Bounds

Formalizes the dual-weight parameterization, Welch-type blocklength bound, and Fourier-gap bounds
for Section 3.2 (`algo.tex:514-567`) of Bogdanov, Chatterjee, Li, and Vasudevan, *Decoding
Balanced Linear Codes With Preprocessing* (`arXiv:2510.14347`), under standard Lean axioms.
The concentration lemma, advice existence, `Theorem 3.2` (`sea_alg`), polynomial-time corollary,
and search-to-decision reduction are proved in `Papers.arxiv_2510_14347.SearchAlgorithm`.

## Main declarations

* `Papers.arxiv_2510_14347.ellSea` and `Papers.arxiv_2510_14347.ellSeaAlg`: dual-weight
  parameters for `alg:searchNCP`.
* `Papers.arxiv_2510_14347.welch_blocklength_ge_of_isBalancedCode` and
  `Papers.arxiv_2510_14347.blocklength_ge_64_of_n_ge_12`: Welch-type blocklength bound (`m ≥ 64`
  for `n ≥ 12`, `β < 1/8`).
* `Papers.arxiv_2510_14347.bound_exp_sea_ell_two_counterexample`: Case-1 counterexample to
  `lem:bound_exp_sea` when `ℓ = 2` (`n = 2, m = 96`).
* `Papers.arxiv_2510_14347.bound_exp_sea_pos`, `Papers.arxiv_2510_14347.bound_exp_sea_neg`,
  `Papers.arxiv_2510_14347.bound_exp_sea_pos_of_sharp_tail`,
  `Papers.arxiv_2510_14347.bound_exp_sea_neg_of_sharp_tail`,
  `Papers.arxiv_2510_14347.ellSea_tail_dominance_of_range`,
  `Papers.arxiv_2510_14347.ellAlg_sharp_tail_dominance`, and
  `Papers.arxiv_2510_14347.bound_exp_sea_pos_small_m` / `bound_exp_sea_neg_small_m`: Fourier-gap
  and tail-dominance bounds for `D_C` (`algo.tex:514-567`).

## Source correspondence

* `algo.tex:514-567` — `lem:bound_exp_sea` (repaired with explicit tail dominance and Case-1
  `ℓ = 2` counterexample, plus sharp difference-of-powers and small-blocklength bounds).

## Formalization notes

* `lem:bound_exp_sea` (`algo.tex:514-524`) omits the "sufficiently large `n`" / tail-dominance
  hypothesis used in its proof (`algo.tex:542-546`); `bound_exp_sea_ell_two_counterexample`
  exhibits an explicit `BNCP_{1/12, 1/12}` instance (`n = 2, m = 96, ℓ = 2`) where the literal
  inequality fails, while `bound_exp_sea_pos`/`bound_exp_sea_neg` and the sharp-tail / small-`m`
  lemmas establish the Fourier gap across all parameter regimes. See
  `Papers/arxiv_2510_14347/README.md`.
-/

public section

namespace Papers.arxiv_2510_14347

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Matrix TauCeti

local instance instFactNatPrimeTwoSearch : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zMod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
  decide

/-! ### Parameter Choice and Welch-Bound Blocklength Lemma (`algo.tex:516`) -/

/-- Dual-weight parameter `ℓ = 2 * ⌈n / log₂(1 / (β + 2η))⌉` (`algo.tex:516`). -/
noncomputable def ellSea (n : ℕ) (β η : ℝ) : ℕ :=
  2 * Nat.ceil ((n : ℝ) / Real.logb 2 (1 / (β + 2 * η)))

lemma ellSea_def (n : ℕ) (β η : ℝ) :
    ellSea n β η = 2 * Nat.ceil ((n : ℝ) / Real.logb 2 (1 / (β + 2 * η))) := by rfl

lemma even_ellSea (n : ℕ) (β η : ℝ) : Even (ellSea n β η) := by
  rw [ellSea_def]; exact even_two_mul _

lemma two_le_ellSea {n : ℕ} (hn : 0 < n) {β η : ℝ} (hpos : 0 < β + 2 * η) (hlt : β + 2 * η < 1) :
    2 ≤ ellSea n β η := by
  rw [ellSea_def]
  have hlog : 0 < Real.logb 2 (1 / (β + 2 * η)) :=
    Real.logb_pos one_lt_two ((one_lt_div hpos).mpr hlt)
  have hceil : 1 ≤ Nat.ceil ((n : ℝ) / Real.logb 2 (1 / (β + 2 * η))) :=
    Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr hn) hlog)
  omega

lemma four_le_ellSea {n : ℕ} (_hn : 0 < n) {β η : ℝ} (hlow : (2 : ℝ) ^ (-(n : ℝ)) < β + 2 * η)
    (hlt : β + 2 * η < 1) :
    4 ≤ ellSea n β η := by
  rw [ellSea_def]
  have hpos : 0 < β + 2 * η := lt_trans (Real.rpow_pos_of_pos two_pos _) hlow
  have hlog_pos : 0 < Real.logb 2 (1 / (β + 2 * η)) :=
    Real.logb_pos one_lt_two ((one_lt_div hpos).mpr hlt)
  have hlt2n : 1 / (β + 2 * η) < (2 : ℝ) ^ (n : ℝ) := by
    rw [div_lt_iff₀ hpos]
    calc (1 : ℝ) = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
          rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      _ < (2 : ℝ) ^ (n : ℝ) * (β + 2 * η) := by gcongr
  have hlog_lt : Real.logb 2 (1 / (β + 2 * η)) < (n : ℝ) :=
    (Real.logb_lt_iff_lt_rpow one_lt_two (by positivity)).mpr hlt2n
  have hdiv : ((1 : ℕ) : ℝ) < (n : ℝ) / Real.logb 2 (1 / (β + 2 * η)) := by
    simpa using (one_lt_div hlog_pos).mpr hlog_lt
  have hceil : 2 ≤ Nat.ceil ((n : ℝ) / Real.logb 2 (1 / (β + 2 * η))) :=
    Nat.succ_le_of_lt (Nat.lt_ceil.mpr hdiv)
  omega

/-- Inflated dual-weight parameter `ℓ_alg = 2 * ⌈15 n / log₂(1 / (β + 2η))⌉` used in
`sea_alg` so the sharp difference-of-powers tail bound holds unconditionally in `m ≥ 64`. -/
noncomputable def ellSeaAlg (n : ℕ) (β η : ℝ) : ℕ :=
  2 * Nat.ceil ((15 : ℝ) * (n : ℝ) / Real.logb 2 (1 / (β + 2 * η)))

lemma ellSeaAlg_def (n : ℕ) (β η : ℝ) :
    ellSeaAlg n β η = 2 * Nat.ceil ((15 : ℝ) * (n : ℝ) / Real.logb 2 (1 / (β + 2 * η))) := by
  rfl

lemma even_ellSeaAlg (n : ℕ) (β η : ℝ) : Even (ellSeaAlg n β η) := by
  rw [ellSeaAlg_def]; exact even_two_mul _

lemma two_le_ellSeaAlg {n : ℕ} (hn : 0 < n) {β η : ℝ} (hpos : 0 < β + 2 * η)
    (hlt : β + 2 * η < 1) :
    2 ≤ ellSeaAlg n β η := by
  rw [ellSeaAlg_def]
  have hlog : 0 < Real.logb 2 (1 / (β + 2 * η)) :=
    Real.logb_pos one_lt_two ((one_lt_div hpos).mpr hlt)
  have hceil : 1 ≤ Nat.ceil ((15 : ℝ) * (n : ℝ) / Real.logb 2 (1 / (β + 2 * η))) :=
    Nat.ceil_pos.mpr (by positivity)
  omega

private lemma sum_negOnePow_eq_sub_two_wt {m : ℕ} (v : Fin m → ZMod 2) :
    ∑ i : Fin m, (-1 : ℝ) ^ (v i).val = (m : ℝ) - 2 * (hammingNorm v : ℝ) := by
  classical
  have hterm : ∀ i : Fin m, (-1 : ℝ) ^ (v i).val = 1 - 2 * (if v i ≠ 0 then (1 : ℝ) else 0) :=
    fun i ↦ by rcases zMod2_eq_zero_or_one (v i) with h | h <;> simp [h]; norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hwt : ∑ i : Fin m, (if v i ≠ 0 then (1 : ℝ) else 0) = (hammingNorm v : ℝ) := by
    rw [← Finset.sum_filter (p := fun i : Fin m ↦ v i ≠ 0), Finset.sum_const, nsmul_eq_mul,
      mul_one, hammingNorm]
  rw [hwt]

private lemma sum_negOnePow_addHom_nonneg {n : ℕ} (f : (Fin n → ZMod 2) →+ ZMod 2) :
    0 ≤ ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (f x).val := by
  by_cases h0 : ∀ x, f x = 0
  · simp_rw [h0, negOnePow_bit_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    positivity
  · push Not at h0; obtain ⟨x₀, hx₀⟩ := h0
    have hx1 : f x₀ = 1 := (zMod2_eq_zero_or_one (f x₀)).resolve_left hx₀
    have hbij : ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (f (x + x₀)).val =
        ∑ y : Fin n → ZMod 2, (-1 : ℝ) ^ (f y).val :=
      Equiv.sum_comp (Equiv.addRight x₀) (fun y ↦ (-1 : ℝ) ^ (f y).val)
    have hneg : ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (f (x + x₀)).val =
        -∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (f x).val := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_add, negOnePow_bit_add, hx1, negOnePow_bit_one, mul_neg_one]
    linarith

/-- Welch-type lower bound on the blocklength of a `β`-balanced linear code:
`2^n / m ≤ 1 + (2^n - 1) * β^2`. -/
theorem welch_blocklength_ge_of_isBalancedCode {m n : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    {β : ℝ} (hbal : IsBalancedCode β (codeOfMatrix C)) :
    (2 : ℝ) ^ n / (m : ℝ) ≤ 1 + ((2 : ℝ) ^ n - 1) * β ^ 2 := by
  let S : (Fin m → ZMod 2) → ℝ := fun v ↦ ∑ i : Fin m, (-1 : ℝ) ^ (v i).val
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS_sq_le : ∑ x : Fin n → ZMod 2, (S (C *ᵥ x)) ^ 2 ≤
      (m : ℝ) ^ 2 * (1 + ((2 : ℝ) ^ n - 1) * β ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2))]
    have hzero : (S (C *ᵥ 0)) ^ 2 = (m : ℝ) ^ 2 := by simp [S, sum_negOnePow_eq_sub_two_wt]
    have hterm : ∀ x ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
        (S (C *ᵥ x)) ^ 2 ≤ β ^ 2 * (m : ℝ) ^ 2 := fun x hx ↦ by
      have hv_ne : C *ᵥ x ≠ 0 :=
        fun h0 ↦ (Finset.mem_erase.mp hx).1 ((isFullRank_def C).mp hFR (by simpa using h0))
      have hbias := (isBalancedVec_iff_bias hm β _).mp
        ((isBalancedCode_def _ _).mp hbal _ ((mem_codeOfMatrix_iff C _).mpr ⟨x, rfl⟩) hv_ne)
      have hS_eq : S (C *ᵥ x) = (m : ℝ) * (1 - 2 * (hammingNorm (C *ᵥ x) : ℝ) / (m : ℝ)) := by
        dsimp [S]; rw [sum_negOnePow_eq_sub_two_wt]; field_simp [hm0.ne']
      have habs : |S (C *ᵥ x)| ≤ β * (m : ℝ) := by
        rw [hS_eq, abs_mul, abs_of_pos hm0]
        exact (mul_le_mul_of_nonneg_left hbias hm0.le).trans_eq (mul_comm _ _)
      exact (sq_le_sq.mpr (by rw [abs_of_nonneg ((abs_nonneg _).trans habs)]; exact habs)).trans_eq
        (by ring)
    have hsum_er : ∑ x ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (S (C *ᵥ x)) ^ 2 ≤
        ((2 : ℝ) ^ n - 1) * (β ^ 2 * (m : ℝ) ^ 2) :=
      (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          Nat.cast_sub Nat.one_le_two_pow]; norm_num)
    rw [hzero]; linarith
  have hS_sq_ge : (m : ℝ) * (2 : ℝ) ^ n ≤ ∑ x : Fin n → ZMod 2, (S (C *ᵥ x)) ^ 2 := by
    have hexp : ∀ x : Fin n → ZMod 2, (S (C *ᵥ x)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (-1 : ℝ) ^ ((C *ᵥ x) i + (C *ᵥ x) j).val := fun x ↦ by
      dsimp [S]; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        (negOnePow_bit_add _ _).symm
    simp_rw [hexp]; rw [Finset.sum_comm]
    simp_rw [fun i : Fin m ↦ Finset.sum_comm (s := (Finset.univ : Finset (Fin n → ZMod 2)))
      (t := (Finset.univ : Finset (Fin m)))
      (f := fun x j ↦ (-1 : ℝ) ^ ((C *ᵥ x) i + (C *ᵥ x) j).val)]
    have hrow : ∀ i : Fin m, (2 : ℝ) ^ n ≤ ∑ j : Fin m, ∑ x : Fin n → ZMod 2,
        (-1 : ℝ) ^ ((C *ᵥ x) i + (C *ᵥ x) j).val := fun i ↦ by
      have hdiag : ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ ((C *ᵥ x) i + (C *ᵥ x) i).val =
          (2 : ℝ) ^ n := by
        simp_rw [CharTwo.add_self_eq_zero, negOnePow_bit_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one]; norm_num
      have hnonneg : ∀ j : Fin m, 0 ≤ ∑ x : Fin n → ZMod 2,
          (-1 : ℝ) ^ ((C *ᵥ x) i + (C *ᵥ x) j).val := fun j ↦
        sum_negOnePow_addHom_nonneg
          { toFun := fun x ↦ (C *ᵥ x) i + (C *ᵥ x) j, map_zero' := by simp
            map_add' := fun x y ↦ by simp only [mulVec_add, Pi.add_apply]; ring }
      rw [← hdiag]; exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    calc (m : ℝ) * (2 : ℝ) ^ n = ∑ _i : Fin m, (2 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hrow i
  have hcomb := hS_sq_ge.trans hS_sq_le
  rw [div_le_iff₀ hm0]; nlinarith

/-- Any full-rank `β`-balanced code with `n ≥ 12` and `0 ≤ β < 1/8` satisfies `m ≥ 64`. -/
theorem blocklength_ge_64_of_n_ge_12 {m n : ℕ} (hn : 12 ≤ n)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ8 : β < 1 / 8)
    (hbal : IsBalancedCode β (codeOfMatrix C)) :
    64 ≤ m := by
  have hm_pos : 0 < m := by
    by_contra hm0; have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0; subst hm_eq
    have hcard := Fintype.card_le_of_injective C.mulVecLin ((isFullRank_def C).mp hFR)
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_zero] at hcard
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; omega
  have hwelch := welch_blocklength_ge_of_isBalancedCode hm_pos hFR hbal
  have h2n_ge : (4096 : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (by decide : 4096 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right (by omega) hn)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hβ_sq : β ^ 2 < 1 / 64 := by nlinarith
  have hlt_div : (2 : ℝ) ^ n / (m : ℝ) < (2 : ℝ) ^ n / 63 :=
    lt_of_le_of_lt hwelch (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n - 1 by linarith])
  have hm_gt : (63 : ℝ) < (m : ℝ) :=
    (div_lt_div_iff_of_pos_left (by positivity) hm0 (by norm_num)).mp hlt_div
  have hm_nat : 63 < m := by exact_mod_cast hm_gt
  omega

/-! ### Case-1 Counterexample for `lem:bound_exp_sea` when `ℓ = 2` (`algo.tex:514-524`) -/

private lemma sum_filter_codeOfMatrix_eq {m n : ℕ} {C : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hFR : IsFullRank C) (f : (Fin m → ZMod 2) → ℝ) [DecidablePred (· ∈ codeOfMatrix C)] :
    ∑ v ∈ Finset.univ.filter (· ∈ codeOfMatrix C), f v =
      ∑ x : Fin n → ZMod 2, f (C *ᵥ x) := by
  have himg : Finset.univ.filter (· ∈ codeOfMatrix C) = Finset.image C.mulVecLin Finset.univ := by
    ext v; simp [mem_codeOfMatrix_iff]
  rw [himg, Finset.sum_image (fun x _ y _ hxy ↦ (isFullRank_def C).mp hFR hxy)]; rfl

/-- Case-1 counterexample to the unrepaired `lem:bound_exp_sea` (`algo.tex:514-524`):
for `n = 2, m = 96, β = η = 1/12`, `ellSea 2 (1/12) (1/12) = 2`, and there exist a
`BNCP_{1/12, 1/12}` instance `(C, w)` and coordinate `i` with `w i = 0` whose Fourier gap `Δ_i`
equals `1/196`, which is strictly smaller than `(2 / 96) * (1 - 4 * (1/12))^2 = 1/108`. -/
theorem bound_exp_sea_ell_two_counterexample :
    ∃ (C : Matrix (Fin 96) (Fin 2) (ZMod 2)) (w : Fin 96 → ZMod 2) (i : Fin 96),
      IsBNCPInstance (1 / 12) (1 / 12) C w ∧
      (hammingNorm w : ℝ) ≤ (1 / 12 : ℝ) * 96 ∧ w i = 0 ∧
      ellSea 2 (1 / 12) (1 / 12) = 2 ∧
      fourierCoeff (distDC C 2) w - fourierCoeff (distDC C 2) (flipBit w i) <
        (2 : ℝ) / 96 * (1 - 4 * (1 / 12 : ℝ)) ^ 2 := by
  let C : Matrix (Fin 96) (Fin 2) (ZMod 2) := Matrix.of fun k j ↦
    if j = 0 then (if 44 ≤ k.val then 1 else 0)
    else (if (18 ≤ k.val ∧ k.val < 44) ∨ 70 ≤ k.val then 1 else 0)
  let w : Fin 96 → ZMod 2 := fun k ↦ if k.val < 7 then 1 else 0
  let i₀ : Fin 96 := ⟨7, by decide⟩
  let x00 : Fin 2 → ZMod 2 := ![0, 0]
  let x01 : Fin 2 → ZMod 2 := ![0, 1]
  let x10 : Fin 2 → ZMod 2 := ![1, 0]
  let x11 : Fin 2 → ZMod 2 := ![1, 1]
  have hx_cases : ∀ x : Fin 2 → ZMod 2, x = x00 ∨ x = x01 ∨ x = x10 ∨ x = x11 := fun x ↦ by
    rcases zMod2_eq_zero_or_one (x 0) with h0 | h0 <;>
      rcases zMod2_eq_zero_or_one (x 1) with h1 | h1
    · left; ext j; fin_cases j <;> simp [x00, h0, h1]
    · right; left; ext j; fin_cases j <;> simp [x01, h0, h1]
    · right; right; left; ext j; fin_cases j <;> simp [x10, h0, h1]
    · right; right; right; ext j; fin_cases j <;> simp [x11, h0, h1]
  have hwt01 : hammingNorm (C *ᵥ x01) = 52 := by decide
  have hwt10 : hammingNorm (C *ᵥ x10) = 52 := by decide
  have hwt11 : hammingNorm (C *ᵥ x11) = 52 := by decide
  have hFR : IsFullRank C := by
    rw [isFullRank_iff_ker_eq_bot]; intro x hx
    rcases hx_cases x with rfl | rfl | rfl | rfl
    · ext j; fin_cases j <;> rfl
    · have := congrArg hammingNorm hx; rw [hwt01] at this; simp at this
    · have := congrArg hammingNorm hx; rw [hwt10] at this; simp at this
    · have := congrArg hammingNorm hx; rw [hwt11] at this; simp at this
  have hbal : IsBalancedCode (1 / 12) (codeOfMatrix C) := by
    rw [isBalancedCode_def]; intro v hv hv0; obtain ⟨x, rfl⟩ := (mem_codeOfMatrix_iff C v).mp hv
    have hwt52 : hammingNorm (C *ᵥ x) = 52 := by
      rcases hx_cases x with rfl | rfl | rfl | rfl
      · exact absurd (by decide : C *ᵥ x00 = 0) hv0
      · exact hwt01
      · exact hwt10
      · exact hwt11
    rw [isBalancedVec_def, hwt52]; norm_num
  have hwt_w : hammingNorm w = 7 := by decide
  have hclose : (codeDist (codeOfMatrix C) w : ℝ) < (1 / 12 : ℝ) * (96 : ℝ) := by
    have hle : (codeDist (codeOfMatrix C) w : ℝ) ≤ 7 := by
      exact_mod_cast (by simpa [hwt_w] using codeDist_le (w := w) (codeOfMatrix C).zero_mem)
    linarith
  have hell : ellSea 2 (1 / 12) (1 / 12) = 2 := by
    rw [ellSea_def, show (1 : ℝ) / ((1 / 12 : ℝ) + 2 * (1 / 12)) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have hsum_univ : ∀ f : (Fin 2 → ZMod 2) → ℝ,
      ∑ x : Fin 2 → ZMod 2, f x = f x00 + f x01 + f x10 + f x11 := fun f ↦ by
    have huniv : (Finset.univ : Finset (Fin 2 → ZMod 2)) = {x00, x01, x10, x11} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hx_cases x
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have hwt00 : hammingNorm (C *ᵥ x00) = 0 := by decide
  have hwt00w : hammingNorm (C *ᵥ x00 + w) = 7 := by decide
  have hwt01w : hammingNorm (C *ᵥ x01 + w) = 59 := by decide
  have hwt10w : hammingNorm (C *ᵥ x10 + w) = 59 := by decide
  have hwt11w : hammingNorm (C *ᵥ x11 + w) = 59 := by decide
  have hflip_wt : ∀ x : Fin 2 → ZMod 2, (C *ᵥ x + w) i₀ = 0 →
      hammingNorm (C *ᵥ x + flipBit w i₀) = hammingNorm (C *ᵥ x + w) + 1 := fun x h0 ↦ by
    rw [← flipBit_add_left]; exact hammingNorm_flipBit_of_eq_zero h0
  have hwt00f : hammingNorm (C *ᵥ x00 + flipBit w i₀) = 8 := by
    rw [hflip_wt x00 (by decide), hwt00w]
  have hwt01f : hammingNorm (C *ᵥ x01 + flipBit w i₀) = 60 := by
    rw [hflip_wt x01 (by decide), hwt01w]
  have hwt10f : hammingNorm (C *ᵥ x10 + flipBit w i₀) = 60 := by
    rw [hflip_wt x10 (by decide), hwt10w]
  have hwt11f : hammingNorm (C *ᵥ x11 + flipBit w i₀) = 60 := by
    rw [hflip_wt x11 (by decide), hwt11w]
  classical
  have hfc_w : fourierCoeff (distDC C 2) w =
      ((1 - 2 * 7 / 96 : ℝ) ^ 2 + 3 * (1 - 2 * 59 / 96 : ℝ) ^ 2) /
        (1 + 3 * (1 - 2 * 52 / 96 : ℝ) ^ 2) := by
    rw [fourierCoeff_distDC_eq_div (by omega) hFR even_two w,
      sum_filter_codeOfMatrix_eq hFR, sum_filter_codeOfMatrix_eq hFR, hsum_univ, hsum_univ]
    simp only [fourierCoeff_distD (by omega : 0 < 96), hwt00, hwt01, hwt10, hwt11,
      hwt00w, hwt01w, hwt10w, hwt11w]; norm_num
  have hfc_f : fourierCoeff (distDC C 2) (flipBit w i₀) =
      ((1 - 2 * 8 / 96 : ℝ) ^ 2 + 3 * (1 - 2 * 60 / 96 : ℝ) ^ 2) /
        (1 + 3 * (1 - 2 * 52 / 96 : ℝ) ^ 2) := by
    rw [fourierCoeff_distDC_eq_div (by omega) hFR even_two (flipBit w i₀),
      sum_filter_codeOfMatrix_eq hFR, sum_filter_codeOfMatrix_eq hFR, hsum_univ, hsum_univ]
    simp only [fourierCoeff_distD (by omega : 0 < 96), hwt00, hwt01, hwt10, hwt11,
      hwt00f, hwt01f, hwt10f, hwt11f]; norm_num
  refine ⟨C, w, i₀, ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    hFR, hbal, hclose⟩, by rw [hwt_w]; norm_num, by simp [w, i₀], hell, ?_⟩
  rw [hfc_w, hfc_f]; norm_num

/-! ### Repaired `lem:bound_exp_sea` (`algo.tex:514-567`) -/

private lemma pow_add_sub_pow_ge {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    ∀ {ℓ : ℕ}, 1 ≤ ℓ → (ℓ : ℝ) * d * a ^ (ℓ - 1) ≤ (a + d) ^ ℓ - a ^ ℓ
  | 0, hℓ => by omega
  | 1, _ => by simp
  | ℓ + 2, _ => by
    have ih := pow_add_sub_pow_ge ha hd (ℓ := ℓ + 1) (by omega)
    have hmul : a * ((ℓ + 1 : ℝ) * d * a ^ ℓ) ≤
        (a + d) * ((a + d) ^ (ℓ + 1) - a ^ (ℓ + 1)) :=
      mul_le_mul (by linarith) (by simpa using ih) (by positivity) (by linarith)
    rw [show (a + d) ^ (ℓ + 2) - a ^ (ℓ + 2) =
      (a + d) * ((a + d) ^ (ℓ + 1) - a ^ (ℓ + 1)) + d * a ^ (ℓ + 1) by ring]
    push_cast
    calc ((ℓ : ℝ) + 2) * d * a ^ (ℓ + 1)
        = a * ((ℓ + 1 : ℝ) * d * a ^ ℓ) + d * a ^ (ℓ + 1) := by ring
      _ ≤ (a + d) * ((a + d) ^ (ℓ + 1) - a ^ (ℓ + 1)) + d * a ^ (ℓ + 1) := by linarith

private lemma pow_sub_pow_ge_mul_pow {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ {ℓ : ℕ}, 1 ≤ ℓ → (a - b) * a ^ (ℓ - 1) ≤ a ^ ℓ - b ^ ℓ
  | 0, hℓ => by omega
  | 1, _ => by simp
  | ℓ + 2, _ => by
    have ih := pow_sub_pow_ge_mul_pow hb hba (ℓ := ℓ + 1) (by omega)
    have hnonneg : 0 ≤ b * (a ^ (ℓ + 1) - b ^ (ℓ + 1)) :=
      mul_nonneg hb (sub_nonneg.mpr (pow_le_pow_left₀ hb hba _))
    rw [show a ^ (ℓ + 2) - b ^ (ℓ + 2) =
      (a - b) * a ^ (ℓ + 1) + b * (a ^ (ℓ + 1) - b ^ (ℓ + 1)) by ring]
    simpa using hnonneg

private lemma abs_pow_sub_pow_le {a b r d : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hab : |a - b| ≤ d) :
    ∀ {ℓ : ℕ}, 1 ≤ ℓ → |a ^ ℓ - b ^ ℓ| ≤ (ℓ : ℝ) * d * r ^ (ℓ - 1)
  | 0, hℓ => by omega
  | 1, _ => by simpa using hab
  | ℓ + 2, _ => by
    have ih := abs_pow_sub_pow_le ha hb hab (ℓ := ℓ + 1) (by omega)
    have hr : 0 ≤ r := (abs_nonneg a).trans ha
    have h1 : |a * (a ^ (ℓ + 1) - b ^ (ℓ + 1))| ≤ r * ((ℓ + 1 : ℝ) * d * r ^ ℓ) := by
      rw [abs_mul]; exact mul_le_mul ha (by simpa using ih) (abs_nonneg _) hr
    have h2 : |(a - b) * b ^ (ℓ + 1)| ≤ d * r ^ (ℓ + 1) := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul hab (pow_le_pow_left₀ (abs_nonneg b) hb _) (by positivity)
        ((abs_nonneg _).trans hab)
    rw [show a ^ (ℓ + 2) - b ^ (ℓ + 2) =
      a * (a ^ (ℓ + 1) - b ^ (ℓ + 1)) + (a - b) * b ^ (ℓ + 1) by ring]
    calc |a * (a ^ (ℓ + 1) - b ^ (ℓ + 1)) + (a - b) * b ^ (ℓ + 1)|
        ≤ |a * (a ^ (ℓ + 1) - b ^ (ℓ + 1))| + |(a - b) * b ^ (ℓ + 1)| := abs_add_le _ _
      _ ≤ r * ((ℓ + 1 : ℝ) * d * r ^ ℓ) + d * r ^ (ℓ + 1) := add_le_add h1 h2
      _ = ((ℓ + 2 : ℕ) : ℝ) * d * r ^ (ℓ + 2 - 1) := by push_cast; ring

private lemma abs_bias_add_le_of_balanced {m : ℕ} (hm : 0 < m) {β η : ℝ}
    {v e : Fin m → ZMod 2} (hv : IsBalancedVec β v) (he : (hammingNorm e : ℝ) ≤ η * (m : ℝ)) :
    |1 - 2 * (hammingNorm (v + e) : ℝ) / (m : ℝ)| ≤ β + 2 * η := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1r : (hammingNorm (v + e) : ℝ) ≤ (hammingNorm v : ℝ) + (hammingNorm e : ℝ) := by
    exact_mod_cast TauCeti.hammingNorm_add_le v e
  have h2r : (hammingNorm v : ℝ) ≤ (hammingNorm (v + e) : ℝ) + (hammingNorm e : ℝ) := by
    have hee : e + e = 0 := by ext i; exact CharTwo.add_self_eq_zero (e i)
    have h := TauCeti.hammingNorm_add_le (v + e) e
    rw [add_assoc, hee, add_zero] at h; exact_mod_cast h
  have hbal := (isBalancedVec_def β v).mp hv
  rw [abs_le]
  constructor
  · have := (div_le_iff₀ hm0).mpr (by linarith : 2 * (hammingNorm (v + e) : ℝ) ≤
      (1 + β + 2 * η) * (m : ℝ))
    linarith
  · have := (le_div_iff₀ hm0).mpr (by linarith : (1 - β - 2 * η) * (m : ℝ) ≤
      2 * (hammingNorm (v + e) : ℝ))
    linarith

private lemma abs_bias_flipBit_add_le {m : ℕ} (hm : 0 < m) {β η : ℝ}
    {v e : Fin m → ZMod 2} (hv : IsBalancedVec β v) (he : (hammingNorm e : ℝ) ≤ η * (m : ℝ))
    (i : Fin m) :
    |1 - 2 * (hammingNorm (v + flipBit e i) : ℝ) / (m : ℝ)| ≤ β + 2 * η + 2 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle : (hammingNorm (flipBit e i) : ℝ) ≤ (hammingNorm e : ℝ) + 1 := by
    rw [flipBit_def]
    exact_mod_cast (by simpa [hammingNorm_unitVec] using TauCeti.hammingNorm_add_le e (unitVec i))
  have he_f : (hammingNorm (flipBit e i) : ℝ) ≤ (η + 1 / (m : ℝ)) * (m : ℝ) :=
    calc (hammingNorm (flipBit e i) : ℝ) ≤ (hammingNorm e : ℝ) + 1 := hle
      _ ≤ η * (m : ℝ) + 1 := by linarith
      _ = (η + 1 / (m : ℝ)) * (m : ℝ) := by field_simp [hm0.ne']
  exact (abs_bias_add_le_of_balanced hm hv he_f).trans_eq (by ring)

private lemma sum_fourierCoeff_distD_msg_le {m n ℓ : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C) {β : ℝ}
    (hbal : IsBalancedCode β (codeOfMatrix C)) (hℓ : Even ℓ) :
    ∑ y : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ y) ≤
      1 + ((2 : ℝ) ^ n - 1) * β ^ ℓ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2))]
  have h0_val : fourierCoeff (distD m ℓ) (C *ᵥ 0) = 1 := by simp
  have hterm : ∀ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
      fourierCoeff (distD m ℓ) (C *ᵥ y) ≤ β ^ ℓ := fun y hy ↦ by
    have hv0 : C *ᵥ y ≠ 0 :=
      fun h0 ↦ (Finset.mem_erase.mp hy).1 ((isFullRank_def C).mp hFR (by simpa using h0))
    have hbias := (isBalancedVec_iff_bias hm β _).mp
      ((isBalancedCode_def _ _).mp hbal _ ((mem_codeOfMatrix_iff C _).mpr ⟨y, rfl⟩) hv0)
    rw [fourierCoeff_distD hm, ← hℓ.pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbias _
  have hsum_er : ∑ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
        fourierCoeff (distD m ℓ) (C *ᵥ y) ≤ ((2 : ℝ) ^ n - 1) * β ^ ℓ :=
    (Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        Nat.cast_sub Nat.one_le_two_pow]; norm_num)
  linarith

private lemma denom_le_three_halves_of_tail {m n ℓ : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    {β η : ℝ} (hβ0 : 0 ≤ β) (hβ8 : β < 1 / 8) (hη0 : 0 ≤ η) (hη4 : η < 1 / 4)
    (hbal : IsBalancedCode β (codeOfMatrix C)) (hℓ : Even ℓ) (hℓ_pos : 2 ≤ ℓ)
    (htail : (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ ℓ ≤
      ((ℓ : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ℓ) :
    ∑ y : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ y) ≤ 3 / 2 := by
  have hsum := sum_fourierCoeff_distD_msg_le hm hFR hbal hℓ
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbound : ((2 : ℝ) ^ n - 1) * β ^ ℓ ≤ 1 / 2 := by
    by_cases hℓm : ℓ ≤ m
    · have hℓmR : (ℓ : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr
        (by linarith [show (ℓ : ℝ) ≤ m from by exact_mod_cast hℓm])
      have hβ_le : β ≤ β + 2 * η + 2 / (m : ℝ) := by linarith [hη0, div_nonneg zero_le_two hm0.le]
      have h1m4 : 0 ≤ 1 - 4 * η := by linarith
      have hpow1 : (1 - 4 * η) ^ ℓ ≤ 1 := pow_le_one₀ h1m4 (by linarith)
      calc ((2 : ℝ) ^ n - 1) * β ^ ℓ
          ≤ (2 : ℝ) ^ n * β ^ ℓ := by linarith [pow_nonneg hβ0 ℓ]
        _ ≤ (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ ℓ := by gcongr
        _ ≤ ((ℓ : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ℓ := htail
        _ ≤ (1 / 2) * 1 := mul_le_mul hℓmR hpow1 (by positivity) (by norm_num)
        _ = 1 / 2 := by norm_num
    · have hm_lt : m < ℓ := lt_of_not_ge hℓm
      have hcard := Fintype.card_le_of_injective C.mulVecLin ((isFullRank_def C).mp hFR)
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
      have hn_le_m : n ≤ m := Nat.pow_le_pow_iff_right (by omega : 1 < 2) |>.mp hcard
      have hpow2 : (2 : ℝ) ^ n * (1 / 8 : ℝ) ^ ℓ ≤ 1 / 8 := by
        rw [one_div, inv_pow, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul,
          mul_inv_le_iff₀ (by positivity)]
        have hreal : ((2 ^ (n + 3) : ℕ) : ℝ) ≤ ((2 ^ (3 * ℓ) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))
        push_cast at hreal; rw [pow_add] at hreal; linarith
      have : (2 : ℝ) ^ n * β ^ ℓ ≤ (2 : ℝ) ^ n * (1 / 8 : ℝ) ^ ℓ := by gcongr
      linarith [pow_nonneg hβ0 ℓ]
  linarith

private lemma nine_le_m_of_inv_le_lt_eighth {m : ℕ} (hm : 0 < m) {η : ℝ}
    (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8) : (9 : ℝ) ≤ m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm8 : 8 < m := by
    exact_mod_cast (one_div_lt_one_div hm0 (by norm_num : (0 : ℝ) < 8)).mp
      (lt_of_le_of_lt h1mη hη8)
  exact_mod_cast Nat.succ_le_of_lt hm8

private lemma denom_le_three_halves_of_sharp_tail {m n ℓ : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    {β η : ℝ} (hβ0 : 0 ≤ β) (_hβ8 : β < 1 / 8) (hη0 : 0 ≤ η) (hη8 : η < 1 / 8)
    (h1mη : 1 / (m : ℝ) ≤ η)
    (hbal : IsBalancedCode β (codeOfMatrix C)) (hℓ : Even ℓ) (hℓ_pos : 2 ≤ ℓ)
    (htail : (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1) ≤
      (1 / 4 : ℝ) * (1 - 4 * η) ^ ℓ) :
    ∑ y : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ y) ≤ 3 / 2 := by
  have hsum := sum_fourierCoeff_distD_msg_le hm hFR hbal hℓ
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm9 : (9 : ℝ) ≤ m := nine_le_m_of_inv_le_lt_eighth hm h1mη hη8
  have hu_le_one : β + 2 * η + 2 / (m : ℝ) ≤ 1 := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hm9
    linarith
  have hβ_le : β ≤ β + 2 * η + 2 / (m : ℝ) := by linarith [hη0, div_nonneg zero_le_two hm0.le]
  have hpow_le : β ^ ℓ ≤ (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1) := by
    calc β ^ ℓ ≤ (β + 2 * η + 2 / (m : ℝ)) ^ ℓ := pow_le_pow_left₀ hβ0 hβ_le _
      _ = (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1) * (β + 2 * η + 2 / (m : ℝ)) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1) * 1 := by gcongr
      _ = (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1) := mul_one _
  have h1m4 : 0 ≤ 1 - 4 * η := by linarith
  have hpow1 : (1 - 4 * η) ^ ℓ ≤ 1 := pow_le_one₀ h1m4 (by linarith)
  have hbound : ((2 : ℝ) ^ n - 1) * β ^ ℓ ≤ 1 / 2 := by
    calc ((2 : ℝ) ^ n - 1) * β ^ ℓ
        ≤ (2 : ℝ) ^ n * β ^ ℓ := by linarith [pow_nonneg hβ0 ℓ]
      _ ≤ (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1) := by gcongr
      _ ≤ (1 / 4 : ℝ) * (1 - 4 * η) ^ ℓ := htail
      _ ≤ (1 / 4 : ℝ) * 1 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  linarith

private lemma signal_diff_gt {m ℓ : ℕ} (hm : 0 < m) {η : ℝ}
    (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8) (hℓ : 2 ≤ ℓ)
    {u v : Fin m → ZMod 2} (hwt : hammingNorm v = hammingNorm u + 1)
    (hv : (hammingNorm v : ℝ) ≤ η * (m : ℝ) + 1) :
    (2 * (ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ <
      fourierCoeff (distD m ℓ) u - fourierCoeff (distD m ℓ) v := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [fourierCoeff_distD hm u, fourierCoeff_distD hm v]
  let a : ℝ := 1 - 2 * (hammingNorm v : ℝ) / (m : ℝ)
  have h1m4_pos : 0 < 1 - 4 * η := by linarith
  have h1m4_lt : 1 - 4 * η < 1 := by linarith [lt_of_lt_of_le (one_div_pos.mpr hm0) h1mη]
  have ha_ge : 1 - 4 * η ≤ a := by
    have h2v : 2 * (hammingNorm v : ℝ) / (m : ℝ) ≤ 2 * η + 2 / (m : ℝ) := by
      rw [div_le_iff₀ hm0]; field_simp [hm0.ne']; linarith
    have h2m : 2 / (m : ℝ) ≤ 2 * η := by linarith [show (2 : ℝ) / m = 2 * (1 / m) by ring]
    dsimp [a]; linarith
  have ha_add : a + 2 / (m : ℝ) = 1 - 2 * (hammingNorm u : ℝ) / (m : ℝ) := by
    have hwtR : (hammingNorm v : ℝ) = (hammingNorm u : ℝ) + 1 := by exact_mod_cast hwt
    dsimp [a]; rw [hwtR]; ring
  have hstep := pow_add_sub_pow_ge (le_trans h1m4_pos.le ha_ge)
    (by positivity : (0 : ℝ) ≤ 2 / (m : ℝ)) (by omega : 1 ≤ ℓ)
  rw [ha_add] at hstep
  have hpow_strict : (1 - 4 * η) ^ ℓ < a ^ (ℓ - 1) := by
    calc (1 - 4 * η) ^ ℓ = (1 - 4 * η) ^ (ℓ - 1) * (1 - 4 * η) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ < (1 - 4 * η) ^ (ℓ - 1) * 1 := by gcongr
      _ = (1 - 4 * η) ^ (ℓ - 1) := mul_one _
      _ ≤ a ^ (ℓ - 1) := pow_le_pow_left₀ h1m4_pos.le ha_ge _
  have hmul : (2 * (ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ <
      (ℓ : ℝ) * (2 / (m : ℝ)) * a ^ (ℓ - 1) :=
    (mul_lt_mul_of_pos_left hpow_strict (by positivity)).trans_eq (by ring)
  exact lt_of_lt_of_le hmul hstep

private lemma off_codeword_diff_abs_le {m ℓ : ℕ} (hm : 0 < m) (hℓ : Even ℓ)
    {β η : ℝ} {v e : Fin m → ZMod 2} (hv : IsBalancedVec β v)
    (he : (hammingNorm e : ℝ) ≤ η * (m : ℝ)) (i : Fin m) :
    |fourierCoeff (distD m ℓ) (v + e) - fourierCoeff (distD m ℓ) (v + flipBit e i)| ≤
      (β + 2 * η + 2 / (m : ℝ)) ^ ℓ := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := fourierCoeff_distD_nonneg (m := m) (ℓ := ℓ) hm hℓ (v + e)
  have h2 := fourierCoeff_distD_nonneg (m := m) (ℓ := ℓ) hm hℓ (v + flipBit e i)
  have hb1 : |1 - 2 * (hammingNorm (v + e) : ℝ) / (m : ℝ)| ≤ β + 2 * η + 2 / (m : ℝ) :=
    (abs_bias_add_le_of_balanced hm hv he).trans (by linarith [div_nonneg zero_le_two hm0.le])
  have hb2 := abs_bias_flipBit_add_le hm hv he i
  have hfc1 : fourierCoeff (distD m ℓ) (v + e) ≤ (β + 2 * η + 2 / (m : ℝ)) ^ ℓ := by
    rw [fourierCoeff_distD hm, ← hℓ.pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 _
  have hfc2 : fourierCoeff (distD m ℓ) (v + flipBit e i) ≤ (β + 2 * η + 2 / (m : ℝ)) ^ ℓ := by
    rw [fourierCoeff_distD hm, ← hℓ.pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb2 _
  rw [abs_sub_le_iff]; constructor <;> linarith

private lemma off_codeword_diff_sharp_le {m ℓ : ℕ} (hm : 0 < m) (hℓ_pos : 2 ≤ ℓ)
    {β η : ℝ} {v e : Fin m → ZMod 2} (hv : IsBalancedVec β v)
    (he : (hammingNorm e : ℝ) ≤ η * (m : ℝ)) (i : Fin m) :
    |fourierCoeff (distD m ℓ) (v + e) - fourierCoeff (distD m ℓ) (v + flipBit e i)| ≤
      (2 * (ℓ : ℝ) / (m : ℝ)) * (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [fourierCoeff_distD hm, fourierCoeff_distD hm]
  have hb1 : |1 - 2 * (hammingNorm (v + e) : ℝ) / (m : ℝ)| ≤ β + 2 * η + 2 / (m : ℝ) :=
    (abs_bias_add_le_of_balanced hm hv he).trans (by linarith [div_nonneg zero_le_two hm0.le])
  have hb2 := abs_bias_flipBit_add_le hm hv he i
  have hwt_diff : |(hammingNorm (v + e) : ℝ) - (hammingNorm (v + flipBit e i) : ℝ)| ≤ 1 := by
    have h1r : (hammingNorm (v + flipBit e i) : ℝ) ≤ (hammingNorm (v + e) : ℝ) + 1 := by
      rw [← flipBit_add_left v e i, flipBit_def]
      exact_mod_cast (by simpa [hammingNorm_unitVec] using
        TauCeti.hammingNorm_add_le (v + e) (unitVec i))
    have h2r : (hammingNorm (v + e) : ℝ) ≤ (hammingNorm (v + flipBit e i) : ℝ) + 1 := by
      have hcomm : v + e = flipBit (v + flipBit e i) i := by
        rw [← flipBit_add_left, flipBit_flipBit]
      rw [hcomm, flipBit_def]
      exact_mod_cast (by simpa [hammingNorm_unitVec] using
        TauCeti.hammingNorm_add_le (v + flipBit e i) (unitVec i))
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hab_diff : |(1 - 2 * (hammingNorm (v + e) : ℝ) / (m : ℝ)) -
      (1 - 2 * (hammingNorm (v + flipBit e i) : ℝ) / (m : ℝ))| ≤ 2 / (m : ℝ) := by
    rw [show (1 - 2 * (hammingNorm (v + e) : ℝ) / (m : ℝ)) -
        (1 - 2 * (hammingNorm (v + flipBit e i) : ℝ) / (m : ℝ)) =
        -(2 / (m : ℝ)) * ((hammingNorm (v + e) : ℝ) - (hammingNorm (v + flipBit e i) : ℝ)) by
      ring, abs_mul, abs_neg, abs_of_pos (div_pos two_pos hm0)]
    exact (mul_le_mul_of_nonneg_left hwt_diff (by positivity)).trans_eq (mul_one _)
  exact (abs_pow_sub_pow_le hb1 hb2 hab_diff (by omega : 1 ≤ ℓ)).trans_eq (by ring)

private lemma fourier_gap_split {m n ℓ : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C) (hℓ : Even ℓ)
    {w e : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hw : w = C *ᵥ x + e) (i : Fin m) :
    fourierCoeff (distDC C ℓ) w - fourierCoeff (distDC C ℓ) (flipBit w i) =
      ((fourierCoeff (distD m ℓ) e - fourierCoeff (distD m ℓ) (flipBit e i)) +
        ∑ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
          (fourierCoeff (distD m ℓ) (C *ᵥ y + e) -
            fourierCoeff (distD m ℓ) (C *ᵥ y + flipBit e i))) /
        (∑ y : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ y)) := by
  classical
  rw [fourierCoeff_distDC_eq_div hm hFR hℓ w, fourierCoeff_distDC_eq_div hm hFR hℓ (flipBit w i),
    ← sub_div, ← Finset.sum_sub_distrib,
    sum_filter_codeOfMatrix_eq hFR, sum_filter_codeOfMatrix_eq hFR]
  congr 1
  have hshift :
      ∑ y : Fin n → ZMod 2,
        (fourierCoeff (distD m ℓ) (C *ᵥ y + w) - fourierCoeff (distD m ℓ) (C *ᵥ y + flipBit w i)) =
      ∑ y : Fin n → ZMod 2,
        (fourierCoeff (distD m ℓ) (C *ᵥ y + e) -
          fourierCoeff (distD m ℓ) (C *ᵥ y + flipBit e i)) := by
    have hterm : ∀ y : Fin n → ZMod 2,
        (fourierCoeff (distD m ℓ) (C *ᵥ y + w) -
          fourierCoeff (distD m ℓ) (C *ᵥ y + flipBit w i)) =
        (fourierCoeff (distD m ℓ) (C *ᵥ (y + x) + e) -
          fourierCoeff (distD m ℓ) (C *ᵥ (y + x) + flipBit e i)) := fun y ↦ by
      have h1 : C *ᵥ (y + x) + e = C *ᵥ y + w := by
        rw [mulVec_add, hw, add_assoc, add_comm (C *ᵥ x) e, ← add_assoc]
      have h2 : C *ᵥ (y + x) + flipBit e i = C *ᵥ y + flipBit w i := by
        rw [mulVec_add, add_assoc, ← flipBit_add_left (C *ᵥ x) e i, ← hw]
      rw [h1, h2]
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.addRight x) (fun y ↦
      fourierCoeff (distD m ℓ) (C *ᵥ y + e) - fourierCoeff (distD m ℓ) (C *ᵥ y + flipBit e i))
  rw [hshift, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2))]; simp

private lemma fourier_gap_neg_split {m n ℓ : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C) (hℓ : Even ℓ)
    {w e : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hw : w = C *ᵥ x + e) (i : Fin m) :
    fourierCoeff (distDC C ℓ) (flipBit w i) - fourierCoeff (distDC C ℓ) w =
      ((fourierCoeff (distD m ℓ) (flipBit e i) - fourierCoeff (distD m ℓ) e) +
        ∑ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
          (fourierCoeff (distD m ℓ) (C *ᵥ y + flipBit e i) -
            fourierCoeff (distD m ℓ) (C *ᵥ y + e))) /
        (∑ y : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ y)) := by
  have h := congrArg Neg.neg (fourier_gap_split hm hFR hℓ hw i)
  simp only [neg_sub] at h
  rw [h, ← neg_div]; congr 1
  rw [neg_add, neg_sub, ← Finset.sum_neg_distrib]; congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma bound_exp_sea_aux {m n ℓ : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C) (hℓ : Even ℓ)
    {η val B c : ℝ} {e₁ e₂ : Fin m → ZMod 2} (hη8 : η < 1 / 8)
    (hsig : (2 * (ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ < B)
    (hnoise : ∀ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
      -c ≤ fourierCoeff (distD m ℓ) (C *ᵥ y + e₁) - fourierCoeff (distD m ℓ) (C *ᵥ y + e₂))
    (htail : ((2 : ℝ) ^ n - 1) * c ≤ ((ℓ : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ℓ)
    (hden_le : ∑ y : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ y) ≤ 3 / 2)
    (hgap_eq : val = (B + ∑ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
      (fourierCoeff (distD m ℓ) (C *ᵥ y + e₁) - fourierCoeff (distD m ℓ) (C *ᵥ y + e₂))) /
      ∑ y : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ y)) :
    ((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ < val := by
  classical
  have hsum := Finset.sum_le_sum hnoise
  have hlhs : ∑ _y ∈ Finset.univ.erase (0 : Fin n → ZMod 2), -c = -(((2 : ℝ) ^ n - 1) * c) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [hlhs] at hsum
  have hden_pos : 0 < ∑ y : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ y) := by
    rw [← sum_filter_codeOfMatrix_eq hFR]; exact sum_fourierCoeff_distD_pos hm C hℓ
  have hnum : (3 * (ℓ : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ℓ <
      B + ∑ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
        (fourierCoeff (distD m ℓ) (C *ᵥ y + e₁) - fourierCoeff (distD m ℓ) (C *ᵥ y + e₂)) := by
    linarith [show (3 * (ℓ : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ℓ =
      (2 * (ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ +
        (-(((ℓ : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ℓ)) by ring]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1m4 : 0 ≤ 1 - 4 * η := by linarith
  have hpos_lhs : 0 ≤ ((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ := by positivity
  rw [hgap_eq, lt_div_iff₀ hden_pos]
  calc ((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ *
        ∑ y : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ y)
      ≤ ((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ * (3 / 2) := by gcongr
    _ = (3 * (ℓ : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ℓ := by ring
    _ < _ := hnum

private lemma tail_sub_le {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (h : (2 : ℝ) ^ n * a ≤ b) :
    ((2 : ℝ) ^ n - 1) * a ≤ b := by linarith

private lemma sharp_tail_c_le {m n ℓ : ℕ} (hm : 0 < m) {u s : ℝ} (hu : 0 ≤ u)
    (htail : (2 : ℝ) ^ n * u ^ (ℓ - 1) ≤ (1 / 4 : ℝ) * s) :
    ((2 : ℝ) ^ n - 1) * ((2 * (ℓ : ℝ) / (m : ℝ)) * u ^ (ℓ - 1)) ≤
      ((ℓ : ℝ) / (2 * (m : ℝ))) * s := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c := (2 * (ℓ : ℝ) / (m : ℝ)) * u ^ (ℓ - 1)
  have hnn : 0 ≤ c := by positivity
  calc ((2 : ℝ) ^ n - 1) * c ≤ (2 : ℝ) ^ n * c := by linarith
    _ = (2 * (ℓ : ℝ) / (m : ℝ)) * ((2 : ℝ) ^ n * u ^ (ℓ - 1)) := by dsimp [c]; ring
    _ ≤ (2 * (ℓ : ℝ) / (m : ℝ)) * ((1 / 4 : ℝ) * s) := by gcongr
    _ = ((ℓ : ℝ) / (2 * (m : ℝ))) * s := by ring

/-- Repaired `lem:bound_exp_sea` (`e i = 0`, `algo.tex:514-567`): under the explicit
tail-dominance condition `2^n * (β + 2η + 2/m)^ℓ ≤ (ℓ/(2m)) * (1 - 4η)^ℓ`,
`Δ_i > (ℓ / m) * (1 - 4η)^ℓ`. -/
theorem bound_exp_sea_pos {m n ℓ : ℕ} (hm : 0 < m) {β η : ℝ}
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8) (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C)) (hℓ : Even ℓ) (hℓ_pos : 2 ≤ ℓ)
    {w e : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hw : w = C *ᵥ x + e)
    (he : (hammingNorm e : ℝ) ≤ η * (m : ℝ)) {i : Fin m} (hei : e i = 0)
    (htail : (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ ℓ ≤
      ((ℓ : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ℓ) :
    ((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ <
      fourierCoeff (distDC C ℓ) w - fourierCoeff (distDC C ℓ) (flipBit w i) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβ0 : 0 ≤ β := le_trans (one_div_nonneg.mpr hm0.le) h1mβ
  have hη0 : 0 ≤ η := le_trans (one_div_nonneg.mpr hm0.le) h1mη
  have hwt := hammingNorm_flipBit_of_eq_zero hei
  have hv : (hammingNorm (flipBit e i) : ℝ) ≤ η * (m : ℝ) + 1 := by
    have : (hammingNorm (flipBit e i) : ℝ) = (hammingNorm e : ℝ) + 1 := by exact_mod_cast hwt
    linarith
  refine bound_exp_sea_aux hm hFR hℓ (c := (β + 2 * η + 2 / (m : ℝ)) ^ ℓ) hη8
    (signal_diff_gt hm h1mη hη8 hℓ_pos hwt hv) (fun y hy ↦ ?_)
    (tail_sub_le (by positivity) htail)
    (denom_le_three_halves_of_tail hm hFR hβ0 hβ8 hη0 (by linarith) hbal hℓ hℓ_pos htail)
    (fourier_gap_split hm hFR hℓ hw i)
  have hv0 : C *ᵥ y ≠ 0 :=
    fun h0 ↦ (Finset.mem_erase.mp hy).1 ((isFullRank_def C).mp hFR (by simpa using h0))
  exact neg_le_of_abs_le (off_codeword_diff_abs_le hm hℓ
    ((isBalancedCode_def _ _).mp hbal _ ((mem_codeOfMatrix_iff C _).mpr ⟨y, rfl⟩) hv0) he i)

/-- Repaired `lem:bound_exp_sea` (`e i = 1`, `algo.tex:514-567`): under the explicit
tail-dominance condition `2^n * (β + 2η + 2/m)^ℓ ≤ (ℓ/(2m)) * (1 - 4η)^ℓ`,
`Δ_i < -((ℓ / m) * (1 - 4η)^ℓ)`. -/
theorem bound_exp_sea_neg {m n ℓ : ℕ} (hm : 0 < m) {β η : ℝ}
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8) (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C)) (hℓ : Even ℓ) (hℓ_pos : 2 ≤ ℓ)
    {w e : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hw : w = C *ᵥ x + e)
    (he : (hammingNorm e : ℝ) ≤ η * (m : ℝ)) {i : Fin m} (hei : e i = 1)
    (htail : (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ ℓ ≤
      ((ℓ : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ℓ) :
    fourierCoeff (distDC C ℓ) w - fourierCoeff (distDC C ℓ) (flipBit w i) <
      -(((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβ0 : 0 ≤ β := le_trans (one_div_nonneg.mpr hm0.le) h1mβ
  have hη0 : 0 ≤ η := le_trans (one_div_nonneg.mpr hm0.le) h1mη
  rw [lt_neg, neg_sub]
  refine bound_exp_sea_aux hm hFR hℓ (c := (β + 2 * η + 2 / (m : ℝ)) ^ ℓ) hη8
    (signal_diff_gt hm h1mη hη8 hℓ_pos (hammingNorm_flipBit_of_eq_one hei).symm (by linarith))
    (fun y hy ↦ ?_) (tail_sub_le (by positivity) htail)
    (denom_le_three_halves_of_tail hm hFR hβ0 hβ8 hη0 (by linarith) hbal hℓ hℓ_pos htail)
    (fourier_gap_neg_split hm hFR hℓ hw i)
  have hv0 : C *ᵥ y ≠ 0 :=
    fun h0 ↦ (Finset.mem_erase.mp hy).1 ((isFullRank_def C).mp hFR (by simpa using h0))
  have hle := off_codeword_diff_abs_le hm hℓ
    ((isBalancedCode_def _ _).mp hbal _ ((mem_codeOfMatrix_iff C _).mpr ⟨y, rfl⟩) hv0) he i
  rw [abs_sub_comm] at hle; exact neg_le_of_abs_le hle

/-- Sharp difference-of-powers Fourier-gap bound (`e i = 0`): requires only
`2^n * (β + 2η + 2/m)^(ℓ - 1) ≤ (1/4) * (1 - 4η)^ℓ`, independent of upper bounds on `m`. -/
theorem bound_exp_sea_pos_of_sharp_tail {m n ℓ : ℕ} (hm : 0 < m) {β η : ℝ}
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8) (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C)) (hℓ : Even ℓ) (hℓ_pos : 2 ≤ ℓ)
    {w e : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hw : w = C *ᵥ x + e)
    (he : (hammingNorm e : ℝ) ≤ η * (m : ℝ)) {i : Fin m} (hei : e i = 0)
    (htail : (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1) ≤
      (1 / 4 : ℝ) * (1 - 4 * η) ^ ℓ) :
    ((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ <
      fourierCoeff (distDC C ℓ) w - fourierCoeff (distDC C ℓ) (flipBit w i) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβ0 : 0 ≤ β := le_trans (one_div_nonneg.mpr hm0.le) h1mβ
  have hη0 : 0 ≤ η := le_trans (one_div_nonneg.mpr hm0.le) h1mη
  have hwt := hammingNorm_flipBit_of_eq_zero hei
  have hv : (hammingNorm (flipBit e i) : ℝ) ≤ η * (m : ℝ) + 1 := by
    have : (hammingNorm (flipBit e i) : ℝ) = (hammingNorm e : ℝ) + 1 := by exact_mod_cast hwt
    linarith
  refine bound_exp_sea_aux hm hFR hℓ
    (c := (2 * (ℓ : ℝ) / (m : ℝ)) * (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1)) hη8
    (signal_diff_gt hm h1mη hη8 hℓ_pos hwt hv) (fun y hy ↦ ?_)
    (sharp_tail_c_le hm (by positivity) htail)
    (denom_le_three_halves_of_sharp_tail hm hFR hβ0 hβ8 hη0 hη8 h1mη hbal hℓ hℓ_pos htail)
    (fourier_gap_split hm hFR hℓ hw i)
  have hv0 : C *ᵥ y ≠ 0 :=
    fun h0 ↦ (Finset.mem_erase.mp hy).1 ((isFullRank_def C).mp hFR (by simpa using h0))
  exact neg_le_of_abs_le (off_codeword_diff_sharp_le hm hℓ_pos
    ((isBalancedCode_def _ _).mp hbal _ ((mem_codeOfMatrix_iff C _).mpr ⟨y, rfl⟩) hv0) he i)

/-- Sharp difference-of-powers Fourier-gap bound (`e i = 1`): requires only
`2^n * (β + 2η + 2/m)^(ℓ - 1) ≤ (1/4) * (1 - 4η)^ℓ`, independent of upper bounds on `m`. -/
theorem bound_exp_sea_neg_of_sharp_tail {m n ℓ : ℕ} (hm : 0 < m) {β η : ℝ}
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8) (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C)) (hℓ : Even ℓ) (hℓ_pos : 2 ≤ ℓ)
    {w e : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hw : w = C *ᵥ x + e)
    (he : (hammingNorm e : ℝ) ≤ η * (m : ℝ)) {i : Fin m} (hei : e i = 1)
    (htail : (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1) ≤
      (1 / 4 : ℝ) * (1 - 4 * η) ^ ℓ) :
    fourierCoeff (distDC C ℓ) w - fourierCoeff (distDC C ℓ) (flipBit w i) <
      -(((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβ0 : 0 ≤ β := le_trans (one_div_nonneg.mpr hm0.le) h1mβ
  have hη0 : 0 ≤ η := le_trans (one_div_nonneg.mpr hm0.le) h1mη
  rw [lt_neg, neg_sub]
  refine bound_exp_sea_aux hm hFR hℓ
    (c := (2 * (ℓ : ℝ) / (m : ℝ)) * (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1)) hη8
    (signal_diff_gt hm h1mη hη8 hℓ_pos (hammingNorm_flipBit_of_eq_one hei).symm (by linarith))
    (fun y hy ↦ ?_) (sharp_tail_c_le hm (by positivity) htail)
    (denom_le_three_halves_of_sharp_tail hm hFR hβ0 hβ8 hη0 hη8 h1mη hbal hℓ hℓ_pos htail)
    (fourier_gap_neg_split hm hFR hℓ hw i)
  have hv0 : C *ᵥ y ≠ 0 :=
    fun h0 ↦ (Finset.mem_erase.mp hy).1 ((isFullRank_def C).mp hFR (by simpa using h0))
  have hle := off_codeword_diff_sharp_le hm hℓ_pos
    ((isBalancedCode_def _ _).mp hbal _ ((mem_codeOfMatrix_iff C _).mpr ⟨y, rfl⟩) hv0) he i
  rw [abs_sub_comm] at hle; exact neg_le_of_abs_le hle

private lemma small_m_signal_diff_gt {m : ℕ} (hm : 0 < m) {η : ℝ}
    (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8)
    {u v : Fin m → ZMod 2} (hwt : hammingNorm v = hammingNorm u + 1)
    (hu : (hammingNorm u : ℝ) ≤ η * (m : ℝ)) :
    (2 / (m : ℝ)) * (3 / 4 : ℝ) ^ 63 <
      fourierCoeff (distD m 64) u - fourierCoeff (distD m 64) v := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm9 : (9 : ℝ) ≤ m := nine_le_m_of_inv_le_lt_eighth hm h1mη hη8
  rw [fourierCoeff_distD hm u, fourierCoeff_distD hm v]
  let a : ℝ := 1 - 2 * (hammingNorm u : ℝ) / (m : ℝ)
  let b : ℝ := 1 - 2 * (hammingNorm v : ℝ) / (m : ℝ)
  have ha_gt : 3 / 4 < a := by
    have h2u : 2 * (hammingNorm u : ℝ) / (m : ℝ) ≤ 2 * η :=
      (div_le_iff₀ hm0).mpr (by linarith)
    dsimp [a]; linarith
  have hab_diff : a - b = 2 / (m : ℝ) := by
    have hwtR : (hammingNorm v : ℝ) = (hammingNorm u : ℝ) + 1 := by exact_mod_cast hwt
    dsimp [a, b]; rw [hwtR]; ring
  have h2m_le : 2 / (m : ℝ) ≤ 2 / 9 :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hm9
  have hb_nonneg : 0 ≤ b := by linarith
  have hba : b ≤ a := by linarith [div_pos two_pos hm0]
  have hstep := pow_sub_pow_ge_mul_pow hb_nonneg hba (ℓ := 64) (by omega)
  rw [hab_diff] at hstep
  have hpow_lt : (3 / 4 : ℝ) ^ 63 < a ^ 63 := pow_lt_pow_left₀ ha_gt (by norm_num) (by omega)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hpow_lt (by positivity)) hstep

private lemma small_m_gap_core {m n : ℕ} (hm : 0 < m) (hm64 : m < 64) {β η : ℝ}
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8) (_h1mη : 1 / (m : ℝ) ≤ η) (_hη8 : η < 1 / 8)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C))
    {val B : ℝ} {e₁ e₂ : Fin m → ZMod 2}
    (hsig : (2 / (m : ℝ)) * (3 / 4 : ℝ) ^ 63 < B)
    (hnoise : ∀ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
      -(43 / 72 : ℝ) ^ 64 ≤
        fourierCoeff (distD m 64) (C *ᵥ y + e₁) - fourierCoeff (distD m 64) (C *ᵥ y + e₂))
    (hgap_eq : val = (B + ∑ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
      (fourierCoeff (distD m 64) (C *ᵥ y + e₁) - fourierCoeff (distD m 64) (C *ᵥ y + e₂))) /
      ∑ y : Fin n → ZMod 2, fourierCoeff (distD m 64) (C *ᵥ y)) :
    (1 / (m : ℝ)) * (3 / 4 : ℝ) ^ 63 < val := by
  classical
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβ0 : 0 ≤ β := le_trans (one_div_nonneg.mpr hm0.le) h1mβ
  have hn_lt12 : n < 12 := by
    by_contra hn12
    exact absurd (blocklength_ge_64_of_n_ge_12 (Nat.le_of_not_lt hn12) hFR hβ0 hβ8 hbal)
      (not_le.mpr hm64)
  have h2n_le : (2 : ℝ) ^ n ≤ 2048 := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n ≤ 11)).trans
      (by decide : 2 ^ 11 ≤ 2048)
  have hm63 : (m : ℝ) ≤ 63 := by exact_mod_cast (by omega : m ≤ 63)
  have hsum_noise := Finset.sum_le_sum hnoise
  have hlhs : ∑ _y ∈ Finset.univ.erase (0 : Fin n → ZMod 2), -(43 / 72 : ℝ) ^ 64 =
      -(((2 : ℝ) ^ n - 1) * (43 / 72 : ℝ) ^ 64) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [hlhs] at hsum_noise
  have hnum_const : (2048 : ℝ) * (43 / 72 : ℝ) ^ 64 ≤ (1 / 126 : ℝ) * (3 / 4 : ℝ) ^ 63 := by
    norm_num
  have h126_le : (1 / 126 : ℝ) ≤ 1 / (2 * (m : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have htail : ((2 : ℝ) ^ n - 1) * (43 / 72 : ℝ) ^ 64 ≤
      (1 / (2 * (m : ℝ))) * (3 / 4 : ℝ) ^ 63 := by
    calc ((2 : ℝ) ^ n - 1) * (43 / 72 : ℝ) ^ 64
        ≤ 2048 * (43 / 72 : ℝ) ^ 64 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (1 / 126 : ℝ) * (3 / 4 : ℝ) ^ 63 := hnum_const
      _ ≤ (1 / (2 * (m : ℝ))) * (3 / 4 : ℝ) ^ 63 :=
          mul_le_mul_of_nonneg_right h126_le (by positivity)
  have hden_le : ∑ y : Fin n → ZMod 2, fourierCoeff (distD m 64) (C *ᵥ y) ≤ 3 / 2 := by
    have hsum := sum_fourierCoeff_distD_msg_le hm hFR hbal (by decide : Even 64)
    have hβ_pow : β ^ 64 ≤ (1 / 8 : ℝ) ^ 64 := pow_le_pow_left₀ hβ0 hβ8.le 64
    have h2048_β : ((2 : ℝ) ^ n - 1) * β ^ 64 ≤ 1 / 2 := by
      calc ((2 : ℝ) ^ n - 1) * β ^ 64
          ≤ 2048 * (1 / 8 : ℝ) ^ 64 :=
            mul_le_mul (by linarith) hβ_pow (by positivity) (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    linarith
  have hden_pos : 0 < ∑ y : Fin n → ZMod 2, fourierCoeff (distD m 64) (C *ᵥ y) := by
    rw [← sum_filter_codeOfMatrix_eq hFR]; exact sum_fourierCoeff_distD_pos hm C (by decide)
  have hnum : (3 / (2 * (m : ℝ))) * (3 / 4 : ℝ) ^ 63 <
      B + ∑ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
        (fourierCoeff (distD m 64) (C *ᵥ y + e₁) -
          fourierCoeff (distD m 64) (C *ᵥ y + e₂)) := by
    linarith [show (3 / (2 * (m : ℝ))) * (3 / 4 : ℝ) ^ 63 =
      (2 / (m : ℝ)) * (3 / 4 : ℝ) ^ 63 - (1 / (2 * (m : ℝ))) * (3 / 4 : ℝ) ^ 63 by ring]
  rw [hgap_eq, lt_div_iff₀ hden_pos]
  calc (1 / (m : ℝ)) * (3 / 4 : ℝ) ^ 63 *
        ∑ y : Fin n → ZMod 2, fourierCoeff (distD m 64) (C *ᵥ y)
      ≤ (1 / (m : ℝ)) * (3 / 4 : ℝ) ^ 63 * (3 / 2) := by gcongr
    _ = (3 / (2 * (m : ℝ))) * (3 / 4 : ℝ) ^ 63 := by ring
    _ < _ := hnum

private lemma small_m_noise_base_le {m : ℕ} (hm : 0 < m) {β η : ℝ}
    (hβ8 : β < 1 / 8) (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8) :
    β + 2 * η + 2 / (m : ℝ) ≤ 43 / 72 := by
  have hm9 := nine_le_m_of_inv_le_lt_eighth hm h1mη hη8
  have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hm9
  linarith

private lemma three_quarters_rpow_63 : (3 / 4 : ℝ) ^ (63 : ℝ) = (3 / 4 : ℝ) ^ (63 : ℕ) := by
  rw [show (63 : ℝ) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Small-blocklength (`m < 64`) Fourier-gap bound (`e i = 0`) at `ℓ = 64`: by the Welch bound,
any full-rank `β`-balanced code with `β < 1/8` and `m < 64` has `n ≤ 11`, so `ℓ = 64` yields
`Δ_i > (1 / m) * (3 / 4)^63`. -/
theorem bound_exp_sea_pos_small_m {m n : ℕ} (hm : 0 < m) (hm64 : m < 64) {β η : ℝ}
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8) (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C))
    {w e : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hw : w = C *ᵥ x + e)
    (he : (hammingNorm e : ℝ) ≤ η * (m : ℝ)) {i : Fin m} (hei : e i = 0) :
    (1 / (m : ℝ)) * (3 / 4 : ℝ) ^ (63 : ℝ) <
      fourierCoeff (distDC C 64) w - fourierCoeff (distDC C 64) (flipBit w i) := by
  rw [three_quarters_rpow_63]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβ0 : 0 ≤ β := le_trans (one_div_nonneg.mpr hm0.le) h1mβ
  have hη0 : 0 ≤ η := le_trans (one_div_nonneg.mpr hm0.le) h1mη
  refine small_m_gap_core hm hm64 h1mβ hβ8 h1mη hη8 hFR hbal
    (small_m_signal_diff_gt hm h1mη hη8 (hammingNorm_flipBit_of_eq_zero hei) he) (fun y hy ↦ ?_)
    (fourier_gap_split hm hFR (by decide) hw i)
  have hv0 : C *ᵥ y ≠ 0 :=
    fun h0 ↦ (Finset.mem_erase.mp hy).1 ((isFullRank_def C).mp hFR (by simpa using h0))
  have habs := (off_codeword_diff_abs_le hm (by decide : Even 64)
    ((isBalancedCode_def _ _).mp hbal _ ((mem_codeOfMatrix_iff C _).mpr ⟨y, rfl⟩) hv0) he i).trans
    (pow_le_pow_left₀ (by positivity) (small_m_noise_base_le hm hβ8 h1mη hη8) 64)
  exact neg_le_of_abs_le habs

/-- Small-blocklength (`m < 64`) Fourier-gap bound (`e i = 1`) at `ℓ = 64`. -/
theorem bound_exp_sea_neg_small_m {m n : ℕ} (hm : 0 < m) (hm64 : m < 64) {β η : ℝ}
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8) (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C))
    {w e : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hw : w = C *ᵥ x + e)
    (he : (hammingNorm e : ℝ) ≤ η * (m : ℝ)) {i : Fin m} (hei : e i = 1) :
    fourierCoeff (distDC C 64) w - fourierCoeff (distDC C 64) (flipBit w i) <
      -((1 / (m : ℝ)) * (3 / 4 : ℝ) ^ (63 : ℝ)) := by
  rw [three_quarters_rpow_63]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβ0 : 0 ≤ β := le_trans (one_div_nonneg.mpr hm0.le) h1mβ
  have hη0 : 0 ≤ η := le_trans (one_div_nonneg.mpr hm0.le) h1mη
  have hu_le := small_m_noise_base_le hm hβ8 h1mη hη8
  have hwt := (hammingNorm_flipBit_of_eq_one hei).symm
  have hu : (hammingNorm (flipBit e i) : ℝ) ≤ η * (m : ℝ) := by
    have hle : hammingNorm (flipBit e i) ≤ hammingNorm e := by omega
    exact (Nat.cast_le.mpr hle).trans he
  rw [lt_neg, neg_sub]
  refine small_m_gap_core hm hm64 h1mβ hβ8 h1mη hη8 hFR hbal
    (small_m_signal_diff_gt hm h1mη hη8 hwt hu) (fun y hy ↦ ?_)
    (fourier_gap_neg_split hm hFR (by decide) hw i)
  have hv0 : C *ᵥ y ≠ 0 :=
    fun h0 ↦ (Finset.mem_erase.mp hy).1 ((isFullRank_def C).mp hFR (by simpa using h0))
  have habs := (off_codeword_diff_abs_le hm (by decide : Even 64)
    ((isBalancedCode_def _ _).mp hbal _ ((mem_codeOfMatrix_iff C _).mpr ⟨y, rfl⟩) hv0) he i).trans
    (pow_le_pow_left₀ (by positivity) hu_le 64)
  rw [abs_sub_comm] at habs; exact neg_le_of_abs_le habs

private lemma two_pow_mul_pow_ceil_le_one {n k : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hk : (n : ℝ) / Real.logb 2 (1 / α) ≤ k) :
    (2 : ℝ) ^ n * α ^ k ≤ 1 := by
  have hlog2_pos : 0 < Real.logb 2 (1 / α) := Real.logb_pos one_lt_two ((one_lt_div hα).mpr hα1)
  have hk_pos : 0 < k := by
    exact_mod_cast lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hn) hlog2_pos) hk
  have hlog_ge : (n : ℝ) / (k : ℝ) ≤ Real.logb 2 (1 / α) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr (by
      calc (n : ℝ) = ((n : ℝ) / Real.logb 2 (1 / α)) * Real.logb 2 (1 / α) := by
            field_simp [hlog2_pos.ne']
        _ ≤ Real.logb 2 (1 / α) * (k : ℝ) := by rw [mul_comm]; gcongr)
  have hinv_k : (2 : ℝ) ^ n ≤ (1 / α) ^ k := by
    have hpow := Real.rpow_le_rpow (by positivity)
      ((Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mp hlog_ge) (Nat.cast_nonneg k)
    rwa [← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk_pos.ne'),
      Real.rpow_natCast, Real.rpow_natCast] at hpow
  have hα_k : α ^ k ≤ ((2 : ℝ) ^ n)⁻¹ := by
    simpa [one_div, inv_pow] using inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) hinv_k
  calc (2 : ℝ) ^ n * α ^ k ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- Clean sufficient condition (`n ≥ 12`, `64 ≤ m ≤ 6n`, `β, η ≤ 1/16`) guaranteeing the
tail-dominance hypothesis for `ellSea n β η`. -/
theorem ellSea_tail_dominance_of_range {m n : ℕ} (hn : 12 ≤ n) (hm64 : 64 ≤ m) (hm6n : m ≤ 6 * n)
    {β η : ℝ} (h1mβ : 1 / (m : ℝ) ≤ β) (hβ16 : β ≤ 1 / 16)
    (h1mη : 1 / (m : ℝ) ≤ η) (hη16 : η ≤ 1 / 16) :
    (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ ellSea n β η ≤
      ((ellSea n β η : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ellSea n β η := by
  let α : ℝ := β + 2 * η
  let k : ℕ := Nat.ceil ((n : ℝ) / Real.logb 2 (1 / α))
  have hm0 : (0 : ℝ) < m := by positivity
  have hα_lb : 3 / (m : ℝ) ≤ α := by
    dsimp [α]; linarith [show (3 : ℝ) / m = 1 / m + 2 * (1 / m) by ring]
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lb
  have hα_ub : α ≤ 3 / 16 := by dsimp [α]; linarith
  have h1m4 : (3 / 4 : ℝ) ≤ 1 - 4 * η := by linarith
  have h1m4_pos : 0 < 1 - 4 * η := by linarith
  have hℓ_eq : ellSea n β η = 2 * k := rfl
  have hα_lt1 : α < 1 := by linarith
  have hlog2_pos : 0 < Real.logb 2 (1 / α) :=
    Real.logb_pos one_lt_two ((one_lt_div hα_pos).mpr hα_lt1)
  have hk_ge_div : (n : ℝ) / Real.logb 2 (1 / α) ≤ k := Nat.le_ceil _
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (div_pos (by positivity) hlog2_pos)
  have h2n_αk : (2 : ℝ) ^ n * α ^ k ≤ 1 :=
    two_pow_mul_pow_ceil_le_one (by omega) hα_pos hα_lt1 hk_ge_div
  have hm_ge : (64 : ℝ) ≤ m := by exact_mod_cast hm64
  have hm_le : (m : ℝ) ≤ 6 * (n : ℝ) := by exact_mod_cast hm6n
  rw [hℓ_eq, ← div_le_iff₀ (pow_pos h1m4_pos _), mul_div_assoc, ← div_pow]
  have hmid : ∀ {k0 : ℕ} {q d : ℝ}, 0 ≤ q → q ≤ 1 → k0 ≤ k → q ^ k0 ≤ 1 / d → 0 < d →
      (m : ℝ) ≤ d * (k : ℝ) → ((α + 2 / (m : ℝ)) / (1 - 4 * η)) ^ 2 / α ≤ q →
      (2 : ℝ) ^ n * ((α + 2 / (m : ℝ)) / (1 - 4 * η)) ^ (2 * k) ≤ (k : ℝ) / (m : ℝ) := by
    intro k0 q d hq0 hq1 hk0 hqd hd hm_bd hr_bd
    have hsplit : (2 : ℝ) ^ n * ((α + 2 / (m : ℝ)) / (1 - 4 * η)) ^ (2 * k) =
        ((2 : ℝ) ^ n * α ^ k) * (((α + 2 / (m : ℝ)) / (1 - 4 * η)) ^ 2 / α) ^ k := by
      rw [pow_mul, mul_assoc, ← mul_pow]; congr 2; rw [mul_div_cancel₀ _ hα_pos.ne']
    rw [hsplit]
    calc ((2 : ℝ) ^ n * α ^ k) * (((α + 2 / (m : ℝ)) / (1 - 4 * η)) ^ 2 / α) ^ k
        ≤ 1 * q ^ k := by gcongr
      _ ≤ q ^ k0 := by rw [one_mul]; exact pow_le_pow_of_le_one hq0 hq1 hk0
      _ ≤ 1 / d := hqd
      _ ≤ (k : ℝ) / (m : ℝ) := (div_le_div_iff₀ hd hm0).mpr (by linarith)
  have hgoal_ratio : (2 : ℝ) ^ n * ((α + 2 / (m : ℝ)) / (1 - 4 * η)) ^ (2 * k) ≤
      (k : ℝ) / (m : ℝ) := by
    by_cases hα16 : α ≤ 1 / 16
    · have hratio : (α + 2 / (m : ℝ)) / (1 - 4 * η) ≤ (20 / 9 : ℝ) * α := by
        have h2m : 2 / (m : ℝ) ≤ 2 / 3 * α := by
          linarith [show (2 : ℝ) / m = 2 / 3 * (3 / m) by ring]
        calc (α + 2 / (m : ℝ)) / (1 - 4 * η) ≤ ((5 / 3 : ℝ) * α) / (3 / 4 : ℝ) :=
              div_le_div₀ (by positivity) (by linarith) (by norm_num) h1m4
          _ = (20 / 9 : ℝ) * α := by ring
      by_cases hk_small : 5 * k ≤ n
      · have hα_2k : (2 : ℝ) ^ n * α ^ (2 * k) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
          have h2k_pow : α ^ k ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
            rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← one_div]
            exact (le_div_iff₀' (pow_pos two_pos n)).mpr h2n_αk
          calc (2 : ℝ) ^ n * α ^ (2 * k) = (2 : ℝ) ^ n * (α ^ k) ^ 2 := by ring
            _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(n : ℝ))) ^ 2 := by gcongr
            _ = (2 : ℝ) ^ (-(n : ℝ)) := by
                rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
                  ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring
        have hpow_bound : (20 / 9 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (7 * (n : ℝ) / 15) := by
          have h1 : (20 / 9 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (7 * (2 * (k : ℝ)) / 6) := by
            refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by positivity) ?_
            rw [← pow_mul, mul_comm (2 * k) 6, pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ _),
              ← Real.rpow_mul two_pos.le,
              show 7 * (2 * (k : ℝ)) / 6 * (6 : ℕ) = ((7 * (2 * k) : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast, pow_mul (2 : ℝ) 7 (2 * k)]
            exact pow_le_pow_left₀ (by positivity) (by norm_num : (20 / 9 : ℝ) ^ 6 ≤ 2 ^ 7) _
          have : 5 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_small
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
        have hrem : (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (7 * (n : ℝ) / 15) ≤
            1 / (6 * (n : ℝ)) := by
          rw [← Real.rpow_add two_pos,
            show -(n : ℝ) + 7 * (n : ℝ) / 15 = -(8 * (n : ℝ) / 15) by ring,
            Real.rpow_neg two_pos.le, ← one_div]
          have hnat : ∀ t : ℕ, 12 ≤ t → (6 * t) ^ 15 ≤ 2 ^ (8 * t) := fun t ht ↦ by
            induction t, ht using Nat.le_induction with
            | base => norm_num
            | succ t ht ih =>
              calc (6 * (t + 1)) ^ 15 ≤ (7 * t) ^ 15 := Nat.pow_le_pow_left (by omega) 15
                _ = 7 ^ 15 * t ^ 15 := Nat.mul_pow 7 t 15
                _ ≤ (6 ^ 15 * 2 ^ 8) * t ^ 15 := by gcongr; norm_num
                _ = 2 ^ 8 * (6 * t) ^ 15 := by rw [Nat.mul_pow]; ring
                _ ≤ 2 ^ 8 * 2 ^ (8 * t) := by gcongr
                _ = 2 ^ (8 * (t + 1)) := by rw [← pow_add]; ring_nf
          have h15 : (6 * (n : ℝ)) ^ 15 ≤ ((2 : ℝ) ^ (8 * (n : ℝ) / 15)) ^ 15 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
              show 8 * (n : ℝ) / 15 * ((15 : ℕ) : ℝ) = ((8 * n : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]
            exact_mod_cast hnat n hn
          exact one_div_le_one_div_of_le (by positivity)
            (le_of_pow_le_pow_left₀ (by norm_num : 15 ≠ 0) (by positivity) h15)
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
        calc (2 : ℝ) ^ n * ((α + 2 / (m : ℝ)) / (1 - 4 * η)) ^ (2 * k)
            ≤ (2 : ℝ) ^ n * ((20 / 9 : ℝ) * α) ^ (2 * k) := by gcongr
          _ = ((2 : ℝ) ^ n * α ^ (2 * k)) * (20 / 9 : ℝ) ^ (2 * k) := by rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (7 * (n : ℝ) / 15) := by gcongr
          _ ≤ 1 / (6 * (n : ℝ)) := hrem
          _ ≤ (k : ℝ) / (m : ℝ) := by
              calc 1 / (6 * (n : ℝ)) ≤ (k : ℝ) / (6 * (n : ℝ)) := by gcongr
                _ ≤ (k : ℝ) / (m : ℝ) := by gcongr
      · have h5kn : (n : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast (lt_of_not_ge hk_small).le
        refine hmid (k0 := 3) (q := 25 / 81) (d := 30) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by norm_num) (by linarith) ?_
        calc ((α + 2 / (m : ℝ)) / (1 - 4 * η)) ^ 2 / α
            ≤ ((20 / 9 : ℝ) * α) ^ 2 / α := by gcongr
          _ = (400 / 81 : ℝ) * α := by field_simp [hα_pos.ne']; norm_num
          _ ≤ (400 / 81 : ℝ) * (1 / 16) := by gcongr
          _ = 25 / 81 := by norm_num
    · have hα_gt : 1 / 16 < α := lt_of_not_ge hα16
      have h2m_le : 2 / (m : ℝ) ≤ 1 / 32 :=
        (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hm_ge).trans_eq
          (by norm_num)
      have hlin_u : (α + 2 / (m : ℝ)) / (1 - 4 * η) ≤ (4 / 3 : ℝ) * α + 1 / 24 := by
        calc (α + 2 / (m : ℝ)) / (1 - 4 * η) ≤ (α + 1 / 32) / (3 / 4 : ℝ) :=
              div_le_div₀ (by positivity) (by linarith) (by norm_num) h1m4
          _ = (4 / 3 : ℝ) * α + 1 / 24 := by ring
      have hnk_of_rpow_gt : ∀ {q : ℝ}, 0 < q → 1 / α < (2 : ℝ) ^ q → (n : ℝ) < q * (k : ℝ) :=
        fun hq hinv ↦ ((div_lt_iff₀ hq).mp (lt_of_lt_of_le (div_lt_div_of_pos_left (by positivity)
          hlog2_pos ((Real.logb_lt_iff_lt_rpow one_lt_two (by positivity)).mpr hinv))
            hk_ge_div)).trans_eq (mul_comm _ _)
      have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
      have hnum_le := pow_le_pow_left₀ (by positivity) hlin_u 2
      by_cases h18 : α ≤ 1 / 8
      · have hnk : (n : ℝ) < 4 * (k : ℝ) :=
          hnk_of_rpow_gt (by norm_num) (by rw [div_lt_iff₀ hα_pos]; norm_num; linarith)
        have hk4 : 4 ≤ k := by
          have hlt : (3 : ℝ) < k := by linarith
          exact Nat.succ_le_of_lt (by exact_mod_cast hlt)
        refine hmid (k0 := 4) (q := 25 / 72) (d := 24) (by norm_num) (by norm_num) hk4
          (by norm_num) (by norm_num) (by linarith) ?_
        rw [div_le_iff₀ hα_pos]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 16 * α - 1)
          (by linarith : 8 * α - 1 ≤ 0)]
      · have hα_18 : 1 / 8 < α := lt_of_not_ge h18
        have hnk : (n : ℝ) < 3 * (k : ℝ) :=
          hnk_of_rpow_gt (by norm_num) (by rw [div_lt_iff₀ hα_pos]; norm_num; linarith)
        have hk5 : 5 ≤ k := by
          have hlt : (4 : ℝ) < k := by linarith
          exact Nat.succ_le_of_lt (by exact_mod_cast hlt)
        refine hmid (k0 := 5) (q := 49 / 108) (d := 18) (by norm_num) (by norm_num) hk5
          (by norm_num) (by norm_num) (by linarith) ?_
        rw [div_le_iff₀ hα_pos]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 8 * α - 1)
          (by linarith : 16 * α - 3 ≤ 0)]
  exact hgoal_ratio.trans_eq (by push_cast; ring)

/-- Unconditional-in-`m` (`m ≥ 64`) sharp tail-dominance lemma for `ellSeaAlg n β η`: holds for all
`n ≥ 12`, `m ≥ 64`, and `1/m ≤ β, η < 1/8`. -/
theorem ellAlg_sharp_tail_dominance {m n : ℕ} (hn : 12 ≤ n) (hm64 : 64 ≤ m)
    {β η : ℝ} (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8)
    (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8) :
    (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ (ellSeaAlg n β η - 1) ≤
      (1 / 4 : ℝ) * (1 - 4 * η) ^ ellSeaAlg n β η := by
  let α : ℝ := β + 2 * η
  let ℓ : ℕ := ellSeaAlg n β η
  let u : ℝ := α + 2 / (m : ℝ)
  have hm0 : (0 : ℝ) < m := by positivity
  have hα_lb : 3 / (m : ℝ) ≤ α := by
    dsimp [α]; linarith [show (3 : ℝ) / m = 1 / m + 2 * (1 / m) by ring]
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lb
  have hα_ub : α < 3 / 8 := by dsimp [α]; linarith
  have h1m4 : 1 / 2 < 1 - 4 * η := by linarith
  have hα_lt1 : α < 1 := by linarith
  have hℓ_pos : 2 ≤ ℓ := two_le_ellSeaAlg (by omega) hα_pos hα_lt1
  have hlog2_pos : 0 < Real.logb 2 (1 / α) :=
    Real.logb_pos one_lt_two ((one_lt_div hα_pos).mpr hα_lt1)
  have hmain : (2 : ℝ) ^ (n + 3) * (2 * u) ^ (ℓ - 1) ≤ 1 := by
    by_cases hα18 : α < 1 / 8
    · have hu_le : 2 * u ≤ (10 / 3 : ℝ) * α := by
        have h2m : 2 / (m : ℝ) ≤ 2 / 3 * α := by
          linarith [show (2 : ℝ) / m = 2 / 3 * (3 / m) by ring]
        dsimp [u]; linarith
      by_cases hceil1 : (15 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α) ≤ 1
      · have hinv_ge := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mp
          ((div_le_one hlog2_pos).mp hceil1)
        have hα_le : α ≤ (2 : ℝ) ^ (-(15 * (n : ℝ))) := by
          rw [Real.rpow_neg two_pos.le, ← one_div]
          simpa using one_div_le_one_div_of_le (by positivity) hinv_ge
        have hℓ_eq2 : ℓ = 2 := by
          have h1 := Nat.ceil_le.mpr (by exact_mod_cast hceil1 :
            (15 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α) ≤ ((1 : ℕ) : ℝ))
          have h2 := hℓ_pos
          dsimp only [ℓ, ellSeaAlg, α] at h1 h2 ⊢; omega
        rw [hℓ_eq2]
        have hn12 : (12 : ℝ) ≤ n := by exact_mod_cast hn
        have h2_14n : (80 / 3 : ℝ) ≤ (2 : ℝ) ^ (14 * (n : ℝ)) := by
          have hpow : (2 : ℝ) ^ ((168 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (14 * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num; linarith)
          rw [Real.rpow_natCast] at hpow
          exact (by norm_num : (80 / 3 : ℝ) ≤ (2 : ℝ) ^ (168 : ℕ)).trans hpow
        have h2u_le : 2 * u ≤ (10 / 3 : ℝ) * (2 : ℝ) ^ (-(15 * (n : ℝ))) :=
          hu_le.trans (by gcongr)
        calc (2 : ℝ) ^ (n + 3) * (2 * u) ^ (2 - 1)
            = (2 : ℝ) ^ (n + 3) * (2 * u) := by simp
          _ ≤ (2 : ℝ) ^ (n + 3) * ((10 / 3 : ℝ) * (2 : ℝ) ^ (-(15 * (n : ℝ)))) := by gcongr
          _ = (80 / 3 : ℝ) / (2 : ℝ) ^ (14 * (n : ℝ)) := by
              conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
              rw [pow_add, ← Real.rpow_natCast (2 : ℝ) n]
              calc (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ 3 *
                    ((10 / 3 : ℝ) * (2 : ℝ) ^ (-(15 * (n : ℝ))))
                  = (80 / 3 : ℝ) * ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(15 * (n : ℝ)))) := by ring
                _ = (80 / 3 : ℝ) * (2 : ℝ) ^ (-(14 * (n : ℝ))) := by
                    rw [← Real.rpow_add two_pos]; congr 2; ring
          _ ≤ 1 := (div_le_one (by positivity)).mpr h2_14n
      · have hℓ_ge4 : 4 ≤ ℓ := by
          have hgt : ((1 : ℕ) : ℝ) < (15 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α) := by
            simpa using lt_of_not_ge hceil1
          have h2 := Nat.succ_le_of_lt (Nat.lt_ceil.mpr hgt)
          dsimp only [ℓ, ellSeaAlg, α] at h2 ⊢; omega
        have hu3 : (2 * u) ^ 3 ≤ α := by
          have hα2 : (10 / 3 : ℝ) ^ 3 * α ^ 2 ≤ 1 := by
            have : α ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
            nlinarith
          calc (2 * u) ^ 3 ≤ ((10 / 3 : ℝ) * α) ^ 3 := pow_le_pow_left₀ (by positivity) hu_le 3
            _ = ((10 / 3 : ℝ) ^ 3 * α ^ 2) * α := by ring
            _ ≤ 1 * α := by gcongr
            _ = α := one_mul _
        have hℓ_ge : (45 / 2 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α) ≤ ((ℓ - 1 : ℕ) : ℝ) := by
          have hℓ_div : (30 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α) ≤ (ℓ : ℝ) :=
            calc (30 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α)
                = 2 * ((15 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α)) := by ring
              _ ≤ 2 * (Nat.ceil ((15 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α)) : ℝ) := by
                  gcongr; exact Nat.le_ceil _
              _ = (ℓ : ℝ) := by dsimp only [ℓ, ellSeaAlg, α]; push_cast; ring
          have h4 : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_ge4
          have hℓ_34 : (3 / 4 : ℝ) * (ℓ : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; linarith
          calc (45 / 2 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α)
              = (3 / 4 : ℝ) * (30 * (n : ℝ) / Real.logb 2 (1 / α)) := by ring
            _ ≤ (3 / 4 : ℝ) * (ℓ : ℝ) := by gcongr
            _ ≤ ((ℓ - 1 : ℕ) : ℝ) := hℓ_34
        have hα_pow : α ^ (ℓ - 1) ≤ (2 : ℝ) ^ (-(45 / 2 : ℝ) * (n : ℝ)) := by
          have heq_α : α = (2 : ℝ) ^ (-Real.logb 2 (1 / α)) := by
            rw [Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) (by positivity),
              inv_div, div_one]
          have heq_pow : α ^ (ℓ - 1) =
              (2 : ℝ) ^ (-(((ℓ - 1 : ℕ) : ℝ) * Real.logb 2 (1 / α))) := by
            conv_lhs => rw [heq_α]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]; congr 1; ring
          rw [heq_pow]
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          have hmul : (45 / 2 : ℝ) * (n : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) * Real.logb 2 (1 / α) := by
            calc (45 / 2 : ℝ) * (n : ℝ)
                = ((45 / 2 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α)) * Real.logb 2 (1 / α) := by
                  field_simp [hlog2_pos.ne']
              _ ≤ ((ℓ - 1 : ℕ) : ℝ) * Real.logb 2 (1 / α) := by gcongr
          linarith
        have hcube : ((2 : ℝ) ^ (n + 3) * (2 * u) ^ (ℓ - 1)) ^ 3 ≤ 1 := by
          have hn12 : (12 : ℝ) ≤ n := by exact_mod_cast hn
          calc ((2 : ℝ) ^ (n + 3) * (2 * u) ^ (ℓ - 1)) ^ 3
              = (2 : ℝ) ^ (3 * (n + 3)) * ((2 * u) ^ 3) ^ (ℓ - 1) := by
                rw [mul_pow, ← pow_mul, mul_comm (n + 3) 3, ← pow_mul, mul_comm (ℓ - 1) 3,
                  pow_mul (2 * u) 3 (ℓ - 1)]
            _ ≤ (2 : ℝ) ^ (3 * (n + 3)) * α ^ (ℓ - 1) := by gcongr
            _ ≤ (2 : ℝ) ^ ((3 * (n + 3) : ℕ) : ℝ) * (2 : ℝ) ^ (-(45 / 2 : ℝ) * (n : ℝ)) := by
                rw [Real.rpow_natCast]; gcongr
            _ = (2 : ℝ) ^ ((3 * ((n : ℝ) + 3)) + -(45 / 2 : ℝ) * (n : ℝ)) := by
                rw [← Real.rpow_add two_pos]; push_cast; rfl
            _ ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ = 1 := Real.rpow_zero 2
        exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) (by simpa using hcube)
    · have hα_ge : 1 / 8 ≤ α := le_of_not_gt hα18
      have hm_ge : (64 : ℝ) ≤ m := by exact_mod_cast hm64
      have h2m_le : 2 / (m : ℝ) ≤ 1 / 32 :=
        (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hm_ge).trans_eq
          (by norm_num)
      have hu_lt : 2 * u ≤ 13 / 16 := by dsimp [u]; linarith
      have hlog_le3 : Real.logb 2 (1 / α) ≤ 3 := by
        have h1 : 1 / α ≤ (2 : ℝ) ^ (3 : ℕ) := by rw [div_le_iff₀ hα_pos]; norm_num; linarith
        rw [← show Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) = 3 from by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num]
        exact Real.logb_le_logb_of_le one_lt_two (by positivity) h1
      have hℓ_ge : 10 * n ≤ ℓ := by
        have hdiv : ((5 * n : ℕ) : ℝ) ≤ (15 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α) := by
          push_cast; rw [le_div_iff₀ hlog2_pos]; nlinarith
        have hceil : 5 * n ≤ Nat.ceil ((15 : ℝ) * (n : ℝ) / Real.logb 2 (1 / α)) := by
          exact_mod_cast hdiv.trans (Nat.le_ceil _)
        dsimp only [ℓ, ellSeaAlg, α] at hceil ⊢; omega
      have h1316_4 : (13 / 16 : ℝ) ^ 4 ≤ 1 / 2 := by norm_num
      calc (2 : ℝ) ^ (n + 3) * (2 * u) ^ (ℓ - 1)
          ≤ (2 : ℝ) ^ (n + 3) * (13 / 16 : ℝ) ^ (ℓ - 1) := by gcongr
        _ ≤ (2 : ℝ) ^ (n + 3) * (13 / 16 : ℝ) ^ (4 * (n + 3)) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
        _ = (2 : ℝ) ^ (n + 3) * ((13 / 16 : ℝ) ^ 4) ^ (n + 3) := by rw [pow_mul]
        _ ≤ (2 : ℝ) ^ (n + 3) * (1 / 2 : ℝ) ^ (n + 3) := by gcongr
        _ = (2 * (1 / 2 : ℝ)) ^ (n + 3) := by rw [← mul_pow]
        _ = 1 := by norm_num
  have hsplit_pow : (2 : ℝ) ^ n * u ^ (ℓ - 1) =
      ((2 : ℝ) ^ (n + 3) * (2 * u) ^ (ℓ - 1)) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ℓ) := by
    rw [show (1 / 2 : ℝ) ^ ℓ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (ℓ - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    calc (2 : ℝ) ^ n * u ^ (ℓ - 1)
        = ((2 : ℝ) ^ n * u ^ (ℓ - 1)) *
            (((2 : ℝ) ^ 3 * (1 / 4 : ℝ) * (1 / 2 : ℝ)) *
              ((2 : ℝ) * (1 / 2 : ℝ)) ^ (ℓ - 1)) := by
          rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow]; ring
      _ = ((2 : ℝ) ^ (n + 3) * (2 * u) ^ (ℓ - 1)) *
            ((1 / 4 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (ℓ - 1))) := by
          rw [pow_add, mul_pow, mul_pow]; ring
  have h1m4_pow : (1 / 2 : ℝ) ^ ℓ ≤ (1 - 4 * η) ^ ℓ := pow_le_pow_left₀ (by norm_num) h1m4.le _
  rw [hsplit_pow]
  calc ((2 : ℝ) ^ (n + 3) * (2 * u) ^ (ℓ - 1)) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ℓ)
      ≤ 1 * ((1 / 4 : ℝ) * (1 - 4 * η) ^ ℓ) := by gcongr
    _ = (1 / 4 : ℝ) * (1 - 4 * η) ^ ℓ := one_mul _

end Papers.arxiv_2510_14347
