module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhao, "Proof of Existence of Integers
   Excluding Two Residue Values in a Specific Range", arXiv:2501.15707v1,
   https://arxiv.org/abs/2501.15707v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.MertensProduct

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Generalized Strict-Cutoff Mertens Products and the Two-Residue Exclusion Constant

This module develops generalized strict-cutoff Mertens Euler products
`P_b^<(x) = ∏_{b < p < x} (1 - b / p)` for real parameters `b`, specializes to the two-residue
exclusion product `P(x) = ∏_{2 < p < x} (1 - 2 / p)`, establishes the asymptotic law
`P(x) = C₂ (log x)^{-2} (1 + O(1 / log x))`, relates `C₂` to the twin-prime product constant,
and disproves the closed-form formula for `C₂` stated in the source paper.

## Main declarations

- **Generalized strict-cutoff Mertens products**:
  - `Papers.arxiv_2501_15707.strictMertensProd`, `Papers.arxiv_2501_15707.strictMertensProd_def`,
    `Papers.arxiv_2501_15707.strictMertensProd_apply`,
    `Papers.arxiv_2501_15707.mem_strictMertensProd_finset_iff`
  - `Papers.arxiv_2501_15707.strictMertensProd_of_le_two`,
    `Papers.arxiv_2501_15707.strictMertensProd_zero_left`,
    `Papers.arxiv_2501_15707.strictMertensProd_pos`,
    `Papers.arxiv_2501_15707.strictMertensProd_ne_zero`,
    `Papers.arxiv_2501_15707.strictMertensProd_le_one`,
    `Papers.arxiv_2501_15707.strictMertensProd_antitone`
  - `Papers.arxiv_2501_15707.strictMertensProd_eq_mertensGenProd_of_forall_ne`,
    `Papers.arxiv_2501_15707.strictMertensProd_eq_mertensGenProd_sq_prime`
  - `Papers.arxiv_2501_15707.exists_abs_strictMertensProd_mul_rpow_log_sub_le`,
    `Papers.arxiv_2501_15707.tendsto_strictMertensProd_mul_rpow_log`,
    `Papers.arxiv_2501_15707.strictMertensProd_asymptotic`
- **Two-residue Euler product `P(x)` and asymptotic law**:
  - `Papers.arxiv_2501_15707.twoResidueProd`, `Papers.arxiv_2501_15707.twoResidueProd_def`,
    `Papers.arxiv_2501_15707.twoResidueProd_apply`,
    `Papers.arxiv_2501_15707.twoResidueProd_of_le_three`,
    `Papers.arxiv_2501_15707.twoResidueProd_pos`, `Papers.arxiv_2501_15707.twoResidueProd_ne_zero`,
    `Papers.arxiv_2501_15707.twoResidueProd_le_one`,
    `Papers.arxiv_2501_15707.twoResidueProd_antitone`
  - `Papers.arxiv_2501_15707.twoResidueProd_three`, `Papers.arxiv_2501_15707.twoResidueProd_four`,
    `Papers.arxiv_2501_15707.twoResidueProd_six`,
    `Papers.arxiv_2501_15707.twoResidueProd_sq_prime_eq_mertensGenProd`
  - `Papers.arxiv_2501_15707.twoResidueConst`, `Papers.arxiv_2501_15707.twoResidueConst_def`,
    `Papers.arxiv_2501_15707.twoResidueConst_pos`,
    `Papers.arxiv_2501_15707.twoResidueConst_ne_zero`
  - `Papers.arxiv_2501_15707.exists_abs_twoResidueProd_mul_log_sq_sub_le`,
    `Papers.arxiv_2501_15707.tendsto_twoResidueProd_mul_log_sq`,
    `Papers.arxiv_2501_15707.twoResidueProd_asymptotic`,
    `Papers.arxiv_2501_15707.exists_twoResidueConst_asymptotic`
- **Constant analysis, twin-prime product identity, and claimed-constant refutation**:
  - `Papers.arxiv_2501_15707.primeRecipSqSum`, `Papers.arxiv_2501_15707.primeRecipSqSum_def`,
    `Papers.arxiv_2501_15707.primeRecipSqSum_pos`
  - `Papers.arxiv_2501_15707.claimedTwoResidueConst`,
    `Papers.arxiv_2501_15707.claimedTwoResidueConst_def`,
    `Papers.arxiv_2501_15707.claimedTwoResidueConst_pos`
  - `Papers.arxiv_2501_15707.twoResidueCubicTail`,
    `Papers.arxiv_2501_15707.twoResidueCubicTail_def`,
    `Papers.arxiv_2501_15707.twoResidueCubicTail_of_prime_of_two_lt`,
    `Papers.arxiv_2501_15707.twoResidueCubicTail_of_not_prime`,
    `Papers.arxiv_2501_15707.twoResidueCubicTail_of_le_two`,
    `Papers.arxiv_2501_15707.twoResidueCubicTail_zero`,
    `Papers.arxiv_2501_15707.twoResidueCubicTail_one`,
    `Papers.arxiv_2501_15707.twoResidueCubicTail_two`,
    `Papers.arxiv_2501_15707.twoResidueCubicTail_nonneg`,
    `Papers.arxiv_2501_15707.twoResidueCubicTail_three_pos`,
    `Papers.arxiv_2501_15707.summable_twoResidueCubicTail`,
    `Papers.arxiv_2501_15707.tsum_twoResidueCubicTail_pos`
  - `Papers.arxiv_2501_15707.twoResidueConst_eq_exp_sub_tail`
  - `Papers.arxiv_2501_15707.twinPrimeProdFactor`,
    `Papers.arxiv_2501_15707.twinPrimeProdFactor_def`,
    `Papers.arxiv_2501_15707.twinPrimeProdFactor_of_prime_of_two_lt`,
    `Papers.arxiv_2501_15707.twinPrimeProdFactor_of_not_prime`,
    `Papers.arxiv_2501_15707.twinPrimeProdFactor_of_le_two`,
    `Papers.arxiv_2501_15707.twinPrimeProdFactor_pos`,
    `Papers.arxiv_2501_15707.twoResidueConst_eq_four_exp_neg_two_gamma_mul_tprod`
  - `Papers.arxiv_2501_15707.twoResidueConst_lt_claimedTwoResidueConst`,
    `Papers.arxiv_2501_15707.not_tendsto_twoResidueProd_mul_log_sq_claimedConst`,
    `Papers.arxiv_2501_15707.not_twoResidueProd_asymptotic_claimedConst`

## Source correspondence

Formalizes Section 1 and the generalized-parameter remark of
`main.tex` (arXiv:2501.15707):
- Lines 28–44: `Papers.arxiv_2501_15707.twoResidueProd`, `Papers.arxiv_2501_15707.twoResidueConst`,
  `Papers.arxiv_2501_15707.exists_abs_twoResidueProd_mul_log_sq_sub_le`,
  `Papers.arxiv_2501_15707.tendsto_twoResidueProd_mul_log_sq`,
  `Papers.arxiv_2501_15707.twoResidueProd_asymptotic`,
  `Papers.arxiv_2501_15707.exists_twoResidueConst_asymptotic`.
- Lines 46–184 (constant analysis and `p = 2` exclusion):
  `Papers.arxiv_2501_15707.primeRecipSqSum`, `Papers.arxiv_2501_15707.claimedTwoResidueConst`,
  `Papers.arxiv_2501_15707.twoResidueCubicTail`,
  `Papers.arxiv_2501_15707.twoResidueConst_eq_exp_sub_tail`,
  `Papers.arxiv_2501_15707.twoResidueConst_eq_four_exp_neg_two_gamma_mul_tprod`.
- Lines 485–486 (extension to general `1 - c / p`):
  `Papers.arxiv_2501_15707.strictMertensProd`,
  `Papers.arxiv_2501_15707.exists_abs_strictMertensProd_mul_rpow_log_sub_le`,
  `Papers.arxiv_2501_15707.tendsto_strictMertensProd_mul_rpow_log`,
  `Papers.arxiv_2501_15707.strictMertensProd_asymptotic`.
-/

@[expose] public section

open Asymptotics Filter Finset EulerProduct
open scoped Topology

namespace Papers.arxiv_2501_15707

/-! ### Generalized Strict-Cutoff Mertens Products -/

section StrictMertensProd

/-- The generalized strict-cutoff Mertens Euler product
$\prod_{p < x,\, p\text{ prime},\, b < p} (1 - b / p)$ for real parameters $b, x \in \mathbb{R}$. -/
noncomputable def strictMertensProd (b x : ℝ) : ℝ :=
  ∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ b < (p : ℝ)), (1 - b / (p : ℝ))

/-- Function-level defining equation for `Papers.arxiv_2501_15707.strictMertensProd`. -/
lemma strictMertensProd_def :
    strictMertensProd = fun b x : ℝ ↦
      ∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ b < (p : ℝ)), (1 - b / (p : ℝ)) := rfl

/-- Evaluation of `Papers.arxiv_2501_15707.strictMertensProd` as a finite product over
`Nat.primesBelow ⌈x⌉₊` filtered by `b < (p : ℝ)`. -/
@[simp, grind =]
lemma strictMertensProd_apply (b x : ℝ) :
    strictMertensProd b x =
      ∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ b < (p : ℝ)), (1 - b / (p : ℝ)) := rfl

/-- Membership characterization for the index finset of
`Papers.arxiv_2501_15707.strictMertensProd`. -/
lemma mem_strictMertensProd_finset_iff {b x : ℝ} {p : ℕ} :
    p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun q : ℕ ↦ b < (q : ℝ)) ↔
      p.Prime ∧ b < (p : ℝ) ∧ (p : ℝ) < x := by
  simp only [mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

/-- For every $x \le 2$, no prime satisfies $p < x$, so `strictMertensProd b x = 1`. -/
theorem strictMertensProd_of_le_two (b : ℝ) {x : ℝ} (hx : x ≤ 2) :
    strictMertensProd b x = 1 := by
  rw [strictMertensProd_apply]
  refine prod_eq_one fun p hp ↦ False.elim ?_
  rcases mem_strictMertensProd_finset_iff.mp hp with ⟨hp_prime, _, hpx⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  linarith

/-- At $b = 0$, every Euler factor equals $1$, so `strictMertensProd 0 x = 1` for all
$x \in \mathbb{R}$. -/
theorem strictMertensProd_zero_left (x : ℝ) : strictMertensProd 0 x = 1 := by
  rw [strictMertensProd_apply]
  exact prod_eq_one fun _ _ ↦ by simp only [zero_div, sub_zero]

/-- For all $b, x \in \mathbb{R}$, `strictMertensProd b x` is strictly positive. -/
theorem strictMertensProd_pos (b x : ℝ) : 0 < strictMertensProd b x := by
  rw [strictMertensProd_apply]
  refine prod_pos fun p hp ↦ ?_
  rcases mem_strictMertensProd_finset_iff.mp hp with ⟨hp_prime, hbp, _⟩
  have hu : b / (p : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hp_prime.pos)).mpr hbp
  linarith

/-- For all $b, x \in \mathbb{R}$, `strictMertensProd b x` is nonzero. -/
theorem strictMertensProd_ne_zero (b x : ℝ) : strictMertensProd b x ≠ 0 :=
  (strictMertensProd_pos b x).ne'

/-- When $b \ge 0$, every factor in `strictMertensProd b x` lies in $(0, 1]$, so
`strictMertensProd b x ≤ 1`. -/
theorem strictMertensProd_le_one {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    strictMertensProd b x ≤ 1 := by
  rw [strictMertensProd_apply]
  refine prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
  · rcases mem_strictMertensProd_finset_iff.mp hp with ⟨hp_prime, hbp, _⟩
    have hu : b / (p : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hp_prime.pos)).mpr hbp
    linarith
  · have hu_nn : 0 ≤ b / (p : ℝ) := div_nonneg hb (Nat.cast_nonneg p)
    linarith

/-- When $b \ge 0$, `strictMertensProd b` is antitone on $\mathbb{R}$. -/
theorem strictMertensProd_antitone {b : ℝ} (hb : 0 ≤ b) : Antitone (strictMertensProd b) := by
  intro x y hxy
  let sx := (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ b < (p : ℝ))
  let sy := (Nat.primesBelow ⌈y⌉₊).filter (fun p : ℕ ↦ b < (p : ℝ))
  have hsub : sx ⊆ sy := fun p hp ↦ by
    rcases mem_strictMertensProd_finset_iff.mp hp with ⟨hp_prime, hbp, hpx⟩
    exact mem_strictMertensProd_finset_iff.mpr ⟨hp_prime, hbp, hpx.trans_le hxy⟩
  rw [strictMertensProd_apply, strictMertensProd_apply]
  change ∏ p ∈ sy, (1 - b / (p : ℝ)) ≤ ∏ p ∈ sx, (1 - b / (p : ℝ))
  rw [← prod_sdiff hsub]
  have htail_le : ∏ p ∈ sy \ sx, (1 - b / (p : ℝ)) ≤ 1 := by
    refine prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · rcases mem_strictMertensProd_finset_iff.mp (mem_sdiff.mp hp).1 with ⟨hp_prime, hbp, _⟩
      have hu : b / (p : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hp_prime.pos)).mpr hbp
      linarith
    · have hu_nn : 0 ≤ b / (p : ℝ) := div_nonneg hb (Nat.cast_nonneg p)
      linarith
  have hsx_pos : 0 < ∏ p ∈ sx, (1 - b / (p : ℝ)) := by
    simpa only [sx, strictMertensProd_apply] using strictMertensProd_pos b x
  calc (∏ p ∈ sy \ sx, (1 - b / (p : ℝ))) * ∏ p ∈ sx, (1 - b / (p : ℝ))
      ≤ 1 * ∏ p ∈ sx, (1 - b / (p : ℝ)) := mul_le_mul_of_nonneg_right htail_le hsx_pos.le
    _ = ∏ p ∈ sx, (1 - b / (p : ℝ)) := one_mul _

private lemma mem_mertensGenProd_finset_iff {b x : ℝ} {p : ℕ} :
    p ∈ (Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ b < (q : ℝ)) ↔
      p.Prime ∧ b < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, hp_fl⟩, hp_prime, hbp⟩
    rcases le_or_gt 0 x with hx0 | hx0
    · exact ⟨hp_prime, hbp, (Nat.le_floor_iff hx0).mp hp_fl⟩
    · rw [Nat.floor_of_nonpos hx0.le] at hp_fl
      have hp1 : 1 ≤ p := hp_prime.one_le
      omega
  · rintro ⟨hp_prime, hbp, hpx⟩
    have hx0 : 0 ≤ x := (Nat.cast_nonneg p).trans hpx
    exact ⟨⟨hp_prime.one_le, (Nat.le_floor_iff hx0).mpr hpx⟩, hp_prime, hbp⟩

/-- Whenever no prime $p > b$ equals $x$, `strictMertensProd b x` coincides with the floor-cutoff
Mertens product `mertensGenProd b x`. -/
theorem strictMertensProd_eq_mertensGenProd_of_forall_ne {b x : ℝ}
    (hx : ∀ p : ℕ, p.Prime → b < (p : ℝ) → (p : ℝ) ≠ x) :
    strictMertensProd b x = mertensGenProd b x := by
  rw [strictMertensProd_apply, mertensGenProd_apply]
  congr 1
  ext p
  rw [mem_strictMertensProd_finset_iff, mem_mertensGenProd_finset_iff]
  exact ⟨fun ⟨hp, hbp, hlt⟩ ↦ ⟨hp, hbp, hlt.le⟩,
    fun ⟨hp, hbp, hle⟩ ↦ ⟨hp, hbp, lt_of_le_of_ne hle (hx p hp hbp)⟩⟩

/-- At the square `(q : ℝ) ^ 2` of any prime `q`, `strictMertensProd b ((q : ℝ) ^ 2)` equals
`mertensGenProd b ((q : ℝ) ^ 2)`. -/
theorem strictMertensProd_eq_mertensGenProd_sq_prime (b : ℝ) {q : ℕ} (hq : q.Prime) :
    strictMertensProd b ((q : ℝ) ^ 2) = mertensGenProd b ((q : ℝ) ^ 2) := by
  refine strictMertensProd_eq_mertensGenProd_of_forall_ne fun p hp _ heq ↦ ?_
  have hp_sq : p = q ^ 2 := by exact_mod_cast heq
  have hdvd : q ∣ p := hp_sq ▸ dvd_pow_self q two_ne_zero
  rcases hp.eq_one_or_self_of_dvd q hdvd with hq1 | hqp
  · exact hq.ne_one hq1
  · have hq2 : 2 ≤ q := hq.two_le
    nlinarith [hqp, hp_sq]

private lemma rpow_log_add_one_div_self_le {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 2 ≤ x) :
    (Real.log x) ^ (b + 1) / x ≤ (Nat.factorial ⌈b + 1⌉₊ : ℝ) := by
  set k : ℕ := ⌈b + 1⌉₊
  have hk_ge : b + 1 ≤ (k : ℝ) := Nat.le_ceil (b + 1)
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hk_fac_ge_one : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rcases le_or_gt (Real.log x) 1 with hlog1 | hlog1
  · have hrpow_le : (Real.log x) ^ (b + 1) ≤ 1 :=
      Real.rpow_le_one hlog_pos.le hlog1 (by linarith)
    calc (Real.log x) ^ (b + 1) / x
        ≤ 1 / 2 := div_le_div₀ zero_le_one hrpow_le zero_lt_two hx
      _ ≤ 1 := by norm_num
      _ ≤ (Nat.factorial k : ℝ) := hk_fac_ge_one
  · have hrpow_le : (Real.log x) ^ (b + 1) ≤ (Real.log x) ^ k := by
      rw [← Real.rpow_natCast (Real.log x) k]
      exact Real.rpow_le_rpow_of_exponent_le hlog1.le hk_ge
    have hexp : (Real.log x) ^ k / (Nat.factorial k : ℝ) ≤ x := by
      simpa only [Real.exp_log hx_pos] using
        Real.pow_div_factorial_le_exp (Real.log x) hlog_pos.le k
    have hmul : (Real.log x) ^ k ≤ (Nat.factorial k : ℝ) * x := by
      have hk_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
      exact (div_le_iff₀ hk_pos).mp hexp |>.trans_eq (mul_comm x (Nat.factorial k : ℝ))
    exact (div_le_iff₀ hx_pos).mpr (hrpow_le.trans hmul)

/-- **Quantitative generalized strict-cutoff Mertens third theorem**: for every $b > 0$, there
exists $C > 0$ such that for all $x \ge 2$,
`|strictMertensProd b x * (log x) ^ b - (mertensGenConst b) ^ b| ≤ C / log x`. -/
theorem exists_abs_strictMertensProd_mul_rpow_log_sub_le {b : ℝ} (hb : 0 < b) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |strictMertensProd b x * (Real.log x) ^ b - (mertensGenConst b) ^ b| ≤
        C / Real.log x := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_mertensGenProd_mul_rpow_log_sub_le hb
  set K : ℝ := b * (Nat.factorial ⌈b + 1⌉₊ : ℝ)
  have hK_pos : 0 < K := by positivity
  refine ⟨C₀ + K, by positivity, fun x hx2 ↦ ?_⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hhit : ∃ p : ℕ, p.Prime ∧ b < (p : ℝ) ∧ (p : ℝ) = x
  · obtain ⟨p, hp_prime, hbp, hpx⟩ := hhit
    let sx := (Nat.primesBelow ⌈x⌉₊).filter (fun q : ℕ ↦ b < (q : ℝ))
    let sy := (Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ b < (q : ℝ))
    have hsy_eq : sy = insert p sx := by
      ext q
      rw [mem_insert, mem_strictMertensProd_finset_iff, mem_mertensGenProd_finset_iff]
      constructor
      · rintro ⟨hq_prime, hbq, hqx⟩
        rcases eq_or_lt_of_le hqx with hq_eq | hq_lt
        · left
          exact_mod_cast hq_eq.trans hpx.symm
        · exact Or.inr ⟨hq_prime, hbq, hq_lt⟩
      · rintro (rfl | ⟨hq_prime, hbq, hq_lt⟩)
        · exact ⟨hp_prime, hbp, hpx.le⟩
        · exact ⟨hq_prime, hbq, hq_lt.le⟩
    have hp_not_mem : p ∉ sx := fun hmem ↦ by
      rcases mem_strictMertensProd_finset_iff.mp hmem with ⟨_, _, hlt⟩
      linarith
    have hmert_eq : mertensGenProd b x = (1 - b / x) * strictMertensProd b x := by
      rw [mertensGenProd_apply, strictMertensProd_apply]
      change ∏ q ∈ sy, (1 - b / (q : ℝ)) = (1 - b / x) * ∏ q ∈ sx, (1 - b / (q : ℝ))
      rw [hsy_eq, prod_insert hp_not_mem, hpx]
    have hdiff_eq :
        strictMertensProd b x * (Real.log x) ^ b - (mertensGenConst b) ^ b =
          (b / x * strictMertensProd b x * (Real.log x) ^ b) +
            (mertensGenProd b x * (Real.log x) ^ b - (mertensGenConst b) ^ b) := by
      rw [hmert_eq]
      ring
    have hx_pos : 0 < x := by linarith
    have hterm1 : |b / x * strictMertensProd b x * (Real.log x) ^ b| ≤ K / Real.log x := by
      have hnn : 0 ≤ b / x * strictMertensProd b x * (Real.log x) ^ b :=
        mul_nonneg (mul_nonneg (div_nonneg hb.le hx_pos.le) (strictMertensProd_pos b x).le)
          (Real.rpow_nonneg hlog_pos.le b)
      rw [abs_of_nonneg hnn]
      have hprod_le : strictMertensProd b x ≤ 1 := strictMertensProd_le_one hb.le x
      have hrpow_eq : (Real.log x) ^ b * Real.log x = (Real.log x) ^ (b + 1) := by
        simpa only [Real.rpow_one] using (Real.rpow_add hlog_pos b 1).symm
      calc b / x * strictMertensProd b x * (Real.log x) ^ b
          ≤ b / x * 1 * (Real.log x) ^ b := by gcongr
        _ = b * ((Real.log x) ^ (b + 1) / x) / Real.log x := by
            have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
            field_simp
            exact hrpow_eq
        _ ≤ b * (Nat.factorial ⌈b + 1⌉₊ : ℝ) / Real.log x := by
            gcongr
            exact rpow_log_add_one_div_self_le hb hx2
        _ = K / Real.log x := rfl
    calc |strictMertensProd b x * (Real.log x) ^ b - (mertensGenConst b) ^ b|
        ≤ |b / x * strictMertensProd b x * (Real.log x) ^ b| +
            |mertensGenProd b x * (Real.log x) ^ b - (mertensGenConst b) ^ b| := by
          rw [hdiff_eq]
          exact abs_add_le _ _
      _ ≤ K / Real.log x + C₀ / Real.log x := add_le_add hterm1 (hC₀ x hx2)
      _ = (C₀ + K) / Real.log x := by ring
  · push Not at hhit
    rw [strictMertensProd_eq_mertensGenProd_of_forall_ne hhit]
    calc |mertensGenProd b x * (Real.log x) ^ b - (mertensGenConst b) ^ b|
        ≤ C₀ / Real.log x := hC₀ x hx2
      _ ≤ (C₀ + K) / Real.log x :=
          div_le_div_of_nonneg_right (by linarith) hlog_pos.le

/-- **Generalized strict-cutoff Mertens third theorem (limit form)**: for every $b > 0$,
`strictMertensProd b x * (log x) ^ b` converges to `(mertensGenConst b) ^ b` as $x \to \infty$. -/
theorem tendsto_strictMertensProd_mul_rpow_log {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ strictMertensProd b x * (Real.log x) ^ b)
      atTop (𝓝 ((mertensGenConst b) ^ b)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_strictMertensProd_mul_rpow_log_sub_le hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_tend : Tendsto (fun x : ℝ ↦ C / Real.log x) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := C)).div_atTop Real.tendsto_log_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_tend
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs]
  exact hC x hx

private lemma strictMertensProd_asymptotic_of_ge_two {b : ℝ} (hb : 0 < b) :
    ∃ err : ℝ → ℝ,
      (err =O[atTop] fun x : ℝ ↦ 1 / Real.log x) ∧
        ∀ x : ℝ, 2 ≤ x →
          strictMertensProd b x =
            (mertensGenConst b) ^ b * (1 / (Real.log x) ^ b) * (1 + err x) := by
  obtain ⟨C, _, hC⟩ := exists_abs_strictMertensProd_mul_rpow_log_sub_le hb
  set L : ℝ := (mertensGenConst b) ^ b
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (mertensGenConst_pos b) b
  let err : ℝ → ℝ := fun x ↦ strictMertensProd b x * (Real.log x) ^ b / L - 1
  refine ⟨err, ?_, fun x hx2 ↦ ?_⟩
  · refine IsBigO.of_bound (C / L) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hnorm_err : ‖err x‖ = |strictMertensProd b x * (Real.log x) ^ b - L| / L := by
      have herr_eq : err x = (strictMertensProd b x * (Real.log x) ^ b - L) / L := by
        have hL_ne : L ≠ 0 := hL_pos.ne'
        dsimp only [err]
        field_simp
      rw [Real.norm_eq_abs, herr_eq, abs_div, abs_of_pos hL_pos]
    have hnorm_inv : ‖(1 : ℝ) / Real.log x‖ = 1 / Real.log x := by
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlog_pos)]
    rw [hnorm_err, hnorm_inv]
    calc |strictMertensProd b x * (Real.log x) ^ b - L| / L
        ≤ (C / Real.log x) / L := div_le_div_of_nonneg_right (hC x hx2) hL_pos.le
      _ = (C / L) * (1 / Real.log x) := by ring
  · have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hrpow_ne : (Real.log x) ^ b ≠ 0 := (Real.rpow_pos_of_pos hlog_pos b).ne'
    have hL_ne : L ≠ 0 := hL_pos.ne'
    dsimp only [err]
    field_simp
    ring

/-- **Generalized strict-cutoff Mertens third theorem (multiplicative asymptotic form)**: for every
$b > 0$, `strictMertensProd b x = (mertensGenConst b) ^ b * (1 / (log x) ^ b) * (1 + err x)`
eventually as $x \to \infty$, with `err =O[atTop] (fun x ↦ 1 / log x)`. -/
theorem strictMertensProd_asymptotic {b : ℝ} (hb : 0 < b) :
    ∃ err : ℝ → ℝ,
      (err =O[atTop] fun x : ℝ ↦ 1 / Real.log x) ∧
        ∀ᶠ x : ℝ in atTop,
          strictMertensProd b x =
            (mertensGenConst b) ^ b * (1 / (Real.log x) ^ b) * (1 + err x) := by
  obtain ⟨err, herr, heq⟩ := strictMertensProd_asymptotic_of_ge_two hb
  exact ⟨err, herr, (eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ heq x hx⟩

end StrictMertensProd

/-! ### Two-Residue Exclusion Product `P(x)` and Asymptotic Law -/

section TwoResidueProd

/-- The two-residue exclusion Euler product $P(x) = \prod_{2 < p < x} (1 - 2 / p)$. -/
noncomputable def twoResidueProd (x : ℝ) : ℝ :=
  strictMertensProd 2 x

/-- Function-level defining equation for `Papers.arxiv_2501_15707.twoResidueProd`. -/
lemma twoResidueProd_def : twoResidueProd = fun x : ℝ ↦ strictMertensProd 2 x := rfl

/-- Evaluation of `Papers.arxiv_2501_15707.twoResidueProd` in terms of
`Papers.arxiv_2501_15707.strictMertensProd`. -/
lemma twoResidueProd_apply (x : ℝ) : twoResidueProd x = strictMertensProd 2 x := rfl

/-- For every $x \le 3$, no prime exceeds $2$ and lies strictly below $x$, so
`twoResidueProd x = 1`. -/
theorem twoResidueProd_of_le_three {x : ℝ} (hx : x ≤ 3) : twoResidueProd x = 1 := by
  rw [twoResidueProd_apply, strictMertensProd_apply]
  refine prod_eq_one fun p hp ↦ False.elim ?_
  rcases mem_strictMertensProd_finset_iff.mp hp with ⟨hp_prime, h2p, hpx⟩
  have hp_gt : 2 < p := by exact_mod_cast h2p
  have hp3 : 3 ≤ p := by omega
  have hp3_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  linarith

/-- For all $x \in \mathbb{R}$, `twoResidueProd x` is strictly positive. -/
theorem twoResidueProd_pos (x : ℝ) : 0 < twoResidueProd x :=
  strictMertensProd_pos 2 x

/-- For all $x \in \mathbb{R}$, `twoResidueProd x` is nonzero. -/
theorem twoResidueProd_ne_zero (x : ℝ) : twoResidueProd x ≠ 0 :=
  (twoResidueProd_pos x).ne'

/-- For all $x \in \mathbb{R}$, `twoResidueProd x ≤ 1`. -/
theorem twoResidueProd_le_one (x : ℝ) : twoResidueProd x ≤ 1 :=
  strictMertensProd_le_one zero_le_two x

/-- `Papers.arxiv_2501_15707.twoResidueProd` is antitone on $\mathbb{R}$. -/
theorem twoResidueProd_antitone : Antitone twoResidueProd :=
  strictMertensProd_antitone zero_le_two

/-- Concrete witness at $x = 3$: `twoResidueProd 3 = 1`. -/
theorem twoResidueProd_three : twoResidueProd 3 = 1 :=
  twoResidueProd_of_le_three le_rfl

private lemma nat_filter_two_lt_eq (N : ℕ) :
    (Nat.primesBelow N).filter (fun p : ℕ ↦ (2 : ℝ) < (p : ℝ)) =
      (Nat.primesBelow N).filter (fun p : ℕ ↦ 2 < p) :=
  filter_congr fun _ _ ↦ by exact_mod_cast Iff.rfl

/-- Concrete witness at $x = 4$: `twoResidueProd 4 = 1 - 2 / 3 = 1 / 3`. -/
theorem twoResidueProd_four : twoResidueProd 4 = 1 / 3 := by
  have hceil : ⌈(4 : ℝ)⌉₊ = 4 := by norm_num
  have hset : (Nat.primesBelow 4).filter (fun p : ℕ ↦ 2 < p) = {3} := by decide
  rw [twoResidueProd_apply, strictMertensProd_apply, hceil, nat_filter_two_lt_eq, hset,
    prod_singleton]
  norm_num

/-- Concrete witness at $x = 6$: `twoResidueProd 6 = (1 - 2 / 3)(1 - 2 / 5) = 1 / 5`. -/
theorem twoResidueProd_six : twoResidueProd 6 = 1 / 5 := by
  have hceil : ⌈(6 : ℝ)⌉₊ = 6 := by norm_num
  have hset : (Nat.primesBelow 6).filter (fun p : ℕ ↦ 2 < p) = {3, 5} := by decide
  rw [twoResidueProd_apply, strictMertensProd_apply, hceil, nat_filter_two_lt_eq, hset,
    prod_pair (by decide)]
  norm_num

/-- At the square `(q : ℝ) ^ 2` of any prime `q`, `twoResidueProd ((q : ℝ) ^ 2)` equals
`mertensGenProd 2 ((q : ℝ) ^ 2)`. -/
theorem twoResidueProd_sq_prime_eq_mertensGenProd {q : ℕ} (hq : q.Prime) :
    twoResidueProd ((q : ℝ) ^ 2) = mertensGenProd 2 ((q : ℝ) ^ 2) :=
  strictMertensProd_eq_mertensGenProd_sq_prime 2 hq

/-- The true asymptotic constant $C_2 = c(2)^2$ in `P(x) ~ C₂ / (log x)^2`. -/
noncomputable def twoResidueConst : ℝ :=
  (mertensGenConst 2) ^ 2

/-- Defining equation for `Papers.arxiv_2501_15707.twoResidueConst`. -/
lemma twoResidueConst_def : twoResidueConst = (mertensGenConst 2) ^ 2 := rfl

/-- `Papers.arxiv_2501_15707.twoResidueConst` is strictly positive. -/
theorem twoResidueConst_pos : 0 < twoResidueConst :=
  sq_pos_of_pos (mertensGenConst_pos 2)

/-- `Papers.arxiv_2501_15707.twoResidueConst` is nonzero. -/
theorem twoResidueConst_ne_zero : twoResidueConst ≠ 0 :=
  twoResidueConst_pos.ne'

/-- **Quantitative two-residue Mertens asymptotic**: there exists $C > 0$ such that for all
$x \ge 3$, `|twoResidueProd x * (log x) ^ 2 - twoResidueConst| ≤ C / log x`. -/
theorem exists_abs_twoResidueProd_mul_log_sq_sub_le :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x →
      |twoResidueProd x * (Real.log x) ^ 2 - twoResidueConst| ≤ C / Real.log x := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_strictMertensProd_mul_rpow_log_sub_le (by norm_num : (0 : ℝ) < 2)
  refine ⟨C, hC_pos, fun x hx3 ↦ ?_⟩
  have hx2 : 2 ≤ x := by linarith
  have h := hC x hx2
  simpa only [twoResidueProd_apply, twoResidueConst_def, Real.rpow_two] using h

/-- **Limit form of the two-residue Mertens asymptotic**:
`twoResidueProd x * (log x) ^ 2` converges to `twoResidueConst` as $x \to \infty$. -/
theorem tendsto_twoResidueProd_mul_log_sq :
    Tendsto (fun x : ℝ ↦ twoResidueProd x * (Real.log x) ^ 2)
      atTop (𝓝 twoResidueConst) := by
  have h := tendsto_strictMertensProd_mul_rpow_log (by norm_num : (0 : ℝ) < 2)
  simpa only [twoResidueProd_apply, twoResidueConst_def, Real.rpow_two] using h

/-- **Multiplicative asymptotic form for `twoResidueProd`**:
`twoResidueProd x = twoResidueConst * (1 / (log x) ^ 2) * (1 + err x)` eventually as
$x \to \infty$, with `err =O[atTop] (fun x ↦ 1 / log x)`. -/
theorem twoResidueProd_asymptotic :
    ∃ err : ℝ → ℝ,
      (err =O[atTop] fun x : ℝ ↦ 1 / Real.log x) ∧
        ∀ᶠ x : ℝ in atTop,
          twoResidueProd x = twoResidueConst * (1 / (Real.log x) ^ 2) * (1 + err x) := by
  obtain ⟨err, herr, heq⟩ := strictMertensProd_asymptotic (by norm_num : (0 : ℝ) < 2)
  refine ⟨err, herr, heq.mono fun x hx ↦ ?_⟩
  simpa only [twoResidueProd_apply, twoResidueConst_def, Real.rpow_two] using hx

/-- **Existence of the positive two-residue asymptotic constant**: there exist $C_2 > 0$ and
`err =O[atTop] (fun x ↦ 1 / log x)` such that
`twoResidueProd x = C₂ * (1 / (log x) ^ 2) * (1 + err x)` eventually as $x \to \infty$. -/
theorem exists_twoResidueConst_asymptotic :
    ∃ C₂ > 0, ∃ err : ℝ → ℝ,
      (err =O[atTop] fun x : ℝ ↦ 1 / Real.log x) ∧
        ∀ᶠ x : ℝ in atTop,
          twoResidueProd x = C₂ * (1 / (Real.log x) ^ 2) * (1 + err x) :=
  ⟨twoResidueConst, twoResidueConst_pos, twoResidueProd_asymptotic⟩

end TwoResidueProd

/-! ### Constant Analysis, Twin-Prime Product Identity, and Erratum Refutation -/

section ConstantAnalysis

/-- The prime reciprocal-square sum $S = \sum_{p} 1 / p^2$ over all primes $p$. -/
noncomputable def primeRecipSqSum : ℝ :=
  ∑' p : ℕ, if p.Prime then 1 / (p : ℝ) ^ 2 else 0

/-- Defining equation for `Papers.arxiv_2501_15707.primeRecipSqSum`. -/
lemma primeRecipSqSum_def :
    primeRecipSqSum = ∑' p : ℕ, if p.Prime then 1 / (p : ℝ) ^ 2 else 0 := rfl

/-- `Papers.arxiv_2501_15707.primeRecipSqSum` is strictly positive. -/
theorem primeRecipSqSum_pos : 0 < primeRecipSqSum := by
  rw [primeRecipSqSum_def]
  have hle := summable_prime_one_div_sq.sum_le_tsum ({2} : Finset ℕ)
    (fun _ _ ↦ by split_ifs <;> positivity)
  rw [sum_singleton, ite_eq_left Nat.prime_two] at hle
  linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ 2 by norm_num]

/-- The closed-form constant `exp(3 / 2 - 2 * (meisselMertensConstant + primeRecipSqSum))`
claimed in the source text for the asymptotic coefficient of `P(x)`. -/
noncomputable def claimedTwoResidueConst : ℝ :=
  Real.exp (3 / 2 - 2 * (meisselMertensConstant + primeRecipSqSum))

/-- Defining equation for `Papers.arxiv_2501_15707.claimedTwoResidueConst`. -/
lemma claimedTwoResidueConst_def :
    claimedTwoResidueConst =
      Real.exp (3 / 2 - 2 * (meisselMertensConstant + primeRecipSqSum)) := rfl

/-- `Papers.arxiv_2501_15707.claimedTwoResidueConst` is strictly positive. -/
theorem claimedTwoResidueConst_pos : 0 < claimedTwoResidueConst :=
  Real.exp_pos _

/-- The cubic-and-higher logarithmic Taylor tail at `p`:
`-\log(1 - 2 / p) - 2 / p - 2 / p^2` for odd primes `p > 2`, and `0` otherwise. -/
noncomputable def twoResidueCubicTail (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then -Real.log (1 - 2 / (p : ℝ)) - 2 / (p : ℝ) - 2 / (p : ℝ) ^ 2 else 0

/-- Defining equation for `Papers.arxiv_2501_15707.twoResidueCubicTail`. -/
lemma twoResidueCubicTail_def (p : ℕ) :
    twoResidueCubicTail p =
      if p.Prime ∧ 2 < p then -Real.log (1 - 2 / (p : ℝ)) - 2 / (p : ℝ) - 2 / (p : ℝ) ^ 2
      else 0 := rfl

/-- Evaluation of `Papers.arxiv_2501_15707.twoResidueCubicTail` at an odd prime `p > 2`. -/
@[simp, grind =]
lemma twoResidueCubicTail_of_prime_of_two_lt {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    twoResidueCubicTail p = -Real.log (1 - 2 / (p : ℝ)) - 2 / (p : ℝ) - 2 / (p : ℝ) ^ 2 :=
  ite_eq_left ⟨hp, hp2⟩

/-- Evaluation of `Papers.arxiv_2501_15707.twoResidueCubicTail` at a non-prime natural number. -/
@[simp, grind =]
lemma twoResidueCubicTail_of_not_prime {p : ℕ} (hp : ¬ p.Prime) :
    twoResidueCubicTail p = 0 :=
  ite_eq_right fun h ↦ hp h.1

/-- Evaluation of `Papers.arxiv_2501_15707.twoResidueCubicTail` for `p ≤ 2`. -/
@[simp, grind =]
lemma twoResidueCubicTail_of_le_two {p : ℕ} (hp : p ≤ 2) :
    twoResidueCubicTail p = 0 :=
  ite_eq_right fun h ↦ by omega

/-- `Papers.arxiv_2501_15707.twoResidueCubicTail` vanishes at `0`. -/
@[grind =]
lemma twoResidueCubicTail_zero : twoResidueCubicTail 0 = 0 :=
  twoResidueCubicTail_of_not_prime Nat.not_prime_zero

/-- `Papers.arxiv_2501_15707.twoResidueCubicTail` vanishes at `1`. -/
@[grind =]
lemma twoResidueCubicTail_one : twoResidueCubicTail 1 = 0 :=
  twoResidueCubicTail_of_not_prime Nat.not_prime_one

/-- `Papers.arxiv_2501_15707.twoResidueCubicTail` vanishes at `2`. -/
@[grind =]
lemma twoResidueCubicTail_two : twoResidueCubicTail 2 = 0 :=
  twoResidueCubicTail_of_le_two le_rfl

private lemma hasSum_neg_log_one_sub_cubic_tail {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun k : ℕ ↦ u ^ (k + 3) / ((k + 3 : ℕ) : ℝ)) (-Real.log (1 - u) - u - u ^ 2 / 2) := by
  have habs : |u| < 1 := by rwa [abs_of_nonneg hu0]
  have hfull := (hasSum_nat_add_iff' 3).mpr (Real.hasSum_pow_div_natCast habs)
  have hprefix : ∑ n ∈ range 3, u ^ n / (n : ℝ) = u + u ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hprefix] at hfull
  rwa [sub_add_eq_sub_sub] at hfull

private lemma neg_log_one_sub_cubic_tail_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < -Real.log (1 - u) - u - u ^ 2 / 2 := by
  have hsum := hasSum_neg_log_one_sub_cubic_tail hu0.le hu1
  have hle : u ^ 3 / 3 ≤ ∑' k : ℕ, u ^ (k + 3) / ((k + 3 : ℕ) : ℝ) := by
    have h0 := hsum.summable.le_tsum 0 (fun k _ ↦ by positivity)
    simpa only [zero_add, Nat.cast_ofNat] using h0
  rw [hsum.tsum_eq] at hle
  linarith [show (0 : ℝ) < u ^ 3 / 3 by positivity]

private lemma neg_log_one_sub_cubic_tail_le {u : ℝ} (hu0 : 0 ≤ u) (hu23 : u ≤ 2 / 3) :
    -Real.log (1 - u) - u - u ^ 2 / 2 ≤ u ^ 3 := by
  have hu1 : u < 1 := hu23.trans_lt (by norm_num)
  have hsum := hasSum_neg_log_one_sub_cubic_tail hu0 hu1
  have hgeom : Summable (fun k : ℕ ↦ (u ^ 3 / 3) * u ^ k) :=
    (summable_geometric_of_lt_one hu0 hu1).mul_left (u ^ 3 / 3)
  have hle : (∑' k : ℕ, u ^ (k + 3) / ((k + 3 : ℕ) : ℝ)) ≤
      ∑' k : ℕ, (u ^ 3 / 3) * u ^ k := by
    refine hsum.summable.tsum_le_tsum (fun k ↦ ?_) hgeom
    have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
    calc u ^ (k + 3) / ((k + 3 : ℕ) : ℝ)
        ≤ u ^ (k + 3) / 3 := div_le_div_of_nonneg_left (pow_nonneg hu0 _) zero_lt_three hk3
      _ = (u ^ 3 / 3) * u ^ k := by rw [pow_add]; ring
  rw [hsum.tsum_eq, tsum_mul_left, tsum_geometric_of_lt_one hu0 hu1] at hle
  have hdenom : 1 / 3 ≤ 1 - u := by linarith
  have hinv : (1 - u)⁻¹ ≤ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr hu1)]
    linarith
  calc -Real.log (1 - u) - u - u ^ 2 / 2
      ≤ (u ^ 3 / 3) * (1 - u)⁻¹ := hle
    _ ≤ (u ^ 3 / 3) * 3 := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = u ^ 3 := by ring

/-- Every term `twoResidueCubicTail p` is nonnegative. -/
theorem twoResidueCubicTail_nonneg (p : ℕ) : 0 ≤ twoResidueCubicTail p := by
  by_cases hp : p.Prime ∧ 2 < p
  · rw [twoResidueCubicTail_of_prime_of_two_lt hp.1 hp.2]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.pos
    have hu0 : 0 < 2 / (p : ℝ) := div_pos zero_lt_two hp_pos
    have hu1 : 2 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast hp.2)
    have hpos := neg_log_one_sub_cubic_tail_pos hu0 hu1
    have hsq : (2 / (p : ℝ)) ^ 2 / 2 = 2 / (p : ℝ) ^ 2 := by ring
    linarith
  · rw [twoResidueCubicTail_def, ite_eq_right hp]

/-- Strict positivity witness: `0 < twoResidueCubicTail 3`. -/
theorem twoResidueCubicTail_three_pos : 0 < twoResidueCubicTail 3 := by
  rw [twoResidueCubicTail_of_prime_of_two_lt Nat.prime_three (by norm_num)]
  have hu0 : (0 : ℝ) < 2 / (3 : ℕ) := by norm_num
  have hu1 : 2 / ((3 : ℕ) : ℝ) < 1 := by norm_num
  have hpos := neg_log_one_sub_cubic_tail_pos hu0 hu1
  have hsq : (2 / ((3 : ℕ) : ℝ)) ^ 2 / 2 = 2 / ((3 : ℕ) : ℝ) ^ 2 := by ring
  linarith

/-- The cubic-and-higher tail series `∑' p, twoResidueCubicTail p` is summable. -/
theorem summable_twoResidueCubicTail : Summable twoResidueCubicTail := by
  refine ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).mul_left 8).of_nonneg_of_le
    twoResidueCubicTail_nonneg fun p ↦ ?_
  by_cases hp : p.Prime ∧ 2 < p
  · rw [twoResidueCubicTail_of_prime_of_two_lt hp.1 hp.2]
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hu0 : 0 ≤ 2 / (p : ℝ) := div_nonneg zero_le_two hp_pos.le
    have hu23 : 2 / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left zero_le_two zero_lt_three hp3
    have hle := neg_log_one_sub_cubic_tail_le hu0 hu23
    have hsq : (2 / (p : ℝ)) ^ 2 / 2 = 2 / (p : ℝ) ^ 2 := by ring
    have hcube : (2 / (p : ℝ)) ^ 3 = 8 * (1 / (p : ℝ) ^ 3) := by ring
    linarith
  · rw [twoResidueCubicTail_def, ite_eq_right hp]
    positivity

/-- The total cubic-and-higher tail sum `∑' p : ℕ, twoResidueCubicTail p` is strictly positive. -/
theorem tsum_twoResidueCubicTail_pos : 0 < ∑' p : ℕ, twoResidueCubicTail p := by
  have hle : twoResidueCubicTail 3 ≤ ∑' p : ℕ, twoResidueCubicTail p :=
    summable_twoResidueCubicTail.le_tsum 3 fun p _ ↦ twoResidueCubicTail_nonneg p
  linarith [twoResidueCubicTail_three_pos]

private lemma twoResidueConst_eq_exp_sub_mertensLogDefect :
    twoResidueConst =
      Real.exp (1 - 2 * meisselMertensConstant - ∑' p : ℕ, mertensLogDefect 2 p) := by
  rw [twoResidueConst_def, mertensGenConst_of_ne_zero (by norm_num)]
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hset : (Icc 1 2).filter Nat.Prime = {2} := by decide
  rw [hfl, hset, sum_singleton]
  norm_num
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma primeRecipSqSum_eq_one_fourth_add_tsum_gt_two :
    primeRecipSqSum =
      1 / 4 + ∑' p : ℕ, (if p.Prime ∧ (2 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
  rw [primeRecipSqSum_def]
  have hsplit : (fun p : ℕ ↦ if p.Prime then 1 / (p : ℝ) ^ 2 else 0) =
      fun p : ℕ ↦ (if p = 2 then (1 / 4 : ℝ) else 0) +
        (if p.Prime ∧ (2 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
    funext p
    by_cases hp2 : p = 2
    · subst hp2
      norm_num [Nat.prime_two]
    · by_cases hp : p.Prime
      · have hgt : (2 : ℝ) < (p : ℝ) := by
          have : 2 < p := by have := hp.two_le; omega
          exact_mod_cast this
        have hpa : p.Prime ∧ (2 : ℝ) < (p : ℝ) := ⟨hp, hgt⟩
        rw [ite_eq_left hp, ite_eq_right hp2, ite_eq_left hpa, zero_add]
      · have hnot : ¬ (p.Prime ∧ (2 : ℝ) < (p : ℝ)) := fun h ↦ hp h.1
        rw [ite_eq_right hp, ite_eq_right hp2, ite_eq_right hnot, add_zero]
  have h2_sum : Summable (fun p : ℕ ↦ if p = 2 then (1 / 4 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {2}) fun p hp ↦
      ite_eq_right fun h ↦ hp (by simp only [mem_singleton, h])
  have h2_tsum : (∑' p : ℕ, if p = 2 then (1 / 4 : ℝ) else 0) = 1 / 4 :=
    (tsum_eq_single 2 fun p hp ↦ ite_eq_right hp).trans (ite_eq_left rfl)
  rw [hsplit, h2_sum.tsum_add (summable_prime_gt_one_div_sq 2), h2_tsum]

/-- **Exact exponential formula for `twoResidueConst`**:
`twoResidueConst = exp(3 / 2 - 2 * (meisselMertensConstant + primeRecipSqSum) -
∑' p : ℕ, twoResidueCubicTail p)`. -/
theorem twoResidueConst_eq_exp_sub_tail :
    twoResidueConst =
      Real.exp (3 / 2 - 2 * (meisselMertensConstant + primeRecipSqSum) -
        ∑' p : ℕ, twoResidueCubicTail p) := by
  rw [twoResidueConst_eq_exp_sub_mertensLogDefect]
  congr 1
  have hpoint (p : ℕ) : mertensLogDefect 2 p =
      twoResidueCubicTail p +
        2 * (if p.Prime ∧ (2 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
    by_cases hp : p.Prime ∧ 2 < p
    · have h2p : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2
      have hpa : p.Prime ∧ (2 : ℝ) < (p : ℝ) := ⟨hp.1, h2p⟩
      rw [mertensLogDefect_of_prime_of_lt hp.1 h2p,
        twoResidueCubicTail_of_prime_of_two_lt hp.1 hp.2, ite_eq_left hpa]
      ring
    · have hnot : ¬ (p.Prime ∧ (2 : ℝ) < (p : ℝ)) := fun h ↦ hp ⟨h.1, by exact_mod_cast h.2⟩
      by_cases hp_prime : p.Prime
      · have hp2 : (p : ℝ) ≤ 2 := by
          have : p ≤ 2 := by by_contra! hgt; exact hp ⟨hp_prime, hgt⟩
          exact_mod_cast this
        rw [mertensLogDefect_of_le hp2, twoResidueCubicTail_def, ite_eq_right hp, ite_eq_right hnot,
          mul_zero, add_zero]
      · rw [mertensLogDefect_of_not_prime 2 hp_prime, twoResidueCubicTail_of_not_prime hp_prime,
          ite_eq_right hnot, mul_zero, add_zero]
  have htsum : (∑' p : ℕ, mertensLogDefect 2 p) =
      (∑' p : ℕ, twoResidueCubicTail p) +
        2 * ∑' p : ℕ, (if p.Prime ∧ (2 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
    rw [tsum_congr hpoint, summable_twoResidueCubicTail.tsum_add
      ((summable_prime_gt_one_div_sq 2).mul_left 2), tsum_mul_left]
  rw [htsum, primeRecipSqSum_eq_one_fourth_add_tsum_gt_two]
  ring

/-- Local Euler factor `1 - 1 / (p - 1)^2` of the twin-prime constant for odd primes `p > 2`,
extended by `1` otherwise. -/
noncomputable def twinPrimeProdFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- Defining equation for `Papers.arxiv_2501_15707.twinPrimeProdFactor`. -/
lemma twinPrimeProdFactor_def (p : ℕ) :
    twinPrimeProdFactor p =
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := rfl

/-- Evaluation of `Papers.arxiv_2501_15707.twinPrimeProdFactor` at an odd prime `p > 2`. -/
@[simp, grind =]
lemma twinPrimeProdFactor_of_prime_of_two_lt {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    twinPrimeProdFactor p = 1 - 1 / ((p : ℝ) - 1) ^ 2 :=
  ite_eq_left ⟨hp, hp2⟩

/-- Evaluation of `Papers.arxiv_2501_15707.twinPrimeProdFactor` at a non-prime natural number. -/
@[simp, grind =]
lemma twinPrimeProdFactor_of_not_prime {p : ℕ} (hp : ¬ p.Prime) :
    twinPrimeProdFactor p = 1 :=
  ite_eq_right fun h ↦ hp h.1

/-- Evaluation of `Papers.arxiv_2501_15707.twinPrimeProdFactor` for `p ≤ 2`. -/
@[simp, grind =]
lemma twinPrimeProdFactor_of_le_two {p : ℕ} (hp : p ≤ 2) :
    twinPrimeProdFactor p = 1 :=
  ite_eq_right fun h ↦ by omega

/-- For every `p : ℕ`, `twinPrimeProdFactor p` is strictly positive. -/
theorem twinPrimeProdFactor_pos (p : ℕ) : 0 < twinPrimeProdFactor p := by
  by_cases hp : p.Prime ∧ 2 < p
  · rw [twinPrimeProdFactor_of_prime_of_two_lt hp.1 hp.2]
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hlt : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · rw [twinPrimeProdFactor_def, ite_eq_right hp]
    exact zero_lt_one

private lemma log_twinPrimeProdFactor_eq (p : ℕ) :
    Real.log (twinPrimeProdFactor p) =
      if p = 2 then 0 else 2 * primeLogDefect p - mertensLogDefect 2 p := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [twinPrimeProdFactor_of_le_two le_rfl, Real.log_one, ite_eq_left rfl]
  · rw [ite_eq_right hp2]
    by_cases hp : p.Prime
    · have hp_gt : 2 < p := by have := hp.two_le; omega
      have h2p : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h1p_pos : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one hp_pos]; linarith
      have h2p_pos : 0 < 1 - 2 / (p : ℝ) := by rw [sub_pos, div_lt_one hp_pos]; linarith
      have halg : 1 - 1 / ((p : ℝ) - 1) ^ 2 = (1 - 2 / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2 := by
        have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
        field_simp
        ring
      rw [twinPrimeProdFactor_of_prime_of_two_lt hp hp_gt, halg,
        Real.log_div h2p_pos.ne' (sq_pos_of_pos h1p_pos).ne', Real.log_pow,
        primeLogDefect_apply_of_prime hp, mertensLogDefect_of_prime_of_lt hp h2p]
      push_cast
      ring
    · rw [twinPrimeProdFactor_of_not_prime hp, Real.log_one, primeLogDefect_apply_of_not_prime hp,
        mertensLogDefect_of_not_prime 2 hp, mul_zero, sub_zero]

/-- **Twin-prime product representation of `twoResidueConst`**:
`twoResidueConst = 4 * exp(-2 * γ) * ∏' p : ℕ, twinPrimeProdFactor p`, where `γ` is
`Real.eulerMascheroniConstant`. -/
theorem twoResidueConst_eq_four_exp_neg_two_gamma_mul_tprod :
    twoResidueConst =
      4 * Real.exp (-2 * Real.eulerMascheroniConstant) * ∏' p : ℕ, twinPrimeProdFactor p := by
  let g : ℕ → ℝ := fun p ↦ 2 * primeLogDefect p - mertensLogDefect 2 p
  have hg_sum : Summable g :=
    (summable_primeLogDefect.mul_left 2).sub (summable_mertensLogDefect 2)
  have hg_split :
      g = fun p : ℕ ↦ (if p = 2 then g 2 else 0) + Real.log (twinPrimeProdFactor p) := by
    funext p
    rw [log_twinPrimeProdFactor_eq]
    by_cases hp2 : p = 2 <;> simp only [g, hp2, ↓reduceIte, zero_add, add_zero]
  have hlog_eq : (fun p : ℕ ↦ Real.log (twinPrimeProdFactor p)) =
      fun p : ℕ ↦ g p - (if p = 2 then g 2 else 0) := by
    funext p
    have h := congrFun hg_split p
    linarith
  have hg2_sum : Summable (fun p : ℕ ↦ if p = 2 then g 2 else 0) :=
    summable_of_ne_finset_zero (s := {2}) fun p hp ↦
      ite_eq_right fun h ↦ hp (by simp only [mem_singleton, h])
  have hg2_tsum : (∑' p : ℕ, if p = 2 then g 2 else 0) = g 2 :=
    (tsum_eq_single 2 fun p hp ↦ ite_eq_right hp).trans (ite_eq_left rfl)
  have hlog_sum : Summable (fun p : ℕ ↦ Real.log (twinPrimeProdFactor p)) := by
    rw [hlog_eq]
    exact hg_sum.sub hg2_sum
  have hg2 : g 2 = 2 * Real.log 2 - 1 := by
    dsimp only [g]
    rw [primeLogDefect_apply_of_prime Nat.prime_two,
      mertensLogDefect_of_le (by norm_num : ((2 : ℕ) : ℝ) ≤ 2)]
    push_cast
    have h12 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, Real.log_inv]
    ring
  have htsum_log : (∑' p : ℕ, Real.log (twinPrimeProdFactor p)) =
      (2 * ∑' p : ℕ, primeLogDefect p) - (∑' p : ℕ, mertensLogDefect 2 p) -
        (2 * Real.log 2 - 1) := by
    rw [hlog_eq, hg_sum.tsum_sub hg2_sum, hg2_tsum, hg2]
    have hg_tsum : (∑' p : ℕ, g p) =
        2 * (∑' p : ℕ, primeLogDefect p) - ∑' p : ℕ, mertensLogDefect 2 p := by
      rw [(summable_primeLogDefect.mul_left 2).tsum_sub (summable_mertensLogDefect 2),
        tsum_mul_left]
    rw [hg_tsum]
  have htprod : Real.exp (∑' p : ℕ, Real.log (twinPrimeProdFactor p)) =
      ∏' p : ℕ, twinPrimeProdFactor p :=
    Real.rexp_tsum_eq_tprod twinPrimeProdFactor_pos hlog_sum
  have hmeissel : meisselMertensConstant =
      Real.eulerMascheroniConstant - ∑' p : ℕ, primeLogDefect p := by
    linarith [meisselMertensConstant_add_tsum_primeLogDefect]
  have h4 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
    have hlog4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [hlog4, Real.exp_log (by norm_num)]
  rw [twoResidueConst_eq_exp_sub_mertensLogDefect, hmeissel, ← htprod, h4, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  linarith [htsum_log]

/-- Strict inequality disproving the source constant formula:
`twoResidueConst < claimedTwoResidueConst`. -/
theorem twoResidueConst_lt_claimedTwoResidueConst :
    twoResidueConst < claimedTwoResidueConst := by
  rw [twoResidueConst_eq_exp_sub_tail, claimedTwoResidueConst_def, Real.exp_lt_exp]
  linarith [tsum_twoResidueCubicTail_pos]

/-- Refutation of the limit statement with `claimedTwoResidueConst`:
`twoResidueProd x * (log x) ^ 2` does not tend to `claimedTwoResidueConst` as `x → ∞`. -/
theorem not_tendsto_twoResidueProd_mul_log_sq_claimedConst :
    ¬ Tendsto (fun x : ℝ ↦ twoResidueProd x * (Real.log x) ^ 2)
        atTop (𝓝 claimedTwoResidueConst) := by
  intro h
  have heq : twoResidueConst = claimedTwoResidueConst :=
    tendsto_nhds_unique tendsto_twoResidueProd_mul_log_sq h
  exact twoResidueConst_lt_claimedTwoResidueConst.ne heq

/-- Refutation of the multiplicative asymptotic formula with `claimedTwoResidueConst`:
there is no `err =O[atTop] (fun x ↦ 1 / log x)` such that
`twoResidueProd x = claimedTwoResidueConst * (1 / (log x) ^ 2) * (1 + err x)` eventually as
`x → ∞`. -/
theorem not_twoResidueProd_asymptotic_claimedConst :
    ¬ ∃ err : ℝ → ℝ,
        (err =O[atTop] fun x : ℝ ↦ 1 / Real.log x) ∧
          ∀ᶠ x : ℝ in atTop,
            twoResidueProd x = claimedTwoResidueConst * (1 / (Real.log x) ^ 2) * (1 + err x) := by
  rintro ⟨err, herr, heq⟩
  have hinv_tend : Tendsto (fun x : ℝ ↦ 1 / Real.log x) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop
  have herr_tend : Tendsto err atTop (𝓝 0) := herr.trans_tendsto hinv_tend
  have hrhs_tend : Tendsto (fun x : ℝ ↦ claimedTwoResidueConst * (1 + err x))
      atTop (𝓝 claimedTwoResidueConst) := by
    simpa only [add_zero, mul_one] using
      (tendsto_const_nhds (x := claimedTwoResidueConst)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add herr_tend)
  have hlhs_tend : Tendsto (fun x : ℝ ↦ twoResidueProd x * (Real.log x) ^ 2)
      atTop (𝓝 claimedTwoResidueConst) := by
    refine hrhs_tend.congr' ?_
    filter_upwards [heq, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    rw [hx]
    field_simp
  exact not_tendsto_twoResidueProd_mul_log_sq_claimedConst hlhs_tend

end ConstantAnalysis

end Papers.arxiv_2501_15707
