/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, Alexandre Kirilov,
   "Global hypoellipticity and solvability with loss of derivatives on the torus",
   arXiv:2503.17466, https://arxiv.org/abs/2503.17466, DOI:
   https://doi.org/10.1016/j.jfa.2025.111231. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import Papers.arxiv_2503_17466.DiophantineHelpers
public import Papers.arxiv_2503_17466.Solvability

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem

/-!
# Global Hypoellipticity and Solvability of the Torus Wave Operator

This module formalizes the analysis of the wave operator
$\partial_{x_1}^2 - \eta^2 \Delta_{\mathbb{T}^n}$ on $\mathbb{T}^{n+1}$ ($n \ge 1$, $\eta > 0$),
including the exact two-dimensional characterization on $\mathbb{T}^2$, the higher-dimensional
index bounds and arithmetic zero-set classification on $\mathbb{T}^{n+1}$, and counterexamples
and sharp repairs for the $n = 3$ three-squares case and the classical global hypoellipticity
criterion. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17466.waveOp_eq_fourierMultiplier`,
  `Papers.arxiv_2503_17466.isGloballyHypoelliptic_waveOp_iff_indGH_lt_top`:
  identification of `waveOp` with the Fourier multiplier of `waveSymbol` and characterization of
  classical global hypoellipticity via finiteness of `indGH`.
* `Papers.arxiv_2503_17466.indGH_wave_dim1_of_irrational`,
  `Papers.arxiv_2503_17466.indGH_wave_dim1_of_rat`,
  `Papers.arxiv_2503_17466.indGS_wave_dim1`,
  `Papers.arxiv_2503_17466.isGS_one_wave_dim1_of_rat`,
  `Papers.arxiv_2503_17466.isGH_and_isGS_two_wave_dim1_of_natDegree_eq_two`,
  `Papers.arxiv_2503_17466.wave_dim1_characterization`:
  complete two-dimensional characterization on $\mathbb{T}^2$.
* `Papers.arxiv_2503_17466.wave_indGS_eq_indGH_of_sq_irrational`,
  `Papers.arxiv_2503_17466.wave_indGH_bounds_of_sq_irrational`,
  `Papers.arxiv_2503_17466.indGS_wave_of_irrational_sq_rat`,
  `Papers.arxiv_2503_17466.indGH_wave_eq_top_of_four_le`,
  `Papers.arxiv_2503_17466.wave_dim3_sq_rat_char`,
  `Papers.arxiv_2503_17466.wave_dim3_sqrt_seven_counterexample`,
  `Papers.arxiv_2503_17466.wave_dim2_sq_rat_char`,
  `Papers.arxiv_2503_17466.wave_rat_char`:
  higher-dimensional index bounds, arithmetic classification for $\eta^2 \in \mathbb{Q}$, the
  $\eta = \sqrt{7}$ counterexample on $\mathbb{T}^4$, and the Gauss–Legendre sharp repair for
  $n = 3$.
* `Papers.arxiv_2503_17466.wave_indGS_bounds`,
  `Papers.arxiv_2503_17466.wave_indGH_bounds_of_isGloballyHypoelliptic`,
  `Papers.arxiv_2503_17466.wave_liouville_not_isGloballyHypoelliptic_counterexample`,
  `Papers.arxiv_2503_17466.wave_dim3_sqrt_seven_isGloballyHypoelliptic_counterexample`,
  `Papers.arxiv_2503_17466.not_isGloballyHypoelliptic_waveOp_of_rat`,
  `Papers.arxiv_2503_17466.isGloballyHypoelliptic_waveOp_iff_of_irrational_sq_rat`,
  `Papers.arxiv_2503_17466.isGloballyHypoelliptic_waveOp_of_sq_irrational_of_lt_top`,
  `Papers.arxiv_2503_17466.not_isGloballyHypoelliptic_waveOp_of_liouville`,
  `Papers.arxiv_2503_17466.isGloballyHypoelliptic_waveOp_dim1_iff`:
  unconditional solvability bounds, counterexamples to the source global hypoellipticity
  equivalence, sharp global hypoellipticity criteria, and the Bergamasco–Zani characterization.

## Source correspondence

* `main_v2.tex` (`arXiv:2503.17466`):
  * Section 5.1 (lines 1330–1440): Theorem 5.1 (`thm-wave-n=2`).
  * Section 5.2 (lines 1443–1694): Theorem 5.2 (`theo-wave-n+1`), Corollary 5.3, and Remark 5.4.
  * Examples 5.5 and 5.6 are formalized in `Papers.arxiv_2503_17466.WaveExamples`.

## Formalization Notes

See `README.md#formalization-notes` for the counterexamples and sharp repairs to Theorem 5.2
(ii) ($n = 3$) and Corollary 5.3 (Liouville speeds and $n = 3$ exceptional products).
-/

public section

open Complex Filter Function PaperLib Set
open scoped ENNReal Real Topology

noncomputable section

namespace Papers.arxiv_2503_17466

local instance instFactTwoPiPosWave : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Operator Identification and Elementary Symbol Algebra -/

/-- The wave operator `waveOp n η` coincides with the Fourier multiplier associated to
`waveSymbol n η`. -/
theorem waveOp_eq_fourierMultiplier (n : ℕ) (hn : 1 ≤ n) {η : ℝ} (hη : η ≠ 0)
    (u : TorusDist (n + 1)) :
    waveOp n η u =
      fourierMultiplier (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη).exists_order u :=
  TorusDistribution.ext_fourierCoeff fun ξ ↦ by
    rw [fourierCoeff_waveOp, fourierCoeff_fourierMultiplier]

/-- Classical global hypoellipticity of `waveOp n η` is equivalent to finiteness of
`indGH (waveSymbol n η) _ 2`. -/
theorem isGloballyHypoelliptic_waveOp_iff_indGH_lt_top {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη : η ≠ 0) :
    TorusDistribution.IsGloballyHypoelliptic (waveOp n η) ↔
      indGH (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη).exists_order 2 < ⊤ := by
  have heq : TorusDistribution.IsGloballyHypoelliptic (waveOp n η) ↔
      TorusDistribution.IsGloballyHypoelliptic
        (fourierMultiplier (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη).exists_order) := by
    rw [TorusDistribution.isGloballyHypoelliptic_iff_sumAbs_lower_bound (waveOp n η)
        (waveSymbol n η) (fourierCoeff_waveOp n η),
      TorusDistribution.isGloballyHypoelliptic_iff_sumAbs_lower_bound
        (fourierMultiplier (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη).exists_order)
        (waveSymbol n η) (fourierCoeff_fourierMultiplier _ _)]
  rw [heq]
  exact (isGloballyHypoelliptic_tfae (hasIntrinsicOrder_waveSymbol hn hη)).out 1 3

private lemma waveSymbol_eq_ofReal {n : ℕ} (η : ℝ) (ξ : Fin (n + 1) → ℤ) :
    waveSymbol n η ξ =
      (((-(ξ 0 : ℝ) ^ 2 + η ^ 2 * ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 : ℝ)) : ℂ) := by
  rw [waveSymbol_apply]; push_cast; rfl

private lemma norm_waveSymbol {n : ℕ} (η : ℝ) (ξ : Fin (n + 1) → ℤ) :
    ‖waveSymbol n η ξ‖ = |η ^ 2 * (∑ j : Fin n, (ξ j.succ : ℝ) ^ 2) - (ξ 0 : ℝ) ^ 2| := by
  rw [waveSymbol_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]; congr 1; ring

/-- Zero-locus characterization of `waveSymbol n η`. -/
theorem waveSymbol_eq_zero_iff {n : ℕ} (η : ℝ) (ξ : Fin (n + 1) → ℤ) :
    waveSymbol n η ξ = 0 ↔ (ξ 0 : ℝ) ^ 2 = η ^ 2 * ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := by
  rw [waveSymbol_eq_ofReal, Complex.ofReal_eq_zero]; constructor <;> intro h <;> linarith

private lemma l1Norm_fin2 (ξ : Fin 2 → ℤ) : l1Norm ξ = |(ξ 0 : ℝ)| + |(ξ 1 : ℝ)| := by
  rw [l1Norm_def, Fin.sum_univ_two]

private lemma norm_waveSymbol_dim1 {η : ℝ} (hη : 0 < η) (ξ : Fin 2 → ℤ) :
    ‖waveSymbol 1 η ξ‖ =
      abs (η * |(ξ 1 : ℝ)| - |(ξ 0 : ℝ)|) * (|(ξ 0 : ℝ)| + η * |(ξ 1 : ℝ)|) := by
  rw [norm_waveSymbol, Fin.sum_univ_one]
  change |η ^ 2 * (ξ 1 : ℝ) ^ 2 - (ξ 0 : ℝ) ^ 2| = _
  have hnonneg : 0 ≤ |(ξ 0 : ℝ)| + η * |(ξ 1 : ℝ)| := by positivity
  calc |η ^ 2 * (ξ 1 : ℝ) ^ 2 - (ξ 0 : ℝ) ^ 2|
      = |(η * |(ξ 1 : ℝ)| - |(ξ 0 : ℝ)|) * (|(ξ 0 : ℝ)| + η * |(ξ 1 : ℝ)|)| := by
        congr 1; nlinarith [sq_abs (ξ 0 : ℝ), sq_abs (ξ 1 : ℝ)]
    _ = abs (η * |(ξ 1 : ℝ)| - |(ξ 0 : ℝ)|) * abs (|(ξ 0 : ℝ)| + η * |(ξ 1 : ℝ)|) := abs_mul _ _
    _ = _ := by rw [abs_of_nonneg hnonneg]

private lemma two_le_toReal_irrationalityExponent {α : ℝ} (hirr : Irrational α)
    (htop : TauCeti.irrationalityExponent α ≠ ⊤) :
    2 ≤ (TauCeti.irrationalityExponent α).toReal := by
  have h2 : (2 : ℝ≥0∞) ≤ TauCeti.irrationalityExponent α :=
    (TauCeti.two_le_irrationalityExponent_iff α).mpr hirr
  have hpos : 0 < (TauCeti.irrationalityExponent α).toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (by norm_num) h2)) htop
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_ofNat,
    ENNReal.ofReal_le_ofReal_iff hpos.le] at h2
  exact h2

private lemma waveSymbol_dim1_eq_zero_iff_of_irrational {η : ℝ} (hη : 0 < η)
    (hirr : Irrational η) (ξ : Fin 2 → ℤ) :
    waveSymbol 1 η ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h0
    have hnorm := norm_waveSymbol_dim1 hη ξ
    rw [h0, norm_zero] at hnorm
    rcases mul_eq_zero.mp hnorm.symm with hsub | hadd
    · have heq : η * |(ξ 1 : ℝ)| = |(ξ 0 : ℝ)| := sub_eq_zero.mp (abs_eq_zero.mp hsub)
      have hξ1 : ξ 1 = 0 := by
        by_contra hne
        have hq : |(ξ 1 : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hne)
        have hrat : ((((ξ 0).natAbs : ℚ) / ((ξ 1).natAbs : ℚ) : ℚ) : ℝ) = η := by
          push_cast
          have ha : ((ξ 0).natAbs : ℝ) = |(ξ 0 : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          have hb : ((ξ 1).natAbs : ℝ) = |(ξ 1 : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rw [ha, hb, div_eq_iff hq]; exact heq.symm
        exact hirr ⟨_, hrat⟩
      have hξ0 : ξ 0 = 0 := by
        rw [hξ1, Int.cast_zero, abs_zero, mul_zero] at heq
        exact Int.cast_eq_zero.mp (abs_eq_zero.mp heq.symm)
      ext j; fin_cases j <;> simpa using ‹_›
    · have hη1 : 0 ≤ η * |(ξ 1 : ℝ)| := by positivity
      have h0' : |(ξ 0 : ℝ)| = 0 := by linarith [abs_nonneg (ξ 0 : ℝ)]
      have h1' : |(ξ 1 : ℝ)| = 0 :=
        (mul_eq_zero.mp (by linarith [abs_nonneg (ξ 0 : ℝ)])).resolve_left hη.ne'
      ext j; fin_cases j
      · exact Int.cast_eq_zero.mp (abs_eq_zero.mp h0')
      · exact Int.cast_eq_zero.mp (abs_eq_zero.mp h1')
  · rintro rfl; simp [waveSymbol_apply]

private lemma waveSymbol_eq_zero_iff_of_sq_irrational {n : ℕ} {η : ℝ}
    (hsq : Irrational (η ^ 2)) (ξ : Fin (n + 1) → ℤ) :
    waveSymbol n η ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h0
    rw [waveSymbol_eq_zero_iff] at h0
    have hsum0 : ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 = 0 := by
      by_contra hne
      let num : ℚ := ((ξ 0) ^ 2 : ℤ)
      let den : ℚ := (∑ j : Fin n, (ξ j.succ) ^ 2 : ℤ)
      exact hsq ⟨num / den, by push_cast [num, den]; rw [div_eq_iff hne]; exact h0⟩
    have hsucc : ∀ j : Fin n, ξ j.succ = 0 := fun j ↦ by
      have hle : (ξ j.succ : ℝ) ^ 2 ≤ ∑ i : Fin n, (ξ i.succ : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin n ↦ (ξ i.succ : ℝ) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hj0 : (ξ j.succ : ℝ) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (hle.trans hsum0.le) (sq_nonneg _))
      exact_mod_cast hj0
    have hξ0 : ξ 0 = 0 := by
      rw [hsum0, mul_zero] at h0; exact_mod_cast sq_eq_zero_iff.mp h0
    ext i; refine Fin.cases hξ0 hsucc i
  · rintro rfl; simp [waveSymbol_apply]

private lemma rat_pos_eq_nat_div {q : ℚ} (hq : 0 < q) :
    0 < q.num.natAbs ∧ 0 < q.den ∧ (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  refine ⟨Int.natAbs_pos.mpr hnum_pos.ne', q.pos, ?_⟩
  rw [Rat.cast_def]; congr 1
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]

/-! ### 2. Universal Solvability Lower Bound $\mu(\eta) \le \mathrm{ind}_{GS}$ -/

private def embedPair {n : ℕ} (_hn : 1 ≤ n) (p q : ℤ) : Fin (n + 1) → ℤ :=
  fun i ↦ if i.val = 0 then p else if i.val = 1 then q else 0

private lemma embedPair_zero {n : ℕ} (hn : 1 ≤ n) (p q : ℤ) : embedPair hn p q 0 = p := by
  simp [embedPair]

private lemma embedPair_one {n : ℕ} (hn : 1 ≤ n) (p q : ℤ) :
    embedPair hn p q ⟨1, by omega⟩ = q := by
  simp [embedPair]

private lemma embedPair_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun pq : ℤ × ℤ ↦ embedPair hn pq.1 pq.2) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  exact Prod.ext (by simpa [embedPair_zero] using congrFun h 0)
    (by simpa [embedPair_one] using congrFun h ⟨1, by omega⟩)

private lemma l1Norm_embedPair {n : ℕ} (hn : 1 ≤ n) (p q : ℤ) :
    l1Norm (embedPair hn p q) = |(p : ℝ)| + |(q : ℝ)| := by
  rw [l1Norm_def, Fin.sum_univ_succ, embedPair_zero]
  congr 1
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · change |(embedPair hn p q ⟨1, by omega⟩ : ℝ)| = |(q : ℝ)|; rw [embedPair_one]
  · intro j _ hj
    have hjne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [embedPair, hjne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma spatial_sum_embedPair {n : ℕ} (hn : 1 ≤ n) (p q : ℤ) :
    ∑ j : Fin n, (embedPair hn p q j.succ : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · change (embedPair hn p q ⟨1, by omega⟩ : ℝ) ^ 2 = (q : ℝ) ^ 2; rw [embedPair_one]
  · intro j _ hj
    have hjne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [embedPair, hjne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma norm_waveSymbol_embedPair {n : ℕ} (hn : 1 ≤ n) (η : ℝ) (p q : ℤ) :
    ‖waveSymbol n η (embedPair hn p q)‖ = |η ^ 2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| := by
  rw [norm_waveSymbol, embedPair_zero, spatial_sum_embedPair]

private lemma one_le_indGS_wave_of_rat {n : ℕ} (hn : 1 ≤ n) {q : ℚ} (hq : 0 < q) :
    (1 : ℝ≥0∞) ≤ indGS (waveSymbol n (q : ℝ))
      (hasIntrinsicOrder_waveSymbol hn (Rat.cast_pos.mpr hq).ne').exists_order 2 := by
  obtain ⟨ha, hb, hqeq⟩ := rat_pos_eq_nat_div hq
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  let f : ℕ → Fin (n + 1) → ℤ := fun j ↦
    embedPair hn ((a : ℤ) * ((j : ℤ) + 1)) ((b : ℤ) * (j : ℤ))
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have h0 := congrFun h 0
    simp only [f, embedPair_zero] at h0
    have hj : (j₁ : ℤ) + 1 = (j₂ : ℤ) + 1 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr ha.ne') h0
    omega
  have hmem : ∀ j : ℕ, f j ≠ 0 ∧ 0 < ‖waveSymbol n (q : ℝ) (f j)‖ ∧
      ‖waveSymbol n (q : ℝ) (f j)‖ ≤ (a : ℝ) ^ 2 * (l1Norm (f j)) ^ ((2 : ℝ) - 1) := by
    intro j
    have hfne : f j ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp only [f, embedPair_zero, Pi.zero_apply] at this
      have ha_int : (0 : ℤ) < (a : ℤ) := Nat.cast_pos.mpr ha
      nlinarith
    have hnorm : ‖waveSymbol n (q : ℝ) (f j)‖ = (a : ℝ) ^ 2 * (2 * (j : ℝ) + 1) := by
      rw [norm_waveSymbol_embedPair, hqeq]; push_cast
      have hcalc : ((a : ℝ) / (b : ℝ)) ^ 2 * ((b : ℝ) * (j : ℝ)) ^ 2 -
          ((a : ℝ) * ((j : ℝ) + 1)) ^ 2 = -((a : ℝ) ^ 2 * (2 * (j : ℝ) + 1)) := by
        field_simp [hb_pos.ne']; ring
      rw [hcalc, abs_neg, abs_of_pos (by positivity)]
    have hl1_ge : 2 * (j : ℝ) + 1 ≤ l1Norm (f j) := by
      rw [l1Norm_embedPair]; push_cast
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith
    refine ⟨hfne, by rw [hnorm]; positivity, ?_⟩
    rw [hnorm, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hl1_ge (sq_nonneg _)
  have hinf : {ξ : Fin (n + 1) → ℤ | ξ ≠ 0 ∧ 0 < ‖waveSymbol n (q : ℝ) ξ‖ ∧
      ‖waveSymbol n (q : ℝ) ξ‖ ≤ (a : ℝ) ^ 2 * (l1Norm ξ) ^ ((2 : ℝ) - 1)}.Infinite :=
    (Set.infinite_univ.image hf_inj.injOn).mono (by rintro _ ⟨j, _, rfl⟩; exact hmem j)
  simpa using le_indGS_of_infinite_upper_bound zero_lt_one
    (hasIntrinsicOrder_waveSymbol hn (Rat.cast_pos.mpr hq).ne') ⟨(a : ℝ) ^ 2, by positivity, hinf⟩

private lemma irrationalityExponent_le_indGS_wave {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    TauCeti.irrationalityExponent η ≤
      indGS (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2 := by
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = η
  · rcases hrat with ⟨q, rfl⟩
    rw [TauCeti.irrationalityExponent_ratCast]
    exact one_le_indGS_wave_of_rat hn (Rat.cast_pos.mp hη)
  · have hirr : Irrational η := hrat
    have hle_of_lt : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < TauCeti.irrationalityExponent η →
        ENNReal.ofReal τ ≤
          indGS (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2 := by
      intro τ hτpos hτlt
      let K' : ℝ := (2 * η + 1) * max 1 ((η + 2) ^ (τ - 2))
      refine le_indGS_of_infinite_upper_bound hτpos (hasIntrinsicOrder_waveSymbol hn hη.ne')
        ⟨K', by positivity,
          ((infinite_int_approx_of_lt_irrationalityExponent hτlt).image
            (embedPair_injective hn).injOn).mono ?_⟩
      rintro _ ⟨⟨p, q⟩, ⟨hqpos, happrox⟩, rfl⟩
      have hqreal : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hqpos
      have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
      have hξne : embedPair hn p q ≠ 0 := fun h0 ↦
        hqpos.ne' (by simpa [embedPair_one] using congrFun h0 ⟨1, by omega⟩)
      have hdiff_pos : 0 < |η - (p : ℝ) / (q : ℝ)| := abs_pos.mpr fun h0 ↦
        hirr ⟨(p : ℚ) / (q : ℚ), by push_cast; linarith⟩
      have hdiff_lt1 : |η - (p : ℝ) / (q : ℝ)| < 1 :=
        happrox.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hqge1 (by linarith))
      have hpdiv_abs : |(p : ℝ) / (q : ℝ)| ≤ η + 1 := by
        have h1 := abs_sub_abs_le_abs_sub ((p : ℝ) / (q : ℝ)) η
        rw [abs_sub_comm, abs_of_pos hη] at h1; linarith
      have hsum_le : |η + (p : ℝ) / (q : ℝ)| ≤ 2 * η + 1 := by
        calc |η + (p : ℝ) / (q : ℝ)| ≤ |η| + |(p : ℝ) / (q : ℝ)| := abs_add_le _ _
          _ = η + |(p : ℝ) / (q : ℝ)| := by rw [abs_of_pos hη]
          _ ≤ 2 * η + 1 := by linarith
      have hsum_pos : 0 < |η + (p : ℝ) / (q : ℝ)| := abs_pos.mpr fun h0 ↦
        hirr ⟨((-p : ℤ) : ℚ) / (q : ℚ), by push_cast; rw [neg_div]; linarith⟩
      have hfact : ‖waveSymbol n η (embedPair hn p q)‖ =
          (q : ℝ) ^ 2 * |η - (p : ℝ) / (q : ℝ)| * |η + (p : ℝ) / (q : ℝ)| := by
        rw [norm_waveSymbol_embedPair]
        calc |η ^ 2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2|
            = |(q : ℝ) ^ 2 * (η - (p : ℝ) / (q : ℝ)) * (η + (p : ℝ) / (q : ℝ))| := by
              congr 1; field_simp [hqreal.ne']; ring
          _ = |(q : ℝ) ^ 2| * |η - (p : ℝ) / (q : ℝ)| * |η + (p : ℝ) / (q : ℝ)| := by
              rw [abs_mul, abs_mul]
          _ = _ := by rw [abs_of_nonneg (sq_nonneg _)]
      have hl1_ge : (q : ℝ) ≤ l1Norm (embedPair hn p q) := by
        rw [l1Norm_embedPair, abs_of_pos hqreal]; linarith [abs_nonneg (p : ℝ)]
      have hl1_le : l1Norm (embedPair hn p q) ≤ (η + 2) * (q : ℝ) := by
        rw [l1Norm_embedPair, abs_of_pos hqreal]
        have hp_le : |(p : ℝ)| ≤ (η + 1) * (q : ℝ) := by
          rwa [abs_div, abs_of_pos hqreal, div_le_iff₀ hqreal] at hpdiv_abs
        linarith
      have hq_rpow_le : (q : ℝ) ^ (2 - τ) ≤
          max 1 ((η + 2) ^ (τ - 2)) * (l1Norm (embedPair hn p q)) ^ (2 - τ) := by
        have hl1_pos : 0 < l1Norm (embedPair hn p q) := l1Norm_pos_of_ne_zero hξne
        rcases le_or_gt 0 (2 - τ) with h2τ | h2τ
        · have hmax_le : (l1Norm (embedPair hn p q)) ^ (2 - τ) ≤
              max 1 ((η + 2) ^ (τ - 2)) * (l1Norm (embedPair hn p q)) ^ (2 - τ) := by
            have h1 := mul_le_mul_of_nonneg_right (le_max_left 1 ((η + 2) ^ (τ - 2)))
              (Real.rpow_nonneg hl1_pos.le (2 - τ))
            simpa only [one_mul] using h1
          exact (Real.rpow_le_rpow hqreal.le hl1_ge h2τ).trans hmax_le
        · have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hl1_pos (by linarith))
            ((div_le_iff₀ (by linarith)).mpr (by linarith) :
              l1Norm (embedPair hn p q) / (η + 2) ≤ (q : ℝ)) h2τ.le
          rw [Real.div_rpow hl1_pos.le (by linarith), div_eq_mul_inv,
            ← Real.rpow_neg (by linarith), show -(2 - τ) = τ - 2 by ring, mul_comm] at hpow
          exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg hl1_pos.le _))
      have hq2_mul : (q : ℝ) ^ 2 * (q : ℝ) ^ (-τ) = (q : ℝ) ^ (2 - τ) := by
        rw [← Real.rpow_two, ← Real.rpow_add hqreal, sub_eq_add_neg]
      have hnorm_pos : 0 < ‖waveSymbol n η (embedPair hn p q)‖ := by
        rw [hfact]
        exact mul_pos (mul_pos (sq_pos_of_pos hqreal) hdiff_pos) hsum_pos
      refine ⟨hξne, hnorm_pos, ?_⟩
      calc ‖waveSymbol n η (embedPair hn p q)‖
          = (q : ℝ) ^ 2 * |η - (p : ℝ) / (q : ℝ)| * |η + (p : ℝ) / (q : ℝ)| := hfact
        _ ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ (-τ) * (2 * η + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left happrox.le (sq_nonneg _)) hsum_le
              (abs_nonneg _) (by positivity)
        _ = (2 * η + 1) * (q : ℝ) ^ (2 - τ) := by rw [hq2_mul, mul_comm]
        _ ≤ (2 * η + 1) *
              (max 1 ((η + 2) ^ (τ - 2)) * (l1Norm (embedPair hn p q)) ^ (2 - τ)) :=
            mul_le_mul_of_nonneg_left hq_rpow_le (by positivity)
        _ = K' * (l1Norm (embedPair hn p q)) ^ (2 - τ) := by ring
    by_contra hlt
    push Not at hlt
    have hfin : indGS (waveSymbol n η)
        (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2 ≠ ⊤ :=
      ne_top_of_lt hlt
    set s : ℝ :=
      (indGS (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2).toReal
    have hs_eq : ENNReal.ofReal s =
        indGS (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2 :=
      ENNReal.ofReal_toReal hfin
    have hlt_exp : ENNReal.ofReal s < TauCeti.irrationalityExponent η := by rwa [hs_eq]
    by_cases htop : TauCeti.irrationalityExponent η = ⊤
    · have hle := hle_of_lt (max s 0 + 1) (by linarith [le_max_right s 0])
        (by rw [htop]; exact ENNReal.ofReal_lt_top)
      rw [← hs_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
      linarith [le_max_left s 0]
    · set μ : ℝ := (TauCeti.irrationalityExponent η).toReal
      have hμ_eq : ENNReal.ofReal μ = TauCeti.irrationalityExponent η := ENNReal.ofReal_toReal htop
      have hμ_ge : 2 ≤ μ := two_le_toReal_irrationalityExponent hirr htop
      have hs_lt : s < μ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp (by rwa [hμ_eq])
      let τ : ℝ := (max s 0 + μ) / 2
      have hτ_lt : ENNReal.ofReal τ < TauCeti.irrationalityExponent η := by
        rw [← hμ_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
          (by dsimp [τ]; linarith [max_lt hs_lt (by linarith : (0 : ℝ) < μ)])
      have hle := hle_of_lt τ (by dsimp [τ]; linarith [le_max_right s 0]) hτ_lt
      have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
      rw [← hs_eq, ENNReal.ofReal_le_ofReal_iff hs0] at hle
      dsimp [τ] at hle; linarith [le_max_left s 0]

/-! ### 3. Two-Dimensional Wave Operator on $\mathbb{T}^2$ -/

private lemma isGH_wave_dim1_of_approx_bound {η r : ℝ} (hη : 0 < η) (hirr : Irrational η)
    (hr : 1 ≤ r)
    (happrox : ∃ A > (0 : ℝ), ∀ p q : ℤ, q ≠ 0 → A / |(q : ℝ)| ^ r ≤ |η - (p : ℝ) / (q : ℝ)|) :
    IsGH (waveSymbol 1 η)
      (hasIntrinsicOrder_waveSymbol (n := 1) le_rfl hη.ne').exists_order 2 r := by
  obtain ⟨A, hA, hAbd⟩ := happrox
  rw [isGH_iff_finite_zeros_and_lower_bound (by linarith)
    (hasIntrinsicOrder_waveSymbol le_rfl hη.ne')]
  refine ⟨(Set.finite_singleton 0).subset fun ξ hξ ↦
    (waveSymbol_dim1_eq_zero_iff_of_irrational hη hirr ξ).mp hξ,
    min 1 (A * min 1 η), lt_min zero_lt_one (mul_pos hA (lt_min zero_lt_one hη)), fun ξ hξ _ ↦ ?_⟩
  by_cases hξ1 : ξ 1 = 0
  · have hnorm : ‖waveSymbol 1 η ξ‖ = (l1Norm ξ) ^ 2 := by
      rw [norm_waveSymbol_dim1 hη, l1Norm_fin2, hξ1]; simp [sq]
    have hpow : (l1Norm ξ) ^ (2 - r) ≤ (l1Norm ξ) ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_l1Norm_of_ne_zero hξ) (by linarith)
    calc min 1 (A * min 1 η) * (l1Norm ξ) ^ (2 - r)
        ≤ 1 * (l1Norm ξ) ^ (2 - r) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (l1Norm_nonneg ξ) _)
      _ = (l1Norm ξ) ^ (2 - r) := one_mul _
      _ ≤ (l1Norm ξ) ^ 2 := hpow
      _ = ‖waveSymbol 1 η ξ‖ := hnorm.symm
  · have hqabs_pos : 0 < |(ξ 1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hξ1)
    have hbd := hAbd |ξ 0| |ξ 1| (abs_ne_zero.mpr hξ1)
    simp only [Int.cast_abs, abs_abs] at hbd
    have hdiff : |(ξ 1 : ℝ)| * abs (η - |(ξ 0 : ℝ)| / |(ξ 1 : ℝ)|) =
        abs (η * |(ξ 1 : ℝ)| - |(ξ 0 : ℝ)|) := by
      calc |(ξ 1 : ℝ)| * abs (η - |(ξ 0 : ℝ)| / |(ξ 1 : ℝ)|)
          = abs |(ξ 1 : ℝ)| * abs (η - |(ξ 0 : ℝ)| / |(ξ 1 : ℝ)|) := by rw [abs_abs]
        _ = abs (|(ξ 1 : ℝ)| * (η - |(ξ 0 : ℝ)| / |(ξ 1 : ℝ)|)) := (abs_mul _ _).symm
        _ = abs (η * |(ξ 1 : ℝ)| - |(ξ 0 : ℝ)|) := by congr 1; field_simp [hqabs_pos.ne']
    have hsum_ge : min 1 η * l1Norm ξ ≤ |(ξ 0 : ℝ)| + η * |(ξ 1 : ℝ)| := by
      rw [l1Norm_fin2, mul_add]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (min_le_left 1 η))
        (mul_le_mul_of_nonneg_right (min_le_right 1 η) (abs_nonneg _))
    have hrpow_ge : (l1Norm ξ) ^ (1 - r) ≤ |(ξ 1 : ℝ)| ^ (1 - r) :=
      Real.rpow_le_rpow_of_nonpos hqabs_pos (by rw [l1Norm_fin2]; linarith [abs_nonneg (ξ 0 : ℝ)])
        (by linarith)
    have hq_div : |(ξ 1 : ℝ)| * (A / |(ξ 1 : ℝ)| ^ r) = A * |(ξ 1 : ℝ)| ^ (1 - r) := by
      rw [mul_div_assoc', div_eq_mul_inv, ← Real.rpow_neg hqabs_pos.le, mul_comm A, mul_assoc,
        mul_comm A, ← mul_assoc]
      congr 1
      nth_rw 1 [← Real.rpow_one |(ξ 1 : ℝ)|]
      rw [← Real.rpow_add hqabs_pos, sub_eq_add_neg]
    have hl1_pos : 0 < l1Norm ξ := l1Norm_pos_of_ne_zero hξ
    have hl1_combine : (l1Norm ξ) ^ (1 - r) * l1Norm ξ = (l1Norm ξ) ^ (2 - r) := by
      nth_rw 2 [← Real.rpow_one (l1Norm ξ)]
      rw [← Real.rpow_add hl1_pos]; congr 1; ring
    calc min 1 (A * min 1 η) * (l1Norm ξ) ^ (2 - r)
        ≤ (A * min 1 η) * (l1Norm ξ) ^ (2 - r) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hl1_pos.le _)
      _ = (A * (l1Norm ξ) ^ (1 - r)) * (min 1 η * l1Norm ξ) := by rw [← hl1_combine]; ring
      _ ≤ (A * |(ξ 1 : ℝ)| ^ (1 - r)) * (|(ξ 0 : ℝ)| + η * |(ξ 1 : ℝ)|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow_ge hA.le) hsum_ge
            (mul_nonneg (le_min zero_le_one hη.le) hl1_pos.le) (by positivity)
      _ = (|(ξ 1 : ℝ)| * (A / |(ξ 1 : ℝ)| ^ r)) * (|(ξ 0 : ℝ)| + η * |(ξ 1 : ℝ)|) := by
          rw [hq_div]
      _ ≤ (|(ξ 1 : ℝ)| * abs (η - |(ξ 0 : ℝ)| / |(ξ 1 : ℝ)|)) *
            (|(ξ 0 : ℝ)| + η * |(ξ 1 : ℝ)|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd hqabs_pos.le) (by positivity)
      _ = ‖waveSymbol 1 η ξ‖ := by rw [hdiff, norm_waveSymbol_dim1 hη]

/-- For irrational $\eta > 0$, the wave operator on $\mathbb{T}^2$ has global hypoellipticity
index equal to the irrationality exponent $\mu(\eta)$. -/
theorem indGH_wave_dim1_of_irrational {η : ℝ} (hη : 0 < η) (hirr : Irrational η) :
    indGH (waveSymbol 1 η) (hasIntrinsicOrder_waveSymbol (n := 1) le_rfl hη.ne').exists_order 2 =
      TauCeti.irrationalityExponent η := by
  apply le_antisymm
  · by_cases htop : TauCeti.irrationalityExponent η = ⊤
    · rw [htop]; exact le_top
    · set μ : ℝ := (TauCeti.irrationalityExponent η).toReal
      have hμ_eq : ENNReal.ofReal μ = TauCeti.irrationalityExponent η := ENNReal.ofReal_toReal htop
      have hμ_ge : 2 ≤ μ := two_le_toReal_irrationalityExponent hirr htop
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hgh := isGH_wave_dim1_of_approx_bound hη hirr (by linarith)
        (exists_const_abs_sub_div_ge_of_irrationalityExponent_le hirr (le_of_eq hμ_eq.symm) hεr)
      calc indGH (waveSymbol 1 η)
            (hasIntrinsicOrder_waveSymbol (n := 1) le_rfl hη.ne').exists_order 2
          ≤ ENNReal.ofReal (μ + (ε : ℝ)) := indGH_le_of_isGH (by linarith) hgh
        _ = ENNReal.ofReal μ + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add (by linarith) hεr.le
        _ = TauCeti.irrationalityExponent η + (ε : ℝ≥0∞) := by
            rw [hμ_eq, ENNReal.ofReal_coe_nnreal]
  · exact (irrationalityExponent_le_indGS_wave le_rfl hη).trans
      (indGS_le_indGH (hasIntrinsicOrder_waveSymbol le_rfl hη.ne'))

/-- For rational $\eta > 0$, the wave operator on $\mathbb{T}^2$ has infinite global
hypoellipticity index. -/
theorem indGH_wave_dim1_of_rat {η : ℝ} (hη : 0 < η) {q : ℚ} (hq : η = (q : ℝ)) :
    indGH (waveSymbol 1 η) (hasIntrinsicOrder_waveSymbol (n := 1) le_rfl hη.ne').exists_order 2 =
      ⊤ := by
  subst hq
  obtain ⟨ha, hb, hqeq⟩ := rat_pos_eq_nat_div (Rat.cast_pos.mp hη)
  simpa only [hqeq] using indGH_wave_rat_eq_top (n := 1) le_rfl ha hb

/-- For rational $\eta > 0$, the wave operator on $\mathbb{T}^2$ is globally solvable with loss
of $1$ derivative. -/
theorem isGS_one_wave_dim1_of_rat {η : ℝ} (hη : 0 < η) {q : ℚ} (hq : η = (q : ℝ)) :
    IsGS (waveSymbol 1 η)
      (hasIntrinsicOrder_waveSymbol (n := 1) le_rfl hη.ne').exists_order 2 1 := by
  subst hq
  obtain ⟨ha, hb, hqeq⟩ := rat_pos_eq_nat_div (Rat.cast_pos.mp hη)
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [isGS_iff_lower_bound zero_le_one (hasIntrinsicOrder_waveSymbol le_rfl hη.ne')]
  refine ⟨(1 / (b : ℝ)) * min 1 ((a : ℝ) / (b : ℝ)), by positivity, fun ξ _ hne ↦ ?_⟩
  rw [norm_waveSymbol_dim1 hη, hqeq]
  have hint_ne : ((a : ℤ) * |ξ 1| - (b : ℤ) * |ξ 0|) ≠ 0 := by
    intro h0
    apply hne
    rw [← norm_eq_zero, norm_waveSymbol_dim1 hη, hqeq]
    have hreal : (a : ℝ) * |(ξ 1 : ℝ)| - (b : ℝ) * |(ξ 0 : ℝ)| = 0 := by
      have hcast : (((a : ℤ) * |ξ 1| - (b : ℤ) * |ξ 0| : ℤ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at hcast; exact hcast
    have hsub0 : (a : ℝ) / (b : ℝ) * |(ξ 1 : ℝ)| - |(ξ 0 : ℝ)| = 0 :=
      (mul_eq_zero.mp (by field_simp [hb_pos.ne']; linarith :
        (b : ℝ) * ((a : ℝ) / (b : ℝ) * |(ξ 1 : ℝ)| - |(ξ 0 : ℝ)|) = 0)).resolve_left hb_pos.ne'
    rw [hsub0, abs_zero, zero_mul]
  have hint_ge1 : (1 : ℝ) ≤ abs ((a : ℝ) * |(ξ 1 : ℝ)| - (b : ℝ) * |(ξ 0 : ℝ)|) := by
    have h1 : (1 : ℝ) ≤ (abs ((a : ℤ) * |ξ 1| - (b : ℤ) * |ξ 0|) : ℝ) := by
      exact_mod_cast Int.one_le_abs hint_ne
    push_cast at h1; exact h1
  have hfac : abs ((a : ℝ) / (b : ℝ) * |(ξ 1 : ℝ)| - |(ξ 0 : ℝ)|) =
      (1 / (b : ℝ)) * abs ((a : ℝ) * |(ξ 1 : ℝ)| - (b : ℝ) * |(ξ 0 : ℝ)|) := by
    calc abs ((a : ℝ) / (b : ℝ) * |(ξ 1 : ℝ)| - |(ξ 0 : ℝ)|)
        = abs ((1 / (b : ℝ)) * ((a : ℝ) * |(ξ 1 : ℝ)| - (b : ℝ) * |(ξ 0 : ℝ)|)) := by
          congr 1; field_simp [hb_pos.ne']
      _ = abs (1 / (b : ℝ)) * abs ((a : ℝ) * |(ξ 1 : ℝ)| - (b : ℝ) * |(ξ 0 : ℝ)|) := abs_mul _ _
      _ = _ := by rw [abs_of_pos (by positivity)]
  have hsum_ge : min 1 ((a : ℝ) / (b : ℝ)) * l1Norm ξ ≤
      |(ξ 0 : ℝ)| + (a : ℝ) / (b : ℝ) * |(ξ 1 : ℝ)| := by
    rw [l1Norm_fin2, mul_add]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hfac]
  calc (1 / (b : ℝ)) * min 1 ((a : ℝ) / (b : ℝ)) * l1Norm ξ
      = (1 / (b : ℝ) * 1) * (min 1 ((a : ℝ) / (b : ℝ)) * l1Norm ξ) := by ring
    _ ≤ (1 / (b : ℝ) * abs ((a : ℝ) * |(ξ 1 : ℝ)| - (b : ℝ) * |(ξ 0 : ℝ)|)) *
          (|(ξ 0 : ℝ)| + (a : ℝ) / (b : ℝ) * |(ξ 1 : ℝ)|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hint_ge1 (by positivity)) hsum_ge
          (mul_nonneg (le_min zero_le_one (by positivity)) (l1Norm_nonneg ξ)) (by positivity)

/-- For every $\eta > 0$, the wave operator on $\mathbb{T}^2$ has global solvability index equal
to the irrationality exponent $\mu(\eta)$. -/
theorem indGS_wave_dim1 {η : ℝ} (hη : 0 < η) :
    indGS (waveSymbol 1 η) (hasIntrinsicOrder_waveSymbol (n := 1) le_rfl hη.ne').exists_order 2 =
      TauCeti.irrationalityExponent η := by
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = η
  · rcases hrat with ⟨q, rfl⟩
    rw [TauCeti.irrationalityExponent_ratCast]
    have hle := indGS_le_of_isGS zero_le_one (isGS_one_wave_dim1_of_rat hη rfl)
    exact le_antisymm (by simpa using hle)
      (one_le_indGS_wave_of_rat le_rfl (Rat.cast_pos.mp hη))
  · have hirr : Irrational η := hrat
    have hfin : {ξ : Fin 2 → ℤ | waveSymbol 1 η ξ = 0}.Finite :=
      (Set.finite_singleton 0).subset fun ξ hξ ↦
        (waveSymbol_dim1_eq_zero_iff_of_irrational hη hirr ξ).mp hξ
    rw [indGS_eq_indGH_of_finite_zeros (hasIntrinsicOrder_waveSymbol le_rfl hη.ne') hfin]
    exact indGH_wave_dim1_of_irrational hη hirr

/-- If $\eta > 0$ is algebraic over $\mathbb{Q}$ of degree $2$, then the wave operator on
$\mathbb{T}^2$ is both GH-$2$ and GS-$2$. -/
theorem isGH_and_isGS_two_wave_dim1_of_natDegree_eq_two {η : ℝ} (hη : 0 < η)
    (halg : IsAlgebraic ℚ η) (hdeg : (minpoly ℚ η).natDegree = 2) :
    IsGH (waveSymbol 1 η) (hasIntrinsicOrder_waveSymbol (n := 1) le_rfl hη.ne').exists_order 2 2 ∧
      IsGS (waveSymbol 1 η)
        (hasIntrinsicOrder_waveSymbol (n := 1) le_rfl hη.ne').exists_order 2 2 := by
  have hirr : Irrational η := by
    intro ⟨q, hq⟩
    have hpoly : minpoly ℚ (q : ℝ) = Polynomial.X - Polynomial.C q :=
      (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C q) (by simp)
        (Polynomial.monic_X_sub_C q)).symm
    have h1 : (minpoly ℚ (q : ℝ)).natDegree = 1 := by rw [hpoly, Polynomial.natDegree_X_sub_C]
    rw [hq, hdeg] at h1; omega
  obtain ⟨_, K, hK, hKbd⟩ := liouville_approx_of_isAlgebraic halg hirr
  rw [hdeg] at hKbd
  have hgh := isGH_wave_dim1_of_approx_bound hη hirr (r := 2) (by norm_num)
    ⟨K, hK, fun p q hq ↦ by simpa [Real.rpow_two] using hKbd p q hq⟩
  exact ⟨hgh, isGS_of_isGH (by norm_num) (hasIntrinsicOrder_waveSymbol le_rfl hη.ne') hgh⟩

/-- Complete characterization of the global hypoellipticity and solvability indices for the wave
operator on $\mathbb{T}^2$. -/
theorem wave_dim1_characterization {η : ℝ} (hη : 0 < η) :
    let hord := (hasIntrinsicOrder_waveSymbol (n := 1) le_rfl hη.ne').exists_order
    (Irrational η → indGH (waveSymbol 1 η) hord 2 = TauCeti.irrationalityExponent η) ∧
    ((∃ q : ℚ, η = (q : ℝ)) → indGH (waveSymbol 1 η) hord 2 = ⊤) ∧
    (indGS (waveSymbol 1 η) hord 2 = TauCeti.irrationalityExponent η ∧
      ∀ q : ℚ, η = (q : ℝ) → IsGS (waveSymbol 1 η) hord 2 1) ∧
    (IsAlgebraic ℚ η → (minpoly ℚ η).natDegree = 2 →
      IsGH (waveSymbol 1 η) hord 2 2 ∧ IsGS (waveSymbol 1 η) hord 2 2) :=
  ⟨fun hirr ↦ indGH_wave_dim1_of_irrational hη hirr,
    fun ⟨_, hq⟩ ↦ indGH_wave_dim1_of_rat hη hq,
    ⟨indGS_wave_dim1 hη, fun _ hq ↦ isGS_one_wave_dim1_of_rat hη hq⟩,
    fun halg hdeg ↦ isGH_and_isGS_two_wave_dim1_of_natDegree_eq_two hη halg hdeg⟩

/-! ### 4. Higher-Dimensional Wave Operator on $\mathbb{T}^{n+1}$ -/

/-- When $\eta^2$ is irrational, the wave symbol vanishes only at $0$, so the global solvability
and global hypoellipticity indices coincide. -/
theorem wave_indGS_eq_indGH_of_sq_irrational {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (hsq_irr : Irrational (η ^ 2)) :
    indGS (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2 =
      indGH (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2 :=
  indGS_eq_indGH_of_finite_zeros (hasIntrinsicOrder_waveSymbol hn hη.ne')
    ((Set.finite_singleton 0).subset fun ξ hξ ↦
      (waveSymbol_eq_zero_iff_of_sq_irrational hsq_irr ξ).mp hξ)

/-- If $\eta > 0$ and both $\eta$ and $\eta^2$ are irrational, then the global hypoellipticity
index of the wave operator on $\mathbb{T}^{n+1}$ satisfies
$\mu(\eta) \le \mathrm{ind}_{GH} \le 2 \mu(\eta^2)$. -/
theorem wave_indGH_bounds_of_sq_irrational {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (_hη_irr : Irrational η) (hsq_irr : Irrational (η ^ 2)) :
    let hord := (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order
    TauCeti.irrationalityExponent η ≤ indGH (waveSymbol n η) hord 2 ∧
      indGH (waveSymbol n η) hord 2 ≤ 2 * TauCeti.irrationalityExponent (η ^ 2) := by
  refine ⟨(irrationalityExponent_le_indGS_wave hn hη).trans
    (indGS_le_indGH (hasIntrinsicOrder_waveSymbol hn hη.ne')), ?_⟩
  by_cases htop : TauCeti.irrationalityExponent (η ^ 2) = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  · set μ : ℝ := (TauCeti.irrationalityExponent (η ^ 2)).toReal
    have hμ_eq : ENNReal.ofReal μ = TauCeti.irrationalityExponent (η ^ 2) :=
      ENNReal.ofReal_toReal htop
    have hμ_ge : 2 ≤ μ := two_le_toReal_irrationalityExponent hsq_irr htop
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδr : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    obtain ⟨A, hA, hAbd⟩ := exists_const_abs_sub_div_ge_of_irrationalityExponent_le hsq_irr
      (le_of_eq hμ_eq.symm) (by linarith : 0 < (δ : ℝ) / 2)
    have hgh : IsGH (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2
        (2 * μ + (δ : ℝ)) := by
      rw [isGH_iff_finite_zeros_and_lower_bound (by linarith)
        (hasIntrinsicOrder_waveSymbol hn hη.ne')]
      refine ⟨(Set.finite_singleton 0).subset fun ξ hξ ↦
        (waveSymbol_eq_zero_iff_of_sq_irrational hsq_irr ξ).mp hξ, min 1 A,
        lt_min zero_lt_one hA, fun ξ hξ _ ↦ ?_⟩
      let S : ℤ := ∑ j : Fin n, (ξ j.succ) ^ 2
      have hS_cast : (S : ℝ) = ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := by simp [S]
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      by_cases hS0 : S = 0
      · have hsucc : ∀ j : Fin n, ξ j.succ = 0 := fun j ↦ by
          have hle : (ξ j.succ) ^ 2 ≤ S :=
            Finset.single_le_sum (f := fun i : Fin n ↦ (ξ i.succ) ^ 2)
              (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
          exact sq_eq_zero_iff.mp (le_antisymm (hle.trans hS0.le) (sq_nonneg _))
        have hl1 : l1Norm ξ = |(ξ 0 : ℝ)| := by rw [l1Norm_def, Fin.sum_univ_succ]; simp [hsucc]
        have hnorm : ‖waveSymbol n η ξ‖ = (l1Norm ξ) ^ 2 := by
          rw [norm_waveSymbol, ← hS_cast, hS0, Int.cast_zero, mul_zero, zero_sub, abs_neg,
            abs_of_nonneg (sq_nonneg _), hl1, sq_abs]
        calc min 1 A * (l1Norm ξ) ^ (2 - (2 * μ + (δ : ℝ)))
            ≤ 1 * (l1Norm ξ) ^ (2 - (2 * μ + (δ : ℝ))) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (l1Norm_nonneg ξ) _)
          _ = (l1Norm ξ) ^ (2 - (2 * μ + (δ : ℝ))) := one_mul _
          _ ≤ (l1Norm ξ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_l1Norm_of_ne_zero hξ) (by linarith)
          _ = ‖waveSymbol n η ξ‖ := by rw [Real.rpow_two, hnorm]
      · have hS_pos : (0 : ℝ) < (S : ℝ) :=
          Int.cast_pos.mpr (lt_of_le_of_ne hS_nonneg (Ne.symm hS0))
        have hbd := hAbd ((ξ 0) ^ 2) S hS0
        rw [abs_of_pos hS_pos] at hbd; push_cast at hbd
        have hfact : ‖waveSymbol n η ξ‖ = (S : ℝ) * |η ^ 2 - (ξ 0 : ℝ) ^ 2 / (S : ℝ)| := by
          rw [norm_waveSymbol, ← hS_cast]
          calc |η ^ 2 * (S : ℝ) - (ξ 0 : ℝ) ^ 2|
              = |(S : ℝ) * (η ^ 2 - (ξ 0 : ℝ) ^ 2 / (S : ℝ))| := by
                congr 1; field_simp [hS_pos.ne']
            _ = |(S : ℝ)| * |η ^ 2 - (ξ 0 : ℝ) ^ 2 / (S : ℝ)| := abs_mul _ _
            _ = _ := by rw [abs_of_pos hS_pos]
        have hS_le : (S : ℝ) ≤ (l1Norm ξ) ^ 2 :=
          (by rw [l2NormSq_def, Fin.sum_univ_succ, hS_cast]; linarith [sq_nonneg (ξ 0 : ℝ)] :
            (S : ℝ) ≤ l2NormSq ξ).trans (l2NormSq_le_l1Norm_sq ξ)
        have hrpow_ge : (l1Norm ξ) ^ (2 - (2 * μ + (δ : ℝ))) ≤
            (S : ℝ) ^ (1 - (μ + (δ : ℝ) / 2)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos hS_pos hS_le (by linarith :
            1 - (μ + (δ : ℝ) / 2) ≤ 0)
          rw [← Real.rpow_two, ← Real.rpow_mul (l1Norm_nonneg ξ)] at h1
          rwa [show (2 : ℝ) * (1 - (μ + (δ : ℝ) / 2)) = 2 - (2 * μ + (δ : ℝ)) by ring] at h1
        have hS_mul : (S : ℝ) * (A / (S : ℝ) ^ (μ + (δ : ℝ) / 2)) =
            A * (S : ℝ) ^ (1 - (μ + (δ : ℝ) / 2)) := by
          rw [mul_div_assoc', div_eq_mul_inv, ← Real.rpow_neg hS_pos.le, mul_comm A, mul_assoc,
            mul_comm A, ← mul_assoc]
          congr 1
          nth_rw 1 [← Real.rpow_one (S : ℝ)]
          rw [← Real.rpow_add hS_pos, sub_eq_add_neg]
        calc min 1 A * (l1Norm ξ) ^ (2 - (2 * μ + (δ : ℝ)))
            ≤ A * (l1Norm ξ) ^ (2 - (2 * μ + (δ : ℝ))) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (l1Norm_nonneg ξ) _)
          _ ≤ A * (S : ℝ) ^ (1 - (μ + (δ : ℝ) / 2)) := mul_le_mul_of_nonneg_left hrpow_ge hA.le
          _ = (S : ℝ) * (A / (S : ℝ) ^ (μ + (δ : ℝ) / 2)) := hS_mul.symm
          _ ≤ (S : ℝ) * |η ^ 2 - (ξ 0 : ℝ) ^ 2 / (S : ℝ)| :=
              mul_le_mul_of_nonneg_left hbd hS_pos.le
          _ = ‖waveSymbol n η ξ‖ := hfact.symm
    calc indGH (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2
        ≤ ENNReal.ofReal (2 * μ + (δ : ℝ)) := indGH_le_of_isGH (by linarith) hgh
      _ = ENNReal.ofReal (2 * μ) + ENNReal.ofReal (δ : ℝ) :=
          ENNReal.ofReal_add (by linarith) hδr.le
      _ = 2 * TauCeti.irrationalityExponent (η ^ 2) + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hμ_eq,
            ENNReal.ofReal_coe_nnreal]

private lemma isGS_two_wave_of_sq_rat {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    {a b : ℕ} (hb : 0 < b) (hsq : η ^ 2 = (a : ℝ) / (b : ℝ)) :
    IsGS (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2 2 := by
  rw [isGS_iff_lower_bound (by norm_num) (hasIntrinsicOrder_waveSymbol hn hη.ne')]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨1 / (b : ℝ), by positivity, fun ξ _ hne ↦ ?_⟩
  rw [show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, mul_one, norm_waveSymbol, hsq]
  let m : ℤ := (a : ℤ) * (∑ j : Fin n, (ξ j.succ) ^ 2) - (b : ℤ) * (ξ 0) ^ 2
  have hm_cast : (m : ℝ) =
      (a : ℝ) * (∑ j : Fin n, (ξ j.succ : ℝ) ^ 2) - (b : ℝ) * (ξ 0 : ℝ) ^ 2 := by simp [m]
  have hfac : |(a : ℝ) / (b : ℝ) * (∑ j : Fin n, (ξ j.succ : ℝ) ^ 2) - (ξ 0 : ℝ) ^ 2| =
      (1 / (b : ℝ)) * |(m : ℝ)| := by
    rw [hm_cast]
    calc |(a : ℝ) / (b : ℝ) * (∑ j : Fin n, (ξ j.succ : ℝ) ^ 2) - (ξ 0 : ℝ) ^ 2|
        = |(1 / (b : ℝ)) * ((a : ℝ) * (∑ j : Fin n, (ξ j.succ : ℝ) ^ 2) -
            (b : ℝ) * (ξ 0 : ℝ) ^ 2)| := by congr 1; field_simp [hb_pos.ne']
      _ = |1 / (b : ℝ)| * _ := abs_mul _ _
      _ = _ := by rw [abs_of_pos (by positivity)]
  have hm_ne : m ≠ 0 := fun h0 ↦ hne (by
    rw [← norm_eq_zero, norm_waveSymbol, hsq, hfac, h0, Int.cast_zero, abs_zero, mul_zero])
  have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
  rw [hfac]
  calc 1 / (b : ℝ) = 1 / (b : ℝ) * 1 := (mul_one _).symm
    _ ≤ 1 / (b : ℝ) * |(m : ℝ)| := mul_le_mul_of_nonneg_left hm_ge (by positivity)

/-- If $\eta > 0$ is irrational with rational square $\eta^2 = a / b$, then `waveOp n η` is GS-$2$
and satisfies $\mathrm{ind}_{GS} = 2$ for every $n \ge 1$. -/
theorem indGS_wave_of_irrational_sq_rat {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (hη_irr : Irrational η) {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) (_hcop : a.Coprime b)
    (hsq : η ^ 2 = (a : ℝ) / (b : ℝ)) :
    let hord := (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order
    indGS (waveSymbol n η) hord 2 = 2 ∧ IsGS (waveSymbol n η) hord 2 2 := by
  have hgs := isGS_two_wave_of_sq_rat hn hη hb hsq
  exact ⟨le_antisymm (by simpa using indGS_le_of_isGS (by norm_num) hgs)
    (((TauCeti.two_le_irrationalityExponent_iff η).mpr hη_irr).trans
      (irrationalityExponent_le_indGS_wave hn hη)), hgs⟩

private lemma waveSymbol_eq_zero_iff_nat_of_sq_rat {n : ℕ} {η : ℝ} {a b : ℕ} (hb : 0 < b)
    (hsq : η ^ 2 = (a : ℝ) / (b : ℝ)) (ξ : Fin (n + 1) → ℤ) :
    waveSymbol n η ξ = 0 ↔
      b * (ξ 0).natAbs ^ 2 = a * ∑ j : Fin n, (ξ j.succ).natAbs ^ 2 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [waveSymbol_eq_zero_iff, hsq]
  have hsq_eq : ∀ z : ℤ, (z : ℝ) ^ 2 = ((z.natAbs ^ 2 : ℕ) : ℝ) := fun z ↦ by
    push_cast; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have hsum_eq : ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 =
      ((∑ j : Fin n, (ξ j.succ).natAbs ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ hsq_eq (ξ j.succ)
  rw [hsq_eq (ξ 0), hsum_eq]
  constructor
  · intro h
    have hmul : (b : ℝ) * ((ξ 0).natAbs ^ 2 : ℕ) =
        (a : ℝ) * (∑ j : Fin n, (ξ j.succ).natAbs ^ 2 : ℕ) := by
      have := congrArg (fun x : ℝ ↦ (b : ℝ) * x) h; field_simp [hb_pos.ne'] at this; linarith
    exact_mod_cast hmul
  · intro h
    have hreal : (b : ℝ) * ((ξ 0).natAbs ^ 2 : ℕ) =
        (a : ℝ) * (∑ j : Fin n, (ξ j.succ).natAbs ^ 2 : ℕ) := by exact_mod_cast h
    field_simp [hb_pos.ne']; linarith

private lemma indGH_eq_top_of_infinite_zeros {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (hinf : {ξ : Fin (n + 1) → ℤ | waveSymbol n η ξ = 0}.Infinite) :
    indGH (waveSymbol n η) (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2 = ⊤ :=
  (indGH_eq_top_iff _ _ _).mpr fun _ hr hgh ↦
    hinf ((isGH_iff_finite_zeros_and_lower_bound hr
      (hasIntrinsicOrder_waveSymbol hn hη.ne')).mp hgh).1

/-- For $n \ge 4$ and irrational $\eta > 0$ with rational square $\eta^2 = a / b$, Lagrange's
four-square theorem yields infinitely many zeros of `waveSymbol n η`, so
$\mathrm{ind}_{GH} = \infty$. -/
theorem indGH_wave_eq_top_of_four_le {n : ℕ} (hn4 : 4 ≤ n) {η : ℝ} (hη : 0 < η)
    (_hη_irr : Irrational η) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (_hcop : a.Coprime b)
    (hsq : η ^ 2 = (a : ℝ) / (b : ℝ)) :
    indGH (waveSymbol n η)
      (hasIntrinsicOrder_waveSymbol (by omega) hη.ne').exists_order 2 = ⊤ := by
  obtain ⟨u₁, u₂, u₃, u₄, hu⟩ := Nat.sum_four_squares (a * b)
  let f : ℕ → Fin (n + 1) → ℤ := fun k i ↦
    if i.val = 0 then ((a * (k + 1) : ℕ) : ℤ)
    else if i.val = 1 then ((u₁ * (k + 1) : ℕ) : ℤ)
    else if i.val = 2 then ((u₂ * (k + 1) : ℕ) : ℤ)
    else if i.val = 3 then ((u₃ * (k + 1) : ℕ) : ℤ)
    else if i.val = 4 then ((u₄ * (k + 1) : ℕ) : ℤ)
    else 0
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have h0 : ((a * (k₁ + 1) : ℕ) : ℤ) = ((a * (k₂ + 1) : ℕ) : ℤ) := by simpa [f] using congrFun h 0
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left ha (Int.ofNat.inj h0))
  have hf_zero : ∀ k : ℕ, waveSymbol n η (f k) = 0 := by
    intro k
    rw [waveSymbol_eq_zero_iff_nat_of_sq_rat hb hsq]
    have h0 : (f k 0).natAbs = a * (k + 1) := by
      change (((a * (k + 1) : ℕ) : ℤ)).natAbs = _; exact Int.natAbs_natCast _
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    let i₃ : Fin n := ⟨3, by omega⟩
    let S : Finset (Fin n) := {i₀, i₁, i₂, i₃}
    have hsum : ∑ j : Fin n, (f k j.succ).natAbs ^ 2 =
        (u₁ * (k + 1)) ^ 2 + (u₂ * (k + 1)) ^ 2 + (u₃ * (k + 1)) ^ 2 + (u₄ * (k + 1)) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
        have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
        have h03 : i₀ ≠ i₃ := by simp [i₀, i₃, Fin.ext_iff]
        have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
        have h13 : i₁ ≠ i₃ := by simp [i₁, i₃, Fin.ext_iff]
        have h23 : i₂ ≠ i₃ := by simp [i₂, i₃, Fin.ext_iff]
        have hf0 : (f k i₀.succ).natAbs = u₁ * (k + 1) := by
          rw [show f k i₀.succ = ((u₁ * (k + 1) : ℕ) : ℤ) by simp [f, i₀], Int.natAbs_natCast]
        have hf1 : (f k i₁.succ).natAbs = u₂ * (k + 1) := by
          rw [show f k i₁.succ = ((u₂ * (k + 1) : ℕ) : ℤ) by simp [f, i₁], Int.natAbs_natCast]
        have hf2 : (f k i₂.succ).natAbs = u₃ * (k + 1) := by
          rw [show f k i₂.succ = ((u₃ * (k + 1) : ℕ) : ℤ) by simp [f, i₂], Int.natAbs_natCast]
        have hf3 : (f k i₃.succ).natAbs = u₄ * (k + 1) := by
          rw [show f k i₃.succ = ((u₄ * (k + 1) : ℕ) : ℤ) by simp [f, i₃], Int.natAbs_natCast]
        simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true,
          hf0, hf1, hf2, hf3]; ring
      · intro j _ hjS
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hjS
        have hv0 : j.val ≠ 0 := fun h ↦ hjS.1 (Fin.ext h)
        have hv1 : j.val ≠ 1 := fun h ↦ hjS.2.1 (Fin.ext h)
        have hv2 : j.val ≠ 2 := fun h ↦ hjS.2.2.1 (Fin.ext h)
        have hv3 : j.val ≠ 3 := fun h ↦ hjS.2.2.2 (Fin.ext h)
        rw [show f k j.succ = 0 by simp [f, hv0, hv1, hv2, hv3], Int.natAbs_zero,
          zero_pow two_ne_zero]
    rw [h0, hsum]; nlinarith
  exact indGH_eq_top_of_infinite_zeros (by omega) hη
    ((Set.infinite_univ.image hf_inj.injOn).mono (by rintro _ ⟨k, _, rfl⟩; exact hf_zero k))

/-- Sharp classification for $n = 3$ with irrational $\eta > 0$ and $\eta^2 = a / b$
($\gcd(a, b) = 1$): global hypoellipticity of `waveOp 3 η` holds with index $2$ (and GH-$2$) if
and only if $a b$ is exceptional in the Gauss–Legendre three-square theorem
($a b = 4^k (8 l + 7)$); otherwise $\mathrm{ind}_{GH} = \infty$. -/
theorem wave_dim3_sq_rat_char {η : ℝ} (hη : 0 < η) (hη_irr : Irrational η)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (hsq : η ^ 2 = (a : ℝ) / (b : ℝ)) :
    let hord := (hasIntrinsicOrder_waveSymbol (n := 3) (by omega) hη.ne').exists_order
    ((a * b).IsThreeSquareExceptional →
      IsGH (waveSymbol 3 η) hord 2 2 ∧ indGH (waveSymbol 3 η) hord 2 = 2) ∧
    (¬ (a * b).IsThreeSquareExceptional → indGH (waveSymbol 3 η) hord 2 = ⊤) := by
  have hn : (1 : ℕ) ≤ 3 := by omega
  have hgs := indGS_wave_of_irrational_sq_rat hn hη hη_irr ha hb hcop hsq
  constructor
  · intro hex
    have hfin : {ξ : Fin 4 → ℤ | waveSymbol 3 η ξ = 0}.Finite := by
      refine (Set.finite_singleton 0).subset fun ξ h0 ↦ ?_
      rw [Set.mem_ofPred_eq, waveSymbol_eq_zero_iff_nat_of_sq_rat hb hsq, Fin.sum_univ_three] at h0
      change b * (ξ 0).natAbs ^ 2 =
        a * ((ξ 1).natAbs ^ 2 + (ξ 2).natAbs ^ 2 + (ξ 3).natAbs ^ 2) at h0
      have hx0 : (ξ 0).natAbs = 0 := by
        by_contra hne
        have hex_mul := (Nat.sq_mul_isThreeSquareExceptional_iff hne (a * b)).mpr hex
        refine hex_mul.not_isSumThreeSquares ((Nat.isSumThreeSquares_iff _).mpr ?_)
        refine ⟨a * (ξ 1).natAbs, a * (ξ 2).natAbs, a * (ξ 3).natAbs, ?_⟩
        have hmul := congrArg (fun t : ℕ ↦ a * t) h0
        nlinarith
      have hsum0 : (ξ 1).natAbs ^ 2 + (ξ 2).natAbs ^ 2 + (ξ 3).natAbs ^ 2 = 0 := by
        rw [hx0, zero_pow two_ne_zero, mul_zero] at h0
        exact (Nat.mul_eq_zero.mp h0.symm).resolve_left ha.ne'
      have h1 : (ξ 1).natAbs = 0 := by nlinarith
      have h2 : (ξ 2).natAbs = 0 := by nlinarith
      have h3 : (ξ 3).natAbs = 0 := by nlinarith
      ext j; fin_cases j
      · exact Int.natAbs_eq_zero.mp hx0
      · exact Int.natAbs_eq_zero.mp h1
      · exact Int.natAbs_eq_zero.mp h2
      · exact Int.natAbs_eq_zero.mp h3
    refine ⟨(isGH_iff_isGS_of_finite_zeros (by norm_num)
        (hasIntrinsicOrder_waveSymbol hn hη.ne') hfin).mpr hgs.2, ?_⟩
    rw [← indGS_eq_indGH_of_finite_zeros (hasIntrinsicOrder_waveSymbol hn hη.ne') hfin]
    exact hgs.1
  · intro hnotex
    obtain ⟨u₁, u₂, u₃, hu⟩ := (Nat.exists_sq_add_sq_add_sq_iff (a * b)).mpr
      (by simpa [Nat.isThreeSquareExceptional_iff] using hnotex)
    let f : ℕ → Fin 4 → ℤ := fun k ↦
      ![((a * (k + 1) : ℕ) : ℤ), ((u₁ * (k + 1) : ℕ) : ℤ),
        ((u₂ * (k + 1) : ℕ) : ℤ), ((u₃ * (k + 1) : ℕ) : ℤ)]
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
      Nat.succ.inj (Nat.eq_of_mul_eq_mul_left ha
        (Int.ofNat.inj (by simpa [f] using congrFun h 0)))
    have hf_zero : ∀ k : ℕ, waveSymbol 3 η (f k) = 0 := fun k ↦ by
      rw [waveSymbol_eq_zero_iff_nat_of_sq_rat hb hsq, Fin.sum_univ_three]
      change b * (a * (k + 1)) ^ 2 =
        a * ((u₁ * (k + 1)) ^ 2 + (u₂ * (k + 1)) ^ 2 + (u₃ * (k + 1)) ^ 2)
      nlinarith
    exact indGH_eq_top_of_infinite_zeros hn hη
      ((Set.infinite_univ.image hf_inj.injOn).mono (by rintro _ ⟨k, _, rfl⟩; exact hf_zero k))

/-- Counterexample on $\mathbb{T}^4$ ($n = 3$) with speed $\eta = \sqrt{7}$ (prime $\lambda = 7$):
`waveOp 3 (Real.sqrt 7)` is GH-$2$ with $\mathrm{ind}_{GH} = 2 \ne \infty$. -/
theorem wave_dim3_sqrt_seven_counterexample :
    let η : ℝ := Real.sqrt 7
    let hη : 0 < η := Real.sqrt_pos.mpr (by norm_num)
    let hord := (hasIntrinsicOrder_waveSymbol (n := 3) (by omega) hη.ne').exists_order
    Nat.Prime 7 ∧ 0 < η ∧ Irrational η ∧ η ^ 2 = (7 : ℝ) / (1 : ℝ) ∧ Nat.Coprime 7 1 ∧
      IsGH (waveSymbol 3 η) hord 2 2 ∧
      indGH (waveSymbol 3 η) hord 2 = 2 ∧
      indGH (waveSymbol 3 η) hord 2 ≠ ⊤ := by
  have hη : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hirr : Irrational (Real.sqrt 7) := by
    rw [show Real.sqrt 7 = ((7 : ℕ) : ℝ) ^ ((2 : ℕ) : ℝ)⁻¹ by rw [Real.sqrt_eq_rpow]; norm_num]
    exact irrational_rpow_prime_inv (d := 2) (lam := 7) le_rfl Nat.prime_seven
  have hsq : (Real.sqrt 7) ^ 2 = (7 : ℝ) / (1 : ℝ) := by rw [div_one, Real.sq_sqrt (by norm_num)]
  have hsq' : (Real.sqrt 7) ^ 2 = ((7 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by simp [hsq]
  have hchar := (wave_dim3_sq_rat_char hη hirr (by norm_num : 0 < 7) one_pos
    (Nat.coprime_one_right 7) hsq').1 (by simpa using Nat.isThreeSquareExceptional_seven)
  exact ⟨Nat.prime_seven, hη, hirr, hsq, Nat.coprime_one_right 7, hchar.1, hchar.2,
    by rw [hchar.2]; norm_num⟩

private lemma padicValNat_eq_factorization {q m : ℕ} (hq : q.Prime) (_hm : m ≠ 0) :
    padicValNat q m = m.factorization q :=
  Nat.padicValNat_def.trans (Nat.factorization_def m hq).symm

/-- Classification for $n = 2$ with irrational $\eta > 0$ and $\eta^2 = a / b$
($\gcd(a, b) = 1$): `waveOp 2 η` is GH-$2$ with $\mathrm{ind}_{GH} = 2$ if and only if some prime
$q \equiv 3 \pmod{4}$ divides $a$ or $b$ to an odd power; otherwise $\mathrm{ind}_{GH} = \infty$. -/
theorem wave_dim2_sq_rat_char {η : ℝ} (hη : 0 < η) (hη_irr : Irrational η)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (hsq : η ^ 2 = (a : ℝ) / (b : ℝ)) :
    let hord := (hasIntrinsicOrder_waveSymbol (n := 2) (by omega) hη.ne').exists_order
    let P : Prop := ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧
      (Odd (padicValNat q a) ∨ Odd (padicValNat q b))
    (P → IsGH (waveSymbol 2 η) hord 2 2 ∧ indGH (waveSymbol 2 η) hord 2 = 2) ∧
    (¬ P → indGH (waveSymbol 2 η) hord 2 = ⊤) := by
  have hn : (1 : ℕ) ≤ 2 := by omega
  have hgs := indGS_wave_of_irrational_sq_rat hn hη hη_irr ha hb hcop hsq
  have hval_odd : ∀ q : ℕ, q.Prime →
      ((Odd (padicValNat q a) ∨ Odd (padicValNat q b)) ↔ Odd (padicValNat q (a * b))) := by
    intro q hq
    rw [padicValNat_eq_factorization hq ha.ne', padicValNat_eq_factorization hq hb.ne',
      padicValNat_eq_factorization hq (Nat.mul_pos ha hb).ne',
      Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    by_cases hqa : q ∣ a
    · have hnqb : ¬ q ∣ b := fun hqb ↦ hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)
      rw [Nat.factorization_eq_zero_of_not_dvd hnqb, add_zero]; simp
    · rw [Nat.factorization_eq_zero_of_not_dvd hqa, zero_add]; simp
  constructor
  · rintro ⟨q, hq, hq4, hodd_ab⟩
    have hodd : Odd (padicValNat q (a * b)) := (hval_odd q hq).mp hodd_ab
    have hfin : {ξ : Fin 3 → ℤ | waveSymbol 2 η ξ = 0}.Finite := by
      refine (Set.finite_singleton 0).subset fun ξ h0 ↦ ?_
      rw [Set.mem_ofPred_eq, waveSymbol_eq_zero_iff_nat_of_sq_rat hb hsq, Fin.sum_univ_two] at h0
      change b * (ξ 0).natAbs ^ 2 = a * ((ξ 1).natAbs ^ 2 + (ξ 2).natAbs ^ 2) at h0
      have hx0 : (ξ 0).natAbs = 0 := by
        by_contra hne
        have hmul : (a * b) * (ξ 0).natAbs ^ 2 =
            (a * (ξ 1).natAbs) ^ 2 + (a * (ξ 2).natAbs) ^ 2 := by
          have := congrArg (fun t : ℕ ↦ a * t) h0; nlinarith
        have hq_dvd_ab : q ∣ a * b := by
          by_contra hnd
          rw [padicValNat_eq_factorization hq (Nat.mul_pos ha hb).ne',
            Nat.factorization_eq_zero_of_not_dvd hnd] at hodd
          exact Nat.not_odd_zero hodd
        have hq_mem : q ∈ ((a * b) * (ξ 0).natAbs ^ 2).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_left hq_dvd_ab _, by positivity⟩
        have heven_val := (Nat.eq_sq_add_sq_iff.mp
          ⟨a * (ξ 1).natAbs, a * (ξ 2).natAbs, hmul⟩) q hq_mem hq4
        rw [padicValNat_eq_factorization hq (by positivity),
          Nat.factorization_mul (Nat.mul_pos ha hb).ne' (pow_ne_zero 2 hne),
          Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          ← padicValNat_eq_factorization hq (Nat.mul_pos ha hb).ne'] at heven_val
        rcases hodd with ⟨k, hk⟩
        exact (Nat.not_even_iff_odd.mpr ⟨k + (ξ 0).natAbs.factorization q, by omega⟩) heven_val
      have hsum0 : (ξ 1).natAbs ^ 2 + (ξ 2).natAbs ^ 2 = 0 := by
        rw [hx0, zero_pow two_ne_zero, mul_zero] at h0
        exact (Nat.mul_eq_zero.mp h0.symm).resolve_left ha.ne'
      have h1 : (ξ 1).natAbs = 0 := by nlinarith
      have h2 : (ξ 2).natAbs = 0 := by nlinarith
      ext j; fin_cases j
      · exact Int.natAbs_eq_zero.mp hx0
      · exact Int.natAbs_eq_zero.mp h1
      · exact Int.natAbs_eq_zero.mp h2
    refine ⟨(isGH_iff_isGS_of_finite_zeros (by norm_num)
        (hasIntrinsicOrder_waveSymbol hn hη.ne') hfin).mpr hgs.2, ?_⟩
    rw [← indGS_eq_indGH_of_finite_zeros (hasIntrinsicOrder_waveSymbol hn hη.ne') hfin]
    exact hgs.1
  · intro hnotP
    obtain ⟨u₁, u₂, hu⟩ := Nat.eq_sq_add_sq_iff.mpr fun q hqmem hq4 ↦ by
      have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
      by_contra hnoteven
      exact hnotP ⟨q, hq, hq4, (hval_odd q hq).mpr (Nat.not_even_iff_odd.mp hnoteven)⟩
    let f : ℕ → Fin 3 → ℤ := fun k ↦
      ![((a * (k + 1) : ℕ) : ℤ), ((u₁ * (k + 1) : ℕ) : ℤ), ((u₂ * (k + 1) : ℕ) : ℤ)]
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
      Nat.succ.inj (Nat.eq_of_mul_eq_mul_left ha
        (Int.ofNat.inj (by simpa [f] using congrFun h 0)))
    have hf_zero : ∀ k : ℕ, waveSymbol 2 η (f k) = 0 := fun k ↦ by
      rw [waveSymbol_eq_zero_iff_nat_of_sq_rat hb hsq, Fin.sum_univ_two]
      change b * (a * (k + 1)) ^ 2 = a * ((u₁ * (k + 1)) ^ 2 + (u₂ * (k + 1)) ^ 2)
      nlinarith
    exact indGH_eq_top_of_infinite_zeros hn hη
      ((Set.infinite_univ.image hf_inj.injOn).mono (by rintro _ ⟨k, _, rfl⟩; exact hf_zero k))

/-- For rational speed $q > 0$ and any $n \ge 1$, the wave operator on $\mathbb{T}^{n+1}$
satisfies $\mathrm{ind}_{GH} = \infty$, $1 \le \mathrm{ind}_{GS} \le 2$, and is GS-$2$. -/
theorem wave_rat_char {n : ℕ} (hn : 1 ≤ n) {q : ℚ} (hq : 0 < q) :
    let hord := (hasIntrinsicOrder_waveSymbol hn (Rat.cast_pos.mpr hq).ne').exists_order
    indGH (waveSymbol n (q : ℝ)) hord 2 = ⊤ ∧
      (1 : ℝ≥0∞) ≤ indGS (waveSymbol n (q : ℝ)) hord 2 ∧
      indGS (waveSymbol n (q : ℝ)) hord 2 ≤ 2 ∧
      IsGS (waveSymbol n (q : ℝ)) hord 2 2 := by
  obtain ⟨ha, hb, hqeq⟩ := rat_pos_eq_nat_div hq
  have hη : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  have hsq : (q : ℝ) ^ 2 = (((q.num.natAbs ^ 2 : ℕ) : ℝ)) / (((q.den ^ 2 : ℕ) : ℝ)) := by
    rw [hqeq, div_pow]; push_cast; rfl
  have hgs2 := isGS_two_wave_of_sq_rat hn hη (pow_pos hb 2) hsq
  exact ⟨by simpa only [hqeq] using indGH_wave_rat_eq_top hn ha hb,
    one_le_indGS_wave_of_rat hn hq, by simpa using indGS_le_of_isGS (by norm_num) hgs2, hgs2⟩

/-! ### 5. Unconditional Bounds, Counterexamples, and Sharp GH Criteria -/

/-- Unconditional solvability bounds: for every $n \ge 1$ and $\eta > 0$,
$\mu(\eta) \le \mathrm{ind}_{GS} \le 2 \mu(\eta^2)$. -/
theorem wave_indGS_bounds {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    let hord := (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order
    TauCeti.irrationalityExponent η ≤ indGS (waveSymbol n η) hord 2 ∧
      indGS (waveSymbol n η) hord 2 ≤ 2 * TauCeti.irrationalityExponent (η ^ 2) := by
  refine ⟨irrationalityExponent_le_indGS_wave hn hη, ?_⟩
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = η
  · rcases hrat with ⟨q, rfl⟩
    rw [show (q : ℝ) ^ 2 = ((q ^ 2 : ℚ) : ℝ) by push_cast; rfl,
      TauCeti.irrationalityExponent_ratCast, mul_one]
    exact (wave_rat_char hn (Rat.cast_pos.mp hη)).2.2.1
  · have hirr : Irrational η := hrat
    by_cases hsq_rat : ∃ q : ℚ, (q : ℝ) = η ^ 2
    · rcases hsq_rat with ⟨q, hqeq⟩
      obtain ⟨ha, hb, hqdiv⟩ := rat_pos_eq_nat_div (Rat.cast_pos.mp (by rw [hqeq]; positivity))
      rw [← hqeq, TauCeti.irrationalityExponent_ratCast, mul_one,
        (indGS_wave_of_irrational_sq_rat hn hη hirr ha hb q.reduced (hqeq.symm.trans hqdiv)).1]
    · have hsq_irr : Irrational (η ^ 2) := hsq_rat
      rw [wave_indGS_eq_indGH_of_sq_irrational hn hη hsq_irr]
      exact (wave_indGH_bounds_of_sq_irrational hn hη hirr hsq_irr).2

/-- Whenever `waveOp n η` is globally hypoelliptic, its global hypoellipticity index satisfies
$\mu(\eta) \le \mathrm{ind}_{GH} \le 2 \mu(\eta^2)$. -/
theorem wave_indGH_bounds_of_isGloballyHypoelliptic {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (hgh : TorusDistribution.IsGloballyHypoelliptic (waveOp n η)) :
    let hord := (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order
    TauCeti.irrationalityExponent η ≤ indGH (waveSymbol n η) hord 2 ∧
      indGH (waveSymbol n η) hord 2 ≤ 2 * TauCeti.irrationalityExponent (η ^ 2) := by
  dsimp only
  have hlt := (isGloballyHypoelliptic_waveOp_iff_indGH_lt_top hn hη.ne').mp hgh
  rw [← indGS_eq_indGH_of_indGH_lt_top (hasIntrinsicOrder_waveSymbol hn hη.ne') hlt]
  exact wave_indGS_bounds hn hη

/-- Counterexample with Liouville speed: for $\eta = \text{liouvilleNumber } 2$, both $\eta$ and
$\eta^2$ are irrational, yet `waveOp n η` fails to be globally hypoelliptic for every $n \ge 1$. -/
theorem wave_liouville_not_isGloballyHypoelliptic_counterexample {n : ℕ} (hn : 1 ≤ n) :
    0 < liouvilleNumber 2 ∧
      Irrational (liouvilleNumber 2) ∧
      Irrational ((liouvilleNumber 2) ^ 2) ∧
      ¬ TorusDistribution.IsGloballyHypoelliptic (waveOp n (liouvilleNumber 2)) := by
  have hL : Liouville (liouvilleNumber 2) := liouville_liouvilleNumber (by norm_num)
  have hpos : 0 < liouvilleNumber 2 :=
    (LiouvilleNumber.summable (by norm_num)).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  have hsq_irr : Irrational ((liouvilleNumber 2) ^ 2) := by
    rintro ⟨q, hq⟩
    let P : Polynomial ℤ := Polynomial.C (q.den : ℤ) * Polynomial.X ^ 2 - Polynomial.C q.num
    refine hL.transcendental ⟨P, fun h0 ↦ ?_, ?_⟩
    · have hc := congrArg (fun f : Polynomial ℤ ↦ f.coeff 2) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ↓reduceIte, mul_one, Polynomial.coeff_C, OfNat.ofNat_ne_zero, sub_zero,
        Polynomial.coeff_zero] at hc
      exact q.pos.ne' (Int.ofNat.inj hc)
    · have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      simp [P, ← hq, Rat.cast_def]; field_simp [hden]; ring
  have hnotgh : ¬ TorusDistribution.IsGloballyHypoelliptic (waveOp n (liouvilleNumber 2)) := by
    rw [isGloballyHypoelliptic_waveOp_iff_indGH_lt_top hn hpos.ne']
    have hge : ⊤ ≤ indGH (waveSymbol n (liouvilleNumber 2))
        (hasIntrinsicOrder_waveSymbol hn hpos.ne').exists_order 2 := by
      rw [← (TauCeti.irrationalityExponent_eq_top_iff _).mpr hL]
      exact (irrationalityExponent_le_indGS_wave hn hpos).trans
        (indGS_le_indGH (hasIntrinsicOrder_waveSymbol hn hpos.ne'))
    rw [eq_top_iff.mpr hge]; exact lt_irrefl ⊤
  exact ⟨hpos, hL.irrational, hsq_irr, hnotgh⟩

/-- Counterexample on $\mathbb{T}^4$ ($n = 3$) with speed $\eta = \sqrt{7}$:
`waveOp 3 (Real.sqrt 7)` is globally hypoelliptic even though $n \ge 3$, $\eta \notin \mathbb{Q}$,
and $\eta^2 = 7 \in \mathbb{Q}$. -/
theorem wave_dim3_sqrt_seven_isGloballyHypoelliptic_counterexample :
    TorusDistribution.IsGloballyHypoelliptic (waveOp 3 (Real.sqrt 7)) := by
  have hη : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  rw [isGloballyHypoelliptic_waveOp_iff_indGH_lt_top (n := 3) (by norm_num) hη.ne',
    wave_dim3_sqrt_seven_counterexample.2.2.2.2.2.2.1]
  exact ENNReal.ofNat_lt_top

/-- For every $n \ge 1$ and positive rational speed $q$, `waveOp n (q : ℝ)` is not globally
hypoelliptic. -/
theorem not_isGloballyHypoelliptic_waveOp_of_rat {n : ℕ} (hn : 1 ≤ n) {q : ℚ} (hq : 0 < q) :
    ¬ TorusDistribution.IsGloballyHypoelliptic (waveOp n (q : ℝ)) := by
  rw [isGloballyHypoelliptic_waveOp_iff_indGH_lt_top hn (Rat.cast_pos.mpr hq).ne',
    (wave_rat_char hn hq).1]
  exact lt_irrefl ⊤

/-- Sharp global hypoellipticity criterion for irrational speed $\eta > 0$ with rational square
$\eta^2 = a / b$ ($\gcd(a, b) = 1$): `waveOp n η` is globally hypoelliptic if and only if $n = 1$,
or $n = 2$ and some prime $q \equiv 3 \pmod{4}$ divides $a$ or $b$ to an odd power, or $n = 3$
and $a b$ is exceptional in the Gauss–Legendre three-square theorem. -/
theorem isGloballyHypoelliptic_waveOp_iff_of_irrational_sq_rat {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη : 0 < η) (hη_irr : Irrational η)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (hsq : η ^ 2 = (a : ℝ) / (b : ℝ)) :
    TorusDistribution.IsGloballyHypoelliptic (waveOp n η) ↔
      (n = 1) ∨
      (n = 2 ∧ ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧
        (Odd (padicValNat q a) ∨ Odd (padicValNat q b))) ∨
      (n = 3 ∧ (a * b).IsThreeSquareExceptional) := by
  rw [isGloballyHypoelliptic_waveOp_iff_indGH_lt_top hn hη.ne']
  by_cases hn1 : n = 1
  · subst hn1
    have halg : IsAlgebraic ℚ η := by
      let P : Polynomial ℚ := Polynomial.C (b : ℚ) * Polynomial.X ^ 2 - Polynomial.C (a : ℚ)
      refine ⟨P, fun h0 ↦ ?_, ?_⟩
      · have hc := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ↓reduceIte, mul_one, Polynomial.coeff_C, OfNat.ofNat_ne_zero, sub_zero,
          Polynomial.coeff_zero] at hc
        exact hb.ne' (Nat.cast_eq_zero.mp hc)
      · have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
        simp [P, hsq]; field_simp [hb0]; ring
    rw [indGH_wave_dim1_of_irrational hη hη_irr,
      IsAlgebraic.irrationalityExponent_eq_two halg hη_irr]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ENNReal.ofNat_lt_top⟩
  · by_cases hn2 : n = 2
    · subst hn2
      have hchar := wave_dim2_sq_rat_char hη hη_irr ha hb hcop hsq
      refine ⟨fun hlt ↦ Or.inr (Or.inl ⟨rfl, by
        by_contra hnotP; rw [hchar.2 hnotP] at hlt; exact lt_irrefl ⊤ hlt⟩), ?_⟩
      rintro (h1 | ⟨_, hP⟩ | ⟨h3, _⟩)
      · omega
      · rw [(hchar.1 hP).2]; exact ENNReal.ofNat_lt_top
      · omega
    · by_cases hn3 : n = 3
      · subst hn3
        have hchar := wave_dim3_sq_rat_char hη hη_irr ha hb hcop hsq
        refine ⟨fun hlt ↦ Or.inr (Or.inr ⟨rfl, by
          by_contra hnotex; rw [hchar.2 hnotex] at hlt; exact lt_irrefl ⊤ hlt⟩), ?_⟩
        rintro (h1 | ⟨h2, _⟩ | ⟨_, hex⟩)
        · omega
        · omega
        · rw [(hchar.1 hex).2]; exact ENNReal.ofNat_lt_top
      · rw [indGH_wave_eq_top_of_four_le (by omega) hη hη_irr ha hb hcop hsq]
        exact ⟨fun hlt ↦ absurd hlt (lt_irrefl ⊤), by rintro (h1 | ⟨h2, _⟩ | ⟨h3, _⟩) <;> omega⟩

/-- If $\eta > 0$ and $\eta^2$ are both irrational and $\mu(\eta^2) < \infty$, then `waveOp n η`
is globally hypoelliptic. -/
theorem isGloballyHypoelliptic_waveOp_of_sq_irrational_of_lt_top {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη : 0 < η) (hη_irr : Irrational η) (hsq_irr : Irrational (η ^ 2))
    (hfin : TauCeti.irrationalityExponent (η ^ 2) < ⊤) :
    TorusDistribution.IsGloballyHypoelliptic (waveOp n η) := by
  rw [isGloballyHypoelliptic_waveOp_iff_indGH_lt_top hn hη.ne']
  exact lt_of_le_of_lt (wave_indGH_bounds_of_sq_irrational hn hη hη_irr hsq_irr).2
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin)

/-- If $\eta > 0$ is a Liouville number, then `waveOp n η` is not globally hypoelliptic for any
$n \ge 1$. -/
theorem not_isGloballyHypoelliptic_waveOp_of_liouville {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη : 0 < η) (hL : Liouville η) :
    ¬ TorusDistribution.IsGloballyHypoelliptic (waveOp n η) := by
  rw [isGloballyHypoelliptic_waveOp_iff_indGH_lt_top hn hη.ne']
  have hge : ⊤ ≤ indGH (waveSymbol n η)
      (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order 2 := by
    rw [← (TauCeti.irrationalityExponent_eq_top_iff η).mpr hL]
    exact (irrationalityExponent_le_indGS_wave hn hη).trans
      (indGS_le_indGH (hasIntrinsicOrder_waveSymbol hn hη.ne'))
  rw [eq_top_iff.mpr hge]; exact lt_irrefl ⊤

/-- Bergamasco–Zani characterization on $\mathbb{T}^2$: for $\eta > 0$, `waveOp 1 η` is globally
hypoelliptic if and only if $\eta$ is irrational and not a Liouville number. -/
theorem isGloballyHypoelliptic_waveOp_dim1_iff {η : ℝ} (hη : 0 < η) :
    TorusDistribution.IsGloballyHypoelliptic (waveOp 1 η) ↔
      Irrational η ∧ ¬ Liouville η := by
  rw [isGloballyHypoelliptic_waveOp_iff_indGH_lt_top le_rfl hη.ne']
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = η
  · rcases hrat with ⟨q, rfl⟩
    rw [indGH_wave_dim1_of_rat hη rfl]
    exact ⟨fun h ↦ absurd h (lt_irrefl ⊤), fun h ↦ absurd ⟨q, rfl⟩ h.1⟩
  · have hirr : Irrational η := hrat
    rw [indGH_wave_dim1_of_irrational hη hirr, lt_top_iff_ne_top,
      ne_eq, TauCeti.irrationalityExponent_eq_top_iff]
    exact ⟨fun h ↦ ⟨hirr, h⟩, fun h ↦ h.2⟩

end Papers.arxiv_2503_17466

end
