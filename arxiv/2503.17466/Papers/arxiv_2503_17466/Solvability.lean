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

public import Papers.arxiv_2503_17466.Hypoellipticity

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Solvability with Loss of Derivatives for Torus Fourier Multipliers

This module formalizes the characterization of global solvability with loss of $r$ derivatives
(GS-$r$) and the global solvability index $\mathrm{ind}_{GS}(p(D))$ for Fourier multiplier
operators on the $n$-dimensional torus $\mathbb{T}^n = (\mathbb{R} / 2\pi\mathbb{Z})^n$, including
the Fourier characterization of the transpose kernel annihilator, comparison with global
hypoellipticity, canonical elliptic and parabolic examples with $C^k \to C^{k'}$ Sobolev
solvability, single-Sobolev-order reduction via Bessel potentials, equivalence with closed Sobolev
range, and the heat-operator counterexample showing that $p(D)$ need not map all of
$H^{k + m - r}(\mathbb{T}^n)$ into $H^k(\mathbb{T}^n)$. All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2503_17466.inTransposeKerAnnihilator_iff_fourierCoeff_eq_zero`:
  Fourier characterization of $(\ker {}^t p(D) \cap C^\infty(\mathbb{T}^n))^0$.
* `Papers.arxiv_2503_17466.isGS_iff_lower_bound_of_exists_order`,
  `Papers.arxiv_2503_17466.isGS_iff_lower_bound`:
  symbol lower-bound characterization of GS-$r$.
* `Papers.arxiv_2503_17466.isGS_of_isGH`,
  `Papers.arxiv_2503_17466.isGH_iff_isGS_of_finite_zeros`,
  `Papers.arxiv_2503_17466.indGS_le_indGH`,
  `Papers.arxiv_2503_17466.indGS_eq_indGH_of_finite_zeros`,
  `Papers.arxiv_2503_17466.indGS_eq_indGH_of_indGH_lt_top`:
  comparison between GH-$r$/$\mathrm{ind}_{GH}$ and GS-$r$/$\mathrm{ind}_{GS}$.
* `Papers.arxiv_2503_17466.isGS_zero_of_isEllipticSymbol`,
  `Papers.arxiv_2503_17466.indGS_eq_zero_of_isEllipticSymbol`,
  `Papers.arxiv_2503_17466.indGS_laplacian_eq_zero`,
  `Papers.arxiv_2503_17466.isGS_one_heat`,
  `Papers.arxiv_2503_17466.indGS_heat_eq_one`,
  `Papers.arxiv_2503_17466.exists_contDiff_sol_of_isGS_contDiff`,
  `Papers.arxiv_2503_17466.exists_contDiff_sol_heatOp`:
  elliptic, Laplacian, and heat-operator solvability and $C^k \to C^{k'}$ Sobolev embedding
  consequences.
* `Papers.arxiv_2503_17466.not_isGS_of_infinite_upper_bound`,
  `Papers.arxiv_2503_17466.le_indGS_of_infinite_upper_bound`,
  `Papers.arxiv_2503_17466.indGS_eq_iff`:
  lower bounds and exact symbol characterization of $\mathrm{ind}_{GS}(p(D))$.
* `Papers.arxiv_2503_17466.isGS_iff_exists_sobolev_order`:
  single-Sobolev-order reduction via Bessel potentials.
* `Papers.arxiv_2503_17466.isGS_iff_forall_isClosed_sobolevRange`,
  `Papers.arxiv_2503_17466.isGS_tfae`,
  `Papers.arxiv_2503_17466.heatOp_not_maps_all_sobolev_to_sobolev`,
  `Papers.arxiv_2503_17466.not_isClosed_sobolevRange_of_infinite_upper_bound`,
  `Papers.arxiv_2503_17466.not_isClosed_sobolevRange_of_lt_indGS`:
  closed-range equivalence, three-way TFAE characterization, failure of global boundedness on
  $H^{k + m - r}(\mathbb{T}^n)$ for the heat operator, and non-closed range below
  $\mathrm{ind}_{GS}$.

## Source correspondence

* `main_v2.tex` (`arXiv:2503.17466`):
  * Introduction Theorem 1.2 and Section 3 (Remark 3.2, Lemma 3.3 `equivalence_ker0`,
    Theorem 3.4 `theoGS`, Corollary 3.5 `coroGHimpliesGS`, Example 3.6, Corollary 3.7 `coroGS1`,
    Theorem 3.8 `theoGSindex`, Proposition 3.9 `prop_single_sobolev_order_GS`, Theorem 3.10
    `teoGS-closed`, Corollary 3.11 `coro-GS2`).
-/

public section

open Complex Filter Function MeasureTheory PaperLib Set
open scoped ENNReal Real Topology

noncomputable section

namespace Papers.arxiv_2503_17466

local instance instFactTwoPiPosSolv : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Private Helpers for Sobolev Construction and Frequency Bounds -/

private lemma finite_l1Norm_le_solv {n : ℕ} (R : ℝ) :
    {ξ : Fin n → ℤ | l1Norm ξ ≤ R}.Finite := by
  let M : ℤ := ⌈max R 0⌉
  have hsub : {ξ : Fin n → ℤ | l1Norm ξ ≤ R} ⊆
      Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-M) M) := by
    intro ξ hξ j _
    have hj : |(ξ j : ℝ)| ≤ l1Norm ξ := by
      rw [l1Norm_def]
      exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (ξ i : ℝ)) (Finset.mem_univ j)
    have hM : |(ξ j : ℝ)| ≤ (M : ℝ) :=
      hj.trans (hξ.trans ((le_max_left R 0).trans (Int.le_ceil _)))
    have h1 := abs_le.1 hM
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  exact (Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M).subset hsub

private lemma exists_pos_le_finset_solv {α : Type*} (t : Finset α) (f : α → ℝ)
    (K₀ : ℝ) (hK₀ : 0 < K₀) (hf : ∀ a ∈ t, 0 < f a) :
    ∃ K > (0 : ℝ), K ≤ K₀ ∧ ∀ a ∈ t, K ≤ f a := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨K₀, hK₀, le_rfl, fun _ h ↦ by simp at h⟩
  | insert a s ha ih =>
    obtain ⟨K₁, hK₁, hK₁le, hK₁s⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    refine ⟨min K₁ (f a), lt_min hK₁ hfa, (min_le_left _ _).trans hK₁le, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hbs
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hK₁s b hbs)

private lemma exists_lower_bound_of_finite_bad_solv {n : ℕ} {p : (Fin n → ℤ) → ℂ} {s : ℝ}
    (hfin : {ξ : Fin n → ℤ | ξ ≠ 0 ∧ p ξ ≠ 0 ∧ ‖p ξ‖ ≤ (l1Norm ξ) ^ s}.Finite) :
    ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 → K * (l1Norm ξ) ^ s ≤ ‖p ξ‖ := by
  classical
  let R : ℝ := 1 + ∑ ξ ∈ hfin.toFinset, l1Norm ξ
  let S : Set (Fin n → ℤ) := {ξ | ξ ≠ 0 ∧ p ξ ≠ 0 ∧ l1Norm ξ ≤ R}
  have hSfin : S.Finite := (finite_l1Norm_le_solv R).subset fun _ hξ ↦ hξ.2.2
  let ratio : (Fin n → ℤ) → ℝ := fun ξ ↦ ‖p ξ‖ / (l1Norm ξ) ^ s
  obtain ⟨K, hK, hK1, hKS⟩ := exists_pos_le_finset_solv hSfin.toFinset ratio 1 zero_lt_one
    fun ξ hξ ↦ by
      have hξS : ξ ∈ S := hSfin.mem_toFinset.1 hξ
      exact div_pos (norm_pos_iff.2 hξS.2.1) (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hξS.1) s)
  refine ⟨K, hK, fun ξ hξ hpξ ↦ ?_⟩
  rcases le_or_gt R (l1Norm ξ) with hge | hlt
  · have h1 : (l1Norm ξ) ^ s ≤ ‖p ξ‖ := by
      by_contra hlt'
      push Not at hlt'
      have hle : l1Norm ξ ≤ ∑ η ∈ hfin.toFinset, l1Norm η :=
        Finset.single_le_sum (fun η _ ↦ l1Norm_nonneg η) (hfin.mem_toFinset.2 ⟨hξ, hpξ, hlt'.le⟩)
      linarith
    exact (mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg (l1Norm_nonneg ξ) s)).trans
      (by rwa [one_mul])
  · exact (le_div_iff₀ (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hξ) s)).1
      (hKS ξ (hSfin.mem_toFinset.2 ⟨hξ, hpξ, hlt.le⟩))

private def mkTorusSobolev {n : ℕ} (k : ℝ) (c : (Fin n → ℤ) → ℂ)
    (hsum : Summable fun ξ : Fin n → ℤ ↦ (1 + l2NormSq ξ) ^ k * ‖c ξ‖ ^ 2) :
    TorusElliptic.TorusSobolev n k :=
  ⟨c, by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have h := hsum.mul_left (PeriodicBox.boxVol (fun _ : Fin n ↦ 2 * Real.pi))
    convert h using 1
    ext ξ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs,
      abs_of_pos (PeriodicBox.normWeight_pos (fun _ : Fin n ↦ 2 * Real.pi) k ξ), mul_pow,
      PeriodicBox.normWeight_sq, mul_assoc]
    rw [periodicBox_freqSq_two_pi ξ]⟩

private lemma mkTorusSobolev_coeff {n : ℕ} (k : ℝ) (c : (Fin n → ℤ) → ℂ)
    (hsum : Summable fun ξ : Fin n → ℤ ↦ (1 + l2NormSq ξ) ^ k * ‖c ξ‖ ^ 2) (ξ : Fin n → ℤ) :
    (mkTorusSobolev k c hsum).coeff ξ = c ξ := rfl

private lemma summable_inv_succ_sq : Summable (fun j : ℕ ↦ (1 : ℝ) / (((j : ℝ) + 1) ^ 2)) := by
  have h2 : Summable fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) ^ 2) := by simp
  have hshift : Summable fun j : ℕ ↦ (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 h2
  simpa [Nat.cast_add, Nat.cast_one] using hshift

private lemma exists_seq_small_symbol {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ}
    (hnobd : ¬ ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 →
      K * (l1Norm ξ) ^ (m - r) ≤ ‖p ξ‖) :
    ∃ ξ : ℕ → Fin n → ℤ, Function.Injective ξ ∧
      ∀ j : ℕ, ξ j ≠ 0 ∧ p (ξ j) ≠ 0 ∧
        ‖p (ξ j)‖ ≤ (1 / ((j : ℝ) + 1)) * (l1Norm (ξ j)) ^ (m - r) := by
  classical
  let ratio : (Fin n → ℤ) → ℝ := fun ξ ↦ ‖p ξ‖ / (l1Norm ξ) ^ (m - r)
  have hex : ∀ c > (0 : ℝ), ∃ ξ : Fin n → ℤ, ξ ≠ 0 ∧ p ξ ≠ 0 ∧ ratio ξ < c := by
    intro c hc
    by_contra hall
    push Not at hall
    refine hnobd ⟨c, hc, fun ξ hξ hpξ ↦ ?_⟩
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hξ) _)).1 (hall ξ hξ hpξ)
  let pick : ∀ c : ℝ, 0 < c → {ξ : Fin n → ℤ // ξ ≠ 0 ∧ p ξ ≠ 0 ∧ ratio ξ < c} :=
    fun c hc ↦ ⟨(hex c hc).choose, (hex c hc).choose_spec.1,
      (hex c hc).choose_spec.2.1, (hex c hc).choose_spec.2.2⟩
  let next : ℕ → {ξ : Fin n → ℤ // ξ ≠ 0 ∧ p ξ ≠ 0} → {ξ : Fin n → ℤ // ξ ≠ 0 ∧ p ξ ≠ 0} :=
    fun j prev ↦
      let c : ℝ := min (1 / (((j + 1 : ℕ) : ℝ) + 1)) (ratio prev.1)
      have hc : 0 < c := lt_min (by positivity)
        (div_pos (norm_pos_iff.2 prev.2.2)
          (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero prev.2.1) _))
      ⟨(pick c hc).1, (pick c hc).2.1, (pick c hc).2.2.1⟩
  let step : ℕ → {ξ : Fin n → ℤ // ξ ≠ 0 ∧ p ξ ≠ 0} :=
    Nat.rec ⟨(pick 1 zero_lt_one).1, (pick 1 zero_lt_one).2.1, (pick 1 zero_lt_one).2.2.1⟩ next
  have hnext_lt : ∀ j prev,
      ratio (next j prev).1 < min (1 / (((j + 1 : ℕ) : ℝ) + 1)) (ratio prev.1) := by
    intro j prev
    have hc : 0 < min (1 / (((j + 1 : ℕ) : ℝ) + 1)) (ratio prev.1) :=
      lt_min (by positivity)
        (div_pos (norm_pos_iff.2 prev.2.2)
          (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero prev.2.1) _))
    exact (pick _ hc).2.2.2
  have hstep_dec : ∀ j : ℕ, ratio (step (j + 1)).1 < ratio (step j).1 := fun j ↦
    lt_of_lt_of_le (hnext_lt j (step j)) (min_le_right _ _)
  have hstep_bd : ∀ j : ℕ, ratio (step j).1 < 1 / ((j : ℝ) + 1) := by
    intro j
    cases j with
    | zero =>
      have h0 : (step 0).1 = (pick 1 zero_lt_one).1 := rfl
      rw [h0]
      simpa using (pick 1 zero_lt_one).2.2.2
    | succ j => exact lt_of_lt_of_le (hnext_lt j (step j)) (min_le_left _ _)
  have hratio_anti : StrictAnti (fun j ↦ ratio (step j).1) :=
    strictAnti_nat_of_succ_lt hstep_dec
  refine ⟨fun j ↦ (step j).1, fun _ _ h ↦ hratio_anti.injective (congrArg ratio h), fun j ↦ ?_⟩
  refine ⟨(step j).2.1, (step j).2.2, ?_⟩
  exact ((div_lt_iff₀ (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero (step j).2.1) _)).1
    (hstep_bd j)).le

private lemma weight_mul_norm_sq_le_of_small {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ}
    {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) {j : ℕ}
    (hbd : ‖p ξ‖ ≤ (1 / ((j : ℝ) + 1)) * (l1Norm ξ) ^ (m - r)) :
    (1 + l2NormSq ξ) ^ (-m + r) * ‖p ξ‖ ^ 2 ≤
      (1 + (n : ℝ)) ^ |m - r| * (1 / (((j : ℝ) + 1) ^ 2)) := by
  have hsq : ‖p ξ‖ ^ 2 ≤ (1 / (((j : ℝ) + 1) ^ 2)) * (l1Norm ξ) ^ (2 * (m - r)) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    rw [mul_pow, one_div_pow, ← Real.rpow_natCast ((l1Norm ξ) ^ (m - r)) 2,
      ← Real.rpow_mul (l1Norm_nonneg ξ)] at h1
    simpa [mul_comm] using h1
  have hwt := one_add_l2NormSq_rpow_le_l1Norm hξ (m - r)
  rw [show -(m - r) = -m + r by ring] at hwt
  have hcancel : (l1Norm ξ) ^ (-(2 * (m - r))) * (l1Norm ξ) ^ (2 * (m - r)) = 1 := by
    rw [← Real.rpow_add (l1Norm_pos_of_ne_zero hξ), neg_add_cancel, Real.rpow_zero]
  have hwt_nn : 0 ≤ (1 + (n : ℝ)) ^ |m - r| * (l1Norm ξ) ^ (-(2 * (m - r))) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (l1Norm_nonneg _) _)
  calc
    (1 + l2NormSq ξ) ^ (-m + r) * ‖p ξ‖ ^ 2
        ≤ ((1 + (n : ℝ)) ^ |m - r| * (l1Norm ξ) ^ (-(2 * (m - r)))) *
          ((1 / (((j : ℝ) + 1) ^ 2)) * (l1Norm ξ) ^ (2 * (m - r))) :=
          mul_le_mul hwt hsq (sq_nonneg _) hwt_nn
    _ = (1 + (n : ℝ)) ^ |m - r| * (1 / (((j : ℝ) + 1) ^ 2)) *
          ((l1Norm ξ) ^ (-(2 * (m - r))) * (l1Norm ξ) ^ (2 * (m - r))) := by ring
    _ = (1 + (n : ℝ)) ^ |m - r| * (1 / (((j : ℝ) + 1) ^ 2)) := by rw [hcancel, mul_one]

private lemma exists_dist_of_continuous_isTwoPiPeriodic {N : ℕ} {f : (Fin N → ℝ) → ℂ}
    (hf : Continuous f) (hper : TorusElliptic.IsTwoPiPeriodic f) :
    ∃ v : TorusDist N,
      ∀ ξ : Fin N → ℤ, v.fourierCoeff ξ = TorusElliptic.torusFourierCoeff f ξ := by
  have hmem : MemLp f 2 (volume.restrict (TorusElliptic.torusBox N)) := by
    have hfin : volume.restrict (TorusElliptic.torusBox N) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ, TorusElliptic.volume_torusBox]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (TorusElliptic.torusBox N)) := ⟨hfin⟩
    exact MemLp.of_bound hf.aestronglyMeasurable ‖TorusElliptic.toCTorus f hf hper‖
      (Filter.Eventually.of_forall fun x ↦ TorusElliptic.norm_apply_le_norm_toCTorus f hf hper x)
  let u : TorusElliptic.TorusSobolev N 0 := (TorusElliptic.torusL2Equiv N).symm (hmem.toLp f)
  refine ⟨toTorusDist u, fun ξ ↦ ?_⟩
  rw [fourierCoeff_toTorusDist, TorusElliptic.torusL2Equiv_symm_coeff]
  exact TorusElliptic.torusFourierCoeff_congr_ae hmem.coeFn_toLp ξ

/-! ### 2. Fourier Characterization of the Transpose Kernel Annihilator -/

/-- A periodic distribution $f \in \mathscr{D}'(\mathbb{T}^n)$ belongs to the annihilator
$(\ker {}^t p(D) \cap C^\infty(\mathbb{T}^n))^0$ if and only if $\widehat{f}(\xi) = 0$ whenever
$p(\xi) = 0$. -/
theorem inTransposeKerAnnihilator_iff_fourierCoeff_eq_zero {n : ℕ}
    {p : (Fin n → ℤ) → ℂ} (hp : ∃ m', IsSymbolOfOrder p m') (f : TorusDist n) :
    InTransposeKerAnnihilator p hp f ↔ ∀ ξ : Fin n → ℤ, p ξ = 0 → f.fourierCoeff ξ = 0 := by
  classical
  rw [inTransposeKerAnnihilator_iff]
  constructor
  · intro hann ξ₀ hp0
    let φ : SmoothTorus n := SmoothTorusFun.fourierMode (-ξ₀)
    have hker : fourierMultiplierSmooth (transposeSymbol p) (exists_order_transpose hp) φ = 0 := by
      refine SmoothTorusFun.eq_of_fourierCoeff_eq fun η ↦ ?_
      rw [fourierCoeff_fourierMultiplierSmooth, transposeSymbol_apply,
        SmoothTorusFun.fourierCoeff_fourierMode, SmoothTorusFun.fourierCoeff_zero]
      split_ifs with hη
      · have hneg : -η = ξ₀ := by rw [← hη, neg_neg]
        rw [hneg, hp0, zero_mul]
      · rw [mul_zero]
    have hf0 : f φ = 0 := hann φ hker
    rw [TorusDistribution.apply_eq_tsum_fourierCoeff] at hf0
    have htsum :
        (∑' η : Fin n → ℤ, f.fourierCoeff (-η) * φ.fourierCoeff η) = f.fourierCoeff ξ₀ := by
      rw [tsum_eq_single (-ξ₀)]
      · simp [φ, SmoothTorusFun.fourierCoeff_fourierMode]
      · intro η hη
        have hne : -ξ₀ ≠ η := hη.symm
        simp [φ, SmoothTorusFun.fourierCoeff_fourierMode, hne]
    rwa [htsum] at hf0
  · intro hf0 φ hker
    rw [TorusDistribution.apply_eq_tsum_fourierCoeff]
    have hzero : ∀ η : Fin n → ℤ, f.fourierCoeff (-η) * φ.fourierCoeff η = 0 := by
      intro η
      by_cases hp0 : p (-η) = 0
      · rw [hf0 (-η) hp0, zero_mul]
      · have hcoeff := congrArg (fun ψ : SmoothTorus n ↦ ψ.fourierCoeff η) hker
        rw [fourierCoeff_fourierMultiplierSmooth, transposeSymbol_apply,
          SmoothTorusFun.fourierCoeff_zero] at hcoeff
        have hφ0 : φ.fourierCoeff η = 0 := (mul_eq_zero.1 hcoeff).resolve_left hp0
        rw [hφ0, mul_zero]
    simp only [hzero, tsum_zero]

/-! ### 3. Symbol Characterization of GS-$r$ and Comparison with GH-$r$ -/

/-- Symbol lower-bound characterization of global solvability with loss of $r$ derivatives for any
symbol $p$ admitting a finite order. -/
theorem isGS_iff_lower_bound_of_exists_order {n : ℕ}
    {p : (Fin n → ℤ) → ℂ} (hp : ∃ m', IsSymbolOfOrder p m') (m r : ℝ) :
    IsGS p hp m r ↔
      ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 →
        K * (l1Norm ξ) ^ (m - r) ≤ ‖p ξ‖ := by
  classical
  constructor
  · intro hgs
    by_contra hnobd
    obtain ⟨ξ, hinj, hξ⟩ := exists_seq_small_symbol hnobd
    let c : (Fin n → ℤ) → ℂ := Set.indicator (Set.range ξ) p
    have hsum : Summable fun η : Fin n → ℤ ↦ (1 + l2NormSq η) ^ (-m + r) * ‖c η‖ ^ 2 := by
      have hsupp : ∀ η, η ∉ Set.range ξ → (1 + l2NormSq η) ^ (-m + r) * ‖c η‖ ^ 2 = 0 := by
        intro η hnot
        simp [c, hnot]
      rw [← hinj.summable_iff hsupp]
      refine (summable_inv_succ_sq.mul_left ((1 + (n : ℝ)) ^ |m - r|)).of_nonneg_of_le
        (fun j ↦ mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos _).le _) (sq_nonneg _))
        fun j ↦ ?_
      dsimp only [Function.comp_apply, c]
      rw [Set.indicator_of_mem (Set.mem_range_self j)]
      exact weight_mul_norm_sq_le_of_small (hξ j).1 (hξ j).2.2
    let f : TorusDist n := toTorusDist (mkTorusSobolev (-m + r) c hsum)
    have hf : MemSobolev (-m + r) f :=
      (memSobolev_iff_mem_range_toTorusDist f).2 ⟨mkTorusSobolev (-m + r) c hsum, rfl⟩
    have hann : InTransposeKerAnnihilator p hp f := by
      rw [inTransposeKerAnnihilator_iff_fourierCoeff_eq_zero]
      intro η hp0
      rw [fourierCoeff_toTorusDist, mkTorusSobolev_coeff]
      dsimp only [c]
      by_cases hη : η ∈ Set.range ξ
      · rw [Set.indicator_of_mem hη, hp0]
      · rw [Set.indicator_of_notMem hη]
    obtain ⟨u, hu, hpu⟩ := (isGS_iff p hp m r).1 hgs (-m + r) f hf hann
    rw [show -m + r + m - r = 0 by ring, memSobolev_iff] at hu
    have hcomp := hu.comp_injective hinj
    have hconst : ((fun η ↦ (1 + l2NormSq η) ^ (0 : ℝ) * ‖u.fourierCoeff η‖ ^ 2) ∘ ξ) =
        fun _ ↦ (1 : ℝ) := by
      ext j
      have heq := congrArg (fun w : TorusDist n ↦ w.fourierCoeff (ξ j)) hpu
      rw [fourierCoeff_fourierMultiplier, fourierCoeff_toTorusDist, mkTorusSobolev_coeff] at heq
      dsimp only [c] at heq
      rw [Set.indicator_of_mem (Set.mem_range_self j)] at heq
      have hu1 : u.fourierCoeff (ξ j) = 1 :=
        mul_left_cancel₀ (hξ j).2.1 (by rw [heq, mul_one])
      simp [hu1]
    rw [hconst] at hcomp
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hcomp.tendsto_atTop_zero
    norm_num at h10
  · rintro ⟨K, hK, hbd⟩
    rw [isGS_iff]
    intro k f hf hann
    have hf0 : ∀ ξ : Fin n → ℤ, p ξ = 0 → f.fourierCoeff ξ = 0 :=
      (inTransposeKerAnnihilator_iff_fourierCoeff_eq_zero hp f).1 hann
    let c : (Fin n → ℤ) → ℂ := fun ξ ↦ if p ξ = 0 then 0 else f.fourierCoeff ξ / p ξ
    let C : ℝ := (1 + (n : ℝ)) ^ |m - r| / K ^ 2
    let term : (Fin n → ℤ) → ℝ := fun ξ ↦ (1 + l2NormSq ξ) ^ (k + m - r) * ‖c ξ‖ ^ 2
    let S : Set (Fin n → ℤ) := {0}
    have hsum_compl : Summable (Set.indicator Sᶜ term) := by
      rw [memSobolev_iff] at hf
      refine (hf.mul_left C).of_nonneg_of_le (fun ξ ↦ ?_) (fun ξ ↦ ?_)
      · by_cases hξ : ξ ∈ Sᶜ
        · rw [Set.indicator_of_mem hξ]
          exact mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le _) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hξ]
      · by_cases hξ : ξ ∈ Sᶜ
        · rw [Set.indicator_of_mem hξ]
          have hξne : ξ ≠ 0 := hξ
          dsimp only [term, c]
          split_ifs with hp0
          · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
            exact mul_nonneg (by positivity)
              (mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le _) (sq_nonneg _))
          · rw [norm_div, div_pow]
            have h2 : K ^ 2 * (l1Norm ξ) ^ (2 * (m - r)) ≤ ‖p ξ‖ ^ 2 := by
              have hsq := pow_le_pow_left₀
                (mul_nonneg hK.le (Real.rpow_nonneg (l1Norm_nonneg ξ) _)) (hbd ξ hξne hp0) 2
              rw [mul_pow, ← Real.rpow_natCast ((l1Norm ξ) ^ (m - r)) 2,
                ← Real.rpow_mul (l1Norm_nonneg ξ)] at hsq
              simpa [mul_comm] using hsq
            have hwt := one_add_l2NormSq_rpow_le_l1Norm hξne (-(m - r))
            simp only [neg_neg, abs_neg, mul_neg] at hwt
            have h3 : (1 + l2NormSq ξ) ^ (m - r) / ‖p ξ‖ ^ 2 ≤ C := by
              have hppos : 0 < ‖p ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hp0)
              rw [div_le_iff₀ hppos]
              dsimp only [C]
              rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hK)]
              calc
                (1 + l2NormSq ξ) ^ (m - r) * K ^ 2
                    ≤ ((1 + (n : ℝ)) ^ |m - r| * (l1Norm ξ) ^ (2 * (m - r))) * K ^ 2 :=
                      mul_le_mul_of_nonneg_right hwt (sq_nonneg K)
                _ = (1 + (n : ℝ)) ^ |m - r| * (K ^ 2 * (l1Norm ξ) ^ (2 * (m - r))) := by ring
                _ ≤ (1 + (n : ℝ)) ^ |m - r| * ‖p ξ‖ ^ 2 :=
                      mul_le_mul_of_nonneg_left h2 (by positivity)
            rw [show k + m - r = k + (m - r) by ring, Real.rpow_add (one_add_l2NormSq_pos ξ)]
            have hkn : 0 ≤ (1 + l2NormSq ξ) ^ k := Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le k
            calc
              (1 + l2NormSq ξ) ^ k * (1 + l2NormSq ξ) ^ (m - r) *
                  (‖f.fourierCoeff ξ‖ ^ 2 / ‖p ξ‖ ^ 2)
                  = (1 + l2NormSq ξ) ^ k * ((1 + l2NormSq ξ) ^ (m - r) / ‖p ξ‖ ^ 2) *
                      ‖f.fourierCoeff ξ‖ ^ 2 := by ring
              _ ≤ (1 + l2NormSq ξ) ^ k * C * ‖f.fourierCoeff ξ‖ ^ 2 := by gcongr
              _ = C * ((1 + l2NormSq ξ) ^ k * ‖f.fourierCoeff ξ‖ ^ 2) := by ring
        · rw [Set.indicator_of_notMem hξ]
          exact mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le _) (sq_nonneg _))
    have hsum_zero : Summable (Set.indicator S term) :=
      summable_of_ne_finset_zero (s := {0}) fun ξ hξ ↦ by
        rw [Set.indicator_of_notMem]; simpa [S] using hξ
    have hsum : Summable term := by
      have hadd : Set.indicator S term + Set.indicator Sᶜ term = term := by
        ext ξ; by_cases hξ : ξ ∈ S <;> simp [hξ]
      rw [← hadd]
      exact hsum_zero.add hsum_compl
    let u : TorusDist n := toTorusDist (mkTorusSobolev (k + m - r) c hsum)
    refine ⟨u, (memSobolev_iff_mem_range_toTorusDist u).2 ⟨mkTorusSobolev (k + m - r) c hsum, rfl⟩,
      TorusDistribution.ext_fourierCoeff fun ξ ↦ ?_⟩
    rw [fourierCoeff_fourierMultiplier, fourierCoeff_toTorusDist, mkTorusSobolev_coeff]
    dsimp only [c]
    split_ifs with hp0
    · rw [mul_zero, hf0 ξ hp0]
    · rw [mul_div_cancel₀ _ hp0]

/-- Symbol lower-bound characterization of GS-$r$ for a symbol of intrinsic order $m$. -/
theorem isGS_iff_lower_bound {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ}
    (_hr : 0 ≤ r) (hp : HasIntrinsicOrder p m) :
    IsGS p hp.exists_order m r ↔
      ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 →
        K * (l1Norm ξ) ^ (m - r) ≤ ‖p ξ‖ :=
  isGS_iff_lower_bound_of_exists_order hp.exists_order m r

/-- Every GH-$r$ Fourier multiplier of intrinsic order $m$ is GS-$r$. -/
theorem isGS_of_isGH {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ}
    (hr : 0 ≤ r) (hp : HasIntrinsicOrder p m)
    (hgh : IsGH p hp.exists_order m r) : IsGS p hp.exists_order m r :=
  (isGS_iff_lower_bound hr hp).2 ((isGH_iff_finite_zeros_and_lower_bound hr hp).1 hgh).2

/-- When the symbol $p$ vanishes at only finitely many frequencies, GH-$r$ and GS-$r$ are
equivalent. -/
theorem isGH_iff_isGS_of_finite_zeros {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ}
    (hr : 0 ≤ r) (hp : HasIntrinsicOrder p m)
    (hfin : {ξ : Fin n → ℤ | p ξ = 0}.Finite) :
    IsGH p hp.exists_order m r ↔ IsGS p hp.exists_order m r := by
  rw [isGH_iff_finite_zeros_and_lower_bound hr hp, isGS_iff_lower_bound hr hp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfin, h⟩⟩

/-- The global solvability index never exceeds the global hypoellipticity index. -/
theorem indGS_le_indGH {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hp : HasIntrinsicOrder p m) :
    indGS p hp.exists_order m ≤ indGH p hp.exists_order m := by
  rw [le_indGH_iff]
  intro r hr hgh
  exact indGS_le_of_isGS hr (isGS_of_isGH hr hp hgh)

/-- When the symbol $p$ vanishes at only finitely many frequencies,
$\mathrm{ind}_{GS}(p(D)) = \mathrm{ind}_{GH}(p(D))$. -/
theorem indGS_eq_indGH_of_finite_zeros {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hp : HasIntrinsicOrder p m)
    (hfin : {ξ : Fin n → ℤ | p ξ = 0}.Finite) :
    indGS p hp.exists_order m = indGH p hp.exists_order m := by
  rw [indGS_def, indGH_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, rfl, hgs⟩
    exact ⟨r, hr, rfl, (isGH_iff_isGS_of_finite_zeros hr hp hfin).2 hgs⟩
  · rintro ⟨r, hr, rfl, hgh⟩
    exact ⟨r, hr, rfl, (isGH_iff_isGS_of_finite_zeros hr hp hfin).1 hgh⟩

/-- Whenever $\mathrm{ind}_{GH}(p(D)) < \infty$, one has
$\mathrm{ind}_{GS}(p(D)) = \mathrm{ind}_{GH}(p(D))$. -/
theorem indGS_eq_indGH_of_indGH_lt_top {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hp : HasIntrinsicOrder p m)
    (hlt : indGH p hp.exists_order m < ⊤) :
    indGS p hp.exists_order m = indGH p hp.exists_order m := by
  have hex : ∃ r : ℝ, 0 ≤ r ∧ IsGH p hp.exists_order m r := by
    by_contra hnone
    push Not at hnone
    exact hlt.ne ((indGH_eq_top_iff p hp.exists_order m).2 hnone)
  obtain ⟨r, hr, hgh⟩ := hex
  have hfin : {ξ : Fin n → ℤ | p ξ = 0}.Finite :=
    ((isGH_iff_finite_zeros_and_lower_bound hr hp).1 hgh).1
  exact indGS_eq_indGH_of_finite_zeros hp hfin

/-! ### 4. Elliptic, Laplacian, Heat, and $C^k \to C^{k'}$ Solvability Examples -/

/-- Every elliptic Fourier multiplier of intrinsic order $m$ is GS-$0$. -/
theorem isGS_zero_of_isEllipticSymbol {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hell : IsEllipticSymbol p m) (hp : HasIntrinsicOrder p m) :
    IsGS p hp.exists_order m 0 :=
  isGS_of_isGH le_rfl hp (isGH_zero_of_isEllipticSymbol hell hp)

/-- Every elliptic Fourier multiplier of intrinsic order $m$ has global solvability index $0$. -/
theorem indGS_eq_zero_of_isEllipticSymbol {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hell : IsEllipticSymbol p m) (hp : HasIntrinsicOrder p m) :
    indGS p hp.exists_order m = 0 := by
  have hle := indGS_le_of_isGS le_rfl (isGS_zero_of_isEllipticSymbol hell hp)
  simp only [ENNReal.ofReal_zero] at hle
  exact nonpos_iff_eq_zero.1 hle

/-- The torus Laplacian $\Delta_{\mathbb{T}^n}$ ($n \ge 1$) has global solvability index $0$. -/
theorem indGS_laplacian_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    indGS (laplacianSymbol n) (hasIntrinsicOrder_laplacianSymbol hn).exists_order 2 = 0 :=
  indGS_eq_zero_of_isEllipticSymbol (isEllipticSymbol_laplacianSymbol n)
    (hasIntrinsicOrder_laplacianSymbol hn)

/-- The heat operator $\partial_{x_1} - \Delta_{\mathbb{T}^n}$ on $\mathbb{T}^{n+1}$ ($n \ge 1$)
is GS-$1$. -/
theorem isGS_one_heat {n : ℕ} (hn : 1 ≤ n) :
    IsGS (heatSymbol n) (hasIntrinsicOrder_heatSymbol hn).exists_order 2 1 :=
  isGS_of_isGH zero_le_one (hasIntrinsicOrder_heatSymbol hn) (isGH_one_heat hn)

/-- The heat operator $\partial_{x_1} - \Delta_{\mathbb{T}^n}$ on $\mathbb{T}^{n+1}$ ($n \ge 1$)
has global solvability index $1$. -/
theorem indGS_heat_eq_one {n : ℕ} (hn : 1 ≤ n) :
    indGS (heatSymbol n) (hasIntrinsicOrder_heatSymbol hn).exists_order 2 = 1 := by
  have hlt : indGH (heatSymbol n) (hasIntrinsicOrder_heatSymbol hn).exists_order 2 < ⊤ := by
    rw [indGH_heat_eq_one hn]; exact ENNReal.one_lt_top
  rw [indGS_eq_indGH_of_indGH_lt_top (hasIntrinsicOrder_heatSymbol hn) hlt, indGH_heat_eq_one hn]

/-- Sobolev embedding consequence for GS-$r$ operators: if $p(D)$ is GS-$r$,
$k' + n / 2 < k + m - r$, and $f \in C^k(\mathbb{T}^n)$ satisfies $\widehat{f}(\xi) = 0$ whenever
$p(\xi) = 0$, then $p(D) u = f$ admits a solution $u \in H^{k + m - r}(\mathbb{T}^n)$ represented
by a $2\pi$-periodic $C^{k'}$ function. -/
theorem exists_contDiff_sol_of_isGS_contDiff {n k k' : ℕ} {p : (Fin n → ℤ) → ℂ}
    {hp : ∃ m', IsSymbolOfOrder p m'} {m r : ℝ} (hgs : IsGS p hp m r)
    (hk' : (k' : ℝ) + (n : ℝ) / 2 < (k : ℝ) + m - r)
    {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ k f) (hper : TorusElliptic.IsTwoPiPeriodic f)
    (hadm : ∀ ξ : Fin n → ℤ, p ξ = 0 → TorusElliptic.torusFourierCoeff f ξ = 0) :
    ∃ (u : TorusDist n) (hu : MemSobolev ((k : ℝ) + m - r) u),
      (∀ ξ : Fin n → ℤ,
        (fourierMultiplier p hp u).fourierCoeff ξ = TorusElliptic.torusFourierCoeff f ξ) ∧
      ContDiff ℝ k' (TorusElliptic.evalTorus (ofMemSobolev u hu)) ∧
      TorusElliptic.IsTwoPiPeriodic (TorusElliptic.evalTorus (ofMemSobolev u hu)) := by
  obtain ⟨v, hv⟩ := exists_dist_of_continuous_isTwoPiPeriodic hf.continuous hper
  have hvsob : MemSobolev (k : ℝ) v := memSobolev_of_contDiff_isTwoPiPeriodic hf hper hv
  have hvann : InTransposeKerAnnihilator p hp v :=
    (inTransposeKerAnnihilator_iff_fourierCoeff_eq_zero hp v).2 fun ξ hp0 ↦ by
      rw [hv ξ]; exact hadm ξ hp0
  obtain ⟨u, hu, hpu⟩ := (isGS_iff p hp m r).1 hgs (k : ℝ) v hvsob hvann
  refine ⟨u, hu, fun ξ ↦ by rw [hpu, hv ξ],
    TorusElliptic.contDiff_evalTorus_of_lt hk' (ofMemSobolev u hu),
    TorusElliptic.isTwoPiPeriodic_evalTorus (ofMemSobolev u hu)⟩

/-- $C^k \to C^{k'}$ solvability for the heat equation
$\partial_{x_1} u - \Delta_{\mathbb{T}^n} u = f$ on $\mathbb{T}^{n+1}$ ($n \ge 1$): if
$k > (n + 1)/2 - 1$, $f \in C^k(\mathbb{T}^{n+1})$, and $\widehat{f}(0) = 0$, then there exists
a solution $u \in H^{k+1}(\mathbb{T}^{n+1})$ represented by a $2\pi$-periodic $C^{k'}$ function
with $k' = k - \lceil n / 2 \rceil$. -/
theorem exists_contDiff_sol_heatOp {n k : ℕ} (hn : 1 ≤ n)
    (hk : ((n + 1 : ℕ) : ℝ) / 2 - 1 < (k : ℝ))
    {f : (Fin (n + 1) → ℝ) → ℂ} (hf : ContDiff ℝ k f) (hper : TorusElliptic.IsTwoPiPeriodic f)
    (hf0 : TorusElliptic.torusFourierCoeff f 0 = 0) :
    let k' : ℕ := if Odd n then k - (n + 1) / 2 else k - n / 2
    ∃ (u : TorusDist (n + 1)) (hu : MemSobolev ((k : ℝ) + 1) u),
      (∀ ξ : Fin (n + 1) → ℤ,
        (heatOp n u).fourierCoeff ξ = TorusElliptic.torusFourierCoeff f ξ) ∧
      ContDiff ℝ k' (TorusElliptic.evalTorus (ofMemSobolev u hu)) ∧
      TorusElliptic.IsTwoPiPeriodic (TorusElliptic.evalTorus (ofMemSobolev u hu)) := by
  intro k'
  have hk'_lt : (k' : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 < (k : ℝ) + 2 - 1 := by
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hnotodd : ¬ Odd n := by rw [ht]; exact Nat.not_odd_iff_even.2 ⟨t, rfl⟩
      have hk'_eq : k' = k - t := by
        dsimp only [k']
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hnotodd, ht]
        congr 1; omega
      have hkt : t ≤ k := by
        have hlt : (t : ℝ) < (k : ℝ) + 1 := by rw [ht] at hk; push_cast at hk; linarith
        have hnat : t < k + 1 := by exact_mod_cast hlt
        omega
      rw [hk'_eq, Nat.cast_sub hkt, ht]; push_cast; linarith
    · have hodd : Odd n := ⟨t, ht⟩
      have hk'_eq : k' = k - (t + 1) := by
        dsimp only [k']
        rw [ite_eq_left_iff.2 fun h ↦ absurd hodd h, ht]
        congr 1; omega
      have hkt : t + 1 ≤ k := by
        have hlt : (t : ℝ) < (k : ℝ) := by rw [ht] at hk; push_cast at hk; linarith
        have hnat : t < k := by exact_mod_cast hlt
        omega
      rw [hk'_eq, Nat.cast_sub hkt, ht]; push_cast; linarith
  have hadm : ∀ ξ : Fin (n + 1) → ℤ,
      heatSymbol n ξ = 0 → TorusElliptic.torusFourierCoeff f ξ = 0 := by
    intro ξ hξ0
    have hξ : ξ = 0 := by
      have him : (heatSymbol n ξ).im = (ξ 0 : ℝ) := by
        rw [heatSymbol_apply, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
        have hsum : (∑ j : Fin n, (ξ j.succ : ℂ) ^ 2).im = 0 := by
          have heq : (∑ j : Fin n, (ξ j.succ : ℂ) ^ 2) =
              (((∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 : ℝ) : ℂ)) := by
            rw [Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by simp
          rw [heq, Complex.ofReal_im]
        rw [hsum]; simp
      have hre : (heatSymbol n ξ).re = ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := by
        rw [heatSymbol_apply, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
        have heq : (∑ j : Fin n, (ξ j.succ : ℂ) ^ 2) =
            (((∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 : ℝ) : ℂ)) := by
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp
        rw [heq, Complex.ofReal_re]; simp
      have h0r : (ξ 0 : ℝ) = 0 := by rw [← him, hξ0, Complex.zero_im]
      have hsr : ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 = 0 := by rw [← hre, hξ0, Complex.zero_re]
      ext j
      refine Fin.cases ?_ ?_ j
      · exact_mod_cast h0r
      · intro i
        have hi : (ξ i.succ : ℝ) ^ 2 ≤ ∑ l : Fin n, (ξ l.succ : ℝ) ^ 2 :=
          Finset.single_le_sum (fun l _ ↦ sq_nonneg (ξ l.succ : ℝ)) (Finset.mem_univ i)
        have hi0 : (ξ i.succ : ℝ) = 0 :=
          sq_eq_zero_iff.1 (le_antisymm (hi.trans hsr.le) (sq_nonneg _))
        exact_mod_cast hi0
    rwa [hξ]
  obtain ⟨u, hu, heq, hcd, hper_u⟩ :=
    exists_contDiff_sol_of_isGS_contDiff (isGS_one_heat hn) hk'_lt hf hper hadm
  have hu' : MemSobolev ((k : ℝ) + 1) u := by
    rwa [show (k : ℝ) + 2 - 1 = (k : ℝ) + 1 by ring] at hu
  have hcd' : ContDiff ℝ k' (TorusElliptic.evalTorus (ofMemSobolev u hu')) :=
    TorusElliptic.contDiff_evalTorus_of_lt (by linarith) (ofMemSobolev u hu')
  refine ⟨u, hu', fun ξ ↦ ?_, hcd', TorusElliptic.isTwoPiPeriodic_evalTorus (ofMemSobolev u hu')⟩
  rw [fourierCoeff_heatOp,
    ← fourierCoeff_fourierMultiplier _ (hasIntrinsicOrder_heatSymbol hn).exists_order, heq ξ]

/-! ### 5. Lower Bounds and Exact Symbol Characterization of $\mathrm{ind}_{GS}$ -/

/-- If $0 < |p(\xi)| \le K' |\xi|^{m - r'}$ for infinitely many nonzero $\xi \in \mathbb{Z}^n$,
then $p(D)$ fails to be GS-$r$ for every $0 \le r < r'$. -/
theorem not_isGS_of_infinite_upper_bound {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r' : ℝ}
    (_hr' : 0 < r') (hp : HasIntrinsicOrder p m)
    (hinf : ∃ K' > (0 : ℝ),
      {ξ : Fin n → ℤ | ξ ≠ 0 ∧ 0 < ‖p ξ‖ ∧ ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - r')}.Infinite) :
    ∀ r : ℝ, 0 ≤ r → r < r' → ¬ IsGS p hp.exists_order m r := by
  intro r hr hrr' hgs
  obtain ⟨K, hK, hbd⟩ := (isGS_iff_lower_bound hr hp).1 hgs
  obtain ⟨K', hK', hSinf⟩ := hinf
  let R : ℝ := (K' / K) ^ (1 / (r' - r))
  have hsub : {ξ : Fin n → ℤ | ξ ≠ 0 ∧ 0 < ‖p ξ‖ ∧ ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - r')} ⊆
      {ξ : Fin n → ℤ | l1Norm ξ ≤ R} := by
    rintro ξ ⟨hξ, hppos, hup⟩
    have hpξ : p ξ ≠ 0 := norm_pos_iff.1 hppos
    have hpos : 0 < l1Norm ξ := l1Norm_pos_of_ne_zero hξ
    have hdiff_pos : 0 < r' - r := sub_pos.2 hrr'
    have h1 : (l1Norm ξ) ^ (r' - r) ≤ K' / K := by
      rw [le_div_iff₀ hK]
      have hpow : (l1Norm ξ) ^ (m - r) = (l1Norm ξ) ^ (r' - r) * (l1Norm ξ) ^ (m - r') := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      have h2 := (hbd ξ hξ hpξ).trans hup
      rw [hpow] at h2
      have hpos' : 0 < (l1Norm ξ) ^ (m - r') := Real.rpow_pos_of_pos hpos _
      nlinarith
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) h1
      (by positivity : 0 ≤ 1 / (r' - r))
    rwa [← Real.rpow_mul hpos.le, mul_one_div_cancel hdiff_pos.ne', Real.rpow_one] at h2
  exact hSinf ((finite_l1Norm_le_solv R).subset hsub)

/-- Lower bound on the global solvability index from infinitely many small nonzero symbol
values. -/
theorem le_indGS_of_infinite_upper_bound {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r' : ℝ}
    (hr' : 0 < r') (hp : HasIntrinsicOrder p m)
    (hinf : ∃ K' > (0 : ℝ),
      {ξ : Fin n → ℤ | ξ ≠ 0 ∧ 0 < ‖p ξ‖ ∧ ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - r')}.Infinite) :
    ENNReal.ofReal r' ≤ indGS p hp.exists_order m := by
  rw [le_indGS_iff]
  intro r hr hgs
  have hle : r' ≤ r := by
    by_contra hlt
    push Not at hlt
    exact not_isGS_of_infinite_upper_bound hr' hp hinf r hr hlt hgs
  exact ENNReal.ofReal_le_ofReal hle

/-- Exact symbol characterization of $\mathrm{ind}_{GS}(p(D)) = r$ for $r \ge 0$. -/
theorem indGS_eq_iff {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ} (hr : 0 ≤ r)
    (hp : HasIntrinsicOrder p m) :
    indGS p hp.exists_order m = ENNReal.ofReal r ↔
      (∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 →
        K * (l1Norm ξ) ^ (m - (r + ε)) ≤ ‖p ξ‖) ∧
      (0 < r → ∀ ε > (0 : ℝ), ∃ K' > (0 : ℝ),
        {ξ : Fin n → ℤ | ξ ≠ 0 ∧ 0 < ‖p ξ‖ ∧
          ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - (r - ε))}.Infinite) := by
  constructor
  · intro hind
    have hgs_eps : ∀ ε > (0 : ℝ), IsGS p hp.exists_order m (r + ε) := by
      intro ε hε
      have hlt : indGS p hp.exists_order m < ENNReal.ofReal (r + ε) := by
        rw [hind]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      rw [indGS_def, sInf_lt_iff] at hlt
      rcases hlt with ⟨_, ⟨s, _, rfl, hgss⟩, hslt⟩
      exact hgss.mono ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hslt).le
    refine ⟨fun ε hε ↦ (isGS_iff_lower_bound (by linarith) hp).1 (hgs_eps ε hε),
      fun hrpos ε hε ↦ ?_⟩
    let ε' : ℝ := min ε (r / 2)
    have hε'pos : 0 < ε' := lt_min hε (by linarith)
    have hre'nonneg : 0 ≤ r - ε' := by linarith [min_le_right ε (r / 2)]
    have hnotgs : ¬ IsGS p hp.exists_order m (r - ε') := by
      intro hgs
      have hle := indGS_le_of_isGS hre'nonneg hgs
      rw [hind] at hle
      linarith [(ENNReal.ofReal_le_ofReal_iff hre'nonneg).1 hle]
    refine ⟨1, zero_lt_one, ?_⟩
    by_contra hbadfin
    rw [Set.not_infinite] at hbadfin
    have hsubfin : {ξ : Fin n → ℤ | ξ ≠ 0 ∧ p ξ ≠ 0 ∧
        ‖p ξ‖ ≤ (l1Norm ξ) ^ (m - (r - ε'))}.Finite :=
      hbadfin.subset fun ξ hξ ↦ ⟨hξ.1, norm_pos_iff.2 hξ.2.1, by
        rw [one_mul]
        exact hξ.2.2.trans (Real.rpow_le_rpow_of_exponent_le (one_le_l1Norm_of_ne_zero hξ.1)
          (by linarith [min_le_left ε (r / 2)]))⟩
    exact hnotgs ((isGS_iff_lower_bound hre'nonneg hp).2
      (exists_lower_bound_of_finite_bad_solv hsubfin))
  · rintro ⟨hlow, hup⟩
    have hle : indGS p hp.exists_order m ≤ ENNReal.ofReal r := by
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.2 hδ
      have hgs : IsGS p hp.exists_order m (r + (δ : ℝ)) :=
        (isGS_iff_lower_bound (by linarith) hp).2 (hlow (δ : ℝ) hδpos)
      calc
        indGS p hp.exists_order m ≤ ENNReal.ofReal (r + (δ : ℝ)) :=
          indGS_le_of_isGS (by linarith) hgs
        _ = ENNReal.ofReal r + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hr hδpos.le, ENNReal.ofReal_coe_nnreal]
    have hge : ENNReal.ofReal r ≤ indGS p hp.exists_order m := by
      rcases eq_or_lt_of_le hr with rfl | hrpos
      · simp
      · rw [le_indGS_iff]
        intro s hs hgss
        have hrs : r ≤ s := by
          by_contra hlt
          push Not at hlt
          obtain ⟨K', hK', hSinf⟩ := hup hrpos ((r - s) / 2) (by linarith)
          exact not_isGS_of_infinite_upper_bound (by linarith : 0 < r - (r - s) / 2) hp
            ⟨K', hK', hSinf⟩ s hs (by linarith) hgss
        exact ENNReal.ofReal_le_ofReal hrs
    exact le_antisymm hle hge

/-! ### 6. Reduction to a Single Sobolev Order via Bessel Potentials -/

/-- Global solvability with loss of $r$ derivatives holds if and only if the solvability
condition holds for a single fixed Sobolev order $k \in \mathbb{R}$. -/
theorem isGS_iff_exists_sobolev_order {n : ℕ} {p : (Fin n → ℤ) → ℂ}
    (hp : ∃ m', IsSymbolOfOrder p m') (m r : ℝ) :
    IsGS p hp m r ↔
      ∃ k : ℝ, ∀ f : TorusDist n,
        MemSobolev k f → InTransposeKerAnnihilator p hp f →
          ∃ u : TorusDist n, MemSobolev (k + m - r) u ∧ fourierMultiplier p hp u = f := by
  constructor
  · intro hgs
    exact ⟨0, (isGS_iff p hp m r).1 hgs 0⟩
  · rintro ⟨k, hk⟩
    rw [isGS_iff]
    intro k' f hf hann
    let s : ℝ := k' - k
    let g : TorusDist n := besselPotential (-s) f
    have hg : MemSobolev k g := by
      have h1 := (memSobolev_besselPotential_iff k' (-s) f).2 hf
      rwa [show k' + -s = k by dsimp only [s]; ring] at h1
    have hgann : InTransposeKerAnnihilator p hp g := by
      rw [inTransposeKerAnnihilator_iff_fourierCoeff_eq_zero] at hann ⊢
      intro ξ hp0
      rw [fourierCoeff_besselPotential, hann ξ hp0, mul_zero]
    obtain ⟨u, hu, hpu⟩ := hk g hg hgann
    let v : TorusDist n := besselPotential s u
    have hv : MemSobolev (k' + m - r) v := by
      have h1 := (memSobolev_besselPotential_iff (k + m - r) s u).2 hu
      rwa [show k + m - r + s = k' + m - r by dsimp only [s]; ring] at h1
    refine ⟨v, hv, ?_⟩
    dsimp only [v]
    rw [besselPotential_comm_fourierMultiplier, hpu]
    exact besselPotential_comp_neg s f

/-! ### 7. Closed Sobolev Range Characterization and Heat-Operator Domain Counterexample -/

private lemma not_isClosed_sobolevRange_of_not_isGS {n : ℕ} {p : (Fin n → ℤ) → ℂ}
    (hp : ∃ m', IsSymbolOfOrder p m') (m r k : ℝ) (hnot : ¬ IsGS p hp m r) :
    ¬ IsClosed (sobolevRange p hp m r k) := by
  classical
  have hnobd : ¬ ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 →
      K * (l1Norm ξ) ^ (m - r) ≤ ‖p ξ‖ :=
    fun h ↦ hnot ((isGS_iff_lower_bound_of_exists_order hp m r).2 h)
  obtain ⟨ξ, hinj, hξ⟩ := exists_seq_small_symbol hnobd
  let w : (Fin n → ℤ) → ℂ := fun η ↦ (((1 + l2NormSq η) ^ ((-k - m + r) / 2) : ℝ) : ℂ)
  have hw_sq : ∀ η : Fin n → ℤ, ‖w η‖ ^ 2 = (1 + l2NormSq η) ^ (-k - m + r) := fun η ↦ by
    have hpos := one_add_l2NormSq_pos η
    dsimp only [w]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _),
      ← Real.rpow_natCast ((1 + l2NormSq η) ^ ((-k - m + r) / 2)) 2, ← Real.rpow_mul hpos.le]
    congr 1; push_cast; ring
  let cf : (Fin n → ℤ) → ℂ := Set.indicator (Set.range ξ) (fun η ↦ p η * w η)
  have hsum_f : Summable fun η : Fin n → ℤ ↦ (1 + l2NormSq η) ^ k * ‖cf η‖ ^ 2 := by
    have hsupp : ∀ η, η ∉ Set.range ξ → (1 + l2NormSq η) ^ k * ‖cf η‖ ^ 2 = 0 := fun η h ↦ by
      simp [cf, h]
    rw [← hinj.summable_iff hsupp]
    refine (summable_inv_succ_sq.mul_left ((1 + (n : ℝ)) ^ |m - r|)).of_nonneg_of_le
      (fun j ↦ mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos _).le _) (sq_nonneg _))
      fun j ↦ ?_
    dsimp only [Function.comp_apply, cf]
    rw [Set.indicator_of_mem (Set.mem_range_self j), norm_mul, mul_pow, hw_sq]
    have hpow : (1 + l2NormSq (ξ j)) ^ k * (1 + l2NormSq (ξ j)) ^ (-k - m + r) =
        (1 + l2NormSq (ξ j)) ^ (-m + r) := by
      rw [← Real.rpow_add (one_add_l2NormSq_pos _)]
      congr 1; ring
    calc
      (1 + l2NormSq (ξ j)) ^ k * (‖p (ξ j)‖ ^ 2 * (1 + l2NormSq (ξ j)) ^ (-k - m + r))
          = (1 + l2NormSq (ξ j)) ^ k * (1 + l2NormSq (ξ j)) ^ (-k - m + r) * ‖p (ξ j)‖ ^ 2 := by
            ring
      _ = (1 + l2NormSq (ξ j)) ^ (-m + r) * ‖p (ξ j)‖ ^ 2 := by rw [hpow]
      _ ≤ (1 + (n : ℝ)) ^ |m - r| * (1 / (((j : ℝ) + 1) ^ 2)) :=
            weight_mul_norm_sq_le_of_small (hξ j).1 (hξ j).2.2
  let f : TorusElliptic.TorusSobolev n k := mkTorusSobolev k cf hsum_f
  let S : ℕ → Finset (Fin n → ℤ) := fun ℓ ↦ (Finset.range ℓ).image ξ
  let cu : ℕ → (Fin n → ℤ) → ℂ := fun ℓ ↦ Set.indicator (S ℓ : Set (Fin n → ℤ)) w
  let cf_seq : ℕ → (Fin n → ℤ) → ℂ :=
    fun ℓ ↦ Set.indicator (S ℓ : Set (Fin n → ℤ)) (fun η ↦ p η * w η)
  have hsum_u : ∀ ℓ : ℕ,
      Summable fun η : Fin n → ℤ ↦ (1 + l2NormSq η) ^ (k + m - r) * ‖cu ℓ η‖ ^ 2 := fun ℓ ↦
    summable_of_ne_finset_zero (s := S ℓ) fun η hη ↦ by
      have hnot : η ∉ (S ℓ : Set (Fin n → ℤ)) := hη
      simp [cu, hnot]
  have hsum_fseq : ∀ ℓ : ℕ,
      Summable fun η : Fin n → ℤ ↦ (1 + l2NormSq η) ^ k * ‖cf_seq ℓ η‖ ^ 2 := fun ℓ ↦
    summable_of_ne_finset_zero (s := S ℓ) fun η hη ↦ by
      have hnot : η ∉ (S ℓ : Set (Fin n → ℤ)) := hη
      simp [cf_seq, hnot]
  let u_seq : ℕ → TorusElliptic.TorusSobolev n (k + m - r) :=
    fun ℓ ↦ mkTorusSobolev (k + m - r) (cu ℓ) (hsum_u ℓ)
  let f_seq : ℕ → TorusElliptic.TorusSobolev n k :=
    fun ℓ ↦ mkTorusSobolev k (cf_seq ℓ) (hsum_fseq ℓ)
  have hf_mem : ∀ ℓ : ℕ, f_seq ℓ ∈ sobolevRange p hp m r k := fun ℓ ↦ by
    rw [mem_sobolevRange_iff]
    refine ⟨u_seq ℓ, TorusDistribution.ext_fourierCoeff fun η ↦ ?_⟩
    rw [fourierCoeff_fourierMultiplier, fourierCoeff_toTorusDist, fourierCoeff_toTorusDist,
      mkTorusSobolev_coeff, mkTorusSobolev_coeff]
    dsimp only [cu, cf_seq]
    by_cases hη : η ∈ (S ℓ : Set (Fin n → ℤ))
    · rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη]
    · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem hη, mul_zero]
  have htend : Tendsto f_seq atTop (𝓝 f) := by
    let L : Fin n → ℝ := fun _ ↦ 2 * Real.pi
    let bound : (Fin n → ℤ) → ℝ :=
      fun η ↦ PeriodicBox.boxVol L * ((1 + l2NormSq η) ^ k * ‖cf η‖ ^ 2)
    refine PeriodicBox.tendsto_of_tendsto_coeff (bound := bound)
      (hsum_f.mul_left (PeriodicBox.boxVol L)) (fun η ↦ ?_)
      (Filter.Eventually.of_forall fun ℓ η ↦ ?_)
    · by_cases hη : η ∈ Set.range ξ
      · obtain ⟨j, rfl⟩ := hη
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (j + 1)] with ℓ hℓ
        have hmem : ξ j ∈ (S ℓ : Set (Fin n → ℤ)) := by
          simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_range]
          exact ⟨j, by omega, rfl⟩
        dsimp only [f_seq, f]
        rw [mkTorusSobolev_coeff, mkTorusSobolev_coeff]
        dsimp only [cf_seq, cf]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_range_self j)]
      · refine tendsto_const_nhds.congr fun ℓ ↦ ?_
        have hnot : η ∉ (S ℓ : Set (Fin n → ℤ)) := by
          intro hmem
          simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_range] at hmem
          obtain ⟨j, _, rfl⟩ := hmem
          exact hη (Set.mem_range_self j)
        dsimp only [f_seq, f]
        rw [mkTorusSobolev_coeff, mkTorusSobolev_coeff]
        dsimp only [cf_seq, cf]
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hη]
    · have hnorm_le : ‖(f_seq ℓ).coeff η - f.coeff η‖ ≤ ‖cf η‖ := by
        dsimp only [f_seq, f]
        rw [mkTorusSobolev_coeff, mkTorusSobolev_coeff]
        dsimp only [cf_seq, cf]
        by_cases hη : η ∈ Set.range ξ
        · by_cases hmem : η ∈ (S ℓ : Set (Fin n → ℤ))
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hη, sub_self, norm_zero]
            exact norm_nonneg _
          · rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hη, zero_sub, norm_neg]
        · have hnot : η ∉ (S ℓ : Set (Fin n → ℤ)) := by
            intro hmem
            simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_range] at hmem
            obtain ⟨j, _, rfl⟩ := hmem
            exact hη (Set.mem_range_self j)
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hη, sub_self, norm_zero]
      rw [mul_pow, PeriodicBox.normWeight_sq,
        show PeriodicBox.freqSq L η = l2NormSq η from periodicBox_freqSq_two_pi η]
      dsimp only [bound]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
        (Real.rpow_nonneg (one_add_l2NormSq_pos η).le k)) (PeriodicBox.boxVol_pos L).le
  intro hclosed
  have hf_in : f ∈ sobolevRange p hp m r k :=
    hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hf_mem)
  rw [mem_sobolevRange_iff] at hf_in
  obtain ⟨u, hpu⟩ := hf_in
  have hu_sob : MemSobolev (k + m - r) (toTorusDist u) :=
    (memSobolev_iff_mem_range_toTorusDist (toTorusDist u)).2 ⟨u, rfl⟩
  rw [memSobolev_iff] at hu_sob
  have hcomp := hu_sob.comp_injective hinj
  have hconst : ((fun η ↦ (1 + l2NormSq η) ^ (k + m - r) *
      ‖(toTorusDist u).fourierCoeff η‖ ^ 2) ∘ ξ) = fun _ ↦ (1 : ℝ) := by
    ext j
    have heq := congrArg (fun v : TorusDist n ↦ v.fourierCoeff (ξ j)) hpu
    rw [fourierCoeff_fourierMultiplier, fourierCoeff_toTorusDist, fourierCoeff_toTorusDist,
      mkTorusSobolev_coeff] at heq
    dsimp only [cf] at heq
    rw [Set.indicator_of_mem (Set.mem_range_self j)] at heq
    have hu_eq : u.coeff (ξ j) = w (ξ j) := mul_left_cancel₀ (hξ j).2.1 heq
    dsimp only [Function.comp_apply]
    rw [fourierCoeff_toTorusDist, hu_eq, hw_sq, ← Real.rpow_add (one_add_l2NormSq_pos _)]
    have hexp : k + m - r + (-k - m + r) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hconst] at hcomp
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hcomp.tendsto_atTop_zero
  norm_num at h10

/-- Closed-range characterization of GS-$r$: a Fourier multiplier $p(D)$ with symbol
$p \in S^{[m]}(\mathbb{Z}^n)$ is GS-$r$ if and only if for every $k \in \mathbb{R}$, its Sobolev
range in $H^k(\mathbb{T}^n)$ is closed. -/
theorem isGS_iff_forall_isClosed_sobolevRange {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ}
    (_hr : 0 ≤ r) (hp : HasIntrinsicOrder p m) :
    IsGS p hp.exists_order m r ↔ ∀ k : ℝ, IsClosed (sobolevRange p hp.exists_order m r k) := by
  constructor
  · intro hgs k
    rw [← closure_subset_iff_isClosed]
    intro f hfcl
    have hann : InTransposeKerAnnihilator p hp.exists_order (toTorusDist f) := by
      rw [inTransposeKerAnnihilator_iff_fourierCoeff_eq_zero]
      intro ξ hp0
      let L : Fin n → ℝ := fun _ ↦ 2 * Real.pi
      have hsub : sobolevRange p hp.exists_order m r k ⊆
          (PeriodicBox.coeffCLM L k ξ) ⁻¹' {0} := by
        intro g hg
        rw [mem_sobolevRange_iff] at hg
        obtain ⟨u, hpu⟩ := hg
        have heq := congrArg (fun v : TorusDist n ↦ v.fourierCoeff ξ) hpu
        rw [fourierCoeff_fourierMultiplier, fourierCoeff_toTorusDist,
          fourierCoeff_toTorusDist, hp0, zero_mul] at heq
        simpa [PeriodicBox.coeffCLM_apply] using heq.symm
      have hcl_sub : closure (sobolevRange p hp.exists_order m r k) ⊆
          (PeriodicBox.coeffCLM L k ξ) ⁻¹' {0} :=
        closure_minimal hsub (isClosed_singleton.preimage (PeriodicBox.coeffCLM L k ξ).continuous)
      have hf0 := hcl_sub hfcl
      simpa [PeriodicBox.coeffCLM_apply] using hf0
    have hfsob : MemSobolev k (toTorusDist f) :=
      (memSobolev_iff_mem_range_toTorusDist (toTorusDist f)).2 ⟨f, rfl⟩
    obtain ⟨u, hu, hpu⟩ := (isGS_iff p hp.exists_order m r).1 hgs k (toTorusDist f) hfsob hann
    rw [mem_sobolevRange_iff]
    exact ⟨ofMemSobolev u hu, by rwa [toTorusDist_ofMemSobolev]⟩
  · intro hclosed
    by_contra hnot
    exact not_isClosed_sobolevRange_of_not_isGS hp.exists_order m r 0 hnot (hclosed 0)

/-- Three-way equivalence characterizing GS-$r$ for a Fourier multiplier of intrinsic order $m$:
symbol lower bound, Sobolev solvability with loss of $r$ derivatives, and closed Sobolev range at
every order $k \in \mathbb{R}$. -/
theorem isGS_tfae {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ}
    (hr : 0 ≤ r) (hp : HasIntrinsicOrder p m) :
    List.TFAE
      [∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 → K * (l1Norm ξ) ^ (m - r) ≤ ‖p ξ‖,
        IsGS p hp.exists_order m r,
        ∀ k : ℝ, IsClosed (sobolevRange p hp.exists_order m r k)] := by
  tfae_have 1 ↔ 2 := (isGS_iff_lower_bound hr hp).symm
  tfae_have 2 ↔ 3 := isGS_iff_forall_isClosed_sobolevRange hr hp
  tfae_finish

/-- Counterexample showing that a GS-$r$ operator of intrinsic order $m$ need not map all of
$H^{k + m - r}(\mathbb{T}^n)$ into $H^k(\mathbb{T}^n)$: for the heat operator
$\partial_{x_1} - \Delta_{\mathbb{T}^1}$ on $\mathbb{T}^2$ (intrinsic order $m = 2$, GS-$1$) and
every $k \in \mathbb{R}$, there exists $u \in H^{k + 2 - 1}(\mathbb{T}^2)$ such that
$(\partial_{x_1} - \Delta_{\mathbb{T}^1}) u \notin H^k(\mathbb{T}^2)$. -/
theorem heatOp_not_maps_all_sobolev_to_sobolev (k : ℝ) :
    ∃ u : TorusElliptic.TorusSobolev 2 (k + 2 - 1),
      ¬ MemSobolev k (heatOp 1 (toTorusDist u)) := by
  classical
  let ξ : ℕ → Fin 2 → ℤ := fun j ↦ ![0, ((j + 1 : ℕ) : ℤ)]
  have hinj : Function.Injective ξ := fun a b h ↦ by
    have h1 := congrFun h 1
    simp only [ξ, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hnat : a + 1 = b + 1 := by exact_mod_cast h1
    omega
  let c : (Fin 2 → ℤ) → ℂ := fun η ↦
    if η 0 = 0 ∧ 1 ≤ η 1 then
      (((1 + (η 1 : ℝ) ^ 2) ^ (-(k + 1) / 2) * (η 1 : ℝ) ^ (-(3 : ℝ) / 4) : ℝ) : ℂ)
    else 0
  have hl2_ξ : ∀ j : ℕ, l2NormSq (ξ j) = ((j + 1 : ℕ) : ℝ) ^ 2 := fun j ↦ by
    simp [l2NormSq_def, Fin.sum_univ_two, ξ]
  have hc_ξ : ∀ j : ℕ, c (ξ j) =
      (((1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ (-(k + 1) / 2) *
        ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) : ℝ) : ℂ) := fun j ↦ by
    have h0 : (ξ j) 0 = 0 := rfl
    have h1 : (ξ j) 1 = ((j + 1 : ℕ) : ℤ) := rfl
    have hcond : (ξ j) 0 = 0 ∧ 1 ≤ (ξ j) 1 := ⟨h0, by rw [h1]; omega⟩
    dsimp only [c]
    rw [ite_eq_left_iff.2 fun h ↦ absurd hcond h, h1, Int.cast_natCast]
  have hnorm_c_sq : ∀ j : ℕ,
      ‖c (ξ j)‖ ^ 2 = (1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ (-(k + 1)) *
        ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := fun j ↦ by
    have hmpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have h1pos : (0 : ℝ) < 1 + ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [hc_ξ j, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos h1pos _) (Real.rpow_pos_of_pos hmpos _)),
      mul_pow, ← Real.rpow_natCast ((1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ (-(k + 1) / 2)) 2,
      ← Real.rpow_mul h1pos.le,
      ← Real.rpow_natCast (((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) 2,
      ← Real.rpow_mul hmpos.le]
    congr 2 <;> push_cast <;> ring
  have hsum_u : Summable fun η : Fin 2 → ℤ ↦ (1 + l2NormSq η) ^ (k + 2 - 1) * ‖c η‖ ^ 2 := by
    have hsupp : ∀ η, η ∉ Set.range ξ → (1 + l2NormSq η) ^ (k + 2 - 1) * ‖c η‖ ^ 2 = 0 := by
      intro η hnot
      have hcond : ¬ (η 0 = 0 ∧ 1 ≤ η 1) := by
        rintro ⟨h0, h1⟩
        refine hnot ⟨(η 1).natAbs - 1, ?_⟩
        ext i
        fin_cases i
        · exact h0.symm
        · change ((((η 1).natAbs - 1 + 1 : ℕ) : ℤ)) = η 1
          omega
      simp [c, hcond]
    rw [← hinj.summable_iff hsupp]
    have hpseries : Summable fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
      have h1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        Real.summable_nat_rpow_inv.2 (by norm_num)
      have h2 := (summable_nat_add_iff 1).2 h1
      refine h2.congr fun j ↦ ?_
      rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _)]
    refine hpseries.congr fun j ↦ ?_
    dsimp only [Function.comp_apply]
    have h1pos : (0 : ℝ) < 1 + ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [hl2_ξ j, hnorm_c_sq j, show k + 2 - 1 = k + 1 by ring, ← mul_assoc,
      ← Real.rpow_add h1pos, add_neg_cancel, Real.rpow_zero, one_mul]
  let u : TorusElliptic.TorusSobolev 2 (k + 2 - 1) := mkTorusSobolev (k + 2 - 1) c hsum_u
  refine ⟨u, fun hmem ↦ ?_⟩
  rw [memSobolev_iff] at hmem
  have hcomp := hmem.comp_injective hinj
  have hlim : Tendsto ((fun η ↦ (1 + l2NormSq η) ^ k *
      ‖(heatOp 1 (toTorusDist u)).fourierCoeff η‖ ^ 2) ∘ ξ) atTop (𝓝 0) :=
    hcomp.tendsto_atTop_zero
  have hge : ∀ j : ℕ, (1 / 2 : ℝ) ≤
      (1 + l2NormSq (ξ j)) ^ k * ‖(heatOp 1 (toTorusDist u)).fourierCoeff (ξ j)‖ ^ 2 := by
    intro j
    have hm1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hmpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by linarith
    have h1pos : (0 : ℝ) < 1 + ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hheat : ‖heatSymbol 1 (ξ j)‖ = ((j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [heatSymbol_apply]
      have h0 : (ξ j) 0 = 0 := rfl
      have h1 : (ξ j) 1 = ((j + 1 : ℕ) : ℤ) := rfl
      simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, h0, h1, Int.cast_zero, mul_zero,
        zero_add, Int.cast_natCast, norm_pow, Complex.norm_natCast]
    rw [fourierCoeff_heatOp, fourierCoeff_toTorusDist, mkTorusSobolev_coeff, norm_mul, mul_pow,
      hl2_ξ j, hheat, hnorm_c_sq j]
    have hexp1 : (1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ k * (1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ (-(k + 1)) =
        (1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add h1pos]; congr 1; ring
    have hexp2 : (((j + 1 : ℕ) : ℝ) ^ 2) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) =
        ((j + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← pow_mul, ← Real.rpow_natCast ((j + 1 : ℕ) : ℝ) (2 * 2), ← Real.rpow_add hmpos]
      congr 1; norm_num
    have hterm : (1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ k *
        ((((j + 1 : ℕ) : ℝ) ^ 2) ^ 2 *
          ((1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ (-(k + 1)) * ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))) =
        ((j + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) / (1 + ((j + 1 : ℕ) : ℝ) ^ 2) := by
      calc
        (1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ k *
            ((((j + 1 : ℕ) : ℝ) ^ 2) ^ 2 *
              ((1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ (-(k + 1)) * ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)))
            = ((1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ k * (1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ (-(k + 1))) *
              ((((j + 1 : ℕ) : ℝ) ^ 2) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) := by ring
        _ = (1 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ (-1 : ℝ) * ((j + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) := by
              rw [hexp1, hexp2]
        _ = ((j + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) / (1 + ((j + 1 : ℕ) : ℝ) ^ 2) := by
              rw [Real.rpow_neg_one, inv_mul_eq_div]
    rw [hterm, le_div_iff₀ h1pos]
    have hsq_le : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((j + 1 : ℕ) : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    nlinarith
  have hle0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' hlim hge
  norm_num at hle0

/-- If $0 < |p(\xi)| \le K' |\xi|^{m - r'}$ for infinitely many nonzero $\xi \in \mathbb{Z}^n$,
then the Sobolev range of $p(D)$ in $H^k(\mathbb{T}^n)$ is not closed for any $0 \le r < r'$ and
$k \in \mathbb{R}$. -/
theorem not_isClosed_sobolevRange_of_infinite_upper_bound {n : ℕ} {p : (Fin n → ℤ) → ℂ}
    {m r' : ℝ} (hr' : 0 < r') (hp : HasIntrinsicOrder p m)
    (hinf : ∃ K' > (0 : ℝ),
      {ξ : Fin n → ℤ | ξ ≠ 0 ∧ 0 < ‖p ξ‖ ∧ ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - r')}.Infinite) :
    ∀ r : ℝ, 0 ≤ r → r < r' → ∀ k : ℝ, ¬ IsClosed (sobolevRange p hp.exists_order m r k) :=
  fun r hr hrr' k ↦
    not_isClosed_sobolevRange_of_not_isGS hp.exists_order m r k
      (not_isGS_of_infinite_upper_bound hr' hp hinf r hr hrr')

/-- Whenever $0 \le r < \mathrm{ind}_{GS}(p(D))$, the Sobolev range of $p(D)$ in
$H^k(\mathbb{T}^n)$ is not closed for any $k \in \mathbb{R}$. -/
theorem not_isClosed_sobolevRange_of_lt_indGS {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ}
    (hr : 0 ≤ r) (hp : HasIntrinsicOrder p m)
    (hlt : ENNReal.ofReal r < indGS p hp.exists_order m) :
    ∀ k : ℝ, ¬ IsClosed (sobolevRange p hp.exists_order m r k) :=
  fun k ↦ not_isClosed_sobolevRange_of_not_isGS hp.exists_order m r k fun hgs ↦
    not_le_of_gt hlt (indGS_le_of_isGS hr hgs)

end Papers.arxiv_2503_17466

end
