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

public import Papers.arxiv_2503_17466.WaveOperator

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem

/-!
# Wave Operator Applications: Prime Parameters and Transcendental / Algebraic Speeds

This module formalizes Examples 5.5 and 5.6 of `arXiv:2503.17466` (`main_v2.tex:1695–1700`),
including the admissibility counterexamples and sharp prime-parameter $C^k$ solvability,
regularity, and arbitrarily-low-regularity characterizations for
$\partial_{x_1}^2 - \lambda \Delta_{\mathbb{T}^n}$, together with the applications to
$\eta = e$ and algebraic irrational speeds. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17466.wave_dim3_sqrt_two_admissibility_counterexample`,
  `Papers.arxiv_2503_17466.waveSymbol_prime_zero_iff_eq_zero`,
  `Papers.arxiv_2503_17466.exists_contDiff_sol_waveOp_prime`,
  `Papers.arxiv_2503_17466.exists_contDiff_sol_waveOp_prime_of_zero_mean`,
  `Papers.arxiv_2503_17466.exists_smooth_zero_mean_unsolvable_waveOp_prime`,
  `Papers.arxiv_2503_17466.contDiff_evalTorus_waveOp_prime_dim1_or_dim2`,
  `Papers.arxiv_2503_17466.contDiff_evalTorus_waveOp_prime_dim3`,
  `Papers.arxiv_2503_17466.exists_kernel_not_memSobolev_waveOp_prime`:
  counterexamples and sharp repairs for Example 5.5 across all $n \ge 1$ and primes $\lambda$.
* `Papers.arxiv_2503_17466.wave_exp_one_indGS_bounds`,
  `Papers.arxiv_2503_17466.wave_isAlgebraic_indGH_bounds`:
  Example 5.6 bounds for $\eta = e$ and algebraic irrationals with $\eta^2 \notin \mathbb{Q}$.

## Source correspondence

* `main_v2.tex` (`arXiv:2503.17466`):
  * Section 5.2 (lines 1695–1700): Examples 5.5 and 5.6.

## Formalization Notes

See `README.md#formalization-notes` (§4) for the admissibility and $n = 3$ regularity
discrepancies in Example 5.5 and their sharp repairs proved here.
-/

public section

open Complex Filter Function PaperLib Set
open scoped ENNReal Real Topology

noncomputable section

namespace Papers.arxiv_2503_17466

local instance instFactTwoPiPosWaveExamples : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Admissibility counterexample on $\mathbb{T}^4$ ($n = 3$) with prime $\lambda = 2$: there
exists a smooth periodic function $f \in C^\infty(\mathbb{T}^4)$ with $\widehat{f}(0) = 0$ for
which $\partial_{x_1}^2 u - 2 \Delta_{\mathbb{T}^3} u = f$ has no distributional solution
$u \in \mathscr{D}'(\mathbb{T}^4)$. -/
theorem wave_dim3_sqrt_two_admissibility_counterexample :
    Nat.Prime 2 ∧
      ∃ f : SmoothTorus 4, f.fourierCoeff 0 = 0 ∧
        ¬ ∃ u : TorusDist 4, waveOp 3 (Real.sqrt 2) u = TorusDistribution.ofSmooth f := by
  refine ⟨Nat.prime_two, ?_⟩
  let ξ₀ : Fin 4 → ℤ := ![2, 1, 1, 0]
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [ξ₀] at this
  refine ⟨SmoothTorusFun.fourierMode ξ₀, ?_, ?_⟩
  · rw [SmoothTorusFun.fourierCoeff_fourierMode,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hξ₀_ne)]
  · rintro ⟨u, hu⟩
    have hcoeff := congrArg (fun w : TorusDist 4 ↦ w.fourierCoeff ξ₀) hu
    rw [fourierCoeff_waveOp, TorusDistribution.fourierCoeff_ofSmooth,
      SmoothTorusFun.fourierCoeff_fourierMode, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hcoeff
    have hsym0 : waveSymbol 3 (Real.sqrt 2) ξ₀ = 0 := by
      rw [waveSymbol_eq_zero_iff, Fin.sum_univ_three, Real.sq_sqrt (by norm_num)]
      simp [ξ₀]; norm_num
    rw [hsym0, zero_mul] at hcoeff
    exact zero_ne_one hcoeff

private lemma sqrt_prime_props {lam : ℕ} (hlam : lam.Prime) :
    0 < Real.sqrt (lam : ℝ) ∧ Irrational (Real.sqrt (lam : ℝ)) ∧
      (Real.sqrt (lam : ℝ)) ^ 2 = (lam : ℝ) / ((1 : ℕ) : ℝ) := by
  have hpos : 0 < Real.sqrt (lam : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hlam.pos)
  have hsqrt_eq : Real.sqrt (lam : ℝ) = (lam : ℝ) ^ ((2 : ℕ) : ℝ)⁻¹ := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have hirr : Irrational (Real.sqrt (lam : ℝ)) := by
    rw [hsqrt_eq]; exact irrational_rpow_prime_inv (le_refl 2) hlam
  have hsq : (Real.sqrt (lam : ℝ)) ^ 2 = (lam : ℝ) / ((1 : ℕ) : ℝ) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg lam), Nat.cast_one, div_one]
  exact ⟨hpos, hirr, hsq⟩

private lemma padicValNat_eq_factorization' {q m : ℕ} (hq : q.Prime) :
    padicValNat q m = m.factorization q :=
  Nat.padicValNat_def.trans (Nat.factorization_def m hq).symm

private lemma prime_mod4_iff_exists_odd_padicVal {lam : ℕ} (hlam : lam.Prime) :
    (∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ (Odd (padicValNat q lam) ∨ Odd (padicValNat q 1))) ↔
      lam % 4 = 3 := by
  constructor
  · rintro ⟨q, hq, hq4, hodd | hodd⟩
    · by_cases hql : q = lam
      · subst hql; exact hq4
      · have hnd : ¬ q ∣ lam := fun hdvd ↦ by
          rcases (Nat.dvd_prime hlam).1 hdvd with hq1 | hqlam
          · exact hq.ne_one hq1
          · exact hql hqlam
        rw [padicValNat_eq_factorization' hq, Nat.factorization_eq_zero_of_not_dvd hnd] at hodd
        exact absurd hodd (by decide)
    · rw [padicValNat_eq_factorization' hq, Nat.factorization_one, Finsupp.zero_apply] at hodd
      exact absurd hodd (by decide)
  · intro h4
    refine ⟨lam, hlam, h4, Or.inl ?_⟩
    rw [padicValNat_eq_factorization' hlam, hlam.factorization_self]
    exact odd_one

private lemma prime_isThreeSquareExceptional_iff {lam : ℕ} (hlam : lam.Prime) :
    (lam * 1).IsThreeSquareExceptional ↔ lam % 8 = 7 := by
  rw [mul_one]
  refine Nat.isThreeSquareExceptional_iff_mod_eight_eq_seven fun h4 ↦ ?_
  have h2 : 2 ∣ lam := dvd_trans (by decide : 2 ∣ 4) h4
  have hle := Nat.le_of_dvd hlam.pos h4
  rcases (Nat.dvd_prime hlam).1 h2 with h21 | h2lam <;> omega

/-- Exact characterization of when `waveSymbol n (Real.sqrt lam)` vanishes only at the origin
for a prime $\lambda$ and $n \ge 1$. -/
theorem waveSymbol_prime_zero_iff_eq_zero {n lam : ℕ} (hn : 1 ≤ n) (hlam : lam.Prime) :
    (∀ ξ : Fin (n + 1) → ℤ, waveSymbol n (Real.sqrt (lam : ℝ)) ξ = 0 → ξ = 0) ↔
      n = 1 ∨ (n = 2 ∧ lam % 4 = 3) ∨ (n = 3 ∧ lam % 8 = 7) := by
  obtain ⟨hpos, hirr, hsq⟩ := sqrt_prime_props hlam
  have hgs := (indGS_wave_of_irrational_sq_rat hn hpos hirr hlam.pos zero_lt_one
    (Nat.coprime_one_right lam) hsq).2
  have hord := (hasIntrinsicOrder_waveSymbol hn hpos.ne').exists_order
  have hgh_iff := isGloballyHypoelliptic_waveOp_iff_of_irrational_sq_rat hn hpos hirr
    hlam.pos zero_lt_one (Nat.coprime_one_right lam) hsq
  rw [prime_mod4_iff_exists_odd_padicVal hlam, prime_isThreeSquareExceptional_iff hlam] at hgh_iff
  rw [← hgh_iff, isGloballyHypoelliptic_waveOp_iff_indGH_lt_top hn hpos.ne']
  constructor
  · intro hall
    have hfin : {ξ : Fin (n + 1) → ℤ | waveSymbol n (Real.sqrt (lam : ℝ)) ξ = 0}.Finite :=
      (Set.finite_singleton (0 : Fin (n + 1) → ℤ)).subset fun ξ hξ ↦ hall ξ hξ
    have hgh : IsGH (waveSymbol n (Real.sqrt (lam : ℝ))) hord 2 2 :=
      (isGH_iff_isGS_of_finite_zeros (by norm_num)
        (hasIntrinsicOrder_waveSymbol hn hpos.ne') hfin).2 hgs
    exact lt_of_le_of_lt (indGH_le_of_isGH (by norm_num) hgh) ENNReal.ofReal_lt_top
  · intro hlt ξ hξ
    by_contra hne
    have hinf : {ζ : Fin (n + 1) → ℤ | waveSymbol n (Real.sqrt (lam : ℝ)) ζ = 0}.Infinite := by
      let f : ℕ → Fin (n + 1) → ℤ := fun k i ↦ ((k + 1 : ℕ) : ℤ) * ξ i
      have hf_inj : Function.Injective f := by
        obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), ξ j ≠ 0 := by
          by_contra h0; push Not at h0; exact hne (funext h0)
        intro k₁ k₂ heq
        have hmul := mul_right_cancel₀ hj (congrFun heq j)
        omega
      refine Set.infinite_of_injective_forall_mem hf_inj fun k ↦ ?_
      rw [waveSymbol_eq_zero_iff] at hξ
      rw [Set.mem_ofPred_eq, waveSymbol_eq_zero_iff]
      have hscale : (f k 0 : ℝ) ^ 2 = (((k + 1 : ℕ) : ℝ) ^ 2) * (ξ 0 : ℝ) ^ 2 := by
        simp only [f, Int.cast_mul, Int.cast_natCast]; ring
      have hsum : ∑ j : Fin n, (f k j.succ : ℝ) ^ 2 =
          (((k + 1 : ℕ) : ℝ) ^ 2) * ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [f, Int.cast_mul, Int.cast_natCast]; ring
      rw [hscale, hsum, ← mul_assoc, mul_comm ((Real.sqrt (lam : ℝ)) ^ 2), mul_assoc, hξ]
    have htop : indGH (waveSymbol n (Real.sqrt (lam : ℝ))) hord 2 = ⊤ :=
      (indGH_eq_top_iff _ _ _).mpr fun _ hr hgh ↦
        hinf ((isGH_iff_finite_zeros_and_lower_bound hr
          (hasIntrinsicOrder_waveSymbol hn hpos.ne')).mp hgh).1
    exact (lt_irrefl ⊤) (htop ▸ hlt)

/-- Repaired $C^k$ solvability for Example 5.5: for any $n \ge 1$, prime $\lambda$, and
$k > (n + 1) / 2$, the wave equation $\partial_{x_1}^2 u - \lambda \Delta_{\mathbb{T}^n} u = f$
with $f \in C^k(\mathbb{T}^{n+1})$ satisfying the exact admissibility condition
$\widehat{f}(\xi) = 0$ whenever $-\xi_1^2 + \lambda \|\xi'\|^2 = 0$ admits a solution
$u \in C^{k - \lceil n / 2 \rceil - 1}(\mathbb{T}^{n+1})$ (where $\lceil n / 2 \rceil = (n + 1) / 2$
in $\mathbb{N}$). -/
theorem exists_contDiff_sol_waveOp_prime {n lam k : ℕ} (hn : 1 ≤ n) (hlam : lam.Prime)
    (hk : ((n + 1 : ℕ) : ℝ) / 2 < (k : ℝ)) {f : (Fin (n + 1) → ℝ) → ℂ}
    (hf : ContDiff ℝ k f) (hper : TorusElliptic.IsTwoPiPeriodic f)
    (hadm : ∀ ξ : Fin (n + 1) → ℤ,
      waveSymbol n (Real.sqrt (lam : ℝ)) ξ = 0 → TorusElliptic.torusFourierCoeff f ξ = 0) :
    ∃ (u : TorusDist (n + 1)) (hu : MemSobolev (k : ℝ) u),
      (∀ ξ : Fin (n + 1) → ℤ,
        (waveOp n (Real.sqrt (lam : ℝ)) u).fourierCoeff ξ = TorusElliptic.torusFourierCoeff f ξ) ∧
      ContDiff ℝ (k - (n + 1) / 2 - 1 : ℕ)
        (TorusElliptic.evalTorus (ofMemSobolev u hu)) ∧
      TorusElliptic.IsTwoPiPeriodic (TorusElliptic.evalTorus (ofMemSobolev u hu)) := by
  obtain ⟨hpos, hirr, hsq⟩ := sqrt_prime_props hlam
  have hgs := (indGS_wave_of_irrational_sq_rat hn hpos hirr hlam.pos zero_lt_one
    (Nat.coprime_one_right lam) hsq).2
  have hk_nat : (n + 1) / 2 + 1 ≤ k := by
    have h2 : ((n + 1 : ℕ) : ℝ) < 2 * (k : ℝ) := by linarith
    have h2' : n + 1 < 2 * k := by exact_mod_cast h2
    omega
  have hk' : ((k - (n + 1) / 2 - 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 < (k : ℝ) := by
    have hsub : ((k - (n + 1) / 2 - 1 : ℕ) : ℝ) = (k : ℝ) - ((n + 1) / 2 : ℕ) - 1 := by
      have : (n + 1) / 2 ≤ k := by omega
      rw [Nat.cast_sub (by omega : 1 ≤ k - (n + 1) / 2), Nat.cast_sub this, Nat.cast_one]
    have hdiv : ((n + 1 : ℕ) : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) + 1 := by
      have : n + 1 ≤ 2 * ((n + 1) / 2) + 1 := by omega
      exact_mod_cast this
    linarith
  have hk'_lt : ((k - (n + 1) / 2 - 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 < (k : ℝ) + 2 - 2 := by
    linarith
  obtain ⟨u, hu, heq, -, -⟩ :=
    exists_contDiff_sol_of_isGS_contDiff hgs hk'_lt hf hper hadm
  have hu' : MemSobolev (k : ℝ) u := by simpa only [add_sub_cancel_right] using hu
  exact ⟨u, hu', fun ξ ↦ by rw [waveOp_eq_fourierMultiplier n hn hpos.ne']; exact heq ξ,
    TorusElliptic.contDiff_evalTorus_of_lt hk' (ofMemSobolev u hu'),
    TorusElliptic.isTwoPiPeriodic_evalTorus (ofMemSobolev u hu')⟩

/-- When $n = 1$, $(n = 2 \land \lambda \equiv 3 \pmod 4)$, or
$(n = 3 \land \lambda \equiv 7 \pmod 8)$, the single zero-mean condition $\widehat{f}(0) = 0$
is sufficient for $C^k \to C^{k - \lceil n / 2 \rceil - 1}$ solvability in Example 5.5. -/
theorem exists_contDiff_sol_waveOp_prime_of_zero_mean {n lam k : ℕ} (hn : 1 ≤ n)
    (hlam : lam.Prime) (hzero : n = 1 ∨ (n = 2 ∧ lam % 4 = 3) ∨ (n = 3 ∧ lam % 8 = 7))
    (hk : ((n + 1 : ℕ) : ℝ) / 2 < (k : ℝ)) {f : (Fin (n + 1) → ℝ) → ℂ}
    (hf : ContDiff ℝ k f) (hper : TorusElliptic.IsTwoPiPeriodic f)
    (hmean : TorusElliptic.torusFourierCoeff f 0 = 0) :
    ∃ (u : TorusDist (n + 1)) (hu : MemSobolev (k : ℝ) u),
      (∀ ξ : Fin (n + 1) → ℤ,
        (waveOp n (Real.sqrt (lam : ℝ)) u).fourierCoeff ξ = TorusElliptic.torusFourierCoeff f ξ) ∧
      ContDiff ℝ (k - (n + 1) / 2 - 1 : ℕ)
        (TorusElliptic.evalTorus (ofMemSobolev u hu)) ∧
      TorusElliptic.IsTwoPiPeriodic (TorusElliptic.evalTorus (ofMemSobolev u hu)) := by
  refine exists_contDiff_sol_waveOp_prime hn hlam hk hf hper fun ξ hξ ↦ ?_
  rw [(waveSymbol_prime_zero_iff_eq_zero hn hlam).2 hzero ξ hξ]
  exact hmean

/-- Conversely, in every remaining prime case ($(n = 2 \land \lambda \not\equiv 3 \pmod 4)$,
$(n = 3 \land \lambda \not\equiv 7 \pmod 8)$, or $n \ge 4$), $\widehat{f}(0) = 0$ does not
suffice for solvability: there exists a smooth zero-mean $f \in C^\infty(\mathbb{T}^{n+1})$
outside the distributional range of $\partial_{x_1}^2 - \lambda \Delta_{\mathbb{T}^n}$. -/
theorem exists_smooth_zero_mean_unsolvable_waveOp_prime {n lam : ℕ} (hn : 1 ≤ n)
    (hlam : lam.Prime) (hrem : (n = 2 ∧ lam % 4 ≠ 3) ∨ (n = 3 ∧ lam % 8 ≠ 7) ∨ 4 ≤ n) :
    ∃ f : SmoothTorus (n + 1), f.fourierCoeff 0 = 0 ∧
      ¬ ∃ u : TorusDist (n + 1),
        waveOp n (Real.sqrt (lam : ℝ)) u = TorusDistribution.ofSmooth f := by
  have hnot : ¬ (∀ ξ : Fin (n + 1) → ℤ, waveSymbol n (Real.sqrt (lam : ℝ)) ξ = 0 → ξ = 0) := by
    rw [waveSymbol_prime_zero_iff_eq_zero hn hlam]
    rcases hrem with ⟨rfl, h4⟩ | ⟨rfl, h8⟩ | hn4 <;> omega
  push Not at hnot
  obtain ⟨ξ₀, hsym0, hne⟩ := hnot
  refine ⟨SmoothTorusFun.fourierMode ξ₀, ?_, ?_⟩
  · rw [SmoothTorusFun.fourierCoeff_fourierMode, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  · rintro ⟨u, hu⟩
    have hcoeff := congrArg (fun w : TorusDist (n + 1) ↦ w.fourierCoeff ξ₀) hu
    rw [fourierCoeff_waveOp, TorusDistribution.fourierCoeff_ofSmooth,
      SmoothTorusFun.fourierCoeff_fourierMode,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsym0, zero_mul] at hcoeff
    exact zero_ne_one hcoeff

/-- Positive $C^k \to C^{k - 2}$ regularity for Example 5.5 when $n = 1$ or
($n = 2$ and $\lambda \equiv 3 \pmod 4$) with $k > (n + 1) / 2$. -/
theorem contDiff_evalTorus_waveOp_prime_dim1_or_dim2 {n lam k : ℕ} (hlam : lam.Prime)
    (hcase : n = 1 ∨ (n = 2 ∧ lam % 4 = 3)) (hk : ((n + 1 : ℕ) : ℝ) / 2 < (k : ℝ))
    {f : (Fin (n + 1) → ℝ) → ℂ} (hf : ContDiff ℝ k f)
    (hper : TorusElliptic.IsTwoPiPeriodic f) {u : TorusDist (n + 1)}
    (heq : ∀ ξ : Fin (n + 1) → ℤ,
      (waveOp n (Real.sqrt (lam : ℝ)) u).fourierCoeff ξ = TorusElliptic.torusFourierCoeff f ξ) :
    ∃ hu : MemSobolev (k : ℝ) u,
      ContDiff ℝ (k - 2 : ℕ) (TorusElliptic.evalTorus (ofMemSobolev u hu)) ∧
      TorusElliptic.IsTwoPiPeriodic (TorusElliptic.evalTorus (ofMemSobolev u hu)) := by
  have hn : 1 ≤ n := by rcases hcase with rfl | ⟨rfl, _⟩ <;> omega
  obtain ⟨hpos, hirr, hsq⟩ := sqrt_prime_props hlam
  have hgs := (indGS_wave_of_irrational_sq_rat hn hpos hirr hlam.pos zero_lt_one
    (Nat.coprime_one_right lam) hsq).2
  have hfin : {ξ : Fin (n + 1) → ℤ | waveSymbol n (Real.sqrt (lam : ℝ)) ξ = 0}.Finite :=
    (Set.finite_singleton 0).subset fun ξ hξ ↦
      (waveSymbol_prime_zero_iff_eq_zero hn hlam).2
        (hcase.elim Or.inl fun h2 ↦ Or.inr (Or.inl h2)) ξ hξ
  have hgh : IsGH (waveSymbol n (Real.sqrt (lam : ℝ)))
      (hasIntrinsicOrder_waveSymbol hn hpos.ne').exists_order 2 2 :=
    (isGH_iff_isGS_of_finite_zeros (by norm_num)
      (hasIntrinsicOrder_waveSymbol hn hpos.ne') hfin).2 hgs
  have hk2 : 2 ≤ k := by
    have hlt : (2 : ℝ) < 2 * (k : ℝ) := by
      have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
      linarith
    have hlt' : 2 < 2 * k := by exact_mod_cast hlt
    omega
  have hk' : ((k - 2 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 < (k : ℝ) := by
    rw [Nat.cast_sub hk2, Nat.cast_ofNat]
    have hn2 : ((n + 1 : ℕ) : ℝ) ≤ 3 := by
      rcases hcase with rfl | ⟨rfl, _⟩ <;> norm_num
    linarith
  have heq' : ∀ ξ : Fin (n + 1) → ℤ,
      (fourierMultiplier (waveSymbol n (Real.sqrt (lam : ℝ)))
        (hasIntrinsicOrder_waveSymbol hn hpos.ne').exists_order u).fourierCoeff ξ =
        TorusElliptic.torusFourierCoeff f ξ := fun ξ ↦ by
    rw [← waveOp_eq_fourierMultiplier n hn hpos.ne']; exact heq ξ
  have hfsob := memSobolev_of_contDiff_isTwoPiPeriodic hf hper heq'
  have hu : MemSobolev (k : ℝ) u := by
    have h := (isGH_iff _ _ _ _).1 hgh (k : ℝ) u hfsob
    rwa [add_sub_cancel_right] at h
  exact ⟨hu, TorusElliptic.contDiff_evalTorus_of_lt hk' (ofMemSobolev u hu),
    TorusElliptic.isTwoPiPeriodic_evalTorus (ofMemSobolev u hu)⟩

/-- Repaired $C^k \to C^{k - 3}$ regularity for Example 5.5 in the $n = 3$,
$\lambda \equiv 7 \pmod 8$ case with $k > 2$: `waveOp 3 (Real.sqrt lam)` is GH-$2$, so every
distributional solution lies in $C^{k - 3}(\mathbb{T}^4)$. -/
theorem contDiff_evalTorus_waveOp_prime_dim3 {lam k : ℕ} (hlam : lam.Prime)
    (h8 : lam % 8 = 7) (hk : ((3 + 1 : ℕ) : ℝ) / 2 < (k : ℝ))
    {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ k f)
    (hper : TorusElliptic.IsTwoPiPeriodic f) {u : TorusDist 4}
    (heq : ∀ ξ : Fin 4 → ℤ,
      (waveOp 3 (Real.sqrt (lam : ℝ)) u).fourierCoeff ξ = TorusElliptic.torusFourierCoeff f ξ) :
    ∃ hu : MemSobolev (k : ℝ) u,
      ContDiff ℝ (k - 3 : ℕ) (TorusElliptic.evalTorus (ofMemSobolev u hu)) ∧
      TorusElliptic.IsTwoPiPeriodic (TorusElliptic.evalTorus (ofMemSobolev u hu)) := by
  obtain ⟨hpos, hirr, hsq⟩ := sqrt_prime_props hlam
  have hgs := (indGS_wave_of_irrational_sq_rat (n := 3) (by omega) hpos hirr hlam.pos zero_lt_one
    (Nat.coprime_one_right lam) hsq).2
  have hfin : {ξ : Fin 4 → ℤ | waveSymbol 3 (Real.sqrt (lam : ℝ)) ξ = 0}.Finite :=
    (Set.finite_singleton 0).subset fun ξ hξ ↦
      (waveSymbol_prime_zero_iff_eq_zero (n := 3) (by omega) hlam).2
        (Or.inr (Or.inr ⟨rfl, h8⟩)) ξ hξ
  have hgh : IsGH (waveSymbol 3 (Real.sqrt (lam : ℝ)))
      (hasIntrinsicOrder_waveSymbol (n := 3) (by omega) hpos.ne').exists_order 2 2 :=
    (isGH_iff_isGS_of_finite_zeros (by norm_num)
      (hasIntrinsicOrder_waveSymbol (n := 3) (by omega) hpos.ne') hfin).2 hgs
  have hk3 : 3 ≤ k := by
    have : (2 : ℝ) < (k : ℝ) := by linarith
    have : 2 < k := by exact_mod_cast this
    omega
  have hk' : ((k - 3 : ℕ) : ℝ) + ((3 + 1 : ℕ) : ℝ) / 2 < (k : ℝ) := by
    have h4 : ((3 + 1 : ℕ) : ℝ) / 2 = 2 := by norm_num
    rw [Nat.cast_sub hk3, Nat.cast_ofNat, h4]; linarith
  have heq' : ∀ ξ : Fin 4 → ℤ,
      (fourierMultiplier (waveSymbol 3 (Real.sqrt (lam : ℝ)))
        (hasIntrinsicOrder_waveSymbol (n := 3) (by omega) hpos.ne').exists_order u).fourierCoeff ξ =
        TorusElliptic.torusFourierCoeff f ξ := fun ξ ↦ by
    rw [← waveOp_eq_fourierMultiplier 3 (by omega) hpos.ne']; exact heq ξ
  have hfsob := memSobolev_of_contDiff_isTwoPiPeriodic hf hper heq'
  have hu : MemSobolev (k : ℝ) u := by
    have h := (isGH_iff _ _ _ _).1 hgh (k : ℝ) u hfsob
    rwa [add_sub_cancel_right] at h
  exact ⟨hu, TorusElliptic.contDiff_evalTorus_of_lt hk' (ofMemSobolev u hu),
    TorusElliptic.isTwoPiPeriodic_evalTorus (ofMemSobolev u hu)⟩

/-- Repaired arbitrarily-low-regularity characterization for Example 5.5: in every remaining prime
case ($(n = 2 \land \lambda \not\equiv 3 \pmod 4)$, $(n = 3 \land \lambda \not\equiv 7 \pmod 8)$,
or $n \ge 4$), `waveOp n (Real.sqrt lam)` is not globally hypoelliptic and for every Sobolev order
$s \in \mathbb{R}$ admits a distributional homogeneous solution $u \notin H^s(\mathbb{T}^{n+1})$. -/
theorem exists_kernel_not_memSobolev_waveOp_prime {n lam : ℕ} (hn : 1 ≤ n) (hlam : lam.Prime)
    (hrem : (n = 2 ∧ lam % 4 ≠ 3) ∨ (n = 3 ∧ lam % 8 ≠ 7) ∨ 4 ≤ n) :
    ¬ TorusDistribution.IsGloballyHypoelliptic (waveOp n (Real.sqrt (lam : ℝ))) ∧
      ∀ s : ℝ, ∃ u : TorusDist (n + 1),
        waveOp n (Real.sqrt (lam : ℝ)) u = 0 ∧ ¬ MemSobolev s u := by
  obtain ⟨hpos, hirr, hsq⟩ := sqrt_prime_props hlam
  have hnot_all :
      ¬ (∀ ξ : Fin (n + 1) → ℤ, waveSymbol n (Real.sqrt (lam : ℝ)) ξ = 0 → ξ = 0) := by
    rw [waveSymbol_prime_zero_iff_eq_zero hn hlam]
    rcases hrem with ⟨rfl, h4⟩ | ⟨rfl, h8⟩ | hn4 <;> omega
  have hnot_gh :
      ¬ TorusDistribution.IsGloballyHypoelliptic (waveOp n (Real.sqrt (lam : ℝ))) := by
    rw [isGloballyHypoelliptic_waveOp_iff_of_irrational_sq_rat hn hpos hirr
      hlam.pos zero_lt_one (Nat.coprime_one_right lam) hsq,
      prime_mod4_iff_exists_odd_padicVal hlam, prime_isThreeSquareExceptional_iff hlam]
    rcases hrem with ⟨rfl, h4⟩ | ⟨rfl, h8⟩ | hn4 <;> omega
  refine ⟨hnot_gh, fun s ↦ ?_⟩
  push Not at hnot_all
  obtain ⟨ξ₀, hsym0, hne⟩ := hnot_all
  let seq : ℕ → Fin (n + 1) → ℤ := fun k i ↦ ((k + 1 : ℕ) : ℤ) * ξ₀ i
  have hseq_inj : Function.Injective seq := by
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), ξ₀ j ≠ 0 := by
      by_contra h0; push Not at h0; exact hne (funext h0)
    intro k₁ k₂ heq
    have hmul := mul_right_cancel₀ hj (congrFun heq j)
    omega
  have hseq_zero : ∀ k : ℕ, waveSymbol n (Real.sqrt (lam : ℝ)) (seq k) = 0 := fun k ↦ by
    rw [waveSymbol_eq_zero_iff] at hsym0 ⊢
    have h0 : (seq k 0 : ℝ) ^ 2 = (((k + 1 : ℕ) : ℝ) ^ 2) * (ξ₀ 0 : ℝ) ^ 2 := by
      simp only [seq, Int.cast_mul, Int.cast_natCast]; ring
    have hs : ∑ j : Fin n, (seq k j.succ : ℝ) ^ 2 =
        (((k + 1 : ℕ) : ℝ) ^ 2) * ∑ j : Fin n, (ξ₀ j.succ : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [seq, Int.cast_mul, Int.cast_natCast]; ring
    rw [h0, hs, ← mul_assoc, mul_comm ((Real.sqrt (lam : ℝ)) ^ 2), mul_assoc, hsym0]
  classical
  let c : (Fin (n + 1) → ℤ) → ℂ := fun ξ ↦
    if ξ ∈ Set.range seq then (((1 + l2NormSq ξ) ^ (-s / 2) : ℝ) : ℂ) else 0
  let M : ℕ := Int.toNat ⌈max (-s) 0⌉
  have hpoly : ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ξ : Fin (n + 1) → ℤ, ‖c ξ‖ ≤ C * (1 + ‖ξ‖) ^ K := by
    refine ⟨M, (1 + ((n + 1 : ℕ) : ℝ)) ^ ((M : ℝ) / 2), by positivity, fun ξ ↦ ?_⟩
    by_cases hmem : ξ ∈ Set.range seq
    · simp only [c, hmem, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (one_add_l2NormSq_pos ξ) _)]
      have hM : -s ≤ (M : ℝ) := by
        have h1 : max (-s) 0 ≤ (⌈max (-s) 0⌉ : ℝ) := Int.le_ceil _
        have h2 : (0 : ℤ) ≤ ⌈max (-s) 0⌉ := by exact_mod_cast ((le_max_right (-s) 0).trans h1)
        have h3 : (M : ℝ) = (⌈max (-s) 0⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2
        linarith [le_max_left (-s) 0]
      have h1 : (1 + l2NormSq ξ) ^ (-s / 2) ≤ (1 + l2NormSq ξ) ^ ((M : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_one_add_l2NormSq ξ) (by linarith)
      have h2 : (1 + l2NormSq ξ) ^ ((M : ℝ) / 2) ≤
          ((1 + ((n + 1 : ℕ) : ℝ)) * (1 + ‖ξ‖) ^ 2) ^ ((M : ℝ) / 2) :=
        Real.rpow_le_rpow (one_add_l2NormSq_pos ξ).le
          (one_add_l2NormSq_le_mul_one_add_pi_norm_sq ξ) (by positivity)
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (1 + ‖ξ‖) 2,
        ← Real.rpow_mul (by linarith [norm_nonneg ξ])] at h2
      have hpow : ((2 : ℕ) : ℝ) * ((M : ℝ) / 2) = (M : ℝ) := by push_cast; ring
      rw [hpow, Real.rpow_natCast] at h2
      exact h1.trans h2
    · simp only [c, hmem, ↓reduceIte, norm_zero]; positivity
  let u : TorusDist (n + 1) := TorusDistribution.ofFourierCoeffs c hpoly
  refine ⟨u, TorusDistribution.ext_fourierCoeff fun ξ ↦ ?_, fun hu ↦ ?_⟩
  · rw [fourierCoeff_waveOp, TorusDistribution.fourierCoeff_zero,
      TorusDistribution.fourierCoeff_ofFourierCoeffs]
    by_cases hmem : ξ ∈ Set.range seq
    · rcases hmem with ⟨k, rfl⟩
      rw [hseq_zero k, zero_mul]
    · simp only [c, hmem, ↓reduceIte, mul_zero]
  · rw [memSobolev_iff] at hu
    have hcomp := hu.comp_injective hseq_inj
    change Summable fun k : ℕ ↦
      (1 + l2NormSq (seq k)) ^ s * ‖u.fourierCoeff (seq k)‖ ^ 2 at hcomp
    have h1 : (fun k : ℕ ↦ (1 + l2NormSq (seq k)) ^ s * ‖u.fourierCoeff (seq k)‖ ^ 2) =
        fun _ : ℕ ↦ (1 : ℝ) := by
      ext k
      have hkmem : seq k ∈ Set.range seq := Set.mem_range_self k
      simp only [u, TorusDistribution.fourierCoeff_ofFourierCoeffs, c, hkmem, ↓reduceIte,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (one_add_l2NormSq_pos _) _)]
      have hpos_w := one_add_l2NormSq_pos (seq k)
      rw [← Real.rpow_natCast ((1 + l2NormSq (seq k)) ^ (-s / 2)) 2, ← Real.rpow_mul hpos_w.le]
      have hexp : (-s / 2) * ((2 : ℕ) : ℝ) = -s := by push_cast; ring
      rw [hexp, ← Real.rpow_add hpos_w, add_neg_cancel, Real.rpow_zero]
    rw [h1] at hcomp
    have htend := hcomp.tendsto_atTop_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- For every $n \ge 1$, the wave operator with speed $\eta = e$ satisfies
$2 \le \mathrm{ind}_{GS} \le 4$. -/
theorem wave_exp_one_indGS_bounds {n : ℕ} (hn : 1 ≤ n) :
    let hord := (hasIntrinsicOrder_waveSymbol hn (Real.exp_pos 1).ne').exists_order
    (2 : ℝ≥0∞) ≤ indGS (waveSymbol n (Real.exp 1)) hord 2 ∧
      indGS (waveSymbol n (Real.exp 1)) hord 2 ≤ 4 := by
  have hb := wave_indGS_bounds hn (Real.exp_pos 1)
  have hsq : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
  rw [irrationalityExponent_exp_one, hsq, irrationalityExponent_exp_two] at hb
  exact ⟨hb.1, hb.2.trans_eq (by norm_num)⟩

/-- For every $n \ge 1$ and every algebraic irrational $\eta > 0$ whose square $\eta^2$ is also
irrational, $2 \le \mathrm{ind}_{GH} \le 4$. -/
theorem wave_isAlgebraic_indGH_bounds {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (halg : IsAlgebraic ℚ η) (hirr : Irrational η) (hsq : Irrational (η ^ 2)) :
    let hord := (hasIntrinsicOrder_waveSymbol hn hη.ne').exists_order
    (2 : ℝ≥0∞) ≤ indGH (waveSymbol n η) hord 2 ∧
      indGH (waveSymbol n η) hord 2 ≤ 4 := by
  have hb := wave_indGH_bounds_of_sq_irrational hn hη hirr hsq
  rw [IsAlgebraic.irrationalityExponent_eq_two halg hirr,
    IsAlgebraic.irrationalityExponent_eq_two (halg.pow 2) hsq] at hb
  exact ⟨hb.1, hb.2.trans_eq (by norm_num)⟩

end Papers.arxiv_2503_17466

end
