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

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.NumberTheory.DiophantineApproximation.Exponent

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Diophantine Approximation Helpers

This module provides Diophantine approximation results used in the analysis of vector fields and
wave operators on tori, built on `TauCeti.irrationalityExponent` and Mathlib's `Liouville` and
polynomial theory under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17466.paperIrrationalityMeasure`,
  `Papers.arxiv_2503_17466.paperIrrationalityMeasure_eq_irrationalityExponent`: equivalence
  between the infimum-of-finiteness definition of irrationality measure and
  `TauCeti.irrationalityExponent`.
* `Papers.arxiv_2503_17466.exists_const_abs_sub_div_ge_of_irrationalityExponent_le`,
  `Papers.arxiv_2503_17466.infinite_approx_of_lt_irrationalityExponent`,
  `Papers.arxiv_2503_17466.infinite_int_approx_of_lt_irrationalityExponent`,
  `Papers.arxiv_2503_17466.irrationalityExponent_le_of_forall_eps`: quantitative approximation
  characterizations of `TauCeti.irrationalityExponent`.
* `Papers.arxiv_2503_17466.two_le_natDegree_minpoly_of_irrational`,
  `Papers.arxiv_2503_17466.liouville_approx_of_isAlgebraic`: Liouville's approximation lower
  bound for real algebraic irrationals of degree $d \ge 2$.
* `Papers.arxiv_2503_17466.isAlgebraic_rpow_prime_inv`,
  `Papers.arxiv_2503_17466.natDegree_minpoly_rpow_prime_inv`,
  `Papers.arxiv_2503_17466.irrational_rpow_prime_inv`: algebraicity, irrationality, and minimal
  polynomial degree of $\lambda^{1/d}$ for prime $\lambda$ and $d \ge 2$.
* `Papers.arxiv_2503_17466.irrational_exp_nat`,
  `Papers.arxiv_2503_17466.irrationalityExponent_exp_nat`,
  `Papers.arxiv_2503_17466.irrationalityExponent_exp_one`,
  `Papers.arxiv_2503_17466.irrationalityExponent_exp_two`: Hermite–Padé proof that $e^k$ is
  irrational with irrationality exponent $2$ for every positive integer $k$.
-/

namespace Papers.arxiv_2503_17466

open scoped ENNReal Polynomial

public section

/-! ### 1. Irrationality measure characterization -/

/-- The irrationality measure of a real number, defined as the infimum of all positive real
exponents `μ` for which `0 < |α - r| < (r.den ^ μ)⁻¹` has only finitely many rational solutions. -/
noncomputable def paperIrrationalityMeasure (α : ℝ) : ℝ≥0∞ :=
  sInf { t : ℝ≥0∞ | ∃ μ : ℝ, 0 < μ ∧ t = ENNReal.ofReal μ ∧
    {r : ℚ | 0 < |α - (r : ℝ)| ∧ |α - (r : ℝ)| < ((r.den : ℝ) ^ μ)⁻¹}.Finite }

/-- Definitional unfolding of `paperIrrationalityMeasure`. -/
theorem paperIrrationalityMeasure_def (α : ℝ) :
    paperIrrationalityMeasure α =
      sInf { t : ℝ≥0∞ | ∃ μ : ℝ, 0 < μ ∧ t = ENNReal.ofReal μ ∧
        {r : ℚ | 0 < |α - (r : ℝ)| ∧ |α - (r : ℝ)| < ((r.den : ℝ) ^ μ)⁻¹}.Finite } := by
  rfl

private theorem finite_pos_abs_sub_lt_inv_rpow_iff (α μ : ℝ) :
    {r : ℚ | 0 < |α - (r : ℝ)| ∧ |α - (r : ℝ)| < ((r.den : ℝ) ^ μ)⁻¹}.Finite ↔
      {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-μ)}.Finite := by
  have hpow : ∀ r : ℚ, ((r.den : ℝ) ^ μ)⁻¹ = (r.den : ℝ) ^ (-μ) := fun r ↦
    (Real.rpow_neg (Nat.cast_nonneg r.den) μ).symm
  simp_rw [hpow]
  set A : Set ℚ := {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-μ)}
  set B : Set ℚ := {r : ℚ | 0 < |α - (r : ℝ)| ∧ |α - (r : ℝ)| < (r.den : ℝ) ^ (-μ)}
  have hBA : B ⊆ A := fun _ hr ↦ hr.2
  have hdiff : (A \ B).Finite := by
    refine (Set.Subsingleton.finite (s := {r : ℚ | (r : ℝ) = α}) ?_).subset ?_
    · intro r₁ hr₁ r₂ hr₂
      exact Rat.cast_injective (hr₁.trans hr₂.symm)
    · intro r ⟨hrA, hrB⟩
      have hle : |α - (r : ℝ)| ≤ 0 := by
        by_contra hlt
        exact hrB ⟨lt_of_not_ge hlt, hrA⟩
      have heq : α - (r : ℝ) = 0 := abs_nonpos_iff.mp hle
      change (r : ℝ) = α
      linarith
  exact ⟨fun hB ↦ by simpa [Set.union_sdiff_cancel hBA] using hB.union hdiff,
    fun hA ↦ hA.subset hBA⟩

private theorem exists_between_of_ofReal_lt {τ : ℝ} {a : ℝ≥0∞}
    (h : ENNReal.ofReal τ < a) : ∃ τ' : ℝ, τ < τ' ∧ ENNReal.ofReal τ' < a := by
  by_cases ha : a = ⊤
  · refine ⟨max τ 0 + 1, by linarith [le_max_left τ 0], ?_⟩
    rw [ha]
    exact ENNReal.ofReal_lt_top
  · have ha0 : 0 < a := lt_of_le_of_lt bot_le h
    have hpos : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' ha
    have hlt : τ < a.toReal := by
      by_cases hτ : τ ≤ 0
      · exact lt_of_le_of_lt hτ hpos
      · push Not at hτ
        have h' : ENNReal.ofReal τ < ENNReal.ofReal a.toReal := by
          rwa [ENNReal.ofReal_toReal ha]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp h'
    refine ⟨(τ + a.toReal) / 2, by linarith, ?_⟩
    have hmid : ENNReal.ofReal ((τ + a.toReal) / 2) < ENNReal.ofReal a.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
    rwa [ENNReal.ofReal_toReal ha] at hmid

/-- The paper's irrationality measure coincides with `TauCeti.irrationalityExponent` for every
real number. -/
theorem paperIrrationalityMeasure_eq_irrationalityExponent (α : ℝ) :
    paperIrrationalityMeasure α = TauCeti.irrationalityExponent α := by
  rw [paperIrrationalityMeasure_def]
  apply le_antisymm
  · by_cases htop : TauCeti.irrationalityExponent α = ⊤
    · rw [htop]
      exact le_top
    · set x : ℝ := (TauCeti.irrationalityExponent α).toReal
      have hx_eq : ENNReal.ofReal x = TauCeti.irrationalityExponent α :=
        ENNReal.ofReal_toReal htop
      have hx_pos : 0 < x :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one
          (TauCeti.one_le_irrationalityExponent α))) htop
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hμ_pos : 0 < x + (ε : ℝ) := by linarith
      have hfin : {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-(x + (ε : ℝ)))}.Finite := by
        by_contra hinf
        have hle : ENNReal.ofReal (x + (ε : ℝ)) ≤ TauCeti.irrationalityExponent α :=
          TauCeti.le_irrationalityExponent_of_liouvilleWith
            (Set.Infinite.liouvilleWith_of_abs_sub_lt_rpow_neg hinf)
        rw [← hx_eq, ENNReal.ofReal_le_ofReal_iff hx_pos.le] at hle
        linarith
      have hmem : ENNReal.ofReal (x + (ε : ℝ)) ∈
          { t : ℝ≥0∞ | ∃ μ : ℝ, 0 < μ ∧ t = ENNReal.ofReal μ ∧
            {r : ℚ | 0 < |α - (r : ℝ)| ∧ |α - (r : ℝ)| < ((r.den : ℝ) ^ μ)⁻¹}.Finite } :=
        ⟨x + (ε : ℝ), hμ_pos, rfl, (finite_pos_abs_sub_lt_inv_rpow_iff α (x + (ε : ℝ))).mpr hfin⟩
      calc sInf _ ≤ ENNReal.ofReal (x + (ε : ℝ)) := sInf_le hmem
        _ = ENNReal.ofReal x + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add hx_pos.le hεr.le
        _ = TauCeti.irrationalityExponent α + (ε : ℝ≥0∞) := by
            rw [hx_eq, ENNReal.ofReal_coe_nnreal]
  · refine le_sInf fun t ⟨μ, hμ, ht, hfin⟩ ↦ ?_
    rw [ht]
    by_contra hlt
    push Not at hlt
    obtain ⟨μ', hμμ', hμ'lt⟩ := exists_between_of_ofReal_lt hlt
    have hL : LiouvilleWith μ' α := TauCeti.liouvilleWith_of_lt_irrationalityExponent hμ'lt
    have hinf : {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-μ)}.Infinite :=
      hL.infinite_setOf_abs_sub_lt_rpow_neg hμμ'
    exact hinf ((finite_pos_abs_sub_lt_inv_rpow_iff α μ).mp hfin)

/-- If `α` is irrational with irrationality exponent at most `μ`, then for every `ε > 0` there
is a constant `A > 0` such that `|α - p / q| ≥ A / |q| ^ (μ + ε)` for all nonzero integers `q`. -/
theorem exists_const_abs_sub_div_ge_of_irrationalityExponent_le {α μ ε : ℝ}
    (hα : Irrational α)
    (hμ : TauCeti.irrationalityExponent α ≤ ENNReal.ofReal μ)
    (hε : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ (p q : ℤ), q ≠ 0 →
      A / |(q : ℝ)| ^ (μ + ε) ≤ |α - (p : ℝ) / (q : ℝ)| := by
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal μ :=
    (TauCeti.one_le_irrationalityExponent α).trans hμ
  have hμ_ge : 1 ≤ μ := by
    by_contra hlt
    push Not at hlt
    by_cases h0 : μ ≤ 0
    · rw [ENNReal.ofReal_of_nonpos h0] at h1le
      exact absurd h1le (by norm_num)
    · push Not at h0
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff h0.le] at h1le
      linarith
  have hμε_pos : 0 < μ + ε := by linarith
  set S : Set ℚ := {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-(μ + ε))}
  have hSfin : S.Finite := by
    by_contra hSinf
    have hle : ENNReal.ofReal (μ + ε) ≤ TauCeti.irrationalityExponent α :=
      TauCeti.le_irrationalityExponent_of_liouvilleWith
        (Set.Infinite.liouvilleWith_of_abs_sub_lt_rpow_neg hSinf)
    have hle' : ENNReal.ofReal (μ + ε) ≤ ENNReal.ofReal μ := hle.trans hμ
    rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at hle'
    linarith
  have hrat_bound : ∃ A > (0 : ℝ), ∀ r : ℚ,
      A / (r.den : ℝ) ^ (μ + ε) ≤ |α - (r : ℝ)| := by
    classical
    by_cases hSne : hSfin.toFinset.Nonempty
    · set m : ℝ :=
        hSfin.toFinset.inf' hSne fun r ↦ |α - (r : ℝ)| * (r.den : ℝ) ^ (μ + ε)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro r _
        have hne : α - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (hα.ne_rat r)
        have hden : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
        exact mul_pos (abs_pos.mpr hne) (Real.rpow_pos_of_pos hden _)
      refine ⟨min 1 m, lt_min zero_lt_one hm_pos, fun r ↦ ?_⟩
      have hden_pos : (0 : ℝ) < (r.den : ℝ) ^ (μ + ε) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr r.pos) _
      by_cases hr : r ∈ S
      · have hr' : r ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr hr
        have hle : m ≤ |α - (r : ℝ)| * (r.den : ℝ) ^ (μ + ε) :=
          Finset.inf'_le (f := fun r : ℚ ↦ |α - (r : ℝ)| * (r.den : ℝ) ^ (μ + ε)) hr'
        exact (div_le_iff₀ hden_pos).mpr ((min_le_right 1 m).trans hle)
      · have hge : (r.den : ℝ) ^ (-(μ + ε)) ≤ |α - (r : ℝ)| := not_lt.mp hr
        calc min 1 m / (r.den : ℝ) ^ (μ + ε)
            ≤ 1 / (r.den : ℝ) ^ (μ + ε) := by
              gcongr
              exact min_le_left 1 m
          _ = (r.den : ℝ) ^ (-(μ + ε)) := by
              rw [one_div, Real.rpow_neg (Nat.cast_nonneg r.den)]
          _ ≤ |α - (r : ℝ)| := hge
    · refine ⟨1, zero_lt_one, fun r ↦ ?_⟩
      have hr : r ∉ S := fun hrS ↦ hSne ⟨r, hSfin.mem_toFinset.mpr hrS⟩
      have hge : (r.den : ℝ) ^ (-(μ + ε)) ≤ |α - (r : ℝ)| := not_lt.mp hr
      calc (1 : ℝ) / (r.den : ℝ) ^ (μ + ε)
          = (r.den : ℝ) ^ (-(μ + ε)) := by
            rw [one_div, Real.rpow_neg (Nat.cast_nonneg r.den)]
        _ ≤ |α - (r : ℝ)| := hge
  obtain ⟨A, hA_pos, hA⟩ := hrat_bound
  refine ⟨A, hA_pos, fun p q hq ↦ ?_⟩
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    simp [r]
  have hdvd : r.den ∣ q.natAbs := by
    have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hmul : (q : ℚ) * r = (p : ℚ) := mul_div_cancel₀ _ hq'
    have hmul_int : (q : ℤ) * r.num = (p : ℤ) * (r.den : ℤ) := by
      have := congrArg (fun x : ℚ ↦ x * (r.den : ℚ)) hmul
      have h1 : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
      rw [mul_assoc, h1] at this
      exact_mod_cast this
    have hmul_nat : q.natAbs * r.num.natAbs = p.natAbs * r.den := by
      have := congrArg Int.natAbs hmul_int
      simpa [Int.natAbs_mul] using this
    have hdvd_nat : r.den ∣ q.natAbs * r.num.natAbs := ⟨p.natAbs, by linarith⟩
    exact (Nat.coprime_comm.mp r.reduced).dvd_of_dvd_mul_right hdvd_nat
  have hden_le : (r.den : ℝ) ≤ |(q : ℝ)| := by
    have hqabs : 0 < q.natAbs := Int.natAbs_pos.mpr hq
    have hle_nat : r.den ≤ q.natAbs := Nat.le_of_dvd hqabs hdvd
    have hle_real : (r.den : ℝ) ≤ (q.natAbs : ℝ) := Nat.cast_le.mpr hle_nat
    have hq_eq : (q.natAbs : ℝ) = |(q : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rwa [hq_eq] at hle_real
  have hpow_le : (r.den : ℝ) ^ (μ + ε) ≤ |(q : ℝ)| ^ (μ + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg r.den) hden_le hμε_pos.le
  have hden_pow_pos : 0 < (r.den : ℝ) ^ (μ + ε) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr r.pos) _
  calc A / |(q : ℝ)| ^ (μ + ε)
      ≤ A / (r.den : ℝ) ^ (μ + ε) := by gcongr
    _ ≤ |α - (r : ℝ)| := hA r
    _ = |α - (p : ℝ) / (q : ℝ)| := by rw [hr_cast]

/-- If `ENNReal.ofReal τ < TauCeti.irrationalityExponent α`, then infinitely many rationals `r`
satisfy `|α - r| < (r.den ^ τ)⁻¹`. -/
theorem infinite_approx_of_lt_irrationalityExponent {α τ : ℝ}
    (hτ : ENNReal.ofReal τ < TauCeti.irrationalityExponent α) :
    {r : ℚ | |α - (r : ℝ)| < ((r.den : ℝ) ^ τ)⁻¹}.Infinite := by
  obtain ⟨τ', hττ', hτ'lt⟩ := exists_between_of_ofReal_lt hτ
  have hL : LiouvilleWith τ' α := TauCeti.liouvilleWith_of_lt_irrationalityExponent hτ'lt
  have hinf : {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-τ)}.Infinite :=
    hL.infinite_setOf_abs_sub_lt_rpow_neg hττ'
  convert hinf using 1
  ext r
  simp [Real.rpow_neg (Nat.cast_nonneg r.den)]

/-- Integer-pair form of `infinite_approx_of_lt_irrationalityExponent`: if
`ENNReal.ofReal τ < TauCeti.irrationalityExponent α`, then infinitely many pairs `(p, q)` of
integers with `0 < q` satisfy `|α - p / q| < q ^ (-τ)`. -/
theorem infinite_int_approx_of_lt_irrationalityExponent {α τ : ℝ}
    (hτ : ENNReal.ofReal τ < TauCeti.irrationalityExponent α) :
    {pq : ℤ × ℤ | 0 < pq.2 ∧ |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-τ)}.Infinite := by
  have hinf := infinite_approx_of_lt_irrationalityExponent hτ
  let f : ℚ → ℤ × ℤ := fun r ↦ (r.num, (r.den : ℤ))
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    have hnum : r₁.num = r₂.num := congrArg Prod.fst h
    have hden : r₁.den = r₂.den := Int.ofNat.inj (congrArg Prod.snd h)
    exact Rat.ext hnum hden
  refine (hinf.image hf_inj.injOn).mono ?_
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨Int.natCast_pos.mpr r.pos, ?_⟩
  have hcast : ((r.num : ℤ) : ℝ) / (((r.den : ℤ) : ℝ)) = (r : ℝ) := by
    rw [Int.cast_natCast, Rat.cast_def]
  rw [hcast, Int.cast_natCast, Real.rpow_neg (Nat.cast_nonneg r.den)]
  exact hr

/-- Upper bound criterion for `TauCeti.irrationalityExponent`: if for every `ε > 0` there is a
constant `A > 0` with `A / q ^ (μ + ε) ≤ |α - p / q|` for all `p : ℤ` and `q > 0`, then
`TauCeti.irrationalityExponent α ≤ ENNReal.ofReal μ`. -/
theorem irrationalityExponent_le_of_forall_eps {α μ : ℝ}
    (h : ∀ ε > (0 : ℝ), ∃ A > (0 : ℝ), ∀ (p : ℤ) (q : ℕ), 0 < q →
      A / (q : ℝ) ^ (μ + ε) ≤ |α - (p : ℝ) / (q : ℝ)|) :
    TauCeti.irrationalityExponent α ≤ ENNReal.ofReal μ := by
  rw [TauCeti.irrationalityExponent_le_iff]
  intro p hLp
  by_contra hlt
  push Not at hlt
  have hp_pos : 0 < p := by
    by_contra hp0
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp hp0)] at hlt
    exact not_lt_zero hlt
  have hμp : μ < p := by
    by_cases hμ0 : μ ≤ 0
    · exact lt_of_le_of_lt hμ0 hp_pos
    · push Not at hμ0
      rwa [ENNReal.ofReal_lt_ofReal_iff hp_pos] at hlt
  let ε : ℝ := (p - μ) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨A, hA_pos, hA⟩ := h ε hε_pos
  obtain ⟨C, hC_pos, hfreq⟩ := hLp.exists_pos
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (C / A) < (n : ℝ) ^ ε ∧ 0 < n := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hε_pos).comp tendsto_natCast_atTop_atTop
    exact (htend.eventually_gt_atTop (C / A)).and (Filter.eventually_gt_atTop 0)
  obtain ⟨n, ⟨hn1, m, _, hmn⟩, hCA, hn0⟩ := (hfreq.and_eventually hev).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hge := hA m n hn0
  have hlt_pow : C / (n : ℝ) ^ p < A / (n : ℝ) ^ (μ + ε) := by
    have hmul : C < (n : ℝ) ^ ε * A := (div_lt_iff₀ hA_pos).mp hCA
    have hsplit : (n : ℝ) ^ p = (n : ℝ) ^ (μ + ε) * (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      dsimp [ε]
      ring
    have hp1 : 0 < (n : ℝ) ^ (μ + ε) := Real.rpow_pos_of_pos hn_pos _
    have hp2 : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn_pos _
    rw [hsplit, div_lt_div_iff₀ (mul_pos hp1 hp2) hp1]
    nlinarith
  linarith

/-! ### 2. Liouville's approximation theorem and prime roots -/

/-- Every real algebraic irrational has minimal polynomial of degree at least `2`. -/
theorem two_le_natDegree_minpoly_of_irrational {α : ℝ}
    (hα : IsAlgebraic ℚ α) (hirr : Irrational α) :
    2 ≤ (minpoly ℚ α).natDegree := by
  have hint : IsIntegral ℚ α := hα.isIntegral
  have hpos : 0 < (minpoly ℚ α).natDegree := minpoly.natDegree_pos hint
  by_contra hlt
  have hdeg1 : (minpoly ℚ α).natDegree = 1 := by omega
  have hmonic : (minpoly ℚ α).Monic := minpoly.monic hint
  have hpoly : minpoly ℚ α = Polynomial.X + Polynomial.C ((minpoly ℚ α).coeff 0) := by
    have h := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
    have h1 : (minpoly ℚ α).coeff 1 = 1 := by
      rw [← hdeg1]
      exact hmonic.coeff_natDegree
    rw [h1, Polynomial.C_1, one_mul] at h
    exact h
  have hzero : Polynomial.aeval α (minpoly ℚ α) = 0 := minpoly.aeval ℚ α
  rw [hpoly, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hzero
  simp only [eq_ratCast] at hzero
  have hrat : ((-((minpoly ℚ α).coeff 0) : ℚ) : ℝ) = α := by
    push_cast
    linarith
  exact hirr ⟨-((minpoly ℚ α).coeff 0), hrat⟩

/-- Liouville's approximation theorem for algebraic irrationals: if `α` is real, algebraic over `ℚ`,
and irrational with minimal polynomial degree `d`, then `2 ≤ d` and there exists `K > 0` such that
`K / |q| ^ d ≤ |α - p / q|` for all integers `p, q` with `q ≠ 0`. -/
theorem liouville_approx_of_isAlgebraic {α : ℝ}
    (hα : IsAlgebraic ℚ α) (hirr : Irrational α) :
    2 ≤ (minpoly ℚ α).natDegree ∧
      ∃ K > (0 : ℝ), ∀ (p q : ℤ), q ≠ 0 →
        K / |(q : ℝ)| ^ (minpoly ℚ α).natDegree ≤ |α - (p : ℝ) / (q : ℝ)| := by
  refine ⟨two_le_natDegree_minpoly_of_irrational hα hirr, ?_⟩
  set P : ℚ[X] := minpoly ℚ α
  have hPne : P ≠ 0 := minpoly.ne_zero hα.isIntegral
  set D : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ ↦ (P.coeff i).pos
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  let f : ℤ[X] := ∑ i ∈ P.support,
    Polynomial.monomial i ((P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ))
  have hf_map : f.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P := by
    rw [Polynomial.map_sum]
    have hPsum : P = ∑ i ∈ P.support, Polynomial.monomial i (P.coeff i) := P.as_sum_support
    conv_rhs => rw [hPsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
    congr 1
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    have hdvd : (P.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
    have hden_ne : ((P.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff i).pos.ne'
    have hDmul : ((D / (P.coeff i).den : ℕ) : ℚ) * ((P.coeff i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc ((P.coeff i).num : ℚ) * ((D / (P.coeff i).den : ℕ) : ℚ)
        = ((P.coeff i).num : ℚ) * ((D : ℚ) / ((P.coeff i).den : ℚ)) := by
          congr 1
          exact (eq_div_iff hden_ne).mpr hDmul
      _ = (D : ℚ) * ((P.coeff i).num / ((P.coeff i).den : ℚ)) := by ring
      _ = (D : ℚ) * P.coeff i := by rw [Rat.num_div_den]
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h0 : Polynomial.C (D : ℚ) * P = 0 := by
      rw [← hf_map, hf0, Polynomial.map_zero]
    rcases mul_eq_zero.mp h0 with hC | hP0
    · exact hDne (Polynomial.C_eq_zero.mp hC)
    · exact hPne hP0
  have hf_deg : f.natDegree = P.natDegree := by
    have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hf_map, Polynomial.natDegree_C_mul hDne]
  have hf_root : Polynomial.eval α (f.map (algebraMap ℤ ℝ)) = 0 := by
    have hcomp : algebraMap ℤ ℝ = (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map, hf_map, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_C]
    have haeval : Polynomial.eval α (P.map (algebraMap ℚ ℝ)) = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map]
      exact minpoly.aeval ℚ α
    rw [haeval, mul_zero]
  obtain ⟨A, hA_pos, hA⟩ := Liouville.exists_pos_real_of_irrational_root hirr hf_ne hf_root
  rw [hf_deg] at hA
  refine ⟨A⁻¹, inv_pos.mpr hA_pos, fun p q hq ↦ ?_⟩
  have hpos_case : ∀ (a : ℤ) (b : ℕ), 0 < b →
      A⁻¹ / (b : ℝ) ^ P.natDegree ≤ |α - (a : ℝ) / (b : ℝ)| := by
    intro a b hb
    have hbound := hA a (b - 1)
    have hb_cast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hb
    rw [hb_cast] at hbound
    have hbpow : (0 : ℝ) < (b : ℝ) ^ P.natDegree := pow_pos (Nat.cast_pos.mpr hb) _
    rw [div_le_iff₀ hbpow]
    have hmul := (inv_mul_le_iff₀ hA_pos).mpr (by linarith : 1 ≤ A * (|α - (a : ℝ) / (b : ℝ)| *
      (b : ℝ) ^ P.natDegree))
    nlinarith
  rcases lt_or_gt_of_ne hq with hq_neg | hq_pos
  · have hqabs : 0 < (-q).toNat := by omega
    have hq_cast : ((-q).toNat : ℝ) = -(q : ℝ) := by
      have h1 : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    have hq_eq : ((-q).toNat : ℝ) = |(q : ℝ)| := by
      rw [hq_cast, abs_of_neg (Int.cast_lt_zero.mpr hq_neg)]
    have hstep := hpos_case (-p) (-q).toNat hqabs
    have hdiv_eq : ((-p : ℤ) : ℝ) / ((-q).toNat : ℝ) = (p : ℝ) / (q : ℝ) := by
      rw [hq_cast, Int.cast_neg, neg_div_neg_eq]
    rw [hdiv_eq, hq_eq] at hstep
    exact hstep
  · have hqabs : 0 < q.toNat := by omega
    have hq_cast : (q.toNat : ℝ) = (q : ℝ) := by
      have h1 : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    have hq_eq : (q.toNat : ℝ) = |(q : ℝ)| := by
      rw [hq_cast, abs_of_pos (Int.cast_pos.mpr hq_pos)]
    have hstep := hpos_case p q.toNat hqabs
    rw [hq_cast] at hstep
    rwa [abs_of_pos (Int.cast_pos.mpr hq_pos)]

private theorem minpoly_rpow_prime_inv_eq {d lam : ℕ} (hd : 2 ≤ d) (hlam : lam.Prime) :
    minpoly ℚ ((lam : ℝ) ^ ((d : ℝ)⁻¹)) =
      Polynomial.X ^ d - Polynomial.C (lam : ℚ) := by
  have hd_pos : 0 < d := by omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  set f : ℤ[X] := Polynomial.X ^ d - Polynomial.C (lam : ℤ)
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C (lam : ℤ) hd_pos.ne'
  have hf_deg : f.degree = d := by
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero,
      Polynomial.natDegree_X_pow_sub_C]
  have hp_int : Prime (lam : ℤ) := Nat.prime_iff_prime_int.mp hlam
  set P : Ideal ℤ := Ideal.span {(lam : ℤ)}
  have hP_prime : P.IsPrime := Ideal.span_singleton_prime hp_int.ne_zero |>.mpr hp_int
  have hf_irred : Irreducible f := by
    refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hf_monic.isPrimitive
    · rw [hf_monic.leadingCoeff]
      exact fun h1 ↦ hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    · intro n hn
      rw [hf_deg] at hn
      have hnd : n < d := Nat.cast_lt.mp hn
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnd.ne), zero_sub, Polynomial.coeff_C]
      split_ifs
      · exact P.neg_mem (Ideal.subset_span (Set.mem_singleton _))
      · exact P.neg_mem P.zero_mem
    · rw [hf_deg]
      exact_mod_cast hd_pos
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hd_pos.ne'.symm), zero_sub,
        Polynomial.coeff_C_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro hdvd
      have hdvd_pos : (lam : ℤ) ^ 2 ∣ (lam : ℤ) := dvd_neg.mp hdvd
      have hnat : lam ^ 2 ∣ lam := by exact_mod_cast hdvd_pos
      have hle : lam ^ 2 ≤ lam := Nat.le_of_dvd hlam.pos hnat
      have h2 : 2 ≤ lam := hlam.two_le
      nlinarith
  have hfQ_irred : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (hf_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hf_irred
  have hfQ_eq : f.map (algebraMap ℤ ℚ) = Polynomial.X ^ d - Polynomial.C (lam : ℚ) := by
    simp [f]
  rw [hfQ_eq] at hfQ_irred
  have hfQ_monic : (Polynomial.X ^ d - Polynomial.C (lam : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C (lam : ℚ) hd_pos.ne'
  have hroot : Polynomial.aeval ((lam : ℝ) ^ ((d : ℝ)⁻¹))
      (Polynomial.X ^ d - Polynomial.C (lam : ℚ)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [eq_ratCast, Rat.cast_natCast]
    have hpow : ((lam : ℝ) ^ ((d : ℝ)⁻¹)) ^ d = (lam : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg lam), inv_mul_cancel₀ hd_ne,
        Real.rpow_one]
    rw [hpow, sub_self]
  exact (minpoly.eq_of_irreducible_of_monic hfQ_irred hroot hfQ_monic).symm

/-- For every prime `lam` and integer `d ≥ 2`, `lam ^ (1 / d)` is algebraic over `ℚ`. -/
theorem isAlgebraic_rpow_prime_inv {d lam : ℕ} (hd : 2 ≤ d) (hlam : lam.Prime) :
    IsAlgebraic ℚ ((lam : ℝ) ^ ((d : ℝ)⁻¹)) := by
  by_contra hna
  have hni : ¬IsIntegral ℚ ((lam : ℝ) ^ ((d : ℝ)⁻¹)) := fun hi ↦ hna hi.isAlgebraic
  have h0 : minpoly ℚ ((lam : ℝ) ^ ((d : ℝ)⁻¹)) = 0 := minpoly.eq_zero hni
  rw [minpoly_rpow_prime_inv_eq hd hlam] at h0
  exact (Polynomial.monic_X_pow_sub_C (lam : ℚ) (by omega)).ne_zero h0

/-- For every prime `lam` and integer `d ≥ 2`, the minimal polynomial of `lam ^ (1 / d)` over `ℚ`
has degree `d`. -/
theorem natDegree_minpoly_rpow_prime_inv {d lam : ℕ} (hd : 2 ≤ d) (hlam : lam.Prime) :
    (minpoly ℚ ((lam : ℝ) ^ ((d : ℝ)⁻¹))).natDegree = d := by
  rw [minpoly_rpow_prime_inv_eq hd hlam, Polynomial.natDegree_X_pow_sub_C]

/-- For every prime `lam` and integer `d ≥ 2`, `lam ^ (1 / d)` is irrational. -/
theorem irrational_rpow_prime_inv {d lam : ℕ} (hd : 2 ≤ d) (hlam : lam.Prime) :
    Irrational ((lam : ℝ) ^ ((d : ℝ)⁻¹)) := by
  intro ⟨q, hq⟩
  have hdeg := natDegree_minpoly_rpow_prime_inv hd hlam
  rw [← hq] at hdeg
  have h1 : (minpoly ℚ (q : ℝ)).natDegree = 1 := by
    have hpoly : minpoly ℚ (q : ℝ) = Polynomial.X - Polynomial.C q := by
      refine (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C q) ?_
        (Polynomial.monic_X_sub_C q)).symm
      simp
    rw [hpoly, Polynomial.natDegree_X_sub_C]
  omega

/-! ### 3. Hermite–Padé proof that `μ(e ^ k) = 2` for every positive integer `k` -/

private def hpU (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 2 + x
  | m + 2 => (4 * (m : ℤ) + 6) * hpU x (m + 1) + x ^ 2 * hpU x m

private theorem hpU_det (x : ℤ) : ∀ m : ℕ,
    hpU x (m + 1) * hpU (-x) m - hpU x m * hpU (-x) (m + 1) =
      2 * (-1) ^ m * x ^ (2 * m + 1)
  | 0 => by
    simp only [hpU]
    ring
  | m + 1 => by
    have ih := hpU_det x m
    simp only [hpU]
    have hstep :
        ((4 * (m : ℤ) + 6) * hpU x (m + 1) + x ^ 2 * hpU x m) * hpU (-x) (m + 1) -
          hpU x (m + 1) *
            ((4 * (m : ℤ) + 6) * hpU (-x) (m + 1) + (-x) ^ 2 * hpU (-x) m) =
        -(x ^ 2) * (hpU x (m + 1) * hpU (-x) m - hpU x m * hpU (-x) (m + 1)) := by ring
    rw [hstep, ih]
    ring

private theorem hpU_det_ne_zero {k : ℕ} (hk : 0 < k) (m : ℕ) :
    hpU (k : ℤ) (m + 1) * hpU (-(k : ℤ)) m -
      hpU (k : ℤ) m * hpU (-(k : ℤ)) (m + 1) ≠ 0 := by
  rw [hpU_det]
  have hk0 : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  positivity

private noncomputable def hpJ (k : ℕ) (m : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ m * Real.exp ((k : ℝ) * t)

private noncomputable def hpR (k : ℕ) (m : ℕ) : ℝ :=
  (hpU (k : ℤ) m : ℝ) - (hpU (-(k : ℤ)) m : ℝ) * Real.exp (k : ℝ)

private theorem hasDerivAt_quad (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * t) t := by
  have h : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - t) + t * (0 - 1)) t :=
    (hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_linear_sub (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) t := by
  have h : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (0 - 2 * 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul (2 : ℝ))
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (c * Real.exp (c * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c * x) c t :=
    ((hasDerivAt_id' t).const_mul c).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by ring)

private theorem hpJ_zero (k : ℕ) :
    (k : ℝ) * hpJ k 0 = Real.exp (k : ℝ) - 1 := by
  dsimp [hpJ]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.exp ((k : ℝ) * t)) ((k : ℝ) * Real.exp ((k : ℝ) * t)) t :=
    fun t _ ↦ hasDerivAt_exp_mul (k : ℝ) t
  have hint : IntervalIntegrable (fun t : ℝ ↦ (k : ℝ) * Real.exp ((k : ℝ) * t))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hpull : (k : ℝ) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 0 * Real.exp ((k : ℝ) * t) =
      ∫ t in (0 : ℝ)..1, (k : ℝ) * Real.exp ((k : ℝ) * t) := by
    simp [intervalIntegral.integral_const_mul]
  rw [hpull, hftc]
  simp

private theorem hpJ_one (k : ℕ) :
    (k : ℝ) ^ 3 * hpJ k 1 = (2 + (k : ℝ)) - (2 - (k : ℝ)) * Real.exp (k : ℝ) := by
  dsimp [hpJ]
  have hderiv_u : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * t) t :=
    fun t _ ↦ hasDerivAt_quad t
  have hderiv_v : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (k : ℝ) ^ 2 * Real.exp ((k : ℝ) * t))
        ((k : ℝ) ^ 3 * Real.exp ((k : ℝ) * t)) t :=
    fun t _ ↦ ((hasDerivAt_exp_mul (k : ℝ) t).const_mul ((k : ℝ) ^ 2)).congr_deriv (by ring)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
  have hderiv_u2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) t :=
    fun t _ ↦ hasDerivAt_linear_sub t
  have hderiv_v2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.exp ((k : ℝ) * t))
        ((k : ℝ) ^ 2 * Real.exp ((k : ℝ) * t)) t :=
    fun t _ ↦ ((hasDerivAt_exp_mul (k : ℝ) t).const_mul (k : ℝ)).congr_deriv (by ring)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u2 hderiv_v2
    (continuous_const.intervalIntegrable 0 1)
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
  have hpull1 : (k : ℝ) ^ 3 * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 1 * Real.exp ((k : ℝ) * t) =
      ∫ t in (0 : ℝ)..1, (t * (1 - t)) * ((k : ℝ) ^ 3 * Real.exp ((k : ℝ) * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    ring
  have hlast : ∫ t in (0 : ℝ)..1, (-2 : ℝ) * ((k : ℝ) * Real.exp ((k : ℝ) * t)) =
      -2 * (Real.exp (k : ℝ) - 1) := by
    have h0 := hpJ_zero k
    dsimp [hpJ] at h0
    have h1 : ∫ t in (0 : ℝ)..1, (-2 : ℝ) * ((k : ℝ) * Real.exp ((k : ℝ) * t)) =
        -2 * ((k : ℝ) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 0 * Real.exp ((k : ℝ) * t)) := by
      simp only [pow_zero, one_mul, ← intervalIntegral.integral_const_mul]
    rw [h1, h0]
  rw [hpull1, hibp1]
  simp only [mul_one, mul_zero, sub_self, zero_mul, sub_zero, zero_sub]
  rw [hibp2, hlast]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

private theorem hpJ_recurrence (k m : ℕ) :
    (k : ℝ) ^ 2 * hpJ k (m + 2) =
      ((m + 1 : ℝ) * (m + 2 : ℝ)) * hpJ k m -
        ((4 * (m : ℝ) + 6) * (m + 2 : ℝ)) * hpJ k (m + 1) := by
  dsimp [hpJ]
  let u : ℝ → ℝ := fun t ↦ (t * (1 - t)) ^ (m + 2)
  let u' : ℝ → ℝ := fun t ↦ (m + 2 : ℝ) * (t * (1 - t)) ^ (m + 1) * (1 - 2 * t)
  let u'' : ℝ → ℝ := fun t ↦
    ((m + 1 : ℝ) * (m + 2 : ℝ)) * (t * (1 - t)) ^ m -
      ((4 * (m : ℝ) + 6) * (m + 2 : ℝ)) * (t * (1 - t)) ^ (m + 1)
  have hdu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
    intro t _
    have hp := (hasDerivAt_quad t).pow (m + 2)
    refine hp.congr_deriv ?_
    dsimp [u']
    push_cast
    ring
  have hdu' : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u' (u'' t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ (m + 2 : ℝ) * (t * (1 - t)) ^ (m + 1))
        ((m + 2 : ℝ) * ((m + 1 : ℝ) * (t * (1 - t)) ^ m * (1 - 2 * t))) t := by
      refine (((hasDerivAt_quad t).pow (m + 1)).const_mul (m + 2 : ℝ)).congr_deriv ?_
      push_cast
      ring
    refine (h1.mul (hasDerivAt_linear_sub t)).congr_deriv ?_
    dsimp [u'']
    ring
  have hdv1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.exp ((k : ℝ) * t))
        ((k : ℝ) ^ 2 * Real.exp ((k : ℝ) * t)) t :=
    fun t _ ↦ ((hasDerivAt_exp_mul (k : ℝ) t).const_mul (k : ℝ)).congr_deriv (by ring)
  have hdv2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.exp ((k : ℝ) * t))
        ((k : ℝ) * Real.exp ((k : ℝ) * t)) t :=
    fun t _ ↦ hasDerivAt_exp_mul (k : ℝ) t
  have hint_u' : IntervalIntegrable u' MeasureTheory.volume 0 1 := by
    have hcont : Continuous u' := by
      dsimp [u']
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have hint_u'' : IntervalIntegrable u'' MeasureTheory.volume 0 1 := by
    have hcont : Continuous u'' := by
      dsimp [u'']
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have hint_v1' : IntervalIntegrable (fun t : ℝ ↦ (k : ℝ) ^ 2 * Real.exp ((k : ℝ) * t))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hint_v2' : IntervalIntegrable (fun t : ℝ ↦ (k : ℝ) * Real.exp ((k : ℝ) * t))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdu hdv1 hint_u' hint_v1'
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdu' hdv2 hint_u'' hint_v2'
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  have hu'0 : u' 0 = 0 := by simp [u']
  have hu'1 : u' 1 = 0 := by simp [u']
  have hpull : (k : ℝ) ^ 2 * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ (m + 2) * Real.exp ((k : ℝ) * t) =
      ∫ t in (0 : ℝ)..1, u t * ((k : ℝ) ^ 2 * Real.exp ((k : ℝ) * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    dsimp [u]
    ring
  rw [hpull, hibp1, hu0, hu1]
  simp only [zero_mul, sub_self, zero_sub]
  rw [hibp2, hu'0, hu'1]
  simp only [zero_mul, sub_self, zero_sub, neg_neg]
  have hsplit : ∫ t in (0 : ℝ)..1, u'' t * Real.exp ((k : ℝ) * t) =
      ∫ t in (0 : ℝ)..1,
        (((m + 1 : ℝ) * (m + 2 : ℝ)) * ((t * (1 - t)) ^ m * Real.exp ((k : ℝ) * t)) -
          ((4 * (m : ℝ) + 6) * (m + 2 : ℝ)) *
            ((t * (1 - t)) ^ (m + 1) * Real.exp ((k : ℝ) * t))) := by
    congr 1
    ext t
    dsimp [u'']
    ring
  rw [hsplit, intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · exact (continuous_const.mul
      (((continuous_id.mul (continuous_const.sub continuous_id)).pow m).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  · exact (continuous_const.mul
      (((continuous_id.mul (continuous_const.sub continuous_id)).pow (m + 1)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1

private theorem hpR_eq_integral (k : ℕ) : ∀ m : ℕ,
    hpR k m = (-1 : ℝ) ^ (m + 1) * (k : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ) * hpJ k m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      simp only [hpR, hpU, Int.cast_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
        mul_zero, div_one, neg_mul]
      linarith [hpJ_zero k]
    | 1 =>
      simp only [hpR, hpU, Int.cast_add, Int.cast_ofNat, Int.cast_natCast, Int.cast_neg,
        Nat.factorial_one, Nat.cast_one, div_one]
      have h1 := hpJ_one k
      have hneg : (-1 : ℝ) ^ (1 + 1) = 1 := by norm_num
      have hpow : (k : ℝ) ^ (2 * 1 + 1) = (k : ℝ) ^ 3 := by norm_num
      rw [hneg, one_mul, hpow]
      have h2 : (2 : ℝ) + -(k : ℝ) = 2 - (k : ℝ) := by ring
      rw [h2]
      linarith
    | m + 2 =>
      have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      have hRrec : hpR k (m + 2) =
          (4 * (m : ℝ) + 6) * hpR k (m + 1) + (k : ℝ) ^ 2 * hpR k m := by
        simp only [hpR, hpU]
        push_cast
        ring
      rw [hRrec, ih0, ih1]
      have hJrec := hpJ_recurrence k m
      have hfac1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℝ)) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfac2 : ((m + 2).factorial : ℝ) =
          ((m + 2 : ℝ)) * ((m + 1 : ℝ)) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hf0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
      have hJsplit : (-1 : ℝ) ^ (m + 2 + 1) * (k : ℝ) ^ (2 * (m + 2) + 1) /
            ((m + 2).factorial : ℝ) * hpJ k (m + 2) =
          (-1 : ℝ) ^ (m + 1) * (k : ℝ) ^ (2 * m + 3) / ((m + 2).factorial : ℝ) *
            ((k : ℝ) ^ 2 * hpJ k (m + 2)) := by
        have hpow1 : (-1 : ℝ) ^ (m + 2 + 1) = (-1 : ℝ) ^ (m + 1) := by
          rw [show m + 2 + 1 = (m + 1) + 2 by omega, pow_add]
          norm_num
        have hpow2 : (k : ℝ) ^ (2 * (m + 2) + 1) = (k : ℝ) ^ (2 * m + 3) * (k : ℝ) ^ 2 := by
          rw [← pow_add]
          congr 1
        rw [hpow1, hpow2]
        ring
      rw [hJsplit, hJrec, hfac1, hfac2]
      have hpow_neg : (-1 : ℝ) ^ (m + 1 + 1) = -((-1 : ℝ) ^ (m + 1)) := by
        rw [pow_succ]
        ring
      have hpow_k : (k : ℝ) ^ (2 * (m + 1) + 1) = (k : ℝ) ^ (2 * m + 3) := rfl
      have hpow_k0 : (k : ℝ) ^ (2 * m + 3) = (k : ℝ) ^ 2 * (k : ℝ) ^ (2 * m + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_neg, hpow_k]
      field_simp [hf0, hm1, hm2]
      rw [hpow_k0]
      ring

private theorem hpJ_pos (k m : ℕ) : 0 < hpJ k m := by
  dsimp [hpJ]
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
  · exact (((continuous_id.mul (continuous_const.sub continuous_id)).pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · intro t ⟨ht0, ht1⟩
    exact mul_nonneg (pow_nonneg (mul_nonneg ht0.le (by linarith)) m) (Real.exp_pos _).le
  · refine ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    positivity

private theorem hpJ_le (k m : ℕ) : hpJ k m ≤ Real.exp (k : ℝ) / (4 : ℝ) ^ m := by
  dsimp [hpJ]
  have hmono : ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ m * Real.exp ((k : ℝ) * t) ≤
      ∫ _t in (0 : ℝ)..1, Real.exp (k : ℝ) / (4 : ℝ) ^ m := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_
      (continuous_const.intervalIntegrable 0 1) fun t ⟨ht0, ht1⟩ ↦ ?_
    · exact (((continuous_id.mul (continuous_const.sub continuous_id)).pow m).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    · have hq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have hqnn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
      have hpow : (t * (1 - t)) ^ m ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ hqnn hq m
      have hexp : Real.exp ((k : ℝ) * t) ≤ Real.exp (k : ℝ) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc (t * (1 - t)) ^ m * Real.exp ((k : ℝ) * t)
          ≤ (1 / 4 : ℝ) ^ m * Real.exp (k : ℝ) :=
            mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
        _ = Real.exp (k : ℝ) / (4 : ℝ) ^ m := by rw [one_div_pow]; ring
  simpa using hmono

private theorem abs_hpR_pos {k : ℕ} (hk : 0 < k) (m : ℕ) : 0 < |hpR k m| := by
  rw [hpR_eq_integral k m, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  have hJ := hpJ_pos k m
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [abs_of_pos (pow_pos hkpos _), abs_of_pos hfac, abs_of_pos hJ]
  positivity

private theorem abs_hpR_le {k : ℕ} (hk : 0 < k) (m : ℕ) :
    |hpR k m| ≤ (k : ℝ) * Real.exp (k : ℝ) * ((k : ℝ) ^ 2) ^ m / (m.factorial : ℝ) := by
  rw [hpR_eq_integral k m, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [abs_of_pos (pow_pos hkpos _), abs_of_pos hfac, abs_of_pos (hpJ_pos k m)]
  have hJle : hpJ k m ≤ Real.exp (k : ℝ) := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    exact (hpJ_le k m).trans (div_le_self (Real.exp_pos _).le h4)
  have hpow : (k : ℝ) ^ (2 * m + 1) = (k : ℝ) * ((k : ℝ) ^ 2) ^ m := by
    rw [pow_succ, pow_mul]
    ring
  rw [hpow]
  calc (k : ℝ) * ((k : ℝ) ^ 2) ^ m / (m.factorial : ℝ) * hpJ k m
      ≤ (k : ℝ) * ((k : ℝ) ^ 2) ^ m / (m.factorial : ℝ) * Real.exp (k : ℝ) := by gcongr
    _ = (k : ℝ) * Real.exp (k : ℝ) * ((k : ℝ) ^ 2) ^ m / (m.factorial : ℝ) := by ring

private theorem abs_hpU_neg_le (k : ℕ) : ∀ m : ℕ,
    |(hpU (-(k : ℤ)) m : ℝ)| ≤ (4 + (k : ℝ) ^ 2) ^ m * (m.factorial : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      simp [hpU]
    | 1 =>
      simp only [hpU, Int.cast_add, Int.cast_ofNat, Int.cast_neg, Int.cast_natCast, pow_one,
        Nat.factorial_one, Nat.cast_one, mul_one]
      have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases eq_or_ne k 0 with rfl | hne
        · norm_num
        · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          nlinarith
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    | m + 2 =>
      have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      set C : ℝ := 4 + (k : ℝ) ^ 2
      have hC1 : 1 ≤ C := by nlinarith [sq_nonneg (k : ℝ)]
      have hrec : (hpU (-(k : ℤ)) (m + 2) : ℝ) =
          (4 * (m : ℝ) + 6) * (hpU (-(k : ℤ)) (m + 1) : ℝ) +
            (k : ℝ) ^ 2 * (hpU (-(k : ℤ)) m : ℝ) := by
        simp only [hpU]
        push_cast
        ring
      have htri : |(hpU (-(k : ℤ)) (m + 2) : ℝ)| ≤
          (4 * (m : ℝ) + 6) * |(hpU (-(k : ℤ)) (m + 1) : ℝ)| +
            (k : ℝ) ^ 2 * |(hpU (-(k : ℤ)) m : ℝ)| := by
        rw [hrec]
        calc |(4 * (m : ℝ) + 6) * (hpU (-(k : ℤ)) (m + 1) : ℝ) +
              (k : ℝ) ^ 2 * (hpU (-(k : ℤ)) m : ℝ)|
            ≤ |(4 * (m : ℝ) + 6) * (hpU (-(k : ℤ)) (m + 1) : ℝ)| +
              |(k : ℝ) ^ 2 * (hpU (-(k : ℤ)) m : ℝ)| := abs_add_le _ _
          _ = (4 * (m : ℝ) + 6) * |(hpU (-(k : ℤ)) (m + 1) : ℝ)| +
              (k : ℝ) ^ 2 * |(hpU (-(k : ℤ)) m : ℝ)| := by
              rw [abs_mul, abs_mul,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) + 6),
                abs_of_nonneg (sq_nonneg (k : ℝ))]
      have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : m ≤ m + 1)
      have hCpow_le : C ^ m ≤ C ^ (m + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ C) m]
      have hfac2 : ((m + 2).factorial : ℝ) = (m + 2 : ℝ) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hcoef : (4 * (m : ℝ) + 6) + (k : ℝ) ^ 2 ≤ C * (m + 2 : ℝ) := by
        dsimp [C]
        nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) m]
      have hnn : 0 ≤ C ^ (m + 1) * ((m + 1).factorial : ℝ) := by positivity
      calc |(hpU (-(k : ℤ)) (m + 2) : ℝ)|
          ≤ (4 * (m : ℝ) + 6) * (C ^ (m + 1) * ((m + 1).factorial : ℝ)) +
              (k : ℝ) ^ 2 * (C ^ m * (m.factorial : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left ih1 (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) + 6)
            have h2 := mul_le_mul_of_nonneg_left ih0 (sq_nonneg (k : ℝ))
            linarith
        _ ≤ (4 * (m : ℝ) + 6) * (C ^ (m + 1) * ((m + 1).factorial : ℝ)) +
              (k : ℝ) ^ 2 * (C ^ (m + 1) * ((m + 1).factorial : ℝ)) := by
            gcongr
        _ = ((4 * (m : ℝ) + 6) + (k : ℝ) ^ 2) * (C ^ (m + 1) * ((m + 1).factorial : ℝ)) := by
            ring
        _ ≤ (C * (m + 2 : ℝ)) * (C ^ (m + 1) * ((m + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef hnn
        _ = C ^ (m + 2) * ((m + 2).factorial : ℝ) := by
            rw [hfac2, pow_succ]
            ring

/-- For every positive integer `k`, `Real.exp k` is irrational. -/
theorem irrational_exp_nat (k : ℕ) (hk : 0 < k) : Irrational (Real.exp k) := by
  intro ⟨r, hr⟩
  have hqpos : 0 < r.den := r.pos
  have htend : Filter.Tendsto
      (fun m : ℕ ↦ (k : ℝ) * Real.exp (k : ℝ) * (((k : ℝ) ^ 2) ^ m / (m.factorial : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop ((k : ℝ) ^ 2)).const_mul
      ((k : ℝ) * Real.exp (k : ℝ))
  have hev := htend.eventually (gt_mem_nhds (inv_pos.mpr (Nat.cast_pos.mpr hqpos)))
  obtain ⟨m, hm⟩ := hev.exists
  have hRpos := abs_hpR_pos hk m
  have hRle := abs_hpR_le hk m
  have hqR_int : (r.den : ℝ) * hpR k m =
      ((r.den : ℤ) * hpU (k : ℤ) m - r.num * hpU (-(k : ℤ)) m : ℤ) := by
    have hr_mul : (r.den : ℝ) * Real.exp (k : ℝ) = (r.num : ℝ) := by
      rw [← hr, Rat.cast_def]
      field_simp [Nat.cast_ne_zero.mpr hqpos.ne']
    calc (r.den : ℝ) * hpR k m
        = (r.den : ℝ) * (hpU (k : ℤ) m : ℝ) -
            (hpU (-(k : ℤ)) m : ℝ) * ((r.den : ℝ) * Real.exp (k : ℝ)) := by
          dsimp [hpR]
          ring
      _ = (r.den : ℝ) * (hpU (k : ℤ) m : ℝ) - (hpU (-(k : ℤ)) m : ℝ) * (r.num : ℝ) := by
          rw [hr_mul]
      _ = ((r.den : ℤ) * hpU (k : ℤ) m - r.num * hpU (-(k : ℤ)) m : ℤ) := by
          push_cast
          ring
  set z : ℤ := (r.den : ℤ) * hpU (k : ℤ) m - r.num * hpU (-(k : ℤ)) m
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h0 : (r.den : ℝ) * hpR k m = 0 := by
      rw [hqR_int, hz0, Int.cast_zero]
    have hR0 : hpR k m = 0 := (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hqpos.ne')
    rw [hR0, abs_zero] at hRpos
    exact lt_irrefl 0 hRpos
  have h1le : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast this
  have hq_ge : (1 : ℝ) ≤ (r.den : ℝ) * |hpR k m| := by
    calc (1 : ℝ) ≤ |(z : ℝ)| := h1le
      _ = |(r.den : ℝ) * hpR k m| := by rw [hqR_int]
      _ = (r.den : ℝ) * |hpR k m| := by rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr hqpos)]
  have hlt : (r.den : ℝ) * |hpR k m| < 1 := by
    have h1 : |hpR k m| < ((r.den : ℝ))⁻¹ := lt_of_le_of_lt (by simpa [mul_div_assoc] using hRle) hm
    calc (r.den : ℝ) * |hpR k m| < (r.den : ℝ) * ((r.den : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_left h1 (Nat.cast_pos.mpr hqpos)
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hqpos.ne')
  linarith

private theorem nat_mul_succ_le_four_pow (n : ℕ) :
    ((n + 2 : ℝ) * (n + 1 : ℝ)) ≤ 4 * (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast at ih ⊢
    rw [pow_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem not_liouvilleWith_exp_nat {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 2 < p) :
    ¬LiouvilleWith p (Real.exp k) := by
  intro hL
  let ε : ℝ := (p - 2) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hfreq := hL.frequently_lt_rpow_neg (by dsimp [ε]; linarith : 2 + ε < p)
  set M₀ : ℝ := (k : ℝ) * Real.exp (k : ℝ)
  set B : ℝ := (k : ℝ) ^ 2
  set C : ℝ := 4 + (k : ℝ) ^ 2
  have hM₀_pos : 0 < M₀ := mul_pos (Nat.cast_pos.mpr hk) (Real.exp_pos _)
  have hB_ge : 1 ≤ B := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [B]
    nlinarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  have hC_pos : 0 < C := by positivity
  let g : ℕ → ℝ := fun m ↦ M₀ * B ^ m / (m.factorial : ℝ)
  have hg_pos : ∀ m : ℕ, 0 < g m := fun m ↦ by
    dsimp [g]
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  have hg_tend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 := (FloorSemiring.tendsto_pow_div_factorial_atTop B).const_mul M₀
    simpa [g, mul_div_assoc] using h1
  set D : ℝ := C * B * B ^ ε
  set K' : ℝ := 4 * (4 * M₀ * C ^ 2 * (2 * M₀) ^ ε)
  have hD_pos : 0 < D := by positivity
  have hK'_pos : 0 < K' := by positivity
  set R_base : ℝ := (4 * D) ^ ε⁻¹
  have hK'_inv_pos : 0 < (K' ^ ε⁻¹)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hK'_pos _)
  have hfac_ev : ∀ᶠ n : ℕ in Filter.atTop,
      R_base ^ n / (n.factorial : ℝ) < (K' ^ ε⁻¹)⁻¹ :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop R_base).eventually (gt_mem_nhds hK'_inv_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hfac_ev
  set m₀ : ℕ := max (k ^ 2 + 1) (N₀ + 1)
  have hrange_ne : (Finset.range (m₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m₀)⟩
  set gmin : ℝ := (Finset.range (m₀ + 1)).inf' hrange_ne g
  have hfin_pos : 0 < gmin := by
    dsimp [gmin]
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hg_pos j
  have hev_q : ∀ᶠ q : ℕ in Filter.atTop,
      1 < q ∧ (1 : ℝ) / (2 * (q : ℝ)) < gmin := by
    have ht1 : Filter.Tendsto (fun q : ℕ ↦ (1 : ℝ) / (2 * (q : ℝ))) Filter.atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_def, ← one_div] using h
    exact (Filter.eventually_gt_atTop 1).and (ht1.eventually (gt_mem_nhds hfin_pos))
  obtain ⟨q, ⟨a, _, ha_lt⟩, hq1, hq_gmin⟩ := (hfreq.and_eventually hev_q).exists
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hex_m : ∃ m : ℕ, g m < 1 / (2 * (q : ℝ)) := by
    exact (hg_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (q : ℝ))))).exists
  classical
  set m : ℕ := Nat.find hex_m
  have hm_lt : g m < 1 / (2 * (q : ℝ)) := Nat.find_spec hex_m
  have hm_gt_m0 : m₀ < m := by
    by_contra hle
    push Not at hle
    have hmem : m ∈ Finset.range (m₀ + 1) := Finset.mem_range.mpr (by omega)
    have hle_g : gmin ≤ g m := Finset.inf'_le (f := g) hmem
    linarith
  have hm_pos : 1 ≤ m := by omega
  have hm_ge_k2 : k ^ 2 ≤ m := by omega
  have hm_pred : 1 / (2 * (q : ℝ)) ≤ g (m - 1) := by
    have hlt : m - 1 < m := by omega
    exact not_lt.mp (Nat.find_min hex_m hlt)
  have hm_succ_le : g (m + 1) ≤ g m := by
    dsimp [g]
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hBm : B ≤ (m + 1 : ℝ) := by
      have : (k ^ 2 : ℕ) ≤ m + 1 := by omega
      dsimp [B]
      exact_mod_cast this
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (mul_pos hm1_pos hfac_pos) hfac_pos]
    have hnn : 0 ≤ M₀ * B ^ m * (m.factorial : ℝ) := by positivity
    nlinarith
  have hchoose : ∃ j : ℕ, (j = m ∨ j = m + 1) ∧
      (q : ℤ) * hpU (k : ℤ) j - a * hpU (-(k : ℤ)) j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hall m (Or.inl rfl)
    have h1 := hall (m + 1) (Or.inr rfl)
    have hdet0 : (q : ℤ) * (hpU (k : ℤ) (m + 1) * hpU (-(k : ℤ)) m -
        hpU (k : ℤ) m * hpU (-(k : ℤ)) (m + 1)) = 0 := by
      have : (q : ℤ) * (hpU (k : ℤ) (m + 1) * hpU (-(k : ℤ)) m -
          hpU (k : ℤ) m * hpU (-(k : ℤ)) (m + 1)) =
        hpU (-(k : ℤ)) m * ((q : ℤ) * hpU (k : ℤ) (m + 1) - a * hpU (-(k : ℤ)) (m + 1)) -
          hpU (-(k : ℤ)) (m + 1) * ((q : ℤ) * hpU (k : ℤ) m - a * hpU (-(k : ℤ)) m) := by ring
      rw [this, h0, h1]
      ring
    rcases mul_eq_zero.mp hdet0 with hq0 | hd0
    · exact (Nat.cast_ne_zero.mpr (by omega : q ≠ 0)) hq0
    · exact hpU_det_ne_zero hk m hd0
  obtain ⟨j, hj_mem, hj_ne⟩ := hchoose
  have hRj_lt : |hpR k j| < 1 / (2 * (q : ℝ)) := by
    have hle : |hpR k j| ≤ g j := abs_hpR_le hk j
    rcases hj_mem with rfl | rfl
    · exact lt_of_le_of_lt hle hm_lt
    · exact lt_of_le_of_lt hle (lt_of_le_of_lt hm_succ_le hm_lt)
  have h1le_int : (1 : ℝ) ≤ |((q : ℤ) * hpU (k : ℤ) j - a * hpU (-(k : ℤ)) j : ℝ)| := by
    have : (1 : ℤ) ≤ |(q : ℤ) * hpU (k : ℤ) j - a * hpU (-(k : ℤ)) j| := Int.one_le_abs hj_ne
    exact_mod_cast this
  have hdecomp : ((q : ℤ) * hpU (k : ℤ) j - a * hpU (-(k : ℤ)) j : ℝ) =
      (q : ℝ) * hpR k j + (hpU (-(k : ℤ)) j : ℝ) * ((q : ℝ) * Real.exp (k : ℝ) - (a : ℝ)) := by
    dsimp [hpR]
    push_cast
    ring
  have htri : (1 : ℝ) ≤ (q : ℝ) * |hpR k j| +
      |(hpU (-(k : ℤ)) j : ℝ)| * |(q : ℝ) * Real.exp (k : ℝ) - (a : ℝ)| := by
    calc (1 : ℝ) ≤ |((q : ℤ) * hpU (k : ℤ) j - a * hpU (-(k : ℤ)) j : ℝ)| := h1le_int
      _ = |(q : ℝ) * hpR k j +
            (hpU (-(k : ℤ)) j : ℝ) * ((q : ℝ) * Real.exp (k : ℝ) - (a : ℝ))| := by
          rw [hdecomp]
      _ ≤ |(q : ℝ) * hpR k j| +
            |(hpU (-(k : ℤ)) j : ℝ) * ((q : ℝ) * Real.exp (k : ℝ) - (a : ℝ))| := abs_add_le _ _
      _ = (q : ℝ) * |hpR k j| +
            |(hpU (-(k : ℤ)) j : ℝ)| * |(q : ℝ) * Real.exp (k : ℝ) - (a : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hq_pos]
  have hqR_half : (q : ℝ) * |hpR k j| < 1 / 2 := by
    calc (q : ℝ) * |hpR k j| < (q : ℝ) * (1 / (2 * (q : ℝ))) :=
          mul_lt_mul_of_pos_left hRj_lt hq_pos
      _ = 1 / 2 := by field_simp [hq_pos.ne']
  have hq_diff : |(q : ℝ) * Real.exp (k : ℝ) - (a : ℝ)| =
      (q : ℝ) * |Real.exp (k : ℝ) - (a : ℝ) / (q : ℝ)| := by
    calc |(q : ℝ) * Real.exp (k : ℝ) - (a : ℝ)|
        = |(q : ℝ) * (Real.exp (k : ℝ) - (a : ℝ) / (q : ℝ))| := by
          congr 1
          field_simp [hq_pos.ne']
      _ = (q : ℝ) * |Real.exp (k : ℝ) - (a : ℝ) / (q : ℝ)| := by
          rw [abs_mul, abs_of_pos hq_pos]
  have hhalf_lt : (1 : ℝ) < 2 * (q : ℝ) * |(hpU (-(k : ℤ)) j : ℝ)| *
      |Real.exp (k : ℝ) - (a : ℝ) / (q : ℝ)| := by
    rw [hq_diff] at htri
    linarith
  have hUj_le : |(hpU (-(k : ℤ)) j : ℝ)| ≤ C ^ (m + 1) * ((m + 1).factorial : ℝ) := by
    have hbase := abs_hpU_neg_le k j
    have hj_le : j ≤ m + 1 := by omega
    have hC1 : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg (k : ℝ)]
    have hpow : C ^ j ≤ C ^ (m + 1) := pow_le_pow_right₀ hC1 hj_le
    have hfac : (j.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hj_le
    exact hbase.trans (mul_le_mul hpow hfac (by positivity) (by positivity))
  set n : ℕ := m - 1
  have hm_eq : m = n + 1 := by omega
  have hn_ge : N₀ ≤ n := by omega
  have hfac_n : (n.factorial : ℝ) ≤ 2 * (q : ℝ) * M₀ * B ^ n := by
    have hpred : 1 / (2 * (q : ℝ)) ≤ M₀ * B ^ n / (n.factorial : ℝ) := hm_pred
    have hfn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_le_div_iff₀ (by positivity) hfn_pos] at hpred
    linarith
  have hfac_m1 : ((m + 1).factorial : ℝ) =
      ((n + 2 : ℝ) * (n + 1 : ℝ)) * (n.factorial : ℝ) := by
    rw [hm_eq, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have h2qU : 2 * (q : ℝ) * |(hpU (-(k : ℤ)) j : ℝ)| ≤
      (4 * M₀ * C ^ 2) * (q : ℝ) ^ 2 * ((n + 2 : ℝ) * (n + 1 : ℝ)) * (C * B) ^ n := by
    have hCpow : C ^ (m + 1) = C ^ 2 * C ^ n := by
      rw [hm_eq, ← pow_add]
      congr 1
      omega
    calc 2 * (q : ℝ) * |(hpU (-(k : ℤ)) j : ℝ)|
        ≤ 2 * (q : ℝ) * (C ^ (m + 1) * ((m + 1).factorial : ℝ)) := by gcongr
      _ = 2 * (q : ℝ) * (C ^ 2 * C ^ n * (((n + 2 : ℝ) * (n + 1 : ℝ)) * (n.factorial : ℝ))) := by
          rw [hCpow, hfac_m1]
      _ ≤ 2 * (q : ℝ) * (C ^ 2 * C ^ n *
            (((n + 2 : ℝ) * (n + 1 : ℝ)) * (2 * (q : ℝ) * M₀ * B ^ n))) := by gcongr
      _ = (4 * M₀ * C ^ 2) * (q : ℝ) ^ 2 * ((n + 2 : ℝ) * (n + 1 : ℝ)) * (C * B) ^ n := by
          rw [mul_pow]
          ring
  have hK_bound : K' * (4 * D) ^ n ≤ (n.factorial : ℝ) ^ ε := by
    have hN := hN₀ n hn_ge
    have hfn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 : K' ^ ε⁻¹ * R_base ^ n ≤ (n.factorial : ℝ) := by
      have hmul := (div_lt_iff₀ hfn_pos).mp hN
      have hmul2 := (lt_inv_mul_iff₀ (Real.rpow_pos_of_pos hK'_pos _)).mp hmul
      linarith
    have h2 : (K' ^ ε⁻¹ * R_base ^ n) ^ ε ≤ (n.factorial : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) h1 hε_pos.le
    have hLHS : (K' ^ ε⁻¹ * R_base ^ n) ^ ε = K' * (4 * D) ^ n := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hK'_pos.le, inv_mul_cancel₀ hε_pos.ne', Real.rpow_one,
        ← Real.rpow_natCast R_base n, ← Real.rpow_mul (by positivity),
        show (n : ℝ) * ε = ε * (n : ℝ) by ring,
        Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * D),
        inv_mul_cancel₀ hε_pos.ne', Real.rpow_one, Real.rpow_natCast]
    rwa [hLHS] at h2
  have hq_eps : (4 * M₀ * C ^ 2) * ((n + 2 : ℝ) * (n + 1 : ℝ)) * (C * B) ^ n ≤ (q : ℝ) ^ ε := by
    have hq_lb : (n.factorial : ℝ) / (2 * M₀ * B ^ n) ≤ (q : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hq_lb_eps : ((n.factorial : ℝ) / (2 * M₀ * B ^ n)) ^ ε ≤ (q : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) hq_lb hε_pos.le
    have hdiv_eps : ((n.factorial : ℝ) / (2 * M₀ * B ^ n)) ^ ε =
        (n.factorial : ℝ) ^ ε / ((2 * M₀) ^ ε * (B ^ ε) ^ n) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast B n, ← Real.rpow_mul hB_pos.le,
        mul_comm (n : ℝ) ε, Real.rpow_mul hB_pos.le, Real.rpow_natCast]
    rw [hdiv_eps] at hq_lb_eps
    refine le_trans ?_ hq_lb_eps
    rw [le_div_iff₀ (by positivity)]
    have hmul_step :
        (4 * M₀ * C ^ 2) * ((n + 2 : ℝ) * (n + 1 : ℝ)) * (C * B) ^ n *
          ((2 * M₀) ^ ε * (B ^ ε) ^ n) =
        (4 * M₀ * C ^ 2 * (2 * M₀) ^ ε) * ((n + 2 : ℝ) * (n + 1 : ℝ)) * D ^ n := by
      dsimp [D]
      rw [mul_pow, mul_pow, mul_pow]
      ring
    rw [hmul_step]
    calc (4 * M₀ * C ^ 2 * (2 * M₀) ^ ε) * ((n + 2 : ℝ) * (n + 1 : ℝ)) * D ^ n
        ≤ (4 * M₀ * C ^ 2 * (2 * M₀) ^ ε) * (4 * (4 : ℝ) ^ n) * D ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (nat_mul_succ_le_four_pow n) (by positivity)
      _ = K' * (4 * D) ^ n := by
          rw [mul_pow (4 : ℝ) D n]
          dsimp [K']
          ring
      _ ≤ (n.factorial : ℝ) ^ ε := hK_bound
  have h2qU_q : 2 * (q : ℝ) * |(hpU (-(k : ℤ)) j : ℝ)| ≤ (q : ℝ) ^ (2 + ε) := by
    calc 2 * (q : ℝ) * |(hpU (-(k : ℤ)) j : ℝ)|
        ≤ (4 * M₀ * C ^ 2) * (q : ℝ) ^ 2 * ((n + 2 : ℝ) * (n + 1 : ℝ)) * (C * B) ^ n := h2qU
      _ = (q : ℝ) ^ 2 * ((4 * M₀ * C ^ 2) * ((n + 2 : ℝ) * (n + 1 : ℝ)) * (C * B) ^ n) := by ring
      _ ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ ε := by gcongr
      _ = (q : ℝ) ^ (2 + ε) := by
          rw [Real.rpow_add hq_pos, Real.rpow_two]
  have hge_rpow : (q : ℝ) ^ (-(2 + ε)) ≤ |Real.exp (k : ℝ) - (a : ℝ) / (q : ℝ)| := by
    have hqpow_pos : 0 < (q : ℝ) ^ (2 + ε) := Real.rpow_pos_of_pos hq_pos _
    have h1 : 1 < (q : ℝ) ^ (2 + ε) * |Real.exp (k : ℝ) - (a : ℝ) / (q : ℝ)| := by
      calc (1 : ℝ) < 2 * (q : ℝ) * |(hpU (-(k : ℤ)) j : ℝ)| *
            |Real.exp (k : ℝ) - (a : ℝ) / (q : ℝ)| := hhalf_lt
        _ ≤ (q : ℝ) ^ (2 + ε) * |Real.exp (k : ℝ) - (a : ℝ) / (q : ℝ)| := by
            exact mul_le_mul_of_nonneg_right h2qU_q (abs_nonneg _)
    rw [Real.rpow_neg hq_pos.le, ← one_div, div_le_iff₀ hqpow_pos]
    linarith
  linarith

/-- For every positive integer `k`, the irrationality exponent of `Real.exp k` equals `2`. -/
theorem irrationalityExponent_exp_nat (k : ℕ) (hk : 0 < k) :
    TauCeti.irrationalityExponent (Real.exp k) = 2 := by
  apply le_antisymm
  · rw [TauCeti.irrationalityExponent_le_two_iff]
    intro p hp
    exact not_liouvilleWith_exp_nat hk hp
  · exact (TauCeti.two_le_irrationalityExponent_iff (Real.exp k)).mpr (irrational_exp_nat k hk)

/-- The irrationality exponent of `Real.exp 1` equals `2`. -/
theorem irrationalityExponent_exp_one :
    TauCeti.irrationalityExponent (Real.exp 1) = 2 := by
  simpa using irrationalityExponent_exp_nat 1 one_pos

/-- The irrationality exponent of `Real.exp 2` equals `2`. -/
theorem irrationalityExponent_exp_two :
    TauCeti.irrationalityExponent (Real.exp 2) = 2 := by
  simpa using irrationalityExponent_exp_nat 2 (by norm_num)

end

end Papers.arxiv_2503_17466
