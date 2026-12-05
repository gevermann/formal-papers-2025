module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "Rounding of discrete variables", arXiv:2504.06601 (arXiv:2504.06601v1),
https://arxiv.org/abs/2504.06601. Original paper copyright (c) 2025 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Papers.arxiv_2504_06601.RoundingAndKernels

import Mathlib.MeasureTheory.Function.Floor

/-!
# Characteristic Functions and Moments of Rounded Discrete Variables

This module formalizes the characteristic-function identities and moment formulas for integer
roundings of discrete random variables taking values in `(1 / q)ℤ` (`arXiv:2504.06601v1`,
Sections 3–4).

## Main declarations

- **Lattice periodicity**: `Papers.«arxiv-2504.06601».charFun_map_add_two_pi_mul_int`,
  `Papers.«arxiv-2504.06601».ae_int_mul_iff_charFun_periodic`.
- **Auxiliary identities**: `Papers.«arxiv-2504.06601».measureReal_floor_eq_mul_prod`,
  `Papers.«arxiv-2504.06601».measureReal_roundHalfUp_eq_mul_prod`,
  `Papers.«arxiv-2504.06601».sum_charFun_shift_two_pi_eq`.
- **Characteristic functions of rounded variables**: `Papers.«arxiv-2504.06601».charFun_floor_eq`,
  `Papers.«arxiv-2504.06601».charFun_roundHalfUp_eq`, `Papers.«arxiv-2504.06601».charFun_ceil_eq`,
  `Papers.«arxiv-2504.06601».charFun_roundHalfDown_eq`,
  `Papers.«arxiv-2504.06601».sum_roundingKernel_mul_charFun_of_residue`,
  `Papers.«arxiv-2504.06601».sum_centeredRoundingKernel_mul_charFun_of_residue`.
- **Moment formulas**: `Papers.«arxiv-2504.06601».memLp_floor_of_memLp`,
  `Papers.«arxiv-2504.06601».memLp_ceil_of_memLp`,
  `Papers.«arxiv-2504.06601».memLp_roundHalfUp_of_memLp`,
  `Papers.«arxiv-2504.06601».memLp_roundHalfDown_of_memLp`,
  `Papers.«arxiv-2504.06601».integral_floor_pow_eq`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_pow_eq`,
  `Papers.«arxiv-2504.06601».integral_ceil_pow_eq`,
  `Papers.«arxiv-2504.06601».integral_roundHalfDown_pow_eq`,
  `Papers.«arxiv-2504.06601».integral_floor_pow_eq_of_residue`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_pow_eq_of_residue`.

## Source correspondence

- `main.tex` (`arXiv:2504.06601v1`), Section 3 (`\label{Schf}`):
  equivalence between `q * X ∈ ℤ` a.s. and `2πq`-periodicity of `charFun (P.map X)`,
  `\eqref{er3}`, `\eqref{er4}`, Theorem `\ref{T1}` (`\eqref{er1}`, `\eqref{er2}`),
  Remark `\ref{Rsym}`, and Remark `\ref{Rq}`.
- Section 4 (`\label{Smom}`): preservation of `L^r` integrability under rounding and Theorem
  `\ref{Tmom}` (`\eqref{tmom1}`, `\eqref{tmom2}`), together with the `\ref{Rsym}` and `\ref{Rq}`
  moment variants.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2504_06601

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Lattice periodicity -/

/-- If `X` takes values in `(1 / q)ℤ` almost surely, then `charFun (P.map X)` is
`2 * π * q`-periodic. -/
theorem charFun_map_add_two_pi_mul_int {q : ℕ} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (t : ℝ) (m : ℤ) :
    charFun (P.map X) (t + 2 * Real.pi * q * m) = charFun (P.map X) t := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hXm (by fun_prop), integral_map hXm (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [hX] with ω ⟨k, hk⟩
  have hkC : (q : ℂ) * (X ω : ℂ) = k := by exact_mod_cast hk
  have hexp : ((t + 2 * Real.pi * q * m : ℝ) : ℂ) * (X ω : ℂ) * Complex.I =
      (t : ℂ) * (X ω : ℂ) * Complex.I + ((k * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    calc
      ((t : ℂ) + 2 * Real.pi * (q : ℂ) * m) * (X ω : ℂ) * Complex.I
          = (t : ℂ) * (X ω : ℂ) * Complex.I +
              ((q : ℂ) * (X ω : ℂ)) * (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
      _ = (t : ℂ) * (X ω : ℂ) * Complex.I +
            ((k : ℂ) * (m : ℂ)) * (2 * Real.pi * Complex.I) := by rw [hkC]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma integrable_exp_const_mul_I [IsFiniteMeasure P] {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (c : ℝ) :
    Integrable (fun ω ↦ Complex.exp ((c : ℂ) * X ω * Complex.I)) P := by
  have hm : Measurable (fun x : ℝ ↦ Complex.exp ((c : ℂ) * x * Complex.I)) :=
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const)
  refine Integrable.of_bound (hm.comp_aemeasurable hXm).aestronglyMeasurable 1
    (ae_of_all P fun ω ↦ ?_)
  rw [show (c : ℂ) * (X ω : ℂ) * Complex.I = (((c * X ω : ℝ) : ℂ) * Complex.I) by
    push_cast; ring]
  rw [Complex.norm_exp_ofReal_mul_I]

/-- A real random variable `X` takes values in `(1 / q)ℤ` almost surely if and only if its
characteristic function `charFun (P.map X)` has period `2 * π * q`. -/
theorem ae_int_mul_iff_charFun_periodic [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q)
    {X : Ω → ℝ} (hXm : AEMeasurable X P) :
    (∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) ↔
      ∀ t : ℝ, charFun (P.map X) (t + 2 * Real.pi * q) = charFun (P.map X) t := by
  constructor
  · intro hX t
    simpa using charFun_map_add_two_pi_mul_int hXm hX t 1
  · intro hper
    have hval : charFun (P.map X) (2 * Real.pi * q) = 1 := by
      have h0 := hper 0
      rw [zero_add, charFun_zero] at h0
      simpa using h0
    rw [charFun_apply_real, integral_map hXm (by fun_prop)] at hval
    have hexp_eq (ω : Ω) :
        ((2 * Real.pi * q : ℝ) : ℂ) * (X ω : ℂ) * Complex.I =
          (((2 * Real.pi * q * X ω : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hint : Integrable (fun ω ↦ Complex.exp ((2 * Real.pi * q : ℝ) * X ω * Complex.I)) P := by
      simpa using integrable_exp_const_mul_I hXm (2 * Real.pi * q)
    have hre : ∫ ω, Real.cos (2 * Real.pi * q * X ω) ∂P = 1 := by
      have hre_val := congrArg Complex.re hval
      have hre_int := (integral_re hint).symm
      simp only [RCLike.re_to_complex] at hre_int
      rw [hre_int] at hre_val
      simp_rw [hexp_eq, Complex.exp_ofReal_mul_I_re] at hre_val
      exact hre_val
    have hint_cos : Integrable (fun ω ↦ Real.cos (2 * Real.pi * q * X ω)) P := by
      have hre' := hint.re
      simp only [RCLike.re_to_complex] at hre'
      simp_rw [hexp_eq, Complex.exp_ofReal_mul_I_re] at hre'
      exact hre'
    have hdiff : ∫ ω, (1 - Real.cos (2 * Real.pi * q * X ω)) ∂P = 0 := by
      rw [integral_sub (integrable_const 1) hint_cos, integral_const, probReal_univ, smul_eq_mul,
        mul_one, hre, sub_self]
    have hnonneg : ∀ ω, 0 ≤ 1 - Real.cos (2 * Real.pi * q * X ω) :=
      fun ω ↦ sub_nonneg.mpr (Real.cos_le_one _)
    have hae : ∀ᵐ ω ∂P, 1 - Real.cos (2 * Real.pi * q * X ω) = 0 :=
      (integral_eq_zero_iff_of_nonneg hnonneg ((integrable_const 1).sub hint_cos)).mp hdiff
    filter_upwards [hae] with ω hω
    have hcos : Real.cos (2 * Real.pi * q * X ω) = 1 := by linarith
    rcases (Real.cos_eq_one_iff _).mp hcos with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact mul_left_cancel₀ h2pi (by linarith)

/-! ### Auxiliary identities for rounded variables and characteristic functions -/

private lemma measureReal_round_eq_mul_prod {q : ℕ} (hq : 1 ≤ q)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {roundFn : ℝ → ℤ}
    (hround_meas : Measurable roundFn)
    (hshift : ∀ x : ℝ, ∀ k : ℤ, roundFn (x - k) = roundFn x - k)
    (hgrid : ∀ᵐ u ∂ν, roundFn u = 0)
    (hatom : ∀ x : ℝ, (∃ m : ℤ, (q : ℝ) * x = m) → roundFn x = 0 → ν {x} = (q : ℝ≥0∞)⁻¹)
    {X : Ω → ℝ} (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ m : ℤ, (q : ℝ) * X ω = m)
    (k : ℤ) :
    P.real {ω | roundFn (X ω) = k} = (q : ℝ) * (P.prod ν).real {p | X p.1 - p.2 = k} := by
  set X' := hXm.mk X
  have hX'meas : Measurable X' := hXm.measurable_mk
  have hX'ae : X =ᵐ[P] X' := hXm.ae_eq_mk
  have hprod_ae : (fun p : Ω × ℝ ↦ X p.1) =ᵐ[P.prod ν] (fun p : Ω × ℝ ↦ X' p.1) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hX'ae
  have hS_ae : {p : Ω × ℝ | X p.1 - p.2 = (k : ℝ)} =ᵐ[P.prod ν]
      {p : Ω × ℝ | X' p.1 - p.2 = (k : ℝ)} := by
    filter_upwards [hprod_ae] with p hp
    rw [hp]
  have hA_ae : {ω | roundFn (X ω) = k} =ᵐ[P] {ω | roundFn (X' ω) = k} := by
    filter_upwards [hX'ae] with ω hω
    rw [hω]
  have hS'_meas : MeasurableSet {p : Ω × ℝ | X' p.1 - p.2 = (k : ℝ)} :=
    ((hX'meas.comp measurable_fst).sub measurable_snd) (measurableSet_singleton (k : ℝ))
  have hA'_meas : MeasurableSet {ω | roundFn (X' ω) = k} :=
    (hround_meas.comp hX'meas) (measurableSet_singleton k)
  have hnull : ν {u | roundFn u ≠ 0} = 0 := by simpa [ae_iff] using hgrid
  have hprod_val : (P.prod ν) {p : Ω × ℝ | X' p.1 - p.2 = (k : ℝ)} =
      (q : ℝ≥0∞)⁻¹ * P {ω | roundFn (X' ω) = k} := by
    rw [Measure.prod_apply hS'_meas]
    have hl : (fun ω ↦ ν (Prod.mk ω ⁻¹' {p : Ω × ℝ | X' p.1 - p.2 = (k : ℝ)})) =ᵐ[P]
        {ω | roundFn (X' ω) = k}.indicator (fun _ ↦ (q : ℝ≥0∞)⁻¹) := by
      filter_upwards [hX, hX'ae] with ω hω hω'
      have hpre : Prod.mk ω ⁻¹' {p : Ω × ℝ | X' p.1 - p.2 = (k : ℝ)} = {X' ω - (k : ℝ)} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor <;> intro hu <;> linarith
      rw [hpre]
      rcases hω with ⟨m, hm⟩
      have hm' : (q : ℝ) * (X' ω - k) = ((m - (q : ℤ) * k : ℤ) : ℝ) := by
        rw [← hω']
        push_cast
        linarith
      by_cases hk : roundFn (X' ω) = k
      · rw [Set.indicator_of_mem (by simp [hk])]
        refine hatom (X' ω - k) ⟨m - (q : ℤ) * k, hm'⟩ ?_
        rw [hshift, hk, sub_self]
      · rw [Set.indicator_of_notMem (by simp [hk])]
        refine measure_mono_null (fun u hu ↦ ?_) hnull
        simp only [Set.mem_singleton_iff] at hu
        subst hu
        simp only [Set.mem_ofPred_eq, ne_eq, hshift]
        exact sub_ne_zero.mpr hk
    rw [lintegral_congr_ae hl, lintegral_indicator_const hA'_meas]
  rw [measureReal_congr hA_ae, measureReal_congr hS_ae, measureReal_def, measureReal_def,
    hprod_val, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hqR : (q : ℝ) ≠ 0 := by positivity
  field_simp [hqR]

/-- Relating `P (⌊X⌋ = k)` to the product law `X - U_q` (`\eqref{er3}`). -/
theorem measureReal_floor_eq_mul_prod {q : ℕ} (hq : 1 ≤ q)
    {X : Ω → ℝ} (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k)
    (k : ℤ) :
    P.real {ω | ⌊X ω⌋ = k} =
      (q : ℝ) * (P.prod (unifGridMeasure q)).real {p | X p.1 - p.2 = k} := by
  have hprob := isProbabilityMeasure_unifGridMeasure hq
  refine measureReal_round_eq_mul_prod hq Int.measurable_floor
    (fun x k ↦ Int.floor_sub_intCast x k) (ae_unifGridMeasure_floor_eq_zero hq)
    (fun x ⟨m, hm⟩ hfl ↦ ?_) hXm hX k
  rw [Int.floor_eq_zero_iff, Set.mem_Ico] at hfl
  have hqR : (0 : ℝ) < q := by positivity
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ m := by rw [← hm]; exact mul_nonneg hqR.le hfl.1
    exact_mod_cast this
  have hmq : m < q := by
    have : (m : ℝ) < q := by rw [← hm]; nlinarith [hfl.2]
    exact_mod_cast this
  have hx : x = (m : ℝ) / q := by rw [← hm]; field_simp [hqR.ne']
  rw [hx]
  exact unifGridMeasure_apply_singleton hq hm0 hmq

/-- Relating `P (roundHalfUp X = k)` to the product law `X - \tilde{U}_q` (`\eqref{er3}`). -/
theorem measureReal_roundHalfUp_eq_mul_prod {q : ℕ} (hq : 1 ≤ q)
    {X : Ω → ℝ} (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k)
    (k : ℤ) :
    P.real {ω | roundHalfUp (X ω) = k} =
      (q : ℝ) * (P.prod (centeredUnifGridMeasure q)).real {p | X p.1 - p.2 = k} := by
  have hprob := isProbabilityMeasure_centeredUnifGridMeasure hq
  refine measureReal_round_eq_mul_prod hq measurable_roundHalfUp
    (fun x k ↦ by
      rw [roundHalfUp_def, roundHalfUp_def, show x - k + 1 / 2 = x + 1 / 2 - k by ring,
        Int.floor_sub_intCast])
    (ae_centeredUnifGridMeasure_roundHalfUp_eq_zero hq)
    (fun x ⟨m, hm⟩ hrnd ↦ ?_) hXm hX k
  rw [roundHalfUp_eq_zero_iff] at hrnd
  have hqR : (0 : ℝ) < q := by positivity
  have hm1 : -((q : ℤ)) ≤ 2 * m := by
    have : -((q : ℝ)) ≤ 2 * (m : ℝ) := by rw [← hm]; nlinarith [hrnd.1]
    exact_mod_cast this
  have hm2 : 2 * m < (q : ℤ) := by
    have : 2 * (m : ℝ) < (q : ℝ) := by rw [← hm]; nlinarith [hrnd.2]
    exact_mod_cast this
  have hx : x = (m : ℝ) / q := by rw [← hm]; field_simp [hqR.ne']
  rw [hx]
  exact centeredUnifGridMeasure_apply_singleton hq (by omega) (by omega)

private lemma measurableSet_exists_intCast_eq {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : MeasurableSet {a : α | ∃ k : ℤ, f a = (k : ℝ)} := by
  have heq : {a : α | ∃ k : ℤ, f a = (k : ℝ)} = ⋃ k : ℤ, f ⁻¹' {(k : ℝ)} := by
    ext a
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ hf (measurableSet_singleton (k : ℝ))

/-- Fourier-inversion sum identity `\eqref{er4}` on `(1 / q)ℤ`-valued random variables. -/
theorem sum_charFun_shift_two_pi_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q)
    {Y : Ω → ℝ} (hYm : AEMeasurable Y P) (hY : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * Y ω = k)
    (t : ℝ) :
    ∑ j ∈ Finset.range q, charFun (P.map Y) (t + 2 * Real.pi * j) =
      (q : ℂ) * ∫ ω, @ite _ (∃ k : ℤ, Y ω = k) (Classical.propDecidable _)
        (Complex.exp ((t : ℂ) * Y ω * Complex.I)) 0 ∂P := by
  classical
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hterm_eq (j : ℕ) :
      charFun (P.map Y) (t + 2 * Real.pi * j) =
        ∫ ω, Complex.exp (((t + 2 * Real.pi * j : ℝ) : ℂ) * (Y ω : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hYm (by fun_prop)]
  have hint_term (j : ℕ) :
      Integrable (fun ω ↦ Complex.exp (((t + 2 * Real.pi * j : ℝ) : ℂ) * (Y ω : ℂ) * Complex.I))
        P := by
    simpa using integrable_exp_const_mul_I hYm (t + 2 * Real.pi * j)
  simp_rw [hterm_eq]
  rw [← integral_finsetSum _ (fun j _ ↦ hint_term j)]
  set F : Ω → ℂ := fun ω ↦
    @ite _ (∃ k : ℤ, Y ω = k) (Classical.propDecidable _)
      (Complex.exp ((t : ℂ) * Y ω * Complex.I)) 0
  have hF_ae : (fun ω ↦ ∑ j ∈ Finset.range q'.succ,
      Complex.exp (((t + 2 * Real.pi * j : ℝ) : ℂ) * (Y ω : ℂ) * Complex.I)) =ᵐ[P]
      fun ω ↦ (q'.succ : ℂ) * F ω := by
    filter_upwards [hY] with ω ⟨m, hm⟩
    set z : ℂ := Complex.exp (2 * Real.pi * (Y ω : ℂ) * Complex.I)
    have hsum : ∑ j ∈ Finset.range q'.succ,
        Complex.exp (((t + 2 * Real.pi * j : ℝ) : ℂ) * (Y ω : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * (Y ω : ℂ) * Complex.I) * ∑ j ∈ Finset.range q'.succ, z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hzq : z ^ q'.succ = 1 := by
      rw [← Complex.exp_nat_mul]
      have hmC : (q'.succ : ℂ) * (Y ω : ℂ) = m := by exact_mod_cast hm
      have hexp : (q'.succ : ℂ) * (2 * Real.pi * (Y ω : ℂ) * Complex.I) =
          (m : ℤ) * (2 * Real.pi * Complex.I) := by
        calc
          (q'.succ : ℂ) * (2 * Real.pi * (Y ω : ℂ) * Complex.I)
              = ((q'.succ : ℂ) * (Y ω : ℂ)) * (2 * Real.pi * Complex.I) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := by rw [hmC]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [hsum]
    dsimp only [F]
    split_ifs with hk
    · rcases hk with ⟨k, hk⟩
      have hz1 : z = 1 := by
        have hexp : 2 * Real.pi * (Y ω : ℂ) * Complex.I = (k : ℤ) * (2 * Real.pi * Complex.I) := by
          rw [hk]
          push_cast
          ring
        dsimp only [z]
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      simp [hz1, mul_comm]
    · have hzne : z ≠ 1 := by
        intro hz1
        rw [Complex.exp_eq_one_iff] at hz1
        rcases hz1 with ⟨k, hk'⟩
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hkC : (Y ω : ℂ) = k := mul_right_cancel₀ h2piI (by
          calc
            (Y ω : ℂ) * (2 * Real.pi * Complex.I) = 2 * Real.pi * (Y ω : ℂ) * Complex.I := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk')
        exact hk ⟨k, Complex.ofReal_inj.mp hkC⟩
      rw [geom_sum_eq hzne, hzq, sub_self, zero_div, mul_zero, mul_zero]
  rw [integral_congr_ae hF_ae, integral_const_mul]

/-! ### Characteristic functions of rounded variables -/

private lemma integral_grid_eq_sum {q : ℕ} (hq : 1 ≤ q) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (s : Finset ℤ)
    (hae : ∀ᵐ u ∂ν, ∃ j ∈ s, u = (j : ℝ) / q)
    (hatom : ∀ j ∈ s, ν {(j : ℝ) / q} = (q : ℝ≥0∞)⁻¹)
    (f : ℝ → ℂ) :
    ∫ u, f u ∂ν = (q : ℂ)⁻¹ * ∑ j ∈ s, f ((j : ℝ) / q) := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  let g : ℝ → ℂ := fun u ↦
    ∑ j ∈ s, Set.indicator {(j : ℝ) / q} (fun _ ↦ f ((j : ℝ) / q)) u
  have hfg : f =ᵐ[ν] g := by
    filter_upwards [hae] with u ⟨j₀, hj₀, hu⟩
    rw [hu]
    dsimp only [g]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne
      rw [Set.indicator_of_notMem]
      intro hmem
      rw [Set.mem_singleton_iff, div_left_inj₀ hqR, Int.cast_inj] at hmem
      exact hne hmem.symm
    · intro h
      exact absurd hj₀ h
  have hint_g (j : ℤ) :
      Integrable (Set.indicator {(j : ℝ) / q} (fun _ ↦ f ((j : ℝ) / q))) ν :=
    (integrable_indicator_iff (measurableSet_singleton _)).mpr
      (integrable_const (f ((j : ℝ) / q))).integrableOn
  rw [integral_congr_ae hfg, integral_finsetSum _ (fun j _ ↦ hint_g j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_indicator_const (f ((j : ℝ) / q)) (measurableSet_singleton ((j : ℝ) / q)),
    measureReal_def, hatom j hj, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  simp

private lemma charFun_round_eq_of_grid [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (s : Finset ℤ)
    (hae : ∀ᵐ u ∂ν, ∃ j ∈ s, u = (j : ℝ) / q)
    (hatom : ∀ j ∈ s, ν {(j : ℝ) / q} = (q : ℝ≥0∞)⁻¹)
    (hgrid : ∀ᵐ u ∂ν, ∃ k : ℤ, (q : ℝ) * u = k)
    {roundFn : ℝ → ℤ} (hround_meas : Measurable roundFn)
    (hchar : ∀ x : ℝ, (∃ m : ℤ, (q : ℝ) * x = m) → ∃ j₀ ∈ s,
      x - (j₀ : ℝ) / q = (roundFn x : ℝ) ∧
        ∀ j ∈ s, (∃ k : ℤ, x - (j : ℝ) / q = k) → j = j₀)
    {kernel : ℝ → ℂ} (hkernel : ∀ u : ℝ, charFun (ν.map (fun x ↦ -x)) u = kernel u)
    {X : Ω → ℝ} (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ m : ℤ, (q : ℝ) * X ω = m)
    (t : ℝ) :
    charFun (P.map (fun ω ↦ (roundFn (X ω) : ℝ))) t =
      ∑ j ∈ Finset.range q, kernel (t + 2 * Real.pi * j) * charFun (P.map X) (t + 2 * Real.pi * j)
    := by
  classical
  let μ := P.prod ν
  let Y : Ω × ℝ → ℝ := fun p ↦ X p.1 - p.2
  have hYm : AEMeasurable Y μ :=
    (hXm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      measurable_snd.aemeasurable
  have hY : ∀ᵐ p ∂μ, ∃ k : ℤ, (q : ℝ) * Y p = k := by
    have h1 : ∀ᵐ p : Ω × ℝ ∂μ, ∃ k : ℤ, (q : ℝ) * X p.1 = k :=
      Measure.quasiMeasurePreserving_fst.ae hX
    have h2 : ∀ᵐ p : Ω × ℝ ∂μ, ∃ k : ℤ, (q : ℝ) * p.2 = k :=
      Measure.quasiMeasurePreserving_snd.ae hgrid
    filter_upwards [h1, h2] with p ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ - k₂, ?_⟩
    dsimp only [Y]
    push_cast
    linarith
  have her4 := sum_charFun_shift_two_pi_eq hq hYm hY t
  have hprod_cf (u : ℝ) :
      charFun (μ.map Y) u = kernel u * charFun (P.map X) u := by
    rw [charFun_apply_real, integral_map hYm (by fun_prop)]
    have hexp_eq : (fun p : Ω × ℝ ↦ Complex.exp ((u : ℂ) * (Y p : ℂ) * Complex.I)) =
        fun p : Ω × ℝ ↦
          Complex.exp ((u : ℂ) * (X p.1 : ℂ) * Complex.I) *
            Complex.exp ((u : ℂ) * (-p.2 : ℂ) * Complex.I) := by
      ext p
      rw [← Complex.exp_add]
      congr 1
      dsimp only [Y]
      push_cast
      ring
    rw [hexp_eq, integral_prod_mul (μ := P) (ν := ν)
      (fun ω ↦ Complex.exp ((u : ℂ) * (X ω : ℂ) * Complex.I))
      (fun v ↦ Complex.exp ((u : ℂ) * (-v : ℂ) * Complex.I))]
    have h1 : ∫ ω, Complex.exp ((u : ℂ) * (X ω : ℂ) * Complex.I) ∂P = charFun (P.map X) u := by
      rw [charFun_apply_real, integral_map hXm (by fun_prop)]
    have h2 : ∫ v, Complex.exp ((u : ℂ) * (-v : ℂ) * Complex.I) ∂ν = kernel u := by
      rw [← hkernel u, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      simp only [Complex.ofReal_neg]
    rw [h1, h2, mul_comm]
  simp_rw [hprod_cf] at her4
  rw [her4]
  let F : Ω × ℝ → ℂ := fun p ↦
    if ∃ k : ℤ, Y p = k then Complex.exp ((t : ℂ) * Y p * Complex.I) else 0
  have hF_int : Integrable F μ := by
    set X' := hXm.mk X
    let Y' : Ω × ℝ → ℝ := fun p ↦ X' p.1 - p.2
    have hY'meas : Measurable Y' := (hXm.measurable_mk.comp measurable_fst).sub measurable_snd
    have hSmeas : MeasurableSet {p : Ω × ℝ | ∃ k : ℤ, Y' p = (k : ℝ)} :=
      measurableSet_exists_intCast_eq hY'meas
    let F' : Ω × ℝ → ℂ := Set.indicator {p : Ω × ℝ | ∃ k : ℤ, Y' p = (k : ℝ)}
      (fun p ↦ Complex.exp ((t : ℂ) * (Y' p : ℂ) * Complex.I))
    have hF'meas : Measurable F' :=
      (Complex.continuous_exp.measurable.comp (by fun_prop)).indicator hSmeas
    have hYae : Y =ᵐ[μ] Y' := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hXm.ae_eq_mk] with p hp
      dsimp only [Y, Y', Function.comp_apply] at hp ⊢
      rw [hp]
    have hFF' : F =ᵐ[μ] F' := by
      filter_upwards [hYae] with p hp
      dsimp only [F, F']
      by_cases hk : ∃ k : ℤ, Y' p = (k : ℝ)
      · have hmem : p ∈ {p : Ω × ℝ | ∃ k : ℤ, Y' p = (k : ℝ)} := Set.mem_ofPred_eq.mpr hk
        rw [Set.indicator_of_mem hmem]
        simp [hp, hk]
      · have hnot : p ∉ {p : Ω × ℝ | ∃ k : ℤ, Y' p = (k : ℝ)} := by simpa using hk
        rw [Set.indicator_of_notMem hnot]
        simp [hp, hk]
    refine Integrable.of_bound (hF'meas.aestronglyMeasurable.congr hFF'.symm) 1
      (ae_of_all μ fun p ↦ ?_)
    dsimp only [F]
    split_ifs
    · rw [show (t : ℂ) * (Y p : ℂ) * Complex.I = (((t * Y p : ℝ) : ℂ) * Complex.I) by
        push_cast; ring]
      rw [Complex.norm_exp_ofReal_mul_I]
    · simp
  rw [integral_prod (μ := P) (ν := ν) F hF_int]
  have hinner_ae : (fun ω ↦ ∫ u, F (ω, u) ∂ν) =ᵐ[P]
      fun ω ↦ (q : ℂ)⁻¹ * Complex.exp ((t : ℂ) * (roundFn (X ω) : ℂ) * Complex.I) := by
    filter_upwards [hX] with ω hω
    rw [integral_grid_eq_sum hq s hae hatom (fun u ↦ F (ω, u))]
    congr 1
    rcases hchar (X ω) hω with ⟨j₀, hj₀, hval, huniq⟩
    rw [Finset.sum_eq_single j₀]
    · dsimp only [F, Y]
      simp [hval]
    · intro j hj hne
      dsimp only [F, Y]
      have hnex : ¬ ∃ k : ℤ, X ω - (j : ℝ) / q = (k : ℝ) := fun hex ↦ hne (huniq j hj hex)
      simp [hnex]
    · intro h
      exact absurd hj₀ h
  rw [integral_congr_ae hinner_ae, integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hrm : AEMeasurable (fun ω ↦ (roundFn (X ω) : ℝ)) P :=
    ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp hround_meas).comp_aemeasurable hXm
  rw [charFun_apply_real, integral_map hrm (by fun_prop)]
  simp

/-- Characteristic function of `⌊X⌋` (`\eqref{er1}` in Theorem `\ref{T1}`). -/
theorem charFun_floor_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (t : ℝ) :
    charFun (P.map (fun ω ↦ (⌊X ω⌋ : ℝ))) t =
      ∑ j ∈ Finset.range q,
        roundingKernel q (t + 2 * Real.pi * j) * charFun (P.map X) (t + 2 * Real.pi * j) := by
  have hprob := isProbabilityMeasure_unifGridMeasure hq
  have hae : ∀ᵐ u ∂unifGridMeasure q, ∃ j ∈ Finset.Ico (0 : ℤ) q, u = (j : ℝ) / q := by
    filter_upwards [ae_unifGridMeasure_grid hq, ae_unifGridMeasure_floor_eq_zero hq]
      with u ⟨k, hk⟩ hfl
    rw [Int.floor_eq_zero_iff, Set.mem_Ico] at hfl
    have hqR : (0 : ℝ) < q := by positivity
    have hk0 : 0 ≤ k := by
      exact_mod_cast (by rw [← hk]; exact mul_nonneg hqR.le hfl.1 : (0 : ℝ) ≤ k)
    have hkq : k < q := by exact_mod_cast (by rw [← hk]; nlinarith [hfl.2] : (k : ℝ) < q)
    refine ⟨k, Finset.mem_Ico.mpr ⟨hk0, hkq⟩, ?_⟩
    rw [← hk]
    field_simp [hqR.ne']
  have hatom : ∀ j ∈ Finset.Ico (0 : ℤ) q, unifGridMeasure q {(j : ℝ) / q} = (q : ℝ≥0∞)⁻¹ := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact unifGridMeasure_apply_singleton hq hj.1 hj.2
  refine charFun_round_eq_of_grid hq (Finset.Ico (0 : ℤ) q) hae hatom
    (ae_unifGridMeasure_grid hq) Int.measurable_floor (fun x ⟨m, hm⟩ ↦ ?_)
    (charFun_map_neg_unifGridMeasure hq) hXm hX t
  have hqR : (0 : ℝ) < q := by positivity
  have hfl := Int.floor_le x
  have hlt := Int.lt_floor_add_one x
  set j₀ : ℤ := m - (q : ℤ) * ⌊x⌋
  have hj₀0 : 0 ≤ j₀ := by
    have : (0 : ℝ) ≤ j₀ := by push_cast [j₀]; rw [← hm]; nlinarith
    exact_mod_cast this
  have hj₀q : j₀ < q := by
    have : (j₀ : ℝ) < q := by push_cast [j₀]; rw [← hm]; nlinarith
    exact_mod_cast this
  refine ⟨j₀, Finset.mem_Ico.mpr ⟨hj₀0, hj₀q⟩, ?_, ?_⟩
  · have : (q : ℝ) * (x - (j₀ : ℝ) / q) = (q : ℝ) * ⌊x⌋ := by
      push_cast [j₀]
      field_simp [hqR.ne']
      linarith
    exact mul_left_cancel₀ hqR.ne' this
  · rintro j hj ⟨k, hk⟩
    rw [Finset.mem_Ico] at hj
    have hdvd : (q : ℤ) ∣ j₀ - j := by
      refine ⟨k - ⌊x⌋, ?_⟩
      have hr : ((j₀ - j : ℤ) : ℝ) = (q : ℝ) * ((k - ⌊x⌋ : ℤ) : ℝ) := by
        push_cast [j₀]
        have hkx : (q : ℝ) * (x - (j : ℝ) / q) = (q : ℝ) * k := by rw [hk]
        field_simp [hqR.ne'] at hkx
        linarith
      exact_mod_cast hr
    rcases hdvd with ⟨d, hd⟩
    have hlow : -((q : ℤ)) < (q : ℤ) * d := by rw [← hd]; omega
    have hhigh : (q : ℤ) * d < (q : ℤ) := by rw [← hd]; omega
    have hq_pos : (0 : ℤ) < q := by omega
    have hd0 : d = 0 := by nlinarith
    subst hd0
    omega

/-- Characteristic function of `roundHalfUp X` (`\eqref{er2}` in Theorem `\ref{T1}`). -/
theorem charFun_roundHalfUp_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (t : ℝ) :
    charFun (P.map (fun ω ↦ (roundHalfUp (X ω) : ℝ))) t =
      ∑ j ∈ Finset.range q,
        centeredRoundingKernel q (t + 2 * Real.pi * j) *
          charFun (P.map X) (t + 2 * Real.pi * j) := by
  have hprob := isProbabilityMeasure_centeredUnifGridMeasure hq
  let s : Finset ℤ := Finset.Icc (-((q / 2 : ℕ) : ℤ)) (((q - 1) / 2 : ℕ) : ℤ)
  have hae : ∀ᵐ u ∂centeredUnifGridMeasure q, ∃ j ∈ s, u = (j : ℝ) / q := by
    filter_upwards [ae_centeredUnifGridMeasure_grid hq,
      ae_centeredUnifGridMeasure_roundHalfUp_eq_zero hq] with u ⟨k, hk⟩ hrnd
    rw [roundHalfUp_eq_zero_iff] at hrnd
    have hqR : (0 : ℝ) < q := by positivity
    have hk1 : -((q : ℤ)) ≤ 2 * k := by
      exact_mod_cast (by rw [← hk]; nlinarith [hrnd.1] : -((q : ℝ)) ≤ 2 * (k : ℝ))
    have hk2 : 2 * k < (q : ℤ) := by
      exact_mod_cast (by rw [← hk]; nlinarith [hrnd.2] : 2 * (k : ℝ) < (q : ℝ))
    refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [← hk]
    field_simp [hqR.ne']
  have hatom : ∀ j ∈ s, centeredUnifGridMeasure q {(j : ℝ) / q} = (q : ℝ≥0∞)⁻¹ := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact centeredUnifGridMeasure_apply_singleton hq hj.1 hj.2
  refine charFun_round_eq_of_grid hq s hae hatom (ae_centeredUnifGridMeasure_grid hq)
    measurable_roundHalfUp (fun x ⟨m, hm⟩ ↦ ?_)
    (charFun_map_neg_centeredUnifGridMeasure hq) hXm hX t
  have hqR : (0 : ℝ) < q := by positivity
  have hle := roundHalfUp_sub_half_le x
  have hlt := lt_roundHalfUp_add_half x
  set j₀ : ℤ := m - (q : ℤ) * roundHalfUp x
  have hm1 : -((q : ℤ)) ≤ 2 * j₀ := by
    have : -((q : ℝ)) ≤ 2 * (j₀ : ℝ) := by push_cast [j₀]; rw [← hm]; nlinarith
    exact_mod_cast this
  have hm2 : 2 * j₀ < (q : ℤ) := by
    have : 2 * (j₀ : ℝ) < (q : ℝ) := by push_cast [j₀]; rw [← hm]; nlinarith
    exact_mod_cast this
  refine ⟨j₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
  · have : (q : ℝ) * (x - (j₀ : ℝ) / q) = (q : ℝ) * roundHalfUp x := by
      push_cast [j₀]
      field_simp [hqR.ne']
      linarith
    exact mul_left_cancel₀ hqR.ne' this
  · rintro j hj ⟨k, hk⟩
    rw [Finset.mem_Icc] at hj
    have hdvd : (q : ℤ) ∣ j₀ - j := by
      refine ⟨k - roundHalfUp x, ?_⟩
      have hr : ((j₀ - j : ℤ) : ℝ) = (q : ℝ) * ((k - roundHalfUp x : ℤ) : ℝ) := by
        push_cast [j₀]
        have hkx : (q : ℝ) * (x - (j : ℝ) / q) = (q : ℝ) * k := by rw [hk]
        field_simp [hqR.ne'] at hkx
        linarith
      exact_mod_cast hr
    rcases hdvd with ⟨d, hd⟩
    have hlow : -((q : ℤ)) < (q : ℤ) * d := by rw [← hd]; omega
    have hhigh : (q : ℤ) * d < (q : ℤ) := by rw [← hd]; omega
    have hq_pos : (0 : ℤ) < q := by omega
    have hd0 : d = 0 := by nlinarith
    subst hd0
    omega

private lemma sum_periodic_of_residue {q : ℕ} {f : ℝ → ℂ}
    (hper : ∀ u : ℝ, ∀ m : ℤ, f (u + 2 * Real.pi * q * m) = f u)
    (s : Finset ℤ)
    (hs : Set.BijOn (fun j : ℤ ↦ j % (q : ℤ)) (s : Set ℤ) (Finset.Ico 0 (q : ℤ) : Set ℤ))
    (t : ℝ) :
    ∑ j ∈ s, f (t + 2 * Real.pi * j) = ∑ j ∈ Finset.range q, f (t + 2 * Real.pi * j) := by
  refine Finset.sum_bij (fun j _ ↦ (j % (q : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro j hj
    have hmem := hs.mapsTo hj
    rw [Finset.mem_coe, Finset.mem_Ico] at hmem
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := hs.mapsTo hj₁
    have h2 := hs.mapsTo hj₂
    rw [Finset.mem_coe, Finset.mem_Ico] at h1 h2
    have hmod : j₁ % (q : ℤ) = j₂ % (q : ℤ) := by omega
    exact hs.injOn hj₁ hj₂ hmod
  · intro k hk
    rw [Finset.mem_range] at hk
    have hk_mem : (k : ℤ) ∈ (Finset.Ico 0 (q : ℤ) : Set ℤ) := by
      rw [Finset.mem_coe, Finset.mem_Ico]
      omega
    rcases hs.surjOn hk_mem with ⟨j, hj, hjk⟩
    change j % (q : ℤ) = k at hjk
    exact ⟨j, hj, by omega⟩
  · intro j hj
    have hmem := hs.mapsTo hj
    rw [Finset.mem_coe, Finset.mem_Ico] at hmem
    have hj_eq : (j : ℝ) = ((j % (q : ℤ)).toNat : ℕ) + (q : ℤ) * ((j / (q : ℤ) : ℤ) : ℝ) := by
      have hdiv := Int.mul_ediv_add_emod j q
      have htoNat : ((j % (q : ℤ)).toNat : ℤ) = j % (q : ℤ) := Int.toNat_of_nonneg hmem.1
      have hz : j = ((j % (q : ℤ)).toNat : ℤ) + (q : ℤ) * (j / (q : ℤ)) := by linarith
      exact_mod_cast hz
    rw [hj_eq]
    have harg :
        t + 2 * Real.pi * (((j % (q : ℤ)).toNat : ℕ) + (q : ℤ) * ((j / (q : ℤ) : ℤ) : ℝ)) =
          (t + 2 * Real.pi * ((j % (q : ℤ)).toNat : ℕ)) +
            2 * Real.pi * q * ((j / (q : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [harg, hper (t + 2 * Real.pi * ((j % (q : ℤ)).toNat : ℕ)) (j / (q : ℤ))]

/-- Evaluating the `\eqref{er1}` sum over any complete residue system `s` modulo `q`
(Remark `\ref{Rq}`). -/
theorem sum_roundingKernel_mul_charFun_of_residue {q : ℕ} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (s : Finset ℤ)
    (hs : Set.BijOn (fun j : ℤ ↦ Int.emod j q) (s : Set ℤ) (Finset.Ico 0 (q : ℤ) : Set ℤ))
    (t : ℝ) :
    ∑ j ∈ s, roundingKernel q (t + 2 * Real.pi * j) * charFun (P.map X) (t + 2 * Real.pi * j) =
      ∑ j ∈ Finset.range q,
        roundingKernel q (t + 2 * Real.pi * j) * charFun (P.map X) (t + 2 * Real.pi * j) := by
  refine sum_periodic_of_residue (f := fun u ↦ roundingKernel q u * charFun (P.map X) u)
    (fun u m ↦ ?_) s hs t
  rw [roundingKernel_add_two_pi_mul, charFun_map_add_two_pi_mul_int hXm hX]

/-- Evaluating the `\eqref{er2}` sum over any complete residue system `s` modulo `q`
(Remark `\ref{Rq}`). -/
theorem sum_centeredRoundingKernel_mul_charFun_of_residue {q : ℕ} {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (s : Finset ℤ)
    (hs : Set.BijOn (fun j : ℤ ↦ Int.emod j q) (s : Set ℤ) (Finset.Ico 0 (q : ℤ) : Set ℤ))
    (t : ℝ) :
    ∑ j ∈ s,
        centeredRoundingKernel q (t + 2 * Real.pi * j) *
          charFun (P.map X) (t + 2 * Real.pi * j) =
      ∑ j ∈ Finset.range q,
        centeredRoundingKernel q (t + 2 * Real.pi * j) *
          charFun (P.map X) (t + 2 * Real.pi * j) := by
  refine sum_periodic_of_residue
    (f := fun u ↦ centeredRoundingKernel q u * charFun (P.map X) u) (fun u m ↦ ?_) s hs t
  rw [centeredRoundingKernel_add_two_pi_mul, charFun_map_add_two_pi_mul_int hXm hX]

private lemma bijOn_neg_range {q : ℕ} (hq : 1 ≤ q) :
    Set.BijOn (fun j : ℤ ↦ j % (q : ℤ))
      (((Finset.range q).image (fun j : ℕ ↦ -(j : ℤ)) : Finset ℤ) : Set ℤ)
      (Finset.Ico 0 (q : ℤ) : Set ℤ) := by
  have hq0 : (0 : ℤ) < q := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_image] at hk
    rcases hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ hq0.ne', Int.emod_lt_of_pos _ hq0⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_image] at hk₁ hk₂
    rcases hk₁ with ⟨j₁, hj₁, rfl⟩
    rcases hk₂ with ⟨j₂, hj₂, rfl⟩
    rw [Finset.mem_range] at hj₁ hj₂
    have heq' : -(j₁ : ℤ) % (q : ℤ) = -(j₂ : ℤ) % (q : ℤ) := heq
    have hmod : (-(j₁ : ℤ) - -(j₂ : ℤ)) % (q : ℤ) = 0 := by
      rw [Int.sub_emod, heq', sub_self, Int.zero_emod]
    obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero hmod
    have hlow : -((q : ℤ)) < (q : ℤ) * d := by rw [← hd]; omega
    have hhigh : (q : ℤ) * d < (q : ℤ) := by rw [← hd]; omega
    have hd0 : d = 0 := by nlinarith
    subst hd0
    omega
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_Ico] at hr
    by_cases hr0 : r = 0
    · refine ⟨0, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
        by simp⟩), ?_⟩
      change (0 : ℤ) % (q : ℤ) = r
      simp [hr0]
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      refine ⟨-((q - r).toNat : ℤ), Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(q - r).toNat, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
      have hcast : -(((q - r).toNat : ℕ) : ℤ) = r - q := by omega
      change -(((q - r).toNat : ℕ) : ℤ) % (q : ℤ) = r
      rw [hcast, Int.sub_emod_right, Int.emod_eq_of_lt hr.1 hr.2]

private lemma sum_neg_range_eq_range {q : ℕ} (hq : 1 ≤ q) {f : ℝ → ℂ}
    (hper : ∀ u : ℝ, ∀ m : ℤ, f (u + 2 * Real.pi * q * m) = f u) (t : ℝ) :
    ∑ j ∈ Finset.range q, f (t - 2 * Real.pi * j) =
      ∑ j ∈ Finset.range q, f (t + 2 * Real.pi * j) := by
  let s := (Finset.range q).image (fun j : ℕ ↦ -(j : ℤ))
  have hinj : ∀ a ∈ Finset.range q, ∀ b ∈ Finset.range q, -(a : ℤ) = -(b : ℤ) → a = b :=
    fun a _ b _ h ↦ by omega
  have himg := (Finset.sum_image (f := fun k : ℤ ↦ f (t + 2 * Real.pi * k)) hinj).symm
  calc
    ∑ j ∈ Finset.range q, f (t - 2 * Real.pi * j)
        = ∑ j ∈ Finset.range q, f (t + 2 * Real.pi * ((-(j : ℤ) : ℤ) : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; push_cast; ring
    _ = ∑ k ∈ s, f (t + 2 * Real.pi * k) := himg
    _ = ∑ j ∈ Finset.range q, f (t + 2 * Real.pi * j) :=
      sum_periodic_of_residue hper s (bijOn_neg_range hq) t

/-- Characteristic function of `⌈X⌉` (mirror symmetry `\refR{Rsym}` applied to `\eqref{er1}`). -/
theorem charFun_ceil_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (t : ℝ) :
    charFun (P.map (fun ω ↦ (⌈X ω⌉ : ℝ))) t =
      ∑ j ∈ Finset.range q,
        roundingKernel q (-(t + 2 * Real.pi * j)) * charFun (P.map X) (t + 2 * Real.pi * j) := by
  have hnegX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * (-X ω) = k := by
    filter_upwards [hX] with ω ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩
  have hfloor_m : AEMeasurable (fun ω ↦ (⌊-X ω⌋ : ℝ)) P :=
    (((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp Int.measurable_floor).comp
      measurable_neg).comp_aemeasurable hXm
  have hceil_eq : (fun ω ↦ (⌈X ω⌉ : ℝ)) = fun ω ↦ (-1 : ℝ) * (⌊-X ω⌋ : ℝ) := by
    ext ω
    rw [show ⌈X ω⌉ = -⌊-X ω⌋ by rw [Int.floor_neg, neg_neg], Int.cast_neg, neg_one_mul]
  rw [hceil_eq, charFun_map_mul_comp hfloor_m, neg_one_mul]
  have hfl := charFun_floor_eq hq hXm.neg hnegX (-t)
  change charFun (P.map (fun ω ↦ (⌊-X ω⌋ : ℝ))) (-t) = _ at hfl
  rw [hfl]
  have hneg_cf (s : ℝ) : charFun (P.map (-X)) s = charFun (P.map X) (-s) := by
    rw [show -X = fun ω ↦ (-1 : ℝ) * X ω by ext ω; simp, charFun_map_mul_comp hXm, neg_one_mul]
  simp_rw [hneg_cf]
  have hterm : ∑ j ∈ Finset.range q,
      roundingKernel q (-t + 2 * Real.pi * j) * charFun (P.map X) (-(-t + 2 * Real.pi * j)) =
      ∑ j ∈ Finset.range q,
        roundingKernel q (-(t - 2 * Real.pi * j)) * charFun (P.map X) (t - 2 * Real.pi * j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -(-t + 2 * Real.pi * j) = t - 2 * Real.pi * j by ring,
      show -t + 2 * Real.pi * j = -(t - 2 * Real.pi * j) by ring]
  rw [hterm]
  refine sum_neg_range_eq_range hq (f := fun u ↦ roundingKernel q (-u) * charFun (P.map X) u)
    (fun u m ↦ ?_) t
  rw [show -(u + 2 * Real.pi * q * m) = -u + 2 * Real.pi * q * (-m : ℤ) by push_cast; ring,
    roundingKernel_add_two_pi_mul, charFun_map_add_two_pi_mul_int hXm hX]

/-- Characteristic function of `roundHalfDown X` (mirror symmetry `\refR{Rsym}` applied to
`\eqref{er2}`). -/
theorem charFun_roundHalfDown_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (t : ℝ) :
    charFun (P.map (fun ω ↦ (roundHalfDown (X ω) : ℝ))) t =
      ∑ j ∈ Finset.range q,
        centeredRoundingKernel q (-(t + 2 * Real.pi * j)) *
          charFun (P.map X) (t + 2 * Real.pi * j) := by
  have hnegX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * (-X ω) = k := by
    filter_upwards [hX] with ω ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩
  have hrnd_m : AEMeasurable (fun ω ↦ (roundHalfUp (-X ω) : ℝ)) P :=
    (((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp measurable_roundHalfUp).comp
      measurable_neg).comp_aemeasurable hXm
  have hdown_eq : (fun ω ↦ (roundHalfDown (X ω) : ℝ)) =
      fun ω ↦ (-1 : ℝ) * (roundHalfUp (-X ω) : ℝ) := by
    ext ω
    rw [roundHalfDown_def, Int.cast_neg, neg_one_mul]
  rw [hdown_eq, charFun_map_mul_comp hrnd_m, neg_one_mul]
  have hrnd := charFun_roundHalfUp_eq hq hXm.neg hnegX (-t)
  change charFun (P.map (fun ω ↦ (roundHalfUp (-X ω) : ℝ))) (-t) = _ at hrnd
  rw [hrnd]
  have hneg_cf (s : ℝ) : charFun (P.map (-X)) s = charFun (P.map X) (-s) := by
    rw [show -X = fun ω ↦ (-1 : ℝ) * X ω by ext ω; simp, charFun_map_mul_comp hXm, neg_one_mul]
  simp_rw [hneg_cf]
  have hterm : ∑ j ∈ Finset.range q,
      centeredRoundingKernel q (-t + 2 * Real.pi * j) *
        charFun (P.map X) (-(-t + 2 * Real.pi * j)) =
      ∑ j ∈ Finset.range q,
        centeredRoundingKernel q (-(t - 2 * Real.pi * j)) *
          charFun (P.map X) (t - 2 * Real.pi * j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -(-t + 2 * Real.pi * j) = t - 2 * Real.pi * j by ring,
      show -t + 2 * Real.pi * j = -(t - 2 * Real.pi * j) by ring]
  rw [hterm]
  refine sum_neg_range_eq_range hq
    (f := fun u ↦ centeredRoundingKernel q (-u) * charFun (P.map X) u) (fun u m ↦ ?_) t
  rw [show -(u + 2 * Real.pi * q * m) = -u + 2 * Real.pi * q * (-m : ℤ) by push_cast; ring,
    centeredRoundingKernel_add_two_pi_mul, charFun_map_add_two_pi_mul_int hXm hX]

/-! ### Moments of rounded variables -/

private lemma memLp_round_of_memLp [IsFiniteMeasure P] {X : Ω → ℝ} {r : ℝ≥0∞}
    (hXr : MemLp X r P) {roundFn : ℝ → ℤ} (hmeas : Measurable roundFn)
    {C : ℝ} (hbound : ∀ x : ℝ, |(roundFn x : ℝ)| ≤ |x| + C) :
    MemLp (fun ω ↦ (roundFn (X ω) : ℝ)) r P := by
  have hae : AEStronglyMeasurable (fun ω ↦ (roundFn (X ω) : ℝ)) P :=
    (((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp hmeas).comp_aemeasurable
      hXr.aemeasurable).aestronglyMeasurable
  exact (hXr.norm.add (memLp_const C)).mono' hae <| ae_of_all P fun ω ↦ by
    simpa [Real.norm_eq_abs] using hbound (X ω)

/-- If `X ∈ L^r(P)`, then `⌊X⌋ ∈ L^r(P)`. -/
theorem memLp_floor_of_memLp [IsFiniteMeasure P] {X : Ω → ℝ} {r : ℝ≥0∞} (hXr : MemLp X r P) :
    MemLp (fun ω ↦ (⌊X ω⌋ : ℝ)) r P :=
  memLp_round_of_memLp hXr Int.measurable_floor abs_floor_le

/-- If `X ∈ L^r(P)`, then `⌈X⌉ ∈ L^r(P)`. -/
theorem memLp_ceil_of_memLp [IsFiniteMeasure P] {X : Ω → ℝ} {r : ℝ≥0∞} (hXr : MemLp X r P) :
    MemLp (fun ω ↦ (⌈X ω⌉ : ℝ)) r P :=
  memLp_round_of_memLp hXr Int.measurable_ceil abs_ceil_le

/-- If `X ∈ L^r(P)`, then `roundHalfUp X ∈ L^r(P)`. -/
theorem memLp_roundHalfUp_of_memLp [IsFiniteMeasure P] {X : Ω → ℝ} {r : ℝ≥0∞}
    (hXr : MemLp X r P) : MemLp (fun ω ↦ (roundHalfUp (X ω) : ℝ)) r P :=
  memLp_round_of_memLp hXr measurable_roundHalfUp abs_roundHalfUp_le

/-- If `X ∈ L^r(P)`, then `roundHalfDown X ∈ L^r(P)`. -/
theorem memLp_roundHalfDown_of_memLp [IsFiniteMeasure P] {X : Ω → ℝ} {r : ℝ≥0∞}
    (hXr : MemLp X r P) : MemLp (fun ω ↦ (roundHalfDown (X ω) : ℝ)) r P := by
  refine memLp_round_of_memLp hXr measurable_roundHalfDown (C := 1 / 2) fun x ↦ ?_
  have h1 := abs_add_le ((roundHalfDown x : ℝ) - x) x
  have h2 := abs_roundHalfDown_sub_le x
  rw [sub_add_cancel] at h1
  linarith

private lemma integral_pow_eq_of_charFun_eq [IsProbabilityMeasure P] {q r : ℕ} (hr : 1 ≤ r)
    {Y : Ω → ℝ} (hYr : MemLp Y r P) {g : ℝ → ℂ} (hg : ContDiff ℝ r g)
    (hcf : ∀ t : ℝ, charFun (P.map Y) t = ∑ j ∈ Finset.range q, g (t + 2 * Real.pi * j)) :
    ∫ ω, (Y ω : ℂ) ^ r ∂P =
      (-Complex.I) ^ r * ∑ j ∈ Finset.range q, iteratedDeriv r g (2 * Real.pi * j) := by
  have hYm : AEMeasurable Y P := hYr.aemeasurable
  have hYmap : MemLp id r (P.map Y) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hYm).mpr hYr
  have hid := iteratedDeriv_charFun_zero hYmap
  have hint_eq : ((∫ x : ℝ, x ^ r ∂P.map Y : ℝ) : ℂ) = ∫ ω, (Y ω : ℂ) ^ r ∂P := by
    rw [integral_map hYm (by fun_prop), ← integral_complex_ofReal]
    simp
  rw [hint_eq] at hid
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_eq_add_one] at hk
  subst hk
  have hmul : (-Complex.I) ^ (k + 1) * iteratedDeriv (k + 1) (charFun (P.map Y)) 0 =
      ∫ ω, (Y ω : ℂ) ^ (k + 1) ∂P := by
    rw [hid, ← mul_assoc, ← mul_pow]
    simp
  rw [← hmul]
  congr 1
  rw [show charFun (P.map Y) = fun t ↦ ∑ j ∈ Finset.range q, g (t + 2 * Real.pi * j) from
    funext hcf]
  have hcd (j : ℕ) : ContDiffAt ℝ (k + 1) (fun t ↦ g (t + 2 * Real.pi * j)) 0 :=
    (hg.comp (contDiff_id.add contDiff_const)).contDiffAt
  rw [iteratedDeriv_fun_sum fun j _ ↦ hcd j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_comp_add_const]
  dsimp only
  rw [zero_add]

private lemma contDiff_charFun_map [IsProbabilityMeasure P] {X : Ω → ℝ} {r : ℕ}
    (hXr : MemLp X r P) :
    ContDiff ℝ r (charFun (P.map X)) :=
  contDiff_charFun ((memLp_map_measure_iff aestronglyMeasurable_id hXr.aemeasurable).mpr hXr)

/-- The `r`-th moment formula for `⌊X⌋` (`\eqref{tmom1}` in Theorem `\ref{Tmom}`). -/
theorem integral_floor_pow_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) {r : ℕ} (hr : 1 ≤ r) (hXr : MemLp X r P) :
    ∫ ω, (⌊X ω⌋ : ℂ) ^ r ∂P =
      (-Complex.I) ^ r *
        ∑ j ∈ Finset.range q,
          iteratedDeriv r (fun t : ℝ ↦ roundingKernel q t * charFun (P.map X) t)
            (2 * Real.pi * j) := by
  simpa using integral_pow_eq_of_charFun_eq hr (memLp_floor_of_memLp hXr)
    ((contDiff_roundingKernel q).mul (contDiff_charFun_map hXr))
    (charFun_floor_eq hq hXr.aemeasurable hX)

/-- The `r`-th moment formula for `roundHalfUp X` (`\eqref{tmom2}` in Theorem `\ref{Tmom}`). -/
theorem integral_roundHalfUp_pow_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) {r : ℕ} (hr : 1 ≤ r) (hXr : MemLp X r P) :
    ∫ ω, (roundHalfUp (X ω) : ℂ) ^ r ∂P =
      (-Complex.I) ^ r *
        ∑ j ∈ Finset.range q,
          iteratedDeriv r (fun t : ℝ ↦ centeredRoundingKernel q t * charFun (P.map X) t)
            (2 * Real.pi * j) := by
  simpa using integral_pow_eq_of_charFun_eq hr (memLp_roundHalfUp_of_memLp hXr)
    ((contDiff_centeredRoundingKernel q).mul (contDiff_charFun_map hXr))
    (charFun_roundHalfUp_eq hq hXr.aemeasurable hX)

/-- The `r`-th moment formula for `⌈X⌉` (`\ref{Rsym}` variant of `\eqref{tmom1}`). -/
theorem integral_ceil_pow_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) {r : ℕ} (hr : 1 ≤ r) (hXr : MemLp X r P) :
    ∫ ω, (⌈X ω⌉ : ℂ) ^ r ∂P =
      (-Complex.I) ^ r *
        ∑ j ∈ Finset.range q,
          iteratedDeriv r (fun t : ℝ ↦ roundingKernel q (-t) * charFun (P.map X) t)
            (2 * Real.pi * j) := by
  simpa using integral_pow_eq_of_charFun_eq hr (memLp_ceil_of_memLp hXr)
    (((contDiff_roundingKernel q).comp contDiff_neg).mul (contDiff_charFun_map hXr))
    (charFun_ceil_eq hq hXr.aemeasurable hX)

/-- The `r`-th moment formula for `roundHalfDown X` (`\ref{Rsym}` variant of `\eqref{tmom2}`). -/
theorem integral_roundHalfDown_pow_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q)
    {X : Ω → ℝ} (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) {r : ℕ} (hr : 1 ≤ r)
    (hXr : MemLp X r P) :
    ∫ ω, (roundHalfDown (X ω) : ℂ) ^ r ∂P =
      (-Complex.I) ^ r *
        ∑ j ∈ Finset.range q,
          iteratedDeriv r (fun t : ℝ ↦ centeredRoundingKernel q (-t) * charFun (P.map X) t)
            (2 * Real.pi * j) := by
  simpa using integral_pow_eq_of_charFun_eq hr (memLp_roundHalfDown_of_memLp hXr)
    (((contDiff_centeredRoundingKernel q).comp contDiff_neg).mul (contDiff_charFun_map hXr))
    (charFun_roundHalfDown_eq hq hXr.aemeasurable hX)

private lemma iteratedDeriv_periodic_of_periodic {q r : ℕ} {g : ℝ → ℂ}
    (hper : ∀ u : ℝ, ∀ m : ℤ, g (u + 2 * Real.pi * q * m) = g u) :
    ∀ u : ℝ, ∀ m : ℤ, iteratedDeriv r g (u + 2 * Real.pi * q * m) = iteratedDeriv r g u := by
  intro u m
  have hfn : (fun z ↦ g (z + 2 * Real.pi * q * m)) = g := funext fun z ↦ hper z m
  have hcomp := congr_fun (iteratedDeriv_comp_add_const r g (2 * Real.pi * q * m)) u
  rw [hfn] at hcomp
  exact hcomp.symm

/-- The `r`-th moment formula for `⌊X⌋` summed over any complete residue system `s` modulo `q`
(Remark `\ref{Rq}`). -/
theorem integral_floor_pow_eq_of_residue [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q)
    {X : Ω → ℝ} (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) {r : ℕ} (hr : 1 ≤ r)
    (hXr : MemLp X r P) (s : Finset ℤ)
    (hs : Set.BijOn (fun j : ℤ ↦ Int.emod j q) (s : Set ℤ) (Finset.Ico 0 (q : ℤ) : Set ℤ)) :
    ∫ ω, (⌊X ω⌋ : ℂ) ^ r ∂P =
      (-Complex.I) ^ r *
        ∑ j ∈ s,
          iteratedDeriv r (fun t : ℝ ↦ roundingKernel q t * charFun (P.map X) t)
            (2 * Real.pi * j) := by
  rw [integral_floor_pow_eq hq hX hr hXr]
  congr 1
  have hres := sum_periodic_of_residue
    (f := iteratedDeriv r (fun t : ℝ ↦ roundingKernel q t * charFun (P.map X) t))
    (iteratedDeriv_periodic_of_periodic fun u m ↦ by
      rw [roundingKernel_add_two_pi_mul, charFun_map_add_two_pi_mul_int hXr.aemeasurable hX])
    s hs 0
  simpa only [zero_add] using hres.symm

/-- The `r`-th moment formula for `roundHalfUp X` summed over any complete residue system `s`
modulo `q` (Remark `\ref{Rq}`). -/
theorem integral_roundHalfUp_pow_eq_of_residue [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q)
    {X : Ω → ℝ} (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) {r : ℕ} (hr : 1 ≤ r)
    (hXr : MemLp X r P) (s : Finset ℤ)
    (hs : Set.BijOn (fun j : ℤ ↦ Int.emod j q) (s : Set ℤ) (Finset.Ico 0 (q : ℤ) : Set ℤ)) :
    ∫ ω, (roundHalfUp (X ω) : ℂ) ^ r ∂P =
      (-Complex.I) ^ r *
        ∑ j ∈ s,
          iteratedDeriv r (fun t : ℝ ↦ centeredRoundingKernel q t * charFun (P.map X) t)
            (2 * Real.pi * j) := by
  rw [integral_roundHalfUp_pow_eq hq hX hr hXr]
  congr 1
  have hres := sum_periodic_of_residue
    (f := iteratedDeriv r (fun t : ℝ ↦ centeredRoundingKernel q t * charFun (P.map X) t))
    (iteratedDeriv_periodic_of_periodic fun u m ↦ by
      rw [centeredRoundingKernel_add_two_pi_mul,
        charFun_map_add_two_pi_mul_int hXr.aemeasurable hX])
    s hs 0
  simpa only [zero_add] using hres.symm

end Papers.arxiv_2504_06601

end
