module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "Rounding of discrete variables", arXiv:2504.06601 (arXiv:2504.06601v1),
https://arxiv.org/abs/2504.06601. Original paper copyright (c) 2025 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2504_06601.CharacteristicAndMoments
public import Papers.arxiv_2504_06601.KernelCalculus

/-!
# First and Second Moments of Rounded Discrete Variables

This module formalizes the explicit first- and second-moment formulas for integer roundings of
`(1 / q)ℤ`-valued random variables (`arXiv:2504.06601v1`, Sections 5–6), together with the
ceiling mirror-symmetry formulas and a counterexample to the printed sign in `\eqref{mm2e}`.

## Main declarations

- **First moments (Section 5)**: `Papers.«arxiv-2504.06601».integral_floor_eq`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_eq_of_even`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_eq_of_odd`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_eq_of_odd_sin`,
  `Papers.«arxiv-2504.06601».integral_ceil_eq`.
- **Second moments (Section 6)**: `Papers.«arxiv-2504.06601».integral_floor_sq_eq`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_sq_eq_of_even`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_sq_eq_of_odd`,
  `Papers.«arxiv-2504.06601».integral_ceil_sq_eq`.
- **Printed `\eqref{mm2e}` erratum**: `Papers.«arxiv-2504.06601».printedEvenSecondMomentRHS`,
  `Papers.«arxiv-2504.06601».printedEvenSecondMomentRHS_def`,
  `Papers.«arxiv-2504.06601».exists_counterexample_printedEvenSecondMomentRHS`.

## Source correspondence

- `main.tex` (`arXiv:2504.06601v1`), Section 5 (`\label{Smean}`):
  Theorem `\ref{TM}` (`\eqref{t2}`, `\eqref{t2e}`, `\eqref{t2o}`) and Remark `\ref{Rsym}` for
  `⌈X⌉`.
- Section 6 (`\label{SMM}`): Theorem `\ref{TMM}` (`\eqref{mm1}`, repaired `\eqref{mm2e}`,
  `\eqref{mm2o}`) and Remark `\ref{Rsym}` for `⌈X⌉^2`.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2504_06601

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Calculus and characteristic-function derivative helpers -/

private lemma contDiff_charFun_map_of_memLp [IsProbabilityMeasure P] {X : Ω → ℝ} {r : ℕ}
    (hXr : MemLp X r P) : ContDiff ℝ r (charFun (P.map X)) :=
  contDiff_charFun ((memLp_map_measure_iff aestronglyMeasurable_id hXr.aemeasurable).mpr hXr)

private lemma deriv_charFun_map_zero [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hXi : Integrable X P) :
    deriv (charFun (P.map X)) 0 = Complex.I * ∫ ω, (X ω : ℂ) ∂P := by
  have hX1 : MemLp X 1 P := memLp_one_iff_integrable.mpr hXi
  have hXmap : MemLp id (1 : ℕ) (P.map X) := by
    simpa using (memLp_map_measure_iff aestronglyMeasurable_id hXi.aemeasurable).mpr hX1
  have hid := iteratedDeriv_charFun_zero (n := 1) hXmap
  rw [iteratedDeriv_one] at hid
  rw [hid, pow_one, integral_map hXi.aemeasurable (by fun_prop), ← integral_complex_ofReal]
  simp

private lemma iteratedDeriv_two_charFun_map_zero [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX2 : MemLp X 2 P) :
    iteratedDeriv 2 (charFun (P.map X)) 0 = -(∫ ω, (X ω : ℂ) ^ 2 ∂P) := by
  have hXmap : MemLp id (2 : ℕ) (P.map X) := by
    simpa using (memLp_map_measure_iff aestronglyMeasurable_id hX2.aemeasurable).mpr hX2
  have hid := iteratedDeriv_charFun_zero (n := 2) hXmap
  rw [hid, Complex.I_sq, integral_map hX2.aemeasurable (by fun_prop), ← integral_complex_ofReal]
  simp

private lemma deriv_mul_charFun_at {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXi : Integrable X P) (t : ℝ) :
    deriv (fun s ↦ f s * charFun (P.map X) s) t =
      deriv f t * charFun (P.map X) t + f t * deriv (charFun (P.map X)) t := by
  have hX1 : MemLp X (1 : ℕ) P := by simpa using memLp_one_iff_integrable.mpr hXi
  have hcf : Differentiable ℝ (charFun (P.map X)) :=
    (contDiff_charFun_map_of_memLp hX1).differentiable one_ne_zero
  exact deriv_fun_mul (hf t) (hcf t)

private lemma iteratedDeriv_two_mul_charFun_at {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX2 : MemLp X 2 P) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ f s * charFun (P.map X) s) t =
      f t * iteratedDeriv 2 (charFun (P.map X)) t +
        2 * deriv f t * deriv (charFun (P.map X)) t +
        iteratedDeriv 2 f t * charFun (P.map X) t := by
  have hcf : ContDiff ℝ 2 (charFun (P.map X)) := contDiff_charFun_map_of_memLp hX2
  rw [iteratedDeriv_fun_mul hf.contDiffAt hcf.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, one_mul, iteratedDeriv_zero,
    iteratedDeriv_one]

private lemma sum_range_split_Ico {q : ℕ} (hq : 1 ≤ q) (g : ℕ → ℂ) :
    ∑ j ∈ Finset.range q, g j = g 0 + ∑ j ∈ Finset.Ico 1 q, g j := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hq]

private lemma charFun_map_neg_eq {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (t : ℝ) :
    charFun (P.map (-X)) t = charFun (P.map X) (-t) := by
  rw [show -X = fun ω ↦ (-1 : ℝ) * X ω by ext ω; simp, charFun_map_mul_comp hXm, neg_one_mul]

private lemma deriv_charFun_map_neg_eq {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (t : ℝ) :
    deriv (charFun (P.map (-X))) t = -deriv (charFun (P.map X)) (-t) := by
  have hfun : charFun (P.map (-X)) = fun s ↦ charFun (P.map X) (-s) :=
    funext (charFun_map_neg_eq hXm)
  rw [hfun]
  exact deriv_comp_neg (charFun (P.map X)) t

private lemma reindex_Ico_sub {q : ℕ} (g : ℕ → ℂ) :
    ∑ j ∈ Finset.Ico 1 q, g j = ∑ j ∈ Finset.Ico 1 q, g (q - j) := by
  refine Finset.sum_bij' (fun j _ ↦ q - j) (fun j _ ↦ q - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro j hj; rw [Finset.mem_Ico] at hj; omega
  · intro j hj; rw [Finset.mem_Ico] at hj; omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Nat.sub_sub_self hj.2.le]

private lemma charFun_two_pi_sub_eq {q j : ℕ} (hj : j ≤ q)
    {X : Ω → ℝ} (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) :
    charFun (P.map X) (-(2 * Real.pi * j)) =
      charFun (P.map X) (2 * Real.pi * ((q - j : ℕ) : ℝ)) := by
  have hshift : -(2 * Real.pi * (j : ℝ)) + 2 * Real.pi * q * (1 : ℤ) =
      2 * Real.pi * ((q - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [← hshift, charFun_map_add_two_pi_mul_int hXm hX]

private lemma deriv_charFun_two_pi_sub_eq {q j : ℕ} (hj : j ≤ q)
    {X : Ω → ℝ} (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) :
    deriv (charFun (P.map X)) (-(2 * Real.pi * j)) =
      deriv (charFun (P.map X)) (2 * Real.pi * ((q - j : ℕ) : ℝ)) := by
  have hfun : (fun t : ℝ ↦ charFun (P.map X) (t + 2 * Real.pi * q * (1 : ℤ))) =
      charFun (P.map X) := funext fun t ↦ charFun_map_add_two_pi_mul_int hXm hX t 1
  have hderiv := congrArg (fun f : ℝ → ℂ ↦ deriv f (-(2 * Real.pi * (j : ℝ)))) hfun
  have hshift : -(2 * Real.pi * (j : ℝ)) + 2 * Real.pi * q * (1 : ℤ) =
      2 * Real.pi * ((q - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [deriv_comp_add_const] at hderiv
  rw [hshift] at hderiv
  exact hderiv.symm

private lemma exp_neg_two_pi_sub_eq {q j : ℕ} (hj : j ≤ q) :
    Complex.exp (-2 * Real.pi * Complex.I * ((q - j : ℕ) : ℂ) / q) =
      Complex.exp (2 * Real.pi * Complex.I * j / q) := by
  by_cases hq : q = 0
  · subst hq; simp
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [Nat.cast_sub hj]
  have harg : -2 * Real.pi * Complex.I * ((q : ℂ) - j) / q =
      2 * Real.pi * Complex.I * j / q + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hqC]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Section 5: First moments (`\refT{TM}`, `\eqref{t2}`, `\eqref{t2e}`, `\eqref{t2o}`) -/

/-- First moment of `⌊X⌋` (`\eqref{t2}` in Theorem `\ref{TM}`). -/
theorem integral_floor_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (hXi : Integrable X P) :
    ((∫ ω, (⌊X ω⌋ : ℝ) ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ∂P - 1 / 2 + 1 / (2 * q) +
        ∑ j ∈ Finset.Ico 1 q,
          (1 / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
            charFun (P.map X) (2 * Real.pi * j) := by
  have hX1 : MemLp X (1 : ℕ) P := by simpa using memLp_one_iff_integrable.mpr hXi
  have hmom := integral_floor_pow_eq hq hX (le_refl 1) hX1
  simp only [pow_one, iteratedDeriv_one] at hmom
  have hfl_int : ((∫ ω, (⌊X ω⌋ : ℝ) ∂P : ℝ) : ℂ) = ∫ ω, (⌊X ω⌋ : ℂ) ∂P := by
    rw [← integral_complex_ofReal]
    simp
  have hX_int : ((∫ ω, X ω ∂P : ℝ) : ℂ) = ∫ ω, (X ω : ℂ) ∂P := by
    rw [← integral_complex_ofReal]
  rw [hfl_int, hmom]
  have hderiv (j : ℕ) :
      deriv (fun t ↦ roundingKernel q t * charFun (P.map X) t) (2 * Real.pi * j) =
        deriv (roundingKernel q) (2 * Real.pi * j) * charFun (P.map X) (2 * Real.pi * j) +
          roundingKernel q (2 * Real.pi * j) * deriv (charFun (P.map X)) (2 * Real.pi * j) :=
    deriv_mul_charFun_at ((contDiff_roundingKernel q).differentiable one_ne_zero) hXi _
  simp_rw [hderiv]
  rw [sum_range_split_Ico hq]
  have h0 :
      deriv (roundingKernel q) (2 * Real.pi * (0 : ℕ)) * charFun (P.map X) (2 * Real.pi * (0 : ℕ)) +
        roundingKernel q (2 * Real.pi * (0 : ℕ)) *
          deriv (charFun (P.map X)) (2 * Real.pi * (0 : ℕ)) =
        -Complex.I * ((q - 1 : ℝ) / (2 * q)) + Complex.I * ∫ ω, (X ω : ℂ) ∂P := by
    have hcf0 : charFun (P.map X) 0 = 1 := by simp [charFun_zero]
    simp only [Nat.cast_zero, mul_zero, roundingKernel_zero hq, hcf0, mul_one, one_mul,
      deriv_roundingKernel_zero hq, deriv_charFun_map_zero hXi]
  have hIco :
      ∑ j ∈ Finset.Ico 1 q,
          (deriv (roundingKernel q) (2 * Real.pi * j) * charFun (P.map X) (2 * Real.pi * j) +
            roundingKernel q (2 * Real.pi * j) * deriv (charFun (P.map X)) (2 * Real.pi * j)) =
        ∑ j ∈ Finset.Ico 1 q,
          (Complex.I / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
            charFun (P.map X) (2 * Real.pi * j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [roundingKernel_two_pi_mul_eq_zero hj.1 hj.2, zero_mul, add_zero,
      deriv_roundingKernel_two_pi_mul hj.1 hj.2]
  rw [h0, hIco, mul_add, Finset.mul_sum, ← hX_int]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhead :
      (-Complex.I) * (-Complex.I * ((q - 1 : ℝ) / (2 * q)) +
        Complex.I * ((∫ ω, X ω ∂P : ℝ) : ℂ)) =
        ((∫ ω, X ω ∂P : ℝ) : ℂ) - 1 / 2 + 1 / (2 * q) := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    field_simp [hqC]
    linear_combination ((q : ℂ) - 1 - 2 * q * ((∫ ω, X ω ∂P : ℝ) : ℂ)) * hI
  rw [hhead]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma integral_roundHalfUp_eq_sum_deriv [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q)
    {X : Ω → ℝ} (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (hXi : Integrable X P) :
    ((∫ ω, (roundHalfUp (X ω) : ℝ) ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ∂P + (-Complex.I) * deriv (centeredRoundingKernel q) 0 +
        (-Complex.I) * ∑ j ∈ Finset.Ico 1 q,
          deriv (centeredRoundingKernel q) (2 * Real.pi * j) *
            charFun (P.map X) (2 * Real.pi * j) := by
  have hX1 : MemLp X (1 : ℕ) P := by simpa using memLp_one_iff_integrable.mpr hXi
  have hmom := integral_roundHalfUp_pow_eq hq hX (le_refl 1) hX1
  simp only [pow_one, iteratedDeriv_one] at hmom
  have hrnd_int : ((∫ ω, (roundHalfUp (X ω) : ℝ) ∂P : ℝ) : ℂ) =
      ∫ ω, (roundHalfUp (X ω) : ℂ) ∂P := by
    rw [← integral_complex_ofReal]; simp
  have hX_int : ((∫ ω, X ω ∂P : ℝ) : ℂ) = ∫ ω, (X ω : ℂ) ∂P := by
    rw [← integral_complex_ofReal]
  rw [hrnd_int, hmom]
  have hderiv (j : ℕ) :
      deriv (fun t ↦ centeredRoundingKernel q t * charFun (P.map X) t) (2 * Real.pi * j) =
        deriv (centeredRoundingKernel q) (2 * Real.pi * j) * charFun (P.map X) (2 * Real.pi * j) +
          centeredRoundingKernel q (2 * Real.pi * j) *
            deriv (charFun (P.map X)) (2 * Real.pi * j) :=
    deriv_mul_charFun_at ((contDiff_centeredRoundingKernel q).differentiable one_ne_zero) hXi _
  simp_rw [hderiv]
  rw [sum_range_split_Ico hq]
  have hcf0 : charFun (P.map X) 0 = 1 := by simp [charFun_zero]
  have h0 :
      deriv (centeredRoundingKernel q) (2 * Real.pi * (0 : ℕ)) *
          charFun (P.map X) (2 * Real.pi * (0 : ℕ)) +
        centeredRoundingKernel q (2 * Real.pi * (0 : ℕ)) *
          deriv (charFun (P.map X)) (2 * Real.pi * (0 : ℕ)) =
        deriv (centeredRoundingKernel q) 0 + Complex.I * ∫ ω, (X ω : ℂ) ∂P := by
    simp only [Nat.cast_zero, mul_zero, centeredRoundingKernel_zero hq, hcf0, mul_one, one_mul,
      deriv_charFun_map_zero hXi]
  have hIco :
      ∑ j ∈ Finset.Ico 1 q,
          (deriv (centeredRoundingKernel q) (2 * Real.pi * j) *
              charFun (P.map X) (2 * Real.pi * j) +
            centeredRoundingKernel q (2 * Real.pi * j) *
              deriv (charFun (P.map X)) (2 * Real.pi * j)) =
        ∑ j ∈ Finset.Ico 1 q,
          deriv (centeredRoundingKernel q) (2 * Real.pi * j) *
            charFun (P.map X) (2 * Real.pi * j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [centeredRoundingKernel_two_pi_mul_eq_zero hj.1 hj.2, zero_mul, add_zero]
  rw [h0, hIco, ← hX_int]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -((∫ ω, X ω ∂P : ℝ) : ℂ) * hI

/-- First moment of `roundHalfUp X` for even `q` (`\eqref{t2e}` in Theorem `\ref{TM}`). -/
theorem integral_roundHalfUp_eq_of_even [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q)
    (heven : Even q) {X : Ω → ℝ} (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k)
    (hXi : Integrable X P) :
    ((∫ ω, (roundHalfUp (X ω) : ℝ) ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ∂P + 1 / (2 * q) +
        ∑ j ∈ Finset.Ico 1 q,
          ((-1 : ℂ) ^ j / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
            charFun (P.map X) (2 * Real.pi * j) := by
  rw [integral_roundHalfUp_eq_sum_deriv hq hX hXi,
    deriv_centeredRoundingKernel_zero_of_even hq heven, Finset.mul_sum]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhead : (-Complex.I) * (Complex.I / (2 * q)) = (1 / (2 * q) : ℂ) := by
    field_simp [hqC]
    linear_combination -hI
  have hsum :
      ∑ j ∈ Finset.Ico 1 q,
          (-Complex.I) *
            (deriv (centeredRoundingKernel q) (2 * Real.pi * j) *
              charFun (P.map X) (2 * Real.pi * j)) =
        ∑ j ∈ Finset.Ico 1 q,
          ((-1 : ℂ) ^ j / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
            charFun (P.map X) (2 * Real.pi * j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [deriv_centeredRoundingKernel_two_pi_mul_of_even heven hj.1 hj.2]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hhead, hsum]

/-- First moment of `roundHalfUp X` for odd `q` (`\eqref{t2o}` in Theorem `\ref{TM}`). -/
theorem integral_roundHalfUp_eq_of_odd [IsProbabilityMeasure P] {q : ℕ} (hodd : Odd q)
    {X : Ω → ℝ} (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (hXi : Integrable X P) :
    ((∫ ω, (roundHalfUp (X ω) : ℝ) ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ∂P +
        ∑ j ∈ Finset.Ico 1 q,
          ((-1 : ℂ) ^ j /
            (q * (Complex.exp (Real.pi * Complex.I * j / q) -
              Complex.exp (-Real.pi * Complex.I * j / q)))) *
            charFun (P.map X) (2 * Real.pi * j) := by
  have hq : 1 ≤ q := Nat.succ_le_of_lt hodd.pos
  rw [integral_roundHalfUp_eq_sum_deriv hq hX hXi, deriv_centeredRoundingKernel_zero_of_odd hodd,
    mul_zero, add_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [deriv_centeredRoundingKernel_two_pi_mul_of_odd hodd hj.1 hj.2]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- First moment of `roundHalfUp X` for odd `q` in sine-denominator form (`\eqref{t2o}`,
`\eqref{w3o}`). -/
theorem integral_roundHalfUp_eq_of_odd_sin [IsProbabilityMeasure P] {q : ℕ} (hodd : Odd q)
    {X : Ω → ℝ} (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (hXi : Integrable X P) :
    ((∫ ω, (roundHalfUp (X ω) : ℝ) ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ∂P +
        ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j / (2 * (q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
            (-Complex.I) * charFun (P.map X) (2 * Real.pi * j) := by
  have hq : 1 ≤ q := Nat.succ_le_of_lt hodd.pos
  rw [integral_roundHalfUp_eq_sum_deriv hq hX hXi, deriv_centeredRoundingKernel_zero_of_odd hodd,
    mul_zero, add_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [deriv_centeredRoundingKernel_two_pi_mul_of_odd_sin hodd hj.1 hj.2]
  ring

/-- First moment of `⌈X⌉` (mirror symmetry `\refR{Rsym}` applied to `\eqref{t2}`). -/
theorem integral_ceil_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (hXi : Integrable X P) :
    ((∫ ω, (⌈X ω⌉ : ℝ) ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ∂P + 1 / 2 - 1 / (2 * q) -
        ∑ j ∈ Finset.Ico 1 q,
          (1 / (q * (1 - Complex.exp (2 * Real.pi * Complex.I * j / q)))) *
            charFun (P.map X) (2 * Real.pi * j) := by
  have hnegX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * (-X ω) = k := by
    filter_upwards [hX] with ω ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩
  have hceil_eq : (fun ω ↦ (⌈X ω⌉ : ℝ)) = fun ω ↦ -(⌊-X ω⌋ : ℝ) := by
    ext ω
    rw [show ⌈X ω⌉ = -⌊-X ω⌋ by rw [Int.floor_neg, neg_neg], Int.cast_neg]
  have hfl := integral_floor_eq hq hnegX hXi.neg
  have hint_ceil : ∫ ω, (⌈X ω⌉ : ℝ) ∂P = -(∫ ω, (⌊-X ω⌋ : ℝ) ∂P) := by
    rw [hceil_eq, integral_neg]
  have hint_neg : ∫ ω, (-X ω) ∂P = -(∫ ω, X ω ∂P) := integral_neg X
  rw [hint_ceil, Complex.ofReal_neg, hfl, hint_neg]
  have hneg_cf (t : ℝ) : charFun (P.map (fun ω ↦ -X ω)) t = charFun (P.map X) (-t) :=
    charFun_map_neg_eq hXi.aemeasurable t
  have hsum :
      ∑ j ∈ Finset.Ico 1 q,
          (1 / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
            charFun (P.map (fun ω ↦ -X ω)) (2 * Real.pi * j) =
        ∑ j ∈ Finset.Ico 1 q,
          (1 / (q * (1 - Complex.exp (2 * Real.pi * Complex.I * j / q)))) *
            charFun (P.map X) (2 * Real.pi * j) := by
    rw [reindex_Ico_sub (fun j ↦
      (1 / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
        charFun (P.map (fun ω ↦ -X ω)) (2 * Real.pi * j))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hsub : q - (q - j) = j := Nat.sub_sub_self hj.2.le
    rw [exp_neg_two_pi_sub_eq hj.2.le, hneg_cf,
      charFun_two_pi_sub_eq (Nat.sub_le q j) hXi.aemeasurable hX, hsub]
  rw [hsum]
  push_cast
  ring

/-! ### Section 6: Second moments (`\refT{TMM}`, `\eqref{mm1}`, repaired `\eqref{mm2e}`,
`\eqref{mm2o}`) -/

/-- Second moment of `⌊X⌋` (`\eqref{mm1}` in Theorem `\ref{TMM}`). -/
theorem integral_floor_sq_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (hX2 : MemLp X 2 P) :
    ((∫ ω, (⌊X ω⌋ : ℝ) ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ^ 2 ∂P + (2 * (q : ℂ) ^ 2 - 3 * q + 1) / (6 * q ^ 2) -
        ((q : ℂ) - 1) / q * ∫ ω, X ω ∂P -
        2 * ∑ j ∈ Finset.Ico 1 q,
          (Complex.I / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
            deriv (charFun (P.map X)) (2 * Real.pi * j) -
        ∑ j ∈ Finset.Ico 1 q,
          (1 / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q))) +
            2 * Complex.exp (-2 * Real.pi * Complex.I * j / q) /
              (q ^ 2 * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)) ^ 2)) *
            charFun (P.map X) (2 * Real.pi * j) := by
  have hXi : Integrable X P := memLp_one_iff_integrable.mp (hX2.mono_exponent one_le_two)
  have hmom := integral_floor_pow_eq hq hX one_le_two hX2
  have hfl_int : ((∫ ω, (⌊X ω⌋ : ℝ) ^ 2 ∂P : ℝ) : ℂ) = ∫ ω, (⌊X ω⌋ : ℂ) ^ 2 ∂P := by
    rw [← integral_complex_ofReal]; simp
  have hX2_int : ((∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) = ∫ ω, (X ω : ℂ) ^ 2 ∂P := by
    rw [← integral_complex_ofReal]; simp
  have hX_int : ((∫ ω, X ω ∂P : ℝ) : ℂ) = ∫ ω, (X ω : ℂ) ∂P := by
    rw [← integral_complex_ofReal]
  rw [hfl_int, hmom]
  have hderiv2 (j : ℕ) :
      iteratedDeriv 2 (fun t ↦ roundingKernel q t * charFun (P.map X) t) (2 * Real.pi * j) =
        roundingKernel q (2 * Real.pi * j) * iteratedDeriv 2 (charFun (P.map X)) (2 * Real.pi * j) +
          2 * deriv (roundingKernel q) (2 * Real.pi * j) *
            deriv (charFun (P.map X)) (2 * Real.pi * j) +
          iteratedDeriv 2 (roundingKernel q) (2 * Real.pi * j) *
            charFun (P.map X) (2 * Real.pi * j) :=
    iteratedDeriv_two_mul_charFun_at (contDiff_roundingKernel q) hX2 _
  simp_rw [hderiv2]
  rw [sum_range_split_Ico hq]
  have h0 :
      roundingKernel q (2 * Real.pi * (0 : ℕ)) *
          iteratedDeriv 2 (charFun (P.map X)) (2 * Real.pi * (0 : ℕ)) +
        2 * deriv (roundingKernel q) (2 * Real.pi * (0 : ℕ)) *
          deriv (charFun (P.map X)) (2 * Real.pi * (0 : ℕ)) +
        iteratedDeriv 2 (roundingKernel q) (2 * Real.pi * (0 : ℕ)) *
          charFun (P.map X) (2 * Real.pi * (0 : ℕ)) =
        -(∫ ω, (X ω : ℂ) ^ 2 ∂P) +
          2 * (-Complex.I * ((q - 1 : ℝ) / (2 * q))) * (Complex.I * ∫ ω, (X ω : ℂ) ∂P) -
          (2 * (q : ℂ) ^ 2 - 3 * q + 1) / (6 * q ^ 2) := by
    have hcf0 : charFun (P.map X) 0 = 1 := by simp [charFun_zero]
    simp only [Nat.cast_zero, mul_zero, roundingKernel_zero hq, hcf0, mul_one, one_mul,
      iteratedDeriv_two_charFun_map_zero hX2, deriv_roundingKernel_zero hq,
      deriv_charFun_map_zero hXi, iteratedDeriv_two_roundingKernel_zero hq]
    ring
  have hIco :
      ∑ j ∈ Finset.Ico 1 q,
          (roundingKernel q (2 * Real.pi * j) *
              iteratedDeriv 2 (charFun (P.map X)) (2 * Real.pi * j) +
            2 * deriv (roundingKernel q) (2 * Real.pi * j) *
              deriv (charFun (P.map X)) (2 * Real.pi * j) +
            iteratedDeriv 2 (roundingKernel q) (2 * Real.pi * j) *
              charFun (P.map X) (2 * Real.pi * j)) =
        2 * ∑ j ∈ Finset.Ico 1 q,
            (Complex.I / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
              deriv (charFun (P.map X)) (2 * Real.pi * j) +
          ∑ j ∈ Finset.Ico 1 q,
            (1 / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q))) +
              2 * Complex.exp (-2 * Real.pi * Complex.I * j / q) /
                (q ^ 2 * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)) ^ 2)) *
              charFun (P.map X) (2 * Real.pi * j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [roundingKernel_two_pi_mul_eq_zero hj.1 hj.2, zero_mul, zero_add,
      deriv_roundingKernel_two_pi_mul hj.1 hj.2,
      iteratedDeriv_two_roundingKernel_two_pi_mul hj.1 hj.2]
    ring
  have hnegI2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by rw [neg_sq, Complex.I_sq]
  rw [h0, hIco, hnegI2, ← hX2_int, ← hX_int]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hterm0 :
      -(2 * (-Complex.I * (((q : ℂ) - 1) / (2 * q))) * (Complex.I * ((∫ ω, X ω ∂P : ℝ) : ℂ))) =
        -((q : ℂ) - 1) / q * ((∫ ω, X ω ∂P : ℝ) : ℂ) := by
    field_simp [hqC]
    linear_combination ((q : ℂ) - 1) * ((∫ ω, X ω ∂P : ℝ) : ℂ) * hI
  push_cast
  linear_combination hterm0

/-- Second moment of `roundHalfUp X` for even `q` (repaired `\eqref{mm2e}` in Theorem `\ref{TMM}`,
using `1 - exp (-2π i j / q)` in the `φ_X'(2πj)` denominator). -/
theorem integral_roundHalfUp_sq_eq_of_even [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q)
    (heven : Even q) {X : Ω → ℝ} (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k)
    (hX2 : MemLp X 2 P) :
    ((∫ ω, (roundHalfUp (X ω) : ℝ) ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ^ 2 ∂P + 1 / 12 + 1 / (6 * (q : ℂ) ^ 2) + 1 / (q : ℂ) * ∫ ω, X ω ∂P -
        2 * ∑ j ∈ Finset.Ico 1 q,
          (Complex.I * (-1 : ℂ) ^ j / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
            deriv (charFun (P.map X)) (2 * Real.pi * j) +
        ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j / (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
            charFun (P.map X) (2 * Real.pi * j) := by
  have hXi : Integrable X P := memLp_one_iff_integrable.mp (hX2.mono_exponent one_le_two)
  have hmom := integral_roundHalfUp_pow_eq hq hX one_le_two hX2
  have hrnd_int : ((∫ ω, (roundHalfUp (X ω) : ℝ) ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, (roundHalfUp (X ω) : ℂ) ^ 2 ∂P := by
    rw [← integral_complex_ofReal]; simp
  have hX2_int : ((∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) = ∫ ω, (X ω : ℂ) ^ 2 ∂P := by
    rw [← integral_complex_ofReal]; simp
  have hX_int : ((∫ ω, X ω ∂P : ℝ) : ℂ) = ∫ ω, (X ω : ℂ) ∂P := by
    rw [← integral_complex_ofReal]
  rw [hrnd_int, hmom]
  have hderiv2 (j : ℕ) :
      iteratedDeriv 2 (fun t ↦ centeredRoundingKernel q t * charFun (P.map X) t)
          (2 * Real.pi * j) =
        centeredRoundingKernel q (2 * Real.pi * j) *
            iteratedDeriv 2 (charFun (P.map X)) (2 * Real.pi * j) +
          2 * deriv (centeredRoundingKernel q) (2 * Real.pi * j) *
            deriv (charFun (P.map X)) (2 * Real.pi * j) +
          iteratedDeriv 2 (centeredRoundingKernel q) (2 * Real.pi * j) *
            charFun (P.map X) (2 * Real.pi * j) :=
    iteratedDeriv_two_mul_charFun_at (contDiff_centeredRoundingKernel q) hX2 _
  simp_rw [hderiv2]
  rw [sum_range_split_Ico hq]
  have h0 :
      centeredRoundingKernel q (2 * Real.pi * (0 : ℕ)) *
          iteratedDeriv 2 (charFun (P.map X)) (2 * Real.pi * (0 : ℕ)) +
        2 * deriv (centeredRoundingKernel q) (2 * Real.pi * (0 : ℕ)) *
          deriv (charFun (P.map X)) (2 * Real.pi * (0 : ℕ)) +
        iteratedDeriv 2 (centeredRoundingKernel q) (2 * Real.pi * (0 : ℕ)) *
          charFun (P.map X) (2 * Real.pi * (0 : ℕ)) =
        -(∫ ω, (X ω : ℂ) ^ 2 ∂P) +
          2 * (Complex.I / (2 * q)) * (Complex.I * ∫ ω, (X ω : ℂ) ∂P) -
          ((q : ℂ) ^ 2 + 2) / (12 * q ^ 2) := by
    have hcf0 : charFun (P.map X) 0 = 1 := by simp [charFun_zero]
    simp only [Nat.cast_zero, mul_zero, centeredRoundingKernel_zero hq, hcf0, mul_one, one_mul,
      iteratedDeriv_two_charFun_map_zero hX2,
      deriv_centeredRoundingKernel_zero_of_even hq heven, deriv_charFun_map_zero hXi,
      iteratedDeriv_two_centeredRoundingKernel_zero_of_even hq heven]
    ring
  have hIco :
      ∑ j ∈ Finset.Ico 1 q,
          (centeredRoundingKernel q (2 * Real.pi * j) *
              iteratedDeriv 2 (charFun (P.map X)) (2 * Real.pi * j) +
            2 * deriv (centeredRoundingKernel q) (2 * Real.pi * j) *
              deriv (charFun (P.map X)) (2 * Real.pi * j) +
            iteratedDeriv 2 (centeredRoundingKernel q) (2 * Real.pi * j) *
              charFun (P.map X) (2 * Real.pi * j)) =
        2 * ∑ j ∈ Finset.Ico 1 q,
            (Complex.I * (-1 : ℂ) ^ j /
              (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
              deriv (charFun (P.map X)) (2 * Real.pi * j) -
          ∑ j ∈ Finset.Ico 1 q,
            (((-1 : ℝ) ^ j / (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
              charFun (P.map X) (2 * Real.pi * j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [centeredRoundingKernel_two_pi_mul_eq_zero hj.1 hj.2, zero_mul, zero_add,
      deriv_centeredRoundingKernel_two_pi_mul_of_even heven hj.1 hj.2,
      iteratedDeriv_two_centeredRoundingKernel_two_pi_mul_of_even heven hj.1 hj.2]
    have hpow :
        (((-1 : ℝ) ^ (j + 1) / (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) =
          -(((-1 : ℝ) ^ j / (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [pow_succ]
      ring
    rw [hpow]
    ring
  have hnegI2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by rw [neg_sq, Complex.I_sq]
  rw [h0, hIco, hnegI2, ← hX2_int, ← hX_int]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hterm0 :
      -(2 * (Complex.I / (2 * (q : ℂ))) * (Complex.I * ((∫ ω, X ω ∂P : ℝ) : ℂ))) =
        1 / (q : ℂ) * ((∫ ω, X ω ∂P : ℝ) : ℂ) := by
    field_simp [hqC]
    linear_combination -((∫ ω, X ω ∂P : ℝ) : ℂ) * hI
  have hconst : ((q : ℂ) ^ 2 + 2) / (12 * (q : ℂ) ^ 2) = 1 / 12 + 1 / (6 * (q : ℂ) ^ 2) := by
    field_simp [hqC]
    ring
  linear_combination hterm0 + hconst

/-- Second moment of `roundHalfUp X` for odd `q` (`\eqref{mm2o}` in Theorem `\ref{TMM}`). -/
theorem integral_roundHalfUp_sq_eq_of_odd [IsProbabilityMeasure P] {q : ℕ} (hodd : Odd q)
    {X : Ω → ℝ} (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (hX2 : MemLp X 2 P) :
    ((∫ ω, (roundHalfUp (X ω) : ℝ) ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ^ 2 ∂P + 1 / 12 - 1 / (12 * (q : ℂ) ^ 2) -
        ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
            deriv (charFun (P.map X)) (2 * Real.pi * j) +
        ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j * Real.cos (Real.pi * j / q) /
            (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
            charFun (P.map X) (2 * Real.pi * j) := by
  have hq : 1 ≤ q := Nat.succ_le_of_lt hodd.pos
  have hmom := integral_roundHalfUp_pow_eq hq hX one_le_two hX2
  have hrnd_int : ((∫ ω, (roundHalfUp (X ω) : ℝ) ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, (roundHalfUp (X ω) : ℂ) ^ 2 ∂P := by
    rw [← integral_complex_ofReal]; simp
  have hX2_int : ((∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) = ∫ ω, (X ω : ℂ) ^ 2 ∂P := by
    rw [← integral_complex_ofReal]; simp
  rw [hrnd_int, hmom]
  have hderiv2 (j : ℕ) :
      iteratedDeriv 2 (fun t ↦ centeredRoundingKernel q t * charFun (P.map X) t)
          (2 * Real.pi * j) =
        centeredRoundingKernel q (2 * Real.pi * j) *
            iteratedDeriv 2 (charFun (P.map X)) (2 * Real.pi * j) +
          2 * deriv (centeredRoundingKernel q) (2 * Real.pi * j) *
            deriv (charFun (P.map X)) (2 * Real.pi * j) +
          iteratedDeriv 2 (centeredRoundingKernel q) (2 * Real.pi * j) *
            charFun (P.map X) (2 * Real.pi * j) :=
    iteratedDeriv_two_mul_charFun_at (contDiff_centeredRoundingKernel q) hX2 _
  simp_rw [hderiv2]
  rw [sum_range_split_Ico hq]
  have h0 :
      centeredRoundingKernel q (2 * Real.pi * (0 : ℕ)) *
          iteratedDeriv 2 (charFun (P.map X)) (2 * Real.pi * (0 : ℕ)) +
        2 * deriv (centeredRoundingKernel q) (2 * Real.pi * (0 : ℕ)) *
          deriv (charFun (P.map X)) (2 * Real.pi * (0 : ℕ)) +
        iteratedDeriv 2 (centeredRoundingKernel q) (2 * Real.pi * (0 : ℕ)) *
          charFun (P.map X) (2 * Real.pi * (0 : ℕ)) =
        -(∫ ω, (X ω : ℂ) ^ 2 ∂P) - ((q : ℂ) ^ 2 - 1) / (12 * q ^ 2) := by
    have hcf0 : charFun (P.map X) 0 = 1 := by simp [charFun_zero]
    simp only [Nat.cast_zero, mul_zero, centeredRoundingKernel_zero hq, hcf0, one_mul,
      iteratedDeriv_two_charFun_map_zero hX2,
      deriv_centeredRoundingKernel_zero_of_odd hodd, zero_mul, add_zero,
      iteratedDeriv_two_centeredRoundingKernel_zero_of_odd hq hodd]
    ring
  have hIco :
      ∑ j ∈ Finset.Ico 1 q,
          (centeredRoundingKernel q (2 * Real.pi * j) *
              iteratedDeriv 2 (charFun (P.map X)) (2 * Real.pi * j) +
            2 * deriv (centeredRoundingKernel q) (2 * Real.pi * j) *
              deriv (charFun (P.map X)) (2 * Real.pi * j) +
            iteratedDeriv 2 (centeredRoundingKernel q) (2 * Real.pi * j) *
              charFun (P.map X) (2 * Real.pi * j)) =
        ∑ j ∈ Finset.Ico 1 q,
            (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
              deriv (charFun (P.map X)) (2 * Real.pi * j) -
          ∑ j ∈ Finset.Ico 1 q,
            (((-1 : ℝ) ^ j * Real.cos (Real.pi * j / q) /
              (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
              charFun (P.map X) (2 * Real.pi * j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [centeredRoundingKernel_two_pi_mul_eq_zero hj.1 hj.2, zero_mul, zero_add,
      deriv_centeredRoundingKernel_two_pi_mul_of_odd_sin hodd hj.1 hj.2,
      iteratedDeriv_two_centeredRoundingKernel_two_pi_mul_of_odd hodd hj.1 hj.2]
    have hcoeff1 :
        2 * (((-1 : ℝ) ^ j / (2 * (q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) =
          (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) := by
      push_cast
      ring
    have hcoeff2 :
        (((-1 : ℝ) ^ (j + 1) * Real.cos (Real.pi * j / q) /
            (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) =
          -(((-1 : ℝ) ^ j * Real.cos (Real.pi * j / q) /
            (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [pow_succ]
      ring
    rw [hcoeff1, hcoeff2]
    ring
  have hnegI2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by rw [neg_sq, Complex.I_sq]
  rw [h0, hIco, hnegI2, ← hX2_int]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hconst : ((q : ℂ) ^ 2 - 1) / (12 * (q : ℂ) ^ 2) = 1 / 12 - 1 / (12 * (q : ℂ) ^ 2) := by
    field_simp [hqC]
  rw [hconst]
  ring

/-- Second moment of `⌈X⌉` (mirror symmetry `\refR{Rsym}` applied to `\eqref{mm1}`). -/
theorem integral_ceil_sq_eq [IsProbabilityMeasure P] {q : ℕ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) (hX2 : MemLp X 2 P) :
    ((∫ ω, (⌈X ω⌉ : ℝ) ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ^ 2 ∂P + (2 * (q : ℂ) ^ 2 - 3 * q + 1) / (6 * q ^ 2) +
        ((q : ℂ) - 1) / q * ∫ ω, X ω ∂P +
        2 * ∑ j ∈ Finset.Ico 1 q,
          (Complex.I / (q * (1 - Complex.exp (2 * Real.pi * Complex.I * j / q)))) *
            deriv (charFun (P.map X)) (2 * Real.pi * j) -
        ∑ j ∈ Finset.Ico 1 q,
          (1 / (q * (1 - Complex.exp (2 * Real.pi * Complex.I * j / q))) +
            2 * Complex.exp (2 * Real.pi * Complex.I * j / q) /
              (q ^ 2 * (1 - Complex.exp (2 * Real.pi * Complex.I * j / q)) ^ 2)) *
            charFun (P.map X) (2 * Real.pi * j) := by
  have hnegX : ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * (-X ω) = k := by
    filter_upwards [hX] with ω ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩
  have hceil_sq_eq : (fun ω ↦ (⌈X ω⌉ : ℝ) ^ 2) = fun ω ↦ (⌊-X ω⌋ : ℝ) ^ 2 := by
    ext ω
    rw [show ⌈X ω⌉ = -⌊-X ω⌋ by rw [Int.floor_neg, neg_neg], Int.cast_neg, neg_sq]
  have hfl := integral_floor_sq_eq hq hnegX hX2.neg
  have hint_ceil : ∫ ω, (⌈X ω⌉ : ℝ) ^ 2 ∂P = ∫ ω, (⌊-X ω⌋ : ℝ) ^ 2 ∂P := by
    rw [hceil_sq_eq]
  have hint_X2 : ∫ ω, (-X ω) ^ 2 ∂P = ∫ ω, X ω ^ 2 ∂P := by
    simp_rw [neg_sq]
  have hint_neg : ∫ ω, (-X ω) ∂P = -(∫ ω, X ω ∂P) := integral_neg X
  rw [hint_ceil, hfl, hint_X2, hint_neg]
  have hneg_cf (t : ℝ) : charFun (P.map (fun ω ↦ -X ω)) t = charFun (P.map X) (-t) :=
    charFun_map_neg_eq hX2.aemeasurable t
  have hneg_dcf (t : ℝ) :
      deriv (charFun (P.map (fun ω ↦ -X ω))) t = -deriv (charFun (P.map X)) (-t) :=
    deriv_charFun_map_neg_eq hX2.aemeasurable t
  have hsum1 :
      ∑ j ∈ Finset.Ico 1 q,
          (Complex.I / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
            deriv (charFun (P.map (fun ω ↦ -X ω))) (2 * Real.pi * j) =
        -(∑ j ∈ Finset.Ico 1 q,
          (Complex.I / (q * (1 - Complex.exp (2 * Real.pi * Complex.I * j / q)))) *
            deriv (charFun (P.map X)) (2 * Real.pi * j)) := by
    rw [← Finset.sum_neg_distrib, reindex_Ico_sub (fun j ↦
      (Complex.I / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
        deriv (charFun (P.map (fun ω ↦ -X ω))) (2 * Real.pi * j))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hsub : q - (q - j) = j := Nat.sub_sub_self hj.2.le
    rw [exp_neg_two_pi_sub_eq hj.2.le, hneg_dcf,
      deriv_charFun_two_pi_sub_eq (Nat.sub_le q j) hX2.aemeasurable hX, hsub]
    ring
  have hsum2 :
      ∑ j ∈ Finset.Ico 1 q,
          (1 / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q))) +
            2 * Complex.exp (-2 * Real.pi * Complex.I * j / q) /
              (q ^ 2 * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)) ^ 2)) *
            charFun (P.map (fun ω ↦ -X ω)) (2 * Real.pi * j) =
        ∑ j ∈ Finset.Ico 1 q,
          (1 / (q * (1 - Complex.exp (2 * Real.pi * Complex.I * j / q))) +
            2 * Complex.exp (2 * Real.pi * Complex.I * j / q) /
              (q ^ 2 * (1 - Complex.exp (2 * Real.pi * Complex.I * j / q)) ^ 2)) *
            charFun (P.map X) (2 * Real.pi * j) := by
    rw [reindex_Ico_sub (fun j ↦
      (1 / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q))) +
        2 * Complex.exp (-2 * Real.pi * Complex.I * j / q) /
          (q ^ 2 * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)) ^ 2)) *
        charFun (P.map (fun ω ↦ -X ω)) (2 * Real.pi * j))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hsub : q - (q - j) = j := Nat.sub_sub_self hj.2.le
    rw [exp_neg_two_pi_sub_eq hj.2.le, hneg_cf,
      charFun_two_pi_sub_eq (Nat.sub_le q j) hX2.aemeasurable hX, hsub]
  rw [hsum1, hsum2]
  push_cast
  ring

/-! ### Source erratum counterexample for printed `\eqref{mm2e}` -/

/-- The right-hand side of `\eqref{mm2e}` as printed in `main.tex` (line 1175), with
`1 - Complex.exp (2 * Real.pi * Complex.I * j / q)` in the denominator of the `deriv charFun`
sum instead of `1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)`. -/
noncomputable def printedEvenSecondMomentRHS (P : Measure Ω) (q : ℕ) (X : Ω → ℝ) : ℂ :=
  ∫ ω, X ω ^ 2 ∂P + 1 / 12 + 1 / (6 * (q : ℂ) ^ 2) + 1 / (q : ℂ) * ∫ ω, X ω ∂P -
    2 * ∑ j ∈ Finset.Ico 1 q,
      (Complex.I * (-1 : ℂ) ^ j / (q * (1 - Complex.exp (2 * Real.pi * Complex.I * j / q)))) *
        deriv (charFun (P.map X)) (2 * Real.pi * j) +
    ∑ j ∈ Finset.Ico 1 q,
      (((-1 : ℝ) ^ j / (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
        charFun (P.map X) (2 * Real.pi * j)

/-- Definitional unfolding lemma for `printedEvenSecondMomentRHS`. -/
theorem printedEvenSecondMomentRHS_def (P : Measure Ω) (q : ℕ) (X : Ω → ℝ) :
    printedEvenSecondMomentRHS P q X =
      ∫ ω, X ω ^ 2 ∂P + 1 / 12 + 1 / (6 * (q : ℂ) ^ 2) + 1 / (q : ℂ) * ∫ ω, X ω ∂P -
        2 * ∑ j ∈ Finset.Ico 1 q,
          (Complex.I * (-1 : ℂ) ^ j / (q * (1 - Complex.exp (2 * Real.pi * Complex.I * j / q)))) *
            deriv (charFun (P.map X)) (2 * Real.pi * j) +
        ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j / (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
            charFun (P.map X) (2 * Real.pi * j) :=
  (rfl)

private noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  simp only [boolUniformMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma isFiniteMeasure_half_dirac (b : Bool) :
    IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_lt_top.mpr (by positivity)

private lemma charFun_boolUniformMeasure_map (X : Bool → ℝ) (t : ℝ) :
    charFun (boolUniformMeasure.map X) t =
      (Complex.exp ((t : ℂ) * (X true : ℂ) * Complex.I) +
        Complex.exp ((t : ℂ) * (X false : ℂ) * Complex.I)) / 2 := by
  have hXm : Measurable X := measurable_of_finite X
  have hf1 := isFiniteMeasure_half_dirac true
  have hf2 := isFiniteMeasure_half_dirac false
  have h1 : Integrable (fun b ↦ Complex.exp ((t : ℂ) * (X b : ℂ) * Complex.I))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    Integrable.of_finite
  have h2 : Integrable (fun b ↦ Complex.exp ((t : ℂ) * (X b : ℂ) * Complex.I))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    Integrable.of_finite
  rw [charFun_apply_real, integral_map hXm.aemeasurable (by fun_prop), boolUniformMeasure,
    integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ (by fun_prop), integral_dirac' _ _ (by fun_prop)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private lemma deriv_charFun_boolUniformMeasure_map (X : Bool → ℝ) (t : ℝ) :
    deriv (charFun (boolUniformMeasure.map X)) t =
      ((X true : ℂ) * Complex.I * Complex.exp ((t : ℂ) * (X true : ℂ) * Complex.I) +
        (X false : ℂ) * Complex.I * Complex.exp ((t : ℂ) * (X false : ℂ) * Complex.I)) / 2 := by
  have hfun : charFun (boolUniformMeasure.map X) = fun s : ℝ ↦
      (Complex.exp (((X true : ℂ) * Complex.I) * (s : ℂ)) +
        Complex.exp (((X false : ℂ) * Complex.I) * (s : ℂ))) / 2 := by
    ext s
    rw [charFun_boolUniformMeasure_map]
    ring_nf
  rw [hfun]
  have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (((X true : ℂ) * Complex.I) * (s : ℂ)))
      (((X true : ℂ) * Complex.I) * Complex.exp (((X true : ℂ) * Complex.I) * (t : ℂ))) t := by
    simpa [mul_comm] using
      (((hasDerivAt_id t).ofReal_comp.const_mul ((X true : ℂ) * Complex.I)).cexp)
  have hd2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (((X false : ℂ) * Complex.I) * (s : ℂ)))
      (((X false : ℂ) * Complex.I) * Complex.exp (((X false : ℂ) * Complex.I) * (t : ℂ))) t := by
    simpa [mul_comm] using
      (((hasDerivAt_id t).ofReal_comp.const_mul ((X false : ℂ) * Complex.I)).cexp)
  have hd := (hd1.add hd2).div_const (2 : ℂ)
  change deriv (fun x : ℝ ↦
    ((fun s : ℝ ↦ Complex.exp (((X true : ℂ) * Complex.I) * (s : ℂ))) +
      (fun s : ℝ ↦ Complex.exp (((X false : ℂ) * Complex.I) * (s : ℂ)))) x / 2) t = _
  rw [hd.deriv]
  ring_nf

/-- Counterexample refuting the printed sign in `\eqref{mm2e}` (`main.tex` line 1175): for `q = 4`
and `X` uniform on `{-1/4, 1/4}`, `E[(roundHalfUp X)^2] ≠ printedEvenSecondMomentRHS P 4 X`. -/
theorem exists_counterexample_printedEvenSecondMomentRHS :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (q : ℕ) (X : Ω → ℝ),
      1 ≤ q ∧ Even q ∧ (∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * X ω = k) ∧ MemLp X 2 P ∧
        ((∫ ω, (roundHalfUp (X ω) : ℝ) ^ 2 ∂P : ℝ) : ℂ) ≠ printedEvenSecondMomentRHS P q X := by
  let X : Bool → ℝ := fun b ↦ if b then 1 / 4 else -(1 / 4)
  have hprob := isProbabilityMeasure_boolUniformMeasure
  have hX : ∀ᵐ b ∂boolUniformMeasure, ∃ k : ℤ, ((4 : ℕ) : ℝ) * X b = k :=
    ae_of_all _ fun b ↦ by cases b <;> [exact ⟨-1, by simp [X]⟩; exact ⟨1, by simp [X]⟩]
  have hX2 : MemLp X 2 boolUniformMeasure :=
    MemLp.of_bound (measurable_of_finite X).aestronglyMeasurable (1 / 4)
      (ae_of_all _ fun b ↦ by cases b <;> simp [X])
  refine ⟨Bool, inferInstance, boolUniformMeasure, hprob, 4, X, by decide, ⟨2, rfl⟩, hX, hX2, ?_⟩
  have hrep := integral_roundHalfUp_sq_eq_of_even (P := boolUniformMeasure) (q := 4)
    (by decide) ⟨2, rfl⟩ hX hX2
  intro hbad
  have heq := hrep.symm.trans hbad
  rw [printedEvenSecondMomentRHS_def] at heq
  have hsub :
      2 * ∑ j ∈ Finset.Ico (1 : ℕ) 4,
          (Complex.I * (-1 : ℂ) ^ j /
            ((4 : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / (4 : ℂ))))) *
            deriv (charFun (boolUniformMeasure.map X)) (2 * Real.pi * (j : ℝ)) =
        2 * ∑ j ∈ Finset.Ico (1 : ℕ) 4,
          (Complex.I * (-1 : ℂ) ^ j /
            ((4 : ℂ) * (1 - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (4 : ℂ))))) *
            deriv (charFun (boolUniformMeasure.map X)) (2 * Real.pi * (j : ℝ)) := by
    simp only [Nat.cast_ofNat] at heq
    linear_combination -heq
  have hdiff :
      (∑ j ∈ Finset.Ico (1 : ℕ) 4,
          (Complex.I * (-1 : ℂ) ^ j /
            ((4 : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / (4 : ℂ))))) *
            deriv (charFun (boolUniformMeasure.map X)) (2 * Real.pi * (j : ℝ))) -
        (∑ j ∈ Finset.Ico (1 : ℕ) 4,
          (Complex.I * (-1 : ℂ) ^ j /
            ((4 : ℂ) * (1 - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (4 : ℂ))))) *
            deriv (charFun (boolUniformMeasure.map X)) (2 * Real.pi * (j : ℝ))) = 0 :=
    sub_eq_zero.mpr (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hsub)
  have h1 : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
    rw [show (Real.pi * Complex.I / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have h1n : Complex.exp (-(Real.pi * Complex.I / 2)) = -Complex.I := by
    rw [Complex.exp_neg, h1, Complex.inv_I]
  have h2 : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  have h3 : Complex.exp (3 * Real.pi * Complex.I / 2) = -Complex.I := by
    rw [show (3 * Real.pi * Complex.I / 2 : ℂ) = Real.pi * Complex.I + Real.pi * Complex.I / 2 by
        ring, Complex.exp_add, h2, h1]
    ring
  have h3n : Complex.exp (-(3 * Real.pi * Complex.I / 2)) = Complex.I := by
    rw [Complex.exp_neg, h3, inv_neg, Complex.inv_I, neg_neg]
  have hd1 : deriv (charFun (boolUniformMeasure.map X)) (2 * Real.pi) = -(1 / 4 : ℂ) := by
    rw [deriv_charFun_boolUniformMeasure_map]
    simp only [X, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
    rw [show ((2 * Real.pi : ℝ) : ℂ) * (1 / 4 : ℂ) * Complex.I = Real.pi * Complex.I / 2 by
        push_cast; ring,
      show ((2 * Real.pi : ℝ) : ℂ) * (-(1 / 4 : ℂ)) * Complex.I = -(Real.pi * Complex.I / 2) by
        push_cast; ring, h1, h1n]
    ring_nf; rw [Complex.I_sq]; ring
  have hd2 : deriv (charFun (boolUniformMeasure.map X)) (2 * Real.pi * 2) = 0 := by
    rw [deriv_charFun_boolUniformMeasure_map]
    simp only [X, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
    rw [show ((2 * Real.pi * 2 : ℝ) : ℂ) * (1 / 4 : ℂ) * Complex.I = Real.pi * Complex.I by
        push_cast; ring,
      show ((2 * Real.pi * 2 : ℝ) : ℂ) * (-(1 / 4 : ℂ)) * Complex.I = -(Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, h2]
    norm_num
  have hd3 : deriv (charFun (boolUniformMeasure.map X)) (2 * Real.pi * 3) = 1 / 4 := by
    rw [deriv_charFun_boolUniformMeasure_map]
    simp only [X, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
    rw [show ((2 * Real.pi * 3 : ℝ) : ℂ) * (1 / 4 : ℂ) * Complex.I =
        3 * Real.pi * Complex.I / 2 by push_cast; ring,
      show ((2 * Real.pi * 3 : ℝ) : ℂ) * (-(1 / 4 : ℂ)) * Complex.I =
        -(3 * Real.pi * Complex.I / 2) by push_cast; ring, h3, h3n]
    ring_nf; rw [Complex.I_sq]; ring
  have hIco_expand : Finset.Ico 1 4 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIco_expand] at hdiff
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat, pow_one, mul_one,
    hd1, hd2, hd3] at hdiff
  rw [show Complex.exp (-2 * Real.pi * Complex.I / 4) = -Complex.I by
      rw [show (-2 * Real.pi * Complex.I / 4 : ℂ) = -(Real.pi * Complex.I / 2) by ring, h1n],
    show Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I by
      rw [show (2 * Real.pi * Complex.I / 4 : ℂ) = Real.pi * Complex.I / 2 by ring, h1],
    show Complex.exp (-2 * Real.pi * Complex.I * 3 / 4) = Complex.I by
      rw [show (-2 * Real.pi * Complex.I * 3 / 4 : ℂ) = -(3 * Real.pi * Complex.I / 2) by ring,
        h3n],
    show Complex.exp (2 * Real.pi * Complex.I * 3 / 4) = -Complex.I by
      rw [show (2 * Real.pi * Complex.I * 3 / 4 : ℂ) = 3 * Real.pi * Complex.I / 2 by ring, h3]]
    at hdiff
  simp only [mul_zero, zero_add, sub_neg_eq_add] at hdiff
  have h1pI : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; norm_num at this
  have h1mI : (1 - Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; norm_num at this
  have hdiff' : (1 / 8 : ℂ) = 0 := by
    rw [← hdiff]
    field_simp [h1pI, h1mI]
    ring_nf
    rw [Complex.I_sq]
    ring
  norm_num at hdiff'

end Papers.arxiv_2504_06601

end
