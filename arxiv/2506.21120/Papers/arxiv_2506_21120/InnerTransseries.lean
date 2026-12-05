module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.SingulantRegimes
public import Papers.arxiv_2506_21120.InnerAlgebraicSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner Transseries Exponential Sectors, Leibniz ODE Derivation, and Parity Symmetry

This module formalizes the Leibniz derivation of `\eqref{eq:ODE-for-exp-sectors}`, the inner
characteristic function `F(A) = 2 (cosh A - 1)(1 + 2 μ (cosh A + 1))`, the indicial equation
`ν(ν + 1) - 6 = 0` at `A_{1,±} = ±2π i`, the recursive sector balance
`\eqref{eq:coeff-transs-exp-equation}` (for both `A_{2,±}` and `A_{1,±}` across `μ ≠ -1 / 4`),
the parity symmetry `a_ℓ^{(i,+)} = (-1)^ℓ a_ℓ^{(i,-)}` under `μ ≠ -1 / 4`, `F'(A) ≠ 0`, and
`ν + ℓ + 1 ≠ 0`, and disproofs of the source discrepancies in lines 447 and 459 of Section 4 of
Lustri, Aniceto, and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `iteratedDeriv_exp_neg_mul`, `leibniz_exp_sector_ode_sum`, `line447_leibniz_missing_two_ne`,
  `line447_printed_uncanceled_factorial_ne`: Leibniz expansion of `(c_m / (2m)!) d^{2m}(e^{-Aη} Φ)`
  with cancellation of `(2m)!` and refutation of line 447's un-canceled `(2n)!` / omitted `2`.
- `innerCharPoly`, `indicialPoly`, `indicialPoly_eq_zero_iff`,
  `iteratedDeriv_two_innerCharPoly_chi1Prime`: characteristic function `F(A)` and indicial roots
  `ν ∈ {2, -3}` at `A_{1,±} = ±2π i`.
- `expSectorPochhammer`, `innerExpSectorBalance`, `innerExpCoeffRec`,
  `innerExpCoeffRec_solves_balance`, `innerExpCoeffRec_chi2Prime_solves_balance`: exponential
  sector recurrence `\eqref{eq:coeff-transs-exp-equation}` and exact solvability at `χ'_{2,±}`
  for all `μ ≠ 0, -1 / 4`.
- `innerExpCoeffRec_parity_of_eq_neg_or_add`, `innerExpCoeffRec_chi2Prime_parity`,
  `innerExpSectorBalance_chi1Prime_parity`: parity symmetry `a_ℓ^{(i,+)} = (-1)^ℓ a_ℓ^{(i,-)}`.
- `printed_exp_sector_cubic_ne`: disproof of line 459's cubic `-3 (a₀^{(i)})³` vs
  `3 (a₀^{(0)})² a₀^{(i)}`.

## Source correspondence

- `Main_ArXiv.tex`, Section 4 (`\eqref{eq:ODE-for-exp-sectors}`–
  line 466, lines 445–466).

## Formalization notes

- In `Main_ArXiv.tex` `\eqref{eq:ODE-for-exp-sectors}` (line 447), `(2n)!` is printed in the
  numerator instead of canceling `1 / (2n)!`, and the leading factor `2` is omitted.
- In `Main_ArXiv.tex` `\eqref{eq:coeff-transs-exp-equation}` (line 459), the double sum prints
  `-3 ∑ ∑ a_{ℓ₁}^{(i)} a_{r-ℓ₁}^{(i)} a_{ℓ-2r}^{(i)}` instead of the linearized cubic product
  `-3 ∑ ∑ a_{2ℓ₁}^{(0)} a_{2(r-ℓ₁)}^{(0)} a_{ℓ-2r}^{(i)}` from `3 (Φ^{(0)})² Φ^{(i)}`.
-/

namespace Papers.arxiv_2506_21120

public section

private lemma iteratedDeriv_cexp_const_mul (j : ℕ) (c η : ℂ) :
    iteratedDeriv j (fun z : ℂ ↦ Complex.exp (c * z)) η = c ^ j * Complex.exp (c * η) := by
  induction j generalizing η with
  | zero => simp
  | succ j ih =>
    have hfun : iteratedDeriv j (fun z : ℂ ↦ Complex.exp (c * z)) =
        fun z : ℂ ↦ c ^ j * Complex.exp (c * z) := funext ih
    rw [iteratedDeriv_succ, hfun]
    have hlin : HasDerivAt (fun z : ℂ ↦ c * z) c η := by
      simpa using (hasDerivAt_id η).const_mul c
    have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z)) (c * Complex.exp (c * η)) η := by
      simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (c * η)).comp η hlin
    rw [(hd.const_mul (c ^ j)).deriv, pow_succ]
    ring

/-- Leibniz product rule for higher derivatives of `z ↦ exp(-A * z) * Φ z`
(`\eqref{eq:ODE-for-exp-sectors}`, line 447). -/
theorem iteratedDeriv_exp_neg_mul (m : ℕ) (A : ℂ) {Φ : ℂ → ℂ} {η : ℂ}
    (hΦ : ContDiffAt ℂ m Φ η) :
    iteratedDeriv m (fun z ↦ Complex.exp (-A * z) * Φ z) η =
      Complex.exp (-A * η) * ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℂ) * (-A) ^ (m - k)) * iteratedDeriv k Φ η := by
  have hexp : ContDiffAt ℂ m (fun z : ℂ ↦ Complex.exp (-A * z)) η :=
    (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hcomm : (fun z : ℂ ↦ Complex.exp (-A * z) * Φ z) =
      Φ * (fun z : ℂ ↦ Complex.exp (-A * z)) := funext fun _ ↦ mul_comm _ _
  rw [hcomm, iteratedDeriv_mul hΦ hexp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iteratedDeriv_cexp_const_mul (m - k) (-A) η]; ring

/-- Leibniz derivation of `\eqref{eq:ODE-for-exp-sectors}` (line 447): summing
`2 ∑_{m=1}^M (c_m / (2m)!) d^{2m}/dη^{2m} (e^{-Aη} Φ(η))` cancels `(2m)!` in `Nat.choose (2m) k`
against `1 / (2m)!`, leaving `(2 / k!) ∑_{m : k ≤ 2m} c_m (-A)^{2m - k} / (2m - k)!`. -/
theorem leibniz_exp_sector_ode_sum (μ : ℝ) (M : ℕ) (A : ℂ) {Φ : ℂ → ℂ} {η : ℂ}
    (hΦ : ContDiffAt ℂ (2 * M) Φ η) :
    2 * ∑ m ∈ Finset.Icc 1 M,
        ((cm μ m : ℂ) / ((2 * m).factorial : ℂ)) *
          iteratedDeriv (2 * m) (fun z ↦ Complex.exp (-A * z) * Φ z) η =
      Complex.exp (-A * η) * ∑ k ∈ Finset.range (2 * M + 1),
        (2 / (k.factorial : ℂ)) *
          (∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ k ≤ 2 * m),
            (cm μ m : ℂ) * (-A) ^ (2 * m - k) / ((2 * m - k).factorial : ℂ)) *
          iteratedDeriv k Φ η := by
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      ((cm μ m : ℂ) / ((2 * m).factorial : ℂ)) *
        iteratedDeriv (2 * m) (fun z ↦ Complex.exp (-A * z) * Φ z) η =
        Complex.exp (-A * η) * ∑ k ∈ Finset.range (2 * M + 1),
          if k ≤ 2 * m then
            ((1 / (k.factorial : ℂ)) *
              ((cm μ m : ℂ) * (-A) ^ (2 * m - k) / ((2 * m - k).factorial : ℂ))) *
              iteratedDeriv k Φ η
          else 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [iteratedDeriv_exp_neg_mul (2 * m) A
      (hΦ.of_le (by exact_mod_cast (show 2 * m ≤ 2 * M by omega)))]
    have hsum_ext : ∑ k ∈ Finset.range (2 * m + 1),
        ((2 * m).choose k : ℂ) * (-A) ^ (2 * m - k) * iteratedDeriv k Φ η =
        ∑ k ∈ Finset.range (2 * M + 1), if k ≤ 2 * m then
          ((2 * m).choose k : ℂ) * (-A) ^ (2 * m - k) * iteratedDeriv k Φ η else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega)
        fun _ _ ↦ rfl
    rw [hsum_ext, mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ≤ 2 * m
    · simp only [hk, ↓reduceIte]
      have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmk_ne : ((2 * m - k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2m_ne : ((2 * m).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hchC : ((2 * m).choose k : ℂ) * (k.factorial : ℂ) * ((2 * m - k).factorial : ℂ) =
          ((2 * m).factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
      field_simp
      linear_combination (cm μ m : ℂ) * (-A) ^ (2 * m - k) * iteratedDeriv k Φ η * hchC
    · simp [hk]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum (a := Complex.exp (-A * η)),
    Finset.sum_comm (s := Finset.Icc 1 M) (t := Finset.range (2 * M + 1)), mul_left_comm,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Disproof of omitting the leading factor `2` in `\eqref{eq:ODE-for-exp-sectors}` (line 447) at
`m = 1, k = 1` once `(2m)!` is canceled. -/
theorem line447_leibniz_missing_two_ne {μ : ℝ} (hμ : -1 / 4 < μ) {A : ℂ} (hA : A ≠ 0) :
    (cm μ 1 : ℂ) * (-A) ^ (2 * 1 - 1) /
        ((Nat.factorial 1 : ℂ) * ((2 * 1 - 1).factorial : ℂ)) ≠
      (2 / (Nat.factorial 1 : ℂ)) *
        ((cm μ 1 : ℂ) * (-A) ^ (2 * 1 - 1) / ((2 * 1 - 1).factorial : ℂ)) := by
  have h14 : (1 + 4 * (μ : ℂ)) ≠ 0 := by exact_mod_cast (show (1 + 4 * μ : ℝ) ≠ 0 by linarith)
  have hcm1 : (cm μ 1 : ℂ) = 1 + 4 * (μ : ℂ) := by exact_mod_cast cm_one μ
  rw [hcm1]; norm_num [Nat.factorial]
  intro h
  exact mul_ne_zero h14 hA (by linear_combination -h)

/-- Disproof of line 447's un-canceled `(2n)!` at `m = 2, k = 1` (`4! / (1! 3!) = 4` vs
`2 / (1! 3!) = 1 / 3` whenever `μ ≠ -1 / 16` and `A ≠ 0`). -/
theorem line447_printed_uncanceled_factorial_ne {μ : ℝ} (hμ16 : μ ≠ -1 / 16) {A : ℂ} (hA : A ≠ 0) :
    (cm μ 2 : ℂ) * (-A) ^ (2 * 2 - 1) *
        (((2 * 2).factorial : ℂ) / ((Nat.factorial 1 : ℂ) * ((2 * 2 - 1).factorial : ℂ))) ≠
      (2 / (Nat.factorial 1 : ℂ)) *
        ((cm μ 2 : ℂ) * (-A) ^ (2 * 2 - 1) / ((2 * 2 - 1).factorial : ℂ)) := by
  have h16 : (1 + 16 * (μ : ℂ)) ≠ 0 := fun h0 ↦ hμ16 <| by
    have hr : 1 + 16 * μ = 0 := Complex.ofReal_eq_zero.mp (by push_cast; exact h0)
    linarith
  have hcm2 : (cm μ 2 : ℂ) = 1 + 16 * (μ : ℂ) := by exact_mod_cast cm_two μ
  rw [hcm2]; norm_num [Nat.factorial]
  intro h
  have h0 : (1 + 16 * (μ : ℂ)) * A ^ 3 * 11 = 0 := by linear_combination -3 * h
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 3 hA)) (by norm_num : (11 : ℂ) ≠ 0) h0

/-- Characteristic function `F(A) = 2 (cosh A - 1) (1 + 2 μ (cosh A + 1))` governing the
exponential sectors of the inner transseries (line 456). -/
noncomputable def innerCharPoly (μ : ℝ) (A : ℂ) : ℂ :=
  2 * (Complex.cosh A - 1) * (1 + 2 * (μ : ℂ) * (Complex.cosh A + 1))

theorem innerCharPoly_def (μ : ℝ) (A : ℂ) :
    innerCharPoly μ A = 2 * (Complex.cosh A - 1) * (1 + 2 * (μ : ℂ) * (Complex.cosh A + 1)) := by
  rw [innerCharPoly]

/-- Indicial polynomial `ν (ν + 1) - 6` at the double roots `A_{1,±} = ±2π i` (line 464). -/
def indicialPoly (ν : ℂ) : ℂ := ν * (ν + 1) - 6

theorem indicialPoly_def (ν : ℂ) : indicialPoly ν = ν * (ν + 1) - 6 := by rw [indicialPoly]

/-- The indicial roots at `A_{1,±} = ±2π i` are `ν = 2` and `ν = -3` (line 464). -/
theorem indicialPoly_eq_zero_iff (ν : ℂ) : indicialPoly ν = 0 ↔ ν = 2 ∨ ν = -3 := by
  have hfac : indicialPoly ν = (ν - 2) * (ν + 3) := by rw [indicialPoly_def]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Identification `innerCharPoly μ A = charFn μ A` (`\eqref{e:singulanteqnnn}`, line 456). -/
theorem innerCharPoly_eq_charFn (μ : ℝ) (A : ℂ) : innerCharPoly μ A = charFn μ A :=
  (charFn_eq_factor μ A).symm

/-- Evenness `F(-A) = F(A)` of the inner characteristic function. -/
theorem innerCharPoly_neg (μ : ℝ) (A : ℂ) : innerCharPoly μ (-A) = innerCharPoly μ A := by
  simp only [innerCharPoly_def, Complex.cosh_neg]

/-- `2π i`-periodicity `F(A + 2π i) = F(A)` of the inner characteristic function. -/
theorem innerCharPoly_add_two_pi_mul_I (μ : ℝ) (A : ℂ) :
    innerCharPoly μ (A + 2 * (Real.pi : ℂ) * Complex.I) = innerCharPoly μ A := by
  have hcosh : Complex.cosh (A + 2 * (Real.pi : ℂ) * Complex.I) = Complex.cosh A := by
    rw [Complex.cosh_add, show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) *
      Complex.I by push_cast; ring, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_pi, Real.sin_two_pi]
    simp
  simp only [innerCharPoly_def, hcosh]

/-- Higher derivatives of `F` satisfy `F^{(m)}(-A) = (-1)^m F^{(m)}(A)`. -/
theorem iteratedDeriv_innerCharPoly_neg (μ : ℝ) (m : ℕ) (A : ℂ) :
    iteratedDeriv m (innerCharPoly μ) (-A) =
      (-1 : ℂ) ^ m * iteratedDeriv m (innerCharPoly μ) A := by
  have hfun : (fun z : ℂ ↦ innerCharPoly μ (-z)) = innerCharPoly μ := funext (innerCharPoly_neg μ)
  have h := iteratedDeriv_comp_neg m (innerCharPoly μ) (-A)
  rw [hfun, smul_eq_mul, neg_neg] at h; exact h

/-- Higher derivatives of `F` are `2π i`-periodic: `F^{(m)}(A + 2π i) = F^{(m)}(A)`. -/
theorem iteratedDeriv_innerCharPoly_add_two_pi_mul_I (μ : ℝ) (m : ℕ) (A : ℂ) :
    iteratedDeriv m (innerCharPoly μ) (A + 2 * (Real.pi : ℂ) * Complex.I) =
      iteratedDeriv m (innerCharPoly μ) A := by
  have hfun : (fun z : ℂ ↦ innerCharPoly μ (z + 2 * (Real.pi : ℂ) * Complex.I)) =
      innerCharPoly μ := funext (innerCharPoly_add_two_pi_mul_I μ)
  have h := congrFun (iteratedDeriv_comp_add_const m (innerCharPoly μ)
    (2 * (Real.pi : ℂ) * Complex.I)) A
  rw [hfun] at h; exact h.symm

private lemma hasDerivAt_innerCharPoly (μ : ℝ) (A : ℂ) :
    HasDerivAt (innerCharPoly μ)
      (4 * (μ : ℂ) * Complex.sinh (2 * A) + 2 * Complex.sinh A) A := by
  have hfun : innerCharPoly μ =
      fun z : ℂ ↦ 2 * (μ : ℂ) * (Complex.cosh (2 * z) - 1) + 2 * (Complex.cosh z - 1) :=
    funext fun z ↦ (innerCharPoly_eq_charFn μ z).trans (charFn_def μ z)
  rw [hfun]
  have h1 : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 A := by
    simpa using (hasDerivAt_id A).const_mul (2 : ℂ)
  have hd1 := ((Complex.hasDerivAt_cosh (2 * A)).comp A h1).sub_const 1
  have hd2 := (Complex.hasDerivAt_cosh A).sub_const 1
  convert (hd1.const_mul (2 * (μ : ℂ))).add (hd2.const_mul (2 : ℂ)) using 1
  · ext z; simp [Function.comp_apply]
  · ring

@[simp]
theorem innerCharPoly_chi1Prime (μ : ℝ) (sgn : Bool) :
    innerCharPoly μ (chi1Prime sgn) = 0 := by
  rw [innerCharPoly_eq_charFn, charFn_chi1Prime]

@[simp]
theorem deriv_innerCharPoly_chi1Prime (μ : ℝ) (sgn : Bool) :
    deriv (innerCharPoly μ) (chi1Prime sgn) = 0 := by
  have hfun : innerCharPoly μ = charFn μ := funext (innerCharPoly_eq_charFn μ)
  rw [hfun, deriv_charFn_chi1Prime]

theorem iteratedDeriv_two_innerCharPoly_chi1Prime (μ : ℝ) (sgn : Bool) :
    iteratedDeriv 2 (innerCharPoly μ) (chi1Prime sgn) = 2 * (cm μ 1 : ℂ) := by
  have hd1 : deriv (innerCharPoly μ) =
      fun z : ℂ ↦ 4 * (μ : ℂ) * Complex.sinh (2 * z) + 2 * Complex.sinh z :=
    funext fun z ↦ (hasDerivAt_innerCharPoly μ z).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have h1 : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 (chi1Prime sgn) := by
    simpa using (hasDerivAt_id (chi1Prime sgn)).const_mul (2 : ℂ)
  have hd2 := (((Complex.hasDerivAt_sinh (2 * chi1Prime sgn)).comp (chi1Prime sgn) h1).const_mul
    (4 * (μ : ℂ))).add ((Complex.hasDerivAt_sinh (chi1Prime sgn)).const_mul (2 : ℂ))
  have hderiv : deriv (fun z : ℂ ↦ 4 * (μ : ℂ) * Complex.sinh (2 * z) + 2 * Complex.sinh z)
      (chi1Prime sgn) =
      4 * (μ : ℂ) * (Complex.cosh (2 * chi1Prime sgn) * 2) + 2 * Complex.cosh (chi1Prime sgn) := by
    convert hd2.deriv using 2
    ext z; simp [Function.comp_apply]
  rw [hderiv]
  have hpi : Complex.cosh (2 * (Real.pi : ℂ) * Complex.I) = 1 ∧
      Complex.sinh (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_two_pi, Real.sin_two_pi]
    simp
  have hcs : Complex.cosh (chi1Prime sgn) = 1 ∧ Complex.sinh (chi1Prime sgn) = 0 := by
    cases sgn
    · simp [chi1Prime_false, hpi.1, hpi.2]
    · simp [chi1Prime_true, hpi.1, hpi.2]
  have hcosh2 : Complex.cosh (2 * chi1Prime sgn) = 1 := by
    rw [Complex.cosh_two_mul, hcs.1, hcs.2]; norm_num
  rw [hcs.1, hcosh2, show (cm μ 1 : ℂ) = 1 + 4 * (μ : ℂ) by exact_mod_cast cm_one μ]
  ring

/-- Polynomial Pochhammer factor `(ν + ℓ - m)_{m + 2} / (m + 2)!` appearing in the exponential
sector recurrence `\eqref{eq:coeff-transs-exp-equation}` (line 459), agreeing with
`Γ(ν + ℓ + 2) / (Γ(m + 3) Γ(ν + ℓ - m))` away from Gamma poles (including `ν = -3`). -/
noncomputable def expSectorPochhammer (ν : ℂ) (l m : ℕ) : ℂ :=
  (∏ j ∈ Finset.range (m + 2), (ν + (l : ℂ) - (m : ℂ) + (j : ℂ))) / ((m + 2).factorial : ℂ)

theorem expSectorPochhammer_def (ν : ℂ) (l m : ℕ) :
    expSectorPochhammer ν l m =
      (∏ j ∈ Finset.range (m + 2), (ν + (l : ℂ) - (m : ℂ) + (j : ℂ))) /
        ((m + 2).factorial : ℂ) := by
  rw [expSectorPochhammer]

/-- Identification of `expSectorPochhammer` with `Γ(ν + ℓ + 2) / (Γ(m + 3) Γ(ν + ℓ - m))` away
from nonpositive integer poles (`\eqref{eq:coeff-transs-exp-equation}`, line 459). -/
theorem expSectorPochhammer_eq_gamma {ν : ℂ} {l m : ℕ}
    (hnonpole : ∀ k : ℕ, ν + (l : ℂ) - (m : ℂ) ≠ -(k : ℂ)) :
    expSectorPochhammer ν l m =
      Complex.Gamma (ν + (l : ℂ) + 2) /
        (Complex.Gamma ((m : ℂ) + 3) * Complex.Gamma (ν + (l : ℂ) - (m : ℂ))) := by
  have hgamma_prod : ∀ n : ℕ,
      Complex.Gamma (ν + (l : ℂ) - (m : ℂ) + (n : ℂ)) =
        (∏ j ∈ Finset.range n, (ν + (l : ℂ) - (m : ℂ) + (j : ℂ))) *
          Complex.Gamma (ν + (l : ℂ) - (m : ℂ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 : ν + (l : ℂ) - (m : ℂ) + (n : ℂ) ≠ 0 := fun heq ↦ hnonpole n <| by
        linear_combination heq
      rw [show ν + (l : ℂ) - (m : ℂ) + ((n + 1 : ℕ) : ℂ) =
          (ν + (l : ℂ) - (m : ℂ) + (n : ℂ)) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ h0, ih, Finset.prod_range_succ]
      ring
  have hbase_nz : Complex.Gamma (ν + (l : ℂ) - (m : ℂ)) ≠ 0 := Complex.Gamma_ne_zero hnonpole
  have hm_gam : Complex.Gamma ((m : ℂ) + 3) = ((m + 2).factorial : ℂ) := by
    rw [show (m : ℂ) + 3 = ((m + 2 : ℕ) : ℂ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial]
  have hm_ne : ((m + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hspec := hgamma_prod (m + 2)
  rw [show ν + (l : ℂ) - (m : ℂ) + ((m + 2 : ℕ) : ℂ) = ν + (l : ℂ) + 2 by push_cast; ring]
    at hspec
  rw [expSectorPochhammer_def, hm_gam, hspec]
  field_simp

/-- Exact `η^{-(ℓ + 2 + ν)}` balance equation from `\eqref{eq:ODE-for-exp-sectors}` and corrected
`\eqref{eq:coeff-transs-exp-equation}` (lines 447, 459) with linearized cubic interaction
`3 (Φ^{(0)})² Φ^{(i)}`. -/
noncomputable def innerExpSectorBalance (μ : ℝ) (A ν : ℂ) (a : ℕ → ℂ) (l : ℕ) : ℂ :=
  deriv (innerCharPoly μ) A * (ν + (l : ℂ) + 1) * a (l + 1) +
    ∑ m ∈ Finset.range (l + 1),
      a (l - m) * expSectorPochhammer ν l m * iteratedDeriv (m + 2) (innerCharPoly μ) A +
    3 * ∑ r ∈ Finset.range (l / 2 + 1),
      (∑ l1 ∈ Finset.range (r + 1),
        innerAlgebraicEvenCoeff μ l1 * innerAlgebraicEvenCoeff μ (r - l1)) * a (l - 2 * r)

theorem innerExpSectorBalance_def (μ : ℝ) (A ν : ℂ) (a : ℕ → ℂ) (l : ℕ) :
    innerExpSectorBalance μ A ν a l =
      deriv (innerCharPoly μ) A * (ν + (l : ℂ) + 1) * a (l + 1) +
        ∑ m ∈ Finset.range (l + 1),
          a (l - m) * expSectorPochhammer ν l m * iteratedDeriv (m + 2) (innerCharPoly μ) A +
        3 * ∑ r ∈ Finset.range (l / 2 + 1),
          (∑ l1 ∈ Finset.range (r + 1),
            innerAlgebraicEvenCoeff μ l1 * innerAlgebraicEvenCoeff μ (r - l1)) * a (l - 2 * r) := by
  rw [innerExpSectorBalance]

private lemma innerAlgebraicEvenCoeff_zero_ne_zero {μ : ℝ} (hμ4 : μ ≠ -1 / 4) :
    innerAlgebraicEvenCoeff μ 0 ≠ 0 := by
  intro h0
  have hsq := innerAlgebraicEvenCoeff_zero_sq μ
  rw [h0, zero_pow two_ne_zero] at hsq
  have hcm1 : (cm μ 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [cm_one]; exact fun h ↦ hμ4 (by linarith))
  exact (mul_ne_zero (by norm_num) hcm1) hsq.symm

/-- At `A_{1,±} = ±2π i` and `ℓ = 0`, the exponential-sector balance reduces to
`c₁ indicialPoly ν * a₀^{(1)}` (`\eqref{eq:coeff-transs-exp-equation}`, line 464). -/
theorem innerExpSectorBalance_chi1Prime_zero (μ : ℝ) (sgn : Bool) (ν : ℂ) (a : ℕ → ℂ) :
    innerExpSectorBalance μ (chi1Prime sgn) ν a 0 = (cm μ 1 : ℂ) * indicialPoly ν * a 0 := by
  rw [innerExpSectorBalance_def, deriv_innerCharPoly_chi1Prime, zero_mul, zero_mul, zero_add]
  simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, mul_zero,
    expSectorPochhammer_def]
  rw [← sq, innerAlgebraicEvenCoeff_zero_sq μ,
    iteratedDeriv_two_innerCharPoly_chi1Prime μ sgn, indicialPoly_def]
  norm_num [Nat.factorial, Finset.prod_range_succ]
  ring

/-- For `μ ≠ -1 / 4` and `a₀ ≠ 0`, the `ℓ = 0` exponential-sector balance at `A_{1,±} = ±2π i`
holds if and only if `ν = 2` or `ν = -3` (line 464). -/
theorem innerExpSectorBalance_chi1Prime_zero_iff {μ : ℝ} (hμ : μ ≠ -1 / 4) (sgn : Bool)
    (ν : ℂ) {a : ℕ → ℂ} (ha0 : a 0 ≠ 0) :
    innerExpSectorBalance μ (chi1Prime sgn) ν a 0 = 0 ↔ ν = 2 ∨ ν = -3 := by
  rw [innerExpSectorBalance_chi1Prime_zero μ sgn ν a]
  have hcm1 : (cm μ 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [cm_one]; exact fun h0 ↦ hμ (by linarith))
  rw [mul_right_comm, mul_eq_zero, or_iff_right (mul_ne_zero hcm1 ha0)]
  exact indicialPoly_eq_zero_iff ν

/-- Disproof of the cubic term in line 459 (`\eqref{eq:coeff-transs-exp-equation}`) at `ℓ = 0`,
`a₀^{(i)} = 1`: `-3 (a₀^{(i)})³ = -3` disagrees with `3 (a₀^{(0)})² a₀^{(i)} = -6 (1 + 4 μ)`
whenever `μ ≠ -1 / 8`. -/
theorem printed_exp_sector_cubic_ne {μ : ℝ} (hμ8 : μ ≠ -1 / 8) :
    -3 * (1 : ℂ) ^ 3 ≠ 3 * (innerAlgebraicEvenCoeff μ 0) ^ 2 * 1 := by
  rw [innerAlgebraicEvenCoeff_zero_sq μ,
    show (cm μ 1 : ℂ) = 1 + 4 * (μ : ℂ) by exact_mod_cast cm_one μ]
  intro h
  apply hμ8
  have hC : 8 * (μ : ℂ) + 1 = 0 := by linear_combination h / 3
  have hR : 8 * μ + 1 = 0 := Complex.ofReal_eq_zero.mp (by push_cast; exact hC)
  linarith

/-- Same-side disproof of line 459's RHS cubic term `-3 (a₀^{(i)})³` against the true linearized
RHS `-3 (a₀^{(0)})² a₀^{(i)} = 6 (1 + 4 μ)` at `ℓ = 0, a₀^{(i)} = 1` for all `-1 / 4 < μ`. -/
theorem printed_exp_sector_rhs_cubic_ne {μ : ℝ} (hμ : -1 / 4 < μ) :
    -3 * (1 : ℂ) ^ 3 ≠ -3 * (innerAlgebraicEvenCoeff μ 0) ^ 2 * 1 := by
  rw [innerAlgebraicEvenCoeff_zero_sq μ,
    show (cm μ 1 : ℂ) = 1 + 4 * (μ : ℂ) by exact_mod_cast cm_one μ]
  intro h
  have hR : 3 + 8 * μ = 0 := Complex.ofReal_eq_zero.mp (by push_cast; linear_combination -h / 3)
  linarith

/-- Bounded recursive solver for `\eqref{eq:coeff-transs-exp-equation}` when `F'(A) ≠ 0`
(line 459, using the linearized cubic term `3 (Φ^{(0)})² Φ^{(i)}`). -/
noncomputable def innerExpCoeffRecAux (μ : ℝ) (A ν a0 : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | _ + 1, 0 => a0
  | fuel + 1, l + 1 =>
    let linSum : ℂ := ∑ m ∈ Finset.range (l + 1),
      innerExpCoeffRecAux μ A ν a0 fuel (l - m) * expSectorPochhammer ν l m *
        iteratedDeriv (m + 2) (innerCharPoly μ) A
    let cubSum : ℂ := 3 * ∑ r ∈ Finset.range (l / 2 + 1),
      (∑ l1 ∈ Finset.range (r + 1),
        innerAlgebraicEvenCoeff μ l1 * innerAlgebraicEvenCoeff μ (r - l1)) *
        innerExpCoeffRecAux μ A ν a0 fuel (l - 2 * r)
    (-(linSum + cubSum)) / (deriv (innerCharPoly μ) A * (ν + (l : ℂ) + 1))

/-- Recursive coefficient sequence `a_ℓ^{(i)}` solving `\eqref{eq:coeff-transs-exp-equation}` when
`F'(A) ≠ 0` and `ν ∉ ℤ_{< 0}` (lines 459–462). -/
noncomputable def innerExpCoeffRec (μ : ℝ) (A ν a0 : ℂ) (l : ℕ) : ℂ :=
  innerExpCoeffRecAux μ A ν a0 (l + 1) l

theorem innerExpCoeffRec_def (μ : ℝ) (A ν a0 : ℂ) (l : ℕ) :
    innerExpCoeffRec μ A ν a0 l = innerExpCoeffRecAux μ A ν a0 (l + 1) l := by
  rw [innerExpCoeffRec]

private lemma innerExpCoeffRecAux_eq_of_le (μ : ℝ) (A ν a0 : ℂ) :
    ∀ (l fuel₁ fuel₂ : ℕ), l + 1 ≤ fuel₁ → l + 1 ≤ fuel₂ →
      innerExpCoeffRecAux μ A ν a0 fuel₁ l = innerExpCoeffRecAux μ A ν a0 fuel₂ l := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro fuel₁ fuel₂ hf₁ hf₂
    rcases l with _ | k <;> rcases fuel₁ with _ | f₁ <;> rcases fuel₂ with _ | f₂
    all_goals try omega
    · simp [innerExpCoeffRecAux]
    · simp only [innerExpCoeffRecAux]
      congr 3
      · exact Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_range] at hm
          rw [ih (k - m) (by omega) f₁ f₂ (by omega) (by omega)]
      · congr 1
        exact Finset.sum_congr rfl fun r hr ↦ by
          rw [Finset.mem_range] at hr
          rw [ih (k - 2 * r) (by omega) f₁ f₂ (by omega) (by omega)]

@[simp]
theorem innerExpCoeffRec_zero (μ : ℝ) (A ν a0 : ℂ) :
    innerExpCoeffRec μ A ν a0 0 = a0 := by
  simp [innerExpCoeffRec, innerExpCoeffRecAux]

theorem innerExpCoeffRec_succ (μ : ℝ) (A ν a0 : ℂ) (l : ℕ) :
    innerExpCoeffRec μ A ν a0 (l + 1) =
      (-(∑ m ∈ Finset.range (l + 1),
          innerExpCoeffRec μ A ν a0 (l - m) * expSectorPochhammer ν l m *
            iteratedDeriv (m + 2) (innerCharPoly μ) A +
        3 * ∑ r ∈ Finset.range (l / 2 + 1),
          (∑ l1 ∈ Finset.range (r + 1),
            innerAlgebraicEvenCoeff μ l1 * innerAlgebraicEvenCoeff μ (r - l1)) *
            innerExpCoeffRec μ A ν a0 (l - 2 * r))) /
        (deriv (innerCharPoly μ) A * (ν + (l : ℂ) + 1)) := by
  rw [innerExpCoeffRec, innerExpCoeffRecAux]
  congr 3
  · exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm
      rw [innerExpCoeffRec,
        innerExpCoeffRecAux_eq_of_le μ A ν a0 (l - m) (l + 1) (l - m + 1) (by omega) le_rfl]
  · congr 1
    exact Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [innerExpCoeffRec,
        innerExpCoeffRecAux_eq_of_le μ A ν a0 (l - 2 * r) (l + 1) (l - 2 * r + 1)
          (by omega) le_rfl]

/-- Whenever `μ ≠ -1 / 4`, `F'(A) ≠ 0`, and `ν + ℓ + 1 ≠ 0`, `innerAlgebraicEvenCoeff μ 0 ≠ 0`
and `innerExpCoeffRec` solves the exact exponential sector balance equation
`\eqref{eq:coeff-transs-exp-equation}` for every `ℓ : ℕ`. -/
theorem innerExpCoeffRec_solves_balance {μ : ℝ} (hμ4 : μ ≠ -1 / 4) {A ν a0 : ℂ}
    (hF : deriv (innerCharPoly μ) A ≠ 0) (hν : ∀ l : ℕ, ν + (l : ℂ) + 1 ≠ 0) (l : ℕ) :
    innerAlgebraicEvenCoeff μ 0 ≠ 0 ∧
      innerExpSectorBalance μ A ν (innerExpCoeffRec μ A ν a0) l = 0 := by
  refine ⟨innerAlgebraicEvenCoeff_zero_ne_zero hμ4, ?_⟩
  rw [innerExpSectorBalance_def, innerExpCoeffRec_succ,
    mul_div_cancel₀ _ (mul_ne_zero hF (hν l))]
  ring

/-- For `μ ≠ 0` and `μ ≠ -1 / 4`, the recursive solver at `A_{2,±} = χ'_{2,±}` (`ν = 0`) solves
`innerExpSectorBalance` for every `ℓ : ℕ` (lines 462–463). -/
theorem innerExpCoeffRec_chi2Prime_solves_balance {μ : ℝ} (hμ0 : μ ≠ 0) (hμ4 : μ ≠ -1 / 4)
    (sgn : Bool) (a0 : ℂ) (l : ℕ) :
    innerExpSectorBalance μ (chi2Prime μ sgn) 0
      (innerExpCoeffRec μ (chi2Prime μ sgn) 0 a0) l = 0 := by
  refine (innerExpCoeffRec_solves_balance hμ4 ?_ (fun k ↦ by
    rw [zero_add, ← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) l).2
  have hfun : innerCharPoly μ = charFn μ := funext (innerCharPoly_eq_charFn μ)
  rw [hfun]
  exact deriv_charFn_chi2Prime_ne_zero hμ0 hμ4 sgn

private lemma neg_one_pow_sub_eq_mul_add_two {l m : ℕ} (hm : m ≤ l) :
    (-1 : ℂ) ^ (l - m) = (-1 : ℂ) ^ l * (-1 : ℂ) ^ (m + 2) := by
  have hsq : (-1 : ℂ) ^ (m + 2) * (-1 : ℂ) ^ (m + 2) = 1 := by
    rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨m + 2, by ring⟩
  calc
    (-1 : ℂ) ^ (l - m) = (-1 : ℂ) ^ (l - m) * ((-1 : ℂ) ^ (m + 2) * (-1 : ℂ) ^ (m + 2)) := by
      rw [hsq, mul_one]
    _ = (-1 : ℂ) ^ (l - m + (m + 2)) * (-1 : ℂ) ^ (m + 2) := by rw [← pow_add]; ring
    _ = (-1 : ℂ) ^ l * (-1 : ℂ) ^ (m + 2) := by
      rw [show l - m + (m + 2) = l + 2 by omega, pow_add]; norm_num

private lemma neg_one_pow_sub_two_mul {l r : ℕ} (hr : 2 * r ≤ l) :
    (-1 : ℂ) ^ (l - 2 * r) = (-1 : ℂ) ^ l := by
  conv_rhs => rw [show l = (l - 2 * r) + 2 * r by omega, pow_add,
    Even.neg_one_pow (even_two_mul r), mul_one]

private lemma sum_lin_parity {μ : ℝ} {Aplus Aminus ν : ℂ} {aPlus aMinus : ℕ → ℂ} {l : ℕ}
    {s : Finset ℕ} (hs : ∀ m ∈ s, m ≤ l ∧ aPlus (l - m) = (-1 : ℂ) ^ (l - m) * aMinus (l - m))
    (hderiv : ∀ m : ℕ, iteratedDeriv m (innerCharPoly μ) Aminus =
      (-1 : ℂ) ^ m * iteratedDeriv m (innerCharPoly μ) Aplus) :
    ∑ m ∈ s, aPlus (l - m) * expSectorPochhammer ν l m *
        iteratedDeriv (m + 2) (innerCharPoly μ) Aplus =
      (-1 : ℂ) ^ l * ∑ m ∈ s, aMinus (l - m) * expSectorPochhammer ν l m *
        iteratedDeriv (m + 2) (innerCharPoly μ) Aminus := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hml, ha⟩ := hs m hm
  rw [ha, neg_one_pow_sub_eq_mul_add_two hml, hderiv (m + 2)]
  ring

private lemma sum_cub_parity {μ : ℝ} {aPlus aMinus : ℕ → ℂ} {l : ℕ} {s : Finset ℕ}
    (hs : ∀ r ∈ s, 2 * r ≤ l ∧ aPlus (l - 2 * r) = (-1 : ℂ) ^ (l - 2 * r) * aMinus (l - 2 * r)) :
    3 * ∑ r ∈ s, (∑ l1 ∈ Finset.range (r + 1),
        innerAlgebraicEvenCoeff μ l1 * innerAlgebraicEvenCoeff μ (r - l1)) * aPlus (l - 2 * r) =
      (-1 : ℂ) ^ l * (3 * ∑ r ∈ s, (∑ l1 ∈ Finset.range (r + 1),
        innerAlgebraicEvenCoeff μ l1 * innerAlgebraicEvenCoeff μ (r - l1)) *
        aMinus (l - 2 * r)) := by
  rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hrl, ha⟩ := hs r hr
  rw [ha, neg_one_pow_sub_two_mul hrl]; ring

/-- General parity symmetry `a_ℓ^{(+)} = (-1)^ℓ a_ℓ^{(-)}` for the recursive exponential-sector
coefficients whenever `μ ≠ -1 / 4`, `F'(A_+) ≠ 0`, `ν + ℓ + 1 ≠ 0`, and `A_- = -A_+` or
`A_- = -A_+ + 2π i` (line 465). -/
theorem innerExpCoeffRec_parity_of_eq_neg_or_add {μ : ℝ} (hμ4 : μ ≠ -1 / 4)
    {Aplus Aminus ν a0 : ℂ} (hF : deriv (innerCharPoly μ) Aplus ≠ 0)
    (hν : ∀ l : ℕ, ν + (l : ℂ) + 1 ≠ 0)
    (hA : Aminus = -Aplus ∨ Aminus = -Aplus + 2 * (Real.pi : ℂ) * Complex.I) :
    innerAlgebraicEvenCoeff μ 0 ≠ 0 ∧
      ∀ l : ℕ, innerExpCoeffRec μ Aplus ν a0 l =
        (-1 : ℂ) ^ l * innerExpCoeffRec μ Aminus ν a0 l := by
  refine ⟨innerAlgebraicEvenCoeff_zero_ne_zero hμ4, fun l ↦ ?_⟩
  have hderiv : ∀ m : ℕ, iteratedDeriv m (innerCharPoly μ) Aminus =
      (-1 : ℂ) ^ m * iteratedDeriv m (innerCharPoly μ) Aplus := fun m ↦ by
    rcases hA with rfl | rfl
    · exact iteratedDeriv_innerCharPoly_neg μ m Aplus
    · rw [iteratedDeriv_innerCharPoly_add_two_pi_mul_I, iteratedDeriv_innerCharPoly_neg]
  have hF1 : deriv (innerCharPoly μ) Aminus = -deriv (innerCharPoly μ) Aplus := by
    simpa [iteratedDeriv_one] using hderiv 1
  induction l using Nat.strongRecOn with
  | ind l ih =>
    rcases l with _ | k
    · simp [innerExpCoeffRec_zero]
    · rw [innerExpCoeffRec_succ, innerExpCoeffRec_succ]
      have hlin := sum_lin_parity (μ := μ) (ν := ν) (l := k) (s := Finset.range (k + 1))
        (fun m hm ↦ ⟨by rw [Finset.mem_range] at hm; omega, ih (k - m) (by
          rw [Finset.mem_range] at hm; omega)⟩) hderiv
      have hcub := sum_cub_parity (μ := μ)
        (aPlus := innerExpCoeffRec μ Aplus ν a0) (aMinus := innerExpCoeffRec μ Aminus ν a0)
        (l := k) (s := Finset.range (k / 2 + 1)) (fun r hr ↦
          ⟨by rw [Finset.mem_range] at hr; omega,
            ih (k - 2 * r) (by rw [Finset.mem_range] at hr; omega)⟩)
      have hνk : ν + (k : ℂ) + 1 ≠ 0 := hν k
      rw [hlin, hcub, hF1, pow_succ]
      field_simp [hF, hνk]

/-- Exact parity symmetry `a_ℓ^{(2,+)} = (-1)^ℓ a_ℓ^{(2,-)}` for all `μ ≠ 0` and `μ ≠ -1 / 4`
(line 465). -/
theorem innerExpCoeffRec_chi2Prime_parity {μ : ℝ} (hμ0 : μ ≠ 0) (hμ4 : μ ≠ -1 / 4) (l : ℕ) :
    innerExpCoeffRec μ (chi2Prime μ true) 0 1 l =
      (-1 : ℂ) ^ l * innerExpCoeffRec μ (chi2Prime μ false) 0 1 l := by
  have hF : deriv (innerCharPoly μ) (chi2Prime μ true) ≠ 0 := by
    have hfun : innerCharPoly μ = charFn μ := funext (innerCharPoly_eq_charFn μ)
    rw [hfun]
    exact deriv_charFn_chi2Prime_ne_zero hμ0 hμ4 true
  have hν : ∀ k : ℕ, (0 : ℂ) + (k : ℂ) + 1 ≠ 0 := fun k ↦ by
    rw [zero_add, ← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  refine (innerExpCoeffRec_parity_of_eq_neg_or_add hμ4 hF hν ?_).2 l
  rcases lt_or_gt_of_ne hμ0 with hlt | hgt
  · exact Or.inl (chi2Prime_eq_neg_of_lt hlt)
  · exact Or.inr (chi2Prime_eq_neg_add_two_pi_mul_I_of_pos hgt)

private lemma innerExpSectorBalance_chi1Prime_split (μ : ℝ) (sgn : Bool)
    (a : ℕ → ℂ) (l : ℕ) :
    innerExpSectorBalance μ (chi1Prime sgn) (-3) a l =
      ((l : ℂ) * ((l : ℂ) - 5) * (cm μ 1 : ℂ)) * a l +
        ∑ m ∈ Finset.Ico 1 (l + 1),
          a (l - m) * expSectorPochhammer (-3) l m *
            iteratedDeriv (m + 2) (innerCharPoly μ) (chi1Prime sgn) +
        3 * ∑ r ∈ Finset.Ico 1 (l / 2 + 1),
          (∑ l1 ∈ Finset.range (r + 1),
            innerAlgebraicEvenCoeff μ l1 * innerAlgebraicEvenCoeff μ (r - l1)) *
            a (l - 2 * r) := by
  rw [innerExpSectorBalance_def, deriv_innerCharPoly_chi1Prime, zero_mul, zero_mul, zero_add]
  have hm0 : ∀ f : ℕ → ℂ, ∑ m ∈ Finset.range (l + 1), f m =
      f 0 + ∑ m ∈ Finset.Ico 1 (l + 1), f m := fun f ↦ by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos l)]
  have hr0 : ∀ f : ℕ → ℂ, ∑ r ∈ Finset.range (l / 2 + 1), f r =
      f 0 + ∑ r ∈ Finset.Ico 1 (l / 2 + 1), f r := fun f ↦ by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (l / 2))]
  rw [hm0, hr0]
  simp only [tsub_zero, zero_add, mul_zero, Finset.range_one, Finset.sum_singleton,
    expSectorPochhammer_def, ← sq, innerAlgebraicEvenCoeff_zero_sq μ,
    iteratedDeriv_two_innerCharPoly_chi1Prime]
  norm_num [Nat.factorial, Finset.prod_range_succ]; ring

/-- Parity symmetry `a_ℓ^{(1,+)} = (-1)^ℓ a_ℓ^{(1,-)}` for any solution of the `A_{1,±} = ±2π i`,
`ν₁ = -3` sector recurrence matching at `ℓ = 0` and at the `ℓ = 5` resonance (line 465). -/
theorem innerExpSectorBalance_chi1Prime_parity {μ : ℝ} (hμ : μ ≠ -1 / 4) {aPlus aMinus : ℕ → ℂ}
    (haPlus : ∀ l ≥ 1, innerExpSectorBalance μ (chi1Prime true) (-3) aPlus l = 0)
    (haMinus : ∀ l ≥ 1, innerExpSectorBalance μ (chi1Prime false) (-3) aMinus l = 0)
    (h0 : aPlus 0 = aMinus 0) (h5 : aPlus 5 = -aMinus 5) :
    ∀ l : ℕ, aPlus l = (-1 : ℂ) ^ l * aMinus l := by
  have hderiv : ∀ m : ℕ, iteratedDeriv m (innerCharPoly μ) (chi1Prime false) =
      (-1 : ℂ) ^ m * iteratedDeriv m (innerCharPoly μ) (chi1Prime true) := fun m ↦ by
    rw [show chi1Prime false = -chi1Prime true from chi1Prime_neg true]
    exact iteratedDeriv_innerCharPoly_neg μ m (chi1Prime true)
  have hcm1_ne : (cm μ 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [cm_one]; exact fun h0 ↦ hμ (by linarith))
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    rcases eq_or_ne l 0 with rfl | hl0
    · simpa using h0
    rcases eq_or_ne l 5 with rfl | hl5
    · simpa [show (-1 : ℂ) ^ 5 = -1 by norm_num] using h5
    have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
    have hp := haPlus l hl1; have hm := haMinus l hl1
    rw [innerExpSectorBalance_chi1Prime_split μ true aPlus l] at hp
    rw [innerExpSectorBalance_chi1Prime_split μ false aMinus l] at hm
    have htail_m := sum_lin_parity (μ := μ) (ν := -3) (l := l) (s := Finset.Ico 1 (l + 1))
      (fun m hm' ↦ ⟨by rw [Finset.mem_Ico] at hm'; omega, ih (l - m) (by
        rw [Finset.mem_Ico] at hm'; omega)⟩) hderiv
    have htail_r := sum_cub_parity (μ := μ) (aPlus := aPlus) (aMinus := aMinus) (l := l)
      (s := Finset.Ico 1 (l / 2 + 1)) (fun r hr' ↦
        ⟨by rw [Finset.mem_Ico] at hr'; omega, ih (l - 2 * r) (by
          rw [Finset.mem_Ico] at hr'; omega)⟩)
    have hdiff : ((l : ℂ) * ((l : ℂ) - 5) * (cm μ 1 : ℂ)) *
        (aPlus l - (-1 : ℂ) ^ l * aMinus l) = 0 := by
      linear_combination hp - (-1 : ℂ) ^ l * hm - htail_m - htail_r
    have hl5_ne : (l : ℂ) - 5 ≠ 0 := fun h0 ↦ hl5 <| by
      have h : (l : ℂ) = 5 := sub_eq_zero.mp h0
      exact_mod_cast h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
      (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hl0) hl5_ne) hcm1_ne))

end

end Papers.arxiv_2506_21120
