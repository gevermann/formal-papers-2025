module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Villa-Morales, Manuel Ramírez-Aranda,
   "An Application of Fractional Calculus to Column Theory", arXiv:2507.00021 (v1),
   https://arxiv.org/abs/2507.00021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00021.CaputoPowerSeries

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Fractional Buckling Initial Value Problem and Series Solution

Formalizes the Euler–Caputo column buckling differential equation from Section 1
and the series solution theorem (`Theorem 3.1`, eqs.
`\label{fDEq1}`–`\label{solFDE}`) of José Villa-Morales and Manuel Ramírez-Aranda,
*An Application of Fractional Calculus to Column Theory* (`arXiv:2507.00021v1`):

1. **Term-by-term differentiation and Caputo integral-series interchange**: defines the series
   summands `solTerm`, their first derivatives `solTermDeriv`, and their second derivatives
   `solTermSecondDeriv`, establishes uniform factorial bounds on bounded intervals `Ioo (-R) R`,
   differentiates `bucklingSol` twice term by term on $\mathbb{R}$, and evaluates the left-sided
   Riemann–Liouville fractional integral of order $1 - \alpha$ on each second-derivative summand.
2. **Initial value problem solution (`Theorem 3.1`)**: proves `bucklingSol_is_ivp_solution`,
   showing that for $\alpha \in (0, 1]$ and $\lambda, b_1 \in \mathbb{R}$, the series defining
   `bucklingSol α lam b₁ x` converges absolutely on $\mathbb{R}$, satisfies $y(0) = 0$ and
   $y'(0) = b_1$, and solves $(D_{0+}^{1+\alpha} y)(x) = -\lambda x^{1-\alpha} y(x)$ for all
   $x > 0$.
3. **Physical Euler–Caputo column equation (`Section 1`)**: proves `bucklingEq_iff_ivp` and
   `bucklingSol_satisfies_bucklingEq`, connecting
   $EI \left(\frac{\Gamma(2 - \alpha)}{x^{1 - \alpha}} D_{0+}^{1+\alpha} y(x)\right) = -P y(x)$
   directly to the normalized initial value problem and `bucklingSol`.

## Main declarations

- `Papers.arxiv_2507_00021.bucklingSol_is_ivp_solution`: verification that `bucklingSol`
  converges absolutely and solves the Caputo fractional buckling initial value problem
  (`Theorem 3.1`).
- `Papers.arxiv_2507_00021.bucklingEq_iff_ivp`: equivalence between the physical Euler–Caputo
  buckling equation and the normalized fractional differential equation with parameter
  `bucklingParam E I P α`.
- `Papers.arxiv_2507_00021.bucklingSol_satisfies_bucklingEq`: verification that `bucklingSol`
  with parameter `bucklingParam E I P α` solves the physical Euler–Caputo buckling equation.

## Source correspondence

- `Vigas2_v2.tex` Section 1 (eq. `\label{Cde}`): `bucklingEq_iff_ivp`,
  `bucklingSol_satisfies_bucklingEq`.
- `Vigas2_v2.tex` Section 3 (`\label{SecAEx}`, Theorem `\label{Th1}`, eqs. `\label{fDEq1}`):
  `bucklingSol_is_ivp_solution`.

-/

@[expose] public section

namespace Papers.arxiv_2507_00021

open Filter MeasureTheory Set
open scoped Topology

/-! ### Term-by-Term Differentiation and Caputo Kernel Evaluation -/

private noncomputable def solTerm (α lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * lam ^ (k + 1) * x ^ (2 * (k + 1) + 1)

private noncomputable def solTermDeriv (α lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * lam ^ (k + 1) *
    ((2 * (k + 1) + 1 : ℕ) : ℝ) * x ^ (2 * (k + 1))

private noncomputable def solTermSecondDeriv (α lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * lam ^ (k + 1) *
    ((2 * (k + 1) + 1 : ℕ) : ℝ) * ((2 * (k + 1) : ℕ) : ℝ) * x ^ (2 * k + 1)

private lemma hasDerivAt_solTerm (α lam : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (solTerm α lam k) (solTermDeriv α lam k x) x := by
  have hpow := (hasDerivAt_pow (2 * (k + 1) + 1) x).const_mul
    ((-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * lam ^ (k + 1))
  refine hpow.congr_deriv ?_
  have hsub : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
  rw [hsub]
  dsimp only [solTermDeriv]
  ring

private lemma hasDerivAt_solTermDeriv (α lam : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (solTermDeriv α lam k) (solTermSecondDeriv α lam k x) x := by
  have hpow := (hasDerivAt_pow (2 * (k + 1)) x).const_mul
    ((-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * lam ^ (k + 1) *
      ((2 * (k + 1) + 1 : ℕ) : ℝ))
  refine hpow.congr_deriv ?_
  have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hsub]
  dsimp only [solTermSecondDeriv]
  ring

private lemma summable_solTerm_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k : ℕ, ∀ x ∈ Ioo (-R) R, ‖solTerm α lam k x‖ ≤ u k := by
  refine ⟨fun k ↦ (|lam| * R ^ 3) * ((|lam| * R ^ 2) ^ k / (k.factorial : ℝ)),
    Summable.mul_left (|lam| * R ^ 3) (Real.summable_pow_div_factorial (|lam| * R ^ 2)),
    fun k x hx ↦ ?_⟩
  have hxR : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  have hR : 0 ≤ R := (abs_nonneg x).trans hxR
  have ha_pos : 0 < seriesCoeff α (k + 1) := seriesCoeff_pos (by linarith) (k + 1)
  have hfac_le : ((k + 1).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))
      (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k)))
  have hpow_le : |x| ^ (2 * (k + 1) + 1) ≤ R ^ (2 * (k + 1) + 1) :=
    pow_le_pow_left₀ (abs_nonneg x) hxR _
  have hnorm : ‖solTerm α lam k x‖ =
      seriesCoeff α (k + 1) * |lam| ^ (k + 1) * |x| ^ (2 * (k + 1) + 1) := by
    dsimp only [solTerm]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg (1 : ℝ), abs_one,
      one_pow, one_mul, abs_of_pos ha_pos, abs_pow, abs_pow]
  rw [hnorm]
  calc seriesCoeff α (k + 1) * |lam| ^ (k + 1) * |x| ^ (2 * (k + 1) + 1)
      ≤ ((k + 1).factorial : ℝ)⁻¹ * |lam| ^ (k + 1) * R ^ (2 * (k + 1) + 1) := by
        gcongr
        exact seriesCoeff_le_inv_factorial hα0 hα1 (k + 1)
    _ ≤ (k.factorial : ℝ)⁻¹ * |lam| ^ (k + 1) * R ^ (2 * (k + 1) + 1) := by
        gcongr
    _ = (|lam| * R ^ 3) * ((|lam| * R ^ 2) ^ k / (k.factorial : ℝ)) := by
        rw [pow_succ _ k, pow_add R (2 * (k + 1)) 1, pow_one, mul_pow, pow_mul R 2 (k + 1),
          pow_succ (R ^ 2) k]
        ring

private lemma summable_solTermDeriv_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k : ℕ, ∀ x ∈ Ioo (-R) R, ‖solTermDeriv α lam k x‖ ≤ u k := by
  refine ⟨fun k ↦ (3 * |lam| * R ^ 2) * ((|lam| * R ^ 2) ^ k / (k.factorial : ℝ)),
    Summable.mul_left (3 * |lam| * R ^ 2) (Real.summable_pow_div_factorial (|lam| * R ^ 2)),
    fun k x hx ↦ ?_⟩
  have hxR : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  have hR : 0 ≤ R := (abs_nonneg x).trans hxR
  have ha_pos : 0 < seriesCoeff α (k + 1) := seriesCoeff_pos (by linarith) (k + 1)
  have hpow_le : |x| ^ (2 * (k + 1)) ≤ R ^ (2 * (k + 1)) :=
    pow_le_pow_left₀ (abs_nonneg x) hxR _
  have hnorm : ‖solTermDeriv α lam k x‖ =
      seriesCoeff α (k + 1) * |lam| ^ (k + 1) *
        ((2 * (k + 1) + 1 : ℕ) : ℝ) * |x| ^ (2 * (k + 1)) := by
    dsimp only [solTermDeriv]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg (1 : ℝ),
      abs_one, one_pow, one_mul, abs_of_pos ha_pos, abs_pow, Nat.abs_cast, abs_pow]
  have hcoeff_le : ((k + 1).factorial : ℝ)⁻¹ * ((2 * (k + 1) + 1 : ℕ) : ℝ) ≤
      3 * (k.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    push_cast
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hlin : 2 * ((k : ℝ) + 1) + 1 ≤ 3 * ((k : ℝ) + 1) := by linarith
    calc (((k : ℝ) + 1)⁻¹ * (k.factorial : ℝ)⁻¹) * (2 * ((k : ℝ) + 1) + 1)
        = (k.factorial : ℝ)⁻¹ * ((2 * ((k : ℝ) + 1) + 1) / ((k : ℝ) + 1)) := by ring
      _ ≤ (k.factorial : ℝ)⁻¹ * 3 := by
          gcongr
          rw [div_le_iff₀ hk1]
          exact hlin
      _ = 3 * (k.factorial : ℝ)⁻¹ := by ring
  rw [hnorm]
  calc seriesCoeff α (k + 1) * |lam| ^ (k + 1) *
        ((2 * (k + 1) + 1 : ℕ) : ℝ) * |x| ^ (2 * (k + 1))
      ≤ ((k + 1).factorial : ℝ)⁻¹ * |lam| ^ (k + 1) *
          ((2 * (k + 1) + 1 : ℕ) : ℝ) * R ^ (2 * (k + 1)) := by
        gcongr
        exact seriesCoeff_le_inv_factorial hα0 hα1 (k + 1)
    _ = (((k + 1).factorial : ℝ)⁻¹ * ((2 * (k + 1) + 1 : ℕ) : ℝ)) *
          (|lam| ^ (k + 1) * R ^ (2 * (k + 1))) := by ring
    _ ≤ (3 * (k.factorial : ℝ)⁻¹) * (|lam| ^ (k + 1) * R ^ (2 * (k + 1))) := by
        gcongr
    _ = (3 * |lam| * R ^ 2) * ((|lam| * R ^ 2) ^ k / (k.factorial : ℝ)) := by
        rw [pow_succ _ k, mul_pow, pow_mul R 2 (k + 1), pow_succ (R ^ 2) k]
        ring

private lemma summable_solTermSecondDeriv_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (lam R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ k : ℕ, ∀ x ∈ Ioo (-R) R, ‖solTermSecondDeriv α lam k x‖ ≤ u k := by
  have htwo_pow : ∀ k : ℕ, ((2 * (k + 1) + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      push_cast at ih ⊢
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
  refine ⟨fun k ↦ (6 * |lam| * R) * ((2 * |lam| * R ^ 2) ^ k / (k.factorial : ℝ)),
    Summable.mul_left (6 * |lam| * R) (Real.summable_pow_div_factorial (2 * |lam| * R ^ 2)),
    fun k x hx ↦ ?_⟩
  have hxR : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  have hR : 0 ≤ R := (abs_nonneg x).trans hxR
  have ha_pos : 0 < seriesCoeff α (k + 1) := seriesCoeff_pos (by linarith) (k + 1)
  have hpow_le : |x| ^ (2 * k + 1) ≤ R ^ (2 * k + 1) :=
    pow_le_pow_left₀ (abs_nonneg x) hxR _
  have hnorm : ‖solTermSecondDeriv α lam k x‖ =
      seriesCoeff α (k + 1) * |lam| ^ (k + 1) * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
        ((2 * (k + 1) : ℕ) : ℝ) * |x| ^ (2 * k + 1) := by
    dsimp only [solTermSecondDeriv]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_neg (1 : ℝ), abs_one, one_pow, one_mul, abs_of_pos ha_pos, abs_pow,
      Nat.abs_cast, Nat.abs_cast, abs_pow]
  have hcoeff_eq : ((k + 1).factorial : ℝ)⁻¹ * ((2 * (k + 1) : ℕ) : ℝ) =
      2 * (k.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
  rw [hnorm]
  calc seriesCoeff α (k + 1) * |lam| ^ (k + 1) * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
        ((2 * (k + 1) : ℕ) : ℝ) * |x| ^ (2 * k + 1)
      ≤ ((k + 1).factorial : ℝ)⁻¹ * |lam| ^ (k + 1) * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
          ((2 * (k + 1) : ℕ) : ℝ) * R ^ (2 * k + 1) := by
        gcongr
        exact seriesCoeff_le_inv_factorial hα0 hα1 (k + 1)
    _ = (((k + 1).factorial : ℝ)⁻¹ * ((2 * (k + 1) : ℕ) : ℝ)) *
          ((2 * (k + 1) + 1 : ℕ) : ℝ) * (|lam| ^ (k + 1) * R ^ (2 * k + 1)) := by ring
    _ = (2 * (k.factorial : ℝ)⁻¹) * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
          (|lam| ^ (k + 1) * R ^ (2 * k + 1)) := by rw [hcoeff_eq]
    _ ≤ (2 * (k.factorial : ℝ)⁻¹) * (3 * (2 : ℝ) ^ k) *
          (|lam| ^ (k + 1) * R ^ (2 * k + 1)) := by
        gcongr
        exact htwo_pow k
    _ = (6 * |lam| * R) * ((2 * |lam| * R ^ 2) ^ k / (k.factorial : ℝ)) := by
        rw [pow_succ _ k, pow_add R (2 * k) 1, pow_one, mul_pow, mul_pow, ← pow_mul]
        ring

private lemma hasDerivAt_bucklingSol {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam b₁ x : ℝ) :
    HasDerivAt (bucklingSol α lam b₁) (b₁ * (1 + ∑' k : ℕ, solTermDeriv α lam k x)) x := by
  let R : ℝ := |x| + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨u, hu, hbound⟩ := summable_solTermDeriv_bound hα0 hα1 lam R
  have hx_mem : x ∈ Ioo (-R) R :=
    ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR_pos⟩
  have h0_sum : Summable fun k : ℕ ↦ solTerm α lam k 0 := by
    have hzero : (fun k : ℕ ↦ solTerm α lam k 0) = fun _ ↦ 0 := by
      ext k
      dsimp only [solTerm]
      rw [zero_pow (by omega), mul_zero]
    rw [hzero]
    exact summable_zero
  have htsum : HasDerivAt (fun z ↦ ∑' k : ℕ, solTerm α lam k z)
      (∑' k : ℕ, solTermDeriv α lam k x) x :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
      (fun k y _ ↦ hasDerivAt_solTerm α lam k y) hbound h0_mem h0_sum hx_mem
  have hfull : HasDerivAt (fun z ↦ b₁ * (z + ∑' k : ℕ, solTerm α lam k z))
      (b₁ * (1 + ∑' k : ℕ, solTermDeriv α lam k x)) x :=
    ((hasDerivAt_id' x).add htsum).const_mul b₁
  exact hfull

private lemma iteratedDeriv_two_bucklingSol {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (lam b₁ x : ℝ) :
    iteratedDeriv 2 (bucklingSol α lam b₁) x = b₁ * ∑' k : ℕ, solTermSecondDeriv α lam k x := by
  have hderiv1 : deriv (bucklingSol α lam b₁) =
      fun z ↦ b₁ * (1 + ∑' k : ℕ, solTermDeriv α lam k z) := by
    ext z
    exact (hasDerivAt_bucklingSol hα0 hα1 lam b₁ z).deriv
  let R : ℝ := |x| + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨u, hu, hbound⟩ := summable_solTermSecondDeriv_bound hα0 hα1 lam R
  have hx_mem : x ∈ Ioo (-R) R :=
    ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR_pos⟩
  have h0_sum : Summable fun k : ℕ ↦ solTermDeriv α lam k 0 := by
    have hzero : (fun k : ℕ ↦ solTermDeriv α lam k 0) = fun _ ↦ 0 := by
      ext k
      dsimp only [solTermDeriv]
      rw [zero_pow (by omega), mul_zero]
    rw [hzero]
    exact summable_zero
  have htsum : HasDerivAt (fun z ↦ ∑' k : ℕ, solTermDeriv α lam k z)
      (∑' k : ℕ, solTermSecondDeriv α lam k x) x :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
      (fun k y _ ↦ hasDerivAt_solTermDeriv α lam k y) hbound h0_mem h0_sum hx_mem
  have hfull : HasDerivAt (fun z ↦ b₁ * (1 + ∑' k : ℕ, solTermDeriv α lam k z))
      (b₁ * (0 + ∑' k : ℕ, solTermSecondDeriv α lam k x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).add htsum).const_mul b₁
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv1, hfull.deriv,
    zero_add]

private lemma integral_solTermSecondDeriv_kernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam : ℝ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∫ t in Ioo 0 x, ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
        solTermSecondDeriv α lam k t =
      (-1 : ℝ) ^ (k + 1) * seriesCoeff α k * lam ^ (k + 1) * x ^ (1 - α) * x ^ (2 * k + 1) := by
  let c : ℝ := (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * lam ^ (k + 1) *
    ((2 * (k + 1) + 1 : ℕ) : ℝ) * ((2 * (k + 1) : ℕ) : ℝ)
  have hfun : solTermSecondDeriv α lam k =
      c • fun t : ℝ ↦ (t - 0) ^ ((2 * k + 1 : ℕ) : ℝ) := by
    ext t
    dsimp only [solTermSecondDeriv, Pi.smul_apply, smul_eq_mul, c]
    rw [sub_zero, Real.rpow_natCast]
  have hrl_eq : (∫ t in Ioo 0 x, ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
        solTermSecondDeriv α lam k t) =
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (solTermSecondDeriv α lam k) x := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_eq_mul]
  rw [hrl_eq, hfun, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)] : (-1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ)) hx,
    sub_zero]
  have hcast1 : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 2 := by push_cast; ring
  have hcast2 : (1 - α) + ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 - α := by
    push_cast; ring
  have hrpow : x ^ ((1 - α) + ((2 * k + 1 : ℕ) : ℝ)) = x ^ (1 - α) * x ^ (2 * k + 1) := by
    rw [Real.rpow_add hx, Real.rpow_natCast]
  rw [hcast1, hcast2, hrpow]
  have hG2 : Real.Gamma (2 * (k : ℝ) + 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hG3α : Real.Gamma (2 * (k : ℝ) + 3 - α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hG4 : Real.Gamma (2 * (k : ℝ) + 4) =
      (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * Real.Gamma (2 * (k : ℝ) + 2) := by
    rw [show 2 * (k : ℝ) + 4 = (2 * (k : ℝ) + 3) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k]),
      show 2 * (k : ℝ) + 3 = (2 * (k : ℝ) + 2) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    ring
  have hk2 : (2 * (k : ℝ) + 2) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk3 : (2 * (k : ℝ) + 3) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  dsimp only [c]
  rw [seriesCoeff_succ α k, hG4]
  push_cast
  field_simp [hG2, hG3α, hk2, hk3]
  ring

/-! ### Solution of the Caputo Buckling Initial Value Problem (`Theorem 3.1`) -/

/-- **Solution of the fractional buckling initial value problem (`Theorem 3.1`)**:
for every $\alpha \in (0, 1]$ and $\lambda, b_1 \in \mathbb{R}$, the power series defining
$y(x) = b_1\left(x + \sum_{k=1}^\infty (-1)^k a_k \lambda^k x^{2k+1}\right)$ converges absolutely
for all $x \in \mathbb{R}$, satisfies the initial conditions $y(0) = 0$ and $y'(0) = b_1$, and
solves $(D_{0+}^{1+\alpha} y)(x) = -\lambda x^{1-\alpha} y(x)$ for every $x > 0$. -/
theorem bucklingSol_is_ivp_solution {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam b₁ : ℝ) :
    (∀ x : ℝ, Summable fun k : ℕ ↦
      ‖(-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * lam ^ (k + 1) *
        x ^ (2 * (k + 1) + 1)‖) ∧
    bucklingSol α lam b₁ 0 = 0 ∧
    HasDerivAt (bucklingSol α lam b₁) b₁ 0 ∧
    ∀ x : ℝ, 0 < x →
      caputoDerivLeft (1 + α) (bucklingSol α lam b₁) x =
        -lam * x ^ (1 - α) * bucklingSol α lam b₁ x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    let R : ℝ := |x| + 1
    obtain ⟨u, hu, hbound⟩ := summable_solTerm_bound hα0 hα1 lam R
    have hx_mem : x ∈ Ioo (-R) R :=
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ hbound k x hx_mem
  · rw [bucklingSol_eq_mul_limitSeries hα0 hα1 lam b₁ 0]
    simp
  · have hd := hasDerivAt_bucklingSol hα0 hα1 lam b₁ 0
    have hzero : (∑' k : ℕ, solTermDeriv α lam k 0) = 0 := by
      have hfun : (fun k : ℕ ↦ solTermDeriv α lam k 0) = fun _ ↦ 0 := by
        ext k
        dsimp only [solTermDeriv]
        rw [zero_pow (by omega), mul_zero]
      rw [hfun, tsum_zero]
    rwa [hzero, add_zero, mul_one] at hd
  · intro x hx
    have hsum_target :
        b₁ * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * seriesCoeff α k * lam ^ (k + 1) *
          x ^ (1 - α) * x ^ (2 * k + 1) =
        -lam * x ^ (1 - α) * bucklingSol α lam b₁ x := by
      let g : ℕ → ℝ := fun k ↦
        (-1 : ℝ) ^ (k + 1) * seriesCoeff α k * lam ^ (k + 1) * x ^ (1 - α) * x ^ (2 * k + 1)
      have hg_sum : Summable g := by
        have hdom : Summable fun k : ℕ ↦
            (|lam| * x ^ (1 - α) * x) * ((|lam| * x ^ 2) ^ k / (k.factorial : ℝ)) :=
          Summable.mul_left _ (Real.summable_pow_div_factorial (|lam| * x ^ 2))
        refine hdom.of_norm_bounded fun k ↦ ?_
        have ha_pos : 0 < seriesCoeff α k := seriesCoeff_pos (by linarith) k
        have hrpow_pos : 0 < x ^ (1 - α) := Real.rpow_pos_of_pos hx (1 - α)
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg (1 : ℝ),
          abs_one, one_pow, one_mul, abs_of_pos ha_pos, abs_pow, abs_of_pos hrpow_pos,
          abs_pow, abs_of_pos hx]
        calc seriesCoeff α k * |lam| ^ (k + 1) * x ^ (1 - α) * x ^ (2 * k + 1)
            ≤ (k.factorial : ℝ)⁻¹ * |lam| ^ (k + 1) * x ^ (1 - α) * x ^ (2 * k + 1) := by
              gcongr
              exact seriesCoeff_le_inv_factorial hα0 hα1 k
          _ = (|lam| * x ^ (1 - α) * x) * ((|lam| * x ^ 2) ^ k / (k.factorial : ℝ)) := by
              rw [pow_succ _ k, pow_add x (2 * k) 1, pow_one, mul_pow, ← pow_mul]
              ring
      change b₁ * ∑' k : ℕ, g k = _
      rw [hg_sum.tsum_eq_zero_add]
      have hg0 : g 0 = (-lam * x ^ (1 - α)) * x := by
        dsimp only [g]
        simp only [zero_add, pow_one, seriesCoeff_zero, mul_one, mul_zero]
        ring
      have hg_succ : (∑' k : ℕ, g (k + 1)) =
          (-lam * x ^ (1 - α)) * ∑' k : ℕ, solTerm α lam k x := by
        have hs_sum : Summable fun k : ℕ ↦ solTerm α lam k x := by
          obtain ⟨u, hu, hbound⟩ := summable_solTerm_bound hα0 hα1 lam (|x| + 1)
          exact hu.of_norm_bounded fun k ↦
            hbound k x ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
        rw [← hs_sum.tsum_mul_left]
        congr 1
        ext k
        dsimp only [g, solTerm]
        rw [pow_succ (-1 : ℝ) (k + 1), pow_succ lam (k + 1),
          show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
          pow_add x (2 * k + 1) 2]
        ring
      rw [hg0, hg_succ, bucklingSol_def]
      dsimp only [solTerm]
      ring
    rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · have hnat : (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
      rw [hnat, caputoDerivLeft_natCast, iteratedDeriv_two_bucklingSol hα0 le_rfl lam b₁ x]
      have hterm_eq : (fun k : ℕ ↦ solTermSecondDeriv 1 lam k x) =
          fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * seriesCoeff 1 k * lam ^ (k + 1) *
            x ^ (1 - (1 : ℝ)) * x ^ (2 * k + 1) := by
        ext k
        dsimp only [solTermSecondDeriv]
        rw [sub_self, Real.rpow_zero, mul_one, seriesCoeff_succ 1 k]
        have hG2 : Real.Gamma (2 * (k : ℝ) + 2) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
        have hG4 : Real.Gamma (2 * (k : ℝ) + 4) =
            (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * Real.Gamma (2 * (k : ℝ) + 2) := by
          rw [show 2 * (k : ℝ) + 4 = (2 * (k : ℝ) + 3) + 1 by ring,
            Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k]),
            show 2 * (k : ℝ) + 3 = (2 * (k : ℝ) + 2) + 1 by ring,
            Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
          ring
        have hk2 : (2 * (k : ℝ) + 2) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hk3 : (2 * (k : ℝ) + 3) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [show 2 * (k : ℝ) + 3 - 1 = 2 * (k : ℝ) + 2 by ring, hG4]
        push_cast
        field_simp [hG2, hk2, hk3]
        ring
      rw [hterm_eq]
      exact hsum_target
    · have hnot_nat : ¬ ∃ m : ℕ, 1 + α = m := by
        rintro ⟨m, hm⟩
        have hm_gt : (1 : ℕ) < m := by
          exact_mod_cast (by linarith : (1 : ℝ) < (m : ℝ))
        have hm_lt : m < 2 := by
          exact_mod_cast (by linarith : (m : ℝ) < (2 : ℝ))
        omega
      have hfloor : Nat.floor (1 + α) + 1 = 2 := by
        have hfl : Nat.floor (1 + α) = 1 :=
          Nat.floor_eq_iff (by linarith) |>.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        omega
      rw [caputoDerivLeft_of_not_nat (by linarith) hnot_nat, hfloor,
        MeasureTheory.caputoDerivOrder_def,
        show (2 : ℕ) - (1 + α) = 1 - α by push_cast; ring,
        MeasureTheory.riemannLiouvilleIntegral_def]
      have hcongr_it2 : (∫ t in Ioo 0 x, ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
            iteratedDeriv 2 (bucklingSol α lam b₁) t) =
          ∫ t in Ioo 0 x, b₁ * ∑' k : ℕ,
            ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * solTermSecondDeriv α lam k t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        have ht_sum : Summable fun k : ℕ ↦ solTermSecondDeriv α lam k t := by
          obtain ⟨u, hu, hbound⟩ := summable_solTermSecondDeriv_bound hα0 hα1 lam (|t| + 1)
          exact hu.of_norm_bounded fun k ↦
            hbound k t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
        rw [smul_eq_mul, iteratedDeriv_two_bucklingSol hα0 hα1 lam b₁ t]
        calc ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
              (b₁ * ∑' k : ℕ, solTermSecondDeriv α lam k t)
            = b₁ * (((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
                ∑' k : ℕ, solTermSecondDeriv α lam k t) := by ring
          _ = b₁ * ∑' k : ℕ, ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
                solTermSecondDeriv α lam k t := by rw [ht_sum.tsum_mul_left]
      let F : ℕ → ℝ → ℝ := fun k t ↦
        ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * solTermSecondDeriv α lam k t
      have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioo 0 x)) := by
        intro k
        have hcont : ContinuousOn (solTermSecondDeriv α lam k) (Icc 0 x) := by
          unfold solTermSecondDeriv
          fun_prop
        have hrl : MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0
            (solTermSecondDeriv α lam k) x :=
          MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith) hcont
        rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl
        exact hrl.congr_fun (fun t _ ↦ smul_eq_mul _ _) measurableSet_Ioo
      have hF_sum : Summable fun k : ℕ ↦ ∫ t in Ioo 0 x, ‖F k t‖ := by
        have hint_norm : ∀ k : ℕ, (∫ t in Ioo 0 x, ‖F k t‖) =
            seriesCoeff α k * |lam| ^ (k + 1) * x ^ (1 - α) * x ^ (2 * k + 1) := by
          intro k
          have hcongr_n : (∫ t in Ioo 0 x, ‖F k t‖) =
              (-1 : ℝ) ^ (k + 1) * ∫ t in Ioo 0 x,
                ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
                  solTermSecondDeriv α |lam| k t := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
            have hxt : 0 < x - t := sub_pos.mpr ht.2
            have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
            have ha : 0 < seriesCoeff α (k + 1) := seriesCoeff_pos (by linarith) (k + 1)
            have hker : 0 ≤ (x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α) :=
              div_nonneg (Real.rpow_nonneg hxt.le _) hG.le
            dsimp only [F, solTermSecondDeriv]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker, abs_mul, abs_mul, abs_mul,
              abs_mul, abs_mul, abs_pow, abs_neg (1 : ℝ), abs_one, one_pow, one_mul,
              abs_of_pos ha, abs_pow, Nat.abs_cast, Nat.abs_cast, abs_pow,
              abs_of_pos ht.1]
            have hsign : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
              rw [← mul_pow]
              norm_num
            calc ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
                  (seriesCoeff α (k + 1) * |lam| ^ (k + 1) * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
                    ((2 * (k + 1) : ℕ) : ℝ) * t ^ (2 * k + 1))
                = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1)) *
                    (((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
                      (seriesCoeff α (k + 1) * |lam| ^ (k + 1) * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
                        ((2 * (k + 1) : ℕ) : ℝ) * t ^ (2 * k + 1))) := by
                  rw [hsign, one_mul]
              _ = (-1 : ℝ) ^ (k + 1) * (((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
                    ((-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * |lam| ^ (k + 1) *
                      ((2 * (k + 1) + 1 : ℕ) : ℝ) * ((2 * (k + 1) : ℕ) : ℝ) *
                      t ^ (2 * k + 1))) := by ring
          rw [hcongr_n, integral_solTermSecondDeriv_kernel hα0 hα_lt |lam| hx k]
          have hsign : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
            rw [← mul_pow]
            norm_num
          calc (-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ (k + 1) * seriesCoeff α k * |lam| ^ (k + 1) *
                x ^ (1 - α) * x ^ (2 * k + 1))
              = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1)) *
                  (seriesCoeff α k * |lam| ^ (k + 1) * x ^ (1 - α) * x ^ (2 * k + 1)) := by ring
            _ = seriesCoeff α k * |lam| ^ (k + 1) * x ^ (1 - α) * x ^ (2 * k + 1) := by
                rw [hsign, one_mul]
        simp_rw [hint_norm]
        have hdom : Summable fun k : ℕ ↦
            (|lam| * x ^ (1 - α) * x) * ((|lam| * x ^ 2) ^ k / (k.factorial : ℝ)) :=
          Summable.mul_left _ (Real.summable_pow_div_factorial (|lam| * x ^ 2))
        refine hdom.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
        · have ha : 0 ≤ seriesCoeff α k := (seriesCoeff_pos (by linarith) k).le
          have hrpow : 0 ≤ x ^ (1 - α) := Real.rpow_nonneg hx.le (1 - α)
          positivity
        · have hrpow : 0 ≤ x ^ (1 - α) := Real.rpow_nonneg hx.le (1 - α)
          calc seriesCoeff α k * |lam| ^ (k + 1) * x ^ (1 - α) * x ^ (2 * k + 1)
              ≤ (k.factorial : ℝ)⁻¹ * |lam| ^ (k + 1) * x ^ (1 - α) * x ^ (2 * k + 1) := by
                gcongr
                exact seriesCoeff_le_inv_factorial hα0 hα1 k
            _ = (|lam| * x ^ (1 - α) * x) * ((|lam| * x ^ 2) ^ k / (k.factorial : ℝ)) := by
                rw [pow_succ _ k, pow_add x (2 * k) 1, pow_one, mul_pow, ← pow_mul]
                ring
      rw [hcongr_it2, integral_const_mul,
        ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
      simp_rw [F, integral_solTermSecondDeriv_kernel hα0 hα_lt lam hx]
      exact hsum_target

/-! ### Physical Euler–Caputo Column Buckling Equation (`Section 1`) -/

/-- **Equivalence between the physical Euler–Caputo buckling equation and the
normalized fractional differential equation**: for positive flexural rigidity
$EI > 0$, fractional order $\alpha < 2$, and $x > 0$,
$$EI \left(\frac{\Gamma(2 - \alpha)}{x^{1 - \alpha}} D_{0+}^{1+\alpha} y(x)\right) = -P\,y(x)
  \iff D_{0+}^{1+\alpha} y(x) = -\lambda x^{1-\alpha} y(x)$$
with $\lambda = \frac{P}{EI\,\Gamma(2 - \alpha)}$ (`bucklingParam E I P α`). -/
theorem bucklingEq_iff_ivp {E I P α : ℝ} (hE : 0 < E) (hI : 0 < I) (hα : α < 2)
    (y : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    E * I * ((Real.Gamma (2 - α) / x ^ (1 - α)) * caputoDerivLeft (1 + α) y x) = -P * y x ↔
      caputoDerivLeft (1 + α) y x = -bucklingParam E I P α * x ^ (1 - α) * y x := by
  have hG : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hx_pow : x ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hx (1 - α)).ne'
  rw [bucklingParam_def]
  constructor
  · intro h
    calc caputoDerivLeft (1 + α) y x
        = (E * I * ((Real.Gamma (2 - α) / x ^ (1 - α)) * caputoDerivLeft (1 + α) y x)) *
            (x ^ (1 - α) / (E * I * Real.Gamma (2 - α))) := by
          field_simp [hE.ne', hI.ne', hG, hx_pow]
      _ = (-P * y x) * (x ^ (1 - α) / (E * I * Real.Gamma (2 - α))) := by rw [h]
      _ = -(P / (E * I * Real.Gamma (2 - α))) * x ^ (1 - α) * y x := by ring
  · intro h
    rw [h]
    field_simp [hE.ne', hI.ne', hG, hx_pow]

/-- **Verification of the physical Euler–Caputo column buckling equation**: for
$E > 0$, $I > 0$, $\alpha \in (0, 1]$, $b_1 \in \mathbb{R}$, and $x > 0$, the series deflection
profile $y(x) = \text{bucklingSol }\alpha\,(\text{bucklingParam } E\,I\,P\,\alpha)\,b_1\,x$
satisfies $EI \left(\frac{\Gamma(2 - \alpha)}{x^{1 - \alpha}} D_{0+}^{1+\alpha} y(x)\right) =
-P\,y(x)$. -/
theorem bucklingSol_satisfies_bucklingEq {E I P α : ℝ} (hE : 0 < E) (hI : 0 < I)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (b₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    E * I * ((Real.Gamma (2 - α) / x ^ (1 - α)) *
        caputoDerivLeft (1 + α) (bucklingSol α (bucklingParam E I P α) b₁) x) =
      -P * bucklingSol α (bucklingParam E I P α) b₁ x :=
  (bucklingEq_iff_ivp hE hI (by linarith) _ hx).mpr
    ((bucklingSol_is_ivp_solution hα0 hα1 (bucklingParam E I P α) b₁).2.2.2 x hx)

end Papers.arxiv_2507_00021
