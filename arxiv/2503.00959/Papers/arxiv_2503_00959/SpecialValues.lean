module

/- Source paper attribution (adapted work):
   Adapted from: David Loeffler and Michael Stoll, "Formalizing zeta and L-functions in Lean",
   arXiv:2503.00959, https://arxiv.org/abs/2503.00959 (Annals of Formalized Mathematics 1,
   2025, DOI https://doi.org/10.46298/afm.15328). Original paper copyright (c) 2025 David
   Loeffler and Michael Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: AI-generated Lean 4
   formalization adapted from the source article; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Leibniz
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Special Values of L-Functions, Gregory–Leibniz Formula, and Quadratic Class Numbers

Formalization of Section 4 (including Footnote 3) of David Loeffler and Michael Stoll,
*Formalizing zeta and L-functions in Lean* (`arXiv:2503.00959`, DOI
`https://doi.org/10.46298/afm.15328`, `lean_zeta_func.tex`,
lines 258–267):

1. The periodized Bernoulli function `periodizedBernoulli k` on $\mathbb{R} / \mathbb{Z}$, its
   explicit Fourier coefficients $c_n = -k! / (2\pi i n)^k$, and the explicit failure of
   $\sum_{n \in \mathbb{Z}} \|c_n\| < \infty$ at $k = 1$ explaining why the uniform-convergence
   method excludes $k = 0$ in $\zeta_\alpha(-k) = -B_{k+1}(\alpha)/(k + 1)$.
2. Euler's Basel formula $\zeta(2) = \pi^2 / 6$, the general even positive integer values
   $\zeta(2k)$ in terms of Bernoulli numbers $B_{2k}(0)$, negative integer values
   $\zeta_\alpha(-k) = -B_{k+1}(\alpha)/(k + 1)$ for $\alpha \in [0, 1]$ and $k \ge 1$, and
   `riemannZeta_neg_nat_eq_bernoulli` for $\zeta(-k)$ across all $k \in \mathbb{N}$ (including
   $k = 0$).
3. The unique nontrivial Dirichlet character $\chi_4$ modulo $4$ (`dirichletCharMod4`): its
   alternating Gregory–Leibniz series $1 - 1/3 + 1/5 - 1/7 + \dots = \pi / 4$ AND its exact
   analytic $L$-value `dirichletCharMod4.LFunction 1 = π / 4` (verified via both the cotangent
   formula and the imaginary quadratic class number formula for $K = \mathbb{Q}(\sqrt{-1})$).
4. Footnote 3 quadratic class number formulas for `L(χ_D, 1)` from Dedekind's class number formula
   `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`: both imaginary quadratic fields
   (`discr K < 0`, recovering $h = w \sqrt{|D|} L(\chi_D, 1) / (2\pi)$) and **real** quadratic
   fields ($0 < \mathrm{discr}\, K$, $\mathrm{rank}\, K = 1$, $r_1 = 2$, $r_2 = 0$, $w = 2$,
   yielding $h R = \frac{1}{2} \sqrt{D}\, L(\chi_D, 1)$ and $R = \log \epsilon$ for any
   fundamental unit $\epsilon > 1$).

## Main declarations

- `periodizedBernoulli_fourierCoeff_formula`: Fourier coefficient $c_n = -k! / (2\pi i n)^k$ of
  `periodizedBernoulli k`.
- `not_summable_periodizedBernoulli_one_fourierCoeff`: non-summability at $k = 1$ of the Fourier
  coefficients of `periodizedBernoulli 1`.
- `riemannZeta_basel_and_even_values`: $\zeta(2) = \pi^2 / 6$, the even-integer Bernoulli formula
  for $\zeta(2k)$, and the Hurwitz zeta negative-integer formula $\zeta_\alpha(-k)$.
- `riemannZeta_neg_nat_bernoulli`: $\zeta(-k) = (-1)^k B_{k+1} / (k + 1)$ for all $k \in \mathbb{N}$
  (including $k = 0$).
- `dirichletCharMod4`, `dirichletCharMod4_apply`, `dirichletCharMod4_ne_one`,
  `dirichletCharMod4_odd`, `dirichletCharMod4_isPrimitive`,
  `dirichletCharMod4_unique_nontrivial`: construction, properties, and uniqueness of the nontrivial
  Dirichlet character modulo $4$.
- `gregoryLeibniz_tendsto_pi_div_four`, `dirichletCharMod4_ordered_sum_eq_pi_div_four`,
  `dirichletCharMod4_LFunction_one_eq_pi_div_four`: Gregory–Leibniz convergence and analytic
  evaluation $L(\chi_4, 1) = \pi / 4$.
- `imaginaryQuadratic_LFunction_one_classNumber`,
  `realQuadratic_LFunction_one_classNumber_regulator`,
  `realQuadratic_LFunction_one_fundamentalUnit`: Dedekind class number formula for $L(\chi_D, 1)$
  in both the imaginary and real quadratic cases (Footnote 3).

## Source correspondence

- `lean_zeta_func.tex` Section 4 (lines 260–265): `periodizedBernoulli_fourierCoeff_formula`,
  `not_summable_periodizedBernoulli_one_fourierCoeff`, `riemannZeta_basel_and_even_values`,
  `riemannZeta_neg_nat_bernoulli`.
- `lean_zeta_func.tex` Section 4 (lines 266–267 & Footnote 3): `dirichletCharMod4`,
  `dirichletCharMod4_unique_nontrivial`, `gregoryLeibniz_tendsto_pi_div_four`,
  `dirichletCharMod4_ordered_sum_eq_pi_div_four`,
  `dirichletCharMod4_LFunction_one_eq_pi_div_four`,
  `imaginaryQuadratic_LFunction_one_classNumber`,
  `realQuadratic_LFunction_one_classNumber_regulator`,
  `realQuadratic_LFunction_one_fundamentalUnit`.

## Formalization Notes

None for Section 4.
-/

@[expose] public section

open Complex Real Filter Topology NumberField NumberField.InfinitePlace NumberField.Units
open TauCeti.Multiquadratic TauCeti.NumberField
open scoped Nat NumberField ComplexOrder

namespace Arxiv250300959

section BernoulliFourierValues

/-- **Fourier coefficients of `periodizedBernoulli k`** (Section 4): for every $k \ge 1$ and
$n \in \mathbb{Z}$, the $n$-th Fourier coefficient of `periodizedBernoulli k` equals
$-k! / (2 \pi i n)^k$. -/
theorem periodizedBernoulli_fourierCoeff_formula {k : ℕ} (hk : k ≠ 0) (n : ℤ) :
    fourierCoeff ((↑) ∘ periodizedBernoulli k : UnitAddCircle → ℂ) n =
      -(k ! : ℂ) / (2 * Real.pi * Complex.I * n) ^ k :=
  fourierCoeff_bernoulli_eq hk n

/-- **Failure of absolute Fourier summability at $k = 1$** (Section 4): the Fourier coefficients
of `periodizedBernoulli 1` have modulus $\asymp |n|^{-1}$ and are not summable, explaining why
the Fourier-series proof of $\zeta_\alpha(-k) = -B_{k+1}(\alpha)/(k + 1)$ requires $k \ge 1$. -/
theorem not_summable_periodizedBernoulli_one_fourierCoeff :
    ¬ Summable (fun n : ℤ ↦ fourierCoeff ((↑) ∘ periodizedBernoulli 1 : UnitAddCircle → ℂ) n) := by
  intro h
  have hnorm : Summable (fun n : ℕ ↦
      ‖fourierCoeff ((↑) ∘ periodizedBernoulli 1 : UnitAddCircle → ℂ) (n : ℤ)‖) :=
    h.norm.comp_injective Int.ofNat_injective
  have hharm : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    have hscaled := hnorm.mul_left (2 * Real.pi)
    refine hscaled.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [periodizedBernoulli_fourierCoeff_formula one_ne_zero 0]
    · rw [periodizedBernoulli_fourierCoeff_formula one_ne_zero (n : ℤ)]
      simp only [Nat.factorial_one, Nat.cast_one, pow_one, norm_div, norm_neg, norm_one,
        norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
        mul_one, Int.cast_natCast, Complex.norm_natCast]
      have hpi : (2 * Real.pi) ≠ 0 := (by positivity)
      rw [mul_div_assoc', mul_comm (2 * Real.pi) 1, ← div_div, mul_div_cancel_right₀ _ hpi]
  exact Real.not_summable_one_div_natCast hharm

/-- **Basel problem, even zeta values, and negative-integer Hurwitz zeta values** (Section 4):
$\zeta(2) = \pi^2/6$, the general Bernoulli formula for $\zeta(2k)$ ($k \ne 0$), and
$\zeta_\alpha(-k) = -B_{k+1}(\alpha)/(k + 1)$ for $\alpha \in [0, 1]$ and $k \ge 1$. -/
theorem riemannZeta_basel_and_even_values :
    (riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6) ∧
    (∀ {k : ℕ}, k ≠ 0 →
      riemannZeta (2 * k) =
        (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
          (bernoulli (2 * k) : ℂ) / (2 * k)!) ∧
    (∀ {k : ℕ} {α : ℝ}, k ≠ 0 → α ∈ Set.Icc (0 : ℝ) 1 →
      HurwitzZeta.hurwitzZeta α (-k) =
        -1 / ((k : ℂ) + 1) *
          ((Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℂ)).eval (α : ℂ)) :=
  ⟨riemannZeta_two, fun hk ↦ riemannZeta_two_mul_nat hk,
    fun hk hα ↦ HurwitzZeta.hurwitzZeta_neg_nat hk hα⟩

/-- **Riemann zeta values at non-positive integers** (`riemannZeta_neg_nat_eq_bernoulli`,
Section 4): $\zeta(-k) = (-1)^k B_{k+1} / (k + 1)$ for all $k \in \mathbb{N}$ (including
$k = 0$, where $\zeta(0) = -1/2$). -/
theorem riemannZeta_neg_nat_bernoulli (k : ℕ) :
    riemannZeta (-k) = (-1 : ℂ) ^ k * bernoulli (k + 1) / (k + 1) :=
  riemannZeta_neg_nat_eq_bernoulli k

end BernoulliFourierValues

section GregoryLeibnizAndMod4

/-- The unique nontrivial complex Dirichlet character modulo $4$, realized from `ZMod.χ₄`. -/
noncomputable def dirichletCharMod4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

@[simp]
theorem dirichletCharMod4_apply (a : ZMod 4) : dirichletCharMod4 a = (ZMod.χ₄ a : ℂ) := rfl

theorem dirichletCharMod4_ne_one : dirichletCharMod4 ≠ 1 := by
  intro h
  have h3 : dirichletCharMod4 (3 : ZMod 4) = 1 := by
    rw [h]
    exact MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
  have hval : dirichletCharMod4 (3 : ZMod 4) = -1 := by simp [ZMod.χ₄]
  rw [h3] at hval
  norm_num at hval

theorem dirichletCharMod4_odd : dirichletCharMod4.Odd := by
  rw [DirichletCharacter.Odd, dirichletCharMod4_apply]
  have hneg : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
  rw [hneg]
  norm_num

theorem dirichletCharMod4_isPrimitive : dirichletCharMod4.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : dirichletCharMod4.conductor ∣ 4 := dirichletCharMod4.conductor_dvd_level
  have hne0 : dirichletCharMod4.conductor ≠ 0 := dirichletCharMod4.conductor_ne_zero
  have hne1 : dirichletCharMod4.conductor ≠ 1 := by
    intro h1
    exact dirichletCharMod4_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
  have hne2 : dirichletCharMod4.conductor ≠ 2 := by
    intro h2
    have hft : dirichletCharMod4.FactorsThrough 2 :=
      h2 ▸ dirichletCharMod4.factorsThrough_conductor
    obtain ⟨_, ψ, hψ⟩ := hft
    have h3 : dirichletCharMod4 (3 : ZMod 4) = 1 := by
      have h3u : IsUnit (3 : ZMod 4) := by decide
      have hcast : (3 : ZMod 4) = (h3u.unit : ZMod 4) := rfl
      rw [hcast, hψ, DirichletCharacter.changeLevel_eq_cast_of_dvd _ _ h3u.unit]
      have hz3 : ZMod.cast (3 : ZMod 4) = (1 : ZMod 2) := by decide
      rw [← hcast, hz3, map_one]
    have hval : dirichletCharMod4 (3 : ZMod 4) = -1 := by simp [ZMod.χ₄]
    rw [h3] at hval
    norm_num at hval
  have hle : dirichletCharMod4.conductor ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hcond : dirichletCharMod4.conductor
  · exact False.elim (hne0 rfl)
  · exact False.elim (hne1 rfl)
  · exact False.elim (hne2 rfl)
  · norm_num [hcond] at hdvd
  · rfl

/-- Uniqueness of the nontrivial Dirichlet character modulo $4$: any nontrivial complex Dirichlet
character modulo $4$ equals `dirichletCharMod4`. -/
theorem dirichletCharMod4_unique_nontrivial {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    χ = dirichletCharMod4 := by
  have hneg : χ (-1 : ZMod 4) = -1 := by
    rcases χ.even_or_odd with hev | hodd
    · exfalso
      apply hχ
      ext a
      have ha : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = -1 := by revert a; decide
      rcases ha with ha | ha
      · rw [ha, map_one, map_one]
      · have hu3 : IsUnit (-1 : ZMod 4) := by decide
        rw [ha, hev, MulChar.one_apply hu3]
    · exact hodd
  ext a
  have ha : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = -1 := by revert a; decide
  rcases ha with ha | ha
  · rw [ha, map_one, map_one]
  · rw [ha, hneg]
    have h3 : (-1 : ZMod 4) = (3 : ZMod 4) := by decide
    rw [h3]
    simp [ZMod.χ₄]

/-- **Gregory–Leibniz series** (Section 4):
$\sum_{k=0}^{N-1} (-1)^k / (2k + 1) \to \pi / 4$ as $N \to \infty$. -/
theorem gregoryLeibniz_tendsto_pi_div_four :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (2 * k + 1))
      atTop (𝓝 (Real.pi / 4)) :=
  Real.tendsto_sum_pi_div_four

/-- Ordered partial sums of `dirichletCharMod4` at $s = 1$ equal the complex Gregory–Leibniz
partial sums and hence converge to $\pi / 4$. -/
theorem dirichletCharMod4_ordered_sum_eq_pi_div_four :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc 1 K, dirichletCharMod4 n / (n : ℂ))
      atTop (𝓝 (Real.pi / 4)) := by
  have hre : Tendsto (fun N : ℕ ↦
      ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (2 * k + 1) : ℝ) : ℂ))
      atTop (𝓝 (Real.pi / 4 : ℂ)) := by
    have hcomp := (Complex.continuous_ofReal.tendsto (Real.pi / 4)).comp
      gregoryLeibniz_tendsto_pi_div_four
    simpa [Function.comp_def] using hcomp
  have heq : ∀ M : ℕ,
      ∑ n ∈ Finset.Icc 1 M, dirichletCharMod4 n / (n : ℂ) =
        ((∑ k ∈ Finset.range ((M + 1) / 2), (-1 : ℝ) ^ k / (2 * k + 1) : ℝ) : ℂ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
      rcases Nat.even_or_odd (M + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdiv1 : (M + 1 + 1) / 2 = (M + 1) / 2 := by omega
        have hzero : dirichletCharMod4 ((M + 1 : ℕ) : ZMod 4) = 0 := by
          rw [dirichletCharMod4_apply, ZMod.χ₄_nat_eq_if_mod_four]
          have hev : (M + 1) % 2 = 0 := by omega
          simp [hev]
        rw [hdiv1, hzero, zero_div, add_zero]
      · have hm2 : M + 1 = 2 * m + 1 := hm
        have hdiv1 : (M + 1 + 1) / 2 = m + 1 := by omega
        have hdiv0 : (M + 1) / 2 = m := by omega
        have hχ : dirichletCharMod4 ((M + 1 : ℕ) : ZMod 4) = (-1 : ℂ) ^ m := by
          rw [dirichletCharMod4_apply, ZMod.χ₄_eq_neg_one_pow (by omega : (M + 1) % 2 = 1),
            hdiv0]
          push_cast
          rfl
        rw [hdiv1, hdiv0, Finset.sum_range_succ, hχ]
        push_cast [hm2]
        ring
  simp_rw [heq]
  exact hre.comp ((Nat.tendsto_div_const_atTop two_ne_zero).comp (tendsto_add_atTop_nat 1))

/-- **Analytic evaluation $L(\chi_4, 1) = \pi / 4$** (Section 4): for the unique nontrivial
Dirichlet character `dirichletCharMod4` modulo $4$, `dirichletCharMod4.LFunction 1 = π / 4`.
Proved via TauCeti's cotangent formula `DirichletCharacter.two_mul_LFunction_one_eq_sum_mul_cot`. -/
theorem dirichletCharMod4_LFunction_one_eq_pi_div_four :
    dirichletCharMod4.LFunction 1 = Real.pi / 4 := by
  have hcot := dirichletCharMod4.two_mul_LFunction_one_eq_sum_mul_cot dirichletCharMod4_odd
  have hsum :
      (∑ a : ZMod 4, dirichletCharMod4 a / (4 : ℂ) *
        (Real.pi * Complex.cot (Real.pi * (a.val / (4 : ℂ))))) = Real.pi / 2 := by
    have h0 : dirichletCharMod4 (0 : ZMod 4) = 0 := by simp [ZMod.χ₄]
    have h1 : dirichletCharMod4 (1 : ZMod 4) = 1 := by simp [ZMod.χ₄]
    have h2 : dirichletCharMod4 (2 : ZMod 4) = 0 := by simp [ZMod.χ₄]
    have h3 : dirichletCharMod4 (3 : ZMod 4) = -1 := by simp [ZMod.χ₄]
    have hv1 : (1 : ZMod 4).val = 1 := rfl
    have hv3 : (3 : ZMod 4).val = 3 := rfl
    have hsq_pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    have hcot1 : Complex.cot ((Real.pi : ℂ) * (1 / 4 : ℂ)) = 1 := by
      have harg : (Real.pi : ℂ) * (1 / 4 : ℂ) = ↑(Real.pi / 4) := by push_cast; ring
      rw [harg, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      exact div_self (Complex.ofReal_ne_zero.mpr hsq_pos.ne')
    have hcot3 : Complex.cot ((Real.pi : ℂ) * (3 / 4 : ℂ)) = -1 := by
      have harg : (Real.pi : ℂ) * (3 / 4 : ℂ) = ↑(3 * Real.pi / 4) := by push_cast; ring
      rw [harg, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have h3pi : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [h3pi, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast
      have hsq : (Real.sqrt 2 : ℂ) / 2 ≠ 0 :=
        div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne') two_ne_zero
      rw [neg_div, div_self hsq]
    change (∑ i : Fin 4, dirichletCharMod4 (i : ZMod 4) / (4 : ℂ) *
        (Real.pi * Complex.cot (Real.pi * ((i : ZMod 4).val / (4 : ℂ))))) = Real.pi / 2
    rw [Fin.sum_univ_four]
    change dirichletCharMod4 (0 : ZMod 4) / 4 *
          (Real.pi * Complex.cot (Real.pi * ((0 : ZMod 4).val / 4))) +
        dirichletCharMod4 (1 : ZMod 4) / 4 *
          (Real.pi * Complex.cot (Real.pi * ((1 : ZMod 4).val / 4))) +
        dirichletCharMod4 (2 : ZMod 4) / 4 *
          (Real.pi * Complex.cot (Real.pi * ((2 : ZMod 4).val / 4))) +
        dirichletCharMod4 (3 : ZMod 4) / 4 *
          (Real.pi * Complex.cot (Real.pi * ((3 : ZMod 4).val / 4))) =
      Real.pi / 2
    rw [h0, h1, h2, h3, hv1, hv3]
    simp only [Nat.cast_one, Nat.cast_ofNat, zero_div, zero_mul, add_zero, zero_add]
    rw [hcot1, hcot3]
    ring
  rw [Nat.cast_ofNat] at hcot
  rw [hsum] at hcot
  linear_combination hcot / 2

end GregoryLeibnizAndMod4

section QuadraticClassNumberFormula

/-- **Footnote 3, Imaginary Quadratic Class Number Formula**: for every imaginary quadratic field
$K$ (i.e. `[IsTotallyComplex K]` with `[K : ℚ] = 2`), letting $\chi_D$ be the primitive
complex quadratic character of discriminant $D = \mathrm{discr}\,K$, Dedekind's class number
formula yields $L(\chi_D, 1) = \frac{2 \pi h_K}{w_K \sqrt{|D|}}$. -/
theorem imaginaryQuadratic_LFunction_one_classNumber (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    DirichletCharacter.LFunction
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (discr K)
          (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)) 1 =
      2 * Real.pi * (classNumber K : ℂ) /
        ((Nat.card (𝓞 K)ˣ : ℂ) * (Real.sqrt |(discr K : ℝ)| : ℂ)) := by
  have hcl := classNumber_eq_card_units_mul_LFunction_one (K := K) hK
  have hD : (Real.sqrt |(discr K : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  have hw0 : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := by
    have hwpos : 0 < Nat.card (𝓞 K)ˣ := by
      have htop : torsionOrder K = Nat.card (𝓞 K)ˣ := by
        rw [torsionOrder, TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex hK,
          Subgroup.card_top]
      rw [← htop]
      exact Units.torsionOrder_pos K
    exact Nat.cast_ne_zero.mpr hwpos.ne'
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hcl]
  field_simp [hD, hw0, hpi]

private lemma nrRealPlaces_eq_two_of_discr_pos {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hd : 0 < discr K) :
    nrRealPlaces K = 2 ∧ nrComplexPlaces K = 0 ∧ rank K = 1 ∧ torsionOrder K = 2 := by
  have hc : nrComplexPlaces K = 0 :=
    InfinitePlace.nrComplexPlaces_eq_zero_of_zero_lt_discr hd (by omega)
  have hcard := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hplaces := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have hr : nrRealPlaces K = 2 := by omega
  have hrk : rank K = 1 := by
    rw [NumberField.Units.rank, hplaces, hr, hc]
  have hreal : IsTotallyReal K := IsTotallyReal.of_zero_lt_discr hd (by omega)
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hw : torsionOrder K = 2 :=
    TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal (IsTotallyReal.isReal w)
  exact ⟨hr, hc, hrk, hw⟩

/-- **Footnote 3, Real Quadratic Class Number Formula**: for every real quadratic field $K$
($[K : \mathbb{Q}] = 2$ and $0 < \mathrm{discr}\,K$), Dedekind's class number formula yields
$L(\chi_D, 1) = \frac{2 h_K R_K}{\sqrt{D}}$. -/
theorem realQuadratic_LFunction_one_classNumber_regulator (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hd : 0 < discr K) :
    DirichletCharacter.LFunction
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (discr K)
          (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)) 1 =
      2 * (classNumber K : ℂ) * (regulator K : ℂ) / (Real.sqrt |(discr K : ℝ)| : ℂ) := by
  obtain ⟨hr, hc, _, hw⟩ := nrRealPlaces_eq_two_of_discr_pos hK hd
  rw [← dedekindZeta_residue_eq_LFunction_one hK, dedekindZeta_residue_def, hr, hc, hw]
  push_cast
  have hD : (Real.sqrt |(discr K : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  field_simp [hD]

/-- **Footnote 3, Real Quadratic Class Number Formula via a Fundamental Unit**: for a real
quadratic field $K$ ($[K : \mathbb{Q}] = 2$, $0 < \mathrm{discr}\,K$), any fundamental unit $u$
generating `(𝓞 K)ˣ` modulo `{±1}` with real embedding $w(u) > 1$ evaluates the regulator as
$R_K = \log w(u)$, yielding $L(\chi_D, 1) = \frac{2 h_K \log w(u)}{\sqrt{D}}$. -/
theorem realQuadratic_LFunction_one_fundamentalUnit (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hd : 0 < discr K) (u : (𝓞 K)ˣ)
    (hu : Subgroup.closure {u} ⊔ torsion K = ⊤) (w : InfinitePlace K) (hw : 1 < w u) :
    DirichletCharacter.LFunction
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (discr K)
          (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)) 1 =
      2 * (classNumber K : ℂ) * (Real.log (w u) : ℂ) / (Real.sqrt |(discr K : ℝ)| : ℂ) := by
  obtain ⟨_, _, hrk, _⟩ := nrRealPlaces_eq_two_of_discr_pos hK hd
  have hreal : IsTotallyReal K := IsTotallyReal.of_zero_lt_discr hd (by omega)
  have hreg : regulator K = Real.log (w u) := by
    have h := TauCeti.NumberField.Units.regulator_eq_mult_log_of_rank_eq_one hrk u hu w hw
    rwa [(IsTotallyReal.isReal w).mult_eq_one, Nat.cast_one, one_mul] at h
  rw [realQuadratic_LFunction_one_classNumber_regulator K hK hd, hreg]

end QuadraticClassNumberFormula

end Arxiv250300959
