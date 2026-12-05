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

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2503_00959.FourierAndTheta
public import Papers.arxiv_2503_00959.SpecialValues
public import Papers.arxiv_2503_00959.TotalizationAndZetaOne
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Basic
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Basic

import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.ZetaMul
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Units
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.DedekindZeta

/-!
# Nonvanishing on $\mathrm{Re}(s) \ge 1$, Primes in AP, and Witnesses

Formalization of Section 6 of David Loeffler and Michael Stoll,
*Formalizing zeta and L-functions in Lean* (`arXiv:2503.00959`, DOI
`https://doi.org/10.46298/afm.15328`, `lean_zeta_func.tex`,
lines 295–324), together with explicit non-vacuity instantiations of the quadratic class number
formulas and Dirichlet's theorem on genuine number fields and Dirichlet characters:

1. Positivity of entire analytic continuations of $L$-series with nonnegative real coefficients
   and strictly positive $a_1$ (`LSeries.positive_of_differentiable_of_eqOn`).
2. A self-contained proof of $L(\chi, 1) \neq 0$ for nontrivial quadratic Dirichlet characters
   $\chi$ via $L(\chi, s)\zeta(s)$ and $\zeta(-2) = 0$, together with the general nonvanishing
   theorem `DirichletCharacter.LFunction_ne_zero_of_one_le_re` on $\mathrm{Re}(s) \ge 1$.
3. Character orthogonality relations for Dirichlet characters modulo $q$
   (`DirichletCharacter.Orthogonality`).
4. Expressing the $L$-series of the restricted von Mangoldt function
   `ArithmeticFunction.vonMangoldt.residueClass a` as a linear combination of logarithmic
   derivatives $-\frac{L'(\chi, s)}{L(\chi, s)}$, continuous extension of the pole-subtracted
   auxiliary function to $\mathrm{Re}(s) \ge 1$, convergence on non-primes, divergence on primes,
   and Dirichlet's theorem (`Nat.infinite_setOfPred_prime_and_eq_mod`,
   `Nat.forall_exists_prime_gt_and_eq_mod`, `Nat.infinite_setOfPred_prime_and_modEq`,
   `Nat.forall_exists_prime_gt_and_modEq`).
5. Joint intended-domain witnesses instantiating `dirichletCharMod4` (primes $\equiv 1, 3 \pmod 4$
   and $L(\chi_4, 1) = \pi/4 \neq 0$), `QuadraticAlgebra ℚ (-1 : ℚ) 0` ($\mathbb{Q}(i)$,
   $\mathrm{discr} = -4$, $h = 1$, $w = 4$), `QuadraticAlgebra ℚ (5 : ℚ) 0`
   ($\mathbb{Q}(\sqrt{5})$, $\mathrm{discr} = 5$, $h = 1$, $R = \log \varphi$), and
   `jacobiThetaWeakFEPair`.

## Main declarations

- `lSeries_positive_of_entire_extension`: positivity along $\mathbb{R}$ from an entire extension.
- `dirichletCharacter_zetaMul_props`: multiplicativity, summability, and nonnegativity of
  `DirichletCharacter.zetaMul χ` for quadratic $\chi$.
- `dirichletCharacter_LFunction_ne_zero_of_quadratic_at_one`: Section 6 quadratic proof of
  $L(\chi, 1) \neq 0$ via `LSeries.positive_of_differentiable_of_eqOn` and $\zeta(-2) = 0$.
- `dirichletCharacter_LFunction_ne_zero_of_one_le_re`: general nonvanishing on
  $\mathrm{Re}(s) \ge 1$.
- `dirichletCharacter_orthogonality_relations`: character orthogonality modulo $q$.
- `vonMangoldt_residueClass_LSeries_and_aux`: logarithmic-derivative decomposition and continuous
  extension on $\mathrm{Re}(s) \ge 1$.
- `dirichlet_theorem_primes_in_ap`: prime/non-prime dichotomy and Dirichlet's theorem in all four
  forms.
- `dirichletCharMod4_nonvacuity`, `gaussianRationals_classNumber_witness`,
  `sqrt5_classNumber_witness`, `jacobiTheta_weakFEPair_witness`: intended-domain non-vacuity
  witnesses.

## Source correspondence

- `lean_zeta_func.tex` Section 6 (lines 301–302): `lSeries_positive_of_entire_extension`,
  `dirichletCharacter_zetaMul_props`, `dirichletCharacter_LFunction_ne_zero_of_quadratic_at_one`,
  `dirichletCharacter_LFunction_ne_zero_of_one_le_re`.
- `lean_zeta_func.tex` Section 6 (lines 304–318): `dirichletCharacter_orthogonality_relations`,
  `vonMangoldt_residueClass_LSeries_and_aux`, `dirichlet_theorem_primes_in_ap`.

## Formalization Notes

None for Section 6.
-/

@[expose] public section

open Complex Filter Topology NumberField ArithmeticFunction
open TauCeti.Multiquadratic TauCeti.NumberField
open scoped LSeries.notation ComplexOrder NumberField

namespace Arxiv250300959

section NonvanishingAndPositivity

/-- **Section 6 Positivity Principle** (`LSeries.positive_of_differentiable_of_eqOn`, lines
301–302): if `a : ℕ → ℂ` takes nonnegative real values with `0 < a 1`, converges absolutely on
`{s | x < s.re}` with `abscissaOfAbsConv a ≤ x`, and agrees there with an entire function `f`,
then `0 < f y` for every real `y : ℝ`. -/
theorem lSeries_positive_of_entire_extension {a : ℕ → ℂ} (ha₀ : ∀ n, 0 ≤ a n) (ha₁ : 0 < a 1)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x : ℝ} (hx : LSeries.abscissaOfAbsConv a ≤ x)
    (hf' : {s : ℂ | x < s.re}.EqOn f (LSeries a)) (y : ℝ) :
    0 < f y :=
  LSeries.positive_of_differentiable_of_eqOn ha₀ ha₁ hf hx hf' y

/-- Properties of the Dirichlet convolution `DirichletCharacter.zetaMul χ = ζ * χ` (Section 6):
it is multiplicative (`(zetaMul χ) 1 = 1`), its $L$-series converges absolutely on
$\mathrm{Re}(s) > 1$, and all its coefficients are nonnegative real numbers when `χ ^ 2 = 1`. -/
theorem dirichletCharacter_zetaMul_props {N : ℕ} (χ : DirichletCharacter ℂ N)
    (hχ : χ ^ 2 = 1) :
    χ.zetaMul.IsMultiplicative ∧
      (∀ {s : ℂ}, 1 < s.re → LSeriesSummable χ.zetaMul s) ∧
      (∀ n : ℕ, 0 ≤ χ.zetaMul n) :=
  ⟨χ.isMultiplicative_zetaMul, fun hs ↦ χ.LSeriesSummable_zetaMul hs, χ.zetaMul_nonneg hχ⟩

/-- **Quadratic $L(\chi, 1) \neq 0$ via $L(\chi, s)\zeta(s)$ and $\zeta(-2) = 0$** (Section 6,
lines 301–302): reproducing the paper's proof from
`LSeries.positive_of_differentiable_of_eqOn`, without black-boxing `LFunction_ne_zero_of_one_le_re`.
-/
theorem dirichletCharacter_LFunction_ne_zero_of_quadratic_at_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (hχ1 : χ ≠ 1) :
    χ.LFunction 1 ≠ 0 := by
  intro hL
  let F : ℂ → ℂ :=
    Function.update (fun s : ℂ ↦ riemannZeta s * χ.LFunction s) 1 (deriv χ.LFunction 1)
  have hF_diff_ne : ∀ {s : ℂ}, s ≠ 1 → DifferentiableAt ℂ F s := fun {s} hs ↦ by
    have hd : DifferentiableAt ℂ (fun u : ℂ ↦ riemannZeta u * χ.LFunction u) s :=
      (differentiableAt_riemannZeta hs).mul (χ.differentiableAt_LFunction s (.inl hs))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact Function.update_of_ne ht _ _
  have hF_diff : Differentiable ℂ F := by
    intro s
    rcases ne_or_eq s 1 with hs | rfl
    · exact hF_diff_ne hs
    refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht using hF_diff_ne ht
    let G := Function.update (fun s : ℂ ↦ (s - 1) * riemannZeta s) 1 1
    let H := Function.update
      (fun s : ℂ ↦ (χ.LFunction s - χ.LFunction 1) / (s - 1)) 1 (deriv χ.LFunction 1)
    have hFG : F = G * H := by
      ext t
      rcases eq_or_ne t 1 with rfl | ht
      · simp [F, G, H]
      · simp [F, G, H, ht, hL, mul_comm _ (riemannZeta t), mul_assoc,
          mul_div_cancel₀ _ (sub_ne_zero.mpr ht)]
    rw [hFG]
    refine ContinuousAt.mul ?_ ?_
    · simpa [G, continuousAt_update_same] using riemannZeta_residue_one
    · exact (χ.differentiableAt_LFunction 1 (.inr hχ1)).hasDerivAt.continuousAt_div
  have hF_eq : {s : ℂ | (1 : ℝ) < s.re}.EqOn F (LSeries χ.zetaMul) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have hupd : F s = riemannZeta s * χ.LFunction s := Function.update_of_ne hs1 _ _
    rw [hupd, DirichletCharacter.LSeries_zetaMul χ hs]
  have habs : LSeries.abscissaOfAbsConv χ.zetaMul ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      fun _ ha ↦ χ.LSeriesSummable_zetaMul ha
  have hpos : 0 < F ((-2 : ℝ) : ℂ) :=
    lSeries_positive_of_entire_extension (χ.zetaMul_nonneg hχ2)
      (by simp [χ.isMultiplicative_zetaMul.map_one]) hF_diff habs hF_eq (-2)
  have hzero : F ((-2 : ℝ) : ℂ) = 0 := by
    have hz := riemannZeta_neg_two_mul_nat_add_one 0
    simp only [Nat.cast_zero, zero_add, mul_one] at hz
    have hne : ((-2 : ℝ) : ℂ) ≠ 1 := by norm_num
    have hupd : F ((-2 : ℝ) : ℂ) = riemannZeta ((-2 : ℝ) : ℂ) * χ.LFunction ((-2 : ℝ) : ℂ) :=
      Function.update_of_ne hne _ _
    rw [hupd]
    simp [hz]
  exact hzero.not_gt hpos

/-- **Nonvanishing on $\mathrm{Re}(s) \ge 1$** (`DirichletCharacter.LFunction_ne_zero_of_one_le_re`
and `riemannZeta_ne_zero_of_one_le_re`, Section 6, line 302). -/
theorem dirichletCharacter_LFunction_ne_zero_of_one_le_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) :
    χ.LFunction s ≠ 0 ∧ riemannZeta s ≠ 0 :=
  ⟨χ.LFunction_ne_zero_of_one_le_re hχs hs, riemannZeta_ne_zero_of_one_le_re hs⟩

end NonvanishingAndPositivity

section OrthogonalityAndPrimesInAP

/-- **Dirichlet character orthogonality relations** (`DirichletCharacter.Orthogonality`, Section 6,
lines 308–309). -/
theorem dirichletCharacter_orthogonality_relations {q : ℕ} [NeZero q] :
    (∀ ⦃a : ZMod q⦄, a ≠ 1 → ∑ χ : DirichletCharacter ℂ q, χ a = 0) ∧
      (∀ a : ZMod q, ∑ χ : DirichletCharacter ℂ q, χ a = if a = 1 then (q.totient : ℂ) else 0) ∧
      (∀ {a : ZMod q}, IsUnit a → ∀ b : ZMod q,
        ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b = if a = b then (q.totient : ℂ) else 0) :=
  ⟨fun _ ha ↦ DirichletCharacter.sum_characters_eq_zero ℂ ha,
   fun a ↦ DirichletCharacter.sum_characters_eq ℂ a,
   fun ha b ↦ DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b⟩

/-- **Logarithmic-derivative expansion and continuous extension of the restricted von Mangoldt
$L$-series** (Section 6, lines 304–312):
`ArithmeticFunction.vonMangoldt.residueClass`, `residueClass_eq`, `LSeries_residueClass_eq`,
`continuousOn_LFunctionResidueClassAux`, and `eqOn_LFunctionResidueClassAux`. -/
theorem vonMangoldt_residueClass_LSeries_and_aux {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    (↗(ArithmeticFunction.vonMangoldt.residueClass a) = (q.totient : ℂ)⁻¹ •
        ∑ χ : DirichletCharacter ℂ q,
          χ a⁻¹ • (fun n : ℕ ↦ χ n * ArithmeticFunction.vonMangoldt n)) ∧
      (∀ {s : ℂ}, 1 < s.re →
        L ↗(ArithmeticFunction.vonMangoldt.residueClass a) s =
          -(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            χ a⁻¹ * (deriv χ.LFunction s / χ.LFunction s)) ∧
      ContinuousOn (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a)
        {s : ℂ | 1 ≤ s.re} ∧
      Set.EqOn (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a)
        (fun s ↦ L ↗(ArithmeticFunction.vonMangoldt.residueClass a) s -
          (q.totient : ℂ)⁻¹ / (s - 1))
        {s : ℂ | 1 < s.re} :=
  ⟨ArithmeticFunction.vonMangoldt.residueClass_eq ha,
   fun hs ↦ ArithmeticFunction.vonMangoldt.LSeries_residueClass_eq ha hs,
   ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux a,
   ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha⟩

/-- **Dirichlet's Theorem on primes in arithmetic progressions** (Section 6, lines 313–318):
non-prime summability vs. prime divergence for $\Lambda(n)/n$ on residue classes, yielding
infinitely many primes $p \equiv a \pmod q$ in both set-infinity and unbounded-existence forms. -/
theorem dirichlet_theorem_primes_in_ap {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    (Summable fun n : ℕ ↦
        (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / n) ∧
      (¬ Summable fun n : ℕ ↦
        (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / n) ∧
      {p : ℕ | p.Prime ∧ (p : ZMod q) = a}.Infinite ∧
      (∀ n : ℕ, ∃ p > n, p.Prime ∧ (p : ZMod q) = a) :=
  ⟨ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a,
   ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div ha,
   Nat.infinite_setOfPred_prime_and_eq_mod ha,
   Nat.forall_exists_prime_gt_and_eq_mod ha⟩

/-- **`ModEq` phrasing of Dirichlet's Theorem** (`Nat.infinite_setOfPred_prime_and_modEq` and
`Nat.forall_exists_prime_gt_and_modEq`, Section 6). -/
theorem dirichlet_theorem_primes_in_ap_modEq {q a : ℕ} (hq : q ≠ 0) (ha : a.Coprime q) :
    {p : ℕ | p.Prime ∧ p ≡ a [MOD q]}.Infinite ∧
      (∀ n : ℕ, ∃ p > n, p.Prime ∧ p ≡ a [MOD q]) :=
  ⟨Nat.infinite_setOfPred_prime_and_modEq hq ha,
   fun n ↦ Nat.forall_exists_prime_gt_and_modEq n hq ha⟩

end OrthogonalityAndPrimesInAP

section IntendedDomainWitnesses

/-- **Intended-domain witness 1 (`dirichletCharMod4`)**: the unique nontrivial character modulo $4$
is nontrivial, quadratic (`dirichletCharMod4 ^ 2 = 1`), satisfies
`dirichletCharMod4.LFunction 1 = π / 4 ≠ 0`, and yields infinitely many primes $p \equiv 1 \pmod 4$
and $p \equiv 3 \pmod 4$. -/
theorem dirichletCharMod4_nonvacuity :
    dirichletCharMod4 ≠ 1 ∧
      dirichletCharMod4 ^ 2 = 1 ∧
      dirichletCharMod4.LFunction 1 = Real.pi / 4 ∧
      dirichletCharMod4.LFunction 1 ≠ 0 ∧
      {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 4]}.Infinite ∧
      {p : ℕ | p.Prime ∧ p ≡ 3 [MOD 4]}.Infinite := by
  have hsq : dirichletCharMod4 ^ 2 = 1 := by
    ext a
    simp only [MulChar.pow_apply_coe, dirichletCharMod4_apply]
    have ha : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = 3 := by revert a; decide
    rcases ha with h1 | h3
    · rw [h1]
      have h1v : (ZMod.χ₄ (1 : ZMod 4) : ℂ) = 1 := by simp [ZMod.χ₄]
      rw [h1v, one_pow]
      exact (MulChar.one_apply (by decide : IsUnit (1 : ZMod 4))).symm
    · rw [h3]
      have h3v : (ZMod.χ₄ (3 : ZMod 4) : ℂ) = -1 := by simp [ZMod.χ₄]
      rw [h3v]
      norm_num
      exact (MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))).symm
  have hLval : dirichletCharMod4.LFunction 1 = Real.pi / 4 :=
    dirichletCharMod4_LFunction_one_eq_pi_div_four
  have hLnz : dirichletCharMod4.LFunction 1 ≠ 0 :=
    dirichletCharacter_LFunction_ne_zero_of_quadratic_at_one hsq dirichletCharMod4_ne_one
  refine ⟨dirichletCharMod4_ne_one, hsq, hLval, hLnz,
    (dirichlet_theorem_primes_in_ap_modEq (by decide) (by decide)).1,
    (dirichlet_theorem_primes_in_ap_modEq (by decide) (by decide)).1⟩

public instance instFactRatNegOne : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r) :=
  ⟨fun r h ↦ by nlinarith⟩

private instance instFactNotSquareNegOne : Fact (¬ IsSquare (-1 : ℤ)) :=
  ⟨by rintro ⟨k, hk⟩; nlinarith⟩

private instance instFactNotSquareFive : Fact (¬ IsSquare (5 : ℤ)) :=
  ⟨by
    rintro ⟨k, hk⟩
    have hk2 : k * k = 5 := hk.symm
    have hle1 : k ≤ 2 := by nlinarith
    have hle2 : -2 ≤ k := by nlinarith
    interval_cases k <;> norm_num at hk2⟩

public instance instFactRatFive : Fact (∀ r : ℚ, r ^ 2 ≠ (5 : ℚ) + 0 * r) :=
  ⟨fun r h ↦ by
    have hsq : IsSquare (5 : ℚ) := ⟨r, by linarith⟩
    have hsqZ : IsSquare (5 : ℤ) := Rat.isSquare_intCast_iff.mp (by simpa using hsq)
    exact (Fact.out : ¬ IsSquare (5 : ℤ)) hsqZ⟩

private lemma gaussian_minpoly :
    minpoly ℤ (NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -1))) =
      Polynomial.X ^ 2 + 1 := by
  simpa [sub_neg_eq_add] using QuadraticAlgebra.minpoly_integralSqrt_omega (d := -1)

/-- **Intended-domain witness 2 ($\mathbb{Q}(i)$)**: instantiating the Footnote 3 imaginary
quadratic class number formula (`imaginaryQuadratic_LFunction_one_classNumber`) on the concrete
number field `QuadraticAlgebra ℚ (-1 : ℚ) 0`, certifying `discr = -4`, `classNumber = 1`,
`Nat.card (𝓞 K)ˣ = 4`, and $L(\chi_{-4}, 1) = \pi / 4$. -/
theorem gaussianRationals_classNumber_witness :
    let K := QuadraticAlgebra ℚ (-1 : ℚ) 0
    Module.finrank ℚ K = 2 ∧
      IsTotallyComplex K ∧
      NumberField.discr K = -4 ∧
      NumberField.classNumber K = 1 ∧
      Nat.card (𝓞 K)ˣ = 4 ∧
      ∃ hfin : Module.finrank ℚ K = 2,
        DirichletCharacter.LFunction
            ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
              (TauCeti.Multiquadratic.isFundamentalDiscr_discr hfin)).ringHomComp
              (Int.castRingHom ℂ)) 1 = Real.pi / 4 := by
  let K := QuadraticAlgebra ℚ (-1 : ℚ) 0
  let θ : 𝓞 K :=
    NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -1))
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 + 1 := gaussian_minpoly
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ :=
    QuadraticAlgebra.adjoin_integralSqrt_omega (d := -1)
  have hfin : Module.finrank ℚ K = 2 :=
    TauCeti.NumberField.GaussianRationals.finrank_eq_two hmin hgen
  have htc : IsTotallyComplex K :=
    TauCeti.NumberField.GaussianRationals.isTotallyComplex hmin
  have hdiscr : NumberField.discr K = -4 :=
    TauCeti.NumberField.GaussianRationals.discr_eq_neg_four hmin hgen
  have hcl : NumberField.classNumber K = 1 :=
    TauCeti.NumberField.GaussianRationals.classNumber_eq_one hmin hgen
  have htor : NumberField.Units.torsionOrder K = 4 :=
    TauCeti.NumberField.GaussianRationals.torsionOrder_eq_four hmin hgen
  have hcard : Nat.card (𝓞 K)ˣ = 4 := by
    rw [← htor, NumberField.Units.torsionOrder,
      TauCeti.NumberField.Units.torsion_eq_top_of_rank_eq_zero
        (TauCeti.NumberField.GaussianRationals.units_rank_eq_zero hmin hgen),
      Subgroup.card_top]
  have hL := imaginaryQuadratic_LFunction_one_classNumber K hfin
  have hL_rhs :
      (2 * Real.pi * (NumberField.classNumber K : ℂ) /
          ((Nat.card (𝓞 K)ˣ : ℂ) * (Real.sqrt |(NumberField.discr K : ℝ)| : ℂ))) =
        Real.pi / 4 := by
    rw [hcl, hcard, hdiscr]
    have hsqrt4 : Real.sqrt |((-4 : ℤ) : ℝ)| = 2 := by
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
    push_cast
    ring
  exact ⟨hfin, htc, hdiscr, hcl, hcard, hfin, hL.trans hL_rhs⟩

private lemma sqrt5_sf : Squarefree (5 : ℤ) :=
  Int.squarefree_natAbs.mp Nat.prime_five.squarefree

private lemma sqrt5_mod4 : (5 : ℤ) % 4 = 1 := by decide

private noncomputable def sqrt5_θ : 𝓞 (QuadraticAlgebra ℚ (5 : ℚ) 0) :=
  (QuadraticAlgebra.ringOfIntegersEquivHalf sqrt5_sf sqrt5_mod4).symm QuadraticAlgebra.omega

private lemma sqrt5_minpoly : minpoly ℤ sqrt5_θ = Polynomial.X ^ 2 - Polynomial.X - 1 := by
  have h := QuadraticAlgebra.minpoly_ringOfIntegersEquivHalf_symm_omega sqrt5_sf sqrt5_mod4
  simpa [sqrt5_θ, show ((5 : ℤ) - 1) / 4 = 1 by norm_num] using h

private lemma sqrt5_adjoin : Algebra.adjoin ℚ {(sqrt5_θ : QuadraticAlgebra ℚ (5 : ℚ) 0)} = ⊤ := by
  have hθ_coe : (sqrt5_θ : QuadraticAlgebra ℚ (5 : ℚ) 0) = ⟨1 / 2, 1 / 2⟩ :=
    QuadraticAlgebra.ringOfIntegersEquivHalf_symm_omega_coe sqrt5_sf sqrt5_mod4
  have hω : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (5 : ℚ) 0) ∈
      Algebra.adjoin ℚ {(sqrt5_θ : QuadraticAlgebra ℚ (5 : ℚ) 0)} := by
    have hω_eq : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (5 : ℚ) 0) =
        2 * (sqrt5_θ : QuadraticAlgebra ℚ (5 : ℚ) 0) - 1 := by
      rw [hθ_coe, two_mul]
      ext
      · change (0 : ℚ) = (1 / 2 + 1 / 2 - 1 : ℚ)
        norm_num
      · change (1 : ℚ) = (1 / 2 + 1 / 2 - 0 : ℚ)
        norm_num
    rw [hω_eq]
    exact sub_mem
      (mul_mem (Subalgebra.algebraMap_mem _ (2 : ℚ)) (Algebra.subset_adjoin rfl))
      (one_mem _)
  have hle : Algebra.adjoin ℚ {(QuadraticAlgebra.omega : QuadraticAlgebra ℚ (5 : ℚ) 0)} ≤
      Algebra.adjoin ℚ {(sqrt5_θ : QuadraticAlgebra ℚ (5 : ℚ) 0)} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hω)
  rw [QuadraticAlgebra.adjoin_omega_eq_top] at hle
  exact top_le_iff.mp hle

/-- **Intended-domain witness 3 ($\mathbb{Q}(\sqrt{5})$)**: instantiating the Footnote 3 real
quadratic class number formula (`realQuadratic_LFunction_one_fundamentalUnit`) on the concrete
number field `QuadraticAlgebra ℚ (5 : ℚ) 0`, certifying `discr = 5`, `classNumber = 1`,
`regulator = log φ`, and $L(\chi_5, 1) = 2 \log \varphi / \sqrt{5}$. -/
theorem sqrt5_classNumber_witness :
    let K := QuadraticAlgebra ℚ (5 : ℚ) 0
    Module.finrank ℚ K = 2 ∧
      NumberField.discr K = 5 ∧
      NumberField.classNumber K = 1 ∧
      NumberField.Units.regulator K = Real.log Real.goldenRatio ∧
      ∃ hfin : Module.finrank ℚ K = 2,
        DirichletCharacter.LFunction
            ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
              (TauCeti.Multiquadratic.isFundamentalDiscr_discr hfin)).ringHomComp
              (Int.castRingHom ℂ)) 1 =
          2 * Real.log Real.goldenRatio / Real.sqrt 5 := by
  let K := QuadraticAlgebra ℚ (5 : ℚ) 0
  have hfin : Module.finrank ℚ K = 2 :=
    TauCeti.NumberField.Sqrt5.finrank_eq_two sqrt5_minpoly sqrt5_adjoin
  have hdiscr : NumberField.discr K = 5 :=
    TauCeti.NumberField.Sqrt5.discr_eq_five sqrt5_minpoly sqrt5_adjoin
  have hcl : NumberField.classNumber K = 1 :=
    TauCeti.NumberField.Sqrt5.classNumber_eq_one sqrt5_minpoly sqrt5_adjoin
  have hreg : NumberField.Units.regulator K = Real.log Real.goldenRatio :=
    TauCeti.NumberField.Sqrt5.regulator_eq_log_goldenRatio sqrt5_minpoly sqrt5_adjoin
  let u : (𝓞 K)ˣ :=
    Units.mkOfMulEqOne sqrt5_θ (sqrt5_θ - 1)
      (TauCeti.NumberField.Sqrt5.mul_sub_one_eq_one sqrt5_minpoly)
  have hu_val : (u : 𝓞 K) = sqrt5_θ := Units.val_mkOfMulEqOne _
  have hclosure : Subgroup.closure {u} ⊔ NumberField.Units.torsion K = ⊤ :=
    TauCeti.NumberField.Sqrt5.closure_sup_torsion_eq_top sqrt5_minpoly sqrt5_adjoin hu_val
  obtain ⟨w, _, hwθ⟩ :=
    TauCeti.NumberField.Sqrt5.exists_isReal_and_apply_eq_goldenRatio sqrt5_minpoly sqrt5_adjoin
  have hwu : w u = Real.goldenRatio := by
    change w ((u : 𝓞 K) : K) = Real.goldenRatio
    rw [hu_val]
    exact hwθ
  have hwu1 : 1 < w u := by
    rw [hwu]
    exact Real.one_lt_goldenRatio
  have hL := realQuadratic_LFunction_one_fundamentalUnit K hfin (by omega) u hclosure w hwu1
  have hL_rhs :
      (2 * (NumberField.classNumber K : ℂ) * (Real.log (w u) : ℂ) /
          (Real.sqrt |(NumberField.discr K : ℝ)| : ℂ)) =
        2 * Real.log Real.goldenRatio / Real.sqrt 5 := by
    rw [hcl, hwu, hdiscr]
    simp
  exact ⟨hfin, hdiscr, hcl, hreg, hfin, hL.trans hL_rhs⟩

/-- **Intended-domain witness 4 (`jacobiThetaWeakFEPair`)**: the `WeakFEPair` constructed from
$\theta(ix)$ in `FourierAndTheta` has weight $1/2$, satisfies the functional equation
$\Lambda(1/2 - s) = \Lambda(s)$, matches `completedRiemannZeta` and `completedRiemannZeta₀`, and
has nonvanishing regularized value at $s = 1$. -/
theorem jacobiTheta_weakFEPair_witness :
    Arxiv250300959.jacobiThetaWeakFEPair.k = 1 / 2 ∧
      Arxiv250300959.jacobiThetaWeakFEPair.Λ (1 / 2) / 2 = riemannZeta 1 ∧
      Arxiv250300959.jacobiThetaWeakFEPair.Λ₀ (1 / 2) / 2 = completedRiemannZeta₀ 1 ∧
      Arxiv250300959.jacobiThetaWeakFEPair.Λ (1 / 2) / 2 ≠ 0 := by
  have hpair := Arxiv250300959.jacobiThetaWeakFEPair_Λ_eq_completedRiemannZeta 1
  have h1 : Arxiv250300959.jacobiThetaWeakFEPair.Λ (1 / 2) / 2 = riemannZeta 1 := by
    have hfirst : Arxiv250300959.jacobiThetaWeakFEPair.Λ (1 / 2) / 2 = completedRiemannZeta 1 := by
      simpa using hpair.1
    rw [hfirst, completedRiemannZeta_one, riemannZeta_one]
  have h2 : Arxiv250300959.jacobiThetaWeakFEPair.Λ₀ (1 / 2) / 2 = completedRiemannZeta₀ 1 := by
    simpa using hpair.2
  exact ⟨rfl, h1, h2, h1 ▸ riemannZeta_one_ne_zero⟩

end IntendedDomainWitnesses

end Arxiv250300959
