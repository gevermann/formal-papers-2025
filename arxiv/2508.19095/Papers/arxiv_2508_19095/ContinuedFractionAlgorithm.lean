module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, Armin Mohammadioroojeh,
   "Approximating functions on ${\mathbb R}^+$ by exponential sums", arXiv:2508.19095,
   https://arxiv.org/abs/2508.19095, DOI: https://doi.org/10.1016/j.cam.2026.117756. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.MultipointPade.StieltjesCFrac
public import Papers.arxiv_2508_19095.MultipointPadeProblem
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Recursive Thiele–Stieltjes Continued-Fraction Algorithm for Multi-Point Padé Laplace Approximation

This module formalizes the recursive Thiele–Stieltjes continued-fraction algorithm and the complete
exponential-sum recovery pipeline, following Section 1 (`\label{page_algorithm}`) and Section 2
(`\label{section_Continued_Fractions}`) of Alexey Kuznetsov and Armin Mohammadioroojeh,
*Approximating functions on $\mathbb{R}^+$ by exponential sums* (`arXiv:2508.19095v2`), proved
under standard Lean axioms:
1. Finite-point linear fractional reduction $R(z) = a_1 / (1 + (z - z_1) R_1(z))$, the algebraic
   relation $R(z) - z_1 R(z) R_1(z) + z R(z) R_1(z) = a_1$, explicit power-series coefficient
   equations at $\infty$ (`LaplaceTransform.thieleStep_inftySeries_coeff_mul_zero`,
   `LaplaceTransform.thieleStep_inftySeries_coeff_const_eq`,
   `LaplaceTransform.thieleStep_inftySeries_coeff_neg_pow_eq`), and complex cocompact big-$O$
   asymptotic reduction equivalences in Case 1 ($b_0 = 0, b_1 \ne 0$) and Case 2 ($b_0 \ne 0$).
2. Terminal asymptotic order `LaplaceTransform.cfTerminalOrder`, its even parity and identity
   $K = 2 \lfloor n_\infty / 2 \rfloor$ when $p + n_\infty = 2 M$, alternating
   vanishing/non-vanishing parity of $\gamma_0^{(s)}$ across $0 \le s \le p$, exact degrees
   $[L - 1 / L]$ vs $[L / L]$ and asymptotic big-$O$ matching of `RatFunc.thieleBottomCFrac`, and
   the finite-point pole-avoidance equivalence.
3. The Laplace continued-fraction approximants `LaplaceTransform.laplaceContinuedFraction` and
   `LaplaceTransform.sectorContinuedFraction`, exact degree $[M - 1 / M]$, uniqueness, conjugation
   invariance, and real rationality
   (`LaplaceTransform.hasExactDegree_and_unique_real_laplaceContinuedFraction`), together with
   simple-pole residue recovery (`LaplaceTransform.simplePoleResidue`) yielding the exponential sum
   $\phi(x) = \sum_{j=1}^M c_j \mathrm{e}^{-\lambda_j x}$, Laplace partial-fraction matching,
   small-$x$ error $f(x) - \phi(x) = O(x^{n_\infty})$, and sectorial Laplace error
   $F(z) - R(z) = O(\|z\|^{-(n_\infty + 1)})$.
4. Identification of $R_p^*(w) = R_p(1 / w)$ with the canonical $[L / L]$ Baker Padé approximant at
   $0$ to $\sum_{j \ge 0} \gamma_j^{(p)} w^j$ via reciprocal Euler–Wallis continuants
   (`LaplaceTransform.isBakerPadeApprox_and_eval_inv_thieleBottomCFrac`).
5. Algorithmic verification on the worked degree-$[1/2]$ example
   (`LaplaceTransform.thieleMultipointPade_workedExample`) and joint intended-domain non-vacuity on
   `LaplaceTransform.dampedCosSinWitness`
   (`LaplaceTransform.laplaceContinuedFraction_dampedCosSinWitness`,
   `LaplaceTransform.sectorContinuedFraction_dampedCosSinWitness`).

## Main declarations

- `LaplaceTransform.evalAt_thieleStep_rel`, `LaplaceTransform.thieleStep_interp_reduction_iff`,
  `LaplaceTransform.thieleStep_inftySeries_coeff_mul_zero`,
  `LaplaceTransform.thieleStep_inftySeries_coeff_const_eq`,
  `LaplaceTransform.thieleStep_inftySeries_coeff_neg_pow_eq`,
  `LaplaceTransform.isBigO_thieleStep_case1_iff`, `LaplaceTransform.isBigO_thieleStep_case2_iff`
- `LaplaceTransform.cfTerminalOrder`, `LaplaceTransform.even_cfTerminalOrder`,
  `LaplaceTransform.cfTerminalOrder_eq_two_mul_div`,
  `LaplaceTransform.thieleAsympSeq_zero_eq_zero_of_even`,
  `LaplaceTransform.thieleAsympSeq_zero_ne_zero_of_odd`,
  `LaplaceTransform.isBigO_thieleBottomCFrac`,
  `LaplaceTransform.poleAvoidance_thieleMultipointPade_iff`
- `LaplaceTransform.laplaceContinuedFraction`, `LaplaceTransform.sectorContinuedFraction`,
  `LaplaceTransform.hasExactDegree_and_unique_real_laplaceContinuedFraction`,
  `LaplaceTransform.hasExactDegree_and_unique_real_sectorContinuedFraction`,
  `LaplaceTransform.simplePoleResidue`, `LaplaceTransform.expSum_recovery_of_denom_eq_prod`,
  `LaplaceTransform.laplace_and_expSum_approx_of_denom_eq_prod`
- `LaplaceTransform.bottomReciprocalNum`, `LaplaceTransform.bottomReciprocalDenom`,
  `LaplaceTransform.isBakerPadeApprox_and_eval_inv_thieleBottomCFrac`
- `LaplaceTransform.thieleMultipointPade_workedExample`,
  `LaplaceTransform.laplaceContinuedFraction_dampedCosSinWitness`,
  `LaplaceTransform.sectorContinuedFraction_dampedCosSinWitness`

## Source correspondence

- `revised_version.tex`, Section 1, Algorithm (i)–(v)
  (`\label{page_algorithm}`): `LaplaceTransform.laplaceContinuedFraction`,
  `LaplaceTransform.sectorContinuedFraction`,
  `LaplaceTransform.hasExactDegree_and_unique_real_sectorContinuedFraction`,
  `LaplaceTransform.simplePoleResidue`, `LaplaceTransform.expSum_recovery_of_denom_eq_prod`,
  `LaplaceTransform.laplace_and_expSum_approx_of_denom_eq_prod`.
- `revised_version.tex`, Section 2
  (`\label{section_Continued_Fractions}`, `\label{CF_transformation_finite}`,
  `\label{R1_conditions_at_zi2}`, `\label{R_R1}`, `\label{eqn_b_b1_1}`, `\label{eqn_b_b1_0}`,
  `\label{eqn_b_b1_n}`): `LaplaceTransform.evalAt_thieleStep_rel`,
  `LaplaceTransform.thieleStep_interp_reduction_iff`,
  `LaplaceTransform.thieleStep_inftySeries_coeff_mul_zero`,
  `LaplaceTransform.thieleStep_inftySeries_coeff_const_eq`,
  `LaplaceTransform.thieleStep_inftySeries_coeff_neg_pow_eq`,
  `LaplaceTransform.isBigO_thieleStep_case1_iff`, `LaplaceTransform.isBigO_thieleStep_case2_iff`.
- `revised_version.tex`, Section 2 (`\label{R_infty_gamma}`,
  `\label{CF_transformation_finite2}`, `\label{R_as_CF_ending_in_Rp}`, `\label{eqn_R_p_at_infty}`,
  `\label{eqn_R_p}`): `LaplaceTransform.isBigO_initAsympSeq_iff`,
  `LaplaceTransform.cfTerminalOrder`, `LaplaceTransform.even_cfTerminalOrder`,
  `LaplaceTransform.cfTerminalOrder_eq_two_mul_div`,
  `LaplaceTransform.thieleAsympSeq_zero_eq_zero_of_even`,
  `LaplaceTransform.thieleAsympSeq_zero_ne_zero_of_odd`,
  `LaplaceTransform.hasExactDegree_thieleBottomCFrac_of_even`,
  `LaplaceTransform.hasExactDegree_thieleBottomCFrac_of_odd`,
  `LaplaceTransform.isBigO_thieleBottomCFrac`,
  `LaplaceTransform.poleAvoidance_thieleMultipointPade_iff`,
  `LaplaceTransform.hasExactDegree_and_unique_real_laplaceContinuedFraction`.
- `revised_version.tex`, Section 2, Remark 1 (lines 473–477):
  `LaplaceTransform.bottomReciprocalNum`, `LaplaceTransform.bottomReciprocalDenom`,
  `LaplaceTransform.isBakerPadeApprox_and_eval_inv_thieleBottomCFrac`.
- `revised_version.tex`, Section 2 worked degree-$[1/2]$ example
  (`\label{R_conditions_at_zi}`–`\label{R2_cf_at_infty}`) and intended-domain verification:
  `LaplaceTransform.thieleMultipointPade_workedExample`,
  `LaplaceTransform.laplaceContinuedFraction_dampedCosSinWitness`,
  `LaplaceTransform.sectorContinuedFraction_dampedCosSinWitness`.
-/

public section

namespace Papers.arxiv_2508_19095

open Set Filter MeasureTheory Asymptotics
open scoped Topology Polynomial PowerSeries

namespace LaplaceTransform

open _root_.LaplaceTransform

/-! ### 1. Finite-Point Reduction and Asymptotic Coefficient Comparison at $\infty$ -/

section FiniteReductionAndSeries

private lemma thieleStep_eq_div_poly {F : Type*} [Field F] (z₁ a₁ : F) (R₁ : RatFunc F) :
    RatFunc.thieleStep z₁ a₁ R₁ =
      algebraMap F[X] (RatFunc F) (Polynomial.C a₁ * R₁.denom) /
        algebraMap F[X] (RatFunc F) (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num) := by
  rw [RatFunc.thieleStep_def]
  have hQ₁ : algebraMap F[X] (RatFunc F) R₁.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero R₁.denom_ne_zero
  have hden : 1 + (RatFunc.X - RatFunc.C z₁) * R₁ =
      algebraMap F[X] (RatFunc F) (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num) /
        algebraMap F[X] (RatFunc F) R₁.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom R₁, ← mul_div_assoc, one_add_div hQ₁]
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, ← map_mul, ← map_add]
  rw [hden, ← RatFunc.algebraMap_C, map_mul (algebraMap F[X] (RatFunc F)), div_div_eq_mul_div]

private lemma thieleDenomPoly_ne_zero_local {F : Type*} [Field F] {z₁ : F} {R₁ : RatFunc F}
    (hden : 1 + (RatFunc.X - RatFunc.C z₁) * R₁ ≠ 0) :
    R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num ≠ 0 := by
  intro h0
  apply hden
  have hQ₁ : algebraMap F[X] (RatFunc F) R₁.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero R₁.denom_ne_zero
  conv_lhs => rw [← RatFunc.num_div_denom R₁, ← mul_div_assoc, one_add_div hQ₁]
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, ← map_mul, ← map_add, h0,
    map_zero, zero_div]

/-- Pointwise bilinear relation $R(z) - z_1 R(z) R_1(z) + z R(z) R_1(z) = a_1$ satisfied by
`R = RatFunc.thieleStep z₁ a₁ R₁` whenever `R₁` has no pole at `z` and
`1 + (z - z₁) * RatFunc.evalAt z R₁ ≠ 0`. -/
theorem evalAt_thieleStep_rel {z₁ a₁ z : ℂ} {R₁ : RatFunc ℂ}
    (hR₁ : ¬ R₁.HasPoleAt z) (hden : 1 + (z - z₁) * RatFunc.evalAt z R₁ ≠ 0) :
    RatFunc.evalAt z (RatFunc.thieleStep z₁ a₁ R₁) -
        z₁ * RatFunc.evalAt z (RatFunc.thieleStep z₁ a₁ R₁) * RatFunc.evalAt z R₁ +
        z * RatFunc.evalAt z (RatFunc.thieleStep z₁ a₁ R₁) * RatFunc.evalAt z R₁ = a₁ := by
  rw [RatFunc.evalAt_thieleStep_of_ne hR₁ hden]
  have hfactor : a₁ / (1 + (z - z₁) * RatFunc.evalAt z R₁) -
      z₁ * (a₁ / (1 + (z - z₁) * RatFunc.evalAt z R₁)) * RatFunc.evalAt z R₁ +
      z * (a₁ / (1 + (z - z₁) * RatFunc.evalAt z R₁)) * RatFunc.evalAt z R₁ =
      a₁ / (1 + (z - z₁) * RatFunc.evalAt z R₁) *
        (1 + (z - z₁) * RatFunc.evalAt z R₁) := by ring
  rw [hfactor, div_mul_cancel₀ _ hden]

/-- Single-step finite-point interpolation reduction over $\mathbb{C}$ in terms of
`RatFunc.thieleInterpVal`: `RatFunc.thieleStep (z 0) (a 0) R₁` interpolates `a` without poles at
`p + 1` distinct nodes `z` iff `R₁` avoids a pole at `z 0` and interpolates
`RatFunc.thieleInterpVal z a 1 j.succ` without poles at `z j.succ` for all `j : Fin p`. -/
theorem thieleStep_interp_reduction_iff {p : ℕ} {z a : Fin (p + 1) → ℂ} {R₁ : RatFunc ℂ}
    (hz : Function.Injective z) (ha : ∀ j : Fin (p + 1), a j ≠ 0) :
    (∀ j : Fin (p + 1), ¬ (RatFunc.thieleStep (z 0) (a 0) R₁).HasPoleAt (z j) ∧
        RatFunc.evalAt (z j) (RatFunc.thieleStep (z 0) (a 0) R₁) = a j) ↔
      ¬ R₁.HasPoleAt (z 0) ∧
        ∀ j : Fin p, ¬ R₁.HasPoleAt (z j.succ) ∧
          RatFunc.evalAt (z j.succ) R₁ = RatFunc.thieleInterpVal z a 1 j.succ := by
  rw [RatFunc.thieleStep_interp_iff hz ha]
  refine and_congr_right' (forall_congr' fun j ↦ and_congr_right' ?_)
  rw [RatFunc.thieleInterpVal_succ_of_lt z a (Nat.zero_lt_succ p) j.succ,
    RatFunc.thieleInterpVal_zero, RatFunc.thieleInterpVal_zero]
  rfl

/-- Leading power-series coefficient relation $b_0 b_0^{(1)} = 0$ at $\infty$ between
`R = RatFunc.thieleStep z₁ a₁ R₁` and `R₁`. -/
theorem thieleStep_inftySeries_coeff_mul_zero {z₁ a₁ : ℂ} {R₁ : RatFunc ℂ}
    (hden : 1 + (RatFunc.X - RatFunc.C z₁) * R₁ ≠ 0)
    (hR : (RatFunc.thieleStep z₁ a₁ R₁).num.degree ≤ (RatFunc.thieleStep z₁ a₁ R₁).denom.degree)
    (hR₁ : R₁.num.degree ≤ R₁.denom.degree) :
    ((RatFunc.thieleStep z₁ a₁ R₁).inftySeries).coeff 0 * (R₁.inftySeries).coeff 0 = 0 := by
  have h0 := congrArg (PowerSeries.coeff 0) (RatFunc.inftySeries_thieleStep_mul_eq hden hR hR₁)
  simpa [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero] using h0

/-- Constant-term power-series coefficient relation
$b_0 - z_1 b_0 b_0^{(1)} + b_0 b_1^{(1)} + b_1 b_0^{(1)} = a_1$ at $\infty$ between
`R = RatFunc.thieleStep z₁ a₁ R₁` and `R₁`. -/
theorem thieleStep_inftySeries_coeff_const_eq {z₁ a₁ : ℂ} {R₁ : RatFunc ℂ}
    (hden : 1 + (RatFunc.X - RatFunc.C z₁) * R₁ ≠ 0)
    (hR : (RatFunc.thieleStep z₁ a₁ R₁).num.degree ≤ (RatFunc.thieleStep z₁ a₁ R₁).denom.degree)
    (hR₁ : R₁.num.degree ≤ R₁.denom.degree) :
    ((RatFunc.thieleStep z₁ a₁ R₁).inftySeries).coeff 0 -
        z₁ * ((RatFunc.thieleStep z₁ a₁ R₁).inftySeries).coeff 0 * (R₁.inftySeries).coeff 0 +
        ((RatFunc.thieleStep z₁ a₁ R₁).inftySeries).coeff 0 * (R₁.inftySeries).coeff 1 +
        ((RatFunc.thieleStep z₁ a₁ R₁).inftySeries).coeff 1 * (R₁.inftySeries).coeff 0 = a₁ := by
  set f := (RatFunc.thieleStep z₁ a₁ R₁).inftySeries
  set g := R₁.inftySeries
  have h1 := congrArg (PowerSeries.coeff 1) (RatFunc.inftySeries_thieleStep_mul_eq hden hR hR₁)
  have hexp : (1 - PowerSeries.C z₁ * PowerSeries.X) * f * g =
      f * g - PowerSeries.C z₁ * (PowerSeries.X * (f * g)) := by ring
  rw [hexp, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_one,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h1
  simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_X, reduceIte, mul_one] at h1
  linear_combination h1

/-- Higher-order power-series coefficient relation
$b_n - z_1 \sum_{i=0}^n b_{n-i} b_i^{(1)} + \sum_{i=0}^{n+1} b_{n+1-i} b_i^{(1)} = 0$ ($n \ge 1$)
at $\infty$ between `R = RatFunc.thieleStep z₁ a₁ R₁` and `R₁`. -/
theorem thieleStep_inftySeries_coeff_neg_pow_eq {z₁ a₁ : ℂ} {R₁ : RatFunc ℂ}
    (hden : 1 + (RatFunc.X - RatFunc.C z₁) * R₁ ≠ 0)
    (hR : (RatFunc.thieleStep z₁ a₁ R₁).num.degree ≤ (RatFunc.thieleStep z₁ a₁ R₁).denom.degree)
    (hR₁ : R₁.num.degree ≤ R₁.denom.degree) {n : ℕ} (hn : 1 ≤ n) :
    ((RatFunc.thieleStep z₁ a₁ R₁).inftySeries).coeff n -
        z₁ * (∑ i ∈ Finset.range (n + 1),
          ((RatFunc.thieleStep z₁ a₁ R₁).inftySeries).coeff (n - i) * (R₁.inftySeries).coeff i) +
        (∑ i ∈ Finset.range (n + 2),
          ((RatFunc.thieleStep z₁ a₁ R₁).inftySeries).coeff (n + 1 - i) *
            (R₁.inftySeries).coeff i) = 0 := by
  set f := (RatFunc.thieleStep z₁ a₁ R₁).inftySeries
  set g := R₁.inftySeries
  have h2 := congrArg (PowerSeries.coeff (n + 1))
    (RatFunc.inftySeries_thieleStep_mul_eq hden hR hR₁)
  have hexp : (1 - PowerSeries.C z₁ * PowerSeries.X) * f * g =
      f * g - PowerSeries.C z₁ * (PowerSeries.X * (f * g)) := by ring
  rw [hexp, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    ite_eq_right_iff.mpr (by omega), mul_zero,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect (fun i ↦ f.coeff i * g.coeff (n + 1 - i)) (n + 2),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect (fun i ↦ f.coeff i * g.coeff (n - i)) (n + 1)] at h2
  have href1 : ∀ i ∈ Finset.range (n + 2),
      f.coeff (n + 2 - 1 - i) * g.coeff (n + 1 - (n + 2 - 1 - i)) =
        f.coeff (n + 1 - i) * g.coeff i := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    rw [show n + 2 - 1 - i = n + 1 - i by omega, show n + 1 - (n + 1 - i) = i by omega]
  have href2 : ∀ i ∈ Finset.range (n + 1),
      f.coeff (n + 1 - 1 - i) * g.coeff (n - (n + 1 - 1 - i)) =
        f.coeff (n - i) * g.coeff i := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
  rw [Finset.sum_congr rfl href1, Finset.sum_congr rfl href2] at h2
  linear_combination h2

/-- Non-vanishing of the leading Case-1 coefficient $b_0^{(1)} = a_1 / b_1$ when $a_1 \ne 0$ and
$b_1 \ne 0$. -/
theorem thieleCase1Coeff_zero_ne_zero {F : Type*} [Field F] {z₁ a₁ : F} {b : ℕ → F}
    (ha₁ : a₁ ≠ 0) (hb1 : b 1 ≠ 0) :
    RatFunc.thieleCase1Coeff z₁ a₁ b 0 ≠ 0 := by
  rw [RatFunc.thieleCase1Coeff_zero]
  exact div_ne_zero ha₁ hb1

private lemma hasExactDegree_thieleStep_num_denom {z₁ a₁ : ℂ} {R₁ : RatFunc ℂ}
    (ha₁ : a₁ ≠ 0) (hpole : ¬ R₁.HasPoleAt z₁) :
    (RatFunc.thieleStep z₁ a₁ R₁).HasExactDegree R₁.denom.natDegree
      (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num).natDegree := by
  have hP₀ : Polynomial.C a₁ * R₁.denom ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr ha₁) R₁.denom_ne_zero
  have hQ₀ : R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num ≠ 0 :=
    thieleDenomPoly_ne_zero_local (RatFunc.one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt hpole)
  rw [thieleStep_eq_div_poly]
  exact RatFunc.hasExactDegree_of_isCoprime hP₀ hQ₀
    (RatFunc.isCoprime_thieleStep_num_denom ha₁ hpole) (Polynomial.natDegree_C_mul ha₁) rfl

private lemma natDegree_thieleDenom_of_not_proper {z₁ : ℂ} {R₁ : RatFunc ℂ}
    (hnot : ¬ R₁.num.degree ≤ R₁.denom.degree) :
    R₁.denom.natDegree < R₁.num.natDegree ∧
      (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num).natDegree =
        R₁.num.natDegree + 1 := by
  push Not at hnot
  have hP₁_ne : R₁.num ≠ 0 := fun h0 ↦ by simp [h0] at hnot
  have hdeg_lt : R₁.denom.natDegree < R₁.num.natDegree := by
    rwa [Polynomial.degree_eq_natDegree R₁.denom_ne_zero,
      Polynomial.degree_eq_natDegree hP₁_ne, Nat.cast_lt] at hnot
  have hprod_deg : ((Polynomial.X - Polynomial.C z₁) * R₁.num).natDegree =
      R₁.num.natDegree + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₁) hP₁_ne,
      Polynomial.natDegree_X_sub_C, add_comm]
  exact ⟨hdeg_lt,
    (Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega)).trans hprod_deg⟩

/-- Complex cocompact big-$O$ asymptotic equivalence at $\infty$ in Case 1 ($b_0 = 0$, $b_1 \ne 0$):
for $k \ge 1$, $a_1 \ne 0$, and `¬ R₁.HasPoleAt z₁`, matching the expansion of
`RatFunc.thieleStep z₁ a₁ R₁` up to $O(\|z\|^{-(k + 1)})$ with $\{b_1, \dots, b_k\}$ is equivalent
to matching the expansion of `R₁` up to $O(\|z\|^{-k})$ with
$\{b_0^{(1)}, \dots, b_{k-1}^{(1)}\}$ given by `RatFunc.thieleCase1Coeff z₁ a₁ b`. -/
theorem isBigO_thieleStep_case1_iff {z₁ a₁ : ℂ} {R₁ : RatFunc ℂ} {b : ℕ → ℂ} {k : ℕ}
    (hk : 1 ≤ k) (ha₁ : a₁ ≠ 0) (hpole : ¬ R₁.HasPoleAt z₁) (hb0 : b 0 = 0) (hb1 : b 1 ≠ 0) :
    ((fun z : ℂ ↦ RatFunc.evalAt z (RatFunc.thieleStep z₁ a₁ R₁) -
        ∑ j ∈ Finset.range (k + 1), b j * (z ^ j)⁻¹)
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ (k + 1))⁻¹)) ↔
    ((fun z : ℂ ↦ RatFunc.evalAt z R₁ -
        ∑ j ∈ Finset.range k, RatFunc.thieleCase1Coeff z₁ a₁ b j * (z ^ j)⁻¹)
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ k)⁻¹)) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_rhs => rw [hk_eq]
  rw [RatFunc.isBigO_evalAt_sub_sum_range_iff, RatFunc.isBigO_evalAt_sub_sum_range_iff]
  have hden := RatFunc.one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt hpole
  obtain ⟨hR_ne, hR_num_deg, hR_den_deg⟩ :=
    (RatFunc.hasExactDegree_iff _ _ _).mp (hasExactDegree_thieleStep_num_denom ha₁ hpole)
  constructor
  · rintro ⟨hR_prop, hR_coeff⟩
    have hR₁_prop : R₁.num.degree ≤ R₁.denom.degree := by
      by_contra hnot
      obtain ⟨hdeg_lt, hQ₀_deg⟩ := natDegree_thieleDenom_of_not_proper (z₁ := z₁) hnot
      have hc0 : ((RatFunc.thieleStep z₁ a₁ R₁).inftySeries).coeff 0 = 0 :=
        (hR_coeff 0 (Nat.zero_le _)).trans hb0
      have hlt_R := (RatFunc.coeff_zero_inftySeries_eq_zero_iff hR_prop).mp hc0
      have hc1 : ((RatFunc.thieleStep z₁ a₁ R₁).inftySeries).coeff 1 = 0 := by
        rw [RatFunc.coeff_one_inftySeries_of_degree_lt hlt_R, hR_den_deg, hQ₀_deg,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact hb1 ((hR_coeff 1 hk).symm.trans hc1)
    have hiff := RatFunc.coeff_inftySeries_thieleStep_case1_iff ha₁ hden hR_prop hR₁_prop
      hb0 hb1 (k - 1)
    exact ⟨hR₁_prop, hiff.mp fun j hj ↦ hR_coeff j (by omega)⟩
  · rintro ⟨hR₁_prop, hR₁_coeff⟩
    have hc0_ne : (R₁.inftySeries).coeff 0 ≠ 0 := by
      rw [hR₁_coeff 0 (Nat.zero_le _)]
      exact thieleCase1Coeff_zero_ne_zero ha₁ hb1
    have hnot_lt : ¬ R₁.num.degree < R₁.denom.degree :=
      mt (RatFunc.coeff_zero_inftySeries_eq_zero_iff hR₁_prop).mpr hc0_ne
    have hdeg_eq : R₁.num.degree = R₁.denom.degree := le_antisymm hR₁_prop (not_lt.mp hnot_lt)
    have hP₁_ne : R₁.num ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.degree_zero] at hdeg_eq
      exact R₁.denom_ne_zero (Polynomial.degree_eq_bot.mp hdeg_eq.symm)
    have hnat_eq : R₁.num.natDegree = R₁.denom.natDegree := by
      rw [Polynomial.degree_eq_natDegree hP₁_ne,
        Polynomial.degree_eq_natDegree R₁.denom_ne_zero] at hdeg_eq
      exact Nat.cast_inj.mp hdeg_eq
    have hdeg₁ : R₁.HasExactDegree R₁.denom.natDegree R₁.denom.natDegree := by
      rw [RatFunc.hasExactDegree_iff]
      exact ⟨fun h0 ↦ hP₁_ne (by simp [h0]), hnat_eq, rfl⟩
    have hdeg₀ := RatFunc.hasExactDegree_thieleStep_of_case1 ha₁ hpole hdeg₁
    rw [RatFunc.hasExactDegree_iff] at hdeg₀
    have hR_prop : (RatFunc.thieleStep z₁ a₁ R₁).num.degree ≤
        (RatFunc.thieleStep z₁ a₁ R₁).denom.degree := by
      have hP₀_ne : (RatFunc.thieleStep z₁ a₁ R₁).num ≠ 0 :=
        fun h0 ↦ hdeg₀.1 (by rw [← RatFunc.num_div_denom (RatFunc.thieleStep z₁ a₁ R₁), h0,
          map_zero, zero_div])
      rw [Polynomial.degree_eq_natDegree hP₀_ne,
        Polynomial.degree_eq_natDegree (RatFunc.thieleStep z₁ a₁ R₁).denom_ne_zero,
        hdeg₀.2.1, hdeg₀.2.2]
      exact Nat.cast_le.mpr (Nat.le_succ _)
    have hiff := RatFunc.coeff_inftySeries_thieleStep_case1_iff ha₁ hden hR_prop hR₁_prop
      hb0 hb1 (k - 1)
    exact ⟨hR_prop, fun j hj ↦ hiff.mpr hR₁_coeff j (by omega)⟩

/-- Complex cocompact big-$O$ asymptotic equivalence at $\infty$ in Case 2 ($b_0 \ne 0$): for
$k \ge 1$, $a_1 \ne 0$, and `¬ R₁.HasPoleAt z₁`, matching the expansion of
`RatFunc.thieleStep z₁ a₁ R₁` up to $O(\|z\|^{-k})$ with $\{b_0, \dots, b_{k-1}\}$ is equivalent to
matching the expansion of `R₁` up to $O(\|z\|^{-(k + 1)})$ with
$\{0, b_1^{(1)}, \dots, b_k^{(1)}\}$ given by `RatFunc.thieleCase2Coeff z₁ a₁ b`. -/
theorem isBigO_thieleStep_case2_iff {z₁ a₁ : ℂ} {R₁ : RatFunc ℂ} {b : ℕ → ℂ} {k : ℕ}
    (hk : 1 ≤ k) (ha₁ : a₁ ≠ 0) (hpole : ¬ R₁.HasPoleAt z₁) (hb0 : b 0 ≠ 0) :
    ((fun z : ℂ ↦ RatFunc.evalAt z (RatFunc.thieleStep z₁ a₁ R₁) -
        ∑ j ∈ Finset.range k, b j * (z ^ j)⁻¹)
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ k)⁻¹)) ↔
    ((fun z : ℂ ↦ RatFunc.evalAt z R₁ -
        ∑ j ∈ Finset.range (k + 1), RatFunc.thieleCase2Coeff z₁ a₁ b j * (z ^ j)⁻¹)
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ (k + 1))⁻¹)) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk_eq]
  rw [RatFunc.isBigO_evalAt_sub_sum_range_iff, RatFunc.isBigO_evalAt_sub_sum_range_iff]
  have hden := RatFunc.one_add_X_sub_C_mul_ne_zero_of_not_hasPoleAt hpole
  obtain ⟨hR_ne, hR_num_deg, hR_den_deg⟩ :=
    (RatFunc.hasExactDegree_iff _ _ _).mp (hasExactDegree_thieleStep_num_denom ha₁ hpole)
  constructor
  · rintro ⟨hR_prop, hR_coeff⟩
    have hR₁_prop : R₁.num.degree ≤ R₁.denom.degree := by
      by_contra hnot
      obtain ⟨hdeg_lt, hQ₀_deg⟩ := natDegree_thieleDenom_of_not_proper (z₁ := z₁) hnot
      have hlt_R : (RatFunc.thieleStep z₁ a₁ R₁).num.degree <
          (RatFunc.thieleStep z₁ a₁ R₁).denom.degree := by
        have hP₀_ne : (RatFunc.thieleStep z₁ a₁ R₁).num ≠ 0 :=
          fun h0 ↦ hR_ne (by rw [← RatFunc.num_div_denom (RatFunc.thieleStep z₁ a₁ R₁), h0,
            map_zero, zero_div])
        rw [Polynomial.degree_eq_natDegree hP₀_ne,
          Polynomial.degree_eq_natDegree (RatFunc.thieleStep z₁ a₁ R₁).denom_ne_zero,
          hR_num_deg, hR_den_deg, hQ₀_deg]
        exact Nat.cast_lt.mpr (by omega)
      have hc0 := (RatFunc.coeff_zero_inftySeries_eq_zero_iff hR_prop).mpr hlt_R
      exact hb0 ((hR_coeff 0 (Nat.zero_le _)).symm.trans hc0)
    have hiff := RatFunc.coeff_inftySeries_thieleStep_case2_iff ha₁ hden hR_prop hR₁_prop
      hb0 (k - 1)
    exact ⟨hR₁_prop, fun m hm ↦ hiff.mp hR_coeff m (by omega)⟩
  · rintro ⟨hR₁_prop, hR₁_coeff⟩
    have hc0 : (R₁.inftySeries).coeff 0 = 0 :=
      (hR₁_coeff 0 (Nat.zero_le _)).trans (RatFunc.thieleCase2Coeff_zero z₁ a₁ b)
    have hlt₁ : R₁.num.degree < R₁.denom.degree :=
      (RatFunc.coeff_zero_inftySeries_eq_zero_iff hR₁_prop).mp hc0
    have hR_prop : (RatFunc.thieleStep z₁ a₁ R₁).num.degree ≤
        (RatFunc.thieleStep z₁ a₁ R₁).denom.degree := by
      have hP₀_ne : (RatFunc.thieleStep z₁ a₁ R₁).num ≠ 0 :=
        fun h0 ↦ hR_ne (by rw [← RatFunc.num_div_denom (RatFunc.thieleStep z₁ a₁ R₁), h0,
          map_zero, zero_div])
      rw [Polynomial.degree_eq_natDegree hP₀_ne,
        Polynomial.degree_eq_natDegree (RatFunc.thieleStep z₁ a₁ R₁).denom_ne_zero,
        hR_num_deg, hR_den_deg]
      refine Nat.cast_le.mpr ?_
      rcases Nat.eq_zero_or_pos R₁.denom.natDegree with hd0 | hd_pos
      · have hnum0 : R₁.num = 0 := by
          by_contra hnum_ne
          rw [Polynomial.degree_eq_natDegree hnum_ne,
            Polynomial.degree_eq_natDegree R₁.denom_ne_zero, hd0, Nat.cast_lt] at hlt₁
          omega
        simp [hnum0, hd0]
      · set d := R₁.denom.natDegree
        have hcoeff1 : (R₁.inftySeries).coeff 1 = R₁.num.coeff (d - 1) := by
          rw [RatFunc.coeff_one_inftySeries_of_degree_lt hlt₁,
            ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
        have hnum_lt : R₁.num.natDegree < d := by
          by_cases hP₁ : R₁.num = 0
          · simpa [hP₁] using hd_pos
          · rwa [Polynomial.degree_eq_natDegree hP₁,
              Polynomial.degree_eq_natDegree R₁.denom_ne_zero, Nat.cast_lt] at hlt₁
        have hmul_coeff : ((Polynomial.X - Polynomial.C z₁) * R₁.num).coeff d =
            R₁.num.coeff (d - 1) := by
          have hd_sub : d = (d - 1) + 1 := by omega
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt hnum_lt]
          conv_lhs => rw [hd_sub, Polynomial.coeff_X_mul]
          ring
        have hQ₁_coeff : R₁.denom.coeff d = 1 := by
          rw [← Polynomial.leadingCoeff, R₁.monic_denom.leadingCoeff]
        have hQ₀_coeff_ne :
            (R₁.denom + (Polynomial.X - Polynomial.C z₁) * R₁.num).coeff d ≠ 0 := by
          rw [Polynomial.coeff_add, hQ₁_coeff, hmul_coeff, ← hcoeff1, hR₁_coeff 1 hk,
            RatFunc.thieleCase2Coeff_one]
          have hsum : 1 + (a₁ / b 0 - 1) = a₁ / b 0 := by ring
          rw [hsum]
          exact div_ne_zero ha₁ hb0
        exact Polynomial.le_natDegree_of_ne_zero hQ₀_coeff_ne
    have hiff := RatFunc.coeff_inftySeries_thieleStep_case2_iff ha₁ hden hR_prop hR₁_prop
      hb0 (k - 1)
    exact ⟨hR_prop, hiff.mpr fun m hm ↦ hR₁_coeff m (by omega)⟩

end FiniteReductionAndSeries

/-! ### 2. Terminal Asymptotic Order $K$, Alternating Leading-Term Parity, and Pole Avoidance -/

section TerminalOrderAndParity

/-- Equivalence between the post-zero asymptotic expansion
$\sum_{j=0}^{n_\infty - 1} \xi_j z^{-j-1} + O(\|z\|^{-(n_\infty + 1)})$ and the indexed expansion
$\sum_{j=0}^{n_\infty} \gamma_j z^{-j} + O(\|z\|^{-(n_\infty + 1)})$ with
`γ = RatFunc.initAsympSeq ξ`. -/
theorem isBigO_initAsympSeq_iff {n_inf : ℕ} (R : RatFunc ℂ) (ξ : Fin n_inf → ℂ) :
    ((fun z : ℂ ↦ RatFunc.evalAt z R - ∑ j : Fin n_inf, ξ j * (z ^ (j.1 + 1))⁻¹)
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ (n_inf + 1))⁻¹)) ↔
    ((fun z : ℂ ↦ RatFunc.evalAt z R -
        ∑ j ∈ Finset.range (n_inf + 1), RatFunc.initAsympSeq ξ j * (z ^ j)⁻¹)
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ (n_inf + 1))⁻¹)) := by
  have hsum : ∀ z : ℂ, ∑ j ∈ Finset.range (n_inf + 1), RatFunc.initAsympSeq ξ j * (z ^ j)⁻¹ =
      ∑ j : Fin n_inf, ξ j * (z ^ (j.1 + 1))⁻¹ := fun z ↦ by
    rw [Finset.sum_range_succ', RatFunc.initAsympSeq_zero, zero_mul, add_zero,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ RatFunc.initAsympSeq ξ (j + 1) * (z ^ (j + 1))⁻¹)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RatFunc.initAsympSeq_fin_succ]
  simp_rw [hsum]

/-- Terminal asymptotic expansion order $K$ at the bottom rational function $R_p$: equal to
$n_\infty$ when $p$ is even and $n_\infty - 1$ when $p$ is odd. -/
def cfTerminalOrder (p n_inf : ℕ) : ℕ :=
  if Even p then n_inf else n_inf - 1

theorem cfTerminalOrder_def (p n_inf : ℕ) :
    cfTerminalOrder p n_inf = if Even p then n_inf else n_inf - 1 := by rfl

@[simp, grind =]
theorem cfTerminalOrder_of_even {p : ℕ} (hp : Even p) (n_inf : ℕ) :
    cfTerminalOrder p n_inf = n_inf := by
  rw [cfTerminalOrder_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

@[simp, grind =]
theorem cfTerminalOrder_of_odd {p : ℕ} (hp : Odd p) (n_inf : ℕ) :
    cfTerminalOrder p n_inf = n_inf - 1 := by
  rw [cfTerminalOrder_def,
    ite_eq_right_iff.mpr fun hev ↦ absurd hp (Nat.not_odd_iff_even.mpr hev)]

/-- Whenever $p + n_\infty = 2 M$, the terminal order `cfTerminalOrder p n_inf` is an even integer.
-/
theorem even_cfTerminalOrder {M p n_inf : ℕ} (hdim : p + n_inf = 2 * M) :
    Even (cfTerminalOrder p n_inf) := by
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [cfTerminalOrder_of_even ⟨k, rfl⟩]
    exact ⟨M - k, by omega⟩
  · rw [cfTerminalOrder_of_odd ⟨k, rfl⟩]
    exact ⟨M - k - 1, by omega⟩

/-- Whenever $p + n_\infty = 2 M$, `cfTerminalOrder p n_inf = 2 * (n_inf / 2)`. -/
theorem cfTerminalOrder_eq_two_mul_div {M p n_inf : ℕ} (hdim : p + n_inf = 2 * M) :
    cfTerminalOrder p n_inf = 2 * (n_inf / 2) := by
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [cfTerminalOrder_of_even ⟨k, rfl⟩]; omega
  · rw [cfTerminalOrder_of_odd ⟨k, rfl⟩]; omega

/-- At every even Thiele step $s \le p$, the constant asymptotic coefficient $\gamma_0^{(s)}$
vanishes identically. -/
theorem thieleAsympSeq_zero_eq_zero_of_even {F : Type*} [Field F] {p n_inf : ℕ}
    (z α : Fin p → F) (ξ : Fin n_inf → F) {s : ℕ} (hs : s ≤ p) (hev : Even s) :
    RatFunc.thieleAsympSeq z α (RatFunc.initAsympSeq ξ) s 0 = 0 := by
  rcases hev with ⟨m, rfl⟩
  rcases m with _ | m
  · simp
  · rw [show m + 1 + (m + 1) = (2 * m + 1) + 1 by omega,
      RatFunc.thieleAsympSeq_succ_of_odd z α (RatFunc.initAsympSeq ξ) (by omega) ⟨m, rfl⟩,
      RatFunc.thieleCase2Coeff_zero]

/-- At every odd Thiele step $s \le p$, the constant asymptotic coefficient $\gamma_0^{(s)}$ is
nonzero whenever the diagonal Thiele values and even-step leading coefficients $\gamma_1^{(2m)}$
are nonzero. -/
theorem thieleAsympSeq_zero_ne_zero_of_odd {F : Type*} [Field F] {p n_inf : ℕ}
    {z a : Fin p → F} {ξ : Fin n_inf → F}
    (hα : ∀ k : Fin p, RatFunc.thieleDiagVal z a k ≠ 0)
    (hγ : ∀ r < p, Even r →
      RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) r 1 ≠ 0)
    {s : ℕ} (hs : s ≤ p) (hodd : Odd s) :
    RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) s 0 ≠ 0 := by
  rcases hodd with ⟨m, rfl⟩
  have hm : 2 * m < p := by omega
  have hev : Even (2 * m) := ⟨m, by omega⟩
  rw [RatFunc.thieleAsympSeq_succ_of_even z (RatFunc.thieleDiagVal z a)
      (RatFunc.initAsympSeq ξ) hm hev,
    RatFunc.thieleCase1Coeff_zero]
  exact div_ne_zero (hα ⟨2 * m, hm⟩) (hγ (2 * m) hm hev)

/-- When $p + n_\infty = 2 M$, $1 \le n_\infty$, and $n_\infty$ is even, the bottom Stieltjes
C-fraction `RatFunc.thieleBottomCFrac z a ξ` has exact degree
$[\lfloor n_\infty / 2 \rfloor - 1 / \lfloor n_\infty / 2 \rfloor]$. -/
theorem hasExactDegree_thieleBottomCFrac_of_even {F : Type*} [Field F] {M p n_inf : ℕ}
    {z a : Fin p → F} {ξ : Fin n_inf → F} (hdim : p + n_inf = 2 * M) (hn : 1 ≤ n_inf)
    (hn_ev : Even n_inf)
    (hd : ∀ j < 2 * (n_inf / 2),
      RatFunc.cfracPartialNum
        (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p) j ≠ 0) :
    (RatFunc.thieleBottomCFrac z a ξ).HasExactDegree (n_inf / 2 - 1) (n_inf / 2) := by
  rcases hn_ev with ⟨L, rfl⟩
  have hp_ev : Even p := ⟨M - L, by omega⟩
  have hL : 1 ≤ (L + L) / 2 := by omega
  rw [RatFunc.thieleBottomCFrac_def,
    thieleAsympSeq_zero_eq_zero_of_even z (RatFunc.thieleDiagVal z a) ξ le_rfl hp_ev]
  exact RatFunc.hasExactDegree_stieltjesCFracRatFunc_of_eq_zero hL hd

/-- When $p + n_\infty = 2 M$ and $n_\infty$ is odd, the bottom Stieltjes C-fraction
`RatFunc.thieleBottomCFrac z a ξ` has exact degree
$[\lfloor n_\infty / 2 \rfloor / \lfloor n_\infty / 2 \rfloor]$. -/
theorem hasExactDegree_thieleBottomCFrac_of_odd {F : Type*} [Field F] {M p n_inf : ℕ}
    {z a : Fin p → F} {ξ : Fin n_inf → F} (hdim : p + n_inf = 2 * M) (hn_odd : Odd n_inf)
    (hα : ∀ k : Fin p, RatFunc.thieleDiagVal z a k ≠ 0)
    (hγ : ∀ r < p, Even r →
      RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) r 1 ≠ 0)
    (hd : ∀ j < 2 * (n_inf / 2),
      RatFunc.cfracPartialNum
        (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p) j ≠ 0) :
    (RatFunc.thieleBottomCFrac z a ξ).HasExactDegree (n_inf / 2) (n_inf / 2) := by
  rcases hn_odd with ⟨L, rfl⟩
  have hp_odd : Odd p := ⟨M - L - 1, by omega⟩
  rw [RatFunc.thieleBottomCFrac_def]
  exact RatFunc.hasExactDegree_stieltjesCFracRatFunc_of_ne_zero _
    (thieleAsympSeq_zero_ne_zero_of_odd hα hγ le_rfl hp_odd) hd

/-- Complex cocompact big-$O$ asymptotic expansion of the bottom Stieltjes C-fraction $R_p(z)$ up to
order $K = \mathrm{cfTerminalOrder}\,p\,n_\infty$: when $p + n_\infty = 2 M$ and the first $K$
partial numerators are nonzero,
$R_p(z) - \sum_{j=0}^K \gamma_j^{(p)} z^{-j} = O(\|z\|^{-(K + 1)})$ as $z \to \infty$. -/
theorem isBigO_thieleBottomCFrac {M p n_inf : ℕ} {z a : Fin p → ℂ} {ξ : Fin n_inf → ℂ}
    (hdim : p + n_inf = 2 * M)
    (hd : ∀ j < 2 * (n_inf / 2),
      RatFunc.cfracPartialNum
        (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p) j ≠ 0) :
    (fun w : ℂ ↦ RatFunc.evalAt w (RatFunc.thieleBottomCFrac z a ξ) -
        ∑ j ∈ Finset.range (cfTerminalOrder p n_inf + 1),
          RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p j *
            (w ^ j)⁻¹)
      =O[cocompact ℂ] (fun w : ℂ ↦ (‖w‖ ^ (cfTerminalOrder p n_inf + 1))⁻¹) := by
  rw [cfTerminalOrder_eq_two_mul_div hdim, RatFunc.isBigO_evalAt_sub_sum_range_iff,
    RatFunc.thieleBottomCFrac_def]
  exact RatFunc.coeff_inftySeries_stieltjesCFracRatFunc (n_inf / 2) hd

/-- Explicit pole-avoidance equivalence for `RatFunc.thieleMultipointPade` over $\mathbb{C}$:
assuming distinct nodes `z` and nonzero diagonal values `RatFunc.thieleDiagVal z a k`, every tail
rational function $R_{k+1}$ avoids a pole at $z_k$ iff $R_p$ avoids a pole at the last node
$z_{p-1}$ (when $p > 0$) and for $k + 1 < p$ it is never the case that $R_{k+2}$ is pole-free at
$z_k$ with $R_{k+2}(z_k) = (z_{k+1} - z_k)^{-1}$. -/
theorem poleAvoidance_thieleMultipointPade_iff {p n_inf : ℕ} {z a : Fin p → ℂ} {ξ : Fin n_inf → ℂ}
    (hz : Function.Injective z) (hα : ∀ k : Fin p, RatFunc.thieleDiagVal z a k ≠ 0) :
    (∀ k : Fin p, ¬ (RatFunc.thieleStepRatFunc z a ξ (k.1 + 1)).HasPoleAt (z k)) ↔
      (∀ hp : 0 < p, ¬ (RatFunc.thieleBottomCFrac z a ξ).HasPoleAt
        (z ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)) ∧
      ∀ (k : ℕ) (hk : k + 1 < p),
        ¬ (¬ (RatFunc.thieleStepRatFunc z a ξ (k + 2)).HasPoleAt (z ⟨k, by omega⟩) ∧
            RatFunc.evalAt (z ⟨k, by omega⟩) (RatFunc.thieleStepRatFunc z a ξ (k + 2)) =
              (z ⟨k + 1, hk⟩ - z ⟨k, by omega⟩)⁻¹) :=
  RatFunc.not_hasPoleAt_thieleStepRatFunc_iff hz hα

end TerminalOrderAndParity

/-! ### 3. Laplace Continued-Fraction Construction and Exponential-Sum Recovery -/

section LaplaceContinuedFraction

/-- Continued-fraction rational approximant $R(z) \in \mathbb{C}(z)$ solving the multi-point Padé
Laplace problem for $f : \mathbb{R} \to \mathbb{R}$ at finite nodes `z : Fin p → ℂ` and asymptotic
coefficients `ξ : Fin n_inf → ℝ`. -/
noncomputable def laplaceContinuedFraction {p n_inf : ℕ} (f : ℝ → ℝ) (z : Fin p → ℂ)
    (ξ : Fin n_inf → ℝ) : RatFunc ℂ :=
  RatFunc.thieleMultipointPade z (fun j ↦ realLaplace f (z j)) (fun k ↦ (ξ k : ℂ))

theorem laplaceContinuedFraction_def {p n_inf : ℕ} (f : ℝ → ℝ) (z : Fin p → ℂ)
    (ξ : Fin n_inf → ℝ) :
    laplaceContinuedFraction f z ξ =
      RatFunc.thieleMultipointPade z (fun j ↦ realLaplace f (z j)) (fun k ↦ (ξ k : ℂ)) := by rfl

/-- Continued-fraction rational approximant specialized to the piecewise-linear sector-boundary
nodes `sectorBoundaryNode p A B`. -/
noncomputable def sectorContinuedFraction (p : ℕ) {n_inf : ℕ} (f : ℝ → ℝ) (A B : ℝ)
    (ξ : Fin n_inf → ℝ) : RatFunc ℂ :=
  laplaceContinuedFraction f (sectorBoundaryNode p A B) ξ

theorem sectorContinuedFraction_def (p : ℕ) {n_inf : ℕ} (f : ℝ → ℝ) (A B : ℝ)
    (ξ : Fin n_inf → ℝ) :
    sectorContinuedFraction p f A B ξ =
      laplaceContinuedFraction f (sectorBoundaryNode p A B) ξ := by rfl

/-- Exact degree $[M - 1 / M]$, multi-point Padé Laplace interpolation, uniqueness, conjugation
invariance, and real rationality of `laplaceContinuedFraction` when $1 \le M$, $p + n_\infty = 2 M$,
the nodes `z` are distinct and conjugate-symmetric under `Fin.rev`, and the Thiele–Stieltjes
non-degeneracy and pole-avoidance conditions hold. -/
theorem hasExactDegree_and_unique_real_laplaceContinuedFraction
    (M : ℕ) {p n_inf : ℕ} {f : ℝ → ℝ} {z : Fin p → ℂ} {ξ : Fin n_inf → ℝ}
    (hM : 1 ≤ M) (hdim : p + n_inf = 2 * M) (hz : Function.Injective z)
    (hz_symm : ∀ j : Fin p, z (Fin.rev j) = star (z j))
    (ha : ∀ (k i : Fin p), k ≤ i →
      RatFunc.thieleInterpVal z (fun j ↦ realLaplace f (z j)) k.1 i ≠ 0)
    (hγ : ∀ s < p, Even s →
      RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z (fun j ↦ realLaplace f (z j)))
        (RatFunc.initAsympSeq (fun k ↦ (ξ k : ℂ))) s 1 ≠ 0)
    (hd : ∀ j < 2 * (n_inf / 2),
      RatFunc.cfracPartialNum
        (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z (fun j ↦ realLaplace f (z j)))
          (RatFunc.initAsympSeq (fun k ↦ (ξ k : ℂ))) p) j ≠ 0)
    (hpole : ∀ k : Fin p,
      ¬ (RatFunc.thieleStepRatFunc z (fun j ↦ realLaplace f (z j)) (fun k ↦ (ξ k : ℂ))
          (k.1 + 1)).HasPoleAt (z k)) :
    (laplaceContinuedFraction f z ξ).HasExactDegree (M - 1) M ∧
      IsGeneralLaplaceMultipointPade M f z ξ (laplaceContinuedFraction f z ξ) ∧
      (∀ S : RatFunc ℂ,
        IsGeneralLaplaceMultipointPade M f z ξ S → S = laplaceContinuedFraction f z ξ) ∧
      TauCeti.RatFunc.mapRingEquiv Complex.conjAe.toRingEquiv (laplaceContinuedFraction f z ξ) =
        laplaceContinuedFraction f z ξ ∧
      (∀ m : ℕ, ((laplaceContinuedFraction f z ξ).num.coeff m).im = 0 ∧
        ((laplaceContinuedFraction f z ξ).denom.coeff m).im = 0) ∧
      (∀ x : ℝ, (RatFunc.evalAt (x : ℂ) (laplaceContinuedFraction f z ξ)).im = 0) ∧
      (∃ R_real : RatFunc ℝ, ofRealRatFuncHom R_real = laplaceContinuedFraction f z ξ) := by
  rw [laplaceContinuedFraction_def]
  obtain ⟨hdeg, hmp⟩ := RatFunc.hasExactDegree_and_isMultipointPade_thieleMultipointPade
    M hM hdim hz ha hγ hd hpole
  have hgen : IsGeneralLaplaceMultipointPade M f z ξ
      (RatFunc.thieleMultipointPade z (fun j ↦ realLaplace f (z j)) (fun k ↦ (ξ k : ℂ))) :=
    (isGeneralLaplaceMultipointPade_iff_isMultipointPade f z ξ _).mpr hmp
  obtain ⟨huniq, hreal⟩ := prop_unique_and_real_generalLaplaceMultipointPade
    (f := f) (ξ := ξ) hdim hz hz_symm
  obtain ⟨hfix, hcoeff, heval, hdesc⟩ := hreal hgen
  exact ⟨hdeg, hgen, fun S hS ↦ huniq hS hgen, hfix, hcoeff, heval, hdesc⟩

/-- Specialization of `hasExactDegree_and_unique_real_laplaceContinuedFraction` to the equidistant
conjugate-symmetric sector-boundary nodes `sectorBoundaryNode p A B` for $p \ge 2$ and $B > 0$. -/
theorem hasExactDegree_and_unique_real_sectorContinuedFraction
    (M : ℕ) {p n_inf : ℕ} {f : ℝ → ℝ} {A B : ℝ} {ξ : Fin n_inf → ℝ}
    (hM : 1 ≤ M) (hdim : p + n_inf = 2 * M) (hp : 2 ≤ p) (hB : 0 < B)
    (ha : ∀ (k i : Fin p), k ≤ i →
      RatFunc.thieleInterpVal (sectorBoundaryNode p A B)
        (fun j ↦ realLaplace f (sectorBoundaryNode p A B j)) k.1 i ≠ 0)
    (hγ : ∀ s < p, Even s →
      RatFunc.thieleAsympSeq (sectorBoundaryNode p A B)
        (RatFunc.thieleDiagVal (sectorBoundaryNode p A B)
          (fun j ↦ realLaplace f (sectorBoundaryNode p A B j)))
        (RatFunc.initAsympSeq (fun k ↦ (ξ k : ℂ))) s 1 ≠ 0)
    (hd : ∀ j < 2 * (n_inf / 2),
      RatFunc.cfracPartialNum
        (RatFunc.thieleAsympSeq (sectorBoundaryNode p A B)
          (RatFunc.thieleDiagVal (sectorBoundaryNode p A B)
            (fun j ↦ realLaplace f (sectorBoundaryNode p A B j)))
          (RatFunc.initAsympSeq (fun k ↦ (ξ k : ℂ))) p) j ≠ 0)
    (hpole : ∀ k : Fin p,
      ¬ (RatFunc.thieleStepRatFunc (sectorBoundaryNode p A B)
          (fun j ↦ realLaplace f (sectorBoundaryNode p A B j)) (fun k ↦ (ξ k : ℂ))
          (k.1 + 1)).HasPoleAt (sectorBoundaryNode p A B k)) :
    (sectorContinuedFraction p f A B ξ).HasExactDegree (M - 1) M ∧
      IsGeneralLaplaceMultipointPade M f (sectorBoundaryNode p A B) ξ
        (sectorContinuedFraction p f A B ξ) ∧
      (∀ S : RatFunc ℂ,
        IsGeneralLaplaceMultipointPade M f (sectorBoundaryNode p A B) ξ S →
          S = sectorContinuedFraction p f A B ξ) ∧
      TauCeti.RatFunc.mapRingEquiv Complex.conjAe.toRingEquiv
          (sectorContinuedFraction p f A B ξ) =
        sectorContinuedFraction p f A B ξ ∧
      (∀ m : ℕ, ((sectorContinuedFraction p f A B ξ).num.coeff m).im = 0 ∧
        ((sectorContinuedFraction p f A B ξ).denom.coeff m).im = 0) ∧
      (∀ x : ℝ, (RatFunc.evalAt (x : ℂ) (sectorContinuedFraction p f A B ξ)).im = 0) ∧
      (∃ R_real : RatFunc ℝ, ofRealRatFuncHom R_real = sectorContinuedFraction p f A B ξ) := by
  rw [sectorContinuedFraction_def]
  exact hasExactDegree_and_unique_real_laplaceContinuedFraction M hM hdim
    (injective_sectorBoundaryNode hB) (sectorBoundaryNode_rev hp A B) ha hγ hd hpole

/-- Partial-fraction residue coefficient $c_j = P(-\lambda_j) / Q'(-\lambda_j)$ associated to the
simple pole $-\lambda_j$ of a rational function `R : RatFunc ℂ`. -/
noncomputable def simplePoleResidue {M : ℕ} (R : RatFunc ℂ) (lam : Fin M → ℂ) (j : Fin M) : ℂ :=
  R.num.eval (-lam j) / R.denom.derivative.eval (-lam j)

theorem simplePoleResidue_def {M : ℕ} (R : RatFunc ℂ) (lam : Fin M → ℂ) :
    simplePoleResidue R lam =
      fun j ↦ R.num.eval (-lam j) / R.denom.derivative.eval (-lam j) := by rfl

@[simp, grind =]
theorem simplePoleResidue_apply {M : ℕ} (R : RatFunc ℂ) (lam : Fin M → ℂ) (j : Fin M) :
    simplePoleResidue R lam j = R.num.eval (-lam j) / R.denom.derivative.eval (-lam j) := by rfl

/-- Every residue `simplePoleResidue R lam j` is nonzero when `lam` is injective and
`R.denom = ∏ i : Fin M, (X + C (lam i))`. -/
theorem simplePoleResidue_ne_zero {M : ℕ} {R : RatFunc ℂ} {lam : Fin M → ℂ}
    (hlam : Function.Injective lam)
    (hdenom : R.denom = ∏ i : Fin M, (Polynomial.X + Polynomial.C (lam i))) (j : Fin M) :
    simplePoleResidue R lam j ≠ 0 := by
  rw [simplePoleResidue_apply]
  refine div_ne_zero ?_ (RatFunc.eval_derivative_denom_ne_zero_of_denom_eq_prod hlam hdenom j)
  intro hnum0
  have hden0 : R.denom.eval (-lam j) = 0 := by
    rw [hdenom, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rcases RatFunc.isCoprime_num_denom R with ⟨u, v, huv⟩
  have hev := congrArg (Polynomial.eval (-lam j)) huv
  simp [hnum0, hden0] at hev

/-- Simple-pole partial-fraction and exponential-sum recovery for `laplaceContinuedFraction`: when
`(laplaceContinuedFraction f z ξ).denom = ∏ j : Fin M, (X + C (lam j))` with distinct exponents
`lam`, the residues `c := simplePoleResidue (laplaceContinuedFraction f z ξ) lam` decompose the
rational approximant as `RatFunc.simplePoleSum c lam`, upgrade `IsGeneralLaplaceMultipointPade` to
`IsLaplaceMultipointPade`, identify `complexLaplace (expSum c lam) w` with
`RatFunc.evalAt w (laplaceContinuedFraction f z ξ)` whenever active modes satisfy
`0 < (w + lam j).re`, and transfer the small-$x$ Taylor expansion of $f$ to
$f(x) - \phi(x) = O(x^{n_\infty})$ as $x \to 0^+$. -/
theorem expSum_recovery_of_denom_eq_prod
    (M : ℕ) {p n_inf : ℕ} {f : ℝ → ℝ} {z : Fin p → ℂ} {ξ : Fin n_inf → ℝ} {lam : Fin M → ℂ}
    (hM : 1 ≤ M) (hdim : p + n_inf = 2 * M) (hz : Function.Injective z)
    (ha : ∀ (k i : Fin p), k ≤ i →
      RatFunc.thieleInterpVal z (fun j ↦ realLaplace f (z j)) k.1 i ≠ 0)
    (hγ : ∀ s < p, Even s →
      RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z (fun j ↦ realLaplace f (z j)))
        (RatFunc.initAsympSeq (fun k ↦ (ξ k : ℂ))) s 1 ≠ 0)
    (hd : ∀ j < 2 * (n_inf / 2),
      RatFunc.cfracPartialNum
        (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z (fun j ↦ realLaplace f (z j)))
          (RatFunc.initAsympSeq (fun k ↦ (ξ k : ℂ))) p) j ≠ 0)
    (hpole : ∀ k : Fin p,
      ¬ (RatFunc.thieleStepRatFunc z (fun j ↦ realLaplace f (z j)) (fun k ↦ (ξ k : ℂ))
          (k.1 + 1)).HasPoleAt (z k))
    (hlam : Function.Injective lam)
    (hdenom : (laplaceContinuedFraction f z ξ).denom =
      ∏ j : Fin M, (Polynomial.X + Polynomial.C (lam j))) :
    let R := laplaceContinuedFraction f z ξ
    let c := simplePoleResidue R lam
    R = RatFunc.simplePoleSum c lam ∧
      (∀ j : Fin M, c j ≠ 0) ∧
      IsLaplaceMultipointPade M f z ξ R ∧
      (∀ {w : ℂ}, (∀ j : Fin M, c j ≠ 0 → 0 < (w + lam j).re) →
        ¬ R.HasPoleAt w ∧ complexLaplace (expSum c lam) w = RatFunc.evalAt w R) ∧
      (((fun x : ℝ ↦ f x - ∑ j : Fin n_inf, ξ j * (x ^ j.1 / (j.1.factorial : ℝ)))
          =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf)) →
        ((fun x : ℝ ↦ (f x : ℂ) - expSum c lam x) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf))) := by
  dsimp only
  set R := laplaceContinuedFraction f z ξ
  set c := simplePoleResidue R lam
  obtain ⟨_, hmp⟩ := RatFunc.hasExactDegree_and_isMultipointPade_thieleMultipointPade
    M hM hdim hz ha hγ hd hpole
  have hgen : IsGeneralLaplaceMultipointPade M f z ξ R :=
    (isGeneralLaplaceMultipointPade_iff_isMultipointPade f z ξ R).mpr hmp
  rw [RatFunc.isMultipointPade_iff] at hmp
  have hR_sum : R = RatFunc.simplePoleSum c lam :=
    RatFunc.eq_simplePoleSum_of_denom_eq_prod hlam hdenom hmp.2.1
  have hc_ne : ∀ j : Fin M, c j ≠ 0 := simplePoleResidue_ne_zero hlam hdenom
  rw [isGeneralLaplaceMultipointPade_iff] at hgen
  have hlap_mp : IsLaplaceMultipointPade M f z ξ R := by
    rw [isLaplaceMultipointPade_iff]
    exact ⟨⟨c, lam, hR_sum⟩, hgen.2.1, hgen.2.2⟩
  refine ⟨hR_sum, hc_ne, hlap_mp, fun {w} hw ↦ ?_, fun hf_asymp ↦ ?_⟩
  · have hw_pos : ∀ j : Fin M, 0 < (w + lam j).re := fun j ↦ hw j (hc_ne j)
    have hw_ne : ∀ j : Fin M, w + lam j ≠ 0 := fun j h0 ↦ by
      have hpos := hw_pos j
      simp [h0] at hpos
    rw [hR_sum]
    exact ⟨RatFunc.not_hasPoleAt_simplePoleSum c lam hw_ne,
      (complexLaplace_expSum hw).trans (RatFunc.evalAt_simplePoleSum c lam hw_ne).symm⟩
  · have hasymp_sum := hgen.2.2
    rw [hR_sum] at hasymp_sum
    exact (isBigO_simplePoleSum_iff_isBigO_sub_expSum c lam hf_asymp).mp hasymp_sum

/-- Combined analytic Laplace and small-$x$ exponential-sum approximation guarantee for integrable
targets $f \in L^1(0, \infty)$: under the hypotheses of `expSum_recovery_of_denom_eq_prod`,
`IntegrableOn f (Ioi 0) volume`, and the right-hand Taylor expansion of $f$ at $0^+$, the recovered
exponential sum $\phi = \mathrm{expSum}\,c\,\lambda$ satisfies both
$f(x) - \phi(x) = O(x^{n_\infty})$ as $x \to 0^+$ and the sectorial Laplace error bound
$F(w) - R(w) = O(\|w\|^{-(n_\infty + 1)})$ uniformly on every closed right-half-plane sector
`Complex.closedSector θ` ($\theta \in (0, \pi / 2)$). -/
theorem laplace_and_expSum_approx_of_denom_eq_prod
    (M : ℕ) {p n_inf : ℕ} {f : ℝ → ℝ} {z : Fin p → ℂ} {ξ : Fin n_inf → ℝ} {lam : Fin M → ℂ}
    (hM : 1 ≤ M) (hdim : p + n_inf = 2 * M) (hz : Function.Injective z)
    (ha : ∀ (k i : Fin p), k ≤ i →
      RatFunc.thieleInterpVal z (fun j ↦ realLaplace f (z j)) k.1 i ≠ 0)
    (hγ : ∀ s < p, Even s →
      RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z (fun j ↦ realLaplace f (z j)))
        (RatFunc.initAsympSeq (fun k ↦ (ξ k : ℂ))) s 1 ≠ 0)
    (hd : ∀ j < 2 * (n_inf / 2),
      RatFunc.cfracPartialNum
        (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z (fun j ↦ realLaplace f (z j)))
          (RatFunc.initAsympSeq (fun k ↦ (ξ k : ℂ))) p) j ≠ 0)
    (hpole : ∀ k : Fin p,
      ¬ (RatFunc.thieleStepRatFunc z (fun j ↦ realLaplace f (z j)) (fun k ↦ (ξ k : ℂ))
          (k.1 + 1)).HasPoleAt (z k))
    (hlam : Function.Injective lam)
    (hdenom : (laplaceContinuedFraction f z ξ).denom =
      ∏ j : Fin M, (Polynomial.X + Polynomial.C (lam j)))
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hf_asymp : (fun x : ℝ ↦ f x - ∑ j : Fin n_inf, ξ j * (x ^ j.1 / (j.1.factorial : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf)) :
    let R := laplaceContinuedFraction f z ξ
    let c := simplePoleResidue R lam
    ((fun x : ℝ ↦ (f x : ℂ) - expSum c lam x) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf)) ∧
      ∀ {θ : ℝ}, θ ∈ Ioo 0 (Real.pi / 2) →
        (fun w : ℂ ↦ realLaplace f w - RatFunc.evalAt w R)
          =O[cocompact ℂ ⊓ 𝓟 (Complex.closedSector θ)]
            (fun w : ℂ ↦ (‖w‖ ^ (n_inf + 1))⁻¹) := by
  dsimp only
  obtain ⟨_, _, hlap_mp, _, hexp_O⟩ :=
    expSum_recovery_of_denom_eq_prod M hM hdim hz ha hγ hd hpole hlam hdenom
  rw [isLaplaceMultipointPade_iff] at hlap_mp
  refine ⟨hexp_O hf_asymp, fun {θ} hθ ↦ ?_⟩
  have hF := isBigO_realLaplace_sub_sum_closedSector hθ hf_int hf_asymp
  have hR : (fun w : ℂ ↦ RatFunc.evalAt w (laplaceContinuedFraction f z ξ) -
      ∑ j : Fin n_inf, (ξ j : ℂ) * (w ^ (j.1 + 1))⁻¹)
      =O[cocompact ℂ ⊓ 𝓟 (Complex.closedSector θ)]
        (fun w : ℂ ↦ (‖w‖ ^ (n_inf + 1))⁻¹) := hlap_mp.2.2.mono inf_le_left
  exact (hF.sub hR).congr_left fun w ↦ by ring

end LaplaceContinuedFraction

/-! ### 4. Identification of $R_p^*(z) = R_p(1 / z)$ as an $[L / L]$ Baker Padé Approximant -/

section BottomReciprocalPade

/-- Reciprocal numerator polynomial $P^*(w) = \mathrm{revPoly}_L(P_{2L}(w))$ of degree at most
$L = \lfloor n_\infty / 2 \rfloor$ associated to the bottom Stieltjes C-fraction $R_p$. -/
noncomputable def bottomReciprocalNum {p n_inf : ℕ} (z a : Fin p → ℂ) (ξ : Fin n_inf → ℂ) :
    ℂ[X] :=
  let γ_p := RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p
  let L := n_inf / 2
  RatFunc.revPoly L (RatFunc.eulerWallisNum (γ_p 0) (RatFunc.cfracPartialNum γ_p) (2 * L))

theorem bottomReciprocalNum_def {p n_inf : ℕ} (z a : Fin p → ℂ) (ξ : Fin n_inf → ℂ) :
    bottomReciprocalNum z a ξ =
      RatFunc.revPoly (n_inf / 2)
        (RatFunc.eulerWallisNum
          (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p 0)
          (RatFunc.cfracPartialNum
            (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p))
          (2 * (n_inf / 2))) := by rfl

/-- Reciprocal denominator polynomial $Q^*(w) = \mathrm{revPoly}_L(Q_{2L}(w))$ of degree at most
$L = \lfloor n_\infty / 2 \rfloor$ associated to the bottom Stieltjes C-fraction $R_p$. -/
noncomputable def bottomReciprocalDenom {p n_inf : ℕ} (z a : Fin p → ℂ) (ξ : Fin n_inf → ℂ) :
    ℂ[X] :=
  let γ_p := RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p
  let L := n_inf / 2
  RatFunc.revPoly L (RatFunc.eulerWallisDenom (RatFunc.cfracPartialNum γ_p) (2 * L))

theorem bottomReciprocalDenom_def {p n_inf : ℕ} (z a : Fin p → ℂ) (ξ : Fin n_inf → ℂ) :
    bottomReciprocalDenom z a ξ =
      RatFunc.revPoly (n_inf / 2)
        (RatFunc.eulerWallisDenom
          (RatFunc.cfracPartialNum
            (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p))
          (2 * (n_inf / 2))) := by rfl

/-- When the first $2 L$ ($L = \lfloor n_\infty / 2 \rfloor$) Stieltjes partial numerators of
$\gamma^{(p)}$ are nonzero, `(bottomReciprocalNum z a ξ, bottomReciprocalDenom z a ξ)` is a
canonical $[L / L]$ Baker Padé approximant at $0$ to $\sum_{j \ge 0} \gamma_j^{(p)} w^j$, and for
every $w \ne 0$ where $R_p$ avoids a pole at $w^{-1}$,
$R_p(1 / w) = P^*(w) / Q^*(w)$ with $Q^*(w) \ne 0$. -/
theorem isBakerPadeApprox_and_eval_inv_thieleBottomCFrac {p n_inf : ℕ} (z a : Fin p → ℂ)
    (ξ : Fin n_inf → ℂ)
    (hd : ∀ j < 2 * (n_inf / 2),
      RatFunc.cfracPartialNum
        (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p) j ≠ 0) :
    PowerSeries.IsBakerPadeApprox
        (PowerSeries.mk
          (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p))
        (n_inf / 2) (n_inf / 2) (bottomReciprocalNum z a ξ) (bottomReciprocalDenom z a ξ) ∧
      ∀ {w : ℂ}, w ≠ 0 → ¬ (RatFunc.thieleBottomCFrac z a ξ).HasPoleAt w⁻¹ →
        (bottomReciprocalDenom z a ξ).eval w ≠ 0 ∧
          RatFunc.evalAt w⁻¹ (RatFunc.thieleBottomCFrac z a ξ) =
            (bottomReciprocalNum z a ξ).eval w / (bottomReciprocalDenom z a ξ).eval w := by
  set γ_p := RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) p
  set L := n_inf / 2
  set d := RatFunc.cfracPartialNum γ_p
  set P := RatFunc.eulerWallisNum (γ_p 0) d (2 * L)
  set Q := RatFunc.eulerWallisDenom d (2 * L)
  rw [bottomReciprocalNum_def, bottomReciprocalDenom_def]
  refine ⟨RatFunc.isBakerPadeApprox_revPoly_stieltjesCFrac L hd, fun {w} hw hpole ↦ ?_⟩
  have hQ_mon := RatFunc.monic_eulerWallisDenom_even d L
  have hQ_nat := RatFunc.natDegree_eulerWallisDenom_even d L
  have hcop := RatFunc.isCoprime_eulerWallisNum_eulerWallisDenom (γ_p 0) d L hd
  have hbot_eq : RatFunc.thieleBottomCFrac z a ξ =
      algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q := by
    rw [RatFunc.thieleBottomCFrac_def, RatFunc.stieltjesCFracRatFunc_def]
  have hQ_inv_ne : Q.eval w⁻¹ ≠ 0 := by
    rwa [hbot_eq, RatFunc.hasPoleAt_div_algebraMap_iff_of_isCoprime hcop hQ_mon.ne_zero] at hpole
  have hQ_deg : Q.degree ≤ (L : WithBot ℕ) :=
    (Polynomial.degree_eq_natDegree hQ_mon.ne_zero).le.trans (by rw [hQ_nat])
  have hP_deg : P.degree ≤ (L : WithBot ℕ) := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · have hex := RatFunc.hasExactDegree_of_isCoprime hP0 hQ_mon.ne_zero hcop rfl hQ_nat
      rw [RatFunc.hasExactDegree_iff, ← RatFunc.stieltjesCFracRatFunc_def] at hex
      have hprop := (RatFunc.coeff_inftySeries_stieltjesCFracRatFunc L hd).1
      have hnum_ne : (RatFunc.stieltjesCFracRatFunc L (γ_p 0) d).num ≠ 0 :=
        fun h0 ↦ hex.1 (by rw [← RatFunc.num_div_denom (RatFunc.stieltjesCFracRatFunc L (γ_p 0) d),
          h0, map_zero, zero_div])
      rw [Polynomial.degree_eq_natDegree hnum_ne,
        Polynomial.degree_eq_natDegree (RatFunc.stieltjesCFracRatFunc L (γ_p 0) d).denom_ne_zero,
        hex.2.1, hex.2.2, Nat.cast_le] at hprop
      exact (Polynomial.degree_eq_natDegree hP0).le.trans (Nat.cast_le.mpr hprop)
  have hwinv_ne : w⁻¹ ≠ 0 := inv_ne_zero hw
  have hP_rev : (RatFunc.revPoly L P).eval w = ((w⁻¹) ^ L)⁻¹ * P.eval w⁻¹ := by
    simpa [inv_inv] using RatFunc.eval_revPoly_inv hwinv_ne hP_deg
  have hQ_rev : (RatFunc.revPoly L Q).eval w = ((w⁻¹) ^ L)⁻¹ * Q.eval w⁻¹ := by
    simpa [inv_inv] using RatFunc.eval_revPoly_inv hwinv_ne hQ_deg
  have hscale_ne : ((w⁻¹) ^ L)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero L hwinv_ne)
  refine ⟨by rw [hQ_rev]; exact mul_ne_zero hscale_ne hQ_inv_ne, ?_⟩
  rw [hbot_eq, RatFunc.evalAt_div_algebraMap hQ_inv_ne, hP_rev, hQ_rev,
    mul_div_mul_left _ _ hscale_ne]

end BottomReciprocalPade

/-! ### 5. Algorithmic Worked Example and Intended-Domain Non-Vacuity Verification -/

section AlgorithmicVerification

private lemma cfracPartialNum_one_eq {F : Type*} [Field F] {γ : ℕ → F} (h1 : γ 1 ≠ 0) :
    RatFunc.cfracPartialNum γ 1 = -γ 2 / γ 1 := by
  rw [RatFunc.cfracPartialNum_apply, RatFunc.cfracIterSeq_succ, RatFunc.cfracIterSeq_zero,
    RatFunc.cfracSeriesStep_apply, PowerSeries.coeff_C_mul]
  set g : F⟦X⟧ := PowerSeries.mk fun m ↦ γ (m + 1)
  have hg0 : PowerSeries.constantCoeff g = γ 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  have hmul_eq : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (hg0 ▸ h1)
  have hmul0 := congrArg (PowerSeries.coeff 0) hmul_eq
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    show g.coeff 0 = γ 1 from PowerSeries.coeff_mk 0 _,
    show (1 : F⟦X⟧).coeff 0 = 1 by simp [PowerSeries.coeff_one]] at hmul0
  have hinv0 : (g⁻¹).coeff 0 = (γ 1)⁻¹ := eq_inv_of_mul_eq_one_right hmul0
  have hmul1 := congrArg (PowerSeries.coeff 1) hmul_eq
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at hmul1
  simp only [Nat.sub_zero, Nat.sub_self, hinv0] at hmul1
  rw [show g.coeff 0 = γ 1 from PowerSeries.coeff_mk 0 _,
    show g.coeff 1 = γ 2 from PowerSeries.coeff_mk 1 _,
    show (1 : F⟦X⟧).coeff 1 = 0 by simp [PowerSeries.coeff_one]] at hmul1
  have hinv1 : (g⁻¹).coeff 1 = -γ 2 / (γ 1) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h1)]
    linear_combination γ 1 * hmul1 - inv_mul_cancel_right₀ h1 (γ 2)
  rw [hinv1]
  field_simp [h1]

private lemma complex_ne_zero_of_re {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 :=
  fun h0 ↦ h (by simp [h0])

private lemma complex_ne_zero_of_im {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 :=
  fun h0 ↦ h (by simp [h0])

private lemma thiele_two_two_hypotheses {z a ξ : Fin 2 → ℂ} {a11 γ10 γ11 γ21 γ22 d1 : ℂ}
    (hz : z 1 - z 0 ≠ 0) (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0)
    (ha11_eq : (z 1 - z 0)⁻¹ * (a 0 / a 1 - 1) = a11) (ha11_ne : a11 ≠ 0)
    (hξ0 : ξ 0 ≠ 0) (hγ10_eq : a 0 / ξ 0 = γ10)
    (hγ11_eq : -(ξ 0)⁻¹ * (ξ 0 + γ10 * (ξ 1 - z 0 * ξ 0)) = γ11)
    (hγ21_eq : a11 / γ10 - 1 = γ21) (hγ21_ne : γ21 ≠ 0)
    (hγ22_eq : -(γ10)⁻¹ * (γ11 + γ21 * (γ11 - z 1 * γ10)) = γ22)
    (hd1_eq : -γ22 / γ21 = d1) (hd1_ne : d1 ≠ 0)
    (hq1 : z 1 + d1 ≠ 0) (hq0 : z 0 + d1 ≠ 0)
    (hpole0 : γ21 ≠ (z 1 - z 0)⁻¹ * (z 0 + d1)) :
    Function.Injective z ∧
      (∀ (k i : Fin 2), k ≤ i → RatFunc.thieleInterpVal z a k.1 i ≠ 0) ∧
      (∀ s < 2, Even s →
        RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) s 1 ≠ 0) ∧
      (∀ j < 2 * (2 / 2),
        RatFunc.cfracPartialNum
          (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) 2) j ≠
            0) ∧
      (∀ k : Fin 2, ¬ (RatFunc.thieleStepRatFunc z a ξ (k.1 + 1)).HasPoleAt (z k)) := by
  have hz_ne : z 1 ≠ z 0 := sub_ne_zero.mp hz
  have hinj : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    · exact absurd hij.symm hz_ne
    · exact absurd hij hz_ne
  have h0_idx : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1_idx : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have ha11_val : RatFunc.thieleInterpVal z a 1 1 = a11 := by
    rw [RatFunc.thieleInterpVal_succ_of_lt z a (by omega : 0 < 2) 1,
      RatFunc.thieleInterpVal_zero, RatFunc.thieleInterpVal_zero, h0_idx, ha11_eq]
  have hγ1_0 : RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a)
      (RatFunc.initAsympSeq ξ) 1 0 = γ10 := by
    rw [RatFunc.thieleAsympSeq_succ_of_even _ _ _ (by omega : 0 < 2) Even.zero,
      RatFunc.thieleAsympSeq_zero, RatFunc.thieleCase1Coeff_zero,
      RatFunc.initAsympSeq_succ_of_lt ξ (by omega : 0 < 2), h0_idx, RatFunc.thieleDiagVal_apply,
      Fin.val_zero, RatFunc.thieleInterpVal_zero, hγ10_eq]
  have hγ1_1 : RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a)
      (RatFunc.initAsympSeq ξ) 1 1 = γ11 := by
    rw [RatFunc.thieleAsympSeq_succ_of_even _ _ _ (by omega : 0 < 2) Even.zero,
      RatFunc.thieleAsympSeq_zero, RatFunc.thieleCase1Coeff_succ, Finset.sum_range_one,
      RatFunc.thieleCase1Coeff_zero, Nat.sub_zero,
      RatFunc.initAsympSeq_succ_of_lt ξ (by omega : 0 < 2),
      RatFunc.initAsympSeq_succ_of_lt ξ (by omega : 1 < 2), h0_idx, h1_idx,
      RatFunc.thieleDiagVal_apply, Fin.val_zero, RatFunc.thieleInterpVal_zero, hγ10_eq, hγ11_eq]
  have hγ2_1 : RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a)
      (RatFunc.initAsympSeq ξ) 2 1 = γ21 := by
    rw [RatFunc.thieleAsympSeq_succ_of_odd _ _ _ (by omega : 1 < 2) ⟨0, rfl⟩,
      RatFunc.thieleCase2Coeff_one, hγ1_0, h1_idx, RatFunc.thieleDiagVal_apply, Fin.val_one,
      ha11_val, hγ21_eq]
  have hγ2_2 : RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a)
      (RatFunc.initAsympSeq ξ) 2 2 = γ22 := by
    rw [RatFunc.thieleAsympSeq_succ_of_odd _ _ _ (by omega : 1 < 2) ⟨0, rfl⟩,
      RatFunc.thieleCase2Coeff_add_two, Finset.Icc_self, Finset.sum_singleton,
      RatFunc.thieleCase2Coeff_one, hγ1_0, hγ1_1, h1_idx, RatFunc.thieleDiagVal_apply,
      Fin.val_one, ha11_val, hγ21_eq]
    exact hγ22_eq
  have hd0 : RatFunc.cfracPartialNum
      (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) 2) 0 =
      γ21 := by
    rw [RatFunc.cfracPartialNum_apply, RatFunc.cfracIterSeq_zero, hγ2_1]
  have hd1 : RatFunc.cfracPartialNum
      (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) 2) 1 =
      d1 := by
    rw [cfracPartialNum_one_eq (hγ2_1 ▸ hγ21_ne), hγ2_2, hγ2_1, hd1_eq]
  have hbot : RatFunc.thieleBottomCFrac z a ξ =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C γ21) /
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X + Polynomial.C d1) := by
    rw [RatFunc.thieleBottomCFrac_def, show (2 : ℕ) / 2 = 1 by rfl,
      thieleAsympSeq_zero_eq_zero_of_even z (RatFunc.thieleDiagVal z a) ξ le_rfl ⟨1, rfl⟩,
      RatFunc.stieltjesCFracRatFunc_one, hd0, hd1, map_zero, zero_add,
      ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
  have ha_all : ∀ (k i : Fin 2), k ≤ i → RatFunc.thieleInterpVal z a k.1 i ≠ 0 := by
    intro k i hki
    fin_cases k <;> fin_cases i
    · change RatFunc.thieleInterpVal z a 0 0 ≠ 0
      rw [RatFunc.thieleInterpVal_zero]; exact ha0
    · change RatFunc.thieleInterpVal z a 0 1 ≠ 0
      rw [RatFunc.thieleInterpVal_zero]; exact ha1
    · exact absurd hki (by decide)
    · change RatFunc.thieleInterpVal z a 1 1 ≠ 0
      exact ha11_val ▸ ha11_ne
  have hdiag_ne : ∀ k : Fin 2, RatFunc.thieleDiagVal z a k ≠ 0 := fun k ↦ by
    rw [RatFunc.thieleDiagVal_apply]; exact ha_all k k le_rfl
  have hγ_all : ∀ s < 2, Even s →
      RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) s 1 ≠ 0 := by
    intro s hs hev
    rcases hev with ⟨m, rfl⟩
    obtain rfl : m = 0 := by omega
    rw [Nat.add_zero, RatFunc.thieleAsympSeq_zero,
      RatFunc.initAsympSeq_succ_of_lt ξ (by omega : 0 < 2), h0_idx]
    exact hξ0
  have hd_all : ∀ j < 2 * (2 / 2),
      RatFunc.cfracPartialNum
        (RatFunc.thieleAsympSeq z (RatFunc.thieleDiagVal z a) (RatFunc.initAsympSeq ξ) 2) j ≠
          0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hd0 ▸ hγ21_ne
    · exact hd1 ▸ hd1_ne
  have hpole_all : ∀ k : Fin 2, ¬ (RatFunc.thieleStepRatFunc z a ξ (k.1 + 1)).HasPoleAt (z k) := by
    rw [poleAvoidance_thieleMultipointPade_iff hinj hdiag_ne]
    refine ⟨fun hp2 ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hbot, show (⟨2 - 1, Nat.sub_lt hp2 zero_lt_one⟩ : Fin 2) = 1 from rfl]
      exact RatFunc.not_hasPoleAt_div_algebraMap (by simpa using hq1)
    · obtain rfl : k = 0 := by omega
      rintro ⟨_, hev2⟩
      rw [RatFunc.thieleStepRatFunc_apply, RatFunc.thieleChainTail_self, hbot, h0_idx,
        show (⟨0 + 1, hk⟩ : Fin 2) = 1 from rfl,
        RatFunc.evalAt_div_algebraMap (by simpa using hq0)] at hev2
      simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X] at hev2
      exact hpole0 ((div_eq_iff hq0).mp hev2)
  exact ⟨hinj, ha_all, hγ_all, hd_all, hpole_all⟩

private lemma rev_pair_one_pm_I (j : Fin 2) :
    (![1 + Complex.I, 1 - Complex.I] : Fin 2 → ℂ) (Fin.rev j) =
      star ((![1 + Complex.I, 1 - Complex.I] : Fin 2 → ℂ) j) := by
  fin_cases j <;> (apply Complex.ext <;> simp [Fin.rev])

/-- Algorithmic verification of the worked degree-$[1/2]$ example:
`RatFunc.thieleMultipointPade ![1 + i, 1 - i] ![1 - 2i, 1 + 2i] ![1, 2] = workedExampleR`. -/
theorem thieleMultipointPade_workedExample :
    RatFunc.thieleMultipointPade ![1 + Complex.I, 1 - Complex.I]
      ![1 - 2 * Complex.I, 1 + 2 * Complex.I] ![(1 : ℂ), 2] = workedExampleR := by
  obtain ⟨hinj, ha_all, hγ_all, hd_all, hpole_all⟩ :=
    thiele_two_two_hypotheses
      (z := ![1 + Complex.I, 1 - Complex.I])
      (a := ![1 - 2 * Complex.I, 1 + 2 * Complex.I])
      (ξ := ![(1 : ℂ), 2])
      (a11 := 2 / 5 - 4 / 5 * Complex.I)
      (γ10 := 1 - 2 * Complex.I)
      (γ11 := 3 * Complex.I)
      (γ21 := -(3 / 5 : ℂ))
      (γ22 := -(3 / 25 : ℂ) + 9 / 25 * Complex.I)
      (d1 := -(1 / 5 : ℂ) + 3 / 5 * Complex.I)
      (complex_ne_zero_of_im (by simp; norm_num))
      (complex_ne_zero_of_re (by simp))
      (complex_ne_zero_of_re (by simp))
      (by apply Complex.ext <;>
        simp [Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im,
          Complex.normSq_apply] <;> norm_num)
      (complex_ne_zero_of_re (by simp))
      (by norm_num)
      (by apply Complex.ext <;> simp)
      (by apply Complex.ext <;> simp; norm_num)
      (by apply Complex.ext <;>
        simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num)
      (by norm_num)
      (by apply Complex.ext <;>
        simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> norm_num)
      (by apply Complex.ext <;>
        simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num)
      (complex_ne_zero_of_re (by simp))
      (complex_ne_zero_of_re (by simp; norm_num))
      (complex_ne_zero_of_re (by simp; norm_num))
      (fun h ↦ by
        have him := congrArg Complex.im h
        simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply] at him
        norm_num at him)
  obtain ⟨_, hmp⟩ := RatFunc.hasExactDegree_and_isMultipointPade_thieleMultipointPade
    2 (by omega) rfl hinj ha_all hγ_all hd_all hpole_all
  exact unique_isMultipointPade_workedExampleR.2 _ hmp

private lemma realLaplace_dampedCosSin_one_add_I :
    realLaplace dampedCosSinWitness (1 + Complex.I) = 3 / 4 - 1 / 2 * Complex.I := by
  rw [realLaplace_dampedCosSinWitness (by simp : -1 < (1 + Complex.I).re)]
  apply Complex.ext <;>
    simp [sq, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num

private lemma realLaplace_dampedCosSin_one_sub_I :
    realLaplace dampedCosSinWitness (1 - Complex.I) = 3 / 4 + 1 / 2 * Complex.I := by
  have hconj : (1 - Complex.I : ℂ) = star (1 + Complex.I) := by
    apply Complex.ext <;> simp
  rw [hconj, realLaplace_conj, realLaplace_dampedCosSin_one_add_I]
  apply Complex.ext <;> simp

private lemma denom_dampedCosSinRatFunc :
    dampedCosSinRatFunc.denom =
      ∏ j : Fin 2, (Polynomial.X + Polynomial.C (![1 - Complex.I, 1 + Complex.I] j)) := by
  set p : ℂ[X] := Polynomial.X + Polynomial.C 4
  set q : ℂ[X] := ∏ j : Fin 2, (Polynomial.X + Polynomial.C (![1 - Complex.I, 1 + Complex.I] j))
  have hq_eq : q = Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by
    dsimp [q]; rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, map_one, map_ofNat]
    have hI2 : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linear_combination -hI2
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C _
  have hpq : IsCoprime p q := by
    rw [hq_eq]
    refine ⟨Polynomial.C (1 / 10 : ℂ) * (-Polynomial.X + Polynomial.C 2),
      Polynomial.C (1 / 10 : ℂ), ?_⟩
    have hpoly : Polynomial.C (1 / 10 : ℂ) * (-Polynomial.X + Polynomial.C 2) * p +
        Polynomial.C (1 / 10 : ℂ) *
          (Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2) =
        Polynomial.C (1 / 10 : ℂ) * ((-Polynomial.X + Polynomial.C 2) * p +
          (Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2)) := by ring
    have h10 : (-Polynomial.X + Polynomial.C 2) * p +
        (Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2) =
        Polynomial.C 10 := by
      calc (-Polynomial.X + Polynomial.C 2) * p +
            (Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2)
        _ = (Polynomial.C 2 - Polynomial.C 4 + Polynomial.C 2) * Polynomial.X +
              (Polynomial.C 2 * Polynomial.C 4 + Polynomial.C 2) := by dsimp [p]; ring
        _ = Polynomial.C 10 := by
          simp only [← Polynomial.C_sub, ← Polynomial.C_mul, ← Polynomial.C_add]; norm_num
    rw [hpoly, h10, ← Polynomial.C_mul]; norm_num
  have halg : dampedCosSinRatFunc =
      algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [dampedCosSinRatFunc_def, hq_eq]; simp [p, map_add, map_mul, map_pow]
  have hmul : dampedCosSinRatFunc.num * q = p * dampedCosSinRatFunc.denom := by
    have hQ1 : algebraMap ℂ[X] (RatFunc ℂ) dampedCosSinRatFunc.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero dampedCosSinRatFunc.denom_ne_zero
    have hQ2 : algebraMap ℂ[X] (RatFunc ℂ) q ≠ 0 := RatFunc.algebraMap_ne_zero hq_monic.ne_zero
    have heq : algebraMap ℂ[X] (RatFunc ℂ) dampedCosSinRatFunc.num /
        algebraMap ℂ[X] (RatFunc ℂ) dampedCosSinRatFunc.denom =
        algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q :=
      (RatFunc.num_div_denom dampedCosSinRatFunc).trans halg
    rw [div_eq_div_iff hQ1 hQ2, ← map_mul, ← map_mul] at heq
    exact RatFunc.algebraMap_injective ℂ heq
  have hdvd1 : dampedCosSinRatFunc.denom ∣ q :=
    (RatFunc.isCoprime_num_denom dampedCosSinRatFunc).symm.dvd_of_dvd_mul_left
      ⟨p, by linear_combination hmul⟩
  have hdvd2 : q ∣ dampedCosSinRatFunc.denom :=
    hpq.symm.dvd_of_dvd_mul_left ⟨dampedCosSinRatFunc.num, by linear_combination -hmul⟩
  exact Polynomial.eq_of_monic_of_associated dampedCosSinRatFunc.monic_denom hq_monic
    (associated_of_dvd_dvd hdvd1 hdvd2)

/-- Joint intended-domain non-vacuity and algorithmic reconstruction for `dampedCosSinWitness`:
all hypotheses of `hasExactDegree_and_unique_real_laplaceContinuedFraction` and
`laplace_and_expSum_approx_of_denom_eq_prod` hold simultaneously on `dampedCosSinWitness` at
`z = ![1 + i, 1 - i]` and `ξ = ![1, 2]`, and
`laplaceContinuedFraction dampedCosSinWitness ![1 + i, 1 - i] ![1, 2] = dampedCosSinRatFunc`. -/
theorem laplaceContinuedFraction_dampedCosSinWitness :
    (∀ (k i : Fin 2), k ≤ i →
      RatFunc.thieleInterpVal ![1 + Complex.I, 1 - Complex.I]
        (fun j ↦ realLaplace dampedCosSinWitness (![1 + Complex.I, 1 - Complex.I] j)) k.1 i ≠ 0) ∧
    (∀ s < 2, Even s →
      RatFunc.thieleAsympSeq ![1 + Complex.I, 1 - Complex.I]
        (RatFunc.thieleDiagVal ![1 + Complex.I, 1 - Complex.I]
          (fun j ↦ realLaplace dampedCosSinWitness (![1 + Complex.I, 1 - Complex.I] j)))
        (RatFunc.initAsympSeq (fun k : Fin 2 ↦ ((![(1 : ℝ), 2] k) : ℂ))) s 1 ≠ 0) ∧
    (∀ j < 2 * (2 / 2),
      RatFunc.cfracPartialNum
        (RatFunc.thieleAsympSeq ![1 + Complex.I, 1 - Complex.I]
          (RatFunc.thieleDiagVal ![1 + Complex.I, 1 - Complex.I]
            (fun j ↦ realLaplace dampedCosSinWitness (![1 + Complex.I, 1 - Complex.I] j)))
          (RatFunc.initAsympSeq (fun k : Fin 2 ↦ ((![(1 : ℝ), 2] k) : ℂ))) 2) j ≠ 0) ∧
    (∀ k : Fin 2,
      ¬ (RatFunc.thieleStepRatFunc ![1 + Complex.I, 1 - Complex.I]
          (fun j ↦ realLaplace dampedCosSinWitness (![1 + Complex.I, 1 - Complex.I] j))
          (fun k : Fin 2 ↦ ((![(1 : ℝ), 2] k) : ℂ)) (k.1 + 1)).HasPoleAt
          (![1 + Complex.I, 1 - Complex.I] k)) ∧
    laplaceContinuedFraction dampedCosSinWitness ![1 + Complex.I, 1 - Complex.I] ![1, 2] =
      dampedCosSinRatFunc ∧
    (laplaceContinuedFraction dampedCosSinWitness ![1 + Complex.I, 1 - Complex.I] ![1, 2]).denom =
      ∏ j : Fin 2, (Polynomial.X + Polynomial.C (![1 - Complex.I, 1 + Complex.I] j)) := by
  set z : Fin 2 → ℂ := ![1 + Complex.I, 1 - Complex.I]
  set a : Fin 2 → ℂ := fun j ↦ realLaplace dampedCosSinWitness (z j)
  have ha0 : a 0 = 3 / 4 - 1 / 2 * Complex.I := realLaplace_dampedCosSin_one_add_I
  have ha1 : a 1 = 3 / 4 + 1 / 2 * Complex.I := realLaplace_dampedCosSin_one_sub_I
  obtain ⟨hinj, ha_all, hγ_all, hd_all, hpole_all⟩ :=
    thiele_two_two_hypotheses (z := z) (a := a) (ξ := fun k : Fin 2 ↦ ((![(1 : ℝ), 2] k) : ℂ))
      (a11 := 6 / 13 - 4 / 13 * Complex.I)
      (γ10 := 3 / 4 - 1 / 2 * Complex.I)
      (γ11 := -(5 / 4 : ℂ) + 5 / 4 * Complex.I)
      (γ21 := -(5 / 13 : ℂ))
      (γ22 := 135 / 169 + 25 / 169 * Complex.I)
      (d1 := 27 / 13 + 5 / 13 * Complex.I)
      (complex_ne_zero_of_im (by simp [z]; norm_num))
      (by rw [ha0]; exact complex_ne_zero_of_re (by simp))
      (by rw [ha1]; exact complex_ne_zero_of_re (by simp))
      (by rw [ha0, ha1]; apply Complex.ext <;>
        simp [z, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im,
          Complex.normSq_apply] <;> norm_num)
      (complex_ne_zero_of_re (by simp))
      (by norm_num)
      (by rw [ha0]; apply Complex.ext <;> simp)
      (by apply Complex.ext <;> simp [z] <;> norm_num)
      (by apply Complex.ext <;>
        simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num)
      (by norm_num)
      (by apply Complex.ext <;>
        simp [z, Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> norm_num)
      (by apply Complex.ext <;>
        simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num)
      (complex_ne_zero_of_re (by simp))
      (complex_ne_zero_of_re (by simp [z]; norm_num))
      (complex_ne_zero_of_re (by simp [z]; norm_num))
      (fun h ↦ by
        have him := congrArg Complex.im h
        simp [z, Complex.inv_re, Complex.inv_im, Complex.normSq_apply] at him
        norm_num at him)
  obtain ⟨_, _, huniq, _, _, _, _⟩ :=
    hasExactDegree_and_unique_real_laplaceContinuedFraction 2 (f := dampedCosSinWitness)
      (z := z) (ξ := ![1, 2]) (by omega) rfl hinj rev_pair_one_pm_I ha_all hγ_all hd_all hpole_all
  have hgen_wit : IsGeneralLaplaceMultipointPade 2 dampedCosSinWitness z ![1, 2]
      dampedCosSinRatFunc := by
    have hsec := isLaplaceMultipointPade_dampedCosSinWitness.2.2.2.toGeneral
    rw [isGeneralLaplaceMultipointPade_iff] at hsec ⊢
    have hs1 : sectorBoundaryNode 2 1 1 1 = z 0 := by
      simpa [z] using sectorBoundaryNode_last (by omega : 2 ≤ 2) 1 1
    have hs0 : sectorBoundaryNode 2 1 1 0 = z 1 := by
      simpa [z] using sectorBoundaryNode_zero (by omega : 2 ≤ 2) 1 1
    refine ⟨hsec.1, fun j ↦ ?_, hsec.2.2⟩
    fin_cases j
    · change ¬ dampedCosSinRatFunc.HasPoleAt (z 0) ∧
        RatFunc.evalAt (z 0) dampedCosSinRatFunc = realLaplace dampedCosSinWitness (z 0)
      rw [← hs1]; exact hsec.2.1 1
    · change ¬ dampedCosSinRatFunc.HasPoleAt (z 1) ∧
        RatFunc.evalAt (z 1) dampedCosSinRatFunc = realLaplace dampedCosSinWitness (z 1)
      rw [← hs0]; exact hsec.2.1 0
  have heq : laplaceContinuedFraction dampedCosSinWitness z ![1, 2] = dampedCosSinRatFunc :=
    (huniq dampedCosSinRatFunc hgen_wit).symm
  exact ⟨ha_all, hγ_all, hd_all, hpole_all, heq, heq ▸ denom_dampedCosSinRatFunc⟩

/-- Algorithmic reconstruction for `dampedCosSinWitness` on the sector-boundary nodes
`sectorBoundaryNode 2 1 1` ($A = 1, B = 1$):
`sectorContinuedFraction 2 dampedCosSinWitness 1 1 ![1, 2] = dampedCosSinRatFunc`. -/
theorem sectorContinuedFraction_dampedCosSinWitness :
    sectorContinuedFraction 2 dampedCosSinWitness 1 1 ![1, 2] = dampedCosSinRatFunc := by
  set z : Fin 2 → ℂ := sectorBoundaryNode 2 1 1
  set a : Fin 2 → ℂ := fun j ↦ realLaplace dampedCosSinWitness (z j)
  have hz0 : z 0 = 1 - Complex.I := by
    simpa using sectorBoundaryNode_zero (by omega : 2 ≤ 2) 1 1
  have hz1 : z 1 = 1 + Complex.I := by
    simpa using sectorBoundaryNode_last (by omega : 2 ≤ 2) 1 1
  have ha0 : a 0 = 3 / 4 + 1 / 2 * Complex.I := by
    dsimp [a]; rw [hz0]; exact realLaplace_dampedCosSin_one_sub_I
  have ha1 : a 1 = 3 / 4 - 1 / 2 * Complex.I := by
    dsimp [a]; rw [hz1]; exact realLaplace_dampedCosSin_one_add_I
  obtain ⟨_, ha_all, hγ_all, hd_all, hpole_all⟩ :=
    thiele_two_two_hypotheses (z := z) (a := a) (ξ := fun k : Fin 2 ↦ ((![(1 : ℝ), 2] k) : ℂ))
      (a11 := 6 / 13 + 4 / 13 * Complex.I)
      (γ10 := 3 / 4 + 1 / 2 * Complex.I)
      (γ11 := -(5 / 4 : ℂ) - 5 / 4 * Complex.I)
      (γ21 := -(5 / 13 : ℂ))
      (γ22 := 135 / 169 - 25 / 169 * Complex.I)
      (d1 := 27 / 13 - 5 / 13 * Complex.I)
      (by rw [hz0, hz1]; exact complex_ne_zero_of_im (by simp))
      (by rw [ha0]; exact complex_ne_zero_of_re (by simp))
      (by rw [ha1]; exact complex_ne_zero_of_re (by simp))
      (by rw [hz0, hz1, ha0, ha1]; apply Complex.ext <;>
        simp [Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im,
          Complex.normSq_apply] <;> norm_num)
      (complex_ne_zero_of_re (by simp))
      (by norm_num)
      (by rw [ha0]; apply Complex.ext <;> simp)
      (by rw [hz0]; apply Complex.ext <;> simp <;> norm_num)
      (by apply Complex.ext <;>
        simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num)
      (by norm_num)
      (by rw [hz1]; apply Complex.ext <;>
        simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> norm_num)
      (by apply Complex.ext <;>
        simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num)
      (complex_ne_zero_of_re (by simp))
      (by rw [hz1]; exact complex_ne_zero_of_re (by simp; norm_num))
      (by rw [hz0]; exact complex_ne_zero_of_re (by simp; norm_num))
      (fun h ↦ by
        rw [hz0, hz1] at h
        have him := congrArg Complex.im h
        simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply] at him
        norm_num at him)
  obtain ⟨_, _, huniq, _, _, _, _⟩ :=
    hasExactDegree_and_unique_real_sectorContinuedFraction 2 (f := dampedCosSinWitness)
      (A := 1) (B := 1) (ξ := ![1, 2]) (by omega) rfl (by omega) zero_lt_one
      ha_all hγ_all hd_all hpole_all
  exact (huniq dampedCosSinRatFunc isLaplaceMultipointPade_dampedCosSinWitness.2.2.2.toGeneral).symm

end AlgorithmicVerification

end LaplaceTransform

end Papers.arxiv_2508_19095
