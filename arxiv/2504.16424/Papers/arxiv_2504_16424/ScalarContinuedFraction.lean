module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Complex tridiagonal
   quantum Hamiltonians and matrix continued fractions", arXiv:2504.16424,
   https://arxiv.org/abs/2504.16424, DOI: https://doi.org/10.1016/j.physleta.2025.130604.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Asymptotic Scalar Continued Fractions in the Hermitian Limit

Formalization of Subsections 3.2 and 3.3 (`lines 587–745`) of Miloslav Znojil,
*Complex tridiagonal quantum Hamiltonians and matrix continued fractions*, Physics Letters A 551
(2025) 130604 (`arXiv:2504.16424`).

For a complex symmetric tridiagonal Hamiltonian with local complex diagonal
$a_k = \beta_k + i\gamma_k$ and off-diagonal couplings $\alpha_k$, asymptotic rescaling in the
Hermitian limit $\gamma_k \to 0$ reduces the scalar continued-fraction recurrence to the autonomous
Möbius iteration $f' = (\beta - E - \alpha^2 f)^{-1}$, and after fixing $\alpha = 1/\sqrt{2}$ and
neglecting $E$ at large confining potential values $\beta_k \gg |E|$, to $f' = 2 / (2\beta - f)$.

## Main declarations

* `Papers.arxiv_2504_16424.complexScalarCFStep`, `Papers.arxiv_2504_16424.realScalarCFStep`,
  `Papers.arxiv_2504_16424.hermitianCFStep`: asymptotic scalar continued-fraction step maps
  over `ℂ` and `ℝ`, and the rescaled Hermitian-limit map $f \mapsto 2 / (2\beta - f)$ realized at
  $\alpha = 1/\sqrt{2}$, $E = 0$ (`realScalarCFStep_one_div_sqrt_two`) and via the $\gamma \to 0$
  limit (`tendsto_complexScalarCFStep_hermitian_limit`).
* `Papers.arxiv_2504_16424.hermitianFixedPointPlus`,
  `Papers.arxiv_2504_16424.hermitianFixedPointMinus`,
  `Papers.arxiv_2504_16424.IsHermitianCFFixedPoint`,
  `Papers.arxiv_2504_16424.IsValidHermitianCFOrbit`: candidate fixed points
  $f_{\mathrm{FP}}^{(\pm)} = \beta \pm \sqrt{\beta^2 - 2}$, denominator-safe fixed-point and orbit
  predicates, quadratic characterization (`isHermitianCFFixedPoint_iff_quad`), existence threshold
  $\sqrt{2} \le |\beta|$ (`exists_isHermitianCFFixedPoint_iff`), and complete divergence of valid
  real orbits for $\beta \in (-\sqrt{2}, \sqrt{2})$ (`not_exists_tendsto_of_mem_Ioo_sqrt_two`).
* `Papers.arxiv_2504_16424.hasDerivAt_hermitianCFStep_fixedPoint`,
  `Papers.arxiv_2504_16424.deriv_hermitianCFStep_fixedPoint`,
  `Papers.arxiv_2504_16424.abs_sq_div_two_lt_one_iff`,
  `Papers.arxiv_2504_16424.abs_deriv_hermitianCFStep_lt_one_iff`: exact fixed-point derivative
  $\partial f'/\partial f|_{f_{\mathrm{FP}}} = f_{\mathrm{FP}}^2 / 2$ and stability criterion
  $|f^2 / 2| < 1 \iff |f| < \sqrt{2}$ selecting the smaller-modulus root for $|\beta| > \sqrt{2}$.
* `Papers.arxiv_2504_16424.iterate_hermitianCFStep_zero_mem_Ico`,
  `Papers.arxiv_2504_16424.strictMono_iterate_hermitianCFStep_zero`,
  `Papers.arxiv_2504_16424.tendsto_iterate_hermitianCFStep_zero`,
  `Papers.arxiv_2504_16424.geometric_convergence_iterate_hermitianCFStep_zero`,
  `Papers.arxiv_2504_16424.isBigO_hermitianFixedPointMinus_sub_one_div`: global monotone
  convergence from $f_0 = 0$ to $f_{\mathrm{FP}}^{(-)}$ for $\beta \ge \sqrt{2}$, geometric
  convergence rate for $\beta > \sqrt{2}$, positivity, and $1/\beta + \mathcal{O}(1/\beta^3)$
  large-$\beta$ asymptotics.
* `Papers.arxiv_2504_16424.hermitianThresholdBeta`,
  `Papers.arxiv_2504_16424.isBigO_sq_hermitianFixedPointPlus_one_add_two_sqrt_two`,
  `Papers.arxiv_2504_16424.isBigO_sq_hermitianFixedPointMinus_one_sub_two_sqrt_two`,
  `Papers.arxiv_2504_16424.not_isBigO_sq_hermitianFixedPointPlus_one_add_sqrt_two`,
  `Papers.arxiv_2504_16424.not_isBigO_sq_hermitianFixedPointMinus_one_sub_sqrt_two`: threshold
  parameterization $\beta = \sqrt{2}(1 + \delta^2)$, sharp $\mathcal{O}(\delta^2)$ expansions with
  $\pm 2\sqrt{2}|\delta|$, and refutation of the literal $\pm \sqrt{2}|\delta|$ coefficient.

## Source correspondence

* `main.tex`, Subsections 3.2–3.3 (`lines 587–745`):
  - `\label{ch3}`, `\label{fpcf}` (`lines 587–668`):
    `complexScalarCFStep`, `realScalarCFStep`, `tendsto_complexScalarCFStep_hermitian_limit`.
  - `\label{ipro}` (`lines 670–694`): `hermitianCFStep`, `realScalarCFStep_one_div_sqrt_two`.
  - `\label{tyfps}` (`lines 698–712`): `hermitianFixedPointPlus`, `hermitianFixedPointMinus`,
    `IsHermitianCFFixedPoint`, `IsValidHermitianCFOrbit`, `isHermitianCFFixedPoint_iff_quad`,
    `exists_isHermitianCFFixedPoint_iff`, `isHermitianCFFixedPoint_iff_eq_minus_or_plus`,
    `not_exists_tendsto_of_mem_Ioo_sqrt_two`.
  - `\label{krikon}` (`lines 714–745`): `hasDerivAt_hermitianCFStep_fixedPoint`,
    `deriv_hermitianCFStep_fixedPoint`, `abs_sq_div_two_lt_one_iff`,
    `hermitianFixedPoint_bounds_of_sqrt_two_lt`, `tendsto_iterate_hermitianCFStep_zero`,
    `geometric_convergence_iterate_hermitianCFStep_zero`, `hermitianFixedPointMinus_pos`,
    `isBigO_hermitianFixedPointMinus_sub_one_div`.

## Formalization Notes

* `main.tex`, Subsection 3.3 (`lines 734–735`): for the threshold
  parameterization $\beta = \sqrt{2}(1 + \delta^2)$, the text writes
  $[f_{\mathrm{FP}}^{(\pm)}]^2 / 2 = 1 \pm \sqrt{2}|\delta| + \mathcal{O}(\delta^2)$ (missing a
  factor of $2$ when squaring $f_{\mathrm{FP}}^{(\pm)} / \sqrt{2} = 1 \pm \sqrt{2}|\delta| +
  \mathcal{O}(\delta^2)$). Because $\sqrt{\beta^2 - 2} = |\delta|\sqrt{4 + 2\delta^2} =
  2|\delta| + \mathcal{O}(|\delta|^3)$, the literal $\pm \sqrt{2}|\delta|$ expansion fails to be
  $\mathcal{O}(\delta^2)$ near $\delta = 0$
  (`not_isBigO_sq_hermitianFixedPointPlus_one_add_sqrt_two`,
  `not_isBigO_sq_hermitianFixedPointMinus_one_sub_sqrt_two`), and the sharp expansion is
  $[f_{\mathrm{FP}}^{(\pm)}]^2 / 2 = 1 \pm 2\sqrt{2}|\delta| + \mathcal{O}(\delta^2)$
  (`isBigO_sq_hermitianFixedPointPlus_one_add_two_sqrt_two`,
  `isBigO_sq_hermitianFixedPointMinus_one_sub_two_sqrt_two`).
-/

@[expose] public section

open Filter Set Asymptotics

namespace Papers.arxiv_2504_16424

/-! ### 1. Asymptotic scalar continued-fraction step maps -/

/-- Complex asymptotic scalar continued-fraction step $f \mapsto (\beta - E - \alpha^2 f)^{-1}$. -/
noncomputable def complexScalarCFStep (α β E f : ℂ) : ℂ := (β - E - α ^ 2 * f)⁻¹

theorem complexScalarCFStep_def (α β E f : ℂ) :
    complexScalarCFStep α β E f = (β - E - α ^ 2 * f)⁻¹ := rfl

@[simp, grind =]
theorem complexScalarCFStep_zero_right (α β E : ℂ) :
    complexScalarCFStep α β E 0 = (β - E)⁻¹ := by simp [complexScalarCFStep_def]

@[simp, grind =]
theorem complexScalarCFStep_zero_left (β E f : ℂ) :
    complexScalarCFStep 0 β E f = (β - E)⁻¹ := by simp [complexScalarCFStep_def]

/-- Real asymptotic scalar continued-fraction step $f \mapsto (\beta - E - \alpha^2 f)^{-1}$
obtained in the Hermitian limit $\gamma_k \to 0$. -/
noncomputable def realScalarCFStep (α β E f : ℝ) : ℝ := (β - E - α ^ 2 * f)⁻¹

theorem realScalarCFStep_def (α β E f : ℝ) :
    realScalarCFStep α β E f = (β - E - α ^ 2 * f)⁻¹ := rfl

@[simp, grind =]
theorem realScalarCFStep_zero_right (α β E : ℝ) :
    realScalarCFStep α β E 0 = (β - E)⁻¹ := by simp [realScalarCFStep_def]

@[simp, grind =]
theorem realScalarCFStep_zero_left (β E f : ℝ) :
    realScalarCFStep 0 β E f = (β - E)⁻¹ := by simp [realScalarCFStep_def]

@[simp, grind =]
theorem ofReal_realScalarCFStep (α β E f : ℝ) :
    ((realScalarCFStep α β E f : ℝ) : ℂ) = complexScalarCFStep α β E f := by
  simp [realScalarCFStep_def, complexScalarCFStep_def]

/-- In the Hermitian limit $\gamma \to 0$ of a local complex diagonal element
$a = \beta + i\gamma$, `complexScalarCFStep` converges to `realScalarCFStep` whenever the limiting
denominator $\beta - E - \alpha^2 f$ is nonzero. -/
theorem tendsto_complexScalarCFStep_hermitian_limit {α β E f : ℝ}
    (h : β - E - α ^ 2 * f ≠ 0) :
    Tendsto (fun γ : ℝ ↦ complexScalarCFStep α (β + γ * Complex.I) E f)
      (nhds 0) (nhds (realScalarCFStep α β E f : ℂ)) := by
  have hcont : ContinuousAt
      (fun γ : ℝ ↦ (((β : ℂ) + (γ : ℂ) * Complex.I) - (E : ℂ) - (α : ℂ) ^ 2 * (f : ℂ))⁻¹) 0 := by
    refine ContinuousAt.inv₀ (by fun_prop) ?_
    have hcast : (((β : ℂ) + (0 : ℝ) * Complex.I) - (E : ℂ) - (α : ℂ) ^ 2 * (f : ℂ)) =
        ((β - E - α ^ 2 * f : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.2 h
  simpa [complexScalarCFStep_def, realScalarCFStep_def] using hcont.tendsto

/-- Rescaled Hermitian-limit continued-fraction step $f \mapsto 2 / (2\beta - f)$ at
$\alpha = 1/\sqrt{2}$ and $E = 0$. -/
noncomputable def hermitianCFStep (β f : ℝ) : ℝ := 2 / (2 * β - f)

theorem hermitianCFStep_def (β f : ℝ) : hermitianCFStep β f = 2 / (2 * β - f) := rfl

@[simp, grind =]
theorem hermitianCFStep_zero (β : ℝ) : hermitianCFStep β 0 = β⁻¹ := by
  rw [hermitianCFStep_def, sub_zero, mul_comm, div_mul_cancel_right₀ two_ne_zero]

@[simp, grind =]
theorem hermitianCFStep_neg (β f : ℝ) :
    hermitianCFStep (-β) (-f) = -hermitianCFStep β f := by
  rw [hermitianCFStep_def, hermitianCFStep_def]
  have hden : 2 * (-β) - -f = -(2 * β - f) := by ring
  rw [hden, div_neg]

/-- Evaluating `realScalarCFStep` at off-diagonal scale $\alpha = 1/\sqrt{2}$ and energy $E = 0$
yields `hermitianCFStep`. -/
theorem realScalarCFStep_one_div_sqrt_two (β f : ℝ) :
    realScalarCFStep (1 / √2) β 0 f = hermitianCFStep β f := by
  rw [realScalarCFStep_def, hermitianCFStep_def, sub_zero]
  have hsq : (1 / √2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hlin : β - 1 / 2 * f = (2 * β - f) / 2 := by ring
  rw [hsq, hlin, inv_div]

/-! ### 2. Fixed points, Vieta relations, and divergence on $(-\sqrt{2}, \sqrt{2})$ -/

private lemma sq_sqrt_two : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)

private lemma sqrt_two_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos

private lemma sqrt_two_le_abs_iff {β : ℝ} : √2 ≤ |β| ↔ 2 ≤ β ^ 2 := by
  constructor <;> intro h <;> nlinarith [sq_sqrt_two, sqrt_two_pos, abs_nonneg β, sq_abs β]

private lemma sqrt_two_lt_abs_iff {β : ℝ} : √2 < |β| ↔ 2 < β ^ 2 := by
  constructor <;> intro h <;> nlinarith [sq_sqrt_two, sqrt_two_pos, abs_nonneg β, sq_abs β]

/-- Upper fixed-point candidate $f_{\mathrm{FP}}^{(+)}(\beta) = \beta + \sqrt{\beta^2 - 2}$ of
`hermitianCFStep`. -/
noncomputable def hermitianFixedPointPlus (β : ℝ) : ℝ := β + √(β ^ 2 - 2)

theorem hermitianFixedPointPlus_def (β : ℝ) :
    hermitianFixedPointPlus β = β + √(β ^ 2 - 2) := rfl

/-- Lower fixed-point candidate $f_{\mathrm{FP}}^{(-)}(\beta) = \beta - \sqrt{\beta^2 - 2}$ of
`hermitianCFStep`. -/
noncomputable def hermitianFixedPointMinus (β : ℝ) : ℝ := β - √(β ^ 2 - 2)

theorem hermitianFixedPointMinus_def (β : ℝ) :
    hermitianFixedPointMinus β = β - √(β ^ 2 - 2) := rfl

@[simp, grind =]
theorem hermitianFixedPointPlus_neg (β : ℝ) :
    hermitianFixedPointPlus (-β) = -hermitianFixedPointMinus β := by
  simp only [hermitianFixedPointPlus_def, hermitianFixedPointMinus_def, neg_sq]
  ring

@[simp, grind =]
theorem hermitianFixedPointMinus_neg (β : ℝ) :
    hermitianFixedPointMinus (-β) = -hermitianFixedPointPlus β := by
  simp only [hermitianFixedPointPlus_def, hermitianFixedPointMinus_def, neg_sq]
  ring

@[simp, grind =]
theorem hermitianFixedPointPlus_sqrt_two : hermitianFixedPointPlus √2 = √2 := by
  simp [hermitianFixedPointPlus_def]

@[simp, grind =]
theorem hermitianFixedPointMinus_sqrt_two : hermitianFixedPointMinus √2 = √2 := by
  simp [hermitianFixedPointMinus_def]

/-- Vieta sum relation $f_{\mathrm{FP}}^{(-)}(\beta) + f_{\mathrm{FP}}^{(+)}(\beta) = 2\beta$. -/
theorem hermitianFixedPointMinus_add_hermitianFixedPointPlus (β : ℝ) :
    hermitianFixedPointMinus β + hermitianFixedPointPlus β = 2 * β := by
  rw [hermitianFixedPointMinus_def, hermitianFixedPointPlus_def]
  ring

/-- Vieta product relation $f_{\mathrm{FP}}^{(-)}(\beta) f_{\mathrm{FP}}^{(+)}(\beta) = 2$ for
$\sqrt{2} \le |\beta|$. -/
theorem hermitianFixedPointMinus_mul_hermitianFixedPointPlus {β : ℝ} (hβ : √2 ≤ |β|) :
    hermitianFixedPointMinus β * hermitianFixedPointPlus β = 2 := by
  have hsq : 0 ≤ β ^ 2 - 2 := sub_nonneg.2 (sqrt_two_le_abs_iff.1 hβ)
  rw [hermitianFixedPointMinus_def, hermitianFixedPointPlus_def]
  calc
    (β - √(β ^ 2 - 2)) * (β + √(β ^ 2 - 2)) = β ^ 2 - √(β ^ 2 - 2) ^ 2 := by ring
    _ = β ^ 2 - (β ^ 2 - 2) := by rw [Real.sq_sqrt hsq]
    _ = 2 := by ring

/-- Ordering $f_{\mathrm{FP}}^{(-)}(\beta) \le f_{\mathrm{FP}}^{(+)}(\beta)$ for real $\beta$. -/
theorem hermitianFixedPointMinus_le_hermitianFixedPointPlus (β : ℝ) :
    hermitianFixedPointMinus β ≤ hermitianFixedPointPlus β := by
  rw [hermitianFixedPointMinus_def, hermitianFixedPointPlus_def]
  linarith [Real.sqrt_nonneg (β ^ 2 - 2)]

/-- Strict ordering $f_{\mathrm{FP}}^{(-)}(\beta) < f_{\mathrm{FP}}^{(+)}(\beta)$ for
$\sqrt{2} < |\beta|$. -/
theorem hermitianFixedPointMinus_lt_hermitianFixedPointPlus {β : ℝ} (hβ : √2 < |β|) :
    hermitianFixedPointMinus β < hermitianFixedPointPlus β := by
  have hpos : 0 < √(β ^ 2 - 2) := Real.sqrt_pos.2 (sub_pos.2 (sqrt_two_lt_abs_iff.1 hβ))
  rw [hermitianFixedPointMinus_def, hermitianFixedPointPlus_def]
  linarith

/-- Denominator-guarded fixed-point predicate for $f \mapsto 2 / (2\beta - f)$, requiring
$2\beta - f \ne 0$ to exclude totalized division by zero at $\beta = f = 0$. -/
def IsHermitianCFFixedPoint (β f : ℝ) : Prop :=
  2 * β - f ≠ 0 ∧ hermitianCFStep β f = f

theorem isHermitianCFFixedPoint_def (β f : ℝ) :
    IsHermitianCFFixedPoint β f = (2 * β - f ≠ 0 ∧ hermitianCFStep β f = f) := rfl

@[simp, grind =]
theorem isHermitianCFFixedPoint_iff (β f : ℝ) :
    IsHermitianCFFixedPoint β f ↔ 2 * β - f ≠ 0 ∧ hermitianCFStep β f = f := Iff.rfl

/-- At $\beta = 0$, $f = 0$ is not a genuine fixed point despite totalized division giving
$2 / 0 = 0$. -/
theorem not_isHermitianCFFixedPoint_zero_zero : ¬ IsHermitianCFFixedPoint 0 0 := by simp

/-- Denominator-guarded orbit predicate for the iteration $u_{n+1} = 2 / (2\beta - u_n)$,
requiring $2\beta - u_n \ne 0$ at every step $n \in \mathbb{N}$. -/
def IsValidHermitianCFOrbit (β : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ n, 2 * β - u n ≠ 0 ∧ u (n + 1) = hermitianCFStep β (u n)

theorem isValidHermitianCFOrbit_def (β : ℝ) (u : ℕ → ℝ) :
    IsValidHermitianCFOrbit β u = ∀ n, 2 * β - u n ≠ 0 ∧ u (n + 1) = hermitianCFStep β (u n) := rfl

@[simp, grind =]
theorem isValidHermitianCFOrbit_iff (β : ℝ) (u : ℕ → ℝ) :
    IsValidHermitianCFOrbit β u ↔ ∀ n, 2 * β - u n ≠ 0 ∧ u (n + 1) = hermitianCFStep β (u n) :=
  Iff.rfl

/-- A real number $f$ is a genuine fixed point of `hermitianCFStep β` if and only if it satisfies
the quadratic equation $f^2 - 2\beta f + 2 = 0$; in particular, $2\beta - f \ne 0$ holds
automatically for any root of the quadratic. -/
theorem isHermitianCFFixedPoint_iff_quad {β f : ℝ} :
    IsHermitianCFFixedPoint β f ↔ f ^ 2 - 2 * β * f + 2 = 0 := by
  rw [isHermitianCFFixedPoint_iff, hermitianCFStep_def]
  constructor
  · rintro ⟨hne, hfp⟩
    have hmul : 2 = f * (2 * β - f) := (div_eq_iff hne).1 hfp
    linarith
  · intro hq
    have hmul : (2 * β - f) * f = 2 := by linarith
    have hne : 2 * β - f ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hmul
      norm_num at hmul
    exact ⟨hne, (div_eq_iff hne).2 (by linarith)⟩

/-- For $\sqrt{2} \le |\beta|$, $f_{\mathrm{FP}}^{(-)}(\beta)$ is a genuine fixed point of
`hermitianCFStep β`. -/
theorem isHermitianCFFixedPoint_minus {β : ℝ} (hβ : √2 ≤ |β|) :
    IsHermitianCFFixedPoint β (hermitianFixedPointMinus β) := by
  rw [isHermitianCFFixedPoint_iff_quad, hermitianFixedPointMinus_def]
  have hsq : √(β ^ 2 - 2) ^ 2 = β ^ 2 - 2 := Real.sq_sqrt (sub_nonneg.2 (sqrt_two_le_abs_iff.1 hβ))
  linear_combination hsq

/-- For $\sqrt{2} \le |\beta|$, $f_{\mathrm{FP}}^{(+)}(\beta)$ is a genuine fixed point of
`hermitianCFStep β`. -/
theorem isHermitianCFFixedPoint_plus {β : ℝ} (hβ : √2 ≤ |β|) :
    IsHermitianCFFixedPoint β (hermitianFixedPointPlus β) := by
  rw [isHermitianCFFixedPoint_iff_quad, hermitianFixedPointPlus_def]
  have hsq : √(β ^ 2 - 2) ^ 2 = β ^ 2 - 2 := Real.sq_sqrt (sub_nonneg.2 (sqrt_two_le_abs_iff.1 hβ))
  linear_combination hsq

/-- For $\sqrt{2} \le |\beta|$, the genuine fixed points of `hermitianCFStep β` are precisely
$f_{\mathrm{FP}}^{(-)}(\beta)$ and $f_{\mathrm{FP}}^{(+)}(\beta)$. -/
theorem isHermitianCFFixedPoint_iff_eq_minus_or_plus {β f : ℝ} (hβ : √2 ≤ |β|) :
    IsHermitianCFFixedPoint β f ↔
      f = hermitianFixedPointMinus β ∨ f = hermitianFixedPointPlus β := by
  rw [isHermitianCFFixedPoint_iff_quad, hermitianFixedPointMinus_def, hermitianFixedPointPlus_def]
  have hsq : √(β ^ 2 - 2) ^ 2 = β ^ 2 - 2 := Real.sq_sqrt (sub_nonneg.2 (sqrt_two_le_abs_iff.1 hβ))
  have hfac : f ^ 2 - 2 * β * f + 2 =
      (f - (β - √(β ^ 2 - 2))) * (f - (β + √(β ^ 2 - 2))) := by linear_combination hsq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- A real fixed point of `hermitianCFStep β` exists if and only if $\sqrt{2} \le |\beta|$. -/
theorem exists_isHermitianCFFixedPoint_iff {β : ℝ} :
    (∃ f : ℝ, IsHermitianCFFixedPoint β f) ↔ √2 ≤ |β| := by
  refine ⟨?_, fun hβ ↦ ⟨hermitianFixedPointMinus β, isHermitianCFFixedPoint_minus hβ⟩⟩
  rintro ⟨f, hf⟩
  rw [isHermitianCFFixedPoint_iff_quad] at hf
  exact sqrt_two_le_abs_iff.2 (by nlinarith [sq_nonneg (f - β)])

/-- Any finite limit of a valid real orbit of `hermitianCFStep β` is a genuine fixed point of
`hermitianCFStep β`. -/
theorem isHermitianCFFixedPoint_of_tendsto_orbit {β L : ℝ} {u : ℕ → ℝ}
    (hu : IsValidHermitianCFOrbit β u) (hL : Tendsto u atTop (nhds L)) :
    IsHermitianCFFixedPoint β L := by
  have hstep : ∀ n, (2 * β - u n) * u (n + 1) = 2 := fun n ↦ by
    obtain ⟨hne, hrec⟩ := hu n
    rw [hrec, hermitianCFStep_def, mul_div_cancel₀ _ hne]
  have hlim_prod : Tendsto (fun n ↦ (2 * β - u n) * u (n + 1)) atTop (nhds ((2 * β - L) * L)) :=
    (tendsto_const_nhds.sub hL).mul ((tendsto_add_atTop_iff_nat 1).2 hL)
  have hlim_two : Tendsto (fun n ↦ (2 * β - u n) * u (n + 1)) atTop (nhds 2) := by
    simp_rw [hstep]
    exact tendsto_const_nhds
  have heq : (2 * β - L) * L = 2 := tendsto_nhds_unique hlim_prod hlim_two
  rw [isHermitianCFFixedPoint_iff_quad]
  linarith

/-- For $\beta \in (-\sqrt{2}, \sqrt{2})$, no valid real orbit of `hermitianCFStep β` converges
to a finite real limit. -/
theorem not_exists_tendsto_of_mem_Ioo_sqrt_two {β : ℝ} {u : ℕ → ℝ}
    (hβ : β ∈ Ioo (-√2) √2) (hu : IsValidHermitianCFOrbit β u) :
    ¬ ∃ L : ℝ, Tendsto u atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have hge : √2 ≤ |β| :=
    exists_isHermitianCFFixedPoint_iff.1 ⟨L, isHermitianCFFixedPoint_of_tendsto_orbit hu hL⟩
  linarith [abs_lt.2 hβ]

/-! ### 3. Stability criterion, global convergence from $0$, and large-$\beta$ asymptotics -/

/-- Exact derivative $\partial f'/\partial f = 2 / (2\beta - f)^2$ of `hermitianCFStep β` away
from the pole $f = 2\beta$. -/
theorem hasDerivAt_hermitianCFStep {β f : ℝ} (h : 2 * β - f ≠ 0) :
    HasDerivAt (hermitianCFStep β) (2 / (2 * β - f) ^ 2) f := by
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * β - x) (0 - 1) f :=
    (hasDerivAt_const f (2 * β)).fun_sub (hasDerivAt_id' f)
  have hdiv := (hasDerivAt_const f (2 : ℝ)).fun_div hden h
  have hval : (0 * (2 * β - f) - 2 * (0 - 1)) / (2 * β - f) ^ 2 = 2 / (2 * β - f) ^ 2 := by ring
  rwa [hval] at hdiv

/-- Pointwise derivative `deriv (hermitianCFStep β) f = 2 / (2 * β - f) ^ 2` for $f \ne 2\beta$. -/
theorem deriv_hermitianCFStep {β f : ℝ} (h : 2 * β - f ≠ 0) :
    deriv (hermitianCFStep β) f = 2 / (2 * β - f) ^ 2 :=
  (hasDerivAt_hermitianCFStep h).deriv

/-- At any genuine fixed point $f$ of `hermitianCFStep β`, the derivative equals $f^2 / 2$. -/
theorem hasDerivAt_hermitianCFStep_fixedPoint {β f : ℝ} (hf : IsHermitianCFFixedPoint β f) :
    HasDerivAt (hermitianCFStep β) (f ^ 2 / 2) f := by
  obtain ⟨hne, hfp⟩ := hf
  have hd := hasDerivAt_hermitianCFStep hne
  rw [hermitianCFStep_def] at hfp
  have hmul : 2 = f * (2 * β - f) := (div_eq_iff hne).1 hfp
  have hval : 2 / (2 * β - f) ^ 2 = f ^ 2 / 2 := by
    rw [div_eq_div_iff (pow_ne_zero 2 hne) two_ne_zero]
    linear_combination (2 + f * (2 * β - f)) * hmul
  rwa [hval] at hd

/-- Fixed-point derivative formula `deriv (hermitianCFStep β) f = f ^ 2 / 2`. -/
theorem deriv_hermitianCFStep_fixedPoint {β f : ℝ} (hf : IsHermitianCFFixedPoint β f) :
    deriv (hermitianCFStep β) f = f ^ 2 / 2 :=
  (hasDerivAt_hermitianCFStep_fixedPoint hf).deriv

/-- Stability inequality $|f^2 / 2| < 1 \iff |f| < \sqrt{2}$. -/
theorem abs_sq_div_two_lt_one_iff (f : ℝ) : |f ^ 2 / 2| < 1 ↔ |f| < √2 := by
  rw [abs_of_nonneg (by positivity)]
  constructor <;> intro h <;> nlinarith [sq_sqrt_two, sqrt_two_pos, abs_nonneg f, sq_abs f]

/-- At any genuine fixed point $f$ of `hermitianCFStep β`, linear stability
$|\mathrm{deriv}(\mathrm{hermitianCFStep}\;\beta)\,f| < 1$ holds if and only if $|f| < \sqrt{2}$. -/
theorem abs_deriv_hermitianCFStep_lt_one_iff {β f : ℝ} (hf : IsHermitianCFFixedPoint β f) :
    |deriv (hermitianCFStep β) f| < 1 ↔ |f| < √2 := by
  rw [deriv_hermitianCFStep_fixedPoint hf, abs_sq_div_two_lt_one_iff]

private lemma hermitianFixedPointPlus_pos {β : ℝ} (hβ : √2 ≤ β) :
    0 < hermitianFixedPointPlus β := by
  rw [hermitianFixedPointPlus_def]
  linarith [sqrt_two_pos, Real.sqrt_nonneg (β ^ 2 - 2)]

/-- For $\beta \ge \sqrt{2}$, the lower fixed point $f_{\mathrm{FP}}^{(-)}(\beta)$ is strictly
positive. -/
theorem hermitianFixedPointMinus_pos {β : ℝ} (hβ : √2 ≤ β) :
    0 < hermitianFixedPointMinus β := by
  have hprod := hermitianFixedPointMinus_mul_hermitianFixedPointPlus (hβ.trans (le_abs_self β))
  nlinarith [hermitianFixedPointPlus_pos hβ]

/-- For $\beta > \sqrt{2}$, the fixed points satisfy
$0 < f_{\mathrm{FP}}^{(-)}(\beta) < \sqrt{2} < f_{\mathrm{FP}}^{(+)}(\beta)$. -/
theorem hermitianFixedPoint_bounds_of_sqrt_two_lt {β : ℝ} (hβ : √2 < β) :
    0 < hermitianFixedPointMinus β ∧
      hermitianFixedPointMinus β < √2 ∧
      √2 < hermitianFixedPointPlus β := by
  have hpos : 0 < hermitianFixedPointMinus β := hermitianFixedPointMinus_pos hβ.le
  have hplus : √2 < hermitianFixedPointPlus β := by
    rw [hermitianFixedPointPlus_def]
    linarith [Real.sqrt_nonneg (β ^ 2 - 2)]
  have hprod := hermitianFixedPointMinus_mul_hermitianFixedPointPlus (hβ.le.trans (le_abs_self β))
  exact ⟨hpos, by nlinarith [sq_sqrt_two, sqrt_two_pos], hplus⟩

/-- For $\beta > \sqrt{2}$, $f_{\mathrm{FP}}^{(-)}(\beta)$ is linearly stable:
$|\mathrm{deriv}(\mathrm{hermitianCFStep}\;\beta)(f_{\mathrm{FP}}^{(-)}(\beta))| < 1$. -/
theorem abs_deriv_hermitianFixedPointMinus_lt_one {β : ℝ} (hβ : √2 < β) :
    |deriv (hermitianCFStep β) (hermitianFixedPointMinus β)| < 1 := by
  rw [abs_deriv_hermitianCFStep_lt_one_iff (isHermitianCFFixedPoint_minus
    (hβ.le.trans (le_abs_self β)))]
  obtain ⟨hpos, hlt, _⟩ := hermitianFixedPoint_bounds_of_sqrt_two_lt hβ
  rwa [abs_of_pos hpos]

/-- For $\beta > \sqrt{2}$, $f_{\mathrm{FP}}^{(+)}(\beta)$ is linearly unstable:
$1 < |\mathrm{deriv}(\mathrm{hermitianCFStep}\;\beta)(f_{\mathrm{FP}}^{(+)}(\beta))|$. -/
theorem one_lt_abs_deriv_hermitianFixedPointPlus {β : ℝ} (hβ : √2 < β) :
    1 < |deriv (hermitianCFStep β) (hermitianFixedPointPlus β)| := by
  rw [deriv_hermitianCFStep_fixedPoint (isHermitianCFFixedPoint_plus
    (hβ.le.trans (le_abs_self β)))]
  obtain ⟨_, _, hplus⟩ := hermitianFixedPoint_bounds_of_sqrt_two_lt hβ
  have hgt : 1 < hermitianFixedPointPlus β ^ 2 / 2 := by nlinarith [sq_sqrt_two, sqrt_two_pos]
  exact hgt.trans_le (le_abs_self _)

/-- Symmetric bounds for $\beta < -\sqrt{2}$: $f_{\mathrm{FP}}^{(-)}(\beta) < -\sqrt{2}$ and
$f_{\mathrm{FP}}^{(+)}(\beta) \in (-\sqrt{2}, 0)$. -/
theorem hermitianFixedPoint_bounds_of_lt_neg_sqrt_two {β : ℝ} (hβ : β < -√2) :
    hermitianFixedPointMinus β < -√2 ∧ hermitianFixedPointPlus β ∈ Ioo (-√2) 0 := by
  obtain ⟨hpos, hlt, hplus⟩ := hermitianFixedPoint_bounds_of_sqrt_two_lt (by linarith : √2 < -β)
  rw [hermitianFixedPointMinus_neg] at hpos hlt
  rw [hermitianFixedPointPlus_neg] at hplus
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For $\beta < -\sqrt{2}$, $f_{\mathrm{FP}}^{(+)}(\beta)$ is the linearly stable fixed point:
$|\mathrm{deriv}(\mathrm{hermitianCFStep}\;\beta)(f_{\mathrm{FP}}^{(+)}(\beta))| < 1$. -/
theorem abs_deriv_fixedPointPlus_lt_one_of_lt_neg_sqrt_two {β : ℝ} (hβ : β < -√2) :
    |deriv (hermitianCFStep β) (hermitianFixedPointPlus β)| < 1 := by
  have habs : √2 ≤ |β| := by rw [abs_of_neg (by linarith [sqrt_two_pos])]; linarith
  rw [abs_deriv_hermitianCFStep_lt_one_iff (isHermitianCFFixedPoint_plus habs)]
  obtain ⟨_, hmem⟩ := hermitianFixedPoint_bounds_of_lt_neg_sqrt_two hβ
  exact abs_lt.2 ⟨hmem.1, hmem.2.trans sqrt_two_pos⟩

/-- For $\beta < -\sqrt{2}$, $f_{\mathrm{FP}}^{(-)}(\beta)$ is linearly unstable:
$1 < |\mathrm{deriv}(\mathrm{hermitianCFStep}\;\beta)(f_{\mathrm{FP}}^{(-)}(\beta))|$. -/
theorem one_lt_abs_deriv_fixedPointMinus_of_lt_neg_sqrt_two {β : ℝ} (hβ : β < -√2) :
    1 < |deriv (hermitianCFStep β) (hermitianFixedPointMinus β)| := by
  have habs : √2 ≤ |β| := by rw [abs_of_neg (by linarith [sqrt_two_pos])]; linarith
  rw [deriv_hermitianCFStep_fixedPoint (isHermitianCFFixedPoint_minus habs)]
  obtain ⟨hminus, _⟩ := hermitianFixedPoint_bounds_of_lt_neg_sqrt_two hβ
  have hgt : 1 < hermitianFixedPointMinus β ^ 2 / 2 := by nlinarith [sq_sqrt_two, sqrt_two_pos]
  exact hgt.trans_le (le_abs_self _)

private lemma hermitianFixedPointMinus_sub_step_eq {β x : ℝ} (hβ : √2 ≤ β)
    (hx : 2 * β - x ≠ 0) :
    hermitianFixedPointMinus β - hermitianCFStep β x =
      hermitianFixedPointMinus β * (hermitianFixedPointMinus β - x) / (2 * β - x) := by
  have hsum := hermitianFixedPointMinus_add_hermitianFixedPointPlus β
  have hprod := hermitianFixedPointMinus_mul_hermitianFixedPointPlus (hβ.trans (le_abs_self β))
  rw [hermitianCFStep_def, sub_div' hx]
  congr 1
  linear_combination hprod - hermitianFixedPointMinus β * hsum

private lemma step_sub_self_eq {β x : ℝ} (hβ : √2 ≤ β) (hx : 2 * β - x ≠ 0) :
    hermitianCFStep β x - x =
      (hermitianFixedPointMinus β - x) * (hermitianFixedPointPlus β - x) / (2 * β - x) := by
  have hsum := hermitianFixedPointMinus_add_hermitianFixedPointPlus β
  have hprod := hermitianFixedPointMinus_mul_hermitianFixedPointPlus (hβ.trans (le_abs_self β))
  rw [hermitianCFStep_def, div_sub' hx]
  congr 1
  linear_combination -hprod + x * hsum

/-- For $\beta \ge \sqrt{2}$, every iterate $u_n = (\mathrm{hermitianCFStep}\;\beta)^n(0)$ from
the continued-fraction initial value $u_0 = 0$ lies in $[0, f_{\mathrm{FP}}^{(-)}(\beta))$. -/
theorem iterate_hermitianCFStep_zero_mem_Ico {β : ℝ} (hβ : √2 ≤ β) (n : ℕ) :
    (hermitianCFStep β)^[n] 0 ∈ Ico 0 (hermitianFixedPointMinus β) := by
  have hf_pos := hermitianFixedPointMinus_pos hβ
  have hplus_pos := hermitianFixedPointPlus_pos hβ
  have hsum := hermitianFixedPointMinus_add_hermitianFixedPointPlus β
  induction n with
  | zero => exact ⟨le_rfl, hf_pos⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hden_pos : 0 < 2 * β - (hermitianCFStep β)^[k] 0 := by linarith [ih.2]
    refine ⟨by rw [hermitianCFStep_def]; exact div_nonneg zero_le_two hden_pos.le, ?_⟩
    have hgap := hermitianFixedPointMinus_sub_step_eq hβ hden_pos.ne'
    linarith [div_pos (mul_pos hf_pos (sub_pos.2 ih.2)) hden_pos]

/-- For $\beta \ge \sqrt{2}$, the iterates $u_n = (\mathrm{hermitianCFStep}\;\beta)^n(0)$ form a
valid denominator-free continued-fraction orbit. -/
theorem isValidHermitianCFOrbit_iterate_zero {β : ℝ} (hβ : √2 ≤ β) :
    IsValidHermitianCFOrbit β (fun n ↦ (hermitianCFStep β)^[n] 0) := fun n ↦ by
  have hden_pos : 0 < 2 * β - (hermitianCFStep β)^[n] 0 := by
    linarith [(iterate_hermitianCFStep_zero_mem_Ico hβ n).2, hermitianFixedPointPlus_pos hβ,
      hermitianFixedPointMinus_add_hermitianFixedPointPlus β]
  exact ⟨hden_pos.ne', Function.iterate_succ_apply' (hermitianCFStep β) n 0⟩

/-- For $\beta \ge \sqrt{2}$, the continued-fraction orbit
$n \mapsto (\mathrm{hermitianCFStep}\;\beta)^n(0)$ is strictly increasing. -/
theorem strictMono_iterate_hermitianCFStep_zero {β : ℝ} (hβ : √2 ≤ β) :
    StrictMono (fun n ↦ (hermitianCFStep β)^[n] 0) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    have hlt := (iterate_hermitianCFStep_zero_mem_Ico hβ n).2
    have hle_plus := hermitianFixedPointMinus_le_hermitianFixedPointPlus β
    have hden_pos : 0 < 2 * β - (hermitianCFStep β)^[n] 0 := by
      linarith [hermitianFixedPointPlus_pos hβ,
        hermitianFixedPointMinus_add_hermitianFixedPointPlus β]
    have hdiff := step_sub_self_eq hβ hden_pos.ne'
    linarith [div_pos (mul_pos (sub_pos.2 hlt) (sub_pos.2 (hlt.trans_le hle_plus))) hden_pos]

/-- For $\beta \ge \sqrt{2}$, the continued-fraction orbit
$u_n = (\mathrm{hermitianCFStep}\;\beta)^n(0)$ converges to $f_{\mathrm{FP}}^{(-)}(\beta)$ as
$n \to \infty$. -/
theorem tendsto_iterate_hermitianCFStep_zero {β : ℝ} (hβ : √2 ≤ β) :
    Tendsto (fun n ↦ (hermitianCFStep β)^[n] 0) atTop (nhds (hermitianFixedPointMinus β)) := by
  let u : ℕ → ℝ := fun n ↦ (hermitianCFStep β)^[n] 0
  have hmono : Monotone u := (strictMono_iterate_hermitianCFStep_zero hβ).monotone
  have hbdd : BddAbove (range u) := ⟨hermitianFixedPointMinus β, by
    rintro _ ⟨n, rfl⟩
    exact (iterate_hermitianCFStep_zero_mem_Ico hβ n).2.le⟩
  have htend : Tendsto u atTop (nhds (⨆ n, u n)) := tendsto_atTop_ciSup hmono hbdd
  have hle : (⨆ n, u n) ≤ hermitianFixedPointMinus β :=
    ciSup_le fun n ↦ (iterate_hermitianCFStep_zero_mem_Ico hβ n).2.le
  have hfp : IsHermitianCFFixedPoint β (⨆ n, u n) :=
    isHermitianCFFixedPoint_of_tendsto_orbit (isValidHermitianCFOrbit_iterate_zero hβ) htend
  rcases (isHermitianCFFixedPoint_iff_eq_minus_or_plus (hβ.trans (le_abs_self β))).1 hfp with
    heq | heq
  · rwa [heq] at htend
  · have hle_plus := hermitianFixedPointMinus_le_hermitianFixedPointPlus β
    have heq' : ⨆ n, u n = hermitianFixedPointMinus β := by linarith
    rwa [heq'] at htend

/-- For $\beta \ge \sqrt{2}$, the fixed-point ratio
$f_{\mathrm{FP}}^{(-)}(\beta) / f_{\mathrm{FP}}^{(+)}(\beta)$ coincides with the fixed-point
derivative $\mathrm{deriv}(\mathrm{hermitianCFStep}\;\beta)(f_{\mathrm{FP}}^{(-)}(\beta))$. -/
theorem hermitianFixedPointMinus_div_plus_eq_deriv {β : ℝ} (hβ : √2 ≤ β) :
    hermitianFixedPointMinus β / hermitianFixedPointPlus β =
      deriv (hermitianCFStep β) (hermitianFixedPointMinus β) := by
  have habs : √2 ≤ |β| := hβ.trans (le_abs_self β)
  rw [deriv_hermitianCFStep_fixedPoint (isHermitianCFFixedPoint_minus habs),
    div_eq_div_iff (hermitianFixedPointPlus_pos hβ).ne' two_ne_zero]
  linear_combination -hermitianFixedPointMinus β *
    hermitianFixedPointMinus_mul_hermitianFixedPointPlus habs

/-- For $\beta > \sqrt{2}$, the fixed-point ratio
$f_{\mathrm{FP}}^{(-)}(\beta) / f_{\mathrm{FP}}^{(+)}(\beta)$ lies strictly in $(0, 1)$. -/
theorem hermitianFixedPointMinus_div_plus_mem_Ioo {β : ℝ} (hβ : √2 < β) :
    0 < hermitianFixedPointMinus β / hermitianFixedPointPlus β ∧
      hermitianFixedPointMinus β / hermitianFixedPointPlus β < 1 := by
  obtain ⟨hpos, hlt, hplus⟩ := hermitianFixedPoint_bounds_of_sqrt_two_lt hβ
  have hplus_pos : 0 < hermitianFixedPointPlus β := sqrt_two_pos.trans hplus
  exact ⟨div_pos hpos hplus_pos, (div_lt_one hplus_pos).2 (hlt.trans hplus)⟩

/-- For $\beta \ge \sqrt{2}$, the error $|u_n - f_{\mathrm{FP}}^{(-)}(\beta)|$ is bounded by
$(f_{\mathrm{FP}}^{(-)}(\beta) / f_{\mathrm{FP}}^{(+)}(\beta))^n f_{\mathrm{FP}}^{(-)}(\beta)$
for all $n \in \mathbb{N}$. -/
theorem abs_iterate_hermitianCFStep_zero_sub_le {β : ℝ} (hβ : √2 ≤ β) (n : ℕ) :
    |(hermitianCFStep β)^[n] 0 - hermitianFixedPointMinus β| ≤
      (hermitianFixedPointMinus β / hermitianFixedPointPlus β) ^ n *
        hermitianFixedPointMinus β := by
  have hf_pos := hermitianFixedPointMinus_pos hβ
  have hplus_pos := hermitianFixedPointPlus_pos hβ
  have hsum := hermitianFixedPointMinus_add_hermitianFixedPointPlus β
  induction n with
  | zero => simp [abs_of_pos hf_pos]
  | succ k ih =>
    have hlt_k := (iterate_hermitianCFStep_zero_mem_Ico hβ k).2
    have hlt_succ := (iterate_hermitianCFStep_zero_mem_Ico hβ (k + 1)).2
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt_k)] at ih
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt_succ), Function.iterate_succ_apply']
    have hden_gt : hermitianFixedPointPlus β < 2 * β - (hermitianCFStep β)^[k] 0 := by linarith
    have hden_pos : 0 < 2 * β - (hermitianCFStep β)^[k] 0 := hplus_pos.trans hden_gt
    rw [hermitianFixedPointMinus_sub_step_eq hβ hden_pos.ne']
    have hstep_le : hermitianFixedPointMinus β *
        (hermitianFixedPointMinus β - (hermitianCFStep β)^[k] 0) /
          (2 * β - (hermitianCFStep β)^[k] 0) ≤
        (hermitianFixedPointMinus β / hermitianFixedPointPlus β) *
          (hermitianFixedPointMinus β - (hermitianCFStep β)^[k] 0) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left
        (mul_nonneg hf_pos.le (sub_nonneg.2 hlt_k.le)) hplus_pos hden_gt.le
    calc
      hermitianFixedPointMinus β *
          (hermitianFixedPointMinus β - (hermitianCFStep β)^[k] 0) /
            (2 * β - (hermitianCFStep β)^[k] 0)
        ≤ (hermitianFixedPointMinus β / hermitianFixedPointPlus β) *
            (hermitianFixedPointMinus β - (hermitianCFStep β)^[k] 0) := hstep_le
      _ ≤ (hermitianFixedPointMinus β / hermitianFixedPointPlus β) *
            ((hermitianFixedPointMinus β / hermitianFixedPointPlus β) ^ k *
              hermitianFixedPointMinus β) :=
          mul_le_mul_of_nonneg_left ih (div_nonneg hf_pos.le hplus_pos.le)
      _ = (hermitianFixedPointMinus β / hermitianFixedPointPlus β) ^ (k + 1) *
            hermitianFixedPointMinus β := by rw [pow_succ', mul_assoc]

/-- For $\beta > \sqrt{2}$, the continued-fraction iterates from $u_0 = 0$ converge geometrically
to $f_{\mathrm{FP}}^{(-)}(\beta)$ with strict contraction factor
$f_{\mathrm{FP}}^{(-)}(\beta) / f_{\mathrm{FP}}^{(+)}(\beta) \in (0, 1)$. -/
theorem geometric_convergence_iterate_hermitianCFStep_zero {β : ℝ} (hβ : √2 < β) :
    (0 < hermitianFixedPointMinus β / hermitianFixedPointPlus β ∧
      hermitianFixedPointMinus β / hermitianFixedPointPlus β < 1) ∧
      ∀ n, |(hermitianCFStep β)^[n] 0 - hermitianFixedPointMinus β| ≤
        (hermitianFixedPointMinus β / hermitianFixedPointPlus β) ^ n *
          hermitianFixedPointMinus β :=
  ⟨hermitianFixedPointMinus_div_plus_mem_Ioo hβ, abs_iterate_hermitianCFStep_zero_sub_le hβ.le⟩

/-- Exact remainder identity $f_{\mathrm{FP}}^{(-)}(\beta) - 1/\beta =
2 / (\beta (f_{\mathrm{FP}}^{(+)}(\beta))^2)$ for all $\beta \ge \sqrt{2}$. -/
theorem hermitianFixedPointMinus_sub_one_div_eq {β : ℝ} (hβ : √2 ≤ β) :
    hermitianFixedPointMinus β - 1 / β = 2 / (β * hermitianFixedPointPlus β ^ 2) := by
  have hβ_pos : 0 < β := sqrt_two_pos.trans_le hβ
  have hplus_pos : 0 < hermitianFixedPointPlus β := by
    rw [hermitianFixedPointPlus_def]
    linarith [sqrt_two_pos, Real.sqrt_nonneg (β ^ 2 - 2)]
  have hsq : √(β ^ 2 - 2) ^ 2 = β ^ 2 - 2 :=
    Real.sq_sqrt (sub_nonneg.2 (sqrt_two_le_abs_iff.1 (hβ.trans (le_abs_self β))))
  have hden_ne : β * hermitianFixedPointPlus β ^ 2 ≠ 0 :=
    mul_ne_zero hβ_pos.ne' (pow_ne_zero 2 hplus_pos.ne')
  rw [eq_div_iff hden_ne, hermitianFixedPointMinus_def, hermitianFixedPointPlus_def]
  have hcalc : (β - √(β ^ 2 - 2) - 1 / β) * (β * (β + √(β ^ 2 - 2)) ^ 2) =
      ((β - √(β ^ 2 - 2)) * β - 1) * (β + √(β ^ 2 - 2)) ^ 2 := by field_simp [hβ_pos.ne']
  rw [hcalc]
  linear_combination (-β ^ 2 - β * √(β ^ 2 - 2) - 1) * hsq

/-- Large-$\beta$ asymptotics $f_{\mathrm{FP}}^{(-)}(\beta) - 1/\beta = \mathcal{O}(1/\beta^3)$
as $\beta \to +\infty$. -/
theorem isBigO_hermitianFixedPointMinus_sub_one_div :
    (fun β : ℝ ↦ hermitianFixedPointMinus β - 1 / β) =O[atTop] (fun β : ℝ ↦ 1 / β ^ 3) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop √2] with β hβ
  have hβ_pos : 0 < β := sqrt_two_pos.trans_le hβ
  have hplus_ge : β ≤ hermitianFixedPointPlus β := by
    rw [hermitianFixedPointPlus_def]
    linarith [Real.sqrt_nonneg (β ^ 2 - 2)]
  have hplus_pos : 0 < hermitianFixedPointPlus β := hβ_pos.trans_le hplus_ge
  rw [hermitianFixedPointMinus_sub_one_div_eq hβ, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos two_pos (mul_pos hβ_pos (sq_pos_of_pos hplus_pos))),
    abs_of_pos (one_div_pos.2 (pow_pos hβ_pos 3)), mul_one_div]
  refine div_le_div_of_nonneg_left zero_le_two (pow_pos hβ_pos 3) ?_
  calc
    β ^ 3 = β * β ^ 2 := by ring
    _ ≤ β * hermitianFixedPointPlus β ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ_pos.le hplus_ge 2) hβ_pos.le

/-! ### 4. Threshold expansion at $\beta = \sqrt{2}(1 + \delta^2)$ -/

/-- Threshold potential parameterization $\beta(\delta) = \sqrt{2}(1 + \delta^2) \ge \sqrt{2}$. -/
noncomputable def hermitianThresholdBeta (δ : ℝ) : ℝ := √2 * (1 + δ ^ 2)

theorem hermitianThresholdBeta_def (δ : ℝ) :
    hermitianThresholdBeta δ = √2 * (1 + δ ^ 2) := rfl

@[simp, grind =]
theorem hermitianThresholdBeta_zero : hermitianThresholdBeta 0 = √2 := by
  simp [hermitianThresholdBeta_def]

@[simp, grind =]
theorem hermitianThresholdBeta_neg (δ : ℝ) :
    hermitianThresholdBeta (-δ) = hermitianThresholdBeta δ := by
  simp [hermitianThresholdBeta_def]

/-- For every $\delta \in \mathbb{R}$, $\sqrt{2} \le \beta(\delta)$. -/
theorem sqrt_two_le_hermitianThresholdBeta (δ : ℝ) : √2 ≤ hermitianThresholdBeta δ := by
  rw [hermitianThresholdBeta_def]
  nlinarith [sqrt_two_pos, sq_nonneg δ]

private lemma hermitianThresholdBeta_sq_sub_two (δ : ℝ) :
    hermitianThresholdBeta δ ^ 2 - 2 = δ ^ 2 * (4 + 2 * δ ^ 2) := by
  rw [hermitianThresholdBeta_def, mul_pow, sq_sqrt_two]
  ring

private lemma sqrt_hermitianThresholdBeta_sq_sub_two (δ : ℝ) :
    √(hermitianThresholdBeta δ ^ 2 - 2) = |δ| * √(4 + 2 * δ ^ 2) := by
  rw [hermitianThresholdBeta_sq_sub_two, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq_eq_abs]

private lemma norm_threshold_linear_rem_le {δ : ℝ} (hδ : |δ| ≤ 1) :
    ‖hermitianThresholdBeta δ * √(hermitianThresholdBeta δ ^ 2 - 2) - 2 * √2 * |δ|‖ ≤
      8 * δ ^ 2 := by
  rw [Real.norm_eq_abs, sqrt_hermitianThresholdBeta_sq_sub_two, hermitianThresholdBeta_def]
  have hfac : √2 * (1 + δ ^ 2) * (|δ| * √(4 + 2 * δ ^ 2)) - 2 * √2 * |δ| =
      √2 * |δ| * ((√(4 + 2 * δ ^ 2) - 2) + δ ^ 2 * √(4 + 2 * δ ^ 2)) := by ring
  rw [hfac]
  have hr_ge : 2 ≤ √(4 + 2 * δ ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg δ]
  have hr_le : √(4 + 2 * δ ^ 2) ≤ 2 + δ ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg (δ ^ 2)]⟩
  have hsq_le : δ ^ 2 ≤ 1 := by rw [← sq_abs δ]; nlinarith [abs_nonneg δ]
  have hinner_nonneg : 0 ≤ (√(4 + 2 * δ ^ 2) - 2) + δ ^ 2 * √(4 + 2 * δ ^ 2) := by
    have h2 : 0 ≤ δ ^ 2 * √(4 + 2 * δ ^ 2) := by positivity
    linarith
  have hinner_le : (√(4 + 2 * δ ^ 2) - 2) + δ ^ 2 * √(4 + 2 * δ ^ 2) ≤ 4 * δ ^ 2 := by
    nlinarith [sq_nonneg δ]
  have hsqrt2_le : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hprod_nonneg :
      0 ≤ √2 * |δ| * ((√(4 + 2 * δ ^ 2) - 2) + δ ^ 2 * √(4 + 2 * δ ^ 2)) :=
    mul_nonneg (mul_nonneg sqrt_two_pos.le (abs_nonneg δ)) hinner_nonneg
  rw [abs_of_nonneg hprod_nonneg]
  have h_abs_mul : √2 * |δ| ≤ 2 := by nlinarith [sqrt_two_pos, abs_nonneg δ]
  nlinarith [sq_nonneg δ]

private lemma threshold_quad_and_lin_norm_le {δ : ℝ} (hδ : |δ| ≤ 1) :
    ‖hermitianThresholdBeta δ ^ 2 - 2‖ ≤ 6 * δ ^ 2 ∧
      ‖hermitianThresholdBeta δ * √(hermitianThresholdBeta δ ^ 2 - 2) - 2 * √2 * |δ|‖ ≤
        8 * δ ^ 2 := by
  have hsq_le : δ ^ 2 ≤ 1 := by rw [← sq_abs δ]; nlinarith [abs_nonneg δ]
  refine ⟨?_, norm_threshold_linear_rem_le hδ⟩
  rw [Real.norm_eq_abs, hermitianThresholdBeta_sq_sub_two, abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg δ]

/-- Sharp threshold expansion for the upper fixed point:
$[f_{\mathrm{FP}}^{(+)}(\sqrt{2}(1 + \delta^2))]^2 / 2 - (1 + 2\sqrt{2}|\delta|) =
\mathcal{O}(\delta^2)$ as $\delta \to 0$. -/
theorem isBigO_sq_hermitianFixedPointPlus_one_add_two_sqrt_two :
    (fun δ : ℝ ↦ (hermitianFixedPointPlus (hermitianThresholdBeta δ)) ^ 2 / 2 -
      (1 + 2 * √2 * |δ|)) =O[nhds 0] (fun δ : ℝ ↦ δ ^ 2) := by
  refine IsBigO.of_bound 14 ?_
  have hmem : {δ : ℝ | |δ| ≤ 1} ∈ nhds (0 : ℝ) := by
    simpa [Metric.closedBall, Real.dist_eq] using Metric.closedBall_mem_nhds (0 : ℝ) one_pos
  filter_upwards [hmem] with δ hδ
  have hsq_root : √(hermitianThresholdBeta δ ^ 2 - 2) ^ 2 = hermitianThresholdBeta δ ^ 2 - 2 := by
    rw [hermitianThresholdBeta_sq_sub_two]; exact Real.sq_sqrt (by positivity)
  have hid : (hermitianFixedPointPlus (hermitianThresholdBeta δ)) ^ 2 / 2 - (1 + 2 * √2 * |δ|) =
      (hermitianThresholdBeta δ ^ 2 - 2) +
        (hermitianThresholdBeta δ * √(hermitianThresholdBeta δ ^ 2 - 2) - 2 * √2 * |δ|) := by
    rw [hermitianFixedPointPlus_def]; linear_combination hsq_root / 2
  rw [hid, Real.norm_eq_abs (δ ^ 2), abs_of_nonneg (sq_nonneg δ)]
  obtain ⟨hq, hl⟩ := threshold_quad_and_lin_norm_le hδ
  linarith [norm_add_le (hermitianThresholdBeta δ ^ 2 - 2)
    (hermitianThresholdBeta δ * √(hermitianThresholdBeta δ ^ 2 - 2) - 2 * √2 * |δ|)]

/-- Sharp threshold expansion for the lower fixed point:
$[f_{\mathrm{FP}}^{(-)}(\sqrt{2}(1 + \delta^2))]^2 / 2 - (1 - 2\sqrt{2}|\delta|) =
\mathcal{O}(\delta^2)$ as $\delta \to 0$. -/
theorem isBigO_sq_hermitianFixedPointMinus_one_sub_two_sqrt_two :
    (fun δ : ℝ ↦ (hermitianFixedPointMinus (hermitianThresholdBeta δ)) ^ 2 / 2 -
      (1 - 2 * √2 * |δ|)) =O[nhds 0] (fun δ : ℝ ↦ δ ^ 2) := by
  refine IsBigO.of_bound 14 ?_
  have hmem : {δ : ℝ | |δ| ≤ 1} ∈ nhds (0 : ℝ) := by
    simpa [Metric.closedBall, Real.dist_eq] using Metric.closedBall_mem_nhds (0 : ℝ) one_pos
  filter_upwards [hmem] with δ hδ
  have hsq_root : √(hermitianThresholdBeta δ ^ 2 - 2) ^ 2 = hermitianThresholdBeta δ ^ 2 - 2 := by
    rw [hermitianThresholdBeta_sq_sub_two]; exact Real.sq_sqrt (by positivity)
  have hid : (hermitianFixedPointMinus (hermitianThresholdBeta δ)) ^ 2 / 2 - (1 - 2 * √2 * |δ|) =
      (hermitianThresholdBeta δ ^ 2 - 2) -
        (hermitianThresholdBeta δ * √(hermitianThresholdBeta δ ^ 2 - 2) - 2 * √2 * |δ|) := by
    rw [hermitianFixedPointMinus_def]; linear_combination hsq_root / 2
  rw [hid, Real.norm_eq_abs (δ ^ 2), abs_of_nonneg (sq_nonneg δ)]
  obtain ⟨hq, hl⟩ := threshold_quad_and_lin_norm_le hδ
  linarith [norm_sub_le (hermitianThresholdBeta δ ^ 2 - 2)
    (hermitianThresholdBeta δ * √(hermitianThresholdBeta δ ^ 2 - 2) - 2 * √2 * |δ|)]

private lemma not_isBigO_sqrt_two_mul_abs :
    ¬ ((fun δ : ℝ ↦ √2 * |δ|) =O[nhdsWithin 0 {0}ᶜ] (fun δ : ℝ ↦ δ ^ 2)) := by
  intro hbig
  obtain ⟨C, hC⟩ := isBigO_iff.1 hbig
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.1 hC
  let δ : ℝ := min (ε / 2) (1 / (|C| + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (one_div_pos.2 (by positivity))
  have hδ_ball : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have hbound : ‖√2 * |δ|‖ ≤ C * ‖δ ^ 2‖ := hε ⟨hδ_ball, hδ_pos.ne'⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos sqrt_two_pos (abs_pos.2 hδ_pos.ne')),
    abs_of_pos hδ_pos, abs_of_pos (sq_pos_of_pos hδ_pos)] at hbound
  have hbound' : √2 * δ ≤ |C| * δ ^ 2 :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg δ))
  have hle_sqrt : √2 ≤ |C| * δ := by nlinarith
  have hδ_le_inv : δ ≤ 1 / (|C| + 1) := min_le_right _ _
  have hmul_lt_one : |C| * δ < 1 := by
    have hden_pos : 0 < |C| + 1 := by positivity
    calc
      |C| * δ ≤ |C| * (1 / (|C| + 1)) := mul_le_mul_of_nonneg_left hδ_le_inv (abs_nonneg C)
      _ = |C| / (|C| + 1) := mul_one_div _ _
      _ < 1 := (div_lt_one hden_pos).2 (by linarith)
  have hsqrt_gt_one : (1 : ℝ) < √2 := by nlinarith [sq_sqrt_two, sqrt_two_pos]
  linarith

/-- Refutation of the literal $+ \sqrt{2}|\delta|$ threshold expansion on the punctured
neighborhood of $0$:
$[f_{\mathrm{FP}}^{(+)}(\sqrt{2}(1 + \delta^2))]^2 / 2 - (1 + \sqrt{2}|\delta|)$
is not $\mathcal{O}(\delta^2)$ along $\mathcal{N}_{\ne 0}(0)$. -/
theorem not_isBigO_sq_hermitianFixedPointPlus_one_add_sqrt_two :
    ¬ ((fun δ : ℝ ↦ (hermitianFixedPointPlus (hermitianThresholdBeta δ)) ^ 2 / 2 -
        (1 + √2 * |δ|)) =O[nhdsWithin 0 {0}ᶜ] (fun δ : ℝ ↦ δ ^ 2)) := by
  intro hlit
  have htrue : (fun δ : ℝ ↦ (hermitianFixedPointPlus (hermitianThresholdBeta δ)) ^ 2 / 2 -
      (1 + 2 * √2 * |δ|)) =O[nhdsWithin 0 {0}ᶜ] (fun δ : ℝ ↦ δ ^ 2) :=
    isBigO_sq_hermitianFixedPointPlus_one_add_two_sqrt_two.mono nhdsWithin_le_nhds
  have hdiff := hlit.sub htrue
  have hcongr : (fun δ : ℝ ↦ ((hermitianFixedPointPlus (hermitianThresholdBeta δ)) ^ 2 / 2 -
      (1 + √2 * |δ|)) - ((hermitianFixedPointPlus (hermitianThresholdBeta δ)) ^ 2 / 2 -
      (1 + 2 * √2 * |δ|))) = (fun δ : ℝ ↦ √2 * |δ|) := by ext δ; ring
  rw [hcongr] at hdiff
  exact not_isBigO_sqrt_two_mul_abs hdiff

/-- Refutation of the literal $- \sqrt{2}|\delta|$ threshold expansion on the punctured
neighborhood of $0$:
$[f_{\mathrm{FP}}^{(-)}(\sqrt{2}(1 + \delta^2))]^2 / 2 - (1 - \sqrt{2}|\delta|)$
is not $\mathcal{O}(\delta^2)$ along $\mathcal{N}_{\ne 0}(0)$. -/
theorem not_isBigO_sq_hermitianFixedPointMinus_one_sub_sqrt_two :
    ¬ ((fun δ : ℝ ↦ (hermitianFixedPointMinus (hermitianThresholdBeta δ)) ^ 2 / 2 -
        (1 - √2 * |δ|)) =O[nhdsWithin 0 {0}ᶜ] (fun δ : ℝ ↦ δ ^ 2)) := by
  intro hlit
  have htrue : (fun δ : ℝ ↦ (hermitianFixedPointMinus (hermitianThresholdBeta δ)) ^ 2 / 2 -
      (1 - 2 * √2 * |δ|)) =O[nhdsWithin 0 {0}ᶜ] (fun δ : ℝ ↦ δ ^ 2) :=
    isBigO_sq_hermitianFixedPointMinus_one_sub_two_sqrt_two.mono nhdsWithin_le_nhds
  have hdiff := htrue.sub hlit
  have hcongr : (fun δ : ℝ ↦ ((hermitianFixedPointMinus (hermitianThresholdBeta δ)) ^ 2 / 2 -
      (1 - 2 * √2 * |δ|)) - ((hermitianFixedPointMinus (hermitianThresholdBeta δ)) ^ 2 / 2 -
      (1 - √2 * |δ|))) = (fun δ : ℝ ↦ √2 * |δ|) := by ext δ; ring
  rw [hcongr] at hdiff
  exact not_isBigO_sqrt_two_mul_abs hdiff

end Papers.arxiv_2504_16424
