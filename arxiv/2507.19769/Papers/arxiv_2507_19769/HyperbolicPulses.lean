module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Solitons of
   the Symmetric $ϕ^4$-$ϕ^2 |ϕ|$-$ϕ^2$ Triple Well Model", arXiv:2507.19769 (v1),
   https://arxiv.org/abs/2507.19769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2507_19769.HyperbolicKinks
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Pulse Solutions I and II for $a, b > 0$

Formalizes Sections 3.3–3.4 of Khare and Saxena (`arXiv:2507.19769v1`), covering Pulse
Solution I for $0 < \mu < 2/9$ (Eqs. `(1.1)`–`(1.3)`), Pulse Solution II for
$2/9 < \mu < 1/4$ (Eqs. `(1.4)`–`(1.14)`), and their kink–antikink superposition identities
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_19769.pulseOne`, `Papers.arxiv_2507_19769.pulseOne_isSolution`,
  `Papers.arxiv_2507_19769.inv_sinh_sq_add_cosh_sq`,
  `Papers.arxiv_2507_19769.pulseOne_eq_tanh_sub`: Pulse Solution I for $0 < \mu < 2/9$
  (Eqs. `(1.1)`–`(1.3)`).
* `Papers.arxiv_2507_19769.pulseTwo`, `Papers.arxiv_2507_19769.pulseTwo_isSolution`,
  `Papers.arxiv_2507_19769.pulseTwo_eq_sub_tanh`,
  `Papers.arxiv_2507_19769.pulseTwo_eq1_13_counterexample`: Pulse Solution II for
  $2/9 < \mu < 1/4$ (Eqs. `(1.4)`–`(1.14)`).

## Source correspondence

* `asphi8.tex`: Section 3 (lines 402–513), Eqs. `(1.1)`–`(1.14)`.

## Source notes

* In Pulse Solution II, Eq. `(1.13)` (line 488) prints $1/\mu = 2y[(2B+1)-y]^2/(B(B+1)[3(2B+1)-4y])$
  with prefactor $2$ instead of $9$; eliminating $D$ and $\beta$ from Eqs. `(1.5)`–`(1.8)` yields
  prefactor $9$ (`inv_pulseTwoMu_eq` and `pulseTwo_eq1_13_counterexample` at $B = 1/2$).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19769

/-! ### 5. Subsection 3.3: Pulse Solution I for $0 < \mu < 2/9$ (Eqs. `(1.1)`–`(1.3)`) -/

/-- Parameter $\mu(B) = \frac{8B(B + 1)}{9(2B + 1)^2}$ for Pulse Solution I (Eq. `(1.2)`). -/
@[expose] def pulseOneMu (B : ℝ) : ℝ := (8 * B * (B + 1)) / (9 * (2 * B + 1) ^ 2)

theorem pulseOneMu_def (B : ℝ) : pulseOneMu B = (8 * B * (B + 1)) / (9 * (2 * B + 1) ^ 2) := rfl

/-- Inverse width $\beta(B) = \frac{\sqrt{\mu(B)}}{2}$ for Pulse Solution I (Eq. `(1.2)`). -/
@[expose] def pulseOneBeta (B : ℝ) : ℝ := √(pulseOneMu B) / 2

theorem pulseOneBeta_def (B : ℝ) : pulseOneBeta B = √(pulseOneMu B) / 2 := rfl

/-- Amplitude $A(B) = \frac{3(2B + 1)\mu(B)}{2}$ for Pulse Solution I (Eq. `(1.2)`). -/
@[expose] def pulseOneAmp (B : ℝ) : ℝ := (3 * (2 * B + 1) * pulseOneMu B) / 2

theorem pulseOneAmp_def (B : ℝ) : pulseOneAmp B = (3 * (2 * B + 1) * pulseOneMu B) / 2 := rfl

/-- Pulse Solution I $\phi(x) = \frac{A}{B + \cosh^2(\beta x)}$ from Eq. `(1.1)`. -/
@[expose] def pulseOne (B x : ℝ) : ℝ :=
  pulseOneAmp B / (B + Real.cosh (pulseOneBeta B * x) ^ 2)

theorem pulseOne_def (B x : ℝ) :
    pulseOne B x = pulseOneAmp B / (B + Real.cosh (pulseOneBeta B * x) ^ 2) := rfl

/-- For $B > 0$, $\frac{9\mu(B)}{2} = \frac{4B(B + 1)}{(2B + 1)^2} < 1$ and
$0 < \mu(B) < 2/9$ (Eq. `(1.2)` and line 413). -/
theorem pulseOneMu_bounds {B : ℝ} (hB : 0 < B) :
    0 < pulseOneMu B ∧ pulseOneMu B < 2 / 9 ∧
      (9 * pulseOneMu B) / 2 = (4 * B * (B + 1)) / (2 * B + 1) ^ 2 := by
  rw [pulseOneMu_def]; have hden : 0 < (2 * B + 1) ^ 2 := by positivity
  exact ⟨by positivity, by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith,
    by field_simp; ring⟩

/-- Strict positivity $\phi(x) > 0$ of Pulse Solution I for all $B > 0$ and $x \in \mathbb{R}$. -/
theorem pulseOne_pos {B : ℝ} (hB : 0 < B) (x : ℝ) : 0 < pulseOne B x := by
  obtain ⟨hμ0, _, _⟩ := pulseOneMu_bounds hB; rw [pulseOne_def]
  exact div_pos (by rw [pulseOneAmp_def]; positivity)
    (by linarith [sq_nonneg (Real.cosh (pulseOneBeta B * x))])

private theorem hasDerivAt_inv_add_cosh_sq (B β x : ℝ) (hden : B + Real.cosh (β * x) ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ 1 / (B + Real.cosh (β * t) ^ 2))
      (-(2 * β * Real.sinh (β * x) * Real.cosh (β * x)) / (B + Real.cosh (β * x) ^ 2) ^ 2) x := by
  have hch : HasDerivAt (fun t ↦ Real.cosh (β * t)) (Real.sinh (β * x) * β) x :=
    (Real.hasDerivAt_cosh (β * x)).comp x (by simpa using (hasDerivAt_id x).const_mul β)
  rw [show (fun t ↦ 1 / (B + Real.cosh (β * t) ^ 2)) = fun t ↦ (B + Real.cosh (β * t) ^ 2)⁻¹ from
    funext fun _ ↦ one_div _]
  refine (((hch.pow 2).const_add B).inv hden).congr_deriv ?_; dsimp only [Pi.pow_apply]; ring

private theorem hasDerivAt_second_inv_add_cosh_sq (B β x : ℝ)
    (hden : B + Real.cosh (β * x) ^ 2 ≠ 0) :
    HasDerivAt
      (fun t ↦ -(2 * β * Real.sinh (β * t) * Real.cosh (β * t)) / (B + Real.cosh (β * t) ^ 2) ^ 2)
      ((β ^ 2 * (4 * (B + Real.cosh (β * x) ^ 2) ^ 2 -
        6 * (2 * B + 1) * (B + Real.cosh (β * x) ^ 2) + 8 * B * (B + 1))) /
        (B + Real.cosh (β * x) ^ 2) ^ 3) x := by
  have hlin : HasDerivAt (fun t ↦ β * t) β x := by simpa using (hasDerivAt_id x).const_mul β
  have hsh : HasDerivAt (fun t ↦ Real.sinh (β * t)) (Real.cosh (β * x) * β) x :=
    (Real.hasDerivAt_sinh (β * x)).comp x hlin
  have hch : HasDerivAt (fun t ↦ Real.cosh (β * t)) (Real.sinh (β * x) * β) x :=
    (Real.hasDerivAt_cosh (β * x)).comp x hlin
  have hnum : HasDerivAt (fun t ↦ -(2 * β * Real.sinh (β * t) * Real.cosh (β * t)))
      (-(2 * β * ((Real.cosh (β * x) * β) * Real.cosh (β * x) +
        Real.sinh (β * x) * (Real.sinh (β * x) * β)))) x := by
    have hmul := (hsh.mul hch).const_mul (-(2 * β))
    have hfn : (fun t ↦ -(2 * β * Real.sinh (β * t) * Real.cosh (β * t))) =
        fun t ↦ -(2 * β) * (Real.sinh (β * t) * Real.cosh (β * t)) := funext fun _ ↦ by ring
    rw [hfn]; exact hmul.congr_deriv (by ring)
  refine (hnum.div (((hch.pow 2).const_add B).pow 2) (pow_ne_zero 2 hden)).congr_deriv ?_
  dsimp only [Pi.pow_apply]; field_simp
  rw [show Real.sinh (β * x) ^ 2 = Real.cosh (β * x) ^ 2 - 1 by
    linarith [Real.cosh_sq_sub_sinh_sq (β * x)]]; ring

/-- Pulse Solution I solves Eq. `(8)` and Eq. `(7)` for all $B > 0$. -/
theorem pulseOne_isSmoothSolution {B : ℝ} (hB : 0 < B) :
    IsHyperbolicSmoothFieldEqSolution (pulseOneMu B) (pulseOne B) := by
  obtain ⟨hμ0, _, hμ_eq⟩ := pulseOneMu_bounds hB
  set μ := pulseOneMu B; set β := pulseOneBeta B; set A := pulseOneAmp B
  have hβ2 : 4 * β ^ 2 = μ := by
    change 4 * (√(pulseOneMu B) / 2) ^ 2 = pulseOneMu B
    rw [div_pow, Real.sq_sqrt (le_of_lt hμ0)]; ring
  let d1 : ℝ → ℝ := fun x ↦ A * (-(2 * β * Real.sinh (β * x) * Real.cosh (β * x)) /
    (B + Real.cosh (β * x) ^ 2) ^ 2)
  let d2 : ℝ → ℝ := fun x ↦ A * ((β ^ 2 * (4 * (B + Real.cosh (β * x) ^ 2) ^ 2 -
    6 * (2 * B + 1) * (B + Real.cosh (β * x) ^ 2) + 8 * B * (B + 1))) /
    (B + Real.cosh (β * x) ^ 2) ^ 3)
  refine isHyperbolicSmoothFieldEqSolutionOn_of_hasDerivAt isOpen_univ (ϕ' := d1) (ϕ'' := d2)
    (fun x _ ↦ by
      rw [show pulseOne B = fun t ↦ A * (1 / (B + Real.cosh (β * t) ^ 2)) from
        funext fun t ↦ by rw [pulseOne_def]; ring]
      exact (hasDerivAt_inv_add_cosh_sq B β x
        (by linarith [sq_nonneg (Real.cosh (β * x))])).const_mul A)
    (fun x _ ↦ (hasDerivAt_second_inv_add_cosh_sq B β x
      (by linarith [sq_nonneg (Real.cosh (β * x))])).const_mul A)
    (fun x _ ↦ ?_)
  dsimp only [d2]; rw [hyperbolicSmoothFieldEqRHS_def, pulseOne_def]
  set D := B + Real.cosh (β * x) ^ 2
  have hD0 : D ≠ 0 := by dsimp only [D]; linarith [sq_nonneg (Real.cosh (β * x))]
  change A * ((β ^ 2 * (4 * D ^ 2 - 6 * (2 * B + 1) * D + 8 * B * (B + 1))) / D ^ 3) =
    (A / D) ^ 3 - (A / D) ^ 2 + μ * (A / D)
  have h8B : B * 8 * (B + 1) = 36 * (2 * B + 1) ^ 2 * β ^ 2 := by
    have : 2 * B + 1 ≠ 0 := by positivity
    field_simp at hμ_eq; rw [← hβ2] at hμ_eq; linarith
  have hA_β : A = 6 * (2 * B + 1) * β ^ 2 := by
    change (3 * (2 * B + 1) * μ) / 2 = _; rw [← hβ2]; ring
  field_simp; rw [hA_β, ← hβ2, h8B]; ring

theorem pulseOne_isSolution {B : ℝ} (hB : 0 < B) :
    IsHyperbolicFieldEqSolution (pulseOneMu B) (pulseOne B) :=
  IsHyperbolicSmoothFieldEqSolutionOn.toFieldEq_of_nonneg (pulseOne_isSmoothSolution hB)
    (fun x _ ↦ le_of_lt (pulseOne_pos hB x))

/-- **Hyperbolic identity Eq. `(1.2a)` (line 420)**:
$\frac{1}{\sinh^2(\Delta) + \cosh^2(y)} =
\frac{\tanh(y + \Delta) - \tanh(y - \Delta)}{\sinh(2\Delta)}$ for $\Delta \ne 0$. -/
theorem inv_sinh_sq_add_cosh_sq {Δ : ℝ} (hΔ : Δ ≠ 0) (y : ℝ) :
    1 / (Real.sinh Δ ^ 2 + Real.cosh y ^ 2) =
      (Real.tanh (y + Δ) - Real.tanh (y - Δ)) / Real.sinh (2 * Δ) := by
  have h2Δ : Real.sinh (2 * Δ) ≠ 0 := Real.sinh_ne_zero.mpr (by positivity)
  have hcp : Real.cosh (y + Δ) ≠ 0 := (Real.cosh_pos _).ne'
  have hcm : Real.cosh (y - Δ) ≠ 0 := (Real.cosh_pos _).ne'
  have hnum : Real.tanh (y + Δ) - Real.tanh (y - Δ) =
      Real.sinh (2 * Δ) / (Real.cosh (y + Δ) * Real.cosh (y - Δ)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_sub_div _ _ hcp hcm]
    congr 1; simpa [show (y + Δ) - (y - Δ) = 2 * Δ by ring] using
      (Real.sinh_sub (y + Δ) (y - Δ)).symm
  have hprod : Real.cosh (y + Δ) * Real.cosh (y - Δ) = Real.sinh Δ ^ 2 + Real.cosh y ^ 2 := by
    rw [Real.cosh_add, Real.cosh_sub]
    have hcΔ : Real.cosh Δ ^ 2 = 1 + Real.sinh Δ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq Δ]
    have hsy : Real.sinh y ^ 2 = Real.cosh y ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq y]
    linear_combination Real.cosh y ^ 2 * hcΔ - Real.sinh Δ ^ 2 * hsy
  rw [hnum, hprod]; field_simp

private theorem sinh_sq_mul_add_one (Δ : ℝ) :
    Real.sinh Δ ^ 2 * (Real.sinh Δ ^ 2 + 1) = (Real.sinh (2 * Δ) / 2) ^ 2 := by
  have hc : Real.cosh Δ ^ 2 = 1 + Real.sinh Δ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq Δ]
  rw [Real.sinh_two_mul]; linear_combination -Real.sinh Δ ^ 2 * hc

/-- **Kink–antikink superposition Eq. `(1.3)` (line 426)**: for $B = \sinh^2(\Delta)$
($\Delta > 0$), $\mathrm{pulseOne}(\sinh^2\Delta, x) =
\sqrt{\frac{\mu}{2}}[\tanh(\beta x + \Delta) - \tanh(\beta x - \Delta)]$. -/
theorem pulseOne_eq_tanh_sub {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    pulseOne (Real.sinh Δ ^ 2) x = √(pulseOneMu (Real.sinh Δ ^ 2) / 2) *
      (Real.tanh (pulseOneBeta (Real.sinh Δ ^ 2) * x + Δ) -
        Real.tanh (pulseOneBeta (Real.sinh Δ ^ 2) * x - Δ)) := by
  set B := Real.sinh Δ ^ 2; have h2Δ : 0 < Real.sinh (2 * Δ) := Real.sinh_pos_iff.mpr (by linarith)
  have h2B1 : 2 * B + 1 = Real.cosh (2 * Δ) := by
    rw [Real.cosh_two_mul]; dsimp only [B]; linarith [Real.cosh_sq_sub_sinh_sq Δ]
  have hsh0 : Real.sinh (2 * Δ) ≠ 0 := ne_of_gt h2Δ
  have hμ_eq : pulseOneMu B = 2 * (Real.sinh (2 * Δ) / (3 * Real.cosh (2 * Δ))) ^ 2 := by
    rw [pulseOneMu_def, h2B1, show 8 * B * (B + 1) = 2 * Real.sinh (2 * Δ) ^ 2 by
      dsimp only [B]; linear_combination 8 * sinh_sq_mul_add_one Δ]; field_simp; norm_num
  have hsqrt_μ : √(pulseOneMu B / 2) = Real.sinh (2 * Δ) / (3 * Real.cosh (2 * Δ)) := by
    rw [hμ_eq, show 2 * (Real.sinh (2 * Δ) / (3 * Real.cosh (2 * Δ))) ^ 2 / 2 =
      (Real.sinh (2 * Δ) / (3 * Real.cosh (2 * Δ))) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hA_div :
      pulseOneAmp B / Real.sinh (2 * Δ) = Real.sinh (2 * Δ) / (3 * Real.cosh (2 * Δ)) := by
    rw [pulseOneAmp_def, hμ_eq, h2B1]; field_simp
  rw [pulseOne_def, ← mul_one_div, inv_sinh_sq_add_cosh_sq (ne_of_gt hΔ), hsqrt_μ, ← hA_div]; ring

/-! ### 6. Subsection 3.4: Pulse Solution II for $2/9 < \mu < 1/4$ (Eqs. `(1.4)`–`(1.14)`) -/

/-- Lower root $y(B) = \frac{3(2B + 1) - \sqrt{(2B + 1)^2 + 8}}{4}$ of Eq. `(1.9)`
(Eq. `(1.12)`). -/
@[expose] def pulseTwoY (B : ℝ) : ℝ := (3 * (2 * B + 1) - √((2 * B + 1) ^ 2 + 8)) / 4

theorem pulseTwoY_def (B : ℝ) :
    pulseTwoY B = (3 * (2 * B + 1) - √((2 * B + 1) ^ 2 + 8)) / 4 := rfl

/-- Background field $D(B) = \frac{3(2B + 1) - 2y(B)}{6((2B + 1) - y(B))}$ solving
Eqs. `(1.5)`–`(1.8)`. -/
@[expose] def pulseTwoD (B : ℝ) : ℝ :=
  (3 * (2 * B + 1) - 2 * pulseTwoY B) / (6 * ((2 * B + 1) - pulseTwoY B))

theorem pulseTwoD_def (B : ℝ) :
    pulseTwoD B = (3 * (2 * B + 1) - 2 * pulseTwoY B) / (6 * ((2 * B + 1) - pulseTwoY B)) := rfl

/-- Inverse width $\beta(B) = \frac{\sqrt{D(B)(2D(B) - 1)}}{2}$ for Pulse Solution II
(Eq. `(1.7)`). -/
@[expose] def pulseTwoBeta (B : ℝ) : ℝ := √(pulseTwoD B * (2 * pulseTwoD B - 1)) / 2

theorem pulseTwoBeta_def (B : ℝ) :
    pulseTwoBeta B = √(pulseTwoD B * (2 * pulseTwoD B - 1)) / 2 := rfl

/-- Dip amplitude $A(B) = y(B) D(B)$ for Pulse Solution II (Eq. `(1.12)`). -/
@[expose] def pulseTwoA (B : ℝ) : ℝ := pulseTwoY B * pulseTwoD B

theorem pulseTwoA_def (B : ℝ) : pulseTwoA B = pulseTwoY B * pulseTwoD B := rfl

/-- Parameter $\mu(B) = D(B)(1 - D(B))$ for Pulse Solution II (Eq. `(1.5)`). -/
@[expose] def pulseTwoMu (B : ℝ) : ℝ := pulseTwoD B * (1 - pulseTwoD B)

theorem pulseTwoMu_def (B : ℝ) : pulseTwoMu B = pulseTwoD B * (1 - pulseTwoD B) := rfl

/-- Pulse Solution II $\phi(x) = D - \frac{A}{B + \cosh^2(\beta x)}$ from Eq. `(1.4)`. -/
@[expose] def pulseTwo (B x : ℝ) : ℝ :=
  pulseTwoD B - pulseTwoA B / (B + Real.cosh (pulseTwoBeta B * x) ^ 2)

theorem pulseTwo_def (B x : ℝ) :
    pulseTwo B x = pulseTwoD B - pulseTwoA B / (B + Real.cosh (pulseTwoBeta B * x) ^ 2) := rfl

/-- Quadratic equation Eq. `(1.9)`: $2y^2 - 3(2B + 1)y + 4B(B + 1) = 0$. -/
theorem pulseTwoY_quadratic (B : ℝ) :
    2 * pulseTwoY B ^ 2 - 3 * (2 * B + 1) * pulseTwoY B + 4 * B * (B + 1) = 0 := by
  have hsq : √((2 * B + 1) ^ 2 + 8) ^ 2 = (2 * B + 1) ^ 2 + 8 := Real.sq_sqrt (by positivity)
  rw [pulseTwoY_def]; linear_combination (1 / 8 : ℝ) * hsq

private theorem pulseTwo_sqrt_bounds {u : ℝ} (hu : 1 < u) :
    u < √(u ^ 2 + 8) ∧ √(u ^ 2 + 8) < 3 * u ∧ u - 2 < √(u ^ 2 + 8) := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ u)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  · conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * u)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  · rcases le_or_gt u 2 with hle | hgt
    · linarith [Real.sqrt_pos.mpr (by positivity : 0 < u ^ 2 + 8)]
    · conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ u - 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Positivity and upper bounds $0 < y(B) < B + 1$ and $3(2B + 1) - 4y(B) > 0$ for $B > 0$
(lines 480–488). -/
theorem pulseTwoY_bounds {B : ℝ} (hB : 0 < B) :
    0 < pulseTwoY B ∧ pulseTwoY B < B + 1 ∧ 0 < 3 * (2 * B + 1) - 4 * pulseTwoY B := by
  obtain ⟨h1, h2, h3⟩ := pulseTwo_sqrt_bounds (by linarith : 1 < 2 * B + 1)
  rw [pulseTwoY_def]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Corrected Eq. `(1.13)` (with prefactor $9$ instead of $2$):
$\frac{1}{\mu(B)} = \frac{9y[(2B + 1) - y]^2}{B(B + 1)[3(2B + 1) - 4y]}$. -/
theorem inv_pulseTwoMu_eq {B : ℝ} (hB : 0 < B) :
    1 / pulseTwoMu B = (9 * pulseTwoY B * ((2 * B + 1) - pulseTwoY B) ^ 2) /
      (B * (B + 1) * (3 * (2 * B + 1) - 4 * pulseTwoY B)) := by
  obtain ⟨hy0, _, hy_rem⟩ := pulseTwoY_bounds hB; have hquad := pulseTwoY_quadratic B
  have hden1 : (2 * B + 1) - pulseTwoY B ≠ 0 := by linarith
  rw [pulseTwoMu_def, pulseTwoD_def,
    show 1 - (3 * (2 * B + 1) - 2 * pulseTwoY B) / (6 * ((2 * B + 1) - pulseTwoY B)) =
      (3 * (2 * B + 1) - 4 * pulseTwoY B) / (6 * ((2 * B + 1) - pulseTwoY B)) by field_simp; ring,
    div_mul_div_comm, one_div_div,
    div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]
  linear_combination (9 * ((2 * B + 1) - pulseTwoY B) ^ 2 * (3 * (2 * B + 1) - 4 * pulseTwoY B)) *
    hquad

/-- Parameter range $2/9 < \mu(B) < 1/4$ for Pulse Solution II for all $B > 0$ (line 491). -/
theorem pulseTwoMu_bounds {B : ℝ} (hB : 0 < B) :
    2 / 9 < pulseTwoMu B ∧ pulseTwoMu B < 1 / 4 := by
  set u := 2 * B + 1; have hu : 1 < u := by dsimp only [u]; linarith
  obtain ⟨hs_gt_u, hs_lt_3u, _⟩ := pulseTwo_sqrt_bounds hu
  set s := √(u ^ 2 + 8); have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = u ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hnum_id : (3 * u - s) * (u + s) ^ 2 = 4 * (u * (u ^ 2 + 2) + (u ^ 2 - 2) * s) := by
    have hs3 : s ^ 3 = (u ^ 2 + 8) * s := by linear_combination s * hs_sq
    ring_nf; rw [hs_sq, hs3]; ring
  have hu2_sub1 : 0 < u ^ 2 - 1 := by nlinarith
  have hden_pos : 0 < 4 * (u ^ 2 - 1) * s := by positivity
  have hinv_simp : 1 / pulseTwoMu B = (9 * (u * (u ^ 2 + 2) + (u ^ 2 - 2) * s)) /
      (4 * (u ^ 2 - 1) * s) := by
    rw [inv_pulseTwoMu_eq hB, pulseTwoY_def]
    change (9 * ((3 * u - s) / 4) * (u - (3 * u - s) / 4) ^ 2) /
      (B * (B + 1) * (3 * u - 4 * ((3 * u - s) / 4))) = _
    rw [show B * (B + 1) = (u ^ 2 - 1) / 4 by dsimp only [u]; ring,
      show 3 * u - 4 * ((3 * u - s) / 4) = s by ring,
      show (9 * ((3 * u - s) / 4) * (u - (3 * u - s) / 4) ^ 2) / ((u ^ 2 - 1) / 4 * s) =
        (9 * ((3 * u - s) * (u + s) ^ 2)) / (16 * (u ^ 2 - 1) * s) by field_simp; ring, hnum_id]
    have : (16 : ℝ) * (u ^ 2 - 1) * s ≠ 0 := by positivity
    field_simp; ring
  have hμ_pos : 0 < pulseTwoMu B := one_div_pos.mp <| by
    rw [hinv_simp]; have : 0 < (3 * u - s) * (u + s) ^ 2 := by positivity
    have : 0 < u * (u ^ 2 + 2) + (u ^ 2 - 2) * s := by linarith [hnum_id]
    positivity
  have hinv_lt : 1 / pulseTwoMu B < 9 / 2 := by
    rw [hinv_simp, div_lt_div_iff₀ hden_pos (by norm_num)]
    have hlin := lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [show (u ^ 2 * s) ^ 2 = u ^ 4 * s ^ 2 by ring, hs_sq]
          nlinarith : (u * (u ^ 2 + 2)) ^ 2 < (u ^ 2 * s) ^ 2)
    linarith
  have hinv_gt : 4 < 1 / pulseTwoMu B := by
    rw [hinv_simp, lt_div_iff₀ hden_pos]
    have hsq : ((7 * u ^ 2 + 2) * s) ^ 2 < (9 * u * (u ^ 2 + 2)) ^ 2 := by
      rw [show ((7 * u ^ 2 + 2) * s) ^ 2 = (7 * u ^ 2 + 2) ^ 2 * s ^ 2 by ring, hs_sq]
      linarith [show (9 * u * (u ^ 2 + 2)) ^ 2 - (7 * u ^ 2 + 2) ^ 2 * (u ^ 2 + 8) =
          32 * (u ^ 2 - 1) ^ 3 by ring, show 0 < 32 * (u ^ 2 - 1) ^ 3 by positivity]
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq]
  exact ⟨by have := mul_lt_mul_of_pos_right hinv_lt hμ_pos
            rw [one_div_mul_cancel (ne_of_gt hμ_pos)] at this; linarith,
         by have := mul_lt_mul_of_pos_right hinv_gt hμ_pos
            rw [one_div_mul_cancel (ne_of_gt hμ_pos)] at this; linarith⟩

/-- **Concrete counterexample at $B = 1/2$ refuting the prefactor $2$ in Eq. `(1.13)`**:
the printed formula $2y[(2B + 1) - y]^2 / (B(B + 1)[3(2B + 1) - 4y])$ evaluates to
$1/\sqrt{3} + 1/3 < 1$ (so $\mu > 1 > 1/4$), whereas the true $1/\mu(1/2)$ lies in $(4, 9/2)$. -/
theorem pulseTwo_eq1_13_counterexample :
    let B : ℝ := 1 / 2; let y : ℝ := pulseTwoY B
    (2 * y * ((2 * B + 1) - y) ^ 2) / (B * (B + 1) * (3 * (2 * B + 1) - 4 * y)) < 1 ∧
      (2 * y * ((2 * B + 1) - y) ^ 2) / (B * (B + 1) * (3 * (2 * B + 1) - 4 * y)) ≠
        1 / pulseTwoMu B := by
  intro B y; have hB : 0 < B := by norm_num [B]
  have hy : y = (6 - 2 * √3) / 4 := by
    dsimp only [y]; rw [pulseTwoY_def, show (2 * B + 1) ^ 2 + 8 = 2 ^ 2 * 3 by norm_num [B],
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num [B]
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hval : (2 * y * ((2 * B + 1) - y) ^ 2) / (B * (B + 1) * (3 * (2 * B + 1) - 4 * y)) =
      (3 + √3) / (3 * √3) := by
    rw [hy, show 2 * B + 1 = 2 by norm_num [B], show B * (B + 1) = 3 / 4 by norm_num [B],
      show 3 * 2 - 4 * ((6 - 2 * √3) / 4) = 2 * √3 by ring]
    have hs0 : √3 ≠ 0 := ne_of_gt hs3_pos
    field_simp; ring_nf; rw [hsq3, show √3 ^ 3 = 3 * √3 by linear_combination √3 * hsq3]; ring
  have hlt1 : (3 + √3) / (3 * √3) < 1 := by
    rw [div_lt_one (by positivity)]
    have hsq32 : √((3 / 2 : ℝ) ^ 2) < √3 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    rw [Real.sqrt_sq (by norm_num)] at hsq32; linarith
  have hinv_gt4 : 4 < 1 / pulseTwoMu B := by
    have := (pulseTwoMu_bounds hB).2
    rw [lt_div_iff₀ (lt_trans (by norm_num) (pulseTwoMu_bounds hB).1)]; linarith
  exact ⟨by rw [hval]; exact hlt1, by rw [hval]; linarith⟩

/-- Parameter identities Eqs. `(1.5)`–`(1.8a)` for Pulse Solution II for all $B > 0$. -/
theorem pulseTwo_param_identities {B : ℝ} (hB : 0 < B) :
    let D := pulseTwoD B; let A := pulseTwoA B; let β := pulseTwoBeta B; let μ := pulseTwoMu B
    D = μ + D ^ 2 ∧ A ^ 2 = 8 * B * (B + 1) * β ^ 2 ∧ 4 * β ^ 2 = D ^ 2 - μ ∧
      (3 * D - 1) * A = 6 * (2 * B + 1) * β ^ 2 ∧ D = (1 + √(1 - 4 * μ)) / 2 ∧
      β ^ 2 = (√(1 - 4 * μ) * (1 + √(1 - 4 * μ))) / 8 := by
  obtain ⟨hy0, _, hy_rem⟩ := pulseTwoY_bounds hB; have hquad := pulseTwoY_quadratic B
  have hden_ne : (2 * B + 1) - pulseTwoY B ≠ 0 := by linarith
  have hD_gt_half : 1 / 2 < pulseTwoD B := by
    rw [pulseTwoD_def, lt_div_iff₀ (mul_pos (by norm_num) (by linarith))]; linarith
  have h2D_sub1 : 2 * pulseTwoD B - 1 = pulseTwoY B / (3 * ((2 * B + 1) - pulseTwoY B)) := by
    rw [pulseTwoD_def]; field_simp; ring
  have h4β2 : 4 * pulseTwoBeta B ^ 2 = pulseTwoD B * (2 * pulseTwoD B - 1) := by
    rw [pulseTwoBeta_def, div_pow, Real.sq_sqrt (by nlinarith)]; ring
  have h16 : pulseTwoA B ^ 2 = 8 * B * (B + 1) * pulseTwoBeta B ^ 2 := by
    have h4B : 4 * B * (B + 1) = pulseTwoY B * (3 * (2 * B + 1) - 2 * pulseTwoY B) := by linarith
    rw [pulseTwoA_def, show 8 * B * (B + 1) * pulseTwoBeta B ^ 2 =
        (1 / 2) * (4 * B * (B + 1)) * (4 * pulseTwoBeta B ^ 2) by ring,
      h4B, h4β2, h2D_sub1, pulseTwoD_def]; field_simp; ring
  have h18 : (3 * pulseTwoD B - 1) * pulseTwoA B = 6 * (2 * B + 1) * pulseTwoBeta B ^ 2 := by
    have h3D1 : 3 * pulseTwoD B - 1 = (2 * B + 1) / (2 * ((2 * B + 1) - pulseTwoY B)) := by
      rw [pulseTwoD_def]; field_simp; ring
    rw [pulseTwoA_def, h3D1, show 6 * (2 * B + 1) * pulseTwoBeta B ^ 2 =
        (3 / 2) * (2 * B + 1) * (4 * pulseTwoBeta B ^ 2) by ring, h4β2, h2D_sub1]; field_simp
  have hsqrt_disc : √(1 - 4 * pulseTwoMu B) = 2 * pulseTwoD B - 1 := by
    rw [show 1 - 4 * pulseTwoMu B = (2 * pulseTwoD B - 1) ^ 2 by rw [pulseTwoMu_def]; ring,
      Real.sqrt_sq (by linarith)]
  exact ⟨by rw [pulseTwoMu_def]; ring, h16, by rw [h4β2, pulseTwoMu_def]; ring, h18,
    by rw [hsqrt_disc]; ring, by rw [hsqrt_disc]; linarith⟩

/-- Rational form Eq. `(1.11)`:
$\phi(x) = \frac{D[(B - y) + \cosh^2(\beta x)]}{B + \cosh^2(\beta x)}$. -/
theorem pulseTwo_eq_rational {B : ℝ} (hB : 0 < B) (x : ℝ) :
    pulseTwo B x = (pulseTwoD B * ((B - pulseTwoY B) + Real.cosh (pulseTwoBeta B * x) ^ 2)) /
      (B + Real.cosh (pulseTwoBeta B * x) ^ 2) := by
  have hden : B + Real.cosh (pulseTwoBeta B * x) ^ 2 ≠ 0 := by
    linarith [sq_nonneg (Real.cosh (pulseTwoBeta B * x))]
  rw [pulseTwo_def, pulseTwoA_def]; field_simp; ring

/-- Strict positivity $\phi(x) > 0$ of Pulse Solution II for all $B > 0$ and $x \in \mathbb{R}$
(line 480). -/
theorem pulseTwo_pos {B : ℝ} (hB : 0 < B) (x : ℝ) : 0 < pulseTwo B x := by
  obtain ⟨_, hy_lt, _⟩ := pulseTwoY_bounds hB
  obtain ⟨_, _, _, _, hD_eq, _⟩ := pulseTwo_param_identities hB
  have hD_pos : 0 < pulseTwoD B := by rw [hD_eq]; linarith [Real.sqrt_nonneg (1 - 4 * pulseTwoMu B)]
  have hch : 1 ≤ Real.cosh (pulseTwoBeta B * x) ^ 2 := by
    have := Real.one_le_cosh (pulseTwoBeta B * x); nlinarith
  rw [pulseTwo_eq_rational hB]; exact div_pos (mul_pos hD_pos (by linarith)) (by linarith)

/-- Pulse Solution II solves Eq. `(8)` and Eq. `(7)` for all $B > 0$. -/
theorem pulseTwo_isSmoothSolution {B : ℝ} (hB : 0 < B) :
    IsHyperbolicSmoothFieldEqSolution (pulseTwoMu B) (pulseTwo B) := by
  obtain ⟨h15, h16, h17, h18, _, _⟩ := pulseTwo_param_identities hB
  set D0 := pulseTwoD B; set A := pulseTwoA B; set β := pulseTwoBeta B; set μ := pulseTwoMu B
  let d1 : ℝ → ℝ := fun x ↦ -(A * (-(2 * β * Real.sinh (β * x) * Real.cosh (β * x)) /
    (B + Real.cosh (β * x) ^ 2) ^ 2))
  let d2 : ℝ → ℝ := fun x ↦ -(A * ((β ^ 2 * (4 * (B + Real.cosh (β * x) ^ 2) ^ 2 -
    6 * (2 * B + 1) * (B + Real.cosh (β * x) ^ 2) + 8 * B * (B + 1))) /
    (B + Real.cosh (β * x) ^ 2) ^ 3))
  refine isHyperbolicSmoothFieldEqSolutionOn_of_hasDerivAt isOpen_univ (ϕ' := d1) (ϕ'' := d2)
    (fun x _ ↦ by
      rw [show pulseTwo B = fun t ↦ D0 - A * (1 / (B + Real.cosh (β * t) ^ 2)) from
        funext fun t ↦ by rw [pulseTwo_def]; ring]
      exact ((hasDerivAt_inv_add_cosh_sq B β x
        (by linarith [sq_nonneg (Real.cosh (β * x))])).const_mul A).const_sub D0)
    (fun x _ ↦ ((hasDerivAt_second_inv_add_cosh_sq B β x
      (by linarith [sq_nonneg (Real.cosh (β * x))])).const_mul A).neg)
    (fun x _ ↦ ?_)
  dsimp only [d2]; rw [hyperbolicSmoothFieldEqRHS_def, pulseTwo_def]
  set Den := B + Real.cosh (β * x) ^ 2
  have hDen0 : Den ≠ 0 := by dsimp only [Den]; linarith [sq_nonneg (Real.cosh (β * x))]
  change -(A * ((β ^ 2 * (4 * Den ^ 2 - 6 * (2 * B + 1) * Den + 8 * B * (B + 1))) / Den ^ 3)) =
    (D0 - A / Den) ^ 3 - (D0 - A / Den) ^ 2 + μ * (D0 - A / Den)
  field_simp
  have hD_cub : D0 ^ 3 - D0 ^ 2 + μ * D0 = 0 := by linear_combination (-D0) * h15
  have hD_lin : 3 * D0 ^ 2 - 2 * D0 + μ = 4 * β ^ 2 := by linear_combination (-2) * h15 - h17
  linear_combination -(Den ^ 3) * hD_cub + (A * Den ^ 2) * hD_lin - (A * Den) * h18 + A * h16

theorem pulseTwo_isSolution {B : ℝ} (hB : 0 < B) :
    IsHyperbolicFieldEqSolution (pulseTwoMu B) (pulseTwo B) :=
  (pulseTwo_isSmoothSolution hB).toFieldEq_of_nonneg (fun x ↦ le_of_lt (pulseTwo_pos hB x))

/-- **Kink–antikink superposition over background Eq. `(1.14)` (line 500)**: for
$B = \sinh^2(\Delta)$ ($\Delta > 0$),
$\mathrm{pulseTwo}(\sinh^2\Delta, x) = D - \sqrt{2}\beta[\tanh(\beta x + \Delta) -
\tanh(\beta x - \Delta)]$. -/
theorem pulseTwo_eq_sub_tanh {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    pulseTwo (Real.sinh Δ ^ 2) x = pulseTwoD (Real.sinh Δ ^ 2) -
      √2 * pulseTwoBeta (Real.sinh Δ ^ 2) * (Real.tanh (pulseTwoBeta (Real.sinh Δ ^ 2) * x + Δ) -
        Real.tanh (pulseTwoBeta (Real.sinh Δ ^ 2) * x - Δ)) := by
  set B := Real.sinh Δ ^ 2
  have h2Δ : 0 < Real.sinh (2 * Δ) := Real.sinh_pos_iff.mpr (by linarith)
  have hB : 0 < B := sq_pos_of_pos (Real.sinh_pos_iff.mpr hΔ)
  obtain ⟨_, h16, _, _, hD_eq, _⟩ := pulseTwo_param_identities hB
  have hD_pos : 0 < pulseTwoD B := by
    rw [hD_eq]; linarith [Real.sqrt_nonneg (1 - 4 * pulseTwoMu B)]
  have hA_pos : 0 < pulseTwoA B := by
    rw [pulseTwoA_def]; exact mul_pos (pulseTwoY_bounds hB).1 hD_pos
  have hβ_nonneg : 0 ≤ pulseTwoBeta B := by rw [pulseTwoBeta_def]; positivity
  have hA_eq : pulseTwoA B = √2 * pulseTwoBeta B * Real.sinh (2 * Δ) := by
    have hsq := congrArg Real.sqrt
      (show pulseTwoA B ^ 2 = (√2 * pulseTwoBeta B * Real.sinh (2 * Δ)) ^ 2 by
        rw [show pulseTwoA B ^ 2 = 8 * (B * (B + 1)) * pulseTwoBeta B ^ 2 by rw [h16]; ring]
        dsimp only [B]; rw [sinh_sq_mul_add_one, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        ring)
    rwa [Real.sqrt_sq (le_of_lt hA_pos), Real.sqrt_sq (by positivity)] at hsq
  rw [pulseTwo_def, ← mul_one_div, inv_sinh_sq_add_cosh_sq (ne_of_gt hΔ), hA_eq]
  have h2Δ_ne : Real.sinh (2 * Δ) ≠ 0 := ne_of_gt h2Δ; field_simp

end Papers.arxiv_2507_19769
