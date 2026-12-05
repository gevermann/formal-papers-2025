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
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Kink and Antikink Solutions for $a, b > 0$

Formalizes Sections 3.1–3.2 of Khare and Saxena (`arXiv:2507.19769v1`), covering the rescaled
field equations Eqs. `(7)` and `(7a)`/`(8)`, the comparison with the asymmetric $\phi^4$
potential across $\mu < 2/9$, $\mu = 2/9$, and $2/9 < \mu < 1/4$, the critical kink and antikink
solutions at $\mu = 2/9$, and the subcritical two-branch kink and antikink solutions via the
Bogomolny self-dual relation for $0 < \mu < 2/9$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_19769.hyperbolicFieldEqRHS`,
  `Papers.arxiv_2507_19769.hyperbolicSmoothFieldEqRHS`,
  `Papers.arxiv_2507_19769.IsHyperbolicFieldEqSolutionOn`,
  `Papers.arxiv_2507_19769.IsHyperbolicFieldEqSolution`,
  `Papers.arxiv_2507_19769.IsHyperbolicSmoothFieldEqSolutionOn`,
  `Papers.arxiv_2507_19769.IsHyperbolicSmoothFieldEqSolution`: rescaled field equations
  Eqs. `(7)` and `(7a)`/`(8)`, nonnegativity equivalence, and $\phi \mapsto -\phi$ reflection.
* `Papers.arxiv_2507_19769.asymPhi4Potential`,
  `Papers.arxiv_2507_19769.asymPhi4Potential_subcritical`,
  `Papers.arxiv_2507_19769.asymPhi4Potential_degenerate`,
  `Papers.arxiv_2507_19769.asymPhi4Potential_metastable`: asymmetric $\phi^4$ potential
  extrema and global vs. local minimum classification (lines 217–224).
* `Papers.arxiv_2507_19769.critKinkPos`, `Papers.arxiv_2507_19769.critKinkNeg`: critical
  kink and antikink solutions at $\mu = 2/9$ (Eqs. `(9)`–`(12)`).
* `Papers.arxiv_2507_19769.subcritShiftedPotential_eq_factor`,
  `Papers.arxiv_2507_19769.bogomolny_selfDual_imp_fieldEq`,
  `Papers.arxiv_2507_19769.hasDerivAt_artanh_inv_x_sqrt_quadratic`,
  `Papers.arxiv_2507_19769.subcritKinkPos`, `Papers.arxiv_2507_19769.subcritKinkNeg`,
  `Papers.arxiv_2507_19769.subcritX0_eq23_counterexample`,
  `Papers.arxiv_2507_19769.subcritX0_lt_five_fourths`: subcritical kink/antikink branches
  for $0 < \mu < 2/9$ (Eqs. `(13)`–`(23a)`).

## Source correspondence

* `asphi8.tex`: Section 3 (lines 175–401), Eqs. `(7)`–`(23a)`.

## Source notes

* In Eqs. `(23)` and `(23a)` (lines 352–355 and 371–374), the denominator of the boundary condition
  for $\tanh[\sqrt{\delta(2\delta - 1)}\,x_0]$ is printed as $\sqrt{1 - 4\mu}$; evaluating
  Eq. `(21)` at $\phi = 0$ ($u = \delta$) gives denominator
  $(1 - 4\mu)^{1/4} = \sqrt{\sqrt{1 - 4\mu}}$ (`tanh_subcritX0`, `subcritX0_eq23_counterexample`,
  and `subcritX0_lt_five_fourths` at $\mu = 979/10000$, whereas Figure 3 `kink2.pdf`, lines
  392–399 plots the Eq. `(23)` cutoff $x_0 \approx 1.54$–$1.55$).
* On line 276, the prose prints $\beta = \sqrt{{1}/3\sqrt{2}}$ as a typographical misprint for
  $\beta = 1/(3\sqrt{2})$ ($\beta^2 = 1/18$ in Eq. `(10)`, line 263).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19769

/-! ### 1. Rescaled Field Equations Eqs. `(7)` and `(7a)`/`(8)` -/

/-- Right-hand side $\phi^3 - \phi|\phi| + \mu\phi$ of the rescaled field Eq. `(7)`. -/
@[expose] def hyperbolicFieldEqRHS (μ ϕ : ℝ) : ℝ := ϕ ^ 3 - ϕ * |ϕ| + μ * ϕ

theorem hyperbolicFieldEqRHS_def (μ ϕ : ℝ) :
    hyperbolicFieldEqRHS μ ϕ = ϕ ^ 3 - ϕ * |ϕ| + μ * ϕ := rfl

/-- Odd reflection symmetry of Eq. `(7)` under $\phi \mapsto -\phi$. -/
theorem hyperbolicFieldEqRHS_neg (μ ϕ : ℝ) :
    hyperbolicFieldEqRHS μ (-ϕ) = -hyperbolicFieldEqRHS μ ϕ := by
  rw [hyperbolicFieldEqRHS_def, hyperbolicFieldEqRHS_def, abs_neg]; ring

/-- Right-hand side $\phi^3 - \phi^2 + \mu\phi$ of the smooth/asymmetric field Eq. `(7a)`/`(8)`. -/
@[expose] def hyperbolicSmoothFieldEqRHS (μ ϕ : ℝ) : ℝ := ϕ ^ 3 - ϕ ^ 2 + μ * ϕ

theorem hyperbolicSmoothFieldEqRHS_def (μ ϕ : ℝ) :
    hyperbolicSmoothFieldEqRHS μ ϕ = ϕ ^ 3 - ϕ ^ 2 + μ * ϕ := rfl

/-- For $\phi \ge 0$, Eq. `(7a)`/`(8)` coincides with Eq. `(7)` (line 252). -/
theorem hyperbolicSmoothFieldEqRHS_eq_of_nonneg (μ : ℝ) {ϕ : ℝ} (hϕ : 0 ≤ ϕ) :
    hyperbolicSmoothFieldEqRHS μ ϕ = hyperbolicFieldEqRHS μ ϕ := by
  rw [hyperbolicSmoothFieldEqRHS_def, hyperbolicFieldEqRHS_def, abs_of_nonneg hϕ]; ring

/-- Twice-differentiable solution of Eq. `(7)` on a subset $s \subseteq \mathbb{R}$. -/
@[expose] def IsHyperbolicFieldEqSolutionOn (μ : ℝ) (ϕ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, HasDerivAt ϕ (deriv ϕ x) x ∧ HasDerivAt (deriv ϕ) (hyperbolicFieldEqRHS μ (ϕ x)) x

/-- Twice-differentiable solution of Eq. `(7)` on all of $\mathbb{R}$. -/
@[expose] def IsHyperbolicFieldEqSolution (μ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  IsHyperbolicFieldEqSolutionOn μ ϕ Set.univ

/-- Twice-differentiable solution of Eq. `(7a)`/`(8)` on a subset $s \subseteq \mathbb{R}$. -/
@[expose] def IsHyperbolicSmoothFieldEqSolutionOn (μ : ℝ) (ϕ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, HasDerivAt ϕ (deriv ϕ x) x ∧
    HasDerivAt (deriv ϕ) (hyperbolicSmoothFieldEqRHS μ (ϕ x)) x

/-- Twice-differentiable solution of Eq. `(7a)`/`(8)` on all of $\mathbb{R}$. -/
@[expose] def IsHyperbolicSmoothFieldEqSolution (μ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  IsHyperbolicSmoothFieldEqSolutionOn μ ϕ Set.univ

/-- Any nonnegative solution of Eq. `(8)` on $s$ solves Eq. `(7)` on $s$. -/
theorem IsHyperbolicSmoothFieldEqSolutionOn.toFieldEq_of_nonneg {μ : ℝ} {ϕ : ℝ → ℝ} {s : Set ℝ}
    (hsol : IsHyperbolicSmoothFieldEqSolutionOn μ ϕ s) (hnonneg : ∀ x ∈ s, 0 ≤ ϕ x) :
    IsHyperbolicFieldEqSolutionOn μ ϕ s := fun x hx ↦
  ⟨(hsol x hx).1,
    by rw [← hyperbolicSmoothFieldEqRHS_eq_of_nonneg μ (hnonneg x hx)]; exact (hsol x hx).2⟩

/-- Any globally nonnegative solution of Eq. `(8)` solves Eq. `(7)` on $\mathbb{R}$. -/
theorem IsHyperbolicSmoothFieldEqSolution.toFieldEq_of_nonneg {μ : ℝ} {ϕ : ℝ → ℝ}
    (hsol : IsHyperbolicSmoothFieldEqSolution μ ϕ) (hnonneg : ∀ x, 0 ≤ ϕ x) :
    IsHyperbolicFieldEqSolution μ ϕ :=
  IsHyperbolicSmoothFieldEqSolutionOn.toFieldEq_of_nonneg hsol (fun x _ ↦ hnonneg x)

/-- Odd reflection $\phi \mapsto -\phi$ maps solutions of Eq. `(7)` on an open set $s$ to
solutions of Eq. `(7)` on $s$. -/
theorem IsHyperbolicFieldEqSolutionOn.neg {μ : ℝ} {ϕ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hsol : IsHyperbolicFieldEqSolutionOn μ ϕ s) :
    IsHyperbolicFieldEqSolutionOn μ (fun x ↦ -ϕ x) s := by
  intro x hx; have h1 : HasDerivAt (fun t ↦ -ϕ t) (-deriv ϕ x) x := (hsol x hx).1.neg
  have heq : deriv (fun t ↦ -ϕ t) =ᶠ[nhds x] fun t ↦ -deriv ϕ t := by
    filter_upwards [hs.mem_nhds hx] with t ht; exact (hsol t ht).1.neg.deriv
  exact ⟨by rwa [h1.deriv],
    by rw [hyperbolicFieldEqRHS_neg]; exact (hsol x hx).2.neg.congr_of_eventuallyEq heq⟩

/-- Odd reflection $\phi \mapsto -\phi$ maps global solutions of Eq. `(7)` to global solutions. -/
theorem IsHyperbolicFieldEqSolution.neg {μ : ℝ} {ϕ : ℝ → ℝ}
    (hsol : IsHyperbolicFieldEqSolution μ ϕ) : IsHyperbolicFieldEqSolution μ (fun x ↦ -ϕ x) :=
  IsHyperbolicFieldEqSolutionOn.neg isOpen_univ hsol

/-- Helper constructing `IsHyperbolicSmoothFieldEqSolutionOn` from explicit first and second
derivatives on an open set. -/
theorem isHyperbolicSmoothFieldEqSolutionOn_of_hasDerivAt {μ : ℝ}
    {ϕ ϕ' ϕ'' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h1 : ∀ x ∈ s, HasDerivAt ϕ (ϕ' x) x) (h2 : ∀ x ∈ s, HasDerivAt ϕ' (ϕ'' x) x)
    (hrhs : ∀ x ∈ s, ϕ'' x = hyperbolicSmoothFieldEqRHS μ (ϕ x)) :
    IsHyperbolicSmoothFieldEqSolutionOn μ ϕ s := fun x hx ↦
  ⟨by rw [(h1 x hx).deriv]; exact h1 x hx, by
    rw [← hrhs x hx]
    exact (h2 x hx).congr_of_eventuallyEq
      (by filter_upwards [hs.mem_nhds hx] with t ht; exact (h1 t ht).deriv)⟩

/-! ### 2. Asymmetric $\phi^4$ Potential Classification (Lines 214–227) -/

/-- Asymmetric $\phi^4$ potential $V_{\mathrm{asym}}(\mu, \phi) = \frac{\mu}{2}\phi^2 -
\frac{1}{3}\phi^3 + \frac{1}{4}\phi^4$ corresponding to Eq. `(7a)` (lines 218–224). -/
@[expose] def asymPhi4Potential (μ ϕ : ℝ) : ℝ :=
  (μ / 2) * ϕ ^ 2 - (1 / 3) * ϕ ^ 3 + (1 / 4) * ϕ ^ 4

theorem asymPhi4Potential_def (μ ϕ : ℝ) :
    asymPhi4Potential μ ϕ = (μ / 2) * ϕ ^ 2 - (1 / 3) * ϕ ^ 3 + (1 / 4) * ϕ ^ 4 := rfl

@[simp] theorem asymPhi4Potential_zero (μ : ℝ) : asymPhi4Potential μ 0 = 0 := by
  simp [asymPhi4Potential_def]

/-- Derivative $\frac{d}{d\phi} V_{\mathrm{asym}}(\mu, \phi) = \phi^3 - \phi^2 + \mu\phi$. -/
@[expose] def asymPhi4PotentialDeriv (μ ϕ : ℝ) : ℝ := ϕ ^ 3 - ϕ ^ 2 + μ * ϕ

theorem asymPhi4PotentialDeriv_def (μ ϕ : ℝ) :
    asymPhi4PotentialDeriv μ ϕ = ϕ ^ 3 - ϕ ^ 2 + μ * ϕ := rfl

theorem hasDerivAt_asymPhi4Potential (μ ϕ : ℝ) :
    HasDerivAt (asymPhi4Potential μ) (asymPhi4PotentialDeriv μ ϕ) ϕ :=
  ((((hasDerivAt_pow 2 ϕ).const_mul (μ / 2)).sub ((hasDerivAt_pow 3 ϕ).const_mul (1 / 3))).add
    ((hasDerivAt_pow 4 ϕ).const_mul (1 / 4))).congr_deriv
      (by rw [asymPhi4PotentialDeriv_def]; simp; ring)

/-- Smaller nonzero critical point $\phi_- = \frac{1 - \sqrt{1 - 4\mu}}{2}$ of
$V_{\mathrm{asym}}(\mu, \cdot)$. -/
@[expose] def asymPhi4RootMinus (μ : ℝ) : ℝ := (1 - √(1 - 4 * μ)) / 2

theorem asymPhi4RootMinus_def (μ : ℝ) : asymPhi4RootMinus μ = (1 - √(1 - 4 * μ)) / 2 := rfl

/-- Larger nonzero critical point $\phi_+ = \frac{1 + \sqrt{1 - 4\mu}}{2}$ of
$V_{\mathrm{asym}}(\mu, \cdot)$ (line 221). -/
@[expose] def asymPhi4RootPlus (μ : ℝ) : ℝ := (1 + √(1 - 4 * μ)) / 2

theorem asymPhi4RootPlus_def (μ : ℝ) : asymPhi4RootPlus μ = (1 + √(1 - 4 * μ)) / 2 := rfl

private theorem sqrt_one_third_lt {μ : ℝ} (hμ : μ < 2 / 9) : 1 / 3 < √(1 - 4 * μ) := by
  rw [show (1 / 3 : ℝ) = √((1 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

private theorem asymPhi4PotentialDeriv_factor {μ ϕ : ℝ} (hμ : μ ≤ 1 / 4) :
    asymPhi4PotentialDeriv μ ϕ = ϕ * (ϕ - asymPhi4RootMinus μ) * (ϕ - asymPhi4RootPlus μ) := by
  have hsq : √(1 - 4 * μ) ^ 2 = 1 - 4 * μ := Real.sq_sqrt (by linarith)
  rw [asymPhi4PotentialDeriv_def, asymPhi4RootMinus_def, asymPhi4RootPlus_def]
  linear_combination (1 / 4 : ℝ) * ϕ * hsq

/-- Critical points of $V_{\mathrm{asym}}(\mu, \cdot)$ for $\mu < 1/4$ are $0$, $\phi_-$, and
$\phi_+$. -/
theorem asymPhi4PotentialDeriv_eq_zero_iff {μ : ℝ} (hμ : μ < 1 / 4) (ϕ : ℝ) :
    asymPhi4PotentialDeriv μ ϕ = 0 ↔
      ϕ = 0 ∨ ϕ = asymPhi4RootMinus μ ∨ ϕ = asymPhi4RootPlus μ := by
  rw [asymPhi4PotentialDeriv_factor (le_of_lt hμ)]; simp only [mul_eq_zero, sub_eq_zero]; tauto

/-- Closed-form value of $V_{\mathrm{asym}}(\mu, \phi_+)$ for $\mu \le 1/4$. -/
theorem asymPhi4Potential_at_rootPlus {μ : ℝ} (hμ : μ ≤ 1 / 4) :
    asymPhi4Potential μ (asymPhi4RootPlus μ) =
      (-(1 - 6 * μ + 6 * μ ^ 2) - (1 - 4 * μ) * √(1 - 4 * μ)) / 24 := by
  have hsq : √(1 - 4 * μ) ^ 2 = 1 - 4 * μ := Real.sq_sqrt (by linarith); set s := √(1 - 4 * μ)
  have hs3 : s ^ 3 = (1 - 4 * μ) * s := by linear_combination s * hsq
  have hs4 : s ^ 4 = (1 - 4 * μ) ^ 2 := by linear_combination (s ^ 2 + (1 - 4 * μ)) * hsq
  rw [asymPhi4Potential_def, asymPhi4RootPlus_def]
  change (μ / 2) * ((1 + s) / 2) ^ 2 - (1 / 3) * ((1 + s) / 2) ^ 3 +
    (1 / 4) * ((1 + s) / 2) ^ 4 = _
  ring_nf; rw [hsq, hs3, hs4]; ring

private theorem localMin_of_deriv_change {f f' : ℝ → ℝ} {l u x₀ : ℝ}
    (hl : l < x₀) (hu : x₀ < u) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hleft : ∀ x ∈ Set.Ioo l x₀, f' x ≤ 0) (hright : ∀ x ∈ Set.Ioo x₀ u, 0 ≤ f' x) :
    IsLocalMin f x₀ := by
  have hc : ∀ x, ContinuousWithinAt f (Set.Icc l x₀) x := fun x ↦
    (hd x).continuousAt.continuousWithinAt
  have hanti : AntitoneOn f (Set.Icc l x₀) := antitoneOn_of_deriv_nonpos (convex_Icc l x₀)
    (fun x _ ↦ hc x) (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x).deriv]; exact hleft x hx)
  have hmono : MonotoneOn f (Set.Icc x₀ u) := monotoneOn_of_deriv_nonneg (convex_Icc x₀ u)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x).deriv]; exact hright x hx)
  rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
  refine ⟨Set.Ioo l u, fun x hx ↦ ?_, isOpen_Ioo, ⟨hl, hu⟩⟩
  rcases le_or_gt x x₀ with hle | hgt
  · exact hanti ⟨le_of_lt hx.1, hle⟩ ⟨le_of_lt hl, le_rfl⟩ hle
  · exact hmono ⟨le_rfl, le_of_lt hu⟩ ⟨le_of_lt hgt, le_of_lt hx.2⟩ (le_of_lt hgt)

private theorem asymPhi4_local_mins_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) :
    IsLocalMin (asymPhi4Potential μ) 0 ∧
      IsLocalMin (asymPhi4Potential μ) (asymPhi4RootPlus μ) := by
  have hdisc : 0 < 1 - 4 * μ := by linarith
  have hs_pos : 0 < √(1 - 4 * μ) := Real.sqrt_pos.mpr hdisc
  have hs_lt : √(1 - 4 * μ) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (le_of_lt hdisc) (by linarith)
  have hrm_pos : 0 < asymPhi4RootMinus μ := by rw [asymPhi4RootMinus_def]; linarith
  have hrm_lt_rp : asymPhi4RootMinus μ < asymPhi4RootPlus μ := by
    rw [asymPhi4RootMinus_def, asymPhi4RootPlus_def]; linarith
  refine ⟨?_, ?_⟩
  · refine localMin_of_deriv_change neg_one_lt_zero hrm_pos (hasDerivAt_asymPhi4Potential μ) ?_ ?_
    · intro x hx; rw [asymPhi4PotentialDeriv_factor (le_of_lt hμ1)]
      exact le_of_lt (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hx.2 (by linarith [hx.2]))
        (by linarith [hx.2]))
    · intro x hx; rw [asymPhi4PotentialDeriv_factor (le_of_lt hμ1)]
      exact le_of_lt (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx.1 (by linarith [hx.2]))
        (by linarith [hx.2]))
  · refine localMin_of_deriv_change hrm_lt_rp (lt_add_one (asymPhi4RootPlus μ))
      (hasDerivAt_asymPhi4Potential μ) ?_ ?_
    · intro x hx; rw [asymPhi4PotentialDeriv_factor (le_of_lt hμ1)]
      exact le_of_lt (mul_neg_of_pos_of_neg (mul_pos (lt_trans hrm_pos hx.1) (by linarith [hx.1]))
        (by linarith [hx.2]))
    · intro x hx; rw [asymPhi4PotentialDeriv_factor (le_of_lt hμ1)]
      exact le_of_lt (mul_pos (mul_pos (lt_trans hrm_pos (lt_trans hrm_lt_rp hx.1))
        (by linarith [hx.1])) (by linarith [hx.1]))

private theorem asymPhi4Potential_at_rootPlus_pos {μ : ℝ} (hμ0 : 2 / 9 < μ) (hμ1 : μ < 1 / 4) :
    0 < asymPhi4Potential μ (asymPhi4RootPlus μ) := by
  have hsq : √(1 - 4 * μ) ^ 2 = 1 - 4 * μ := Real.sq_sqrt (by linarith)
  have hid : ((1 - 4 * μ) * √(1 - 4 * μ)) ^ 2 - (1 - 6 * μ + 6 * μ ^ 2) ^ 2 =
      4 * μ ^ 3 * (2 - 9 * μ) := by linear_combination (1 - 4 * μ) ^ 2 * hsq
  have h1 : 1 - 6 * μ + 6 * μ ^ 2 < 0 := by
    have : 1 - 6 * μ + 6 * μ ^ 2 = 6 * (μ - 1 / 2) ^ 2 - 1 / 2 := by ring
    nlinarith
  have hneg_cub : 4 * μ ^ 3 * (2 - 9 * μ) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hlin := lt_of_pow_lt_pow_left₀ 2 (by linarith)
    (by linarith : ((1 - 4 * μ) * √(1 - 4 * μ)) ^ 2 < (-(1 - 6 * μ + 6 * μ ^ 2)) ^ 2)
  rw [asymPhi4Potential_at_rootPlus (le_of_lt hμ1)]; linarith

/-- **Asymmetric $\phi^4$ subcritical regime ($\mu < 2/9$, lines 222–223)**: $\phi_+$ is the
unique global minimum strictly below $V_{\mathrm{asym}}(\mu, 0) = 0$; when $0 < \mu < 2/9$,
$\phi = 0$ is also a strict local minimum. -/
theorem asymPhi4Potential_subcritical {μ : ℝ} (hμ : μ < 2 / 9) :
    asymPhi4Potential μ (asymPhi4RootPlus μ) < 0 ∧
      (∀ ϕ : ℝ, ϕ ≠ asymPhi4RootPlus μ →
        asymPhi4Potential μ (asymPhi4RootPlus μ) < asymPhi4Potential μ ϕ) ∧
      (0 < μ → IsLocalMin (asymPhi4Potential μ) 0) := by
  have hμ1 : μ < 1 / 4 := by linarith
  have hdisc : 0 < 1 - 4 * μ := by linarith
  have hs_pos : 0 < √(1 - 4 * μ) := Real.sqrt_pos.mpr hdisc
  have hsq : √(1 - 4 * μ) ^ 2 = 1 - 4 * μ := Real.sq_sqrt (le_of_lt hdisc)
  have hrp_gt : 2 / 3 < asymPhi4RootPlus μ := by
    have := sqrt_one_third_lt hμ; rw [asymPhi4RootPlus_def]; linarith
  have hroot : asymPhi4RootPlus μ ^ 2 - asymPhi4RootPlus μ + μ = 0 := by
    rw [asymPhi4RootPlus_def]; linear_combination (1 / 4 : ℝ) * hsq
  have hlt0 : asymPhi4Potential μ (asymPhi4RootPlus μ) < 0 := by
    rw [asymPhi4Potential_at_rootPlus (le_of_lt hμ1)]
    have hprod_pos : 0 < (1 - 4 * μ) * √(1 - 4 * μ) := mul_pos hdisc hs_pos
    rcases le_or_gt 0 (1 - 6 * μ + 6 * μ ^ 2) with hnonneg | hneg
    · linarith
    · have hmu_pos : 0 < μ := by by_contra hle; push Not at hle; nlinarith
      have hid : ((1 - 4 * μ) * √(1 - 4 * μ)) ^ 2 - (1 - 6 * μ + 6 * μ ^ 2) ^ 2 =
          4 * μ ^ 3 * (2 - 9 * μ) := by linear_combination (1 - 4 * μ) ^ 2 * hsq
      have hpos_cub : 0 < 4 * μ ^ 3 * (2 - 9 * μ) := mul_pos (by positivity) (by linarith)
      have hlin := lt_of_pow_lt_pow_left₀ 2 (le_of_lt hprod_pos)
        (by linarith : (-(1 - 6 * μ + 6 * μ ^ 2)) ^ 2 < ((1 - 4 * μ) * √(1 - 4 * μ)) ^ 2)
      linarith
  refine ⟨hlt0, fun ϕ hϕ ↦ ?_, fun hμ0 ↦ (asymPhi4_local_mins_pos hμ0 hμ1).1⟩
  have hsub : asymPhi4Potential μ ϕ - asymPhi4Potential μ (asymPhi4RootPlus μ) =
      ((ϕ - asymPhi4RootPlus μ) ^ 2 / 12) * (3 * ϕ ^ 2 + (6 * asymPhi4RootPlus μ - 4) * ϕ +
        (3 * asymPhi4RootPlus μ ^ 2 - 2 * asymPhi4RootPlus μ)) := by
    rw [asymPhi4Potential_def, asymPhi4Potential_def]
    linear_combination ((1 / 2 : ℝ) * (ϕ ^ 2 - asymPhi4RootPlus μ ^ 2)) * hroot
  rw [← sub_pos, hsub]; have hne : ϕ - asymPhi4RootPlus μ ≠ 0 := sub_ne_zero.mpr hϕ
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg (3 * ϕ + (3 * asymPhi4RootPlus μ - 2))])

/-- **Asymmetric $\phi^4$ degenerate regime ($\mu = 2/9$, lines 223–224)**: $\phi_+ = 2/3$ and
$\phi = 0$ are degenerate global minima with common potential value $0$. -/
theorem asymPhi4Potential_degenerate :
    asymPhi4RootPlus (2 / 9) = 2 / 3 ∧
      asymPhi4Potential (2 / 9) (asymPhi4RootPlus (2 / 9)) = 0 ∧
      (∀ ϕ : ℝ, 0 ≤ asymPhi4Potential (2 / 9) ϕ) ∧
      (∀ ϕ : ℝ, asymPhi4Potential (2 / 9) ϕ = 0 ↔ ϕ = 0 ∨ ϕ = 2 / 3) := by
  have hrp : asymPhi4RootPlus (2 / 9) = 2 / 3 := by
    rw [asymPhi4RootPlus_def, show (1 - 4 * (2 / 9 : ℝ)) = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hfact : ∀ ϕ : ℝ, asymPhi4Potential (2 / 9) ϕ = (1 / 4) * ϕ ^ 2 * (ϕ - 2 / 3) ^ 2 :=
    fun ϕ ↦ by rw [asymPhi4Potential_def]; ring
  refine ⟨hrp, by rw [hrp, hfact]; norm_num, fun ϕ ↦ by rw [hfact]; positivity, fun ϕ ↦ ?_⟩
  rw [hfact, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]; norm_num

/-- **Asymmetric $\phi^4$ metastable regime ($2/9 < \mu < 1/4$, lines 220–221)**: $\phi = 0$ is
the unique global minimum strictly below $V_{\mathrm{asym}}(\mu, \phi_+)$, while $\phi_+$ is a
strict local minimum. -/
theorem asymPhi4Potential_metastable {μ : ℝ} (hμ0 : 2 / 9 < μ) (hμ1 : μ < 1 / 4) :
    0 < asymPhi4Potential μ (asymPhi4RootPlus μ) ∧
      (∀ ϕ : ℝ, ϕ ≠ 0 → 0 < asymPhi4Potential μ ϕ) ∧
      IsLocalMin (asymPhi4Potential μ) (asymPhi4RootPlus μ) := by
  refine ⟨asymPhi4Potential_at_rootPlus_pos hμ0 hμ1, fun ϕ hϕ ↦ ?_,
    (asymPhi4_local_mins_pos (by linarith) hμ1).2⟩
  rw [asymPhi4Potential_def, show (μ / 2) * ϕ ^ 2 - (1 / 3) * ϕ ^ 3 + (1 / 4) * ϕ ^ 4 =
    (ϕ ^ 2 / 36) * ((3 * ϕ - 2) ^ 2 + 2 * (9 * μ - 2)) by ring]
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg (3 * ϕ - 2)])

/-! ### 3. Subsection 3.1: Kink and Antikink Solutions at $\mu = 2/9$ (Eqs. `(9)`–`(12)`) -/

/-- Inverse width parameter $\beta = \frac{1}{3\sqrt{2}}$ ($\beta^2 = 1/18$) of Eq. `(10)`. -/
@[expose] def critKinkBeta : ℝ := 1 / (3 * √2)

theorem critKinkBeta_def : critKinkBeta = 1 / (3 * √2) := rfl
theorem critKinkBeta_pos : 0 < critKinkBeta := by rw [critKinkBeta_def]; positivity
theorem critKinkBeta_sq : critKinkBeta ^ 2 = 1 / 18 := by
  rw [critKinkBeta_def, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Positive kink ($s = 1$) and antikink ($s = -1$) solutions at $\mu = 2/9$ from Eq. `(11)`:
$\phi(x) = \frac{1}{3}(1 + s\tanh(\beta x))$. -/
@[expose] def critKinkPos (s x : ℝ) : ℝ := (1 / 3) * (1 + s * Real.tanh (critKinkBeta * x))

theorem critKinkPos_def (s x : ℝ) :
    critKinkPos s x = (1 / 3) * (1 + s * Real.tanh (critKinkBeta * x)) := rfl

/-- Negative antikink ($s = 1$) and kink ($s = -1$) solutions at $\mu = 2/9$ from Eq. `(12)`:
$\phi(x) = -\frac{1}{3}(1 + s\tanh(\beta x))$. -/
@[expose] def critKinkNeg (s x : ℝ) : ℝ := -(1 / 3) * (1 + s * Real.tanh (critKinkBeta * x))

theorem critKinkNeg_def (s x : ℝ) :
    critKinkNeg s x = -(1 / 3) * (1 + s * Real.tanh (critKinkBeta * x)) := rfl

theorem critKinkNeg_eq_neg (s x : ℝ) : critKinkNeg s x = -critKinkPos s x := by
  rw [critKinkNeg_def, critKinkPos_def]; ring

private theorem abs_tanh_lt_one (y : ℝ) : |Real.tanh y| < 1 := by
  rw [abs_lt]; constructor <;>
    linarith [Real.one_add_tanh y, Real.one_sub_tanh y,
      div_pos (Real.exp_pos y) (Real.cosh_pos y), div_pos (Real.exp_pos (-y)) (Real.cosh_pos y)]

private theorem sign_cases {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) : s = 1 ∨ s = -1 := by
  rcases hs with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Set.mem_singleton_iff.mp h2)

/-- Strict range bounds $0 < \phi_+(s, x) < 2/3$ for $s \in \{1, -1\}$ (line 268). -/
theorem critKinkPos_pos {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) (x : ℝ) : 0 < critKinkPos s x := by
  have ht := abs_lt.mp (abs_tanh_lt_one (critKinkBeta * x))
  rw [critKinkPos_def]; rcases sign_cases hs with rfl | rfl <;> linarith

theorem critKinkPos_lt_two_thirds {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) (x : ℝ) :
    critKinkPos s x < 2 / 3 := by
  have ht := abs_lt.mp (abs_tanh_lt_one (critKinkBeta * x))
  rw [critKinkPos_def]; rcases sign_cases hs with rfl | rfl <;> linarith

/-- Strict negativity $\phi_-(s, x) < 0$ for $s \in \{1, -1\}$ (line 272). -/
theorem critKinkNeg_neg {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) (x : ℝ) : critKinkNeg s x < 0 := by
  rw [critKinkNeg_eq_neg]; linarith [critKinkPos_pos hs x]

/-- `critKinkPos s` solves Eq. `(8)` at $\mu = 2/9$ for $s \in \{1, -1\}$. -/
theorem critKinkPos_isSmoothSolution {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsHyperbolicSmoothFieldEqSolution (2 / 9) (critKinkPos s) := by
  have hs2 : s ^ 2 = 1 := by rcases sign_cases hs with rfl | rfl <;> norm_num
  have hb2 : critKinkBeta ^ 2 = 1 / 18 := critKinkBeta_sq
  let d1 : ℝ → ℝ := fun x ↦ (s * critKinkBeta / 3) * (1 - Real.tanh (critKinkBeta * x) ^ 2)
  let d2 : ℝ → ℝ := fun x ↦ -(2 * s * critKinkBeta ^ 2 / 3) * Real.tanh (critKinkBeta * x) *
    (1 - Real.tanh (critKinkBeta * x) ^ 2)
  have hth : ∀ x, HasDerivAt (fun t ↦ Real.tanh (critKinkBeta * t))
      (critKinkBeta * (1 - Real.tanh (critKinkBeta * x) ^ 2)) x := fun x ↦
    ((Real.hasDerivAt_tanh (critKinkBeta * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul critKinkBeta)).congr_deriv
        (by rw [← Real.one_sub_tanh_sq]; ring)
  refine isHyperbolicSmoothFieldEqSolutionOn_of_hasDerivAt isOpen_univ (ϕ' := d1) (ϕ'' := d2)
    (fun x _ ↦ (((hth x).const_mul s).const_add 1).const_mul (1 / 3) |>.congr_deriv
      (by dsimp only [d1]; ring))
    (fun x _ ↦ (((hth x).pow 2).const_sub 1).const_mul (s * critKinkBeta / 3) |>.congr_deriv
      (by dsimp only [d2]; ring))
    (fun x _ ↦ ?_)
  dsimp only [d2]; rw [hyperbolicSmoothFieldEqRHS_def, critKinkPos_def]
  set t := Real.tanh (critKinkBeta * x); have hs3 : s ^ 3 = s := by linear_combination s * hs2
  calc -(2 * s * critKinkBeta ^ 2 / 3) * t * (1 - t ^ 2)
      = -(2 * s * (1 / 18) / 3) * t * (1 - t ^ 2) := by rw [hb2]
    _ = (1 / 27) * (s ^ 3 * t ^ 3 - s * t) := by rw [hs3]; ring
    _ = ((1 / 3) * (1 + s * t)) ^ 3 - ((1 / 3) * (1 + s * t)) ^ 2 +
          (2 / 9) * ((1 / 3) * (1 + s * t)) := by ring

/-- `critKinkPos s` and `critKinkNeg s` solve Eq. `(7)` at $\mu = 2/9$ for $s \in \{1, -1\}$. -/
theorem critKinkPos_isSolution {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsHyperbolicFieldEqSolution (2 / 9) (critKinkPos s) :=
  IsHyperbolicSmoothFieldEqSolutionOn.toFieldEq_of_nonneg (critKinkPos_isSmoothSolution hs)
    (fun x _ ↦ le_of_lt (critKinkPos_pos hs x))

theorem critKinkNeg_isSolution {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsHyperbolicFieldEqSolution (2 / 9) (critKinkNeg s) := by
  rw [show critKinkNeg s = fun x ↦ -critKinkPos s x from funext (critKinkNeg_eq_neg s)]
  exact (critKinkPos_isSolution hs).neg

/-- Asymptotic limits of the critical kink and antikink solutions as $x \to \pm\infty$. -/
theorem tendsto_critKinkPos_atTop (s : ℝ) :
    Filter.Tendsto (critKinkPos s) Filter.atTop (nhds ((1 / 3) * (1 + s))) := by
  have h := (((Real.tendsto_tanh_atTop.comp (Filter.Tendsto.const_mul_atTop critKinkBeta_pos
    Filter.tendsto_id)).const_mul s).const_add 1).const_mul (1 / 3 : ℝ)
  dsimp only [Function.comp_def, id_eq] at h
  rw [show critKinkPos s = fun x ↦ (1 / 3 : ℝ) * (1 + s * Real.tanh (critKinkBeta * x)) from
      funext (critKinkPos_def s), show (1 / 3 : ℝ) * (1 + s) = 1 / 3 * (1 + s * 1) by ring]
  exact h

theorem tendsto_critKinkPos_atBot (s : ℝ) :
    Filter.Tendsto (critKinkPos s) Filter.atBot (nhds ((1 / 3) * (1 - s))) := by
  have h := (((Real.tendsto_tanh_atBot.comp (Filter.Tendsto.const_mul_atBot critKinkBeta_pos
    Filter.tendsto_id)).const_mul s).const_add 1).const_mul (1 / 3 : ℝ)
  dsimp only [Function.comp_def, id_eq] at h
  rw [show critKinkPos s = fun x ↦ (1 / 3 : ℝ) * (1 + s * Real.tanh (critKinkBeta * x)) from
      funext (critKinkPos_def s), show (1 / 3 : ℝ) * (1 - s) = 1 / 3 * (1 + s * -1) by ring]
  exact h

theorem tendsto_critKinkNeg_atTop (s : ℝ) :
    Filter.Tendsto (critKinkNeg s) Filter.atTop (nhds (-(1 / 3) * (1 + s))) := by
  rw [show critKinkNeg s = fun x ↦ -critKinkPos s x from funext (critKinkNeg_eq_neg s)]
  convert (tendsto_critKinkPos_atTop s).neg using 2; ring

theorem tendsto_critKinkNeg_atBot (s : ℝ) :
    Filter.Tendsto (critKinkNeg s) Filter.atBot (nhds (-(1 / 3) * (1 - s))) := by
  rw [show critKinkNeg s = fun x ↦ -critKinkPos s x from funext (critKinkNeg_eq_neg s)]
  convert (tendsto_critKinkPos_atBot s).neg using 2; ring

/-! ### 4. Subsection 3.2: Subcritical Kink and Antikink Solutions for $0 < \mu < 2/9$
(Eqs. `(13)`–`(23a)`) -/

/-- Degenerate-minimum amplitude $\delta = \frac{1 + \sqrt{1 - 4\mu}}{2}$ from Eq. `(14)`. -/
@[expose] def subcritDelta (μ : ℝ) : ℝ := (1 + √(1 - 4 * μ)) / 2

theorem subcritDelta_def (μ : ℝ) : subcritDelta μ = (1 + √(1 - 4 * μ)) / 2 := rfl

theorem subcritDelta_bounds {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) :
    2 / 3 < subcritDelta μ ∧ subcritDelta μ < 1 ∧ subcritDelta μ ^ 2 - subcritDelta μ + μ = 0 := by
  have hs_gt := sqrt_one_third_lt hμ1
  have hs_lt : √(1 - 4 * μ) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hsq : √(1 - 4 * μ) ^ 2 = 1 - 4 * μ := Real.sq_sqrt (by linarith)
  rw [subcritDelta_def]
  exact ⟨by linarith, by linarith, by linear_combination (1 / 4 : ℝ) * hsq⟩

/-- Unshifted rescaled potential $V_0(\mu, \phi) = \frac{\mu}{2}\phi^2 - \frac{1}{3}\phi^2|\phi| +
\frac{1}{4}\phi^4$ of Eq. `(6f)` (with $d = 0$). -/
@[expose] def subcritRescaledPotential (μ ϕ : ℝ) : ℝ :=
  (μ / 2) * ϕ ^ 2 - (1 / 3) * ϕ ^ 2 * |ϕ| + (1 / 4) * ϕ ^ 4

theorem subcritRescaledPotential_def (μ ϕ : ℝ) :
    subcritRescaledPotential μ ϕ = (μ / 2) * ϕ ^ 2 - (1 / 3) * ϕ ^ 2 * |ϕ| + (1 / 4) * ϕ ^ 4 := rfl

/-- Zero-shifted rescaled potential $V(\mu, \phi) = V_0(\mu, \phi) - V_0(\mu, \delta)$ vanishing at
the degenerate global minima $\phi = \pm\delta$ (Eq. `(13)`). -/
@[expose] def subcritShiftedPotential (μ ϕ : ℝ) : ℝ :=
  subcritRescaledPotential μ ϕ - subcritRescaledPotential μ (subcritDelta μ)

theorem subcritShiftedPotential_def (μ ϕ : ℝ) :
    subcritShiftedPotential μ ϕ =
      subcritRescaledPotential μ ϕ - subcritRescaledPotential μ (subcritDelta μ) := rfl

/-- Potential factorization Eq. `(13)`:
$V(\phi) = \frac{1}{4}(\delta - |\phi|)^2\bigl[|\phi|^2 + 2(\delta - \frac{2}{3})|\phi| +
\delta(\delta - \frac{2}{3})\bigr]$. -/
theorem subcritShiftedPotential_eq_factor {μ : ℝ} (hμ : μ ≤ 1 / 4) (ϕ : ℝ) :
    subcritShiftedPotential μ ϕ = (1 / 4) * (subcritDelta μ - |ϕ|) ^ 2 *
      (|ϕ| ^ 2 + 2 * (subcritDelta μ - 2 / 3) * |ϕ| +
        subcritDelta μ * (subcritDelta μ - 2 / 3)) := by
  have hsq : √(1 - 4 * μ) ^ 2 = 1 - 4 * μ := Real.sq_sqrt (by linarith)
  have hroot : subcritDelta μ ^ 2 - subcritDelta μ + μ = 0 := by
    rw [subcritDelta_def]; linear_combination (1 / 4 : ℝ) * hsq
  have hdelta_pos : 0 ≤ subcritDelta μ := by
    rw [subcritDelta_def]; linarith [Real.sqrt_nonneg (1 - 4 * μ)]
  rw [subcritShiftedPotential_def, subcritRescaledPotential_def, subcritRescaledPotential_def,
    abs_of_nonneg hdelta_pos]
  have habs2 : |ϕ| ^ 2 = ϕ ^ 2 := sq_abs ϕ
  have habs3 : |ϕ| ^ 3 = ϕ ^ 2 * |ϕ| := by linear_combination |ϕ| * habs2
  have habs4 : |ϕ| ^ 4 = ϕ ^ 4 := by linear_combination (|ϕ| ^ 2 + ϕ ^ 2) * habs2
  linear_combination ((1 / 2 : ℝ) * (ϕ ^ 2 - subcritDelta μ ^ 2)) * hroot +
    ((1 / 2 : ℝ) * (subcritDelta μ ^ 2 - subcritDelta μ)) * habs2 +
    (1 / 3 : ℝ) * habs3 - (1 / 4 : ℝ) * habs4

/-- Nonnegativity $V(\mu, \phi) \ge 0$ for $0 < \mu < 2/9$. -/
theorem subcritShiftedPotential_nonneg {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) (ϕ : ℝ) :
    0 ≤ subcritShiftedPotential μ ϕ := by
  obtain ⟨hδ_gt, _, _⟩ := subcritDelta_bounds hμ0 hμ1
  rw [subcritShiftedPotential_eq_factor (by linarith)]
  exact mul_nonneg (by positivity) (by have := abs_nonneg ϕ; nlinarith)

private theorem hasDerivAt_subcritShiftedPotential (μ ϕ : ℝ) :
    HasDerivAt (subcritShiftedPotential μ) (hyperbolicFieldEqRHS μ ϕ) ϕ := by
  have hd_poly : ∀ s c : ℝ,
      HasDerivAt (fun t : ℝ ↦ (μ / 2) * t ^ 2 + s * t ^ 3 + (1 / 4) * t ^ 4 - c)
        (ϕ ^ 3 + 3 * s * ϕ ^ 2 + μ * ϕ) ϕ := fun s c ↦
    ((((hasDerivAt_pow 2 ϕ).const_mul (μ / 2)).add ((hasDerivAt_pow 3 ϕ).const_mul s)).add
      ((hasDerivAt_pow 4 ϕ).const_mul (1 / 4))).sub_const c |>.congr_deriv (by simp; ring)
  rcases lt_trichotomy ϕ 0 with hneg | rfl | hpos
  · have heq : subcritShiftedPotential μ =ᶠ[nhds ϕ]
        fun t ↦ (μ / 2) * t ^ 2 + (1 / 3) * t ^ 3 + (1 / 4) * t ^ 4 -
          subcritRescaledPotential μ (subcritDelta μ) := by
      filter_upwards [eventually_le_nhds hneg] with t ht
      rw [subcritShiftedPotential_def, subcritRescaledPotential_def, abs_of_nonpos ht]; ring
    exact ((hd_poly (1 / 3) _).congr_of_eventuallyEq heq).congr_deriv
      (by rw [hyperbolicFieldEqRHS_def, abs_of_neg hneg]; ring)
  · rw [hyperbolicFieldEqRHS_def, hasDerivAt_iff_tendsto_slope_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero, mul_zero,
      sub_self, add_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (subcritShiftedPotential μ (0 + t) -
        subcritShiftedPotential μ 0)) =
        fun t : ℝ ↦ (μ / 2) * t - (1 / 3) * t * |t| + (1 / 4) * t ^ 3 := by
      ext t; by_cases ht : t = 0
      · simp [ht]
      · simp only [zero_add, subcritShiftedPotential_def, subcritRescaledPotential_def,
          smul_eq_mul]; field_simp; ring
    rw [hslope]
    have hcont : Continuous (fun t : ℝ ↦ (μ / 2) * t - (1 / 3) * t * |t| + (1 / 4) * t ^ 3) := by
      fun_prop
    have ht0 := hcont.tendsto 0
    rw [show (μ / 2) * (0 : ℝ) - (1 / 3) * 0 * |0| + (1 / 4) * (0 : ℝ) ^ 3 = 0 by norm_num] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  · have heq : subcritShiftedPotential μ =ᶠ[nhds ϕ]
        fun t ↦ (μ / 2) * t ^ 2 + (-1 / 3) * t ^ 3 + (1 / 4) * t ^ 4 -
          subcritRescaledPotential μ (subcritDelta μ) := by
      filter_upwards [eventually_ge_nhds hpos] with t ht
      rw [subcritShiftedPotential_def, subcritRescaledPotential_def, abs_of_nonneg ht]; ring
    exact ((hd_poly (-1 / 3) _).congr_of_eventuallyEq heq).congr_deriv
      (by rw [hyperbolicFieldEqRHS_def, abs_of_pos hpos]; ring)

private theorem subcritShiftedPotential_isLocalMin_of_zero {μ u₀ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 2 / 9) (hV0 : subcritShiftedPotential μ u₀ = 0) :
    IsLocalMin (subcritShiftedPotential μ) u₀ := by
  rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
  exact ⟨Set.univ, fun v _ ↦ by rw [hV0]; exact subcritShiftedPotential_nonneg hμ0 hμ1 v,
    isOpen_univ, trivial⟩

private theorem subcritShiftedPotential_le_quadratic_near {μ u₀ u : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 2 / 9) (hV0 : subcritShiftedPotential μ u₀ = 0) (hu : |u - u₀| ≤ 1) :
    2 * subcritShiftedPotential μ u ≤
      2 * (3 * (|u₀| + 1) ^ 2 + (2 * |u₀| + 1) + |μ|) * |u - u₀| ^ 2 := by
  have hd0 : hyperbolicFieldEqRHS μ u₀ = 0 :=
    (subcritShiftedPotential_isLocalMin_of_zero hμ0 hμ1 hV0).hasDerivAt_eq_zero
      (hasDerivAt_subcritShiftedPotential μ u₀)
  set C := 3 * (|u₀| + 1) ^ 2 + (2 * |u₀| + 1) + |μ|
  have hlip : ∀ ξ : ℝ, |ξ - u₀| ≤ 1 → |hyperbolicFieldEqRHS μ ξ| ≤ C * |ξ - u₀| := by
    intro ξ hξ
    have hξ_abs : |ξ| ≤ |u₀| + 1 := by
      have := abs_add_le (ξ - u₀) u₀; rw [sub_add_cancel] at this; linarith
    have hd_diff : hyperbolicFieldEqRHS μ ξ = (ξ - u₀) * (ξ ^ 2 + ξ * u₀ + u₀ ^ 2) -
        ((ξ - u₀) * |ξ| + u₀ * (|ξ| - |u₀|)) + μ * (ξ - u₀) := by
      rw [← sub_zero (hyperbolicFieldEqRHS μ ξ), ← hd0, hyperbolicFieldEqRHS_def,
        hyperbolicFieldEqRHS_def]; ring
    have hcub : |ξ ^ 2 + ξ * u₀ + u₀ ^ 2| ≤ 3 * (|u₀| + 1) ^ 2 := by
      have h3 : |ξ ^ 2 + ξ * u₀ + u₀ ^ 2| ≤ |ξ ^ 2| + |ξ * u₀| + |u₀ ^ 2| := by
        linarith [abs_add_le (ξ ^ 2 + ξ * u₀) (u₀ ^ 2), abs_add_le (ξ ^ 2) (ξ * u₀)]
      rw [abs_pow, abs_mul, abs_pow] at h3; nlinarith [abs_nonneg ξ, abs_nonneg u₀]
    have htri : |(ξ - u₀) * |ξ| + u₀ * (|ξ| - |u₀|)| ≤ |ξ - u₀| * |ξ| + |u₀| * |ξ - u₀| := by
      have h := abs_add_le ((ξ - u₀) * |ξ|) (u₀ * (|ξ| - |u₀|))
      rw [abs_mul, abs_mul, abs_abs] at h
      linarith [mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub ξ u₀) (abs_nonneg u₀)]
    rw [hd_diff]
    have hsub := abs_sub ((ξ - u₀) * (ξ ^ 2 + ξ * u₀ + u₀ ^ 2)) ((ξ - u₀) * |ξ| + u₀ * (|ξ| - |u₀|))
    have hadd := abs_add_le ((ξ - u₀) * (ξ ^ 2 + ξ * u₀ + u₀ ^ 2) -
      ((ξ - u₀) * |ξ| + u₀ * (|ξ| - |u₀|))) (μ * (ξ - u₀))
    simp only [abs_mul] at hsub hadd
    have : C * |ξ - u₀| = |ξ - u₀| * (3 * (|u₀| + 1) ^ 2) +
        (|ξ - u₀| * (|u₀| + 1) + |u₀| * |ξ - u₀|) + |μ| * |ξ - u₀| := by dsimp only [C]; ring
    nlinarith [abs_nonneg (ξ - u₀), abs_nonneg u₀]
  have hslope_bound : ∀ {a b : ℝ}, a < b → ∃ ξ ∈ Set.Ioo a b, hyperbolicFieldEqRHS μ ξ =
      (subcritShiftedPotential μ b - subcritShiftedPotential μ a) / (b - a) := fun hab ↦
    exists_hasDerivAt_eq_slope (subcritShiftedPotential μ) (hyperbolicFieldEqRHS μ) hab
      (fun x _ ↦ (hasDerivAt_subcritShiftedPotential μ x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hasDerivAt_subcritShiftedPotential μ x)
  suffices h : ∃ ξ : ℝ, |ξ - u₀| ≤ |u - u₀| ∧
      subcritShiftedPotential μ u = hyperbolicFieldEqRHS μ ξ * (u - u₀) by
    obtain ⟨ξ, hξ_dist, hdiff_eq⟩ := h
    have hbound : |subcritShiftedPotential μ u| ≤ C * |u - u₀| ^ 2 := by
      rw [hdiff_eq, abs_mul, show C * |u - u₀| ^ 2 = (C * |u - u₀|) * |u - u₀| by ring]
      exact mul_le_mul_of_nonneg_right ((hlip ξ (le_trans hξ_dist hu)).trans
        (mul_le_mul_of_nonneg_left hξ_dist (by dsimp only [C]; positivity))) (abs_nonneg _)
    rw [abs_of_nonneg (subcritShiftedPotential_nonneg hμ0 hμ1 u)] at hbound; linarith
  rcases lt_trichotomy u u₀ with hlt | heq | hgt
  · obtain ⟨ξ, hm, he⟩ := hslope_bound hlt
    refine ⟨ξ, by rw [abs_of_neg (by linarith [hm.2]), abs_of_neg (by linarith)]; linarith [hm.1],
      ?_⟩
    rw [hV0, zero_sub] at he; linarith [(div_eq_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp he.symm]
  · exact ⟨u₀, by simp [heq], by simp [heq, hV0]⟩
  · obtain ⟨ξ, hm, he⟩ := hslope_bound hgt
    refine ⟨ξ, by rw [abs_of_pos (by linarith [hm.1]), abs_of_pos (by linarith)]; linarith [hm.2],
      by rw [hV0, sub_zero] at he; exact (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hgt))).mp he.symm⟩

/-- **Bogomolny first-order self-dual relation Eq. `(15)`**: if $\phi$ is differentiable on an
open set $I$ and satisfies $\phi'(x) = \sqrt{2V(\phi(x))}$ on $I$ for $0 < \mu < 2/9$, then
$\phi$ solves the second-order field equation Eq. `(7)` on $I$. -/
theorem bogomolny_selfDual_imp_fieldEq {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9)
    {I : Set ℝ} (hI : IsOpen I) {ϕ : ℝ → ℝ} (hdiff : DifferentiableOn ℝ ϕ I)
    (hself : ∀ x ∈ I, deriv ϕ x = √(2 * subcritShiftedPotential μ (ϕ x))) :
    IsHyperbolicFieldEqSolutionOn μ ϕ I := by
  intro x hx
  have hϕ : HasDerivAt ϕ (deriv ϕ x) x :=
    ((hdiff x hx).differentiableAt (hI.mem_nhds hx)).hasDerivAt
  refine ⟨hϕ, ?_⟩
  by_cases hVx : subcritShiftedPotential μ (ϕ x) = 0
  · rw [(subcritShiftedPotential_isLocalMin_of_zero hμ0 hμ1 hVx).hasDerivAt_eq_zero
      (hasDerivAt_subcritShiftedPotential μ (ϕ x))]
    have hdx0 : deriv ϕ x = 0 := by rw [hself x hx, hVx, mul_zero, Real.sqrt_zero]
    have hϕ0 : HasDerivAt ϕ 0 x := by rwa [hdx0] at hϕ
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    set C := 3 * (|ϕ x| + 1) ^ 2 + (2 * |ϕ x| + 1) + |μ|
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    have hK_pos : 0 < √(2 * C) := Real.sqrt_pos.mpr (by positivity)
    have hnear1 : ∀ᶠ t in nhds x, |ϕ t - ϕ x| ≤ 1 :=
      (continuous_abs.continuousAt.comp (hϕ.continuousAt.sub continuousAt_const)).eventually
        (Iic_mem_nhds (by norm_num))
    have hlo : ∀ᶠ t in nhds x, |ϕ t - ϕ x| ≤ (c / √(2 * C)) * |t - x| := by
      filter_upwards [(hasDerivAt_iff_isLittleO.mp hϕ0).def (div_pos hc hK_pos)] with t ht
      simpa [Real.norm_eq_abs] using ht
    filter_upwards [hI.mem_nhds hx, hnear1, hlo] with t htI ht1 ht2
    rw [smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, hself t htI, hdx0, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √(2 * subcritShiftedPotential μ (ϕ t))
        ≤ √(2 * C * |ϕ t - ϕ x| ^ 2) :=
          Real.sqrt_le_sqrt (subcritShiftedPotential_le_quadratic_near hμ0 hμ1 hVx ht1)
      _ = √(2 * C) * |ϕ t - ϕ x| := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _)]
      _ ≤ √(2 * C) * ((c / √(2 * C)) * |t - x|) := mul_le_mul_of_nonneg_left ht2 (le_of_lt hK_pos)
      _ = c * |t - x| := by field_simp
  · have hVpos : 0 < subcritShiftedPotential μ (ϕ x) :=
      lt_of_le_of_ne (subcritShiftedPotential_nonneg hμ0 hμ1 (ϕ x)) (Ne.symm hVx)
    have h2V_pos : 0 < 2 * subcritShiftedPotential μ (ϕ x) := by positivity
    have hsqrt := (((hasDerivAt_subcritShiftedPotential μ (ϕ x)).const_mul 2).comp x hϕ).sqrt
      (ne_of_gt h2V_pos)
    have heq : deriv ϕ =ᶠ[nhds x] fun t ↦ √(2 * subcritShiftedPotential μ (ϕ t)) := by
      filter_upwards [hI.mem_nhds hx] with t ht; exact hself t ht
    refine (hsqrt.congr_of_eventuallyEq heq).congr_deriv ?_
    dsimp only [Function.comp]; rw [hself x hx]
    have hsq_ne : √(2 * subcritShiftedPotential μ (ϕ x)) ≠ 0 := by positivity
    field_simp

/-- **Indefinite integral derivative identity Eq. `(19)` (line 328)**:
$\frac{d}{dx}\left(-\frac{1}{\sqrt{A}}\mathrm{artanh}\!\left(\frac{2A + Bx}
{2\sqrt{A}\sqrt{A + Bx + Cx^2}}\right)\right) = \frac{1}{x\sqrt{Cx^2 + Bx + A}}$ for
$A > 0$, $x > 0$, $A + Bx + Cx^2 > 0$, and $4AC - B^2 > 0$. -/
theorem hasDerivAt_artanh_inv_x_sqrt_quadratic {A B C x : ℝ}
    (hA : 0 < A) (hx : 0 < x) (hP : 0 < A + B * x + C * x ^ 2) (hdisc : 0 < 4 * A * C - B ^ 2) :
    HasDerivAt (fun t ↦ -(1 / √A) *
        Real.artanh ((2 * A + B * t) / (2 * √A * √(A + B * t + C * t ^ 2))))
      (1 / (x * √(C * x ^ 2 + B * x + A))) x := by
  set P : ℝ → ℝ := fun t ↦ A + B * t + C * t ^ 2
  set g : ℝ → ℝ := fun t ↦ (2 * A + B * t) / (2 * √A * √(P t))
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA; have hsP : 0 < √(P x) := Real.sqrt_pos.mpr hP
  have hAsq : √A ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
  have hPsq : √(P x) ^ 2 = P x := Real.sq_sqrt (le_of_lt hP)
  have hP_deriv : HasDerivAt P (B + 2 * C * x) x :=
    (((hasDerivAt_id x).const_mul B).const_add A |>.add
      ((hasDerivAt_pow 2 x).const_mul C)).congr_deriv (by simp; ring)
  have hnum_d : HasDerivAt (fun t : ℝ ↦ 2 * A + B * t) B x := by
    simpa using ((hasDerivAt_id x).const_mul B).const_add (2 * A)
  have hg_deriv := hnum_d.div ((hP_deriv.sqrt (ne_of_gt hP)).const_mul (2 * √A)) (by positivity)
  have hg_one_sub : 1 - g x ^ 2 = ((4 * A * C - B ^ 2) * x ^ 2) / (4 * A * P x) := by
    dsimp only [g]; rw [div_pow, mul_pow, mul_pow, hAsq, hPsq]
    have hA0 : A ≠ 0 := ne_of_gt hA; have hP0 : P x ≠ 0 := ne_of_gt hP
    field_simp; dsimp only [P]; ring
  have hg_mem : g x ∈ Set.Ioo (-1 : ℝ) 1 := by
    have h1 : 0 < 1 - g x ^ 2 := by rw [hg_one_sub]; positivity
    rw [Set.mem_Ioo]; constructor <;> nlinarith [sq_nonneg (g x + 1), sq_nonneg (g x - 1)]
  refine ((hg_deriv.artanh hg_mem).const_mul (-(1 / √A))).congr_deriv ?_
  dsimp only [Pi.div_apply]; change -(1 / √A) * ((1 - g x ^ 2)⁻¹ * _) = _
  rw [hg_one_sub, show C * x ^ 2 + B * x + A = P x by dsimp only [P]; ring]
  have hdisc0 : 4 * A * C - B ^ 2 ≠ 0 := ne_of_gt hdisc
  have hx0 : x ≠ 0 := ne_of_gt hx; have hsA0 : √A ≠ 0 := ne_of_gt hsA
  have hsP0 : √(P x) ≠ 0 := ne_of_gt hsP
  have hA0 : A ≠ 0 := ne_of_gt hA; have hP0 : P x ≠ 0 := ne_of_gt hP
  field_simp; rw [hAsq, hPsq]; dsimp only [P]; ring

/-- Boundary coordinate $x_0 > 0$ where the subcritical kink branches meet $\phi = 0$ (corrected
Eq. `(23)`). -/
@[expose] def subcritX0 (μ : ℝ) : ℝ :=
  Real.artanh (√(√(1 - 4 * μ) - 1 / 3) / √(√(1 - 4 * μ))) /
    √(subcritDelta μ * (2 * subcritDelta μ - 1))

theorem subcritX0_def (μ : ℝ) : subcritX0 μ =
    Real.artanh (√(√(1 - 4 * μ) - 1 / 3) / √(√(1 - 4 * μ))) /
      √(subcritDelta μ * (2 * subcritDelta μ - 1)) := rfl

private theorem subcrit_arg_mem_Ioo {μ : ℝ} (hμ1 : μ < 2 / 9) :
    √(√(1 - 4 * μ) - 1 / 3) / √(√(1 - 4 * μ)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs_gt := sqrt_one_third_lt hμ1
  have hden_pos : 0 < √(√(1 - 4 * μ)) := Real.sqrt_pos.mpr (by linarith)
  exact ⟨div_pos (Real.sqrt_pos.mpr (by linarith)) hden_pos,
    (div_lt_one hden_pos).mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))⟩

theorem subcritX0_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) : 0 < subcritX0 μ := by
  obtain ⟨hδ_gt, _, _⟩ := subcritDelta_bounds hμ0 hμ1
  rw [subcritX0_def]
  exact div_pos (Real.artanh_pos (subcrit_arg_mem_Ioo hμ1)) (Real.sqrt_pos.mpr (by nlinarith))

/-- Corrected boundary identity for Eq. `(23)` and Eq. `(23a)`:
$\tanh[\sqrt{\delta(2\delta - 1)}\,x_0] = \frac{\sqrt{\sqrt{1 - 4\mu} - 1/3}}{(1 - 4\mu)^{1/4}}$
(with denominator $\sqrt{\sqrt{1 - 4\mu}} = (1 - 4\mu)^{1/4}$ rather than $\sqrt{1 - 4\mu}$). -/
theorem tanh_subcritX0 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) :
    Real.tanh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * subcritX0 μ) =
      √(√(1 - 4 * μ) - 1 / 3) / √(√(1 - 4 * μ)) := by
  obtain ⟨hδ_gt, _, _⟩ := subcritDelta_bounds hμ0 hμ1
  have hκ_pos : 0 < √(subcritDelta μ * (2 * subcritDelta μ - 1)) := Real.sqrt_pos.mpr (by nlinarith)
  rw [subcritX0_def, mul_div_cancel₀ _ (ne_of_gt hκ_pos)]
  exact Real.tanh_artanh ⟨by linarith [(subcrit_arg_mem_Ioo hμ1).1], (subcrit_arg_mem_Ioo hμ1).2⟩

theorem tanh_neg_subcritX0 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) :
    Real.tanh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * (-subcritX0 μ)) =
      -(√(√(1 - 4 * μ) - 1 / 3) / √(√(1 - 4 * μ))) := by
  rw [mul_neg, Real.tanh_neg, tanh_subcritX0 hμ0 hμ1]

/-- Positive branch of the subcritical kink solution Eq. `(21)` on $[x_0, \infty)$ for
$0 < \mu < 2/9$:
$\phi_+(x) = \delta - \frac{2\delta(2\delta - 1)}{2(\delta - 1/3) +
\sqrt{\frac{2}{3}(\delta - 2/3)}\sinh(\sqrt{\delta(2\delta - 1)}\,x)}$. -/
@[expose] def subcritKinkPos (μ x : ℝ) : ℝ :=
  subcritDelta μ - (2 * subcritDelta μ * (2 * subcritDelta μ - 1)) /
    (2 * (subcritDelta μ - 1 / 3) +
      √((2 / 3) * (subcritDelta μ - 2 / 3)) *
        Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * x))

theorem subcritKinkPos_def (μ x : ℝ) : subcritKinkPos μ x =
    subcritDelta μ - (2 * subcritDelta μ * (2 * subcritDelta μ - 1)) /
      (2 * (subcritDelta μ - 1 / 3) + √((2 / 3) * (subcritDelta μ - 2 / 3)) *
        Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * x)) := rfl

/-- Negative branch of the subcritical kink solution Eq. `(21a)` on $(-\infty, -x_0]$ for
$0 < \mu < 2/9$: $\phi_-(x) = -\phi_+(-x)$. -/
@[expose] def subcritKinkNeg (μ x : ℝ) : ℝ :=
  -subcritDelta μ + (2 * subcritDelta μ * (2 * subcritDelta μ - 1)) /
    (2 * (subcritDelta μ - 1 / 3) - √((2 / 3) * (subcritDelta μ - 2 / 3)) *
      Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * x))

theorem subcritKinkNeg_def (μ x : ℝ) : subcritKinkNeg μ x =
    -subcritDelta μ + (2 * subcritDelta μ * (2 * subcritDelta μ - 1)) /
      (2 * (subcritDelta μ - 1 / 3) - √((2 / 3) * (subcritDelta μ - 2 / 3)) *
        Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * x)) := rfl

theorem subcritKinkNeg_eq (μ x : ℝ) : subcritKinkNeg μ x = -subcritKinkPos μ (-x) := by
  rw [subcritKinkNeg_def, subcritKinkPos_def, mul_neg, Real.sinh_neg]; ring

private theorem sinh_subcritX0 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) :
    Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * subcritX0 μ) =
      √(3 * √(1 - 4 * μ) - 1) := by
  have hth := tanh_subcritX0 hμ0 hμ1; have hs_gt := sqrt_one_third_lt hμ1
  set t := √(subcritDelta μ * (2 * subcritDelta μ - 1)) * subcritX0 μ
  have ht_pos : 0 < t := Real.tanh_lt_tanh_iff.mp (by
    simpa [hth] using div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith)))
  have hsq1 : √(√(1 - 4 * μ) - 1 / 3) ^ 2 = √(1 - 4 * μ) - 1 / 3 := Real.sq_sqrt (by linarith)
  have hsq2 : √(√(1 - 4 * μ)) ^ 2 = √(1 - 4 * μ) := Real.sq_sqrt (by linarith)
  have hs0 : √(1 - 4 * μ) ≠ 0 := by positivity
  have h1_sub_th : 1 - Real.tanh t ^ 2 = 1 / (3 * √(1 - 4 * μ)) := by
    rw [hth, div_pow, hsq1, hsq2]; field_simp; ring
  have hcosh_sq : Real.cosh t ^ 2 = 3 * √(1 - 4 * μ) := by
    have h1 := Real.one_sub_tanh_sq t; rw [h1_sub_th] at h1
    have hc0 : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'; field_simp at h1; linarith
  rw [← Real.sqrt_sq (le_of_lt (Real.sinh_pos_iff.mpr ht_pos)),
    show Real.sinh t ^ 2 = 3 * √(1 - 4 * μ) - 1 by linarith [Real.cosh_sq_sub_sinh_sq t]]

/-- Boundary values $\phi_+(x_0) = 0$ and $\phi_-(-x_0) = 0$ (lines 351–380). -/
theorem subcritKinkPos_at_x0 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) :
    subcritKinkPos μ (subcritX0 μ) = 0 := by
  obtain ⟨hδ_gt, _, _⟩ := subcritDelta_bounds hμ0 hμ1; have hs_gt := sqrt_one_third_lt hμ1
  rw [subcritKinkPos_def, sinh_subcritX0 hμ0 hμ1]
  have hprod : √((2 / 3) * (subcritDelta μ - 2 / 3)) * √(3 * √(1 - 4 * μ) - 1) =
      (3 * √(1 - 4 * μ) - 1) / 3 := by
    rw [show (2 / 3) * (subcritDelta μ - 2 / 3) = (3 * √(1 - 4 * μ) - 1) / 9 by
        rw [subcritDelta_def]; ring,
      Real.sqrt_div (by linarith), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), div_mul_eq_mul_div, ← sq,
      Real.sq_sqrt (by linarith)]
  rw [hprod, show 2 * (subcritDelta μ - 1 / 3) + (3 * √(1 - 4 * μ) - 1) / 3 =
      2 * (2 * subcritDelta μ - 1) by rw [subcritDelta_def]; ring,
    show 2 * subcritDelta μ * (2 * subcritDelta μ - 1) =
      subcritDelta μ * (2 * (2 * subcritDelta μ - 1)) by ring,
    mul_div_cancel_right₀ _ (by linarith : 2 * (2 * subcritDelta μ - 1) ≠ 0), sub_self]

theorem subcritKinkNeg_at_neg_x0 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) :
    subcritKinkNeg μ (-subcritX0 μ) = 0 := by
  rw [subcritKinkNeg_eq, neg_neg, subcritKinkPos_at_x0 hμ0 hμ1, neg_zero]

/-- Strict range bounds $0 < \phi_+(x) < \delta$ on $(x_0, \infty)$ and $-\delta < \phi_-(x) < 0$
on $(-\infty, -x_0)$. -/
theorem subcritKinkPos_pos_of_gt {μ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) (hx : subcritX0 μ < x) :
    0 < subcritKinkPos μ x ∧ subcritKinkPos μ x < subcritDelta μ := by
  obtain ⟨hδ_gt, _, _⟩ := subcritDelta_bounds hμ0 hμ1
  have hκ_pos : 0 < √(subcritDelta μ * (2 * subcritDelta μ - 1)) := Real.sqrt_pos.mpr (by nlinarith)
  have hc_pos : 0 < √((2 / 3) * (subcritDelta μ - 2 / 3)) := Real.sqrt_pos.mpr (by linarith)
  have hsinh_gt := Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hx hκ_pos)
  have hsinh0 : 0 ≤ Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * subcritX0 μ) := by
    rw [sinh_subcritX0 hμ0 hμ1]; exact Real.sqrt_nonneg _
  have hden0_pos : 0 < 2 * (subcritDelta μ - 1 / 3) + √((2 / 3) * (subcritDelta μ - 2 / 3)) *
      Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * subcritX0 μ) := by nlinarith
  have hden_gt : 2 * (subcritDelta μ - 1 / 3) + √((2 / 3) * (subcritDelta μ - 2 / 3)) *
      Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * subcritX0 μ) <
      2 * (subcritDelta μ - 1 / 3) + √((2 / 3) * (subcritDelta μ - 2 / 3)) *
        Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * x) := by nlinarith
  have hnum_pos : 0 < 2 * subcritDelta μ * (2 * subcritDelta μ - 1) := by nlinarith
  have hat0 := subcritKinkPos_at_x0 hμ0 hμ1; rw [subcritKinkPos_def] at hat0 ⊢
  exact ⟨by have := div_lt_div_of_pos_left hnum_pos hden0_pos hden_gt; linarith,
    by have := div_pos hnum_pos (lt_trans hden0_pos hden_gt); linarith⟩

theorem subcritKinkNeg_neg_of_lt {μ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) (hx : x < -subcritX0 μ) :
    -subcritDelta μ < subcritKinkNeg μ x ∧ subcritKinkNeg μ x < 0 := by
  obtain ⟨h1, h2⟩ := subcritKinkPos_pos_of_gt hμ0 hμ1 (by linarith : subcritX0 μ < -x)
  rw [subcritKinkNeg_eq]; exact ⟨by linarith, by linarith⟩

/-- Algebraic verification of Eq. `(21)` for $\phi_+(x)$ on $[x_0, \infty)$ with
$u = \delta - \phi_+(x)$. -/
theorem subcritKinkPos_satisfies_eq21 {μ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9)
    (hx : subcritX0 μ ≤ x) :
    let δ := subcritDelta μ; let u := δ - subcritKinkPos μ x
    Real.tanh (√(δ * (2 * δ - 1)) * x) =
      (2 * δ * (2 * δ - 1) - 2 * (δ - 1 / 3) * u) /
        (√(2 * δ * (2 * δ - 1)) * √(u ^ 2 - 4 * (δ - 1 / 3) * u + 2 * δ * (2 * δ - 1))) := by
  obtain ⟨hδ_gt, _, _⟩ := subcritDelta_bounds hμ0 hμ1
  set δ := subcritDelta μ; set a0 := 2 * δ * (2 * δ - 1); set b0 := 2 * (δ - 1 / 3)
  set c0 := √((2 / 3) * (δ - 2 / 3)); set κ := √(δ * (2 * δ - 1))
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  have hsinh_pos : 0 < Real.sinh (κ * x) :=
    Real.sinh_pos_iff.mpr (mul_pos hκ_pos (lt_of_lt_of_le (subcritX0_pos hμ0 hμ1) hx))
  have hcosh_pos : 0 < Real.cosh (κ * x) := Real.cosh_pos _
  have hc0_pos : 0 < c0 := Real.sqrt_pos.mpr (by linarith)
  have hc0_sq : c0 ^ 2 = a0 - b0 ^ 2 := by
    dsimp only [c0, a0, b0]; rw [Real.sq_sqrt (by linarith)]; ring
  have hden_pos : 0 < b0 + c0 * Real.sinh (κ * x) := by
    have : 0 < b0 := by dsimp only [b0]; linarith
    nlinarith
  have hu : δ - subcritKinkPos μ x = a0 / (b0 + c0 * Real.sinh (κ * x)) := by
    rw [subcritKinkPos_def]; dsimp only [δ, a0, b0, c0, κ]; ring
  dsimp only; rw [hu]
  set D := b0 + c0 * Real.sinh (κ * x); have hD_exp : D = b0 + c0 * Real.sinh (κ * x) := rfl
  have hD0 : D ≠ 0 := ne_of_gt hden_pos; have ha0_pos : 0 < a0 := by dsimp only [a0]; nlinarith
  have hrad_id : (a0 / D) ^ 2 - 2 * b0 * (a0 / D) + a0 =
      (a0 / D ^ 2) * (c0 ^ 2 * Real.cosh (κ * x) ^ 2) := by
    have hch : Real.cosh (κ * x) ^ 2 = 1 + Real.sinh (κ * x) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (κ * x)]
    field_simp; rw [hD_exp]; ring_nf; rw [hch, hc0_sq]; ring
  have hrew : (a0 / D) ^ 2 - 4 * (δ - 1 / 3) * (a0 / D) + 2 * δ * (2 * δ - 1) =
      (a0 / D) ^ 2 - 2 * b0 * (a0 / D) + a0 := by dsimp only [a0, b0]; ring
  have hsqrt_rad : √((a0 / D ^ 2) * (c0 ^ 2 * Real.cosh (κ * x) ^ 2)) =
      (√a0 / D) * (c0 * Real.cosh (κ * x)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (le_of_lt ha0_pos),
      Real.sqrt_sq (le_of_lt hden_pos), Real.sqrt_mul (sq_nonneg c0),
      Real.sqrt_sq (le_of_lt hc0_pos), Real.sqrt_sq (le_of_lt hcosh_pos)]
  rw [hrew, hrad_id, hsqrt_rad]
  have hnum_id : 2 * δ * (2 * δ - 1) - 2 * (δ - 1 / 3) * (a0 / D) =
      (a0 * c0 * Real.sinh (κ * x)) / D := by
    rw [show 2 * δ * (2 * δ - 1) - 2 * (δ - 1 / 3) * (a0 / D) = a0 - b0 * (a0 / D) by
      dsimp only [a0, b0]]
    field_simp; rw [hD_exp]; ring
  rw [hnum_id, Real.tanh_eq_sinh_div_cosh]
  have hsq_a0 : √a0 ^ 2 = a0 := Real.sq_sqrt (le_of_lt ha0_pos)
  have ha0_ne : a0 ≠ 0 := ne_of_gt ha0_pos; have hsa0_ne : √a0 ≠ 0 := by positivity
  have hc0_ne : c0 ≠ 0 := ne_of_gt hc0_pos; have hch_ne : Real.cosh (κ * x) ≠ 0 := hcosh_pos.ne'
  change Real.sinh (κ * x) / Real.cosh (κ * x) =
    a0 * c0 * Real.sinh (κ * x) / D / (√a0 * (√a0 / D * (c0 * Real.cosh (κ * x))))
  field_simp; exact hsq_a0

/-- Algebraic verification of Eq. `(21a)` for $\phi_-(x)$ on $(-\infty, -x_0]$ with
$u = \delta + \phi_-(x)$. -/
theorem subcritKinkNeg_satisfies_eq21a {μ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9)
    (hx : x ≤ -subcritX0 μ) :
    let δ := subcritDelta μ; let u := δ + subcritKinkNeg μ x
    Real.tanh (√(δ * (2 * δ - 1)) * x) =
      -((2 * δ * (2 * δ - 1) - 2 * (δ - 1 / 3) * u) /
        (√(2 * δ * (2 * δ - 1)) * √(u ^ 2 - 4 * (δ - 1 / 3) * u + 2 * δ * (2 * δ - 1)))) := by
  have heq21 := subcritKinkPos_satisfies_eq21 hμ0 hμ1 (by linarith : subcritX0 μ ≤ -x)
  dsimp only at heq21 ⊢
  rw [show subcritDelta μ + subcritKinkNeg μ x = subcritDelta μ - subcritKinkPos μ (-x) by
      rw [subcritKinkNeg_eq]; ring]
  conv_lhs => rw [show x = -(-x) by ring]
  rw [mul_neg, Real.tanh_neg, heq21]

private theorem hasDerivAt_const_div {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ)
    (hf : HasDerivAt f f' x) (hfx : f x ≠ 0) :
    HasDerivAt (fun t ↦ c / f t) (-c * f' / f x ^ 2) x :=
  ((hf.inv hfx).const_mul c).congr_deriv (by ring)

/-- Positive branch $\phi_+(x)$ solves the Bogomolny first-order relation Eq. `(15)` and the
second-order field equation Eq. `(7)` on $(x_0, \infty)$. -/
theorem subcritKinkPos_bogomolny {μ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) (hx : subcritX0 μ < x) :
    HasDerivAt (subcritKinkPos μ) (√(2 * subcritShiftedPotential μ (subcritKinkPos μ x))) x := by
  obtain ⟨hδ_gt, _, _⟩ := subcritDelta_bounds hμ0 hμ1
  obtain ⟨hpos, _⟩ := subcritKinkPos_pos_of_gt hμ0 hμ1 hx
  set δ := subcritDelta μ; set a0 := 2 * δ * (2 * δ - 1); set b0 := 2 * (δ - 1 / 3)
  set c0 := √((2 / 3) * (δ - 2 / 3)); set κ := √(δ * (2 * δ - 1))
  have hc0_sq : c0 ^ 2 = a0 - b0 ^ 2 := by
    dsimp only [c0, a0, b0]; rw [Real.sq_sqrt (by linarith)]; ring
  have hκ_sq : κ ^ 2 = δ * (2 * δ - 1) := Real.sq_sqrt (by nlinarith)
  have hsinh_pos : 0 < Real.sinh (κ * x) := Real.sinh_pos_iff.mpr
    (mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (lt_trans (subcritX0_pos hμ0 hμ1) hx))
  have hden_pos : 0 < b0 + c0 * Real.sinh (κ * x) := by
    have : 0 < b0 := by dsimp only [b0]; linarith
    have : 0 ≤ c0 := Real.sqrt_nonneg _; nlinarith
  have hsh : HasDerivAt (fun t ↦ Real.sinh (κ * t)) (Real.cosh (κ * x) * κ) x :=
    (Real.hasDerivAt_sinh (κ * x)).comp x (by simpa using (hasDerivAt_id x).const_mul κ)
  have hmain_d := (hasDerivAt_const_div a0 ((hsh.const_mul c0).const_add b0)
    (ne_of_gt hden_pos)).const_sub δ
  have hfn : (fun t ↦ δ - a0 / (b0 + c0 * Real.sinh (κ * t))) = subcritKinkPos μ := rfl
  rw [hfn] at hmain_d; refine hmain_d.congr_deriv ?_
  set D := b0 + c0 * Real.sinh (κ * x); have hD_exp : D = b0 + c0 * Real.sinh (κ * x) := rfl
  have habs_u : |subcritKinkPos μ x| = δ - a0 / D := by rw [abs_of_pos hpos]; rfl
  rw [subcritShiftedPotential_eq_factor (by linarith), habs_u,
    show δ - (δ - a0 / D) = a0 / D by ring,
    show (δ - a0 / D) ^ 2 + 2 * (δ - 2 / 3) * (δ - a0 / D) + δ * (δ - 2 / 3) =
      (a0 / D) ^ 2 - 2 * b0 * (a0 / D) + a0 by dsimp only [a0, b0]; ring]
  have hch : Real.cosh (κ * x) ^ 2 = 1 + Real.sinh (κ * x) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (κ * x)]
  have hD0 : D ≠ 0 := ne_of_gt hden_pos; have ha0_pos : 0 < a0 := by dsimp only [a0]; nlinarith
  have hrad_id : (a0 / D) ^ 2 - 2 * b0 * (a0 / D) + a0 = (c0 * Real.cosh (κ * x) / D) ^ 2 * a0 := by
    field_simp; rw [hD_exp]; ring_nf; rw [hch, hc0_sq]; ring
  have hrhs_sq : 2 * ((1 / 4) * (a0 / D) ^ 2 * ((c0 * Real.cosh (κ * x) / D) ^ 2 * a0)) =
      (a0 * c0 * Real.cosh (κ * x) * κ / D ^ 2) ^ 2 := by
    field_simp; rw [hκ_sq]; dsimp only [a0]; ring
  rw [hrad_id, hrhs_sq, Real.sqrt_sq (by positivity)]; ring

theorem subcritKinkPos_isSolutionOn {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) :
    IsHyperbolicFieldEqSolutionOn μ (subcritKinkPos μ) (Set.Ioi (subcritX0 μ)) :=
  bogomolny_selfDual_imp_fieldEq hμ0 hμ1 isOpen_Ioi
    (fun _ hx ↦ (subcritKinkPos_bogomolny hμ0 hμ1 hx).differentiableAt.differentiableWithinAt)
    (fun _ hx ↦ (subcritKinkPos_bogomolny hμ0 hμ1 hx).deriv)

theorem subcritKinkNeg_isSolutionOn {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) :
    IsHyperbolicFieldEqSolutionOn μ (subcritKinkNeg μ) (Set.Iio (-subcritX0 μ)) := by
  rw [show subcritKinkNeg μ = fun x ↦ -subcritKinkPos μ (-x) from funext (subcritKinkNeg_eq μ)]
  have hpos_sol := subcritKinkPos_isSolutionOn hμ0 hμ1
  have hneg_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -s) (-1) t := fun t ↦ (hasDerivAt_id t).neg
  intro x hx
  have hnx : subcritX0 μ < -x := by linarith [Set.mem_Iio.mp hx]
  obtain ⟨h1, h2⟩ := hpos_sol (-x) hnx
  have hcomp1 : HasDerivAt (fun t ↦ -subcritKinkPos μ (-t))
      (-(deriv (subcritKinkPos μ) (-x) * (-1))) x := (h1.comp x (hneg_d x)).neg
  have heq_d : deriv (fun t ↦ -subcritKinkPos μ (-t)) =ᶠ[nhds x]
      fun t ↦ deriv (subcritKinkPos μ) (-t) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    have hnt : subcritX0 μ < -t := by linarith [Set.mem_Iio.mp ht]
    exact (((hpos_sol (-t) hnt).1.comp t (hneg_d t)).neg).deriv.trans (by ring)
  exact ⟨by rwa [hcomp1.deriv],
    ((h2.comp x (hneg_d x)).congr_of_eventuallyEq heq_d).congr_deriv
      (by rw [hyperbolicFieldEqRHS_neg]; ring)⟩

private theorem tendsto_sinh_atTop_real : Filter.Tendsto Real.sinh Filter.atTop Filter.atTop := by
  have hlb : ∀ᶠ x : ℝ in Filter.atTop, (Real.exp x - 1) / 2 ≤ Real.sinh x := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.sinh_eq]; linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]
  exact Filter.tendsto_atTop_mono' Filter.atTop hlb
    (Filter.Tendsto.atTop_div_const (by norm_num)
      (Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Real.tendsto_exp_atTop))

/-- Asymptotic limits Eqs. `(22)` and `(22a)`: $\lim_{x \to \infty} \phi_+(x) = \delta$ and
$\lim_{x \to -\infty} \phi_-(x) = -\delta$. -/
theorem tendsto_subcritKinkPos_atTop {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) :
    Filter.Tendsto (subcritKinkPos μ) Filter.atTop (nhds (subcritDelta μ)) := by
  obtain ⟨hδ_gt, _, _⟩ := subcritDelta_bounds hμ0 hμ1
  have hsh := tendsto_sinh_atTop_real.comp (Filter.Tendsto.const_mul_atTop
    (Real.sqrt_pos.mpr (by nlinarith : 0 < subcritDelta μ * (2 * subcritDelta μ - 1)))
      Filter.tendsto_id)
  have hden : Filter.Tendsto (fun x : ℝ ↦ 2 * (subcritDelta μ - 1 / 3) +
      √((2 / 3) * (subcritDelta μ - 2 / 3)) *
        Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * x)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop _ (hsh.const_mul_atTop
      (Real.sqrt_pos.mpr (by linarith)))
  have hsub := (tendsto_const_nhds (x := subcritDelta μ)).sub
    (tendsto_const_nhds (x := 2 * subcritDelta μ * (2 * subcritDelta μ - 1)).div_atTop hden)
  rw [show subcritKinkPos μ = fun x ↦ subcritDelta μ -
      (2 * subcritDelta μ * (2 * subcritDelta μ - 1)) /
        (2 * (subcritDelta μ - 1 / 3) + √((2 / 3) * (subcritDelta μ - 2 / 3)) *
          Real.sinh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * x)) from
      funext (subcritKinkPos_def μ)]
  simpa only [sub_zero] using hsub

theorem tendsto_subcritKinkNeg_atBot {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 / 9) :
    Filter.Tendsto (subcritKinkNeg μ) Filter.atBot (nhds (-subcritDelta μ)) := by
  rw [show subcritKinkNeg μ = fun x ↦ -subcritKinkPos μ (-x) from funext (subcritKinkNeg_eq μ)]
  exact ((tendsto_subcritKinkPos_atTop hμ0 hμ1).comp Filter.tendsto_neg_atBot_atTop).neg

/-- **Concrete counterexample at $\mu = 979/10000 = 0.0979$ (line 382) refuting Eqs. `(23)` and
`(23a)`**: evaluating Eq. `(21)` at $\phi = 0$ gives
$\tanh[\sqrt{\delta(2\delta - 1)}\,x_0] = \sqrt{67/117}$, whereas Eqs. `(23)` and `(23a)` print
denominator $\sqrt{1 - 4\mu} = 39/50$, yielding $\pm\frac{5}{39}\sqrt{134/3} \ne \pm\sqrt{67/117}$.
-/
theorem subcritX0_eq23_counterexample :
    let μ : ℝ := 979 / 10000
    Real.tanh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * subcritX0 μ) = √(67 / 117) ∧
      Real.tanh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * subcritX0 μ) ≠
        √(√(1 - 4 * μ) - 1 / 3) / √(1 - 4 * μ) ∧
      Real.tanh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * (-subcritX0 μ)) ≠
        -(√(√(1 - 4 * μ) - 1 / 3) / √(1 - 4 * μ)) := by
  intro μ
  have hsqrt_disc : √(1 - 4 * μ) = 39 / 50 := by
    rw [show 1 - 4 * μ = (39 / 50) ^ 2 by norm_num [μ], Real.sqrt_sq (by norm_num)]
  have htrue : Real.tanh (√(subcritDelta μ * (2 * subcritDelta μ - 1)) * subcritX0 μ) =
      √(67 / 117) := by
    rw [tanh_subcritX0 (by norm_num [μ]) (by norm_num [μ]), hsqrt_disc,
      ← Real.sqrt_div (by norm_num)]; congr 1; norm_num
  have hprinted : √(√(1 - 4 * μ) - 1 / 3) / √(1 - 4 * μ) = √(3350 / 4563) := by
    rw [hsqrt_disc, show √(39 / 50 - 1 / 3) = √(67 / 150) by congr 1; norm_num,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 39 / 50), ← Real.sqrt_div (by norm_num)]
    congr 1; norm_num
  have hne : √(67 / 117) ≠ √(3350 / 4563) := fun heq ↦ by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  exact ⟨htrue, by rw [htrue, hprinted]; exact hne,
    by rw [mul_neg, Real.tanh_neg, htrue, hprinted]; intro h; apply hne; linarith⟩

/-- Sharp upper bound on the true subcritical kink boundary at $\mu = 979/10000 = 0.0979$
(Figure 3 `kink2.pdf`, lines 392–399): `subcritX0 (979 / 10000) < 5 / 4` (whereas Figure 3 plots
the printed Eq. `(23)` cutoff $x_0 \approx 1.54$–$1.55$). -/
theorem subcritX0_lt_five_fourths : subcritX0 (979 / 10000) < 5 / 4 := by
  let μ : ℝ := 979 / 10000
  let κ : ℝ := √(subcritDelta μ * (2 * subcritDelta μ - 1))
  have hsqrt_disc : √(1 - 4 * μ) = 39 / 50 := by
    rw [show 1 - 4 * μ = (39 / 50) ^ 2 by norm_num [μ], Real.sqrt_sq (by norm_num)]
  have hδ : subcritDelta μ = 89 / 100 := by
    rw [subcritDelta_def, hsqrt_disc]
    norm_num
  have hκ_sq : κ ^ 2 = 3471 / 5000 := by
    dsimp only [κ]
    rw [hδ, Real.sq_sqrt (by norm_num)]
    norm_num
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by rw [hδ]; norm_num)
  have h1_lt : 1 < κ * (5 / 4) := by
    have hsq : 1 < (κ * (5 / 4)) ^ 2 := by
      rw [mul_pow, hκ_sq]
      norm_num
    nlinarith
  have hexp_ge : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    exact hsum
  have htanh1 : (319 / 419 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hden1 : Real.exp 1 + (Real.exp 1)⁻¹ ≠ 0 := by positivity
    have hden2 : Real.exp 1 ^ 2 + 1 ≠ 0 := by positivity
    have he2 : (738 / 100 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
    have hid : (Real.exp 1 - (Real.exp 1)⁻¹) / 2 / ((Real.exp 1 + (Real.exp 1)⁻¹) / 2) -
        319 / 419 = (100 * Real.exp 1 ^ 2 - 738) / (419 * (Real.exp 1 ^ 2 + 1)) := by
      field_simp [hexp_pos.ne', hden1, hden2]
      ring
    have hpos : 0 < (100 * Real.exp 1 ^ 2 - 738) / (419 * (Real.exp 1 ^ 2 + 1)) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hsqrt_lt : √(67 / 117) < 319 / 419 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have htanh_x0 : Real.tanh (κ * subcritX0 μ) = √(67 / 117) :=
    subcritX0_eq23_counterexample.1
  have h_tanh_lt : Real.tanh (κ * subcritX0 μ) < Real.tanh (κ * (5 / 4)) := by
    calc Real.tanh (κ * subcritX0 μ) = √(67 / 117) := htanh_x0
      _ < 319 / 419 := hsqrt_lt
      _ < Real.tanh 1 := htanh1
      _ < Real.tanh (κ * (5 / 4)) := Real.tanh_lt_tanh_iff.mpr h1_lt
  exact lt_of_mul_lt_mul_left (Real.tanh_lt_tanh_iff.mp h_tanh_lt) hκ_pos.le

end Papers.arxiv_2507_19769
