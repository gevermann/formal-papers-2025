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
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Periodic Soliton Solutions (AI–AIV) at $\mu = 2/9$

Formalizes Appendix Solutions AI–AIV of Khare and Saxena (`arXiv:2507.19769v1`), establishing
periodic kink, antikink, and pulse solutions of the symmetric $\phi^4$-$\phi^2|\phi|$-$\phi^2$
field equation at the first-order transition point $\mu = 2/9$ under standard Lean axioms. (Solution
AV and the complex shift $\Delta$ live in `PeriodicSolitonsAV`.)

## Main declarations

* `Papers.arxiv_2507_19769.periodicFieldEqRHS`,
  `Papers.arxiv_2507_19769.periodicSmoothFieldEqRHS`: right-hand sides of Eqs. `(7)` and `(8)`.
* `Papers.arxiv_2507_19769.IsPeriodicFieldEqSolution`,
  `Papers.arxiv_2507_19769.IsPeriodicSmoothFieldEqSolution`: twice-differentiable solution
  predicates on $\mathbb{R}$.
* `Papers.arxiv_2507_19769.periodicSolAIPos`, `Papers.arxiv_2507_19769.periodicSolAINeg`:
  Solution AI (Eqs. `(A1)`–`(A4)`), together with sign bounds, ODE verification, periodicity, and
  the $m \to 1^-$ degeneration limit to the hyperbolic kink/antikink profile.
* `Papers.arxiv_2507_19769.periodicSolAIIPos`, `Papers.arxiv_2507_19769.periodicSolAIINeg`:
  Solution AII (Eqs. `(A5)`–`(A8)`).
* `Papers.arxiv_2507_19769.periodicSolAIIIPos`, `Papers.arxiv_2507_19769.periodicSolAIIINeg`:
  Solution AIII (Eqs. `(A9)`–`(A11)`).
* `Papers.arxiv_2507_19769.periodicSolAIVPos`, `Papers.arxiv_2507_19769.periodicSolAIVNeg`:
  Solution AIV (Eqs. `(A13)`–`(A16)`).

## Source correspondence

* `asphi8.tex`: Eqs. `(7)`–`(8)` (lines 199–250), Appendix Eqs. `(A1)`–`(A16)` (lines 771–898).

## Formalization Notes

* In Solution AIII (line 864), the prose misprints $\beta = \sqrt{1/3(1+m)}$ in place of
  $\beta = 1/(3\sqrt{1+m})$ from Eq. `(A2)` (referenced on line 849; refuted by
  `periodicSolAIII_line864_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19769

open TauCeti.Real

/-! ### Field Equations and General Solution Lemmas -/

/-- Right-hand side $\phi^3 - \phi|\phi| + \mu\phi$ of the symmetric triple well field
equation Eq. `(7)`. -/
@[expose] def periodicFieldEqRHS (μ ϕ : ℝ) : ℝ :=
  ϕ ^ 3 - ϕ * |ϕ| + μ * ϕ

theorem periodicFieldEqRHS_def (μ ϕ : ℝ) :
    periodicFieldEqRHS μ ϕ = ϕ ^ 3 - ϕ * |ϕ| + μ * ϕ := rfl

/-- Right-hand side $\phi^3 - \phi^2 + \mu\phi$ of the smooth auxiliary field equation Eq. `(8)`. -/
@[expose] def periodicSmoothFieldEqRHS (μ ϕ : ℝ) : ℝ :=
  ϕ ^ 3 - ϕ ^ 2 + μ * ϕ

theorem periodicSmoothFieldEqRHS_def (μ ϕ : ℝ) :
    periodicSmoothFieldEqRHS μ ϕ = ϕ ^ 3 - ϕ ^ 2 + μ * ϕ := rfl

/-- Predicate asserting that $\phi : \mathbb{R} \to \mathbb{R}$ is twice differentiable on
$\mathbb{R}$ and satisfies Eq. `(8)`: $\phi_{xx} = \phi^3 - \phi^2 + \mu\phi$. -/
@[expose] def IsPeriodicSmoothFieldEqSolution (μ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt ϕ (deriv ϕ x) x ∧
    HasDerivAt (deriv ϕ) (periodicSmoothFieldEqRHS μ (ϕ x)) x

@[simp]
theorem isPeriodicSmoothFieldEqSolution_iff (μ : ℝ) (ϕ : ℝ → ℝ) :
    IsPeriodicSmoothFieldEqSolution μ ϕ ↔
      ∀ x : ℝ, HasDerivAt ϕ (deriv ϕ x) x ∧
        HasDerivAt (deriv ϕ) (periodicSmoothFieldEqRHS μ (ϕ x)) x := Iff.rfl

/-- Predicate asserting that $\phi : \mathbb{R} \to \mathbb{R}$ is twice differentiable on
$\mathbb{R}$ and satisfies Eq. `(7)`: $\phi_{xx} = \phi^3 - \phi|\phi| + \mu\phi$. -/
@[expose] def IsPeriodicFieldEqSolution (μ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt ϕ (deriv ϕ x) x ∧
    HasDerivAt (deriv ϕ) (periodicFieldEqRHS μ (ϕ x)) x

@[simp]
theorem isPeriodicFieldEqSolution_iff (μ : ℝ) (ϕ : ℝ → ℝ) :
    IsPeriodicFieldEqSolution μ ϕ ↔
      ∀ x : ℝ, HasDerivAt ϕ (deriv ϕ x) x ∧
        HasDerivAt (deriv ϕ) (periodicFieldEqRHS μ (ϕ x)) x := Iff.rfl

/-- Any nonnegative solution of Eq. `(8)` is also a solution of Eq. `(7)`. -/
theorem IsPeriodicSmoothFieldEqSolution.isPeriodicFieldEqSolution_of_nonneg {μ : ℝ} {ϕ : ℝ → ℝ}
    (hnonneg : ∀ x : ℝ, 0 ≤ ϕ x) (hsol : IsPeriodicSmoothFieldEqSolution μ ϕ) :
    IsPeriodicFieldEqSolution μ ϕ := by
  intro x
  obtain ⟨h1, h2⟩ := hsol x
  refine ⟨h1, ?_⟩
  have hrhs : periodicFieldEqRHS μ (ϕ x) = periodicSmoothFieldEqRHS μ (ϕ x) := by
    rw [periodicFieldEqRHS_def, periodicSmoothFieldEqRHS_def, abs_of_nonneg (hnonneg x), sq]
  rwa [hrhs]

/-- Reflection symmetry of Eq. `(7)`: if $\phi$ solves Eq. `(7)`, then $-\phi$ solves Eq. `(7)`. -/
theorem IsPeriodicFieldEqSolution.neg {μ : ℝ} {ϕ : ℝ → ℝ}
    (hsol : IsPeriodicFieldEqSolution μ ϕ) :
    IsPeriodicFieldEqSolution μ (fun x ↦ -ϕ x) := by
  have hderiv : deriv (fun x ↦ -ϕ x) = fun x ↦ -deriv ϕ x := by
    ext x
    exact (hsol x).1.neg.deriv
  intro x
  obtain ⟨h1, h2⟩ := hsol x
  refine ⟨?_, ?_⟩
  · rw [hderiv]
    exact h1.neg
  · rw [hderiv]
    have hrhs : periodicFieldEqRHS μ (-ϕ x) = -periodicFieldEqRHS μ (ϕ x) := by
      simp only [periodicFieldEqRHS_def, abs_neg]
      ring
    rw [hrhs]
    exact h2.neg

private theorem isPeriodicSmoothFieldEqSolution_of_hasDerivAt {μ : ℝ} {ϕ ϕ' ϕ'' : ℝ → ℝ}
    (h1 : ∀ x : ℝ, HasDerivAt ϕ (ϕ' x) x) (h2 : ∀ x : ℝ, HasDerivAt ϕ' (ϕ'' x) x)
    (heq : ∀ x : ℝ, ϕ'' x = periodicSmoothFieldEqRHS μ (ϕ x)) :
    IsPeriodicSmoothFieldEqSolution μ ϕ := by
  have hderiv : deriv ϕ = ϕ' := by
    ext x
    exact (h1 x).deriv
  intro x
  rw [hderiv, ← heq x]
  exact ⟨h1 x, h2 x⟩

/-- Affine cubic-ODE reduction: if $g'' = -a_2 g + a_3 g^3$ with $9\beta^2 a_2 = 1$ and
$\beta^2 a_3 = c^2$, then $\phi(x) = \frac{1}{3} + c\,g(\beta x)$ solves Eq. `(8)` at
$\mu = 2/9$. -/
theorem isPeriodicSmoothFieldEqSolution_affine_of_cubicODE {c β a₂ a₃ : ℝ}
    {g g' g'' : ℝ → ℝ}
    (hg1 : ∀ u : ℝ, HasDerivAt g (g' u) u) (hg2 : ∀ u : ℝ, HasDerivAt g' (g'' u) u)
    (hode : ∀ u : ℝ, g'' u = -a₂ * g u + a₃ * g u ^ 3)
    (hβ2 : 9 * β ^ 2 * a₂ = 1) (hβ3 : β ^ 2 * a₃ = c ^ 2) :
    IsPeriodicSmoothFieldEqSolution (2 / 9) (fun x ↦ 1 / 3 + c * g (β * x)) := by
  refine isPeriodicSmoothFieldEqSolution_of_hasDerivAt
    (ϕ' := fun x ↦ c * (g' (β * x) * β))
    (ϕ'' := fun x ↦ c * (g'' (β * x) * β * β)) ?_ ?_ ?_
  · intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    exact (((hg1 (β * x)).comp x hlin).const_mul c).const_add (1 / 3)
  · intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    exact ((((hg2 (β * x)).comp x hlin).mul_const β).const_mul c)
  · intro x
    rw [hode (β * x), periodicSmoothFieldEqRHS_def]
    have h1 : c * ((-a₂ * g (β * x) + a₃ * g (β * x) ^ 3) * β * β) =
        -(c / 9) * (9 * β ^ 2 * a₂) * g (β * x) + c * (β ^ 2 * a₃) * g (β * x) ^ 3 := by
      ring
    rw [h1, hβ2, hβ3]
    ring

/-! ### Second-Order ODE Helpers for Jacobi Elliptic Profiles -/

private theorem jacobiSn_cubicODE {k : ℝ} (hk : k ^ 2 < 1) :
    ∃ (g' g'' : ℝ → ℝ), (∀ u, HasDerivAt (jacobiSn k) (g' u) u) ∧
      (∀ u, HasDerivAt g' (g'' u) u) ∧
      (∀ u, g'' u = -(1 + k ^ 2) * jacobiSn k u + 2 * k ^ 2 * jacobiSn k u ^ 3) := by
  refine ⟨fun u ↦ jacobiCn k u * jacobiDn k u,
    fun u ↦ (-jacobiSn k u * jacobiDn k u) * jacobiDn k u +
      jacobiCn k u * (-k ^ 2 * jacobiSn k u * jacobiCn k u),
    fun u ↦ hasDerivAt_jacobiSn hk u,
    fun u ↦ (hasDerivAt_jacobiCn hk u).mul (hasDerivAt_jacobiDn hk u), fun u ↦ ?_⟩
  have hsc := jacobiSn_sq_add_jacobiCn_sq k u
  have hsd := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  linear_combination
    -k ^ 2 * jacobiSn k u * hsc - jacobiSn k u * hsd

private theorem jacobiSn_div_one_add_dn_cubicODE {k : ℝ} (hk : k ^ 2 < 1) :
    ∃ (g' g'' : ℝ → ℝ),
      (∀ u, HasDerivAt (fun t ↦ jacobiSn k t / (1 + jacobiDn k t)) (g' u) u) ∧
      (∀ u, HasDerivAt g' (g'' u) u) ∧
      (∀ u, g'' u = -((2 - k ^ 2) / 2) * (jacobiSn k u / (1 + jacobiDn k u)) +
        (k ^ 4 / 2) * (jacobiSn k u / (1 + jacobiDn k u)) ^ 3) := by
  refine ⟨fun u ↦ jacobiCn k u / (1 + jacobiDn k u),
    fun u ↦ ((-jacobiSn k u * jacobiDn k u) * (1 + jacobiDn k u) -
      jacobiCn k u * (-k ^ 2 * jacobiSn k u * jacobiCn k u)) / (1 + jacobiDn k u) ^ 2,
    fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hpos : 1 + jacobiDn k u ≠ 0 := by linarith [jacobiDn_pos hk u]
    have hq := (hasDerivAt_jacobiSn hk u).div ((hasDerivAt_jacobiDn hk u).const_add 1) hpos
    convert hq using 1
    have hsd := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
    field_simp [hpos]
    linear_combination -jacobiCn k u * hsd
  · have hpos : 1 + jacobiDn k u ≠ 0 := by linarith [jacobiDn_pos hk u]
    exact (hasDerivAt_jacobiCn hk u).div ((hasDerivAt_jacobiDn hk u).const_add 1) hpos
  · have hpos : 1 + jacobiDn k u ≠ 0 := by linarith [jacobiDn_pos hk u]
    have hcn2 : jacobiCn k u ^ 2 = 1 - jacobiSn k u ^ 2 := by
      linear_combination jacobiSn_sq_add_jacobiCn_sq k u
    have hdn2 : jacobiDn k u ^ 2 = 1 - k ^ 2 * jacobiSn k u ^ 2 := by
      linear_combination jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
    have hdn3 : jacobiDn k u ^ 3 = jacobiDn k u ^ 2 * jacobiDn k u := by ring
    field_simp [hpos]
    rw [hcn2]
    ring_nf
    rw [hdn3, hdn2]
    ring

private theorem jacobiCn_div_dn_cubicODE {k : ℝ} (hk : k ^ 2 < 1) :
    ∃ (g' g'' : ℝ → ℝ),
      (∀ u, HasDerivAt (fun t ↦ jacobiCn k t / jacobiDn k t) (g' u) u) ∧
      (∀ u, HasDerivAt g' (g'' u) u) ∧
      (∀ u, g'' u = -(1 + k ^ 2) * (jacobiCn k u / jacobiDn k u) +
        2 * k ^ 2 * (jacobiCn k u / jacobiDn k u) ^ 3) := by
  refine ⟨fun u ↦ -(1 - k ^ 2) * jacobiSn k u / jacobiDn k u ^ 2,
    fun u ↦ (-(1 - k ^ 2) * (jacobiCn k u * jacobiDn k u) * jacobiDn k u ^ 2 -
      (-(1 - k ^ 2) * jacobiSn k u) *
        (2 * jacobiDn k u * (-k ^ 2 * jacobiSn k u * jacobiCn k u))) / jacobiDn k u ^ 4,
    fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
    have hq := (hasDerivAt_jacobiCn hk u).div (hasDerivAt_jacobiDn hk u) hd
    convert hq using 1
    have hsc := jacobiSn_sq_add_jacobiCn_sq k u
    have hsd := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
    field_simp [hd]
    linear_combination -k ^ 2 * jacobiSn k u * hsc + jacobiSn k u * hsd
  · have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
    have hnum : HasDerivAt (fun t ↦ -(1 - k ^ 2) * jacobiSn k t)
        (-(1 - k ^ 2) * (jacobiCn k u * jacobiDn k u)) u :=
      (hasDerivAt_jacobiSn hk u).const_mul (-(1 - k ^ 2))
    have hden : HasDerivAt (fun t ↦ jacobiDn k t ^ 2)
        (2 * jacobiDn k u ^ (2 - 1) * (-k ^ 2 * jacobiSn k u * jacobiCn k u)) u :=
      (hasDerivAt_jacobiDn hk u).pow 2
    convert hnum.div hden (pow_ne_zero 2 hd) using 1
    ring
  · have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
    have hsn2 : jacobiSn k u ^ 2 = 1 - jacobiCn k u ^ 2 := by
      linear_combination jacobiSn_sq_add_jacobiCn_sq k u
    have hdn2 : jacobiDn k u ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k u ^ 2 := by
      linear_combination jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u - k ^ 2 * hsn2
    field_simp [hd]
    rw [hsn2, hdn2]
    ring

private theorem jacobiCn_div_sqrt_add_dn_cubicODE {k : ℝ} (hk : k ^ 2 < 1) :
    ∃ (g' g'' : ℝ → ℝ),
      (∀ u, HasDerivAt (fun t ↦ jacobiCn k t / (√(1 - k ^ 2) + jacobiDn k t)) (g' u) u) ∧
      (∀ u, HasDerivAt g' (g'' u) u) ∧
      (∀ u, g'' u = -((2 - k ^ 2) / 2) * (jacobiCn k u / (√(1 - k ^ 2) + jacobiDn k u)) +
        (k ^ 4 / 2) * (jacobiCn k u / (√(1 - k ^ 2) + jacobiDn k u)) ^ 3) := by
  let d := √(1 - k ^ 2)
  have hd2 : d ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
  have hdpos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  refine ⟨fun u ↦ -d * jacobiSn k u / (d + jacobiDn k u),
    fun u ↦ ((-d * (jacobiCn k u * jacobiDn k u)) * (d + jacobiDn k u) -
      (-d * jacobiSn k u) * (-k ^ 2 * jacobiSn k u * jacobiCn k u)) / (d + jacobiDn k u) ^ 2,
    fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hpos : d + jacobiDn k u ≠ 0 := by linarith [jacobiDn_pos hk u]
    have hq := (hasDerivAt_jacobiCn hk u).div ((hasDerivAt_jacobiDn hk u).const_add d) hpos
    convert hq using 1
    have hsc := jacobiSn_sq_add_jacobiCn_sq k u
    have hsd := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
    field_simp [hpos]
    linear_combination
      -jacobiSn k u * hd2 + jacobiSn k u * hsd - k ^ 2 * jacobiSn k u * hsc
  · have hpos : d + jacobiDn k u ≠ 0 := by linarith [jacobiDn_pos hk u]
    exact ((hasDerivAt_jacobiSn hk u).const_mul (-d)).div
      ((hasDerivAt_jacobiDn hk u).const_add d) hpos
  · have hpos : d + jacobiDn k u ≠ 0 := by linarith [jacobiDn_pos hk u]
    change ((-d * (jacobiCn k u * jacobiDn k u)) * (d + jacobiDn k u) -
        (-d * jacobiSn k u) * (-k ^ 2 * jacobiSn k u * jacobiCn k u)) / (d + jacobiDn k u) ^ 2 =
      -((2 - k ^ 2) / 2) * (jacobiCn k u / (d + jacobiDn k u)) +
        (k ^ 4 / 2) * (jacobiCn k u / (d + jacobiDn k u)) ^ 3
    have hsn2 : jacobiSn k u ^ 2 = 1 - jacobiCn k u ^ 2 := by
      linear_combination jacobiSn_sq_add_jacobiCn_sq k u
    have hdn2 : jacobiDn k u ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k u ^ 2 := by
      linear_combination jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u - k ^ 2 * hsn2
    have hdn3 : jacobiDn k u ^ 3 = jacobiDn k u ^ 2 * jacobiDn k u := by ring
    have hd3 : d ^ 3 = d ^ 2 * d := by ring
    field_simp [hpos]
    rw [hsn2]
    ring_nf
    rw [hdn3, hdn2, hd3, hd2]
    ring

/-! ### Solution AI: Periodic Kink and Antikink Solutions (Eqs. (A1)–(A4)) -/

/-- Wavenumber $\beta = \frac{1}{3\sqrt{1+m}}$ of Solutions AI and AIII (Eq. `(A2)`). -/
@[expose] def periodicBetaAI (m : ℝ) : ℝ :=
  1 / (3 * √(1 + m))

theorem periodicBetaAI_def (m : ℝ) :
    periodicBetaAI m = 1 / (3 * √(1 + m)) := rfl

/-- Positive branch of Solution AI (Eq. `(A3)`), with sign parameter $s \in \{1, -1\}$. -/
@[expose] def periodicSolAIPos (m s x : ℝ) : ℝ :=
  (1 / 3) * (1 + s * √(2 * m / (1 + m)) * jacobiSn √m (periodicBetaAI m * x))

theorem periodicSolAIPos_def (m s x : ℝ) :
    periodicSolAIPos m s x =
      (1 / 3) * (1 + s * √(2 * m / (1 + m)) * jacobiSn √m (periodicBetaAI m * x)) := rfl

/-- Negative branch of Solution AI (Eq. `(A4)`), with sign parameter $s \in \{1, -1\}$. -/
@[expose] def periodicSolAINeg (m s x : ℝ) : ℝ :=
  -periodicSolAIPos m s x

theorem periodicSolAINeg_def (m s x : ℝ) :
    periodicSolAINeg m s x = -periodicSolAIPos m s x := rfl

/-- Strict positivity $\phi > 0$ of `periodicSolAIPos` for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicSolAIPos_pos {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : 0 < periodicSolAIPos m s x := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsn2 : jacobiSn √m (periodicBetaAI m * x) ^ 2 ≤ 1 := by
    nlinarith [jacobiSn_sq_add_jacobiCn_sq √m (periodicBetaAI m * x),
      sq_nonneg (jacobiCn √m (periodicBetaAI m * x))]
  have ha2 : √(2 * m / (1 + m)) ^ 2 = 2 * m / (1 + m) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have ha2_lt : 2 * m / (1 + m) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hprod2 : (s * √(2 * m / (1 + m)) * jacobiSn √m (periodicBetaAI m * x)) ^ 2 < 1 := by
    calc (s * √(2 * m / (1 + m)) * jacobiSn √m (periodicBetaAI m * x)) ^ 2
        = s ^ 2 * √(2 * m / (1 + m)) ^ 2 * jacobiSn √m (periodicBetaAI m * x) ^ 2 := by ring
      _ = (2 * m / (1 + m)) * jacobiSn √m (periodicBetaAI m * x) ^ 2 := by rw [hs2, ha2, one_mul]
      _ ≤ (2 * m / (1 + m)) * 1 := mul_le_mul_of_nonneg_left hsn2 (by positivity)
      _ < 1 := by linarith
  rw [periodicSolAIPos_def]
  nlinarith

/-- Strict negativity $\phi < 0$ of `periodicSolAINeg` for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicSolAINeg_neg {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : periodicSolAINeg m s x < 0 := by
  rw [periodicSolAINeg_def]
  linarith [periodicSolAIPos_pos (x := x) hm0 hm1 hs]

/-- `periodicSolAIPos` solves Eq. `(8)` at $\mu = 2/9$ for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem isPeriodicSmoothFieldEqSolution_periodicSolAIPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicSmoothFieldEqSolution (2 / 9) (periodicSolAIPos m s) := by
  have hk2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  obtain ⟨g', g'', hg1, hg2, hode⟩ := jacobiSn_cubicODE (k := √m) (by linarith)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1m : 1 + m ≠ 0 := by linarith
  have hsq1m : √(1 + m) ^ 2 = 1 + m := Real.sq_sqrt (by linarith)
  have hsq2m : √(2 * m / (1 + m)) ^ 2 = 2 * m / (1 + m) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hβ2 : 9 * periodicBetaAI m ^ 2 * (1 + √m ^ 2) = 1 := by
    rw [periodicBetaAI_def, hk2]
    field_simp [h1m]
    rw [hsq1m]
    ring
  have hβ3 : periodicBetaAI m ^ 2 * (2 * √m ^ 2) =
      ((1 / 3) * (s * √(2 * m / (1 + m)))) ^ 2 := by
    rw [periodicBetaAI_def, hk2]
    calc (1 / (3 * √(1 + m))) ^ 2 * (2 * m)
        = (2 * m / (1 + m)) / 9 := by
          field_simp [h1m]
          rw [hsq1m]
          ring
      _ = ((1 / 3) * (s * √(2 * m / (1 + m)))) ^ 2 := by
          calc (2 * m / (1 + m)) / 9
              = (1 * (2 * m / (1 + m))) / 9 := by ring
            _ = (s ^ 2 * √(2 * m / (1 + m)) ^ 2) / 9 := by rw [hs2, hsq2m]
            _ = ((1 / 3) * (s * √(2 * m / (1 + m)))) ^ 2 := by ring
  have hsol := isPeriodicSmoothFieldEqSolution_affine_of_cubicODE hg1 hg2 hode hβ2 hβ3
  convert hsol using 2 with x
  rw [periodicSolAIPos_def]
  ring

/-- `periodicSolAIPos` solves Eq. `(7)` at $\mu = 2/9$. -/
theorem isPeriodicFieldEqSolution_periodicSolAIPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicFieldEqSolution (2 / 9) (periodicSolAIPos m s) :=
  (isPeriodicSmoothFieldEqSolution_periodicSolAIPos hm0 hm1 hs).isPeriodicFieldEqSolution_of_nonneg
    fun _ ↦ (periodicSolAIPos_pos hm0 hm1 hs).le

/-- `periodicSolAINeg` solves Eq. `(7)` at $\mu = 2/9$. -/
theorem isPeriodicFieldEqSolution_periodicSolAINeg {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicFieldEqSolution (2 / 9) (periodicSolAINeg m s) :=
  (isPeriodicFieldEqSolution_periodicSolAIPos hm0 hm1 hs).neg

/-- `periodicSolAIPos` is periodic with period $4K(\sqrt{m})/\beta$. -/
theorem periodic_periodicSolAIPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Periodic (periodicSolAIPos m s) (4 * legendreK √m / periodicBetaAI m) := by
  have hk2 : √m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  have hβ : periodicBetaAI m ≠ 0 := by
    rw [periodicBetaAI_def]
    positivity
  intro x
  simp only [periodicSolAIPos_def]
  have harg : periodicBetaAI m * (x + 4 * legendreK √m / periodicBetaAI m) =
      periodicBetaAI m * x + 4 * legendreK √m := by
    field_simp [hβ]
  rw [harg, jacobiSn_periodic hk2 (periodicBetaAI m * x)]

/-- `periodicSolAINeg` is periodic with period $4K(\sqrt{m})/\beta$. -/
theorem periodic_periodicSolAINeg {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Periodic (periodicSolAINeg m s) (4 * legendreK √m / periodicBetaAI m) := by
  intro x
  simp only [periodicSolAINeg_def, periodic_periodicSolAIPos hm0 hm1 x]

private theorem tendsto_jacobiSn_comp_nhdsLT_one {u : ℝ → ℝ} {u₀ : ℝ}
    (hu : Filter.Tendsto u (nhdsWithin 1 (Set.Iio 1)) (nhds u₀)) :
    Filter.Tendsto (fun m ↦ jacobiSn √m (u m))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.tanh u₀)) := by
  have hsqrt : Filter.Tendsto Real.sqrt (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Filter.Tendsto Real.sqrt (nhds (1 : ℝ)) (nhds (1 : ℝ)) := by
        simpa [Real.sqrt_one] using Real.continuous_sqrt.tendsto 1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m (hm : m < 1)
      exact Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hm)
  have hsn0 := (tendsto_jacobiSn_nhdsLT_one u₀).comp hsqrt
  rw [Metric.tendsto_nhds] at hu hsn0 ⊢
  intro ε hε
  filter_upwards [hu (ε / 2) (half_pos hε), hsn0 (ε / 2) (half_pos hε)] with m hm1 hm2
  have hlip : dist (jacobiSn √m (u m)) (jacobiSn √m u₀) ≤ dist (u m) u₀ := by
    rw [Real.dist_eq, Real.dist_eq, jacobiSn_def, jacobiSn_def]
    have hsin : |Real.sin (jacobiAm √m (u m)) - Real.sin (jacobiAm √m u₀)| ≤
        |jacobiAm √m (u m) - jacobiAm √m u₀| := by
      have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt)
        (fun x _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x)
        (Set.mem_univ (jacobiAm √m u₀)) (Set.mem_univ (jacobiAm √m (u m)))
      simp only [Real.norm_eq_abs, one_mul] at hmv
      exact hmv
    calc |Real.sin (jacobiAm √m (u m)) - Real.sin (jacobiAm √m u₀)|
        ≤ |jacobiAm √m (u m) - jacobiAm √m u₀| := hsin
      _ ≤ |u m - u₀| := by
          simpa [Real.dist_eq] using (lipschitzWith_jacobiAm √m).dist_le_mul (u m) u₀
  calc dist (jacobiSn √m (u m)) (Real.tanh u₀)
      ≤ dist (jacobiSn √m (u m)) (jacobiSn √m u₀) + dist (jacobiSn √m u₀) (Real.tanh u₀) :=
        dist_triangle _ _ _
    _ ≤ dist (u m) u₀ + dist (jacobiSn √m u₀) (Real.tanh u₀) := by gcongr
    _ < ε / 2 + ε / 2 := add_lt_add hm1 hm2
    _ = ε := add_halves ε

/-- As $m \to 1^-$, `periodicSolAIPos` degenerates to the hyperbolic kink/antikink profile
$\frac{1}{3}(1 + s \tanh(x / (3\sqrt{2})))$ of Eq. `(11)`. -/
theorem tendsto_periodicSolAIPos_nhdsLT_one (s x : ℝ) :
    Filter.Tendsto (fun m ↦ periodicSolAIPos m s x)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 / 3) * (1 + s * Real.tanh (x / (3 * √2))))) := by
  have hamp : Filter.Tendsto (fun m : ℝ ↦ √(2 * m / (1 + m)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hcont : ContinuousAt (fun m : ℝ ↦ √(2 * m / (1 + m))) 1 :=
      Real.continuous_sqrt.continuousAt.comp
        ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.add continuousAt_id) (by norm_num))
    have h1 : Filter.Tendsto (fun m : ℝ ↦ √(2 * m / (1 + m))) (nhds 1) (nhds 1) := by
      convert hcont.tendsto using 2
      norm_num
    exact h1.mono_left nhdsWithin_le_nhds
  have harg : Filter.Tendsto (fun m : ℝ ↦ periodicBetaAI m * x)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (x / (3 * √2))) := by
    have hden : 3 * √(1 + (1 : ℝ)) ≠ 0 := by
      have : 0 < √(1 + (1 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
      positivity
    have hcont : ContinuousAt (fun m : ℝ ↦ periodicBetaAI m * x) 1 :=
      ((continuousAt_const.div (continuousAt_const.mul
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)))
        hden).mul continuousAt_const)
    have h1 : Filter.Tendsto (fun m : ℝ ↦ periodicBetaAI m * x) (nhds 1) (nhds (x / (3 * √2))) := by
      convert hcont.tendsto using 2
      simp only [periodicBetaAI_def, one_add_one_eq_two]
      ring
    exact h1.mono_left nhdsWithin_le_nhds
  have hsn := tendsto_jacobiSn_comp_nhdsLT_one harg
  simpa [periodicSolAIPos_def] using
    tendsto_const_nhds.mul (tendsto_const_nhds.add ((tendsto_const_nhds.mul hamp).mul hsn))

/-- As $m \to 1^-$, `periodicSolAINeg` degenerates to the negative hyperbolic kink/antikink
profile $-\frac{1}{3}(1 + s \tanh(x / (3\sqrt{2})))$ of Eq. `(12)`. -/
theorem tendsto_periodicSolAINeg_nhdsLT_one (s x : ℝ) :
    Filter.Tendsto (fun m ↦ periodicSolAINeg m s x)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-((1 / 3) * (1 + s * Real.tanh (x / (3 * √2)))))) := by
  simpa [periodicSolAINeg_def] using (tendsto_periodicSolAIPos_nhdsLT_one s x).neg

/-! ### Solution AII: Second Periodic Kink and Antikink Solutions (Eqs. (A5)–(A8)) -/

/-- Wavenumber $\beta = \frac{\sqrt{2}}{3\sqrt{2-m}}$ of Solutions AII and AIV (Eq. `(A6)`). -/
@[expose] def periodicBetaAII (m : ℝ) : ℝ :=
  √2 / (3 * √(2 - m))

theorem periodicBetaAII_def (m : ℝ) :
    periodicBetaAII m = √2 / (3 * √(2 - m)) := rfl

/-- Positive branch of Solution AII (Eq. `(A7)`), with sign parameter $s \in \{1, -1\}$. -/
@[expose] def periodicSolAIIPos (m s x : ℝ) : ℝ :=
  (1 / 3) * (1 + s * √(m ^ 2 / (2 - m)) *
    jacobiSn √m (periodicBetaAII m * x) / (1 + jacobiDn √m (periodicBetaAII m * x)))

theorem periodicSolAIIPos_def (m s x : ℝ) :
    periodicSolAIIPos m s x = (1 / 3) * (1 + s * √(m ^ 2 / (2 - m)) *
      jacobiSn √m (periodicBetaAII m * x) / (1 + jacobiDn √m (periodicBetaAII m * x))) := rfl

/-- Negative branch of Solution AII (Eq. `(A8)`), with sign parameter $s \in \{1, -1\}$. -/
@[expose] def periodicSolAIINeg (m s x : ℝ) : ℝ :=
  -periodicSolAIIPos m s x

theorem periodicSolAIINeg_def (m s x : ℝ) :
    periodicSolAIINeg m s x = -periodicSolAIIPos m s x := rfl

/-- Strict positivity $\phi > 0$ of `periodicSolAIIPos` for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicSolAIIPos_pos {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : 0 < periodicSolAIIPos m s x := by
  have hk2 : √m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdn : 0 < jacobiDn √m (periodicBetaAII m * x) := jacobiDn_pos hk2 _
  have hsn2 : jacobiSn √m (periodicBetaAII m * x) ^ 2 ≤ 1 := by
    nlinarith [jacobiSn_sq_add_jacobiCn_sq √m (periodicBetaAII m * x),
      sq_nonneg (jacobiCn √m (periodicBetaAII m * x))]
  have ha2 : √(m ^ 2 / (2 - m)) ^ 2 = m ^ 2 / (2 - m) :=
    Real.sq_sqrt (div_nonneg (sq_nonneg m) (by linarith))
  have ha2_lt : m ^ 2 / (2 - m) < 1 := by
    rw [div_lt_one (by linarith)]
    nlinarith
  have hq2 : (s * √(m ^ 2 / (2 - m)) * jacobiSn √m (periodicBetaAII m * x) /
      (1 + jacobiDn √m (periodicBetaAII m * x))) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    have hnum : (s * √(m ^ 2 / (2 - m)) * jacobiSn √m (periodicBetaAII m * x)) ^ 2 < 1 := by
      have hm2_nonneg : 0 ≤ m ^ 2 / (2 - m) := div_nonneg (sq_nonneg m) (by linarith)
      calc (s * √(m ^ 2 / (2 - m)) * jacobiSn √m (periodicBetaAII m * x)) ^ 2
          = s ^ 2 * √(m ^ 2 / (2 - m)) ^ 2 * jacobiSn √m (periodicBetaAII m * x) ^ 2 := by ring
        _ = (m ^ 2 / (2 - m)) * jacobiSn √m (periodicBetaAII m * x) ^ 2 := by rw [hs2, ha2, one_mul]
        _ ≤ (m ^ 2 / (2 - m)) * 1 := mul_le_mul_of_nonneg_left hsn2 hm2_nonneg
        _ < 1 := by linarith
    nlinarith
  rw [periodicSolAIIPos_def]
  nlinarith

/-- Strict negativity $\phi < 0$ of `periodicSolAIINeg` for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicSolAIINeg_neg {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : periodicSolAIINeg m s x < 0 := by
  rw [periodicSolAIINeg_def]
  linarith [periodicSolAIIPos_pos (x := x) hm0 hm1 hs]

/-- `periodicSolAIIPos` solves Eq. `(8)` at $\mu = 2/9$ for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem isPeriodicSmoothFieldEqSolution_periodicSolAIIPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicSmoothFieldEqSolution (2 / 9) (periodicSolAIIPos m s) := by
  have hk2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  obtain ⟨g', g'', hg1, hg2, hode⟩ := jacobiSn_div_one_add_dn_cubicODE (k := √m) (by linarith)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2m_pos : 0 < 2 - m := by linarith
  have hsq2m : √(2 - m) ^ 2 = 2 - m := Real.sq_sqrt (by linarith)
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqa : √(m ^ 2 / (2 - m)) ^ 2 = m ^ 2 / (2 - m) :=
    Real.sq_sqrt (div_nonneg (sq_nonneg m) (by linarith))
  have hβ2 : 9 * periodicBetaAII m ^ 2 * ((2 - √m ^ 2) / 2) = 1 := by
    rw [periodicBetaAII_def, hk2, div_pow, mul_pow, hsq2, hsq2m]
    field_simp [h2m_pos.ne']
    ring
  have hβ3 : periodicBetaAII m ^ 2 * (√m ^ 4 / 2) =
      ((1 / 3) * (s * √(m ^ 2 / (2 - m)))) ^ 2 := by
    have hk4 : √m ^ 4 = m ^ 2 := by
      calc √m ^ 4 = (√m ^ 2) ^ 2 := by ring
        _ = m ^ 2 := by rw [hk2]
    rw [periodicBetaAII_def, hk4, div_pow, mul_pow, hsq2, hsq2m, mul_pow, mul_pow, hs2, hsqa]
    field_simp [h2m_pos.ne']
  have hsol := isPeriodicSmoothFieldEqSolution_affine_of_cubicODE hg1 hg2 hode hβ2 hβ3
  have heq : periodicSolAIIPos m s =
      fun x ↦ 1 / 3 + ((1 / 3) * (s * √(m ^ 2 / (2 - m)))) *
        (jacobiSn √m (periodicBetaAII m * x) / (1 + jacobiDn √m (periodicBetaAII m * x))) := by
    ext x
    rw [periodicSolAIIPos_def]
    ring
  rwa [heq]

/-- `periodicSolAIIPos` solves Eq. `(7)` at $\mu = 2/9$. -/
theorem isPeriodicFieldEqSolution_periodicSolAIIPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicFieldEqSolution (2 / 9) (periodicSolAIIPos m s) :=
  (isPeriodicSmoothFieldEqSolution_periodicSolAIIPos hm0 hm1 hs).isPeriodicFieldEqSolution_of_nonneg
    fun _ ↦ (periodicSolAIIPos_pos hm0 hm1 hs).le

/-- `periodicSolAIINeg` solves Eq. `(7)` at $\mu = 2/9$. -/
theorem isPeriodicFieldEqSolution_periodicSolAIINeg {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicFieldEqSolution (2 / 9) (periodicSolAIINeg m s) :=
  (isPeriodicFieldEqSolution_periodicSolAIIPos hm0 hm1 hs).neg

/-- `periodicSolAIIPos` is periodic with period $4K(\sqrt{m})/\beta$. -/
theorem periodic_periodicSolAIIPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Periodic (periodicSolAIIPos m s) (4 * legendreK √m / periodicBetaAII m) := by
  have hk2 : √m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  have hβ : periodicBetaAII m ≠ 0 := by
    have h1 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    have h2 : 0 < √(2 - m) := Real.sqrt_pos.mpr (by linarith)
    rw [periodicBetaAII_def]
    positivity
  intro x
  simp only [periodicSolAIIPos_def]
  have harg : periodicBetaAII m * (x + 4 * legendreK √m / periodicBetaAII m) =
      periodicBetaAII m * x + 4 * legendreK √m := by field_simp [hβ]
  have hdn4 : jacobiDn √m (periodicBetaAII m * x + 4 * legendreK √m) =
      jacobiDn √m (periodicBetaAII m * x) := by
    have hsplit : periodicBetaAII m * x + 4 * legendreK √m =
        (periodicBetaAII m * x + 2 * legendreK √m) + 2 * legendreK √m := by ring
    rw [hsplit, jacobiDn_periodic hk2, jacobiDn_periodic hk2]
  rw [harg, jacobiSn_periodic hk2, hdn4]

/-- `periodicSolAIINeg` is periodic with period $4K(\sqrt{m})/\beta$. -/
theorem periodic_periodicSolAIINeg {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Periodic (periodicSolAIINeg m s) (4 * legendreK √m / periodicBetaAII m) := by
  intro x
  simp only [periodicSolAIINeg_def, periodic_periodicSolAIIPos hm0 hm1 x]

/-! ### Solution AIII: Periodic Pulse Solutions (Eqs. (A9)–(A11)) -/

/-- Positive branch of Solution AIII (Eq. `(A10)`), with sign parameter $s \in \{1, -1\}$. -/
@[expose] def periodicSolAIIIPos (m s x : ℝ) : ℝ :=
  (1 / 3) * (1 + s * √(2 * m / (1 + m)) *
    jacobiCn √m (periodicBetaAI m * x) / jacobiDn √m (periodicBetaAI m * x))

theorem periodicSolAIIIPos_def (m s x : ℝ) :
    periodicSolAIIIPos m s x = (1 / 3) * (1 + s * √(2 * m / (1 + m)) *
      jacobiCn √m (periodicBetaAI m * x) / jacobiDn √m (periodicBetaAI m * x)) := rfl

/-- Negative branch of Solution AIII (Eq. `(A11)`), with sign parameter $s \in \{1, -1\}$. -/
@[expose] def periodicSolAIIINeg (m s x : ℝ) : ℝ :=
  -periodicSolAIIIPos m s x

theorem periodicSolAIIINeg_def (m s x : ℝ) :
    periodicSolAIIINeg m s x = -periodicSolAIIIPos m s x := rfl

/-- Strict positivity $\phi > 0$ of `periodicSolAIIIPos` for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicSolAIIIPos_pos {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : 0 < periodicSolAIIIPos m s x := by
  have hk2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdn : 0 < jacobiDn √m (periodicBetaAI m * x) := jacobiDn_pos (by linarith) _
  have hcd2 :
      (jacobiCn √m (periodicBetaAI m * x) / jacobiDn √m (periodicBetaAI m * x)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hdn)]
    have hsc := jacobiSn_sq_add_jacobiCn_sq √m (periodicBetaAI m * x)
    have hsd := jacobiDn_sq_add_sq_mul_jacobiSn_sq (k := √m) (by linarith) (periodicBetaAI m * x)
    rw [hk2] at hsd
    nlinarith [sq_nonneg (jacobiSn √m (periodicBetaAI m * x))]
  have ha2 : √(2 * m / (1 + m)) ^ 2 = 2 * m / (1 + m) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have ha2_lt : 2 * m / (1 + m) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hq2 : (s * √(2 * m / (1 + m)) * jacobiCn √m (periodicBetaAI m * x) /
      jacobiDn √m (periodicBetaAI m * x)) ^ 2 < 1 := by
    calc (s * √(2 * m / (1 + m)) * jacobiCn √m (periodicBetaAI m * x) /
            jacobiDn √m (periodicBetaAI m * x)) ^ 2
        = s ^ 2 * √(2 * m / (1 + m)) ^ 2 *
            (jacobiCn √m (periodicBetaAI m * x) / jacobiDn √m (periodicBetaAI m * x)) ^ 2 := by
          ring
      _ = (2 * m / (1 + m)) *
            (jacobiCn √m (periodicBetaAI m * x) / jacobiDn √m (periodicBetaAI m * x)) ^ 2 := by
          rw [hs2, ha2, one_mul]
      _ ≤ (2 * m / (1 + m)) * 1 := mul_le_mul_of_nonneg_left hcd2 (by positivity)
      _ < 1 := by linarith
  rw [periodicSolAIIIPos_def]
  nlinarith

/-- Strict negativity $\phi < 0$ of `periodicSolAIIINeg` for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicSolAIIINeg_neg {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : periodicSolAIIINeg m s x < 0 := by
  rw [periodicSolAIIINeg_def]
  linarith [periodicSolAIIIPos_pos (x := x) hm0 hm1 hs]

/-- `periodicSolAIIIPos` solves Eq. `(8)` at $\mu = 2/9$ for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem isPeriodicSmoothFieldEqSolution_periodicSolAIIIPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicSmoothFieldEqSolution (2 / 9) (periodicSolAIIIPos m s) := by
  have hk2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  obtain ⟨g', g'', hg1, hg2, hode⟩ := jacobiCn_div_dn_cubicODE (k := √m) (by linarith)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1m : 1 + m ≠ 0 := by linarith
  have hsq1m : √(1 + m) ^ 2 = 1 + m := Real.sq_sqrt (by linarith)
  have hsq2m : √(2 * m / (1 + m)) ^ 2 = 2 * m / (1 + m) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hβ2 : 9 * periodicBetaAI m ^ 2 * (1 + √m ^ 2) = 1 := by
    rw [periodicBetaAI_def, hk2]
    field_simp [h1m]
    rw [hsq1m]
    ring
  have hβ3 : periodicBetaAI m ^ 2 * (2 * √m ^ 2) =
      ((1 / 3) * (s * √(2 * m / (1 + m)))) ^ 2 := by
    rw [periodicBetaAI_def, hk2]
    calc (1 / (3 * √(1 + m))) ^ 2 * (2 * m)
        = (2 * m / (1 + m)) / 9 := by
          field_simp [h1m]
          rw [hsq1m]
          ring
      _ = ((1 / 3) * (s * √(2 * m / (1 + m)))) ^ 2 := by
          calc (2 * m / (1 + m)) / 9
              = (1 * (2 * m / (1 + m))) / 9 := by ring
            _ = (s ^ 2 * √(2 * m / (1 + m)) ^ 2) / 9 := by rw [hs2, hsq2m]
            _ = ((1 / 3) * (s * √(2 * m / (1 + m)))) ^ 2 := by ring
  have hsol := isPeriodicSmoothFieldEqSolution_affine_of_cubicODE hg1 hg2 hode hβ2 hβ3
  convert hsol using 2 with x
  rw [periodicSolAIIIPos_def]
  ring

/-- `periodicSolAIIIPos` solves Eq. `(7)` at $\mu = 2/9$. -/
theorem isPeriodicFieldEqSolution_periodicSolAIIIPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicFieldEqSolution (2 / 9) (periodicSolAIIIPos m s) := by
  have h := isPeriodicSmoothFieldEqSolution_periodicSolAIIIPos hm0 hm1 hs
  exact h.isPeriodicFieldEqSolution_of_nonneg fun _ ↦ (periodicSolAIIIPos_pos hm0 hm1 hs).le

/-- `periodicSolAIIINeg` solves Eq. `(7)` at $\mu = 2/9$. -/
theorem isPeriodicFieldEqSolution_periodicSolAIIINeg {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicFieldEqSolution (2 / 9) (periodicSolAIIINeg m s) :=
  (isPeriodicFieldEqSolution_periodicSolAIIIPos hm0 hm1 hs).neg

/-- `periodicSolAIIIPos` is periodic with period $4K(\sqrt{m})/\beta$. -/
theorem periodic_periodicSolAIIIPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Periodic (periodicSolAIIIPos m s) (4 * legendreK √m / periodicBetaAI m) := by
  have hk2 : √m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  have hβ : periodicBetaAI m ≠ 0 := by rw [periodicBetaAI_def]; positivity
  intro x
  simp only [periodicSolAIIIPos_def]
  have harg : periodicBetaAI m * (x + 4 * legendreK √m / periodicBetaAI m) =
      periodicBetaAI m * x + 4 * legendreK √m := by field_simp [hβ]
  have hdn4 : jacobiDn √m (periodicBetaAI m * x + 4 * legendreK √m) =
      jacobiDn √m (periodicBetaAI m * x) := by
    have hsplit : periodicBetaAI m * x + 4 * legendreK √m =
        (periodicBetaAI m * x + 2 * legendreK √m) + 2 * legendreK √m := by ring
    rw [hsplit, jacobiDn_periodic hk2, jacobiDn_periodic hk2]
  rw [harg, jacobiCn_periodic hk2, hdn4]

/-- `periodicSolAIIINeg` is periodic with period $4K(\sqrt{m})/\beta$. -/
theorem periodic_periodicSolAIIINeg {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Periodic (periodicSolAIIINeg m s) (4 * legendreK √m / periodicBetaAI m) := by
  intro x
  simp only [periodicSolAIIINeg_def, periodic_periodicSolAIIIPos hm0 hm1 x]

/-- Counterexample showing that the misprinted wavenumber $\beta = \sqrt{1/(3(1+m))}$ on line 864
(in place of $\beta = 1/(3\sqrt{1+m})$ from Eq. `(A2)`) fails Eq. `(8)` at $m = 1/2, s = 1$. -/
theorem periodicSolAIII_line864_counterexample :
    let m : ℝ := 1 / 2
    let β : ℝ := √(1 / (3 * (1 + m)))
    ¬ IsPeriodicSmoothFieldEqSolution (2 / 9) (fun x ↦
      (1 / 3) * (1 + √(2 * m / (1 + m)) * jacobiCn √m (β * x) / jacobiDn √m (β * x))) := by
  intro m β hsol
  have hk2 : √m ^ 2 = m := Real.sq_sqrt (by norm_num [m])
  have hk : √m ^ 2 < 1 := by rw [hk2]; norm_num [m]
  obtain ⟨g', g'', hg1, hg2, hode⟩ := jacobiCn_div_dn_cubicODE hk
  set c : ℝ := (1 / 3) * √(2 * m / (1 + m))
  set ϕ : ℝ → ℝ := fun x ↦ (1 / 3) * (1 + √(2 * m / (1 + m)) *
    jacobiCn √m (β * x) / jacobiDn √m (β * x))
  have hϕ_eq : ∀ x : ℝ, ϕ x = 1 / 3 + c * (jacobiCn √m (β * x) / jacobiDn √m (β * x)) := by
    intro x; simp only [ϕ, c]; ring
  have hd1 : ∀ x : ℝ, HasDerivAt ϕ (c * (g' (β * x) * β)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β x := by simpa using (hasDerivAt_id x).const_mul β
    exact ((((hg1 (β * x)).comp x hlin).const_mul c).const_add (1 / 3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hϕ_eq)
  have hderiv : deriv ϕ = fun x ↦ c * (g' (β * x) * β) := by
    ext x; exact (hd1 x).deriv
  have hd2 : HasDerivAt (deriv ϕ) (c * (g'' (β * 0) * β * β)) 0 := by
    rw [hderiv]
    have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β 0 := by simpa using (hasDerivAt_id 0).const_mul β
    exact (((hg2 (β * 0)).comp 0 hlin).mul_const β).const_mul c
  have hval := (hsol 0).2.unique hd2
  have hg0 : jacobiCn √m (β * 0) / jacobiDn √m (β * 0) = 1 := by
    simp [jacobiCn_zero, jacobiDn_zero]
  have hode0 := hode 0
  rw [jacobiCn_zero, jacobiDn_zero] at hode0
  have hβ2 : β ^ 2 = 2 / 9 := by
    dsimp only [β, m]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hc2 : c ^ 2 = 2 / 27 := by
    dsimp only [c, m]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hϕ0 : ϕ 0 = 1 / 3 + c := by rw [hϕ_eq, hg0, mul_one]
  rw [hϕ0, periodicSmoothFieldEqRHS_def] at hval
  have hgpp : g'' (β * 0) = -(1 - m) := by
    rw [mul_zero, hode0]
    simp only [div_one, one_pow, mul_one, hk2]
    ring
  have hβ_eq : c * (g'' (β * 0) * β * β) = -(1 / 9) * c := by
    rw [hgpp]
    calc c * (-(1 - m) * β * β) = c * (-(1 - m) * β ^ 2) := by ring
      _ = -(1 / 9) * c := by rw [hβ2]; dsimp only [m]; ring
  have hrhs_eq : (1 / 3 + c) ^ 3 - (1 / 3 + c) ^ 2 + (2 / 9) * (1 / 3 + c) =
      c * (c ^ 2 - 1 / 9) := by ring
  rw [hrhs_eq, hc2, hβ_eq] at hval
  have hc_pos : 0 < c := by dsimp only [c, m]; positivity
  linarith

/-! ### Solution AIV: Second Periodic Pulse Solutions (Eqs. (A13)–(A16)) -/

/-- Positive branch of Solution AIV (Eq. `(A15)`), with sign parameter $s \in \{1, -1\}$. -/
@[expose] def periodicSolAIVPos (m s x : ℝ) : ℝ :=
  (1 / 3) * (1 + s * √(m ^ 2 / (2 - m)) *
    jacobiCn √m (periodicBetaAII m * x) /
      (√(1 - m) + jacobiDn √m (periodicBetaAII m * x)))

theorem periodicSolAIVPos_def (m s x : ℝ) :
    periodicSolAIVPos m s x = (1 / 3) * (1 + s * √(m ^ 2 / (2 - m)) *
      jacobiCn √m (periodicBetaAII m * x) /
        (√(1 - m) + jacobiDn √m (periodicBetaAII m * x))) := rfl

/-- Negative branch of Solution AIV (Eq. `(A16)`), with sign parameter $s \in \{1, -1\}$. -/
@[expose] def periodicSolAIVNeg (m s x : ℝ) : ℝ :=
  -periodicSolAIVPos m s x

theorem periodicSolAIVNeg_def (m s x : ℝ) :
    periodicSolAIVNeg m s x = -periodicSolAIVPos m s x := rfl

/-- Strict positivity $\phi > 0$ of `periodicSolAIVPos` for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicSolAIVPos_pos {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : 0 < periodicSolAIVPos m s x := by
  have hk2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hd : 0 < √(1 - m) := Real.sqrt_pos.mpr (by linarith)
  have hdn : 0 < jacobiDn √m (periodicBetaAII m * x) := jacobiDn_pos (by linarith) _
  have hsc := jacobiSn_sq_add_jacobiCn_sq √m (periodicBetaAII m * x)
  have hsd := jacobiDn_sq_add_sq_mul_jacobiSn_sq (k := √m) (by linarith) (periodicBetaAII m * x)
  rw [hk2] at hsd
  have hd2 : √(1 - m) ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
  have hmcn : m * jacobiCn √m (periodicBetaAII m * x) ^ 2 =
      jacobiDn √m (periodicBetaAII m * x) ^ 2 - √(1 - m) ^ 2 := by
    linear_combination m * hsc - hsd + hd2
  have ha2 : √(m ^ 2 / (2 - m)) ^ 2 = m ^ 2 / (2 - m) :=
    Real.sq_sqrt (div_nonneg (sq_nonneg m) (by linarith))
  have hq2 : (s * √(m ^ 2 / (2 - m)) * jacobiCn √m (periodicBetaAII m * x) /
      (√(1 - m) + jacobiDn √m (periodicBetaAII m * x))) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    have hnum_eq : (s * √(m ^ 2 / (2 - m)) * jacobiCn √m (periodicBetaAII m * x)) ^ 2 =
        (m / (2 - m)) * (jacobiDn √m (periodicBetaAII m * x) ^ 2 - √(1 - m) ^ 2) := by
      calc (s * √(m ^ 2 / (2 - m)) * jacobiCn √m (periodicBetaAII m * x)) ^ 2
          = s ^ 2 * √(m ^ 2 / (2 - m)) ^ 2 * jacobiCn √m (periodicBetaAII m * x) ^ 2 := by ring
        _ = (m / (2 - m)) * (m * jacobiCn √m (periodicBetaAII m * x) ^ 2) := by
            rw [hs2, ha2]; ring
        _ = (m / (2 - m)) * (jacobiDn √m (periodicBetaAII m * x) ^ 2 - √(1 - m) ^ 2) := by
            rw [hmcn]
    rw [hnum_eq]
    have hm_lt : m / (2 - m) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hdiff_nonneg : 0 ≤ jacobiDn √m (periodicBetaAII m * x) ^ 2 - √(1 - m) ^ 2 := by
      rw [← hmcn]; positivity
    nlinarith
  rw [periodicSolAIVPos_def]
  nlinarith

/-- Strict negativity $\phi < 0$ of `periodicSolAIVNeg` for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicSolAIVNeg_neg {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : periodicSolAIVNeg m s x < 0 := by
  rw [periodicSolAIVNeg_def]
  linarith [periodicSolAIVPos_pos (x := x) hm0 hm1 hs]

/-- `periodicSolAIVPos` solves Eq. `(8)` at $\mu = 2/9$ for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem isPeriodicSmoothFieldEqSolution_periodicSolAIVPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicSmoothFieldEqSolution (2 / 9) (periodicSolAIVPos m s) := by
  have hk2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  obtain ⟨g', g'', hg1, hg2, hode⟩ := jacobiCn_div_sqrt_add_dn_cubicODE (k := √m) (by linarith)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2m_pos : 0 < 2 - m := by linarith
  have hsq2m : √(2 - m) ^ 2 = 2 - m := Real.sq_sqrt (by linarith)
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqa : √(m ^ 2 / (2 - m)) ^ 2 = m ^ 2 / (2 - m) :=
    Real.sq_sqrt (div_nonneg (sq_nonneg m) (by linarith))
  have hβ2 : 9 * periodicBetaAII m ^ 2 * ((2 - √m ^ 2) / 2) = 1 := by
    rw [periodicBetaAII_def, hk2, div_pow, mul_pow, hsq2, hsq2m]
    field_simp [h2m_pos.ne']
    ring
  have hβ3 : periodicBetaAII m ^ 2 * (√m ^ 4 / 2) =
      ((1 / 3) * (s * √(m ^ 2 / (2 - m)))) ^ 2 := by
    have hk4 : √m ^ 4 = m ^ 2 := by
      calc √m ^ 4 = (√m ^ 2) ^ 2 := by ring
        _ = m ^ 2 := by rw [hk2]
    rw [periodicBetaAII_def, hk4, div_pow, mul_pow, hsq2, hsq2m, mul_pow, mul_pow, hs2, hsqa]
    field_simp [h2m_pos.ne']
  have hsol := isPeriodicSmoothFieldEqSolution_affine_of_cubicODE hg1 hg2 hode hβ2 hβ3
  have heq : periodicSolAIVPos m s =
      fun x ↦ 1 / 3 + ((1 / 3) * (s * √(m ^ 2 / (2 - m)))) *
        (jacobiCn √m (periodicBetaAII m * x) /
          (√(1 - √m ^ 2) + jacobiDn √m (periodicBetaAII m * x))) := by
    ext x
    rw [periodicSolAIVPos_def, hk2]
    ring
  rwa [heq]

/-- `periodicSolAIVPos` solves Eq. `(7)` at $\mu = 2/9$. -/
theorem isPeriodicFieldEqSolution_periodicSolAIVPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicFieldEqSolution (2 / 9) (periodicSolAIVPos m s) :=
  (isPeriodicSmoothFieldEqSolution_periodicSolAIVPos hm0 hm1 hs).isPeriodicFieldEqSolution_of_nonneg
    fun _ ↦ (periodicSolAIVPos_pos hm0 hm1 hs).le

/-- `periodicSolAIVNeg` solves Eq. `(7)` at $\mu = 2/9$. -/
theorem isPeriodicFieldEqSolution_periodicSolAIVNeg {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicFieldEqSolution (2 / 9) (periodicSolAIVNeg m s) :=
  (isPeriodicFieldEqSolution_periodicSolAIVPos hm0 hm1 hs).neg

/-- `periodicSolAIVPos` is periodic with period $4K(\sqrt{m})/\beta$. -/
theorem periodic_periodicSolAIVPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Periodic (periodicSolAIVPos m s) (4 * legendreK √m / periodicBetaAII m) := by
  have hk2 : √m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  have hβ : periodicBetaAII m ≠ 0 := by
    have h1 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    have h2 : 0 < √(2 - m) := Real.sqrt_pos.mpr (by linarith)
    rw [periodicBetaAII_def]
    positivity
  intro x
  simp only [periodicSolAIVPos_def]
  have harg : periodicBetaAII m * (x + 4 * legendreK √m / periodicBetaAII m) =
      periodicBetaAII m * x + 4 * legendreK √m := by field_simp [hβ]
  have hdn4 : jacobiDn √m (periodicBetaAII m * x + 4 * legendreK √m) =
      jacobiDn √m (periodicBetaAII m * x) := by
    have hsplit : periodicBetaAII m * x + 4 * legendreK √m =
        (periodicBetaAII m * x + 2 * legendreK √m) + 2 * legendreK √m := by ring
    rw [hsplit, jacobiDn_periodic hk2, jacobiDn_periodic hk2]
  rw [harg, jacobiCn_periodic hk2, hdn4]

/-- `periodicSolAIVNeg` is periodic with period $4K(\sqrt{m})/\beta$. -/
theorem periodic_periodicSolAIVNeg {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Periodic (periodicSolAIVNeg m s) (4 * legendreK √m / periodicBetaAII m) := by
  intro x
  simp only [periodicSolAIVNeg_def, periodic_periodicSolAIVPos hm0 hm1 x]


end Papers.arxiv_2507_19769
