module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang and Matthias Ehrhardt,
"A Generalized Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical
Systems with Applications", arXiv:2510.03420 (v1), https://arxiv.org/abs/2510.03420.
Original paper copyright (c) 2025 Manh Tuan Hoang and Matthias Ehrhardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_03420.Defs

/-!
# Generalized Second-Order Positivity-Preserving NSFD Method

This module formalizes the core generalized method in Section 3 of Manh Tuan Hoang and Matthias
Ehrhardt, *A Generalized Second-Order Positivity-Preserving Numerical Method for Non-Autonomous
Dynamical Systems with Applications* (`arXiv:2510.03420v1`); concrete denominator and weight
families (`\eqref{eq:14}`–`\eqref{eq:15a}`) and constant-denominator specializations
(`\eqref{eq:P1}`–`\eqref{eq:P2}`) are formalized in
`Papers.arxiv_2510_03420.DenominatorFamilies`:

1. **Generalized NSFD scheme and weight functions**: the positive time-state domain
   `Papers.arxiv_2510_03420.posTimeStateDomain`, step-size weight functions
   `Papers.arxiv_2510_03420.IsWeightFun`, the implicit scheme relation
   `Papers.arxiv_2510_03420.IsGenNSFDStep`, the explicit rational one-step update
   `Papers.arxiv_2510_03420.genNSFDStep` together with its cleared-denominator and increment
   identities, and the equivalence between implicit and explicit forms on the positive orthant.
2. **Unconditional positivity preservation**: single-step invariance of
   `interior (ODE.nonnegOrthant (Fin n))` (`genNSFDStep_mem_interior_nonnegOrthant`) and
   unconditional positivity preservation `isPositivityPreserving_genNSFDStep` for all step sizes
   `h > 0`.
3. **Second-order consistency, sharpness, and global convergence**: the step-size jet evaluations
   at `h = 0` (`genNSFDStep_zero`, `deriv_genNSFDStep_zero`, `iteratedDeriv_two_genNSFDStep_zero`),
   positivity preservation and third-order local truncation error `O(h^3)` without any nonvanishing
   right-hand side condition (`isPositivityPreserving_of_theorem2`,
   `genNSFDStep_local_error_isBigO`, `norm_genNSFDStep_local_error_isBigO`,
   `genNSFD_positivity_and_order_two_consistent`), a sharpness counterexample refuting `O(h^3)`
   local error when `φ 0 = 0` is omitted (`not_genNSFDStep_local_error_of_weight_nonzero_at_zero`),
   and global second-order convergence on compact time intervals `[0, T]` via a tube-staying
   discrete Grönwall estimate (`nsfdTrajectory_global_error_order_two` and
   `nsfdTrajectory_global_error_order_two_witness`).

## Main declarations

- `Papers.arxiv_2510_03420.posTimeStateDomain`, `Papers.arxiv_2510_03420.IsWeightFun`,
  `Papers.arxiv_2510_03420.IsGenNSFDStep`, `Papers.arxiv_2510_03420.genNSFDStep`,
  `Papers.arxiv_2510_03420.genNSFDStep_apply_eq_cleared`,
  `Papers.arxiv_2510_03420.genNSFDStep_apply_eq_add`,
  `Papers.arxiv_2510_03420.isGenNSFDStep_iff_eq`.
- `Papers.arxiv_2510_03420.genNSFDStep_mem_interior_nonnegOrthant`,
  `Papers.arxiv_2510_03420.isPositivityPreserving_genNSFDStep`.
- `Papers.arxiv_2510_03420.genNSFDStep_zero`,
  `Papers.arxiv_2510_03420.deriv_genNSFDStep_zero`,
  `Papers.arxiv_2510_03420.iteratedDeriv_two_genNSFDStep_zero`,
  `Papers.arxiv_2510_03420.isPositivityPreserving_of_theorem2`,
  `Papers.arxiv_2510_03420.genNSFDStep_local_error_isBigO`,
  `Papers.arxiv_2510_03420.norm_genNSFDStep_local_error_isBigO`,
  `Papers.arxiv_2510_03420.genNSFD_positivity_and_order_two_consistent`,
  `Papers.arxiv_2510_03420.not_genNSFDStep_local_error_of_weight_nonzero_at_zero`,
  `Papers.arxiv_2510_03420.nsfdTrajectory_global_error_order_two`,
  `Papers.arxiv_2510_03420.nsfdTrajectory_global_error_order_two_witness`.

## Source correspondence

- Source preprint: `arXiv:2510.03420v1`, Section 3:
  - `\eqref{eq:NSFD}`, `\eqref{Parameter1}`, `\eqref{eq:NSFDa}`: `posTimeStateDomain`,
    `IsWeightFun`, `IsGenNSFDStep`, `genNSFDStep`, `genNSFDStep_apply_eq_cleared`,
    `genNSFDStep_apply_eq_add`, `isGenNSFDStep_iff_eq`.
  - `\label{Theorem1}`: `genNSFDStep_mem_interior_nonnegOrthant`,
    `isPositivityPreserving_genNSFDStep`.
  - `\eqref{eq:10}`–`\eqref{eq:13}`, `\label{Theorem2}`: `genNSFDStep_zero`,
    `deriv_genNSFDStep_zero`, `iteratedDeriv_two_genNSFDStep_zero`,
    `isPositivityPreserving_of_theorem2`, `genNSFDStep_local_error_isBigO`,
    `norm_genNSFDStep_local_error_isBigO`, `genNSFD_positivity_and_order_two_consistent`,
    `nsfdTrajectory_global_error_order_two`.

## Formalization notes

- In `\eqref{eq:NSFDa}` (`arXiv:2510.03420v1`, p. 6, line 410), multiplying the numerator and
  denominator of the first fraction by $y_i^k$ yields denominator
  $y_i^k + \phi_i y_i^k g_i(t^k, y^k) + \phi_i \varphi_i B_i(t^k, y^k)$, whereas the second
  displayed fraction prints $1 + \phi_i y_i^k g_i(t^k, y^k) + \phi_i \varphi_i B_i(t^k, y^k)$
  (omitting the factor $y_i^k$ on the leading term $1$). The first fraction of `\eqref{eq:NSFDa}`
  and the increment representation on line 439 match `\eqref{eq:NSFD}` identically; the exact
  cleared-denominator identity is proved in `genNSFDStep_apply_eq_cleared`.
- In `\eqref{Parameter1}` (`arXiv:2510.03420v1`, p. 6), the weight-function conditions list
  $\varphi_i(\Delta t) > 0$ for $\Delta t > 0$ and $\varphi_i'(0) = \kappa_i > 0$, leaving
  $\varphi_i(0) = 0$ tacit (although every weight function used in Section 4, namely $\Delta t$
  and $1 - e^{-\tau \Delta t}$, vanishes at $0$). Without $\varphi_i(0) = 0$, the first-derivative
  identity in `\eqref{eq:11}` acquires an extra $\varphi_i(0)(A_i - B_i)$ term and the local
  truncation error ceases to be $\mathcal{O}(\Delta t^3)$, as demonstrated on $y_1' = y_1$ with
  $\varphi(\Delta t) = 1 + \Delta t$ in `not_genNSFDStep_local_error_of_weight_nonzero_at_zero`.
  Accordingly, `IsWeightFun` includes `φ 0 = 0` explicitly.
- Denominator and weight families (`expDenom`, `polyDenom`, `ratDenom`, `cubicRatDenom`,
  `idWeight`, `expWeight`) and constant-denominator specializations (`ofLinearLowerBound_*`)
  are split into `Papers.arxiv_2510_03420.DenominatorFamilies`.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Asymptotics ContDiff Topology

namespace Papers.arxiv_2510_03420

/-! ## 1. Positive Time-State Domain, Weight Functions, and Generalized NSFD Step -/

section SchemeDefs

/-- The positive time-state domain `[0, ∞) × interior (ODE.nonnegOrthant (Fin n))` on which
production–destruction rates, denominator functions, and nonnegative decompositions are defined. -/
def posTimeStateDomain (n : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {p | 0 ≤ p.1 ∧ p.2 ∈ interior (ODE.nonnegOrthant (Fin n))}

/-- Defining equality for `Papers.arxiv_2510_03420.posTimeStateDomain`. -/
theorem posTimeStateDomain_def (n : ℕ) :
    posTimeStateDomain n = {p | 0 ≤ p.1 ∧ p.2 ∈ interior (ODE.nonnegOrthant (Fin n))} := rfl

@[simp, grind =]
theorem mem_posTimeStateDomain_iff {n : ℕ} {p : ℝ × EuclideanSpace ℝ (Fin n)} :
    p ∈ posTimeStateDomain n ↔ 0 ≤ p.1 ∧ p.2 ∈ interior (ODE.nonnegOrthant (Fin n)) := Iff.rfl

/-- A scalar function `φ : ℝ → ℝ` is a **step-size weight function** with slope parameter `κ` if
`φ h > 0` for all `h > 0`, `φ 0 = 0`, `HasDerivAt φ κ 0`, and `0 < κ`. -/
def IsWeightFun (φ : ℝ → ℝ) (κ : ℝ) : Prop :=
  (∀ h > 0, 0 < φ h) ∧ φ 0 = 0 ∧ HasDerivAt φ κ 0 ∧ 0 < κ

/-- Defining equality for `Papers.arxiv_2510_03420.IsWeightFun`. -/
theorem isWeightFun_def (φ : ℝ → ℝ) (κ : ℝ) :
    IsWeightFun φ κ = ((∀ h > 0, 0 < φ h) ∧ φ 0 = 0 ∧ HasDerivAt φ κ 0 ∧ 0 < κ) := rfl

@[simp, grind =]
theorem isWeightFun_iff {φ : ℝ → ℝ} {κ : ℝ} :
    IsWeightFun φ κ ↔ (∀ h > 0, 0 < φ h) ∧ φ 0 = 0 ∧ HasDerivAt φ κ 0 ∧ 0 < κ := Iff.rfl

/-- Strict positivity `0 < φ h` of a weight function for `h > 0`. -/
theorem IsWeightFun.pos {φ : ℝ → ℝ} {κ : ℝ} (hφ : IsWeightFun φ κ) {h : ℝ} (hh : 0 < h) :
    0 < φ h := hφ.1 h hh

/-- Vanishing `φ 0 = 0` of a weight function at zero step size. -/
theorem IsWeightFun.apply_zero {φ : ℝ → ℝ} {κ : ℝ} (hφ : IsWeightFun φ κ) : φ 0 = 0 := hφ.2.1

/-- `HasDerivAt` certificate `HasDerivAt φ κ 0` of a weight function at `h = 0`. -/
theorem IsWeightFun.hasDerivAt_zero {φ : ℝ → ℝ} {κ : ℝ} (hφ : IsWeightFun φ κ) :
    HasDerivAt φ κ 0 := hφ.2.2.1

/-- Evaluation `deriv φ 0 = κ` of the derivative of a weight function at `h = 0`. -/
theorem IsWeightFun.deriv_zero {φ : ℝ → ℝ} {κ : ℝ} (hφ : IsWeightFun φ κ) :
    deriv φ 0 = κ := hφ.2.2.1.deriv

/-- Strict positivity `0 < κ` of the slope parameter of a weight function. -/
theorem IsWeightFun.kappa_pos {φ : ℝ → ℝ} {κ : ℝ} (hφ : IsWeightFun φ κ) : 0 < κ := hφ.2.2.2

/-- Implicit one-step relation `(yNext_i - y_i) / ϕ_i(h, t, y) = f_i(t, y) - yNext_i * g_i(t, y) +
φ_i(h) * (A_i(t, y) - (yNext_i / y_i) * B_i(t, y))` of the generalized second-order NSFD method
for a production–destruction system `S`. -/
def IsGenNSFDStep {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (φ : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i, (yNext i - y i) / ϕ i h t y =
    S.f i t y - yNext i * S.g i t y + φ i h * (A i t y - (yNext i / y i) * B i t y)

/-- Defining equality for `Papers.arxiv_2510_03420.IsGenNSFDStep`. -/
theorem isGenNSFDStep_def {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (φ : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) :
    IsGenNSFDStep S ϕ φ A B h t y yNext = (∀ i, (yNext i - y i) / ϕ i h t y =
      S.f i t y - yNext i * S.g i t y + φ i h * (A i t y - (yNext i / y i) * B i t y)) := rfl

@[simp, grind =]
theorem isGenNSFDStep_iff {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : Fin n → ℝ → ℝ}
    {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {h t : ℝ}
    {y yNext : EuclideanSpace ℝ (Fin n)} :
    IsGenNSFDStep S ϕ φ A B h t y yNext ↔ ∀ i, (yNext i - y i) / ϕ i h t y =
      S.f i t y - yNext i * S.g i t y + φ i h * (A i t y - (yNext i / y i) * B i t y) := Iff.rfl

/-- Explicit rational one-step update map of the generalized second-order NSFD method:
`yNext_i = (y_i + ϕ_i * f_i + ϕ_i * φ_i * A_i) / (1 + ϕ_i * g_i + ϕ_i * φ_i * B_i / y_i)`. -/
noncomputable def genNSFDStep {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (φ : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (h t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (y i + ϕ i h t y * S.f i t y + ϕ i h t y * φ i h * A i t y) /
    (1 + ϕ i h t y * S.g i t y + ϕ i h t y * φ i h * B i t y / y i)

/-- Defining equality for `Papers.arxiv_2510_03420.genNSFDStep`. -/
theorem genNSFDStep_def {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (φ : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    genNSFDStep S ϕ φ A B h t y = WithLp.toLp 2 fun i ↦
      (y i + ϕ i h t y * S.f i t y + ϕ i h t y * φ i h * A i t y) /
        (1 + ϕ i h t y * S.g i t y + ϕ i h t y * φ i h * B i t y / y i) := rfl

@[simp, grind =]
theorem genNSFDStep_apply {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (φ : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (h t : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    genNSFDStep S ϕ φ A B h t y i =
      (y i + ϕ i h t y * S.f i t y + ϕ i h t y * φ i h * A i t y) /
        (1 + ϕ i h t y * S.g i t y + ϕ i h t y * φ i h * B i t y / y i) := rfl

/-- Cleared-denominator representation of `genNSFDStep` obtained by multiplying numerator and
denominator by `y i` when `y i ≠ 0`. -/
theorem genNSFDStep_apply_eq_cleared {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (φ : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (h t : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hyi : y i ≠ 0) :
    genNSFDStep S ϕ φ A B h t y i =
      ((y i) ^ 2 + ϕ i h t y * y i * S.f i t y + ϕ i h t y * φ i h * y i * A i t y) /
        (y i + ϕ i h t y * y i * S.g i t y + ϕ i h t y * φ i h * B i t y) := by
  rw [genNSFDStep_apply, ← mul_div_mul_left _ _ hyi]
  congr 1
  · ring
  · calc y i * (1 + ϕ i h t y * S.g i t y + ϕ i h t y * φ i h * B i t y / y i)
      _ = y i + ϕ i h t y * y i * S.g i t y + y i * (ϕ i h t y * φ i h * B i t y / y i) := by ring
      _ = y i + ϕ i h t y * y i * S.g i t y + ϕ i h t y * φ i h * B i t y := by
            rw [mul_div_cancel₀ _ hyi]

/-- Increment representation of `genNSFDStep` expressing `yNext_i` as `y_i` plus a rational step
increment in terms of `S.rhs t y i` and `A_i(t, y) - B_i(t, y)`. -/
theorem genNSFDStep_apply_eq_add {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (φ : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (h t : ℝ) {y : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} (hyi : y i ≠ 0)
    (hden : 1 + ϕ i h t y * S.g i t y + ϕ i h t y * φ i h * B i t y / y i ≠ 0) :
    genNSFDStep S ϕ φ A B h t y i =
      y i + (ϕ i h t y * S.rhs t y i + ϕ i h t y * φ i h * (A i t y - B i t y)) /
        (1 + ϕ i h t y * S.g i t y + ϕ i h t y * φ i h * B i t y / y i) := by
  rw [genNSFDStep_apply, ProductionDestructionSystem.rhs_apply, add_div' _ _ _ hden]
  congr 1
  have hcancel : y i * (ϕ i h t y * φ i h * B i t y / y i) = ϕ i h t y * φ i h * B i t y :=
    mul_div_cancel₀ _ hyi
  linear_combination -hcancel

private theorem genNSFDStep_denom_pos {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : Fin n → ℝ → ℝ}
    {B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {h t : ℝ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hϕ : IsDenominatorFun (ϕ i)) (hφ : 0 < φ i h) (hB : 0 ≤ B i t y)
    (hh : 0 < h) (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    0 < 1 + ϕ i h t y * S.g i t y + ϕ i h t y * φ i h * B i t y / y i := by
  have hyi : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
  have hϕ_pos : 0 < ϕ i h t y := hϕ.pos hh ht hy
  have hg_nonneg : 0 ≤ S.g i t y := S.g_nonneg i t ht y hy
  positivity

/-- Equivalence between the implicit generalized NSFD relation `IsGenNSFDStep` and the explicit
one-step map `genNSFDStep` for `h > 0`, `t ≥ 0`, and `y ∈ interior (ODE.nonnegOrthant (Fin n))`. -/
theorem isGenNSFDStep_iff_eq {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : Fin n → ℝ → ℝ}
    {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {h t : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i)) (hφ : ∀ i, ∀ h > 0, 0 < φ i h)
    (hB : ∀ i, 0 ≤ B i t y)
    (hh : 0 < h) (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    IsGenNSFDStep S ϕ φ A B h t y yNext ↔ yNext = genNSFDStep S ϕ φ A B h t y := by
  rw [isGenNSFDStep_iff, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  have hϕ_ne : ϕ i h t y ≠ 0 := ((hϕ i).pos hh ht hy).ne'
  have hden_ne : 1 + ϕ i h t y * S.g i t y + ϕ i h t y * φ i h * B i t y / y i ≠ 0 :=
    (genNSFDStep_denom_pos (hϕ i) (hφ i h hh) (hB i) hh ht hy).ne'
  rw [genNSFDStep_apply, div_eq_iff hϕ_ne, eq_div_iff hden_ne]
  have hrearrange :
      ϕ i h t y * (φ i h * (yNext i / y i * B i t y)) =
        yNext i * (ϕ i h t y * φ i h * B i t y / y i) := by
    calc ϕ i h t y * (φ i h * (yNext i / y i * B i t y))
      _ = yNext i * (ϕ i h t y * φ i h * B i t y) / y i := by ring
      _ = yNext i * (ϕ i h t y * φ i h * B i t y / y i) := mul_div_assoc _ _ _
  constructor <;> intro heq <;> linear_combination heq + hrearrange

end SchemeDefs

/-! ## 2. Unconditional Positivity Preservation -/

section Positivity

/-- **Single-step positive invariance of `genNSFDStep`**: when each `ϕ i` is a denominator
function, each `φ i h` is strictly positive for `h > 0`, and `0 ≤ A i t y`, `0 ≤ B i t y`, the
explicit update `genNSFDStep S ϕ φ A B h t y` lies in `interior (ODE.nonnegOrthant (Fin n))`
whenever `h > 0`, `t ≥ 0`, and `y ∈ interior (ODE.nonnegOrthant (Fin n))`. -/
theorem genNSFDStep_mem_interior_nonnegOrthant {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : Fin n → ℝ → ℝ}
    {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {h t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i)) (hφ : ∀ i, ∀ h > 0, 0 < φ i h)
    (hA : ∀ i, 0 ≤ A i t y) (hB : ∀ i, 0 ≤ B i t y)
    (hh : 0 < h) (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    genNSFDStep S ϕ φ A B h t y ∈ interior (ODE.nonnegOrthant (Fin n)) := by
  rw [mem_interior_nonnegOrthant_iff]
  intro i
  rw [genNSFDStep_apply]
  have hyi : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
  have hϕ_pos : 0 < ϕ i h t y := (hϕ i).pos hh ht hy
  have hφ_pos : 0 < φ i h := hφ i h hh
  have hf_nonneg : 0 ≤ S.f i t y := S.f_nonneg i t ht y hy
  have hAi : 0 ≤ A i t y := hA i
  exact div_pos (by positivity) (genNSFDStep_denom_pos (hϕ i) hφ_pos (hB i) hh ht hy)

/-- **Unconditional positivity preservation of the generalized NSFD method**: if `A i` and `B i`
are nonnegative on `[0, ∞) × interior (ODE.nonnegOrthant (Fin n))`, each `ϕ i` is a denominator
function, and each `φ i` is positive for `h > 0`, then `genNSFDStep S ϕ φ A B` preserves
positivity for all step sizes `h > 0`. -/
theorem isPositivityPreserving_genNSFDStep {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : Fin n → ℝ → ℝ}
    {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i)) (hφ : ∀ i, ∀ h > 0, 0 < φ i h)
    (hAB : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      0 ≤ A i t y ∧ 0 ≤ B i t y) :
    IsPositivityPreserving (genNSFDStep S ϕ φ A B) :=
  isPositivityPreserving_of_step_mem fun _ hh t ht y hy ↦
    genNSFDStep_mem_interior_nonnegOrthant hϕ hφ
      (fun i ↦ (hAB i t ht y hy).1) (fun i ↦ (hAB i t ht y hy).2) hh ht hy

end Positivity

/-! ## 3. Jet Evaluations, Second-Order Consistency, Sharpness, and Global Convergence -/

section ConsistencyAndConvergence

private theorem eventually_differentiableAt_of_contDiffAt_two {ψ : ℝ → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ 0) :
    ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ ψ x := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hψ.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
  exact ((hu_cd.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
    (by norm_num)

private theorem iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply]
  rfl

private theorem deriv_and_iteratedDeriv_two_mul_zero {u v : ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    deriv (fun h ↦ u h * v h) 0 = 0 ∧
      iteratedDeriv 2 (fun h ↦ u h * v h) 0 = 2 * deriv u 0 * deriv v 0 := by
  have hu_d0 : DifferentiableAt ℝ u 0 := hu.differentiableAt (by norm_num)
  have hv_d0 : DifferentiableAt ℝ v 0 := hv.differentiableAt (by norm_num)
  have hu'_d0 : DifferentiableAt ℝ (deriv u) 0 :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv'_d0 : DifferentiableAt ℝ (deriv v) 0 :=
    (hv.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hderiv_ev : ∀ᶠ x in 𝓝 0,
      HasDerivAt (fun h ↦ u h * v h) (deriv u x * v x + u x * deriv v x) x := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt_two hu,
      eventually_differentiableAt_of_contDiffAt_two hv] with x hux hvx
    exact hux.hasDerivAt.mul hvx.hasDerivAt
  refine ⟨by rw [hderiv_ev.self_of_nhds.deriv, hu0, hv0]; ring, ?_⟩
  have hd_eq : deriv (fun h ↦ u h * v h) =ᶠ[𝓝 0] fun x ↦ deriv u x * v x + u x * deriv v x :=
    hderiv_ev.mono fun _ hx ↦ hx.deriv
  rw [iteratedDeriv_two_eq_deriv_deriv, hd_eq.deriv_eq]
  have hd2 : HasDerivAt (fun x ↦ deriv u x * v x + u x * deriv v x) _ 0 :=
    (hu'_d0.hasDerivAt.mul hv_d0.hasDerivAt).add (hu_d0.hasDerivAt.mul hv'_d0.hasDerivAt)
  rw [hd2.deriv, hu0, hv0]
  ring

private theorem deriv_and_iteratedDeriv_two_div_zero {N D : ℝ → ℝ}
    (hN : ContDiffAt ℝ 2 N 0) (hD : ContDiffAt ℝ 2 D 0) (hN0 : N 0 = 0) (hD0 : D 0 = 1) :
    deriv (fun h ↦ N h / D h) 0 = deriv N 0 ∧
      iteratedDeriv 2 (fun h ↦ N h / D h) 0 =
        iteratedDeriv 2 N 0 - 2 * deriv N 0 * deriv D 0 := by
  have hN_d0 : DifferentiableAt ℝ N 0 := hN.differentiableAt (by norm_num)
  have hD_d0 : DifferentiableAt ℝ D 0 := hD.differentiableAt (by norm_num)
  have hN'_d0 : DifferentiableAt ℝ (deriv N) 0 :=
    (hN.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD'_d0 : DifferentiableAt ℝ (deriv D) 0 :=
    (hD.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD_ne : ∀ᶠ x in 𝓝 0, D x ≠ 0 :=
    hD_d0.continuousAt.eventually_ne (hD0.symm ▸ one_ne_zero)
  have hderiv_ev : ∀ᶠ x in 𝓝 0,
      HasDerivAt (fun h ↦ N h / D h) ((deriv N x * D x - N x * deriv D x) / (D x) ^ 2) x := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt_two hN,
      eventually_differentiableAt_of_contDiffAt_two hD, hD_ne] with x hNx hDx hDx_ne
    exact hNx.hasDerivAt.div hDx.hasDerivAt hDx_ne
  refine ⟨by rw [hderiv_ev.self_of_nhds.deriv, hN0, hD0]; ring, ?_⟩
  have hd_eq : deriv (fun h ↦ N h / D h) =ᶠ[𝓝 0]
      fun x ↦ (deriv N x * D x - N x * deriv D x) / (D x) ^ 2 :=
    hderiv_ev.mono fun _ hx ↦ hx.deriv
  rw [iteratedDeriv_two_eq_deriv_deriv, hd_eq.deriv_eq]
  have hnum_d0 : HasDerivAt (fun x ↦ deriv N x * D x - N x * deriv D x) _ 0 :=
    (hN'_d0.hasDerivAt.mul hD_d0.hasDerivAt).sub (hN_d0.hasDerivAt.mul hD'_d0.hasDerivAt)
  have hquot_d0 : HasDerivAt (fun x ↦ (deriv N x * D x - N x * deriv D x) / (D x) ^ 2) _ 0 :=
    hnum_d0.div (hD_d0.hasDerivAt.pow 2) (by rw [hD0]; norm_num)
  rw [hquot_d0.deriv, hN0, hD0, ← iteratedDeriv_two_eq_deriv_deriv]
  ring

/-- **Zeroth jet identity at `h = 0`**: `genNSFDStep` reproduces `y i` at zero step size. -/
theorem genNSFDStep_zero {n : ℕ} (S : ProductionDestructionSystem n)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (φ : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hϕ : IsDenominatorFun (ϕ i)) (hϕ_cd : ContDiffAt ℝ 2 (fun h ↦ ϕ i h t y) 0)
    (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    genNSFDStep S ϕ φ A B 0 t y i = y i := by
  rw [genNSFDStep_apply, hϕ.apply_zero ht hy hϕ_cd]
  ring

/-- **First-derivative jet identity at `h = 0`**: the step-size derivative of `genNSFDStep` at
`h = 0` equals the right-hand side `S.rhs t y i`. -/
theorem deriv_genNSFDStep_zero {n : ℕ} (S : ProductionDestructionSystem n)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ}
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hϕ : IsDenominatorFun (ϕ i)) (hϕ_cd : ContDiffAt ℝ 2 (fun h ↦ ϕ i h t y) 0)
    (hφ : IsWeightFun (φ i) (κ i))
    (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    deriv (fun h ↦ genNSFDStep S ϕ φ A B h t y i) 0 = S.rhs t y i := by
  have hyi : y i ≠ 0 := (mem_interior_nonnegOrthant_iff.mp hy i).ne'
  have hϕ0 : ϕ i 0 t y = 0 := hϕ.apply_zero ht hy hϕ_cd
  have hϕ_d0 : HasDerivAt (fun h ↦ ϕ i h t y) 1 0 := hϕ.hasDerivAt_zero ht hy hϕ_cd
  have hprod_d0 : HasDerivAt (fun h ↦ ϕ i h t y * φ i h) 0 0 := by
    convert hϕ_d0.mul hφ.hasDerivAt_zero using 1
    rw [hϕ0, hφ.apply_zero]; ring
  let N : ℝ → ℝ := fun h ↦
    ϕ i h t y * S.rhs t y i + ϕ i h t y * φ i h * (A i t y - B i t y)
  let D : ℝ → ℝ := fun h ↦
    1 + ϕ i h t y * S.g i t y + ϕ i h t y * φ i h * B i t y / y i
  have hN_d0 : HasDerivAt N (S.rhs t y i) 0 := by
    convert (hϕ_d0.mul_const _).add (hprod_d0.mul_const _) using 1; ring
  have hD_d0 : HasDerivAt D (S.g i t y) 0 := by
    convert ((hϕ_d0.mul_const _).const_add 1).add ((hprod_d0.mul_const _).div_const _) using 1
    ring
  have hN0 : N 0 = 0 := by simp [N, hϕ0]
  have hD0 : D 0 = 1 := by simp [D, hϕ0]
  have heq : (fun h ↦ genNSFDStep S ϕ φ A B h t y i) =ᶠ[𝓝 0] fun h ↦ y i + N h / D h := by
    filter_upwards [hD_d0.continuousAt.eventually_ne (hD0.symm ▸ one_ne_zero)] with h hh
    exact genNSFDStep_apply_eq_add S ϕ φ A B h t hyi hh
  rw [heq.deriv_eq]
  have hquot : HasDerivAt (fun h ↦ y i + N h / D h) (S.rhs t y i) 0 := by
    convert (hN_d0.div hD_d0 (hD0.symm ▸ one_ne_zero)).const_add (y i) using 1
    rw [hN0, hD0]; ring
  exact hquot.deriv

/-- **Second-derivative jet identity at `h = 0`**: evaluation of the second step-size derivative
of `genNSFDStep` at `h = 0` in terms of `iteratedDeriv 2 (fun h ↦ ϕ i h t y) 0 - 2 * S.g i t y`
and `2 * κ i * (A i t y - B i t y)`. -/
theorem iteratedDeriv_two_genNSFDStep_zero {n : ℕ} (S : ProductionDestructionSystem n)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ}
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hϕ : IsDenominatorFun (ϕ i)) (hϕ_cd : ContDiffAt ℝ 2 (fun h ↦ ϕ i h t y) 0)
    (hφ : IsWeightFun (φ i) (κ i)) (hφ_cd : ContDiffAt ℝ 2 (φ i) 0)
    (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    iteratedDeriv 2 (fun h ↦ genNSFDStep S ϕ φ A B h t y i) 0 =
      S.rhs t y i * (iteratedDeriv 2 (fun h ↦ ϕ i h t y) 0 - 2 * S.g i t y) +
        2 * κ i * (A i t y - B i t y) := by
  have hyi : y i ≠ 0 := (mem_interior_nonnegOrthant_iff.mp hy i).ne'
  have hϕ0 : ϕ i 0 t y = 0 := hϕ.apply_zero ht hy hϕ_cd
  have hϕ1 : deriv (fun h ↦ ϕ i h t y) 0 = 1 := hϕ.deriv_zero ht hy hϕ_cd
  obtain ⟨hprod1, hprod2⟩ :=
    deriv_and_iteratedDeriv_two_mul_zero hϕ_cd hφ_cd hϕ0 hφ.apply_zero
  rw [hϕ1, hφ.deriv_zero, mul_one] at hprod2
  let ψ : ℝ → ℝ := fun h ↦ ϕ i h t y * φ i h
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 := hϕ_cd.mul hφ_cd
  let N : ℝ → ℝ := fun h ↦ ϕ i h t y * S.rhs t y i + ψ h * (A i t y - B i t y)
  let D : ℝ → ℝ := fun h ↦ 1 + ϕ i h t y * S.g i t y + ψ h * B i t y / y i
  have hN_cd : ContDiffAt ℝ 2 N 0 :=
    (hϕ_cd.mul contDiffAt_const).add (hψ_cd.mul contDiffAt_const)
  have hD_cd : ContDiffAt ℝ 2 D 0 :=
    (contDiffAt_const.add (hϕ_cd.mul contDiffAt_const)).add
      ((hψ_cd.mul contDiffAt_const).div_const _)
  have hN0 : N 0 = 0 := by simp [N, ψ, hϕ0]
  have hD0 : D 0 = 1 := by simp [D, ψ, hϕ0]
  have hϕ_d0 : DifferentiableAt ℝ (fun h ↦ ϕ i h t y) 0 := hϕ_cd.differentiableAt (by norm_num)
  have hψ_d0 : DifferentiableAt ℝ ψ 0 := hψ_cd.differentiableAt (by norm_num)
  have hdN0 : deriv N 0 = S.rhs t y i := by
    have hd : HasDerivAt N _ 0 := (hϕ_d0.hasDerivAt.mul_const (S.rhs t y i)).add
      (hψ_d0.hasDerivAt.mul_const (A i t y - B i t y))
    rw [hd.deriv, hϕ1, show deriv ψ 0 = 0 from hprod1]; ring
  have hdD0 : deriv D 0 = S.g i t y := by
    have hd : HasDerivAt D _ 0 := ((hϕ_d0.hasDerivAt.mul_const (S.g i t y)).const_add 1).add
      ((hψ_d0.hasDerivAt.mul_const (B i t y)).div_const (y i))
    rw [hd.deriv, hϕ1, show deriv ψ 0 = 0 from hprod1]; ring
  have hN2 : iteratedDeriv 2 N 0 =
      iteratedDeriv 2 (fun h ↦ ϕ i h t y) 0 * S.rhs t y i + 2 * κ i * (A i t y - B i t y) := by
    change iteratedDeriv 2 ((fun h ↦ ϕ i h t y * S.rhs t y i) +
      (fun h ↦ ψ h * (A i t y - B i t y))) 0 = _
    rw [iteratedDeriv_add (x := 0) (hϕ_cd.mul contDiffAt_const) (hψ_cd.mul contDiffAt_const),
      show (fun h ↦ ϕ i h t y * S.rhs t y i) = (fun h ↦ S.rhs t y i * ϕ i h t y) by ext h; ring,
      show (fun h ↦ ψ h * (A i t y - B i t y)) = (fun h ↦ (A i t y - B i t y) * ψ h) by ext h; ring,
      iteratedDeriv_const_mul (S.rhs t y i) hϕ_cd,
      iteratedDeriv_const_mul (A i t y - B i t y) hψ_cd,
      show iteratedDeriv 2 ψ 0 = 2 * κ i from hprod2]
    ring
  have hD_ne : ∀ᶠ h in 𝓝 0, D h ≠ 0 :=
    (hD_cd.differentiableAt (by norm_num)).continuousAt.eventually_ne (hD0.symm ▸ one_ne_zero)
  have heq : (fun h ↦ genNSFDStep S ϕ φ A B h t y i) =ᶠ[𝓝 0] fun h ↦ y i + N h / D h :=
    hD_ne.mono fun h hh ↦ genNSFDStep_apply_eq_add S ϕ φ A B h t hyi hh
  have hconst_add : deriv (fun h ↦ y i + N h / D h) = deriv (fun h ↦ N h / D h) :=
    funext fun _ ↦ deriv_const_add _
  rw [heq.iteratedDeriv_eq 2, iteratedDeriv_two_eq_deriv_deriv, hconst_add,
    ← iteratedDeriv_two_eq_deriv_deriv,
    (deriv_and_iteratedDeriv_two_div_zero hN_cd hD_cd hN0 hD0).2, hN2, hdN0, hdD0]
  ring

private theorem isBigO_pow_three_genNSFDStep_sub_taylor {n : ℕ}
    (S : ProductionDestructionSystem n)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ}
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hϕ : IsDenominatorFun (ϕ i)) (hϕ_cd : ContDiffAt ℝ 3 (fun h ↦ ϕ i h t y) 0)
    (hφ : IsWeightFun (φ i) (κ i)) (hφ_cd : ContDiffAt ℝ 2 (φ i) 0)
    (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    (fun h ↦ genNSFDStep S ϕ φ A B h t y i -
        (y i + S.rhs t y i * h +
          ((S.rhs t y i * (iteratedDeriv 2 (fun r ↦ ϕ i r t y) 0 - 2 * S.g i t y) +
            2 * κ i * (A i t y - B i t y)) / 2) * h ^ 2))
      =O[𝓝 0] (fun h ↦ h ^ 3) := by
  have hyi : y i ≠ 0 := (mem_interior_nonnegOrthant_iff.mp hy i).ne'
  have hϕ_cd2 : ContDiffAt ℝ 2 (fun h ↦ ϕ i h t y) 0 := hϕ_cd.of_le (by norm_num)
  have hϕ0 : ϕ i 0 t y = 0 := hϕ.apply_zero ht hy hϕ_cd2
  have hϕ1 : deriv (fun h ↦ ϕ i h t y) 0 = 1 := hϕ.deriv_zero ht hy hϕ_cd2
  let a₂ : ℝ := iteratedDeriv 2 (fun r ↦ ϕ i r t y) 0
  have hr₁ : (fun h ↦ ϕ i h t y - (h + (a₂ / 2) * h ^ 2)) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    simpa only [hϕ0, hϕ1, one_mul, zero_add, a₂] using isBigO_pow_three_sub_taylor_two hϕ_cd
  have hr₃ : (fun h ↦ ϕ i h t y - h) =O[𝓝 0] (fun h ↦ h ^ 2) := by
    simpa only [hϕ0, hϕ1, one_mul, zero_add] using isBigO_pow_two_sub_taylor_one hϕ_cd2
  have hrφ : (fun h ↦ φ i h - κ i * h) =O[𝓝 0] (fun h ↦ h ^ 2) := by
    simpa only [hφ.apply_zero, hφ.deriv_zero, zero_add] using isBigO_pow_two_sub_taylor_one hφ_cd
  have hsq_id : (fun h : ℝ ↦ h ^ 2) =O[𝓝 0] (fun h ↦ h) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, sq]
    exact mul_le_of_le_one_left (abs_nonneg h) hh.le
  have hϕ_id : (fun h ↦ ϕ i h t y) =O[𝓝 0] (fun h ↦ h) :=
    ((hr₃.trans hsq_id).add (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0))).congr'
      (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl
  have hr₂ : (fun h ↦ ϕ i h t y * φ i h - κ i * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    have hpart1 : (fun h ↦ ϕ i h t y * (φ i h - κ i * h)) =O[𝓝 0] (fun h ↦ h ^ 3) :=
      (hϕ_id.mul hrφ).congr' EventuallyEq.rfl (Eventually.of_forall fun h ↦ by ring)
    have hpart2 : (fun h ↦ (κ i * h) * (ϕ i h t y - h)) =O[𝓝 0] (fun h ↦ h ^ 3) :=
      (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).const_mul_left (κ i)).mul hr₃).congr'
        EventuallyEq.rfl (Eventually.of_forall fun h ↦ by ring)
    exact (hpart1.add hpart2).congr' (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl
  have hcube_sq : (fun h : ℝ ↦ h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 2) :=
    (hsq_id.mul (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0))).congr'
      (Eventually.of_forall fun h ↦ by ring) (Eventually.of_forall fun h ↦ by ring)
  have hr₄ : (fun h ↦ ϕ i h t y * φ i h) =O[𝓝 0] (fun h ↦ h ^ 2) :=
    ((hr₂.trans hcube_sq).add
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left (κ i))).congr'
      (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl
  let F : ℝ := S.rhs t y i
  let C : ℝ := A i t y - B i t y
  let g : ℝ := S.g i t y
  let c₂ : ℝ := (F * (a₂ - 2 * g) + 2 * κ i * C) / 2
  let P : ℝ → ℝ := fun h ↦ F * h + c₂ * h ^ 2
  let Num : ℝ → ℝ := fun h ↦ ϕ i h t y * F + ϕ i h t y * φ i h * C
  let Den : ℝ → ℝ := fun h ↦ 1 + ϕ i h t y * g + ϕ i h t y * φ i h * B i t y / y i
  have hP_id : P =O[𝓝 0] (fun h ↦ h) :=
    ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).const_mul_left F).add
      (hsq_id.const_mul_left c₂)
  have hrem_den : (fun h ↦ (ϕ i h t y - h) * g + ϕ i h t y * φ i h * B i t y / y i) =O[𝓝 0]
      (fun h ↦ h ^ 2) :=
    ((hr₃.const_mul_left g).congr' (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl).add
      ((hr₄.const_mul_left (B i t y / y i)).congr'
        (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl)
  have hnum_sub : (fun h ↦ Num h - P h * Den h) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    have ht1 : (fun h ↦ (ϕ i h t y - (h + (a₂ / 2) * h ^ 2)) * F) =O[𝓝 0] (fun h ↦ h ^ 3) :=
      (hr₁.const_mul_left F).congr' (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl
    have ht2 : (fun h ↦ (ϕ i h t y * φ i h - κ i * h ^ 2) * C) =O[𝓝 0] (fun h ↦ h ^ 3) :=
      (hr₂.const_mul_left C).congr' (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl
    have ht3 : (fun h : ℝ ↦ c₂ * g * h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 3) :=
      (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left (c₂ * g)
    have ht4 : (fun h ↦ P h * ((ϕ i h t y - h) * g + ϕ i h t y * φ i h * B i t y / y i))
        =O[𝓝 0] (fun h ↦ h ^ 3) :=
      (hP_id.mul hrem_den).congr' EventuallyEq.rfl (Eventually.of_forall fun h ↦ by ring)
    exact (((ht1.add ht2).sub ht3).sub ht4).congr'
      (Eventually.of_forall fun h ↦ by dsimp only [Num, Den, P, c₂]; ring) EventuallyEq.rfl
  have hDen_cont : ContinuousAt Den 0 := by
    have hϕ_c : ContinuousAt (fun h ↦ ϕ i h t y) 0 :=
      (hϕ_cd2.differentiableAt (by norm_num)).continuousAt
    have hφ_c : ContinuousAt (φ i) 0 := (hφ_cd.differentiableAt (by norm_num)).continuousAt
    dsimp only [Den]; fun_prop
  have hDen0 : Den 0 = 1 := by simp [Den, hϕ0]
  have hDen_half : ∀ᶠ h in 𝓝 0, (1 : ℝ) / 2 ≤ Den h :=
    hDen_cont.eventually (Ici_mem_nhds (by rw [hDen0]; norm_num))
  have hinv_O : (fun h ↦ (Den h)⁻¹) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hDen_half] with h hh
    have hpos : 0 < Den h := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_of_pos (inv_pos.mpr hpos)]
    exact (inv_le_comm₀ hpos zero_lt_two).mpr (by linarith)
  refine (hnum_sub.mul hinv_O).congr' ?_ (Eventually.of_forall fun h ↦ mul_one (h ^ 3))
  filter_upwards [hDen_half] with h hh
  have hne : Den h ≠ 0 := by linarith
  have hstep : genNSFDStep S ϕ φ A B h t y i = y i + Num h / Den h :=
    genNSFDStep_apply_eq_add S ϕ φ A B h t hyi hne
  change (Num h - P h * Den h) * (Den h)⁻¹ = genNSFDStep S ϕ φ A B h t y i - _
  rw [hstep]
  calc (Num h - P h * Den h) * (Den h)⁻¹
    _ = Num h / Den h - P h * (Den h * (Den h)⁻¹) := by ring
    _ = y i + Num h / Den h - (y i + P h) := by rw [mul_inv_cancel₀ hne]; ring
    _ = _ := by dsimp only [P, F, c₂, a₂, g, C]; ring

/-- **Positivity preservation under the second-order consistency conditions**: when each `ϕ i` is
a denominator function, each `φ i` is a weight function with parameter `κ i`, and each `(A i, B i)`
belongs to `NonnegDecomposition (posTimeStateDomain n) (v_i / (2 * κ i))`, the generalized NSFD
method `genNSFDStep S ϕ φ A B` is unconditionally positivity-preserving. -/
theorem isPositivityPreserving_of_theorem2 {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ}
    {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i)) (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain n)
        (fun p ↦ trajectoryJet S.rhs i p.1 p.2 / (2 * κ i))) :
    IsPositivityPreserving (genNSFDStep S ϕ φ A B) :=
  isPositivityPreserving_genNSFDStep hϕ (fun i _ hh ↦ (hφ i).pos hh) fun i t ht y hy ↦ by
    have hmem := mem_nonnegDecomposition_iff.mp (hAB i)
    exact ⟨hmem.1 (t, y) ⟨ht, hy⟩, hmem.2.1 (t, y) ⟨ht, hy⟩⟩

/-- **Coordinatewise third-order local truncation error of `genNSFDStep`**: under the second-order
denominator condition `iteratedDeriv 2 (fun h ↦ ϕ i h t (y t)) 0 = 2 * S.g i t (y t)` and the
nonnegative decomposition condition `(A i, B i) ∈ NonnegDecomposition (posTimeStateDomain n)
(v_i / (2 * κ i))`, the coordinatewise local truncation error is `O(h^3)` along `𝓝[>] 0` without
any nonvanishing condition on `S.rhs t (y t) i`. -/
theorem genNSFDStep_local_error_isBigO {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ}
    {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} {i : Fin n}
    (ht : 0 ≤ t) (hyt : y t ∈ interior (ODE.nonnegOrthant (Fin n)))
    (hϕ : IsDenominatorFun (ϕ i))
    (hϕ2 : iteratedDeriv 2 (fun h ↦ ϕ i h t (y t)) 0 = 2 * S.g i t (y t))
    (hφ : IsWeightFun (φ i) (κ i))
    (hAB : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain n)
        (fun p ↦ trajectoryJet S.rhs i p.1 p.2 / (2 * κ i)))
    (hϕ_cd : ContDiffAt ℝ 3 (fun h ↦ ϕ i h t (y t)) 0) (hφ_cd : ContDiffAt ℝ 2 (φ i) 0)
    (hy_cd : ContDiffAt ℝ 3 (fun s ↦ y s i) t)
    (hy_sol : ∀ᶠ s in 𝓝 t, HasDerivAt y (S.rhs s (y s)) s)
    (hF_diff : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.rhs p.1 p.2 i) (t, y t)) :
    (fun h ↦ genNSFDStep S ϕ φ A B h t (y t) i - y (t + h) i) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  have hstep_O := (isBigO_pow_three_genNSFDStep_sub_taylor S A B hϕ hϕ_cd hφ hφ_cd ht hyt).mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hsol_O := ode_coord_taylor_order_three_nhdsGT hy_cd hy_sol hF_diff
  have hdiff_AB : A i t (y t) - B i t (y t) = trajectoryJet S.rhs i t (y t) / (2 * κ i) :=
    (mem_nonnegDecomposition_iff.mp hAB).2.2 (t, y t) ⟨ht, hyt⟩
  have h2κ_ne : 2 * κ i ≠ 0 := mul_ne_zero two_ne_zero hφ.kappa_pos.ne'
  have hjet_eq :
      (S.rhs t (y t) i * (iteratedDeriv 2 (fun r ↦ ϕ i r t (y t)) 0 - 2 * S.g i t (y t)) +
        2 * κ i * (A i t (y t) - B i t (y t))) / 2 = trajectoryJet S.rhs i t (y t) / 2 := by
    rw [hϕ2, sub_self, mul_zero, zero_add, hdiff_AB, mul_div_cancel₀ _ h2κ_ne]
  exact (hstep_O.sub hsol_O).congr'
    (Eventually.of_forall fun h ↦ by rw [hjet_eq]; ring) EventuallyEq.rfl

/-- **Euclidean-norm third-order local truncation error of `genNSFDStep`**: under coordinatewise
consistency and regularity at `(t, y t)`, `‖genNSFDStep S ϕ φ A B h t (y t) - y (t + h)‖ = O(h^3)`
along `𝓝[>] 0`. -/
theorem norm_genNSFDStep_local_error_isBigO {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ}
    {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : 0 ≤ t) (hyt : y t ∈ interior (ODE.nonnegOrthant (Fin n)))
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    (hϕ2 : ∀ i, iteratedDeriv 2 (fun h ↦ ϕ i h t (y t)) 0 = 2 * S.g i t (y t))
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain n)
        (fun p ↦ trajectoryJet S.rhs i p.1 p.2 / (2 * κ i)))
    (hϕ_cd : ∀ i, ContDiffAt ℝ 3 (fun h ↦ ϕ i h t (y t)) 0)
    (hφ_cd : ∀ i, ContDiffAt ℝ 2 (φ i) 0) (hy_cd : ∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t)
    (hy_sol : ∀ᶠ s in 𝓝 t, HasDerivAt y (S.rhs s (y s)) s)
    (hF_diff : ∀ i, DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.rhs p.1 p.2 i) (t, y t)) :
    (fun h ↦ ‖genNSFDStep S ϕ φ A B h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  have hsum : (fun h ↦ ∑ i : Fin n, ‖(genNSFDStep S ϕ φ A B h t (y t) - y (t + h)) i‖)
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) :=
    (Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ ↦
      (genNSFDStep_local_error_isBigO ht hyt (hϕ i) (hϕ2 i) (hφ i) (hAB i)
        (hϕ_cd i) (hφ_cd i) (hy_cd i) hy_sol (hF_diff i)).norm_left).congr'
      (Eventually.of_forall fun h ↦ by simp [PiLp.sub_apply]) EventuallyEq.rfl
  refine (Asymptotics.isBigO_of_le _ fun h ↦ ?_).trans hsum
  set w := genNSFDStep S ϕ φ A B h t (y t) - y (t + h)
  have hw : w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  calc ‖w‖
    _ = ‖∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← hw]
    _ ≤ ∑ i : Fin n, ‖w i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖w i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one]

/-- **Unconditional positivity and second-order consistency of the generalized NSFD method**:
when each `ϕ i` is a denominator function with second derivative `2 * S.g i t y` at `h = 0`, each
`φ i` is a weight function with parameter `κ i`, and each `(A i, B i)` belongs to
`NonnegDecomposition (posTimeStateDomain n) (v_i / (2 * κ i))`, the explicit scheme `genNSFDStep`
is unconditionally positivity-preserving and achieves `O(h^3)` local truncation error along every
`C^3` trajectory in `interior (ODE.nonnegOrthant (Fin n))`. -/
theorem genNSFD_positivity_and_order_two_consistent {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ}
    {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    (hϕ2 : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      iteratedDeriv 2 (fun h ↦ ϕ i h t y) 0 = 2 * S.g i t y)
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain n)
        (fun p ↦ trajectoryJet S.rhs i p.1 p.2 / (2 * κ i))) :
    IsPositivityPreserving (genNSFDStep S ϕ φ A B) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ),
        0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin n)) →
        (∀ i, ContDiffAt ℝ 3 (fun h ↦ ϕ i h t (y t)) 0) → (∀ i, ContDiffAt ℝ 2 (φ i) 0) →
        (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
        (∀ᶠ s in 𝓝 t, HasDerivAt y (S.rhs s (y s)) s) →
        (∀ i, DifferentiableAt ℝ
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.rhs p.1 p.2 i) (t, y t)) →
        (fun h ↦ ‖genNSFDStep S ϕ φ A B h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) :=
  ⟨isPositivityPreserving_of_theorem2 hϕ hφ hAB,
    fun _ _ ht hyt hϕ_cd hφ_cd hy_cd hy_sol hF_diff ↦
      norm_genNSFDStep_local_error_isBigO ht hyt hϕ (fun i ↦ hϕ2 i _ ht _ hyt) hφ hAB
        hϕ_cd hφ_cd hy_cd hy_sol hF_diff⟩

/-- **Sharpness of `φ 0 = 0` in `IsWeightFun`**: on the one-dimensional system `y_1' = y_1`
(`f = y_1`, `g = 0`, exact trajectory `y(s) = e^s` starting at `y(0) = 1`) with `ϕ(h) = h`,
`A(t, y) = y_1 / 2`, `B(t, y) = 0`, and weight `φ(h) = 1 + h`, all positivity, derivative-at-zero
(`φ'(0) = 1 > 0`), denominator, and nonnegative-decomposition assumptions hold, yet omitting
`φ(0) = 0` causes `(fun h ↦ genNSFDStep S ϕ φ A B h 0 (y 0) 0 - y h 0)` to fail to be `O(h^3)`
along `𝓝[>] 0`. -/
theorem not_genNSFDStep_local_error_of_weight_nonzero_at_zero :
    let S : ProductionDestructionSystem 1 :=
      { f := fun _ _ z ↦ z 0
        g := fun _ _ _ ↦ 0
        f_nonneg := fun _ _ _ _ hz ↦ (mem_interior_nonnegOrthant_iff.mp hz 0).le
        g_nonneg := fun _ _ _ _ _ ↦ le_rfl }
    let ϕ : Fin 1 → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ h _ _ ↦ h
    let φ : Fin 1 → ℝ → ℝ := fun _ h ↦ 1 + h
    let A : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ z ↦ z 0 / 2
    let B : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ WithLp.toLp 2 (fun _ ↦ Real.exp s)
    IsDenominatorFun (ϕ 0) ∧
      (∀ t ≥ 0, ∀ z ∈ interior (ODE.nonnegOrthant (Fin 1)),
        iteratedDeriv 2 (fun h ↦ ϕ 0 h t z) 0 = 2 * S.g 0 t z) ∧
      ((∀ h > 0, 0 < φ 0 h) ∧ HasDerivAt (φ 0) 1 0 ∧ (0 : ℝ) < 1) ∧
      ((fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A 0 p.1 p.2,
          fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ B 0 p.1 p.2) ∈
        NonnegDecomposition (posTimeStateDomain 1)
          (fun p ↦ trajectoryJet S.rhs 0 p.1 p.2 / (2 * 1))) ∧
      (y 0 ∈ interior (ODE.nonnegOrthant (Fin 1)) ∧ ∀ s, HasDerivAt y (S.rhs s (y s)) s) ∧
      ¬ ((fun h ↦ genNSFDStep S ϕ φ A B h 0 (y 0) 0 - y h 0) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
  intro S ϕ φ A B y
  have hSrhs : ∀ t z, S.rhs t z 0 = z 0 := fun _ _ ↦ by simp [S]
  have hjet : ∀ t z, trajectoryJet S.rhs 0 t z = z 0 := fun t z ↦ by
    rw [trajectoryJet_apply, Fin.sum_univ_one]
    have ht_zero : deriv (fun s ↦ S.rhs s z 0) t = 0 := by
      simp_rw [hSrhs]; exact deriv_const t (z 0)
    have hz_one : coordPartial (fun w ↦ S.rhs t w 0) 0 z = 1 := by
      have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦ S.rhs t w 0) = fun w ↦ w 0 := by
        ext w; exact hSrhs t w
      rw [heq, coordPartial_proj]; simp
    rw [ht_zero, hz_one, hSrhs]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isDenominatorFun_iff]
    refine ⟨fun h hh _ _ _ _ ↦ hh, fun _ _ _ _ ↦ ?_⟩
    simpa [ϕ] using (Asymptotics.isBigO_zero (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0))
  · intro _ _ _ _
    simp only [ϕ, S, mul_zero, iteratedDeriv_two_eq_deriv_deriv, deriv_id'', deriv_const]
  · refine ⟨fun h hh ↦ by dsimp [φ]; linarith, ?_, zero_lt_one⟩
    simpa only [φ] using (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
  · rw [mem_nonnegDecomposition_iff]
    refine ⟨fun p hp ↦ ?_, fun _ _ ↦ le_rfl, fun p _ ↦ ?_⟩
    · have hp0 : 0 < p.2 0 := mem_interior_nonnegOrthant_iff.mp hp.2 0
      dsimp only [A]; linarith
    · dsimp only [A, B]; rw [hjet]; ring
  · refine ⟨mem_interior_nonnegOrthant_iff.mpr fun _ ↦ by simp [y], fun s ↦ ?_⟩
    have hy_eq : y = fun r ↦ Real.exp r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext r i; fin_cases i; simp [y]
    have hrhs_eq : S.rhs s (y s) = Real.exp s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i; fin_cases i; simp [y, S]
    rw [hrhs_eq, hy_eq]
    exact (Real.hasDerivAt_exp s).smul_const _
  · intro hO
    have hexp_tay :
        (fun h ↦ Real.exp h - (1 + h + (1 / 2 : ℝ) * h ^ 2)) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
      have hd2 : iteratedDeriv 2 Real.exp 0 = 1 := by
        rw [iteratedDeriv_two_eq_deriv_deriv, Real.deriv_exp, Real.deriv_exp, Real.exp_zero]
      refine (isBigO_pow_three_sub_taylor_two_nhdsGT Real.contDiff_exp.contDiffAt).congr'
        (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      rw [Real.exp_zero, Real.deriv_exp, Real.exp_zero, hd2]; ring
    have hstep_val : ∀ h : ℝ,
        genNSFDStep S ϕ φ A B h 0 (y 0) 0 = 1 + (3 / 2 : ℝ) * h + (1 / 2 : ℝ) * h ^ 2 :=
      fun h ↦ by
        rw [genNSFDStep_apply]
        simp only [y, S, ϕ, φ, A, B, Real.exp_zero]; ring
    have hhalf_h : (fun h : ℝ ↦ (1 / 2 : ℝ) * h) =O[𝓝[>] 0] (fun h ↦ h ^ 3) :=
      (hO.add hexp_tay).congr'
        (Eventually.of_forall fun h ↦ by dsimp only [y]; rw [hstep_val h]; ring) EventuallyEq.rfl
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hhalf_h
    obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hC
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    let h₀ : ℝ := min (δ / 2) (1 / (2 * (|C| + 1)))
    have hh₀_pos : 0 < h₀ := by positivity
    have hh₀_ball : h₀ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hineq : (1 / 2 : ℝ) * h₀ ≤ C * h₀ ^ 3 := by
      have hsub : ‖(1 / 2 : ℝ) * h₀‖ ≤ C * ‖h₀ ^ 3‖ := hU_sub ⟨hball hh₀_ball, hh₀_pos⟩
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow, abs_of_pos hh₀_pos] at hsub
    have hh₀_lt_one : h₀ < 1 := (min_le_right _ _).trans_lt
      ((div_lt_one (by positivity)).mpr (by linarith [abs_nonneg C]))
    have hhalf_le : (1 / 2 : ℝ) * h₀ ≤ (|C| + 1) * h₀ ^ 2 * h₀ :=
      hineq.trans (by nlinarith [le_abs_self C, pow_pos hh₀_pos 3])
    have h12 : (1 / 2 : ℝ) ≤ (|C| + 1) * h₀ ^ 2 := le_of_mul_le_mul_right hhalf_le hh₀_pos
    have hstrict : (|C| + 1) * h₀ ^ 2 < (|C| + 1) * h₀ :=
      mul_lt_mul_of_pos_left (by rw [sq]; exact mul_lt_of_lt_one_left hh₀_pos hh₀_lt_one)
        (by positivity)
    have hstep2 : (|C| + 1) * h₀ ≤ 1 / 2 := by
      have hpos : 0 < |C| + 1 := by positivity
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le).trans_eq
        (by field_simp [hpos.ne'])
    linarith

/-- **Global order-2 convergence on compact time intervals `[0, T]`**: if a non-autonomous one-step
scheme `step` is `(1 + h * Λ)`-Lipschitz on the `r`-tube around an exact trajectory `y` and has
uniform third-order local truncation error `‖step h t (y t) - y (t + h)‖ ≤ C_loc * h^3` for
`h ∈ (0, h₀]` and `t ∈ [0, T - h]`, then there exist a step threshold `h₁ > 0` and a global error
constant `C_glob ≥ 0` such that on every uniform grid `h = T / N` with `0 < N` and `h ≤ h₁`,
`‖nsfdTrajectory step h (y 0) k - y (k * h)‖ ≤ C_glob * h^2` holds for all `0 ≤ k ≤ N`. -/
theorem nsfdTrajectory_global_error_order_two {n : ℕ}
    {step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {T r h₀ Λ C_loc : ℝ}
    (hT : 0 < T) (hr : 0 < r) (hh₀ : 0 < h₀) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hLip : ∀ h ∈ Ioc 0 h₀, ∀ t ∈ Icc 0 (T - h),
      ∀ u v : EuclideanSpace ℝ (Fin n), ‖u - y t‖ ≤ r → ‖v - y t‖ ≤ r →
        ‖step h t u - step h t v‖ ≤ (1 + h * Λ) * ‖u - v‖)
    (hLoc : ∀ h ∈ Ioc 0 h₀, ∀ t ∈ Icc 0 (T - h),
      ‖step h t (y t) - y (t + h)‖ ≤ C_loc * h ^ 3) :
    ∃ h₁ > 0, ∃ C_glob ≥ 0, ∀ N : ℕ, 0 < N → T / (N : ℝ) ≤ h₁ →
      ∀ k ≤ N,
        ‖nsfdTrajectory step (T / (N : ℝ)) (y 0) k - y ((k : ℝ) * (T / (N : ℝ)))‖ ≤
          C_glob * (T / (N : ℝ)) ^ 2 := by
  let C_glob : ℝ := T * Real.exp (T * Λ) * C_loc
  let h₁ : ℝ := min h₀ (Real.sqrt (r / (C_glob + 1)))
  refine ⟨h₁, by positivity, C_glob, by positivity, fun N hN hh_le_h₁ ↦ ?_⟩
  set h : ℝ := T / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos hT hN_pos
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hN_pos.ne'
  have hh_mem : h ∈ Ioc 0 h₀ := ⟨hh_pos, hh_le_h₁.trans (min_le_left _ _)⟩
  have hCg_le_r : C_glob * h ^ 2 ≤ r := by
    have hsq : h ^ 2 ≤ r / (C_glob + 1) := by
      have hm := mul_self_le_mul_self hh_pos.le (hh_le_h₁.trans (min_le_right _ _))
      rwa [← sq, Real.mul_self_sqrt (by positivity)] at hm
    have hpos : 0 < C_glob + 1 := by positivity
    exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)).trans
      ((mul_le_mul_of_nonneg_left hsq hpos.le).trans_eq (mul_div_cancel₀ r hpos.ne'))
  have hB_le : ∀ k ≤ N,
      (k : ℝ) * Real.exp ((k : ℝ) * h * Λ) * C_loc * h ^ 3 ≤ C_glob * h ^ 2 := fun k hk ↦ by
    have hkh : (k : ℝ) * h ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_pos.le).trans_eq hNh
    have hexp_le : Real.exp ((k : ℝ) * h * Λ) ≤ Real.exp (T * Λ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkh hΛ)
    calc (k : ℝ) * Real.exp ((k : ℝ) * h * Λ) * C_loc * h ^ 3
      _ = ((k : ℝ) * h) * Real.exp ((k : ℝ) * h * Λ) * C_loc * h ^ 2 := by ring
      _ ≤ T * Real.exp (T * Λ) * C_loc * h ^ 2 := by gcongr
  have hind : ∀ k ≤ N,
      ‖nsfdTrajectory step h (y 0) k - y ((k : ℝ) * h)‖ ≤
        (k : ℝ) * Real.exp ((k : ℝ) * h * Λ) * C_loc * h ^ 3 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
        intro hm_succ
        have hm_le : m ≤ N := Nat.le_of_succ_le hm_succ
        have htube_m : ‖nsfdTrajectory step h (y 0) m - y ((m : ℝ) * h)‖ ≤ r :=
          (ih hm_le).trans ((hB_le m hm_le).trans hCg_le_r)
        have htm_mem : (m : ℝ) * h ∈ Icc 0 (T - h) := by
          refine ⟨by positivity, ?_⟩
          have h1 : ((m : ℝ) + 1) * h ≤ T :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_succ) hh_pos.le).trans_eq hNh
          linarith
        have hnext_y : y (((m + 1 : ℕ) : ℝ) * h) = y ((m : ℝ) * h + h) :=
          congrArg y (by push_cast; ring)
        rw [nsfdTrajectory_succ, hnext_y]
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (step h ((m : ℝ) * h) (nsfdTrajectory step h (y 0) m))
          (step h ((m : ℝ) * h) (y ((m : ℝ) * h))) (y ((m : ℝ) * h + h))
        have hlip_m := hLip h hh_mem ((m : ℝ) * h) htm_mem _ _ htube_m
          (by rw [sub_self, norm_zero]; exact hr.le)
        have hloc_m := hLoc h hh_mem ((m : ℝ) * h) htm_mem
        have h1_exp : 1 + h * Λ ≤ Real.exp (h * Λ) := by linarith [Real.add_one_le_exp (h * Λ)]
        have hexp_prod : Real.exp (h * Λ) * Real.exp ((m : ℝ) * h * Λ) =
            Real.exp (((m + 1 : ℕ) : ℝ) * h * Λ) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have hterm2 : C_loc * h ^ 3 ≤ Real.exp (((m + 1 : ℕ) : ℝ) * h * Λ) * (C_loc * h ^ 3) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
        calc ‖step h ((m : ℝ) * h) (nsfdTrajectory step h (y 0) m) - y ((m : ℝ) * h + h)‖
          _ ≤ (1 + h * Λ) * ‖nsfdTrajectory step h (y 0) m - y ((m : ℝ) * h)‖ +
                C_loc * h ^ 3 := by linarith
          _ ≤ Real.exp (h * Λ) * ((m : ℝ) * Real.exp ((m : ℝ) * h * Λ) * C_loc * h ^ 3) +
                C_loc * h ^ 3 := by have := ih hm_le; gcongr
          _ = (m : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * h * Λ) * C_loc * h ^ 3 +
                C_loc * h ^ 3 := by
                rw [show Real.exp (h * Λ) *
                    ((m : ℝ) * Real.exp ((m : ℝ) * h * Λ) * C_loc * h ^ 3) =
                    (m : ℝ) * (Real.exp (h * Λ) * Real.exp ((m : ℝ) * h * Λ)) * C_loc * h ^ 3
                    by ring, hexp_prod]
          _ ≤ (m : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * h * Λ) * C_loc * h ^ 3 +
                Real.exp (((m + 1 : ℕ) : ℝ) * h * Λ) * (C_loc * h ^ 3) := by gcongr
          _ = ((m + 1 : ℕ) : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * h * Λ) * C_loc * h ^ 3 := by
                push_cast; ring
  exact fun k hk ↦ (hind k hk).trans (hB_le k hk)

/-- Non-degenerate joint-hypothesis witness for `nsfdTrajectory_global_error_order_two`:
on the scalar decay equation `y'(t) = -y(t)` with exact trajectory `y(t) = exp(-t)` on `[0, 1]`
and the second-order step `step h t z = (1 - h + h^2 / 2) • z`, both the `(1 + h * 1)`-Lipschitz
tube bound (`h₀ = 1`, `r = 1`, `Λ = 1`) and the uniform `O(h^3)` local truncation error bound
(`C_loc = 1`) hold jointly, yielding global `O(h^2)` convergence. -/
theorem nsfdTrajectory_global_error_order_two_witness :
    let step : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun h _ z ↦ (1 - h + h ^ 2 / 2) • z
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (-t))
    (y 0 ∈ interior (ODE.nonnegOrthant (Fin 1)) ∧ ∀ t, HasDerivAt y (-y t) t) ∧
      (∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (1 - h),
        ∀ u v : EuclideanSpace ℝ (Fin 1), ‖u - y t‖ ≤ 1 → ‖v - y t‖ ≤ 1 →
          ‖step h t u - step h t v‖ ≤ (1 + h * 1) * ‖u - v‖) ∧
      (∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (1 - h),
        ‖step h t (y t) - y (t + h)‖ ≤ (1 : ℝ) * h ^ 3) ∧
      (∃ h₁ > 0, ∃ C_glob ≥ 0, ∀ N : ℕ, 0 < N → (1 : ℝ) / (N : ℝ) ≤ h₁ →
        ∀ k ≤ N,
          ‖nsfdTrajectory step ((1 : ℝ) / (N : ℝ)) (y 0) k -
              y ((k : ℝ) * ((1 : ℝ) / (N : ℝ)))‖ ≤
            C_glob * ((1 : ℝ) / (N : ℝ)) ^ 2) := by
  intro step y
  have hy_sol : y 0 ∈ interior (ODE.nonnegOrthant (Fin 1)) ∧ ∀ t, HasDerivAt y (-y t) t := by
    refine ⟨mem_interior_nonnegOrthant_iff.mpr fun _ ↦ by simp [y], fun t ↦ ?_⟩
    have hy_eq : y = fun s ↦ Real.exp (-s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext s i; fin_cases i; simp [y]
    have hder : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_neg t).exp using 1; ring
    rw [hy_eq]
    convert hder.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) using 1
    ext i; fin_cases i; simp
  have hLip : ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (1 - h),
      ∀ u v : EuclideanSpace ℝ (Fin 1), ‖u - y t‖ ≤ 1 → ‖v - y t‖ ≤ 1 →
        ‖step h t u - step h t v‖ ≤ (1 + h * 1) * ‖u - v‖ := by
    intro h hh t _ u v _ _
    have hle1 : |1 - h + h ^ 2 / 2| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (h - 1)], by nlinarith [hh.1, hh.2]⟩
    calc ‖step h t u - step h t v‖
      _ = |1 - h + h ^ 2 / 2| * ‖u - v‖ := by
            dsimp [step]; rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖u - v‖ := by gcongr
      _ ≤ (1 + h * 1) * ‖u - v‖ := by gcongr; linarith [hh.1]
  have hLoc : ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (1 - h),
      ‖step h t (y t) - y (t + h)‖ ≤ (1 : ℝ) * h ^ 3 := by
    intro h hh t ht
    have hdiff_eq : step h t (y t) - y (t + h) =
        (Real.exp (-t) * ((1 - h + h ^ 2 / 2) - Real.exp (-h))) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i
      have h0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) i = 1 := by fin_cases i; simp
      change (1 - h + h ^ 2 / 2) * Real.exp (-t) - Real.exp (-(t + h)) =
        Real.exp (-t) * (1 - h + h ^ 2 / 2 - Real.exp (-h)) *
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) i
      rw [h0, show -(t + h) = -t + -h by ring, Real.exp_add]; ring
    rw [hdiff_eq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos (-t))]
    have hb := Real.exp_bound (x := -h) (abs_le.mpr ⟨by linarith [hh.2], by linarith [hh.1]⟩)
      (n := 3) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 3, (-h) ^ m / (m.factorial : ℝ)) = 1 - h + h ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]; ring
    rw [hsum, abs_neg, abs_of_pos hh.1, abs_sub_comm] at hb
    norm_num [Nat.factorial] at hb
    have hexp_t : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    calc Real.exp (-t) * |1 - h + h ^ 2 / 2 - Real.exp (-h)|
      _ ≤ 1 * (h ^ 3 * (2 / 9)) := by gcongr
      _ ≤ (1 : ℝ) * h ^ 3 := by nlinarith [pow_nonneg hh.1.le 3]
  exact ⟨hy_sol, hLip, hLoc,
    nsfdTrajectory_global_error_order_two zero_lt_one zero_lt_one zero_lt_one
      zero_le_one zero_le_one hLip hLoc⟩

end ConsistencyAndConvergence

end Papers.arxiv_2510_03420
