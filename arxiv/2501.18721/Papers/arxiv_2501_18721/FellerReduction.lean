module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_18721.KelvinAndBessel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Feller Divergence Equation and CEV Coordinate Reduction

Formalization of the Feller spatial transformation $y = x^{2(1-\alpha)} / (\sigma^2 (1-\alpha)^2)$,
the Kepinski--Feller Bessel index $\nu = -1/(2(1-\alpha))$, the backward and forward drift
parameters $c_{\mathrm{back}} = (3 - 2\alpha)/(1 - \alpha)$ and
$c_{\mathrm{fwd}} = (1 - 2\alpha)/(1 - \alpha)$, Feller's divergence operator, and the exact PDE
and Cauchy-problem equivalences between the zero-rate CEV equation and Feller's equation from
Sections 2 and 4 of Ekaterina A. Ladykova and Olga S. Rozanova,
*On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`).

## Main declarations

- `Papers.arxiv_2501_18721.fellerCoord`, `Papers.arxiv_2501_18721.fellerInvCoord`,
  `Papers.arxiv_2501_18721.fellerNu`, `Papers.arxiv_2501_18721.fellerBackwardC`,
  `Papers.arxiv_2501_18721.fellerForwardC`: Feller coordinate diffeomorphism, index, and drift
  parameters together with sign/regime characterizations across $\alpha < 1/2$,
  $1/2 \le \alpha < 1$, and $\alpha > 1$.
- `Papers.arxiv_2501_18721.fellerDivOp`, `Papers.arxiv_2501_18721.SolvesFellerEqOn`,
  `Papers.arxiv_2501_18721.IsFellerEqSol`: Feller's divergence operator and classical solution
  predicates.
- `Papers.arxiv_2501_18721.cevOp_comp_fellerCoord`,
  `Papers.arxiv_2501_18721.solvesCEVPDEOn_comp_fellerCoord_iff`,
  `Papers.arxiv_2501_18721.isCEVCauchySol_comp_fellerCoord_iff`: exact operator, PDE, and Cauchy
  equivalences between the CEV equation and Feller's equation.

## Source correspondence

- **Reduction to Feller's divergence equation** (`\eqref{FellerEq}`, Section 2,
  `main.tex` lines 177--189, 209, 244, 316--319):
  `Papers.arxiv_2501_18721.fellerCoord`, `Papers.arxiv_2501_18721.fellerInvCoord`,
  `Papers.arxiv_2501_18721.fellerNu`, `Papers.arxiv_2501_18721.fellerBackwardC`,
  `Papers.arxiv_2501_18721.fellerForwardC`, `Papers.arxiv_2501_18721.fellerDivOp`,
  `Papers.arxiv_2501_18721.SolvesFellerEqOn`, `Papers.arxiv_2501_18721.IsFellerEqSol`,
  `Papers.arxiv_2501_18721.solvesCEVPDEOn_comp_fellerCoord_iff`,
  `Papers.arxiv_2501_18721.isCEVCauchySol_comp_fellerCoord_iff`.

## Formalization Notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter Set

/-! ### 1. Feller Coordinates, Index, and Drift Parameters -/

/-- Feller spatial coordinate $y = x^{2(1 - \alpha)} / (\sigma^2 (1 - \alpha)^2)$ for
$\alpha \ne 1$. -/
noncomputable def fellerCoord (σ α x : ℝ) : ℝ :=
  x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2)

/-- Unfolding formula for `fellerCoord`. -/
theorem fellerCoord_def (σ α x : ℝ) :
    fellerCoord σ α x = x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) := by rfl

@[simp, grind =]
theorem fellerCoord_apply (σ α x : ℝ) :
    fellerCoord σ α x = x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) := by rfl

/-- Inverse Feller coordinate $x = (\sigma^2 (1 - \alpha)^2 y)^{1 / (2(1 - \alpha))}$. -/
noncomputable def fellerInvCoord (σ α y : ℝ) : ℝ :=
  (σ ^ 2 * (1 - α) ^ 2 * y) ^ (1 / (2 * (1 - α)))

/-- Unfolding formula for `fellerInvCoord`. -/
theorem fellerInvCoord_def (σ α y : ℝ) :
    fellerInvCoord σ α y = (σ ^ 2 * (1 - α) ^ 2 * y) ^ (1 / (2 * (1 - α))) := by rfl

@[simp, grind =]
theorem fellerInvCoord_apply (σ α y : ℝ) :
    fellerInvCoord σ α y = (σ ^ 2 * (1 - α) ^ 2 * y) ^ (1 / (2 * (1 - α))) := by rfl

/-- Kepinski--Feller Bessel index $\nu = -1 / (2(1 - \alpha))$. -/
noncomputable def fellerNu (α : ℝ) : ℝ := -1 / (2 * (1 - α))

/-- Unfolding formula for `fellerNu`. -/
theorem fellerNu_def (α : ℝ) : fellerNu α = -1 / (2 * (1 - α)) := by rfl

@[simp, grind =]
theorem fellerNu_apply (α : ℝ) : fellerNu α = -1 / (2 * (1 - α)) := by rfl

/-- Drift parameter $c = (3 - 2\alpha) / (1 - \alpha)$ of the Feller divergence equation obtained
directly from the CEV pricing PDE. -/
noncomputable def fellerBackwardC (α : ℝ) : ℝ := (3 - 2 * α) / (1 - α)

/-- Unfolding formula for `fellerBackwardC`. -/
theorem fellerBackwardC_def (α : ℝ) : fellerBackwardC α = (3 - 2 * α) / (1 - α) := by rfl

@[simp, grind =]
theorem fellerBackwardC_apply (α : ℝ) : fellerBackwardC α = (3 - 2 * α) / (1 - α) := by rfl

/-- Drift parameter $c = (1 - 2\alpha) / (1 - \alpha)$ of the transformed CEV stochastic
process $Y_t$ in Feller's boundary classification. -/
noncomputable def fellerForwardC (α : ℝ) : ℝ := (1 - 2 * α) / (1 - α)

/-- Unfolding formula for `fellerForwardC`. -/
theorem fellerForwardC_def (α : ℝ) : fellerForwardC α = (1 - 2 * α) / (1 - α) := by rfl

@[simp, grind =]
theorem fellerForwardC_apply (α : ℝ) : fellerForwardC α = (1 - 2 * α) / (1 - α) := by rfl

/-- Positivity of `fellerCoord` on $(0, \infty)$ for $\sigma > 0$ and $\alpha \ne 1$. -/
theorem fellerCoord_pos {σ α x : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (hx : 0 < x) :
    0 < fellerCoord σ α x :=
  div_pos (Real.rpow_pos_of_pos hx _)
    (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hα.symm)))

/-- Positivity of `fellerInvCoord` on $(0, \infty)$ for $\sigma > 0$ and $\alpha \ne 1$. -/
theorem fellerInvCoord_pos {σ α y : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (hy : 0 < y) :
    0 < fellerInvCoord σ α y :=
  Real.rpow_pos_of_pos
    (mul_pos (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hα.symm))) hy) _

/-- Left-inverse identity `fellerInvCoord σ α (fellerCoord σ α x) = x` for $x > 0$. -/
theorem fellerInvCoord_fellerCoord {σ α x : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (hx : 0 < x) :
    fellerInvCoord σ α (fellerCoord σ α x) = x := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hden : σ ^ 2 * (1 - α) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσ.ne') (pow_ne_zero 2 h1)
  rw [fellerInvCoord_def, fellerCoord_def, mul_div_cancel₀ _ hden, ← Real.rpow_mul hx.le,
    mul_one_div_cancel (mul_ne_zero two_ne_zero h1), Real.rpow_one]

/-- Right-inverse identity `fellerCoord σ α (fellerInvCoord σ α y) = y` for $y > 0$. -/
theorem fellerCoord_fellerInvCoord {σ α y : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (hy : 0 < y) :
    fellerCoord σ α (fellerInvCoord σ α y) = y := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hA : 0 < σ ^ 2 * (1 - α) ^ 2 := mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero h1)
  rw [fellerCoord_def, fellerInvCoord_def, ← Real.rpow_mul (mul_pos hA hy).le,
    one_div_mul_cancel (mul_ne_zero two_ne_zero h1), Real.rpow_one,
    mul_div_cancel_left₀ _ hA.ne']

/-- For $\alpha \ne 1$, the Kepinski--Feller index $\nu = -1 / (2(1 - \alpha))$ is nonzero. -/
theorem fellerNu_ne_zero {α : ℝ} (hα : α ≠ 1) : fellerNu α ≠ 0 :=
  div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hα.symm))

/-- For $0 < \alpha < 1$, the Kepinski--Feller index satisfies $\nu < -1/2$. -/
theorem fellerNu_lt_neg_half {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    fellerNu α < -1 / 2 := by
  rw [fellerNu_def, div_lt_div_iff₀ (by linarith) zero_lt_two]
  linarith

/-- In the subcritical regime $\alpha < 1$, $\nu < 0$. -/
theorem fellerNu_neg {α : ℝ} (hα : α < 1) : fellerNu α < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (by linarith)

/-- In the supercritical regime $\alpha > 1$, $\nu > 0$. -/
theorem fellerNu_pos {α : ℝ} (hα : 1 < α) : 0 < fellerNu α :=
  div_pos_of_neg_of_neg (by norm_num) (by linarith)

/-- Relation $\nu = 1 - c / 2$ between `fellerNu` and `fellerBackwardC` for $\alpha \ne 1$. -/
theorem fellerNu_eq_one_sub_div {α : ℝ} (hα : α ≠ 1) :
    fellerNu α = 1 - fellerBackwardC α / 2 := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [fellerNu_def, fellerBackwardC_def]; field_simp; ring

/-- Expression $c = 2(1 - \nu)$ for `fellerBackwardC` in terms of `fellerNu`. -/
theorem fellerBackwardC_eq_two_mul {α : ℝ} (hα : α ≠ 1) :
    fellerBackwardC α = 2 * (1 - fellerNu α) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [fellerBackwardC_def, fellerNu_def]; field_simp; ring

/-- Expression $c = 2(1 + \nu)$ for `fellerForwardC` in terms of `fellerNu`. -/
theorem fellerForwardC_eq_two_mul {α : ℝ} (hα : α ≠ 1) :
    fellerForwardC α = 2 * (1 + fellerNu α) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [fellerForwardC_def, fellerNu_def]; field_simp; ring

/-- Duality $4 - c_{\mathrm{back}} = c_{\mathrm{fwd}}$ between the backward and forward Feller
parameters for $a = 2$. -/
theorem four_sub_fellerBackwardC {α : ℝ} (hα : α ≠ 1) :
    4 - fellerBackwardC α = fellerForwardC α := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [fellerBackwardC_def, fellerForwardC_def]; field_simp; ring

/-- Duality $4 - c_{\mathrm{fwd}} = c_{\mathrm{back}}$ between the forward and backward Feller
parameters for $a = 2$. -/
theorem four_sub_fellerForwardC {α : ℝ} (hα : α ≠ 1) :
    4 - fellerForwardC α = fellerBackwardC α := by
  linarith [four_sub_fellerBackwardC hα]

/-- Representation $y = (4 \nu^2 / \sigma^2) x^{-1/\nu}$ of `fellerCoord` in terms of `fellerNu`
for $\alpha \ne 1$. -/
theorem fellerCoord_eq_nu_form {σ α x : ℝ} (hα : α ≠ 1) :
    fellerCoord σ α x = (4 * fellerNu α ^ 2 / σ ^ 2) * x ^ (-1 / fellerNu α) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hexp : -1 / fellerNu α = 2 * (1 - α) := by rw [fellerNu_def]; field_simp
  rw [hexp, fellerCoord_def, fellerNu_def]
  by_cases hσ : σ = 0
  · subst hσ; simp
  · field_simp; ring

/-- Inverse coordinate representation $x = ((\sigma^2 / (4 \nu^2)) y)^{-\nu}$ for $\alpha \ne 1$. -/
theorem fellerInvCoord_eq_nu_form {σ α y : ℝ} (hα : α ≠ 1) :
    fellerInvCoord σ α y = (σ ^ 2 / (4 * fellerNu α ^ 2) * y) ^ (-fellerNu α) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hcoef : σ ^ 2 * (1 - α) ^ 2 = σ ^ 2 / (4 * fellerNu α ^ 2) := by
    rw [fellerNu_def]; field_simp; ring
  have hexp : 1 / (2 * (1 - α)) = -fellerNu α := by rw [fellerNu_def]; ring
  rw [fellerInvCoord_def, hcoef, hexp]

/-- Forward Feller drift regimes across elasticity exponent $\alpha$:
$0 < c_{\mathrm{fwd}} < 2$ for $\alpha < 1/2$, $c_{\mathrm{fwd}} \le 0$ for
$1/2 \le \alpha < 1$, and $2 < c_{\mathrm{fwd}}$ for $\alpha > 1$. -/
theorem fellerForwardC_pos_lt_two {α : ℝ} (hα : α < 1 / 2) :
    0 < fellerForwardC α ∧ fellerForwardC α < 2 := by
  rw [fellerForwardC_def]
  have hpos : 0 < 1 - α := by linarith
  refine ⟨div_pos (by linarith) hpos, ?_⟩
  rw [div_lt_iff₀ hpos]; linarith

/-- For $1/2 \le \alpha < 1$, the forward Feller drift satisfies $c_{\mathrm{fwd}} \le 0$. -/
theorem fellerForwardC_nonpos {α : ℝ} (hα₁ : 1 / 2 ≤ α) (hα₂ : α < 1) :
    fellerForwardC α ≤ 0 := by
  rw [fellerForwardC_def]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- For $\alpha > 1$, the forward Feller drift satisfies $2 < c_{\mathrm{fwd}}$. -/
theorem two_lt_fellerForwardC {α : ℝ} (hα : 1 < α) : 2 < fellerForwardC α := by
  rw [fellerForwardC_def, lt_div_iff_of_neg (by linarith)]; linarith

/-! ### 2. Feller Divergence Operator and PDE / Cauchy Equivalence -/

/-- Feller divergence-form spatial operator $(a z w(z))''(y) - ((b z + c) w(z))'(y)$. -/
noncomputable def fellerDivOp (a b c : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (deriv (fun z ↦ a * z * w z)) y - deriv (fun z ↦ (b * z + c) * w z) y

/-- Unfolding formula for `fellerDivOp`. -/
theorem fellerDivOp_def (a b c : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    fellerDivOp a b c w y =
      deriv (deriv (fun z ↦ a * z * w z)) y - deriv (fun z ↦ (b * z + c) * w z) y := by rfl

@[simp, grind =]
theorem fellerDivOp_apply (a b c : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    fellerDivOp a b c w y =
      deriv (deriv (fun z ↦ a * z * w z)) y - deriv (fun z ↦ (b * z + c) * w z) y := by rfl

/-- Expanded non-divergence form of `fellerDivOp`:
$(a z w)'' - ((b z + c) w)' = a y w''(y) + (2a - c - b y) w'(y) - b w(y)$. -/
theorem fellerDivOp_eq_expanded {a b c : ℝ} {w : ℝ → ℝ} {y : ℝ}
    (hw : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ w z) (hdw : DifferentiableAt ℝ (deriv w) y) :
    fellerDivOp a b c w y =
      a * y * deriv (deriv w) y + (2 * a - c - b * y) * deriv w y - b * w y := by
  have hwy : DifferentiableAt ℝ w y := hw.self_of_nhds
  have hd_first : deriv (fun z ↦ a * z * w z) =ᶠ[𝓝 y] fun z ↦ a * w z + a * z * deriv w z := by
    filter_upwards [hw] with z hz
    exact ((((hasDerivAt_id' z).const_mul a).mul hz.hasDerivAt).congr_deriv (by ring)).deriv
  have hd_second : deriv (deriv (fun z ↦ a * z * w z)) y =
      2 * a * deriv w y + a * y * deriv (deriv w) y := by
    rw [hd_first.deriv_eq]
    exact (((hwy.hasDerivAt.const_mul a).add
      (((hasDerivAt_id' y).const_mul a).mul hdw.hasDerivAt)).congr_deriv (by ring)).deriv
  have hd_drift : deriv (fun z ↦ (b * z + c) * w z) y =
      b * w y + (b * y + c) * deriv w y :=
    (((((hasDerivAt_id' y).const_mul b).add_const c).mul
      hwy.hasDerivAt).congr_deriv (by ring)).deriv
  rw [fellerDivOp_def, hd_second, hd_drift]
  ring

/-- Expanded non-divergence form of `fellerDivOp` in the zero-linear-drift case $b = 0$:
$(a z w)'' - (c w)' = a y w''(y) + (2a - c) w'(y)$. -/
theorem fellerDivOp_zero_drift_eq_expanded {a c : ℝ} {w : ℝ → ℝ} {y : ℝ}
    (hw : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ w z) (hdw : DifferentiableAt ℝ (deriv w) y) :
    fellerDivOp a 0 c w y = a * y * deriv (deriv w) y + (2 * a - c) * deriv w y := by
  rw [fellerDivOp_eq_expanded hw hdw]; ring

/-- Classical solution of Feller's divergence equation
$u_t = (a y u)_{yy} - ((b y + c) u)_y$ on $I \times (0, \infty)$. -/
def SolvesFellerEqOn (a b c : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ y > 0,
    DifferentiableAt ℝ (fun s ↦ u s y) t ∧ DifferentiableAt ℝ (u t) y ∧
      DifferentiableAt ℝ (deriv (u t)) y ∧ deriv (fun s ↦ u s y) t = fellerDivOp a b c (u t) y

/-- Unfolding formula for `SolvesFellerEqOn`. -/
theorem solvesFellerEqOn_def (a b c : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    SolvesFellerEqOn a b c I u = (∀ t ∈ I, ∀ y > 0,
      DifferentiableAt ℝ (fun s ↦ u s y) t ∧ DifferentiableAt ℝ (u t) y ∧
        DifferentiableAt ℝ (deriv (u t)) y ∧
        deriv (fun s ↦ u s y) t = fellerDivOp a b c (u t) y) := by rfl

@[simp, grind =]
theorem solvesFellerEqOn_iff {a b c : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ} :
    SolvesFellerEqOn a b c I u ↔ ∀ t ∈ I, ∀ y > 0,
      DifferentiableAt ℝ (fun s ↦ u s y) t ∧ DifferentiableAt ℝ (u t) y ∧
        DifferentiableAt ℝ (deriv (u t)) y ∧
        deriv (fun s ↦ u s y) t = fellerDivOp a b c (u t) y := Iff.rfl

/-- Classical solution of the Cauchy problem for Feller's equation on $[0, T] \times (0, \infty)$
with initial data $u(0, y) = \psi(y)$ for $y > 0$. -/
def IsFellerEqSol (a b c T : ℝ) (ψ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Ioi 0) ∧
    SolvesFellerEqOn a b c (Set.Ioo 0 T) u ∧ (∀ y > 0, u 0 y = ψ y)

/-- Unfolding formula for `IsFellerEqSol`. -/
theorem isFellerEqSol_def (a b c T : ℝ) (ψ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsFellerEqSol a b c T ψ u = (ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Ioi 0) ∧
      SolvesFellerEqOn a b c (Set.Ioo 0 T) u ∧ (∀ y > 0, u 0 y = ψ y)) := by rfl

@[simp, grind =]
theorem isFellerEqSol_iff {a b c T : ℝ} {ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsFellerEqSol a b c T ψ u ↔ ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Ioi 0) ∧
      SolvesFellerEqOn a b c (Set.Ioo 0 T) u ∧ (∀ y > 0, u 0 y = ψ y) := Iff.rfl

/-- Equivalence of `SolvesFellerEqOn` with the expanded non-divergence PDE on
$I \times (0, \infty)$. -/
theorem solvesFellerEqOn_iff_expanded {a b c : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ} :
    SolvesFellerEqOn a b c I u ↔
      ∀ t ∈ I, ∀ y > 0,
        DifferentiableAt ℝ (fun s ↦ u s y) t ∧
          DifferentiableAt ℝ (u t) y ∧
          DifferentiableAt ℝ (deriv (u t)) y ∧
          deriv (fun s ↦ u s y) t =
            a * y * deriv (deriv (u t)) y + (2 * a - c - b * y) * deriv (u t) y - b * u t y := by
  constructor <;> intro h t ht y hy
  · obtain ⟨hdt, hdy, hdyy, heq⟩ := h t ht y hy
    exact ⟨hdt, hdy, hdyy, heq.trans (fellerDivOp_eq_expanded
      (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ (h t ht z hz).2.1) hdyy)⟩
  · obtain ⟨hdt, hdy, hdyy, heq⟩ := h t ht y hy
    exact ⟨hdt, hdy, hdyy, heq.trans (fellerDivOp_eq_expanded
      (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ (h t ht z hz).2.1) hdyy).symm⟩

/-- Equivalence of `SolvesFellerEqOn a 0 c` with $u_t = a y u_{yy} + (2a - c) u_y$ on
$I \times (0, \infty)$. -/
theorem solvesFellerEqOn_zero_drift_iff_expanded {a c : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ} :
    SolvesFellerEqOn a 0 c I u ↔
      ∀ t ∈ I, ∀ y > 0,
        DifferentiableAt ℝ (fun s ↦ u s y) t ∧
          DifferentiableAt ℝ (u t) y ∧
          DifferentiableAt ℝ (deriv (u t)) y ∧
          deriv (fun s ↦ u s y) t =
            a * y * deriv (deriv (u t)) y + (2 * a - c) * deriv (u t) y := by
  rw [solvesFellerEqOn_iff_expanded]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by simp

/-- Exact operator intertwining between `cevOp σ α` and `fellerDivOp 2 0 (fellerBackwardC α)` under
`fellerCoord σ α` for $\sigma > 0$, $\alpha \ne 1$, and $x > 0$. -/
theorem cevOp_comp_fellerCoord {σ α : ℝ} {w : ℝ → ℝ} {x : ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (hx : 0 < x)
    (hw : ∀ y > 0, DifferentiableAt ℝ w y)
    (hdw : DifferentiableAt ℝ (deriv w) (fellerCoord σ α x)) :
    cevOp σ α (fun z ↦ w (fellerCoord σ α z)) x =
      fellerDivOp 2 0 (fellerBackwardC α) w (fellerCoord σ α x) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  set C := (σ ^ 2 * (1 - α) ^ 2)⁻¹
  have hC : 0 < C := inv_pos.mpr (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero h1))
  have hpt : ∀ z : ℝ, fellerCoord σ α z = C * z ^ (2 * (1 - α)) := fun z ↦ by
    rw [fellerCoord_def, div_eq_inv_mul]
  have hcomp : (fun z ↦ w (fellerCoord σ α z)) = fun z ↦ w (C * z ^ (2 * (1 - α))) :=
    funext fun z ↦ congrArg w (hpt z)
  have hd2 : deriv (deriv (fun z ↦ w (fellerCoord σ α z))) x =
      deriv (deriv w) (fellerCoord σ α x) * (2 * (1 - α) * fellerCoord σ α x / x) ^ 2 +
        deriv w (fellerCoord σ α x) *
          (2 * (1 - α) * (2 * (1 - α) - 1) * fellerCoord σ α x / x ^ 2) := by
    rw [hcomp, (hasDerivAt_deriv_comp_const_mul_rpow hC hx hw (hpt x ▸ hdw)).deriv, ← hpt x]
  have hnhds : ∀ᶠ z in 𝓝 (fellerCoord σ α x), DifferentiableAt ℝ w z :=
    Filter.eventually_of_mem (Ioi_mem_nhds (fellerCoord_pos hσ hα hx)) fun z hz ↦ hw z hz
  rw [cevOp_def, hd2, fellerDivOp_zero_drift_eq_expanded hnhds hdw]
  have hprod : σ ^ 2 * x ^ (2 * α) * fellerCoord σ α x = x ^ 2 / (1 - α) ^ 2 := by
    have hσne : σ ≠ 0 := hσ.ne'
    have hxpow : x ^ (2 * α) * x ^ (2 * (1 - α)) = x ^ 2 := by
      rw [← Real.rpow_add hx, show 2 * α + 2 * (1 - α) = (2 : ℝ) by ring, Real.rpow_two]
    rw [fellerCoord_def,
      show σ ^ 2 * x ^ (2 * α) * (x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2)) =
        (σ ^ 2 * (x ^ (2 * α) * x ^ (2 * (1 - α)))) / (σ ^ 2 * (1 - α) ^ 2) by ring, hxpow]
    field_simp
  set y := fellerCoord σ α x
  have hxne : x ≠ 0 := hx.ne'
  rw [show 1 / 2 * σ ^ 2 * x ^ (2 * α) *
      (deriv (deriv w) y * (2 * (1 - α) * y / x) ^ 2 +
        deriv w y * (2 * (1 - α) * (2 * (1 - α) - 1) * y / x ^ 2)) =
    1 / 2 * (σ ^ 2 * x ^ (2 * α) * y) *
      (deriv (deriv w) y * (2 * (1 - α)) ^ 2 * y / x ^ 2 +
        deriv w y * (2 * (1 - α) * (2 * (1 - α) - 1)) / x ^ 2) by ring,
    hprod, fellerBackwardC_def]
  field_simp
  ring

/-- Exact equivalence between the forward CEV PDE `SolvesCEVPDEOn σ α` and Feller's divergence
equation `SolvesFellerEqOn 2 0 (fellerBackwardC α)` under `fellerCoord σ α` for $\sigma > 0$ and
$\alpha \ne 1$. -/
theorem solvesCEVPDEOn_comp_fellerCoord_iff {σ α : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) :
    SolvesCEVPDEOn σ α I (fun t x ↦ u t (fellerCoord σ α x)) ↔
      SolvesFellerEqOn 2 0 (fellerBackwardC α) I u := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hp : 2 * (1 - α) ≠ 0 := mul_ne_zero two_ne_zero h1
  set C := (σ ^ 2 * (1 - α) ^ 2)⁻¹
  have hC : 0 < C := inv_pos.mpr (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero h1))
  have hfun : ∀ z : ℝ, fellerCoord σ α z = C * z ^ (2 * (1 - α)) := fun z ↦ by
    rw [fellerCoord_def, div_eq_inv_mul]
  rw [solvesCEVPDEOn_iff]
  constructor
  · intro hV t ht y hy
    have hEq_comp : (fun s ↦ u t (fellerCoord σ α s)) = fun s ↦ u t (C * s ^ (2 * (1 - α))) :=
      funext fun s ↦ congrArg (u t) (hfun s)
    have hV_pow : ∀ z > 0, DifferentiableAt ℝ (fun s ↦ u t (C * s ^ (2 * (1 - α)))) z :=
      fun z hz ↦ hEq_comp ▸ (hV t ht z hz).2.1
    have hut : ∀ y' > 0, DifferentiableAt ℝ (u t) y' :=
      differentiableAt_of_comp_const_mul_rpow hC hp hV_pow
    set x := fellerInvCoord σ α y
    have hx : 0 < x := fellerInvCoord_pos hσ hα hy
    have hxy : fellerCoord σ α x = y := fellerCoord_fellerInvCoord hσ hα hy
    obtain ⟨hdt, _, hd2x, hpde⟩ := hV t ht x hx
    have hdyy : DifferentiableAt ℝ (deriv (u t)) y := by
      rw [← hxy, hfun x]
      exact differentiableAt_deriv_of_comp_const_mul_rpow hC hp hx hV_pow (hEq_comp ▸ hd2x)
    have htime : (fun s ↦ u s (fellerCoord σ α x)) = fun s ↦ u s y :=
      funext fun s ↦ congrArg (u s) hxy
    rw [htime] at hdt hpde
    refine ⟨hdt, hut y hy, hdyy, ?_⟩
    rw [hpde, cevOp_comp_fellerCoord hσ hα hx hut (hxy ▸ hdyy), hxy]
  · intro hu t ht x hx
    have hy : 0 < fellerCoord σ α x := fellerCoord_pos hσ hα hx
    obtain ⟨hdt, _, hdyy, hpde⟩ := hu t ht _ hy
    have hut : ∀ y' > 0, DifferentiableAt ℝ (u t) y' := fun y' hy' ↦ (hu t ht y' hy').2.1
    have hEq_comp : (fun s ↦ u t (fellerCoord σ α s)) = fun s ↦ u t (C * s ^ (2 * (1 - α))) :=
      funext fun s ↦ congrArg (u t) (hfun s)
    refine ⟨hdt, ?_, ?_, ?_⟩
    · rw [hEq_comp]
      exact (hasDerivAt_comp_const_mul_rpow hx (hfun x ▸ hut _ hy)).differentiableAt
    · rw [hEq_comp]
      exact (hasDerivAt_deriv_comp_const_mul_rpow hC hx hut (hfun x ▸ hdyy)).differentiableAt
    · rw [hpde, cevOp_comp_fellerCoord hσ hα hx hut hdyy]

/-- Exact Cauchy-problem equivalence between the forward CEV problem and Feller's divergence
equation under `fellerCoord σ α` for $\sigma > 0$ and $\alpha \ne 1$. -/
theorem isCEVCauchySol_comp_fellerCoord_iff {σ α T : ℝ} {ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) :
    IsCEVCauchySol σ α T (fun x ↦ ψ (fellerCoord σ α x))
        (fun t x ↦ u t (fellerCoord σ α x)) ↔
      IsFellerEqSol 2 0 (fellerBackwardC α) T ψ u := by
  rw [isCEVCauchySol_iff]
  constructor
  · rintro ⟨hcont, hpde, hinit⟩
    have hA : 0 < σ ^ 2 * (1 - α) ^ 2 :=
      mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hα.symm))
    have hinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, fellerInvCoord σ α p.2))
        (Set.Icc 0 T ×ˢ Set.Ioi 0) :=
      continuousOn_fst.prodMk ((continuousOn_const.mul continuousOn_snd).rpow_const
        fun _ hp ↦ Or.inl (mul_pos hA hp.2).ne')
    have hcont_u : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Ioi 0) :=
      (hcont.comp hinv_cont fun ⟨_, _⟩ ⟨ht, hy⟩ ↦ ⟨ht, fellerInvCoord_pos hσ hα hy⟩).congr
        fun ⟨t, _⟩ hp ↦ congrArg (u t) (fellerCoord_fellerInvCoord hσ hα hp.2).symm
    refine ⟨hcont_u, (solvesCEVPDEOn_comp_fellerCoord_iff hσ hα).mp hpde, fun y hy ↦ ?_⟩
    have hspec := hinit (fellerInvCoord σ α y) (fellerInvCoord_pos hσ hα hy)
    rwa [fellerCoord_fellerInvCoord hσ hα hy] at hspec
  · rintro ⟨hcont, hpde, hinit⟩
    have hcoord_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, fellerCoord σ α p.2))
        (Set.Icc 0 T ×ˢ Set.Ioi 0) :=
      continuousOn_fst.prodMk
        ((ContinuousOn.rpow_const (s := Set.Icc 0 T ×ˢ Set.Ioi 0) continuousOn_snd
          fun _ hp ↦ Or.inl hp.2.ne').div_const _)
    exact ⟨hcont.comp hcoord_cont fun ⟨_, _⟩ ⟨ht, hx⟩ ↦ ⟨ht, fellerCoord_pos hσ hα hx⟩,
      (solvesCEVPDEOn_comp_fellerCoord_iff hσ hα).mpr hpde,
      fun x hx ↦ hinit (fellerCoord σ α x) (fellerCoord_pos hσ hα hx)⟩

end Papers.arxiv_2501_18721
