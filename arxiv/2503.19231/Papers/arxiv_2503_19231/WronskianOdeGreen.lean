module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane,
   "Solutions of inhomogeneous linear difference equations using Green's functions",
   arXiv:2503.19231v1, https://arxiv.org/abs/2503.19231v1.
   Original paper copyright (c) 2025 S. R. Mane, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GreenFunction

/-!
# Section 3: Wronskians, Casoratians, and ODE Green's Functions

Lean 4 formalization of Section 3 and the Section 1 ODE Green's integral
formula and constant-coefficient translation invariance of S. R. Mane,
*Solutions of inhomogeneous linear difference equations using Green's functions*
(`arXiv:2503.19231v1`), bridging the paper's descending-index differential equation
$$\gamma_0(x) y^{(d)}(x) + \gamma_1(x) y^{(d-1)}(x) + \dots + \gamma_d(x) y(x) = \rho(x)$$
to `ODE.nthOrderLinearOp`, `Real.smoothWronskian`, `Real.smoothWronskianMatrix`,
`ODE.wronskianNumerator`, `ODE.retardedGreen`, `ODE.advancedGreen`, and `ODE.greenParticular`.

## Main declarations

* **Paper coefficient ordering**: `Papers.arxiv_2503_19231.paperOdeCoeffs`,
  `Papers.arxiv_2503_19231.paperOdeCoeffs_def`, `Papers.arxiv_2503_19231.paperOdeCoeffs_apply`,
  `Papers.arxiv_2503_19231.paperOdeCoeffs_last`,
  `Papers.arxiv_2503_19231.nthOrderLinearOp_paperOdeCoeffs`.
* **Wronskian & basis invariance**: `Papers.arxiv_2503_19231.ode_wronskian_ne_zero`,
  `Papers.arxiv_2503_19231.ode_wronskian_ratio_basis_invariant`.
* **Retarded ODE Green's function**: `Papers.arxiv_2503_19231.odeRetardedGreen`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_def`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_eq_zero_of_lt`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_of_le`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_self`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_basis_invariant`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_hom_of_gt`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_continuous`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_right_deriv_lt`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_right_deriv_pred`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_left_deriv_eq_zero`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_particular_solves`.
* **Advanced ODE Green's function & global particular solution**:
  `Papers.arxiv_2503_19231.odeAdvancedGreen`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_def`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_eq_zero_of_gt`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_of_le`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_self`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_basis_invariant`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_hom_of_lt`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_continuous`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_left_deriv_lt`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_left_deriv_pred`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_right_deriv_eq_zero`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_particular_solves`,
  `Papers.arxiv_2503_19231.ode_green_particular_solves_global`.
* **Constant-coefficient translation invariance (Section 1)**:
  `Papers.arxiv_2503_19231.odeRetardedGreen_constCoeffs_translation`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_constCoeffs_eq_sub_zero`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_constCoeffs_translation`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_constCoeffs_eq_sub_zero`.
* **Concrete `d = 2` witness**: `Papers.arxiv_2503_19231.paperOde_expHyperbolic_witness`.

## Source correspondence

`main.tex`:
* `\label{eq:ode}`, `\label{eq:ode_hom}` (Section 3): `Papers.arxiv_2503_19231.paperOdeCoeffs`,
  `Papers.arxiv_2503_19231.nthOrderLinearOp_paperOdeCoeffs`.
* `\label{eq:W_xi}`, `\label{eq:N_xi}` (Section 3):
  `Papers.arxiv_2503_19231.ode_wronskian_ne_zero`,
  `Papers.arxiv_2503_19231.ode_wronskian_ratio_basis_invariant`.
* `\label{eq:ode_G}`, `\label{eq:Gret_ode}` (Section 3):
  `Papers.arxiv_2503_19231.odeRetardedGreen`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_eq_zero_of_lt`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_hom_of_gt`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_continuous`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_right_deriv_lt`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_right_deriv_pred`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_particular_solves`.
* `\label{eq:Gadv_ode}` (Section 3) & Section 1 ODE Green's integral:
  `Papers.arxiv_2503_19231.odeAdvancedGreen`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_eq_zero_of_gt`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_hom_of_lt`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_continuous`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_left_deriv_lt`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_left_deriv_pred`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_particular_solves`,
  `Papers.arxiv_2503_19231.ode_green_particular_solves_global`.
* Section 1 (`\label{sec:intro}`, constant-coefficient difference-only dependence):
  `Papers.arxiv_2503_19231.odeRetardedGreen_constCoeffs_translation`,
  `Papers.arxiv_2503_19231.odeRetardedGreen_constCoeffs_eq_sub_zero`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_constCoeffs_translation`,
  `Papers.arxiv_2503_19231.odeAdvancedGreen_constCoeffs_eq_sub_zero`.

## Formalization Notes

None. The formal distributional equation for the Green's function is realized via global
continuity for `d ≥ 2`, homogeneous solvability away from `x = ξ`, and the jump `(γ 0 ξ)⁻¹` in
the `(d - 1)`-th derivative at `x = ξ`, with Section 1 integral endpoints anchored at `x₀`.
-/

public section

namespace Papers.arxiv_2503_19231

open Filter Set Topology ODE

/-! ### 1. Paper Coefficient Ordering Bridge -/

/-- Coefficient ordering bridge `k ↦ γ (Fin.rev k)` adapting descending-order ODE coefficients
`(γ₀, ..., γ_d)` in `∑ k, γ k x * y^{(d - k)}(x) = ρ x` to `ODE.nthOrderLinearOp d`. -/
def paperOdeCoeffs (d : ℕ) (γ : Fin (d + 1) → ℝ → ℝ) : Fin (d + 1) → ℝ → ℝ := fun k x ↦
  γ (Fin.rev k) x
theorem paperOdeCoeffs_def (d : ℕ) (γ : Fin (d + 1) → ℝ → ℝ) :
    paperOdeCoeffs d γ = fun k x ↦ γ (Fin.rev k) x := by rfl

@[simp, grind =] theorem paperOdeCoeffs_apply (d : ℕ) (γ : Fin (d + 1) → ℝ → ℝ)
    (k : Fin (d + 1)) (x : ℝ) : paperOdeCoeffs d γ k x = γ (Fin.rev k) x := by rfl

/-- The leading coefficient `paperOdeCoeffs d γ (Fin.last d) x` equals `γ 0 x`. -/
theorem paperOdeCoeffs_last (d : ℕ) (γ : Fin (d + 1) → ℝ → ℝ) (x : ℝ) :
    paperOdeCoeffs d γ (Fin.last d) x = γ 0 x := by simp [paperOdeCoeffs_apply]

private lemma paperOdeCoeffs_last_fun (d : ℕ) (γ : Fin (d + 1) → ℝ → ℝ) :
    paperOdeCoeffs d γ (Fin.last d) = γ 0 := funext (paperOdeCoeffs_last d γ)

private lemma sum_paperOdeCoeffs_eq (d : ℕ) (γ : Fin (d + 1) → ℝ → ℝ) (D : ℕ → ℝ) (x : ℝ) :
    ∑ k : Fin (d + 1), paperOdeCoeffs d γ k x * D k = ∑ k : Fin (d + 1), γ k x * D (d - k) := by
  rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin (d + 1) ↦ γ k x * D (d - k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
  have hrev : d - (Fin.rev k : ℕ) = (k : ℕ) := by rw [Fin.val_rev]; omega
  simp only [Fin.revPerm_apply, paperOdeCoeffs_apply]; rw [hrev]

/-- Evaluation of `ODE.nthOrderLinearOp d (paperOdeCoeffs d γ) y x` in the paper's descending
derivative ordering `∑ k : Fin (d + 1), γ k x * iteratedDeriv (d - k) y x`. -/
theorem nthOrderLinearOp_paperOdeCoeffs (d : ℕ) (γ : Fin (d + 1) → ℝ → ℝ) (y : ℝ → ℝ) (x : ℝ) :
    ODE.nthOrderLinearOp d (paperOdeCoeffs d γ) y x =
      ∑ k : Fin (d + 1), γ k x * iteratedDeriv (d - k) y x := by
  rw [ODE.nthOrderLinearOp_apply]; exact sum_paperOdeCoeffs_eq d γ (fun m ↦ iteratedDeriv m y x) x

private lemma continuous_paperOdeCoeffs {d : ℕ} {γ : Fin (d + 1) → ℝ → ℝ}
    (hγ : ∀ k, Continuous (γ k)) (k : Fin (d + 1)) : Continuous (paperOdeCoeffs d γ k) :=
  hγ (Fin.rev k)

private lemma paperOdeCoeffs_last_ne_zero {d : ℕ} {γ : Fin (d + 1) → ℝ → ℝ}
    (hγ0 : ∀ x, γ 0 x ≠ 0) (x : ℝ) : paperOdeCoeffs d γ (Fin.last d) x ≠ 0 := by
  rw [paperOdeCoeffs_last]; exact hγ0 x

/-! ### 2. Wronskian Nonvanishing and Basis-Change Invariance -/

/-- For order `d ≥ 2`, continuous coefficients `γ` with `γ 0` nowhere zero, and any linearly
independent `d`-tuple `Y` of `C^d` homogeneous solutions of the paper's linear ODE,
`Real.smoothWronskian Y ξ` is nonzero at every `ξ : ℝ`. -/
theorem ode_wronskian_ne_zero {d : ℕ} (hd : 2 ≤ d) {γ : Fin (d + 1) → ℝ → ℝ}
    (hγ : ∀ k, Continuous (γ k)) (hγ0 : ∀ x, γ 0 x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) (ξ : ℝ) : Real.smoothWronskian Y ξ ≠ 0 := by
  have : NeZero d := ⟨by omega⟩
  exact ODE.smoothWronskian_ne_zero_of_linearIndependent (continuous_paperOdeCoeffs hγ)
    (paperOdeCoeffs_last_ne_zero hγ0) hY hlin ξ

/-- For order `d ≥ 2`, the Wronskian ratio
`ODE.wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ` is invariant under replacing `Y` by
any other linearly independent `d`-tuple `Y'` of `C^d` homogeneous solutions of the paper's linear
ODE. -/
theorem ode_wronskian_ratio_basis_invariant {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {γ : Fin (d + 1) → ℝ → ℝ} (hγ : ∀ k, Continuous (γ k)) (hγ0 : ∀ x, γ 0 x ≠ 0)
    {Y Y' : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (hlin : LinearIndependent ℝ Y)
    (hY' : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y' j))
    (hlin' : LinearIndependent ℝ Y') (x ξ : ℝ) :
    ODE.wronskianNumerator d Y' x ξ / Real.smoothWronskian Y' ξ =
      ODE.wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ := by
  rcases eq_or_ne x ξ with rfl | _
  · rw [ODE.wronskianNumerator_self_eq_zero_of_two_le hd,
      ODE.wronskianNumerator_self_eq_zero_of_two_le hd, zero_div, zero_div]
  · exact ODE.wronskianNumerator_div_smoothWronskian_invariant (continuous_paperOdeCoeffs hγ)
      (paperOdeCoeffs_last_ne_zero hγ0) hY hlin hY' hlin' x ξ

/-! ### 3. Retarded ODE Green's Function -/

/-- The **retarded ODE Green's function** `G_r(x, ξ)` associated to leading coefficient `γ 0` and
fundamental solutions `Y`: `0` for `x < ξ` and
`(γ 0 ξ)⁻¹ * (ODE.wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ)` for `ξ ≤ x`. -/
noncomputable def odeRetardedGreen (d : ℕ) [NeZero d] (γ : Fin (d + 1) → ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) (x ξ : ℝ) : ℝ := ODE.retardedGreen d (γ 0) Y x ξ

theorem odeRetardedGreen_def (d : ℕ) [NeZero d] (γ : Fin (d + 1) → ℝ → ℝ) (Y : Fin d → ℝ → ℝ)
    (x ξ : ℝ) : odeRetardedGreen d γ Y x ξ = ODE.retardedGreen d (γ 0) Y x ξ := by rfl

@[simp, grind =] theorem odeRetardedGreen_eq_zero_of_lt {d : ℕ} [NeZero d]
    (γ : Fin (d + 1) → ℝ → ℝ) (Y : Fin d → ℝ → ℝ) {x ξ : ℝ} (h : x < ξ) :
    odeRetardedGreen d γ Y x ξ = 0 := by rw [odeRetardedGreen_def, ODE.retardedGreen_of_lt _ Y h]

@[simp, grind =] theorem odeRetardedGreen_of_le {d : ℕ} [NeZero d] (γ : Fin (d + 1) → ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) {x ξ : ℝ} (h : ξ ≤ x) : odeRetardedGreen d γ Y x ξ =
      (γ 0 ξ)⁻¹ * (ODE.wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ) := by
  rw [odeRetardedGreen_def, ODE.retardedGreen_of_le _ Y h]

/-- For `2 ≤ d`, `odeRetardedGreen d γ Y ξ ξ = 0` along the diagonal `x = ξ`. -/
theorem odeRetardedGreen_self {d : ℕ} [NeZero d] (hd : 2 ≤ d) (γ : Fin (d + 1) → ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) (ξ : ℝ) : odeRetardedGreen d γ Y ξ ξ = 0 := by
  rw [odeRetardedGreen_def]; exact ODE.retardedGreen_self_of_two_le hd (γ 0) Y ξ

/-- For `2 ≤ d`, `odeRetardedGreen` is invariant across linearly independent `C^d` fundamental
solutions `Y` and `Y'` of the paper's homogeneous ODE. -/
theorem odeRetardedGreen_basis_invariant {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {γ : Fin (d + 1) → ℝ → ℝ} (hγ : ∀ k, Continuous (γ k)) (hγ0 : ∀ x, γ 0 x ≠ 0)
    {Y Y' : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (hlin : LinearIndependent ℝ Y)
    (hY' : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y' j))
    (hlin' : LinearIndependent ℝ Y') (x ξ : ℝ) :
    odeRetardedGreen d γ Y' x ξ = odeRetardedGreen d γ Y x ξ := by
  rcases lt_trichotomy x ξ with hlt | rfl | hgt
  · simp [hlt]
  · rw [odeRetardedGreen_self hd, odeRetardedGreen_self hd]
  · rw [odeRetardedGreen_of_le γ Y' hgt.le, odeRetardedGreen_of_le γ Y hgt.le,
      ode_wronskian_ratio_basis_invariant hd hγ hγ0 hY hlin hY' hlin' x ξ]

/-- For `x > ξ`, `x ↦ odeRetardedGreen d γ Y x ξ` solves the homogeneous paper ODE on
`Set.Ioi ξ`. -/
theorem odeRetardedGreen_hom_of_gt {d : ℕ} [NeZero d] {γ : Fin (d + 1) → ℝ → ℝ}
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (ξ : ℝ) :
    ODE.IsNthOrderLinearSolOn d (paperOdeCoeffs d γ) 0 (Set.Ioi ξ)
      (fun x ↦ odeRetardedGreen d γ Y x ξ) := by
  simpa only [odeRetardedGreen_def, paperOdeCoeffs_last_fun] using
    ODE.isNthOrderLinearSolOn_Ioi_retardedGreen (a := paperOdeCoeffs d γ) hY ξ

/-- For `2 ≤ d` and `C^d` homogeneous solutions `Y`, `x ↦ odeRetardedGreen d γ Y x ξ` is
globally continuous on `ℝ`. -/
theorem odeRetardedGreen_continuous {d : ℕ} [NeZero d] (hd : 2 ≤ d) (γ : Fin (d + 1) → ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (ξ : ℝ) : Continuous (fun x ↦ odeRetardedGreen d γ Y x ξ) := by
  simpa only [odeRetardedGreen_def] using ODE.continuous_retardedGreen hd (γ 0)
    (fun j ↦ ((ODE.isNthOrderLinearSol_iff ..).1 (hY j)).1.continuous) ξ

private lemma contDiffAt_pred_of_sol {d : ℕ} {a : Fin (d + 1) → ℝ → ℝ} {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ODE.IsNthOrderLinearSol d a 0 (Y j)) (ξ : ℝ) (j : Fin d) :
    ContDiffAt ℝ (d - 1 : ℕ) (Y j) ξ :=
  ((ODE.isNthOrderLinearSol_iff ..).1 (hY j)).1.contDiffAt.of_le (Nat.cast_le.mpr (Nat.sub_le d 1))

/-- Right-sided iterated derivatives of `x ↦ odeRetardedGreen d γ Y x ξ` at `ξ` vanish for
all orders `k < d - 1`. -/
theorem odeRetardedGreen_right_deriv_lt {d : ℕ} [NeZero d] (γ : Fin (d + 1) → ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (ξ : ℝ) {k : ℕ} (hk : k < d - 1) :
    iteratedDerivWithin k (fun x ↦ odeRetardedGreen d γ Y x ξ) (Set.Ici ξ) ξ = 0 := by
  simpa only [odeRetardedGreen_def] using
    ODE.iteratedDerivWithin_Ici_retardedGreen_of_lt (γ 0) (contDiffAt_pred_of_sol hY ξ) hk

/-- For `2 ≤ d`, the right-sided `(d - 1)`-th derivative of `x ↦ odeRetardedGreen d γ Y x ξ` at
`ξ` equals `(γ 0 ξ)⁻¹`. -/
theorem odeRetardedGreen_right_deriv_pred {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {γ : Fin (d + 1) → ℝ → ℝ} (hγ : ∀ k, Continuous (γ k)) (hγ0 : ∀ x, γ 0 x ≠ 0)
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) (ξ : ℝ) :
    iteratedDerivWithin (d - 1) (fun x ↦ odeRetardedGreen d γ Y x ξ) (Set.Ici ξ) ξ = (γ 0 ξ)⁻¹ := by
  simpa only [odeRetardedGreen_def] using ODE.iteratedDerivWithin_Ici_retardedGreen_pred (γ 0)
    (contDiffAt_pred_of_sol hY ξ) (ode_wronskian_ne_zero hd hγ hγ0 hY hlin ξ)

/-- For `2 ≤ d`, all left-sided iterated derivatives of `x ↦ odeRetardedGreen d γ Y x ξ` at `ξ`
vanish. -/
theorem odeRetardedGreen_left_deriv_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (γ : Fin (d + 1) → ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (ξ : ℝ) (k : ℕ) :
    iteratedDerivWithin k (fun x ↦ odeRetardedGreen d γ Y x ξ) (Set.Iic ξ) ξ = 0 := by
  simpa only [odeRetardedGreen_def] using
    ODE.iteratedDerivWithin_Iic_retardedGreen_eq_zero hd (γ 0) Y ξ k

private lemma isNthOrderLinearSolOn_of_eventuallyEq {d : ℕ} {a : Fin (d + 1) → ℝ → ℝ}
    {ρ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ} (hfg : ∀ x ∈ s, f x = g x)
    (hg : ODE.IsNthOrderLinearSol d a ρ g) : ODE.IsNthOrderLinearSolOn d a ρ s f := by
  have hgc := (ODE.isNthOrderLinearSol_iff ..).1 hg
  have hev : ∀ x ∈ s, f =ᶠ[𝓝 x] g := fun x hx ↦
    eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ hfg y hy
  refine (ODE.isNthOrderLinearSolOn_iff ..).2
    ⟨fun x hx ↦ hgc.1.contDiffAt.congr_of_eventuallyEq (hev x hx), fun x hx ↦ ?_⟩
  have hop : ODE.nthOrderLinearOp d a f x = ODE.nthOrderLinearOp d a g x := by
    simp only [ODE.nthOrderLinearOp_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(hev x hx).iteratedDeriv_eq k]
  exact hop.trans (hgc.2 x)

private lemma within_paperOde_sol_of_eqOn {d : ℕ} {γ : Fin (d + 1) → ℝ → ℝ} {ρ P g : ℝ → ℝ}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (heq : Set.EqOn P g s)
    (hg : ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) ρ g) {x : ℝ} (hx : x ∈ s) :
    ContDiffWithinAt ℝ d P s x ∧
      ∑ k : Fin (d + 1), γ k x * iteratedDerivWithin (d - k) P s x = ρ x := by
  have hgc := (ODE.isNthOrderLinearSol_iff ..).1 hg
  refine ⟨hgc.1.contDiffAt.contDiffWithinAt.congr heq (heq hx), ?_⟩
  rw [← sum_paperOdeCoeffs_eq d γ (fun m ↦ iteratedDerivWithin m P s x) x]
  have hsum : ∑ k : Fin (d + 1), paperOdeCoeffs d γ k x * iteratedDerivWithin k P s x =
      ODE.nthOrderLinearOp d (paperOdeCoeffs d γ) g x := by
    rw [ODE.nthOrderLinearOp_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_congr heq hx, iteratedDerivWithin_eq_iteratedDeriv hs
      (hgc.1.contDiffAt.of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt))) hx]
  exact hsum.trans (hgc.2 x)

private lemma eq_greenParticular_of_retarded {d : ℕ} [NeZero d] (γ : Fin (d + 1) → ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) (ρ : ℝ → ℝ) {x₀ x : ℝ} (hx : x₀ ≤ x) :
    ∫ ξ in x₀..x, odeRetardedGreen d γ Y x ξ * ρ ξ = ODE.greenParticular d (γ 0) Y ρ x₀ x := by
  rw [ODE.greenParticular_of_le (γ 0) Y ρ hx]; rfl

private lemma global_sol_greenParticular {d : ℕ} [NeZero d] {γ : Fin (d + 1) → ℝ → ℝ}
    (hγ : ∀ k, Continuous (γ k)) (hγ0 : ∀ x, γ 0 x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ : ℝ) :
    ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) ρ (ODE.greenParticular d (γ 0) Y ρ x₀) := by
  simpa only [paperOdeCoeffs_last_fun] using
    ODE.isNthOrderLinearSol_greenParticular (continuous_paperOdeCoeffs hγ)
      (paperOdeCoeffs_last_ne_zero hγ0) hY hlin hρ x₀

/-- The retarded Green's integral `x ↦ ∫ ξ in x₀..x, odeRetardedGreen d γ Y x ξ * ρ ξ` solves the
paper's inhomogeneous ODE on `(x₀, ∞)`, agrees with `ODE.greenParticular d (γ 0) Y ρ x₀` on
`[x₀, ∞)`, and satisfies the right-sided `C^d` ODE on `[x₀, ∞)` while `ODE.greenParticular` solves
it globally on `ℝ`. -/
theorem odeRetardedGreen_particular_solves {d : ℕ} [NeZero d] {γ : Fin (d + 1) → ℝ → ℝ}
    (hγ : ∀ k, Continuous (γ k)) (hγ0 : ∀ x, γ 0 x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ : ℝ) :
    ODE.IsNthOrderLinearSolOn d (paperOdeCoeffs d γ) ρ (Set.Ioi x₀)
        (fun x ↦ ∫ ξ in x₀..x, odeRetardedGreen d γ Y x ξ * ρ ξ) ∧
      (∀ x ∈ Set.Ici x₀,
        ContDiffWithinAt ℝ d (fun t ↦ ∫ ξ in x₀..t, odeRetardedGreen d γ Y t ξ * ρ ξ)
            (Set.Ici x₀) x ∧
          ∑ k : Fin (d + 1), γ k x * iteratedDerivWithin (d - k)
            (fun t ↦ ∫ ξ in x₀..t, odeRetardedGreen d γ Y t ξ * ρ ξ) (Set.Ici x₀) x = ρ x) ∧
      (∀ x, x₀ ≤ x →
        ∫ ξ in x₀..x, odeRetardedGreen d γ Y x ξ * ρ ξ = ODE.greenParticular d (γ 0) Y ρ x₀ x) ∧
      ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) ρ (ODE.greenParticular d (γ 0) Y ρ x₀) := by
  have hglobal := global_sol_greenParticular hγ hγ0 hY hlin hρ x₀
  refine ⟨isNthOrderLinearSolOn_of_eventuallyEq isOpen_Ioi
      (fun x hx ↦ eq_greenParticular_of_retarded γ Y ρ (Set.mem_Ioi.mp hx).le) hglobal,
    fun x hx ↦ within_paperOde_sol_of_eqOn (uniqueDiffOn_Ici x₀)
      (fun _ ht ↦ eq_greenParticular_of_retarded γ Y ρ (Set.mem_Ici.mp ht)) hglobal hx,
    fun _ hx ↦ eq_greenParticular_of_retarded γ Y ρ hx, hglobal⟩

/-! ### 4. Advanced ODE Green's Function and Global Particular Solution -/

/-- The **advanced ODE Green's function** `G_a(x, ξ)` associated to leading coefficient `γ 0` and
fundamental solutions `Y`: `0` for `ξ < x` and
`-(γ 0 ξ)⁻¹ * (ODE.wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ)` for `x ≤ ξ`. -/
noncomputable def odeAdvancedGreen (d : ℕ) [NeZero d] (γ : Fin (d + 1) → ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) (x ξ : ℝ) : ℝ := ODE.advancedGreen d (γ 0) Y x ξ

theorem odeAdvancedGreen_def (d : ℕ) [NeZero d] (γ : Fin (d + 1) → ℝ → ℝ) (Y : Fin d → ℝ → ℝ)
    (x ξ : ℝ) : odeAdvancedGreen d γ Y x ξ = ODE.advancedGreen d (γ 0) Y x ξ := by rfl

@[simp, grind =] theorem odeAdvancedGreen_eq_zero_of_gt {d : ℕ} [NeZero d]
    (γ : Fin (d + 1) → ℝ → ℝ) (Y : Fin d → ℝ → ℝ) {x ξ : ℝ} (h : ξ < x) :
    odeAdvancedGreen d γ Y x ξ = 0 := by rw [odeAdvancedGreen_def, ODE.advancedGreen_of_gt _ Y h]

@[simp, grind =] theorem odeAdvancedGreen_of_le {d : ℕ} [NeZero d] (γ : Fin (d + 1) → ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) {x ξ : ℝ} (h : x ≤ ξ) : odeAdvancedGreen d γ Y x ξ =
      -((γ 0 ξ)⁻¹ * (ODE.wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ)) := by
  rw [odeAdvancedGreen_def, ODE.advancedGreen_of_le _ Y h]

/-- For `2 ≤ d`, `odeAdvancedGreen d γ Y ξ ξ = 0` along the diagonal `x = ξ`. -/
theorem odeAdvancedGreen_self {d : ℕ} [NeZero d] (hd : 2 ≤ d) (γ : Fin (d + 1) → ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) (ξ : ℝ) : odeAdvancedGreen d γ Y ξ ξ = 0 := by
  rw [odeAdvancedGreen_def]; exact ODE.advancedGreen_self_of_two_le hd (γ 0) Y ξ

/-- For `2 ≤ d`, `odeAdvancedGreen` is invariant across linearly independent `C^d` fundamental
solutions `Y` and `Y'` of the paper's homogeneous ODE. -/
theorem odeAdvancedGreen_basis_invariant {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {γ : Fin (d + 1) → ℝ → ℝ} (hγ : ∀ k, Continuous (γ k)) (hγ0 : ∀ x, γ 0 x ≠ 0)
    {Y Y' : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (hlin : LinearIndependent ℝ Y)
    (hY' : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y' j))
    (hlin' : LinearIndependent ℝ Y') (x ξ : ℝ) :
    odeAdvancedGreen d γ Y' x ξ = odeAdvancedGreen d γ Y x ξ := by
  rcases lt_trichotomy x ξ with hlt | rfl | hgt
  · rw [odeAdvancedGreen_of_le γ Y' hlt.le, odeAdvancedGreen_of_le γ Y hlt.le,
      ode_wronskian_ratio_basis_invariant hd hγ hγ0 hY hlin hY' hlin' x ξ]
  · rw [odeAdvancedGreen_self hd, odeAdvancedGreen_self hd]
  · simp [hgt]

/-- For `x < ξ`, `x ↦ odeAdvancedGreen d γ Y x ξ` solves the homogeneous paper ODE on
`Set.Iio ξ`. -/
theorem odeAdvancedGreen_hom_of_lt {d : ℕ} [NeZero d] {γ : Fin (d + 1) → ℝ → ℝ}
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (ξ : ℝ) :
    ODE.IsNthOrderLinearSolOn d (paperOdeCoeffs d γ) 0 (Set.Iio ξ)
      (fun x ↦ odeAdvancedGreen d γ Y x ξ) := by
  simpa only [odeAdvancedGreen_def, paperOdeCoeffs_last_fun] using
    ODE.isNthOrderLinearSolOn_Iio_advancedGreen (a := paperOdeCoeffs d γ) hY ξ

/-- For `2 ≤ d` and `C^d` homogeneous solutions `Y`, `x ↦ odeAdvancedGreen d γ Y x ξ` is
globally continuous on `ℝ`. -/
theorem odeAdvancedGreen_continuous {d : ℕ} [NeZero d] (hd : 2 ≤ d) (γ : Fin (d + 1) → ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (ξ : ℝ) : Continuous (fun x ↦ odeAdvancedGreen d γ Y x ξ) := by
  simpa only [odeAdvancedGreen_def] using ODE.continuous_advancedGreen hd (γ 0)
    (fun j ↦ ((ODE.isNthOrderLinearSol_iff ..).1 (hY j)).1.continuous) ξ

/-- Left-sided iterated derivatives of `x ↦ odeAdvancedGreen d γ Y x ξ` at `ξ` vanish for all
orders `k < d - 1`. -/
theorem odeAdvancedGreen_left_deriv_lt {d : ℕ} [NeZero d] (γ : Fin (d + 1) → ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (ξ : ℝ) {k : ℕ} (hk : k < d - 1) :
    iteratedDerivWithin k (fun x ↦ odeAdvancedGreen d γ Y x ξ) (Set.Iic ξ) ξ = 0 := by
  simpa only [odeAdvancedGreen_def] using
    ODE.iteratedDerivWithin_Iic_advancedGreen_of_lt (γ 0) (contDiffAt_pred_of_sol hY ξ) hk

/-- For `2 ≤ d`, the left-sided `(d - 1)`-th derivative of `x ↦ odeAdvancedGreen d γ Y x ξ` at
`ξ` equals `-(γ 0 ξ)⁻¹`. -/
theorem odeAdvancedGreen_left_deriv_pred {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {γ : Fin (d + 1) → ℝ → ℝ} (hγ : ∀ k, Continuous (γ k)) (hγ0 : ∀ x, γ 0 x ≠ 0)
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) (ξ : ℝ) :
    iteratedDerivWithin (d - 1) (fun x ↦ odeAdvancedGreen d γ Y x ξ) (Set.Iic ξ) ξ =
      -(γ 0 ξ)⁻¹ := by
  simpa only [odeAdvancedGreen_def] using ODE.iteratedDerivWithin_Iic_advancedGreen_pred (γ 0)
    (contDiffAt_pred_of_sol hY ξ) (ode_wronskian_ne_zero hd hγ hγ0 hY hlin ξ)

/-- For `2 ≤ d`, all right-sided iterated derivatives of `x ↦ odeAdvancedGreen d γ Y x ξ` at `ξ`
vanish. -/
theorem odeAdvancedGreen_right_deriv_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (γ : Fin (d + 1) → ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (ξ : ℝ) (k : ℕ) :
    iteratedDerivWithin k (fun x ↦ odeAdvancedGreen d γ Y x ξ) (Set.Ici ξ) ξ = 0 := by
  simpa only [odeAdvancedGreen_def] using
    ODE.iteratedDerivWithin_Ici_advancedGreen_eq_zero hd (γ 0) Y ξ k

private lemma eq_greenParticular_of_advanced {d : ℕ} [NeZero d] (γ : Fin (d + 1) → ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) (ρ : ℝ → ℝ) {x₀ x : ℝ} (hx : x < x₀) :
    ∫ ξ in x..x₀, odeAdvancedGreen d γ Y x ξ * ρ ξ = ODE.greenParticular d (γ 0) Y ρ x₀ x := by
  rw [ODE.greenParticular_of_lt (γ 0) Y ρ hx]; rfl

/-- The advanced Green's integral `x ↦ ∫ ξ in x..x₀, odeAdvancedGreen d γ Y x ξ * ρ ξ` solves the
paper's inhomogeneous ODE on `(-∞, x₀)`, agrees with `ODE.greenParticular d (γ 0) Y ρ x₀` on
`(-∞, x₀]`, and satisfies the left-sided `C^d` ODE on `(-∞, x₀]` while `ODE.greenParticular` solves
it globally on `ℝ`. -/
theorem odeAdvancedGreen_particular_solves {d : ℕ} [NeZero d] {γ : Fin (d + 1) → ℝ → ℝ}
    (hγ : ∀ k, Continuous (γ k)) (hγ0 : ∀ x, γ 0 x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ : ℝ) :
    ODE.IsNthOrderLinearSolOn d (paperOdeCoeffs d γ) ρ (Set.Iio x₀)
        (fun x ↦ ∫ ξ in x..x₀, odeAdvancedGreen d γ Y x ξ * ρ ξ) ∧
      (∀ x ∈ Set.Iic x₀,
        ContDiffWithinAt ℝ d (fun t ↦ ∫ ξ in t..x₀, odeAdvancedGreen d γ Y t ξ * ρ ξ)
            (Set.Iic x₀) x ∧
          ∑ k : Fin (d + 1), γ k x * iteratedDerivWithin (d - k)
            (fun t ↦ ∫ ξ in t..x₀, odeAdvancedGreen d γ Y t ξ * ρ ξ) (Set.Iic x₀) x = ρ x) ∧
      (∀ x, x ≤ x₀ →
        ∫ ξ in x..x₀, odeAdvancedGreen d γ Y x ξ * ρ ξ = ODE.greenParticular d (γ 0) Y ρ x₀ x) ∧
      ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) ρ (ODE.greenParticular d (γ 0) Y ρ x₀) := by
  have hglobal := global_sol_greenParticular hγ hγ0 hY hlin hρ x₀
  have heq_le : ∀ x, x ≤ x₀ →
      ∫ ξ in x..x₀, odeAdvancedGreen d γ Y x ξ * ρ ξ = ODE.greenParticular d (γ 0) Y ρ x₀ x := by
    intro x hx; rcases lt_or_eq_of_le hx with hlt | rfl
    · exact eq_greenParticular_of_advanced γ Y ρ hlt
    · simp
  refine ⟨isNthOrderLinearSolOn_of_eventuallyEq isOpen_Iio
      (fun x hx ↦ eq_greenParticular_of_advanced γ Y ρ (Set.mem_Iio.mp hx)) hglobal,
    fun x hx ↦ within_paperOde_sol_of_eqOn (uniqueDiffOn_Iic x₀)
      (fun _ ht ↦ heq_le _ (Set.mem_Iic.mp ht)) hglobal hx, heq_le, hglobal⟩

/-- **Global Green's integral particular solution**: combining `odeRetardedGreen` for `x ≥ x₀` and
`odeAdvancedGreen` for `x < x₀` yields a global `C^d` solution of `paperOdeCoeffs d γ` with
forcing `ρ` on all of `ℝ` whose derivatives of order `k < d` vanish at `x₀`. -/
theorem ode_green_particular_solves_global {d : ℕ} [NeZero d] {γ : Fin (d + 1) → ℝ → ℝ}
    (hγ : ∀ k, Continuous (γ k)) (hγ0 : ∀ x, γ 0 x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ : ℝ) :
    let P : ℝ → ℝ := fun x ↦
      if x₀ ≤ x then ∫ ξ in x₀..x, odeRetardedGreen d γ Y x ξ * ρ ξ
      else ∫ ξ in x..x₀, odeAdvancedGreen d γ Y x ξ * ρ ξ
    ODE.IsNthOrderLinearSol d (paperOdeCoeffs d γ) ρ P ∧
      (∀ k < d, iteratedDeriv k P x₀ = 0) ∧ P = ODE.greenParticular d (γ 0) Y ρ x₀ := by
  intro P
  have hP : P = ODE.greenParticular d (γ 0) Y ρ x₀ := by
    ext x; dsimp only [P]; split_ifs with hx
    · exact eq_greenParticular_of_retarded γ Y ρ hx
    · exact eq_greenParticular_of_advanced γ Y ρ (not_le.mp hx)
  refine ⟨hP ▸ global_sol_greenParticular hγ hγ0 hY hlin hρ x₀, fun k hk ↦ ?_, hP⟩
  rw [hP]; simpa only [paperOdeCoeffs_last_fun] using
    ODE.iteratedDeriv_greenParticular_eq_zero (continuous_paperOdeCoeffs hγ)
      (paperOdeCoeffs_last_ne_zero hγ0) hY hlin hρ x₀ hk

/-! ### 5. Section 1 Constant-Coefficient Translation Invariance -/

private lemma isNthOrderLinearSol_shift_constCoeffs {d : ℕ} (γ₀ : Fin (d + 1) → ℝ)
    {y : ℝ → ℝ} (hy : ODE.IsNthOrderLinearSol d (paperOdeCoeffs d fun k _ ↦ γ₀ k) 0 y)
    (h : ℝ) :
    ODE.IsNthOrderLinearSol d (paperOdeCoeffs d fun k _ ↦ γ₀ k) 0 (fun t ↦ y (t + h)) := by
  rcases (ODE.isNthOrderLinearSol_iff ..).1 hy with ⟨hyc, hyeq⟩
  refine (ODE.isNthOrderLinearSol_iff ..).2 ⟨hyc.comp (contDiff_id.add contDiff_const), ?_⟩
  intro t
  rw [ODE.nthOrderLinearOp_apply]
  have hsum :
      (∑ k : Fin (d + 1), paperOdeCoeffs d (fun k _ ↦ γ₀ k) k t *
        iteratedDeriv (k : ℕ) (fun s ↦ y (s + h)) t) =
      ODE.nthOrderLinearOp d (paperOdeCoeffs d fun k _ ↦ γ₀ k) y (t + h) := by
    rw [ODE.nthOrderLinearOp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [paperOdeCoeffs_apply, paperOdeCoeffs_apply,
      congrFun (iteratedDeriv_comp_add_const (k : ℕ) y h) t]
  exact hsum.trans (hyeq (t + h))

private lemma linearIndependent_shift {d : ℕ} {Y : Fin d → ℝ → ℝ}
    (hlin : LinearIndependent ℝ Y) (h : ℝ) :
    LinearIndependent ℝ (fun j t ↦ Y j (t + h)) := by
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro c hc
  refine hlin c (funext fun t ↦ ?_)
  have ht := congrFun hc (t - h)
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    sub_add_cancel] using ht

private lemma smoothWronskianMatrix_shift {d : ℕ} (Y : Fin d → ℝ → ℝ) (ξ h : ℝ) :
    Real.smoothWronskianMatrix (fun j t ↦ Y j (t + h)) ξ =
      Real.smoothWronskianMatrix Y (ξ + h) := by
  ext i j
  simp only [Real.smoothWronskianMatrix_apply,
    congrFun (iteratedDeriv_comp_add_const (i : ℕ) (Y j) h) ξ]

private lemma wronskianNumeratorMatrix_shift {d : ℕ} [NeZero d] (Y : Fin d → ℝ → ℝ)
    (x ξ h : ℝ) :
    ODE.wronskianNumeratorMatrix d (fun j t ↦ Y j (t + h)) x ξ =
      ODE.wronskianNumeratorMatrix d Y (x + h) (ξ + h) := by
  rw [ODE.wronskianNumeratorMatrix_def, ODE.wronskianNumeratorMatrix_def,
    smoothWronskianMatrix_shift]

/-- **Constant-coefficient translation invariance (retarded Green's function)**: when the ODE
coefficients `fun k _ ↦ γ₀ k` are constant in `x` with `γ₀ 0 ≠ 0`, `odeRetardedGreen` is
invariant under simultaneous translation `(x, ξ) ↦ (x + h, ξ + h)`. -/
theorem odeRetardedGreen_constCoeffs_translation {d : ℕ} [NeZero d] {γ₀ : Fin (d + 1) → ℝ}
    (hγ₀ : γ₀ 0 ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d fun k _ ↦ γ₀ k) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) (x ξ h : ℝ) :
    odeRetardedGreen d (fun k _ ↦ γ₀ k) Y (x + h) (ξ + h) =
      odeRetardedGreen d (fun k _ ↦ γ₀ k) Y x ξ := by
  let γ : Fin (d + 1) → ℝ → ℝ := fun k _ ↦ γ₀ k
  let Y' : Fin d → ℝ → ℝ := fun j t ↦ Y j (t + h)
  have hshift : odeRetardedGreen d γ Y (x + h) (ξ + h) = odeRetardedGreen d γ Y' x ξ := by
    rw [odeRetardedGreen_def, odeRetardedGreen_def, ODE.retardedGreen_def, ODE.retardedGreen_def,
      Real.smoothWronskian_comp_add, ODE.wronskianNumerator_def, ODE.wronskianNumerator_def,
      wronskianNumeratorMatrix_shift]
    simp only [γ, add_lt_add_iff_right]
  have hinv : odeRetardedGreen d γ Y' x ξ = odeRetardedGreen d γ Y x ξ := by
    rw [odeRetardedGreen_def, odeRetardedGreen_def]
    exact ODE.retardedGreen_invariant (continuous_paperOdeCoeffs fun _ ↦ continuous_const)
      (paperOdeCoeffs_last_ne_zero fun _ ↦ hγ₀) hY hlin
      (fun j ↦ isNthOrderLinearSol_shift_constCoeffs γ₀ (hY j) h)
      (linearIndependent_shift hlin h) (γ 0) x ξ
  exact hshift.trans hinv

/-- **Constant-coefficient difference dependence (retarded Green's function)**: for constant
coefficients `fun k _ ↦ γ₀ k` with `γ₀ 0 ≠ 0`, `odeRetardedGreen d (fun k _ ↦ γ₀ k) Y x ξ`
depends only on `x - ξ`. -/
theorem odeRetardedGreen_constCoeffs_eq_sub_zero {d : ℕ} [NeZero d] {γ₀ : Fin (d + 1) → ℝ}
    (hγ₀ : γ₀ 0 ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d fun k _ ↦ γ₀ k) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) (x ξ : ℝ) :
    odeRetardedGreen d (fun k _ ↦ γ₀ k) Y x ξ =
      odeRetardedGreen d (fun k _ ↦ γ₀ k) Y (x - ξ) 0 := by
  simpa only [sub_add_cancel, zero_add] using
    odeRetardedGreen_constCoeffs_translation hγ₀ hY hlin (x - ξ) 0 ξ

/-- **Constant-coefficient translation invariance (advanced Green's function)**: when the ODE
coefficients `fun k _ ↦ γ₀ k` are constant in `x` with `γ₀ 0 ≠ 0`, `odeAdvancedGreen` is
invariant under simultaneous translation `(x, ξ) ↦ (x + h, ξ + h)`. -/
theorem odeAdvancedGreen_constCoeffs_translation {d : ℕ} [NeZero d] {γ₀ : Fin (d + 1) → ℝ}
    (hγ₀ : γ₀ 0 ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d fun k _ ↦ γ₀ k) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) (x ξ h : ℝ) :
    odeAdvancedGreen d (fun k _ ↦ γ₀ k) Y (x + h) (ξ + h) =
      odeAdvancedGreen d (fun k _ ↦ γ₀ k) Y x ξ := by
  let γ : Fin (d + 1) → ℝ → ℝ := fun k _ ↦ γ₀ k
  let Y' : Fin d → ℝ → ℝ := fun j t ↦ Y j (t + h)
  have hshift : odeAdvancedGreen d γ Y (x + h) (ξ + h) = odeAdvancedGreen d γ Y' x ξ := by
    rw [odeAdvancedGreen_def, odeAdvancedGreen_def, ODE.advancedGreen_def, ODE.advancedGreen_def,
      Real.smoothWronskian_comp_add, ODE.wronskianNumerator_def, ODE.wronskianNumerator_def,
      wronskianNumeratorMatrix_shift]
    simp only [γ, add_lt_add_iff_right]
  have hinv : odeAdvancedGreen d γ Y' x ξ = odeAdvancedGreen d γ Y x ξ := by
    rw [odeAdvancedGreen_def, odeAdvancedGreen_def]
    exact ODE.advancedGreen_invariant (continuous_paperOdeCoeffs fun _ ↦ continuous_const)
      (paperOdeCoeffs_last_ne_zero fun _ ↦ hγ₀) hY hlin
      (fun j ↦ isNthOrderLinearSol_shift_constCoeffs γ₀ (hY j) h)
      (linearIndependent_shift hlin h) (γ 0) x ξ
  exact hshift.trans hinv

/-- **Constant-coefficient difference dependence (advanced Green's function)**: for constant
coefficients `fun k _ ↦ γ₀ k` with `γ₀ 0 ≠ 0`, `odeAdvancedGreen d (fun k _ ↦ γ₀ k) Y x ξ`
depends only on `x - ξ`. -/
theorem odeAdvancedGreen_constCoeffs_eq_sub_zero {d : ℕ} [NeZero d] {γ₀ : Fin (d + 1) → ℝ}
    (hγ₀ : γ₀ 0 ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ODE.IsNthOrderLinearSol d (paperOdeCoeffs d fun k _ ↦ γ₀ k) 0 (Y j))
    (hlin : LinearIndependent ℝ Y) (x ξ : ℝ) :
    odeAdvancedGreen d (fun k _ ↦ γ₀ k) Y x ξ =
      odeAdvancedGreen d (fun k _ ↦ γ₀ k) Y (x - ξ) 0 := by
  simpa only [sub_add_cancel, zero_add] using
    odeAdvancedGreen_constCoeffs_translation hγ₀ hY hlin (x - ξ) 0 ξ

/-! ### 6. Concrete Second-Order Intended-Domain Witness -/

/-- Concrete `d = 2` intended-domain witness for `y'' - y = 1` (`γ₀ = 1`, `γ₁ = 0`, `γ₂ = -1`,
`ρ = 1`, `Y = ![exp, exp (-·)]`) verifying `paperOdeCoeffs`, all regularity and nonvanishing
hypotheses, Wronskian/numerator formulas `-2` and `-2 sinh (x - ξ)`, retarded/advanced Green's
functions `±sinh (x - ξ)`, and the global Green's integral particular solution `cosh x - 1`. -/
theorem paperOde_expHyperbolic_witness :
    let γ : Fin 3 → ℝ → ℝ := ![fun _ ↦ (1 : ℝ), (0 : ℝ → ℝ), fun _ ↦ -1]
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let Y : Fin 2 → ℝ → ℝ := ![Real.exp, fun x ↦ Real.exp (-x)]
    let P : ℝ → ℝ := fun x ↦
      if 0 ≤ x then ∫ ξ in (0 : ℝ)..x, odeRetardedGreen 2 γ Y x ξ * ρ ξ
      else ∫ ξ in x..(0 : ℝ), odeAdvancedGreen 2 γ Y x ξ * ρ ξ
    paperOdeCoeffs 2 γ = ![fun _ ↦ (-1 : ℝ), (0 : ℝ → ℝ), fun _ ↦ 1] ∧
      (∀ k, Continuous (γ k)) ∧ (∀ x, γ 0 x ≠ 0) ∧ Continuous ρ ∧
      (∀ j, ODE.IsNthOrderLinearSol 2 (paperOdeCoeffs 2 γ) 0 (Y j)) ∧
      LinearIndependent ℝ Y ∧ (∀ ξ, Real.smoothWronskian Y ξ = -2) ∧
      (∀ x ξ, ODE.wronskianNumerator 2 Y x ξ = -2 * Real.sinh (x - ξ)) ∧
      (∀ x ξ, odeRetardedGreen 2 γ Y x ξ = if x < ξ then 0 else Real.sinh (x - ξ)) ∧
      (∀ x ξ, odeAdvancedGreen 2 γ Y x ξ = if ξ < x then 0 else -Real.sinh (x - ξ)) ∧
      ODE.IsNthOrderLinearSol 2 (paperOdeCoeffs 2 γ) ρ P ∧
      (∀ k < 2, iteratedDeriv k P 0 = 0) ∧ (∀ x, P x = Real.cosh x - 1) := by
  intro γ ρ Y P
  have hcoeff : paperOdeCoeffs 2 γ = ![fun _ ↦ (-1 : ℝ), (0 : ℝ → ℝ), fun _ ↦ 1] := by
    ext k x; fin_cases k <;> rfl
  have hγ : ∀ k, Continuous (γ k) := fun k ↦ by fin_cases k <;> exact continuous_const
  have hγ0 : ∀ x, γ 0 x ≠ 0 := fun x ↦ by simp [γ]
  have hρ : Continuous ρ := continuous_const
  obtain ⟨hY, hlin, hW, hnum, hGr, hGa⟩ := ODE.expHyperbolic_wronskian_witness
  obtain ⟨_, hP_cosh⟩ := ODE.expHyperbolic_greenParticular_witness
  have hY' : ∀ j, ODE.IsNthOrderLinearSol 2 (paperOdeCoeffs 2 γ) 0 (Y j) := hcoeff ▸ hY
  have hglobal := ode_green_particular_solves_global hγ hγ0 hY' hlin hρ 0
  have hP_eq : P = ODE.greenParticular 2 (fun _ ↦ 1) Y (fun _ ↦ 1) 0 := hglobal.2.2
  refine ⟨hcoeff, hγ, hγ0, hρ, hY', hlin, hW, hnum,
    fun x ξ ↦ (odeRetardedGreen_def 2 γ Y x ξ).trans (hGr x ξ),
    fun x ξ ↦ (odeAdvancedGreen_def 2 γ Y x ξ).trans (hGa x ξ),
    hglobal.1, hglobal.2.1, fun x ↦ hP_eq ▸ hP_cosh x⟩

end Papers.arxiv_2503_19231
