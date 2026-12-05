module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "A Novel Approach to
   find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and
   Integrable mKdV Equations", arXiv:2508.16542 (v1), https://arxiv.org/abs/2508.16542v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16542.Defs
public import Papers.arxiv_2508_16542.PowerSeriesInverse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Coupled Non-Integrable mKdV System via MMVP

This module formalizes the system setup, fundamental matrix solutions, MMVP series iterates,
and multiplicative inverse truncation conditions of Section 4.1 (`Example 1`) of Prakash Kumar Das,
*A Novel Approach to find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled
Non-Integrable and Integrable mKdV Equations* (`arXiv:2508.16542v1`, `mvp.tex:216-426`) under
standard Lean axioms (closed-form solutions `\eqref{mip4}`–`\eqref{mip6}` are verified in
`NonIntegrableMKdVSolutions`):

- Coupled non-integrable mKdV PDE (`IsNonIntegrableMKdVPDE`, `\eqref{ex2eq1}`), diagonal scalar
  mKdV reduction, traveling-wave ODE reduction (`IsNonIntegrableMKdVODE`,
  `\eqref{ex2eq2}`–`\eqref{ex2eq3}`), and matrix form (`\eqref{ex2eq4}`–`\eqref{ex2eq5}`);
- Fundamental matrix solutions (`ex1FundMat`, `\eqref{ex2eq7}`), $9 \times 9$ block Wronskian
  determinant $\det \mathcal{W}(\xi) = -8\sigma_1^9$, and Case 1/Case 2 boundary conditions;
- MMVP series iterates $\mathbf{y}_0, \mathbf{y}_1, \mathbf{y}_2, \mathbf{y}_3$
  (`\eqref{ex2eq10}`) satisfying the linearized Adomian recurrence;
- Multiplicative inverse coefficients `\eqref{mip1}`, impossibility of $\zeta^2$-truncation, and
  parameter sets `\eqref{mip2}` (`ex1ParamSets_iff`).

## Main declarations

- `Papers.arxiv_2508_16542.IsNonIntegrableMKdVPDE`, `IsNonIntegrableMKdVODE`,
  `travelingWave_iff_isNonIntegrableMKdVODE`.
- `Papers.arxiv_2508_16542.ex1FundMat`, `ex1BlockWronskian_det`,
  `ex1BlockWronskian_det_ne_zero`, `ex1Case1_bc_iff`, `ex1Case2_bc_iff`.
- `Papers.arxiv_2508_16542.ex1Term0`–`ex1Term3`, `ex1Term0_hom`, `ex1Term1_recurrence`–`3`.
- `Papers.arxiv_2508_16542.ex1MultInvU_coeffs`–`W_coeffs`, `ex1ParamSets_deg2_impossible`,
  `ex1ParamSets_iff`.

## Source correspondence

- `\eqref{ex2eq1}`–`\eqref{ex2eq3}` (`mvp.tex:217-234`): `IsNonIntegrableMKdVPDE`,
  `isNonIntegrableMKdVPDE_diag_iff`, `IsNonIntegrableMKdVODE`,
  `travelingWave_iff_isNonIntegrableMKdVODE`.
- `\eqref{ex2eq4}`–`\eqref{ex2eq8}` (`mvp.tex:235-278`): `ex1LinCoeff`, `ex1Nonlin`,
  `ex1MatrixForm_iff`, `ex1FundMat`, `ex1BlockWronskian_det`.
- Case 1 & Case 2 BC and `\eqref{ex2eq10}` (`mvp.tex:288-368`, `514-515`): `ex1Case1_bc_iff`,
  `ex1Case2_bc_iff`, `ex1Term0`–`ex1Term3`.
- `\eqref{mip1}`–`\eqref{mip2}` (`mvp.tex:405-426`): `ex1MultInvU_coeffs`–`W_coeffs`,
  `ex1ParamSets_deg2_impossible`, `ex1ParamSets_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16542

open Matrix BigOperators Filter Topology

/-! ### Coupled non-integrable mKdV PDE and traveling-wave ODE reduction -/

/-- Coupled non-integrable mKdV PDE system `\eqref{ex2eq1}` (`mvp.tex:217-222`). -/
noncomputable def IsNonIntegrableMKdVPDE (u v w : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun τ ↦ u x τ) t + iteratedDeriv 3 (fun s ↦ u s t) x +
      (6 * u x t ^ 2 * deriv (fun s ↦ u s t) x +
        3 * u x t * v x t * deriv (fun s ↦ w s t) x) = 0 ∧
    deriv (fun τ ↦ v x τ) t + iteratedDeriv 3 (fun s ↦ v s t) x +
      (6 * v x t ^ 2 * deriv (fun s ↦ u s t) x +
        3 * v x t * w x t * deriv (fun s ↦ u s t) x) = 0 ∧
    deriv (fun τ ↦ w x τ) t + iteratedDeriv 3 (fun s ↦ w s t) x +
      (6 * w x t ^ 2 * deriv (fun s ↦ w s t) x +
        3 * u x t * w x t * deriv (fun s ↦ v s t) x) = 0

@[simp]
theorem isNonIntegrableMKdVPDE_iff (u v w : ℝ → ℝ → ℝ) :
    IsNonIntegrableMKdVPDE u v w ↔
      ∀ x t : ℝ,
        deriv (fun τ ↦ u x τ) t + iteratedDeriv 3 (fun s ↦ u s t) x +
          (6 * u x t ^ 2 * deriv (fun s ↦ u s t) x +
            3 * u x t * v x t * deriv (fun s ↦ w s t) x) = 0 ∧
        deriv (fun τ ↦ v x τ) t + iteratedDeriv 3 (fun s ↦ v s t) x +
          (6 * v x t ^ 2 * deriv (fun s ↦ u s t) x +
            3 * v x t * w x t * deriv (fun s ↦ u s t) x) = 0 ∧
        deriv (fun τ ↦ w x τ) t + iteratedDeriv 3 (fun s ↦ w s t) x +
          (6 * w x t ^ 2 * deriv (fun s ↦ w s t) x +
            3 * u x t * w x t * deriv (fun s ↦ v s t) x) = 0 :=
  Iff.rfl

/-- Diagonal reduction (`mvp.tex:223-224`): for $u = v = w$, `\eqref{ex2eq1}` reduces to the
scalar integrable mKdV equation $u_t + u_{xxx} + 9 u^2 u_x = 0$. -/
theorem isNonIntegrableMKdVPDE_diag_iff (u : ℝ → ℝ → ℝ) :
    IsNonIntegrableMKdVPDE u u u ↔
      ∀ x t : ℝ,
        deriv (fun τ ↦ u x τ) t + iteratedDeriv 3 (fun s ↦ u s t) x +
          9 * u x t ^ 2 * deriv (fun s ↦ u s t) x = 0 := by
  simp only [isNonIntegrableMKdVPDE_iff]
  refine ⟨fun h x t ↦ ?_, fun h x t ↦ ?_⟩
  · obtain ⟨h1, _, _⟩ := h x t; linarith
  · have hx := h x t; refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Traveling-wave ODE system `\eqref{ex2eq3}` (`mvp.tex:229-233`). -/
noncomputable def IsNonIntegrableMKdVODE (α σ₁ : ℝ) (U V W : ℝ → ℝ) (ξ : ℝ) : Prop :=
  iteratedDeriv 3 U ξ - σ₁ ^ 2 * deriv U ξ +
    (6 * U ξ ^ 2 * deriv U ξ + 3 * U ξ * V ξ * deriv W ξ) / α ^ 2 = 0 ∧
  iteratedDeriv 3 V ξ - σ₁ ^ 2 * deriv V ξ +
    (6 * V ξ ^ 2 * deriv U ξ + 3 * V ξ * W ξ * deriv U ξ) / α ^ 2 = 0 ∧
  iteratedDeriv 3 W ξ - σ₁ ^ 2 * deriv W ξ +
    (6 * W ξ ^ 2 * deriv W ξ + 3 * U ξ * W ξ * deriv V ξ) / α ^ 2 = 0

@[simp]
theorem isNonIntegrableMKdVODE_iff (α σ₁ : ℝ) (U V W : ℝ → ℝ) (ξ : ℝ) :
    IsNonIntegrableMKdVODE α σ₁ U V W ξ ↔
      iteratedDeriv 3 U ξ - σ₁ ^ 2 * deriv U ξ +
        (6 * U ξ ^ 2 * deriv U ξ + 3 * U ξ * V ξ * deriv W ξ) / α ^ 2 = 0 ∧
      iteratedDeriv 3 V ξ - σ₁ ^ 2 * deriv V ξ +
        (6 * V ξ ^ 2 * deriv U ξ + 3 * V ξ * W ξ * deriv U ξ) / α ^ 2 = 0 ∧
      iteratedDeriv 3 W ξ - σ₁ ^ 2 * deriv W ξ +
        (6 * W ξ ^ 2 * deriv W ξ + 3 * U ξ * W ξ * deriv V ξ) / α ^ 2 = 0 :=
  Iff.rfl

private lemma contDiff_deriv_of_three {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) :
    ContDiff ℝ 2 (deriv F) := by
  rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hF
  exact hF.2.2

private lemma contDiff_deriv2_of_three {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) :
    ContDiff ℝ 1 (deriv (deriv F)) := by
  have hF' := contDiff_deriv_of_three hF
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hF'
  exact hF'.2.2

private lemma deriv_comp_affine {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (a b t : ℝ) :
    deriv (fun s ↦ F (a * s + b)) t = a * deriv F (a * t + b) := by
  have h1 : HasDerivAt F (deriv F (a * t + b)) (a * t + b) :=
    (hF.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun s ↦ a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  simpa [Function.comp_def, mul_comm] using (h1.comp t h2).deriv

private lemma iteratedDeriv3_comp_affine {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) (a b x : ℝ) :
    iteratedDeriv 3 (fun s ↦ F (a * s + b)) x = a ^ 3 * iteratedDeriv 3 F (a * x + b) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hF'1 : ContDiff ℝ 1 (deriv F) := (contDiff_deriv_of_three hF).of_le (by norm_num)
  have hd1 : deriv (fun s ↦ F (a * s + b)) = fun s ↦ a * deriv F (a * s + b) := by
    ext s; exact deriv_comp_affine hF1 a b s
  have hd2 : deriv (deriv (fun s ↦ F (a * s + b))) =
      fun s ↦ a ^ 2 * deriv (deriv F) (a * s + b) := by
    ext s; rw [hd1, deriv_const_mul_field, deriv_comp_affine hF'1 a b s]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    hd2, deriv_const_mul_field, deriv_comp_affine (contDiff_deriv2_of_three hF) a b x]
  ring

/-- Traveling-wave reduction `\eqref{ex2eq2}`: under $u(x,t) = U(\alpha x + \beta t)$,
$v(x,t) = V(\alpha x + \beta t)$, $w(x,t) = W(\alpha x + \beta t)$ with $\alpha \ne 0$ and
$\sigma_1^2 = -\beta / \alpha^3$, the coupled PDE `\eqref{ex2eq1}` holds everywhere iff
the traveling-wave ODE `\eqref{ex2eq3}` holds for all $\xi \in \mathbb{R}$. -/
theorem travelingWave_iff_isNonIntegrableMKdVODE
    {α β σ₁ : ℝ} {U V W : ℝ → ℝ} {u v w : ℝ → ℝ → ℝ}
    (hu : ∀ x t, u x t = U (α * x + β * t))
    (hv : ∀ x t, v x t = V (α * x + β * t))
    (hw : ∀ x t, w x t = W (α * x + β * t))
    (hU : ContDiff ℝ 3 U) (hV : ContDiff ℝ 3 V) (hW : ContDiff ℝ 3 W)
    (hα : α ≠ 0) (hσ : σ₁ ^ 2 = -β / α ^ 3) :
    IsNonIntegrableMKdVPDE u v w ↔ ∀ ξ : ℝ, IsNonIntegrableMKdVODE α σ₁ U V W ξ := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hα3 : α ^ 3 ≠ 0 := pow_ne_zero 3 hα
  have hβ : β = -(σ₁ ^ 2 * α ^ 3) := by field_simp [hα3] at hσ; linarith
  have hpt : ∀ x t : ℝ,
      let ξ := α * x + β * t
      (deriv (fun τ ↦ u x τ) t + iteratedDeriv 3 (fun s ↦ u s t) x +
          (6 * u x t ^ 2 * deriv (fun s ↦ u s t) x +
            3 * u x t * v x t * deriv (fun s ↦ w s t) x) =
        α ^ 3 * (iteratedDeriv 3 U ξ - σ₁ ^ 2 * deriv U ξ +
          (6 * U ξ ^ 2 * deriv U ξ + 3 * U ξ * V ξ * deriv W ξ) / α ^ 2)) ∧
      (deriv (fun τ ↦ v x τ) t + iteratedDeriv 3 (fun s ↦ v s t) x +
          (6 * v x t ^ 2 * deriv (fun s ↦ u s t) x +
            3 * v x t * w x t * deriv (fun s ↦ u s t) x) =
        α ^ 3 * (iteratedDeriv 3 V ξ - σ₁ ^ 2 * deriv V ξ +
          (6 * V ξ ^ 2 * deriv U ξ + 3 * V ξ * W ξ * deriv U ξ) / α ^ 2)) ∧
      (deriv (fun τ ↦ w x τ) t + iteratedDeriv 3 (fun s ↦ w s t) x +
          (6 * w x t ^ 2 * deriv (fun s ↦ w s t) x +
            3 * u x t * w x t * deriv (fun s ↦ v s t) x) =
        α ^ 3 * (iteratedDeriv 3 W ξ - σ₁ ^ 2 * deriv W ξ +
          (6 * W ξ ^ 2 * deriv W ξ + 3 * U ξ * W ξ * deriv V ξ) / α ^ 2)) := by
    intro x t ξ
    have ht : ∀ {F : ℝ → ℝ}, ContDiff ℝ 1 F →
        deriv (fun τ ↦ F (α * x + β * τ)) t = β * deriv F ξ := by
      intro F hF
      have hfn : (fun τ ↦ F (α * x + β * τ)) = fun τ ↦ F (β * τ + α * x) := by
        ext τ; rw [add_comm]
      rw [hfn, deriv_comp_affine hF, add_comm]
    simp_rw [hu, hv, hw]
    rw [ht hU1, ht hV1, ht hW1,
      deriv_comp_affine hU1 α (β * t) x, deriv_comp_affine hV1 α (β * t) x,
      deriv_comp_affine hW1 α (β * t) x, iteratedDeriv3_comp_affine hU α (β * t) x,
      iteratedDeriv3_comp_affine hV α (β * t) x, iteratedDeriv3_comp_affine hW α (β * t) x]
    dsimp only [ξ]; rw [hβ]
    refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hα]; ring
  constructor
  · intro hpde ξ
    obtain ⟨h1, h2, h3⟩ := hpde (ξ / α) 0
    obtain ⟨e1, e2, e3⟩ := hpt (ξ / α) 0
    have hξ : α * (ξ / α) + β * 0 = ξ := by field_simp [hα]; ring
    rw [hξ] at e1 e2 e3
    exact ⟨mul_left_cancel₀ hα3 (e1.symm.trans (h1.trans (mul_zero _).symm)),
      mul_left_cancel₀ hα3 (e2.symm.trans (h2.trans (mul_zero _).symm)),
      mul_left_cancel₀ hα3 (e3.symm.trans (h3.trans (mul_zero _).symm))⟩
  · intro hode x t
    obtain ⟨h1, h2, h3⟩ := hode (α * x + β * t)
    obtain ⟨e1, e2, e3⟩ := hpt x t
    exact ⟨e1.trans (by rw [h1, mul_zero]),
      e2.trans (by rw [h2, mul_zero]), e3.trans (by rw [h3, mul_zero])⟩

/-! ### Matrix form, fundamental matrix solutions, and $9 \times 9$ block Wronskian -/

/-- Matrix differential coefficients of $\mathbf{y}^{(3)}(\xi) - \sigma_1^2 \mathbf{y}'(\xi)$
(`\eqref{ex2eq4}`–`\eqref{ex2eq5}`). -/
noncomputable def ex1LinCoeff (σ₁ : ℝ) : Fin 4 → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ -(σ₁ ^ 2) • 1, fun _ ↦ 0]

@[simp]
theorem ex1LinCoeff_apply (σ₁ : ℝ) :
    ex1LinCoeff σ₁ = ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ -(σ₁ ^ 2) • 1, fun _ ↦ 0] := by rfl

/-- Nonlinear differential vector operator $\mathcal{N}[\mathbf{y}](\xi)$ in `\eqref{ex2eq5}`. -/
noncomputable def ex1Nonlin (α : ℝ) (y : ℝ → Fin 3 → ℝ) (ξ : ℝ) : Fin 3 → ℝ :=
  ![-(6 * y ξ 0 ^ 2 * deriv (fun s ↦ y s 0) ξ +
        3 * y ξ 0 * y ξ 1 * deriv (fun s ↦ y s 2) ξ) / α ^ 2,
    -(6 * y ξ 1 ^ 2 * deriv (fun s ↦ y s 0) ξ +
        3 * y ξ 1 * y ξ 2 * deriv (fun s ↦ y s 0) ξ) / α ^ 2,
    -(6 * y ξ 2 ^ 2 * deriv (fun s ↦ y s 2) ξ +
        3 * y ξ 0 * y ξ 2 * deriv (fun s ↦ y s 1) ξ) / α ^ 2]

@[simp]
theorem ex1Nonlin_apply (α : ℝ) (y : ℝ → Fin 3 → ℝ) (ξ : ℝ) :
    ex1Nonlin α y ξ =
      ![-(6 * y ξ 0 ^ 2 * deriv (fun s ↦ y s 0) ξ +
            3 * y ξ 0 * y ξ 1 * deriv (fun s ↦ y s 2) ξ) / α ^ 2,
        -(6 * y ξ 1 ^ 2 * deriv (fun s ↦ y s 0) ξ +
            3 * y ξ 1 * y ξ 2 * deriv (fun s ↦ y s 0) ξ) / α ^ 2,
        -(6 * y ξ 2 ^ 2 * deriv (fun s ↦ y s 2) ξ +
            3 * y ξ 0 * y ξ 2 * deriv (fun s ↦ y s 1) ξ) / α ^ 2] := by rfl

/-- Fundamental $3 \times 3$ matrix solutions `\eqref{ex2eq7}`:
$e^{-\sigma_1 \xi} I_3$, $e^{\sigma_1 \xi} I_3$, and $I_3$. -/
noncomputable def ex1FundMat (σ₁ : ℝ) : Fin 3 → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  ![fun ξ ↦ Real.exp (-σ₁ * ξ) • 1,
    fun ξ ↦ Real.exp (σ₁ * ξ) • 1,
    fun _ ↦ 1]

@[simp]
theorem ex1FundMat_apply (σ₁ : ℝ) :
    ex1FundMat σ₁ =
      ![fun ξ ↦ Real.exp (-σ₁ * ξ) • 1,
        fun ξ ↦ Real.exp (σ₁ * ξ) • 1,
        fun _ ↦ 1] := by rfl

private lemma iteratedDeriv_pi3 {k : ℕ} {f : ℝ → Fin 3 → ℝ} {x : ℝ}
    (hf : ∀ i : Fin 3, ContDiffAt ℝ k (fun t ↦ f t i) x) (j : Fin 3) :
    iteratedDeriv k f x j = iteratedDeriv k (fun t ↦ f t j) x := by
  have hdecomp : f = fun t ↦ ∑ i : Fin 3, f t i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) := by
    ext t i; simp [Pi.single_apply]
  rw [hdecomp, iteratedDeriv_fun_sum fun i _ ↦
    (hf i).smul_const (Pi.single i (1 : ℝ) : Fin 3 → ℝ), Finset.sum_apply,
    Finset.sum_eq_single j]
  · rw [iteratedDeriv_smul_const (hf j)]; simp [Pi.single_apply]
  · intro i _ hij; rw [iteratedDeriv_smul_const (hf i)]; simp [hij]
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim

private lemma lin_ex1LinCoeff_apply (σ₁ : ℝ) {y : ℝ → Fin 3 → ℝ} {ξ : ℝ}
    (hy : ∀ i : Fin 3, ContDiffAt ℝ 3 (fun t ↦ y t i) ξ) (i : Fin 3) :
    linearMatrixODE 3 3 (ex1LinCoeff σ₁) y ξ i =
      iteratedDeriv 3 (fun s ↦ y s i) ξ - σ₁ ^ 2 * deriv (fun s ↦ y s i) ξ := by
  rw [linearMatrixODE_apply, Fin.sum_univ_four]
  have hd3 : ∀ j : Fin 3, iteratedDeriv 3 y ξ j = iteratedDeriv 3 (fun s ↦ y s j) ξ :=
    iteratedDeriv_pi3 hy
  have hd1 : ∀ j : Fin 3, deriv y ξ j = deriv (fun s ↦ y s j) ξ := fun j ↦ by
    rw [← iteratedDeriv_one, iteratedDeriv_pi3 (fun a ↦ (hy a).of_le (by norm_num)) j,
      iteratedDeriv_one]
  fin_cases i <;>
    simp [ex1LinCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd3, hd1] <;> ring

private lemma eq_neg_div_iff_add_zero (a b c : ℝ) : a = -b / c ↔ a + b / c = 0 := by
  rw [neg_div, eq_neg_iff_add_eq_zero]

private lemma vec3_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

/-- Matrix equivalence `\eqref{ex2eq4}`: for $C^3$ components at $\xi$,
$\hat{\mathcal{L}}[\mathbf{y}](\xi) = \mathcal{N}[\mathbf{y}](\xi)$ for
$\mathbf{y}(\xi) = [U(\xi), V(\xi), W(\xi)]^T$ iff `IsNonIntegrableMKdVODE α σ₁ U V W ξ`. -/
theorem ex1MatrixForm_iff (α σ₁ : ℝ) {U V W : ℝ → ℝ} {ξ : ℝ}
    (hU : ContDiffAt ℝ 3 U ξ) (hV : ContDiffAt ℝ 3 V ξ) (hW : ContDiffAt ℝ 3 W ξ) :
    linearMatrixODE 3 3 (ex1LinCoeff σ₁) (fun s ↦ ![U s, V s, W s]) ξ =
      ex1Nonlin α (fun s ↦ ![U s, V s, W s]) ξ ↔
    IsNonIntegrableMKdVODE α σ₁ U V W ξ := by
  have hy : ∀ i : Fin 3, ContDiffAt ℝ 3 (fun s ↦ ![U s, V s, W s] i) ξ := fun i ↦ by
    fin_cases i <;> assumption
  rw [funext_iff, isNonIntegrableMKdVODE_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [lin_ex1LinCoeff_apply σ₁ hy, ex1Nonlin_apply, vec3_zero, vec3_one, vec3_two,
      eq_neg_div_iff_add_zero] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩ i
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp only [lin_ex1LinCoeff_apply σ₁ hy, ex1Nonlin_apply, vec3_zero, vec3_one, vec3_two,
        eq_neg_div_iff_add_zero] <;>
      assumption

private lemma deriv_mul_exp (c r : ℝ) :
    deriv (fun ξ : ℝ ↦ c * Real.exp (r * ξ)) = fun ξ ↦ (c * r) * Real.exp (r * ξ) := by
  ext ξ
  have h : HasDerivAt (fun x : ℝ ↦ c * Real.exp (r * x))
      (c * (Real.exp (r * ξ) * (r * 1))) ξ :=
    ((hasDerivAt_id' ξ).const_mul r).exp.const_mul c
  rw [h.deriv]; ring

private lemma iteratedDeriv_mul_exp (n : ℕ) (c r : ℝ) :
    iteratedDeriv n (fun ξ : ℝ ↦ c * Real.exp (r * ξ)) =
      fun ξ ↦ (c * r ^ n) * Real.exp (r * ξ) := by
  induction n generalizing c with
  | zero => ext ξ; simp
  | succ n ih => ext ξ; rw [iteratedDeriv_succ, ih, deriv_mul_exp]; ring

private lemma iteratedDeriv_exp_mul (n : ℕ) (r ξ : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ Real.exp (r * x)) ξ = r ^ n * Real.exp (r * ξ) := by
  simpa only [one_mul] using congr_fun (iteratedDeriv_mul_exp n 1 r) ξ

private lemma matIteratedDeriv_smul_one {m k : ℕ} (f : ℝ → ℝ) (x : ℝ) :
    matIteratedDeriv m k (fun t ↦ f t • (1 : Matrix (Fin m) (Fin m) ℝ)) x =
      iteratedDeriv k f x • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  rw [matIteratedDeriv_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · cases k <;> simp [hij]

private lemma ex1LinCoeff_eval (σ₁ : ℝ) (Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ξ : ℝ) :
    linearMatrixODEMat 3 3 (ex1LinCoeff σ₁) Y ξ =
      matIteratedDeriv 3 3 Y ξ - (σ₁ ^ 2) • matIteratedDeriv 3 1 Y ξ := by
  rw [linearMatrixODEMat_apply, Fin.sum_univ_four]
  simp only [ex1LinCoeff_apply]
  have h0 : ![fun _ : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ), fun _ ↦ 0,
      fun _ ↦ -(σ₁ ^ 2) • 1, fun _ ↦ 0] 0 ξ = 1 := rfl
  have h1 : ![fun _ : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ), fun _ ↦ 0,
      fun _ ↦ -(σ₁ ^ 2) • 1, fun _ ↦ 0] 1 ξ = 0 := rfl
  have h2 : ![fun _ : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ), fun _ ↦ 0,
      fun _ ↦ -(σ₁ ^ 2) • 1, fun _ ↦ 0] 2 ξ = -(σ₁ ^ 2) • 1 := rfl
  have h3 : ![fun _ : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ), fun _ ↦ 0,
      fun _ ↦ -(σ₁ ^ 2) • 1, fun _ ↦ 0] 3 ξ = 0 := rfl
  rw [h0, h1, h2, h3]; simp [sub_eq_add_neg]

private lemma ex1FundMat_exp_solves (σ₁ r ξ : ℝ) (hr : r ^ 2 = σ₁ ^ 2) :
    matIteratedDeriv 3 3 (fun t ↦ Real.exp (r * t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ -
      σ₁ ^ 2 • matIteratedDeriv 3 1 (fun t ↦ Real.exp (r * t) • 1) ξ = 0 := by
  rw [matIteratedDeriv_smul_one, matIteratedDeriv_smul_one, iteratedDeriv_exp_mul,
    iteratedDeriv_exp_mul, smul_smul, ← sub_smul]
  have hzero : r ^ 3 * Real.exp (r * ξ) - σ₁ ^ 2 * (r ^ 1 * Real.exp (r * ξ)) = 0 := by
    calc r ^ 3 * Real.exp (r * ξ) - σ₁ ^ 2 * (r ^ 1 * Real.exp (r * ξ))
        = (r ^ 2 - σ₁ ^ 2) * r * Real.exp (r * ξ) := by ring
      _ = 0 := by rw [hr]; ring
  rw [hzero, zero_smul]

/-- Each fundamental matrix solution in `ex1FundMat` solves
$\hat{\mathcal{L}}_{\mathrm{mat}}[\tilde{\mathbf{y}}_l](\xi) = 0$. -/
theorem ex1FundMat_solves (σ₁ : ℝ) (l : Fin 3) (ξ : ℝ) :
    linearMatrixODEMat 3 3 (ex1LinCoeff σ₁) (ex1FundMat σ₁ l) ξ = 0 := by
  rw [ex1LinCoeff_eval]
  fin_cases l
  · exact ex1FundMat_exp_solves σ₁ (-σ₁) ξ (by ring)
  · exact ex1FundMat_exp_solves σ₁ σ₁ ξ rfl
  · have h1 : (fun _ : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by ext; simp
    change matIteratedDeriv 3 3 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ -
      σ₁ ^ 2 • matIteratedDeriv 3 1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ = 0
    rw [h1, matIteratedDeriv_smul_one, matIteratedDeriv_smul_one, iteratedDeriv_const,
      iteratedDeriv_const]; simp

/-- Determinant of the $9 \times 9$ block Wronskian matrix `\eqref{eq2p10}` of `ex1FundMat`:
$\det \mathcal{W}(\xi) = -8\sigma_1^9$. -/
theorem ex1BlockWronskian_det (σ₁ ξ : ℝ) :
    Matrix.det (blockWronskian 3 3 (ex1FundMat σ₁) ξ) = -8 * σ₁ ^ 9 := by
  let W3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r l ↦ match l with
    | 0 => (-σ₁) ^ r.val * Real.exp (-σ₁ * ξ)
    | 1 => σ₁ ^ r.val * Real.exp (σ₁ * ξ)
    | 2 => if r.val = 0 then 1 else 0
  have hW3 : Matrix.det W3 = -2 * σ₁ ^ 3 := by
    rw [Matrix.det_fin_three]
    simp only [W3, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, one_mul, ↓reduceIte, Nat.add_one_ne_zero]
    have hexp : Real.exp (-σ₁ * ξ) * Real.exp (σ₁ * ξ) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc _ = -2 * σ₁ ^ 3 * (Real.exp (-σ₁ * ξ) * Real.exp (σ₁ * ξ)) := by ring
      _ = -2 * σ₁ ^ 3 := by rw [hexp, mul_one]
  have hneg : (fun t ↦ Real.exp (-(σ₁ * t))) = fun t ↦ Real.exp (-σ₁ * t) := by
    ext t; rw [neg_mul]
  have hblk : blockWronskian 3 3 (ex1FundMat σ₁) ξ =
      Matrix.blockDiagonal (fun _ : Fin 3 ↦ W3) := by
    ext ⟨r, i⟩ ⟨l, j⟩
    simp only [blockWronskian_apply, matIteratedDeriv_apply, Matrix.blockDiagonal_apply]
    split_ifs with hij
    · subst hij
      fin_cases l
      · simp [W3, ex1FundMat, hneg, iteratedDeriv_exp_mul]
      · simp [W3, ex1FundMat, iteratedDeriv_exp_mul]
      · fin_cases r
        · simp [W3, ex1FundMat]
        · simp [W3, ex1FundMat]
        · simp [W3, ex1FundMat, iteratedDeriv_const]
    · have h0 : (fun t ↦ ex1FundMat σ₁ l t i j) = fun _ ↦ 0 := by
        ext t; fin_cases l <;> simp [ex1FundMat, Matrix.one_apply_ne hij]
      rw [h0]; cases r.val <;> simp
  rw [hblk, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_fin, hW3]; ring

/-- For $\sigma_1 \ne 0$, the $9 \times 9$ block Wronskian of `ex1FundMat` is nonsingular. -/
theorem ex1BlockWronskian_det_ne_zero {σ₁ : ℝ} (hσ : σ₁ ≠ 0) (ξ : ℝ) :
    Matrix.det (blockWronskian 3 3 (ex1FundMat σ₁) ξ) ≠ 0 := by
  rw [ex1BlockWronskian_det]; exact mul_ne_zero (by norm_num) (pow_ne_zero 9 hσ)

private lemma ex1Case_bc_aux {σ₁ : ℝ} (hσ : 0 < σ₁) (c₀ c₁ c₂ : Fin 3 → ℝ) :
    Tendsto (fun ξ ↦ Real.exp (-σ₁ * ξ) • c₀ + Real.exp (σ₁ * ξ) • c₁ + c₂) atBot (nhds 0) ↔
      c₀ = 0 ∧ c₂ = 0 := by
  have hexp : Tendsto (fun ξ ↦ Real.exp (σ₁ * ξ)) atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hσ tendsto_id)
  constructor
  · intro hT
    have hc : ∀ i : Fin 3, c₀ i = 0 ∧ c₂ i = 0 := fun i ↦ by
      have hi : Tendsto (fun ξ ↦
          Real.exp (-σ₁ * ξ) * c₀ i + Real.exp (σ₁ * ξ) * c₁ i + c₂ i) atBot (nhds 0) := by
        convert (continuous_apply i).continuousAt.tendsto.comp hT using 2; simp
      have hsub : Tendsto (fun ξ ↦ Real.exp (-σ₁ * ξ) * c₀ i + c₂ i) atBot (nhds 0) := by
        convert hi.sub (hexp.mul_const (c₁ i)) using 1
        · ext ξ; ring
        · simp
      have heq : (fun ξ ↦ (Real.exp (-σ₁ * ξ) * c₀ i + c₂ i) * Real.exp (σ₁ * ξ)) =
          fun ξ ↦ c₀ i + Real.exp (σ₁ * ξ) * c₂ i := by
        ext ξ
        have hex : Real.exp (-σ₁ * ξ) * Real.exp (σ₁ * ξ) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        linear_combination (c₀ i) * hex
      have hlim : Tendsto (fun ξ ↦ c₀ i + Real.exp (σ₁ * ξ) * c₂ i) atBot (nhds (c₀ i)) := by
        simpa using tendsto_const_nhds.add (hexp.mul_const (c₂ i))
      have hc0 : c₀ i = 0 := tendsto_nhds_unique (heq ▸ hlim) (by simpa using hsub.mul hexp)
      have hc2 : c₂ i = 0 := by
        simp only [hc0, mul_zero, zero_add] at hsub
        exact tendsto_nhds_unique tendsto_const_nhds hsub
      exact ⟨hc0, hc2⟩
    exact ⟨funext fun i ↦ (hc i).1, funext fun i ↦ (hc i).2⟩
  · rintro ⟨hc0, hc2⟩
    simp only [hc0, hc2, smul_zero, zero_add, add_zero]
    simpa using hexp.smul_const c₁

/-- Case 1 boundary condition (`mvp.tex:288-295`): for $\sigma_1 > 0$, a homogeneous
combination $\sum_l \tilde{\mathbf{y}}_l(\xi) \mathbf{c}_l$ vanishes as $\xi \to -\infty$ iff
$\mathbf{c}_0 = 0$ and $\mathbf{c}_2 = 0$. -/
theorem ex1Case1_bc_iff {σ₁ : ℝ} (hσ : 0 < σ₁) (c : Fin 3 → Fin 3 → ℝ) :
    Tendsto (fun ξ ↦ ∑ l : Fin 3, (ex1FundMat σ₁ l ξ).mulVec (c l)) atBot (nhds 0) ↔
      c 0 = 0 ∧ c 2 = 0 := by
  have hsum : ∀ ξ : ℝ, (∑ l : Fin 3, (ex1FundMat σ₁ l ξ).mulVec (c l)) =
      Real.exp (-σ₁ * ξ) • c 0 + Real.exp (σ₁ * ξ) • c 1 + c 2 := fun ξ ↦ by
    rw [Fin.sum_univ_three]
    simp only [ex1FundMat_apply, vec3_zero, vec3_one, vec3_two, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  simp_rw [hsum]; exact ex1Case_bc_aux hσ (c 0) (c 1) (c 2)

/-- Case 2 boundary condition (`mvp.tex:514-515`): for $\sigma_1 > 0$, a homogeneous
combination $\sum_l \tilde{\mathbf{y}}_l(\xi) \mathbf{c}_l$ vanishes as $\xi \to +\infty$ iff
$\mathbf{c}_1 = 0$ and $\mathbf{c}_2 = 0$. -/
theorem ex1Case2_bc_iff {σ₁ : ℝ} (hσ : 0 < σ₁) (c : Fin 3 → Fin 3 → ℝ) :
    Tendsto (fun ξ ↦ ∑ l : Fin 3, (ex1FundMat σ₁ l ξ).mulVec (c l)) atTop (nhds 0) ↔
      c 1 = 0 ∧ c 2 = 0 := by
  have hsum : ∀ ξ : ℝ, (∑ l : Fin 3, (ex1FundMat σ₁ l (-ξ)).mulVec (c l)) =
      Real.exp (-σ₁ * ξ) • c 1 + Real.exp (σ₁ * ξ) • c 0 + c 2 := fun ξ ↦ by
    rw [Fin.sum_univ_three]
    simp only [ex1FundMat_apply, vec3_zero, vec3_one, vec3_two, Matrix.smul_mulVec,
      Matrix.one_mulVec, neg_mul, mul_neg, neg_neg]
    abel
  have hcomp :
      Tendsto (fun ξ ↦ ∑ l : Fin 3, (ex1FundMat σ₁ l ξ).mulVec (c l)) atTop (nhds 0) ↔
      Tendsto (fun ξ ↦ ∑ l : Fin 3, (ex1FundMat σ₁ l (-ξ)).mulVec (c l)) atBot (nhds 0) :=
    ⟨fun h ↦ h.comp Filter.tendsto_neg_atBot_atTop,
     fun h ↦ by simpa [Function.comp_def] using h.comp Filter.tendsto_neg_atTop_atBot⟩
  simp_rw [hsum] at hcomp
  exact hcomp.trans (ex1Case_bc_aux hσ (c 1) (c 0) (c 2))

/-! ### MMVP series terms `\eqref{ex2eq10}` and linearized Adomian recurrence -/

/-- Leading term $\mathbf{y}_0(\xi)$ (`\eqref{ex2eq10}`) for Case 1 boundary conditions. -/
noncomputable def ex1Term0 (σ₁ c₁ c₂ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![c₁ * Real.exp (σ₁ * ξ), c₂ * Real.exp (σ₁ * ξ), c₃ * Real.exp (σ₁ * ξ)]

@[simp]
theorem ex1Term0_apply (σ₁ c₁ c₂ c₃ ξ : ℝ) :
    ex1Term0 σ₁ c₁ c₂ c₃ ξ =
      ![c₁ * Real.exp (σ₁ * ξ), c₂ * Real.exp (σ₁ * ξ), c₃ * Real.exp (σ₁ * ξ)] := by rfl

/-- First MMVP correction term $\mathbf{y}_1(\xi)$ (`\eqref{ex2eq10}`). -/
noncomputable def ex1Term1 (α σ₁ c₁ c₂ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![-(c₁ * (2 * c₁ ^ 2 + c₂ * c₃)) / (8 * α ^ 2 * σ₁ ^ 2) * Real.exp (3 * σ₁ * ξ),
    -(c₁ * c₂ * (2 * c₂ + c₃)) / (8 * α ^ 2 * σ₁ ^ 2) * Real.exp (3 * σ₁ * ξ),
    -(c₃ * (2 * c₃ ^ 2 + c₁ * c₂)) / (8 * α ^ 2 * σ₁ ^ 2) * Real.exp (3 * σ₁ * ξ)]

@[simp]
theorem ex1Term1_apply (α σ₁ c₁ c₂ c₃ ξ : ℝ) :
    ex1Term1 α σ₁ c₁ c₂ c₃ ξ =
      ![-(c₁ * (2 * c₁ ^ 2 + c₂ * c₃)) / (8 * α ^ 2 * σ₁ ^ 2) * Real.exp (3 * σ₁ * ξ),
        -(c₁ * c₂ * (2 * c₂ + c₃)) / (8 * α ^ 2 * σ₁ ^ 2) * Real.exp (3 * σ₁ * ξ),
        -(c₃ * (2 * c₃ ^ 2 + c₁ * c₂)) / (8 * α ^ 2 * σ₁ ^ 2) * Real.exp (3 * σ₁ * ξ)] := by rfl

/-- Second MMVP correction term $\mathbf{y}_2(\xi)$ (`\eqref{ex2eq10}`). -/
noncomputable def ex1Term2 (α σ₁ c₁ c₂ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![c₁ * (20 * c₁ ^ 4 + 12 * c₂ * c₃ * c₁ ^ 2 + c₂ * c₃ * (5 * c₂ + c₃) * c₁ +
        c₂ * c₃ ^ 2 * (c₂ + 6 * c₃)) / (320 * α ^ 4 * σ₁ ^ 4) * Real.exp (5 * σ₁ * ξ),
    c₁ * c₂ * (6 * (2 * c₂ + c₃) * c₁ ^ 2 + (8 * c₂ ^ 2 + 7 * c₃ * c₂ + c₃ ^ 2) * c₁ +
        c₃ * (6 * c₂ ^ 2 + 3 * c₃ * c₂ + 2 * c₃ ^ 2)) / (320 * α ^ 4 * σ₁ ^ 4) *
      Real.exp (5 * σ₁ * ξ),
    c₃ * (20 * c₃ ^ 4 + c₁ * c₂ * (c₂ + 12 * c₃) * c₃ + 2 * c₁ ^ 3 * c₂ +
        c₁ ^ 2 * c₂ * (7 * c₂ + 3 * c₃)) / (320 * α ^ 4 * σ₁ ^ 4) * Real.exp (5 * σ₁ * ξ)]

@[simp]
theorem ex1Term2_apply (α σ₁ c₁ c₂ c₃ ξ : ℝ) :
    ex1Term2 α σ₁ c₁ c₂ c₃ ξ =
      ![c₁ * (20 * c₁ ^ 4 + 12 * c₂ * c₃ * c₁ ^ 2 + c₂ * c₃ * (5 * c₂ + c₃) * c₁ +
            c₂ * c₃ ^ 2 * (c₂ + 6 * c₃)) / (320 * α ^ 4 * σ₁ ^ 4) * Real.exp (5 * σ₁ * ξ),
        c₁ * c₂ * (6 * (2 * c₂ + c₃) * c₁ ^ 2 + (8 * c₂ ^ 2 + 7 * c₃ * c₂ + c₃ ^ 2) * c₁ +
            c₃ * (6 * c₂ ^ 2 + 3 * c₃ * c₂ + 2 * c₃ ^ 2)) / (320 * α ^ 4 * σ₁ ^ 4) *
          Real.exp (5 * σ₁ * ξ),
        c₃ * (20 * c₃ ^ 4 + c₁ * c₂ * (c₂ + 12 * c₃) * c₃ + 2 * c₁ ^ 3 * c₂ +
            c₁ ^ 2 * c₂ * (7 * c₂ + 3 * c₃)) / (320 * α ^ 4 * σ₁ ^ 4) *
          Real.exp (5 * σ₁ * ξ)] := by rfl

/-- Third MMVP correction term $\mathbf{y}_3(\xi)$ (`\eqref{ex2eq10}`). -/
noncomputable def ex1Term3 (α σ₁ c₁ c₂ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![-(c₁ * (560 * c₁ ^ 6 + 468 * c₂ * c₃ * c₁ ^ 4 + 2 * c₂ * c₃ * (71 * c₂ + 15 * c₃) * c₁ ^ 3 +
        c₂ * c₃ * (73 * c₂ ^ 2 + 133 * c₃ * c₂ + 145 * c₃ ^ 2) * c₁ ^ 2 +
        c₂ * c₃ ^ 2 * (41 * c₂ ^ 2 + 129 * c₃ * c₂ + 32 * c₃ ^ 2) * c₁ +
        c₂ * c₃ ^ 3 * (c₂ ^ 2 + 36 * c₃ * c₂ + 100 * c₃ ^ 2))) /
      (35840 * α ^ 6 * σ₁ ^ 6) * Real.exp (7 * σ₁ * ξ),
    -(c₁ * c₂ * (100 * (2 * c₂ + c₃) * c₁ ^ 4 +
        4 * (72 * c₂ ^ 2 + 62 * c₃ * c₂ + 9 * c₃ ^ 2) * c₁ ^ 3 +
        (72 * c₂ ^ 3 + 213 * c₃ * c₂ ^ 2 + 89 * c₃ ^ 2 * c₂ + 61 * c₃ ^ 3) * c₁ ^ 2 +
        c₃ * (194 * c₂ ^ 3 + 159 * c₃ * c₂ ^ 2 + 63 * c₃ ^ 2 * c₂ + 12 * c₃ ^ 3) * c₁ +
        5 * c₃ ^ 2 * (2 * c₂ ^ 3 + 13 * c₃ * c₂ ^ 2 + 12 * c₃ ^ 2 * c₂ + 4 * c₃ ^ 3))) /
      (35840 * α ^ 6 * σ₁ ^ 6) * Real.exp (7 * σ₁ * ξ),
    -(c₃ * (560 * c₃ ^ 6 + c₁ * c₂ * (c₂ ^ 2 + 30 * c₃ * c₂ + 468 * c₃ ^ 2) * c₃ ^ 2 +
        c₁ ^ 2 * c₂ * (71 * c₂ ^ 2 + 271 * c₃ * c₂ + 82 * c₃ ^ 2) * c₃ +
        20 * c₁ ^ 5 * c₂ + 12 * c₁ ^ 4 * c₂ * (11 * c₂ + 5 * c₃) +
        c₁ ^ 3 * c₂ * (77 * c₂ ^ 2 + 65 * c₃ * c₂ + 53 * c₃ ^ 2))) /
      (35840 * α ^ 6 * σ₁ ^ 6) * Real.exp (7 * σ₁ * ξ)]

@[simp]
theorem ex1Term3_apply (α σ₁ c₁ c₂ c₃ ξ : ℝ) :
    ex1Term3 α σ₁ c₁ c₂ c₃ ξ =
      ![-(c₁ * (560 * c₁ ^ 6 + 468 * c₂ * c₃ * c₁ ^ 4 +
            2 * c₂ * c₃ * (71 * c₂ + 15 * c₃) * c₁ ^ 3 +
            c₂ * c₃ * (73 * c₂ ^ 2 + 133 * c₃ * c₂ + 145 * c₃ ^ 2) * c₁ ^ 2 +
            c₂ * c₃ ^ 2 * (41 * c₂ ^ 2 + 129 * c₃ * c₂ + 32 * c₃ ^ 2) * c₁ +
            c₂ * c₃ ^ 3 * (c₂ ^ 2 + 36 * c₃ * c₂ + 100 * c₃ ^ 2))) /
          (35840 * α ^ 6 * σ₁ ^ 6) * Real.exp (7 * σ₁ * ξ),
        -(c₁ * c₂ * (100 * (2 * c₂ + c₃) * c₁ ^ 4 +
            4 * (72 * c₂ ^ 2 + 62 * c₃ * c₂ + 9 * c₃ ^ 2) * c₁ ^ 3 +
            (72 * c₂ ^ 3 + 213 * c₃ * c₂ ^ 2 + 89 * c₃ ^ 2 * c₂ + 61 * c₃ ^ 3) * c₁ ^ 2 +
            c₃ * (194 * c₂ ^ 3 + 159 * c₃ * c₂ ^ 2 + 63 * c₃ ^ 2 * c₂ + 12 * c₃ ^ 3) * c₁ +
            5 * c₃ ^ 2 * (2 * c₂ ^ 3 + 13 * c₃ * c₂ ^ 2 + 12 * c₃ ^ 2 * c₂ + 4 * c₃ ^ 3))) /
          (35840 * α ^ 6 * σ₁ ^ 6) * Real.exp (7 * σ₁ * ξ),
        -(c₃ * (560 * c₃ ^ 6 + c₁ * c₂ * (c₂ ^ 2 + 30 * c₃ * c₂ + 468 * c₃ ^ 2) * c₃ ^ 2 +
            c₁ ^ 2 * c₂ * (71 * c₂ ^ 2 + 271 * c₃ * c₂ + 82 * c₃ ^ 2) * c₃ +
            20 * c₁ ^ 5 * c₂ + 12 * c₁ ^ 4 * c₂ * (11 * c₂ + 5 * c₃) +
            c₁ ^ 3 * c₂ * (77 * c₂ ^ 2 + 65 * c₃ * c₂ + 53 * c₃ ^ 2))) /
          (35840 * α ^ 6 * σ₁ ^ 6) * Real.exp (7 * σ₁ * ξ)] := by rfl

/-- Sequence of MMVP series terms $(\mathbf{y}_0, \mathbf{y}_1, \mathbf{y}_2, \mathbf{y}_3,
\dots)$. -/
noncomputable def ex1SeriesVec (α σ₁ c₁ c₂ c₃ : ℝ) : ℕ → ℝ → Fin 3 → ℝ
  | 0 => ex1Term0 σ₁ c₁ c₂ c₃
  | 1 => ex1Term1 α σ₁ c₁ c₂ c₃
  | 2 => ex1Term2 α σ₁ c₁ c₂ c₃
  | 3 => ex1Term3 α σ₁ c₁ c₂ c₃
  | _ + 4 => fun _ ↦ 0

@[simp] theorem ex1SeriesVec_zero (α σ₁ c₁ c₂ c₃ : ℝ) :
    ex1SeriesVec α σ₁ c₁ c₂ c₃ 0 = ex1Term0 σ₁ c₁ c₂ c₃ := by rfl
@[simp] theorem ex1SeriesVec_one (α σ₁ c₁ c₂ c₃ : ℝ) :
    ex1SeriesVec α σ₁ c₁ c₂ c₃ 1 = ex1Term1 α σ₁ c₁ c₂ c₃ := by rfl
@[simp] theorem ex1SeriesVec_two (α σ₁ c₁ c₂ c₃ : ℝ) :
    ex1SeriesVec α σ₁ c₁ c₂ c₃ 2 = ex1Term2 α σ₁ c₁ c₂ c₃ := by rfl
@[simp] theorem ex1SeriesVec_three (α σ₁ c₁ c₂ c₃ : ℝ) :
    ex1SeriesVec α σ₁ c₁ c₂ c₃ 3 = ex1Term3 α σ₁ c₁ c₂ c₃ := by rfl
@[simp] theorem ex1SeriesVec_add_four (α σ₁ c₁ c₂ c₃ : ℝ) (k : ℕ) :
    ex1SeriesVec α σ₁ c₁ c₂ c₃ (k + 4) = fun _ ↦ 0 := by rfl

/-- The $k$-th Adomian polynomial $\mathcal{A}_k(\xi)$ (`\eqref{eq1p5}`) for `ex1Nonlin`. -/
noncomputable def ex1AdomianTerm (α : ℝ) (y : ℕ → ℝ → Fin 3 → ℝ) (k : ℕ) (ξ : ℝ) : Fin 3 → ℝ :=
  ((k.factorial : ℝ)⁻¹) •
    iteratedDeriv k
      (fun ε : ℝ ↦
        ex1Nonlin α (fun s ↦ ∑ l ∈ Finset.range (k + 1), (ε ^ l) • y l s) ξ) 0

theorem ex1AdomianTerm_apply (α : ℝ) (y : ℕ → ℝ → Fin 3 → ℝ) (k : ℕ) (ξ : ℝ) :
    ex1AdomianTerm α y k ξ =
      ((k.factorial : ℝ)⁻¹) •
        iteratedDeriv k
          (fun ε : ℝ ↦
            ex1Nonlin α (fun s ↦ ∑ l ∈ Finset.range (k + 1), (ε ^ l) • y l s) ξ) 0 := by rfl

private lemma lin_exp_mode (σ₁ c r ξ : ℝ) :
    iteratedDeriv 3 (fun s ↦ c * Real.exp (r * s)) ξ -
      σ₁ ^ 2 * deriv (fun s ↦ c * Real.exp (r * s)) ξ =
    c * (r ^ 3 - σ₁ ^ 2 * r) * Real.exp (r * ξ) := by
  rw [iteratedDeriv_mul_exp, deriv_mul_exp]; ring

private lemma diffAt_mul_exp (c r ξ : ℝ) :
    DifferentiableAt ℝ (fun s ↦ c * Real.exp (r * s)) ξ :=
  DifferentiableAt.const_mul
    (Real.differentiable_exp.differentiableAt.comp ξ (differentiableAt_id.const_mul r)) c

private lemma contDiffAt_mul_exp (c r ξ : ℝ) :
    ContDiffAt ℝ 3 (fun s ↦ c * Real.exp (r * s)) ξ :=
  contDiffAt_const.mul
    (Real.contDiff_exp.contDiffAt.comp ξ (contDiffAt_const.mul contDiffAt_id))

private lemma contDiffAt_sextic (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) (k : ℕ) :
    ContDiffAt ℝ k (fun ε : ℝ ↦ a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3 +
      a₄ * ε ^ 4 + a₅ * ε ^ 5 + a₆ * ε ^ 6) 0 :=
  (((((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
    (contDiffAt_const.mul (contDiffAt_id.pow 2))).add
    (contDiffAt_const.mul (contDiffAt_id.pow 3))).add
    (contDiffAt_const.mul (contDiffAt_id.pow 4))).add
    (contDiffAt_const.mul (contDiffAt_id.pow 5))).add
    (contDiffAt_const.mul (contDiffAt_id.pow 6))

private lemma deriv_sextic_poly (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    deriv (fun ε : ℝ ↦ a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3 +
        a₄ * ε ^ 4 + a₅ * ε ^ 5 + a₆ * ε ^ 6) =
      fun ε : ℝ ↦ a₁ + 2 * a₂ * ε + 3 * a₃ * ε ^ 2 +
        4 * a₄ * ε ^ 3 + 5 * a₅ * ε ^ 4 + 6 * a₆ * ε ^ 5 := by
  ext ε
  have h := ((((((hasDerivAt_const ε a₀).fun_add ((hasDerivAt_id' ε).const_mul a₁)).fun_add
    ((hasDerivAt_pow 2 ε).const_mul a₂)).fun_add
    ((hasDerivAt_pow 3 ε).const_mul a₃)).fun_add
    ((hasDerivAt_pow 4 ε).const_mul a₄)).fun_add
    ((hasDerivAt_pow 5 ε).const_mul a₅)).fun_add
    ((hasDerivAt_pow 6 ε).const_mul a₆)
  rw [h.deriv]; ring

private lemma iteratedDeriv1_sextic_zero (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    iteratedDeriv 1 (fun ε : ℝ ↦ a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3 +
        a₄ * ε ^ 4 + a₅ * ε ^ 5 + a₆ * ε ^ 6) 0 = a₁ := by
  rw [iteratedDeriv_one, deriv_sextic_poly]; ring

private lemma iteratedDeriv2_sextic_zero (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    iteratedDeriv 2 (fun ε : ℝ ↦ a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3 +
        a₄ * ε ^ 4 + a₅ * ε ^ 5 + a₆ * ε ^ 6) 0 = 2 * a₂ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_sextic_poly]
  have h := congr_fun (deriv_sextic_poly a₁ (2 * a₂) (3 * a₃) (4 * a₄) (5 * a₅) (6 * a₆) 0) 0
  simpa using h

private lemma nonlin_quad_expand
    (α f₀ f₁ f₂ g₀ g₁ g₂ p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : ℝ) :
    (fun ε : ℝ ↦
      -(6 * (f₀ + ε * f₁ + ε ^ 2 * f₂) ^ 2 * (g₀ + ε * g₁ + ε ^ 2 * g₂) +
        3 * (p₀ + ε * p₁ + ε ^ 2 * p₂) * (q₀ + ε * q₁ + ε ^ 2 * q₂) *
          (r₀ + ε * r₁ + ε ^ 2 * r₂)) / α ^ 2) =
    fun ε : ℝ ↦
      -(6 * f₀ ^ 2 * g₀ + 3 * p₀ * q₀ * r₀) / α ^ 2 +
      (-(6 * (f₀ ^ 2 * g₁ + 2 * f₀ * f₁ * g₀) +
        3 * (p₀ * q₀ * r₁ + (p₀ * q₁ + p₁ * q₀) * r₀)) / α ^ 2) * ε +
      (-(6 * (f₀ ^ 2 * g₂ + 2 * f₀ * f₁ * g₁ + (2 * f₀ * f₂ + f₁ ^ 2) * g₀) +
        3 * (p₀ * q₀ * r₂ + (p₀ * q₁ + p₁ * q₀) * r₁ +
          (p₀ * q₂ + p₁ * q₁ + p₂ * q₀) * r₀)) / α ^ 2) * ε ^ 2 +
      (-(6 * (2 * f₀ * f₁ * g₂ + (2 * f₀ * f₂ + f₁ ^ 2) * g₁ + 2 * f₁ * f₂ * g₀) +
        3 * ((p₀ * q₁ + p₁ * q₀) * r₂ + (p₀ * q₂ + p₁ * q₁ + p₂ * q₀) * r₁ +
          (p₁ * q₂ + p₂ * q₁) * r₀)) / α ^ 2) * ε ^ 3 +
      (-(6 * ((2 * f₀ * f₂ + f₁ ^ 2) * g₂ + 2 * f₁ * f₂ * g₁ + f₂ ^ 2 * g₀) +
        3 * ((p₀ * q₂ + p₁ * q₁ + p₂ * q₀) * r₂ + (p₁ * q₂ + p₂ * q₁) * r₁ +
          p₂ * q₂ * r₀)) / α ^ 2) * ε ^ 4 +
      (-(6 * (2 * f₁ * f₂ * g₂ + f₂ ^ 2 * g₁) +
        3 * ((p₁ * q₂ + p₂ * q₁) * r₂ + p₂ * q₂ * r₁)) / α ^ 2) * ε ^ 5 +
      (-(6 * (f₂ ^ 2 * g₂) + 3 * (p₂ * q₂ * r₂)) / α ^ 2) * ε ^ 6 := by
  ext ε; ring

private lemma exp_nat_mul_eq (n : ℕ) (σ₁ ξ : ℝ) :
    Real.exp ((n : ℝ) * σ₁ * ξ) = Real.exp (σ₁ * ξ) ^ n := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma ex1_deriv_range2 (α σ₁ c₁ c₂ c₃ ξ : ℝ) (i : Fin 3) (ε : ℝ) :
    deriv (fun s ↦ (∑ l ∈ Finset.range 2, (ε ^ l) • ex1SeriesVec α σ₁ c₁ c₂ c₃ l s) i) ξ =
      deriv (fun s ↦ ex1Term0 σ₁ c₁ c₂ c₃ s i) ξ +
        ε * deriv (fun s ↦ ex1Term1 α σ₁ c₁ c₂ c₃ s i) ξ + ε ^ 2 * 0 := by
  have hfun : (fun s ↦ (∑ l ∈ Finset.range 2, (ε ^ l) • ex1SeriesVec α σ₁ c₁ c₂ c₃ l s) i) =
      fun s ↦ ex1Term0 σ₁ c₁ c₂ c₃ s i + ε * ex1Term1 α σ₁ c₁ c₂ c₃ s i := by
    ext s; simp [Finset.sum_range_succ, ex1SeriesVec]
  have hd0 : DifferentiableAt ℝ (fun s ↦ ex1Term0 σ₁ c₁ c₂ c₃ s i) ξ := by
    fin_cases i <;> exact diffAt_mul_exp _ _ ξ
  have hd1 : DifferentiableAt ℝ (fun s ↦ ex1Term1 α σ₁ c₁ c₂ c₃ s i) ξ := by
    fin_cases i <;> exact diffAt_mul_exp _ _ ξ
  rw [hfun, deriv_fun_add hd0 (hd1.const_mul ε), deriv_const_mul_field]; ring

private lemma ex1_deriv_range3 (α σ₁ c₁ c₂ c₃ ξ : ℝ) (i : Fin 3) (ε : ℝ) :
    deriv (fun s ↦ (∑ l ∈ Finset.range 3, (ε ^ l) • ex1SeriesVec α σ₁ c₁ c₂ c₃ l s) i) ξ =
      deriv (fun s ↦ ex1Term0 σ₁ c₁ c₂ c₃ s i) ξ +
        ε * deriv (fun s ↦ ex1Term1 α σ₁ c₁ c₂ c₃ s i) ξ +
        ε ^ 2 * deriv (fun s ↦ ex1Term2 α σ₁ c₁ c₂ c₃ s i) ξ := by
  have hfun : (fun s ↦ (∑ l ∈ Finset.range 3, (ε ^ l) • ex1SeriesVec α σ₁ c₁ c₂ c₃ l s) i) =
      fun s ↦ ex1Term0 σ₁ c₁ c₂ c₃ s i + ε * ex1Term1 α σ₁ c₁ c₂ c₃ s i +
        ε ^ 2 * ex1Term2 α σ₁ c₁ c₂ c₃ s i := by
    ext s; simp [Finset.sum_range_succ, ex1SeriesVec]
  have hd0 : DifferentiableAt ℝ (fun s ↦ ex1Term0 σ₁ c₁ c₂ c₃ s i) ξ := by
    fin_cases i <;> exact diffAt_mul_exp _ _ ξ
  have hd1 : DifferentiableAt ℝ (fun s ↦ ex1Term1 α σ₁ c₁ c₂ c₃ s i) ξ := by
    fin_cases i <;> exact diffAt_mul_exp _ _ ξ
  have hd2 : DifferentiableAt ℝ (fun s ↦ ex1Term2 α σ₁ c₁ c₂ c₃ s i) ξ := by
    fin_cases i <;> exact diffAt_mul_exp _ _ ξ
  rw [hfun, deriv_fun_add (hd0.fun_add (hd1.const_mul ε)) (hd2.const_mul (ε ^ 2)),
    deriv_fun_add hd0 (hd1.const_mul ε), deriv_const_mul_field, deriv_const_mul_field]

/-- $\mathbf{y}_0(\xi)$ solves $\hat{\mathcal{L}}[\mathbf{y}_0](\xi) = 0$. -/
theorem ex1Term0_hom (σ₁ c₁ c₂ c₃ ξ : ℝ) :
    linearMatrixODE 3 3 (ex1LinCoeff σ₁) (ex1Term0 σ₁ c₁ c₂ c₃) ξ = 0 := by
  have hcd : ∀ j : Fin 3, ContDiffAt ℝ 3 (fun s ↦ ex1Term0 σ₁ c₁ c₂ c₃ s j) ξ := fun j ↦ by
    fin_cases j <;> exact contDiffAt_mul_exp _ _ ξ
  ext i; rw [lin_ex1LinCoeff_apply σ₁ hcd]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp only [ex1Term0_apply, vec3_zero, vec3_one, vec3_two, Pi.zero_apply] <;>
    · rw [lin_exp_mode]; ring

/-- $\mathbf{y}_1(\xi)$ satisfies $\hat{\mathcal{L}}[\mathbf{y}_1](\xi) = \mathcal{A}_0(\xi)$
with zero integration constants. -/
theorem ex1Term1_recurrence {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₁ c₂ c₃ ξ : ℝ) :
    linearMatrixODE 3 3 (ex1LinCoeff σ₁) (ex1Term1 α σ₁ c₁ c₂ c₃) ξ =
      ex1AdomianTerm α (ex1SeriesVec α σ₁ c₁ c₂ c₃) 0 ξ := by
  have hcd : ∀ j : Fin 3, ContDiffAt ℝ 3 (fun s ↦ ex1Term1 α σ₁ c₁ c₂ c₃ s j) ξ := fun j ↦ by
    fin_cases j <;> exact contDiffAt_mul_exp _ _ ξ
  have hex3 := exp_nat_mul_eq 3 σ₁ ξ; norm_num at hex3
  ext i; rw [lin_ex1LinCoeff_apply σ₁ hcd, ex1AdomianTerm_apply]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
    Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, ex1Nonlin_apply,
    ex1SeriesVec_zero]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    · simp only [ex1Term1_apply, ex1Term0_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [lin_exp_mode, hex3]; simp only [deriv_mul_exp]; field_simp [hα, hσ]; ring

private noncomputable def ex1NonlinAlg (α : ℝ) (u du : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(6 * u 0 ^ 2 * du 0 + 3 * u 0 * u 1 * du 2) / α ^ 2,
    -(6 * u 1 ^ 2 * du 0 + 3 * u 1 * u 2 * du 0) / α ^ 2,
    -(6 * u 2 ^ 2 * du 2 + 3 * u 0 * u 2 * du 1) / α ^ 2]

private lemma ex1_adomian_quad_step (α σ₁ c₁ c₂ c₃ : ℝ) (k : ℕ) (yₖ : ℝ → Fin 3 → ℝ)
    (f₂ df₂ : Fin 3 → ℝ) (ξ : ℝ)
    (hcd : ∀ j : Fin 3, ContDiffAt ℝ 3 (fun s ↦ yₖ s j) ξ)
    (hsum : ∀ (j : Fin 3) (ε : ℝ),
      (∑ l ∈ Finset.range (k + 1), (ε ^ l) • ex1SeriesVec α σ₁ c₁ c₂ c₃ l ξ) j =
        ex1Term0 σ₁ c₁ c₂ c₃ ξ j + ε * ex1Term1 α σ₁ c₁ c₂ c₃ ξ j + ε ^ 2 * f₂ j)
    (hder : ∀ (j : Fin 3) (ε : ℝ),
      deriv (fun s ↦ (∑ l ∈ Finset.range (k + 1), (ε ^ l) • ex1SeriesVec α σ₁ c₁ c₂ c₃ l s) j) ξ =
        deriv (fun s ↦ ex1Term0 σ₁ c₁ c₂ c₃ s j) ξ +
          ε * deriv (fun s ↦ ex1Term1 α σ₁ c₁ c₂ c₃ s j) ξ + ε ^ 2 * df₂ j)
    (hmatch : ∀ i : Fin 3,
      iteratedDeriv 3 (fun s ↦ yₖ s i) ξ - σ₁ ^ 2 * deriv (fun s ↦ yₖ s i) ξ =
        (k.factorial : ℝ)⁻¹ * iteratedDeriv k (fun ε : ℝ ↦
          ex1NonlinAlg α
            (fun j ↦ ex1Term0 σ₁ c₁ c₂ c₃ ξ j + ε * ex1Term1 α σ₁ c₁ c₂ c₃ ξ j + ε ^ 2 * f₂ j)
            (fun j ↦ deriv (fun s ↦ ex1Term0 σ₁ c₁ c₂ c₃ s j) ξ +
              ε * deriv (fun s ↦ ex1Term1 α σ₁ c₁ c₂ c₃ s j) ξ + ε ^ 2 * df₂ j) i) 0) :
    linearMatrixODE 3 3 (ex1LinCoeff σ₁) yₖ ξ =
      ex1AdomianTerm α (ex1SeriesVec α σ₁ c₁ c₂ c₃) k ξ := by
  have hfn : ∀ j : Fin 3, (fun ε : ℝ ↦
      ex1Nonlin α (fun s ↦ ∑ l ∈ Finset.range (k + 1),
        (ε ^ l) • ex1SeriesVec α σ₁ c₁ c₂ c₃ l s) ξ j) =
      fun ε : ℝ ↦ ex1NonlinAlg α
        (fun m ↦ ex1Term0 σ₁ c₁ c₂ c₃ ξ m + ε * ex1Term1 α σ₁ c₁ c₂ c₃ ξ m + ε ^ 2 * f₂ m)
        (fun m ↦ deriv (fun s ↦ ex1Term0 σ₁ c₁ c₂ c₃ s m) ξ +
          ε * deriv (fun s ↦ ex1Term1 α σ₁ c₁ c₂ c₃ s m) ξ + ε ^ 2 * df₂ m) j := by
    intro j; ext ε
    simp_rw [ex1Nonlin_apply, ex1NonlinAlg, hder, hsum]
  have hcd_eps : ∀ j : Fin 3, ContDiffAt ℝ k (fun ε : ℝ ↦
      ex1Nonlin α (fun s ↦ ∑ l ∈ Finset.range (k + 1),
        (ε ^ l) • ex1SeriesVec α σ₁ c₁ c₂ c₃ l s) ξ j) 0 := by
    intro j; rw [hfn j]; simp only [ex1NonlinAlg]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [nonlin_quad_expand]; exact contDiffAt_sextic _ _ _ _ _ _ _ k
  ext i
  rw [lin_ex1LinCoeff_apply σ₁ hcd, ex1AdomianTerm_apply, Pi.smul_apply, smul_eq_mul,
    iteratedDeriv_pi3 hcd_eps i, hfn i]
  exact hmatch i

/-- $\mathbf{y}_2(\xi)$ satisfies $\hat{\mathcal{L}}[\mathbf{y}_2](\xi) = \mathcal{A}_1(\xi)$
with zero integration constants. -/
theorem ex1Term2_recurrence {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₁ c₂ c₃ ξ : ℝ) :
    linearMatrixODE 3 3 (ex1LinCoeff σ₁) (ex1Term2 α σ₁ c₁ c₂ c₃) ξ =
      ex1AdomianTerm α (ex1SeriesVec α σ₁ c₁ c₂ c₃) 1 ξ := by
  have hex3 := exp_nat_mul_eq 3 σ₁ ξ; norm_num at hex3
  have hex5 := exp_nat_mul_eq 5 σ₁ ξ; norm_num at hex5
  refine ex1_adomian_quad_step α σ₁ c₁ c₂ c₃ 1 _ 0 0 ξ
    (fun j ↦ by fin_cases j <;> exact contDiffAt_mul_exp _ _ ξ)
    (fun j ε ↦ by simp [Finset.sum_range_succ])
    (fun j ε ↦ ex1_deriv_range2 α σ₁ c₁ c₂ c₃ ξ j ε) fun i ↦ ?_
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, ex1NonlinAlg, Pi.zero_apply]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [nonlin_quad_expand, iteratedDeriv1_sextic_zero]
      simp only [ex1Term0_apply, ex1Term1_apply, ex1Term2_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [lin_exp_mode]; simp only [deriv_mul_exp]
      rw [hex3, hex5]; field_simp [hα, hσ]; ring

/-- $\mathbf{y}_3(\xi)$ satisfies $\hat{\mathcal{L}}[\mathbf{y}_3](\xi) = \mathcal{A}_2(\xi)$
with zero integration constants. -/
theorem ex1Term3_recurrence {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₁ c₂ c₃ ξ : ℝ) :
    linearMatrixODE 3 3 (ex1LinCoeff σ₁) (ex1Term3 α σ₁ c₁ c₂ c₃) ξ =
      ex1AdomianTerm α (ex1SeriesVec α σ₁ c₁ c₂ c₃) 2 ξ := by
  have hex3 := exp_nat_mul_eq 3 σ₁ ξ; norm_num at hex3
  have hex5 := exp_nat_mul_eq 5 σ₁ ξ; norm_num at hex5
  have hex7 := exp_nat_mul_eq 7 σ₁ ξ; norm_num at hex7
  refine ex1_adomian_quad_step α σ₁ c₁ c₂ c₃ 2 _ (ex1Term2 α σ₁ c₁ c₂ c₃ ξ)
    (fun j ↦ deriv (fun s ↦ ex1Term2 α σ₁ c₁ c₂ c₃ s j) ξ) ξ
    (fun j ↦ by fin_cases j <;> exact contDiffAt_mul_exp _ _ ξ)
    (fun j ε ↦ by simp [Finset.sum_range_succ])
    (fun j ε ↦ ex1_deriv_range3 α σ₁ c₁ c₂ c₃ ξ j ε) fun i ↦ ?_
  simp only [Nat.factorial_two, Nat.cast_ofNat, ex1NonlinAlg]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [nonlin_quad_expand, iteratedDeriv2_sextic_zero]
      simp only [ex1Term0_apply, ex1Term1_apply, ex1Term2_apply, ex1Term3_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [lin_exp_mode]; simp only [deriv_mul_exp]
      rw [hex3, hex5, hex7]; field_simp [hα, hσ]; ring


/-! ### Multiplicative inverse series `\eqref{mip1}` and parameter sets `\eqref{mip2}` -/

/-- Power series coefficients of $U(\zeta)/\zeta$ in `\eqref{ex2eq11}` (`mvp.tex:402`). -/
noncomputable def ex1QuotCoeffU (α σ₁ c₁ c₂ c₃ : ℝ) : ℕ → ℝ
  | 0 => c₁
  | 2 => -(c₁ * (2 * c₁ ^ 2 + c₂ * c₃)) / (8 * α ^ 2 * σ₁ ^ 2)
  | 4 => c₁ * (20 * c₁ ^ 4 + 12 * c₂ * c₃ * c₁ ^ 2 + c₂ * c₃ * (5 * c₂ + c₃) * c₁ +
        c₂ * c₃ ^ 2 * (c₂ + 6 * c₃)) / (320 * α ^ 4 * σ₁ ^ 4)
  | _ => 0

@[simp] theorem ex1QuotCoeffU_apply (α σ₁ c₁ c₂ c₃ : ℝ) (n : ℕ) :
    ex1QuotCoeffU α σ₁ c₁ c₂ c₃ n =
      if n = 0 then c₁
      else if n = 2 then -(c₁ * (2 * c₁ ^ 2 + c₂ * c₃)) / (8 * α ^ 2 * σ₁ ^ 2)
      else if n = 4 then c₁ * (20 * c₁ ^ 4 + 12 * c₂ * c₃ * c₁ ^ 2 +
          c₂ * c₃ * (5 * c₂ + c₃) * c₁ + c₂ * c₃ ^ 2 * (c₂ + 6 * c₃)) /
        (320 * α ^ 4 * σ₁ ^ 4)
      else 0 := by rcases n with _ | _ | _ | _ | _ | _ <;> rfl

/-- Power series coefficients of $V(\zeta)/\zeta$ in `\eqref{ex2eq11}` (`mvp.tex:402`). -/
noncomputable def ex1QuotCoeffV (α σ₁ c₁ c₂ c₃ : ℝ) : ℕ → ℝ
  | 0 => c₂
  | 2 => -(c₁ * c₂ * (2 * c₂ + c₃)) / (8 * α ^ 2 * σ₁ ^ 2)
  | 4 => c₁ * c₂ * (6 * (2 * c₂ + c₃) * c₁ ^ 2 + (8 * c₂ ^ 2 + 7 * c₃ * c₂ + c₃ ^ 2) * c₁ +
        c₃ * (6 * c₂ ^ 2 + 3 * c₃ * c₂ + 2 * c₃ ^ 2)) / (320 * α ^ 4 * σ₁ ^ 4)
  | _ => 0

@[simp] theorem ex1QuotCoeffV_apply (α σ₁ c₁ c₂ c₃ : ℝ) (n : ℕ) :
    ex1QuotCoeffV α σ₁ c₁ c₂ c₃ n =
      if n = 0 then c₂
      else if n = 2 then -(c₁ * c₂ * (2 * c₂ + c₃)) / (8 * α ^ 2 * σ₁ ^ 2)
      else if n = 4 then c₁ * c₂ * (6 * (2 * c₂ + c₃) * c₁ ^ 2 +
          (8 * c₂ ^ 2 + 7 * c₃ * c₂ + c₃ ^ 2) * c₁ +
          c₃ * (6 * c₂ ^ 2 + 3 * c₃ * c₂ + 2 * c₃ ^ 2)) / (320 * α ^ 4 * σ₁ ^ 4)
      else 0 := by rcases n with _ | _ | _ | _ | _ | _ <;> rfl

/-- Power series coefficients of $W(\zeta)/\zeta$ in `\eqref{ex2eq11}` (`mvp.tex:402`). -/
noncomputable def ex1QuotCoeffW (α σ₁ c₁ c₂ c₃ : ℝ) : ℕ → ℝ
  | 0 => c₃
  | 2 => -(c₃ * (2 * c₃ ^ 2 + c₁ * c₂)) / (8 * α ^ 2 * σ₁ ^ 2)
  | 4 => c₃ * (20 * c₃ ^ 4 + c₁ * c₂ * (c₂ + 12 * c₃) * c₃ + 2 * c₁ ^ 3 * c₂ +
        c₁ ^ 2 * c₂ * (7 * c₂ + 3 * c₃)) / (320 * α ^ 4 * σ₁ ^ 4)
  | _ => 0

@[simp] theorem ex1QuotCoeffW_apply (α σ₁ c₁ c₂ c₃ : ℝ) (n : ℕ) :
    ex1QuotCoeffW α σ₁ c₁ c₂ c₃ n =
      if n = 0 then c₃
      else if n = 2 then -(c₃ * (2 * c₃ ^ 2 + c₁ * c₂)) / (8 * α ^ 2 * σ₁ ^ 2)
      else if n = 4 then c₃ * (20 * c₃ ^ 4 + c₁ * c₂ * (c₂ + 12 * c₃) * c₃ +
          2 * c₁ ^ 3 * c₂ + c₁ ^ 2 * c₂ * (7 * c₂ + 3 * c₃)) / (320 * α ^ 4 * σ₁ ^ 4)
      else 0 := by rcases n with _ | _ | _ | _ | _ | _ <;> rfl

private lemma multInvRec_even4 {a : ℕ → ℝ} (ha1 : a 1 = 0) (ha3 : a 3 = 0) (uInv : ℝ) :
    let b := multInvRec a uInv
    b 0 = uInv ∧ b 1 = 0 ∧ b 2 = -uInv ^ 2 * a 2 ∧ b 3 = 0 ∧
    b 4 = uInv ^ 3 * a 2 ^ 2 - uInv ^ 2 * a 4 := by
  dsimp only
  have hb0 : multInvRec a uInv 0 = uInv := multInvRec_zero a uInv
  have hb1 : multInvRec a uInv 1 = 0 := by
    rw [multInvRec_succ, Finset.sum_range_one]; simp [ha1]
  have hb2 : multInvRec a uInv 2 = -uInv ^ 2 * a 2 := by
    rw [multInvRec_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp [hb0, ha1]; ring
  have hb3 : multInvRec a uInv 3 = 0 := by
    rw [multInvRec_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [ha1, ha3]
  have hb4 : multInvRec a uInv 4 = uInv ^ 3 * a 2 ^ 2 - uInv ^ 2 * a 4 := by
    rw [multInvRec_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [hb0, hb1, hb2, hb3, ha1, ha3, mul_zero, add_zero, Nat.sub_self,
      Nat.reduceSub, Nat.reduceAdd]; ring
  exact ⟨hb0, hb1, hb2, hb3, hb4⟩

private lemma multInv_even4_of_quot {a : ℕ → ℝ} {c b2 b4 : ℝ}
    (ha1 : a 1 = 0) (ha3 : a 3 = 0)
    (h2 : -(c⁻¹) ^ 2 * a 2 = b2) (h4 : (c⁻¹) ^ 3 * a 2 ^ 2 - (c⁻¹) ^ 2 * a 4 = b4) :
    let b := multInvRec a c⁻¹
    b 0 = 1 / c ∧ b 1 = 0 ∧ b 2 = b2 ∧ b 3 = 0 ∧ b 4 = b4 := by
  obtain ⟨h0, h1, h2', h3, h4'⟩ := multInvRec_even4 ha1 ha3 c⁻¹
  exact ⟨by rw [h0, one_div], h1, h2'.trans h2, h3, h4'.trans h4⟩

/-- Multiplicative inverse coefficients of $(U(\zeta)/\zeta)^{-1}$ through $\zeta^4$
(`\eqref{mip1}`, `mvp.tex:406-409`). -/
theorem ex1MultInvU_coeffs {α σ₁ c₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (hc₁ : c₁ ≠ 0)
    (c₂ c₃ : ℝ) :
    let b := multInvRec (ex1QuotCoeffU α σ₁ c₁ c₂ c₃) c₁⁻¹
    b 0 = 1 / c₁ ∧ b 1 = 0 ∧
    b 2 = (2 * c₁ ^ 2 + c₂ * c₃) / (8 * α ^ 2 * σ₁ ^ 2 * c₁) ∧ b 3 = 0 ∧
    b 4 = c₂ * c₃ * (8 * c₁ ^ 2 - 5 * c₂ * c₁ - c₃ * c₁ - 6 * c₃ ^ 2 + 4 * c₂ * c₃) /
      (320 * α ^ 4 * σ₁ ^ 4 * c₁) :=
  multInv_even4_of_quot rfl rfl
    (by simp only [ex1QuotCoeffU_apply, OfNat.ofNat_ne_zero, ↓reduceIte]; field_simp [hα, hσ, hc₁])
    (by simp only [ex1QuotCoeffU_apply, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
        field_simp [hα, hσ, hc₁]; ring)

/-- Multiplicative inverse coefficients of $(V(\zeta)/\zeta)^{-1}$ through $\zeta^4$
(`\eqref{mip1}`, `mvp.tex:410-415`). -/
theorem ex1MultInvV_coeffs {α σ₁ c₂ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (c₁ c₃ : ℝ) :
    let b := multInvRec (ex1QuotCoeffV α σ₁ c₁ c₂ c₃) c₂⁻¹
    b 0 = 1 / c₂ ∧ b 1 = 0 ∧
    b 2 = c₁ * (2 * c₂ + c₃) / (8 * α ^ 2 * σ₁ ^ 2 * c₂) ∧ b 3 = 0 ∧
    b 4 = -(c₁ * (6 * (2 * c₂ + c₃) * c₁ ^ 2 -
        (12 * c₂ ^ 2 + 13 * c₃ * c₂ + 4 * c₃ ^ 2) * c₁ +
        c₃ * (6 * c₂ ^ 2 + 3 * c₃ * c₂ + 2 * c₃ ^ 2))) / (320 * α ^ 4 * σ₁ ^ 4 * c₂) :=
  multInv_even4_of_quot rfl rfl
    (by simp only [ex1QuotCoeffV_apply, OfNat.ofNat_ne_zero, ↓reduceIte]; field_simp [hα, hσ, hc₂])
    (by simp only [ex1QuotCoeffV_apply, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
        field_simp [hα, hσ, hc₂]; ring)

/-- Multiplicative inverse coefficients of $(W(\zeta)/\zeta)^{-1}$ through $\zeta^4$
(`\eqref{mip1}`, `mvp.tex:416-418`). -/
theorem ex1MultInvW_coeffs {α σ₁ c₃ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (hc₃ : c₃ ≠ 0)
    (c₁ c₂ : ℝ) :
    let b := multInvRec (ex1QuotCoeffW α σ₁ c₁ c₂ c₃) c₃⁻¹
    b 0 = 1 / c₃ ∧ b 1 = 0 ∧
    b 2 = (2 * c₃ ^ 2 + c₁ * c₂) / (8 * α ^ 2 * σ₁ ^ 2 * c₃) ∧ b 3 = 0 ∧
    b 4 = c₁ * c₂ * (-2 * c₁ ^ 2 - 2 * c₂ * c₁ - 3 * c₃ * c₁ + 8 * c₃ ^ 2 - c₂ * c₃) /
      (320 * α ^ 4 * σ₁ ^ 4 * c₃) :=
  multInv_even4_of_quot rfl rfl
    (by simp only [ex1QuotCoeffW_apply, OfNat.ofNat_ne_zero, ↓reduceIte]; field_simp [hα, hσ, hc₃])
    (by simp only [ex1QuotCoeffW_apply, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
        field_simp [hα, hσ, hc₃]; ring)

/-- Impossibility of $\zeta^2$-truncation (`mvp.tex:421-422`): equating the $\zeta^2$-coefficients
of `\eqref{mip1}` to zero yields no nonzero parameter triple $(c_1, c_2, c_3)$. -/
theorem ex1ParamSets_deg2_impossible {α σ₁ c₁ c₂ c₃ : ℝ}
    (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    ¬ (multInvRec (ex1QuotCoeffU α σ₁ c₁ c₂ c₃) c₁⁻¹ 2 = 0 ∧
       multInvRec (ex1QuotCoeffV α σ₁ c₁ c₂ c₃) c₂⁻¹ 2 = 0 ∧
       multInvRec (ex1QuotCoeffW α σ₁ c₁ c₂ c₃) c₃⁻¹ 2 = 0) := by
  obtain ⟨_, _, hU2, _, _⟩ := ex1MultInvU_coeffs hα hσ hc₁ c₂ c₃
  obtain ⟨_, _, hV2, _, _⟩ := ex1MultInvV_coeffs hα hσ hc₂ c₁ c₃
  obtain ⟨_, _, hW2, _, _⟩ := ex1MultInvW_coeffs hα hσ hc₃ c₁ c₂
  rw [hU2, hV2, hW2]
  rintro ⟨h1, h2, h3⟩
  have hd : ∀ c, c ≠ 0 → 8 * α ^ 2 * σ₁ ^ 2 * c ≠ 0 := fun c hc ↦
    mul_ne_zero (by positivity) hc
  have e1 : 2 * c₁ ^ 2 + c₂ * c₃ = 0 := (div_eq_zero_iff.mp h1).resolve_right (hd c₁ hc₁)
  have e2 : c₁ * (2 * c₂ + c₃) = 0 := (div_eq_zero_iff.mp h2).resolve_right (hd c₂ hc₂)
  have e3 : 2 * c₃ ^ 2 + c₁ * c₂ = 0 := (div_eq_zero_iff.mp h3).resolve_right (hd c₃ hc₃)
  have hc3 : c₃ = -2 * c₂ := by linarith [(mul_eq_zero.mp e2).resolve_left hc₁]
  rw [hc3] at e1 e3
  have hlin : (c₁ - c₂) * (c₁ + c₂) = 0 := by linear_combination e1 / 2
  rcases mul_eq_zero.mp hlin with hdiff | hsum
  · rw [sub_eq_zero.mp hdiff] at e3; exact hc₂ (sq_eq_zero_iff.mp (by linarith))
  · rw [show c₁ = -c₂ by linarith] at e3; exact hc₂ (sq_eq_zero_iff.mp (by linarith))

/-- Truncation conditions `\eqref{mip2}` (`mvp.tex:422-426`): for nonzero parameters, the
$\zeta^4$-coefficients of `\eqref{mip1}` vanish iff $(c_1, c_2)$ lies in `Set-1`
$(-2c_3, -2c_3)$, `Set-2` $(c_3/2, 3c_3)$, or `Set-3` $(c_3, c_3)$. -/
theorem ex1ParamSets_iff {α σ₁ c₁ c₂ c₃ : ℝ}
    (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    (multInvRec (ex1QuotCoeffU α σ₁ c₁ c₂ c₃) c₁⁻¹ 4 = 0 ∧
      multInvRec (ex1QuotCoeffV α σ₁ c₁ c₂ c₃) c₂⁻¹ 4 = 0 ∧
      multInvRec (ex1QuotCoeffW α σ₁ c₁ c₂ c₃) c₃⁻¹ 4 = 0) ↔
    (c₁ = -2 * c₃ ∧ c₂ = -2 * c₃) ∨
      (c₁ = c₃ / 2 ∧ c₂ = 3 * c₃) ∨
      (c₁ = c₃ ∧ c₂ = c₃) := by
  obtain ⟨_, _, _, _, hU4⟩ := ex1MultInvU_coeffs hα hσ hc₁ c₂ c₃
  obtain ⟨_, _, _, _, hV4⟩ := ex1MultInvV_coeffs hα hσ hc₂ c₁ c₃
  obtain ⟨_, _, _, _, hW4⟩ := ex1MultInvW_coeffs hα hσ hc₃ c₁ c₂
  rw [hU4, hV4, hW4]
  have hd : ∀ c, c ≠ 0 → 320 * α ^ 4 * σ₁ ^ 4 * c ≠ 0 := fun c hc ↦
    mul_ne_zero (by positivity) hc
  rw [div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff]
  simp only [hd c₁ hc₁, hd c₂ hc₂, hd c₃ hc₃, or_false, neg_eq_zero, mul_eq_zero,
    hc₁, hc₂, hc₃, false_or, or_false]
  constructor
  · rintro ⟨h1, _, h3⟩
    have hpoly : 13 * (c₁ - c₃) * (2 * c₁ - c₃) * (c₁ + 2 * c₃) = 0 := by
      linear_combination (2 * c₁ + c₃) * h1 + (4 * c₃ - 5 * c₁) * h3
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hpoly
    rcases hpoly with (h_c1_c3 | h_2c1) | h_c1_2c3
    · have hc1 : c₁ = c₃ := sub_eq_zero.mp h_c1_c3
      rw [hc1] at h3 ⊢
      have h' : 3 * c₃ * (c₂ - c₃) = 0 := by linear_combination -h3
      exact Or.inr (Or.inr ⟨rfl, sub_eq_zero.mp
        ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) hc₃))⟩)
    · have hc1 : c₁ = c₃ / 2 := by linarith
      rw [hc1] at h3 ⊢
      have h' : 2 * c₃ * (c₂ - 3 * c₃) = 0 := by linear_combination -h3
      exact Or.inr (Or.inl ⟨rfl, sub_eq_zero.mp
        ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) hc₃))⟩)
    · have hc1 : c₁ = -2 * c₃ := by linarith
      rw [hc1] at h3 ⊢
      have h' : 3 * c₃ * (c₂ + 2 * c₃) = 0 := by linear_combination h3
      have h0 := (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) hc₃)
      exact Or.inl ⟨rfl, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨?_, ?_, ?_⟩ <;> ring


end Papers.arxiv_2508_16542
