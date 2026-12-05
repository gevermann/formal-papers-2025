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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integrable Coupled KdV / mKdV Systems, Miura Transformation, and Matrix Reduction

This module formalizes the first half of Section 4.2 (`Example 2`, `\eqref{ex2ex1}`–
`\eqref{ex2ex8}`, `mvp.tex:517-600`) of Prakash Kumar Das, *A Novel Approach to find Exact
Solutions of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and Integrable mKdV
Equations* (`arXiv:2508.16542v1`):

- The integrable coupled KdV system (`IsIntegrableKdVPDE`, `\eqref{ex2ex1}`);
- The Miura transformation (`miuraTransform`, `\eqref{ex2ex1a}`) and proof that it maps solutions
  of the integrable coupled mKdV system (`IsIntegrableMKdVPDE`, `\eqref{ex2ex1b}`) to solutions of
  the integrable coupled KdV system (`miuraTransform_solves_integrableKdV`);
- The traveling-wave ODE system (`IsIntegrableMKdVODE`, `\eqref{ex2ex3}`) and traveling-wave
  reduction (`integrableMKdV_travelingWave_iff`, `\eqref{ex2ex2}`);
- The matrix differential form (`ex2LinCoeff`, `ex2Nonlin`, `ex2MatrixForm_iff`,
  `\eqref{ex2ex4}`–`\eqref{ex2ex5}`), fundamental matrix solutions (`ex2FundMat`,
  `ex2FundMat_solves`, `\eqref{ex2ex7}`–`\eqref{ex2ex8}`), and nonsingular $9 \times 9$ block
  Wronskian determinant (`ex2BlockWronskian_det`, `ex2BlockWronskian_det_ne_zero`).

## Source correspondence

- `\eqref{ex2ex1}`, `\eqref{ex2ex1a}`, `\eqref{ex2ex1b}` (`mvp.tex:518-536`):
  `IsIntegrableKdVPDE`, `miuraTransform`, `IsIntegrableMKdVPDE`,
  `miuraTransform_solves_integrableKdV`.
- `\eqref{ex2ex2}`, `\eqref{ex2ex3}` (`mvp.tex:538-547`): `IsIntegrableMKdVODE`,
  `integrableMKdV_travelingWave_iff`.
- `\eqref{ex2ex4}`–`\eqref{ex2ex8}` (`mvp.tex:548-591`): `ex2LinCoeff`, `ex2Nonlin`,
  `ex2MatrixForm_iff`, `ex2FundMat`, `ex2FundMat_solves`, `ex2BlockWronskian_det`,
  `ex2BlockWronskian_det_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16542

open Matrix BigOperators

/-! ### Coupled KdV and mKdV PDE systems and the Miura transformation -/

/-- The integrable coupled KdV PDE system (`\eqref{ex2ex1}`):
$u_t - \alpha_1(-u_{xxx} + 6 u u_x + 3 v w_x + 3 w v_x) = 0$,
$v_t - \alpha_1(-v_{xxx} + 6 u v_x + 6 v u_x) = 0$,
$w_t - \alpha_1(-w_{xxx} + 6 u w_x + 6 w u_x) = 0$. -/
@[expose] noncomputable def IsIntegrableKdVPDE (α₁ : ℝ) (u v w : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun τ ↦ u x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ u s t) x +
      6 * u x t * deriv (fun s ↦ u s t) x +
      3 * v x t * deriv (fun s ↦ w s t) x +
      3 * w x t * deriv (fun s ↦ v s t) x) = 0 ∧
    deriv (fun τ ↦ v x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ v s t) x +
      6 * u x t * deriv (fun s ↦ v s t) x +
      6 * v x t * deriv (fun s ↦ u s t) x) = 0 ∧
    deriv (fun τ ↦ w x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ w s t) x +
      6 * u x t * deriv (fun s ↦ w s t) x +
      6 * w x t * deriv (fun s ↦ u s t) x) = 0

theorem isIntegrableKdVPDE_def (α₁ : ℝ) (u v w : ℝ → ℝ → ℝ) :
    IsIntegrableKdVPDE α₁ u v w ↔
      ∀ x t : ℝ,
        deriv (fun τ ↦ u x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ u s t) x +
          6 * u x t * deriv (fun s ↦ u s t) x +
          3 * v x t * deriv (fun s ↦ w s t) x +
          3 * w x t * deriv (fun s ↦ v s t) x) = 0 ∧
        deriv (fun τ ↦ v x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ v s t) x +
          6 * u x t * deriv (fun s ↦ v s t) x +
          6 * v x t * deriv (fun s ↦ u s t) x) = 0 ∧
        deriv (fun τ ↦ w x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ w s t) x +
          6 * u x t * deriv (fun s ↦ w s t) x +
          6 * w x t * deriv (fun s ↦ u s t) x) = 0 :=
  Iff.rfl

/-- The Miura transformation (`\eqref{ex2ex1a}`) mapping $(p, q, r)$ to
$(u, v, w) = (p_x + p^2 + q r,\, 2 p q + q_x,\, 2 p r + r_x)$. -/
@[expose] noncomputable def miuraTransform (p q r : ℝ → ℝ → ℝ) :
    (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  (fun x t ↦ deriv (fun s ↦ p s t) x + (p x t) ^ 2 + q x t * r x t,
   fun x t ↦ 2 * p x t * q x t + deriv (fun s ↦ q s t) x,
   fun x t ↦ 2 * p x t * r x t + deriv (fun s ↦ r s t) x)

@[simp]
theorem miuraTransform_fst (p q r : ℝ → ℝ → ℝ) (x t : ℝ) :
    (miuraTransform p q r).1 x t =
      deriv (fun s ↦ p s t) x + (p x t) ^ 2 + q x t * r x t := rfl

@[simp]
theorem miuraTransform_snd_fst (p q r : ℝ → ℝ → ℝ) (x t : ℝ) :
    (miuraTransform p q r).2.1 x t = 2 * p x t * q x t + deriv (fun s ↦ q s t) x := rfl

@[simp]
theorem miuraTransform_snd_snd (p q r : ℝ → ℝ → ℝ) (x t : ℝ) :
    (miuraTransform p q r).2.2 x t = 2 * p x t * r x t + deriv (fun s ↦ r s t) x := rfl

/-- The integrable coupled modified KdV PDE system (`\eqref{ex2ex1b}`). -/
@[expose] noncomputable def IsIntegrableMKdVPDE (α₁ : ℝ) (p q r : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun τ ↦ p x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ p s t) x +
      6 * (p x t) ^ 2 * deriv (fun s ↦ p s t) x +
      6 * p x t * q x t * deriv (fun s ↦ r s t) x +
      6 * p x t * r x t * deriv (fun s ↦ q s t) x +
      6 * r x t * q x t * deriv (fun s ↦ p s t) x) = 0 ∧
    deriv (fun τ ↦ q x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ q s t) x +
      6 * (p x t) ^ 2 * deriv (fun s ↦ q s t) x +
      12 * p x t * q x t * deriv (fun s ↦ p s t) x +
      6 * q x t * r x t * deriv (fun s ↦ q s t) x) = 0 ∧
    deriv (fun τ ↦ r x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ r s t) x +
      6 * (p x t) ^ 2 * deriv (fun s ↦ r s t) x +
      12 * p x t * r x t * deriv (fun s ↦ p s t) x +
      6 * q x t * r x t * deriv (fun s ↦ r s t) x) = 0

theorem isIntegrableMKdVPDE_def (α₁ : ℝ) (p q r : ℝ → ℝ → ℝ) :
    IsIntegrableMKdVPDE α₁ p q r ↔
      ∀ x t : ℝ,
        deriv (fun τ ↦ p x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ p s t) x +
          6 * (p x t) ^ 2 * deriv (fun s ↦ p s t) x +
          6 * p x t * q x t * deriv (fun s ↦ r s t) x +
          6 * p x t * r x t * deriv (fun s ↦ q s t) x +
          6 * r x t * q x t * deriv (fun s ↦ p s t) x) = 0 ∧
        deriv (fun τ ↦ q x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ q s t) x +
          6 * (p x t) ^ 2 * deriv (fun s ↦ q s t) x +
          12 * p x t * q x t * deriv (fun s ↦ p s t) x +
          6 * q x t * r x t * deriv (fun s ↦ q s t) x) = 0 ∧
        deriv (fun τ ↦ r x τ) t - α₁ * (-iteratedDeriv 3 (fun s ↦ r s t) x +
          6 * (p x t) ^ 2 * deriv (fun s ↦ r s t) x +
          12 * p x t * r x t * deriv (fun s ↦ p s t) x +
          6 * q x t * r x t * deriv (fun s ↦ r s t) x) = 0 :=
  Iff.rfl

/-! ### Private calculus helpers for Miura identity and traveling-wave chain rule -/

private lemma contDiff_slice_x {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ 4 (fun s ↦ f s t) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_slice_t {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (x : ℝ) :
    ContDiff ℝ 4 (fun τ ↦ f x τ) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma deriv_x_eq_fderiv {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (x τ : ℝ) :
    deriv (fun s ↦ f s τ) x = fderiv ℝ (Function.uncurry f) (x, τ) (1, 0) := by
  have h1 := ((hf.differentiable (by decide)).differentiableAt (x := (x, τ))).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ (s, τ)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x τ)
  exact (h1.comp_hasDerivAt x h2).deriv

private lemma deriv_t_eq_fderiv {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (s t : ℝ) :
    deriv (fun τ ↦ f s τ) t = fderiv ℝ (Function.uncurry f) (s, t) (0, 1) := by
  have h1 := ((hf.differentiable (by decide)).differentiableAt (x := (s, t))).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ ↦ (s, τ)) (0, 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact (h1.comp_hasDerivAt t h2).deriv

private lemma contDiff_deriv_x {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (x : ℝ) :
    ContDiff ℝ 3 (fun τ ↦ deriv (fun s ↦ f s τ) x) := by
  have heq : (fun τ ↦ deriv (fun s ↦ f s τ) x) =
      fun τ ↦ fderiv ℝ (Function.uncurry f) (x, τ) (1, 0) :=
    funext (deriv_x_eq_fderiv hf x)
  rw [heq]
  exact ((hf.fderiv_right (m := 3) (by decide)).clm_apply contDiff_const).comp
    (contDiff_const.prodMk contDiff_id)

private lemma deriv_t_deriv_x_comm {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (x t : ℝ) :
    deriv (fun τ ↦ deriv (fun s ↦ f s τ) x) t =
      deriv (fun s ↦ deriv (fun τ ↦ f s τ) t) x := by
  have eq1 : (fun τ ↦ deriv (fun s ↦ f s τ) x) =
      fun τ ↦ fderiv ℝ (Function.uncurry f) (x, τ) (1, 0) :=
    funext (deriv_x_eq_fderiv hf x)
  have eq2 : (fun s ↦ deriv (fun τ ↦ f s τ) t) =
      fun s ↦ fderiv ℝ (Function.uncurry f) (s, t) (0, 1) :=
    funext fun s ↦ deriv_t_eq_fderiv hf s t
  have hf' := (hf.fderiv_right (m := 3) (by decide)).differentiable (by decide)
  have h1 : HasDerivAt (fun τ ↦ fderiv ℝ (Function.uncurry f) (x, τ) (1, 0))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (0, 1) (1, 0)) t := by
    have hcurve : HasDerivAt (fun τ : ℝ ↦ (x, τ)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hcomp := (hf'.differentiableAt (x := (x, t))).hasFDerivAt.comp_hasDerivAt t hcurve
    simpa using hcomp.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
  have h2 : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry f) (s, t) (0, 1))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (1, 0) (0, 1)) x := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hcomp := (hf'.differentiableAt (x := (x, t))).hasFDerivAt.comp_hasDerivAt x hcurve
    simpa using hcomp.clm_apply (hasDerivAt_const x ((0 : ℝ), (1 : ℝ)))
  have hsym := (hf.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by norm_num)
  rw [eq1, eq2, h1.deriv, h2.deriv, hsym.eq]

private lemma contDiff_deriv_3 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) : ContDiff ℝ 3 (deriv f) :=
  ContDiff.deriv' (n := 3) hf

private lemma contDiff_deriv_2 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (deriv f) :=
  ContDiff.deriv' (n := 2) hf

private lemma contDiff_deriv_1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  ContDiff.deriv' (n := 1) hf

private lemma hasDerivAt_of_contDiff4_0 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x : ℝ) :
    HasDerivAt f (deriv f x) x :=
  ((hf.differentiable (by decide)).differentiableAt (x := x)).hasDerivAt

private lemma hasDerivAt_of_contDiff4_1 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (((contDiff_deriv_3 hf).differentiable (by decide)).differentiableAt (x := x)).hasDerivAt

private lemma hasDerivAt_of_contDiff4_3 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x : ℝ) :
    HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f x) x := by
  have h3 : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
    ext s; simp [iteratedDeriv_succ]
  rw [h3, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  exact (((contDiff_deriv_1 (contDiff_deriv_2 (contDiff_deriv_3 hf))).differentiable
    (by decide)).differentiableAt (x := x)).hasDerivAt

private lemma iteratedDeriv3_miura_vw {p q : ℝ → ℝ}
    (hp : ContDiff ℝ 4 p) (hq : ContDiff ℝ 4 q) (x : ℝ) :
    iteratedDeriv 3 (fun s ↦ 2 * p s * q s + deriv q s) x =
      2 * iteratedDeriv 3 p x * q x + 6 * iteratedDeriv 2 p x * deriv q x +
      6 * deriv p x * iteratedDeriv 2 q x + 2 * p x * iteratedDeriv 3 q x +
      iteratedDeriv 4 q x := by
  have cp : ContDiff ℝ 3 (fun s ↦ 2 * p s) := (contDiff_const.mul hp).of_le (by decide)
  have cq : ContDiff ℝ 3 q := hq.of_le (by decide)
  have cq' : ContDiff ℝ 3 (deriv q) := contDiff_deriv_3 hq
  have efun : (fun s ↦ 2 * p s * q s + deriv q s) =
      ((fun s ↦ 2 * p s) * q) + deriv q := by
    ext s; simp [mul_assoc]
  rw [efun, iteratedDeriv_add (f := (fun s ↦ 2 * p s) * q) (g := deriv q)
    (cp.mul cq).contDiffAt cq'.contDiffAt]
  have d2 : iteratedDeriv 3 (deriv q) x = iteratedDeriv 4 q x := by
    rw [← iteratedDeriv_succ']
  rw [d2, iteratedDeriv_mul (n := 3) (f := fun s ↦ 2 * p s) (g := q)
    cp.contDiffAt cq.contDiffAt]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDeriv_const_mul_field]
  simp [iteratedDeriv_succ]
  ring

private lemma iteratedDeriv3_miura_u {p q r : ℝ → ℝ}
    (hp : ContDiff ℝ 4 p) (hq : ContDiff ℝ 4 q) (hr : ContDiff ℝ 4 r) (x : ℝ) :
    iteratedDeriv 3 (fun s ↦ deriv p s + p s ^ 2 + q s * r s) x =
      iteratedDeriv 4 p x + 6 * deriv p x * iteratedDeriv 2 p x +
      2 * p x * iteratedDeriv 3 p x + iteratedDeriv 3 q x * r x +
      3 * iteratedDeriv 2 q x * deriv r x + 3 * deriv q x * iteratedDeriv 2 r x +
      q x * iteratedDeriv 3 r x := by
  have cp3 : ContDiff ℝ 3 p := hp.of_le (by decide)
  have cp'3 : ContDiff ℝ 3 (deriv p) := contDiff_deriv_3 hp
  have cq3 : ContDiff ℝ 3 q := hq.of_le (by decide)
  have cr3 : ContDiff ℝ 3 r := hr.of_le (by decide)
  have efun : (fun s ↦ deriv p s + p s ^ 2 + q s * r s) =
      (deriv p + p * p) + q * r := by
    ext s; simp [pow_two]
  rw [efun, iteratedDeriv_add (f := deriv p + p * p) (g := q * r)
    (cp'3.add (cp3.mul cp3)).contDiffAt (cq3.mul cr3).contDiffAt,
    iteratedDeriv_add (f := deriv p) (g := p * p) cp'3.contDiffAt (cp3.mul cp3).contDiffAt]
  have d1 : iteratedDeriv 3 (deriv p) x = iteratedDeriv 4 p x := by
    rw [← iteratedDeriv_succ']
  rw [d1, iteratedDeriv_mul (n := 3) (f := p) (g := p) cp3.contDiffAt cp3.contDiffAt,
    iteratedDeriv_mul (n := 3) (f := q) (g := r) cq3.contDiffAt cr3.contDiffAt]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [iteratedDeriv_succ]
  ring

/-- Differential-algebraic Miura identity for smooth functions: if $(p, q, r)$ are smooth in
$(x, t)$ and solve the integrable coupled mKdV system `\eqref{ex2ex1b}`, then
$(u, v, w) = \mathrm{miuraTransform}\ p\ q\ r$ solves the integrable coupled KdV system
`\eqref{ex2ex1}`. -/
theorem miuraTransform_solves_integrableKdV {α₁ : ℝ} {p q r : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 4 (Function.uncurry p))
    (hq : ContDiff ℝ 4 (Function.uncurry q))
    (hr : ContDiff ℝ 4 (Function.uncurry r))
    (hsol : IsIntegrableMKdVPDE α₁ p q r) :
    IsIntegrableKdVPDE α₁ (miuraTransform p q r).1 (miuraTransform p q r).2.1
      (miuraTransform p q r).2.2 := by
  intro x t
  have hpx : ∀ t', ContDiff ℝ 4 (fun s ↦ p s t') := contDiff_slice_x hp
  have hqx : ∀ t', ContDiff ℝ 4 (fun s ↦ q s t') := contDiff_slice_x hq
  have hrx : ∀ t', ContDiff ℝ 4 (fun s ↦ r s t') := contDiff_slice_x hr
  have hpt := contDiff_slice_t hp x
  have hqt := contDiff_slice_t hq x
  have hrt := contDiff_slice_t hr x
  have hpx_t := contDiff_deriv_x hp x
  have hqx_t := contDiff_deriv_x hq x
  have hrx_t := contDiff_deriv_x hr x
  have hux : ∀ s, deriv (fun s' ↦ (miuraTransform p q r).1 s' t) s =
      iteratedDeriv 2 (fun s' ↦ p s' t) s + 2 * p s t * deriv (fun s' ↦ p s' t) s +
      deriv (fun s' ↦ q s' t) s * r s t + q s t * deriv (fun s' ↦ r s' t) s := by
    intro s
    have hd1 := hasDerivAt_of_contDiff4_1 (hpx t) s
    have dp0 := hasDerivAt_of_contDiff4_0 (hpx t) s
    have hd2 : HasDerivAt (fun s' ↦ (p s' t) ^ 2)
        (2 * p s t * deriv (fun z ↦ p z t) s) s :=
      (dp0.pow 2).congr_deriv (by simp)
    have hd3 := (hasDerivAt_of_contDiff4_0 (hqx t) s).fun_mul
      (hasDerivAt_of_contDiff4_0 (hrx t) s)
    simpa [miuraTransform_fst, add_assoc] using ((hd1.fun_add hd2).fun_add hd3).deriv
  have hvw_x : ∀ {g : ℝ → ℝ → ℝ}, ContDiff ℝ 4 (Function.uncurry g) → ∀ s,
      deriv (fun s' ↦ 2 * p s' t * g s' t + deriv (fun z ↦ g z t) s') s =
        2 * deriv (fun s' ↦ p s' t) s * g s t + 2 * p s t * deriv (fun s' ↦ g s' t) s +
        iteratedDeriv 2 (fun s' ↦ g s' t) s := by
    intro g hg s
    have hgx := contDiff_slice_x hg t
    have hd1 : HasDerivAt (fun s' ↦ 2 * p s' t * g s' t)
        (2 * deriv (fun s' ↦ p s' t) s * g s t + 2 * p s t * deriv (fun s' ↦ g s' t) s) s :=
      (((hasDerivAt_of_contDiff4_0 (hpx t) s).const_mul 2).fun_mul
        (hasDerivAt_of_contDiff4_0 hgx s)).congr_deriv (by ring)
    have hd2 := hasDerivAt_of_contDiff4_1 hgx s
    simpa using (hd1.fun_add hd2).deriv
  have hp_xt : deriv (fun τ ↦ deriv (fun s ↦ p s τ) x) t =
      α₁ * (-iteratedDeriv 4 (fun s ↦ p s t) x +
        12 * p x t * (deriv (fun s ↦ p s t) x) ^ 2 +
        6 * (p x t) ^ 2 * iteratedDeriv 2 (fun s ↦ p s t) x +
        12 * deriv (fun s ↦ p s t) x * q x t * deriv (fun s ↦ r s t) x +
        12 * deriv (fun s ↦ p s t) x * r x t * deriv (fun s ↦ q s t) x +
        12 * p x t * deriv (fun s ↦ q s t) x * deriv (fun s ↦ r s t) x +
        6 * p x t * q x t * iteratedDeriv 2 (fun s ↦ r s t) x +
        6 * p x t * r x t * iteratedDeriv 2 (fun s ↦ q s t) x +
        6 * r x t * q x t * iteratedDeriv 2 (fun s ↦ p s t) x) := by
    rw [deriv_t_deriv_x_comm hp x t]
    have hpeq : (fun s ↦ deriv (fun τ ↦ p s τ) t) = fun s ↦
        α₁ * (-iteratedDeriv 3 (fun z ↦ p z t) s +
          6 * (p s t) ^ 2 * deriv (fun z ↦ p z t) s +
          6 * p s t * q s t * deriv (fun z ↦ r z t) s +
          6 * p s t * r s t * deriv (fun z ↦ q z t) s +
          6 * r s t * q s t * deriv (fun z ↦ p z t) s) :=
      funext fun s ↦ sub_eq_zero.mp (hsol s t).1
    rw [hpeq]
    have dp0 := hasDerivAt_of_contDiff4_0 (hpx t) x
    have dp1 := hasDerivAt_of_contDiff4_1 (hpx t) x
    have dp3 := hasDerivAt_of_contDiff4_3 (hpx t) x
    have dq0 := hasDerivAt_of_contDiff4_0 (hqx t) x
    have dq1 := hasDerivAt_of_contDiff4_1 (hqx t) x
    have dr0 := hasDerivAt_of_contDiff4_0 (hrx t) x
    have dr1 := hasDerivAt_of_contDiff4_1 (hrx t) x
    have t1 := ((dp0.pow 2).const_mul 6).fun_mul dp1
    have t2 := ((dp0.const_mul 6).fun_mul dq0).fun_mul dr1
    have t3 := ((dp0.const_mul 6).fun_mul dr0).fun_mul dq1
    have t4 := ((dr0.const_mul 6).fun_mul dq0).fun_mul dp1
    have tall := ((((dp3.neg.fun_add t1).fun_add t2).fun_add t3).fun_add t4).const_mul α₁
    exact (tall.congr_deriv
      (by simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)).deriv
  have hq_xt : deriv (fun τ ↦ deriv (fun s ↦ q s τ) x) t =
      α₁ * (-iteratedDeriv 4 (fun s ↦ q s t) x +
        12 * p x t * deriv (fun s ↦ p s t) x * deriv (fun s ↦ q s t) x +
        6 * (p x t) ^ 2 * iteratedDeriv 2 (fun s ↦ q s t) x +
        12 * (deriv (fun s ↦ p s t) x) ^ 2 * q x t +
        12 * p x t * deriv (fun s ↦ q s t) x * deriv (fun s ↦ p s t) x +
        12 * p x t * q x t * iteratedDeriv 2 (fun s ↦ p s t) x +
        6 * (deriv (fun s ↦ q s t) x) ^ 2 * r x t +
        6 * q x t * deriv (fun s ↦ r s t) x * deriv (fun s ↦ q s t) x +
        6 * q x t * r x t * iteratedDeriv 2 (fun s ↦ q s t) x) := by
    rw [deriv_t_deriv_x_comm hq x t]
    have hqeq : (fun s ↦ deriv (fun τ ↦ q s τ) t) = fun s ↦
        α₁ * (-iteratedDeriv 3 (fun z ↦ q z t) s +
          6 * (p s t) ^ 2 * deriv (fun z ↦ q z t) s +
          12 * p s t * q s t * deriv (fun z ↦ p z t) s +
          6 * q s t * r s t * deriv (fun z ↦ q z t) s) :=
      funext fun s ↦ sub_eq_zero.mp (hsol s t).2.1
    rw [hqeq]
    have dp0 := hasDerivAt_of_contDiff4_0 (hpx t) x
    have dp1 := hasDerivAt_of_contDiff4_1 (hpx t) x
    have dq0 := hasDerivAt_of_contDiff4_0 (hqx t) x
    have dq1 := hasDerivAt_of_contDiff4_1 (hqx t) x
    have dq3 := hasDerivAt_of_contDiff4_3 (hqx t) x
    have dr0 := hasDerivAt_of_contDiff4_0 (hrx t) x
    have t1 := ((dp0.pow 2).const_mul 6).fun_mul dq1
    have t2 := ((dp0.const_mul 12).fun_mul dq0).fun_mul dp1
    have t3 := ((dq0.const_mul 6).fun_mul dr0).fun_mul dq1
    have tall := (((dq3.neg.fun_add t1).fun_add t2).fun_add t3).const_mul α₁
    exact (tall.congr_deriv
      (by simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)).deriv
  have hr_xt : deriv (fun τ ↦ deriv (fun s ↦ r s τ) x) t =
      α₁ * (-iteratedDeriv 4 (fun s ↦ r s t) x +
        12 * p x t * deriv (fun s ↦ p s t) x * deriv (fun s ↦ r s t) x +
        6 * (p x t) ^ 2 * iteratedDeriv 2 (fun s ↦ r s t) x +
        12 * (deriv (fun s ↦ p s t) x) ^ 2 * r x t +
        12 * p x t * deriv (fun s ↦ r s t) x * deriv (fun s ↦ p s t) x +
        12 * p x t * r x t * iteratedDeriv 2 (fun s ↦ p s t) x +
        6 * deriv (fun s ↦ q s t) x * r x t * deriv (fun s ↦ r s t) x +
        6 * q x t * (deriv (fun s ↦ r s t) x) ^ 2 +
        6 * q x t * r x t * iteratedDeriv 2 (fun s ↦ r s t) x) := by
    rw [deriv_t_deriv_x_comm hr x t]
    have hreq : (fun s ↦ deriv (fun τ ↦ r s τ) t) = fun s ↦
        α₁ * (-iteratedDeriv 3 (fun z ↦ r z t) s +
          6 * (p s t) ^ 2 * deriv (fun z ↦ r z t) s +
          12 * p s t * r s t * deriv (fun z ↦ p z t) s +
          6 * q s t * r s t * deriv (fun z ↦ r z t) s) :=
      funext fun s ↦ sub_eq_zero.mp (hsol s t).2.2
    rw [hreq]
    have dp0 := hasDerivAt_of_contDiff4_0 (hpx t) x
    have dp1 := hasDerivAt_of_contDiff4_1 (hpx t) x
    have dq0 := hasDerivAt_of_contDiff4_0 (hqx t) x
    have dr0 := hasDerivAt_of_contDiff4_0 (hrx t) x
    have dr1 := hasDerivAt_of_contDiff4_1 (hrx t) x
    have dr3 := hasDerivAt_of_contDiff4_3 (hrx t) x
    have t1 := ((dp0.pow 2).const_mul 6).fun_mul dr1
    have t2 := ((dp0.const_mul 12).fun_mul dr0).fun_mul dp1
    have t3 := ((dq0.const_mul 6).fun_mul dr0).fun_mul dr1
    have tall := (((dr3.neg.fun_add t1).fun_add t2).fun_add t3).const_mul α₁
    exact (tall.congr_deriv
      (by simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)).deriv
  have hut : deriv (fun τ ↦ (miuraTransform p q r).1 x τ) t =
      deriv (fun τ ↦ deriv (fun s ↦ p s τ) x) t +
      2 * p x t * deriv (fun τ ↦ p x τ) t +
      deriv (fun τ ↦ q x τ) t * r x t + q x t * deriv (fun τ ↦ r x τ) t := by
    have d1 := ((hpx_t.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
    have dp0 := hasDerivAt_of_contDiff4_0 hpt t
    have d2 : HasDerivAt (fun τ ↦ (p x τ) ^ 2)
        (2 * p x t * deriv (fun τ ↦ p x τ) t) t :=
      (dp0.pow 2).congr_deriv (by simp)
    have d3 := (hasDerivAt_of_contDiff4_0 hqt t).fun_mul (hasDerivAt_of_contDiff4_0 hrt t)
    simpa [miuraTransform_fst, add_assoc] using ((d1.fun_add d2).fun_add d3).deriv
  have hvt : deriv (fun τ ↦ (miuraTransform p q r).2.1 x τ) t =
      2 * deriv (fun τ ↦ p x τ) t * q x t + 2 * p x t * deriv (fun τ ↦ q x τ) t +
      deriv (fun τ ↦ deriv (fun s ↦ q s τ) x) t := by
    have d1 : HasDerivAt (fun τ ↦ 2 * p x τ * q x τ)
        (2 * deriv (fun τ ↦ p x τ) t * q x t + 2 * p x t * deriv (fun τ ↦ q x τ) t) t :=
      (((hasDerivAt_of_contDiff4_0 hpt t).const_mul 2).fun_mul
        (hasDerivAt_of_contDiff4_0 hqt t)).congr_deriv (by ring)
    have d2 := ((hqx_t.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
    simpa [miuraTransform_snd_fst] using (d1.fun_add d2).deriv
  have hwt : deriv (fun τ ↦ (miuraTransform p q r).2.2 x τ) t =
      2 * deriv (fun τ ↦ p x τ) t * r x t + 2 * p x t * deriv (fun τ ↦ r x τ) t +
      deriv (fun τ ↦ deriv (fun s ↦ r s τ) x) t := by
    have d1 : HasDerivAt (fun τ ↦ 2 * p x τ * r x τ)
        (2 * deriv (fun τ ↦ p x τ) t * r x t + 2 * p x t * deriv (fun τ ↦ r x τ) t) t :=
      (((hasDerivAt_of_contDiff4_0 hpt t).const_mul 2).fun_mul
        (hasDerivAt_of_contDiff4_0 hrt t)).congr_deriv (by ring)
    have d2 := ((hrx_t.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
    simpa [miuraTransform_snd_snd] using (d1.fun_add d2).deriv
  obtain ⟨hmp, hmq, hmr⟩ := hsol x t
  rw [sub_eq_zero] at hmp hmq hmr
  have hvx : deriv (fun s ↦ (miuraTransform p q r).2.1 s t) x =
      2 * deriv (fun s' ↦ p s' t) x * q x t + 2 * p x t * deriv (fun s' ↦ q s' t) x +
      iteratedDeriv 2 (fun s' ↦ q s' t) x := hvw_x hq x
  have hwx : deriv (fun s ↦ (miuraTransform p q r).2.2 s t) x =
      2 * deriv (fun s' ↦ p s' t) x * r x t + 2 * p x t * deriv (fun s' ↦ r s' t) x +
      iteratedDeriv 2 (fun s' ↦ r s' t) x := hvw_x hr x
  refine ⟨?_, ?_, ?_⟩
  · rw [hut, hp_xt, hmp, hmq, hmr, hux x, hvx, hwx,
      show (fun s ↦ (miuraTransform p q r).1 s t) =
        fun s ↦ deriv (fun z ↦ p z t) s + p s t ^ 2 + q s t * r s t from rfl,
      iteratedDeriv3_miura_u (hpx t) (hqx t) (hrx t) x]
    simp only [miuraTransform_fst, miuraTransform_snd_fst, miuraTransform_snd_snd]
    ring
  · rw [hvt, hq_xt, hmp, hmq, hux x, hvx,
      show (fun s ↦ (miuraTransform p q r).2.1 s t) =
        fun s ↦ 2 * p s t * q s t + deriv (fun z ↦ q z t) s from rfl,
      iteratedDeriv3_miura_vw (hpx t) (hqx t) x]
    simp only [miuraTransform_fst, miuraTransform_snd_fst]
    ring
  · rw [hwt, hr_xt, hmp, hmr, hux x, hwx,
      show (fun s ↦ (miuraTransform p q r).2.2 s t) =
        fun s ↦ 2 * p s t * r s t + deriv (fun z ↦ r z t) s from rfl,
      iteratedDeriv3_miura_vw (hpx t) (hrx t) x]
    simp only [miuraTransform_fst, miuraTransform_snd_snd]
    ring

/-! ### Traveling-wave ODE, matrix form, and fundamental matrix solutions -/

/-- The traveling-wave ODE system `\eqref{ex2ex3}` for the integrable coupled mKdV equations. -/
@[expose] noncomputable def IsIntegrableMKdVODE (k lam : ℝ) (U V W : ℝ → ℝ) (ξ : ℝ) : Prop :=
  iteratedDeriv 3 U ξ - lam ^ 2 * deriv U ξ -
    (6 / k ^ 2) * ((U ξ) ^ 2 * deriv U ξ +
      deriv (fun s ↦ U s * V s * W s) ξ) = 0 ∧
  iteratedDeriv 3 V ξ - lam ^ 2 * deriv V ξ -
    (6 / k ^ 2) * (V ξ * W ξ * deriv V ξ +
      deriv (fun s ↦ (U s) ^ 2 * V s) ξ) = 0 ∧
  iteratedDeriv 3 W ξ - lam ^ 2 * deriv W ξ -
    (6 / k ^ 2) * (V ξ * W ξ * deriv W ξ +
      deriv (fun s ↦ (U s) ^ 2 * W s) ξ) = 0

theorem isIntegrableMKdVODE_def (k lam : ℝ) (U V W : ℝ → ℝ) (ξ : ℝ) :
    IsIntegrableMKdVODE k lam U V W ξ ↔
      iteratedDeriv 3 U ξ - lam ^ 2 * deriv U ξ -
        (6 / k ^ 2) * ((U ξ) ^ 2 * deriv U ξ +
          deriv (fun s ↦ U s * V s * W s) ξ) = 0 ∧
      iteratedDeriv 3 V ξ - lam ^ 2 * deriv V ξ -
        (6 / k ^ 2) * (V ξ * W ξ * deriv V ξ +
          deriv (fun s ↦ (U s) ^ 2 * V s) ξ) = 0 ∧
      iteratedDeriv 3 W ξ - lam ^ 2 * deriv W ξ -
        (6 / k ^ 2) * (V ξ * W ξ * deriv W ξ +
          deriv (fun s ↦ (U s) ^ 2 * W s) ξ) = 0 :=
  Iff.rfl

/-- Matrix differential coefficients of $\mathbf{y}^{(3)}(\xi) - \lambda^2 \mathbf{y}'(\xi)$
(`\eqref{ex2ex4}`–`\eqref{ex2ex5}`). -/
@[expose] noncomputable def ex2LinCoeff (lam : ℝ) :
    Fin 4 → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ -(lam ^ 2) • 1, fun _ ↦ 0]

theorem ex2LinCoeff_def (lam : ℝ) :
    ex2LinCoeff lam = ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ -(lam ^ 2) • 1, fun _ ↦ 0] := rfl

/-- Nonlinear differential vector operator $\mathcal{N}[\mathbf{y}](\xi)$ in `\eqref{ex2ex5}`. -/
@[expose] noncomputable def ex2Nonlin (k : ℝ) (y : ℝ → Fin 3 → ℝ) (ξ : ℝ) : Fin 3 → ℝ :=
  ![(6 / k ^ 2) * (y ξ 0 ^ 2 * deriv (fun s ↦ y s 0) ξ +
      deriv (fun s ↦ y s 0 * y s 1 * y s 2) ξ),
    (6 / k ^ 2) * (y ξ 1 * y ξ 2 * deriv (fun s ↦ y s 1) ξ +
      deriv (fun s ↦ y s 0 ^ 2 * y s 1) ξ),
    (6 / k ^ 2) * (y ξ 1 * y ξ 2 * deriv (fun s ↦ y s 2) ξ +
      deriv (fun s ↦ y s 0 ^ 2 * y s 2) ξ)]

theorem ex2Nonlin_def (k : ℝ) (y : ℝ → Fin 3 → ℝ) (ξ : ℝ) :
    ex2Nonlin k y ξ =
      ![(6 / k ^ 2) * (y ξ 0 ^ 2 * deriv (fun s ↦ y s 0) ξ +
          deriv (fun s ↦ y s 0 * y s 1 * y s 2) ξ),
        (6 / k ^ 2) * (y ξ 1 * y ξ 2 * deriv (fun s ↦ y s 1) ξ +
          deriv (fun s ↦ y s 0 ^ 2 * y s 1) ξ),
        (6 / k ^ 2) * (y ξ 1 * y ξ 2 * deriv (fun s ↦ y s 2) ξ +
          deriv (fun s ↦ y s 0 ^ 2 * y s 2) ξ)] := rfl

/-- Fundamental $3 \times 3$ matrix solutions `\eqref{ex2ex7}`–`\eqref{ex2ex8}`:
$e^{-\lambda \xi} I_3$, $e^{\lambda \xi} I_3$, and $I_3$. -/
@[expose] noncomputable def ex2FundMat (lam : ℝ) :
    Fin 3 → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  ![fun ξ ↦ Real.exp (-lam * ξ) • 1,
    fun ξ ↦ Real.exp (lam * ξ) • 1,
    fun _ ↦ 1]

theorem ex2FundMat_def (lam : ℝ) :
    ex2FundMat lam =
      ![fun ξ ↦ Real.exp (-lam * ξ) • 1,
        fun ξ ↦ Real.exp (lam * ξ) • 1,
        fun _ ↦ 1] := rfl

private lemma iteratedDeriv_pi_apply {m k : ℕ} {f : ℝ → Fin m → ℝ} {x : ℝ}
    (hf : ∀ i : Fin m, ContDiffAt ℝ k (fun t ↦ f t i) x) (j : Fin m) :
    iteratedDeriv k f x j = iteratedDeriv k (fun t ↦ f t j) x := by
  have hdecomp : f = fun t ↦ ∑ i : Fin m, f t i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
    ext t i; simp [Pi.single_apply]
  rw [hdecomp, iteratedDeriv_fun_sum fun i _ ↦
    (hf i).smul_const (Pi.single i (1 : ℝ) : Fin m → ℝ), Finset.sum_apply,
    Finset.sum_eq_single j]
  · rw [iteratedDeriv_smul_const (hf j)]; simp [Pi.single_apply]
  · intro i _ hij; rw [iteratedDeriv_smul_const (hf i)]; simp [hij]
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim

/-- Coordinatewise action of `linearMatrixODE 3 3 (ex2LinCoeff lam)` on $C^3$ functions. -/
theorem lin_ex2LinCoeff_apply (lam : ℝ) {y : ℝ → Fin 3 → ℝ} {ξ : ℝ}
    (hy : ∀ j : Fin 3, ContDiffAt ℝ 3 (fun s ↦ y s j) ξ) (i : Fin 3) :
    linearMatrixODE 3 3 (ex2LinCoeff lam) y ξ i =
      iteratedDeriv 3 (fun s ↦ y s i) ξ - lam ^ 2 * deriv (fun s ↦ y s i) ξ := by
  rw [linearMatrixODE_apply, Fin.sum_univ_four]
  have hd3 : ∀ j : Fin 3, iteratedDeriv 3 y ξ j = iteratedDeriv 3 (fun s ↦ y s j) ξ :=
    iteratedDeriv_pi_apply hy
  have hd1 : ∀ j : Fin 3, deriv y ξ j = deriv (fun s ↦ y s j) ξ := fun j ↦ by
    rw [← iteratedDeriv_one, iteratedDeriv_pi_apply (fun a ↦ (hy a).of_le (by decide)) j,
      iteratedDeriv_one]
  fin_cases i <;>
    simp [ex2LinCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd3, hd1] <;> ring

/-- Matrix equivalence `\eqref{ex2ex4}`: $\hat{\mathcal{L}}[\mathbf{y}](\xi) =
\mathcal{N}[\mathbf{y}](\xi)$ for $\mathbf{y}(\xi) = [U(\xi), V(\xi), W(\xi)]^T$ iff
`IsIntegrableMKdVODE k lam U V W ξ` holds. -/
theorem ex2MatrixForm_iff (k lam : ℝ) {U V W : ℝ → ℝ} {ξ : ℝ}
    (hU : ContDiffAt ℝ 3 U ξ) (hV : ContDiffAt ℝ 3 V ξ) (hW : ContDiffAt ℝ 3 W ξ) :
    linearMatrixODE 3 3 (ex2LinCoeff lam) (fun s ↦ ![U s, V s, W s]) ξ =
      ex2Nonlin k (fun s ↦ ![U s, V s, W s]) ξ ↔
    IsIntegrableMKdVODE k lam U V W ξ := by
  have hy : ∀ j : Fin 3, ContDiffAt ℝ 3 (fun s ↦ ![U s, V s, W s] j) ξ := by
    intro j; fin_cases j <;> assumption
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    lin_ex2LinCoeff_apply lam hy, ex2Nonlin, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, isIntegrableMKdVODE_def, sub_eq_zero]

private lemma deriv_mul_exp2 (c r : ℝ) :
    deriv (fun ξ : ℝ ↦ c * Real.exp (r * ξ)) = fun ξ ↦ (c * r) * Real.exp (r * ξ) := by
  ext ξ
  have h : HasDerivAt (fun x : ℝ ↦ c * Real.exp (r * x))
      (c * (Real.exp (r * ξ) * (r * 1))) ξ :=
    ((hasDerivAt_id ξ).const_mul r).exp.const_mul c
  rw [h.deriv]; ring

private lemma iteratedDeriv_mul_exp2 (n : ℕ) (c r : ℝ) :
    iteratedDeriv n (fun ξ : ℝ ↦ c * Real.exp (r * ξ)) =
      fun ξ ↦ (c * r ^ n) * Real.exp (r * ξ) := by
  induction n generalizing c with
  | zero => ext ξ; simp
  | succ n ih => ext ξ; rw [iteratedDeriv_succ, ih, deriv_mul_exp2]; ring

private lemma iteratedDeriv_exp_mul2 (n : ℕ) (r ξ : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ Real.exp (r * x)) ξ = r ^ n * Real.exp (r * ξ) := by
  have h := congr_fun (iteratedDeriv_mul_exp2 n 1 r) ξ
  simp only [one_mul] at h
  exact h

private lemma matIteratedDeriv_smul_one {m k : ℕ} (f : ℝ → ℝ) (x : ℝ) :
    matIteratedDeriv m k (fun t ↦ f t • (1 : Matrix (Fin m) (Fin m) ℝ)) x =
      iteratedDeriv k f x • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  rw [matIteratedDeriv_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · cases k <;> simp [hij]

/-- Each fundamental matrix solution in `ex2FundMat` solves
$\hat{\mathcal{L}}_{\mathrm{mat}}[\tilde{\mathbf{y}}_l](\xi) = 0$. -/
theorem ex2FundMat_solves (lam : ℝ) (l : Fin 3) (ξ : ℝ) :
    linearMatrixODEMat 3 3 (ex2LinCoeff lam) (ex2FundMat lam l) ξ = 0 := by
  rw [linearMatrixODEMat_apply, Fin.sum_univ_four]
  have hc0 : ex2LinCoeff lam 0 = fun _ ↦ 1 := rfl
  have hc1 : ex2LinCoeff lam 1 = fun _ ↦ 0 := rfl
  have hc2 : ex2LinCoeff lam 2 = fun _ ↦ -(lam ^ 2) • 1 := rfl
  have hc3 : ex2LinCoeff lam 3 = fun _ ↦ 0 := rfl
  rw [hc0, hc1, hc2, hc3]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.reduceSub, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, Matrix.zero_mul, add_zero, Matrix.one_mul,
    Matrix.smul_mul]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
  rcases hl with rfl | rfl | rfl
  · have hfn : ex2FundMat lam 0 =
        fun t ↦ Real.exp (-lam * t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext t i j; simp [ex2FundMat, neg_mul]
    rw [hfn, matIteratedDeriv_smul_one, matIteratedDeriv_smul_one,
      iteratedDeriv_exp_mul2, iteratedDeriv_exp_mul2, smul_smul, ← add_smul]
    convert zero_smul ℝ (1 : Matrix (Fin 3) (Fin 3) ℝ); ring
  · have hfn : ex2FundMat lam 1 =
        fun t ↦ Real.exp (lam * t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
    rw [hfn, matIteratedDeriv_smul_one, matIteratedDeriv_smul_one,
      iteratedDeriv_exp_mul2, iteratedDeriv_exp_mul2, smul_smul, ← add_smul]
    convert zero_smul ℝ (1 : Matrix (Fin 3) (Fin 3) ℝ); ring
  · have hfn : ex2FundMat lam 2 =
        fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext t i j; simp [ex2FundMat]
    rw [hfn, matIteratedDeriv_smul_one, matIteratedDeriv_smul_one]
    simp [iteratedDeriv_const]

/-- Determinant of the $9 \times 9$ block Wronskian matrix (`\eqref{ex2ex9}`) of `ex2FundMat`:
$\det \mathcal{W}(\xi) = -8\lambda^9$. -/
theorem ex2BlockWronskian_det (lam ξ : ℝ) :
    Matrix.det (blockWronskian 3 3 (ex2FundMat lam) ξ) = -8 * lam ^ 9 := by
  let W3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r l ↦ match l with
    | 0 => (-lam) ^ r.val * Real.exp (-lam * ξ)
    | 1 => lam ^ r.val * Real.exp (lam * ξ)
    | 2 => if r.val = 0 then 1 else 0
  have hW3 : Matrix.det W3 = -2 * lam ^ 3 := by
    rw [Matrix.det_fin_three]
    simp only [W3, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, one_mul, ↓reduceIte, Nat.add_one_ne_zero]
    have hexp : Real.exp (-lam * ξ) * Real.exp (lam * ξ) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    trans -2 * lam ^ 3 * (Real.exp (-lam * ξ) * Real.exp (lam * ξ))
    · ring
    · rw [hexp, mul_one]
  have hneg : (fun t ↦ Real.exp (-(lam * t))) = fun t ↦ Real.exp (-lam * t) := by
    ext t; rw [neg_mul]
  have hblk : blockWronskian 3 3 (ex2FundMat lam) ξ =
      Matrix.blockDiagonal (fun _ : Fin 3 ↦ W3) := by
    ext ⟨r, i⟩ ⟨l, j⟩
    rw [blockWronskian_apply, matIteratedDeriv_apply, Matrix.blockDiagonal_apply]
    split_ifs with hij
    · subst hij
      fin_cases l
      · simp [W3, ex2FundMat, hneg, iteratedDeriv_exp_mul2]
      · simp [W3, ex2FundMat, iteratedDeriv_exp_mul2]
      · fin_cases r <;> simp [W3, ex2FundMat, iteratedDeriv_const]
    · have h0 : ∀ l' t, ex2FundMat lam l' t i j = 0 := fun l' t ↦ by
        fin_cases l' <;> simp [ex2FundMat, hij]
      cases hrv : r.val <;> simp [h0]
  rw [hblk, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_fin, hW3]; ring

/-- For $\lambda \ne 0$, the $9 \times 9$ block Wronskian of `ex2FundMat` is nonsingular. -/
theorem ex2BlockWronskian_det_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (ξ : ℝ) :
    Matrix.det (blockWronskian 3 3 (ex2FundMat lam) ξ) ≠ 0 := by
  rw [ex2BlockWronskian_det]; exact mul_ne_zero (by norm_num) (pow_ne_zero 9 hlam)

/-- Traveling-wave reduction (`\eqref{ex2ex2}`): under $\xi = k(x - c t)$ with $k \ne 0$,
$\alpha_1 \ne 0$, and $\lambda^2 = c / (\alpha_1 k^2)$, the traveling-wave ansatz solves the
integrable coupled mKdV PDE `\eqref{ex2ex1b}` iff $(U, V, W)$ solves `\eqref{ex2ex3}`. -/
theorem integrableMKdV_travelingWave_iff {α₁ k c lam : ℝ} (hk : k ≠ 0) (hα : α₁ ≠ 0)
    (hlam : lam ^ 2 = c / (α₁ * k ^ 2)) {U V W : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (hV : ContDiff ℝ 3 V) (hW : ContDiff ℝ 3 W) :
    IsIntegrableMKdVPDE α₁
      (fun x t ↦ U (k * (x - c * t)))
      (fun x t ↦ V (k * (x - c * t)))
      (fun x t ↦ W (k * (x - c * t))) ↔
      ∀ ξ : ℝ, IsIntegrableMKdVODE k lam U V W ξ := by
  have hchain_t : ∀ (F : ℝ → ℝ) (x t : ℝ), ContDiff ℝ 1 F →
      deriv (fun τ ↦ F (k * (x - c * τ))) t = -k * c * deriv F (k * (x - c * t)) := by
    intro F x t hF
    have hd1 := ((hF.differentiable (by decide)).differentiableAt
      (x := k * (x - c * t))).hasDerivAt
    have hd2 : HasDerivAt (fun τ ↦ k * (x - c * τ)) (-k * c) t :=
      (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)).const_mul k).congr_deriv
        (by ring)
    simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using (hd1.comp t hd2).deriv
  have hchain_x1 : ∀ (F : ℝ → ℝ) (x t : ℝ), ContDiff ℝ 1 F →
      deriv (fun s ↦ F (k * (s - c * t))) x = k * deriv F (k * (x - c * t)) := by
    intro F x t hF
    have hd1 := ((hF.differentiable (by decide)).differentiableAt
      (x := k * (x - c * t))).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ k * (s - c * t)) k x :=
      (((hasDerivAt_id x).sub (hasDerivAt_const x (c * t))).const_mul k).congr_deriv (by ring)
    simpa [Function.comp_def, mul_comm] using (hd1.comp x hd2).deriv
  have hchain_x3 : ∀ (F : ℝ → ℝ) (x t : ℝ), ContDiff ℝ 3 F →
      iteratedDeriv 3 (fun s ↦ F (k * (s - c * t))) x =
        k ^ 3 * iteratedDeriv 3 F (k * (x - c * t)) := by
    intro F x t hF
    have h1 : ∀ s, deriv (fun z ↦ F (k * (z - c * t))) s = k * deriv F (k * (s - c * t)) :=
      fun s ↦ hchain_x1 F s t (hF.of_le (by decide))
    have h2 : ∀ s, iteratedDeriv 2 (fun z ↦ F (k * (z - c * t))) s =
        k ^ 2 * iteratedDeriv 2 F (k * (s - c * t)) := by
      intro s
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext h1]
      have hd1 := (((contDiff_deriv_2 hF).differentiable (by decide)).differentiableAt
        (x := k * (s - c * t))).hasDerivAt
      have hd2 : HasDerivAt (fun z ↦ k * (z - c * t)) k s :=
        (((hasDerivAt_id s).sub (hasDerivAt_const s (c * t))).const_mul k).congr_deriv (by ring)
      have hd := ((hd1.comp s hd2).const_mul k).deriv
      dsimp only [Function.comp_def] at hd
      rw [hd, iteratedDeriv_succ, iteratedDeriv_one]; ring
    rw [iteratedDeriv_succ, funext h2]
    have hd1 := (((contDiff_deriv_1 (contDiff_deriv_2 hF)).differentiable
      (by decide)).differentiableAt (x := k * (x - c * t))).hasDerivAt
    have hd2 : HasDerivAt (fun z ↦ k * (z - c * t)) k x :=
      (((hasDerivAt_id x).sub (hasDerivAt_const x (c * t))).const_mul k).congr_deriv (by ring)
    have hd := ((hd1.comp x hd2).const_mul (k ^ 2)).deriv
    dsimp only [Function.comp_def] at hd
    have h2' : (fun z ↦ k ^ 2 * iteratedDeriv 2 F (k * (z - c * t))) =
        fun z ↦ k ^ 2 * deriv (deriv F) (k * (z - c * t)) := by
      ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2', hd, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hprod1 : ∀ ξ, deriv (fun s ↦ U s * V s * W s) ξ =
      deriv U ξ * V ξ * W ξ + U ξ * deriv V ξ * W ξ + U ξ * V ξ * deriv W ξ := by
    intro ξ
    have dU := ((hU.differentiable (by decide)).differentiableAt (x := ξ)).hasDerivAt
    have dV := ((hV.differentiable (by decide)).differentiableAt (x := ξ)).hasDerivAt
    have dW := ((hW.differentiable (by decide)).differentiableAt (x := ξ)).hasDerivAt
    exact ((dU.fun_mul dV).fun_mul dW).deriv.trans (by ring)
  have hprod2 : ∀ {G : ℝ → ℝ}, ContDiff ℝ 3 G → ∀ ξ,
      deriv (fun s ↦ (U s) ^ 2 * G s) ξ =
        2 * U ξ * deriv U ξ * G ξ + (U ξ) ^ 2 * deriv G ξ := by
    intro G hG ξ
    have dU := ((hU.differentiable (by decide)).differentiableAt (x := ξ)).hasDerivAt
    have dG := ((hG.differentiable (by decide)).differentiableAt (x := ξ)).hasDerivAt
    have dU2 : HasDerivAt (fun s ↦ (U s) ^ 2) (2 * U ξ * deriv U ξ) ξ :=
      (dU.pow 2).congr_deriv (by simp)
    exact (dU2.fun_mul dG).deriv.trans (by ring)
  have hc : c = α₁ * k ^ 2 * lam ^ 2 := by rw [hlam]; field_simp [hα, hk]
  constructor
  · intro hpde ξ
    obtain ⟨e1, e2, e3⟩ := hpde (ξ / k) 0
    dsimp only at e1 e2 e3
    have harg : k * (ξ / k - c * 0) = ξ := by field_simp [hk]; ring
    rw [hchain_t U _ _ (hU.of_le (by decide)), hchain_x1 U _ _ (hU.of_le (by decide)),
      hchain_x1 V _ _ (hV.of_le (by decide)), hchain_x1 W _ _ (hW.of_le (by decide)),
      hchain_x3 U _ _ hU, harg, hc] at e1
    rw [hchain_t V _ _ (hV.of_le (by decide)), hchain_x1 U _ _ (hU.of_le (by decide)),
      hchain_x1 V _ _ (hV.of_le (by decide)), hchain_x3 V _ _ hV, harg, hc] at e2
    rw [hchain_t W _ _ (hW.of_le (by decide)), hchain_x1 U _ _ (hU.of_le (by decide)),
      hchain_x1 W _ _ (hW.of_le (by decide)), hchain_x3 W _ _ hW, harg, hc] at e3
    rw [isIntegrableMKdVODE_def, hprod1, hprod2 hV, hprod2 hW]
    have hk3 : α₁ * k ^ 3 ≠ 0 := mul_ne_zero hα (pow_ne_zero 3 hk)
    refine ⟨mul_left_cancel₀ hk3 ?_, mul_left_cancel₀ hk3 ?_, mul_left_cancel₀ hk3 ?_⟩
    · rw [mul_zero, ← e1]; field_simp [hk]; ring
    · rw [mul_zero, ← e2]; field_simp [hk]; ring
    · rw [mul_zero, ← e3]; field_simp [hk]; ring
  · intro hode x t
    obtain ⟨o1, o2, o3⟩ := hode (k * (x - c * t))
    rw [hprod1] at o1
    rw [hprod2 hV] at o2
    rw [hprod2 hW] at o3
    dsimp only
    rw [hchain_t U _ _ (hU.of_le (by decide)), hchain_t V _ _ (hV.of_le (by decide)),
      hchain_t W _ _ (hW.of_le (by decide)), hchain_x1 U _ _ (hU.of_le (by decide)),
      hchain_x1 V _ _ (hV.of_le (by decide)), hchain_x1 W _ _ (hW.of_le (by decide)),
      hchain_x3 U _ _ hU, hchain_x3 V _ _ hV, hchain_x3 W _ _ hW]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_zero (α₁ * k ^ 3), ← o1, hc]; field_simp [hk]; ring
    · rw [← mul_zero (α₁ * k ^ 3), ← o2, hc]; field_simp [hk]; ring
    · rw [← mul_zero (α₁ * k ^ 3), ← o3, hc]; field_simp [hk]; ring

end Papers.arxiv_2508_16542
