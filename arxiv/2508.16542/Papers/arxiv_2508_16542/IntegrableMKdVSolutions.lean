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

public import Papers.arxiv_2508_16542.IntegrableMKdVMiura
public import Papers.arxiv_2508_16542.PowerSeriesInverse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Exact Localized Solutions of the Integrable Coupled KdV / mKdV System

Formalizes Section 4.2 (`Example 2`, `\eqref{ex2ex10}`–`\eqref{mip9}`, `mvp.tex:602-761`) of
Prakash Kumar Das, *A Novel Approach to find Exact Solutions of Nonlinear ODE Systems:
Applications to Coupled Non-Integrable and Integrable mKdV Equations* (`arXiv:2508.16542v1`).

## Source correspondence

- `\eqref{ex2ex10}` (`mvp.tex:610-646`): `ex2Term0`–`ex2Term3`, `ex2SeriesVec`,
  `ex2AdomianTerm`, `ex2Term0_hom`, `ex2Term1_recurrence`–`ex2Term3_recurrence`.
- `\eqref{mip0}`–`\eqref{mip6a}` (`mvp.tex:679-700`): `ex2SeriesCoeffU`–`ex2SeriesCoeffW`,
  `ex2InvCoeffU`–`ex2InvCoeffW`, `ex2_multInv_coeffs`, `ex2InvCoeff_geomTail`,
  `ex2_invOfUnit_and_geomTail`, `ex2_multInv_closedForm`.
- `\eqref{mip7}`–`\eqref{mip9}` & Case 1/2 (`mvp.tex:602`, `mvp.tex:704-761`): `ex2Denom`,
  `ex2SolU`–`ex2SolW`, `ex2SolP`–`ex2SolR`, `ex2KdVSolU`–`ex2KdVSolW`,
  `ex2Sol_eq_div_geomTailSum`, `ex2Denom_pos_of_neg_prod`, `ex2Sol_contDiff`,
  `ex2Sol_solves_ode`, `ex2Sol_solves_integrableMKdVPDE`, `miuraTransform_ex2Sol_eq_ex2KdVSol`,
  `ex2KdVSol_solves_integrableKdVPDE`, `ex2Sol_tendsto_atBot`, `isIntegrableMKdVODE_neg`,
  `ex2Sol_neg_solves_ode`, `ex2Sol_tendsto_atTop_neg`, `ex2KdVSol_neg_solves_integrableKdVPDE`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16542

open Matrix BigOperators Filter Topology

/-! ### MMVP series iterates (`\eqref{ex2ex10}`) and Adomian recurrence -/

/-- Leading term $\mathbf{y}_0(\xi)$ (`\eqref{ex2ex10}`) for Case 1 boundary conditions. -/
@[expose] noncomputable def ex2Term0 (lam c₁ c₂ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![c₁ * Real.exp (lam * ξ), c₂ * Real.exp (lam * ξ), c₃ * Real.exp (lam * ξ)]

@[simp] theorem ex2Term0_apply (lam c₁ c₂ c₃ ξ : ℝ) : ex2Term0 lam c₁ c₂ c₃ ξ =
    ![c₁ * Real.exp (lam * ξ), c₂ * Real.exp (lam * ξ), c₃ * Real.exp (lam * ξ)] := rfl

/-- First MMVP correction term $\mathbf{y}_1(\xi)$ (`\eqref{ex2ex10}`). -/
@[expose] noncomputable def ex2Term1 (k lam c₁ c₂ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![c₁ * (c₁ ^ 2 + 3 * c₂ * c₃) / (4 * k ^ 2 * lam ^ 2) * Real.exp (3 * lam * ξ),
    c₂ * (3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2) * Real.exp (3 * lam * ξ),
    c₃ * (3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2) * Real.exp (3 * lam * ξ)]

@[simp] theorem ex2Term1_apply (k lam c₁ c₂ c₃ ξ : ℝ) : ex2Term1 k lam c₁ c₂ c₃ ξ =
    ![c₁ * (c₁ ^ 2 + 3 * c₂ * c₃) / (4 * k ^ 2 * lam ^ 2) * Real.exp (3 * lam * ξ),
      c₂ * (3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2) * Real.exp (3 * lam * ξ),
      c₃ * (3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2) * Real.exp (3 * lam * ξ)] := rfl

/-- Second MMVP correction term $\mathbf{y}_2(\xi)$ (`\eqref{ex2ex10}`). -/
@[expose] noncomputable def ex2Term2 (k lam c₁ c₂ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![c₁ * (c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + 5 * c₂ ^ 2 * c₃ ^ 2) /
      (16 * k ^ 4 * lam ^ 4) * Real.exp (5 * lam * ξ),
    c₂ * (5 * c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + c₂ ^ 2 * c₃ ^ 2) /
      (16 * k ^ 4 * lam ^ 4) * Real.exp (5 * lam * ξ),
    c₃ * (5 * c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + c₂ ^ 2 * c₃ ^ 2) /
      (16 * k ^ 4 * lam ^ 4) * Real.exp (5 * lam * ξ)]

@[simp] theorem ex2Term2_apply (k lam c₁ c₂ c₃ ξ : ℝ) : ex2Term2 k lam c₁ c₂ c₃ ξ =
    ![c₁ * (c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + 5 * c₂ ^ 2 * c₃ ^ 2) /
        (16 * k ^ 4 * lam ^ 4) * Real.exp (5 * lam * ξ),
      c₂ * (5 * c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + c₂ ^ 2 * c₃ ^ 2) /
        (16 * k ^ 4 * lam ^ 4) * Real.exp (5 * lam * ξ),
      c₃ * (5 * c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + c₂ ^ 2 * c₃ ^ 2) /
        (16 * k ^ 4 * lam ^ 4) * Real.exp (5 * lam * ξ)] := rfl

/-- Third MMVP correction term $\mathbf{y}_3(\xi)$ (`\eqref{ex2ex10}`). -/
@[expose] noncomputable def ex2Term3 (k lam c₁ c₂ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![c₁ * (c₁ ^ 6 + 21 * c₂ * c₃ * c₁ ^ 4 + 35 * c₂ ^ 2 * c₃ ^ 2 * c₁ ^ 2 +
      7 * c₂ ^ 3 * c₃ ^ 3) / (64 * k ^ 6 * lam ^ 6) * Real.exp (7 * lam * ξ),
    c₂ * (7 * c₁ ^ 6 + 35 * c₂ * c₃ * c₁ ^ 4 + 21 * c₂ ^ 2 * c₃ ^ 2 * c₁ ^ 2 +
      c₂ ^ 3 * c₃ ^ 3) / (64 * k ^ 6 * lam ^ 6) * Real.exp (7 * lam * ξ),
    c₃ * (7 * c₁ ^ 6 + 35 * c₂ * c₃ * c₁ ^ 4 + 21 * c₂ ^ 2 * c₃ ^ 2 * c₁ ^ 2 +
      c₂ ^ 3 * c₃ ^ 3) / (64 * k ^ 6 * lam ^ 6) * Real.exp (7 * lam * ξ)]

@[simp] theorem ex2Term3_apply (k lam c₁ c₂ c₃ ξ : ℝ) : ex2Term3 k lam c₁ c₂ c₃ ξ =
    ![c₁ * (c₁ ^ 6 + 21 * c₂ * c₃ * c₁ ^ 4 + 35 * c₂ ^ 2 * c₃ ^ 2 * c₁ ^ 2 +
        7 * c₂ ^ 3 * c₃ ^ 3) / (64 * k ^ 6 * lam ^ 6) * Real.exp (7 * lam * ξ),
      c₂ * (7 * c₁ ^ 6 + 35 * c₂ * c₃ * c₁ ^ 4 + 21 * c₂ ^ 2 * c₃ ^ 2 * c₁ ^ 2 +
        c₂ ^ 3 * c₃ ^ 3) / (64 * k ^ 6 * lam ^ 6) * Real.exp (7 * lam * ξ),
      c₃ * (7 * c₁ ^ 6 + 35 * c₂ * c₃ * c₁ ^ 4 + 21 * c₂ ^ 2 * c₃ ^ 2 * c₁ ^ 2 +
        c₂ ^ 3 * c₃ ^ 3) / (64 * k ^ 6 * lam ^ 6) * Real.exp (7 * lam * ξ)] := rfl

/-- Sequence of MMVP series iterates $(\mathbf{y}_0, \mathbf{y}_1, \mathbf{y}_2, \mathbf{y}_3,
\dots)$ for Example 2. -/
@[expose] noncomputable def ex2SeriesVec (k lam c₁ c₂ c₃ : ℝ) : ℕ → ℝ → Fin 3 → ℝ
  | 0 => ex2Term0 lam c₁ c₂ c₃ | 1 => ex2Term1 k lam c₁ c₂ c₃
  | 2 => ex2Term2 k lam c₁ c₂ c₃ | 3 => ex2Term3 k lam c₁ c₂ c₃ | _ + 4 => fun _ ↦ 0

@[simp] theorem ex2SeriesVec_zero (k lam c₁ c₂ c₃ : ℝ) :
    ex2SeriesVec k lam c₁ c₂ c₃ 0 = ex2Term0 lam c₁ c₂ c₃ := rfl
@[simp] theorem ex2SeriesVec_one (k lam c₁ c₂ c₃ : ℝ) :
    ex2SeriesVec k lam c₁ c₂ c₃ 1 = ex2Term1 k lam c₁ c₂ c₃ := rfl
@[simp] theorem ex2SeriesVec_two (k lam c₁ c₂ c₃ : ℝ) :
    ex2SeriesVec k lam c₁ c₂ c₃ 2 = ex2Term2 k lam c₁ c₂ c₃ := rfl
@[simp] theorem ex2SeriesVec_three (k lam c₁ c₂ c₃ : ℝ) :
    ex2SeriesVec k lam c₁ c₂ c₃ 3 = ex2Term3 k lam c₁ c₂ c₃ := rfl
@[simp] theorem ex2SeriesVec_add_four (k lam c₁ c₂ c₃ : ℝ) (n : ℕ) :
    ex2SeriesVec k lam c₁ c₂ c₃ (n + 4) = fun _ ↦ 0 := rfl

/-- The $n$-th Adomian polynomial $\mathcal{A}_n(\xi)$ (`\eqref{eq1p5}`) for `ex2Nonlin`. -/
@[expose] noncomputable def ex2AdomianTerm (k : ℝ) (y : ℕ → ℝ → Fin 3 → ℝ) (n : ℕ) (ξ : ℝ) :
    Fin 3 → ℝ :=
  ((n.factorial : ℝ)⁻¹) • iteratedDeriv n
    (fun ε : ℝ ↦ ex2Nonlin k (fun s ↦ ∑ l ∈ Finset.range (n + 1), (ε ^ l) • y l s) ξ) 0

@[simp] theorem ex2AdomianTerm_apply (k : ℝ) (y : ℕ → ℝ → Fin 3 → ℝ) (n : ℕ) (ξ : ℝ) :
    ex2AdomianTerm k y n ξ = ((n.factorial : ℝ)⁻¹) • iteratedDeriv n
      (fun ε : ℝ ↦ ex2Nonlin k (fun s ↦ ∑ l ∈ Finset.range (n + 1), (ε ^ l) • y l s) ξ) 0 := rfl

private lemma exp_2lam (lam ξ : ℝ) : Real.exp (2 * lam * ξ) = Real.exp (lam * ξ) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; ring
private lemma exp_3lam (lam ξ : ℝ) : Real.exp (3 * lam * ξ) = Real.exp (lam * ξ) ^ 3 := by
  rw [← Real.exp_nat_mul]; congr 1; ring
private lemma exp_4lam (lam ξ : ℝ) : Real.exp (4 * lam * ξ) = Real.exp (lam * ξ) ^ 4 := by
  rw [← Real.exp_nat_mul]; congr 1; ring
private lemma exp_5lam (lam ξ : ℝ) : Real.exp (5 * lam * ξ) = Real.exp (lam * ξ) ^ 5 := by
  rw [← Real.exp_nat_mul]; congr 1; ring
private lemma exp_7lam (lam ξ : ℝ) : Real.exp (7 * lam * ξ) = Real.exp (lam * ξ) ^ 7 := by
  rw [← Real.exp_nat_mul]; congr 1; ring
private lemma diffAt_cd3 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) : DifferentiableAt ℝ f x :=
  (hf.differentiable (by decide)).differentiableAt
private lemma hasDerivAt_exp_mul (r ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * ξ)) ξ := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (r * ξ)).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul r)
private lemma deriv_mul_exp_sol (c r : ℝ) :
    deriv (fun ξ : ℝ ↦ c * Real.exp (r * ξ)) = fun ξ ↦ (c * r) * Real.exp (r * ξ) := by
  ext ξ; rw [((hasDerivAt_exp_mul r ξ).const_mul c).deriv]; ring
private lemma iteratedDeriv_mul_exp_sol (n : ℕ) (c r : ℝ) :
    iteratedDeriv n (fun ξ : ℝ ↦ c * Real.exp (r * ξ)) =
      fun ξ ↦ (c * r ^ n) * Real.exp (r * ξ) := by
  induction n generalizing c with
  | zero => ext ξ; simp
  | succ n ih => ext ξ; rw [iteratedDeriv_succ, ih, deriv_mul_exp_sol]; ring
private lemma diffAt_vec3_exp (a b c r ξ : ℝ) (j : Fin 3) :
    DifferentiableAt ℝ
      (fun s ↦ (![a * Real.exp (r * s), b * Real.exp (r * s), c * Real.exp (r * s)] :
        Fin 3 → ℝ) j) ξ := by
  fin_cases j <;> exact ((hasDerivAt_exp_mul r ξ).const_mul _).differentiableAt
private lemma contDiffAt_mul_exp2 (c r ξ : ℝ) : ContDiffAt ℝ 3 (fun s ↦ c * Real.exp (r * s)) ξ :=
  contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp ξ (contDiffAt_const.mul contDiffAt_id))
private lemma iteratedDeriv_pi3_sol {k : ℕ} {f : ℝ → Fin 3 → ℝ} {x : ℝ}
    (hf : ∀ i : Fin 3, ContDiffAt ℝ k (fun t ↦ f t i) x) (j : Fin 3) :
    iteratedDeriv k f x j = iteratedDeriv k (fun t ↦ f t j) x := by
  have hdecomp : f = fun t ↦ ∑ i : Fin 3, f t i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) := by
    ext t i; simp [Pi.single_apply]
  rw [hdecomp, iteratedDeriv_fun_sum fun i _ ↦
    (hf i).smul_const (Pi.single i (1 : ℝ) : Fin 3 → ℝ), Finset.sum_apply, Finset.sum_eq_single j]
  · rw [iteratedDeriv_smul_const (hf j)]; simp [Pi.single_apply]
  · intro i _ hij; rw [iteratedDeriv_smul_const (hf i)]; simp [hij]
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim
private lemma ex2_lin_mode_vec (lam a b c m ξ : ℝ) :
    linearMatrixODE 3 3 (ex2LinCoeff lam)
      (fun s ↦ ![a * Real.exp (m * lam * s), b * Real.exp (m * lam * s),
        c * Real.exp (m * lam * s)]) ξ =
    ![a * (m ^ 3 - m) * lam ^ 3 * Real.exp (m * lam * ξ),
      b * (m ^ 3 - m) * lam ^ 3 * Real.exp (m * lam * ξ),
      c * (m ^ 3 - m) * lam ^ 3 * Real.exp (m * lam * ξ)] := by
  have hcd : ∀ j : Fin 3, ContDiffAt ℝ 3 (fun s ↦ (![a * Real.exp (m * lam * s),
      b * Real.exp (m * lam * s), c * Real.exp (m * lam * s)] : Fin 3 → ℝ) j) ξ := fun j ↦ by
    fin_cases j <;> exact contDiffAt_mul_exp2 _ _ ξ
  ext i; rw [lin_ex2LinCoeff_apply lam hcd]
  fin_cases i <;> simp [(hasDerivAt_exp_mul (m * lam) ξ).deriv] <;> ring
private lemma ex2_deriv_uvw {u v w : ℝ → ℝ} {ξ : ℝ} (hu : DifferentiableAt ℝ u ξ)
    (hv : DifferentiableAt ℝ v ξ) (hw : DifferentiableAt ℝ w ξ) :
    deriv (fun s ↦ u s * v s * w s) ξ =
      deriv u ξ * v ξ * w ξ + u ξ * deriv v ξ * w ξ + u ξ * v ξ * deriv w ξ :=
  ((hu.hasDerivAt.fun_mul hv.hasDerivAt).fun_mul hw.hasDerivAt).deriv.trans (by ring)
private lemma ex2_deriv_u2v {u v : ℝ → ℝ} {ξ : ℝ} (hu : DifferentiableAt ℝ u ξ)
    (hv : DifferentiableAt ℝ v ξ) :
    deriv (fun s ↦ u s ^ 2 * v s) ξ = 2 * u ξ * deriv u ξ * v ξ + u ξ ^ 2 * deriv v ξ :=
  (((hu.hasDerivAt.pow 2).congr_deriv (by simp)).fun_mul hv.hasDerivAt).deriv
private abbrev QTrip := ℝ × ℝ × ℝ
private def qD1 (p q r : QTrip) : ℝ := p.2.1 * q.1 * r.1 + p.1 * q.2.1 * r.1 + p.1 * q.1 * r.2.1
private def qD2 (p q r : QTrip) : ℝ :=
  p.2.2 * q.1 * r.1 + p.1 * q.2.2 * r.1 + p.1 * q.1 * r.2.2 +
    p.2.1 * q.2.1 * r.1 + p.2.1 * q.1 * r.2.1 + p.1 * q.2.1 * r.2.1
private noncomputable def qTerm (p q r : QTrip) (ε : ℝ) : ℝ :=
  (p.1 + ε * p.2.1 + ε ^ 2 * p.2.2) * (q.1 + ε * q.2.1 + ε ^ 2 * q.2.2) *
    (r.1 + ε * r.2.1 + ε ^ 2 * r.2.2)
private lemma poly6_derivs (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    ContDiffAt ℝ 2 (fun ε : ℝ ↦
      a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3 + a₄ * ε ^ 4 + a₅ * ε ^ 5 + a₆ * ε ^ 6) 0 ∧
    iteratedDeriv 1 (fun ε : ℝ ↦
      a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3 + a₄ * ε ^ 4 + a₅ * ε ^ 5 + a₆ * ε ^ 6) 0 = a₁ ∧
    iteratedDeriv 2 (fun ε : ℝ ↦
      a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3 + a₄ * ε ^ 4 + a₅ * ε ^ 5 + a₆ * ε ^ 6) 0 =
      2 * a₂ := by
  have hc (k : ℕ) (a : ℝ) : ContDiffAt ℝ 2 (fun ε : ℝ ↦ a * ε ^ k) 0 :=
    contDiffAt_const.mul (contDiffAt_id.pow k)
  have hcd : ContDiffAt ℝ 2 (fun ε : ℝ ↦
      a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3 + a₄ * ε ^ 4 + a₅ * ε ^ 5 + a₆ * ε ^ 6) 0 :=
    ((((((contDiffAt_const (c := a₀)).add (contDiffAt_const.mul contDiffAt_id)).add (hc 2 a₂)).add
      (hc 3 a₃)).add (hc 4 a₄)).add (hc 5 a₅)).add (hc 6 a₆)
  have hd1 : deriv (fun ε : ℝ ↦ a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3 +
      a₄ * ε ^ 4 + a₅ * ε ^ 5 + a₆ * ε ^ 6) = fun ε ↦
      a₁ + 2 * a₂ * ε + 3 * a₃ * ε ^ 2 + 4 * a₄ * ε ^ 3 + 5 * a₅ * ε ^ 4 + 6 * a₆ * ε ^ 5 := by
    ext ε; rw [(((((((hasDerivAt_const ε a₀).fun_add ((hasDerivAt_id' ε).const_mul a₁)).fun_add
      ((hasDerivAt_pow 2 ε).const_mul a₂)).fun_add ((hasDerivAt_pow 3 ε).const_mul a₃)).fun_add
      ((hasDerivAt_pow 4 ε).const_mul a₄)).fun_add ((hasDerivAt_pow 5 ε).const_mul a₅)).fun_add
      ((hasDerivAt_pow 6 ε).const_mul a₆)).deriv]; ring
  have hd2 : deriv (fun ε : ℝ ↦ a₁ + 2 * a₂ * ε + 3 * a₃ * ε ^ 2 + 4 * a₄ * ε ^ 3 +
      5 * a₅ * ε ^ 4 + 6 * a₆ * ε ^ 5) 0 = 2 * a₂ := by
    rw [((((((hasDerivAt_const (0 : ℝ) a₁).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * a₂))).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * a₃))).fun_add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * a₄))).fun_add
      ((hasDerivAt_pow 4 (0 : ℝ)).const_mul (5 * a₅))).fun_add
      ((hasDerivAt_pow 5 (0 : ℝ)).const_mul (6 * a₆))).deriv]; ring
  exact ⟨hcd, by rw [iteratedDeriv_one, hd1]; simp,
    by rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]⟩
private lemma trilin_quad_props (p q r : QTrip) :
    ContDiffAt ℝ 2 (qTerm p q r) 0 ∧ iteratedDeriv 1 (qTerm p q r) 0 = qD1 p q r ∧
      iteratedDeriv 2 (qTerm p q r) 0 = 2 * qD2 p q r := by
  have hpoly : qTerm p q r = fun ε ↦ (p.1 * q.1 * r.1) + qD1 p q r * ε + qD2 p q r * ε ^ 2 +
      (p.2.2 * q.2.1 * r.1 + p.2.2 * q.1 * r.2.1 + p.2.1 * q.2.2 * r.1 + p.1 * q.2.2 * r.2.1 +
        p.2.1 * q.1 * r.2.2 + p.1 * q.2.1 * r.2.2 + p.2.1 * q.2.1 * r.2.1) * ε ^ 3 +
      (p.2.2 * q.2.2 * r.1 + p.2.2 * q.1 * r.2.2 + p.1 * q.2.2 * r.2.2 + p.2.2 * q.2.1 * r.2.1 +
        p.2.1 * q.2.2 * r.2.1 + p.2.1 * q.2.1 * r.2.2) * ε ^ 4 +
      (p.2.2 * q.2.2 * r.2.1 + p.2.2 * q.2.1 * r.2.2 + p.2.1 * q.2.2 * r.2.2) * ε ^ 5 +
      (p.2.2 * q.2.2 * r.2.2) * ε ^ 6 := by ext ε; dsimp [qTerm, qD1, qD2]; ring
  rw [hpoly]; exact poly6_derivs _ _ _ _ _ _ _
private lemma sum4_trilin_quad (c : ℝ) (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : QTrip) :
    ContDiffAt ℝ 2 (fun ε ↦
      c * (qTerm p₁ q₁ r₁ ε + qTerm p₂ q₂ r₂ ε + qTerm p₃ q₃ r₃ ε + qTerm p₄ q₄ r₄ ε)) 0 ∧
    iteratedDeriv 1 (fun ε ↦
      c * (qTerm p₁ q₁ r₁ ε + qTerm p₂ q₂ r₂ ε + qTerm p₃ q₃ r₃ ε + qTerm p₄ q₄ r₄ ε)) 0 =
      c * (qD1 p₁ q₁ r₁ + qD1 p₂ q₂ r₂ + qD1 p₃ q₃ r₃ + qD1 p₄ q₄ r₄) ∧
    iteratedDeriv 2 (fun ε ↦
      c * (qTerm p₁ q₁ r₁ ε + qTerm p₂ q₂ r₂ ε + qTerm p₃ q₃ r₃ ε + qTerm p₄ q₄ r₄ ε)) 0 =
      2 * c * (qD2 p₁ q₁ r₁ + qD2 p₂ q₂ r₂ + qD2 p₃ q₃ r₃ + qD2 p₄ q₄ r₄) := by
  have h1 := trilin_quad_props p₁ q₁ r₁; have h2 := trilin_quad_props p₂ q₂ r₂
  have h3 := trilin_quad_props p₃ q₃ r₃; have h4 := trilin_quad_props p₄ q₄ r₄
  have hle : (1 : WithTop ℕ∞) ≤ 2 := by decide
  refine ⟨contDiffAt_const.mul (((h1.1.add h2.1).add h3.1).add h4.1), ?_, ?_⟩
  · rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_add (((h1.1.add h2.1).add h3.1).of_le hle) (h4.1.of_le hle),
      iteratedDeriv_fun_add ((h1.1.add h2.1).of_le hle) (h3.1.of_le hle),
      iteratedDeriv_fun_add (h1.1.of_le hle) (h2.1.of_le hle), h1.2.1, h2.2.1, h3.2.1, h4.2.1]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_add ((h1.1.add h2.1).add h3.1) h4.1,
      iteratedDeriv_fun_add (h1.1.add h2.1) h3.1, iteratedDeriv_fun_add h1.1 h2.1,
      h1.2.2, h2.2.2, h3.2.2, h4.2.2]; ring
private noncomputable def ex2QuadTup (y₀ y₁ y₂ : ℝ → Fin 3 → ℝ) (ξ : ℝ) (i : Fin 3) :
    (QTrip × QTrip × QTrip × QTrip) × (QTrip × QTrip × QTrip × QTrip) ×
      (QTrip × QTrip × QTrip × QTrip) :=
  let Y : Fin 3 → QTrip := fun j ↦ (y₀ ξ j, y₁ ξ j, y₂ ξ j)
  let dY : Fin 3 → QTrip := fun j ↦
    (deriv (fun s ↦ y₀ s j) ξ, deriv (fun s ↦ y₁ s j) ξ, deriv (fun s ↦ y₂ s j) ξ)
  match i.1 with
  | 0 => ((Y 0, dY 0, Y 0, Y 0), (Y 0, Y 1, dY 1, Y 1), (dY 0, Y 2, Y 2, dY 2))
  | 1 => ((Y 1, Y 1, Y 0, Y 0), (Y 2, dY 0, dY 0, Y 0), (dY 1, Y 0, Y 1, dY 1))
  | _ => ((Y 1, Y 2, Y 0, Y 0), (Y 2, dY 0, dY 0, Y 0), (dY 2, Y 0, Y 2, dY 2))
private lemma ex2QuadTup_zero (y₀ y₁ y₂ : ℝ → Fin 3 → ℝ) (ξ : ℝ) :
    ex2QuadTup y₀ y₁ y₂ ξ 0 =
      let Y : Fin 3 → QTrip := fun j ↦ (y₀ ξ j, y₁ ξ j, y₂ ξ j)
      let dY : Fin 3 → QTrip := fun j ↦
        (deriv (fun s ↦ y₀ s j) ξ, deriv (fun s ↦ y₁ s j) ξ, deriv (fun s ↦ y₂ s j) ξ)
      ((Y 0, dY 0, Y 0, Y 0), (Y 0, Y 1, dY 1, Y 1), (dY 0, Y 2, Y 2, dY 2)) := rfl
private lemma ex2QuadTup_one (y₀ y₁ y₂ : ℝ → Fin 3 → ℝ) (ξ : ℝ) :
    ex2QuadTup y₀ y₁ y₂ ξ 1 =
      let Y : Fin 3 → QTrip := fun j ↦ (y₀ ξ j, y₁ ξ j, y₂ ξ j)
      let dY : Fin 3 → QTrip := fun j ↦
        (deriv (fun s ↦ y₀ s j) ξ, deriv (fun s ↦ y₁ s j) ξ, deriv (fun s ↦ y₂ s j) ξ)
      ((Y 1, Y 1, Y 0, Y 0), (Y 2, dY 0, dY 0, Y 0), (dY 1, Y 0, Y 1, dY 1)) := rfl
private lemma ex2QuadTup_two (y₀ y₁ y₂ : ℝ → Fin 3 → ℝ) (ξ : ℝ) :
    ex2QuadTup y₀ y₁ y₂ ξ 2 =
      let Y : Fin 3 → QTrip := fun j ↦ (y₀ ξ j, y₁ ξ j, y₂ ξ j)
      let dY : Fin 3 → QTrip := fun j ↦
        (deriv (fun s ↦ y₀ s j) ξ, deriv (fun s ↦ y₁ s j) ξ, deriv (fun s ↦ y₂ s j) ξ)
      ((Y 1, Y 2, Y 0, Y 0), (Y 2, dY 0, dY 0, Y 0), (dY 2, Y 0, Y 2, dY 2)) := rfl
private noncomputable def qEval (p : QTrip) (ε : ℝ) : ℝ :=
  p.1 + ε * p.2.1 + ε ^ 2 * p.2.2
private lemma ex2Nonlin_quad_eq (k : ℝ) (y₀ y₁ y₂ : ℝ → Fin 3 → ℝ) (ξ : ℝ)
    (hy0 : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ y₀ s j) ξ)
    (hy1 : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ y₁ s j) ξ)
    (hy2 : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ y₂ s j) ξ) (i : Fin 3) :
    let t := ex2QuadTup y₀ y₁ y₂ ξ i
    (fun ε : ℝ ↦ ex2Nonlin k (fun s ↦ y₀ s + ε • y₁ s + ε ^ 2 • y₂ s) ξ i) =
      fun ε ↦ (6 / k ^ 2) *
        (qTerm t.1.1 t.2.1.1 t.2.2.1 ε + qTerm t.1.2.1 t.2.1.2.1 t.2.2.2.1 ε +
         qTerm t.1.2.2.1 t.2.1.2.2.1 t.2.2.2.2.1 ε +
         qTerm t.1.2.2.2 t.2.1.2.2.2 t.2.2.2.2.2 ε) := by
  intro t
  have hd (j : Fin 3) (ε : ℝ) :=
    ((hy0 j).fun_add ((hy1 j).const_mul ε)).fun_add ((hy2 j).const_mul (ε ^ 2))
  have hdv (j : Fin 3) (ε : ℝ) :
      deriv (fun s ↦ y₀ s j + ε * y₁ s j + ε ^ 2 * y₂ s j) ξ =
        deriv (fun s ↦ y₀ s j) ξ + ε * deriv (fun s ↦ y₁ s j) ξ +
          ε ^ 2 * deriv (fun s ↦ y₂ s j) ξ := by
    rw [deriv_fun_add ((hy0 j).fun_add ((hy1 j).const_mul ε)) ((hy2 j).const_mul (ε ^ 2)),
      deriv_fun_add (hy0 j) ((hy1 j).const_mul ε), deriv_const_mul_field, deriv_const_mul_field]
  have hqt (p q r : QTrip) (ε : ℝ) : qTerm p q r ε = qEval p ε * qEval q ε * qEval r ε := rfl
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · ext ε
    simp only [ex2Nonlin_def, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      t, ex2QuadTup_zero, hqt]
    rw [ex2_deriv_uvw (hd 0 ε) (hd 1 ε) (hd 2 ε)]; simp only [hdv]
    dsimp only [qEval]; ring
  · ext ε
    simp only [ex2Nonlin_def, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, t, ex2QuadTup_one, hqt]
    rw [ex2_deriv_u2v (hd 0 ε) (hd 1 ε)]; simp only [hdv]
    dsimp only [qEval]; ring
  · ext ε
    simp only [ex2Nonlin_def, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      t, ex2QuadTup_two, hqt]
    rw [ex2_deriv_u2v (hd 0 ε) (hd 2 ε)]; simp only [hdv]
    dsimp only [qEval]; ring
private lemma ex2_adomian_quad_eval {k : ℝ} {y₀ y₁ y₂ : ℝ → Fin 3 → ℝ} {ξ : ℝ}
    (hy0 : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ y₀ s j) ξ)
    (hy1 : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ y₁ s j) ξ)
    (hy2 : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ y₂ s j) ξ) :
    (∀ i : Fin 3, iteratedDeriv 1
      (fun ε : ℝ ↦ ex2Nonlin k (fun s ↦ y₀ s + ε • y₁ s + ε ^ 2 • y₂ s) ξ) 0 i =
      let t := ex2QuadTup y₀ y₁ y₂ ξ i
      (6 / k ^ 2) * (qD1 t.1.1 t.2.1.1 t.2.2.1 + qD1 t.1.2.1 t.2.1.2.1 t.2.2.2.1 +
        qD1 t.1.2.2.1 t.2.1.2.2.1 t.2.2.2.2.1 + qD1 t.1.2.2.2 t.2.1.2.2.2 t.2.2.2.2.2)) ∧
    (∀ i : Fin 3, iteratedDeriv 2
      (fun ε : ℝ ↦ ex2Nonlin k (fun s ↦ y₀ s + ε • y₁ s + ε ^ 2 • y₂ s) ξ) 0 i =
      let t := ex2QuadTup y₀ y₁ y₂ ξ i
      2 * (6 / k ^ 2) * (qD2 t.1.1 t.2.1.1 t.2.2.1 + qD2 t.1.2.1 t.2.1.2.1 t.2.2.2.1 +
        qD2 t.1.2.2.1 t.2.1.2.2.1 t.2.2.2.2.1 + qD2 t.1.2.2.2 t.2.1.2.2.2 t.2.2.2.2.2)) := by
  have heq (j : Fin 3) := ex2Nonlin_quad_eq k y₀ y₁ y₂ ξ hy0 hy1 hy2 j
  have hcd (j : Fin 3) : ContDiffAt ℝ 2
      (fun ε : ℝ ↦ ex2Nonlin k (fun s ↦ y₀ s + ε • y₁ s + ε ^ 2 • y₂ s) ξ j) 0 := by
    rw [heq j]; exact (sum4_trilin_quad ..).1
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [iteratedDeriv_pi3_sol
      (f := fun ε : ℝ ↦ ex2Nonlin k (fun s ↦ y₀ s + ε • y₁ s + ε ^ 2 • y₂ s) ξ)
      (fun j ↦ (hcd j).of_le (by decide)) i, heq i]; exact (sum4_trilin_quad ..).2.1
  · rw [iteratedDeriv_pi3_sol
      (f := fun ε : ℝ ↦ ex2Nonlin k (fun s ↦ y₀ s + ε • y₁ s + ε ^ 2 • y₂ s) ξ) hcd i, heq i]
    exact (sum4_trilin_quad ..).2.2

/-- $\mathbf{y}_0(\xi)$ solves $\hat{\mathcal{L}}[\mathbf{y}_0](\xi) = 0$. -/
theorem ex2Term0_hom (lam c₁ c₂ c₃ ξ : ℝ) :
    linearMatrixODE 3 3 (ex2LinCoeff lam) (ex2Term0 lam c₁ c₂ c₃) ξ = 0 := by
  have heq : ex2Term0 lam c₁ c₂ c₃ = fun s ↦ ![c₁ * Real.exp (1 * lam * s),
      c₂ * Real.exp (1 * lam * s), c₃ * Real.exp (1 * lam * s)] := by ext s i; simp [ex2Term0]
  rw [heq, ex2_lin_mode_vec]; ext i; fin_cases i <;> simp

/-- $\mathbf{y}_1(\xi)$ satisfies $\hat{\mathcal{L}}[\mathbf{y}_1](\xi) = \mathcal{A}_0(\xi)$. -/
theorem ex2Term1_recurrence {k lam : ℝ} (hk : k ≠ 0) (hlam : lam ≠ 0) (c₁ c₂ c₃ ξ : ℝ) :
    linearMatrixODE 3 3 (ex2LinCoeff lam) (ex2Term1 k lam c₁ c₂ c₃) ξ =
      ex2AdomianTerm k (ex2SeriesVec k lam c₁ c₂ c₃) 0 ξ := by
  have hd0 := diffAt_vec3_exp c₁ c₂ c₃ lam ξ
  rw [show ex2Term1 k lam c₁ c₂ c₃ = fun s ↦ ![_, _, _] from rfl, ex2_lin_mode_vec,
    ex2AdomianTerm_apply]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, zero_add,
    Finset.sum_range_one, pow_zero, ex2SeriesVec_zero, iteratedDeriv_zero, ex2Nonlin_def,
    ex2Term0_apply]
  ext i; fin_cases i
  · rw [ex2_deriv_uvw (hd0 0) (hd0 1) (hd0 2)]
    simp [(hasDerivAt_exp_mul lam ξ).deriv, exp_3lam]; field_simp [hk, hlam]; ring
  · rw [ex2_deriv_u2v (hd0 0) (hd0 1)]
    simp [(hasDerivAt_exp_mul lam ξ).deriv, exp_3lam]; field_simp [hk, hlam]; ring
  · rw [ex2_deriv_u2v (hd0 0) (hd0 2)]
    simp [(hasDerivAt_exp_mul lam ξ).deriv, exp_3lam]; field_simp [hk, hlam]; ring

/-- $\mathbf{y}_2(\xi)$ satisfies $\hat{\mathcal{L}}[\mathbf{y}_2](\xi) = \mathcal{A}_1(\xi)$. -/
theorem ex2Term2_recurrence {k lam : ℝ} (hk : k ≠ 0) (hlam : lam ≠ 0) (c₁ c₂ c₃ ξ : ℝ) :
    linearMatrixODE 3 3 (ex2LinCoeff lam) (ex2Term2 k lam c₁ c₂ c₃) ξ =
      ex2AdomianTerm k (ex2SeriesVec k lam c₁ c₂ c₃) 1 ξ := by
  have hd0 := diffAt_vec3_exp c₁ c₂ c₃ lam ξ
  have hd1 := diffAt_vec3_exp (c₁ * (c₁ ^ 2 + 3 * c₂ * c₃) / (4 * k ^ 2 * lam ^ 2))
    (c₂ * (3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2))
    (c₃ * (3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)) (3 * lam) ξ
  have hsum : (fun ε : ℝ ↦ ex2Nonlin k (fun s ↦ ∑ l ∈ Finset.range 2,
      (ε ^ l) • ex2SeriesVec k lam c₁ c₂ c₃ l s) ξ) = fun ε ↦
        ex2Nonlin k (fun s ↦ ex2Term0 lam c₁ c₂ c₃ s + ε • ex2Term1 k lam c₁ c₂ c₃ s +
          ε ^ 2 • (fun _ ↦ (0 : Fin 3 → ℝ)) s) ξ := by
    ext ε i; congr 2; ext s j; fin_cases j <;> simp [Finset.sum_range_succ]
  rw [show ex2Term2 k lam c₁ c₂ c₃ = fun s ↦ ![_, _, _] from rfl, ex2_lin_mode_vec,
    ex2AdomianTerm_apply]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, show (1 : ℕ) + 1 = 2 from rfl,
    hsum]
  ext i
  rw [(ex2_adomian_quad_eval (k := k) (y₀ := ex2Term0 lam c₁ c₂ c₃)
    (y₁ := ex2Term1 k lam c₁ c₂ c₃) (y₂ := fun _ ↦ (0 : Fin 3 → ℝ)) hd0 hd1
    (fun _ ↦ differentiableAt_const _)).1 i]
  fin_cases i <;>
    (simp only [ex2QuadTup, qD1, ex2Term0, ex2Term1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, deriv_mul_exp_sol];
     simp [exp_3lam, exp_5lam]; field_simp [hk, hlam]; ring)

/-- $\mathbf{y}_3(\xi)$ satisfies $\hat{\mathcal{L}}[\mathbf{y}_3](\xi) = \mathcal{A}_2(\xi)$. -/
theorem ex2Term3_recurrence {k lam : ℝ} (hk : k ≠ 0) (hlam : lam ≠ 0) (c₁ c₂ c₃ ξ : ℝ) :
    linearMatrixODE 3 3 (ex2LinCoeff lam) (ex2Term3 k lam c₁ c₂ c₃) ξ =
      ex2AdomianTerm k (ex2SeriesVec k lam c₁ c₂ c₃) 2 ξ := by
  have hd0 := diffAt_vec3_exp c₁ c₂ c₃ lam ξ
  have hd1 := diffAt_vec3_exp (c₁ * (c₁ ^ 2 + 3 * c₂ * c₃) / (4 * k ^ 2 * lam ^ 2))
    (c₂ * (3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2))
    (c₃ * (3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)) (3 * lam) ξ
  have hd2 := diffAt_vec3_exp
    (c₁ * (c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + 5 * c₂ ^ 2 * c₃ ^ 2) / (16 * k ^ 4 * lam ^ 4))
    (c₂ * (5 * c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + c₂ ^ 2 * c₃ ^ 2) / (16 * k ^ 4 * lam ^ 4))
    (c₃ * (5 * c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + c₂ ^ 2 * c₃ ^ 2) / (16 * k ^ 4 * lam ^ 4))
    (5 * lam) ξ
  have hsum : (fun ε : ℝ ↦ ex2Nonlin k (fun s ↦ ∑ l ∈ Finset.range 3,
      (ε ^ l) • ex2SeriesVec k lam c₁ c₂ c₃ l s) ξ) = fun ε ↦
        ex2Nonlin k (fun s ↦ ex2Term0 lam c₁ c₂ c₃ s + ε • ex2Term1 k lam c₁ c₂ c₃ s +
          ε ^ 2 • ex2Term2 k lam c₁ c₂ c₃ s) ξ := by
    ext ε i; congr 2; ext s j; fin_cases j <;> simp [Finset.sum_range_succ, add_assoc]
  rw [show ex2Term3 k lam c₁ c₂ c₃ = fun s ↦ ![_, _, _] from rfl, ex2_lin_mode_vec,
    ex2AdomianTerm_apply]
  simp only [Nat.factorial_two, Nat.cast_ofNat, show (2 : ℕ) + 1 = 3 from rfl, hsum]
  ext i
  have hq := (ex2_adomian_quad_eval (k := k) (y₀ := ex2Term0 lam c₁ c₂ c₃)
    (y₁ := ex2Term1 k lam c₁ c₂ c₃) (y₂ := ex2Term2 k lam c₁ c₂ c₃) hd0 hd1 hd2).2 i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hq]
  fin_cases i <;>
    (simp only [ex2QuadTup, qD2, ex2Term0, ex2Term1, ex2Term2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, deriv_mul_exp_sol];
     simp [exp_3lam, exp_5lam, exp_7lam]; field_simp [hk, hlam]; ring)

/-! ### Multiplicative inverse series (`\eqref{mip0}`), geometric tail, and `\eqref{mip6a}` -/

/-- Leading MMVP coefficients $(u_0, u_1, u_2, u_3)$ of $U(\zeta)/\zeta$ in $(\zeta^2)^n$. -/
@[expose] noncomputable def ex2SeriesCoeffU (k lam c₁ c₂ c₃ : ℝ) : ℕ → ℝ
  | 0 => c₁ | 1 => c₁ * (c₁ ^ 2 + 3 * c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
  | 2 => c₁ * (c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + 5 * c₂ ^ 2 * c₃ ^ 2) / (16 * k ^ 4 * lam ^ 4)
  | 3 => c₁ * (c₁ ^ 6 + 21 * c₂ * c₃ * c₁ ^ 4 + 35 * c₂ ^ 2 * c₃ ^ 2 * c₁ ^ 2 +
      7 * c₂ ^ 3 * c₃ ^ 3) / (64 * k ^ 6 * lam ^ 6) | _ + 4 => 0

/-- Leading MMVP coefficients $(v_0, v_1, v_2, v_3)$ of $V(\zeta)/\zeta$ in $(\zeta^2)^n$. -/
@[expose] noncomputable def ex2SeriesCoeffV (k lam c₁ c₂ c₃ : ℝ) : ℕ → ℝ
  | 0 => c₂ | 1 => c₂ * (3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
  | 2 => c₂ * (5 * c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + c₂ ^ 2 * c₃ ^ 2) / (16 * k ^ 4 * lam ^ 4)
  | 3 => c₂ * (7 * c₁ ^ 6 + 35 * c₂ * c₃ * c₁ ^ 4 + 21 * c₂ ^ 2 * c₃ ^ 2 * c₁ ^ 2 +
      c₂ ^ 3 * c₃ ^ 3) / (64 * k ^ 6 * lam ^ 6) | _ + 4 => 0

/-- Leading MMVP coefficients $(w_0, w_1, w_2, w_3)$ of $W(\zeta)/\zeta$ in $(\zeta^2)^n$. -/
@[expose] noncomputable def ex2SeriesCoeffW (k lam c₁ c₂ c₃ : ℝ) : ℕ → ℝ
  | 0 => c₃ | 1 => c₃ * (3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
  | 2 => c₃ * (5 * c₁ ^ 4 + 10 * c₂ * c₃ * c₁ ^ 2 + c₂ ^ 2 * c₃ ^ 2) / (16 * k ^ 4 * lam ^ 4)
  | 3 => c₃ * (7 * c₁ ^ 6 + 35 * c₂ * c₃ * c₁ ^ 4 + 21 * c₂ ^ 2 * c₃ ^ 2 * c₁ ^ 2 +
      c₂ ^ 3 * c₃ ^ 3) / (64 * k ^ 6 * lam ^ 6) | _ + 4 => 0

/-- Geometric-tail inverse coefficients of $(U(\zeta)/\zeta)^{-1}$ (`\eqref{mip0}`). -/
@[expose] noncomputable def ex2InvCoeffU (k lam c₁ c₂ c₃ : ℝ) : ℕ → ℝ
  | 0 => c₁⁻¹ | 1 => -(c₁ ^ 2 + 3 * c₂ * c₃) / (4 * k ^ 2 * lam ^ 2 * c₁)
  | n + 2 => -(c₂ * c₃ * (c₁ ^ 2 - c₂ * c₃)) / (4 * k ^ 4 * lam ^ 4 * c₁) *
      ((c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)) ^ n

/-- Geometric-tail inverse coefficients of $(V(\zeta)/\zeta)^{-1}$ (`\eqref{mip0}`). -/
@[expose] noncomputable def ex2InvCoeffV (k lam c₁ c₂ c₃ : ℝ) : ℕ → ℝ
  | 0 => c₂⁻¹ | 1 => -(3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2 * c₂)
  | n + 2 => -(c₁ ^ 2 * (c₂ * c₃ - c₁ ^ 2)) / (4 * k ^ 4 * lam ^ 4 * c₂) *
      (-(c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)) ^ n

/-- Geometric-tail inverse coefficients of $(W(\zeta)/\zeta)^{-1}$ (`\eqref{mip0}`). -/
@[expose] noncomputable def ex2InvCoeffW (k lam c₁ c₂ c₃ : ℝ) : ℕ → ℝ
  | 0 => c₃⁻¹ | 1 => -(3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2 * c₃)
  | n + 2 => -(c₁ ^ 2 * (c₂ * c₃ - c₁ ^ 2)) / (4 * k ^ 4 * lam ^ 4 * c₃) *
      (-(c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)) ^ n

private lemma multInvRec_4_eq (a b : ℕ → ℝ) (c : ℝ) (hb0 : b 0 = c)
    (h1 : -c * (a 1 * b 0) = b 1) (h2 : -c * (a 1 * b 1 + a 2 * b 0) = b 2)
    (h3 : -c * (a 1 * b 2 + a 2 * b 1 + a 3 * b 0) = b 3) :
    ∀ n < 4, multInvRec a c n = b n := by
  intro n hn
  have hm0 : multInvRec a c 0 = b 0 := by rw [multInvRec_zero, hb0]
  have hm1 : multInvRec a c 1 = b 1 := by
    rw [multInvRec_succ, Finset.sum_range_one, Nat.sub_zero, hm0]; exact h1
  have hm2 : multInvRec a c 2 = b 2 := by
    rw [multInvRec_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
      hm0, hm1]; exact h2
  have hm3 : multInvRec a c 3 = b 3 := by
    rw [multInvRec_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.sub_zero, show (2 : ℕ) - 1 = 1 from rfl, Nat.sub_self, hm0, hm1, hm2]; exact h3
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> assumption
private lemma ex2_multInv_rec_UVW {k lam c₁ c₂ c₃ : ℝ} (hk : k ≠ 0) (hlam : lam ≠ 0)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    ((∀ n < 4, multInvRec (ex2SeriesCoeffU k lam c₁ c₂ c₃) c₁⁻¹ n =
        ex2InvCoeffU k lam c₁ c₂ c₃ n) ∧
      (∀ n < 4, multInvRec (ex2SeriesCoeffV k lam c₁ c₂ c₃) c₂⁻¹ n =
        ex2InvCoeffV k lam c₁ c₂ c₃ n) ∧
      (∀ n < 4, multInvRec (ex2SeriesCoeffW k lam c₁ c₂ c₃) c₃⁻¹ n =
        ex2InvCoeffW k lam c₁ c₂ c₃ n)) ∧
    ((∀ n < 4, multInvRec (ex2InvCoeffU k lam c₁ c₂ c₃) c₁ n =
        ex2SeriesCoeffU k lam c₁ c₂ c₃ n) ∧
      (∀ n < 4, multInvRec (ex2InvCoeffV k lam c₁ c₂ c₃) c₂ n =
        ex2SeriesCoeffV k lam c₁ c₂ c₃ n) ∧
      (∀ n < 4, multInvRec (ex2InvCoeffW k lam c₁ c₂ c₃) c₃ n =
        ex2SeriesCoeffW k lam c₁ c₂ c₃ n)) := by
  refine ⟨⟨multInvRec_4_eq _ _ _ rfl ?_ ?_ ?_, multInvRec_4_eq _ _ _ rfl ?_ ?_ ?_,
      multInvRec_4_eq _ _ _ rfl ?_ ?_ ?_⟩,
    ⟨multInvRec_4_eq _ _ _ rfl ?_ ?_ ?_, multInvRec_4_eq _ _ _ rfl ?_ ?_ ?_,
      multInvRec_4_eq _ _ _ rfl ?_ ?_ ?_⟩⟩ <;>
  · simp only [ex2SeriesCoeffU, ex2SeriesCoeffV, ex2SeriesCoeffW,
      ex2InvCoeffU, ex2InvCoeffV, ex2InvCoeffW, pow_zero, pow_one, mul_one]
    field_simp [hk, hlam, hc₁, hc₂, hc₃]; first | done | ring

/-- Verification of the multiplicative inverse coefficients `\eqref{mip0}` (`mvp.tex:680-683`)
for all three components $U, V, W$ up to order $\zeta^6$ (index $3$ in $\zeta^2$). -/
theorem ex2_multInv_coeffs {k lam c₁ c₂ c₃ : ℝ} (hk : k ≠ 0) (hlam : lam ≠ 0)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    (∀ n < 4, multInvRec (ex2SeriesCoeffU k lam c₁ c₂ c₃) c₁⁻¹ n =
      ex2InvCoeffU k lam c₁ c₂ c₃ n) ∧
    (∀ n < 4, multInvRec (ex2SeriesCoeffV k lam c₁ c₂ c₃) c₂⁻¹ n =
      ex2InvCoeffV k lam c₁ c₂ c₃ n) ∧
    (∀ n < 4, multInvRec (ex2SeriesCoeffW k lam c₁ c₂ c₃) c₃⁻¹ n =
      ex2InvCoeffW k lam c₁ c₂ c₃ n) :=
  (ex2_multInv_rec_UVW hk hlam hc₁ hc₂ hc₃).1

/-- Geometric tail ratio (`mvp.tex:685-686`) for `ex2InvCoeffU`, `ex2InvCoeffV`, and
`ex2InvCoeffW` from index $2$ in $\zeta^2$ (order $\zeta^4$) onward. -/
theorem ex2InvCoeff_geomTail (k lam c₁ c₂ c₃ : ℝ) :
    let rU := (c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
    let rV := -(c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
    (∀ n ≥ 2, ex2InvCoeffU k lam c₁ c₂ c₃ (n + 1) = rU * ex2InvCoeffU k lam c₁ c₂ c₃ n) ∧
    (∀ n ≥ 2, ex2InvCoeffV k lam c₁ c₂ c₃ (n + 1) = rV * ex2InvCoeffV k lam c₁ c₂ c₃ n) ∧
    (∀ n ≥ 2, ex2InvCoeffW k lam c₁ c₂ c₃ (n + 1) = rV * ex2InvCoeffW k lam c₁ c₂ c₃ n) := by
  intro rU rV; refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩ <;>
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp [ex2InvCoeffU, ex2InvCoeffV, ex2InvCoeffW, rU, rV, pow_succ']; ring

/-- Connection between `PowerSeries.invOfUnit`, `one_sub_C_mul_X_mul_mk_eq_of_geomTail`, and
`hasSum_geomTail_real` for the multiplicative inverse series of $U, V, W$. -/
theorem ex2_invOfUnit_and_geomTail {k lam c₁ c₂ c₃ : ℝ} (hk : k ≠ 0) (hlam : lam ≠ 0)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    let rU := (c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
    let rV := -(c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
    let BU := PowerSeries.mk (ex2InvCoeffU k lam c₁ c₂ c₃)
    let BV := PowerSeries.mk (ex2InvCoeffV k lam c₁ c₂ c₃)
    let BW := PowerSeries.mk (ex2InvCoeffW k lam c₁ c₂ c₃)
    let uU := Units.mk0 c₁⁻¹ (inv_ne_zero hc₁); let uV := Units.mk0 c₂⁻¹ (inv_ne_zero hc₂)
    let uW := Units.mk0 c₃⁻¹ (inv_ne_zero hc₃)
    PowerSeries.IsMultInverse BU (PowerSeries.invOfUnit BU uU) ∧
    PowerSeries.IsMultInverse BV (PowerSeries.invOfUnit BV uV) ∧
    PowerSeries.IsMultInverse BW (PowerSeries.invOfUnit BW uW) ∧
    (∀ n < 4, PowerSeries.coeff n (PowerSeries.invOfUnit BU uU) =
      ex2SeriesCoeffU k lam c₁ c₂ c₃ n) ∧
    (∀ n < 4, PowerSeries.coeff n (PowerSeries.invOfUnit BV uV) =
      ex2SeriesCoeffV k lam c₁ c₂ c₃ n) ∧
    (∀ n < 4, PowerSeries.coeff n (PowerSeries.invOfUnit BW uW) =
      ex2SeriesCoeffW k lam c₁ c₂ c₃ n) ∧
    (1 - PowerSeries.C rU * PowerSeries.X) * BU =
      (1 - PowerSeries.C rU * PowerSeries.X) *
        (∑ n ∈ Finset.range 2, PowerSeries.C (ex2InvCoeffU k lam c₁ c₂ c₃ n) *
          PowerSeries.X ^ n) + PowerSeries.C (ex2InvCoeffU k lam c₁ c₂ c₃ 2) * PowerSeries.X ^ 2 ∧
    (1 - PowerSeries.C rV * PowerSeries.X) * BV =
      (1 - PowerSeries.C rV * PowerSeries.X) *
        (∑ n ∈ Finset.range 2, PowerSeries.C (ex2InvCoeffV k lam c₁ c₂ c₃ n) *
          PowerSeries.X ^ n) + PowerSeries.C (ex2InvCoeffV k lam c₁ c₂ c₃ 2) * PowerSeries.X ^ 2 ∧
    (1 - PowerSeries.C rV * PowerSeries.X) * BW =
      (1 - PowerSeries.C rV * PowerSeries.X) *
        (∑ n ∈ Finset.range 2, PowerSeries.C (ex2InvCoeffW k lam c₁ c₂ c₃ n) *
          PowerSeries.X ^ n) + PowerSeries.C (ex2InvCoeffW k lam c₁ c₂ c₃ 2) * PowerSeries.X ^ 2 ∧
    (∀ ζ : ℝ, |rU * ζ| < 1 → HasSum (fun n ↦ ex2InvCoeffU k lam c₁ c₂ c₃ n * ζ ^ n)
      (geomTailSum (ex2InvCoeffU k lam c₁ c₂ c₃) 2 rU ζ)) ∧
    (∀ ζ : ℝ, |rV * ζ| < 1 → HasSum (fun n ↦ ex2InvCoeffV k lam c₁ c₂ c₃ n * ζ ^ n)
      (geomTailSum (ex2InvCoeffV k lam c₁ c₂ c₃) 2 rV ζ)) ∧
    (∀ ζ : ℝ, |rV * ζ| < 1 → HasSum (fun n ↦ ex2InvCoeffW k lam c₁ c₂ c₃ n * ζ ^ n)
      (geomTailSum (ex2InvCoeffW k lam c₁ c₂ c₃) 2 rV ζ)) := by
  intro rU rV BU BV BW uU uV uW
  obtain ⟨htU, htV, htW⟩ := ex2InvCoeff_geomTail k lam c₁ c₂ c₃
  obtain ⟨hrU, hrV, hrW⟩ := (ex2_multInv_rec_UVW hk hlam hc₁ hc₂ hc₃).2
  have hU0 : (uU : ℝ) = PowerSeries.constantCoeff BU := by simp [uU, BU, ex2InvCoeffU]
  have hV0 : (uV : ℝ) = PowerSeries.constantCoeff BV := by simp [uV, BV, ex2InvCoeffV]
  have hW0 : (uW : ℝ) = PowerSeries.constantCoeff BW := by simp [uW, BW, ex2InvCoeffW]
  have hcof (b s : ℕ → ℝ) (c : ℝ) (u : ℝˣ) (hu0 : (u : ℝ) = PowerSeries.constantCoeff
      (PowerSeries.mk b)) (hu : (u⁻¹ : ℝ) = c) (hr : ∀ n < 4, multInvRec b c n = s n) :
      ∀ n < 4, PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.mk b) u) = s n := by
    intro n hn; rw [coeff_invOfUnit_eq_multInvRec _ u hu0 n]
    simpa [PowerSeries.coeff_mk, hu] using hr n hn
  refine ⟨isMultInverse_invOfUnit BU uU hU0, isMultInverse_invOfUnit BV uV hV0,
    isMultInverse_invOfUnit BW uW hW0,
    hcof _ _ c₁ uU hU0 (by simp [uU]) hrU, hcof _ _ c₂ uV hV0 (by simp [uV]) hrV,
    hcof _ _ c₃ uW hW0 (by simp [uW]) hrW,
    one_sub_C_mul_X_mul_mk_eq_of_geomTail _ 2 rU htU,
    one_sub_C_mul_X_mul_mk_eq_of_geomTail _ 2 rV htV,
    one_sub_C_mul_X_mul_mk_eq_of_geomTail _ 2 rV htW,
    fun ζ hζ ↦ hasSum_geomTail_real _ 2 rU ζ htU hζ,
    fun ζ hζ ↦ hasSum_geomTail_real _ 2 rV ζ htV hζ,
    fun ζ hζ ↦ hasSum_geomTail_real _ 2 rV ζ htW hζ⟩

/-- Closed-form geometric-tail summation identity `\eqref{mip6a}` (`mvp.tex:688-699`) for all
three multiplicative inverse series via `geomTailSum`. -/
theorem ex2_multInv_closedForm {k lam c₁ c₂ c₃ ξ : ℝ} (hk : k ≠ 0) (hlam : lam ≠ 0)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hden1 : -c₁ ^ 2 * Real.exp (2 * lam * ξ) + c₂ * c₃ * Real.exp (2 * lam * ξ) +
      4 * k ^ 2 * lam ^ 2 ≠ 0)
    (hden2 : c₁ ^ 2 * Real.exp (2 * lam * ξ) - c₂ * c₃ * Real.exp (2 * lam * ξ) +
      4 * k ^ 2 * lam ^ 2 ≠ 0) :
    let w := Real.exp (2 * lam * ξ)
    let rU := (c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
    let rV := -(c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
    let num := -2 * c₁ ^ 2 * w * (c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2) +
      (c₂ * c₃ * w - 4 * k ^ 2 * lam ^ 2) ^ 2 + c₁ ^ 4 * Real.exp (4 * lam * ξ)
    geomTailSum (ex2InvCoeffU k lam c₁ c₂ c₃) 2 rU w =
      num / (4 * k ^ 2 * lam ^ 2 * c₁ * (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) ∧
    geomTailSum (ex2InvCoeffV k lam c₁ c₂ c₃) 2 rV w =
      num / (4 * k ^ 2 * lam ^ 2 * c₂ * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) ∧
    geomTailSum (ex2InvCoeffW k lam c₁ c₂ c₃) 2 rV w =
      num / (4 * k ^ 2 * lam ^ 2 * c₃ * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
  intro w rU rV num
  have hd1 : -c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2 ≠ 0 := hden1
  have hd2 : c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2 ≠ 0 := hden2
  have hd1' : w * (-c₁ ^ 2 + c₂ * c₃) + 4 * k ^ 2 * lam ^ 2 ≠ 0 :=
    fun h ↦ hd1 (by linear_combination h)
  have hd2' : w * (c₁ ^ 2 - c₂ * c₃) + 4 * k ^ 2 * lam ^ 2 ≠ 0 :=
    fun h ↦ hd2 (by linear_combination h)
  have hru_eq : 1 - rU * w = (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2) /
      (4 * k ^ 2 * lam ^ 2) := by dsimp [rU]; field_simp [hk, hlam]; ring
  have hrv_eq : 1 - rV * w = (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2) /
      (4 * k ^ 2 * lam ^ 2) := by dsimp [rV]; field_simp [hk, hlam]; ring
  have hw2 : Real.exp (4 * lam * ξ) = w ^ 2 := by
    dsimp [w]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hU3 : -(c₂ * c₃ * (c₁ ^ 2 - c₂ * c₃)) / (4 * k ^ 4 * lam ^ 4 * c₁) * w ^ 2 /
      ((-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2) / (4 * k ^ 2 * lam ^ 2)) =
      -(c₂ * c₃ * (c₁ ^ 2 - c₂ * c₃) * w ^ 2) /
        (k ^ 2 * lam ^ 2 * c₁ * (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
    field_simp [hk, hlam, hc₁, hd1, hd1']
  have hV3 (c : ℝ) (hc : c ≠ 0) : -(c₁ ^ 2 * (c₂ * c₃ - c₁ ^ 2)) / (4 * k ^ 4 * lam ^ 4 * c) *
      w ^ 2 / ((c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2) / (4 * k ^ 2 * lam ^ 2)) =
      -(c₁ ^ 2 * (c₂ * c₃ - c₁ ^ 2) * w ^ 2) /
        (k ^ 2 * lam ^ 2 * c * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
    field_simp [hk, hlam, hc, hd2, hd2']
  have hU_sum : c₁⁻¹ + -(c₁ ^ 2 + 3 * c₂ * c₃) / (4 * k ^ 2 * lam ^ 2 * c₁) * w +
      -(c₂ * c₃ * (c₁ ^ 2 - c₂ * c₃) * w ^ 2) /
        (k ^ 2 * lam ^ 2 * c₁ * (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) =
      num / (4 * k ^ 2 * lam ^ 2 * c₁ * (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
    have a1 : c₁⁻¹ = (4 * k ^ 2 * lam ^ 2 * (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) /
        (4 * k ^ 2 * lam ^ 2 * c₁ * (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
      field_simp [hk, hlam, hc₁, hd1, hd1']
    have a2 : -(c₁ ^ 2 + 3 * c₂ * c₃) / (4 * k ^ 2 * lam ^ 2 * c₁) * w =
        (-(c₁ ^ 2 + 3 * c₂ * c₃) * w * (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) /
        (4 * k ^ 2 * lam ^ 2 * c₁ * (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
      field_simp [hk, hlam, hc₁, hd1, hd1']
    have a3 : -(c₂ * c₃ * (c₁ ^ 2 - c₂ * c₃) * w ^ 2) /
        (k ^ 2 * lam ^ 2 * c₁ * (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) =
        (-4 * c₂ * c₃ * (c₁ ^ 2 - c₂ * c₃) * w ^ 2) /
        (4 * k ^ 2 * lam ^ 2 * c₁ * (-c₁ ^ 2 * w + c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
      field_simp [hk, hlam, hc₁, hd1, hd1']
    rw [a1, a2, a3, ← add_div, ← add_div]; congr 1; dsimp only [num]; rw [hw2]; ring
  have hV_sum (c : ℝ) (hc : c ≠ 0) :
      c⁻¹ + -(3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2 * c) * w +
      -(c₁ ^ 2 * (c₂ * c₃ - c₁ ^ 2) * w ^ 2) /
        (k ^ 2 * lam ^ 2 * c * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) =
      num / (4 * k ^ 2 * lam ^ 2 * c * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
    have a1 : c⁻¹ = (4 * k ^ 2 * lam ^ 2 * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) /
        (4 * k ^ 2 * lam ^ 2 * c * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
      field_simp [hk, hlam, hc, hd2, hd2']
    have a2 : -(3 * c₁ ^ 2 + c₂ * c₃) / (4 * k ^ 2 * lam ^ 2 * c) * w =
        (-(3 * c₁ ^ 2 + c₂ * c₃) * w * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) /
        (4 * k ^ 2 * lam ^ 2 * c * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
      field_simp [hk, hlam, hc, hd2, hd2']
    have a3 : -(c₁ ^ 2 * (c₂ * c₃ - c₁ ^ 2) * w ^ 2) /
        (k ^ 2 * lam ^ 2 * c * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) =
        (-4 * c₁ ^ 2 * (c₂ * c₃ - c₁ ^ 2) * w ^ 2) /
        (4 * k ^ 2 * lam ^ 2 * c * (c₁ ^ 2 * w - c₂ * c₃ * w + 4 * k ^ 2 * lam ^ 2)) := by
      field_simp [hk, hlam, hc, hd2, hd2']
    rw [a1, a2, a3, ← add_div, ← add_div]; congr 1; dsimp only [num]; rw [hw2]; ring
  simp only [geomTailSum_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, mul_one, pow_one, ex2InvCoeffU, ex2InvCoeffV, ex2InvCoeffW]
  rw [hru_eq, hrv_eq, hU3, hV3 c₂ hc₂, hV3 c₃ hc₃]
  exact ⟨hU_sum, hV_sum c₂ hc₂, hV_sum c₃ hc₃⟩

/-! ### Closed-form exact solutions (`\eqref{mip7}`–`\eqref{mip9}`) and localization -/

/-- Common denominator $D(\xi)$ of the closed-form traveling-wave solution `\eqref{mip7}`. -/
@[expose] noncomputable def ex2Denom (k lam c₁ c₂ c₃ ξ : ℝ) : ℝ :=
  -2 * c₁ ^ 2 * Real.exp (2 * lam * ξ) *
      (c₂ * c₃ * Real.exp (2 * lam * ξ) + 4 * k ^ 2 * lam ^ 2) +
    (c₂ * c₃ * Real.exp (2 * lam * ξ) - 4 * k ^ 2 * lam ^ 2) ^ 2 + c₁ ^ 4 * Real.exp (4 * lam * ξ)

/-- Closed-form $U(\xi)$ component (`\eqref{mip7}`, `mvp.tex:708-710`). -/
@[expose] noncomputable def ex2SolU (k lam c₁ c₂ c₃ ξ : ℝ) : ℝ :=
  4 * k ^ 2 * lam ^ 2 * c₁ * Real.exp (lam * ξ) *
    (-c₁ ^ 2 * Real.exp (2 * lam * ξ) + c₂ * c₃ * Real.exp (2 * lam * ξ) + 4 * k ^ 2 * lam ^ 2) /
    ex2Denom k lam c₁ c₂ c₃ ξ

/-- Closed-form $V(\xi)$ component (`\eqref{mip7}`, `mvp.tex:713-715`). -/
@[expose] noncomputable def ex2SolV (k lam c₁ c₂ c₃ ξ : ℝ) : ℝ :=
  4 * k ^ 2 * lam ^ 2 * c₂ * Real.exp (lam * ξ) *
    (c₁ ^ 2 * Real.exp (2 * lam * ξ) - c₂ * c₃ * Real.exp (2 * lam * ξ) + 4 * k ^ 2 * lam ^ 2) /
    ex2Denom k lam c₁ c₂ c₃ ξ

/-- Closed-form $W(\xi)$ component (`\eqref{mip7}`, `mvp.tex:717-719`). -/
@[expose] noncomputable def ex2SolW (k lam c₁ c₂ c₃ ξ : ℝ) : ℝ :=
  4 * k ^ 2 * lam ^ 2 * c₃ * Real.exp (lam * ξ) *
    (c₁ ^ 2 * Real.exp (2 * lam * ξ) - c₂ * c₃ * Real.exp (2 * lam * ξ) + 4 * k ^ 2 * lam ^ 2) /
    ex2Denom k lam c₁ c₂ c₃ ξ

/-- Closed-form $p(x, t)$ component (`\eqref{mip8}`) of the integrable coupled mKdV PDE. -/
@[expose] noncomputable def ex2SolP (k c lam c₁ c₂ c₃ x t : ℝ) : ℝ :=
  ex2SolU k lam c₁ c₂ c₃ (k * (x - c * t))

/-- Second component $q(x, t)$ of `\eqref{mip8}`. -/
@[expose] noncomputable def ex2SolQ (k c lam c₁ c₂ c₃ x t : ℝ) : ℝ :=
  ex2SolV k lam c₁ c₂ c₃ (k * (x - c * t))

/-- Third component $r(x, t)$ of `\eqref{mip8}`. -/
@[expose] noncomputable def ex2SolR (k c lam c₁ c₂ c₃ x t : ℝ) : ℝ :=
  ex2SolW k lam c₁ c₂ c₃ (k * (x - c * t))

/-- Exact closed-form $u(x, t)$ (`\eqref{mip9}`, `mvp.tex:743-757`) of `\eqref{ex2ex1}`. -/
@[expose] noncomputable def ex2KdVSolU (k c lam c₁ c₂ c₃ x t : ℝ) : ℝ :=
  4 * k ^ 3 * lam ^ 3 * Real.exp (k * lam * (c * t + x)) *
    (c₁ * (4 * k ^ 2 * lam ^ 2 * Real.exp (2 * c * k * lam * t) -
        c₂ * c₃ * Real.exp (2 * k * lam * x)) -
      4 * k * lam * c₁ ^ 2 * Real.exp (k * lam * (c * t + x)) +
      4 * k * lam * c₂ * c₃ * Real.exp (k * lam * (c * t + x)) +
      c₁ ^ 3 * Real.exp (2 * k * lam * x)) /
    (-4 * k * lam * c₁ * Real.exp (k * lam * (c * t + x)) +
      c₁ ^ 2 * Real.exp (2 * k * lam * x) - c₂ * c₃ * Real.exp (2 * k * lam * x) +
      4 * k ^ 2 * lam ^ 2 * Real.exp (2 * c * k * lam * t)) ^ 2

/-- Second component $v(x, t)$ of `\eqref{mip9}`. -/
@[expose] noncomputable def ex2KdVSolV (k c lam c₁ c₂ c₃ x t : ℝ) : ℝ :=
  4 * k ^ 3 * lam ^ 3 * c₂ * Real.exp (k * lam * (c * t + x)) *
    (-c₁ ^ 2 * Real.exp (2 * k * lam * x) + c₂ * c₃ * Real.exp (2 * k * lam * x) +
      4 * k ^ 2 * lam ^ 2 * Real.exp (2 * c * k * lam * t)) /
    (-4 * k * lam * c₁ * Real.exp (k * lam * (c * t + x)) +
      c₁ ^ 2 * Real.exp (2 * k * lam * x) - c₂ * c₃ * Real.exp (2 * k * lam * x) +
      4 * k ^ 2 * lam ^ 2 * Real.exp (2 * c * k * lam * t)) ^ 2

/-- Third component $w(x, t)$ of `\eqref{mip9}`. -/
@[expose] noncomputable def ex2KdVSolW (k c lam c₁ c₂ c₃ x t : ℝ) : ℝ :=
  4 * k ^ 3 * lam ^ 3 * c₃ * Real.exp (k * lam * (c * t + x)) *
    (-c₁ ^ 2 * Real.exp (2 * k * lam * x) + c₂ * c₃ * Real.exp (2 * k * lam * x) +
      4 * k ^ 2 * lam ^ 2 * Real.exp (2 * c * k * lam * t)) /
    (-4 * k * lam * c₁ * Real.exp (k * lam * (c * t + x)) +
      c₁ ^ 2 * Real.exp (2 * k * lam * x) - c₂ * c₃ * Real.exp (2 * k * lam * x) +
      4 * k ^ 2 * lam ^ 2 * Real.exp (2 * c * k * lam * t)) ^ 2

/-- Exact relation between `(ex2SolU, ex2SolV, ex2SolW)` (`\eqref{mip7}`) and `geomTailSum`
(`\eqref{mip6a}`). -/
theorem ex2Sol_eq_div_geomTailSum {k lam c₁ c₂ c₃ ξ : ℝ} (hk : k ≠ 0) (hlam : lam ≠ 0)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hden : ex2Denom k lam c₁ c₂ c₃ ξ ≠ 0)
    (hden1 : -c₁ ^ 2 * Real.exp (2 * lam * ξ) + c₂ * c₃ * Real.exp (2 * lam * ξ) +
      4 * k ^ 2 * lam ^ 2 ≠ 0)
    (hden2 : c₁ ^ 2 * Real.exp (2 * lam * ξ) - c₂ * c₃ * Real.exp (2 * lam * ξ) +
      4 * k ^ 2 * lam ^ 2 ≠ 0) :
    let w := Real.exp (2 * lam * ξ)
    let rU := (c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
    let rV := -(c₁ ^ 2 - c₂ * c₃) / (4 * k ^ 2 * lam ^ 2)
    ex2SolU k lam c₁ c₂ c₃ ξ =
      Real.exp (lam * ξ) / geomTailSum (ex2InvCoeffU k lam c₁ c₂ c₃) 2 rU w ∧
    ex2SolV k lam c₁ c₂ c₃ ξ =
      Real.exp (lam * ξ) / geomTailSum (ex2InvCoeffV k lam c₁ c₂ c₃) 2 rV w ∧
    ex2SolW k lam c₁ c₂ c₃ ξ =
      Real.exp (lam * ξ) / geomTailSum (ex2InvCoeffW k lam c₁ c₂ c₃) 2 rV w := by
  intro w rU rV
  obtain ⟨hGU, hGV, hGW⟩ := ex2_multInv_closedForm hk hlam hc₁ hc₂ hc₃ hden1 hden2
  rw [hGU, hGV, hGW]; have hd := hden
  dsimp only [ex2SolU, ex2SolV, ex2SolW, ex2Denom] at hd ⊢
  exact ⟨by field_simp [hk, hlam, hc₁, hd, hden1], by field_simp [hk, hlam, hc₂, hd, hden2],
    by field_simp [hk, hlam, hc₃, hd, hden2]⟩

/-- Non-vanishing of `ex2Denom` on all of $\mathbb{R}$ when $k \ne 0$, $\lambda \ne 0$, and
$c_{2,2} c_{2,3} < 0$. -/
theorem ex2Denom_pos_of_neg_prod {k lam c₁ c₂ c₃ : ℝ} (hk : k ≠ 0) (hlam : lam ≠ 0)
    (hprod : c₂ * c₃ < 0) (ξ : ℝ) : 0 < ex2Denom k lam c₁ c₂ c₃ ξ := by
  dsimp [ex2Denom]; rw [show Real.exp (4 * lam * ξ) = Real.exp (2 * lam * ξ) ^ 2 by
    rw [← Real.exp_nat_mul]; congr 1; ring]
  set E := Real.exp (2 * lam * ξ); set A := 4 * k ^ 2 * lam ^ 2
  have hpos : 0 < (-4 * (c₂ * c₃)) * A * E :=
    mul_pos (mul_pos (by linarith) (by dsimp [A]; positivity)) (Real.exp_pos _)
  have hrew : -2 * c₁ ^ 2 * E * (c₂ * c₃ * E + A) + (c₂ * c₃ * E - A) ^ 2 + c₁ ^ 4 * E ^ 2 =
      (A - (c₁ ^ 2 - c₂ * c₃) * E) ^ 2 + (-4 * (c₂ * c₃)) * A * E := by ring
  rw [hrew]; linarith [sq_nonneg (A - (c₁ ^ 2 - c₂ * c₃) * E)]

private lemma ex2Denom_contDiff (k lam c₁ c₂ c₃ : ℝ) :
    ContDiff ℝ ⊤ (ex2Denom k lam c₁ c₂ c₃) := by
  have e2 : ContDiff ℝ ⊤ (fun ξ ↦ Real.exp (2 * lam * ξ)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have e4 : ContDiff ℝ ⊤ (fun ξ ↦ Real.exp (4 * lam * ξ)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  exact (((contDiff_const.mul e2).mul ((contDiff_const.mul e2).add contDiff_const)).add
    (((contDiff_const.mul e2).sub contDiff_const).pow 2)).add (contDiff_const.mul e4)
private lemma ex2Denom_deriv (k lam c₁ c₂ c₃ ξ : ℝ) :
    HasDerivAt (ex2Denom k lam c₁ c₂ c₃)
      (4 * lam * Real.exp (2 * lam * ξ) *
        (c₁ ^ 4 * Real.exp (2 * lam * ξ) - 2 * c₁ ^ 2 * c₂ * c₃ * Real.exp (2 * lam * ξ) -
          4 * c₁ ^ 2 * k ^ 2 * lam ^ 2 + c₂ ^ 2 * c₃ ^ 2 * Real.exp (2 * lam * ξ) -
          4 * c₂ * c₃ * k ^ 2 * lam ^ 2)) ξ := by
  have he2 := hasDerivAt_exp_mul (2 * lam) ξ; have he4 := hasDerivAt_exp_mul (4 * lam) ξ
  have t1 := (he2.const_mul (-2 * c₁ ^ 2)).fun_mul
    ((he2.const_mul (c₂ * c₃)).add_const (4 * k ^ 2 * lam ^ 2))
  have t2 := ((he2.const_mul (c₂ * c₃)).sub_const (4 * k ^ 2 * lam ^ 2)).pow 2
  refine ((t1.fun_add t2).fun_add (he4.const_mul (c₁ ^ 4))).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [show Real.exp (4 * lam * ξ) = Real.exp (2 * lam * ξ) ^ 2 by
    rw [← Real.exp_nat_mul]; congr 1; ring]; ring

/-- Smoothness of `(ex2SolU, ex2SolV, ex2SolW)` on $\mathbb{R}$ when `ex2Denom` is nonzero. -/
theorem ex2Sol_contDiff {k lam c₁ c₂ c₃ : ℝ}
    (hden : ∀ ξ, ex2Denom k lam c₁ c₂ c₃ ξ ≠ 0) :
    ContDiff ℝ ⊤ (ex2SolU k lam c₁ c₂ c₃) ∧
    ContDiff ℝ ⊤ (ex2SolV k lam c₁ c₂ c₃) ∧
    ContDiff ℝ ⊤ (ex2SolW k lam c₁ c₂ c₃) := by
  have he1 : ContDiff ℝ ⊤ (fun ξ ↦ Real.exp (lam * ξ)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have he2 : ContDiff ℝ ⊤ (fun ξ ↦ Real.exp (2 * lam * ξ)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hd := ex2Denom_contDiff k lam c₁ c₂ c₃
  have mk (a b c : ℝ) : ContDiff ℝ ⊤ (fun ξ ↦ a * Real.exp (lam * ξ) *
      (b * Real.exp (2 * lam * ξ) + c * Real.exp (2 * lam * ξ) + 4 * k ^ 2 * lam ^ 2)) :=
    ((contDiff_const (c := a)).mul he1).mul
      ((((contDiff_const (c := b)).mul he2).add ((contDiff_const (c := c)).mul he2)).add
        contDiff_const)
  refine ⟨(mk (4 * k ^ 2 * lam ^ 2 * c₁) (-c₁ ^ 2) (c₂ * c₃)).div hd hden, ?_, ?_⟩
  · convert (mk (4 * k ^ 2 * lam ^ 2 * c₂) (c₁ ^ 2) (-c₂ * c₃)).div hd hden using 1
    funext ξ; dsimp [ex2SolV]; ring
  · convert (mk (4 * k ^ 2 * lam ^ 2 * c₃) (c₁ ^ 2) (-c₂ * c₃)).div hd hden using 1
    funext ξ; dsimp [ex2SolW]; ring

/-! ### Fast rational-exponential derivative chain (`D^2`, `D^3`, `D^4`) and ODE/PDE proofs -/

private noncomputable def ex2Rat8 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ d₀ d₁ d₂ lam : ℝ) (m : ℕ) (ξ : ℝ) :
    ℝ :=
  let w := Real.exp (lam * ξ) ^ 2
  Real.exp (lam * ξ) * (c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3 +
      c₄ * w ^ 4 + c₅ * w ^ 5 + c₆ * w ^ 6 + c₇ * w ^ 7) /
    (d₀ + d₁ * w + d₂ * w ^ 2) ^ m
private lemma hasDerivAt_div_pow_sol {N D : ℝ → ℝ} {N' D' s : ℝ} {m : ℕ}
    (hN : HasDerivAt N N' s) (hD : HasDerivAt D D' s) (hm : 1 ≤ m) (hDs : D s ≠ 0) :
    HasDerivAt (fun x ↦ N x / D x ^ m) ((N' * D s - m * N s * D') / D s ^ (m + 1)) s := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  refine (hN.fun_div (hD.pow (k + 1)) (pow_ne_zero (k + 1) hDs)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_succ]; field_simp [hDs]
private lemma ex2Rat8_deriv (c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ lam : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hD : ∀ s, d₀ + d₁ * Real.exp (lam * s) ^ 2 + d₂ * (Real.exp (lam * s) ^ 2) ^ 2 ≠ 0) :
    deriv (ex2Rat8 c₀ c₁ c₂ c₃ c₄ c₅ 0 0 d₀ d₁ d₂ lam m) = fun s ↦ lam * ex2Rat8
      (c₀ * d₀)
      (3 * c₁ * d₀ + (1 - 2 * (m : ℝ)) * c₀ * d₁)
      (5 * c₂ * d₀ + (3 - 2 * (m : ℝ)) * c₁ * d₁ + (1 - 4 * (m : ℝ)) * c₀ * d₂)
      (7 * c₃ * d₀ + (5 - 2 * (m : ℝ)) * c₂ * d₁ + (3 - 4 * (m : ℝ)) * c₁ * d₂)
      (9 * c₄ * d₀ + (7 - 2 * (m : ℝ)) * c₃ * d₁ + (5 - 4 * (m : ℝ)) * c₂ * d₂)
      (11 * c₅ * d₀ + (9 - 2 * (m : ℝ)) * c₄ * d₁ + (7 - 4 * (m : ℝ)) * c₃ * d₂)
      ((11 - 2 * (m : ℝ)) * c₅ * d₁ + (9 - 4 * (m : ℝ)) * c₄ * d₂)
      ((11 - 4 * (m : ℝ)) * c₅ * d₂)
      d₀ d₁ d₂ lam (m + 1) s := by
  ext ξ
  have hz := hasDerivAt_exp_mul lam ξ
  have hw : HasDerivAt (fun s ↦ Real.exp (lam * s) ^ 2)
      (2 * Real.exp (lam * ξ) ^ 1 * (lam * Real.exp (lam * ξ))) ξ := hz.pow 2
  have hN := hz.fun_mul ((((((((hw.const_mul c₁).const_add c₀).fun_add
    ((hw.pow 2).const_mul c₂)).fun_add ((hw.pow 3).const_mul c₃)).fun_add
    ((hw.pow 4).const_mul c₄)).fun_add ((hw.pow 5).const_mul c₅)).fun_add
    ((hw.pow 6).const_mul (0 : ℝ))).fun_add ((hw.pow 7).const_mul (0 : ℝ)))
  have hDen := ((hw.const_mul d₁).const_add d₀).fun_add ((hw.pow 2).const_mul d₂)
  dsimp only [ex2Rat8]
  refine ((hasDerivAt_div_pow_sol hN hDen hm (hD ξ)).deriv).trans ?_
  have hDs := hD ξ; simp only [Pi.pow_apply]; field_simp [hDs]; ring
private lemma ex2_ode_alg_id (A B C w : ℝ) :
    let d₀ := A ^ 2; let d₁ := -2 * A * (C + B); let d₂ := (C - B) ^ 2
    let p₀ := A * d₀; let p₁ := 3 * (B - C) * d₀ - A * d₁
    let p₂ := (B - C) * d₁ - 3 * A * d₂; let p₃ := -(B - C) * d₂
    let q₀ := A * d₀; let q₁ := 3 * (C - B) * d₀ - A * d₁
    let q₂ := (C - B) * d₁ - 3 * A * d₂; let q₃ := -(C - B) * d₂
    let s₀ := p₀ * d₀; let s₁ := 3 * p₁ * d₀ - 3 * p₀ * d₁
    let s₂ := 5 * p₂ * d₀ - p₁ * d₁ - 7 * p₀ * d₂
    let s₃ := 7 * p₃ * d₀ + p₂ * d₁ - 5 * p₁ * d₂
    let s₄ := 3 * p₃ * d₁ - 3 * p₂ * d₂; let s₅ := -p₃ * d₂
    let r₀ := s₀ * d₀; let r₁ := 3 * s₁ * d₀ - 5 * s₀ * d₁
    let r₂ := 5 * s₂ * d₀ - 3 * s₁ * d₁ - 11 * s₀ * d₂
    let r₃ := 7 * s₃ * d₀ - s₂ * d₁ - 9 * s₁ * d₂
    let r₄ := 9 * s₄ * d₀ + s₃ * d₁ - 7 * s₂ * d₂
    let r₅ := 11 * s₅ * d₀ + 3 * s₄ * d₁ - 5 * s₃ * d₂
    let r₆ := 5 * s₅ * d₁ - 3 * s₄ * d₂; let r₇ := -s₅ * d₂
    let D := d₀ + d₁ * w + d₂ * w ^ 2
    let P := A + (B - C) * w; let Q := A + (C - B) * w
    let P₁ := p₀ + p₁ * w + p₂ * w ^ 2 + p₃ * w ^ 3
    let Q₁ := q₀ + q₁ * w + q₂ * w ^ 2 + q₃ * w ^ 3
    let P₃ := r₀ + r₁ * w + r₂ * w ^ 2 + r₃ * w ^ 3 + r₄ * w ^ 4 + r₅ * w ^ 5 + r₆ * w ^ 6 +
      r₇ * w ^ 7
    P₃ - P₁ * D ^ 2 - 24 * A * w *
      (C * P ^ 2 * P₁ + B * (P₁ * Q ^ 2 + 2 * P * Q * Q₁)) = 0 := by
  intro d₀ d₁ d₂ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ s₀ s₁ s₂ s₃ s₄ s₅
    r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ D P Q P₁ Q₁ P₃
  dsimp only [P₃, P₁, Q₁, P, Q, D, r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇,
    s₀, s₁, s₂, s₃, s₄, s₅, p₀, p₁, p₂, p₃, q₀, q₁, q₂, q₃, d₀, d₁, d₂]; ring

/-- The closed-form traveling-wave profile `\eqref{mip7}` solves the integrable coupled mKdV
ODE system `\eqref{ex2ex3}` on $\mathbb{R}$ when `ex2Denom` is nonvanishing and $k \ne 0$. -/
theorem ex2Sol_solves_ode {k lam c₁ c₂ c₃ : ℝ} (hk : k ≠ 0)
    (hden : ∀ ξ, ex2Denom k lam c₁ c₂ c₃ ξ ≠ 0) (ξ : ℝ) :
    IsIntegrableMKdVODE k lam
      (ex2SolU k lam c₁ c₂ c₃) (ex2SolV k lam c₁ c₂ c₃) (ex2SolW k lam c₁ c₂ c₃) ξ := by
  obtain ⟨hU_cd, hV_cd, hW_cd⟩ := ex2Sol_contDiff hden
  have hu3 := diffAt_cd3 (hU_cd.of_le (by decide)) ξ
  have hv3 := diffAt_cd3 (hV_cd.of_le (by decide)) ξ
  have hw3 := diffAt_cd3 (hW_cd.of_le (by decide)) ξ
  set A := 4 * k ^ 2 * lam ^ 2; set B := c₂ * c₃; set C := c₁ ^ 2
  set d₀ := A ^ 2; set d₁ := -2 * A * (C + B); set d₂ := (C - B) ^ 2
  have hD_eq (s : ℝ) : d₀ + d₁ * Real.exp (lam * s) ^ 2 + d₂ * (Real.exp (lam * s) ^ 2) ^ 2 =
      ex2Denom k lam c₁ c₂ c₃ s := by
    have e4 : Real.exp (4 * lam * s) = (Real.exp (lam * s) ^ 2) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
    dsimp only [ex2Denom, d₀, d₁, d₂, A, B, C]; rw [exp_2lam, e4]; ring
  have hD_ne : ∀ s, d₀ + d₁ * Real.exp (lam * s) ^ 2 + d₂ * (Real.exp (lam * s) ^ 2) ^ 2 ≠ 0 :=
    fun s ↦ (hD_eq s) ▸ hden s
  let f := ex2Rat8 A (B - C) 0 0 0 0 0 0 d₀ d₁ d₂ lam 1
  let g := ex2Rat8 A (C - B) 0 0 0 0 0 0 d₀ d₁ d₂ lam 1
  have hU_eq : ex2SolU k lam c₁ c₂ c₃ = fun s ↦ (c₁ * A) * f s := by
    ext s; dsimp only [ex2SolU, f, ex2Rat8, A, B, C]; rw [← hD_eq s, exp_2lam]; ring
  have hV_eq : ex2SolV k lam c₁ c₂ c₃ = fun s ↦ (c₂ * A) * g s := by
    ext s; dsimp only [ex2SolV, g, ex2Rat8, A, B, C]; rw [← hD_eq s, exp_2lam]; ring
  have hW_eq : ex2SolW k lam c₁ c₂ c₃ = fun s ↦ (c₃ * A) * g s := by
    ext s; dsimp only [ex2SolW, g, ex2Rat8, A, B, C]; rw [← hD_eq s, exp_2lam]; ring
  have hf1 := ex2Rat8_deriv A (B - C) 0 0 0 0 d₀ d₁ d₂ lam 1 le_rfl hD_ne
  have hg1 := ex2Rat8_deriv A (C - B) 0 0 0 0 d₀ d₁ d₂ lam 1 le_rfl hD_ne
  have hf3 : iteratedDeriv 3 f ξ = deriv (deriv (deriv f)) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hg3 : iteratedDeriv 3 g ξ = deriv (deriv (deriv g)) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hstep2 (X : ℝ) := ex2Rat8_deriv (A * d₀) (3 * X * d₀ + (1 - 2 * 1) * A * d₁)
    ((3 - 2 * 1) * X * d₁ + (1 - 4 * 1) * A * d₂) ((3 - 4 * 1) * X * d₂) 0 0
    d₀ d₁ d₂ lam 2 (by omega) hD_ne
  have hdm (c : ℝ) (h : ℝ → ℝ) : deriv (fun s ↦ c * h s) = fun s ↦ c * deriv h s :=
    funext fun s ↦ deriv_const_mul_field c
  rw [isIntegrableMKdVODE_def, ex2_deriv_uvw hu3 hv3 hw3, ex2_deriv_u2v hu3 hv3,
    ex2_deriv_u2v hu3 hw3, hU_eq, hV_eq, hW_eq]
  simp only [deriv_const_mul_field, iteratedDeriv_const_mul_field]
  rw [hf3, hg3, hf1, hg1]
  simp only [zero_mul, mul_zero, add_zero, zero_add, Nat.cast_one, show (1 : ℕ) + 1 = 2 from rfl]
  rw [hdm, hdm, hdm]; dsimp only; rw [hstep2 (B - C), hstep2 (C - B)]
  simp only [zero_mul, mul_zero, add_zero, zero_add, Nat.cast_ofNat, show (2 : ℕ) + 1 = 3 from rfl]
  have hstep3 (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :=
    ex2Rat8_deriv c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ lam 3 (by omega) hD_ne
  rw [deriv_const_mul_field, deriv_const_mul_field, deriv_const_mul_field,
    congrFun (hstep3 _ _ _ _ _ _) ξ, congrFun (hstep3 _ _ _ _ _ _) ξ]
  by_cases hlam : lam = 0
  · subst hlam; simp [A]
  · have hdξ := hD_ne ξ
    have hid1 := ex2_ode_alg_id A B C (Real.exp (lam * ξ) ^ 2)
    have hid2 := ex2_ode_alg_id A C B (Real.exp (lam * ξ) ^ 2)
    rw [show (3 : ℕ) + 1 = 4 from rfl]
    dsimp only [f, g, ex2Rat8, Nat.cast_ofNat, Nat.cast_one] at hid1 hid2 ⊢
    have hdξ' : d₀ + Real.exp (lam * ξ) ^ 2 * d₁ + Real.exp (lam * ξ) ^ 4 * d₂ ≠ 0 := by
      convert hdξ using 1; ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [B, C]; field_simp [hk, hdξ]
      simp only [mul_zero, zero_mul]; rw [mul_eq_zero]; right; field_simp [hk, hdξ']
      rw [show A ^ 2 * Real.exp (lam * ξ) ^ 2 * 6 = (6 * A ^ 2) * Real.exp (lam * ξ) ^ 2 by ring,
        show (6 : ℝ) * A ^ 2 = 24 * lam ^ 2 * A * k ^ 2 by dsimp only [A]; ring]
      linear_combination (c₁ * A * lam ^ 3 * Real.exp (lam * ξ) * k ^ 2) * hid1
    · dsimp only [B, C]; field_simp [hk, hdξ]
      simp only [mul_zero, zero_mul]; rw [mul_eq_zero]; right; field_simp [hk, hdξ']
      rw [show A ^ 2 * Real.exp (lam * ξ) ^ 2 * 6 = (6 * A ^ 2) * Real.exp (lam * ξ) ^ 2 by ring,
        show (6 : ℝ) * A ^ 2 = 24 * lam ^ 2 * A * k ^ 2 by dsimp only [A]; ring]
      linear_combination (c₂ * A * lam ^ 3 * Real.exp (lam * ξ) * k ^ 2) * hid2
    · dsimp only [B, C]; field_simp [hk, hdξ]
      simp only [mul_zero, zero_mul]; rw [mul_eq_zero]; right; field_simp [hk, hdξ']
      rw [mul_comm c₃ c₂]
      rw [show A ^ 2 * Real.exp (lam * ξ) ^ 2 * 6 = (6 * A ^ 2) * Real.exp (lam * ξ) ^ 2 by ring,
        show (6 : ℝ) * A ^ 2 = 24 * lam ^ 2 * A * k ^ 2 by dsimp only [A]; ring]
      linear_combination (c₃ * A * lam ^ 3 * Real.exp (lam * ξ) * k ^ 2) * hid2

/-- The traveling-wave solution `(ex2SolP, ex2SolQ, ex2SolR)` (`\eqref{mip8}`) solves the
integrable coupled mKdV PDE system `\eqref{ex2ex1b}` on $\mathbb{R}^2$. -/
theorem ex2Sol_solves_integrableMKdVPDE {α₁ k c lam c₁ c₂ c₃ : ℝ}
    (hk : k ≠ 0) (hα : α₁ ≠ 0) (hlam : lam ^ 2 = c / (α₁ * k ^ 2))
    (hden : ∀ ξ, ex2Denom k lam c₁ c₂ c₃ ξ ≠ 0) :
    IsIntegrableMKdVPDE α₁
      (ex2SolP k c lam c₁ c₂ c₃) (ex2SolQ k c lam c₁ c₂ c₃) (ex2SolR k c lam c₁ c₂ c₃) := by
  obtain ⟨hU, hV, hW⟩ := ex2Sol_contDiff hden
  exact (integrableMKdV_travelingWave_iff hk hα hlam
    (hU.of_le (by decide)) (hV.of_le (by decide)) (hW.of_le (by decide))).2
    (ex2Sol_solves_ode hk hden)

private lemma ex2Sol_deriv_form {k lam c₁ c₂ c₃ ξ α β : ℝ}
    (hden : ex2Denom k lam c₁ c₂ c₃ ξ ≠ 0) :
    deriv (fun s ↦ 4 * k ^ 2 * lam ^ 2 * α * Real.exp (lam * s) *
        (β * Real.exp (2 * lam * s) + 4 * k ^ 2 * lam ^ 2) / ex2Denom k lam c₁ c₂ c₃ s) ξ =
      ((4 * k ^ 2 * lam ^ 3 * α * Real.exp (lam * ξ) *
        (3 * β * Real.exp (2 * lam * ξ) + 4 * k ^ 2 * lam ^ 2)) * ex2Denom k lam c₁ c₂ c₃ ξ -
       (4 * k ^ 2 * lam ^ 2 * α * Real.exp (lam * ξ) *
        (β * Real.exp (2 * lam * ξ) + 4 * k ^ 2 * lam ^ 2)) *
        (4 * lam * Real.exp (2 * lam * ξ) *
          (c₁ ^ 4 * Real.exp (2 * lam * ξ) - 2 * c₁ ^ 2 * c₂ * c₃ * Real.exp (2 * lam * ξ) -
            4 * c₁ ^ 2 * k ^ 2 * lam ^ 2 + c₂ ^ 2 * c₃ ^ 2 * Real.exp (2 * lam * ξ) -
            4 * c₂ * c₃ * k ^ 2 * lam ^ 2))) / (ex2Denom k lam c₁ c₂ c₃ ξ) ^ 2 := by
  have hnum : HasDerivAt (fun s ↦ 4 * k ^ 2 * lam ^ 2 * α * Real.exp (lam * s) *
      (β * Real.exp (2 * lam * s) + 4 * k ^ 2 * lam ^ 2))
      (4 * k ^ 2 * lam ^ 3 * α * Real.exp (lam * ξ) *
        (3 * β * Real.exp (2 * lam * ξ) + 4 * k ^ 2 * lam ^ 2)) ξ :=
    (((hasDerivAt_exp_mul lam ξ).const_mul (4 * k ^ 2 * lam ^ 2 * α)).fun_mul
      (((hasDerivAt_exp_mul (2 * lam) ξ).const_mul β).add_const
        (4 * k ^ 2 * lam ^ 2))).congr_deriv (by ring)
  exact (hnum.fun_div (ex2Denom_deriv k lam c₁ c₂ c₃ ξ) hden).deriv

/-- Applying the Miura transformation `\eqref{ex2ex1a}` to `(ex2SolP, ex2SolQ, ex2SolR)`
(`\eqref{mip8}`) yields `(ex2KdVSolU, ex2KdVSolV, ex2KdVSolW)` (`\eqref{mip9}`). -/
theorem miuraTransform_ex2Sol_eq_ex2KdVSol {k c lam c₁ c₂ c₃ : ℝ}
    (hden : ∀ ξ, ex2Denom k lam c₁ c₂ c₃ ξ ≠ 0) (x t : ℝ) :
    (miuraTransform (ex2SolP k c lam c₁ c₂ c₃) (ex2SolQ k c lam c₁ c₂ c₃)
      (ex2SolR k c lam c₁ c₂ c₃)).1 x t = ex2KdVSolU k c lam c₁ c₂ c₃ x t ∧
    (miuraTransform (ex2SolP k c lam c₁ c₂ c₃) (ex2SolQ k c lam c₁ c₂ c₃)
      (ex2SolR k c lam c₁ c₂ c₃)).2.1 x t = ex2KdVSolV k c lam c₁ c₂ c₃ x t ∧
    (miuraTransform (ex2SolP k c lam c₁ c₂ c₃) (ex2SolQ k c lam c₁ c₂ c₃)
      (ex2SolR k c lam c₁ c₂ c₃)).2.2 x t = ex2KdVSolW k c lam c₁ c₂ c₃ x t := by
  obtain ⟨hU, hV, hW⟩ := ex2Sol_contDiff hden
  set ξ := k * (x - c * t)
  have hchain (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F) :
      deriv (fun s ↦ F (k * (s - c * t))) x = k * deriv F ξ := by
    have hd2 : HasDerivAt (fun s ↦ k * (s - c * t)) k x :=
      (((hasDerivAt_id x).sub_const (c * t)).const_mul k).congr_deriv (by ring)
    simpa [Function.comp_def, mul_comm, ξ] using ((diffAt_cd3 hF ξ).hasDerivAt.comp x hd2).deriv
  have hU_form : ex2SolU k lam c₁ c₂ c₃ = fun s ↦ 4 * k ^ 2 * lam ^ 2 * c₁ * Real.exp (lam * s) *
      ((-c₁ ^ 2 + c₂ * c₃) * Real.exp (2 * lam * s) + 4 * k ^ 2 * lam ^ 2) /
      ex2Denom k lam c₁ c₂ c₃ s := by ext s; dsimp [ex2SolU]; ring
  have hV_form : ex2SolV k lam c₁ c₂ c₃ = fun s ↦ 4 * k ^ 2 * lam ^ 2 * c₂ * Real.exp (lam * s) *
      ((c₁ ^ 2 - c₂ * c₃) * Real.exp (2 * lam * s) + 4 * k ^ 2 * lam ^ 2) /
      ex2Denom k lam c₁ c₂ c₃ s := by ext s; dsimp [ex2SolV]; ring
  have hW_form : ex2SolW k lam c₁ c₂ c₃ = fun s ↦ 4 * k ^ 2 * lam ^ 2 * c₃ * Real.exp (lam * s) *
      ((c₁ ^ 2 - c₂ * c₃) * Real.exp (2 * lam * s) + 4 * k ^ 2 * lam ^ 2) /
      ex2Denom k lam c₁ c₂ c₃ s := by ext s; dsimp [ex2SolW]; ring
  set ex := Real.exp (k * lam * x); set et := Real.exp (c * k * lam * t)
  have het : et ≠ 0 := (Real.exp_pos _).ne'
  have h_elam : Real.exp (lam * ξ) = ex / et := by
    dsimp [ex, et, ξ]; rw [← Real.exp_sub]; congr 1; ring
  have h_e2lam : Real.exp (2 * lam * ξ) = ex ^ 2 / et ^ 2 := by rw [exp_2lam, h_elam, div_pow]
  have h_e4lam : Real.exp (4 * lam * ξ) = ex ^ 4 / et ^ 4 := by rw [exp_4lam, h_elam, div_pow]
  have h_ectx : Real.exp (k * lam * (c * t + x)) = ex * et := by
    dsimp [ex, et]; rw [← Real.exp_add]; congr 1; ring
  have h_e2x : Real.exp (2 * k * lam * x) = ex ^ 2 := by
    dsimp [ex]; rw [← Real.exp_nat_mul]; congr 1; ring
  have h_e2t : Real.exp (2 * c * k * lam * t) = et ^ 2 := by
    dsimp [et]; rw [← Real.exp_nat_mul]; congr 1; ring
  set D := -2 * c₁ ^ 2 * ex ^ 2 * (c₂ * c₃ * ex ^ 2 + 4 * k ^ 2 * lam ^ 2 * et ^ 2) +
    (c₂ * c₃ * ex ^ 2 - 4 * k ^ 2 * lam ^ 2 * et ^ 2) ^ 2 + c₁ ^ 4 * ex ^ 4
  set D9 := -4 * k * lam * c₁ * (ex * et) + c₁ ^ 2 * ex ^ 2 - c₂ * c₃ * ex ^ 2 +
    4 * k ^ 2 * lam ^ 2 * et ^ 2
  set D9' := 4 * k * lam * c₁ * (ex * et) + c₁ ^ 2 * ex ^ 2 - c₂ * c₃ * ex ^ 2 +
    4 * k ^ 2 * lam ^ 2 * et ^ 2
  have hfac : D = D9 * D9' := by dsimp [D, D9, D9']; ring
  have hD_eq : -2 * c₁ ^ 2 * (ex ^ 2 / et ^ 2) * (c₂ * c₃ * (ex ^ 2 / et ^ 2) +
      4 * k ^ 2 * lam ^ 2) + (c₂ * c₃ * (ex ^ 2 / et ^ 2) - 4 * k ^ 2 * lam ^ 2) ^ 2 +
      c₁ ^ 4 * (ex ^ 4 / et ^ 4) = D / et ^ 4 := by dsimp [D]; field_simp [het]
  have hD_ne : D ≠ 0 := by
    intro h0; apply hden ξ; dsimp [ex2Denom]; rw [h_e2lam, h_e4lam, hD_eq, h0, zero_div]
  have hD9 : D9 ≠ 0 := left_ne_zero_of_mul (hfac ▸ hD_ne)
  have hD9' : D9' ≠ 0 := right_ne_zero_of_mul (hfac ▸ hD_ne)
  have hsc (a b c₀ : ℝ) : a * (ex / et) * (b * (ex ^ 2 / et ^ 2) + c₀) =
      a * ex * (b * ex ^ 2 + c₀ * et ^ 2) / et ^ 3 := by field_simp [het]
  have hdD_eq : 4 * lam * (ex ^ 2 / et ^ 2) *
      (c₁ ^ 4 * (ex ^ 2 / et ^ 2) - 2 * c₁ ^ 2 * c₂ * c₃ * (ex ^ 2 / et ^ 2) -
        4 * c₁ ^ 2 * k ^ 2 * lam ^ 2 + c₂ ^ 2 * c₃ ^ 2 * (ex ^ 2 / et ^ 2) -
        4 * c₂ * c₃ * k ^ 2 * lam ^ 2) =
      (4 * lam * ex ^ 2 * (c₁ ^ 4 * ex ^ 2 - 2 * c₁ ^ 2 * c₂ * c₃ * ex ^ 2 -
        4 * c₁ ^ 2 * k ^ 2 * lam ^ 2 * et ^ 2 + c₂ ^ 2 * c₃ ^ 2 * ex ^ 2 -
        4 * c₂ * c₃ * k ^ 2 * lam ^ 2 * et ^ 2)) / et ^ 4 := by field_simp [het]
  simp only [miuraTransform_fst, miuraTransform_snd_fst, miuraTransform_snd_snd,
    ex2SolP, ex2SolQ, ex2SolR]
  rw [hchain _ (hU.of_le (by decide)), hchain _ (hV.of_le (by decide)),
    hchain _ (hW.of_le (by decide)), hU_form, hV_form, hW_form,
    ex2Sol_deriv_form (hden ξ), ex2Sol_deriv_form (hden ξ), ex2Sol_deriv_form (hden ξ)]
  dsimp [ex2KdVSolU, ex2KdVSolV, ex2KdVSolW, ex2Denom]
  rw [h_elam, h_e2lam, h_e4lam, h_ectx, h_e2x, h_e2t, hsc, hsc, hsc, hsc, hsc, hsc, hD_eq, hdD_eq]
  change _ = _ / D9 ^ 2 ∧ _ = _ / D9 ^ 2 ∧ _ = _ / D9 ^ 2
  refine ⟨?_, ?_, ?_⟩ <;> · rw [hfac]; field_simp [het, hD9, hD9']; dsimp [D9, D9']; ring

/-- The Miura-transformed solution `(ex2KdVSolU, ex2KdVSolV, ex2KdVSolW)` (`\eqref{mip9}`)
solves the integrable coupled KdV PDE system `\eqref{ex2ex1}` on $\mathbb{R}^2$. -/
theorem ex2KdVSol_solves_integrableKdVPDE {α₁ k c lam c₁ c₂ c₃ : ℝ}
    (hk : k ≠ 0) (hα : α₁ ≠ 0) (hlam : lam ^ 2 = c / (α₁ * k ^ 2))
    (hden : ∀ ξ, ex2Denom k lam c₁ c₂ c₃ ξ ≠ 0) :
    IsIntegrableKdVPDE α₁
      (ex2KdVSolU k c lam c₁ c₂ c₃) (ex2KdVSolV k c lam c₁ c₂ c₃)
      (ex2KdVSolW k c lam c₁ c₂ c₃) := by
  obtain ⟨hU, hV, hW⟩ := ex2Sol_contDiff hden
  have hlin : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ k * (p.1 - c * p.2)) :=
    contDiff_const.mul (contDiff_fst.sub (contDiff_const.mul contDiff_snd))
  have hsol := miuraTransform_solves_integrableKdV
    (show ContDiff ℝ 4 (Function.uncurry (ex2SolP k c lam c₁ c₂ c₃)) from
      (hU.of_le (by decide)).comp hlin)
    (show ContDiff ℝ 4 (Function.uncurry (ex2SolQ k c lam c₁ c₂ c₃)) from
      (hV.of_le (by decide)).comp hlin)
    (show ContDiff ℝ 4 (Function.uncurry (ex2SolR k c lam c₁ c₂ c₃)) from
      (hW.of_le (by decide)).comp hlin)
    (ex2Sol_solves_integrableMKdVPDE hk hα hlam hden)
  have hm : miuraTransform (ex2SolP k c lam c₁ c₂ c₃) (ex2SolQ k c lam c₁ c₂ c₃)
      (ex2SolR k c lam c₁ c₂ c₃) = (ex2KdVSolU k c lam c₁ c₂ c₃,
      ex2KdVSolV k c lam c₁ c₂ c₃, ex2KdVSolW k c lam c₁ c₂ c₃) :=
    Prod.ext (funext fun x ↦ funext fun t ↦ (miuraTransform_ex2Sol_eq_ex2KdVSol hden x t).1)
      (Prod.ext (funext fun x ↦ funext fun t ↦ (miuraTransform_ex2Sol_eq_ex2KdVSol hden x t).2.1)
        (funext fun x ↦ funext fun t ↦ (miuraTransform_ex2Sol_eq_ex2KdVSol hden x t).2.2))
  simpa [hm] using hsol

/-! ### Case 1 boundary decay (`mvp.tex:602`) and Case 2 reflection (`mvp.tex:760-761`) -/

/-- Case 1 boundary decay (`mvp.tex:602`): for $\lambda > 0$ and $k \ne 0$,
$(U(\xi), V(\xi), W(\xi)) \to (0, 0, 0)$ as $\xi \to -\infty$. -/
theorem ex2Sol_tendsto_atBot {k lam c₁ c₂ c₃ : ℝ} (hk : k ≠ 0) (hlam : 0 < lam) :
    Tendsto (ex2SolU k lam c₁ c₂ c₃) atBot (𝓝 0) ∧
    Tendsto (ex2SolV k lam c₁ c₂ c₃) atBot (𝓝 0) ∧
    Tendsto (ex2SolW k lam c₁ c₂ c₃) atBot (𝓝 0) := by
  have he1 : Tendsto (fun ξ ↦ Real.exp (lam * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hlam)
  have he2 : Tendsto (fun ξ ↦ Real.exp (2 * lam * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity))
  have he4 : Tendsto (fun ξ ↦ Real.exp (4 * lam * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity))
  have hden_lim : Tendsto (ex2Denom k lam c₁ c₂ c₃) atBot (𝓝 ((4 * k ^ 2 * lam ^ 2) ^ 2)) := by
    have h1 := ((he2.const_mul (-2 * c₁ ^ 2)).mul
      ((he2.const_mul (c₂ * c₃)).add (tendsto_const_nhds (x := 4 * k ^ 2 * lam ^ 2)))).add
      (((he2.const_mul (c₂ * c₃)).sub (tendsto_const_nhds (x := 4 * k ^ 2 * lam ^ 2))).pow 2)
    convert h1.add (he4.const_mul (c₁ ^ 4)) using 1
    · funext ξ; dsimp [ex2Denom]
    · congr 1; ring
  have hlim (α β γ : ℝ) : Tendsto (fun ξ ↦ 4 * k ^ 2 * lam ^ 2 * α * Real.exp (lam * ξ) *
      (β * Real.exp (2 * lam * ξ) + γ * Real.exp (2 * lam * ξ) + 4 * k ^ 2 * lam ^ 2) /
      ex2Denom k lam c₁ c₂ c₃ ξ) atBot (𝓝 0) := by
    have hnum := (he1.const_mul (4 * k ^ 2 * lam ^ 2 * α)).mul
      (((he2.const_mul β).add (he2.const_mul γ)).add
        (tendsto_const_nhds (x := 4 * k ^ 2 * lam ^ 2)))
    convert hnum.div hden_lim (by positivity) using 1; simp
  exact ⟨(hlim c₁ (-c₁ ^ 2) (c₂ * c₃)).congr fun _ ↦ rfl,
    (hlim c₂ (c₁ ^ 2) (-c₂ * c₃)).congr fun _ ↦ by dsimp [ex2SolV]; ring_nf,
    (hlim c₃ (c₁ ^ 2) (-c₂ * c₃)).congr fun _ ↦ by dsimp [ex2SolW]; ring_nf⟩

private lemma deriv_comp_neg2 {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (ξ : ℝ) :
    deriv (fun s ↦ F (-s)) ξ = -deriv F (-ξ) := by
  have hd : DifferentiableAt ℝ F (-ξ) := (hF.differentiable (by decide)).differentiableAt
  simpa [Function.comp_def] using (hd.hasDerivAt.comp ξ (hasDerivAt_id ξ).neg).deriv
private lemma iteratedDeriv3_comp_neg2 {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) (ξ : ℝ) :
    iteratedDeriv 3 (fun s ↦ F (-s)) ξ = -iteratedDeriv 3 F (-ξ) := by
  have hF2 : ContDiff ℝ 2 (deriv F) := ContDiff.deriv' (n := 2) hF
  have hd2 : deriv (deriv (fun s ↦ F (-s))) = fun s ↦ deriv (deriv F) (-s) := by
    ext s; rw [funext (deriv_comp_neg2 (hF.of_le (by decide)))]
    exact ((((hF2.differentiable (by decide)).differentiableAt (x := -s)).hasDerivAt.comp s
      (hasDerivAt_id s).neg).neg.congr_deriv (by simp)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_one, hd2, deriv_comp_neg2 (ContDiff.deriv' (n := 1) hF2) ξ]

/-- Case 2 reflection invariance (`mvp.tex:760-761`): reversing $\xi \mapsto -\xi$ preserves
solutions of `IsIntegrableMKdVODE`. -/
theorem isIntegrableMKdVODE_neg {k lam : ℝ} {U V W : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (hV : ContDiff ℝ 3 V) (hW : ContDiff ℝ 3 W)
    (hode : ∀ ξ : ℝ, IsIntegrableMKdVODE k lam U V W ξ) (ξ : ℝ) :
    IsIntegrableMKdVODE k lam (fun s ↦ U (-s)) (fun s ↦ V (-s)) (fun s ↦ W (-s)) ξ := by
  obtain ⟨e1, e2, e3⟩ := hode (-ξ)
  rw [ex2_deriv_uvw (diffAt_cd3 hU (-ξ)) (diffAt_cd3 hV (-ξ)) (diffAt_cd3 hW (-ξ))] at e1
  rw [ex2_deriv_u2v (diffAt_cd3 hU (-ξ)) (diffAt_cd3 hV (-ξ))] at e2
  rw [ex2_deriv_u2v (diffAt_cd3 hU (-ξ)) (diffAt_cd3 hW (-ξ))] at e3
  have hUn : ContDiff ℝ 3 (fun s ↦ U (-s)) := hU.comp contDiff_neg
  have hVn : ContDiff ℝ 3 (fun s ↦ V (-s)) := hV.comp contDiff_neg
  have hWn : ContDiff ℝ 3 (fun s ↦ W (-s)) := hW.comp contDiff_neg
  rw [isIntegrableMKdVODE_def,
    ex2_deriv_uvw (diffAt_cd3 hUn ξ) (diffAt_cd3 hVn ξ) (diffAt_cd3 hWn ξ),
    ex2_deriv_u2v (diffAt_cd3 hUn ξ) (diffAt_cd3 hVn ξ),
    ex2_deriv_u2v (diffAt_cd3 hUn ξ) (diffAt_cd3 hWn ξ),
    deriv_comp_neg2 (hU.of_le (by decide)) ξ, deriv_comp_neg2 (hV.of_le (by decide)) ξ,
    deriv_comp_neg2 (hW.of_le (by decide)) ξ,
    iteratedDeriv3_comp_neg2 hU ξ, iteratedDeriv3_comp_neg2 hV ξ, iteratedDeriv3_comp_neg2 hW ξ]
  exact ⟨by linear_combination -e1, by linear_combination -e2, by linear_combination -e3⟩

/-- Case 2 exact ODE solution (`mvp.tex:760-761`): reflected profiles
$\xi \mapsto (U(-\xi), V(-\xi), W(-\xi))$ solve `IsIntegrableMKdVODE k lam`. -/
theorem ex2Sol_neg_solves_ode {k lam c₁ c₂ c₃ : ℝ} (hk : k ≠ 0)
    (hden : ∀ ξ, ex2Denom k lam c₁ c₂ c₃ ξ ≠ 0) (ξ : ℝ) :
    IsIntegrableMKdVODE k lam (fun s ↦ ex2SolU k lam c₁ c₂ c₃ (-s))
      (fun s ↦ ex2SolV k lam c₁ c₂ c₃ (-s)) (fun s ↦ ex2SolW k lam c₁ c₂ c₃ (-s)) ξ := by
  obtain ⟨hU, hV, hW⟩ := ex2Sol_contDiff hden
  exact isIntegrableMKdVODE_neg (hU.of_le (by decide)) (hV.of_le (by decide))
    (hW.of_le (by decide)) (ex2Sol_solves_ode hk hden) ξ

/-- Case 2 boundary decay (`mvp.tex:760-761`): replacing $\xi \mapsto -\xi$ (or
$\lambda \mapsto -\lambda$ with $\lambda > 0$) yields decay to $(0, 0, 0)$ as $\xi \to +\infty$. -/
theorem ex2Sol_tendsto_atTop_neg {k lam c₁ c₂ c₃ : ℝ} (hk : k ≠ 0) (hlam : 0 < lam) :
    Tendsto (fun ξ ↦ ex2SolU k (-lam) c₁ c₂ c₃ ξ) atTop (𝓝 0) ∧
    Tendsto (fun ξ ↦ ex2SolV k (-lam) c₁ c₂ c₃ ξ) atTop (𝓝 0) ∧
    Tendsto (fun ξ ↦ ex2SolW k (-lam) c₁ c₂ c₃ ξ) atTop (𝓝 0) := by
  obtain ⟨hu, hv, hw⟩ := ex2Sol_tendsto_atBot (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) hk hlam
  exact ⟨(hu.comp tendsto_neg_atTop_atBot).congr fun _ ↦ by simp [ex2SolU, ex2Denom],
    (hv.comp tendsto_neg_atTop_atBot).congr fun _ ↦ by simp [ex2SolV, ex2Denom],
    (hw.comp tendsto_neg_atTop_atBot).congr fun _ ↦ by simp [ex2SolW, ex2Denom]⟩

/-- Case 2 exact KdV PDE solution (`mvp.tex:760-761`) under $\lambda \mapsto -\lambda$. -/
theorem ex2KdVSol_neg_solves_integrableKdVPDE {α₁ k c lam c₁ c₂ c₃ : ℝ}
    (hk : k ≠ 0) (hα : α₁ ≠ 0) (hlam : lam ^ 2 = c / (α₁ * k ^ 2))
    (hden : ∀ ξ, ex2Denom k lam c₁ c₂ c₃ ξ ≠ 0) :
    IsIntegrableKdVPDE α₁ (ex2KdVSolU k c (-lam) c₁ c₂ c₃) (ex2KdVSolV k c (-lam) c₁ c₂ c₃)
      (ex2KdVSolW k c (-lam) c₁ c₂ c₃) :=
  ex2KdVSol_solves_integrableKdVPDE hk hα (by simpa using hlam)
    (fun ξ ↦ by simpa [ex2Denom] using hden (-ξ))

end Papers.arxiv_2508_16542
