module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al
   Amin Molla, "Adjoint-based A Posteriori Error Analysis for Semi-explicit Index-1 and
   Hessenberg Index-2 Differential-Algebraic Equations", arXiv:2507.03712,
   https://arxiv.org/abs/2507.03712, DOI: https://doi.org/10.1007/s10543-026-01155-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03712.Calculus
public import Papers.arxiv_2507_03712.AdjointDAE
public import Papers.arxiv_2507_03712.ENNPE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Benchmark DAE Examples

Formalization of the benchmark differential-algebraic equation (DAE) systems and Section 6
Quantity-of-Interest (QoI) weights from `paper_BIT.tex` under standard Lean axioms:
- Robertson semi-explicit index-1 DAE, initial consistency, invertibility of `g_z`, `C^2`
  smoothness, global `C^1` regularity of `index1ZDot`, and differential/algebraic QoI weights.
- Pendulum semi-explicit index-1 DAE, initial consistency, invertibility of `g_z` on
  `pendulumIndex1Domain`, `C^2` smoothness, open-domain `C^1` regularity of `index1ZDot`, and
  terminal QoI weights.
- Petzold nonlinear non-autonomous Hessenberg index-2 DAE, initial consistency, exact analytical
  solution on `petzoldIndex2Domain`, invertibility of `g_y f_z` on `petzoldIndex2Domain`,
  `C^2`/`C^3` smoothness, open-domain `C^1` regularity of `index2ZDot`, and QoI weights.
- Pendulum Hessenberg index-2 DAE, initial consistency, invertibility of `g_y f_z` on
  `pendulumIndex2Domain`, `C^2`/`C^3` smoothness, open-domain `C^1` regularity of `index2ZDot`, and
  terminal QoI weights.
- Re-exported Electro-Neutral Nernst-Planck Equations (ENNPE) analytical and staggered-grid DAE/PDAE
  formalization from `Papers.arxiv_2507_03712.ENNPE`.

## Main declarations

- `Papers.arxiv_2507_03712`:
  - `robertsonF`, `robertsonG`, `robertsonY0`, `robertsonZ0`, `isConsistentIndex1IC_robertson`,
    `daeFDerivZ_robertson_eq_id`, `isUnit_daeFDerivZ_robertson`, `contDiff_robertsonF`,
    `contDiff_robertsonG`, `contDiffOn_index1ZDot_robertson`, `contDiff_index1ZDot_robertson`,
    `robertsonDiffPsiY`, `robertsonAlgPsiZ`.
  - `pendulumIndex1F`, `pendulumIndex1G`, `pendulumY0`, `pendulumIndex1Z0`,
    `isConsistentIndex1IC_pendulumIndex1`, `daeFDerivZ_pendulumIndex1_eq`,
    `isUnit_daeFDerivZ_pendulumIndex1`, `pendulumIndex1Domain`, `pendulumIndex1Domain_def`,
    `mem_pendulumIndex1Domain_iff`, `isOpen_pendulumIndex1Domain`, `contDiff_pendulumIndex1F`,
    `contDiff_pendulumIndex1G`, `contDiffOn_index1ZDot_pendulumIndex1`,
    `pendulumDiffZetaY`, `pendulumAlgZetaZ`.
  - `petzoldIndex2F`, `petzoldIndex2G`, `petzoldIndex2Y0`, `petzoldIndex2Z0`,
    `isConsistentIndex2IC_petzoldIndex2`, `isUnit_hessenberg_petzoldIndex2`,
    `petzoldIndex2Domain`, `petzoldIndex2Domain_def`, `mem_petzoldIndex2Domain_iff`,
    `isOpen_petzoldIndex2Domain`, `contDiff_petzoldIndex2F`, `contDiff_petzoldIndex2G`,
    `contDiffOn_index2ZDot_petzoldIndex2`, `petzoldIndex2ExactY`, `petzoldIndex2ExactZ`,
    `isConsistentIndex2IC_petzoldIndex2_exact`, `isHessenbergDAESol_petzoldIndex2Exact`,
    `mem_petzoldIndex2Domain_exact`, `petzoldDiffPsiY`, `petzoldAlgPsiZ`.
  - `pendulumIndex2F`, `pendulumIndex2G`, `isConsistentIndex2IC_pendulumIndex2`,
    `isUnit_hessenberg_pendulumIndex2`, `pendulumIndex2Domain`, `pendulumIndex2Domain_def`,
    `mem_pendulumIndex2Domain_iff`, `isOpen_pendulumIndex2Domain`, `contDiff_pendulumIndex2F`,
    `contDiff_pendulumIndex2G`, `contDiffOn_index2ZDot_pendulumIndex2`,
    `pendulumIndex2ZetaY`, `pendulumIndex2ZetaZ`.

## Source correspondence

- `paper_BIT.tex` (`arXiv:2507.03712`):
  - `\label{ex:robertson_index_1_DAE_example}`,
    `\label{tab:numerical_results_for_robertson_ode_adj_and_dae_adj_cumulative_alg}`:
    `robertsonF`, `robertsonG`, `robertsonY0`, `robertsonZ0`, `isConsistentIndex1IC_robertson`,
    `isUnit_daeFDerivZ_robertson`, `contDiff_robertsonF`, `contDiff_robertsonG`,
    `contDiffOn_index1ZDot_robertson`, `contDiff_index1ZDot_robertson`,
    `robertsonDiffPsiY`, `robertsonAlgPsiZ`.
  - `\label{ex:pendulum_index_1_DAE_example}`,
    `\label{tab:numerical_results_for_pendulum1_ode_adj_and_dae_adj_terminal_alg}`:
    `pendulumIndex1F`, `pendulumIndex1G`, `pendulumY0`, `pendulumIndex1Z0`,
    `isConsistentIndex1IC_pendulumIndex1`, `isUnit_daeFDerivZ_pendulumIndex1`,
    `pendulumIndex1Domain`, `pendulumIndex1Domain_def`, `mem_pendulumIndex1Domain_iff`,
    `isOpen_pendulumIndex1Domain`, `contDiff_pendulumIndex1F`, `contDiff_pendulumIndex1G`,
    `contDiffOn_index1ZDot_pendulumIndex1`, `pendulumDiffZetaY`, `pendulumAlgZetaZ`.
  - `\label{ex:index2_picked_from_Petzol_computer_method}`,
    `\label{tab:numerical_results_for_index2_from_petzol_book_ode_adj_and_dae_adj_terminal_alg}`:
    `petzoldIndex2F`, `petzoldIndex2G`, `petzoldIndex2Y0`, `petzoldIndex2Z0`,
    `isConsistentIndex2IC_petzoldIndex2`, `isUnit_hessenberg_petzoldIndex2`,
    `petzoldIndex2Domain`, `petzoldIndex2Domain_def`, `mem_petzoldIndex2Domain_iff`,
    `isOpen_petzoldIndex2Domain`, `contDiff_petzoldIndex2F`, `contDiff_petzoldIndex2G`,
    `contDiffOn_index2ZDot_petzoldIndex2`, `petzoldIndex2ExactY`, `petzoldIndex2ExactZ`,
    `isConsistentIndex2IC_petzoldIndex2_exact`, `isHessenbergDAESol_petzoldIndex2Exact`,
    `mem_petzoldIndex2Domain_exact`, `petzoldDiffPsiY`, `petzoldAlgPsiZ`.
  - `\label{ex:pendulum_index_2_DAE_example}`,
    `\label{tab:numerical_results_for_pendulum_2_ode_adj_and_dae_adj_terminal_diff}`:
    `pendulumIndex2F`, `pendulumIndex2G`, `isConsistentIndex2IC_pendulumIndex2`,
    `isUnit_hessenberg_pendulumIndex2`, `pendulumIndex2Domain`, `pendulumIndex2Domain_def`,
    `mem_pendulumIndex2Domain_iff`, `isOpen_pendulumIndex2Domain`, `contDiff_pendulumIndex2F`,
    `contDiff_pendulumIndex2G`, `contDiffOn_index2ZDot_pendulumIndex2`,
    `pendulumIndex2ZetaY`, `pendulumIndex2ZetaZ`.

## Source Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology

private theorem isUnit_smul_id_clm {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨⟨c • ContinuousLinearMap.id ℝ _, c⁻¹ • ContinuousLinearMap.id ℝ _,
    by ext v i; simp [hc], by ext v i; simp [hc]⟩, rfl⟩

private theorem contDiff_euclideanSpace_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ} {r : WithTop ℕ∞} {F : X → EuclideanSpace ℝ (Fin d)} :
    ContDiff ℝ r F ↔ ∀ i : Fin d, ContDiff ℝ r (fun x ↦ F x i) := by
  refine ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff.comp h, fun h ↦ ?_⟩
  have heq : F = fun x ↦ ∑ i : Fin d, (F x i) • EuclideanSpace.single i (1 : ℝ) := by
    ext x k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (h i).smul contDiff_const

private theorem contDiff_daeYProj (n m : ℕ) (r : WithTop ℕ∞) (i : Fin n) :
    ContDiff ℝ r
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ p.1 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp contDiff_fst

private theorem contDiff_daeZProj (n m : ℕ) (r : WithTop ℕ∞) (i : Fin m) :
    ContDiff ℝ r
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ p.2.1 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).contDiff.comp (contDiff_fst.comp contDiff_snd)

private theorem contDiff_daeTProj (n m : ℕ) (r : WithTop ℕ∞) :
    ContDiff ℝ r
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ p.2.2) :=
  contDiff_snd.comp contDiff_snd

private theorem contDiff_pendulumY (i : Fin 4) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 i) :=
  contDiff_daeYProj 4 1 2 i

private theorem contDiff_pendulumZ :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.2.1 0) :=
  contDiff_daeZProj 4 1 2 0

/-! ### 1. Example 1: Robertson Semi-Explicit Index-1 DAE -/

section Robertson

/-- Differential right-hand side `f(y, z, t)` of the Robertson semi-explicit index-1 DAE. -/
noncomputable def robertsonF (y : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 1))
    (_t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(0.04 : ℝ) * y 0 + 10 ^ 4 * y 1 * z 0,
      (0.04 : ℝ) * y 0 - 10 ^ 4 * y 1 * z 0 - 3 * 10 ^ 7 * y 1 ^ 2]

/-- Definitional formula for `robertsonF`. -/
theorem robertsonF_def (y : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    robertsonF y z t =
      WithLp.toLp 2
        ![-(0.04 : ℝ) * y 0 + 10 ^ 4 * y 1 * z 0,
          (0.04 : ℝ) * y 0 - 10 ^ 4 * y 1 * z 0 - 3 * 10 ^ 7 * y 1 ^ 2] := rfl

@[simp, grind =] theorem robertsonF_apply (y : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (i : Fin 2) :
    robertsonF y z t i =
      (![-(0.04 : ℝ) * y 0 + 10 ^ 4 * y 1 * z 0,
        (0.04 : ℝ) * y 0 - 10 ^ 4 * y 1 * z 0 - 3 * 10 ^ 7 * y 1 ^ 2]) i := rfl

/-- Algebraic constraint `g(y, z, t) = [y_1 + y_2 + z - 1]` of the Robertson index-1 DAE. -/
noncomputable def robertsonG (y : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 1))
    (_t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![y 0 + y 1 + z 0 - 1]

/-- Definitional formula for `robertsonG`. -/
theorem robertsonG_def (y : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    robertsonG y z t = WithLp.toLp 2 ![y 0 + y 1 + z 0 - 1] := rfl

@[simp, grind =] theorem robertsonG_apply (y : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (i : Fin 1) :
    robertsonG y z t i = y 0 + y 1 + z 0 - 1 := by
  fin_cases i; rfl

/-- Standard differential initial condition `y(0) = [1, 0]^T` for the Robertson DAE. -/
noncomputable def robertsonY0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional formula for `robertsonY0`. -/
theorem robertsonY0_def : robertsonY0 = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =] theorem robertsonY0_apply (i : Fin 2) :
    robertsonY0 i = (![(1 : ℝ), 0]) i := rfl

/-- Consistent algebraic initial condition `z(0) = [0]` for the Robertson DAE. -/
noncomputable def robertsonZ0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]

/-- Definitional formula for `robertsonZ0`. -/
theorem robertsonZ0_def : robertsonZ0 = WithLp.toLp 2 ![0] := rfl

@[simp, grind =] theorem robertsonZ0_apply (i : Fin 1) : robertsonZ0 i = 0 := by
  fin_cases i; rfl

/-- Consistency of `(robertsonY0, robertsonZ0)` at `t = 0` for the Robertson index-1 DAE. -/
theorem isConsistentIndex1IC_robertson :
    IsConsistentIndex1IC robertsonG robertsonY0 robertsonZ0 := by
  rw [isConsistentIndex1IC_iff]
  ext i
  fin_cases i
  simp

/-- Exact identity `g_z(y, z, t) = id` everywhere on `ℝ² × ℝ¹ × ℝ` for the Robertson DAE. -/
theorem daeFDerivZ_robertson_eq_id (y : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    daeFDerivZ robertsonG y z t = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [daeFDerivZ_def]
  have hfun : (fun v : EuclideanSpace ℝ (Fin 1) ↦ robertsonG y v t) =
      fun v ↦ v + WithLp.toLp 2 ![y 0 + y 1 - 1] := by
    ext v i
    fin_cases i
    change y 0 + y 1 + v 0 - 1 = v 0 + (y 0 + y 1 - 1)
    ring
  rw [hfun]
  exact ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.add_const _).fderiv

/-- Global invertibility of `g_z(y, z, t)` for the Robertson semi-explicit index-1 DAE. -/
theorem isUnit_daeFDerivZ_robertson (y : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    IsUnit (daeFDerivZ robertsonG y z t) := by
  rw [daeFDerivZ_robertson_eq_id]
  exact isUnit_one

/-- `C^2` smoothness of `robertsonF` in `(y, z, t)`. -/
theorem contDiff_robertsonF :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      robertsonF p.1 p.2.1 p.2.2) := by
  rw [contDiff_euclideanSpace_iff]
  intro i
  have hy0 := contDiff_daeYProj 2 1 2 0
  have hy1 := contDiff_daeYProj 2 1 2 1
  have hz0 := contDiff_daeZProj 2 1 2 0
  fin_cases i
  · exact (contDiff_const.mul hy0).add ((contDiff_const.mul hy1).mul hz0)
  · exact ((contDiff_const.mul hy0).sub ((contDiff_const.mul hy1).mul hz0)).sub
      (contDiff_const.mul (hy1.pow 2))

/-- `C^2` smoothness of `robertsonG` in `(y, z, t)`. -/
theorem contDiff_robertsonG :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      robertsonG p.1 p.2.1 p.2.2) := by
  rw [contDiff_euclideanSpace_iff]
  intro i
  fin_cases i
  exact (((contDiff_daeYProj 2 1 2 0).add (contDiff_daeYProj 2 1 2 1)).add
    (contDiff_daeZProj 2 1 2 0)).sub contDiff_const

/-- Global `C^1` regularity of `index1ZDot` on `Set.univ` for the Robertson semi-explicit index-1
DAE. -/
theorem contDiffOn_index1ZDot_robertson :
    ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        index1ZDot robertsonF robertsonG p.1 p.2.1 p.2.2)
      Set.univ :=
  contDiffOn_index1ZDot isOpen_univ
    (contDiff_robertsonF.of_le (by norm_num)).contDiffOn
    contDiff_robertsonG.contDiffOn
    fun p _ ↦ isUnit_daeFDerivZ_robertson p.1 p.2.1 p.2.2

/-- Global `C^1` regularity of `index1ZDot` for the Robertson semi-explicit index-1 DAE. -/
theorem contDiff_index1ZDot_robertson :
    ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        index1ZDot robertsonF robertsonG p.1 p.2.1 p.2.2) :=
  contDiffOn_univ.mp contDiffOn_index1ZDot_robertson

/-- Differential interval QoI weight `\psi^y(t) = [1, 1]^T` for the Robertson benchmark. -/
noncomputable def robertsonDiffPsiY (_t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Definitional formula for `robertsonDiffPsiY`. -/
theorem robertsonDiffPsiY_def (t : ℝ) : robertsonDiffPsiY t = WithLp.toLp 2 ![1, 1] := rfl

@[simp, grind =] theorem robertsonDiffPsiY_apply (t : ℝ) (i : Fin 2) :
    robertsonDiffPsiY t i = 1 := by
  fin_cases i <;> rfl

/-- Algebraic interval QoI weight `\psi^z(t) = [1]` for the Robertson benchmark. -/
noncomputable def robertsonAlgPsiZ (_t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Definitional formula for `robertsonAlgPsiZ`. -/
theorem robertsonAlgPsiZ_def (t : ℝ) : robertsonAlgPsiZ t = WithLp.toLp 2 ![1] := rfl

@[simp, grind =] theorem robertsonAlgPsiZ_apply (t : ℝ) (i : Fin 1) :
    robertsonAlgPsiZ t i = 1 := by
  fin_cases i; rfl

end Robertson

/-! ### 2. Example 2: Pendulum Semi-Explicit Index-1 DAE -/

section PendulumIndex1

/-- Differential right-hand side `f(y, z, t)` of the pendulum semi-explicit index-1 DAE with mass
`m` and gravitational acceleration `gGrav`. -/
noncomputable def pendulumIndex1F (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (_t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![y 2, y 3, -2 * y 0 * z 0 / m, -gGrav - 2 * y 1 * z 0 / m]

/-- Definitional formula for `pendulumIndex1F`. -/
theorem pendulumIndex1F_def (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    pendulumIndex1F m gGrav y z t =
      WithLp.toLp 2 ![y 2, y 3, -2 * y 0 * z 0 / m, -gGrav - 2 * y 1 * z 0 / m] := rfl

@[simp, grind =] theorem pendulumIndex1F_apply (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (i : Fin 4) :
    pendulumIndex1F m gGrav y z t i =
      (![y 2, y 3, -2 * y 0 * z 0 / m, -gGrav - 2 * y 1 * z 0 / m]) i := rfl

/-- Nonlinear algebraic constraint `g(y, z, t) = [m(y_3^2 + y_4^2 - g y_2) - 2 z (y_1^2 + y_2^2)]`
of the pendulum semi-explicit index-1 DAE. -/
noncomputable def pendulumIndex1G (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (_t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![m * (y 2 ^ 2 + y 3 ^ 2 - gGrav * y 1) - 2 * z 0 * (y 0 ^ 2 + y 1 ^ 2)]

/-- Definitional formula for `pendulumIndex1G`. -/
theorem pendulumIndex1G_def (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    pendulumIndex1G m gGrav y z t =
      WithLp.toLp 2 ![m * (y 2 ^ 2 + y 3 ^ 2 - gGrav * y 1) - 2 * z 0 * (y 0 ^ 2 + y 1 ^ 2)] := rfl

@[simp, grind =] theorem pendulumIndex1G_apply (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (i : Fin 1) :
    pendulumIndex1G m gGrav y z t i =
      m * (y 2 ^ 2 + y 3 ^ 2 - gGrav * y 1) - 2 * z 0 * (y 0 ^ 2 + y 1 ^ 2) := by
  fin_cases i; rfl

/-- Differential initial condition `y(0) = [0, -s, 1, 0]^T` of length parameter `s` for the
pendulum DAE formulations. -/
noncomputable def pendulumY0 (s : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, -s, 1, 0]

/-- Definitional formula for `pendulumY0`. -/
theorem pendulumY0_def (s : ℝ) : pendulumY0 s = WithLp.toLp 2 ![0, -s, 1, 0] := rfl

@[simp, grind =] theorem pendulumY0_apply (s : ℝ) (i : Fin 4) :
    pendulumY0 s i = (![(0 : ℝ), -s, 1, 0]) i := rfl

/-- Consistent algebraic initial condition `z(0) = [m (1 + s g) / (2 s^2)]` for the pendulum DAE
formulations. -/
noncomputable def pendulumIndex1Z0 (m gGrav s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![m * (1 + s * gGrav) / (2 * s ^ 2)]

/-- Definitional formula for `pendulumIndex1Z0`. -/
theorem pendulumIndex1Z0_def (m gGrav s : ℝ) :
    pendulumIndex1Z0 m gGrav s = WithLp.toLp 2 ![m * (1 + s * gGrav) / (2 * s ^ 2)] := rfl

@[simp, grind =] theorem pendulumIndex1Z0_apply (m gGrav s : ℝ) (i : Fin 1) :
    pendulumIndex1Z0 m gGrav s i = m * (1 + s * gGrav) / (2 * s ^ 2) := by
  fin_cases i; rfl

/-- Consistency of `(pendulumY0 s, pendulumIndex1Z0 m gGrav s)` at `t = 0` whenever `s ≠ 0`. -/
theorem isConsistentIndex1IC_pendulumIndex1 (m gGrav s : ℝ) (hs : s ≠ 0) :
    IsConsistentIndex1IC (pendulumIndex1G m gGrav) (pendulumY0 s)
      (pendulumIndex1Z0 m gGrav s) := by
  rw [isConsistentIndex1IC_iff]
  ext i
  fin_cases i
  change m * ((1 : ℝ) ^ 2 + 0 ^ 2 - gGrav * (-s)) -
    2 * (m * (1 + s * gGrav) / (2 * s ^ 2)) * (0 ^ 2 + (-s) ^ 2) = 0
  field_simp [hs]
  ring

/-- Explicit formula `g_z(y, z, t) = -2 (y_1^2 + y_2^2) id` for the pendulum index-1 constraint. -/
theorem daeFDerivZ_pendulumIndex1_eq (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    daeFDerivZ (pendulumIndex1G m gGrav) y z t =
      (-2 * (y 0 ^ 2 + y 1 ^ 2)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [daeFDerivZ_def]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (-2 * (y 0 ^ 2 + y 1 ^ 2)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hfun : (fun v : EuclideanSpace ℝ (Fin 1) ↦ pendulumIndex1G m gGrav y v t) =
      fun v ↦ L v + WithLp.toLp 2 ![m * (y 2 ^ 2 + y 3 ^ 2 - gGrav * y 1)] := by
    ext v i
    fin_cases i
    change m * (y 2 ^ 2 + y 3 ^ 2 - gGrav * y 1) - 2 * v 0 * (y 0 ^ 2 + y 1 ^ 2) =
      (-2 * (y 0 ^ 2 + y 1 ^ 2)) * v 0 + m * (y 2 ^ 2 + y 3 ^ 2 - gGrav * y 1)
    ring
  rw [hfun]
  exact (L.hasFDerivAt.add_const _).fderiv

/-- Invertibility of `g_z(y, z, t)` on the non-origin locus `y_1^2 + y_2^2 ≠ 0` for the pendulum
index-1 DAE. -/
theorem isUnit_daeFDerivZ_pendulumIndex1 (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (hy : y 0 ^ 2 + y 1 ^ 2 ≠ 0) :
    IsUnit (daeFDerivZ (pendulumIndex1G m gGrav) y z t) := by
  rw [daeFDerivZ_pendulumIndex1_eq]
  exact isUnit_smul_id_clm (mul_ne_zero (by norm_num) hy)

/-- Open regularity domain of `(y, z, t)` for the pendulum semi-explicit index-1 DAE on which
`y_1^2 + y_2^2 ≠ 0`. -/
def pendulumIndex1Domain :
    Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ) :=
  {p | p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0}

/-- Definitional formula for `pendulumIndex1Domain`. -/
theorem pendulumIndex1Domain_def :
    pendulumIndex1Domain =
      ({p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ |
        p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0}) := rfl

@[simp, grind =] theorem mem_pendulumIndex1Domain_iff
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ) :
    p ∈ pendulumIndex1Domain ↔ p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := Iff.rfl

/-- `pendulumIndex1Domain` is open. -/
theorem isOpen_pendulumIndex1Domain : IsOpen pendulumIndex1Domain :=
  isOpen_ne.preimage
    (((contDiff_daeYProj 4 1 1 0).continuous.pow 2).add
      ((contDiff_daeYProj 4 1 1 1).continuous.pow 2))

/-- `C^2` smoothness of `pendulumIndex1F` in `(y, z, t)`. -/
theorem contDiff_pendulumIndex1F (m gGrav : ℝ) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      pendulumIndex1F m gGrav p.1 p.2.1 p.2.2) :=
  contDiff_euclideanSpace_iff.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_pendulumY 2
    · exact contDiff_pendulumY 3
    · exact ((contDiff_const.mul (contDiff_pendulumY 0)).mul contDiff_pendulumZ).div_const m
    · exact contDiff_const.sub
        (((contDiff_const.mul (contDiff_pendulumY 1)).mul contDiff_pendulumZ).div_const m)

/-- `C^2` smoothness of `pendulumIndex1G` in `(y, z, t)`. -/
theorem contDiff_pendulumIndex1G (m gGrav : ℝ) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      pendulumIndex1G m gGrav p.1 p.2.1 p.2.2) :=
  contDiff_euclideanSpace_iff.mpr fun i ↦ by
    fin_cases i
    exact (contDiff_const.mul
      ((((contDiff_pendulumY 2).pow 2).add ((contDiff_pendulumY 3).pow 2)).sub
        (contDiff_const.mul (contDiff_pendulumY 1)))).sub
      ((contDiff_const.mul contDiff_pendulumZ).mul
        (((contDiff_pendulumY 0).pow 2).add ((contDiff_pendulumY 1).pow 2)))

/-- Open-domain `C^1` regularity of `index1ZDot` for the pendulum semi-explicit index-1 DAE on
`pendulumIndex1Domain`. -/
theorem contDiffOn_index1ZDot_pendulumIndex1 (m gGrav : ℝ) :
    ContDiffOn ℝ 1
      (fun p ↦ index1ZDot (pendulumIndex1F m gGrav) (pendulumIndex1G m gGrav) p.1 p.2.1 p.2.2)
      pendulumIndex1Domain :=
  contDiffOn_index1ZDot isOpen_pendulumIndex1Domain
    ((contDiff_pendulumIndex1F m gGrav).of_le (by norm_num)).contDiffOn
    (contDiff_pendulumIndex1G m gGrav).contDiffOn
    fun p hp ↦ isUnit_daeFDerivZ_pendulumIndex1 m gGrav p.1 p.2.1 p.2.2 hp

/-- Differential terminal QoI weight `\zeta^y = [1, 1, 1, 1]^T` for the pendulum index-1
benchmark. -/
noncomputable def pendulumDiffZetaY : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]

/-- Definitional formula for `pendulumDiffZetaY`. -/
theorem pendulumDiffZetaY_def : pendulumDiffZetaY = WithLp.toLp 2 ![1, 1, 1, 1] := rfl

@[simp, grind =] theorem pendulumDiffZetaY_apply (i : Fin 4) : pendulumDiffZetaY i = 1 := by
  fin_cases i <;> rfl

/-- Algebraic terminal QoI weight `\zeta^z = [1]` for the pendulum index-1 benchmark. -/
noncomputable def pendulumAlgZetaZ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

/-- Definitional formula for `pendulumAlgZetaZ`. -/
theorem pendulumAlgZetaZ_def : pendulumAlgZetaZ = WithLp.toLp 2 ![1] := rfl

@[simp, grind =] theorem pendulumAlgZetaZ_apply (i : Fin 1) : pendulumAlgZetaZ i = 1 := by
  fin_cases i; rfl

end PendulumIndex1

/-! ### 3. Example 3: Petzold Nonlinear Non-Autonomous Hessenberg Index-2 DAE -/

section PetzoldIndex2

/-- Differential right-hand side `f(y, z, t)` of the nonlinear non-autonomous Hessenberg index-2
DAE from Ascher–Petzold with parameter `lam`. -/
noncomputable def petzoldIndex2F (lam : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![lam * y 0 - z 0, (2 * lam - Real.sin t ^ 2) * y 1 + Real.sin t ^ 2 * (y 0 - 1) ^ 2]

/-- Definitional formula for `petzoldIndex2F`. -/
theorem petzoldIndex2F_def (lam : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    petzoldIndex2F lam y z t =
      WithLp.toLp 2
        ![lam * y 0 - z 0, (2 * lam - Real.sin t ^ 2) * y 1 + Real.sin t ^ 2 * (y 0 - 1) ^ 2] :=
  rfl

@[simp, grind =] theorem petzoldIndex2F_apply (lam : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (i : Fin 2) :
    petzoldIndex2F lam y z t i =
      (![lam * y 0 - z 0, (2 * lam - Real.sin t ^ 2) * y 1 + Real.sin t ^ 2 * (y 0 - 1) ^ 2]) i :=
  rfl

/-- Hessenberg algebraic constraint `g(y, t) = [y_2 - (y_1 - 1)^2]` of the Petzold index-2 DAE. -/
noncomputable def petzoldIndex2G (y : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![y 1 - (y 0 - 1) ^ 2]

/-- Definitional formula for `petzoldIndex2G`. -/
theorem petzoldIndex2G_def (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    petzoldIndex2G y t = WithLp.toLp 2 ![y 1 - (y 0 - 1) ^ 2] := rfl

@[simp, grind =] theorem petzoldIndex2G_apply (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 1) :
    petzoldIndex2G y t i = y 1 - (y 0 - 1) ^ 2 := by
  fin_cases i; rfl

/-- Differential initial condition `y(0) = [2, 1]^T` for the Petzold Hessenberg index-2 DAE. -/
noncomputable def petzoldIndex2Y0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]

/-- Definitional formula for `petzoldIndex2Y0`. -/
theorem petzoldIndex2Y0_def : petzoldIndex2Y0 = WithLp.toLp 2 ![2, 1] := rfl

@[simp, grind =] theorem petzoldIndex2Y0_apply (i : Fin 2) :
    petzoldIndex2Y0 i = (![(2 : ℝ), 1]) i := rfl

/-- Consistent algebraic initial condition `z(0) = [lam]` for the Petzold Hessenberg index-2 DAE. -/
noncomputable def petzoldIndex2Z0 (lam : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![lam]

/-- Definitional formula for `petzoldIndex2Z0`. -/
theorem petzoldIndex2Z0_def (lam : ℝ) : petzoldIndex2Z0 lam = WithLp.toLp 2 ![lam] := rfl

@[simp, grind =] theorem petzoldIndex2Z0_apply (lam : ℝ) (i : Fin 1) :
    petzoldIndex2Z0 lam i = lam := by
  fin_cases i; rfl

private theorem hessenbergFDerivY_petzoldIndex2_apply (y v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    hessenbergFDerivY petzoldIndex2G y t v = WithLp.toLp 2 ![v 1 - 2 * (y 0 - 1) * v 0] := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ π₀ u - 1) π₀ y :=
    (π₀.hasFDerivAt (x := y)).sub_const (1 : ℝ)
  have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (π₀ u - 1) ^ 2)
      ((π₀ y - 1) • π₀ + (π₀ y - 1) • π₀) y := by
    convert h0.mul h0 using 1
    ext u
    simp only [Pi.mul_apply]
    ring
  have hd := ((π₁.hasFDerivAt (x := y)).sub hsq).smul_const e₀
  have hfderiv : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ (π₁ u - (π₀ u - 1) ^ 2) • e₀) y =
      ((π₁ - ((π₀ y - 1) • π₀ + (π₀ y - 1) • π₀)).smulRight e₀) := hd.fderiv
  have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ petzoldIndex2G u t) =
      fun u ↦ (π₁ u - (π₀ u - 1) ^ 2) • e₀ := by
    ext u i; fin_cases i; simp [π₀, π₁, e₀]
  rw [hessenbergFDerivY_def, hfun, hfderiv]
  ext i; fin_cases i
  simp [π₀, π₁, e₀]
  ring

/-- Explicit and hidden index-2 initial consistency of `(petzoldIndex2Y0, petzoldIndex2Z0 lam)` at
`t = 0` for all `lam : ℝ`. -/
theorem isConsistentIndex2IC_petzoldIndex2 (lam : ℝ) :
    IsConsistentIndex2IC (petzoldIndex2F lam) petzoldIndex2G petzoldIndex2Y0
      (petzoldIndex2Z0 lam) := by
  rw [isConsistentIndex2IC_iff]
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i; simp; norm_num
  · rw [hessenbergFDerivY_petzoldIndex2_apply, hessenbergFDerivT_def]
    have ht : deriv (fun s : ℝ ↦ petzoldIndex2G petzoldIndex2Y0 s) 0 = 0 :=
      deriv_const (0 : ℝ) (petzoldIndex2G petzoldIndex2Y0 0)
    rw [ht, add_zero]
    ext i; fin_cases i
    change ((petzoldIndex2F lam petzoldIndex2Y0 (petzoldIndex2Z0 lam) 0) 1 -
      2 * (petzoldIndex2Y0 0 - 1) *
        (petzoldIndex2F lam petzoldIndex2Y0 (petzoldIndex2Z0 lam) 0) 0) = 0
    simp only [petzoldIndex2F_apply, petzoldIndex2Y0_apply, petzoldIndex2Z0_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_zero]
    ring

/-- Invertibility of `g_y(y, t) f_z(y, z, t) = 2 (y_1 - 1) id` whenever `y_1 ≠ 1` for the Petzold
Hessenberg index-2 DAE. -/
theorem isUnit_hessenberg_petzoldIndex2 (lam : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (hy : y 0 ≠ 1) :
    IsUnit ((hessenbergFDerivY petzoldIndex2G y t).comp
      (daeFDerivZ (petzoldIndex2F lam) y z t)) := by
  let Lz : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 ![-w 0, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun c w ↦ by ext i; fin_cases i <;> simp }
  have hfz : daeFDerivZ (petzoldIndex2F lam) y z t = Lz := by
    rw [daeFDerivZ_def]
    have hfun : (fun v : EuclideanSpace ℝ (Fin 1) ↦ petzoldIndex2F lam y v t) =
        fun v ↦ Lz v + WithLp.toLp 2
          ![lam * y 0, (2 * lam - Real.sin t ^ 2) * y 1 + Real.sin t ^ 2 * (y 0 - 1) ^ 2] := by
      ext v i; fin_cases i
      · change lam * y 0 - v 0 = -v 0 + lam * y 0; ring
      · change (2 * lam - Real.sin t ^ 2) * y 1 + Real.sin t ^ 2 * (y 0 - 1) ^ 2 =
          0 + ((2 * lam - Real.sin t ^ 2) * y 1 + Real.sin t ^ 2 * (y 0 - 1) ^ 2); ring
    rw [hfun]
    exact (Lz.hasFDerivAt.add_const _).fderiv
  have hcomp : (hessenbergFDerivY petzoldIndex2G y t).comp (daeFDerivZ (petzoldIndex2F lam) y z t) =
      (2 * (y 0 - 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext w i; fin_cases i
    change (hessenbergFDerivY petzoldIndex2G y t (daeFDerivZ (petzoldIndex2F lam) y z t w)) 0 =
      (2 * (y 0 - 1)) * w 0
    rw [hfz, hessenbergFDerivY_petzoldIndex2_apply]
    change (0 - 2 * (y 0 - 1) * (-w 0)) = (2 * (y 0 - 1)) * w 0
    ring
  rw [hcomp]
  exact isUnit_smul_id_clm (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hy))

/-- Open regularity domain of `(y, z, t)` for the Petzold Hessenberg index-2 DAE on which
`y_1 ≠ 1`. -/
def petzoldIndex2Domain :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ) :=
  {p | p.1 0 ≠ 1}

/-- Definitional formula for `petzoldIndex2Domain`. -/
theorem petzoldIndex2Domain_def :
    petzoldIndex2Domain =
      ({p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ | p.1 0 ≠ 1}) := rfl

@[simp, grind =] theorem mem_petzoldIndex2Domain_iff
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ) :
    p ∈ petzoldIndex2Domain ↔ p.1 0 ≠ 1 := Iff.rfl

/-- `petzoldIndex2Domain` is open. -/
theorem isOpen_petzoldIndex2Domain : IsOpen petzoldIndex2Domain :=
  isOpen_ne.preimage (contDiff_daeYProj 2 1 1 0).continuous

/-- `C^2` smoothness of `petzoldIndex2F` in `(y, z, t)`. -/
theorem contDiff_petzoldIndex2F (lam : ℝ) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      petzoldIndex2F lam p.1 p.2.1 p.2.2) := by
  rw [contDiff_euclideanSpace_iff]
  intro i
  have hy0 := contDiff_daeYProj 2 1 2 0
  have hy1 := contDiff_daeYProj 2 1 2 1
  have hz0 := contDiff_daeZProj 2 1 2 0
  have hsin2 := (contDiff_daeTProj 2 1 2).sin.pow 2
  fin_cases i
  · exact (contDiff_const.mul hy0).sub hz0
  · exact ((contDiff_const.sub hsin2).mul hy1).add
      (hsin2.mul ((hy0.sub contDiff_const).pow 2))

/-- `C^3` smoothness of `petzoldIndex2G` in `(y, z, t)`. -/
theorem contDiff_petzoldIndex2G :
    ContDiff ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      petzoldIndex2G p.1 p.2.2) := by
  rw [contDiff_euclideanSpace_iff]
  intro i
  fin_cases i
  exact (contDiff_daeYProj 2 1 3 1).sub (((contDiff_daeYProj 2 1 3 0).sub contDiff_const).pow 2)

/-- Open-domain `C^1` regularity of `index2ZDot` for the Petzold Hessenberg index-2 DAE on
`petzoldIndex2Domain`. -/
theorem contDiffOn_index2ZDot_petzoldIndex2 (lam : ℝ) :
    ContDiffOn ℝ 1
      (fun p ↦ index2ZDot (petzoldIndex2F lam) petzoldIndex2G p.1 p.2.1 p.2.2)
      petzoldIndex2Domain :=
  contDiffOn_index2ZDot isOpen_petzoldIndex2Domain
    (contDiff_petzoldIndex2F lam).contDiffOn
    contDiff_petzoldIndex2G.contDiffOn
    fun p hp ↦ isUnit_hessenberg_petzoldIndex2 lam p.1 p.2.1 p.2.2 hp

/-- Exact differential solution `y(t) = [1 + exp(lam * t), exp(2 * lam * t)]^T` of the Petzold
Hessenberg index-2 DAE. -/
noncomputable def petzoldIndex2ExactY (lam t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + Real.exp (lam * t), Real.exp (2 * lam * t)]

/-- Definitional formula for `petzoldIndex2ExactY`. -/
theorem petzoldIndex2ExactY_def (lam t : ℝ) :
    petzoldIndex2ExactY lam t =
      WithLp.toLp 2 ![1 + Real.exp (lam * t), Real.exp (2 * lam * t)] := rfl

@[simp, grind =] theorem petzoldIndex2ExactY_apply (lam t : ℝ) (i : Fin 2) :
    petzoldIndex2ExactY lam t i =
      (![1 + Real.exp (lam * t), Real.exp (2 * lam * t)]) i := rfl

/-- Exact algebraic solution `z(t) = [lam]` of the Petzold Hessenberg index-2 DAE. -/
noncomputable def petzoldIndex2ExactZ (lam _t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![lam]

/-- Definitional formula for `petzoldIndex2ExactZ`. -/
theorem petzoldIndex2ExactZ_def (lam t : ℝ) :
    petzoldIndex2ExactZ lam t = WithLp.toLp 2 ![lam] := rfl

@[simp, grind =] theorem petzoldIndex2ExactZ_apply (lam t : ℝ) (i : Fin 1) :
    petzoldIndex2ExactZ lam t i = lam := by
  fin_cases i; rfl

@[simp] theorem petzoldIndex2ExactY_zero (lam : ℝ) :
    petzoldIndex2ExactY lam 0 = petzoldIndex2Y0 := by
  ext i; fin_cases i <;> simp; norm_num

@[simp] theorem petzoldIndex2ExactZ_zero (lam : ℝ) :
    petzoldIndex2ExactZ lam 0 = petzoldIndex2Z0 lam := by
  ext i; fin_cases i; simp

/-- Consistent index-2 initial condition satisfied by `(petzoldIndex2ExactY, petzoldIndex2ExactZ)`
at `t = 0`. -/
theorem isConsistentIndex2IC_petzoldIndex2_exact (lam : ℝ) :
    IsConsistentIndex2IC (petzoldIndex2F lam) petzoldIndex2G
      (petzoldIndex2ExactY lam 0) (petzoldIndex2ExactZ lam 0) := by
  rw [petzoldIndex2ExactY_zero, petzoldIndex2ExactZ_zero]
  exact isConsistentIndex2IC_petzoldIndex2 lam

/-- Exact verification that `(petzoldIndex2ExactY lam, petzoldIndex2ExactZ lam)` solves the
Petzold Hessenberg index-2 DAE on `[0, T]` for every `lam, T : ℝ`. -/
theorem isHessenbergDAESol_petzoldIndex2Exact (lam T : ℝ) :
    IsHessenbergDAESol (petzoldIndex2F lam) petzoldIndex2G T
      (petzoldIndex2ExactY lam) (petzoldIndex2ExactZ lam) := fun t _ ↦ by
  have he1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    convert ((Real.hasDerivAt_exp (lam * t)).comp t hlin).const_add (1 : ℝ) using 1
    · rfl
    · ring
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * lam * s))
      (2 * lam * Real.exp (2 * lam * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 * lam) * s) (2 * lam) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * lam)
    convert (Real.hasDerivAt_exp ((2 * lam) * t)).comp t hlin using 1
    · rfl
    · ring
  have heq_y : petzoldIndex2ExactY lam = fun s : ℝ ↦
      (1 + Real.exp (lam * s)) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        Real.exp (2 * lam * s) • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext s i; fin_cases i <;> simp [petzoldIndex2ExactY]
  have hd : HasDerivAt (petzoldIndex2ExactY lam)
      ((lam * Real.exp (lam * t)) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        (2 * lam * Real.exp (2 * lam * t)) • WithLp.toLp 2 ![(0 : ℝ), 1]) t := by
    rw [heq_y]
    exact (he1.smul_const _).add (he2.smul_const _)
  have hexp2 : Real.exp (2 * lam * t) = Real.exp (lam * t) ^ 2 := by
    rw [show 2 * lam * t = lam * t + lam * t by ring, Real.exp_add, sq]
  refine ⟨?_, ?_⟩
  · rw [hd.deriv]
    ext i; fin_cases i
    · simp; ring
    · simp [hexp2]; ring
  · ext i; fin_cases i
    simp [hexp2]

/-- The exact Petzold solution lies everywhere in the open regularity domain
`petzoldIndex2Domain`. -/
theorem mem_petzoldIndex2Domain_exact (lam t : ℝ) :
    (petzoldIndex2ExactY lam t, petzoldIndex2ExactZ lam t, t) ∈ petzoldIndex2Domain := by
  simp only [mem_petzoldIndex2Domain_iff, petzoldIndex2ExactY_apply, Matrix.cons_val_zero]
  linarith [Real.exp_pos (lam * t)]

/-- Differential interval QoI weight `\psi^y(t) = [1, 1]^T` for the Petzold index-2 benchmark. -/
noncomputable def petzoldDiffPsiY (_t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Definitional formula for `petzoldDiffPsiY`. -/
theorem petzoldDiffPsiY_def (t : ℝ) : petzoldDiffPsiY t = WithLp.toLp 2 ![1, 1] := rfl

@[simp, grind =] theorem petzoldDiffPsiY_apply (t : ℝ) (i : Fin 2) :
    petzoldDiffPsiY t i = 1 := by
  fin_cases i <;> rfl

/-- Algebraic interval QoI weight `\psi^z(t) = [1]` for the Petzold index-2 benchmark. -/
noncomputable def petzoldAlgPsiZ (_t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Definitional formula for `petzoldAlgPsiZ`. -/
theorem petzoldAlgPsiZ_def (t : ℝ) : petzoldAlgPsiZ t = WithLp.toLp 2 ![1] := rfl

@[simp, grind =] theorem petzoldAlgPsiZ_apply (t : ℝ) (i : Fin 1) :
    petzoldAlgPsiZ t i = 1 := by
  fin_cases i; rfl

end PetzoldIndex2

/-! ### 4. Example 4: Pendulum Hessenberg Index-2 DAE -/

section PendulumIndex2

/-- Differential right-hand side `f(y, z, t)` of the pendulum Hessenberg index-2 DAE. -/
noncomputable def pendulumIndex2F (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  pendulumIndex1F m gGrav y z t

/-- Definitional formula for `pendulumIndex2F`. -/
theorem pendulumIndex2F_def (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    pendulumIndex2F m gGrav y z t =
      WithLp.toLp 2 ![y 2, y 3, -2 * y 0 * z 0 / m, -gGrav - 2 * y 1 * z 0 / m] := rfl

@[simp, grind =] theorem pendulumIndex2F_apply (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (i : Fin 4) :
    pendulumIndex2F m gGrav y z t i =
      (![y 2, y 3, -2 * y 0 * z 0 / m, -gGrav - 2 * y 1 * z 0 / m]) i := rfl

/-- Velocity-level algebraic constraint `g(y, t) = [y_1 y_3 + y_2 y_4]` of the pendulum
Hessenberg index-2 DAE. -/
noncomputable def pendulumIndex2G (y : EuclideanSpace ℝ (Fin 4)) (_t : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![y 0 * y 2 + y 1 * y 3]

/-- Definitional formula for `pendulumIndex2G`. -/
theorem pendulumIndex2G_def (y : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    pendulumIndex2G y t = WithLp.toLp 2 ![y 0 * y 2 + y 1 * y 3] := rfl

@[simp, grind =] theorem pendulumIndex2G_apply (y : EuclideanSpace ℝ (Fin 4)) (t : ℝ) (i : Fin 1) :
    pendulumIndex2G y t i = y 0 * y 2 + y 1 * y 3 := by
  fin_cases i; rfl

private theorem hessenbergFDerivY_pendulumIndex2_apply (y v : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    hessenbergFDerivY pendulumIndex2G y t v =
      WithLp.toLp 2 ![y 2 * v 0 + y 3 * v 1 + y 0 * v 2 + y 1 * v 3] := by
  let π₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  let π₁ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 4)
  let π₂ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 4)
  let π₃ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hd :=
    (((π₀.hasFDerivAt (x := y)).mul (π₂.hasFDerivAt (x := y))).add
      ((π₁.hasFDerivAt (x := y)).mul (π₃.hasFDerivAt (x := y)))).smul_const e₀
  have hfderiv : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 4) ↦ (π₀ u * π₂ u + π₁ u * π₃ u) • e₀) y =
      ((π₀ y • π₂ + π₂ y • π₀ + (π₁ y • π₃ + π₃ y • π₁)).smulRight e₀) := hd.fderiv
  have hfun : (fun u : EuclideanSpace ℝ (Fin 4) ↦ pendulumIndex2G u t) =
      fun u ↦ (π₀ u * π₂ u + π₁ u * π₃ u) • e₀ := by
    ext u i; fin_cases i; simp [π₀, π₁, π₂, π₃, e₀]
  rw [hessenbergFDerivY_def, hfun, hfderiv]
  ext i; fin_cases i
  simp [π₀, π₁, π₂, π₃, e₀]
  ring

/-- Explicit and hidden index-2 initial consistency of `(pendulumY0 s, pendulumIndex1Z0 m gGrav s)`
at `t = 0` whenever `m ≠ 0` and `s ≠ 0`. -/
theorem isConsistentIndex2IC_pendulumIndex2 (m gGrav s : ℝ) (hm : m ≠ 0) (hs : s ≠ 0) :
    IsConsistentIndex2IC (pendulumIndex2F m gGrav) pendulumIndex2G (pendulumY0 s)
      (pendulumIndex1Z0 m gGrav s) := by
  rw [isConsistentIndex2IC_iff]
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i; simp
  · rw [hessenbergFDerivY_pendulumIndex2_apply, hessenbergFDerivT_def]
    have ht : deriv (fun s_1 : ℝ ↦ pendulumIndex2G (pendulumY0 s) s_1) 0 = 0 :=
      deriv_const (0 : ℝ) (pendulumIndex2G (pendulumY0 s) 0)
    rw [ht, add_zero]
    ext i; fin_cases i
    change ((pendulumY0 s 2) *
      (pendulumIndex2F m gGrav (pendulumY0 s) (pendulumIndex1Z0 m gGrav s) 0) 0 +
      (pendulumY0 s 3) *
      (pendulumIndex2F m gGrav (pendulumY0 s) (pendulumIndex1Z0 m gGrav s) 0) 1 +
      (pendulumY0 s 0) *
      (pendulumIndex2F m gGrav (pendulumY0 s) (pendulumIndex1Z0 m gGrav s) 0) 2 +
      (pendulumY0 s 1) *
      (pendulumIndex2F m gGrav (pendulumY0 s) (pendulumIndex1Z0 m gGrav s) 0) 3) = 0
    simp [pendulumIndex2F_apply, pendulumY0_apply, pendulumIndex1Z0_apply]
    field_simp [hm, hs]
    ring

/-- Invertibility of `g_y(y, t) f_z(y, z, t) = (-2 (y_1^2 + y_2^2) / m) id` when `m ≠ 0` and
`y_1^2 + y_2^2 ≠ 0` for the pendulum Hessenberg index-2 DAE. -/
theorem isUnit_hessenberg_pendulumIndex2 (m gGrav : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (hm : m ≠ 0) (hy : y 0 ^ 2 + y 1 ^ 2 ≠ 0) :
    IsUnit ((hessenbergFDerivY pendulumIndex2G y t).comp
      (daeFDerivZ (pendulumIndex2F m gGrav) y z t)) := by
  let Lz : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 ![0, 0, -2 * y 0 * w 0 / m, -2 * y 1 * w 0 / m]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c w ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hfz : daeFDerivZ (pendulumIndex2F m gGrav) y z t = Lz := by
    rw [daeFDerivZ_def]
    have hfun : (fun v : EuclideanSpace ℝ (Fin 1) ↦ pendulumIndex2F m gGrav y v t) =
        fun v ↦ Lz v + WithLp.toLp 2 ![y 2, y 3, 0, -gGrav] := by
      ext v i; fin_cases i
      · change y 2 = 0 + y 2; ring
      · change y 3 = 0 + y 3; ring
      · change -2 * y 0 * v 0 / m = -2 * y 0 * v 0 / m + 0; ring
      · change -gGrav - 2 * y 1 * v 0 / m = -2 * y 1 * v 0 / m + (-gGrav); ring
    rw [hfun]
    exact (Lz.hasFDerivAt.add_const _).fderiv
  have hcomp : (hessenbergFDerivY pendulumIndex2G y t).comp
      (daeFDerivZ (pendulumIndex2F m gGrav) y z t) =
      (-2 * (y 0 ^ 2 + y 1 ^ 2) / m) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext w i; fin_cases i
    change
      (hessenbergFDerivY pendulumIndex2G y t (daeFDerivZ (pendulumIndex2F m gGrav) y z t w)) 0 =
      (-2 * (y 0 ^ 2 + y 1 ^ 2) / m) * w 0
    rw [hfz, hessenbergFDerivY_pendulumIndex2_apply]
    change y 2 * 0 + y 3 * 0 + y 0 * (-2 * y 0 * w 0 / m) + y 1 * (-2 * y 1 * w 0 / m) =
      (-2 * (y 0 ^ 2 + y 1 ^ 2) / m) * w 0
    ring
  rw [hcomp]
  exact isUnit_smul_id_clm (div_ne_zero (mul_ne_zero (by norm_num) hy) hm)

/-- Open regularity domain of `(y, z, t)` for the pendulum Hessenberg index-2 DAE on which
`y_1^2 + y_2^2 ≠ 0`. -/
def pendulumIndex2Domain :
    Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ) :=
  {p | p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0}

/-- Definitional formula for `pendulumIndex2Domain`. -/
theorem pendulumIndex2Domain_def :
    pendulumIndex2Domain =
      ({p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ |
        p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0}) := rfl

@[simp, grind =] theorem mem_pendulumIndex2Domain_iff
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ) :
    p ∈ pendulumIndex2Domain ↔ p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := Iff.rfl

/-- `pendulumIndex2Domain` is open. -/
theorem isOpen_pendulumIndex2Domain : IsOpen pendulumIndex2Domain :=
  isOpen_ne.preimage
    (((contDiff_daeYProj 4 1 1 0).continuous.pow 2).add
      ((contDiff_daeYProj 4 1 1 1).continuous.pow 2))

/-- `C^2` smoothness of `pendulumIndex2F` in `(y, z, t)`. -/
theorem contDiff_pendulumIndex2F (m gGrav : ℝ) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      pendulumIndex2F m gGrav p.1 p.2.1 p.2.2) :=
  contDiff_pendulumIndex1F m gGrav

/-- `C^3` smoothness of `pendulumIndex2G` in `(y, z, t)`. -/
theorem contDiff_pendulumIndex2G :
    ContDiff ℝ 3 (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      pendulumIndex2G p.1 p.2.2) := by
  rw [contDiff_euclideanSpace_iff]
  intro i
  fin_cases i
  exact ((contDiff_daeYProj 4 1 3 0).mul (contDiff_daeYProj 4 1 3 2)).add
    ((contDiff_daeYProj 4 1 3 1).mul (contDiff_daeYProj 4 1 3 3))

/-- Open-domain `C^1` regularity of `index2ZDot` for the pendulum Hessenberg index-2 DAE on
`pendulumIndex2Domain` when `m ≠ 0`. -/
theorem contDiffOn_index2ZDot_pendulumIndex2 (m gGrav : ℝ) (hm : m ≠ 0) :
    ContDiffOn ℝ 1
      (fun p ↦ index2ZDot (pendulumIndex2F m gGrav) pendulumIndex2G p.1 p.2.1 p.2.2)
      pendulumIndex2Domain :=
  contDiffOn_index2ZDot isOpen_pendulumIndex2Domain
    (contDiff_pendulumIndex2F m gGrav).contDiffOn
    contDiff_pendulumIndex2G.contDiffOn
    fun p hp ↦ isUnit_hessenberg_pendulumIndex2 m gGrav p.1 p.2.1 p.2.2 hm hp

/-- Differential terminal QoI weight `\zeta^y = [1, 1, 1, 1]^T` for the pendulum index-2
benchmark. -/
noncomputable def pendulumIndex2ZetaY : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 1, 1, 1]

/-- Definitional formula for `pendulumIndex2ZetaY`. -/
theorem pendulumIndex2ZetaY_def : pendulumIndex2ZetaY = WithLp.toLp 2 ![1, 1, 1, 1] := rfl

@[simp, grind =] theorem pendulumIndex2ZetaY_apply (i : Fin 4) :
    pendulumIndex2ZetaY i = 1 := by
  fin_cases i <;> rfl

/-- Algebraic terminal QoI weight `\zeta^z = [1]` for the pendulum index-2 benchmark. -/
noncomputable def pendulumIndex2ZetaZ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

/-- Definitional formula for `pendulumIndex2ZetaZ`. -/
theorem pendulumIndex2ZetaZ_def : pendulumIndex2ZetaZ = WithLp.toLp 2 ![1] := rfl

@[simp, grind =] theorem pendulumIndex2ZetaZ_apply (i : Fin 1) :
    pendulumIndex2ZetaZ i = 1 := by
  fin_cases i; rfl

end PendulumIndex2

end Papers.arxiv_2507_03712
