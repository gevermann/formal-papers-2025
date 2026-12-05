module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2512_10919.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

/-!
# Linearization and Uniform Quadratic Taylor Remainder for Controlled Planar Ricker Maps

Computes the Fréchet derivative $D T_{\alpha, \beta}(u)$ of the prediction-based controlled
planar Ricker map `RickerParams.pbcMap` everywhere on $\mathbb{R}^2$, identifies it at the
positive equilibrium $K = (p, q)$ with `RickerParams.pbcJacobian`, and establishes a uniform
$O(\|u - K\|^2)$ quadratic Taylor remainder bound for bounded controls $(\alpha, \beta)$.

## Main declarations

* `Papers.arxiv_2512_10919.RickerParams.pbcJacobianAt`: state-dependent Jacobian matrix
  $D T_{\alpha, \beta}(u)$.
* `Papers.arxiv_2512_10919.RickerParams.hasFDerivAt_pbcMap`: Fréchet derivative of
  `RickerParams.pbcMap` at an arbitrary state `u : Fin 2 → ℝ`.
* `Papers.arxiv_2512_10919.RickerParams.hasFDerivAt_pbcMap_equilibrium`: Fréchet derivative of
  `RickerParams.pbcMap` at $K = (p, q)$.
* `Papers.arxiv_2512_10919.RickerParams.uniform_taylor_remainder_pbcMap`: uniform quadratic
  Taylor remainder bound `‖pbcMap α β u - K - J *ᵥ (u - K)‖ ≤ M * ‖u - K‖ ^ 2` for
  `‖u - K‖ ≤ 1` and `|1 - α| ≤ B`, `|1 - β| ≤ B`.

## Source correspondence

Supports the linearization arguments in Sections 3 and 5.2
(`Pl_Rick_Dec_9_2025_0213_R1_clean.tex`, `\label{sec:locstab}` and
`\label{def:Tineq}` / `\label{ineq:hatC}`).
-/

public section

open Filter Matrix
open scoped Topology Matrix

namespace Papers.arxiv_2512_10919

namespace RickerParams

section LinearizationCalculus

variable (P : RickerParams)

/-- State-dependent Jacobian matrix $D T_{\alpha, \beta}(u)$ of `RickerParams.pbcMap`. -/
noncomputable def pbcJacobianAt (α β : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let e₁ := Real.exp (P.r - u 0 - P.a * u 1)
  let e₂ := Real.exp (P.s - P.b * u 0 - u 1)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 - α) * (1 - u 0) * e₁ + α
    | 0, 1 => -(1 - α) * P.a * u 0 * e₁
    | 1, 0 => -(1 - β) * P.b * u 1 * e₂
    | 1, 1 => (1 - β) * (1 - u 1) * e₂ + β

/-- Definitional equation for `RickerParams.pbcJacobianAt`. -/
theorem pbcJacobianAt_def (α β : ℝ) (u : Fin 2 → ℝ) :
    P.pbcJacobianAt α β u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (1 - α) * (1 - u 0) * Real.exp (P.r - u 0 - P.a * u 1) + α
      | 0, 1 => -(1 - α) * P.a * u 0 * Real.exp (P.r - u 0 - P.a * u 1)
      | 1, 0 => -(1 - β) * P.b * u 1 * Real.exp (P.s - P.b * u 0 - u 1)
      | 1, 1 => (1 - β) * (1 - u 1) * Real.exp (P.s - P.b * u 0 - u 1) + β := by rfl

@[simp] theorem pbcJacobianAt_zero_zero (α β : ℝ) (u : Fin 2 → ℝ) :
    P.pbcJacobianAt α β u 0 0 =
      (1 - α) * (1 - u 0) * Real.exp (P.r - u 0 - P.a * u 1) + α := by rfl

@[simp] theorem pbcJacobianAt_zero_one (α β : ℝ) (u : Fin 2 → ℝ) :
    P.pbcJacobianAt α β u 0 1 =
      -(1 - α) * P.a * u 0 * Real.exp (P.r - u 0 - P.a * u 1) := by rfl

@[simp] theorem pbcJacobianAt_one_zero (α β : ℝ) (u : Fin 2 → ℝ) :
    P.pbcJacobianAt α β u 1 0 =
      -(1 - β) * P.b * u 1 * Real.exp (P.s - P.b * u 0 - u 1) := by rfl

@[simp] theorem pbcJacobianAt_one_one (α β : ℝ) (u : Fin 2 → ℝ) :
    P.pbcJacobianAt α β u 1 1 =
      (1 - β) * (1 - u 1) * Real.exp (P.s - P.b * u 0 - u 1) + β := by rfl

@[simp] theorem pbcJacobianAt_equilibrium (α β : ℝ) :
    P.pbcJacobianAt α β P.equilibrium = P.pbcJacobian α β := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pAlpha_def, qBeta_def, P.r_sub_p_sub_aq, P.s_sub_bp_sub_q] <;> ring

private lemma hasFDerivAt_coord_f (α : ℝ) (u : Fin 2 → ℝ) :
    HasFDerivAt (fun v : Fin 2 → ℝ ↦ P.f α (v 0) (v 1))
      ((P.pbcJacobianAt α 0 u 0 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (P.pbcJacobianAt α 0 u 0 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) u := by
  let L₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hlin := ((hasFDerivAt_const P.r u).sub L₀.hasFDerivAt).sub (L₁.hasFDerivAt.const_smul P.a)
  have hprod := L₀.hasFDerivAt.mul ((hlin.exp.const_smul (1 - α)).add (hasFDerivAt_const α u))
  rw [show (fun v : Fin 2 → ℝ ↦ P.f α (v 0) (v 1)) =
      fun v ↦ v 0 * ((1 - α) * Real.exp (P.r - v 0 - P.a * v 1) + α) from
    funext fun v ↦ P.f_def α (v 0) (v 1)]
  refine hprod.congr_fderiv ?_
  ext w; simp only [L₀, L₁, add_apply, sub_apply, smul_apply, zero_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    pbcJacobianAt_zero_zero, pbcJacobianAt_zero_one]
  ring

private lemma hasFDerivAt_coord_g (β : ℝ) (u : Fin 2 → ℝ) :
    HasFDerivAt (fun v : Fin 2 → ℝ ↦ P.g β (v 0) (v 1))
      ((P.pbcJacobianAt 0 β u 1 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (P.pbcJacobianAt 0 β u 1 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) u := by
  let L₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hlin := ((hasFDerivAt_const P.s u).sub (L₀.hasFDerivAt.const_smul P.b)).sub L₁.hasFDerivAt
  have hprod := L₁.hasFDerivAt.mul ((hlin.exp.const_smul (1 - β)).add (hasFDerivAt_const β u))
  rw [show (fun v : Fin 2 → ℝ ↦ P.g β (v 0) (v 1)) =
      fun v ↦ v 1 * ((1 - β) * Real.exp (P.s - P.b * v 0 - v 1) + β) from
    funext fun v ↦ P.g_def β (v 0) (v 1)]
  refine hprod.congr_fderiv ?_
  ext w; simp only [L₀, L₁, add_apply, sub_apply, smul_apply, zero_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    pbcJacobianAt_one_zero, pbcJacobianAt_one_one]
  ring

/-- Fréchet derivative of `P.pbcMap α β` at any state `u : Fin 2 → ℝ`. -/
theorem hasFDerivAt_pbcMap (α β : ℝ) (u : Fin 2 → ℝ) :
    HasFDerivAt (P.pbcMap α β)
      (Matrix.mulVecLin (P.pbcJacobianAt α β u)).toContinuousLinearMap u := by
  let L_coord : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦
    (P.pbcJacobianAt α β u i 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
      (P.pbcJacobianAt α β u i 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hpi : HasFDerivAt (fun v i ↦ P.pbcMap α β v i) (ContinuousLinearMap.pi L_coord) u :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa [L_coord] using P.hasFDerivAt_coord_f α u
      · simpa [L_coord] using P.hasFDerivAt_coord_g β u
  exact hpi.congr_fderiv (by ext w i; simp [L_coord, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- Fréchet derivative of `P.pbcMap α β` at the positive equilibrium $K = (p, q)$. -/
theorem hasFDerivAt_pbcMap_equilibrium (α β : ℝ) :
    HasFDerivAt (P.pbcMap α β)
      (Matrix.mulVecLin (P.pbcJacobian α β)).toContinuousLinearMap P.equilibrium := by
  simpa only [pbcJacobianAt_equilibrium] using P.hasFDerivAt_pbcMap α β P.equilibrium

private lemma abs_exp_sub_one_le_of_abs_le_two {t : ℝ} (ht : |t| ≤ 2) :
    |Real.exp t - 1| ≤ Real.exp 2 * |t| := by
  have hderiv : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ‖deriv Real.exp x‖ ≤ Real.exp 2 := fun x hx ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2
  have h0 : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  simpa only [Real.exp_zero, Real.norm_eq_abs, sub_zero] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ Real.differentiableAt_exp) hderiv
      (convex_Icc (-2) 2) h0 (abs_le.mp ht)

private lemma opNorm_mulVecLin_fin_two_le {M : Matrix (Fin 2) (Fin 2) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hent : ∀ i j, |M i j| ≤ C) :
    ‖(Matrix.mulVecLin M).toContinuousLinearMap‖ ≤ 2 * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  change |∑ j : Fin 2, M i j * w j| ≤ 2 * C * ‖w‖; rw [Fin.sum_univ_two]
  have hw : ∀ j, |w j| ≤ ‖w‖ := fun j ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j
  have h0 : |M i 0 * w 0| ≤ C * ‖w‖ := by
    rw [abs_mul]; exact mul_le_mul (hent i 0) (hw 0) (abs_nonneg _) hC
  have h1 : |M i 1 * w 1| ≤ C * ‖w‖ := by
    rw [abs_mul]; exact mul_le_mul (hent i 1) (hw 1) (abs_nonneg _) hC
  linarith [abs_add_le (M i 0 * w 0) (M i 1 * w 1)]

private lemma abs_combo_bound {c w e d A R B_c : ℝ} (hA : 0 ≤ A)
    (hc : |c| ≤ B_c) (hB_c : 0 ≤ B_c) (hw : |w| ≤ A) (he : |e| ≤ 2 * Real.exp 2 * R)
    (hd : |d| ≤ R) : |c * (w * e + d)| ≤ B_c * (A * (2 * Real.exp 2) + 1) * R := by
  have htri : |w * e + d| ≤ |w| * |e| + |d| := by simpa only [abs_mul] using abs_add_le (w * e) d
  have hwe : |w| * |e| ≤ A * (2 * Real.exp 2 * R) := mul_le_mul hw he (abs_nonneg _) hA
  calc |c * (w * e + d)| = |c| * |w * e + d| := abs_mul c (w * e + d)
    _ ≤ B_c * (A * (2 * Real.exp 2 * R) + R) :=
      mul_le_mul hc (htri.trans (add_le_add hwe hd)) (abs_nonneg _) hB_c
    _ = B_c * (A * (2 * Real.exp 2) + 1) * R := by ring

private lemma pbcJacobianAt_sub_entry_le {B α β rad : ℝ} (hB : 0 ≤ B)
    (hα : |1 - α| ≤ B) (hβ : |1 - β| ≤ B) (hrad_nn : 0 ≤ rad) (hrad_le : rad ≤ 1)
    {v : Fin 2 → ℝ} (hv : ‖v - P.equilibrium‖ ≤ rad) (i j : Fin 2) :
    |(P.pbcJacobianAt α β v - P.pbcJacobian α β) i j| ≤
      (1 + B) * ((2 + P.p + P.q) * (2 * Real.exp 2) + 1) * rad := by
  have hv0 : |v 0 - P.p| ≤ rad := by
    simpa only [Pi.sub_apply, equilibrium_zero, Real.norm_eq_abs] using
      (norm_le_pi_norm (v - P.equilibrium) 0).trans hv
  have hv1 : |v 1 - P.q| ≤ rad := by
    simpa only [Pi.sub_apply, equilibrium_one, Real.norm_eq_abs] using
      (norm_le_pi_norm (v - P.equilibrium) 1).trans hv
  have hX_abs : |P.r - v 0 - P.a * v 1| ≤ 2 * rad := by
    rw [show P.r - v 0 - P.a * v 1 = -(v 0 - P.p) + -(P.a * (v 1 - P.q)) by
      linarith [P.r_sub_p_sub_aq]]
    have h1 := abs_add_le (-(v 0 - P.p)) (-(P.a * (v 1 - P.q)))
    rw [abs_neg, abs_neg, abs_mul, abs_of_pos P.a_pos] at h1
    linarith [(mul_le_mul_of_nonneg_left hv1 P.a_pos.le).trans
      (mul_le_of_le_one_left hrad_nn P.a_lt_one.le)]
  have hY_abs : |P.s - P.b * v 0 - v 1| ≤ 2 * rad := by
    rw [show P.s - P.b * v 0 - v 1 = -(P.b * (v 0 - P.p)) + -(v 1 - P.q) by
      linarith [P.s_sub_bp_sub_q]]
    have h1 := abs_add_le (-(P.b * (v 0 - P.p))) (-(v 1 - P.q))
    rw [abs_neg, abs_neg, abs_mul, abs_of_pos P.b_pos] at h1
    linarith [(mul_le_mul_of_nonneg_left hv0 P.b_pos.le).trans
      (mul_le_of_le_one_left hrad_nn P.b_lt_one.le)]
  have hexpX : |Real.exp (P.r - v 0 - P.a * v 1) - 1| ≤ 2 * Real.exp 2 * rad :=
    (abs_exp_sub_one_le_of_abs_le_two (hX_abs.trans (by linarith))).trans
      ((mul_le_mul_of_nonneg_left hX_abs (Real.exp_pos 2).le).trans_eq (by ring))
  have hexpY : |Real.exp (P.s - P.b * v 0 - v 1) - 1| ≤ 2 * Real.exp 2 * rad :=
    (abs_exp_sub_one_le_of_abs_le_two (hY_abs.trans (by linarith))).trans
      ((mul_le_mul_of_nonneg_left hY_abs (Real.exp_pos 2).le).trans_eq (by ring))
  let A : ℝ := 2 + P.p + P.q
  have hA_nn : 0 ≤ A := by dsimp [A]; linarith [P.p_pos, P.q_pos]
  have hv0_p : |v 0| ≤ P.p + 1 := by
    have h := abs_sub_abs_le_abs_sub (v 0) P.p; rw [abs_of_pos P.p_pos] at h; linarith
  have hv1_q : |v 1| ≤ P.q + 1 := by
    have h := abs_sub_abs_le_abs_sub (v 1) P.q; rw [abs_of_pos P.q_pos] at h; linarith
  have hv0_A : |v 0| ≤ A := by dsimp [A]; linarith [P.q_pos]
  have hv1_A : |v 1| ≤ A := by dsimp [A]; linarith [P.p_pos]
  have h1v0_A : |1 - v 0| ≤ A := by
    have h := abs_sub_le (1 : ℝ) 0 (v 0); rw [sub_zero, zero_sub, abs_one, abs_neg] at h
    dsimp [A]; linarith [P.q_pos]
  have h1v1_A : |1 - v 1| ≤ A := by
    have h := abs_sub_le (1 : ℝ) 0 (v 1); rw [sub_zero, zero_sub, abs_one, abs_neg] at h
    dsimp [A]; linarith [P.p_pos]
  have hαa : |-(1 - α) * P.a| ≤ 1 + B := by
    rw [abs_mul, abs_neg, abs_of_pos P.a_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) P.a_lt_one.le).trans (by linarith)
  have hβb : |-(1 - β) * P.b| ≤ 1 + B := by
    rw [abs_mul, abs_neg, abs_of_pos P.b_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) P.b_lt_one.le).trans (by linarith)
  fin_cases i <;> fin_cases j
  · simp only [Matrix.sub_apply, Fin.zero_eta, pbcJacobianAt_zero_zero, pbcJacobian_zero_zero,
      pAlpha_def]
    rw [show (1 - α) * (1 - v 0) * Real.exp (P.r - v 0 - P.a * v 1) + α - (1 - (1 - α) * P.p) =
      (1 - α) * ((1 - v 0) * (Real.exp (P.r - v 0 - P.a * v 1) - 1) + -(v 0 - P.p)) by ring]
    exact abs_combo_bound hA_nn (by linarith) (by positivity) h1v0_A hexpX (by rwa [abs_neg])
  · simp only [Matrix.sub_apply, Fin.zero_eta, Fin.mk_one, pbcJacobianAt_zero_one,
      pbcJacobian_zero_one, pAlpha_def]
    rw [show -(1 - α) * P.a * v 0 * Real.exp (P.r - v 0 - P.a * v 1) -
        (-P.a * ((1 - α) * P.p)) =
      (-(1 - α) * P.a) * (v 0 * (Real.exp (P.r - v 0 - P.a * v 1) - 1) + (v 0 - P.p)) by ring]
    exact abs_combo_bound hA_nn hαa (by positivity) hv0_A hexpX hv0
  · simp only [Matrix.sub_apply, Fin.zero_eta, Fin.mk_one, pbcJacobianAt_one_zero,
      pbcJacobian_one_zero, qBeta_def]
    rw [show -(1 - β) * P.b * v 1 * Real.exp (P.s - P.b * v 0 - v 1) -
        (-P.b * ((1 - β) * P.q)) =
      (-(1 - β) * P.b) * (v 1 * (Real.exp (P.s - P.b * v 0 - v 1) - 1) + (v 1 - P.q)) by ring]
    exact abs_combo_bound hA_nn hβb (by positivity) hv1_A hexpY hv1
  · simp only [Matrix.sub_apply, Fin.mk_one, pbcJacobianAt_one_one, pbcJacobian_one_one,
      qBeta_def]
    rw [show (1 - β) * (1 - v 1) * Real.exp (P.s - P.b * v 0 - v 1) + β - (1 - (1 - β) * P.q) =
      (1 - β) * ((1 - v 1) * (Real.exp (P.s - P.b * v 0 - v 1) - 1) + -(v 1 - P.q)) by ring]
    exact abs_combo_bound hA_nn (by linarith) (by positivity) h1v1_A hexpY (by rwa [abs_neg])

/-- Uniform quadratic Taylor remainder for `P.pbcMap α β` around `P.equilibrium`. -/
theorem uniform_taylor_remainder_pbcMap (B : ℝ) (hB : 0 ≤ B) :
    ∃ M > 0, ∀ {α β : ℝ}, |1 - α| ≤ B → |1 - β| ≤ B →
      ∀ {u : Fin 2 → ℝ}, ‖u - P.equilibrium‖ ≤ 1 →
        ‖P.pbcMap α β u - P.equilibrium - P.pbcJacobian α β *ᵥ (u - P.equilibrium)‖ ≤
          M * ‖u - P.equilibrium‖ ^ 2 := by
  let K0 : ℝ := (1 + B) * ((2 + P.p + P.q) * (2 * Real.exp 2) + 1)
  have hK0_pos : 0 < K0 := by have := P.p_pos; have := P.q_pos; positivity
  refine ⟨2 * K0, by positivity, fun {α β} hα hβ {u} hu ↦ ?_⟩
  let r_map : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ P.pbcMap α β v - P.pbcJacobian α β *ᵥ v
  let rad : ℝ := ‖u - P.equilibrium‖
  have hrad_nn : 0 ≤ rad := norm_nonneg _
  have hfderiv_r : ∀ v : Fin 2 → ℝ, HasFDerivAt r_map
      (Matrix.mulVecLin (P.pbcJacobianAt α β v - P.pbcJacobian α β)).toContinuousLinearMap v :=
    fun v ↦ ((P.hasFDerivAt_pbcMap α β v).sub
      (Matrix.mulVecLin (P.pbcJacobian α β)).toContinuousLinearMap.hasFDerivAt).congr_fderiv
        (by ext w; simp)
  have hu_mem : u ∈ Metric.closedBall P.equilibrium rad := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun v _ ↦ (hfderiv_r v).differentiableAt)
    (fun v hv ↦ by
      rw [(hfderiv_r v).fderiv]
      have hv_norm : ‖v - P.equilibrium‖ ≤ rad := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hv
      simpa only [mul_assoc] using opNorm_mulVecLin_fin_two_le (mul_nonneg hK0_pos.le hrad_nn)
        (P.pbcJacobianAt_sub_entry_le hB hα hβ hrad_nn hu hv_norm))
    (convex_closedBall P.equilibrium rad) (Metric.mem_closedBall_self hrad_nn) hu_mem
  have hr_diff : r_map u - r_map P.equilibrium =
      P.pbcMap α β u - P.equilibrium - P.pbcJacobian α β *ᵥ (u - P.equilibrium) := by
    dsimp only [r_map]; rw [P.pbcMap_equilibrium, Matrix.mulVec_sub]; abel
  exact (hr_diff ▸ hmvt).trans_eq (by dsimp only [rad]; ring)

end LinearizationCalculus

end RickerParams

end Papers.arxiv_2512_10919
