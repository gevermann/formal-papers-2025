module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Byankin, Aleksandr Tynda, Denis
   Sidorov, Aliona Dreglea, "Numerical solution of locally loaded Volterra integral equations",
   arXiv:2503.21452, https://arxiv.org/abs/2503.21452. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2503_21452.CollocationConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Model Problems, Quantitative Existence-Uniqueness, and Collocation Convergence

This module formalizes the two benchmark loaded Volterra integral equation problems on $[0, 1]$
from Section 4 of Byankin, Tynda, Sidorov, and Dreglea (`arXiv:2503.21452`) in Lean with
standard axioms:

* **Model Problem 1 (`\subsection{Model problem 1}`)**: partition
  `mp1Grid = ![0, 3/10, 1/2, 1]`, parameter `mp1Lam = 1/4`, leading coefficient
  $a_0(t) = t^2 + 1$, load coefficients $a_1(t) = 1 - t^3$ and $a_2(t) = t - 2$, kernel
  $K(t, s) = t - 2s^2$, forcing `mp1Forcing`, and exact solution $x(t) = \cos t$. We prove $C^2$
  data regularity, nonvanishing of $a_0$, exact integral verification via the Fundamental Theorem of
  Calculus, quantitative nonsingularity of `normalizedLoadMatrix` at $\lambda = 0$ ($\det > 7/10$)
  and at $\lambda = 1/4$ ($\det > 1/4$) via causal Volterra resolvent estimates, unique
  solvability in $C([0, 1], \mathbb{R})$, small-parameter solvability around $\lambda = 0$, and
  quadratic $\mathcal{O}(h^2) = \mathcal{O}(N_h^{-2})$ convergence of the composite midpoint
  collocation approximation to $\cos t$.
* **Model Problem 2 (`\subsection{Model problem 2}`)**: partition
  `mp2Grid = ![0, 3/10, 1/2, 1]`, parameter `mp2Lam = 1/6`, leading coefficient
  $a_0(t) = (2 + t)/3$, load coefficients $a_1(t) = t^3 - 1/2$ and $a_2(t) = 2t - t^2$, kernel
  $K(t, s) = t - 2s^2$, forcing `mp2Forcing`, and exact solution $x(t) = e^t$. We establish $C^2$
  data regularity, nonvanishing of $a_0$, exact integral verification, quantitative nonsingularity
  of `normalizedLoadMatrix` at $\lambda = 0$ ($\det > 1$) and at $\lambda = 1/6$ ($\det > 4/5$),
  unique solvability in $C([0, 1], \mathbb{R})$, small-parameter solvability around $\lambda = 0$,
  and quadratic $\mathcal{O}(h^2) = \mathcal{O}(N_h^{-2})$ convergence of the composite midpoint
  collocation approximation to $e^t$.

## Main declarations

* Model Problem 1 data and regularity: `Papers.arxiv_2503_21452.mp1Grid`,
  `Papers.arxiv_2503_21452.mp1Lam`, `Papers.arxiv_2503_21452.mp1A0`,
  `Papers.arxiv_2503_21452.mp1A`, `Papers.arxiv_2503_21452.mp1Kernel`,
  `Papers.arxiv_2503_21452.mp1Forcing`, `Papers.arxiv_2503_21452.mp1ExactSol`,
  `Papers.arxiv_2503_21452.contDiffOn_mp1A0`, `Papers.arxiv_2503_21452.mp1A0_ne_zero`,
  `Papers.arxiv_2503_21452.contDiffOn_mp1A`, `Papers.arxiv_2503_21452.contDiffOn_mp1Kernel`,
  `Papers.arxiv_2503_21452.contDiffOn_mp1Forcing`.
* Model Problem 1 verification, uniqueness, and collocation convergence:
  `Papers.arxiv_2503_21452.integral_mp1Kernel_mul_cos`,
  `Papers.arxiv_2503_21452.isLVIESolution_mp1ExactSol`,
  `Papers.arxiv_2503_21452.det_normalizedLoadMatrix_mp1_zero_ne_zero`,
  `Papers.arxiv_2503_21452.det_normalizedLoadMatrix_mp1_ne_zero`,
  `Papers.arxiv_2503_21452.existsUnique_isLVIESolution_mp1`,
  `Papers.arxiv_2503_21452.mp1_unique_eq_cos`,
  `Papers.arxiv_2503_21452.exists_pos_forall_existsUnique_isLVIESolution_mp1`,
  `Papers.arxiv_2503_21452.exists_pos_collocationApprox_mp1_error_le_sq`.
* Model Problem 2 data and regularity: `Papers.arxiv_2503_21452.mp2Grid`,
  `Papers.arxiv_2503_21452.mp2Lam`, `Papers.arxiv_2503_21452.mp2A0`,
  `Papers.arxiv_2503_21452.mp2A`, `Papers.arxiv_2503_21452.mp2Kernel`,
  `Papers.arxiv_2503_21452.mp2Forcing`, `Papers.arxiv_2503_21452.mp2ExactSol`,
  `Papers.arxiv_2503_21452.contDiffOn_mp2A0`, `Papers.arxiv_2503_21452.mp2A0_ne_zero`,
  `Papers.arxiv_2503_21452.contDiffOn_mp2A`, `Papers.arxiv_2503_21452.contDiffOn_mp2Kernel`,
  `Papers.arxiv_2503_21452.contDiffOn_mp2Forcing`.
* Model Problem 2 verification, uniqueness, and collocation convergence:
  `Papers.arxiv_2503_21452.integral_mp2Kernel_mul_exp`,
  `Papers.arxiv_2503_21452.isLVIESolution_mp2ExactSol`,
  `Papers.arxiv_2503_21452.det_normalizedLoadMatrix_mp2_zero_ne_zero`,
  `Papers.arxiv_2503_21452.det_normalizedLoadMatrix_mp2_ne_zero`,
  `Papers.arxiv_2503_21452.existsUnique_isLVIESolution_mp2`,
  `Papers.arxiv_2503_21452.mp2_unique_eq_exp`,
  `Papers.arxiv_2503_21452.exists_pos_forall_existsUnique_isLVIESolution_mp2`,
  `Papers.arxiv_2503_21452.exists_pos_collocationApprox_mp2_error_le_sq`.

## Source correspondence

* Section 4, `\subsection{Model problem 1}` (`template.tex`,
  lines 244–297, `\label{tab1:1}`–`\label{tab1:2}`): `mp1Grid`, `mp1Lam`, `mp1A0`, `mp1A`,
  `mp1Kernel`, `mp1Forcing`, `mp1ExactSol`, `integral_mp1Kernel_mul_cos`,
  `isLVIESolution_mp1ExactSol`, `existsUnique_isLVIESolution_mp1`, `mp1_unique_eq_cos`,
  `exists_pos_collocationApprox_mp1_error_le_sq`.
* Section 4, `\subsection{Model problem 2}` (`template.tex`,
  lines 299–348, `\label{tab2:1}`–`\label{tab2:2}`): `mp2Grid`, `mp2Lam`, `mp2A0`, `mp2A`,
  `mp2Kernel`, `mp2Forcing`, `mp2ExactSol`, `integral_mp2Kernel_mul_exp`,
  `isLVIESolution_mp2ExactSol`, `existsUnique_isLVIESolution_mp2`, `mp2_unique_eq_exp`,
  `exists_pos_collocationApprox_mp2_error_le_sq`.
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval ContDiff Matrix

namespace Papers.arxiv_2503_21452

/-! ### 1. Causal Resolvent Perturbation Helpers -/

private lemma exp_sub_one_le_div_one_sub {x : ℝ} (hx1 : x < 1) :
    Real.exp x - 1 ≤ x / (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  have hle : 1 - x ≤ Real.exp (-x) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  have hmul : Real.exp x * (1 - x) ≤ 1 := by
    calc Real.exp x * (1 - x)
        ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀ hpos).mpr hmul
  have hid : 1 / (1 - x) - 1 = x / (1 - x) := by
    field_simp [hpos.ne']
    ring
  linarith

private lemma abs_normalizedLoadMatrix_sub_zero_le {t₀ T : ℝ} {k : ℕ} {tNodes : Fin k → ℝ}
    (htNodes : ∀ i, tNodes i ∈ Icc t₀ T)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc t₀ T)) (ha₀_ne : ∀ t ∈ Icc t₀ T, a₀ t ≠ 0)
    {a : Fin k → ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {i j : Fin k} {M C : ℝ}
    (hKM : ∀ u ∈ Icc t₀ (tNodes i), ∀ v ∈ Icc t₀ (tNodes i), |K u v / a₀ u| ≤ M)
    (hgC : ∀ s ∈ Icc t₀ (tNodes i), |a j s / a₀ s| ≤ C) (lam : ℝ) :
    |normalizedLoadMatrix t₀ tNodes a₀ a K lam i j -
        normalizedLoadMatrix t₀ tNodes a₀ a K 0 i j| ≤
      C * (Real.exp (|lam| * M * (tNodes i - t₀)) - 1) := by
  rw [normalizedLoadMatrix_apply, normalizedLoadMatrix_apply, resolventTransform_zero_lam,
    resolventTransform_apply]
  have hsub_eq :
      ((if i = j then (1 : ℝ) else 0) + (a j (tNodes i) / a₀ (tNodes i) +
          ∫ s in t₀..tNodes i, resolventKernel (fun t s ↦ K t s / a₀ t) (tNodes i) s lam *
            (a j s / a₀ s))) -
        ((if i = j then (1 : ℝ) else 0) + a j (tNodes i) / a₀ (tNodes i)) =
        ∫ s in t₀..tNodes i, resolventKernel (fun t s ↦ K t s / a₀ t) (tNodes i) s lam *
          (a j s / a₀ s) := by ring
  rw [hsub_eq]
  have hti : t₀ ≤ tNodes i := (htNodes i).1
  have hsub : Icc t₀ (tNodes i) ⊆ Icc t₀ T := Icc_subset_Icc_right (htNodes i).2
  have hK_div : ContinuousOn (fun t s ↦ K t s / a₀ t).uncurry
      (Icc t₀ (tNodes i) ×ˢ Icc t₀ (tNodes i)) :=
    (continuousOn_kernel_div_a0 hK ha₀ ha₀_ne).mono (prod_mono hsub hsub)
  exact abs_integral_resolventKernel_mul_le hti hK_div hKM hgC lam

private lemma abs_normalizedLoadMatrix_sub_zero_le_bound {t₀ T : ℝ} {k : ℕ} {tNodes : Fin k → ℝ}
    (htNodes : ∀ i, tNodes i ∈ Icc t₀ T)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc t₀ T)) (ha₀_ne : ∀ t ∈ Icc t₀ T, a₀ t ≠ 0)
    {a : Fin k → ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {i j : Fin k} {M C bound : ℝ}
    (hKM : ∀ u ∈ Icc t₀ (tNodes i), ∀ v ∈ Icc t₀ (tNodes i), |K u v / a₀ u| ≤ M)
    (hgC : ∀ s ∈ Icc t₀ (tNodes i), |a j s / a₀ s| ≤ C)
    (lam : ℝ) (hx1 : |lam| * M * (tNodes i - t₀) < 1)
    (hbound : C * (|lam| * M * (tNodes i - t₀) / (1 - |lam| * M * (tNodes i - t₀))) ≤ bound) :
    |normalizedLoadMatrix t₀ tNodes a₀ a K lam i j -
        normalizedLoadMatrix t₀ tNodes a₀ a K 0 i j| ≤ bound := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgC t₀ (left_mem_Icc.mpr (htNodes i).1))
  calc |normalizedLoadMatrix t₀ tNodes a₀ a K lam i j -
          normalizedLoadMatrix t₀ tNodes a₀ a K 0 i j|
      ≤ C * (Real.exp (|lam| * M * (tNodes i - t₀)) - 1) :=
        abs_normalizedLoadMatrix_sub_zero_le htNodes ha₀ ha₀_ne hK hKM hgC lam
    _ ≤ C * (|lam| * M * (tNodes i - t₀) / (1 - |lam| * M * (tNodes i - t₀))) :=
        mul_le_mul_of_nonneg_left (exp_sub_one_le_div_one_sub hx1) hC0
    _ ≤ bound := hbound

/-! ### 2. Model Problem 1: Data, Smoothness, Exact Solution, and Uniqueness -/

/-- Partition of `[0, 1]` for Model Problem 1 (`m = 3`): `0 < 3/10 < 1/2 < 1`. -/
noncomputable def mp1Grid : Fin 4 → ℝ := ![0, 3 / 10, 1 / 2, 1]

/-- Definitional equation for `mp1Grid`. -/
theorem mp1Grid_def : mp1Grid = ![0, 3 / 10, 1 / 2, 1] := rfl

/-- Entrywise evaluation formula for `mp1Grid`. -/
@[grind =]
theorem mp1Grid_apply (i : Fin 4) : mp1Grid i = (![0, 3 / 10, 1 / 2, 1] : Fin 4 → ℝ) i := rfl

/-- Left endpoint identity `mp1Grid 0 = 0`. -/
@[grind =]
theorem mp1Grid_zero : mp1Grid 0 = 0 := rfl

/-- Right endpoint identity `mp1Grid (Fin.last 3) = 1`. -/
@[grind =]
theorem mp1Grid_last : mp1Grid (Fin.last 3) = 1 := rfl

/-- Strict monotonicity of the partition `mp1Grid`. -/
theorem strictMono_mp1Grid : StrictMono mp1Grid := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [mp1Grid_apply] at hij ⊢ <;> norm_num

/-- Explicit interior load node vector `![3 / 10, 1 / 2]` for Model Problem 1. -/
theorem interiorLoadNodes_mp1Grid : interiorLoadNodes mp1Grid = ![3 / 10, 1 / 2] := by
  ext j
  fin_cases j <;> simp [interiorLoadNodes_apply, mp1Grid_apply]

/-- Integral equation parameter `λ = 1 / 4` for Model Problem 1. -/
noncomputable def mp1Lam : ℝ := 1 / 4

/-- Definitional equation for `mp1Lam`. -/
theorem mp1Lam_def : mp1Lam = 1 / 4 := rfl

/-- Leading coefficient `a₀(t) = t ^ 2 + 1` for Model Problem 1. -/
def mp1A0 : ℝ → ℝ := fun t ↦ t ^ 2 + 1

/-- Function-level definitional equation for `mp1A0`. -/
theorem mp1A0_def : mp1A0 = fun t ↦ t ^ 2 + 1 := rfl

/-- Pointwise evaluation formula for `mp1A0`. -/
@[simp, grind =]
theorem mp1A0_apply (t : ℝ) : mp1A0 t = t ^ 2 + 1 := rfl

/-- Interior load coefficient functions `![1 - t ^ 3, t - 2]` for Model Problem 1. -/
def mp1A : Fin 2 → ℝ → ℝ := ![fun t ↦ 1 - t ^ 3, fun t ↦ t - 2]

/-- Function-level definitional equation for `mp1A`. -/
theorem mp1A_def : mp1A = ![fun t ↦ 1 - t ^ 3, fun t ↦ t - 2] := rfl

/-- Pointwise evaluation formula for `mp1A`. -/
@[simp, grind =]
theorem mp1A_apply (j : Fin 2) (t : ℝ) :
    mp1A j t = (![fun t ↦ 1 - t ^ 3, fun t ↦ t - 2] : Fin 2 → ℝ → ℝ) j t := rfl

/-- Evaluation of the first load coefficient `mp1A 0 t = 1 - t ^ 3`. -/
@[grind =]
theorem mp1A_zero (t : ℝ) : mp1A 0 t = 1 - t ^ 3 := rfl

/-- Evaluation of the second load coefficient `mp1A 1 t = t - 2`. -/
@[grind =]
theorem mp1A_one (t : ℝ) : mp1A 1 t = t - 2 := rfl

/-- Volterra kernel `K(t, s) = t - 2 * s ^ 2` for Model Problem 1. -/
def mp1Kernel : ℝ → ℝ → ℝ := fun t s ↦ t - 2 * s ^ 2

/-- Function-level definitional equation for `mp1Kernel`. -/
theorem mp1Kernel_def : mp1Kernel = fun t s ↦ t - 2 * s ^ 2 := rfl

/-- Pointwise evaluation formula for `mp1Kernel`. -/
@[simp, grind =]
theorem mp1Kernel_apply (t s : ℝ) : mp1Kernel t s = t - 2 * s ^ 2 := rfl

/-- Right-hand side forcing function `f(t)` for Model Problem 1. -/
noncomputable def mp1Forcing : ℝ → ℝ :=
  fun t ↦ (t ^ 2 + 1) * Real.cos t + (1 - t ^ 3) * Real.cos (3 / 10) +
    (t - 2) * Real.cos (1 / 2) + (t ^ 2 / 2) * Real.sin t - (t / 4) * Real.sin t +
    t * Real.cos t - Real.sin t

/-- Function-level definitional equation for `mp1Forcing`. -/
theorem mp1Forcing_def :
    mp1Forcing = fun t ↦ (t ^ 2 + 1) * Real.cos t + (1 - t ^ 3) * Real.cos (3 / 10) +
      (t - 2) * Real.cos (1 / 2) + (t ^ 2 / 2) * Real.sin t - (t / 4) * Real.sin t +
      t * Real.cos t - Real.sin t := rfl

/-- Pointwise evaluation formula for `mp1Forcing`. -/
@[simp, grind =]
theorem mp1Forcing_apply (t : ℝ) :
    mp1Forcing t = (t ^ 2 + 1) * Real.cos t + (1 - t ^ 3) * Real.cos (3 / 10) +
      (t - 2) * Real.cos (1 / 2) + (t ^ 2 / 2) * Real.sin t - (t / 4) * Real.sin t +
      t * Real.cos t - Real.sin t := rfl

/-- Exact continuous solution `x(t) = cos t` on `[0, 1]` for Model Problem 1. -/
noncomputable def mp1ExactSol : C(Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3)), ℝ) :=
  restrictIcc Real.continuous_cos.continuousOn

/-- Definitional characterization of `mp1ExactSol`. -/
theorem mp1ExactSol_def :
    mp1ExactSol = restrictIcc Real.continuous_cos.continuousOn := rfl

/-- Pointwise evaluation formula `mp1ExactSol t = Real.cos t.1`. -/
@[simp, grind =]
theorem mp1ExactSol_apply (t : Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3))) :
    mp1ExactSol t = Real.cos t.1 := rfl

/-- `C^2` regularity of the leading coefficient `mp1A0` on `[0, 1]`. -/
theorem contDiffOn_mp1A0 :
    ContDiffOn ℝ 2 mp1A0 (Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3))) := by
  rw [mp1A0_def]
  exact ((contDiff_id.pow 2).add contDiff_const).contDiffOn

/-- Nonvanishing of `mp1A0` throughout `[0, 1]`. -/
theorem mp1A0_ne_zero :
    ∀ t ∈ Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3)), mp1A0 t ≠ 0 := by
  intro t _
  rw [mp1A0_apply]
  nlinarith [sq_nonneg t]

/-- `C^2` regularity of each interior load coefficient `mp1A j` on `[0, 1]`. -/
theorem contDiffOn_mp1A :
    ∀ j, ContDiffOn ℝ 2 (mp1A j) (Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3))) := by
  intro j
  fin_cases j
  · change ContDiffOn ℝ 2 (fun t ↦ 1 - t ^ 3) _
    exact (contDiff_const.sub (contDiff_id.pow 3)).contDiffOn
  · change ContDiffOn ℝ 2 (fun t ↦ t - 2) _
    exact (contDiff_id.sub contDiff_const).contDiffOn

/-- Joint `C^2` regularity of `mp1Kernel` on `[0, 1] × [0, 1]`. -/
theorem contDiffOn_mp1Kernel :
    ContDiffOn ℝ 2 mp1Kernel.uncurry
      (Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3)) ×ˢ
        Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3))) := by
  change ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.1 - 2 * p.2 ^ 2) _
  exact (contDiff_fst.sub (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn

/-- `C^2` regularity of the forcing function `mp1Forcing` on `[0, 1]`. -/
theorem contDiffOn_mp1Forcing :
    ContDiffOn ℝ 2 mp1Forcing (Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3))) := by
  rw [mp1Forcing_def]
  have hcos : ContDiff ℝ 2 Real.cos := Real.contDiff_cos
  have hsin : ContDiff ℝ 2 Real.sin := Real.contDiff_sin
  have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ (t ^ 2 + 1) * Real.cos t) :=
    ((contDiff_id.pow 2).add contDiff_const).mul hcos
  have h2 : ContDiff ℝ 2 (fun t : ℝ ↦ (1 - t ^ 3) * Real.cos (3 / 10)) :=
    (contDiff_const.sub (contDiff_id.pow 3)).mul contDiff_const
  have h3 : ContDiff ℝ 2 (fun t : ℝ ↦ (t - 2) * Real.cos (1 / 2)) :=
    (contDiff_id.sub contDiff_const).mul contDiff_const
  have h4 : ContDiff ℝ 2 (fun t : ℝ ↦ (t ^ 2 / 2) * Real.sin t) :=
    (((contDiff_id.pow 2).div_const 2).mul hsin)
  have h5 : ContDiff ℝ 2 (fun t : ℝ ↦ (t / 4) * Real.sin t) :=
    ((contDiff_id.div_const 4).mul hsin)
  have h6 : ContDiff ℝ 2 (fun t : ℝ ↦ t * Real.cos t) := contDiff_id.mul hcos
  exact ((((((h1.add h2).add h3).add h4).sub h5).add h6).sub hsin).contDiffOn

/-- Closed-form Volterra integral of `(t - 2 * s ^ 2) * cos s` on `[0, t]` via the Fundamental
Theorem of Calculus. -/
theorem integral_mp1Kernel_mul_cos (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (t - 2 * s ^ 2) * Real.cos s =
      t * Real.sin t - 2 * t ^ 2 * Real.sin t - 4 * t * Real.cos t + 4 * Real.sin t := by
  let F : ℝ → ℝ :=
    fun s ↦ t * Real.sin s - (2 * s ^ 2 * Real.sin s + 4 * s * Real.cos s - 4 * Real.sin s)
  have hderiv : ∀ s : ℝ, HasDerivAt F ((t - 2 * s ^ 2) * Real.cos s) s := by
    intro s
    have hd1 : HasDerivAt (fun x : ℝ ↦ t * Real.sin x) (t * Real.cos s) s :=
      (Real.hasDerivAt_sin s).const_mul t
    have hsq : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * s) s := by
      have h := (hasDerivAt_pow 2 s).const_mul (2 : ℝ)
      exact h.congr_deriv (by norm_num; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 * Real.sin x)
        (4 * s * Real.sin s + 2 * s ^ 2 * Real.cos s) s :=
      hsq.mul (Real.hasDerivAt_sin s)
    have hlin : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 s := by
      have h := (hasDerivAt_id s).const_mul (4 : ℝ)
      exact h.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun x : ℝ ↦ 4 * x * Real.cos x)
        (4 * Real.cos s + 4 * s * (-Real.sin s)) s :=
      hlin.mul (Real.hasDerivAt_cos s)
    have hd4 : HasDerivAt (fun x : ℝ ↦ 4 * Real.sin x) (4 * Real.cos s) s :=
      (Real.hasDerivAt_sin s).const_mul 4
    have hF := hd1.sub ((hd2.add hd3).sub hd4)
    exact hF.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s ↦ (t - 2 * s ^ 2) * Real.cos s) volume 0 t :=
    ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).mul
      Real.continuous_cos).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint]
  dsimp only [F]
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), Real.sin_zero, Real.cos_zero]
  ring

/-- Verification that `x(t) = cos t` solves Model Problem 1 on `[0, 1]`. -/
theorem isLVIESolution_mp1ExactSol :
    IsLVIESolution (strictMono_mp1Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
      (interiorLoadNodes mp1Grid) mp1A0 mp1A mp1Kernel mp1Forcing mp1Lam mp1ExactSol := by
  have ht₀T : mp1Grid 0 ≤ mp1Grid (Fin.last 3) :=
    (strictMono_mp1Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
  rw [isLVIESolution_iff_of_mem_Icc fun j ↦ interiorLoadNodes_mem_Icc strictMono_mp1Grid j]
  intro t
  have hsub : uIcc (mp1Grid 0) t.1 ⊆ Icc (mp1Grid 0) (mp1Grid (Fin.last 3)) :=
    uIcc_of_le t.2.1 ▸ Icc_subset_Icc_right t.2.2
  have hint_congr :
      (∫ s in mp1Grid 0..t.1, mp1Kernel t.1 s * IccExtend ht₀T mp1ExactSol s) =
        ∫ s in (0 : ℝ)..t.1, (t.1 - 2 * s ^ 2) * Real.cos s := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans
      (congrArg (fun a ↦ ∫ s in a..t.1, (t.1 - 2 * s ^ 2) * Real.cos s) mp1Grid_zero)
    rw [mp1ExactSol_def, iccExtend_restrictIcc ht₀T Real.continuous_cos.continuousOn (hsub hs),
      mp1Kernel_apply]
  rw [hint_congr, integral_mp1Kernel_mul_cos t.1, Fin.sum_univ_two]
  simp only [interiorLoadNodes_mp1Grid, Matrix.cons_val_zero, Matrix.cons_val_one,
    mp1ExactSol_apply, mp1A0_apply, mp1A_zero, mp1A_one, mp1Lam_def, mp1Forcing_apply]
  ring

/-- Quantitative lower bound `(7 / 10 : ℝ) < det` on the normalized load matrix for Model Problem 1
at `λ = 0`. -/
theorem det_normalizedLoadMatrix_mp1_zero_gt :
    (7 / 10 : ℝ) <
      (normalizedLoadMatrix (mp1Grid 0) (interiorLoadNodes mp1Grid)
        mp1A0 mp1A mp1Kernel 0).det := by
  let A0 := normalizedLoadMatrix (mp1Grid 0) (interiorLoadNodes mp1Grid) mp1A0 mp1A mp1Kernel 0
  have h00 : A0 0 0 = 2063 / 1090 := by
    simp only [A0, normalizedLoadMatrix_apply, resolventTransform_zero_lam, ↓reduceIte,
      interiorLoadNodes_mp1Grid, Matrix.cons_val_zero, mp1A_zero, mp1A0_apply]
    norm_num
  have h01 : A0 0 1 = -170 / 109 := by
    simp only [A0, normalizedLoadMatrix_apply, resolventTransform_zero_lam,
      Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte, zero_add,
      interiorLoadNodes_mp1Grid, Matrix.cons_val_zero, mp1A_one, mp1A0_apply]
    norm_num
  have h10 : A0 1 0 = 7 / 10 := by
    simp only [A0, normalizedLoadMatrix_apply, resolventTransform_zero_lam,
      Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, zero_add,
      interiorLoadNodes_mp1Grid, Matrix.cons_val_one, mp1A_zero, mp1A0_apply]
    norm_num
  have h11 : A0 1 1 = -1 / 5 := by
    simp only [A0, normalizedLoadMatrix_apply, resolventTransform_zero_lam, ↓reduceIte,
      interiorLoadNodes_mp1Grid, Matrix.cons_val_one, mp1A_one, mp1A0_apply]
    norm_num
  change (7 / 10 : ℝ) < A0.det
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  norm_num

/-- Nonsingularity of the normalized load matrix for Model Problem 1 at `λ = 0`. -/
theorem det_normalizedLoadMatrix_mp1_zero_ne_zero :
    (normalizedLoadMatrix (mp1Grid 0) (interiorLoadNodes mp1Grid)
      mp1A0 mp1A mp1Kernel 0).det ≠ 0 :=
  (lt_trans (by norm_num : (0 : ℝ) < 7 / 10) det_normalizedLoadMatrix_mp1_zero_gt).ne'

/-- Quantitative lower bound `(1 / 4 : ℝ) < det` on the normalized load matrix for Model Problem 1
at `λ = 1 / 4`, proved via causal Volterra resolvent bounds. -/
theorem det_normalizedLoadMatrix_mp1_gt :
    (1 / 4 : ℝ) <
      (normalizedLoadMatrix (mp1Grid 0) (interiorLoadNodes mp1Grid)
        mp1A0 mp1A mp1Kernel mp1Lam).det := by
  let tNodes := interiorLoadNodes mp1Grid
  let A := normalizedLoadMatrix (mp1Grid 0) tNodes mp1A0 mp1A mp1Kernel mp1Lam
  let A0 := normalizedLoadMatrix (mp1Grid 0) tNodes mp1A0 mp1A mp1Kernel 0
  have htNodes : ∀ i, tNodes i ∈ Icc (mp1Grid 0) (mp1Grid (Fin.last 3)) :=
    interiorLoadNodes_mem_Icc strictMono_mp1Grid
  have ht0 : tNodes 0 = 3 / 10 := by
    simp [tNodes, interiorLoadNodes_mp1Grid]
  have ht1 : tNodes 1 = 1 / 2 := by
    simp [tNodes, interiorLoadNodes_mp1Grid]
  have ha₀_cont : ContinuousOn mp1A0 (Icc (mp1Grid 0) (mp1Grid (Fin.last 3))) :=
    contDiffOn_mp1A0.continuousOn
  have hK_cont : ContinuousOn mp1Kernel.uncurry
      (Icc (mp1Grid 0) (mp1Grid (Fin.last 3)) ×ˢ Icc (mp1Grid 0) (mp1Grid (Fin.last 3))) :=
    contDiffOn_mp1Kernel.continuousOn
  have hKM_half : ∀ u ∈ Icc (mp1Grid 0) (1 / 2 : ℝ), ∀ v ∈ Icc (mp1Grid 0) (1 / 2 : ℝ),
      |mp1Kernel u v / mp1A0 u| ≤ 1 / 2 := by
    intro u hu v hv
    rw [mp1Grid_zero] at hu hv
    have ha : (1 : ℝ) ≤ u ^ 2 + 1 := by nlinarith [sq_nonneg u]
    rw [mp1Kernel_apply, mp1A0_apply, abs_div, abs_of_pos (by linarith : (0 : ℝ) < u ^ 2 + 1)]
    have hv2 : v ^ 2 ≤ 1 / 4 := by nlinarith [hv.1, hv.2]
    have hk : |u - 2 * v ^ 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hu.1, hv2], by linarith [hu.2, sq_nonneg v]⟩
    exact (div_le_div_of_nonneg_right hk (by linarith)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hg0_half : ∀ s ∈ Icc (mp1Grid 0) (1 / 2 : ℝ), |mp1A 0 s / mp1A0 s| ≤ 1 := by
    intro s hs
    rw [mp1Grid_zero] at hs
    have hden : (1 : ℝ) ≤ s ^ 2 + 1 := by nlinarith [sq_nonneg s]
    rw [mp1A_zero, mp1A0_apply, abs_div, abs_of_pos (by linarith : (0 : ℝ) < s ^ 2 + 1)]
    have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs.1 3
    have hs3_ub : s ^ 3 ≤ 1 / 8 := by nlinarith [hs.1, hs.2, sq_nonneg s]
    have hnum : |1 - s ^ 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
      ((div_le_one (by linarith)).mpr hden)
  have hg1_half : ∀ s ∈ Icc (mp1Grid 0) (1 / 2 : ℝ), |mp1A 1 s / mp1A0 s| ≤ 2 := by
    intro s hs
    rw [mp1Grid_zero] at hs
    have hden : (1 : ℝ) ≤ s ^ 2 + 1 := by nlinarith [sq_nonneg s]
    rw [mp1A_one, mp1A0_apply, abs_div, abs_of_pos (by linarith : (0 : ℝ) < s ^ 2 + 1)]
    have hnum : |s - 2| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hsub30 : Icc (mp1Grid 0) (tNodes 0) ⊆ Icc (mp1Grid 0) (1 / 2 : ℝ) :=
    Icc_subset_Icc_right (by rw [ht0]; norm_num)
  have hsub50 : Icc (mp1Grid 0) (tNodes 1) ⊆ Icc (mp1Grid 0) (1 / 2 : ℝ) :=
    Icc_subset_Icc_right ht1.le
  have herr00 : |A 0 0 - A0 0 0| ≤ 3 / 77 := by
    refine abs_normalizedLoadMatrix_sub_zero_le_bound htNodes ha₀_cont mp1A0_ne_zero hK_cont
      (fun u hu v hv ↦ hKM_half u (hsub30 hu) v (hsub30 hv))
      (fun s hs ↦ hg0_half s (hsub30 hs)) mp1Lam ?_ ?_
    · rw [mp1Lam_def, ht0, mp1Grid_zero]; norm_num
    · rw [mp1Lam_def, ht0, mp1Grid_zero]; norm_num
  have herr01 : |A 0 1 - A0 0 1| ≤ 6 / 77 := by
    refine abs_normalizedLoadMatrix_sub_zero_le_bound htNodes ha₀_cont mp1A0_ne_zero hK_cont
      (fun u hu v hv ↦ hKM_half u (hsub30 hu) v (hsub30 hv))
      (fun s hs ↦ hg1_half s (hsub30 hs)) mp1Lam ?_ ?_
    · rw [mp1Lam_def, ht0, mp1Grid_zero]; norm_num
    · rw [mp1Lam_def, ht0, mp1Grid_zero]; norm_num
  have herr10 : |A 1 0 - A0 1 0| ≤ 1 / 15 := by
    refine abs_normalizedLoadMatrix_sub_zero_le_bound htNodes ha₀_cont mp1A0_ne_zero hK_cont
      (fun u hu v hv ↦ hKM_half u (hsub50 hu) v (hsub50 hv))
      (fun s hs ↦ hg0_half s (hsub50 hs)) mp1Lam ?_ ?_
    · rw [mp1Lam_def, ht1, mp1Grid_zero]; norm_num
    · rw [mp1Lam_def, ht1, mp1Grid_zero]; norm_num
  have herr11 : |A 1 1 - A0 1 1| ≤ 2 / 15 := by
    refine abs_normalizedLoadMatrix_sub_zero_le_bound htNodes ha₀_cont mp1A0_ne_zero hK_cont
      (fun u hu v hv ↦ hKM_half u (hsub50 hu) v (hsub50 hv))
      (fun s hs ↦ hg1_half s (hsub50 hs)) mp1Lam ?_ ?_
    · rw [mp1Lam_def, ht1, mp1Grid_zero]; norm_num
    · rw [mp1Lam_def, ht1, mp1Grid_zero]; norm_num
  have hA00_0 : A0 0 0 = 2063 / 1090 := by
    simp only [A0, tNodes, normalizedLoadMatrix_apply, resolventTransform_zero_lam, ↓reduceIte,
      interiorLoadNodes_mp1Grid, Matrix.cons_val_zero, mp1A_zero, mp1A0_apply]
    norm_num
  have hA01_0 : A0 0 1 = -170 / 109 := by
    simp only [A0, tNodes, normalizedLoadMatrix_apply, resolventTransform_zero_lam,
      Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte, zero_add,
      interiorLoadNodes_mp1Grid, Matrix.cons_val_zero, mp1A_one, mp1A0_apply]
    norm_num
  have hA10_0 : A0 1 0 = 7 / 10 := by
    simp only [A0, tNodes, normalizedLoadMatrix_apply, resolventTransform_zero_lam,
      Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, zero_add,
      interiorLoadNodes_mp1Grid, Matrix.cons_val_one, mp1A_zero, mp1A0_apply]
    norm_num
  have hA11_0 : A0 1 1 = -1 / 5 := by
    simp only [A0, tNodes, normalizedLoadMatrix_apply, resolventTransform_zero_lam, ↓reduceIte,
      interiorLoadNodes_mp1Grid, Matrix.cons_val_one, mp1A_one, mp1A0_apply]
    norm_num
  rw [hA00_0, abs_le] at herr00
  rw [hA01_0, abs_le] at herr01
  rw [hA10_0, abs_le] at herr10
  rw [hA11_0, abs_le] at herr11
  change (1 / 4 : ℝ) < A.det
  rw [Matrix.det_fin_two]
  have hprod1 : -(2063 / 1090 + 3 / 77) * (1 / 3) ≤ A 0 0 * A 1 1 := by nlinarith
  have hprod2 : (170 / 109 - 6 / 77) * (19 / 30) ≤ -(A 0 1 * A 1 0) := by nlinarith
  linarith

/-- Nonsingularity of the normalized load matrix for Model Problem 1 at `λ = 1 / 4`. -/
theorem det_normalizedLoadMatrix_mp1_ne_zero :
    (normalizedLoadMatrix (mp1Grid 0) (interiorLoadNodes mp1Grid)
      mp1A0 mp1A mp1Kernel mp1Lam).det ≠ 0 :=
  (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) det_normalizedLoadMatrix_mp1_gt).ne'

/-- Existence and uniqueness of a continuous solution in `C([0, 1], ℝ)` for Model Problem 1. -/
theorem existsUnique_isLVIESolution_mp1 :
    ∃! x : C(Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3)), ℝ),
      IsLVIESolution (strictMono_mp1Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
        (interiorLoadNodes mp1Grid) mp1A0 mp1A mp1Kernel mp1Forcing mp1Lam x :=
  existsUnique_isLVIESolution_of_det_ne_zero
    (strictMono_mp1Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
    (interiorLoadNodes_mem_Icc strictMono_mp1Grid)
    contDiffOn_mp1A0.continuousOn mp1A0_ne_zero
    (fun j ↦ (contDiffOn_mp1A j).continuousOn)
    contDiffOn_mp1Kernel.continuousOn
    contDiffOn_mp1Forcing.continuousOn
    det_normalizedLoadMatrix_mp1_ne_zero

/-- Uniqueness identification for Model Problem 1: every continuous solution on `[0, 1]` equals
`mp1ExactSol` (`x(t) = cos t`). -/
theorem mp1_unique_eq_cos
    (x : C(Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3)), ℝ))
    (hx : IsLVIESolution (strictMono_mp1Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
      (interiorLoadNodes mp1Grid) mp1A0 mp1A mp1Kernel mp1Forcing mp1Lam x) :
    x = mp1ExactSol :=
  existsUnique_isLVIESolution_mp1.unique hx isLVIESolution_mp1ExactSol

/-- Small-parameter unique solvability around `λ = 0` for Model Problem 1, deduced from
nonsingularity at `λ = 0`. -/
theorem exists_pos_forall_existsUnique_isLVIESolution_mp1 :
    ∃ δ > 0, ∀ lam : ℝ, |lam| < δ →
      (normalizedLoadMatrix (mp1Grid 0) (interiorLoadNodes mp1Grid)
        mp1A0 mp1A mp1Kernel lam).det ≠ 0 ∧
      ∃! x : C(Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3)), ℝ),
        IsLVIESolution (strictMono_mp1Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
          (interiorLoadNodes mp1Grid) mp1A0 mp1A mp1Kernel mp1Forcing lam x := by
  have ht₀T : mp1Grid 0 ≤ mp1Grid (Fin.last 3) :=
    (strictMono_mp1Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_existsUnique_isLVIESolution_one ht₀T
    (interiorLoadNodes_mem_Icc strictMono_mp1Grid)
    (fun j ↦ continuousOn_div_a0 (contDiffOn_mp1A j).continuousOn
      contDiffOn_mp1A0.continuousOn mp1A0_ne_zero)
    (continuousOn_kernel_div_a0 contDiffOn_mp1Kernel.continuousOn
      contDiffOn_mp1A0.continuousOn mp1A0_ne_zero)
    (continuousOn_div_a0 contDiffOn_mp1Forcing.continuousOn
      contDiffOn_mp1A0.continuousOn mp1A0_ne_zero)
    det_normalizedLoadMatrix_mp1_zero_ne_zero
  refine ⟨δ, hδ_pos, fun lam hlam ↦ ?_⟩
  obtain ⟨hdet, _, huniq, _⟩ := hδ lam hlam
  refine ⟨hdet, ?_⟩
  simpa only [isLVIESolution_iff_div_a0 ht₀T (interiorLoadNodes mp1Grid) mp1A0_ne_zero
    mp1A mp1Kernel mp1Forcing lam] using huniq

/-- Automatic `C^2` regularity on `[0, 1]` of every continuous solution to Model Problem 1. -/
theorem contDiffOn_two_iccExtend_mp1_of_isLVIESolution (lam : ℝ)
    {x : C(Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3)), ℝ)}
    (hx : IsLVIESolution (strictMono_mp1Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
      (interiorLoadNodes mp1Grid) mp1A0 mp1A mp1Kernel mp1Forcing lam x) :
    ContDiffOn ℝ 2
      (IccExtend (strictMono_mp1Grid (by decide : (0 : Fin 4) < Fin.last 3)).le x)
      (Set.Icc (mp1Grid 0) (mp1Grid (Fin.last 3))) :=
  contDiffOn_two_iccExtend_of_isLVIESolution
    (strictMono_mp1Grid (by decide : (0 : Fin 4) < Fin.last 3))
    (interiorLoadNodes mp1Grid) contDiffOn_mp1A0 mp1A0_ne_zero contDiffOn_mp1A
    contDiffOn_mp1Kernel contDiffOn_mp1Forcing lam hx

/-! ### 3. Model Problem 2: Data, Smoothness, Exact Solution, and Uniqueness -/

/-- Partition of `[0, 1]` for Model Problem 2 (`m = 3`): `0 < 3/10 < 1/2 < 1`. -/
noncomputable def mp2Grid : Fin 4 → ℝ := ![0, 3 / 10, 1 / 2, 1]

/-- Definitional equation for `mp2Grid`. -/
theorem mp2Grid_def : mp2Grid = ![0, 3 / 10, 1 / 2, 1] := rfl

/-- Entrywise evaluation formula for `mp2Grid`. -/
@[grind =]
theorem mp2Grid_apply (i : Fin 4) : mp2Grid i = (![0, 3 / 10, 1 / 2, 1] : Fin 4 → ℝ) i := rfl

/-- Left endpoint identity `mp2Grid 0 = 0`. -/
@[grind =]
theorem mp2Grid_zero : mp2Grid 0 = 0 := rfl

/-- Right endpoint identity `mp2Grid (Fin.last 3) = 1`. -/
@[grind =]
theorem mp2Grid_last : mp2Grid (Fin.last 3) = 1 := rfl

/-- Strict monotonicity of the partition `mp2Grid`. -/
theorem strictMono_mp2Grid : StrictMono mp2Grid := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [mp2Grid_apply] at hij ⊢ <;> norm_num

/-- Explicit interior load node vector `![3 / 10, 1 / 2]` for Model Problem 2. -/
theorem interiorLoadNodes_mp2Grid : interiorLoadNodes mp2Grid = ![3 / 10, 1 / 2] := by
  ext j
  fin_cases j <;> simp [interiorLoadNodes_apply, mp2Grid_apply]

/-- Integral equation parameter `λ = 1 / 6` for Model Problem 2. -/
noncomputable def mp2Lam : ℝ := 1 / 6

/-- Definitional equation for `mp2Lam`. -/
theorem mp2Lam_def : mp2Lam = 1 / 6 := rfl

/-- Leading coefficient `a₀(t) = (2 + t) / 3` for Model Problem 2. -/
noncomputable def mp2A0 : ℝ → ℝ := fun t ↦ (2 + t) / 3

/-- Function-level definitional equation for `mp2A0`. -/
theorem mp2A0_def : mp2A0 = fun t ↦ (2 + t) / 3 := rfl

/-- Pointwise evaluation formula for `mp2A0`. -/
@[simp, grind =]
theorem mp2A0_apply (t : ℝ) : mp2A0 t = (2 + t) / 3 := rfl

/-- Interior load coefficient functions `![t ^ 3 - 1 / 2, 2 * t - t ^ 2]` for Model Problem 2.
-/
noncomputable def mp2A : Fin 2 → ℝ → ℝ := ![fun t ↦ t ^ 3 - 1 / 2, fun t ↦ 2 * t - t ^ 2]

/-- Function-level definitional equation for `mp2A`. -/
theorem mp2A_def : mp2A = ![fun t ↦ t ^ 3 - 1 / 2, fun t ↦ 2 * t - t ^ 2] := rfl

/-- Pointwise evaluation formula for `mp2A`. -/
@[simp, grind =]
theorem mp2A_apply (j : Fin 2) (t : ℝ) :
    mp2A j t = (![fun t ↦ t ^ 3 - 1 / 2, fun t ↦ 2 * t - t ^ 2] : Fin 2 → ℝ → ℝ) j t := rfl

/-- Evaluation of the first load coefficient `mp2A 0 t = t ^ 3 - 1 / 2`. -/
@[grind =]
theorem mp2A_zero (t : ℝ) : mp2A 0 t = t ^ 3 - 1 / 2 := rfl

/-- Evaluation of the second load coefficient `mp2A 1 t = 2 * t - t ^ 2`. -/
@[grind =]
theorem mp2A_one (t : ℝ) : mp2A 1 t = 2 * t - t ^ 2 := rfl

/-- Volterra kernel `K(t, s) = t - 2 * s ^ 2` for Model Problem 2. -/
def mp2Kernel : ℝ → ℝ → ℝ := fun t s ↦ t - 2 * s ^ 2

/-- Function-level definitional equation for `mp2Kernel`. -/
theorem mp2Kernel_def : mp2Kernel = fun t s ↦ t - 2 * s ^ 2 := rfl

/-- Pointwise evaluation formula for `mp2Kernel`. -/
@[simp, grind =]
theorem mp2Kernel_apply (t s : ℝ) : mp2Kernel t s = t - 2 * s ^ 2 := rfl

/-- Right-hand side forcing function `f(t)` for Model Problem 2. -/
noncomputable def mp2Forcing : ℝ → ℝ :=
  fun t ↦ ((2 + t) / 3) * Real.exp t + (t ^ 3 - 1 / 2) * Real.exp (3 / 10) +
    (2 * t - t ^ 2) * Real.exp (1 / 2) + (Real.exp t * t ^ 2) / 3 -
    (5 * t * Real.exp t) / 6 + (2 * Real.exp t) / 3 + t / 6 - 2 / 3

/-- Function-level definitional equation for `mp2Forcing`. -/
theorem mp2Forcing_def :
    mp2Forcing = fun t ↦ ((2 + t) / 3) * Real.exp t + (t ^ 3 - 1 / 2) * Real.exp (3 / 10) +
      (2 * t - t ^ 2) * Real.exp (1 / 2) + (Real.exp t * t ^ 2) / 3 -
      (5 * t * Real.exp t) / 6 + (2 * Real.exp t) / 3 + t / 6 - 2 / 3 := rfl

/-- Pointwise evaluation formula for `mp2Forcing`. -/
@[simp, grind =]
theorem mp2Forcing_apply (t : ℝ) :
    mp2Forcing t = ((2 + t) / 3) * Real.exp t + (t ^ 3 - 1 / 2) * Real.exp (3 / 10) +
      (2 * t - t ^ 2) * Real.exp (1 / 2) + (Real.exp t * t ^ 2) / 3 -
      (5 * t * Real.exp t) / 6 + (2 * Real.exp t) / 3 + t / 6 - 2 / 3 := rfl

/-- Exact continuous solution `x(t) = exp t` on `[0, 1]` for Model Problem 2. -/
noncomputable def mp2ExactSol : C(Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3)), ℝ) :=
  restrictIcc Real.continuous_exp.continuousOn

/-- Definitional characterization of `mp2ExactSol`. -/
theorem mp2ExactSol_def :
    mp2ExactSol = restrictIcc Real.continuous_exp.continuousOn := rfl

/-- Pointwise evaluation formula `mp2ExactSol t = Real.exp t.1`. -/
@[simp, grind =]
theorem mp2ExactSol_apply (t : Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3))) :
    mp2ExactSol t = Real.exp t.1 := rfl

/-- `C^2` regularity of the leading coefficient `mp2A0` on `[0, 1]`. -/
theorem contDiffOn_mp2A0 :
    ContDiffOn ℝ 2 mp2A0 (Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3))) := by
  rw [mp2A0_def]
  exact ((contDiff_const.add contDiff_id).div_const 3).contDiffOn

/-- Nonvanishing of `mp2A0` throughout `[0, 1]`. -/
theorem mp2A0_ne_zero :
    ∀ t ∈ Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3)), mp2A0 t ≠ 0 := by
  intro t ht
  rw [mp2Grid_zero, mp2Grid_last] at ht
  rw [mp2A0_apply]
  linarith [ht.1]

/-- `C^2` regularity of each interior load coefficient `mp2A j` on `[0, 1]`. -/
theorem contDiffOn_mp2A :
    ∀ j, ContDiffOn ℝ 2 (mp2A j) (Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3))) := by
  intro j
  fin_cases j
  · change ContDiffOn ℝ 2 (fun t ↦ t ^ 3 - 1 / 2) _
    exact ((contDiff_id.pow 3).sub contDiff_const).contDiffOn
  · change ContDiffOn ℝ 2 (fun t ↦ 2 * t - t ^ 2) _
    exact ((contDiff_const.mul contDiff_id).sub (contDiff_id.pow 2)).contDiffOn

/-- Joint `C^2` regularity of `mp2Kernel` on `[0, 1] × [0, 1]`. -/
theorem contDiffOn_mp2Kernel :
    ContDiffOn ℝ 2 mp2Kernel.uncurry
      (Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3)) ×ˢ
        Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3))) := by
  change ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.1 - 2 * p.2 ^ 2) _
  exact (contDiff_fst.sub (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn

/-- `C^2` regularity of the forcing function `mp2Forcing` on `[0, 1]`. -/
theorem contDiffOn_mp2Forcing :
    ContDiffOn ℝ 2 mp2Forcing (Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3))) := by
  rw [mp2Forcing_def]
  have hexp : ContDiff ℝ 2 Real.exp := Real.contDiff_exp
  have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ ((2 + t) / 3) * Real.exp t) :=
    ((contDiff_const.add contDiff_id).div_const 3).mul hexp
  have h2 : ContDiff ℝ 2 (fun t : ℝ ↦ (t ^ 3 - 1 / 2) * Real.exp (3 / 10)) :=
    ((contDiff_id.pow 3).sub contDiff_const).mul contDiff_const
  have h3 : ContDiff ℝ 2 (fun t : ℝ ↦ (2 * t - t ^ 2) * Real.exp (1 / 2)) :=
    ((contDiff_const.mul contDiff_id).sub (contDiff_id.pow 2)).mul contDiff_const
  have h4 : ContDiff ℝ 2 (fun t : ℝ ↦ (Real.exp t * t ^ 2) / 3) :=
    (hexp.mul (contDiff_id.pow 2)).div_const 3
  have h5 : ContDiff ℝ 2 (fun t : ℝ ↦ (5 * t * Real.exp t) / 6) :=
    ((contDiff_const.mul contDiff_id).mul hexp).div_const 6
  have h6 : ContDiff ℝ 2 (fun t : ℝ ↦ (2 * Real.exp t) / 3) :=
    (contDiff_const.mul hexp).div_const 3
  have h7 : ContDiff ℝ 2 (fun t : ℝ ↦ t / 6) := contDiff_id.div_const 6
  exact (((((((h1.add h2).add h3).add h4).sub h5).add h6).add h7).sub contDiff_const).contDiffOn

/-- Closed-form Volterra integral of `(t - 2 * s ^ 2) * exp s` on `[0, t]` via the Fundamental
Theorem of Calculus. -/
theorem integral_mp2Kernel_mul_exp (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (t - 2 * s ^ 2) * Real.exp s =
      -2 * t ^ 2 * Real.exp t + 5 * t * Real.exp t - 4 * Real.exp t - t + 4 := by
  let F : ℝ → ℝ := fun s ↦ t * Real.exp s - 2 * Real.exp s * (s ^ 2 - 2 * s + 2)
  have hderiv : ∀ s : ℝ, HasDerivAt F ((t - 2 * s ^ 2) * Real.exp s) s := by
    intro s
    have hd1 : HasDerivAt (fun x : ℝ ↦ t * Real.exp x) (t * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul t
    have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2 * x + 2) (2 * s - 2) s := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s)
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      exact ((hsq.sub hlin).add (hasDerivAt_const s 2)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.exp x * (x ^ 2 - 2 * x + 2))
        (2 * Real.exp s * (s ^ 2 - 2 * s + 2) + 2 * Real.exp s * (2 * s - 2)) s :=
      ((Real.hasDerivAt_exp s).const_mul 2).mul hpoly
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s ↦ (t - 2 * s ^ 2) * Real.exp s) volume 0 t :=
    ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).mul
      Real.continuous_exp).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint]
  dsimp only [F]
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero]
  ring

/-- Verification that `x(t) = exp t` solves Model Problem 2 on `[0, 1]`. -/
theorem isLVIESolution_mp2ExactSol :
    IsLVIESolution (strictMono_mp2Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
      (interiorLoadNodes mp2Grid) mp2A0 mp2A mp2Kernel mp2Forcing mp2Lam mp2ExactSol := by
  have ht₀T : mp2Grid 0 ≤ mp2Grid (Fin.last 3) :=
    (strictMono_mp2Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
  rw [isLVIESolution_iff_of_mem_Icc fun j ↦ interiorLoadNodes_mem_Icc strictMono_mp2Grid j]
  intro t
  have hsub : uIcc (mp2Grid 0) t.1 ⊆ Icc (mp2Grid 0) (mp2Grid (Fin.last 3)) :=
    uIcc_of_le t.2.1 ▸ Icc_subset_Icc_right t.2.2
  have hint_congr :
      (∫ s in mp2Grid 0..t.1, mp2Kernel t.1 s * IccExtend ht₀T mp2ExactSol s) =
        ∫ s in (0 : ℝ)..t.1, (t.1 - 2 * s ^ 2) * Real.exp s := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans
      (congrArg (fun a ↦ ∫ s in a..t.1, (t.1 - 2 * s ^ 2) * Real.exp s) mp2Grid_zero)
    rw [mp2ExactSol_def, iccExtend_restrictIcc ht₀T Real.continuous_exp.continuousOn (hsub hs),
      mp2Kernel_apply]
  rw [hint_congr, integral_mp2Kernel_mul_exp t.1, Fin.sum_univ_two]
  simp only [interiorLoadNodes_mp2Grid, Matrix.cons_val_zero, Matrix.cons_val_one,
    mp2ExactSol_apply, mp2A0_apply, mp2A_zero, mp2A_one, mp2Lam_def, mp2Forcing_apply]
  ring

/-- Quantitative lower bound `(1 : ℝ) < det` on the normalized load matrix for Model Problem 2
at `λ = 0`. -/
theorem det_normalizedLoadMatrix_mp2_zero_gt :
    (1 : ℝ) <
      (normalizedLoadMatrix (mp2Grid 0) (interiorLoadNodes mp2Grid)
        mp2A0 mp2A mp2Kernel 0).det := by
  let A0 := normalizedLoadMatrix (mp2Grid 0) (interiorLoadNodes mp2Grid) mp2A0 mp2A mp2Kernel 0
  have h00 : A0 0 0 = 881 / 2300 := by
    simp only [A0, normalizedLoadMatrix_apply, resolventTransform_zero_lam, ↓reduceIte,
      interiorLoadNodes_mp2Grid, Matrix.cons_val_zero, mp2A_zero, mp2A0_apply]
    norm_num
  have h01 : A0 0 1 = 153 / 230 := by
    simp only [A0, normalizedLoadMatrix_apply, resolventTransform_zero_lam,
      Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte, zero_add,
      interiorLoadNodes_mp2Grid, Matrix.cons_val_zero, mp2A_one, mp2A0_apply]
    norm_num
  have h10 : A0 1 0 = -9 / 20 := by
    simp only [A0, normalizedLoadMatrix_apply, resolventTransform_zero_lam,
      Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, zero_add,
      interiorLoadNodes_mp2Grid, Matrix.cons_val_one, mp2A_zero, mp2A0_apply]
    norm_num
  have h11 : A0 1 1 = 19 / 10 := by
    simp only [A0, normalizedLoadMatrix_apply, resolventTransform_zero_lam, ↓reduceIte,
      interiorLoadNodes_mp2Grid, Matrix.cons_val_one, mp2A_one, mp2A0_apply]
    norm_num
  change (1 : ℝ) < A0.det
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  norm_num

/-- Nonsingularity of the normalized load matrix for Model Problem 2 at `λ = 0`. -/
theorem det_normalizedLoadMatrix_mp2_zero_ne_zero :
    (normalizedLoadMatrix (mp2Grid 0) (interiorLoadNodes mp2Grid)
      mp2A0 mp2A mp2Kernel 0).det ≠ 0 :=
  (lt_trans zero_lt_one det_normalizedLoadMatrix_mp2_zero_gt).ne'

/-- Quantitative lower bound `(4 / 5 : ℝ) < det` on the normalized load matrix for Model Problem 2
at `λ = 1 / 6`, proved via causal Volterra resolvent bounds. -/
theorem det_normalizedLoadMatrix_mp2_gt :
    (4 / 5 : ℝ) <
      (normalizedLoadMatrix (mp2Grid 0) (interiorLoadNodes mp2Grid)
        mp2A0 mp2A mp2Kernel mp2Lam).det := by
  let tNodes := interiorLoadNodes mp2Grid
  let A := normalizedLoadMatrix (mp2Grid 0) tNodes mp2A0 mp2A mp2Kernel mp2Lam
  let A0 := normalizedLoadMatrix (mp2Grid 0) tNodes mp2A0 mp2A mp2Kernel 0
  have htNodes : ∀ i, tNodes i ∈ Icc (mp2Grid 0) (mp2Grid (Fin.last 3)) :=
    interiorLoadNodes_mem_Icc strictMono_mp2Grid
  have ht0 : tNodes 0 = 3 / 10 := by
    simp [tNodes, interiorLoadNodes_mp2Grid]
  have ht1 : tNodes 1 = 1 / 2 := by
    simp [tNodes, interiorLoadNodes_mp2Grid]
  have ha₀_cont : ContinuousOn mp2A0 (Icc (mp2Grid 0) (mp2Grid (Fin.last 3))) :=
    contDiffOn_mp2A0.continuousOn
  have hK_cont : ContinuousOn mp2Kernel.uncurry
      (Icc (mp2Grid 0) (mp2Grid (Fin.last 3)) ×ˢ Icc (mp2Grid 0) (mp2Grid (Fin.last 3))) :=
    contDiffOn_mp2Kernel.continuousOn
  have hKM_half : ∀ u ∈ Icc (mp2Grid 0) (1 / 2 : ℝ), ∀ v ∈ Icc (mp2Grid 0) (1 / 2 : ℝ),
      |mp2Kernel u v / mp2A0 u| ≤ 3 / 4 := by
    intro u hu v hv
    rw [mp2Grid_zero] at hu hv
    have ha : (2 / 3 : ℝ) ≤ (2 + u) / 3 := by linarith [hu.1]
    rw [mp2Kernel_apply, mp2A0_apply, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (2 + u) / 3)]
    have hv2 : v ^ 2 ≤ 1 / 4 := by nlinarith [hv.1, hv.2]
    have hk : |u - 2 * v ^ 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hu.1, hv2], by linarith [hu.2, sq_nonneg v]⟩
    exact (div_le_div_of_nonneg_right hk (by linarith)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hg0_half : ∀ s ∈ Icc (mp2Grid 0) (1 / 2 : ℝ), |mp2A 0 s / mp2A0 s| ≤ 3 / 4 := by
    intro s hs
    rw [mp2Grid_zero] at hs
    have hden : (2 / 3 : ℝ) ≤ (2 + s) / 3 := by linarith [hs.1]
    rw [mp2A_zero, mp2A0_apply, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (2 + s) / 3)]
    have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs.1 3
    have hs3_ub : s ^ 3 ≤ 1 / 8 := by nlinarith [hs.1, hs.2, sq_nonneg s]
    have hnum : |s ^ 3 - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hg1_half : ∀ s ∈ Icc (mp2Grid 0) (1 / 2 : ℝ), |mp2A 1 s / mp2A0 s| ≤ 3 / 2 := by
    intro s hs
    rw [mp2Grid_zero] at hs
    have hden : (2 / 3 : ℝ) ≤ (2 + s) / 3 := by linarith [hs.1]
    rw [mp2A_one, mp2A0_apply, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (2 + s) / 3)]
    have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
    have hnum : |2 * s - s ^ 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hs.1, hs2], by linarith [hs.2, sq_nonneg s]⟩
    exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hsub30 : Icc (mp2Grid 0) (tNodes 0) ⊆ Icc (mp2Grid 0) (1 / 2 : ℝ) :=
    Icc_subset_Icc_right (by rw [ht0]; norm_num)
  have hsub50 : Icc (mp2Grid 0) (tNodes 1) ⊆ Icc (mp2Grid 0) (1 / 2 : ℝ) :=
    Icc_subset_Icc_right ht1.le
  have herr00 : |A 0 0 - A0 0 0| ≤ 9 / 308 := by
    refine abs_normalizedLoadMatrix_sub_zero_le_bound htNodes ha₀_cont mp2A0_ne_zero hK_cont
      (fun u hu v hv ↦ hKM_half u (hsub30 hu) v (hsub30 hv))
      (fun s hs ↦ hg0_half s (hsub30 hs)) mp2Lam ?_ ?_
    · rw [mp2Lam_def, ht0, mp2Grid_zero]; norm_num
    · rw [mp2Lam_def, ht0, mp2Grid_zero]; norm_num
  have herr01 : |A 0 1 - A0 0 1| ≤ 9 / 154 := by
    refine abs_normalizedLoadMatrix_sub_zero_le_bound htNodes ha₀_cont mp2A0_ne_zero hK_cont
      (fun u hu v hv ↦ hKM_half u (hsub30 hu) v (hsub30 hv))
      (fun s hs ↦ hg1_half s (hsub30 hs)) mp2Lam ?_ ?_
    · rw [mp2Lam_def, ht0, mp2Grid_zero]; norm_num
    · rw [mp2Lam_def, ht0, mp2Grid_zero]; norm_num
  have herr10 : |A 1 0 - A0 1 0| ≤ 1 / 20 := by
    refine abs_normalizedLoadMatrix_sub_zero_le_bound htNodes ha₀_cont mp2A0_ne_zero hK_cont
      (fun u hu v hv ↦ hKM_half u (hsub50 hu) v (hsub50 hv))
      (fun s hs ↦ hg0_half s (hsub50 hs)) mp2Lam ?_ ?_
    · rw [mp2Lam_def, ht1, mp2Grid_zero]; norm_num
    · rw [mp2Lam_def, ht1, mp2Grid_zero]; norm_num
  have herr11 : |A 1 1 - A0 1 1| ≤ 1 / 10 := by
    refine abs_normalizedLoadMatrix_sub_zero_le_bound htNodes ha₀_cont mp2A0_ne_zero hK_cont
      (fun u hu v hv ↦ hKM_half u (hsub50 hu) v (hsub50 hv))
      (fun s hs ↦ hg1_half s (hsub50 hs)) mp2Lam ?_ ?_
    · rw [mp2Lam_def, ht1, mp2Grid_zero]; norm_num
    · rw [mp2Lam_def, ht1, mp2Grid_zero]; norm_num
  have hA00_0 : A0 0 0 = 881 / 2300 := by
    simp only [A0, tNodes, normalizedLoadMatrix_apply, resolventTransform_zero_lam, ↓reduceIte,
      interiorLoadNodes_mp2Grid, Matrix.cons_val_zero, mp2A_zero, mp2A0_apply]
    norm_num
  have hA01_0 : A0 0 1 = 153 / 230 := by
    simp only [A0, tNodes, normalizedLoadMatrix_apply, resolventTransform_zero_lam,
      Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte, zero_add,
      interiorLoadNodes_mp2Grid, Matrix.cons_val_zero, mp2A_one, mp2A0_apply]
    norm_num
  have hA10_0 : A0 1 0 = -9 / 20 := by
    simp only [A0, tNodes, normalizedLoadMatrix_apply, resolventTransform_zero_lam,
      Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, zero_add,
      interiorLoadNodes_mp2Grid, Matrix.cons_val_one, mp2A_zero, mp2A0_apply]
    norm_num
  have hA11_0 : A0 1 1 = 19 / 10 := by
    simp only [A0, tNodes, normalizedLoadMatrix_apply, resolventTransform_zero_lam, ↓reduceIte,
      interiorLoadNodes_mp2Grid, Matrix.cons_val_one, mp2A_one, mp2A0_apply]
    norm_num
  rw [hA00_0, abs_le] at herr00
  rw [hA01_0, abs_le] at herr01
  rw [hA10_0, abs_le] at herr10
  rw [hA11_0, abs_le] at herr11
  change (4 / 5 : ℝ) < A.det
  rw [Matrix.det_fin_two]
  have hprod1 : (881 / 2300 - 9 / 308) * (9 / 5) ≤ A 0 0 * A 1 1 := by nlinarith
  have hprod2 : (153 / 230 - 9 / 154) * (2 / 5) ≤ -(A 0 1 * A 1 0) := by nlinarith
  linarith

/-- Nonsingularity of the normalized load matrix for Model Problem 2 at `λ = 1 / 6`. -/
theorem det_normalizedLoadMatrix_mp2_ne_zero :
    (normalizedLoadMatrix (mp2Grid 0) (interiorLoadNodes mp2Grid)
      mp2A0 mp2A mp2Kernel mp2Lam).det ≠ 0 :=
  (lt_trans (by norm_num : (0 : ℝ) < 4 / 5) det_normalizedLoadMatrix_mp2_gt).ne'

/-- Existence and uniqueness of a continuous solution in `C([0, 1], ℝ)` for Model Problem 2. -/
theorem existsUnique_isLVIESolution_mp2 :
    ∃! x : C(Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3)), ℝ),
      IsLVIESolution (strictMono_mp2Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
        (interiorLoadNodes mp2Grid) mp2A0 mp2A mp2Kernel mp2Forcing mp2Lam x :=
  existsUnique_isLVIESolution_of_det_ne_zero
    (strictMono_mp2Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
    (interiorLoadNodes_mem_Icc strictMono_mp2Grid)
    contDiffOn_mp2A0.continuousOn mp2A0_ne_zero
    (fun j ↦ (contDiffOn_mp2A j).continuousOn)
    contDiffOn_mp2Kernel.continuousOn
    contDiffOn_mp2Forcing.continuousOn
    det_normalizedLoadMatrix_mp2_ne_zero

/-- Uniqueness identification for Model Problem 2: every continuous solution on `[0, 1]` equals
`mp2ExactSol` (`x(t) = exp t`). -/
theorem mp2_unique_eq_exp
    (x : C(Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3)), ℝ))
    (hx : IsLVIESolution (strictMono_mp2Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
      (interiorLoadNodes mp2Grid) mp2A0 mp2A mp2Kernel mp2Forcing mp2Lam x) :
    x = mp2ExactSol :=
  existsUnique_isLVIESolution_mp2.unique hx isLVIESolution_mp2ExactSol

/-- Small-parameter unique solvability around `λ = 0` for Model Problem 2, deduced from
nonsingularity at `λ = 0`. -/
theorem exists_pos_forall_existsUnique_isLVIESolution_mp2 :
    ∃ δ > 0, ∀ lam : ℝ, |lam| < δ →
      (normalizedLoadMatrix (mp2Grid 0) (interiorLoadNodes mp2Grid)
        mp2A0 mp2A mp2Kernel lam).det ≠ 0 ∧
      ∃! x : C(Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3)), ℝ),
        IsLVIESolution (strictMono_mp2Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
          (interiorLoadNodes mp2Grid) mp2A0 mp2A mp2Kernel mp2Forcing lam x := by
  have ht₀T : mp2Grid 0 ≤ mp2Grid (Fin.last 3) :=
    (strictMono_mp2Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_existsUnique_isLVIESolution_one ht₀T
    (interiorLoadNodes_mem_Icc strictMono_mp2Grid)
    (fun j ↦ continuousOn_div_a0 (contDiffOn_mp2A j).continuousOn
      contDiffOn_mp2A0.continuousOn mp2A0_ne_zero)
    (continuousOn_kernel_div_a0 contDiffOn_mp2Kernel.continuousOn
      contDiffOn_mp2A0.continuousOn mp2A0_ne_zero)
    (continuousOn_div_a0 contDiffOn_mp2Forcing.continuousOn
      contDiffOn_mp2A0.continuousOn mp2A0_ne_zero)
    det_normalizedLoadMatrix_mp2_zero_ne_zero
  refine ⟨δ, hδ_pos, fun lam hlam ↦ ?_⟩
  obtain ⟨hdet, _, huniq, _⟩ := hδ lam hlam
  refine ⟨hdet, ?_⟩
  simpa only [isLVIESolution_iff_div_a0 ht₀T (interiorLoadNodes mp2Grid) mp2A0_ne_zero
    mp2A mp2Kernel mp2Forcing lam] using huniq

/-- Automatic `C^2` regularity on `[0, 1]` of every continuous solution to Model Problem 2. -/
theorem contDiffOn_two_iccExtend_mp2_of_isLVIESolution (lam : ℝ)
    {x : C(Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3)), ℝ)}
    (hx : IsLVIESolution (strictMono_mp2Grid (by decide : (0 : Fin 4) < Fin.last 3)).le
      (interiorLoadNodes mp2Grid) mp2A0 mp2A mp2Kernel mp2Forcing lam x) :
    ContDiffOn ℝ 2
      (IccExtend (strictMono_mp2Grid (by decide : (0 : Fin 4) < Fin.last 3)).le x)
      (Set.Icc (mp2Grid 0) (mp2Grid (Fin.last 3))) :=
  contDiffOn_two_iccExtend_of_isLVIESolution
    (strictMono_mp2Grid (by decide : (0 : Fin 4) < Fin.last 3))
    (interiorLoadNodes mp2Grid) contDiffOn_mp2A0 mp2A0_ne_zero contDiffOn_mp2A
    contDiffOn_mp2Kernel contDiffOn_mp2Forcing lam hx

/-! ### 4. Quadratic Collocation Convergence for Model Problems 1 and 2 -/

/-- Quadratic `O(h^2) = O(N_h^{-2})` uniform convergence of the composite midpoint piecewise-linear
collocation approximation `collocationApprox` to `mp1ExactSol` (`x(t) = cos t`) on `[0, 1]`,
together with nonsingularity of `collocationMatrix` for all sufficiently small `h > 0`. -/
theorem exists_pos_collocationApprox_mp1_error_le_sq :
    ∃ h₀ C₁ C₂ : ℝ, 0 < h₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {h : ℝ} (hh : 0 < h), h ≤ h₀ →
        (collocationMatrix mp1Grid h mp1A0 mp1A mp1Kernel mp1Lam).det ≠ 0 ∧
        ‖collocationApprox (by decide : 0 < 3) strictMono_mp1Grid hh mp1A0 mp1A mp1Kernel
            mp1Forcing mp1Lam - mp1ExactSol‖ ≤ C₁ * h ^ 2 ∧
        ‖collocationApprox (by decide : 0 < 3) strictMono_mp1Grid hh mp1A0 mp1A mp1Kernel
            mp1Forcing mp1Lam - mp1ExactSol‖ ≤ C₂ / (totalPanels mp1Grid h : ℝ) ^ 2 := by
  obtain ⟨x, h₀, C₁, C₂, hx_sol, _, hh₀, hC₁, hC₂, hbound⟩ :=
    exists_pos_collocationApprox_error_le_sq (by decide : 0 < 3) strictMono_mp1Grid
      contDiffOn_mp1A0 mp1A0_ne_zero contDiffOn_mp1A contDiffOn_mp1Kernel
      contDiffOn_mp1Forcing mp1Lam det_normalizedLoadMatrix_mp1_ne_zero
  obtain rfl := mp1_unique_eq_cos x hx_sol
  exact ⟨h₀, C₁, C₂, hh₀, hC₁, hC₂, hbound⟩

/-- Quadratic `O(h^2) = O(N_h^{-2})` uniform convergence of the composite midpoint piecewise-linear
collocation approximation `collocationApprox` to `mp2ExactSol` (`x(t) = exp t`) on `[0, 1]`,
together with nonsingularity of `collocationMatrix` for all sufficiently small `h > 0`. -/
theorem exists_pos_collocationApprox_mp2_error_le_sq :
    ∃ h₀ C₁ C₂ : ℝ, 0 < h₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {h : ℝ} (hh : 0 < h), h ≤ h₀ →
        (collocationMatrix mp2Grid h mp2A0 mp2A mp2Kernel mp2Lam).det ≠ 0 ∧
        ‖collocationApprox (by decide : 0 < 3) strictMono_mp2Grid hh mp2A0 mp2A mp2Kernel
            mp2Forcing mp2Lam - mp2ExactSol‖ ≤ C₁ * h ^ 2 ∧
        ‖collocationApprox (by decide : 0 < 3) strictMono_mp2Grid hh mp2A0 mp2A mp2Kernel
            mp2Forcing mp2Lam - mp2ExactSol‖ ≤ C₂ / (totalPanels mp2Grid h : ℝ) ^ 2 := by
  obtain ⟨x, h₀, C₁, C₂, hx_sol, _, hh₀, hC₁, hC₂, hbound⟩ :=
    exists_pos_collocationApprox_error_le_sq (by decide : 0 < 3) strictMono_mp2Grid
      contDiffOn_mp2A0 mp2A0_ne_zero contDiffOn_mp2A contDiffOn_mp2Kernel
      contDiffOn_mp2Forcing mp2Lam det_normalizedLoadMatrix_mp2_ne_zero
  obtain rfl := mp2_unique_eq_exp x hx_sol
  exact ⟨h₀, C₁, C₂, hh₀, hC₁, hC₂, hbound⟩

end Papers.arxiv_2503_21452
