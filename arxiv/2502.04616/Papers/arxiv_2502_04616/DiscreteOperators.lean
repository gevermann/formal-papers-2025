module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy Dissipation Law and Maximum Bound Principle-Preserving Linear BDF2
   Schemes with Variable Steps for the Allen–Cahn Equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04616.KernelRecombination
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import PaperLib.NumericalAnalysis.FiniteDifference.BoxNeumannLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Spatial Operators, Diagonal Dominance, and 2D Consistency Bounds

Formalizes periodic grid norms, 2D periodic Laplacian $\Delta_h$ and gradient $\nabla_h$,
discrete integration by parts, Lemma \ref{lem:MBP_left}, Lemma \ref{lem:boundQ}, 2D/3D Neumann
extensions (Remark \ref{rem:Neumann_3D}), and 2D spatial consistency bounds for `arXiv:2502.04616`.

## Main declarations

- `GridFunc`, `toL2`, `discreteInner`, `discreteL2Norm`, `discreteVecInner`, `discreteVecL2Norm`,
  `linftyNorm`, `matrixLinftyNorm`.
- `discreteLaplacian2D`, `discreteGradX2D`, `discreteGradY2D`, `discreteGrad2D`,
  `discreteInner_neg_laplacian_eq_grad`, `discreteInner_laplacian_sub`, `posDef_sub_laplacian`.
- `linfty_diag_dom_lower` (\label{lem:MBP_left}), `recombinedOpQ_linfty_le` (\label{lem:boundQ}),
  `recombinedOpQNeumann3D_linfty_le` (\label{rem:Neumann_3D}), `recombinedOpQNeumann2D_linfty_le`.
- `periodic_trapezoidal_2d_error_le`, `periodic_laplacian_truncation_le`.

`Linear_BDF2_sESAV.AllenCahn.tex:224-253, 541-568, 587-601`.
-/

public section

namespace Papers.arxiv_2502_04616

open scoped BigOperators Matrix

/-! ### 1. Periodic Grid Space and Discrete Norms -/

section GridNorms

/-- Periodic real-valued grid functions on the $M \times M$ discrete torus. -/
abbrev GridFunc (M : ℕ) : Type := ZMod M × ZMod M → ℝ

/-- Embed a periodic grid function into `NumericalAnalysis.DiscreteL2Space`. -/
def toL2 (h : ℝ) {M : ℕ} (v : GridFunc M) :
    NumericalAnalysis.DiscreteL2Space (ZMod M × ZMod M) (h ^ 2) := ⟨v⟩

theorem toL2_def (h : ℝ) {M : ℕ} (v : GridFunc M) :
    toL2 h v = (⟨v⟩ : NumericalAnalysis.DiscreteL2Space (ZMod M × ZMod M) (h ^ 2)) := by rfl

@[simp] theorem toL2_apply (h : ℝ) {M : ℕ} (v : GridFunc M) (p : ZMod M × ZMod M) :
    toL2 h v p = v p := by rfl

/-- Discrete $L^2$ inner product $\langle v, w \rangle = h^2 \sum_{i,j} v_{ij} w_{ij}$. -/
noncomputable def discreteInner (h : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M) : ℝ :=
  h ^ 2 * ∑ p : ZMod M × ZMod M, v p * w p

theorem discreteInner_def (h : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M) :
    discreteInner h v w = h ^ 2 * ∑ p : ZMod M × ZMod M, v p * w p := by rfl

theorem discreteInner_comm (h : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M) :
    discreteInner h v w = discreteInner h w v := by simp only [discreteInner_def, mul_comm]

theorem discreteInner_self_nonneg (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M) :
    0 ≤ discreteInner h v v :=
  mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (v p))

theorem discreteInner_add_left (h : ℝ) {M : ℕ} [NeZero M] (u v w : GridFunc M) :
    discreteInner h (u + v) w = discreteInner h u w + discreteInner h v w := by
  simp only [discreteInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem discreteInner_add_right (h : ℝ) {M : ℕ} [NeZero M] (u v w : GridFunc M) :
    discreteInner h u (v + w) = discreteInner h u v + discreteInner h u w := by
  simp only [discreteInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem discreteInner_sub_left (h : ℝ) {M : ℕ} [NeZero M] (u v w : GridFunc M) :
    discreteInner h (u - v) w = discreteInner h u w - discreteInner h v w := by
  simp only [discreteInner_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem discreteInner_sub_right (h : ℝ) {M : ℕ} [NeZero M] (u v w : GridFunc M) :
    discreteInner h u (v - w) = discreteInner h u v - discreteInner h u w := by
  simp only [discreteInner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem discreteInner_smul_left (h c : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M) :
    discreteInner h (c • v) w = c * discreteInner h v w := by
  simp only [discreteInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem discreteInner_smul_right (h c : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M) :
    discreteInner h v (c • w) = c * discreteInner h v w := by
  simp only [discreteInner_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

theorem discreteInner_neg_left (h : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M) :
    discreteInner h (-v) w = -discreteInner h v w := by
  simpa using discreteInner_smul_left h (-1) v w

theorem discreteInner_neg_right (h : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M) :
    discreteInner h v (-w) = -discreteInner h v w := by
  simpa using discreteInner_smul_right h (-1) v w

@[simp] theorem discreteInner_zero_left (h : ℝ) {M : ℕ} [NeZero M] (w : GridFunc M) :
    discreteInner h 0 w = 0 := by simp [discreteInner_def]

@[simp] theorem discreteInner_zero_right (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M) :
    discreteInner h v 0 = 0 := by simp [discreteInner_def]

/-- Agreement of `discreteInner` with the inner product on `DiscreteL2Space`. -/
theorem discreteInner_toL2 (h : ℝ) {M : ℕ} [NeZero M] [Fact (0 < h ^ 2)] (v w : GridFunc M) :
    @inner ℝ (NumericalAnalysis.DiscreteL2Space (ZMod M × ZMod M) (h ^ 2)) _
      (toL2 h v) (toL2 h w) = discreteInner h v w := by
  simp only [NumericalAnalysis.DiscreteL2Space.inner_eq_sum, toL2_apply, discreteInner_def]

/-- Discrete $L^2$ norm $\|v\| = \sqrt{\langle v, v \rangle}$. -/
noncomputable def discreteL2Norm (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M) : ℝ :=
  Real.sqrt (discreteInner h v v)

theorem discreteL2Norm_def (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M) :
    discreteL2Norm h v = Real.sqrt (discreteInner h v v) := by rfl

theorem discreteL2Norm_nonneg (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M) :
    0 ≤ discreteL2Norm h v := Real.sqrt_nonneg _

theorem discreteL2Norm_sq (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M) :
    discreteL2Norm h v ^ 2 = discreteInner h v v := Real.sq_sqrt (discreteInner_self_nonneg h v)

@[simp] theorem discreteL2Norm_zero (h : ℝ) {M : ℕ} [NeZero M] :
    discreteL2Norm h (0 : GridFunc M) = 0 := by simp [discreteL2Norm_def]

theorem discreteL2Norm_neg (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M) :
    discreteL2Norm h (-v) = discreteL2Norm h v := by
  simp [discreteL2Norm_def, discreteInner_neg_left, discreteInner_neg_right]

theorem discreteL2Norm_smul (h c : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M) :
    discreteL2Norm h (c • v) = |c| * discreteL2Norm h v := by
  rw [discreteL2Norm_def, discreteInner_smul_left, discreteInner_smul_right, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← discreteL2Norm_def]

theorem discreteL2Norm_toL2 (h : ℝ) {M : ℕ} [NeZero M] [Fact (0 < h ^ 2)] (v : GridFunc M) :
    ‖toL2 h v‖ = discreteL2Norm h v := by
  rw [discreteL2Norm_def, ← discreteInner_toL2, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Discrete Cauchy–Schwarz inequality $|\langle v, w \rangle| \le \|v\| \|w\|$. -/
theorem abs_discreteInner_le (h : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M) :
    |discreteInner h v w| ≤ discreteL2Norm h v * discreteL2Norm h w := by
  by_cases hh : h = 0
  · subst hh; simp [discreteInner_def, discreteL2Norm_def]
  · have : Fact (0 < h ^ 2) := ⟨sq_pos_iff.mpr hh⟩
    rw [← discreteInner_toL2, ← discreteL2Norm_toL2, ← discreteL2Norm_toL2]
    exact abs_real_inner_le_norm (toL2 h v) (toL2 h w)

/-- Triangle inequality for `discreteL2Norm`. -/
theorem discreteL2Norm_add_le (h : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M) :
    discreteL2Norm h (v + w) ≤ discreteL2Norm h v + discreteL2Norm h w := by
  by_cases hh : h = 0
  · subst hh; simp [discreteL2Norm_def, discreteInner_def]
  · have : Fact (0 < h ^ 2) := ⟨sq_pos_iff.mpr hh⟩
    have hadd : toL2 h (v + w) = toL2 h v + toL2 h w := by ext p; simp
    rw [← discreteL2Norm_toL2, ← discreteL2Norm_toL2, ← discreteL2Norm_toL2, hadd]
    exact norm_add_le (toL2 h v) (toL2 h w)

theorem discreteL2Norm_sub_le (h : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M) :
    discreteL2Norm h (v - w) ≤ discreteL2Norm h v + discreteL2Norm h w := by
  simpa only [sub_eq_add_neg, discreteL2Norm_neg] using discreteL2Norm_add_le h v (-w)

/-- Polarization identity $2 \langle u, u - v \rangle = \|u\|^2 - \|v\|^2 + \|u - v\|^2$. -/
theorem two_mul_discreteInner_sub (h : ℝ) {M : ℕ} [NeZero M] (u v : GridFunc M) :
    2 * discreteInner h u (u - v) =
      discreteL2Norm h u ^ 2 - discreteL2Norm h v ^ 2 + discreteL2Norm h (u - v) ^ 2 := by
  simp only [discreteL2Norm_sq, discreteInner_def, Pi.sub_apply]
  have hsum : ∑ p : ZMod M × ZMod M, (u p * u p - v p * v p + (u p - v p) * (u p - v p)) =
      2 * ∑ p : ZMod M × ZMod M, u p * (u p - v p) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, hsum]; ring

/-- Discrete vector $L^2$ inner product on $\mathbb{V}_h \times \mathbb{V}_h$. -/
noncomputable def discreteVecInner (h : ℝ) {M : ℕ} [NeZero M]
    (v w : GridFunc M × GridFunc M) : ℝ := discreteInner h v.1 w.1 + discreteInner h v.2 w.2

theorem discreteVecInner_def (h : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M × GridFunc M) :
    discreteVecInner h v w = discreteInner h v.1 w.1 + discreteInner h v.2 w.2 := by rfl

theorem discreteVecInner_comm (h : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M × GridFunc M) :
    discreteVecInner h v w = discreteVecInner h w v := by
  simp only [discreteVecInner_def, discreteInner_comm]

theorem discreteVecInner_self_nonneg (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M × GridFunc M) :
    0 ≤ discreteVecInner h v v :=
  add_nonneg (discreteInner_self_nonneg h v.1) (discreteInner_self_nonneg h v.2)

theorem discreteVecInner_add_left (h : ℝ) {M : ℕ} [NeZero M] (u v w : GridFunc M × GridFunc M) :
    discreteVecInner h (u + v) w = discreteVecInner h u w + discreteVecInner h v w := by
  simp only [discreteVecInner_def, Prod.fst_add, Prod.snd_add, discreteInner_add_left]; ring

theorem discreteVecInner_sub_left (h : ℝ) {M : ℕ} [NeZero M] (u v w : GridFunc M × GridFunc M) :
    discreteVecInner h (u - v) w = discreteVecInner h u w - discreteVecInner h v w := by
  simp only [discreteVecInner_def, Prod.fst_sub, Prod.snd_sub, discreteInner_sub_left]; ring

theorem discreteVecInner_smul_left (h c : ℝ) {M : ℕ} [NeZero M] (v w : GridFunc M × GridFunc M) :
    discreteVecInner h (c • v) w = c * discreteVecInner h v w := by
  simp only [discreteVecInner_def, Prod.smul_fst, Prod.smul_snd, discreteInner_smul_left]; ring

/-- Discrete vector $L^2$ norm $\|\mathbf{v}\| = \sqrt{\langle \mathbf{v}, \mathbf{v} \rangle}$. -/
noncomputable def discreteVecL2Norm (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M × GridFunc M) : ℝ :=
  Real.sqrt (discreteVecInner h v v)

theorem discreteVecL2Norm_def (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M × GridFunc M) :
    discreteVecL2Norm h v = Real.sqrt (discreteVecInner h v v) := by rfl

theorem discreteVecL2Norm_nonneg (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M × GridFunc M) :
    0 ≤ discreteVecL2Norm h v := Real.sqrt_nonneg _

theorem discreteVecL2Norm_sq (h : ℝ) {M : ℕ} [NeZero M] (v : GridFunc M × GridFunc M) :
    discreteVecL2Norm h v ^ 2 = discreteVecInner h v v :=
  Real.sq_sqrt (discreteVecInner_self_nonneg h v)

/-- Discrete $L^\infty$ norm $\|v\|_\infty = \max_p |v_p|$ on any finite nonempty grid. -/
noncomputable def linftyNorm {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun p ↦ |v p|

theorem linftyNorm_def {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    linftyNorm v = Finset.sup' Finset.univ Finset.univ_nonempty fun p ↦ |v p| := by rfl

theorem abs_apply_le_linftyNorm {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) (p : ι) :
    |v p| ≤ linftyNorm v := Finset.le_sup' (fun p ↦ |v p|) (Finset.mem_univ p)

theorem linftyNorm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) : 0 ≤ linftyNorm v :=
  (abs_nonneg _).trans (abs_apply_le_linftyNorm v (Classical.arbitrary ι))

theorem linftyNorm_le_iff {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → ℝ} {c : ℝ} :
    linftyNorm v ≤ c ↔ ∀ p : ι, |v p| ≤ c :=
  ⟨fun h p ↦ (abs_apply_le_linftyNorm v p).trans h,
   fun h ↦ Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ h p⟩

theorem exists_abs_eq_linftyNorm {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    ∃ p : ι, |v p| = linftyNorm v := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p ↦ |v p|)
  exact ⟨p, hp.symm⟩

@[simp] theorem linftyNorm_zero {ι : Type*} [Fintype ι] [Nonempty ι] :
    linftyNorm (0 : ι → ℝ) = 0 :=
  le_antisymm (linftyNorm_le_iff.mpr fun _ ↦ by simp) (linftyNorm_nonneg _)

theorem linftyNorm_neg {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    linftyNorm (-v) = linftyNorm v := by simp only [linftyNorm_def, Pi.neg_apply, abs_neg]

theorem linftyNorm_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    linftyNorm (fun _ : ι ↦ c) = |c| :=
  le_antisymm (linftyNorm_le_iff.mpr fun _ ↦ le_rfl)
    (abs_apply_le_linftyNorm (fun _ : ι ↦ c) (Classical.arbitrary ι))

theorem linftyNorm_add_le {ι : Type*} [Fintype ι] [Nonempty ι] (v w : ι → ℝ) :
    linftyNorm (v + w) ≤ linftyNorm v + linftyNorm w :=
  linftyNorm_le_iff.mpr fun p ↦ (abs_add_le (v p) (w p)).trans
    (add_le_add (abs_apply_le_linftyNorm v p) (abs_apply_le_linftyNorm w p))

theorem linftyNorm_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] (v w : ι → ℝ) :
    linftyNorm (v - w) ≤ linftyNorm v + linftyNorm w := by
  simpa only [sub_eq_add_neg, linftyNorm_neg] using linftyNorm_add_le v (-w)

theorem linftyNorm_smul {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) (v : ι → ℝ) :
    linftyNorm (c • v) = |c| * linftyNorm v := by
  refine le_antisymm (linftyNorm_le_iff.mpr fun p ↦ ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_linftyNorm v p) (abs_nonneg c)
  · obtain ⟨p, hp⟩ := exists_abs_eq_linftyNorm v
    rw [← hp, ← abs_mul]; exact abs_apply_le_linftyNorm (c • v) p

/-- Embedding $\|v\| \le M h \|v\|_\infty$ for $h \ge 0$. -/
theorem discreteL2Norm_le_mul_linftyNorm {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (v : GridFunc M) :
    discreteL2Norm h v ≤ (M : ℝ) * h * linftyNorm v := by
  rw [discreteL2Norm_def,
    ← Real.sqrt_sq (mul_nonneg (mul_nonneg (Nat.cast_nonneg M) hh) (linftyNorm_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  have hsum : ∑ p : ZMod M × ZMod M, v p * v p ≤ ∑ _p : ZMod M × ZMod M, linftyNorm v ^ 2 :=
    Finset.sum_le_sum fun p _ ↦ by
      rw [← sq, ← sq_abs (v p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_linftyNorm v p) 2
  calc discreteInner h v v = h ^ 2 * ∑ p : ZMod M × ZMod M, v p * v p := rfl
    _ ≤ h ^ 2 * ∑ _p : ZMod M × ZMod M, linftyNorm v ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg h)
    _ = ((M : ℝ) * h * linftyNorm v) ^ 2 := by
        simp [Finset.sum_const, Fintype.card_prod, ZMod.card, nsmul_eq_mul]; ring

/-- Matrix $L^\infty$ norm $\|A\|_\infty = \max_i \sum_j |A_{ij}|$. -/
noncomputable def matrixLinftyNorm {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun i ↦ ∑ j : ι, |A i j|

theorem matrixLinftyNorm_def {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    matrixLinftyNorm A = Finset.sup' Finset.univ Finset.univ_nonempty fun i ↦ ∑ j : ι, |A i j| := by
  rfl

theorem sum_abs_le_matrixLinftyNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (i : ι) : ∑ j : ι, |A i j| ≤ matrixLinftyNorm A :=
  Finset.le_sup' (fun i ↦ ∑ j : ι, |A i j|) (Finset.mem_univ i)

theorem matrixLinftyNorm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    0 ≤ matrixLinftyNorm A :=
  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (sum_abs_le_matrixLinftyNorm A (Classical.arbitrary ι))

theorem matrixLinftyNorm_le_iff {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ} {c : ℝ} :
    matrixLinftyNorm A ≤ c ↔ ∀ i : ι, ∑ j : ι, |A i j| ≤ c :=
  ⟨fun h i ↦ (sum_abs_le_matrixLinftyNorm A i).trans h,
   fun h ↦ Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ h i⟩

/-- Submultiplicativity $\|A v\|_\infty \le \|A\|_\infty \|v\|_\infty$. -/
theorem linftyNorm_mulVec_le {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    linftyNorm (A *ᵥ v) ≤ matrixLinftyNorm A * linftyNorm v := by
  refine linftyNorm_le_iff.mpr fun i ↦ ?_
  calc |(A *ᵥ v) i| = |∑ j : ι, A i j * v j| := rfl
    _ ≤ ∑ j : ι, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : ι, |A i j| * linftyNorm v := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_apply_le_linftyNorm v j) (abs_nonneg _)
    _ = (∑ j : ι, |A i j|) * linftyNorm v := (Finset.sum_mul _ _ _).symm
    _ ≤ matrixLinftyNorm A * linftyNorm v :=
        mul_le_mul_of_nonneg_right (sum_abs_le_matrixLinftyNorm A i) (linftyNorm_nonneg v)

end GridNorms

/-! ### 2. Discrete 2D Periodic Laplacian and Gradient -/

section PeriodicOperators

/-- Discrete 2D periodic five-point Laplacian $\Delta_h = -h^{-2} L_{2D}$ on `GridFunc M`. -/
noncomputable def discreteLaplacian2D (M : ℕ) [NeZero M] (h : ℝ) :
    Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ := -(1 / h ^ 2) • Matrix.periodicLaplacian2D M

theorem discreteLaplacian2D_def (M : ℕ) [NeZero M] (h : ℝ) :
    discreteLaplacian2D M h = -(1 / h ^ 2) • Matrix.periodicLaplacian2D M := by rfl

@[simp] theorem discreteLaplacian2D_apply (M : ℕ) [NeZero M] (h : ℝ) (p q : ZMod M × ZMod M) :
    discreteLaplacian2D M h p q = -(1 / h ^ 2) * Matrix.periodicLaplacian2D M p q := by rfl

/-- Five-point stencil of `discreteLaplacian2D`. -/
theorem discreteLaplacian2D_mulVec (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) (i j : ZMod M) :
    (discreteLaplacian2D M h *ᵥ v) (i, j) =
      (v (i + 1, j) + v (i - 1, j) + v (i, j + 1) + v (i, j - 1) - 4 * v (i, j)) / h ^ 2 := by
  rw [discreteLaplacian2D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.periodicLaplacian2D_mulVec]; ring

/-- Forward difference along `periodicDiffX` (second index): $(v_{i,j+1} - v_{i,j}) / h$.
`discreteVecInner` and `discreteLaplacian2D` are symmetric in the two grid indices. -/
noncomputable def discreteGradX2D (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) : GridFunc M :=
  (1 / h) • (Matrix.periodicDiffX M *ᵥ v)

theorem discreteGradX2D_def (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) :
    discreteGradX2D M h v = (1 / h) • (Matrix.periodicDiffX M *ᵥ v) := by rfl

@[simp] theorem discreteGradX2D_apply (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) (i j : ZMod M) :
    discreteGradX2D M h v (i, j) = (v (i, j + 1) - v (i, j)) / h := by
  rw [discreteGradX2D_def, Pi.smul_apply, smul_eq_mul, Matrix.periodicDiffX_mulVec]; ring

/-- Forward difference along `periodicDiffY` (first index): $(v_{i+1,j} - v_{i,j}) / h$.
`discreteVecInner` and `discreteLaplacian2D` are symmetric in the two grid indices. -/
noncomputable def discreteGradY2D (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) : GridFunc M :=
  (1 / h) • (Matrix.periodicDiffY M *ᵥ v)

theorem discreteGradY2D_def (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) :
    discreteGradY2D M h v = (1 / h) • (Matrix.periodicDiffY M *ᵥ v) := by rfl

@[simp] theorem discreteGradY2D_apply (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) (i j : ZMod M) :
    discreteGradY2D M h v (i, j) = (v (i + 1, j) - v (i, j)) / h := by
  rw [discreteGradY2D_def, Pi.smul_apply, smul_eq_mul, Matrix.periodicDiffY_mulVec]; ring

/-- Discrete 2D gradient $\nabla_h v = (\nabla_{h,x} v, \nabla_{h,y} v)$. -/
noncomputable def discreteGrad2D (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) :
    GridFunc M × GridFunc M := (discreteGradX2D M h v, discreteGradY2D M h v)

theorem discreteGrad2D_def (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) :
    discreteGrad2D M h v = (discreteGradX2D M h v, discreteGradY2D M h v) := by rfl

@[simp] theorem discreteGrad2D_fst (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) :
    (discreteGrad2D M h v).1 = discreteGradX2D M h v := by rfl

@[simp] theorem discreteGrad2D_snd (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) :
    (discreteGrad2D M h v).2 = discreteGradY2D M h v := by rfl

theorem discreteGrad2D_add (M : ℕ) [NeZero M] (h : ℝ) (u v : GridFunc M) :
    discreteGrad2D M h (u + v) = discreteGrad2D M h u + discreteGrad2D M h v := by
  ext ⟨i, j⟩ <;> simp <;> ring

theorem discreteGrad2D_sub (M : ℕ) [NeZero M] (h : ℝ) (u v : GridFunc M) :
    discreteGrad2D M h (u - v) = discreteGrad2D M h u - discreteGrad2D M h v := by
  ext ⟨i, j⟩ <;> simp <;> ring

theorem discreteGrad2D_smul (M : ℕ) [NeZero M] (h c : ℝ) (v : GridFunc M) :
    discreteGrad2D M h (c • v) = c • discreteGrad2D M h v := by
  ext ⟨i, j⟩ <;> simp <;> ring

/-- Bilinear discrete integration by parts:
$\langle -\Delta_h u, v \rangle = \langle \nabla_h u, \nabla_h v \rangle$. -/
theorem discreteInner_neg_laplacian_eq_grad_bilinear (M : ℕ) [NeZero M] (h : ℝ)
    (u v : GridFunc M) :
    discreteInner h (-(discreteLaplacian2D M h *ᵥ u)) v =
      discreteVecInner h (discreteGrad2D M h u) (discreteGrad2D M h v) := by
  rw [discreteInner_def, discreteVecInner_def, discreteInner_def, discreteInner_def]
  simp only [discreteGrad2D_fst, discreteGrad2D_snd, discreteGradX2D_def, discreteGradY2D_def,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul, discreteLaplacian2D_def, Matrix.smul_mulVec]
  have hdot_lhs :
      ∑ p : ZMod M × ZMod M, -(-(1 / h ^ 2) * (Matrix.periodicLaplacian2D M *ᵥ u) p) * v p =
        (1 / h ^ 2) * dotProduct v (Matrix.periodicLaplacian2D M *ᵥ u) := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hquad : ∀ D : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ,
      dotProduct v ((Dᵀ * D) *ᵥ u) = ∑ p, (D *ᵥ u) p * (D *ᵥ v) p := fun D ↦ by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  have hdot_rhs :
      dotProduct v (Matrix.periodicLaplacian2D M *ᵥ u) =
        ∑ p : ZMod M × ZMod M, ((Matrix.periodicDiffX M *ᵥ u) p * (Matrix.periodicDiffX M *ᵥ v) p +
          (Matrix.periodicDiffY M *ᵥ u) p * (Matrix.periodicDiffY M *ᵥ v) p) := by
    rw [Matrix.periodicLaplacian2D_def, Matrix.add_mulVec, dotProduct_add, hquad, hquad,
      Finset.sum_add_distrib]
  have hfac : ∀ A B : ZMod M × ZMod M → ℝ,
      ∑ p, (1 / h * A p) * (1 / h * B p) = (1 / h ^ 2) * ∑ p, A p * B p := fun A B ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hdot_lhs, hdot_rhs, hfac, hfac, Finset.sum_add_distrib, mul_add]; ring

/-- Discrete integration by parts: $\langle -\Delta_h v, v \rangle = \|\nabla_h v\|^2$. -/
theorem discreteInner_neg_laplacian_eq_grad (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) :
    discreteInner h (-(discreteLaplacian2D M h *ᵥ v)) v =
      discreteVecInner h (discreteGrad2D M h v) (discreteGrad2D M h v) :=
  discreteInner_neg_laplacian_eq_grad_bilinear M h v v

theorem discreteInner_laplacian_self_nonpos (M : ℕ) [NeZero M] (h : ℝ) (v : GridFunc M) :
    discreteInner h (discreteLaplacian2D M h *ᵥ v) v ≤ 0 := by
  have h1 := discreteInner_neg_left h (discreteLaplacian2D M h *ᵥ v) v
  have h2 := discreteVecInner_self_nonneg h (discreteGrad2D M h v)
  rw [← discreteInner_neg_laplacian_eq_grad] at h2; linarith

/-- Discrete gradient polarization identity. -/
theorem discreteInner_laplacian_sub (M : ℕ) [NeZero M] (h : ℝ) (u v : GridFunc M) :
    discreteInner h (discreteLaplacian2D M h *ᵥ u) (u - v) =
      -(1 / 2) * discreteVecInner h (discreteGrad2D M h u) (discreteGrad2D M h u) +
        (1 / 2) * discreteVecInner h (discreteGrad2D M h v) (discreteGrad2D M h v) -
        (1 / 2) * discreteVecInner h (discreteGrad2D M h (u - v)) (discreteGrad2D M h (u - v)) := by
  have hneg : discreteInner h (discreteLaplacian2D M h *ᵥ u) (u - v) =
      -discreteVecInner h (discreteGrad2D M h u) (discreteGrad2D M h (u - v)) := by
    rw [← discreteInner_neg_laplacian_eq_grad_bilinear, discreteInner_neg_left]; ring
  rw [hneg, discreteVecInner_def, discreteVecInner_def, discreteVecInner_def,
    discreteVecInner_def, discreteGrad2D_sub]
  simp only [Prod.fst_sub, Prod.snd_sub, discreteGrad2D_fst, discreteGrad2D_snd]
  have hpol : ∀ x y : GridFunc M, -discreteInner h x (x - y) =
      -(1 / 2) * discreteInner h x x + (1 / 2) * discreteInner h y y -
        (1 / 2) * discreteInner h (x - y) (x - y) := fun x y ↦ by
    have h2 := two_mul_discreteInner_sub h x y; simp only [discreteL2Norm_sq] at h2; linarith
  linarith [hpol (discreteGradX2D M h u) (discreteGradX2D M h v),
    hpol (discreteGradY2D M h u) (discreteGradY2D M h v)]

theorem isSymm_discreteLaplacian2D (M : ℕ) [NeZero M] (h : ℝ) :
    (discreteLaplacian2D M h).IsSymm := by
  rw [discreteLaplacian2D_def]; exact (Matrix.isSymm_periodicLaplacian2D M).smul _

theorem posSemidef_neg_discreteLaplacian2D (M : ℕ) [NeZero M] (h : ℝ) :
    (-discreteLaplacian2D M h).PosSemidef := by
  have heq : -discreteLaplacian2D M h = (1 / h ^ 2) • Matrix.periodicLaplacian2D M := by
    rw [discreteLaplacian2D_def, neg_smul, neg_neg]
  rw [heq]; exact (Matrix.posSemidef_periodicLaplacian2D M).smul (by positivity)

/-- For $a > 0$, $a I - \varepsilon^2 \Delta_h$ is symmetric positive definite. -/
theorem posDef_sub_laplacian (M : ℕ) [NeZero M] {a : ℝ} (ha : 0 < a) (ε h : ℝ) :
    (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      ε ^ 2 • discreteLaplacian2D M h).PosDef := by
  have hpd := (Matrix.posDef_one_add_smul_periodicLaplacian2D M
    (show 0 ≤ ε ^ 2 / (a * h ^ 2) by positivity)).smul ha
  have heq : a • (1 + (ε ^ 2 / (a * h ^ 2)) • Matrix.periodicLaplacian2D M) =
      a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        ε ^ 2 • discreteLaplacian2D M h := by
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      discreteLaplacian2D_apply, smul_eq_mul]
    by_cases hh : h = 0
    · subst hh; simp
    · field_simp [ha.ne', hh]; ring
  rwa [← heq]

/-- Invertibility of $a I - \varepsilon^2 \Delta_h$ for $a > 0$. -/
theorem isUnit_sub_laplacian (M : ℕ) [NeZero M] {a : ℝ} (ha : 0 < a) (ε h : ℝ) :
    IsUnit (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      ε ^ 2 • discreteLaplacian2D M h) := (posDef_sub_laplacian M ha ε h).isUnit

/-- Unique solvability of $(a I - \varepsilon^2 \Delta_h) v = b$ for $a > 0$. -/
theorem existsUnique_sub_laplacian_mulVec (M : ℕ) [NeZero M] {a : ℝ} (ha : 0 < a) (ε h : ℝ)
    (b : GridFunc M) :
    ∃! v : GridFunc M, (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      ε ^ 2 • discreteLaplacian2D M h) *ᵥ v = b := by
  obtain ⟨u, hu⟩ := (isUnit_sub_laplacian M ha ε h).exists_right_inv
  refine ⟨u *ᵥ b, ?_, fun v hv ↦ Matrix.mulVec_injective_of_isUnit (isUnit_sub_laplacian M ha ε h)
    (by rw [hv, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec])⟩
  dsimp only; rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]

end PeriodicOperators

/-! ### 3. Diagonal Dominance and Lemma `lem:MBP_left` -/

section DiagDominance

/-- Row-wise diagonal dominance $L^\infty$ lower bound. -/
theorem linfty_diag_dom_lower_of_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |B i j| ≤ -B i i)
    {a : ℝ} (ha : 0 ≤ a) (v : ι → ℝ) :
    a * linftyNorm v ≤ linftyNorm ((a • (1 : Matrix ι ι ℝ) - B) *ᵥ v) := by
  obtain ⟨i₀, hi₀⟩ := exists_abs_eq_linftyNorm v
  have hrow : ((a • (1 : Matrix ι ι ℝ) - B) *ᵥ v) i₀ =
      (a - B i₀ i₀) * v i₀ - ∑ j ∈ Finset.univ.erase i₀, B i₀ j * v j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, sub_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ B i₀ j * v j) (Finset.mem_univ i₀)]; ring
  have hsum_abs : |∑ j ∈ Finset.univ.erase i₀, B i₀ j * v j| ≤
      (∑ j ∈ Finset.univ.erase i₀, |B i₀ j|) * |v i₀| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          ((abs_apply_le_linftyNorm v j).trans_eq hi₀.symm) (abs_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm
  have hB_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, |B i₀ j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrev : (a - B i₀ i₀) * |v i₀| - |∑ j ∈ Finset.univ.erase i₀, B i₀ j * v j| ≤
      |((a • (1 : Matrix ι ι ℝ) - B) *ᵥ v) i₀| := by
    have h0 := abs_sub_abs_le_abs_sub ((a - B i₀ i₀) * v i₀)
      (∑ j ∈ Finset.univ.erase i₀, B i₀ j * v j)
    rw [← hrow, abs_mul, abs_of_nonneg (by linarith [hB i₀])] at h0; exact h0
  calc a * linftyNorm v = a * |v i₀| := by rw [hi₀]
    _ ≤ (a - B i₀ i₀ - ∑ j ∈ Finset.univ.erase i₀, |B i₀ j|) * |v i₀| :=
        mul_le_mul_of_nonneg_right (by linarith [hB i₀]) (abs_nonneg _)
    _ ≤ (a - B i₀ i₀) * |v i₀| - |∑ j ∈ Finset.univ.erase i₀, B i₀ j * v j| := by linarith
    _ ≤ |((a • (1 : Matrix ι ι ℝ) - B) *ᵥ v) i₀| := hrev
    _ ≤ linftyNorm ((a • (1 : Matrix ι ι ℝ) - B) *ᵥ v) := abs_apply_le_linftyNorm _ i₀

/-- **Lemma `lem:MBP_left`**: if $B_{ii} = -\max_m \sum_{j \ne m} |B_{mj}|$ for all $i$ and
$a > 0$, then $\|(a I - B) v\|_\infty \ge a \|v\|_\infty$. -/
theorem linfty_diag_dom_lower {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : ∀ i : ι, B i i = -(Finset.sup' Finset.univ Finset.univ_nonempty
      fun m ↦ ∑ j ∈ Finset.univ.erase m, |B m j|))
    {a : ℝ} (ha : 0 < a) (v : ι → ℝ) :
    a * linftyNorm v ≤ linftyNorm ((a • (1 : Matrix ι ι ℝ) - B) *ᵥ v) :=
  linfty_diag_dom_lower_of_le B (fun i ↦ by
    rw [hB i, neg_neg]
    exact Finset.le_sup' (fun m ↦ ∑ j ∈ Finset.univ.erase m, |B m j|) (Finset.mem_univ i)) ha.le v

private lemma diag_dom_of_offDiag_nonneg_rowSum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (hoff : ∀ p q : ι, q ≠ p → 0 ≤ L p q)
    (hsum : L *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (p : ι) : ∑ q ∈ Finset.univ.erase p, |L p q| = -L p p := by
  have hrow : ∑ q : ι, L p q = 0 := by
    have := congrFun hsum p; simpa [Matrix.mulVec, dotProduct] using this
  have hsplit := Finset.add_sum_erase Finset.univ (fun q ↦ L p q) (Finset.mem_univ p)
  rw [Finset.sum_congr rfl fun q hq ↦ abs_of_nonneg (hoff p q (Finset.ne_of_mem_erase hq))]
  linarith

private lemma matrixLinftyNorm_recombined_of_offDiag_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (L : Matrix ι ι ℝ) (hoff : ∀ p q : ι, q ≠ p → 0 ≤ L p q)
    (hsum : L *ᵥ (fun _ ↦ (1 : ℝ)) = 0) {Mdiag c α : ℝ} (hdiag : ∀ p : ι, -Mdiag ≤ L p p)
    (hα : 0 ≤ α) (hc : α * Mdiag ≤ c) :
    matrixLinftyNorm (c • (1 : Matrix ι ι ℝ) + α • L) ≤ c := by
  refine matrixLinftyNorm_le_iff.mpr fun p ↦ ?_
  have hentry_nn : ∀ q : ι, 0 ≤ (c • (1 : Matrix ι ι ℝ) + α • L) p q := fun q ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq; simp only [ite_true, mul_one]; nlinarith [hdiag p]
    · simp only [hpq, ite_false, mul_zero, zero_add]; exact mul_nonneg hα (hoff p q (Ne.symm hpq))
  have hLrow : ∑ q : ι, L p q = 0 := by
    have := congrFun hsum p; simpa [Matrix.mulVec, dotProduct] using this
  have hsum_eq : ∑ q : ι, |(c • (1 : Matrix ι ι ℝ) + α • L) p q| = c := by
    calc ∑ q : ι, |(c • (1 : Matrix ι ι ℝ) + α • L) p q|
        = ∑ q : ι, (c * (if p = q then (1 : ℝ) else 0) + α * L p q) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [abs_of_nonneg (hentry_nn q)]; simp [Matrix.one_apply]
      _ = c + α * ∑ q : ι, L p q := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = c := by rw [hLrow, mul_zero, add_zero]
  exact hsum_eq.le

private lemma periodicLaplacian2D_offDiag_nonpos (M : ℕ) [NeZero M] (p q : ZMod M × ZMod M)
    (hqp : q ≠ p) : Matrix.periodicLaplacian2D M p q ≤ 0 := by
  rw [Matrix.periodicLaplacian2D_apply]
  have h1 : (if p.1 = q.1 then (if q.2 = p.2 then (2 : ℝ) else 0) -
      (if q.2 = p.2 + 1 then 1 else 0) - (if q.2 = p.2 - 1 then 1 else 0) else 0) ≤ 0 := by
    by_cases ha : p.1 = q.1 <;> [by_cases hb : q.2 = p.2; simp [ha]]
    · exact absurd (Prod.ext ha.symm hb) hqp
    · simp only [ha, hb, ite_true, ite_false]; split_ifs <;> norm_num
  have h2 : (if p.2 = q.2 then (if q.1 = p.1 then (2 : ℝ) else 0) -
      (if q.1 = p.1 + 1 then 1 else 0) - (if q.1 = p.1 - 1 then 1 else 0) else 0) ≤ 0 := by
    by_cases ha : p.2 = q.2 <;> [by_cases hb : q.1 = p.1; simp [ha]]
    · exact absurd (Prod.ext hb ha.symm) hqp
    · simp only [ha, hb, ite_true, ite_false]; split_ifs <;> norm_num
  linarith

private lemma periodicLaplacian2D_diag_const (M : ℕ) [NeZero M] (p m : ZMod M × ZMod M) :
    Matrix.periodicLaplacian2D M p p = Matrix.periodicLaplacian2D M m m := by
  simp only [Matrix.periodicLaplacian2D_apply, ite_true]
  have heq : ∀ a b : ZMod M, (a = a + 1 ↔ b = b + 1) ∧ (a = a - 1 ↔ b = b - 1) := fun a b ↦
    ⟨⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩,
     ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩⟩
  simp only [(heq p.2 m.2).1, (heq p.2 m.2).2, (heq p.1 m.1).1, (heq p.1 m.1).2]

private lemma discreteLaplacian2D_rowSum_zero (M : ℕ) [NeZero M] (h : ℝ) :
    discreteLaplacian2D M h *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [discreteLaplacian2D_def, Matrix.smul_mulVec, Matrix.periodicLaplacian2D_mulVec_const,
    smul_zero]

/-- Diagonal-dominance condition of Lemma `lem:MBP_left` for $\varepsilon^2 \Delta_h$. -/
theorem discreteLaplacian2D_diag_dom (M : ℕ) [NeZero M] (ε h : ℝ) :
    ∀ p : ZMod M × ZMod M, (ε ^ 2 • discreteLaplacian2D M h) p p =
      -(Finset.sup' Finset.univ Finset.univ_nonempty fun m ↦
        ∑ q ∈ Finset.univ.erase m, |(ε ^ 2 • discreteLaplacian2D M h) m q|) := by
  let B := ε ^ 2 • discreteLaplacian2D M h
  have hBoff : ∀ m q, q ≠ m → 0 ≤ B m q := fun m q hqm ↦ by
    simp only [B, Matrix.smul_apply, smul_eq_mul, discreteLaplacian2D_apply]
    exact mul_nonneg (sq_nonneg ε) (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (by positivity)) (periodicLaplacian2D_offDiag_nonpos M m q hqm))
  have hBrow : B *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    dsimp [B]; rw [Matrix.smul_mulVec, discreteLaplacian2D_rowSum_zero, smul_zero]
  have hsum_eq := diag_dom_of_offDiag_nonneg_rowSum_zero B hBoff hBrow
  intro p
  have hconst : ∀ m, ∑ q ∈ Finset.univ.erase m, |B m q| = -B p p := fun m ↦ by
    rw [hsum_eq m]; simp only [B, Matrix.smul_apply, smul_eq_mul, discreteLaplacian2D_apply,
      periodicLaplacian2D_diag_const M m p]
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty
      (fun m ↦ ∑ q ∈ Finset.univ.erase m, |B m q|) = -B p p :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ (hconst m).le)
      ((hconst p).symm.le.trans (Finset.le_sup'
        (fun m ↦ ∑ q ∈ Finset.univ.erase m, |B m q|) (Finset.mem_univ p)))
  dsimp [B] at hsup ⊢; linarith

/-- Specialization of `linfty_diag_dom_lower` to $a I - \varepsilon^2 \Delta_h$ ($a > 0$). -/
theorem linfty_sub_laplacian_lower (M : ℕ) [NeZero M] {a : ℝ} (ha : 0 < a) (ε h : ℝ)
    (v : GridFunc M) :
    a * linftyNorm v ≤ linftyNorm ((a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      ε ^ 2 • discreteLaplacian2D M h) *ᵥ v) :=
  linfty_diag_dom_lower (ε ^ 2 • discreteLaplacian2D M h)
    (discreteLaplacian2D_diag_dom M ε h) ha v

end DiagDominance

/-! ### 4. Recombined Matrix Operator $Q^n_k$ and Lemma `lem:boundQ` -/

section BoundQ

/-- Recombined operator matrix
$Q^n_k(\lambda) = (d^{(n)}_{k-1} - d^{(n)}_k - \kappa \lambda \eta^k) I +
\eta^k \varepsilon^2 \Delta_h$. -/
noncomputable def recombinedOpQ (P : TemporalPartition) (η ε h κ lam : ℝ)
    (M : ℕ) [NeZero M] (n k : ℕ) : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
  (P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k) • 1 +
    (η ^ k * ε ^ 2) • discreteLaplacian2D M h

theorem recombinedOpQ_def (P : TemporalPartition) (η ε h κ lam : ℝ)
    (M : ℕ) [NeZero M] (n k : ℕ) :
    recombinedOpQ P η ε h κ lam M n k =
      (P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k) • 1 +
        (η ^ k * ε ^ 2) • discreteLaplacian2D M h := by rfl

@[simp] theorem recombinedOpQ_apply (P : TemporalPartition) (η ε h κ lam : ℝ)
    (M : ℕ) [NeZero M] (n k : ℕ) (p q : ZMod M × ZMod M) :
    recombinedOpQ P η ε h κ lam M n k p q =
      (if p = q then
        P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k else 0) +
        (η ^ k * ε ^ 2) * discreteLaplacian2D M h p q := by
  simp [recombinedOpQ_def, Matrix.one_apply]

private lemma recombinedKernel_step_ineq (P : TemporalPartition) {η C : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hτ : P.τ n * C ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) * (1 - η)) :
    η ^ k * C ≤ P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k := by
  have hτn : 0 < P.τ n := P.τ_pos n hn
  have h1r : 0 < 1 + P.ratio n := by linarith [P.ratio_nonneg n]
  have hC_le : C ≤ (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) /
      (η ^ 2 * (1 + P.ratio n))) * ((1 - η) / P.τ n) := by
    rw [← le_div_iff₀' hτn] at hτ; convert hτ using 1; ring
  refine (mul_le_mul_of_nonneg_left hC_le (pow_nonneg hη0.le k)).trans ?_
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [P.ratio_one, P.recombinedKernel_succ_eq η (le_refl 1) (Or.inr ⟨rfl, hk⟩)]
    have hpow_k : P.recombinedKernel η 1 (k - 1) = η ^ (k - 1) * P.bdf2Kernel 1 0 := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk2
        rw [show k - 1 = m + 1 by omega, P.recombinedKernel_one_succ]
    have hpow : η ^ k = η ^ (k - 1) * η := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow_k, P.bdf2Kernel_one_zero, hpow]
    exact le_of_eq (by field_simp [hη0.ne', hτn.ne']; ring)
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.sub_self, P.recombinedKernel_zero, P.recombinedKernel_one_pos η hn2,
        P.bdf2Kernel_ge_two_zero hn2, P.bdf2Kernel_ge_two_one hn2, pow_one, ← sub_nonneg]
      have heq : (1 + 2 * P.ratio n) / (P.τ n * (1 + P.ratio n)) -
          ((1 + 2 * P.ratio n) / (P.τ n * (1 + P.ratio n)) * η +
            -(P.ratio n) ^ 2 / (P.τ n * (1 + P.ratio n))) -
          η * (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n)) *
            ((1 - η) / P.τ n)) =
          P.ratio n ^ 2 / (η * P.τ n * (1 + P.ratio n)) := by
        field_simp [hη0.ne', hτn.ne', h1r.ne']; ring
      rw [heq]; positivity
    · have hpow : η ^ k = η ^ (k - 1 - 1) * η ^ 2 := by
        rw [← pow_add, show k - 1 - 1 + 2 = k by omega]
      rw [P.recombinedKernel_succ_eq η hn (Or.inl hk2),
        P.recombinedKernel_ge_two_pos η hn2 (by omega : 1 ≤ k - 1),
        P.bdf2Kernel_ge_two_zero hn2, P.bdf2Kernel_ge_two_one hn2, hpow]
      exact le_of_eq (by field_simp [hη0.ne', hτn.ne', h1r.ne']; ring)

/-- General matrix $L^\infty$-norm bound for recombined operators built from an off-diagonally
nonnegative, zero-row-sum discrete Laplacian $L$ with diagonal $\ge -M_{\mathrm{diag}}$. -/
theorem recombined_matrix_linfty_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (hoff : ∀ p q : ι, q ≠ p → 0 ≤ L p q)
    (hsum : L *ᵥ (fun _ ↦ (1 : ℝ)) = 0) {Mdiag : ℝ} (hdiag : ∀ p : ι, -Mdiag ≤ L p p)
    (P : TemporalPartition) {η ε κ lam : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hκ : 0 ≤ κ) (hlam1 : lam ≤ 1) {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hτ : P.τ n * (κ + ε ^ 2 * Mdiag) ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) * (1 - η)) :
    matrixLinftyNorm ((P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k -
        κ * lam * η ^ k) • (1 : Matrix ι ι ℝ) + (η ^ k * ε ^ 2) • L) ≤
      P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k := by
  have hstep := recombinedKernel_step_ineq P hη0 hη1 hn hk hτ
  have hsub : η ^ k * (κ * lam + ε ^ 2 * Mdiag) ≤ η ^ k * (κ + ε ^ 2 * Mdiag) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hη0.le k)
  have hc : (η ^ k * ε ^ 2) * Mdiag ≤
      P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k := by
    linarith [hsub.trans hstep]
  exact matrixLinftyNorm_recombined_of_offDiag_nonneg L hoff hsum hdiag
    (mul_nonneg (pow_nonneg hη0.le k) (sq_nonneg ε)) hc

private lemma tau_mul_le_of_div {P : TemporalPartition} {η c κ ε h : ℝ} {n : ℕ}
    (hdenom : 0 < κ + c * ε ^ 2 / h ^ 2)
    (hτ : P.τ n ≤ (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) /
      (η ^ 2 * (1 + P.ratio n))) * ((1 - η) / (κ + c * ε ^ 2 / h ^ 2))) :
    P.τ n * (κ + ε ^ 2 * (c / h ^ 2)) ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) * (1 - η) := by
  have hmul := mul_le_mul_of_nonneg_right hτ hdenom.le
  calc P.τ n * (κ + ε ^ 2 * (c / h ^ 2)) = P.τ n * (κ + c * ε ^ 2 / h ^ 2) := by ring
    _ ≤ _ := hmul
    _ = (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) * (1 - η) := by
        field_simp [hdenom.ne']

/-- **Lemma `lem:boundQ` (\eqref{boundQ_tilde})**: cleared multiplicative step-size form. -/
theorem recombinedOpQ_linfty_le_of_mul_le (P : TemporalPartition) {η ε h κ lam : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hκ : 0 ≤ κ) (_hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (_hε : 0 < ε) (_hh : 0 < h)
    (M : ℕ) [NeZero M] {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hτ : P.τ n * (κ + 4 * ε ^ 2 / h ^ 2) ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) * (1 - η)) :
    matrixLinftyNorm (recombinedOpQ P η ε h κ lam M n k) ≤
      P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k := by
  rw [recombinedOpQ_def]
  exact recombined_matrix_linfty_le (discreteLaplacian2D M h)
    (fun p q hqp ↦ by
      rw [discreteLaplacian2D_apply]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
        (periodicLaplacian2D_offDiag_nonpos M p q hqp))
    (discreteLaplacian2D_rowSum_zero M h)
    (fun p ↦ by
      have hdiag : Matrix.periodicLaplacian2D M p p ≤ 4 := by
        rw [Matrix.periodicLaplacian2D_apply]; split_ifs <;> norm_num
      have h4 : (1 / h ^ 2) * Matrix.periodicLaplacian2D M p p ≤ 4 / h ^ 2 :=
        (mul_le_mul_of_nonneg_left hdiag (by positivity)).trans_eq (by ring)
      rw [discreteLaplacian2D_apply, neg_mul]; exact neg_le_neg h4)
    P hη0 hη1 hκ hlam1 hn hk (by convert hτ using 2; ring)

/-- **Lemma `lem:boundQ` (\eqref{boundQ_tilde})**: under \eqref{Condition:tau1},
$\|Q^n_k(\lambda)\|_\infty \le d^{(n)}_{k-1} - d^{(n)}_k - \kappa \lambda \eta^k$. -/
theorem recombinedOpQ_linfty_le (P : TemporalPartition) {η ε h κ lam : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hκ : 0 ≤ κ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hε : 0 < ε) (hh : 0 < h) (M : ℕ) [NeZero M] {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hτ : P.τ n ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
        ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2))) :
    matrixLinftyNorm (recombinedOpQ P η ε h κ lam M n k) ≤
      P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k := by
  have hdenom : 0 < κ + 4 * ε ^ 2 / h ^ 2 := by positivity
  exact recombinedOpQ_linfty_le_of_mul_le P hη0 hη1 hκ hlam0 hlam1 hε hh M hn hk
    (by convert tau_mul_le_of_div hdenom hτ using 2; ring)

/-- Specialization $\lambda = 1$ of Lemma `lem:boundQ` (\eqref{boundQ}). -/
theorem recombinedOpQ_one_linfty_le (P : TemporalPartition) {η ε h κ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hκ : 0 ≤ κ) (hε : 0 < ε) (hh : 0 < h)
    (M : ℕ) [NeZero M] {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hτ : P.τ n ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
        ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2))) :
    matrixLinftyNorm (recombinedOpQ P η ε h κ 1 M n k) ≤
      P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * η ^ k := by
  simpa only [mul_one] using
    recombinedOpQ_linfty_le P hη0 hη1 hκ zero_le_one le_rfl hε hh M hn hk hτ

end BoundQ

/-! ### 5. Homogeneous Neumann 2D and 3D Extensions (`rem:Neumann_3D`) -/

section NeumannExtensions

/-- 3D box discrete Neumann Laplacian $\Delta_h^{\mathrm{Neu}} = -L_{3D}$. -/
noncomputable def discreteNeumannLaplacian3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    Matrix (Fin Nx × Fin Ny × Fin Nz) (Fin Nx × Fin Ny × Fin Nz) ℝ :=
  -Matrix.neumannLaplacian3D Nx Ny Nz hx hy hz

theorem discreteNeumannLaplacian3D_def (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    discreteNeumannLaplacian3D Nx Ny Nz hx hy hz =
      -Matrix.neumannLaplacian3D Nx Ny Nz hx hy hz := by rfl

@[simp] theorem discreteNeumannLaplacian3D_apply (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (p q : Fin Nx × Fin Ny × Fin Nz) :
    discreteNeumannLaplacian3D Nx Ny Nz hx hy hz p q =
      -Matrix.neumannLaplacian3D Nx Ny Nz hx hy hz p q := by rfl

private lemma discreteNeumannLaplacian3D_offDiag_nonneg (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (p q : Fin Nx × Fin Ny × Fin Nz) (hqp : q ≠ p) :
    0 ≤ discreteNeumannLaplacian3D Nx Ny Nz hx hy hz p q := by
  have h1d : ∀ N (i j : Fin N), j ≠ i → Matrix.neumannLaplacian1D N i j ≤ 0 := fun N i j hji ↦ by
    have hij : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
    simp only [Matrix.neumannLaplacian1D_apply, hij, ite_false]; split_ifs <;> norm_num
  rw [discreteNeumannLaplacian3D_apply, Matrix.neumannLaplacian3D_apply, neg_nonneg]
  simp only [Matrix.neumannLaplacian1DScaled_apply]
  refine add_nonpos (add_nonpos ?_ ?_) ?_ <;> split_ifs with h <;> try exact le_rfl
  all_goals refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (h1d _ _ _ fun heq ↦ hqp ?_)
  · exact Prod.ext heq h.symm
  · exact Prod.ext h.1.symm (Prod.ext heq h.2.symm)
  · exact Prod.ext h.1.symm (Prod.ext h.2.symm heq)

private lemma discreteNeumannLaplacian3D_diag_ge (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (p : Fin Nx × Fin Ny × Fin Nz) :
    -(2 / hx ^ 2 + 2 / hy ^ 2 + 2 / hz ^ 2) ≤
      discreteNeumannLaplacian3D Nx Ny Nz hx hy hz p p := by
  rw [discreteNeumannLaplacian3D_apply, Matrix.neumannLaplacian3D_apply]
  simp only [ite_true, and_self, Matrix.neumannLaplacian1DScaled_apply]
  have h1d : ∀ (N : ℕ) (h : ℝ) (i : Fin N),
      (1 / h ^ 2) * Matrix.neumannLaplacian1D N i i ≤ 2 / h ^ 2 := fun N h i ↦
    (mul_le_mul_of_nonneg_left
      (show Matrix.neumannLaplacian1D N i i ≤ 2 by
        simp only [Matrix.neumannLaplacian1D_apply, ite_true]; split_ifs <;> norm_num)
      (by positivity)).trans_eq (by ring)
  exact neg_le_neg (add_le_add (add_le_add (h1d Nx hx p.1) (h1d Ny hy p.2.1)) (h1d Nz hz p.2.2))

private lemma discreteNeumannLaplacian3D_rowSum_zero (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    discreteNeumannLaplacian3D Nx Ny Nz hx hy hz *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  change (-Matrix.neumannLaplacian3D Nx Ny Nz hx hy hz) *ᵥ
      Function.const (Fin Nx × Fin Ny × Fin Nz) 1 = 0
  rw [Matrix.neg_mulVec, Matrix.neumannLaplacian3D_mulVec_const_eq_zero, neg_zero]

/-- Row-wise diagonal dominance of $\varepsilon^2 \Delta_h^{\mathrm{Neu}}$ in 3D. -/
theorem discreteNeumannLaplacian3D_diag_dom (Nx Ny Nz : ℕ) (ε hx hy hz : ℝ) :
    ∀ p : Fin Nx × Fin Ny × Fin Nz,
      ∑ q ∈ Finset.univ.erase p, |(ε ^ 2 • discreteNeumannLaplacian3D Nx Ny Nz hx hy hz) p q| ≤
        -(ε ^ 2 • discreteNeumannLaplacian3D Nx Ny Nz hx hy hz) p p := fun p ↦
  (diag_dom_of_offDiag_nonneg_rowSum_zero
    (ε ^ 2 • discreteNeumannLaplacian3D Nx Ny Nz hx hy hz)
    (fun p q hqp ↦ mul_nonneg (sq_nonneg ε)
      (discreteNeumannLaplacian3D_offDiag_nonneg Nx Ny Nz hx hy hz p q hqp))
    (by rw [Matrix.smul_mulVec, discreteNeumannLaplacian3D_rowSum_zero, smul_zero]) p).le

/-- $L^\infty$ coercivity of $a I - \varepsilon^2 \Delta_h^{\mathrm{Neu}}$ in 3D for $a \ge 0$. -/
theorem linfty_sub_neumannLaplacian3D_lower (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {a : ℝ} (ha : 0 ≤ a) (ε hx hy hz : ℝ) (v : Fin Nx × Fin Ny × Fin Nz → ℝ) :
    a * linftyNorm v ≤
      linftyNorm ((a • (1 : Matrix (Fin Nx × Fin Ny × Fin Nz) (Fin Nx × Fin Ny × Fin Nz) ℝ) -
        ε ^ 2 • discreteNeumannLaplacian3D Nx Ny Nz hx hy hz) *ᵥ v) :=
  linfty_diag_dom_lower_of_le (ε ^ 2 • discreteNeumannLaplacian3D Nx Ny Nz hx hy hz)
    (discreteNeumannLaplacian3D_diag_dom Nx Ny Nz ε hx hy hz) ha v

/-- 3D Neumann recombined operator matrix $Q^n_k(\lambda)$. -/
noncomputable def recombinedOpQNeumann3D (P : TemporalPartition) (η ε hx hy hz κ lam : ℝ)
    (Nx Ny Nz : ℕ) (n k : ℕ) :
    Matrix (Fin Nx × Fin Ny × Fin Nz) (Fin Nx × Fin Ny × Fin Nz) ℝ :=
  (P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k) • 1 +
    (η ^ k * ε ^ 2) • discreteNeumannLaplacian3D Nx Ny Nz hx hy hz

theorem recombinedOpQNeumann3D_def (P : TemporalPartition) (η ε hx hy hz κ lam : ℝ)
    (Nx Ny Nz : ℕ) (n k : ℕ) :
    recombinedOpQNeumann3D P η ε hx hy hz κ lam Nx Ny Nz n k =
      (P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k) • 1 +
        (η ^ k * ε ^ 2) • discreteNeumannLaplacian3D Nx Ny Nz hx hy hz := by rfl

@[simp] theorem recombinedOpQNeumann3D_apply (P : TemporalPartition) (η ε hx hy hz κ lam : ℝ)
    (Nx Ny Nz : ℕ) (n k : ℕ) (p q : Fin Nx × Fin Ny × Fin Nz) :
    recombinedOpQNeumann3D P η ε hx hy hz κ lam Nx Ny Nz n k p q =
      (if p = q then
        P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k else 0) +
        (η ^ k * ε ^ 2) * discreteNeumannLaplacian3D Nx Ny Nz hx hy hz p q := by
  simp [recombinedOpQNeumann3D_def, Matrix.one_apply]

/-- **Remark `rem:Neumann_3D`**: $L^\infty$ matrix-norm bound for 3D box Neumann $Q^n_k(\lambda)$
under the $6 \varepsilon^2 h^{-2}$ time-step restriction. -/
theorem recombinedOpQNeumann3D_linfty_le (P : TemporalPartition) {η ε h κ lam : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hκ : 0 ≤ κ) (_hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hε : 0 < ε) (hh : 0 < h)
    (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Ny] [NeZero Nz] {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hτ : P.τ n ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
        ((1 - η) / (κ + 6 * ε ^ 2 / h ^ 2))) :
    matrixLinftyNorm (recombinedOpQNeumann3D P η ε h h h κ lam Nx Ny Nz n k) ≤
      P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k := by
  have hdenom : 0 < κ + 6 * ε ^ 2 / h ^ 2 := by positivity
  rw [recombinedOpQNeumann3D_def]
  exact recombined_matrix_linfty_le (discreteNeumannLaplacian3D Nx Ny Nz h h h)
    (discreteNeumannLaplacian3D_offDiag_nonneg Nx Ny Nz h h h)
    (discreteNeumannLaplacian3D_rowSum_zero Nx Ny Nz h h h)
    (fun p ↦ (discreteNeumannLaplacian3D_diag_ge Nx Ny Nz h h h p).trans' (le_of_eq (by ring)))
    P hη0 hη1 hκ hlam1 hn hk (tau_mul_le_of_div hdenom hτ)

/-- 2D discrete Neumann Laplacian $\Delta_h^{\mathrm{Neu}} = -h^{-2} L_{2D}^{\mathrm{Neu}}$. -/
noncomputable def discreteNeumannLaplacian2D (N : ℕ) (h : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ := -(1 / h ^ 2) • Matrix.neumannLaplacian2D N

theorem discreteNeumannLaplacian2D_def (N : ℕ) (h : ℝ) :
    discreteNeumannLaplacian2D N h = -(1 / h ^ 2) • Matrix.neumannLaplacian2D N := by rfl

@[simp] theorem discreteNeumannLaplacian2D_apply (N : ℕ) (h : ℝ) (p q : Fin N × Fin N) :
    discreteNeumannLaplacian2D N h p q = -(1 / h ^ 2) * Matrix.neumannLaplacian2D N p q := by rfl

private lemma discreteNeumannLaplacian2D_offDiag_nonneg (N : ℕ) (h : ℝ) (p q : Fin N × Fin N)
    (hqp : q ≠ p) : 0 ≤ discreteNeumannLaplacian2D N h p q := by
  rw [discreteNeumannLaplacian2D_apply]
  refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) ?_
  rw [Matrix.neumannLaplacian2D_apply]; simp only [hqp.symm, ite_false]; split_ifs <;> norm_num

private lemma discreteNeumannLaplacian2D_rowSum_zero (N : ℕ) (h : ℝ) :
    discreteNeumannLaplacian2D N h *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [discreteNeumannLaplacian2D_def, Matrix.smul_mulVec, Matrix.neumannLaplacian2D_mulVec_const,
    smul_zero]

/-- Row-wise diagonal dominance of $\varepsilon^2 \Delta_h^{\mathrm{Neu}}$ in 2D. -/
theorem discreteNeumannLaplacian2D_diag_dom (N : ℕ) (ε h : ℝ) :
    ∀ p : Fin N × Fin N,
      ∑ q ∈ Finset.univ.erase p, |(ε ^ 2 • discreteNeumannLaplacian2D N h) p q| ≤
        -(ε ^ 2 • discreteNeumannLaplacian2D N h) p p := fun p ↦
  (diag_dom_of_offDiag_nonneg_rowSum_zero
    (ε ^ 2 • discreteNeumannLaplacian2D N h)
    (fun p q hqp ↦ mul_nonneg (sq_nonneg ε) (discreteNeumannLaplacian2D_offDiag_nonneg N h p q hqp))
    (by rw [Matrix.smul_mulVec, discreteNeumannLaplacian2D_rowSum_zero, smul_zero]) p).le

/-- $L^\infty$ coercivity of $a I - \varepsilon^2 \Delta_h^{\mathrm{Neu}}$ in 2D for $a \ge 0$. -/
theorem linfty_sub_neumannLaplacian2D_lower (N : ℕ) [NeZero N] {a : ℝ} (ha : 0 ≤ a)
    (ε h : ℝ) (v : Fin N × Fin N → ℝ) :
    a * linftyNorm v ≤
      linftyNorm ((a • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) -
        ε ^ 2 • discreteNeumannLaplacian2D N h) *ᵥ v) :=
  linfty_diag_dom_lower_of_le (ε ^ 2 • discreteNeumannLaplacian2D N h)
    (discreteNeumannLaplacian2D_diag_dom N ε h) ha v

/-- 2D Neumann recombined operator matrix $Q^n_k(\lambda)$. -/
noncomputable def recombinedOpQNeumann2D (P : TemporalPartition) (η ε h κ lam : ℝ)
    (N : ℕ) (n k : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  (P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k) • 1 +
    (η ^ k * ε ^ 2) • discreteNeumannLaplacian2D N h

theorem recombinedOpQNeumann2D_def (P : TemporalPartition) (η ε h κ lam : ℝ) (N : ℕ) (n k : ℕ) :
    recombinedOpQNeumann2D P η ε h κ lam N n k =
      (P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k) • 1 +
        (η ^ k * ε ^ 2) • discreteNeumannLaplacian2D N h := by rfl

@[simp] theorem recombinedOpQNeumann2D_apply (P : TemporalPartition) (η ε h κ lam : ℝ)
    (N : ℕ) (n k : ℕ) (p q : Fin N × Fin N) :
    recombinedOpQNeumann2D P η ε h κ lam N n k p q =
      (if p = q then
        P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k else 0) +
        (η ^ k * ε ^ 2) * discreteNeumannLaplacian2D N h p q := by
  simp [recombinedOpQNeumann2D_def, Matrix.one_apply]

/-- **Remark `rem:Neumann_3D` (2D Neumann)**: $L^\infty$ matrix-norm bound for 2D Neumann
$Q^n_k(\lambda)$ under the $4 \varepsilon^2 h^{-2}$ time-step condition. -/
theorem recombinedOpQNeumann2D_linfty_le (P : TemporalPartition) {η ε h κ lam : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hκ : 0 ≤ κ) (_hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hε : 0 < ε) (hh : 0 < h) (N : ℕ) [NeZero N] {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hτ : P.τ n ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
        ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2))) :
    matrixLinftyNorm (recombinedOpQNeumann2D P η ε h κ lam N n k) ≤
      P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * lam * η ^ k := by
  have hdenom : 0 < κ + 4 * ε ^ 2 / h ^ 2 := by positivity
  rw [recombinedOpQNeumann2D_def]
  exact recombined_matrix_linfty_le (discreteNeumannLaplacian2D N h)
    (discreteNeumannLaplacian2D_offDiag_nonneg N h) (discreteNeumannLaplacian2D_rowSum_zero N h)
    (fun p ↦ by
      have hdiag : Matrix.neumannLaplacian2D N p p ≤ 4 := by
        rw [Matrix.neumannLaplacian2D_apply]; simp only [ite_true]; split_ifs <;> norm_num
      have h4 : (1 / h ^ 2) * Matrix.neumannLaplacian2D N p p ≤ 4 / h ^ 2 :=
        (mul_le_mul_of_nonneg_left hdiag (by positivity)).trans_eq (by ring)
      rw [discreteNeumannLaplacian2D_apply, neg_mul]; exact neg_le_neg h4)
    P hη0 hη1 hκ hlam1 hn hk (tau_mul_le_of_div hdenom hτ)

end NeumannExtensions

/-! ### 6. 2D Periodic Quadrature and Five-Point Stencil Truncation Bounds -/

section SpatialConsistency

private lemma sum_zmod_eq_sum_range (M : ℕ) [NeZero M] (g : ℝ → ℝ) (h : ℝ) :
    ∑ i : ZMod M, g ((i.val : ℝ) * h) = ∑ k ∈ Finset.range M, g ((k : ℝ) * h) := by
  refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr (ZMod.val_lt i))
    (fun a _ b _ hab ↦ ZMod.val_injective M hab) (fun k hk ↦ ⟨(k : ZMod M), Finset.mem_univ _,
      by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]⟩) (fun _ _ ↦ rfl)

private lemma periodic_trapezoidal_1d_error_le {g : ℝ → ℝ} {M : ℕ} [NeZero M] {h L M₂ : ℝ}
    (hh : 0 < h) (hL : L = (M : ℝ) * h) (hper : g L = g 0)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) L, ContDiffAt ℝ 2 g x)
    (hM₂ : ∀ x ∈ Set.Icc (0 : ℝ) L, |iteratedDeriv 2 g x| ≤ M₂) :
    |h * ∑ i : ZMod M, g ((i.val : ℝ) * h) - ∫ x in (0 : ℝ)..L, g x| ≤
      (L * M₂ / 12) * h ^ 2 := by
  have hM_pos : 0 < M := NeZero.pos M
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hL_pos : 0 < L := by rw [hL]; positivity
  have htrap_eq : trapezoidal_integral g M 0 L = h * ∑ i : ZMod M, g ((i.val : ℝ) * h) := by
    change ((L - 0) / M) *
        ((g 0 + g L) / 2 + ∑ k ∈ Finset.range (M - 1), g (0 + (k + 1) * (L - 0) / M)) = _
    rw [hper, show (g 0 + g 0) / 2 = g ((0 : ℕ) * h) by simp, sub_zero, hL,
      show (M : ℝ) * h / M = h by field_simp [hM_real.ne'], sum_zmod_eq_sum_range]
    congr 1
    have hcongr : ∑ k ∈ Finset.range (M - 1), g (0 + (k + 1) * ((M : ℝ) * h) / M) =
        ∑ k ∈ Finset.range (M - 1), g (((k + 1 : ℕ) : ℝ) * h) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 1; push_cast; field_simp [hM_real.ne']; ring
    rw [hcongr]; conv_rhs => rw [← Nat.sub_add_cancel hM_pos, Finset.sum_range_succ']
    ring
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 ⟨le_rfl, hL_pos.le⟩)
  have hc2 : ContDiffOn ℝ 2 g (Set.uIcc 0 L) := by
    rw [Set.uIcc_of_le hL_pos.le]; exact fun x hx ↦ (hg x hx).contDiffWithinAt
  have hbound : ∀ x : ℝ, |iteratedDerivWithin 2 g (Set.uIcc 0 L) x| ≤ M₂ := fun x ↦ by
    rw [Set.uIcc_of_le hL_pos.le]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) L
    · rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hL_pos) (hg x hx) hx,
        ← iteratedDeriv_eq_iteratedFDeriv]
      exact hM₂ x hx
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]),
        abs_zero]
      exact hM₂_nn
  have herr := trapezoidal_error_le_of_c2 hc2 hbound hM_pos
  change |trapezoidal_integral g M 0 L - ∫ x in (0 : ℝ)..L, g x| ≤ _ at herr
  rw [htrap_eq] at herr
  exact herr.trans_eq (by rw [sub_zero, abs_of_pos hL_pos, hL]; field_simp [hM_real.ne'])

/-- Second-order 2D periodic trapezoidal quadrature error bound. -/
theorem periodic_trapezoidal_2d_error_le {M : ℕ} [NeZero M] {h L M₂ : ℝ}
    (hh : 0 < h) (hL : L = (M : ℝ) * h) (f : ℝ × ℝ → ℝ)
    (hf_cont : ContinuousOn f (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hf_per_x : ∀ y ∈ Set.Icc (0 : ℝ) L, f (L, y) = f (0, y))
    (hf_per_y : ∀ x ∈ Set.Icc (0 : ℝ) L, f (x, L) = f (x, 0))
    (hf_x : ∀ y ∈ Set.Icc (0 : ℝ) L, ∀ x ∈ Set.Icc (0 : ℝ) L,
      ContDiffAt ℝ 2 (fun t ↦ f (t, y)) x)
    (hf_y : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ y ∈ Set.Icc (0 : ℝ) L,
      ContDiffAt ℝ 2 (fun t ↦ f (x, t)) y)
    (hM_x : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ y ∈ Set.Icc (0 : ℝ) L,
      |iteratedDeriv 2 (fun t ↦ f (t, y)) x| ≤ M₂)
    (hM_y : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ y ∈ Set.Icc (0 : ℝ) L,
      |iteratedDeriv 2 (fun t ↦ f (x, t)) y| ≤ M₂) :
    |discreteInner (M := M) h (fun p ↦ f ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h)) (fun _ ↦ 1) -
        ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (x, y)| ≤ (L ^ 2 * M₂ / 6) * h ^ 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hnode : ∀ i : ZMod M, (i.val : ℝ) * h ∈ Set.Icc (0 : ℝ) L := fun i ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,
     by rw [hL]; exact mul_le_mul_of_nonneg_right (Nat.cast_lt.mpr (ZMod.val_lt i)).le hh.le⟩
  have hsum_split :
      discreteInner (M := M) h (fun p ↦ f ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h)) (fun _ ↦ 1) =
        h * ∑ i : ZMod M, (h * ∑ j : ZMod M, f ((i.val : ℝ) * h, (j.val : ℝ) * h)) := by
    rw [discreteInner_def, Fintype.sum_prod_type]
    simp only [mul_one, ← Finset.mul_sum, sq, mul_assoc]
  have hint_y : ∀ i : ZMod M,
      IntervalIntegrable (fun y ↦ f ((i.val : ℝ) * h, y)) MeasureTheory.volume 0 L := fun i ↦
    (hf_cont.comp (Continuous.continuousOn (by fun_prop))
      (fun y hy ↦ ⟨hnode i, hy⟩)).intervalIntegrable_of_Icc hL_pos.le
  have hint_on : MeasureTheory.IntegrableOn f (Set.Ioc 0 L ×ˢ Set.Ioc 0 L) :=
    (hf_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint_icc : MeasureTheory.Integrable f ((MeasureTheory.volume.restrict (Set.Ioc 0 L)).prod
      (MeasureTheory.volume.restrict (Set.Ioc 0 L))) := by
    rwa [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
  have hfubini : ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (x, y) =
      ∫ y in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, f (x, y) :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap (by rwa [Set.uIoc_of_le hL_pos.le])
  have hint_x_outer : IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..L, f (x, y))
      MeasureTheory.volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL_pos.le, MeasureTheory.IntegrableOn]
    simp_rw [intervalIntegral.integral_of_le hL_pos.le]; exact hint_icc.swap.integral_prod_left
  have hdiff_split :
      discreteInner (M := M) h (fun p ↦ f ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h)) (fun _ ↦ 1) -
          ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (x, y) =
        h * ∑ i : ZMod M, (h * ∑ j : ZMod M, f ((i.val : ℝ) * h, (j.val : ℝ) * h) -
            ∫ y in (0 : ℝ)..L, f ((i.val : ℝ) * h, y)) +
          ∫ y in (0 : ℝ)..L,
            (h * ∑ i : ZMod M, f ((i.val : ℝ) * h, y) - ∫ x in (0 : ℝ)..L, f (x, y)) := by
    have hint_sum : h * ∑ i : ZMod M, (∫ y in (0 : ℝ)..L, f ((i.val : ℝ) * h, y)) =
        ∫ y in (0 : ℝ)..L, h * ∑ i : ZMod M, f ((i.val : ℝ) * h, y) := by
      rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hint_y i),
        ← intervalIntegral.integral_const_mul]
    have hint_sum_int : IntervalIntegrable
        (fun y ↦ h * ∑ i : ZMod M, f ((i.val : ℝ) * h, y)) MeasureTheory.volume 0 L := by
      simpa only [Finset.sum_apply] using
        (IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_y i).const_mul h
    have hint_sub := intervalIntegral.integral_sub hint_sum_int hint_x_outer
    have hsum_sub :
        h * ∑ i : ZMod M, (h * ∑ j : ZMod M, f ((i.val : ℝ) * h, (j.val : ℝ) * h) -
            ∫ y in (0 : ℝ)..L, f ((i.val : ℝ) * h, y)) =
          h * ∑ i : ZMod M, (h * ∑ j : ZMod M, f ((i.val : ℝ) * h, (j.val : ℝ) * h)) -
            h * ∑ i : ZMod M, ∫ y in (0 : ℝ)..L, f ((i.val : ℝ) * h, y) := by
      rw [Finset.sum_sub_distrib, mul_sub]
    linarith
  have herr_1 :
      |h * ∑ i : ZMod M, (h * ∑ j : ZMod M, f ((i.val : ℝ) * h, (j.val : ℝ) * h) -
          ∫ y in (0 : ℝ)..L, f ((i.val : ℝ) * h, y))| ≤ (L ^ 2 * M₂ / 12) * h ^ 2 := by
    rw [abs_mul, abs_of_pos hh]
    have hsum_le : |∑ i : ZMod M, (h * ∑ j : ZMod M, f ((i.val : ℝ) * h, (j.val : ℝ) * h) -
          ∫ y in (0 : ℝ)..L, f ((i.val : ℝ) * h, y))| ≤
        ∑ _i : ZMod M, (L * M₂ / 12) * h ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        periodic_trapezoidal_1d_error_le hh hL (hf_per_y _ (hnode i)) (hf_y _ (hnode i))
          (fun y hy ↦ hM_y _ (hnode i) y hy))
    refine (mul_le_mul_of_nonneg_left hsum_le hh.le).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; rw [hL]; ring
  have herr_2 :
      |∫ y in (0 : ℝ)..L,
          (h * ∑ i : ZMod M, f ((i.val : ℝ) * h, y) - ∫ x in (0 : ℝ)..L, f (x, y))| ≤
        (L ^ 2 * M₂ / 12) * h ^ 2 := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun y ↦ h * ∑ i : ZMod M, f ((i.val : ℝ) * h, y) - ∫ x in (0 : ℝ)..L, f (x, y))
      fun y hy ↦ by
        have hy' : y ∈ Set.Icc (0 : ℝ) L :=
          Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hL_pos.le] at hy)
        simpa only [Real.norm_eq_abs] using periodic_trapezoidal_1d_error_le hh hL
          (hf_per_x y hy') (hf_x y hy') (fun x hx ↦ hM_x x hx y hy')
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL_pos] at hbound; exact hbound.trans_eq (by ring)
  rw [hdiff_split]
  exact (abs_add_le _ _).trans ((add_le_add herr_1 herr_2).trans_eq (by ring))

private lemma zmod_shift_eval (M : ℕ) [NeZero M] {h L : ℝ} (hL : L = (M : ℝ) * h)
    {g : ℝ → ℝ} (hper : ∀ x : ℝ, g (x + L) = g x) (i : ZMod M) :
    g (((i + 1 : ZMod M).val : ℝ) * h) = g ((i.val : ℝ) * h + h) ∧
      g (((i - 1 : ZMod M).val : ℝ) * h) = g ((i.val : ℝ) * h - h) := by
  have hM : 0 < M := NeZero.pos M; have hi_lt : i.val < M := ZMod.val_lt i
  constructor
  · have hadd : (i + 1 : ZMod M).val = (i.val + 1) % M := by
      rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    by_cases hi1 : i.val + 1 < M
    · rw [hadd, Nat.mod_eq_of_lt hi1]; congr 1; push_cast; ring
    · have hi_eq : i.val + 1 = M := by omega
      have hi_r : (i.val : ℝ) + 1 = M := by exact_mod_cast hi_eq
      rw [hadd, hi_eq, Nat.mod_self, Nat.cast_zero, zero_mul, ← hper 0, zero_add, hL]
      congr 1; rw [← hi_r]; ring
  · by_cases hi0 : i.val = 0
    · have hi_zero : i = 0 := ZMod.val_injective M (by simpa using hi0); subst hi_zero
      have hm1 : (-1 : ZMod M).val = M - 1 := by
        rw [show (-1 : ZMod M) = ((M - 1 : ℕ) : ZMod M) by
          rw [Nat.cast_sub hM, Nat.cast_one, ZMod.natCast_self, zero_sub],
          ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [zero_sub, hm1, ZMod.val_zero, Nat.cast_zero, zero_mul, zero_sub,
        Nat.cast_sub hM, Nat.cast_one, ← hper (-h), hL]; congr 1; ring
    · have hsub : (i - 1 : ZMod M) = ((i.val - 1 : ℕ) : ZMod M) := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hi0), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.cast_sub (Nat.pos_of_ne_zero hi0), Nat.cast_one]; congr 1; ring

private lemma periodic_iteratedDeriv_bound {g : ℝ → ℝ} {L M₄ : ℝ} (hL : 0 < L)
    (hper : ∀ x : ℝ, g (x + L) = g x)
    (hM₄ : ∀ x ∈ Set.Icc (0 : ℝ) L, |iteratedDeriv 4 g x| ≤ M₄) (x : ℝ) :
    |iteratedDeriv 4 g x| ≤ M₄ := by
  have h1 : ∀ t : ℝ, iteratedDeriv 4 g (t + L) = iteratedDeriv 4 g t := fun t ↦ by
    rw [← congrFun (iteratedDeriv_comp_add_const 4 g L) t]; congr 1; ext s; exact hper s
  have h1n : ∀ t : ℝ, iteratedDeriv 4 g (t - L) = iteratedDeriv 4 g t := fun t ↦ by
    simpa [sub_add_cancel] using (h1 (t - L)).symm
  have hshift : ∀ n : ℤ, iteratedDeriv 4 g (x + n * L) = iteratedDeriv 4 g x := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, h1, ih]
    | pred k ih => rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, h1n, ih]
  have hmem : x + ((-⌊x / L⌋ : ℤ) : ℝ) * L ∈ Set.Icc (0 : ℝ) L := by
    have h1' : (⌊x / L⌋ : ℝ) * L ≤ x := (le_div_iff₀ hL).mp (Int.floor_le (x / L))
    have h2' : x < ((⌊x / L⌋ : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))
    rw [Int.cast_neg]; exact ⟨by linarith, by linarith⟩
  rw [← hshift (-⌊x / L⌋)]; exact hM₄ _ hmem

/-- Second-order 2D periodic five-point stencil truncation error bound. -/
theorem periodic_laplacian_truncation_le {M : ℕ} [NeZero M] {h L M₄ : ℝ}
    (hh : 0 < h) (hL : L = (M : ℝ) * h) (u : ℝ × ℝ → ℝ)
    (hu_per_x : ∀ x y : ℝ, u (x + L, y) = u (x, y))
    (hu_per_y : ∀ x y : ℝ, u (x, y + L) = u (x, y))
    (hu_x : ∀ y : ℝ, ContDiff ℝ 4 (fun x ↦ u (x, y)))
    (hu_y : ∀ x : ℝ, ContDiff ℝ 4 (fun y ↦ u (x, y)))
    (hM_x : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ y ∈ Set.Icc (0 : ℝ) L,
      |iteratedDeriv 4 (fun t ↦ u (t, y)) x| ≤ M₄)
    (hM_y : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ y ∈ Set.Icc (0 : ℝ) L,
      |iteratedDeriv 4 (fun t ↦ u (x, t)) y| ≤ M₄) (i j : ZMod M) :
    let uGrid : GridFunc M := fun p ↦ u ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h)
    let x : ℝ := (i.val : ℝ) * h
    let y : ℝ := (j.val : ℝ) * h
    |(discreteLaplacian2D M h *ᵥ uGrid) (i, j) -
        (iteratedDeriv 2 (fun t ↦ u (t, y)) x + iteratedDeriv 2 (fun t ↦ u (x, t)) y)| ≤
      (M₄ / 6) * h ^ 2 := by
  intro uGrid x y
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hnode : ∀ k : ZMod M, (k.val : ℝ) * h ∈ Set.Icc (0 : ℝ) L := fun k ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,
     by rw [hL]; exact mul_le_mul_of_nonneg_right (Nat.cast_lt.mpr (ZMod.val_lt k)).le hh.le⟩
  obtain ⟨hx_p, hx_m⟩ := zmod_shift_eval M hL (g := fun t ↦ u (t, y)) (fun t ↦ hu_per_x t y) i
  obtain ⟨hy_p, hy_m⟩ := zmod_shift_eval M hL (g := fun t ↦ u (x, t)) (fun t ↦ hu_per_y x t) j
  have herr_x := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hh
    (hu_x y).contDiffOn (fun t _ ↦ periodic_iteratedDeriv_bound hL_pos (fun s ↦ hu_per_x s y)
      (fun s hs ↦ hM_x s hs y (hnode j)) t) (a := x)
  have herr_y := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hh
    (hu_y x).contDiffOn (fun t _ ↦ periodic_iteratedDeriv_bound hL_pos (fun s ↦ hu_per_y x s)
      (fun s hs ↦ hM_y x (hnode i) s hs) t) (a := y)
  have hstencil :
      (discreteLaplacian2D M h *ᵥ uGrid) (i, j) =
        (u (x + h, y) - 2 * u (x, y) + u (x - h, y)) / h ^ 2 +
          (u (x, y + h) - 2 * u (x, y) + u (x, y - h)) / h ^ 2 := by
    rw [discreteLaplacian2D_mulVec]; dsimp only [uGrid]; rw [hx_p, hx_m, hy_p, hy_m]
    dsimp only [x, y]; ring
  rw [hstencil,
    show ((u (x + h, y) - 2 * u (x, y) + u (x - h, y)) / h ^ 2 +
          (u (x, y + h) - 2 * u (x, y) + u (x, y - h)) / h ^ 2) -
        (iteratedDeriv 2 (fun t ↦ u (t, y)) x + iteratedDeriv 2 (fun t ↦ u (x, t)) y) =
      ((u (x + h, y) - 2 * u (x, y) + u (x - h, y)) / h ^ 2 -
          iteratedDeriv 2 (fun t ↦ u (t, y)) x) +
        ((u (x, y + h) - 2 * u (x, y) + u (x, y - h)) / h ^ 2 -
          iteratedDeriv 2 (fun t ↦ u (x, t)) y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add herr_x herr_y).trans_eq (by ring))

/-- $L^\infty$ norm form of `periodic_laplacian_truncation_le`. -/
theorem periodic_laplacian_truncation_linfty_le {M : ℕ} [NeZero M] {h L M₄ : ℝ}
    (hh : 0 < h) (hL : L = (M : ℝ) * h) (u : ℝ × ℝ → ℝ)
    (hu_per_x : ∀ x y : ℝ, u (x + L, y) = u (x, y))
    (hu_per_y : ∀ x y : ℝ, u (x, y + L) = u (x, y))
    (hu_x : ∀ y : ℝ, ContDiff ℝ 4 (fun x ↦ u (x, y)))
    (hu_y : ∀ x : ℝ, ContDiff ℝ 4 (fun y ↦ u (x, y)))
    (hM_x : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ y ∈ Set.Icc (0 : ℝ) L,
      |iteratedDeriv 4 (fun t ↦ u (t, y)) x| ≤ M₄)
    (hM_y : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ y ∈ Set.Icc (0 : ℝ) L,
      |iteratedDeriv 4 (fun t ↦ u (x, t)) y| ≤ M₄) :
    let uGrid : GridFunc M := fun p ↦ u ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h)
    let lapU : GridFunc M := fun p ↦
      iteratedDeriv 2 (fun t ↦ u (t, (p.2.val : ℝ) * h)) ((p.1.val : ℝ) * h) +
        iteratedDeriv 2 (fun t ↦ u ((p.1.val : ℝ) * h, t)) ((p.2.val : ℝ) * h)
    linftyNorm (discreteLaplacian2D M h *ᵥ uGrid - lapU) ≤ (M₄ / 6) * h ^ 2 :=
  linftyNorm_le_iff.mpr fun ⟨i, j⟩ ↦
    periodic_laplacian_truncation_le hh hL u hu_per_x hu_per_y hu_x hu_y hM_x hM_y i j

end SpatialConsistency

end Papers.arxiv_2502_04616
