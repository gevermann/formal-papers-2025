module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitchéou, Sylvain Attan,
   "Representations of weighted Rota-Baxter Jacobi-Jordan algebras", arXiv:2508.09394,
   https://arxiv.org/abs/2508.09394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.RingTheory.RotaBaxter.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Volterra Definite-Integral Rota–Baxter Operator on $C(\mathbb{R})$

This module formalizes the analytic definite-integral example of a weight-$0$ Rota–Baxter operator
on the commutative real algebra $C(\mathbb{R})$ of continuous functions $\mathbb{R} \to \mathbb{R}$
from `arXiv:2508.09394v1` (Example 2.2).

For every $f \in C(\mathbb{R})$, the indefinite Volterra integral
$\mathcal{I}(f)(x) = \int_0^x f(t)\,dt$ is strictly differentiable with derivative $f(x)$ at every
$x \in \mathbb{R}$, hence continuous on $\mathbb{R}$, defining an $\mathbb{R}$-linear endomorphism
`volterraIntegralOp : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)`. Integration by parts via the Fundamental Theorem of
Calculus yields the weight-$0$ Rota–Baxter identity
$\mathcal{I}(f)\mathcal{I}(g) = \mathcal{I}(\mathcal{I}(f)g + f\mathcal{I}(g))$. We also establish
non-vacuity and weight-separation benchmarks showing $\mathcal{I}(1)(x) = x$, $\mathcal{I} \ne 0$,
and that $\mathcal{I}$ is a $w$-weighted Rota–Baxter operator if and only if $w = 0$.

## Main declarations

- `Papers.arxiv_2508_09394.volterraIntegralOp`: the $\mathbb{R}$-linear definite-integral
  operator $f \mapsto \left(x \mapsto \int_0^x f(t)\,dt\right)$ on `C(ℝ, ℝ)`, with
  `volterraIntegralOp_def`, `volterraIntegralOp_apply`, and `volterraIntegralOp_apply_zero`.
- `Papers.arxiv_2508_09394.hasStrictDerivAt_volterraIntegralOp`,
  `Papers.arxiv_2508_09394.hasDerivAt_volterraIntegralOp`,
  `Papers.arxiv_2508_09394.deriv_volterraIntegralOp`: pointwise Fundamental Theorem of Calculus
  differentiation formulas.
- `Papers.arxiv_2508_09394.volterraIntegralOp_mul`,
  `Papers.arxiv_2508_09394.isRotaBaxterOperator_volterraIntegralOp`: the weight-$0$ Rota–Baxter
  identity on `C(ℝ, ℝ)`.
- `Papers.arxiv_2508_09394.volterraIntegralOp_one_apply`,
  `Papers.arxiv_2508_09394.volterraIntegralOp_ne_zero`,
  `Papers.arxiv_2508_09394.isRotaBaxterOperator_volterraIntegralOp_iff`,
  `Papers.arxiv_2508_09394.not_isRotaBaxterOperator_volterraIntegralOp_neg_one`: evaluation on
  $1 \in C(\mathbb{R})$, non-vanishing, and exact weight classification.

## Source correspondence

- Source file: `Art3_Corrig__.tex` (`arXiv:2508.09394v1`,
  Section 2 `\label{s2}`).
- Definition 2.1 (`\label{ro}`, $\lambda$-weighted Rota–Baxter operator):
  `IsRotaBaxterOperator` from `PaperLib.RingTheory.RotaBaxter.Basic`.
- Example 2.2 ($\mathcal{I}(f)(x) := \int_0^x f(t)\,dt$ on $A = C(\mathbb{R})$ is a $0$-weighted
  Rota–Baxter operator): `Papers.arxiv_2508_09394.volterraIntegralOp`,
  `Papers.arxiv_2508_09394.hasDerivAt_volterraIntegralOp`,
  `Papers.arxiv_2508_09394.volterraIntegralOp_mul`,
  `Papers.arxiv_2508_09394.isRotaBaxterOperator_volterraIntegralOp`.
-/

public section

namespace Papers.arxiv_2508_09394

private lemma hasStrictDerivAt_intervalIntegral_zero (f : C(ℝ, ℝ)) (x : ℝ) :
    HasStrictDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, f t) (f x) x :=
  intervalIntegral.integral_hasStrictDerivAt_right (f.continuous.intervalIntegrable 0 x)
    (f.continuous.stronglyMeasurableAtFilter _ _) f.continuous.continuousAt

private lemma hasDerivAt_intervalIntegral_zero (f : C(ℝ, ℝ)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, f t) (f x) x :=
  (hasStrictDerivAt_intervalIntegral_zero f x).hasDerivAt

private lemma continuous_intervalIntegral_zero (f : C(ℝ, ℝ)) :
    Continuous (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_intervalIntegral_zero f x).continuousAt

/-- The Volterra definite-integral $\mathbb{R}$-linear operator
$\mathcal{I} : C(\mathbb{R}) \to_{\mathbb{R}} C(\mathbb{R})$ on continuous real-valued functions
on $\mathbb{R}$, sending $f$ to $x \mapsto \int_0^x f(t)\,dt$. -/
noncomputable def volterraIntegralOp : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ) where
  toFun f := ⟨fun x ↦ ∫ t in (0 : ℝ)..x, f t, continuous_intervalIntegral_zero f⟩
  map_add' f g := by
    ext x
    exact intervalIntegral.integral_add (f.continuous.intervalIntegrable 0 x)
      (g.continuous.intervalIntegrable 0 x)
  map_smul' c f := by
    ext x
    exact intervalIntegral.integral_smul c f

/-- Function-level unfolding of `volterraIntegralOp` on $f \in C(\mathbb{R})$. -/
lemma volterraIntegralOp_def (f : C(ℝ, ℝ)) :
    ⇑(volterraIntegralOp f) = fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t := by
  rfl

/-- Pointwise evaluation of `volterraIntegralOp` at $x \in \mathbb{R}$. -/
@[simp, grind =]
lemma volterraIntegralOp_apply (f : C(ℝ, ℝ)) (x : ℝ) :
    volterraIntegralOp f x = ∫ t in (0 : ℝ)..x, f t := by
  rfl

/-- Every Volterra definite integral on $C(\mathbb{R})$ vanishes at the basepoint $0$. -/
lemma volterraIntegralOp_apply_zero (f : C(ℝ, ℝ)) :
    volterraIntegralOp f 0 = 0 := by
  simp [volterraIntegralOp_apply]

/-- For every $f \in C(\mathbb{R})$ and $x \in \mathbb{R}$, `volterraIntegralOp f` has strict
derivative `f x` at `x`. -/
theorem hasStrictDerivAt_volterraIntegralOp (f : C(ℝ, ℝ)) (x : ℝ) :
    HasStrictDerivAt (volterraIntegralOp f) (f x) x := by
  rw [volterraIntegralOp_def]
  exact hasStrictDerivAt_intervalIntegral_zero f x

/-- For every $f \in C(\mathbb{R})$ and $x \in \mathbb{R}$, `volterraIntegralOp f` has derivative
`f x` at `x`. -/
theorem hasDerivAt_volterraIntegralOp (f : C(ℝ, ℝ)) (x : ℝ) :
    HasDerivAt (volterraIntegralOp f) (f x) x :=
  (hasStrictDerivAt_volterraIntegralOp f x).hasDerivAt

/-- Differentiation on $\mathbb{R}$ is a left inverse to `volterraIntegralOp` at every point
$x \in \mathbb{R}$. -/
@[simp]
theorem deriv_volterraIntegralOp (f : C(ℝ, ℝ)) (x : ℝ) :
    deriv (volterraIntegralOp f) x = f x :=
  (hasDerivAt_volterraIntegralOp f x).deriv

/-- Integration-by-parts product identity for `volterraIntegralOp` on $C(\mathbb{R})$:
$\mathcal{I}(f)\mathcal{I}(g) = \mathcal{I}(\mathcal{I}(f)g + f\mathcal{I}(g))$ for all
$f, g \in C(\mathbb{R})$. -/
theorem volterraIntegralOp_mul (f g : C(ℝ, ℝ)) :
    volterraIntegralOp f * volterraIntegralOp g =
      volterraIntegralOp (volterraIntegralOp f * g + f * volterraIntegralOp g) := by
  ext x
  let F : C(ℝ, ℝ) := volterraIntegralOp f
  let G : C(ℝ, ℝ) := volterraIntegralOp g
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ F s * G s) ((F * g + f * G) t) t := by
    intro t _
    change HasDerivAt (fun s : ℝ ↦ F s * G s) (F t * g t + f t * G t) t
    rw [add_comm]
    exact (hasDerivAt_volterraIntegralOp f t).fun_mul (hasDerivAt_volterraIntegralOp g t)
  have hint : IntervalIntegrable (F * g + f * G) MeasureTheory.volume (0 : ℝ) x :=
    (F * g + f * G).continuous.intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  change F x * G x = volterraIntegralOp (F * g + f * G) x
  rw [volterraIntegralOp_apply (F * g + f * G) x, hftc,
    show F 0 = 0 from volterraIntegralOp_apply_zero f, zero_mul, sub_zero]

/-- The Volterra definite-integral operator $\mathcal{I}(f)(x) = \int_0^x f(t)\,dt$ is a
$0$-weighted Rota–Baxter operator on the real algebra $C(\mathbb{R})$. -/
theorem isRotaBaxterOperator_volterraIntegralOp :
    IsRotaBaxterOperator (0 : ℝ) volterraIntegralOp := by
  rw [isRotaBaxterOperator_zero_weight_iff]
  exact volterraIntegralOp_mul

/-- Integrating the constant function $1 \in C(\mathbb{R})$ from $0$ to $x$ yields $x$. -/
theorem volterraIntegralOp_one_apply (x : ℝ) :
    volterraIntegralOp (1 : C(ℝ, ℝ)) x = x := by
  simp [volterraIntegralOp_apply]

/-- The Volterra definite-integral operator on $C(\mathbb{R})$ is nonzero. -/
theorem volterraIntegralOp_ne_zero : volterraIntegralOp ≠ 0 := by
  intro h
  have h1 : volterraIntegralOp (1 : C(ℝ, ℝ)) 1 = 0 := by
    rw [h]
    rfl
  rw [volterraIntegralOp_one_apply] at h1
  exact one_ne_zero h1

/-- The Volterra definite-integral operator on $C(\mathbb{R})$ is a $w$-weighted Rota–Baxter
operator if and only if $w = 0$. -/
theorem isRotaBaxterOperator_volterraIntegralOp_iff {w : ℝ} :
    IsRotaBaxterOperator w volterraIntegralOp ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := h.map_mul_map 1 1
    rw [map_add, ← volterraIntegralOp_mul 1 1, one_mul, map_smul] at h1
    have h0 : w • volterraIntegralOp (1 : C(ℝ, ℝ)) = 0 :=
      add_left_cancel (h1.symm.trans (add_zero _).symm)
    have h2 : (w • volterraIntegralOp (1 : C(ℝ, ℝ))) 1 = 0 := by
      rw [h0]
      rfl
    simpa [ContinuousMap.smul_apply] using h2
  · rintro rfl
    exact isRotaBaxterOperator_volterraIntegralOp

/-- The Volterra definite-integral operator on $C(\mathbb{R})$ is not a $(-1)$-weighted
Rota–Baxter operator. -/
theorem not_isRotaBaxterOperator_volterraIntegralOp_neg_one :
    ¬ IsRotaBaxterOperator (-1 : ℝ) volterraIntegralOp := by
  rw [isRotaBaxterOperator_volterraIntegralOp_iff]
  norm_num

end Papers.arxiv_2508_09394
