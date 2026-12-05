module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın, Nursemin Çavdar,
   Mahmut Ergüt, "Constant curvature curves in dual affine and dual Lorentz-Minkowski planes",
   arXiv:2512.01593, https://arxiv.org/abs/2512.01593. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2512_01593.DualAffineConicModels

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Constant Equiaffine Curvature Curves in the Dual Affine Plane

Classification of curves $\gamma(s) = \alpha(s) + \varepsilon\beta(s)$ in the dual affine plane
$\mathbb{D}^2$ (`Fin 2 → DualNumber ℝ`) with vanishing or constant equiaffine curvature, together
with the straight-line versus parabola dichotomy for vanishing curvature, homogeneous linear maps
between real and dual parts, quadratic curve characterizations, and counterexamples documenting
discrepancies in the source statements for non-zero real curvature.

## Main declarations

* `dualParabolaBeta`, `det2_dualParabolaBeta`, `det2_dualParabolaBeta_eq_zero_iff`,
  `dualParabolaBeta_straightLine_or_parabola`, `cor_eqcurva0`: classification of curves with
  vanishing equiaffine curvature and straight-line versus parabola dichotomy of the dual part.
* `dualConstCurvBetaZero`, `dualConstCurvBetaPos`, `dualConstCurvBetaNeg`,
  `thm_eqcurva01_case_a`, `thm_eqcurva01_case_b_repaired`, `thm_eqcurva01_case_c_repaired`,
  `thm_eqcurva01_repaired`: full classification of dual affine curves with constant equiaffine
  curvature $\kappa_\gamma = r + \varepsilon m$.
* `dualHomMatrixPos`, `dualHomMatrixNeg`, `dualConstCurvBetaPos_zero_eq_mulVec`,
  `det_dualHomMatrixPos`, `dualConstCurvBetaNeg_zero_eq_mulVec`, `det_dualHomMatrixNeg`,
  `cor_eqcurva02_paper_subfamily`, `cor_eqcurva02_repaired_quadratic`: homogeneous linear maps
  relating real and dual parts when $m = 0$ and repaired quadratic curve characterization.
* `erratum_line373_sign`, `erratum_eqcurva01_pos_nonzero_dual`,
  `erratum_eqcurva01_neg_nonzero_dual`, `erratum_eqcurva01_pos_missing_hom_mode`,
  `erratum_eqcurva01_neg_missing_hom_mode`, `erratum_eqcurva02_mixed_constant_curvature`,
  `erratum_eqcurva02_pos_noncircular_ellipse`, `erratum_eqcurva02_neg_sign_obstruction`:
  counterexamples and sign clarifications for the unamended Section 3 statements.

## Source correspondence

* `dualcurves.tex`, Section 3: the vanishing
  curvature dual curve `\eqref{eqk=ksys00}` and its straight-line versus parabola remark,
  Corollary `\label{eqcurva0}`, Theorem `\label{eqcurva01}`, the linear transformations $A$ in
  the elliptic and hyperbolic cases, and Corollary `\label{eqcurva02}`.

## Formalization Notes

See `README.md#formalization-notes` and the `erratum_*` counterexamples below.
-/

public section

open Set DualNumber TrivSqZeroExt
open scoped Matrix Topology

namespace Papers.arxiv_2512_01593

/-! ### 1. Curves with Vanishing and Constant Dual Equiaffine Curvature -/

section ConstantCurvatureModels

/-- Dual part of a dual affine curve with vanishing equiaffine curvature,
$\beta(s) = (c_0 s^2 + c_1 s, -\frac{c_1}{2} s^2 + c_2 s) + \beta_0$. -/
noncomputable def dualParabolaBeta (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  ![c₀ * s ^ 2 + c₁ * s, -(c₁ / 2) * s ^ 2 + c₂ * s] + β₀

/-- Definitional formula for `dualParabolaBeta`. -/
theorem dualParabolaBeta_def (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    dualParabolaBeta c₀ c₁ c₂ β₀ s =
      ![c₀ * s ^ 2 + c₁ * s, -(c₁ / 2) * s ^ 2 + c₂ * s] + β₀ := by rfl

private lemma hasDerivAt_dualParabolaBeta (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (u : ℝ) :
    HasDerivAt (dualParabolaBeta c₀ c₁ c₂ β₀) ![2 * c₀ * u + c₁, -c₁ * u + c₂] u := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [dualParabolaBeta_def] using
      ((((hasDerivAt_pow 2 u).const_mul c₀).add
        ((hasDerivAt_id' u).const_mul c₁)).add_const (β₀ 0)).congr_deriv (by ring)
  · simpa [dualParabolaBeta_def] using
      ((((hasDerivAt_pow 2 u).const_mul (-(c₁ / 2))).add
        ((hasDerivAt_id' u).const_mul c₂)).add_const (β₀ 1)).congr_deriv (by ring)

private lemma deriv_dualParabolaBeta (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) :
    deriv (dualParabolaBeta c₀ c₁ c₂ β₀) = fun u ↦ ![2 * c₀ * u + c₁, -c₁ * u + c₂] :=
  funext fun u ↦ (hasDerivAt_dualParabolaBeta c₀ c₁ c₂ β₀ u).deriv

private lemma hasDerivAt_deriv_dualParabolaBeta (c₀ c₁ c₂ : ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ![2 * c₀ * t + c₁, -c₁ * t + c₂]) ![2 * c₀, -c₁] u := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa using (((hasDerivAt_id' u).const_mul (2 * c₀)).add_const c₁).congr_deriv (by ring)
  · simpa using (((hasDerivAt_id' u).const_mul (-c₁)).add_const c₂).congr_deriv (by ring)

private lemma deriv2_dualParabolaBeta (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) :
    deriv (deriv (dualParabolaBeta c₀ c₁ c₂ β₀)) = fun _ ↦ ![2 * c₀, -c₁] := by
  rw [deriv_dualParabolaBeta]
  exact funext fun u ↦ (hasDerivAt_deriv_dualParabolaBeta c₀ c₁ c₂ u).deriv

private lemma deriv3_dualParabolaBeta (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) :
    deriv (deriv (deriv (dualParabolaBeta c₀ c₁ c₂ β₀))) = fun _ ↦ 0 := by
  rw [deriv2_dualParabolaBeta]
  exact funext fun u ↦ deriv_const u _

/-- Constant affine Wronskian of the dual part `dualParabolaBeta`:
$(\beta'(s), \beta''(s)) = -(c_1^2 + 2 c_0 c_2)$. -/
theorem det2_dualParabolaBeta (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    det2 (deriv (dualParabolaBeta c₀ c₁ c₂ β₀) s)
      (deriv (deriv (dualParabolaBeta c₀ c₁ c₂ β₀)) s) = -(c₁ ^ 2 + 2 * c₀ * c₂) := by
  rw [deriv2_dualParabolaBeta, deriv_dualParabolaBeta]
  simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The affine Wronskian of `dualParabolaBeta` vanishes at `s` if and only if
$c_1^2 + 2 c_0 c_2 = 0$. -/
theorem det2_dualParabolaBeta_eq_zero_iff (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    det2 (deriv (dualParabolaBeta c₀ c₁ c₂ β₀) s)
      (deriv (deriv (dualParabolaBeta c₀ c₁ c₂ β₀)) s) = 0 ↔ c₁ ^ 2 + 2 * c₀ * c₂ = 0 := by
  rw [det2_dualParabolaBeta, neg_eq_zero]

/-- Straight-line versus parabola geometric classification of `dualParabolaBeta` from the remark
preceding Corollary `\label{eqcurva0}`:
* when $c_1^2 + 2 c_0 c_2 = 0$, the affine Wronskian vanishes identically and the image of
  `dualParabolaBeta` lies on a single straight line through $\beta_0$ in $\mathbb{R}^2$;
* when $c_1^2 + 2 c_0 c_2 \neq 0$, `dualParabolaBeta` is non-degenerate with constant nonzero
  affine Wronskian $-(c_1^2 + 2 c_0 c_2)$, vanishing third derivative, vanishing real equiaffine
  curvature, and is an invertible affine image of `parabolaModel`. -/
theorem dualParabolaBeta_straightLine_or_parabola (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) :
    (c₁ ^ 2 + 2 * c₀ * c₂ = 0 →
      (∀ s, det2 (deriv (dualParabolaBeta c₀ c₁ c₂ β₀) s)
        (deriv (deriv (dualParabolaBeta c₀ c₁ c₂ β₀)) s) = 0) ∧
      ∃ n : Fin 2 → ℝ, n ≠ 0 ∧ ∀ s,
        n 0 * (dualParabolaBeta c₀ c₁ c₂ β₀ s 0 - β₀ 0) +
          n 1 * (dualParabolaBeta c₀ c₁ c₂ β₀ s 1 - β₀ 1) = 0) ∧
    (c₁ ^ 2 + 2 * c₀ * c₂ ≠ 0 →
      (∀ s, det2 (deriv (dualParabolaBeta c₀ c₁ c₂ β₀) s)
        (deriv (deriv (dualParabolaBeta c₀ c₁ c₂ β₀)) s) = -(c₁ ^ 2 + 2 * c₀ * c₂)) ∧
      -(c₁ ^ 2 + 2 * c₀ * c₂) ≠ 0 ∧
      (∀ s, deriv (deriv (deriv (dualParabolaBeta c₀ c₁ c₂ β₀))) s = 0) ∧
      (∀ s, Affine.equiaffineCurvature Affine.planarDetForm
        (finTwoToEuclid ∘ dualParabolaBeta c₀ c₁ c₂ β₀) s = 0) ∧
      ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 ∧ ∀ s,
        dualParabolaBeta c₀ c₁ c₂ β₀ s = A *ᵥ parabolaModel s + β₀) := by
  constructor
  · intro h0
    refine ⟨fun s ↦ (det2_dualParabolaBeta_eq_zero_iff c₀ c₁ c₂ β₀ s).mpr h0, ?_⟩
    by_cases hc0 : c₀ = 0
    · have hc1 : c₁ = 0 := by rw [hc0] at h0; nlinarith
      refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), fun s ↦ ?_⟩
      simp [dualParabolaBeta_def, hc0, hc1]
    · refine ⟨![c₁, 2 * c₀], fun h ↦ mul_ne_zero two_ne_zero hc0 (congrFun h 1), fun s ↦ ?_⟩
      simp only [dualParabolaBeta_def, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_sub_cancel_right]
      linear_combination s * h0
  · intro hne
    have he1 : deriv (finTwoToEuclid ∘ dualParabolaBeta c₀ c₁ c₂ β₀) =
        fun u ↦ finTwoToEuclid ![2 * c₀ * u + c₁, -c₁ * u + c₂] := funext fun u ↦
      (finTwoToEuclid.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_dualParabolaBeta c₀ c₁ c₂ β₀ u)).deriv
    have he2 : deriv (deriv (finTwoToEuclid ∘ dualParabolaBeta c₀ c₁ c₂ β₀)) =
        fun _ ↦ finTwoToEuclid ![2 * c₀, -c₁] := by
      rw [he1]
      exact funext fun u ↦ (finTwoToEuclid.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_deriv_dualParabolaBeta c₀ c₁ c₂ u)).deriv
    have he3 : deriv (deriv (deriv (finTwoToEuclid ∘ dualParabolaBeta c₀ c₁ c₂ β₀))) =
        fun _ ↦ 0 := by
      rw [he2]; exact funext fun u ↦ deriv_const u _
    refine ⟨det2_dualParabolaBeta c₀ c₁ c₂ β₀, neg_ne_zero.mpr hne,
      fun s ↦ by rw [deriv3_dualParabolaBeta], fun s ↦ ?_,
      Matrix.of ![![c₁, 2 * c₀], ![c₂, -c₁]], ?_, fun s ↦ ?_⟩
    · rw [Affine.equiaffineCurvature_apply, he3]
      exact Affine.planarDetForm.map_coord_zero (i := 1) rfl
    · rw [Matrix.det_fin_two_of]; intro hdet; exact hne (by linarith)
    · ext i; fin_cases i <;> simp [dualParabolaBeta_def, parabolaModel_def] <;> ring

/-- Dual part of a dual affine curve with constant curvature $\kappa_\gamma = \varepsilon m$
($r = 0$, arbitrary $m$). -/
noncomputable def dualConstCurvBetaZero (m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  ![-m * s ^ 3 / 6 + c₀ * s ^ 2 + c₁ * s, -m * s ^ 4 / 24 - c₁ / 2 * s ^ 2 + c₂ * s] + β₀

/-- Definitional formula for `dualConstCurvBetaZero`. -/
theorem dualConstCurvBetaZero_def (m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    dualConstCurvBetaZero m c₀ c₁ c₂ β₀ s =
      ![-m * s ^ 3 / 6 + c₀ * s ^ 2 + c₁ * s, -m * s ^ 4 / 24 - c₁ / 2 * s ^ 2 + c₂ * s] + β₀ := by
  rfl

/-- At $m = 0$, `dualConstCurvBetaZero` reduces identically to `dualParabolaBeta`. -/
theorem dualConstCurvBetaZero_zero_eq (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    dualConstCurvBetaZero 0 c₀ c₁ c₂ β₀ s = dualParabolaBeta c₀ c₁ c₂ β₀ s := by
  ext i; fin_cases i <;> simp [dualConstCurvBetaZero_def, dualParabolaBeta_def]

/-- General dual part of a dual affine curve with constant curvature $\kappa_\gamma = r +
\varepsilon m$ for $r > 0$ and arbitrary $m \in \mathbb{R}$. -/
noncomputable def dualConstCurvBetaPos (r m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  (-(3 * m) / (4 * r)) • ellipseModel r s +
    (m / (2 * r) * s + c₂) •
      ![Real.cos (Real.sqrt r * s), Real.sin (Real.sqrt r * s) / Real.sqrt r] +
    ![c₀ * Real.cos (Real.sqrt r * s) + c₁ * Real.sin (Real.sqrt r * s),
      -c₀ / Real.sqrt r * Real.sin (Real.sqrt r * s) +
        c₁ / Real.sqrt r * Real.cos (Real.sqrt r * s)] + β₀

/-- Definitional formula for `dualConstCurvBetaPos`. -/
theorem dualConstCurvBetaPos_def (r m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    dualConstCurvBetaPos r m c₀ c₁ c₂ β₀ s =
      (-(3 * m) / (4 * r)) • ellipseModel r s +
        (m / (2 * r) * s + c₂) •
          ![Real.cos (Real.sqrt r * s), Real.sin (Real.sqrt r * s) / Real.sqrt r] +
        ![c₀ * Real.cos (Real.sqrt r * s) + c₁ * Real.sin (Real.sqrt r * s),
          -c₀ / Real.sqrt r * Real.sin (Real.sqrt r * s) +
            c₁ / Real.sqrt r * Real.cos (Real.sqrt r * s)] + β₀ := by rfl

/-- General dual part of a dual affine curve with constant curvature $\kappa_\gamma = r +
\varepsilon m$ for $r < 0$ and arbitrary $m \in \mathbb{R}$. -/
noncomputable def dualConstCurvBetaNeg (r m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  (-(3 * m) / (4 * r)) • hyperbolaModel r s +
    (m / (2 * r) * s + c₂) •
      ![Real.cosh (Real.sqrt (-r) * s), Real.sinh (Real.sqrt (-r) * s) / Real.sqrt (-r)] +
    ![c₀ * Real.cosh (Real.sqrt (-r) * s) + c₁ * Real.sinh (Real.sqrt (-r) * s),
      -c₀ / Real.sqrt (-r) * Real.sinh (Real.sqrt (-r) * s) -
        c₁ / Real.sqrt (-r) * Real.cosh (Real.sqrt (-r) * s)] + β₀

/-- Definitional formula for `dualConstCurvBetaNeg`. -/
theorem dualConstCurvBetaNeg_def (r m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    dualConstCurvBetaNeg r m c₀ c₁ c₂ β₀ s =
      (-(3 * m) / (4 * r)) • hyperbolaModel r s +
        (m / (2 * r) * s + c₂) •
          ![Real.cosh (Real.sqrt (-r) * s), Real.sinh (Real.sqrt (-r) * s) / Real.sqrt (-r)] +
        ![c₀ * Real.cosh (Real.sqrt (-r) * s) + c₁ * Real.sinh (Real.sqrt (-r) * s),
          -c₀ / Real.sqrt (-r) * Real.sinh (Real.sqrt (-r) * s) -
            c₁ / Real.sqrt (-r) * Real.cosh (Real.sqrt (-r) * s)] + β₀ := by rfl

private lemma contDiff_dualConstCurvBetaZero (m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) :
    ContDiff ℝ ⊤ (dualConstCurvBetaZero m c₀ c₁ c₂ β₀) := by
  have h1 : ContDiff ℝ ⊤ (fun s : ℝ ↦ -m * s ^ 3 / 6 + c₀ * s ^ 2 + c₁ * s) :=
    (((contDiff_const.mul (contDiff_id.pow 3)).div_const 6).add
      (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ⊤ (fun s : ℝ ↦ -m * s ^ 4 / 24 - c₁ / 2 * s ^ 2 + c₂ * s) :=
    (((contDiff_const.mul (contDiff_id.pow 4)).div_const 24).sub
      (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id)
  exact (contDiff_fin2 h1 h2).add contDiff_const

private lemma contDiff_dualConstCurvBetaPos (r m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) :
    ContDiff ℝ ⊤ (dualConstCurvBetaPos r m c₀ c₁ c₂ β₀) := by
  have hcos : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.cos (Real.sqrt r * s)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.sin (Real.sqrt r * s)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hlin : ContDiff ℝ ⊤ (fun s : ℝ ↦ m / (2 * r) * s + c₂) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact ((((contDiff_ellipseModel r).const_smul (-(3 * m) / (4 * r))).add
    (hlin.smul (contDiff_fin2 hcos (hsin.div_const (Real.sqrt r))))).add
    (contDiff_fin2 ((contDiff_const.mul hcos).add (contDiff_const.mul hsin))
      ((contDiff_const.mul hsin).add (contDiff_const.mul hcos)))).add contDiff_const

private lemma contDiff_dualConstCurvBetaNeg (r m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) :
    ContDiff ℝ ⊤ (dualConstCurvBetaNeg r m c₀ c₁ c₂ β₀) := by
  have hcosh : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.cosh (Real.sqrt (-r) * s)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  have hsinh : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.sinh (Real.sqrt (-r) * s)) :=
    Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)
  have hlin : ContDiff ℝ ⊤ (fun s : ℝ ↦ m / (2 * r) * s + c₂) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact ((((contDiff_hyperbolaModel r).const_smul (-(3 * m) / (4 * r))).add
    (hlin.smul (contDiff_fin2 hcosh (hsinh.div_const (Real.sqrt (-r)))))).add
    (contDiff_fin2 ((contDiff_const.mul hcosh).add (contDiff_const.mul hsinh))
      ((contDiff_const.mul hsinh).sub (contDiff_const.mul hcosh)))).add contDiff_const

private lemma hasDerivAt_dualConstCurvBetaZero (m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    let y : ℝ → ℝ := fun u ↦ (m / 3) * u ^ 3 - 2 * c₀ * u ^ 2 - 2 * c₁ * u + c₂
    HasDerivAt (dualConstCurvBetaZero m c₀ c₁ c₂ β₀)
      ((-(1 / 2 : ℝ) * deriv y s) • deriv parabolaModel s +
        y s • deriv (deriv parabolaModel) s) s := by
  intro y
  have hy' : deriv y s = m * s ^ 2 - 4 * c₀ * s - 2 * c₁ :=
    ((((((hasDerivAt_pow 3 s).const_mul (m / 3)).sub
      ((hasDerivAt_pow 2 s).const_mul (2 * c₀))).sub
      ((hasDerivAt_id' s).const_mul (2 * c₁))).add_const c₂).congr_deriv (by ring)).deriv
  have h0 : HasDerivAt (fun u ↦ -m * u ^ 3 / 6 + c₀ * u ^ 2 + c₁ * u + β₀ 0)
      (-m * s ^ 2 / 2 + 2 * c₀ * s + c₁) s :=
    ((((((hasDerivAt_pow 3 s).const_mul (-m)).div_const 6).add
      ((hasDerivAt_pow 2 s).const_mul c₀)).add
      ((hasDerivAt_id' s).const_mul c₁)).add_const (β₀ 0)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u ↦ -m * u ^ 4 / 24 - c₁ / 2 * u ^ 2 + c₂ * u + β₀ 1)
      (-m * s ^ 3 / 6 - c₁ * s + c₂) s :=
    ((((((hasDerivAt_pow 4 s).const_mul (-m)).div_const 24).sub
      ((hasDerivAt_pow 2 s).const_mul (c₁ / 2))).add
      ((hasDerivAt_id' s).const_mul c₂)).add_const (β₀ 1)).congr_deriv (by ring)
  rw [deriv2_parabolaModel, deriv_parabolaModel, hasDerivAt_pi]; intro i; fin_cases i
  · simpa [dualConstCurvBetaZero_def, hy', y] using h0.congr_deriv (by ring)
  · simpa [dualConstCurvBetaZero_def, hy', y] using h1.congr_deriv (by ring)

private lemma hasDerivAt_dualConstCurvBetaPos {r : ℝ} (hr : 0 < r)
    (m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    let y : ℝ → ℝ := fun u ↦
      (m / (2 * r)) * u + c₂ - c₀ * Real.cos (2 * Real.sqrt r * u) -
        c₁ * Real.sin (2 * Real.sqrt r * u)
    HasDerivAt (dualConstCurvBetaPos r m c₀ c₁ c₂ β₀)
      ((-(1 / 2 : ℝ) * deriv y s) • deriv (ellipseModel r) s +
        y s • deriv (deriv (ellipseModel r)) s) s := by
  intro y
  let ω := Real.sqrt r
  have hω : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hy' : deriv y s =
      m / (2 * r) + 2 * ω * c₀ * Real.sin (2 * ω * s) - 2 * ω * c₁ * Real.cos (2 * ω * s) :=
    ((((((hasDerivAt_id' s).const_mul (m / (2 * r))).add_const c₂).sub
      ((hasDerivAt_cos_mul (2 * ω) s).const_mul c₀)).sub
      ((hasDerivAt_sin_mul (2 * ω) s).const_mul c₁)).congr_deriv (by ring)).deriv
  have hα : HasDerivAt (ellipseModel r) (deriv (ellipseModel r) s) s :=
    ((contDiff_ellipseModel r).differentiable (by simp) s).hasDerivAt
  have hα' : HasDerivAt (fun u ↦ ![Real.cos (ω * u), Real.sin (ω * u) / ω])
      (deriv (deriv (ellipseModel r)) s) s := by
    rw [deriv2_ellipseModel hr, hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_cos_mul ω s
    · exact ((hasDerivAt_sin_mul ω s).div_const ω).congr_deriv (by
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact mul_div_cancel_left₀ _ hω)
  have hlin : HasDerivAt (fun u ↦ m / (2 * r) * u + c₂) (m / (2 * r)) s :=
    (((hasDerivAt_id' s).const_mul (m / (2 * r))).add_const c₂).congr_deriv (by ring)
  have hv : HasDerivAt (fun u ↦
      ![c₀ * Real.cos (ω * u) + c₁ * Real.sin (ω * u),
        -c₀ / ω * Real.sin (ω * u) + c₁ / ω * Real.cos (ω * u)])
      ![-c₀ * ω * Real.sin (ω * s) + c₁ * ω * Real.cos (ω * s),
        -c₀ * Real.cos (ω * s) - c₁ * Real.sin (ω * s)] s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact (((hasDerivAt_cos_mul ω s).const_mul c₀).add
        ((hasDerivAt_sin_mul ω s).const_mul c₁)).congr_deriv
        (by simp only [Fin.zero_eta, Matrix.cons_val_zero]; ring)
    · exact (((hasDerivAt_sin_mul ω s).const_mul (-c₀ / ω)).add
        ((hasDerivAt_cos_mul ω s).const_mul (c₁ / ω))).congr_deriv (by
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          linear_combination -Real.cos (ω * s) * div_mul_cancel₀ c₀ hω -
            Real.sin (ω * s) * div_mul_cancel₀ c₁ hω)
  have htot := (((hα.const_smul (-(3 * m) / (4 * r))).add (hlin.smul hα')).add hv).add_const β₀
  refine htot.congr_deriv ?_
  have hcos2 : Real.cos (2 * Real.sqrt r * s) =
      Real.cos (Real.sqrt r * s) ^ 2 - Real.sin (Real.sqrt r * s) ^ 2 := by
    rw [show 2 * Real.sqrt r * s = 2 * (Real.sqrt r * s) by ring, Real.cos_two_mul']
  have hsin2 : Real.sin (2 * Real.sqrt r * s) =
      2 * Real.sin (Real.sqrt r * s) * Real.cos (Real.sqrt r * s) := by
    rw [show 2 * Real.sqrt r * s = 2 * (Real.sqrt r * s) by ring, Real.sin_two_mul]
  have hid := Real.cos_sq_add_sin_sq (Real.sqrt r * s)
  rw [deriv2_ellipseModel hr, deriv_ellipseModel hr]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy', y, ω,
      Matrix.cons_val_zero, hcos2, hsin2]
    linear_combination (c₀ * Real.sqrt r * Real.sin (Real.sqrt r * s) -
      c₁ * Real.sqrt r * Real.cos (Real.sqrt r * s)) * hid
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy', y, ω,
      Matrix.cons_val_one, Matrix.cons_val_zero, hcos2, hsin2]
    linear_combination (c₀ * Real.cos (Real.sqrt r * s) + c₁ * Real.sin (Real.sqrt r * s)) * hid +
      (c₀ * (2 * Real.sin (Real.sqrt r * s) * Real.cos (Real.sqrt r * s)) -
        c₁ * (Real.cos (Real.sqrt r * s) ^ 2 - Real.sin (Real.sqrt r * s) ^ 2)) *
        mul_div_cancel₀ (Real.sin (Real.sqrt r * s)) hω

private lemma hasDerivAt_dualConstCurvBetaNeg {r : ℝ} (hr : r < 0)
    (m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    let y : ℝ → ℝ := fun u ↦
      (m / (2 * r)) * u + c₂ - c₀ * Real.cosh (2 * Real.sqrt (-r) * u) -
        c₁ * Real.sinh (2 * Real.sqrt (-r) * u)
    HasDerivAt (dualConstCurvBetaNeg r m c₀ c₁ c₂ β₀)
      ((-(1 / 2 : ℝ) * deriv y s) • deriv (hyperbolaModel r) s +
        y s • deriv (deriv (hyperbolaModel r)) s) s := by
  intro y
  let ω := Real.sqrt (-r)
  have hω : Real.sqrt (-r) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hr)).ne'
  have hy' : deriv y s =
      m / (2 * r) - 2 * ω * c₀ * Real.sinh (2 * ω * s) - 2 * ω * c₁ * Real.cosh (2 * ω * s) :=
    ((((((hasDerivAt_id' s).const_mul (m / (2 * r))).add_const c₂).sub
      ((hasDerivAt_cosh_mul (2 * ω) s).const_mul c₀)).sub
      ((hasDerivAt_sinh_mul (2 * ω) s).const_mul c₁)).congr_deriv (by ring)).deriv
  have hα : HasDerivAt (hyperbolaModel r) (deriv (hyperbolaModel r) s) s :=
    ((contDiff_hyperbolaModel r).differentiable (by simp) s).hasDerivAt
  have hα' : HasDerivAt (fun u ↦ ![Real.cosh (ω * u), Real.sinh (ω * u) / ω])
      (deriv (deriv (hyperbolaModel r)) s) s := by
    rw [deriv2_hyperbolaModel hr, hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_cosh_mul ω s
    · exact ((hasDerivAt_sinh_mul ω s).div_const ω).congr_deriv (by
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact mul_div_cancel_left₀ _ hω)
  have hlin : HasDerivAt (fun u ↦ m / (2 * r) * u + c₂) (m / (2 * r)) s :=
    (((hasDerivAt_id' s).const_mul (m / (2 * r))).add_const c₂).congr_deriv (by ring)
  have hv : HasDerivAt (fun u ↦
      ![c₀ * Real.cosh (ω * u) + c₁ * Real.sinh (ω * u),
        -c₀ / ω * Real.sinh (ω * u) - c₁ / ω * Real.cosh (ω * u)])
      ![c₀ * ω * Real.sinh (ω * s) + c₁ * ω * Real.cosh (ω * s),
        -c₀ * Real.cosh (ω * s) - c₁ * Real.sinh (ω * s)] s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact (((hasDerivAt_cosh_mul ω s).const_mul c₀).add
        ((hasDerivAt_sinh_mul ω s).const_mul c₁)).congr_deriv
        (by simp only [Fin.zero_eta, Matrix.cons_val_zero]; ring)
    · exact (((hasDerivAt_sinh_mul ω s).const_mul (-c₀ / ω)).sub
        ((hasDerivAt_cosh_mul ω s).const_mul (c₁ / ω))).congr_deriv (by
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          linear_combination -Real.cosh (ω * s) * div_mul_cancel₀ c₀ hω -
            Real.sinh (ω * s) * div_mul_cancel₀ c₁ hω)
  have htot := (((hα.const_smul (-(3 * m) / (4 * r))).add (hlin.smul hα')).add hv).add_const β₀
  refine htot.congr_deriv ?_
  have hcosh2 : Real.cosh (2 * Real.sqrt (-r) * s) =
      Real.cosh (Real.sqrt (-r) * s) ^ 2 + Real.sinh (Real.sqrt (-r) * s) ^ 2 := by
    rw [show 2 * Real.sqrt (-r) * s = Real.sqrt (-r) * s + Real.sqrt (-r) * s by ring,
      Real.cosh_add]; ring
  have hsinh2 : Real.sinh (2 * Real.sqrt (-r) * s) =
      2 * Real.sinh (Real.sqrt (-r) * s) * Real.cosh (Real.sqrt (-r) * s) := by
    rw [show 2 * Real.sqrt (-r) * s = Real.sqrt (-r) * s + Real.sqrt (-r) * s by ring,
      Real.sinh_add]; ring
  have hid := Real.cosh_sq_sub_sinh_sq (Real.sqrt (-r) * s)
  rw [deriv2_hyperbolaModel hr, deriv_hyperbolaModel hr]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy', y, ω,
      Matrix.cons_val_zero, hcosh2, hsinh2]
    linear_combination (-c₀ * Real.sqrt (-r) * Real.sinh (Real.sqrt (-r) * s) -
      c₁ * Real.sqrt (-r) * Real.cosh (Real.sqrt (-r) * s)) * hid
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy', y, ω,
      Matrix.cons_val_one, Matrix.cons_val_zero, hcosh2, hsinh2]
    linear_combination (c₀ * Real.cosh (Real.sqrt (-r) * s) +
        c₁ * Real.sinh (Real.sqrt (-r) * s)) * hid -
      (c₀ * (2 * Real.sinh (Real.sqrt (-r) * s) * Real.cosh (Real.sqrt (-r) * s)) +
        c₁ * (Real.cosh (Real.sqrt (-r) * s) ^ 2 + Real.sinh (Real.sqrt (-r) * s) ^ 2)) *
        mul_div_cancel₀ (Real.sinh (Real.sqrt (-r) * s)) hω

private lemma model_arc_and_curv {α₀ β₀ : ℝ → Fin 2 → ℝ} {r m : ℝ}
    (hα_cd : ContDiff ℝ ⊤ α₀) (hβ_cd : ContDiff ℝ ⊤ β₀)
    (hα_spec : Affine.IsEquiaffineArcLengthOn Affine.planarDetForm (finTwoToEuclid ∘ α₀) univ ∧
      ∀ s ∈ (univ : Set ℝ),
        Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ α₀) s = r)
    {y : ℝ → ℝ} (hy_cd : ContDiff ℝ ⊤ y)
    (hy_ode : ∀ s, deriv (deriv (deriv y)) s + 4 * r * deriv y s = 2 * m)
    (hβ_deriv : ∀ s, HasDerivAt β₀
      ((-(1 / 2 : ℝ) * deriv y s) • deriv α₀ s + y s • deriv (deriv α₀) s) s) :
    let γ₀ := fun s ↦ dualVecMk (α₀ s) (β₀ s)
    ContDiff ℝ ⊤ γ₀ ∧ IsDualEquiaffineArcLengthOn γ₀ univ ∧
      ∀ s, dualEquiaffineCurvature γ₀ s = (r, m) := by
  intro γ₀
  have hγ_cd : ContDiff ℝ ⊤ γ₀ := by
    have h : γ₀ = fun s ↦ dualVecInlCLM (α₀ s) + dualVecInrCLM (β₀ s) :=
      funext fun s ↦ dualVecMk_eq_inl_add_inr _ _
    exact h ▸ (dualVecInlCLM.contDiff.comp hα_cd).add (dualVecInrCLM.contDiff.comp hβ_cd)
  have hκ_eq : Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ α₀) =
      fun _ ↦ r := funext fun s ↦ hα_spec.2 s (mem_univ s)
  have hpair := (isDualEquiaffineArcLengthOn_and_curvature_eq_pair_iff isOpen_univ
    (fun s _ ↦ hγ_cd.contDiffAt.of_le (by simp)) hα_spec.1 (fun _ ↦ m)).mpr
    ⟨fun s ↦ -(1 / 2 : ℝ) * deriv y s, y,
      fun s _ ↦ ⟨contDiffAt_const.mul
        ((hy_cd.contDiffAt.of_le (by simp : (3 : WithTop ℕ∞) ≤ ⊤)).derivWithin
          (m := 2) (by norm_num)), hy_cd.contDiffAt.of_le (by simp)⟩,
      fun s _ ↦ (hβ_deriv s).deriv,
      fun s _ ↦ ⟨rfl, by
        rw [show dualVecReal ∘ γ₀ = α₀ from rfl, hκ_eq, deriv_const]
        linarith [hy_ode s]⟩⟩
  exact ⟨hγ_cd, hpair.1, fun s ↦ by
    have hs := hpair.2 s (mem_univ s)
    rwa [show dualVecReal ∘ γ₀ = α₀ from rfl, hα_spec.2 s (mem_univ s)] at hs⟩

private lemma dualConstCurvBetaZero_spec (m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) :
    let γ₀ := fun s ↦ dualVecMk (parabolaModel s) (dualConstCurvBetaZero m c₀ c₁ c₂ β₀ s)
    ContDiff ℝ ⊤ γ₀ ∧ IsDualEquiaffineArcLengthOn γ₀ univ ∧
      ∀ s, dualEquiaffineCurvature γ₀ s = (0, m) := by
  let y : ℝ → ℝ := fun u ↦ (m / 3) * u ^ 3 - 2 * c₀ * u ^ 2 - 2 * c₁ * u + c₂
  have hy_cd : ContDiff ℝ ⊤ y :=
    (((contDiff_const.mul (contDiff_id.pow 3)).sub
      (contDiff_const.mul (contDiff_id.pow 2))).sub
      (contDiff_const.mul contDiff_id)).add contDiff_const
  have hy_ode : ∀ s, deriv (deriv (deriv y)) s + 4 * 0 * deriv y s = 2 * m := fun s ↦ by
    have h := (ode_third_deriv_eq_const_iff univ_nonempty isOpen_univ convex_univ
      (fun _ _ ↦ hy_cd.contDiffAt.of_le (by simp)) m).mpr
      ⟨-2 * c₀, -2 * c₁, c₂, fun u _ ↦ by dsimp only [y]; ring⟩ s (mem_univ s)
    linarith
  exact model_arc_and_curv contDiff_parabolaModel (contDiff_dualConstCurvBetaZero m c₀ c₁ c₂ β₀)
    real_spec_parabolaModel hy_cd hy_ode (hasDerivAt_dualConstCurvBetaZero m c₀ c₁ c₂ β₀)

private lemma dualConstCurvBetaPos_spec {r : ℝ} (hr : 0 < r) (m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) :
    let γ₀ := fun s ↦ dualVecMk (ellipseModel r s) (dualConstCurvBetaPos r m c₀ c₁ c₂ β₀ s)
    ContDiff ℝ ⊤ γ₀ ∧ IsDualEquiaffineArcLengthOn γ₀ univ ∧
      ∀ s, dualEquiaffineCurvature γ₀ s = (r, m) := by
  let y : ℝ → ℝ := fun u ↦
    (m / (2 * r)) * u + c₂ - c₀ * Real.cos (2 * Real.sqrt r * u) -
      c₁ * Real.sin (2 * Real.sqrt r * u)
  have hy_cd : ContDiff ℝ ⊤ y :=
    (((contDiff_const.mul contDiff_id).add contDiff_const).sub
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).sub
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hy_ode : ∀ s, deriv (deriv (deriv y)) s + 4 * r * deriv y s = 2 * m := fun s ↦
    (ode_third_deriv_add_four_mul_iff univ_nonempty isOpen_univ convex_univ
      (fun _ _ ↦ hy_cd.contDiffAt.of_le (by simp)) hr m).mpr
      ⟨c₀, c₁, c₂, fun _ _ ↦ rfl⟩ s (mem_univ s)
  exact model_arc_and_curv (contDiff_ellipseModel r)
    (contDiff_dualConstCurvBetaPos r m c₀ c₁ c₂ β₀) (real_spec_ellipseModel hr) hy_cd hy_ode
    (hasDerivAt_dualConstCurvBetaPos hr m c₀ c₁ c₂ β₀)

private lemma dualConstCurvBetaNeg_spec {r : ℝ} (hr : r < 0) (m c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) :
    let γ₀ := fun s ↦ dualVecMk (hyperbolaModel r s) (dualConstCurvBetaNeg r m c₀ c₁ c₂ β₀ s)
    ContDiff ℝ ⊤ γ₀ ∧ IsDualEquiaffineArcLengthOn γ₀ univ ∧
      ∀ s, dualEquiaffineCurvature γ₀ s = (r, m) := by
  let y : ℝ → ℝ := fun u ↦
    (m / (2 * r)) * u + c₂ - c₀ * Real.cosh (2 * Real.sqrt (-r) * u) -
      c₁ * Real.sinh (2 * Real.sqrt (-r) * u)
  have hy_cd : ContDiff ℝ ⊤ y :=
    (((contDiff_const.mul contDiff_id).add contDiff_const).sub
      (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)))).sub
      (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))
  have hy_ode : ∀ s, deriv (deriv (deriv y)) s + 4 * r * deriv y s = 2 * m := fun s ↦
    (ode_third_deriv_sub_four_mul_iff univ_nonempty isOpen_univ convex_univ
      (fun _ _ ↦ hy_cd.contDiffAt.of_le (by simp)) hr m).mpr
      ⟨c₀, c₁, c₂, fun _ _ ↦ rfl⟩ s (mem_univ s)
  exact model_arc_and_curv (contDiff_hyperbolaModel r)
    (contDiff_dualConstCurvBetaNeg r m c₀ c₁ c₂ β₀) (real_spec_hyperbolaModel hr) hy_cd hy_ode
    (hasDerivAt_dualConstCurvBetaNeg hr m c₀ c₁ c₂ β₀)

private lemma real_part_of_dual_const_curv {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s) {r m : ℝ}
    (hγ_arc : IsDualEquiaffineArcLengthOn γ I)
    (hκ : ∀ s ∈ I, dualEquiaffineCurvature γ s = (r, m)) :
    (∀ s ∈ I, ContDiffAt ℝ 3 (dualVecReal ∘ γ) s) ∧
    Affine.IsEquiaffineArcLengthOn Affine.planarDetForm (finTwoToEuclid ∘ (dualVecReal ∘ γ)) I ∧
    ∀ s ∈ I, Affine.equiaffineCurvature Affine.planarDetForm
      (finTwoToEuclid ∘ (dualVecReal ∘ γ)) s = r := by
  refine ⟨fun s hs ↦ (contDiffAt_dualVec_iff.mp ((hγ4 s hs).of_le (by norm_num))).1,
    (isDualEquiaffineArcLengthOn_iff_planarDetForm.mp hγ_arc).1, fun s hs ↦ ?_⟩
  have h := congrArg TrivSqZeroExt.fst
    ((dualEquiaffineCurvature_eq ((hγ4 s hs).of_le (by norm_num))).symm.trans (hκ s hs))
  simpa using h

private lemma reduce_after_real_normal_form {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s)
    {T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)} (hT : IsEquiaffineMap T)
    {α₀ : ℝ → Fin 2 → ℝ} (hα_eq : ∀ s ∈ I, T (dualVecReal (γ s)) = α₀ s)
    {r m : ℝ} (hγ_arc : IsDualEquiaffineArcLengthOn γ I)
    (hκ : ∀ s ∈ I, dualEquiaffineCurvature γ s = (r, m)) :
    let γ₁ := fun s ↦ dualEquiaffineOfReal T (γ s)
    ∃ y : ℝ → ℝ, (∀ s ∈ I, ContDiffAt ℝ 3 y s) ∧
      (∀ s ∈ I, HasDerivAt (dualVecDual ∘ γ₁)
        ((-(1 / 2 : ℝ) * deriv y s) • deriv α₀ s + y s • deriv (deriv α₀) s) s) ∧
      (∀ s ∈ I, deriv (deriv (deriv y)) s + 4 * r * deriv y s = 2 * m) := by
  intro γ₁
  have hγ₁4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ₁ s := fun s hs ↦
    contDiffAt_dualEquiaffineOfReal T (hγ4 s hs)
  have hγ₁_arc : IsDualEquiaffineArcLengthOn γ₁ I :=
    (isDualEquiaffineArcLengthOn_dualEquiaffineOfReal_iff hT).mpr hγ_arc
  have hκ₁ : ∀ s ∈ I, dualEquiaffineCurvature γ₁ s = (r, m) := fun s hs ↦
    (dualEquiaffineCurvature_dualEquiaffineOfReal hT
      ((hγ4 s hs).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4))).trans (hκ s hs)
  obtain ⟨-, hα₁_arc, hκr⟩ := real_part_of_dual_const_curv hγ₁4 hγ₁_arc hκ₁
  have hκ_deriv : ∀ s ∈ I, deriv (Affine.equiaffineCurvature Affine.planarDetForm
      (finTwoToEuclid ∘ (dualVecReal ∘ γ₁))) s = 0 := fun s hs ↦ by
    have hev : Affine.equiaffineCurvature Affine.planarDetForm
        (finTwoToEuclid ∘ (dualVecReal ∘ γ₁)) =ᶠ[𝓝 s] fun _ ↦ r :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI_open.mem_nhds hs, hκr⟩
    rw [hev.deriv_eq, deriv_const]
  have hpair : IsDualEquiaffineArcLengthOn γ₁ I ∧
      ∀ s ∈ I, dualEquiaffineCurvature γ₁ s =
        (Affine.equiaffineCurvature Affine.planarDetForm
          (finTwoToEuclid ∘ (dualVecReal ∘ γ₁)) s, m) :=
    ⟨hγ₁_arc, fun s hs ↦ by rw [hκr s hs]; exact hκ₁ s hs⟩
  obtain ⟨x, y, hxy, hβ_eq, hode⟩ :=
    (isDualEquiaffineArcLengthOn_and_curvature_eq_pair_iff hI_open hγ₁4 hα₁_arc
      (fun _ ↦ m)).mp hpair
  have hα1 : Set.EqOn (deriv (dualVecReal ∘ γ₁)) (deriv α₀) I :=
    eqOn_open_deriv hI_open hα_eq
  have hα2 : Set.EqOn (deriv (deriv (dualVecReal ∘ γ₁))) (deriv (deriv α₀)) I :=
    eqOn_open_deriv hI_open hα1
  refine ⟨y, fun s hs ↦ (hxy s hs).2, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hβd := ((((contDiffAt_dualVec_iff.mp (hγ₁4 s hs)).2).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiableAt one_ne_zero).hasDerivAt
    rwa [hβ_eq s hs, (hode s hs).1, hα1 hs, hα2 hs] at hβd
  · have ho := (hode s hs).2
    rw [hκr s hs, hκ_deriv s hs] at ho; linarith

private lemma integrate_beta_eq {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {β₁ βm : ℝ → Fin 2 → ℝ} {f : ℝ → Fin 2 → ℝ}
    (h1 : ∀ s ∈ I, HasDerivAt β₁ (f s) s) (h2 : ∀ s ∈ I, HasDerivAt βm (f s) s) :
    ∃ β₀ : Fin 2 → ℝ, ∀ s ∈ I, β₁ s = βm s + β₀ := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  refine ⟨β₁ t₀ - βm t₀, fun s hs ↦ ?_⟩
  have hconst := eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv
    (fun u hu ↦ ((h1 u hu).sub (h2 u hu)).congr_deriv (sub_self _)) hs ht₀
  have h' : β₁ s - βm s = β₁ t₀ - βm t₀ := hconst
  exact eq_add_of_sub_eq' h'

private lemma dualEquiaffineOfReal_eq_mk {T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    {v : Fin 2 → DualNumber ℝ} {a b : Fin 2 → ℝ}
    (ha : T (dualVecReal v) = a) (hb : T.linear (dualVecDual v) = b) :
    dualEquiaffineOfReal T v = dualVecMk a b := by
  rw [← dualVecMk_real_dual (dualEquiaffineOfReal T v),
    dualVecReal_dualEquiaffineOfReal, dualVecDual_dualEquiaffineOfReal, ha, hb]

private lemma arc_and_curv_of_dualEquiaffine_eq {γ γ₀ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s)
    {T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)} (hT : IsEquiaffineMap T)
    {r m : ℝ} (hEq : ∀ s ∈ I, dualEquiaffineOfReal T (γ s) = γ₀ s)
    (harc0 : IsDualEquiaffineArcLengthOn γ₀ univ)
    (hκ0 : ∀ s, dualEquiaffineCurvature γ₀ s = (r, m)) :
    IsDualEquiaffineArcLengthOn γ I ∧ ∀ s ∈ I, dualEquiaffineCurvature γ s = (r, m) := by
  refine ⟨(isDualEquiaffineArcLengthOn_dualEquiaffineOfReal_iff hT).mp
    ((isDualEquiaffineArcLengthOn_congr_of_eqOn hI_open hEq).mpr
      (fun s _ ↦ harc0 s (mem_univ s))), fun s hs ↦ ?_⟩
  rw [← dualEquiaffineCurvature_dualEquiaffineOfReal hT
    ((hγ4 s hs).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)),
    dualEquiaffineCurvature_congr_of_eqOn hI_open hEq hs, hκ0 s]

/-- Classification of dual affine curves with pure-dual constant curvature
$\kappa_\gamma = \varepsilon m$ ($r = 0$, arbitrary $m \in \mathbb{R}$). -/
theorem thm_eqcurva01_case_a {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s) (m : ℝ) :
    (IsDualEquiaffineArcLengthOn γ I ∧ ∀ s ∈ I, dualEquiaffineCurvature γ s = (0, m)) ↔
      ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T ∧
        ∃ (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ), ∀ s ∈ I,
          dualEquiaffineOfReal T (γ s) =
            dualVecMk (parabolaModel s) (dualConstCurvBetaZero m c₀ c₁ c₂ β₀ s) := by
  constructor
  · rintro ⟨hγ_arc, hκ⟩
    obtain ⟨hα3, hα_arc, hα_κ⟩ := real_part_of_dual_const_curv hγ4 hγ_arc hκ
    obtain ⟨T, hT, hα_eq⟩ :=
      (exists_equiaffineMap_parabolaModel_iff hI_ne hI_open hI_conv hα3).mp ⟨hα_arc, hα_κ⟩
    obtain ⟨y, hy3, hβ_hd, hode⟩ :=
      reduce_after_real_normal_form hI_open hγ4 hT hα_eq hγ_arc hκ
    obtain ⟨a₂, a₁, a₀, hy_eq⟩ := (ode_third_deriv_eq_const_iff hI_ne hI_open hI_conv hy3 m).mp
      (fun s hs ↦ by linarith [hode s hs])
    let c₀ := -a₂ / 2; let c₁ := -a₁ / 2; let c₂ := a₀
    let y₀ : ℝ → ℝ := fun u ↦ (m / 3) * u ^ 3 - 2 * c₀ * u ^ 2 - 2 * c₁ * u + c₂
    have hy_eq0 : Set.EqOn y y₀ I := fun s hs ↦ by
      rw [hy_eq s hs]; dsimp only [y₀, c₀, c₁, c₂]; ring
    have hy'_eq0 : Set.EqOn (deriv y) (deriv y₀) I := eqOn_open_deriv hI_open hy_eq0
    obtain ⟨β₀, hβ₀⟩ := integrate_beta_eq hI_ne hI_open hI_conv hβ_hd (fun s hs ↦ by
      rw [hy_eq0 hs, hy'_eq0 hs]; exact hasDerivAt_dualConstCurvBetaZero m c₀ c₁ c₂ 0 s)
    refine ⟨T, hT, c₀, c₁, c₂, β₀, fun s hs ↦ dualEquiaffineOfReal_eq_mk (hα_eq s hs) ?_⟩
    simpa [dualConstCurvBetaZero_def] using hβ₀ s hs
  · rintro ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩
    obtain ⟨-, harc0, hκ0⟩ := dualConstCurvBetaZero_spec m c₀ c₁ c₂ β₀
    exact arc_and_curv_of_dualEquiaffine_eq hI_open hγ4 hT hEq harc0 hκ0

/-- Classification of dual affine curves with vanishing equiaffine curvature $\kappa_\gamma = 0$. -/
theorem cor_eqcurva0 {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s) :
    (IsDualEquiaffineArcLengthOn γ I ∧ ∀ s ∈ I, dualEquiaffineCurvature γ s = 0) ↔
      ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T ∧
        ∃ (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ), ∀ s ∈ I,
          dualEquiaffineOfReal T (γ s) =
            dualVecMk (parabolaModel s) (dualParabolaBeta c₀ c₁ c₂ β₀ s) := by
  have h := thm_eqcurva01_case_a hI_ne hI_open hI_conv hγ4 0
  simp only [dualConstCurvBetaZero_zero_eq] at h; exact h

/-- Repaired classification of dual affine curves with constant curvature
$\kappa_\gamma = r + \varepsilon m$ for positive real part $r > 0$ and $m \in \mathbb{R}$. -/
theorem thm_eqcurva01_case_b_repaired {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s) {r : ℝ} (hr : 0 < r) (m : ℝ) :
    (IsDualEquiaffineArcLengthOn γ I ∧ ∀ s ∈ I, dualEquiaffineCurvature γ s = (r, m)) ↔
      ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T ∧
        ∃ (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ), ∀ s ∈ I,
          dualEquiaffineOfReal T (γ s) =
            dualVecMk (ellipseModel r s) (dualConstCurvBetaPos r m c₀ c₁ c₂ β₀ s) := by
  constructor
  · rintro ⟨hγ_arc, hκ⟩
    obtain ⟨hα3, hα_arc, hα_κ⟩ := real_part_of_dual_const_curv hγ4 hγ_arc hκ
    obtain ⟨T, hT, hα_eq⟩ :=
      (exists_equiaffineMap_ellipseModel_iff hI_ne hI_open hI_conv hα3 hr).mp ⟨hα_arc, hα_κ⟩
    obtain ⟨y, hy3, hβ_hd, hode⟩ :=
      reduce_after_real_normal_form hI_open hγ4 hT hα_eq hγ_arc hκ
    obtain ⟨c₀, c₁, c₂, hy_eq⟩ :=
      (ode_third_deriv_add_four_mul_iff hI_ne hI_open hI_conv hy3 hr m).mp hode
    let y₀ : ℝ → ℝ := fun u ↦
      (m / (2 * r)) * u + c₂ - c₀ * Real.cos (2 * Real.sqrt r * u) -
        c₁ * Real.sin (2 * Real.sqrt r * u)
    have hy'_eq0 : Set.EqOn (deriv y) (deriv y₀) I := eqOn_open_deriv hI_open hy_eq
    obtain ⟨β₀, hβ₀⟩ := integrate_beta_eq hI_ne hI_open hI_conv hβ_hd (fun s hs ↦ by
      rw [hy_eq s hs, hy'_eq0 hs]; exact hasDerivAt_dualConstCurvBetaPos hr m c₀ c₁ c₂ 0 s)
    refine ⟨T, hT, c₀, c₁, c₂, β₀, fun s hs ↦ dualEquiaffineOfReal_eq_mk (hα_eq s hs) ?_⟩
    simpa [dualConstCurvBetaPos_def] using hβ₀ s hs
  · rintro ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩
    obtain ⟨-, harc0, hκ0⟩ := dualConstCurvBetaPos_spec hr m c₀ c₁ c₂ β₀
    exact arc_and_curv_of_dualEquiaffine_eq hI_open hγ4 hT hEq harc0 hκ0

/-- Repaired classification of dual affine curves with constant curvature
$\kappa_\gamma = r + \varepsilon m$ for negative real part $r < 0$ and $m \in \mathbb{R}$. -/
theorem thm_eqcurva01_case_c_repaired {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s) {r : ℝ} (hr : r < 0) (m : ℝ) :
    (IsDualEquiaffineArcLengthOn γ I ∧ ∀ s ∈ I, dualEquiaffineCurvature γ s = (r, m)) ↔
      ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T ∧
        ∃ (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ), ∀ s ∈ I,
          dualEquiaffineOfReal T (γ s) =
            dualVecMk (hyperbolaModel r s) (dualConstCurvBetaNeg r m c₀ c₁ c₂ β₀ s) := by
  constructor
  · rintro ⟨hγ_arc, hκ⟩
    obtain ⟨hα3, hα_arc, hα_κ⟩ := real_part_of_dual_const_curv hγ4 hγ_arc hκ
    obtain ⟨T, hT, hα_eq⟩ :=
      (exists_equiaffineMap_hyperbolaModel_iff hI_ne hI_open hI_conv hα3 hr).mp ⟨hα_arc, hα_κ⟩
    obtain ⟨y, hy3, hβ_hd, hode⟩ :=
      reduce_after_real_normal_form hI_open hγ4 hT hα_eq hγ_arc hκ
    obtain ⟨c₀, c₁, c₂, hy_eq⟩ :=
      (ode_third_deriv_sub_four_mul_iff hI_ne hI_open hI_conv hy3 hr m).mp hode
    let y₀ : ℝ → ℝ := fun u ↦
      (m / (2 * r)) * u + c₂ - c₀ * Real.cosh (2 * Real.sqrt (-r) * u) -
        c₁ * Real.sinh (2 * Real.sqrt (-r) * u)
    have hy'_eq0 : Set.EqOn (deriv y) (deriv y₀) I := eqOn_open_deriv hI_open hy_eq
    obtain ⟨β₀, hβ₀⟩ := integrate_beta_eq hI_ne hI_open hI_conv hβ_hd (fun s hs ↦ by
      rw [hy_eq s hs, hy'_eq0 hs]; exact hasDerivAt_dualConstCurvBetaNeg hr m c₀ c₁ c₂ 0 s)
    refine ⟨T, hT, c₀, c₁, c₂, β₀, fun s hs ↦ dualEquiaffineOfReal_eq_mk (hα_eq s hs) ?_⟩
    simpa [dualConstCurvBetaNeg_def] using hβ₀ s hs
  · rintro ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩
    obtain ⟨-, harc0, hκ0⟩ := dualConstCurvBetaNeg_spec hr m c₀ c₁ c₂ β₀
    exact arc_and_curv_of_dualEquiaffine_eq hI_open hγ4 hT hEq harc0 hκ0

/-- Unified repaired classification of dual affine curves with nonzero constant equiaffine
curvature $\kappa_\gamma = r + \varepsilon m \neq 0$. -/
theorem thm_eqcurva01_repaired {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s) {r m : ℝ} (hrm : ((r, m) : DualNumber ℝ) ≠ 0) :
    (IsDualEquiaffineArcLengthOn γ I ∧ ∀ s ∈ I, dualEquiaffineCurvature γ s = (r, m)) ↔
      ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T ∧
        ∃ (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ),
          (r = 0 ∧ m ≠ 0 ∧ ∀ s ∈ I, dualEquiaffineOfReal T (γ s) =
            dualVecMk (parabolaModel s) (dualConstCurvBetaZero m c₀ c₁ c₂ β₀ s)) ∨
          (0 < r ∧ ∀ s ∈ I, dualEquiaffineOfReal T (γ s) =
            dualVecMk (ellipseModel r s) (dualConstCurvBetaPos r m c₀ c₁ c₂ β₀ s)) ∨
          (r < 0 ∧ ∀ s ∈ I, dualEquiaffineOfReal T (γ s) =
            dualVecMk (hyperbolaModel r s) (dualConstCurvBetaNeg r m c₀ c₁ c₂ β₀ s)) := by
  constructor
  · intro h
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · obtain ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩ :=
        (thm_eqcurva01_case_c_repaired hI_ne hI_open hI_conv hγ4 hr m).mp h
      exact ⟨T, hT, c₀, c₁, c₂, β₀, Or.inr (Or.inr ⟨hr, hEq⟩)⟩
    · have hm : m ≠ 0 := fun hm0 ↦ hrm (by subst hm0; rfl)
      obtain ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩ :=
        (thm_eqcurva01_case_a hI_ne hI_open hI_conv hγ4 m).mp h
      exact ⟨T, hT, c₀, c₁, c₂, β₀, Or.inl ⟨rfl, hm, hEq⟩⟩
    · obtain ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩ :=
        (thm_eqcurva01_case_b_repaired hI_ne hI_open hI_conv hγ4 hr m).mp h
      exact ⟨T, hT, c₀, c₁, c₂, β₀, Or.inr (Or.inl ⟨hr, hEq⟩)⟩
  · rintro ⟨T, hT, c₀, c₁, c₂, β₀, ⟨rfl, -, hEq⟩ | ⟨hr, hEq⟩ | ⟨hr, hEq⟩⟩
    · exact (thm_eqcurva01_case_a hI_ne hI_open hI_conv hγ4 m).mpr ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩
    · exact (thm_eqcurva01_case_b_repaired hI_ne hI_open hI_conv hγ4 hr m).mpr
        ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩
    · exact (thm_eqcurva01_case_c_repaired hI_ne hI_open hI_conv hγ4 hr m).mpr
        ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩

end ConstantCurvatureModels

/-! ### 2. Homogeneous Linear Maps and Quadratic Curve Characterizations -/

section HomogeneousMatricesAndCor

/-- Homogeneous linear transformation $A$ relating the real part `ellipseModel r` to the dual
part `dualConstCurvBetaPos r 0 c₀ c₁ c₂ β₀` when $r > 0$ and $m = 0$. -/
noncomputable def dualHomMatrixPos (r c₀ c₁ c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![c₁ * Real.sqrt r, -(c₀ + c₂) * r], ![c₂ - c₀, -c₁ * Real.sqrt r]]

/-- Definitional formula for `dualHomMatrixPos`. -/
theorem dualHomMatrixPos_def (r c₀ c₁ c₂ : ℝ) :
    dualHomMatrixPos r c₀ c₁ c₂ =
      Matrix.of ![![c₁ * Real.sqrt r, -(c₀ + c₂) * r], ![c₂ - c₀, -c₁ * Real.sqrt r]] := by rfl

/-- Entrywise evaluation of `dualHomMatrixPos`. -/
@[simp] theorem dualHomMatrixPos_apply (r c₀ c₁ c₂ : ℝ) (i j : Fin 2) :
    dualHomMatrixPos r c₀ c₁ c₂ i j =
      ![![c₁ * Real.sqrt r, -(c₀ + c₂) * r], ![c₂ - c₀, -c₁ * Real.sqrt r]] i j := by rfl

/-- For $r > 0$ and $m = 0$, `dualConstCurvBetaPos` is an affine image of `ellipseModel r` via
`dualHomMatrixPos`. -/
theorem dualConstCurvBetaPos_zero_eq_mulVec {r : ℝ} (hr : 0 < r)
    (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    dualConstCurvBetaPos r 0 c₀ c₁ c₂ β₀ s =
      dualHomMatrixPos r c₀ c₁ c₂ *ᵥ ellipseModel r s + β₀ := by
  have hω : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hr0 : r ≠ 0 := hr.ne'
  ext i; fin_cases i
  · simp only [Fin.zero_eta, dualConstCurvBetaPos_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ellipseModel_apply_zero, ellipseModel_apply_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, dualHomMatrixPos_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  · simp only [Fin.mk_one, dualConstCurvBetaPos_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ellipseModel_apply_zero, ellipseModel_apply_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, dualHomMatrixPos_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : c₁ / Real.sqrt r = c₁ * Real.sqrt r / r := by
      rw [div_eq_div_iff hω hr0]; linear_combination -c₁ * hsq
    rw [h1]; ring

/-- Determinant of `dualHomMatrixPos`: $\det A = r (c_2^2 - c_0^2 - c_1^2)$. -/
theorem det_dualHomMatrixPos {r : ℝ} (hr : 0 < r) (c₀ c₁ c₂ : ℝ) :
    (dualHomMatrixPos r c₀ c₁ c₂).det = r * (c₂ ^ 2 - c₀ ^ 2 - c₁ ^ 2) := by
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  rw [dualHomMatrixPos_def, Matrix.det_fin_two_of]
  linear_combination -(c₁ ^ 2) * hsq

/-- Homogeneous linear transformation $A$ relating the real part `hyperbolaModel r` to the dual
part `dualConstCurvBetaNeg r 0 c₀ c₁ c₂ β₀` when $r < 0$ and $m = 0$. -/
noncomputable def dualHomMatrixNeg (r c₀ c₁ c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![c₁ * Real.sqrt (-r), -(c₀ + c₂) * r], ![c₂ - c₀, -c₁ * Real.sqrt (-r)]]

/-- Definitional formula for `dualHomMatrixNeg`. -/
theorem dualHomMatrixNeg_def (r c₀ c₁ c₂ : ℝ) :
    dualHomMatrixNeg r c₀ c₁ c₂ =
      Matrix.of ![![c₁ * Real.sqrt (-r), -(c₀ + c₂) * r], ![c₂ - c₀, -c₁ * Real.sqrt (-r)]] := by
  rfl

/-- Entrywise evaluation of `dualHomMatrixNeg`. -/
@[simp] theorem dualHomMatrixNeg_apply (r c₀ c₁ c₂ : ℝ) (i j : Fin 2) :
    dualHomMatrixNeg r c₀ c₁ c₂ i j =
      ![![c₁ * Real.sqrt (-r), -(c₀ + c₂) * r], ![c₂ - c₀, -c₁ * Real.sqrt (-r)]] i j := by rfl

/-- For $r < 0$ and $m = 0$, `dualConstCurvBetaNeg` is an affine image of `hyperbolaModel r` via
`dualHomMatrixNeg`. -/
theorem dualConstCurvBetaNeg_zero_eq_mulVec {r : ℝ} (hr : r < 0)
    (c₀ c₁ c₂ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    dualConstCurvBetaNeg r 0 c₀ c₁ c₂ β₀ s =
      dualHomMatrixNeg r c₀ c₁ c₂ *ᵥ hyperbolaModel r s + β₀ := by
  have hω : Real.sqrt (-r) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hr)).ne'
  have hsq : Real.sqrt (-r) ^ 2 = -r := Real.sq_sqrt (neg_nonneg.mpr hr.le)
  have hr0 : r ≠ 0 := hr.ne
  ext i; fin_cases i
  · simp only [Fin.zero_eta, dualConstCurvBetaNeg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hyperbolaModel_apply_zero, hyperbolaModel_apply_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, dualHomMatrixNeg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  · simp only [Fin.mk_one, dualConstCurvBetaNeg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hyperbolaModel_apply_zero, hyperbolaModel_apply_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, dualHomMatrixNeg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : c₁ / Real.sqrt (-r) = -(c₁ * Real.sqrt (-r)) / r := by
      rw [div_eq_div_iff hω hr0]; linear_combination c₁ * hsq
    rw [h1]; ring

/-- Determinant of `dualHomMatrixNeg`: $\det A = -r (c_0^2 - c_1^2 - c_2^2)$. -/
theorem det_dualHomMatrixNeg {r : ℝ} (hr : r < 0) (c₀ c₁ c₂ : ℝ) :
    (dualHomMatrixNeg r c₀ c₁ c₂).det = -r * (c₀ ^ 2 - c₁ ^ 2 - c₂ ^ 2) := by
  have hsq : Real.sqrt (-r) ^ 2 = -r := Real.sq_sqrt (neg_nonneg.mpr hr.le)
  rw [dualHomMatrixNeg_def, Matrix.det_fin_two_of]
  linear_combination -(c₁ ^ 2) * hsq

/-- Sign correction for the equiaffine hyperbolic determinant condition: when $r < 0$ and
$|c_0| > |c_1|$, $r(c_0^2 - c_1^2) < 0$ (hence $\neq 1$), while $-r(c_0^2 - c_1^2) = 1$ yields
$\det A = 1$. -/
theorem erratum_line373_sign {r c₀ c₁ : ℝ} (hr : r < 0) (habs : |c₁| < |c₀|) :
    r * (c₀ ^ 2 - c₁ ^ 2) < 0 ∧
      (-r * (c₀ ^ 2 - c₁ ^ 2) = 1 → (dualHomMatrixNeg r c₀ c₁ 0).det = 1) := by
  have hdiff : 0 < c₀ ^ 2 - c₁ ^ 2 := by
    have hlt : |c₁| ^ 2 < |c₀| ^ 2 := sq_lt_sq.mpr (by simpa [abs_abs] using habs)
    simpa [sq_abs] using sub_pos.mpr hlt
  exact ⟨mul_neg_of_neg_of_pos hr hdiff, fun h1 ↦ by
    rw [det_dualHomMatrixNeg hr]; simpa using h1⟩

/-- Explicit quadratic equations satisfied by the restricted $m = 0, c_2 = 0$ subfamily of dual
parts in the elliptic ($r > 0$) and hyperbolic ($r < 0$) cases. -/
theorem cor_eqcurva02_paper_subfamily :
    (∀ {r : ℝ}, 0 < r → ∀ (c₀ c₁ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ),
      (dualConstCurvBetaPos r 0 c₀ c₁ 0 β₀ s 0 - β₀ 0) ^ 2 +
        r * (dualConstCurvBetaPos r 0 c₀ c₁ 0 β₀ s 1 - β₀ 1) ^ 2 = c₀ ^ 2 + c₁ ^ 2) ∧
    (∀ {r : ℝ}, r < 0 → ∀ (c₀ c₁ : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ),
      (dualConstCurvBetaNeg r 0 c₀ c₁ 0 β₀ s 0 - β₀ 0) ^ 2 +
        r * (dualConstCurvBetaNeg r 0 c₀ c₁ 0 β₀ s 1 - β₀ 1) ^ 2 = c₀ ^ 2 - c₁ ^ 2) := by
  refine ⟨fun {r} hr c₀ c₁ β₀ s ↦ ?_, fun {r} hr c₀ c₁ β₀ s ↦ ?_⟩
  · have hω : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    simp only [dualConstCurvBetaPos_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_div, zero_mul, zero_add,
      add_sub_cancel_right, neg_zero]
    field_simp
    linear_combination
      (c₀ ^ 2 + c₁ ^ 2) * Real.sqrt r ^ 2 * Real.cos_sq_add_sin_sq (Real.sqrt r * s) -
        (-c₀ * Real.sin (Real.sqrt r * s) + c₁ * Real.cos (Real.sqrt r * s)) ^ 2 * hsq
  · have hω : Real.sqrt (-r) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hr)).ne'
    have hsq : Real.sqrt (-r) ^ 2 = -r := Real.sq_sqrt (neg_nonneg.mpr hr.le)
    simp only [dualConstCurvBetaNeg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_div, zero_mul, zero_add,
      add_sub_cancel_right, neg_zero]
    field_simp
    linear_combination
      (c₀ ^ 2 - c₁ ^ 2) * Real.sqrt (-r) ^ 2 * Real.cosh_sq_sub_sinh_sq (Real.sqrt (-r) * s) +
        (-c₀ * Real.sinh (Real.sqrt (-r) * s) - c₁ * Real.cosh (Real.sqrt (-r) * s)) ^ 2 * hsq

/-- Repaired quadratic curve characterization for pure real constant curvature $\kappa_\gamma = r
\neq 0$: if the dual part is non-degenerate, then up to a real equiaffine transformation both the
real part and the dual part are non-degenerate quadratic curves linked by an invertible matrix
$A \in GL(2, \mathbb{R})$. -/
theorem cor_eqcurva02_repaired_quadratic {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s) (hγ_arc : IsDualEquiaffineArcLengthOn γ I)
    (hβ_nd : ∀ s ∈ I,
      det2 (deriv (dualVecDual ∘ γ) s) (deriv (deriv (dualVecDual ∘ γ)) s) ≠ 0)
    {r : ℝ} (hr : r ≠ 0) (hκ : ∀ s ∈ I, dualEquiaffineCurvature γ s = inl r) :
    ∃ (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) (A : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : Fin 2 → ℝ),
      IsEquiaffineMap T ∧ A.det ≠ 0 ∧
      (∀ s ∈ I, dualEquiaffineOfReal T (γ s) =
        dualVecMk (T (dualVecReal (γ s))) (A *ᵥ T (dualVecReal (γ s)) + β₀)) ∧
      (∀ s ∈ I,
        r * (T (dualVecReal (γ s)) 0) ^ 2 + r ^ 2 * (T (dualVecReal (γ s)) 1) ^ 2 = 1) ∧
      (∀ s ∈ I,
        r * (A⁻¹ *ᵥ (T.linear (dualVecDual (γ s)) - β₀)) 0 ^ 2 +
          r ^ 2 * (A⁻¹ *ᵥ (T.linear (dualVecDual (γ s)) - β₀)) 1 ^ 2 = 1) := by
  have hfinish : ∀ {T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)} (hT : IsEquiaffineMap T)
      {α₀ : ℝ → Fin 2 → ℝ} (hα_cd : ContDiff ℝ ⊤ α₀)
      (hα_w : ∀ s, det2 (deriv α₀ s) (deriv (deriv α₀) s) = 1)
      (hα_quad : ∀ s, r * (α₀ s 0) ^ 2 + r ^ 2 * (α₀ s 1) ^ 2 = 1)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : Fin 2 → ℝ),
      (∀ s ∈ I, T (dualVecReal (γ s)) = α₀ s) →
      (∀ s ∈ I, T.linear (dualVecDual (γ s)) = A *ᵥ α₀ s + β₀) →
      ∃ (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) (A : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : Fin 2 → ℝ),
        IsEquiaffineMap T ∧ A.det ≠ 0 ∧
        (∀ s ∈ I, dualEquiaffineOfReal T (γ s) =
          dualVecMk (T (dualVecReal (γ s))) (A *ᵥ T (dualVecReal (γ s)) + β₀)) ∧
        (∀ s ∈ I,
          r * (T (dualVecReal (γ s)) 0) ^ 2 + r ^ 2 * (T (dualVecReal (γ s)) 1) ^ 2 = 1) ∧
        (∀ s ∈ I,
          r * (A⁻¹ *ᵥ (T.linear (dualVecDual (γ s)) - β₀)) 0 ^ 2 +
            r ^ 2 * (A⁻¹ *ᵥ (T.linear (dualVecDual (γ s)) - β₀)) 1 ^ 2 = 1) := by
    intro T hT α₀ hα_cd hα_w hα_quad A β₀ hα_eq hβ_eq
    obtain ⟨s₀, hs₀⟩ := hI_ne
    let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := T.linear
    have hβ2 : ContDiffAt ℝ 2 (dualVecDual ∘ γ) s₀ :=
      (contDiffAt_dualVec_iff.mp ((hγ4 s₀ hs₀).of_le (by norm_num))).2
    have he1 := eqOn_open_deriv hI_open (show Set.EqOn (fun s ↦ L ((dualVecDual ∘ γ) s))
      (fun s ↦ A *ᵥ α₀ s + β₀) I from hβ_eq)
    have he2 := eqOn_open_deriv hI_open he1
    obtain ⟨hL1, hL2⟩ := deriv2_linear_comp_fin2 L hβ2
    obtain ⟨hA1, hA2⟩ := deriv2_matrix_mulVec_add A β₀ (hα_cd.contDiffAt.of_le (by simp))
    have hdetL := det2_linearMap_comp L
      (deriv (dualVecDual ∘ γ) s₀) (deriv (deriv (dualVecDual ∘ γ)) s₀)
    rw [show LinearMap.det L = 1 from (isEquiaffineMap_iff T).mp hT, one_mul, ← hL1, ← hL2,
      he1 hs₀, he2 hs₀, hA1, hA2, det2_matrix_mulVec, hα_w s₀, mul_one] at hdetL
    have hAdet : A.det ≠ 0 := hdetL ▸ hβ_nd s₀ hs₀
    refine ⟨T, A, β₀, hT, hAdet,
      fun s hs ↦ dualEquiaffineOfReal_eq_mk rfl (by rw [hβ_eq s hs, hα_eq s hs]),
      fun s hs ↦ by rw [hα_eq s hs]; exact hα_quad s, fun s hs ↦ ?_⟩
    rw [hβ_eq s hs, add_sub_cancel_right, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A hAdet.isUnit, Matrix.one_mulVec]
    exact hα_quad s
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · obtain ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩ :=
      (thm_eqcurva01_case_c_repaired hI_ne hI_open hI_conv hγ4 hr_neg 0).mp ⟨hγ_arc, hκ⟩
    refine hfinish hT (contDiff_hyperbolaModel r) (fun s ↦ ?_) (hyperbolaModel_quad hr_neg)
      (dualHomMatrixNeg r c₀ c₁ c₂) β₀ (fun s hs ↦ by simpa using congrArg dualVecReal (hEq s hs))
      (fun s hs ↦ by
        simpa [dualConstCurvBetaNeg_zero_eq_mulVec hr_neg] using congrArg dualVecDual (hEq s hs))
    rw [deriv2_hyperbolaModel hr_neg, deriv_hyperbolaModel hr_neg]
    simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hω : Real.sqrt (-r) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hr_neg)).ne'
    field_simp; linear_combination Real.cosh_sq_sub_sinh_sq (Real.sqrt (-r) * s)
  · obtain ⟨T, hT, c₀, c₁, c₂, β₀, hEq⟩ :=
      (thm_eqcurva01_case_b_repaired hI_ne hI_open hI_conv hγ4 hr_pos 0).mp ⟨hγ_arc, hκ⟩
    refine hfinish hT (contDiff_ellipseModel r) (fun s ↦ ?_) (ellipseModel_quad hr_pos)
      (dualHomMatrixPos r c₀ c₁ c₂) β₀ (fun s hs ↦ by simpa using congrArg dualVecReal (hEq s hs))
      (fun s hs ↦ by
        simpa [dualConstCurvBetaPos_zero_eq_mulVec hr_pos] using congrArg dualVecDual (hEq s hs))
    rw [deriv2_ellipseModel hr_pos, deriv_ellipseModel hr_pos]
    simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hω : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    field_simp; linear_combination Real.cos_sq_add_sin_sq (Real.sqrt r * s)

end HomogeneousMatricesAndCor

/-! ### 3. Counterexamples to Unamended Constant-Curvature Claims -/

section ErrataCounterexamples

/-- Counterexample showing that a smooth equiaffine arc-length dual curve with positive real
curvature $r = 1 > 0$ can have nonzero dual curvature $m = 1 \neq 0$. -/
theorem erratum_eqcurva01_pos_nonzero_dual :
    let γ : ℝ → Fin 2 → DualNumber ℝ :=
      fun s ↦ dualVecMk (ellipseModel 1 s) (dualConstCurvBetaPos 1 1 0 0 0 0 s)
    ContDiff ℝ ⊤ γ ∧ IsDualEquiaffineArcLengthOn γ univ ∧
      ∀ s, dualEquiaffineCurvature γ s = (1, 1) :=
  dualConstCurvBetaPos_spec zero_lt_one 1 0 0 0 0

/-- Counterexample showing that a smooth equiaffine arc-length dual curve with negative real
curvature $r = -1 < 0$ can have nonzero dual curvature $m = 1 \neq 0$ and everywhere
non-degenerate dual part (`det2 β' β'' < 0`). -/
theorem erratum_eqcurva01_neg_nonzero_dual :
    let γ : ℝ → Fin 2 → DualNumber ℝ :=
      fun s ↦ dualVecMk (hyperbolaModel (-1) s) (dualConstCurvBetaNeg (-1) 1 0 0 0 0 s)
    ContDiff ℝ ⊤ γ ∧ IsDualEquiaffineArcLengthOn γ univ ∧
      (∀ s, dualEquiaffineCurvature γ s = (-1, 1)) ∧
      ∀ s, det2 (deriv (dualVecDual ∘ γ) s) (deriv (deriv (dualVecDual ∘ γ)) s) < 0 := by
  intro γ
  obtain ⟨hcd, harc, hκ⟩ := dualConstCurvBetaNeg_spec (by norm_num : (-1 : ℝ) < 0) 1 0 0 0 0
  refine ⟨hcd, harc, hκ, fun s ↦ ?_⟩
  have hβ1 : deriv (dualVecDual ∘ γ) = fun u ↦
      ![(1 / 4 : ℝ) * Real.cosh u - (u / 2) * Real.sinh u,
        (1 / 4 : ℝ) * Real.sinh u - (u / 2) * Real.cosh u] := funext fun u ↦ by
    have hd := (hasDerivAt_dualConstCurvBetaNeg (by norm_num : (-1 : ℝ) < 0) 1 0 0 0 0 u).deriv
    have hy' : deriv (fun v : ℝ ↦ (1 / (2 * (-1 : ℝ))) * v + 0 -
        0 * Real.cosh (2 * Real.sqrt (-(-1)) * v) -
        0 * Real.sinh (2 * Real.sqrt (-(-1)) * v)) u = -(1 / 2) := by
      have h : (fun v : ℝ ↦ (1 / (2 * (-1 : ℝ))) * v + 0 -
          0 * Real.cosh (2 * Real.sqrt (-(-1)) * v) -
          0 * Real.sinh (2 * Real.sqrt (-(-1)) * v)) = fun v ↦ (-(1 / 2 : ℝ)) * v :=
        funext fun v ↦ by ring
      rw [h]; exact (((hasDerivAt_id' u).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)).deriv
    change deriv (dualConstCurvBetaNeg (-1) 1 0 0 0 0) u = _
    rw [hd, hy', deriv2_hyperbolaModel (by norm_num : (-1 : ℝ) < 0),
      deriv_hyperbolaModel (by norm_num : (-1 : ℝ) < 0)]
    ext i; fin_cases i <;> simp <;> ring
  have hβ2 : deriv (deriv (dualVecDual ∘ γ)) = fun u ↦
      ![-(u / 2) * Real.cosh u - (1 / 4 : ℝ) * Real.sinh u,
        -(u / 2) * Real.sinh u - (1 / 4 : ℝ) * Real.cosh u] := by
    rw [hβ1]
    exact deriv_fin2
      (fun u ↦ (((Real.hasDerivAt_cosh u).const_mul (1 / 4 : ℝ)).sub
        (((hasDerivAt_id' u).div_const 2).mul (Real.hasDerivAt_sinh u))).congr_deriv (by ring))
      (fun u ↦ (((Real.hasDerivAt_sinh u).const_mul (1 / 4 : ℝ)).sub
        (((hasDerivAt_id' u).div_const 2).mul (Real.hasDerivAt_cosh u))).congr_deriv (by ring))
  rw [hβ2, hβ1]
  simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have heq : ((1 / 4 : ℝ) * Real.cosh s - s / 2 * Real.sinh s) *
      (-(s / 2) * Real.sinh s - (1 / 4 : ℝ) * Real.cosh s) -
      ((1 / 4 : ℝ) * Real.sinh s - s / 2 * Real.cosh s) *
      (-(s / 2) * Real.cosh s - (1 / 4 : ℝ) * Real.sinh s) = -((1 / 16 : ℝ) + s ^ 2 / 4) := by
    linear_combination -((1 / 16 : ℝ) + s ^ 2 / 4) * Real.cosh_sq_sub_sinh_sq s
  rw [heq]; nlinarith [sq_nonneg s]

/-- Counterexample showing that for $r = 1 > 0$ and $m = 0$, the omitted $c_2$-mode
$\beta(s) = (\cos s, \sin s)$ cannot be mapped into the two-parameter $c_2 = 0$ family by any
real equiaffine transformation (obstructed by the sign of the affine Wronskian). -/
theorem erratum_eqcurva01_pos_missing_hom_mode :
    let γ : ℝ → Fin 2 → DualNumber ℝ :=
      fun s ↦ dualVecMk (ellipseModel 1 s) (dualConstCurvBetaPos 1 0 0 0 1 0 s)
    ContDiff ℝ ⊤ γ ∧ IsDualEquiaffineArcLengthOn γ univ ∧
      (∀ s, dualEquiaffineCurvature γ s = inl 1) ∧
      ¬ ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T ∧
        ∃ (c₀ c₁ : ℝ) (β₀ : Fin 2 → ℝ), ∀ s,
          dualEquiaffineOfReal T (γ s) =
            dualVecMk (ellipseModel 1 s) (dualConstCurvBetaPos 1 0 c₀ c₁ 0 β₀ s) := by
  intro γ
  obtain ⟨hcd, harc, hκ⟩ := dualConstCurvBetaPos_spec zero_lt_one 0 0 0 1 0
  refine ⟨hcd, harc, hκ, ?_⟩
  rintro ⟨T, hT, c₀, c₁, β₀, hEq⟩
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := T.linear
  have hβ_eq : (fun s ↦ L (dualConstCurvBetaPos 1 0 0 0 1 0 s)) =
      fun s ↦ dualHomMatrixPos 1 c₀ c₁ 0 *ᵥ ellipseModel 1 s + β₀ := funext fun s ↦ by
    have h := congrArg dualVecDual (hEq s)
    rw [dualVecDual_dualEquiaffineOfReal, dualVecDual_dualVecMk, dualVecDual_dualVecMk] at h
    exact h.trans (dualConstCurvBetaPos_zero_eq_mulVec zero_lt_one c₀ c₁ 0 β₀ s)
  have hsrc : dualConstCurvBetaPos 1 0 0 0 1 0 =
      fun s ↦ dualHomMatrixPos 1 0 0 1 *ᵥ ellipseModel 1 s + 0 := funext fun s ↦
    dualConstCurvBetaPos_zero_eq_mulVec zero_lt_one 0 0 1 0 s
  have hα_w : det2 (deriv (ellipseModel 1) 0) (deriv (deriv (ellipseModel 1)) 0) = 1 := by
    rw [deriv2_ellipseModel zero_lt_one, deriv_ellipseModel zero_lt_one]; simp [det2_apply]
  obtain ⟨hL1, hL2⟩ := deriv2_linear_comp_fin2 L
    ((contDiff_dualConstCurvBetaPos 1 0 0 0 1 0).contDiffAt.of_le (by simp) :
      ContDiffAt ℝ 2 (dualConstCurvBetaPos 1 0 0 0 1 0) 0)
  obtain ⟨hA1, hA2⟩ := deriv2_matrix_mulVec_add (dualHomMatrixPos 1 c₀ c₁ 0) β₀
    ((contDiff_ellipseModel 1).contDiffAt.of_le (by simp) : ContDiffAt ℝ 2 (ellipseModel 1) 0)
  obtain ⟨hB1, hB2⟩ := deriv2_matrix_mulVec_add (dualHomMatrixPos 1 0 0 1) 0
    ((contDiff_ellipseModel 1).contDiffAt.of_le (by simp) : ContDiffAt ℝ 2 (ellipseModel 1) 0)
  have hdetL := det2_linearMap_comp L (deriv (dualConstCurvBetaPos 1 0 0 0 1 0) 0)
    (deriv (deriv (dualConstCurvBetaPos 1 0 0 0 1 0)) 0)
  rw [show LinearMap.det L = 1 from (isEquiaffineMap_iff T).mp hT, one_mul, ← hL1, ← hL2] at hdetL
  have hdet_rhs : det2 (deriv (fun s ↦ L (dualConstCurvBetaPos 1 0 0 0 1 0 s)) 0)
      (deriv (deriv (fun s ↦ L (dualConstCurvBetaPos 1 0 0 0 1 0 s))) 0) = -(c₀ ^ 2 + c₁ ^ 2) := by
    rw [hβ_eq, hA1, hA2, det2_matrix_mulVec, hα_w, mul_one, det_dualHomMatrixPos zero_lt_one]; ring
  have hdet_lhs : det2 (deriv (dualConstCurvBetaPos 1 0 0 0 1 0) 0)
      (deriv (deriv (dualConstCurvBetaPos 1 0 0 0 1 0)) 0) = 1 := by
    rw [hsrc, hB1, hB2, det2_matrix_mulVec, hα_w, mul_one, det_dualHomMatrixPos zero_lt_one]; ring
  nlinarith [hdetL, hdet_rhs, hdet_lhs, sq_nonneg c₀, sq_nonneg c₁]

/-- Counterexample showing that for $r = -1 < 0$ and $m = 0$, the omitted $c_2$-mode
$\beta(s) = (3\cosh s, \sinh s)$ cannot be mapped into the two-parameter $c_2 = 0$ family by any
real equiaffine transformation. -/
theorem erratum_eqcurva01_neg_missing_hom_mode :
    let γ : ℝ → Fin 2 → DualNumber ℝ :=
      fun s ↦ dualVecMk (hyperbolaModel (-1) s) (dualConstCurvBetaNeg (-1) 0 1 0 2 0 s)
    ContDiff ℝ ⊤ γ ∧ IsDualEquiaffineArcLengthOn γ univ ∧
      (∀ s, dualEquiaffineCurvature γ s = inl (-1)) ∧
      ¬ ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T ∧
        ∃ (c₀ c₁ : ℝ) (β₀ : Fin 2 → ℝ), ∀ s,
          dualEquiaffineOfReal T (γ s) =
            dualVecMk (hyperbolaModel (-1) s) (dualConstCurvBetaNeg (-1) 0 c₀ c₁ 0 β₀ s) := by
  intro γ
  obtain ⟨hcd, harc, hκ⟩ := dualConstCurvBetaNeg_spec (by norm_num : (-1 : ℝ) < 0) 0 1 0 2 0
  refine ⟨hcd, harc, hκ, ?_⟩
  rintro ⟨T, -, c₀, c₁, β₀, hEq⟩
  have hα : ∀ s, T ![Real.sinh s, Real.cosh s] = ![Real.sinh s, Real.cosh s] := fun s ↦ by
    simpa [γ, hyperbolaModel_def] using congrArg dualVecReal (hEq s)
  have hβ : ∀ s, T.linear ![3 * Real.cosh s, Real.sinh s] =
      ![c₀ * Real.cosh s + c₁ * Real.sinh s, -c₀ * Real.sinh s - c₁ * Real.cosh s] + β₀ :=
    fun s ↦ by
      have h1 : dualConstCurvBetaNeg (-1) 0 1 0 2 0 s = ![3 * Real.cosh s, Real.sinh s] := by
        ext i; fin_cases i <;> simp [dualConstCurvBetaNeg_def] <;> ring
      have h2 : dualConstCurvBetaNeg (-1) 0 c₀ c₁ 0 β₀ s =
          ![c₀ * Real.cosh s + c₁ * Real.sinh s, -c₀ * Real.sinh s - c₁ * Real.cosh s] + β₀ := by
        ext i; fin_cases i <;> simp [dualConstCurvBetaNeg_def]
      simpa [γ, h1, h2] using congrArg dualVecDual (hEq s)
  have hsh1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  have hch1 : Real.cosh 1 - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_cosh.mpr one_ne_zero).ne'
  have hT_sub : ∀ u v, T.linear (u - v) = T u - T v := fun u v ↦ by
    have h := T.map_vadd v (u - v)
    simp only [vadd_eq_add, sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hTe1 : T.linear ![1, 0] = ![1, 0] := by
    have hdiff := hT_sub ![Real.sinh 1, Real.cosh 1] ![Real.sinh (-1), Real.cosh (-1)]
    rw [hα 1, hα (-1), Real.sinh_neg, Real.cosh_neg] at hdiff
    have hvec : ![Real.sinh 1, Real.cosh 1] - ![-Real.sinh 1, Real.cosh 1] =
        (2 * Real.sinh 1) • (![1, 0] : Fin 2 → ℝ) := by ext i; fin_cases i <;> simp; ring
    rw [hvec, map_smul] at hdiff
    exact smul_right_injective (Fin 2 → ℝ) (mul_ne_zero two_ne_zero hsh1) hdiff
  have hTe2 : T.linear ![0, 1] = ![0, 1] := by
    have hdiff := hT_sub ![Real.sinh 1, Real.cosh 1] ![Real.sinh 0, Real.cosh 0]
    rw [hα 1, hα 0, Real.sinh_zero, Real.cosh_zero] at hdiff
    have hvec : ![Real.sinh 1, Real.cosh 1] - ![0, 1] =
        Real.sinh 1 • (![1, 0] : Fin 2 → ℝ) + (Real.cosh 1 - 1) • ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hvec, map_add, map_smul, map_smul, hTe1] at hdiff
    exact smul_right_injective (Fin 2 → ℝ) hch1 (add_left_cancel hdiff)
  have hTid : ∀ v : Fin 2 → ℝ, T.linear v = v := fun v ↦ by
    conv_lhs => rw [fin2_eq_basis_comb v, map_add, map_smul, map_smul, hTe1, hTe2]
    exact (fin2_eq_basis_comb v).symm
  simp only [hTid] at hβ
  have h0_1 := congrFun (hβ 1) 0; have h0_m1 := congrFun (hβ (-1)) 0
  have h0_0 := congrFun (hβ 0) 0; have h1_1 := congrFun (hβ 1) 1; have h1_m1 := congrFun (hβ (-1)) 1
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sinh_neg, Real.cosh_neg,
    Real.sinh_zero, Real.cosh_zero, mul_zero, mul_one, add_zero]
    at h0_1 h0_m1 h0_0 h1_1 h1_m1
  have hc1 : c₁ = 0 := mul_left_cancel₀ (mul_ne_zero two_ne_zero hsh1) (by linarith)
  have hc0 : c₀ = -1 := mul_left_cancel₀ (mul_ne_zero two_ne_zero hsh1) (by linarith)
  subst hc1; subst hc0; exact hch1 (by linarith)

/-- Counterexample showing that a curve with non-degenerate dual part and nonzero constant
equiaffine curvature need not have pure real or pure dual curvature. -/
theorem erratum_eqcurva02_mixed_constant_curvature :
    let γ : ℝ → Fin 2 → DualNumber ℝ :=
      fun s ↦ dualVecMk (hyperbolaModel (-1) s) (dualConstCurvBetaNeg (-1) 1 0 0 0 0 s)
    ContDiff ℝ ⊤ γ ∧ IsDualEquiaffineArcLengthOn γ univ ∧
      (∀ s, det2 (deriv (dualVecDual ∘ γ) s) (deriv (deriv (dualVecDual ∘ γ)) s) ≠ 0) ∧
      (∀ s, dualEquiaffineCurvature γ s = (-1, 1)) ∧
      ((-1 : ℝ), (1 : ℝ)).fst ≠ 0 ∧ ((-1 : ℝ), (1 : ℝ)).snd ≠ 0 := by
  obtain ⟨hcd, harc, hκ, hneg⟩ := erratum_eqcurva01_neg_nonzero_dual
  exact ⟨hcd, harc, fun s ↦ (hneg s).ne, hκ, by norm_num, by norm_num⟩

/-- Counterexample showing that for $r = 1 > 0$ with non-degenerate dual part, the dual curve
$\beta(s) = (3\cos s, \sin s)$ cannot satisfy the unamended circle equation
$(x - x_0)^2/a^2 + (y - y_0)^2/a^2 = 1$ after any real equiaffine map preserving the unit circle
real part. -/
theorem erratum_eqcurva02_pos_noncircular_ellipse :
    let γ : ℝ → Fin 2 → DualNumber ℝ :=
      fun s ↦ dualVecMk (ellipseModel 1 s) (dualConstCurvBetaPos 1 0 1 0 2 0 s)
    ContDiff ℝ ⊤ γ ∧ IsDualEquiaffineArcLengthOn γ univ ∧
      (∀ s, dualEquiaffineCurvature γ s = inl 1) ∧
      (∀ s, det2 (deriv (dualVecDual ∘ γ) s) (deriv (deriv (dualVecDual ∘ γ)) s) = 3) ∧
      ∀ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T →
        (∀ s, (T (dualVecReal (γ s)) 0) ^ 2 + (T (dualVecReal (γ s)) 1) ^ 2 = 1) →
        ¬ ∃ (a x₀ y₀ : ℝ), a ≠ 0 ∧ ∀ s,
          (T.linear (dualVecDual (γ s)) 0 - x₀) ^ 2 / a ^ 2 +
            (T.linear (dualVecDual (γ s)) 1 - y₀) ^ 2 / a ^ 2 = 1 := by
  intro γ
  obtain ⟨hcd, harc, hκ⟩ := dualConstCurvBetaPos_spec zero_lt_one 0 1 0 2 0
  have hβ_eq : dualVecDual ∘ γ = fun s ↦ ![3 * Real.cos s, Real.sin s] := funext fun s ↦ by
    ext i; fin_cases i <;> simp [γ, dualConstCurvBetaPos_def] <;> ring
  have hdetβ : ∀ s,
      det2 (deriv (dualVecDual ∘ γ) s) (deriv (deriv (dualVecDual ∘ γ)) s) = 3 := by
    have hd1 : deriv (dualVecDual ∘ γ) = fun u ↦ ![-3 * Real.sin u, Real.cos u] := by
      rw [hβ_eq]
      exact deriv_fin2 (fun u ↦ ((Real.hasDerivAt_cos u).const_mul 3).congr_deriv (by ring))
        Real.hasDerivAt_sin
    have hd2 : deriv (deriv (dualVecDual ∘ γ)) = fun u ↦ ![-3 * Real.cos u, -Real.sin u] := by
      rw [hd1]
      exact deriv_fin2 (fun u ↦ ((Real.hasDerivAt_sin u).const_mul (-3)).congr_deriv (by ring))
        Real.hasDerivAt_cos
    intro s; rw [hd2, hd1]
    simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 3 * Real.sin_sq_add_cos_sq s
  refine ⟨hcd, harc, hκ, hdetβ, fun T hT hcirc ↦ ?_⟩
  rintro ⟨a, x₀, y₀, ha, hβcirc⟩
  let p := T 0; let v₁ := T.linear ![1, 0]; let v₂ := T.linear ![0, 1]
  have hdetv : det2 v₁ v₂ = 1 := det2_affineEquiv_basis hT
  have hTα : ∀ s, T (dualVecReal (γ s)) = p + Real.sin s • v₁ - Real.cos s • v₂ := fun s ↦ by
    have hc := affineEquiv_apply_eq_comb T (ellipseModel 1 s)
    simp only [γ, dualVecReal_dualVecMk, ellipseModel_apply_zero, ellipseModel_apply_one,
      Real.sqrt_one, one_mul, div_one, neg_smul] at hc ⊢
    rw [hc]; abel
  have hcirc' : ∀ s, (p 0 + Real.sin s * v₁ 0 - Real.cos s * v₂ 0) ^ 2 +
      (p 1 + Real.sin s * v₁ 1 - Real.cos s * v₂ 1) ^ 2 = 1 := fun s ↦ by
    simpa [hTα s] using hcirc s
  have h0 := hcirc' 0; have hπ := hcirc' Real.pi
  have hp2 := hcirc' (Real.pi / 2); have hm2 := hcirc' (-(Real.pi / 2))
  simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two,
    Real.cos_pi_div_two, Real.sin_neg, Real.cos_neg, zero_mul, one_mul, neg_mul, add_zero,
    sub_zero, sub_neg_eq_add] at h0 hπ hp2 hm2
  have hpv₂ : p 0 * v₂ 0 + p 1 * v₂ 1 = 0 := by linarith
  have hpv₁ : p 0 * v₁ 0 + p 1 * v₁ 1 = 0 := by linarith
  have hp0 : p 0 = 0 := by
    have : p 0 * det2 v₁ v₂ = v₂ 1 * (p 0 * v₁ 0 + p 1 * v₁ 1) -
        v₁ 1 * (p 0 * v₂ 0 + p 1 * v₂ 1) := by simp [det2_apply]; ring
    rw [hdetv, mul_one, hpv₁, hpv₂] at this; linarith
  have hp1 : p 1 = 0 := by
    have : p 1 * det2 v₁ v₂ = v₁ 0 * (p 0 * v₂ 0 + p 1 * v₂ 1) -
        v₂ 0 * (p 0 * v₁ 0 + p 1 * v₁ 1) := by simp [det2_apply]; ring
    rw [hdetv, mul_one, hpv₁, hpv₂] at this; linarith
  have hv₁n : v₁ 0 ^ 2 + v₁ 1 ^ 2 = 1 := by nlinarith [hp2, hp0, hp1]
  have hv₂n : v₂ 0 ^ 2 + v₂ 1 ^ 2 = 1 := by nlinarith [h0, hp0, hp1]
  have hTβ : ∀ s, T.linear (dualVecDual (γ s)) = (3 * Real.cos s) • v₁ + Real.sin s • v₂ :=
    fun s ↦ by
      have h1 : dualVecDual (γ s) = (3 * Real.cos s) • (![1, 0] : Fin 2 → ℝ) +
          Real.sin s • ![0, 1] := by
        have := congrFun hβ_eq s; dsimp only [Function.comp_apply] at this
        rw [this]; ext i; fin_cases i <;> simp
      rw [h1, map_add, map_smul, map_smul]
  have hβ' : ∀ s, (3 * Real.cos s * v₁ 0 + Real.sin s * v₂ 0 - x₀) ^ 2 +
      (3 * Real.cos s * v₁ 1 + Real.sin s * v₂ 1 - y₀) ^ 2 = a ^ 2 := fun s ↦ by
    have h := hβcirc s
    rw [← add_div, div_eq_one_iff_eq (pow_ne_zero 2 ha)] at h
    simpa [hTβ s] using h
  have hb0 := hβ' 0; have hbπ := hβ' Real.pi
  have hbp2 := hβ' (Real.pi / 2); have hbm2 := hβ' (-(Real.pi / 2))
  simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two,
    Real.cos_pi_div_two, Real.sin_neg, Real.cos_neg, zero_mul, one_mul, neg_mul, mul_one,
    add_zero] at hb0 hbπ hbp2 hbm2
  nlinarith [hv₁n, hv₂n]

/-- Counterexample showing that for $r = -1 < 0$ with non-degenerate dual part, the dual curve
$\beta(s) = (\sinh s, -\cosh s)$ cannot satisfy the unamended equation
$(x - x_0)^2/a^2 - (y - y_0)^2/a^2 = 1$ after any real equiaffine map preserving the standard
hyperbola real part $-x^2 + y^2 = 1$. -/
theorem erratum_eqcurva02_neg_sign_obstruction :
    let γ : ℝ → Fin 2 → DualNumber ℝ :=
      fun s ↦ dualVecMk (hyperbolaModel (-1) s) (dualConstCurvBetaNeg (-1) 0 0 1 0 0 s)
    ContDiff ℝ ⊤ γ ∧ IsDualEquiaffineArcLengthOn γ univ ∧
      (∀ s, dualEquiaffineCurvature γ s = inl (-1)) ∧
      (∀ s, det2 (deriv (dualVecDual ∘ γ) s) (deriv (deriv (dualVecDual ∘ γ)) s) = -1) ∧
      ∀ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ), IsEquiaffineMap T →
        (∀ s, -(T (dualVecReal (γ s)) 0) ^ 2 + (T (dualVecReal (γ s)) 1) ^ 2 = 1) →
        ¬ ∃ (a x₀ y₀ : ℝ), a ≠ 0 ∧ ∀ s,
          (T.linear (dualVecDual (γ s)) 0 - x₀) ^ 2 / a ^ 2 +
            (-1) * (T.linear (dualVecDual (γ s)) 1 - y₀) ^ 2 / a ^ 2 = 1 := by
  intro γ
  obtain ⟨hcd, harc, hκ⟩ := dualConstCurvBetaNeg_spec (by norm_num : (-1 : ℝ) < 0) 0 0 1 0 0
  have hβ_eq : dualVecDual ∘ γ = fun s ↦ ![Real.sinh s, -Real.cosh s] := funext fun s ↦ by
    ext i; fin_cases i <;> simp [γ, dualConstCurvBetaNeg_def]
  have hdetβ : ∀ s,
      det2 (deriv (dualVecDual ∘ γ) s) (deriv (deriv (dualVecDual ∘ γ)) s) = -1 := by
    have hd1 : deriv (dualVecDual ∘ γ) = fun u ↦ ![Real.cosh u, -Real.sinh u] := by
      rw [hβ_eq]
      exact deriv_fin2 Real.hasDerivAt_sinh (fun u ↦ (Real.hasDerivAt_cosh u).neg)
    have hd2 : deriv (deriv (dualVecDual ∘ γ)) = fun u ↦ ![Real.sinh u, -Real.cosh u] := by
      rw [hd1]
      exact deriv_fin2 Real.hasDerivAt_cosh (fun u ↦ (Real.hasDerivAt_sinh u).neg)
    intro s; rw [hd2, hd1]
    simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -Real.cosh_sq_sub_sinh_sq s
  refine ⟨hcd, harc, hκ, hdetβ, fun T hT hhyp ↦ ?_⟩
  rintro ⟨a, x₀, y₀, ha, hβhyp⟩
  let p := T 0; let v₁ := T.linear ![1, 0]; let v₂ := T.linear ![0, 1]
  have hdetv : det2 v₁ v₂ = 1 := det2_affineEquiv_basis hT
  let B : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v ↦ u 0 * v 0 - u 1 * v 1
  have hTα : ∀ s, T (dualVecReal (γ s)) = p + Real.sinh s • v₁ + Real.cosh s • v₂ := fun s ↦ by
    simpa [γ, hyperbolaModel_apply_zero, hyperbolaModel_apply_one] using
      affineEquiv_apply_eq_comb T (hyperbolaModel (-1) s)
  have hQα : ∀ s, B p p + 2 * Real.sinh s * B p v₁ + 2 * Real.cosh s * B p v₂ +
      Real.sinh s ^ 2 * B v₁ v₁ + 2 * Real.sinh s * Real.cosh s * B v₁ v₂ +
      Real.cosh s ^ 2 * B v₂ v₂ = -1 := fun s ↦ by
    have h := hhyp s; rw [hTα s] at h
    dsimp only [B]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h; linarith
  have hsh1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  have hch1_gt : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have hch2_eq : Real.cosh 2 = 2 * Real.cosh 1 ^ 2 - 1 := by
    have h := Real.cosh_add 1 1; rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
    linear_combination h - Real.cosh_sq_sub_sinh_sq 1
  have hodd : ∀ s, s ≠ 0 → B p v₁ + Real.cosh s * B v₁ v₂ = 0 := fun s hs ↦ by
    have hp := hQα s; have hm := hQα (-s)
    rw [Real.sinh_neg, Real.cosh_neg] at hm
    have hsh : Real.sinh s ≠ 0 := fun hz ↦ hs (Real.sinh_eq_zero.mp hz)
    exact (mul_eq_zero.mp (by linarith :
      4 * Real.sinh s * (B p v₁ + Real.cosh s * B v₁ v₂) = 0)).resolve_left
      (mul_ne_zero (by norm_num) hsh)
  have ho1 := hodd 1 one_ne_zero; have ho2 := hodd 2 two_ne_zero
  have hch_diff : Real.cosh 2 - Real.cosh 1 ≠ 0 :=
    (show 0 < Real.cosh 2 - Real.cosh 1 by rw [hch2_eq]; nlinarith).ne'
  have hBv12 : B v₁ v₂ = 0 := mul_left_cancel₀ hch_diff
    (by linarith : (Real.cosh 2 - Real.cosh 1) * B v₁ v₂ = (Real.cosh 2 - Real.cosh 1) * 0)
  have hBpv1 : B p v₁ = 0 := by rw [hBv12, mul_zero, add_zero] at ho1; exact ho1
  have heven : ∀ s, (B v₁ v₁ + B v₂ v₂) * Real.cosh s ^ 2 +
      2 * B p v₂ * Real.cosh s + (B p p - B v₁ v₁ + 1) = 0 := fun s ↦ by
    have h := hQα s; rw [hBv12, hBpv1] at h
    linear_combination h + B v₁ v₁ * Real.cosh_sq_sub_sinh_sq s
  have he0 := heven 0; have he1 := heven 1; have he2 := heven 2
  rw [Real.cosh_zero] at he0
  have hch1_sub : Real.cosh 1 - 1 ≠ 0 := by linarith
  have hch2_sub : Real.cosh 2 - 1 ≠ 0 := by rw [hch2_eq]; nlinarith
  have hd1 : (B v₁ v₁ + B v₂ v₂) * (Real.cosh 1 + 1) + 2 * B p v₂ = 0 :=
    (mul_eq_zero.mp (by linarith : (Real.cosh 1 - 1) *
      ((B v₁ v₁ + B v₂ v₂) * (Real.cosh 1 + 1) + 2 * B p v₂) = 0)).resolve_left hch1_sub
  have hd2 : (B v₁ v₁ + B v₂ v₂) * (Real.cosh 2 + 1) + 2 * B p v₂ = 0 :=
    (mul_eq_zero.mp (by linarith : (Real.cosh 2 - 1) *
      ((B v₁ v₁ + B v₂ v₂) * (Real.cosh 2 + 1) + 2 * B p v₂) = 0)).resolve_left hch2_sub
  have hsumB : B v₁ v₁ + B v₂ v₂ = 0 := mul_left_cancel₀ hch_diff
    (by linarith : (Real.cosh 2 - Real.cosh 1) * (B v₁ v₁ + B v₂ v₂) =
      (Real.cosh 2 - Real.cosh 1) * 0)
  have hBpv2 : B p v₂ = 0 := by rw [hsumB, zero_mul, zero_add] at hd1; linarith
  have hB_zero_eq : ∀ q : Fin 2 → ℝ, B q v₁ = 0 → B q v₂ = 0 → q = 0 := fun q hq1 hq2 ↦ by
    dsimp only [B] at hq1 hq2
    ext i; fin_cases i
    · have : q 0 * det2 v₁ v₂ = v₂ 1 * (q 0 * v₁ 0 - q 1 * v₁ 1) -
          v₁ 1 * (q 0 * v₂ 0 - q 1 * v₂ 1) := by simp [det2_apply]; ring
      rw [hdetv, mul_one, hq1, hq2] at this; simp only [Fin.zero_eta, Pi.zero_apply]; linarith
    · have : q 1 * det2 v₁ v₂ = v₂ 0 * (q 0 * v₁ 0 - q 1 * v₁ 1) -
          v₁ 0 * (q 0 * v₂ 0 - q 1 * v₂ 1) := by simp [det2_apply]; ring
      rw [hdetv, mul_one, hq1, hq2] at this; simp only [Fin.mk_one, Pi.zero_apply]; linarith
  have hBpp : B p p = 0 := by simp [hB_zero_eq p hBpv1 hBpv2, B]
  have hBv11 : B v₁ v₁ = 1 := by linarith
  have hBv22 : B v₂ v₂ = -1 := by linarith
  let q : Fin 2 → ℝ := ![x₀, y₀]
  have hTβ : ∀ s, T.linear (dualVecDual (γ s)) = Real.sinh s • v₁ - Real.cosh s • v₂ := fun s ↦ by
    have h1 : dualVecDual (γ s) = Real.sinh s • (![1, 0] : Fin 2 → ℝ) +
        (-Real.cosh s) • ![0, 1] := by
      have := congrFun hβ_eq s; dsimp only [Function.comp_apply] at this
      rw [this]; ext i; fin_cases i <;> simp
    rw [h1, map_add, map_smul, map_smul, neg_smul, ← sub_eq_add_neg]
  have hQβ : ∀ s, -1 - 2 * Real.sinh s * B q v₁ + 2 * Real.cosh s * B q v₂ + B q q = a ^ 2 :=
    fun s ↦ by
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      have h' : (T.linear (dualVecDual (γ s)) 0 - q 0) ^ 2 -
          (T.linear (dualVecDual (γ s)) 1 - q 1) ^ 2 = a ^ 2 := by
        have hmul := congrArg (· * a ^ 2) (hβhyp s)
        dsimp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp at hmul; linarith
      rw [hTβ s] at h'; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h'
      dsimp only [B] at hBv11 hBv22 hBv12 ⊢
      linear_combination h' - Real.sinh s ^ 2 * hBv11 - Real.cosh s ^ 2 * hBv22 +
        2 * Real.sinh s * Real.cosh s * hBv12 + Real.cosh_sq_sub_sinh_sq s
  have hq0 := hQβ 0; have hq1 := hQβ 1; have hqm1 := hQβ (-1)
  rw [Real.sinh_zero, Real.cosh_zero] at hq0; rw [Real.sinh_neg, Real.cosh_neg] at hqm1
  have hBq1 : B q v₁ = 0 := (mul_eq_zero.mp (by linarith :
    4 * Real.sinh 1 * B q v₁ = 0)).resolve_left (mul_ne_zero (by norm_num) hsh1)
  have hBq2 : B q v₂ = 0 := (mul_eq_zero.mp (by linarith :
    2 * (Real.cosh 1 - 1) * B q v₂ = 0)).resolve_left (mul_ne_zero two_ne_zero hch1_sub)
  have hBqq : B q q = 0 := by simp [hB_zero_eq q hBq1 hBq2, B]
  nlinarith [hq0, hBq1, hBq2, hBqq, sq_nonneg a]

end ErrataCounterexamples

end Papers.arxiv_2512_01593
