module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2508_03455.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Papers.arxiv_2508_03455.PeriodicSobolev

/-!
# Section 4 Viscous Burgers Exact Solution, Smooth Flux Cutoff, and Mesh-Step Scaling

Formalizes the Cole–Hopf viscous Burgers benchmark from Section 4 of `arXiv:2508.03455v2` under
standard Lean axioms: PDE verification, all-order space-time Bochner regularity, smooth compactly
supported flux cutoff `burgersFlux`, and mesh-step compatibility `burgers_hyp_delta`.

## Main declarations

* `Papers.arxiv_2508_03455.burgersA`, `burgersNu`, `burgersT`, `burgersPhiLift`,
  `burgersDenom`, `burgersExactLift`, `burgersExactSolution`
* `Papers.arxiv_2508_03455.burgersDenom_ge_one_tenth`,
  `abs_burgersExactSolution_lt_one_fourth`, `isDiffusiveConservationSolution_burgers`,
  `solutionBochnerRegularity_burgers`
* `Papers.arxiv_2508_03455.burgersFlux`, `memWInftyR_burgersFlux`,
  `isDiffusiveConservationSolution_burgersFlux`, `burgers_hyp_delta`

## Source correspondence

* `FSL_main.tex` (`arXiv:2508.03455v2`), Section 4, Theorem 3.2, and Theorem 3.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### 1. Section 4 Viscous Burgers Parameters and Exact Solution -/

/-- Cole–Hopf amplitude parameter $A = 9 / 10$ from Section 4. -/
noncomputable def burgersA : ℝ := 9 / 10

/-- Viscosity coefficient $\nu = 10^{-3}$ from Section 4. -/
noncomputable def burgersNu : ℝ := 1 / 1000

/-- Final time $T = 1$ from Section 4. -/
def burgersT : ℝ := 1

/-- Unfolding identity for `burgersA`. -/
theorem burgersA_def : burgersA = 9 / 10 := by rfl

/-- Unfolding identity for `burgersNu`. -/
theorem burgersNu_def : burgersNu = 1 / 1000 := by rfl

/-- Unfolding identity for `burgersT`. -/
theorem burgersT_def : burgersT = 1 := by rfl

/-- 1-periodic Cole–Hopf heat-equation potential lifted to $\mathbb{R}$. -/
noncomputable def burgersPhiLift (t x : ℝ) : ℝ :=
  1 + burgersA * Real.exp (-4 * Real.pi ^ 2 * burgersNu * t) * Real.cos (2 * Real.pi * x)

/-- Unfolding identity for `burgersPhiLift`. -/
theorem burgersPhiLift_def (t x : ℝ) : burgersPhiLift t x = 1 +
    burgersA * Real.exp (-4 * Real.pi ^ 2 * burgersNu * t) * Real.cos (2 * Real.pi * x) := by rfl

/-- Spatial 1-periodicity of `burgersPhiLift t`. -/
theorem periodic_burgersPhiLift (t : ℝ) : Function.Periodic (burgersPhiLift t) 1 := fun x ↦ by
  rw [burgersPhiLift_def, burgersPhiLift_def,
    show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Denominator $1 + A \exp(-4 \pi^2 \nu t) \cos(2 \pi x)$ descended to `UnitAddCircle`. -/
noncomputable def burgersDenom (t : ℝ) : UnitAddCircle → ℝ :=
  Function.Periodic.lift (periodic_burgersPhiLift t)

/-- Unfolding identity for `burgersDenom`. -/
theorem burgersDenom_def (t : ℝ) :
    burgersDenom t = Function.Periodic.lift (periodic_burgersPhiLift t) := by rfl

@[simp]
theorem burgersDenom_coe (t x : ℝ) : burgersDenom t (x : UnitAddCircle) = burgersPhiLift t x := by
  rw [burgersDenom_def]; exact Function.Periodic.lift_coe _ x

/-- Real-line 1-periodic lift of the Section 4 Cole–Hopf viscous Burgers solution. -/
noncomputable def burgersExactLift (t x : ℝ) : ℝ :=
  (4 * burgersNu * burgersA * Real.pi * Real.exp (-4 * Real.pi ^ 2 * burgersNu * t) *
    Real.sin (2 * Real.pi * x)) / burgersPhiLift t x

/-- Unfolding identity for `burgersExactLift`. -/
theorem burgersExactLift_def (t x : ℝ) : burgersExactLift t x =
    (4 * burgersNu * burgersA * Real.pi * Real.exp (-4 * Real.pi ^ 2 * burgersNu * t) *
      Real.sin (2 * Real.pi * x)) / burgersPhiLift t x := by rfl

/-- Spatial 1-periodicity of `burgersExactLift t`. -/
theorem periodic_burgersExactLift (t : ℝ) : Function.Periodic (burgersExactLift t) 1 := fun x ↦ by
  rw [burgersExactLift_def, burgersExactLift_def,
    show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi,
    periodic_burgersPhiLift t x]

/-- Exact solution $u(t, x)$ of the Section 4 viscous Burgers equation on `UnitAddCircle`. -/
noncomputable def burgersExactSolution (t : ℝ) : UnitAddCircle → ℝ :=
  Function.Periodic.lift (periodic_burgersExactLift t)

/-- Unfolding identity for `burgersExactSolution`. -/
theorem burgersExactSolution_def (t : ℝ) :
    burgersExactSolution t = Function.Periodic.lift (periodic_burgersExactLift t) := by rfl

@[simp]
theorem burgersExactSolution_coe (t x : ℝ) :
    burgersExactSolution t (x : UnitAddCircle) = burgersExactLift t x := by
  rw [burgersExactSolution_def]; exact Function.Periodic.lift_coe _ x

@[simp]
theorem periodicLift_burgersExactSolution (t : ℝ) :
    periodicLift (burgersExactSolution t) = burgersExactLift t := by
  ext x; simp [periodicLift_apply]

/-- Initial condition formula for `burgersExactSolution 0`. -/
theorem burgersExactSolution_zero_coe (x : ℝ) : burgersExactSolution 0 (x : UnitAddCircle) =
    (4 * burgersNu * burgersA * Real.pi * Real.sin (2 * Real.pi * x)) /
      (1 + burgersA * Real.cos (2 * Real.pi * x)) := by
  simp [burgersExactLift_def, burgersPhiLift_def]

/-! ### 2. Positivity, Uniform Bounds, and Cole–Hopf PDE Verification -/

/-- Lower bound `1 / 10 ≤ burgersPhiLift t x` for all $t \ge 0$ and $x \in \mathbb{R}$. -/
theorem burgersPhiLift_ge_one_tenth {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    1 / 10 ≤ burgersPhiLift t x := by
  rw [burgersPhiLift_def, burgersA_def, burgersNu_def]
  have hle : Real.exp (-4 * Real.pi ^ 2 * (1 / 1000) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg Real.pi])
  have hpos := Real.exp_pos (-4 * Real.pi ^ 2 * (1 / 1000) * t)
  have hcos := Real.neg_one_le_cos (2 * Real.pi * x); nlinarith

/-- Lower bound `1 / 10 ≤ burgersDenom t x` for all $t \ge 0$ and $x \in \mathbb{T}$. -/
theorem burgersDenom_ge_one_tenth {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) :
    1 / 10 ≤ burgersDenom t x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [burgersDenom_coe]; exact burgersPhiLift_ge_one_tenth ht r

private theorem burgersPhiLift_ge_of_neg_one_le {t : ℝ} (ht : -1 ≤ t) (x : ℝ) :
    1 / 28 ≤ burgersPhiLift t x := by
  rw [burgersPhiLift_def, burgersA_def, burgersNu_def]
  set z : ℝ := -4 * Real.pi ^ 2 * (1 / 1000) * t
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hz_le : z ≤ 1 / 15 := by dsimp only [z]; nlinarith [sq_nonneg Real.pi]
  have hexp_inv : 14 / 15 ≤ (Real.exp z)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-z)]
  have hp := Real.exp_pos z
  have hexp_le : Real.exp z ≤ 15 / 14 := by
    have h1 := mul_le_mul_of_nonneg_right hexp_inv hp.le
    rw [inv_mul_cancel₀ hp.ne'] at h1; linarith
  have hcos := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * x)); nlinarith [hcos.1, hcos.2]

/-- Uniform pointwise bound $|u(t, x)| < 1 / 4$ for all $t \ge 0$ and $x \in \mathbb{T}$. -/
theorem abs_burgersExactSolution_lt_one_fourth {t : ℝ} (ht : 0 ≤ t) (x : UnitAddCircle) :
    |burgersExactSolution t x| < 1 / 4 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [burgersExactSolution_coe, burgersExactLift_def, burgersA_def, burgersNu_def, abs_div]
  have hden_pos : 0 < burgersPhiLift t r := by linarith [burgersPhiLift_ge_one_tenth ht r]
  have hexp_le : Real.exp (-4 * Real.pi ^ 2 * (1 / 1000) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg Real.pi])
  have hnum_le : |4 * (1 / 1000 : ℝ) * (9 / 10) * Real.pi *
      Real.exp (-4 * Real.pi ^ 2 * (1 / 1000) * t) * Real.sin (2 * Real.pi * r)| ≤
      (36 / 10000 : ℝ) * Real.pi := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (Real.exp_pos (-4 * Real.pi ^ 2 * (1 / 1000) * t))]
    have hsin := Real.abs_sin_le_one (2 * Real.pi * r)
    calc (4 * (1 / 1000 : ℝ) * (9 / 10) * Real.pi) *
          Real.exp (-4 * Real.pi ^ 2 * (1 / 1000) * t) * |Real.sin (2 * Real.pi * r)|
        ≤ (4 * (1 / 1000 : ℝ) * (9 / 10) * Real.pi) * 1 * 1 := by gcongr
      _ = (36 / 10000 : ℝ) * Real.pi := by norm_num
  rw [abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  nlinarith [Real.pi_lt_four, burgersPhiLift_ge_one_tenth ht r]

private noncomputable def bPhiT (t x : ℝ) : ℝ := -4 * Real.pi ^ 2 * burgersNu * burgersA *
  Real.exp (-4 * Real.pi ^ 2 * burgersNu * t) * Real.cos (2 * Real.pi * x)
private noncomputable def bPhiX (t x : ℝ) : ℝ := -2 * Real.pi * burgersA *
  Real.exp (-4 * Real.pi ^ 2 * burgersNu * t) * Real.sin (2 * Real.pi * x)
private noncomputable def bPhiXX (t x : ℝ) : ℝ := -4 * Real.pi ^ 2 * burgersA *
  Real.exp (-4 * Real.pi ^ 2 * burgersNu * t) * Real.cos (2 * Real.pi * x)
private noncomputable def bPhiXXX (t x : ℝ) : ℝ := 8 * Real.pi ^ 3 * burgersA *
  Real.exp (-4 * Real.pi ^ 2 * burgersNu * t) * Real.sin (2 * Real.pi * x)

private theorem hasDerivAt_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x)
    (hfg : ∀ y, f y = g y) (h' : f' = g') : HasDerivAt g g' x :=
  (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hfg y).symm)).congr_deriv h'

private theorem hasDerivAt_exp_nu (t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (-4 * Real.pi ^ 2 * burgersNu * τ))
      ((-4 * Real.pi ^ 2 * burgersNu) * Real.exp (-4 * Real.pi ^ 2 * burgersNu * t)) t :=
  hasDerivAt_eq ((hasDerivAt_id t).const_mul (-4 * Real.pi ^ 2 * burgersNu)).exp
    (fun _ ↦ by simp only [id_eq]) (by simp only [id_eq]; ring)

private theorem hasDerivAt_bPhi_t (t x : ℝ) :
    HasDerivAt (fun τ ↦ burgersPhiLift τ x) (bPhiT t x) t :=
  hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_exp_nu t).const_mul burgersA
    ).mul_const (Real.cos (2 * Real.pi * x))))
    (fun _ ↦ by simp only [Pi.add_apply, burgersPhiLift]) (by simp only [bPhiT]; ring)

private theorem hasDerivAt_bPhiX_t (t x : ℝ) :
    HasDerivAt (fun τ ↦ bPhiX τ x) (burgersNu * bPhiXXX t x) t :=
  hasDerivAt_eq (((hasDerivAt_exp_nu t).const_mul (-2 * Real.pi * burgersA)).mul_const
    (Real.sin (2 * Real.pi * x))) (fun _ ↦ by simp only [bPhiX]) (by simp only [bPhiXXX]; ring)

private theorem hasDerivAt_bPhi_x (t x : ℝ) :
    HasDerivAt (fun y ↦ burgersPhiLift t y) (bPhiX t x) x :=
  hasDerivAt_eq ((hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id x).const_mul
    (2 * Real.pi)).cos.const_mul (burgersA * Real.exp (-4 * Real.pi ^ 2 * burgersNu * t))))
    (fun _ ↦ by simp only [Pi.add_apply, id_eq, burgersPhiLift]) (by simp only [id_eq, bPhiX]; ring)

private theorem hasDerivAt_bPhiX_x (t x : ℝ) :
    HasDerivAt (fun y ↦ bPhiX t y) (bPhiXX t x) x :=
  hasDerivAt_eq (((hasDerivAt_id x).const_mul (2 * Real.pi)).sin.const_mul
    (-2 * Real.pi * burgersA * Real.exp (-4 * Real.pi ^ 2 * burgersNu * t)))
    (fun _ ↦ by simp only [id_eq, bPhiX]) (by simp only [id_eq, bPhiXX]; ring)

private theorem hasDerivAt_bPhiXX_x (t x : ℝ) :
    HasDerivAt (fun y ↦ bPhiXX t y) (bPhiXXX t x) x :=
  hasDerivAt_eq (((hasDerivAt_id x).const_mul (2 * Real.pi)).cos.const_mul
    (-4 * Real.pi ^ 2 * burgersA * Real.exp (-4 * Real.pi ^ 2 * burgersNu * t)))
    (fun _ ↦ by simp only [id_eq, bPhiXX]) (by simp only [id_eq, bPhiXXX]; ring)

/-- The Cole–Hopf exact solution `burgersExactSolution` solves the viscous Burgers equation
$\partial_t u + u \partial_x u - \nu \partial_x^2 u = 0$ on $\mathbb{T} \times [0, T]$. -/
theorem isDiffusiveConservationSolution_burgers :
    IsDiffusiveConservationSolution burgersNu id burgersT (burgersExactSolution 0)
      burgersExactSolution := by
  rw [isDiffusiveConservationSolution_iff]; refine ⟨rfl, fun t ht z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hphi_ne : ∀ y : ℝ, burgersPhiLift t y ≠ 0 :=
    fun y ↦ by linarith [burgersPhiLift_ge_one_tenth ht.1 y]
  have hch : ∀ τ y : ℝ, burgersExactLift τ y = -2 * burgersNu * bPhiX τ y / burgersPhiLift τ y :=
    fun τ y ↦ by rw [burgersExactLift_def, bPhiX]; ring
  set φ := burgersPhiLift t x; set φt := bPhiT t x; set φx := bPhiX t x
  set φxx := bPhiXX t x; set φxxx := bPhiXXX t x
  have hheat : φt = burgersNu * φxx := by dsimp only [φt, φxx, bPhiT, bPhiXX]; ring
  have hdt : HasDerivAt (fun τ ↦ burgersExactSolution τ (x : UnitAddCircle))
      (((-2 * burgersNu * (burgersNu * φxxx)) * φ - (-2 * burgersNu * φx) * φt) / φ ^ 2) t :=
    hasDerivAt_eq (((hasDerivAt_bPhiX_t t x).const_mul (-2 * burgersNu)).div
      (hasDerivAt_bPhi_t t x) (hphi_ne x))
      (fun τ ↦ by dsimp only [Pi.div_apply]; rw [burgersExactSolution_coe, hch]) rfl
  let ux : ℝ → ℝ := fun y ↦ ((-2 * burgersNu * bPhiXX t y) * burgersPhiLift t y -
    (-2 * burgersNu * bPhiX t y) * bPhiX t y) / burgersPhiLift t y ^ 2
  have hdx : ∀ y : ℝ, HasDerivAt (fun r ↦ periodicLift (burgersExactSolution t) r) (ux y) y :=
    fun y ↦ hasDerivAt_eq (((hasDerivAt_bPhiX_x t y).const_mul (-2 * burgersNu)).div
      (hasDerivAt_bPhi_x t y) (hphi_ne y))
      (fun r ↦ by dsimp only [Pi.div_apply]; rw [periodicLift_burgersExactSolution, hch]) rfl
  have hux_eq : deriv (periodicLift (burgersExactSolution t)) = ux := funext fun y ↦ (hdx y).deriv
  have hnum_x := (((hasDerivAt_bPhiXX_x t x).const_mul (-2 * burgersNu)).mul
    (hasDerivAt_bPhi_x t x)).sub (((hasDerivAt_bPhiX_x t x).const_mul (-2 * burgersNu)).mul
      (hasDerivAt_bPhiX_x t x))
  have hden_x : HasDerivAt (fun y ↦ burgersPhiLift t y ^ 2) (2 * φ * φx) x :=
    hasDerivAt_eq ((hasDerivAt_bPhi_x t x).pow 2) (fun _ ↦ by simp only [Pi.pow_apply]) (by ring)
  have hdxx : HasDerivAt ux ((((-2 * burgersNu * φxxx) * φ + (-2 * burgersNu * φxx) * φx -
      ((-2 * burgersNu * φxx) * φx + (-2 * burgersNu * φx) * φxx)) * φ ^ 2 -
      ((-2 * burgersNu * φxx) * φ - (-2 * burgersNu * φx) * φx) * (2 * φ * φx)) /
      (φ ^ 2) ^ 2) x := hasDerivAt_eq (hnum_x.div hden_x (pow_ne_zero 2 (hphi_ne x)))
    (fun y ↦ by simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, ux]) rfl
  rw [hdt.deriv, periodicDeriv_coe, hux_eq, periodicIteratedDeriv_coe, iteratedDeriv_succ',
    iteratedDeriv_one, hux_eq, hdxx.deriv, burgersExactSolution_coe, hch, id_eq, hheat]
  dsimp only [ux, φ, φt, φx, φxx, φxxx]; field_simp [hphi_ne x]; ring

/-! ### 3. Space-Time $C^\infty$ Regularity and `SolutionBochnerRegularity` -/

private noncomputable def burgersOpenSet : Set (ℝ × ℝ) := Set.Ioi (-1 : ℝ) ×ˢ Set.univ
private theorem isOpen_burgersOpenSet : IsOpen burgersOpenSet := isOpen_Ioi.prod isOpen_univ

private theorem contDiffOn_burgersExactLift :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ burgersExactLift p.1 p.2) burgersOpenSet := by
  have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 4 * burgersNu * burgersA * Real.pi *
      Real.exp (-4 * Real.pi ^ 2 * burgersNu * p.1) * Real.sin (2 * Real.pi * p.2)) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ burgersPhiLift p.1 p.2) :=
    contDiff_const.add ((contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_fst))).mul (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_snd)))
  exact hnum.contDiffOn.div hden.contDiffOn fun p hp ↦
    by linarith [burgersPhiLift_ge_of_neg_one_le (le_of_lt (mem_Ioi.mp hp.1)) p.2]

private noncomputable def spaceDt (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ G p (1, 0)
private noncomputable def spaceDx (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ G p (0, 1)

private theorem contDiffOn_fderiv_dir {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G burgersOpenSet)
    (v : ℝ × ℝ) : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ G p v) burgersOpenSet := fun p hp ↦
  ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p
    (((hG p hp).contDiffAt (isOpen_burgersOpenSet.mem_nhds hp)).fderiv_right (by simp))
  ).contDiffWithinAt

private theorem spaceDx_iter_contDiffOn (k : ℕ) {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G burgersOpenSet) : ContDiffOn ℝ ∞ (spaceDx^[k] G) burgersOpenSet := by
  induction k with
  | zero => simpa using hG
  | succ j ih => rw [Function.iterate_succ_apply']; exact contDiffOn_fderiv_dir ih (0, 1)

private theorem spaceDx_spaceDt_comm {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G burgersOpenSet)
    {p : ℝ × ℝ} (hp : p ∈ burgersOpenSet) : spaceDx (spaceDt G) p = spaceDt (spaceDx G) p := by
  have hAt := (hG p hp).contDiffAt (isOpen_burgersOpenSet.mem_nhds hp)
  have hf := (hAt.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hdir : ∀ v : ℝ × ℝ, fderiv ℝ (fun q ↦ fderiv ℝ G q v) p =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) p) := fun v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  change fderiv ℝ (spaceDt G) p (0, 1) = fderiv ℝ (spaceDx G) p (1, 0)
  rw [show fderiv ℝ (spaceDt G) p = _ from hdir (1, 0),
    show fderiv ℝ (spaceDx G) p = _ from hdir (0, 1)]
  simpa using (hAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

private theorem spaceDx_iter_spaceDt_comm (k : ℕ) {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G burgersOpenSet) {p : ℝ × ℝ} (hp : p ∈ burgersOpenSet) :
    spaceDx^[k] (spaceDt G) p = spaceDt (spaceDx^[k] G) p := by
  induction k generalizing p with
  | zero => rfl
  | succ j ih =>
      have hev : spaceDx^[j] (spaceDt G) =ᶠ[𝓝 p] spaceDt (spaceDx^[j] G) := by
        filter_upwards [isOpen_burgersOpenSet.mem_nhds hp] with q hq; exact ih hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change fderiv ℝ (spaceDx^[j] (spaceDt G)) p (0, 1) = spaceDt (spaceDx (spaceDx^[j] G)) p
      rw [hev.fderiv_eq]; exact spaceDx_spaceDt_comm (spaceDx_iter_contDiffOn j hG) hp

private theorem hasDerivAt_spaceDir {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G burgersOpenSet)
    {t x : ℝ} (ht : -1 < t) :
    HasDerivAt (fun τ ↦ G (τ, x)) (spaceDt G (t, x)) t ∧
      HasDerivAt (fun y ↦ G (t, y)) (spaceDx G (t, x)) x :=
  have hdiff := (hG _ ⟨mem_Ioi.mpr ht, trivial⟩).contDiffAt
    (isOpen_burgersOpenSet.mem_nhds ⟨mem_Ioi.mpr ht, trivial⟩) |>.differentiableAt (by simp)
  ⟨hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)),
    hdiff.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))⟩

private theorem iteratedDeriv_eq_spaceDx_iter (k : ℕ) {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G burgersOpenSet) {t x : ℝ} (ht : -1 < t) :
    iteratedDeriv k (fun y ↦ G (t, y)) x = spaceDx^[k] G (t, x) := by
  induction k generalizing x with
  | zero => simp
  | succ j ih =>
      rw [iteratedDeriv_succ, Function.iterate_succ_apply',
        show iteratedDeriv j (fun y ↦ G (t, y)) = fun y ↦ spaceDx^[j] G (t, y) from
          funext fun y ↦ ih (x := y)]
      exact (hasDerivAt_spaceDir (spaceDx_iter_contDiffOn j hG) ht).2.deriv

private theorem contDiff_iteratedDeriv_one {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ((1 : ℕ) : ℕ∞ω) (iteratedDeriv m f) := by
  have hf1 : ContDiff ℝ ((1 + m : ℕ) : ℕ∞ω) f := hf.of_le (by simp)
  rw [contDiff_nat_iff_iteratedDeriv] at hf1 ⊢
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simpa [iteratedDeriv_eq_iterate, Function.iterate_add_apply] using hf1.1 (i + m) (by omega)
  · simpa [iteratedDeriv_eq_iterate, Function.iterate_add_apply] using hf1.2 (i + m) (by omega)

private theorem memPeriodicHs_of_contDiff_periodic {m : ℕ} {v : UnitAddCircle → ℝ}
    (hv : ContDiff ℝ ∞ (periodicLift v)) : MemPeriodicHs m v := by
  cases m with
  | zero =>
    exact (memPeriodicHs_zero_iff v).mpr
      (memLp_two_unitAddCircle_of_continuous (continuous_of_periodicLift hv.continuous))
  | succ r =>
    exact (memPeriodicHs_succ_iff r v).mpr ⟨hv.of_le (by simp),
      fun _ _ _ ↦ (by simpa using contDiff_iteratedDeriv_one hv : ContDiff ℝ 1 _).contDiffOn
        |>.absolutelyContinuousOnInterval,
      memLp_two_unitAddCircle_of_continuous
        (continuous_periodicIteratedDeriv_of_contDiff le_rfl (hv.of_le (by simp)))⟩

/-- All-order Bochner regularity `SolutionBochnerRegularity burgersT s q burgersExactSolution`
for arbitrary $s, q \in \mathbb{N}$. -/
theorem solutionBochnerRegularity_burgers (s q : ℕ) :
    SolutionBochnerRegularity burgersT s q burgersExactSolution := by
  let F : ℝ × ℝ → ℝ := fun p ↦ burgersExactLift p.1 p.2
  have hF := contDiffOn_burgersExactLift
  have hFt : ContDiffOn ℝ ∞ (spaceDt F) burgersOpenSet := contDiffOn_fderiv_dir hF (1, 0)
  have hF_per : ∀ t x : ℝ, F (t, x + 1) = F (t, x) := fun t x ↦ periodic_burgersExactLift t x
  have hFt_per : ∀ {t : ℝ}, -1 < t → ∀ x : ℝ, spaceDt F (t, x + 1) = spaceDt F (t, x) :=
    fun {t} ht x ↦ by
      have h1 : deriv (fun τ ↦ F (τ, x + 1)) t = deriv (fun τ ↦ F (τ, x)) t := by
        congr 1; ext τ; exact hF_per τ x
      rw [← (hasDerivAt_spaceDir hF ht).1.deriv, h1, (hasDerivAt_spaceDir hF ht).1.deriv]
  have hut_lift : ∀ {t : ℝ}, -1 < t →
      periodicLift (fun y ↦ deriv (fun τ ↦ burgersExactSolution τ y) t) =
        fun x ↦ spaceDt F (t, x) := fun {t} ht ↦ by
    ext x; have hfun : (fun τ ↦ burgersExactSolution τ (x : UnitAddCircle)) = fun τ ↦ F (τ, x) :=
      funext fun τ ↦ burgersExactSolution_coe τ x
    rw [periodicLift_apply, hfun, (hasDerivAt_spaceDir hF ht).1.deriv]
  have hmem_slice : ∀ t ∈ Icc 0 burgersT,
      MemPeriodicHs (s + 4) (burgersExactSolution t) ∧ MemPeriodicHs q (burgersExactSolution t) ∧
      MemPeriodicHs (s + 2) (fun x ↦ deriv (fun τ ↦ burgersExactSolution τ x) t) := fun t ht ↦ by
    have ht1 : -1 < t := by linarith [ht.1]
    have hinj : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (t, x)) Set.univ :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hcd_u : ContDiff ℝ ∞ (periodicLift (burgersExactSolution t)) := by
      rw [periodicLift_burgersExactSolution]
      exact contDiffOn_univ.mp (hF.comp hinj fun x _ ↦ ⟨mem_Ioi.mpr ht1, trivial⟩)
    have hcd_ut : ContDiff ℝ ∞
        (periodicLift (fun x ↦ deriv (fun τ ↦ burgersExactSolution τ x) t)) := by
      rw [hut_lift ht1]
      exact contDiffOn_univ.mp (hFt.comp hinj fun x _ ↦ ⟨mem_Ioi.mpr ht1, trivial⟩)
    exact ⟨memPeriodicHs_of_contDiff_periodic hcd_u, memPeriodicHs_of_contDiff_periodic hcd_u,
      memPeriodicHs_of_contDiff_periodic hcd_ut⟩
  have hsubU : Icc 0 burgersT ×ˢ (Set.univ : Set ℝ) ⊆ burgersOpenSet :=
    fun p hp ↦ ⟨mem_Ioi.mpr (by linarith [hp.1.1]), trivial⟩
  have hcomm : ∀ k ≤ s + 2,
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (periodicLift (burgersExactSolution p.1)) p.2)
        (Icc 0 burgersT ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k
        (periodicLift (fun y ↦ deriv (fun τ ↦ burgersExactSolution τ y) p.1)) p.2)
        (Icc 0 burgersT ×ˢ Set.univ) ∧
      ∀ t ∈ Icc 0 burgersT, ∀ x : ℝ,
        HasDerivAt (fun τ ↦ iteratedDeriv k (periodicLift (burgersExactSolution τ)) x)
          (iteratedDeriv k (periodicLift (fun y ↦ deriv (fun τ ↦ burgersExactSolution τ y) t)) x)
          t := fun k _ ↦ by
    refine ⟨((spaceDx_iter_contDiffOn k hF).continuousOn.mono hsubU).congr fun p hp ↦ ?_,
      ((spaceDx_iter_contDiffOn k hFt).continuousOn.mono hsubU).congr fun p hp ↦ ?_,
      fun t ht x ↦ ?_⟩
    · rw [periodicLift_burgersExactSolution]
      exact iteratedDeriv_eq_spaceDx_iter k hF (by linarith [hp.1.1])
    · have ht1 : -1 < p.1 := by linarith [hp.1.1]
      rw [hut_lift ht1]; exact iteratedDeriv_eq_spaceDx_iter k hFt ht1
    · have ht1 : -1 < t := by linarith [ht.1]
      rw [hut_lift ht1, iteratedDeriv_eq_spaceDx_iter k hFt ht1,
        spaceDx_iter_spaceDt_comm k hF ⟨mem_Ioi.mpr ht1, trivial⟩]
      refine (hasDerivAt_spaceDir (spaceDx_iter_contDiffOn k hF) ht1).1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with τ hτ
      rw [periodicLift_burgersExactSolution]; exact iteratedDeriv_eq_spaceDx_iter k hF hτ
  have hbound_fam : ∀ (G : ℝ × ℝ → ℝ), ContDiffOn ℝ ∞ G burgersOpenSet →
      (∀ {t : ℝ}, -1 < t → ∀ x : ℝ, G (t, x + 1) = G (t, x)) →
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 burgersT, ∀ x : ℝ, |spaceDx^[k] G (t, x)| ≤ C := by
    intro G hG hGper k
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((spaceDx_iter_contDiffOn k hG).continuousOn.mono
        (fun p hp ↦ ⟨mem_Ioi.mpr (by linarith [hp.1.1]), trivial⟩) :
        ContinuousOn (spaceDx^[k] G) (Icc 0 burgersT ×ˢ Icc (0 : ℝ) 1))
    refine ⟨max C 0, le_max_right _ _, fun t ht x ↦ ?_⟩
    have ht1 : -1 < t := by linarith [ht.1]
    have hper_k : Function.Periodic (fun y ↦ spaceDx^[k] G (t, y)) 1 := by
      rw [show (fun y ↦ spaceDx^[k] G (t, y)) = iteratedDeriv k (fun y ↦ G (t, y)) from
        funext fun y ↦ (iteratedDeriv_eq_spaceDx_iter k hG ht1).symm]
      exact Function.Periodic.iteratedDeriv (fun y ↦ hGper ht1 y) k
    have hfr := hper_k.int_mul ⌊x⌋ (Int.fract x); rw [mul_one, Int.fract_add_floor] at hfr
    have hc := hC (t, Int.fract x) ⟨ht, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    rw [hfr]; exact le_trans (by simpa [Real.norm_eq_abs] using hc) (le_max_left C 0)
  choose Cu hCu0 hCu using fun k ↦ hbound_fam F hF (fun {t} _ x ↦ hF_per t x) k
  choose Cut hCut0 hCut using fun k ↦ hbound_fam (spaceDt F) hFt hFt_per k
  let rmax : ℕ := max (s + 4) q
  let M : ℝ := Real.sqrt (∑ k ∈ Finset.range (rmax + 1), (Cu k + Cut k) ^ 2)
  rw [solutionBochnerRegularity_iff]
  refine ⟨hmem_slice, hcomm, M, Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have ht1 : -1 < t := by linarith [ht.1]
  have hsem_le : ∀ {G : ℝ × ℝ → ℝ} {v : UnitAddCircle → ℝ}, ContDiffOn ℝ ∞ G burgersOpenSet →
      periodicLift v = (fun x ↦ G (t, x)) →
      (∀ k : ℕ, ∀ x : ℝ, |spaceDx^[k] G (t, x)| ≤ Cu k + Cut k) →
      ∀ k : ℕ, sobolevSeminormT k 2 v ≤ Cu k + Cut k := fun hG hvlift hbd k ↦ by
    have hc : Continuous (periodicIteratedDeriv k _) := continuous_of_periodicLift <| by
      rw [periodicLift_periodicIteratedDeriv, hvlift]
      exact ((spaceDx_iter_contDiffOn k hG).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨mem_Ioi.mpr ht1, trivial⟩).congr
        fun x ↦ (iteratedDeriv_eq_spaceDx_iter k hG ht1).symm
    refine (sobolevSeminormT_def k 2 _).symm ▸ (lpNormT_two_le_lpNormT_top _
      (memLp_top_unitAddCircle_of_continuous hc)).trans (lpNormT_top_le_of_forall_le
        (add_nonneg (hCu0 k) (hCut0 k)) fun z ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [periodicIteratedDeriv_coe, hvlift, iteratedDeriv_eq_spaceDx_iter k hG ht1]; exact hbd k x
  have hnorm_le : ∀ {r : ℕ} {v : UnitAddCircle → ℝ}, r ≤ rmax →
      (∀ k ≤ r, sobolevSeminormT k 2 v ≤ Cu k + Cut k) → sobolevNormT r v ≤ M := fun hr hv ↦ by
    rw [sobolevNormT_def]; refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun k hk ↦
      pow_le_pow_left₀ (sobolevSeminormT_nonneg k 2 _) (hv k (Finset.mem_range_succ_iff.mp hk))
        2).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ sq_nonneg _))
  have hsu : ∀ k : ℕ, sobolevSeminormT k 2 (burgersExactSolution t) ≤ Cu k + Cut k := hsem_le hF
    (periodicLift_burgersExactSolution t) fun k x ↦ (hCu k t ht x).trans (le_add_of_nonneg_right
      (hCut0 k))
  have hsut : ∀ k : ℕ, sobolevSeminormT k 2 (fun x ↦ deriv (fun τ ↦ burgersExactSolution τ x) t) ≤
      Cu k + Cut k := hsem_le hFt (hut_lift ht1) fun k x ↦ (hCut k t ht x).trans
        (le_add_of_nonneg_left (hCu0 k))
  exact ⟨hnorm_le (le_max_left _ _) fun k _ ↦ hsu k,
    hnorm_le (le_max_right _ _) fun k _ ↦ hsu k, hnorm_le (by omega) fun k _ ↦ hsut k⟩

/-! ### 4. Smooth Compactly Supported Flux Cutoff and Mesh-Step Scaling -/

/-- Smooth compactly supported flux cutoff agreeing with `id` on $[-B, B]$ and vanishing outside
$[-(B + 1), B + 1]$. -/
noncomputable def burgersFlux (B : ℝ) (ξ : ℝ) : ℝ :=
  ξ * Real.smoothTransition (B + 1 - ξ) * Real.smoothTransition (B + 1 + ξ)

/-- Unfolding identity for `burgersFlux`. -/
theorem burgersFlux_def (B ξ : ℝ) : burgersFlux B ξ =
    ξ * Real.smoothTransition (B + 1 - ξ) * Real.smoothTransition (B + 1 + ξ) := by rfl

/-- `burgersFlux B` agrees with the identity on $[-B, B]$. -/
theorem burgersFlux_eq_self_of_abs_le {B ξ : ℝ} (hξ : |ξ| ≤ B) : burgersFlux B ξ = ξ := by
  rw [burgersFlux_def, Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp hξ).2]),
    Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp hξ).1]), mul_one, mul_one]

/-- `burgersFlux B` vanishes outside $(-(B + 1), B + 1)$. -/
theorem burgersFlux_eq_zero_of_le_abs {B ξ : ℝ} (hξ : B + 1 ≤ |ξ|) : burgersFlux B ξ = 0 := by
  rw [burgersFlux_def]
  rcases le_abs.mp hξ with hpos | hneg
  · rw [Real.smoothTransition.zero_of_nonpos (show B + 1 - ξ ≤ 0 by linarith), mul_zero, zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show B + 1 + ξ ≤ 0 by linarith), mul_zero]

/-- `burgersFlux B` is $C^\infty$ on $\mathbb{R}$ for every cutoff radius $B$. -/
theorem contDiff_burgersFlux (B : ℝ) : ContDiff ℝ ∞ (burgersFlux B) :=
  (contDiff_id.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub contDiff_id))).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.add contDiff_id))

/-- `burgersFlux B` belongs to $W^{r,\infty}(\mathbb{R})$ for every $B \in \mathbb{R}$,
$r \in \mathbb{N}$. -/
theorem memWInftyR_burgersFlux (B : ℝ) (r : ℕ) : MemWInftyR r (burgersFlux B) := by
  have hcd := contDiff_burgersFlux B
  have hmem : ∀ k : ℕ, MemLp (iteratedDeriv k (burgersFlux B)) ∞ (volume : Measure ℝ) := fun k ↦ by
    let R : ℝ := max (B + 1) 0
    have hcont := hcd.continuous_iteratedDeriv k (by simp)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-R) R) hcont.continuousOn
    refine memLp_top_of_bound hcont.aestronglyMeasurable (max C 0) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases hmemI : ξ ∈ Icc (-R) R
    · exact le_trans (by simpa [Real.norm_eq_abs] using hC ξ hmemI) (le_max_left _ _)
    · have hgt : R < |ξ| := by
        rcases not_and_or.mp ((mem_Icc).not.mp hmemI) with hlt | hgt <;> push Not at *
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs ξ)
        · exact lt_of_lt_of_le hgt (le_abs_self ξ)
      have hev : burgersFlux B =ᶠ[𝓝 ξ] 0 := by
        filter_upwards [Metric.ball_mem_nhds ξ (sub_pos.mpr hgt)] with η hη
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hη
        exact burgersFlux_eq_zero_of_le_abs
          (by have := abs_sub_abs_le_abs_sub ξ η; linarith [le_max_left (B + 1) 0])
      simp [hev.iteratedDeriv_eq k]
  cases r with
  | zero => exact (memWInftyR_zero_iff _).mpr (hmem 0)
  | succ m => exact (memWInftyR_succ_iff m (burgersFlux B)).mpr ⟨hcd.of_le (by simp),
      fun _ _ _ ↦ (by simpa using contDiff_iteratedDeriv_one hcd : ContDiff ℝ 1 _).contDiffOn
        |>.absolutelyContinuousOnInterval, fun k _ ↦ hmem k⟩

/-- The Cole–Hopf solution `burgersExactSolution` solves the diffusive conservation law with the
cutoff flux `burgersFlux B` whenever $1 \le B$. -/
theorem isDiffusiveConservationSolution_burgersFlux {B : ℝ} (hB : 1 ≤ B) :
    IsDiffusiveConservationSolution burgersNu (burgersFlux B) burgersT (burgersExactSolution 0)
      burgersExactSolution := by
  have hsol := isDiffusiveConservationSolution_burgers
  rw [isDiffusiveConservationSolution_iff] at hsol ⊢; refine ⟨hsol.1, fun t ht x ↦ ?_⟩
  have hflux : burgersFlux B (burgersExactSolution t x) = burgersExactSolution t x :=
    burgersFlux_eq_self_of_abs_le
      ((abs_burgersExactSolution_lt_one_fourth ht.1 x).le.trans (by linarith))
  simpa [hflux] using hsol.2 t ht x

/-- Section 4 mesh-step compatibility (`\label{hyp:delta}` and $O(h^s)$ convergence rate). -/
theorem burgers_hyp_delta {s q : ℕ} (hs : 2 ≤ s) (hq : q = 2 * s) {h : ℝ}
    (hh : h ∈ Ioo 0 (1 / 10)) :
    let dt := (10 * h) ^ s
    dt ∈ Ioo 0 1 ∧ h ^ (2 * s) / dt ≤ (1 / 10) ^ s ∧
      h ^ (2 * (q - s)) / dt ^ (1 + 1 / 2 : ℝ) ≤ 1 ∧ dt + h ^ q / dt ≤ 2 * (10 * h) ^ s := by
  intro dt; have hh0 := hh.1; have hh1 := hh.2
  have hdt_pos : 0 < dt := pow_pos (by linarith) s
  have hdiv_eq : h ^ (2 * s) / dt = (h / 10) ^ s := by
    dsimp only [dt]; rw [two_mul, pow_add, mul_pow, div_pow]; field_simp [pow_ne_zero s hh0.ne']
  have hdiv_le : h ^ (2 * s) / dt ≤ (1 / 10) ^ s :=
    hdiv_eq ▸ pow_le_pow_left₀ (by positivity) (by linarith) s
  have hratio2 : h ^ (2 * (q - s)) / dt ^ (1 + 1 / 2 : ℝ) ≤ 1 := by
    rw [show 2 * (q - s) = 2 * s by omega, div_le_one (Real.rpow_pos_of_pos hdt_pos _),
      Real.rpow_add hdt_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    refine le_of_sq_le_sq ?_ (mul_nonneg hdt_pos.le (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt hdt_pos.le, show (h ^ (2 * s)) ^ 2 = h ^ s * h ^ (3 * s) by
        rw [← pow_mul, ← pow_add, show s + 3 * s = 2 * s * 2 by omega],
      show dt ^ 2 * dt = 10 ^ (3 * s) * h ^ (3 * s) by
        dsimp only [dt]; rw [← pow_succ, ← pow_mul, mul_pow, show s * (2 + 1) = 3 * s by omega]]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hh0.le (by linarith)) (by positivity)).trans <|
      (one_mul _).trans_le (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  have hrate : dt + h ^ q / dt ≤ 2 * (10 * h) ^ s := by
    have h_le : h ^ q / dt ≤ (10 * h) ^ s := by
      rw [hq, hdiv_eq]; exact pow_le_pow_left₀ (by positivity) (by linarith) s
    dsimp only [dt] at *; linarith
  exact ⟨⟨hdt_pos, pow_lt_one₀ (by linarith) (by linarith) (by omega)⟩, hdiv_le, hratio2, hrate⟩

end Papers.arxiv_2508_03455
