module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2508_17323.WignerGradient

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_2508_17323.SingleNeuron

/-!
# Explicit Low-Degree Wigner Gradients, North-Pole Sharpness, and Polar Errata

Formalizes the explicit low-degree coordinate gradients, north-pole $\Theta(\ell)$ sharpness, and
polar-coordinate derivative counterexamples from Section 4.4 of `arXiv:2508.17323v1`
(*Is the Frequency Principle always valid?* by Qijia Zhai):
1. **Explicit low-degree derivatives and $\Theta(\ell)$ north-pole sharpness**: closed-form
   gradients at $\ell = 0, 1, 2$ (`fderiv_wignerZonal_zero`, `fderiv_wignerZonal_one_zero`,
   `fderiv_wignerZonal_two_zero`) and $\nabla_w D_{1, 0}^{(\ell)}(e_3)(e_1) =
   -\sqrt{\ell(\ell + 1)} / 2$ for $\ell \ge 1$ (`fderiv_wignerZonal_one_northPole`,
   `norm_fderiv_wignerZonal_one_northPole`).
2. **Section 4.4 polar-coordinate gradient errata**: counterexamples refuting line 1515's
   third coordinate of $\partial \tau / \partial w_i$ (`polarAngle_third_coord_erratum`),
   lines 1518–1524's $\|w_i\|$-independent $\partial \phi / \partial w_i$
   (`azimuthAngle_scaling_erratum`), and line 1579's extra factor of $2\pi$ in `\eqref{Gelljexact}`
   (`Gelljexact_extra_two_pi_erratum`, `trainedRotationCoeff_ne_Gelljexact_extra_two_pi`).

All proofs rely only on standard Lean axioms.

## Source correspondence

* Section 4.4 (`sphereharmoic0331.tex`, lines 1477–1598): Euclidean gradient of
  $c_\ell D_{j, 0}^{(\ell)}(R_{w_i})$ (`\eqref{gradiectclidlrw}`, `\eqref{Gelljexact}`) and
  polar-coordinate derivatives $\partial \tau / \partial w_i$, $\partial \phi / \partial w_i$.

## Formalization notes

* Line 1515 writes $+\sin\tau / (\|w_i\|^2 \sqrt{1 - \cos^2\tau / \|w_i\|^2})$ for
  $\partial \tau / \partial z_i$; at $w = (1, 0, 0)$ this evaluates to $+1$, whereas the true
  derivative of $\arccos(z / \|w\|)$ along $e_3$ is $-1$ (`polarAngle_third_coord_erratum`).
* Lines 1518–1524 omit the factor $1 / \|w_i\|$ in $\partial \phi / \partial w_i$; scaling
  $w \mapsto 2w$ halves the true derivative of $\arctan(y / x)$ (`azimuthAngle_scaling_erratum`).
* Line 1579 inserts an extra factor of $2\pi$ outside the sum compared with `\eqref{Gellj}` at
  line 1468 (`Gelljexact_extra_two_pi_erratum`,
  `trainedRotationCoeff_ne_Gelljexact_extra_two_pi`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open MeasureTheory
open scoped Real Topology RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma hasDerivAt_comp_fderiv_sp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : ℝ → E} {x : E} {g' : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g g' t) (hgx : g t = x) :
    HasDerivAt (fun s ↦ f (g s)) (fderiv ℝ f x g') t := by
  have hfd : HasFDerivAt f (fderiv ℝ f x) (g t) := by rw [hgx]; exact hf.hasFDerivAt
  exact hfd.comp_hasDerivAt t hg

private lemma hasDerivAt_line_sp (w v : E3) : HasDerivAt (fun s : ℝ ↦ w + s • v) v 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) w).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)

private lemma hasDerivAt_norm_line_sp {w : E3} (hw : w ≠ 0) (v : E3) :
    HasDerivAt (fun s : ℝ ↦ ‖w + s • v‖) (inner ℝ (‖w‖⁻¹ • w) v) 0 := by
  have hu := hasDerivAt_line_sp w v
  have hsq : HasDerivAt (fun s : ℝ ↦ inner ℝ (w + s • v) (w + s • v)) (2 * inner ℝ w v) 0 := by
    simpa [real_inner_comm, two_mul] using HasDerivAt.inner ℝ hu hu
  have hpos : 0 < inner ℝ (w + (0 : ℝ) • v) (w + (0 : ℝ) • v) := by
    simpa using real_inner_self_pos.mpr hw
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (inner ℝ (w + s • v) (w + s • v)))
      (1 / (2 * Real.sqrt (inner ℝ (w + (0 : ℝ) • v) (w + (0 : ℝ) • v))) *
        (2 * inner ℝ w v)) 0 :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp (0 : ℝ) hsq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine (hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)])).congr_deriv ?_
  have hsqrt_w : Real.sqrt (inner ℝ (w + (0 : ℝ) • v) (w + (0 : ℝ) • v)) = ‖w‖ := by
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [hsqrt_w, real_inner_smul_left]; field_simp [hwn]

private lemma derivative_legendre_eval_one_sp (ℓ : ℕ) :
    (Polynomial.derivative (Polynomial.legendre ℓ)).eval 1 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by
  have hode := congrArg (Polynomial.eval (1 : ℝ)) (Polynomial.legendre_ode ℓ)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
    Polynomial.legendre_eval_one, one_pow, sub_self, zero_mul, zero_sub, mul_one] at hode
  linarith

/-! ### 1. Explicit Low-Degree Gradients and North-Pole $\Theta(\ell)$ Sharpness -/

/-- Exact vanishing of the degree-$0$ spatial gradient $\nabla_w D_{j, 0}^{(0)}(w) = 0$ for all
$w \neq 0$ and $j \in \mathbb{Z}$. -/
theorem fderiv_wignerZonal_zero (j : ℤ) {w : E3} (hw : w ≠ 0) :
    fderiv ℝ (wignerZonal 0 j) w = 0 := by
  ext v
  have hnorm : ‖fderiv ℝ (wignerZonal 0 j) w v‖ ≤ 0 := by
    simpa using norm_fderiv_wignerZonal_le 0 j hw v
  simpa using norm_le_zero_iff.mp hnorm

private lemma wignerZonal_zero_right_eq (ℓ : ℕ) {w : E3} (hw : w ≠ 0) :
    wignerZonal ℓ 0 w = (((Polynomial.legendre ℓ).eval (w 2 / ‖w‖) : ℝ) : ℂ) := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let uS : S2 := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm])⟩
  rw [wignerZonal_of_ne_zero ℓ 0 hw]
  have hsub : (⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm])⟩ : S2) = uS := rfl
  rw [hsub, sphereHarmonic3D_zero_right, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  have hscale : Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) *
      Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    field_simp [(by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0), (by positivity : (4 * π : ℝ) ≠ 0)]
    exact Real.sqrt_one
  have hin : inner ℝ northPole (uS : E3) = w 2 / ‖w‖ := by
    change inner ℝ northPole (‖w‖⁻¹ • w) = w 2 / ‖w‖
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [PiLp.smul_apply, div_eq_inv_mul]
  rw [← mul_assoc, hscale, one_mul, hin]

/-- Explicit coordinate formula $D_{0, 0}^{(1)}(w) = w_2 / \|w\|$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem wignerZonal_one_zero {w : E3} (hw : w ≠ 0) :
    wignerZonal 1 0 w = ((w 2 / ‖w‖ : ℝ) : ℂ) := by
  rw [wignerZonal_zero_right_eq 1 hw, Polynomial.legendre_one, Polynomial.eval_X]

private lemma hasDerivAt_coord2_div_norm {w : E3} (hw : w ≠ 0) (v : E3) :
    HasDerivAt (fun s : ℝ ↦ (w + s • v) 2 / ‖w + s • v‖)
      ((v 2 - (w 2 / ‖w‖) * inner ℝ (‖w‖⁻¹ • w) v) / ‖w‖) 0 := by
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hnum : HasDerivAt (fun s : ℝ ↦ (w + s • v) 2) (v 2) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ w 2 + s * v 2) (v 2) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (w 2)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v 2))
    exact hline.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [PiLp.add_apply, PiLp.smul_apply])
  refine (hnum.fun_div (hasDerivAt_norm_line_sp hw v) (by simpa using hwn)).congr_deriv ?_
  simp only [zero_smul, add_zero]; field_simp [hwn]

/-- Explicit Fréchet derivative of $D_{0, 0}^{(1)}(w) = w_2 / \|w\|$ away from the origin. -/
theorem fderiv_wignerZonal_one_zero {w : E3} (hw : w ≠ 0) (v : E3) :
    fderiv ℝ (wignerZonal 1 0) w v =
      (((v 2 - (w 2 / ‖w‖) * inner ℝ (‖w‖⁻¹ • w) v) / ‖w‖ : ℝ) : ℂ) := by
  have hu_mem : (fun s : ℝ ↦ w + s • v) ⁻¹' {x : E3 | x ≠ 0} ∈ nhds (0 : ℝ) :=
    (isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
      (by simpa using hw)
  have hcomp := hasDerivAt_comp_fderiv_sp (differentiableAt_wignerZonal 1 0 hw)
    (hasDerivAt_line_sp w v) (by simp)
  have hrhs : HasDerivAt (fun s : ℝ ↦ wignerZonal 1 0 (w + s • v))
      (((v 2 - (w 2 / ‖w‖) * inner ℝ (‖w‖⁻¹ • w) v) / ‖w‖ : ℝ) : ℂ) 0 :=
    (hasDerivAt_coord2_div_norm hw v).ofReal_comp.congr_of_eventuallyEq
      (Filter.eventually_of_mem hu_mem fun _ hs ↦ wignerZonal_one_zero hs)
  exact HasDerivAt.unique hcomp hrhs

/-- Explicit coordinate formula $D_{0, 0}^{(2)}(w) = \frac{1}{2}(3 (w_2 / \|w\|)^2 - 1)$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem wignerZonal_two_zero {w : E3} (hw : w ≠ 0) :
    wignerZonal 2 0 w = (((3 * (w 2 / ‖w‖) ^ 2 - 1) / 2 : ℝ) : ℂ) := by
  rw [wignerZonal_zero_right_eq 2 hw, Polynomial.legendre_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  congr 1; ring

/-- Explicit Fréchet derivative of $D_{0, 0}^{(2)}(w) = \frac{1}{2}(3(w_2 / \|w\|)^2 - 1)$ away
from the origin. -/
theorem fderiv_wignerZonal_two_zero {w : E3} (hw : w ≠ 0) (v : E3) :
    fderiv ℝ (wignerZonal 2 0) w v =
      ((3 * (w 2 / ‖w‖) *
        ((v 2 - (w 2 / ‖w‖) * inner ℝ (‖w‖⁻¹ • w) v) / ‖w‖) : ℝ) : ℂ) := by
  have hu_mem : (fun s : ℝ ↦ w + s • v) ⁻¹' {x : E3 | x ≠ 0} ∈ nhds (0 : ℝ) :=
    (isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
      (by simpa using hw)
  have hcomp := hasDerivAt_comp_fderiv_sp (differentiableAt_wignerZonal 2 0 hw)
    (hasDerivAt_line_sp w v) (by simp)
  have hpoly : HasDerivAt (fun s : ℝ ↦ (3 * ((w + s • v) 2 / ‖w + s • v‖) ^ 2 - 1) / 2)
      (3 * (w 2 / ‖w‖) * ((v 2 - (w 2 / ‖w‖) * inner ℝ (‖w‖⁻¹ • w) v) / ‖w‖)) 0 := by
    refine (((((hasDerivAt_coord2_div_norm hw v).pow 2).const_mul (3 : ℝ)).sub_const
      (1 : ℝ)).div_const (2 : ℝ)).congr_deriv ?_
    simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hrhs : HasDerivAt (fun s : ℝ ↦ wignerZonal 2 0 (w + s • v))
      ((3 * (w 2 / ‖w‖) *
        ((v 2 - (w 2 / ‖w‖) * inner ℝ (‖w‖⁻¹ • w) v) / ‖w‖) : ℝ) : ℂ) 0 :=
    hpoly.ofReal_comp.congr_of_eventuallyEq
      (Filter.eventually_of_mem hu_mem fun _ hs ↦ wignerZonal_two_zero hs)
  exact HasDerivAt.unique hcomp hrhs

/-- Exact $j = 1$ north-pole derivative
$\nabla_w D_{1, 0}^{(\ell)}(e_3)(e_1) = -\sqrt{\ell(\ell + 1)} / 2$ for every $\ell \ge 1$. -/
theorem fderiv_wignerZonal_one_northPole {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    fderiv ℝ (wignerZonal ℓ 1) northPole (EuclideanSpace.single 0 1) =
      ((-Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / 2 : ℝ) : ℂ) := by
  let γ : ℝ → E3 := fun t ↦ (SphericalHarmonic.colatSpherePoint t 0 : E3)
  have hγ_coord : γ = fun t ↦ WithLp.toLp 2 ![Real.sin t, 0, Real.cos t] := by
    ext t i; fin_cases i <;> simp [γ]
  have hγ0 : γ 0 = northPole := by rw [hγ_coord]; ext i; fin_cases i <;> simp
  have hγ_deriv : HasDerivAt γ (EuclideanSpace.single 0 1) 0 := by
    have hpi : HasDerivAt (fun t : ℝ ↦ (fun i : Fin 3 ↦ ![Real.sin t, 0, Real.cos t] i))
        (fun i : Fin 3 ↦ ![1, 0, 0] i) 0 := by
      refine hasDerivAt_pi.2 fun i ↦ ?_
      fin_cases i
      · simpa using Real.hasDerivAt_sin 0
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa using Real.hasDerivAt_cos 0
    let hlin := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap
    refine ((hlin.hasFDerivAt.comp_hasDerivAt 0 hpi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by rw [hγ_coord]; rfl)).congr_deriv ?_
    ext i; fin_cases i <;> simp [hlin]
  have hlhs : HasDerivWithinAt (fun t : ℝ ↦ wignerZonal ℓ 1 (γ t))
      (fderiv ℝ (wignerZonal ℓ 1) northPole (EuclideanSpace.single 0 1)) (Set.Icc 0 π) 0 :=
    (hasDerivAt_comp_fderiv_sp (differentiableAt_wignerZonal ℓ 1 northPole_ne_zero)
      hγ_deriv hγ0).hasDerivWithinAt
  have hscale : Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) * SphericalHarmonic.normFactor ℓ 1 =
      (Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))⁻¹ := by
    have h0 : SphericalHarmonic.normFactor ℓ 0 =
        Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * SphericalHarmonic.normFactor ℓ 1 := by
      simpa using SphericalHarmonic.normFactor_ladder (n := ℓ) (m := 0) (by omega)
        (by exact_mod_cast (by omega : 0 < ℓ))
    rw [SphericalHarmonic.normFactor_zero_right] at h0
    have hsqrt_id : Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) *
        Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      field_simp [(by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0), (by positivity : (4 * π : ℝ) ≠ 0)]
      exact Real.sqrt_one
    have hpos_L : 0 < Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) :=
      Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast (by omega : 0 < ℓ)) (by positivity))
    have hmul := congrArg (fun x : ℝ ↦ Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) * x) h0
    rw [hsqrt_id] at hmul
    calc Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) * SphericalHarmonic.normFactor ℓ 1
        = (Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))⁻¹ *
            (Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) *
              (Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * SphericalHarmonic.normFactor ℓ 1)) := by
          rw [mul_left_comm (Real.sqrt _), ← mul_assoc, inv_mul_cancel₀ hpos_L.ne', one_mul]
      _ = (Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))⁻¹ := by rw [← hmul, mul_one]
  let c : ℝ := -(Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))⁻¹
  let F : ℝ → ℂ := fun t ↦
    ((c * (Real.sin t * (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos t)) : ℝ) :
      ℂ)
  have heqOn : Set.EqOn (fun t : ℝ ↦ wignerZonal ℓ 1 (γ t)) F (Set.Icc 0 π) := by
    intro t ht
    change wignerZonal ℓ 1 (SphericalHarmonic.colatSpherePoint t 0 : E3) = F t
    rw [wignerZonal_sphere, SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ 1 ht 0,
      SphericalHarmonic.sphericalHarmonic_def]
    simp only [Int.cast_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    have hal : Real.assocLegendre ℓ 1 (Real.cos t) =
        -Real.sin t * (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos t) := by
      have hnat := Real.assocLegendre_natCast ℓ 1 (Real.cos t)
      simp only [Nat.cast_one, pow_one, neg_one_mul, Function.iterate_one] at hnat
      rw [hnat, ← Real.sin_sq, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ht)]
    rw [hal, ← mul_assoc, hscale]
    dsimp only [c]; ring
  have hF_deriv : HasDerivAt F
      ((-Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / 2 : ℝ) : ℂ) 0 := by
    have hP : HasDerivAt
        (fun t : ℝ ↦ (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos t))
        ((Polynomial.derivative (Polynomial.derivative (Polynomial.legendre ℓ))).eval
          (Real.cos 0) * (-Real.sin 0)) 0 :=
      (((Polynomial.derivative (Polynomial.legendre ℓ)).hasDerivAt (Real.cos 0)).comp 0
        (Real.hasDerivAt_cos 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hsinP : HasDerivAt
        (fun t : ℝ ↦ Real.sin t *
          (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos t))
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) 0 := by
      refine ((Real.hasDerivAt_sin 0).fun_mul hP).congr_deriv ?_
      simp [derivative_legendre_eval_one_sp]
    have hc_deriv : HasDerivAt (fun t : ℝ ↦
        c * (Real.sin t * (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos t)))
        (-Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / 2) 0 := by
      refine (hsinP.const_mul c).congr_deriv ?_
      have hL_pos : 0 < (ℓ : ℝ) * ((ℓ : ℝ) + 1) :=
        mul_pos (by exact_mod_cast (by omega : 0 < ℓ)) (by positivity)
      have hsne : Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
      have hsq :
          Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) =
            (ℓ : ℝ) * ((ℓ : ℝ) + 1) :=
        Real.mul_self_sqrt hL_pos.le
      dsimp only [c]
      calc -(Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))⁻¹ * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2)
          = -(Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))⁻¹ *
              (Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) *
                Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / 2) := by rw [hsq]
        _ = -Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / 2 := by field_simp [hsne]
    exact hc_deriv.ofReal_comp
  have hrhs : HasDerivWithinAt (fun t : ℝ ↦ wignerZonal ℓ 1 (γ t))
      ((-Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / 2 : ℝ) : ℂ) (Set.Icc 0 π) 0 :=
    hF_deriv.hasDerivWithinAt.congr heqOn (heqOn ⟨le_rfl, Real.pi_pos.le⟩)
  exact (uniqueDiffOn_Icc Real.pi_pos 0 ⟨le_rfl, Real.pi_pos.le⟩).eq_deriv (Set.Icc 0 π)
    hlhs hrhs

/-- Exact norm $\|\nabla_w D_{1, 0}^{(\ell)}(e_3)(e_1)\| = \sqrt{\ell(\ell + 1)} / 2$ for
$\ell \ge 1$, demonstrating $\Theta(\ell)$ sharpness of the $O(\ell)$ gradient bound. -/
theorem norm_fderiv_wignerZonal_one_northPole {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ‖fderiv ℝ (wignerZonal ℓ 1) northPole (EuclideanSpace.single 0 1)‖ =
      Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / 2 := by
  rw [fderiv_wignerZonal_one_northPole hℓ, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-! ### 2. Section 4.4 Polar-Coordinate Gradient Errata -/

/-- Counterexample to the third coordinate of the printed polar-angle spatial gradient: at
$w = (1, 0, 0)$ ($\|w\| = 1$, $\tau = \pi / 2$), the true derivative of $\arccos(u_2 / \|u\|)$
along $e_3$ equals $-1$, whereas $+\sin\tau / (\|w\|^2 \sqrt{1 - \cos^2\tau / \|w\|^2})$ evaluates
to $+1 \ne -1$. -/
theorem polarAngle_third_coord_erratum :
    let w : E3 := EuclideanSpace.single 0 1
    let e2 : E3 := EuclideanSpace.single 2 1
    let τ : ℝ := π / 2
    let paperThird : ℝ := Real.sin τ / (‖w‖ ^ 2 * Real.sqrt (1 - Real.cos τ ^ 2 / ‖w‖ ^ 2))
    DifferentiableAt ℝ (fun u : E3 ↦ Real.arccos (u 2 / ‖u‖)) w ∧
      fderiv ℝ (fun u : E3 ↦ Real.arccos (u 2 / ‖u‖)) w e2 = -1 ∧
      paperThird = 1 ∧
      fderiv ℝ (fun u : E3 ↦ Real.arccos (u 2 / ‖u‖)) w e2 ≠ paperThird := by
  intro w e2 τ paperThird
  have hw_norm : ‖w‖ = 1 := by simp [w, PiLp.norm_single]
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hw_norm_ne : ‖w‖ ≠ 0 := by rw [hw_norm]; exact one_ne_zero
  have hw2 : w 2 = 0 := by simp [w]
  have hproj2 : DifferentiableAt ℝ (fun u : E3 ↦ u 2) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).differentiableAt.comp w
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearMap.differentiableAt
  have hdiv_d : DifferentiableAt ℝ (fun u : E3 ↦ u 2 / ‖u‖) w :=
    (hproj2.mul ((differentiableAt_id.norm ℝ hw_ne).inv hw_norm_ne)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ (div_eq_mul_inv (u 2) ‖u‖).symm)
  have harg_ne : w 2 / ‖w‖ ≠ -1 ∧ w 2 / ‖w‖ ≠ 1 := by
    rw [hw2, hw_norm, zero_div]; constructor <;> norm_num
  have hdiff : DifferentiableAt ℝ (fun u : E3 ↦ Real.arccos (u 2 / ‖u‖)) w := by
    have hcomp : DifferentiableAt ℝ (Real.arccos ∘ fun u : E3 ↦ u 2 / ‖u‖) w :=
      (Real.differentiableAt_arccos.mpr harg_ne).comp w hdiv_d
    exact hcomp
  have hnum_d : HasDerivAt (fun s : ℝ ↦ (w + s • e2) 2) 1 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (0 : ℝ) + s * 1) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const 1)
    exact h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [w, e2, PiLp.add_apply, PiLp.smul_apply])
  have hq_d : HasDerivAt (fun s : ℝ ↦ (w + s • e2) 2 / ‖w + s • e2‖) 1 0 := by
    refine (hnum_d.fun_div (hasDerivAt_norm_line_sp hw_ne e2)
      (by simpa using hw_norm_ne)).congr_deriv ?_
    simp [w, e2, hw_norm]
  have harc : HasDerivAt Real.arccos (-1) ((w + (0 : ℝ) • e2) 2 / ‖w + (0 : ℝ) • e2‖) := by
    simpa [hw2, hw_norm] using Real.hasDerivAt_arccos (x := 0) (by norm_num) (by norm_num)
  have hcomp_val : HasDerivAt (fun s : ℝ ↦ Real.arccos ((w + s • e2) 2 / ‖w + s • e2‖)) (-1)
      0 := by
    have hc : HasDerivAt (fun s : ℝ ↦ Real.arccos ((w + s • e2) 2 / ‖w + s • e2‖)) (-1 * 1) 0 :=
      (harc.comp 0 hq_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hc.congr_deriv (by ring)
  have hfd : fderiv ℝ (fun u : E3 ↦ Real.arccos (u 2 / ‖u‖)) w e2 = -1 :=
    HasDerivAt.unique (hasDerivAt_comp_fderiv_sp hdiff (hasDerivAt_line_sp w e2) (by simp))
      hcomp_val
  have hpaper : paperThird = 1 := by
    dsimp only [paperThird, τ]; rw [hw_norm, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
  refine ⟨hdiff, hfd, hpaper, ?_⟩
  rw [hfd, hpaper]; norm_num

/-- Counterexample to the $\|w\|$-independent azimuthal-angle spatial gradient formula: scaling
$w \mapsto r \cdot w$ scales $\nabla_w \arctan(u_1 / u_0)$ by $r^{-1}$, so at $w = (2, 0, 0)$
($\|w\| = 2$, $\tau = \pi / 2$, $\phi = 0$) the true derivative along $e_2$ is $1 / 2$ rather than
$\cos 0 / \sin(\pi / 2) = 1$. -/
theorem azimuthAngle_scaling_erratum :
    (∀ (w : E3), w 0 ≠ 0 → ∀ {r : ℝ}, r ≠ 0 → ∀ (v : E3),
      fderiv ℝ (fun u : E3 ↦ Real.arctan (u 1 / u 0)) (r • w) v =
        r⁻¹ * fderiv ℝ (fun u : E3 ↦ Real.arctan (u 1 / u 0)) w v) ∧
      (let w : E3 := (2 : ℝ) • EuclideanSpace.single 0 1
       let e1 : E3 := EuclideanSpace.single 1 1
       let paperSecond : ℝ := Real.cos 0 / Real.sin (π / 2)
       fderiv ℝ (fun u : E3 ↦ Real.arctan (u 1 / u 0)) w e1 = 1 / 2 ∧
         paperSecond = 1 ∧
         fderiv ℝ (fun u : E3 ↦ Real.arctan (u 1 / u 0)) w e1 ≠ paperSecond) := by
  have hdiff_at : ∀ {w : E3}, w 0 ≠ 0 →
      DifferentiableAt ℝ (fun u : E3 ↦ Real.arctan (u 1 / u 0)) w := by
    intro w hw0
    have hproj : ∀ i : Fin 3, DifferentiableAt ℝ (fun u : E3 ↦ u i) w := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp w
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearMap.differentiableAt
    have hdiv : DifferentiableAt ℝ (fun u : E3 ↦ u 1 / u 0) w :=
      ((hproj 1).mul ((hproj 0).inv hw0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ (div_eq_mul_inv (u 1) (u 0)).symm)
    exact (Real.differentiableAt_arctan _).comp w hdiv
  refine ⟨fun w hw0 r hr v ↦ ?_, ?_⟩
  · have hrw0 : (r • w) 0 ≠ 0 := by simp [PiLp.smul_apply, hr, hw0]
    let S : E3 →L[ℝ] E3 := r • ContinuousLinearMap.id ℝ E3
    have hcomp : HasFDerivAt (fun u : E3 ↦ Real.arctan ((r • u) 1 / (r • u) 0))
        ((fderiv ℝ (fun u : E3 ↦ Real.arctan (u 1 / u 0)) (r • w)).comp S) w :=
      (hdiff_at hrw0).hasFDerivAt.comp w S.hasFDerivAt
    have hinv : (fun u : E3 ↦ Real.arctan ((r • u) 1 / (r • u) 0)) =
        fun u : E3 ↦ Real.arctan (u 1 / u 0) := by
      ext u; congr 1; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hr]
    rw [hinv] at hcomp
    have hval := congrArg (fun L : E3 →L[ℝ] ℝ ↦ L v)
      (HasFDerivAt.unique hcomp (hdiff_at hw0).hasFDerivAt)
    simp only [ContinuousLinearMap.comp_apply, S, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul] at hval
    rw [← hval, inv_mul_cancel_left₀ hr]
  · intro w e1 paperSecond
    have hw0 : w 0 ≠ 0 := by simp [w, PiLp.smul_apply]
    have hfd_line := hasDerivAt_comp_fderiv_sp (hdiff_at hw0) (hasDerivAt_line_sp w e1) (by simp)
    have hval_line : HasDerivAt (fun s : ℝ ↦ Real.arctan ((w + s • e1) 1 / (w + s • e1) 0))
        (1 / 2) 0 := by
      have hs : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
      have harc : HasDerivAt (fun s : ℝ ↦ Real.arctan (s / 2)) (1 / 2) 0 := by
        have hc : HasDerivAt (fun s : ℝ ↦ Real.arctan (s / 2))
            ((1 / (1 + ((0 : ℝ) / 2) ^ 2)) * (1 / 2)) 0 :=
          ((Real.hasDerivAt_arctan ((0 : ℝ) / 2)).comp 0 hs).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ rfl)
        exact hc.congr_deriv (by norm_num)
      exact harc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [w, e1, PiLp.add_apply, PiLp.smul_apply])
    have hfd : fderiv ℝ (fun u : E3 ↦ Real.arctan (u 1 / u 0)) w e1 = 1 / 2 :=
      HasDerivAt.unique hfd_line hval_line
    have hpaper : paperSecond = 1 := by
      dsimp only [paperSecond]; rw [Real.cos_zero, Real.sin_pi_div_two, div_one]
    refine ⟨hfd, hpaper, ?_⟩
    rw [hfd, hpaper]; norm_num

/-- Nonzero sum refutation of an extra $2\pi$ outer factor in the rotation rate sum: whenever the
gradient sum $S \neq 0$, multiplying by $-2\pi$ disagrees with $-S$. -/
theorem Gelljexact_extra_two_pi_erratum {S : ℂ} (hS : S ≠ 0) :
    -((2 * π : ℝ) : ℂ) * S ≠ -S := by
  intro heq
  have hmul : (((2 * π : ℝ) : ℂ) - 1) * S = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp hmul with hpi | h0
  · have hpi' : (2 * π : ℝ) - 1 = 0 := by exact_mod_cast hpi
    linarith [Real.two_le_pi]
  · exact hS h0

/-- Concrete non-vacuous witness showing that `trainedRotationCoeff` is strictly nonzero and
differs from its $2\pi$-rescaled multiple at $(\ell, j) = (1, 0)$ with $w_0 = e_1$, $a_0 = 1$,
$D \equiv 1$, and $(\tau_0^\dagger, \phi_0^\dagger) = (\pi / 2, \pi / 2)$. -/
theorem trainedRotationCoeff_ne_Gelljexact_extra_two_pi :
    let a : Fin 1 → ℝ := ![1]
    let w : Fin 1 → E3 := ![EuclideanSpace.single 0 1]
    let D : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let τDag : Fin 1 → ℝ := ![π / 2]
    let φDag : Fin 1 → ℝ := ![π / 2]
    trainedRotationCoeff a w D τDag φDag 1 0 = -((2 * π * reluHarmonicCoeff 1 : ℝ) : ℂ) ∧
      trainedRotationCoeff a w D τDag φDag 1 0 ≠ 0 ∧
      ((2 * π : ℝ) : ℂ) * trainedRotationCoeff a w D τDag φDag 1 0 ≠
        trainedRotationCoeff a w D τDag φDag 1 0 := by
  intro a w D τDag φDag
  have hw0 : w 0 ≠ 0 := by
    intro h0; have hnorm := congrArg norm h0; simp [w, PiLp.norm_single] at hnorm
  have hwnorm : ‖w 0‖ = 1 := by simp [w, PiLp.norm_single]
  have hw2 : w 0 2 = 0 := by simp [w]
  have havg : hemisphereAvgVec (π / 2) (π / 2) = (2 : ℝ) • northPole := by
    ext i
    fin_cases i
    · simp [hemisphereAvgVec_zero, show 2 * (π / 2) = π by ring]
    · simp [hemisphereAvgVec_one]
    · simp [hemisphereAvgVec_two]
  have hval : trainedRotationCoeff a w D τDag φDag 1 0 =
      -((2 * π * reluHarmonicCoeff 1 : ℝ) : ℂ) := by
    rw [trainedRotationCoeff_apply, Fin.sum_univ_one]
    simp only [a, D, τDag, φDag, Matrix.cons_val_zero, one_pow, Complex.ofReal_one, one_mul,
      mul_one, havg, fderiv_const_mul_wignerZonal _ 1 0 hw0, fderiv_wignerZonal_one_zero hw0]
    simp only [PiLp.smul_apply, northPole_two, smul_eq_mul, mul_one, hw2, hwnorm,
      zero_mul, sub_zero, div_one]
    push_cast; ring
  have hne0 : trainedRotationCoeff a w D τDag φDag 1 0 ≠ 0 := by
    rw [hval, neg_ne_zero, Complex.ofReal_ne_zero, reluHarmonicCoeff_one]; positivity
  refine ⟨hval, hne0, ?_⟩
  have hS : -trainedRotationCoeff a w D τDag φDag 1 0 ≠ 0 := neg_ne_zero.mpr hne0
  simpa [neg_mul] using Gelljexact_extra_two_pi_erratum hS

end Papers.arxiv_2508_17323
