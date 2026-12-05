module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirone Mallick, Gabriel Téllez, Frédéric
   van Wijland, "Weakly universal dynamical correlations between eigenvalues of large random
   matrices", arXiv:2511.05727 (v1), https://arxiv.org/abs/2511.05727. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2511_05727.Defs
public import Papers.arxiv_2511_05727.HarmonicCase

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Characteristic Kinematics and Appendix B Identities (`arXiv:2511.05727v1`)

Formalization of Sections 5.2 (sound characteristic ODE lemmas), 5.3 (beyond-quartic partial
fractions, implicit integrals, sextic and octic scales), and Appendix B (divided-difference
convolution and flow identity with `-f` sign repair) of `arXiv:2511.05727v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Source: `mainNPB.tex` (v1, lines 557–592,
645–669, 758–780).
-/

public section

namespace Papers.arxiv_2511_05727

open Complex Filter Asymptotics Polynomial Bornology
open scoped Topology BigOperators Real

private theorem ofReal_ne0 {a : ℝ} (ha : a ≠ 0) : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
private theorem notMem_cut_of_im_ne {a : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    z ∉ ofReal '' Set.Icc (-a) a := fun ⟨_, _, h⟩ ↦ hz (by simpa using (congrArg im h).symm)
private theorem eval_poly_hasDerivAt (P : ℝ[X]) (z : ℂ) : HasDerivAt (fun w : ℂ ↦
    (P.map (algebraMap ℝ ℂ)).eval w) ((P.derivative.map (algebraMap ℝ ℂ)).eval z) z := by
  simpa [derivative_map] using (P.map (algebraMap ℝ ℂ)).hasDerivAt z
private theorem sq_sqrt_c {r : ℝ} (hr : 0 ≤ r) : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by
  exact_mod_cast Real.sq_sqrt hr
private theorem eval_quarticQ (a : ℝ) (w : ℂ) : ((quarticQ a).map (algebraMap ℝ ℂ)).eval w =
    w ^ 2 + (a : ℂ) ^ 2 / 2 := by rw [quarticQ_def]; simp [coe_algebraMap]
private theorem eval_deriv_quarticQ (a : ℝ) (w : ℂ) :
    ((quarticQ a).derivative.map (algebraMap ℝ ℂ)).eval w = 2 * w := by
  rw [quarticQ_def, derivative_add, derivative_X_pow, derivative_C]; simp [coe_algebraMap]
private theorem eval_sexticQ (a : ℝ) (w : ℂ) : ((sexticQ a).map (algebraMap ℝ ℂ)).eval w =
    w ^ 4 + (a : ℂ) ^ 2 / 2 * w ^ 2 + 3 / 8 * (a : ℂ) ^ 4 := by
  rw [sexticQ_def]; simp [coe_algebraMap]
private theorem eval_octicQ (a : ℝ) (w : ℂ) : ((octicQ a).map (algebraMap ℝ ℂ)).eval w =
    w ^ 6 + (a : ℂ) ^ 2 / 2 * w ^ 4 + 3 / 8 * (a : ℂ) ^ 4 * w ^ 2 + 5 / 16 * (a : ℂ) ^ 6 := by
  rw [octicQ_def]; simp [coe_algebraMap]

/-! ### Section 5.2: Sound quartic characteristic ODE kinematics -/

private theorem mvt_uIcc_bound {f f' : ℝ → ℂ} {t B : ℝ} (hd : ∀ s ∈ Set.uIcc 0 t,
    HasDerivAt f (f' s) s) (hb : ∀ s ∈ Set.uIcc 0 t, ‖f' s‖ ≤ B) : ‖f t - f 0‖ ≤ B * |t| := by
  simpa [sub_zero, Real.norm_eq_abs] using (convex_uIcc (0 : ℝ)
    t).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs ↦ (hd s hs).hasDerivWithinAt) hb
    Set.left_mem_uIcc Set.right_mem_uIcc
/-- Derivative of the characteristic vector field `Q(z) √(z^2 - a^2)` away from `[-a, a]`. -/
theorem hasDerivAt_charVectorField (Q : ℝ[X]) {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) : HasDerivAt (charVectorField Q a)
      ((Q.derivative.map (algebraMap ℝ ℂ)).eval z * cutSqrt a z +
        (Q.map (algebraMap ℝ ℂ)).eval z * (z / cutSqrt a z)) z :=
  ((eval_poly_hasDerivAt Q z).mul (hasDerivAt_cutSqrt_of_notMem_Icc ha hz)).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ charVectorField_def Q a w)
/-- First, second derivatives and `O(t^3)` Taylor expansion for `dζ/dt = Q(ζ) √(ζ^2 - a^2)`. -/
theorem charFlow_taylor_order_three (Q : ℝ[X]) {a : ℝ} (ha : 0 < a) {ζ : ℝ → ℂ} {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) (hζ0 : ζ 0 = z)
    (hode : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt ζ (charVectorField Q a (ζ t)) t) :
    HasDerivAt ζ (charVectorField Q a z) 0 ∧ HasDerivAt (fun t ↦ charVectorField Q a (ζ t))
        ((Q.map (algebraMap ℝ ℂ)).eval z * (z * (Q.map (algebraMap ℝ ℂ)).eval z -
          ((a : ℂ) ^ 2 - z ^ 2) * (Q.derivative.map (algebraMap ℝ ℂ)).eval z)) 0 ∧
      (fun t : ℝ ↦ ζ t - (z + charVectorField Q a z * (t : ℂ) + (1 / 2 : ℂ) *
        ((Q.map (algebraMap ℝ ℂ)).eval z * (z * (Q.map (algebraMap ℝ ℂ)).eval z -
          ((a : ℂ) ^ 2 - z ^ 2) * (Q.derivative.map (algebraMap ℝ ℂ)).eval z)) *
        (t : ℂ) ^ 2)) =O[𝓝 0] (fun t : ℝ ↦ (t : ℂ) ^ 3) := by
  set Qℂ := Q.map (algebraMap ℝ ℂ); set Qℂ' := Q.derivative.map (algebraMap ℝ ℂ)
  set F := charVectorField Q a; have hd0 : HasDerivAt ζ (F z) 0 := hζ0 ▸ hode.self_of_nhds
  set H : ℂ → ℂ := fun w ↦ Qℂ.eval w * (w * Qℂ.eval w - ((a : ℂ) ^ 2 - w ^ 2) * Qℂ'.eval w)
  have hev_d2 : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s ↦ F (ζ s)) (H (ζ t)) t := by
    filter_upwards [hd0.continuousAt.eventually_mem ((isClosed_ofReal_Icc_cut
      a).isOpen_compl.mem_nhds (hζ0 ▸ hz)), hode] with t ht hdt
    refine ((hasDerivAt_charVectorField Q ha ht).scomp t hdt).congr_deriv ?_
    dsimp only [F]; rw [smul_eq_mul, charVectorField_def]
    field_simp [cutSqrt_ne_zero_of_notMem_Icc ha ht]
    linear_combination Qℂ.eval (ζ t) * Qℂ'.eval (ζ t) * cutSqrt_sq ha.ne' (ζ t)
  have hdH : HasDerivAt (fun t ↦ H (ζ t)) (F z * (Qℂ * (X * Qℂ - (C ((a : ℂ) ^ 2) - X ^ 2) *
      Qℂ')).derivative.eval z) 0 := by
    have hP := (Qℂ * (X * Qℂ - (C ((a : ℂ) ^ 2) - X ^ 2) * Qℂ')).hasDerivAt z
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow] at hP
    simpa [H, smul_eq_mul, Function.comp_def] using hP.scomp_of_eq 0 hd0 hζ0.symm
  obtain ⟨C, hC_pos, hC⟩ := (by simpa [hζ0] using hdH.isBigO_sub :
    (fun t : ℝ ↦ H (ζ t) - H z) =O[𝓝 0] (fun t : ℝ ↦ t)).exists_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hode.and (hev_d2.and hC.bound))
  have hu_abs {u v : ℝ} (hu : u ∈ Set.uIcc (0 : ℝ) v) : |u| ≤ |v| := abs_le.mpr (by
    rcases Set.mem_uIcc.mp hu with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [abs_nonneg v, neg_le_abs v], by linarith [abs_nonneg v, le_abs_self v]⟩)
  refine ⟨hd0, hζ0 ▸ hev_d2.self_of_nhds, IsBigO.of_bound C ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with t ht
  have hseg {s} (hs : s ∈ Set.uIcc (0 : ℝ) t) : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (hu_abs hs).trans_lt (by simpa [Real.dist_eq] using ht)
  have hmvt1 {u} (hu : u ∈ Set.uIcc (0 : ℝ) t) :
      ‖F (ζ u) - F z - H z * (u : ℂ)‖ ≤ C * |t| ^ 2 := by
    have hm := mvt_uIcc_bound (f := fun v : ℝ ↦ F (ζ v) - F z - H z * (v : ℂ)) (t := u)
      (B := C * |t|) (fun s hs ↦ (((hδ (hseg (Set.uIcc_subset_uIcc_left hu hs))).2.1.sub_const
        _).sub ((hasDerivAt_id s).ofReal_comp.const_mul _)).congr_deriv (by simp))
      (fun s hs ↦ (hδ (hseg (Set.uIcc_subset_uIcc_left hu hs))).2.2.trans (by
        rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ((hu_abs hs).trans (hu_abs hu))
          hC_pos.le))
    rw [hζ0, ofReal_zero, mul_zero, sub_zero, sub_self, sub_zero] at hm
    refine hm.trans ?_
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (hu_abs hu) (by positivity)
  have hfin := (mvt_uIcc_bound (f := fun v : ℝ ↦ ζ v - (z + F z * (v : ℂ) + (1 / 2 : ℂ) * H z *
      (v : ℂ) ^ 2)) (t := t) (B := C * |t| ^ 2) (fun u hu ↦ ((hδ (hseg hu)).1.sub
    (((hasDerivAt_const u z).add ((hasDerivAt_id u).ofReal_comp.const_mul (F z))).add
      (((hasDerivAt_id u).ofReal_comp.pow 2).const_mul ((1 / 2 : ℂ) * H z)))).congr_deriv
    (by simp; ring)) fun _ hu ↦ hmvt1 hu).trans_eq (show C * |t| ^ 2 * |t| = C * |t| ^ 3 by ring)
  simpa [hζ0, norm_pow, Complex.norm_real, Real.norm_eq_abs, H] using hfin
/-- Lower-edge `i 0^+` limit of `charVectorField Q a` for `|λ| ≤ a`. -/
theorem tendsto_charVectorField_sub_im_nhdsWithin (Q : ℝ[X]) {a lam : ℝ} (ha : 0 < a)
    (hlam : |lam| ≤ a) : Tendsto (fun ε : ℝ ↦ charVectorField Q a ((lam : ℂ) - I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (-Complex.I * ((Q.eval lam * Real.sqrt (a ^ 2 - lam ^ 2) : ℝ) : ℂ))) := by
  have hQ : Tendsto (fun ε : ℝ ↦ (Q.map (algebraMap ℝ ℂ)).eval ((lam : ℂ) - I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 ((Q.eval lam : ℝ) : ℂ)) := Tendsto.mono_left (by
    simpa [Function.comp_def, ← coe_algebraMap, eval_map] using
      (((Q.map (algebraMap ℝ ℂ)).continuous.continuousAt.tendsto.comp ((by fun_prop : Continuous
        fun ε : ℝ ↦ (lam : ℂ) - I * (ε : ℂ)).continuousAt (x := 0)).tendsto))) nhdsWithin_le_nhds
  rw [show (-I * ((Q.eval lam * Real.sqrt (a ^ 2 - lam ^ 2) : ℝ) : ℂ)) =
    ((Q.eval lam : ℝ) : ℂ) * (-I * (Real.sqrt (a ^ 2 - lam ^ 2) : ℂ)) by push_cast; ring]
  exact (hQ.mul (tendsto_cutSqrt_sub_im_nhdsWithin ha hlam)).congr
    fun _ ↦ (charVectorField_def Q a _).symm
/-- Explicit quartic second-derivative coefficient `Q(z)(z Q(z) - (a^2 - z^2) Q'(z))`
(`Eq. (63)`, `mainNPB.tex:560`), matching `(z^2 + a^2/2)(3 z^3 - (3/2) a^2 z)` (which has sign
opposite to `λ` on `(-a/√2, a/√2)` and the same sign for `|λ| ∈ (a/√2, a)`). -/
theorem quartic_secondDeriv_coeff (a : ℝ) (z : ℂ) : ((quarticQ a).map (algebraMap ℝ ℂ)).eval z *
      (z * ((quarticQ a).map (algebraMap ℝ ℂ)).eval z - ((a : ℂ) ^ 2 - z ^ 2) *
        ((quarticQ a).derivative.map (algebraMap ℝ ℂ)).eval z) =
      (z ^ 2 + (a : ℂ) ^ 2 / 2) * (3 * z ^ 3 - 3 / 2 * (a : ℂ) ^ 2 * z) := by
  rw [eval_quarticQ, eval_deriv_quarticQ]; ring
/-- Quartic angular fixed point `χ₁ = ln((1 + √3)/√2) - i π/2`. -/
noncomputable def quarticChiOne : ℂ :=
  (Real.log ((1 + Real.sqrt 3) / Real.sqrt 2) : ℂ) - Complex.I * ((Real.pi / 2 : ℝ) : ℂ)
/-- Unfolding identity for `quarticChiOne`. -/
theorem quarticChiOne_def : quarticChiOne = (Real.log ((1 + Real.sqrt 3) / Real.sqrt 2) : ℂ) -
    Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := (rfl)
private theorem exp_quarticChiOne : Complex.exp quarticChiOne =
    -I * (((1 + Real.sqrt 3) / Real.sqrt 2 : ℝ) : ℂ) ∧ Complex.exp (-quarticChiOne) =
    I * (((Real.sqrt 3 - 1) / Real.sqrt 2 : ℝ) : ℂ) := by
  have hexp : exp quarticChiOne = -I * (((1 + Real.sqrt 3) / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [quarticChiOne_def, sub_eq_add_neg, exp_add, ← ofReal_exp, Real.exp_log (by positivity),
      show -(I * ((Real.pi / 2 : ℝ) : ℂ)) = ((-(Real.pi / 2) : ℝ) : ℂ) * I by push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin]; simp; ring
  have hinv : (((1 + Real.sqrt 3) / Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      (((Real.sqrt 3 - 1) / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← ofReal_inv, inv_div]; congr 1
    field_simp [(by positivity : 1 + Real.sqrt 3 ≠ 0), Real.sqrt_ne_zero'.mpr two_pos]
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) -
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  exact ⟨hexp, by rw [exp_neg, hexp, mul_inv, inv_neg, inv_I, hinv]; ring⟩
/-- `cosh χ₁ = -i / √2`. -/
theorem cosh_quarticChiOne : Complex.cosh quarticChiOne = -Complex.I / (Real.sqrt 2 : ℂ) := by
  rw [cosh, exp_quarticChiOne.1, exp_quarticChiOne.2]; push_cast
  field_simp [ofReal_ne0 (Real.sqrt_ne_zero'.mpr two_pos)]; ring
/-- `sinh χ₁ = -i √(3/2)`. -/
theorem sinh_quarticChiOne : Complex.sinh quarticChiOne =
    -Complex.I * (Real.sqrt 3 / Real.sqrt 2 : ℂ) := by
  rw [sinh, exp_quarticChiOne.1, exp_quarticChiOne.2]; push_cast
  field_simp [ofReal_ne0 (Real.sqrt_ne_zero'.mpr two_pos)]; ring
/-- `sinh (2 χ₁) = -√3`. -/
theorem sinh_two_mul_quarticChiOne : Complex.sinh (2 * quarticChiOne) = -(Real.sqrt 3 : ℂ) := by
  rw [two_mul, sinh_add, cosh_quarticChiOne, sinh_quarticChiOne]
  field_simp [ofReal_ne0 (Real.sqrt_ne_zero'.mpr two_pos)]; rw [I_sq, sq_sqrt_c (by norm_num)]
  push_cast; ring
/-- Quartic `q(ξ) = a^2 sinh(ξ + χ₁) sinh(ξ - χ₁)` factorization. -/
theorem quarticQ_cosh_eq (a : ℝ) (ξ : ℂ) : ((quarticQ a).map (algebraMap ℝ ℂ)).eval
      ((a : ℂ) * Complex.cosh ξ) = (a : ℂ) ^ 2 * Complex.sinh (ξ + quarticChiOne) *
      Complex.sinh (ξ - quarticChiOne) := by
  rw [eval_quarticQ, sinh_add, sub_eq_add_neg, sinh_add, cosh_neg, sinh_neg, cosh_quarticChiOne,
    sinh_quarticChiOne]; field_simp [ofReal_ne0 (Real.sqrt_ne_zero'.mpr two_pos)]; ring_nf
  rw [I_sq, sq_sqrt_c (by norm_num), sq_sqrt_c (by norm_num)]; push_cast
  linear_combination -2 * (a : ℂ) ^ 2 * cosh_sq_sub_sinh_sq ξ
private theorem hasDerivAt_quarticAngle_ratio {a : ℝ} {ξ : ℝ → ℂ} {t : ℝ}
    (hode : HasDerivAt ξ (((quarticQ a).map (algebraMap ℝ ℂ)).eval ((a : ℂ) * cosh (ξ t))) t)
    (hsp : sinh (ξ t + quarticChiOne) ≠ 0) : HasDerivAt (fun s ↦ sinh (ξ s - quarticChiOne) /
      sinh (ξ s + quarticChiOne)) (-((a ^ 2 * Real.sqrt 3 : ℝ) : ℂ) *
        (sinh (ξ t - quarticChiOne) / sinh (ξ t + quarticChiOne))) t := by
  refine (((hasDerivAt_sinh _).scomp_of_eq t (hode.sub_const _) rfl).div
    ((hasDerivAt_sinh _).scomp_of_eq t (hode.add_const _) rfl) hsp).congr_deriv ?_
  simp only [smul_eq_mul, Function.comp_apply, quarticQ_cosh_eq]; push_cast; field_simp [hsp]
  have hsub := sinh_add (ξ t + quarticChiOne) (-(ξ t - quarticChiOne))
  rw [cosh_neg, sinh_neg, show ξ t + quarticChiOne + -(ξ t - quarticChiOne) = 2 * quarticChiOne
    by ring, sinh_two_mul_quarticChiOne] at hsub
  linear_combination -(a : ℂ) ^ 2 * sinh (ξ t - quarticChiOne) * hsub
/-- Logarithmic derivative `d/dt log (sinh(ξ(t) - χ₁) / sinh(ξ(t) + χ₁)) = -a^2 √3`. -/
theorem hasDerivAt_log_quarticAngle_ratio {a : ℝ} {ξ : ℝ → ℂ} {t : ℝ} (hode : HasDerivAt ξ
      (((quarticQ a).map (algebraMap ℝ ℂ)).eval ((a : ℂ) * Complex.cosh (ξ t))) t) (hslit :
      Complex.sinh (ξ t - quarticChiOne) / Complex.sinh (ξ t + quarticChiOne) ∈ Complex.slitPlane)
    (hsp : Complex.sinh (ξ t + quarticChiOne) ≠ 0) : HasDerivAt (fun s : ℝ ↦ Complex.log
      (Complex.sinh (ξ s - quarticChiOne) / Complex.sinh (ξ s + quarticChiOne)))
      (-((a ^ 2 * Real.sqrt 3 : ℝ) : ℂ)) t := by
  have hsm : sinh (ξ t - quarticChiOne) ≠ 0 :=
    fun h0 ↦ slitPlane_ne_zero hslit (by rw [h0, zero_div])
  refine ((hasDerivAt_quarticAngle_ratio hode hsp).clog_real hslit).congr_deriv ?_
  field_simp [hsp, hsm]
/-- Exact quartic angular integral identity in `sinh` ratios. -/
theorem quarticAngle_integral_identity {a : ℝ} {ξ : ℝ → ℂ} {χ : ℂ} {t : ℝ}
    (hode : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt ξ (((quarticQ a).map (algebraMap ℝ ℂ)).eval
      ((a : ℂ) * Complex.cosh (ξ s))) s) (hξ0 : ξ 0 = χ)
    (hsp : ∀ s ∈ Set.uIcc (0 : ℝ) t, Complex.sinh (ξ s + quarticChiOne) ≠ 0)
    (hsm0 : Complex.sinh (χ - quarticChiOne) ≠ 0) :
    Complex.exp (-((a ^ 2 * Real.sqrt 3 : ℝ) : ℂ) * (t : ℂ)) = (Complex.sinh (ξ t - quarticChiOne)
      * Complex.sinh (χ + quarticChiOne)) / (Complex.sinh (ξ t + quarticChiOne) *
        Complex.sinh (χ - quarticChiOne)) := by
  let k : ℂ := ((a ^ 2 * Real.sqrt 3 : ℝ) : ℂ)
  have heq := isPreconnected_uIcc.eq_of_hasDerivWithinAt_zero (f := fun s ↦ exp (k * (s : ℂ)) *
      (sinh (ξ s - quarticChiOne) / sinh (ξ s + quarticChiOne))) (fun s hs ↦
    (((hasDerivAt_exp (k * (s : ℂ))).scomp_of_eq s ((hasDerivAt_id s).ofReal_comp.const_mul k)
      rfl).mul (hasDerivAt_quarticAngle_ratio (hode s hs)
        (hsp s hs))).hasDerivWithinAt.congr_deriv (by simp [k, smul_eq_mul]; ring))
    Set.right_mem_uIcc Set.left_mem_uIcc
  rw [hξ0, ofReal_zero, mul_zero, exp_zero, one_mul] at heq
  dsimp only [k] at heq; rw [neg_mul, exp_neg]; push_cast at heq ⊢
  field_simp [hsp t Set.right_mem_uIcc, hξ0 ▸ hsp 0 Set.left_mem_uIcc, hsm0] at heq ⊢
  linear_combination -heq
private theorem quarticAngle_exp_mul_eq {a : ℝ} {ξ : ℝ → ℂ} {χ : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt ξ (((quarticQ a).map (algebraMap ℝ ℂ)).eval
      ((a : ℂ) * cosh (ξ t))) t) (hξ0 : ξ 0 = χ)
    (hsp : ∀ t : ℝ, 0 ≤ t → sinh (ξ t + quarticChiOne) ≠ 0)
    (hsm0 : sinh (χ - quarticChiOne) ≠ 0) : exp (((a ^ 2 * Real.sqrt 3 : ℝ) : ℂ) * (t : ℂ)) *
      sinh (ξ t - quarticChiOne) * sinh (χ + quarticChiOne) =
      sinh (ξ t + quarticChiOne) * sinh (χ - quarticChiOne) := by
  have hid := quarticAngle_integral_identity (fun s hs ↦ hode s (Set.uIcc_of_le ht ▸ hs).1)
    hξ0 (fun s hs ↦ hsp s (Set.uIcc_of_le ht ▸ hs).1) hsm0
  rw [neg_mul, exp_neg] at hid; field_simp [hsp t ht, hsm0] at hid ⊢; linear_combination -hid
/-- Exact large-`t` asymptotic `e^{√3 a^2 t} (ξ(t) - χ₁) → -√3 sinh(χ - χ₁) / sinh(χ + χ₁)`. -/
theorem tendsto_exp_mul_quarticAngle_sub_chiOne {a : ℝ} {ξ : ℝ → ℂ} {χ : ℂ} (hode : ∀ t : ℝ,
      0 ≤ t → HasDerivAt ξ (((quarticQ a).map (algebraMap ℝ ℂ)).eval
        ((a : ℂ) * Complex.cosh (ξ t))) t)
    (hξ0 : ξ 0 = χ) (hsp : ∀ t : ℝ, 0 ≤ t → Complex.sinh (ξ t + quarticChiOne) ≠ 0)
    (hsm0 : Complex.sinh (χ - quarticChiOne) ≠ 0) (hsp0 : Complex.sinh (χ + quarticChiOne) ≠ 0)
    (hlim : Tendsto ξ atTop (𝓝 quarticChiOne)) :
    Tendsto (fun t : ℝ ↦ Complex.exp (((a ^ 2 * Real.sqrt 3 : ℝ) : ℂ) * (t : ℂ)) *
      (ξ t - quarticChiOne)) atTop (𝓝 (-(Real.sqrt 3 : ℂ) *
        Complex.sinh (χ - quarticChiOne) / Complex.sinh (χ + quarticChiOne))) := by
  have hsp_lim : Tendsto (fun t : ℝ ↦ sinh (ξ t + quarticChiOne)) atTop (𝓝 (-(Real.sqrt 3 : ℂ))) :=
    by simpa [Function.comp_def, ← two_mul, sinh_two_mul_quarticChiOne] using
      continuous_sinh.continuousAt.tendsto.comp (hlim.add_const quarticChiOne)
  have htot := (((hasDerivAt_iff_tendsto_slope.mp (by simpa using hasDerivAt_sinh 0)).inv₀
    one_ne_zero).comp (tendsto_nhdsWithin_iff.mpr ⟨by simpa using hlim.sub_const quarticChiOne, by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht h0
      have hid := quarticAngle_exp_mul_eq ht hode hξ0 hsp hsm0
      rw [h0, sinh_zero, mul_zero, zero_mul] at hid
      exact mul_ne_zero (hsp t ht) hsm0 hid.symm⟩)).mul
    ((hsp_lim.mul_const (sinh (χ - quarticChiOne))).div_const (sinh (χ + quarticChiOne)))
  simp only [Function.comp_def, inv_one, one_mul, slope_def_field, sinh_zero, sub_zero] at htot
  refine htot.congr' ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hid := quarticAngle_exp_mul_eq ht hode hξ0 hsp hsm0
  have hs_ne : sinh (ξ t - quarticChiOne) ≠ 0 :=
    fun h0 ↦ mul_ne_zero (hsp t ht) hsm0 (by simpa [h0] using hid.symm)
  field_simp [hs_ne, hsp0]; linear_combination -(ξ t - quarticChiOne) * hid
/-- Large-`t` asymptotic `e^{√3 a^2 t} q(ξ(t)) / q(χ) → 3 / sinh^2(χ + χ₁)`. -/
theorem tendsto_exp_mul_quarticQ_ratio {a : ℝ} (ha : a ≠ 0) {ξ : ℝ → ℂ} {χ : ℂ}
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt ξ (((quarticQ a).map (algebraMap ℝ ℂ)).eval
      ((a : ℂ) * Complex.cosh (ξ t))) t) (hξ0 : ξ 0 = χ)
    (hsp : ∀ t : ℝ, 0 ≤ t → Complex.sinh (ξ t + quarticChiOne) ≠ 0)
    (hsm0 : Complex.sinh (χ - quarticChiOne) ≠ 0) (hsp0 : Complex.sinh (χ + quarticChiOne) ≠ 0)
    (hlim : Tendsto ξ atTop (𝓝 quarticChiOne)) :
    Tendsto (fun t : ℝ ↦ Complex.exp (((a ^ 2 * Real.sqrt 3 : ℝ) : ℂ) * (t : ℂ)) *
      (((quarticQ a).map (algebraMap ℝ ℂ)).eval ((a : ℂ) * Complex.cosh (ξ t)) /
        ((quarticQ a).map (algebraMap ℝ ℂ)).eval ((a : ℂ) * Complex.cosh χ)))
      atTop (𝓝 (3 / Complex.sinh (χ + quarticChiOne) ^ 2)) := by
  have h3 : (-(Real.sqrt 3 : ℂ)) ^ 2 = 3 := by rw [neg_sq, sq_sqrt_c (by norm_num)]; norm_num
  refine ((by simpa [Function.comp_def, ← two_mul, sinh_two_mul_quarticChiOne, h3] using
      ((continuous_sinh.continuousAt.tendsto.comp
        (hlim.add_const quarticChiOne)).pow 2).div_const (sinh (χ + quarticChiOne) ^ 2) :
    Tendsto (fun t : ℝ ↦ sinh (ξ t + quarticChiOne) ^ 2 / sinh (χ + quarticChiOne) ^ 2)
      atTop (𝓝 (3 / sinh (χ + quarticChiOne) ^ 2))).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hid := quarticAngle_exp_mul_eq ht hode hξ0 hsp hsm0
  rw [quarticQ_cosh_eq, quarticQ_cosh_eq]; field_simp [ofReal_ne0 ha, hsp0, hsm0]
  linear_combination -sinh (ξ t + quarticChiOne) * hid

/-! ### Section 5.3: Beyond-quartic partial fractions, implicit integral, sextic & octic scales -/

/-- Partial-fraction decomposition `1 / Q(z) = ∑ j, (2 r_j / Q'(r_j)) / (z^2 - r_j^2)`. -/
theorem evenPoly_partialFraction {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (A : ℂ) (hA : A ≠ 0)
    (r : ι → ℂ) (hr0 : ∀ j ∈ s, r j ≠ 0) (hinj : Set.InjOn (fun j ↦ r j ^ 2) s) {z : ℂ}
    (hz : ∀ j ∈ s, z ^ 2 ≠ r j ^ 2) :
    let Q : ℂ[X] := Polynomial.C A * ∏ j ∈ s, (Polynomial.X ^ 2 - Polynomial.C (r j ^ 2))
    Q.eval z ≠ 0 ∧ (∀ j ∈ s, Q.derivative.eval (r j) ≠ 0) ∧
      (Q.eval z)⁻¹ = ∑ j ∈ s, (2 * r j / Q.derivative.eval (r j)) / (z ^ 2 - r j ^ 2) := by
  intro Q; classical
  let L : ℂ[X] := ∑ j ∈ s, C (∏ k ∈ s.erase j, (r j ^ 2 - r k ^ 2))⁻¹ *
    ∏ k ∈ s.erase j, (X - C (r k ^ 2)) - 1
  have hQ_deriv (j) (hj : j ∈ s) :
      Q.derivative.eval (r j) = 2 * r j * A * ∏ k ∈ s.erase j, (r j ^ 2 - r k ^ 2) := by
    rw [show Q = C A * ((X ^ 2 - C (r j ^ 2)) * ∏ k ∈ s.erase j, (X ^ 2 - C (r k ^ 2))) from
      congrArg (C A * ·) (Finset.mul_prod_erase s _ hj).symm, derivative_C_mul, derivative_mul]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X, eval_prod, derivative_sub,
      derivative_X_pow, derivative_C, sub_self, zero_mul, add_zero, sub_zero, Nat.cast_ofNat]; ring
  have hden_ne (j) (hj : j ∈ s) : ∏ k ∈ s.erase j, (r j ^ 2 - r k ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr fun h ↦
      (Finset.mem_erase.mp hk).1 (hinj (Finset.mem_erase.mp hk).2 hj h.symm)
  have hL_deg : L.natDegree < s.card := (natDegree_sub_le _ _).trans_lt <| max_lt
    ((natDegree_sum_le s _).trans_lt <| (Finset.sup_lt_iff hs.card_pos).mpr fun j hj ↦
      (natDegree_C_mul_le _ _).trans_lt <| (natDegree_prod_le _ _).trans_lt <|
        (Finset.sum_le_sum fun _ _ ↦ natDegree_X_sub_C_le _).trans_lt <| by
          simpa [Finset.card_erase_of_mem hj] using Nat.sub_lt hs.card_pos one_pos)
    (by simpa using hs.card_pos)
  have hLeval (w : ℂ) : L.eval w = (∑ j ∈ s, (∏ k ∈ s.erase j, (r j ^ 2 - r k ^ 2))⁻¹ *
      ∏ k ∈ s.erase j, (w - r k ^ 2)) - 1 := by
    dsimp only [L]; simp only [← coe_evalRingHom, map_sub, map_sum, map_mul, map_prod, map_one]
    simp only [coe_evalRingHom, eval_C, eval_X]
  have hLid := congrArg (eval (z ^ 2)) (eq_zero_of_natDegree_lt_card_of_eval_eq_zero L
    (fun x y h ↦ Subtype.ext (hinj x.2 y.2 h)) (fun i ↦ by
      rw [hLeval, sub_eq_zero, Finset.sum_eq_single i.1 (fun j _ hji ↦ mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, i.2⟩) (sub_self _)))
        (fun h ↦ absurd i.2 h), inv_mul_cancel₀ (hden_ne i.1 i.2)])
    (by simpa [Fintype.card_coe] using hL_deg))
  rw [hLeval, eval_zero, sub_eq_zero] at hLid
  have hQz : Q.eval z = A * ∏ k ∈ s, (z ^ 2 - r k ^ 2) := by
    simp only [Q, eval_mul, eval_C, eval_prod, eval_sub, eval_pow, eval_X]
  refine ⟨hQz ▸ mul_ne_zero hA (Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hz j hj)),
    fun j hj ↦ hQ_deriv j hj ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hr0 j hj)) hA)
      (hden_ne j hj), ?_⟩
  rw [hQz, ← mul_one (A * ∏ k ∈ s, (z ^ 2 - r k ^ 2))⁻¹, ← hLid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hQ_deriv j hj, (Finset.mul_prod_erase s (fun k ↦ z ^ 2 - r k ^ 2) hj).symm]
  field_simp [hA, hr0 j hj, hden_ne j hj, hz j hj,
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (hz k (Finset.mem_erase.mp hk).2)]
/-- Differential identity for the implicit logarithmic characteristic term. -/
theorem hasDerivAt_implicitLogTerm {a : ℝ} (ha : 0 < a) {ξ r : ℂ}
    (hξ : ξ ∉ Complex.ofReal '' Set.Icc (-a) a) (hr : r ∉ Complex.ofReal '' Set.Icc (-a) a)
    (hξr : ξ ^ 2 ≠ r ^ 2) (hslit : (cutSqrt a ξ * r - ξ * cutSqrt a r) /
      (cutSqrt a ξ * r + ξ * cutSqrt a r) ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ (cutSqrt a r)⁻¹ * Complex.log ((cutSqrt a w * r - w * cutSqrt a r) /
      (cutSqrt a w * r + w * cutSqrt a r))) (2 * r / (cutSqrt a ξ * (ξ ^ 2 - r ^ 2))) ξ := by
  have hsξ := cutSqrt_ne_zero_of_notMem_Icc ha hξ; have haC := ofReal_ne0 ha.ne'
  have hND : (cutSqrt a ξ * r - ξ * cutSqrt a r) * (cutSqrt a ξ * r + ξ * cutSqrt a r) =
      (a : ℂ) ^ 2 * (ξ ^ 2 - r ^ 2) := by
    linear_combination r ^ 2 * cutSqrt_sq ha.ne' ξ - ξ ^ 2 * cutSqrt_sq ha.ne' r
  have hND0 : _ ≠ (0 : ℂ) := hND ▸ mul_ne_zero (pow_ne_zero 2 haC) (sub_ne_zero.mpr hξr)
  let d := (hasDerivAt_cutSqrt_of_notMem_Icc ha hξ).mul_const r
  let e := (hasDerivAt_id ξ).mul_const (cutSqrt a r)
  refine (((hasDerivAt_log hslit).comp ξ ((d.sub e).div (d.add e)
    (right_ne_zero_of_mul hND0))).const_mul (cutSqrt a r)⁻¹).congr_deriv ?_
  have hnum : (ξ / cutSqrt a ξ * r - 1 * cutSqrt a r) * (cutSqrt a ξ * r + ξ * cutSqrt a r) -
      (cutSqrt a ξ * r - ξ * cutSqrt a r) * (ξ / cutSqrt a ξ * r + 1 * cutSqrt a r) =
      2 * r * cutSqrt a r * (a : ℂ) ^ 2 / cutSqrt a ξ := by
    field_simp [hsξ]; linear_combination -2 * r * cutSqrt a r * cutSqrt_sq ha.ne' ξ
  simp only [Pi.add_apply, Pi.sub_apply, id_eq]; rw [hnum]
  field_simp [hsξ, cutSqrt_ne_zero_of_notMem_Icc ha hr, left_ne_zero_of_mul hND0,
    right_ne_zero_of_mul hND0, sub_ne_zero.mpr hξr]
  rw [mul_comm (cutSqrt a r) ξ, hND]; field_simp [haC, sub_ne_zero.mpr hξr]
/-- Along `dζ/dt = Q(ζ) √(ζ^2 - a^2)`, the implicit logarithmic sum has time derivative `1`. -/
theorem hasDerivAt_implicitLogSum_charFlow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Q : ℝ[X])
    {a : ℝ} (ha : 0 < a) (A : ℂ) (hA : A ≠ 0) (r : ι → ℂ)
    (hr : ∀ j ∈ s, r j ∉ Complex.ofReal '' Set.Icc (-a) a) (hr0 : ∀ j ∈ s, r j ≠ 0)
    (hinj : Set.InjOn (fun j ↦ r j ^ 2) s) (hQ : Q.map (algebraMap ℝ ℂ) =
      Polynomial.C A * ∏ j ∈ s, (Polynomial.X ^ 2 - Polynomial.C (r j ^ 2)))
    {ζ : ℝ → ℂ} {t : ℝ} (hode : HasDerivAt ζ (charVectorField Q a (ζ t)) t)
    (hζ_not : ζ t ∉ Complex.ofReal '' Set.Icc (-a) a) (hζr : ∀ j ∈ s, ζ t ^ 2 ≠ r j ^ 2)
    (hslit : ∀ j ∈ s, (cutSqrt a (ζ t) * r j - ζ t * cutSqrt a (r j)) /
      (cutSqrt a (ζ t) * r j + ζ t * cutSqrt a (r j)) ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℝ ↦ ∑ j ∈ s, ((Q.derivative.map (algebraMap ℝ ℂ)).eval (r j))⁻¹ *
      ((cutSqrt a (r j))⁻¹ * Complex.log ((cutSqrt a (ζ u) * r j - ζ u * cutSqrt a (r j)) /
        (cutSqrt a (ζ u) * r j + ζ u * cutSqrt a (r j))))) 1 t := by
  classical
  obtain ⟨hQ0, _, hpf⟩ := evenPoly_partialFraction s hs A hA r hr0 hinj hζr
  rw [← hQ, derivative_map] at hpf; rw [← hQ] at hQ0
  convert by simpa only [Function.comp_def, smul_eq_mul] using HasDerivAt.fun_sum fun j hj ↦
    ((hasDerivAt_implicitLogTerm ha hζ_not (hr j hj) (hζr j hj) (hslit j hj)).scomp t
      hode).const_mul ((Q.derivative.map (algebraMap ℝ ℂ)).eval (r j))⁻¹
  rw [show (1 : ℂ) = (Q.map (algebraMap ℝ ℂ)).eval (ζ t) *
    ((Q.map (algebraMap ℝ ℂ)).eval (ζ t))⁻¹ from (mul_inv_cancel₀ hQ0).symm, hpf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [charVectorField_def]
  field_simp [cutSqrt_ne_zero_of_notMem_Icc ha hζ_not, sub_ne_zero.mpr (hζr j hj)]
private theorem charVectorField_neg_conj (Q : ℝ[X]) {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ ofReal '' Set.Icc (-a) a) (hodd : ∀ w : ℂ,
      (Q.derivative.map (algebraMap ℝ ℂ)).eval (-w) = -(Q.derivative.map (algebraMap ℝ ℂ)).eval w) :
    (Q.derivative.map (algebraMap ℝ ℂ)).eval (-starRingEnd ℂ z) * cutSqrt a (-starRingEnd ℂ z) =
      starRingEnd ℂ ((Q.derivative.map (algebraMap ℝ ℂ)).eval z * cutSqrt a z) := by
  have hzc : starRingEnd ℂ z ∉ ofReal '' Set.Icc (-a) a := fun ⟨x, hx, hxz⟩ ↦
    hz ⟨x, hx, by simpa using congrArg (starRingEnd ℂ) hxz⟩
  rw [cutSqrt_neg_of_one_lt (one_lt_norm_joukowskyOuter_of_notMem_Icc ha hzc),
    cutSqrt_conj_of_notMem_Icc ha hz, hodd, eval_map_algebraMap, eval_map_algebraMap, aeval_conj,
    map_mul]; ring
private theorem exists_scaled_sqrt_sub_I {a α β ρ : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hρ : ρ ^ 2 = α ^ 2 + β ^ 2) (hρ0 : 0 ≤ ρ) :
    ∃ w : ℂ, w.im < 0 ∧ w ^ 2 = (a : ℂ) ^ 2 * ((α : ℂ) - I * (β : ℂ)) := by
  have hρα : α < ρ := lt_of_not_ge fun h ↦ by nlinarith [sq_pos_of_pos hβ, sq_nonneg (ρ + α)]
  have hneg : -α < ρ := lt_of_not_ge fun h ↦ by nlinarith [sq_pos_of_pos hβ, sq_nonneg (ρ - α)]
  have hxy : 2 * Real.sqrt ((ρ + α) / 2) * Real.sqrt ((ρ - α) / 2) = β :=
    (sq_eq_sq₀ (by positivity) hβ.le).mp (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; linarith)
  refine ⟨(a : ℂ) * ((Real.sqrt ((ρ + α) / 2) : ℂ) - I * (Real.sqrt ((ρ - α) / 2) : ℂ)),
    by simpa [im_ofReal_mul] using mul_pos ha (Real.sqrt_pos.mpr (by linarith : 0 < (ρ - α) / 2)),
    ?_⟩
  rw [mul_pow, sub_sq, mul_pow, I_sq, sq_sqrt_c (by linarith), sq_sqrt_c (by linarith), ← hxy]
  push_cast; ring
/-- Sextic factorization and lower-half roots `z₁ = -z₂^*` for `V(λ) = λ^6 / 6`. -/
theorem sexticQ_factor_roots {a : ℝ} (ha : 0 < a) : ∃ z₁ z₂ : ℂ, z₁.im < 0 ∧ z₂.im < 0 ∧
      z₁ = -starRingEnd ℂ z₂ ∧ z₁ ∉ Complex.ofReal '' Set.Icc (-a) a ∧
      z₂ ∉ Complex.ofReal '' Set.Icc (-a) a ∧ ∀ z : ℂ,
        ((sexticQ a).map (algebraMap ℝ ℂ)).eval z = (z ^ 2 - z₁ ^ 2) * (z ^ 2 - z₂ ^ 2) := by
  obtain ⟨z₂, hz₂_im, hz₂_sq⟩ := exists_scaled_sqrt_sub_I ha (α := -1 / 4) (β := Real.sqrt 5 / 4)
    (ρ := Real.sqrt 6 / 4) (by positivity) (by
      rw [div_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num) (by positivity)
  let z₁ : ℂ := -starRingEnd ℂ z₂
  have hz₁_sq : z₁ ^ 2 = (a : ℂ) ^ 2 * (-1 / 4 + I * ((Real.sqrt 5 / 4 : ℝ) : ℂ)) := by
    rw [show z₁ = -starRingEnd ℂ z₂ from rfl, neg_sq, ← map_pow, hz₂_sq]
    simp only [map_mul, ← ofReal_pow, map_sub, conj_ofReal, conj_I]; push_cast; ring
  refine ⟨z₁, z₂, by simp [z₁, hz₂_im], hz₂_im, rfl, notMem_cut_of_im_ne (by simp [z₁,
    hz₂_im.ne]), notMem_cut_of_im_ne hz₂_im.ne, fun z ↦ ?_⟩
  rw [eval_sexticQ, hz₁_sq, hz₂_sq]; push_cast; ring_nf; rw [I_sq, sq_sqrt_c (by norm_num)]
  push_cast; ring
/-- Sextic relaxation rates: `rate₁ = rate₂^*`, `rate₂^2 = ±i(15√5/8)a^8`, `rate₁ ≠ rate₂`. -/
theorem sexticQ_relaxation_conjugate {a : ℝ} (ha : 0 < a) {z₁ z₂ : ℂ}
    (hz₂_not : z₂ ∉ Complex.ofReal '' Set.Icc (-a) a) (hsym : z₁ = -starRingEnd ℂ z₂)
    (hroot₂ : ((sexticQ a).map (algebraMap ℝ ℂ)).eval z₂ = 0) :
    let rate₁ := ((sexticQ a).derivative.map (algebraMap ℝ ℂ)).eval z₁ * cutSqrt a z₁
    let rate₂ := ((sexticQ a).derivative.map (algebraMap ℝ ℂ)).eval z₂ * cutSqrt a z₂
    rate₁ = starRingEnd ℂ rate₂ ∧ rate₁.re = rate₂.re ∧
      (rate₂ ^ 2 = Complex.I * ((15 * Real.sqrt 5 / 8 : ℝ) : ℂ) * (a : ℂ) ^ 8 ∨
       rate₂ ^ 2 = -Complex.I * ((15 * Real.sqrt 5 / 8 : ℝ) : ℂ) * (a : ℂ) ^ 8) ∧
      rate₁ ≠ rate₂ := by
  intro rate₁ rate₂
  have hderiv (w : ℂ) : ((sexticQ a).derivative.map (algebraMap ℝ ℂ)).eval w =
      4 * w ^ 3 + (a : ℂ) ^ 2 * w := by
    rw [sexticQ_def, derivative_add, derivative_add, derivative_C_mul, derivative_C,
      derivative_X_pow, derivative_X_pow]; simp [coe_algebraMap]; ring
  have hconj : rate₁ = starRingEnd ℂ rate₂ := by
    dsimp only [rate₁, rate₂]; rw [hsym]
    exact charVectorField_neg_conj (sexticQ a) ha hz₂_not fun w ↦ by rw [hderiv, hderiv]; ring
  have hu_eq : z₂ ^ 4 + ((a : ℂ) ^ 2 / 2) * z₂ ^ 2 + 3 / 8 * (a : ℂ) ^ 4 = 0 := by
    rw [eval_sexticQ] at hroot₂; linear_combination hroot₂
  have hsq_sq : (rate₂ ^ 2) ^ 2 = -((15 * Real.sqrt 5 / 8 : ℝ) : ℂ) ^ 2 * (a : ℂ) ^ 16 := by
    rw [show rate₂ ^ 2 = 15 / 8 * (a : ℂ) ^ 6 * (4 * z₂ ^ 2 + (a : ℂ) ^ 2) by
      dsimp [rate₂]; rw [mul_pow, cutSqrt_sq ha.ne', hderiv]
      linear_combination (4 * z₂ ^ 2 + (a : ℂ) ^ 2) * ((4 * z₂ ^ 2 - 5 * (a : ℂ) ^ 2) * hu_eq),
      mul_pow, show (4 * z₂ ^ 2 + (a : ℂ) ^ 2) ^ 2 = -(5 : ℂ) * (a : ℂ) ^ 4 by
        linear_combination 16 * hu_eq]
    push_cast; rw [div_pow, mul_pow, mul_pow, sq_sqrt_c (by norm_num)]; push_cast; ring
  have hor : rate₂ ^ 2 = I * ((15 * Real.sqrt 5 / 8 : ℝ) : ℂ) * (a : ℂ) ^ 8 ∨
      rate₂ ^ 2 = -I * ((15 * Real.sqrt 5 / 8 : ℝ) : ℂ) * (a : ℂ) ^ 8 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hsq_sq, mul_pow, mul_pow, I_sq]; ring)).imp id
      fun h ↦ by linear_combination h
  refine ⟨hconj, by rw [hconj, conj_re], hor, fun heq ↦ ?_⟩
  have h0 : rate₂.im = 0 := by have := congrArg im heq; rw [hconj, conj_im] at this; linarith
  have hsq_im0 : (rate₂ ^ 2).im = 0 := by rw [sq, mul_im, h0]; ring
  rcases hor with h | h <;> {
    have h' := congrArg im h
    simp only [hsq_im0, mul_assoc, neg_mul, neg_im, ← ofReal_pow, ← ofReal_mul, mul_im, I_re,
      I_im, ofReal_re, zero_mul, one_mul, zero_add] at h'
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5), pow_pos ha 8] }
private theorem eval_deriv_octicQ (a : ℝ) (w : ℂ) :
    ((octicQ a).derivative.map (algebraMap ℝ ℂ)).eval w =
      w * (6 * w ^ 4 + 2 * (a : ℂ) ^ 2 * w ^ 2 + 3 / 4 * (a : ℂ) ^ 4) := by
  rw [octicQ_def, derivative_add, derivative_add, derivative_add, derivative_C_mul,
    derivative_C_mul, derivative_C, derivative_X_pow, derivative_X_pow, derivative_X_pow]
  simp [coe_algebraMap]; ring
private theorem octic_scale_bounds_aux {u₁ : ℝ} {w u₂ : ℂ}
    (hu₁ : u₁ ∈ Set.Ioo (-33 / 50 : ℝ) (-13 / 20))
    (hp : u₁ ^ 3 + u₁ ^ 2 / 2 + 3 / 8 * u₁ + 5 / 16 = 0)
    (hu₂_eq : u₂ ^ 2 + ((u₁ + 1 / 2 : ℝ) : ℂ) * u₂ + ((u₁ ^ 2 + u₁ / 2 + 3 / 8 : ℝ) : ℂ) = 0)
    (hre_u : u₂.re = -(u₁ + 1 / 2) / 2)
    (him_u : u₂.im = -(Real.sqrt (4 * (u₁ ^ 2 + u₁ / 2 + 3 / 8) - (u₁ + 1 / 2) ^ 2) / 2))
    (hw_sq : w ^ 2 = u₂ * (u₂ - 1) * (6 * u₂ ^ 2 + 2 * u₂ + 3 / 4) ^ 2) :
    w.im ≠ 0 ∧ -2 < w.re := by
  let C₁ : ℝ := -35 / 16 * (6 * u₁ + 1); let C₀ : ℝ := -105 / 32 * (4 * u₁ ^ 2 + 2 * u₁ + 1)
  set U : ℂ := (u₁ : ℂ)
  have hpc : U ^ 3 + U ^ 2 / 2 + 3 / 8 * U + 5 / 16 = 0 := by
    have h := congrArg ofReal hp; push_cast at h; exact h
  have hu₂c : u₂ ^ 2 + (U + 1 / 2) * u₂ + (U ^ 2 + U / 2 + 3 / 8) = 0 := by simpa [U] using hu₂_eq
  have hw_lin : w ^ 2 = (C₀ : ℂ) + (C₁ : ℂ) * u₂ := by
    rw [hw_sq]; dsimp only [C₀, C₁]; push_cast
    linear_combination (-(288 * U ^ 4 - 288 * U ^ 3 * u₂ + 528 * U ^ 3 - 144 * U ^ 2 * u₂ +
      300 * U ^ 2 + 288 * U * u₂ ^ 3 - 240 * U * u₂ ^ 2 - 184 * U * u₂ + 192 * U -
      288 * u₂ ^ 4 + 240 * u₂ ^ 3 + 76 * u₂ ^ 2 - 48 * u₂ + 15) / 8) * hu₂c +
      (36 * U ^ 3 + 66 * U ^ 2 + 75 / 2 * U + u₂ * (48 * U + 1) + 51 / 4) * hpc
  let d := 4 * (u₁ ^ 2 + u₁ / 2 + 3 / 8) - (u₁ + 1 / 2) ^ 2
  have hd0 : 0 ≤ d := by dsimp [d]; nlinarith only [sq_nonneg (u₁ + 1 / 6)]
  have hβ1 : 134 / 100 < Real.sqrt d :=
    Real.lt_sqrt_of_sq_lt (by dsimp [d]; nlinarith only [hu₁.1, hu₁.2])
  have hβ2 : Real.sqrt d < 140 / 100 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [Real.sq_sqrt hd0]; dsimp [d]; nlinarith only [hu₁.1, hu₁.2])
  have hw_re_lt : (w ^ 2).re < -3 := by
    rw [hw_lin]; simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, hre_u]
    dsimp only [C₀, C₁]
    nlinarith only [show (29 / 60 : ℝ) < -(u₁ + 1 / 6) by linarith only [hu₁.2]]
  have hw_im_bd : -6 < (w ^ 2).im ∧ (w ^ 2).im < -3 := by
    have him : (w ^ 2).im = C₁ * (-(Real.sqrt d / 2)) := by rw [hw_lin]; simp [him_u, d]
    have hc1 : (63 / 10 : ℝ) < C₁ ∧ C₁ < 65 / 10 :=
      ⟨by dsimp [C₁]; linarith only [hu₁.2], by dsimp [C₁]; linarith only [hu₁.1]⟩
    exact ⟨by nlinarith only [him, hc1.1, hc1.2, hβ1, hβ2], by nlinarith only [him, hc1.1, hβ1]⟩
  have h2im : (w ^ 2).im = 2 * w.re * w.im := by rw [sq, mul_im]; ring
  refine ⟨fun h0 ↦ by rw [h0, mul_zero] at h2im; linarith only [hw_im_bd.2, h2im],
    not_le.mp fun hle ↦ ?_⟩
  have hid : 4 * w.re ^ 2 * (w.re ^ 2 - (w ^ 2).re) = ((w ^ 2).im) ^ 2 := by
    rw [show (w ^ 2).re = w.re ^ 2 - w.im ^ 2 by rw [sq, mul_re]; ring, h2im]; ring
  nlinarith only [hid, show (112 : ℝ) ≤ 4 * w.re ^ 2 * (w.re ^ 2 - (w ^ 2).re) by
    nlinarith only [show (4 : ℝ) ≤ w.re ^ 2 by nlinarith only [hle], hw_re_lt],
    hw_im_bd.1, hw_im_bd.2]
/-- Octic factorization and distinct relaxation scales (`r₁` real `< -2 a^6`, `r₂` non-real). -/
theorem octicQ_factor_roots_and_scales {a : ℝ} (ha : 0 < a) :
    ∃ (u₁ : ℝ) (z₁ z₂ z₃ : ℂ), u₁ ∈ Set.Ioo (-33 / 50 : ℝ) (-13 / 20) ∧ z₁.im < 0 ∧
      z₁.re = 0 ∧ z₂.im < 0 ∧ z₃ = -starRingEnd ℂ z₂ ∧ z₁ ∉ Complex.ofReal '' Set.Icc (-a) a ∧
      z₂ ∉ Complex.ofReal '' Set.Icc (-a) a ∧ z₃ ∉ Complex.ofReal '' Set.Icc (-a) a ∧
      (∀ z : ℂ, ((octicQ a).map (algebraMap ℝ ℂ)).eval z =
        (z ^ 2 - z₁ ^ 2) * (z ^ 2 - z₂ ^ 2) * (z ^ 2 - z₃ ^ 2)) ∧
      let r₁ := ((octicQ a).derivative.map (algebraMap ℝ ℂ)).eval z₁ * cutSqrt a z₁
      let r₂ := ((octicQ a).derivative.map (algebraMap ℝ ℂ)).eval z₂ * cutSqrt a z₂
      let r₃ := ((octicQ a).derivative.map (algebraMap ℝ ℂ)).eval z₃ * cutSqrt a z₃
      r₁.im = 0 ∧ r₁.re < -2 * a ^ 6 ∧ r₃ = starRingEnd ℂ r₂ ∧ r₂.im ≠ 0 ∧ r₁.re ≠ r₂.re := by
  let p : ℝ → ℝ := fun u ↦ u ^ 3 + u ^ 2 / 2 + 3 / 8 * u + 5 / 16
  obtain ⟨u₁, hm, hz⟩ := intermediate_value_Icc (by norm_num : (-33 / 50 : ℝ) ≤ -13 / 20)
    (by fun_prop : Continuous p).continuousOn (⟨by dsimp [p]; norm_num, by dsimp [p]; norm_num⟩ :
      (0 : ℝ) ∈ Set.Icc (p (-33 / 50)) (p (-13 / 20)))
  have hu₁_zero : u₁ ^ 3 + u₁ ^ 2 / 2 + 3 / 8 * u₁ + 5 / 16 = 0 := hz
  have hu₁_oo : u₁ ∈ Set.Ioo (-33 / 50 : ℝ) (-13 / 20) :=
    ⟨hm.1.lt_of_ne' fun h ↦ by subst h; simp only [p] at hz; norm_num at hz,
     hm.2.lt_of_ne fun h ↦ by subst h; simp only [p] at hz; norm_num at hz⟩
  have hscale_gt : 2 < Real.sqrt (-u₁) * Real.sqrt (1 - u₁) * (6 * u₁ ^ 2 + 2 * u₁ + 3 / 4) := by
    have hp : 397 / 200 < 6 * u₁ ^ 2 + 2 * u₁ + 3 / 4 := by
      nlinarith only [show (29 / 60 : ℝ) < -(u₁ + 1 / 6) by linarith only [hu₁_oo.2]]
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by positivity) (by linarith)) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hu₁_oo.2]),
      Real.sq_sqrt (by linarith only [hu₁_oo.2])]; nlinarith only [hu₁_oo.1, hu₁_oo.2, hp]
  let b := u₁ + 1 / 2; let c := u₁ ^ 2 + u₁ / 2 + 3 / 8
  have hdisc : 0 < 4 * c - b ^ 2 := by dsimp [b, c]; nlinarith only [sq_nonneg (u₁ + 1 / 6)]
  let β := Real.sqrt (4 * c - b ^ 2) / 2; let α := -b / 2
  have hρ_sq : α ^ 2 + β ^ 2 = c := by dsimp [α, β]; linear_combination Real.sq_sqrt hdisc.le / 4
  obtain ⟨z₂, hz₂_im, hz₂_sq⟩ := exists_scaled_sqrt_sub_I ha (α := α) (β := β) (ρ := Real.sqrt c)
    (div_pos (Real.sqrt_pos.mpr hdisc) two_pos)
    (by rw [Real.sq_sqrt (by linarith only [hρ_sq, sq_nonneg α, sq_nonneg β]), hρ_sq])
    (Real.sqrt_nonneg _)
  let y₁ := a * Real.sqrt (-u₁); let z₁ : ℂ := -I * (y₁ : ℂ); let z₃ : ℂ := -starRingEnd ℂ z₂
  let u₂ : ℂ := (α : ℂ) - I * (β : ℂ); let u₃ : ℂ := (α : ℂ) + I * (β : ℂ)
  have hz₁_sq : z₁ ^ 2 = (a : ℂ) ^ 2 * (u₁ : ℂ) := by
    dsimp [z₁, y₁]; rw [mul_pow, neg_sq, I_sq, ← ofReal_pow, mul_pow,
      Real.sq_sqrt (by linarith only [hu₁_oo.2] : 0 ≤ -u₁)]; push_cast; ring
  have hρ_c : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 = (c : ℂ) := by exact_mod_cast hρ_sq
  have hb_α : (b : ℂ) = -2 * (α : ℂ) := by dsimp [α]; push_cast; ring
  have hu₂_eq : u₂ ^ 2 + (b : ℂ) * u₂ + (c : ℂ) = 0 := by
    dsimp [u₂]; rw [hb_α]; linear_combination -hρ_c + (β : ℂ) ^ 2 * I_sq
  have hfac (z : ℂ) : ((octicQ a).map (algebraMap ℝ ℂ)).eval z =
      (z ^ 2 - z₁ ^ 2) * (z ^ 2 - z₂ ^ 2) * (z ^ 2 - z₃ ^ 2) := by
    have hp0 : (u₁ : ℂ) ^ 3 + (u₁ : ℂ) ^ 2 / 2 + 3 / 8 * (u₁ : ℂ) + 5 / 16 = 0 := by
      have h := congrArg ofReal hu₁_zero; push_cast at h; exact h
    have hz₃_sq : z₃ ^ 2 = (a : ℂ) ^ 2 * u₃ := by
      rw [show z₃ = -starRingEnd ℂ z₂ from rfl, neg_sq, ← map_pow, hz₂_sq]; simp [u₃]
    rw [eval_octicQ, hz₁_sq, hz₂_sq, hz₃_sq, mul_assoc (z ^ 2 - _), show (z ^ 2 - (a : ℂ) ^ 2 *
      u₂) * (z ^ 2 - (a : ℂ) ^ 2 * u₃) = z ^ 4 + (b : ℂ) * (a : ℂ) ^ 2 * z ^ 2 + (c : ℂ) *
      (a : ℂ) ^ 4 by dsimp [u₂, u₃]; rw [hb_α]; linear_combination (a : ℂ) ^ 4 * (hρ_c -
      (β : ℂ) ^ 2 * I_sq)]
    dsimp [b, c]; push_cast; linear_combination (a : ℂ) ^ 6 * hp0
  have hy₁_pos : 0 < y₁ := mul_pos ha (Real.sqrt_pos.mpr (by linarith only [hu₁_oo.2]))
  have hz₁_im : z₁.im < 0 := by simp [z₁, hy₁_pos]
  refine ⟨u₁, z₁, z₂, z₃, hu₁_oo, hz₁_im, by simp [z₁], hz₂_im, rfl, notMem_cut_of_im_ne
    hz₁_im.ne, notMem_cut_of_im_ne hz₂_im.ne, notMem_cut_of_im_ne (by simp [z₃, hz₂_im.ne]),
    hfac, ?_⟩; intro r₁ r₂ r₃
  have hcs₁ : cutSqrt a (-I * (y₁ : ℂ)) = -I * (Real.sqrt (y₁ ^ 2 + a ^ 2) : ℂ) := by
    have hsq1 : (Real.sqrt (y₁ ^ 2 + a ^ 2) : ℂ) ^ 2 = ((y₁ ^ 2 + a ^ 2 : ℝ) : ℂ) :=
      sq_sqrt_c (by positivity)
    have hsq : cutSqrt a (-I * (y₁ : ℂ)) ^ 2 = (-I * (Real.sqrt (y₁ ^ 2 + a ^ 2) : ℂ)) ^ 2 := by
      rw [cutSqrt_sq ha.ne', mul_pow, mul_pow, neg_sq, I_sq, hsq1]
      push_cast; ring
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun heq ↦ ?_
    have him := im_cutSqrt_sub_mul_I_neg (lam := 0) ha hy₁_pos
    rw [show (-I * (y₁ : ℂ)) = -(I * (y₁ : ℂ)) by ring] at heq
    rw [ofReal_zero, zero_sub, heq] at him; simp at him
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < y₁ ^ 2 + a ^ 2)]
  have hr₁_eq : r₁ = -((a ^ 6 * (Real.sqrt (-u₁) * Real.sqrt (1 - u₁) *
      (6 * u₁ ^ 2 + 2 * u₁ + 3 / 4)) : ℝ) : ℂ) := by
    have hrt : y₁ * Real.sqrt (y₁ ^ 2 + a ^ 2) = a ^ 2 * (Real.sqrt (-u₁) * Real.sqrt (1 - u₁)) :=
      by rw [show y₁ ^ 2 + a ^ 2 = a ^ 2 * (1 - u₁) by
        dsimp [y₁]; rw [mul_pow, Real.sq_sqrt (by linarith only [hu₁_oo.2])]; ring,
        Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]; dsimp [y₁]; ring
    have hrtc : (y₁ : ℂ) * (Real.sqrt (y₁ ^ 2 + a ^ 2) : ℂ) =
        (a : ℂ) ^ 2 * ((Real.sqrt (-u₁) : ℂ) * (Real.sqrt (1 - u₁) : ℂ)) := by
      have h := congrArg ofReal hrt; push_cast at h; exact h
    dsimp [r₁]; rw [eval_deriv_octicQ, show z₁ = -I * (y₁ : ℂ) from rfl, hcs₁,
      show (-I * (y₁ : ℂ)) ^ 4 = ((-I * (y₁ : ℂ)) ^ 2) ^ 2 by ring,
      show ((-I * (y₁ : ℂ)) ^ 2) = z₁ ^ 2 from rfl, hz₁_sq]
    push_cast; ring_nf; rw [I_sq]
    linear_combination -(a : ℂ) ^ 4 * (6 * (u₁ : ℂ) ^ 2 + 2 * (u₁ : ℂ) + 3 / 4) * hrtc
  have hr₁_re : r₁.re < -2 * a ^ 6 := by
    rw [hr₁_eq, neg_re, ofReal_re]; nlinarith only [hscale_gt, pow_pos ha 6]
  set w : ℂ := r₂ / (a : ℂ) ^ 6; have haC := ofReal_ne0 ha.ne'
  have hw_sq : w ^ 2 = u₂ * (u₂ - 1) * (6 * u₂ ^ 2 + 2 * u₂ + 3 / 4) ^ 2 := by
    dsimp [w, r₂]; rw [div_pow, mul_pow, eval_deriv_octicQ, mul_pow, cutSqrt_sq ha.ne',
      show z₂ ^ 4 = (z₂ ^ 2) ^ 2 by ring, hz₂_sq]; field_simp [haC]; dsimp [u₂]; ring
  obtain ⟨hw_im, hw_re⟩ := octic_scale_bounds_aux hu₁_oo hu₁_zero (by simpa [b, c] using hu₂_eq)
    (by simp [u₂, α, b]) (by simp [u₂, β, b, c]) hw_sq
  have hrw : r₂ = ((a ^ 6 : ℝ) : ℂ) * w := by dsimp [w]; push_cast; field_simp [haC]
  exact ⟨by rw [hr₁_eq, neg_im, ofReal_im, neg_zero], hr₁_re,
    charVectorField_neg_conj (octicQ a) ha (notMem_cut_of_im_ne hz₂_im.ne)
      fun w ↦ by rw [eval_deriv_octicQ, eval_deriv_octicQ]; ring,
    by rw [hrw, im_ofReal_mul]; exact mul_ne_zero (pow_ne_zero 6 ha.ne') hw_im,
    by rw [hrw, re_ofReal_mul]; nlinarith only [hr₁_re, hw_re, pow_pos ha 6]⟩

/-! ### Appendix B: Divided-difference integral and flow derivative identity -/

/-- Auxiliary kernel `Q(ζ) Q(ζ') (a^2 - ζ ζ' + √(ζ^2-a^2) √(ζ'^2-a^2)) / (ζ - ζ')^2`. -/
noncomputable def appendixBH (Q : ℝ[X]) (a : ℝ) (ζ ζ' : ℂ) : ℂ :=
  (Q.map (algebraMap ℝ ℂ)).eval ζ * (Q.map (algebraMap ℝ ℂ)).eval ζ' *
    ((a : ℂ) ^ 2 - ζ * ζ' + cutSqrt a ζ * cutSqrt a ζ') / (ζ - ζ') ^ 2
/-- Unfolding identity for `appendixBH`. -/
theorem appendixBH_def (Q : ℝ[X]) (a : ℝ) : appendixBH Q a = fun ζ ζ' ↦
    (Q.map (algebraMap ℝ ℂ)).eval ζ * (Q.map (algebraMap ℝ ℂ)).eval ζ' *
      ((a : ℂ) ^ 2 - ζ * ζ' + cutSqrt a ζ * cutSqrt a ζ') / (ζ - ζ') ^ 2 := (rfl)
/-- Pointwise evaluation formula for `appendixBH`. -/
@[simp] theorem appendixBH_apply (Q : ℝ[X]) (a : ℝ) (ζ ζ' : ℂ) : appendixBH Q a ζ ζ' =
    (Q.map (algebraMap ℝ ℂ)).eval ζ * (Q.map (algebraMap ℝ ℂ)).eval ζ' *
      ((a : ℂ) ^ 2 - ζ * ζ' + cutSqrt a ζ * cutSqrt a ζ') / (ζ - ζ') ^ 2 := (rfl)
/-- Integrand `2 Q(ζ)√(ζ^2-a^2) Q(ζ')√(ζ'^2-a^2) ∂_ζ ∂_{ζ'} ((G_W(ζ)-G_W(ζ'))/(ζ-ζ'))`. -/
noncomputable def appendixBIntegrand (Vp Q : ℝ[X]) (a : ℝ) (ζ ζ' : ℂ) : ℂ :=
  2 * charVectorField Q a ζ * charVectorField Q a ζ' * deriv (fun w' ↦ deriv (fun w ↦
    (oneCutEquilibriumResolvent Vp Q a w - oneCutEquilibriumResolvent Vp Q a w') /
      (w - w')) ζ) ζ'
/-- Unfolding identity for `appendixBIntegrand`. -/
theorem appendixBIntegrand_def (Vp Q : ℝ[X]) (a : ℝ) : appendixBIntegrand Vp Q a = fun ζ ζ' ↦
    2 * charVectorField Q a ζ * charVectorField Q a ζ' * deriv (fun w' ↦ deriv (fun w ↦
      (oneCutEquilibriumResolvent Vp Q a w - oneCutEquilibriumResolvent Vp Q a w') /
        (w - w')) ζ) ζ' := (rfl)
/-- Pointwise evaluation formula for `appendixBIntegrand`. -/
@[simp] theorem appendixBIntegrand_apply (Vp Q : ℝ[X]) (a : ℝ) (ζ ζ' : ℂ) :
    appendixBIntegrand Vp Q a ζ ζ' = 2 * charVectorField Q a ζ * charVectorField Q a ζ' *
      deriv (fun w' ↦ deriv (fun w ↦ (oneCutEquilibriumResolvent Vp Q a w -
        oneCutEquilibriumResolvent Vp Q a w') / (w - w')) ζ) ζ' := (rfl)
/-- Quartic remainder function `f(ζ, ζ')` in the divided-difference flow identity. -/
noncomputable def quarticAppendixBF (a : ℝ) (ζ ζ' : ℂ) : ℂ :=
  ((quarticQ a).map (algebraMap ℝ ℂ)).eval ζ * ((quarticQ a).map (algebraMap ℝ ℂ)).eval ζ' *
    cutSqrt a ζ * cutSqrt a ζ' * (ζ / cutSqrt a ζ + ζ' / cutSqrt a ζ' - 2)
/-- Unfolding identity for `quarticAppendixBF`. -/
theorem quarticAppendixBF_def (a : ℝ) : quarticAppendixBF a = fun ζ ζ' ↦
    ((quarticQ a).map (algebraMap ℝ ℂ)).eval ζ * ((quarticQ a).map (algebraMap ℝ ℂ)).eval ζ' *
      cutSqrt a ζ * cutSqrt a ζ' * (ζ / cutSqrt a ζ + ζ' / cutSqrt a ζ' - 2) := (rfl)
/-- Pointwise evaluation formula for `quarticAppendixBF`. -/
@[simp] theorem quarticAppendixBF_apply (a : ℝ) (ζ ζ' : ℂ) : quarticAppendixBF a ζ ζ' =
    ((quarticQ a).map (algebraMap ℝ ℂ)).eval ζ * ((quarticQ a).map (algebraMap ℝ ℂ)).eval ζ' *
      cutSqrt a ζ * cutSqrt a ζ' * (ζ / cutSqrt a ζ + ζ' / cutSqrt a ζ' - 2) := (rfl)
/-- Explicit formula for the convolution integrand in terms of `G_W` and `G_W'`. -/
theorem appendixBIntegrand_eq (Vp Q : ℝ[X]) {a : ℝ} (ha : 0 < a) {ζ ζ' : ℂ} (hne : ζ ≠ ζ')
    (hζ : ζ ∉ Complex.ofReal '' Set.Icc (-a) a) (hζ' : ζ' ∉ Complex.ofReal '' Set.Icc (-a) a) :
    let G := oneCutEquilibriumResolvent Vp Q a
    let G' := fun w ↦ (Vp.derivative.map (algebraMap ℝ ℂ)).eval w -
      ((Q.derivative.map (algebraMap ℝ ℂ)).eval w * cutSqrt a w +
        (Q.map (algebraMap ℝ ℂ)).eval w * (w / cutSqrt a w))
    appendixBIntegrand Vp Q a ζ ζ' = 2 * charVectorField Q a ζ * charVectorField Q a ζ' *
        ((G' ζ + G' ζ') * (ζ - ζ') - 2 * (G ζ - G ζ')) / (ζ - ζ') ^ 3 := by
  intro G G'
  have hG {w : ℂ} (hw : w ∉ ofReal '' Set.Icc (-a) a) : HasDerivAt G (G' w) w :=
    ((eval_poly_hasDerivAt Vp w).sub (hasDerivAt_charVectorField Q ha hw)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by
        simp [G, oneCutEquilibriumResolvent_def, charVectorField_def])
  have hev : (fun w' ↦ deriv (fun w ↦ (G w - G w') / (w - w')) ζ) =ᶠ[𝓝 ζ'] fun w' ↦
      (G' ζ * (ζ - w') - (G ζ - G w')) / (ζ - w') ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hne.symm] with w' hw'
    have hd : HasDerivAt (fun w ↦ (G w - G w') / (w - w'))
        ((G' ζ * (ζ - w') - (G ζ - G w') * 1) / (ζ - w') ^ 2) ζ :=
      ((hG hζ).sub_const _).div ((hasDerivAt_id ζ).sub_const w') (sub_ne_zero.mpr hw'.symm)
    rw [hd.deriv]; ring
  let d := (hasDerivAt_const ζ' ζ).sub (hasDerivAt_id ζ')
  have hnum : HasDerivAt (fun w' ↦ G' ζ * (ζ - w') - (G ζ - G w')) (G' ζ' - G' ζ) ζ' :=
    ((d.const_mul (G' ζ)).sub ((hasDerivAt_const ζ' (G ζ)).sub (hG hζ'))).congr_deriv (by ring)
  have hden : HasDerivAt (fun w' ↦ (ζ - w') ^ 2) (-2 * (ζ - ζ')) ζ' :=
    (d.pow 2).congr_deriv (by simp)
  rw [appendixBIntegrand_apply,
    ((hnum.div hden (pow_ne_zero 2 (sub_ne_zero.mpr hne))).congr_of_eventuallyEq hev).deriv]
  field_simp [sub_ne_zero.mpr hne]; ring
/-- Time derivative of `appendixBH Q a (ζ s) (ζ' s)` along backward characteristic flows. -/
theorem hasDerivAt_appendixBH_flow (Q : ℝ[X]) {a : ℝ} (ha : 0 < a) {ζ ζ' : ℝ → ℂ} {s : ℝ}
    (hζ_not : ζ s ∉ Complex.ofReal '' Set.Icc (-a) a) (hζ'_not : ζ' s ∉ Complex.ofReal ''
      Set.Icc (-a) a) (hne : ζ s ≠ ζ' s) (hζ : HasDerivAt ζ (-charVectorField Q a (ζ s)) s)
    (hζ' : HasDerivAt ζ' (-charVectorField Q a (ζ' s)) s) :
    let v₁ := ζ s; let v₂ := ζ' s; let q₁ := (Q.map (algebraMap ℝ ℂ)).eval v₁
    let q₂ := (Q.map (algebraMap ℝ ℂ)).eval v₂
    let q₁' := (Q.derivative.map (algebraMap ℝ ℂ)).eval v₁
    let q₂' := (Q.derivative.map (algebraMap ℝ ℂ)).eval v₂
    let s₁ := cutSqrt a v₁; let s₂ := cutSqrt a v₂
    HasDerivAt (fun u ↦ appendixBH Q a (ζ u) (ζ' u)) (((-q₁' * q₁ * s₁ * q₂ - q₁ * q₂' * q₂ * s₂)
      * ((a : ℂ) ^ 2 - v₁ * v₂ + s₁ * s₂) * (v₁ - v₂) + q₁ * q₂ * ((q₁ * s₁ * v₂ - q₁ * v₁ * s₂
        + q₂ * s₂ * v₁ - q₂ * v₂ * s₁) * (v₁ - v₂) + 2 * ((a : ℂ) ^ 2 - v₁ * v₂ + s₁ * s₂) *
        (q₁ * s₁ - q₂ * s₂))) / (v₁ - v₂) ^ 3) s := by
  intro v₁ v₂ q₁ q₂ q₁' q₂' s₁ s₂
  have hQ {γ : ℝ → ℂ} {v : ℂ} (hv : γ s = v) (hγ : HasDerivAt γ (-charVectorField Q a v) s) :=
    ((eval_poly_hasDerivAt Q v).scomp_of_eq s hγ hv.symm).congr_deriv (smul_eq_mul _ _)
  have hS {γ : ℝ → ℂ} {v : ℂ} (hn : v ∉ ofReal '' Set.Icc (-a) a) (hv : γ s = v)
      (hγ : HasDerivAt γ (-charVectorField Q a v) s) : HasDerivAt (fun u ↦ cutSqrt a (γ u))
        ((-charVectorField Q a v) * (v / cutSqrt a v)) s := by
    simpa [smul_eq_mul, Function.comp_def] using
      (hasDerivAt_cutSqrt_of_notMem_Icc ha hn).scomp_of_eq s hγ hv.symm
  refine ((((hQ rfl hζ).mul (hQ rfl hζ')).mul (((hasDerivAt_const s ((a : ℂ) ^ 2)).sub
    (hζ.mul hζ')).add ((hS hζ_not rfl hζ).mul (hS hζ'_not rfl hζ')))).div ((hζ.sub hζ').pow 2)
    (pow_ne_zero 2 (sub_ne_zero.mpr hne)) |>.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (appendixBH_apply Q a _ _).symm)).congr_deriv ?_
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
    charVectorField_def]
  dsimp only [v₁, v₂, q₁, q₂, q₁', q₂', s₁, s₂]
  field_simp [cutSqrt_ne_zero_of_notMem_Icc ha hζ_not, cutSqrt_ne_zero_of_notMem_Icc ha hζ'_not,
    sub_ne_zero.mpr hne]; ring
/-- Harmonic divided-difference identity: `appendixBIntegrand = d/ds appendixBH` (`f = 0`). -/
theorem appendixB_harmonic_identity {a : ℝ} (ha : 0 < a) {ζ ζ' : ℝ → ℂ} {s : ℝ}
    (hζ_not : ζ s ∉ Complex.ofReal '' Set.Icc (-a) a) (hζ'_not : ζ' s ∉ Complex.ofReal ''
      Set.Icc (-a) a) (hne : ζ s ≠ ζ' s) (hζ : HasDerivAt ζ (-charVectorField 1 a (ζ s)) s)
    (hζ' : HasDerivAt ζ' (-charVectorField 1 a (ζ' s)) s) : appendixBIntegrand Polynomial.X 1 a
      (ζ s) (ζ' s) = deriv (fun u ↦ appendixBH 1 a (ζ u) (ζ' u)) s := by
  rw [appendixBIntegrand_eq Polynomial.X 1 ha hne hζ_not hζ'_not,
    (hasDerivAt_appendixBH_flow 1 ha hζ_not hζ'_not hne hζ hζ').deriv]
  simp [charVectorField_def, oneCutEquilibriumResolvent_def]
  field_simp [cutSqrt_ne_zero_of_notMem_Icc ha hζ_not, cutSqrt_ne_zero_of_notMem_Icc ha hζ'_not,
    sub_ne_zero.mpr hne]; ring_nf; simp [cutSqrt_sq ha.ne' (ζ s), cutSqrt_sq ha.ne' (ζ' s)]; ring
/-- Quartic divided-difference identity with `-f` sign (repairing `+f` in source). -/
theorem appendixB_quartic_identity {a : ℝ} (ha : 0 < a) {ζ ζ' : ℝ → ℂ} {s : ℝ}
    (hζ_not : ζ s ∉ Complex.ofReal '' Set.Icc (-a) a) (hζ'_not : ζ' s ∉ Complex.ofReal ''
      Set.Icc (-a) a) (hne : ζ s ≠ ζ' s) (hζ : HasDerivAt ζ (-charVectorField (quarticQ a) a
      (ζ s)) s) (hζ' : HasDerivAt ζ' (-charVectorField (quarticQ a) a (ζ' s)) s) :
    appendixBIntegrand (Polynomial.X ^ 3) (quarticQ a) a (ζ s) (ζ' s) =
      deriv (fun u ↦ appendixBH (quarticQ a) a (ζ u) (ζ' u)) s -
        quarticAppendixBF a (ζ s) (ζ' s) := by
  rw [appendixBIntegrand_eq (X ^ 3) (quarticQ a) ha hne hζ_not hζ'_not,
    (hasDerivAt_appendixBH_flow (quarticQ a) ha hζ_not hζ'_not hne hζ hζ').deriv,
    quarticAppendixBF_apply]; simp only [charVectorField_def, oneCutEquilibriumResolvent_def,
    eval_quarticQ, eval_deriv_quarticQ]; simp [coe_algebraMap]
  field_simp [cutSqrt_ne_zero_of_notMem_Icc ha hζ_not, cutSqrt_ne_zero_of_notMem_Icc ha hζ'_not,
    sub_ne_zero.mpr hne]; ring_nf; simp [cutSqrt_sq ha.ne' (ζ s), cutSqrt_sq ha.ne' (ζ' s)]; ring
/-- Sign repair: `+f` fails since `quarticAppendixBF 1 2 3 ≠ 0`. -/
theorem appendixB_quartic_sign_repair : (∀ a ζ ζ' H' : ℂ, quarticAppendixBF a.re ζ ζ' ≠ 0 →
      H' - quarticAppendixBF a.re ζ ζ' ≠ H' + quarticAppendixBF a.re ζ ζ') ∧
    quarticAppendixBF 1 (2 : ℂ) (3 : ℂ) ≠ 0 := by
  refine ⟨fun a ζ ζ' H' hf h ↦ hf (by linear_combination -h / 2), ?_⟩
  have h2 : cutSqrt 1 (2 : ℂ) = (Real.sqrt 3 : ℂ) := by
    simpa [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] using cutSqrt_ofReal_gt one_pos one_lt_two
  have h3 : cutSqrt 1 (3 : ℂ) = (Real.sqrt 8 : ℂ) := by
    simpa [show (3 : ℝ) ^ 2 - 1 = 8 by norm_num] using
      cutSqrt_ofReal_gt one_pos (by norm_num : (1 : ℝ) < 3)
  rw [quarticAppendixBF_apply, eval_quarticQ, eval_quarticQ, h2, h3]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num))
    (ofReal_ne0 (by positivity))) (ofReal_ne0 (by positivity))) fun h0 ↦ ?_
  have hre := congrArg Complex.re h0; simp at hre
  linarith [(one_lt_div (Real.sqrt_pos.mpr (by norm_num))).mpr ((Real.sqrt_lt' (by norm_num)).mpr
    (by norm_num : (3 : ℝ) < 2 ^ 2)), (one_lt_div (Real.sqrt_pos.mpr (by norm_num))).mpr
    ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (8 : ℝ) < 3 ^ 2))]
end Papers.arxiv_2511_05727
