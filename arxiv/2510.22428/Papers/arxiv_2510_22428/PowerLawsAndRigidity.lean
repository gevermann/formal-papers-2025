module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Papers.arxiv_2510_22428.RegularityAndDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Power-Law Converse, Delay-ODE Characterization, and Elasticity Rigidity

Formalization of the power-law converse (Remark 4.7, `rem:converse-power`), the non-injectivity
of $\lambda(p)$, the exact causal delay-differential equivalence and first-derivative identity for
GSP, Step 4 of Theorem 4.1 (`thm:GSP`) and Remark 4.3 (`rem:weaker`) under vanishing weighted
elasticity variance, and non-vacuity of the standing scale-free GSP hypotheses
(`arXiv:2510.22428`).

## Main declarations
- `tendsto_powerLaw_zero`, `xBar_powerLaw`, `yBar_powerLaw`, `hasGeometricScaling_powerLaw`,
  `hasScaleFreeGSP_powerLaw`: boundary behavior, exact centroid formulas, and GSP verification
  for $f(x) = A x^p$ (Remark 4.7, `rem:converse-power`).
- `not_injOn_powerLawLambda`, `two_distinct_powerLaws_same_lambda`: non-injectivity of
  $\lambda(p)$ on $(0, \infty)$ and existence of distinct power laws sharing the same
  $\lambda < 1/2$.
- `hasGeometricScaling_iff_delayODE`, `elasticity_xBar_of_hasScaleFreeGSP`: exact delay-ODE
  characterization and first-derivative identity for GSP (explaining the missing discrepancy
  term in Eq. (4.8), `eq:WM-sup`, of Lemma 4.6, `lem:wm-var`).
- `rigidity_of_vanishing_elasticity_variance`, `eq_mul_rpow_of_elasticity_const`,
  `standingHypotheses_nonvacuous`: Step 4 rigidity under vanishing elasticity variance and
  non-vacuity of the standing scale-free GSP hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2510_22428

open Filter MeasureTheory Set
open scoped Topology

section PowerLawConverse

private lemma tendsto_rpow_nhdsWithin_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ p) (nhds 0) (nhds ((0 : ℝ) ^ p)) :=
    (Real.continuous_rpow_const hp.le).continuousAt.tendsto
  rw [Real.zero_rpow hp.ne'] at h1
  exact h1.mono_left nhdsWithin_le_nhds

private lemma integral_rpow_of_pos_exp {r a : ℝ} (hr : -1 < r) :
    ∫ x in (0 : ℝ)..a, x ^ r = a ^ (r + 1) / (r + 1) := by
  rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

/-- Right-hand limit $f(0^+) = 0$ for a power law $f(x) = A x^p$ with $p > 0$. -/
theorem tendsto_powerLaw_zero (A : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ A * x ^ p) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  simpa using (tendsto_const_nhds (x := A)).mul (tendsto_rpow_nhdsWithin_zero hp)

/-- Smoothness ($C^\infty$) of $f(x) = A x^p$ on $(0, \infty)$. -/
theorem contDiffOn_powerLaw (A p : ℝ) (n : ℕ∞) :
    ContDiffOn ℝ n (fun x : ℝ ↦ A * x ^ p) (Ioi 0) :=
  contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne (fun _ hx ↦ ne_of_gt hx))

/-- Strict positivity of $f(x) = A x^p$ on $(0, \infty)$ for $A > 0$. -/
theorem powerLaw_pos {A : ℝ} (hA : 0 < A) (p : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < A * x ^ p :=
  mul_pos hA (Real.rpow_pos_of_pos hx p)

/-- Constant elasticity $E(x) = p$ for $f(x) = A x^p$ ($A \ne 0$, $x > 0$). -/
theorem elasticity_powerLaw {A : ℝ} (hA : A ≠ 0) (p : ℝ) {x : ℝ} (hx : 0 < x) :
    elasticity (fun t : ℝ ↦ A * t ^ p) x = p := by
  have hd : HasDerivAt (fun t : ℝ ↦ A * t ^ p) (A * (p * x ^ (p - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul A
  rw [elasticity_def, hd.deriv]
  have hxp_ne : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
  have hsub : x * x ^ (p - 1) = x ^ p := by
    calc
      x * x ^ (p - 1) = x ^ (1 : ℝ) * x ^ (p - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (p - 1)) := (Real.rpow_add hx 1 (p - 1)).symm
      _ = x ^ p := by ring_nf
  calc
    x * (A * (p * x ^ (p - 1))) / (A * x ^ p)
      = (A * p * (x * x ^ (p - 1))) / (A * x ^ p) := by ring
    _ = (A * p * x ^ p) / (A * x ^ p) := by rw [hsub]
    _ = p := by field_simp

/-- Primitive $F(a) = \frac{A a^{p+1}}{p+1}$ for $f(x) = A x^p$ ($p > 0$). -/
theorem fnF_powerLaw (A : ℝ) {p a : ℝ} (hp : 0 < p) :
    fnF (fun x : ℝ ↦ A * x ^ p) a = A * a ^ (p + 1) / (p + 1) := by
  rw [fnF_def, intervalIntegral.integral_const_mul, integral_rpow_of_pos_exp (by linarith)]
  ring

/-- First moment primitive $H(a) = \frac{A a^{p+2}}{p+2}$ for $f(x) = A x^p$ ($p > 0$, $a > 0$). -/
theorem fnH_powerLaw (A : ℝ) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    fnH (fun x : ℝ ↦ A * x ^ p) a = A * a ^ (p + 2) / (p + 2) := by
  rw [fnH_def]
  have h_congr : (∫ x in (0 : ℝ)..a, x * (A * x ^ p)) =
      A * ∫ x in (0 : ℝ)..a, x ^ (p + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le ha.le] at hx
    rw [Real.rpow_add hx.1, Real.rpow_one]
    ring
  have hexp : p + 1 + 1 = p + 2 := by ring
  rw [h_congr, integral_rpow_of_pos_exp (by linarith), hexp]
  ring

/-- Second power primitive $G(a) = \frac{A^2 a^{2p+1}}{2p+1}$ for $f(x) = A x^p$
($p > 0$, $a > 0$). -/
theorem fnG_powerLaw (A : ℝ) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    fnG (fun x : ℝ ↦ A * x ^ p) a = A ^ 2 * a ^ (2 * p + 1) / (2 * p + 1) := by
  rw [fnG_def]
  have h_congr : (∫ x in (0 : ℝ)..a, (A * x ^ p) ^ 2) =
      A ^ 2 * ∫ x in (0 : ℝ)..a, x ^ (2 * p) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le ha.le] at hx
    have h2p : (x ^ p) ^ 2 = x ^ (2 * p) := by
      have : ((x : ℝ) ^ p) ^ (2 : ℕ) = x ^ (p * (2 : ℕ)) :=
        (Real.rpow_natCast (x ^ p) 2).symm ▸ (Real.rpow_mul hx.1.le p 2).symm
      simpa [mul_comm p 2] using this
    rw [mul_pow, h2p]
  rw [h_congr, integral_rpow_of_pos_exp (by linarith)]
  ring

/-- Subgraph centroid abscissa $\bar x(a) = \frac{p+1}{p+2} a$ for $f(x) = A x^p$
($A \ne 0$, $p > 0$, $a > 0$). -/
theorem xBar_powerLaw {A p a : ℝ} (hA : A ≠ 0) (hp : 0 < p) (ha : 0 < a) :
    xBar (fun x : ℝ ↦ A * x ^ p) a = ((p + 1) / (p + 2)) * a := by
  rw [xBar_def, fnH_powerLaw A hp ha, fnF_powerLaw A hp]
  have hp1 : p + 1 ≠ 0 := by linarith
  have hp2 : p + 2 ≠ 0 := by linarith
  have hap : a ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos ha (p + 1)).ne'
  have hap2 : a ^ (p + 2) = a ^ (p + 1) * a := by
    calc
      a ^ (p + 2) = a ^ ((p + 1) + 1) := by ring_nf
      _ = a ^ (p + 1) * a ^ (1 : ℝ) := Real.rpow_add ha (p + 1) 1
      _ = a ^ (p + 1) * a := by rw [Real.rpow_one]
  rw [hap2]
  field_simp

/-- Subgraph centroid height $\bar y(a) = \frac{p+1}{2(2p+1)} A a^p$ for $f(x) = A x^p$
($A \ne 0$, $p > 0$, $a > 0$). -/
theorem yBar_powerLaw {A p a : ℝ} (hA : A ≠ 0) (hp : 0 < p) (ha : 0 < a) :
    yBar (fun x : ℝ ↦ A * x ^ p) a = ((p + 1) / (2 * (2 * p + 1))) * (A * a ^ p) := by
  rw [yBar_def, fnG_powerLaw A hp ha, fnF_powerLaw A hp]
  have hp1 : p + 1 ≠ 0 := by linarith
  have h2p1 : 2 * p + 1 ≠ 0 := by linarith
  have ha1 : a ^ (p + 1) = a ^ p * a := by rw [Real.rpow_add ha, Real.rpow_one]
  have ha2 : a ^ (2 * p + 1) = (a ^ p) ^ 2 * a := by
    have hmul : (a ^ p) ^ 2 = a ^ (2 * p) := by
      have : ((a : ℝ) ^ p) ^ (2 : ℕ) = a ^ (p * (2 : ℕ)) :=
        (Real.rpow_natCast (a ^ p) 2).symm ▸ (Real.rpow_mul ha.le p 2).symm
      simpa [mul_comm p 2] using this
    rw [hmul, Real.rpow_add ha, Real.rpow_one]
  have hap_ne : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha p).ne'
  have ha_ne : a ≠ 0 := ha.ne'
  rw [ha1, ha2]
  field_simp

/-- Normalized zeroth moment $A(a) = \frac{1}{p+1}$ for $f(x) = A x^p$. -/
theorem normMomentA_powerLaw {A p a : ℝ} (hA : A ≠ 0) (hp : 0 < p) (ha : 0 < a) :
    normMomentA (fun x : ℝ ↦ A * x ^ p) a = 1 / (p + 1) := by
  rw [normMomentA_eq_div ha.ne', fnF_powerLaw A hp]
  have ha1 : a ^ (p + 1) = a * a ^ p := by rw [Real.rpow_add ha, Real.rpow_one, mul_comm]
  have hap_ne : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha p).ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [ha1]
  field_simp

/-- Normalized first moment $B(a) = \frac{1}{p+2}$ for $f(x) = A x^p$. -/
theorem normMomentB_powerLaw {A p a : ℝ} (hA : A ≠ 0) (hp : 0 < p) (ha : 0 < a) :
    normMomentB (fun x : ℝ ↦ A * x ^ p) a = 1 / (p + 2) := by
  rw [normMomentB_eq_div ha.ne', fnH_powerLaw A hp ha]
  have ha2 : a ^ (p + 2) = a ^ 2 * a ^ p := by
    have h2 : a ^ (2 : ℝ) = a ^ 2 := by exact_mod_cast Real.rpow_natCast a 2
    rw [Real.rpow_add ha, h2, mul_comm]
  have hap_ne : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha p).ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hp2 : p + 2 ≠ 0 := by linarith
  rw [ha2]
  field_simp

/-- Normalized second moment $C(a) = \frac{1}{2p+1}$ for $f(x) = A x^p$. -/
theorem normMomentC_powerLaw {A p a : ℝ} (hA : A ≠ 0) (hp : 0 < p) (ha : 0 < a) :
    normMomentC (fun x : ℝ ↦ A * x ^ p) a = 1 / (2 * p + 1) := by
  rw [normMomentC_eq_div ha.ne', fnG_powerLaw A hp ha]
  have ha2p : a ^ (2 * p) = (a ^ p) ^ 2 := by
    have : ((a : ℝ) ^ p) ^ (2 : ℕ) = a ^ (p * (2 : ℕ)) :=
      (Real.rpow_natCast (a ^ p) 2).symm ▸ (Real.rpow_mul ha.le p 2).symm
    simpa [mul_comm p 2] using this.symm
  have ha2p1 : a ^ (2 * p + 1) = a * (a ^ p) ^ 2 := by
    rw [Real.rpow_add ha, Real.rpow_one, ha2p, mul_comm]
  have hap_ne : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha p).ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have h2p1 : 2 * p + 1 ≠ 0 := by linarith
  rw [ha2p1]
  field_simp

/-- Scale-free centroid abscissa $\theta(a) = \frac{p+1}{p+2}$ for $f(x) = A x^p$. -/
theorem theta_powerLaw {A p a : ℝ} (hA : A ≠ 0) (hp : 0 < p) (ha : 0 < a) :
    theta (fun x : ℝ ↦ A * x ^ p) a = (p + 1) / (p + 2) := by
  rw [theta_def, normMomentA_powerLaw hA hp ha, normMomentB_powerLaw hA hp ha]
  have hp1 : p + 1 ≠ 0 := by linarith
  have hp2 : p + 2 ≠ 0 := by linarith
  field_simp

/-- Quadratic normalizer $D(a) = \frac{1}{(p+2)^2(p+3)}$ for $f(x) = A x^p$. -/
theorem quadNormalizerD_powerLaw {A p a : ℝ} (hA : A ≠ 0) (hp : 0 < p) (ha : 0 < a) :
    quadNormalizerD (fun x : ℝ ↦ A * x ^ p) a = 1 / ((p + 2) ^ 2 * (p + 3)) := by
  have hc1 : ContinuousOn (fun x : ℝ ↦ x ^ p) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)
  have h01 := tendsto_rpow_nhdsWithin_zero hp
  have hi0 := intervalIntegrable_of_continuousOn_Ioi hc1 h01 zero_le_one
  have hi1 := intervalIntegrable_id_mul_of_continuousOn_Ioi hc1 h01 zero_le_one
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * s ^ p) volume 0 1 :=
    (hi1.continuousOn_mul continuousOn_id).congr_ae (ae_of_all _ fun s ↦ by dsimp; ring)
  set th := (p + 1) / (p + 2)
  have h_g_eq : ∀ s ∈ uIoo (0 : ℝ) 1,
      rescaledShape (fun x : ℝ ↦ A * x ^ p) a s = s ^ p := by
    intro s hs
    rw [uIoo_of_le zero_le_one] at hs
    rw [rescaledShape_def, Real.mul_rpow ha.le hs.1.le]
    have hap_ne : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha p).ne'
    field_simp
  have h_quad_eq : (∫ s in (0 : ℝ)..1, (s - th) ^ 2 * s ^ p) =
      (∫ s in (0 : ℝ)..1, s ^ 2 * s ^ p) -
        2 * th * (∫ s in (0 : ℝ)..1, s * s ^ p) +
        th ^ 2 * (∫ s in (0 : ℝ)..1, s ^ p) := by
    have h_fun : (fun s : ℝ ↦ (s - th) ^ 2 * s ^ p) =
        fun s : ℝ ↦ s ^ 2 * s ^ p - 2 * th * (s * s ^ p) + th ^ 2 * s ^ p := by
      ext s; ring
    rw [h_fun, intervalIntegral.integral_add (hi2.sub (hi1.const_mul _)) (hi0.const_mul _),
      intervalIntegral.integral_sub hi2 (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hi0_val : ∫ s in (0 : ℝ)..1, s ^ p = 1 / (p + 1) := by
    rw [integral_rpow_of_pos_exp (by linarith), Real.one_rpow]
  have hi1_val : ∫ s in (0 : ℝ)..1, s * s ^ p = 1 / (p + 2) := by
    have h1 : ∫ s in (0 : ℝ)..1, s * s ^ p = ∫ s in (0 : ℝ)..1, s ^ (p + 1) := by
      refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
      rw [uIoo_of_le zero_le_one] at hs
      rw [Real.rpow_add hs.1, Real.rpow_one]
      ring
    have hexp : p + 1 + 1 = p + 2 := by ring
    rw [h1, integral_rpow_of_pos_exp (by linarith), hexp, Real.one_rpow]
  have hi2_val : ∫ s in (0 : ℝ)..1, s ^ 2 * s ^ p = 1 / (p + 3) := by
    have h2 : ∫ s in (0 : ℝ)..1, s ^ 2 * s ^ p = ∫ s in (0 : ℝ)..1, s ^ (p + 2) := by
      refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
      rw [uIoo_of_le zero_le_one] at hs
      have hsq : s ^ (2 : ℝ) = s ^ 2 := by exact_mod_cast Real.rpow_natCast s 2
      rw [Real.rpow_add hs.1, hsq]
      ring
    have hexp : p + 2 + 1 = p + 3 := by ring
    rw [h2, integral_rpow_of_pos_exp (by linarith), hexp, Real.one_rpow]
  rw [quadNormalizerD_def, theta_powerLaw hA hp ha]
  have h_congr : (∫ s in (0 : ℝ)..1, (s - th) ^ 2 * rescaledShape (fun x ↦ A * x ^ p) a s) =
      ∫ s in (0 : ℝ)..1, (s - th) ^ 2 * s ^ p := by
    refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
    rw [h_g_eq s hs]
  rw [h_congr, h_quad_eq, hi0_val, hi1_val, hi2_val]
  have hp1 : p + 1 ≠ 0 := by linarith
  have hp2 : p + 2 ≠ 0 := by linarith
  have hp3 : p + 3 ≠ 0 := by linarith
  dsimp [th]
  field_simp
  ring

/-- Converse direction of the Geometric Scaling Property: every power law $f(x) = A x^p$ with
$p > 0$ satisfies $\bar y(a) = \lambda(p) f(\bar x(a))$ for all $a > 0$, with constant
$\lambda(p) = \frac{p+1}{2(2p+1)} \left(\frac{p+2}{p+1}\right)^p$. -/
theorem hasGeometricScaling_powerLaw (A : ℝ) {p : ℝ} (hp : 0 < p) :
    HasGeometricScaling (fun x : ℝ ↦ A * x ^ p) (powerLawLambda p) := by
  rw [hasGeometricScaling_def]
  intro a ha
  by_cases hA : A = 0
  · subst hA
    simp [yBar_def, fnG_def, fnF_def]
  · rw [yBar_powerLaw hA hp ha, xBar_powerLaw hA hp ha, powerLawLambda_def]
    have hx_pos : 0 < (p + 1) / (p + 2) := by positivity
    rw [Real.mul_rpow hx_pos.le ha.le]
    have hinv : ((p + 2) / (p + 1)) ^ p * ((p + 1) / (p + 2)) ^ p = 1 := by
      rw [← Real.mul_rpow (by positivity) hx_pos.le]
      have hp1 : p + 1 ≠ 0 := by linarith
      have hp2 : p + 2 ≠ 0 := by linarith
      have h1 : ((p + 2) / (p + 1)) * ((p + 1) / (p + 2)) = 1 := by field_simp
      rw [h1, Real.one_rpow]
    calc
      ((p + 1) / (2 * (2 * p + 1))) * (A * a ^ p)
        = ((p + 1) / (2 * (2 * p + 1))) * (A * a ^ p *
            (((p + 2) / (p + 1)) ^ p * ((p + 1) / (p + 2)) ^ p)) := by rw [hinv, mul_one]
      _ = ((p + 1) / (2 * (2 * p + 1))) * ((p + 2) / (p + 1)) ^ p *
            (A * (((p + 1) / (p + 2)) ^ p * a ^ p)) := by ring

/-- Scale-free GSP for power laws $f(x) = A x^p$ with $A > 0, p > 0$. -/
theorem hasScaleFreeGSP_powerLaw {A p : ℝ} (hA : 0 < A) (hp : 0 < p) :
    HasScaleFreeGSP (fun x : ℝ ↦ A * x ^ p) (powerLawLambda p) :=
  (hasGeometricScaling_iff_scaleFree (fun _ hx ↦ powerLaw_pos hA p hx) (powerLawLambda p)).mp
    (hasGeometricScaling_powerLaw A hp)

/-- Strict positivity $\lambda(p) > 0$ for all $p > 0$. -/
theorem powerLawLambda_pos {p : ℝ} (hp : 0 < p) : 0 < powerLawLambda p := by
  rw [powerLawLambda_def]
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) p)

/-- Value $\lambda(1) = 1 / 2$ for linear functions $f(x) = A x$. -/
theorem powerLawLambda_one : powerLawLambda 1 = 1 / 2 := by
  rw [powerLawLambda_def]
  norm_num

private lemma continuousOn_powerLawLambda : ContinuousOn powerLawLambda (Ici 0) := by
  rw [show powerLawLambda = fun p : ℝ ↦
      ((p + 1) / (2 * (2 * p + 1))) * ((p + 2) / (p + 1)) ^ p from
      funext powerLawLambda_def]
  refine ContinuousOn.mul ?_ (ContinuousOn.rpow ?_ continuousOn_id ?_)
  · exact (continuousOn_id.add continuousOn_const).div
      (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).add continuousOn_const))
      (fun p hp ↦ by have : 0 ≤ p := hp; positivity)
  · exact (continuousOn_id.add continuousOn_const).div
      (continuousOn_id.add continuousOn_const)
      (fun p hp ↦ by have : 0 ≤ p := hp; positivity)
  · intro p hp
    have : 0 ≤ p := hp
    exact Or.inl (by positivity)

private lemma powerLawLambda_half_lt : powerLawLambda (1 / 2) < 49 / 100 := by
  rw [powerLawLambda_def]
  have h1 : (((1 / 2 : ℝ) + 1) / (2 * (2 * (1 / 2) + 1))) = 3 / 8 := by norm_num
  have h2 : ((1 / 2 : ℝ) + 2) / ((1 / 2 : ℝ) + 1) = 5 / 3 := by norm_num
  rw [h1, h2]
  have hsqrt : (5 / 3 : ℝ) ^ (1 / 2 : ℝ) < 13 / 10 := by
    have hsq : Real.sqrt (5 / 3) ^ 2 < (13 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hs : Real.sqrt (5 / 3) < 13 / 10 :=
      (abs_lt_of_sq_lt_sq' hsq (by norm_num)).2
    have hrw : Real.sqrt (5 / 3) = (5 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
    linarith
  nlinarith

/-- Non-injectivity of the power-law scaling map $p \mapsto \lambda(p)$ on $(0, \infty)$. -/
theorem not_injOn_powerLawLambda : ¬ InjOn powerLawLambda (Ioi 0) := by
  intro hinj
  have h0 : powerLawLambda 0 = 1 / 2 := by rw [powerLawLambda_def]; norm_num
  have hhalf : powerLawLambda (1 / 2) < 49 / 100 := powerLawLambda_half_lt
  have h1 : powerLawLambda 1 = 1 / 2 := powerLawLambda_one
  have hc_left : ContinuousOn powerLawLambda (Icc 0 (1 / 2)) :=
    continuousOn_powerLawLambda.mono (fun _ hx ↦ hx.1)
  have hmem_left : (49 / 100 : ℝ) ∈ Icc (powerLawLambda (1 / 2)) (powerLawLambda 0) :=
    ⟨hhalf.le, by linarith⟩
  obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) hc_left hmem_left
  have hp₁_pos : 0 < p₁ := lt_of_le_of_ne hp₁_mem.1 (by rintro rfl; linarith)
  have hc_right : ContinuousOn powerLawLambda (Icc (1 / 2) 1) :=
    continuousOn_powerLawLambda.mono (fun x (hx : x ∈ Icc (1 / 2) 1) ↦
      show (0 : ℝ) ≤ x by linarith [hx.1])
  have hmem_right : (49 / 100 : ℝ) ∈ Icc (powerLawLambda (1 / 2)) (powerLawLambda 1) :=
    ⟨hhalf.le, by linarith⟩
  obtain ⟨p₂, hp₂_mem, hp₂_eq⟩ := intermediate_value_Icc (a := (1 / 2 : ℝ)) (b := (1 : ℝ))
    (by norm_num) hc_right hmem_right
  have hp₂_pos : 0 < p₂ := by linarith [hp₂_mem.1]
  have heq : p₁ = p₂ := hinj hp₁_pos hp₂_pos (hp₁_eq.trans hp₂_eq.symm)
  have hp₂_ne : p₂ ≠ 1 / 2 := fun h ↦ by rw [h] at hp₂_eq; linarith
  exact hp₂_ne (le_antisymm (heq ▸ hp₁_mem.2) hp₂_mem.1)

/-- Existence of two distinct pure power laws $f_1(x) = x^{p_1}$ and $f_2(x) = x^{p_2}$
with $0 < p_1 < 1/2 < p_2 < 1$ sharing the same Geometric Scaling Property constant
$\lambda = 49/100 < 1/2$. -/
theorem two_distinct_powerLaws_same_lambda :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ p₁ < 1 / 2 ∧ 1 / 2 < p₂ ∧ p₂ < 1 ∧
      HasGeometricScaling (fun x : ℝ ↦ x ^ p₁) (49 / 100) ∧
      HasGeometricScaling (fun x : ℝ ↦ x ^ p₂) (49 / 100) := by
  have h0 : powerLawLambda 0 = 1 / 2 := by rw [powerLawLambda_def]; norm_num
  have hhalf : powerLawLambda (1 / 2) < 49 / 100 := powerLawLambda_half_lt
  have h1 : powerLawLambda 1 = 1 / 2 := powerLawLambda_one
  obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (continuousOn_powerLawLambda.mono (fun _ hx ↦ hx.1))
    ⟨hhalf.le, by linarith⟩
  obtain ⟨p₂, hp₂_mem, hp₂_eq⟩ := intermediate_value_Icc (a := (1 / 2 : ℝ)) (b := (1 : ℝ))
    (by norm_num) (continuousOn_powerLawLambda.mono (fun x (hx : x ∈ Icc (1 / 2) 1) ↦
      show (0 : ℝ) ≤ x by linarith [hx.1]))
    ⟨hhalf.le, by linarith⟩
  have hp₁_pos : 0 < p₁ := lt_of_le_of_ne hp₁_mem.1 (by rintro rfl; linarith)
  have hp₁_lt : p₁ < 1 / 2 := lt_of_le_of_ne hp₁_mem.2 (by rintro rfl; linarith)
  have hp₂_gt : 1 / 2 < p₂ := lt_of_le_of_ne hp₂_mem.1 (by rintro rfl; linarith)
  have hp₂_lt : p₂ < 1 := lt_of_le_of_ne hp₂_mem.2 (by rintro rfl; linarith)
  have hp₂_pos : 0 < p₂ := by linarith
  refine ⟨p₁, p₂, hp₁_pos, hp₁_lt, hp₂_gt, hp₂_lt, ?_, ?_⟩
  · simpa only [one_mul, hp₁_eq] using hasGeometricScaling_powerLaw 1 hp₁_pos
  · simpa only [one_mul, hp₂_eq] using hasGeometricScaling_powerLaw 1 hp₂_pos

end PowerLawConverse

section DelayODEAndFirstDerivative

private lemma is_const_of_deriv_eq_zero_Ioi {g : ℝ → ℝ}
    (hd : DifferentiableOn ℝ g (Ioi 0))
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g 0 x)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : g x = g y := by
  wlog hxy : x ≤ y with H
  · exact (H hd hderiv hy hx (le_of_not_ge hxy)).symm
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt
      (hd.continuousOn.mono (fun z hz ↦ hx.trans_le hz.1))
      (fun z hz ↦ hderiv z (hx.trans hz.1))
    rw [eq_comm, div_eq_zero_iff] at hslope
    linarith [hslope.resolve_right (sub_ne_zero.mpr hlt.ne')]

/-- Exact causal delay-differential equivalence for the Geometric Scaling Property under
$C^1(0, \infty)$ regularity: a positive $C^1(0, \infty)$ function $f$ with $f(0^+) = 0$
satisfies $\bar y(a) = \lambda f(\bar x(a))$ for all $a > 0$ if and only if it satisfies
$f(a) = 2 \lambda \big(f(\bar x(a)) + (a - \bar x(a)) f'(\bar x(a))\big)$ for all $a > 0$. -/
theorem hasGeometricScaling_iff_delayODE {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) (lam : ℝ) :
    HasGeometricScaling f lam ↔
      ∀ a > 0, f a = 2 * lam * (f (xBar f a) + (a - xBar f a) * deriv f (xBar f a)) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  let R : ℝ → ℝ := fun a ↦ fnG f a - 2 * lam * fnF f a * f (xBar f a)
  have hx_deriv : ∀ a > 0, HasDerivAt (xBar f) ((f a / fnF f a) * (a - xBar f a)) a :=
    fun a ha ↦ hasDerivAt_xBar hc h0 hf_pos ha
  have hfx_deriv : ∀ a > 0, HasDerivAt (fun t ↦ f (xBar f t))
      (deriv f (xBar f a) * ((f a / fnF f a) * (a - xBar f a))) a := by
    intro a ha
    have hx_pos : 0 < xBar f a := xBar_pos hc h0 hf_pos ha
    have hf_at : HasDerivAt f (deriv f (xBar f a)) (xBar f a) :=
      (hd.differentiableAt (isOpen_Ioi.mem_nhds hx_pos)).hasDerivAt
    exact hf_at.comp a (hx_deriv a ha)
  have hR_deriv : ∀ a > 0, HasDerivAt R
      (f a * (f a - 2 * lam * (f (xBar f a) + (a - xBar f a) * deriv f (xBar f a)))) a := by
    intro a ha
    have hF : HasDerivAt (fnF f) (f a) a := hasDerivAt_fnF hc h0 ha
    have hG : HasDerivAt (fnG f) (f a ^ 2) a := hasDerivAt_fnG hc h0 ha
    have hprod := (hF.const_mul (2 * lam)).mul (hfx_deriv a ha)
    have hsub := hG.sub hprod
    have hF_ne : fnF f a ≠ 0 := (fnF_pos hc h0 hf_pos ha).ne'
    refine hsub.congr_deriv ?_
    field_simp
  have hR0 : Tendsto R (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hF0 : Tendsto (fnF f) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using ((continuousOn_fnF hc h0) 0 self_mem_Ici).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hG0 : Tendsto (fnG f) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using ((continuousOn_fnG hc h0) 0 self_mem_Ici).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hx0 : Tendsto (xBar f) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun a ha ↦ xBar_pos hc h0 hf_pos ha)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
        exact (xBar_pos hc h0 hf_pos ha).le
      · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
        exact (xBar_lt hc h0 hf_pos ha).le
    have hfx0 : Tendsto (fun a ↦ f (xBar f a)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      h0.comp hx0
    have h_lim := hG0.sub (((tendsto_const_nhds (x := 2 * lam)).mul hF0).mul hfx0)
    simpa [R] using h_lim
  have hR_iff_gsp : (∀ a > 0, R a = 0) ↔ HasGeometricScaling f lam := by
    rw [hasGeometricScaling_def]
    refine forall₂_congr fun a ha ↦ ?_
    have hF_pos : 0 < fnF f a := fnF_pos hc h0 hf_pos ha
    have hF_ne : fnF f a ≠ 0 := hF_pos.ne'
    dsimp [R]
    rw [yBar_def]
    constructor
    · intro hR
      field_simp
      linarith
    · intro hgsp
      have h1 : fnG f a = 2 * lam * fnF f a * f (xBar f a) := by
        rw [div_eq_iff (mul_ne_zero two_pos.ne' hF_ne)] at hgsp
        linarith
      linarith
  rw [← hR_iff_gsp]
  constructor
  · intro hR a ha
    have hR' : HasDerivAt R 0 a := by
      refine (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ha] with x hx
      exact hR x hx
    have h_mul : f a * (f a - 2 * lam * (f (xBar f a) + (a - xBar f a) * deriv f (xBar f a))) =
        0 := (hR_deriv a ha).unique hR'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    rcases mul_eq_zero.mp h_mul with hfa0 | hdiff
    · exact absurd hfa0 hfa_ne
    · linarith
  · intro hode a ha
    have hR_zero_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt R 0 x := fun x hx ↦ by
      have hdx := hode x hx
      have hzero : f x * (f x - 2 * lam * (f (xBar f x) + (x - xBar f x) * deriv f (xBar f x))) =
          0 := by rw [hdx]; ring
      simpa only [hzero] using hR_deriv x hx
    have hR_diff : DifferentiableOn ℝ R (Ioi 0) :=
      fun x hx ↦ (hR_zero_deriv x hx).differentiableAt.differentiableWithinAt
    have h_ev : (fun x ↦ R a) =ᶠ[nhdsWithin 0 (Ioi 0)] R := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact is_const_of_deriv_eq_zero_Ioi hR_diff hR_zero_deriv ha hx
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' h_ev) hR0

/-- Exact first-derivative elasticity identity for the scale-free Geometric Scaling Property:
if $f \in C^1(0, \infty)$ is positive with $f(0^+) = 0$ and satisfies $\frac{1}{2}\frac{C(a)}{A(a)}
= \lambda g_a(\theta(a))$ for all $a > 0$, then for every $a > 0$,
$$E\big(a \theta(a)\big) = \frac{\theta(a)}{1 - \theta(a)} \left( \frac{A(a)}{C(a)} - 1 \right).$$
Comparing this identity with `weighted_elasticity_mean_eq` shows why $E(a \theta(a))$ generally
differs from the weighted-mean elasticity ratio. -/
theorem elasticity_xBar_of_hasScaleFreeGSP {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {lam : ℝ}
    (hgsp : HasScaleFreeGSP f lam) {a : ℝ} (ha : 0 < a) :
    elasticity f (a * theta f a) =
      (theta f a / (1 - theta f a)) * (normMomentA f a / normMomentC f a - 1) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hA_pos : 0 < normMomentA f a := normMomentA_pos hc h0 hf_pos ha
  have hC_pos : 0 < normMomentC f a := normMomentC_pos hc h0 hf_pos ha
  have hth_pos : 0 < theta f a := theta_pos hc h0 hf_pos ha
  have hth_lt : theta f a < 1 := theta_lt_one hc h0 hf_pos ha
  have h_ode := (hasGeometricScaling_iff_delayODE hf h0 hf_pos lam).mp
    ((hasGeometricScaling_iff_scaleFree hf_pos lam).mpr hgsp) a ha
  have h_gsp_a : (1 / 2 : ℝ) * (normMomentC f a / normMomentA f a) =
      lam * (f (xBar f a) / f a) := by
    have h1 := hgsp a ha
    rwa [rescaledShape_def, mul_theta_eq_xBar ha.ne' (hf_pos a ha).ne'] at h1
  have h_prod : a * theta f a = xBar f a := mul_theta_eq_xBar ha.ne' (hf_pos a ha).ne'
  rw [h_prod, elasticity_def]
  have hfa_pos : 0 < f a := hf_pos a ha
  have hfx_pos : 0 < f (xBar f a) := hf_pos (xBar f a) (xBar_pos hc h0 hf_pos ha)
  have hA_ne : normMomentA f a ≠ 0 := hA_pos.ne'
  have hC_ne : normMomentC f a ≠ 0 := hC_pos.ne'
  have hfa_ne : f a ≠ 0 := hfa_pos.ne'
  have hfx_ne : f (xBar f a) ≠ 0 := hfx_pos.ne'
  have h1th_ne : 1 - theta f a ≠ 0 := (sub_pos.mpr hth_lt).ne'
  have hth_ne : theta f a ≠ 0 := hth_pos.ne'
  have h_2lam_fx : 2 * lam * f (xBar f a) = (normMomentC f a / normMomentA f a) * f a := by
    have h1 : (1 / 2 : ℝ) * (normMomentC f a / normMomentA f a) * (2 * f a) =
        lam * (f (xBar f a) / f a) * (2 * f a) := congrArg (· * (2 * f a)) h_gsp_a
    have hL : (1 / 2 : ℝ) * (normMomentC f a / normMomentA f a) * (2 * f a) =
        (normMomentC f a / normMomentA f a) * f a := by ring
    have hR : lam * (f (xBar f a) / f a) * (2 * f a) = 2 * lam * f (xBar f a) := by
      field_simp
    linarith
  have h_mul_fa : f a * f (xBar f a) =
      f a * ((normMomentC f a / normMomentA f a) *
        (f (xBar f a) + (a - xBar f a) * deriv f (xBar f a))) := by
    calc
      f a * f (xBar f a)
        = (2 * lam * (f (xBar f a) + (a - xBar f a) * deriv f (xBar f a))) * f (xBar f a) := by
            rw [← h_ode]
      _ = (2 * lam * f (xBar f a)) * (f (xBar f a) + (a - xBar f a) * deriv f (xBar f a)) := by
            ring
      _ = ((normMomentC f a / normMomentA f a) * f a) *
            (f (xBar f a) + (a - xBar f a) * deriv f (xBar f a)) := by rw [h_2lam_fx]
      _ = f a * ((normMomentC f a / normMomentA f a) *
            (f (xBar f a) + (a - xBar f a) * deriv f (xBar f a))) := by ring
  have h_fx_eq : f (xBar f a) =
      (normMomentC f a / normMomentA f a) * (f (xBar f a) + (a - xBar f a) * deriv f (xBar f a)) :=
    mul_left_cancel₀ hfa_ne h_mul_fa
  have h_sub_eq : (a - xBar f a) * theta f a = (1 - theta f a) * xBar f a := by
    rw [← h_prod]; ring
  field_simp
  have h1 : (normMomentA f a - normMomentC f a) * (f (xBar f a) * theta f a) =
      normMomentC f a * deriv f (xBar f a) * ((a - xBar f a) * theta f a) := by
    have h2 : normMomentA f a * f (xBar f a) =
        normMomentC f a * (f (xBar f a) + (a - xBar f a) * deriv f (xBar f a)) := by
      have := congrArg (normMomentA f a * ·) h_fx_eq
      field_simp at this
      linarith
    nlinarith
  rw [h_sub_eq] at h1
  linarith

end DelayODEAndFirstDerivative

section ElasticityRigidity

private lemma continuousOn_elasticity_of_c1 {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_pos : ∀ x > 0, 0 < f x) :
    ContinuousOn (elasticity f) (Ioi 0) := by
  have hdc : ContinuousOn (deriv f) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp hf).2.2.continuousOn
  rw [show elasticity f = fun x ↦ x * deriv f x / f x from funext (elasticity_def f)]
  exact (continuousOn_id.mul hdc).div hf.continuousOn (fun x hx ↦ (hf_pos x hx).ne')

private lemma eqOn_Icc_of_intervalIntegral_nonneg_eq_zero {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn h (Icc a b))
    (h_nn : ∀ x ∈ Icc a b, 0 ≤ h x)
    (h_int : ∫ x in a..b, h x = 0) :
    EqOn h 0 (Icc a b) := by
  intro x hx
  by_contra hx_ne
  have hx_pos : 0 < h x := lt_of_le_of_ne (h_nn x hx) (Ne.symm hx_ne)
  have h_pos := intervalIntegral.integral_pos hab hc
    (fun y hy ↦ h_nn y (Ioc_subset_Icc_self hy)) ⟨x, hx, hx_pos⟩
  linarith

/-- Improper-integral form of local elasticity constancy from vanishing weighted variance: if
$f \in C^1(0, \infty)$ is positive with $f(0^+) = 0$ and
$\lim_{\delta \to 0^+} \int_\delta^1 (s - \theta(a))^2 g_a(s) (E(as) - E(a\theta(a)))^2\,ds = 0$
for a scale $a > 0$, then $E(x) = E(a \theta(a))$ for all $x \in (0, a]$. -/
theorem eqOn_elasticity_of_improper_vanishing_variance_at {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a)
    (hvar : Tendsto (fun δ ↦ ∫ s in δ..1,
      (s - theta f a) ^ 2 * rescaledShape f a s *
        (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ∀ x ∈ Ioc 0 a, elasticity f x = elasticity f (a * theta f a) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hE_cont : ContinuousOn (elasticity f) (Ioi 0) := continuousOn_elasticity_of_c1 hf hf_pos
  let H : ℝ → ℝ := fun s ↦
    (s - theta f a) ^ 2 * rescaledShape f a s *
      (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2
  have hH_nn : ∀ s > 0, 0 ≤ H s := fun s hs ↦ by
    dsimp [H]
    rw [rescaledShape_def]
    exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (div_pos (hf_pos (a * s) (mul_pos ha hs)) (hf_pos a ha)).le) (sq_nonneg _)
  have hH_cont : ∀ ε > 0, ContinuousOn H (Icc ε 1) := by
    intro ε hε
    have h_mul : ContinuousOn (fun s ↦ a * s) (Icc ε 1) := continuousOn_const.mul continuousOn_id
    have h_mem : ∀ s ∈ Icc ε 1, a * s ∈ Ioi 0 := fun s hs ↦ mul_pos ha (hε.trans_le hs.1)
    have hg_cont : ContinuousOn (rescaledShape f a) (Icc ε 1) :=
      (hc.comp h_mul h_mem).div_const (f a)
    have hE_comp : ContinuousOn (fun s ↦ elasticity f (a * s)) (Icc ε 1) :=
      hE_cont.comp h_mul h_mem
    exact (((continuousOn_id.sub continuousOn_const).pow 2).mul hg_cont).mul
      ((hE_comp.sub continuousOn_const).pow 2)
  have h_sub_zero : ∀ δ, 0 < δ → δ < 1 → ∫ s in δ..1, H s = 0 := by
    intro δ hδ hδ1
    set I0 := ∫ s in δ..1, H s
    have hI0_nn : 0 ≤ I0 :=
      intervalIntegral.integral_nonneg hδ1.le (fun s hs ↦ hH_nn s (hδ.trans_le hs.1))
    have h_lim_le : I0 ≤ 0 := by
      refine ge_of_tendsto hvar ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hδ)]
        with ε (hε : 0 < ε) (hεδ : ε < δ)
      have hi_εδ : IntervalIntegrable H volume ε δ :=
        ((hH_cont ε hε).mono (fun s (hs : s ∈ uIcc ε δ) ↦ by
          rw [uIcc_of_le hεδ.le] at hs
          exact ⟨hs.1, hs.2.trans hδ1.le⟩)).intervalIntegrable
      have hi_δ1 : IntervalIntegrable H volume δ 1 :=
        ((hH_cont δ hδ).mono (uIcc_of_le hδ1.le ▸ Subset.rfl)).intervalIntegrable
      have h_nn_εδ : 0 ≤ ∫ s in ε..δ, H s :=
        intervalIntegral.integral_nonneg hεδ.le (fun s hs ↦ hH_nn s (hε.trans_le hs.1))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_εδ hi_δ1]
      linarith
    linarith
  intro x hx
  have hs_pos : 0 < x / a := div_pos hx.1 ha
  have hs_le : x / a ≤ 1 := (div_le_one ha).mpr hx.2
  have hth_pos : 0 < theta f a := theta_pos hc h0 hf_pos ha
  let δ : ℝ := min (x / a) (theta f a) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hs_pos hth_pos)
  have hδ_le_s : δ < x / a :=
    lt_of_lt_of_le (half_lt_self (lt_min hs_pos hth_pos)) (min_le_left _ _)
  have hδ_lt_1 : δ < 1 := lt_of_lt_of_le hδ_le_s hs_le
  have h_eq0 := eqOn_Icc_of_intervalIntegral_nonneg_eq_zero hδ_lt_1 (hH_cont δ hδ_pos)
    (fun s hs ↦ hH_nn s (hδ_pos.trans_le hs.1)) (h_sub_zero δ hδ_pos hδ_lt_1)
  have hHs : H (x / a) = 0 := h_eq0 ⟨hδ_le_s.le, hs_le⟩
  have h_prod : a * (x / a) = x := mul_div_cancel₀ x ha.ne'
  by_cases hth : x / a = theta f a
  · rw [← h_prod, hth]
  · have hsub_sq : (x / a - theta f a) ^ 2 ≠ 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hth) |>.ne'
    have hg_ne : rescaledShape f a (x / a) ≠ 0 := by
      rw [rescaledShape_def, h_prod]
      exact (div_pos (hf_pos x hx.1) (hf_pos a ha)).ne'
    have hE_sq : (elasticity f (a * (x / a)) - elasticity f (a * theta f a)) ^ 2 = 0 := by
      dsimp [H] at hHs
      rcases mul_eq_zero.mp hHs with h1 | h2
      · rcases mul_eq_zero.mp h1 with h11 | h12
        · exact absurd h11 hsub_sq
        · exact absurd h12 hg_ne
      · exact h2
    rw [h_prod] at hE_sq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hE_sq)

/-- Interval-integrable form of local elasticity constancy from vanishing weighted variance: if
$f \in C^1(0, \infty)$ is positive with $f(0^+) = 0$, and at scale $a > 0$ the weighted
elasticity variance is interval integrable on $[0, 1]$ and vanishes, then
$E(x) = E(a \theta(a))$ for all $x \in (0, a]$. -/
theorem eqOn_elasticity_of_vanishing_variance_at {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a)
    (hi : IntervalIntegrable (fun s ↦
      (s - theta f a) ^ 2 * rescaledShape f a s *
        (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2) volume 0 1)
    (hvar : ∫ s in (0 : ℝ)..1,
      (s - theta f a) ^ 2 * rescaledShape f a s *
        (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2 = 0) :
    ∀ x ∈ Ioc 0 a, elasticity f x = elasticity f (a * theta f a) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hE_cont : ContinuousOn (elasticity f) (Ioi 0) := continuousOn_elasticity_of_c1 hf hf_pos
  let H : ℝ → ℝ := fun s ↦
    (s - theta f a) ^ 2 * rescaledShape f a s *
      (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2
  have hH_nn : ∀ s > 0, 0 ≤ H s := fun s hs ↦ by
    dsimp [H]
    rw [rescaledShape_def]
    exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (div_pos (hf_pos (a * s) (mul_pos ha hs)) (hf_pos a ha)).le) (sq_nonneg _)
  intro x hx
  have hs_pos : 0 < x / a := div_pos hx.1 ha
  have hs_le : x / a ≤ 1 := (div_le_one ha).mpr hx.2
  have hth_pos : 0 < theta f a := theta_pos hc h0 hf_pos ha
  let δ : ℝ := min (x / a) (theta f a) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hs_pos hth_pos)
  have hδ_le_s : δ < x / a :=
    lt_of_lt_of_le (half_lt_self (lt_min hs_pos hth_pos)) (min_le_left _ _)
  have hδ_lt_1 : δ < 1 := lt_of_lt_of_le hδ_le_s hs_le
  have hH_cont_δ : ContinuousOn H (Icc δ 1) := by
    have h_mul : ContinuousOn (fun s ↦ a * s) (Icc δ 1) := continuousOn_const.mul continuousOn_id
    have h_mem : ∀ s ∈ Icc δ 1, a * s ∈ Ioi 0 := fun s hs ↦ mul_pos ha (hδ_pos.trans_le hs.1)
    have hg_cont : ContinuousOn (rescaledShape f a) (Icc δ 1) :=
      (hc.comp h_mul h_mem).div_const (f a)
    have hE_comp : ContinuousOn (fun s ↦ elasticity f (a * s)) (Icc δ 1) :=
      hE_cont.comp h_mul h_mem
    exact (((continuousOn_id.sub continuousOn_const).pow 2).mul hg_cont).mul
      ((hE_comp.sub continuousOn_const).pow 2)
  have hi_0δ : IntervalIntegrable H volume 0 δ :=
    hi.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, hδ_lt_1.le⟩)))
  have hi_δ1 : IntervalIntegrable H volume δ 1 :=
    (hH_cont_δ.mono (uIcc_of_le hδ_lt_1.le ▸ Subset.rfl)).intervalIntegrable
  have h_nn_0δ : 0 ≤ ∫ s in (0 : ℝ)..δ, H s := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hδ_pos.le ?_
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, EventuallyLE,
      ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with s hs
    exact hH_nn s hs.1
  have h_nn_δ1 : 0 ≤ ∫ s in δ..1, H s :=
    intervalIntegral.integral_nonneg hδ_lt_1.le (fun s hs ↦ hH_nn s (hδ_pos.trans_le hs.1))
  have h_int_δ : ∫ s in δ..1, H s = 0 := by
    have h_add := intervalIntegral.integral_add_adjacent_intervals hi_0δ hi_δ1
    change (∫ s in (0 : ℝ)..δ, H s) + ∫ s in δ..1, H s = ∫ s in (0 : ℝ)..1, H s at h_add
    change ∫ s in (0 : ℝ)..1, H s = 0 at hvar
    linarith
  have h_eq0 := eqOn_Icc_of_intervalIntegral_nonneg_eq_zero hδ_lt_1 hH_cont_δ
    (fun s hs ↦ hH_nn s (hδ_pos.trans_le hs.1)) h_int_δ
  have hHs : H (x / a) = 0 := h_eq0 ⟨hδ_le_s.le, hs_le⟩
  have h_prod : a * (x / a) = x := mul_div_cancel₀ x ha.ne'
  by_cases hth : x / a = theta f a
  · rw [← h_prod, hth]
  · have hsub_sq : (x / a - theta f a) ^ 2 ≠ 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hth) |>.ne'
    have hg_ne : rescaledShape f a (x / a) ≠ 0 := by
      rw [rescaledShape_def, h_prod]
      exact (div_pos (hf_pos x hx.1) (hf_pos a ha)).ne'
    have hE_sq : (elasticity f (a * (x / a)) - elasticity f (a * theta f a)) ^ 2 = 0 := by
      dsimp [H] at hHs
      rcases mul_eq_zero.mp hHs with h1 | h2
      · rcases mul_eq_zero.mp h1 with h11 | h12
        · exact absurd h11 hsub_sq
        · exact absurd h12 hg_ne
      · exact h2
    rw [h_prod] at hE_sq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hE_sq)

/-- Global constancy of elasticity on $(0, \infty)$ for a positive $C^1(0, \infty)$ function
with $f(0^+) = 0$ whose weighted elasticity variance is interval integrable on $[0, 1]$ and
vanishes at every scale $a > 0$. -/
theorem elasticity_const_of_vanishing_variance {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x)
    (hvar : ∀ a > 0,
      IntervalIntegrable (fun s ↦
        (s - theta f a) ^ 2 * rescaledShape f a s *
          (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1,
        (s - theta f a) ^ 2 * rescaledShape f a s *
          (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2 = 0) :
    ∃ p : ℝ, ∀ x > 0, elasticity f x = p := by
  refine ⟨elasticity f 1, fun x hx ↦ ?_⟩
  set a := max x 1
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right x 1)
  have hx_mem : x ∈ Ioc 0 a := ⟨hx, le_max_left x 1⟩
  have h1_mem : (1 : ℝ) ∈ Ioc 0 a := ⟨zero_lt_one, le_max_right x 1⟩
  obtain ⟨hi, hv⟩ := hvar a ha
  exact (eqOn_elasticity_of_vanishing_variance_at hf h0 hf_pos ha hi hv x hx_mem).trans
    (eqOn_elasticity_of_vanishing_variance_at hf h0 hf_pos ha hi hv 1 h1_mem).symm

/-- Integration of constant elasticity on $(0, \infty)$: if $f : (0, \infty) \to (0, \infty)$ is
differentiable with $f(0^+) = 0$ and constant elasticity $E(x) = p$ for all $x > 0$, then $p > 0$
and there exists $A > 0$ (namely $A = f(1)$) such that $f(x) = A x^p$ for all $x > 0$. -/
theorem eq_mul_rpow_of_elasticity_const {f : ℝ → ℝ}
    (hd : DifferentiableOn ℝ f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {p : ℝ}
    (hE : ∀ x > 0, elasticity f x = p) :
    ∃ A > 0, 0 < p ∧ ∀ x > 0, f x = A * x ^ p := by
  let g : ℝ → ℝ := fun x ↦ x ^ (-p) * f x
  have hg_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g 0 x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-p)) ((-p) * x ^ (-p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have h2 : HasDerivAt f (deriv f x) x :=
      (hd.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
    refine (h1.mul h2).congr_deriv ?_
    have hEx : x * deriv f x = p * f x := by
      have h := hE x hx
      rw [elasticity_def, div_eq_iff (hf_pos x hx).ne'] at h
      exact h
    have hxp : x ^ (-p) = x * x ^ (-p - 1) := by
      calc
        x ^ (-p) = x ^ (1 + (-p - 1)) := by ring_nf
        _ = x ^ (1 : ℝ) * x ^ (-p - 1) := Real.rpow_add hx 1 (-p - 1)
        _ = x * x ^ (-p - 1) := by rw [Real.rpow_one]
    calc
      (-p) * x ^ (-p - 1) * f x + x ^ (-p) * deriv f x
        = (-p) * x ^ (-p - 1) * f x + (x * x ^ (-p - 1)) * deriv f x := by rw [hxp]
      _ = x ^ (-p - 1) * (x * deriv f x - p * f x) := by ring
      _ = 0 := by rw [hEx]; ring
  have hg_const : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), g x = g y :=
    fun x hx y hy ↦ is_const_of_deriv_eq_zero_Ioi
      (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt) hg_deriv hx hy
  have hf_eq : ∀ x > 0, f x = f 1 * x ^ p := by
    intro x hx
    have hgx := hg_const x hx 1 zero_lt_one
    dsimp [g] at hgx
    rw [Real.one_rpow, one_mul] at hgx
    calc
      f x = x ^ p * (x ^ (-p) * f x) := by
            rw [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = x ^ p * f 1 := by rw [hgx]
      _ = f 1 * x ^ p := by ring
  have hp_pos : 0 < p := by
    by_contra hp_le
    rw [not_lt] at hp_le
    rcases eq_or_lt_of_le hp_le with rfl | hp_neg
    · have h_ev : (fun _ : ℝ ↦ f 1) =ᶠ[nhdsWithin 0 (Ioi 0)] f := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        simpa using (hf_eq x hx).symm
      have h_eq0 : f 1 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' h_ev) h0
      linarith [hf_pos 1 zero_lt_one]
    · have h_ge : ∀ x ∈ Ioo (0 : ℝ) 1, f 1 ≤ f x := by
        intro x hx
        rw [hf_eq x hx.1]
        have h1 : (1 : ℝ) ≤ x ^ p := by
          have : (1 : ℝ) ^ p ≤ x ^ p :=
            Real.rpow_le_rpow_of_nonpos hx.1 hx.2.le hp_neg.le
          simpa using this
        nlinarith [hf_pos 1 zero_lt_one]
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp h0 (f 1 / 2) (half_pos (hf_pos 1 zero_lt_one))
      let x := min (δ / 2) (1 / 2)
      have hx_pos : 0 < x := lt_min (half_pos hδ_pos) (by norm_num)
      have hx_lt_1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hx_lt_δ : x < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have h1 := h_ge x ⟨hx_pos, hx_lt_1⟩
      have h2 := hδ_sub hx_pos (by simpa [Real.dist_eq, abs_of_pos hx_pos] using hx_lt_δ)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hf_pos x hx_pos)] at h2
      linarith [hf_pos 1 zero_lt_one]
  exact ⟨f 1, hf_pos 1 zero_lt_one, hp_pos, hf_eq⟩

/-- Conditional $C^1(0, \infty)$ power-law rigidity under vanishing weighted elasticity variance:
if $f \in C^1(0, \infty)$ is positive with $f(0^+) = 0$, satisfies `HasGeometricScaling f lam`,
and has interval-integrable vanishing weighted elasticity variance on $[0, 1]$ for all
$a > 0$, then $f(x) = A x^p$ for some $A > 0, p > 0$ and $\lambda = \lambda(p)$. -/
theorem rigidity_of_vanishing_elasticity_variance {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {lam : ℝ}
    (hgsp : HasGeometricScaling f lam)
    (hvar : ∀ a > 0,
      IntervalIntegrable (fun s ↦
        (s - theta f a) ^ 2 * rescaledShape f a s *
          (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1,
        (s - theta f a) ^ 2 * rescaledShape f a s *
          (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2 = 0) :
    ∃ A > 0, ∃ p > 0, (∀ x > 0, f x = A * x ^ p) ∧ lam = powerLawLambda p := by
  obtain ⟨p0, hp0⟩ := elasticity_const_of_vanishing_variance hf h0 hf_pos hvar
  obtain ⟨A, hA_pos, hp_pos, hf_eq⟩ :=
    eq_mul_rpow_of_elasticity_const (hf.differentiableOn one_ne_zero) h0 hf_pos hp0
  have h1 := hgsp 1 zero_lt_one
  have h2 := hasGeometricScaling_powerLaw A hp_pos 1 zero_lt_one
  have hy_eq : yBar f 1 = yBar (fun x : ℝ ↦ A * x ^ p0) 1 := by
    rw [yBar_def, yBar_def, fnG_def, fnG_def, fnF_def, fnF_def]
    have hF : (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, A * x ^ p0 :=
      intervalIntegral.integral_congr_uIoo fun x hx ↦ by
        rw [uIoo_of_le zero_le_one] at hx
        exact hf_eq x hx.1
    have hG : (∫ x in (0 : ℝ)..1, f x ^ 2) = ∫ x in (0 : ℝ)..1, (A * x ^ p0) ^ 2 :=
      intervalIntegral.integral_congr_uIoo fun x hx ↦ by
        rw [uIoo_of_le zero_le_one] at hx
        rw [hf_eq x hx.1]
    rw [hF, hG]
  have hx_eq : xBar f 1 = xBar (fun x : ℝ ↦ A * x ^ p0) 1 := by
    rw [xBar_def, xBar_def, fnH_def, fnH_def, fnF_def, fnF_def]
    have hF : (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, A * x ^ p0 :=
      intervalIntegral.integral_congr_uIoo fun x hx ↦ by
        rw [uIoo_of_le zero_le_one] at hx
        exact hf_eq x hx.1
    have hH : (∫ x in (0 : ℝ)..1, x * f x) = ∫ x in (0 : ℝ)..1, x * (A * x ^ p0) :=
      intervalIntegral.integral_congr_uIoo fun x hx ↦ by
        rw [uIoo_of_le zero_le_one] at hx
        rw [hf_eq x hx.1]
    rw [hF, hH]
  have hx_pos : 0 < xBar f 1 := xBar_pos hf.continuousOn h0 hf_pos zero_lt_one
  have hfx_pos : 0 < f (xBar f 1) := hf_pos (xBar f 1) hx_pos
  have h_prod_eq : lam * f (xBar f 1) = powerLawLambda p0 * f (xBar f 1) := by
    calc
      lam * f (xBar f 1) = yBar f 1 := h1.symm
      _ = yBar (fun x : ℝ ↦ A * x ^ p0) 1 := hy_eq
      _ = powerLawLambda p0 * (A * (xBar (fun x : ℝ ↦ A * x ^ p0) 1) ^ p0) := h2
      _ = powerLawLambda p0 * (A * (xBar f 1) ^ p0) := by rw [hx_eq]
      _ = powerLawLambda p0 * f (xBar f 1) := by rw [hf_eq (xBar f 1) hx_pos]
  exact ⟨A, hA_pos, p0, hp_pos, hf_eq, mul_right_cancel₀ hfx_pos.ne' h_prod_eq⟩

end ElasticityRigidity

/-- Non-vacuity witness for the standing $C^2(0, \infty)$ scale-free GSP hypotheses:
$f(x) = x^2$ satisfies $f \in C^2(0, \infty)$, $f(0^+) = 0$, $f > 0$, and
`HasScaleFreeGSP f (powerLawLambda 2)`. -/
theorem standingHypotheses_nonvacuous :
    ∃ f : ℝ → ℝ, ∃ lam : ℝ,
      ContDiffOn ℝ 2 f (Ioi 0) ∧
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      (∀ x > 0, 0 < f x) ∧
      HasScaleFreeGSP f lam := by
  refine ⟨fun x : ℝ ↦ 1 * x ^ (2 : ℝ), powerLawLambda 2,
    contDiffOn_powerLaw 1 2 2, tendsto_powerLaw_zero 1 (by norm_num),
    fun _ hx ↦ powerLaw_pos zero_lt_one 2 hx,
    hasScaleFreeGSP_powerLaw zero_lt_one (by norm_num)⟩

end Papers.arxiv_2510_22428
