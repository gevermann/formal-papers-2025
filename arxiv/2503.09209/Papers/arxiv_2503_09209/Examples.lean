module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09209.CriticalPoints
public import Papers.arxiv_2503_09209.RegularSolutions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Source Discrepancies and Intended-Domain Non-Vacuity Witnesses

This module establishes genuine-carrier counterexamples for all three compiled-source sign and
inner-product discrepancies and constructs explicit intended-domain non-vacuity witnesses for Urs
Frauenfelder, *Periodic orbits in time-dependent planar Stark-Zeeman systems*
(`arXiv:2503.09209v1`), proved under standard Lean axioms.

## Main declarations

### Part 1: Genuine-Carrier Counterexamples for Compiled-Source Discrepancies
* `Papers.arxiv_2503_09209.literalSkewInner`,
  `Papers.arxiv_2503_09209.literal_l2Inner_self_eq_zero`: the literal skew formula
  $\int_0^1 \mathrm{Re}(i\,\xi(t)\,\overline{\eta(t)})\,dt$ has identically vanishing self-pairing
  on $\mathfrak{L}\mathbb{C}$, whereas `loopInner constOneLoop constOneLoop = 1`.
* `Papers.arxiv_2503_09209.unitMagneticField`,
  `Papers.arxiv_2503_09209.linearMagneticPotential`,
  `Papers.arxiv_2503_09209.rotatingElectricPotential`,
  `Papers.arxiv_2503_09209.unitCircleLoop`,
  `Papers.arxiv_2503_09209.literalMinusStarkZeemanAction`,
  `Papers.arxiv_2503_09209.not_hasDerivAt_zero_literalMinusStarkZeemanAction_unitCircle`,
  `Papers.arxiv_2503_09209.not_isTwistedCriticalPoint_literalMinusMagneticBlownUpAction`:
  on a concrete magnetized non-autonomous periodic Stark-Zeeman orbit ($B = 1$, $\partial_t E \neq
  0$), the corrected action functionals (`+∫ q^* A` and `+𝒜(z)`) are stationary while the literal
  minus-sign functionals (`-∫ q^* A` and `-𝒜(z)`) fail to be stationary.
* `Papers.arxiv_2503_09209.constOneSquaringLoop`,
  `Papers.arxiv_2503_09209.literalMinusCoulombBlownUpAction`,
  `Papers.arxiv_2503_09209.literalMinusCoulombBlownUpAction_ne_pullback`: replacing
  $+\|z\|_{L^2}^{-2}$ by $-\|z\|_{L^2}^{-2}$ yields $-1 \neq +1 = \mathfrak{F}(\Sigma(z))$ on the
  constant unit loop in $\mathfrak{LZ}$.

### Part 2: Intended-Domain Non-Vacuity Witnesses
* `Papers.arxiv_2503_09209.untwistedCollisionalKeplerLoop`,
  `Papers.arxiv_2503_09209.isCriticalPoint_untwistedCollisionalKeplerLoop`: an untwisted
  collisional critical point in $\mathfrak{L^*Z}_0$ with two distinct collision times $[0] \neq
  [\tfrac{1}{2}]$ in $S^1$.
* `Papers.arxiv_2503_09209.transverseTimeDepPotential`,
  `Papers.arxiv_2503_09209.twistedCollisionalTimeDepLoop`,
  `Papers.arxiv_2503_09209.isTwistedCriticalPoint_twistedCollisionalTimeDepLoop`: a twisted
  collisional critical point in $\mathfrak{L^*_-Z}_0$ in a genuinely non-autonomous electric
  potential ($\partial_t E \neq 0$).
* `Papers.arxiv_2503_09209.unitCircleTwistedLift`,
  `Papers.arxiv_2503_09209.magnetized_nonautonomous_joint_witness`: joint inhabitation of a
  magnetized non-autonomous system ($B = 1 \neq 0$, $\partial_t E \neq 0$) by a periodic orbit
  and its blown-up twisted critical point.

## Source correspondence

* Section 2: $L^2$-inner-product convention and magnetic sign in the Lagrangian action
  functional $\mathfrak{F}$.
* Section 3: Coulomb sign in the pulled-back action functional $\Sigma^*\mathfrak{F}$.
* Sections 4, 5, and 7: untwisted and twisted critical points of $\mathcal{F}$ and regularized
  delay equation solutions in collisional and magnetized non-autonomous regimes.

## Formalization Notes

* Section 2: machine-checked counterexample `literal_l2Inner_self_eq_zero` for
  the extraneous factor $i$ in $\int_0^1 \mathrm{Re}(i\,\xi(t)\,\overline{\eta(t)})\,dt$.
* Sections 2–4 (eq. `(11)` `\label{da}`): machine-checked counterexamples
  `not_hasDerivAt_zero_literalMinusStarkZeemanAction_unitCircle` and
  `not_isTwistedCriticalPoint_literalMinusMagneticBlownUpAction` for the magnetic `1`-form sign in
  $\mathfrak{F}$ and $\mathcal{F}$ relative to `(3)` `\label{ode2}` and `(15)` `\label{delay}`.
* Section 3 (eq. `(9)` `\label{pullback}`): machine-checked counterexample
  `literalMinusCoulombBlownUpAction_ne_pullback` for the Coulomb sign $\pm\|z\|_{L^2}^{-2}$ in the
  pulled-back action display relative to eq. `(7)` `\label{pot}`.
  See `README.md#formalization-notes`.
-/

public section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2503_09209

/-! ### Part 1.1: Counterexample for the Skew $L^2$-Inner-Product Formula -/

/-- The literal skew-Hermitian real integral
$\int_0^1 \mathrm{Re}(i\,\xi(t)\,\overline{\eta(t)})\,dt$ on $\mathfrak{L}\mathbb{C}$. -/
noncomputable def literalSkewInner (ξ η : FreeLoop (univ : Set ℂ)) : ℝ :=
  ∫ t in (0 : ℝ)..1, (Complex.I * ξ t * conj (η t)).re

/-- Defining formula for `literalSkewInner`. -/
theorem literalSkewInner_def (ξ η : FreeLoop (univ : Set ℂ)) :
    literalSkewInner ξ η = ∫ t in (0 : ℝ)..1, (Complex.I * ξ t * conj (η t)).re := by rfl

/-- Constant unit loop $t \mapsto 1$ in $\mathfrak{L}\mathbb{C}$. -/
noncomputable def constOneLoop : FreeLoop (univ : Set ℂ) :=
  FreeLoop.ofPeriodic (fun _ ↦ 1) contDiff_const (fun _ ↦ rfl) (fun _ ↦ mem_univ _)

/-- Defining characterization of `constOneLoop` via its periodic lift. -/
theorem periodicLift_constOneLoop : constOneLoop.periodicLift = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem constOneLoop_apply (t : UnitAddCircle) : constOneLoop t = 1 := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t; rfl

/-- Every smooth loop in $\mathfrak{L}\mathbb{C}$ has vanishing self-pairing under
`literalSkewInner`. -/
@[simp, grind =]
theorem literalSkewInner_self_eq_zero (ξ : FreeLoop (univ : Set ℂ)) :
    literalSkewInner ξ ξ = 0 := by
  rw [literalSkewInner_def]
  have hpt : (fun t : ℝ ↦ (Complex.I * ξ t * conj (ξ t)).re) = fun _ ↦ 0 := by
    ext t; simp only [mul_re, mul_im, I_re, I_im, conj_re, conj_im]; ring
  rw [hpt, intervalIntegral.integral_zero]

/-- The Euclidean loop inner product satisfies $\langle 1, 1 \rangle_{L^2} = 1$. -/
@[simp]
theorem loopInner_constOneLoop_self : loopInner constOneLoop constOneLoop = 1 := by
  rw [loopInner_def, periodicLift_constOneLoop, l2Inner_def]; simp

/-- **Counterexample for the skew $L^2$-inner-product formula**: for every loop
$\xi \in \mathfrak{L}\mathbb{C}$, $\int_0^1 \mathrm{Re}(i\,\xi(t)\,\overline{\xi(t)})\,dt = 0$
(collapsing $\{z \in \mathfrak{L}\mathbb{C} : \sqrt{\text{self-pairing}(z)} \neq 0\}$ to
$\emptyset$), whereas `loopInner constOneLoop constOneLoop = 1`. -/
theorem literal_l2Inner_self_eq_zero :
    (∀ ξ : FreeLoop (univ : Set ℂ),
      (∫ t in (0 : ℝ)..1, (Complex.I * ξ t * conj (ξ t)).re) = 0) ∧
    {z : FreeLoop (univ : Set ℂ) | √(literalSkewInner z z) ≠ 0} = ∅ ∧
    loopInner constOneLoop constOneLoop = 1 ∧
    literalSkewInner constOneLoop constOneLoop ≠ loopInner constOneLoop constOneLoop := by
  refine ⟨fun ξ ↦ by rw [← literalSkewInner_def, literalSkewInner_self_eq_zero],
    by ext z; simp, loopInner_constOneLoop_self, ?_⟩
  rw [literalSkewInner_self_eq_zero, loopInner_constOneLoop_self]; exact zero_ne_one

/-! ### Part 1.2: Magnetized Non-Autonomous Orbit & Magnetic Action Sign Counterexample -/

/-- Constant unit magnetic field $B(q) = 1$ on $\mathbb{C}$. -/
def unitMagneticField : ℂ → ℝ := fun _ ↦ 1

/-- Defining formula for `unitMagneticField`. -/
theorem unitMagneticField_def : unitMagneticField = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem unitMagneticField_apply (q : ℂ) : unitMagneticField q = 1 := by rfl

/-- Linear magnetic `1`-form potential $A_q(v) = \frac{1}{2}(-q_2 v_1 + q_1 v_2)$ satisfying
$dA = dq_1 \wedge dq_2 = B\,dq_1 \wedge dq_2$ for $B = 1$. -/
noncomputable def linearMagneticPotential : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
    ((-(2⁻¹ * q.im)) • Complex.reCLM + (2⁻¹ * q.re) • Complex.imCLM)

/-- Defining formula for `linearMagneticPotential`. -/
theorem linearMagneticPotential_def (q : ℂ) :
    linearMagneticPotential q = ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
      ((-(2⁻¹ * q.im)) • Complex.reCLM + (2⁻¹ * q.re) • Complex.imCLM) := by rfl

@[simp, grind =]
theorem linearMagneticPotential_apply (q : ℂ) (v : Fin 1 → ℂ) :
    linearMagneticPotential q v = 2⁻¹ * ((v 0).im * q.re - (v 0).re * q.im) := by
  rw [linearMagneticPotential_def,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ ℂ ℝ (0 : Fin 1) _ v]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; ring

/-- Global smoothness of `linearMagneticPotential`. -/
theorem contDiff_linearMagneticPotential : ContDiff ℝ ∞ linearMagneticPotential := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (𝕜 := ℝ) (E := ℂ) (F := ℝ) :
    (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℝ))
  have hfn : linearMagneticPotential = fun q : ℂ ↦
      L ((-(2⁻¹ * Complex.imCLM q)) • Complex.reCLM +
        (2⁻¹ * Complex.reCLM q) • Complex.imCLM) := rfl
  rw [hfn]
  exact L.contDiff.comp
    ((((contDiff_const.mul Complex.imCLM.contDiff).neg).smul contDiff_const).add
      ((contDiff_const.mul Complex.reCLM.contDiff).smul contDiff_const))

/-- Exactness identity $d(\text{linearMagneticPotential}) = \text{magneticTwoForm}(1)$ on
$\mathbb{C}$. -/
theorem extDeriv_linearMagneticPotential (q : ℂ) :
    extDeriv linearMagneticPotential q = magneticTwoForm unitMagneticField q := by
  have hall : ∀ z ∈ (univ : Set ℂ),
      extDeriv linearMagneticPotential z = magneticTwoForm unitMagneticField z := by
    rw [extDeriv_eq_magneticTwoForm_iff_oneFormRot isOpen_univ
      contDiff_linearMagneticPotential.contDiffOn]
    intro z _
    have hI : (fun w : ℂ ↦ linearMagneticPotential w ![I]) =
        ((2⁻¹ : ℝ) • Complex.reCLM : ℂ →L[ℝ] ℝ) := by ext w; simp [linearMagneticPotential_apply]
    have h1 : (fun w : ℂ ↦ linearMagneticPotential w ![1]) =
        (-(2⁻¹ : ℝ) • Complex.imCLM : ℂ →L[ℝ] ℝ) := by ext w; simp [linearMagneticPotential_apply]
    rw [oneFormRot_def, hI, h1, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    simp only [smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, one_re, I_im, smul_eq_mul,
      unitMagneticField_apply]
    norm_num
  exact hall q (mem_univ q)

private lemma extDeriv_neg_linearMagneticPotential :
    ∀ q ∈ (univ : Set ℂ),
      extDeriv (-linearMagneticPotential) q = magneticTwoForm (-unitMagneticField) q := by
  have hA_neg : ContDiffOn ℝ ∞ (-linearMagneticPotential) (univ : Set ℂ) :=
    contDiff_linearMagneticPotential.neg.contDiffOn
  rw [extDeriv_eq_magneticTwoForm_iff_oneFormRot isOpen_univ hA_neg]
  intro z _
  have hI : (fun w : ℂ ↦ (-linearMagneticPotential) w ![I]) =
      (-(2⁻¹ : ℝ) • Complex.reCLM : ℂ →L[ℝ] ℝ) := by ext w; simp [linearMagneticPotential_apply]
  have h1 : (fun w : ℂ ↦ (-linearMagneticPotential) w ![1]) =
      ((2⁻¹ : ℝ) • Complex.imCLM : ℂ →L[ℝ] ℝ) := by ext w; simp [linearMagneticPotential_apply]
  rw [oneFormRot_def, hI, h1, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  simp only [smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, one_re, I_im, smul_eq_mul,
    Pi.neg_apply, unitMagneticField_apply]
  norm_num

private noncomputable def rotatingElectricRaw (q : ℂ) (s : ℝ) : ℝ :=
  -(1 - 2 * Real.pi - 4 * Real.pi ^ 2) * (q * Complex.exp (-2 * Real.pi * I * s)).re

private lemma periodic_rotatingElectricRaw (q : ℂ) : Periodic (rotatingElectricRaw q) 1 := by
  intro s; dsimp only [rotatingElectricRaw]; congr 2
  rw [show -2 * Real.pi * I * ((s + 1 : ℝ) : ℂ) = -2 * Real.pi * I * (s : ℂ) - 2 * Real.pi * I by
    push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- Time-dependent rotating linear electric potential
$E_t(q) = -(1 - 2\pi - 4\pi^2)\,\mathrm{Re}(q\,e^{-2\pi i t})$ on $\mathbb{C} \times S^1$. -/
noncomputable def rotatingElectricPotential (q : ℂ) (t : UnitAddCircle) : ℝ :=
  (periodic_rotatingElectricRaw q).lift t

/-- Defining formula for `rotatingElectricPotential` at a real time representative. -/
theorem rotatingElectricPotential_def (q : ℂ) (s : ℝ) :
    rotatingElectricPotential q (s : UnitAddCircle) =
      -(1 - 2 * Real.pi - 4 * Real.pi ^ 2) * (q * Complex.exp (-2 * Real.pi * I * s)).re :=
  (periodic_rotatingElectricRaw q).lift_coe s

@[simp, grind =]
theorem rotatingElectricPotential_coe (q : ℂ) (s : ℝ) :
    rotatingElectricPotential q (s : UnitAddCircle) =
      -(1 - 2 * Real.pi - 4 * Real.pi ^ 2) * (q * Complex.exp (-2 * Real.pi * I * s)).re :=
  (periodic_rotatingElectricRaw q).lift_coe s

/-- Manifold smoothness of `rotatingElectricPotential` on $\mathbb{C} \times S^1$. -/
theorem isSmoothElectricPotential_rotating :
    IsSmoothElectricPotential (univ : Set ℂ) rotatingElectricPotential := by
  rw [isSmoothElectricPotential_iff_contDiffOn isOpen_univ]
  have hfn : (fun p : ℂ × ℝ ↦ rotatingElectricPotential p.1 (p.2 : UnitAddCircle)) =
      fun p : ℂ × ℝ ↦ -(1 - 2 * Real.pi - 4 * Real.pi ^ 2) *
        Complex.reCLM (p.1 * Complex.exp (-2 * Real.pi * I * (p.2 : ℂ))) :=
    funext fun p ↦ rotatingElectricPotential_coe p.1 p.2
  rw [hfn]
  exact (contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_fst.mul
    (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))))).contDiffOn

/-- Non-autonomy of `rotatingElectricPotential`: its time derivative at $t = 0$, $q = i$ is
$-(1 - 2\pi - 4\pi^2)\,(2\pi) \neq 0$. -/
theorem timeDerivElectric_rotating_ne_zero :
    timeDerivElectric rotatingElectricPotential 0 Complex.I ≠ 0 := by
  rw [timeDerivElectric_def]
  let c : ℝ := -(1 - 2 * Real.pi - 4 * Real.pi ^ 2)
  have hfn : (fun s : ℝ ↦ rotatingElectricPotential I (s : UnitAddCircle)) =
      fun s : ℝ ↦ c * Complex.reCLM (I * Complex.exp (-2 * Real.pi * I * (s : ℂ))) :=
    funext fun s ↦ rotatingElectricPotential_coe I s
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * Real.pi * I * (s : ℂ)) (-2 * Real.pi * I) 0 :=
    (((Complex.ofRealCLM.hasFDerivAt (x := 0)).hasDerivAt).const_mul
      (-2 * Real.pi * I)).congr_deriv (by simp)
  have hre : HasDerivAt
      (fun s : ℝ ↦ c * Complex.reCLM (I * Complex.exp (-2 * Real.pi * I * (s : ℂ))))
      (c * (I * (Complex.exp (-2 * Real.pi * I * ((0 : ℝ) : ℂ)) * (-2 * Real.pi * I))).re) 0 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hlin.cexp.const_mul I)).const_mul c
  rw [hfn, hre.deriv]
  have heval : (I * (Complex.exp (-2 * Real.pi * I * ((0 : ℝ) : ℂ)) * (-2 * Real.pi * I))).re =
      2 * Real.pi := by
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [show I * (-2 * Real.pi * I) = (-2 * Real.pi : ℂ) * (I * I) by ring, I_mul_I]
    simp [mul_re]
  rw [heval]
  exact (mul_pos (by dsimp [c]; nlinarith [Real.two_le_pi]) (by positivity)).ne'

private lemma complexGrad_rotatingElectricPotential (s : ℝ) (q : ℂ) :
    complexGrad (electricPotentialAt rotatingElectricPotential (s : UnitAddCircle)) q =
      ((-(1 - 2 * Real.pi - 4 * Real.pi ^ 2) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * s) := by
  let c : ℝ := -(1 - 2 * Real.pi - 4 * Real.pi ^ 2)
  let w : ℂ := Complex.exp (-2 * Real.pi * I * s)
  let L : ℂ →L[ℝ] ℝ := c • (Complex.reCLM.comp (ContinuousLinearMap.lsmul ℝ ℂ w))
  have hfn : electricPotentialAt rotatingElectricPotential (s : UnitAddCircle) = L := by
    ext z
    simp only [electricPotentialAt_apply, rotatingElectricPotential_coe, L, c, w, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    rw [mul_comm z]
  have hconj : conj w = Complex.exp (2 * Real.pi * I * s) := by
    dsimp [w]; rw [← Complex.exp_conj]; congr 1; simp [map_mul, map_neg, map_ofNat, conj_ofReal]
  rw [complexGrad_def, hfn, L.fderiv, ← hconj]
  apply Complex.ext
  · simp only [L, c, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, add_re, ofReal_re, mul_re, I_re, I_im,
      one_re, one_im, ofReal_im, conj_re, conj_im]
    ring
  · simp only [L, c, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, add_im, ofReal_im, mul_im, mul_re, I_re, I_im,
      ofReal_re, conj_re, conj_im]
    ring

private noncomputable def unitCircleCurve (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * I * t)

private lemma norm_unitCircleCurve (t : ℝ) : ‖unitCircleCurve t‖ = 1 := by
  dsimp [unitCircleCurve]
  rw [show 2 * Real.pi * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma contDiff_unitCircleCurve : ContDiff ℝ ∞ unitCircleCurve :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma periodic_unitCircleCurve : Periodic unitCircleCurve 1 := fun t ↦ by
  dsimp [unitCircleCurve]
  rw [show 2 * Real.pi * I * ((t + 1 : ℝ) : ℂ) = 2 * Real.pi * I * (t : ℂ) + 2 * Real.pi * I by
    push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma hasDerivAt_unitCircleCurve (t : ℝ) :
    HasDerivAt unitCircleCurve ((2 * Real.pi * I) * unitCircleCurve t) t := by
  dsimp [unitCircleCurve]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * I * (s : ℂ)) (2 * Real.pi * I) t :=
    (((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).const_mul
      (2 * Real.pi * I)).congr_deriv (by simp)
  exact hlin.cexp.congr_deriv (by ring)

private lemma deriv_unitCircleCurve :
    deriv unitCircleCurve = fun t ↦ (2 * Real.pi * I) * unitCircleCurve t :=
  funext fun t ↦ (hasDerivAt_unitCircleCurve t).deriv

private lemma deriv2_unitCircleCurve (t : ℝ) :
    deriv (deriv unitCircleCurve) t = -((4 * Real.pi ^ 2 : ℝ) : ℂ) * unitCircleCurve t := by
  rw [deriv_unitCircleCurve, ((hasDerivAt_unitCircleCurve t).const_mul (2 * Real.pi * I)).deriv]
  calc (2 * Real.pi * I) * ((2 * Real.pi * I) * unitCircleCurve t)
      = (4 * Real.pi ^ 2 : ℂ) * (I * I) * unitCircleCurve t := by ring
    _ = -((4 * Real.pi ^ 2 : ℝ) : ℂ) * unitCircleCurve t := by rw [I_mul_I]; push_cast; ring

/-- Unit-circle periodic loop $q(t) = e^{2\pi i t}$ in $\mathfrak{LQ}$ for $\mathfrak{Q}_0 =
\mathbb{C}$. -/
noncomputable def unitCircleLoop : FreeLoop (puncturedDomain (univ : Set ℂ)) :=
  FreeLoop.ofPeriodic unitCircleCurve contDiff_unitCircleCurve periodic_unitCircleCurve
    fun t ↦ ⟨mem_univ _, norm_ne_zero_iff.mp (by rw [norm_unitCircleCurve]; exact one_ne_zero)⟩

/-- Defining characterization of `unitCircleLoop` via its periodic lift. -/
theorem periodicLift_unitCircleLoop :
    unitCircleLoop.periodicLift = fun t : ℝ ↦ Complex.exp (2 * Real.pi * I * t) := by rfl

@[simp, grind =]
theorem unitCircleLoop_coe (t : ℝ) :
    unitCircleLoop (t : UnitAddCircle) = Complex.exp (2 * Real.pi * I * t) := by rfl

/-- `unitCircleLoop` solves the second-order Stark-Zeeman periodic orbit equation for
`unitMagneticField` ($B = 1$) and `rotatingElectricPotential`, and is a critical point of the
corrected action functional `starkZeemanAction`. -/
theorem isStarkZeemanPeriodicOrbit_and_criticalPoint_unitCircleLoop :
    IsStarkZeemanPeriodicOrbit (univ : Set ℂ) unitMagneticField rotatingElectricPotential
      unitCircleLoop ∧
    IsCriticalPointStarkZeemanAction linearMagneticPotential rotatingElectricPotential
      unitCircleLoop := by
  have hE := isSmoothElectricPotential_rotating
  have hdA : ∀ q ∈ (univ : Set ℂ),
      extDeriv linearMagneticPotential q = magneticTwoForm unitMagneticField q :=
    fun q _ ↦ extDeriv_linearMagneticPotential q
  have hode : IsStarkZeemanPeriodicOrbit (univ : Set ℂ) unitMagneticField
      rotatingElectricPotential unitCircleLoop := by
    rw [isStarkZeemanPeriodicOrbit_iff_coulomb isOpen_univ _ hE]
    intro x
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hp : unitCircleLoop.periodicLift = unitCircleCurve := rfl
    have hnorm : ‖unitCircleLoop (s : UnitAddCircle)‖ = 1 := norm_unitCircleCurve s
    rw [loopSecondDeriv_coe, loopDeriv_coe, hp, deriv2_unitCircleCurve s, deriv_unitCircleCurve,
      complexGrad_rotatingElectricPotential s, hnorm, unitMagneticField_apply, unitCircleLoop_coe]
    dsimp [unitCircleCurve]; push_cast
    linear_combination 2 * (Real.pi : ℂ) * Complex.exp (2 * Real.pi * I * s) * Complex.I_sq
  exact ⟨hode, (isCriticalPointStarkZeemanAction_iff_isStarkZeemanPeriodicOrbit
    isOpen_univ contDiff_linearMagneticPotential.contDiffOn hdA hE unitCircleLoop).mpr hode⟩

/-- The literal minus-sign action functional
$\int_0^1 \bigl(\frac{1}{2}|\dot{q}(t)|^2 - A_{q(t)}(\dot{q}(t)) - V_t(q(t))\bigr)\,dt$
obtained by writing $-\int_{S^1} q^* A$ instead of $+\int_{S^1} q^* A$. -/
noncomputable def literalMinusStarkZeemanAction (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : UnitAddCircle → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (‖deriv (fun s : ℝ ↦ q s) t‖ ^ 2 / 2 - A (q t) ![deriv (fun s : ℝ ↦ q s) t] -
      starkZeemanPotential E t (q t))

/-- Defining formula for `literalMinusStarkZeemanAction`. -/
theorem literalMinusStarkZeemanAction_def (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : UnitAddCircle → ℂ) :
    literalMinusStarkZeemanAction A E q =
      ∫ t in (0 : ℝ)..1,
        (‖deriv (fun s : ℝ ↦ q s) t‖ ^ 2 / 2 - A (q t) ![deriv (fun s : ℝ ↦ q s) t] -
          starkZeemanPotential E t (q t)) := by rfl

/-- Along the radial variation $\xi = q$ of `unitCircleLoop`, the literal minus-sign action
functional has nonzero derivative $-4\pi$ at $s = 0$. -/
theorem hasDerivAt_literalMinusStarkZeemanAction_unitCircle :
    HasDerivAt
      (fun s : ℝ ↦ literalMinusStarkZeemanAction linearMagneticPotential rotatingElectricPotential
        (fun t ↦ unitCircleLoop t + (s : ℂ) * unitCircleLoop t))
      (-4 * Real.pi) 0 := by
  let ξ : FreeLoop (univ : Set ℂ) := unitCircleLoop.map_subset (subset_univ _)
  have hE := isSmoothElectricPotential_rotating
  have hA_neg : ContDiffOn ℝ ∞ (-linearMagneticPotential) (univ : Set ℂ) :=
    contDiff_linearMagneticPotential.neg.contDiffOn
  obtain ⟨ε, hε_pos, hmem⟩ :=
    exists_pos_forall_variation_mem (isOpen_puncturedDomain isOpen_univ) unitCircleLoop ξ
  have hev :
      (fun s : ℝ ↦ literalMinusStarkZeemanAction linearMagneticPotential rotatingElectricPotential
        (fun t ↦ unitCircleLoop t + (s : ℂ) * unitCircleLoop t)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ starkZeemanAction (-linearMagneticPotential) rotatingElectricPotential
        (fun t ↦ unitCircleLoop t + (s : ℂ) * ξ t) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε_pos)] with s hs
    have hs_abs : |s| < ε := by simpa [Real.dist_eq] using hs
    let γ : ℝ → ℂ := fun t ↦ unitCircleLoop.periodicLift t + (s : ℂ) * ξ.periodicLift t
    have hγ_sm : ContDiff ℝ ∞ γ :=
      unitCircleLoop.contDiff_periodicLift.add (contDiff_const.mul ξ.contDiff_periodicLift)
    have hdγ_sm : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ_sm).2
    have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t ↦ (hmem s hs_abs t).2
    have hderiv_eq : ∀ t : ℝ,
        deriv (fun u : ℝ ↦ unitCircleLoop u + (s : ℂ) * unitCircleLoop u) t = deriv γ t :=
      fun _ ↦ rfl
    have hderiv_ξ : ∀ t : ℝ,
        deriv (fun u : ℝ ↦ unitCircleLoop u + (s : ℂ) * ξ u) t = deriv γ t := fun _ ↦ rfl
    have hE_lift := (isSmoothElectricPotential_iff_contDiffOn isOpen_univ
      rotatingElectricPotential).mp hE
    have hcont₁ : Continuous (fun t : ℝ ↦
        ‖deriv γ t‖ ^ 2 / 2 - starkZeemanPotential rotatingElectricPotential t (γ t)) := by
      have hkin : Continuous (fun t : ℝ ↦ ‖deriv γ t‖ ^ 2 / 2) :=
        (hdγ_sm.continuous.norm.pow 2).div_const 2
      have helec : Continuous (fun t : ℝ ↦ rotatingElectricPotential (γ t) t) :=
        hE_lift.continuousOn.comp_continuous (hγ_sm.continuous.prodMk continuous_id)
          fun _ ↦ ⟨trivial, trivial⟩
      have hcoul : Continuous (fun t : ℝ ↦ ‖γ t‖⁻¹) :=
        hγ_sm.continuous.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr (hγ_ne t)
      have hpot : Continuous (fun t : ℝ ↦
          starkZeemanPotential rotatingElectricPotential t (γ t)) := by
        rw [show (fun t : ℝ ↦ starkZeemanPotential rotatingElectricPotential t (γ t)) =
          fun t : ℝ ↦ rotatingElectricPotential (γ t) t - ‖γ t‖⁻¹ from
          funext fun t ↦ starkZeemanPotential_def _ _ _]
        exact helec.sub hcoul
      exact hkin.sub hpot
    have hcont₂ : Continuous (fun t : ℝ ↦ linearMagneticPotential (γ t) ![deriv γ t]) := by
      simp_rw [linearMagneticPotential_apply, Matrix.cons_val_zero]
      exact continuous_const.mul
        (((Complex.continuous_im.comp hdγ_sm.continuous).mul
            (Complex.continuous_re.comp hγ_sm.continuous)).sub
          ((Complex.continuous_re.comp hdγ_sm.continuous).mul
            (Complex.continuous_im.comp hγ_sm.continuous)))
    rw [literalMinusStarkZeemanAction_def, starkZeemanAction_eq_sub_potential]
    simp_rw [hderiv_eq, hderiv_ξ]
    have hcongr_lhs :
        (∫ t in (0 : ℝ)..1,
          (‖deriv γ t‖ ^ 2 / 2 -
            linearMagneticPotential (unitCircleLoop t + (s : ℂ) * unitCircleLoop t) ![deriv γ t] -
            starkZeemanPotential rotatingElectricPotential t
              (unitCircleLoop t + (s : ℂ) * unitCircleLoop t))) =
        ∫ t in (0 : ℝ)..1,
          ((‖deriv γ t‖ ^ 2 / 2 - starkZeemanPotential rotatingElectricPotential t (γ t)) -
            linearMagneticPotential (γ t) ![deriv γ t]) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        change ‖deriv γ t‖ ^ 2 / 2 - linearMagneticPotential (γ t) ![deriv γ t] -
            starkZeemanPotential rotatingElectricPotential t (γ t) = _
        ring
    have hcongr_rhs :
        (∫ t in (0 : ℝ)..1,
          ((-linearMagneticPotential) (unitCircleLoop t + (s : ℂ) * ξ t)) ![deriv γ t]) =
        ∫ t in (0 : ℝ)..1, -(linearMagneticPotential (γ t) ![deriv γ t]) := rfl
    have hcongr_mid :
        (∫ t in (0 : ℝ)..1,
          (‖deriv γ t‖ ^ 2 / 2 -
            starkZeemanPotential rotatingElectricPotential t (unitCircleLoop t + (s : ℂ) * ξ t))) =
        ∫ t in (0 : ℝ)..1,
          (‖deriv γ t‖ ^ 2 / 2 - starkZeemanPotential rotatingElectricPotential t (γ t)) := rfl
    rw [hcongr_lhs, hcongr_mid, hcongr_rhs,
      intervalIntegral.integral_sub (hcont₁.intervalIntegrable 0 1)
        (hcont₂.intervalIntegrable 0 1),
      intervalIntegral.integral_neg, sub_eq_add_neg]
  have hd_neg := hasDerivAt_starkZeemanAction isOpen_univ hA_neg
    extDeriv_neg_linearMagneticPotential hE unitCircleLoop ξ
  refine (hd_neg.congr_of_eventuallyEq hev).congr_deriv ?_
  have hode := isStarkZeemanPeriodicOrbit_and_criticalPoint_unitCircleLoop.1
  have hpt : (fun t : ℝ ↦
      ((loopSecondDeriv unitCircleLoop t +
        ((-unitMagneticField) (unitCircleLoop t) : ℂ) * I * loopDeriv unitCircleLoop t +
        complexGrad (starkZeemanPotential rotatingElectricPotential t) (unitCircleLoop t)) *
        conj (ξ.periodicLift t)).re) = fun _ ↦ 4 * Real.pi := by
    ext t
    have hsum : loopSecondDeriv unitCircleLoop t +
        ((-unitMagneticField) (unitCircleLoop t) : ℂ) * I * loopDeriv unitCircleLoop t +
        complexGrad (starkZeemanPotential rotatingElectricPotential t) (unitCircleLoop t) =
        -2 * (unitMagneticField (unitCircleLoop t) : ℂ) * I * loopDeriv unitCircleLoop t := by
      simp only [Pi.neg_apply, ofReal_neg]; linear_combination hode t
    have hp : unitCircleLoop.periodicLift = unitCircleCurve := rfl
    have hξp : ξ.periodicLift t = unitCircleCurve t := rfl
    rw [hsum, loopDeriv_coe, hp, deriv_unitCircleCurve, hξp, unitMagneticField_apply]
    have hmul : (-2 * ((1 : ℝ) : ℂ) * I * ((2 * Real.pi * I) * unitCircleCurve t)) *
        conj (unitCircleCurve t) =
        (4 * Real.pi : ℂ) * (unitCircleCurve t * conj (unitCircleCurve t)) := by
      calc (-2 * ((1 : ℝ) : ℂ) * I * ((2 * Real.pi * I) * unitCircleCurve t)) *
              conj (unitCircleCurve t)
          = (-4 * Real.pi : ℂ) * (I * I) * (unitCircleCurve t * conj (unitCircleCurve t)) := by
            push_cast; ring
        _ = (4 * Real.pi : ℂ) * (unitCircleCurve t * conj (unitCircleCurve t)) := by
            rw [I_mul_I]; ring
    rw [hmul, mul_conj, normSq_eq_norm_sq, norm_unitCircleCurve t]; simp
  rw [l2Inner_def, hpt, intervalIntegral.integral_const]; ring

/-- **Counterexample for the magnetic action sign**: although `unitCircleLoop` is a periodic
Stark-Zeeman orbit for `unitMagneticField` and `rotatingElectricPotential`, the literal minus-sign
action functional `literalMinusStarkZeemanAction` fails to have vanishing first variation at
`unitCircleLoop`. -/
theorem not_hasDerivAt_zero_literalMinusStarkZeemanAction_unitCircle :
    IsStarkZeemanPeriodicOrbit (univ : Set ℂ) unitMagneticField rotatingElectricPotential
      unitCircleLoop ∧
    ¬ HasDerivAt
      (fun s : ℝ ↦ literalMinusStarkZeemanAction linearMagneticPotential rotatingElectricPotential
        (fun t ↦ unitCircleLoop t + (s : ℂ) * unitCircleLoop t))
      0 0 := by
  refine ⟨isStarkZeemanPeriodicOrbit_and_criticalPoint_unitCircleLoop.1, fun h0 ↦ ?_⟩
  linarith [hasDerivAt_literalMinusStarkZeemanAction_unitCircle.unique h0, Real.pi_pos]

/-! ### Part 1.3: Counterexample for the Blown-Up Coulomb Pullback Sign -/

/-- Constant unit loop $\tau \mapsto 1$ in the noncollisional squaring domain
$\mathfrak{LZ} = C^\infty(S^1, \mathbb{C} \setminus \{0\})$. -/
noncomputable def constOneSquaringLoop : FreeLoop (squaringDomain (univ : Set ℂ)) :=
  FreeLoop.ofPeriodic (fun _ ↦ 1) contDiff_const (fun _ ↦ rfl)
    fun _ ↦ mem_squaringDomain_iff.mpr ⟨mem_univ _, one_ne_zero⟩

/-- Defining characterization of `constOneSquaringLoop` via its periodic lift. -/
theorem periodicLift_constOneSquaringLoop :
    constOneSquaringLoop.periodicLift = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem constOneSquaringLoop_apply (t : UnitAddCircle) : constOneSquaringLoop t = 1 := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t; rfl

/-- The literal blown-up action expression
$\mathcal{K}(z) - \mathcal{A}(z) - \mathcal{C}(z) - \mathcal{E}(z)$ with a minus sign on the
Coulomb term $-\|z\|_{L^2}^{-2}$. -/
noncomputable def literalMinusCoulombBlownUpAction (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) : ℝ :=
  kineticPart z - magneticPart A z - coulombPart z - electricPart E z

/-- Defining formula for `literalMinusCoulombBlownUpAction`. -/
theorem literalMinusCoulombBlownUpAction_def (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) :
    literalMinusCoulombBlownUpAction A E z =
      kineticPart z - magneticPart A z - coulombPart z - electricPart E z := by rfl

/-- **Counterexample for the Coulomb pullback sign**: for $A = 0$, $E = 0$, and the constant unit
loop $z(\tau) = 1$ in $\mathfrak{LZ}$, the pullback action satisfies
$\mathfrak{F}(\Sigma(z)) = \mathcal{F}(z) = 1$, whereas replacing $+\mathcal{C}(z)$ by
$-\mathcal{C}(z)$ yields $-1 \neq \mathfrak{F}(\Sigma(z))$. -/
theorem literalMinusCoulombBlownUpAction_ne_pullback :
    starkZeemanAction (fun _ ↦ 0) (fun _ _ ↦ 0) (loopBlowUp constOneSquaringLoop) = 1 ∧
    blownUpAction (fun _ ↦ 0) (fun _ _ ↦ 0) constOneSquaringLoop.periodicLift = 1 ∧
    literalMinusCoulombBlownUpAction (fun _ ↦ 0) (fun _ _ ↦ 0)
      constOneSquaringLoop.periodicLift = -1 ∧
    literalMinusCoulombBlownUpAction (fun _ ↦ 0) (fun _ _ ↦ 0)
      constOneSquaringLoop.periodicLift ≠
      starkZeemanAction (fun _ ↦ 0) (fun _ _ ↦ 0) (loopBlowUp constOneSquaringLoop) := by
  have hE : IsSmoothElectricPotential (univ : Set ℂ) (fun _ _ ↦ 0) :=
    (isSmoothElectricPotential_iff_contDiffOn isOpen_univ _).mpr contDiffOn_const
  have hp : constOneSquaringLoop.periodicLift = fun _ : ℝ ↦ (1 : ℂ) := rfl
  have hnorm : normSqIntegral (fun _ : ℝ ↦ (1 : ℂ)) = 1 := by rw [normSqIntegral_def]; simp
  have hkin : kineticPart (fun _ : ℝ ↦ (1 : ℂ)) = 0 := by
    rw [kineticPart_def, show deriv (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 from
      funext fun _ ↦ deriv_const _ 1]
    simp [normSqIntegral_def]
  have hmag : magneticPart (fun _ ↦ 0) (fun _ : ℝ ↦ (1 : ℂ)) = 0 := by rw [magneticPart_def]; simp
  have hcoul : coulombPart (fun _ : ℝ ↦ (1 : ℂ)) = 1 := by rw [coulombPart_def, hnorm, inv_one]
  have helec : electricPart (fun _ _ ↦ 0) (fun _ : ℝ ↦ (1 : ℂ)) = 0 := by
    rw [electricPart_def]; simp
  have hblow : blownUpAction (fun _ ↦ 0) (fun _ _ ↦ 0) constOneSquaringLoop.periodicLift = 1 := by
    rw [hp, blownUpAction_def, hkin, hmag, hcoul, helec]; norm_num
  have hpull : starkZeemanAction (fun _ ↦ 0) (fun _ _ ↦ 0) (loopBlowUp constOneSquaringLoop) =
      1 := by rw [starkZeemanAction_loopBlowUp _ hE constOneSquaringLoop, hblow]
  have hlit : literalMinusCoulombBlownUpAction (fun _ ↦ 0) (fun _ _ ↦ 0)
      constOneSquaringLoop.periodicLift = -1 := by
    rw [hp, literalMinusCoulombBlownUpAction_def, hkin, hmag, hcoul, helec]; norm_num
  exact ⟨hpull, hblow, hlit, by rw [hlit, hpull]; norm_num⟩

/-! ### Trigonometric Integral & Real Sine-Curve Helpers for Collisional Witnesses -/

private lemma integral_cos_two_nat_mul_pi {n : ℕ} (hn : n ≠ 0) :
    ∫ τ in (0 : ℝ)..1, Real.cos (2 * ((n : ℝ) * Real.pi * τ)) = 0 := by
  let a : ℝ := 2 * (n : ℝ) * Real.pi
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn)) Real.pi_pos.ne'
  let F : ℝ → ℝ := fun τ ↦ Real.sin (a * τ) / a
  have hF : ∀ τ : ℝ, HasDerivAt F (Real.cos (2 * ((n : ℝ) * Real.pi * τ))) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a τ :=
      ((hasDerivAt_id τ).const_mul a).congr_deriv (mul_one a)
    refine (hlin.sin.div_const a).congr_deriv ?_
    rw [mul_div_cancel_right₀ _ ha]; dsimp [a]; ring_nf
  have hcont : Continuous (fun τ : ℝ ↦ Real.cos (2 * ((n : ℝ) * Real.pi * τ))) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ)
    (hcont.intervalIntegrable 0 1)]
  dsimp [F, a]
  rw [mul_zero, Real.sin_zero, zero_div, sub_zero,
    show 2 * (n : ℝ) * Real.pi * 1 = ((2 * (n : ℤ) : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi, zero_div]

private lemma integral_sin_sq_nat_mul_pi {n : ℕ} (hn : n ≠ 0) :
    ∫ τ in (0 : ℝ)..1, Real.sin ((n : ℝ) * Real.pi * τ) ^ 2 = 1 / 2 := by
  have hpt : (fun τ : ℝ ↦ Real.sin ((n : ℝ) * Real.pi * τ) ^ 2) =
      fun τ : ℝ ↦ (1 : ℝ) / 2 - (1 / 2) * Real.cos (2 * ((n : ℝ) * Real.pi * τ)) := funext fun τ ↦
    by linarith [Real.cos_two_mul ((n : ℝ) * Real.pi * τ),
      Real.sin_sq_add_cos_sq ((n : ℝ) * Real.pi * τ)]
  have hcont : Continuous (fun τ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * ((n : ℝ) * Real.pi * τ))) :=
    continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.mul continuous_id)))
  rw [hpt, intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_two_nat_mul_pi hn]
  norm_num

private lemma integral_cos_sq_nat_mul_pi {n : ℕ} (hn : n ≠ 0) :
    ∫ τ in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * τ) ^ 2 = 1 / 2 := by
  have hpt : (fun τ : ℝ ↦ Real.cos ((n : ℝ) * Real.pi * τ) ^ 2) =
      fun τ : ℝ ↦ (1 : ℝ) / 2 + (1 / 2) * Real.cos (2 * ((n : ℝ) * Real.pi * τ)) := funext fun τ ↦
    by linarith [Real.cos_two_mul ((n : ℝ) * Real.pi * τ)]
  have hcont : Continuous (fun τ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * ((n : ℝ) * Real.pi * τ))) :=
    continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.mul continuous_id)))
  rw [hpt, intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_two_nat_mul_pi hn]
  norm_num

private noncomputable def realSinCurve (c a : ℝ) (τ : ℝ) : ℂ :=
  ((c * Real.sin (a * τ) : ℝ) : ℂ)

private lemma contDiff_realSinCurve (c a : ℝ) : ContDiff ℝ ∞ (realSinCurve c a) :=
  Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private lemma hasDerivAt_realSinCurve (c a τ : ℝ) :
    HasDerivAt (realSinCurve c a) (((c * a * Real.cos (a * τ) : ℝ) : ℂ)) τ := by
  have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a τ :=
    ((hasDerivAt_id τ).const_mul a).congr_deriv (mul_one a)
  have hsin : HasDerivAt (fun u : ℝ ↦ c * Real.sin (a * u)) (c * a * Real.cos (a * τ)) τ :=
    (hlin.sin.const_mul c).congr_deriv (by ring)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hsin

private lemma deriv_realSinCurve (c a : ℝ) :
    deriv (realSinCurve c a) = fun τ ↦ ((c * a * Real.cos (a * τ) : ℝ) : ℂ) :=
  funext fun τ ↦ (hasDerivAt_realSinCurve c a τ).deriv

private lemma deriv2_realSinCurve (c a τ : ℝ) :
    deriv (deriv (realSinCurve c a)) τ = -((a ^ 2 : ℝ) : ℂ) * realSinCurve c a τ := by
  rw [deriv_realSinCurve]
  have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a τ :=
    ((hasDerivAt_id τ).const_mul a).congr_deriv (mul_one a)
  have hcos : HasDerivAt (fun u : ℝ ↦ c * a * Real.cos (a * u))
      (-(c * a ^ 2 * Real.sin (a * τ))) τ :=
    (hlin.cos.const_mul (c * a)).congr_deriv (by ring)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hcos
  change HasDerivAt (fun u : ℝ ↦ ((c * a * Real.cos (a * u) : ℝ) : ℂ)) _ τ at hc
  rw [hc.deriv]; dsimp [realSinCurve]; push_cast; ring

private lemma normSqIntegral_realSinCurve (c : ℝ) (n : ℕ) (hn : n ≠ 0) :
    normSqIntegral (realSinCurve c ((n : ℝ) * Real.pi)) = c ^ 2 / 2 := by
  rw [normSqIntegral_def]
  have hpt : (fun s : ℝ ↦ ‖realSinCurve c ((n : ℝ) * Real.pi) s‖ ^ 2) =
      fun s : ℝ ↦ c ^ 2 * Real.sin ((n : ℝ) * Real.pi * s) ^ 2 := funext fun s ↦ by
    dsimp [realSinCurve]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [hpt, intervalIntegral.integral_const_mul, integral_sin_sq_nat_mul_pi hn]; ring

private lemma normSqIntegral_deriv_realSinCurve (c : ℝ) (n : ℕ) (hn : n ≠ 0) :
    normSqIntegral (deriv (realSinCurve c ((n : ℝ) * Real.pi))) =
      c ^ 2 * ((n : ℝ) * Real.pi) ^ 2 / 2 := by
  rw [normSqIntegral_def, deriv_realSinCurve]
  have hpt : (fun s : ℝ ↦ ‖((c * ((n : ℝ) * Real.pi) *
        Real.cos ((n : ℝ) * Real.pi * s) : ℝ) : ℂ)‖ ^ 2) =
      fun s : ℝ ↦ (c ^ 2 * ((n : ℝ) * Real.pi) ^ 2) *
        Real.cos ((n : ℝ) * Real.pi * s) ^ 2 := funext fun s ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  rw [hpt, intervalIntegral.integral_const_mul, integral_cos_sq_nat_mul_pi hn]; ring

/-! ### Part 2.1: Untwisted Collisional Critical Point with Two Distinct Collision Times -/

/-- Squared $L^2$ norm $N_+ = (16\pi^2)^{-1/3} > 0$ of the period-`1` untwisted collisional Kepler
loop $z_+(\tau) = \sqrt{2 N_+}\,\sin(2\pi\tau)$. -/
noncomputable def untwistedCollisionalNormSq : ℝ :=
  ((4 * Real.pi) ^ 2)⁻¹ ^ ((3 : ℝ)⁻¹)

/-- Defining formula for `untwistedCollisionalNormSq`. -/
theorem untwistedCollisionalNormSq_def :
    untwistedCollisionalNormSq = ((4 * Real.pi) ^ 2)⁻¹ ^ ((3 : ℝ)⁻¹) := by rfl

/-- Strict positivity of `untwistedCollisionalNormSq`. -/
theorem untwistedCollisionalNormSq_pos : 0 < untwistedCollisionalNormSq := by
  rw [untwistedCollisionalNormSq_def]; positivity

private lemma untwistedCollisionalNormSq_cube :
    untwistedCollisionalNormSq ^ 3 = ((4 * Real.pi) ^ 2)⁻¹ := by
  rw [untwistedCollisionalNormSq_def, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul (by positivity)]
  norm_num

private noncomputable def untwistedCollisionalCurve : ℝ → ℂ :=
  realSinCurve (√(2 * untwistedCollisionalNormSq)) (2 * Real.pi)

private lemma periodic_untwistedCollisionalCurve : Periodic untwistedCollisionalCurve 1 :=
  fun τ ↦ by
    dsimp [untwistedCollisionalCurve, realSinCurve]; congr 2
    rw [show 2 * Real.pi * (τ + 1) = 2 * Real.pi * τ + 2 * Real.pi by ring, Real.sin_add_two_pi]

private lemma normSqIntegral_untwistedCollisionalCurve :
    normSqIntegral untwistedCollisionalCurve = untwistedCollisionalNormSq := by
  dsimp [untwistedCollisionalCurve]
  rw [show (2 : ℝ) * Real.pi = ((2 : ℕ) : ℝ) * Real.pi by norm_num,
    normSqIntegral_realSinCurve _ 2 (by decide),
    Real.sq_sqrt (mul_pos two_pos untwistedCollisionalNormSq_pos).le]
  ring

/-- Untwisted collisional Kepler loop $z_+(\tau) = \sqrt{2 N_+}\,\sin(2\pi\tau)$ in
`BlownUpFreeLoop univ`, colliding with the origin twice per period at $[0]$ and $[\tfrac{1}{2}]$.
-/
noncomputable def untwistedCollisionalKeplerLoop : BlownUpFreeLoop (univ : Set ℂ) where
  toFreeLoop := FreeLoop.ofPeriodic untwistedCollisionalCurve
    (contDiff_realSinCurve _ _) periodic_untwistedCollisionalCurve (fun _ ↦ by simp)
  normSqIntegral_pos := by
    change 0 < normSqIntegral untwistedCollisionalCurve
    rw [normSqIntegral_untwistedCollisionalCurve]
    exact untwistedCollisionalNormSq_pos

/-- Defining formula for the periodic lift of `untwistedCollisionalKeplerLoop`. -/
theorem periodicLift_untwistedCollisionalKeplerLoop (τ : ℝ) :
    untwistedCollisionalKeplerLoop.periodicLift τ =
      ((√(2 * untwistedCollisionalNormSq) * Real.sin (2 * Real.pi * τ) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem untwistedCollisionalKeplerLoop_coe (τ : ℝ) :
    untwistedCollisionalKeplerLoop (τ : UnitAddCircle) =
      ((√(2 * untwistedCollisionalNormSq) * Real.sin (2 * Real.pi * τ) : ℝ) : ℂ) := by rfl

/-- **Intended-domain witness (untwisted collisional critical point)**:
`untwistedCollisionalKeplerLoop` has two distinct collision times $[0] \neq [\tfrac{1}{2}]$ in
$S^1$, solves `SatisfiesDelayEq`, and is a critical point of `blownUpAction` in
`BlownUpFreeLoop univ`. -/
theorem isCriticalPoint_untwistedCollisionalKeplerLoop :
    (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) ∧
    untwistedCollisionalKeplerLoop (0 : UnitAddCircle) = 0 ∧
    untwistedCollisionalKeplerLoop ((1 / 2 : ℝ) : UnitAddCircle) = 0 ∧
    SatisfiesDelayEq (fun _ ↦ 0) (fun _ _ ↦ 0) untwistedCollisionalKeplerLoop.periodicLift ∧
    IsCriticalPointBlownUpAction (fun _ ↦ 0) (fun _ _ ↦ 0) untwistedCollisionalKeplerLoop := by
  have h0_ne_half : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun h ↦ by
    rw [← QuotientAddGroup.mk_zero,
      AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) ⟨le_rfl, by norm_num⟩
        ⟨by norm_num, by norm_num⟩] at h
    norm_num at h
  have hz0 : untwistedCollisionalKeplerLoop (0 : UnitAddCircle) = 0 := by
    rw [← QuotientAddGroup.mk_zero, untwistedCollisionalKeplerLoop_coe]; simp
  have hzhalf : untwistedCollisionalKeplerLoop ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [untwistedCollisionalKeplerLoop_coe,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi, mul_zero, ofReal_zero]
  have hE : IsSmoothElectricPotential (univ : Set ℂ) (fun _ _ ↦ 0) :=
    (isSmoothElectricPotential_iff_contDiffOn isOpen_univ _).mpr contDiffOn_const
  have hdA : ∀ q ∈ (univ : Set ℂ),
      extDeriv (fun _ : ℂ ↦ (0 : ℂ [⋀^Fin 1]→L[ℝ] ℝ)) q = magneticTwoForm (fun _ ↦ 0) q :=
    fun q _ ↦ by ext v; rw [extDeriv_apply (differentiableAt_const _)]; simp
  have hp : untwistedCollisionalKeplerLoop.periodicLift = untwistedCollisionalCurve := rfl
  have hdz_norm : normSqIntegral (deriv untwistedCollisionalCurve) =
      (2 * Real.pi) ^ 2 * untwistedCollisionalNormSq := by
    dsimp [untwistedCollisionalCurve]
    rw [show (2 : ℝ) * Real.pi = ((2 : ℕ) : ℝ) * Real.pi by norm_num,
      normSqIntegral_deriv_realSinCurve _ 2 (by decide),
      Real.sq_sqrt (mul_pos two_pos untwistedCollisionalNormSq_pos).le]
    push_cast; ring
  have hdelay : SatisfiesDelayEq (fun _ ↦ 0) (fun _ _ ↦ 0)
      untwistedCollisionalKeplerLoop.periodicLift := by
    rw [satisfiesDelayEq_def, hp]; intro τ
    have htd0 : ∀ s q, timeDerivElectric (fun _ _ ↦ (0 : ℝ)) s q = 0 := fun s q ↦ by
      rw [timeDerivElectric_def]; simp
    have hcg0 : ∀ t q, complexGrad (electricPotentialAt (fun _ _ ↦ (0 : ℝ)) t) q = 0 :=
      fun t q ↦ by
        rw [complexGrad_def, funext (electricPotentialAt_apply (fun _ _ ↦ (0 : ℝ)) t)]
        simp
    have hddz : deriv (deriv untwistedCollisionalCurve) τ =
        -(((2 * Real.pi) ^ 2 : ℝ) : ℂ) * untwistedCollisionalCurve τ :=
      deriv2_realSinCurve (√(2 * untwistedCollisionalNormSq)) (2 * Real.pi) τ
    rw [hddz, delayEqRHS_def,
      show epsilonField (fun _ _ ↦ 0) untwistedCollisionalCurve τ = 0 by
        rw [epsilonField_def, epsilonField1_def, epsilonField2_def, epsilonField3_def]
        simp [htd0, hcg0],
      show electricPart (fun _ _ ↦ 0) untwistedCollisionalCurve = 0 by rw [electricPart_def]; simp,
      show electricAuxPart (fun _ _ ↦ 0) untwistedCollisionalCurve = 0 by
        rw [electricAuxPart_def]; simp [htd0],
      normSqIntegral_untwistedCollisionalCurve, hdz_norm, untwistedCollisionalNormSq_cube]
    have hr : (2 * Real.pi) ^ 2 * untwistedCollisionalNormSq / untwistedCollisionalNormSq -
        1 / (2 * ((4 * Real.pi) ^ 2)⁻¹) = -((2 * Real.pi) ^ 2) := by
      field_simp [untwistedCollisionalNormSq_pos.ne', Real.pi_pos.ne']; ring
    rw [show (0 : ℝ) + 0 = 0 by ring, zero_div, add_zero, hr]; push_cast; ring
  exact ⟨h0_ne_half, hz0, hzhalf, hdelay,
    (isCriticalPointBlownUpAction_iff_satisfiesDelayEq isOpen_univ contDiffOn_const hdA hE
      untwistedCollisionalKeplerLoop).mpr hdelay⟩

/-! ### Part 2.2: Twisted Collisional Critical Point in a Time-Dependent Electric Potential -/

private noncomputable def transverseTimeDepRaw (q : ℂ) (s : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * s) * q.im ^ 2

private lemma periodic_transverseTimeDepRaw (q : ℂ) : Periodic (transverseTimeDepRaw q) 1 :=
  fun s ↦ by
    dsimp [transverseTimeDepRaw]
    rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Genuinely non-autonomous smooth electric potential
$E_t(q) = \sin(2\pi t)\,(\mathrm{Im}\,q)^2$ vanishing along the real axis together with its
spatial gradient. -/
noncomputable def transverseTimeDepPotential (q : ℂ) (t : UnitAddCircle) : ℝ :=
  (periodic_transverseTimeDepRaw q).lift t

/-- Defining formula for `transverseTimeDepPotential` at a real time representative. -/
theorem transverseTimeDepPotential_def (q : ℂ) (s : ℝ) :
    transverseTimeDepPotential q (s : UnitAddCircle) = Real.sin (2 * Real.pi * s) * q.im ^ 2 :=
  (periodic_transverseTimeDepRaw q).lift_coe s

@[simp, grind =]
theorem transverseTimeDepPotential_coe (q : ℂ) (s : ℝ) :
    transverseTimeDepPotential q (s : UnitAddCircle) = Real.sin (2 * Real.pi * s) * q.im ^ 2 :=
  (periodic_transverseTimeDepRaw q).lift_coe s

/-- Manifold smoothness of `transverseTimeDepPotential` on $\mathbb{C} \times S^1$. -/
theorem isSmoothElectricPotential_transverseTimeDep :
    IsSmoothElectricPotential (univ : Set ℂ) transverseTimeDepPotential := by
  rw [isSmoothElectricPotential_iff_contDiffOn isOpen_univ]
  have hfn : (fun p : ℂ × ℝ ↦ transverseTimeDepPotential p.1 (p.2 : UnitAddCircle)) =
      fun p : ℂ × ℝ ↦ Real.sin (2 * Real.pi * p.2) * (Complex.imCLM p.1) ^ 2 :=
    funext fun p ↦ transverseTimeDepPotential_coe p.1 p.2
  rw [hfn]
  exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).mul
    ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).contDiffOn

/-- `transverseTimeDepPotential` is genuinely time-dependent:
$\dot{E}_0(i) = 2\pi \neq 0$. -/
theorem timeDerivElectric_transverseTimeDep_at_I :
    timeDerivElectric transverseTimeDepPotential 0 Complex.I = 2 * Real.pi ∧
    timeDerivElectric transverseTimeDepPotential 0 Complex.I ≠ 0 := by
  have hval : timeDerivElectric transverseTimeDepPotential 0 Complex.I = 2 * Real.pi := by
    have hfn : (fun s : ℝ ↦ transverseTimeDepPotential I (s : UnitAddCircle)) =
        fun s : ℝ ↦ Real.sin (2 * Real.pi * s) :=
      funext fun s ↦ by simp [transverseTimeDepPotential_coe]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * 0) * (2 * Real.pi)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).congr_deriv (mul_one _)).sin
    rw [timeDerivElectric_def, hfn, hd.deriv, mul_zero, Real.cos_zero, one_mul]
  exact ⟨hval, hval ▸ (mul_pos two_pos Real.pi_pos).ne'⟩

private lemma transverseTimeDepPotential_of_im_eq_zero {q : ℂ} (hq : q.im = 0)
    (t : UnitAddCircle) :
    transverseTimeDepPotential q t = 0 ∧
    (∀ s : ℝ, timeDerivElectric transverseTimeDepPotential s q = 0) ∧
    complexGrad (electricPotentialAt transverseTimeDepPotential t) q = 0 := by
  obtain ⟨s₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  have htd : ∀ s : ℝ, timeDerivElectric transverseTimeDepPotential s q = 0 := fun s ↦ by
    have hfn0 : (fun u : ℝ ↦ transverseTimeDepPotential q (u : UnitAddCircle)) = fun _ ↦ 0 :=
      funext fun u ↦ by simp [transverseTimeDepPotential_coe, hq]
    rw [timeDerivElectric_def, hfn0]; exact deriv_const s 0
  have hgrad : complexGrad
      (electricPotentialAt transverseTimeDepPotential (s₀ : UnitAddCircle)) q = 0 := by
    have hfn : electricPotentialAt transverseTimeDepPotential (s₀ : UnitAddCircle) =
        fun w : ℂ ↦ Real.sin (2 * Real.pi * s₀) * (Complex.imCLM w) ^ 2 :=
      funext fun w ↦ transverseTimeDepPotential_coe w s₀
    have hsq : HasFDerivAt (fun w : ℂ ↦ (Complex.imCLM w) ^ 2)
        ((2 * Complex.imCLM q) • Complex.imCLM) q := by
      have hmul := (Complex.imCLM.hasFDerivAt (x := q)).mul (Complex.imCLM.hasFDerivAt (x := q))
      change HasFDerivAt (fun w : ℂ ↦ Complex.imCLM w * Complex.imCLM w) _ q at hmul
      rw [show (fun w : ℂ ↦ Complex.imCLM w * Complex.imCLM w) =
        fun w : ℂ ↦ (Complex.imCLM w) ^ 2 from funext fun w ↦ (sq _).symm] at hmul
      exact hmul.congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
    rw [complexGrad_def, hfn, (hsq.const_mul (Real.sin (2 * Real.pi * s₀))).fderiv]; simp [hq]
  exact ⟨by simp [transverseTimeDepPotential_coe, hq], htd, hgrad⟩

private noncomputable def twistedCollisionalCurve : ℝ → ℂ :=
  realSinCurve (√(2 * keplerOrbitRadius)) Real.pi

private lemma antiperiodic_twistedCollisionalCurve : Antiperiodic twistedCollisionalCurve 1 :=
  fun τ ↦ by
    dsimp [twistedCollisionalCurve, realSinCurve]
    rw [show Real.pi * (τ + 1) = Real.pi * τ + Real.pi by ring, Real.sin_add_pi, mul_neg,
      ofReal_neg]

private lemma normSqIntegral_twistedCollisionalCurve :
    normSqIntegral twistedCollisionalCurve = keplerOrbitRadius := by
  dsimp [twistedCollisionalCurve]
  rw [show Real.pi = ((1 : ℕ) : ℝ) * Real.pi by simp,
    normSqIntegral_realSinCurve _ 1 (by decide),
    Real.sq_sqrt (mul_pos two_pos keplerOrbitRadius_pos).le]
  ring

/-- Twisted (`1`-antiperiodic) collisional loop
$z_-(\tau) = \sqrt{2 R_0}\,\sin(\pi\tau)$ in `BlownUpTwistedLoop univ`, passing through the
origin at $\tau = 0$. -/
noncomputable def twistedCollisionalTimeDepLoop : BlownUpTwistedLoop (univ : Set ℂ) where
  toTwistedLoop := ⟨twistedCollisionalCurve, contDiff_realSinCurve _ _,
    antiperiodic_twistedCollisionalCurve, fun _ ↦ by simp⟩
  normSqIntegral_pos := by
    change 0 < normSqIntegral twistedCollisionalCurve
    rw [normSqIntegral_twistedCollisionalCurve]; exact keplerOrbitRadius_pos

/-- Defining formula for `twistedCollisionalTimeDepLoop`. -/
theorem twistedCollisionalTimeDepLoop_def (τ : ℝ) :
    twistedCollisionalTimeDepLoop τ =
      ((√(2 * keplerOrbitRadius) * Real.sin (Real.pi * τ) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem twistedCollisionalTimeDepLoop_apply (τ : ℝ) :
    twistedCollisionalTimeDepLoop τ =
      ((√(2 * keplerOrbitRadius) * Real.sin (Real.pi * τ) : ℝ) : ℂ) := by rfl

/-- **Intended-domain witness (twisted collisional critical point in a time-dependent potential)**:
in the genuinely non-autonomous potential `transverseTimeDepPotential` ($\dot{E}_0(i) = 2\pi \neq
0$), `twistedCollisionalTimeDepLoop` collides with the origin at $\tau = 0$, solves
`SatisfiesDelayEq`, and is a critical point of `blownUpAction` in `BlownUpTwistedLoop univ`. -/
theorem isTwistedCriticalPoint_twistedCollisionalTimeDepLoop :
    IsSmoothElectricPotential (univ : Set ℂ) transverseTimeDepPotential ∧
    timeDerivElectric transverseTimeDepPotential 0 Complex.I ≠ 0 ∧
    twistedCollisionalTimeDepLoop 0 = 0 ∧
    SatisfiesDelayEq (fun _ ↦ 0) transverseTimeDepPotential twistedCollisionalTimeDepLoop ∧
    IsTwistedCriticalPointBlownUpAction (fun _ ↦ 0) transverseTimeDepPotential
      twistedCollisionalTimeDepLoop := by
  have hE := isSmoothElectricPotential_transverseTimeDep
  have hdA : ∀ q ∈ (univ : Set ℂ),
      extDeriv (fun _ : ℂ ↦ (0 : ℂ [⋀^Fin 1]→L[ℝ] ℝ)) q = magneticTwoForm (fun _ ↦ 0) q :=
    fun q _ ↦ by ext v; rw [extDeriv_apply (differentiableAt_const _)]; simp
  have hz0 : twistedCollisionalTimeDepLoop 0 = 0 := by simp [twistedCollisionalTimeDepLoop_apply]
  have hcoe : (twistedCollisionalTimeDepLoop : ℝ → ℂ) = twistedCollisionalCurve := rfl
  have him_sq : ∀ σ : ℝ, ((twistedCollisionalCurve σ) ^ 2).im = 0 := fun σ ↦ by
    dsimp [twistedCollisionalCurve, realSinCurve]; rw [← ofReal_pow, ofReal_im]
  have hdz_norm : normSqIntegral (deriv twistedCollisionalCurve) =
      Real.pi ^ 2 * keplerOrbitRadius := by
    dsimp [twistedCollisionalCurve]
    rw [show Real.pi = ((1 : ℕ) : ℝ) * Real.pi by simp,
      normSqIntegral_deriv_realSinCurve _ 1 (by decide),
      Real.sq_sqrt (mul_pos two_pos keplerOrbitRadius_pos).le]
    push_cast; ring
  have hcube : keplerOrbitRadius ^ 3 = ((2 * Real.pi) ^ 2)⁻¹ := by
    change (((2 * Real.pi) ^ 2)⁻¹ ^ ((3 : ℝ)⁻¹)) ^ 3 = ((2 * Real.pi) ^ 2)⁻¹
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hdelay : SatisfiesDelayEq (fun _ ↦ 0) transverseTimeDepPotential
      twistedCollisionalTimeDepLoop := by
    rw [satisfiesDelayEq_def, hcoe]; intro τ
    have heval0 : ∀ σ : ℝ, ∀ t : UnitAddCircle,
        transverseTimeDepPotential ((twistedCollisionalCurve σ) ^ 2) t = 0 :=
      fun σ t ↦ (transverseTimeDepPotential_of_im_eq_zero (him_sq σ) t).1
    have htd0 : ∀ σ s : ℝ,
        timeDerivElectric transverseTimeDepPotential s ((twistedCollisionalCurve σ) ^ 2) = 0 :=
      fun σ s ↦ (transverseTimeDepPotential_of_im_eq_zero (him_sq σ) 0).2.1 s
    have hgrad0 : ∀ σ : ℝ, ∀ t : UnitAddCircle,
        complexGrad (electricPotentialAt transverseTimeDepPotential t)
          ((twistedCollisionalCurve σ) ^ 2) = 0 :=
      fun σ t ↦ (transverseTimeDepPotential_of_im_eq_zero (him_sq σ) t).2.2
    have hddz : deriv (deriv twistedCollisionalCurve) τ =
        -((Real.pi ^ 2 : ℝ) : ℂ) * twistedCollisionalCurve τ :=
      deriv2_realSinCurve (√(2 * keplerOrbitRadius)) Real.pi τ
    rw [hddz, delayEqRHS_def,
      show epsilonField transverseTimeDepPotential twistedCollisionalCurve τ = 0 by
        rw [epsilonField_def, epsilonField1_def, epsilonField2_def, epsilonField3_def]
        simp [heval0, htd0, hgrad0],
      show electricPart transverseTimeDepPotential twistedCollisionalCurve = 0 by
        rw [electricPart_def]; simp [heval0],
      show electricAuxPart transverseTimeDepPotential twistedCollisionalCurve = 0 by
        rw [electricAuxPart_def]; simp [htd0],
      normSqIntegral_twistedCollisionalCurve, hdz_norm, hcube]
    have hr : Real.pi ^ 2 * keplerOrbitRadius / keplerOrbitRadius -
        1 / (2 * ((2 * Real.pi) ^ 2)⁻¹) = -(Real.pi ^ 2) := by
      field_simp [keplerOrbitRadius_pos.ne', Real.pi_pos.ne']; ring
    rw [show (0 : ℝ) + 0 = 0 by ring, zero_div, add_zero, hr]; push_cast; ring
  exact ⟨hE, timeDerivElectric_transverseTimeDep_at_I.2, hz0, hdelay,
    (isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq isOpen_univ contDiffOn_const hdA hE
      twistedCollisionalTimeDepLoop).mpr hdelay⟩

/-! ### Part 2.3: Magnetized Non-Autonomous Joint Witness (`B ≠ 0` and `∂_t E ≠ 0`) -/

private noncomputable def unitCircleTwistedCurve (τ : ℝ) : ℂ :=
  Complex.exp (Real.pi * I * τ)

private lemma norm_unitCircleTwistedCurve (τ : ℝ) : ‖unitCircleTwistedCurve τ‖ = 1 := by
  dsimp [unitCircleTwistedCurve]
  rw [show Real.pi * I * (τ : ℂ) = ((Real.pi * τ : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma contDiff_unitCircleTwistedCurve : ContDiff ℝ ∞ unitCircleTwistedCurve :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma antiperiodic_unitCircleTwistedCurve : Antiperiodic unitCircleTwistedCurve 1 :=
  fun τ ↦ by
    dsimp [unitCircleTwistedCurve]
    rw [show Real.pi * I * ((τ + 1 : ℝ) : ℂ) = Real.pi * I * (τ : ℂ) + Real.pi * I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring

/-- Smooth `1`-antiperiodic square-root lift $\tau \mapsto e^{\pi i \tau}$ of `unitCircleLoop` in
`TwistedLoop (squaringDomain univ)`. -/
noncomputable def unitCircleTwistedLift : TwistedLoop (squaringDomain (univ : Set ℂ)) where
  toFun := unitCircleTwistedCurve
  contDiff_toFun := contDiff_unitCircleTwistedCurve
  antiperiodic := antiperiodic_unitCircleTwistedCurve
  mem_target τ := mem_squaringDomain_iff.mpr
    ⟨mem_univ _, norm_ne_zero_iff.mp (by rw [norm_unitCircleTwistedCurve]; exact one_ne_zero)⟩

/-- Defining formula for `unitCircleTwistedLift`. -/
theorem unitCircleTwistedLift_def (τ : ℝ) :
    unitCircleTwistedLift τ = Complex.exp (Real.pi * I * τ) := by rfl

@[simp, grind =]
theorem unitCircleTwistedLift_apply (τ : ℝ) :
    unitCircleTwistedLift τ = Complex.exp (Real.pi * I * τ) := by rfl

/-- The twisted loop blow-up map $\Sigma$ sends `unitCircleTwistedLift` to `unitCircleLoop`. -/
theorem twistedLoopBlowUp_unitCircleTwistedLift :
    twistedLoopBlowUp unitCircleTwistedLift = unitCircleLoop := by
  have hInt : normSqIntegral unitCircleTwistedCurve = 1 := by
    rw [normSqIntegral_def]; simp [norm_unitCircleTwistedCurve]
  have hrep : ∀ t : ℝ, reparamLift unitCircleTwistedCurve t = t := fun t ↦ by
    rw [reparamLift_def, hInt]; simp [norm_unitCircleTwistedCurve]
  have hne : ∀ τ : ℝ, unitCircleTwistedCurve τ ≠ 0 := fun τ ↦
    norm_ne_zero_iff.mp (by rw [norm_unitCircleTwistedCurve]; exact one_ne_zero)
  have hinv : ∀ t : ℝ, reparamInvLift unitCircleTwistedCurve t = t := fun t ↦ by
    have h := reparamInvLift_reparamLift contDiff_unitCircleTwistedCurve
      (fun s ↦ by simp [norm_unitCircleTwistedCurve]) (hInt ▸ one_pos)
      (finite_zeros_of_ne_zero hne) t
    rwa [hrep t] at h
  ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [twistedLoopBlowUp_def, unitCircleLoop_coe]
  change (unitCircleTwistedCurve (reparamInvLift unitCircleTwistedCurve t)) ^ 2 =
    Complex.exp (2 * Real.pi * I * t)
  rw [hinv t]; dsimp [unitCircleTwistedCurve]; rw [sq, ← Complex.exp_add]; congr 1; ring

/-- **Intended-domain joint inhabitation witness ($B \neq 0$ and $\partial_t E \neq 0$)**:
`unitMagneticField` ($B = 1 \neq 0$), `linearMagneticPotential` ($dA = B\,dq_1 \wedge dq_2$), and
`rotatingElectricPotential` ($\partial_t E \neq 0$) jointly satisfy all standing hypotheses on
$\mathfrak{Q}_0 = \mathbb{C}$, `unitCircleLoop` is a periodic Stark-Zeeman orbit and critical
point of `starkZeemanAction`, and its twisted square-root lift `unitCircleTwistedLift` solves
`SatisfiesDelayEq` and is a twisted critical point of `blownUpAction`. -/
theorem magnetized_nonautonomous_joint_witness :
    unitMagneticField 0 ≠ 0 ∧
    ContDiff ℝ ∞ linearMagneticPotential ∧
    (∀ q : ℂ, extDeriv linearMagneticPotential q = magneticTwoForm unitMagneticField q) ∧
    IsSmoothElectricPotential (univ : Set ℂ) rotatingElectricPotential ∧
    (∃ q t, timeDerivElectric rotatingElectricPotential t q ≠ 0) ∧
    IsStarkZeemanPeriodicOrbit (univ : Set ℂ) unitMagneticField rotatingElectricPotential
      unitCircleLoop ∧
    IsCriticalPointStarkZeemanAction linearMagneticPotential rotatingElectricPotential
      unitCircleLoop ∧
    SatisfiesDelayEq unitMagneticField rotatingElectricPotential unitCircleTwistedLift ∧
    IsTwistedCriticalPointBlownUpAction linearMagneticPotential rotatingElectricPotential
      (BlownUpTwistedLoop.ofTwistedLoop unitCircleTwistedLift) := by
  obtain ⟨hode, hcrit⟩ := isStarkZeemanPeriodicOrbit_and_criticalPoint_unitCircleLoop
  have hE := isSmoothElectricPotential_rotating
  have hdA : ∀ q ∈ (univ : Set ℂ),
      extDeriv linearMagneticPotential q = magneticTwoForm unitMagneticField q :=
    fun q _ ↦ extDeriv_linearMagneticPotential q
  have hode_blow : IsStarkZeemanPeriodicOrbit (univ : Set ℂ) unitMagneticField
      rotatingElectricPotential (twistedLoopBlowUp unitCircleTwistedLift) := by
    rwa [twistedLoopBlowUp_unitCircleTwistedLift]
  have hdelay := (satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_twistedLoopBlowUp
    isOpen_univ unitMagneticField hE unitCircleTwistedLift).mpr hode_blow
  have htw_crit := (isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq
    isOpen_univ contDiff_linearMagneticPotential.contDiffOn hdA hE
    (BlownUpTwistedLoop.ofTwistedLoop unitCircleTwistedLift)).mpr hdelay
  exact ⟨by simp, contDiff_linearMagneticPotential, extDeriv_linearMagneticPotential, hE,
    ⟨Complex.I, 0, timeDerivElectric_rotating_ne_zero⟩, hode, hcrit, hdelay, htw_crit⟩

/-- **Blown-up magnetic action sign counterexample**: flipping $+\mathcal{A}(z)$ to
$-\mathcal{A}(z)$ (equivalently evaluating `blownUpAction (-linearMagneticPotential)`) fails to
make the twisted lift of `unitCircleLoop` a critical point. -/
theorem not_isTwistedCriticalPoint_literalMinusMagneticBlownUpAction :
    (∀ z : ℝ → ℂ,
      blownUpAction (-linearMagneticPotential) rotatingElectricPotential z =
        kineticPart z - magneticPart linearMagneticPotential z + coulombPart z -
          electricPart rotatingElectricPotential z) ∧
    ¬ IsTwistedCriticalPointBlownUpAction (-linearMagneticPotential) rotatingElectricPotential
        (BlownUpTwistedLoop.ofTwistedLoop unitCircleTwistedLift) := by
  refine ⟨fun z ↦ ?_, fun hcrit_neg ↦ ?_⟩
  · rw [blownUpAction_def, magneticPart_def, magneticPart_def]
    have hneg : (∫ τ in (0 : ℝ)..1,
        (-linearMagneticPotential) ((z τ) ^ 2) ![2 * z τ * deriv z τ]) =
        -∫ τ in (0 : ℝ)..1, linearMagneticPotential ((z τ) ^ 2) ![2 * z τ * deriv z τ] :=
      intervalIntegral.integral_neg
    rw [hneg]; ring
  · have hE := isSmoothElectricPotential_rotating
    have hdelay_neg := (isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq
      isOpen_univ contDiff_linearMagneticPotential.neg.contDiffOn
      extDeriv_neg_linearMagneticPotential hE
      (BlownUpTwistedLoop.ofTwistedLoop unitCircleTwistedLift)).mp hcrit_neg
    have hode_neg := (satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_twistedLoopBlowUp
      isOpen_univ (-unitMagneticField) hE unitCircleTwistedLift).mp hdelay_neg
    rw [twistedLoopBlowUp_unitCircleTwistedLift] at hode_neg
    have hode_pos := isStarkZeemanPeriodicOrbit_and_criticalPoint_unitCircleLoop.1
    have h0_pos := hode_pos (0 : ℝ)
    have h0_neg := hode_neg (0 : ℝ)
    have hp : unitCircleLoop.periodicLift = unitCircleCurve := rfl
    have hdiff : ((2 : ℂ) * I) * loopDeriv unitCircleLoop (0 : ℝ) = 0 := by
      simp only [Pi.neg_apply, unitMagneticField_apply, ofReal_neg, ofReal_one] at h0_pos h0_neg
      linear_combination h0_pos - h0_neg
    rw [loopDeriv_coe, hp, deriv_unitCircleCurve] at hdiff
    dsimp only at hdiff
    have hev0 : unitCircleCurve 0 = 1 := by simp [unitCircleCurve]
    rw [hev0, mul_one, show ((2 : ℂ) * I) * (2 * Real.pi * I) =
      (4 * Real.pi : ℂ) * (I * I) by ring, I_mul_I] at hdiff
    have hre := congrArg Complex.re hdiff
    simp only [mul_neg, mul_one, neg_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
      mul_zero, sub_zero, zero_re] at hre
    linarith [Real.pi_pos]

end Papers.arxiv_2503_09209
