module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Peichl, Matěj Kuře, Wim Michiels,
   Tomáš Vyhlídal, "Integrated design of system structure and delayed resonator towards
   efficient non-collocated vibration absorption", arXiv:2505.23608 (v1),
   https://arxiv.org/abs/2505.23608v1, DOI: https://doi.org/10.1016/j.jsv.2025.119101. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2505_23608.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic

/-!
# Delayed Resonator Synthesis, Absorber Link Energy, and Actuation Power

Formalization of the delayed resonator time-domain and phasor dynamics, gain-delay synthesis
branch families, unique minimum nonnegative delay selection, absorber link fatigue energy, and
steady-state actuation power under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_23608.IsAbsorberNewton`, `IsDelayedResonatorODE`,
  `delayedFeedbackControl`: time-domain absorber and delayed position feedback equations.
- `Papers.arxiv_2505_23608.dr_synthesis_characteristic_iff`: equivalence between steady-state
  absorber-feedback phasor balance and `g e^{-i ω τ} = Q(ω)`.
- `Papers.arxiv_2505_23608.dr_characteristic_eq_iff_branch`: exact characterization of solutions
  to `g e^{-i ω τ} = Q` by the positive-gain and negative-gain delay branches.
- `Papers.arxiv_2505_23608.drMinDelayPair_spec`, `drMinDelayPair_unique`: membership, delay
  interval `[0, π / ω)`, and strict uniqueness of the smallest nonnegative delay pair.
- `Papers.arxiv_2505_23608.absorberLinkEnergy_harmonic`, `absorberLinkEnergy_sSup`:
  double-frequency decomposition and exact supremum of the absorber link elastic energy.
- `Papers.arxiv_2505_23608.actuationPower_harmonic`, `actuationPower_abs_sSup`:
  double-frequency decomposition, amplitude-mean simplification, and exact supremum of steady-state
  actuation power.

## Source correspondence

- `main_revised.tex` lines 487–510: Eqs. (40)–(44) (`eq:resonator-dynamics-newton-prelim`–
  `eq:resonator-ut`).
- `main_revised.tex` lines 511–554: Proposition 3 (`proposition:DR-parameters`), Eqs. (45)–(53)
  (`eq:DRpar1`–`eq:resonator-complex-g-tau-equation`).
- `main_revised.tex` lines 557, 836: unique smallest nonnegative delay selection.
- `main_revised.tex` lines 565–608: Eqs. (54)–(64) (`eq:elastic-energies-vector-form-absorber`–
  `eq:resonator-actuation-power-PMAX`).
-/

public section

namespace Papers.arxiv_2505_23608

open scoped Matrix ComplexConjugate

/-! ### Private Harmonic Calculus and Trigonometric Helpers -/

private theorem hasDerivAt_harmonicExp (F : ℂ) (ω t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ F * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))
      ((Complex.I * (ω : ℂ) * F) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (ω : ℂ) * (τ : ℂ)) (Complex.I * (ω : ℂ)) t := by
    simpa [mul_one] using h1.const_mul (Complex.I * (ω : ℂ))
  convert ((Complex.hasDerivAt_exp _).comp t h2).const_mul F using 1
  · rfl
  · ring

private theorem hasDerivAt_harmonicSignal (F : ℂ) (ω t : ℝ) :
    HasDerivAt (harmonicSignal F ω) (harmonicSignal (Complex.I * (ω : ℂ) * F) ω t) t := by
  have hfun : harmonicSignal F ω =
      (⇑Complex.reCLM ∘ fun τ : ℝ ↦ F * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) :=
    funext fun τ ↦ harmonicSignal_apply F ω τ
  rw [hfun, harmonicSignal_apply]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_harmonicExp F ω t)

private theorem differentiable_harmonicSignal (F : ℂ) (ω : ℝ) :
    Differentiable ℝ (harmonicSignal F ω) :=
  fun t ↦ (hasDerivAt_harmonicSignal F ω t).differentiableAt

private theorem deriv_harmonicSignal (F : ℂ) (ω : ℝ) :
    deriv (harmonicSignal F ω) = harmonicSignal (Complex.I * (ω : ℂ) * F) ω :=
  funext fun t ↦ (hasDerivAt_harmonicSignal F ω t).deriv

private theorem deriv_deriv_harmonicSignal (F : ℂ) (ω : ℝ) :
    deriv (deriv (harmonicSignal F ω)) = harmonicSignal (-((ω : ℂ) ^ 2) * F) ω := by
  rw [deriv_harmonicSignal, deriv_harmonicSignal]
  refine congrArg (fun z ↦ harmonicSignal z ω) ?_
  calc Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ) * F)
      = (Complex.I ^ 2) * (ω : ℂ) ^ 2 * F := by ring
    _ = -((ω : ℂ) ^ 2) * F := by rw [Complex.I_sq]; ring

private theorem harmonicSignal_add (F₁ F₂ : ℂ) (ω t : ℝ) :
    harmonicSignal (F₁ + F₂) ω t = harmonicSignal F₁ ω t + harmonicSignal F₂ ω t := by
  simp [add_mul]

private theorem harmonicSignal_sub (F₁ F₂ : ℂ) (ω t : ℝ) :
    harmonicSignal (F₁ - F₂) ω t = harmonicSignal F₁ ω t - harmonicSignal F₂ ω t := by
  simp [sub_mul]

private theorem harmonicSignal_real_mul (r : ℝ) (F : ℂ) (ω t : ℝ) :
    r * harmonicSignal F ω t = harmonicSignal ((r : ℂ) * F) ω t := by simp [mul_assoc]

private theorem harmonicSignal_eq_zero_iff {Z : ℂ} {ω : ℝ} (hω : ω ≠ 0) :
    (∀ t : ℝ, harmonicSignal Z ω t = 0) ↔ Z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fun _ ↦ by simp⟩
  have h0 := h 0
  simp only [harmonicSignal_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
  have h1 := h (-Real.pi / (2 * ω))
  have hexp : Complex.I * (ω : ℂ) * ((-Real.pi / (2 * ω) : ℝ) : ℂ) =
      ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω; push_cast; field_simp [hωc]
  rw [harmonicSignal_apply, hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    neg_div, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two] at h1
  have him : (Z * ((0 : ℝ) + ((-1 : ℝ) : ℂ) * Complex.I)).re = Z.im := by simp [Complex.mul_re]
  exact Complex.ext h0 (him ▸ h1)

private theorem harmonicSignal_congr_iff {F₁ F₂ : ℂ} {ω : ℝ} (hω : ω ≠ 0) :
    (∀ t : ℝ, harmonicSignal F₁ ω t = harmonicSignal F₂ ω t) ↔ F₁ = F₂ := by
  rw [← sub_eq_zero, ← harmonicSignal_eq_zero_iff hω]
  exact forall_congr' fun t ↦ by rw [harmonicSignal_sub, sub_eq_zero]

private theorem re_mul_re_eq (z₁ z₂ : ℂ) :
    z₁.re * z₂.re = (1 / 2 : ℝ) * (conj z₁ * z₂).re + (1 / 2 : ℝ) * (z₁ * z₂).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private theorem harmonicSignal_mul_harmonicSignal (A B : ℂ) (ω t : ℝ) :
    harmonicSignal A ω t * harmonicSignal B ω t =
      (1 / 2 : ℝ) * (conj A * B).re +
        harmonicSignal (((1 / 2 : ℝ) : ℂ) * A * B) (2 * ω) t := by
  set E : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have hconjE : conj E = Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  have hEE_conj : conj E * E = 1 := by
    rw [hconjE, ← Complex.exp_add]
    rw [show -Complex.I * (ω : ℂ) * (t : ℂ) + Complex.I * (ω : ℂ) * (t : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hEE : E * E = Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [harmonicSignal_apply, harmonicSignal_apply, re_mul_re_eq]
  have h1 : conj (A * E) * (B * E) = conj A * B := by
    rw [map_mul, show conj A * conj E * (B * E) = conj A * B * (conj E * E) by ring,
      hEE_conj, mul_one]
  have h2 : (1 / 2 : ℝ) * ((A * E) * (B * E)).re =
      harmonicSignal (((1 / 2 : ℝ) : ℂ) * A * B) (2 * ω) t := by
    rw [show (A * E) * (B * E) = A * B * (E * E) by ring, hEE, harmonicSignal_apply]
    simp [Complex.mul_re]; ring
  rw [h1, h2]

private theorem abs_harmonicSignal_le (W : ℂ) (Ω t : ℝ) : |harmonicSignal W Ω t| ≤ ‖W‖ := by
  rw [harmonicSignal_apply]
  calc |(W * Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ))).re|
      ≤ ‖W * Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ))‖ := Complex.abs_re_le_norm _
    _ = ‖W‖ * ‖Complex.exp (((Ω * t : ℝ) : ℂ) * Complex.I)‖ := by
      rw [norm_mul]; congr 2; push_cast; ring
    _ = ‖W‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem harmonicSignal_attain_norm (W : ℂ) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    harmonicSignal W Ω (-Complex.arg W / Ω) = ‖W‖ := by
  rw [harmonicSignal_apply]
  have hexp : Complex.I * (Ω : ℂ) * ((-Complex.arg W / Ω : ℝ) : ℂ) =
      -((Complex.arg W : ℂ) * Complex.I) := by
    have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ; push_cast; field_simp [hΩc]
  have hW : (‖W‖ : ℂ) * Complex.exp ((Complex.arg W : ℂ) * Complex.I) *
      Complex.exp (-((Complex.arg W : ℂ) * Complex.I)) = (‖W‖ : ℂ) := by
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rw [Complex.norm_mul_exp_arg_mul_I W] at hW; rw [hexp, hW, Complex.ofReal_re]

private theorem harmonicSignal_attain_neg_norm (W : ℂ) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    harmonicSignal W Ω ((Real.pi - Complex.arg W) / Ω) = -‖W‖ := by
  rw [harmonicSignal_apply]
  have hexp : Complex.I * (Ω : ℂ) * (((Real.pi - Complex.arg W) / Ω : ℝ) : ℂ) =
      -((Complex.arg W : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
    have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ; push_cast; field_simp [hΩc]; ring
  have hW : (‖W‖ : ℂ) * Complex.exp ((Complex.arg W : ℂ) * Complex.I) *
      (Complex.exp (-((Complex.arg W : ℂ) * Complex.I)) * (-1)) = -(‖W‖ : ℂ) := by
    rw [show (‖W‖ : ℂ) * Complex.exp ((Complex.arg W : ℂ) * Complex.I) *
          (Complex.exp (-((Complex.arg W : ℂ) * Complex.I)) * (-1)) =
        (‖W‖ : ℂ) * (Complex.exp ((Complex.arg W : ℂ) * Complex.I) *
          Complex.exp (-((Complex.arg W : ℂ) * Complex.I))) * (-1) by ring,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; ring
  rw [Complex.norm_mul_exp_arg_mul_I W] at hW
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, hW, Complex.neg_re, Complex.ofReal_re]

/-! ### Absorber and Delayed Resonator Time-Domain and Phasor Dynamics -/

/-- Twice-differentiable absorber trajectory `x_a` satisfying Newton's second law
`m_a x''_a(t) = f_a(t)`. -/
def IsAbsorberNewton (R : DelayedResonator) (fa xa : ℝ → ℝ) : Prop :=
  Differentiable ℝ xa ∧ Differentiable ℝ (deriv xa) ∧
    ∀ t : ℝ, R.mass * deriv (deriv xa) t = fa t

/-- Unfolding equivalence for `IsAbsorberNewton`. -/
@[simp]
theorem isAbsorberNewton_iff (R : DelayedResonator) (fa xa : ℝ → ℝ) :
    IsAbsorberNewton R fa xa ↔
      Differentiable ℝ xa ∧ Differentiable ℝ (deriv xa) ∧
        ∀ t : ℝ, R.mass * deriv (deriv xa) t = fa t :=
  Iff.rfl

/-- Coupled delayed-resonator differential equation
`m_a x''_a(t) + c_a x'_a(t) + k_a x_a(t) = c_a x'_p(t) + k_a x_p(t) + u(t)` with differentiable
attachment displacement `x_p` and twice-differentiable absorber displacement `x_a`. -/
def IsDelayedResonatorODE (R : DelayedResonator) (u xp xa : ℝ → ℝ) : Prop :=
  Differentiable ℝ xp ∧ Differentiable ℝ xa ∧ Differentiable ℝ (deriv xa) ∧
    ∀ t : ℝ, R.mass * deriv (deriv xa) t + R.damping * deriv xa t + R.stiffness * xa t =
      R.damping * deriv xp t + R.stiffness * xp t + u t

/-- Unfolding equivalence for `IsDelayedResonatorODE`. -/
@[simp]
theorem isDelayedResonatorODE_iff (R : DelayedResonator) (u xp xa : ℝ → ℝ) :
    IsDelayedResonatorODE R u xp xa ↔
      Differentiable ℝ xp ∧ Differentiable ℝ xa ∧ Differentiable ℝ (deriv xa) ∧
        ∀ t : ℝ, R.mass * deriv (deriv xa) t + R.damping * deriv xa t + R.stiffness * xa t =
          R.damping * deriv xp t + R.stiffness * xp t + u t :=
  Iff.rfl

/-- Pointwise algebraic equivalence between the absorber Newton balance under `absorberLinkForce`
and the expanded second-order delayed resonator differential equation. -/
theorem absorberNewton_pointwise_iff (R : DelayedResonator) (u xp xa : ℝ → ℝ) (t : ℝ) :
    R.mass * deriv (deriv xa) t = absorberLinkForce R u xp xa t ↔
      R.mass * deriv (deriv xa) t + R.damping * deriv xa t + R.stiffness * xa t =
        R.damping * deriv xp t + R.stiffness * xp t + u t := by
  rw [absorberLinkForce_apply]; constructor <;> intro h <;> linarith

/-- Equivalence between `IsAbsorberNewton R (absorberLinkForce R u xp xa) xa` and
`IsDelayedResonatorODE R u xp xa` for differentiable attachment motion `x_p`. -/
theorem isAbsorberNewton_absorberLinkForce_iff (R : DelayedResonator)
    {u xp xa : ℝ → ℝ} (hxp : Differentiable ℝ xp) :
    IsAbsorberNewton R (absorberLinkForce R u xp xa) xa ↔ IsDelayedResonatorODE R u xp xa := by
  rw [isAbsorberNewton_iff, isDelayedResonatorODE_iff]
  exact ⟨fun ⟨hxa, hxa', hode⟩ ↦
      ⟨hxp, hxa, hxa', fun t ↦ (absorberNewton_pointwise_iff R u xp xa t).mp (hode t)⟩,
    fun ⟨_, hxa, hxa', hode⟩ ↦
      ⟨hxa, hxa', fun t ↦ (absorberNewton_pointwise_iff R u xp xa t).mpr (hode t)⟩⟩

/-- Delayed position feedback control law `u(t) = g x_a(t - τ)`. -/
def delayedFeedbackControl (g τ : ℝ) (xa : ℝ → ℝ) (t : ℝ) : ℝ :=
  g * xa (t - τ)

/-- Unapplied function definition for `delayedFeedbackControl`. -/
theorem delayedFeedbackControl_def (g τ : ℝ) (xa : ℝ → ℝ) :
    delayedFeedbackControl g τ xa = fun t ↦ g * xa (t - τ) := by rfl

/-- Pointwise evaluation of `delayedFeedbackControl`. -/
@[simp]
theorem delayedFeedbackControl_apply (g τ : ℝ) (xa : ℝ → ℝ) (t : ℝ) :
    delayedFeedbackControl g τ xa t = g * xa (t - τ) := by rfl

/-- Steady-state harmonic equivalence between Newton's law `m_a x''_a(t) = f_a(t)` and the phasor
relation `-m_a ω² x⃗_a = f⃗_a` at nonzero frequency `ω ≠ 0`. -/
theorem isAbsorberNewton_harmonic_iff (R : DelayedResonator) (faVec xaVec : ℂ) {ω : ℝ}
    (hω : ω ≠ 0) :
    IsAbsorberNewton R (harmonicSignal faVec ω) (harmonicSignal xaVec ω) ↔
      -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec = faVec := by
  rw [isAbsorberNewton_iff]
  have hd1 := differentiable_harmonicSignal xaVec ω
  have hd2 : Differentiable ℝ (deriv (harmonicSignal xaVec ω)) := by
    rw [deriv_harmonicSignal]; exact differentiable_harmonicSignal _ ω
  have hlhs : ∀ t : ℝ, R.mass * deriv (deriv (harmonicSignal xaVec ω)) t =
      harmonicSignal (-((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec) ω t := fun t ↦ by
    rw [deriv_deriv_harmonicSignal, harmonicSignal_real_mul]
    exact congrArg (fun z ↦ harmonicSignal z ω t) (by ring)
  simp only [hd1, hd2, true_and, hlhs]
  exact harmonicSignal_congr_iff hω

/-- Explicit absorber displacement phasor `x⃗_a = -(1 / (m_a ω²)) f⃗_a` when `m_a ≠ 0` and
`ω ≠ 0`. -/
theorem absorberPhasor_displacement_iff (R : DelayedResonator) (faVec xaVec : ℂ) {ω : ℝ}
    (hm : R.mass ≠ 0) (hω : ω ≠ 0) :
    -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec = faVec ↔
      xaVec = -(1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) * faVec := by
  have hmc : (R.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  constructor
  · intro h; rw [← h]; field_simp [hmc, hωc]
  · rintro rfl; field_simp [hmc, hωc]

/-- Harmonic representation of the total absorber link force `f_a(t)`. -/
theorem absorberLinkForce_harmonic (R : DelayedResonator) (uVec xpVec xaVec : ℂ) (ω t : ℝ) :
    absorberLinkForce R (harmonicSignal uVec ω) (harmonicSignal xpVec ω)
        (harmonicSignal xaVec ω) t =
      harmonicSignal
        (uVec + (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xpVec - xaVec))
        ω t := by
  rw [absorberLinkForce_apply, deriv_harmonicSignal, deriv_harmonicSignal,
    ← harmonicSignal_sub, ← harmonicSignal_sub, harmonicSignal_real_mul, harmonicSignal_real_mul,
    ← harmonicSignal_add, ← harmonicSignal_add]
  exact congrArg (fun z ↦ harmonicSignal z ω t) (by ring)

/-- Steady-state harmonic equivalence between the expanded delayed resonator ODE and its phasor
form `-m_a ω² x⃗_a = (i ω c_a + k_a)(x⃗_p - x⃗_a) + u⃗` for `ω ≠ 0`. -/
theorem isDelayedResonatorODE_harmonic_iff (R : DelayedResonator) (uVec xpVec xaVec : ℂ) {ω : ℝ}
    (hω : ω ≠ 0) :
    IsDelayedResonatorODE R (harmonicSignal uVec ω) (harmonicSignal xpVec ω)
        (harmonicSignal xaVec ω) ↔
      -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
        (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xpVec - xaVec) + uVec := by
  rw [← isAbsorberNewton_absorberLinkForce_iff R (differentiable_harmonicSignal xpVec ω)]
  have hforce := funext (absorberLinkForce_harmonic R uVec xpVec xaVec ω)
  rw [hforce, isAbsorberNewton_harmonic_iff R _ xaVec hω, add_comm uVec]

/-- Harmonic representation of the delayed position feedback control `g x_a(t - τ)`. -/
theorem delayedFeedbackControl_harmonic (g τ : ℝ) (xaVec : ℂ) (ω t : ℝ) :
    delayedFeedbackControl g τ (harmonicSignal xaVec ω) t =
      harmonicSignal ((g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * xaVec) ω t := by
  rw [delayedFeedbackControl_apply, harmonicSignal_real_mul, harmonicSignal_apply,
    harmonicSignal_apply]
  congr 1
  have hexp : Complex.I * (ω : ℂ) * ((t - τ : ℝ) : ℂ) =
      -Complex.I * (ω : ℂ) * (τ : ℂ) + Complex.I * (ω : ℂ) * (t : ℂ) := by push_cast; ring
  rw [hexp, Complex.exp_add]; ring

/-- Steady-state harmonic equivalence between `u(t) = g x_a(t - τ)` and `u⃗ = g e^{-i ω τ} x⃗_a`
when `ω ≠ 0`. -/
theorem delayedFeedbackControl_phasor_iff (g τ : ℝ) (uVec xaVec : ℂ) {ω : ℝ} (hω : ω ≠ 0) :
    (∀ t : ℝ, harmonicSignal uVec ω t =
        delayedFeedbackControl g τ (harmonicSignal xaVec ω) t) ↔
      uVec = (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * xaVec := by
  simp_rw [delayedFeedbackControl_harmonic]; exact harmonicSignal_congr_iff hω

/-! ### Delayed Resonator Synthesis and Gain-Delay Branch Characterization -/

/-- Extraction of the `p`-th coordinate of a resonating-subsystem vector via
`resonatingExtendedBasis` when `p < s`. -/
theorem resonatingExtendedBasis_dotProduct {d : ℕ} {p s : Fin d} (hp : p < s)
    (xR : Fin s.val → ℂ) :
    dotProduct (resonatingExtendedBasis ℂ s (p.val + 1)) xR = xR ⟨p.val, hp⟩ := by
  classical
  let idx : Fin s.val := ⟨p.val, hp⟩
  rw [dotProduct, Finset.sum_eq_single idx]
  · simp [idx]
  · intro i _ hi; simp [show i.val ≠ p.val from fun heq ↦ hi (Fin.ext heq)]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ idx))

/-- Attachment displacement phasor `x⃗_p = (e_{r,p}ᵀ A_R(ω)⁻¹ D_a) f⃗_a` from the solved resonating
subsystem vector `x⃗_R = A_R(ω)⁻¹ (f⃗_a D_a)` when `p < s`. -/
theorem absorberAttachment_phasor_of_resonating {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) (ω : ℝ) (faVec : ℂ)
    {xR : Fin s.val → ℂ} (hxR : xR = (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s)) :
    xR ⟨p.val, hp⟩ = P.absorberAttachmentReceptance p s ω * faVec := by
  rw [← resonatingExtendedBasis_dotProduct hp xR, hxR, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, mul_comm, MassSpringChain.absorberAttachmentReceptance_def]

/-- Attachment displacement phasor `xVec p = (e_{r,p}ᵀ A_R(ω)⁻¹ D_a) f⃗_a` from the resonating
block balance `A_R(ω) x⃗_R = f⃗_a D_a` when `A_R(ω)` is invertible and `p < s`. -/
theorem absorberAttachment_phasor_of_block_balance {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) (ω : ℝ) (faVec : ℂ) (xVec : Fin d → ℂ)
    (hUnit : IsUnit (P.resonatingDSM s ω))
    (hBal : P.resonatingDSM s ω *ᵥ resonatingSubvec s xVec = faVec • resonatingInput ℂ p s) :
    xVec p = P.absorberAttachmentReceptance p s ω * faVec := by
  have hdet : IsUnit (P.resonatingDSM s ω).det :=
    (Matrix.isUnit_iff_isUnit_det (P.resonatingDSM s ω)).mp hUnit
  have hxR : resonatingSubvec s xVec =
      (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s) := by
    rw [← hBal, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [show xVec p = resonatingSubvec s xVec ⟨p.val, hp⟩ by rw [resonatingSubvec_apply]]
  exact absorberAttachment_phasor_of_resonating P hp ω faVec hxR

private theorem dr_control_phasor_of_receptance (R : DelayedResonator) (α : ℂ) {ω : ℝ}
    {faVec xpVec xaVec uVec : ℂ} (hm : R.mass ≠ 0) (hω : ω ≠ 0) (hxp : xpVec = α * faVec)
    (hxa : xaVec = -(1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) * faVec) :
    -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
        (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xpVec - xaVec) + uVec ↔
      uVec = (1 - (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) *
        (α + 1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2))) * faVec := by
  rw [(absorberPhasor_displacement_iff R faVec xaVec hm hω).mpr hxa,
    show xpVec - xaVec = (α + 1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) * faVec by rw [hxp, hxa]; ring]
  constructor <;> intro h <;> linear_combination -h

/-- Expression of the control phasor `u⃗` as a linear multiple of `f⃗_a` from the absorber dynamic
balance, attachment receptance, and Newton's law. -/
theorem dr_control_phasor_of_absorber_force {d : ℕ} (P : MassSpringChain d)
    (R : DelayedResonator) (p s : Fin d) {ω : ℝ} {faVec xpVec xaVec uVec : ℂ}
    (hm : R.mass ≠ 0) (hω : ω ≠ 0)
    (hxp : xpVec = P.absorberAttachmentReceptance p s ω * faVec)
    (hxa : xaVec = -(1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) * faVec) :
    -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
        (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xpVec - xaVec) + uVec ↔
      uVec = (1 - (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) *
        (P.absorberAttachmentReceptance p s ω + 1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2))) * faVec :=
  dr_control_phasor_of_receptance R _ hm hω hxp hxa

/-- Expression of `u⃗ = g e^{-i ω τ} x⃗_a` in terms of `f⃗_a`. -/
theorem dr_control_phasor_of_gain_delay (R : DelayedResonator) (ω g τ : ℝ)
    {faVec xaVec uVec : ℂ} (hxa : xaVec = -(1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) * faVec) :
    uVec = (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * xaVec ↔
      uVec = -((g : ℂ) / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * faVec := by
  rw [hxa]; constructor <;> intro h <;> rw [h] <;> ring

private theorem dr_synthesis_characteristic_aux (R : DelayedResonator) (α : ℂ) {ω g τ : ℝ}
    {faVec xpVec xaVec : ℂ} (hm : R.mass ≠ 0) (hω : ω ≠ 0) (hfa : faVec ≠ 0)
    (hxp : xpVec = α * faVec) (hxa : xaVec = -(1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) * faVec) :
    (∃ uVec : ℂ,
      -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
          (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xpVec - xaVec) + uVec ∧
        uVec = (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * xaVec) ↔
      (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
        -((R.mass : ℂ) * (ω : ℂ) ^ 2) * (1 - (Complex.I * (ω : ℂ) * (R.damping : ℂ) +
          (R.stiffness : ℂ)) * (α + 1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2))) := by
  have hmc : (R.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  simp_rw [dr_control_phasor_of_receptance R α hm hω hxp hxa,
    dr_control_phasor_of_gain_delay R ω g τ hxa]
  refine ⟨fun ⟨_, hu1, hu2⟩ ↦ ?_, fun hQ ↦ ⟨_, ?_, rfl⟩⟩
  · rw [mul_right_cancel₀ hfa (hu1.symm.trans hu2)]; field_simp [hmc, hωc]
  · congr 1
    rw [show -((g : ℂ) / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) *
          Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
        -(((g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) /
          ((R.mass : ℂ) * (ω : ℂ) ^ 2)) by ring, hQ]
    field_simp [hmc, hωc]

/-- Equivalence between simultaneous satisfaction of the steady-state absorber balance and delayed
position feedback equations (for `f⃗_a ≠ 0`) and `g e^{-i ω τ} = Q(ω)`. -/
theorem dr_synthesis_characteristic_iff {d : ℕ} (P : MassSpringChain d)
    (R : DelayedResonator) (p s : Fin d) {ω g τ : ℝ} {faVec xpVec xaVec : ℂ}
    (hm : R.mass ≠ 0) (hω : ω ≠ 0) (hfa : faVec ≠ 0)
    (hxp : xpVec = P.absorberAttachmentReceptance p s ω * faVec)
    (hxa : xaVec = -(1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) * faVec) :
    (∃ uVec : ℂ,
      -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
          (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xpVec - xaVec) + uVec ∧
        uVec = (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * xaVec) ↔
      (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) = drTransferQ P R p s ω := by
  rw [drTransferQ_def]; exact dr_synthesis_characteristic_aux R _ hm hω hfa hxp hxa

/-- Newtonian action-reaction counterpart of `dr_synthesis_characteristic_iff` when the absorber
reaction acts with sign `-B_a` on mass `m_p`, yielding `drTransferQActionReaction`. -/
theorem dr_synthesis_characteristic_actionReaction_iff {d : ℕ} (P : MassSpringChain d)
    (R : DelayedResonator) (p s : Fin d) {ω g τ : ℝ} {faVec xpVec xaVec : ℂ}
    (hm : R.mass ≠ 0) (hω : ω ≠ 0) (hfa : faVec ≠ 0)
    (hxp : xpVec = -P.absorberAttachmentReceptance p s ω * faVec)
    (hxa : xaVec = -(1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) * faVec) :
    (∃ uVec : ℂ,
      -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec =
          (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * (xpVec - xaVec) + uVec ∧
        uVec = (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * xaVec) ↔
      (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
        drTransferQActionReaction P R p s ω := by
  rw [drTransferQActionReaction_def]; exact dr_synthesis_characteristic_aux R _ hm hω hfa hxp hxa

/-- Every gain-delay pair `(g, τ)` in `IsInDrBranchSet Q ω g τ` satisfies `g e^{-i ω τ} = Q` for
any `Q : ℂ` and any nonzero frequency `ω ≠ 0`. -/
theorem dr_branch_imp_characteristic_eq (Q : ℂ) {ω g τ : ℝ} (hω : ω ≠ 0)
    (hBr : IsInDrBranchSet Q ω g τ) :
    (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) = Q := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [isInDrBranchSet_iff] at hBr
  rcases hBr with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · rw [drGainPlus_apply, drDelayPlus_def]
    have hexp : -Complex.I * (ω : ℂ) * (((-Complex.arg Q + 2 * (k : ℝ) * Real.pi) / ω : ℝ) : ℂ) =
        (Complex.arg Q : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hωc]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact Complex.norm_mul_exp_arg_mul_I Q
  · rw [drGainMinus_apply, drDelayMinus_def]
    have hexp : -Complex.I * (ω : ℂ) *
          (((Real.pi - Complex.arg Q + 2 * (k : ℝ) * Real.pi) / ω : ℝ) : ℂ) =
        (Complex.arg Q : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I +
          ((-(k + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hωc]; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.ofReal_neg]
    calc -(‖Q‖ : ℂ) * (Complex.exp ((Complex.arg Q : ℂ) * Complex.I) * (-1))
        = (‖Q‖ : ℂ) * Complex.exp ((Complex.arg Q : ℂ) * Complex.I) := by ring
      _ = Q := Complex.norm_mul_exp_arg_mul_I Q

private theorem ofReal_eq_of_exp_mul_I_eq {θ φ : ℝ}
    (h : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((φ : ℂ) * Complex.I)) :
    ∃ m : ℤ, θ = φ + (m : ℝ) * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨m, Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)⟩
  calc (θ : ℂ) * Complex.I = (φ : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    _ = ((φ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring

/-- Exact equivalence between `g e^{-i ω τ} = Q` and membership in the delayed resonator gain-delay
branch sets `(g⁺, τ⁺_k)` and `(g⁻, τ⁻_k)` for nonzero `ω` and nonzero target `Q`. -/
theorem dr_characteristic_eq_iff_branch {Q : ℂ} {ω : ℝ} (hω : ω ≠ 0) (hQ : Q ≠ 0) (g τ : ℝ) :
    (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) = Q ↔
      IsInDrBranchSet Q ω g τ := by
  refine ⟨fun hEq ↦ ?_, dr_branch_imp_characteristic_eq Q hω⟩
  have hnorm : |g| = ‖Q‖ := by
    have h1 := congrArg norm hEq
    have hexp_norm : ‖Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (ω : ℂ) * (τ : ℂ) = ((-ω * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm, mul_one] at h1
  have hQnorm : (‖Q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hQ)
  rw [isInDrBranchSet_iff]
  rcases eq_or_eq_neg_of_abs_eq hnorm with rfl | rfl
  · left
    have hexp_eq : Complex.exp (((-ω * τ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg Q : ℂ) * Complex.I) := by
      apply mul_left_cancel₀ hQnorm
      rw [show ((-ω * τ : ℝ) : ℂ) * Complex.I = -Complex.I * (ω : ℂ) * (τ : ℂ) by push_cast; ring,
        hEq, Complex.norm_mul_exp_arg_mul_I]
    obtain ⟨m, hm⟩ := ofReal_eq_of_exp_mul_I_eq hexp_eq
    refine ⟨-m, (drGainPlus_apply Q).symm, ?_⟩
    rw [drDelayPlus_def, eq_div_iff hω]; push_cast; linarith
  · right
    have hexp_eq : Complex.exp (((-ω * τ + Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg Q : ℂ) * Complex.I) := by
      apply mul_left_cancel₀ hQnorm
      have hz : Complex.exp (((-ω * τ + Real.pi : ℝ) : ℂ) * Complex.I) =
          -Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) := by
        rw [show ((-ω * τ + Real.pi : ℝ) : ℂ) * Complex.I =
            -Complex.I * (ω : ℂ) * (τ : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      rw [hz, mul_neg, ← neg_mul, ← Complex.ofReal_neg, hEq, Complex.norm_mul_exp_arg_mul_I]
    obtain ⟨m, hm⟩ := ofReal_eq_of_exp_mul_I_eq hexp_eq
    refine ⟨-m, (drGainMinus_apply Q).symm, ?_⟩
    rw [drDelayMinus_def, eq_div_iff hω]; push_cast; linarith

private theorem drDelayPlus_zero (Q : ℂ) (ω : ℝ) :
    drDelayPlus Q ω 0 = -Complex.arg Q / ω := by rw [drDelayPlus_def]; simp

private theorem drDelayMinus_zero (Q : ℂ) (ω : ℝ) :
    drDelayMinus Q ω 0 = (Real.pi - Complex.arg Q) / ω := by rw [drDelayMinus_def]; simp

private theorem num_nonneg_of_div_nonneg {a ω : ℝ} (hω : 0 < ω) (h : 0 ≤ a / ω) : 0 ≤ a := by
  have hmul := mul_nonneg h hω.le; rwa [div_mul_cancel₀ _ hω.ne'] at hmul

private theorem int_nonneg_of_lt_two_pi {c : ℝ} {k : ℤ}
    (hc : c < 2 * Real.pi) (h : 0 ≤ c + 2 * (k : ℝ) * Real.pi) : (0 : ℝ) ≤ (k : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_int : (0 : ℤ) ≤ k := by
    have hlt : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith)
    omega
  exact_mod_cast hk_int

/-- The canonical minimum-delay pair `(g₀, τ₀) = drMinDelayPair Q ω` belongs to the branch set and
has nonnegative delay strictly bounded by `π / ω` whenever `0 < ω`. -/
theorem drMinDelayPair_spec (Q : ℂ) {ω : ℝ} (hω : 0 < ω) :
    IsInDrBranchSet Q ω (drMinDelayPair Q ω).1 (drMinDelayPair Q ω).2 ∧
      0 ≤ (drMinDelayPair Q ω).2 ∧ (drMinDelayPair Q ω).2 < Real.pi / ω := by
  have harg_le : Complex.arg Q ≤ Real.pi := Complex.arg_le_pi Q
  have harg_gt : -Real.pi < Complex.arg Q := Complex.neg_pi_lt_arg Q
  rw [drMinDelayPair_def]
  split_ifs with hpos
  · refine ⟨(isInDrBranchSet_iff _ _ _ _).mpr (Or.inr ⟨0, rfl, rfl⟩), ?_⟩
    rw [drDelayMinus_zero]
    exact ⟨div_nonneg (by linarith) hω.le, (div_lt_div_iff_of_pos_right hω).mpr (by linarith)⟩
  · push Not at hpos
    refine ⟨(isInDrBranchSet_iff _ _ _ _).mpr (Or.inl ⟨0, rfl, rfl⟩), ?_⟩
    rw [drDelayPlus_zero]
    exact ⟨div_nonneg (by linarith) hω.le, (div_lt_div_iff_of_pos_right hω).mpr (by linarith)⟩

/-- Strict uniqueness of `drMinDelayPair Q ω` as the minimum-nonnegative-delay realization in
`IsInDrBranchSet Q ω`: every branch pair `(g, τ)` with `0 ≤ τ` satisfies `τ₀ ≤ τ`, with equality
`τ = τ₀` forcing `g = g₀`. -/
theorem drMinDelayPair_unique (Q : ℂ) {ω : ℝ} (hω : 0 < ω) {g τ : ℝ}
    (hBr : IsInDrBranchSet Q ω g τ) (hτ : 0 ≤ τ) :
    (drMinDelayPair Q ω).2 ≤ τ ∧
      (τ = (drMinDelayPair Q ω).2 → g = (drMinDelayPair Q ω).1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg_le : Complex.arg Q ≤ Real.pi := Complex.arg_le_pi Q
  have harg_gt : -Real.pi < Complex.arg Q := Complex.neg_pi_lt_arg Q
  rw [drMinDelayPair_def]; rw [isInDrBranchSet_iff] at hBr
  split_ifs with hpos
  · rw [drDelayMinus_zero]
    rcases hBr with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · rw [drDelayPlus_def] at hτ ⊢
      have hnum := num_nonneg_of_div_nonneg hω hτ
      have hk_ge_one : (1 : ℤ) ≤ k := by
        have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by nlinarith)
        omega
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_one
      have hlt : (Real.pi - Complex.arg Q) / ω < (-Complex.arg Q + 2 * (k : ℝ) * Real.pi) / ω :=
        (div_lt_div_iff_of_pos_right hω).mpr (by nlinarith)
      exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne'⟩
    · rw [drDelayMinus_def] at hτ ⊢
      have hk := int_nonneg_of_lt_two_pi (by linarith) (num_nonneg_of_div_nonneg hω hτ)
      exact ⟨(div_le_div_iff_of_pos_right hω).mpr (by nlinarith), fun _ ↦ rfl⟩
  · push Not at hpos; rw [drDelayPlus_zero]
    rcases hBr with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · rw [drDelayPlus_def] at hτ ⊢
      have hk := int_nonneg_of_lt_two_pi (by linarith) (num_nonneg_of_div_nonneg hω hτ)
      exact ⟨(div_le_div_iff_of_pos_right hω).mpr (by nlinarith), fun _ ↦ rfl⟩
    · rw [drDelayMinus_def] at hτ ⊢
      have hk := int_nonneg_of_lt_two_pi (by linarith) (num_nonneg_of_div_nonneg hω hτ)
      have hlt : -Complex.arg Q / ω < (Real.pi - Complex.arg Q + 2 * (k : ℝ) * Real.pi) / ω :=
        (div_lt_div_iff_of_pos_right hω).mpr (by nlinarith)
      exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne'⟩

/-- Complete synthesis and minimum-nonnegative-delay uniqueness characterization directly in terms
of the complex equation `g e^{-i ω τ} = Q` for `0 < ω` and `Q ≠ 0`. -/
theorem drMinDelayPair_characteristic_unique {Q : ℂ} {ω : ℝ} (hω : 0 < ω) (hQ : Q ≠ 0) :
    let p0 := drMinDelayPair Q ω
    (p0.1 : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (p0.2 : ℂ)) = Q ∧
      p0.1 ≠ 0 ∧ 0 ≤ p0.2 ∧ p0.2 < Real.pi / ω ∧
      ∀ g τ : ℝ, (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) = Q →
        0 ≤ τ → p0.2 ≤ τ ∧ (τ = p0.2 → g = p0.1) := by
  dsimp only
  obtain ⟨hBr0, hnonneg0, hlt0⟩ := drMinDelayPair_spec Q hω
  refine ⟨dr_branch_imp_characteristic_eq Q hω.ne' hBr0, ?_, hnonneg0, hlt0, ?_⟩
  · rw [drMinDelayPair_def]; split_ifs <;> simp [hQ]
  · intro g τ hEq hτ
    exact drMinDelayPair_unique Q hω ((dr_characteristic_eq_iff_branch hω.ne' hQ g τ).mp hEq) hτ

/-! ### Absorber Link Fatigue Energy and Steady-State Actuation Power -/

/-- Double-frequency representation `W_a(t) = W̄_{a,mean} + Re(W⃗_a e^{i 2 ω t})`. -/
theorem absorberLinkEnergy_harmonic (R : DelayedResonator) (xaVec xpVec : ℂ) (ω t : ℝ) :
    absorberLinkEnergy R (harmonicSignal xaVec ω) (harmonicSignal xpVec ω) t =
      absorberLinkEnergyMean R xaVec xpVec +
        harmonicSignal (absorberLinkEnergyPhasor R xaVec xpVec) (2 * ω) t := by
  rw [absorberLinkEnergy_def, ← harmonicSignal_sub, sq,
    harmonicSignal_mul_harmonicSignal, absorberLinkEnergyMean_def, absorberLinkEnergyPhasor_def]
  have hnorm : (conj (xaVec - xpVec) * (xaVec - xpVec)).re = ‖xaVec - xpVec‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm, mul_add, harmonicSignal_real_mul]
  congr 1; · ring
  · congr 1; push_cast; ring

/-- Identity `W̄_{a,mean} + ‖W⃗_a‖ = W_{a,max}` for `0 ≤ k_a`. -/
theorem absorberLinkEnergyMean_add_norm_phasor (R : DelayedResonator) (xaVec xpVec : ℂ)
    (hk : 0 ≤ R.stiffness) :
    absorberLinkEnergyMean R xaVec xpVec + ‖absorberLinkEnergyPhasor R xaVec xpVec‖ =
      absorberLinkEnergyMax R xaVec xpVec := by
  rw [absorberLinkEnergyMean_def, absorberLinkEnergyPhasor_def, absorberLinkEnergyMax_def]
  have hc : (((1 / 4 : ℝ) * R.stiffness : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) * (R.stiffness : ℂ) := by
    push_cast; rfl
  rw [← hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]; ring

/-- Pointwise upper bound `W_a(t) ≤ W_{a,max}` for `0 ≤ k_a`. -/
theorem absorberLinkEnergy_le_max (R : DelayedResonator) (xaVec xpVec : ℂ) (ω t : ℝ)
    (hk : 0 ≤ R.stiffness) :
    absorberLinkEnergy R (harmonicSignal xaVec ω) (harmonicSignal xpVec ω) t ≤
      absorberLinkEnergyMax R xaVec xpVec := by
  rw [absorberLinkEnergy_harmonic, ← absorberLinkEnergyMean_add_norm_phasor R xaVec xpVec hk]
  linarith [le_abs_self (harmonicSignal (absorberLinkEnergyPhasor R xaVec xpVec) (2 * ω) t),
    abs_harmonicSignal_le (absorberLinkEnergyPhasor R xaVec xpVec) (2 * ω) t]

/-- Attainment and exact `sSup` of the absorber link elastic energy for `0 ≤ k_a` and `ω ≠ 0`. -/
theorem absorberLinkEnergy_sSup (R : DelayedResonator) (xaVec xpVec : ℂ) {ω : ℝ}
    (hk : 0 ≤ R.stiffness) (hω : ω ≠ 0) :
    BddAbove (Set.range fun t ↦
        absorberLinkEnergy R (harmonicSignal xaVec ω) (harmonicSignal xpVec ω) t) ∧
      (∃ t : ℝ, absorberLinkEnergy R (harmonicSignal xaVec ω) (harmonicSignal xpVec ω) t =
        absorberLinkEnergyMax R xaVec xpVec) ∧
      sSup (Set.range fun t ↦
        absorberLinkEnergy R (harmonicSignal xaVec ω) (harmonicSignal xpVec ω) t) =
        absorberLinkEnergyMax R xaVec xpVec := by
  have h2ω : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  let t0 : ℝ := -Complex.arg (absorberLinkEnergyPhasor R xaVec xpVec) / (2 * ω)
  have hatt : absorberLinkEnergy R (harmonicSignal xaVec ω) (harmonicSignal xpVec ω) t0 =
      absorberLinkEnergyMax R xaVec xpVec := by
    rw [absorberLinkEnergy_harmonic,
      harmonicSignal_attain_norm (absorberLinkEnergyPhasor R xaVec xpVec) h2ω]
    exact absorberLinkEnergyMean_add_norm_phasor R xaVec xpVec hk
  have hGreat : IsGreatest
      (Set.range fun t ↦ absorberLinkEnergy R (harmonicSignal xaVec ω) (harmonicSignal xpVec ω) t)
      (absorberLinkEnergyMax R xaVec xpVec) :=
    ⟨⟨t0, hatt⟩, fun _ ⟨t, ht⟩ ↦ ht ▸ absorberLinkEnergy_le_max R xaVec xpVec ω t hk⟩
  exact ⟨hGreat.bddAbove, ⟨t0, hatt⟩, hGreat.csSup_eq⟩

/-- Target-stage closed-form expression for `W_{a,max}` in terms of `f⃗_a`. -/
theorem absorberLinkEnergyMax_target_stage {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator)
    (p s : Fin d) (ω : ℝ) {faVec xaVec xpVec : ℂ}
    (hxa : xaVec = -(1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) * faVec)
    (hxp : xpVec = P.absorberAttachmentReceptance p s ω * faVec) :
    absorberLinkEnergyMax R xaVec xpVec =
      (1 / 2 : ℝ) * R.stiffness *
        ‖(-(1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2)) - P.absorberAttachmentReceptance p s ω) *
          faVec‖ ^ 2 := by
  rw [absorberLinkEnergyMax_def, hxa, hxp]; congr 3; ring

/-- Double-frequency representation `p(t) = p̄_{mean} + Re(p⃗ e^{i 2 ω t})`. -/
theorem actuationPower_harmonic (ω : ℝ) (uVec xpVec xaVec : ℂ) (t : ℝ) :
    actuationPower (harmonicSignal uVec ω) (harmonicSignal xpVec ω) (harmonicSignal xaVec ω) t =
      actuationPowerMean ω uVec xpVec xaVec +
        harmonicSignal (actuationPowerPhasor ω uVec xpVec xaVec) (2 * ω) t := by
  rw [actuationPower_def, deriv_harmonicSignal, deriv_harmonicSignal, ← harmonicSignal_sub,
    harmonicSignal_mul_harmonicSignal, actuationPowerMean_def, actuationPowerPhasor_def]
  congr 1; · congr 2; ring
  · congr 1; ring

/-- Norm of the double-frequency actuation power phasor equals `actuationPowerAmp` for `0 ≤ ω`. -/
theorem norm_actuationPowerPhasor {ω : ℝ} (hω : 0 ≤ ω) (uVec xpVec xaVec : ℂ) :
    ‖actuationPowerPhasor ω uVec xpVec xaVec‖ = actuationPowerAmp ω uVec xpVec xaVec := by
  rw [actuationPowerPhasor_def, actuationPowerAmp_def]
  have hrew : ((1 / 2 : ℝ) : ℂ) * Complex.I * (ω : ℂ) * uVec * (xpVec - xaVec) =
      (((1 / 2 : ℝ) * ω : ℝ) : ℂ) * Complex.I * (uVec * (xpVec - xaVec)) := by push_cast; ring
  rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_I, mul_one]

/-- Average actuation power bound `|p̄_{mean}| ≤ p̄` for `0 ≤ ω`. -/
theorem abs_actuationPowerMean_le_amp {ω : ℝ} (hω : 0 ≤ ω) (uVec xpVec xaVec : ℂ) :
    |actuationPowerMean ω uVec xpVec xaVec| ≤ actuationPowerAmp ω uVec xpVec xaVec := by
  rw [actuationPowerMean_def, actuationPowerAmp_def, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * |(Complex.I * (ω : ℂ) * conj uVec * (xpVec - xaVec)).re|
      ≤ (1 / 2 : ℝ) * ‖Complex.I * (ω : ℂ) * conj uVec * (xpVec - xaVec)‖ := by
        gcongr; exact Complex.abs_re_le_norm _
    _ = (1 / 2 : ℝ) * ω * ‖uVec * (xpVec - xaVec)‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hω, Complex.norm_conj, norm_mul]; ring

/-- Simplification `P_{max} = p̄ + |p̄_{mean}|` for `0 ≤ ω`. -/
theorem actuationPowerMax_eq_amp_add_abs_mean {ω : ℝ} (hω : 0 ≤ ω) (uVec xpVec xaVec : ℂ) :
    actuationPowerMax ω uVec xpVec xaVec =
      actuationPowerAmp ω uVec xpVec xaVec + |actuationPowerMean ω uVec xpVec xaVec| := by
  obtain ⟨hm_lo, hm_hi⟩ := abs_le.mp (abs_actuationPowerMean_le_amp hω uVec xpVec xaVec)
  rw [actuationPowerMax_def, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  rcases le_total 0 (actuationPowerMean ω uVec xpVec xaVec) with hm | hm
  · rw [abs_of_nonneg hm, max_eq_left (by linarith)]
  · rw [abs_of_nonpos hm, max_eq_right (by linarith)]; ring

/-- Pointwise upper bound `|p(t)| ≤ P_{max}` for `0 ≤ ω`. -/
theorem abs_actuationPower_le_max {ω : ℝ} (hω : 0 ≤ ω) (uVec xpVec xaVec : ℂ) (t : ℝ) :
    |actuationPower (harmonicSignal uVec ω) (harmonicSignal xpVec ω) (harmonicSignal xaVec ω) t| ≤
      actuationPowerMax ω uVec xpVec xaVec := by
  rw [actuationPower_harmonic, actuationPowerMax_eq_amp_add_abs_mean hω]
  calc |actuationPowerMean ω uVec xpVec xaVec +
          harmonicSignal (actuationPowerPhasor ω uVec xpVec xaVec) (2 * ω) t|
      ≤ |actuationPowerMean ω uVec xpVec xaVec| +
          |harmonicSignal (actuationPowerPhasor ω uVec xpVec xaVec) (2 * ω) t| := abs_add_le _ _
    _ ≤ |actuationPowerMean ω uVec xpVec xaVec| +
          ‖actuationPowerPhasor ω uVec xpVec xaVec‖ := by gcongr; exact abs_harmonicSignal_le _ _ _
    _ = actuationPowerAmp ω uVec xpVec xaVec + |actuationPowerMean ω uVec xpVec xaVec| := by
        rw [norm_actuationPowerPhasor hω, add_comm]

/-- Boundedness above, attainment, and `sup_t |p(t)| = P_{max}` for `0 < ω`. -/
theorem actuationPower_abs_sSup {ω : ℝ} (hω : 0 < ω) (uVec xpVec xaVec : ℂ) :
    BddAbove (Set.range fun t ↦
        |actuationPower (harmonicSignal uVec ω) (harmonicSignal xpVec ω)
          (harmonicSignal xaVec ω) t|) ∧
      (∃ t : ℝ, |actuationPower (harmonicSignal uVec ω) (harmonicSignal xpVec ω)
          (harmonicSignal xaVec ω) t| = actuationPowerMax ω uVec xpVec xaVec) ∧
      sSup (Set.range fun t ↦
        |actuationPower (harmonicSignal uVec ω) (harmonicSignal xpVec ω)
          (harmonicSignal xaVec ω) t|) = actuationPowerMax ω uVec xpVec xaVec := by
  have h2ω : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω.ne'
  have hA_nonneg : 0 ≤ actuationPowerAmp ω uVec xpVec xaVec := by
    rw [← norm_actuationPowerPhasor hω.le]; exact norm_nonneg _
  set m := actuationPowerMean ω uVec xpVec xaVec
  set W := actuationPowerPhasor ω uVec xpVec xaVec
  set A := actuationPowerAmp ω uVec xpVec xaVec
  have hatt : ∃ t0 : ℝ,
      |actuationPower (harmonicSignal uVec ω) (harmonicSignal xpVec ω)
        (harmonicSignal xaVec ω) t0| = actuationPowerMax ω uVec xpVec xaVec := by
    rcases le_total 0 m with hm | hm
    · refine ⟨-Complex.arg W / (2 * ω), ?_⟩
      rw [actuationPower_harmonic, harmonicSignal_attain_norm W h2ω,
        norm_actuationPowerPhasor hω.le, actuationPowerMax_eq_amp_add_abs_mean hω.le]
      change |m + A| = A + |m|; rw [abs_of_nonneg (by linarith), abs_of_nonneg hm, add_comm]
    · refine ⟨(Real.pi - Complex.arg W) / (2 * ω), ?_⟩
      rw [actuationPower_harmonic, harmonicSignal_attain_neg_norm W h2ω,
        norm_actuationPowerPhasor hω.le, actuationPowerMax_eq_amp_add_abs_mean hω.le]
      change |m + -A| = A + |m|; rw [abs_of_nonpos (by linarith), abs_of_nonpos hm]; ring
  obtain ⟨t0, ht0⟩ := hatt
  have hGreat : IsGreatest
      (Set.range fun t ↦
        |actuationPower (harmonicSignal uVec ω) (harmonicSignal xpVec ω)
          (harmonicSignal xaVec ω) t|)
      (actuationPowerMax ω uVec xpVec xaVec) :=
    ⟨⟨t0, ht0⟩, fun _ ⟨t, ht⟩ ↦ ht ▸ abs_actuationPower_le_max hω.le uVec xpVec xaVec t⟩
  exact ⟨hGreat.bddAbove, ⟨t0, ht0⟩, hGreat.csSup_eq⟩

end Papers.arxiv_2505_23608
