module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz El Ghazouani, Fouad Ibrahim Abdou
   Amir, Khoulane Mohamed, M'hamed Elomari, "Time Reparametrization, Not Fractional Calculus: A
   Reassessment of the Conformable Derivative", arXiv:2512.22366,
   https://arxiv.org/abs/2512.22366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.WeightedConformable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Shared Definitions and Time-Reparametrization Objects (`arXiv:2512.22366v1`, Section 3)

Formalizes the standing time-reparametrization setup of El Ghazouani, Amir, Mohamed, and Elomari
(`arXiv:2512.22366v1`, Section 3) on top of `FractionalCalculus` (`PaperLib`), including the
Khalil power-law weight $\psi_\alpha(t) = t^{1-\alpha}$, the exponential weight
$\psi_\alpha(t) = e^{(\alpha-1)t}$, and the Gamma-scaled weight
$\psi_\alpha(t) = t^{1-\alpha}/\Gamma(\alpha+1)$, together with shared conformable and classical
evolution predicates and the three-dimensional Lorenz vector field on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `TimeReparam`: smooth strictly increasing time-reparametrization diffeomorphism
  $(\psi, \varphi, \varphi^{-1})$ on $(0, \infty)$ normalized by $\varphi(0) = \varphi^{-1}(0) = 0$.
- `khalilTimeReparam`, `expTimeReparam`, `gammaScaledTimeReparam`: explicit instances for the three
  weights of Section 3, Example 1.
- `IsConformableODETraj`, `IsClassicalODETraj`: conformable and classical ODE trajectory
  predicates on $(0, \infty)$.
- `lorenzField`: the three-dimensional Lorenz vector field on `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

`Critical.tex` (`arXiv:2512.22366v1`):
- Section 3 (lines 108–128): standing weight $\psi_\alpha$ and reparametrization $\phi_\alpha$
  with Example 1 (`khalilTimeReparam`, `expTimeReparam`, `gammaScaledTimeReparam`).
- Section 4.4 (lines 454–491): conformable/classical autonomous ODE predicates and Lorenz vector
  field (`IsConformableODETraj`, `IsClassicalODETraj`, `lorenzField`).

## Formalization Notes

None in the shared definitions; discrepancies in downstream claims are documented in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2512_22366

open FractionalCalculus Set

public section

/-- Time-reparametrization diffeomorphism $(\psi_\alpha, \phi_\alpha, \phi_\alpha^{-1})$ on
$(0, \infty)$ normalized at $0$: $\psi_\alpha > 0$ on $(0, \infty)$, $\phi_\alpha(0) = 0$,
$\phi_\alpha$ and $\phi_\alpha^{-1}$ are mutual inverses on $(0, \infty)$ with
$\phi_\alpha'(t) = \psi_\alpha(t)^{-1}$ and
$(\phi_\alpha^{-1})'(\tau) = \psi_\alpha(\phi_\alpha^{-1}(\tau))$. -/
@[ext]
structure TimeReparam where
  /-- Weight function $\psi_\alpha(t) > 0$ for $t > 0$. -/
  ψ : ℝ → ℝ
  /-- Reparametrized time coordinate $\phi_\alpha(t) = \int_0^t \psi_\alpha(s)^{-1}\,ds$. -/
  φ : ℝ → ℝ
  /-- Inverse time coordinate $\phi_\alpha^{-1}(\tau)$. -/
  φInv : ℝ → ℝ
  /-- Positivity of $\psi_\alpha$ on $(0, \infty)$. -/
  ψ_pos : ∀ {t : ℝ}, 0 < t → 0 < ψ t
  /-- Normalization $\phi_\alpha(0) = 0$. -/
  φ_zero : φ 0 = 0
  /-- Normalization $\phi_\alpha^{-1}(0) = 0$. -/
  φInv_zero : φInv 0 = 0
  /-- $\phi_\alpha$ maps $(0, \infty)$ into $(0, \infty)$. -/
  mapsTo_Ioi : MapsTo φ (Ioi 0) (Ioi 0)
  /-- $\phi_\alpha^{-1}$ maps $(0, \infty)$ into $(0, \infty)$. -/
  mapsTo_φInv_Ioi : MapsTo φInv (Ioi 0) (Ioi 0)
  /-- Left inverse identity $\phi_\alpha^{-1}(\phi_\alpha(t)) = t$ for $t > 0$. -/
  leftInvOn_Ioi : LeftInvOn φInv φ (Ioi 0)
  /-- Right inverse identity $\phi_\alpha(\phi_\alpha^{-1}(\tau)) = \tau$ for $\tau > 0$. -/
  rightInvOn_Ioi : RightInvOn φInv φ (Ioi 0)
  /-- Derivative $\phi_\alpha'(t) = \psi_\alpha(t)^{-1}$ for $t > 0$. -/
  hasDerivAt_φ : ∀ {t : ℝ}, 0 < t → HasDerivAt φ (ψ t)⁻¹ t
  /-- Inverse derivative $(\phi_\alpha^{-1})'(\tau) = \psi_\alpha(\phi_\alpha^{-1}(\tau))$. -/
  hasDerivAt_φInv : ∀ {τ : ℝ}, 0 < τ → HasDerivAt φInv (ψ (φInv τ)) τ

namespace TimeReparam

/-- Positivity implies $\psi(t) \ne 0$ for all $t > 0$. -/
theorem ψ_ne_zero (R : TimeReparam) {t : ℝ} (ht : 0 < t) : R.ψ t ≠ 0 :=
  (R.ψ_pos ht).ne'

/-- $\phi(t) > 0$ for all $t > 0$. -/
theorem φ_pos (R : TimeReparam) {t : ℝ} (ht : 0 < t) : 0 < R.φ t :=
  R.mapsTo_Ioi ht

/-- $\phi^{-1}(\tau) > 0$ for all $\tau > 0$. -/
theorem φInv_pos (R : TimeReparam) {τ : ℝ} (hτ : 0 < τ) : 0 < R.φInv τ :=
  R.mapsTo_φInv_Ioi hτ

/-- Left inverse identity $\phi^{-1}(\phi(t)) = t$ for $t > 0$. -/
@[simp]
theorem φInv_φ (R : TimeReparam) {t : ℝ} (ht : 0 < t) : R.φInv (R.φ t) = t :=
  R.leftInvOn_Ioi ht

/-- Right inverse identity $\phi(\phi^{-1}(\tau)) = \tau$ for $\tau > 0$. -/
@[simp]
theorem φ_φInv (R : TimeReparam) {τ : ℝ} (hτ : 0 < τ) : R.φ (R.φInv τ) = τ :=
  R.rightInvOn_Ioi hτ

/-- Left inverse identity $\phi^{-1}(\phi(t)) = t$ for $t \ge 0$. -/
theorem φInv_φ_nonneg (R : TimeReparam) {t : ℝ} (ht : 0 ≤ t) : R.φInv (R.φ t) = t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [R.φ_zero, R.φInv_zero]
  · exact R.φInv_φ hpos

/-- Right inverse identity $\phi(\phi^{-1}(\tau)) = \tau$ for $\tau \ge 0$. -/
theorem φ_φInv_nonneg (R : TimeReparam) {τ : ℝ} (hτ : 0 ≤ τ) : R.φ (R.φInv τ) = τ := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · rw [R.φInv_zero, R.φ_zero]
  · exact R.φ_φInv hpos

/-- Strict monotonicity of $\phi$ on $(0, \infty)$. -/
theorem strictMonoOn_φ_Ioi (R : TimeReparam) : StrictMonoOn R.φ (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht ↦ (R.hasDerivAt_φ ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioi] at ht
      rw [(R.hasDerivAt_φ ht).deriv]
      exact inv_pos.mpr (R.ψ_pos ht))

/-- Strict monotonicity of $\phi$ on $[0, \infty)$. -/
theorem strictMonoOn_φ_Ici (R : TimeReparam) : StrictMonoOn R.φ (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [R.φ_zero]
    exact R.φ_pos hab
  · exact R.strictMonoOn_φ_Ioi ha' (lt_trans ha' hab) hab

/-- Strict monotonicity of $\phi^{-1}$ on $(0, \infty)$. -/
theorem strictMonoOn_φInv_Ioi (R : TimeReparam) : StrictMonoOn R.φInv (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun τ hτ ↦ (R.hasDerivAt_φInv hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ by
      rw [interior_Ioi] at hτ
      rw [(R.hasDerivAt_φInv hτ).deriv]
      exact R.ψ_pos (R.φInv_pos hτ))

/-- Strict monotonicity of $\phi^{-1}$ on $[0, \infty)$. -/
theorem strictMonoOn_φInv_Ici (R : TimeReparam) : StrictMonoOn R.φInv (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [R.φInv_zero]
    exact R.φInv_pos hab
  · exact R.strictMonoOn_φInv_Ioi ha' (lt_trans ha' hab) hab

/-- Continuity of $\phi^{-1}$ on $(0, \infty)$. -/
theorem continuousOn_φInv_Ioi (R : TimeReparam) : ContinuousOn R.φInv (Ioi 0) :=
  fun _ hτ ↦ (R.hasDerivAt_φInv hτ).continuousAt.continuousWithinAt

/-- Pointwise weighted conformable differentiability along `R` at $t > 0$ is equivalent to
classical differentiability of $f \circ \phi^{-1}$ at $\phi(t)$. -/
theorem hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv (R : TimeReparam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (f' : E) {t : ℝ} (ht : 0 < t) :
    HasWeightedConformableDerivAt R.ψ f f' t ↔ HasDerivAt (f ∘ R.φInv) f' (R.φ t) := by
  have hinv : HasDerivAt R.φInv (R.ψ t) (R.φ t) := by
    simpa [R.φInv_φ ht] using R.hasDerivAt_φInv (R.φ_pos ht)
  exact FractionalCalculus.hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv isOpen_Ioi ht
    R.leftInvOn_Ioi (R.hasDerivAt_φ ht) hinv (R.ψ_ne_zero ht)

/-- Pointwise time-reparametrization identity `weightedConformableDeriv R.ψ f t =
deriv (f ∘ R.φInv) (R.φ t)` for $t > 0$. -/
theorem weightedConformableDeriv_eq_deriv_comp_inv (R : TimeReparam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    weightedConformableDeriv R.ψ f t = deriv (f ∘ R.φInv) (R.φ t) :=
  FractionalCalculus.weightedConformableDeriv_eq_deriv_comp_inv isOpen_Ioi isOpen_Ioi ht
    R.mapsTo_Ioi R.leftInvOn_Ioi R.rightInvOn_Ioi R.continuousOn_φInv_Ioi (R.hasDerivAt_φ ht)
    (R.ψ_ne_zero ht)

/-- Iterated time-reparametrization identity `iteratedWeightedConformableDeriv R.ψ n f t =
iteratedDeriv n (f ∘ R.φInv) (R.φ t)` for $t > 0$. -/
theorem iteratedWeightedConformableDeriv_eq_iteratedDeriv_comp_inv (R : TimeReparam)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) R.φInv (Ioi 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    iteratedWeightedConformableDeriv R.ψ n f t = iteratedDeriv n (f ∘ R.φInv) (R.φ t) :=
  FractionalCalculus.iteratedWeightedConformableDeriv_eq_iteratedDeriv_comp_inv isOpen_Ioi
    isOpen_Ioi R.mapsTo_Ioi R.leftInvOn_Ioi R.rightInvOn_Ioi hsmooth
    (fun _ hs ↦ R.ψ_ne_zero hs) (fun _ hs ↦ R.hasDerivAt_φ hs) n t ht

end TimeReparam

/-- Khalil power-law time reparametrization $\psi_\alpha(t) = t^{1-\alpha}$ with
$\phi_\alpha(t) = t^\alpha / \alpha$ and $\phi_\alpha^{-1}(\tau) = (\alpha \tau)^{1/\alpha}$
for $\alpha > 0$. -/
noncomputable def khalilTimeReparam {α : ℝ} (hα : 0 < α) : TimeReparam where
  ψ t := t ^ (1 - α)
  φ t := t ^ α / α
  φInv τ := (α * τ) ^ α⁻¹
  ψ_pos ht := Real.rpow_pos_of_pos ht _
  φ_zero := by simp [Real.zero_rpow hα.ne']
  φInv_zero := by simp [Real.zero_rpow (inv_ne_zero hα.ne')]
  mapsTo_Ioi t ht := div_pos (Real.rpow_pos_of_pos ht α) hα
  mapsTo_φInv_Ioi τ hτ := Real.rpow_pos_of_pos (mul_pos hα hτ) α⁻¹
  leftInvOn_Ioi t ht := by
    dsimp only
    rw [mul_div_cancel₀ _ hα.ne', ← Real.rpow_mul ht.le, mul_inv_cancel₀ hα.ne',
      Real.rpow_one]
  rightInvOn_Ioi τ hτ := by
    dsimp only
    rw [← Real.rpow_mul (mul_pos hα hτ).le, inv_mul_cancel₀ hα.ne', Real.rpow_one,
      mul_div_cancel_left₀ _ hα.ne']
  hasDerivAt_φ ht := khalil_reparam_hasDerivAt hα.ne' ht
  hasDerivAt_φInv {τ} hτ := by
    have ht : 0 < (α * τ) ^ α⁻¹ := Real.rpow_pos_of_pos (mul_pos hα hτ) α⁻¹
    have hφ : ((α * τ) ^ α⁻¹) ^ α / α = τ := by
      rw [← Real.rpow_mul (mul_pos hα hτ).le, inv_mul_cancel₀ hα.ne', Real.rpow_one,
        mul_div_cancel_left₀ _ hα.ne']
    simpa [hφ] using khalil_reparam_inv_hasDerivAt hα ht

@[simp]
theorem khalilTimeReparam_ψ {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (khalilTimeReparam hα).ψ t = t ^ (1 - α) := by
  unfold khalilTimeReparam; rfl

@[simp]
theorem khalilTimeReparam_φ {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (khalilTimeReparam hα).φ t = t ^ α / α := by
  unfold khalilTimeReparam; rfl

@[simp]
theorem khalilTimeReparam_φInv {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    (khalilTimeReparam hα).φInv τ = (α * τ) ^ α⁻¹ := by
  unfold khalilTimeReparam; rfl

/-- Smoothness of `(khalilTimeReparam hα).φInv` on `(0, ∞)` for `α > 0`. -/
theorem contDiffOn_khalilTimeReparam_φInv {α : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (khalilTimeReparam hα).φInv (Ioi 0) := by
  have heq : (khalilTimeReparam hα).φInv = fun τ : ℝ ↦ (α * τ) ^ α⁻¹ := by
    ext τ; exact khalilTimeReparam_φInv hα τ
  rw [heq]
  exact (contDiff_const.mul contDiff_id).contDiffOn.rpow_const_of_ne
    (fun τ hτ ↦ (mul_pos hα hτ).ne')

/-- Exponentially scaled time reparametrization $\psi_\alpha(t) = e^{(\alpha-1)t}$ with
$\phi_\alpha(t) = \frac{e^{(1-\alpha)t} - 1}{1 - \alpha}$ and
$\phi_\alpha^{-1}(\tau) = \frac{\ln(1 + (1 - \alpha)\tau)}{1 - \alpha}$ for $\alpha < 1$. -/
noncomputable def expTimeReparam {α : ℝ} (hα : α < 1) : TimeReparam where
  ψ t := Real.exp ((α - 1) * t)
  φ t := (Real.exp ((1 - α) * t) - 1) / (1 - α)
  φInv τ := Real.log (1 + (1 - α) * τ) / (1 - α)
  ψ_pos _ := Real.exp_pos _
  φ_zero := by simp
  φInv_zero := by simp
  mapsTo_Ioi t ht := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα
    have h2 : 1 < Real.exp ((1 - α) * t) := Real.one_lt_exp_iff.mpr (mul_pos h1 ht)
    exact div_pos (sub_pos.mpr h2) h1
  mapsTo_φInv_Ioi τ hτ := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα
    have h2 : 1 < 1 + (1 - α) * τ := lt_add_of_pos_right 1 (mul_pos h1 hτ)
    exact div_pos (Real.log_pos h2) h1
  leftInvOn_Ioi t _ := by
    have h1 : 1 - α ≠ 0 := (sub_pos.mpr hα).ne'
    dsimp only
    rw [mul_div_cancel₀ _ h1, add_sub_cancel, Real.log_exp, mul_div_cancel_left₀ _ h1]
  rightInvOn_Ioi τ hτ := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα
    have h2 : 0 < 1 + (1 - α) * τ := by linarith [mul_pos h1 hτ]
    dsimp only
    rw [mul_div_cancel₀ _ h1.ne', Real.exp_log h2, add_sub_cancel_left,
      mul_div_cancel_left₀ _ h1.ne']
  hasDerivAt_φ {t} _ := by
    have h1 : 1 - α ≠ 0 := (sub_pos.mpr hα).ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - α) * s) (1 - α) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - α)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((1 - α) * s) - 1)
        (Real.exp ((1 - α) * t) * (1 - α)) t :=
      (hlin.exp).sub_const 1
    have hdiv := hexp.div_const (1 - α)
    have hval : Real.exp ((1 - α) * t) * (1 - α) / (1 - α) =
        (Real.exp ((α - 1) * t))⁻¹ := by
      rw [mul_div_cancel_right₀ _ h1, ← Real.exp_neg]
      congr 1
      ring
    rwa [hval] at hdiv
  hasDerivAt_φInv {τ} hτ := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα
    have h2 : 0 < 1 + (1 - α) * τ := by linarith [mul_pos h1 hτ]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + (1 - α) * u) (1 - α) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (1 - α)).const_add 1
    have hlog := (hlin.log h2.ne').div_const (1 - α)
    have hval : (1 - α) / (1 + (1 - α) * τ) / (1 - α) =
        Real.exp ((α - 1) * (Real.log (1 + (1 - α) * τ) / (1 - α))) := by
      have hexp : (α - 1) * (Real.log (1 + (1 - α) * τ) / (1 - α)) =
          -Real.log (1 + (1 - α) * τ) := by
        have h1ne : 1 - α ≠ 0 := h1.ne'
        calc
          (α - 1) * (Real.log (1 + (1 - α) * τ) / (1 - α))
              = -(Real.log (1 + (1 - α) * τ) * ((1 - α) / (1 - α))) := by ring
          _ = -Real.log (1 + (1 - α) * τ) := by rw [div_self h1ne, mul_one]
      rw [hexp, Real.exp_neg, Real.exp_log h2, div_right_comm, div_self h1.ne', one_div]
    rwa [hval] at hlog

@[simp]
theorem expTimeReparam_ψ {α : ℝ} (hα : α < 1) (t : ℝ) :
    (expTimeReparam hα).ψ t = Real.exp ((α - 1) * t) := by
  unfold expTimeReparam; rfl

@[simp]
theorem expTimeReparam_φ {α : ℝ} (hα : α < 1) (t : ℝ) :
    (expTimeReparam hα).φ t = (Real.exp ((1 - α) * t) - 1) / (1 - α) := by
  unfold expTimeReparam; rfl

@[simp]
theorem expTimeReparam_φInv {α : ℝ} (hα : α < 1) (τ : ℝ) :
    (expTimeReparam hα).φInv τ = Real.log (1 + (1 - α) * τ) / (1 - α) := by
  unfold expTimeReparam; rfl

/-- Gamma-scaled power-law time reparametrization
$\psi_\alpha(t) = t^{1-\alpha}/\Gamma(\alpha+1)$ with
$\phi_\alpha(t) = \Gamma(\alpha+1) t^\alpha / \alpha$ and
$\phi_\alpha^{-1}(\tau) = (\alpha \tau / \Gamma(\alpha+1))^{1/\alpha}$ for $\alpha > 0$. -/
noncomputable def gammaScaledTimeReparam {α : ℝ} (hα : 0 < α) : TimeReparam :=
  let g := Real.Gamma (α + 1)
  have hg : 0 < g := Real.Gamma_pos_of_pos (by linarith)
  { ψ := fun t ↦ t ^ (1 - α) / g
    φ := fun t ↦ g * (t ^ α / α)
    φInv := fun τ ↦ (α * τ / g) ^ α⁻¹
    ψ_pos := fun ht ↦ div_pos (Real.rpow_pos_of_pos ht _) hg
    φ_zero := by simp [Real.zero_rpow hα.ne']
    φInv_zero := by simp [Real.zero_rpow (inv_ne_zero hα.ne')]
    mapsTo_Ioi := fun _ ht ↦ mul_pos hg (div_pos (Real.rpow_pos_of_pos ht α) hα)
    mapsTo_φInv_Ioi := fun _ hτ ↦ Real.rpow_pos_of_pos (div_pos (mul_pos hα hτ) hg) α⁻¹
    leftInvOn_Ioi := fun t ht ↦ by
      dsimp only
      have harg : α * (g * (t ^ α / α)) / g = t ^ α := by
        field_simp [hα.ne', hg.ne']
      rw [harg, ← Real.rpow_mul ht.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]
    rightInvOn_Ioi := fun τ hτ ↦ by
      have hpos : 0 < α * τ / g := div_pos (mul_pos hα hτ) hg
      dsimp only
      rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      field_simp [hα.ne', hg.ne']
    hasDerivAt_φ := fun {t} ht ↦ by
      have h1 := (khalil_reparam_hasDerivAt hα.ne' ht).const_mul g
      have hval : g * (t ^ (1 - α))⁻¹ = (t ^ (1 - α) / g)⁻¹ := by
        rw [inv_div, div_eq_mul_inv, mul_comm]
      rwa [hval] at h1
    hasDerivAt_φInv := fun {τ} hτ ↦ by
      have hpos : 0 < α * τ / g := div_pos (mul_pos hα hτ) hg
      have hbase : HasDerivAt (fun u : ℝ ↦ α * u / g) (α / g) τ := by
        simpa using ((hasDerivAt_id τ).const_mul α).div_const g
      have hrpow := HasDerivAt.rpow_const (p := α⁻¹) hbase (Or.inl hpos.ne')
      have hval : α / g * α⁻¹ * (α * τ / g) ^ (α⁻¹ - 1) =
          (((α * τ / g) ^ α⁻¹) ^ (1 - α)) / g := by
        have hpow_α : ((α * τ / g) ^ α⁻¹) ^ α = α * τ / g := by
          rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
        rw [Real.rpow_sub (Real.rpow_pos_of_pos hpos _), Real.rpow_one, hpow_α,
          Real.rpow_sub hpos, Real.rpow_one]
        field_simp [hα.ne', hg.ne', hτ.ne']
      rwa [hval] at hrpow }

@[simp]
theorem gammaScaledTimeReparam_ψ {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (gammaScaledTimeReparam hα).ψ t = t ^ (1 - α) / Real.Gamma (α + 1) := by
  unfold gammaScaledTimeReparam; rfl

@[simp]
theorem gammaScaledTimeReparam_φ {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (gammaScaledTimeReparam hα).φ t = Real.Gamma (α + 1) * (t ^ α / α) := by
  unfold gammaScaledTimeReparam; rfl

@[simp]
theorem gammaScaledTimeReparam_φInv {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    (gammaScaledTimeReparam hα).φInv τ = (α * τ / Real.Gamma (α + 1)) ^ α⁻¹ := by
  unfold gammaScaledTimeReparam; rfl

/-- Conformable differential equation trajectory $D_\psi^\alpha x(t) = F(t, x(t))$ for $t > 0$. -/
def IsConformableODETraj (R : TimeReparam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (x : ℝ → E) : Prop :=
  ∀ t : ℝ, 0 < t → HasWeightedConformableDerivAt R.ψ x (F t (x t)) t

/-- Definitional characterization of `IsConformableODETraj`. -/
theorem isConformableODETraj_def (R : TimeReparam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (x : ℝ → E) :
    IsConformableODETraj R F x =
      ∀ t : ℝ, 0 < t → HasWeightedConformableDerivAt R.ψ x (F t (x t)) t := by
  rfl

/-- Characterization of `IsConformableODETraj`. -/
@[simp]
theorem isConformableODETraj_iff (R : TimeReparam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {x : ℝ → E} :
    IsConformableODETraj R F x ↔
      ∀ t : ℝ, 0 < t → HasWeightedConformableDerivAt R.ψ x (F t (x t)) t := by
  rfl

/-- Classical differential equation trajectory $y'(\tau) = G(\tau, y(\tau))$ for $\tau > 0$. -/
def IsClassicalODETraj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E → E) (y : ℝ → E) : Prop :=
  ∀ τ : ℝ, 0 < τ → HasDerivAt y (G τ (y τ)) τ

/-- Definitional characterization of `IsClassicalODETraj`. -/
theorem isClassicalODETraj_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E → E) (y : ℝ → E) :
    IsClassicalODETraj G y = ∀ τ : ℝ, 0 < τ → HasDerivAt y (G τ (y τ)) τ := by
  rfl

/-- Characterization of `IsClassicalODETraj`. -/
@[simp]
theorem isClassicalODETraj_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → E} {y : ℝ → E} :
    IsClassicalODETraj G y ↔ ∀ τ : ℝ, 0 < τ → HasDerivAt y (G τ (y τ)) τ := by
  rfl

/-- Classical three-dimensional Lorenz vector field
$F_{\sigma,\rho,\beta}(x,y,z) = (\sigma(y-x), \rho x - y - xz, xy - \beta z)$
on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lorenzField (σ ρ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (v 1 - v 0), ρ * v 0 - v 1 - v 0 * v 2, v 0 * v 1 - β * v 2]

/-- Definitional unfolding of `lorenzField`. -/
theorem lorenzField_def (σ ρ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β v =
      WithLp.toLp 2 ![σ * (v 1 - v 0), ρ * v 0 - v 1 - v 0 * v 2, v 0 * v 1 - β * v 2] := by
  rfl

@[simp]
theorem lorenzField_apply_zero (σ ρ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β v 0 = σ * (v 1 - v 0) := by
  unfold lorenzField; rfl

@[simp]
theorem lorenzField_apply_one (σ ρ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β v 1 = ρ * v 0 - v 1 - v 0 * v 2 := by
  unfold lorenzField; rfl

@[simp]
theorem lorenzField_apply_two (σ ρ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β v 2 = v 0 * v 1 - β * v 2 := by
  unfold lorenzField; rfl

end

end Papers.arxiv_2512_22366
