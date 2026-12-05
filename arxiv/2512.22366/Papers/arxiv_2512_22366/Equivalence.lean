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

public import Papers.arxiv_2512_22366.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental Equivalence via Change of Variable (`arXiv:2512.22366v1`, Section 3)

Formalizes Section 3 (Definition 1, Example 1, Theorem 1, Corollary 1, Remark 1, and boundary
remarks) of El Ghazouani, Amir, Mohamed, and Elomari (`arXiv:2512.22366v1`) under standard Lean
axioms:

- **Definition 1 & Example 1**: Equivalence of `FractionalCalculus.HasWeightedConformableDerivAt`,
  `FractionalCalculus.weightedConformableDeriv`, and
  `FractionalCalculus.weightedConformableDerivOnIci` with the difference-quotient limit
  $\lim_{\varepsilon \to 0} \frac{f(t + \varepsilon\psi(t)) - f(t)}{\varepsilon}$ for $t > 0$
  and the right-hand limit at $t = 0$, integral representations
  $\phi_\alpha(t) = \int_0^t \psi_\alpha(s)^{-1}\,ds$, and specializations to the Khalil
  power-law, exponential, and Gamma-scaled weights.
- **Theorem 1, Corollary 1 & Remark 1**: On $(0, \infty)$, $\psi_\alpha$-differentiability of $f$
  at $a > 0$ is equivalent to classical differentiability of $g = f \circ \phi_\alpha^{-1}$ at
  $\tau_a = \phi_\alpha(a)$ and classical differentiability of $f$ at $a$, with
  $D_\psi^\alpha f(a) = g'(\tau_a) = f'(\phi_\alpha^{-1}(\tau_a)) (\phi_\alpha^{-1})'(\tau_a)
  = \psi_\alpha(a) f'(a)$.
  At the boundary $a = 0$, the right-hand limit equivalence holds while $f(t) = \sqrt{t}$ at
  $\alpha = 1/2$ provides a boundary counterexample.
- **Interior radical & Dirichlet-type quadratic examples**: For $x_0 > 0$,
  $h(x) = \sqrt{x - x_0}$ has neither a conformable nor a classical derivative at $x_0$; for
  $\overline{g}(x) = x^2 \mathbf{1}_\mathbb{Q}(x)$, $\overline{g}$ is classically differentiable
  at $0$ and nowhere else, and fails Definition 1 at $0$.

## Main declarations

- `hasWeightedConformableDerivAt_iff_tendsto_slope`, `weightedConformableDeriv_eq_limUnder_div`,
  `weightedConformableDerivOnIci_zero_eq_limUnder`: Definition 1 limit characterizations.
- `timeReparam_φ_eq_integral`, `example1_khalil_weightedConformableDeriv`,
  `example1_exp_eq_smul_deriv`, `example1_gamma_eq_smul_deriv`: integral identity and Example 1.
- `theorem1_iff_differentiable`, `theorem1_deriv_chain`, `theorem1_at_zero_right`,
  `theorem1_at_zero_counterexample`: Theorem 1 on $(0, \infty)$ and at $a = 0$.
- `corollary1_no_new_differentiable_on_Ioi`, `remark1_operational_relation`: Corollary 1 and
  Remark 1.
- `sqrt_shifted_not_differentiableAt`, `dirichletSq_hasDerivAt_zero`,
  `dirichletSq_no_conformable_at_zero`: boundary and singularity comparisons.

## Source correspondence

`Critical.tex` (`arXiv:2512.22366v1`, Section 3):
- Definition 1 (lines 110–120), Example 1 (lines 122–128).
- Theorem 1 (`\label{1}`, lines 132–156), Corollary 1 (lines 158–164), Remark 1 (`\label{rem1}`,
  lines 165–171).
- Boundary remarks (lines 195–200): $h(x) = \sqrt{x - x_0}$ and
  $\overline{g}(x) = x^2 \chi_\mathbb{Q}$.

## Formalization Notes

Theorem 1 (`Critical.tex`, lines 132–137) is stated for all $a \in [0, \infty)$; at $a = 0$ the
equivalence fails for $f(x) = \sqrt{x}$ at $\alpha = 1/2$, proved in
`theorem1_at_zero_counterexample`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2512_22366

open Filter FractionalCalculus MeasureTheory Set
open scoped Topology

public section

section Definition1AndExample1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivalence of `HasWeightedConformableDerivAt ψ f f' t` with the punctured difference-quotient
limit $\lim_{\varepsilon \to 0} \varepsilon^{-1} \cdot (f(t + \varepsilon\psi(t)) - f(t)) = f'$.
-/
theorem hasWeightedConformableDerivAt_iff_tendsto_slope (ψ : ℝ → ℝ) (f : ℝ → E) (f' : E)
    (t : ℝ) :
    HasWeightedConformableDerivAt ψ f f' t ↔
      Tendsto (fun ε : ℝ ↦ ε⁻¹ • (f (t + ε * ψ t) - f t))
        (nhdsWithin 0 {0}ᶜ) (nhds f') := by
  rw [hasWeightedConformableDerivAt_iff]

/-- Scalar specialization of Definition 1: `HasWeightedConformableDerivAt ψ f f' t` is equivalent
to $\lim_{\varepsilon \to 0} \frac{f(t + \varepsilon\psi(t)) - f(t)}{\varepsilon} = f'$. -/
theorem hasWeightedConformableDerivAt_real_iff_tendsto (ψ : ℝ → ℝ) (f : ℝ → ℝ) (f' t : ℝ) :
    HasWeightedConformableDerivAt ψ f f' t ↔
      Tendsto (fun ε : ℝ ↦ (f (t + ε * ψ t) - f t) / ε)
        (nhdsWithin 0 {0}ᶜ) (nhds f') := by
  rw [hasWeightedConformableDerivAt_iff_tendsto_slope]
  simp only [smul_eq_mul, inv_mul_eq_div]

/-- When `f` is weighted-conformably differentiable at `t`, `weightedConformableDeriv ψ f t`
equals the limit of $(f(t + \varepsilon\psi(t)) - f(t)) / \varepsilon$ as $\varepsilon \to 0$. -/
theorem weightedConformableDeriv_eq_limUnder_div {ψ : ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : ∃ L : ℝ, HasWeightedConformableDerivAt ψ f L t) :
    weightedConformableDeriv ψ f t =
      limUnder (nhdsWithin 0 {0}ᶜ) (fun ε : ℝ ↦ (f (t + ε * ψ t) - f t) / ε) := by
  rcases h with ⟨L, hL⟩
  have hlim : Tendsto (fun ε : ℝ ↦ (f (t + ε * ψ t) - f t) / ε)
      (nhdsWithin 0 {0}ᶜ) (nhds L) :=
    (hasWeightedConformableDerivAt_real_iff_tendsto ψ f L t).mp hL
  have : NeBot (nhdsWithin (0 : ℝ) {0}ᶜ) :=
    (nhdsWithin_Ioi_neBot le_rfl).mono (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')
  rw [hL.weightedConformableDeriv_eq, hlim.limUnder_eq]

/-- At $t = 0$, `weightedConformableDerivOnIci ψ f 0` equals the right-hand limit
$\lim_{t \to 0^+} D_\psi f(t)$. -/
theorem weightedConformableDerivOnIci_zero_eq_limUnder (ψ : ℝ → ℝ) (f : ℝ → E) :
    weightedConformableDerivOnIci ψ f 0 =
      limUnder (nhdsWithin 0 (Ioi 0)) (weightedConformableDeriv ψ f) := by
  rw [weightedConformableDerivOnIci_zero, weightedConformableDerivAtZero_apply]

/-- For $t > 0$, `weightedConformableDerivOnIci ψ f t` agrees with
`weightedConformableDeriv ψ f t`. -/
theorem weightedConformableDerivOnIci_of_pos (ψ : ℝ → ℝ) (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    weightedConformableDerivOnIci ψ f t = weightedConformableDeriv ψ f t :=
  weightedConformableDerivOnIci_of_ne_zero ψ f ht.ne'

/-- Integral representation $\phi(t) = \int_0^t \psi(s)^{-1}\,ds$ for any `TimeReparam` whose
coordinate $\phi$ is continuous on $[0, t]$ and whose reciprocal weight $\psi^{-1}$ is interval
integrable on $[0, t]$. -/
theorem timeReparam_φ_eq_integral (R : TimeReparam) {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn R.φ (Icc 0 t))
    (hint : IntervalIntegrable (fun s ↦ (R.ψ s)⁻¹) volume 0 t) :
    R.φ t = ∫ s in (0 : ℝ)..t, (R.ψ s)⁻¹ := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [R.φ_zero]
  · have hIcc0 : Icc 0 t ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, hpos, fun _ ⟨hx1, hx2⟩ ↦
        ⟨(mem_Ioi.mp hx2).le, (mem_Iio.mp hx1).le⟩⟩
    have hIcct : Icc 0 t ∈ nhdsWithin t (Iio t) :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hpos, fun _ ⟨hx1, hx2⟩ ↦
        ⟨(mem_Ioi.mp hx1).le, (mem_Iio.mp hx2).le⟩⟩
    have ha : Tendsto R.φ (𝓝[>] 0) (𝓝 (R.φ 0)) :=
      (hcont.continuousWithinAt (left_mem_Icc.mpr ht)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIcc0))
    have hb : Tendsto R.φ (𝓝[<] t) (𝓝 (R.φ t)) :=
      (hcont.continuousWithinAt (right_mem_Icc.mpr ht)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIcct))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpos
      (fun s hs ↦ R.hasDerivAt_φ hs.1) hint ha hb
    rw [hftc, R.φ_zero, sub_zero]

/-- Integral formula $\phi_\alpha(t) = \int_0^t s^{\alpha - 1}\,ds = t^\alpha / \alpha$ for the
Khalil reparametrization (`α > 0`, `t ≥ 0`). -/
theorem example1_khalil_φ_eq_integral {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    (khalilTimeReparam hα).φ t = ∫ s in (0 : ℝ)..t, ((khalilTimeReparam hα).ψ s)⁻¹ := by
  have hcont : ContinuousOn (khalilTimeReparam hα).φ (Icc 0 t) := by
    have heq : (khalilTimeReparam hα).φ = fun s ↦ s ^ α / α := funext (khalilTimeReparam_φ hα)
    rw [heq]
    exact ((Real.continuous_rpow_const hα.le).div_const α).continuousOn
  have hrpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint : IntervalIntegrable (fun s ↦ ((khalilTimeReparam hα).ψ s)⁻¹) volume 0 t := by
    refine ⟨hrpow_int.1.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc, ?_⟩
    · rw [khalilTimeReparam_ψ, ← Real.rpow_neg hs.1.le, neg_sub]
    · rw [Ioc_eq_empty ht.not_gt]
      exact integrableOn_empty
  exact timeReparam_φ_eq_integral (khalilTimeReparam hα) ht hcont hint

/-- Integral formula for the exponential time reparametrization (`α < 1`, `t ≥ 0`). -/
theorem example1_exp_φ_eq_integral {α t : ℝ} (hα : α < 1) (ht : 0 ≤ t) :
    (expTimeReparam hα).φ t = ∫ s in (0 : ℝ)..t, ((expTimeReparam hα).ψ s)⁻¹ := by
  have hcont : ContinuousOn (expTimeReparam hα).φ (Icc 0 t) := by
    have heq : (expTimeReparam hα).φ = fun s ↦ (Real.exp ((1 - α) * s) - 1) / (1 - α) :=
      funext (expTimeReparam_φ hα)
    rw [heq]
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).div_const (1 - α)).continuousOn
  have hint : IntervalIntegrable (fun s ↦ ((expTimeReparam hα).ψ s)⁻¹) volume 0 t := by
    have heq : (fun s ↦ ((expTimeReparam hα).ψ s)⁻¹) = fun s ↦ (Real.exp ((α - 1) * s))⁻¹ :=
      funext fun s ↦ by rw [expTimeReparam_ψ]
    rw [heq]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).inv₀
      fun _ ↦ (Real.exp_pos _).ne').intervalIntegrable 0 t
  exact timeReparam_φ_eq_integral (expTimeReparam hα) ht hcont hint

/-- Agreement of the weighted conformable derivative under `khalilTimeReparam hα` with the Khalil
conformable derivative `_root_.conformableDeriv α`. -/
theorem example1_khalil_weightedConformableDeriv {α : ℝ} (hα : 0 < α) (f : ℝ → E) (t : ℝ) :
    weightedConformableDeriv (khalilTimeReparam hα).ψ f t = conformableDeriv α f t := by
  have hψ : (khalilTimeReparam hα).ψ = fun s ↦ s ^ (1 - α) :=
    funext (khalilTimeReparam_ψ hα)
  rw [hψ, weightedConformableDeriv_khalil_eq]

/-- Operational form for the Khalil weight: $D_\psi^\alpha f(t) = t^{1-\alpha} \cdot f'(t)$. -/
theorem example1_khalil_eq_smul_deriv {α : ℝ} (hα : 0 < α) (f : ℝ → E) (t : ℝ) :
    weightedConformableDeriv (khalilTimeReparam hα).ψ f t = t ^ (1 - α) • deriv f t := by
  rw [weightedConformableDeriv_eq_smul_deriv, khalilTimeReparam_ψ]

/-- Operational form for the exponentially scaled weight:
$D_\psi^\alpha f(t) = e^{(\alpha-1)t} \cdot f'(t)$. -/
theorem example1_exp_eq_smul_deriv {α : ℝ} (hα : α < 1) (f : ℝ → E) (t : ℝ) :
    weightedConformableDeriv (expTimeReparam hα).ψ f t =
      Real.exp ((α - 1) * t) • deriv f t := by
  rw [weightedConformableDeriv_eq_smul_deriv, expTimeReparam_ψ]

/-- Operational form for the Gamma-scaled weight:
$D_\psi^\alpha f(t) = \frac{t^{1-\alpha}}{\Gamma(\alpha+1)} \cdot f'(t)$. -/
theorem example1_gamma_eq_smul_deriv {α : ℝ} (hα : 0 < α) (f : ℝ → E) (t : ℝ) :
    weightedConformableDeriv (gammaScaledTimeReparam hα).ψ f t =
      (t ^ (1 - α) / Real.Gamma (α + 1)) • deriv f t := by
  rw [weightedConformableDeriv_eq_smul_deriv, gammaScaledTimeReparam_ψ]

end Definition1AndExample1

section Theorem1AndCorollary1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On $(0, \infty)$, $\psi_\alpha$-differentiability of `f` at `a > 0` is equivalent to classical
differentiability of `f ∘ R.φInv` at `R.φ a`, which is also equivalent to classical
differentiability of `f` at `a`. -/
theorem theorem1_iff_differentiable (R : TimeReparam) (f : ℝ → E) {a : ℝ} (ha : 0 < a) :
    ((∃ L : E, HasWeightedConformableDerivAt R.ψ f L a) ↔
      DifferentiableAt ℝ (f ∘ R.φInv) (R.φ a)) ∧
    (DifferentiableAt ℝ (f ∘ R.φInv) (R.φ a) ↔ DifferentiableAt ℝ f a) := by
  have h1 : (∃ L : E, HasWeightedConformableDerivAt R.ψ f L a) ↔
      DifferentiableAt ℝ (f ∘ R.φInv) (R.φ a) := by
    constructor
    · rintro ⟨L, hL⟩
      exact ((R.hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv
        f L ha).mp hL).differentiableAt
    · intro hd
      exact ⟨_, (R.hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv
        f _ ha).mpr hd.hasDerivAt⟩
  have h2 : (∃ L : E, HasWeightedConformableDerivAt R.ψ f L a) ↔ DifferentiableAt ℝ f a := by
    have hψ : R.ψ a ≠ 0 := R.ψ_ne_zero ha
    constructor
    · rintro ⟨L, hL⟩
      exact ((hasWeightedConformableDerivAt_iff_hasDerivAt hψ).mp hL).differentiableAt
    · intro hd
      exact ⟨R.ψ a • deriv f a,
        (hasWeightedConformableDerivAt_smul_iff_hasDerivAt hψ).mpr hd.hasDerivAt⟩
  exact ⟨h1, h1.symm.trans h2⟩

/-- Four-way derivative chain on $(0, \infty)$:
$$D_\psi^\alpha f(a) = (f \circ \phi_\alpha^{-1})'(\phi_\alpha(a))
  = f'(\phi_\alpha^{-1}(\phi_\alpha(a))) \cdot (\phi_\alpha^{-1})'(\phi_\alpha(a))
  = \psi_\alpha(a) \cdot f'(a).$$ -/
theorem theorem1_deriv_chain (R : TimeReparam) (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    weightedConformableDeriv R.ψ f a = deriv (f ∘ R.φInv) (R.φ a) ∧
    deriv (f ∘ R.φInv) (R.φ a) = deriv f (R.φInv (R.φ a)) * deriv R.φInv (R.φ a) ∧
    deriv f (R.φInv (R.φ a)) * deriv R.φInv (R.φ a) = R.ψ a * deriv f a := by
  have heq1 : weightedConformableDeriv R.ψ f a = deriv (f ∘ R.φInv) (R.φ a) :=
    R.weightedConformableDeriv_eq_deriv_comp_inv f ha
  have hinv_deriv : deriv R.φInv (R.φ a) = R.ψ a := by
    have hd := (R.hasDerivAt_φInv (R.φ_pos ha)).deriv
    rwa [R.φInv_φ ha] at hd
  have heq3 : deriv f (R.φInv (R.φ a)) * deriv R.φInv (R.φ a) = R.ψ a * deriv f a := by
    rw [R.φInv_φ ha, hinv_deriv, mul_comm]
  have heq2 : deriv (f ∘ R.φInv) (R.φ a) =
      deriv f (R.φInv (R.φ a)) * deriv R.φInv (R.φ a) := by
    rw [← heq1, heq3, weightedConformableDeriv_eq_smul_deriv, smul_eq_mul]
  exact ⟨heq1, heq2, heq3⟩

private lemma tendsto_φ_nhdsWithin_Ioi (R : TimeReparam) :
    Tendsto R.φ (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨R.φInv ε, R.φInv_pos hε, fun {t} ht hdist ↦ ?_⟩
    have ht_lt : t < R.φInv ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht] at hdist
      exact hdist
    have hφ_pos : 0 < R.φ t := R.φ_pos ht
    have hφ_lt : R.φ t < ε := by
      calc
        R.φ t < R.φ (R.φInv ε) := R.strictMonoOn_φ_Ioi ht (R.φInv_pos hε) ht_lt
        _ = ε := R.φ_φInv hε
    rw [Real.dist_eq, sub_zero, abs_of_pos hφ_pos]
    exact hφ_lt
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact R.φ_pos ht

private lemma tendsto_φInv_nhdsWithin_Ioi (R : TimeReparam) :
    Tendsto R.φInv (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    refine ⟨R.φ δ, R.φ_pos hδ, fun {τ} hτ hdist ↦ ?_⟩
    have hτ_lt : τ < R.φ δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ] at hdist
      exact hdist
    have hinv_pos : 0 < R.φInv τ := R.φInv_pos hτ
    have hinv_lt : R.φInv τ < δ := by
      calc
        R.φInv τ < R.φInv (R.φ δ) := R.strictMonoOn_φInv_Ioi hτ (R.φ_pos hδ) hτ_lt
        _ = δ := R.φInv_φ hδ
    rw [Real.dist_eq, sub_zero, abs_of_pos hinv_pos]
    exact hinv_lt
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact R.φInv_pos hτ

/-- Right-hand limit correspondence at $t = 0$: $\lim_{t \to 0^+} D_\psi f(t) = L$ if and only if
$\lim_{\tau \to 0^+} (f \circ \phi_\alpha^{-1})'(\tau) = L$. -/
theorem theorem1_tendsto_zero_right (R : TimeReparam) (f : ℝ → E) (L : E) :
    Tendsto (weightedConformableDeriv R.ψ f) (nhdsWithin 0 (Ioi 0)) (nhds L) ↔
      Tendsto (deriv (f ∘ R.φInv)) (nhdsWithin 0 (Ioi 0)) (nhds L) := by
  constructor
  · intro htend
    have hcomp := htend.comp (tendsto_φInv_nhdsWithin_Ioi R)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    change weightedConformableDeriv R.ψ f (R.φInv τ) = deriv (f ∘ R.φInv) τ
    rw [R.weightedConformableDeriv_eq_deriv_comp_inv f (R.φInv_pos hτ), R.φ_φInv hτ]
  · intro htend
    have hcomp := htend.comp (tendsto_φ_nhdsWithin_Ioi R)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (R.weightedConformableDeriv_eq_deriv_comp_inv f ht).symm

/-- Boundary right-hand limit equivalence at $a = 0$: `HasWeightedConformableDerivAtZero R.ψ f L`
holds if and only if $f \circ \phi_\alpha^{-1}$ is differentiable on some $(0, b)$ and
$\lim_{\tau \to 0^+} (f \circ \phi_\alpha^{-1})'(\tau) = L$. -/
theorem theorem1_at_zero_right (R : TimeReparam) (f : ℝ → E) (L : E) :
    HasWeightedConformableDerivAtZero R.ψ f L ↔
      (∃ b > (0 : ℝ), DifferentiableOn ℝ (f ∘ R.φInv) (Ioo 0 b)) ∧
        Tendsto (deriv (f ∘ R.φInv)) (nhdsWithin 0 (Ioi 0)) (nhds L) := by
  rw [hasWeightedConformableDerivAtZero_iff, theorem1_tendsto_zero_right]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨a, ha, hdiff⟩
    refine ⟨R.φ a, R.φ_pos ha, fun τ hτ ↦ ?_⟩
    have ht_pos : 0 < R.φInv τ := R.φInv_pos hτ.1
    have ht_lt : R.φInv τ < a := by
      calc
        R.φInv τ < R.φInv (R.φ a) := R.strictMonoOn_φInv_Ioi hτ.1 (R.φ_pos ha) hτ.2
        _ = a := R.φInv_φ ha
    rcases hdiff (R.φInv τ) ⟨ht_pos, ht_lt⟩ with ⟨g', hg'⟩
    have hd : HasDerivAt (f ∘ R.φInv) g' τ := by
      have h' := (R.hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv f g' ht_pos).mp hg'
      rwa [R.φ_φInv hτ.1] at h'
    exact hd.differentiableAt.differentiableWithinAt
  · rintro ⟨b, hb, hdiff⟩
    refine ⟨R.φInv b, R.φInv_pos hb, fun t ht ↦ ?_⟩
    have hτ_pos : 0 < R.φ t := R.φ_pos ht.1
    have hτ_lt : R.φ t < b := by
      calc
        R.φ t < R.φ (R.φInv b) := R.strictMonoOn_φ_Ioi ht.1 (R.φInv_pos hb) ht.2
        _ = b := R.φ_φInv hb
    have hdat : DifferentiableAt ℝ (f ∘ R.φInv) (R.φ t) :=
      hdiff.differentiableAt (isOpen_Ioo.mem_nhds ⟨hτ_pos, hτ_lt⟩)
    exact ⟨_, (R.hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv
      f _ ht.1).mpr hdat.hasDerivAt⟩

/-- When $f \circ \phi_\alpha^{-1}$ is differentiable on $(0, b)$ for some $b > 0$,
`HasWeightedConformableDerivAtZero R.ψ f L` is equivalent to
$\lim_{\tau \to 0^+} (f \circ \phi_\alpha^{-1})'(\tau) = L$. -/
theorem theorem1_at_zero_right_of_differentiableOn (R : TimeReparam) (f : ℝ → E) (L : E)
    {b : ℝ} (hb : 0 < b) (hdiff : DifferentiableOn ℝ (f ∘ R.φInv) (Ioo 0 b)) :
    HasWeightedConformableDerivAtZero R.ψ f L ↔
      Tendsto (deriv (f ∘ R.φInv)) (nhdsWithin 0 (Ioi 0)) (nhds L) := by
  rw [theorem1_at_zero_right]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨b, hb, hdiff⟩, h⟩⟩

private lemma not_differentiableAt_abs_zero' : ¬DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro hd
  have hpos : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ioi 0) 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr_of_eventuallyEq ?_ abs_zero
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact abs_of_pos hx
  have hneg : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iio 0) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).neg).hasDerivWithinAt).congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    exact abs_of_neg hx
  have hd1 : deriv (abs : ℝ → ℝ) 0 = 1 :=
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (hpos.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have hd2 : deriv (abs : ℝ → ℝ) 0 = -1 :=
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
      (hneg.derivWithin (uniqueDiffWithinAt_Iio 0))
  linarith

/-- Boundary sharpness witness at $a = 0$: for $\alpha = 1/2$, `R = khalilTimeReparam hα`, and
$f(x) = \sqrt{x}$, the right-hand weighted conformable derivative at $0$ exists and equals $1/2$,
whereas $R.\psi(0) \cdot f'(0) = 0 \ne 1/2$ and $f \circ R.\phi^{-1}$ fails two-sided
differentiability at $0$. -/
theorem theorem1_at_zero_counterexample :
    let hα : (0 : ℝ) < 1 / 2 := by norm_num
    let R := khalilTimeReparam hα
    HasWeightedConformableDerivAtZero R.ψ Real.sqrt (1 / 2) ∧
      weightedConformableDerivAtZero R.ψ Real.sqrt = 1 / 2 ∧
      R.ψ 0 * deriv Real.sqrt 0 = 0 ∧
      R.ψ 0 * deriv Real.sqrt 0 ≠ 1 / 2 ∧
      ¬DifferentiableAt ℝ (Real.sqrt ∘ R.φInv) 0 := by
  intro hα R
  have hψ : R.ψ = fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ)) :=
    funext (khalilTimeReparam_ψ hα)
  have hsqrt := weightedConformableDerivAtZero_khalil_sqrt
  have h0 : R.ψ 0 * deriv Real.sqrt 0 = 0 := by
    rw [hψ]
    dsimp only
    have hpow : (0 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    rw [hpow, zero_mul]
  have hne : R.ψ 0 * deriv Real.sqrt 0 ≠ 1 / 2 := by
    rw [h0]
    norm_num
  have hcomp : Real.sqrt ∘ R.φInv = fun τ : ℝ ↦ (1 / 2 : ℝ) * |τ| := by
    ext τ
    simp only [Function.comp_apply, R, khalilTimeReparam_φInv]
    have hinv : (1 / 2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ) := by norm_num
    rw [hinv, Real.rpow_natCast, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hnotdiff : ¬DifferentiableAt ℝ (Real.sqrt ∘ R.φInv) 0 := by
    rw [hcomp]
    intro hd
    have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have h2 := hd.const_mul (2 : ℝ)
      have heq : (fun τ : ℝ ↦ (2 : ℝ) * ((1 / 2 : ℝ) * |τ|)) = abs := by
        ext τ
        ring
      rwa [heq] at h2
    exact not_differentiableAt_abs_zero' habs
  exact ⟨hψ ▸ hsqrt.1, hψ ▸ hsqrt.2, h0, hne, hnotdiff⟩

/-- Corollary 1: on $(0, \infty)$, $\psi_\alpha$-differentiability of `f` everywhere on
$(0, \infty)$ is equivalent to classical differentiability of `f` on $(0, \infty)$, which is
equivalent to classical differentiability of $f \circ \phi_\alpha^{-1}$ on $(0, \infty)$. -/
theorem corollary1_no_new_differentiable_on_Ioi (R : TimeReparam) (f : ℝ → E) :
    ((∀ t ∈ Ioi (0 : ℝ), ∃ L : E, HasWeightedConformableDerivAt R.ψ f L t) ↔
      DifferentiableOn ℝ f (Ioi 0)) ∧
    (DifferentiableOn ℝ f (Ioi 0) ↔ DifferentiableOn ℝ (f ∘ R.φInv) (Ioi 0)) := by
  have h1 : (∀ t ∈ Ioi (0 : ℝ), ∃ L : E, HasWeightedConformableDerivAt R.ψ f L t) ↔
      DifferentiableOn ℝ f (Ioi 0) := by
    constructor
    · intro h t ht
      have hdat := ((theorem1_iff_differentiable R f ht).1.trans
        (theorem1_iff_differentiable R f ht).2).mp (h t ht)
      exact hdat.differentiableWithinAt
    · intro hd t ht
      exact ((theorem1_iff_differentiable R f ht).1.trans
        (theorem1_iff_differentiable R f ht).2).mpr (hd.differentiableAt (isOpen_Ioi.mem_nhds ht))
  have h2 : DifferentiableOn ℝ f (Ioi 0) ↔ DifferentiableOn ℝ (f ∘ R.φInv) (Ioi 0) := by
    constructor
    · intro hf τ (hτ : 0 < τ)
      have hd := ((theorem1_iff_differentiable R f (R.φInv_pos hτ)).2).mpr
        (hf.differentiableAt (isOpen_Ioi.mem_nhds (R.φInv_pos hτ)))
      rw [R.φ_φInv hτ] at hd
      exact hd.differentiableWithinAt
    · intro hg t (ht : 0 < t)
      have hd := ((theorem1_iff_differentiable R f ht).2).mp
        (hg.differentiableAt (isOpen_Ioi.mem_nhds (R.φ_pos ht)))
      exact hd.differentiableWithinAt
  exact ⟨h1, h2⟩

/-- Operational relation (scalar): for every $t > 0$,
$D_\psi^\alpha f(t) = \psi_\alpha(t) f'(t)$. -/
theorem remark1_operational_relation (R : TimeReparam) (f : ℝ → ℝ) :
    ∀ t : ℝ, 0 < t → weightedConformableDeriv R.ψ f t = R.ψ t * deriv f t :=
  fun t _ ↦ by rw [weightedConformableDeriv_eq_smul_deriv, smul_eq_mul]

/-- Operational relation (normed-space): for every $t > 0$,
$D_\psi^\alpha f(t) = \psi_\alpha(t) \cdot f'(t)$. -/
theorem remark1_operational_relation_smul (R : TimeReparam) (f : ℝ → E) :
    ∀ t : ℝ, 0 < t → weightedConformableDeriv R.ψ f t = R.ψ t • deriv f t :=
  fun t _ ↦ weightedConformableDeriv_eq_smul_deriv R.ψ f t

/-- For any interior base point $x_0 > 0$, the translated radical $h(x) = \sqrt{x - x_0}$ has
right-hand conformable difference quotient diverging to $+\infty$ as $\varepsilon \to 0^+$, and
therefore fails both classical and Khalil conformable differentiability at $x_0$. -/
theorem sqrt_shifted_not_differentiableAt (α : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    let h : ℝ → ℝ := fun x ↦ Real.sqrt (x - x₀)
    Tendsto (fun ε : ℝ ↦ (h (x₀ + ε * x₀ ^ (1 - α)) - h x₀) / ε) (nhdsWithin 0 (Ioi 0)) atTop ∧
      ¬ DifferentiableAt ℝ h x₀ ∧
      ¬ ConformableDifferentiableAt α h x₀ := by
  intro h
  have hc_pos : 0 < x₀ ^ (1 - α) := Real.rpow_pos_of_pos hx₀ _
  have hsqrt_c : 0 < Real.sqrt (x₀ ^ (1 - α)) := Real.sqrt_pos.mpr hc_pos
  have hdiv : Tendsto (fun ε : ℝ ↦ (h (x₀ + ε * x₀ ^ (1 - α)) - h x₀) / ε)
      (nhdsWithin 0 (Ioi 0)) atTop := by
    have hsqrt0 : Tendsto (fun ε : ℝ ↦ Real.sqrt ε)
        (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun ε hε ↦ Real.sqrt_pos.mpr hε⟩
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have hinv : Tendsto (fun ε : ℝ ↦ (Real.sqrt ε)⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsqrt0
    have hmul := Tendsto.const_mul_atTop hsqrt_c hinv
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only [h]
    rw [add_sub_cancel_left, sub_self, Real.sqrt_zero, sub_zero,
      Real.sqrt_mul hε.le, mul_div_right_comm]
    have hsq : Real.sqrt ε / ε = (Real.sqrt ε)⁻¹ := by
      have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      calc Real.sqrt ε / ε = Real.sqrt ε / (Real.sqrt ε * Real.sqrt ε) := by
            rw [Real.mul_self_sqrt hε.le]
        _ = (Real.sqrt ε)⁻¹ := by field_simp [hne]
    rw [hsq, mul_comm]
  have hnotconf : ¬ ConformableDifferentiableAt α h x₀ := by
    rintro ⟨L, hL⟩
    have hL' : Tendsto (fun ε : ℝ ↦ (h (x₀ + ε * x₀ ^ (1 - α)) - h x₀) / ε)
        (nhdsWithin 0 (Ioi 0)) (nhds L) := by
      have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun ε hε ↦ (mem_Ioi.mp hε).ne'
      exact (hasConformableDerivAt_real_iff.mp hL).mono_left (nhdsWithin_mono 0 hsub)
    exact not_tendsto_atTop_of_tendsto_nhds hL' hdiv
  have hnotdiff : ¬ DifferentiableAt ℝ h x₀ := fun hd ↦
    hnotconf ((conformableDifferentiableAt_iff_differentiableAt hx₀).mpr hd)
  exact ⟨hdiv, hnotdiff, hnotconf⟩

/-- Dirichlet-weighted quadratic function $\overline{g}(x) = x^2 \mathbf{1}_\mathbb{Q}(x)$. -/
noncomputable def dirichletSq (x : ℝ) : ℝ :=
  (Set.range ((↑) : ℚ → ℝ)).indicator (fun y ↦ y ^ 2) x

/-- Definitional unfolding of `dirichletSq`. -/
theorem dirichletSq_def :
    dirichletSq = (Set.range ((↑) : ℚ → ℝ)).indicator (fun y ↦ y ^ 2) := by
  rfl

/-- Pointwise evaluation of `dirichletSq`. -/
@[simp]
theorem dirichletSq_apply (x : ℝ) :
    dirichletSq x = (Set.range ((↑) : ℚ → ℝ)).indicator (fun y ↦ y ^ 2) x := by
  rfl

/-- $\overline{g}(x) = x^2 \mathbf{1}_\mathbb{Q}(x)$ is classically differentiable at $0$ with
derivative $0$, is classically non-differentiable at every $x \ne 0$, and has no conformable
derivative at $0$ under Definition 1. -/
theorem dirichletSq_properties (α : ℝ) :
    HasDerivAt dirichletSq 0 0 ∧
      (∀ x : ℝ, x ≠ 0 → ¬ DifferentiableAt ℝ dirichletSq x) ∧
      (∀ t : ℝ, 0 < t → ¬ ∃ g' : ℝ,
        HasWeightedConformableDerivAt (fun s : ℝ ↦ s ^ (1 - α)) dirichletSq g' t) ∧
      ¬ ∃ L : ℝ, HasWeightedConformableDerivAtZero (fun s : ℝ ↦ s ^ (1 - α)) dirichletSq L := by
  have h0_mem : (0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨0, Rat.cast_zero⟩
  have hd0 : dirichletSq 0 = 0 := by
    rw [dirichletSq_apply, Set.indicator_of_mem h0_mem]
    norm_num
  have h0 : HasDerivAt dirichletSq 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hc) fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    rw [hd0, sub_zero, smul_zero, sub_zero, dirichletSq_apply, Real.norm_eq_abs,
      Real.norm_eq_abs, sub_zero]
    by_cases hq : x ∈ Set.range ((↑) : ℚ → ℝ)
    · rw [Set.indicator_of_mem hq, abs_pow, sq]
      exact mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)
    · rw [Set.indicator_of_notMem hq, abs_zero]
      exact mul_nonneg hc.le (abs_nonneg x)
  have hne : ∀ x : ℝ, x ≠ 0 → ¬ DifferentiableAt ℝ dirichletSq x := by
    intro x hx hd
    have hcont : ContinuousAt dirichletSq x := hd.continuousAt
    by_cases hq : x ∈ Set.range ((↑) : ℚ → ℝ)
    · have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have hopen : IsOpen {y : ℝ | x ^ 2 / 2 < y} := isOpen_lt continuous_const continuous_id
      have hmem : dirichletSq x ∈ {y : ℝ | x ^ 2 / 2 < y} := by
        rw [mem_ofPred_eq, dirichletSq_apply, Set.indicator_of_mem hq]
        linarith
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (hopen.mem_nhds hmem))
      obtain ⟨n, hn⟩ := exists_nat_gt δ⁻¹
      let m : ℕ := n + 1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      let y : ℝ := x + 1 / ((m : ℝ) * Real.sqrt 2)
      have hstep_pos : 0 < 1 / ((m : ℝ) * Real.sqrt 2) := by positivity
      have hy_mem : y ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hstep_pos,
          div_lt_iff₀ (by positivity)]
        have h1 : (1 : ℝ) < Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
        have hm_gt : δ⁻¹ < (m : ℝ) := by
          have : (n : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self n
          linarith
        have h1_lt : (1 : ℝ) < δ * (m : ℝ) := by
          have := (inv_lt_iff_one_lt_mul₀' hδ).mp hm_gt
          linarith
        nlinarith
      have hy_not_q : y ∉ Set.range ((↑) : ℚ → ℝ) := by
        rintro ⟨q, hq_eq⟩
        rcases hq with ⟨q₀, rfl⟩
        have hdiff : ((q : ℝ) - (q₀ : ℝ)) = 1 / ((m : ℝ) * Real.sqrt 2) := by
          dsimp only [y] at hq_eq
          linarith
        have hq_ne : q - q₀ ≠ 0 := by
          intro hzero
          have hzero' : ((q : ℝ) - (q₀ : ℝ)) = 0 := by exact_mod_cast hzero
          linarith
        let r : ℚ := 1 / ((m : ℚ) * (q - q₀))
        have hr_eq : (r : ℝ) = Real.sqrt 2 := by
          have hq_ne' : ((q : ℝ) - (q₀ : ℝ)) ≠ 0 := by exact_mod_cast hq_ne
          have hmul : ((q : ℝ) - (q₀ : ℝ)) * ((m : ℝ) * Real.sqrt 2) = 1 :=
            (eq_div_iff (by positivity)).mp hdiff
          push_cast [r]
          field_simp [hm_pos.ne', hq_ne']
          linarith
        have hden_ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
        have hnum_eq : (r.num : ℝ) = (r.den : ℝ) * Real.sqrt 2 := by
          have hdiv : (r.num : ℝ) / (r.den : ℝ) = Real.sqrt 2 := by
            rw [← Rat.cast_def, hr_eq]
          exact ((div_eq_iff hden_ne).mp hdiv).trans (mul_comm _ _)
        have hsq_int : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
          have hsq_real : ((r.num ^ 2 : ℤ) : ℝ) = ((2 * (r.den : ℤ) ^ 2 : ℤ) : ℝ) := by
            push_cast
            calc (r.num : ℝ) ^ 2 = ((r.den : ℝ) * Real.sqrt 2) ^ 2 := by rw [hnum_eq]
              _ = (r.den : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 := by ring
              _ = (r.den : ℝ) ^ 2 * 2 := by rw [Real.sq_sqrt zero_le_two]
              _ = 2 * (r.den : ℝ) ^ 2 := by ring
          exact_mod_cast hsq_real
        have hsq_nat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
          have habs : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * r.den ^ 2 : ℕ) : ℤ) := by
            push_cast
            rw [sq_abs]
            exact hsq_int
          exact_mod_cast habs
        have hdvd1 : 2 ∣ r.num.natAbs :=
          Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨r.den ^ 2, hsq_nat⟩
        rcases hdvd1 with ⟨k, hk⟩
        have hsq_nat2 : r.den ^ 2 = 2 * k ^ 2 := by
          have h4 : 2 * (2 * k ^ 2) = 2 * r.den ^ 2 := by
            calc 2 * (2 * k ^ 2) = (2 * k) ^ 2 := by ring
              _ = r.num.natAbs ^ 2 := by rw [← hk]
              _ = 2 * r.den ^ 2 := hsq_nat
          linarith
        have hdvd2 : 2 ∣ r.den :=
          Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hsq_nat2⟩
        have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
        have hdvd_one : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd ⟨k, hk⟩ hdvd2
        norm_num at hdvd_one
      have hy_val := hball hy_mem
      rw [mem_preimage, mem_ofPred_eq, dirichletSq_apply,
        Set.indicator_of_notMem hy_not_q] at hy_val
      linarith
    · have hxsq : 0 < (x / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hx two_ne_zero)
      have hopen : IsOpen {y : ℝ | y < (x / 2) ^ 2} := isOpen_lt continuous_id continuous_const
      have hmem : dirichletSq x ∈ {y : ℝ | y < (x / 2) ^ 2} := by
        rw [mem_ofPred_eq, dirichletSq_apply, Set.indicator_of_notMem hq]
        exact hxsq
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (hopen.mem_nhds hmem))
      let ε := min δ (|x| / 2)
      have hε : 0 < ε := lt_min hδ (half_pos (abs_pos.mpr hx))
      obtain ⟨q, hq_lt⟩ := exists_rat_btwn (by linarith : x < x + ε)
      have hq_mem : (q : ℝ) ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq_lt.1)]
        exact (sub_lt_iff_lt_add'.mpr hq_lt.2).trans_le (min_le_left _ _)
      have hq_val := hball hq_mem
      have hq_range : (q : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨q, rfl⟩
      rw [mem_preimage, mem_ofPred_eq, dirichletSq_apply,
        Set.indicator_of_mem hq_range] at hq_val
      have hq_abs : |x| / 2 < |(q : ℝ)| := by
        have hdiff : |(q : ℝ) - x| < |x| / 2 := by
          rw [abs_of_pos (sub_pos.mpr hq_lt.1)]
          exact (sub_lt_iff_lt_add'.mpr hq_lt.2).trans_le (min_le_right _ _)
        have htri := abs_sub_abs_le_abs_sub x (q : ℝ)
        rw [abs_sub_comm] at htri
        linarith
      have hsq_lt : (x / 2) ^ 2 < (q : ℝ) ^ 2 := by
        have hsq1 : (x / 2) ^ 2 = (|x| / 2) ^ 2 := by rw [div_pow, div_pow, sq_abs]
        have hsq2 : (q : ℝ) ^ 2 = |(q : ℝ)| ^ 2 := (sq_abs (q : ℝ)).symm
        rw [hsq1, hsq2]
        exact pow_lt_pow_left₀ hq_abs (half_pos (abs_pos.mpr hx)).le two_ne_zero
      linarith
  have hpos : ∀ t : ℝ, 0 < t → ¬ ∃ g' : ℝ,
      HasWeightedConformableDerivAt (fun s : ℝ ↦ s ^ (1 - α)) dirichletSq g' t := by
    intro t ht ⟨g', hg'⟩
    have hψ : (fun s : ℝ ↦ s ^ (1 - α)) t ≠ 0 := (Real.rpow_pos_of_pos ht (1 - α)).ne'
    exact hne t ht.ne'
      ((hasWeightedConformableDerivAt_iff_hasDerivAt
        (ψ := fun s : ℝ ↦ s ^ (1 - α)) hψ).mp hg').differentiableAt
  have hzero : ¬ ∃ L : ℝ,
      HasWeightedConformableDerivAtZero (fun s : ℝ ↦ s ^ (1 - α)) dirichletSq L := by
    rintro ⟨L, hL⟩
    rw [hasWeightedConformableDerivAtZero_iff] at hL
    rcases hL with ⟨⟨a, ha, hdiff⟩, _⟩
    exact hpos (a / 2) (half_pos ha) (hdiff (a / 2) ⟨half_pos ha, half_lt_self ha⟩)
  exact ⟨h0, hne, hpos, hzero⟩

end Theorem1AndCorollary1

end

end Papers.arxiv_2512_22366
