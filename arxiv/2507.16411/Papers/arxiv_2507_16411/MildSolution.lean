module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.HeatSemigroup

import PaperLib.Analysis.HeisenbergHeat.WeightedPicard
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Duhamel Integral Operator, Mild Solutions, and Volterra Uniqueness

Formalizes the memory integral operator, generalized and pure-power Duhamel integral operators
$\Phi_{fg}$ and $\Phi$, mild solution and mild supersolution predicates, $C_0([0, T])$ continuity,
pointwise monotonicity / nonnegativity, closed-ball norm and Lipschitz contraction bounds, and
Volterra uniqueness for the mixed local–nonlocal semilinear heat equation on the Heisenberg group
(`arXiv:2507.16411`, Sections 1 and 2.3).

## Main declarations

* `Papers.arxiv_2507_16411.memoryTerm`,
  `Papers.arxiv_2507_16411.memoryTerm_eq_gamma_smul_riemannLiouvilleIntegral`,
  `Papers.arxiv_2507_16411.memoryTerm_apply_eq_gamma_mul_riemannLiouvilleIntegral`,
  `Papers.arxiv_2507_16411.duhamelOperator`,
  `Papers.arxiv_2507_16411.powerDuhamelOperator`,
  `Papers.arxiv_2507_16411.IsGeneralMildSolutionOn`,
  `Papers.arxiv_2507_16411.IsMildSolutionOn`,
  `Papers.arxiv_2507_16411.IsGlobalMildSolution`,
  `Papers.arxiv_2507_16411.IsMildSupersolutionOn`,
  `Papers.arxiv_2507_16411.duhamelOperator_apply`,
  `Papers.arxiv_2507_16411.duhamelOperator_mono`,
  `Papers.arxiv_2507_16411.duhamelOperator_nonneg`,
  `Papers.arxiv_2507_16411.continuousOn_duhamelOperator`,
  `Papers.arxiv_2507_16411.norm_duhamelOperator_le`,
  `Papers.arxiv_2507_16411.norm_duhamelOperator_sub_le`,
  `Papers.arxiv_2507_16411.eq_on_of_isGeneralMildSolutionOn`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Definition 1.1 (`\label{IE}`, lines 181–188): `IsMildSolutionOn`, `IsGlobalMildSolution`,
  `memoryTerm_eq_gamma_smul_riemannLiouvilleIntegral`,
  `memoryTerm_apply_eq_gamma_mul_riemannLiouvilleIntegral`.
* Section 2.3 (`\eqref{lambdafg}`, lines 375–397): `duhamelOperator`, `IsMildSupersolutionOn`.
* Theorem 1.2 & Section 3 Step 2 (uniqueness): `eq_on_of_isGeneralMildSolutionOn`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

/-! ### Duhamel Integral Operator and Mild Solutions (Definition 1.1, Section 2.3) -/

section MildSolutions

variable {n : ℕ}

/-- Pointwise evaluation of the memory integral
$s \mapsto \int_0^s (s - \tau)^{-\gamma} f(u(\tau, \eta))\,d\tau$ in $C_0(\mathbf{H}_n, \mathbb{R})$
for a continuous path $u : \mathbb{R} \to C_0(\mathbf{H}_n, \mathbb{R})$ and a power-Lipschitz
nonlinearity $f$ with $f(0) = 0$. -/
noncomputable def memoryTerm {c₁ p₁ : ℝ} {f : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f)
    (hp₁ : 1 < p₁) (hf₀ : f 0 = 0) (γ : ℝ)
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) (s : ℝ) : C₀(HeisenbergGroupN n, ℝ) :=
  ∫ τ in (0 : ℝ)..s, ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)

/-- Definitional unfolding of `memoryTerm`. -/
theorem memoryTerm_def {c₁ p₁ : ℝ} {f : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f)
    (hp₁ : 1 < p₁) (hf₀ : f 0 = 0) (γ : ℝ)
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) (s : ℝ) :
    memoryTerm hf hp₁ hf₀ γ u s =
      ∫ τ in (0 : ℝ)..s, ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) := by
  unfold memoryTerm; rfl

/-- Generalized Duhamel integral operator $\Phi_{fg}(u)(t)$ on $C_0(\mathbf{H}_n, \mathbb{R})$
(`FK22072025.tex`, Section 2.3, `\eqref{lambdafg}`). -/
noncomputable def duhamelOperator (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) (t : ℝ) : C₀(HeisenbergGroupN n, ℝ) :=
  heisenbergHeatSemigroupZeroAtInfty n hn t u₀ +
    (∫ s in (0 : ℝ)..t,
      heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s)) +
    (∫ s in (0 : ℝ)..t,
      heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s)))

/-- Definitional unfolding of `duhamelOperator`. -/
theorem duhamelOperator_def (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) (t : ℝ) :
    duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ u t =
      heisenbergHeatSemigroupZeroAtInfty n hn t u₀ +
        (∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s)) +
        (∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
            (hg.compZeroAtInfty hp₂ hg₀ (u s))) := by
  unfold duhamelOperator; rfl

/-- Pure power Duhamel operator $\Phi(u)(t)$ corresponding to $f(u) = |u|^{p_1 - 1} u$ and
$g(u) = |u|^{p_2 - 1} u$ (`FK22072025.tex`, `\eqref{IE}` and `\eqref{estiH}`). -/
noncomputable def powerDuhamelOperator (hn : 1 ≤ n) {p₁ p₂ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (γ : ℝ)
    (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) (t : ℝ) : C₀(HeisenbergGroupN n, ℝ) :=
  duhamelOperator hn (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
    (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ u₀ u t

/-- Definitional unfolding of `powerDuhamelOperator`. -/
theorem powerDuhamelOperator_def (hn : 1 ≤ n) {p₁ p₂ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (γ : ℝ)
    (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) (t : ℝ) :
    powerDuhamelOperator hn hp₁ hp₂ γ u₀ u t =
      duhamelOperator hn (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
        (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ u₀ u t := by
  unfold powerDuhamelOperator; rfl

/-- Generalized mild solution on $[0, T]$ with nonlinearities $f, g$ (`FK22072025.tex`,
Definition 1.1 `\label{IE}` and Section 2.3 `\eqref{lambdafg}`). -/
@[expose] def IsGeneralMildSolutionOn (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) (T : ℝ)
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, u t = duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ u t

/-- **Definition 1.1**: Mild solution $u \in C([0, T], C_0(\mathbf{H}_n))$ of
problem `\eqref{1}` on $[0, T]$ (`FK22072025.tex`, lines 181–188). -/
@[expose] def IsMildSolutionOn (hn : 1 ≤ n) {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) (T : ℝ)
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) : Prop :=
  IsGeneralMildSolutionOn hn (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
    (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ u₀ T u

/-- Global-in-time mild solution $u \in C([0, \infty), C_0(\mathbf{H}_n))$ of problem `\eqref{1}`
(`FK22072025.tex`, Definition 1.1, lines 187–188). -/
@[expose] def IsGlobalMildSolution (hn : 1 ≤ n) {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) : Prop :=
  ContinuousOn u (Ici 0) ∧ ∀ T > 0, IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u

/-- Mild supersolution $v \in C([0, T], C_0(\mathbf{H}_n))$ satisfying $v(t) \ge \Phi_{fg}(v)(t)$
pointwise for all $t \in [0, T]$ (`FK22072025.tex`, Section 2.3, line 377). -/
@[expose] def IsMildSupersolutionOn (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) (T : ℝ)
    (v : ℝ → C₀(HeisenbergGroupN n, ℝ)) : Prop :=
  ContinuousOn v (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ v t η ≤ v t η

/-- Pointwise evaluation of `memoryTerm` at $\eta \in \mathbf{H}_n$ when the integrand is interval
integrable on $[0, s]$. -/
theorem memoryTerm_apply {c₁ p₁ : ℝ} {f : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f)
    (hp₁ : 1 < p₁) (hf₀ : f 0 = 0) (γ : ℝ)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} {s : ℝ}
    (hint : IntervalIntegrable
      (fun τ : ℝ ↦ ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)) volume 0 s)
    (η : HeisenbergGroupN n) :
    memoryTerm hf hp₁ hf₀ γ u s η = ∫ τ in (0 : ℝ)..s, (s - τ) ^ (-γ) * f (u τ η) := by
  rw [memoryTerm_def, zeroAtInfty_intervalIntegral_apply hint]
  rfl

/-- For $\gamma < 1$ and $0 \le s$, `memoryTerm` equals
$\Gamma(1 - \gamma) \cdot I_{0\mid s}^{1 - \gamma}(f \circ u)(s)$ using canonical
`MeasureTheory.riemannLiouvilleIntegral` (`FK22072025.tex`, Definition 2.5 `\label{I1}`,
`\eqref{IE}`, `\eqref{lambdafg}`). -/
theorem memoryTerm_eq_gamma_smul_riemannLiouvilleIntegral {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    {γ : ℝ} (hγ : γ < 1) (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) {s : ℝ} (hs : 0 ≤ s) :
    memoryTerm hf hp₁ hf₀ γ u s =
      Real.Gamma (1 - γ) • MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0
        (fun τ ↦ hf.compZeroAtInfty hp₁ hf₀ (u τ)) s := by
  rw [memoryTerm_def, gamma_smul_riemannLiouvilleIntegral hγ _ hs]

/-- Pointwise scalar identity linking `memoryTerm` to canonical
`MeasureTheory.riemannLiouvilleIntegral` for $\gamma < 1$ and $0 \le s$ (`FK22072025.tex`,
Definition 2.5 `\label{I1}`, `\eqref{IE}`). -/
theorem memoryTerm_apply_eq_gamma_mul_riemannLiouvilleIntegral {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    {γ : ℝ} (hγ : γ < 1) {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} {s : ℝ} (hs : 0 ≤ s)
    (hint : IntervalIntegrable
      (fun τ : ℝ ↦ ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)) volume 0 s)
    (η : HeisenbergGroupN n) :
    memoryTerm hf hp₁ hf₀ γ u s η =
      Real.Gamma (1 - γ) * MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0
        (fun τ ↦ f (u τ η)) s := by
  rw [memoryTerm_apply hf hp₁ hf₀ γ hint η, gamma_mul_riemannLiouvilleIntegral hγ _ hs]

private lemma continuous_compZeroAtInfty {c p : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf₀ : f 0 = 0) :
    Continuous (hf.compZeroAtInfty (X := HeisenbergGroupN n) hp hf₀) := by
  rw [Metric.continuous_iff]; intro v₀ ε hε
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hc1 : 0 < c + 1 := by linarith [hf.1]
  let M : ℝ := 2 * (c + 1) * (‖v₀‖ + 1) ^ (p - 1)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hnv : ‖v‖ ≤ ‖v₀‖ + 1 := by
    have htri := norm_add_le v₀ (v - v₀); rw [add_sub_cancel] at htri
    linarith [lt_of_lt_of_le hv (min_le_left _ _)]
  calc ‖hf.compZeroAtInfty hp hf₀ v - hf.compZeroAtInfty hp hf₀ v₀‖
      ≤ c * ‖v - v₀‖ * (‖v‖ ^ (p - 1) + ‖v₀‖ ^ (p - 1)) :=
        hf.norm_compZeroAtInfty_sub_le hp hf₀ v v₀
    _ ≤ (c + 1) * ‖v - v₀‖ * (2 * (‖v₀‖ + 1) ^ (p - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          (by linarith [Real.rpow_le_rpow (norm_nonneg v) hnv hp1,
            Real.rpow_le_rpow (norm_nonneg v₀) (by linarith : ‖v₀‖ ≤ ‖v₀‖ + 1) hp1])
          (by positivity) (mul_nonneg hc1.le (norm_nonneg _))
    _ = M * ‖v - v₀‖ := by dsimp [M]; ring
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hv (min_le_right _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma intervalIntegrable_sub_rpow_const {γ a b C : ℝ} (hγ : γ < 1) (hab : a ≤ b) :
    IntervalIntegrable (fun τ : ℝ ↦ (b - τ) ^ (-γ) * C) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · let L : ℝ := b - a
    have hL : 0 < L := sub_pos.mpr hlt
    have h0 : IntegrableOn (fun r : ℝ ↦ (L - r) ^ (-γ) * r ^ (-(0 : ℝ))) (Ioo 0 L) :=
      integrableOn_Ioo_sub_rpow_mul_rpow (a := γ) (b := 0) (t := L) hγ zero_lt_one hL
    have h0' : IntegrableOn (fun r : ℝ ↦ (L - r) ^ (-γ) * C) (Ioo 0 L) :=
      (h0.congr_fun (fun r _ ↦ by simp [Real.rpow_zero]) measurableSet_Ioo).mul_const C
    have h1 : IntervalIntegrable (fun τ : ℝ ↦ (L - (τ - a)) ^ (-γ) * C) volume (0 + a) (L + a) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr h0').comp_sub_right a
    simpa [L, sub_sub_eq_add_sub, add_sub_cancel] using h1

private lemma intervalIntegral_sub_rpow_const {γ a b C : ℝ} (hγ : γ < 1) (hab : a ≤ b) :
    ∫ τ in a..b, (b - τ) ^ (-γ) * C = C * ((b - a) ^ (1 - γ) / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rcases hab.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow h1γ.ne']
  · let L : ℝ := b - a
    have hL : 0 < L := sub_pos.mpr hlt
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun r : ℝ ↦ (L - r) ^ (-γ) * C) a (a := a) (b := b)
    simp only [sub_self] at hcomp
    have heq : ∫ τ in a..b, (b - τ) ^ (-γ) * C = ∫ r in (0 : ℝ)..L, (L - r) ^ (-γ) * C := by
      rw [← hcomp]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp [L]; rw [show b - a - (τ - a) = b - τ by ring]
    rw [heq, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-γ)) L,
      sub_self, sub_zero, integral_rpow (Or.inl (by linarith : -1 < -γ)),
      Real.zero_rpow (by linarith : -γ + 1 ≠ 0), sub_zero]
    have h1γ_eq : -γ + 1 = 1 - γ := by ring
    rw [h1γ_eq]; dsimp [L]; ring

/-- Interval integrability of $\tau \mapsto (s - \tau)^{-\gamma} \cdot (f \circ u(\tau))$ on
$[0, s]$ for $0 \le s \le T$, $\gamma < 1$, and $u$ continuous on $[0, T]$. -/
theorem intervalIntegrable_memory_integrand {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    {γ T s : ℝ} (hγ : γ < 1) (hs₀ : 0 ≤ s) (hsT : s ≤ T)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : ContinuousOn u (Icc 0 T)) :
    IntervalIntegrable
      (fun τ : ℝ ↦ ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)) volume 0 s := by
  rcases hs₀.eq_or_lt with rfl | hs_pos
  · exact IntervalIntegrable.refl
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs₀]
    have hcomp_cont : ContinuousOn (fun τ ↦ hf.compZeroAtInfty hp₁ hf₀ (u τ)) (Icc 0 s) :=
      (continuous_compZeroAtInfty hf hp₁ hf₀).comp_continuousOn (hu.mono (Icc_subset_Icc_right hsT))
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_cont
    have haesm : AEStronglyMeasurable
        (fun τ : ℝ ↦ ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ))
        (volume.restrict (Ioo 0 s)) := by
      have hsc : ContinuousOn (fun τ : ℝ ↦ (s - τ) ^ (-γ)) (Ioo 0 s) :=
        (continuous_const.sub continuous_id).continuousOn.rpow_const fun _ hτ ↦
          Or.inl (sub_pos.mpr hτ.2).ne'
      exact (hsc.smul (hcomp_cont.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
    have hint_dom : IntegrableOn (fun τ : ℝ ↦ (s - τ) ^ (-γ) * M₀) (Ioo 0 s) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs₀).mp
        (intervalIntegrable_sub_rpow_const hγ hs₀)
    refine hint_dom.mono' haesm (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)]
    exact mul_le_mul_of_nonneg_left (hM₀ τ (Ioo_subset_Icc_self hτ))
      (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)

/-- Pointwise $C_0$ norm bound
$\|\text{memoryTerm } u (s)\|_{C_0} \le c_1 \frac{s^{1 - \gamma}}{1 - \gamma} M^{p_1}$ for
$0 \le s \le T$, $\gamma < 1$, and $\|u(\tau)\|_{C_0} \le M$ on $[0, T]$. -/
theorem norm_memoryTerm_le {c₁ p₁ : ℝ} {f : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f)
    (hp₁ : 1 < p₁) (hf₀ : f 0 = 0) {γ T s M : ℝ} (hγ : γ < 1) (hs₀ : 0 ≤ s) (hsT : s ≤ T)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hub : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M) :
    ‖memoryTerm hf hp₁ hf₀ γ u s‖ ≤ c₁ * (s ^ (1 - γ) / (1 - γ)) * M ^ p₁ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rcases hs₀.eq_or_lt with rfl | _
  · simp [memoryTerm_def, Real.zero_rpow h1γ.ne']
  · rw [memoryTerm_def]
    have hdom : ∀ τ ∈ Ioc 0 s,
        ‖((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)‖ ≤
          (s - τ) ^ (-γ) * (c₁ * M ^ p₁) := by
      intro τ hτ
      have hτ_mem : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans hsT⟩
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
      exact (hf.norm_compZeroAtInfty_le hp₁ hf₀ (u τ)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hub τ hτ_mem) (zero_lt_one.trans hp₁).le) hf.1)
    calc ‖∫ τ in (0 : ℝ)..s, ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)‖
        ≤ ∫ τ in (0 : ℝ)..s, (s - τ) ^ (-γ) * (c₁ * M ^ p₁) :=
          intervalIntegral.norm_integral_le_of_norm_le hs₀ (Eventually.of_forall hdom)
            (intervalIntegrable_sub_rpow_const hγ hs₀)
      _ = (c₁ * M ^ p₁) * ((s - 0) ^ (1 - γ) / (1 - γ)) :=
          intervalIntegral_sub_rpow_const hγ hs₀
      _ = c₁ * (s ^ (1 - γ) / (1 - γ)) * M ^ p₁ := by rw [sub_zero]; ring

/-- Difference norm bound for `memoryTerm` on $[0, T]$ for $u, v \in C([0, T], C_0)$ bounded by
$M$. -/
theorem norm_memoryTerm_sub_le {c₁ p₁ : ℝ} {f : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f)
    (hp₁ : 1 < p₁) (hf₀ : f 0 = 0) {γ T s M R : ℝ} (hγ : γ < 1) (hs₀ : 0 ≤ s) (hsT : s ≤ T)
    (hR : 0 ≤ R) {u v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hub : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M) (hvb : ∀ τ ∈ Icc 0 T, ‖v τ‖ ≤ M)
    (huv : ∀ τ ∈ Icc 0 T, ‖u τ - v τ‖ ≤ R) :
    ‖memoryTerm hf hp₁ hf₀ γ u s - memoryTerm hf hp₁ hf₀ γ v s‖ ≤
      2 * c₁ * (s ^ (1 - γ) / (1 - γ)) * M ^ (p₁ - 1) * R := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hp1 : 0 ≤ p₁ - 1 := sub_nonneg.mpr hp₁.le
  rcases hs₀.eq_or_lt with rfl | _
  · simp [memoryTerm_def, Real.zero_rpow h1γ.ne']
  · rw [memoryTerm_def, memoryTerm_def, ← intervalIntegral.integral_sub
      (intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs₀ hsT hu)
      (intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs₀ hsT hv)]
    have hdom : ∀ τ ∈ Ioc 0 s,
        ‖((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
          ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (v τ)‖ ≤
          (s - τ) ^ (-γ) * (2 * c₁ * M ^ (p₁ - 1) * R) := by
      intro τ hτ
      have hτ_mem : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans hsT⟩
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
      calc ‖hf.compZeroAtInfty hp₁ hf₀ (u τ) - hf.compZeroAtInfty hp₁ hf₀ (v τ)‖
          ≤ c₁ * ‖u τ - v τ‖ * (‖u τ‖ ^ (p₁ - 1) + ‖v τ‖ ^ (p₁ - 1)) :=
            hf.norm_compZeroAtInfty_sub_le hp₁ hf₀ (u τ) (v τ)
        _ ≤ c₁ * R * (M ^ (p₁ - 1) + M ^ (p₁ - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (huv τ hτ_mem) hf.1)
              (add_le_add (Real.rpow_le_rpow (norm_nonneg _) (hub τ hτ_mem) hp1)
                (Real.rpow_le_rpow (norm_nonneg _) (hvb τ hτ_mem) hp1))
              (by positivity) (mul_nonneg hf.1 hR)
        _ = 2 * c₁ * M ^ (p₁ - 1) * R := by ring
    calc ‖∫ τ in (0 : ℝ)..s, (((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
          ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (v τ))‖
        ≤ ∫ τ in (0 : ℝ)..s, (s - τ) ^ (-γ) * (2 * c₁ * M ^ (p₁ - 1) * R) :=
          intervalIntegral.norm_integral_le_of_norm_le hs₀ (Eventually.of_forall hdom)
            (intervalIntegrable_sub_rpow_const hγ hs₀)
      _ = (2 * c₁ * M ^ (p₁ - 1) * R) * ((s - 0) ^ (1 - γ) / (1 - γ)) :=
          intervalIntegral_sub_rpow_const hγ hs₀
      _ = 2 * c₁ * (s ^ (1 - γ) / (1 - γ)) * M ^ (p₁ - 1) * R := by rw [sub_zero]; ring

/-- Continuity of $s \mapsto \text{memoryTerm } u (s)$ on $[0, T]$ for $\gamma < 1$ and
$u \in C([0, T], C_0(\mathbf{H}_n, \mathbb{R}))$. -/
theorem continuousOn_memoryTerm {c₁ p₁ : ℝ} {f : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f)
    (hp₁ : 1 < p₁) (hf₀ : f 0 = 0) {γ T : ℝ} (hγ : γ < 1)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (memoryTerm hf hp₁ hf₀ γ u) (Icc 0 T) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hcomp_cont : ContinuousOn (fun τ ↦ hf.compZeroAtInfty hp₁ hf₀ (u τ)) (Icc 0 T) :=
    (continuous_compZeroAtInfty hf hp₁ hf₀).comp_continuousOn hu
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_cont
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hM_bdd : ∀ τ ∈ Icc 0 T, ‖hf.compZeroAtInfty hp₁ hf₀ (u τ)‖ ≤ M :=
    fun τ hτ ↦ (hM₀ τ hτ).trans (le_max_left _ _)
  have hdiff_le : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T →
      ‖memoryTerm hf hp₁ hf₀ γ u s₂ - memoryTerm hf hp₁ hf₀ γ u s₁‖ ≤
        M * ((2 * |s₂ - s₁| ^ (1 - γ) + |s₂ ^ (1 - γ) - s₁ ^ (1 - γ)|) / (1 - γ)) := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂T
    have hs₂ : 0 ≤ s₂ := hs₁.trans hs₁₂
    have hint₂ := intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs₂ hs₂T hu
    have hint₁ := intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs₁ (hs₁₂.trans hs₂T) hu
    have hint₂_01 : IntervalIntegrable
        (fun τ : ℝ ↦ ((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)) volume 0 s₁ :=
      hint₂.mono_set (by rw [uIcc_of_le hs₁, uIcc_of_le hs₂]; exact Icc_subset_Icc_right hs₁₂)
    have hint₂_12 : IntervalIntegrable
        (fun τ : ℝ ↦ ((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)) volume s₁ s₂ :=
      hint₂.mono_set (by rw [uIcc_of_le hs₁₂, uIcc_of_le hs₂]; exact Icc_subset_Icc_left hs₁)
    rw [memoryTerm_def, memoryTerm_def,
      ← intervalIntegral.integral_add_adjacent_intervals hint₂_01 hint₂_12,
      add_sub_right_comm, ← intervalIntegral.integral_sub hint₂_01 hint₁]
    have htail : ‖∫ τ in s₁..s₂, ((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)‖ ≤
        M * ((s₂ - s₁) ^ (1 - γ) / (1 - γ)) := by
      have hdom_tail : ∀ τ ∈ Ioc s₁ s₂,
          ‖((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)‖ ≤ (s₂ - τ) ^ (-γ) * M := by
        intro τ hτ
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
        exact mul_le_mul_of_nonneg_left (hM_bdd τ ⟨hs₁.trans hτ.1.le, hτ.2.trans hs₂T⟩)
          (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
      calc ‖∫ τ in s₁..s₂, ((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)‖
          ≤ ∫ τ in s₁..s₂, (s₂ - τ) ^ (-γ) * M :=
            intervalIntegral.norm_integral_le_of_norm_le hs₁₂ (Eventually.of_forall hdom_tail)
              (intervalIntegrable_sub_rpow_const hγ hs₁₂)
        _ = M * ((s₂ - s₁) ^ (1 - γ) / (1 - γ)) := intervalIntegral_sub_rpow_const hγ hs₁₂
    have hhead : ‖∫ τ in (0 : ℝ)..s₁,
        (((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
          ((s₁ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ))‖ ≤
        M * (((s₂ - s₁) ^ (1 - γ) + |s₂ ^ (1 - γ) - s₁ ^ (1 - γ)|) / (1 - γ)) := by
      rcases hs₁.eq_or_lt with rfl | _
      · simp only [intervalIntegral.integral_same, norm_zero, sub_zero]
        exact mul_nonneg hM (div_nonneg (add_nonneg (Real.rpow_nonneg hs₂ _) (abs_nonneg _)) h1γ.le)
      · rcases hs₁₂.eq_or_lt with rfl | hs₁₂_lt
        · simp only [sub_self, norm_zero, intervalIntegral.integral_zero, Real.zero_rpow h1γ.ne',
            abs_zero, add_zero, zero_div, mul_zero, le_rfl]
        · have hint_a : IntervalIntegrable (fun τ : ℝ ↦ (s₂ - τ) ^ (-γ) * M) volume 0 s₁ :=
            (intervalIntegrable_sub_rpow_const hγ hs₂).mono_set
              (by rw [uIcc_of_le hs₁, uIcc_of_le hs₂]; exact Icc_subset_Icc_right hs₁₂)
          have hint_b : IntervalIntegrable (fun τ : ℝ ↦ (s₁ - τ) ^ (-γ) * M) volume 0 s₁ :=
            intervalIntegrable_sub_rpow_const hγ hs₁
          have hdom_head : ∀ τ ∈ Ioc 0 s₁,
              ‖((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
                ((s₁ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)‖ ≤
                |(s₂ - τ) ^ (-γ) - (s₁ - τ) ^ (-γ)| * M := by
            intro τ hτ
            rw [← sub_smul, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hM_bdd τ ⟨hτ.1.le, hτ.2.trans (hs₁₂.trans hs₂T)⟩)
              (abs_nonneg _)
          have hint_abs : IntervalIntegrable
              (fun τ : ℝ ↦ |(s₂ - τ) ^ (-γ) - (s₁ - τ) ^ (-γ)| * M) volume 0 s₁ :=
            ((hint_a.sub hint_b).abs).congr_ae
              (Eventually.of_forall fun τ ↦ by
                dsimp only
                rw [← sub_mul, abs_mul, abs_of_nonneg hM])
          have hb₁ : ∫ τ in (0 : ℝ)..s₁, (s₁ - τ) ^ (-γ) * M = M * (s₁ ^ (1 - γ) / (1 - γ)) := by
            rw [intervalIntegral_sub_rpow_const hγ hs₁, sub_zero]
          have hb₂ : ∫ τ in (0 : ℝ)..s₁, (s₂ - τ) ^ (-γ) * M =
              M * ((s₂ ^ (1 - γ) - (s₂ - s₁) ^ (1 - γ)) / (1 - γ)) := by
            have hint_r : IntervalIntegrable (fun τ : ℝ ↦ (s₂ - τ) ^ (-γ) * M) volume s₁ s₂ :=
              (intervalIntegrable_sub_rpow_const hγ hs₂).mono_set
                (by rw [uIcc_of_le hs₁₂, uIcc_of_le hs₂]; exact Icc_subset_Icc_left hs₁)
            have hadj := intervalIntegral.integral_add_adjacent_intervals hint_a hint_r
            have hfull_eq : ∫ τ in (0 : ℝ)..s₂, (s₂ - τ) ^ (-γ) * M =
                M * (s₂ ^ (1 - γ) / (1 - γ)) := by
              rw [intervalIntegral_sub_rpow_const hγ hs₂, sub_zero]
            have htail_eq : ∫ τ in s₁..s₂, (s₂ - τ) ^ (-γ) * M =
                M * ((s₂ - s₁) ^ (1 - γ) / (1 - γ)) :=
              intervalIntegral_sub_rpow_const hγ hs₁₂
            rw [sub_div]
            linarith [hadj, hfull_eq, htail_eq]
          have hstep1 : ‖∫ τ in (0 : ℝ)..s₁,
                (((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
                  ((s₁ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ))‖ ≤
                ∫ τ in (0 : ℝ)..s₁, |(s₂ - τ) ^ (-γ) - (s₁ - τ) ^ (-γ)| * M :=
            intervalIntegral.norm_integral_le_of_norm_le hs₁
              (Eventually.of_forall hdom_head) hint_abs
          rcases le_or_gt 0 γ with hγ₀ | hγ_neg
          · have habs_eq : ∫ τ in (0 : ℝ)..s₁, |(s₂ - τ) ^ (-γ) - (s₁ - τ) ^ (-γ)| * M =
                ∫ τ in (0 : ℝ)..s₁, ((s₁ - τ) ^ (-γ) * M - (s₂ - τ) ^ (-γ) * M) := by
              rw [intervalIntegral.integral_of_le hs₁, intervalIntegral.integral_of_le hs₁,
                integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
              refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
              have hle : (s₂ - τ) ^ (-γ) ≤ (s₁ - τ) ^ (-γ) :=
                Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hτ.2) (by linarith) (neg_nonpos.mpr hγ₀)
              rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, sub_mul]
            rw [habs_eq, intervalIntegral.integral_sub hint_b hint_a, hb₁, hb₂,
              ← mul_sub, ← sub_div] at hstep1
            refine hstep1.trans (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right ?_ h1γ.le) hM)
            linarith [neg_le_abs (s₂ ^ (1 - γ) - s₁ ^ (1 - γ))]
          · have habs_eq : ∫ τ in (0 : ℝ)..s₁, |(s₂ - τ) ^ (-γ) - (s₁ - τ) ^ (-γ)| * M =
                ∫ τ in (0 : ℝ)..s₁, ((s₂ - τ) ^ (-γ) * M - (s₁ - τ) ^ (-γ) * M) := by
              rw [intervalIntegral.integral_of_le hs₁, intervalIntegral.integral_of_le hs₁,
                integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
              refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
              have hle : (s₁ - τ) ^ (-γ) ≤ (s₂ - τ) ^ (-γ) :=
                Real.rpow_le_rpow (sub_nonneg.mpr hτ.2.le) (by linarith) (neg_pos.mpr hγ_neg).le
              rw [abs_of_nonneg (sub_nonneg.mpr hle), sub_mul]
            rw [habs_eq, intervalIntegral.integral_sub hint_a hint_b, hb₂, hb₁,
              ← mul_sub, ← sub_div] at hstep1
            have hpow_nn : 0 ≤ (s₂ - s₁) ^ (1 - γ) := Real.rpow_nonneg (sub_nonneg.mpr hs₁₂) _
            refine hstep1.trans (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right ?_ h1γ.le) hM)
            linarith [le_abs_self (s₂ ^ (1 - γ) - s₁ ^ (1 - γ))]
    calc ‖(∫ τ in (0 : ℝ)..s₁,
            (((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
              ((s₁ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ))) +
          (∫ τ in s₁..s₂, ((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ))‖
        ≤ ‖∫ τ in (0 : ℝ)..s₁,
            (((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
              ((s₁ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ))‖ +
          ‖∫ τ in s₁..s₂, ((s₂ - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)‖ :=
          norm_add_le _ _
      _ ≤ M * (((s₂ - s₁) ^ (1 - γ) + |s₂ ^ (1 - γ) - s₁ ^ (1 - γ)|) / (1 - γ)) +
            M * ((s₂ - s₁) ^ (1 - γ) / (1 - γ)) := add_le_add hhead htail
      _ = M * ((2 * |s₂ - s₁| ^ (1 - γ) + |s₂ ^ (1 - γ) - s₁ ^ (1 - γ)|) / (1 - γ)) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs₁₂)]; ring
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  have hmod_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        M * ((2 * |p.2 - p.1| ^ (1 - γ) + |p.2 ^ (1 - γ) - p.1 ^ (1 - γ)|) / (1 - γ)))
      (Icc 0 T ×ˢ Icc 0 T) := by
    refine continuousOn_const.mul (ContinuousOn.div_const ?_ _)
    refine (continuousOn_const.mul
      ((continuous_abs.comp (continuous_snd.sub continuous_fst)).continuousOn.rpow_const
        fun _ _ ↦ Or.inr h1γ.le)).add ?_
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (1 - γ)) (Icc 0 T ×ˢ Icc 0 T) :=
      continuous_fst.continuousOn.rpow_const fun p hp ↦ Or.inr h1γ.le
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ (1 - γ)) (Icc 0 T ×ˢ Icc 0 T) :=
      continuous_snd.continuousOn.rpow_const fun p hp ↦ Or.inr h1γ.le
    exact continuous_abs.comp_continuousOn (hp2.sub hp1)
  have hmod_0 : M * ((2 * |s₀ - s₀| ^ (1 - γ) + |s₀ ^ (1 - γ) - s₀ ^ (1 - γ)|) / (1 - γ)) = 0 := by
    simp [Real.zero_rpow h1γ.ne']
  have htend := hmod_cont (s₀, s₀) ⟨hs₀, hs₀⟩
  rw [Metric.continuousWithinAt_iff] at htend
  obtain ⟨δ, hδ, hδ_lt⟩ := htend ε hε
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hpair_mem : (s₀, s) ∈ Icc 0 T ×ˢ Icc 0 T := ⟨hs₀, hs⟩
  have hpair_dist : dist (s₀, s) (s₀, s₀) < δ := by
    simpa [Prod.dist_eq, dist_self] using hdist
  have hmod_lt := hδ_lt hpair_mem hpair_dist
  dsimp only at hmod_lt
  rw [hmod_0, Real.dist_eq, sub_zero] at hmod_lt
  rw [dist_eq_norm]
  rcases le_total s₀ s with hs₀s | hss₀
  · have hb := hdiff_le hs₀.1 hs₀s hs.2
    have habs : |s - s₀| = s - s₀ := abs_of_nonneg (sub_nonneg.mpr hs₀s)
    have habs_p : |s ^ (1 - γ) - s₀ ^ (1 - γ)| = s ^ (1 - γ) - s₀ ^ (1 - γ) :=
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs₀.1 hs₀s h1γ.le))
    refine hb.trans_lt (lt_of_le_of_lt ?_ (lt_of_abs_lt hmod_lt))
    rw [habs, habs_p]
  · rw [norm_sub_rev]
    have hb := hdiff_le hs.1 hss₀ hs₀.2
    have habs : |s₀ - s| = s₀ - s := abs_of_nonneg (sub_nonneg.mpr hss₀)
    have habs_p : |s₀ ^ (1 - γ) - s ^ (1 - γ)| = s₀ ^ (1 - γ) - s ^ (1 - γ) :=
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs.1 hss₀ h1γ.le))
    have habs_sym : |s - s₀| = |s₀ - s| := abs_sub_comm s s₀
    have habs_p_sym : |s ^ (1 - γ) - s₀ ^ (1 - γ)| = |s₀ ^ (1 - γ) - s ^ (1 - γ)| :=
      abs_sub_comm _ _
    rw [habs_sym, habs_p_sym] at hmod_lt
    refine hb.trans_lt (lt_of_le_of_lt ?_ (lt_of_abs_lt hmod_lt))
    rw [habs, habs_p]

/-- Continuity on $[0, T]$ of the Duhamel convolution $t \mapsto \int_0^t S_{\mathbf{H}}(t - s)
h(s)\,ds$ in $C_0(\mathbf{H}_n, \mathbb{R})$ for any continuous path
$h : \mathbb{R} \to C_0(\mathbf{H}_n, \mathbb{R})$ on $[0, T]$. -/
theorem continuousOn_heatDuhamel (hn : 1 ≤ n) {T : ℝ}
    {h : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hh : ContinuousOn h (Icc 0 T)) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (h s))
      (Icc 0 T) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hM_bdd : ∀ s ∈ Icc 0 T, ‖h s‖ ≤ M := fun s hs ↦ (hM₀ s hs).trans (le_max_left _ _)
  have hint_all : ∀ {a b t : ℝ}, 0 ≤ a → a ≤ b → b ≤ t → t ≤ T →
      IntervalIntegrable (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (h s))
        volume a b := by
    intro a b t ha hab hbt htT
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    have hsub_cont : ContinuousOn (fun s : ℝ ↦ (t - s, h s)) (Icc a b) :=
      (continuous_const.sub continuous_id).continuousOn.prodMk
        (hh.mono (Icc_subset_Icc ha (hbt.trans htT)))
    exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn hsub_cont
  have hK_comp : IsCompact (h '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hh
  have hunif : UniformContinuousOn
      (fun p : ℝ × C₀(HeisenbergGroupN n, ℝ) ↦ heisenbergHeatSemigroupZeroAtInfty n hn p.1 p.2)
      (Icc 0 T ×ˢ (h '' Icc 0 T)) :=
    (isCompact_Icc.prod hK_comp).uniformContinuousOn_of_continuous
      (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).continuousOn
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let T₁ : ℝ := max T 1
  have hT₁ : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hε3 : 0 < ε / (3 * T₁) := by positivity
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := hunif (ε / (3 * T₁)) hε3
  let δ : ℝ := min δ₁ (ε / (3 * (M + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hstep : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → dist t₁ t₂ < δ →
      ‖(∫ s in (0 : ℝ)..t₂, heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s)) -
        (∫ s in (0 : ℝ)..t₁, heisenbergHeatSemigroupZeroAtInfty n hn (t₁ - s) (h s))‖ < ε := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂T hd12
    have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
    have hint₂ := hint_all le_rfl ht₂ le_rfl ht₂T
    have hint₁ := hint_all le_rfl ht₁ le_rfl (ht₁₂.trans ht₂T)
    have hint₂_01 := hint_all le_rfl ht₁ ht₁₂ ht₂T
    have hint₂_12 := hint_all ht₁ ht₁₂ le_rfl ht₂T
    rw [← intervalIntegral.integral_add_adjacent_intervals hint₂_01 hint₂_12,
      add_sub_right_comm, ← intervalIntegral.integral_sub hint₂_01 hint₁]
    have hd_lt1 : t₂ - t₁ < δ₁ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht₁₂)] at hd12
      exact lt_of_lt_of_le hd12 (min_le_left _ _)
    have hd_lt2 : t₂ - t₁ < ε / (3 * (M + 1)) := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht₁₂)] at hd12
      exact lt_of_lt_of_le hd12 (min_le_right _ _)
    have hhead_le : ‖∫ s in (0 : ℝ)..t₁,
        (heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s) -
          heisenbergHeatSemigroupZeroAtInfty n hn (t₁ - s) (h s))‖ ≤ t₁ * (ε / (3 * T₁)) := by
      have hdom : ∀ s ∈ Ioc 0 t₁,
          ‖heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s) -
            heisenbergHeatSemigroupZeroAtInfty n hn (t₁ - s) (h s)‖ ≤ ε / (3 * T₁) := by
        intro s hs
        have hsplit : t₂ - s = (t₁ - s) + (t₂ - t₁) := by ring
        rw [hsplit, ← heisenbergHeatSemigroupZeroAtInfty_add hn (sub_nonneg.mpr hs.2)
          (sub_nonneg.mpr ht₁₂) (h s), ← map_sub]
        refine (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t₁ - s) _).trans ?_
        have h0_eq : h s = heisenbergHeatSemigroupZeroAtInfty n hn 0 (h s) :=
          (heisenbergHeatSemigroupZeroAtInfty_zero hn (h s)).symm
        rw [h0_eq]
        have hp1 : (t₂ - t₁, h s) ∈ Icc 0 T ×ˢ (h '' Icc 0 T) :=
          ⟨⟨sub_nonneg.mpr ht₁₂, by linarith⟩, ⟨s, ⟨hs.1.le, hs.2.trans (ht₁₂.trans ht₂T)⟩, rfl⟩⟩
        have hp2 : (0, h s) ∈ Icc 0 T ×ˢ (h '' Icc 0 T) :=
          ⟨⟨le_rfl, ht₁.trans (ht₁₂.trans ht₂T)⟩, ⟨s, ⟨hs.1.le, hs.2.trans (ht₁₂.trans ht₂T)⟩, rfl⟩⟩
        have hpdist : dist (t₂ - t₁, h s) (0, h s) < δ₁ := by
          simpa [Prod.dist_eq, Real.dist_eq, dist_self, abs_of_nonneg (sub_nonneg.mpr ht₁₂), hδ₁]
            using hd_lt1
        rw [← dist_eq_norm]
        simpa using (hδ₁_lt (t₂ - t₁, h s) hp1 (0, h s) hp2 hpdist).le
      calc ‖∫ s in (0 : ℝ)..t₁,
            (heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s) -
              heisenbergHeatSemigroupZeroAtInfty n hn (t₁ - s) (h s))‖
          ≤ ∫ _ in (0 : ℝ)..t₁, (ε / (3 * T₁) : ℝ) :=
            intervalIntegral.norm_integral_le_of_norm_le ht₁ (Eventually.of_forall hdom)
              intervalIntegrable_const
        _ = t₁ * (ε / (3 * T₁)) := by simp; ring
    have htail_le : ‖∫ s in t₁..t₂, heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s)‖ ≤
        (t₂ - t₁) * M := by
      have hdom : ∀ s ∈ Ioc t₁ t₂,
          ‖heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s)‖ ≤ M := by
        intro s hs
        exact (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t₂ - s) (h s)).trans
          (hM_bdd s ⟨ht₁.trans hs.1.le, hs.2.trans ht₂T⟩)
      calc ‖∫ s in t₁..t₂, heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s)‖
          ≤ ∫ _ in t₁..t₂, M :=
            intervalIntegral.norm_integral_le_of_norm_le ht₁₂ (Eventually.of_forall hdom)
              intervalIntegrable_const
        _ = (t₂ - t₁) * M := by simp
    have hhead_le' : t₁ * (ε / (3 * T₁)) ≤ ε / 3 := by
      have ht₁_T₁ : t₁ ≤ T₁ := (ht₁₂.trans ht₂T).trans (le_max_left _ _)
      calc t₁ * (ε / (3 * T₁)) ≤ T₁ * (ε / (3 * T₁)) :=
            mul_le_mul_of_nonneg_right ht₁_T₁ hε3.le
        _ = ε / 3 := by field_simp [hT₁.ne']
    have htail_lt : (t₂ - t₁) * M < ε / 3 := by
      have h1 : (t₂ - t₁) * M ≤ (t₂ - t₁) * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht₁₂)
      have h2 : (t₂ - t₁) * (M + 1) < ε / 3 := by
        calc (t₂ - t₁) * (M + 1) < (ε / (3 * (M + 1))) * (M + 1) :=
              mul_lt_mul_of_pos_right hd_lt2 (by positivity)
          _ = ε / 3 := by field_simp [(by positivity : M + 1 ≠ 0)]
      exact h1.trans_lt h2
    calc ‖(∫ s in (0 : ℝ)..t₁,
            (heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s) -
              heisenbergHeatSemigroupZeroAtInfty n hn (t₁ - s) (h s))) +
          (∫ s in t₁..t₂, heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s))‖
        ≤ ‖∫ s in (0 : ℝ)..t₁,
            (heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s) -
              heisenbergHeatSemigroupZeroAtInfty n hn (t₁ - s) (h s))‖ +
          ‖∫ s in t₁..t₂, heisenbergHeatSemigroupZeroAtInfty n hn (t₂ - s) (h s)‖ :=
          norm_add_le _ _
      _ ≤ ε / 3 + (t₂ - t₁) * M := add_le_add (hhead_le.trans hhead_le') htail_le
      _ < ε / 3 + ε / 3 := by linarith
      _ < ε := by linarith
  rw [dist_eq_norm]
  rcases le_total t₀ t with ht₀t | htt₀
  · exact hstep ht₀.1 ht₀t ht.2 (by rwa [dist_comm])
  · rw [norm_sub_rev]
    exact hstep ht.1 htt₀ ht₀.2 hdist

/-- Continuity of `duhamelOperator` on $[0, T]$ for $\gamma < 1$ and
$u \in C([0, T], C_0(\mathbf{H}_n, \mathbb{R}))$. -/
theorem continuousOn_duhamelOperator (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ u) (Icc 0 T) := by
  have hg_cont : ContinuousOn (fun s ↦ hg.compZeroAtInfty hp₂ hg₀ (u s)) (Icc 0 T) :=
    (continuous_compZeroAtInfty hg hp₂ hg₀).comp_continuousOn hu
  refine ((continuous_heisenbergHeatSemigroupZeroAtInfty n hn u₀).continuousOn.add
    (continuousOn_heatDuhamel hn (continuousOn_memoryTerm hf hp₁ hf₀ hγ hu))).add
    (continuousOn_heatDuhamel hn hg_cont)

/-- Pointwise evaluation of `duhamelOperator` at $\eta \in \mathbf{H}_n$ for $t \in [0, T]$. -/
theorem duhamelOperator_apply (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T t : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t) (htT : t ≤ T) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : ContinuousOn u (Icc 0 T))
    (η : HeisenbergGroupN n) :
    duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ u t η =
      heisenbergHeatSemigroupZeroAtInfty n hn t u₀ η +
        (∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s) η) +
        (∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
            (hg.compZeroAtInfty hp₂ hg₀ (u s)) η) := by
  have hint_mem : IntervalIntegrable
      (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s))
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht₀]
    exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        ((continuousOn_memoryTerm hf hp₁ hf₀ hγ hu).mono (Icc_subset_Icc_right htT)))
  have hint_loc : IntervalIntegrable
      (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
        (hg.compZeroAtInfty hp₂ hg₀ (u s))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht₀]
    exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        (((continuous_compZeroAtInfty hg hp₂ hg₀).comp_continuousOn hu).mono
          (Icc_subset_Icc_right htT)))
  rw [duhamelOperator_def, add_apply, add_apply,
    zeroAtInfty_intervalIntegral_apply hint_mem, zeroAtInfty_intervalIntegral_apply hint_loc]

/-- Pointwise order preservation for `duhamelOperator` on nonnegative continuous paths
(`FK22072025.tex`, Section 2.3, equation `\eqref{403}`). -/
theorem duhamelOperator_mono (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ c₁' c₂' : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (hf' : IsPowerLipschitz c₁' p₁ f') (hf'₀ : f' 0 = 0)
    (hg' : IsPowerLipschitz c₂' p₂ g') (hg'₀ : g' 0 = 0)
    {γ T t : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t) (htT : t ≤ T)
    {u₀ v₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀v₀ : ∀ η, u₀ η ≤ v₀ η)
    {u v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (huv : ∀ s ∈ Icc 0 T, ∀ η, 0 ≤ u s η ∧ u s η ≤ v s η)
    (hf_mono : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f' b)
    (hg_mono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g' b)
    (η : HeisenbergGroupN n) :
    duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ u t η ≤
      duhamelOperator hn hf' hp₁ hf'₀ hg' hp₂ hg'₀ γ v₀ v t η := by
  rw [duhamelOperator_apply hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht₀ htT u₀ hu η,
    duhamelOperator_apply hn hf' hp₁ hf'₀ hg' hp₂ hg'₀ hγ ht₀ htT v₀ hv η]
  have hint_mem_u : IntervalIntegrable
      (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s) η)
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht₀]
    exact (zeroAtInftyEvalCLM (n := n) η).continuous.comp_continuousOn
      ((continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
        ((continuous_const.sub continuous_id).continuousOn.prodMk
          ((continuousOn_memoryTerm hf hp₁ hf₀ hγ hu).mono (Icc_subset_Icc_right htT))))
  have hint_mem_v : IntervalIntegrable
      (fun s : ℝ ↦
        heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf' hp₁ hf'₀ γ v s) η)
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht₀]
    exact (zeroAtInftyEvalCLM (n := n) η).continuous.comp_continuousOn
      ((continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
        ((continuous_const.sub continuous_id).continuousOn.prodMk
          ((continuousOn_memoryTerm hf' hp₁ hf'₀ hγ hv).mono (Icc_subset_Icc_right htT))))
  have hint_loc_u : IntervalIntegrable
      (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
        (hg.compZeroAtInfty hp₂ hg₀ (u s)) η) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht₀]
    exact (zeroAtInftyEvalCLM (n := n) η).continuous.comp_continuousOn
      ((continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
        ((continuous_const.sub continuous_id).continuousOn.prodMk
          (((continuous_compZeroAtInfty hg hp₂ hg₀).comp_continuousOn hu).mono
            (Icc_subset_Icc_right htT))))
  have hint_loc_v : IntervalIntegrable
      (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
        (hg'.compZeroAtInfty hp₂ hg'₀ (v s)) η) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht₀]
    exact (zeroAtInftyEvalCLM (n := n) η).continuous.comp_continuousOn
      ((continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
        ((continuous_const.sub continuous_id).continuousOn.prodMk
          (((continuous_compZeroAtInfty hg' hp₂ hg'₀).comp_continuousOn hv).mono
            (Icc_subset_Icc_right htT))))
  refine add_le_add (add_le_add (heisenbergHeatSemigroupZeroAtInfty_mono hn t hu₀v₀ η) ?_) ?_
  · refine intervalIntegral.integral_mono_on ht₀ hint_mem_u hint_mem_v fun s hs ↦ ?_
    refine heisenbergHeatSemigroupZeroAtInfty_mono hn (t - s) (fun ξ ↦ ?_) η
    have hsT : s ≤ T := hs.2.trans htT
    have hiu := intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs.1 hsT hu
    have hiv := intervalIntegrable_memory_integrand hf' hp₁ hf'₀ hγ hs.1 hsT hv
    rw [memoryTerm_apply hf hp₁ hf₀ γ hiu ξ, memoryTerm_apply hf' hp₁ hf'₀ γ hiv ξ]
    refine intervalIntegral.integral_mono_on hs.1
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
        ((zeroAtInftyEvalCLM (n := n) ξ).integrable_comp
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp hiu)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
        ((zeroAtInftyEvalCLM (n := n) ξ).integrable_comp
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp hiv)))
      fun τ hτ ↦ ?_
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hsT⟩
    exact mul_le_mul_of_nonneg_left (hf_mono (u τ ξ) (v τ ξ) (huv τ hτT ξ).1 (huv τ hτT ξ).2)
      (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
  · refine intervalIntegral.integral_mono_on ht₀ hint_loc_u hint_loc_v fun s hs ↦ ?_
    refine heisenbergHeatSemigroupZeroAtInfty_mono hn (t - s) (fun ξ ↦ ?_) η
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
    exact hg_mono (u s ξ) (v s ξ) (huv s hsT ξ).1 (huv s hsT ξ).2

/-- Nonnegativity preservation for `duhamelOperator` on nonnegative initial data and paths. -/
theorem duhamelOperator_nonneg (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T t : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t) (htT : t ≤ T)
    {u₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀ : ∀ η, 0 ≤ u₀ η)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : ContinuousOn u (Icc 0 T))
    (hu_nn : ∀ s ∈ Icc 0 T, ∀ η, 0 ≤ u s η)
    (hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a)
    (η : HeisenbergGroupN n) :
    0 ≤ duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ u t η := by
  have hz1 : IsPowerLipschitz 0 p₁ (fun _ : ℝ ↦ 0) := ⟨le_rfl, fun _ _ ↦ by simp⟩
  have hz2 : IsPowerLipschitz 0 p₂ (fun _ : ℝ ↦ 0) := ⟨le_rfl, fun _ _ ↦ by simp⟩
  have hzero_op :
      duhamelOperator hn hz1 hp₁ rfl hz2 hp₂ rfl γ 0 (fun _ : ℝ ↦ (0 : C₀(HeisenbergGroupN n, ℝ)))
        t η = 0 := by
    rw [duhamelOperator_def]
    have hmem0 : ∀ s : ℝ,
        memoryTerm hz1 hp₁ rfl γ (fun _ : ℝ ↦ (0 : C₀(HeisenbergGroupN n, ℝ))) s = 0 := by
      intro s
      have hcomp0 : hz1.compZeroAtInfty (X := HeisenbergGroupN n) hp₁ rfl 0 = 0 := by
        ext ξ; simp
      simp [memoryTerm_def, hcomp0]
    have hg0 : hz2.compZeroAtInfty (X := HeisenbergGroupN n) hp₂ rfl 0 = 0 := by
      ext ξ; simp
    simp [hmem0, hg0]
  rw [← hzero_op]
  exact duhamelOperator_mono hn hz1 hp₁ rfl hz2 hp₂ rfl hf hf₀ hg hg₀ hγ ht₀ htT
    (by simpa using hu₀) continuousOn_const hu (fun s hs ξ ↦ ⟨le_rfl, hu_nn s hs ξ⟩)
    (fun _ b ha hab ↦ hf_nn b (ha.trans hab)) (fun _ b ha hab ↦ hg_nn b (ha.trans hab)) η

/-- Closed-ball $C_0([0, T])$ norm bound for `duhamelOperator`:
$$\|\Phi_{fg}(u)(t)\|_{C_0} \le \|u_0\|_{C_0} + c_1 \frac{T^{2 - \gamma}}{(1 - \gamma)(2 - \gamma)}
M^{p_1} + c_2 T M^{p_2}.$$ -/
theorem norm_duhamelOperator_le (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T M t : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t) (htT : t ≤ T) (hM : 0 ≤ M)
    (u₀ : C₀(HeisenbergGroupN n, ℝ))
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hub : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ M) :
    ‖duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ u t‖ ≤
      ‖u₀‖ + c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ p₁ + c₂ * T * M ^ p₂ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have h2γ : 0 < 2 - γ := by linarith
  have hT : 0 ≤ T := ht₀.trans htT
  rw [duhamelOperator_def]
  have h0_le : ‖heisenbergHeatSemigroupZeroAtInfty n hn t u₀‖ ≤ ‖u₀‖ :=
    norm_heisenbergHeatSemigroupZeroAtInfty_le n hn t u₀
  have hmem_le : ‖∫ s in (0 : ℝ)..t,
      heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s)‖ ≤
      c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ p₁ := by
    have hdom : ∀ s ∈ Ioc 0 t,
        ‖heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s)‖ ≤
          (c₁ * M ^ p₁ / (1 - γ)) * s ^ (1 - γ) := by
      intro s hs
      calc ‖heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s)‖
          ≤ ‖memoryTerm hf hp₁ hf₀ γ u s‖ :=
            norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t - s) _
        _ ≤ c₁ * (s ^ (1 - γ) / (1 - γ)) * M ^ p₁ :=
            norm_memoryTerm_le hf hp₁ hf₀ hγ hs.1.le (hs.2.trans htT) hub
        _ = (c₁ * M ^ p₁ / (1 - γ)) * s ^ (1 - γ) := by ring
    have hint_r : IntervalIntegrable (fun s : ℝ ↦ (c₁ * M ^ p₁ / (1 - γ)) * s ^ (1 - γ))
        volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - γ)).const_mul _
    calc ‖∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s)‖
        ≤ ∫ s in (0 : ℝ)..t, (c₁ * M ^ p₁ / (1 - γ)) * s ^ (1 - γ) :=
          intervalIntegral.norm_integral_le_of_norm_le ht₀ (Eventually.of_forall hdom) hint_r
      _ = (c₁ * M ^ p₁ / (1 - γ)) * (t ^ (2 - γ) / (2 - γ)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : -1 < 1 - γ)),
            Real.zero_rpow (by linarith : 1 - γ + 1 ≠ 0), sub_zero]
          have h12 : 1 - γ + 1 = 2 - γ := by ring
          rw [h12]
      _ ≤ c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ p₁ := by
          have htT_pow : t ^ (2 - γ) ≤ T ^ (2 - γ) := Real.rpow_le_rpow ht₀ htT h2γ.le
          have hcM : 0 ≤ c₁ * M ^ p₁ := mul_nonneg hf.1 (Real.rpow_nonneg hM _)
          calc (c₁ * M ^ p₁ / (1 - γ)) * (t ^ (2 - γ) / (2 - γ))
              = (c₁ * M ^ p₁) * (t ^ (2 - γ) / ((1 - γ) * (2 - γ))) := by
                  field_simp [h1γ.ne', h2γ.ne']
            _ ≤ (c₁ * M ^ p₁) * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right htT_pow (mul_pos h1γ h2γ).le) hcM
            _ = c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ p₁ := by ring
  have hloc_le : ‖∫ s in (0 : ℝ)..t,
      heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s))‖ ≤
      c₂ * T * M ^ p₂ := by
    have hdom : ∀ s ∈ Ioc 0 t,
        ‖heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s))‖ ≤
          c₂ * M ^ p₂ := by
      intro s hs
      calc ‖heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s))‖
          ≤ ‖hg.compZeroAtInfty hp₂ hg₀ (u s)‖ :=
            norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t - s) _
        _ ≤ c₂ * ‖u s‖ ^ p₂ := hg.norm_compZeroAtInfty_le hp₂ hg₀ (u s)
        _ ≤ c₂ * M ^ p₂ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (hub s ⟨hs.1.le, hs.2.trans htT⟩)
              (zero_lt_one.trans hp₂).le) hg.1
    calc ‖∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s))‖
        ≤ ∫ _ in (0 : ℝ)..t, (c₂ * M ^ p₂ : ℝ) :=
          intervalIntegral.norm_integral_le_of_norm_le ht₀ (Eventually.of_forall hdom)
            intervalIntegrable_const
      _ = t * (c₂ * M ^ p₂) := by simp; ring
      _ ≤ T * (c₂ * M ^ p₂) :=
          mul_le_mul_of_nonneg_right htT (mul_nonneg hg.1 (Real.rpow_nonneg hM _))
      _ = c₂ * T * M ^ p₂ := by ring
  calc ‖heisenbergHeatSemigroupZeroAtInfty n hn t u₀ +
        (∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s)) +
        (∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s)))‖
      ≤ ‖heisenbergHeatSemigroupZeroAtInfty n hn t u₀‖ +
        ‖∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s)‖ +
        ‖∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s))‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖u₀‖ + c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ p₁ + c₂ * T * M ^ p₂ := by
        linarith

/-- Closed-ball $C_0([0, T])$ Lipschitz contraction bound for `duhamelOperator`. -/
theorem norm_duhamelOperator_sub_le (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T M R t : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t) (htT : t ≤ T) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (u₀ : C₀(HeisenbergGroupN n, ℝ))
    {u v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hub : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ M) (hvb : ∀ s ∈ Icc 0 T, ‖v s‖ ≤ M)
    (huv : ∀ s ∈ Icc 0 T, ‖u s - v s‖ ≤ R) :
    ‖duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ u t -
        duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ v t‖ ≤
      (2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
        2 * c₂ * T * M ^ (p₂ - 1)) * R := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have h2γ : 0 < 2 - γ := by linarith
  have hp1_1 : 0 ≤ p₁ - 1 := sub_nonneg.mpr hp₁.le
  have hp2_1 : 0 ≤ p₂ - 1 := sub_nonneg.mpr hp₂.le
  have hint_mem_u : IntervalIntegrable
      (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s))
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht₀]
    exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        ((continuousOn_memoryTerm hf hp₁ hf₀ hγ hu).mono (Icc_subset_Icc_right htT)))
  have hint_mem_v : IntervalIntegrable
      (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ v s))
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht₀]
    exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        ((continuousOn_memoryTerm hf hp₁ hf₀ hγ hv).mono (Icc_subset_Icc_right htT)))
  have hg_cont_fn : ∀ w : ℝ → C₀(HeisenbergGroupN n, ℝ), ContinuousOn w (Icc 0 T) →
      ContinuousOn (fun s ↦ hg.compZeroAtInfty hp₂ hg₀ (w s)) (Icc 0 T) :=
    fun _ hw ↦ (continuous_compZeroAtInfty hg hp₂ hg₀).comp_continuousOn hw
  have hint_loc_u : IntervalIntegrable
      (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
        (hg.compZeroAtInfty hp₂ hg₀ (u s))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht₀]
    exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        ((hg_cont_fn u hu).mono (Icc_subset_Icc_right htT)))
  have hint_loc_v : IntervalIntegrable
      (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
        (hg.compZeroAtInfty hp₂ hg₀ (v s))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht₀]
    exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        ((hg_cont_fn v hv).mono (Icc_subset_Icc_right htT)))
  rw [duhamelOperator_def, duhamelOperator_def,
    show ∀ a b c d e : C₀(HeisenbergGroupN n, ℝ),
      (a + b + c) - (a + d + e) = (b - d) + (c - e) by intros; abel,
    ← intervalIntegral.integral_sub hint_mem_u hint_mem_v,
    ← intervalIntegral.integral_sub hint_loc_u hint_loc_v]
  have hmem_diff : ‖∫ s in (0 : ℝ)..t,
      (heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s) -
        heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ v s))‖ ≤
      2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) * R := by
    have hdom : ∀ s ∈ Ioc 0 t,
        ‖heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s) -
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ v s)‖ ≤
          (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * s ^ (1 - γ) := by
      intro s hs
      rw [← map_sub]
      calc ‖heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
            (memoryTerm hf hp₁ hf₀ γ u s - memoryTerm hf hp₁ hf₀ γ v s)‖
          ≤ ‖memoryTerm hf hp₁ hf₀ γ u s - memoryTerm hf hp₁ hf₀ γ v s‖ :=
            norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t - s) _
        _ ≤ 2 * c₁ * (s ^ (1 - γ) / (1 - γ)) * M ^ (p₁ - 1) * R :=
            norm_memoryTerm_sub_le hf hp₁ hf₀ hγ hs.1.le (hs.2.trans htT) hR hu hv hub hvb huv
        _ = (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * s ^ (1 - γ) := by ring
    have hint_r : IntervalIntegrable
        (fun s : ℝ ↦ (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * s ^ (1 - γ)) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - γ)).const_mul _
    calc ‖∫ s in (0 : ℝ)..t,
          (heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s) -
            heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ v s))‖
        ≤ ∫ s in (0 : ℝ)..t, (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * s ^ (1 - γ) :=
          intervalIntegral.norm_integral_le_of_norm_le ht₀ (Eventually.of_forall hdom) hint_r
      _ = (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * (t ^ (2 - γ) / (2 - γ)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : -1 < 1 - γ))]
          rw [Real.zero_rpow (by linarith : 1 - γ + 1 ≠ 0), sub_zero]
          have h12 : 1 - γ + 1 = 2 - γ := by ring
          rw [h12]
      _ ≤ 2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) * R := by
          have htT_pow : t ^ (2 - γ) ≤ T ^ (2 - γ) := Real.rpow_le_rpow ht₀ htT h2γ.le
          have hcM : 0 ≤ 2 * c₁ * M ^ (p₁ - 1) * R :=
            mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hf.1) (Real.rpow_nonneg hM _)) hR
          calc (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * (t ^ (2 - γ) / (2 - γ))
              = (2 * c₁ * M ^ (p₁ - 1) * R) * (t ^ (2 - γ) / ((1 - γ) * (2 - γ))) := by
                  field_simp [h1γ.ne', h2γ.ne']
            _ ≤ (2 * c₁ * M ^ (p₁ - 1) * R) * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right htT_pow (mul_pos h1γ h2γ).le) hcM
            _ = 2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) * R := by ring
  have hloc_diff : ‖∫ s in (0 : ℝ)..t,
      (heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
        heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (v s)))‖ ≤
      2 * c₂ * T * M ^ (p₂ - 1) * R := by
    have hdom : ∀ s ∈ Ioc 0 t,
        ‖heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (v s))‖ ≤
          2 * c₂ * M ^ (p₂ - 1) * R := by
      intro s hs
      have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans htT⟩
      rw [← map_sub]
      calc ‖heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
            (hg.compZeroAtInfty hp₂ hg₀ (u s) - hg.compZeroAtInfty hp₂ hg₀ (v s))‖
          ≤ ‖hg.compZeroAtInfty hp₂ hg₀ (u s) - hg.compZeroAtInfty hp₂ hg₀ (v s)‖ :=
            norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t - s) _
        _ ≤ c₂ * ‖u s - v s‖ * (‖u s‖ ^ (p₂ - 1) + ‖v s‖ ^ (p₂ - 1)) :=
            hg.norm_compZeroAtInfty_sub_le hp₂ hg₀ (u s) (v s)
        _ ≤ c₂ * R * (M ^ (p₂ - 1) + M ^ (p₂ - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (huv s hs_mem) hg.1)
              (add_le_add (Real.rpow_le_rpow (norm_nonneg _) (hub s hs_mem) hp2_1)
                (Real.rpow_le_rpow (norm_nonneg _) (hvb s hs_mem) hp2_1))
              (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
              (mul_nonneg hg.1 hR)
        _ = 2 * c₂ * M ^ (p₂ - 1) * R := by ring
    calc ‖∫ s in (0 : ℝ)..t,
          (heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
            heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (v s)))‖
        ≤ ∫ _ in (0 : ℝ)..t, (2 * c₂ * M ^ (p₂ - 1) * R : ℝ) :=
          intervalIntegral.norm_integral_le_of_norm_le ht₀ (Eventually.of_forall hdom)
            intervalIntegrable_const
      _ = t * (2 * c₂ * M ^ (p₂ - 1) * R) := by simp; ring
      _ ≤ T * (2 * c₂ * M ^ (p₂ - 1) * R) :=
          mul_le_mul_of_nonneg_right htT
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hg.1) (Real.rpow_nonneg hM _)) hR)
      _ = 2 * c₂ * T * M ^ (p₂ - 1) * R := by ring
  calc ‖(∫ s in (0 : ℝ)..t,
          (heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s) -
            heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ v s))) +
        (∫ s in (0 : ℝ)..t,
          (heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
            heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
              (hg.compZeroAtInfty hp₂ hg₀ (v s))))‖
      ≤ ‖∫ s in (0 : ℝ)..t,
          (heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ u s) -
            heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (memoryTerm hf hp₁ hf₀ γ v s))‖ +
        ‖∫ s in (0 : ℝ)..t,
          (heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
            heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
              (hg.compZeroAtInfty hp₂ hg₀ (v s)))‖ := norm_add_le _ _
    _ ≤ (2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
          2 * c₂ * T * M ^ (p₂ - 1)) * R := by linarith

/-- **Volterra uniqueness of generalized mild solutions** on $[0, T]$: any two continuous mild
solutions on $[0, T]$ sharing the same initial datum $u_0$ coincide on $[0, T]$
(`FK22072025.tex`, Theorem 1.2 and Section 3 Step 2). -/
theorem eq_on_of_isGeneralMildSolutionOn (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) (hT : 0 < T) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    {u v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u)
    (hv : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T v) :
    EqOn u v (Icc 0 T) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have h2γ : 0 < 2 - γ := by linarith
  have hp1_1 : 0 ≤ p₁ - 1 := sub_nonneg.mpr hp₁.le
  have hp2_1 : 0 ≤ p₂ - 1 := sub_nonneg.mpr hp₂.le
  obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  obtain ⟨Mv₀, hMv₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.1
  let M : ℝ := max (max Mu₀ Mv₀) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hub : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ M :=
    fun s hs ↦ ((hMu₀ s hs).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hvb : ∀ s ∈ Icc 0 T, ‖v s‖ ≤ M :=
    fun s hs ↦ ((hMv₀ s hs).trans (le_max_right _ _)).trans (le_max_left _ _)
  let L : ℝ := 2 * c₁ * (1 / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) + 2 * c₂ * M ^ (p₂ - 1) + 1
  have hL : 0 < L := by
    have hc₁ := hf.1
    have hc₂ := hg.1
    dsimp [L]; positivity
  let δ : ℝ := min 1 ((2 * L)⁻¹)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδL : δ * L ≤ 1 / 2 := by
    calc δ * L ≤ (2 * L)⁻¹ * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
      _ = 1 / 2 := by field_simp [hL.ne']
  have hstep : ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ T → EqOn u v (Icc 0 t₀) →
      EqOn u v (Icc 0 (min (t₀ + δ) T)) := by
    intro t₀ ht₀ ht₀T heq0
    let t₁ : ℝ := min (t₀ + δ) T
    have ht₀₁ : t₀ ≤ t₁ := le_min (by linarith) ht₀T
    have ht₁T : t₁ ≤ T := min_le_right _ _
    have ht₁_sub : t₁ - t₀ ≤ δ := by linarith [min_le_left (t₀ + δ) T]
    have hcont_diff : ContinuousOn (fun s ↦ ‖u s - v s‖) (Icc t₀ t₁) :=
      ((hu.1.sub hv.1).mono (Icc_subset_Icc ht₀ ht₁T)).norm
    let S : Set ℝ := (fun s ↦ ‖u s - v s‖) '' Icc t₀ t₁
    have hS_ne : S.Nonempty := ⟨‖u t₀ - v t₀‖, ⟨t₀, ⟨le_rfl, ht₀₁⟩, rfl⟩⟩
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_diff
    have hS_bdd : BddAbove S := ⟨B, by rintro _ ⟨s, hs, rfl⟩; simpa using hB s hs⟩
    let R : ℝ := sSup S
    have hR : 0 ≤ R := (norm_nonneg _).trans (le_csSup hS_bdd ⟨t₀, ⟨le_rfl, ht₀₁⟩, rfl⟩)
    have hR_bdd : ∀ s ∈ Icc t₀ t₁, ‖u s - v s‖ ≤ R := fun s hs ↦ le_csSup hS_bdd ⟨s, hs, rfl⟩
    have hR_le : R ≤ (1 / 2) * R := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨R₀, hR₀_mem, rfl⟩
      have ht_mem : R₀ ∈ Icc 0 T := ⟨ht₀.trans hR₀_mem.1, hR₀_mem.2.trans ht₁T⟩
      dsimp only
      rw [hu.2 R₀ ht_mem, hv.2 R₀ ht_mem]
      have hint_mem_u : IntervalIntegrable
          (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
            (memoryTerm hf hp₁ hf₀ γ u s)) volume 0 R₀ := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht_mem.1]
        exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
          ((continuous_const.sub continuous_id).continuousOn.prodMk
            ((continuousOn_memoryTerm hf hp₁ hf₀ hγ hu.1).mono (Icc_subset_Icc_right ht_mem.2)))
      have hint_mem_v : IntervalIntegrable
          (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
            (memoryTerm hf hp₁ hf₀ γ v s)) volume 0 R₀ := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht_mem.1]
        exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
          ((continuous_const.sub continuous_id).continuousOn.prodMk
            ((continuousOn_memoryTerm hf hp₁ hf₀ hγ hv.1).mono (Icc_subset_Icc_right ht_mem.2)))
      have hg_cont_fn : ∀ w : ℝ → C₀(HeisenbergGroupN n, ℝ), ContinuousOn w (Icc 0 T) →
          ContinuousOn (fun s ↦ hg.compZeroAtInfty hp₂ hg₀ (w s)) (Icc 0 T) :=
        fun _ hw ↦ (continuous_compZeroAtInfty hg hp₂ hg₀).comp_continuousOn hw
      have hint_loc_u : IntervalIntegrable
          (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
            (hg.compZeroAtInfty hp₂ hg₀ (u s))) volume 0 R₀ := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht_mem.1]
        exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
          ((continuous_const.sub continuous_id).continuousOn.prodMk
            ((hg_cont_fn u hu.1).mono (Icc_subset_Icc_right ht_mem.2)))
      have hint_loc_v : IntervalIntegrable
          (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
            (hg.compZeroAtInfty hp₂ hg₀ (v s))) volume 0 R₀ := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht_mem.1]
        exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
          ((continuous_const.sub continuous_id).continuousOn.prodMk
            ((hg_cont_fn v hv.1).mono (Icc_subset_Icc_right ht_mem.2)))
      rw [duhamelOperator_def, duhamelOperator_def,
        show ∀ a b c d e : C₀(HeisenbergGroupN n, ℝ),
          (a + b + c) - (a + d + e) = (b - d) + (c - e) by intros; abel,
        ← intervalIntegral.integral_sub hint_mem_u hint_mem_v,
        ← intervalIntegral.integral_sub hint_loc_u hint_loc_v]
      have hmem_s : ∀ s ∈ Ioc t₀ R₀,
          ‖memoryTerm hf hp₁ hf₀ γ u s - memoryTerm hf hp₁ hf₀ γ v s‖ ≤
            2 * c₁ * ((s - t₀) ^ (1 - γ) / (1 - γ)) * M ^ (p₁ - 1) * R := by
        intro s hs
        have hs₀ : 0 ≤ s := ht₀.trans hs.1.le
        have hsT : s ≤ T := hs.2.trans ht_mem.2
        have hint_u := intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs₀ hsT hu.1
        have hint_v := intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs₀ hsT hv.1
        rw [memoryTerm_def, memoryTerm_def, ← intervalIntegral.integral_sub hint_u hint_v,
          ← intervalIntegral.integral_add_adjacent_intervals
            ((hint_u.sub hint_v).mono_set
              (by rw [uIcc_of_le ht₀, uIcc_of_le hs₀]; exact Icc_subset_Icc_right hs.1.le))
            ((hint_u.sub hint_v).mono_set
              (by rw [uIcc_of_le hs.1.le, uIcc_of_le hs₀]; exact Icc_subset_Icc_left ht₀))]
        have hzero_head : ∫ τ in (0 : ℝ)..t₀,
            (((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
              ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (v τ)) = 0 := by
          rw [intervalIntegral.integral_of_le ht₀]
          refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
          rw [heq0 ⟨hτ.1.le, hτ.2⟩, sub_self]
        rw [hzero_head, zero_add]
        let Len : ℝ := s - t₀
        have hLen : 0 < Len := sub_pos.mpr hs.1
        have hdom_τ : ∀ τ ∈ Ioc t₀ s,
            ‖((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
              ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (v τ)‖ ≤
              (s - τ) ^ (-γ) * (2 * c₁ * M ^ (p₁ - 1) * R) := by
          intro τ hτ
          have hτ_T : τ ∈ Icc 0 T := ⟨ht₀.trans hτ.1.le, hτ.2.trans hsT⟩
          have hτ_t1 : τ ∈ Icc t₀ t₁ := ⟨hτ.1.le, (hτ.2.trans hs.2).trans hR₀_mem.2⟩
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
          calc ‖hf.compZeroAtInfty hp₁ hf₀ (u τ) - hf.compZeroAtInfty hp₁ hf₀ (v τ)‖
              ≤ c₁ * ‖u τ - v τ‖ * (‖u τ‖ ^ (p₁ - 1) + ‖v τ‖ ^ (p₁ - 1)) :=
                hf.norm_compZeroAtInfty_sub_le hp₁ hf₀ (u τ) (v τ)
            _ ≤ c₁ * R * (M ^ (p₁ - 1) + M ^ (p₁ - 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hR_bdd τ hτ_t1) hf.1)
                  (add_le_add (Real.rpow_le_rpow (norm_nonneg _) (hub τ hτ_T) hp1_1)
                    (Real.rpow_le_rpow (norm_nonneg _) (hvb τ hτ_T) hp1_1))
                  (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                    (Real.rpow_nonneg (norm_nonneg _) _))
                  (mul_nonneg hf.1 hR)
            _ = 2 * c₁ * M ^ (p₁ - 1) * R := by ring
        have hint_τ : IntervalIntegrable
            (fun τ : ℝ ↦ (s - τ) ^ (-γ) * (2 * c₁ * M ^ (p₁ - 1) * R)) volume t₀ s := by
          have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-γ)) volume 0 (s - t₀) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -γ)
          have h2 : IntervalIntegrable (fun τ : ℝ ↦ (s - τ) ^ (-γ)) volume t₀ s := by
            simpa using (h1.comp_sub_left s).symm
          exact h2.mul_const (2 * c₁ * M ^ (p₁ - 1) * R)
        calc ‖∫ τ in t₀..s, (((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
              ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (v τ))‖
            ≤ ∫ τ in t₀..s, (s - τ) ^ (-γ) * (2 * c₁ * M ^ (p₁ - 1) * R) :=
              intervalIntegral.norm_integral_le_of_norm_le hs.1.le (Eventually.of_forall hdom_τ)
                hint_τ
          _ = 2 * c₁ * ((s - t₀) ^ (1 - γ) / (1 - γ)) * M ^ (p₁ - 1) * R := by
              have hcomp := intervalIntegral.integral_comp_sub_right
                (fun r : ℝ ↦ (Len - r) ^ (-γ) * (2 * c₁ * M ^ (p₁ - 1) * R)) t₀ (a := t₀) (b := s)
              simp only [sub_self] at hcomp
              have heq : ∫ τ in t₀..s, (s - τ) ^ (-γ) * (2 * c₁ * M ^ (p₁ - 1) * R) =
                  ∫ r in (0 : ℝ)..Len, (Len - r) ^ (-γ) * (2 * c₁ * M ^ (p₁ - 1) * R) := by
                rw [← hcomp]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
                dsimp [Len]; rw [show s - t₀ - (τ - t₀) = s - τ by ring]
              rw [heq, intervalIntegral.integral_mul_const,
                intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-γ)) Len,
                sub_self, sub_zero, integral_rpow (Or.inl (by linarith : -1 < -γ)),
                Real.zero_rpow (by linarith : -γ + 1 ≠ 0), sub_zero]
              have h1γ_eq : -γ + 1 = 1 - γ := by ring
              rw [h1γ_eq]; dsimp [Len]; ring
      have hmem_int : ‖∫ s in (0 : ℝ)..R₀,
          (heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s) (memoryTerm hf hp₁ hf₀ γ u s) -
            heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s) (memoryTerm hf hp₁ hf₀ γ v s))‖ ≤
          2 * c₁ * (δ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) * R := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hint_mem_u.sub hint_mem_v).mono_set
            (by rw [uIcc_of_le ht₀, uIcc_of_le ht_mem.1]; exact Icc_subset_Icc_right hR₀_mem.1))
          ((hint_mem_u.sub hint_mem_v).mono_set
            (by rw [uIcc_of_le hR₀_mem.1, uIcc_of_le ht_mem.1]; exact Icc_subset_Icc_left ht₀))]
        have hzero : ∫ s in (0 : ℝ)..t₀,
            (heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s) (memoryTerm hf hp₁ hf₀ γ u s) -
              heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                (memoryTerm hf hp₁ hf₀ γ v s)) = 0 := by
          rw [intervalIntegral.integral_of_le ht₀]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          have hmem_eq : memoryTerm hf hp₁ hf₀ γ u s = memoryTerm hf hp₁ hf₀ γ v s := by
            rw [memoryTerm_def, memoryTerm_def]
            refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
            rw [uIcc_of_le hs.1.le] at hτ
            rw [heq0 ⟨hτ.1, hτ.2.trans hs.2⟩]
          rw [hmem_eq, sub_self]
        rw [hzero, zero_add]
        let LenR : ℝ := R₀ - t₀
        have hLenR_nn : 0 ≤ LenR := sub_nonneg.mpr hR₀_mem.1
        have hdom_s : ∀ s ∈ Ioc t₀ R₀,
            ‖heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s) (memoryTerm hf hp₁ hf₀ γ u s) -
              heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                (memoryTerm hf hp₁ hf₀ γ v s)‖ ≤
              (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * (s - t₀) ^ (1 - γ) := by
          intro s hs
          rw [← map_sub]
          calc ‖heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                (memoryTerm hf hp₁ hf₀ γ u s - memoryTerm hf hp₁ hf₀ γ v s)‖
              ≤ ‖memoryTerm hf hp₁ hf₀ γ u s - memoryTerm hf hp₁ hf₀ γ v s‖ :=
                norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (R₀ - s) _
            _ ≤ 2 * c₁ * ((s - t₀) ^ (1 - γ) / (1 - γ)) * M ^ (p₁ - 1) * R := hmem_s s hs
            _ = (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * (s - t₀) ^ (1 - γ) := by ring
        have hint_s : IntervalIntegrable
            (fun s : ℝ ↦ (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * (s - t₀) ^ (1 - γ))
            volume t₀ R₀ := by
          simpa using
            ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R₀ - t₀)
              (by linarith : -1 < 1 - γ)).comp_sub_right t₀).const_mul
              (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ))
        calc ‖∫ s in t₀..R₀,
              (heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s) (memoryTerm hf hp₁ hf₀ γ u s) -
                heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                  (memoryTerm hf hp₁ hf₀ γ v s))‖
            ≤ ∫ s in t₀..R₀, (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * (s - t₀) ^ (1 - γ) :=
              intervalIntegral.norm_integral_le_of_norm_le hR₀_mem.1 (Eventually.of_forall hdom_s)
                hint_s
          _ = (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * (LenR ^ (2 - γ) / (2 - γ)) := by
              rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_comp_sub_right (fun r : ℝ ↦ r ^ (1 - γ)) t₀,
                sub_self, integral_rpow (Or.inl (by linarith : -1 < 1 - γ)),
                Real.zero_rpow (by linarith : 1 - γ + 1 ≠ 0), sub_zero]
              have h12 : 1 - γ + 1 = 2 - γ := by ring
              rw [h12]
          _ ≤ 2 * c₁ * (δ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) * R := by
              have hLen_le : LenR ≤ δ := by dsimp [LenR]; linarith [hR₀_mem.2, ht₁_sub]
              have hpow_le : LenR ^ (2 - γ) ≤ δ ^ (2 - γ) :=
                Real.rpow_le_rpow hLenR_nn hLen_le h2γ.le
              have hcM : 0 ≤ 2 * c₁ * M ^ (p₁ - 1) * R :=
                mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hf.1) (Real.rpow_nonneg hM _)) hR
              calc (2 * c₁ * M ^ (p₁ - 1) * R / (1 - γ)) * (LenR ^ (2 - γ) / (2 - γ))
                  = (2 * c₁ * M ^ (p₁ - 1) * R) * (LenR ^ (2 - γ) / ((1 - γ) * (2 - γ))) := by
                    field_simp [h1γ.ne', h2γ.ne']
                _ ≤ (2 * c₁ * M ^ (p₁ - 1) * R) * (δ ^ (2 - γ) / ((1 - γ) * (2 - γ))) :=
                    mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_right hpow_le (mul_pos h1γ h2γ).le) hcM
                _ = 2 * c₁ * (δ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) * R := by ring
      have hloc_int : ‖∫ s in (0 : ℝ)..R₀,
          (heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s) (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
            heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
              (hg.compZeroAtInfty hp₂ hg₀ (v s)))‖ ≤
          2 * c₂ * δ * M ^ (p₂ - 1) * R := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hint_loc_u.sub hint_loc_v).mono_set
            (by rw [uIcc_of_le ht₀, uIcc_of_le ht_mem.1]; exact Icc_subset_Icc_right hR₀_mem.1))
          ((hint_loc_u.sub hint_loc_v).mono_set
            (by rw [uIcc_of_le hR₀_mem.1, uIcc_of_le ht_mem.1]; exact Icc_subset_Icc_left ht₀))]
        have hzero : ∫ s in (0 : ℝ)..t₀,
            (heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
              (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
              heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                (hg.compZeroAtInfty hp₂ hg₀ (v s))) = 0 := by
          rw [intervalIntegral.integral_of_le ht₀]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          rw [heq0 ⟨hs.1.le, hs.2⟩, sub_self]
        rw [hzero, zero_add]
        have hdom_s : ∀ s ∈ Ioc t₀ R₀,
            ‖heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
              (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
              heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                (hg.compZeroAtInfty hp₂ hg₀ (v s))‖ ≤
              2 * c₂ * M ^ (p₂ - 1) * R := by
          intro s hs
          have hs_T : s ∈ Icc 0 T := ⟨ht₀.trans hs.1.le, hs.2.trans ht_mem.2⟩
          have hs_t1 : s ∈ Icc t₀ t₁ := ⟨hs.1.le, hs.2.trans hR₀_mem.2⟩
          rw [← map_sub]
          calc ‖heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                (hg.compZeroAtInfty hp₂ hg₀ (u s) - hg.compZeroAtInfty hp₂ hg₀ (v s))‖
              ≤ ‖hg.compZeroAtInfty hp₂ hg₀ (u s) - hg.compZeroAtInfty hp₂ hg₀ (v s)‖ :=
                norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (R₀ - s) _
            _ ≤ c₂ * ‖u s - v s‖ * (‖u s‖ ^ (p₂ - 1) + ‖v s‖ ^ (p₂ - 1)) :=
                hg.norm_compZeroAtInfty_sub_le hp₂ hg₀ (u s) (v s)
            _ ≤ c₂ * R * (M ^ (p₂ - 1) + M ^ (p₂ - 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hR_bdd s hs_t1) hg.1)
                  (add_le_add (Real.rpow_le_rpow (norm_nonneg _) (hub s hs_T) hp2_1)
                    (Real.rpow_le_rpow (norm_nonneg _) (hvb s hs_T) hp2_1))
                  (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                    (Real.rpow_nonneg (norm_nonneg _) _))
                  (mul_nonneg hg.1 hR)
            _ = 2 * c₂ * M ^ (p₂ - 1) * R := by ring
        calc ‖∫ s in t₀..R₀,
              (heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
                heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                  (hg.compZeroAtInfty hp₂ hg₀ (v s)))‖
            ≤ ∫ _ in t₀..R₀, (2 * c₂ * M ^ (p₂ - 1) * R : ℝ) :=
              intervalIntegral.norm_integral_le_of_norm_le hR₀_mem.1 (Eventually.of_forall hdom_s)
                intervalIntegrable_const
          _ = (R₀ - t₀) * (2 * c₂ * M ^ (p₂ - 1) * R) := by simp; ring
          _ ≤ δ * (2 * c₂ * M ^ (p₂ - 1) * R) :=
              mul_le_mul_of_nonneg_right (by linarith [hR₀_mem.2, ht₁_sub])
                (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hg.1) (Real.rpow_nonneg hM _)) hR)
          _ = 2 * c₂ * δ * M ^ (p₂ - 1) * R := by ring
      have hδ_pow : δ ^ (2 - γ) ≤ δ := by
        calc δ ^ (2 - γ) ≤ δ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
          _ = δ := Real.rpow_one δ
      have hc₁ : 0 ≤ c₁ := hf.1
      have hcoeff : 2 * c₁ * (δ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
          2 * c₂ * δ * M ^ (p₂ - 1) ≤ δ * L := by
        have h1 : 2 * c₁ * (δ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) ≤
            2 * c₁ * (δ / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) := by
          gcongr
        dsimp [L]
        ring_nf at h1 ⊢
        linarith [mul_nonneg hδ.le (zero_le_one : (0 : ℝ) ≤ 1)]
      calc ‖(∫ s in (0 : ℝ)..R₀,
              (heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s) (memoryTerm hf hp₁ hf₀ γ u s) -
                heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s) (memoryTerm hf hp₁ hf₀ γ v s))) +
            (∫ s in (0 : ℝ)..R₀,
              (heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
                heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                  (hg.compZeroAtInfty hp₂ hg₀ (v s))))‖
          ≤ ‖∫ s in (0 : ℝ)..R₀,
              (heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s) (memoryTerm hf hp₁ hf₀ γ u s) -
                heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s) (memoryTerm hf hp₁ hf₀ γ v s))‖ +
            ‖∫ s in (0 : ℝ)..R₀,
              (heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                (hg.compZeroAtInfty hp₂ hg₀ (u s)) -
                heisenbergHeatSemigroupZeroAtInfty n hn (R₀ - s)
                  (hg.compZeroAtInfty hp₂ hg₀ (v s)))‖ := norm_add_le _ _
        _ ≤ (2 * c₁ * (δ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
              2 * c₂ * δ * M ^ (p₂ - 1)) * R := by linarith
        _ ≤ (δ * L) * R := mul_le_mul_of_nonneg_right hcoeff hR
        _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_right hδL hR
    have hR_zero : R = 0 := by linarith
    intro t ht
    rcases le_total t t₀ with htt₀ | ht₀t
    · exact heq0 ⟨ht.1, htt₀⟩
    · have ht_norm : ‖u t - v t‖ = 0 := le_antisymm ((hR_bdd t ⟨ht₀t, ht.2⟩).trans hR_zero.le)
        (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp ht_norm)
  have hind : ∀ k : ℕ, EqOn u v (Icc 0 (min ((k : ℝ) * δ) T)) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have ht0 : t = 0 := by simp at ht; linarith [ht.1, ht.2]
      subst ht0
      rw [hu.2 0 ⟨le_rfl, hT.le⟩, hv.2 0 ⟨le_rfl, hT.le⟩]
      simp [duhamelOperator_def]
    | succ k ih =>
      have hk_nn : 0 ≤ min ((k : ℝ) * δ) T := le_min (mul_nonneg (Nat.cast_nonneg k) hδ.le) hT.le
      have hk_le : min ((k : ℝ) * δ) T ≤ T := min_le_right _ _
      have hmin_eq : min (min ((k : ℝ) * δ) T + δ) T = min (((k + 1 : ℕ) : ℝ) * δ) T := by
        push_cast
        rw [← min_add_add_right, min_assoc, min_eq_right (by linarith : T ≤ T + δ)]
        congr 1; ring
      rw [← hmin_eq]
      exact hstep (min ((k : ℝ) * δ) T) hk_nn hk_le ih
  obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
  have hkT : T ≤ (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk |>.le
  have hfull : min ((k : ℝ) * δ) T = T := min_eq_right hkT
  simpa [hfull] using hind k

end MildSolutions

end Papers.arxiv_2507_16411
