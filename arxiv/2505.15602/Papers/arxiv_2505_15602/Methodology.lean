module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2505_15602.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# GPI-PINN and GPI-CBU Methodology, Loss Functionals, and Gradient Updates

Formalization of Section 3 (`\label{sec:pinn}`, Algorithm 1 `\label{Algo1}`) and Section 4
(`\label{sec:cbu}`, Algorithm 2 `\label{Algo2}`) of Patrick Cheridito, Jean-Loup Dupret, and
Donatien Hainaut, *"Deep Learning for Continuous-Time Stochastic Control with Jumps"*
(`arXiv:2505.15602v3`), proved under standard Lean axioms. Section 5 MAE evaluation metrics
are provided in `Papers.arxiv_2505_15602.GpiMetrics`.

## Main declarations

* Expectation-free operator bridge and $J$-sample empirical jump-averaged Hamiltonian:
  `gpiPinnExtFreeHam`, `gpiPinnExtFreeHam_jumpCtrlG`, `gpiPinnExtFreeHam_jumpCtrlG_one`,
  `val_sub_jumpCtrlG_eq`, `gpiPinnEmpExtHam`, `integral_gpiPinnEmpExtHam_eq_integral`,
  `integral_gpiPinnEmpExtHam_jumpCtrlCalG_eq`, `hasGradientAt_gpiPinnEmpExtHam_theta`,
  `gradient_gpiPinnEmpExtHam_theta`, `hasGradientAt_gpiPinnEmpExtHam_phi`,
  `gradient_gpiPinnEmpExtHam_phi`.
* GPI-PINN population and $M_1 \times J$ empirical losses with proportionality factors
  $(\xi_1, \xi_2)$ and multi-step Hilbert-space updates: `gpiPinn1ValuePopLoss`,
  `gpiPinn1ValuePopLoss_eq_zero_iff`, `gpiPinn1CtrlPopLoss`,
  `gpiPinn1CtrlPopLoss_le_of_pointwise_max`, `gpiPinn1CtrlPopLoss_jumpCtrl_le_of_pointwise_max`,
  `gpiPinn1ValueEmpLoss`, `gpiPinn1CtrlEmpLoss`, `gradient_gpiPinn1ValueEmpLoss`,
  `gpiPinn1ThetaStep`, `gpiPinn1_theta_update_eq`, `gpiPinn1_theta_iterate_update_eq`,
  `gradient_gpiPinn1CtrlEmpLoss`, `gpiPinn1PhiStep`, `gpiPinn1_phi_update_eq`,
  `gpiPinn1_phi_iterate_update_eq`.
* GPI-CBU recursive losses with scaling factor $\zeta$ and proportionality factors
  $(\xi_1, \xi_2)$, third-derivative-free inner updates with fixed target weights
  $\theta^{(k)}_0$, $i = 0$ reduction to $\zeta \mathcal{G}$, and Fubini equivalence:
  `gpiPinn2ValuePopLoss`, `gpiPinn2ValueEmpLoss`, `gradient_gpiPinn2ValueEmpLoss`,
  `gradient_gpiPinn2ValueEmpLoss_at_current`, `gradient_gpiPinn2ValueEmpLoss_jumpCtrlG_at_current`,
  `gpiPinn2ThetaStep`, `gpiPinn2ThetaStep_jumpCtrlG_at_current`, `gpiPinn2_theta_update_eq`,
  `gpiPinn2_theta_iterate_update_eq`, `gpiPinn2_theta_update_at_current_eq`,
  `gpiPinn2_theta_update_jumpCtrlG_at_current_eq`, `gpiPinn2CtrlPopLoss`,
  `gpiPinn2_ctrlPopLoss_eq_gpiPinn1_ctrlPopLoss`, `gpiPinn2_ctrlPopLoss_jumpCtrl_eq`,
  `gpiPinn2CtrlEmpLoss`, `gpiPinn1CtrlEmpLoss_one_eq_gpiPinn2CtrlEmpLoss`,
  `gradient_gpiPinn2CtrlEmpLoss`, `gpiPinn2PhiStep`, `gpiPinn2_phi_update_eq`,
  `gpiPinn2_phi_iterate_update_eq`.

## Source correspondence

* `GPI2.tex`:
  * Section 3: `gpiPinn1ValuePopLoss`,
    `gpiPinn1ValuePopLoss_nonneg`, `gpiPinn1ValuePopLoss_eq_zero_iff`, `gpiPinn1CtrlPopLoss`,
    `gpiPinn1CtrlPopLoss_le_iff`, `gpiPinn1CtrlPopLoss_le_of_ae_max`,
    `gpiPinn1CtrlPopLoss_le_of_pointwise_max`, `gpiPinn1CtrlPopLoss_jumpCtrl_le_of_ae_max`,
    `gpiPinn1CtrlPopLoss_jumpCtrl_le_of_pointwise_max`.
  * Section 3: `gpiPinnEmpExtHam`,
    `integral_gpiPinnEmpExtHam_eq_integral`, `integral_gpiPinnEmpExtHam_jumpCtrlCalG_eq`,
    `hasGradientAt_gpiPinnEmpExtHam_theta`, `gradient_gpiPinnEmpExtHam_theta`,
    `hasGradientAt_gpiPinnEmpExtHam_phi`, `gradient_gpiPinnEmpExtHam_phi`,
    `gpiPinn1ValueEmpLoss`, `gpiPinn1ValueEmpLoss_nonneg`, `gpiPinn1ValueEmpLoss_eq_zero_iff`,
    `gpiPinn1CtrlEmpLoss`.
  * Section 3: `gradient_gpiPinn1ValueEmpLoss`,
    `gpiPinn1ThetaStep`, `gpiPinn1ThetaStep_expanded`, `gpiPinn1_theta_update_eq`,
    `gpiPinn1_theta_iterate_update_eq`, `gradient_gpiPinn1CtrlEmpLoss`, `gpiPinn1PhiStep`,
    `gpiPinn1PhiStep_expanded`, `gpiPinn1_phi_update_eq`, `gpiPinn1_phi_iterate_update_eq`.
  * Section 4: `gpiPinnExtFreeHam`, `gpiPinnExtFreeHam_add_val`,
    `val_sub_eq_neg_gpiPinnExtFreeHam`, `gpiPinnExtFreeHam_jumpCtrlG`,
    `gpiPinnExtFreeHam_jumpCtrlG_one`, `val_sub_jumpCtrlG_eq`, `gpiPinn2ValuePopLoss`,
    `gpiPinn2ValuePopLoss_nonneg`, `gpiPinn2ValueEmpLoss`, `gpiPinn2ValueEmpLoss_nonneg`,
    `gradient_gpiPinn2ValueEmpLoss`, `gradient_gpiPinn2ValueEmpLoss_at_current`,
    `gradient_gpiPinn2ValueEmpLoss_jumpCtrlG_at_current`, `gpiPinn2ThetaStep`,
    `gpiPinn2ThetaStep_jumpCtrlG_at_current`, `gpiPinn2_theta_update_eq`,
    `gpiPinn2_theta_iterate_update_eq`, `gpiPinn2_theta_update_at_current_eq`,
    `gpiPinn2_theta_update_jumpCtrlG_at_current_eq`.
  * Section 4:
    `gpiPinn2CtrlPopLoss`, `gpiPinn2_ctrlPopLoss_eq_gpiPinn1_ctrlPopLoss`,
    `gpiPinn2_ctrlPopLoss_jumpCtrl_eq`, `gpiPinn2CtrlEmpLoss`,
    `gpiPinn1CtrlEmpLoss_one_eq_gpiPinn2CtrlEmpLoss`, `gradient_gpiPinn2CtrlEmpLoss`,
    `gpiPinn2PhiStep`, `gpiPinn2_phi_update_eq`, `gpiPinn2_phi_iterate_update_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped Gradient

/-! ### Private gradient and Bochner sum helpers -/

section Helpers

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma hasGradientAt_const' (c : ℝ) (x : F) : HasGradientAt (fun _ : F ↦ c) 0 x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const c x

private lemma hasGradientAt_add {f g : F → ℝ} {f' g' x : F}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub {f g : F → ℝ} {f' g' x : F}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_const_mul {f : F → ℝ} {f' x : F} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_mul c

private lemma hasGradientAt_sum {ι : Type*} (s : Finset ι) {f : ι → F → ℝ} {f' : ι → F} {x : F}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt

private lemma hasGradientAt_sq {f : F → ℝ} {f' x : F} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ (f y) ^ 2) ((2 * f x) • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (by simpa using hasDerivAt_pow 2 (f x) :
    HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * f x) (f x)).comp_hasFDerivAt x hf.hasFDerivAt

private lemma hasGradientAt_sub_const_sq {f : F → ℝ} {f' x : F} (c : ℝ)
    (hf : HasGradientAt f f' x) : HasGradientAt (fun y ↦ (f y - c) ^ 2) ((2 * (f x - c)) • f') x :=
  hasGradientAt_sq (by simpa using hasGradientAt_sub hf (hasGradientAt_const' c x))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hIntS, hEqS⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hIntA := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hIntA.add hIntS, by rw [integral_add hIntA hIntS, hEqS]⟩

end Helpers

/-! ### Expectation-Free Operator Increment and Empirical Jump Averaging -/

section ExtFreeHam

variable {d : ℕ} {E A : Type*}
  (G : ℝ → EuclideanSpace ℝ (Fin d) → E → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)

/-- Expectation-free Bellman increment $G(t, x, z, v, a) - v(t, x)$ associated with an
expectation-free target operator $G$. For $G = G_\zeta$, this equals $\zeta \mathcal{G}$. -/
def gpiPinnExtFreeHam (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : E)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (a : A) : ℝ := G t x z v a - v (t, x)

theorem gpiPinnExtFreeHam_def :
    gpiPinnExtFreeHam G = fun t x z v a ↦ G t x z v a - v (t, x) := by
  ext t x z v a; rw [gpiPinnExtFreeHam]

@[simp, grind =]
theorem gpiPinnExtFreeHam_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : E)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (a : A) :
    gpiPinnExtFreeHam G t x z v a = G t x z v a - v (t, x) := by rw [gpiPinnExtFreeHam]

/-- Adding $v(t, x)$ to `gpiPinnExtFreeHam G` recovers $G(t, x, z, v, a)$. -/
theorem gpiPinnExtFreeHam_add_val (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : E)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (a : A) :
    gpiPinnExtFreeHam G t x z v a + v (t, x) = G t x z v a := sub_add_cancel _ _

/-- Subtracting $G(t, x, z, v, a)$ from $v(t, x)$ yields `-gpiPinnExtFreeHam G`. -/
theorem val_sub_eq_neg_gpiPinnExtFreeHam (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : E)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (a : A) :
    v (t, x) - G t x z v a = -gpiPinnExtFreeHam G t x z v a := by rw [gpiPinnExtFreeHam_apply]; ring

end ExtFreeHam

section ExtFreeHamJumpCtrl

variable {d k : ℕ} {E A : Type*}
  (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
  (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (γ : ℝ → EuclideanSpace ℝ (Fin d) → E → A → EuclideanSpace ℝ (Fin d))

/-- Specialization of `gpiPinnExtFreeHam` to `jumpCtrlG` with scaling factor $\zeta \in \mathbb{R}$
yields $\zeta \cdot \mathcal{G}(t, x, z, v, a)$. -/
theorem gpiPinnExtFreeHam_jumpCtrlG (ζ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : E)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (a : A) :
    gpiPinnExtFreeHam (fun t' x' z' v' a' ↦ jumpCtrlG f β σ lam γ ζ v' t' x' z' a') t x z v a =
      ζ * jumpCtrlCalG f β σ lam γ v t x z a := by
  rw [gpiPinnExtFreeHam_apply, jumpCtrlG_sub_eq]

/-- At unit scaling $\zeta = 1$, `gpiPinnExtFreeHam` applied to `jumpCtrlG` recovers `jumpCtrlCalG`
identically. -/
theorem gpiPinnExtFreeHam_jumpCtrlG_one (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : E)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (a : A) :
    gpiPinnExtFreeHam (fun t' x' z' v' a' ↦ jumpCtrlG f β σ lam γ 1 v' t' x' z' a') t x z v a =
      jumpCtrlCalG f β σ lam γ v t x z a := by
  rw [gpiPinnExtFreeHam_jumpCtrlG, one_mul]

/-- Subtracting $G_\zeta(t, x, z, v, a)$ from $v(t, x)$ yields
$-\zeta \mathcal{G}(t, x, z, v, a)$. -/
theorem val_sub_jumpCtrlG_eq (ζ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : E)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (a : A) :
    v (t, x) - jumpCtrlG f β σ lam γ ζ v t x z a =
      -(ζ * jumpCtrlCalG f β σ lam γ v t x z a) := by
  rw [jumpCtrlG_eq_add_jumpCtrlCalG]; ring

end ExtFreeHamJumpCtrl

section EmpExtHam

variable {d : ℕ} {E A Θ Φ : Type*}
  (𝒢 : ℝ → EuclideanSpace ℝ (Fin d) → E → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
  (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A) (J : ℕ)

/-- Empirical $J$-sample jump-averaged extended Hamiltonian $\widehat{\mathcal{H}}(t, x, \theta,
\phi) := \frac{1}{J}\sum_{j=1}^{J} \mathcal{G}(t, x, z_j, V_\theta, \alpha_\phi(t, x))$. -/
def gpiPinnEmpExtHam (zBatch : Fin J → E) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (θ : Θ) (φ : Φ) : ℝ :=
  (1 / (J : ℝ)) * ∑ j : Fin J, 𝒢 t x (zBatch j) (V θ) (α φ (t, x))

theorem gpiPinnEmpExtHam_def (zBatch : Fin J → E) : gpiPinnEmpExtHam 𝒢 V α J zBatch =
    fun t x θ φ ↦ (1 / (J : ℝ)) * ∑ j : Fin J, 𝒢 t x (zBatch j) (V θ) (α φ (t, x)) := by
  ext t x θ φ; rw [gpiPinnEmpExtHam]

@[simp, grind =]
theorem gpiPinnEmpExtHam_apply (zBatch : Fin J → E) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (θ : Θ) (φ : Φ) : gpiPinnEmpExtHam 𝒢 V α J zBatch t x θ φ =
      (1 / (J : ℝ)) * ∑ j : Fin J, 𝒢 t x (zBatch j) (V θ) (α φ (t, x)) := by
  rw [gpiPinnEmpExtHam]

/-- Unbiasedness of $\widehat{\mathcal{H}}(t, x, \theta, \phi)$: for $J > 0$ jump samples with
marginal law $\mu_Z$, its expectation equals $\int \mathcal{G}\,d\mu_Z$. -/
theorem integral_gpiPinnEmpExtHam_eq_integral {Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) (μZ : Measure E) (Z : Ω → Fin J → E) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (θ : Θ) (φ : Φ) (hJ : 0 < J) (hMeas : ∀ j : Fin J, AEMeasurable (fun ω ↦ Z ω j) P)
    (hLaw : ∀ j : Fin J, Measure.map (fun ω ↦ Z ω j) P = μZ)
    (hInt : Integrable (fun z ↦ 𝒢 t x z (V θ) (α φ (t, x))) μZ) :
    (∫ ω, gpiPinnEmpExtHam 𝒢 V α J (Z ω) t x θ φ ∂P) =
      ∫ z, 𝒢 t x z (V θ) (α φ (t, x)) ∂μZ := by
  have hIntJ : ∀ j : Fin J, Integrable (fun ω ↦ 𝒢 t x (Z ω j) (V θ) (α φ (t, x))) P := fun j ↦ by
    have hMap : Integrable (fun z ↦ 𝒢 t x z (V θ) (α φ (t, x)))
        (Measure.map (fun ω ↦ Z ω j) P) := (hLaw j).symm ▸ hInt
    exact (integrable_map_measure hMap.aestronglyMeasurable (hMeas j)).mp hMap
  have hEqJ : ∀ j : Fin J, (∫ ω, 𝒢 t x (Z ω j) (V θ) (α φ (t, x)) ∂P) =
      ∫ z, 𝒢 t x z (V θ) (α φ (t, x)) ∂μZ := fun j ↦ by
    have hAsm : AEStronglyMeasurable (fun z ↦ 𝒢 t x z (V θ) (α φ (t, x)))
        (Measure.map (fun ω ↦ Z ω j) P) := (hLaw j).symm ▸ hInt.aestronglyMeasurable
    exact (integral_map (hMeas j) hAsm).symm.trans (by rw [hLaw j])
  simp_rw [gpiPinnEmpExtHam_apply]
  rw [integral_const_mul, (integral_finset_sum_real Finset.univ fun j _ ↦ hIntJ j).2]
  simp_rw [hEqJ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNe : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  field_simp [hNe]

end EmpExtHam

/-- Unbiasedness of $\widehat{\mathcal{H}}(t, x, \theta, \phi)$ for `jumpCtrlCalG`: under $J > 0$
jump samples with marginal law $\mu_Z$, its expectation equals `jumpCtrlExtHamiltonian`. -/
theorem integral_gpiPinnEmpExtHam_jumpCtrlCalG_eq {d k : ℕ} {E A Θ Φ Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω] (P : Measure Ω) (μZ : Measure E)
    [IsProbabilityMeasure μZ] (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → E → A → EuclideanSpace ℝ (Fin d))
    (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)
    (J : ℕ) (Z : Ω → Fin J → E) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (θ : Θ) (φ : Φ)
    (hJ : 0 < J) (hMeas : ∀ j : Fin J, AEMeasurable (fun ω ↦ Z ω j) P)
    (hLaw : ∀ j : Fin J, Measure.map (fun ω ↦ Z ω j) P = μZ)
    (hIntDiff : Integrable (fun z ↦ jumpCtrlJumpDiff γ (V θ) t x z (α φ (t, x))) μZ) :
    (∫ ω, gpiPinnEmpExtHam (fun t' x' z' v' a' ↦ jumpCtrlCalG f β σ lam γ v' t' x' z' a')
        V α J (Z ω) t x θ φ ∂P) =
      jumpCtrlExtHamiltonian μZ f β σ lam γ (V θ) t x (α φ (t, x)) := by
  have hCalGInt : Integrable (fun z ↦ jumpCtrlCalG f β σ lam γ (V θ) t x z (α φ (t, x))) μZ := by
    have hEq : (fun z ↦ jumpCtrlCalG f β σ lam γ (V θ) t x z (α φ (t, x))) =
        fun z ↦ (jumpCtrlTimeDeriv (V θ) t x + f t x (α φ (t, x)) +
          jumpCtrlDiffusionOp β σ (V θ) t x (α φ (t, x))) +
          lam t x (α φ (t, x)) * jumpCtrlJumpDiff γ (V θ) t x z (α φ (t, x)) := by
      ext z; rw [jumpCtrlCalG_apply]
    rw [hEq]; exact (integrable_const _).add (hIntDiff.const_mul _)
  rw [integral_gpiPinnEmpExtHam_eq_integral _ V α J P μZ Z t x θ φ hJ hMeas hLaw hCalGInt]
  exact integral_jumpCtrlCalG_eq_jumpCtrlExtHamiltonian μZ f β σ lam γ (V θ) t x
    (α φ (t, x)) hIntDiff

/-! ### GPI-PINN Population and Empirical Losses -/

section GpiPinn1Pop

variable {d : ℕ} {A Θ Φ : Type*}
  (ℋ : ℝ → EuclideanSpace ℝ (Fin d) → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
  (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
  (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
  (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)

/-- GPI-PINN population value loss $\mathscr{L}_1(\theta, \phi) = \xi_1 \int \mathcal{H}^2\,d\mu +
\xi_2 \int (V_\theta(T, x) - F(x))^2\,d\nu$ with proportionality factors $\xi_1, \xi_2$. -/
def gpiPinn1ValuePopLoss (ξ₁ ξ₂ : ℝ) (θ : Θ) (φ : Φ) : ℝ :=
  ξ₁ * (∫ p, (ℋ p.1 p.2 (V θ) (α φ p)) ^ 2 ∂μ) + ξ₂ * ∫ x, (V θ (T, x) - F x) ^ 2 ∂ν

theorem gpiPinn1ValuePopLoss_def (ξ₁ ξ₂ : ℝ) : gpiPinn1ValuePopLoss ℋ F T μ ν V α ξ₁ ξ₂ =
    fun θ φ ↦
      ξ₁ * (∫ p, (ℋ p.1 p.2 (V θ) (α φ p)) ^ 2 ∂μ) + ξ₂ * ∫ x, (V θ (T, x) - F x) ^ 2 ∂ν := by
  ext θ φ; rw [gpiPinn1ValuePopLoss]

@[simp, grind =]
theorem gpiPinn1ValuePopLoss_apply (ξ₁ ξ₂ : ℝ) (θ : Θ) (φ : Φ) :
    gpiPinn1ValuePopLoss ℋ F T μ ν V α ξ₁ ξ₂ θ φ =
      ξ₁ * (∫ p, (ℋ p.1 p.2 (V θ) (α φ p)) ^ 2 ∂μ) + ξ₂ * ∫ x, (V θ (T, x) - F x) ^ 2 ∂ν := by
  rw [gpiPinn1ValuePopLoss]

/-- Nonnegativity of the GPI-PINN population value loss $\mathscr{L}_1(\theta, \phi) \ge 0$
whenever $\xi_1 \ge 0$ and $\xi_2 \ge 0$. -/
theorem gpiPinn1ValuePopLoss_nonneg (ξ₁ ξ₂ : ℝ) (θ : Θ) (φ : Φ) (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) :
    0 ≤ gpiPinn1ValuePopLoss ℋ F T μ ν V α ξ₁ ξ₂ θ φ :=
  add_nonneg (mul_nonneg hξ₁ (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg hξ₂ (integral_nonneg fun _ ↦ sq_nonneg _))

/-- For strictly positive weights $\xi_1, \xi_2 > 0$ and integrable squared residuals,
$\mathscr{L}_1(\theta, \phi) = 0$ iff the extended Hamiltonian residual vanishes $\mu$-a.e. and
$V_\theta(T, x) = F(x)$ holds $\nu$-a.e. -/
theorem gpiPinn1ValuePopLoss_eq_zero_iff (ξ₁ ξ₂ : ℝ) (θ : Θ) (φ : Φ)
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hInt₁ : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (ℋ p.1 p.2 (V θ) (α φ p)) ^ 2) μ)
    (hInt₂ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (V θ (T, x) - F x) ^ 2) ν) :
    gpiPinn1ValuePopLoss ℋ F T μ ν V α ξ₁ ξ₂ θ φ = 0 ↔
      (∀ᵐ p ∂μ, ℋ p.1 p.2 (V θ) (α φ p) = 0) ∧ (∀ᵐ x ∂ν, V θ (T, x) = F x) := by
  rw [gpiPinn1ValuePopLoss_apply,
    add_eq_zero_iff_of_nonneg (mul_nonneg hξ₁.le (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg hξ₂.le (integral_nonneg fun _ ↦ sq_nonneg _)),
    mul_eq_zero, or_iff_right hξ₁.ne', mul_eq_zero, or_iff_right hξ₂.ne',
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hInt₁,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hInt₂]
  exact and_congr (by simp [EventuallyEq]) (by simp [EventuallyEq, sub_eq_zero])

/-- Population control loss $\mathscr{L}_2(\theta, \phi) := -\int \mathcal{H}\,d\mu$. -/
def gpiPinn1CtrlPopLoss (θ : Θ) (φ : Φ) : ℝ := -∫ p, ℋ p.1 p.2 (V θ) (α φ p) ∂μ

theorem gpiPinn1CtrlPopLoss_def :
    gpiPinn1CtrlPopLoss ℋ μ V α = fun θ φ ↦ -∫ p, ℋ p.1 p.2 (V θ) (α φ p) ∂μ := by
  ext θ φ; rw [gpiPinn1CtrlPopLoss]

@[simp, grind =]
theorem gpiPinn1CtrlPopLoss_apply (θ : Θ) (φ : Φ) :
    gpiPinn1CtrlPopLoss ℋ μ V α θ φ = -∫ p, ℋ p.1 p.2 (V θ) (α φ p) ∂μ := by
  rw [gpiPinn1CtrlPopLoss]

/-- Minimizing $\mathscr{L}_2(\theta, \phi)$ matches maximizing $\int \mathcal{H}\,d\mu$. -/
theorem gpiPinn1CtrlPopLoss_le_iff (θ : Θ) (φStar φ : Φ) :
    gpiPinn1CtrlPopLoss ℋ μ V α θ φStar ≤ gpiPinn1CtrlPopLoss ℋ μ V α θ φ ↔
      (∫ p, ℋ p.1 p.2 (V θ) (α φ p) ∂μ) ≤ ∫ p, ℋ p.1 p.2 (V θ) (α φStar p) ∂μ := by
  rw [gpiPinn1CtrlPopLoss_apply, gpiPinn1CtrlPopLoss_apply, neg_le_neg_iff]

end GpiPinn1Pop

/-- `μ`-a.e. maximization of $H(t, x, V_\theta, \cdot)$ implies global minimization of
$\mathscr{L}_2(\theta, \cdot)$. -/
theorem gpiPinn1CtrlPopLoss_le_of_ae_max {d : ℕ} {A Θ Φ : Type*}
    (dtV : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (H ℋ : ℝ → EuclideanSpace ℝ (Fin d) → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
    (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)
    (θ : Θ) (φStar φ : Φ)
    (hExt : ∀ᵐ p ∂μ, ∀ a, ℋ p.1 p.2 (V θ) a = dtV (V θ) p.1 p.2 + H p.1 p.2 (V θ) a)
    (hMax : ∀ᵐ p ∂μ, H p.1 p.2 (V θ) (α φ p) ≤ H p.1 p.2 (V θ) (α φStar p))
    (hInt : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ℋ p.1 p.2 (V θ) (α φ p)) μ)
    (hIntStar : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ℋ p.1 p.2 (V θ) (α φStar p)) μ) :
    gpiPinn1CtrlPopLoss ℋ μ V α θ φStar ≤ gpiPinn1CtrlPopLoss ℋ μ V α θ φ := by
  rw [gpiPinn1CtrlPopLoss_le_iff]
  refine integral_mono_ae hInt hIntStar (hExt.mp (hMax.mono fun p hp he ↦ ?_))
  dsimp only; rw [he (α φ p), he (α φStar p)]; linarith

/-- Pointwise maximization of $H(t, x, V_\theta, \cdot)$ implies global minimization of
$\mathscr{L}_2(\theta, \cdot)$. -/
theorem gpiPinn1CtrlPopLoss_le_of_pointwise_max {d : ℕ} {A Θ Φ : Type*}
    (dtV : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (H ℋ : ℝ → EuclideanSpace ℝ (Fin d) → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
    (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)
    (θ : Θ) (φStar φ : Φ) (hExt : ∀ t x a, ℋ t x (V θ) a = dtV (V θ) t x + H t x (V θ) a)
    (hMax : ∀ t x a, H t x (V θ) a ≤ H t x (V θ) (α φStar (t, x)))
    (hInt : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ℋ p.1 p.2 (V θ) (α φ p)) μ)
    (hIntStar : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ℋ p.1 p.2 (V θ) (α φStar p)) μ) :
    gpiPinn1CtrlPopLoss ℋ μ V α θ φStar ≤ gpiPinn1CtrlPopLoss ℋ μ V α θ φ :=
  gpiPinn1CtrlPopLoss_le_of_ae_max dtV H ℋ μ V α θ φStar φ
    (.of_forall fun p a ↦ hExt p.1 p.2 a) (.of_forall fun p ↦ hMax p.1 p.2 (α φ p)) hInt hIntStar

/-- `μ`-a.e. specialization of `gpiPinn1CtrlPopLoss_le_of_ae_max` to `jumpCtrlExtHamiltonian`. -/
theorem gpiPinn1CtrlPopLoss_jumpCtrl_le_of_ae_max {d k : ℕ} {E A Θ Φ : Type*}
    [MeasurableSpace E] (μZ : Measure E) (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → E → A → EuclideanSpace ℝ (Fin d))
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
    (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)
    (θ : Θ) (φStar φ : Φ)
    (hMax : ∀ᵐ p ∂μ, jumpCtrlHamiltonian μZ f β σ lam γ (V θ) p.1 p.2 (α φ p) ≤
      jumpCtrlHamiltonian μZ f β σ lam γ (V θ) p.1 p.2 (α φStar p))
    (hInt : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      jumpCtrlExtHamiltonian μZ f β σ lam γ (V θ) p.1 p.2 (α φ p)) μ)
    (hIntStar : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      jumpCtrlExtHamiltonian μZ f β σ lam γ (V θ) p.1 p.2 (α φStar p)) μ) :
    gpiPinn1CtrlPopLoss (fun t x v a ↦ jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a)
        μ V α θ φStar ≤
      gpiPinn1CtrlPopLoss (fun t x v a ↦ jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a)
        μ V α θ φ :=
  gpiPinn1CtrlPopLoss_le_of_ae_max jumpCtrlTimeDeriv
    (fun t x v a ↦ jumpCtrlHamiltonian μZ f β σ lam γ v t x a)
    (fun t x v a ↦ jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a) μ V α θ φStar φ
    (.of_forall fun p a ↦ jumpCtrlExtHamiltonian_apply μZ f β σ lam γ (V θ) p.1 p.2 a)
    hMax hInt hIntStar

/-- Specialization of `gpiPinn1CtrlPopLoss_le_of_pointwise_max` to `jumpCtrlExtHamiltonian`. -/
theorem gpiPinn1CtrlPopLoss_jumpCtrl_le_of_pointwise_max {d k : ℕ} {E A Θ Φ : Type*}
    [MeasurableSpace E] (μZ : Measure E) (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → E → A → EuclideanSpace ℝ (Fin d))
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
    (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)
    (θ : Θ) (φStar φ : Φ)
    (hMax : ∀ t x a, jumpCtrlHamiltonian μZ f β σ lam γ (V θ) t x a ≤
      jumpCtrlHamiltonian μZ f β σ lam γ (V θ) t x (α φStar (t, x)))
    (hInt : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      jumpCtrlExtHamiltonian μZ f β σ lam γ (V θ) p.1 p.2 (α φ p)) μ)
    (hIntStar : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      jumpCtrlExtHamiltonian μZ f β σ lam γ (V θ) p.1 p.2 (α φStar p)) μ) :
    gpiPinn1CtrlPopLoss (fun t x v a ↦ jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a)
        μ V α θ φStar ≤
      gpiPinn1CtrlPopLoss (fun t x v a ↦ jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a)
        μ V α θ φ :=
  gpiPinn1CtrlPopLoss_jumpCtrl_le_of_ae_max μZ f β σ lam γ μ V α θ φStar φ
    (.of_forall fun p ↦ hMax p.1 p.2 (α φ p)) hInt hIntStar

section GpiPinn1Emp

variable {d M₁ M₂ J : ℕ} {E A Θ Φ : Type*}
  (𝒢 : ℝ → EuclideanSpace ℝ (Fin d) → E → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
  (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (txSample : Fin M₁ → ℝ × EuclideanSpace ℝ (Fin d))
  (xTermSample : Fin M₂ → EuclideanSpace ℝ (Fin d)) (zSample : Fin M₁ → Fin J → E)
  (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)

/-- GPI-PINN empirical value loss $\widehat{\mathscr{L}}_1(\theta, \phi)$ on $M_1 \times J$
interior-jump samples and $M_2$ terminal samples with proportionality factors $\xi_1, \xi_2$. -/
def gpiPinn1ValueEmpLoss (ξ₁ ξ₂ : ℝ) (θ : Θ) (φ : Φ) : ℝ :=
  (ξ₁ / (M₁ : ℝ)) * (∑ m : Fin M₁,
      (gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ) ^ 2) +
    (ξ₂ / (M₂ : ℝ)) * ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) ^ 2

theorem gpiPinn1ValueEmpLoss_def (ξ₁ ξ₂ : ℝ) :
    gpiPinn1ValueEmpLoss 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ =
    fun θ φ ↦ (ξ₁ / (M₁ : ℝ)) * (∑ m : Fin M₁,
        (gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ) ^ 2) +
      (ξ₂ / (M₂ : ℝ)) * ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) ^ 2 := by
  ext θ φ; rw [gpiPinn1ValueEmpLoss]

@[simp, grind =]
theorem gpiPinn1ValueEmpLoss_apply (ξ₁ ξ₂ : ℝ) (θ : Θ) (φ : Φ) :
    gpiPinn1ValueEmpLoss 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ θ φ =
      (ξ₁ / (M₁ : ℝ)) * (∑ m : Fin M₁,
          (gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ) ^ 2) +
        (ξ₂ / (M₂ : ℝ)) * ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) ^ 2 := by
  rw [gpiPinn1ValueEmpLoss]

/-- Nonnegativity of the GPI-PINN empirical mini-batch value loss $\widehat{\mathscr{L}}_1(\theta,
\phi)$ whenever $\xi_1 \ge 0$ and $\xi_2 \ge 0$. -/
theorem gpiPinn1ValueEmpLoss_nonneg (ξ₁ ξ₂ : ℝ) (θ : Θ) (φ : Φ) (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) :
    0 ≤ gpiPinn1ValueEmpLoss 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ θ φ := by
  rw [gpiPinn1ValueEmpLoss_apply]
  have h1 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
    sq_nonneg (gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ)
  have h2 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
    sq_nonneg (V θ (T, xTermSample m) - F (xTermSample m))
  positivity

/-- For $\xi_1 > 0$, $\xi_2 > 0$, $M_1 > 0$, and $M_2 > 0$, $\widehat{\mathscr{L}}_1(\theta, \phi)
= 0$ iff every empirical extended Hamiltonian residual and every terminal residual vanishes on the
batch. -/
theorem gpiPinn1ValueEmpLoss_eq_zero_iff (ξ₁ ξ₂ : ℝ) (θ : Θ) (φ : Φ)
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    gpiPinn1ValueEmpLoss 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ θ φ = 0 ↔
      (∀ m : Fin M₁,
        gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ = 0) ∧
      (∀ m : Fin M₂, V θ (T, xTermSample m) = F (xTermSample m)) := by
  rw [gpiPinn1ValueEmpLoss_apply]
  have h1 : 0 ≤ (ξ₁ / (M₁ : ℝ)) * ∑ m : Fin M₁,
      (gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ) ^ 2 :=
    mul_nonneg (div_nonneg hξ₁.le (Nat.cast_nonneg M₁)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (ξ₂ / (M₂ : ℝ)) * ∑ m : Fin M₂,
      (V θ (T, xTermSample m) - F (xTermSample m)) ^ 2 :=
    mul_nonneg (div_nonneg hξ₂.le (Nat.cast_nonneg M₂)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hM₁' : ξ₁ / (M₁ : ℝ) ≠ 0 := div_ne_zero hξ₁.ne' (Nat.cast_ne_zero.mpr hM₁.ne')
  have hM₂' : ξ₂ / (M₂ : ℝ) ≠ 0 := div_ne_zero hξ₂.ne' (Nat.cast_ne_zero.mpr hM₂.ne')
  rw [add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, or_iff_right hM₁', mul_eq_zero,
    or_iff_right hM₂', Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Empirical control loss $\widehat{\mathscr{L}}_2(\theta, \phi)$ on $M_1 \times J$ samples. -/
def gpiPinn1CtrlEmpLoss (θ : Θ) (φ : Φ) : ℝ :=
  -(1 / (M₁ : ℝ)) *
    ∑ m : Fin M₁, gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ

theorem gpiPinn1CtrlEmpLoss_def : gpiPinn1CtrlEmpLoss 𝒢 txSample zSample V α = fun θ φ ↦
    -(1 / (M₁ : ℝ)) *
      ∑ m : Fin M₁, gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ := by
  ext θ φ; rw [gpiPinn1CtrlEmpLoss]

@[simp, grind =]
theorem gpiPinn1CtrlEmpLoss_apply (θ : Θ) (φ : Φ) :
    gpiPinn1CtrlEmpLoss 𝒢 txSample zSample V α θ φ = -(1 / (M₁ : ℝ)) *
      ∑ m : Fin M₁, gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ := by
  rw [gpiPinn1CtrlEmpLoss]

end GpiPinn1Emp

/-! ### Hilbert-Space Gradients and Multi-Step Update Rules for GPI-PINN -/

section GpiPinn1ThetaGradients

variable {d M₁ M₂ J : ℕ} {E A Θ Φ : Type*}
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  (𝒢 : ℝ → EuclideanSpace ℝ (Fin d) → E → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)

section EmpHamTheta

variable (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)
  (J : ℕ) (zBatch : Fin J → E) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (θ : Θ) (φ : Φ)

/-- Hilbert-space `HasGradientAt` rule for $\widehat{\mathcal{H}}(t, x, \theta, \phi)$ in
$\theta$. -/
theorem hasGradientAt_gpiPinnEmpExtHam_theta {g' : Fin J → Θ}
    (hGrad : ∀ j : Fin J, HasGradientAt
      (fun θ' ↦ 𝒢 t x (zBatch j) (V θ') (α φ (t, x))) (g' j) θ) :
    HasGradientAt (fun θ' ↦ gpiPinnEmpExtHam 𝒢 V α J zBatch t x θ' φ)
      ((1 / (J : ℝ)) • ∑ j : Fin J, g' j) θ :=
  hasGradientAt_const_mul (1 / (J : ℝ)) (hasGradientAt_sum Finset.univ fun j _ ↦ hGrad j)

/-- Exact Hilbert-space gradient $\nabla_\theta \widehat{\mathcal{H}}(t, x, \theta, \phi)$ as the
$J$-sample average of $\nabla_\theta \mathcal{G}$. -/
theorem gradient_gpiPinnEmpExtHam_theta
    (hDiff : ∀ j : Fin J, DifferentiableAt ℝ
      (fun θ' ↦ 𝒢 t x (zBatch j) (V θ') (α φ (t, x))) θ) :
    gradient (fun θ' ↦ gpiPinnEmpExtHam 𝒢 V α J zBatch t x θ' φ) θ =
      (1 / (J : ℝ)) • ∑ j : Fin J,
        gradient (fun θ' ↦ 𝒢 t x (zBatch j) (V θ') (α φ (t, x))) θ :=
  (hasGradientAt_gpiPinnEmpExtHam_theta 𝒢 V α J zBatch t x θ φ
    fun j ↦ (hDiff j).hasGradientAt).gradient

private lemma differentiableAt_gpiPinnEmpExtHam_theta
    (hDiff : ∀ j : Fin J, DifferentiableAt ℝ
      (fun θ' ↦ 𝒢 t x (zBatch j) (V θ') (α φ (t, x))) θ) :
    DifferentiableAt ℝ (fun θ' ↦ gpiPinnEmpExtHam 𝒢 V α J zBatch t x θ' φ) θ :=
  (hasGradientAt_gpiPinnEmpExtHam_theta 𝒢 V α J zBatch t x θ φ
    fun j ↦ (hDiff j).hasGradientAt).differentiableAt

end EmpHamTheta

section ValueLossTheta

variable (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
  (txSample : Fin M₁ → ℝ × EuclideanSpace ℝ (Fin d))
  (xTermSample : Fin M₂ → EuclideanSpace ℝ (Fin d)) (zSample : Fin M₁ → Fin J → E)
  (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)

/-- Exact Hilbert-space parameter gradient $\nabla_\theta \widehat{\mathscr{L}}_1(\theta, \phi)$ in
terms of $\widehat{\mathcal{H}}$, $\nabla_\theta \widehat{\mathcal{H}}$, and proportionality
factors $\xi_1, \xi_2$. -/
theorem gradient_gpiPinn1ValueEmpLoss (ξ₁ ξ₂ : ℝ) (θ : Θ) (φ : Φ)
    (hDiffG : ∀ m : Fin M₁, ∀ j : Fin J, DifferentiableAt ℝ
      (fun θ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m j) (V θ') (α φ (txSample m))) θ)
    (hDiffV : ∀ m : Fin M₂, DifferentiableAt ℝ (fun θ' ↦ V θ' (T, xTermSample m)) θ) :
    gradient (fun θ' ↦
        gpiPinn1ValueEmpLoss 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ θ' φ) θ =
      ((2 * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁,
        gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ •
          gradient (fun θ' ↦
            gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ' φ) θ +
      ((2 * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) •
        gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ := by
  refine HasGradientAt.gradient ?_
  have hDiffH : ∀ m : Fin M₁, DifferentiableAt ℝ
      (fun θ' ↦ gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ' φ) θ :=
    fun m ↦ differentiableAt_gpiPinnEmpExtHam_theta 𝒢 V α J (zSample m)
      (txSample m).1 (txSample m).2 θ φ (hDiffG m)
  have hSum1 := hasGradientAt_sum (s := Finset.univ) fun m _ ↦
    hasGradientAt_sq (hDiffH m).hasGradientAt
  have hSum2 := hasGradientAt_sum (s := Finset.univ) fun m _ ↦
    hasGradientAt_sub_const_sq (F (xTermSample m)) (hDiffV m).hasGradientAt
  simp_rw [gpiPinn1ValueEmpLoss_apply]
  convert hasGradientAt_add (hasGradientAt_const_mul (ξ₁ / (M₁ : ℝ)) hSum1)
      (hasGradientAt_const_mul (ξ₂ / (M₂ : ℝ)) hSum2) using 1
  congr 1
  · rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; ring
  · rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; ring

/-- Explicit GPI-PINN value-parameter update map with proportionality factors $\xi_1, \xi_2$ and
learning rate $\eta_1$. -/
def gpiPinn1ThetaStep (ξ₁ ξ₂ η₁ : ℝ) (φ : Φ) (θ : Θ) : Θ :=
  θ - ((2 * η₁ * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁,
      gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ •
        gradient (fun θ' ↦
          gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ' φ) θ -
    ((2 * η₁ * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂,
      (V θ (T, xTermSample m) - F (xTermSample m)) • gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ

theorem gpiPinn1ThetaStep_def (ξ₁ ξ₂ η₁ : ℝ) (φ : Φ) :
    gpiPinn1ThetaStep 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ η₁ φ = fun θ ↦
      θ - ((2 * η₁ * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁,
          gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ •
            gradient (fun θ' ↦
              gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ' φ) θ -
        ((2 * η₁ * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂,
          (V θ (T, xTermSample m) - F (xTermSample m)) •
            gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ := by ext θ : 1; rw [gpiPinn1ThetaStep]

@[simp, grind =]
theorem gpiPinn1ThetaStep_apply (ξ₁ ξ₂ η₁ : ℝ) (φ : Φ) (θ : Θ) :
    gpiPinn1ThetaStep 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ η₁ φ θ =
      θ - ((2 * η₁ * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁,
          gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ •
            gradient (fun θ' ↦
              gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ' φ) θ -
        ((2 * η₁ * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂,
          (V θ (T, xTermSample m) - F (xTermSample m)) •
            gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ := by rw [gpiPinn1ThetaStep]

/-- Explicit $M_1 \times J$ expansion of `gpiPinn1ThetaStep` displaying how
$\nabla_\theta \mathcal{G}$ enters via $\nabla_\theta \widehat{\mathcal{H}}$. -/
theorem gpiPinn1ThetaStep_expanded (ξ₁ ξ₂ η₁ : ℝ) (φ : Φ) (θ : Θ)
    (hDiffG : ∀ m : Fin M₁, ∀ j : Fin J, DifferentiableAt ℝ
      (fun θ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m j) (V θ') (α φ (txSample m))) θ) :
    gpiPinn1ThetaStep 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ η₁ φ θ =
      θ - ((2 * η₁ * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁,
          gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ •
            ((1 / (J : ℝ)) • ∑ j : Fin J, gradient (fun θ' ↦
              𝒢 (txSample m).1 (txSample m).2 (zSample m j) (V θ') (α φ (txSample m))) θ) -
        ((2 * η₁ * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂,
          (V θ (T, xTermSample m) - F (xTermSample m)) •
            gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ := by
  rw [gpiPinn1ThetaStep_apply]; congr 2; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [gradient_gpiPinnEmpExtHam_theta 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2
    θ φ (hDiffG m)]

/-- One GPI-PINN gradient descent step $\theta - \eta_1 \nabla_\theta \widehat{\mathscr{L}}_1$
coincides with `gpiPinn1ThetaStep`. -/
theorem gpiPinn1_theta_update_eq (ξ₁ ξ₂ η₁ : ℝ) (θ : Θ) (φ : Φ)
    (hDiffG : ∀ m : Fin M₁, ∀ j : Fin J, DifferentiableAt ℝ
      (fun θ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m j) (V θ') (α φ (txSample m))) θ)
    (hDiffV : ∀ m : Fin M₂, DifferentiableAt ℝ (fun θ' ↦ V θ' (T, xTermSample m)) θ) :
    θ - η₁ • gradient (fun θ' ↦
        gpiPinn1ValueEmpLoss 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ θ' φ) θ =
      gpiPinn1ThetaStep 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ η₁ φ θ := by
  rw [gradient_gpiPinn1ValueEmpLoss 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ θ φ hDiffG hDiffV,
    gpiPinn1ThetaStep_apply, smul_add, sub_add_eq_sub_sub, smul_smul, smul_smul]
  have h1 : η₁ * (2 * ξ₁ / (M₁ : ℝ)) = 2 * η₁ * ξ₁ / (M₁ : ℝ) := by ring
  have h2 : η₁ * (2 * ξ₂ / (M₂ : ℝ)) = 2 * η₁ * ξ₂ / (M₂ : ℝ) := by ring
  rw [h1, h2]

/-- Multi-step ($N_1$-step `Nat.iterate`) equivalence between GPI-PINN mini-batch gradient descent
on $\widehat{\mathscr{L}}_1(\cdot, \phi)$ and `gpiPinn1ThetaStep`. -/
theorem gpiPinn1_theta_iterate_update_eq (ξ₁ ξ₂ η₁ : ℝ) (φ : Φ) (N₁ : ℕ) (θ₀ : Θ)
    (hDiffG : ∀ m : Fin M₁, ∀ j : Fin J, Differentiable ℝ
      (fun θ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m j) (V θ') (α φ (txSample m))))
    (hDiffV : ∀ m : Fin M₂, Differentiable ℝ (fun θ' ↦ V θ' (T, xTermSample m))) :
    ((fun θ ↦ θ - η₁ • gradient (fun θ' ↦
        gpiPinn1ValueEmpLoss 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ θ' φ) θ)^[N₁]) θ₀ =
      (gpiPinn1ThetaStep 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ η₁ φ)^[N₁] θ₀ := by
  have hStep : (fun θ ↦ θ - η₁ • gradient (fun θ' ↦
        gpiPinn1ValueEmpLoss 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ θ' φ) θ) =
      gpiPinn1ThetaStep 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ η₁ φ := by
    ext θ : 1
    exact gpiPinn1_theta_update_eq 𝒢 F T txSample xTermSample zSample V α ξ₁ ξ₂ η₁ θ φ
      (fun m j ↦ hDiffG m j θ) (fun m ↦ hDiffV m θ)
  rw [hStep]

end ValueLossTheta

end GpiPinn1ThetaGradients

section GpiPinn1PhiGradients

variable {d M₁ J : ℕ} {E A Θ Φ : Type*}
  [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  (𝒢 : ℝ → EuclideanSpace ℝ (Fin d) → E → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)

section EmpHamPhi

variable (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)
  (J : ℕ) (zBatch : Fin J → E) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (θ : Θ) (φ : Φ)

/-- Hilbert-space `HasGradientAt` rule for $\widehat{\mathcal{H}}(t, x, \theta, \phi)$ in $\phi$. -/
theorem hasGradientAt_gpiPinnEmpExtHam_phi {g' : Fin J → Φ}
    (hGrad : ∀ j : Fin J, HasGradientAt
      (fun φ' ↦ 𝒢 t x (zBatch j) (V θ) (α φ' (t, x))) (g' j) φ) :
    HasGradientAt (fun φ' ↦ gpiPinnEmpExtHam 𝒢 V α J zBatch t x θ φ')
      ((1 / (J : ℝ)) • ∑ j : Fin J, g' j) φ :=
  hasGradientAt_const_mul (1 / (J : ℝ)) (hasGradientAt_sum Finset.univ fun j _ ↦ hGrad j)

/-- Exact Hilbert-space gradient $\nabla_\phi \widehat{\mathcal{H}}(t, x, \theta, \phi)$ as the
$J$-sample average of $\nabla_\phi \mathcal{G}$. -/
theorem gradient_gpiPinnEmpExtHam_phi
    (hDiff : ∀ j : Fin J, DifferentiableAt ℝ
      (fun φ' ↦ 𝒢 t x (zBatch j) (V θ) (α φ' (t, x))) φ) :
    gradient (fun φ' ↦ gpiPinnEmpExtHam 𝒢 V α J zBatch t x θ φ') φ =
      (1 / (J : ℝ)) • ∑ j : Fin J,
        gradient (fun φ' ↦ 𝒢 t x (zBatch j) (V θ) (α φ' (t, x))) φ :=
  (hasGradientAt_gpiPinnEmpExtHam_phi 𝒢 V α J zBatch t x θ φ
    fun j ↦ (hDiff j).hasGradientAt).gradient

private lemma differentiableAt_gpiPinnEmpExtHam_phi
    (hDiff : ∀ j : Fin J, DifferentiableAt ℝ
      (fun φ' ↦ 𝒢 t x (zBatch j) (V θ) (α φ' (t, x))) φ) :
    DifferentiableAt ℝ (fun φ' ↦ gpiPinnEmpExtHam 𝒢 V α J zBatch t x θ φ') φ :=
  (hasGradientAt_gpiPinnEmpExtHam_phi 𝒢 V α J zBatch t x θ φ
    fun j ↦ (hDiff j).hasGradientAt).differentiableAt

end EmpHamPhi

section CtrlLossPhi

variable (txSample : Fin M₁ → ℝ × EuclideanSpace ℝ (Fin d)) (zSample : Fin M₁ → Fin J → E)
  (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)

/-- Exact Hilbert-space gradient $\nabla_\phi \widehat{\mathscr{L}}_2(\theta, \phi)$ via
$\nabla_\phi \widehat{\mathcal{H}}$. -/
theorem gradient_gpiPinn1CtrlEmpLoss (θ : Θ) (φ : Φ)
    (hDiffG : ∀ m : Fin M₁, ∀ j : Fin J, DifferentiableAt ℝ
      (fun φ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m j) (V θ) (α φ' (txSample m))) φ) :
    gradient (fun φ' ↦ gpiPinn1CtrlEmpLoss 𝒢 txSample zSample V α θ φ') φ =
      -((1 : ℝ) / (M₁ : ℝ)) • ∑ m : Fin M₁, gradient (fun φ' ↦
        gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ') φ := by
  refine HasGradientAt.gradient ?_
  have hDiffH : ∀ m : Fin M₁, DifferentiableAt ℝ
      (fun φ' ↦ gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ') φ :=
    fun m ↦ differentiableAt_gpiPinnEmpExtHam_phi 𝒢 V α J (zSample m)
      (txSample m).1 (txSample m).2 θ φ (hDiffG m)
  have hSum := hasGradientAt_sum (s := Finset.univ) fun m _ ↦ (hDiffH m).hasGradientAt
  simpa [neg_smul] using hasGradientAt_const_mul (-(1 / (M₁ : ℝ))) hSum

/-- Explicit GPI-PINN control-parameter update map with learning rate $\eta_2$. -/
def gpiPinn1PhiStep (η₂ : ℝ) (θ : Θ) (φ : Φ) : Φ :=
  φ + (η₂ / (M₁ : ℝ)) • ∑ m : Fin M₁,
    gradient (fun φ' ↦ gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ') φ

theorem gpiPinn1PhiStep_def (η₂ : ℝ) (θ : Θ) :
    gpiPinn1PhiStep 𝒢 txSample zSample V α η₂ θ = fun φ ↦ φ + (η₂ / (M₁ : ℝ)) • ∑ m : Fin M₁,
      gradient (fun φ' ↦
        gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ') φ := by
  ext φ : 1; rw [gpiPinn1PhiStep]

@[simp, grind =]
theorem gpiPinn1PhiStep_apply (η₂ : ℝ) (θ : Θ) (φ : Φ) :
    gpiPinn1PhiStep 𝒢 txSample zSample V α η₂ θ φ = φ + (η₂ / (M₁ : ℝ)) • ∑ m : Fin M₁,
      gradient (fun φ' ↦
        gpiPinnEmpExtHam 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ') φ := by
  rw [gpiPinn1PhiStep]

/-- Explicit $M_1 \times J$ expansion of `gpiPinn1PhiStep` via $\nabla_\phi \mathcal{G}$. -/
theorem gpiPinn1PhiStep_expanded (η₂ : ℝ) (θ : Θ) (φ : Φ)
    (hDiffG : ∀ m : Fin M₁, ∀ j : Fin J, DifferentiableAt ℝ
      (fun φ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m j) (V θ) (α φ' (txSample m))) φ) :
    gpiPinn1PhiStep 𝒢 txSample zSample V α η₂ θ φ =
      φ + (η₂ / (M₁ : ℝ)) • ∑ m : Fin M₁, (1 / (J : ℝ)) • ∑ j : Fin J,
        gradient (fun φ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m j)
          (V θ) (α φ' (txSample m))) φ := by
  rw [gpiPinn1PhiStep_apply]; congr 2; exact Finset.sum_congr rfl fun m _ ↦
    gradient_gpiPinnEmpExtHam_phi 𝒢 V α J (zSample m) (txSample m).1 (txSample m).2 θ φ (hDiffG m)

/-- One GPI-PINN gradient descent step $\phi - \eta_2 \nabla_\phi \widehat{\mathscr{L}}_2$ equals
`gpiPinn1PhiStep`. -/
theorem gpiPinn1_phi_update_eq (η₂ : ℝ) (θ : Θ) (φ : Φ)
    (hDiffG : ∀ m : Fin M₁, ∀ j : Fin J, DifferentiableAt ℝ
      (fun φ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m j) (V θ) (α φ' (txSample m))) φ) :
    φ - η₂ • gradient (fun φ' ↦ gpiPinn1CtrlEmpLoss 𝒢 txSample zSample V α θ φ') φ =
      gpiPinn1PhiStep 𝒢 txSample zSample V α η₂ θ φ := by
  rw [gradient_gpiPinn1CtrlEmpLoss 𝒢 txSample zSample V α θ φ hDiffG, gpiPinn1PhiStep_apply,
    neg_smul, smul_neg, sub_neg_eq_add, smul_smul]; congr 2; ring

/-- Multi-step ($N_2$-step `Nat.iterate`) equivalence between GPI-PINN mini-batch gradient descent
on $\widehat{\mathscr{L}}_2(\theta, \cdot)$ and `gpiPinn1PhiStep`. -/
theorem gpiPinn1_phi_iterate_update_eq (η₂ : ℝ) (θ : Θ) (N₂ : ℕ) (φ₀ : Φ)
    (hDiffG : ∀ m : Fin M₁, ∀ j : Fin J, Differentiable ℝ
      (fun φ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m j) (V θ) (α φ' (txSample m)))) :
    ((fun φ ↦ φ - η₂ • gradient
        (fun φ' ↦ gpiPinn1CtrlEmpLoss 𝒢 txSample zSample V α θ φ') φ)^[N₂]) φ₀ =
      (gpiPinn1PhiStep 𝒢 txSample zSample V α η₂ θ)^[N₂] φ₀ := by
  have hStep : (fun φ ↦ φ - η₂ • gradient
        (fun φ' ↦ gpiPinn1CtrlEmpLoss 𝒢 txSample zSample V α θ φ') φ) =
      gpiPinn1PhiStep 𝒢 txSample zSample V α η₂ θ := by
    ext φ : 1; exact gpiPinn1_phi_update_eq 𝒢 txSample zSample V α η₂ θ φ (fun m j ↦ hDiffG m j φ)
  rw [hStep]

end CtrlLossPhi

end GpiPinn1PhiGradients

/-! ### GPI-CBU Recursive Losses, Proportionality Factors, and Fubini Identity -/

section GpiPinn2Pop

variable {d : ℕ} {E A Θ Φ : Type*} [MeasurableSpace E]
  (G 𝒢 : ℝ → EuclideanSpace ℝ (Fin d) → E → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
  (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
  (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (μZ : Measure E)
  (ν : Measure (EuclideanSpace ℝ (Fin d)))
  (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)

/-- GPI-CBU recursive population value loss $\mathscr{L}_1^{(k)}(\theta) =
\xi_1 \mathbb{E}_{(t, x, z) \sim \mu \otimes \mathcal{Z}}[(V_\theta(t, x) -
G_\zeta(t, x, z, \theta^{(k)}, \phi^{(k)}))^2] + \xi_2 \mathbb{E}_{x \sim \nu}[(V_\theta(T, x) -
F(x))^2]$. -/
def gpiPinn2ValuePopLoss (ξ₁ ξ₂ : ℝ) (θCur : Θ) (φCur : Φ) (θ : Θ) : ℝ :=
  ξ₁ * (∫ pz, (V θ pz.1 - G pz.1.1 pz.1.2 pz.2 (V θCur) (α φCur pz.1)) ^ 2 ∂(μ.prod μZ)) +
    ξ₂ * ∫ x, (V θ (T, x) - F x) ^ 2 ∂ν

theorem gpiPinn2ValuePopLoss_def (ξ₁ ξ₂ : ℝ) (θCur : Θ) (φCur : Φ) :
    gpiPinn2ValuePopLoss G F T μ μZ ν V α ξ₁ ξ₂ θCur φCur = fun θ ↦
      ξ₁ * (∫ pz, (V θ pz.1 - G pz.1.1 pz.1.2 pz.2 (V θCur) (α φCur pz.1)) ^ 2 ∂(μ.prod μZ)) +
        ξ₂ * ∫ x, (V θ (T, x) - F x) ^ 2 ∂ν := by ext θ; rw [gpiPinn2ValuePopLoss]

@[simp, grind =]
theorem gpiPinn2ValuePopLoss_apply (ξ₁ ξ₂ : ℝ) (θCur : Θ) (φCur : Φ) (θ : Θ) :
    gpiPinn2ValuePopLoss G F T μ μZ ν V α ξ₁ ξ₂ θCur φCur θ =
      ξ₁ * (∫ pz, (V θ pz.1 - G pz.1.1 pz.1.2 pz.2 (V θCur) (α φCur pz.1)) ^ 2 ∂(μ.prod μZ)) +
        ξ₂ * ∫ x, (V θ (T, x) - F x) ^ 2 ∂ν := by rw [gpiPinn2ValuePopLoss]

/-- Nonnegativity of the GPI-CBU recursive population value loss $\mathscr{L}_1^{(k)}(\theta) \ge 0$
whenever $\xi_1 \ge 0$ and $\xi_2 \ge 0$. -/
theorem gpiPinn2ValuePopLoss_nonneg (ξ₁ ξ₂ : ℝ) (θCur : Θ) (φCur : Φ) (θ : Θ)
    (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) :
    0 ≤ gpiPinn2ValuePopLoss G F T μ μZ ν V α ξ₁ ξ₂ θCur φCur θ :=
  add_nonneg (mul_nonneg hξ₁ (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg hξ₂ (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Product-measure population control loss $\mathscr{L}_2^{(k+1)}(\phi)$. -/
def gpiPinn2CtrlPopLoss (θNext : Θ) (φ : Φ) : ℝ :=
  -∫ pz, 𝒢 pz.1.1 pz.1.2 pz.2 (V θNext) (α φ pz.1) ∂(μ.prod μZ)

theorem gpiPinn2CtrlPopLoss_def : gpiPinn2CtrlPopLoss 𝒢 μ μZ V α = fun θNext φ ↦
    -∫ pz, 𝒢 pz.1.1 pz.1.2 pz.2 (V θNext) (α φ pz.1) ∂(μ.prod μZ) := by
  ext θNext φ; rw [gpiPinn2CtrlPopLoss]

@[simp, grind =]
theorem gpiPinn2CtrlPopLoss_apply (θNext : Θ) (φ : Φ) :
    gpiPinn2CtrlPopLoss 𝒢 μ μZ V α θNext φ =
      -∫ pz, 𝒢 pz.1.1 pz.1.2 pz.2 (V θNext) (α φ pz.1) ∂(μ.prod μZ) := by rw [gpiPinn2CtrlPopLoss]

end GpiPinn2Pop

/-- Fubini equivalence $\mathscr{L}_2^{(k+1)}(\phi) = \mathscr{L}_2(\theta^{(k+1)}, \phi)$. -/
theorem gpiPinn2_ctrlPopLoss_eq_gpiPinn1_ctrlPopLoss {d : ℕ} {E A Θ Φ : Type*} [MeasurableSpace E]
    (𝒢 : ℝ → EuclideanSpace ℝ (Fin d) → E → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
    (ℋ : ℝ → EuclideanSpace ℝ (Fin d) → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (μZ : Measure E) [SFinite μ] [SFinite μZ]
    (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)
    (θNext : Θ) (φ : Φ)
    (hInt : Integrable (fun pz : (ℝ × EuclideanSpace ℝ (Fin d)) × E ↦
      𝒢 pz.1.1 pz.1.2 pz.2 (V θNext) (α φ pz.1)) (μ.prod μZ))
    (hExp : ∀ t x, (∫ z, 𝒢 t x z (V θNext) (α φ (t, x)) ∂μZ) = ℋ t x (V θNext) (α φ (t, x))) :
    gpiPinn2CtrlPopLoss 𝒢 μ μZ V α θNext φ = gpiPinn1CtrlPopLoss ℋ μ V α θNext φ := by
  rw [gpiPinn2CtrlPopLoss_apply, gpiPinn1CtrlPopLoss_apply, MeasureTheory.integral_prod _ hInt]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun p ↦ hExp p.1 p.2)

/-- Specialization of `gpiPinn2_ctrlPopLoss_eq_gpiPinn1_ctrlPopLoss` to `jumpCtrlCalG` and
`jumpCtrlExtHamiltonian`. -/
theorem gpiPinn2_ctrlPopLoss_jumpCtrl_eq {d k : ℕ} {E A Θ Φ : Type*} [MeasurableSpace E]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (μZ : Measure E)
    [SFinite μ] [IsProbabilityMeasure μZ] (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → E → A → EuclideanSpace ℝ (Fin d))
    (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)
    (θNext : Θ) (φ : Φ)
    (hInt : Integrable (fun pz : (ℝ × EuclideanSpace ℝ (Fin d)) × E ↦
      jumpCtrlCalG f β σ lam γ (V θNext) pz.1.1 pz.1.2 pz.2 (α φ pz.1)) (μ.prod μZ))
    (hIntDiff : ∀ t x, Integrable (fun z ↦ jumpCtrlJumpDiff γ (V θNext) t x z (α φ (t, x))) μZ) :
    gpiPinn2CtrlPopLoss (fun t x z v a ↦ jumpCtrlCalG f β σ lam γ v t x z a) μ μZ V α θNext φ =
      gpiPinn1CtrlPopLoss (fun t x v a ↦ jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a)
        μ V α θNext φ :=
  gpiPinn2_ctrlPopLoss_eq_gpiPinn1_ctrlPopLoss
    (fun t x z v a ↦ jumpCtrlCalG f β σ lam γ v t x z a)
    (fun t x v a ↦ jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a) μ μZ V α θNext φ hInt fun t x ↦
    integral_jumpCtrlCalG_eq_jumpCtrlExtHamiltonian μZ f β σ lam γ (V θNext) t x
      (α φ (t, x)) (hIntDiff t x)

section GpiPinn2Emp

variable {d M₁ M₂ : ℕ} {E A Θ Φ : Type*}
  (G 𝒢 : ℝ → EuclideanSpace ℝ (Fin d) → E → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
  (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
  (txSample : Fin M₁ → ℝ × EuclideanSpace ℝ (Fin d)) (zSample : Fin M₁ → E)
  (xTermSample : Fin M₂ → EuclideanSpace ℝ (Fin d))
  (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)

/-- GPI-CBU empirical recursive value loss $\widehat{\mathscr{L}}_1^{(k)}(\theta)$ with
proportionality factors $\xi_1, \xi_2 \in \mathbb{R}$ and fixed epoch target weights
$(\theta_0, \phi^{(k)})$. -/
def gpiPinn2ValueEmpLoss (ξ₁ ξ₂ : ℝ) (θ₀ : Θ) (φCur : Φ) (θ : Θ) : ℝ :=
  (ξ₁ / (M₁ : ℝ)) * (∑ m : Fin M₁, (V θ (txSample m) -
      G (txSample m).1 (txSample m).2 (zSample m) (V θ₀) (α φCur (txSample m))) ^ 2) +
    (ξ₂ / (M₂ : ℝ)) * ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) ^ 2

theorem gpiPinn2ValueEmpLoss_def (ξ₁ ξ₂ : ℝ) (θ₀ : Θ) (φCur : Φ) :
    gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur = fun θ ↦
      (ξ₁ / (M₁ : ℝ)) * (∑ m : Fin M₁, (V θ (txSample m) -
          G (txSample m).1 (txSample m).2 (zSample m) (V θ₀) (α φCur (txSample m))) ^ 2) +
        (ξ₂ / (M₂ : ℝ)) * ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) ^ 2 := by
  ext θ; rw [gpiPinn2ValueEmpLoss]

@[simp, grind =]
theorem gpiPinn2ValueEmpLoss_apply (ξ₁ ξ₂ : ℝ) (θ₀ : Θ) (φCur : Φ) (θ : Θ) :
    gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ =
      (ξ₁ / (M₁ : ℝ)) * (∑ m : Fin M₁, (V θ (txSample m) -
          G (txSample m).1 (txSample m).2 (zSample m) (V θ₀) (α φCur (txSample m))) ^ 2) +
        (ξ₂ / (M₂ : ℝ)) * ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) ^ 2 := by
  rw [gpiPinn2ValueEmpLoss]

/-- Nonnegativity of `gpiPinn2ValueEmpLoss` whenever $\xi_1 \ge 0$ and $\xi_2 \ge 0$. -/
theorem gpiPinn2ValueEmpLoss_nonneg (ξ₁ ξ₂ : ℝ) (θ₀ : Θ) (φCur : Φ) (θ : Θ)
    (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) :
    0 ≤ gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ := by
  rw [gpiPinn2ValueEmpLoss_apply]
  have h1 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦ sq_nonneg
    (V θ (txSample m) - G (txSample m).1 (txSample m).2 (zSample m) (V θ₀) (α φCur (txSample m)))
  have h2 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
    sq_nonneg (V θ (T, xTermSample m) - F (xTermSample m))
  positivity

/-- Expectation-free GPI-CBU empirical mini-batch control loss
$\widehat{\mathscr{L}}_2^{(k+1)}(\phi)$. -/
def gpiPinn2CtrlEmpLoss (θNext : Θ) (φ : Φ) : ℝ :=
  -(1 / (M₁ : ℝ)) * ∑ m : Fin M₁,
    𝒢 (txSample m).1 (txSample m).2 (zSample m) (V θNext) (α φ (txSample m))

theorem gpiPinn2CtrlEmpLoss_def :
    gpiPinn2CtrlEmpLoss 𝒢 txSample zSample V α = fun θNext φ ↦ -(1 / (M₁ : ℝ)) * ∑ m : Fin M₁,
      𝒢 (txSample m).1 (txSample m).2 (zSample m) (V θNext) (α φ (txSample m)) := by
  ext θNext φ; rw [gpiPinn2CtrlEmpLoss]

@[simp, grind =]
theorem gpiPinn2CtrlEmpLoss_apply (θNext : Θ) (φ : Φ) :
    gpiPinn2CtrlEmpLoss 𝒢 txSample zSample V α θNext φ = -(1 / (M₁ : ℝ)) * ∑ m : Fin M₁,
      𝒢 (txSample m).1 (txSample m).2 (zSample m) (V θNext) (α φ (txSample m)) := by
  rw [gpiPinn2CtrlEmpLoss]

/-- When $J = 1$, `gpiPinn1CtrlEmpLoss` reduces identically to `gpiPinn2CtrlEmpLoss`. -/
theorem gpiPinn1CtrlEmpLoss_one_eq_gpiPinn2CtrlEmpLoss (θNext : Θ) (φ : Φ) :
    gpiPinn1CtrlEmpLoss 𝒢 txSample (fun m (_ : Fin 1) ↦ zSample m) V α θNext φ =
      gpiPinn2CtrlEmpLoss 𝒢 txSample zSample V α θNext φ := by
  simp [gpiPinn1CtrlEmpLoss_apply, gpiPinn2CtrlEmpLoss_apply, gpiPinnEmpExtHam_apply]

end GpiPinn2Emp

/-! ### Third-Derivative-Free Gradients and Multi-Step Updates for GPI-CBU -/

section GpiPinn2ThetaGradients

variable {d M₁ M₂ : ℕ} {E A Θ Φ : Type*}
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  (G : ℝ → EuclideanSpace ℝ (Fin d) → E → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
  (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
  (txSample : Fin M₁ → ℝ × EuclideanSpace ℝ (Fin d)) (zSample : Fin M₁ → E)
  (xTermSample : Fin M₂ → EuclideanSpace ℝ (Fin d))
  (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)

/-- Exact Hilbert-space gradient $\nabla_\theta \widehat{\mathscr{L}}_1^{(k)}(\theta)$ of the
GPI-CBU recursive empirical value loss with fixed target weights $\theta_0$ and proportionality
factors $\xi_1, \xi_2$. Only $\nabla_\theta V_\theta$ appears, avoiding third-order derivatives. -/
theorem gradient_gpiPinn2ValueEmpLoss (ξ₁ ξ₂ : ℝ) (θ₀ : Θ) (φCur : Φ) (θ : Θ)
    (hDiffVInt : ∀ m : Fin M₁, DifferentiableAt ℝ (fun θ' ↦ V θ' (txSample m)) θ)
    (hDiffVTerm : ∀ m : Fin M₂, DifferentiableAt ℝ (fun θ' ↦ V θ' (T, xTermSample m)) θ) :
    gradient (fun θ' ↦
        gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ') θ =
      ((2 * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁, (V θ (txSample m) -
          G (txSample m).1 (txSample m).2 (zSample m) (V θ₀) (α φCur (txSample m))) •
        gradient (fun θ' ↦ V θ' (txSample m)) θ +
      ((2 * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) •
        gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ := by
  refine HasGradientAt.gradient ?_
  have hSum1 := hasGradientAt_sum (s := Finset.univ) fun m _ ↦ hasGradientAt_sub_const_sq
    (G (txSample m).1 (txSample m).2 (zSample m) (V θ₀) (α φCur (txSample m)))
    (hDiffVInt m).hasGradientAt
  have hSum2 := hasGradientAt_sum (s := Finset.univ) fun m _ ↦
    hasGradientAt_sub_const_sq (F (xTermSample m)) (hDiffVTerm m).hasGradientAt
  simp_rw [gpiPinn2ValueEmpLoss_apply]
  convert hasGradientAt_add (hasGradientAt_const_mul (ξ₁ / (M₁ : ℝ)) hSum1)
      (hasGradientAt_const_mul (ξ₂ / (M₂ : ℝ)) hSum2) using 1
  congr 1
  · rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; ring
  · rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; ring

/-- Evaluating $\nabla_\theta \widehat{\mathscr{L}}_1^{(k)}(\theta)$ at the initial epoch iterate
$\theta = \theta_0$ substitutes $V_{\theta_0} - G = -(G - V_{\theta_0})$. -/
theorem gradient_gpiPinn2ValueEmpLoss_at_current (ξ₁ ξ₂ : ℝ) (θ₀ : Θ) (φCur : Φ)
    (hDiffVInt : ∀ m : Fin M₁, DifferentiableAt ℝ (fun θ' ↦ V θ' (txSample m)) θ₀)
    (hDiffVTerm : ∀ m : Fin M₂, DifferentiableAt ℝ (fun θ' ↦ V θ' (T, xTermSample m)) θ₀) :
    gradient (fun θ' ↦
        gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ') θ₀ =
      -((2 * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁,
        gpiPinnExtFreeHam G (txSample m).1 (txSample m).2 (zSample m) (V θ₀)
          (α φCur (txSample m)) • gradient (fun θ' ↦ V θ' (txSample m)) θ₀ +
      ((2 * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂, (V θ₀ (T, xTermSample m) - F (xTermSample m)) •
        gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ₀ := by
  rw [gradient_gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample
    V α ξ₁ ξ₂ θ₀ φCur θ₀ hDiffVInt hDiffVTerm]
  congr 1; simp_rw [val_sub_eq_neg_gpiPinnExtFreeHam, neg_smul, Finset.sum_neg_distrib, smul_neg]

/-- GPI-CBU inner value-parameter update map with proportionality factors $\xi_1, \xi_2$, learning
rate $\eta_1$, and fixed target weights $\theta_0$ inside $G$. -/
def gpiPinn2ThetaStep (ξ₁ ξ₂ η₁ : ℝ) (θ₀ : Θ) (φCur : Φ) (θ : Θ) : Θ :=
  θ - ((2 * η₁ * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁, (V θ (txSample m) -
      G (txSample m).1 (txSample m).2 (zSample m) (V θ₀) (α φCur (txSample m))) •
    gradient (fun θ' ↦ V θ' (txSample m)) θ -
  ((2 * η₁ * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) •
    gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ

theorem gpiPinn2ThetaStep_def (ξ₁ ξ₂ η₁ : ℝ) (θ₀ : Θ) (φCur : Φ) :
    gpiPinn2ThetaStep G F T txSample zSample xTermSample V α ξ₁ ξ₂ η₁ θ₀ φCur = fun θ ↦
      θ - ((2 * η₁ * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁, (V θ (txSample m) -
          G (txSample m).1 (txSample m).2 (zSample m) (V θ₀) (α φCur (txSample m))) •
        gradient (fun θ' ↦ V θ' (txSample m)) θ -
      ((2 * η₁ * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) •
        gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ := by
  ext θ : 1; rw [gpiPinn2ThetaStep]

@[simp, grind =]
theorem gpiPinn2ThetaStep_apply (ξ₁ ξ₂ η₁ : ℝ) (θ₀ : Θ) (φCur : Φ) (θ : Θ) :
    gpiPinn2ThetaStep G F T txSample zSample xTermSample V α ξ₁ ξ₂ η₁ θ₀ φCur θ =
      θ - ((2 * η₁ * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁, (V θ (txSample m) -
          G (txSample m).1 (txSample m).2 (zSample m) (V θ₀) (α φCur (txSample m))) •
        gradient (fun θ' ↦ V θ' (txSample m)) θ -
      ((2 * η₁ * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂, (V θ (T, xTermSample m) - F (xTermSample m)) •
        gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ := by rw [gpiPinn2ThetaStep]

/-- One GPI-CBU gradient descent step $\theta - \eta_1 \nabla_\theta
\widehat{\mathscr{L}}_1^{(k)}(\theta)$ with fixed target weights $\theta_0$ coincides with
`gpiPinn2ThetaStep`. -/
theorem gpiPinn2_theta_update_eq (ξ₁ ξ₂ η₁ : ℝ) (θ₀ : Θ) (φCur : Φ) (θ : Θ)
    (hDiffVInt : ∀ m : Fin M₁, DifferentiableAt ℝ (fun θ' ↦ V θ' (txSample m)) θ)
    (hDiffVTerm : ∀ m : Fin M₂, DifferentiableAt ℝ (fun θ' ↦ V θ' (T, xTermSample m)) θ) :
    θ - η₁ • gradient (fun θ' ↦
        gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ') θ =
      gpiPinn2ThetaStep G F T txSample zSample xTermSample V α ξ₁ ξ₂ η₁ θ₀ φCur θ := by
  rw [gradient_gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ
      hDiffVInt hDiffVTerm, gpiPinn2ThetaStep_apply, smul_add, sub_add_eq_sub_sub, smul_smul,
    smul_smul]
  have h1 : η₁ * (2 * ξ₁ / (M₁ : ℝ)) = 2 * η₁ * ξ₁ / (M₁ : ℝ) := by ring
  have h2 : η₁ * (2 * ξ₂ / (M₂ : ℝ)) = 2 * η₁ * ξ₂ / (M₂ : ℝ) := by ring
  rw [h1, h2]

/-- Multi-step ($N_1$-step `Nat.iterate`) execution of the GPI-CBU value update starting from
$\theta_0$ while keeping $\theta_0$ fixed inside $G$ across all inner steps $i = 0, \dots,
N_1 - 1$. -/
theorem gpiPinn2_theta_iterate_update_eq (ξ₁ ξ₂ η₁ : ℝ) (φCur : Φ) (N₁ : ℕ) (θ₀ : Θ)
    (hDiffVInt : ∀ m : Fin M₁, Differentiable ℝ (fun θ' ↦ V θ' (txSample m)))
    (hDiffVTerm : ∀ m : Fin M₂, Differentiable ℝ (fun θ' ↦ V θ' (T, xTermSample m))) :
    ((fun θ ↦ θ - η₁ • gradient (fun θ' ↦
        gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ') θ)^[N₁])
          θ₀ =
      (gpiPinn2ThetaStep G F T txSample zSample xTermSample V α ξ₁ ξ₂ η₁ θ₀ φCur)^[N₁] θ₀ := by
  have hStep : (fun θ ↦ θ - η₁ • gradient (fun θ' ↦
        gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ') θ) =
      gpiPinn2ThetaStep G F T txSample zSample xTermSample V α ξ₁ ξ₂ η₁ θ₀ φCur := by
    ext θ : 1
    exact gpiPinn2_theta_update_eq G F T txSample zSample xTermSample V α ξ₁ ξ₂ η₁ θ₀ φCur θ
      (fun m ↦ hDiffVInt m θ) (fun m ↦ hDiffVTerm m θ)
  rw [hStep]

/-- At the initial inner step ($i = 0$, $\theta = \theta_0$), the GPI-CBU update simplifies via
$V_{\theta_0} - G = -(G - V_{\theta_0})$. -/
theorem gpiPinn2_theta_update_at_current_eq (ξ₁ ξ₂ η₁ : ℝ) (θ₀ : Θ) (φCur : Φ)
    (hDiffVInt : ∀ m : Fin M₁, DifferentiableAt ℝ (fun θ' ↦ V θ' (txSample m)) θ₀)
    (hDiffVTerm : ∀ m : Fin M₂, DifferentiableAt ℝ (fun θ' ↦ V θ' (T, xTermSample m)) θ₀) :
    θ₀ - η₁ • gradient (fun θ' ↦
        gpiPinn2ValueEmpLoss G F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ') θ₀ =
      θ₀ + ((2 * η₁ * ξ₁) / (M₁ : ℝ)) • ∑ m : Fin M₁,
          gpiPinnExtFreeHam G (txSample m).1 (txSample m).2 (zSample m) (V θ₀)
            (α φCur (txSample m)) • gradient (fun θ' ↦ V θ' (txSample m)) θ₀ -
        ((2 * η₁ * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂,
          (V θ₀ (T, xTermSample m) - F (xTermSample m)) •
            gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ₀ := by
  rw [gradient_gpiPinn2ValueEmpLoss_at_current G F T txSample zSample xTermSample
    V α ξ₁ ξ₂ θ₀ φCur hDiffVInt hDiffVTerm, smul_add, sub_add_eq_sub_sub, neg_smul, smul_neg,
    sub_neg_eq_add, smul_smul, smul_smul]
  have h1 : η₁ * (2 * ξ₁ / (M₁ : ℝ)) = 2 * η₁ * ξ₁ / (M₁ : ℝ) := by ring
  have h2 : η₁ * (2 * ξ₂ / (M₂ : ℝ)) = 2 * η₁ * ξ₂ / (M₂ : ℝ) := by ring
  rw [h1, h2]

end GpiPinn2ThetaGradients

section GpiPinn2ThetaJumpCtrl

variable {d k M₁ M₂ : ℕ} {E A Θ Φ : Type*}
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
  (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (γ : ℝ → EuclideanSpace ℝ (Fin d) → E → A → EuclideanSpace ℝ (Fin d))
  (ζ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
  (txSample : Fin M₁ → ℝ × EuclideanSpace ℝ (Fin d)) (zSample : Fin M₁ → E)
  (xTermSample : Fin M₂ → EuclideanSpace ℝ (Fin d))
  (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)

/-- For $G = G_\zeta$ (`jumpCtrlG`), evaluating $\nabla_\theta \widehat{\mathscr{L}}_1^{(k)}$ at
$\theta = \theta_0$ reduces $V_{\theta_0} - G_\zeta(V_{\theta_0})$ to $-\zeta \mathcal{G}$,
producing the coefficient $-(2\xi_1\zeta / M_1)$ on the interior sum. -/
theorem gradient_gpiPinn2ValueEmpLoss_jumpCtrlG_at_current (ξ₁ ξ₂ : ℝ) (θ₀ : Θ) (φCur : Φ)
    (hDiffVInt : ∀ m : Fin M₁, DifferentiableAt ℝ (fun θ' ↦ V θ' (txSample m)) θ₀)
    (hDiffVTerm : ∀ m : Fin M₂, DifferentiableAt ℝ (fun θ' ↦ V θ' (T, xTermSample m)) θ₀) :
    gradient (fun θ' ↦
        gpiPinn2ValueEmpLoss (fun t x z v a ↦ jumpCtrlG f β σ lam γ ζ v t x z a)
          F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ') θ₀ =
      -((2 * ξ₁ * ζ) / (M₁ : ℝ)) • ∑ m : Fin M₁,
        jumpCtrlCalG f β σ lam γ (V θ₀) (txSample m).1 (txSample m).2 (zSample m)
          (α φCur (txSample m)) • gradient (fun θ' ↦ V θ' (txSample m)) θ₀ +
      ((2 * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂, (V θ₀ (T, xTermSample m) - F (xTermSample m)) •
        gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ₀ := by
  rw [gradient_gpiPinn2ValueEmpLoss_at_current _ F T txSample zSample xTermSample
    V α ξ₁ ξ₂ θ₀ φCur hDiffVInt hDiffVTerm]
  congr 1
  simp_rw [gpiPinnExtFreeHam_jumpCtrlG]
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- For $G = G_\zeta$ (`jumpCtrlG`), evaluating `gpiPinn2ThetaStep` at the initial iterate
$\theta = \theta_0$ ($i = 0$) yields the explicit $\zeta$-scaled semi-gradient step with interior
factor $+(2\eta_1\xi_1\zeta / M_1)$. -/
theorem gpiPinn2ThetaStep_jumpCtrlG_at_current (ξ₁ ξ₂ η₁ : ℝ) (θ₀ : Θ) (φCur : Φ) :
    gpiPinn2ThetaStep (fun t x z v a ↦ jumpCtrlG f β σ lam γ ζ v t x z a)
        F T txSample zSample xTermSample V α ξ₁ ξ₂ η₁ θ₀ φCur θ₀ =
      θ₀ + ((2 * η₁ * ξ₁ * ζ) / (M₁ : ℝ)) • ∑ m : Fin M₁,
          jumpCtrlCalG f β σ lam γ (V θ₀) (txSample m).1 (txSample m).2 (zSample m)
            (α φCur (txSample m)) • gradient (fun θ' ↦ V θ' (txSample m)) θ₀ -
        ((2 * η₁ * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂,
          (V θ₀ (T, xTermSample m) - F (xTermSample m)) •
            gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ₀ := by
  rw [gpiPinn2ThetaStep_apply]
  congr 1
  simp_rw [val_sub_jumpCtrlG_eq, neg_smul, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- Initial ($i = 0$, $\theta = \theta_0$) GPI-CBU gradient descent step for `jumpCtrlG` with
scaling factor $\zeta \in \mathbb{R}$, yielding the interior coefficient
$+(2\eta_1\xi_1\zeta / M_1)$ multiplying $\mathcal{G}(t_m, x_m, z_m, \theta_0, \phi^{(k)})
\nabla_\theta V_{\theta_0}(t_m, x_m)$. -/
theorem gpiPinn2_theta_update_jumpCtrlG_at_current_eq (ξ₁ ξ₂ η₁ : ℝ) (θ₀ : Θ) (φCur : Φ)
    (hDiffVInt : ∀ m : Fin M₁, DifferentiableAt ℝ (fun θ' ↦ V θ' (txSample m)) θ₀)
    (hDiffVTerm : ∀ m : Fin M₂, DifferentiableAt ℝ (fun θ' ↦ V θ' (T, xTermSample m)) θ₀) :
    θ₀ - η₁ • gradient (fun θ' ↦
        gpiPinn2ValueEmpLoss (fun t x z v a ↦ jumpCtrlG f β σ lam γ ζ v t x z a)
          F T txSample zSample xTermSample V α ξ₁ ξ₂ θ₀ φCur θ') θ₀ =
      θ₀ + ((2 * η₁ * ξ₁ * ζ) / (M₁ : ℝ)) • ∑ m : Fin M₁,
          jumpCtrlCalG f β σ lam γ (V θ₀) (txSample m).1 (txSample m).2 (zSample m)
            (α φCur (txSample m)) • gradient (fun θ' ↦ V θ' (txSample m)) θ₀ -
        ((2 * η₁ * ξ₂) / (M₂ : ℝ)) • ∑ m : Fin M₂,
          (V θ₀ (T, xTermSample m) - F (xTermSample m)) •
            gradient (fun θ' ↦ V θ' (T, xTermSample m)) θ₀ := by
  rw [gpiPinn2_theta_update_eq _ F T txSample zSample xTermSample V α ξ₁ ξ₂ η₁ θ₀ φCur θ₀
      hDiffVInt hDiffVTerm,
    gpiPinn2ThetaStep_jumpCtrlG_at_current f β σ lam γ ζ F T txSample zSample xTermSample
      V α ξ₁ ξ₂ η₁ θ₀ φCur]

end GpiPinn2ThetaJumpCtrl

section GpiPinn2PhiGradients

variable {d M₁ : ℕ} {E A Θ Φ : Type*}
  [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  (𝒢 : ℝ → EuclideanSpace ℝ (Fin d) → E → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → A → ℝ)
  (txSample : Fin M₁ → ℝ × EuclideanSpace ℝ (Fin d)) (zSample : Fin M₁ → E)
  (V : Θ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : Φ → ℝ × EuclideanSpace ℝ (Fin d) → A)

/-- Exact Hilbert-space gradient $\nabla_\phi \widehat{\mathscr{L}}_2^{(k+1)}(\phi)$. -/
theorem gradient_gpiPinn2CtrlEmpLoss (θNext : Θ) (φ : Φ)
    (hDiffG : ∀ m : Fin M₁, DifferentiableAt ℝ
      (fun φ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m) (V θNext) (α φ' (txSample m))) φ) :
    gradient (fun φ' ↦ gpiPinn2CtrlEmpLoss 𝒢 txSample zSample V α θNext φ') φ =
      -((1 : ℝ) / (M₁ : ℝ)) • ∑ m : Fin M₁, gradient (fun φ' ↦
        𝒢 (txSample m).1 (txSample m).2 (zSample m) (V θNext) (α φ' (txSample m))) φ := by
  refine HasGradientAt.gradient ?_
  have hSum := hasGradientAt_sum (s := Finset.univ) fun m _ ↦ (hDiffG m).hasGradientAt
  simpa [neg_smul] using hasGradientAt_const_mul (-(1 / (M₁ : ℝ))) hSum

/-- Explicit expectation-free GPI-CBU control-parameter update map with learning rate $\eta_2$. -/
def gpiPinn2PhiStep (η₂ : ℝ) (θNext : Θ) (φ : Φ) : Φ :=
  φ + (η₂ / (M₁ : ℝ)) • ∑ m : Fin M₁, gradient (fun φ' ↦
    𝒢 (txSample m).1 (txSample m).2 (zSample m) (V θNext) (α φ' (txSample m))) φ

theorem gpiPinn2PhiStep_def (η₂ : ℝ) (θNext : Θ) :
    gpiPinn2PhiStep 𝒢 txSample zSample V α η₂ θNext = fun φ ↦ φ + (η₂ / (M₁ : ℝ)) • ∑ m : Fin M₁,
      gradient (fun φ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m)
        (V θNext) (α φ' (txSample m))) φ := by ext φ : 1; rw [gpiPinn2PhiStep]

@[simp, grind =]
theorem gpiPinn2PhiStep_apply (η₂ : ℝ) (θNext : Θ) (φ : Φ) :
    gpiPinn2PhiStep 𝒢 txSample zSample V α η₂ θNext φ = φ + (η₂ / (M₁ : ℝ)) • ∑ m : Fin M₁,
      gradient (fun φ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m)
        (V θNext) (α φ' (txSample m))) φ := by rw [gpiPinn2PhiStep]

/-- One GPI-CBU gradient step $\phi^{(k)} - \eta_2 \nabla_\phi \widehat{\mathscr{L}}_2^{(k+1)}$
equals `gpiPinn2PhiStep`. -/
theorem gpiPinn2_phi_update_eq (η₂ : ℝ) (θNext : Θ) (φCur : Φ)
    (hDiffG : ∀ m : Fin M₁, DifferentiableAt ℝ
      (fun φ' ↦ 𝒢 (txSample m).1 (txSample m).2 (zSample m) (V θNext) (α φ' (txSample m))) φCur) :
    φCur - η₂ • gradient (fun φ' ↦ gpiPinn2CtrlEmpLoss 𝒢 txSample zSample V α θNext φ') φCur =
      gpiPinn2PhiStep 𝒢 txSample zSample V α η₂ θNext φCur := by
  rw [gradient_gpiPinn2CtrlEmpLoss 𝒢 txSample zSample V α θNext φCur hDiffG, gpiPinn2PhiStep_apply,
    neg_smul, smul_neg, sub_neg_eq_add, smul_smul]; congr 2; ring

/-- Multi-step ($N_2$-step `Nat.iterate`) equivalence for `gpiPinn2PhiStep`. -/
theorem gpiPinn2_phi_iterate_update_eq (η₂ : ℝ) (θNext : Θ) (N₂ : ℕ) (φ₀ : Φ)
    (hDiffG : ∀ m : Fin M₁, Differentiable ℝ (fun φ' ↦
      𝒢 (txSample m).1 (txSample m).2 (zSample m) (V θNext) (α φ' (txSample m)))) :
    ((fun φ ↦ φ - η₂ • gradient
        (fun φ' ↦ gpiPinn2CtrlEmpLoss 𝒢 txSample zSample V α θNext φ') φ)^[N₂]) φ₀ =
      (gpiPinn2PhiStep 𝒢 txSample zSample V α η₂ θNext)^[N₂] φ₀ := by
  have hStep : (fun φ ↦ φ - η₂ • gradient
        (fun φ' ↦ gpiPinn2CtrlEmpLoss 𝒢 txSample zSample V α θNext φ') φ) =
      gpiPinn2PhiStep 𝒢 txSample zSample V α η₂ θNext := by
    ext φ : 1; exact gpiPinn2_phi_update_eq 𝒢 txSample zSample V α η₂ θNext φ (fun m ↦ hDiffG m φ)
  rw [hStep]

end GpiPinn2PhiGradients

end Papers.arxiv_2505_15602

end
