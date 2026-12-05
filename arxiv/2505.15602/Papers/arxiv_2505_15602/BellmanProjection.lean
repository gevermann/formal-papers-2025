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

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2505_15602.Verification

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Feynman--Kac Policy PIDE, Expectation-Free `L²` Bellman Projection, and Random Realization

Formalization of Section 2 Theorem 2.1 (Feynman--Kac Formula), Section 4
(`\label{sec:cbu}`, GPI-CBU) scaled operator `G_ζ`, Proposition 4.1, continuous-time Bellman
policy-evaluation optimality (Footnote 5 `T^α_ζ`), Appendix A.2, and a genuine random
jump-diffusion non-vacuity realization from Patrick Cheridito, Jean-Loup Dupret, and Donatien
Hainaut, *"Deep Learning for Continuous-Time Stochastic Control with Jumps"* (`arXiv:2505.15602v3`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `GPI2.tex`:
  * Section 2, Theorem 2.1 and Appendix A.2:
    `jumpCtrlMarkovPolicyReward`, `jumpCtrlMarkovPolicyReward_at_terminal`,
    `jumpCtrl_policyReward_extHamiltonian_eq_zero`, `jumpCtrl_feynmanKac`.
  * Section 4, Proposition 4.1, and Appendix A.2:
    `integral_jumpCtrlG_eq_self_of_lyapunov`, `jumpCtrlCondL2Loss`, `jumpCtrlL2Loss`,
    `jumpCtrlCondL2Loss_eq_bellmanOp_add_sq`, `jumpCtrlCondL2Loss_eq_add_sq`,
    `jumpCtrl_l2_projection_identity`, `jumpCtrl_l2_minimizer`, `jumpCtrl_l2_eq_ae_of_minimizer`,
    `jumpCtrlEnnrealMse`, `jumpCtrlSpatialEnnrealMse`, `jumpCtrlEnnrealMse_eq_bellmanOp_add`,
    `jumpCtrlEnnrealMse_minimizer_of_extHamiltonian_eq_zero`, `jumpCtrl_prop2_lintegral_minimizer`,
    `jumpCtrl_prop2_spatial_lintegral_minimizer`, `jumpCtrl_prop2_spatial_eq_ae_of_minimizer`,
    `jumpCtrlRecursiveBellmanLoss`, `jumpCtrlRecursiveBellmanLoss_eq_add`,
    `jumpCtrlRecursiveBellmanLoss_bellmanOp_le`.
  * Genuine random jump-diffusion realization: `jumpCtrl_verification_nonvacuous`.

## Formalization notes

None. -/

public section
noncomputable section
namespace Papers.arxiv_2505_15602
open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix RealInnerProductSpace

/-! ### Expectation-free `L²` projection, Feynman--Kac PIDE, and Borel MSE optimality -/
section L2Projection
variable {d k : ℕ} {A Z Ω : Type*}

private lemma integral_sub_sq_eq_mean_add [MeasurableSpace Z] {μZ : Measure Z}
    [IsProbabilityMeasure μZ] {h : Z → ℝ} (hh_int : Integrable h μZ)
    (hmean_sq : Integrable (fun z ↦ ((∫ u, h u ∂μZ) - h z) ^ 2) μZ) (c : ℝ) :
    (∫ z, (c - h z) ^ 2 ∂μZ) = (∫ z, ((∫ u, h u ∂μZ) - h z) ^ 2 ∂μZ) + (c - ∫ u, h u ∂μZ) ^ 2 := by
  let m := ∫ u, h u ∂μZ
  rw [show (fun z ↦ (c - h z) ^ 2) = fun z ↦ ((m - h z) ^ 2 + (c - m) ^ 2) +
      2 * (c - m) * (m - h z) by ext z; ring,
    integral_add, integral_add hmean_sq (integrable_const _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_sub (integrable_const m) hh_int, integral_const,
    probReal_univ, one_smul, sub_self, mul_zero, add_zero]
  · exact hmean_sq.add (integrable_const _)
  · exact ((integrable_const m).sub hh_int).const_mul _

section BasicL2
variable [MeasurableSpace Z] (μZ : Measure Z) (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
  (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
  (ζ : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin d) → A)

/-- If `Vα` satisfies `ℋ(t, x, Vα, α(t, x)) = 0` at `(t, x)`, then
`𝔼^𝒵[G_ζ(t, x, Z₁, Vα, α(t, x))] = Vα(t, x)` for every scaling factor `ζ : ℝ`. -/
theorem integral_jumpCtrlG_eq_self_of_lyapunov [IsProbabilityMeasure μZ]
    (Vα : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hInt : Integrable (fun z ↦ jumpCtrlJumpDiff γ Vα t x z (α t x)) μZ)
    (hLyap : jumpCtrlExtHamiltonian μZ f β σ lam γ Vα t x (α t x) = 0) :
    (∫ z, jumpCtrlG f β σ lam γ ζ Vα t x z (α t x) ∂μZ) = Vα (t, x) := by
  rw [integral_jumpCtrlG_eq_add_jumpCtrlExtHamiltonian μZ f β σ lam γ ζ Vα t x (α t x) hInt,
    hLyap, mul_zero, add_zero]

/-- Conditional `L²(μZ)` squared-error loss `𝔼^𝒵[(g(t, x) - G_ζ(t, x, Z₁, v, α(t, x)))²]`. -/
def jumpCtrlCondL2Loss (v g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, (g (t, x) - jumpCtrlG f β σ lam γ ζ v t x z (α t x)) ^ 2 ∂μZ
theorem jumpCtrlCondL2Loss_def (v g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : jumpCtrlCondL2Loss μZ f β
    σ lam γ ζ α v g = fun t x ↦ ∫ z, (g (t, x) - jumpCtrlG f β σ lam γ ζ v t x z (α t x)) ^ 2 ∂μZ :=
  by ext t x; rw [jumpCtrlCondL2Loss]
@[simp, grind =] theorem jumpCtrlCondL2Loss_apply (v g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : jumpCtrlCondL2Loss μZ f β σ lam γ ζ α v g t x =
      ∫ z, (g (t, x) - jumpCtrlG f β σ lam γ ζ v t x z (α t x)) ^ 2 ∂μZ := by
  rw [jumpCtrlCondL2Loss]

/-- Measure-integrated squared-error loss `∫ jumpCtrlCondL2Loss(t, x) dμ(t, x)`. -/
def jumpCtrlL2Loss (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
    (v g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ p, jumpCtrlCondL2Loss μZ f β σ lam γ ζ α v g p.1 p.2 ∂μ
theorem jumpCtrlL2Loss_def (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
    (v g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : jumpCtrlL2Loss μZ f β σ lam γ ζ α μ v g =
      ∫ p, jumpCtrlCondL2Loss μZ f β σ lam γ ζ α v g p.1 p.2 ∂μ := by rw [jumpCtrlL2Loss]
@[simp, grind =] theorem jumpCtrlL2Loss_apply (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
    (v g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : jumpCtrlL2Loss μZ f β σ lam γ ζ α μ v g =
      ∫ p, jumpCtrlCondL2Loss μZ f β σ lam γ ζ α v g p.1 p.2 ∂μ := by rw [jumpCtrlL2Loss]

/-- Conditional `L²(μZ)` orthogonal decomposition around the Bellman operator `T^α_ζ vPrev`. -/
theorem jumpCtrlCondL2Loss_eq_bellmanOp_add_sq [IsProbabilityMeasure μZ]
    (vPrev g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hIntDiff : Integrable (fun z ↦ jumpCtrlJumpDiff γ vPrev t x z (α t x)) μZ)
    (hIntSq : Integrable (fun z ↦ (jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev t x -
      jumpCtrlG f β σ lam γ ζ vPrev t x z (α t x)) ^ 2) μZ) :
    jumpCtrlCondL2Loss μZ f β σ lam γ ζ α vPrev g t x = jumpCtrlCondL2Loss μZ f β σ lam γ ζ α
        vPrev (Function.uncurry (jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev)) t x +
      (g (t, x) - jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev t x) ^ 2 := by
  have hG_int : Integrable (fun z ↦ jumpCtrlG f β σ lam γ ζ vPrev t x z (α t x)) μZ := by
    rw [show (fun z ↦ jumpCtrlG f β σ lam γ ζ vPrev t x z (α t x)) = fun z ↦ (vPrev (t, x) +
        ζ * (jumpCtrlTimeDeriv vPrev t x + f t x (α t x) +
          jumpCtrlDiffusionOp β σ vPrev t x (α t x))) +
      (ζ * lam t x (α t x)) * jumpCtrlJumpDiff γ vPrev t x z (α t x) by
      ext z; rw [jumpCtrlG_apply]; ring]
    exact (integrable_const _).add (hIntDiff.const_mul _)
  have hB := integral_jumpCtrlG_eq_jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev t x hIntDiff
  rw [jumpCtrlCondL2Loss_apply, jumpCtrlCondL2Loss_apply, Function.uncurry_apply_pair,
    integral_sub_sq_eq_mean_add hG_int (by rwa [hB]) (g (t, x)), hB]

/-- Conditional bias-variance decomposition at `(t, x)` when `ℋ(t, x, Vα, α(t, x)) = 0`, valid for
every scaling factor `ζ : ℝ`. -/
theorem jumpCtrlCondL2Loss_eq_add_sq [IsProbabilityMeasure μZ]
    (Vα g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hIntDiff : Integrable (fun z ↦ jumpCtrlJumpDiff γ Vα t x z (α t x)) μZ)
    (hIntSq : Integrable (fun z ↦ (Vα (t, x) - jumpCtrlG f β σ lam γ ζ Vα t x z (α t x)) ^ 2) μZ)
    (hLyap : jumpCtrlExtHamiltonian μZ f β σ lam γ Vα t x (α t x) = 0) :
    jumpCtrlCondL2Loss μZ f β σ lam γ ζ α Vα g t x =
      jumpCtrlCondL2Loss μZ f β σ lam γ ζ α Vα Vα t x + (g (t, x) - Vα (t, x)) ^ 2 := by
  have hB : jumpCtrlBellmanOp μZ f β σ lam γ ζ α Vα t x = Vα (t, x) :=
    jumpCtrlBellmanOp_eq_self_of_extHamiltonian_eq_zero μZ f β σ lam γ ζ α Vα t x hLyap
  rw [jumpCtrlCondL2Loss_eq_bellmanOp_add_sq μZ f β σ lam γ ζ α Vα g t x hIntDiff (by rwa [hB]),
    jumpCtrlCondL2Loss_apply, jumpCtrlCondL2Loss_apply, Function.uncurry_apply_pair, hB]

/-- Orthogonal `L²` projection identity for `jumpCtrlL2Loss` under the Lyapunov equation. -/
theorem jumpCtrl_l2_projection_identity [IsProbabilityMeasure μZ]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (Vα g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hIntDiff : ∀ᵐ p ∂μ, Integrable (fun z ↦ jumpCtrlJumpDiff γ Vα p.1 p.2 z (α p.1 p.2)) μZ)
    (hIntSq : ∀ᵐ p ∂μ, Integrable
      (fun z ↦ (Vα p - jumpCtrlG f β σ lam γ ζ Vα p.1 p.2 z (α p.1 p.2)) ^ 2) μZ)
    (hLyap : ∀ᵐ p ∂μ, jumpCtrlExtHamiltonian μZ f β σ lam γ Vα p.1 p.2 (α p.1 p.2) = 0)
    (hIntBase : Integrable (fun p ↦ jumpCtrlCondL2Loss μZ f β σ lam γ ζ α Vα Vα p.1 p.2) μ)
    (hIntErr : Integrable (fun p ↦ (g p - Vα p) ^ 2) μ) :
    jumpCtrlL2Loss μZ f β σ lam γ ζ α μ Vα g =
      jumpCtrlL2Loss μZ f β σ lam γ ζ α μ Vα Vα + ∫ p, (g p - Vα p) ^ 2 ∂μ := by
  rw [jumpCtrlL2Loss_apply, jumpCtrlL2Loss_apply, integral_congr_ae ((hIntDiff.and (hIntSq.and
    hLyap)).mono fun p ⟨hD, hS, hL⟩ ↦ jumpCtrlCondL2Loss_eq_add_sq μZ f β σ lam γ ζ α Vα g p.1 p.2
    hD hS hL), integral_add hIntBase hIntErr]

/-- Square-integrable `L²` minimizer property of `Vα` for `jumpCtrlL2Loss`. -/
theorem jumpCtrl_l2_minimizer [IsProbabilityMeasure μZ]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (Vα g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hIntDiff : ∀ᵐ p ∂μ, Integrable (fun z ↦ jumpCtrlJumpDiff γ Vα p.1 p.2 z (α p.1 p.2)) μZ)
    (hIntSq : ∀ᵐ p ∂μ, Integrable
      (fun z ↦ (Vα p - jumpCtrlG f β σ lam γ ζ Vα p.1 p.2 z (α p.1 p.2)) ^ 2) μZ)
    (hLyap : ∀ᵐ p ∂μ, jumpCtrlExtHamiltonian μZ f β σ lam γ Vα p.1 p.2 (α p.1 p.2) = 0)
    (hIntBase : Integrable (fun p ↦ jumpCtrlCondL2Loss μZ f β σ lam γ ζ α Vα Vα p.1 p.2) μ)
    (hIntErr : Integrable (fun p ↦ (g p - Vα p) ^ 2) μ) :
    jumpCtrlL2Loss μZ f β σ lam γ ζ α μ Vα Vα ≤ jumpCtrlL2Loss μZ f β σ lam γ ζ α μ Vα g := by
  rw [jumpCtrl_l2_projection_identity μZ f β σ lam γ ζ α μ Vα g hIntDiff hIntSq hLyap hIntBase
    hIntErr]; linarith [integral_nonneg (μ := μ) fun p ↦ sq_nonneg (g p - Vα p)]

/-- Almost-everywhere uniqueness of any square-integrable minimizer of `jumpCtrlL2Loss`. -/
theorem jumpCtrl_l2_eq_ae_of_minimizer [IsProbabilityMeasure μZ]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (Vα g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hIntDiff : ∀ᵐ p ∂μ, Integrable (fun z ↦ jumpCtrlJumpDiff γ Vα p.1 p.2 z (α p.1 p.2)) μZ)
    (hIntSq : ∀ᵐ p ∂μ, Integrable
      (fun z ↦ (Vα p - jumpCtrlG f β σ lam γ ζ Vα p.1 p.2 z (α p.1 p.2)) ^ 2) μZ)
    (hLyap : ∀ᵐ p ∂μ, jumpCtrlExtHamiltonian μZ f β σ lam γ Vα p.1 p.2 (α p.1 p.2) = 0)
    (hIntBase : Integrable (fun p ↦ jumpCtrlCondL2Loss μZ f β σ lam γ ζ α Vα Vα p.1 p.2) μ)
    (hIntErr : Integrable (fun p ↦ (g p - Vα p) ^ 2) μ) (hmin : jumpCtrlL2Loss μZ f β σ lam γ ζ α μ
      Vα g ≤ jumpCtrlL2Loss μZ f β σ lam γ ζ α μ Vα Vα) : g =ᵐ[μ] Vα := by
  have := jumpCtrl_l2_projection_identity μZ f β σ lam γ ζ α μ Vα g hIntDiff hIntSq hLyap hIntBase
    hIntErr
  exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hIntErr).1
    (by linarith [integral_nonneg (μ := μ) fun p ↦ sq_nonneg (g p - Vα p)])).mono fun _ hp ↦
    sub_eq_zero.1 (sq_eq_zero_iff.1 hp)
end BasicL2

section PolicyLyapunov
/-- Policy reward functional `V^α(t, x) := jumpCtrlPolicyReward P T f F (Xfam t x) α t`
associated with a Markov family of controlled state processes `Xfam t x`. -/
def jumpCtrlMarkovPolicyReward [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xfam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (α : ℝ → EuclideanSpace ℝ (Fin d) → A) : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
  fun p ↦ jumpCtrlPolicyReward P T f F (Xfam p.1 p.2) α p.1

theorem jumpCtrlMarkovPolicyReward_def [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xfam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (α : ℝ → EuclideanSpace ℝ (Fin d) → A) :
    jumpCtrlMarkovPolicyReward P T f F Xfam α =
      fun p ↦ jumpCtrlPolicyReward P T f F (Xfam p.1 p.2) α p.1 := by
  ext p
  rw [jumpCtrlMarkovPolicyReward]

@[simp, grind =]
theorem jumpCtrlMarkovPolicyReward_apply [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xfam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (α : ℝ → EuclideanSpace ℝ (Fin d) → A) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlMarkovPolicyReward P T f F Xfam α (t, x) =
      jumpCtrlPolicyReward P T f F (Xfam t x) α t := by
  rw [jumpCtrlMarkovPolicyReward]

/-- Derivation of the pointwise policy PIDE `ℋ(t, x, V^α, α(t, x)) = 0`
for the policy reward functional `V^α = jumpCtrlMarkovPolicyReward P T f F Xfam α`: localized
Itô–Dynkin (`SolvesJumpDiffusionDynkin` on `[t, h]`) combined with the policy Dynamic Programming
Principle on `[t, h]` and right-continuity at `(t, x)` proves `ℋ(t, x, V^α, α(t, x)) = 0`. -/
theorem jumpCtrl_policyReward_extHamiltonian_eq_zero [MeasurableSpace Z] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μZ : Measure Z) {T : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {U : Set A}
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (Xfam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (α : ℝ → EuclideanSpace ℝ (Fin d) → A) {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hVα_mem : jumpCtrlMarkovPolicyReward P T f F Xfam α ∈ 𝒟) {h₀ : ℝ} (hh₀ : t < h₀)
    (hdyn : ∀ h ∈ Set.Ioc t h₀, SolvesJumpDiffusionDynkin P μZ h D U 𝒟 β σ lam γ (Xfam t x)
      (fun s ω ↦ α s (Xfam t x s ω)) t x)
    (hf_int : ∀ h ∈ Set.Ioc t h₀, (∀ᵐ ω ∂P, IntervalIntegrable
      (fun s ↦ f s (Xfam t x s ω) (α s (Xfam t x s ω))) volume t h) ∧ Integrable (fun ω ↦
        ∫ s in t..h, f s (Xfam t x s ω) (α s (Xfam t x s ω))) P)
    (hdpp : ∀ h ∈ Set.Ioc t h₀, jumpCtrlMarkovPolicyReward P T f F Xfam α (t, x) = ∫ ω,
      ((∫ s in t..h, f s (Xfam t x s ω) (α s (Xfam t x s ω))) +
        jumpCtrlMarkovPolicyReward P T f F Xfam α (h, Xfam t x h ω)) ∂P)
    (hX_right : ∀ᵐ ω ∂P, Tendsto (fun s ↦ Xfam t x s ω) (𝓝[>] t) (𝓝 x))
    (hH_cont : ContinuousWithinAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      jumpCtrlExtHamiltonian μZ f β σ lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α) p.1 p.2
        (α p.1 p.2)) (Set.Ici t ×ˢ D) (t, x))
    {B : Ω → ℝ} (hB_int : Integrable B P) (hB_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioo t h₀,
      |jumpCtrlExtHamiltonian μZ f β σ lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α)
        s (Xfam t x s ω) (α s (Xfam t x s ω))| ≤ B ω) :
    jumpCtrlExtHamiltonian μZ f β σ lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α) t x
      (α t x) = 0 := by
  let Vα := jumpCtrlMarkovPolicyReward P T f F Xfam α
  let φ : Ω → ℝ → ℝ := fun ω s ↦
    jumpCtrlExtHamiltonian μZ f β σ lam γ Vα s (Xfam t x s ω) (α s (Xfam t x s ω))
  let c : ℝ := jumpCtrlExtHamiltonian μZ f β σ lam γ Vα t x (α t x)
  let δ : ℝ := h₀ - t
  have hδ : 0 < δ := sub_pos.mpr hh₀
  let r : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ div_pos hδ (by positivity)
  have hr_lt : ∀ n : ℕ, r n < δ := fun n ↦ div_lt_self hδ (by norm_cast; omega)
  let h : ℕ → ℝ := fun n ↦ t + r n
  have hh_mem : ∀ n : ℕ, h n ∈ Set.Ioc t h₀ := fun n ↦
    ⟨lt_add_of_pos_right t (hr_pos n), by dsimp [h, δ]; linarith [hr_lt n]⟩
  have hφ_prop : ∀ n : ℕ, Integrable (fun ω ↦ ∫ s in t..(h n), φ ω s) P ∧
      (∫ ω, (∫ s in t..(h n), φ ω s) ∂P) = 0 := by
    intro n
    obtain ⟨_, _, _, hgen⟩ := (solvesJumpDiffusionDynkin_iff ..).1 (hdyn (h n) (hh_mem n))
    obtain ⟨hg_p, hV_i, hg_i, hdynkin⟩ := hgen Vα hVα_mem
    obtain ⟨hf_p, hf_i⟩ := hf_int (h n) (hh_mem n)
    have hsum_zero : (∫ ω, (∫ s in t..(h n), f s (Xfam t x s ω) (α s (Xfam t x s ω))) ∂P) +
        (∫ ω, (∫ s in t..(h n), jumpCtrlGenerator μZ β σ lam γ Vα s (Xfam t x s ω)
          (α s (Xfam t x s ω))) ∂P) = 0 := by
      have h1 := hdpp (h n) (hh_mem n)
      change Vα (t, x) = _ at h1
      rw [integral_add hf_i hV_i, hdynkin] at h1
      linarith
    have hcongr : (fun ω ↦ ∫ s in t..(h n), φ ω s) =ᵐ[P] fun ω ↦
        (∫ s in t..(h n), f s (Xfam t x s ω) (α s (Xfam t x s ω))) +
        (∫ s in t..(h n), jumpCtrlGenerator μZ β σ lam γ Vα s (Xfam t x s ω)
          (α s (Xfam t x s ω))) :=
      (hf_p.and hg_p).mono fun ω ⟨hf, hg⟩ ↦ by
        dsimp only
        rw [← intervalIntegral.integral_add hf hg]
        exact intervalIntegral.integral_congr fun s _ ↦
          jumpCtrlExtHamiltonian_eq_add_generator μZ f β σ lam γ Vα s (Xfam t x s ω)
            (α s (Xfam t x s ω))
    refine ⟨(hf_i.add hg_i).congr hcongr.symm, ?_⟩
    rw [integral_congr_ae hcongr, integral_add hf_i hg_i, hsum_zero]
  let I : ℕ → Ω → ℝ := fun n ω ↦ (r n)⁻¹ * ∫ s in t..(h n), φ ω s
  have hI_meas : ∀ n : ℕ, AEStronglyMeasurable (I n) P := fun n ↦
    ((hφ_prop n).1.const_mul (r n)⁻¹).aestronglyMeasurable
  have hI_zero : ∀ n : ℕ, (∫ ω, I n ω ∂P) = 0 := fun n ↦ by
    dsimp only [I]
    rw [integral_const_mul, (hφ_prop n).2, mul_zero]
  have hI_bound : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖I n ω‖ ≤ B ω := fun n ↦ hB_bound.mono fun ω hω ↦ by
    have hle : ‖∫ s in t..(h n), φ ω s‖ ≤ B ω * |h n - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le (lt_add_of_pos_right t (hr_pos n)).le] at hs
      exact hω s ⟨hs.1, lt_of_le_of_lt hs.2 (by
        have hhn_eq : h n = t + r n := rfl
        have hδ_eq : δ = h₀ - t := rfl
        linarith [hr_lt n, hhn_eq, hδ_eq])⟩
    have hsub : |h n - t| = r n := by dsimp [h]; rw [add_sub_cancel_left, abs_of_pos (hr_pos n)]
    rw [hsub] at hle
    dsimp only [I]
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hr_pos n)]
    calc
      (r n)⁻¹ * ‖∫ s in t..(h n), φ ω s‖ ≤ (r n)⁻¹ * (B ω * r n) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (hr_pos n).le)
      _ = B ω := by field_simp [(hr_pos n).ne']
  have hφ_int_h₀ : ∀ᵐ ω ∂P, IntervalIntegrable (φ ω) volume t h₀ := by
    have hh₀_mem : h₀ ∈ Set.Ioc t h₀ := Set.right_mem_Ioc.mpr hh₀
    obtain ⟨_, _, _, hgen⟩ := (solvesJumpDiffusionDynkin_iff ..).1 (hdyn h₀ hh₀_mem)
    obtain ⟨hg_p, _, _, _⟩ := hgen Vα hVα_mem
    obtain ⟨hf_p, _⟩ := hf_int h₀ hh₀_mem
    exact (hf_p.and hg_p).mono fun ω ⟨hf, hg⟩ ↦ (hf.add hg).congr fun s _ ↦
      (jumpCtrlExtHamiltonian_eq_add_generator μZ f β σ lam γ Vα s (Xfam t x s ω)
        (α s (Xfam t x s ω))).symm
  have hX_D_h₀ : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ico t h₀, Xfam t x s ω ∈ D :=
    ((solvesJumpDiffusionDynkin_iff ..).1 (hdyn h₀ (Set.right_mem_Ioc.mpr hh₀))).2.1.mono
      fun _ hω s hs ↦ (hω s hs).1
  have hI_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ I n ω) atTop (𝓝 c) :=
    ((hX_D_h₀.and hX_right).and hφ_int_h₀).mono fun ω ⟨⟨hDω, hRω⟩, hIntω⟩ ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨η, hη, hHη⟩ := Metric.tendsto_nhdsWithin_nhds.1 hH_cont (ε / 2) hε2
      obtain ⟨η₁, hη₁, hXη₁⟩ := Metric.tendsto_nhdsWithin_nhds.1 hRω η hη
      have hr_tend : Tendsto r atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hr_tend) (min η η₁) (lt_min hη hη₁)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hrn_lt : r n < min η η₁ := by
        simpa [Real.dist_eq, abs_of_pos (hr_pos n)] using hN n hn
      have hrn_η : r n < η := lt_of_lt_of_le hrn_lt (min_le_left _ _)
      have hrn_η₁ : r n < η₁ := lt_of_lt_of_le hrn_lt (min_le_right _ _)
      have hhn_eq : h n = t + r n := rfl
      have hδ_eq : δ = h₀ - t := rfl
      have hInt_n : IntervalIntegrable (φ ω) volume t (h n) :=
        hIntω.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          ((Set.uIcc_of_le hh₀.le).symm ▸ ⟨(hh_mem n).1.le, (hh_mem n).2⟩))
      have hdiff_eq : I n ω - c = (r n)⁻¹ * ∫ s in t..(h n), (φ ω s - c) := by
        dsimp only [I]
        rw [intervalIntegral.integral_sub hInt_n intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, show h n - t = r n by dsimp [h]; ring]
        field_simp [(hr_pos n).ne']
      have hnorm : ‖I n ω - c‖ ≤ ε / 2 := by
        rw [hdiff_eq, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hr_pos n)]
        have hint_le : ‖∫ s in t..(h n), (φ ω s - c)‖ ≤ (ε / 2) * |h n - t| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [Set.uIoc_of_le (lt_add_of_pos_right t (hr_pos n)).le] at hs
          have hs_mem_Ioo : s ∈ Set.Ioo t (t + η₁) :=
            ⟨hs.1, by linarith [hs.2, hrn_η₁, hhn_eq]⟩
          have hs_mem_Ico : s ∈ Set.Ico t h₀ :=
            ⟨hs.1.le, by linarith [hs.2, hr_lt n, hhn_eq, hδ_eq]⟩
          have hdx : dist (Xfam t x s ω) x < η :=
            hXη₁ hs_mem_Ioo.1 (by simpa [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)] using
              sub_lt_iff_lt_add'.2 hs_mem_Ioo.2)
          have hdt : dist s t < η := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
            have : s - t ≤ r n := by linarith [hs.2, hhn_eq]
            exact lt_of_le_of_lt this hrn_η
          have hdist : dist (s, Xfam t x s ω) (t, x) < η := by
            rw [Prod.dist_eq]; exact max_lt hdt hdx
          have hmem : (s, Xfam t x s ω) ∈ Set.Ici t ×ˢ D := ⟨hs.1.le, hDω s hs_mem_Ico⟩
          exact (hHη hmem hdist).le
        rw [show |h n - t| = r n by
          rw [hhn_eq, add_sub_cancel_left, abs_of_pos (hr_pos n)]] at hint_le
        calc
          (r n)⁻¹ * ‖∫ s in t..(h n), (φ ω s - c)‖ ≤ (r n)⁻¹ * ((ε / 2) * r n) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 (hr_pos n).le)
          _ = ε / 2 := by field_simp [(hr_pos n).ne']
      rw [Real.dist_eq, ← Real.norm_eq_abs]
      exact lt_of_le_of_lt hnorm (half_lt_self hε)
  have htend := tendsto_integral_of_dominated_convergence B hI_meas hB_int hI_bound hI_lim
  simp_rw [hI_zero, integral_const, probReal_univ, one_smul] at htend
  exact (tendsto_const_nhds_iff.mp htend).symm

/-- Terminal reward identity `V^α(T, x) = F(x)` whenever `Xfam T x T =ᵐ[P] fun _ ↦ x`. -/
theorem jumpCtrlMarkovPolicyReward_at_terminal [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xfam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (α : ℝ → EuclideanSpace ℝ (Fin d) → A) {x : EuclideanSpace ℝ (Fin d)}
    (hInit : Xfam T x T =ᵐ[P] fun _ ↦ x) :
    jumpCtrlMarkovPolicyReward P T f F Xfam α (T, x) = F x := by
  rw [jumpCtrlMarkovPolicyReward_apply, jumpCtrlPolicyReward_apply]
  refine (integral_congr_ae (hInit.mono fun ω hω ↦ ?_)).trans
    (by rw [integral_const, probReal_univ, one_smul])
  rw [intervalIntegral.integral_same, zero_add, hω]

/-- **Theorem 2.1 (Feynman--Kac Formula)**: for a Markov family `Xfam` and
feedback control `α`, if `V^α = jumpCtrlMarkovPolicyReward P T f F Xfam α` belongs to `𝒟` and
satisfies the localized Dynkin problem and policy DPP on `[0, T) × D` with terminal initialization
`Xfam T x T =ᵐ[P] fun _ ↦ x` on `D`, then `V^α` solves the policy PIDE
`∂_t V^α(t, x) + H(t, x, V^α, α(t, x)) = 0` on `[0, T) × D` and `V^α(T, x) = F(x)` on `D`. -/
theorem jumpCtrl_feynmanKac [MeasurableSpace Z] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μZ : Measure Z) {T : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {U : Set A}
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (Xfam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (α : ℝ → EuclideanSpace ℝ (Fin d) → A)
    (hVα_mem : jumpCtrlMarkovPolicyReward P T f F Xfam α ∈ 𝒟)
    (hMarkov_dpp : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∃ h₀ ∈ Set.Ioc t T,
      (∀ h ∈ Set.Ioc t h₀, SolvesJumpDiffusionDynkin P μZ h D U 𝒟 β σ lam γ (Xfam t x)
        (fun s ω ↦ α s (Xfam t x s ω)) t x) ∧
      (∀ h ∈ Set.Ioc t h₀, (∀ᵐ ω ∂P, IntervalIntegrable
        (fun s ↦ f s (Xfam t x s ω) (α s (Xfam t x s ω))) volume t h) ∧ Integrable (fun ω ↦
          ∫ s in t..h, f s (Xfam t x s ω) (α s (Xfam t x s ω))) P) ∧
      (∀ h ∈ Set.Ioc t h₀, jumpCtrlMarkovPolicyReward P T f F Xfam α (t, x) = ∫ ω,
        ((∫ s in t..h, f s (Xfam t x s ω) (α s (Xfam t x s ω))) +
          jumpCtrlMarkovPolicyReward P T f F Xfam α (h, Xfam t x h ω)) ∂P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun s ↦ Xfam t x s ω) (𝓝[>] t) (𝓝 x)) ∧
      ContinuousWithinAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlExtHamiltonian μZ f β σ
        lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α) p.1 p.2 (α p.1 p.2))
        (Set.Ici t ×ˢ D) (t, x) ∧
      ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioo t h₀,
        |jumpCtrlExtHamiltonian μZ f β σ lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α) s
          (Xfam t x s ω) (α s (Xfam t x s ω))| ≤ B ω)
    (hTermInit : ∀ x ∈ D, Xfam T x T =ᵐ[P] fun _ ↦ x) :
    (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, jumpCtrlExtHamiltonian μZ f β σ lam γ
      (jumpCtrlMarkovPolicyReward P T f F Xfam α) t x (α t x) = 0) ∧
    (∀ x ∈ D, jumpCtrlMarkovPolicyReward P T f F Xfam α (T, x) = F x) := by
  refine ⟨fun t ht x hx ↦ ?_, fun x hx ↦
    jumpCtrlMarkovPolicyReward_at_terminal T f F Xfam α (hTermInit x hx)⟩
  obtain ⟨h₀, hh₀, hdyn, hf_int, hdpp, hX_right, hH_cont, B, hB_int, hB_bound⟩ :=
    hMarkov_dpp t ht x hx
  exact jumpCtrl_policyReward_extHamiltonian_eq_zero μZ f F β σ lam γ Xfam α hVα_mem hh₀.1 hdyn
    hf_int hdpp hX_right hH_cont hB_int hB_bound
end PolicyLyapunov

section EnnrealDefs
variable [MeasurableSpace Ω] (P : Measure Ω) (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
  (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
  (ζ : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin d) → A)

/-- Extended-real (`ℝ≥0∞`) mean-square error `𝔼[(g(t, Xt) - G_ζ(t, Xt, Z₁, v, α(t, Xt)))²]`
over all Borel measurable functions `g`, taking `⊤` when `g(t, Xt)` is not square-integrable. -/
def jumpCtrlEnnrealMse (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (Xt : Ω → EuclideanSpace ℝ (Fin d))
    (Z1 : Ω → Z) (t : ℝ) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal
  ((g (t, Xt ω) - jumpCtrlG f β σ lam γ ζ v t (Xt ω) (Z1 ω) (α t (Xt ω))) ^ 2) ∂P

theorem jumpCtrlEnnrealMse_def (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Xt : Ω → EuclideanSpace ℝ (Fin d)) (Z1 : Ω → Z) (t : ℝ) : jumpCtrlEnnrealMse P f β σ lam γ
      ζ α v Xt Z1 t = fun g ↦ ∫⁻ ω, ENNReal.ofReal ((g (t, Xt ω) - jumpCtrlG f β σ lam γ ζ v t
        (Xt ω) (Z1 ω) (α t (Xt ω))) ^ 2) ∂P := by ext g; rw [jumpCtrlEnnrealMse]

@[simp, grind =] theorem jumpCtrlEnnrealMse_apply (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Xt : Ω → EuclideanSpace ℝ (Fin d)) (Z1 : Ω → Z) (t : ℝ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : jumpCtrlEnnrealMse P f β σ lam γ ζ α v Xt Z1 t g =
      ∫⁻ ω, ENNReal.ofReal ((g (t, Xt ω) - jumpCtrlG f β σ lam γ ζ v t (Xt ω) (Z1 ω)
        (α t (Xt ω))) ^ 2) ∂P := by rw [jumpCtrlEnnrealMse]

/-- Extended-real (`ℝ≥0∞`) spatial mean-square error
`𝔼[(g(Yt) - G_ζ(t, Yt, Z₁, v, α(t, Yt)))²]` over spatial Borel measurable functions
`g : EuclideanSpace ℝ (Fin d) → ℝ` (Proposition 4.1). -/
def jumpCtrlSpatialEnnrealMse (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Yt : Ω → EuclideanSpace ℝ (Fin d)) (Z1 : Ω → Z) (t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal
    ((g (Yt ω) - jumpCtrlG f β σ lam γ ζ v t (Yt ω) (Z1 ω) (α t (Yt ω))) ^ 2) ∂P

theorem jumpCtrlSpatialEnnrealMse_def (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Yt : Ω → EuclideanSpace ℝ (Fin d)) (Z1 : Ω → Z) (t : ℝ) :
    jumpCtrlSpatialEnnrealMse P f β σ lam γ ζ α v Yt Z1 t = fun g ↦ ∫⁻ ω, ENNReal.ofReal
      ((g (Yt ω) - jumpCtrlG f β σ lam γ ζ v t (Yt ω) (Z1 ω) (α t (Yt ω))) ^ 2) ∂P := by
  ext g; rw [jumpCtrlSpatialEnnrealMse]

@[simp, grind =] theorem jumpCtrlSpatialEnnrealMse_apply (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Yt : Ω → EuclideanSpace ℝ (Fin d)) (Z1 : Ω → Z) (t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlSpatialEnnrealMse P f β σ lam γ ζ α v Yt Z1 t g = ∫⁻ ω, ENNReal.ofReal
      ((g (Yt ω) - jumpCtrlG f β σ lam γ ζ v t (Yt ω) (Z1 ω) (α t (Yt ω))) ^ 2) ∂P := by
  rw [jumpCtrlSpatialEnnrealMse]

theorem jumpCtrlSpatialEnnrealMse_eq_jumpCtrlEnnrealMse (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Yt : Ω → EuclideanSpace ℝ (Fin d)) (Z1 : Ω → Z) (t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlSpatialEnnrealMse P f β σ lam γ ζ α v Yt Z1 t g =
      jumpCtrlEnnrealMse P f β σ lam γ ζ α v Yt Z1 t (fun p ↦ g p.2) := by
  rw [jumpCtrlSpatialEnnrealMse_apply, jumpCtrlEnnrealMse_apply]

/-- Time-integrated recursive continuous-time Bellman policy evaluation objective
`𝔼[∫_{[0, T)} (vNext(t, X_t) - G_ζ(t, X_t, Z₁, vPrev, α(t, X_t)))² dt]`. -/
def jumpCtrlRecursiveBellmanLoss (T : ℝ) (vPrev : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (Z1 : Ω → Z)
    (vNext : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ := ∫⁻ ω, (∫⁻ t in Set.Ico (0 : ℝ) T,
  ENNReal.ofReal ((vNext (t, X t ω) - jumpCtrlG f β σ lam γ ζ vPrev t (X t ω) (Z1 ω) (α t
    (X t ω))) ^ 2)) ∂P

theorem jumpCtrlRecursiveBellmanLoss_def (T : ℝ) (vPrev : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (Z1 : Ω → Z) : jumpCtrlRecursiveBellmanLoss P f β σ lam γ
      ζ α T vPrev X Z1 = fun vNext ↦ ∫⁻ ω, (∫⁻ t in Set.Ico (0 : ℝ) T, ENNReal.ofReal
        ((vNext (t, X t ω) - jumpCtrlG f β σ lam γ ζ vPrev t (X t ω) (Z1 ω) (α t (X t ω))) ^ 2))
      ∂P := by ext vNext; rw [jumpCtrlRecursiveBellmanLoss]

@[simp, grind =] theorem jumpCtrlRecursiveBellmanLoss_apply (T : ℝ)
    (vPrev : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (Z1 : Ω → Z)
    (vNext : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlRecursiveBellmanLoss P f β σ lam γ ζ α T vPrev X Z1 vNext = ∫⁻ ω, (∫⁻ t in Set.Ico
      (0 : ℝ) T, ENNReal.ofReal ((vNext (t, X t ω) - jumpCtrlG f β σ lam γ ζ vPrev t (X t ω)
        (Z1 ω) (α t (X t ω))) ^ 2)) ∂P := by rw [jumpCtrlRecursiveBellmanLoss]
end EnnrealDefs

private lemma lintegral_sub_sq_eq_mean_add_and_le [MeasurableSpace Z] {μZ : Measure Z}
    [IsProbabilityMeasure μZ] {h : Z → ℝ} (hh_meas : Measurable h)
    (hh_sq_lt : (∫⁻ z, ENNReal.ofReal (h z ^ 2) ∂μZ) < ⊤) (c : ℝ) :
    (∫⁻ z, ENNReal.ofReal ((c - h z) ^ 2) ∂μZ) = (∫⁻ z, ENNReal.ofReal (((∫ u, h u ∂μZ) - h z) ^ 2)
      ∂μZ) + ENNReal.ofReal ((c - ∫ u, h u ∂μZ) ^ 2) ∧ (∫⁻ z, ENNReal.ofReal (((∫ u, h u ∂μZ) -
        h z) ^ 2) ∂μZ) ≤ ∫⁻ z, ENNReal.ofReal (h z ^ 2) ∂μZ := by
  have hh2_int : Integrable (fun z ↦ h z ^ 2) μZ := ⟨(hh_meas.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ sq_nonneg (h z))).2 hh_sq_lt⟩
  have hh_int : Integrable h μZ :=
    ((memLp_two_iff_integrable_sq hh_meas.aestronglyMeasurable).2 hh2_int).integrable one_le_two
  let m := ∫ u, h u ∂μZ
  have hsub_int : ∀ a : ℝ, Integrable (fun z ↦ (a - h z) ^ 2) μZ := fun a ↦ by
    rw [show (fun z ↦ (a - h z) ^ 2) = fun z ↦ (a ^ 2 - 2 * a * h z) + h z ^ 2 by ext z; ring]
    exact ((integrable_const _).sub (hh_int.const_mul _)).add hh2_int
  have hreal := fun a : ℝ ↦ integral_sub_sq_eq_mean_add hh_int (hsub_int m) a
  have h0 := hreal 0; simp only [zero_sub, even_two.neg_pow] at h0
  refine ⟨by rw [← ofReal_integral_eq_lintegral_ofReal (hsub_int c) (.of_forall fun _ ↦
      sq_nonneg _), ← ofReal_integral_eq_lintegral_ofReal (hsub_int m) (.of_forall fun _ ↦
      sq_nonneg _), hreal c, ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
      (sq_nonneg _)], ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hsub_int m) (.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hh2_int (.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg m])

section EnnrealBellman
variable [MeasurableSpace Z] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μZ : Measure Z} [IsProbabilityMeasure μZ] {T : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
  {U : Set A} {f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ}
  {β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ}
  {lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d)}
  {ζ : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin d) → A}

/-- Extended-real orthogonal decomposition of `jumpCtrlEnnrealMse` around the Bellman operator
`T^α_ζ vPrev` for any Borel measurable candidate `g`, with finiteness under `MemLp ... 2 P`. -/
theorem jumpCtrlEnnrealMse_eq_bellmanOp_add {vPrev : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Xt : Ω → EuclideanSpace ℝ (Fin d)} {Z1 : Ω → Z} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T)
    (hvPrev : IsInJumpCtrlClassV μZ T D U γ vPrev) (hαU : ∀ x ∈ D, α t x ∈ U)
    (hXt_meas : Measurable Xt) (hXt_D : ∀ᵐ ω ∂P, Xt ω ∈ D) (hZ1_meas : Measurable Z1)
    (hZ1_law : Measure.map Z1 P = μZ) (hIndep : IndepFun Xt Z1 P)
    (hG_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦
      jumpCtrlG f β σ lam γ ζ vPrev t p.1 p.2 (α t p.1)))
    (hG_L2 : MemLp (fun ω ↦ jumpCtrlG f β σ lam γ ζ vPrev t (Xt ω) (Z1 ω) (α t (Xt ω))) 2 P)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) :
    jumpCtrlEnnrealMse P f β σ lam γ ζ α vPrev Xt Z1 t g = jumpCtrlEnnrealMse P f β σ lam γ ζ α
        vPrev Xt Z1 t (Function.uncurry (jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev)) +
      ∫⁻ ω, ENNReal.ofReal ((g (t, Xt ω) - jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev t
        (Xt ω)) ^ 2) ∂P ∧ jumpCtrlEnnrealMse P f β σ lam γ ζ α vPrev Xt Z1 t
      (Function.uncurry (jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev)) < ⊤ := by
  let Gxz : EuclideanSpace ℝ (Fin d) × Z → ℝ :=
    fun p ↦ jumpCtrlG f β σ lam γ ζ vPrev t p.1 p.2 (α t p.1)
  let Bx : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ z, Gxz (x, z) ∂μZ
  have hBx_meas : Measurable Bx := hG_meas.stronglyMeasurable.integral_prod_right'.measurable
  let μX := Measure.map Xt P; have hpair_meas := hXt_meas.prodMk hZ1_meas
  have hjoint : Measure.map (fun ω ↦ (Xt ω, Z1 ω)) P = μX.prod μZ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXt_meas.aemeasurable
      hZ1_meas.aemeasurable).1 hIndep, hZ1_law]
  have hF_G2_meas : Measurable (fun p ↦ ENNReal.ofReal (Gxz p ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hG_meas.pow_const 2)
  have hprod_lt : (∫⁻ x, (∫⁻ z, ENNReal.ofReal (Gxz (x, z) ^ 2) ∂μZ) ∂μX) < ⊤ := by
    rw [← lintegral_prod _ hF_G2_meas.aemeasurable, ← hjoint, lintegral_map hF_G2_meas hpair_meas]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).1
      ((memLp_two_iff_integrable_sq (hG_meas.comp hpair_meas).aestronglyMeasurable).1 hG_L2).2
  have hae_x : ∀ᵐ x ∂μX, (∫⁻ z, ENNReal.ofReal (Gxz (x, z) ^ 2) ∂μZ) < ⊤ :=
    ae_lt_top (.lintegral_prod_right' hF_G2_meas) hprod_lt.ne
  have hFg_meas : Measurable (fun p ↦ ENNReal.ofReal ((g (t, p.1) - Gxz p) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((hg_meas.comp (.prodMk measurable_const
      measurable_fst)).sub hG_meas).pow_const 2)
  have hFB_meas : Measurable (fun p ↦ ENNReal.ofReal ((Bx p.1 - Gxz p) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((hBx_meas.comp measurable_fst).sub hG_meas).pow_const 2)
  have herr_meas : Measurable (fun x ↦ ENNReal.ofReal ((g (t, x) - Bx x) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((hg_meas.comp (.prodMk measurable_const
      measurable_id)).sub hBx_meas).pow_const 2)
  have hBx_ae : ∀ᵐ ω ∂P, Bx (Xt ω) = jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev t (Xt ω) :=
    hXt_D.mono fun ω hω ↦ integral_jumpCtrlG_eq_jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev t
      (Xt ω) (((isInJumpCtrlClassV_iff ..).1 hvPrev).2 t ht (Xt ω) hω _ (hαU (Xt ω) hω))
  have hB_eq : jumpCtrlEnnrealMse P f β σ lam γ ζ α vPrev Xt Z1 t (Function.uncurry
        (jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev)) = ∫⁻ x, (∫⁻ z, ENNReal.ofReal
      ((Bx x - Gxz (x, z)) ^ 2) ∂μZ) ∂μX := by
    rw [← lintegral_prod _ hFB_meas.aemeasurable, ← hjoint, lintegral_map hFB_meas hpair_meas,
      jumpCtrlEnnrealMse_apply]
    exact lintegral_congr_ae (hBx_ae.mono fun ω hω ↦ by dsimp only; simp [Gxz, hω])
  have hsplit_x : (fun x ↦ ∫⁻ z, ENNReal.ofReal ((g (t, x) - Gxz (x, z)) ^ 2) ∂μZ) =ᵐ[μX]
      fun x ↦ (∫⁻ z, ENNReal.ofReal ((Bx x - Gxz (x, z)) ^ 2) ∂μZ) +
        ENNReal.ofReal ((g (t, x) - Bx x) ^ 2) := hae_x.mono fun x hx ↦
    (lintegral_sub_sq_eq_mean_add_and_le (hG_meas.comp (.prodMk measurable_const measurable_id)) hx
      (g (t, x))).1
  refine ⟨?_, lt_of_le_of_lt (hB_eq ▸ lintegral_mono_ae (hae_x.mono fun x hx ↦
    (lintegral_sub_sq_eq_mean_add_and_le (hG_meas.comp (.prodMk measurable_const measurable_id))
      hx 0).2)) hprod_lt⟩
  rw [jumpCtrlEnnrealMse_apply, show (∫⁻ ω, ENNReal.ofReal ((g (t, Xt ω) -
        Gxz (Xt ω, Z1 ω)) ^ 2) ∂P) = ∫⁻ x, (∫⁻ z, ENNReal.ofReal ((g (t, x) - Gxz (x, z)) ^ 2)
      ∂μZ) ∂μX by rw [← lintegral_prod _ hFg_meas.aemeasurable, ← hjoint,
        lintegral_map hFg_meas hpair_meas], lintegral_congr_ae hsplit_x,
    lintegral_add_right _ herr_meas, ← hB_eq, lintegral_map herr_meas hXt_meas]
  exact congrArg _ <| lintegral_congr_ae (hBx_ae.mono fun ω hω ↦ by dsimp only; rw [hω])

/-- Auxiliary `ℝ≥0∞` mean-square minimizer lemma assuming `ℋ(t, x, Vα, α(t, x)) = 0` directly on
`D` for arbitrary scaling `ζ : ℝ`. -/
theorem jumpCtrlEnnrealMse_minimizer_of_extHamiltonian_eq_zero
    {Vα : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {Xt : Ω → EuclideanSpace ℝ (Fin d)} {Z1 : Ω → Z}
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T) (hVα : IsInJumpCtrlClassV μZ T D U γ Vα)
    (hαU : ∀ x ∈ D, α t x ∈ U)
    (hLyap : ∀ x ∈ D, jumpCtrlExtHamiltonian μZ f β σ lam γ Vα t x (α t x) = 0)
    (hXt_meas : Measurable Xt) (hXt_D : ∀ᵐ ω ∂P, Xt ω ∈ D) (hZ1_meas : Measurable Z1)
    (hZ1_law : Measure.map Z1 P = μZ) (hIndep : IndepFun Xt Z1 P)
    (hG_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦
      jumpCtrlG f β σ lam γ ζ Vα t p.1 p.2 (α t p.1)))
    (hG_L2 : MemLp (fun ω ↦ jumpCtrlG f β σ lam γ ζ Vα t (Xt ω) (Z1 ω) (α t (Xt ω))) 2 P)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) :
    jumpCtrlEnnrealMse P f β σ lam γ ζ α Vα Xt Z1 t Vα ≤
      jumpCtrlEnnrealMse P f β σ lam γ ζ α Vα Xt Z1 t g ∧
      (jumpCtrlEnnrealMse P f β σ lam γ ζ α Vα Xt Z1 t g =
        jumpCtrlEnnrealMse P f β σ lam γ ζ α Vα Xt Z1 t Vα ↔
        (fun ω ↦ g (t, Xt ω)) =ᵐ[P] fun ω ↦ Vα (t, Xt ω)) := by
  obtain ⟨hsplit, hlt⟩ := jumpCtrlEnnrealMse_eq_bellmanOp_add ht hVα hαU hXt_meas hXt_D
    hZ1_meas hZ1_law hIndep hG_meas hG_L2 hg_meas
  have hB_ae : ∀ᵐ ω ∂P, jumpCtrlBellmanOp μZ f β σ lam γ ζ α Vα t (Xt ω) = Vα (t, Xt ω) :=
    hXt_D.mono fun ω hω ↦ jumpCtrlBellmanOp_eq_self_of_extHamiltonian_eq_zero μZ f β σ lam γ ζ α
      Vα t (Xt ω) (hLyap (Xt ω) hω)
  have hbase_eq : jumpCtrlEnnrealMse P f β σ lam γ ζ α Vα Xt Z1 t
        (Function.uncurry (jumpCtrlBellmanOp μZ f β σ lam γ ζ α Vα)) =
      jumpCtrlEnnrealMse P f β σ lam γ ζ α Vα Xt Z1 t Vα := by
    rw [jumpCtrlEnnrealMse_apply, jumpCtrlEnnrealMse_apply]; exact lintegral_congr_ae
      (hB_ae.mono fun ω hω ↦ by dsimp only; rw [Function.uncurry_apply_pair, hω])
  have herr_eq : (∫⁻ ω, ENNReal.ofReal ((g (t, Xt ω) - jumpCtrlBellmanOp μZ f β σ lam γ ζ α Vα t
        (Xt ω)) ^ 2) ∂P) = ∫⁻ ω, ENNReal.ofReal ((g (t, Xt ω) - Vα (t, Xt ω)) ^ 2) ∂P :=
    lintegral_congr_ae (hB_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  rw [hbase_eq, herr_eq] at hsplit; rw [hbase_eq] at hlt
  have herr_meas : Measurable (fun ω ↦ ENNReal.ofReal ((g (t, Xt ω) - Vα (t, Xt ω)) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((hg_meas.comp (.prodMk measurable_const hXt_meas)).sub
      (((((isJumpCtrlC12_iff T Vα).1 ((isInJumpCtrlClassV_iff ..).1 hVα).1).1).comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, trivial⟩).measurable.comp
          hXt_meas)).pow_const 2)
  have herr_zero : (∫⁻ ω, ENNReal.ofReal ((g (t, Xt ω) - Vα (t, Xt ω)) ^ 2) ∂P) = 0 ↔
      (fun ω ↦ g (t, Xt ω)) =ᵐ[P] fun ω ↦ Vα (t, Xt ω) := by
    rw [lintegral_eq_zero_iff herr_meas]; refine ⟨fun hae ↦ hae.mono fun ω hω ↦ sub_eq_zero.1
      (sq_eq_zero_iff.1 (le_antisymm (ENNReal.ofReal_eq_zero.1 hω) (sq_nonneg _))), fun hae ↦
        hae.mono fun ω hω ↦ ?_⟩
    dsimp only at hω ⊢; simp [hω]
  exact ⟨by rw [hsplit]; exact le_self_add, ⟨fun h ↦ herr_zero.1 <| (ENNReal.add_right_inj hlt.ne).1
    (by rw [add_zero]; exact hsplit.symm.trans h), fun h ↦ by rw [hsplit, herr_zero.2 h, add_zero]⟩⟩

/-- Global Borel-measurable mean-square optimality and `P`-almost-sure uniqueness of the Markov
policy reward functional `V^α = jumpCtrlMarkovPolicyReward P T f F Xfam α` evaluated at `(t, X_t)`
for arbitrary scaling factor `ζ : ℝ`. -/
theorem jumpCtrl_prop2_lintegral_minimizer {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (Xfam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    {Z1 : Ω → Z} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T)
    (hX_dyn : SolvesJumpDiffusionDynkin P μZ T D U 𝒟 β σ lam γ X (fun s ω ↦ α s (X s ω)) 0 x₀)
    (hVα : IsInJumpCtrlClassV μZ T D U γ (jumpCtrlMarkovPolicyReward P T f F Xfam α))
    (hVα_mem : jumpCtrlMarkovPolicyReward P T f F Xfam α ∈ 𝒟) (hαU : ∀ x ∈ D, α t x ∈ U)
    (hMarkov_dpp : ∀ y ∈ D, ∃ h₀ ∈ Set.Ioc t T,
      (∀ h ∈ Set.Ioc t h₀, SolvesJumpDiffusionDynkin P μZ h D U 𝒟 β σ lam γ (Xfam t y)
        (fun s ω ↦ α s (Xfam t y s ω)) t y) ∧
      (∀ h ∈ Set.Ioc t h₀, (∀ᵐ ω ∂P, IntervalIntegrable
        (fun s ↦ f s (Xfam t y s ω) (α s (Xfam t y s ω))) volume t h) ∧ Integrable (fun ω ↦
          ∫ s in t..h, f s (Xfam t y s ω) (α s (Xfam t y s ω))) P) ∧
      (∀ h ∈ Set.Ioc t h₀, jumpCtrlMarkovPolicyReward P T f F Xfam α (t, y) = ∫ ω,
        ((∫ s in t..h, f s (Xfam t y s ω) (α s (Xfam t y s ω))) +
          jumpCtrlMarkovPolicyReward P T f F Xfam α (h, Xfam t y h ω)) ∂P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun s ↦ Xfam t y s ω) (𝓝[>] t) (𝓝 y)) ∧
      ContinuousWithinAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlExtHamiltonian μZ f β σ
        lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α) p.1 p.2 (α p.1 p.2))
        (Set.Ici t ×ˢ D) (t, y) ∧
      ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioo t h₀,
        |jumpCtrlExtHamiltonian μZ f β σ lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α) s
          (Xfam t y s ω) (α s (Xfam t y s ω))| ≤ B ω)
    (hXt_meas : Measurable (X t)) (hZ1_meas : Measurable Z1) (hZ1_law : Measure.map Z1 P = μZ)
    (hIndep : IndepFun (X t) Z1 P)
    (hG_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦
      jumpCtrlG f β σ lam γ ζ (jumpCtrlMarkovPolicyReward P T f F Xfam α) t p.1 p.2 (α t p.1)))
    (hG_L2 : MemLp (fun ω ↦ jumpCtrlG f β σ lam γ ζ (jumpCtrlMarkovPolicyReward P T f F Xfam α)
      t (X t ω) (Z1 ω) (α t (X t ω))) 2 P)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) :
    jumpCtrlEnnrealMse P f β σ lam γ ζ α (jumpCtrlMarkovPolicyReward P T f F Xfam α) (X t) Z1 t
        (jumpCtrlMarkovPolicyReward P T f F Xfam α) ≤ jumpCtrlEnnrealMse P f β σ lam γ ζ α
        (jumpCtrlMarkovPolicyReward P T f F Xfam α) (X t) Z1 t g ∧
      (jumpCtrlEnnrealMse P f β σ lam γ ζ α (jumpCtrlMarkovPolicyReward P T f F Xfam α) (X t) Z1
        t g = jumpCtrlEnnrealMse P f β σ lam γ ζ α (jumpCtrlMarkovPolicyReward P T f F Xfam α)
        (X t) Z1 t (jumpCtrlMarkovPolicyReward P T f F Xfam α) ↔ (fun ω ↦ g (t, X t ω)) =ᵐ[P]
        fun ω ↦ jumpCtrlMarkovPolicyReward P T f F Xfam α (t, X t ω)) := by
  have hLyap : ∀ y ∈ D, jumpCtrlExtHamiltonian μZ f β σ lam γ
      (jumpCtrlMarkovPolicyReward P T f F Xfam α) t y (α t y) = 0 := by
    intro y hy
    obtain ⟨h₀, hh₀, hdyn, hf_int, hdpp, hX_right, hH_cont, B, hB_int, hB_bound⟩ :=
      hMarkov_dpp y hy
    exact jumpCtrl_policyReward_extHamiltonian_eq_zero μZ f F β σ lam γ Xfam α hVα_mem hh₀.1
      hdyn hf_int hdpp hX_right hH_cont hB_int hB_bound
  have hXt_D : ∀ᵐ ω ∂P, X t ω ∈ D :=
    ((solvesJumpDiffusionDynkin_iff ..).1 hX_dyn).2.1.mono fun _ hω ↦ (hω t ht).1
  exact jumpCtrlEnnrealMse_minimizer_of_extHamiltonian_eq_zero ht hVα hαU hLyap hXt_meas hXt_D
    hZ1_meas hZ1_law hIndep hG_meas hG_L2 hg_meas

/-- **Proposition 4.1 (`\label{Prop2}`, `GPI2.tex:447-457`)**: for fixed `t ∈ [0, T)`, any
scaling factor `ζ : ℝ`, and an arbitrary `D`-valued random variable `Yt` independent of `Z₁` with
square-integrable `G_ζ(t, Yt, Z₁, V^α, α(t, Yt))`, the Feynman--Kac Formula (`jumpCtrl_feynmanKac`,
Theorem 2.1) yields global Borel-measurable optimality of `x ↦ V^α(t, x)` for
`jumpCtrlSpatialEnnrealMse` with equality iff `g(Yt) =ᵐ[P] V^α(t, Yt)`. -/
theorem jumpCtrl_prop2_spatial_lintegral_minimizer {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (Xfam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    {Yt : Ω → EuclideanSpace ℝ (Fin d)} {Z1 : Ω → Z} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T)
    (hVα : IsInJumpCtrlClassV μZ T D U γ (jumpCtrlMarkovPolicyReward P T f F Xfam α))
    (hVα_mem : jumpCtrlMarkovPolicyReward P T f F Xfam α ∈ 𝒟) (hαU : ∀ x ∈ D, α t x ∈ U)
    (hMarkov_dpp : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ D, ∃ h₀ ∈ Set.Ioc s T,
      (∀ h ∈ Set.Ioc s h₀, SolvesJumpDiffusionDynkin P μZ h D U 𝒟 β σ lam γ (Xfam s y)
        (fun τ ω ↦ α τ (Xfam s y τ ω)) s y) ∧
      (∀ h ∈ Set.Ioc s h₀, (∀ᵐ ω ∂P, IntervalIntegrable
        (fun τ ↦ f τ (Xfam s y τ ω) (α τ (Xfam s y τ ω))) volume s h) ∧ Integrable (fun ω ↦
          ∫ τ in s..h, f τ (Xfam s y τ ω) (α τ (Xfam s y τ ω))) P) ∧
      (∀ h ∈ Set.Ioc s h₀, jumpCtrlMarkovPolicyReward P T f F Xfam α (s, y) = ∫ ω,
        ((∫ τ in s..h, f τ (Xfam s y τ ω) (α τ (Xfam s y τ ω))) +
          jumpCtrlMarkovPolicyReward P T f F Xfam α (h, Xfam s y h ω)) ∂P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun τ ↦ Xfam s y τ ω) (𝓝[>] s) (𝓝 y)) ∧
      ContinuousWithinAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlExtHamiltonian μZ f β σ
        lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α) p.1 p.2 (α p.1 p.2))
        (Set.Ici s ×ˢ D) (s, y) ∧
      ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ τ ∈ Set.Ioo s h₀,
        |jumpCtrlExtHamiltonian μZ f β σ lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α) τ
          (Xfam s y τ ω) (α τ (Xfam s y τ ω))| ≤ B ω)
    (hTermInit : ∀ y ∈ D, Xfam T y T =ᵐ[P] fun _ ↦ y)
    (hYt_meas : Measurable Yt) (hYt_D : ∀ᵐ ω ∂P, Yt ω ∈ D) (hZ1_meas : Measurable Z1)
    (hZ1_law : Measure.map Z1 P = μZ) (hIndep : IndepFun Yt Z1 P)
    (hG_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦
      jumpCtrlG f β σ lam γ ζ (jumpCtrlMarkovPolicyReward P T f F Xfam α) t p.1 p.2 (α t p.1)))
    (hG_L2 : MemLp (fun ω ↦ jumpCtrlG f β σ lam γ ζ (jumpCtrlMarkovPolicyReward P T f F Xfam α)
      t (Yt ω) (Z1 ω) (α t (Yt ω))) 2 P)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) :
    jumpCtrlSpatialEnnrealMse P f β σ lam γ ζ α (jumpCtrlMarkovPolicyReward P T f F Xfam α) Yt Z1
        t (fun x ↦ jumpCtrlMarkovPolicyReward P T f F Xfam α (t, x)) ≤
      jumpCtrlSpatialEnnrealMse P f β σ lam γ ζ α (jumpCtrlMarkovPolicyReward P T f F Xfam α) Yt Z1
        t g ∧
      (jumpCtrlSpatialEnnrealMse P f β σ lam γ ζ α (jumpCtrlMarkovPolicyReward P T f F Xfam α) Yt Z1
          t g =
        jumpCtrlSpatialEnnrealMse P f β σ lam γ ζ α (jumpCtrlMarkovPolicyReward P T f F Xfam α) Yt
          Z1 t (fun x ↦ jumpCtrlMarkovPolicyReward P T f F Xfam α (t, x)) ↔
        (fun ω ↦ g (Yt ω)) =ᵐ[P] fun ω ↦
          jumpCtrlMarkovPolicyReward P T f F Xfam α (t, Yt ω)) := by
  let Vα := jumpCtrlMarkovPolicyReward P T f F Xfam α
  have hLyap : ∀ x ∈ D, jumpCtrlExtHamiltonian μZ f β σ lam γ Vα t x (α t x) = 0 :=
    (jumpCtrl_feynmanKac μZ f F β σ lam γ Xfam α hVα_mem hMarkov_dpp hTermInit).1 t ht
  have hm := jumpCtrlEnnrealMse_minimizer_of_extHamiltonian_eq_zero (ζ := ζ) ht hVα hαU hLyap
    hYt_meas hYt_D hZ1_meas hZ1_law hIndep hG_meas hG_L2 (hg_meas.comp measurable_snd)
  have hVα_eq : jumpCtrlSpatialEnnrealMse P f β σ lam γ ζ α Vα Yt Z1 t (fun x ↦ Vα (t, x)) =
      jumpCtrlEnnrealMse P f β σ lam γ ζ α Vα Yt Z1 t Vα := by
    rw [jumpCtrlSpatialEnnrealMse_apply, jumpCtrlEnnrealMse_apply]
  rw [hVα_eq, jumpCtrlSpatialEnnrealMse_eq_jumpCtrlEnnrealMse]
  exact hm

/-- Almost-sure uniqueness form of **Proposition 4.1**: any Borel measurable
`g : EuclideanSpace ℝ (Fin d) → ℝ` minimizing `jumpCtrlSpatialEnnrealMse` over all Borel measurable
spatial candidates satisfies `V^α(t, Yt) =ᵐ[P] g(Yt)`. -/
theorem jumpCtrl_prop2_spatial_eq_ae_of_minimizer {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (Xfam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    {Yt : Ω → EuclideanSpace ℝ (Fin d)} {Z1 : Ω → Z} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T)
    (hVα : IsInJumpCtrlClassV μZ T D U γ (jumpCtrlMarkovPolicyReward P T f F Xfam α))
    (hVα_mem : jumpCtrlMarkovPolicyReward P T f F Xfam α ∈ 𝒟) (hαU : ∀ x ∈ D, α t x ∈ U)
    (hMarkov_dpp : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ D, ∃ h₀ ∈ Set.Ioc s T,
      (∀ h ∈ Set.Ioc s h₀, SolvesJumpDiffusionDynkin P μZ h D U 𝒟 β σ lam γ (Xfam s y)
        (fun τ ω ↦ α τ (Xfam s y τ ω)) s y) ∧
      (∀ h ∈ Set.Ioc s h₀, (∀ᵐ ω ∂P, IntervalIntegrable
        (fun τ ↦ f τ (Xfam s y τ ω) (α τ (Xfam s y τ ω))) volume s h) ∧ Integrable (fun ω ↦
          ∫ τ in s..h, f τ (Xfam s y τ ω) (α τ (Xfam s y τ ω))) P) ∧
      (∀ h ∈ Set.Ioc s h₀, jumpCtrlMarkovPolicyReward P T f F Xfam α (s, y) = ∫ ω,
        ((∫ τ in s..h, f τ (Xfam s y τ ω) (α τ (Xfam s y τ ω))) +
          jumpCtrlMarkovPolicyReward P T f F Xfam α (h, Xfam s y h ω)) ∂P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun τ ↦ Xfam s y τ ω) (𝓝[>] s) (𝓝 y)) ∧
      ContinuousWithinAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlExtHamiltonian μZ f β σ
        lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α) p.1 p.2 (α p.1 p.2))
        (Set.Ici s ×ˢ D) (s, y) ∧
      ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ τ ∈ Set.Ioo s h₀,
        |jumpCtrlExtHamiltonian μZ f β σ lam γ (jumpCtrlMarkovPolicyReward P T f F Xfam α) τ
          (Xfam s y τ ω) (α τ (Xfam s y τ ω))| ≤ B ω)
    (hTermInit : ∀ y ∈ D, Xfam T y T =ᵐ[P] fun _ ↦ y)
    (hYt_meas : Measurable Yt) (hYt_D : ∀ᵐ ω ∂P, Yt ω ∈ D) (hZ1_meas : Measurable Z1)
    (hZ1_law : Measure.map Z1 P = μZ) (hIndep : IndepFun Yt Z1 P)
    (hG_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦
      jumpCtrlG f β σ lam γ ζ (jumpCtrlMarkovPolicyReward P T f F Xfam α) t p.1 p.2 (α t p.1)))
    (hG_L2 : MemLp (fun ω ↦ jumpCtrlG f β σ lam γ ζ (jumpCtrlMarkovPolicyReward P T f F Xfam α)
      t (Yt ω) (Z1 ω) (α t (Yt ω))) 2 P)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g)
    (hmin : ∀ h : EuclideanSpace ℝ (Fin d) → ℝ, Measurable h →
      jumpCtrlSpatialEnnrealMse P f β σ lam γ ζ α (jumpCtrlMarkovPolicyReward P T f F Xfam α)
        Yt Z1 t g ≤
      jumpCtrlSpatialEnnrealMse P f β σ lam γ ζ α (jumpCtrlMarkovPolicyReward P T f F Xfam α)
        Yt Z1 t h) :
    (fun ω ↦ jumpCtrlMarkovPolicyReward P T f F Xfam α (t, Yt ω)) =ᵐ[P] fun ω ↦ g (Yt ω) := by
  let Vα := jumpCtrlMarkovPolicyReward P T f F Xfam α
  have hVα_t_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Vα (t, x)) :=
    ((((isJumpCtrlC12_iff T Vα).1 ((isInJumpCtrlClassV_iff ..).1 hVα).1).1).comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, trivial⟩).measurable
  have hopt := jumpCtrl_prop2_spatial_lintegral_minimizer (ζ := ζ) Xfam ht hVα hVα_mem hαU
    hMarkov_dpp hTermInit hYt_meas hYt_D hZ1_meas hZ1_law hIndep hG_meas hG_L2 hg_meas
  exact (hopt.2.1 (le_antisymm (hmin _ hVα_t_meas) hopt.1)).symm

/-- Orthogonal decomposition of the recursive policy evaluation objective around `T^α_ζ vPrev`. -/
theorem jumpCtrlRecursiveBellmanLoss_eq_add {vPrev : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {Z1 : Ω → Z}
    (hvPrev : IsInJumpCtrlClassV μZ T D U γ vPrev)
    (hαU : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, α t x ∈ U) (hX_meas : Measurable (Function.uncurry X))
    (hX_D : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ᵐ ω ∂P, X t ω ∈ D) (hZ1_meas : Measurable Z1)
    (hZ1_law : Measure.map Z1 P = μZ) (hIndep : ∀ t ∈ Set.Ico (0 : ℝ) T, IndepFun (X t) Z1 P)
    (hG_meas : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) × Z ↦
      jumpCtrlG f β σ lam γ ζ vPrev q.1 q.2.1 q.2.2 (α q.1 q.2.1)))
    (hG_L2 : ∀ t ∈ Set.Ico (0 : ℝ) T,
      MemLp (fun ω ↦ jumpCtrlG f β σ lam γ ζ vPrev t (X t ω) (Z1 ω) (α t (X t ω))) 2 P)
    (hB_meas : Measurable (Function.uncurry (jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev)))
    {vNext : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hvNext_meas : Measurable vNext) :
    jumpCtrlRecursiveBellmanLoss P f β σ lam γ ζ α T vPrev X Z1 vNext =
      jumpCtrlRecursiveBellmanLoss P f β σ lam γ ζ α T vPrev X Z1
          (Function.uncurry (jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev)) +
        ∫⁻ t in Set.Ico (0 : ℝ) T, ∫⁻ ω, ENNReal.ofReal
          ((vNext (t, X t ω) - jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev t (X t ω)) ^ 2) ∂P := by
  have hswap : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g →
      jumpCtrlRecursiveBellmanLoss P f β σ lam γ ζ α T vPrev X Z1 g =
        ∫⁻ t in Set.Ico (0 : ℝ) T, jumpCtrlEnnrealMse P f β σ lam γ ζ α vPrev (X t) Z1 t g := by
    intro g hg; have hX_sw := hX_meas.comp (.prodMk measurable_snd measurable_fst)
    have hjoint : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) ↦ ENNReal.ofReal
        ((g (t, X t ω) - jumpCtrlG f β σ lam γ ζ vPrev t (X t ω) (Z1 ω) (α t (X t ω))) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (((hg.comp (.prodMk measurable_snd hX_sw)).sub
        (hG_meas.comp (.prodMk measurable_snd (.prodMk hX_sw
          (hZ1_meas.comp measurable_fst))))).pow_const 2)
    rw [jumpCtrlRecursiveBellmanLoss_apply, lintegral_lintegral_swap
      (μ := P) (ν := volume.restrict (Set.Ico (0 : ℝ) T)) hjoint.aemeasurable]; rfl
  rw [hswap vNext hvNext_meas, hswap _ hB_meas]
  refine (setLIntegral_congr_fun measurableSet_Ico fun t ht ↦
    (jumpCtrlEnnrealMse_eq_bellmanOp_add ht hvPrev (hαU t ht) (hX_meas.comp (.prodMk
      measurable_const measurable_id)) (hX_D t ht) hZ1_meas hZ1_law (hIndep t ht) (hG_meas.comp
      (.prodMk measurable_const measurable_id)) (hG_L2 t ht) hvNext_meas).1).trans
    (lintegral_add_right _ (.lintegral_prod_right' <| ENNReal.measurable_ofReal.comp
      (((hvNext_meas.comp (.prodMk measurable_fst hX_meas)).sub
        (hB_meas.comp (.prodMk measurable_fst hX_meas))).pow_const 2)))

/-- The Bellman iterate `T^α_ζ vPrev` globally minimizes `jumpCtrlRecursiveBellmanLoss` over all
Borel measurable value candidates `vNext`. -/
theorem jumpCtrlRecursiveBellmanLoss_bellmanOp_le {vPrev : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {Z1 : Ω → Z}
    (hvPrev : IsInJumpCtrlClassV μZ T D U γ vPrev)
    (hαU : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, α t x ∈ U) (hX_meas : Measurable (Function.uncurry X))
    (hX_D : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ᵐ ω ∂P, X t ω ∈ D) (hZ1_meas : Measurable Z1)
    (hZ1_law : Measure.map Z1 P = μZ) (hIndep : ∀ t ∈ Set.Ico (0 : ℝ) T, IndepFun (X t) Z1 P)
    (hG_meas : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) × Z ↦
      jumpCtrlG f β σ lam γ ζ vPrev q.1 q.2.1 q.2.2 (α q.1 q.2.1)))
    (hG_L2 : ∀ t ∈ Set.Ico (0 : ℝ) T,
      MemLp (fun ω ↦ jumpCtrlG f β σ lam γ ζ vPrev t (X t ω) (Z1 ω) (α t (X t ω))) 2 P)
    (hB_meas : Measurable (Function.uncurry (jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev)))
    {vNext : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hvNext_meas : Measurable vNext) :
    jumpCtrlRecursiveBellmanLoss P f β σ lam γ ζ α T vPrev X Z1 (Function.uncurry
        (jumpCtrlBellmanOp μZ f β σ lam γ ζ α vPrev)) ≤
      jumpCtrlRecursiveBellmanLoss P f β σ lam γ ζ α T vPrev X Z1 vNext := by
  rw [jumpCtrlRecursiveBellmanLoss_eq_add hvPrev hαU hX_meas hX_D hZ1_meas hZ1_law hIndep
    hG_meas hG_L2 hB_meas hvNext_meas]; exact le_self_add
end EnnrealBellman
end L2Projection

/-! ### Genuine random jump-diffusion non-vacuity realization -/
section ConcreteWitness
private lemma prob_two_point {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)) := ⟨by
  rw [smul_apply, add_apply, Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ]
  simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 + 1 : ℝ≥0∞) = 2 by norm_num, one_div]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- Fair Bernoulli coin measure `(1 / 2)(δ_true + δ_false)` on `Bool`. -/
def jumpCtrlDemoCoin : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
theorem jumpCtrlDemoCoin_def : jumpCtrlDemoCoin = (1 / 2 : ℝ≥0∞) •
    (Measure.dirac true + Measure.dirac false) := by rw [jumpCtrlDemoCoin]
local instance instIsProbabilityMeasureJumpCtrlDemoCoin : IsProbabilityMeasure jumpCtrlDemoCoin :=
  jumpCtrlDemoCoin_def ▸ prob_two_point true false

/-- Product coin probability measure on `Bool × Bool` carrying independent state and jump draws. -/
def jumpCtrlDemoProb : Measure (Bool × Bool) := jumpCtrlDemoCoin.prod jumpCtrlDemoCoin
theorem jumpCtrlDemoProb_def :
    jumpCtrlDemoProb = jumpCtrlDemoCoin.prod jumpCtrlDemoCoin := by rw [jumpCtrlDemoProb]
local instance instIsProbabilityMeasureJumpCtrlDemoProb : IsProbabilityMeasure jumpCtrlDemoProb :=
  by rw [jumpCtrlDemoProb_def]; infer_instance

/-- Nonzero symmetric jump distribution `(1 / 2) (δ₁ + δ_{-1})` on `ℝ`. -/
def jumpCtrlDemoJumpMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ))
theorem jumpCtrlDemoJumpMeasure_def : jumpCtrlDemoJumpMeasure = (1 / 2 : ℝ≥0∞) •
    (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ)) := by rw [jumpCtrlDemoJumpMeasure]
local instance instIsProbabilityMeasureJumpCtrlDemoJumpMeasure :
    IsProbabilityMeasure jumpCtrlDemoJumpMeasure :=
  jumpCtrlDemoJumpMeasure_def ▸ prob_two_point (1 : ℝ) (-1)

private def demoQuad (c₀ c₁ c₂ c₃ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦
  c₀ + c₁ * p.1 + ⟪c₂ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), p.2⟫_ℝ + (c₃ / 2) * ‖p.2‖ ^ 2

private lemma quad_operators (c₀ c₁ c₂ c₃ s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    jumpCtrlTimeDeriv (demoQuad c₀ c₁ c₂ c₃) s y = c₁ ∧
    jumpCtrlSpaceGrad (demoQuad c₀ c₁ c₂ c₃) s y = c₂ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      + c₃ • y ∧ jumpCtrlSpaceHessian (demoQuad c₀ c₁ c₂ c₃) s y =
      c₃ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let e₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hdt : jumpCtrlTimeDeriv (demoQuad c₀ c₁ c₂ c₃) s y = c₁ := by
    rw [jumpCtrlTimeDeriv_apply]
    exact (by simpa [demoQuad] using ((((hasDerivAt_id s).const_mul c₁).const_add c₀).add_const
      ⟪c₂ • e₀, y⟫_ℝ).add_const ((c₃ / 2) * ‖y‖ ^ 2) :
      HasDerivAt (fun τ : ℝ ↦ (c₀ + c₁ * τ) + ⟪c₂ • e₀, y⟫_ℝ + (c₃ / 2) * ‖y‖ ^ 2) c₁ s).deriv
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1), gradient (fun q : EuclideanSpace ℝ (Fin 1) ↦
      demoQuad c₀ c₁ c₂ c₃ (s, q)) z = c₂ • e₀ + c₃ • z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt.2 <| by
      rw [map_add]
      exact (((innerSL ℝ (c₂ • e₀)).hasFDerivAt.const_add (c₀ + c₁ * s)).add
        (hasGradientAt_iff_hasFDerivAt.1 (by
          simpa using TauCeti.hasGradientAt_mul_norm_sq_add c₃ 0 z))).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)).gradient
  refine ⟨hdt, by rw [jumpCtrlSpaceGrad_apply, hgrad], ?_⟩
  have hfgrad : fderiv ℝ (gradient fun q ↦ demoQuad c₀ c₁ c₂ c₃ (s, q)) y =
      c₃ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [funext hgrad]; exact ((hasFDerivAt_id y).const_smul c₃ |>.const_add _).fderiv
  rw [jumpCtrlSpaceHessian_apply]; ext i j
  rw [hessianMatrix_eq_inner_hessianOperator, ← TauCeti.fderiv_gradient, hfgrad]
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, conj_trivial,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; fin_cases i; fin_cases j; simp

private lemma quad_generator_eq (c₀ c₁ c₂ c₃ s a : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    let e₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    jumpCtrlGenerator jumpCtrlDemoJumpMeasure (fun _ _ u ↦ u • e₀)
      (fun _ _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ _ ↦ (1 : ℝ))
      (fun _ _ z _ ↦ z • e₀) (demoQuad c₀ c₁ c₂ c₃) s y a = c₁ + a * (c₂ + c₃ * y 0) + c₃ := by
  intro e₀; obtain ⟨hdt, hgr, hhs⟩ := quad_operators c₀ c₁ c₂ c₃ s y
  have he0_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hjmp : jumpCtrlJumpIntegral jumpCtrlDemoJumpMeasure (fun _ _ z _ ↦ z • e₀)
      (demoQuad c₀ c₁ c₂ c₃) s y a = c₃ / 2 := by
    have hsm : StronglyMeasurable (fun z : ℝ ↦ jumpCtrlJumpDiff (fun _ _ z _ ↦ z • e₀)
        (demoQuad c₀ c₁ c₂ c₃) s y z a) := Continuous.stronglyMeasurable <| by
      simp only [jumpCtrlJumpDiff_apply, demoQuad]; fun_prop
    rw [jumpCtrlJumpIntegral_apply, jumpCtrlDemoJumpMeasure_def, integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac' _ 1 hsm, integral_dirac' _ (-1) hsm, smul_eq_mul, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
    simp only [jumpCtrlJumpDiff_apply, demoQuad, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, norm_add_sq_real, norm_smul, Real.norm_eq_abs, sq_abs,
      he0_norm, mul_one]; ring
  rw [jumpCtrlGenerator_apply, hdt, jumpCtrlDiffusionOp_apply, hgr, hhs, hjmp]
  simp only [inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = e₀ from rfl, show ⟪e₀, e₀⟫_ℝ = 1 by
      simp [e₀], show ⟪e₀, y⟫_ℝ = y 0 by simp [e₀, EuclideanSpace.inner_single_left],
    Matrix.transpose_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
    smul_eq_mul, one_mul]; ring

private lemma demo_prob_integral (g : Bool × Bool → ℝ) : ∫ ω, g ω ∂jumpCtrlDemoProb =
    (1 / 4 : ℝ) * (g (true, true) + g (true, false) + g (false, true) + g (false, false)) := by
  rw [jumpCtrlDemoProb_def, integral_prod _ Integrable.of_finite]
  simp only [jumpCtrlDemoCoin_def, integral_smul_measure, integral_add_measure
    Integrable.of_finite Integrable.of_finite, integral_dirac, smul_eq_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]; ring

private lemma demo_z1_law : Measure.map (fun ω : Bool × Bool ↦ if ω.2 then (1 : ℝ) else -1)
    jumpCtrlDemoProb = jumpCtrlDemoJumpMeasure := by
  let ζ : Bool → ℝ := fun b ↦ if b then 1 else -1; have hζ : Measurable ζ := by fun_prop
  rw [show (fun ω : Bool × Bool ↦ if ω.2 then (1 : ℝ) else -1) = ζ ∘ Prod.snd from rfl,
    jumpCtrlDemoProb_def, ← Measure.map_map hζ measurable_snd, show Measure.map Prod.snd
      (jumpCtrlDemoCoin.prod jumpCtrlDemoCoin) = jumpCtrlDemoCoin from Measure.snd_prod]
  ext s hs; simp only [Measure.map_apply hζ hs, jumpCtrlDemoCoin_def, jumpCtrlDemoJumpMeasure_def,
    smul_apply, add_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _
      (measurableSet_preimage hζ hs), smul_eq_mul, ζ]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s <;> simp [h1, hm1]

private lemma demo_dynkin_on_Icc (t h : ℝ) (hth : t ≤ h) (hh1 : h ≤ 1)
    (y : EuclideanSpace ℝ (Fin 1)) :
    let e₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let 𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) := {w | ∃ c₀ c₁ c₂ c₃ : ℝ,
      ∀ s ≤ (1 : ℝ), ∀ z, w (s, z) = demoQuad c₀ c₁ c₂ c₃ (s, z)}
    let β1 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ a ↦ a • e₀
    let σ1 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let lam1 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ _ ↦ 1
    let γ1 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ z _ ↦ z • e₀
    let X : ℝ → Bool × Bool → EuclideanSpace ℝ (Fin 1) := fun s ω ↦
      y + (Real.sqrt (2 * (s - t)) * (if ω.1 then (1 : ℝ) else -1)) • e₀
    SolvesJumpDiffusionDynkin jumpCtrlDemoProb jumpCtrlDemoJumpMeasure h Set.univ Set.univ
      𝒟 β1 σ1 lam1 γ1 X (fun _ _ ↦ 0) t y := by
  intro e₀ 𝒟 β1 σ1 lam1 γ1 X
  refine (solvesJumpDiffusionDynkin_iff ..).2 ⟨.of_forall fun ω ↦ by simp [X],
    .of_forall fun _ _ _ ↦ ⟨trivial, trivial⟩, .of_forall fun _ ↦ trivial, ?_⟩
  rintro w ⟨c₀, c₁, c₂, c₃, hw⟩
  have hgen_lt : ∀ s < (1 : ℝ), ∀ z, jumpCtrlGenerator jumpCtrlDemoJumpMeasure β1 σ1 lam1 γ1 w s
      z 0 = c₁ + c₃ := by
    intro s hs z
    have hdt : jumpCtrlTimeDeriv w s z = c₁ := by
      rw [jumpCtrlTimeDeriv_apply]
      have hev : (fun τ : ℝ ↦ w (τ, z)) =ᶠ[𝓝 s] fun τ ↦ demoQuad c₀ c₁ c₂ c₃ (τ, z) :=
        Filter.eventually_of_mem (Iio_mem_nhds hs) fun τ hτ ↦ hw τ hτ.le z
      rw [hev.deriv_eq, ← jumpCtrlTimeDeriv_apply]
      exact (quad_operators c₀ c₁ c₂ c₃ s z).1
    have hgr : jumpCtrlSpaceGrad w s z =
        c₂ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) + c₃ • z := by
      rw [jumpCtrlSpaceGrad_apply, show (fun q ↦ w (s, q)) = fun q ↦ demoQuad c₀ c₁ c₂ c₃ (s, q)
        from funext fun q ↦ hw s hs.le q, ← jumpCtrlSpaceGrad_apply]
      exact (quad_operators c₀ c₁ c₂ c₃ s z).2.1
    have hhs : jumpCtrlSpaceHessian w s z = c₃ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [jumpCtrlSpaceHessian_apply, show (fun q ↦ w (s, q)) = fun q ↦ demoQuad c₀ c₁ c₂ c₃ (s, q)
        from funext fun q ↦ hw s hs.le q, ← jumpCtrlSpaceHessian_apply]
      exact (quad_operators c₀ c₁ c₂ c₃ s z).2.2
    have hjd : ∀ q, jumpCtrlJumpDiff γ1 w s z q 0 =
        jumpCtrlJumpDiff γ1 (demoQuad c₀ c₁ c₂ c₃) s z q 0 := fun q ↦ by
      simp only [jumpCtrlJumpDiff_apply, hw s hs.le]
    have hL : jumpCtrlGenerator jumpCtrlDemoJumpMeasure β1 σ1 lam1 γ1 w s z 0 =
        c₁ + (⟪β1 s z 0, c₂ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) + c₃ • z⟫_ℝ +
          (1 / 2 : ℝ) * (σ1 s z 0 * (σ1 s z 0)ᵀ * (c₃ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).trace) +
        lam1 s z 0 * jumpCtrlJumpIntegral jumpCtrlDemoJumpMeasure γ1 (demoQuad c₀ c₁ c₂ c₃) s z
          0 := by
      rw [jumpCtrlGenerator_apply, jumpCtrlDiffusionOp_apply, hdt, hgr, hhs,
        jumpCtrlJumpIntegral_apply]
      simp_rw [hjd, ← jumpCtrlJumpIntegral_apply]
    have hq := quad_operators c₀ c₁ c₂ c₃ s z
    have hR : jumpCtrlGenerator jumpCtrlDemoJumpMeasure β1 σ1 lam1 γ1
        (demoQuad c₀ c₁ c₂ c₃) s z 0 =
        c₁ + (⟪β1 s z 0, c₂ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) + c₃ • z⟫_ℝ +
          (1 / 2 : ℝ) * (σ1 s z 0 * (σ1 s z 0)ᵀ * (c₃ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).trace) +
        lam1 s z 0 * jumpCtrlJumpIntegral jumpCtrlDemoJumpMeasure γ1 (demoQuad c₀ c₁ c₂ c₃) s z
          0 := by
      rw [jumpCtrlGenerator_apply, jumpCtrlDiffusionOp_apply, hq.1, hq.2.1, hq.2.2]
    rw [hL, ← hR]
    simpa only [zero_mul, add_zero] using quad_generator_eq c₀ c₁ c₂ c₃ s 0 z
  have hinterval : ∀ ω : Bool × Bool, IntervalIntegrable
      (fun s ↦ jumpCtrlGenerator jumpCtrlDemoJumpMeasure β1 σ1 lam1 γ1 w s (X s ω) 0)
      volume t h ∧ (∫ s in t..h, jumpCtrlGenerator jumpCtrlDemoJumpMeasure β1 σ1 lam1 γ1 w s
        (X s ω) 0) = (h - t) * (c₁ + c₃) := by
    intro ω
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc t h →
        jumpCtrlGenerator jumpCtrlDemoJumpMeasure β1 σ1 lam1 γ1 w s (X s ω) 0 = c₁ + c₃ := by
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s : ℝ ∂volume, s ≠ 1)] with s hs1 hs
      rw [Set.uIoc_of_le hth] at hs
      exact hgen_lt s (lt_of_le_of_ne (hs.2.trans hh1) hs1) (X s ω)
    have hint : IntervalIntegrable
        (fun s ↦ jumpCtrlGenerator jumpCtrlDemoJumpMeasure β1 σ1 lam1 γ1 w s (X s ω) 0)
        volume t h :=
      intervalIntegrable_const.congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).2 (hae.mono fun _ hs hs2 ↦ (hs hs2).symm))
    have heq : (∫ s in t..h, jumpCtrlGenerator jumpCtrlDemoJumpMeasure β1 σ1 lam1 γ1 w s
        (X s ω) 0) = ∫ _ in t..h, (c₁ + c₃) :=
      intervalIntegral.integral_congr_ae hae
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]
    exact ⟨hint, rfl⟩
  refine ⟨.of_forall fun ω ↦ (hinterval ω).1, .of_finite, .of_finite, ?_⟩
  simp_rw [fun ω ↦ (hinterval ω).2, hw h hh1]
  have he0_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have h2th : 0 ≤ 2 * (h - t) := by linarith
  rw [demo_prob_integral, demo_prob_integral, hw t (hth.trans hh1) y]
  simp only [demoQuad, X, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    norm_add_sq_real, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, mul_pow, sq_abs,
    Real.sq_sqrt h2th, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Genuine random jump-diffusion realization on `d = 1`, `k = 1`, `T = 1`, `D = ℝ¹`, `U = ℝ`,
with product coin space `Bool × Bool`, nonzero symmetric jump measure `(1 / 2)(δ₁ + δ_{-1})`, unit
volatility `σ = 1`, unit jump intensity `λ = 1`, nonzero jump amplitude `γ(t, x, z, a) = z e₀`,
scaling `ζ = 2` (`ζ ≠ 1`), Markov family `Xfam` over a four-parameter quadratic test domain, and
arbitrary independent `D`-valued random variable `Yt`: simultaneously witnesses
`IsInJumpCtrlSpace`, `IsJumpCtrlHJBSolution`, `SolvesJumpDiffusionDynkin`,
`jumpCtrl_verification_theorem`, `deriv_deriv_jumpCtrlPsi_zero`, `jumpCtrl_feynmanKac`,
`jumpCtrl_prop2_lintegral_minimizer`, and `jumpCtrl_prop2_spatial_lintegral_minimizer`
(Proposition 4.1) without assuming the Feynman--Kac PIDE a priori. -/
theorem jumpCtrl_verification_nonvacuous : let e₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let v : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ 2 * (1 - p.1) + (1 / 2 : ℝ) * ‖p.2‖ ^ 2
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ x a ↦ 1 - a ^ 2 - ⟪a • e₀, x⟫_ℝ
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let 𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) := {w | ∃ c₀ c₁ c₂ c₃ : ℝ,
      ∀ s ≤ (1 : ℝ), ∀ z, w (s, z) = c₀ + c₁ * s + ⟪c₂ • e₀, z⟫_ℝ + (c₃ / 2) * ‖z‖ ^ 2}
    let β1 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ a ↦ a • e₀
    let σ1 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let lam1 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ _ ↦ 1
    let γ1 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ z _ ↦ z • e₀
    let Xfam : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → Bool × Bool → EuclideanSpace ℝ (Fin 1) :=
      fun s y τ ω ↦ y + (Real.sqrt (2 * (τ - s)) * (if ω.1 then (1 : ℝ) else -1)) • e₀
    let Yt : Bool × Bool → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ (if ω.1 then (2 : ℝ) else -3) • e₀
    let Z1 : Bool × Bool → ℝ := fun ω ↦ if ω.2 then 1 else -1
    IsInJumpCtrlSpace jumpCtrlDemoJumpMeasure 1 Set.univ Set.univ γ1 v ∧ IsJumpCtrlHJBSolution
      jumpCtrlDemoJumpMeasure 1 Set.univ Set.univ f F β1 σ1 lam1 γ1 v ∧ SolvesJumpDiffusionDynkin
      jumpCtrlDemoProb jumpCtrlDemoJumpMeasure 1 Set.univ Set.univ 𝒟 β1 σ1 lam1 γ1 (Xfam 0 0)
      (fun _ _ ↦ 0) 0 0 ∧ v (0, 0) = jumpCtrlValueFunction jumpCtrlDemoProb jumpCtrlDemoJumpMeasure
      1 Set.univ Set.univ (𝒟 ∩ {w | IsInJumpCtrlSpace jumpCtrlDemoJumpMeasure 1 Set.univ Set.univ
        γ1 w}) f F β1 σ1 lam1 γ1 0 0 ∧ deriv (deriv (jumpCtrlPsi β1 σ1 v 0 0 0)) 0 =
      jumpCtrlTimeDeriv v 0 0 + jumpCtrlDiffusionOp β1 σ1 v 0 0 0 ∧
    (∀ s ≤ (1 : ℝ), ∀ y, jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam
      (fun _ _ ↦ 0) (s, y) = v (s, y)) ∧
    ((∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ y : EuclideanSpace ℝ (Fin 1),
        jumpCtrlExtHamiltonian jumpCtrlDemoJumpMeasure f β1 σ1 lam1 γ1
          (jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0)) s y 0 = 0) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1),
        jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0) (1, y) = F y)) ∧
    (∀ g : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ, Measurable g → jumpCtrlEnnrealMse jumpCtrlDemoProb f β1
      σ1 lam1 γ1 (2 : ℝ) (fun _ _ ↦ 0) (jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam
        (fun _ _ ↦ 0)) (Xfam 0 0 (1 / 2)) Z1 (1 / 2) (jumpCtrlMarkovPolicyReward jumpCtrlDemoProb
          1 f F Xfam (fun _ _ ↦ 0)) ≤ jumpCtrlEnnrealMse jumpCtrlDemoProb f β1 σ1 lam1 γ1
      (2 : ℝ) (fun _ _ ↦ 0) (jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0))
      (Xfam 0 0 (1 / 2)) Z1 (1 / 2) g) ∧
    (∀ g : EuclideanSpace ℝ (Fin 1) → ℝ, Measurable g →
      jumpCtrlSpatialEnnrealMse jumpCtrlDemoProb f β1 σ1 lam1 γ1 (2 : ℝ) (fun _ _ ↦ 0)
        (jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0)) Yt Z1 (1 / 2)
        (fun x ↦ jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0) (1 / 2, x)) ≤
      jumpCtrlSpatialEnnrealMse jumpCtrlDemoProb f β1 σ1 lam1 γ1 (2 : ℝ) (fun _ _ ↦ 0)
        (jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0)) Yt Z1 (1 / 2) g ∧
      (jumpCtrlSpatialEnnrealMse jumpCtrlDemoProb f β1 σ1 lam1 γ1 (2 : ℝ) (fun _ _ ↦ 0)
          (jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0)) Yt Z1 (1 / 2) g =
        jumpCtrlSpatialEnnrealMse jumpCtrlDemoProb f β1 σ1 lam1 γ1 (2 : ℝ) (fun _ _ ↦ 0)
          (jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0)) Yt Z1 (1 / 2)
          (fun x ↦ jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0)
            (1 / 2, x)) ↔
        (fun ω ↦ g (Yt ω)) =ᵐ[jumpCtrlDemoProb]
          fun ω ↦ jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0)
            (1 / 2, Yt ω))) := by
  intro e₀ v f F 𝒟 β1 σ1 lam1 γ1 Xfam Yt Z1
  have hv_quad : v = demoQuad 2 (-2) 0 1 := by ext p; simp [v, demoQuad]; ring
  have he0_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hvSpace : IsInJumpCtrlSpace jumpCtrlDemoJumpMeasure 1 Set.univ Set.univ γ1 v :=
    isInJumpCtrlSpace_of_contDiff _ _ _ _ _ ((contDiff_const.mul (contDiff_const.sub
      contDiff_fst)).add (contDiff_const.mul (contDiff_snd.norm_sq ℝ))) fun _ _ _ _ _ _ ↦ by
        rw [jumpCtrlDemoJumpMeasure_def, smul_add]; exact ((integrable_dirac (by simp)).smul_measure
          (by norm_num)).add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
  have hHam : ∀ t x a, jumpCtrlHamiltonian jumpCtrlDemoJumpMeasure f β1 σ1 lam1 γ1 v t x a =
      2 - a ^ 2 := fun t x a ↦ by
    have hdt := hv_quad ▸ (quad_operators 2 (-2) 0 1 t x).1
    have hgen := hv_quad ▸ quad_generator_eq 2 (-2) 0 1 t a x
    have hEq := jumpCtrlExtHamiltonian_eq_add_generator jumpCtrlDemoJumpMeasure f β1 σ1 lam1 γ1 v
      t x a
    rw [jumpCtrlExtHamiltonian_apply, hdt, hgen, show f t x a = 1 - a ^ 2 - a * x 0 by
      simp [f, inner_smul_left, EuclideanSpace.inner_single_left, e₀]] at hEq; linarith
  have hmax : ∀ s y a, jumpCtrlHamiltonian jumpCtrlDemoJumpMeasure f β1 σ1 lam1 γ1 v s y a ≤
      jumpCtrlHamiltonian jumpCtrlDemoJumpMeasure f β1 σ1 lam1 γ1 v s y 0 := fun s y a ↦ by
    rw [hHam, hHam]; linarith [sq_nonneg a]
  have hhjb :
      IsJumpCtrlHJBSolution jumpCtrlDemoJumpMeasure 1 Set.univ Set.univ f F β1 σ1 lam1 γ1 v :=
    (isJumpCtrlHJBSolution_iff ..).2 ⟨⟨0, trivial⟩, fun t _ x _ ↦
      ⟨bddAbove_jumpCtrlHamiltonian_of_isMax _ _ _ _ _ _ _ t x fun a _ ↦ hmax t x a, by
        rw [← jumpCtrlHamiltonian_eq_sSup_of_isMax _ _ _ _ _ _ _ t x (a₀ := 0) trivial
          fun a _ ↦ hmax t x a, hHam, hv_quad, (quad_operators 2 (-2) 0 1 t x).1]; linarith⟩,
      fun x _ ↦ by simp [v, F]⟩
  have hdyn : SolvesJumpDiffusionDynkin jumpCtrlDemoProb jumpCtrlDemoJumpMeasure 1 Set.univ
      Set.univ 𝒟 β1 σ1 lam1 γ1 (Xfam 0 0) (fun _ _ ↦ 0) 0 0 :=
    demo_dynkin_on_Icc 0 1 zero_le_one le_rfl 0
  obtain ⟨h1, h2, h3, h4⟩ := (solvesJumpDiffusionDynkin_iff ..).1 hdyn
  have hAdm : IsAdmissibleJumpControl jumpCtrlDemoProb jumpCtrlDemoJumpMeasure 1 Set.univ Set.univ
      (𝒟 ∩ {w | IsInJumpCtrlSpace jumpCtrlDemoJumpMeasure 1 Set.univ Set.univ γ1 w})
      f F β1 σ1 lam1 γ1 (Xfam 0 0) (fun _ _ ↦ 0) 0 0 := (isAdmissibleJumpControl_iff ..).2
    ⟨(solvesJumpDiffusionDynkin_iff ..).2 ⟨h1, h2, h3, fun w hw ↦ h4 w hw.1⟩, .of_forall fun _ ↦ by
      simp only [f, zero_pow two_ne_zero, zero_smul, inner_zero_left, sub_zero]
      exact intervalIntegrable_const, .of_finite, .of_finite⟩
  have hvClassV := ((isInJumpCtrlSpace_iff ..).1 hvSpace).2
  let Vα := jumpCtrlMarkovPolicyReward jumpCtrlDemoProb 1 f F Xfam (fun _ _ ↦ 0)
  have hVα_eq : ∀ s ≤ (1 : ℝ), ∀ y, Vα (s, y) = v (s, y) := by
    intro s hs y
    have h2s : 0 ≤ 2 * (1 - s) := by linarith
    rw [show Vα (s, y) = jumpCtrlPolicyReward jumpCtrlDemoProb 1 f F (Xfam s y) (fun _ _ ↦ 0) s
      from rfl, jumpCtrlPolicyReward_apply, demo_prob_integral]
    simp only [f, zero_pow two_ne_zero, zero_smul, inner_zero_left, sub_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    simp only [F, Xfam, inner_smul_right, norm_add_sq_real, norm_smul, Real.norm_eq_abs, he0_norm,
      mul_one, mul_pow, sq_abs, Real.sq_sqrt h2s, Bool.false_eq_true, ite_true, ite_false, v]
    ring
  have hVα_mem : Vα ∈ 𝒟 := ⟨2, -2, 0, 1, fun s hs y ↦ by
    rw [hVα_eq s hs y, hv_quad]; rfl⟩
  have hVα_classV : IsInJumpCtrlClassV jumpCtrlDemoJumpMeasure 1 Set.univ Set.univ γ1 Vα := by
    rw [isInJumpCtrlClassV_iff]
    refine ⟨?_, fun t ht x _ a _ ↦ ?_⟩
    · obtain ⟨hc1, hcd, hc_dt, hc_gr, hc_hs⟩ := (isJumpCtrlC12_iff 1 v).1
        ((isInJumpCtrlClassV_iff ..).1 hvClassV).1
      have h_eqOn : Set.EqOn Vα v (Set.Ico 0 1 ×ˢ Set.univ) :=
        fun p hp ↦ hVα_eq p.1 hp.1.2.le p.2
      have h_ev : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x, (fun s ↦ Vα (s, x)) =ᶠ[𝓝 t] fun s ↦ v (s, x) :=
        fun t ht x ↦ Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun s hs ↦ hVα_eq s hs.le x
      have h_dt : Set.EqOn (fun p ↦ jumpCtrlTimeDeriv Vα p.1 p.2)
          (fun p ↦ jumpCtrlTimeDeriv v p.1 p.2) (Set.Ico 0 1 ×ˢ Set.univ) := fun p hp ↦ by
        simp only [jumpCtrlTimeDeriv_apply]; exact (h_ev p.1 hp.1 p.2).deriv_eq
      have h_gr : Set.EqOn (fun p ↦ jumpCtrlSpaceGrad Vα p.1 p.2)
          (fun p ↦ jumpCtrlSpaceGrad v p.1 p.2) (Set.Ico 0 1 ×ˢ Set.univ) := fun p hp ↦ by
        simp only [jumpCtrlSpaceGrad_apply,
          show (fun q ↦ Vα (p.1, q)) = fun q ↦ v (p.1, q) from funext fun q ↦
            hVα_eq p.1 hp.1.2.le q]
      have h_hs : Set.EqOn (fun p ↦ jumpCtrlSpaceHessian Vα p.1 p.2)
          (fun p ↦ jumpCtrlSpaceHessian v p.1 p.2) (Set.Ico 0 1 ×ˢ Set.univ) := fun p hp ↦ by
        simp only [jumpCtrlSpaceHessian_apply,
          show (fun q ↦ Vα (p.1, q)) = fun q ↦ v (p.1, q) from funext fun q ↦
            hVα_eq p.1 hp.1.2.le q]
      refine (isJumpCtrlC12_iff 1 Vα).2 ⟨hc1.congr h_eqOn, fun t ht x ↦ ⟨?_, ?_⟩,
        hc_dt.congr h_dt, hc_gr.congr h_gr, hc_hs.congr h_hs⟩
      · exact (hcd t ht x).1.congr_of_eventuallyEq (h_ev t ht x)
      · rw [show (fun y ↦ Vα (t, y)) = fun y ↦ v (t, y) from funext fun y ↦ hVα_eq t ht.2.le y]
        exact (hcd t ht x).2
    · simpa only [jumpCtrlJumpDiff_apply, hVα_eq t ht.2.le] using
        ((isInJumpCtrlClassV_iff ..).1 hvClassV).2 t ht x trivial a trivial
  have hH_Vα_zero : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ y,
      jumpCtrlExtHamiltonian jumpCtrlDemoJumpMeasure f β1 σ1 lam1 γ1 Vα s y 0 = 0 := by
    intro s hs y
    have hdt : jumpCtrlTimeDeriv Vα s y = jumpCtrlTimeDeriv v s y := by
      rw [jumpCtrlTimeDeriv_apply, jumpCtrlTimeDeriv_apply]
      exact EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Iio_mem_nhds hs.2) fun τ hτ ↦ hVα_eq τ hτ.le y)
    have hgr : jumpCtrlSpaceGrad Vα s y = jumpCtrlSpaceGrad v s y := by
      simp only [jumpCtrlSpaceGrad_apply,
        show (fun q ↦ Vα (s, q)) = fun q ↦ v (s, q) from funext fun q ↦ hVα_eq s hs.2.le q]
    have hhs : jumpCtrlSpaceHessian Vα s y = jumpCtrlSpaceHessian v s y := by
      simp only [jumpCtrlSpaceHessian_apply,
        show (fun q ↦ Vα (s, q)) = fun q ↦ v (s, q) from funext fun q ↦ hVα_eq s hs.2.le q]
    have heq : jumpCtrlExtHamiltonian jumpCtrlDemoJumpMeasure f β1 σ1 lam1 γ1 Vα s y 0 =
        jumpCtrlExtHamiltonian jumpCtrlDemoJumpMeasure f β1 σ1 lam1 γ1 v s y 0 := by
      simp only [jumpCtrlExtHamiltonian_apply, jumpCtrlHamiltonian_apply, jumpCtrlDiffusionOp_apply,
        jumpCtrlJumpIntegral_apply, jumpCtrlJumpDiff_apply, hdt, hgr, hhs, hVα_eq s hs.2.le]
    rw [heq]
    exact jumpCtrlExtHamiltonian_eq_zero_of_hjb_of_isMax (αHat := fun _ _ ↦ 0)
      jumpCtrlDemoJumpMeasure hhjb hs trivial trivial fun a _ ↦ hmax s y a
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := by norm_num
  have hG_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      jumpCtrlG f β1 σ1 lam1 γ1 (2 : ℝ) Vα (1 / 2) p.1 p.2 0) := by
    have hdt : ∀ p : EuclideanSpace ℝ (Fin 1), jumpCtrlTimeDeriv Vα (1 / 2) p =
        jumpCtrlTimeDeriv v (1 / 2) p := fun p ↦ by
      rw [jumpCtrlTimeDeriv_apply, jumpCtrlTimeDeriv_apply]
      exact EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
          fun τ hτ ↦ hVα_eq τ hτ.le p)
    rw [show (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        jumpCtrlG f β1 σ1 lam1 γ1 (2 : ℝ) Vα (1 / 2) p.1 p.2 0) = fun p ↦ v (1 / 2, p.1) +
          (2 : ℝ) * ((-2) + 1 + (1 / 2 : ℝ) + 1 * (v (1 / 2, p.1 + p.2 • e₀) - v (1 / 2, p.1)))
        by
      ext p; obtain ⟨hdtv, hgrv, hhsv⟩ := quad_operators 2 (-2) 0 1 (1 / 2) p.1
      rw [← hv_quad] at hdtv hgrv hhsv
      rw [jumpCtrlG_apply, hVα_eq (1 / 2) (by norm_num) p.1, hdt p.1, hdtv,
        jumpCtrlDiffusionOp_apply, jumpCtrlSpaceGrad_apply,
        show (fun q ↦ Vα (1 / 2, q)) = fun q ↦ v (1 / 2, q) from
          funext fun q ↦ hVα_eq (1 / 2) (by norm_num) q,
        ← jumpCtrlSpaceGrad_apply, hgrv, jumpCtrlSpaceHessian_apply,
        show (fun q ↦ Vα (1 / 2, q)) = fun q ↦ v (1 / 2, q) from
          funext fun q ↦ hVα_eq (1 / 2) (by norm_num) q,
        ← jumpCtrlSpaceHessian_apply, hhsv, jumpCtrlJumpDiff_apply,
        hVα_eq (1 / 2) (by norm_num), hVα_eq (1 / 2) (by norm_num)]
      simp [β1, σ1, f, lam1, γ1]]
    dsimp only [v]; fun_prop
  have hMarkov_dpp : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      ∃ h₀ ∈ Set.Ioc s 1,
        (∀ h ∈ Set.Ioc s h₀, SolvesJumpDiffusionDynkin jumpCtrlDemoProb jumpCtrlDemoJumpMeasure
          h Set.univ Set.univ 𝒟 β1 σ1 lam1 γ1 (Xfam s y) (fun _ _ ↦ 0) s y) ∧
        (∀ h ∈ Set.Ioc s h₀, (∀ᵐ ω ∂jumpCtrlDemoProb, IntervalIntegrable
          (fun τ ↦ f τ (Xfam s y τ ω) 0) volume s h) ∧ Integrable (fun ω ↦
            ∫ τ in s..h, f τ (Xfam s y τ ω) 0) jumpCtrlDemoProb) ∧
        (∀ h ∈ Set.Ioc s h₀, Vα (s, y) = ∫ ω, ((∫ τ in s..h, f τ (Xfam s y τ ω) 0) +
          Vα (h, Xfam s y h ω)) ∂jumpCtrlDemoProb) ∧
        (∀ᵐ ω ∂jumpCtrlDemoProb, Tendsto (fun τ ↦ Xfam s y τ ω) (𝓝[>] s) (𝓝 y)) ∧
        ContinuousWithinAt (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          jumpCtrlExtHamiltonian jumpCtrlDemoJumpMeasure f β1 σ1 lam1 γ1 Vα p.1 p.2 0)
          (Set.Ici s ×ˢ Set.univ) (s, y) ∧
        ∃ B : Bool × Bool → ℝ, Integrable B jumpCtrlDemoProb ∧
          ∀ᵐ ω ∂jumpCtrlDemoProb, ∀ τ ∈ Set.Ioo s h₀,
            |jumpCtrlExtHamiltonian jumpCtrlDemoJumpMeasure f β1 σ1 lam1 γ1 Vα τ
              (Xfam s y τ ω) 0| ≤ B ω := by
    intro s hs y _
    refine ⟨1, ⟨hs.2, le_rfl⟩, fun h hh ↦ ?_, fun h hh ↦ ⟨.of_forall fun _ ↦ ?_, .of_finite⟩,
      fun h hh ↦ ?_, .of_forall fun ω ↦ ?_, ?_, (fun _ : Bool × Bool ↦ (1 : ℝ)),
      integrable_const 1, .of_forall fun ω τ hτ ↦ ?_⟩
    · exact demo_dynkin_on_Icc s h hh.1.le hh.2 y
    · simp only [f, zero_pow two_ne_zero, zero_smul, inner_zero_left, sub_zero]
      exact intervalIntegrable_const
    · rw [hVα_eq s hs.2.le y, demo_prob_integral]
      simp only [f, zero_pow two_ne_zero, zero_smul, inner_zero_left, sub_zero,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have h2h : 0 ≤ 2 * (h - s) := by linarith [hh.1]
      simp only [Xfam, hVα_eq h hh.2, v, inner_smul_right, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, he0_norm, mul_one, mul_pow, sq_abs, Real.sq_sqrt h2h,
        Bool.false_eq_true, ite_true, ite_false]
      ring
    · have hcont : Continuous (fun τ ↦ Xfam s y τ ω) := by dsimp only [Xfam]; fun_prop
      have h0 : Xfam s y s ω = y := by simp [Xfam]
      have hT : Tendsto (fun τ ↦ Xfam s y τ ω) (𝓝[>] s) (𝓝 (Xfam s y s ω)) :=
        (hcont.tendsto s).mono_left nhdsWithin_le_nhds
      rwa [h0] at hT
    · rw [ContinuousWithinAt, hH_Vα_zero s hs y]
      refine tendsto_const_nhds.congr' ?_
      have h1 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin 1) in 𝓝[Set.Ici s ×ˢ Set.univ] (s, y), p.1 < 1 :=
        nhdsWithin_le_nhds
          ((continuousAt_fst (p := (s, y))).preimage_mem_nhds (Iio_mem_nhds hs.2))
      exact (h1.and self_mem_nhdsWithin).mono fun p ⟨hp1, hp2⟩ ↦
        (hH_Vα_zero p.1 ⟨hs.1.trans hp2.1, hp1⟩ p.2).symm
    · rw [hH_Vα_zero τ ⟨hs.1.trans hτ.1.le, hτ.2⟩ (Xfam s y τ ω), abs_zero]; norm_num
  have hTermInit : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      Xfam 1 y 1 =ᵐ[jumpCtrlDemoProb] fun _ ↦ y :=
    fun y _ ↦ .of_forall fun ω ↦ by simp [Xfam]
  have hFK := jumpCtrl_feynmanKac jumpCtrlDemoJumpMeasure f F β1 σ1 lam1 γ1 Xfam (fun _ _ ↦ 0)
    hVα_mem hMarkov_dpp hTermInit
  have hXt_indep : IndepFun (Xfam 0 0 (1 / 2)) Z1 jumpCtrlDemoProb := by
    simpa [Xfam, Z1, jumpCtrlDemoProb_def, zero_add] using
      indepFun_prod (μ := jumpCtrlDemoCoin) (ν := jumpCtrlDemoCoin)
        (X := fun b : Bool ↦ (Real.sqrt (2 * (1 / 2 - 0)) * (if b then (1 : ℝ) else -1)) • e₀)
        (Y := fun b : Bool ↦ if b then (1 : ℝ) else -1) (by fun_prop) (by fun_prop)
  have hYt_indep : IndepFun Yt Z1 jumpCtrlDemoProb := by
    simpa [Yt, Z1, jumpCtrlDemoProb_def] using
      indepFun_prod (μ := jumpCtrlDemoCoin) (ν := jumpCtrlDemoCoin)
        (X := fun b : Bool ↦ (if b then (2 : ℝ) else -3) • e₀)
        (Y := fun b : Bool ↦ if b then (1 : ℝ) else -1) (by fun_prop) (by fun_prop)
  refine ⟨hvSpace, hhjb, hdyn, (jumpCtrl_verification_theorem hvSpace (show v ∈ 𝒟 from
      ⟨2, -2, 0, 1, fun s _ y ↦ by rw [hv_quad]; rfl⟩) hhjb (fun _ _ _ _ ↦ trivial)
      (fun s _ y _ a _ ↦ hmax s y a) (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) hAdm).2.2,
    deriv_deriv_jumpCtrlPsi_zero β1 σ1 (by decide : 0 < 1)
      ((isInJumpCtrlClassV_iff ..).1 hvClassV).1 (show (0 : ℝ) ∈ Set.Ico 0 1 by norm_num) 0 0,
    hVα_eq, ⟨fun s hs y ↦ hFK.1 s hs y trivial, fun y ↦ hFK.2 y trivial⟩,
    fun g hg ↦ (jumpCtrl_prop2_lintegral_minimizer Xfam hhalf hdyn hVα_classV hVα_mem
      (fun _ _ ↦ trivial) (fun y hy ↦ hMarkov_dpp (1 / 2) hhalf y hy) (by fun_prop) (by fun_prop)
      demo_z1_law hXt_indep hG_meas MemLp.of_discrete hg).1,
    fun g hg ↦ jumpCtrl_prop2_spatial_lintegral_minimizer Xfam hhalf hVα_classV hVα_mem
      (fun _ _ ↦ trivial) hMarkov_dpp hTermInit (by fun_prop) (.of_forall fun _ ↦ trivial)
      (by fun_prop) demo_z1_law hYt_indep hG_meas MemLp.of_discrete hg⟩
end ConcreteWitness
end Papers.arxiv_2505_15602
end
