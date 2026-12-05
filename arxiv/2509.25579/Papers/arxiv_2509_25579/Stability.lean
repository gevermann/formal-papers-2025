module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, Velimir Todorovski, Kwang
   Hak Kim, Alessandro Astolfi, "Integrator Forwading Design for Unicycles with Constant and
   Actuated Velocity in Polar Coordinates", arXiv:2509.25579,
   https://arxiv.org/abs/2509.25579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Papers.arxiv_2509_25579.Kinematics

/-!
# Section 2 (Part 2): Polar Global Asymptotic Stability and Strict CLFs

This module formalizes Definitions 1–2 and the Cartesian attractivity bridge from Section 2.2
("State spaces, stability and CLF definitions") of Miroslav Krstić, Velimir Todorovski, Kwang Hak
Kim, and Alessandro Astolfi, *Integrator Forwading Design for Unicycles with Constant and Actuated
Velocity in Polar Coordinates*, `arXiv:2509.25579`, in Lean with standard axioms.

## Main declarations

- **Global asymptotic stability on polar state spaces**:
  `Papers.arxiv_2509_25579.IsGASOn`,
  `Papers.arxiv_2509_25579.isGASOn_def`,
  `Papers.arxiv_2509_25579.isGASOn_iff`,
  `Papers.arxiv_2509_25579.isGlobalForwardODESol_modular_iff`,
  `Papers.arxiv_2509_25579.isGASOn_iff_closedLoop`,
  `Papers.arxiv_2509_25579.cartesian_attractivity_of_isGASOn`.
- **Strict control Lyapunov functions**:
  `Papers.arxiv_2509_25579.IsStrictCLF`,
  `Papers.arxiv_2509_25579.isStrictCLF_def`,
  `Papers.arxiv_2509_25579.isStrictCLF_iff`,
  `Papers.arxiv_2509_25579.IsStrictCLF.of_components`,
  `Papers.arxiv_2509_25579.IsStrictCLF.mono_domain`,
  `Papers.arxiv_2509_25579.IsStrictCLF.differentiableAt`,
  `Papers.arxiv_2509_25579.IsStrictCLF.exists_control_deriv_neg`.
- **Non-vacuity witnesses**:
  `Papers.arxiv_2509_25579.exists_isGASOn_radial_ray_witness`,
  `Papers.arxiv_2509_25579.exists_isStrictCLF_sigmaSpace1`.

## Source correspondence

All references below refer to `root.tex` (`arXiv:2509.25579`):
- Definition 1 (`\label{def-our-GAS}`, lines 331–338): `IsGASOn`, `isGASOn_iff_closedLoop`.
- Definition 2 (`\label{def-CLF}`, lines 342–357): `IsStrictCLF`, `IsStrictCLF.of_components`,
  `IsStrictCLF.exists_control_deriv_neg`.
- Corollary 1 polar-to-Cartesian attractivity mechanism (lines
  478–480): `cartesian_attractivity_of_isGASOn`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2509_25579

/-! ## 1. Global Asymptotic Stability (`IsGASOn`) and Strict CLFs (`IsStrictCLF`) -/

section GASAndCLF

/-- Global asymptotic stability of the origin on a polar state space `Q` (with origin-distance
metric `metricQ`) for the reduced modular system `reducedModularField k₁ ωTilde`. -/
def IsGASOn (k₁ : ℝ) (ωTilde : (ℝ × ℝ × ℝ) → ℝ) (Q : Set (ℝ × ℝ × ℝ))
    (metricQ : (ℝ × ℝ × ℝ) → ℝ) : Prop :=
  ContinuousOn ωTilde Q ∧
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ p₀ ∈ Q, ∀ p : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol (reducedModularField k₁ ωTilde) Q p₀ p →
          ∀ t : ℝ, 0 ≤ t → metricQ (p t) ≤ β (metricQ p₀) t

/-- Defining equality for `IsGASOn`. -/
theorem isGASOn_def (k₁ : ℝ) (ωTilde : (ℝ × ℝ × ℝ) → ℝ) (Q : Set (ℝ × ℝ × ℝ))
    (metricQ : (ℝ × ℝ × ℝ) → ℝ) :
    IsGASOn k₁ ωTilde Q metricQ = (ContinuousOn ωTilde Q ∧
      ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ p₀ ∈ Q, ∀ p : ℝ → ℝ × ℝ × ℝ,
          ODE.IsGlobalForwardODESol (reducedModularField k₁ ωTilde) Q p₀ p →
            ∀ t : ℝ, 0 ≤ t → metricQ (p t) ≤ β (metricQ p₀) t) := rfl

@[simp, grind =]
theorem isGASOn_iff {k₁ : ℝ} {ωTilde : (ℝ × ℝ × ℝ) → ℝ} {Q : Set (ℝ × ℝ × ℝ)}
    {metricQ : (ℝ × ℝ × ℝ) → ℝ} :
    IsGASOn k₁ ωTilde Q metricQ ↔ ContinuousOn ωTilde Q ∧
      ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ p₀ ∈ Q, ∀ p : ℝ → ℝ × ℝ × ℝ,
          ODE.IsGlobalForwardODESol (reducedModularField k₁ ωTilde) Q p₀ p →
            ∀ t : ℝ, 0 ≤ t → metricQ (p t) ≤ β (metricQ p₀) t := Iff.rfl

/-- On any `Q ⊆ stateSpaceS`, global forward ODE solutions of
`unicyclePolarClosedLoopField (forwardVelLaw k₁) (steeringCancelLaw k₁ ωTilde)` coincide with
global forward ODE solutions of `reducedModularField k₁ ωTilde`. -/
theorem isGlobalForwardODESol_modular_iff {k₁ : ℝ} {ωTilde : (ℝ × ℝ × ℝ) → ℝ}
    {Q : Set (ℝ × ℝ × ℝ)} (hQ : Q ⊆ stateSpaceS) {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ} :
    ODE.IsGlobalForwardODESol
        (unicyclePolarClosedLoopField (forwardVelLaw k₁) (steeringCancelLaw k₁ ωTilde)) Q p₀ p ↔
      ODE.IsGlobalForwardODESol (reducedModularField k₁ ωTilde) Q p₀ p := by
  simp only [ODE.isGlobalForwardODESol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hmem ↦ forall₂_congr fun t ht ↦ ?_
  have hp1 : (p t).1 ≠ 0 := (hQ (hmem t ht)).ne'
  rw [unicyclePolarClosedLoopField_modular_eq k₁ ωTilde hp1]

/-- Equivalence between `IsGASOn` for the reduced modular system and for the full closed-loop
polar system on any `Q ⊆ stateSpaceS`. -/
theorem isGASOn_iff_closedLoop {k₁ : ℝ} {ωTilde : (ℝ × ℝ × ℝ) → ℝ}
    {Q : Set (ℝ × ℝ × ℝ)} (hQ : Q ⊆ stateSpaceS) {metricQ : (ℝ × ℝ × ℝ) → ℝ} :
    IsGASOn k₁ ωTilde Q metricQ ↔
      ContinuousOn ωTilde Q ∧
        ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
          ∀ p₀ ∈ Q, ∀ p : ℝ → ℝ × ℝ × ℝ,
            ODE.IsGlobalForwardODESol
              (unicyclePolarClosedLoopField (forwardVelLaw k₁) (steeringCancelLaw k₁ ωTilde))
              Q p₀ p →
              ∀ t : ℝ, 0 ≤ t → metricQ (p t) ≤ β (metricQ p₀) t := by
  rw [isGASOn_iff]
  refine and_congr_right fun _ ↦ exists_congr fun β ↦ and_congr_right fun _ ↦
    forall₂_congr fun p₀ _ ↦ forall_congr' fun p ↦ ?_
  rw [isGlobalForwardODESol_modular_iff hQ]

/-- **Cartesian attractivity from polar GAS on `stateSpaceS`**: if the origin is GAS on
`stateSpaceS` with metric `metricS`, then there exists a class-`𝒦ℒ` function `βCart` such that
for any initial Cartesian state `(x₀, y₀, θ₀)` with `0 < x₀ ^ 2 + y₀ ^ 2` and any global forward
polar trajectory `p` starting at `cartesianToPolar (x₀, y₀, θ₀)`, the Cartesian trajectory
`(x, y, θ) = polarToCartesian ∘ p` stays away from the planar origin (`0 < x(t)^2 + y(t)^2`)
and satisfies `|x(t)| + |y(t)| + |θ(t)| ≤ βCart (|x₀| + |y₀| + |θ₀| + |atan2 y₀ x₀ + π|) t`
for all `t ≥ 0`. -/
theorem cartesian_attractivity_of_isGASOn {k₁ : ℝ} {ωTilde : (ℝ × ℝ × ℝ) → ℝ}
    (hgas : IsGASOn k₁ ωTilde stateSpaceS metricS) :
    ∃ βCart : ℝ → ℝ → ℝ, ODE.IsClassKL βCart ∧
      ∀ x₀ y₀ θ₀ : ℝ, 0 < x₀ ^ 2 + y₀ ^ 2 →
        ∀ p : ℝ → ℝ × ℝ × ℝ,
          ODE.IsGlobalForwardODESol (reducedModularField k₁ ωTilde) stateSpaceS
            (cartesianToPolar (x₀, y₀, θ₀)) p →
            ∀ t : ℝ, 0 ≤ t →
              0 < (polarToCartesian (p t)).1 ^ 2 + (polarToCartesian (p t)).2.1 ^ 2 ∧
              |(polarToCartesian (p t)).1| + |(polarToCartesian (p t)).2.1| +
                |(polarToCartesian (p t)).2.2| ≤
                  βCart (|x₀| + |y₀| + |θ₀| + |atan2 y₀ x₀ + Real.pi|) t := by
  obtain ⟨_, β, hβ, hbound⟩ := hgas
  let βCart : ℝ → ℝ → ℝ := fun r t ↦ Real.sqrt 2 * β (2 * r) t
  have hβCart : ODE.IsClassKL βCart :=
    (hβ.comp_left (ODE.isClassK_mul_left zero_lt_two)).const_mul (Real.sqrt_pos.mpr zero_lt_two)
  refine ⟨βCart, hβCart, fun x₀ y₀ θ₀ hxy p hp t ht ↦ ?_⟩
  have hp₀_mem : cartesianToPolar (x₀, y₀, θ₀) ∈ stateSpaceS :=
    cartesianToPolar_fst_pos hxy
  have hpt_mem : p t ∈ stateSpaceS := hp.mem_domain ht
  refine ⟨polarToCartesian_fst_pos hpt_mem, ?_⟩
  have h1 := abs_add_abs_add_abs_polarToCartesian_le (stateSpaceS_subset_sigmaSpace hpt_mem)
  have h2 := hbound (cartesianToPolar (x₀, y₀, θ₀)) hp₀_mem p hp t ht
  have h3 := metricS_cartesianToPolar_le_two_mul x₀ y₀ θ₀
  have hm0 : 0 ≤ metricS (cartesianToPolar (x₀, y₀, θ₀)) :=
    metricS_nonneg (stateSpaceS_subset_sigmaSpace hp₀_mem)
  have hnonneg2 : 0 ≤ 2 * (|x₀| + |y₀| + |θ₀| + |atan2 y₀ x₀ + Real.pi|) := by positivity
  have hmono := (hβ.isClassK_left ht).monotoneOn hm0 hnonneg2 h3
  have hmul : Real.sqrt 2 * metricS (p t) ≤
      Real.sqrt 2 * β (metricS (cartesianToPolar (x₀, y₀, θ₀))) t :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2)
  have hmul2 : Real.sqrt 2 * β (metricS (cartesianToPolar (x₀, y₀, θ₀))) t ≤
      Real.sqrt 2 * β (2 * (|x₀| + |y₀| + |θ₀| + |atan2 y₀ x₀ + Real.pi|)) t :=
    mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg 2)
  exact h1.trans (hmul.trans hmul2)

/-- **Strict Control Lyapunov Function (CLF)** for the polar unicycle system on `Sigma` with
origin-distance metric `metricQ`: `V` has continuous partial derivatives `(Vρ, Vδ, Vγ)` on
`Sigma`, is sandwiched between two class-`𝒦` functions of `metricQ`, and admits a strict
decrease control pair `(u₁, u₂) = (v / ρ, ω) ∈ ℝ²` at every `p ∈ Sigma \ {(0, 0, 0)}`. -/
def IsStrictCLF (V : (ℝ × ℝ × ℝ) → ℝ) (Sigma : Set (ℝ × ℝ × ℝ))
    (metricQ : (ℝ × ℝ × ℝ) → ℝ) : Prop :=
  ∃ Vρ Vδ Vγ : (ℝ × ℝ × ℝ) → ℝ,
    ContinuousOn Vρ Sigma ∧ ContinuousOn Vδ Sigma ∧ ContinuousOn Vγ Sigma ∧
    (∀ p ∈ Sigma, HasFDerivAt V
      (Vρ p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        Vδ p • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        Vγ p • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p) ∧
    (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassK α₁ ∧ ODE.IsClassK α₂ ∧
      ∀ p ∈ Sigma, α₁ (metricQ p) ≤ V p ∧ V p ≤ α₂ (metricQ p)) ∧
    (∀ p ∈ Sigma, p ≠ (0, 0, 0) → ∃ u₁ u₂ : ℝ,
      (-Vρ p * p.1 * Real.cos p.2.2 + (Vδ p + Vγ p) * Real.sin p.2.2) * u₁ -
        Vγ p * u₂ < 0)

/-- Defining equality for `IsStrictCLF`. -/
theorem isStrictCLF_def (V : (ℝ × ℝ × ℝ) → ℝ) (Sigma : Set (ℝ × ℝ × ℝ))
    (metricQ : (ℝ × ℝ × ℝ) → ℝ) :
    IsStrictCLF V Sigma metricQ =
      (∃ Vρ Vδ Vγ : (ℝ × ℝ × ℝ) → ℝ,
        ContinuousOn Vρ Sigma ∧ ContinuousOn Vδ Sigma ∧ ContinuousOn Vγ Sigma ∧
        (∀ p ∈ Sigma, HasFDerivAt V
          (Vρ p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            Vδ p • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
            Vγ p • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          p) ∧
        (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassK α₁ ∧ ODE.IsClassK α₂ ∧
          ∀ p ∈ Sigma, α₁ (metricQ p) ≤ V p ∧ V p ≤ α₂ (metricQ p)) ∧
        (∀ p ∈ Sigma, p ≠ (0, 0, 0) → ∃ u₁ u₂ : ℝ,
          (-Vρ p * p.1 * Real.cos p.2.2 + (Vδ p + Vγ p) * Real.sin p.2.2) * u₁ -
            Vγ p * u₂ < 0)) := rfl

@[simp, grind =]
theorem isStrictCLF_iff {V : (ℝ × ℝ × ℝ) → ℝ} {Sigma : Set (ℝ × ℝ × ℝ)}
    {metricQ : (ℝ × ℝ × ℝ) → ℝ} :
    IsStrictCLF V Sigma metricQ ↔
      ∃ Vρ Vδ Vγ : (ℝ × ℝ × ℝ) → ℝ,
        ContinuousOn Vρ Sigma ∧ ContinuousOn Vδ Sigma ∧ ContinuousOn Vγ Sigma ∧
        (∀ p ∈ Sigma, HasFDerivAt V
          (Vρ p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            Vδ p • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
            Vγ p • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          p) ∧
        (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassK α₁ ∧ ODE.IsClassK α₂ ∧
          ∀ p ∈ Sigma, α₁ (metricQ p) ≤ V p ∧ V p ≤ α₂ (metricQ p)) ∧
        (∀ p ∈ Sigma, p ≠ (0, 0, 0) → ∃ u₁ u₂ : ℝ,
          (-Vρ p * p.1 * Real.cos p.2.2 + (Vδ p + Vγ p) * Real.sin p.2.2) * u₁ -
            Vγ p * u₂ < 0) := Iff.rfl

/-- Componentwise constructor for `IsStrictCLF`. -/
theorem IsStrictCLF.of_components {V Vρ Vδ Vγ : (ℝ × ℝ × ℝ) → ℝ}
    {Sigma : Set (ℝ × ℝ × ℝ)} {metricQ : (ℝ × ℝ × ℝ) → ℝ}
    (hVρ : ContinuousOn Vρ Sigma) (hVδ : ContinuousOn Vδ Sigma) (hVγ : ContinuousOn Vγ Sigma)
    (hfderiv : ∀ p ∈ Sigma, HasFDerivAt V
      (Vρ p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        Vδ p • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        Vγ p • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p)
    {α₁ α₂ : ℝ → ℝ} (hα₁ : ODE.IsClassK α₁) (hα₂ : ODE.IsClassK α₂)
    (hbounds : ∀ p ∈ Sigma, α₁ (metricQ p) ≤ V p ∧ V p ≤ α₂ (metricQ p))
    (hdec : ∀ p ∈ Sigma, p ≠ (0, 0, 0) → ∃ u₁ u₂ : ℝ,
      (-Vρ p * p.1 * Real.cos p.2.2 + (Vδ p + Vγ p) * Real.sin p.2.2) * u₁ -
        Vγ p * u₂ < 0) :
    IsStrictCLF V Sigma metricQ :=
  ⟨Vρ, Vδ, Vγ, hVρ, hVδ, hVγ, hfderiv, ⟨α₁, α₂, hα₁, hα₂, hbounds⟩, hdec⟩

/-- Restriction of a strict CLF to a subset `Sigma' ⊆ Sigma`. -/
theorem IsStrictCLF.mono_domain {V : (ℝ × ℝ × ℝ) → ℝ} {Sigma Sigma' : Set (ℝ × ℝ × ℝ)}
    {metricQ : (ℝ × ℝ × ℝ) → ℝ} (hV : IsStrictCLF V Sigma metricQ) (hsub : Sigma' ⊆ Sigma) :
    IsStrictCLF V Sigma' metricQ := by
  obtain ⟨Vρ, Vδ, Vγ, hVρ, hVδ, hVγ, hfderiv, ⟨α₁, α₂, hα₁, hα₂, hbounds⟩, hdec⟩ := hV
  exact ⟨Vρ, Vδ, Vγ, hVρ.mono hsub, hVδ.mono hsub, hVγ.mono hsub,
    fun p hp ↦ hfderiv p (hsub hp), ⟨α₁, α₂, hα₁, hα₂, fun p hp ↦ hbounds p (hsub hp)⟩,
    fun p hp hne ↦ hdec p (hsub hp) hne⟩

/-- Every strict CLF on `Sigma` is Fréchet differentiable at every `p ∈ Sigma`. -/
theorem IsStrictCLF.differentiableAt {V : (ℝ × ℝ × ℝ) → ℝ} {Sigma : Set (ℝ × ℝ × ℝ)}
    {metricQ : (ℝ × ℝ × ℝ) → ℝ} (hV : IsStrictCLF V Sigma metricQ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Sigma) : DifferentiableAt ℝ V p := by
  obtain ⟨_, _, _, _, _, _, hfderiv, _, _⟩ := hV
  exact (hfderiv p hp).differentiableAt

/-- At any interior radial point `p ∈ Sigma` with `p.1 ≠ 0`, a strict CLF admits concrete
control inputs `(v, ω)` making the directional derivative `fderiv ℝ V p (unicyclePolarField v ω p)`
strictly negative. -/
theorem IsStrictCLF.exists_control_deriv_neg {V : (ℝ × ℝ × ℝ) → ℝ} {Sigma : Set (ℝ × ℝ × ℝ)}
    {metricQ : (ℝ × ℝ × ℝ) → ℝ} (hV : IsStrictCLF V Sigma metricQ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Sigma) (hp1 : p.1 ≠ 0) :
    ∃ v ω : ℝ, fderiv ℝ V p (unicyclePolarField v ω p) < 0 := by
  obtain ⟨Vρ, Vδ, Vγ, _, _, _, hfderiv, _, hdec⟩ := hV
  have hne : p ≠ (0, 0, 0) := fun heq ↦ hp1 (by rw [heq])
  obtain ⟨u₁, u₂, hu⟩ := hdec p hp hne
  refine ⟨p.1 * u₁, u₂, ?_⟩
  rw [(hfderiv p hp).fderiv]
  change Vρ p * (-(p.1 * u₁) * Real.cos p.2.2) +
      Vδ p * (p.1 * u₁ * (Real.sin p.2.2 / p.1)) +
      Vγ p * (p.1 * u₁ * (Real.sin p.2.2 / p.1) - u₂) < 0
  have heq : Vρ p * (-(p.1 * u₁) * Real.cos p.2.2) +
      Vδ p * (p.1 * u₁ * (Real.sin p.2.2 / p.1)) +
      Vγ p * (p.1 * u₁ * (Real.sin p.2.2 / p.1) - u₂) =
      (-Vρ p * p.1 * Real.cos p.2.2 + (Vδ p + Vγ p) * Real.sin p.2.2) * u₁ - Vγ p * u₂ := by
    field_simp
    ring
  rwa [heq]

end GASAndCLF

/-! ## 2. Non-Vacuity Witnesses for `IsGASOn` and `IsStrictCLF` -/

section Witnesses

/-- Non-vacuity witness for `IsGASOn`: on the aligned radial ray
`Q = {p ∈ stateSpaceS | p.2.1 = 0 ∧ p.2.2 = 0}` with `k₁ = 1` and `ωTilde = 0`, `IsGASOn` holds
with exponential class-`𝒦ℒ` bound `(r, t) ↦ r * exp (-t)`, and `Q` admits an active global
forward trajectory `t ↦ (exp (-t), 0, 0)`. -/
theorem exists_isGASOn_radial_ray_witness :
    ∃ (Q : Set (ℝ × ℝ × ℝ)) (p₀ : ℝ × ℝ × ℝ) (p : ℝ → ℝ × ℝ × ℝ),
      Q ⊆ stateSpaceS ∧ p₀ ∈ Q ∧
      ODE.IsGlobalForwardODESol (reducedModularField 1 (fun _ ↦ 0)) Q p₀ p ∧
      IsGASOn 1 (fun _ ↦ 0) Q metricS := by
  let Q : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ p.2.1 = 0 ∧ p.2.2 = 0}
  let p₀ : ℝ × ℝ × ℝ := (1, 0, 0)
  let p : ℝ → ℝ × ℝ × ℝ := fun t ↦ (Real.exp (-t), 0, 0)
  have hQ_sub : Q ⊆ stateSpaceS := fun _ hq ↦ hq.1
  have hp₀_mem : p₀ ∈ Q := ⟨zero_lt_one, rfl, rfl⟩
  have hp_sol : ODE.IsGlobalForwardODESol (reducedModularField 1 (fun _ ↦ 0)) Q p₀ p := by
    refine ⟨by simp [p, p₀], fun t _ ↦ ⟨Real.exp_pos (-t), rfl, rfl⟩, fun t _ ↦ ?_⟩
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
    exact (h1.prodMk (h2.prodMk h2)).hasDerivWithinAt.congr_deriv (by
      simp [reducedModularField_apply, p])
  refine ⟨Q, p₀, p, hQ_sub, hp₀_mem, hp_sol, continuousOn_const,
    fun r t ↦ 1 * r * Real.exp (-1 * t), ODE.isClassKL_mul_exp zero_lt_one zero_lt_one,
    fun q₀ hq₀ q hq t ht ↦ ?_⟩
  have hq_cont : ContinuousOn (fun s ↦ (q s).1) (Ici 0) :=
    (continuous_fst : Continuous fun x : ℝ × ℝ × ℝ ↦ x.1).continuousOn.comp hq.continuousOn
      fun _ hs ↦ mem_univ _
  have hq_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (fun u ↦ (q u).1) (-(q s).1) (Ici s) s := by
    intro s hs
    have hd : HasDerivWithinAt (fun u ↦ (q u).1)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (reducedModularField 1 (fun _ ↦ 0) (q s)))
        (Ici s) s :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
        (hq.hasDerivWithinAt_Ici hs)
    have hmem := hq.mem_domain hs
    have hval : (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (reducedModularField 1 (fun _ ↦ 0) (q s)) =
        -(q s).1 := by
      simp [reducedModularField_apply, hmem.2.2]
    rwa [hval] at hd
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := fun u ↦ (q u).1) (lam := 1) hq_cont hq_deriv (fun s _ ↦ by simp) ht
  have hmt : metricS (q t) = (q t).1 := by
    have hm := hq.mem_domain ht
    simp [metricS_apply, hm.2.1, hm.2.2]
  have hm0 : metricS q₀ = q₀.1 := by
    simp [metricS_apply, hq₀.2.1, hq₀.2.2]
  rw [hq.apply_zero] at hle
  rw [hmt, hm0]
  simpa [sub_zero] using hle

private noncomputable def forwardingCLFWitness (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + (p.2.1 + Real.sin p.2.2) ^ 2 + 4 * Real.tan (p.2.2 / 2) ^ 2

private noncomputable def forwardingCLFWitnessRho (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * p.1

private noncomputable def forwardingCLFWitnessDelta (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * (p.2.1 + Real.sin p.2.2)

private noncomputable def forwardingCLFWitnessGamma (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * (p.2.1 + Real.sin p.2.2) * Real.cos p.2.2 +
    4 * Real.tan (p.2.2 / 2) / Real.cos (p.2.2 / 2) ^ 2

private lemma cos_half_ne_zero_of_mem_sigmaSpace1 {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    Real.cos (p.2.2 / 2) ≠ 0 := by
  rcases abs_lt.mp hp.2 with ⟨hlo, hhi⟩
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

private lemma hasFDerivAt_forwardingCLFWitness {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    HasFDerivAt forwardingCLFWitness
      (forwardingCLFWitnessRho p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        forwardingCLFWitnessDelta p •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        forwardingCLFWitnessGamma p •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
  let projRho : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let projDelta : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let projGamma : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hcos_ne : Real.cos (p.2.2 / 2) ≠ 0 := cos_half_ne_zero_of_mem_sigmaSpace1 hp
  have h1 := (projRho.hasFDerivAt (x := p)).pow 2
  have hsin := (projDelta.hasFDerivAt (x := p)).add (projGamma.hasFDerivAt (x := p)).sin
  have h2 := hsin.pow 2
  have hhalf := (projGamma.hasFDerivAt (x := p)).const_mul (2⁻¹ : ℝ)
  have htan := (Real.hasDerivAt_tan
    (by simpa [projGamma, div_eq_inv_mul] using hcos_ne)).comp_hasFDerivAt p hhalf
  have h3 := (htan.pow 2).const_mul (4 : ℝ)
  have hcomb := ((h1.add h2).add h3).congr_of_eventuallyEq (f₁ := forwardingCLFWitness)
    (Eventually.of_forall fun q ↦ by
      simp [forwardingCLFWitness, projRho, projDelta, projGamma, div_eq_inv_mul])
  refine hcomb.congr_fderiv ?_
  refine DFunLike.ext _ _ fun v ↦ ?_
  simp only [add_apply, smul_apply, Pi.add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_def, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, one_div, forwardingCLFWitnessRho, forwardingCLFWitnessDelta,
    forwardingCLFWitnessGamma, projRho, projDelta, projGamma]
  rw [show (2⁻¹ : ℝ) * p.2.2 = p.2.2 / 2 by ring]
  field_simp [hcos_ne]
  ring

private lemma algebraic_s1_bounds {a b c z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbz : b ≤ |z| + c) (hzb : |z| ≤ b + c) :
    (1 / 9 : ℝ) * (a + b + c) ^ 2 ≤ a ^ 2 + z ^ 2 + c ^ 2 ∧
      a ^ 2 + z ^ 2 + c ^ 2 ≤ 2 * (a + b + c) ^ 2 := by
  have hc : 0 ≤ c := by linarith [abs_nonneg z]
  refine ⟨?_, ?_⟩
  · have h1 : b ^ 2 ≤ 2 * z ^ 2 + 2 * c ^ 2 := by
      have hsq : b ^ 2 ≤ (|z| + c) ^ 2 := pow_le_pow_left₀ hb hbz 2
      nlinarith [sq_nonneg (|z| - c), sq_abs z]
    have h2 : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 * (a ^ 2 + z ^ 2 + c ^ 2) := by
      linarith [sq_nonneg a, sq_nonneg z]
    have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    linarith
  · have h1 : z ^ 2 ≤ (b + c) ^ 2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg z) hzb 2
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

private lemma forwardingCLFWitness_bounds {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    (1 / 9 : ℝ) * metricS1 p ^ 2 ≤ forwardingCLFWitness p ∧
      forwardingCLFWitness p ≤ 2 * metricS1 p ^ 2 := by
  have hρ : 0 ≤ p.1 := hp.1
  have hlt : |p.2.2| / 2 < Real.pi / 2 := div_lt_div_of_pos_right hp.2 zero_lt_two
  have htan_sq : Real.tan (p.2.2 / 2) ^ 2 = Real.tan (|p.2.2| / 2) ^ 2 := by
    rcases le_total 0 p.2.2 with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg]
    · rw [abs_of_nonpos hnonpos, show -p.2.2 / 2 = -(p.2.2 / 2) by ring, Real.tan_neg, neg_sq]
  have hsin_le : |Real.sin p.2.2| ≤ 2 * Real.tan (|p.2.2| / 2) := by
    have hcos_pos : 0 < Real.cos (|p.2.2| / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, abs_nonneg p.2.2], hlt⟩
    have hcos_ne : Real.cos (|p.2.2| / 2) ≠ 0 := hcos_pos.ne'
    have hsin_half_nonneg : 0 ≤ Real.sin (|p.2.2| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (abs_nonneg _) zero_le_two)
        (by linarith [Real.pi_pos])
    have habs_sin : |Real.sin p.2.2| = Real.sin (|p.2.2|) := by
      rcases le_total 0 p.2.2 with hnonneg | hnonpos
      · have hp2 : |p.2.2| < Real.pi := hp.2
        rw [abs_of_nonneg hnonneg] at hp2
        rw [abs_of_nonneg hnonneg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hp2.le)]
      · have hneg_nonneg : 0 ≤ -p.2.2 := neg_nonneg.mpr hnonpos
        have hp2 : |p.2.2| < Real.pi := hp.2
        rw [abs_of_nonpos hnonpos] at hp2
        have hsin_eq : Real.sin p.2.2 = -Real.sin (-p.2.2) := by rw [← Real.sin_neg, neg_neg]
        rw [abs_of_nonpos hnonpos, hsin_eq, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hneg_nonneg hp2.le)]
    have hsin_double : Real.sin (|p.2.2|) =
        2 * Real.sin (|p.2.2| / 2) * Real.cos (|p.2.2| / 2) := by
      conv_lhs => rw [show |p.2.2| = 2 * (|p.2.2| / 2) by ring, Real.sin_two_mul]
    rw [habs_sin, hsin_double, Real.tan_eq_sin_div_cos]
    calc 2 * Real.sin (|p.2.2| / 2) * Real.cos (|p.2.2| / 2)
        = 2 * (Real.sin (|p.2.2| / 2) / Real.cos (|p.2.2| / 2)) *
            Real.cos (|p.2.2| / 2) ^ 2 := by field_simp
      _ ≤ 2 * (Real.sin (|p.2.2| / 2) / Real.cos (|p.2.2| / 2)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_sq_le_one _)
            (mul_nonneg zero_le_two (div_nonneg hsin_half_nonneg hcos_pos.le))
      _ = 2 * (Real.sin (|p.2.2| / 2) / Real.cos (|p.2.2| / 2)) := mul_one _
  have hbz : |p.2.1| ≤ |p.2.1 + Real.sin p.2.2| + 2 * Real.tan (|p.2.2| / 2) := by
    have htri : |p.2.1| = |(p.2.1 + Real.sin p.2.2) - Real.sin p.2.2| := by ring_nf
    rw [htri]
    exact (abs_sub _ _).trans (add_le_add_right hsin_le _)
  have hzb : |p.2.1 + Real.sin p.2.2| ≤ |p.2.1| + 2 * Real.tan (|p.2.2| / 2) :=
    (abs_add_le p.2.1 (Real.sin p.2.2)).trans (add_le_add_right hsin_le _)
  have hV_eq : forwardingCLFWitness p =
      p.1 ^ 2 + (p.2.1 + Real.sin p.2.2) ^ 2 + (2 * Real.tan (|p.2.2| / 2)) ^ 2 := by
    simp only [forwardingCLFWitness, htan_sq]
    ring
  rw [hV_eq, metricS1_apply]
  exact algebraic_s1_bounds hρ (abs_nonneg p.2.1) hbz hzb

private lemma sum_four_sq_eq_zero {A B C : ℝ}
    (h : 2 * A ^ 2 + B ^ 2 + 4 * C ^ 2 + (B + 2 * C) ^ 2 = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hA : A = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg B, sq_nonneg C, sq_nonneg (B + 2 * C)])
  have hB : B = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg A, sq_nonneg C, sq_nonneg (B + 2 * C)])
  have hC : C = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg (B + 2 * C)])
  exact ⟨hA, hB, hC⟩

private lemma forwarding_clf_algebra {s c ρ δ : ℝ} (hc : c ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) :
    (-(2 * ρ) * ρ * (c ^ 2 - s ^ 2) +
      (2 * (δ + 2 * s * c) +
        (2 * (δ + 2 * s * c) * (c ^ 2 - s ^ 2) + 4 * (s / c) / c ^ 2)) * (2 * s * c)) *
      (c ^ 2 - s ^ 2) -
      (2 * (δ + 2 * s * c) * (c ^ 2 - s ^ 2) + 4 * (s / c) / c ^ 2) *
        (2 * s * c * (c ^ 2 - s ^ 2) + 2 * s * c + (δ + 2 * s * c) * (c ^ 2 - s ^ 2) * c ^ 4) =
    -(2 * (ρ * (c ^ 2 - s ^ 2)) ^ 2 +
      ((δ + 2 * s * c) * (c ^ 2 - s ^ 2) * c ^ 2) ^ 2 +
      4 * (s / c) ^ 2 +
      ((δ + 2 * s * c) * (c ^ 2 - s ^ 2) * c ^ 2 + 2 * (s / c)) ^ 2) := by
  have hc2 : c ^ 2 - s ^ 2 + 1 = 2 * c ^ 2 := by linarith
  have hsum : c ^ 2 + s ^ 2 = 1 := by linarith
  set z : ℝ := δ + 2 * s * c
  set B : ℝ := z * (c ^ 2 - s ^ 2) * c ^ 2
  set C : ℝ := s / c
  have h1 : 2 * z + (2 * z * (c ^ 2 - s ^ 2) + 4 * C / c ^ 2) = 4 * z * c ^ 2 + 4 * C / c ^ 2 := by
    calc 2 * z + (2 * z * (c ^ 2 - s ^ 2) + 4 * C / c ^ 2)
        = 2 * z * (c ^ 2 - s ^ 2 + 1) + 4 * C / c ^ 2 := by ring
      _ = 2 * z * (2 * c ^ 2) + 4 * C / c ^ 2 := by rw [hc2]
      _ = 4 * z * c ^ 2 + 4 * C / c ^ 2 := by ring
  have h2 : 2 * s * c * (c ^ 2 - s ^ 2) + 2 * s * c + z * (c ^ 2 - s ^ 2) * c ^ 4 =
      4 * s * c ^ 3 + z * (c ^ 2 - s ^ 2) * c ^ 4 := by
    calc 2 * s * c * (c ^ 2 - s ^ 2) + 2 * s * c + z * (c ^ 2 - s ^ 2) * c ^ 4
        = 2 * s * c * (c ^ 2 - s ^ 2 + 1) + z * (c ^ 2 - s ^ 2) * c ^ 4 := by ring
      _ = 2 * s * c * (2 * c ^ 2) + z * (c ^ 2 - s ^ 2) * c ^ 4 := by rw [hc2]
      _ = 4 * s * c ^ 3 + z * (c ^ 2 - s ^ 2) * c ^ 4 := by ring
  rw [h1, h2]
  have h3 : (4 * z * c ^ 2 + 4 * C / c ^ 2) * (2 * s * c) * (c ^ 2 - s ^ 2) -
      (2 * z * (c ^ 2 - s ^ 2) + 4 * C / c ^ 2) *
        (4 * s * c ^ 3 + z * (c ^ 2 - s ^ 2) * c ^ 4) =
      8 * C ^ 2 * (c ^ 2 - s ^ 2) - 16 * s ^ 2 - 2 * B ^ 2 - 4 * B * C := by
    dsimp [B, C]
    field_simp [hc]
    ring
  have h4 : 8 * C ^ 2 * (c ^ 2 - s ^ 2) - 16 * s ^ 2 = -8 * C ^ 2 := by
    calc 8 * C ^ 2 * (c ^ 2 - s ^ 2) - 16 * s ^ 2
        = -8 * C ^ 2 * (c ^ 2 + s ^ 2) := by dsimp [C]; field_simp [hc]; ring
      _ = -8 * C ^ 2 * 1 := by rw [hsum]
      _ = -8 * C ^ 2 := by ring
  calc (-(2 * ρ) * ρ * (c ^ 2 - s ^ 2) +
        (4 * z * c ^ 2 + 4 * C / c ^ 2) * (2 * s * c)) * (c ^ 2 - s ^ 2) -
        (2 * z * (c ^ 2 - s ^ 2) + 4 * C / c ^ 2) *
          (4 * s * c ^ 3 + z * (c ^ 2 - s ^ 2) * c ^ 4)
      = -2 * (ρ * (c ^ 2 - s ^ 2)) ^ 2 +
          ((4 * z * c ^ 2 + 4 * C / c ^ 2) * (2 * s * c) * (c ^ 2 - s ^ 2) -
            (2 * z * (c ^ 2 - s ^ 2) + 4 * C / c ^ 2) *
              (4 * s * c ^ 3 + z * (c ^ 2 - s ^ 2) * c ^ 4)) := by ring
    _ = -2 * (ρ * (c ^ 2 - s ^ 2)) ^ 2 +
          (8 * C ^ 2 * (c ^ 2 - s ^ 2) - 16 * s ^ 2 - 2 * B ^ 2 - 4 * B * C) := by rw [h3]
    _ = -2 * (ρ * (c ^ 2 - s ^ 2)) ^ 2 + (-8 * C ^ 2 - 2 * B ^ 2 - 4 * B * C) := by rw [h4]
    _ = -(2 * (ρ * (c ^ 2 - s ^ 2)) ^ 2 + B ^ 2 + 4 * C ^ 2 + (B + 2 * C) ^ 2) := by ring

/-- Non-vacuity witness for `IsStrictCLF` on `sigmaSpace1` with metric `metricS1`, given by the
forwarding CLF `V(ρ, δ, γ) = ρ² + (δ + sin γ)² + 4 tan²(γ / 2)`. -/
theorem exists_isStrictCLF_sigmaSpace1 :
    ∃ V : (ℝ × ℝ × ℝ) → ℝ, IsStrictCLF V sigmaSpace1 metricS1 := by
  refine ⟨forwardingCLFWitness, IsStrictCLF.of_components
    (Vρ := forwardingCLFWitnessRho) (Vδ := forwardingCLFWitnessDelta)
    (Vγ := forwardingCLFWitnessGamma) ?_ ?_ ?_
    (fun _ hp ↦ hasFDerivAt_forwardingCLFWitness hp)
    ((ODE.isClassK_pow two_ne_zero).const_mul (by norm_num))
    ((ODE.isClassK_pow two_ne_zero).const_mul zero_lt_two)
    (fun _ hp ↦ forwardingCLFWitness_bounds hp)
    (fun p hp hne ↦ ?_)⟩
  · exact ((continuous_const : Continuous fun _ : ℝ × ℝ × ℝ ↦ (2 : ℝ)).mul
      (continuous_fst : Continuous fun q : ℝ × ℝ × ℝ ↦ q.1)).continuousOn
  · have hδ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := continuous_fst.comp continuous_snd
    have hγ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := continuous_snd.comp continuous_snd
    exact ((continuous_const : Continuous fun _ : ℝ × ℝ × ℝ ↦ (2 : ℝ)).mul
      (hδ_cont.add (Real.continuous_sin.comp hγ_cont))).continuousOn
  · have hcos_ne : ∀ q ∈ sigmaSpace1, Real.cos (q.2.2 / 2) ≠ 0 :=
      fun _ hq ↦ cos_half_ne_zero_of_mem_sigmaSpace1 hq
    have hδ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := continuous_fst.comp continuous_snd
    have hγ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := continuous_snd.comp continuous_snd
    have hhalf_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.2 / 2) := hγ_cont.div_const 2
    have htan_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Real.tan (q.2.2 / 2)) sigmaSpace1 := by
      have hdiv : ContinuousOn
          (fun q : ℝ × ℝ × ℝ ↦ Real.sin (q.2.2 / 2) / Real.cos (q.2.2 / 2)) sigmaSpace1 :=
        (Real.continuous_sin.comp hhalf_cont).continuousOn.div
          (Real.continuous_cos.comp hhalf_cont).continuousOn hcos_ne
      exact hdiv.congr fun q _ ↦ Real.tan_eq_sin_div_cos (q.2.2 / 2)
    have hcos_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Real.cos (q.2.2 / 2) ^ 2) sigmaSpace1 :=
      ((Real.continuous_cos.comp hhalf_cont).pow 2).continuousOn
    refine ContinuousOn.add ?_ ((continuousOn_const.mul htan_cont).div hcos_cont
      fun q hq ↦ pow_ne_zero 2 (hcos_ne q hq))
    exact ((continuousOn_const.mul (hδ_cont.continuousOn.add
      (Real.continuous_sin.comp hγ_cont).continuousOn)).mul
      (Real.continuous_cos.comp hγ_cont).continuousOn)
  · rcases p with ⟨ρ, δ, γ⟩
    have hρ : 0 ≤ ρ := hp.1
    have hlt_lo : -(Real.pi / 2) < γ / 2 := by linarith [(abs_lt.mp hp.2).1]
    have hlt_hi : γ / 2 < Real.pi / 2 := by linarith [(abs_lt.mp hp.2).2]
    set s : ℝ := Real.sin (γ / 2)
    set c : ℝ := Real.cos (γ / 2)
    have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨hlt_lo, hlt_hi⟩
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (γ / 2)
    have hsinγ : Real.sin γ = 2 * s * c := by
      rw [show γ = 2 * (γ / 2) by ring, Real.sin_two_mul]
    have hcosγ : Real.cos γ = c ^ 2 - s ^ 2 := by
      rw [show γ = 2 * (γ / 2) by ring, Real.cos_two_mul']
    have htanγ : Real.tan (γ / 2) = s / c := Real.tan_eq_sin_div_cos (γ / 2)
    let ζ : ℝ := δ + 2 * s * c
    let u₁ : ℝ := c ^ 2 - s ^ 2
    let u₂ : ℝ := 2 * s * c * (c ^ 2 - s ^ 2) + 2 * s * c + ζ * (c ^ 2 - s ^ 2) * c ^ 4
    refine ⟨u₁, u₂, ?_⟩
    have hid : (-forwardingCLFWitnessRho (ρ, δ, γ) * ρ * Real.cos γ +
        (forwardingCLFWitnessDelta (ρ, δ, γ) + forwardingCLFWitnessGamma (ρ, δ, γ)) *
          Real.sin γ) * u₁ - forwardingCLFWitnessGamma (ρ, δ, γ) * u₂ =
        -(2 * (ρ * (c ^ 2 - s ^ 2)) ^ 2 +
          (ζ * (c ^ 2 - s ^ 2) * c ^ 2) ^ 2 +
          4 * (s / c) ^ 2 +
          (ζ * (c ^ 2 - s ^ 2) * c ^ 2 + 2 * (s / c)) ^ 2) := by
      simp only [forwardingCLFWitnessRho, forwardingCLFWitnessDelta, forwardingCLFWitnessGamma,
        hsinγ, hcosγ, htanγ, ζ, u₁, u₂]
      rw [← show c = Real.cos (γ / 2) from rfl]
      exact forwarding_clf_algebra hc_ne hsc
    rw [hid]
    have hnonneg : 0 ≤ 2 * (ρ * (c ^ 2 - s ^ 2)) ^ 2 +
        (ζ * (c ^ 2 - s ^ 2) * c ^ 2) ^ 2 + 4 * (s / c) ^ 2 +
        (ζ * (c ^ 2 - s ^ 2) * c ^ 2 + 2 * (s / c)) ^ 2 := by positivity
    refine lt_of_le_of_ne (neg_nonpos.mpr hnonneg) fun heq ↦ hne ?_
    have hsum0 : 2 * (ρ * (c ^ 2 - s ^ 2)) ^ 2 +
        (ζ * (c ^ 2 - s ^ 2) * c ^ 2) ^ 2 + 4 * (s / c) ^ 2 +
        (ζ * (c ^ 2 - s ^ 2) * c ^ 2 + 2 * (s / c)) ^ 2 = 0 := by linarith
    obtain ⟨hA0, hB0, hC0⟩ := sum_four_sq_eq_zero hsum0
    have hs0 : s = 0 := (div_eq_zero_iff.mp hC0).resolve_right hc_ne
    have hγ0 : γ = 0 := by
      have hsin_half0 : Real.sin (γ / 2) = 0 := hs0
      have hmem1 : γ / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hlt_lo.le, hlt_hi.le⟩
      have hmem2 : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hdiv0 := Real.strictMonoOn_sin.injOn hmem1 hmem2 (hsin_half0.trans Real.sin_zero.symm)
      linarith
    have hc1 : c = 1 := by simp [c, hγ0]
    have hδ0 : δ = 0 := by
      rw [hs0, hc1] at hB0
      simpa [ζ, hs0, hc1] using hB0
    have hρ0 : ρ = 0 := by
      rw [hs0, hc1] at hA0
      simpa using hA0
    exact Prod.ext hρ0 (Prod.ext hδ0 hγ0)

end Witnesses

end Papers.arxiv_2509_25579
