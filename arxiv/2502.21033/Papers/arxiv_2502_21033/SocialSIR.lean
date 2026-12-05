module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Awais, Abu Safyan Ali, Giacomo
   Dimarco, Federica Ferrarese, Lorenzo Pareschi, "A data augmentation strategy for deep neural
   networks with application to epidemic modelling", arXiv:2502.21033v2,
   https://arxiv.org/abs/2502.21033v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compartmental SIR, Saturated Incidence, and Social-SIR Dynamics

This module formalizes the mechanistic epidemic models of Section 2 in `arXiv:2502.21033` under
standard Lean axioms: the classical deterministic Susceptible-Infected-Recovered (SIR) differential
equations, the social-SIR system with macroscopic incidence modulation, the cumulative-infection
incidence rate, and nonlinear saturated incidence functions including the Capasso-Serio and
Monod-Haldane specializations.

## Main declarations

- `Papers.arxiv_2502_21033.classicalSIRVec`, `Papers.arxiv_2502_21033.IsClassicalSIRSolution`:
  classical deterministic SIR vector field and solution predicate, with population conservation
  and population-normalization equivalences.
- `Papers.arxiv_2502_21033.IsSocialSIRSolution`,
  `Papers.arxiv_2502_21033.IsStateSocialSIRSolution`: social-SIR differential equations with
  trajectory-evaluated or state-functional incidence modulation, specialization to the classical
  normalized SIR dynamics, population conservation, exact integrating-factor formulas for `S` and
  `I`, positivity and normalized-simplex (`Papers.arxiv_2502_21033.InNormalizedSimplex`)
  invariance, monotonicity of `S` and `R`, epidemic threshold sign characterization, and Grönwall
  uniqueness on compact intervals.
- `Papers.arxiv_2502_21033.cumulativeIncidence`: cumulative-infection macroscopic incidence rate,
  its range bounds in `(0, 1]`, continuity, antitonicity, exact derivative, and the
  Dimarco-Perthame-Toscani-Zanella exact power-law first integral relating `S(t)` to cumulative
  infection and recovered fraction.
- `Papers.arxiv_2502_21033.saturatedIncidence`,
  `Papers.arxiv_2502_21033.saturatedInfectionForce`,
  `Papers.arxiv_2502_21033.capassoSerioIncidence`,
  `Papers.arxiv_2502_21033.monodHaldaneIncidence`: nonlinear saturated incidence family, exact
  specializations at `(m, k) = (1, 1)` and `(1, 2)`, sharp monotonicity, asymptotics, global
  maximum of the Monod-Haldane rate, boundedness criterion `m ≤ k` on `[0, ∞)`, and concrete
  smooth solution and benchmark parameter witnesses.

## Source correspondence

- Source file: `draft_arxiv_SIRNN.tex` (`arXiv:2502.21033v2`), Section 2 (lines 86–125).
- Classical SIR ODE: Eq. (2.1).
- Social-SIR ODE with macroscopic incidence rate: Eq. (2.2).
- Cumulative-infection macroscopic incidence rate: Eq. (2.3).
- Nonlinear saturated incidence rates: Eqs. (2.4)–(2.6).
-/

@[expose] public section

namespace Papers.arxiv_2502_21033

/-! ### Helper calculus lemmas on compact intervals -/

private theorem eq_const_on_Icc_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt f 0 (Set.Icc t₀ t₁) t) :
    ∀ t ∈ Set.Icc t₀ t₁, f t = f t₀ := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hlt
  · rfl
  · have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc_right ht.2
    have hcont : ContinuousOn f (Set.Icc t₀ t) :=
      fun s hs => ((hf s (hsub hs)).mono hsub).continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo t₀ t, HasDerivAt f 0 s := fun s hs =>
      (hf s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hderiv
    have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub_zero : f t - f t₀ = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    exact sub_eq_zero.mp hsub_zero

private theorem hasDerivWithinAt_integral_Icc {g : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hg : ContinuousOn g (Set.Icc t₀ t₁)) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    HasDerivWithinAt (fun u => ∫ s in t₀..u, g s) (g t) (Set.Icc t₀ t₁) t := by
  let _ : Fact (t ∈ Set.Icc t₀ t₁) := ⟨ht⟩
  have hsub : Set.uIcc t₀ t ⊆ Set.Icc t₀ t₁ := by
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc_right ht.2
  have hint : IntervalIntegrable g MeasureTheory.volume t₀ t :=
    (hg.mono hsub).intervalIntegrable
  have hmeas :=
    hg.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume) measurableSet_Icc t
  exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hg t ht)

/-! ### Classical deterministic SIR dynamics -/

/-- Right-hand side vector field `(-β s i / N, β s i / N - γ i, γ i)` of the classical
deterministic SIR compartmental differential equations for transmission rate `β`, recovery rate
`γ`, and total population `N`. -/
noncomputable def classicalSIRVec (β γ N s i : ℝ) : ℝ × ℝ × ℝ :=
  (-β * (s * i / N), β * (s * i / N) - γ * i, γ * i)

theorem classicalSIRVec_def (β γ N s i : ℝ) :
    classicalSIRVec β γ N s i = (-β * (s * i / N), β * (s * i / N) - γ * i, γ * i) :=
  rfl

@[simp, grind =]
theorem classicalSIRVec_fst (β γ N s i : ℝ) :
    (classicalSIRVec β γ N s i).1 = -β * (s * i / N) :=
  rfl

@[simp, grind =]
theorem classicalSIRVec_snd_fst (β γ N s i : ℝ) :
    (classicalSIRVec β γ N s i).2.1 = β * (s * i / N) - γ * i :=
  rfl

@[simp, grind =]
theorem classicalSIRVec_snd_snd (β γ N s i : ℝ) :
    (classicalSIRVec β γ N s i).2.2 = γ * i :=
  rfl

/-- Component sum of `classicalSIRVec` vanishes identically, reflecting local conservation of total
population across the three compartments. -/
@[grind =]
theorem classicalSIRVec_sum_eq_zero (β γ N s i : ℝ) :
    (classicalSIRVec β γ N s i).1 + (classicalSIRVec β γ N s i).2.1 +
      (classicalSIRVec β γ N s i).2.2 = 0 := by
  simp only [classicalSIRVec]
  ring

/-- Predicate asserting that `(S, I, R)` solves the classical deterministic SIR differential
equations with transmission rate `β`, recovery rate `γ`, and population scale `N` within a time
domain `Ω`. -/
def IsClassicalSIRSolution (β γ N : ℝ) (S I R : ℝ → ℝ) (Ω : Set ℝ) : Prop :=
  ∀ t ∈ Ω,
    HasDerivWithinAt S (-β * (S t * I t / N)) Ω t ∧
    HasDerivWithinAt I (β * (S t * I t / N) - γ * I t) Ω t ∧
    HasDerivWithinAt R (γ * I t) Ω t

theorem isClassicalSIRSolution_def (β γ N : ℝ) (S I R : ℝ → ℝ) (Ω : Set ℝ) :
    IsClassicalSIRSolution β γ N S I R Ω =
      ∀ t ∈ Ω,
        HasDerivWithinAt S (-β * (S t * I t / N)) Ω t ∧
        HasDerivWithinAt I (β * (S t * I t / N) - γ * I t) Ω t ∧
        HasDerivWithinAt R (γ * I t) Ω t :=
  rfl

@[simp, grind =]
theorem isClassicalSIRSolution_iff {β γ N : ℝ} {S I R : ℝ → ℝ} {Ω : Set ℝ} :
    IsClassicalSIRSolution β γ N S I R Ω ↔
      ∀ t ∈ Ω,
        HasDerivWithinAt S (-β * (S t * I t / N)) Ω t ∧
        HasDerivWithinAt I (β * (S t * I t / N) - γ * I t) Ω t ∧
        HasDerivWithinAt R (γ * I t) Ω t :=
  Iff.rfl

/-- Restricting the time domain preserves `IsClassicalSIRSolution`. -/
theorem IsClassicalSIRSolution.mono {β γ N : ℝ} {S I R : ℝ → ℝ} {Ω₁ Ω₂ : Set ℝ}
    (h : IsClassicalSIRSolution β γ N S I R Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsClassicalSIRSolution β γ N S I R Ω₁ := fun t ht =>
  let ⟨hS, hI, hR⟩ := h t (hsub ht)
  ⟨hS.mono hsub, hI.mono hsub, hR.mono hsub⟩

/-- Two-sided `HasDerivAt` witnesses at every point of `Ω` yield `IsClassicalSIRSolution` on `Ω`. -/
theorem isClassicalSIRSolution_of_hasDerivAt {β γ N : ℝ} {S I R : ℝ → ℝ} {Ω : Set ℝ}
    (h : ∀ t ∈ Ω,
      HasDerivAt S (-β * (S t * I t / N)) t ∧
      HasDerivAt I (β * (S t * I t / N) - γ * I t) t ∧
      HasDerivAt R (γ * I t) t) :
    IsClassicalSIRSolution β γ N S I R Ω := fun t ht =>
  let ⟨hS, hI, hR⟩ := h t ht
  ⟨hS.hasDerivWithinAt, hI.hasDerivWithinAt, hR.hasDerivWithinAt⟩

/-- On an open time domain `Ω`, `IsClassicalSIRSolution` is equivalent to pointwise two-sided
differentiability with classical SIR derivatives. -/
theorem isClassicalSIRSolution_iff_hasDerivAt_of_isOpen {β γ N : ℝ} {S I R : ℝ → ℝ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) :
    IsClassicalSIRSolution β γ N S I R Ω ↔
      ∀ t ∈ Ω,
        HasDerivAt S (-β * (S t * I t / N)) t ∧
        HasDerivAt I (β * (S t * I t / N) - γ * I t) t ∧
        HasDerivAt R (γ * I t) t := by
  refine ⟨fun h t ht => ?_, isClassicalSIRSolution_of_hasDerivAt⟩
  obtain ⟨hS, hI, hR⟩ := h t ht
  have hmem : Ω ∈ nhds t := hΩ.mem_nhds ht
  exact ⟨hS.hasDerivAt hmem, hI.hasDerivAt hmem, hR.hasDerivAt hmem⟩

theorem IsClassicalSIRSolution.continuousOn_S {β γ N : ℝ} {S I R : ℝ → ℝ} {Ω : Set ℝ}
    (h : IsClassicalSIRSolution β γ N S I R Ω) : ContinuousOn S Ω :=
  fun t ht => (h t ht).1.continuousWithinAt

theorem IsClassicalSIRSolution.continuousOn_I {β γ N : ℝ} {S I R : ℝ → ℝ} {Ω : Set ℝ}
    (h : IsClassicalSIRSolution β γ N S I R Ω) : ContinuousOn I Ω :=
  fun t ht => (h t ht).2.1.continuousWithinAt

theorem IsClassicalSIRSolution.continuousOn_R {β γ N : ℝ} {S I R : ℝ → ℝ} {Ω : Set ℝ}
    (h : IsClassicalSIRSolution β γ N S I R Ω) : ContinuousOn R Ω :=
  fun t ht => (h t ht).2.2.continuousWithinAt

/-- Total population `S t + I t + R t` is conserved along any solution of the classical SIR ODE on
a compact interval `[t₀, t₁]`. -/
theorem IsClassicalSIRSolution.sum_eq_initial {β γ N : ℝ} {S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsClassicalSIRSolution β γ N S I R (Set.Icc t₀ t₁)) :
    ∀ t ∈ Set.Icc t₀ t₁, S t + I t + R t = S t₀ + I t₀ + R t₀ := by
  refine eq_const_on_Icc_of_hasDerivWithinAt_zero (f := fun t => S t + I t + R t) fun t ht => ?_
  obtain ⟨hS, hI, hR⟩ := h t ht
  convert (hS.add hI).add hR using 1
  ring

/-- If the initial compartments sum to `N`, then `S t + I t + R t = N` throughout `[t₀, t₁]`. -/
theorem IsClassicalSIRSolution.sum_eq_population {β γ N : ℝ} {S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsClassicalSIRSolution β γ N S I R (Set.Icc t₀ t₁))
    (hN : S t₀ + I t₀ + R t₀ = N) :
    ∀ t ∈ Set.Icc t₀ t₁, S t + I t + R t = N := fun t ht =>
  (h.sum_eq_initial t ht).trans hN

/-- Population conservation for classical SIR solutions on any convex time domain `Ω`. -/
theorem IsClassicalSIRSolution.sum_eq_on_convex {β γ N : ℝ} {S I R : ℝ → ℝ} {Ω : Set ℝ}
    (hΩ : Convex ℝ Ω) (h : IsClassicalSIRSolution β γ N S I R Ω)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ω) (ht : t ∈ Ω) :
    S t + I t + R t = S t₀ + I t₀ + R t₀ := by
  rcases le_total t₀ t with hle | hle
  · have hsub : Set.Icc t₀ t ⊆ Ω := hΩ.ordConnected.out ht₀ ht
    exact (h.mono hsub).sum_eq_initial t ⟨hle, le_rfl⟩
  · have hsub : Set.Icc t t₀ ⊆ Ω := hΩ.ordConnected.out ht ht₀
    exact ((h.mono hsub).sum_eq_initial t₀ ⟨hle, le_rfl⟩).symm

/-- Dividing `(S, I, R)` by a positive total population `N` transforms classical SIR solutions at
scale `N` into normalized classical SIR solutions at scale `1`. -/
theorem isClassicalSIRSolution_div_population_iff {β γ N : ℝ} (hN : 0 < N)
    {S I R : ℝ → ℝ} {Ω : Set ℝ} :
    IsClassicalSIRSolution β γ N S I R Ω ↔
      IsClassicalSIRSolution β γ 1 (fun t => S t / N) (fun t => I t / N) (fun t => R t / N) Ω := by
  have hN₀ : N ≠ 0 := hN.ne'
  constructor
  · intro h t ht
    obtain ⟨hS, hI, hR⟩ := h t ht
    refine ⟨?_, ?_, ?_⟩
    · convert hS.div_const N using 1
      field_simp
    · convert hI.div_const N using 1
      field_simp
    · convert hR.div_const N using 1
      field_simp
  · intro h t ht
    obtain ⟨hS, hI, hR⟩ := h t ht
    have hSN : (fun u => S u / N * N) = S := funext fun u => div_mul_cancel₀ (S u) hN₀
    have hIN : (fun u => I u / N * N) = I := funext fun u => div_mul_cancel₀ (I u) hN₀
    have hRN : (fun u => R u / N * N) = R := funext fun u => div_mul_cancel₀ (R u) hN₀
    refine ⟨?_, ?_, ?_⟩
    · rw [← hSN]
      convert hS.mul_const N using 1
      field_simp
    · rw [← hIN]
      convert hI.mul_const N using 1
      field_simp
    · rw [← hRN]
      convert hR.mul_const N using 1
      field_simp

/-- Absorbing the population scale `N` into the transmission coefficient `β / N` yields an
equivalent classical SIR differential equation with unit population scale. -/
theorem isClassicalSIRSolution_absorb_population_iff (β γ N : ℝ) (S I R : ℝ → ℝ) (Ω : Set ℝ) :
    IsClassicalSIRSolution β γ N S I R Ω ↔ IsClassicalSIRSolution (β / N) γ 1 S I R Ω := by
  have h1 : ∀ t, -β * (S t * I t / N) = -(β / N) * (S t * I t / 1) := fun t => by ring
  have h2 : ∀ t, β * (S t * I t / N) - γ * I t = (β / N) * (S t * I t / 1) - γ * I t :=
    fun t => by ring
  simp only [isClassicalSIRSolution_iff, h1, h2]

/-! ### Social-SIR dynamics with macroscopic incidence modulation -/

/-- Right-hand side vector field `(-β s i h, β s i h - γ i, γ i)` of the social-SIR equations at
susceptible fraction `s`, infected fraction `i`, and instantaneous macroscopic incidence factor
`h`. -/
noncomputable def socialSIRVec (β γ s i h : ℝ) : ℝ × ℝ × ℝ :=
  (-β * s * i * h, β * s * i * h - γ * i, γ * i)

theorem socialSIRVec_def (β γ s i h : ℝ) :
    socialSIRVec β γ s i h = (-β * s * i * h, β * s * i * h - γ * i, γ * i) :=
  rfl

@[simp, grind =]
theorem socialSIRVec_sum_eq_zero (β γ s i h : ℝ) :
    (socialSIRVec β γ s i h).1 + (socialSIRVec β γ s i h).2.1 + (socialSIRVec β γ s i h).2.2 =
      0 := by
  simp only [socialSIRVec]
  ring

/-- Predicate asserting that `(S, I, R)` solves the social-SIR differential equations with baseline
transmission rate `β`, recovery rate `γ`, and time-evaluated macroscopic incidence modulation
`H : ℝ → ℝ` within `Ω`. -/
def IsSocialSIRSolution (β γ : ℝ) (H : ℝ → ℝ) (S I R : ℝ → ℝ) (Ω : Set ℝ) : Prop :=
  ∀ t ∈ Ω,
    HasDerivWithinAt S (-β * S t * I t * H t) Ω t ∧
    HasDerivWithinAt I (β * S t * I t * H t - γ * I t) Ω t ∧
    HasDerivWithinAt R (γ * I t) Ω t

theorem isSocialSIRSolution_def (β γ : ℝ) (H : ℝ → ℝ) (S I R : ℝ → ℝ) (Ω : Set ℝ) :
    IsSocialSIRSolution β γ H S I R Ω =
      ∀ t ∈ Ω,
        HasDerivWithinAt S (-β * S t * I t * H t) Ω t ∧
        HasDerivWithinAt I (β * S t * I t * H t - γ * I t) Ω t ∧
        HasDerivWithinAt R (γ * I t) Ω t :=
  rfl

@[simp, grind =]
theorem isSocialSIRSolution_iff {β γ : ℝ} {H S I R : ℝ → ℝ} {Ω : Set ℝ} :
    IsSocialSIRSolution β γ H S I R Ω ↔
      ∀ t ∈ Ω,
        HasDerivWithinAt S (-β * S t * I t * H t) Ω t ∧
        HasDerivWithinAt I (β * S t * I t * H t - γ * I t) Ω t ∧
        HasDerivWithinAt R (γ * I t) Ω t :=
  Iff.rfl

/-- State-dependent social-SIR solution predicate where the macroscopic incidence functional
`H : ℝ → (ℝ → ℝ) → ℝ` may depend both on time `t` and on the infected trajectory `I` (capturing
both instantaneous laws `H(t, I(t))` and history-integral laws involving `∫₀ᵗ I(s) ds`). -/
def IsStateSocialSIRSolution (β γ : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ) (S I R : ℝ → ℝ)
    (Ω : Set ℝ) : Prop :=
  IsSocialSIRSolution β γ (fun t => H t I) S I R Ω

theorem isStateSocialSIRSolution_def (β γ : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ) (S I R : ℝ → ℝ)
    (Ω : Set ℝ) :
    IsStateSocialSIRSolution β γ H S I R Ω = IsSocialSIRSolution β γ (fun t => H t I) S I R Ω :=
  rfl

@[simp, grind =]
theorem isStateSocialSIRSolution_iff {β γ : ℝ} {H : ℝ → (ℝ → ℝ) → ℝ} {S I R : ℝ → ℝ}
    {Ω : Set ℝ} :
    IsStateSocialSIRSolution β γ H S I R Ω ↔ IsSocialSIRSolution β γ (fun t => H t I) S I R Ω :=
  Iff.rfl

/-- Restricting the time domain preserves `IsSocialSIRSolution`. -/
theorem IsSocialSIRSolution.mono {β γ : ℝ} {H S I R : ℝ → ℝ} {Ω₁ Ω₂ : Set ℝ}
    (h : IsSocialSIRSolution β γ H S I R Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsSocialSIRSolution β γ H S I R Ω₁ := fun t ht =>
  let ⟨hS, hI, hR⟩ := h t (hsub ht)
  ⟨hS.mono hsub, hI.mono hsub, hR.mono hsub⟩

/-- Two-sided `HasDerivAt` witnesses at every point of `Ω` yield `IsSocialSIRSolution` on `Ω`. -/
theorem isSocialSIRSolution_of_hasDerivAt {β γ : ℝ} {H S I R : ℝ → ℝ} {Ω : Set ℝ}
    (h : ∀ t ∈ Ω,
      HasDerivAt S (-β * S t * I t * H t) t ∧
      HasDerivAt I (β * S t * I t * H t - γ * I t) t ∧
      HasDerivAt R (γ * I t) t) :
    IsSocialSIRSolution β γ H S I R Ω := fun t ht =>
  let ⟨hS, hI, hR⟩ := h t ht
  ⟨hS.hasDerivWithinAt, hI.hasDerivWithinAt, hR.hasDerivWithinAt⟩

theorem IsSocialSIRSolution.continuousOn_S {β γ : ℝ} {H S I R : ℝ → ℝ} {Ω : Set ℝ}
    (h : IsSocialSIRSolution β γ H S I R Ω) : ContinuousOn S Ω :=
  fun t ht => (h t ht).1.continuousWithinAt

theorem IsSocialSIRSolution.continuousOn_I {β γ : ℝ} {H S I R : ℝ → ℝ} {Ω : Set ℝ}
    (h : IsSocialSIRSolution β γ H S I R Ω) : ContinuousOn I Ω :=
  fun t ht => (h t ht).2.1.continuousWithinAt

theorem IsSocialSIRSolution.continuousOn_R {β γ : ℝ} {H S I R : ℝ → ℝ} {Ω : Set ℝ}
    (h : IsSocialSIRSolution β γ H S I R Ω) : ContinuousOn R Ω :=
  fun t ht => (h t ht).2.2.continuousWithinAt

/-- Setting `H ≡ 1` reduces the social-SIR ODE to the normalized classical SIR ODE (`N = 1`), as
used in the pre-lockdown calibration phase. -/
@[grind =]
theorem isSocialSIRSolution_const_one_iff (β γ : ℝ) (S I R : ℝ → ℝ) (Ω : Set ℝ) :
    IsSocialSIRSolution β γ (fun _ => 1) S I R Ω ↔ IsClassicalSIRSolution β γ 1 S I R Ω := by
  have h1 : ∀ t, -β * S t * I t * 1 = -β * (S t * I t / 1) := fun t => by ring
  have h2 : ∀ t, β * S t * I t * 1 - γ * I t = β * (S t * I t / 1) - γ * I t := fun t => by ring
  simp only [isSocialSIRSolution_iff, isClassicalSIRSolution_iff, h1, h2]

/-- Total population `S t + I t + R t` is conserved along any solution of the social-SIR ODE on
`[t₀, t₁]` for arbitrary incidence modulation `H`. -/
theorem IsSocialSIRSolution.sum_eq_initial {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁)) :
    ∀ t ∈ Set.Icc t₀ t₁, S t + I t + R t = S t₀ + I t₀ + R t₀ := by
  refine eq_const_on_Icc_of_hasDerivWithinAt_zero (f := fun t => S t + I t + R t) fun t ht => ?_
  obtain ⟨hS, hI, hR⟩ := h t ht
  convert (hS.add hI).add hR using 1
  ring

/-- Population conservation for social-SIR solutions on any convex time domain `Ω`. -/
theorem IsSocialSIRSolution.sum_eq_on_convex {β γ : ℝ} {H S I R : ℝ → ℝ} {Ω : Set ℝ}
    (hΩ : Convex ℝ Ω) (h : IsSocialSIRSolution β γ H S I R Ω)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ω) (ht : t ∈ Ω) :
    S t + I t + R t = S t₀ + I t₀ + R t₀ := by
  rcases le_total t₀ t with hle | hle
  · have hsub : Set.Icc t₀ t ⊆ Ω := hΩ.ordConnected.out ht₀ ht
    exact (h.mono hsub).sum_eq_initial t ⟨hle, le_rfl⟩
  · have hsub : Set.Icc t t₀ ⊆ Ω := hΩ.ordConnected.out ht ht₀
    exact ((h.mono hsub).sum_eq_initial t₀ ⟨hle, le_rfl⟩).symm

/-- Exact integrating-factor representation for the susceptible trajectory `S`:
`S(t) = S(t₀) exp(-β ∫_{t₀}^t I(s) H(s) ds)` on `[t₀, t₁]`. -/
theorem IsSocialSIRSolution.S_eq_mul_exp {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁)) :
    ∀ t ∈ Set.Icc t₀ t₁, S t = S t₀ * Real.exp (-β * ∫ s in t₀..t, I s * H s) := by
  have hIH : ContinuousOn (fun s => I s * H s) (Set.Icc t₀ t₁) := h.continuousOn_I.mul hH
  have hconst : ∀ t ∈ Set.Icc t₀ t₁,
      S t * Real.exp (β * ∫ s in t₀..t, I s * H s) =
        S t₀ * Real.exp (β * ∫ s in t₀..t₀, I s * H s) := by
    refine eq_const_on_Icc_of_hasDerivWithinAt_zero
      (f := fun t => S t * Real.exp (β * ∫ s in t₀..t, I s * H s)) fun t ht => ?_
    have hInt := hasDerivWithinAt_integral_Icc hIH ht
    have hExp : HasDerivWithinAt (fun u => Real.exp (β * ∫ s in t₀..u, I s * H s))
        (Real.exp (β * ∫ s in t₀..t, I s * H s) * (β * (I t * H t))) (Set.Icc t₀ t₁) t :=
      (hInt.const_mul β).exp
    have hS := (h t ht).1
    convert hS.mul hExp using 1
    ring
  intro t ht
  have h1 := hconst t ht
  simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at h1
  calc
    S t = S t * Real.exp (β * ∫ s in t₀..t, I s * H s) *
        Real.exp (-(β * ∫ s in t₀..t, I s * H s)) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = S t₀ * Real.exp (-β * ∫ s in t₀..t, I s * H s) := by
      rw [h1, neg_mul]

/-- Exact integrating-factor representation for the infected trajectory `I`:
`I(t) = I(t₀) exp(∫_{t₀}^t (β S(s) H(s) - γ) ds)` on `[t₀, t₁]`. -/
theorem IsSocialSIRSolution.I_eq_mul_exp {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁)) :
    ∀ t ∈ Set.Icc t₀ t₁, I t = I t₀ * Real.exp (∫ s in t₀..t, (β * S s * H s - γ)) := by
  have hSH : ContinuousOn (fun s => β * S s * H s - γ) (Set.Icc t₀ t₁) :=
    ((continuousOn_const.mul h.continuousOn_S).mul hH).sub continuousOn_const
  have hconst : ∀ t ∈ Set.Icc t₀ t₁,
      I t * Real.exp (-(∫ s in t₀..t, (β * S s * H s - γ))) =
        I t₀ * Real.exp (-(∫ s in t₀..t₀, (β * S s * H s - γ))) := by
    refine eq_const_on_Icc_of_hasDerivWithinAt_zero
      (f := fun t => I t * Real.exp (-(∫ s in t₀..t, (β * S s * H s - γ)))) fun t ht => ?_
    have hInt := hasDerivWithinAt_integral_Icc hSH ht
    have hExp : HasDerivWithinAt (fun u => Real.exp (-(∫ s in t₀..u, (β * S s * H s - γ))))
        (Real.exp (-(∫ s in t₀..t, (β * S s * H s - γ))) * (-(β * S t * H t - γ)))
        (Set.Icc t₀ t₁) t :=
      hInt.neg.exp
    have hI := (h t ht).2.1
    convert hI.mul hExp using 1
    ring
  intro t ht
  have h1 := hconst t ht
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at h1
  calc
    I t = I t * Real.exp (-(∫ s in t₀..t, (β * S s * H s - γ))) *
        Real.exp (∫ s in t₀..t, (β * S s * H s - γ)) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = I t₀ * Real.exp (∫ s in t₀..t, (β * S s * H s - γ)) := by
      rw [h1]

/-- Exact integral representation for the recovered trajectory `R`:
`R(t) = R(t₀) + γ ∫_{t₀}^t I(s) ds` on `[t₀, t₁]`. -/
theorem IsSocialSIRSolution.R_eq_add_mul_integral {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁)) :
    ∀ t ∈ Set.Icc t₀ t₁, R t = R t₀ + γ * ∫ s in t₀..t, I s := by
  have hIcont : ContinuousOn I (Set.Icc t₀ t₁) := h.continuousOn_I
  have hconst : ∀ t ∈ Set.Icc t₀ t₁,
      R t - γ * (∫ s in t₀..t, I s) = R t₀ - γ * (∫ s in t₀..t₀, I s) := by
    refine eq_const_on_Icc_of_hasDerivWithinAt_zero
      (f := fun t => R t - γ * ∫ s in t₀..t, I s) fun t ht => ?_
    have hInt := (hasDerivWithinAt_integral_Icc hIcont ht).const_mul γ
    have hR := (h t ht).2.2
    convert hR.sub hInt using 1
    ring
  intro t ht
  have h1 := hconst t ht
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at h1
  linarith

/-- Strict positivity of `S` is preserved forward in time along any social-SIR solution with
continuous modulation `H`. -/
theorem IsSocialSIRSolution.S_pos {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁)) (hS₀ : 0 < S t₀) :
    ∀ t ∈ Set.Icc t₀ t₁, 0 < S t := fun t ht => by
  rw [h.S_eq_mul_exp hH t ht]
  exact mul_pos hS₀ (Real.exp_pos _)

/-- Strict positivity of `I` is preserved forward in time along any social-SIR solution with
continuous modulation `H`. -/
theorem IsSocialSIRSolution.I_pos {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁)) (hI₀ : 0 < I t₀) :
    ∀ t ∈ Set.Icc t₀ t₁, 0 < I t := fun t ht => by
  rw [h.I_eq_mul_exp hH t ht]
  exact mul_pos hI₀ (Real.exp_pos _)

/-- Non-negativity of `S` is preserved forward in time along any social-SIR solution with
continuous modulation `H`. -/
theorem IsSocialSIRSolution.S_nonneg {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁)) (hS₀ : 0 ≤ S t₀) :
    ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ S t := fun t ht => by
  rw [h.S_eq_mul_exp hH t ht]
  exact mul_nonneg hS₀ (Real.exp_pos _).le

/-- Non-negativity of `I` is preserved forward in time along any social-SIR solution with
continuous modulation `H`. -/
theorem IsSocialSIRSolution.I_nonneg {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁)) (hI₀ : 0 ≤ I t₀) :
    ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ I t := fun t ht => by
  rw [h.I_eq_mul_exp hH t ht]
  exact mul_nonneg hI₀ (Real.exp_pos _).le

/-- Non-negativity of `R` is preserved forward in time when `0 ≤ γ`, `0 ≤ I(t₀)`, and
`0 ≤ R(t₀)`. -/
theorem IsSocialSIRSolution.R_nonneg {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hγ : 0 ≤ γ) (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁))
    (hI₀ : 0 ≤ I t₀) (hR₀ : 0 ≤ R t₀) :
    ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ R t := by
  intro t ht
  rw [h.R_eq_add_mul_integral t ht]
  have hInt : 0 ≤ ∫ s in t₀..t, I s := by
    refine intervalIntegral.integral_nonneg ht.1 fun s hs => ?_
    exact h.I_nonneg hH hI₀ s ⟨hs.1, hs.2.trans ht.2⟩
  exact add_nonneg hR₀ (mul_nonneg hγ hInt)

/-- Under non-negative epidemiological rates (`0 ≤ β`, `0 ≤ H`) and non-negative initial conditions
`0 ≤ S(t₀)`, `0 ≤ I(t₀)`, the susceptible compartment `S` is antitone (non-increasing) on
`[t₀, t₁]`. -/
theorem IsSocialSIRSolution.antitoneOn_S {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hβ : 0 ≤ β) (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (hH_nonneg : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ H t)
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁))
    (hS₀ : 0 ≤ S t₀) (hI₀ : 0 ≤ I t₀) :
    AntitoneOn S (Set.Icc t₀ t₁) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -β * S t * I t * H t)
    (convex_Icc t₀ t₁) h.continuousOn_S ?_ ?_
  · intro t ht
    have htIcc : t ∈ Set.Icc t₀ t₁ := interior_subset ht
    exact (h t htIcc).1.mono interior_subset
  · intro t ht
    have htIcc : t ∈ Set.Icc t₀ t₁ := interior_subset ht
    have hSt : 0 ≤ S t := h.S_nonneg hH hS₀ t htIcc
    have hIt : 0 ≤ I t := h.I_nonneg hH hI₀ t htIcc
    have hHt : 0 ≤ H t := hH_nonneg t htIcc
    have hprod : 0 ≤ β * S t * I t * H t :=
      mul_nonneg (mul_nonneg (mul_nonneg hβ hSt) hIt) hHt
    linarith

/-- Under `0 ≤ γ` and `0 ≤ I(t₀)` with continuous modulation `H`, the recovered compartment `R` is
monotone (non-decreasing) on `[t₀, t₁]`. -/
theorem IsSocialSIRSolution.monotoneOn_R {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hγ : 0 ≤ γ) (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁)) (hI₀ : 0 ≤ I t₀) :
    MonotoneOn R (Set.Icc t₀ t₁) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => γ * I t)
    (convex_Icc t₀ t₁) h.continuousOn_R ?_ ?_
  · intro t ht
    have htIcc : t ∈ Set.Icc t₀ t₁ := interior_subset ht
    exact (h t htIcc).2.2.mono interior_subset
  · intro t ht
    have htIcc : t ∈ Set.Icc t₀ t₁ := interior_subset ht
    exact mul_nonneg hγ (h.I_nonneg hH hI₀ t htIcc)

/-- Membership of `(s, i, r)` in the normalized two-dimensional probability simplex
`{(s, i, r) ∈ ℝ³ | 0 ≤ s, 0 ≤ i, 0 ≤ r, s + i + r = 1}` representing population fractions. -/
def InNormalizedSimplex (s i r : ℝ) : Prop :=
  0 ≤ s ∧ 0 ≤ i ∧ 0 ≤ r ∧ s + i + r = 1

theorem inNormalizedSimplex_def (s i r : ℝ) :
    InNormalizedSimplex s i r = (0 ≤ s ∧ 0 ≤ i ∧ 0 ≤ r ∧ s + i + r = 1) :=
  rfl

@[simp, grind =]
theorem inNormalizedSimplex_iff {s i r : ℝ} :
    InNormalizedSimplex s i r ↔ 0 ≤ s ∧ 0 ≤ i ∧ 0 ≤ r ∧ s + i + r = 1 :=
  Iff.rfl

theorem InNormalizedSimplex.s_le_one {s i r : ℝ} (h : InNormalizedSimplex s i r) : s ≤ 1 := by
  rcases h with ⟨-, hi, hr, hsum⟩
  linarith

theorem InNormalizedSimplex.i_le_one {s i r : ℝ} (h : InNormalizedSimplex s i r) : i ≤ 1 := by
  rcases h with ⟨hs, -, hr, hsum⟩
  linarith

theorem InNormalizedSimplex.r_le_one {s i r : ℝ} (h : InNormalizedSimplex s i r) : r ≤ 1 := by
  rcases h with ⟨hs, hi, -, hsum⟩
  linarith

/-- Forward invariance of the normalized compartment simplex `InNormalizedSimplex` along any
social-SIR solution with `0 ≤ γ` and continuous modulation `H`. -/
theorem IsSocialSIRSolution.inNormalizedSimplex {β γ : ℝ} {H S I R : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hγ : 0 ≤ γ) (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc t₀ t₁))
    (h₀ : InNormalizedSimplex (S t₀) (I t₀) (R t₀)) :
    ∀ t ∈ Set.Icc t₀ t₁, InNormalizedSimplex (S t) (I t) (R t) := by
  rcases h₀ with ⟨hS₀, hI₀, hR₀, hsum₀⟩
  intro t ht
  exact ⟨h.S_nonneg hH hS₀ t ht, h.I_nonneg hH hI₀ t ht,
    h.R_nonneg hγ hH hI₀ hR₀ t ht, (h.sum_eq_initial t ht).trans hsum₀⟩

/-- Instantaneous epidemic growth threshold: when `0 < I(t)`, the infected derivative
`β S(t) I(t) H(t) - γ I(t)` is strictly positive if and only if `γ < β S(t) H(t)`. -/
theorem infected_deriv_pos_iff {β γ s i h : ℝ} (hi : 0 < i) :
    0 < β * s * i * h - γ * i ↔ γ < β * s * h := by
  have hfac : β * s * i * h - γ * i = (β * s * h - γ) * i := by ring
  rw [hfac, mul_pos_iff_of_pos_right hi, sub_pos]

/-- Normalized effective reproduction threshold: when `0 < i` and `0 < γ`, the infected derivative
is strictly positive if and only if the effective reproduction ratio `(β / γ) s h` exceeds `1`. -/
theorem infected_deriv_pos_iff_reproduction_gt_one {β γ s i h : ℝ} (hi : 0 < i) (hγ : 0 < γ) :
    0 < β * s * i * h - γ * i ↔ 1 < (β / γ) * s * h := by
  rw [infected_deriv_pos_iff hi]
  constructor
  · intro hlt
    have hdiv : 1 < (β * s * h) / γ := (one_lt_div hγ).mpr hlt
    convert hdiv using 1
    ring
  · intro hlt
    have hdiv : 1 < (β * s * h) / γ := by
      convert hlt using 1
      ring
    exact (one_lt_div hγ).mp hdiv

/-- Uniqueness of solutions to the social-SIR differential equations on `[t₀, t₁]` for prescribed
continuous incidence modulation `H` and identical initial states at `t₀`, proved via Grönwall's
inequality on compact intervals. -/
theorem IsSocialSIRSolution.unique_on_Icc {β γ : ℝ} {H S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH : ContinuousOn H (Set.Icc t₀ t₁))
    (h₁ : IsSocialSIRSolution β γ H S₁ I₁ R₁ (Set.Icc t₀ t₁))
    (h₂ : IsSocialSIRSolution β γ H S₂ I₂ R₂ (Set.Icc t₀ t₁))
    (hS₀ : S₁ t₀ = S₂ t₀) (hI₀ : I₁ t₀ = I₂ t₀) (hR₀ : R₁ t₀ = R₂ t₀) :
    ∀ t ∈ Set.Icc t₀ t₁, S₁ t = S₂ t ∧ I₁ t = I₂ t ∧ R₁ t = R₂ t := by
  have hcpct : IsCompact (Set.Icc t₀ t₁) := isCompact_Icc
  obtain ⟨MH, hMH⟩ := hcpct.exists_bound_of_continuousOn hH
  obtain ⟨MS₁, hMS₁⟩ := hcpct.exists_bound_of_continuousOn h₁.continuousOn_S
  obtain ⟨MI₂, hMI₂⟩ := hcpct.exists_bound_of_continuousOn h₂.continuousOn_I
  let u : ℝ → ℝ × ℝ := fun t => (S₁ t - S₂ t, I₁ t - I₂ t)
  let u' : ℝ → ℝ × ℝ := fun t =>
    ((-β * S₁ t * I₁ t * H t) - (-β * S₂ t * I₂ t * H t),
     (β * S₁ t * I₁ t * H t - γ * I₁ t) - (β * S₂ t * I₂ t * H t - γ * I₂ t))
  let K : ℝ := |β| * (max MS₁ 0 + max MI₂ 0) * max MH 0 + |γ|
  have hu_cont : ContinuousOn u (Set.Icc t₀ t₁) :=
    (h₁.continuousOn_S.sub h₂.continuousOn_S).prodMk (h₁.continuousOn_I.sub h₂.continuousOn_I)
  have hu_deriv : ∀ t ∈ Set.Ico t₀ t₁, HasDerivWithinAt u (u' t) (Set.Ici t) t := by
    intro t ht
    have htIcc : t ∈ Set.Icc t₀ t₁ := ⟨ht.1, ht.2.le⟩
    have hdS : HasDerivWithinAt (fun s => S₁ s - S₂ s) (u' t).1 (Set.Icc t₀ t₁) t :=
      (h₁ t htIcc).1.sub (h₂ t htIcc).1
    have hdI : HasDerivWithinAt (fun s => I₁ s - I₂ s) (u' t).2 (Set.Icc t₀ t₁) t :=
      (h₁ t htIcc).2.1.sub (h₂ t htIcc).2.1
    have hd : HasDerivWithinAt u (u' t) (Set.Icc t₀ t₁) t := hdS.prodMk hdI
    have hnhds : Set.Icc t₀ t₁ ∈ nhdsWithin t (Set.Ici t) :=
      Icc_mem_nhdsGE_of_mem ht
    exact hd.mono_of_mem_nhdsWithin hnhds
  have hu₀ : u t₀ = 0 := Prod.ext (sub_eq_zero.mpr hS₀) (sub_eq_zero.mpr hI₀)
  have hbound : ∀ t ∈ Set.Ico t₀ t₁, ‖u' t‖ ≤ K * ‖u t‖ := by
    intro t ht
    have htIcc : t ∈ Set.Icc t₀ t₁ := ⟨ht.1, ht.2.le⟩
    have hS₁b : |S₁ t| ≤ max MS₁ 0 :=
      (Real.norm_eq_abs _ ▸ hMS₁ t htIcc).trans (le_max_left _ _)
    have hI₂b : |I₂ t| ≤ max MI₂ 0 :=
      (Real.norm_eq_abs _ ▸ hMI₂ t htIcc).trans (le_max_left _ _)
    have hHb : |H t| ≤ max MH 0 :=
      (Real.norm_eq_abs _ ▸ hMH t htIcc).trans (le_max_left _ _)
    have hdiff_S : |S₁ t - S₂ t| ≤ ‖u t‖ := by simp [u, Prod.norm_def]
    have hdiff_I : |I₁ t - I₂ t| ≤ ‖u t‖ := by simp [u, Prod.norm_def]
    have hprod_id : S₁ t * I₁ t - S₂ t * I₂ t =
        S₁ t * (I₁ t - I₂ t) + I₂ t * (S₁ t - S₂ t) := by ring
    have hbilin : |β * S₁ t * I₁ t * H t - β * S₂ t * I₂ t * H t| ≤
        (|β| * (max MS₁ 0 + max MI₂ 0) * max MH 0) * ‖u t‖ := by
      have hrew : β * S₁ t * I₁ t * H t - β * S₂ t * I₂ t * H t =
          β * (S₁ t * I₁ t - S₂ t * I₂ t) * H t := by ring
      rw [hrew, abs_mul, abs_mul, hprod_id]
      have hsum : |S₁ t * (I₁ t - I₂ t) + I₂ t * (S₁ t - S₂ t)| ≤
          (max MS₁ 0 + max MI₂ 0) * ‖u t‖ := by
        calc
          |S₁ t * (I₁ t - I₂ t) + I₂ t * (S₁ t - S₂ t)|
              ≤ |S₁ t * (I₁ t - I₂ t)| + |I₂ t * (S₁ t - S₂ t)| := abs_add_le _ _
          _ = |S₁ t| * |I₁ t - I₂ t| + |I₂ t| * |S₁ t - S₂ t| := by rw [abs_mul, abs_mul]
          _ ≤ max MS₁ 0 * ‖u t‖ + max MI₂ 0 * ‖u t‖ :=
            add_le_add (mul_le_mul hS₁b hdiff_I (abs_nonneg _) (le_max_right _ _))
              (mul_le_mul hI₂b hdiff_S (abs_nonneg _) (le_max_right _ _))
          _ = (max MS₁ 0 + max MI₂ 0) * ‖u t‖ := by ring
      calc
        |β| * |S₁ t * (I₁ t - I₂ t) + I₂ t * (S₁ t - S₂ t)| * |H t|
            ≤ |β| * ((max MS₁ 0 + max MI₂ 0) * ‖u t‖) * max MH 0 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsum (abs_nonneg β)) hHb
            (abs_nonneg _) ?_
          exact mul_nonneg (abs_nonneg β)
            (mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (norm_nonneg _))
        _ = (|β| * (max MS₁ 0 + max MI₂ 0) * max MH 0) * ‖u t‖ := by ring
    have hcomp1 : ‖(u' t).1‖ ≤ K * ‖u t‖ := by
      have hrew1 : (u' t).1 = -(β * S₁ t * I₁ t * H t - β * S₂ t * I₂ t * H t) := by
        simp [u']
        ring
      rw [Real.norm_eq_abs, hrew1, abs_neg]
      have hγ_nonneg : 0 ≤ |γ| * ‖u t‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      linarith [hbilin]
    have hcomp2 : ‖(u' t).2‖ ≤ K * ‖u t‖ := by
      have hrew2 : (u' t).2 =
          (β * S₁ t * I₁ t * H t - β * S₂ t * I₂ t * H t) - γ * (I₁ t - I₂ t) := by
        simp [u']
        ring
      rw [Real.norm_eq_abs, hrew2]
      calc
        |(β * S₁ t * I₁ t * H t - β * S₂ t * I₂ t * H t) - γ * (I₁ t - I₂ t)|
            ≤ |β * S₁ t * I₁ t * H t - β * S₂ t * I₂ t * H t| + |γ * (I₁ t - I₂ t)| :=
          abs_sub _ _
        _ = |β * S₁ t * I₁ t * H t - β * S₂ t * I₂ t * H t| + |γ| * |I₁ t - I₂ t| := by
          rw [abs_mul]
        _ ≤ (|β| * (max MS₁ 0 + max MI₂ 0) * max MH 0) * ‖u t‖ + |γ| * ‖u t‖ :=
          add_le_add hbilin (mul_le_mul_of_nonneg_left hdiff_I (abs_nonneg _))
        _ = K * ‖u t‖ := by ring
    simpa [Prod.norm_def] using max_le hcomp1 hcomp2
  have hu_zero : ∀ t ∈ Set.Icc t₀ t₁, u t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hu_cont hu_deriv hu₀ hbound
  intro t ht
  have hut := hu_zero t ht
  have hSt : S₁ t = S₂ t := sub_eq_zero.mp (congrArg Prod.fst hut)
  have hIt : I₁ t = I₂ t := sub_eq_zero.mp (congrArg Prod.snd hut)
  have hRt : R₁ t = R₂ t := by
    rw [h₁.R_eq_add_mul_integral t ht, h₂.R_eq_add_mul_integral t ht, hR₀]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact sub_eq_zero.mp (congrArg Prod.snd (hu_zero s ⟨hs.1, hs.2.trans ht.2⟩))
  exact ⟨hSt, hIt, hRt⟩

/-! ### Cumulative-infection macroscopic incidence rate -/

/-- Macroscopic cumulative-infection incidence rate
`H(t, I) = 1 / (1 + (ν / β) ∫₀ᵗ I(s) ds)`, where `β > 0` is the baseline transmission rate and
`ν > 0` reflects the variance of daily social contact rates. -/
noncomputable def cumulativeIncidence (β ν : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / (1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s)

theorem cumulativeIncidence_def (β ν : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    cumulativeIncidence β ν I t = 1 / (1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s) :=
  rfl

@[simp, grind =]
theorem cumulativeIncidence_zero (β ν : ℝ) (I : ℝ → ℝ) :
    cumulativeIncidence β ν I 0 = 1 := by
  simp [cumulativeIncidence]

/-- For positive `β, ν` and non-negative `I` on `[0, t]`, the denominator of `cumulativeIncidence`
is at least `1`. -/
theorem one_le_cumulativeIncidence_denom {β ν t : ℝ} {I : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (ht : 0 ≤ t) (hI : ∀ s ∈ Set.Icc 0 t, 0 ≤ I s) :
    1 ≤ 1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s := by
  have hInt : 0 ≤ ∫ s in (0 : ℝ)..t, I s := intervalIntegral.integral_nonneg ht hI
  have hcoef : 0 ≤ ν / β := div_nonneg hν.le hβ.le
  linarith [mul_nonneg hcoef hInt]

/-- Strict positivity `0 < cumulativeIncidence β ν I t` for `0 < β`, `0 < ν`, `0 ≤ t`, and
non-negative `I` on `[0, t]`. -/
theorem cumulativeIncidence_pos {β ν t : ℝ} {I : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (ht : 0 ≤ t) (hI : ∀ s ∈ Set.Icc 0 t, 0 ≤ I s) :
    0 < cumulativeIncidence β ν I t := by
  rw [cumulativeIncidence_def]
  have hden : 0 < 1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s :=
    lt_of_lt_of_le zero_lt_one (one_le_cumulativeIncidence_denom hβ hν ht hI)
  exact one_div_pos.mpr hden

/-- Upper bound `cumulativeIncidence β ν I t ≤ 1` for `0 < β`, `0 < ν`, `0 ≤ t`, and non-negative
`I` on `[0, t]`. -/
theorem cumulativeIncidence_le_one {β ν t : ℝ} {I : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (ht : 0 ≤ t) (hI : ∀ s ∈ Set.Icc 0 t, 0 ≤ I s) :
    cumulativeIncidence β ν I t ≤ 1 := by
  rw [cumulativeIncidence_def]
  have hge := one_le_cumulativeIncidence_denom hβ hν ht hI
  exact div_le_one_of_le₀ hge (zero_le_one.trans hge)

/-- Membership `cumulativeIncidence β ν I t ∈ Set.Ioc 0 1` (and hence in `[0, 1]`). -/
theorem cumulativeIncidence_mem_Ioc {β ν t : ℝ} {I : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (ht : 0 ≤ t) (hI : ∀ s ∈ Set.Icc 0 t, 0 ≤ I s) :
    cumulativeIncidence β ν I t ∈ Set.Ioc 0 1 :=
  ⟨cumulativeIncidence_pos hβ hν ht hI, cumulativeIncidence_le_one hβ hν ht hI⟩

theorem cumulativeIncidence_mem_Icc {β ν t : ℝ} {I : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (ht : 0 ≤ t) (hI : ∀ s ∈ Set.Icc 0 t, 0 ≤ I s) :
    cumulativeIncidence β ν I t ∈ Set.Icc 0 1 :=
  Set.Ioc_subset_Icc_self (cumulativeIncidence_mem_Ioc hβ hν ht hI)

/-- Strict moderation `cumulativeIncidence β ν I t < 1` holds if and only if cumulative infection
`∫₀ᵗ I(s) ds` is strictly positive. -/
theorem cumulativeIncidence_lt_one_iff {β ν t : ℝ} {I : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (ht : 0 ≤ t) (hI : ∀ s ∈ Set.Icc 0 t, 0 ≤ I s) :
    cumulativeIncidence β ν I t < 1 ↔ 0 < ∫ s in (0 : ℝ)..t, I s := by
  have hden_ge : 1 ≤ 1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s :=
    one_le_cumulativeIncidence_denom hβ hν ht hI
  have hden_pos : 0 < 1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s :=
    lt_of_lt_of_le zero_lt_one hden_ge
  have hcoef : 0 < ν / β := div_pos hν hβ
  rw [cumulativeIncidence_def, div_lt_one hden_pos]
  constructor
  · intro hlt
    have hmul : 0 < (ν / β) * ∫ s in (0 : ℝ)..t, I s := by linarith
    exact (mul_pos_iff_of_pos_left hcoef).mp hmul
  · intro hint
    linarith [mul_pos hcoef hint]

/-- Exact derivative of `cumulativeIncidence β ν I` on `[0, T]` when `I` is continuous and
non-negative on `[0, T]`. -/
theorem hasDerivWithinAt_cumulativeIncidence {β ν T : ℝ} {I : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν)
    (hI_cont : ContinuousOn I (Set.Icc 0 T)) (hI_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ I s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (cumulativeIncidence β ν I)
      (-((ν / β) * I t) / (1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s) ^ 2) (Set.Icc 0 T) t := by
  have hInt := hasDerivWithinAt_integral_Icc hI_cont ht
  have hden_deriv : HasDerivWithinAt (fun u => 1 + (ν / β) * ∫ s in (0 : ℝ)..u, I s)
      ((ν / β) * I t) (Set.Icc 0 T) t :=
    (hInt.const_mul (ν / β)).const_add 1
  have hden_pos : 0 < 1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s :=
    lt_of_lt_of_le zero_lt_one
      (one_le_cumulativeIncidence_denom hβ hν ht.1 fun s hs =>
        hI_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
  have hinv := hden_deriv.inv hden_pos.ne'
  convert hinv using 1
  ext u
  simp [cumulativeIncidence_def, one_div]

/-- Continuity of `cumulativeIncidence β ν I` on `[0, T]` when `I` is continuous and non-negative
on `[0, T]`. -/
theorem continuousOn_cumulativeIncidence {β ν T : ℝ} {I : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν)
    (hI_cont : ContinuousOn I (Set.Icc 0 T)) (hI_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ I s) :
    ContinuousOn (cumulativeIncidence β ν I) (Set.Icc 0 T) := fun _ ht =>
  (hasDerivWithinAt_cumulativeIncidence hβ hν hI_cont hI_nonneg ht).continuousWithinAt

/-- Antitonicity of `cumulativeIncidence β ν I` on `[0, T]`: cumulative infections monotonically
strengthen behavioral moderation. -/
theorem antitoneOn_cumulativeIncidence {β ν T : ℝ} {I : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν)
    (hI_cont : ContinuousOn I (Set.Icc 0 T)) (hI_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ I s) :
    AntitoneOn (cumulativeIncidence β ν I) (Set.Icc 0 T) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t => -((ν / β) * I t) / (1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s) ^ 2)
    (convex_Icc 0 T) (continuousOn_cumulativeIncidence hβ hν hI_cont hI_nonneg) ?_ ?_
  · intro t ht
    exact (hasDerivWithinAt_cumulativeIncidence hβ hν hI_cont hI_nonneg
      (interior_subset ht)).mono interior_subset
  · intro t ht
    have htIcc : t ∈ Set.Icc 0 T := interior_subset ht
    have hnum : 0 ≤ (ν / β) * I t := mul_nonneg (div_nonneg hν.le hβ.le) (hI_nonneg t htIcc)
    have hsq : 0 ≤ (1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ ((ν / β) * I t) / (1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s) ^ 2 :=
      div_nonneg hnum hsq
    linarith [neg_div ((1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s) ^ 2) ((ν / β) * I t)]

/-- Self-consistent non-negativity of `I` on `[0, T]` for any solution of the social-SIR ODE coupled
with `cumulativeIncidence β ν I` starting from `0 ≤ I 0`. -/
theorem IsSocialSIRSolution.I_nonneg_of_cumulativeIncidence {β γ ν T : ℝ} {S I R : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (hT : 0 ≤ T)
    (h : IsSocialSIRSolution β γ (cumulativeIncidence β ν I) S I R (Set.Icc 0 T))
    (hI₀ : 0 ≤ I 0) :
    ∀ t ∈ Set.Icc 0 T, 0 ≤ I t := by
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := h.continuousOn_I
  set A : Set ℝ := {t ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 t, 0 ≤ I s}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT⟩, fun s hs => by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rwa [hs0]⟩
  have hA_bdd : BddAbove A := ⟨T, fun t ht => ht.1.2⟩
  let t_star := sSup A
  have ht_star_ge : 0 ≤ t_star := le_csSup hA_bdd h0A
  have ht_star_le : t_star ≤ T := csSup_le ⟨0, h0A⟩ fun t ht => ht.1.2
  have hA_before : ∀ s ∈ Set.Icc 0 t_star, 0 ≤ I s := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hslt
    · by_contra! hneg
      have hnhds : ∀ᶠ u in nhdsWithin t_star (Set.Icc 0 T), I u < 0 :=
        (hI_cont t_star ⟨ht_star_ge, ht_star_le⟩).eventually (gt_mem_nhds hneg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
      obtain ⟨δ, hδ, hball⟩ := hnhds
      have ht_pos : 0 < t_star := by
        by_contra! hle0
        have heq0 : t_star = 0 := le_antisymm hle0 ht_star_ge
        linarith [heq0 ▸ hneg]
      obtain ⟨a, haA, ha_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩
        (sub_lt_self t_star (lt_min (half_pos hδ) ht_pos))
      have ha_le : a ≤ t_star := le_csSup hA_bdd haA
      have ha_dist : dist a t_star < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha_le)]
        have hmin : min (δ / 2) t_star < δ :=
          lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
        linarith
      have ha_neg : I a < 0 := hball ha_dist haA.1
      have ha_nonneg : 0 ≤ I a := haA.2 a ⟨haA.1.1, le_rfl⟩
      linarith
    · obtain ⟨a, haA, hsa⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hslt
      exact haA.2 s ⟨hs.1, hsa.le⟩
  suffices ht_eq : t_star = T by
    rw [← ht_eq]
    exact hA_before
  by_contra hne
  have ht_lt : t_star < T := lt_of_le_of_ne ht_star_le hne
  have hden_star : 1 ≤ 1 + (ν / β) * ∫ s in (0 : ℝ)..t_star, I s :=
    one_le_cumulativeIncidence_denom hβ hν ht_star_ge hA_before
  let g : ℝ → ℝ := fun u => 1 + (ν / β) * ∫ s in (0 : ℝ)..u, I s
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    fun u hu => ((hasDerivWithinAt_integral_Icc hI_cont hu).const_mul (ν / β)).const_add 1
      |>.continuousWithinAt
  have hg_pos_nhds : ∀ᶠ u in nhdsWithin t_star (Set.Icc 0 T), (1 / 2 : ℝ) < g u :=
    (hg_cont t_star ⟨ht_star_ge, ht_star_le⟩).eventually
      (lt_mem_nhds (by linarith : (1 / 2 : ℝ) < g t_star))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hg_pos_nhds
  obtain ⟨δ, hδ, hg_ball⟩ := hg_pos_nhds
  let t₁ := min T (t_star + δ / 2)
  have ht₁_gt : t_star < t₁ := lt_min ht_lt (by linarith)
  have ht₁_le : t₁ ≤ T := min_le_left _ _
  have hH_cont_t₁ : ContinuousOn (cumulativeIncidence β ν I) (Set.Icc 0 t₁) := by
    intro u hu
    have huT : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht₁_le⟩
    have hgu_pos : 0 < g u := by
      rcases le_or_gt u t_star with hle | hgt
      · exact lt_of_lt_of_le zero_lt_one
          (one_le_cumulativeIncidence_denom hβ hν hu.1 fun s hs =>
            hA_before s ⟨hs.1, hs.2.trans hle⟩)
      · have hdist : dist u t_star < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
          have hu_le : u ≤ t_star + δ / 2 := hu.2.trans (min_le_right _ _)
          linarith
        linarith [hg_ball hdist huT]
    have hgu_cont : ContinuousWithinAt g (Set.Icc 0 t₁) u :=
      (hg_cont u huT).mono (Set.Icc_subset_Icc_right ht₁_le)
    have hfun : (fun x => (g x)⁻¹) = cumulativeIncidence β ν I := by
      ext x
      simp [cumulativeIncidence_def, g, one_div]
    rw [← hfun]
    exact hgu_cont.inv₀ hgu_pos.ne'
  have hsol_t₁ : IsSocialSIRSolution β γ (cumulativeIncidence β ν I) S I R (Set.Icc 0 t₁) :=
    h.mono (Set.Icc_subset_Icc_right ht₁_le)
  have hI_nonneg_t₁ : ∀ s ∈ Set.Icc 0 t₁, 0 ≤ I s :=
    hsol_t₁.I_nonneg hH_cont_t₁ hI₀
  have ht₁_A : t₁ ∈ A := ⟨⟨ht_star_ge.trans ht₁_gt.le, ht₁_le⟩, hI_nonneg_t₁⟩
  exact ht₁_gt.not_ge (le_csSup hA_bdd ht₁_A)

/-- Exact power-law first integral of the Dimarco-Perthame-Toscani-Zanella social-SIR system with
cumulative-infection incidence `cumulativeIncidence β ν I`:
`S(t) = S(0) (1 + (ν / β) ∫₀ᵗ I(s) ds)^(-β² / ν)` for all `t ∈ [0, T]`. -/
theorem IsSocialSIRSolution.S_eq_rpow_cumulative_integral {β γ ν T : ℝ} {S I R : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (hT : 0 ≤ T)
    (h : IsSocialSIRSolution β γ (cumulativeIncidence β ν I) S I R (Set.Icc 0 T))
    (hI₀ : 0 ≤ I 0) :
    ∀ t ∈ Set.Icc 0 T,
      S t = S 0 * (1 + (ν / β) * ∫ s in (0 : ℝ)..t, I s) ^ (-(β ^ 2 / ν)) := by
  have hI_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ I s :=
    h.I_nonneg_of_cumulativeIncidence hβ hν hT hI₀
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := h.continuousOn_I
  let g : ℝ → ℝ := fun u => 1 + (ν / β) * ∫ s in (0 : ℝ)..u, I s
  have hg_pos : ∀ u ∈ Set.Icc 0 T, 0 < g u := fun u hu =>
    lt_of_lt_of_le zero_lt_one
      (one_le_cumulativeIncidence_denom hβ hν hu.1 fun s hs =>
        hI_nonneg s ⟨hs.1, hs.2.trans hu.2⟩)
  have hconst : ∀ t ∈ Set.Icc 0 T,
      S t * g t ^ (β ^ 2 / ν) = S 0 * g 0 ^ (β ^ 2 / ν) := by
    refine eq_const_on_Icc_of_hasDerivWithinAt_zero
      (f := fun t => S t * g t ^ (β ^ 2 / ν)) fun t ht => ?_
    have hgt_pos : 0 < g t := hg_pos t ht
    have hg_deriv : HasDerivWithinAt g ((ν / β) * I t) (Set.Icc 0 T) t :=
      ((hasDerivWithinAt_integral_Icc hI_cont ht).const_mul (ν / β)).const_add 1
    have hrpow_deriv : HasDerivWithinAt (fun u => g u ^ (β ^ 2 / ν))
        ((ν / β) * I t * (β ^ 2 / ν) * g t ^ (β ^ 2 / ν - 1)) (Set.Icc 0 T) t := by
      have hc := hg_deriv.rpow (hasDerivWithinAt_const t (Set.Icc 0 T) (β ^ 2 / ν)) hgt_pos
      simpa using hc
    have hS_deriv := (h t ht).1
    convert hS_deriv.mul hrpow_deriv using 1
    have hrpow_split : g t ^ (β ^ 2 / ν) = g t ^ (β ^ 2 / ν - 1) * g t := by
      conv_lhs => rw [show β ^ 2 / ν = (β ^ 2 / ν - 1) + 1 by ring]
      rw [Real.rpow_add hgt_pos, Real.rpow_one]
    have hHg : cumulativeIncidence β ν I t * g t = 1 := by
      simpa [cumulativeIncidence_def, g] using one_div_mul_cancel hgt_pos.ne'
    have hβ₀ : β ≠ 0 := hβ.ne'
    have hν₀ : ν ≠ 0 := hν.ne'
    calc
      0 = (-β * S t * I t * (cumulativeIncidence β ν I t * g t) +
          S t * ((ν / β) * I t * (β ^ 2 / ν))) * g t ^ (β ^ 2 / ν - 1) := by
        rw [hHg]
        have hcoef : -β * S t * I t * 1 + S t * ((ν / β) * I t * (β ^ 2 / ν)) = 0 := by
          field_simp
          ring
        rw [hcoef, zero_mul]
      _ = -β * S t * I t * cumulativeIncidence β ν I t * g t ^ (β ^ 2 / ν) +
          S t * ((ν / β) * I t * (β ^ 2 / ν) * g t ^ (β ^ 2 / ν - 1)) := by
        rw [hrpow_split]
        ring
  intro t ht
  have h1 := hconst t ht
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0, Real.one_rpow, mul_one] at h1
  have hgt_pos : 0 < g t := hg_pos t ht
  calc
    S t = S t * g t ^ (β ^ 2 / ν) * g t ^ (-(β ^ 2 / ν)) := by
      rw [mul_assoc, ← Real.rpow_add hgt_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    _ = S 0 * g t ^ (-(β ^ 2 / ν)) := by rw [h1]

/-- Cumulative infected integral expressed directly through the recovered increment: when `0 < γ`,
`∫₀ᵗ I(s) ds = (R(t) - R(0)) / γ` on `[0, T]`. -/
theorem IsSocialSIRSolution.cumulative_integral_eq_recovered_diff {β γ : ℝ} {H S I R : ℝ → ℝ}
    {T : ℝ} (hγ : 0 < γ)
    (h : IsSocialSIRSolution β γ H S I R (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T, (∫ s in (0 : ℝ)..t, I s) = (R t - R 0) / γ := by
  intro t ht
  have hR := h.R_eq_add_mul_integral t ht
  have hγ₀ : γ ≠ 0 := hγ.ne'
  rw [eq_div_iff hγ₀]
  linarith

/-- Closed-form susceptible-recovered invariant `S(t) = S(0) (1 + ν (R(t) - R(0)) / (β γ))^(-β²/ν)`
for the cumulative-infection social-SIR model when `0 < β`, `0 < γ`, `0 < ν`. -/
theorem IsSocialSIRSolution.S_eq_rpow_recovered_diff {β γ ν T : ℝ} {S I R : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (h : IsSocialSIRSolution β γ (cumulativeIncidence β ν I) S I R (Set.Icc 0 T))
    (hI₀ : 0 ≤ I 0) :
    ∀ t ∈ Set.Icc 0 T,
      S t = S 0 * (1 + (ν / β) * ((R t - R 0) / γ)) ^ (-(β ^ 2 / ν)) := by
  intro t ht
  rw [h.S_eq_rpow_cumulative_integral hβ hν hT hI₀ t ht,
    h.cumulative_integral_eq_recovered_diff hγ t ht]

/-! ### Nonlinear saturated incidence rates -/

/-- General Liu-Iwasa-Levin nonlinear saturated incidence rate
`g(I) = (β I^m) / (1 + α I^k)`, capturing baseline infection power `I^m` moderated by behavioral
caution `1 / (1 + α I^k)`. -/
noncomputable def saturatedIncidence (β α m k I : ℝ) : ℝ :=
  (β * I ^ m) / (1 + α * I ^ k)

theorem saturatedIncidence_def (β α m k I : ℝ) :
    saturatedIncidence β α m k I = (β * I ^ m) / (1 + α * I ^ k) :=
  rfl

/-- Total nonlinear saturated infection force `g(I) S = (β I^m S) / (1 + α I^k)` governing
susceptible depletion `dS/dt = -g(I) S`. -/
noncomputable def saturatedInfectionForce (β α m k S I : ℝ) : ℝ :=
  saturatedIncidence β α m k I * S

theorem saturatedInfectionForce_def (β α m k S I : ℝ) :
    saturatedInfectionForce β α m k S I = saturatedIncidence β α m k I * S :=
  rfl

theorem saturatedInfectionForce_eq_div (β α m k S I : ℝ) :
    saturatedInfectionForce β α m k S I = (β * I ^ m * S) / (1 + α * I ^ k) := by
  rw [saturatedInfectionForce_def, saturatedIncidence_def, div_mul_eq_mul_div]

/-- Capasso-Serio saturated incidence rate `g(I) = (β I) / (1 + α I)` (`m = 1`, `k = 1`),
modeling crowding and behavioral saturation. -/
noncomputable def capassoSerioIncidence (β α I : ℝ) : ℝ :=
  (β * I) / (1 + α * I)

theorem capassoSerioIncidence_def (β α I : ℝ) :
    capassoSerioIncidence β α I = (β * I) / (1 + α * I) :=
  rfl

/-- Monod-Haldane non-monotonic saturated incidence rate `g(I) = (β I) / (1 + α I²)`
(`m = 1`, `k = 2`), modeling strong psychological or physiological inhibition at high prevalence. -/
noncomputable def monodHaldaneIncidence (β α I : ℝ) : ℝ :=
  (β * I) / (1 + α * I ^ 2)

theorem monodHaldaneIncidence_def (β α I : ℝ) :
    monodHaldaneIncidence β α I = (β * I) / (1 + α * I ^ 2) :=
  rfl

@[simp, grind =]
theorem saturatedIncidence_zero {β α m k : ℝ} (hm : 0 < m) :
    saturatedIncidence β α m k 0 = 0 := by
  simp [saturatedIncidence, Real.zero_rpow hm.ne']

@[simp, grind =]
theorem saturatedInfectionForce_zero_I {β α m k S : ℝ} (hm : 0 < m) :
    saturatedInfectionForce β α m k S 0 = 0 := by
  simp [saturatedInfectionForce, hm]

@[simp, grind =]
theorem saturatedInfectionForce_zero_S (β α m k I : ℝ) :
    saturatedInfectionForce β α m k 0 I = 0 := by
  simp [saturatedInfectionForce]

@[simp, grind =]
theorem capassoSerioIncidence_zero (β α : ℝ) :
    capassoSerioIncidence β α 0 = 0 := by
  simp [capassoSerioIncidence]

@[simp, grind =]
theorem monodHaldaneIncidence_zero (β α : ℝ) :
    monodHaldaneIncidence β α 0 = 0 := by
  simp [monodHaldaneIncidence]

/-- Specialization of `saturatedIncidence` at `(m, k) = (1, 1)` recovers `capassoSerioIncidence`
for all `0 ≤ I` (in fact for all real `I`). -/
@[simp, grind =]
theorem saturatedIncidence_one_one (β α I : ℝ) :
    saturatedIncidence β α 1 1 I = capassoSerioIncidence β α I := by
  simp [saturatedIncidence, capassoSerioIncidence]

/-- Specialization of `saturatedIncidence` at `(m, k) = (1, 2)` recovers `monodHaldaneIncidence`
for all `0 ≤ I` (in fact for all real `I`). -/
@[simp, grind =]
theorem saturatedIncidence_one_two (β α I : ℝ) :
    saturatedIncidence β α 1 2 I = monodHaldaneIncidence β α I := by
  rw [saturatedIncidence_def, monodHaldaneIncidence_def, Real.rpow_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Non-negativity of `saturatedIncidence` on `0 ≤ I` when `0 ≤ β` and `0 ≤ α`. -/
theorem saturatedIncidence_nonneg {β α m k I : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α) (hI : 0 ≤ I) :
    0 ≤ saturatedIncidence β α m k I := by
  rw [saturatedIncidence_def]
  have hnum : 0 ≤ β * I ^ m := mul_nonneg hβ (Real.rpow_nonneg hI m)
  have hden : 0 ≤ 1 + α * I ^ k :=
    add_nonneg zero_le_one (mul_nonneg hα (Real.rpow_nonneg hI k))
  exact div_nonneg hnum hden

/-- Non-negativity of `capassoSerioIncidence` on `0 ≤ I` when `0 ≤ β` and `0 ≤ α`. -/
theorem capassoSerioIncidence_nonneg {β α I : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hI : 0 ≤ I) :
    0 ≤ capassoSerioIncidence β α I := by
  rw [← saturatedIncidence_one_one]
  exact saturatedIncidence_nonneg hβ hα hI

/-- Strict monotonicity of `capassoSerioIncidence β α` on `[0, ∞)` for `0 < β` and `0 ≤ α`. -/
theorem strictMonoOn_capassoSerioIncidence {β α : ℝ} (hβ : 0 < β) (hα : 0 ≤ α) :
    StrictMonoOn (capassoSerioIncidence β α) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hdx : 0 < 1 + α * x := by linarith [mul_nonneg hα hx]
  have hdy : 0 < 1 + α * y := by linarith [mul_nonneg hα hy]
  rw [capassoSerioIncidence_def, capassoSerioIncidence_def, div_lt_div_iff₀ hdx hdy]
  have hdiff : (β * y) * (1 + α * x) - (β * x) * (1 + α * y) = β * (y - x) := by ring
  have hpos : 0 < β * (y - x) := mul_pos hβ (sub_pos.mpr hxy)
  linarith

/-- Strict saturation ceiling `capassoSerioIncidence β α I < β / α` for `0 < β`, `0 < α`,
`0 ≤ I`. -/
theorem capassoSerioIncidence_lt_div {β α I : ℝ} (hβ : 0 < β) (hα : 0 < α) (hI : 0 ≤ I) :
    capassoSerioIncidence β α I < β / α := by
  have hd : 0 < 1 + α * I := by linarith [mul_nonneg hα.le hI]
  rw [capassoSerioIncidence_def, div_lt_div_iff₀ hd hα]
  linarith

/-- Large-infection asymptotic saturation limit `lim_{I → ∞} (β I) / (1 + α I) = β / α` for
`0 < α`. -/
theorem tendsto_capassoSerioIncidence_atTop {β α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (capassoSerioIncidence β α) Filter.atTop (nhds (β / α)) := by
  have hlim : Filter.Tendsto (fun I : ℝ => (β / α) - β / (α * (1 + α * I)))
      Filter.atTop (nhds ((β / α) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hden : Filter.Tendsto (fun I : ℝ => α * (1 + α * I)) Filter.atTop Filter.atTop := by
      refine Filter.Tendsto.const_mul_atTop hα ?_
      exact Filter.tendsto_atTop_add_const_left _ 1
        (Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id)
    exact tendsto_const_nhds.div_atTop hden
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with I hI
  have hd : 1 + α * I ≠ 0 := (by linarith [mul_nonneg hα.le hI] : 0 < 1 + α * I).ne'
  have hα₀ : α ≠ 0 := hα.ne'
  rw [capassoSerioIncidence_def]
  field_simp
  ring

/-- Non-negativity of `monodHaldaneIncidence` on `0 ≤ I` when `0 ≤ β` and `0 ≤ α`. -/
theorem monodHaldaneIncidence_nonneg {β α I : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hI : 0 ≤ I) :
    0 ≤ monodHaldaneIncidence β α I := by
  rw [← saturatedIncidence_one_two]
  exact saturatedIncidence_nonneg hβ hα hI

/-- Sharp global upper bound `monodHaldaneIncidence β α I ≤ β / (2 √α)` for `0 ≤ β` and `0 < α`. -/
theorem monodHaldaneIncidence_le_peak {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) (I : ℝ) :
    monodHaldaneIncidence β α I ≤ β / (2 * Real.sqrt α) := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hd1 : 0 < 1 + α * I ^ 2 := by positivity
  have hd2 : 0 < 2 * Real.sqrt α := by positivity
  rw [monodHaldaneIncidence_def, div_le_div_iff₀ hd1 hd2]
  have hsq : 0 ≤ (1 - Real.sqrt α * I) ^ 2 := sq_nonneg _
  have hsq_expand : (1 - Real.sqrt α * I) ^ 2 =
      1 + α * I ^ 2 - 2 * Real.sqrt α * I := by
    calc
      (1 - Real.sqrt α * I) ^ 2 = 1 - 2 * Real.sqrt α * I + Real.sqrt α ^ 2 * I ^ 2 := by ring
      _ = 1 + α * I ^ 2 - 2 * Real.sqrt α * I := by
        rw [Real.sq_sqrt hα.le]
        ring
  have hineq : 2 * Real.sqrt α * I ≤ 1 + α * I ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hineq hβ
  linarith

/-- Peak value of `monodHaldaneIncidence β α` attained at `I = 1 / √α`. -/
theorem monodHaldaneIncidence_at_inv_sqrt {β α : ℝ} (hα : 0 < α) :
    monodHaldaneIncidence β α (1 / Real.sqrt α) = β / (2 * Real.sqrt α) := by
  have hsqrt : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hsq : α * (1 / Real.sqrt α) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt hα.le, mul_one_div_cancel hα.ne']
  rw [monodHaldaneIncidence_def, hsq]
  field_simp
  ring

/-- `1 / √α` is a global maximizer of `monodHaldaneIncidence β α` on `[0, ∞)` for `0 ≤ β`,
`0 < α`. -/
theorem isMaxOn_monodHaldaneIncidence {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) :
    IsMaxOn (monodHaldaneIncidence β α) (Set.Ici 0) (1 / Real.sqrt α) := by
  intro I _
  rw [monodHaldaneIncidence_at_inv_sqrt hα]
  exact monodHaldaneIncidence_le_peak hβ hα I

private theorem monodHaldaneIncidence_diff_formula {β α x y : ℝ} :
    (β * y) * (1 + α * x ^ 2) - (β * x) * (1 + α * y ^ 2) =
      β * (y - x) * (1 - α * x * y) := by
  ring

/-- Strict monotonicity of `monodHaldaneIncidence β α` on `[0, 1 / √α]` for `0 < β`, `0 < α`. -/
theorem strictMonoOn_monodHaldaneIncidence {β α : ℝ} (hβ : 0 < β) (hα : 0 < α) :
    StrictMonoOn (monodHaldaneIncidence β α) (Set.Icc 0 (1 / Real.sqrt α)) := by
  intro x hx y hy hxy
  have hdx : 0 < 1 + α * x ^ 2 := by positivity
  have hdy : 0 < 1 + α * y ^ 2 := by positivity
  rw [monodHaldaneIncidence_def, monodHaldaneIncidence_def, div_lt_div_iff₀ hdx hdy]
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hx_lt : x < 1 / Real.sqrt α := lt_of_lt_of_le hxy hy.2
  have hxy_prod : x * y < (1 / Real.sqrt α) * (1 / Real.sqrt α) :=
    mul_lt_mul hx_lt hy.2 (lt_of_le_of_lt hx.1 hxy) (by positivity)
  have hαxy : α * x * y < 1 := by
    have h1 : α * (x * y) < α * ((1 / Real.sqrt α) * (1 / Real.sqrt α)) :=
      mul_lt_mul_of_pos_left hxy_prod hα
    have h2 : α * ((1 / Real.sqrt α) * (1 / Real.sqrt α)) = 1 := by
      have hsq : (1 / Real.sqrt α) * (1 / Real.sqrt α) = 1 / α := by
        rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hα.le]
      rw [hsq, mul_one_div_cancel hα.ne']
    linarith
  have hpos : 0 < β * (y - x) * (1 - α * x * y) :=
    mul_pos (mul_pos hβ (sub_pos.mpr hxy)) (sub_pos.mpr hαxy)
  linarith [monodHaldaneIncidence_diff_formula (β := β) (α := α) (x := x) (y := y)]

/-- Strict antitonicity of `monodHaldaneIncidence β α` on `[1 / √α, ∞)` for `0 < β`, `0 < α`. -/
theorem strictAntiOn_monodHaldaneIncidence {β α : ℝ} (hβ : 0 < β) (hα : 0 < α) :
    StrictAntiOn (monodHaldaneIncidence β α) (Set.Ici (1 / Real.sqrt α)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hdx : 0 < 1 + α * x ^ 2 := by positivity
  have hdy : 0 < 1 + α * y ^ 2 := by positivity
  rw [monodHaldaneIncidence_def, monodHaldaneIncidence_def, div_lt_div_iff₀ hdy hdx]
  have hsqrt_pos : 0 < 1 / Real.sqrt α := one_div_pos.mpr (Real.sqrt_pos.mpr hα)
  have hy_gt : 1 / Real.sqrt α < y := lt_of_le_of_lt hx hxy
  have hxy_prod : (1 / Real.sqrt α) * (1 / Real.sqrt α) < x * y :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hx hy_gt hsqrt_pos.le (hsqrt_pos.trans_le hx)
  have hαxy : 1 < α * x * y := by
    have h1 : α * ((1 / Real.sqrt α) * (1 / Real.sqrt α)) < α * (x * y) :=
      mul_lt_mul_of_pos_left hxy_prod hα
    have h2 : α * ((1 / Real.sqrt α) * (1 / Real.sqrt α)) = 1 := by
      have hsq : (1 / Real.sqrt α) * (1 / Real.sqrt α) = 1 / α := by
        rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hα.le]
      rw [hsq, mul_one_div_cancel hα.ne']
    linarith
  have hneg : β * (y - x) * (1 - α * x * y) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hβ (sub_pos.mpr hxy)) (sub_neg.mpr hαxy)
  linarith [monodHaldaneIncidence_diff_formula (β := β) (α := α) (x := x) (y := y)]

/-- Vanishing inhibition limit `lim_{I → ∞} (β I) / (1 + α I²) = 0` for `0 < α`. -/
theorem tendsto_monodHaldaneIncidence_atTop {β α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (monodHaldaneIncidence β α) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun I : ℝ => (|β| / α) * I⁻¹) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := |β| / α)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with I hI
  rw [Real.norm_eq_abs, monodHaldaneIncidence_def, abs_div, abs_mul, abs_of_pos hI]
  have hd : 0 < 1 + α * I ^ 2 := by positivity
  rw [abs_of_pos hd]
  have hle : α * I ^ 2 ≤ 1 + α * I ^ 2 := by linarith
  have hpos_αI2 : 0 < α * I ^ 2 := by positivity
  calc
    (|β| * I) / (1 + α * I ^ 2) ≤ (|β| * I) / (α * I ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hpos_αI2 hle
    _ = (|β| / α) * I⁻¹ := by
      have hI₀ : I ≠ 0 := hI.ne'
      have hα₀ : α ≠ 0 := hα.ne'
      field_simp

/-- Sharp boundedness characterization of the general saturated incidence rate
`saturatedIncidence β α m k` on `[0, ∞)`: for `0 < β`, `0 < α`, `0 < m`, `0 < k`, the image
`saturatedIncidence β α m k '' Set.Ici 0` is bounded above if and only if `m ≤ k`. -/
theorem bddAbove_saturatedIncidence_iff {β α m k : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hm : 0 < m) (hk : 0 < k) :
    BddAbove (saturatedIncidence β α m k '' Set.Ici 0) ↔ m ≤ k := by
  constructor
  · intro hbdd
    by_contra! hgt
    rcases hbdd with ⟨M, hM⟩
    have hlim : Filter.Tendsto (fun I : ℝ => (β / (2 * α)) * I ^ (m - k))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_rpow_atTop (sub_pos.mpr hgt))
    have hev : ∀ᶠ I : ℝ in Filter.atTop, M + 1 ≤ (β / (2 * α)) * I ^ (m - k) :=
      hlim.eventually_ge_atTop (M + 1)
    have hI_large : ∀ᶠ I : ℝ in Filter.atTop, 1 ≤ α * I ^ k :=
      (Filter.Tendsto.const_mul_atTop hα (tendsto_rpow_atTop hk)).eventually_ge_atTop 1
    obtain ⟨I, ⟨hI_pos, hI_M⟩, hI_α⟩ :=
      ((Filter.eventually_gt_atTop (0 : ℝ)).and hev |>.and hI_large).exists
    have hmem : saturatedIncidence β α m k I ∈ saturatedIncidence β α m k '' Set.Ici 0 :=
      ⟨I, hI_pos.le, rfl⟩
    have hleM : saturatedIncidence β α m k I ≤ M := hM hmem
    have hden_le : 1 + α * I ^ k ≤ 2 * (α * I ^ k) := by linarith
    have hden_pos : 0 < 1 + α * I ^ k := by linarith
    have hlower : (β / (2 * α)) * I ^ (m - k) ≤ saturatedIncidence β α m k I := by
      rw [saturatedIncidence_def]
      calc
        (β / (2 * α)) * I ^ (m - k)
            = (β * I ^ m) / (2 * (α * I ^ k)) := by
          rw [Real.rpow_sub hI_pos]
          have hα₀ : α ≠ 0 := hα.ne'
          have hr₀ : I ^ k ≠ 0 := (Real.rpow_pos_of_pos hI_pos k).ne'
          field_simp
        _ ≤ (β * I ^ m) / (1 + α * I ^ k) :=
          div_le_div_of_nonneg_left (mul_nonneg hβ.le (Real.rpow_nonneg hI_pos.le m))
            hden_pos hden_le
    linarith
  · intro hmk
    refine ⟨max β (β / α), ?_⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [Set.mem_Ici] at hI
    rw [saturatedIncidence_def]
    rcases le_or_gt I 1 with hI1 | hI1
    · have hr_le : I ^ m ≤ 1 := Real.rpow_le_one hI hI1 hm.le
      have hden_ge : 1 ≤ 1 + α * I ^ k :=
        le_add_of_nonneg_right (mul_nonneg hα.le (Real.rpow_nonneg hI k))
      have h1 : (β * I ^ m) / (1 + α * I ^ k) ≤ β := by
        calc
          (β * I ^ m) / (1 + α * I ^ k) ≤ β * I ^ m :=
            div_le_self (mul_nonneg hβ.le (Real.rpow_nonneg hI m)) hden_ge
          _ ≤ β * 1 := mul_le_mul_of_nonneg_left hr_le hβ.le
          _ = β := mul_one β
      exact h1.trans (le_max_left _ _)
    · have hr_le : I ^ m ≤ I ^ k :=
        Real.rpow_le_rpow_of_exponent_le hI1.le hmk
      have hrk_pos : 0 < I ^ k := Real.rpow_pos_of_pos (zero_lt_one.trans hI1) k
      have hden_ge : α * I ^ k ≤ 1 + α * I ^ k := by linarith
      have h2 : (β * I ^ m) / (1 + α * I ^ k) ≤ β / α := by
        calc
          (β * I ^ m) / (1 + α * I ^ k)
              ≤ (β * I ^ k) / (1 + α * I ^ k) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le hβ.le) (by positivity)
          _ ≤ (β * I ^ k) / (α * I ^ k) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hα hrk_pos) hden_ge
          _ = β / α := mul_div_mul_right β α hrk_pos.ne'
      exact h2.trans (le_max_right _ _)

/-! ### Concrete witnesses and pre-lockdown benchmark parameters -/

/-- Exact pure-recovery normalized trajectory `(0, I₀ e^{-γ t}, 1 - I₀ e^{-γ t})` is a global
smooth solution of `IsSocialSIRSolution β γ H` on `ℝ` for every modulation `H`. -/
theorem isSocialSIRSolution_pureRecovery (β γ I₀ : ℝ) (H : ℝ → ℝ) :
    IsSocialSIRSolution β γ H (fun _ => 0) (fun t => I₀ * Real.exp (-γ * t))
      (fun t => 1 - I₀ * Real.exp (-γ * t)) Set.univ := by
  refine isSocialSIRSolution_of_hasDerivAt fun t _ => ?_
  have hexp : HasDerivAt (fun u => Real.exp (-γ * u)) (Real.exp (-γ * t) * (-γ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-γ)).exp
  have hI : HasDerivAt (fun u => I₀ * Real.exp (-γ * u)) (I₀ * (Real.exp (-γ * t) * (-γ))) t :=
    hexp.const_mul I₀
  refine ⟨?_, ?_, ?_⟩
  · simpa using hasDerivAt_const t (0 : ℝ)
  · convert hI using 1
    ring
  · convert hI.const_sub 1 using 1
    ring

/-- Explicit non-constant, strictly positive normalized smooth solution of `IsSocialSIRSolution`
on `[0, 1]` with `β = 5 / 4`, `γ = 0`, `I(0) > 0`, `S(0) > 0`, `R(0) > 0`, and `H(t) = 1`, namely
the logistic SI epidemic curve `S(t) = (4 / 5) / (1 + e^t)`, `I(t) = (4 / 5) e^t / (1 + e^t)`,
`R(t) = 1 / 5`, demonstrating joint non-vacuity of `IsSocialSIRSolution`, `InNormalizedSimplex`,
and strict positivity of all three compartments. -/
theorem exists_positive_normalized_socialSIRSolution :
    ∃ (β γ : ℝ) (H S I R : ℝ → ℝ),
      0 < β ∧ 0 ≤ γ ∧ ContinuousOn H (Set.Icc 0 1) ∧
      IsSocialSIRSolution β γ H S I R (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, InNormalizedSimplex (S t) (I t) (R t)) ∧
      (∀ t ∈ Set.Icc 0 1, 0 < S t ∧ 0 < I t ∧ 0 < R t) ∧
      S 1 < S 0 ∧ I 0 < I 1 := by
  let S : ℝ → ℝ := fun t => (4 / 5) / (1 + Real.exp t)
  let I : ℝ → ℝ := fun t => (4 / 5) * Real.exp t / (1 + Real.exp t)
  let R : ℝ → ℝ := fun _ => 1 / 5
  refine ⟨5 / 4, 0, fun _ => 1, S, I, R, by norm_num, le_rfl, continuousOn_const,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine isSocialSIRSolution_of_hasDerivAt fun t _ => ?_
    have hden_pos : 0 < 1 + Real.exp t := by positivity
    have hden_deriv : HasDerivAt (fun u => 1 + Real.exp u) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_add 1
    have hS_deriv : HasDerivAt S (-((4 / 5) * Real.exp t) / (1 + Real.exp t) ^ 2) t := by
      have hinv := (hden_deriv.inv hden_pos.ne').const_mul (4 / 5 : ℝ)
      convert hinv using 1
      · ext u
        simp [S, div_eq_mul_inv]
      · ring
    have hI_eq : I = fun u => (4 / 5 : ℝ) - S u := by
      ext u
      have hd : 1 + Real.exp u ≠ 0 := (by positivity : 0 < 1 + Real.exp u).ne'
      simp only [I, S]
      field_simp
      ring
    have hI_deriv : HasDerivAt I (((4 / 5) * Real.exp t) / (1 + Real.exp t) ^ 2) t := by
      rw [hI_eq]
      convert hS_deriv.const_sub (4 / 5 : ℝ) using 1
      ring
    refine ⟨?_, ?_, ?_⟩
    · convert hS_deriv using 1
      simp only [S, I]
      field_simp
    · convert hI_deriv using 1
      simp only [S, I]
      field_simp
      ring
    · simpa [R] using hasDerivAt_const t (1 / 5 : ℝ)
  · intro t _
    have hd : 0 < 1 + Real.exp t := by positivity
    refine ⟨by positivity, by positivity, by norm_num [R], ?_⟩
    simp only [S, I, R]
    have hd₀ : 1 + Real.exp t ≠ 0 := hd.ne'
    field_simp
    ring
  · intro t _
    exact ⟨by positivity, by positivity, by norm_num [R]⟩
  · simp only [S, Real.exp_zero]
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  · simp only [I, Real.exp_zero, mul_one]
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hd : 0 < 1 + Real.exp 1 := by positivity
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 + 1) hd]
    linarith

/-- Pre-lockdown calibration benchmark parameters for Italy (`β = 0.3107`, `γ = 0.0328`) satisfy
strict positivity, the admissible optimization box `0 ≤ β ≤ 0.6` and `0 ≤ γ ≤ 0.06`, and yield a
supercritical basic reproduction ratio `β / γ > 1`, together with well-defined positive incidence
modulation on all three incidence families (`cumulativeIncidence`, `capassoSerioIncidence`, and
`monodHaldaneIncidence`). -/
theorem italy_benchmark_incidence_nonvacuous :
    let β : ℝ := 3107 / 10000
    let γ : ℝ := 328 / 10000
    0 < β ∧ β ≤ 6 / 10 ∧ 0 < γ ∧ γ ≤ 6 / 100 ∧ 1 < β / γ ∧
      cumulativeIncidence β 1 (fun _ => (1 / 100 : ℝ)) 1 ∈ Set.Ioo 0 1 ∧
      0 < capassoSerioIncidence β 1 (1 / 100) ∧
      capassoSerioIncidence β 1 (1 / 100) < β ∧
      0 < monodHaldaneIncidence β 1 (1 / 100) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num [capassoSerioIncidence], by norm_num [capassoSerioIncidence],
    by norm_num [monodHaldaneIncidence]⟩
  rw [cumulativeIncidence_def, intervalIntegral.integral_const]
  norm_num

end Papers.arxiv_2502_21033
