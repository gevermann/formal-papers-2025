module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphanie M. C. Abo, Ruth E. Baker,
   "Survival and invasion dynamics in cell populations: an analytical framework for threshold
   behaviour in nonlinear age-structured models", arXiv:2511.17279 (v1),
   https://arxiv.org/abs/2511.17279. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Age-Structured Transport-Renewal Framework and Moment Reduction

Formalization of Section 2 (`sec:framework`, `sec:reduction`) and Supplementary Materials
Sections SM1–SM2 of Abo & Baker (`arXiv:2511.17279v1`):

- Model cases 1, 1b, 2, 3, 4, and 5 (Table 1 and Table SM1) with age- and density-dependent
  division and death rates `β(a, P)` and `μ(a, P)`.
- Age-weighted population moments `P`, `C`, `D`, `I₀`, `I₁`, `I₂` (Equations (2.1), (2.7), (2.11))
  and case-dependent renewal boundary flux `B` (Equation (2.10), (SM1.9)).
- Lemma 1 (`lem:class1`, Equations (2.5)–(2.6)): exact reduction to a reaction-diffusion / logistic
  equation when rates depend only on total population density `P`.
- General integro-differential moment reduction (Equations (2.4), (2.8), (2.9), (SM1.10)–(SM1.12))
  and specialized moment hierarchies for Cases 2, 3, 4, and 5.
- Proposition SM2.1: barrier invariance `P(t) ≤ 1` in the non-spatial regime and sharp upper
  bounds on `C`, `D`, and `Iₖ`.
-/

open MeasureTheory Set Filter Real
open scoped Topology Laplacian

public section

namespace Papers.arxiv_2511_17279

/-- The six division-and-death rate regimes analysed in Table 1, Section 5.3, and Table SM1. -/
inductive ModelCase : Type
  | case1
  | case1b
  | case2
  | case3
  | case4
  | case5
  deriving DecidableEq, Repr

/-- Rate parameters `(β, μ, α, γ)` shared across the model cases (`α` is unused in Cases 1/1b;
`γ` applies only to Case 5). -/
structure CaseParams : Type where
  /-- Baseline proliferation rate `β > 0`. -/
  β : ℝ
  /-- Baseline mortality rate `μ > 0`. -/
  μ : ℝ
  /-- Age-decay / maturation-rate parameter `α > 0`. -/
  α : ℝ
  /-- Age-dependent mortality modulation `γ > 0` in Case 5. -/
  γ : ℝ

/-- Death rate `μ(a, P)` as a function of cell age `a ≥ 0` and total population density `P`
(Table 1 and Table SM1). -/
@[expose] noncomputable def deathRate (c : ModelCase) (p : CaseParams) (a P : ℝ) : ℝ :=
  match c with
  | .case1 => p.μ
  | .case1b => p.μ * P
  | .case2 => p.μ
  | .case3 => p.μ
  | .case4 => p.μ * P
  | .case5 => (p.μ - p.γ * a * Real.exp (-p.α * a)) * P

/-- Division rate `β(a, P)` as a function of cell age `a ≥ 0` and total population density `P`
(Table 1 and Table SM1). -/
@[expose] noncomputable def divisionRate (c : ModelCase) (p : CaseParams) (a P : ℝ) : ℝ :=
  match c with
  | .case1 => p.β * (1 - P)
  | .case1b => p.β * (1 - P)
  | .case2 => p.β * Real.exp (-p.α * a) * (1 - P)
  | .case3 => p.β * a * Real.exp (-p.α * a) * (1 - P)
  | .case4 => p.β * a * Real.exp (-p.α * a) * (1 - P)
  | .case5 => p.β * a * Real.exp (-p.α * a) * (1 - P)

@[simp] lemma deathRate_case1 (p : CaseParams) (a P : ℝ) :
    deathRate .case1 p a P = p.μ := rfl

@[simp] lemma deathRate_case1b (p : CaseParams) (a P : ℝ) :
    deathRate .case1b p a P = p.μ * P := rfl

@[simp] lemma deathRate_case2 (p : CaseParams) (a P : ℝ) :
    deathRate .case2 p a P = p.μ := rfl

@[simp] lemma deathRate_case3 (p : CaseParams) (a P : ℝ) :
    deathRate .case3 p a P = p.μ := rfl

@[simp] lemma deathRate_case4 (p : CaseParams) (a P : ℝ) :
    deathRate .case4 p a P = p.μ * P := rfl

@[simp] lemma deathRate_case5 (p : CaseParams) (a P : ℝ) :
    deathRate .case5 p a P = (p.μ - p.γ * a * Real.exp (-p.α * a)) * P := rfl

@[simp] lemma divisionRate_case1 (p : CaseParams) (a P : ℝ) :
    divisionRate .case1 p a P = p.β * (1 - P) := rfl

@[simp] lemma divisionRate_case1b (p : CaseParams) (a P : ℝ) :
    divisionRate .case1b p a P = p.β * (1 - P) := rfl

@[simp] lemma divisionRate_case2 (p : CaseParams) (a P : ℝ) :
    divisionRate .case2 p a P = p.β * Real.exp (-p.α * a) * (1 - P) := rfl

@[simp] lemma divisionRate_case3 (p : CaseParams) (a P : ℝ) :
    divisionRate .case3 p a P = p.β * a * Real.exp (-p.α * a) * (1 - P) := rfl

@[simp] lemma divisionRate_case4 (p : CaseParams) (a P : ℝ) :
    divisionRate .case4 p a P = p.β * a * Real.exp (-p.α * a) * (1 - P) := rfl

@[simp] lemma divisionRate_case5 (p : CaseParams) (a P : ℝ) :
    divisionRate .case5 p a P = p.β * a * Real.exp (-p.α * a) * (1 - P) := rfl

/-- Total population `P = ∫₀^∞ u(a) da` (Equation (2.1)). -/
@[expose] noncomputable def totalPopulation (u : ℝ → ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), u a

lemma totalPopulation_def (u : ℝ → ℝ) :
    totalPopulation u = ∫ a in Ioi (0 : ℝ), u a := rfl

/-- First exponential age-weighted moment `C(α) = ∫₀^∞ e^{-α a} u(a) da` (Equation (2.7)). -/
@[expose] noncomputable def momentC (α : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), Real.exp (-α * a) * u a

lemma momentC_def (α : ℝ) (u : ℝ → ℝ) :
    momentC α u = ∫ a in Ioi (0 : ℝ), Real.exp (-α * a) * u a := rfl

/-- Age-linear exponential moment `D(α) = ∫₀^∞ a e^{-α a} u(a) da` (Equation (2.7)). -/
@[expose] noncomputable def momentD (α : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), a * Real.exp (-α * a) * u a

lemma momentD_def (α : ℝ) (u : ℝ → ℝ) :
    momentD α u = ∫ a in Ioi (0 : ℝ), a * Real.exp (-α * a) * u a := rfl

/-- Higher-order moment `Iₖ(α) = ∫₀^∞ aᵏ e^{-2α a} u(a) da` (Equation (2.11)). -/
@[expose] noncomputable def higherMoment (k : ℕ) (α : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), a ^ k * Real.exp (-2 * α * a) * u a

lemma higherMoment_def (k : ℕ) (α : ℝ) (u : ℝ → ℝ) :
    higherMoment k α u = ∫ a in Ioi (0 : ℝ), a ^ k * Real.exp (-2 * α * a) * u a := rfl

/-- Case-dependent boundary renewal flux `B` (Equation (2.10), (SM1.9)). -/
@[expose] noncomputable def renewalFluxCase (c : ModelCase) (p : CaseParams) (u : ℝ → ℝ) : ℝ :=
  let P := totalPopulation u
  match c with
  | .case1 | .case1b => 2 * p.β * (1 - P) * P
  | .case2 => 2 * p.β * (1 - P) * momentC p.α u
  | .case3 | .case4 | .case5 => 2 * p.β * (1 - P) * momentD p.α u

/-- The general renewal boundary integral `2 ∫₀^∞ β(a, P) u(a) da` equals `renewalFluxCase`
for every model case (Equation (2.10)). -/
theorem renewal_integral_eq_case (c : ModelCase) (p : CaseParams) (u : ℝ → ℝ) :
    2 * ∫ a in Ioi (0 : ℝ), divisionRate c p a (totalPopulation u) * u a =
      renewalFluxCase c p u := by
  set P := totalPopulation u
  cases c with
  | case1 | case1b =>
    simp only [renewalFluxCase, divisionRate_case1, divisionRate_case1b]
    rw [show (∫ a in Ioi (0 : ℝ), p.β * (1 - P) * u a) =
        (p.β * (1 - P)) * ∫ a in Ioi (0 : ℝ), u a by
      simpa [mul_assoc] using integral_const_mul (p.β * (1 - P)) u]
    rw [← totalPopulation_def]
    ring
  | case2 =>
    simp only [renewalFluxCase, divisionRate_case2]
    have h1 : (∫ a in Ioi (0 : ℝ), p.β * Real.exp (-p.α * a) * (1 - P) * u a) =
        (p.β * (1 - P)) * ∫ a in Ioi (0 : ℝ), Real.exp (-p.α * a) * u a := by
      rw [← integral_const_mul]
      congr 1; ext a; ring
    rw [h1, ← momentC_def]
    ring
  | case3 | case4 | case5 =>
    simp only [renewalFluxCase, divisionRate_case3, divisionRate_case4, divisionRate_case5]
    have h1 : (∫ a in Ioi (0 : ℝ), p.β * a * Real.exp (-p.α * a) * (1 - P) * u a) =
        (p.β * (1 - P)) * ∫ a in Ioi (0 : ℝ), a * Real.exp (-p.α * a) * u a := by
      rw [← integral_const_mul]
      congr 1; ext a; ring
    rw [h1, ← momentD_def]
    ring

/-- Spatial Laplacian commutes with the improper age integral `P(y, t) = ∫₀^∞ u(a, y, t) da`
under dominated differentiation on an open neighborhood `s` of `x`. -/
theorem laplacian_totalPopulation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : ℝ → E → ℝ → ℝ} {x : E} {t : ℝ} {s : Set E}
    {bound₁ bound₂ : ℝ → ℝ}
    (hs : IsOpen s) (hx : x ∈ s)
    (hu_int : ∀ y ∈ s, IntegrableOn (fun a => u a y t) (Ioi 0))
    (hu_diff₁ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s, DifferentiableAt ℝ (fun z => u a z t) y)
    (hu_diff₂ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s,
      DifferentiableAt ℝ (fderiv ℝ (fun z => u a z t)) y)
    (hfderiv₁_meas : ∀ y ∈ s,
      AEStronglyMeasurable (fun a => fderiv ℝ (fun z => u a z t) y) (volume.restrict (Ioi 0)))
    (hfderiv₂_meas : AEStronglyMeasurable
      (fun a => fderiv ℝ (fderiv ℝ (fun z => u a z t)) x) (volume.restrict (Ioi 0)))
    (hbound₁ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s, ‖fderiv ℝ (fun z => u a z t) y‖ ≤ bound₁ a)
    (hbound₁_int : IntegrableOn bound₁ (Ioi 0))
    (hbound₂ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s,
      ‖fderiv ℝ (fderiv ℝ (fun z => u a z t)) y‖ ≤ bound₂ a)
    (hbound₂_int : IntegrableOn bound₂ (Ioi 0)) :
    IntegrableOn (fun a => Δ (fun y => u a y t) x) (Ioi 0) ∧
      Δ (fun y => totalPopulation (fun a => u a y t)) x =
        ∫ a in Ioi (0 : ℝ), Δ (fun y => u a y t) x := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let P : E → ℝ := fun y => totalPopulation (fun a => u a y t)
  let F₁ : E → ℝ → (E →L[ℝ] ℝ) := fun y a => fderiv ℝ (fun z => u a z t) y
  let F₂ : E → ℝ → (E →L[ℝ] E →L[ℝ] ℝ) := fun y a => fderiv ℝ (fderiv ℝ (fun z => u a z t)) y
  have hF₁_deriv : ∀ y ∈ s, HasFDerivAt P (∫ a, F₁ y a ∂μ₀) y := by
    intro y hy
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (hs.mem_nhds hy) ?_ (hu_int y hy)
      (hfderiv₁_meas y hy) ?_ hbound₁_int ?_
    · exact eventually_of_mem (hs.mem_nhds hy) fun z hz => (hu_int z hz).aestronglyMeasurable
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha z hz => hbound₁ a ha z hz
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha z hz =>
        (hu_diff₁ a ha z hz).hasFDerivAt
  have hF₁_eq : ∀ y ∈ s, fderiv ℝ P y = ∫ a, F₁ y a ∂μ₀ :=
    fun y hy => (hF₁_deriv y hy).fderiv
  have hF₁_int : Integrable (F₁ x) μ₀ := by
    refine hbound₁_int.mono' (hfderiv₁_meas x hx) ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha => hbound₁ a ha x hx
  have hF₂_deriv_int : HasFDerivAt (fun y => ∫ a, F₁ y a ∂μ₀) (∫ a, F₂ x a ∂μ₀) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (hs.mem_nhds hx) ?_ hF₁_int
      hfderiv₂_meas ?_ hbound₂_int ?_
    · exact eventually_of_mem (hs.mem_nhds hx) fun y hy => hfderiv₁_meas y hy
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha y hy => hbound₂ a ha y hy
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha y hy =>
        (hu_diff₂ a ha y hy).hasFDerivAt
  have hF₂_deriv : HasFDerivAt (fderiv ℝ P) (∫ a, F₂ x a ∂μ₀) x := by
    refine hF₂_deriv_int.congr_of_eventuallyEq ?_
    exact eventually_of_mem (hs.mem_nhds hx) fun y hy => hF₁_eq y hy
  have hF₂_eq : fderiv ℝ (fderiv ℝ P) x = ∫ a, F₂ x a ∂μ₀ := hF₂_deriv.fderiv
  have hF₂_int := hbound₂_int.mono' (f := F₂ x) hfderiv₂_meas
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha => hbound₂ a ha x hx)
  let b := stdOrthonormalBasis ℝ E
  have h_comp_int : ∀ i, Integrable (fun a => F₂ x a (b i) (b i)) μ₀ := fun i =>
    (hF₂_int.apply_continuousLinearMap (b i)).apply_continuousLinearMap (b i)
  have h_lap_eq : ∀ a, Δ (fun y => u a y t) x = ∑ i, F₂ x a (b i) (b i) := by
    intro a
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    rfl
  refine ⟨?_, ?_⟩
  · change Integrable (fun a => Δ (fun y => u a y t) x) μ₀
    simp_rw [h_lap_eq]
    exact integrable_finsetSum Finset.univ fun i _ => h_comp_int i
  · calc
      Δ P x = ∑ i, iteratedFDeriv ℝ 2 P x ![b i, b i] := by
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      _ = ∑ i, fderiv ℝ (fderiv ℝ P) x (b i) (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
        rfl
      _ = ∑ i, (∫ a, F₂ x a ∂μ₀) (b i) (b i) := by rw [hF₂_eq]
      _ = ∑ i, ∫ a, F₂ x a (b i) (b i) ∂μ₀ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ContinuousLinearMap.integral_apply hF₂_int (b i),
          ContinuousLinearMap.integral_apply (hF₂_int.apply_continuousLinearMap (b i)) (b i)]
      _ = ∫ a, (∑ i, F₂ x a (b i) (b i)) ∂μ₀ := by
        rw [← integral_finsetSum Finset.univ fun i _ => h_comp_int i]
      _ = ∫ a in Ioi (0 : ℝ), Δ (fun y => u a y t) x := by
        simp_rw [← h_lap_eq]
        rfl

/-- **Lemma 1 (`lem:class1`, Equations (2.5)–(2.6))**: When division and death rates depend only on
the total population density `P`, the transport-renewal PDE closes in terms of `P` alone as
`∂ₜ P = κ ΔP + [β(P) - μ(P)] P`. -/
theorem lemma1_density_closure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μP βP : ℝ → ℝ} {u : ℝ → E → ℝ → ℝ}
    {da_u : ℝ → ℝ} {dt_u : ℝ → ℝ → ℝ} {x : E} {t κ : ℝ} {s : Set E} {Iₜ : Set ℝ}
    {bound₁ bound₂ boundₜ : ℝ → ℝ}
    (hs : IsOpen s) (hx : x ∈ s)
    (hu_int : ∀ y ∈ s, IntegrableOn (fun a => u a y t) (Ioi 0))
    (hu_diff₁ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s, DifferentiableAt ℝ (fun z => u a z t) y)
    (hu_diff₂ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s,
      DifferentiableAt ℝ (fderiv ℝ (fun z => u a z t)) y)
    (hfderiv₁_meas : ∀ y ∈ s,
      AEStronglyMeasurable (fun a => fderiv ℝ (fun z => u a z t) y) (volume.restrict (Ioi 0)))
    (hfderiv₂_meas : AEStronglyMeasurable
      (fun a => fderiv ℝ (fderiv ℝ (fun z => u a z t)) x) (volume.restrict (Ioi 0)))
    (hbound₁ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s, ‖fderiv ℝ (fun z => u a z t) y‖ ≤ bound₁ a)
    (hbound₁_int : IntegrableOn bound₁ (Ioi 0))
    (hbound₂ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s,
      ‖fderiv ℝ (fderiv ℝ (fun z => u a z t)) y‖ ≤ bound₂ a)
    (hbound₂_int : IntegrableOn bound₂ (Ioi 0))
    (hIₜ : Iₜ ∈ 𝓝 t)
    (hu_t_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun a => u a x τ) (volume.restrict (Ioi 0)))
    (hdt_meas : AEStronglyMeasurable (fun a => dt_u a t) (volume.restrict (Ioi 0)))
    (hdt_bound : ∀ a ∈ Ioi (0 : ℝ), ∀ τ ∈ Iₜ, ‖dt_u a τ‖ ≤ boundₜ a)
    (hboundₜ_int : IntegrableOn boundₜ (Ioi 0))
    (hdt_deriv : ∀ a ∈ Ioi (0 : ℝ), ∀ τ ∈ Iₜ, HasDerivAt (fun τ' => u a x τ') (dt_u a τ) τ)
    (hda_deriv : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt (fun α => u α x t) (da_u a) a)
    (ha_cont0 : ContinuousWithinAt (fun a => u a x t) (Ici 0) 0)
    (hda_int : IntegrableOn da_u (Ioi 0))
    (ha_tend : Tendsto (fun a => u a x t) atTop (𝓝 0))
    (hpde : ∀ a ∈ Ioi (0 : ℝ), dt_u a t + da_u a =
      κ * Δ (fun y => u a y t) x -
        (μP (totalPopulation (fun a => u a x t)) +
          βP (totalPopulation (fun a => u a x t))) * u a x t)
    (h_renew : u 0 x t =
      2 * ∫ a in Ioi (0 : ℝ), βP (totalPopulation (fun a => u a x t)) * u a x t) :
    HasDerivAt (fun τ => totalPopulation (fun a => u a x τ))
      (κ * Δ (fun y => totalPopulation (fun a => u a y t)) x +
        (βP (totalPopulation (fun a => u a x t)) -
          μP (totalPopulation (fun a => u a x t))) *
          totalPopulation (fun a => u a x t)) t := by
  have hdt : IntegrableOn (fun a => dt_u a t) (Ioi 0) ∧
      HasDerivAt (fun τ => totalPopulation (fun a => u a x τ))
        (∫ a in Ioi (0 : ℝ), dt_u a t) t := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun τ a => dt_u a τ)
      hIₜ hu_t_meas (hu_int x hx) hdt_meas ?_ hboundₜ_int ?_
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha τ hτ => hdt_bound a ha τ hτ
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha τ hτ => hdt_deriv a ha τ hτ
  have hda : ∫ a in Ioi (0 : ℝ), da_u a = -u 0 x t := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto ha_cont0 hda_deriv hda_int ha_tend, zero_sub]
  have hlap := laplacian_totalPopulation hs hx hu_int hu_diff₁ hu_diff₂
    hfderiv₁_meas hfderiv₂_meas hbound₁ hbound₁_int hbound₂ hbound₂_int
  set P := totalPopulation (fun a => u a x t)
  have hP_int : (∫ a in Ioi (0 : ℝ), u a x t) = P := rfl
  have hpde_int : (∫ a in Ioi (0 : ℝ), (dt_u a t + da_u a)) =
      ∫ a in Ioi (0 : ℝ), (κ * Δ (fun y => u a y t) x - (μP P + βP P) * u a x t) :=
    setIntegral_congr_fun measurableSet_Ioi fun a ha => hpde a ha
  rw [integral_add hdt.1 hda_int, hda,
    integral_sub (hlap.1.const_mul κ) ((hu_int x hx).const_mul (μP P + βP P)),
    integral_const_mul, integral_const_mul, ← hlap.2, hP_int] at hpde_int
  rw [integral_const_mul, hP_int] at h_renew
  have h_rate : ∫ a in Ioi (0 : ℝ), dt_u a t =
      κ * Δ (fun y => totalPopulation (fun a => u a y t)) x + (βP P - μP P) * P := by
    linarith
  rw [← h_rate]
  exact hdt.2

/-- **Lemma 1, affine logistic specialisation (Equation (2.6))**: For `β(P) = β₀ - β₁ P` and
`μ(P) = μ₀ + μ₁ P`, `P` satisfies `∂ₜ P = κ ΔP + [(β₀ - μ₀) - (β₁ + μ₁) P] P`, and when
`β₁ + μ₁ > 0`, the carrying capacity `K = (β₀ - μ₀) / (β₁ + μ₁)` is positive iff `β₀ > μ₀`. -/
theorem lemma1_affine_logistic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {β₀ β₁ μ₀ μ₁ : ℝ} {u : ℝ → E → ℝ → ℝ}
    {da_u : ℝ → ℝ} {dt_u : ℝ → ℝ → ℝ} {x : E} {t κ : ℝ} {s : Set E} {Iₜ : Set ℝ}
    {bound₁ bound₂ boundₜ : ℝ → ℝ}
    (hs : IsOpen s) (hx : x ∈ s)
    (hu_int : ∀ y ∈ s, IntegrableOn (fun a => u a y t) (Ioi 0))
    (hu_diff₁ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s, DifferentiableAt ℝ (fun z => u a z t) y)
    (hu_diff₂ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s,
      DifferentiableAt ℝ (fderiv ℝ (fun z => u a z t)) y)
    (hfderiv₁_meas : ∀ y ∈ s,
      AEStronglyMeasurable (fun a => fderiv ℝ (fun z => u a z t) y) (volume.restrict (Ioi 0)))
    (hfderiv₂_meas : AEStronglyMeasurable
      (fun a => fderiv ℝ (fderiv ℝ (fun z => u a z t)) x) (volume.restrict (Ioi 0)))
    (hbound₁ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s, ‖fderiv ℝ (fun z => u a z t) y‖ ≤ bound₁ a)
    (hbound₁_int : IntegrableOn bound₁ (Ioi 0))
    (hbound₂ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s,
      ‖fderiv ℝ (fderiv ℝ (fun z => u a z t)) y‖ ≤ bound₂ a)
    (hbound₂_int : IntegrableOn bound₂ (Ioi 0))
    (hIₜ : Iₜ ∈ 𝓝 t)
    (hu_t_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun a => u a x τ) (volume.restrict (Ioi 0)))
    (hdt_meas : AEStronglyMeasurable (fun a => dt_u a t) (volume.restrict (Ioi 0)))
    (hdt_bound : ∀ a ∈ Ioi (0 : ℝ), ∀ τ ∈ Iₜ, ‖dt_u a τ‖ ≤ boundₜ a)
    (hboundₜ_int : IntegrableOn boundₜ (Ioi 0))
    (hdt_deriv : ∀ a ∈ Ioi (0 : ℝ), ∀ τ ∈ Iₜ, HasDerivAt (fun τ' => u a x τ') (dt_u a τ) τ)
    (hda_deriv : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt (fun α => u α x t) (da_u a) a)
    (ha_cont0 : ContinuousWithinAt (fun a => u a x t) (Ici 0) 0)
    (hda_int : IntegrableOn da_u (Ioi 0))
    (ha_tend : Tendsto (fun a => u a x t) atTop (𝓝 0))
    (hpde : ∀ a ∈ Ioi (0 : ℝ), dt_u a t + da_u a =
      κ * Δ (fun y => u a y t) x -
        ((μ₀ + μ₁ * totalPopulation (fun a => u a x t)) +
          (β₀ - β₁ * totalPopulation (fun a => u a x t))) * u a x t)
    (h_renew : u 0 x t =
      2 * ∫ a in Ioi (0 : ℝ), (β₀ - β₁ * totalPopulation (fun a => u a x t)) * u a x t) :
    HasDerivAt (fun τ => totalPopulation (fun a => u a x τ))
      (κ * Δ (fun y => totalPopulation (fun a => u a y t)) x +
        ((β₀ - μ₀) - (β₁ + μ₁) * totalPopulation (fun a => u a x t)) *
          totalPopulation (fun a => u a x t)) t ∧
      (0 < β₁ + μ₁ → (0 < (β₀ - μ₀) / (β₁ + μ₁) ↔ μ₀ < β₀)) := by
  refine ⟨?_, fun hsum => ?_⟩
  · have h := lemma1_density_closure
      (μP := fun P => μ₀ + μ₁ * P) (βP := fun P => β₀ - β₁ * P)
      hs hx hu_int hu_diff₁ hu_diff₂ hfderiv₁_meas hfderiv₂_meas
      hbound₁ hbound₁_int hbound₂ hbound₂_int
      hIₜ hu_t_meas hdt_meas hdt_bound hboundₜ_int hdt_deriv
      hda_deriv ha_cont0 hda_int ha_tend hpde h_renew
    convert h using 2
    ring
  · rw [div_pos_iff_of_pos_right hsum, sub_pos]

/-- Integration by parts for `∫₀^∞ e^{-α a} u'(a) da = -u(0) + α C(α)` (Equation (2.8)). -/
theorem integral_Ioi_exp_neg_mul_deriv {α : ℝ} {u u' : ℝ → ℝ}
    (hu : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt u (u' a) a)
    (hcont : ContinuousWithinAt u (Ici 0) 0)
    (hint1 : IntegrableOn (fun a => (-α * Real.exp (-α * a)) * u a) (Ioi 0))
    (hint2 : IntegrableOn (fun a => Real.exp (-α * a) * u' a) (Ioi 0))
    (htend : Tendsto (fun a => Real.exp (-α * a) * u a) atTop (𝓝 0)) :
    ∫ a in Ioi (0 : ℝ), Real.exp (-α * a) * u' a = -u 0 + α * momentC α u := by
  have h1 : ∀ a ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => Real.exp (-α * s)) (-α * Real.exp (-α * a)) a := by
    intro a _
    simpa [mul_comm] using ((hasDerivAt_id a).const_mul (-α)).exp
  have hcont_exp : Continuous (fun s : ℝ => Real.exp (-α * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcont_prod : Tendsto ((fun s => Real.exp (-α * s)) * u) (𝓝[>] 0)
      (𝓝 ((fun s => Real.exp (-α * s)) 0 * u 0)) :=
    (hcont_exp.continuousWithinAt.mul hcont).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h_ibp := integral_Ioi_mul_deriv_eq_deriv_mul h1 hu hint2 hint1 hcont_prod htend
  have h0 : (fun s => Real.exp (-α * s)) 0 * u 0 = u 0 := by simp
  rw [h0] at h_ibp
  have h_eq : (∫ a in Ioi (0 : ℝ), (-α * Real.exp (-α * a)) * u a) = -α * momentC α u := by
    rw [momentC_def, ← integral_const_mul]
    congr 1; ext a; ring
  rw [h_eq] at h_ibp
  linarith

/-- Integration by parts for `∫₀^∞ a e^{-α a} u'(a) da = -C(α) + α D(α)` (Equation (2.9)). -/
theorem integral_Ioi_mul_exp_neg_mul_deriv {α : ℝ} {u u' : ℝ → ℝ}
    (hu : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt u (u' a) a)
    (hcont : ContinuousWithinAt u (Ici 0) 0)
    (hint1 : IntegrableOn (fun a => ((1 - α * a) * Real.exp (-α * a)) * u a) (Ioi 0))
    (hint2 : IntegrableOn (fun a => (a * Real.exp (-α * a)) * u' a) (Ioi 0))
    (hC : IntegrableOn (fun a => Real.exp (-α * a) * u a) (Ioi 0))
    (hD : IntegrableOn (fun a => a * Real.exp (-α * a) * u a) (Ioi 0))
    (htend : Tendsto (fun a => (a * Real.exp (-α * a)) * u a) atTop (𝓝 0)) :
    ∫ a in Ioi (0 : ℝ), (a * Real.exp (-α * a)) * u' a = -momentC α u + α * momentD α u := by
  have h1 : ∀ a ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => s * Real.exp (-α * s)) ((1 - α * a) * Real.exp (-α * a)) a := by
    intro a _
    have hexp : HasDerivAt (fun s => Real.exp (-α * s)) (-α * Real.exp (-α * a)) a := by
      simpa [mul_comm] using ((hasDerivAt_id a).const_mul (-α)).exp
    have hmul : HasDerivAt (fun s => s * Real.exp (-α * s))
        (1 * Real.exp (-α * a) + a * (-α * Real.exp (-α * a))) a :=
      (hasDerivAt_id a).mul hexp
    convert hmul using 1
    ring
  have hcont_left : Continuous (fun s : ℝ => s * Real.exp (-α * s)) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hcont_prod : Tendsto ((fun s => s * Real.exp (-α * s)) * u) (𝓝[>] 0)
      (𝓝 ((fun s => s * Real.exp (-α * s)) 0 * u 0)) :=
    (hcont_left.continuousWithinAt.mul hcont).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h_ibp := integral_Ioi_mul_deriv_eq_deriv_mul h1 hu hint2 hint1 hcont_prod htend
  have h0 : (fun s => s * Real.exp (-α * s)) 0 * u 0 = 0 := by simp
  rw [h0, zero_sub] at h_ibp
  have h_eq : (∫ a in Ioi (0 : ℝ), ((1 - α * a) * Real.exp (-α * a)) * u a) =
      momentC α u - α * momentD α u := by
    rw [momentC_def, momentD_def, ← integral_const_mul, ← integral_sub hC (hD.const_mul α)]
    congr 1; ext a; ring
  rw [h_eq] at h_ibp
  linarith

/-- Pointwise bound `a e^{-α a} ≤ (α e)⁻¹` for `a ≥ 0` and `α > 0` (Proposition SM2.1). -/
lemma mul_exp_neg_le {α a : ℝ} (hα : 0 < α) :
    a * Real.exp (-α * a) ≤ (α * Real.exp 1)⁻¹ := by
  have h1 : α * a ≤ Real.exp (α * a - 1) := by
    linarith [add_one_le_exp (α * a - 1)]
  have hexp : Real.exp (α * a - 1) = Real.exp (α * a) * (Real.exp 1)⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  rw [hexp] at h1
  have h2 : (α * a) * Real.exp (-α * a) ≤
      (Real.exp (α * a) * (Real.exp 1)⁻¹) * Real.exp (-α * a) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  have hcancel : (Real.exp (α * a) * (Real.exp 1)⁻¹) * Real.exp (-α * a) = (Real.exp 1)⁻¹ := by
    calc
      (Real.exp (α * a) * (Real.exp 1)⁻¹) * Real.exp (-α * a)
          = (Real.exp (α * a) * Real.exp (-α * a)) * (Real.exp 1)⁻¹ := by ring
      _ = Real.exp (α * a + -α * a) * (Real.exp 1)⁻¹ := by rw [← Real.exp_add]
      _ = (Real.exp 1)⁻¹ := by simp
  rw [hcancel] at h2
  have h3 : a * Real.exp (-α * a) ≤ (Real.exp 1)⁻¹ / α := by
    rw [le_div_iff₀ hα]
    linarith
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h3

/-- Pointwise bound `aᵏ e^{-2α a} ≤ (k / (2α e))ᵏ` for `k ≥ 1`, `a ≥ 0`, `α > 0`
(Proposition SM2.1). -/
lemma pow_mul_exp_neg_two_le {k : ℕ} (hk : 1 ≤ k) {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    a ^ k * Real.exp (-2 * α * a) ≤ (k / (2 * α * Real.exp 1)) ^ k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
  have hα' : 0 < 2 * α / k := div_pos (by linarith) hkpos
  have hbase := mul_exp_neg_le hα' (a := a)
  have hinv : ((2 * α / k) * Real.exp 1)⁻¹ = k / (2 * α * Real.exp 1) := by
    field_simp
  rw [hinv] at hbase
  have hpow := pow_le_pow_left₀ (mul_nonneg ha (Real.exp_nonneg _)) hbase k
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hexp_arg : (k : ℝ) * (-(2 * α / k) * a) = -2 * α * a := by
    field_simp
  rwa [hexp_arg] at hpow

/-- **Proposition SM2.1(ii)**: Pointwise and integral upper bounds on the age-weighted moments
`C(α)`, `D(α)`, and `Iₖ(α)` in terms of the total population `P` for any non-negative
integrable age density `u`. -/
theorem prop_sm2_1_moment_bounds {α : ℝ} (hα : 0 < α) {u : ℝ → ℝ}
    (hu_nonneg : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ u a)
    (hu : IntegrableOn u (Ioi 0))
    (hC : IntegrableOn (fun a => Real.exp (-α * a) * u a) (Ioi 0))
    (hD : IntegrableOn (fun a => a * Real.exp (-α * a) * u a) (Ioi 0)) :
    0 ≤ momentC α u ∧ momentC α u ≤ totalPopulation u ∧
    0 ≤ momentD α u ∧ momentD α u ≤ totalPopulation u / (α * Real.exp 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [momentC_def]
    refine setIntegral_nonneg measurableSet_Ioi fun a ha => ?_
    exact mul_nonneg (Real.exp_nonneg _) (hu_nonneg a ha)
  · rw [momentC_def, totalPopulation_def]
    refine setIntegral_mono_on hC hu measurableSet_Ioi fun a ha => ?_
    have hexp1 : Real.exp (-α * a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ha.out])
    exact mul_le_of_le_one_left (hu_nonneg a ha) hexp1
  · rw [momentD_def]
    refine setIntegral_nonneg measurableSet_Ioi fun a ha => ?_
    exact mul_nonneg (mul_nonneg ha.out.le (Real.exp_nonneg _)) (hu_nonneg a ha)
  · rw [momentD_def, totalPopulation_def, div_eq_inv_mul, ← integral_const_mul]
    refine setIntegral_mono_on hD (hu.const_mul _) measurableSet_Ioi fun a ha => ?_
    exact mul_le_mul_of_nonneg_right (mul_exp_neg_le hα) (hu_nonneg a ha)

/-- **Proposition SM2.1(ii), higher moments**: For every `k ≥ 1`, `0 ≤ Iₖ(α) ≤ (k/(2αe))ᵏ P`. -/
theorem prop_sm2_1_higher_moment_bounds {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) {u : ℝ → ℝ}
    (hu_nonneg : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ u a)
    (hu : IntegrableOn u (Ioi 0))
    (hIk : IntegrableOn (fun a => a ^ k * Real.exp (-2 * α * a) * u a) (Ioi 0)) :
    0 ≤ higherMoment k α u ∧
      higherMoment k α u ≤ (k / (2 * α * Real.exp 1)) ^ k * totalPopulation u := by
  refine ⟨?_, ?_⟩
  · rw [higherMoment_def]
    refine setIntegral_nonneg measurableSet_Ioi fun a ha => ?_
    exact mul_nonneg (mul_nonneg (pow_nonneg ha.out.le k) (Real.exp_nonneg _)) (hu_nonneg a ha)
  · rw [higherMoment_def, totalPopulation_def, ← integral_const_mul]
    refine setIntegral_mono_on hIk (hu.const_mul _) measurableSet_Ioi fun a ha => ?_
    exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_two_le hk hα ha.out.le) (hu_nonneg a ha)

private lemma barrier_le_of_nonpos_deriv {P P' : ℝ → ℝ}
    (hcont : ContinuousOn P (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt P (P' t) t)
    (h0 : P 0 ≤ 1)
    (hnonpos : ∀ t ∈ Ioi (0 : ℝ), 1 < P t → P' t ≤ 0) :
    ∀ t ∈ Ici (0 : ℝ), P t ≤ 1 := by
  intro t ht
  by_contra hgt
  have hgt' : 1 < P t := not_le.mp hgt
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h => by
    subst h
    linarith
  let S : Set ℝ := Icc 0 t ∩ P ⁻¹' Iic 1
  have hS_closed : IsClosed S :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht_pos.le⟩, h0⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
  let s₀ := sSup S
  have hs₀ : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_nonneg : 0 ≤ s₀ := hs₀.1.1
  have hs₀_le : s₀ ≤ t := hs₀.1.2
  have hPs₀ : P s₀ ≤ 1 := hs₀.2
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_le fun h => by
    rw [h] at hPs₀
    linarith
  have hcont_sub : ContinuousOn P (Icc s₀ t) :=
    hcont.mono fun z hz => hs₀_nonneg.trans hz.1
  have hderiv_sub : ∀ z ∈ Ioo s₀ t, HasDerivAt P (P' z) z :=
    fun z hz => hderiv z (lt_of_le_of_lt hs₀_nonneg hz.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope P P' hs₀_lt hcont_sub hderiv_sub
  have hc_mem : c ∈ Icc 0 t := ⟨hs₀_nonneg.trans hc.1.le, hc.2.le⟩
  have hPc : 1 < P c := not_le.mp fun hle => hc.1.not_ge (le_csSup hS_bdd ⟨hc_mem, hle⟩)
  have hPc' : P' c ≤ 0 := hnonpos c (lt_of_le_of_lt hs₀_nonneg hc.1) hPc
  have hsub_pos : 0 < t - s₀ := sub_pos.mpr hs₀_lt
  have hnum_pos : 0 < P t - P s₀ := by linarith
  have hslope_pos : 0 < (P t - P s₀) / (t - s₀) := div_pos hnum_pos hsub_pos
  linarith

/-- **Proposition SM2.1(i)**: In the non-spatial regime (`κ = 0`), along any solution `u(a, t)` of
the transport-renewal PDE with initial population `P(0) ≤ 1`, nonnegative `β₀`, and nonnegative
death rate `μ(a, P)` whenever `P > 1`, the total population satisfies `P(t) ≤ 1` for all
`t ≥ 0`. -/
theorem prop_sm2_1_population_barrier {μ : ℝ → ℝ → ℝ} {β₀ : ℝ → ℝ}
    {u da_u dt_u : ℝ → ℝ → ℝ}
    (hP0 : totalPopulation (fun a => u a 0) ≤ 1)
    (hu_nonneg : ∀ t ∈ Ici (0 : ℝ), ∀ a ∈ Ioi (0 : ℝ), 0 ≤ u a t)
    (hβ₀ : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ β₀ a)
    (hμ : ∀ t ∈ Ioi (0 : ℝ), 1 < totalPopulation (fun a => u a t) →
      ∀ a ∈ Ioi (0 : ℝ), 0 ≤ μ a (totalPopulation (fun a => u a t)))
    (hu_int : ∀ t ∈ Ici (0 : ℝ), IntegrableOn (fun a => u a t) (Ioi 0))
    (hβ₀_int : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (fun a => β₀ a * u a t) (Ioi 0))
    (hμ_int : ∀ t ∈ Ioi (0 : ℝ),
      IntegrableOn (fun a => μ a (totalPopulation (fun a => u a t)) * u a t) (Ioi 0))
    (hu0_cont : ∀ a ∈ Ioi (0 : ℝ), ContinuousWithinAt (fun s => u a s) (Ici 0) 0)
    (hu0_bound : ∃ δ > 0, ∃ bound₀ : ℝ → ℝ, IntegrableOn bound₀ (Ioi 0) ∧
      ∀ a ∈ Ioi (0 : ℝ), ∀ s ∈ Ico 0 δ, ‖u a s‖ ≤ bound₀ a)
    (ht_diff : ∀ t ∈ Ioi (0 : ℝ), ∃ Iₜ ∈ 𝓝 t, ∃ boundₜ : ℝ → ℝ,
      IntegrableOn boundₜ (Ioi 0) ∧
      AEStronglyMeasurable (fun a => dt_u a t) (volume.restrict (Ioi 0)) ∧
      (∀ a ∈ Ioi (0 : ℝ), ∀ s ∈ Iₜ, ‖dt_u a s‖ ≤ boundₜ a) ∧
      (∀ a ∈ Ioi (0 : ℝ), ∀ s ∈ Iₜ, HasDerivAt (fun τ => u a τ) (dt_u a s) s))
    (ha_diff : ∀ t ∈ Ioi (0 : ℝ), ∀ a ∈ Ioi (0 : ℝ),
      HasDerivAt (fun α => u α t) (da_u a t) a)
    (ha_cont0 : ∀ t ∈ Ioi (0 : ℝ), ContinuousWithinAt (fun a => u a t) (Ici 0) 0)
    (ha_int : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (fun a => da_u a t) (Ioi 0))
    (ha_tend : ∀ t ∈ Ioi (0 : ℝ), Tendsto (fun a => u a t) atTop (𝓝 0))
    (hpde : ∀ t ∈ Ioi (0 : ℝ), ∀ a ∈ Ioi (0 : ℝ), dt_u a t + da_u a t =
      -(μ a (totalPopulation (fun a => u a t)) +
        β₀ a * (1 - totalPopulation (fun a => u a t))) * u a t)
    (hrenew : ∀ t ∈ Ioi (0 : ℝ), u 0 t =
      2 * ∫ a in Ioi (0 : ℝ),
        (β₀ a * (1 - totalPopulation (fun a => u a t))) * u a t) :
    ∀ t ∈ Ici (0 : ℝ), totalPopulation (fun a => u a t) ≤ 1 := by
  let P : ℝ → ℝ := fun t => totalPopulation (fun a => u a t)
  let P' : ℝ → ℝ := fun t => ∫ a in Ioi (0 : ℝ), dt_u a t
  have hP_deriv : ∀ t ∈ Ioi (0 : ℝ),
      IntegrableOn (fun a => dt_u a t) (Ioi 0) ∧ HasDerivAt P (P' t) t := by
    intro t ht
    obtain ⟨Iₜ, hIₜ, boundₜ, hboundₜ_int, hdt_meas, hdt_bound, hdt_deriv⟩ := ht_diff t ht
    have hF_meas : ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun a => u a s) (volume.restrict (Ioi 0)) :=
      eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs => (hu_int s hs.le).aestronglyMeasurable
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s a => dt_u a s)
      hIₜ hF_meas (hu_int t ht.le) hdt_meas ?_ hboundₜ_int ?_
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha s hs => hdt_bound a ha s hs
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha s hs => hdt_deriv a ha s hs
  have hP_cont0 : ContinuousWithinAt P (Ici 0) 0 := by
    obtain ⟨δ, hδ, bound₀, hbound₀_int, hbound₀⟩ := hu0_bound
    refine continuousWithinAt_of_dominated ?_ ?_ hbound₀_int ?_
    · exact eventually_mem_nhdsWithin.mono fun s hs => (hu_int s hs).aestronglyMeasurable
    · have hIco : Ico (0 : ℝ) δ ∈ 𝓝[Ici (0 : ℝ)] 0 :=
        mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, hδ, fun s hs => ⟨hs.2, hs.1⟩⟩
      refine eventually_of_mem hIco fun s hs => ?_
      exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha => hbound₀ a ha s hs
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha => hu0_cont a ha
  have hP_cont : ContinuousOn P (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hP_cont0
    · exact (hP_deriv t ht_pos).2.continuousAt.continuousWithinAt
  have hP_nonpos : ∀ t ∈ Ioi (0 : ℝ), 1 < P t → P' t ≤ 0 := by
    intro t ht hPt
    have hda : ∫ a in Ioi (0 : ℝ), da_u a t = -u 0 t := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto (ha_cont0 t ht) (ha_diff t ht)
        (ha_int t ht) (ha_tend t ht), zero_sub]
    have hpde_int : (∫ a in Ioi (0 : ℝ), (dt_u a t + da_u a t)) =
        ∫ a in Ioi (0 : ℝ), (-(μ a (P t) * u a t) - (1 - P t) * (β₀ a * u a t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
      rw [hpde t ht a ha]
      ring
    have h_mu_int : IntegrableOn (fun a => -(μ a (P t) * u a t)) (Ioi 0) :=
      (hμ_int t ht).neg
    have h_beta_int : IntegrableOn (fun a => (1 - P t) * (β₀ a * u a t)) (Ioi 0) :=
      (hβ₀_int t ht).const_mul (1 - P t)
    rw [integral_add (hP_deriv t ht).1 (ha_int t ht), hda,
      integral_sub h_mu_int h_beta_int, integral_neg, integral_const_mul] at hpde_int
    have h_ren : u 0 t = 2 * (1 - P t) * ∫ a in Ioi (0 : ℝ), β₀ a * u a t := by
      rw [hrenew t ht]
      have h_eq : (fun a => (β₀ a * (1 - P t)) * u a t) =
          fun a => (1 - P t) * (β₀ a * u a t) := by
        ext a; ring
      rw [h_eq, integral_const_mul]
      ring
    have h_rate : P' t = (1 - P t) * (∫ a in Ioi (0 : ℝ), β₀ a * u a t) -
        ∫ a in Ioi (0 : ℝ), μ a (P t) * u a t := by
      change ∫ a in Ioi (0 : ℝ), dt_u a t = _
      linarith
    have hβ_int_nn : 0 ≤ ∫ a in Ioi (0 : ℝ), β₀ a * u a t :=
      setIntegral_nonneg measurableSet_Ioi fun a ha =>
        mul_nonneg (hβ₀ a ha) (hu_nonneg t ht.le a ha)
    have hμ_int_nn : 0 ≤ ∫ a in Ioi (0 : ℝ), μ a (P t) * u a t :=
      setIntegral_nonneg measurableSet_Ioi fun a ha =>
        mul_nonneg (hμ t ht hPt a ha) (hu_nonneg t ht.le a ha)
    have h_prod_np : (1 - P t) * (∫ a in Ioi (0 : ℝ), β₀ a * u a t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hβ_int_nn
    linarith
  exact barrier_le_of_nonpos_deriv hP_cont (fun t ht => (hP_deriv t ht).2) hP0 hP_nonpos

/-- **Proposition SM2.1(i)–(ii) combined along PDE trajectories**: Along any non-spatial
transport-renewal trajectory satisfying the hypotheses of `prop_sm2_1_population_barrier`, for
all `t ≥ 0`, `α > 0`, and `k ≥ 1`, `P(t) ≤ 1`, `0 ≤ C(α) ≤ 1`, `0 ≤ D(α) ≤ (α e)⁻¹`, and
`0 ≤ Iₖ(α) ≤ (k / (2α e))ᵏ`. -/
theorem prop_sm2_1_trajectory_moment_bounds {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α)
    {μ : ℝ → ℝ → ℝ} {β₀ : ℝ → ℝ} {u da_u dt_u : ℝ → ℝ → ℝ}
    (hP0 : totalPopulation (fun a => u a 0) ≤ 1)
    (hu_nonneg : ∀ t ∈ Ici (0 : ℝ), ∀ a ∈ Ioi (0 : ℝ), 0 ≤ u a t)
    (hβ₀ : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ β₀ a)
    (hμ : ∀ t ∈ Ioi (0 : ℝ), 1 < totalPopulation (fun a => u a t) →
      ∀ a ∈ Ioi (0 : ℝ), 0 ≤ μ a (totalPopulation (fun a => u a t)))
    (hu_int : ∀ t ∈ Ici (0 : ℝ), IntegrableOn (fun a => u a t) (Ioi 0))
    (hβ₀_int : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (fun a => β₀ a * u a t) (Ioi 0))
    (hμ_int : ∀ t ∈ Ioi (0 : ℝ),
      IntegrableOn (fun a => μ a (totalPopulation (fun a => u a t)) * u a t) (Ioi 0))
    (hu0_cont : ∀ a ∈ Ioi (0 : ℝ), ContinuousWithinAt (fun s => u a s) (Ici 0) 0)
    (hu0_bound : ∃ δ > 0, ∃ bound₀ : ℝ → ℝ, IntegrableOn bound₀ (Ioi 0) ∧
      ∀ a ∈ Ioi (0 : ℝ), ∀ s ∈ Ico 0 δ, ‖u a s‖ ≤ bound₀ a)
    (ht_diff : ∀ t ∈ Ioi (0 : ℝ), ∃ Iₜ ∈ 𝓝 t, ∃ boundₜ : ℝ → ℝ,
      IntegrableOn boundₜ (Ioi 0) ∧
      AEStronglyMeasurable (fun a => dt_u a t) (volume.restrict (Ioi 0)) ∧
      (∀ a ∈ Ioi (0 : ℝ), ∀ s ∈ Iₜ, ‖dt_u a s‖ ≤ boundₜ a) ∧
      (∀ a ∈ Ioi (0 : ℝ), ∀ s ∈ Iₜ, HasDerivAt (fun τ => u a τ) (dt_u a s) s))
    (ha_diff : ∀ t ∈ Ioi (0 : ℝ), ∀ a ∈ Ioi (0 : ℝ),
      HasDerivAt (fun α => u α t) (da_u a t) a)
    (ha_cont0 : ∀ t ∈ Ioi (0 : ℝ), ContinuousWithinAt (fun a => u a t) (Ici 0) 0)
    (ha_int : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (fun a => da_u a t) (Ioi 0))
    (ha_tend : ∀ t ∈ Ioi (0 : ℝ), Tendsto (fun a => u a t) atTop (𝓝 0))
    (hpde : ∀ t ∈ Ioi (0 : ℝ), ∀ a ∈ Ioi (0 : ℝ), dt_u a t + da_u a t =
      -(μ a (totalPopulation (fun a => u a t)) +
        β₀ a * (1 - totalPopulation (fun a => u a t))) * u a t)
    (hrenew : ∀ t ∈ Ioi (0 : ℝ), u 0 t =
      2 * ∫ a in Ioi (0 : ℝ),
        (β₀ a * (1 - totalPopulation (fun a => u a t))) * u a t) :
    ∀ t ∈ Ici (0 : ℝ),
      totalPopulation (fun a => u a t) ≤ 1 ∧
      0 ≤ momentC α (fun a => u a t) ∧ momentC α (fun a => u a t) ≤ 1 ∧
      0 ≤ momentD α (fun a => u a t) ∧
        momentD α (fun a => u a t) ≤ 1 / (α * Real.exp 1) ∧
      0 ≤ higherMoment k α (fun a => u a t) ∧
        higherMoment k α (fun a => u a t) ≤ (k / (2 * α * Real.exp 1)) ^ k := by
  have hP_le : ∀ t ∈ Ici (0 : ℝ), totalPopulation (fun a => u a t) ≤ 1 :=
    prop_sm2_1_population_barrier hP0 hu_nonneg hβ₀ hμ hu_int hβ₀_int hμ_int
      hu0_cont hu0_bound ht_diff ha_diff ha_cont0 ha_int ha_tend hpde hrenew
  intro t ht
  have hPt := hP_le t ht
  have hu_t := hu_int t ht
  have hu_meas := hu_t.aestronglyMeasurable
  have hC_int : IntegrableOn (fun a => Real.exp (-α * a) * u a t) (Ioi 0) := by
    have hcont_exp : Continuous (fun a : ℝ => Real.exp (-α * a)) := by fun_prop
    refine hu_t.mono' (hcont_exp.aestronglyMeasurable.mul hu_meas) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun a ha => ?_
    have hexp : Real.exp (-α * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ha.out])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hu_nonneg t ht a ha))]
    exact mul_le_of_le_one_left (hu_nonneg t ht a ha) hexp
  have hD_int : IntegrableOn (fun a => a * Real.exp (-α * a) * u a t) (Ioi 0) := by
    have hcont_w : Continuous (fun a : ℝ => a * Real.exp (-α * a)) := by fun_prop
    refine (hu_t.const_mul (α * Real.exp 1)⁻¹).mono'
      (hcont_w.aestronglyMeasurable.mul hu_meas) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun a ha => ?_
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg ha.out.le (Real.exp_nonneg _)) (hu_nonneg t ht a ha))]
    exact mul_le_mul_of_nonneg_right (mul_exp_neg_le hα) (hu_nonneg t ht a ha)
  have hIk_int : IntegrableOn (fun a => a ^ k * Real.exp (-2 * α * a) * u a t) (Ioi 0) := by
    have hcont_w : Continuous (fun a : ℝ => a ^ k * Real.exp (-2 * α * a)) := by fun_prop
    refine (hu_t.const_mul ((k / (2 * α * Real.exp 1)) ^ k)).mono'
      (hcont_w.aestronglyMeasurable.mul hu_meas) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun a ha => ?_
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ha.out.le k) (Real.exp_nonneg _))
        (hu_nonneg t ht a ha))]
    exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_two_le hk hα ha.out.le)
      (hu_nonneg t ht a ha)
  obtain ⟨hC0, hCP, hD0, hDP⟩ :=
    prop_sm2_1_moment_bounds hα (hu_nonneg t ht) hu_t hC_int hD_int
  obtain ⟨hIk0, hIkP⟩ :=
    prop_sm2_1_higher_moment_bounds hk hα (hu_nonneg t ht) hu_t hIk_int
  refine ⟨hPt, hC0, hCP.trans hPt, hD0, ?_, hIk0, ?_⟩
  · have hden : 0 < α * Real.exp 1 := mul_pos hα (Real.exp_pos 1)
    exact hDP.trans (div_le_div_of_nonneg_right hPt hden.le)
  · have hk_nn : 0 ≤ (k / (2 * α * Real.exp 1)) ^ k := by positivity
    calc
      higherMoment k α (fun a => u a t)
          ≤ (k / (2 * α * Real.exp 1)) ^ k * totalPopulation (fun a => u a t) := hIkP
      _ ≤ (k / (2 * α * Real.exp 1)) ^ k * 1 := mul_le_mul_of_nonneg_left hPt hk_nn
      _ = (k / (2 * α * Real.exp 1)) ^ k := mul_one _

/-- **Nonnegativity of Table 1 / Table SM1 death rates**: For `P ≥ 0`, `a > 0`, and `μ ≥ 0`
(together with `α > 0` and `γ / (α e) ≤ μ` in Case 5), `0 ≤ deathRate c p a P` in every model
case. -/
theorem prop_sm2_1_case_deathRate_nonneg (c : ModelCase) (p : CaseParams) {a P : ℝ}
    (hP : 0 ≤ P) (ha : 0 < a) (hμ : 0 ≤ p.μ)
    (h5 : c = .case5 → 0 < p.α ∧ p.γ / (p.α * Real.exp 1) ≤ p.μ) :
    0 ≤ deathRate c p a P := by
  cases c with
  | case1 | case2 | case3 => simpa using hμ
  | case1b | case4 => exact mul_nonneg hμ hP
  | case5 =>
    obtain ⟨hα, hγμ⟩ := h5 rfl
    rw [deathRate_case5]
    refine mul_nonneg ?_ hP
    rcases le_or_gt 0 p.γ with hγ | hγ
    · have hmul := mul_le_mul_of_nonneg_left (mul_exp_neg_le hα (a := a)) hγ
      rw [← div_eq_mul_inv] at hmul
      linarith
    · have hprod : p.γ * a * Real.exp (-p.α * a) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hγ.le ha.le)
          (Real.exp_nonneg _)
      linarith

/-- **Case 2 moment hierarchy reduction (Equation (2.17), (SM3.3))**: Evaluation of the integral
loss terms for `μ(a, P) = μ` and `β(a, P) = β e^{-α a} (1 - P)` in terms of `(P, C, I₀)`. -/
theorem case2_moment_losses (p : CaseParams) (u : ℝ → ℝ)
    (hu : IntegrableOn u (Ioi 0))
    (hC : IntegrableOn (fun a => Real.exp (-p.α * a) * u a) (Ioi 0))
    (hI0 : IntegrableOn (fun a => a ^ 0 * Real.exp (-2 * p.α * a) * u a) (Ioi 0)) :
    (∫ a in Ioi (0 : ℝ),
        (deathRate .case2 p a (totalPopulation u) +
          divisionRate .case2 p a (totalPopulation u)) * u a) =
      p.μ * totalPopulation u + p.β * (1 - totalPopulation u) * momentC p.α u ∧
    (∫ a in Ioi (0 : ℝ),
        (deathRate .case2 p a (totalPopulation u) +
          divisionRate .case2 p a (totalPopulation u)) * Real.exp (-p.α * a) * u a) =
      p.μ * momentC p.α u + p.β * (1 - totalPopulation u) * higherMoment 0 p.α u := by
  set P := totalPopulation u
  refine ⟨?_, ?_⟩
  · have h_eq : (fun a => (deathRate .case2 p a P + divisionRate .case2 p a P) * u a) =
        fun a => p.μ * u a + (p.β * (1 - P)) * (Real.exp (-p.α * a) * u a) := by
      ext a; simp only [deathRate_case2, divisionRate_case2]; ring
    rw [h_eq, integral_add (hu.const_mul _) (hC.const_mul _),
      integral_const_mul, integral_const_mul, ← totalPopulation_def, ← momentC_def]
  · have h_eq : (fun a => (deathRate .case2 p a P + divisionRate .case2 p a P) *
        Real.exp (-p.α * a) * u a) =
        fun a => p.μ * (Real.exp (-p.α * a) * u a) +
          (p.β * (1 - P)) * (a ^ 0 * Real.exp (-2 * p.α * a) * u a) := by
      ext a
      simp only [deathRate_case2, divisionRate_case2, pow_zero, one_mul]
      have hexp : Real.exp (-p.α * a) * Real.exp (-p.α * a) = Real.exp (-2 * p.α * a) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (p.μ + p.β * Real.exp (-p.α * a) * (1 - P)) * Real.exp (-p.α * a) * u a
            = p.μ * (Real.exp (-p.α * a) * u a) +
              p.β * (1 - P) * ((Real.exp (-p.α * a) * Real.exp (-p.α * a)) * u a) := by ring
        _ = p.μ * (Real.exp (-p.α * a) * u a) +
              p.β * (1 - P) * (Real.exp (-2 * p.α * a) * u a) := by rw [hexp]
    rw [h_eq, integral_add (hC.const_mul _) (hI0.const_mul _),
      integral_const_mul, integral_const_mul, ← momentC_def, ← higherMoment_def]

/-- **Case 5 (and Cases 3–4) moment hierarchy reduction (Equation (SM3.14))**: Evaluation of the
three integral loss terms for `μ(a, P) = (μ - γ a e^{-α a}) P` and
`β(a, P) = β a e^{-α a} (1 - P)` in terms of `(P, C, D, I₁, I₂)`. -/
theorem case5_moment_losses (p : CaseParams) (u : ℝ → ℝ)
    (hu : IntegrableOn u (Ioi 0))
    (hC : IntegrableOn (fun a => Real.exp (-p.α * a) * u a) (Ioi 0))
    (hD : IntegrableOn (fun a => a * Real.exp (-p.α * a) * u a) (Ioi 0))
    (hI1 : IntegrableOn (fun a => a ^ 1 * Real.exp (-2 * p.α * a) * u a) (Ioi 0))
    (hI2 : IntegrableOn (fun a => a ^ 2 * Real.exp (-2 * p.α * a) * u a) (Ioi 0)) :
    (∫ a in Ioi (0 : ℝ),
        (deathRate .case5 p a (totalPopulation u) +
          divisionRate .case5 p a (totalPopulation u)) * u a) =
      p.μ * totalPopulation u ^ 2 +
        (p.β * (1 - totalPopulation u) - p.γ * totalPopulation u) * momentD p.α u ∧
    (∫ a in Ioi (0 : ℝ),
        (deathRate .case5 p a (totalPopulation u) +
          divisionRate .case5 p a (totalPopulation u)) * Real.exp (-p.α * a) * u a) =
      p.μ * totalPopulation u * momentC p.α u +
        (p.β * (1 - totalPopulation u) - p.γ * totalPopulation u) * higherMoment 1 p.α u ∧
    (∫ a in Ioi (0 : ℝ),
        (deathRate .case5 p a (totalPopulation u) +
          divisionRate .case5 p a (totalPopulation u)) * (a * Real.exp (-p.α * a)) * u a) =
      p.μ * totalPopulation u * momentD p.α u +
        (p.β * (1 - totalPopulation u) - p.γ * totalPopulation u) * higherMoment 2 p.α u := by
  set P := totalPopulation u
  refine ⟨?_, ?_, ?_⟩
  · have h_eq : (fun a => (deathRate .case5 p a P + divisionRate .case5 p a P) * u a) =
        fun a => (p.μ * P) * u a +
          (p.β * (1 - P) - p.γ * P) * (a * Real.exp (-p.α * a) * u a) := by
      ext a; simp only [deathRate_case5, divisionRate_case5]; ring
    rw [h_eq, integral_add (hu.const_mul _) (hD.const_mul _),
      integral_const_mul, integral_const_mul, ← totalPopulation_def, ← momentD_def]
    ring
  · have h_eq : (fun a => (deathRate .case5 p a P + divisionRate .case5 p a P) *
        Real.exp (-p.α * a) * u a) =
        fun a => (p.μ * P) * (Real.exp (-p.α * a) * u a) +
          (p.β * (1 - P) - p.γ * P) * (a ^ 1 * Real.exp (-2 * p.α * a) * u a) := by
      ext a
      simp only [deathRate_case5, divisionRate_case5, pow_one]
      have hexp : Real.exp (-p.α * a) * Real.exp (-p.α * a) = Real.exp (-2 * p.α * a) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        ((p.μ - p.γ * a * Real.exp (-p.α * a)) * P + p.β * a * Real.exp (-p.α * a) * (1 - P)) *
            Real.exp (-p.α * a) * u a
            = (p.μ * P) * (Real.exp (-p.α * a) * u a) +
              (p.β * (1 - P) - p.γ * P) *
                (a * (Real.exp (-p.α * a) * Real.exp (-p.α * a)) * u a) := by ring
        _ = (p.μ * P) * (Real.exp (-p.α * a) * u a) +
              (p.β * (1 - P) - p.γ * P) * (a * Real.exp (-2 * p.α * a) * u a) := by rw [hexp]
    rw [h_eq, integral_add (hC.const_mul _) (hI1.const_mul _),
      integral_const_mul, integral_const_mul, ← momentC_def, ← higherMoment_def]
  · have h_eq : (fun a => (deathRate .case5 p a P + divisionRate .case5 p a P) *
        (a * Real.exp (-p.α * a)) * u a) =
        fun a => (p.μ * P) * (a * Real.exp (-p.α * a) * u a) +
          (p.β * (1 - P) - p.γ * P) * (a ^ 2 * Real.exp (-2 * p.α * a) * u a) := by
      ext a
      simp only [deathRate_case5, divisionRate_case5]
      have hexp : Real.exp (-p.α * a) * Real.exp (-p.α * a) = Real.exp (-2 * p.α * a) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        ((p.μ - p.γ * a * Real.exp (-p.α * a)) * P + p.β * a * Real.exp (-p.α * a) * (1 - P)) *
            (a * Real.exp (-p.α * a)) * u a
            = (p.μ * P) * (a * Real.exp (-p.α * a) * u a) +
              (p.β * (1 - P) - p.γ * P) *
                (a ^ 2 * (Real.exp (-p.α * a) * Real.exp (-p.α * a)) * u a) := by ring
        _ = (p.μ * P) * (a * Real.exp (-p.α * a) * u a) +
              (p.β * (1 - P) - p.γ * P) * (a ^ 2 * Real.exp (-2 * p.α * a) * u a) := by rw [hexp]
    rw [h_eq, integral_add (hD.const_mul _) (hI2.const_mul _),
      integral_const_mul, integral_const_mul, ← momentD_def, ← higherMoment_def]

private lemma integrableOn_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun a => Real.exp (-r * a)) (Ioi 0) := by
  have hg_cont : Continuous (fun a : ℝ => -(1 / r) * Real.exp (-r * a)) := by fun_prop
  have hg_deriv : ∀ a ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => -(1 / r) * Real.exp (-r * s)) (Real.exp (-r * a)) a := by
    intro a _
    have h1 : HasDerivAt (fun s => Real.exp (-r * s)) (-r * Real.exp (-r * a)) a := by
      simpa [mul_comm] using ((hasDerivAt_id a).const_mul (-r)).exp
    convert h1.const_mul (-(1 / r)) using 1
    field_simp
  have hg_tend : Tendsto (fun a : ℝ => -(1 / r) * Real.exp (-r * a)) atTop (𝓝 0) := by
    have h_exp : Tendsto (fun a : ℝ => Real.exp (-r * a)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
    simpa using h_exp.const_mul (-(1 / r))
  exact integrableOn_Ioi_deriv_of_nonneg hg_cont.continuousWithinAt hg_deriv
    (fun a _ => (Real.exp_pos _).le) hg_tend

private lemma integral_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ a in Ioi (0 : ℝ), Real.exp (-r * a) = 1 / r := by
  have hg_cont : Continuous (fun a : ℝ => -(1 / r) * Real.exp (-r * a)) := by fun_prop
  have hg_deriv : ∀ a ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => -(1 / r) * Real.exp (-r * s)) (Real.exp (-r * a)) a := by
    intro a _
    have h1 : HasDerivAt (fun s => Real.exp (-r * s)) (-r * Real.exp (-r * a)) a := by
      simpa [mul_comm] using ((hasDerivAt_id a).const_mul (-r)).exp
    convert h1.const_mul (-(1 / r)) using 1
    field_simp
  have hg_tend : Tendsto (fun a : ℝ => -(1 / r) * Real.exp (-r * a)) atTop (𝓝 0) := by
    have h_exp : Tendsto (fun a : ℝ => Real.exp (-r * a)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
    simpa using h_exp.const_mul (-(1 / r))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hg_cont.continuousWithinAt hg_deriv
    (integrableOn_exp_neg_mul hr) hg_tend]
  simp

private noncomputable def witnessL : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0 +
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1

private lemma witnessL_apply (y : EuclideanSpace ℝ (Fin 2)) :
    witnessL y = y 0 + y 1 := by
  simp [witnessL]

private noncomputable def witnessU (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.exp (-6 * a + x 0 + x 1 + 4 * t)

private lemma witnessU_eq (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    witnessU a y τ = Real.exp (-6 * a + 4 * τ) * Real.exp (witnessL y) := by
  simp only [witnessU, witnessL_apply, ← Real.exp_add]
  congr 1
  ring

private lemma witnessU_hasFDerivAt (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z => witnessU a z 0)
      ((Real.exp (-6 * a) * Real.exp (witnessL y)) • witnessL) y := by
  have h_eq : (fun z => witnessU a z 0) = fun z => Real.exp (-6 * a) * Real.exp (witnessL z) := by
    ext z
    rw [witnessU_eq]
    simp
  rw [h_eq]
  simpa [smul_smul] using (witnessL.hasFDerivAt.exp).const_mul (Real.exp (-6 * a))

private lemma witnessU_fderiv2 (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fderiv ℝ (fun z => witnessU a z 0))
      (((Real.exp (-6 * a) * Real.exp (witnessL y)) • witnessL).smulRight witnessL) y := by
  have hf1 : fderiv ℝ (fun z => witnessU a z 0) =
      fun z => (Real.exp (-6 * a) * Real.exp (witnessL z)) • witnessL :=
    funext fun z => (witnessU_hasFDerivAt a z).fderiv
  rw [hf1]
  have h_scalar : HasFDerivAt (fun z => Real.exp (-6 * a) * Real.exp (witnessL z))
      ((Real.exp (-6 * a) * Real.exp (witnessL y)) • witnessL) y := by
    simpa [smul_smul] using (witnessL.hasFDerivAt.exp).const_mul (Real.exp (-6 * a))
  exact h_scalar.smul_const witnessL

private lemma witnessU_lap (a : ℝ) :
    Δ (fun y => witnessU a y 0) (0 : EuclideanSpace ℝ (Fin 2)) = 2 * witnessU a 0 0 := by
  let v := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ v]
  dsimp only
  rw [Fin.sum_univ_two]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    (witnessU_fderiv2 a 0).fderiv, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  have hv0 : witnessL (v 0) = 1 := by simp [witnessL, v]
  have hv1 : witnessL (v 1) = 1 := by simp [witnessL, v]
  rw [hv0, hv1, witnessU_eq, mul_zero, add_zero]
  ring

private lemma witnessL_le_two {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.ball (0 : _) 1) :
    witnessL y ≤ 2 := by
  have hy_norm : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hy0 : y 0 ≤ 1 := (le_abs_self (y 0)).trans ((PiLp.norm_apply_le y 0).trans hy_norm.le)
  have hy1 : y 1 ≤ 1 := (le_abs_self (y 1)).trans ((PiLp.norm_apply_le y 1).trans hy_norm.le)
  rw [witnessL_apply]
  linarith

private lemma witness_continuous_exp_neg6 :
    Continuous (fun a : ℝ => Real.exp (-6 * a)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private example : True := by
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let Iₜ : Set ℝ := Metric.ball 0 1
  let da_u : ℝ → ℝ := fun a => -6 * witnessU a x 0
  let dt_u : ℝ → ℝ → ℝ := fun a τ => 4 * witnessU a x τ
  let bound₁ : ℝ → ℝ := fun a => (Real.exp 2 * ‖witnessL‖) * Real.exp (-6 * a)
  let bound₂ : ℝ → ℝ := fun a => (Real.exp 2 * ‖witnessL‖ * ‖witnessL‖) * Real.exp (-6 * a)
  let boundₜ : ℝ → ℝ := fun a => (4 * Real.exp 4) * Real.exp (-6 * a)
  have hu_int : ∀ y ∈ s, IntegrableOn (fun a => witnessU a y 0) (Ioi 0) := by
    intro y _
    have h_eq : (fun a => witnessU a y 0) =
        fun a => Real.exp (witnessL y) * Real.exp (-6 * a) := by
      ext a; rw [witnessU_eq]; simp [mul_comm]
    rw [h_eq]
    exact (integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 6)).const_mul _
  have hfderiv₁_meas : ∀ y ∈ s, AEStronglyMeasurable
      (fun a => fderiv ℝ (fun z => witnessU a z 0) y) (volume.restrict (Ioi 0)) := by
    intro y _
    have h_eq : (fun a => fderiv ℝ (fun z => witnessU a z 0) y) =
        fun a => (Real.exp (-6 * a) * Real.exp (witnessL y)) • witnessL :=
      funext fun a => (witnessU_hasFDerivAt a y).fderiv
    rw [h_eq]
    exact ((witness_continuous_exp_neg6.mul continuous_const).smul
      continuous_const).aestronglyMeasurable
  have hfderiv₂_meas : AEStronglyMeasurable
      (fun a => fderiv ℝ (fderiv ℝ (fun z => witnessU a z 0)) x) (volume.restrict (Ioi 0)) := by
    have h_eq : (fun a => fderiv ℝ (fderiv ℝ (fun z => witnessU a z 0)) x) =
        fun a => (Real.exp (-6 * a) * Real.exp (witnessL x)) •
          (witnessL.smulRight witnessL) := by
      ext a v w
      rw [(witnessU_fderiv2 a x).fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      ring
    rw [h_eq]
    exact ((witness_continuous_exp_neg6.mul continuous_const).smul
      continuous_const).aestronglyMeasurable
  have hbound₁ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s,
      ‖fderiv ℝ (fun z => witnessU a z 0) y‖ ≤ bound₁ a := by
    intro a _ y hy
    rw [(witnessU_hasFDerivAt a y).fderiv, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    have hexp : Real.exp (witnessL y) ≤ Real.exp 2 := Real.exp_le_exp.mpr (witnessL_le_two hy)
    calc
      Real.exp (-6 * a) * Real.exp (witnessL y) * ‖witnessL‖
          ≤ Real.exp (-6 * a) * Real.exp 2 * ‖witnessL‖ := by gcongr
      _ = bound₁ a := by simp only [bound₁]; ring
  have hbound₂ : ∀ a ∈ Ioi (0 : ℝ), ∀ y ∈ s,
      ‖fderiv ℝ (fderiv ℝ (fun z => witnessU a z 0)) y‖ ≤ bound₂ a := by
    intro a _ y hy
    rw [(witnessU_fderiv2 a y).fderiv, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    have hexp : Real.exp (witnessL y) ≤ Real.exp 2 := Real.exp_le_exp.mpr (witnessL_le_two hy)
    calc
      Real.exp (-6 * a) * Real.exp (witnessL y) * ‖witnessL‖ * ‖witnessL‖
          ≤ Real.exp (-6 * a) * Real.exp 2 * ‖witnessL‖ * ‖witnessL‖ := by gcongr
      _ = bound₂ a := by simp only [bound₂]; ring
  have hu_t_meas : ∀ᶠ τ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun a => witnessU a x τ) (volume.restrict (Ioi 0)) := by
    refine Eventually.of_forall fun τ => ?_
    have h_eq : (fun a => witnessU a x τ) = fun a => Real.exp (4 * τ) * Real.exp (-6 * a) := by
      ext a
      rw [witnessU_eq, Real.exp_add]
      simp only [x, map_zero, Real.exp_zero, mul_one]
      ring
    rw [h_eq]
    exact (continuous_const.mul witness_continuous_exp_neg6).aestronglyMeasurable
  have hdt_meas : AEStronglyMeasurable (fun a => dt_u a 0) (volume.restrict (Ioi 0)) := by
    have h_eq : (fun a => dt_u a 0) = fun a => (4 : ℝ) * Real.exp (-6 * a) := by
      ext a; simp [dt_u, witnessU, x]
    rw [h_eq]
    exact (continuous_const.mul witness_continuous_exp_neg6).aestronglyMeasurable
  have hdt_bound : ∀ a ∈ Ioi (0 : ℝ), ∀ τ ∈ Iₜ, ‖dt_u a τ‖ ≤ boundₜ a := by
    intro a _ τ hτ
    have hτ_norm : |τ| < 1 := by simpa [Iₜ, Metric.mem_ball, dist_zero_right] using hτ
    have hτ_le : τ ≤ 1 := (le_abs_self τ).trans hτ_norm.le
    have h_eq : dt_u a τ = 4 * Real.exp (4 * τ) * Real.exp (-6 * a) := by
      dsimp only [dt_u]
      rw [witnessU_eq, Real.exp_add]
      simp only [x, map_zero, Real.exp_zero, mul_one]
      ring
    rw [h_eq, Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (4 * τ) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by linarith)
    calc
      4 * Real.exp (4 * τ) * Real.exp (-6 * a)
          ≤ 4 * Real.exp 4 * Real.exp (-6 * a) := by gcongr
      _ = boundₜ a := rfl
  have hdt_deriv : ∀ a ∈ Ioi (0 : ℝ), ∀ τ ∈ Iₜ,
      HasDerivAt (fun τ' => witnessU a x τ') (dt_u a τ) τ := by
    intro a _ τ _
    have h_eq : (fun τ' => witnessU a x τ') = fun τ' => Real.exp (-6 * a) * Real.exp (4 * τ') := by
      ext τ'; rw [witnessU_eq, Real.exp_add]; simp [x, witnessL_apply]
    rw [h_eq]
    have h := ((hasDerivAt_id τ).const_mul 4).exp.const_mul (Real.exp (-6 * a))
    convert h using 1
    · rfl
    · rw [show dt_u a τ = 4 * (Real.exp (-6 * a) * Real.exp (4 * τ)) from
        congrArg (4 * ·) (congrFun h_eq τ)]
      simp only [id_eq]; ring
  have hda_deriv : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt (fun α => witnessU α x 0) (da_u a) a := by
    intro a _
    have h_eq : (fun α => witnessU α x 0) = fun α => Real.exp (-6 * α) := by
      ext α; simp [witnessU, x]
    rw [h_eq]
    have h := ((hasDerivAt_id a).const_mul (-6)).exp
    convert h using 1
    · rfl
    · rw [show da_u a = -6 * Real.exp (-6 * a) from
        congrArg ((-6 : ℝ) * ·) (congrFun h_eq a)]
      simp only [id_eq]; ring
  have ha_cont0 : ContinuousWithinAt (fun a => witnessU a x 0) (Ici 0) 0 := by
    have h_eq : (fun a => witnessU a x 0) = fun a => Real.exp (-6 * a) := by
      ext a; simp [witnessU, x]
    rw [h_eq]
    exact witness_continuous_exp_neg6.continuousWithinAt
  have hda_int : IntegrableOn da_u (Ioi 0) := by
    have h_eq : da_u = fun a => (-6 : ℝ) * Real.exp (-6 * a) := by
      ext a; dsimp only [da_u]; simp [witnessU, x]
    rw [h_eq]
    exact (integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 6)).const_mul _
  have ha_tend : Tendsto (fun a => witnessU a x 0) atTop (𝓝 0) := by
    have h_eq : (fun a => witnessU a x 0) = fun a => Real.exp (-6 * a) := by
      ext a; simp [witnessU, x]
    rw [h_eq]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hP_val : totalPopulation (fun a => witnessU a x 0) = 1 / 6 := by
    have h_eq : (fun a => witnessU a x 0) = fun a => Real.exp (-6 * a) := by
      ext a; simp [witnessU, x]
    rw [totalPopulation_def, h_eq, integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 6)]
  have hpde : ∀ a ∈ Ioi (0 : ℝ), dt_u a 0 + da_u a =
      1 * Δ (fun y => witnessU a y 0) x -
        ((1 + 0 * totalPopulation (fun a => witnessU a x 0)) +
          (3 - 0 * totalPopulation (fun a => witnessU a x 0))) * witnessU a x 0 := by
    intro a _
    rw [show x = 0 from rfl, witnessU_lap a]
    simp only [dt_u, da_u]
    ring
  have h_renew : witnessU 0 x 0 = 2 * ∫ a in Ioi (0 : ℝ),
      (3 - 0 * totalPopulation (fun a => witnessU a x 0)) * witnessU a x 0 := by
    rw [integral_const_mul, ← totalPopulation_def, hP_val]
    simp [witnessU, x]
    norm_num
  have hbound₁_int : IntegrableOn bound₁ (Ioi 0) :=
    (integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 6)).const_mul _
  have hbound₂_int : IntegrableOn bound₂ (Ioi 0) :=
    (integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 6)).const_mul _
  have hboundₜ_int : IntegrableOn boundₜ (Ioi 0) :=
    (integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 6)).const_mul _
  have h_closure := lemma1_density_closure (μP := fun P => 1 + 0 * P) (βP := fun P => 3 - 0 * P)
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one) hu_int
    (fun a _ y _ => (witnessU_hasFDerivAt a y).differentiableAt)
    (fun a _ y _ => (witnessU_fderiv2 a y).differentiableAt)
    hfderiv₁_meas hfderiv₂_meas hbound₁ hbound₁_int hbound₂ hbound₂_int
    (Metric.ball_mem_nhds 0 zero_lt_one) hu_t_meas hdt_meas hdt_bound hboundₜ_int hdt_deriv
    hda_deriv ha_cont0 hda_int ha_tend hpde h_renew
  have hpde_aff : ∀ a ∈ Ioi (0 : ℝ), dt_u a 0 + da_u a =
      1 * Δ (fun y => witnessU a y 0) x -
        ((5 / 6 + 1 * totalPopulation (fun a => witnessU a x 0)) +
          (19 / 6 - 1 * totalPopulation (fun a => witnessU a x 0))) * witnessU a x 0 := by
    intro a _
    rw [show x = 0 from rfl, witnessU_lap a, hP_val]
    simp only [dt_u, da_u]
    ring
  have h_renew_aff : witnessU 0 x 0 = 2 * ∫ a in Ioi (0 : ℝ),
      (19 / 6 - 1 * totalPopulation (fun a => witnessU a x 0)) * witnessU a x 0 := by
    rw [integral_const_mul, ← totalPopulation_def, hP_val]
    simp [witnessU, x]
    norm_num
  have h_logistic := lemma1_affine_logistic (β₀ := 19 / 6) (β₁ := 1) (μ₀ := 5 / 6) (μ₁ := 1)
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one) hu_int
    (fun a _ y _ => (witnessU_hasFDerivAt a y).differentiableAt)
    (fun a _ y _ => (witnessU_fderiv2 a y).differentiableAt)
    hfderiv₁_meas hfderiv₂_meas hbound₁ hbound₁_int hbound₂ hbound₂_int
    (Metric.ball_mem_nhds 0 zero_lt_one) hu_t_meas hdt_meas hdt_bound hboundₜ_int hdt_deriv
    hda_deriv ha_cont0 hda_int ha_tend hpde_aff h_renew_aff
  have h_u_pos : 0 < witnessU 1 x 0 := Real.exp_pos _
  have h_P_pos : 0 < totalPopulation (fun a => witnessU a x 0) := by linarith
  have h_K_pos : 0 < (19 / 6 - 5 / 6 : ℝ) / (1 + 1) :=
    (h_logistic.2 (by norm_num)).mpr (by norm_num)
  exact trivial

private example : True := by
  let u : ℝ → ℝ → ℝ := fun a _ => Real.exp (-2 * a)
  let β₀ : ℝ → ℝ := fun _ => 2
  let μ : ℝ → ℝ → ℝ := fun _ _ => 1
  let da_u : ℝ → ℝ → ℝ := fun a _ => -2 * Real.exp (-2 * a)
  let dt_u : ℝ → ℝ → ℝ := fun _ _ => 0
  have hP_val : ∀ t, totalPopulation (fun a => u a t) = 1 / 2 := fun t => by
    rw [totalPopulation_def]
    exact integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 2)
  have hu_int : ∀ t ∈ Ici (0 : ℝ), IntegrableOn (fun a => u a t) (Ioi 0) :=
    fun _ _ => integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 2)
  have hu0_bound : ∃ δ > 0, ∃ bound₀ : ℝ → ℝ, IntegrableOn bound₀ (Ioi 0) ∧
      ∀ a ∈ Ioi (0 : ℝ), ∀ s ∈ Ico 0 δ, ‖u a s‖ ≤ bound₀ a :=
    ⟨1, zero_lt_one, fun a => Real.exp (-2 * a),
      integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 2),
      fun a _ s _ => by simp [u, Real.norm_of_nonneg (Real.exp_nonneg _)]⟩
  have ht_diff : ∀ t ∈ Ioi (0 : ℝ), ∃ Iₜ ∈ 𝓝 t, ∃ boundₜ : ℝ → ℝ,
      IntegrableOn boundₜ (Ioi 0) ∧
      AEStronglyMeasurable (fun a => dt_u a t) (volume.restrict (Ioi 0)) ∧
      (∀ a ∈ Ioi (0 : ℝ), ∀ s ∈ Iₜ, ‖dt_u a s‖ ≤ boundₜ a) ∧
      (∀ a ∈ Ioi (0 : ℝ), ∀ s ∈ Iₜ, HasDerivAt (fun τ => u a τ) (dt_u a s) s) :=
    fun t _ => ⟨univ, Filter.univ_mem, fun _ => 0, integrableOn_zero,
      aestronglyMeasurable_const, fun _ _ _ _ => by simp [dt_u],
      fun a _ s _ => hasDerivAt_const s (u a 0)⟩
  have ha_diff : ∀ t ∈ Ioi (0 : ℝ), ∀ a ∈ Ioi (0 : ℝ),
      HasDerivAt (fun α => u α t) (da_u a t) a := fun t _ a _ => by
    simpa [da_u, u, mul_comm] using ((hasDerivAt_id a).const_mul (-2)).exp
  have ha_cont0 : ∀ t ∈ Ioi (0 : ℝ), ContinuousWithinAt (fun a => u a t) (Ici 0) 0 :=
    fun _ _ => (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
  have ha_int : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (fun a => da_u a t) (Ioi 0) :=
    fun _ _ => (integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 2)).const_mul (-2)
  have ha_tend : ∀ t ∈ Ioi (0 : ℝ), Tendsto (fun a => u a t) atTop (𝓝 0) :=
    fun _ _ => Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hpde : ∀ t ∈ Ioi (0 : ℝ), ∀ a ∈ Ioi (0 : ℝ), dt_u a t + da_u a t =
      -(μ a (totalPopulation (fun a => u a t)) +
        β₀ a * (1 - totalPopulation (fun a => u a t))) * u a t := fun t _ a _ => by
    have hP_t := hP_val t
    simp only [dt_u, da_u, μ, β₀]
    rw [hP_t]
    simp only [u]
    ring
  have hrenew : ∀ t ∈ Ioi (0 : ℝ), u 0 t =
      2 * ∫ a in Ioi (0 : ℝ), (β₀ a * (1 - totalPopulation (fun a => u a t))) * u a t :=
    fun t _ => by
      have hP_t := hP_val t
      simp only [β₀]
      rw [hP_t]
      simp only [u]
      rw [integral_const_mul, integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 2)]
      norm_num
  have h_barrier := prop_sm2_1_population_barrier (μ := μ) (β₀ := β₀) (u := u)
    (da_u := da_u) (dt_u := dt_u)
    (by rw [hP_val 0]; norm_num)
    (fun _ _ a _ => (Real.exp_pos _).le)
    (fun _ _ => by norm_num)
    (fun _ _ _ _ _ => by norm_num)
    hu_int
    (fun t ht => (hu_int t ht.le).const_mul 2)
    (fun t ht => (hu_int t ht.le).const_mul 1)
    (fun _ _ => continuousWithinAt_const)
    hu0_bound ht_diff ha_diff ha_cont0 ha_int ha_tend hpde hrenew
  have h_traj := prop_sm2_1_trajectory_moment_bounds (k := 1) le_rfl zero_lt_one
    (μ := μ) (β₀ := β₀) (u := u) (da_u := da_u) (dt_u := dt_u)
    (by rw [hP_val 0]; norm_num)
    (fun _ _ a _ => (Real.exp_pos _).le)
    (fun _ _ => by norm_num)
    (fun _ _ _ _ _ => by norm_num)
    hu_int
    (fun t ht => (hu_int t ht.le).const_mul 2)
    (fun t ht => (hu_int t ht.le).const_mul 1)
    (fun _ _ => continuousWithinAt_const)
    hu0_bound ht_diff ha_diff ha_cont0 ha_int ha_tend hpde hrenew
  have h_death5 : 0 ≤ deathRate .case5 ⟨5, 200, 1, 500⟩ 1 (1 / 2) :=
    prop_sm2_1_case_deathRate_nonneg .case5 ⟨5, 200, 1, 500⟩ (by norm_num) zero_lt_one
      (by norm_num) fun _ => ⟨zero_lt_one, by
        have hexp := Real.sum_le_exp_of_nonneg (zero_le_one (α := ℝ)) 3
        norm_num [Finset.sum_range_succ] at hexp
        rw [one_mul, div_le_iff₀ (by positivity)]
        nlinarith⟩
  have hP0_pos : 0 < totalPopulation (fun a => u a 0) := by rw [hP_val 0]; norm_num
  have hu_pos : 0 < u 1 0 := Real.exp_pos _
  exact trivial

end Papers.arxiv_2511_17279
