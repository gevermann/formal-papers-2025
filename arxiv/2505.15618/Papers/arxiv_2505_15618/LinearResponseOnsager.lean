module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2505_15618.TiltedFluctuation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Response, Einstein Relations, and Onsager Reciprocity (`arXiv:2505.15618v1`)

Formalization of Section 6 (6.1–6.3) of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms:

- **Section 6.1** (`\label{eqB}`–`\label{e67}`): `twoBathEntropyChange`, `twoBathRescaledCGF`,
  `twoBathRescaledCGF_symm`, `currentRateEReal_twoBathRescaledCGF_neg`,
  `deriv_zero_eq_neg_deriv_of_symm`, `meanAsymptoticCurrent`, `linearResponseCoeff`,
  `equilibriumVarianceRate`, `thermal_einstein_relation`, `twoBathBarrierCGF`,
  `exists_thermal_einstein_positive_conductance`.
- **Section 6.2** (`\label{einstein-chemical}`–`\label{einstein-bis}`):
  `chemical_einstein_relation`, `extensiveFreeEnergy`, `hasDerivAt_extensiveFreeEnergy`,
  `densityResponseCoeff`, `densityVarianceRate`, `density_einstein_relation`,
  `density_einstein_unit_temp`.
- **Section 6.3** (`\label{det-bal}`, lines 896–953): `HasThreeBathBalance`,
  `threeBathJointWeight`, `threeBathJointWeight_symm`, `threeBathJointWeight_conserved_symm`,
  `twoFluxCGF`, `twoFluxCGF_symm`, `onsagerCurrent`, `onsagerMatrix`,
  `onsager_linear_response_of_contDiffAt`, `onsager_reciprocity`, `coupledThreeBathCGF`,
  `exists_onsager_nonzero_offDiag`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

open Filter Matrix
open scoped Matrix Topology

/-! ### Section 6.1: Thermal Einstein Relation -/

section ThermalEinstein

/-- Entropy change `Q * (1 / (kB * T₂) - 1 / (kB * T₁))` of two heat baths at temperatures `T₁, T₂`
when energy `Q` flows from bath `1` to bath `2`. -/
noncomputable def twoBathEntropyChange (kB T₁ T₂ Q : ℝ) : ℝ :=
  Q * (1 / (kB * T₂) - 1 / (kB * T₁))
theorem twoBathEntropyChange_def (kB T₁ T₂ Q : ℝ) :
    twoBathEntropyChange kB T₁ T₂ Q = Q * (1 / (kB * T₂) - 1 / (kB * T₁)) := rfl

/-- Rescaled energy-current CGF `μTilde(α) = μ(α / (1 / (kB * T₂) - 1 / (kB * T₁)))`. -/
noncomputable def twoBathRescaledCGF (μ : ℝ → ℝ) (kB T₁ T₂ α : ℝ) : ℝ :=
  μ (α / (1 / (kB * T₂) - 1 / (kB * T₁)))
theorem twoBathRescaledCGF_def (μ : ℝ → ℝ) (kB T₁ T₂ α : ℝ) :
    twoBathRescaledCGF μ kB T₁ T₂ α = μ (α / (1 / (kB * T₂) - 1 / (kB * T₁))) := rfl

private lemma inv_temp_diff_ne_zero {kB T₁ T₂ : ℝ} (hkB : kB ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hT : T₁ ≠ T₂) : 1 / (kB * T₂) - 1 / (kB * T₁) ≠ 0 := by
  intro h0
  have hdiv := (div_eq_div_iff (mul_ne_zero hkB hT₂) (mul_ne_zero hkB hT₁)).mp (sub_eq_zero.mp h0)
  exact hT (mul_left_cancel₀ hkB (by linarith))

/-- **Two-bath rescaled CGF Fluctuation Theorem**: if `μ(λ) = μ(-λ - 1)` for all `λ` and
`kB ≠ 0`, `T₁ ≠ 0`, `T₂ ≠ 0`, `T₁ ≠ T₂`, then `twoBathRescaledCGF` is invariant under
`α ↦ -α - 1 / (kB * T₂) + 1 / (kB * T₁)`. -/
theorem twoBathRescaledCGF_symm {μ : ℝ → ℝ} (hsym : ∀ lam : ℝ, μ lam = μ (-lam - 1))
    {kB T₁ T₂ : ℝ} (hkB : kB ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hT : T₁ ≠ T₂) (α : ℝ) :
    twoBathRescaledCGF μ kB T₁ T₂ α =
      twoBathRescaledCGF μ kB T₁ T₂ (-α - 1 / (kB * T₂) + 1 / (kB * T₁)) := by
  let κ : ℝ := 1 / (kB * T₂) - 1 / (kB * T₁)
  have hκ : κ ≠ 0 := inv_temp_diff_ne_zero hkB hT₁ hT₂ hT
  rw [twoBathRescaledCGF_def, twoBathRescaledCGF_def, hsym (α / κ)]
  congr 1
  have hnum : -α - 1 / (kB * T₂) + 1 / (kB * T₁) = -α - κ := by dsimp [κ]; ring
  change -(α / κ) - 1 = (-α - 1 / (kB * T₂) + 1 / (kB * T₁)) / κ
  rw [hnum]; field_simp [hκ]

/-- **Extended-real Legendre rate symmetry for `twoBathRescaledCGF`**. -/
theorem currentRateEReal_twoBathRescaledCGF_neg {μ : ℝ → ℝ}
    (hsym : ∀ lam : ℝ, μ lam = μ (-lam - 1)) {kB T₁ T₂ : ℝ} (hkB : kB ≠ 0) (hT₁ : T₁ ≠ 0)
    (hT₂ : T₂ ≠ 0) (hT : T₁ ≠ T₂) (q : ℝ) :
    currentRateEReal (twoBathRescaledCGF μ kB T₁ T₂) (-q) =
      currentRateEReal (twoBathRescaledCGF μ kB T₁ T₂) q +
        ((q * (1 / (kB * T₂) - 1 / (kB * T₁)) : ℝ) : EReal) := by
  have hsym' : ∀ α : ℝ, twoBathRescaledCGF μ kB T₁ T₂ α =
      twoBathRescaledCGF μ kB T₁ T₂ (-α - (1 / (kB * T₂) - 1 / (kB * T₁))) := fun α ↦ by
    simpa [sub_sub_eq_add_sub, sub_add] using twoBathRescaledCGF_symm hsym hkB hT₁ hT₂ hT α
  rw [currentRateEReal_neg_eq_add hsym' q, mul_comm]

/-- **Real Legendre rate symmetry for `twoBathRescaledCGF`** under `BddAbove`. -/
theorem currentRate_twoBathRescaledCGF_neg {μ : ℝ → ℝ}
    (hsym : ∀ lam : ℝ, μ lam = μ (-lam - 1)) {kB T₁ T₂ q : ℝ} (hkB : kB ≠ 0) (hT₁ : T₁ ≠ 0)
    (hT₂ : T₂ ≠ 0) (hT : T₁ ≠ T₂)
    (hbdd : BddAbove (Set.range fun α : ℝ ↦ α * q - twoBathRescaledCGF μ kB T₁ T₂ α)) :
    currentRate (twoBathRescaledCGF μ kB T₁ T₂) (-q) =
      currentRate (twoBathRescaledCGF μ kB T₁ T₂) q +
        q * (1 / (kB * T₂) - 1 / (kB * T₁)) := by
  have hsym' : ∀ α : ℝ, twoBathRescaledCGF μ kB T₁ T₂ α =
      twoBathRescaledCGF μ kB T₁ T₂ (-α - (1 / (kB * T₂) - 1 / (kB * T₁))) := fun α ↦ by
    simpa [sub_sub_eq_add_sub, sub_add] using twoBathRescaledCGF_symm hsym hkB hT₁ hT₂ hT α
  rw [currentRate_neg_eq_add hsym' hbdd, mul_comm]

/-- **Differentiated Gallavotti–Cohen identity (`HasDerivAt` form)**: if `f(α) = f(-α - κ)` for all
`α` and `f` is differentiable at `-κ`, then `HasDerivAt f (-deriv f (-κ)) 0`. -/
theorem hasDerivAt_zero_of_symm {f : ℝ → ℝ} {κ : ℝ} (hf : DifferentiableAt ℝ f (-κ))
    (hsym : ∀ α : ℝ, f α = f (-α - κ)) : HasDerivAt f (-deriv f (-κ)) 0 := by
  have hg : HasDerivAt (fun α : ℝ ↦ -α - κ) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg).sub_const κ
  have hf' : HasDerivAt f (deriv f (-κ)) (-(0 : ℝ) - κ) := by simpa using hf.hasDerivAt
  have hcomp : HasDerivAt (f ∘ fun α : ℝ ↦ -α - κ) (-deriv f (-κ)) 0 :=
    (hf'.comp 0 hg).congr_deriv (by ring)
  rwa [show (f ∘ fun α : ℝ ↦ -α - κ) = f from funext fun α ↦ (hsym α).symm] at hcomp

/-- **Differentiated Gallavotti–Cohen identity**: `deriv f 0 = -deriv f (-κ)`. -/
theorem deriv_zero_eq_neg_deriv_of_symm {f : ℝ → ℝ} {κ : ℝ} (hf : DifferentiableAt ℝ f (-κ))
    (hsym : ∀ α : ℝ, f α = f (-α - κ)) : deriv f 0 = -deriv f (-κ) :=
  (hasDerivAt_zero_of_symm hf hsym).deriv

/-- **Vanishing equilibrium mean current**: if `f(α) = f(-α)` and `f` is differentiable at `0`,
then `deriv f 0 = 0`. -/
theorem deriv_zero_eq_zero_of_even_symm {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hsym : ∀ α : ℝ, f α = f (-α)) : deriv f 0 = 0 := by
  have h := deriv_zero_eq_neg_deriv_of_symm (κ := 0) (by simpa using hf) (by simpa using hsym)
  simp only [neg_zero] at h; linarith

/-- Mean asymptotic current `J(x) = ∂_α μFamily(x, α)|_{α = 0}`. -/
noncomputable def meanAsymptoticCurrent (μFamily : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun α ↦ μFamily (x, α)) 0
theorem meanAsymptoticCurrent_def (μFamily : ℝ × ℝ → ℝ) (x : ℝ) :
    meanAsymptoticCurrent μFamily x = deriv (fun α ↦ μFamily (x, α)) 0 := rfl

/-- Linear response coefficient `D(x₀) = -J'(x₀)` around equilibrium `x₀`. -/
noncomputable def linearResponseCoeff (μFamily : ℝ × ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  -deriv (meanAsymptoticCurrent μFamily) x₀
theorem linearResponseCoeff_def (μFamily : ℝ × ℝ → ℝ) (x₀ : ℝ) :
    linearResponseCoeff μFamily x₀ = -deriv (meanAsymptoticCurrent μFamily) x₀ := rfl

/-- Equilibrium current variance rate `σ(x₀) = ∂²_α μFamily(x₀, α)|_{α = 0}`. -/
noncomputable def equilibriumVarianceRate (μFamily : ℝ × ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  deriv (deriv (fun α ↦ μFamily (x₀, α))) 0
theorem equilibriumVarianceRate_def (μFamily : ℝ × ℝ → ℝ) (x₀ : ℝ) :
    equilibriumVarianceRate μFamily x₀ = deriv (deriv (fun α ↦ μFamily (x₀, α))) 0 := rfl

private lemma einstein_relation_of_driving_symm {μFamily : ℝ × ℝ → ℝ} {κ : ℝ → ℝ} {x₀ κ' : ℝ}
    (hμ : ContDiffAt ℝ 2 μFamily (x₀, 0)) (hκ₀ : κ x₀ = 0) (hκ' : HasDerivAt κ κ' x₀)
    (hft : ∀ᶠ x in 𝓝 x₀, ∀ α : ℝ, μFamily (x, α) = μFamily (x, -α - κ x)) :
    meanAsymptoticCurrent μFamily x₀ = 0 ∧
      HasDerivAt (meanAsymptoticCurrent μFamily) (-linearResponseCoeff μFamily x₀) x₀ ∧
      (-κ') * equilibriumVarianceRate μFamily x₀ = 2 * linearResponseCoeff μFamily x₀ := by
  have hdiff_nhds : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), DifferentiableAt ℝ μFamily p :=
    (hμ.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  have hslice (x α : ℝ) (hp : DifferentiableAt ℝ μFamily (x, α)) :
      deriv (fun s ↦ μFamily (x, s)) α = fderiv ℝ μFamily (x, α) (0, 1) :=
    (hp.hasFDerivAt.comp_hasDerivAt α ((hasDerivAt_const α x).prodMk (hasDerivAt_id α))).deriv
  let D₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ μFamily p (0, 1)
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ μFamily) (x₀, 0))
  have hD₂ : HasFDerivAt D₂ L (x₀, 0) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x₀, 0)
      ((hμ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hJ_zero : meanAsymptoticCurrent μFamily x₀ = 0 := by
    have h0 : DifferentiableAt ℝ (fun α ↦ μFamily (x₀, α)) 0 :=
      (hμ.differentiableAt two_ne_zero).comp 0
        ((differentiableAt_const x₀).prodMk differentiableAt_id)
    rw [meanAsymptoticCurrent_def]
    exact deriv_zero_eq_zero_of_even_symm h0 fun α ↦ by simpa [hκ₀] using hft.self_of_nhds α
  have hc1 : ContinuousAt (fun x : ℝ ↦ (x, (0 : ℝ))) x₀ :=
    continuousAt_id.prodMk continuousAt_const
  have hc2 : Tendsto (fun x : ℝ ↦ (x, -κ x)) (𝓝 x₀) (𝓝 (x₀, 0)) := by
    simpa [hκ₀] using (continuousAt_id.prodMk hκ'.continuousAt.neg).tendsto
  have hJ_eq1 : meanAsymptoticCurrent μFamily =ᶠ[𝓝 x₀] D₂ ∘ fun x ↦ (x, 0) := by
    filter_upwards [hc1.eventually hdiff_nhds] with x hx
    exact hslice x 0 hx
  have hJ_eq2 : meanAsymptoticCurrent μFamily =ᶠ[𝓝 x₀] fun x ↦ -(D₂ ∘ fun y ↦ (y, -κ y)) x := by
    filter_upwards [hft, hc2.eventually hdiff_nhds] with x hftx hx
    have hfx : DifferentiableAt ℝ (fun α ↦ μFamily (x, α)) (-κ x) :=
      hx.comp (-κ x) ((differentiableAt_const x).prodMk differentiableAt_id)
    rw [meanAsymptoticCurrent_def, deriv_zero_eq_neg_deriv_of_symm hfx hftx, hslice x (-κ x) hx]
    rfl
  have hdJ1 : HasDerivAt (meanAsymptoticCurrent μFamily) (L (1, 0)) x₀ :=
    (hD₂.comp_hasDerivAt x₀
      ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ 0))).congr_of_eventuallyEq hJ_eq1
  have hdJ2 : HasDerivAt (meanAsymptoticCurrent μFamily) (-(L (1, -κ'))) x₀ := by
    have hD₂' : HasFDerivAt D₂ L (x₀, -κ x₀) := by simpa [hκ₀] using hD₂
    exact ((hD₂'.comp_hasDerivAt x₀ ((hasDerivAt_id x₀).prodMk hκ'.neg)).neg).congr_of_eventuallyEq
      hJ_eq2
  have hσ : equilibriumVarianceRate μFamily x₀ = L (0, 1) := by
    have hc3 : ContinuousAt (fun α : ℝ ↦ (x₀, α)) 0 := continuousAt_const.prodMk continuousAt_id
    have heq_α : deriv (fun s ↦ μFamily (x₀, s)) =ᶠ[𝓝 (0 : ℝ)] D₂ ∘ fun α ↦ (x₀, α) := by
      filter_upwards [hc3.eventually hdiff_nhds] with α hα
      exact hslice x₀ α hα
    have hd_α : HasDerivAt (deriv (fun s ↦ μFamily (x₀, s))) (L (0, 1)) 0 :=
      (hD₂.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) x₀).prodMk (hasDerivAt_id 0))).congr_of_eventuallyEq heq_α
    rw [equilibriumVarianceRate_def, hd_α.deriv]
  have hlin : (1, -κ') = ((1 : ℝ), (0 : ℝ)) - κ' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hu := hdJ1.unique hdJ2
  rw [hlin, map_sub, map_smul, smul_eq_mul] at hu
  have hD : linearResponseCoeff μFamily x₀ = -L (1, 0) := by
    rw [linearResponseCoeff_def, hdJ1.deriv]
  exact ⟨hJ_zero, by rwa [hD, neg_neg], by rw [hσ, hD]; linarith⟩

/-- **Thermal Einstein relation**: for `0 < kB`, `0 < T`, and a parametric energy-current CGF
`μFamily : ℝ × ℝ → ℝ` that is `C^2` at `(T, 0)` and satisfies the two-bath Fluctuation Theorem
`μFamily (T₂, α) = μFamily (T₂, -α - 1 / (kB * T₂) + 1 / (kB * T))` for all `T₂ > 0`, the
equilibrium current vanishes, `HasDerivAt J (-D_tilde) T`, and
`σ_tilde = 2 * kB * T ^ 2 * D_tilde`. -/
theorem thermal_einstein_relation {μFamily : ℝ × ℝ → ℝ} {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hμ : ContDiffAt ℝ 2 μFamily (T, 0))
    (hft : ∀ T₂ > 0, ∀ α : ℝ,
      μFamily (T₂, α) = μFamily (T₂, -α - 1 / (kB * T₂) + 1 / (kB * T)) ) :
    meanAsymptoticCurrent μFamily T = 0 ∧
      HasDerivAt (meanAsymptoticCurrent μFamily) (-linearResponseCoeff μFamily T) T ∧
      equilibriumVarianceRate μFamily T = 2 * kB * T ^ 2 * linearResponseCoeff μFamily T := by
  let κ : ℝ → ℝ := fun T₂ ↦ 1 / (kB * T₂) - 1 / (kB * T)
  have hκ_eq : κ = fun T₂ ↦ kB⁻¹ * T₂⁻¹ - 1 / (kB * T) := by
    ext T₂; simp [κ, one_div, _root_.mul_inv_rev, mul_comm]
  have hκ' : HasDerivAt κ (-(1 / (kB * T ^ 2))) T := by
    rw [hκ_eq]
    refine (((hasDerivAt_inv hT.ne').const_mul kB⁻¹).sub_const (1 / (kB * T))).congr_deriv ?_
    have hkB0 := hkB.ne'; have hT0 := hT.ne'; field_simp
  have hft_nhds : ∀ᶠ T₂ in 𝓝 T, ∀ α : ℝ, μFamily (T₂, α) = μFamily (T₂, -α - κ T₂) := by
    filter_upwards [Ioi_mem_nhds hT] with T₂ hT₂ α
    simpa [κ, sub_sub_eq_add_sub, sub_add] using hft T₂ hT₂ α
  obtain ⟨hJ0, hdJ, hrel⟩ :=
    einstein_relation_of_driving_symm hμ (show κ T = 0 from sub_self _) hκ' hft_nhds
  refine ⟨hJ0, hdJ, ?_⟩
  have hpos : kB * T ^ 2 ≠ 0 := mul_ne_zero hkB.ne' (pow_ne_zero 2 hT.ne')
  rw [neg_neg] at hrel
  calc equilibriumVarianceRate μFamily T
      = (kB * T ^ 2) * ((1 / (kB * T ^ 2)) * equilibriumVarianceRate μFamily T) := by
          field_simp [hpos]
    _ = (kB * T ^ 2) * (2 * linearResponseCoeff μFamily T) := by rw [hrel]
    _ = 2 * kB * T ^ 2 * linearResponseCoeff μFamily T := by ring

/-- Bidirectional two-bath Arrhenius Poisson jump CGF across a unit-energy barrier with forward
rate `γ₀ * exp (-1 / (kB * T))` and backward rate `γ₀ * exp (-1 / (kB * T₂))`. -/
noncomputable def twoBathBarrierCGF (γ₀ kB T : ℝ) (p : ℝ × ℝ) : ℝ :=
  γ₀ * (Real.exp (-1 / (kB * T)) * (Real.exp p.2 - 1) +
    Real.exp (-1 / (kB * p.1)) * (Real.exp (-p.2) - 1))
theorem twoBathBarrierCGF_def (γ₀ kB T : ℝ) (p : ℝ × ℝ) :
    twoBathBarrierCGF γ₀ kB T p =
      γ₀ * (Real.exp (-1 / (kB * T)) * (Real.exp p.2 - 1) +
        Real.exp (-1 / (kB * p.1)) * (Real.exp (-p.2) - 1)) := rfl

@[simp, grind =] theorem twoBathBarrierCGF_zero_right (γ₀ kB T T₂ : ℝ) :
    twoBathBarrierCGF γ₀ kB T (T₂, 0) = 0 := by simp [twoBathBarrierCGF_def]

/-- `twoBathBarrierCGF` satisfies the exact two-bath Fluctuation Theorem for all `T₂`. -/
theorem twoBathBarrierCGF_symm (γ₀ kB T T₂ α : ℝ) :
    twoBathBarrierCGF γ₀ kB T (T₂, α) =
      twoBathBarrierCGF γ₀ kB T (T₂, -α - 1 / (kB * T₂) + 1 / (kB * T)) := by
  simp only [twoBathBarrierCGF_def, mul_sub, mul_one, ← Real.exp_add]
  have h1 : -1 / (kB * T) + (-α - 1 / (kB * T₂) + 1 / (kB * T)) = -1 / (kB * T₂) + -α := by ring
  have h2 : -1 / (kB * T₂) + -(-α - 1 / (kB * T₂) + 1 / (kB * T)) = -1 / (kB * T) + α := by ring
  rw [h1, h2]; ring

/-- `twoBathBarrierCGF` is `C^2` at `(T, 0)` whenever `kB ≠ 0` and `T ≠ 0`. -/
theorem contDiffAt_twoBathBarrierCGF (γ₀ : ℝ) {kB T : ℝ} (hkB : kB ≠ 0) (hT : T ≠ 0) :
    ContDiffAt ℝ 2 (twoBathBarrierCGF γ₀ kB T) (T, 0) := by
  have hinv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ -1 / (kB * p.1)) (T, 0) :=
    contDiffAt_const.div (contDiffAt_const.mul contDiffAt_fst) (mul_ne_zero hkB hT)
  have hexp1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp p.2 - 1) (T, 0) :=
    (Real.contDiff_exp.contDiffAt.comp (T, 0) contDiffAt_snd).sub contDiffAt_const
  have hexp2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp (-p.2) - 1) (T, 0) :=
    (Real.contDiff_exp.contDiffAt.comp (T, 0) contDiffAt_snd.neg).sub contDiffAt_const
  exact contDiffAt_const.mul
    ((contDiffAt_const.mul hexp1).add ((Real.contDiff_exp.contDiffAt.comp (T, 0) hinv).mul hexp2))

/-- Equilibrium variance rate and positive thermal conductance of `twoBathBarrierCGF`. -/
theorem twoBathBarrierCGF_variance_and_conductance {γ₀ kB T : ℝ} (hγ₀ : 0 < γ₀) (hkB : 0 < kB)
    (hT : 0 < T) :
    equilibriumVarianceRate (twoBathBarrierCGF γ₀ kB T) T =
        2 * γ₀ * Real.exp (-1 / (kB * T)) ∧
      linearResponseCoeff (twoBathBarrierCGF γ₀ kB T) T =
        γ₀ * Real.exp (-1 / (kB * T)) / (kB * T ^ 2) ∧
      0 < equilibriumVarianceRate (twoBathBarrierCGF γ₀ kB T) T ∧
      0 < linearResponseCoeff (twoBathBarrierCGF γ₀ kB T) T := by
  let c : ℝ := γ₀ * Real.exp (-1 / (kB * T))
  have hslice : (fun α ↦ twoBathBarrierCGF γ₀ kB T (T, α)) =
      fun α ↦ c * (Real.exp α + Real.exp (-α) - 2) := by
    ext α; simp only [twoBathBarrierCGF_def, c]; ring
  have hd1 : ∀ α : ℝ, HasDerivAt (fun s ↦ c * (Real.exp s + Real.exp (-s) - 2))
      (c * (Real.exp α - Real.exp (-α))) α := fun α ↦ by
    have hneg : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-α)) α := by
      simpa using (((hasDerivAt_id α).neg).exp)
    exact ((((Real.hasDerivAt_exp α).add hneg).sub_const 2).const_mul c).congr_deriv (by ring)
  have hd1_eq : deriv (fun s ↦ twoBathBarrierCGF γ₀ kB T (T, s)) =
      fun α ↦ c * (Real.exp α - Real.exp (-α)) := by rw [hslice]; ext α; exact (hd1 α).deriv
  have hd2 : HasDerivAt (fun α ↦ c * (Real.exp α - Real.exp (-α))) (2 * c) 0 := by
    have hneg := (((hasDerivAt_id (0 : ℝ)).neg).exp).congr_deriv
      (by simp : Real.exp (-(0 : ℝ)) * -1 = -1)
    exact (((Real.hasDerivAt_exp 0).sub hneg).const_mul c).congr_deriv (by simp; ring)
  have hσ : equilibriumVarianceRate (twoBathBarrierCGF γ₀ kB T) T =
      2 * γ₀ * Real.exp (-1 / (kB * T)) := by
    rw [equilibriumVarianceRate_def, hd1_eq, hd2.deriv]; dsimp [c]; ring
  obtain ⟨_, _, heinstein⟩ := thermal_einstein_relation hkB hT
    (contDiffAt_twoBathBarrierCGF γ₀ hkB.ne' hT.ne')
    (fun T₂ _ α ↦ twoBathBarrierCGF_symm γ₀ kB T T₂ α)
  have hD : linearResponseCoeff (twoBathBarrierCGF γ₀ kB T) T =
      γ₀ * Real.exp (-1 / (kB * T)) / (kB * T ^ 2) := by
    have hden : 2 * kB * T ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hkB.ne') (pow_ne_zero 2 hT.ne')
    rw [hσ] at heinstein
    apply mul_left_cancel₀ hden
    rw [← heinstein]
    have hkB0 := hkB.ne'; have hT0 := hT.ne'; field_simp
  refine ⟨hσ, hD, ?_, ?_⟩
  · rw [hσ]; positivity
  · rw [hD]; positivity

/-- **Concrete intended-domain non-vacuity witness for the Thermal Einstein relation**: for every
`kB > 0` and `T > 0`, there exists a normalized `C^2` two-bath CGF satisfying the Fluctuation
Theorem with `σ_tilde > 0` and `D_tilde > 0`. -/
theorem exists_thermal_einstein_positive_conductance {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    ∃ μFamily : ℝ × ℝ → ℝ,
      ContDiffAt ℝ 2 μFamily (T, 0) ∧ (∀ T₂, μFamily (T₂, 0) = 0) ∧
      (∀ T₂ > 0, ∀ α, μFamily (T₂, α) = μFamily (T₂, -α - 1 / (kB * T₂) + 1 / (kB * T))) ∧
      meanAsymptoticCurrent μFamily T = 0 ∧
      equilibriumVarianceRate μFamily T = 2 * kB * T ^ 2 * linearResponseCoeff μFamily T ∧
      0 < equilibriumVarianceRate μFamily T ∧ 0 < linearResponseCoeff μFamily T := by
  obtain ⟨hJ0, _, heinst⟩ := thermal_einstein_relation hkB hT
    (contDiffAt_twoBathBarrierCGF 1 hkB.ne' hT.ne')
    (fun T₂ _ α ↦ twoBathBarrierCGF_symm 1 kB T T₂ α)
  obtain ⟨_, _, hσ_pos, hD_pos⟩ := twoBathBarrierCGF_variance_and_conductance zero_lt_one hkB hT
  exact ⟨twoBathBarrierCGF 1 kB T, contDiffAt_twoBathBarrierCGF 1 hkB.ne' hT.ne',
    twoBathBarrierCGF_zero_right 1 kB T, fun T₂ _ α ↦ twoBathBarrierCGF_symm 1 kB T T₂ α,
    hJ0, heinst, hσ_pos, hD_pos⟩

end ThermalEinstein

/-! ### Section 6.2: Particle-Current, Chemical-Potential, and Density Einstein Relations -/

section ParticleCurrentEinstein

/-- **Chemical-potential Einstein relation**: for `0 < kB`, `0 < T`, and a `C^2` family
`μChem : ℝ × ℝ → ℝ` satisfying `μChem (μ₂, α) = μChem (μ₂, -α - (μ₁ - μ₂) / (kB * T))`, the
equilibrium current vanishes, `HasDerivAt J (-D_chem) μ₁`, and `σ_chem = 2 * kB * T * D_chem`. -/
theorem chemical_einstein_relation {μChem : ℝ × ℝ → ℝ} {kB T μ₁ : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hμ : ContDiff ℝ 2 μChem)
    (hft : ∀ μ₂ α : ℝ, μChem (μ₂, α) = μChem (μ₂, -α - (μ₁ - μ₂) / (kB * T))) :
    meanAsymptoticCurrent μChem μ₁ = 0 ∧
      HasDerivAt (meanAsymptoticCurrent μChem) (-linearResponseCoeff μChem μ₁) μ₁ ∧
      equilibriumVarianceRate μChem μ₁ = 2 * kB * T * linearResponseCoeff μChem μ₁ := by
  let κ : ℝ → ℝ := fun μ₂ ↦ (μ₁ - μ₂) / (kB * T)
  have hκ' : HasDerivAt κ (-(1 / (kB * T))) μ₁ :=
    (((hasDerivAt_const μ₁ μ₁).sub (hasDerivAt_id μ₁)).div_const (kB * T)).congr_deriv (by ring)
  obtain ⟨hJ0, hdJ, hrel⟩ := einstein_relation_of_driving_symm hμ.contDiffAt
    (show κ μ₁ = 0 by simp [κ]) hκ' (Eventually.of_forall hft)
  refine ⟨hJ0, hdJ, ?_⟩
  have hpos : kB * T ≠ 0 := mul_ne_zero hkB.ne' hT.ne'
  rw [neg_neg] at hrel
  calc equilibriumVarianceRate μChem μ₁
      = (kB * T) * ((1 / (kB * T)) * equilibriumVarianceRate μChem μ₁) := by field_simp [hpos]
    _ = (kB * T) * (2 * linearResponseCoeff μChem μ₁) := by rw [hrel]
    _ = 2 * kB * T * linearResponseCoeff μChem μ₁ := by ring

/-- Extensive thermodynamic free energy `F(V, N) = V * f(N / V)` for free-energy density `f`. -/
noncomputable def extensiveFreeEnergy (f : ℝ → ℝ) (V N : ℝ) : ℝ := V * f (N / V)
theorem extensiveFreeEnergy_def (f : ℝ → ℝ) (V N : ℝ) :
    extensiveFreeEnergy f V N = V * f (N / V) := rfl

/-- **Thermodynamic chemical-potential identity**: `∂_N (V * f(N / V)) = f'(N / V)` for `V ≠ 0`. -/
theorem hasDerivAt_extensiveFreeEnergy {f : ℝ → ℝ} {V N : ℝ} (hV : V ≠ 0)
    (hf : DifferentiableAt ℝ f (N / V)) :
    HasDerivAt (extensiveFreeEnergy f V) (deriv f (N / V)) N := by
  have hd : HasDerivAt (fun n ↦ V * f (n / V)) (V * (deriv f (N / V) * (1 / V))) N :=
    (hf.hasDerivAt.comp N ((hasDerivAt_id N).div_const V)).const_mul V
  exact hd.congr_deriv (by field_simp [hV])

/-- `deriv` form of `hasDerivAt_extensiveFreeEnergy`. -/
theorem deriv_extensiveFreeEnergy {f : ℝ → ℝ} {V N : ℝ} (hV : V ≠ 0)
    (hf : DifferentiableAt ℝ f (N / V)) :
    deriv (extensiveFreeEnergy f V) N = deriv f (N / V) :=
  (hasDerivAt_extensiveFreeEnergy hV hf).deriv

/-- Density-parametrized response coefficient `D_hat(ρ₁) = -∂_{ρ₂} J(chemPot ρ₂)|_{ρ₂ = ρ₁}`. -/
noncomputable def densityResponseCoeff (μChem : ℝ × ℝ → ℝ) (chemPot : ℝ → ℝ) (ρ₁ : ℝ) : ℝ :=
  -deriv (fun ρ₂ ↦ meanAsymptoticCurrent μChem (chemPot ρ₂)) ρ₁
theorem densityResponseCoeff_def (μChem : ℝ × ℝ → ℝ) (chemPot : ℝ → ℝ) (ρ₁ : ℝ) :
    densityResponseCoeff μChem chemPot ρ₁ =
      -deriv (fun ρ₂ ↦ meanAsymptoticCurrent μChem (chemPot ρ₂)) ρ₁ := rfl

/-- Density-parametrized equilibrium variance rate `σ_hat(ρ₁) = σ_chem(chemPot ρ₁)`. -/
noncomputable def densityVarianceRate (μChem : ℝ × ℝ → ℝ) (chemPot : ℝ → ℝ) (ρ₁ : ℝ) : ℝ :=
  equilibriumVarianceRate μChem (chemPot ρ₁)
theorem densityVarianceRate_def (μChem : ℝ × ℝ → ℝ) (chemPot : ℝ → ℝ) (ρ₁ : ℝ) :
    densityVarianceRate μChem chemPot ρ₁ = equilibriumVarianceRate μChem (chemPot ρ₁) := rfl

/-- Chain-rule relation `D_hat(ρ₁) = D_chem(chemPot ρ₁) * chemPot'(ρ₁)`. -/
theorem densityResponseCoeff_eq_mul_deriv {μChem : ℝ × ℝ → ℝ} {chemPot : ℝ → ℝ} {kB T ρ₁ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hμ : ContDiff ℝ 2 μChem)
    (hft : ∀ μ₂ α : ℝ, μChem (μ₂, α) = μChem (μ₂, -α - (chemPot ρ₁ - μ₂) / (kB * T)))
    (hchem : DifferentiableAt ℝ chemPot ρ₁) :
    densityResponseCoeff μChem chemPot ρ₁ =
      linearResponseCoeff μChem (chemPot ρ₁) * deriv chemPot ρ₁ := by
  obtain ⟨_, hdJ, _⟩ := chemical_einstein_relation hkB hT hμ hft
  have hcomp : HasDerivAt (meanAsymptoticCurrent μChem ∘ chemPot)
      (-linearResponseCoeff μChem (chemPot ρ₁) * deriv chemPot ρ₁) ρ₁ :=
    hdJ.comp ρ₁ hchem.hasDerivAt
  rw [densityResponseCoeff_def]
  change -deriv (meanAsymptoticCurrent μChem ∘ chemPot) ρ₁ = _
  rw [hcomp.deriv, neg_mul, neg_neg]

/-- **Density Einstein relation**: `D_hat(ρ₁) = (σ_hat(ρ₁) / (2 * kB * T)) * f''(ρ₁)`. -/
theorem density_einstein_relation {μChem : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {kB T ρ₁ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hμ : ContDiff ℝ 2 μChem)
    (hft : ∀ μ₂ α : ℝ, μChem (μ₂, α) = μChem (μ₂, -α - (deriv f ρ₁ - μ₂) / (kB * T)))
    (hf'' : DifferentiableAt ℝ (deriv f) ρ₁) :
    densityResponseCoeff μChem (deriv f) ρ₁ =
      (densityVarianceRate μChem (deriv f) ρ₁ / (2 * kB * T)) * deriv (deriv f) ρ₁ := by
  obtain ⟨_, _, heinst⟩ := chemical_einstein_relation hkB hT hμ hft
  rw [densityResponseCoeff_eq_mul_deriv hkB hT hμ hft hf'', densityVarianceRate_def, heinst]
  have hkB0 := hkB.ne'; have hT0 := hT.ne'; field_simp

/-- **Reduced-unit density Einstein relation**: for `kB * T = 1` and `σ_hat(ρ₁) ≠ 0`,
`2 * D_hat(ρ₁) / σ_hat(ρ₁) = f''(ρ₁)`. -/
theorem density_einstein_unit_temp {μChem : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {kB T ρ₁ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hkBT : kB * T = 1) (hμ : ContDiff ℝ 2 μChem)
    (hft : ∀ μ₂ α : ℝ, μChem (μ₂, α) = μChem (μ₂, -α - (deriv f ρ₁ - μ₂) / (kB * T)))
    (hf'' : DifferentiableAt ℝ (deriv f) ρ₁)
    (hσ : densityVarianceRate μChem (deriv f) ρ₁ ≠ 0) :
    2 * densityResponseCoeff μChem (deriv f) ρ₁ / densityVarianceRate μChem (deriv f) ρ₁ =
      deriv (deriv f) ρ₁ := by
  have hd := density_einstein_relation hkB hT hμ hft hf''
  rw [show 2 * kB * T = 2 by linarith] at hd
  rw [hd]; field_simp [hσ]

end ParticleCurrentEinstein

/-! ### Section 6.3: Three Heat Baths and Onsager Reciprocity -/

section OnsagerRelations

/-- Local detailed balance for a discrete-time Markov matrix `M` coupled to three heat baths at
temperatures `T₁, T₂, T₃` with antisymmetric transition energy increments `q₁, q₂, q₃`. -/
def HasThreeBathBalance {S : Type*} (M : Matrix S S ℝ) (q₁ q₂ q₃ : S → S → ℝ)
    (kB T₁ T₂ T₃ : ℝ) : Prop :=
  (∀ c c' : S, q₁ c c' = -q₁ c' c) ∧ (∀ c c' : S, q₂ c c' = -q₂ c' c) ∧
  (∀ c c' : S, q₃ c c' = -q₃ c' c) ∧
  ∀ c' c : S, M c' c = M c c' *
    Real.exp (-(q₁ c' c / (kB * T₁) + q₂ c' c / (kB * T₂) + q₃ c' c / (kB * T₃)))

theorem hasThreeBathBalance_def {S : Type*} (M : Matrix S S ℝ) (q₁ q₂ q₃ : S → S → ℝ)
    (kB T₁ T₂ T₃ : ℝ) : HasThreeBathBalance M q₁ q₂ q₃ kB T₁ T₂ T₃ ↔
      (∀ c c' : S, q₁ c c' = -q₁ c' c) ∧ (∀ c c' : S, q₂ c c' = -q₂ c' c) ∧
      (∀ c c' : S, q₃ c c' = -q₃ c' c) ∧
      ∀ c' c : S, M c' c = M c c' *
        Real.exp (-(q₁ c' c / (kB * T₁) + q₂ c' c / (kB * T₂) + q₃ c' c / (kB * T₃))) := Iff.rfl

@[simp, grind =] theorem hasThreeBathBalance_iff {S : Type*} {M : Matrix S S ℝ}
    {q₁ q₂ q₃ : S → S → ℝ} {kB T₁ T₂ T₃ : ℝ} : HasThreeBathBalance M q₁ q₂ q₃ kB T₁ T₂ T₃ ↔
      (∀ c c' : S, q₁ c c' = -q₁ c' c) ∧ (∀ c c' : S, q₂ c c' = -q₂ c' c) ∧
      (∀ c c' : S, q₃ c c' = -q₃ c' c) ∧
      ∀ c' c : S, M c' c = M c c' *
        Real.exp (-(q₁ c' c / (kB * T₁) + q₂ c' c / (kB * T₂) + q₃ c' c / (kB * T₃))) := Iff.rfl

/-- Endpoint-conditioned trajectory weight summing `∏ τ : Fin t, M (ω (τ + 1)) (ω τ)` over `t`-step
paths `ω : Fin (t + 1) → S` from `c₀` to `c_t` with bath energy fluxes `(Q₁, Q₂, Q₃)`. -/
noncomputable def threeBathJointWeight {S : Type*} [Fintype S] (M : Matrix S S ℝ)
    (q₁ q₂ q₃ : S → S → ℝ) (t : ℕ) (c₀ c_t : S) (Q₁ Q₂ Q₃ : ℝ) : ℝ := by
  classical exact ∑ ω : {ω : Fin (t + 1) → S //
      ω 0 = c₀ ∧ ω (Fin.last t) = c_t ∧
      trajectoryCurrent q₁ ω = Q₁ ∧ trajectoryCurrent q₂ ω = Q₂ ∧ trajectoryCurrent q₃ ω = Q₃},
    ∏ τ : Fin t, M (ω.1 τ.succ) (ω.1 τ.castSucc)

theorem threeBathJointWeight_def {S : Type*} [Fintype S] (M : Matrix S S ℝ)
    (q₁ q₂ q₃ : S → S → ℝ) (t : ℕ) (c₀ c_t : S) (Q₁ Q₂ Q₃ : ℝ) :
    threeBathJointWeight M q₁ q₂ q₃ t c₀ c_t Q₁ Q₂ Q₃ = by
      classical exact ∑ ω : {ω : Fin (t + 1) → S //
          ω 0 = c₀ ∧ ω (Fin.last t) = c_t ∧
          trajectoryCurrent q₁ ω = Q₁ ∧ trajectoryCurrent q₂ ω = Q₂ ∧ trajectoryCurrent q₃ ω = Q₃},
        ∏ τ : Fin t, M (ω.1 τ.succ) (ω.1 τ.castSucc) := rfl

private lemma fin_rev_succ_eq {t : ℕ} (τ : Fin t) : Fin.rev τ.succ = (Fin.rev τ).castSucc := by
  ext; simp [Fin.rev]

private lemma fin_rev_castSucc_eq {t : ℕ} (τ : Fin t) : Fin.rev τ.castSucc = (Fin.rev τ).succ := by
  ext; simp [Fin.rev]; omega

private lemma trajectoryCurrent_rev {S : Type*} {q : S → S → ℝ}
    (hq : ∀ c c' : S, q c c' = -q c' c) {t : ℕ} (ω : Fin (t + 1) → S) :
    trajectoryCurrent q (fun k ↦ ω (Fin.rev k)) = -trajectoryCurrent q ω := by
  let revEquiv : Fin t ≃ Fin t := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  rw [trajectoryCurrent_def, trajectoryCurrent_def]
  simp_rw [fin_rev_succ_eq, fin_rev_castSucc_eq]
  refine (Equiv.sum_comp revEquiv (fun σ : Fin t ↦ q (ω σ.castSucc) (ω σ.succ))).trans ?_
  rw [Finset.sum_congr rfl fun σ _ ↦ hq (ω σ.castSucc) (ω σ.succ), Finset.sum_neg_distrib]

/-- **Three-bath finite-time Fluctuation Theorem**: under `HasThreeBathBalance`, reversing
trajectories `ω ↦ ω ∘ Fin.rev` relates forward flux weights `(Q₁, Q₂, Q₃)` from `c₀` to `c_t` to
backward flux weights `(-Q₁, -Q₂, -Q₃)` from `c_t` to `c₀`. -/
theorem threeBathJointWeight_symm {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    {q₁ q₂ q₃ : S → S → ℝ} {kB T₁ T₂ T₃ : ℝ}
    (hbal : HasThreeBathBalance M q₁ q₂ q₃ kB T₁ T₂ T₃) (t : ℕ) (c₀ c_t : S) (Q₁ Q₂ Q₃ : ℝ) :
    threeBathJointWeight M q₁ q₂ q₃ t c₀ c_t Q₁ Q₂ Q₃ =
      threeBathJointWeight M q₁ q₂ q₃ t c_t c₀ (-Q₁) (-Q₂) (-Q₃) *
        Real.exp (-(Q₁ / (kB * T₁) + Q₂ / (kB * T₂) + Q₃ / (kB * T₃))) := by
  classical
  obtain ⟨hq₁, hq₂, hq₃, hM⟩ := hbal
  let Path (a b : S) (x₁ x₂ x₃ : ℝ) :=
    {ω : Fin (t + 1) → S // ω 0 = a ∧ ω (Fin.last t) = b ∧
      trajectoryCurrent q₁ ω = x₁ ∧ trajectoryCurrent q₂ ω = x₂ ∧ trajectoryCurrent q₃ ω = x₃}
  let revFn : (Fin (t + 1) → S) → (Fin (t + 1) → S) := fun ω k ↦ ω (Fin.rev k)
  have hrev_inv : ∀ ω, revFn (revFn ω) = ω := fun ω ↦ funext fun k ↦ by simp [revFn]
  have hmem : ∀ {a b x₁ x₂ x₃} (ω : Path a b x₁ x₂ x₃),
      revFn ω.1 0 = b ∧ revFn ω.1 (Fin.last t) = a ∧
      trajectoryCurrent q₁ (revFn ω.1) = -x₁ ∧ trajectoryCurrent q₂ (revFn ω.1) = -x₂ ∧
      trajectoryCurrent q₃ (revFn ω.1) = -x₃ := fun ω ↦
    ⟨by simpa [revFn] using ω.2.2.1, by simpa [revFn] using ω.2.1,
     by rw [trajectoryCurrent_rev hq₁, ω.2.2.2.1],
     by rw [trajectoryCurrent_rev hq₂, ω.2.2.2.2.1],
     by rw [trajectoryCurrent_rev hq₃, ω.2.2.2.2.2]⟩
  let e : Path c₀ c_t Q₁ Q₂ Q₃ ≃ Path c_t c₀ (-Q₁) (-Q₂) (-Q₃) :=
    { toFun := fun ω ↦ ⟨revFn ω.1, hmem ω⟩
      invFun := fun ω' ↦ ⟨revFn ω'.1, by simpa only [neg_neg] using hmem ω'⟩
      left_inv := fun ω ↦ Subtype.ext (hrev_inv ω.1)
      right_inv := fun ω' ↦ Subtype.ext (hrev_inv ω'.1) }
  let revStep : Fin t ≃ Fin t := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  rw [threeBathJointWeight_def, threeBathJointWeight_def, Finset.sum_mul, ← e.sum_comp]
  refine Fintype.sum_congr _ _ fun ω ↦ ?_
  have hprod_step : (∏ τ : Fin t, M (ω.1 τ.succ) (ω.1 τ.castSucc)) =
      (∏ τ : Fin t, M (ω.1 τ.castSucc) (ω.1 τ.succ)) *
        Real.exp (∑ τ : Fin t, -(q₁ (ω.1 τ.succ) (ω.1 τ.castSucc) / (kB * T₁) +
          q₂ (ω.1 τ.succ) (ω.1 τ.castSucc) / (kB * T₂) +
          q₃ (ω.1 τ.succ) (ω.1 τ.castSucc) / (kB * T₃))) := by
    rw [Finset.prod_congr rfl fun τ _ ↦ hM (ω.1 τ.succ) (ω.1 τ.castSucc),
      Finset.prod_mul_distrib, Real.exp_sum]
  have hrev_prod : (∏ τ : Fin t, M ((e ω).1 τ.succ) ((e ω).1 τ.castSucc)) =
      ∏ τ : Fin t, M (ω.1 τ.castSucc) (ω.1 τ.succ) := by
    change (∏ τ : Fin t, M (ω.1 (Fin.rev τ.succ)) (ω.1 (Fin.rev τ.castSucc))) = _
    simp_rw [fin_rev_succ_eq, fin_rev_castSucc_eq]
    exact revStep.prod_comp (fun σ : Fin t ↦ M (ω.1 σ.castSucc) (ω.1 σ.succ))
  have hsum_exp : (∑ τ : Fin t, -(q₁ (ω.1 τ.succ) (ω.1 τ.castSucc) / (kB * T₁) +
      q₂ (ω.1 τ.succ) (ω.1 τ.castSucc) / (kB * T₂) +
      q₃ (ω.1 τ.succ) (ω.1 τ.castSucc) / (kB * T₃))) =
      -(Q₁ / (kB * T₁) + Q₂ / (kB * T₂) + Q₃ / (kB * T₃)) := by
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div,
      ← trajectoryCurrent_def, ← trajectoryCurrent_def, ← trajectoryCurrent_def,
      ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2]
  rw [hprod_step, hrev_prod, hsum_exp]

/-- Under energy conservation `Q₃ = -Q₁ - Q₂`, the three-bath time-reversal factor reduces to the
two-flux affinity `Q₁ * (1 / (kB * T₃) - 1 / (kB * T₁)) + Q₂ * (1 / (kB * T₃) - 1 / (kB * T₂))`. -/
theorem threeBathJointWeight_conserved_symm {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    {q₁ q₂ q₃ : S → S → ℝ} {kB T₁ T₂ T₃ : ℝ}
    (hbal : HasThreeBathBalance M q₁ q₂ q₃ kB T₁ T₂ T₃) (t : ℕ) (c₀ c_t : S)
    {Q₁ Q₂ Q₃ : ℝ} (hcons : Q₃ = -Q₁ - Q₂) :
    threeBathJointWeight M q₁ q₂ q₃ t c₀ c_t Q₁ Q₂ Q₃ =
      threeBathJointWeight M q₁ q₂ q₃ t c_t c₀ (-Q₁) (-Q₂) (-Q₃) *
        Real.exp (Q₁ * (1 / (kB * T₃) - 1 / (kB * T₁)) +
          Q₂ * (1 / (kB * T₃) - 1 / (kB * T₂))) := by
  rw [threeBathJointWeight_symm hbal t c₀ c_t Q₁ Q₂ Q₃, hcons]; congr 2; ring

/-- Real-valued bivariate CGF `μTilde(α₁, α₂) = sSup {α₁ * q₁ + α₂ * q₂ - I(q₁, q₂)}`. -/
noncomputable def twoFluxCGF (I : ℝ × ℝ → ℝ) (α₁ α₂ : ℝ) : ℝ :=
  sSup (Set.range fun q : ℝ × ℝ ↦ α₁ * q.1 + α₂ * q.2 - I q)
theorem twoFluxCGF_def (I : ℝ × ℝ → ℝ) (α₁ α₂ : ℝ) :
    twoFluxCGF I α₁ α₂ = sSup (Set.range fun q : ℝ × ℝ ↦ α₁ * q.1 + α₂ * q.2 - I q) := rfl

/-- Guarded Fenchel–Young lower bound for `twoFluxCGF` under `BddAbove`. -/
theorem le_twoFluxCGF {I : ℝ × ℝ → ℝ} {α₁ α₂ : ℝ}
    (hbdd : BddAbove (Set.range fun q : ℝ × ℝ ↦ α₁ * q.1 + α₂ * q.2 - I q)) (q : ℝ × ℝ) :
    α₁ * q.1 + α₂ * q.2 - I q ≤ twoFluxCGF I α₁ α₂ :=
  le_csSup hbdd ⟨q, rfl⟩

/-- Upper boundedness of the bivariate Legendre integrand transfers across `α_i ↦ -α_i - γ_i`. -/
theorem bddAbove_twoFluxCGF_symm {I : ℝ × ℝ → ℝ} {γ₁ γ₂ α₁ α₂ : ℝ}
    (hsym : ∀ q₁ q₂ : ℝ, I (q₁, q₂) = I (-q₁, -q₂) - q₁ * γ₁ - q₂ * γ₂)
    (hbdd : BddAbove (Set.range fun q : ℝ × ℝ ↦ α₁ * q.1 + α₂ * q.2 - I q)) :
    BddAbove (Set.range fun q : ℝ × ℝ ↦ (-α₁ - γ₁) * q.1 + (-α₂ - γ₂) * q.2 - I q) := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨q₁, q₂⟩, rfl⟩
  dsimp only
  rw [show (-α₁ - γ₁) * q₁ + (-α₂ - γ₂) * q₂ - I (q₁, q₂) =
      α₁ * (-q₁) + α₂ * (-q₂) - I (-q₁, -q₂) by rw [hsym q₁ q₂]; ring]
  exact hB ⟨(-q₁, -q₂), rfl⟩

/-- **Two-flux CGF Fluctuation Theorem**: if `I(q₁, q₂) = I(-q₁, -q₂) - q₁ * γ₁ - q₂ * γ₂` and the
bivariate Legendre integrand is bounded above, then
`twoFluxCGF I α₁ α₂ = twoFluxCGF I (-α₁ - γ₁) (-α₂ - γ₂)`. -/
theorem twoFluxCGF_symm {I : ℝ × ℝ → ℝ} {γ₁ γ₂ α₁ α₂ : ℝ}
    (hsym : ∀ q₁ q₂ : ℝ, I (q₁, q₂) = I (-q₁, -q₂) - q₁ * γ₁ - q₂ * γ₂)
    (hbdd : BddAbove (Set.range fun q : ℝ × ℝ ↦ α₁ * q.1 + α₂ * q.2 - I q)) :
    twoFluxCGF I α₁ α₂ = twoFluxCGF I (-α₁ - γ₁) (-α₂ - γ₂) := by
  have hbdd' := bddAbove_twoFluxCGF_symm hsym hbdd
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
  · rintro _ ⟨⟨q₁, q₂⟩, rfl⟩
    dsimp only
    have hid : α₁ * q₁ + α₂ * q₂ - I (q₁, q₂) =
        (-α₁ - γ₁) * (-q₁) + (-α₂ - γ₂) * (-q₂) - I (-q₁, -q₂) := by linarith [hsym q₁ q₂]
    rw [hid]; exact le_twoFluxCGF hbdd' (-q₁, -q₂)
  · rintro _ ⟨⟨q₁, q₂⟩, rfl⟩
    dsimp only
    have hid : (-α₁ - γ₁) * q₁ + (-α₂ - γ₂) * q₂ - I (q₁, q₂) =
        α₁ * (-q₁) + α₂ * (-q₂) - I (-q₁, -q₂) := by rw [hsym q₁ q₂]; ring
    rw [hid]; exact le_twoFluxCGF hbdd (-q₁, -q₂)

/-- Asymptotic mean energy flux `J_i(Tvec) = ∂_{α_i} μOnsager(Tvec, α)|_{α = 0}` from bath `i`. -/
noncomputable def onsagerCurrent (μOnsager : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (i : Fin 2) (Tvec : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ (μOnsager Tvec) 0 (Pi.single i 1)
theorem onsagerCurrent_def (μOnsager : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (i : Fin 2) (Tvec : Fin 2 → ℝ) :
    onsagerCurrent μOnsager i Tvec = fderiv ℝ (μOnsager Tvec) 0 (Pi.single i 1) := rfl

/-- Onsager linear-response matrix `M_{ij} = ∂_{T_j} J_i(Tvec)|_{Tvec = (T, T)}`. -/
noncomputable def onsagerMatrix (μOnsager : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (T : ℝ) (i j : Fin 2) : ℝ :=
  fderiv ℝ (onsagerCurrent μOnsager i) (fun _ ↦ T) (Pi.single j 1)
theorem onsagerMatrix_def (μOnsager : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (T : ℝ) (i j : Fin 2) :
    onsagerMatrix μOnsager T i j =
      fderiv ℝ (onsagerCurrent μOnsager i) (fun _ ↦ T) (Pi.single j 1) := rfl

private lemma fderiv_zero_neg_of_affine_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℝ} {w : V} (hg : DifferentiableAt ℝ g w) (hsym : ∀ α : V, g α = g (-α + w)) (v : V) :
    fderiv ℝ g 0 v = -fderiv ℝ g w v := by
  have haff : HasFDerivAt (fun α : V ↦ -α + w) (-ContinuousLinearMap.id ℝ V) 0 :=
    (hasFDerivAt_id (0 : V)).neg.add_const w
  have hg' : HasFDerivAt g (fderiv ℝ g w) (-(0 : V) + w) := by simpa using hg.hasFDerivAt
  have hcomp := hg'.comp (0 : V) haff
  rw [show (g ∘ fun α : V ↦ -α + w) = g from funext fun α ↦ (hsym α).symm] at hcomp
  rw [hcomp.fderiv]; simp

/-- **Local Onsager linear-response and reciprocity theorem**: if `Function.uncurry μOnsager` is
`C^2` at `(fun _ ↦ T, 0)` with `0 < kB`, `0 < T` and satisfies the three-bath Fluctuation Theorem
for `T₁ > 0, T₂ > 0`, then equilibrium fluxes vanish, `onsagerMatrix` equals `1 / (2 * kB * T ^ 2)`
times the equilibrium second partial wrt `α`, and `onsagerMatrix μOnsager T 0 1 = ... 1 0`. -/
theorem onsager_linear_response_of_contDiffAt {μOnsager : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hμ : ContDiffAt ℝ 2 (Function.uncurry μOnsager) (fun _ ↦ T, 0))
    (hft : ∀ T₁ > 0, ∀ T₂ > 0, ∀ α₁ α₂ : ℝ,
      μOnsager ![T₁, T₂] ![α₁, α₂] =
        μOnsager ![T₁, T₂]
          ![-α₁ - 1 / (kB * T) + 1 / (kB * T₁), -α₂ - 1 / (kB * T) + 1 / (kB * T₂)]) :
    (∀ i : Fin 2, onsagerCurrent μOnsager i (fun _ ↦ T) = 0) ∧
      (∀ i j : Fin 2, onsagerMatrix μOnsager T i j =
        (1 / (2 * kB * T ^ 2)) *
          fderiv ℝ (fun α ↦ fderiv ℝ (μOnsager (fun _ ↦ T)) α (Pi.single i 1)) 0
            (Pi.single j 1)) ∧
      onsagerMatrix μOnsager T 0 1 = onsagerMatrix μOnsager T 1 0 := by
  let F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := Function.uncurry μOnsager
  let Teq : Fin 2 → ℝ := fun _ ↦ T
  let p₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (Teq, 0)
  let ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Tvec m ↦ 1 / (kB * Tvec m) - 1 / (kB * T)
  have hψ0 : ψ Teq = 0 := by ext m; simp [ψ, Teq]
  have hpos_nhds : ∀ᶠ Tvec : Fin 2 → ℝ in 𝓝 Teq, 0 < Tvec 0 ∧ 0 < Tvec 1 :=
    (((continuous_apply (0 : Fin 2)).tendsto Teq).eventually (Ioi_mem_nhds hT)).and
      (((continuous_apply (1 : Fin 2)).tendsto Teq).eventually (Ioi_mem_nhds hT))
  have hft_vec :
      ∀ᶠ Tvec : Fin 2 → ℝ in 𝓝 Teq, ∀ α : Fin 2 → ℝ,
        μOnsager Tvec α = μOnsager Tvec (-α + ψ Tvec) := by
    filter_upwards [hpos_nhds] with Tvec ⟨h0, h1⟩ α
    have hTvec : ![Tvec 0, Tvec 1] = Tvec := by ext m; fin_cases m <;> rfl
    have hα : ![α 0, α 1] = α := by ext m; fin_cases m <;> rfl
    have hsh : ![-(α 0) - 1 / (kB * T) + 1 / (kB * Tvec 0),
        -(α 1) - 1 / (kB * T) + 1 / (kB * Tvec 1)] = -α + ψ Tvec := by
      ext m; fin_cases m <;> simp [ψ] <;> ring
    simpa only [hTvec, hα, hsh] using hft (Tvec 0) h0 (Tvec 1) h1 (α 0) (α 1)
  have hdiff_nhds : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ F p :=
    (hμ.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  have hslice (Tvec α : Fin 2 → ℝ) (hp : DifferentiableAt ℝ F (Tvec, α)) (v : Fin 2 → ℝ) :
      fderiv ℝ (μOnsager Tvec) α v = fderiv ℝ F (Tvec, α) (0, v) := by
    have hd : HasFDerivAt (μOnsager Tvec)
        ((fderiv ℝ F (Tvec, α)).comp (ContinuousLinearMap.inr ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) α :=
      hp.hasFDerivAt.comp α (hasFDerivAt_prodMk_right Tvec α)
    rw [hd.fderiv]; rfl
  let H := fderiv ℝ (fderiv ℝ F) p₀
  have hH : HasFDerivAt (fderiv ℝ F) H p₀ :=
    ((hμ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  let eval (i : Fin 2) : ((Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : Fin 2 → ℝ), Pi.single i (1 : ℝ))
  let Φ (i : Fin 2) : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun p ↦ eval i (fderiv ℝ F p)
  have hΦ (i : Fin 2) : HasFDerivAt (Φ i) ((eval i).comp H) p₀ :=
    (eval i).hasFDerivAt.comp p₀ hH
  let c_inv : ℝ := -(1 / (kB * T ^ 2))
  have hψ_deriv : HasFDerivAt ψ (c_inv • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) Teq := by
    have hpi : HasFDerivAt ψ
        (ContinuousLinearMap.pi fun m ↦
          c_inv • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m) Teq := by
      rw [hasFDerivAt_pi]; intro m
      have h1d : HasDerivAt (fun x : ℝ ↦ 1 / (kB * x) - 1 / (kB * T)) c_inv (Teq m) := by
        have heq : (fun x : ℝ ↦ 1 / (kB * x) - 1 / (kB * T)) =
            fun x ↦ kB⁻¹ * x⁻¹ - 1 / (kB * T) := by
          ext x; simp [one_div, _root_.mul_inv_rev, mul_comm]
        rw [heq]
        refine (((hasDerivAt_inv hT.ne').const_mul kB⁻¹).sub_const (1 / (kB * T))).congr_deriv ?_
        dsimp [c_inv]; have hkB0 := hkB.ne'; have hT0 := hT.ne'; field_simp
      exact h1d.comp_hasFDerivAt Teq
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m).hasFDerivAt
    exact hpi.congr_fderiv (by ext v m; simp)
  have hJ_zero : ∀ i : Fin 2, onsagerCurrent μOnsager i Teq = 0 := fun i ↦ by
    have hg : DifferentiableAt ℝ (μOnsager Teq) 0 :=
      (hμ.differentiableAt two_ne_zero).comp 0 (hasFDerivAt_prodMk_right Teq 0).differentiableAt
    have hneg := fderiv_zero_neg_of_affine_symm (w := 0) hg
      (fun α ↦ by simpa [hψ0] using hft_vec.self_of_nhds α) (Pi.single i 1)
    rw [onsagerCurrent_def]; linarith
  have hrel : ∀ i j : Fin 2,
      onsagerMatrix μOnsager T i j =
          (1 / (2 * kB * T ^ 2)) * H (0, Pi.single j 1) (0, Pi.single i 1) ∧
        fderiv ℝ (fun α ↦ fderiv ℝ (μOnsager Teq) α (Pi.single i 1)) 0 (Pi.single j 1) =
          H (0, Pi.single j 1) (0, Pi.single i 1) := fun i j ↦ by
    let ei : Fin 2 → ℝ := Pi.single i 1
    let ej : Fin 2 → ℝ := Pi.single j 1
    have hc1 : ContinuousAt (fun Tvec : Fin 2 → ℝ ↦ (Tvec, (0 : Fin 2 → ℝ))) Teq :=
      continuousAt_id.prodMk continuousAt_const
    have hc2 : Tendsto (fun Tvec : Fin 2 → ℝ ↦ (Tvec, ψ Tvec)) (𝓝 Teq) (𝓝 p₀) := by
      simpa [p₀, hψ0] using (continuousAt_id.prodMk hψ_deriv.continuousAt).tendsto
    have hJ1 : onsagerCurrent μOnsager i =ᶠ[𝓝 Teq] Φ i ∘ fun Tvec ↦ (Tvec, 0) := by
      filter_upwards [hc1.eventually hdiff_nhds] with Tvec hTvec
      exact hslice Tvec 0 hTvec ei
    have hJ2 : onsagerCurrent μOnsager i =ᶠ[𝓝 Teq]
        fun Tvec ↦ -((Φ i ∘ fun y ↦ (y, ψ y)) Tvec) := by
      filter_upwards [hft_vec, hc2.eventually hdiff_nhds] with Tvec hftT hTvec
      have hg : DifferentiableAt ℝ (μOnsager Tvec) (ψ Tvec) :=
        hTvec.comp (ψ Tvec) (hasFDerivAt_prodMk_right Tvec (ψ Tvec)).differentiableAt
      rw [onsagerCurrent_def, fderiv_zero_neg_of_affine_symm hg hftT ei,
        hslice Tvec (ψ Tvec) hTvec ei]; rfl
    have hd1 :=
      ((hΦ i).comp Teq (hasFDerivAt_prodMk_left Teq (0 : Fin 2 → ℝ))).congr_of_eventuallyEq hJ1
    have hΦ_ψ : HasFDerivAt (Φ i) ((eval i).comp H) (Teq, ψ Teq) := by
      simpa [p₀, hψ0] using hΦ i
    have hd2 := ((hΦ_ψ.comp Teq ((hasFDerivAt_id Teq).prodMk hψ_deriv)).neg).congr_of_eventuallyEq
      hJ2
    have hu := ContinuousLinearMap.ext_iff.mp (hd1.unique hd2) ej
    change (H (ej, 0)) (0, ei) = -(H (ej, c_inv • ej)) (0, ei) at hu
    have hsplit : (ej, c_inv • ej) =
        (ej, (0 : Fin 2 → ℝ)) + c_inv • ((0 : Fin 2 → ℝ), ej) := by ext <;> simp
    have hu_lin : (H (ej, c_inv • ej)) (0, ei) =
        (H (ej, 0)) (0, ei) + c_inv * (H (0, ej)) (0, ei) := by
      rw [hsplit, map_add, map_smul]; rfl
    rw [hu_lin] at hu
    have hM_eq : onsagerMatrix μOnsager T i j = H (ej, 0) (0, ei) := by
      rw [onsagerMatrix_def]; change fderiv ℝ (onsagerCurrent μOnsager i) Teq ej = _
      rw [hd1.fderiv]; rfl
    have hM_val : onsagerMatrix μOnsager T i j =
        (1 / (2 * kB * T ^ 2)) * H (0, ej) (0, ei) := by
      rw [hM_eq]
      have h2 : 2 * H (ej, 0) (0, ei) = -c_inv * H (0, ej) (0, ei) := by linarith
      rw [show -c_inv = 1 / (kB * T ^ 2) by dsimp [c_inv]; ring] at h2
      rw [show (1 : ℝ) / (2 * kB * T ^ 2) = (1 / 2) * (1 / (kB * T ^ 2)) by ring]
      linarith
    have hc3 : ContinuousAt (fun α : Fin 2 → ℝ ↦ (Teq, α)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    have heq_α : (fun α ↦ fderiv ℝ (μOnsager Teq) α ei) =ᶠ[𝓝 (0 : Fin 2 → ℝ)]
        Φ i ∘ fun α ↦ (Teq, α) := by
      filter_upwards [hc3.eventually hdiff_nhds] with α hα
      exact hslice Teq α hα ei
    have hd_α := ((hΦ i).comp (0 : Fin 2 → ℝ)
      (hasFDerivAt_prodMk_right Teq (0 : Fin 2 → ℝ))).congr_of_eventuallyEq heq_α
    have h2nd : fderiv ℝ (fun α ↦ fderiv ℝ (μOnsager Teq) α ei) 0 ej = H (0, ej) (0, ei) := by
      rw [hd_α.fderiv]; rfl
    exact ⟨hM_val, h2nd⟩
  have hsymm : IsSymmSndFDerivAt ℝ F p₀ :=
    hμ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  refine ⟨hJ_zero, fun i j ↦ by rw [(hrel i j).1, (hrel i j).2], ?_⟩
  rw [(hrel 0 1).1, (hrel 1 0).1]; congr 1
  exact hsymm.eq (0, Pi.single 1 1) (0, Pi.single 0 1)

/-- **Onsager reciprocity theorem** for globally `C^2` two-flux cumulant generating functions. -/
theorem onsager_reciprocity {μOnsager : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hμ : ContDiff ℝ 2 (Function.uncurry μOnsager))
    (hft : ∀ T₁ > 0, ∀ T₂ > 0, ∀ α₁ α₂ : ℝ,
      μOnsager ![T₁, T₂] ![α₁, α₂] =
        μOnsager ![T₁, T₂]
          ![-α₁ - 1 / (kB * T) + 1 / (kB * T₁), -α₂ - 1 / (kB * T) + 1 / (kB * T₂)]) :
    (∀ i : Fin 2, onsagerCurrent μOnsager i (fun _ ↦ T) = 0) ∧
      (∀ i j : Fin 2, onsagerMatrix μOnsager T i j =
        (1 / (2 * kB * T ^ 2)) *
          fderiv ℝ (fun α ↦ fderiv ℝ (μOnsager (fun _ ↦ T)) α (Pi.single i 1)) 0
            (Pi.single j 1)) ∧
      onsagerMatrix μOnsager T 0 1 = onsagerMatrix μOnsager T 1 0 :=
  onsager_linear_response_of_contDiffAt hkB hT hμ.contDiffAt hft

/-- Coupled three-bath Poisson jump CGF in which forward jumps absorb `(1, 1)` from baths `1, 2`
at rate `γ₀ * exp (-1 / (kB * T₁) - 1 / (kB * T₂))` and reverse jumps release `(1, 1)` from bath
`3` at temperature `T` at rate `γ₀ * exp (-2 / (kB * T))`. -/
noncomputable def coupledThreeBathCGF (γ₀ kB T : ℝ) (Tvec α : Fin 2 → ℝ) : ℝ :=
  γ₀ * (Real.exp (-1 / (kB * Tvec 0) - 1 / (kB * Tvec 1)) * (Real.exp (α 0 + α 1) - 1) +
    Real.exp (-2 / (kB * T)) * (Real.exp (-α 0 - α 1) - 1))
theorem coupledThreeBathCGF_def (γ₀ kB T : ℝ) (Tvec α : Fin 2 → ℝ) :
    coupledThreeBathCGF γ₀ kB T Tvec α =
      γ₀ * (Real.exp (-1 / (kB * Tvec 0) - 1 / (kB * Tvec 1)) * (Real.exp (α 0 + α 1) - 1) +
        Real.exp (-2 / (kB * T)) * (Real.exp (-α 0 - α 1) - 1)) := rfl

@[simp, grind =] theorem coupledThreeBathCGF_zero_right (γ₀ kB T : ℝ) (Tvec : Fin 2 → ℝ) :
    coupledThreeBathCGF γ₀ kB T Tvec 0 = 0 := by simp [coupledThreeBathCGF_def]

/-- `coupledThreeBathCGF` satisfies the exact three-bath Fluctuation Theorem for all `T₁, T₂`. -/
theorem coupledThreeBathCGF_symm (γ₀ kB T T₁ T₂ α₁ α₂ : ℝ) :
    coupledThreeBathCGF γ₀ kB T ![T₁, T₂] ![α₁, α₂] =
      coupledThreeBathCGF γ₀ kB T ![T₁, T₂]
        ![-α₁ - 1 / (kB * T) + 1 / (kB * T₁), -α₂ - 1 / (kB * T) + 1 / (kB * T₂)] := by
  simp only [coupledThreeBathCGF_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_sub, mul_one, ← Real.exp_add]
  have h1 : -1 / (kB * T₁) - 1 / (kB * T₂) +
      ((-α₁ - 1 / (kB * T) + 1 / (kB * T₁)) + (-α₂ - 1 / (kB * T) + 1 / (kB * T₂))) =
      -2 / (kB * T) + (-α₁ - α₂) := by ring
  have h2 : -2 / (kB * T) +
      (-(-α₁ - 1 / (kB * T) + 1 / (kB * T₁)) - (-α₂ - 1 / (kB * T) + 1 / (kB * T₂))) =
      -1 / (kB * T₁) - 1 / (kB * T₂) + (α₁ + α₂) := by ring
  rw [h1, h2]; ring

/-- `Function.uncurry (coupledThreeBathCGF γ₀ kB T)` is `C^2` at `(fun _ ↦ T, 0)` for
`kB, T ≠ 0`. -/
theorem contDiffAt_coupledThreeBathCGF (γ₀ : ℝ) {kB T : ℝ} (hkB : kB ≠ 0) (hT : T ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (coupledThreeBathCGF γ₀ kB T)) (fun _ ↦ T, 0) := by
  let p₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ T, 0)
  have hT_coord (m : Fin 2) : ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 m) p₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m).contDiff.contDiffAt.comp p₀
      contDiffAt_fst
  have hα_coord (m : Fin 2) : ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 m) p₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m).contDiff.contDiffAt.comp p₀
      contDiffAt_snd
  have hinv (m : Fin 2) :
      ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ -1 / (kB * p.1 m)) p₀ :=
    contDiffAt_const.div (contDiffAt_const.mul (hT_coord m)) (mul_ne_zero hkB hT)
  have hrate : ContDiffAt ℝ 2
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        Real.exp (-1 / (kB * p.1 0) - 1 / (kB * p.1 1))) p₀ :=
    (Real.contDiff_exp.contDiffAt.comp p₀ ((hinv 0).add (hinv 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by dsimp; congr 1; ring)
  have hexp_pos : ContDiffAt ℝ 2
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Real.exp (p.2 0 + p.2 1) - 1) p₀ :=
    (Real.contDiff_exp.contDiffAt.comp p₀ ((hα_coord 0).add (hα_coord 1))).sub contDiffAt_const
  have hexp_neg : ContDiffAt ℝ 2
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Real.exp (-p.2 0 - p.2 1) - 1) p₀ :=
    (Real.contDiff_exp.contDiffAt.comp p₀ ((hα_coord 0).neg.sub (hα_coord 1))).sub contDiffAt_const
  exact contDiffAt_const.mul ((hrate.mul hexp_pos).add (contDiffAt_const.mul hexp_neg))

/-- Explicit strictly positive off-diagonal Onsager cross-conductance of `coupledThreeBathCGF`. -/
theorem coupledThreeBathCGF_onsagerMatrix_offDiag {γ₀ kB T : ℝ} (hγ₀ : 0 < γ₀) (hkB : 0 < kB)
    (hT : 0 < T) :
    onsagerMatrix (coupledThreeBathCGF γ₀ kB T) T 0 1 =
        γ₀ * Real.exp (-2 / (kB * T)) / (kB * T ^ 2) ∧
      onsagerMatrix (coupledThreeBathCGF γ₀ kB T) T 0 1 =
        onsagerMatrix (coupledThreeBathCGF γ₀ kB T) T 1 0 ∧
      onsagerMatrix (coupledThreeBathCGF γ₀ kB T) T 0 1 ≠ 0 := by
  obtain ⟨_, hmat, hsym⟩ := onsager_linear_response_of_contDiffAt hkB hT
    (contDiffAt_coupledThreeBathCGF γ₀ hkB.ne' hT.ne')
    (fun T₁ _ T₂ _ α₁ α₂ ↦ coupledThreeBathCGF_symm γ₀ kB T T₁ T₂ α₁ α₂)
  let c : ℝ := γ₀ * Real.exp (-2 / (kB * T))
  let S : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  let mS : (Fin 2 → ℝ) →L[ℝ] ℝ := -S
  have hS0 : S (Pi.single 0 1) = 1 := by simp [S]
  have hS1 : S (Pi.single 1 1) = 1 := by simp [S]
  have hTeq : coupledThreeBathCGF γ₀ kB T (fun _ ↦ T) =
      fun α ↦ c * (Real.exp (S α) + Real.exp (mS α) - 2) := by
    ext α
    change coupledThreeBathCGF γ₀ kB T (fun _ ↦ T) α =
      c * (Real.exp (α 0 + α 1) + Real.exp (-(α 0 + α 1)) - 2)
    simp only [coupledThreeBathCGF_def, c]
    rw [show -1 / (kB * T) - 1 / (kB * T) = -2 / (kB * T) by ring,
      show -α 0 - α 1 = -(α 0 + α 1) by ring]; ring
  have hd1 : ∀ α : Fin 2 → ℝ,
      fderiv ℝ (coupledThreeBathCGF γ₀ kB T (fun _ ↦ T)) α (Pi.single 0 1) =
        c * (Real.exp (S α) - Real.exp (mS α)) := fun α ↦ by
    rw [hTeq]
    have hp : HasFDerivAt (fun x : Fin 2 → ℝ ↦ Real.exp (S x)) (Real.exp (S α) • S) α :=
      (Real.hasDerivAt_exp (S α)).comp_hasFDerivAt α S.hasFDerivAt
    have hm : HasFDerivAt (fun x : Fin 2 → ℝ ↦ Real.exp (mS x)) (Real.exp (mS α) • mS) α :=
      (Real.hasDerivAt_exp (mS α)).comp_hasFDerivAt α mS.hasFDerivAt
    have htot : HasFDerivAt (fun x : Fin 2 → ℝ ↦ c * (Real.exp (S x) + Real.exp (mS x) - 2))
        (c • (Real.exp (S α) • S + Real.exp (mS α) • mS)) α :=
      (((hp.add hm).sub_const 2).const_mul c).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [htot.fderiv]
    change c * (Real.exp (S α) * S (Pi.single 0 1) + Real.exp (mS α) * (-S (Pi.single 0 1))) = _
    rw [hS0]; ring
  have hd2 : fderiv ℝ (fun α ↦
      fderiv ℝ (coupledThreeBathCGF γ₀ kB T (fun _ ↦ T)) α (Pi.single 0 1)) 0 (Pi.single 1 1) =
      2 * c := by
    simp_rw [hd1]
    have hp : HasFDerivAt (fun x : Fin 2 → ℝ ↦ Real.exp (S x)) (Real.exp (S 0) • S) 0 :=
      (Real.hasDerivAt_exp (S 0)).comp_hasFDerivAt 0 S.hasFDerivAt
    have hm : HasFDerivAt (fun x : Fin 2 → ℝ ↦ Real.exp (mS x)) (Real.exp (mS 0) • mS) 0 :=
      (Real.hasDerivAt_exp (mS 0)).comp_hasFDerivAt 0 mS.hasFDerivAt
    have htot : HasFDerivAt (fun x : Fin 2 → ℝ ↦ c * (Real.exp (S x) - Real.exp (mS x)))
        (c • (Real.exp (S 0) • S - Real.exp (mS 0) • mS)) 0 :=
      ((hp.sub hm).const_mul c).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [htot.fderiv]
    change c * (Real.exp (S 0) * S (Pi.single 1 1) - Real.exp (mS 0) * (-S (Pi.single 1 1))) = _
    have hmS0 : mS 0 = 0 := map_zero mS
    rw [map_zero S, hmS0, Real.exp_zero, hS1]; ring
  have hval : onsagerMatrix (coupledThreeBathCGF γ₀ kB T) T 0 1 =
      γ₀ * Real.exp (-2 / (kB * T)) / (kB * T ^ 2) := by
    rw [hmat 0 1, hd2]; dsimp [c]
    have hkB0 := hkB.ne'; have hT0 := hT.ne'; field_simp
  have hpos : 0 < γ₀ * Real.exp (-2 / (kB * T)) / (kB * T ^ 2) := by positivity
  exact ⟨hval, hsym, by rw [hval]; exact hpos.ne'⟩

/-- **Concrete non-degenerate two-flux CGF witness for Onsager reciprocity**: for any `kB > 0` and
`T > 0`, there exists a normalized `C^2` two-flux CGF satisfying the three-bath Fluctuation Theorem
with `onsagerMatrix μOnsager T 0 1 = onsagerMatrix μOnsager T 1 0` and nonzero cross-response. -/
theorem exists_onsager_nonzero_offDiag {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    ∃ μOnsager : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ,
      ContDiffAt ℝ 2 (Function.uncurry μOnsager) (fun _ ↦ T, 0) ∧
      (∀ Tvec, μOnsager Tvec 0 = 0) ∧
      (∀ T₁ > 0, ∀ T₂ > 0, ∀ α₁ α₂ : ℝ,
        μOnsager ![T₁, T₂] ![α₁, α₂] =
          μOnsager ![T₁, T₂]
            ![-α₁ - 1 / (kB * T) + 1 / (kB * T₁), -α₂ - 1 / (kB * T) + 1 / (kB * T₂)]) ∧
      onsagerMatrix μOnsager T 0 1 = onsagerMatrix μOnsager T 1 0 ∧
      onsagerMatrix μOnsager T 0 1 ≠ 0 := by
  obtain ⟨_, hsym, hne⟩ := coupledThreeBathCGF_onsagerMatrix_offDiag zero_lt_one hkB hT
  exact ⟨coupledThreeBathCGF 1 kB T, contDiffAt_coupledThreeBathCGF 1 hkB.ne' hT.ne',
    coupledThreeBathCGF_zero_right 1 kB T,
    fun T₁ _ T₂ _ α₁ α₂ ↦ coupledThreeBathCGF_symm 1 kB T T₁ T₂ α₁ α₂, hsym, hne⟩

end OnsagerRelations

end Papers.arxiv_2505_15618
