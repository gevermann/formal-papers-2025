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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_15618.LinearResponseOnsager
public import Papers.arxiv_2505_15618.OpenSSEP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diffusive Scaling and Open SSEP Transport Coefficients (`arXiv:2505.15618v1`)

Formalization of Sections 7 and 8.1 of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms:

1. **Section 7**: `IsFickDiffusive`,
   `macroscopic_einstein_of_fick`, `fickSteadyCurrent1D`, `fickEquilibriumVar1D`, `fickCurrentVec`,
   `IsFourierDiffusive`, `macroscopic_thermal_einstein_of_fourier`, `fourierSteadyCurrent1D`,
   `fourierCurrentVec`, `not_exists_fick_limit_of_ballistic`,
   `not_exists_fick_limit_of_anomalous_rpow`.
2. **Section 8.1 (equilibrium, 1-point hierarchy, steady profile & transport)** (`\label{fSSEP}`–
   `\label{ssep-transport}`): `ssepCanonicalPartition`, `ssepCanonicalPartition_eq_choose`,
   `ssepFreeEnergy`, `hasDerivAt_ssepFreeEnergy`, `hasDerivAt_deriv_ssepFreeEnergy`,
   `ssep_einstein_relation`, `siteOccMean`, `siteOccMean_ssepGenerator_bulk`,
   `siteOccMean_ssepGenerator_left`, `siteOccMean_ssepGenerator_right`,
   `hasDerivAt_siteOccMean_exp_ssepGenerator`, `ssepSteadyProfile`,
   `siteOccMean_eq_ssepSteadyProfile`, `ssepBondCurrentMean`, `ssepBondCurrentMean_eq_steady`,
   `tendsto_ssepSteadyProfile_atTop_left`, `ssepDiffusivity`, `ssepMobility`,
   `tendsto_ssepSteadyCurrent_mul_length`, `isFickDiffusive_ssep`.
3. **Section 8.1, Remark 3**: `twoSiteOccMean`,
   `twoSiteConnCorr`, `ssepSteadyConn2Pt`, `twoSiteOccMean_ssepGenerator_of_nonNeighbor`,
   `twoSiteOccMean_ssepGenerator_of_succ`, `ssepSteadyConn2Pt_nonNeighbor_eq_zero`,
   `ssepSteadyConn2Pt_succ_eq_sq`, `twoSiteConnCorr_two_eq_ssepSteadyConn2Pt`, `threeSiteConnCorr`,
   `ssepSteadyConn3Pt`, `ssepSteadyConn3PtPrinted`, `ssepThreeWitnessProb`,
   `threeSiteConnCorr_ssepThreeWitnessProb_eq`, `threeSiteConnCorr_ssepThreeWitnessProb_ne_printed`.

## Formalization Notes

- In `arXiv:2505.15618v1`, Section 8.1, Remark 3, `\label{3pts}` (`main.tex` line 1088), the
  denominator of `<n_i n_j n_k>_c` is printed with `(L + a + b - 2)^2` instead of `(L + a + b - 2)`
  (cf. Derrida, Lebowitz, Speer, *J. Stat. Phys.* **126** (2007), eq. (44)). On `L = 3` with
  `(α, β, γ, δ) = (2, 1, 1, 1)` (`a = 1/3`, `b = 1/2`, `ρ₁ = 2/3`, `ρ₂ = 1/2`), the stationary law
  `ssepThreeWitnessProb` of `ssepGenerator 3 2 1 1 1` satisfies
  `threeSiteConnCorr ssepThreeWitnessProb 0 1 2 = -2 / 270215`, matching `ssepSteadyConn3Pt` and
  differing from `ssepSteadyConn3PtPrinted` (`= -12 / 2972365`).
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

open Filter ProbabilityTheory Matrix
open scoped Matrix Topology

/-! ### Section 7: Diffusive Systems — Fick's Law and Fourier's Law -/

section DiffusiveScaling

/-- Fick's `1 / L` diffusive scaling `L * Dhat L ρ → D ρ` and `L * σhat L ρ → σ ρ` as `L → ∞`. -/
def IsFickDiffusive (Dhat σhat : ℕ → ℝ → ℝ) (D σ : ℝ → ℝ) : Prop :=
  ∀ ρ : ℝ, Tendsto (fun L : ℕ ↦ (L : ℝ) * Dhat L ρ) atTop (𝓝 (D ρ)) ∧
    Tendsto (fun L : ℕ ↦ (L : ℝ) * σhat L ρ) atTop (𝓝 (σ ρ))
theorem isFickDiffusive_def (Dhat σhat : ℕ → ℝ → ℝ) (D σ : ℝ → ℝ) :
    IsFickDiffusive Dhat σhat D σ ↔ ∀ ρ : ℝ,
      Tendsto (fun L : ℕ ↦ (L : ℝ) * Dhat L ρ) atTop (𝓝 (D ρ)) ∧
        Tendsto (fun L : ℕ ↦ (L : ℝ) * σhat L ρ) atTop (𝓝 (σ ρ)) := Iff.rfl
@[simp, grind =] theorem isFickDiffusive_iff {Dhat σhat : ℕ → ℝ → ℝ} {D σ : ℝ → ℝ} :
    IsFickDiffusive Dhat σhat D σ ↔ ∀ ρ : ℝ,
      Tendsto (fun L : ℕ ↦ (L : ℝ) * Dhat L ρ) atTop (𝓝 (D ρ)) ∧
        Tendsto (fun L : ℕ ↦ (L : ℝ) * σhat L ρ) atTop (𝓝 (σ ρ)) := Iff.rfl

/-- **Macroscopic particle Einstein relation** from finite-size unit-temperature Einstein relation
under `IsFickDiffusive`. -/
theorem macroscopic_einstein_of_fick {Dhat σhat : ℕ → ℝ → ℝ} {D σ : ℝ → ℝ} {ρ f'' : ℝ}
    (hfick : IsFickDiffusive Dhat σhat D σ)
    (heinst : ∀ L : ℕ, 1 ≤ L → 2 * Dhat L ρ = σhat L ρ * f'') : 2 * D ρ = σ ρ * f'' := by
  have heq : (fun L : ℕ ↦ 2 * ((L : ℝ) * Dhat L ρ)) =ᶠ[atTop]
      fun L : ℕ ↦ ((L : ℝ) * σhat L ρ) * f'' := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    calc 2 * ((L : ℝ) * Dhat L ρ) = (L : ℝ) * (2 * Dhat L ρ) := by ring
      _ = ((L : ℝ) * σhat L ρ) * f'' := by rw [heinst L hL]; ring
  exact tendsto_nhds_unique (((hfick ρ).1.const_mul 2).congr' heq) ((hfick ρ).2.mul_const f'')

/-- One-dimensional Fick steady particle current `(D ρ₁ / L) * (ρ₁ - ρ₂)`. -/
noncomputable def fickSteadyCurrent1D (D : ℝ → ℝ) (L : ℕ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (D ρ₁ / (L : ℝ)) * (ρ₁ - ρ₂)
theorem fickSteadyCurrent1D_def (D : ℝ → ℝ) (L : ℕ) (ρ₁ ρ₂ : ℝ) :
    fickSteadyCurrent1D D L ρ₁ ρ₂ = (D ρ₁ / (L : ℝ)) * (ρ₁ - ρ₂) := rfl

/-- One-dimensional Fick equilibrium current variance rate `σ ρ₁ / L`. -/
noncomputable def fickEquilibriumVar1D (σ : ℝ → ℝ) (L : ℕ) (ρ₁ : ℝ) : ℝ := σ ρ₁ / (L : ℝ)
theorem fickEquilibriumVar1D_def (σ : ℝ → ℝ) (L : ℕ) (ρ₁ : ℝ) :
    fickEquilibriumVar1D σ L ρ₁ = σ ρ₁ / (L : ℝ) := rfl

/-- Rescaled asymptotic agreement with `fickSteadyCurrent1D` and `fickEquilibriumVar1D`. -/
theorem tendsto_fick_rescaled_1D {Dhat σhat : ℕ → ℝ → ℝ} {D σ : ℝ → ℝ}
    (hfick : IsFickDiffusive Dhat σhat D σ) (ρ₁ ρ₂ : ℝ) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) * (Dhat L ρ₁ * (ρ₁ - ρ₂) - fickSteadyCurrent1D D L ρ₁ ρ₂))
        atTop (𝓝 0) ∧
      Tendsto (fun L : ℕ ↦ (L : ℝ) * (σhat L ρ₁ - fickEquilibriumVar1D σ L ρ₁)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℕ ↦ ((L : ℝ) * Dhat L ρ₁ - D ρ₁) * (ρ₁ - ρ₂)) atTop (𝓝 0) := by
    simpa using ((hfick ρ₁).1.sub_const (D ρ₁)).mul_const (ρ₁ - ρ₂)
  have h2 : Tendsto (fun L : ℕ ↦ (L : ℝ) * σhat L ρ₁ - σ ρ₁) atTop (𝓝 0) := by
    simpa using (hfick ρ₁).2.sub_const (σ ρ₁)
  refine ⟨h1.congr' ?_, h2.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [fickSteadyCurrent1D_def]; field_simp [hL0]
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [fickEquilibriumVar1D_def]; field_simp [hL0]

/-- Higher-dimensional macroscopic Fick particle current vector `J = -D(ρ) • ∇ρ` in `ℝ^d`. -/
noncomputable def fickCurrentVec {d : ℕ} (D : ℝ → ℝ) (ρ : ℝ)
    (grad_ρ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (-D ρ) • grad_ρ
theorem fickCurrentVec_def {d : ℕ} (D : ℝ → ℝ) (ρ : ℝ) (grad_ρ : EuclideanSpace ℝ (Fin d)) :
    fickCurrentVec D ρ grad_ρ = (-D ρ) • grad_ρ := rfl

/-- Fourier's `1 / L` diffusive scaling `L * DhatT L T → DT T` and `L * σhatT L T → σT T`. -/
def IsFourierDiffusive (DhatT σhatT : ℕ → ℝ → ℝ) (DT σT : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, Tendsto (fun L : ℕ ↦ (L : ℝ) * DhatT L T) atTop (𝓝 (DT T)) ∧
    Tendsto (fun L : ℕ ↦ (L : ℝ) * σhatT L T) atTop (𝓝 (σT T))
theorem isFourierDiffusive_def (DhatT σhatT : ℕ → ℝ → ℝ) (DT σT : ℝ → ℝ) :
    IsFourierDiffusive DhatT σhatT DT σT ↔ ∀ T : ℝ,
      Tendsto (fun L : ℕ ↦ (L : ℝ) * DhatT L T) atTop (𝓝 (DT T)) ∧
        Tendsto (fun L : ℕ ↦ (L : ℝ) * σhatT L T) atTop (𝓝 (σT T)) := Iff.rfl
@[simp, grind =] theorem isFourierDiffusive_iff {DhatT σhatT : ℕ → ℝ → ℝ} {DT σT : ℝ → ℝ} :
    IsFourierDiffusive DhatT σhatT DT σT ↔ ∀ T : ℝ,
      Tendsto (fun L : ℕ ↦ (L : ℝ) * DhatT L T) atTop (𝓝 (DT T)) ∧
        Tendsto (fun L : ℕ ↦ (L : ℝ) * σhatT L T) atTop (𝓝 (σT T)) := Iff.rfl

/-- **Macroscopic thermal Einstein relation** `σT T = 2 * kB * T ^ 2 * DT T` under Fourier's law. -/
theorem macroscopic_thermal_einstein_of_fourier {DhatT σhatT : ℕ → ℝ → ℝ} {DT σT : ℝ → ℝ}
    {kB T : ℝ} (hfour : IsFourierDiffusive DhatT σhatT DT σT)
    (heinst : ∀ L : ℕ, 1 ≤ L → σhatT L T = 2 * kB * T ^ 2 * DhatT L T) :
    σT T = 2 * kB * T ^ 2 * DT T := by
  have heq : (fun L : ℕ ↦ (L : ℝ) * σhatT L T) =ᶠ[atTop]
      fun L : ℕ ↦ (2 * kB * T ^ 2) * ((L : ℝ) * DhatT L T) := by
    filter_upwards [eventually_ge_atTop 1] with L hL; rw [heinst L hL]; ring
  exact tendsto_nhds_unique ((hfour T).2.congr' heq) ((hfour T).1.const_mul (2 * kB * T ^ 2))

/-- One-dimensional Fourier steady energy current `(DT T₁ / L) * (T₁ - T₂)`. -/
noncomputable def fourierSteadyCurrent1D (DT : ℝ → ℝ) (L : ℕ) (T₁ T₂ : ℝ) : ℝ :=
  (DT T₁ / (L : ℝ)) * (T₁ - T₂)
theorem fourierSteadyCurrent1D_def (DT : ℝ → ℝ) (L : ℕ) (T₁ T₂ : ℝ) :
    fourierSteadyCurrent1D DT L T₁ T₂ = (DT T₁ / (L : ℝ)) * (T₁ - T₂) := rfl

/-- Higher-dimensional macroscopic Fourier heat current vector `J = -DT(T) • ∇T` in `ℝ^d`. -/
noncomputable def fourierCurrentVec {d : ℕ} (DT : ℝ → ℝ) (T : ℝ)
    (grad_T : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (-DT T) • grad_T
theorem fourierCurrentVec_def {d : ℕ} (DT : ℝ → ℝ) (T : ℝ) (grad_T : EuclideanSpace ℝ (Fin d)) :
    fourierCurrentVec DT T grad_T = (-DT T) • grad_T := rfl

private theorem not_exists_nhds_of_tendsto_atTop {f : ℕ → ℝ} (htop : Tendsto f atTop atTop) :
    ¬ ∃ D : ℝ, Tendsto f atTop (𝓝 D) := by
  rintro ⟨D, hD⟩
  obtain ⟨L, h1, h2⟩ := ((hD.eventually (Iio_mem_nhds (by linarith : D < D + 1))).and
    (tendsto_atTop.mp htop (D + 1))).exists
  linarith

/-- **Ballistic violation of Fick/Fourier scaling**: for constant `c > 0`, `(L : ℝ) * c → +∞`. -/
theorem not_exists_fick_limit_of_ballistic {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) * c) atTop atTop ∧
      ¬ ∃ D : ℝ, Tendsto (fun L : ℕ ↦ (L : ℝ) * c) atTop (𝓝 D) := by
  have htop := Tendsto.atTop_mul_const hc tendsto_natCast_atTop_atTop
  exact ⟨htop, not_exists_nhds_of_tendsto_atTop htop⟩

/-- **Anomalous power-law violation of Fourier/Fick scaling**: for `c > 0` and `0 < α < 1`,
`c * L ^ (-α) → 0` while `(L : ℝ) * (c * L ^ (-α)) → +∞`. -/
theorem not_exists_fick_limit_of_anomalous_rpow {c α : ℝ} (hc : 0 < c) (hα₀ : 0 < α)
    (hα₁ : α < 1) :
    Tendsto (fun L : ℕ ↦ c * (L : ℝ) ^ (-α)) atTop (𝓝 0) ∧
      Tendsto (fun L : ℕ ↦ (L : ℝ) * (c * (L : ℝ) ^ (-α))) atTop atTop ∧
      ¬ ∃ D : ℝ, Tendsto (fun L : ℕ ↦ (L : ℝ) * (c * (L : ℝ) ^ (-α))) atTop (𝓝 D) := by
  have hinv : Tendsto (fun L : ℕ ↦ c * ((L : ℝ) ^ α)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop hα₀).comp tendsto_natCast_atTop_atTop)).const_mul c
  have hdec : Tendsto (fun L : ℕ ↦ c * (L : ℝ) ^ (-α)) atTop (𝓝 0) :=
    hinv.congr fun L ↦ (congrArg (c * ·) (Real.rpow_neg (Nat.cast_nonneg L) α)).symm
  have hbase : Tendsto (fun L : ℕ ↦ c * (L : ℝ) ^ (1 - α)) atTop atTop :=
    Tendsto.const_mul_atTop hc
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - α)).comp tendsto_natCast_atTop_atTop)
  have heq : (fun L : ℕ ↦ c * (L : ℝ) ^ (1 - α)) =ᶠ[atTop]
      fun L : ℕ ↦ (L : ℝ) * (c * (L : ℝ) ^ (-α)) := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    rw [sub_eq_add_neg, Real.rpow_add (Nat.cast_pos.mpr (by omega)), Real.rpow_one]; ring
  exact ⟨hdec, hbase.congr' heq, not_exists_nhds_of_tendsto_atTop (hbase.congr' heq)⟩

end DiffusiveScaling

/-! ### Section 8.1: SSEP Equilibrium Free Energy and Einstein Relation -/

section SSEPEquilibriumFreeEnergy

/-- Canonical `N`-particle SSEP partition function on `L` sites with particle energy `e₀` at `β`. -/
noncomputable def ssepCanonicalPartition (L N : ℕ) (β e₀ : ℝ) : ℝ :=
  ∑ _c ∈ Finset.univ.filter (fun c : Fin L → Bool ↦
      (Finset.univ.filter (fun i : Fin L ↦ c i)).card = N), Real.exp (-β * ((N : ℝ) * e₀))
theorem ssepCanonicalPartition_def (L N : ℕ) (β e₀ : ℝ) :
    ssepCanonicalPartition L N β e₀ = ∑ _c ∈ Finset.univ.filter (fun c : Fin L → Bool ↦
      (Finset.univ.filter (fun i : Fin L ↦ c i)).card = N), Real.exp (-β * ((N : ℝ) * e₀)) := rfl

/-- **Closed form of the canonical SSEP partition function**: `(L.choose N) * exp (-N * β * e₀)`. -/
theorem ssepCanonicalPartition_eq_choose (L N : ℕ) (β e₀ : ℝ) :
    ssepCanonicalPartition L N β e₀ = (Nat.choose L N : ℝ) * Real.exp (-(N : ℝ) * β * e₀) := by
  let S₁ := Finset.univ.filter fun c : Fin L → Bool ↦
    (Finset.univ.filter (fun i : Fin L ↦ c i)).card = N
  have hbij : S₁.card = (Finset.powersetCard N (Finset.univ : Finset (Fin L))).card := by
    refine Finset.card_bij (fun c _ ↦ Finset.univ.filter (fun i : Fin L ↦ c i))
      (fun c hc ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using Finset.ext_iff.mp h i)
      (fun s hs ↦ ⟨fun i ↦ decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by ext i; simp⟩)
    rw [show (Finset.univ.filter (fun i : Fin L ↦ decide (i ∈ s) = true)) = s by ext i; simp]
    exact (Finset.mem_powersetCard.mp hs).2
  rw [ssepCanonicalPartition_def, Finset.sum_const, nsmul_eq_mul, hbij,
    Finset.card_powersetCard, Finset.card_fin]
  congr 2; ring

/-- Per-site SSEP equilibrium free energy `f(ρ) = ρ * e₀ + ρ * log ρ + (1 - ρ) * log (1 - ρ)`. -/
noncomputable def ssepFreeEnergy (e₀ ρ : ℝ) : ℝ :=
  ρ * e₀ + ρ * Real.log ρ + (1 - ρ) * Real.log (1 - ρ)
theorem ssepFreeEnergy_def (e₀ ρ : ℝ) :
    ssepFreeEnergy e₀ ρ = ρ * e₀ + ρ * Real.log ρ + (1 - ρ) * Real.log (1 - ρ) := rfl

/-- First derivative of `ssepFreeEnergy e₀` on `(0, 1)`: `e₀ + log ρ - log (1 - ρ)`. -/
theorem hasDerivAt_ssepFreeEnergy (e₀ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (ssepFreeEnergy e₀) (e₀ + Real.log ρ - Real.log (1 - ρ)) ρ := by
  have hρ0 : ρ ≠ 0 := hρ.1.ne'; have hρ1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.2.ne'
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) ρ :=
    (hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)
  have hd2 : HasDerivAt (fun x ↦ x * Real.log x) (1 * Real.log ρ + ρ * ρ⁻¹) ρ :=
    (hasDerivAt_id ρ).mul (Real.hasDerivAt_log hρ0)
  have hd3 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x))
      ((0 - 1) * Real.log (1 - ρ) + (1 - ρ) * ((1 - ρ)⁻¹ * (0 - 1))) ρ :=
    hsub.mul ((Real.hasDerivAt_log hρ1).comp ρ hsub)
  refine ((((hasDerivAt_id ρ).mul_const e₀).add hd2).add hd3).congr_deriv ?_
  field_simp [hρ0, hρ1]; ring

/-- `deriv` form of `hasDerivAt_ssepFreeEnergy` on `(0, 1)`. -/
theorem deriv_ssepFreeEnergy (e₀ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (ssepFreeEnergy e₀) ρ = e₀ + Real.log ρ - Real.log (1 - ρ) :=
  (hasDerivAt_ssepFreeEnergy e₀ hρ).deriv

/-- Second derivative of `ssepFreeEnergy e₀` on `(0, 1)`: `1 / (ρ * (1 - ρ))`. -/
theorem hasDerivAt_deriv_ssepFreeEnergy (e₀ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (ssepFreeEnergy e₀)) (1 / (ρ * (1 - ρ))) ρ := by
  have hρ0 : ρ ≠ 0 := hρ.1.ne'; have hρ1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.2.ne'
  have heq : deriv (ssepFreeEnergy e₀) =ᶠ[𝓝 ρ] fun x ↦ e₀ + Real.log x - Real.log (1 - x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ] with x hx; exact deriv_ssepFreeEnergy e₀ hx
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) ρ :=
    (hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)
  refine ((((hasDerivAt_const ρ e₀).add (Real.hasDerivAt_log hρ0)).sub
    ((Real.hasDerivAt_log hρ1).comp ρ hsub)).congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hρ0, hρ1]; ring

/-- `deriv` form of `hasDerivAt_deriv_ssepFreeEnergy`: `f''(ρ) = 1 / (ρ * (1 - ρ))`. -/
theorem deriv_deriv_ssepFreeEnergy (e₀ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (ssepFreeEnergy e₀)) ρ = 1 / (ρ * (1 - ρ)) :=
  (hasDerivAt_deriv_ssepFreeEnergy e₀ hρ).deriv

/-- **SSEP Einstein relation**: on `(0, 1)`, `2 * D ρ = σ ρ * f''(ρ)` implies
`σ ρ = 2 * ρ * (1 - ρ) * D ρ`. -/
theorem ssep_einstein_relation {D σ : ℝ → ℝ} {e₀ ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (heinst : 2 * D ρ = σ ρ * deriv (deriv (ssepFreeEnergy e₀)) ρ) :
    σ ρ = 2 * ρ * (1 - ρ) * D ρ := by
  have hρ0 : ρ ≠ 0 := hρ.1.ne'; have hρ1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.2.ne'
  rw [deriv_deriv_ssepFreeEnergy e₀ hρ] at heinst
  have hmul : 2 * D ρ * (ρ * (1 - ρ)) = σ ρ := by rw [heinst]; field_simp [hρ0, hρ1]
  linarith

end SSEPEquilibriumFreeEnergy

/-! ### Section 8.1: Microscopic Occupation Evolution from `ssepGenerator` -/

section SSEPOccupationEvolution

private theorem sum_two_support_fin {L : ℕ} (f : (Fin L → Bool) → ℝ) {a b : Fin L → Bool}
    (hba : b ≠ a) (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) : ∑ x : Fin L → Bool, f x = f a + f b := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun x hx ↦
      h0 x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx),
    add_zero]

private theorem sum_mul_ssepSiteGenerator_mulVec {L : ℕ} (u : Fin L) (rIn rOut : ℝ)
    (f p : (Fin L → Bool) → ℝ) :
    ∑ c' : Fin L → Bool, f c' * (ssepSiteGenerator L u rIn rOut *ᵥ p) c' =
      ∑ c : Fin L → Bool,
        (if c u then rOut else rIn) * (f (setCoord c u (!c u)) - f c) * p c := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hne : setCoord c u (!c u) ≠ c := fun h ↦ by simpa using congrFun h u
  have hcol : ∑ c' : Fin L → Bool, f c' * (ssepSiteGenerator L u rIn rOut c' c * p c) =
      ((if c u then rOut else rIn) * (f (setCoord c u (!c u)) - f c)) * p c := by
    rw [sum_two_support_fin _ hne fun c' h1 h2 ↦ by
      rw [ssepSiteGenerator_of_ne L u rIn rOut h1 h2, zero_mul, mul_zero],
      ssepSiteGenerator_diag, ssepSiteGenerator_flip]
    cases c u <;> simp <;> ring
  simpa only [mul_assoc] using hcol

private theorem sum_mul_ssepBondGenerator_mulVec {L : ℕ} (u v : Fin L)
    (f p : (Fin L → Bool) → ℝ) :
    ∑ c' : Fin L → Bool, f c' * (ssepBondGenerator L u v *ᵥ p) c' =
      ∑ c : Fin L → Bool, (f (swapCoord u v c) - f c) * p c := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases heq : c u = c v
  · have hsw : swapCoord u v c = c := funext fun m ↦ by
      by_cases hmu : m = u
      · subst hmu; simp [heq]
      · by_cases hmv : m = v
        · subst hmv; simp [heq]
        · exact swapCoord_of_ne c hmu hmv
    rw [hsw, sub_self, zero_mul]
    exact Finset.sum_eq_zero fun c' _ ↦ by
      rw [ssepBondGenerator_of_eq L u v heq c', zero_mul, mul_zero]
  · have hswap : swapCoord u v c ≠ c := fun h ↦
      heq (by simpa only [swapCoord_left] using (congrFun h u).symm)
    rw [sum_two_support_fin _ hswap fun c' h1 h2 ↦ by
      rw [ssepBondGenerator_of_ne L u v h1 h2, zero_mul, mul_zero],
      ssepBondGenerator_def, asepBondGenerator_diag, ← ssepBondGenerator_def,
      ssepBondGenerator_swap_of_ne L u v heq, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    cases c u <;> simp <;> ring

private theorem sum_mul_ssepBulkGenerator_mulVec {L : ℕ} (f p : (Fin L → Bool) → ℝ) :
    ∑ c' : Fin L → Bool, f c' * (ssepBulkGenerator L *ᵥ p) c' =
      ∑ c : Fin L → Bool,
        (∑ k : Fin (L - 1), (f (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c) - f c)) * p c := by
  simp only [ssepBulkGenerator_eq_sum, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [sum_mul_ssepBondGenerator_mulVec]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm

/-- Expected occupation `<n_i>_p = ∑ c, occInd (c i) * p c` at site `i : Fin L`. -/
noncomputable def siteOccMean {L : ℕ} (p : (Fin L → Bool) → ℝ) (i : Fin L) : ℝ :=
  ∑ c : Fin L → Bool, occInd (c i) * p c
theorem siteOccMean_def {L : ℕ} (p : (Fin L → Bool) → ℝ) (i : Fin L) :
    siteOccMean p i = ∑ c : Fin L → Bool, occInd (c i) * p c := rfl
@[simp, grind =] theorem siteOccMean_zero {L : ℕ} (i : Fin L) :
    siteOccMean (0 : (Fin L → Bool) → ℝ) i = 0 := by simp [siteOccMean_def]
theorem siteOccMean_add {L : ℕ} (p q : (Fin L → Bool) → ℝ) (i : Fin L) :
    siteOccMean (p + q) i = siteOccMean p i + siteOccMean q i := by
  simp [siteOccMean_def, mul_add, Finset.sum_add_distrib]

/-- Action of `ssepBondGenerator L u v` on `siteOccMean` at `i ∉ {u, v}`. -/
theorem siteOccMean_ssepBondGenerator_of_ne {L : ℕ} {u v i : Fin L} (hiu : i ≠ u) (hiv : i ≠ v)
    (p : (Fin L → Bool) → ℝ) : siteOccMean (ssepBondGenerator L u v *ᵥ p) i = 0 := by
  rw [siteOccMean_def, sum_mul_ssepBondGenerator_mulVec]
  exact Finset.sum_eq_zero fun c _ ↦ by rw [swapCoord_of_ne c hiu hiv, sub_self, zero_mul]

/-- Nonlinear exclusion-current and linear forms of `siteOccMean (ssepBondGenerator L u v *ᵥ p) u`.
-/
theorem siteOccMean_ssepBondGenerator_left {L : ℕ} (u v : Fin L) (p : (Fin L → Bool) → ℝ) :
    siteOccMean (ssepBondGenerator L u v *ᵥ p) u =
        ∑ c : Fin L → Bool,
          (occInd (c v) * (1 - occInd (c u)) - occInd (c u) * (1 - occInd (c v))) * p c ∧
      siteOccMean (ssepBondGenerator L u v *ᵥ p) u = siteOccMean p v - siteOccMean p u := by
  have h1 : siteOccMean (ssepBondGenerator L u v *ᵥ p) u = ∑ c : Fin L → Bool,
      (occInd (c v) * (1 - occInd (c u)) - occInd (c u) * (1 - occInd (c v))) * p c := by
    rw [siteOccMean_def, sum_mul_ssepBondGenerator_mulVec]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [swapCoord_left]; ring
  refine ⟨h1, h1.trans ?_⟩
  simp only [siteOccMean_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Action of `ssepBondGenerator L u v` on `siteOccMean` at `v`. -/
theorem siteOccMean_ssepBondGenerator_right {L : ℕ} (u v : Fin L) (p : (Fin L → Bool) → ℝ) :
    siteOccMean (ssepBondGenerator L u v *ᵥ p) v = siteOccMean p u - siteOccMean p v := by
  rw [siteOccMean_def, sum_mul_ssepBondGenerator_mulVec]
  simp only [swapCoord_right, sub_mul, Finset.sum_sub_distrib, siteOccMean_def]

private theorem siteOccMean_ssepSiteGenerator {L : ℕ} (u i : Fin L) (rIn rOut : ℝ)
    (p : (Fin L → Bool) → ℝ) :
    siteOccMean (ssepSiteGenerator L u rIn rOut *ᵥ p) i =
      if i = u then rIn * (∑ c : Fin L → Bool, p c) - (rIn + rOut) * siteOccMean p u else 0 := by
  rw [siteOccMean_def, sum_mul_ssepSiteGenerator_mulVec]
  split_ifs with hiu
  · subst hiu; simp only [siteOccMean_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [setCoord_same]; cases c i <;> simp; ring
  · exact Finset.sum_eq_zero fun c _ ↦ by rw [setCoord_of_ne c _ hiu, sub_self, mul_zero, zero_mul]

/-- Action of `ssepLeftGenerator L α γ` on `siteOccMean` at site `i`. -/
theorem siteOccMean_ssepLeftGenerator (L : ℕ) [NeZero L] (α γ : ℝ) (p : (Fin L → Bool) → ℝ)
    (i : Fin L) : siteOccMean (ssepLeftGenerator L α γ *ᵥ p) i =
      if i = 0 then α * (∑ c : Fin L → Bool, p c) - (α + γ) * siteOccMean p 0 else 0 :=
  siteOccMean_ssepSiteGenerator 0 i α γ p

/-- Action of `ssepRightGenerator L β δ` on `siteOccMean` at site `i`. -/
theorem siteOccMean_ssepRightGenerator (L : ℕ) [NeZero L] (β δ : ℝ) (p : (Fin L → Bool) → ℝ)
    (i : Fin L) :
    let last : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
    siteOccMean (ssepRightGenerator L β δ *ᵥ p) i =
      if i = last then δ * (∑ c : Fin L → Bool, p c) - (β + δ) * siteOccMean p last else 0 := by
  intro last
  rw [show ssepRightGenerator L β δ = ssepSiteGenerator L last δ β from rfl,
    siteOccMean_ssepSiteGenerator, add_comm δ β]

private theorem siteOccMean_ssepBulkGenerator {L : ℕ} (p : (Fin L → Bool) → ℝ) (i : Fin L) :
    siteOccMean (ssepBulkGenerator L *ᵥ p) i =
      ∑ k : Fin (L - 1),
        siteOccMean (ssepBondGenerator L ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ *ᵥ p) i := by
  simp only [siteOccMean_def, ssepBulkGenerator_eq_sum, Matrix.sum_mulVec, Finset.sum_apply,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- **Microscopic SSEP bulk occupation evolution (nonlinear exclusion and Laplacian forms)** for
interior `i` (`0 < i.1`, `i.1 + 1 < L`). -/
theorem siteOccMean_ssepGenerator_bulk {L : ℕ} [NeZero L] (α β γ δ : ℝ) (p : (Fin L → Bool) → ℝ)
    {i : Fin L} (hi0 : 0 < i.1) (hiL : i.1 + 1 < L) :
    let iPrev : Fin L := ⟨i.1 - 1, by omega⟩
    let iNext : Fin L := ⟨i.1 + 1, by omega⟩
    siteOccMean (ssepGenerator L α β γ δ *ᵥ p) i =
        (∑ c : Fin L → Bool,
          (occInd (c iPrev) * (1 - occInd (c i)) + occInd (c iNext) * (1 - occInd (c i)) -
            occInd (c i) * (1 - occInd (c iNext)) - occInd (c i) * (1 - occInd (c iPrev))) * p c) ∧
      siteOccMean (ssepGenerator L α β γ δ *ᵥ p) i =
        siteOccMean p iPrev + siteOccMean p iNext - 2 * siteOccMean p i := by
  intro iPrev iNext
  have hi_ne0 : i ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
  have hi_nel : i ≠ ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  let k₁ : Fin (L - 1) := ⟨i.1 - 1, by omega⟩
  let k₂ : Fin (L - 1) := ⟨i.1, by omega⟩
  have hk12 : k₁ ≠ k₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
  have hbulk : siteOccMean (ssepBulkGenerator L *ᵥ p) i =
      siteOccMean p iPrev + siteOccMean p iNext - 2 * siteOccMean p i := by
    classical
    rw [siteOccMean_ssepBulkGenerator,
      ← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset (Fin (L - 1)))) fun k _ hk ↦ ?_,
      Finset.sum_pair hk12]
    · have e1 : (⟨k₁.1 + 1, by omega⟩ : Fin L) = i := Fin.ext (by dsimp [k₁]; omega)
      have t1 : siteOccMean (ssepBondGenerator L ⟨k₁.1, by omega⟩ ⟨k₁.1 + 1, by omega⟩ *ᵥ p) i =
          siteOccMean p iPrev - siteOccMean p i := by
        have h := siteOccMean_ssepBondGenerator_right (L := L)
          ⟨k₁.1, by omega⟩ ⟨k₁.1 + 1, by omega⟩ p
        exact (congr_arg _ e1).symm.trans
          (h.trans (congr_arg (fun x ↦ siteOccMean p iPrev - siteOccMean p x) e1))
      have t2 : siteOccMean (ssepBondGenerator L ⟨k₂.1, by omega⟩ ⟨k₂.1 + 1, by omega⟩ *ᵥ p) i =
          siteOccMean p iNext - siteOccMean p i :=
        (siteOccMean_ssepBondGenerator_left (L := L) ⟨k₂.1, by omega⟩ ⟨k₂.1 + 1, by omega⟩ p).2
      rw [t1, t2]; ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact siteOccMean_ssepBondGenerator_of_ne
        (fun h ↦ hk.2 (Fin.ext (by have := congrArg Fin.val h; dsimp [k₂] at this ⊢; omega)))
        (fun h ↦ hk.1 (Fin.ext (by have := congrArg Fin.val h; dsimp [k₁] at this ⊢; omega))) p
  have hfull : siteOccMean (ssepGenerator L α β γ δ *ᵥ p) i =
      siteOccMean p iPrev + siteOccMean p iNext - 2 * siteOccMean p i := by
    rw [ssepGenerator_eq_add, Matrix.add_mulVec, Matrix.add_mulVec, siteOccMean_add,
      siteOccMean_add, siteOccMean_ssepLeftGenerator, siteOccMean_ssepRightGenerator]
    simp only [hi_ne0, hi_nel, ↓reduceIte, hbulk, add_zero]
  refine ⟨hfull.trans ?_, hfull⟩
  simp only [siteOccMean_def]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Left-boundary SSEP occupation evolution (`2 ≤ L`)**:
`<n_0>_{M p} = α * (∑ c, p c) + <n_1>_p - (1 + α + γ) * <n_0>_p`. -/
theorem siteOccMean_ssepGenerator_left {L : ℕ} [NeZero L] (hL : 2 ≤ L) (α β γ δ : ℝ)
    (p : (Fin L → Bool) → ℝ) :
    siteOccMean (ssepGenerator L α β γ δ *ᵥ p) 0 =
      α * (∑ c : Fin L → Bool, p c) + siteOccMean p ⟨1, by omega⟩ -
        (1 + α + γ) * siteOccMean p 0 := by
  have h0_nel : (0 : Fin L) ≠ ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp at this; omega
  have hbulk : siteOccMean (ssepBulkGenerator L *ᵥ p) 0 =
      siteOccMean p ⟨1, by omega⟩ - siteOccMean p 0 := by
    rw [siteOccMean_ssepBulkGenerator, Finset.sum_eq_single ⟨0, by omega⟩]
    · exact (siteOccMean_ssepBondGenerator_left 0 ⟨1, by omega⟩ p).2
    · intro k _ hk; refine siteOccMean_ssepBondGenerator_of_ne (fun h ↦ hk ?_) (fun h ↦ ?_) p
      · have := congrArg Fin.val h; rw [Fin.val_zero] at this; exact Fin.ext this.symm
      · have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp at this; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [ssepGenerator_eq_add, Matrix.add_mulVec, Matrix.add_mulVec, siteOccMean_add, siteOccMean_add,
    siteOccMean_ssepLeftGenerator, siteOccMean_ssepRightGenerator]
  simp only [h0_nel, ↓reduceIte, hbulk]; ring

/-- **Right-boundary SSEP occupation evolution (`2 ≤ L`)**: at `last = ⟨L - 1, _⟩`,
`<n_{L-1}>_{M p} = δ * (∑ c, p c) + <n_{L-2}>_p - (1 + β + δ) * <n_{L-1}>_p`. -/
theorem siteOccMean_ssepGenerator_right {L : ℕ} [NeZero L] (hL : 2 ≤ L) (α β γ δ : ℝ)
    (p : (Fin L → Bool) → ℝ) :
    let last : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
    siteOccMean (ssepGenerator L α β γ δ *ᵥ p) last =
      δ * (∑ c : Fin L → Bool, p c) + siteOccMean p ⟨L - 2, by omega⟩ -
        (1 + β + δ) * siteOccMean p last := by
  intro last
  have hl_ne0 : last ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp [last] at this; omega
  have hbulk : siteOccMean (ssepBulkGenerator L *ᵥ p) last =
      siteOccMean p ⟨L - 2, by omega⟩ - siteOccMean p last := by
    rw [siteOccMean_ssepBulkGenerator, Finset.sum_eq_single ⟨L - 2, by omega⟩]
    · have e : (⟨L - 2 + 1, by omega⟩ : Fin L) = last := Fin.ext (by dsimp [last]; omega)
      rw [← e, siteOccMean_ssepBondGenerator_right]
    · intro k _ hk; refine siteOccMean_ssepBondGenerator_of_ne (fun h ↦ ?_) (fun h ↦ hk ?_) p
      · have := congrArg Fin.val h; dsimp [last] at this; omega
      · exact Fin.ext (by have := congrArg Fin.val h; dsimp [last] at this ⊢; omega)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [ssepGenerator_eq_add, Matrix.add_mulVec, Matrix.add_mulVec, siteOccMean_add, siteOccMean_add,
    siteOccMean_ssepLeftGenerator, siteOccMean_ssepRightGenerator]
  simp only [hl_ne0, last, ↓reduceIte] at hbulk ⊢; rw [hbulk]; ring

/-- **Continuous-time SSEP occupation ODE** along `NormedSpace.exp (t • ssepGenerator ...)`. -/
theorem hasDerivAt_siteOccMean_exp_ssepGenerator {L : ℕ} [NeZero L] (α β γ δ : ℝ)
    (p₀ : (Fin L → Bool) → ℝ) (t : ℝ) (i : Fin L) :
    HasDerivAt (fun s ↦ siteOccMean (NormedSpace.exp (s • ssepGenerator L α β γ δ) *ᵥ p₀) i)
      (siteOccMean (ssepGenerator L α β γ δ *ᵥ
        (NormedSpace.exp (t • ssepGenerator L α β γ δ) *ᵥ p₀)) i) t :=
  HasDerivAt.fun_sum fun c _ ↦
    (hasDerivAt_exp_smul_mulVec (ssepGenerator L α β γ δ) p₀ t c).const_mul (occInd (c i))

end SSEPOccupationEvolution

/-! ### Section 8.1: Exact Steady-State Profile, Current, and Transport Coefficients -/

section SSEPTransportCoefficients

/-- Exact open-SSEP steady-state density profile `(ρ₁ (L - 1 - i + b) + ρ₂ (i + a)) / (L+a+b-1)`. -/
noncomputable def ssepSteadyProfile (L : ℕ) (a b ρ₁ ρ₂ : ℝ) (i : Fin L) : ℝ :=
  (ρ₁ * ((L : ℝ) - 1 - (i.1 : ℝ) + b) + ρ₂ * ((i.1 : ℝ) + a)) / ((L : ℝ) + a + b - 1)
theorem ssepSteadyProfile_def (L : ℕ) (a b ρ₁ ρ₂ : ℝ) (i : Fin L) :
    ssepSteadyProfile L a b ρ₁ ρ₂ i =
      (ρ₁ * ((L : ℝ) - 1 - (i.1 : ℝ) + b) + ρ₂ * ((i.1 : ℝ) + a)) /
        ((L : ℝ) + a + b - 1) := rfl

/-- **Exact microscopic derivation and uniqueness of the SSEP steady-state profile** for `L ≥ 1`. -/
theorem siteOccMean_eq_ssepSteadyProfile (L : ℕ) [NeZero L] {α β γ δ : ℝ}
    (hαγ : 0 < α + γ) (hβδ : 0 < β + δ) {p : (Fin L → Bool) → ℝ}
    (hstat : ssepGenerator L α β γ δ *ᵥ p = 0) (hsum : ∑ c : Fin L → Bool, p c = 1)
    (i : Fin L) :
    let a := 1 / (α + γ)
    let b := 1 / (β + δ)
    siteOccMean p i = ssepSteadyProfile L a b (α * a) (δ * b) i := by
  intro a b
  have ha : 0 < a := one_div_pos.mpr hαγ; have hb : 0 < b := one_div_pos.mpr hβδ
  have ha_mul : (α + γ) * a = 1 := mul_one_div_cancel hαγ.ne'
  have hb_mul : (β + δ) * b = 1 := mul_one_div_cancel hβδ.ne'
  by_cases hL : 2 ≤ L
  · let J : ℝ := siteOccMean p 0 - siteOccMean p ⟨1, by omega⟩
    have hleft := siteOccMean_ssepGenerator_left hL α β γ δ p
    rw [hstat, siteOccMean_zero, hsum, mul_one] at hleft
    have hm0 : siteOccMean p 0 = α * a - a * J := by
      have h1 : (α + γ) * siteOccMean p 0 = α - J := by dsimp [J]; linarith
      calc siteOccMean p 0 = a * ((α + γ) * siteOccMean p 0) := by
            rw [← mul_assoc, mul_comm a, ha_mul, one_mul]
        _ = α * a - a * J := by rw [h1]; ring
    have hdiff : ∀ k : ℕ, (hk : k + 1 < L) →
        siteOccMean p ⟨k, by omega⟩ - siteOccMean p ⟨k + 1, hk⟩ = J := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk2
        have hbulk := (siteOccMean_ssepGenerator_bulk α β γ δ p (i := ⟨k + 1, by omega⟩)
          (by dsimp; omega) hk2).2
        rw [hstat, siteOccMean_zero] at hbulk; dsimp at hbulk
        have hprev := ih (by omega); linarith
    have hmk : ∀ k : ℕ, (hk : k < L) → siteOccMean p ⟨k, hk⟩ = α * a - ((k : ℝ) + a) * J := by
      intro k; induction k with
      | zero => intro _; simpa using hm0
      | succ k ih => intro hk1; have := hdiff k hk1; have := ih (by omega); push_cast; linarith
    have hright := siteOccMean_ssepGenerator_right hL α β γ δ p
    dsimp only at hright; rw [hstat, siteOccMean_zero, hsum, mul_one] at hright
    have heqL : (⟨L - 2 + 1, by omega⟩ : Fin L) =
        ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    have hd_last : siteOccMean p ⟨L - 2, by omega⟩ -
        siteOccMean p ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ = J := by
      simpa only [heqL] using hdiff (L - 2) (by omega)
    have hm_last1 : siteOccMean p ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ =
        δ * b + b * J := by
      have h1 : (β + δ) * siteOccMean p ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ =
          δ + J := by linarith
      calc siteOccMean p ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
          = b * ((β + δ) * siteOccMean p ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩) := by
            rw [← mul_assoc, mul_comm b, hb_mul, one_mul]
        _ = δ * b + b * J := by rw [h1]; ring
    have hm_last2 := hmk (L - 1) (Nat.sub_lt (NeZero.pos L) Nat.one_pos)
    rw [Nat.cast_sub NeZero.one_le, Nat.cast_one] at hm_last2
    have hden_pos : 0 < (L : ℝ) + a + b - 1 := by
      have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hJ_eq : ((L : ℝ) + a + b - 1) * J = α * a - δ * b := by linarith
    rw [ssepSteadyProfile_def, eq_div_iff hden_pos.ne', hmk i.1 i.2]
    calc (α * a - ((i.1 : ℝ) + a) * J) * ((L : ℝ) + a + b - 1)
        = α * a * ((L : ℝ) + a + b - 1) - ((i.1 : ℝ) + a) * (((L : ℝ) + a + b - 1) * J) := by ring
      _ = α * a * ((L : ℝ) - 1 - (i.1 : ℝ) + b) + δ * b * ((i.1 : ℝ) + a) := by rw [hJ_eq]; ring
  · have hL1 : L = 1 := by have := NeZero.pos L; omega
    subst hL1; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    have hbulk0 : ssepBulkGenerator 1 = 0 := by ext; simp [ssepBulkGenerator_eq_sum]
    have h0 : siteOccMean (ssepGenerator 1 α β γ δ *ᵥ p) 0 = 0 := by rw [hstat, siteOccMean_zero]
    rw [ssepGenerator_eq_add, hbulk0, zero_add, Matrix.add_mulVec, siteOccMean_add,
      siteOccMean_ssepLeftGenerator, siteOccMean_ssepRightGenerator] at h0
    simp only [show (⟨1 - 1, Nat.sub_lt (NeZero.pos 1) Nat.one_pos⟩ : Fin 1) = 0 from rfl,
      ↓reduceIte, hsum, mul_one] at h0
    have hm0 : (α + γ + (β + δ)) * siteOccMean p 0 = α + δ := by linarith
    have hab_id : a + b = (α + γ + (β + δ)) * (a * b) := by
      calc a + b = a * ((β + δ) * b) + ((α + γ) * a) * b := by rw [hb_mul, ha_mul]; ring
        _ = (α + γ + (β + δ)) * (a * b) := by ring
    rw [ssepSteadyProfile_def]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, show (1 : ℝ) + a + b - 1 = a + b by ring]
    apply (eq_div_iff (add_pos ha hb).ne').mpr
    calc siteOccMean p 0 * (a + b)
        = ((α + γ + (β + δ)) * siteOccMean p 0) * (a * b) := by rw [hab_id]; ring
      _ = α * a * ((1 : ℝ) - 1 - 0 + b) + δ * b * (0 + a) := by rw [hm0]; ring

/-- Expected particle current `<n_k (1 - n_{k+1}) - n_{k+1} (1 - n_k)>_p` across `(k, k + 1)`. -/
noncomputable def ssepBondCurrentMean {L : ℕ} (p : (Fin L → Bool) → ℝ) (k : Fin (L - 1)) : ℝ :=
  ∑ c : Fin L → Bool, (occInd (c ⟨k.1, by omega⟩) * (1 - occInd (c ⟨k.1 + 1, by omega⟩)) -
    occInd (c ⟨k.1 + 1, by omega⟩) * (1 - occInd (c ⟨k.1, by omega⟩))) * p c
theorem ssepBondCurrentMean_def {L : ℕ} (p : (Fin L → Bool) → ℝ) (k : Fin (L - 1)) :
    ssepBondCurrentMean p k = ∑ c : Fin L → Bool,
      (occInd (c ⟨k.1, by omega⟩) * (1 - occInd (c ⟨k.1 + 1, by omega⟩)) -
        occInd (c ⟨k.1 + 1, by omega⟩) * (1 - occInd (c ⟨k.1, by omega⟩))) * p c := rfl

/-- Exclusion cancellation: `ssepBondCurrentMean p k = <n_k>_p - <n_{k+1}>_p`. -/
theorem ssepBondCurrentMean_eq_sub {L : ℕ} (p : (Fin L → Bool) → ℝ) (k : Fin (L - 1)) :
    ssepBondCurrentMean p k =
      siteOccMean p ⟨k.1, by omega⟩ - siteOccMean p ⟨k.1 + 1, by omega⟩ := by
  simp only [ssepBondCurrentMean_def, siteOccMean_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Adjacent difference of `ssepSteadyProfile`: `(ρ₁ - ρ₂) / (L + a + b - 1)`. -/
theorem ssepSteadyProfile_sub_succ {L : ℕ} {a b : ℝ} (hden : (L : ℝ) + a + b - 1 ≠ 0)
    (ρ₁ ρ₂ : ℝ) (k : Fin (L - 1)) :
    ssepSteadyProfile L a b ρ₁ ρ₂ ⟨k.1, by omega⟩ -
      ssepSteadyProfile L a b ρ₁ ρ₂ ⟨k.1 + 1, by omega⟩ = (ρ₁ - ρ₂) / ((L : ℝ) + a + b - 1) := by
  simp only [ssepSteadyProfile_def, Nat.cast_add, Nat.cast_one]; field_simp [hden]; ring

/-- **Steady-state SSEP bond current (`k`-independent)**: `(ρ₁ - ρ₂) / (L + a + b - 1)`. -/
theorem ssepBondCurrentMean_eq_steady (L : ℕ) [NeZero L] {α β γ δ : ℝ}
    (hαγ : 0 < α + γ) (hβδ : 0 < β + δ) {p : (Fin L → Bool) → ℝ}
    (hstat : ssepGenerator L α β γ δ *ᵥ p = 0) (hsum : ∑ c : Fin L → Bool, p c = 1)
    (k : Fin (L - 1)) :
    let a := 1 / (α + γ)
    let b := 1 / (β + δ)
    ssepBondCurrentMean p k = (α * a - δ * b) / ((L : ℝ) + a + b - 1) := by
  intro a b
  have hden : (L : ℝ) + a + b - 1 ≠ 0 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast NeZero.one_le
    have := one_div_pos.mpr hαγ; have := one_div_pos.mpr hβδ; linarith
  rw [ssepBondCurrentMean_eq_sub, siteOccMean_eq_ssepSteadyProfile L hαγ hβδ hstat hsum,
    siteOccMean_eq_ssepSteadyProfile L hαγ hβδ hstat hsum]
  exact ssepSteadyProfile_sub_succ hden (α * a) (δ * b) k

/-- **Weak left-contact limit (`a → +∞`)**: `ssepSteadyProfile L a b ρ₁ ρ₂ i → ρ₂`. -/
theorem tendsto_ssepSteadyProfile_atTop_left (L : ℕ) (b ρ₁ ρ₂ : ℝ) (i : Fin L) :
    Tendsto (fun a : ℝ ↦ ssepSteadyProfile L a b ρ₁ ρ₂ i) atTop (𝓝 ρ₂) := by
  let C : ℝ := ρ₁ * ((L : ℝ) - 1 - (i.1 : ℝ) + b) + ρ₂ * ((i.1 : ℝ) - (L : ℝ) - b + 1)
  let d : ℝ := (L : ℝ) + b - 1
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop d tendsto_id)
  have hlim : Tendsto (fun a : ℝ ↦ ρ₂ + C * (a + d)⁻¹) atTop (𝓝 ρ₂) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul C)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (-d)] with a ha
  have had : a + d ≠ 0 := by linarith
  rw [ssepSteadyProfile_def, show (L : ℝ) + a + b - 1 = a + d by dsimp [d]; ring]
  field_simp [had]; dsimp [C, d]; ring

/-- Macroscopic SSEP diffusivity `D(ρ) = 1`. -/
noncomputable def ssepDiffusivity (_ρ : ℝ) : ℝ := 1
theorem ssepDiffusivity_def (ρ : ℝ) : ssepDiffusivity ρ = 1 := rfl
@[simp, grind =] theorem ssepDiffusivity_apply (ρ : ℝ) : ssepDiffusivity ρ = 1 := rfl

/-- Macroscopic SSEP mobility `σ(ρ) = 2 * ρ * (1 - ρ)`. -/
noncomputable def ssepMobility (ρ : ℝ) : ℝ := 2 * ρ * (1 - ρ)
theorem ssepMobility_def (ρ : ℝ) : ssepMobility ρ = 2 * ρ * (1 - ρ) := rfl
@[simp, grind =] theorem ssepMobility_apply (ρ : ℝ) : ssepMobility ρ = 2 * ρ * (1 - ρ) := rfl

/-- **Large-`L` Fick scaling of the SSEP steady current**:
`L * ((ρ₁ - ρ₂) / (L + a + b - 1)) → ρ₁ - ρ₂` as `L → ∞`. -/
theorem tendsto_ssepSteadyCurrent_mul_length (a b ρ₁ ρ₂ : ℝ) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) * ((ρ₁ - ρ₂) / ((L : ℝ) + a + b - 1))) atTop (𝓝 (ρ₁ - ρ₂)) := by
  let d : ℝ := a + b - 1
  have hinv : Tendsto (fun L : ℕ ↦ ((L : ℝ) + d)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop d tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun L : ℕ ↦ (ρ₁ - ρ₂) - ((ρ₁ - ρ₂) * d) * ((L : ℝ) + d)⁻¹) atTop
      (𝓝 (ρ₁ - ρ₂)) := by simpa using tendsto_const_nhds.sub (hinv.const_mul ((ρ₁ - ρ₂) * d))
  refine hlim.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-d))] with L hL
  have hLd : (L : ℝ) + d ≠ 0 := by linarith
  rw [show (L : ℝ) + a + b - 1 = (L : ℝ) + d by dsimp [d]; ring]; field_simp [hLd]; ring

/-- Finite-size SSEP transport coefficients satisfy `IsFickDiffusive` and the SSEP Einstein
relation on `(0, 1)`. -/
theorem isFickDiffusive_ssep (a b e₀ : ℝ) :
    IsFickDiffusive (fun L _ρ ↦ 1 / ((L : ℝ) + a + b - 1))
        (fun L ρ ↦ 2 * ρ * (1 - ρ) / ((L : ℝ) + a + b - 1))
        ssepDiffusivity ssepMobility ∧
      ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        2 * ssepDiffusivity ρ = ssepMobility ρ * deriv (deriv (ssepFreeEnergy e₀)) ρ := by
  refine ⟨fun ρ ↦ ⟨by simpa using tendsto_ssepSteadyCurrent_mul_length a b 1 0,
    by simpa using tendsto_ssepSteadyCurrent_mul_length a b (2 * ρ * (1 - ρ)) 0⟩, fun ρ hρ ↦ ?_⟩
  rw [ssepDiffusivity_apply, ssepMobility_apply, deriv_deriv_ssepFreeEnergy e₀ hρ]
  have hρ0 : ρ ≠ 0 := hρ.1.ne'; have hρ1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.2.ne'
  field_simp [hρ0, hρ1]

end SSEPTransportCoefficients

/-! ### Section 8.1, Remark 3: Two-Point and Three-Point Truncated Correlations -/

section SSEPCorrelations

/-- Expected two-site occupation product `<n_i n_j>_p`. -/
noncomputable def twoSiteOccMean {L : ℕ} (p : (Fin L → Bool) → ℝ) (i j : Fin L) : ℝ :=
  ∑ c : Fin L → Bool, occInd (c i) * occInd (c j) * p c
theorem twoSiteOccMean_def {L : ℕ} (p : (Fin L → Bool) → ℝ) (i j : Fin L) :
    twoSiteOccMean p i j = ∑ c : Fin L → Bool, occInd (c i) * occInd (c j) * p c := rfl
@[simp, grind =] theorem twoSiteOccMean_zero {L : ℕ} (i j : Fin L) :
    twoSiteOccMean (0 : (Fin L → Bool) → ℝ) i j = 0 := by simp [twoSiteOccMean_def]
theorem twoSiteOccMean_add {L : ℕ} (p q : (Fin L → Bool) → ℝ) (i j : Fin L) :
    twoSiteOccMean (p + q) i j = twoSiteOccMean p i j + twoSiteOccMean q i j := by
  simp [twoSiteOccMean_def, mul_add, Finset.sum_add_distrib]

/-- Connected two-point occupation correlation `<n_i n_j>_c = <n_i n_j>_p - <n_i>_p <n_j>_p`. -/
noncomputable def twoSiteConnCorr {L : ℕ} (p : (Fin L → Bool) → ℝ) (i j : Fin L) : ℝ :=
  twoSiteOccMean p i j - siteOccMean p i * siteOccMean p j
theorem twoSiteConnCorr_def {L : ℕ} (p : (Fin L → Bool) → ℝ) (i j : Fin L) :
    twoSiteConnCorr p i j = twoSiteOccMean p i j - siteOccMean p i * siteOccMean p j := rfl

/-- Exact steady-state SSEP connected two-point correlation for `0 ≤ i.1 < j.1 < L`. -/
noncomputable def ssepSteadyConn2Pt (L : ℕ) (a b ρ₁ ρ₂ : ℝ) (i j : Fin L) : ℝ :=
  -(ρ₁ - ρ₂) ^ 2 * (((i.1 : ℝ) + a) * ((L : ℝ) - 1 - (j.1 : ℝ) + b)) /
    (((L : ℝ) + a + b - 1) ^ 2 * ((L : ℝ) + a + b - 2))
theorem ssepSteadyConn2Pt_def (L : ℕ) (a b ρ₁ ρ₂ : ℝ) (i j : Fin L) :
    ssepSteadyConn2Pt L a b ρ₁ ρ₂ i j =
      -(ρ₁ - ρ₂) ^ 2 * (((i.1 : ℝ) + a) * ((L : ℝ) - 1 - (j.1 : ℝ) + b)) /
        (((L : ℝ) + a + b - 1) ^ 2 * ((L : ℝ) + a + b - 2)) := rfl

private theorem swapCoord_bond_left {L : ℕ} (c : Fin L → Bool) (k : Fin (L - 1)) {m : Fin L}
    (hm : m.1 = k.1) :
    swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c m = c ⟨k.1 + 1, by omega⟩ := by
  rcases m with ⟨mv, hmlt⟩; dsimp only at hm; subst hm
  exact swapCoord_left _ _ c

private theorem swapCoord_bond_right {L : ℕ} (c : Fin L → Bool) (k : Fin (L - 1)) {m : Fin L}
    (hm : m.1 = k.1 + 1) :
    swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c m = c ⟨k.1, by omega⟩ := by
  rcases m with ⟨mv, hmlt⟩; dsimp only at hm; subst hm
  exact swapCoord_right _ _ c

private theorem swapCoord_bond_of_ne {L : ℕ} (c : Fin L → Bool) (k : Fin (L - 1)) {m : Fin L}
    (h1 : m.1 ≠ k.1) (h2 : m.1 ≠ k.1 + 1) :
    swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c m = c m :=
  swapCoord_of_ne c (fun h ↦ h1 (congrArg Fin.val h)) (fun h ↦ h2 (congrArg Fin.val h))

private theorem twoSiteOccMean_ssepGenerator_interior {L : ℕ} [NeZero L] (α β γ δ : ℝ)
    (p : (Fin L → Bool) → ℝ) {i j : Fin L} (hi0 : 0 < i.1) (hiL : i.1 + 1 < L)
    (hj0 : 0 < j.1) (hjL : j.1 + 1 < L) :
    twoSiteOccMean (ssepGenerator L α β γ δ *ᵥ p) i j =
      ∑ c : Fin L → Bool, (∑ k : Fin (L - 1),
        (occInd (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c i) *
          occInd (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c j) -
          occInd (c i) * occInd (c j))) * p c := by
  have hsite (u : Fin L) (hiu : i ≠ u) (hju : j ≠ u) (r₁ r₂ : ℝ) :
      twoSiteOccMean (ssepSiteGenerator L u r₁ r₂ *ᵥ p) i j = 0 := by
    rw [twoSiteOccMean_def, sum_mul_ssepSiteGenerator_mulVec]
    exact Finset.sum_eq_zero fun c _ ↦ by
      rw [setCoord_of_ne c _ hiu, setCoord_of_ne c _ hju, sub_self, mul_zero, zero_mul]
  have hi_ne0 : i ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
  have hj_ne0 : j ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
  let last : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  have hi_nel : i ≠ last := fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega
  have hj_nel : j ≠ last := fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega
  rw [ssepGenerator_eq_add, Matrix.add_mulVec, Matrix.add_mulVec, twoSiteOccMean_add,
    twoSiteOccMean_add, show ssepLeftGenerator L α γ = ssepSiteGenerator L 0 α γ from rfl,
    show ssepRightGenerator L β δ = ssepSiteGenerator L last δ β from rfl,
    hsite 0 hi_ne0 hj_ne0, hsite last hi_nel hj_nel, add_zero, add_zero,
    twoSiteOccMean_def, sum_mul_ssepBulkGenerator_mulVec]

/-- **Bulk two-point SSEP evolution for non-neighboring interior sites (`i.1 + 1 < j.1`)**. -/
theorem twoSiteOccMean_ssepGenerator_of_nonNeighbor {L : ℕ} [NeZero L] (α β γ δ : ℝ)
    (p : (Fin L → Bool) → ℝ) {i j : Fin L} (hi0 : 0 < i.1) (hij : i.1 + 1 < j.1)
    (hjL : j.1 + 1 < L) :
    twoSiteOccMean (ssepGenerator L α β γ δ *ᵥ p) i j =
      (twoSiteOccMean p ⟨i.1 - 1, by omega⟩ j + twoSiteOccMean p ⟨i.1 + 1, by omega⟩ j -
        2 * twoSiteOccMean p i j) +
      (twoSiteOccMean p i ⟨j.1 - 1, by omega⟩ + twoSiteOccMean p i ⟨j.1 + 1, by omega⟩ -
        2 * twoSiteOccMean p i j) := by
  rw [twoSiteOccMean_ssepGenerator_interior α β γ δ p hi0 (by omega) (by omega) hjL]
  have hinner (c : Fin L → Bool) : (∑ k : Fin (L - 1),
      (occInd (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c i) *
        occInd (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c j) -
        occInd (c i) * occInd (c j))) * p c =
      (occInd (c ⟨i.1 - 1, by omega⟩) * occInd (c j) +
        occInd (c ⟨i.1 + 1, by omega⟩) * occInd (c j) - 2 * (occInd (c i) * occInd (c j))) * p c +
      (occInd (c i) * occInd (c ⟨j.1 - 1, by omega⟩) +
        occInd (c i) * occInd (c ⟨j.1 + 1, by omega⟩) -
        2 * (occInd (c i) * occInd (c j))) * p c := by
    let k₁ : Fin (L - 1) := ⟨i.1 - 1, by omega⟩; let k₂ : Fin (L - 1) := ⟨i.1, by omega⟩
    let k₃ : Fin (L - 1) := ⟨j.1 - 1, by omega⟩; let k₄ : Fin (L - 1) := ⟨j.1, by omega⟩
    classical
    rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂, k₃, k₄} : Finset (Fin (L - 1))))
      fun k _ hk ↦ ?_]
    · have h12 : k₁ ∉ ({k₂, k₃, k₄} : Finset (Fin (L - 1))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₃] at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₄] at this; omega⟩
      have h23 : k₂ ∉ ({k₃, k₄} : Finset (Fin (L - 1))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [k₂, k₃] at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp [k₂, k₄] at this; omega⟩
      have h34 : k₃ ∉ ({k₄} : Finset (Fin (L - 1))) := Finset.notMem_singleton.mpr fun h ↦ by
        have := congrArg Fin.val h; dsimp [k₃, k₄] at this; omega
      rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_insert h34,
        Finset.sum_singleton]
      rw [swapCoord_bond_right c k₁ (by dsimp [k₁]; omega),
        swapCoord_bond_of_ne c k₁ (by dsimp [k₁]; omega) (by dsimp [k₁]; omega),
        swapCoord_bond_left c k₂ rfl,
        swapCoord_bond_of_ne c k₂ (by dsimp [k₂]; omega) (by dsimp [k₂]; omega),
        swapCoord_bond_of_ne c k₃ (by dsimp [k₃]; omega) (by dsimp [k₃]; omega),
        swapCoord_bond_right c k₃ (by dsimp [k₃]; omega),
        swapCoord_bond_of_ne c k₄ (by dsimp [k₄]; omega) (by dsimp [k₄]; omega),
        swapCoord_bond_left c k₄ rfl]
      ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have q1 : i.1 ≠ k.1 := fun h ↦ hk.2.1 (Fin.ext (by dsimp [k₂]; omega))
      have q2 : i.1 ≠ k.1 + 1 := fun h ↦ hk.1 (Fin.ext (by dsimp [k₁]; omega))
      have q3 : j.1 ≠ k.1 := fun h ↦ hk.2.2.2 (Fin.ext (by dsimp [k₄]; omega))
      have q4 : j.1 ≠ k.1 + 1 := fun h ↦ hk.2.2.1 (Fin.ext (by dsimp [k₃]; omega))
      rw [swapCoord_bond_of_ne c k q1 q2, swapCoord_bond_of_ne c k q3 q4, sub_self]
  simp_rw [hinner]
  simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, twoSiteOccMean_def]

/-- **Bulk two-point SSEP evolution for neighboring interior sites (`j.1 = i.1 + 1`)**. -/
theorem twoSiteOccMean_ssepGenerator_of_succ {L : ℕ} [NeZero L] (α β γ δ : ℝ)
    (p : (Fin L → Bool) → ℝ) {i j : Fin L} (hi0 : 0 < i.1) (hji : j.1 = i.1 + 1)
    (hjL : j.1 + 1 < L) :
    twoSiteOccMean (ssepGenerator L α β γ δ *ᵥ p) i j =
      twoSiteOccMean p ⟨i.1 - 1, by omega⟩ j + twoSiteOccMean p i ⟨j.1 + 1, by omega⟩ -
        2 * twoSiteOccMean p i j := by
  rw [twoSiteOccMean_ssepGenerator_interior α β γ δ p hi0 (by omega) (by omega) hjL]
  have hinner (c : Fin L → Bool) : (∑ k : Fin (L - 1),
      (occInd (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c i) *
        occInd (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c j) -
        occInd (c i) * occInd (c j))) * p c =
      (occInd (c ⟨i.1 - 1, by omega⟩) * occInd (c j) +
        occInd (c i) * occInd (c ⟨j.1 + 1, by omega⟩) -
        2 * (occInd (c i) * occInd (c j))) * p c := by
    let k₁ : Fin (L - 1) := ⟨i.1 - 1, by omega⟩
    let k₂ : Fin (L - 1) := ⟨i.1, by omega⟩; let k₃ : Fin (L - 1) := ⟨j.1, by omega⟩
    classical
    rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂, k₃} : Finset (Fin (L - 1))))
      fun k _ hk ↦ ?_]
    · have h12 : k₁ ∉ ({k₂, k₃} : Finset (Fin (L - 1))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₃] at this; omega⟩
      have h23 : k₂ ∉ ({k₃} : Finset (Fin (L - 1))) := Finset.notMem_singleton.mpr fun h ↦ by
        have := congrArg Fin.val h; dsimp [k₂, k₃] at this; omega
      rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
      have ej : (⟨k₂.1 + 1, by omega⟩ : Fin L) = j := Fin.ext (by dsimp [k₂]; omega)
      have ei : (⟨k₂.1, by omega⟩ : Fin L) = i := Fin.ext rfl
      rw [swapCoord_bond_right c k₁ (by dsimp [k₁]; omega),
        swapCoord_bond_of_ne c k₁ (by dsimp [k₁]; omega) (by dsimp [k₁]; omega),
        swapCoord_bond_left c k₂ rfl,
        swapCoord_bond_right c k₂ (by dsimp [k₂]; omega),
        swapCoord_bond_of_ne c k₃ (by dsimp [k₃]; omega) (by dsimp [k₃]; omega),
        swapCoord_bond_left c k₃ rfl, congrArg c ej, congrArg c ei]
      ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have q1 : i.1 ≠ k.1 := fun h ↦ hk.2.1 (Fin.ext (by dsimp [k₂]; omega))
      have q2 : i.1 ≠ k.1 + 1 := fun h ↦ hk.1 (Fin.ext (by dsimp [k₁]; omega))
      have q3 : j.1 ≠ k.1 := fun h ↦ hk.2.2 (Fin.ext (by dsimp [k₃]; omega))
      have q4 : j.1 ≠ k.1 + 1 := fun h ↦ hk.2.1 (Fin.ext (by dsimp [k₂]; omega))
      rw [swapCoord_bond_of_ne c k q1 q2, swapCoord_bond_of_ne c k q3 q4, sub_self]
  simp_rw [hinner]
  simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, twoSiteOccMean_def]

/-- `ssepSteadyConn2Pt` satisfies the homogeneous non-neighbor bulk Laplace equation. -/
theorem ssepSteadyConn2Pt_nonNeighbor_eq_zero (L : ℕ) (a b ρ₁ ρ₂ : ℝ) {i j : Fin L}
    (hi0 : 0 < i.1) (hij : i.1 + 1 < j.1) (hjL : j.1 + 1 < L) :
    ssepSteadyConn2Pt L a b ρ₁ ρ₂ ⟨i.1 - 1, by omega⟩ j +
      ssepSteadyConn2Pt L a b ρ₁ ρ₂ ⟨i.1 + 1, by omega⟩ j +
      ssepSteadyConn2Pt L a b ρ₁ ρ₂ i ⟨j.1 - 1, by omega⟩ +
      ssepSteadyConn2Pt L a b ρ₁ ρ₂ i ⟨j.1 + 1, by omega⟩ -
      4 * ssepSteadyConn2Pt L a b ρ₁ ρ₂ i j = 0 := by
  have hci : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcj : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp only [ssepSteadyConn2Pt_def, hci, hcj, Nat.cast_add, Nat.cast_one]; ring

/-- `ssepSteadyConn2Pt` satisfies the inhomogeneous neighbor stationary bulk equation
`C(i-1, i+1) + C(i, i+2) - 2 C(i, i+1) = (m_i - m_{i+1})^2`. -/
theorem ssepSteadyConn2Pt_succ_eq_sq {L : ℕ} {a b : ℝ} (hden₁ : (L : ℝ) + a + b - 1 ≠ 0)
    (hden₂ : (L : ℝ) + a + b - 2 ≠ 0) (ρ₁ ρ₂ : ℝ) {i j : Fin L} (hi0 : 0 < i.1)
    (hji : j.1 = i.1 + 1) (hjL : j.1 + 1 < L) :
    let m := ssepSteadyProfile L a b ρ₁ ρ₂
    ssepSteadyConn2Pt L a b ρ₁ ρ₂ ⟨i.1 - 1, by omega⟩ j +
        ssepSteadyConn2Pt L a b ρ₁ ρ₂ i ⟨j.1 + 1, by omega⟩ -
        2 * ssepSteadyConn2Pt L a b ρ₁ ρ₂ i j = (m i - m j) ^ 2 ∧
      m ⟨i.1 - 1, by omega⟩ * m j + m i * m ⟨j.1 + 1, by omega⟩ - 2 * m i * m j =
        -(m i - m j) ^ 2 := by
  intro m
  have hci : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcj : (j.1 : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast hji
  refine ⟨?_, ?_⟩
  · simp only [m, ssepSteadyConn2Pt_def, ssepSteadyProfile_def, hci, Nat.cast_add, Nat.cast_one,
      hcj]
    field_simp [hden₁, hden₂]; ring
  · simp only [m, ssepSteadyProfile_def, hci, Nat.cast_add, Nat.cast_one, hcj]
    field_simp [hden₁]; ring

/-- **Exact microscopic derivation of `ssepSteadyConn2Pt` on `L = 2`**. -/
theorem twoSiteConnCorr_two_eq_ssepSteadyConn2Pt {α β γ δ : ℝ}
    (hαγ : 0 < α + γ) (hβδ : 0 < β + δ) {p : (Fin 2 → Bool) → ℝ}
    (hstat : ssepGenerator 2 α β γ δ *ᵥ p = 0) (hsum : ∑ c : Fin 2 → Bool, p c = 1) :
    let a := 1 / (α + γ)
    let b := 1 / (β + δ)
    twoSiteConnCorr p 0 1 = ssepSteadyConn2Pt 2 a b (α * a) (δ * b) 0 1 := by
  intro a b
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hbulk : twoSiteOccMean (ssepBulkGenerator 2 *ᵥ p) 0 1 = 0 := by
    rw [twoSiteOccMean_def, sum_mul_ssepBulkGenerator_mulVec]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Finset.sum_eq_single (0 : Fin 1)]
    · simp [swapCoord_left, swapCoord_right, mul_comm]
    · intro k _ hk; exact absurd (Subsingleton.elim k 0) hk
    · intro h; exact absurd (Finset.mem_univ _) h
  have hleft : twoSiteOccMean (ssepLeftGenerator 2 α γ *ᵥ p) 0 1 =
      α * siteOccMean p 1 - (α + γ) * twoSiteOccMean p 0 1 := by
    rw [twoSiteOccMean_def, show ssepLeftGenerator 2 α γ = ssepSiteGenerator 2 0 α γ from rfl,
      sum_mul_ssepSiteGenerator_mulVec]
    simp only [siteOccMean_def, twoSiteOccMean_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [setCoord_same, setCoord_of_ne c _ h01]; cases c 0 <;> (simp; ring)
  have hright : twoSiteOccMean (ssepRightGenerator 2 β δ *ᵥ p) 0 1 =
      δ * siteOccMean p 0 - (β + δ) * twoSiteOccMean p 0 1 := by
    rw [twoSiteOccMean_def, show ssepRightGenerator 2 β δ = ssepSiteGenerator 2 1 δ β from rfl,
      sum_mul_ssepSiteGenerator_mulVec]
    simp only [siteOccMean_def, twoSiteOccMean_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [setCoord_same, setCoord_of_ne c _ h01.symm]; cases c 1 <;> (simp; ring)
  have h0 : twoSiteOccMean (ssepGenerator 2 α β γ δ *ᵥ p) 0 1 = 0 := by
    rw [hstat, twoSiteOccMean_zero]
  rw [ssepGenerator_eq_add, Matrix.add_mulVec, Matrix.add_mulVec, twoSiteOccMean_add,
    twoSiteOccMean_add, hbulk, hleft, hright, zero_add] at h0
  have ha : 0 < a := one_div_pos.mpr hαγ; have hb : 0 < b := one_div_pos.mpr hβδ
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have ht : twoSiteOccMean p 0 1 =
      (b * (α * a) * siteOccMean p 1 + a * (δ * b) * siteOccMean p 0) / (a + b) := by
    apply (eq_div_iff hab).mpr
    have hab_id : a + b = (α + γ + (β + δ)) * (a * b) := by
      calc a + b = a * ((β + δ) * b) + ((α + γ) * a) * b := by
            rw [mul_one_div_cancel hβδ.ne', mul_one_div_cancel hαγ.ne']; ring
        _ = (α + γ + (β + δ)) * (a * b) := by ring
    have hlin : (α + γ + (β + δ)) * twoSiteOccMean p 0 1 =
        α * siteOccMean p 1 + δ * siteOccMean p 0 := by linarith
    calc twoSiteOccMean p 0 1 * (a + b)
        = ((α + γ + (β + δ)) * twoSiteOccMean p 0 1) * (a * b) := by rw [hab_id]; ring
      _ = b * (α * a) * siteOccMean p 1 + a * (δ * b) * siteOccMean p 0 := by rw [hlin]; ring
  have halg (A B R₁ R₂ : ℝ) (hAB : A + B ≠ 0) (hAB1 : (2 : ℝ) + A + B - 1 ≠ 0)
      (hAB2 : (2 : ℝ) + A + B - 2 ≠ 0) :
      (B * R₁ * ssepSteadyProfile 2 A B R₁ R₂ 1 + A * R₂ * ssepSteadyProfile 2 A B R₁ R₂ 0) /
          (A + B) - ssepSteadyProfile 2 A B R₁ R₂ 0 * ssepSteadyProfile 2 A B R₁ R₂ 1 =
        ssepSteadyConn2Pt 2 A B R₁ R₂ 0 1 := by
    simp only [ssepSteadyProfile_def, ssepSteadyConn2Pt_def, Fin.val_zero, Fin.val_one,
      Nat.cast_ofNat]
    field_simp [hAB, hAB1, hAB2]; ring
  have hm0 : siteOccMean p 0 = ssepSteadyProfile 2 a b (α * a) (δ * b) 0 :=
    siteOccMean_eq_ssepSteadyProfile 2 hαγ hβδ hstat hsum 0
  have hm1 : siteOccMean p 1 = ssepSteadyProfile 2 a b (α * a) (δ * b) 1 :=
    siteOccMean_eq_ssepSteadyProfile 2 hαγ hβδ hstat hsum 1
  rw [twoSiteConnCorr_def, ht, hm0, hm1]
  exact halg a b (α * a) (δ * b) hab (by linarith) (by linarith)

/-- Truncated three-point occupation correlation `<n_i n_j n_k>_c`. -/
noncomputable def threeSiteConnCorr {L : ℕ} (p : (Fin L → Bool) → ℝ) (i j k : Fin L) : ℝ :=
  (∑ c : Fin L → Bool, occInd (c i) * occInd (c j) * occInd (c k) * p c) -
    twoSiteOccMean p i j * siteOccMean p k - twoSiteOccMean p i k * siteOccMean p j -
    twoSiteOccMean p j k * siteOccMean p i +
    2 * siteOccMean p i * siteOccMean p j * siteOccMean p k
theorem threeSiteConnCorr_def {L : ℕ} (p : (Fin L → Bool) → ℝ) (i j k : Fin L) :
    threeSiteConnCorr p i j k =
      (∑ c : Fin L → Bool, occInd (c i) * occInd (c j) * occInd (c k) * p c) -
        twoSiteOccMean p i j * siteOccMean p k - twoSiteOccMean p i k * siteOccMean p j -
        twoSiteOccMean p j k * siteOccMean p i +
        2 * siteOccMean p i * siteOccMean p j * siteOccMean p k := rfl

/-- Exact steady-state SSEP truncated three-point correlation for `0 ≤ i.1 < j.1 < k.1 < L`. -/
noncomputable def ssepSteadyConn3Pt (L : ℕ) (a b ρ₁ ρ₂ : ℝ) (i j k : Fin L) : ℝ :=
  -2 * (ρ₁ - ρ₂) ^ 3 *
    (((i.1 : ℝ) + a) * ((L : ℝ) + 1 + b - a - 2 * ((j.1 : ℝ) + 1)) *
      ((L : ℝ) - 1 - (k.1 : ℝ) + b)) /
    (((L : ℝ) + a + b - 1) ^ 3 * ((L : ℝ) + a + b - 2) * ((L : ℝ) + a + b - 3))
theorem ssepSteadyConn3Pt_def (L : ℕ) (a b ρ₁ ρ₂ : ℝ) (i j k : Fin L) :
    ssepSteadyConn3Pt L a b ρ₁ ρ₂ i j k = -2 * (ρ₁ - ρ₂) ^ 3 *
      (((i.1 : ℝ) + a) * ((L : ℝ) + 1 + b - a - 2 * ((j.1 : ℝ) + 1)) *
        ((L : ℝ) - 1 - (k.1 : ℝ) + b)) /
      (((L : ℝ) + a + b - 1) ^ 3 * ((L : ℝ) + a + b - 2) * ((L : ℝ) + a + b - 3)) := rfl

/-- Printed three-point formula with squared factor `(L + a + b - 2)^2` in the denominator. -/
noncomputable def ssepSteadyConn3PtPrinted (L : ℕ) (a b ρ₁ ρ₂ : ℝ) (i j k : Fin L) : ℝ :=
  -2 * (ρ₁ - ρ₂) ^ 3 *
    (((i.1 : ℝ) + a) * ((L : ℝ) + 1 + b - a - 2 * ((j.1 : ℝ) + 1)) *
      ((L : ℝ) - 1 - (k.1 : ℝ) + b)) /
    (((L : ℝ) + a + b - 1) ^ 3 * ((L : ℝ) + a + b - 2) ^ 2 * ((L : ℝ) + a + b - 3))
theorem ssepSteadyConn3PtPrinted_def (L : ℕ) (a b ρ₁ ρ₂ : ℝ) (i j k : Fin L) :
    ssepSteadyConn3PtPrinted L a b ρ₁ ρ₂ i j k = -2 * (ρ₁ - ρ₂) ^ 3 *
      (((i.1 : ℝ) + a) * ((L : ℝ) + 1 + b - a - 2 * ((j.1 : ℝ) + 1)) *
        ((L : ℝ) - 1 - (k.1 : ℝ) + b)) /
      (((L : ℝ) + a + b - 1) ^ 3 * ((L : ℝ) + a + b - 2) ^ 2 * ((L : ℝ) + a + b - 3)) := rfl

/-- Exact stationary probability vector of `ssepGenerator 3 2 1 1 1` on `Fin 3 → Bool`. -/
noncomputable def ssepThreeWitnessProb (c : Fin 3 → Bool) : ℝ :=
  match c 0, c 1, c 2 with
  | false, false, false => 63 / 935 | true, false, false => 117 / 935
  | false, true, false => 92 / 935 | true, true, false => 168 / 935
  | false, false, true => 72 / 935 | true, false, true => 133 / 935
  | false, true, true => 103 / 935 | true, true, true => 187 / 935
theorem ssepThreeWitnessProb_def (c : Fin 3 → Bool) :
    ssepThreeWitnessProb c = match c 0, c 1, c 2 with
      | false, false, false => 63 / 935 | true, false, false => 117 / 935
      | false, true, false => 92 / 935 | true, true, false => 168 / 935
      | false, false, true => 72 / 935 | true, false, true => 133 / 935
      | false, true, true => 103 / 935 | true, true, true => 187 / 935 := rfl

private theorem sum_fin_three_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ c : Fin 3 → Bool, f c =
      f ![false, false, false] + f ![true, false, false] + f ![false, true, false] +
      f ![true, true, false] + f ![false, false, true] + f ![true, false, true] +
      f ![false, true, true] + f ![true, true, true] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2], invFun := fun c ↦ (c 0, c 1, c 2),
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun c ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]; ring

private theorem ssepSiteGenerator_mulVec_apply {L : ℕ} (u : Fin L) (rIn rOut : ℝ)
    (p : (Fin L → Bool) → ℝ) (c' : Fin L → Bool) :
    (ssepSiteGenerator L u rIn rOut *ᵥ p) c' =
      (if c' u then -rOut else -rIn) * p c' +
        (if c' u then rIn else rOut) * p (setCoord c' u (!c' u)) := by
  have hflip_inv {a b : Fin L → Bool} (h : b = setCoord a u (!a u)) : a = setCoord b u (!b u) := by
    ext j; by_cases hj : j = u <;> simp [hj, h, setCoord_of_ne]
  let d := setCoord c' u (!c' u)
  have hne : d ≠ c' := fun h ↦ by simpa [d] using congrFun h u
  rw [Matrix.mulVec, dotProduct, sum_two_support_fin _ hne fun c h1 h2 ↦ by
    rw [ssepSiteGenerator_of_ne L u rIn rOut h1.symm (fun h ↦ h2 (hflip_inv h)), zero_mul],
    ssepSiteGenerator_diag]
  have hc' : c' = setCoord d u (!d u) := hflip_inv rfl
  have h2 : ssepSiteGenerator L u rIn rOut c' d = if c' u then rIn else rOut := by
    rw [hc', ssepSiteGenerator_flip]; simp only [d, setCoord_same]; cases c' u <;> simp
  rw [h2]

private theorem ssepBondGenerator_mulVec_apply {L : ℕ} (u v : Fin L)
    (p : (Fin L → Bool) → ℝ) (c' : Fin L → Bool) :
    (ssepBondGenerator L u v *ᵥ p) c' =
      if c' u = c' v then 0 else p (swapCoord u v c') - p c' := by
  rw [Matrix.mulVec, dotProduct]; split_ifs with heq
  · refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases h1 : c' = c
    · subst h1; rw [ssepBondGenerator_of_eq L u v heq, zero_mul]
    · by_cases h2 : c' = swapCoord u v c
      · have hu := congrFun h2 u; have hv := congrFun h2 v
        rw [swapCoord_left] at hu; rw [swapCoord_right] at hv
        rw [ssepBondGenerator_of_eq L u v (hv.symm.trans (heq.symm.trans hu)), zero_mul]
      · rw [ssepBondGenerator_of_ne L u v h1 h2, zero_mul]
  · let d := swapCoord u v c'
    have hswap : d ≠ c' := fun h ↦ heq (by simpa only [d, swapCoord_left] using (congrFun h u).symm)
    rw [sum_two_support_fin _ hswap fun c h1 h2 ↦ by
      rw [ssepBondGenerator_of_ne L u v h1.symm
        (fun h ↦ h2 (by simp [d, h, swapCoord_swapCoord])), zero_mul]]
    have hne' : d u ≠ d v := by simp only [d, swapCoord_left, swapCoord_right]; exact Ne.symm heq
    have hd : ssepBondGenerator L u v c' c' = -1 := by
      rw [ssepBondGenerator_def, asepBondGenerator_diag, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      cases c' u <;> rfl
    have hs : ssepBondGenerator L u v c' d = 1 := by
      rw [show c' = swapCoord u v d by simp [d, swapCoord_swapCoord]]
      exact ssepBondGenerator_swap_of_ne L u v hne'
    rw [hd, hs]; ring

/-- `ssepThreeWitnessProb` is strictly positive and sums to `1`. -/
theorem ssepThreeWitnessProb_pos_and_sum :
    (∀ c : Fin 3 → Bool, 0 < ssepThreeWitnessProb c) ∧
      ∑ c : Fin 3 → Bool, ssepThreeWitnessProb c = 1 := by
  refine ⟨fun c ↦ ?_, ?_⟩
  · rw [ssepThreeWitnessProb_def]; cases c 0 <;> cases c 1 <;> cases c 2 <;> norm_num
  · rw [sum_fin_three_bool]
    simp only [ssepThreeWitnessProb_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; norm_num

/-- `ssepThreeWitnessProb` is stationary under `ssepGenerator 3 2 1 1 1`. -/
theorem ssepGenerator_three_mulVec_ssepThreeWitnessProb :
    ssepGenerator 3 2 1 1 1 *ᵥ ssepThreeWitnessProb = 0 := by
  have hbulk : ∀ p c', (ssepBulkGenerator 3 *ᵥ p) c' =
      (ssepBondGenerator 3 0 1 *ᵥ p) c' + (ssepBondGenerator 3 1 2 *ᵥ p) c' := fun p c' ↦ by
    rw [ssepBulkGenerator_eq_sum, Matrix.sum_mulVec, Fin.sum_univ_two]; rfl
  ext c'
  rw [Pi.zero_apply, ssepGenerator_eq_add, Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply,
    Pi.add_apply, hbulk, ssepBondGenerator_mulVec_apply, ssepBondGenerator_mulVec_apply,
    show ssepLeftGenerator 3 2 1 = ssepSiteGenerator 3 0 2 1 from rfl,
    show ssepRightGenerator 3 1 1 = ssepSiteGenerator 3 2 1 1 from rfl,
    ssepSiteGenerator_mulVec_apply, ssepSiteGenerator_mulVec_apply]
  have h01 : (1 : Fin 3) ≠ 0 := by decide
  have h02 : (2 : Fin 3) ≠ 0 := by decide
  have h12 : (2 : Fin 3) ≠ 1 := by decide
  simp only [ssepThreeWitnessProb_def, setCoord_same, setCoord_of_ne _ _ h01,
    setCoord_of_ne _ _ h02, setCoord_of_ne _ _ h02.symm, setCoord_of_ne _ _ h12.symm,
    swapCoord_left, swapCoord_right, swapCoord_of_ne _ h02 h12,
    swapCoord_of_ne _ h01.symm h02.symm]
  cases c' 0 <;> cases c' 1 <;> cases c' 2 <;> norm_num

/-- `threeSiteConnCorr ssepThreeWitnessProb 0 1 2` agrees with `ssepSteadyConn3Pt` (`-2 / 270215`).
-/
theorem threeSiteConnCorr_ssepThreeWitnessProb_eq :
    threeSiteConnCorr ssepThreeWitnessProb 0 1 2 =
        ssepSteadyConn3Pt 3 (1 / 3) (1 / 2) (2 / 3) (1 / 2) 0 1 2 ∧
      threeSiteConnCorr ssepThreeWitnessProb 0 1 2 = -2 / 270215 := by
  have heval : threeSiteConnCorr ssepThreeWitnessProb 0 1 2 = -2 / 270215 := by
    simp only [threeSiteConnCorr_def, twoSiteOccMean_def, siteOccMean_def, sum_fin_three_bool,
      ssepThreeWitnessProb_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, occInd_false, occInd_true]; norm_num
  have hform : ssepSteadyConn3Pt 3 (1 / 3) (1 / 2) (2 / 3) (1 / 2) 0 1 2 = -2 / 270215 := by
    rw [ssepSteadyConn3Pt_def]; norm_num
  exact ⟨heval.trans hform.symm, heval⟩

/-- **Stationary `L = 3` counterexample to `ssepSteadyConn3PtPrinted`**. -/
theorem threeSiteConnCorr_ssepThreeWitnessProb_ne_printed :
    ssepSteadyConn3PtPrinted 3 (1 / 3) (1 / 2) (2 / 3) (1 / 2) 0 1 2 = -12 / 2972365 ∧
      threeSiteConnCorr ssepThreeWitnessProb 0 1 2 ≠
        ssepSteadyConn3PtPrinted 3 (1 / 3) (1 / 2) (2 / 3) (1 / 2) 0 1 2 := by
  have hpr : ssepSteadyConn3PtPrinted 3 (1 / 3) (1 / 2) (2 / 3) (1 / 2) 0 1 2 = -12 / 2972365 := by
    rw [ssepSteadyConn3PtPrinted_def]; norm_num
  exact ⟨hpr, by rw [threeSiteConnCorr_ssepThreeWitnessProb_eq.2, hpr]; norm_num⟩

end SSEPCorrelations

end Papers.arxiv_2505_15618
