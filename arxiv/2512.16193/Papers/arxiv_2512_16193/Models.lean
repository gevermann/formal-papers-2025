module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narumi Fujii, Keisuke Taga, Riccardo Muolo,
   Bob Rink, Hiroya Nakao, "Emergence of higher-order interactions in systems of coupled
   Kuramoto oscillators with time delay", arXiv:2512.16193 (v2),
   https://arxiv.org/abs/2512.16193, DOI: https://doi.org/10.1103/s2n5-4ps2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Basic.NNReal.Basic

/-!
# Models and Order Parameters for Time-Delayed Kuramoto Oscillators

Core definitions and basic identities for the time-delayed Kuramoto model, its second-order
higher-order interaction approximation, lagged complex order parameters, Ott--Antonsen
mean-field dynamics, polar amplitude-phase reduction, and Lorentzian frequency density.

## Main declarations

- `delayKuramotoRHS`: right-hand side of the time-delayed pairwise Kuramoto system.
- `freqKernelSin`, `freqKernelCos`: second-order frequency-difference interaction kernels
  $f_1(\omega_l, \omega_k)$ and $f_2(\omega_l, \omega_k)$.
- `secondOrderKuramotoRHS`: second-order approximate ODE right-hand side with two-body and
  three-body interactions.
- `identicalHigherOrderRHS`: identical-frequency reduction with $(2, -1, -1)$ three-body
  coupling.
- `twoOscillatorPhaseDiffRHS`: phase-difference right-hand side for $N = 2$ identical
  oscillators.
- `laggedOrderParam`: general complex order parameters $z_m$ incorporating phase lags
  $\omega_j \tau$.
- `meanFieldCouplingField`, `meanFieldApproxRHS`: mean-field complex forcing $H_j$ and
  approximate phase dynamics.
- `identicalOrderParamCoeff`, `identicalOrderParamODE`, `orderParamAmpRHS`,
  `orderParamPhaseRHS`: reduced Ott--Antonsen complex and polar $(R, \Psi)$ right-hand sides
  for identical oscillators.
- `lorentzianDensity`: normalized Lorentzian natural-frequency density $g(\omega)$.

## Source correspondence

- `delayKuramotoRHS`: `main_PRE.tex` Sec. II, Eq. (1).
- `secondOrderKuramotoRHS`, `freqKernelSin`, `freqKernelCos`: `main_PRE.tex` Sec. II,
  Eqs. (3)--(5).
- `identicalHigherOrderRHS`: `main_PRE.tex` Sec. II, Eq. (6).
- `twoOscillatorPhaseDiffRHS`: `main_PRE.tex` Sec. II, Eq. (7).
- `laggedOrderParam`: `main_PRE.tex` Sec. IV, Eq. (8).
- `meanFieldCouplingField`, `meanFieldApproxRHS`: `main_PRE.tex` Sec. IV, Eq. (9).
- `identicalOrderParamODE`: `main_PRE.tex` Sec. IV, Eq. (10).
- `orderParamAmpRHS`, `orderParamPhaseRHS`: equivalent polar $(R, \Psi)$ decomposition of
  `main_PRE.tex` Eq. (10) (the explicit polar Eqs. (12)--(13) of `v1` are omitted in
  `main_PRE.tex`).
- `lorentzianDensity`: `main_PRE.tex` Sec. IV.
-/

namespace Papers.arxiv_2512_16193

open scoped BigOperators NNReal
open Complex Real MeasureTheory

public section

/-- Right-hand side of the time-delayed pairwise Kuramoto system (`main_PRE.tex` Eq. (1)) for the
`j`-th oscillator at time `t`, given natural frequencies `ω`, coupling strength `ε`, time
delay `τ`, and phase trajectory `θ : ℝ → Fin N → ℝ`. -/
noncomputable def delayKuramotoRHS (N : ℕ) (ω : Fin N → ℝ) (ε τ : ℝ)
    (θ : ℝ → Fin N → ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  ω j + (ε / (N : ℝ)) *
    ∑ k ∈ Finset.univ.erase j, Real.sin (θ (t - τ) k - θ t j)

/-- Unfolding lemma for `delayKuramotoRHS`. -/
theorem delayKuramotoRHS_def (N : ℕ) (ω : Fin N → ℝ) (ε τ : ℝ)
    (θ : ℝ → Fin N → ℝ) (t : ℝ) (j : Fin N) :
    delayKuramotoRHS N ω ε τ θ t j =
      ω j + (ε / (N : ℝ)) *
        ∑ k ∈ Finset.univ.erase j, Real.sin (θ (t - τ) k - θ t j) := by
  unfold delayKuramotoRHS
  rfl

/-- Second-order sine interaction kernel `f₁(ωₗ, ωₖ)` (`main_PRE.tex` Eq. (4)), equal to
`sin((ωₗ - ωₖ) τ) / (ωₗ - ωₖ)` for `ωₗ ≠ ωₖ` and `τ` on the diagonal `ωₗ = ωₖ`. -/
noncomputable def freqKernelSin (τ ωl ωk : ℝ) : ℝ :=
  if ωl = ωk then τ else Real.sin ((ωl - ωk) * τ) / (ωl - ωk)

/-- Unfolding lemma for `freqKernelSin`. -/
theorem freqKernelSin_def (τ ωl ωk : ℝ) :
    freqKernelSin τ ωl ωk =
      if ωl = ωk then τ else Real.sin ((ωl - ωk) * τ) / (ωl - ωk) := by
  unfold freqKernelSin
  rfl

@[simp]
theorem freqKernelSin_self (τ ω : ℝ) : freqKernelSin τ ω ω = τ := by
  simp [freqKernelSin]

theorem freqKernelSin_of_ne (τ : ℝ) {ωl ωk : ℝ} (h : ωl ≠ ωk) :
    freqKernelSin τ ωl ωk = Real.sin ((ωl - ωk) * τ) / (ωl - ωk) := by
  simp [freqKernelSin, h]

/-- Second-order cosine interaction kernel `f₂(ωₗ, ωₖ)` (`main_PRE.tex` Eq. (5)), equal to
`(1 - cos((ωₗ - ωₖ) τ)) / (ωₗ - ωₖ)` for `ωₗ ≠ ωₖ` and `0` on the diagonal `ωₗ = ωₖ`. -/
noncomputable def freqKernelCos (τ ωl ωk : ℝ) : ℝ :=
  if ωl = ωk then 0 else (1 - Real.cos ((ωl - ωk) * τ)) / (ωl - ωk)

/-- Unfolding lemma for `freqKernelCos`. -/
theorem freqKernelCos_def (τ ωl ωk : ℝ) :
    freqKernelCos τ ωl ωk =
      if ωl = ωk then 0 else (1 - Real.cos ((ωl - ωk) * τ)) / (ωl - ωk) := by
  unfold freqKernelCos
  rfl

@[simp]
theorem freqKernelCos_self (τ ω : ℝ) : freqKernelCos τ ω ω = 0 := by
  simp [freqKernelCos]

theorem freqKernelCos_of_ne (τ : ℝ) {ωl ωk : ℝ} (h : ωl ≠ ωk) :
    freqKernelCos τ ωl ωk = (1 - Real.cos ((ωl - ωk) * τ)) / (ωl - ωk) := by
  simp [freqKernelCos, h]

/-- Second-order higher-order Kuramoto ODE right-hand side (`main_PRE.tex` Eq. (3), omitting the
`O(ε³)` remainder), featuring pairwise phase-lagged interactions at `O(ε)` and three-body
interactions at `O(ε²)`. -/
noncomputable def secondOrderKuramotoRHS (N : ℕ) (ω : Fin N → ℝ) (ε τ : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  ω j +
    (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ k - θ j - ω k * τ) +
    (ε ^ 2 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
      Real.cos (θ k - θ j - ω k * τ) *
        (-Real.sin (θ l - θ k - ω l * τ) * freqKernelSin τ (ω l) (ω k) +
          Real.cos (θ l - θ k - ω l * τ) * freqKernelCos τ (ω l) (ω k))

/-- Unfolding lemma for `secondOrderKuramotoRHS`. -/
theorem secondOrderKuramotoRHS_def (N : ℕ) (ω : Fin N → ℝ) (ε τ : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    secondOrderKuramotoRHS N ω ε τ θ j =
      ω j +
        (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ k - θ j - ω k * τ) +
        (ε ^ 2 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
          Real.cos (θ k - θ j - ω k * τ) *
            (-Real.sin (θ l - θ k - ω l * τ) * freqKernelSin τ (ω l) (ω k) +
              Real.cos (θ l - θ k - ω l * τ) * freqKernelCos τ (ω l) (ω k)) := by
  unfold secondOrderKuramotoRHS
  rfl

/-- Identical-oscillator higher-order Kuramoto ODE right-hand side (`main_PRE.tex` Eq. (6)) with
Kuramoto--Sakaguchi pairwise lag `ω₀ τ` and `(2, -1, -1)` three-body coupling of strength
`ε² τ`. -/
noncomputable def identicalHigherOrderRHS (N : ℕ) (ω₀ ε τ : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  ω₀ +
    (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ k - θ j - ω₀ * τ) +
    (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
      (-Real.sin (θ l - θ j - 2 * ω₀ * τ) + Real.sin (2 * θ k - θ l - θ j))

/-- Unfolding lemma for `identicalHigherOrderRHS`. -/
theorem identicalHigherOrderRHS_def (N : ℕ) (ω₀ ε τ : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    identicalHigherOrderRHS N ω₀ ε τ θ j =
      ω₀ +
        (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ k - θ j - ω₀ * τ) +
        (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
          (-Real.sin (θ l - θ j - 2 * ω₀ * τ) + Real.sin (2 * θ k - θ l - θ j)) := by
  unfold identicalHigherOrderRHS
  rfl

/-- Phase-difference ODE right-hand side for `N = 2` identical oscillators (`main_PRE.tex` Eq. (7)),
governing `φ = θ₁ - θ₂`. -/
noncomputable def twoOscillatorPhaseDiffRHS (ω₀ ε τ φ : ℝ) : ℝ :=
  -(ε ^ 2 * τ / 2) * Real.sin φ * ((2 / (ε * τ)) * Real.cos (ω₀ * τ) + Real.cos φ)

/-- Unfolding lemma for `twoOscillatorPhaseDiffRHS`. -/
theorem twoOscillatorPhaseDiffRHS_def (ω₀ ε τ φ : ℝ) :
    twoOscillatorPhaseDiffRHS ω₀ ε τ φ =
      -(ε ^ 2 * τ / 2) * Real.sin φ * ((2 / (ε * τ)) * Real.cos (ω₀ * τ) + Real.cos φ) := by
  unfold twoOscillatorPhaseDiffRHS
  rfl

/-- General `m`-th complex order parameter `zₘ` incorporating phase lags `ωⱼ τ`
(`main_PRE.tex` Eq. (8)), expressed via `Dynamics.kuramotoMeanField`. -/
noncomputable def laggedOrderParam (N : ℕ) (ω : Fin N → ℝ) (τ : ℝ)
    (θ : Fin N → ℝ) (m : ℕ) : ℂ :=
  Dynamics.kuramotoMeanField N (fun j ↦ (m : ℝ) * (θ j - ω j * τ))

/-- Unfolding lemma for `laggedOrderParam`. -/
theorem laggedOrderParam_def (N : ℕ) (ω : Fin N → ℝ) (τ : ℝ)
    (θ : Fin N → ℝ) (m : ℕ) :
    laggedOrderParam N ω τ θ m =
      ((N : ℝ)⁻¹ : ℂ) *
        ∑ j : Fin N, Complex.exp ((m : ℂ) * Complex.I * ((θ j - ω j * τ : ℝ) : ℂ)) := by
  rw [laggedOrderParam, Dynamics.kuramotoMeanField_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring_nf

/-- For identical frequencies `ωⱼ = ω₀`, the first lagged order parameter equals
`e^{-i ω₀ τ} · kuramotoMeanField N θ`. -/
theorem laggedOrderParam_one_const_freq (N : ℕ) (ω₀ τ : ℝ) (θ : Fin N → ℝ) :
    laggedOrderParam N (fun _ ↦ ω₀) τ θ 1 =
      Complex.exp (-Complex.I * (ω₀ * τ : ℝ)) * Dynamics.kuramotoMeanField N θ := by
  have h1 : laggedOrderParam N (fun _ ↦ ω₀) τ θ 1 =
      Dynamics.kuramotoMeanField N (fun j ↦ θ j + (-(ω₀ * τ))) := by
    unfold laggedOrderParam
    congr 1
    ext j
    simp [sub_eq_add_neg]
  rw [h1, Dynamics.kuramotoMeanField_add_const N θ (-(ω₀ * τ))]
  congr 1
  push_cast
  ring_nf

/-- Complex mean-field forcing `Hⱼ` (`main_PRE.tex` Eq. (9)) acting on an oscillator of natural
frequency `ω` in terms of the first two lagged order parameters `z₁, z₂`. -/
noncomputable def meanFieldCouplingField (ε τ ω : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (ε : ℂ) * z₁ -
    ((ε ^ 2 * τ / 2 : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (ω * τ : ℝ)) * z₁ -
        Complex.exp (Complex.I * (ω * τ : ℝ)) * star z₁ * z₂)

/-- Unfolding lemma for `meanFieldCouplingField`. -/
theorem meanFieldCouplingField_def (ε τ ω : ℝ) (z₁ z₂ : ℂ) :
    meanFieldCouplingField ε τ ω z₁ z₂ =
      (ε : ℂ) * z₁ -
        ((ε ^ 2 * τ / 2 : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (ω * τ : ℝ)) * z₁ -
            Complex.exp (Complex.I * (ω * τ : ℝ)) * star z₁ * z₂) := by
  unfold meanFieldCouplingField
  rfl

/-- Mean-field approximate phase ODE right-hand side (`main_PRE.tex` Eq. (9)) in terms of the
lagged order parameters `z₁, z₂`. -/
noncomputable def meanFieldApproxRHS (N : ℕ) (ω : Fin N → ℝ) (ε τ : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  let H := meanFieldCouplingField ε τ (ω j)
    (laggedOrderParam N ω τ θ 1) (laggedOrderParam N ω τ θ 2)
  ω j + ((Complex.exp (-Complex.I * (θ j : ℂ)) * H -
    Complex.exp (Complex.I * (θ j : ℂ)) * star H) / (2 * Complex.I)).re

/-- Unfolding lemma for `meanFieldApproxRHS`. -/
theorem meanFieldApproxRHS_def (N : ℕ) (ω : Fin N → ℝ) (ε τ : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    meanFieldApproxRHS N ω ε τ θ j =
      let H := meanFieldCouplingField ε τ (ω j)
        (laggedOrderParam N ω τ θ 1) (laggedOrderParam N ω τ θ 2)
      ω j + ((Complex.exp (-Complex.I * (θ j : ℂ)) * H -
        Complex.exp (Complex.I * (θ j : ℂ)) * star H) / (2 * Complex.I)).re := by
  unfold meanFieldApproxRHS
  rfl

/-- Complex growth coefficient in the Ott--Antonsen order-parameter ODE (`main_PRE.tex` Eq. (10))
evaluated at squared amplitude `rSq = ‖z₁‖²`. -/
noncomputable def identicalOrderParamCoeff (ω₀ ε τ rSq : ℝ) : ℂ :=
  Complex.I * (ω₀ : ℂ) +
    ((ε / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω₀ * τ : ℝ)) -
    ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * (ω₀ * τ : ℝ)) -
    (((ε / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω₀ * τ : ℝ)) -
      ((ε ^ 2 * τ / 4 : ℝ) : ℂ) -
      ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * (ω₀ * τ : ℝ))) * (rSq : ℂ) -
    ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * ((rSq ^ 2 : ℝ) : ℂ)

/-- Unfolding lemma for `identicalOrderParamCoeff`. -/
theorem identicalOrderParamCoeff_def (ω₀ ε τ rSq : ℝ) :
    identicalOrderParamCoeff ω₀ ε τ rSq =
      Complex.I * (ω₀ : ℂ) +
        ((ε / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω₀ * τ : ℝ)) -
        ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * (ω₀ * τ : ℝ)) -
        (((ε / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω₀ * τ : ℝ)) -
          ((ε ^ 2 * τ / 4 : ℝ) : ℂ) -
          ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * (ω₀ * τ : ℝ))) * (rSq : ℂ) -
        ((ε ^ 2 * τ / 4 : ℝ) : ℂ) * ((rSq ^ 2 : ℝ) : ℂ) := by
  unfold identicalOrderParamCoeff
  rfl

/-- Right-hand side of the reduced complex order-parameter ODE (`main_PRE.tex` Eq. (10)) for
identical oscillators in the continuum limit. -/
noncomputable def identicalOrderParamODE (ω₀ ε τ : ℝ) (z₁ : ℂ) : ℂ :=
  identicalOrderParamCoeff ω₀ ε τ (Complex.normSq z₁) * z₁

/-- Unfolding lemma for `identicalOrderParamODE`. -/
theorem identicalOrderParamODE_def (ω₀ ε τ : ℝ) (z₁ : ℂ) :
    identicalOrderParamODE ω₀ ε τ z₁ =
      identicalOrderParamCoeff ω₀ ε τ (Complex.normSq z₁) * z₁ := by
  unfold identicalOrderParamODE
  rfl

/-- Right-hand side of the polar amplitude ODE for the Kuramoto order parameter `R` derived from
`main_PRE.tex` Eq. (10) (Eq. (12) in `v1`, omitted in `main_PRE.tex`). -/
noncomputable def orderParamAmpRHS (ω₀ ε τ R : ℝ) : ℝ :=
  ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) * R -
    ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) -
      (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) * R ^ 3 -
    (ε ^ 2 * τ / 4) * R ^ 5

/-- Unfolding lemma for `orderParamAmpRHS`. -/
theorem orderParamAmpRHS_def (ω₀ ε τ R : ℝ) :
    orderParamAmpRHS ω₀ ε τ R =
      ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) * R -
        ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) -
          (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) * R ^ 3 -
        (ε ^ 2 * τ / 4) * R ^ 5 := by
  unfold orderParamAmpRHS
  rfl

/-- Polynomial factorization of `orderParamAmpRHS` isolating the roots `R = 0`, `R = ±1`, and
the interior root `R² = -(2 / (ε τ)) cos(ω₀ τ) + cos(2 ω₀ τ)`. -/
theorem orderParamAmpRHS_factorization (ω₀ ε τ R : ℝ) :
    orderParamAmpRHS ω₀ ε τ R =
      R * (1 - R ^ 2) *
        (((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) +
          (ε ^ 2 * τ / 4) * R ^ 2) := by
  rw [orderParamAmpRHS_def]
  ring

/-- Right-hand side of the polar collective-phase ODE for `Ψ` derived from `main_PRE.tex`
Eq. (10) (Eq. (13) in `v1`, omitted in `main_PRE.tex`). -/
noncomputable def orderParamPhaseRHS (ω₀ ε τ R : ℝ) : ℝ :=
  ω₀ - (ε / 2) * Real.sin (ω₀ * τ) + (ε ^ 2 * τ / 4) * Real.sin (2 * ω₀ * τ) -
    ((ε / 2) * Real.sin (ω₀ * τ) - (ε ^ 2 * τ / 4) * Real.sin (2 * ω₀ * τ)) * R ^ 2

/-- Unfolding lemma for `orderParamPhaseRHS`. -/
theorem orderParamPhaseRHS_def (ω₀ ε τ R : ℝ) :
    orderParamPhaseRHS ω₀ ε τ R =
      ω₀ - (ε / 2) * Real.sin (ω₀ * τ) + (ε ^ 2 * τ / 4) * Real.sin (2 * ω₀ * τ) -
        ((ε / 2) * Real.sin (ω₀ * τ) - (ε ^ 2 * τ / 4) * Real.sin (2 * ω₀ * τ)) * R ^ 2 := by
  unfold orderParamPhaseRHS
  rfl

/-- Lorentzian natural-frequency density `g(ω) = (γ / π) / ((ω - ω₀)² + γ²)` (`main_PRE.tex`
Sec. IV). -/
noncomputable def lorentzianDensity (ω₀ γ ω : ℝ) : ℝ :=
  (γ / Real.pi) / ((ω - ω₀) ^ 2 + γ ^ 2)

/-- Unfolding lemma for `lorentzianDensity`. -/
theorem lorentzianDensity_def (ω₀ γ ω : ℝ) :
    lorentzianDensity ω₀ γ ω = (γ / Real.pi) / ((ω - ω₀) ^ 2 + γ ^ 2) := by
  unfold lorentzianDensity
  rfl

/-- Connection between `lorentzianDensity` and Mathlib's `ProbabilityTheory.cauchyPDFReal` for
nonnegative width `γ ≥ 0`. -/
theorem lorentzianDensity_eq_cauchyPDFReal (ω₀ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℝ) :
    lorentzianDensity ω₀ γ ω = ProbabilityTheory.cauchyPDFReal ω₀ (Real.toNNReal γ) ω := by
  rw [lorentzianDensity_def, ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal γ hγ]
  ring

theorem lorentzianDensity_pos (ω₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) (ω : ℝ) :
    0 < lorentzianDensity ω₀ γ ω := by
  rw [lorentzianDensity_def]
  exact div_pos (div_pos hγ Real.pi_pos) (by positivity)

theorem integrable_lorentzianDensity (ω₀ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Integrable (lorentzianDensity ω₀ γ) := by
  have h : lorentzianDensity ω₀ γ = ProbabilityTheory.cauchyPDFReal ω₀ (Real.toNNReal γ) :=
    funext (lorentzianDensity_eq_cauchyPDFReal ω₀ hγ)
  rw [h]
  exact ProbabilityTheory.integrable_cauchyPDFReal ω₀

/-- Normalization of the Lorentzian density: `∫ ω, lorentzianDensity ω₀ γ ω = 1` for `γ > 0`. -/
theorem integral_lorentzianDensity_eq_one (ω₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ ω, lorentzianDensity ω₀ γ ω = 1 := by
  have h : lorentzianDensity ω₀ γ = ProbabilityTheory.cauchyPDFReal ω₀ (Real.toNNReal γ) :=
    funext (lorentzianDensity_eq_cauchyPDFReal ω₀ (le_of_lt hγ))
  have hne : Real.toNNReal γ ≠ 0 := by
    intro heq
    have hval : (Real.toNNReal γ : ℝ) = 0 := congrArg NNReal.toReal heq
    rw [Real.coe_toNNReal γ (le_of_lt hγ)] at hval
    exact ne_of_gt hγ hval
  rw [h]
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one ω₀ hne

end

end Papers.arxiv_2512_16193
