module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Core Definitions for Partition Function Zeros of Paths and ASEP Normalizations

Canonical definitions for the random allocation ensembles, binomial and Dyck walk generating
functions, critical curves, thermodynamic potentials, and open-boundary totally asymmetric simple
exclusion process (TASEP) steady-state normalizations studied in `arXiv:2501.14953v1`.

## Main declarations

- `Papers.arxiv_2501_14953.canonicalPartition`: canonical random allocation partition function
  $Z_{S,N}$ with single-box weight sequence $w$.
- `Papers.arxiv_2501_14953.boxGeneratingFun`, `Papers.arxiv_2501_14953.fixedBoxPartition`,
  `Papers.arxiv_2501_14953.fixedParticlePartition`,
  `Papers.arxiv_2501_14953.grandCanonicalPartition`: generating functions across the four
  random allocation ensembles.
- `Papers.arxiv_2501_14953.CompositionRegime`,
  `Papers.arxiv_2501_14953.classifyCompositionRegime`: singular composition regimes
  (supercritical, subcritical, critical).
- `Papers.arxiv_2501_14953.binomialWeight`, `Papers.arxiv_2501_14953.binomialGenFun`,
  `Papers.arxiv_2501_14953.binomialGenFunInv`: binomial weight family and conformal inverse.
- `Papers.arxiv_2501_14953.dyckExcursionWeight`, `Papers.arxiv_2501_14953.dyckExcursionGenFun`,
  `Papers.arxiv_2501_14953.dyckCriticalCurve`, `Papers.arxiv_2501_14953.dyckThermoPotential`,
  `Papers.arxiv_2501_14953.dyckOrderParam`, `Papers.arxiv_2501_14953.dyckSusceptibility`,
  `Papers.arxiv_2501_14953.dyckMeanExcursions`,
  `Papers.arxiv_2501_14953.bernoulliBridgeWeight`,
  `Papers.arxiv_2501_14953.probBridgeWeight`,
  `Papers.arxiv_2501_14953.bernoulliBridgeEnsembleGenFun`: adsorbing Dyck walk generating
  functions, critical locus, free energy, order parameters, and Bernoulli bridge weights.
- `Papers.arxiv_2501_14953.AsepConfig`, `Papers.arxiv_2501_14953.asepTransitionRate`,
  `Papers.arxiv_2501_14953.IsAsepSteadyState`, `Papers.arxiv_2501_14953.asepNormPoly`,
  `Papers.arxiv_2501_14953.asepGrandCanonicalNorm`, `Papers.arxiv_2501_14953.asepConvRadius`,
  `Papers.arxiv_2501_14953.AsepPhase`, `Papers.arxiv_2501_14953.asepFreeEnergy`:
  open-boundary TASEP configurations, transition rates, exact steady-state normalization,
  grand-canonical generating function, and phase diagram.

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Sections 1--7
  (Equations (1)--(64)).

## Formalization notes

- Equation (6) (line 73) writes `∇² Φ = (2π)⁻¹ ρ` rather than `2π ρ`.
- Equation (7) (`\label{density}`, line 81) divides the imaginary derivative jump by
  `2 * π * I` rather than `2 * π`; `lineZeroDensityFromDeriv` uses the real-valued normal-limit
  jump with tangent speed `‖γ'(s)‖ / (2 * π)` consistent with Equation (35).
- Equation (10) (`\label{fnsaddle}`, line 122) omits `\ln` in `-(n + 1) \ln z` inside the
  saddle-point exponent.
- Section 4 prose (line 306) omits `-ln` in `exp(S (-ln z₀(u) + o(1)))`.
- Equation (50) (line 497) extends the `v < 1/2` formula `v / (-1 + v)²` to `v ≤ 1/2`, whereas
  `m` is non-differentiable at `1/2` and the scaled variance converges to `4 - π ≠ 2`.
- Equations (51)--(52) (`\label{vs}`, lines 511, 525, 527) omit the factor
  `1 / 2` in `Δv = γ(s) - 1 / 2` near `s = 0^+` and the resulting factor `4` in `μ(|Δv|)`.
- Equation (60) (line 763) omits `\ln` in `lim_{N → ∞} (ln Z_N(α, β)) / N`.
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators

/-! ### General Thermodynamic Potential and Zero-Density Definitions -/

/-- Finite-size polynomial factorization `A * ∏ i, (1 - u / zeros i)` from a leading prefactor
and a tuple of complex zeros. -/
noncomputable def polyFromZeros {S : ℕ} (A : ℂ) (zeros : Fin S → ℂ) (u : ℂ) : ℂ :=
  A * ∏ i : Fin S, (1 - u / zeros i)

@[simp]
theorem polyFromZeros_apply {S : ℕ} (A : ℂ) (zeros : Fin S → ℂ) (u : ℂ) :
    polyFromZeros A zeros u = A * ∏ i : Fin S, (1 - u / zeros i) := by rfl

/-- Finite-size thermodynamic potential `Complex.log (Z S u) / S` at system size `S`. -/
noncomputable def finiteThermoPotential (Z : ℕ → ℂ → ℂ) (S : ℕ) (u : ℂ) : ℂ :=
  Complex.log (Z S u) / (S : ℂ)

@[simp]
theorem finiteThermoPotential_apply (Z : ℕ → ℂ → ℂ) (S : ℕ) (u : ℂ) :
    finiteThermoPotential Z S u = Complex.log (Z S u) / (S : ℂ) := by rfl

/-- Electrostatic potential `Φ(u) = Re ψ(u)` associated to a complex thermodynamic potential `ψ`. -/
noncomputable def electrostaticPotential (ψ : ℂ → ℂ) (u : ℂ) : ℝ :=
  (ψ u).re

@[simp]
theorem electrostaticPotential_apply (ψ : ℂ → ℂ) (u : ℂ) :
    electrostaticPotential ψ u = (ψ u).re := by rfl

/-- Real-valued line density of zeros along a parameterized critical curve `γ` with unit normal
`n` pointing into the `+` phase: normal limit `δ → 0⁺` of
`Re((ψ₊'(γ(s) + δ n(s)) - ψ₋'(γ(s) - δ n(s))) * n(s)) * ‖γ'(s)‖ / (2π)` (repaired Eq. (7)). -/
noncomputable def lineZeroDensityFromDeriv (ψPlus ψMinus : ℂ → ℂ) (γ n : ℝ → ℂ) (s : ℝ) : ℝ :=
  (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun δ : ℝ ↦
    ((deriv ψPlus (γ s + (δ : ℂ) * n s) -
      deriv ψMinus (γ s - (δ : ℂ) * n s)) * n s).re) *
    ‖deriv γ s‖ / (2 * Real.pi)

@[simp]
theorem lineZeroDensityFromDeriv_apply (ψPlus ψMinus : ℂ → ℂ) (γ n : ℝ → ℂ) (s : ℝ) :
    lineZeroDensityFromDeriv ψPlus ψMinus γ n s =
      (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun δ : ℝ ↦
        ((deriv ψPlus (γ s + (δ : ℂ) * n s) -
          deriv ψMinus (γ s - (δ : ℂ) * n s)) * n s).re) *
        ‖deriv γ s‖ / (2 * Real.pi) := by rfl

/-! ### Random Allocation Model Ensembles -/

/-- Canonical random allocation partition function `Z_{S,N}` for `S` particles in `N` boxes with
single-box weights `w : ℕ → ℂ` (supported on positive occupancy `s ≥ 1`), defined via the exact
recurrence `Z_{S,N+1} = ∑ s ∈ Icc 1 (S - N), w s * Z_{S-s, N}` with boundary `Z_{S,0} = δ_{S,0}`. -/
def canonicalPartition (w : ℕ → ℂ) : ℕ → ℕ → ℂ
  | S, 0 => if S = 0 then 1 else 0
  | S, N + 1 => ∑ s ∈ Finset.Icc 1 (S - N), w s * canonicalPartition w (S - s) N

@[simp]
theorem canonicalPartition_zero_zero (w : ℕ → ℂ) :
    canonicalPartition w 0 0 = 1 := by rfl

@[simp]
theorem canonicalPartition_succ_zero (w : ℕ → ℂ) (S : ℕ) :
    canonicalPartition w (S + 1) 0 = 0 := by rfl

theorem canonicalPartition_succ_boxes (w : ℕ → ℂ) (S N : ℕ) :
    canonicalPartition w S (N + 1) =
      ∑ s ∈ Finset.Icc 1 (S - N), w s * canonicalPartition w (S - s) N := by rfl

/-- The canonical partition function vanishes whenever `S < N`. -/
theorem canonicalPartition_eq_zero_of_lt (w : ℕ → ℂ) {S N : ℕ} (hSN : S < N) :
    canonicalPartition w S N = 0 := by
  cases N with
  | zero => exact absurd hSN (Nat.not_lt_zero S)
  | succ N =>
    rw [canonicalPartition_succ_boxes, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]

/-- Canonical recurrence summing over `s ∈ Icc 1 S` (extra terms with `S - s < N` vanish). -/
theorem canonicalPartition_succ_boxes_Icc (w : ℕ → ℂ) (S N : ℕ) :
    canonicalPartition w S (N + 1) =
      ∑ s ∈ Finset.Icc 1 S, w s * canonicalPartition w (S - s) N := by
  cases N with
  | zero => rw [canonicalPartition_succ_boxes, Nat.sub_zero]
  | succ N =>
    rw [canonicalPartition_succ_boxes]
    by_cases hSN : S ≤ N + 1
    · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]; symm
      exact Finset.sum_eq_zero fun s hs ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
        rw [canonicalPartition_eq_zero_of_lt w (by omega), mul_zero]
    · refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le S (N + 1)))
        fun s hs hnot ↦ ?_
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · omega
      · rw [canonicalPartition_eq_zero_of_lt w (by omega), mul_zero]

/-- Single-box ordinary generating function `f(z) = ∑'_{s ≥ 1} w(s) z^s`. -/
noncomputable def boxGeneratingFun (w : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' s : ℕ, w (s + 1) * z ^ (s + 1)

theorem boxGeneratingFun_def (w : ℕ → ℂ) (z : ℂ) :
    boxGeneratingFun w z = ∑' s : ℕ, w (s + 1) * z ^ (s + 1) := by rfl

/-- Fixed-box `(z, N)`-ensemble partition function `Z̃_N(z) = ∑'_{S ≥ N} Z_{S,N} z^S`. -/
noncomputable def fixedBoxPartition (w : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑' S : ℕ, canonicalPartition w (S + N) N * z ^ (S + N)

theorem fixedBoxPartition_def (w : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    fixedBoxPartition w N z = ∑' S : ℕ, canonicalPartition w (S + N) N * z ^ (S + N) := by rfl

/-- Fixed-particle `(S, u)`-ensemble partition function `Z_S(u) = ∑_{N=1}^S Z_{S,N} u^N` for
`S ≥ 1` (and `0` at `S = 0`). -/
def fixedParticlePartition (w : ℕ → ℂ) (S : ℕ) (u : ℂ) : ℂ :=
  ∑ N ∈ Finset.Icc 1 S, canonicalPartition w S N * u ^ N

theorem fixedParticlePartition_def (w : ℕ → ℂ) (S : ℕ) (u : ℂ) :
    fixedParticlePartition w S u =
      ∑ N ∈ Finset.Icc 1 S, canonicalPartition w S N * u ^ N := by rfl

/-- Grand-canonical `(z, u)`-ensemble partition function
`F(z, u) = 1 + ∑'_{N ≥ 1} ∑'_{S ≥ 1} Z_{S,N} z^S u^N`. -/
noncomputable def grandCanonicalPartition (w : ℕ → ℂ) (z u : ℂ) : ℂ :=
  1 + ∑' N : ℕ, ∑' S : ℕ, canonicalPartition w (S + 1) (N + 1) * z ^ (S + 1) * u ^ (N + 1)

theorem grandCanonicalPartition_def (w : ℕ → ℂ) (z u : ℂ) :
    grandCanonicalPartition w z u =
      1 + ∑' N : ℕ, ∑' S : ℕ,
        canonicalPartition w (S + 1) (N + 1) * z ^ (S + 1) * u ^ (N + 1) := by rfl

/-- Singular composition regimes for `F(u, z) = g(u f(z))` comparing `u * τ_f` to `z_g`. -/
inductive CompositionRegime : Type
  | supercritical
  | subcritical
  | critical
  deriving DecidableEq

/-- Classification of the singular composition regime for `F(u, z) = g(u f(z))`:
`supercritical` if `u * τ_f > z_g`, `subcritical` if `u * τ_f < z_g`, and `critical` if
`u * τ_f = z_g`. -/
noncomputable def classifyCompositionRegime (u τf zg : ℝ) : CompositionRegime :=
  if zg < u * τf then CompositionRegime.supercritical
  else if u * τf < zg then CompositionRegime.subcritical
  else CompositionRegime.critical

theorem classifyCompositionRegime_def (u τf zg : ℝ) :
    classifyCompositionRegime u τf zg =
      if zg < u * τf then CompositionRegime.supercritical
      else if u * τf < zg then CompositionRegime.subcritical
      else CompositionRegime.critical := by rfl

/-- Saddle-point free energy `φ(ρ) = -ρ ln z*(ρ) + ln f(z*(ρ))`. -/
noncomputable def saddlePointFreeEnergy (f : ℂ → ℂ) (zStar ρ : ℂ) : ℂ :=
  -ρ * Complex.log zStar + Complex.log (f zStar)

@[simp]
theorem saddlePointFreeEnergy_apply (f : ℂ → ℂ) (zStar ρ : ℂ) :
    saddlePointFreeEnergy f zStar ρ =
      -ρ * Complex.log zStar + Complex.log (f zStar) := by rfl

/-- Saddle-point equation `z* f'(z*) / f(z*) = ρ` for the canonical ensemble. -/
noncomputable def IsSaddlePoint (f : ℂ → ℂ) (zStar ρ : ℂ) : Prop :=
  zStar * (deriv f zStar / f zStar) = ρ

@[simp]
theorem isSaddlePoint_iff (f : ℂ → ℂ) (zStar ρ : ℂ) :
    IsSaddlePoint f zStar ρ ↔ zStar * (deriv f zStar / f zStar) = ρ := by rfl

/-- Power-law single-box weight `w(s) = s^{-β}` for `s ≥ 1` (and `0` at `s = 0`). -/
noncomputable def powerLawWeight (β : ℝ) (s : ℕ) : ℂ :=
  if s = 0 then 0 else (s : ℂ) ^ (-(β : ℂ))

@[simp]
theorem powerLawWeight_zero (β : ℝ) : powerLawWeight β 0 = 0 := by rfl

@[simp]
theorem powerLawWeight_succ (β : ℝ) (s : ℕ) :
    powerLawWeight β (s + 1) = ((s + 1 : ℕ) : ℂ) ^ (-(β : ℂ)) := by rfl

/-- Critical condensation density `ρ_c = ζ(β - 1) / ζ(β)` for power-law weights with `β > 2`. -/
noncomputable def powerLawCriticalDensity (β : ℝ) : ℂ :=
  riemannZeta ((β : ℂ) - 1) / riemannZeta (β : ℂ)

@[simp]
theorem powerLawCriticalDensity_apply (β : ℝ) :
    powerLawCriticalDensity β = riemannZeta ((β : ℂ) - 1) / riemannZeta (β : ℂ) := by rfl

/-- Critical zero locus `γ(s) = 1 / f(σ e^{i s})` in the complex `u`-plane for convergence radius
`σ > 0`. -/
noncomputable def ramCriticalCurve (f : ℂ → ℂ) (σ : ℝ) (s : ℝ) : ℂ :=
  (f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))))⁻¹

@[simp]
theorem ramCriticalCurve_apply (f : ℂ → ℂ) (σ : ℝ) (s : ℝ) :
    ramCriticalCurve f σ s = (f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))))⁻¹ := by rfl

/-- Piecewise thermodynamic potential `ψ(u)` of the `(S, u)` random allocation ensemble:
`-ln(f⁻¹(1/u))` outside the critical curve (`u ≠ 0`, `‖f⁻¹(1/u)‖ < σ`, and `f(f⁻¹(1/u)) = 1/u`)
and `-ln σ` inside. -/
noncomputable def ramThermoPotential (f fInv : ℂ → ℂ) (σ : ℝ) (u : ℂ) : ℂ :=
  if u ≠ 0 ∧ ‖fInv u⁻¹‖ < σ ∧ f (fInv u⁻¹) = u⁻¹ then
    -Complex.log (fInv u⁻¹)
  else -(Real.log σ : ℂ)

theorem ramThermoPotential_def (f fInv : ℂ → ℂ) (σ : ℝ) (u : ℂ) :
    ramThermoPotential f fInv σ u =
      if u ≠ 0 ∧ ‖fInv u⁻¹‖ < σ ∧ f (fInv u⁻¹) = u⁻¹ then
        -Complex.log (fInv u⁻¹)
      else -(Real.log σ : ℂ) := by rfl

/-! ### Binomial Weights and Adsorbing Dyck Walk Models -/

/-- General binomial weight `w(s) = (-1)^{s+1} (a / σ^s) choose(θ, s)` for `s ≥ 1` (`0` at `0`). -/
noncomputable def binomialWeight (θ a σ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0 else (-1 : ℝ) ^ (s + 1) * (a / σ ^ s) * Ring.choose θ s

@[simp]
theorem binomialWeight_zero (θ a σ : ℝ) : binomialWeight θ a σ 0 = 0 := by rfl

@[simp]
theorem binomialWeight_succ (θ a σ : ℝ) (s : ℕ) :
    binomialWeight θ a σ (s + 1) =
      (-1 : ℝ) ^ (s + 2) * (a / σ ^ (s + 1)) * Ring.choose θ (s + 1) := by rfl

/-- Generating function `f(z) = a (1 - (1 - z / σ)^θ)` for binomial weights. -/
noncomputable def binomialGenFun (θ a σ : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * (1 - (1 - z / (σ : ℂ)) ^ (θ : ℂ))

@[simp]
theorem binomialGenFun_apply (θ a σ : ℝ) (z : ℂ) :
    binomialGenFun θ a σ z = (a : ℂ) * (1 - (1 - z / (σ : ℂ)) ^ (θ : ℂ)) := by rfl

/-- Inverse generating function `f⁻¹(w) = σ (1 - (1 - w / a)^{1/θ})` for binomial weights. -/
noncomputable def binomialGenFunInv (θ a σ : ℝ) (w : ℂ) : ℂ :=
  (σ : ℂ) * (1 - (1 - w / (a : ℂ)) ^ ((1 / θ : ℝ) : ℂ))

@[simp]
theorem binomialGenFunInv_apply (θ a σ : ℝ) (w : ℂ) :
    binomialGenFunInv θ a σ w =
      (σ : ℂ) * (1 - (1 - w / (a : ℂ)) ^ ((1 / θ : ℝ) : ℂ)) := by rfl

/-- Number of elementary Dyck excursions of semilength `s` (`2s` steps): `catalan (s - 1)` for
`s ≥ 1`, and `0` at `s = 0`. -/
def dyckExcursionWeight (s : ℕ) : ℕ :=
  if s = 0 then 0 else catalan (s - 1)

@[simp]
theorem dyckExcursionWeight_zero : dyckExcursionWeight 0 = 0 := by rfl

@[simp]
theorem dyckExcursionWeight_succ (s : ℕ) :
    dyckExcursionWeight (s + 1) = catalan s := by rfl

/-- Elementary Dyck excursion generating function `f_D(z) = (1 - (1 - 4z)^{1/2}) / 2`. -/
noncomputable def dyckExcursionGenFun (z : ℂ) : ℂ :=
  (1 - (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ)) / 2

@[simp]
theorem dyckExcursionGenFun_apply (z : ℂ) :
    dyckExcursionGenFun z = (1 - (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ)) / 2 := by rfl

/-- Inverse of the Dyck excursion generating function `f_D⁻¹(w) = (1 - (1 - 2w)^2) / 4 = w(1-w)`. -/
noncomputable def dyckExcursionGenFunInv (w : ℂ) : ℂ :=
  (1 - (1 - 2 * w) ^ 2) / 4

@[simp]
theorem dyckExcursionGenFunInv_apply (w : ℂ) :
    dyckExcursionGenFunInv w = (1 - (1 - 2 * w) ^ 2) / 4 := by rfl

/-- Generating function `G_D(z, c) = c / (1 - c f_D(z))` of Dyck walks weighted by contact
fugacity `c`. -/
noncomputable def dyckContactGenFun (z c : ℂ) : ℂ :=
  c / (1 - c * dyckExcursionGenFun z)

@[simp]
theorem dyckContactGenFun_apply (z c : ℂ) :
    dyckContactGenFun z c = c / (1 - c * dyckExcursionGenFun z) := by rfl

/-- Generating function `F_D(z, u) = 1 / (1 - u f_D(z))` of Dyck walks weighted by excursion
fugacity `u`. -/
noncomputable def dyckExcursionEnsembleGenFun (z u : ℂ) : ℂ :=
  1 / (1 - u * dyckExcursionGenFun z)

@[simp]
theorem dyckExcursionEnsembleGenFun_apply (z u : ℂ) :
    dyckExcursionEnsembleGenFun z u = 1 / (1 - u * dyckExcursionGenFun z) := by rfl

/-- Critical zero locus `γ(s) = f_D(e^{i s} / 4)` in the complex `v = 1/u` plane for adsorbing
Dyck walks. -/
noncomputable def dyckCriticalCurve (s : ℝ) : ℂ :=
  dyckExcursionGenFun (Complex.exp (Complex.I * (s : ℂ)) / 4)

@[simp]
theorem dyckCriticalCurve_apply (s : ℝ) :
    dyckCriticalCurve s =
      dyckExcursionGenFun (Complex.exp (Complex.I * (s : ℂ)) / 4) := by rfl

/-- Thermodynamic potential `ψ_D(v)` for adsorbing Dyck walks in the `v = 1/u` variable:
`-ln(v(1-v))` inside the conformal critical curve (`Re v < 1/2` and `‖v(1-v)‖ < 1/4`) and
`ln 4` outside. -/
noncomputable def dyckThermoPotential (v : ℂ) : ℂ :=
  if v.re < 1 / 2 ∧ ‖v * (1 - v)‖ < (1 / 4 : ℝ) then
    -Complex.log (v * (1 - v))
  else (Real.log 4 : ℂ)

theorem dyckThermoPotential_def (v : ℂ) :
    dyckThermoPotential v =
      if v.re < 1 / 2 ∧ ‖v * (1 - v)‖ < (1 / 4 : ℝ) then
        -Complex.log (v * (1 - v))
      else (Real.log 4 : ℂ) := by rfl

/-- Thermodynamic inverse excursion length order parameter `m(v)` for real `v > 0`. -/
noncomputable def dyckOrderParam (v : ℝ) : ℝ :=
  if v ≤ 1 / 2 then (1 - 2 * v) / (1 - v) else 0

theorem dyckOrderParam_def (v : ℝ) :
    dyckOrderParam v = if v ≤ 1 / 2 then (1 - 2 * v) / (1 - v) else 0 := by rfl

/-- Thermodynamic fluctuation / susceptibility limit `lim_{S → ∞} Var_S(N)/S` for adsorbing Dyck
walks: equals `-v m'(v) = v / (-1 + v)^2` for `v < 1/2`, `4 - π` at `v = 1/2`, and `0` for `v > 1/2`
(repaired Equation (50)). -/
noncomputable def dyckSusceptibility (v : ℝ) : ℝ :=
  if v < 1 / 2 then v / (-1 + v) ^ 2
  else if v = 1 / 2 then 4 - Real.pi
  else 0

theorem dyckSusceptibility_def (v : ℝ) :
    dyckSusceptibility v =
      if v < 1 / 2 then v / (-1 + v) ^ 2
      else if v = 1 / 2 then 4 - Real.pi
      else 0 := by rfl

/-- Finite-size average number of Dyck excursions `⟨N⟩_{S,v} = (∑ N Z_{S,N} v^{-N}) / Z_S(1/v)`
at semilength `S` and inverse fugacity `v`. -/
noncomputable def dyckMeanExcursions (S : ℕ) (v : ℝ) : ℝ :=
  (∑ N ∈ Finset.Icc 1 S,
    (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N) /
    (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re

theorem dyckMeanExcursions_def (S : ℕ) (v : ℝ) :
    dyckMeanExcursions S v =
      (∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N) /
        (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re := by
  rfl

/-- Finite-size second moment `⟨N^2⟩_{S,v} = (∑ N^2 Z_{S,N} v^{-N}) / Z_S(1/v)` of Dyck
excursions at semilength `S` and inverse fugacity `v`. -/
noncomputable def dyckMeanSqExcursions (S : ℕ) (v : ℝ) : ℝ :=
  (∑ N ∈ Finset.Icc 1 S,
    (N : ℝ) ^ 2 *
      (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N) /
    (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re

theorem dyckMeanSqExcursions_def (S : ℕ) (v : ℝ) :
    dyckMeanSqExcursions S v =
      (∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) ^ 2 *
          (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N) /
        (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re := by
  rfl

/-- Bernoulli bridge excursion count `w̃_D(s) = 2 w_D(s)` allowing excursions in both
half-planes. -/
def bernoulliBridgeWeight (s : ℕ) : ℕ :=
  2 * dyckExcursionWeight s

@[simp]
theorem bernoulliBridgeWeight_zero : bernoulliBridgeWeight 0 = 0 := by rfl

@[simp]
theorem bernoulliBridgeWeight_succ (s : ℕ) :
    bernoulliBridgeWeight (s + 1) = 2 * catalan s := by rfl

/-- Probabilistic Bernoulli bridge return weight `ŵ_D(s) = (-1)^{s+1} choose(1/2, s)` for
`s ≥ 1` (`0` at `0`). -/
noncomputable def probBridgeWeight (s : ℕ) : ℝ :=
  if s = 0 then 0 else (-1 : ℝ) ^ (s + 1) * Ring.choose (1 / 2 : ℝ) s

@[simp]
theorem probBridgeWeight_zero : probBridgeWeight 0 = 0 := by rfl

@[simp]
theorem probBridgeWeight_succ (s : ℕ) :
    probBridgeWeight (s + 1) = (-1 : ℝ) ^ (s + 2) * Ring.choose (1 / 2 : ℝ) (s + 1) := by rfl

/-- Unconstrained Dyck walk (Bernoulli bridge) single-excursion generating function
`f̃_D(z) = 1 - (1 - 4z)^{1/2}`. -/
noncomputable def bernoulliBridgeGenFun (z : ℂ) : ℂ :=
  1 - (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ)

@[simp]
theorem bernoulliBridgeGenFun_apply (z : ℂ) :
    bernoulliBridgeGenFun z = 1 - (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ) := by rfl

/-- Probabilistic Bernoulli bridge excursion generating function `f̂_D(z) = 1 - (1 - z)^{1/2}`. -/
noncomputable def probBridgeGenFun (z : ℂ) : ℂ :=
  1 - (1 - z) ^ ((1 / 2 : ℝ) : ℂ)

@[simp]
theorem probBridgeGenFun_apply (z : ℂ) :
    probBridgeGenFun z = 1 - (1 - z) ^ ((1 / 2 : ℝ) : ℂ) := by rfl

/-- Generating function `F̃_D(z, u) = 1 / (1 - u f̃_D(z))` of Bernoulli bridge walks weighted by
excursion fugacity `u` (Equation (53)). -/
noncomputable def bernoulliBridgeEnsembleGenFun (z u : ℂ) : ℂ :=
  1 / (1 - u * bernoulliBridgeGenFun z)

@[simp]
theorem bernoulliBridgeEnsembleGenFun_apply (z u : ℂ) :
    bernoulliBridgeEnsembleGenFun z u = 1 / (1 - u * bernoulliBridgeGenFun z) := by rfl

/-! ### Open-Boundary TASEP and Phase Diagram Definitions -/

/-- Particle configuration on a one-dimensional open-boundary lattice of `N` sites (`true` =
occupied, `false` = empty). -/
abbrev AsepConfig (N : ℕ) : Type := Fin N → Bool

/-- Continuous-time TASEP Markov transition rate `W(c → c')` on `N` sites with left boundary
insertion rate `α`, right boundary removal rate `β`, and unit rightward bulk hop rate `1`. -/
noncomputable def asepTransitionRate (α β : ℝ) {N : ℕ} (c c' : AsepConfig N) : ℝ :=
  (if h0 : 0 < N then
    if c ⟨0, h0⟩ = false ∧ c' = Function.update c ⟨0, h0⟩ true then α else 0
  else 0) +
  (if hN : 0 < N then
    if c ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = true ∧
       c' = Function.update c ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ false then β else 0
  else 0) +
  ∑ i : Fin N,
    if hi : i.1 + 1 < N then
      if c i = true ∧ c ⟨i.1 + 1, hi⟩ = false ∧
         c' = Function.update (Function.update c i false) ⟨i.1 + 1, hi⟩ true then 1 else 0
    else 0

theorem asepTransitionRate_def (α β : ℝ) {N : ℕ} (c c' : AsepConfig N) :
    asepTransitionRate α β c c' =
      (if h0 : 0 < N then
        if c ⟨0, h0⟩ = false ∧ c' = Function.update c ⟨0, h0⟩ true then α else 0
      else 0) +
      (if hN : 0 < N then
        if c ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = true ∧
           c' = Function.update c ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ false then β else 0
      else 0) +
      ∑ i : Fin N,
        if hi : i.1 + 1 < N then
          if c i = true ∧ c ⟨i.1 + 1, hi⟩ = false ∧
             c' = Function.update (Function.update c i false) ⟨i.1 + 1, hi⟩ true then 1 else 0
        else 0 := by rfl

/-- Stationarity condition `∑_{c' ≠ c} (w(c') W(c' → c) - w(c) W(c → c')) = 0` for non-equilibrium
steady-state weights `w` of the open-boundary TASEP. -/
noncomputable def IsAsepSteadyState (α β : ℝ) {N : ℕ} (w : AsepConfig N → ℝ) : Prop :=
  ∀ c : AsepConfig N,
    ∑ c' ∈ Finset.univ.erase c,
      (w c' * asepTransitionRate α β c' c - w c * asepTransitionRate α β c c') = 0

theorem isAsepSteadyState_iff (α β : ℝ) {N : ℕ} (w : AsepConfig N → ℝ) :
    IsAsepSteadyState α β w ↔
      ∀ c : AsepConfig N,
        ∑ c' ∈ Finset.univ.erase c,
          (w c' * asepTransitionRate α β c' c - w c * asepTransitionRate α β c c') = 0 := by
  rfl

/-- Steady-state normalization `Z = ∑_c w(c)` for open-boundary TASEP weights `w`. -/
def asepNormalizationSum {N : ℕ} (w : AsepConfig N → ℝ) : ℝ :=
  ∑ c : AsepConfig N, w c

@[simp]
theorem asepNormalizationSum_apply {N : ℕ} (w : AsepConfig N → ℝ) :
    asepNormalizationSum w = ∑ c : AsepConfig N, w c := by rfl

/-- Ballot triangle coefficient `p (2N - 1 - p)! / (N! (N - p)!)` in the exact DEHP TASEP
normalization formula. -/
def ballotTriangle (N p : ℕ) : ℕ :=
  p * Nat.factorial (2 * N - 1 - p) / (Nat.factorial N * Nat.factorial (N - p))

theorem ballotTriangle_def (N p : ℕ) :
    ballotTriangle N p =
      p * Nat.factorial (2 * N - 1 - p) / (Nat.factorial N * Nat.factorial (N - p)) := by rfl

/-- Exact DEHP steady-state normalization `Z_N(α, β)` for `N` sites, written using the complete
homogeneous symmetric sum `∑_{k=0}^p α^{-k} β^{-(p-k)}` so it is valid for all `α, β` including
the diagonal `α = β`. -/
noncomputable def asepNormPoly (N : ℕ) (α β : ℂ) : ℂ :=
  ∑ p ∈ Finset.Icc 1 N,
    (ballotTriangle N p : ℂ) * ∑ k ∈ Finset.range (p + 1), α⁻¹ ^ k * β⁻¹ ^ (p - k)

theorem asepNormPoly_def (N : ℕ) (α β : ℂ) :
    asepNormPoly N α β =
      ∑ p ∈ Finset.Icc 1 N,
        (ballotTriangle N p : ℂ) * ∑ k ∈ Finset.range (p + 1), α⁻¹ ^ k * β⁻¹ ^ (p - k) := by rfl

/-- Grand-canonical ASEP normalization `𝒵(z, α, β) = F_D(z, 1/α) F_D(z, 1/β)`. -/
noncomputable def asepGrandCanonicalNorm (z α β : ℂ) : ℂ :=
  dyckExcursionEnsembleGenFun z α⁻¹ * dyckExcursionEnsembleGenFun z β⁻¹

@[simp]
theorem asepGrandCanonicalNorm_apply (z α β : ℂ) :
    asepGrandCanonicalNorm z α β =
      dyckExcursionEnsembleGenFun z α⁻¹ * dyckExcursionEnsembleGenFun z β⁻¹ := by rfl

/-- Exact analyticity radius `r(α)` in the fugacity variable `z` for `F_D(z, 1/α)`: equals
`‖α * (1 - α)‖` when `α.re < 1/2` and `‖α * (1 - α)‖ < 1/4`, and `1/4` otherwise. Strictly
positive for all `α ≠ 0`. -/
noncomputable def asepConvRadius (α : ℂ) : ℝ :=
  if α.re < 1 / 2 ∧ ‖α * (1 - α)‖ < 1 / 4 then ‖α * (1 - α)‖ else 1 / 4

theorem asepConvRadius_def (α : ℂ) :
    asepConvRadius α =
      if α.re < 1 / 2 ∧ ‖α * (1 - α)‖ < 1 / 4 then ‖α * (1 - α)‖ else 1 / 4 := by rfl

/-- Positivity of `asepConvRadius α` for any nonzero complex `α`. -/
theorem asepConvRadius_pos {α : ℂ} (hα : α ≠ 0) : 0 < asepConvRadius α := by
  rw [asepConvRadius_def]
  split_ifs with h
  · have h1 : 1 - α ≠ 0 := fun h0 ↦ by
      have hα1 : α = 1 := by linear_combination -h0
      have hre := h.1
      rw [hα1, Complex.one_re] at hre
      norm_num at hre
    exact norm_pos_iff.mpr (mul_ne_zero hα h1)
  · norm_num

/-- `asepConvRadius α ≤ 1 / 4` for all `α : ℂ`. -/
theorem asepConvRadius_le_quarter (α : ℂ) : asepConvRadius α ≤ 1 / 4 := by
  rw [asepConvRadius_def]
  split_ifs with h
  · exact h.2.le
  · exact le_rfl

/-- Critical transition point `α_{cr}(β)` for real `β > 0`: `1 / 2` for `β ≥ 1 / 2` and `β` for
`β < 1 / 2`. -/
noncomputable def asepCriticalAlpha (β : ℝ) : ℝ :=
  if 1 / 2 ≤ β then 1 / 2 else β

theorem asepCriticalAlpha_def (β : ℝ) :
    asepCriticalAlpha β = if 1 / 2 ≤ β then 1 / 2 else β := by rfl

/-- First-order critical zero locus `γ_I(s) = f_D(β(1 - β) e^{i s})` in the complex `α`-plane
for fixed `0 < β < 1 / 2`. -/
noncomputable def asepFirstOrderCurve (β : ℝ) (s : ℝ) : ℂ :=
  dyckExcursionGenFun (((β * (1 - β) : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ)))

@[simp]
theorem asepFirstOrderCurve_apply (β : ℝ) (s : ℝ) :
    asepFirstOrderCurve β s =
      dyckExcursionGenFun (((β * (1 - β) : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ))) := by
  rfl

/-- The three steady-state phases (and phase boundaries) of the open-boundary TASEP in the
`(α, β)` plane. -/
inductive AsepPhase : Type
  | lowDensity
  | highDensity
  | maximalCurrent
  | boundary
  deriving DecidableEq

/-- Phase classification of `(α, β) ∈ (0, ∞)^2` in the TASEP phase diagram. -/
noncomputable def classifyAsepPhase (α β : ℝ) : AsepPhase :=
  if α < β ∧ α < 1 / 2 then AsepPhase.lowDensity
  else if β < α ∧ β < 1 / 2 then AsepPhase.highDensity
  else if 1 / 2 < α ∧ 1 / 2 < β then AsepPhase.maximalCurrent
  else AsepPhase.boundary

theorem classifyAsepPhase_def (α β : ℝ) :
    classifyAsepPhase α β =
      if α < β ∧ α < 1 / 2 then AsepPhase.lowDensity
      else if β < α ∧ β < 1 / 2 then AsepPhase.highDensity
      else if 1 / 2 < α ∧ 1 / 2 < β then AsepPhase.maximalCurrent
      else AsepPhase.boundary := by rfl

/-- Thermodynamic free energy `F(α, β) = lim_{N → ∞} (ln Z_N(α, β)) / N` across the three TASEP
phases (`-ln(α(1 - α))` in region 1, `-ln(β(1 - β))` in region 2, `-ln(1/4)` in region 3). -/
noncomputable def asepFreeEnergy (α β : ℝ) : ℝ :=
  if α ≤ β ∧ α ≤ 1 / 2 then -Real.log (α * (1 - α))
  else if β ≤ α ∧ β ≤ 1 / 2 then -Real.log (β * (1 - β))
  else -Real.log (1 / 4)

theorem asepFreeEnergy_def (α β : ℝ) :
    asepFreeEnergy α β =
      if α ≤ β ∧ α ≤ 1 / 2 then -Real.log (α * (1 - α))
      else if β ≤ α ∧ β ≤ 1 / 2 then -Real.log (β * (1 - β))
      else -Real.log (1 / 4) := by rfl

end Papers.arxiv_2501_14953
