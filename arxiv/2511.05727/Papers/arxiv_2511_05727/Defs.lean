module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirone Mallick, Gabriel Téllez, Frédéric
   van Wijland, "Weakly universal dynamical correlations between eigenvalues of large random
   matrices", arXiv:2511.05727 (v1), https://arxiv.org/abs/2511.05727. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.RingTheory.Polynomial.Basic
public import PaperLib.Analysis.Complex.MeasureCauchyTransform.Basic
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Probability.Distributions.Semicircle.LocationScale

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-!
# Definitions for Dynamical Resolvent Correlations (`arXiv:2511.05727v1`)

Canonical definitions, parameters, and basic API lemmas for the formalization of:
Kirone Mallick, Gabriel Téllez, and Frédéric van Wijland,
*Weakly universal dynamical correlations between eigenvalues of large random matrices*,
`arXiv:2511.05727v1` (`cond-mat.stat-mech`, `math-ph`, `math.MP`, 2025).

## Main declarations

* `Papers.«arxiv-2511.05727».stieltjesTransform`: Stieltjes transform `∫ λ, (z - λ)⁻¹ ∂μ`,
  bridged directly to `-MeasureTheory.resolventTransform μ z` and
  `ProbabilityTheory.cauchyTransform`.
* `Papers.«arxiv-2511.05727».empiricalMeasure` and
  `Papers.«arxiv-2511.05727».empiricalResolvent`: normalized empirical eigenvalue measure
  `N⁻¹ ∑ i, dirac (x i)` and its Stieltjes transform.
* `Papers.«arxiv-2511.05727».potentialCounterterm`: polynomial counterterm `P(z)` canceling
  the nonnegative powers of `V'(z) G(z)` via measure moments.
* `Papers.«arxiv-2511.05727».cutSqrt`: physical-sheet branch of `√(z^2 - a^2)` holomorphic off
  `[-a, a]` and asymptotic to `z` at infinity, parameterized via `Complex.joukowsky` / hyperbolic
  angle `a * cosh χ`.
* `Papers.«arxiv-2511.05727».oneCutEquilibriumDensity`,
  `Papers.«arxiv-2511.05727».oneCutEquilibriumResolvent`, and
  `Papers.«arxiv-2511.05727».IsOneCutEquilibrium`: one-cut equilibrium data `(Q, a, P_W)`
  satisfying the algebraic resolvent equation `-V'(z) G_W(z) + G_W(z)^2 / 2 + P_W(z) = 0`.
* `Papers.«arxiv-2511.05727».brezinZeeKernel`, `Papers.«arxiv-2511.05727».eqResolventCorr`,
  and `Papers.«arxiv-2511.05727».claimedDynResolventCorr`: static Brézin–Zee / Beenakker
  density correlation `C_eq`, equilibrium resolvent correlation `Γ_eq`, and the paper's
  claimed characteristic formula `Γ(z, z'; t)`.
* `Papers.«arxiv-2511.05727».harmonicEdge`, `Papers.«arxiv-2511.05727».quarticEdge`,
  `Papers.«arxiv-2511.05727».sexticEdge`, `Papers.«arxiv-2511.05727».octicEdge`: canonical
  edge parameters for `V(λ) = λ^{2m}/(2m)`.

## Source correspondence

* `mainNPB.tex` (v1, compiled lines 1–784):
  Eqs. `eq:brezinzee`, `eq:correl-resolv-eqint`, `eq:kgf`, `eq:energy`, `eq:distrib`,
  `eq:wignerQ`, `eq:defDBM`, `eq:DK`, `eq:PerronStieltjes`, `eq:bruitjoli`, `eq:DKG`,
  `eq:DKG2`, `eq:solresol`, `eq:solresol2`, `eq:forRgeneral`, `eq:forGamma`, `eq:charact`,
  `eq:deffauxangles`, `eq:caractxi`, `eq:solcharactquad`, `eq:correl-resolv-eq`.
-/

public section

namespace Papers.arxiv_2511_05727

open Complex MeasureTheory PaperLib ProbabilityTheory Polynomial
open scoped Topology BigOperators Real ENNReal

/-! ### Stieltjes transform and empirical eigenvalue measures -/

/-- Stieltjes transform `G_μ(z) = ∫ λ, (z - λ)⁻¹ ∂μ`, matching `eq:DKG` / `mainNPB.tex:276`
and coinciding with `ProbabilityTheory.cauchyTransform μ z`. -/
noncomputable def stieltjesTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ProbabilityTheory.cauchyTransform μ z

theorem stieltjesTransform_def (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ z = ProbabilityTheory.cauchyTransform μ z :=
  (rfl)

@[simp]
theorem stieltjesTransform_apply (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ z = ∫ x : ℝ, (z - (x : ℂ))⁻¹ ∂μ := by
  rw [stieltjesTransform_def, ProbabilityTheory.cauchyTransform_eq_integral]

theorem stieltjesTransform_eq_neg_resolventTransform (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ z = -MeasureTheory.resolventTransform μ z := by
  rw [stieltjesTransform_def, ProbabilityTheory.cauchyTransform_def]

/-- Empirical eigenvalue probability measure `N⁻¹ ∑ i, δ_{λ_i}` for `N` eigenvalues
(`eq:defempirical`, `mainNPB.tex:206, 249`). -/
noncomputable def empiricalMeasure {N : ℕ} (lam : Fin N → ℝ) : Measure ℝ :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (lam i)

theorem empiricalMeasure_def {N : ℕ} (lam : Fin N → ℝ) :
    empiricalMeasure lam = ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (lam i) :=
  (rfl)

/-- Empirical resolvent `Ĝ(z) = N⁻¹ ∑ i, (z - λ_i)⁻¹` (`mainNPB.tex:276`). -/
noncomputable def empiricalResolvent {N : ℕ} (lam : Fin N → ℝ) (z : ℂ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ i : Fin N, (z - (lam i : ℂ))⁻¹

theorem empiricalResolvent_def {N : ℕ} (lam : Fin N → ℝ) (z : ℂ) :
    empiricalResolvent lam z = ((N : ℂ)⁻¹) * ∑ i : Fin N, (z - (lam i : ℂ))⁻¹ :=
  (rfl)

theorem empiricalResolvent_eq_stieltjesTransform {N : ℕ}
    (lam : Fin N → ℝ) (z : ℂ) :
    stieltjesTransform (empiricalMeasure lam) z = empiricalResolvent lam z := by
  rw [stieltjesTransform_apply, empiricalMeasure_def, empiricalResolvent_def]
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) (Measure.dirac (lam i)) := fun _ _ ↦
    MeasureTheory.integrable_dirac (by simp)
  rw [MeasureTheory.integral_finsetSum_measure hfin]
  simp only [MeasureTheory.integral_dirac]

/-- `k`-th moment `m_k = ∫ λ^k ∂μ` (`mainNPB.tex:302`). -/
noncomputable def moment (μ : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k ∂μ

theorem moment_def (μ : Measure ℝ) (k : ℕ) :
    moment μ k = ∫ x : ℝ, x ^ k ∂μ :=
  (rfl)

/-- Moment-weighted resolvent `γ_k(z) = ∫ λ^k / (z - λ) ∂μ` (`mainNPB.tex:302`). -/
noncomputable def weightedResolvent (μ : Measure ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) ^ k) * (z - (x : ℂ))⁻¹ ∂μ

theorem weightedResolvent_def (μ : Measure ℝ) (k : ℕ) (z : ℂ) :
    weightedResolvent μ k z = ∫ x : ℝ, ((x : ℂ) ^ k) * (z - (x : ℂ))⁻¹ ∂μ :=
  (rfl)

/-- Polynomial counterterm `P(z)` associated to a derivative polynomial `Vp = V'` and a measure
`μ` (`mainNPB.tex:316`), defined explicitly from the moments of `μ`:
`P(z) = ∑ k, c_k ∑ j < k, m_j z^{k - 1 - j}`. -/
noncomputable def potentialCounterterm (Vp : ℝ[X]) (μ : Measure ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (Vp.natDegree + 1),
    Polynomial.C (Vp.coeff k) *
      ∑ j ∈ Finset.range k, Polynomial.C (moment μ j) * Polynomial.X ^ (k - 1 - j)

theorem potentialCounterterm_def (Vp : ℝ[X]) (μ : Measure ℝ) :
    potentialCounterterm Vp μ =
      ∑ k ∈ Finset.range (Vp.natDegree + 1),
        Polynomial.C (Vp.coeff k) *
          ∑ j ∈ Finset.range k, Polynomial.C (moment μ j) * Polynomial.X ^ (k - 1 - j) :=
  (rfl)

/-- Fluctuation moment polynomial `δP(z)` for monomial derivative `V'(z) = z^{n-1}`
(`mainNPB.tex:383`): `δP(z) = ∑ k ∈ Icc 1 (n - 2), δm_k z^{n - 2 - k}` where `δm_0 = 0`. -/
noncomputable def fluctuationCounterterm (n : ℕ) (δm : ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.Icc 1 (n - 2), Polynomial.C (δm k) * Polynomial.X ^ (n - 2 - k)

theorem fluctuationCounterterm_def (n : ℕ) (δm : ℕ → ℂ) :
    fluctuationCounterterm n δm =
      ∑ k ∈ Finset.Icc 1 (n - 2), Polynomial.C (δm k) * Polynomial.X ^ (n - 2 - k) :=
  (rfl)

/-! ### Log-gas energy, Boltzmann weight, and Dyson Brownian motion -/

/-- Confining potential + pairwise logarithmic repulsion energy on `N` eigenvalues
(`eq:energy`, `mainNPB.tex:202, 210`). Notice the minus sign on the logarithmic term
matching `exp(-β N ∑ V(λ_i) + (β/2) ∑_{i≠j} ln|λ_i - λ_j|)` and `j_det`. -/
noncomputable def discreteLogGasEnergy (V : ℝ → ℝ) {N : ℕ} (lam : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, V (lam i) -
    (2 * (N : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Real.log |lam i - lam j|

theorem discreteLogGasEnergy_def (V : ℝ → ℝ) {N : ℕ} (lam : Fin N → ℝ) :
    discreteLogGasEnergy V lam =
      (N : ℝ)⁻¹ * ∑ i : Fin N, V (lam i) -
        (2 * (N : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Real.log |lam i - lam j| :=
  (rfl)

/-- Continuum Coulomb energy `E[μ] = ∫ V μ - (1/2) ∬ ln|λ - λ'| dμ dμ`
(repaired sign relative to `eq:energy`, `mainNPB.tex:210`). -/
noncomputable def continuumCoulombEnergy (V : ℝ → ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ x : ℝ, V x ∂μ - (2 : ℝ)⁻¹ * ∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| ∂μ ∂μ

theorem continuumCoulombEnergy_def (V : ℝ → ℝ) (μ : Measure ℝ) :
    continuumCoulombEnergy V μ =
      ∫ x : ℝ, V x ∂μ - (2 : ℝ)⁻¹ * ∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| ∂μ ∂μ :=
  (rfl)

/-- Dyson Brownian motion drift for potential `V` on `N` eigenvalues (`eq:defDBM`,
`mainNPB.tex:243`): `F_i(λ) = -V'(λ_i) + N⁻¹ ∑_{j ≠ i} (λ_i - λ_j)⁻¹`.
For harmonic `V(x) = γ x^2 / 2`, this coincides with `ProbabilityTheory.dysonDrift (2/N) (2*γ)`. -/
noncomputable def dbmDrift (Vp : ℝ → ℝ) {N : ℕ} (lam : Fin N → ℝ) (i : Fin N) : ℝ :=
  -Vp (lam i) + (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹

theorem dbmDrift_def (Vp : ℝ → ℝ) {N : ℕ} (lam : Fin N → ℝ) (i : Fin N) :
    dbmDrift Vp lam i =
      -Vp (lam i) + (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹ :=
  (rfl)

@[simp]
theorem dbmDrift_harmonic {N : ℕ} (hN : 0 < N) (lam : Fin N → ℝ) (i : Fin N) :
    dbmDrift id lam i = ProbabilityTheory.dysonDrift (2 / (N : ℝ)) 2 lam i := by
  rw [dbmDrift_def, ProbabilityTheory.dysonDrift_apply]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [id_eq]
  ring

/-! ### Physical-sheet square root, Joukowsky map, and one-cut equilibrium -/

/-- Real cut square root `√(a^2 - λ^2)` on `[-a, a]`. -/
noncomputable def realCutSqrt (a lam : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 - lam ^ 2)

@[simp]
theorem realCutSqrt_def (a lam : ℝ) : realCutSqrt a lam = Real.sqrt (a ^ 2 - lam ^ 2) :=
  (rfl)

/-- Physical-sheet branch of `√(z^2 - a^2)` holomorphic on `ℂ \ [-a, a]` and asymptotic to `z`
as `‖z‖ → ∞` (for `a > 0`), defined via `z = a * joukowsky u` (`|u| > 1`).
Specifically, we choose the canonical Joukowsky outer inverse `joukowskyOuter (z / a)`:
when `‖z / a + √((z/a)^2 - 1)‖ ≥ ‖z / a - √((z/a)^2 - 1)‖`, we take `+`, else `-`. -/
noncomputable def joukowskyOuter (w : ℂ) : ℂ :=
  let s := Complex.sqrt (w ^ 2 - 1)
  if ‖w - s‖ ≤ ‖w + s‖ then w + s else w - s

theorem joukowskyOuter_def (w : ℂ) :
    joukowskyOuter w =
      let s := Complex.sqrt (w ^ 2 - 1)
      if ‖w - s‖ ≤ ‖w + s‖ then w + s else w - s :=
  (rfl)

/-- The outer Joukowsky branch `joukowskyOuter w` is nonzero everywhere. -/
theorem joukowskyOuter_ne_zero (w : ℂ) : joukowskyOuter w ≠ 0 := by
  rw [joukowskyOuter_def]
  dsimp only
  set s := Complex.sqrt (w ^ 2 - 1)
  have hprod : (w + s) * (w - s) = 1 := by
    have hs : s ^ 2 = w ^ 2 - 1 := Complex.sq_sqrt (w ^ 2 - 1)
    linear_combination -hs
  split_ifs with h
  · exact left_ne_zero_of_mul_eq_one hprod
  · exact right_ne_zero_of_mul_eq_one hprod

/-- The outer Joukowsky branch satisfies `Complex.joukowsky (joukowskyOuter w) = w`. -/
@[simp]
theorem joukowsky_joukowskyOuter (w : ℂ) :
    Complex.joukowsky (joukowskyOuter w) = w := by
  have hne : joukowskyOuter w ≠ 0 := joukowskyOuter_ne_zero w
  rw [Complex.joukowsky_def]
  rw [joukowskyOuter_def] at hne ⊢
  dsimp only at hne ⊢
  set s := Complex.sqrt (w ^ 2 - 1)
  have hprod : (w + s) * (w - s) = 1 := by
    have hs : s ^ 2 = w ^ 2 - 1 := Complex.sq_sqrt (w ^ 2 - 1)
    linear_combination -hs
  split_ifs with h
  · have hinv : (w + s)⁻¹ = w - s := inv_eq_of_mul_eq_one_right hprod
    rw [hinv]; ring
  · have hinv : (w - s)⁻¹ = w + s := inv_eq_of_mul_eq_one_left hprod
    rw [hinv]; ring

/-- The outer Joukowsky branch lies on or outside the unit circle: `1 ≤ ‖joukowskyOuter w‖`. -/
theorem one_le_norm_joukowskyOuter (w : ℂ) : 1 ≤ ‖joukowskyOuter w‖ := by
  rw [joukowskyOuter_def]
  dsimp only
  set s := Complex.sqrt (w ^ 2 - 1)
  have hprod : ‖w + s‖ * ‖w - s‖ = 1 := by
    rw [← norm_mul]
    have hp : (w + s) * (w - s) = 1 := by
      have hs : s ^ 2 = w ^ 2 - 1 := Complex.sq_sqrt (w ^ 2 - 1)
      linear_combination -hs
    rw [hp, norm_one]
  split_ifs with h
  · by_contra! hlt
    have hlt2 : ‖w - s‖ < 1 := h.trans_lt hlt
    have hpos1 : 0 ≤ ‖w + s‖ := norm_nonneg _
    have hpos2 : 0 ≤ ‖w - s‖ := norm_nonneg _
    nlinarith
  · push Not at h
    by_contra! hlt
    have hlt2 : ‖w + s‖ < 1 := h.le.trans_lt hlt
    have hpos1 : 0 ≤ ‖w + s‖ := norm_nonneg _
    have hpos2 : 0 ≤ ‖w - s‖ := norm_nonneg _
    nlinarith

/-- Whenever `1 < ‖u‖`, `joukowskyOuter (Complex.joukowsky u) = u`. -/
theorem joukowskyOuter_joukowsky {u : ℂ} (hu : 1 < ‖u‖) :
    joukowskyOuter (Complex.joukowsky u) = u := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hu)
  have hjne : joukowskyOuter (Complex.joukowsky u) ≠ 0 :=
    joukowskyOuter_ne_zero (Complex.joukowsky u)
  have hjeq : Complex.joukowsky (joukowskyOuter (Complex.joukowsky u)) = Complex.joukowsky u :=
    joukowsky_joukowskyOuter (Complex.joukowsky u)
  rcases (Complex.joukowsky_eq_joukowsky_iff hjne hu0).mp hjeq with h | hmul
  · exact h
  · have hnorm : ‖joukowskyOuter (Complex.joukowsky u)‖ * ‖u‖ = 1 := by
      rw [← norm_mul, hmul, norm_one]
    have h1 : 1 ≤ ‖joukowskyOuter (Complex.joukowsky u)‖ :=
      one_le_norm_joukowskyOuter (Complex.joukowsky u)
    nlinarith

/-- Physical-sheet square root `√(z^2 - a^2)` cut along `[-a, a]`, defined via
`a * (joukowskyOuter (z / a) - (joukowskyOuter (z / a))⁻¹) / 2`, which satisfies
`cutSqrt a z ^ 2 = z ^ 2 - a ^ 2` everywhere and `cutSqrt a (a * cosh χ) = a * sinh χ`
for `0 < χ.re`. -/
noncomputable def cutSqrt (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * (joukowskyOuter (z / (a : ℂ)) - (joukowskyOuter (z / (a : ℂ)))⁻¹) / 2

theorem cutSqrt_def (a : ℝ) (z : ℂ) :
    cutSqrt a z =
      (a : ℂ) * (joukowskyOuter (z / (a : ℂ)) - (joukowskyOuter (z / (a : ℂ)))⁻¹) / 2 :=
  (rfl)

/-- Algebraic identity `(cutSqrt a z) ^ 2 = z ^ 2 - a ^ 2` for `a ≠ 0`. -/
@[simp]
theorem cutSqrt_sq {a : ℝ} (ha : a ≠ 0) (z : ℂ) :
    cutSqrt a z ^ 2 = z ^ 2 - (a : ℂ) ^ 2 := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  set u := joukowskyOuter (z / (a : ℂ))
  have hu : u ≠ 0 := joukowskyOuter_ne_zero _
  have hj : (u + u⁻¹) / 2 = z / (a : ℂ) := by
    rw [← Complex.joukowsky_def]
    exact joukowsky_joukowskyOuter _
  have hz : z = (a : ℂ) * ((u + u⁻¹) / 2) := by
    rw [hj, mul_div_cancel₀ _ haC]
  have hcut : cutSqrt a z = (a : ℂ) * (u - u⁻¹) / 2 := by
    rw [cutSqrt_def]
  rw [hcut, hz]
  have hu_inv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have hdiff : (u - u⁻¹) ^ 2 - (u + u⁻¹) ^ 2 = -4 := by
    linear_combination -4 * hu_inv
  calc
    ((a : ℂ) * (u - u⁻¹) / 2) ^ 2
      = (a : ℂ) ^ 2 * ((u - u⁻¹) ^ 2 / 4) := by ring
    _ = (a : ℂ) ^ 2 * (((u + u⁻¹) ^ 2 - 4) / 4) := by
        rw [show (u - u⁻¹) ^ 2 = (u + u⁻¹) ^ 2 - 4 by linear_combination hdiff]
    _ = ((a : ℂ) * ((u + u⁻¹) / 2)) ^ 2 - (a : ℂ) ^ 2 := by ring

/-- Outside the segment `[-a, a]`, `joukowskyOuter (z / a)` has norm strictly exceeding `1`. -/
theorem one_lt_norm_joukowskyOuter_of_notMem_Icc {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    1 < ‖joukowskyOuter (z / (a : ℂ))‖ := by
  have h1 := one_le_norm_joukowskyOuter (z / (a : ℂ))
  rcases h1.eq_or_lt with heq | hlt
  · exfalso
    apply hz
    have hmem : joukowskyOuter (z / (a : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 :=
      Metric.mem_sphere.mpr (by simpa using heq.symm)
    have him := Complex.image_joukowsky_sphere_one ▸
      Set.mem_image_of_mem Complex.joukowsky hmem
    rw [joukowsky_joukowskyOuter] at him
    rcases him with ⟨t, ⟨ht1, ht2⟩, htz⟩
    refine ⟨a * t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hzeq : z = (a : ℂ) * (t : ℂ) := by
      have := congrArg ((a : ℂ) * ·) htz
      simpa [mul_div_cancel₀ _ haC] using this.symm
    simpa [Complex.ofReal_mul] using hzeq.symm
  · exact hlt

/-- Away from `[-a, a]`, `cutSqrt a z ≠ 0`. -/
theorem cutSqrt_ne_zero_of_notMem_Icc {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    cutSqrt a z ≠ 0 := by
  intro h0
  have hsq := cutSqrt_sq ha.ne' z
  rw [h0, zero_pow two_ne_zero, eq_comm, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at hsq
  apply hz
  rcases hsq with rfl | rfl
  · exact ⟨a, ⟨by linarith, le_rfl⟩, rfl⟩
  · exact ⟨-a, ⟨le_rfl, by linarith⟩, by simp⟩

/-- Hyperbolic uniformization `cutSqrt a (a * cosh χ) = a * sinh χ` when `a ≠ 0` and
`0 < χ.re`. -/
theorem cutSqrt_cosh {a : ℝ} (ha : a ≠ 0) {χ : ℂ} (hχ : 0 < χ.re) :
    cutSqrt a ((a : ℂ) * Complex.cosh χ) = (a : ℂ) * Complex.sinh χ := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hnorm : 1 < ‖Complex.exp χ‖ := by
    rw [Complex.norm_exp]
    exact Real.one_lt_exp_iff.mpr hχ
  have hcosh : Complex.cosh χ = Complex.joukowsky (Complex.exp χ) := by
    rw [Complex.joukowsky_def, ← Complex.exp_neg, ← Complex.two_cosh]
    ring
  have harg : ((a : ℂ) * Complex.cosh χ) / (a : ℂ) = Complex.joukowsky (Complex.exp χ) := by
    rw [mul_div_cancel_left₀ _ haC, hcosh]
  rw [cutSqrt_def, harg, joukowskyOuter_joukowsky hnorm, ← Complex.exp_neg, ← Complex.two_sinh]
  ring

/-- Oddness `cutSqrt a (-z) = -cutSqrt a z` away from `[-a, a]`. -/
theorem cutSqrt_neg_of_one_lt {a : ℝ} {z : ℂ}
    (hz : 1 < ‖joukowskyOuter (z / (a : ℂ))‖) :
    cutSqrt a (-z) = -cutSqrt a z := by
  set u := joukowskyOuter (z / (a : ℂ))
  have hnu : 1 < ‖-u‖ := by simpa using hz
  have hj : (-z) / (a : ℂ) = Complex.joukowsky (-u) := by
    rw [Complex.joukowsky_neg, joukowsky_joukowskyOuter, neg_div]
  rw [cutSqrt_def, hj, joukowskyOuter_joukowsky hnu, cutSqrt_def]
  rw [inv_neg]
  ring

/-- Explicit formula `cutSqrt a z = Real.sqrt (x^2 - a^2)` for real `z = x > a > 0`. -/
theorem cutSqrt_ofReal_gt {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    cutSqrt a (x : ℂ) = (Real.sqrt (x ^ 2 - a ^ 2) : ℂ) := by
  have h1 : 1 < x / a := (one_lt_div ha).mpr hx
  let t : ℝ := x / a + Real.sqrt ((x / a) ^ 2 - 1)
  have ht1 : 1 < t := by
    have hs : 0 ≤ Real.sqrt ((x / a) ^ 2 - 1) := Real.sqrt_nonneg _
    dsimp [t]; linarith
  have htsq : Real.sqrt ((x / a) ^ 2 - 1) ^ 2 = (x / a) ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  have htinv : t⁻¹ = x / a - Real.sqrt ((x / a) ^ 2 - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [t]; linear_combination -htsq
  have hjt : Complex.joukowsky (t : ℂ) = (x : ℂ) / (a : ℂ) := by
    rw [Complex.joukowsky_def, ← Complex.ofReal_inv, htinv]
    push_cast [t]
    ring
  have hnorm : 1 < ‖(t : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ht1
  have hu : joukowskyOuter ((x : ℂ) / (a : ℂ)) = (t : ℂ) := by
    rw [← hjt, joukowskyOuter_joukowsky hnorm]
  rw [cutSqrt_def, hu, ← Complex.ofReal_inv, htinv]
  have hmul : a * Real.sqrt ((x / a) ^ 2 - 1) = Real.sqrt (x ^ 2 - a ^ 2) := by
    have hsq : Real.sqrt (a ^ 2) = a := Real.sqrt_sq ha.le
    rw [← hsq, ← Real.sqrt_mul (sq_nonneg a)]
    congr 1
    rw [hsq]
    field_simp [ha.ne']
  rw [← hmul]
  push_cast [t]
  ring

/-- One-cut equilibrium eigenvalue density `(1/π) Q(λ) √(a^2 - λ^2)` supported on `[-a, a]`
(`eq:wignerQ`, `mainNPB.tex:218`, with the `1/π` normalization factor restoring unit total mass
and consistency with `eq:PerronStieltjes` and `eq:solresol2`). -/
noncomputable def oneCutEquilibriumDensity (Q : ℝ[X]) (a lam : ℝ) : ℝ :=
  if |lam| ≤ a then (Real.pi)⁻¹ * Q.eval lam * Real.sqrt (a ^ 2 - lam ^ 2) else 0

theorem oneCutEquilibriumDensity_def (Q : ℝ[X]) (a lam : ℝ) :
    oneCutEquilibriumDensity Q a lam =
      if |lam| ≤ a then (Real.pi)⁻¹ * Q.eval lam * Real.sqrt (a ^ 2 - lam ^ 2) else 0 :=
  (rfl)

/-- One-cut equilibrium resolvent `G_W(z) = V'(z) - Q(z) √(z^2 - a^2)` (`eq:solresol2`,
`mainNPB.tex:356`). -/
noncomputable def oneCutEquilibriumResolvent (Vp Q : ℝ[X]) (a : ℝ) (z : ℂ) : ℂ :=
  (Vp.map (algebraMap ℝ ℂ)).eval z - (Q.map (algebraMap ℝ ℂ)).eval z * cutSqrt a z

theorem oneCutEquilibriumResolvent_def (Vp Q : ℝ[X]) (a : ℝ) (z : ℂ) :
    oneCutEquilibriumResolvent Vp Q a z =
      (Vp.map (algebraMap ℝ ℂ)).eval z - (Q.map (algebraMap ℝ ℂ)).eval z * cutSqrt a z :=
  (rfl)

/-- Algebraic one-cut equilibrium condition (`eq:solresol`, `eq:solresol2`,
`mainNPB.tex:348-358`): `0 < a`, `V'(z)^2 - 2 P_W(z) = Q(z)^2 (z^2 - a^2)`, and unit mass
`∫_{-a}^a (1/π) Q(λ) √(a^2-λ^2) dλ = 1` with `0 < Q.leadingCoeff`. -/
structure IsOneCutEquilibrium (Vp Q PW : ℝ[X]) (a : ℝ) : Prop where
  a_pos : 0 < a
  poly_factor : Vp ^ 2 - 2 * PW = Q ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (a ^ 2))
  leading_pos : 0 < Q.leadingCoeff
  unit_mass : ∫ lam in Set.Icc (-a) a, oneCutEquilibriumDensity Q a lam = 1

/-- Static Brézin–Zee / Beenakker smoothed eigenvalue correlation kernel (`eq:brezinzee`,
`mainNPB.tex:174, 714`):
`C_eq(λ, λ') = -(β N^2 π^2)⁻¹ * (a^2 - λ λ') / (√(a^2 - λ^2) √(a^2 - λ'^2) (λ - λ')^2)`. -/
noncomputable def brezinZeeKernel (β N : ℝ) (a lam lamp : ℝ) : ℝ :=
  -(β * N ^ 2 * Real.pi ^ 2)⁻¹ *
    (a ^ 2 - lam * lamp) /
      (Real.sqrt (a ^ 2 - lam ^ 2) * Real.sqrt (a ^ 2 - lamp ^ 2) * (lam - lamp) ^ 2)

theorem brezinZeeKernel_def (β N : ℝ) (a lam lamp : ℝ) :
    brezinZeeKernel β N a lam lamp =
      -(β * N ^ 2 * Real.pi ^ 2)⁻¹ *
        (a ^ 2 - lam * lamp) /
          (Real.sqrt (a ^ 2 - lam ^ 2) * Real.sqrt (a ^ 2 - lamp ^ 2) * (lam - lamp) ^ 2) :=
  (rfl)

/-- Equilibrium double Stieltjes transform of `C_eq` (`eq:correl-resolv-eqint`,
`eq:correl-resolv-eq`, `mainNPB.tex:178, 478`):
`Γ_eq(z, z') = -(β N^2)⁻¹ * (a^2 - z z' + √(z^2 - a^2) √(z'^2 - a^2)) /
  (√(z^2 - a^2) √(z'^2 - a^2) (z - z')^2)`. -/
noncomputable def eqResolventCorr (β N : ℝ) (a : ℝ) (z z' : ℂ) : ℂ :=
  -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
    ((a : ℂ) ^ 2 - z * z' + cutSqrt a z * cutSqrt a z') /
      (cutSqrt a z * cutSqrt a z' * (z - z') ^ 2)

theorem eqResolventCorr_def (β N : ℝ) (a : ℝ) (z z' : ℂ) :
    eqResolventCorr β N a z z' =
      -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
        ((a : ℂ) ^ 2 - z * z' + cutSqrt a z * cutSqrt a z') /
          (cutSqrt a z * cutSqrt a z' * (z - z') ^ 2) :=
  (rfl)

/-- Angular expression for `Γ_eq(a cosh χ, a cosh χ')` (`eq:correl-resolv-eq`,
`mainNPB.tex:481`). -/
noncomputable def eqResolventCorrAngle (β N a : ℝ) (χ χ' : ℂ) : ℂ :=
  ((2 * β * N ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ *
    (Complex.sinh χ * Complex.sinh χ' * Complex.sinh ((χ + χ') / 2) ^ 2)⁻¹

theorem eqResolventCorrAngle_def (β N a : ℝ) (χ χ' : ℂ) :
    eqResolventCorrAngle β N a χ χ' =
      ((2 * β * N ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ *
        (Complex.sinh χ * Complex.sinh χ' * Complex.sinh ((χ + χ') / 2) ^ 2)⁻¹ :=
  (rfl)

/-- The paper's claimed dynamical resolvent correlation formula (`eq:kgf`,
`mainNPB.tex:186, 486`) evaluated at characteristic image `ζ = ζ(t, z)`:
`Γ_claimed(ζ; z, z') = -(β N^2)⁻¹ * (Q(ζ) / Q(z)) *
  (a^2 - ζ z' + √(ζ^2 - a^2) √(z'^2 - a^2)) / (√(z^2 - a^2) √(z'^2 - a^2) (ζ - z')^2)`. -/
noncomputable def claimedDynResolventCorr (Q : ℝ[X]) (β N a : ℝ) (ζ z z' : ℂ) : ℂ :=
  -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
    ((Q.map (algebraMap ℝ ℂ)).eval ζ / (Q.map (algebraMap ℝ ℂ)).eval z) *
      ((a : ℂ) ^ 2 - ζ * z' + cutSqrt a ζ * cutSqrt a z') /
        (cutSqrt a z * cutSqrt a z' * (ζ - z') ^ 2)

theorem claimedDynResolventCorr_def (Q : ℝ[X]) (β N a : ℝ) (ζ z z' : ℂ) :
    claimedDynResolventCorr Q β N a ζ z z' =
      -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
        ((Q.map (algebraMap ℝ ℂ)).eval ζ / (Q.map (algebraMap ℝ ℂ)).eval z) *
          ((a : ℂ) ^ 2 - ζ * z' + cutSqrt a ζ * cutSqrt a z') /
            (cutSqrt a z * cutSqrt a z' * (ζ - z') ^ 2) :=
  (rfl)

/-- Angular version of the claimed dynamical resolvent correlation (`mainNPB.tex:490`):
`1/(2 β N^2 a^2) * (q(ξ)/q(χ)) * 1/(sinh χ sinh χ' sinh^2((ξ + χ')/2))`. -/
noncomputable def claimedDynResolventCorrAngle (Q : ℝ[X]) (β N a : ℝ) (ξ χ χ' : ℂ) : ℂ :=
  ((2 * β * N ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ *
    ((Q.map (algebraMap ℝ ℂ)).eval ((a : ℂ) * Complex.cosh ξ) /
      (Q.map (algebraMap ℝ ℂ)).eval ((a : ℂ) * Complex.cosh χ)) *
      (Complex.sinh χ * Complex.sinh χ' * Complex.sinh ((ξ + χ') / 2) ^ 2)⁻¹

theorem claimedDynResolventCorrAngle_def (Q : ℝ[X]) (β N a : ℝ) (ξ χ χ' : ℂ) :
    claimedDynResolventCorrAngle Q β N a ξ χ χ' =
      ((2 * β * N ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ *
        ((Q.map (algebraMap ℝ ℂ)).eval ((a : ℂ) * Complex.cosh ξ) /
          (Q.map (algebraMap ℝ ℂ)).eval ((a : ℂ) * Complex.cosh χ)) *
          (Complex.sinh χ * Complex.sinh χ' * Complex.sinh ((ξ + χ') / 2) ^ 2)⁻¹ :=
  (rfl)

/-- Linearized transport-plus-counterterm PDE residual (`eq:forGamma`, `eq:forRgeneral`,
`mainNPB.tex:391, 396, 406`) on `Γ(z, z'; t)` for fixed `z'` and `t > 0`:
`∂_t Γ(z, t) - ∂_z [ Q(z) √(z^2 - a^2) Γ(z, t) - P_Γ(z, t) ] = 0`. -/
noncomputable def linearizedResolventPdeResidual (Q : ℝ[X]) (a : ℝ)
    (PΓ : ℝ → ℂ → ℂ) (Γ : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  deriv (fun s ↦ Γ s z) t -
    deriv (fun w ↦ (Q.map (algebraMap ℝ ℂ)).eval w * cutSqrt a w * Γ t w - PΓ t w) z

theorem linearizedResolventPdeResidual_def (Q : ℝ[X]) (a : ℝ)
    (PΓ : ℝ → ℂ → ℂ) (Γ : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) :
    linearizedResolventPdeResidual Q a PΓ Γ t z =
      deriv (fun s ↦ Γ s z) t -
        deriv (fun w ↦ (Q.map (algebraMap ℝ ℂ)).eval w * cutSqrt a w * Γ t w - PΓ t w) z :=
  (rfl)

/-- Characteristic vector field `Q(ζ) √(ζ^2 - a^2)` (`eq:charact`, `mainNPB.tex:191, 416`). -/
noncomputable def charVectorField (Q : ℝ[X]) (a : ℝ) (ζ : ℂ) : ℂ :=
  (Q.map (algebraMap ℝ ℂ)).eval ζ * cutSqrt a ζ

theorem charVectorField_def (Q : ℝ[X]) (a : ℝ) (ζ : ℂ) :
    charVectorField Q a ζ = (Q.map (algebraMap ℝ ℂ)).eval ζ * cutSqrt a ζ :=
  (rfl)

/-! ### Explicit potential parameters: quadratic, quartic, sextic, octic -/

/-- Branch-cut half-width `a = √2` for the harmonic potential `V(λ) = λ^2 / 2`
(`mainNPB.tex:220`). -/
noncomputable def harmonicEdge : ℝ := Real.sqrt 2

/-- Branch-cut half-width `a = (8/3)^{1/4}` for the quartic potential `V(λ) = λ^4 / 4`
(`mainNPB.tex:220, 559`). -/
noncomputable def quarticEdge : ℝ := Real.sqrt (2 * Real.sqrt (2 / 3))

/-- Branch-cut half-width `a = (16/5)^{1/6}` for the sextic potential `V(λ) = λ^6 / 6`
(`mainNPB.tex:327`). -/
noncomputable def sexticEdge : ℝ := (16 / 5 : ℝ) ^ ((6 : ℝ)⁻¹)

/-- True branch-cut half-width `a = (128/35)^{1/8}` for the octic potential `V(λ) = λ^8 / 8`
(repairing the `a^8 = 64/35` typo in `mainNPB.tex:683`). -/
noncomputable def octicEdge : ℝ := (128 / 35 : ℝ) ^ ((8 : ℝ)⁻¹)

/-- Quartic `Q` polynomial `Q(z) = z^2 + a^2/2` (`mainNPB.tex:220, 559`). -/
noncomputable def quarticQ (a : ℝ) : ℝ[X] :=
  Polynomial.X ^ 2 + Polynomial.C (a ^ 2 / 2)

/-- Sextic `Q` polynomial `Q(z) = z^4 + (a^2/2) z^2 + (3/8) a^4`. -/
noncomputable def sexticQ (a : ℝ) : ℝ[X] :=
  Polynomial.X ^ 4 + Polynomial.C (a ^ 2 / 2) * Polynomial.X ^ 2 +
    Polynomial.C (3 / 8 * a ^ 4)

/-- Octic `Q` polynomial `Q(z) = z^6 + (a^2/2) z^4 + (3/8) a^4 z^2 + (5/16) a^6`
(`mainNPB.tex:683`). -/
noncomputable def octicQ (a : ℝ) : ℝ[X] :=
  Polynomial.X ^ 6 + Polynomial.C (a ^ 2 / 2) * Polynomial.X ^ 4 +
    Polynomial.C (3 / 8 * a ^ 4) * Polynomial.X ^ 2 + Polynomial.C (5 / 16 * a ^ 6)

theorem harmonicEdge_def : harmonicEdge = Real.sqrt 2 := (rfl)
theorem quarticEdge_def : quarticEdge = Real.sqrt (2 * Real.sqrt (2 / 3)) := (rfl)
theorem sexticEdge_def : sexticEdge = (16 / 5 : ℝ) ^ ((6 : ℝ)⁻¹) := (rfl)
theorem octicEdge_def : octicEdge = (128 / 35 : ℝ) ^ ((8 : ℝ)⁻¹) := (rfl)

theorem quarticQ_def (a : ℝ) : quarticQ a = Polynomial.X ^ 2 + Polynomial.C (a ^ 2 / 2) := (rfl)

theorem sexticQ_def (a : ℝ) :
    sexticQ a = Polynomial.X ^ 4 + Polynomial.C (a ^ 2 / 2) * Polynomial.X ^ 2 +
      Polynomial.C (3 / 8 * a ^ 4) := (rfl)

theorem octicQ_def (a : ℝ) :
    octicQ a = Polynomial.X ^ 6 + Polynomial.C (a ^ 2 / 2) * Polynomial.X ^ 4 +
      Polynomial.C (3 / 8 * a ^ 4) * Polynomial.X ^ 2 + Polynomial.C (5 / 16 * a ^ 6) := (rfl)

theorem harmonicEdge_pos : 0 < harmonicEdge := by
  rw [harmonicEdge_def]; positivity

@[simp]
theorem harmonicEdge_sq : harmonicEdge ^ 2 = 2 := by
  rw [harmonicEdge_def]; norm_num

theorem quarticEdge_pos : 0 < quarticEdge := by
  rw [quarticEdge_def]; positivity

@[simp]
theorem quarticEdge_sq : quarticEdge ^ 2 = 2 * Real.sqrt (2 / 3) := by
  rw [quarticEdge_def]
  exact Real.sq_sqrt (by positivity)

@[simp]
theorem quarticEdge_pow_four : quarticEdge ^ 4 = 8 / 3 := by
  have h : quarticEdge ^ 4 = (quarticEdge ^ 2) ^ 2 := by ring
  rw [h, quarticEdge_sq]
  have hs : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  calc (2 * Real.sqrt (2 / 3)) ^ 2 = 4 * Real.sqrt (2 / 3) ^ 2 := by ring
    _ = 4 * (2 / 3) := by rw [hs]
    _ = 8 / 3 := by norm_num

theorem sexticEdge_pos : 0 < sexticEdge := by
  rw [sexticEdge_def]; positivity

@[simp]
theorem sexticEdge_pow_six : sexticEdge ^ 6 = 16 / 5 := by
  rw [sexticEdge_def]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem octicEdge_pos : 0 < octicEdge := by
  rw [octicEdge_def]; positivity

@[simp]
theorem octicEdge_pow_eight : octicEdge ^ 8 = 128 / 35 := by
  rw [octicEdge_def]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

end Papers.arxiv_2511_05727
