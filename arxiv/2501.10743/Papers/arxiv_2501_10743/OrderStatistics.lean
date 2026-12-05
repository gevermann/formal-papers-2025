module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songita Das and Gourab Ghatak, "Analysis of Age-Energy Trade-off in IoT Networks Using Stochastic
Geometry", arXiv:2501.10743 (v1), https://arxiv.org/abs/2501.10743. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2501_10743.Defs
public import Papers.arxiv_2501_10743.DiskPoisson

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conditional Disk Order-Statistic Densities and Pushforward Laws

This module formalizes the exact conditional joint and marginal order-statistic densities of the
nearest and farthest transmitter distances $(d_1, d_K)$ on a planar disk $\mathcal{B}(s_1, R)$,
their Poisson-mixture identities over the transmitter count $K$, and their exact identification
with the pushforward laws of i.i.d. uniform disk samples:

- `Papers.arxiv_2501_10743.jointOrderStatCondPDF` and `jointOrderStatMixturePDF`: conditional
  joint PDF $f_{d_1, d_K \mid K = k}(r_1, r_K)$ on $0 \le r_1 \le r_K \le R$ ($k \ge 2$) and its
  unconditional Poisson-mixture density $4\lambda^2 \pi^2 r_1 r_K
  e^{-\lambda\pi(R^2 - r_K^2 + r_1^2)}$, together with nonnegativity, simplex normalization
  (`integral_jointOrderStatCondPDF_triangle`, `integral_jointOrderStatCondPDF_one`), and the
  Poisson series identity (`hasSum_poisson_jointOrderStatCondPDF`).
- `Papers.arxiv_2501_10743.nearestDistCondGivenCountPDF`: conditional marginal PDF
  $f_{d_1 \mid K = k}(r_1) = 2 k r_1 (R^2 - r_1^2)^{k-1} / R^{2k}$ on $0 \le r_1 \le R$
  ($k \ge 2$), aliasing `ProbabilityTheory.diskOrderStatDensity` (`⟨0, _⟩`), obtained by
  integrating out $r_K \in [r_1, R]$ (`integral_rK_jointOrderStatCondPDF`), together with the
  closed-form piecewise formula (`nearestDistCondGivenCountPDF_eq_formula`), unit normalization
  (`integral_nearestDistCondGivenCountPDF_one`), and the Poisson-mixture series
  (`hasSum_poisson_nearestDistCondGivenCountPDF`).
- `Papers.arxiv_2501_10743.diskSampleMeasure`, `nearestOfVec`, `farthestOfVec`,
  `orderStatJointMeasure`: product law of $k$ i.i.d. uniform transmitters in
  $\mathcal{B}(s_1, R)$ using `ProbabilityTheory.uniformDiskMeasure`, coordinate order statistics
  linked to `FadingDiskState` (`nearestDist_eq_nearestOfVec`, `farthestDist_eq_farthestOfVec`),
  the joint pushforward law `map_nearest_farthest_uniformDiskMeasure`, and the bounded-measurable
  expectation formulas `integral_nearest_farthest_uniformDiskMeasure` and
  `integral_nearest_uniformDiskMeasure`.

## Main declarations

- `Papers.arxiv_2501_10743.jointOrderStatCondPDF`
- `Papers.arxiv_2501_10743.jointOrderStatMixturePDF`
- `Papers.arxiv_2501_10743.integral_jointOrderStatCondPDF_triangle`
- `Papers.arxiv_2501_10743.integral_jointOrderStatCondPDF_one`
- `Papers.arxiv_2501_10743.hasSum_poisson_jointOrderStatCondPDF`
- `Papers.arxiv_2501_10743.nearestDistCondGivenCountPDF`
- `Papers.arxiv_2501_10743.nearestDistCondGivenCountPDF_eq_formula`
- `Papers.arxiv_2501_10743.integral_rK_jointOrderStatCondPDF`
- `Papers.arxiv_2501_10743.integral_nearestDistCondGivenCountPDF_one`
- `Papers.arxiv_2501_10743.hasSum_poisson_nearestDistCondGivenCountPDF`
- `Papers.arxiv_2501_10743.diskSampleMeasure`
- `Papers.arxiv_2501_10743.nearestOfVec`
- `Papers.arxiv_2501_10743.farthestOfVec`
- `Papers.arxiv_2501_10743.orderStatJointMeasure`
- `Papers.arxiv_2501_10743.map_nearest_farthest_uniformDiskMeasure`
- `Papers.arxiv_2501_10743.integral_nearest_farthest_uniformDiskMeasure`
- `Papers.arxiv_2501_10743.integral_nearest_uniformDiskMeasure`

## Source correspondence

All references below correspond to `Main_Document_Double_Column.tex`
(`arXiv:2501.10743v1`):

- Section III, Theorems 1–2 (`\eqref{theorem1eq}`, `\eqref{theoremUeq}`) and Appendices A–B:
  `jointOrderStatCondPDF`, `jointOrderStatMixturePDF`, `jointOrderStatCondPDF_nonneg`,
  `integral_jointOrderStatCondPDF_triangle`, `integral_jointOrderStatCondPDF_one`,
  `hasSum_poisson_jointOrderStatCondPDF`, `diskSampleMeasure` (over
  `ProbabilityTheory.uniformDiskMeasure`), `nearestOfVec`, `farthestOfVec`,
  `nearestDist_eq_nearestOfVec`, `farthestDist_eq_farthestOfVec`, `orderStatJointMeasure`,
  `map_nearest_farthest_uniformDiskMeasure`, `integral_nearest_farthest_uniformDiskMeasure`.
- Section III, Theorem 3 (`\eqref{theorem1eqC}`) and Appendix C:
  `nearestDistCondGivenCountPDF` (aliasing `ProbabilityTheory.diskOrderStatDensity`),
  `nearestDistCondGivenCountPDF_eq_formula`, `nearestDistCondGivenCountPDF_nonneg`,
  `integral_rK_jointOrderStatCondPDF`, `integral_nearestDistCondGivenCountPDF_one`,
  `hasSum_poisson_nearestDistCondGivenCountPDF`, `integral_nearest_uniformDiskMeasure`.

## Source formalization notes

In Section III, Theorems 1–2 (`\eqref{theorem1eq}`, `\eqref{theoremUeq}`) integrate the product
of marginal densities $f_{d_1}(r_1) f_{d_K}(r_K) f_K(k)$ over $0 \le r_1 \le r_K \le R$ rather
than the conditional joint order-statistic density $f_{d_1, d_K \mid K = k}(r_1, r_K)$ on
$0 \le r_1 \le r_K \le R$ (since $d_1$ and $d_K$ are order statistics of the same sample and are
not conditionally independent given $K = k$). In Theorem 3 (`\eqref{theorem1eqC}`), summing the
exact conditional marginal $f_{d_1 \mid K = k}(r_1) f_K(k)$ over $k \ge 2$ yields
$2\lambda\pi r_1 (e^{-\lambda\pi r_1^2} - e^{-\lambda\pi R^2})$ on $[0, R]$
(`hasSum_poisson_nearestDistCondGivenCountPDF`), carrying the boundary subtraction
$-e^{-\lambda\pi R^2}$ omitted in `\eqref{e10}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_10743

open Finset Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Nat

/-! ### Conditional Joint and Marginal Order-Statistic Densities -/

/-- Conditional joint PDF $f_{d_1, d_K \mid K = k}(r_1, r_K)$ of the nearest and farthest
transmitter distances given $K = k \ge 2$, supported on $0 \le r_1 \le r_K \le R$. -/
def jointOrderStatCondPDF (R : ℝ) (k : ℕ) (r₁ rK : ℝ) : ℝ :=
  if 0 ≤ r₁ ∧ r₁ ≤ rK ∧ rK ≤ R ∧ 2 ≤ k then
    (k : ℝ) * ((k : ℝ) - 1) * (4 * r₁ * rK * (rK ^ 2 - r₁ ^ 2) ^ (k - 2)) / R ^ (2 * k)
  else 0

/-- Definitional equation for `jointOrderStatCondPDF`. -/
lemma jointOrderStatCondPDF_def (R : ℝ) (k : ℕ) (r₁ rK : ℝ) :
    jointOrderStatCondPDF R k r₁ rK =
      if 0 ≤ r₁ ∧ r₁ ≤ rK ∧ rK ≤ R ∧ 2 ≤ k then
        (k : ℝ) * ((k : ℝ) - 1) * (4 * r₁ * rK * (rK ^ 2 - r₁ ^ 2) ^ (k - 2)) / R ^ (2 * k)
      else 0 := rfl

/-- Unconditional Poisson-mixture joint density
$\sum_{k=2}^\infty f_K(k) f_{d_1, d_K \mid K = k}(r_1, r_K)
= 4\lambda^2 \pi^2 r_1 r_K e^{-\lambda\pi(R^2 - r_K^2 + r_1^2)}$ on $0 \le r_1 \le r_K \le R$. -/
def jointOrderStatMixturePDF (lam R r₁ rK : ℝ) : ℝ :=
  if 0 ≤ r₁ ∧ r₁ ≤ rK ∧ rK ≤ R then
    4 * lam ^ 2 * Real.pi ^ 2 * r₁ * rK * Real.exp (-(lam * Real.pi * (R ^ 2 - rK ^ 2 + r₁ ^ 2)))
  else 0

/-- Definitional equation for `jointOrderStatMixturePDF`. -/
lemma jointOrderStatMixturePDF_def (lam R r₁ rK : ℝ) :
    jointOrderStatMixturePDF lam R r₁ rK =
      if 0 ≤ r₁ ∧ r₁ ≤ rK ∧ rK ≤ R then
        4 * lam ^ 2 * Real.pi ^ 2 * r₁ * rK *
          Real.exp (-(lam * Real.pi * (R ^ 2 - rK ^ 2 + r₁ ^ 2)))
      else 0 := rfl

/-- Conditional marginal PDF $f_{d_1 \mid K = k}(r_1) = 2 k r_1 (R^2 - r_1^2)^{k-1} / R^{2k}$
of the nearest transmitter distance given $K = k \ge 2$, supported on $(0, R)$ (and vanishing at
the endpoints $0, R$), aliasing `ProbabilityTheory.diskOrderStatDensity`. -/
abbrev nearestDistCondGivenCountPDF (R : ℝ) (k : ℕ) (r₁ : ℝ) : ℝ :=
  if _ : 2 ≤ k then ProbabilityTheory.diskOrderStatDensity k ⟨0, by omega⟩ R r₁ else 0

/-- Definitional equation for `nearestDistCondGivenCountPDF`. -/
lemma nearestDistCondGivenCountPDF_def (R : ℝ) (k : ℕ) (r₁ : ℝ) :
    nearestDistCondGivenCountPDF R k r₁ =
      if _ : 2 ≤ k then ProbabilityTheory.diskOrderStatDensity k ⟨0, by omega⟩ R r₁ else 0 :=
  rfl

/-- Closed-form piecewise formula for `nearestDistCondGivenCountPDF` on `0 ≤ r₁ ≤ R`
(`2 ≤ k`), matching `ProbabilityTheory.diskOrderStatDensity` on `(0, R)` and vanishing at the
endpoints and outside `[0, R]`. -/
theorem nearestDistCondGivenCountPDF_eq_formula (R : ℝ) (k : ℕ) (r₁ : ℝ) :
    nearestDistCondGivenCountPDF R k r₁ =
      if 0 ≤ r₁ ∧ r₁ ≤ R ∧ 2 ≤ k then
        (k : ℝ) * (2 * r₁ * (R ^ 2 - r₁ ^ 2) ^ (k - 1)) / R ^ (2 * k)
      else 0 := by
  rw [nearestDistCondGivenCountPDF_def]
  split_ifs with hk hcond1 hcond2
  · rcases hcond1 with ⟨hr₁, h1R, _⟩
    by_cases hr : r₁ ∈ Set.Ioo 0 R
    · rw [ProbabilityTheory.diskOrderStatDensity_of_mem_Ioo hr]
      have hR : 0 < R := hr.1.trans hr.2
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      have hfac_nat : k.factorial = k * (k - 1).factorial := by
        conv_lhs => rw [hk1, Nat.factorial_succ, ← hk1]
      have hfac : (k.factorial : ℝ) /
          (((⟨0, by omega⟩ : Fin k).1.factorial : ℝ) *
            ((k - 1 - (⟨0, by omega⟩ : Fin k).1).factorial : ℝ)) =
          (k : ℝ) := by
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
        rw [hfac_nat]
        push_cast
        have hkpos : ((k - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
      rw [hfac]
      simp only [pow_zero, mul_one, Nat.sub_zero]
      have hsub : 1 - r₁ ^ 2 / R ^ 2 = (R ^ 2 - r₁ ^ 2) / R ^ 2 := by
        have hR0 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
        field_simp
      rw [hsub, div_pow, ← pow_mul]
      have hpow : R ^ 2 * R ^ (2 * (k - 1)) = R ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
      have hR0 : R ≠ 0 := hR.ne'
      field_simp
      rw [← hpow]
      ring
    · rw [ProbabilityTheory.diskOrderStatDensity_of_notMem_Ioo hr]
      simp only [Set.mem_Ioo, not_and, not_lt] at hr
      rcases eq_or_lt_of_le hr₁ with rfl | hrpos
      · simp
      · have hReq : r₁ = R := le_antisymm h1R (hr hrpos)
        subst hReq
        have hkne : k - 1 ≠ 0 := by omega
        simp [hkne]
  · have hr : r₁ ∉ Set.Ioo 0 R := fun hmem ↦ hcond1 ⟨hmem.1.le, hmem.2.le, hk⟩
    exact ProbabilityTheory.diskOrderStatDensity_of_notMem_Ioo hr
  · exact False.elim (hk hcond2.2.2)
  · rfl

/-- `jointOrderStatCondPDF` is nonnegative everywhere. -/
theorem jointOrderStatCondPDF_nonneg {R : ℝ} (hR : 0 < R) (k : ℕ) (r₁ rK : ℝ) :
    0 ≤ jointOrderStatCondPDF R k r₁ rK := by
  rw [jointOrderStatCondPDF_def]
  split_ifs with h
  · rcases h with ⟨hr₁, h1K, _, hk⟩
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hrK : 0 ≤ rK := hr₁.trans h1K
    have hdiff : 0 ≤ rK ^ 2 - r₁ ^ 2 := by nlinarith
    have hnum : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * (4 * r₁ * rK * (rK ^ 2 - r₁ ^ 2) ^ (k - 2)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hk1)
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hr₁) hrK) (pow_nonneg hdiff _))
    exact div_nonneg hnum (pow_nonneg hR.le _)
  · exact le_rfl

/-- `nearestDistCondGivenCountPDF` is nonnegative everywhere. -/
theorem nearestDistCondGivenCountPDF_nonneg (R : ℝ) (k : ℕ) (r₁ : ℝ) :
    0 ≤ nearestDistCondGivenCountPDF R k r₁ := by
  rw [nearestDistCondGivenCountPDF_def]
  split_ifs with hk
  · exact ProbabilityTheory.diskOrderStatDensity_nonneg k ⟨0, by omega⟩ R r₁
  · exact le_rfl

private lemma hasDerivAt_inner_orderStat {R r₁ rK : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    HasDerivAt (fun x : ℝ ↦ (k : ℝ) * (2 * r₁ * (x ^ 2 - r₁ ^ 2) ^ (k - 1)) / R ^ (2 * k))
      ((k : ℝ) * ((k : ℝ) - 1) * (4 * r₁ * rK * (rK ^ 2 - r₁ ^ 2) ^ (k - 2)) / R ^ (2 * k)) rK := by
  have hk_sub : k - 1 = (k - 2) + 1 := by omega
  have hd_base : HasDerivAt (fun x : ℝ ↦ x ^ 2 - r₁ ^ 2) (2 * rK) rK := by
    convert (hasDerivAt_pow 2 rK).sub_const (r₁ ^ 2) using 1
    ring
  have hd_pow : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - r₁ ^ 2) ^ (k - 1))
      (((k - 1 : ℕ) : ℝ) * (rK ^ 2 - r₁ ^ 2) ^ (k - 2) * (2 * rK)) rK := by
    have h1 := hd_base.pow ((k - 2) + 1)
    rw [Nat.add_sub_cancel, ← hk_sub] at h1
    exact h1
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  convert ((hd_pow.const_mul (2 * r₁)).const_mul (k : ℝ)).div_const (R ^ (2 * k)) using 1
  rw [hcast]
  ring

private lemma hasDerivAt_outer_orderStat {R w r₁ : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    HasDerivAt (fun x : ℝ ↦ -((w ^ 2 - x ^ 2) ^ k / R ^ (2 * k)))
      ((k : ℝ) * (2 * r₁ * (w ^ 2 - r₁ ^ 2) ^ (k - 1)) / R ^ (2 * k)) r₁ := by
  have hk_sub : k = (k - 1) + 1 := by omega
  have hd_base : HasDerivAt (fun x : ℝ ↦ w ^ 2 - x ^ 2) (-(2 * r₁)) r₁ := by
    convert (hasDerivAt_pow 2 r₁).const_sub (w ^ 2) using 1
    ring
  have hd_pow : HasDerivAt (fun x : ℝ ↦ (w ^ 2 - x ^ 2) ^ k)
      ((k : ℝ) * (w ^ 2 - r₁ ^ 2) ^ (k - 1) * (-(2 * r₁))) r₁ := by
    have h1 := hd_base.pow ((k - 1) + 1)
    have hcast : (((k - 1) + 1 : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ k by omega)
    rw [Nat.add_sub_cancel, hcast, ← hk_sub] at h1
    exact h1
  convert (hd_pow.div_const (R ^ (2 * k))).neg using 1
  ring

private lemma integral_rK_jointOrderStatCondPDF_of_le {R r₁ r₂ : ℝ} {k : ℕ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) (hk : 2 ≤ k) :
    ∫ uK in r₁..r₂, jointOrderStatCondPDF R k r₁ uK =
      (k : ℝ) * (2 * r₁ * (r₂ ^ 2 - r₁ ^ 2) ^ (k - 1)) / R ^ (2 * k) := by
  let g : ℝ → ℝ := fun uK ↦
    (k : ℝ) * ((k : ℝ) - 1) * (4 * r₁ * uK * (uK ^ 2 - r₁ ^ 2) ^ (k - 2)) / R ^ (2 * k)
  have hcongr : Set.EqOn (jointOrderStatCondPDF R k r₁) g (Set.uIcc r₁ r₂) := by
    intro uK huK
    rw [Set.uIcc_of_le h12] at huK
    have huKR : uK ≤ R := huK.2.trans hr₂
    simp [jointOrderStatCondPDF, g, hr₁, huK.1, huKR, hk]
  have hcont : Continuous g := by dsimp [g]; fun_prop
  have hprim_cont : Continuous (fun x : ℝ ↦
      (k : ℝ) * (2 * r₁ * (x ^ 2 - r₁ ^ 2) ^ (k - 1)) / R ^ (2 * k)) := by fun_prop
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 hprim_cont.continuousOn
      (fun uK _ ↦ hasDerivAt_inner_orderStat hk) (hcont.intervalIntegrable r₁ r₂)]
  have hk_ne : k - 1 ≠ 0 := by omega
  simp [hk_ne]

/-- Integrating `jointOrderStatCondPDF R k r₁ rK` over $r_K \in [r_1, R]$ yields the conditional
marginal nearest-distance density `nearestDistCondGivenCountPDF R k r₁`. -/
theorem integral_rK_jointOrderStatCondPDF {R r₁ : ℝ} {k : ℕ}
    (hr₁ : 0 ≤ r₁) (h1R : r₁ ≤ R) (hk : 2 ≤ k) :
    ∫ rK in r₁..R, jointOrderStatCondPDF R k r₁ rK =
      nearestDistCondGivenCountPDF R k r₁ := by
  rw [integral_rK_jointOrderStatCondPDF_of_le hr₁ h1R le_rfl hk,
    nearestDistCondGivenCountPDF_eq_formula, ite_eq_left ⟨hr₁, h1R, hk⟩]

/-- Iterated integral of `jointOrderStatCondPDF R k` over $r_1 \le u_1 \le u_K \le r_2$ equals
$((r_2^2 - r_1^2) / R^2)^k$ for all $0 \le r_1 \le r_2 \le R$ and $k \ge 2$. -/
theorem integral_jointOrderStatCondPDF_triangle {R r₁ r₂ : ℝ} {k : ℕ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) (hk : 2 ≤ k) :
    ∫ u₁ in r₁..r₂, ∫ uK in u₁..r₂, jointOrderStatCondPDF R k u₁ uK =
      ((r₂ ^ 2 - r₁ ^ 2) / R ^ 2) ^ k := by
  have houter_congr : Set.EqOn (fun u₁ ↦ ∫ uK in u₁..r₂, jointOrderStatCondPDF R k u₁ uK)
      (fun u₁ ↦ (k : ℝ) * (2 * u₁ * (r₂ ^ 2 - u₁ ^ 2) ^ (k - 1)) / R ^ (2 * k))
      (Set.uIcc r₁ r₂) := by
    intro u₁ hu₁
    rw [Set.uIcc_of_le h12] at hu₁
    exact integral_rK_jointOrderStatCondPDF_of_le (hr₁.trans hu₁.1) hu₁.2 hr₂ hk
  have hcont_outer : Continuous (fun u₁ : ℝ ↦
      (k : ℝ) * (2 * u₁ * (r₂ ^ 2 - u₁ ^ 2) ^ (k - 1)) / R ^ (2 * k)) := by
    fun_prop
  have hprim_outer : Continuous (fun x : ℝ ↦ -((r₂ ^ 2 - x ^ 2) ^ k / R ^ (2 * k))) := by
    fun_prop
  rw [intervalIntegral.integral_congr houter_congr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 hprim_outer.continuousOn
      (fun u₁ _ ↦ hasDerivAt_outer_orderStat hk) (hcont_outer.intervalIntegrable r₁ r₂)]
  have hk0 : k ≠ 0 := by omega
  simp only [sub_self, zero_pow hk0, zero_div, neg_zero, zero_sub, neg_neg]
  rw [div_pow, ← pow_mul, mul_comm 2 k]

/-- `jointOrderStatCondPDF R k` integrates to $1$ over the simplex $0 \le r_1 \le r_K \le R$. -/
theorem integral_jointOrderStatCondPDF_one {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 2 ≤ k) :
    ∫ u₁ in (0 : ℝ)..R, ∫ uK in u₁..R, jointOrderStatCondPDF R k u₁ uK = 1 := by
  rw [integral_jointOrderStatCondPDF_triangle le_rfl hR.le le_rfl hk]
  have hR0 : R ≠ 0 := hR.ne'
  simp [div_self (pow_ne_zero 2 hR0)]

/-- `nearestDistCondGivenCountPDF R k` integrates to $1$ over $[0, R]$. -/
theorem integral_nearestDistCondGivenCountPDF_one {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 2 ≤ k) :
    ∫ r₁ in (0 : ℝ)..R, nearestDistCondGivenCountPDF R k r₁ = 1 := by
  simpa [nearestDistCondGivenCountPDF, hk] using
    ProbabilityTheory.integral_diskOrderStatDensity_eq_one ⟨0, by omega⟩ hR

/-- Poisson-mixture identity: summing $f_K(k) f_{d_1, d_K \mid K = k}(r_1, r_K)$ over $k \ge 0$
yields `jointOrderStatMixturePDF lam R r₁ rK`. -/
theorem hasSum_poisson_jointOrderStatCondPDF {lam R r₁ rK : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) (hr₁ : 0 ≤ r₁) (h1K : r₁ ≤ rK) (hKR : rK ≤ R) :
    HasSum (fun k : ℕ ↦
      (poissonMeasure (diskMeanNNReal lam R)).real {k} * jointOrderStatCondPDF R k r₁ rK)
      (jointOrderStatMixturePDF lam R r₁ rK) := by
  let L : ℝ := lam * Real.pi * R ^ 2
  have hL : (diskMeanNNReal lam R : ℝ) = L := coe_diskMeanNNReal hlam.le R
  have hlow : (∑ i ∈ Finset.range 2,
      (poissonMeasure (diskMeanNNReal lam R)).real {i} * jointOrderStatCondPDF R i r₁ rK) = 0 := by
    simp [Finset.sum_range_succ, jointOrderStatCondPDF]
  rw [← hasSum_nat_add_iff' 2, hlow, sub_zero]
  have hseries :=
    (NormedSpace.expSeries_div_hasSum_exp (lam * Real.pi * (rK ^ 2 - r₁ ^ 2))).mul_left
      (4 * lam ^ 2 * Real.pi ^ 2 * r₁ * rK * Real.exp (-L))
  rw [← Real.exp_eq_exp_ℝ] at hseries
  convert hseries using 1
  · ext n
    rw [poissonMeasure_real_singleton, hL, jointOrderStatCondPDF,
      ite_eq_left (⟨hr₁, h1K, hKR, by omega⟩ : 0 ≤ r₁ ∧ r₁ ≤ rK ∧ rK ≤ R ∧ 2 ≤ n + 2)]
    have hfac : ((n + 2) ! : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hn1 : ((n : ℝ) + 2) - 1 = (n : ℝ) + 1 := by ring
    have hpowL : L ^ (n + 2) =
        (lam * Real.pi) ^ 2 * (lam * Real.pi) ^ n * R ^ (2 * (n + 2)) := by
      dsimp [L]
      rw [mul_pow, pow_add, pow_mul]
      ring
    have hR0 : R ^ (2 * (n + 2)) ≠ 0 := pow_ne_zero _ hR.ne'
    have hfn : (n ! : ℝ) ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast, hfac, hn1, Nat.add_sub_cancel n 2, hpowL]
    field_simp
    rw [mul_pow (lam * Real.pi) (rK ^ 2 - r₁ ^ 2) n]
    ring
  · rw [jointOrderStatMixturePDF,
      ite_eq_left (⟨hr₁, h1K, hKR⟩ : 0 ≤ r₁ ∧ r₁ ≤ rK ∧ rK ≤ R),
      mul_assoc (4 * lam ^ 2 * Real.pi ^ 2 * r₁ * rK), ← Real.exp_add]
    congr 2
    dsimp [L]
    ring

/-- Poisson-mixture identity for the conditional marginal nearest-distance density: summing
$f_K(k) f_{d_1 \mid K = k}(r_1)$ over $k \ge 0$ yields
$2\lambda\pi r_1 (e^{-\lambda\pi r_1^2} - e^{-\lambda\pi R^2})$ on $0 \le r_1 \le R$. -/
theorem hasSum_poisson_nearestDistCondGivenCountPDF {lam R r₁ : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) (hr₁ : 0 ≤ r₁) (h1R : r₁ ≤ R) :
    HasSum (fun k : ℕ ↦
      (poissonMeasure (diskMeanNNReal lam R)).real {k} * nearestDistCondGivenCountPDF R k r₁)
      (2 * lam * Real.pi * r₁ *
        (Real.exp (-(lam * Real.pi * r₁ ^ 2)) - Real.exp (-(lam * Real.pi * R ^ 2)))) := by
  let L : ℝ := lam * Real.pi * R ^ 2
  have hL : (diskMeanNNReal lam R : ℝ) = L := coe_diskMeanNNReal hlam.le R
  have hlow : (∑ i ∈ Finset.range 2,
      (poissonMeasure (diskMeanNNReal lam R)).real {i} *
        nearestDistCondGivenCountPDF R i r₁) = 0 := by
    simp [Finset.sum_range_succ, nearestDistCondGivenCountPDF_eq_formula]
  rw [← hasSum_nat_add_iff' 2, hlow, sub_zero]
  have hser0 := NormedSpace.expSeries_div_hasSum_exp (lam * Real.pi * (R ^ 2 - r₁ ^ 2))
  rw [← Real.exp_eq_exp_ℝ] at hser0
  have hser1 := (hasSum_nat_add_iff' 1).mpr hser0
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hser1
  have hseries := hser1.mul_left (2 * lam * Real.pi * r₁ * Real.exp (-L))
  convert hseries using 1
  · ext n
    rw [poissonMeasure_real_singleton, hL, nearestDistCondGivenCountPDF_eq_formula,
      ite_eq_left (⟨hr₁, h1R, by omega⟩ : 0 ≤ r₁ ∧ r₁ ≤ R ∧ 2 ≤ n + 2)]
    have hfac : ((n + 2) ! : ℝ) = ((n : ℝ) + 2) * ((n + 1) ! : ℝ) := by
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      ring
    have hpowL : L ^ (n + 2) =
        (lam * Real.pi) * (lam * Real.pi) ^ (n + 1) * R ^ (2 * (n + 2)) := by
      dsimp [L]
      rw [mul_pow, pow_succ, pow_mul]
      ring
    have hR0 : R ^ (2 * (n + 2)) ≠ 0 := pow_ne_zero _ hR.ne'
    have hfn1 : ((n + 1) ! : ℝ) ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have hsub : (n + 2) - 1 = n + 1 := by omega
    rw [hcast, hfac, hsub, hpowL]
    field_simp
    rw [mul_pow (lam * Real.pi) (R ^ 2 - r₁ ^ 2) (n + 1)]
    ring
  · have hexp : Real.exp (-L) * Real.exp (lam * Real.pi * (R ^ 2 - r₁ ^ 2)) =
        Real.exp (-(lam * Real.pi * r₁ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; dsimp [L]; ring
    calc 2 * lam * Real.pi * r₁ *
            (Real.exp (-(lam * Real.pi * r₁ ^ 2)) - Real.exp (-(lam * Real.pi * R ^ 2)))
        = 2 * lam * Real.pi * r₁ *
            (Real.exp (-L) * Real.exp (lam * Real.pi * (R ^ 2 - r₁ ^ 2)) - Real.exp (-L)) := by
            rw [hexp]
      _ = 2 * lam * Real.pi * r₁ * Real.exp (-L) *
            (Real.exp (lam * Real.pi * (R ^ 2 - r₁ ^ 2)) - 1) := by ring

/-! ### Pushforward Joint and Marginal Order-Statistic Laws on the Disk -/

/-- Product probability measure of `k` i.i.d. uniform transmitter positions on
$\mathcal{B}(s_1, R)$. -/
def diskSampleMeasure (s₁ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (k : ℕ) :
    Measure (Fin k → EuclideanSpace ℝ (Fin 2)) :=
  Measure.pi (fun _ : Fin k ↦ uniformDiskMeasure s₁ R)

/-- Definitional equation for `diskSampleMeasure`. -/
lemma diskSampleMeasure_def (s₁ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (k : ℕ) :
    diskSampleMeasure s₁ R k =
      Measure.pi (fun _ : Fin k ↦ uniformDiskMeasure s₁ R) := rfl

/-- `diskSampleMeasure s₁ R k` is a probability measure whenever `0 < R`. -/
theorem isProbabilityMeasure_diskSampleMeasure {R : ℝ} (hR : 0 < R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    IsProbabilityMeasure (diskSampleMeasure s₁ R k) := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ R) :=
    ProbabilityTheory.isProbabilityMeasure_uniformDiskMeasure s₁ hR
  rw [diskSampleMeasure_def]
  infer_instance

/-- Nearest transmitter distance among `k` positions (`0 < k`), realized via
`TauCeti.orderStatistic`. -/
def nearestOfVec (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.orderStatistic ⟨0, hk⟩ (fun i ↦ dist s₁ (x i))

/-- Definitional equation for `nearestOfVec`. -/
lemma nearestOfVec_def (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    nearestOfVec s₁ hk x = TauCeti.orderStatistic ⟨0, hk⟩ (fun i ↦ dist s₁ (x i)) := rfl

/-- `nearestOfVec` agrees with `Finset.univ.inf'` of coordinate distances. -/
theorem nearestOfVec_eq_inf' (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    nearestOfVec s₁ hk x =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        (fun i ↦ dist s₁ (x i)) := by
  have : NeZero k := ⟨hk.ne'⟩
  exact TauCeti.orderStatistic_zero (fun i ↦ dist s₁ (x i))

/-- Farthest transmitter distance among `k` positions (`0 < k`), realized via
`TauCeti.orderStatistic`. -/
def farthestOfVec (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.orderStatistic ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (fun i ↦ dist s₁ (x i))

/-- Definitional equation for `farthestOfVec`. -/
lemma farthestOfVec_def (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    farthestOfVec s₁ hk x =
      TauCeti.orderStatistic ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
        (fun i ↦ dist s₁ (x i)) := rfl

/-- `farthestOfVec` agrees with `Finset.univ.sup'` of coordinate distances. -/
theorem farthestOfVec_eq_sup' (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    farthestOfVec s₁ hk x =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        (fun i ↦ dist s₁ (x i)) := by
  rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨m, rfl⟩
  exact TauCeti.orderStatistic_last (fun i ↦ dist s₁ (x i))

/-- Every coordinate distance is at least `nearestOfVec`. -/
theorem nearestOfVec_le_dist (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) (i : Fin k) :
    nearestOfVec s₁ hk x ≤ dist s₁ (x i) := by
  rw [nearestOfVec_eq_inf']
  exact Finset.inf'_le (f := fun j ↦ dist s₁ (x j)) (Finset.mem_univ i)

/-- Every coordinate distance is at most `farthestOfVec`. -/
theorem dist_le_farthestOfVec (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) (i : Fin k) :
    dist s₁ (x i) ≤ farthestOfVec s₁ hk x := by
  rw [farthestOfVec_eq_sup']
  exact Finset.le_sup' (f := fun j ↦ dist s₁ (x j)) (Finset.mem_univ i)

/-- `nearestOfVec` never exceeds `farthestOfVec`. -/
theorem nearestOfVec_le_farthestOfVec (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    nearestOfVec s₁ hk x ≤ farthestOfVec s₁ hk x :=
  (nearestOfVec_le_dist s₁ hk x ⟨0, hk⟩).trans (dist_le_farthestOfVec s₁ hk x ⟨0, hk⟩)

private lemma lt_nearestOfVec {s₁ : EuclideanSpace ℝ (Fin 2)} {k : ℕ} {hk : 0 < k}
    {x : Fin k → EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : ∀ i, r < dist s₁ (x i)) :
    r < nearestOfVec s₁ hk x := by
  rw [nearestOfVec_eq_inf']
  exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ h i

private lemma farthestOfVec_le {s₁ : EuclideanSpace ℝ (Fin 2)} {k : ℕ} {hk : 0 < k}
    {x : Fin k → EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : ∀ i, dist s₁ (x i) ≤ r) :
    farthestOfVec s₁ hk x ≤ r := by
  rw [farthestOfVec_eq_sup']
  exact Finset.sup'_le _ _ fun i _ ↦ h i

private lemma exists_dist_eq_nearestOfVec (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    ∃ i : Fin k, dist s₁ (x i) = nearestOfVec s₁ hk x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) (fun j ↦ dist s₁ (x j))
  rw [nearestOfVec_eq_inf']
  exact ⟨i, hi.symm⟩

private lemma exists_dist_eq_farthestOfVec (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k)
    (x : Fin k → EuclideanSpace ℝ (Fin 2)) :
    ∃ i : Fin k, dist s₁ (x i) = farthestOfVec s₁ hk x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) (fun j ↦ dist s₁ (x j))
  rw [farthestOfVec_eq_sup']
  exact ⟨i, hi.symm⟩

/-- `nearestDist` on `FadingDiskState` agrees with `nearestOfVec`. -/
theorem nearestDist_eq_nearestOfVec (s : FadingDiskState) (h : 0 < s.count) :
    nearestDist s h = nearestOfVec s.receiverPos h s.txPositions := by
  rw [nearestDist_def, nearestOfVec_eq_inf']
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    exact nearestDist_le_txDist s h i
  · exact Finset.inf'_le (f := fun i ↦ dist s.receiverPos (s.txPositions i))
      (Finset.mem_univ (nearestIdx s h))

/-- `farthestDist` on `FadingDiskState` agrees with `farthestOfVec`. -/
theorem farthestDist_eq_farthestOfVec (s : FadingDiskState) (h : 0 < s.count) :
    farthestDist s h = farthestOfVec s.receiverPos h s.txPositions := by
  rw [farthestDist_def, farthestOfVec_eq_sup']
  rfl

/-- Joint probability measure on $\mathbb{R} \times \mathbb{R}$ with density
`jointOrderStatCondPDF R k`. -/
def orderStatJointMeasure (R : ℝ) (k : ℕ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (jointOrderStatCondPDF R k p.1 p.2))

/-- Definitional equation for `orderStatJointMeasure`. -/
lemma orderStatJointMeasure_def (R : ℝ) (k : ℕ) :
    orderStatJointMeasure R k =
      (volume.prod volume).withDensity
        (fun p ↦ ENNReal.ofReal (jointOrderStatCondPDF R k p.1 p.2)) := rfl

/-- Measurability of `nearestOfVec s₁ hk` via `TauCeti.measurable_orderStatistic`. -/
theorem measurable_nearestOfVec (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k) :
    Measurable (nearestOfVec s₁ hk) :=
  (TauCeti.measurable_orderStatistic ⟨0, hk⟩).comp
    (measurable_pi_iff.mpr fun i ↦
      (continuous_const.dist continuous_id).measurable.comp (measurable_pi_apply i))

/-- Measurability of `farthestOfVec s₁ hk` via `TauCeti.measurable_orderStatistic`. -/
theorem measurable_farthestOfVec (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k) :
    Measurable (farthestOfVec s₁ hk) :=
  (TauCeti.measurable_orderStatistic ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).comp
    (measurable_pi_iff.mpr fun i ↦
      (continuous_const.dist continuous_id).measurable.comp (measurable_pi_apply i))

private lemma measurable_jointOrderStatCondPDF (R : ℝ) (k : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ jointOrderStatCondPDF R k p.1 p.2) := by
  by_cases hk : 2 ≤ k
  · have heq : (fun p : ℝ × ℝ ↦ jointOrderStatCondPDF R k p.1 p.2) =
        fun p : ℝ × ℝ ↦ if 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ R then
          (k : ℝ) * ((k : ℝ) - 1) * (4 * p.1 * p.2 * (p.2 ^ 2 - p.1 ^ 2) ^ (k - 2)) / R ^ (2 * k)
        else 0 := by
      ext p; simp [jointOrderStatCondPDF, hk]
    rw [heq]
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  · have heq : (fun p : ℝ × ℝ ↦ jointOrderStatCondPDF R k p.1 p.2) = fun _ ↦ 0 := by
      ext p; simp [jointOrderStatCondPDF, hk]
    rw [heq]
    exact measurable_const

private lemma integrable_jointOrderStatCondPDF_prod {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun p : ℝ × ℝ ↦ jointOrderStatCondPDF R k p.1 p.2) (volume.prod volume) := by
  let B : ℝ := (k : ℝ) * ((k : ℝ) - 1) * (4 * R * R * (R ^ 2) ^ (k - 2)) / R ^ (2 * k)
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hB : 0 ≤ B := by
    dsimp [B]
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hk1)
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hR.le) hR.le)
        (pow_nonneg (sq_nonneg R) _))) (pow_nonneg hR.le _)
  have hfin : (volume.prod volume) (Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) R) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  have hdom : Integrable ((Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) R).indicator (fun _ ↦ B))
      (volume.prod volume) :=
    (integrableOn_const (hs := hfin.ne)).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  refine hdom.mono' (measurable_jointOrderStatCondPDF R k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (jointOrderStatCondPDF_nonneg hR k p.1 p.2)]
  by_cases hp : p ∈ Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) R
  · rw [Set.indicator_of_mem hp, jointOrderStatCondPDF]
    split_ifs with h
    · rcases h with ⟨hr₁, h1K, hKR, _⟩
      have hrK : 0 ≤ p.2 := hr₁.trans h1K
      have hp1R : p.1 ≤ R := h1K.trans hKR
      have hdiff0 : 0 ≤ p.2 ^ 2 - p.1 ^ 2 := by nlinarith
      have hdiff : p.2 ^ 2 - p.1 ^ 2 ≤ R ^ 2 := by nlinarith
      have hpow : (p.2 ^ 2 - p.1 ^ 2) ^ (k - 2) ≤ (R ^ 2) ^ (k - 2) :=
        pow_le_pow_left₀ hdiff0 hdiff (k - 2)
      have h1 : 4 * p.1 * p.2 ≤ 4 * R * R := by nlinarith
      have hmul : 4 * p.1 * p.2 * (p.2 ^ 2 - p.1 ^ 2) ^ (k - 2) ≤
          4 * R * R * (R ^ 2) ^ (k - 2) :=
        mul_le_mul h1 hpow (pow_nonneg hdiff0 _) (by positivity)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmul (mul_nonneg (Nat.cast_nonneg k) hk1))
        (pow_nonneg hR.le _)
    · exact hB
  · rw [Set.indicator_of_notMem hp, jointOrderStatCondPDF, ite_eq_right]
    rintro ⟨hr₁, h1K, hKR, _⟩
    exact False.elim (hp ⟨⟨hr₁, h1K.trans hKR⟩, ⟨hr₁.trans h1K, hKR⟩⟩)

private lemma orderStatJointMeasure_quadrant {R x w : ℝ} (hR : 0 < R) (hx : 0 ≤ x)
    (hw : w ≤ R) {k : ℕ} (hk : 2 ≤ k) :
    (orderStatJointMeasure R k).real (Set.Ioi x ×ˢ Set.Iic w) =
      if x ≤ w then ((w ^ 2 - x ^ 2) / R ^ 2) ^ k else 0 := by
  have hint := integrable_jointOrderStatCondPDF_prod hR hk
  have hmeas : MeasurableSet (Set.Ioi x ×ˢ Set.Iic w) :=
    measurableSet_Ioi.prod measurableSet_Iic
  have hboch : (∫⁻ p in Set.Ioi x ×ˢ Set.Iic w,
      ENNReal.ofReal (jointOrderStatCondPDF R k p.1 p.2) ∂volume.prod volume).toReal =
      ∫ p in Set.Ioi x ×ˢ Set.Iic w, jointOrderStatCondPDF R k p.1 p.2 ∂volume.prod volume := by
    rw [← integral_eq_lintegral_of_nonneg_ae
      (μ := (volume.prod volume).restrict (Set.Ioi x ×ˢ Set.Iic w))
      (Filter.Eventually.of_forall fun p ↦ jointOrderStatCondPDF_nonneg hR k p.1 p.2)
      hint.aestronglyMeasurable.restrict]
  rw [measureReal_def, orderStatJointMeasure, withDensity_apply _ hmeas, hboch,
    ← integral_indicator hmeas, MeasureTheory.integral_prod _ (hint.indicator hmeas)]
  split_ifs with hxw
  · have houter : (∫ u₁ : ℝ, ∫ uK : ℝ,
        (Set.Ioi x ×ˢ Set.Iic w).indicator (fun p : ℝ × ℝ ↦ jointOrderStatCondPDF R k p.1 p.2)
          (u₁, uK)) =
        ∫ u₁ in x..w, ∫ uK in u₁..w, jointOrderStatCondPDF R k u₁ uK := by
      rw [intervalIntegral.integral_of_le hxw, ← integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u₁ ↦ ?_)
      by_cases hu₁ : u₁ ∈ Set.Ioc x w
      · dsimp only
        rw [Set.indicator_of_mem hu₁, intervalIntegral.integral_of_le hu₁.2,
          ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun uK ↦ ?_)
        by_cases huK : uK ∈ Set.Icc u₁ w
        · have hmem : (u₁, uK) ∈ Set.Ioi x ×ˢ Set.Iic w := ⟨hu₁.1, huK.2⟩
          dsimp only
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem huK]
        · dsimp only
          rw [Set.indicator_of_notMem huK]
          by_cases hmem : (u₁, uK) ∈ Set.Ioi x ×ˢ Set.Iic w
          · rw [Set.indicator_of_mem hmem]
            dsimp only
            have hlt : uK < u₁ := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at huK
              exact huK.resolve_right (not_lt.mpr hmem.2)
            rw [jointOrderStatCondPDF, ite_eq_right]
            rintro ⟨_, hle, _, _⟩
            exact False.elim (not_lt_of_ge hle hlt)
          · rw [Set.indicator_of_notMem hmem]
      · dsimp only
        rw [Set.indicator_of_notMem hu₁]
        have hzero : ∀ uK : ℝ, (Set.Ioi x ×ˢ Set.Iic w).indicator
            (fun p : ℝ × ℝ ↦ jointOrderStatCondPDF R k p.1 p.2) (u₁, uK) = 0 := by
          intro uK
          by_cases hmem : (u₁, uK) ∈ Set.Ioi x ×ˢ Set.Iic w
          · rw [Set.indicator_of_mem hmem]
            dsimp only
            have hwlt : w < u₁ := by
              rw [Set.mem_Ioc, not_and_or, not_le] at hu₁
              exact hu₁.resolve_left (not_not.mpr hmem.1)
            rw [jointOrderStatCondPDF, ite_eq_right]
            rintro ⟨_, hle, _, _⟩
            exact False.elim (not_lt_of_ge (hle.trans hmem.2) hwlt)
          · rw [Set.indicator_of_notMem hmem]
        simp_rw [hzero, integral_zero]
    rw [houter, integral_jointOrderStatCondPDF_triangle hx hxw hw hk]
  · push Not at hxw
    have hzero : ∀ p : ℝ × ℝ, (Set.Ioi x ×ˢ Set.Iic w).indicator
        (fun q : ℝ × ℝ ↦ jointOrderStatCondPDF R k q.1 q.2) p = 0 := by
      intro p
      by_cases hmem : p ∈ Set.Ioi x ×ˢ Set.Iic w
      · rw [Set.indicator_of_mem hmem]
        rw [jointOrderStatCondPDF, ite_eq_right]
        rintro ⟨_, hle, _, _⟩
        exact False.elim (not_lt_of_ge (hle.trans hmem.2) (hxw.trans hmem.1))
      · rw [Set.indicator_of_notMem hmem]
    simp_rw [hzero, integral_zero]

private lemma diskSampleMeasure_quadrant {R x w : ℝ} (hR : 0 < R) (hx : 0 ≤ x)
    (hw : w ≤ R) {k : ℕ} (hk : 2 ≤ k) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ((diskSampleMeasure s₁ R k).map
      (fun z ↦ (nearestOfVec s₁ (by omega) z, farthestOfVec s₁ (by omega) z))).real
      (Set.Ioi x ×ˢ Set.Iic w) =
      if x ≤ w then ((w ^ 2 - x ^ 2) / R ^ 2) ^ k else 0 := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ R) :=
    ProbabilityTheory.isProbabilityMeasure_uniformDiskMeasure s₁ hR
  let _ : IsProbabilityMeasure (diskSampleMeasure s₁ R k) :=
    isProbabilityMeasure_diskSampleMeasure hR s₁ k
  have hm : Measurable (fun z : Fin k → EuclideanSpace ℝ (Fin 2) ↦
      (nearestOfVec s₁ (by omega) z, farthestOfVec s₁ (by omega) z)) :=
    (measurable_nearestOfVec s₁ (by omega)).prodMk (measurable_farthestOfVec s₁ (by omega))
  have hmeas : MeasurableSet (Set.Ioi x ×ˢ Set.Iic w) :=
    measurableSet_Ioi.prod measurableSet_Iic
  rw [map_measureReal_apply hm hmeas]
  split_ifs with hxw
  · have hpre : (fun z : Fin k → EuclideanSpace ℝ (Fin 2) ↦
        (nearestOfVec s₁ (by omega) z, farthestOfVec s₁ (by omega) z)) ⁻¹'
        (Set.Ioi x ×ˢ Set.Iic w) =
        Set.pi Set.univ (fun _ : Fin k ↦ annulusSet s₁ x w) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Iic, Set.mem_pi,
        Set.mem_univ, forall_true_left, annulusSet_def, Set.mem_sdiff, Metric.mem_closedBall,
        dist_comm, not_le]
      constructor
      · rintro ⟨h1, h2⟩ i
        exact ⟨(dist_le_farthestOfVec s₁ (by omega) z i).trans h2,
          h1.trans_le (nearestOfVec_le_dist s₁ (by omega) z i)⟩
      · intro hi
        exact ⟨lt_nearestOfVec fun i ↦ (hi i).2, farthestOfVec_le fun i ↦ (hi i).1⟩
    rw [hpre, measureReal_def, diskSampleMeasure, Measure.pi_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def,
      uniformDiskMeasure_annulusSet hR hx hxw hw s₁]
  · push Not at hxw
    have hempty : (fun z : Fin k → EuclideanSpace ℝ (Fin 2) ↦
        (nearestOfVec s₁ (by omega) z, farthestOfVec s₁ (by omega) z)) ⁻¹'
        (Set.Ioi x ×ˢ Set.Iic w) = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and, not_le]
      intro h1
      exact hxw.trans (h1.trans_le (nearestOfVec_le_farthestOfVec s₁ (by omega) z))
    rw [hempty, measureReal_empty]

private lemma measureReal_Ioc_prod_Ioc_eq {m : Measure (ℝ × ℝ)} [IsFiniteMeasure m]
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    m.real (Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂) =
      m.real (Set.Ioi u₁ ×ˢ Set.Iic v₂) - m.real (Set.Ioi u₂ ×ˢ Set.Iic v₂) -
        m.real (Set.Ioi u₁ ×ˢ Set.Iic v₁) + m.real (Set.Ioi u₂ ×ˢ Set.Iic v₁) := by
  have h1 : ∀ w : ℝ, m.real (Set.Ioc u₁ u₂ ×ˢ Set.Iic w) =
      m.real (Set.Ioi u₁ ×ˢ Set.Iic w) - m.real (Set.Ioi u₂ ×ˢ Set.Iic w) := by
    intro w
    have hunion : (Set.Ioc u₁ u₂ ×ˢ Set.Iic w) ∪ (Set.Ioi u₂ ×ˢ Set.Iic w) =
        Set.Ioi u₁ ×ˢ Set.Iic w := by
      rw [← Set.union_prod, Set.Ioc_union_Ioi_eq_Ioi hu]
    have hdisj : Disjoint (Set.Ioc u₁ u₂ ×ˢ Set.Iic w) (Set.Ioi u₂ ×ˢ Set.Iic w) :=
      Set.disjoint_left.mpr fun p hp1 hp2 ↦ not_lt_of_ge hp1.1.2 hp2.1
    rw [← hunion, measureReal_union hdisj (measurableSet_Ioi.prod measurableSet_Iic)]
    ring
  have hunion2 : (Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂) ∪ (Set.Ioc u₁ u₂ ×ˢ Set.Iic v₁) =
      Set.Ioc u₁ u₂ ×ˢ Set.Iic v₂ := by
    rw [← Set.prod_union, Set.union_comm (Set.Ioc v₁ v₂), Set.Iic_union_Ioc_eq_Iic hv]
  have hdisj2 : Disjoint (Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂) (Set.Ioc u₁ u₂ ×ˢ Set.Iic v₁) :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ not_le_of_gt hp1.2.1 hp2.2
  have h2 : m.real (Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂) =
      m.real (Set.Ioc u₁ u₂ ×ˢ Set.Iic v₂) - m.real (Set.Ioc u₁ u₂ ×ˢ Set.Iic v₁) := by
    rw [← hunion2, measureReal_union hdisj2 (measurableSet_Ioc.prod measurableSet_Iic)]
    ring
  rw [h2, h1 v₂, h1 v₁]
  ring

private lemma eq_of_agree_on_Ioc_prod {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ {a b c d : ℝ}, a < b → c < d → μ (Set.Ioc a b ×ˢ Set.Ioc c d) =
      ν (Set.Ioc a b ×ˢ Set.Ioc c d)) : μ = ν := by
  have huniv_eq : ∀ {c d : ℝ}, c < d →
      μ (Set.univ ×ˢ Set.Ioc c d) = ν (Set.univ ×ˢ Set.Ioc c d) := by
    intro c d hcd
    have htop : (Set.univ ×ˢ Set.Ioc c d : Set (ℝ × ℝ)) =
        ⋃ n : ℕ, Set.Ioc (-(n + 1 : ℕ) : ℝ) (n + 1 : ℕ) ×ˢ Set.Ioc c d := by
      ext ⟨x, y⟩
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_iUnion]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        refine ⟨n, ⟨?_, ?_⟩, hy⟩
        · have : -(n : ℝ) < x := by linarith [neg_le_abs x]
          push_cast; linarith
        · have : x < (n : ℝ) := by linarith [le_abs_self x]
          push_cast; linarith
      · rintro ⟨n, _, hy⟩; exact hy
    have hmono : Monotone (fun n : ℕ ↦ Set.Ioc (-(n + 1 : ℕ) : ℝ) (n + 1 : ℕ) ×ˢ Set.Ioc c d) := by
      intro m n hmn
      refine Set.prod_mono (Set.Ioc_subset_Ioc ?_ ?_) Subset.rfl
      · exact neg_le_neg (Nat.cast_le.mpr (by omega))
      · exact Nat.cast_le.mpr (by omega)
    rw [htop, hmono.measure_iUnion, hmono.measure_iUnion]
    refine iSup_congr fun n ↦ h ?_ hcd
    have : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    linarith
  have hleft : ∀ {c d : ℝ}, c < d → ∀ {s : Set ℝ}, MeasurableSet s →
      μ (s ×ˢ Set.Ioc c d) = ν (s ×ˢ Set.Ioc c d) := by
    intro c d hcd
    let μ₁ : Measure ℝ := Measure.map Prod.fst (μ.restrict (Set.univ ×ˢ Set.Ioc c d))
    let ν₁ : Measure ℝ := Measure.map Prod.fst (ν.restrict (Set.univ ×ˢ Set.Ioc c d))
    let _ : IsFiniteMeasure μ₁ := by dsimp [μ₁]; infer_instance
    let _ : IsFiniteMeasure ν₁ := by dsimp [ν₁]; infer_instance
    have hinter : ∀ t : Set ℝ, (Prod.fst ⁻¹' t) ∩ (Set.univ ×ˢ Set.Ioc c d) =
        t ×ˢ Set.Ioc c d := by
      intro t; ext ⟨x, y⟩; simp
    have heq₁ : μ₁ = ν₁ := by
      refine Measure.ext_of_Ioc_finite μ₁ ν₁ ?_ fun a b hab ↦ ?_
      · dsimp [μ₁, ν₁]
        rw [Measure.map_apply measurable_fst MeasurableSet.univ,
          Measure.map_apply measurable_fst MeasurableSet.univ,
          Measure.restrict_apply (measurable_fst MeasurableSet.univ),
          Measure.restrict_apply (measurable_fst MeasurableSet.univ),
          hinter]
        exact huniv_eq hcd
      · dsimp [μ₁, ν₁]
        rw [Measure.map_apply measurable_fst measurableSet_Ioc,
          Measure.map_apply measurable_fst measurableSet_Ioc,
          Measure.restrict_apply (measurable_fst measurableSet_Ioc),
          Measure.restrict_apply (measurable_fst measurableSet_Ioc),
          hinter]
        exact h hab hcd
    intro s hs
    have hcongr := congrArg (fun m : Measure ℝ ↦ m s) heq₁
    dsimp [μ₁, ν₁] at hcongr
    rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs,
      Measure.restrict_apply (measurable_fst hs),
      Measure.restrict_apply (measurable_fst hs), hinter] at hcongr
    exact hcongr
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  let μ₂ : Measure ℝ := Measure.map Prod.snd (μ.restrict (s ×ˢ Set.univ))
  let ν₂ : Measure ℝ := Measure.map Prod.snd (ν.restrict (s ×ˢ Set.univ))
  let _ : IsFiniteMeasure μ₂ := by dsimp [μ₂]; infer_instance
  let _ : IsFiniteMeasure ν₂ := by dsimp [ν₂]; infer_instance
  have hinter : ∀ u : Set ℝ, (Prod.snd ⁻¹' u) ∩ (s ×ˢ Set.univ) = s ×ˢ u := by
    intro u; ext ⟨x, y⟩; simp [and_comm]
  have heq₂ : μ₂ = ν₂ := by
    refine Measure.ext_of_Ioc_finite μ₂ ν₂ ?_ fun c d hcd ↦ ?_
    · dsimp [μ₂, ν₂]
      rw [Measure.map_apply measurable_snd MeasurableSet.univ,
        Measure.map_apply measurable_snd MeasurableSet.univ,
        Measure.restrict_apply (measurable_snd MeasurableSet.univ),
        Measure.restrict_apply (measurable_snd MeasurableSet.univ), hinter]
      have htop : (s ×ˢ Set.univ : Set (ℝ × ℝ)) =
          ⋃ n : ℕ, s ×ˢ Set.Ioc (-(n + 1 : ℕ) : ℝ) (n + 1 : ℕ) := by
        ext ⟨x, y⟩
        simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_iUnion]
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_gt |y|
          refine ⟨n, hx, ?_, ?_⟩
          · have : -(n : ℝ) < y := by linarith [neg_le_abs y]
            push_cast; linarith
          · have : y < (n : ℝ) := by linarith [le_abs_self y]
            push_cast; linarith
        · rintro ⟨n, hx, _⟩; exact hx
      have hmono : Monotone (fun n : ℕ ↦ s ×ˢ Set.Ioc (-(n + 1 : ℕ) : ℝ) (n + 1 : ℕ)) := by
        intro m n hmn
        refine Set.prod_mono Subset.rfl (Set.Ioc_subset_Ioc ?_ ?_)
        · exact neg_le_neg (Nat.cast_le.mpr (by omega))
        · exact Nat.cast_le.mpr (by omega)
      rw [htop, hmono.measure_iUnion, hmono.measure_iUnion]
      refine iSup_congr fun n ↦ hleft ?_ hs
      have : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      linarith
    · dsimp [μ₂, ν₂]
      rw [Measure.map_apply measurable_snd measurableSet_Ioc,
        Measure.map_apply measurable_snd measurableSet_Ioc,
        Measure.restrict_apply (measurable_snd measurableSet_Ioc),
        Measure.restrict_apply (measurable_snd measurableSet_Ioc), hinter]
      exact hleft hcd hs
  have hcongr := congrArg (fun m : Measure ℝ ↦ m t) heq₂
  dsimp [μ₂, ν₂] at hcongr
  rw [Measure.map_apply measurable_snd ht, Measure.map_apply measurable_snd ht,
    Measure.restrict_apply (measurable_snd ht),
    Measure.restrict_apply (measurable_snd ht), hinter] at hcongr
  exact hcongr

/-- For $k \ge 2$ i.i.d. uniform transmitters in $\mathcal{B}(s_1, R)$, the joint distribution of
the nearest and farthest transmitter distances $(d_1, d_K)$ equals `orderStatJointMeasure R k`
with density `jointOrderStatCondPDF R k`. -/
theorem map_nearest_farthest_uniformDiskMeasure {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 2 ≤ k)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    (diskSampleMeasure s₁ R k).map
      (fun z ↦ (nearestOfVec s₁ (by omega) z, farthestOfVec s₁ (by omega) z)) =
      orderStatJointMeasure R k := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ R) :=
    ProbabilityTheory.isProbabilityMeasure_uniformDiskMeasure s₁ hR
  let _ : IsProbabilityMeasure (diskSampleMeasure s₁ R k) :=
    isProbabilityMeasure_diskSampleMeasure hR s₁ k
  let μ : Measure (ℝ × ℝ) := (diskSampleMeasure s₁ R k).map
    (fun z ↦ (nearestOfVec s₁ (by omega) z, farthestOfVec s₁ (by omega) z))
  let ν : Measure (ℝ × ℝ) := orderStatJointMeasure R k
  have hm : Measurable (fun z : Fin k → EuclideanSpace ℝ (Fin 2) ↦
      (nearestOfVec s₁ (by omega) z, farthestOfVec s₁ (by omega) z)) :=
    (measurable_nearestOfVec s₁ (by omega)).prodMk (measurable_farthestOfVec s₁ (by omega))
  let _ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hint := integrable_jointOrderStatCondPDF_prod hR hk
  let _ : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    dsimp [ν, orderStatJointMeasure]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hint.lintegral_lt_top
  have hμ_supp : μ (Set.Ioc 0 R ×ˢ Set.Ioc 0 R)ᶜ = 0 := by
    dsimp [μ]
    rw [Measure.map_apply hm (measurableSet_Ioc.prod measurableSet_Ioc).compl]
    have hae : ∀ᵐ z ∂diskSampleMeasure s₁ R k, ∀ i : Fin k,
        0 < dist s₁ (z i) ∧ dist s₁ (z i) ≤ R := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval (fun _ : Fin k ↦ uniformDiskMeasure s₁ R) i
        ).quasiMeasurePreserving.ae (ae_pos_and_le_uniformDiskMeasure hR s₁)
    refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hae)
    rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioc] at hz
    push Not at hz ⊢
    dsimp only at hz
    by_cases h1 : nearestOfVec s₁ (by omega) z ≤ 0
    · obtain ⟨i₀, hi₀⟩ := exists_dist_eq_nearestOfVec s₁ (by omega) z
      rw [← hi₀] at h1
      exact ⟨i₀, fun hpos ↦ False.elim (not_lt_of_ge h1 hpos)⟩
    · push Not at h1
      by_cases h2 : R < nearestOfVec s₁ (by omega) z
      · exact ⟨⟨0, by omega⟩,
          fun _ ↦ h2.trans_le (nearestOfVec_le_dist s₁ (by omega) z ⟨0, by omega⟩)⟩
      · push Not at h2
        have h3 : R < farthestOfVec s₁ (by omega) z :=
          (hz ⟨h1, h2⟩) (h1.trans_le (nearestOfVec_le_farthestOfVec s₁ (by omega) z))
        obtain ⟨i₀, hi₀⟩ := exists_dist_eq_farthestOfVec s₁ (by omega) z
        rw [← hi₀] at h3
        exact ⟨i₀, fun _ ↦ h3⟩
  have hν_supp : ν (Set.Ioc 0 R ×ˢ Set.Ioc 0 R)ᶜ = 0 := by
    dsimp [ν, orderStatJointMeasure]
    rw [withDensity_apply _ (measurableSet_Ioc.prod measurableSet_Ioc).compl]
    refine setLIntegral_eq_zero (measurableSet_Ioc.prod measurableSet_Ioc).compl fun p hp ↦ ?_
    have hp0 : jointOrderStatCondPDF R k p.1 p.2 = 0 := by
      by_cases hcond : 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ R ∧ 2 ≤ k
      · rcases hcond with ⟨hr₁, h1K, hKR, _⟩
        have hr1_le : p.1 ≤ 0 := by
          by_contra hpos
          push Not at hpos
          exact hp ⟨⟨hpos, h1K.trans hKR⟩, ⟨hpos.trans_le h1K, hKR⟩⟩
        have hr1_eq : p.1 = 0 := le_antisymm hr1_le hr₁
        simp [jointOrderStatCondPDF, hr1_eq]
      · rw [jointOrderStatCondPDF, ite_eq_right]
        exact fun h ↦ False.elim (hcond h)
    simp [hp0]
  refine eq_of_agree_on_Ioc_prod fun {a b c d} hab hcd ↦ ?_
  have hbox_eq : ∀ {m : Measure (ℝ × ℝ)}, [IsFiniteMeasure m] →
      m (Set.Ioc 0 R ×ˢ Set.Ioc 0 R)ᶜ = 0 →
      m (Set.Ioc a b ×ˢ Set.Ioc c d) =
        m ((Set.Ioc a b ×ˢ Set.Ioc c d) ∩ (Set.Ioc 0 R ×ˢ Set.Ioc 0 R)) := by
    intro m _ hsupp
    have hsplit : m (Set.Ioc a b ×ˢ Set.Ioc c d) =
        m ((Set.Ioc a b ×ˢ Set.Ioc c d) ∩ (Set.Ioc 0 R ×ˢ Set.Ioc 0 R)) +
          m ((Set.Ioc a b ×ˢ Set.Ioc c d) \ (Set.Ioc 0 R ×ˢ Set.Ioc 0 R)) :=
      (measure_inter_add_sdiff _ (measurableSet_Ioc.prod measurableSet_Ioc)).symm
    have hdiff0 : m ((Set.Ioc a b ×ˢ Set.Ioc c d) \ (Set.Ioc 0 R ×ˢ Set.Ioc 0 R)) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl _ _) hsupp
    rw [hsplit, hdiff0, add_zero]
  rw [hbox_eq hμ_supp, hbox_eq hν_supp]
  have hinter : (Set.Ioc a b ×ˢ Set.Ioc c d) ∩ (Set.Ioc 0 R ×ˢ Set.Ioc 0 R) =
      Set.Ioc (max a 0) (min b R) ×ˢ Set.Ioc (max c 0) (min d R) := by
    rw [Set.prod_inter_prod, Set.Ioc_inter_Ioc, Set.Ioc_inter_Ioc]
  rw [hinter]
  by_cases hne : max a 0 ≤ min b R ∧ max c 0 ≤ min d R
  · rcases hne with ⟨hu, hv⟩
    have hre : μ.real (Set.Ioc (max a 0) (min b R) ×ˢ Set.Ioc (max c 0) (min d R)) =
        ν.real (Set.Ioc (max a 0) (min b R) ×ˢ Set.Ioc (max c 0) (min d R)) := by
      rw [measureReal_Ioc_prod_Ioc_eq hu hv, measureReal_Ioc_prod_Ioc_eq hu hv]
      have hq : ∀ {x w : ℝ}, 0 ≤ x → w ≤ R →
          μ.real (Set.Ioi x ×ˢ Set.Iic w) = ν.real (Set.Ioi x ×ˢ Set.Iic w) := by
        intro x w hx hw
        dsimp [μ, ν]
        rw [diskSampleMeasure_quadrant hR hx hw hk s₁,
          orderStatJointMeasure_quadrant hR hx hw hk]
      rw [hq (le_max_right a 0) (min_le_right d R),
        hq ((le_max_right a 0).trans hu) (min_le_right d R),
        hq (le_max_right a 0) (hv.trans (min_le_right d R)),
        hq ((le_max_right a 0).trans hu) (hv.trans (min_le_right d R))]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
      ← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def, ← measureReal_def, hre]
  · rw [not_and_or, not_le, not_le] at hne
    rcases hne with h1 | h2
    · rw [Set.Ioc_eq_empty (not_lt.mpr h1.le), Set.empty_prod]; simp
    · rw [Set.Ioc_eq_empty (not_lt.mpr h2.le), Set.prod_empty]; simp

/-- Iterated integral evaluation of any bounded measurable function of $(d_1, d_K)$ over $k \ge 2$
i.i.d. uniform transmitters in $\mathcal{B}(s_1, R)$. -/
theorem integral_nearest_farthest_uniformDiskMeasure {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 2 ≤ k)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hbound : ∀ x y, |f x y| ≤ C) :
    ∫ z, f (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z)
        ∂diskSampleMeasure s₁ R k =
      ∫ r₁ in (0 : ℝ)..R, ∫ rK in r₁..R, f r₁ rK * jointOrderStatCondPDF R k r₁ rK := by
  let _ : IsProbabilityMeasure (diskSampleMeasure s₁ R k) :=
    isProbabilityMeasure_diskSampleMeasure hR s₁ k
  have hm : Measurable (fun z : Fin k → EuclideanSpace ℝ (Fin 2) ↦
      (nearestOfVec s₁ (by omega) z, farthestOfVec s₁ (by omega) z)) :=
    (measurable_nearestOfVec s₁ (by omega)).prodMk (measurable_farthestOfVec s₁ (by omega))
  have hint_pdf := integrable_jointOrderStatCondPDF_prod hR hk
  let _ : IsFiniteMeasure (orderStatJointMeasure R k) := by
    refine ⟨?_⟩
    dsimp [orderStatJointMeasure]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hint_pdf.lintegral_lt_top
  have hint_f : Integrable (Function.uncurry f) (orderStatJointMeasure R k) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, Function.uncurry_def]
        exact hbound p.1 p.2)
  have hint_map : Integrable (Function.uncurry f)
      ((diskSampleMeasure s₁ R k).map
        (fun z ↦ (nearestOfVec s₁ (by omega) z, farthestOfVec s₁ (by omega) z))) := by
    rwa [map_nearest_farthest_uniformDiskMeasure hR hk s₁]
  have hmap : ∫ z, f (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z)
      ∂diskSampleMeasure s₁ R k =
      ∫ p : ℝ × ℝ, Function.uncurry f p ∂orderStatJointMeasure R k := by
    have h1 := integral_map (μ := diskSampleMeasure s₁ R k) hm.aemeasurable
      hint_map.aestronglyMeasurable
    rw [map_nearest_farthest_uniformDiskMeasure hR hk s₁] at h1
    exact h1.symm
  rw [hmap, orderStatJointMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_jointOrderStatCondPDF R k).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      jointOrderStatCondPDF R k p.1 p.2 * Function.uncurry f p) (volume.prod volume) := by
    refine Integrable.mono' (hint_pdf.mul_const C)
      ((measurable_jointOrderStatCondPDF R k).mul hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jointOrderStatCondPDF_nonneg hR k p.1 p.2),
      Function.uncurry_def]
    exact mul_le_mul_of_nonneg_left (hbound p.1 p.2) (jointOrderStatCondPDF_nonneg hR k p.1 p.2)
  have hcongr_fn : (fun p : ℝ × ℝ ↦
      (ENNReal.ofReal (jointOrderStatCondPDF R k p.1 p.2)).toReal • Function.uncurry f p) =
      fun p : ℝ × ℝ ↦ jointOrderStatCondPDF R k p.1 p.2 * Function.uncurry f p := by
    ext p
    rw [ENNReal.toReal_ofReal (jointOrderStatCondPDF_nonneg hR k p.1 p.2), smul_eq_mul]
  rw [hcongr_fn, MeasureTheory.integral_prod _ hint_prod,
    intervalIntegral.integral_of_le hR.le, ← integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r₁ ↦ ?_)
  by_cases hr₁ : r₁ ∈ Set.Ioc 0 R
  · dsimp only
    rw [Set.indicator_of_mem hr₁, intervalIntegral.integral_of_le hr₁.2,
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun rK ↦ ?_)
    by_cases hrK : rK ∈ Set.Icc r₁ R
    · dsimp only
      rw [Set.indicator_of_mem hrK, Function.uncurry_apply_pair, mul_comm]
    · dsimp only
      rw [Set.indicator_of_notMem hrK, Function.uncurry_apply_pair,
        jointOrderStatCondPDF, ite_eq_right]
      · simp
      · rintro ⟨_, h1, h2, _⟩
        exact False.elim (hrK ⟨h1, h2⟩)
  · dsimp only
    rw [Set.indicator_of_notMem hr₁]
    have hzero : ∀ rK : ℝ, jointOrderStatCondPDF R k r₁ rK * Function.uncurry f (r₁, rK) = 0 := by
      intro rK
      by_cases hcond : 0 ≤ r₁ ∧ r₁ ≤ rK ∧ rK ≤ R ∧ 2 ≤ k
      · rcases hcond with ⟨h1, h2, h3, _⟩
        have hr1_le : r₁ ≤ 0 := by
          by_contra hpos; push Not at hpos; exact hr₁ ⟨hpos, h2.trans h3⟩
        have hr1_eq : r₁ = 0 := le_antisymm hr1_le h1
        simp [jointOrderStatCondPDF, hr1_eq]
      · rw [jointOrderStatCondPDF]
        split_ifs
        rw [zero_mul]
    simp_rw [hzero, integral_zero]

/-- Interval integral evaluation of any bounded measurable function of $d_1$ over $k \ge 2$
i.i.d. uniform transmitters in $\mathcal{B}(s_1, R)$. -/
theorem integral_nearest_uniformDiskMeasure {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 2 ≤ k)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hbound : ∀ x, |f x| ≤ C) :
    ∫ z, f (nearestOfVec s₁ (by omega) z) ∂diskSampleMeasure s₁ R k =
      ∫ r₁ in (0 : ℝ)..R, f r₁ * nearestDistCondGivenCountPDF R k r₁ := by
  rw [integral_nearest_farthest_uniformDiskMeasure hR hk s₁
    (f := fun r₁ _ ↦ f r₁) (hf.comp measurable_fst) (fun x _ ↦ hbound x)]
  refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
  rw [Set.uIcc_of_le hR.le] at hr₁
  rw [intervalIntegral.integral_const_mul,
    integral_rK_jointOrderStatCondPDF hr₁.1 hr₁.2 hk]

end Papers.arxiv_2501_10743
