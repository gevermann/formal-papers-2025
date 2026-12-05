module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhentao He, Chao Ji, Yifan Tao,
"Existence of normalized solutions to nonlinear Schrödinger equations on lattice graphs",
arXiv:2507.01591 (v1), https://arxiv.org/abs/2507.01591v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2507_01591/README.md. -/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2507_01591.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Nonlinearity Families and Monotonicity Errata Counterexamples

This module verifies the benchmark nonlinearity families from Section 1 of Zhentao He, Chao Ji,
and Yifan Tao, *Existence of normalized solutions to nonlinear Schrödinger equations on lattice
graphs* (`arXiv:2507.01591v1`), and provides compiling counterexamples for the literal union
interpretation of hypotheses `(f₂)` and `(f₆)` on $(-\infty, 0) \cup (0, +\infty)$.

## Main declarations

* `Papers.arxiv_2507_01591.powerNonlinearity`: $f(t) = |t|^{s - 2} t$, satisfying continuity,
  `(f₁)`, radial `(f₆)`
  and `(f₂)`, `(f₃)`, and `(f₄)` for $s > 2$, as well as the $L^2$-subcritical (`2 < s < 2 + 4/N`),
  $L^2$-critical (`s = 2 + 4/N`), and $L^2$-supercritical (`s > 2 + 4/N`) regimes at $0$.
* `Papers.arxiv_2507_01591.not_isUnionNonDecreasing_powerNonlinearity`,
  `Papers.arxiv_2507_01591.not_isUnionStrictlyIncreasing_powerNonlinearity`,
  `Papers.arxiv_2507_01591.potential_smul_lt_of_isUnionStrictlyIncreasing_neg_single`: compiling
  counterexamples
  showing that `powerNonlinearity s` fails the literal union `(f₂)`/`(f₆)` condition on
  $(-\infty, 0)$ and that literal `IsUnionStrictlyIncreasing` reverses the scaling inequality on
  negative single-site inputs.
* `Papers.arxiv_2507_01591.evenPowerNonlinearity`: $f(t) = |t|^{s - 1}$, witnessing joint
  consistency of `(f₁)`,
  literal union `(f₆)`/`(f₂)`, `(f₃)`, `(f₄)`, and `(f₅)`.
* `Papers.arxiv_2507_01591.combinedPowerNonlinearity_satisfies_f1_to_f4`,
  `Papers.arxiv_2507_01591.logPowerNonlinearity`,
  `Papers.arxiv_2507_01591.combinedLogPowerNonlinearity_satisfies_f1_to_f4`: combined pure-power
  nonlinearities
  $|t|^{s_1 - 2} t + |t|^{s_2 - 2} t$ and logarithmic combined-power nonlinearities
  $|t|^{s_1 - 2} t + |t|^{s_2 - 2} t \ln(1 + |t|)$ ($s_1, s_2 > 2$).
* `Papers.arxiv_2507_01591.combinedPowerNonlinearity_subcritical`,
  `Papers.arxiv_2507_01591.competingPowerNonlinearity_subcritical`,
  `Papers.arxiv_2507_01591.not_isRayNonDecreasing_competingPowerNonlinearity`,
  `Papers.arxiv_2507_01591.not_isUnionNonDecreasing_competingPowerNonlinearity`: $L^2$-subcritical
  combined-power
  families $|t|^{s_1 - 2} t \pm |t|^{s_2 - 2} t$ ($2 < s_1 < 2 + 4/N$, $s_2 > s_1$), together with
  proofs that the competing nonlinearity $|t|^{s_1 - 2} t - |t|^{s_2 - 2} t$ fails both radial and
  literal union `(f₂)` monotonicity.
* `Papers.arxiv_2507_01591.expNonlinearity`: exponential nonlinearity $(e^{|t|} - |t| -
  1)\,\mathrm{sgn}(t)$,
  satisfying continuity, `(f₁)`, radial `(f₆)`/`(f₂)`, `(f₃)`, and `(f₄)`.

## Source correspondence

Corresponds to `arXiv:2507.01591v1`, Section 1 (lines 232–237, 301, 305, 312–318, and 350–352)
and Lemma 3.5(iii) (line 719).

## Formalization Notes

* **Statement discrepancy in `(f₂)` and `(f₆)` (`arXiv:2507.01591v1`,
  Section 1, lines 301 & 305; Lemma 3.5(iii), line 719)**: Formalized via
  `Papers.arxiv_2507_01591.not_isUnionNonDecreasing_powerNonlinearity`,
  `Papers.arxiv_2507_01591.not_isUnionStrictlyIncreasing_powerNonlinearity`, and
  `Papers.arxiv_2507_01591.potential_smul_lt_of_isUnionStrictlyIncreasing_neg_single`.-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped NNReal

namespace Papers.arxiv_2507_01591

open LatticeSobolev

section BenchmarkNonlinearities

/-- Standard pure-power nonlinearity $f(t) = |t|^{s - 2} t$ for exponent $s \in \mathbb{R}$. -/
def powerNonlinearity (s : ℝ) (t : ℝ) : ℝ :=
  |t| ^ (s - 2) * t

theorem powerNonlinearity_def (s t : ℝ) :
    powerNonlinearity s t = |t| ^ (s - 2) * t :=
  rfl

@[simp, grind =]
theorem powerNonlinearity_apply (s t : ℝ) :
    powerNonlinearity s t = |t| ^ (s - 2) * t :=
  rfl

/-- `powerNonlinearity s` vanishes at $0$ for every exponent $s \in \mathbb{R}$. -/
theorem powerNonlinearity_zero (s : ℝ) : powerNonlinearity s 0 = 0 := by
  simp

/-- `powerNonlinearity s` is odd for every $s \in \mathbb{R}$. -/
theorem odd_powerNonlinearity (s : ℝ) : Function.Odd (powerNonlinearity s) := by
  intro t
  simp

/-- `powerNonlinearity s` is continuous whenever $s > 2$. -/
theorem continuous_powerNonlinearity {s : ℝ} (hs : 2 < s) :
    Continuous (powerNonlinearity s) :=
  ((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hs).le).mul continuous_id)

/-- Explicit primitive $F(t) = |t|^s / s$ for $f(t) = |t|^{s - 2} t$ with $s > 2$. -/
@[simp, grind =]
theorem potential_powerNonlinearity {s : ℝ} (hs : 2 < s) (t : ℝ) :
    potential (powerNonlinearity s) t = |t| ^ s / s := by
  have hs_pos : 0 < s := by linarith
  have hs_ge1 : 1 ≤ s := by linarith
  have hderiv_nonneg : ∀ r : ℝ, 0 ≤ r →
      HasDerivAt (fun x : ℝ ↦ x ^ s / s) (r ^ (s - 2) * r) r := by
    intro r hr
    have h1 := (Real.hasDerivAt_rpow_const (Or.inr hs_ge1) (x := r)).div_const s
    have hval : s * r ^ (s - 1) / s = r ^ (s - 2) * r := by
      rcases hr.eq_or_lt with rfl | hr_pos
      · have hs1 : s - 1 ≠ 0 := by linarith
        simp [Real.zero_rpow hs1]
      · rw [mul_div_cancel_left₀ _ hs_pos.ne']
        have hr_eq : r ^ (s - 1) = r ^ (s - 2) * r := by
          rw [← Real.rpow_add_one hr_pos.ne']
          congr 1
          ring
        exact hr_eq
    rwa [hval] at h1
  have hpot_nonneg : ∀ r : ℝ, 0 ≤ r → potential (powerNonlinearity s) r = r ^ s / s := by
    intro r hr
    have hderiv_on : ∀ τ ∈ Set.uIcc 0 r,
        HasDerivAt (fun x : ℝ ↦ x ^ s / s) (powerNonlinearity s τ) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le hr] at hτ
      simpa [powerNonlinearity_def, abs_of_nonneg hτ.1] using hderiv_nonneg τ hτ.1
    rw [potential_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on
        ((continuous_powerNonlinearity hs).intervalIntegrable 0 r)]
    simp [Real.zero_rpow hs_pos.ne']
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hpot_nonneg t ht
  · have heven : potential (powerNonlinearity s) t = potential (powerNonlinearity s) |t| :=
      (potential_abs_eq_of_odd (odd_powerNonlinearity s) t).symm
    rw [heven]
    exact hpot_nonneg |t| (abs_nonneg t)

/-- `powerNonlinearity s` satisfies `IsZeroTangent` for every $s > 2$. -/
theorem isZeroTangent_powerNonlinearity {s : ℝ} (hs : 2 < s) :
    IsZeroTangent (powerNonlinearity s) := by
  rw [isZeroTangent_iff]
  have hs2 : 0 < s - 2 := sub_pos.mpr hs
  have htend : Tendsto (fun t : ℝ ↦ |t| ^ (s - 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ |t| ^ (s - 2)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hs2.le
    have h0 : |(0 : ℝ)| ^ (s - 2) = (0 : ℝ) := by simp [Real.zero_rpow hs2.ne']
    have ht : Tendsto (fun t : ℝ ↦ |t| ^ (s - 2)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have ht0 := (hc.continuousAt (x := (0 : ℝ))).tendsto
      rwa [h0] at ht0
    exact ht.mono_left nhdsWithin_le_nhds
  refine htend.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
  simp [mul_div_cancel_right₀ _ ht]

/-- `powerNonlinearity s` satisfies `IsRayStrictlyIncreasing` for every $s > 2$. -/
theorem isRayStrictlyIncreasing_powerNonlinearity {s : ℝ} (hs : 2 < s) :
    IsRayStrictlyIncreasing (powerNonlinearity s) := by
  have hs_pos : 0 < s := by linarith
  have hs2 : 0 < s - 2 := sub_pos.mpr hs
  have hformula : ∀ t : ℝ, t ≠ 0 →
      potential (powerNonlinearity s) t / t ^ 2 = |t| ^ (s - 2) / s := by
    intro t ht
    rw [potential_powerNonlinearity hs]
    have hsplit : |t| ^ s = |t| ^ (s - 2) * |t| ^ (2 : ℝ) := by
      rw [← Real.rpow_add (abs_pos.mpr ht)]
      congr 1
      ring
    rw [hsplit, Real.rpow_two, sq_abs]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp [ht2, hs_pos.ne']
  rw [isRayStrictlyIncreasing_iff]
  refine ⟨fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_, fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_⟩
  · change potential (powerNonlinearity s) t₂ / t₂ ^ 2 <
        potential (powerNonlinearity s) t₁ / t₁ ^ 2
    rw [hformula t₁ (Set.mem_Iio.mp ht₁).ne, hformula t₂ (Set.mem_Iio.mp ht₂).ne]
    refine div_lt_div_of_pos_right ?_ hs_pos
    exact Real.rpow_lt_rpow (abs_nonneg t₂)
      (by rw [abs_of_neg ht₂, abs_of_neg ht₁]; linarith) hs2
  · change potential (powerNonlinearity s) t₁ / t₁ ^ 2 <
        potential (powerNonlinearity s) t₂ / t₂ ^ 2
    rw [hformula t₁ (Set.mem_Ioi.mp ht₁).ne', hformula t₂ (Set.mem_Ioi.mp ht₂).ne']
    refine div_lt_div_of_pos_right ?_ hs_pos
    exact Real.rpow_lt_rpow (abs_nonneg t₁)
      (by rw [abs_of_pos ht₁, abs_of_pos ht₂]; exact hlt) hs2

/-- `powerNonlinearity s` satisfies `IsRayNonDecreasing` for every $s > 2$. -/
theorem isRayNonDecreasing_powerNonlinearity {s : ℝ} (hs : 2 < s) :
    IsRayNonDecreasing (powerNonlinearity s) :=
  (isRayStrictlyIncreasing_powerNonlinearity hs).isRayNonDecreasing

/-- `powerNonlinearity s` satisfies `IsPotentialAbsMajorized` for every $s \in \mathbb{R}$. -/
theorem isPotentialAbsMajorized_powerNonlinearity (s : ℝ) :
    IsPotentialAbsMajorized (powerNonlinearity s) :=
  IsPotentialAbsMajorized.of_odd (odd_powerNonlinearity s)

/-- `powerNonlinearity s` satisfies `ExistsSupercriticalPoint N` in every dimension $N$ when
$s > 2$. -/
theorem existsSupercriticalPoint_powerNonlinearity (N : ℕ) {s : ℝ} (hs : 2 < s) :
    ExistsSupercriticalPoint N (powerNonlinearity s) := by
  refine existsSupercriticalPoint_of_tendsto_atTop N ?_
  have hs_pos : 0 < s := by linarith
  have hs2 : 0 < s - 2 := sub_pos.mpr hs
  have htend : Tendsto (fun t : ℝ ↦ t ^ (s - 2) / s) atTop atTop :=
    (tendsto_rpow_atTop hs2).atTop_div_const hs_pos
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [potential_powerNonlinearity hs, abs_of_pos ht]
  have hsplit : t ^ s = t ^ (s - 2) * t ^ (2 : ℝ) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [hsplit, Real.rpow_two]
  have ht2 : t ^ 2 ≠ 0 := (sq_pos_of_pos ht).ne'
  field_simp [ht2, hs_pos.ne']

/-- For $2 < s < 2 + 4/N$ ($N \ge 1$), `powerNonlinearity s` is $L^2$-subcritical at $0$
(`IsL2SubcriticalNonlinearity`). -/
theorem isL2SubcriticalNonlinearity_powerNonlinearity {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs2 : 2 < s) (hs_lt : s < 2 + (4 : ℝ) / (N : ℝ)) :
    IsL2SubcriticalNonlinearity N (powerNonlinearity s) := by
  have _ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs_pos : 0 < s := by linarith
  have hexp : 0 < (2 + (4 : ℝ) / (N : ℝ)) - s := sub_pos.mpr hs_lt
  have htend_inv : Tendsto (fun t : ℝ ↦ |t| ^ ((2 + (4 : ℝ) / (N : ℝ)) - s)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ |t| ^ ((2 + (4 : ℝ) / (N : ℝ)) - s)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hexp.le
    have h0 : |(0 : ℝ)| ^ ((2 + (4 : ℝ) / (N : ℝ)) - s) = (0 : ℝ) := by
      simp [Real.zero_rpow hexp.ne']
    have ht : Tendsto (fun t : ℝ ↦ |t| ^ ((2 + (4 : ℝ) / (N : ℝ)) - s))
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have ht0 := (hc.continuousAt (x := (0 : ℝ))).tendsto
      rwa [h0] at ht0
    exact ht.mono_left nhdsWithin_le_nhds
  have htend_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      0 < |t| ^ ((2 + (4 : ℝ) / (N : ℝ)) - s) :=
    eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦
      Real.rpow_pos_of_pos (abs_pos.mpr ht) _
  have htend_atTop :
      Tendsto (fun t : ℝ ↦ (|t| ^ ((2 + (4 : ℝ) / (N : ℝ)) - s))⁻¹ / s) (𝓝[≠] 0) atTop := by
    have hcomp := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_inv htend_pos)
    exact hcomp.atTop_div_const hs_pos
  rw [isL2SubcriticalNonlinearity_iff, hasInfiniteCriticalRatioAtZero_iff]
  refine htend_atTop.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
  change (|t| ^ (2 + (4 : ℝ) / (N : ℝ) - s))⁻¹ / s =
      potential (powerNonlinearity s) t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))
  rw [potential_powerNonlinearity hs2]
  have habs_pos : 0 < |t| := abs_pos.mpr ht
  rw [Real.rpow_sub habs_pos]
  have h1 : (0 : ℝ) < |t| ^ (2 + (4 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos habs_pos _
  have h2 : (0 : ℝ) < |t| ^ s := Real.rpow_pos_of_pos habs_pos _
  field_simp [h1.ne', h2.ne', hs_pos.ne']

/-- For $s = 2 + 4/N$ ($N \ge 1$), `powerNonlinearity s` is $L^2$-critical at $0$. -/
theorem isL2CriticalNonlinearity_powerNonlinearity {N : ℕ} (hN : 1 ≤ N) :
    IsL2CriticalNonlinearity N (powerNonlinearity (2 + (4 : ℝ) / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let s : ℝ := 2 + (4 : ℝ) / (N : ℝ)
  have hs2 : 2 < s := by
    have h4 : 0 < (4 : ℝ) / (N : ℝ) := by positivity
    linarith
  have hs_pos : 0 < s := by linarith
  have hratio : ∀ t : ℝ, t ≠ 0 →
      potential (powerNonlinearity s) t / |t| ^ (2 + (4 : ℝ) / (N : ℝ)) = 1 / s := by
    intro t ht
    rw [potential_powerNonlinearity hs2]
    have hpow_ne : |t| ^ s ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr ht) s).ne'
    change (|t| ^ s / s) / |t| ^ s = 1 / s
    field_simp [hpow_ne, hs_pos.ne']
  refine ⟨⟨1 / s, div_pos zero_lt_one hs_pos, 1, zero_lt_one, fun t ht0 _ ↦ ?_⟩, ?_⟩
  · rw [hratio t (abs_pos.mp ht0)]
  · intro htend
    have hconst : Tendsto (fun _ : ℝ ↦ (1 / s : ℝ)) (𝓝[≠] 0) (𝓝 (1 / s)) := tendsto_const_nhds
    have htend' : Tendsto (fun _ : ℝ ↦ (1 / s : ℝ)) (𝓝[≠] 0) (𝓝 0) :=
      htend.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ hratio t ht)
    have h0 : (1 / s : ℝ) = 0 := tendsto_nhds_unique hconst htend'
    have hpos : (0 : ℝ) < 1 / s := div_pos zero_lt_one hs_pos
    linarith

/-- For $s > 2 + 4/N$ ($N \ge 1$), `powerNonlinearity s` is $L^2$-supercritical at $0$
(`IsL2SupercriticalNonlinearity`). -/
theorem isL2SupercriticalNonlinearity_powerNonlinearity {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs_gt : 2 + (4 : ℝ) / (N : ℝ) < s) :
    IsL2SupercriticalNonlinearity N (powerNonlinearity s) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h4 : 0 < (4 : ℝ) / (N : ℝ) := by positivity
  have hs2 : 2 < s := by linarith
  have hs_pos : 0 < s := by linarith
  have hexp : 0 < s - (2 + (4 : ℝ) / (N : ℝ)) := sub_pos.mpr hs_gt
  have htend : Tendsto (fun t : ℝ ↦ |t| ^ (s - (2 + (4 : ℝ) / (N : ℝ))) / s) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ |t| ^ (s - (2 + (4 : ℝ) / (N : ℝ))) / s) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hexp.le).div_const s
    have h0 : |(0 : ℝ)| ^ (s - (2 + (4 : ℝ) / (N : ℝ))) / s = (0 : ℝ) := by
      simp [Real.zero_rpow hexp.ne']
    have ht : Tendsto (fun t : ℝ ↦ |t| ^ (s - (2 + (4 : ℝ) / (N : ℝ))) / s)
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have ht0 := (hc.continuousAt (x := (0 : ℝ))).tendsto
      rwa [h0] at ht0
    exact ht.mono_left nhdsWithin_le_nhds
  rw [isL2SupercriticalNonlinearity_iff]
  refine htend.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
  change |t| ^ (s - (2 + (4 : ℝ) / (N : ℝ))) / s =
      potential (powerNonlinearity s) t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))
  rw [potential_powerNonlinearity hs2]
  have habs_pos : 0 < |t| := abs_pos.mpr ht
  rw [Real.rpow_sub habs_pos]
  have h1 : (0 : ℝ) < |t| ^ (2 + (4 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos habs_pos _
  field_simp [h1.ne', hs_pos.ne']

/-- **Counterexample to union monotonicity for odd power nonlinearities**: for every $s > 2$, the
power nonlinearity $f(t) = |t|^{s-2}t$ fails `IsUnionNonDecreasing` (and hence fails
`IsUnionStrictlyIncreasing`) on $(-\infty, 0) \cup (0, +\infty)$, because $F(t)/t^2 = |t|^{s-2}/s$
satisfies $F(-2)/(-2)^2 > F(-1)/(-1)^2$. -/
theorem not_isUnionNonDecreasing_powerNonlinearity {s : ℝ} (hs : 2 < s) :
    ¬ IsUnionNonDecreasing (powerNonlinearity s) := by
  intro hmono
  have h1 : (-2 : ℝ) ∈ Set.Iio 0 ∪ Set.Ioi 0 := Or.inl (by norm_num)
  have h2 : (-1 : ℝ) ∈ Set.Iio 0 ∪ Set.Ioi 0 := Or.inl (by norm_num)
  have hle : potential (powerNonlinearity s) (-2) / (-2) ^ 2 ≤
      potential (powerNonlinearity s) (-1) / (-1) ^ 2 :=
    hmono h1 h2 (by norm_num : (-2 : ℝ) ≤ -1)
  rw [potential_powerNonlinearity hs, potential_powerNonlinearity hs] at hle
  norm_num at hle
  have hs_pos : 0 < s := by linarith
  have hs2 : 0 < s - 2 := sub_pos.mpr hs
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (s - 2) := Real.one_lt_rpow (by norm_num) hs2
  have h2s : (2 : ℝ) ^ s = (2 : ℝ) ^ (s - 2) * (4 : ℝ) := by
    have hadd : (2 : ℝ) ^ s = (2 : ℝ) ^ (s - 2) * (2 : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [hadd, Real.rpow_two]
    norm_num
  rw [h2s] at hle
  have hle' : (2 : ℝ) ^ (s - 2) ≤ 1 := by
    field_simp [hs_pos.ne'] at hle
    exact hle
  linarith

/-- For every $s > 2$, `powerNonlinearity s` fails `IsUnionStrictlyIncreasing`. -/
theorem not_isUnionStrictlyIncreasing_powerNonlinearity {s : ℝ} (hs : 2 < s) :
    ¬ IsUnionStrictlyIncreasing (powerNonlinearity s) :=
  fun h ↦ not_isUnionNonDecreasing_powerNonlinearity hs h.isUnionNonDecreasing

/-- **Scaling reversal on negative single-site inputs**: under `IsUnionStrictlyIncreasing f`,
for $u = -\sqrt{m}\,\delta_0 \in S_m$ with $0 < m < m^*$, the scaled value
$F(\sqrt{m^*/m}\,u(0))$ is strictly *smaller* than $(m^*/m)\,F(u(0))$. -/
theorem potential_smul_lt_of_isUnionStrictlyIncreasing_neg_single {N : ℕ} {f : ℝ → ℝ}
    (hf6 : IsUnionStrictlyIncreasing f) {m mStar : ℝ} (hm : 0 < m) (hmStar : m < mStar) :
    let u : LatticeH1 N := -(Real.sqrt m) • LatticeH1.single N 0 1
    u ∈ massSphere N m ∧
      potential f (Real.sqrt (mStar / m) * u 0) < (mStar / m) * potential f (u 0) := by
  intro u
  have hu_sphere : u ∈ massSphere N m := by
    rw [mem_massSphere_iff]
    have hu_eq : u = LatticeH1.single N 0 (-Real.sqrt m) := by
      ext x
      simp only [u, LatticeH1.smul_apply, LatticeH1.single_apply]
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · simp [hx]
    rw [hu_eq]
    have heq := single_mem_massSphere (N := N) (0 : Fin N → ℤ) (-Real.sqrt m)
    rw [mem_massSphere_iff] at heq
    simpa [neg_sq, Real.sq_sqrt hm.le] using heq
  refine ⟨hu_sphere, ?_⟩
  have hu0 : u 0 = -Real.sqrt m := by simp [u]
  have hθ_gt : 1 < Real.sqrt (mStar / m) := by
    have hdiv : 1 < mStar / m := (one_lt_div hm).mpr hmStar
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hdiv
  have hu0_neg : u 0 < 0 := by
    rw [hu0]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr hm)
  have hscaled_lt : Real.sqrt (mStar / m) * u 0 < u 0 := by nlinarith
  have hscaled_neg : Real.sqrt (mStar / m) * u 0 < 0 := hscaled_lt.trans hu0_neg
  have hmono_lt : potential f (Real.sqrt (mStar / m) * u 0) / (Real.sqrt (mStar / m) * u 0) ^ 2 <
      potential f (u 0) / (u 0) ^ 2 :=
    hf6 (Or.inl hscaled_neg) (Or.inl hu0_neg) hscaled_lt
  have hsq_pos : 0 < (Real.sqrt (mStar / m) * u 0) ^ 2 := sq_pos_of_neg hscaled_neg
  have hlt := (div_lt_iff₀ hsq_pos).mp hmono_lt
  have hmul_eq : (potential f (u 0) / (u 0) ^ 2) * (Real.sqrt (mStar / m) * u 0) ^ 2 =
      (mStar / m) * potential f (u 0) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hm.trans hmStar).le hm.le)]
    have hu0_ne : u 0 ≠ 0 := hu0_neg.ne
    field_simp [hu0_ne]
  rwa [hmul_eq] at hlt

/-- Even pure-power nonlinearity $f(t) = |t|^{s - 1}$ with primitive
$F(t) = \mathrm{sgn}(t)\,|t|^s / s$, whose ratio $F(t)/t^2$ is strictly increasing across
$(-\infty, 0) \cup (0, +\infty)$ for $s > 2$. -/
def evenPowerNonlinearity (s : ℝ) (t : ℝ) : ℝ :=
  |t| ^ (s - 1)

theorem evenPowerNonlinearity_def (s t : ℝ) :
    evenPowerNonlinearity s t = |t| ^ (s - 1) :=
  rfl

@[simp, grind =]
theorem evenPowerNonlinearity_apply (s t : ℝ) :
    evenPowerNonlinearity s t = |t| ^ (s - 1) :=
  rfl

/-- `evenPowerNonlinearity s` is continuous whenever $s > 2$. -/
theorem continuous_evenPowerNonlinearity {s : ℝ} (hs : 2 < s) :
    Continuous (evenPowerNonlinearity s) :=
  continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)

/-- `evenPowerNonlinearity s` satisfies `IsZeroTangent` for every $s > 2$. -/
theorem isZeroTangent_evenPowerNonlinearity {s : ℝ} (hs : 2 < s) :
    IsZeroTangent (evenPowerNonlinearity s) := by
  rw [isZeroTangent_iff]
  have hs2 : 0 < s - 2 := sub_pos.mpr hs
  have htend : Tendsto (fun t : ℝ ↦ |t| ^ (s - 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ |t| ^ (s - 2)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hs2.le
    have h0 : |(0 : ℝ)| ^ (s - 2) = (0 : ℝ) := by simp [Real.zero_rpow hs2.ne']
    have ht : Tendsto (fun t : ℝ ↦ |t| ^ (s - 2)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have ht0 := (hc.continuousAt (x := (0 : ℝ))).tendsto
      rwa [h0] at ht0
    exact ht.mono_left nhdsWithin_le_nhds
  have hnorm : Tendsto (fun t : ℝ ↦ ‖evenPowerNonlinearity s t / t‖) (𝓝[≠] 0) (𝓝 0) := by
    refine htend.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
    change |t| ^ (s - 2) = ‖evenPowerNonlinearity s t / t‖
    rw [Real.norm_eq_abs, abs_div, evenPowerNonlinearity_def,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    have habs_pos : 0 < |t| := abs_pos.mpr ht
    have hsplit : |t| ^ (s - 1) = |t| ^ (s - 2) * |t| := by
      rw [← Real.rpow_add_one habs_pos.ne']
      congr 1
      ring
    rw [hsplit, mul_div_cancel_right₀ _ habs_pos.ne']
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Explicit primitive $F(t) = \mathrm{sgn}(t)\,|t|^s / s$ for `evenPowerNonlinearity s`
($s > 2$). -/
@[simp, grind =]
theorem potential_evenPowerNonlinearity {s : ℝ} (hs : 2 < s) (t : ℝ) :
    potential (evenPowerNonlinearity s) t = Real.sign t * |t| ^ s / s := by
  have hs_pos : 0 < s := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht]
    have hpot : potential (evenPowerNonlinearity s) (-t) = (-t) ^ s / s := by
      have hderiv_on : ∀ τ ∈ Set.uIcc 0 (-t),
          HasDerivAt (fun x : ℝ ↦ x ^ s / s) (evenPowerNonlinearity s τ) τ := by
        intro τ hτ
        rw [Set.uIcc_of_le (neg_pos.mpr ht).le] at hτ
        have h1 := (Real.hasDerivAt_rpow_const (Or.inr (by linarith : 1 ≤ s)) (x := τ)).div_const s
        simpa [evenPowerNonlinearity_def, abs_of_nonneg hτ.1, hs_pos.ne'] using h1
      rw [potential_def,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on
          ((continuous_evenPowerNonlinearity hs).intervalIntegrable 0 (-t))]
      simp [Real.zero_rpow hs_pos.ne']
    have heven : Function.Even (evenPowerNonlinearity s) := fun x ↦ by simp
    have hcomp : potential (evenPowerNonlinearity s) t =
        -potential (evenPowerNonlinearity s) (-t) := by
      have hc : (∫ τ in (0 : ℝ)..(-t), evenPowerNonlinearity s (-τ)) =
          ∫ τ in t..(0 : ℝ), evenPowerNonlinearity s τ := by
        have hc0 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -t)
          (evenPowerNonlinearity s)
        simpa [neg_zero, neg_neg] using hc0
      have hev_eq : (fun τ ↦ evenPowerNonlinearity s (-τ)) = evenPowerNonlinearity s :=
        funext fun τ ↦ heven τ
      rw [hev_eq] at hc
      rw [potential_def, potential_def, hc, intervalIntegral.integral_symm]
    rw [hcomp, hpot, abs_of_neg ht]
    ring
  · simp
  · rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]
    have hderiv_on : ∀ τ ∈ Set.uIcc 0 t,
        HasDerivAt (fun x : ℝ ↦ x ^ s / s) (evenPowerNonlinearity s τ) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le ht.le] at hτ
      have h1 := (Real.hasDerivAt_rpow_const (Or.inr (by linarith : 1 ≤ s)) (x := τ)).div_const s
      simpa [evenPowerNonlinearity_def, abs_of_nonneg hτ.1, hs_pos.ne'] using h1
    rw [potential_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on
        ((continuous_evenPowerNonlinearity hs).intervalIntegrable 0 t)]
    simp [Real.zero_rpow hs_pos.ne']

/-- `evenPowerNonlinearity s` satisfies the literal union condition `IsUnionStrictlyIncreasing`
for every $s > 2$. -/
theorem isUnionStrictlyIncreasing_evenPowerNonlinearity {s : ℝ} (hs : 2 < s) :
    IsUnionStrictlyIncreasing (evenPowerNonlinearity s) := by
  have hs_pos : 0 < s := by linarith
  have hs2 : 0 < s - 2 := sub_pos.mpr hs
  have hformula : ∀ t : ℝ, t ≠ 0 →
      potential (evenPowerNonlinearity s) t / t ^ 2 = Real.sign t * |t| ^ (s - 2) / s := by
    intro t ht
    rw [potential_evenPowerNonlinearity hs]
    have hsplit : |t| ^ s = |t| ^ (s - 2) * |t| ^ (2 : ℝ) := by
      rw [← Real.rpow_add (abs_pos.mpr ht)]
      congr 1
      ring
    rw [hsplit, Real.rpow_two, sq_abs]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp [ht2, hs_pos.ne']
  rw [isUnionStrictlyIncreasing_iff]
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁_ne : t₁ ≠ 0 := by
    rcases ht₁ with h | h
    · exact (Set.mem_Iio.mp h).ne
    · exact (Set.mem_Ioi.mp h).ne'
  have ht₂_ne : t₂ ≠ 0 := by
    rcases ht₂ with h | h
    · exact (Set.mem_Iio.mp h).ne
    · exact (Set.mem_Ioi.mp h).ne'
  change potential (evenPowerNonlinearity s) t₁ / t₁ ^ 2 <
      potential (evenPowerNonlinearity s) t₂ / t₂ ^ 2
  rw [hformula t₁ ht₁_ne, hformula t₂ ht₂_ne]
  refine div_lt_div_of_pos_right ?_ hs_pos
  rcases ht₁ with h1 | h1 <;> rcases ht₂ with h2 | h2
  · rw [Real.sign_of_neg h1, Real.sign_of_neg h2]
    have hpow : |t₂| ^ (s - 2) < |t₁| ^ (s - 2) :=
      Real.rpow_lt_rpow (abs_nonneg t₂) (by rw [abs_of_neg h2, abs_of_neg h1]; linarith) hs2
    linarith
  · rw [Real.sign_of_neg h1, Real.sign_of_pos h2]
    have hneg : -|t₁| ^ (s - 2) < 0 :=
      neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht₁_ne) _)
    have hpos : 0 < |t₂| ^ (s - 2) := Real.rpow_pos_of_pos (abs_pos.mpr ht₂_ne) _
    linarith
  · exfalso
    have h1' : 0 < t₁ := Set.mem_Ioi.mp h1
    have h2' : t₂ < 0 := Set.mem_Iio.mp h2
    linarith
  · rw [Real.sign_of_pos h1, Real.sign_of_pos h2]
    have hpow : |t₁| ^ (s - 2) < |t₂| ^ (s - 2) :=
      Real.rpow_lt_rpow (abs_nonneg t₁) (by rw [abs_of_pos h1, abs_of_pos h2]; exact hlt) hs2
    linarith

/-- `evenPowerNonlinearity s` satisfies `IsPotentialAbsMajorized` for every $s > 2$. -/
theorem isPotentialAbsMajorized_evenPowerNonlinearity {s : ℝ} (hs : 2 < s) :
    IsPotentialAbsMajorized (evenPowerNonlinearity s) := by
  intro t
  rw [potential_evenPowerNonlinearity hs, potential_evenPowerNonlinearity hs, abs_abs]
  have hs_pos : 0 < s := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, Real.sign_of_pos (abs_pos.mpr ht.ne)]
    have hnonneg : 0 ≤ |t| ^ s / s := div_nonneg (Real.rpow_nonneg (abs_nonneg t) _) hs_pos.le
    nlinarith [show (-1 * |t| ^ s / s : ℝ) = -(|t| ^ s / s) by ring,
      show (1 * |t| ^ s / s : ℝ) = |t| ^ s / s by ring]
  · simp
  · rw [Real.sign_of_pos ht, Real.sign_of_pos (abs_pos.mpr ht.ne')]

/-- `evenPowerNonlinearity s` satisfies `ExistsSupercriticalPoint N` in every dimension $N$
when $s > 2$. -/
theorem existsSupercriticalPoint_evenPowerNonlinearity (N : ℕ) {s : ℝ} (hs : 2 < s) :
    ExistsSupercriticalPoint N (evenPowerNonlinearity s) := by
  refine existsSupercriticalPoint_of_tendsto_atTop N ?_
  have hs_pos : 0 < s := by linarith
  have htend : Tendsto (fun t : ℝ ↦ t ^ (s - 2) / s) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hs)).atTop_div_const hs_pos
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [potential_evenPowerNonlinearity hs, Real.sign_of_pos ht, one_mul, abs_of_pos ht]
  have hsplit : t ^ s = t ^ (s - 2) * t ^ (2 : ℝ) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [hsplit, Real.rpow_two]
  have ht2 : t ^ 2 ≠ 0 := (sq_pos_of_pos ht).ne'
  field_simp [ht2, hs_pos.ne']

/-- Joint consistency of continuity, `IsZeroTangent`, `IsUnionStrictlyIncreasing`,
`IsUnionNonDecreasing`, `IsPotentialAbsMajorized`, `ExistsSupercriticalPoint N`, and
`HasBoundedCriticalRatioAtZero N` for `evenPowerNonlinearity s` with $N \ge 1$ and
$s \ge 2 + 4/N$. -/
theorem evenPowerNonlinearity_satisfies_union_f1_to_f6 {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs_ge : 2 + (4 : ℝ) / (N : ℝ) ≤ s) :
    Continuous (evenPowerNonlinearity s) ∧
      IsZeroTangent (evenPowerNonlinearity s) ∧
      IsUnionStrictlyIncreasing (evenPowerNonlinearity s) ∧
      IsUnionNonDecreasing (evenPowerNonlinearity s) ∧
      IsPotentialAbsMajorized (evenPowerNonlinearity s) ∧
      ExistsSupercriticalPoint N (evenPowerNonlinearity s) ∧
      HasBoundedCriticalRatioAtZero N (evenPowerNonlinearity s) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h4 : 0 < (4 : ℝ) / (N : ℝ) := by positivity
  have hs2 : 2 < s := by linarith
  have hs_pos : 0 < s := by linarith
  refine ⟨continuous_evenPowerNonlinearity hs2, isZeroTangent_evenPowerNonlinearity hs2,
    isUnionStrictlyIncreasing_evenPowerNonlinearity hs2,
    (isUnionStrictlyIncreasing_evenPowerNonlinearity hs2).isUnionNonDecreasing,
    isPotentialAbsMajorized_evenPowerNonlinearity hs2,
    existsSupercriticalPoint_evenPowerNonlinearity N hs2, ?_⟩
  refine ⟨1 / s, div_pos zero_lt_one hs_pos, 1, zero_lt_one, fun t ht0 ht1 ↦ ?_⟩
  have ht_ne : t ≠ 0 := abs_pos.mp ht0
  rw [potential_evenPowerNonlinearity hs2]
  have hpow_le : |t| ^ s ≤ |t| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ht_ne) ht1.le hs_ge
  have hsign : Real.sign t ≤ 1 := by
    rcases Real.sign_apply_eq t with h | h | h <;> linarith
  have hpot_le : Real.sign t * |t| ^ s / s ≤ |t| ^ (2 + (4 : ℝ) / (N : ℝ)) / s := by
    have hmul : Real.sign t * |t| ^ s ≤ 1 * |t| ^ s :=
      mul_le_mul_of_nonneg_right hsign (Real.rpow_nonneg (abs_nonneg t) _)
    have h1 : Real.sign t * |t| ^ s ≤ |t| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
      hmul.trans (by simpa using hpow_le)
    exact div_le_div_of_nonneg_right h1 hs_pos.le
  have hden_pos : 0 < |t| ^ (2 + (4 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos (abs_pos.mpr ht_ne) _
  calc
    Real.sign t * |t| ^ s / s / |t| ^ (2 + (4 : ℝ) / (N : ℝ))
        ≤ (|t| ^ (2 + (4 : ℝ) / (N : ℝ)) / s) / |t| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
      div_le_div_of_nonneg_right hpot_le hden_pos.le
    _ = 1 / s := by
      field_simp [hden_pos.ne', hs_pos.ne']

/-- Combined pure-power nonlinearity $f(t) = |t|^{s_1 - 2} t + |t|^{s_2 - 2} t$ satisfying
continuity, `IsZeroTangent`, `IsRayStrictlyIncreasing`, `IsRayNonDecreasing`,
`IsPotentialAbsMajorized`, and `ExistsSupercriticalPoint N` whenever $s_1, s_2 > 2$. -/
theorem combinedPowerNonlinearity_satisfies_f1_to_f4 (N : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : 2 < s₁) (hs₂ : 2 < s₂) :
    let f := powerNonlinearity s₁ + powerNonlinearity s₂
    Continuous f ∧ IsZeroTangent f ∧ IsRayStrictlyIncreasing f ∧ IsRayNonDecreasing f ∧
      IsPotentialAbsMajorized f ∧ ExistsSupercriticalPoint N f := by
  intro f
  refine ⟨(continuous_powerNonlinearity hs₁).add (continuous_powerNonlinearity hs₂),
    (isZeroTangent_powerNonlinearity hs₁).add (isZeroTangent_powerNonlinearity hs₂),
    (isRayStrictlyIncreasing_powerNonlinearity hs₁).add
      (continuous_powerNonlinearity hs₁) (continuous_powerNonlinearity hs₂)
      (isRayStrictlyIncreasing_powerNonlinearity hs₂),
    (isRayNonDecreasing_powerNonlinearity hs₁).add
      (continuous_powerNonlinearity hs₁) (continuous_powerNonlinearity hs₂)
      (isRayNonDecreasing_powerNonlinearity hs₂),
    (isPotentialAbsMajorized_powerNonlinearity s₁).add
      (continuous_powerNonlinearity hs₁) (continuous_powerNonlinearity hs₂)
      (isPotentialAbsMajorized_powerNonlinearity s₂), ?_⟩
  obtain ⟨ζ, hζ_pos, hζ⟩ := existsSupercriticalPoint_powerNonlinearity N hs₁
  refine ⟨ζ, hζ_pos, ?_⟩
  rw [show potential f ζ = potential (powerNonlinearity s₁) ζ + potential (powerNonlinearity s₂) ζ
    from potential_add (continuous_powerNonlinearity hs₁) (continuous_powerNonlinearity hs₂) ζ,
    potential_powerNonlinearity hs₂]
  have hnonneg : 0 ≤ |ζ| ^ s₂ / s₂ := div_nonneg (Real.rpow_nonneg (abs_nonneg ζ) _) (by linarith)
  linarith

/-- Logarithmic power nonlinearity $f(t) = |t|^{s - 2} t \ln(1 + |t|)$ for exponent
$s \in \mathbb{R}$. -/
def logPowerNonlinearity (s : ℝ) (t : ℝ) : ℝ :=
  |t| ^ (s - 2) * t * Real.log (1 + |t|)

theorem logPowerNonlinearity_def (s t : ℝ) :
    logPowerNonlinearity s t = |t| ^ (s - 2) * t * Real.log (1 + |t|) :=
  rfl

@[simp, grind =]
theorem logPowerNonlinearity_apply (s t : ℝ) :
    logPowerNonlinearity s t = |t| ^ (s - 2) * t * Real.log (1 + |t|) :=
  rfl

/-- `logPowerNonlinearity s` vanishes at $0$ for every exponent $s \in \mathbb{R}$. -/
theorem logPowerNonlinearity_zero (s : ℝ) : logPowerNonlinearity s 0 = 0 := by
  simp

/-- `logPowerNonlinearity s` is odd for every $s \in \mathbb{R}$. -/
theorem odd_logPowerNonlinearity (s : ℝ) : Function.Odd (logPowerNonlinearity s) := by
  intro t
  simp [mul_neg]

/-- `logPowerNonlinearity s` is continuous whenever $s > 2$. -/
theorem continuous_logPowerNonlinearity {s : ℝ} (hs : 2 < s) :
    Continuous (logPowerNonlinearity s) := by
  have heq : logPowerNonlinearity s =
      fun t : ℝ ↦ powerNonlinearity s t * Real.log (1 + |t|) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (continuous_powerNonlinearity hs).mul
    ((continuous_const.add continuous_abs).log
      fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)).ne')

/-- `logPowerNonlinearity s` satisfies `IsZeroTangent` for every $s > 2$. -/
theorem isZeroTangent_logPowerNonlinearity {s : ℝ} (hs : 2 < s) :
    IsZeroTangent (logPowerNonlinearity s) := by
  rw [isZeroTangent_iff]
  have hs2 : 0 < s - 2 := sub_pos.mpr hs
  let q : ℝ → ℝ := fun t ↦ |t| ^ (s - 2) * Real.log (1 + |t|)
  have hq_cont : Continuous q :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hs2.le).mul
      ((continuous_const.add continuous_abs).log
        fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)).ne')
  have hq0 : q 0 = 0 := by simp [q, Real.zero_rpow hs2.ne']
  have htend : Tendsto q (𝓝[≠] 0) (𝓝 0) := by
    have ht0 := (hq_cont.continuousAt (x := (0 : ℝ))).tendsto
    rw [hq0] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  refine htend.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
  dsimp [q]
  field_simp [ht]

/-- `logPowerNonlinearity s` satisfies `IsPotentialAbsMajorized` for every $s \in \mathbb{R}$. -/
theorem isPotentialAbsMajorized_logPowerNonlinearity (s : ℝ) :
    IsPotentialAbsMajorized (logPowerNonlinearity s) :=
  IsPotentialAbsMajorized.of_odd (odd_logPowerNonlinearity s)

private lemma integral_linear_eq (C a b : ℝ) :
    (∫ τ in a..b, C * τ) = C / 2 * (b ^ 2 - a ^ 2) := by
  have hderiv : ∀ τ ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ C / 2 * x ^ 2) (C * τ) τ := by
    intro τ _
    convert ((hasDerivAt_pow 2 τ).const_mul (C / 2)) using 1
    ring
  have hint : IntervalIntegrable (fun τ : ℝ ↦ C * τ) MeasureTheory.volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- `logPowerNonlinearity s` satisfies `IsRayStrictlyIncreasing` for every $s > 2$. -/
theorem isRayStrictlyIncreasing_logPowerNonlinearity {s : ℝ} (hs : 2 < s) :
    IsRayStrictlyIncreasing (logPowerNonlinearity s) := by
  have hs2 : 0 < s - 2 := sub_pos.mpr hs
  have hg_cont := continuous_logPowerNonlinearity hs
  have hpos_mono : StrictMonoOn
      (fun t : ℝ ↦ potential (logPowerNonlinearity s) t / t ^ 2) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · exact (continuous_potential hg_cont).continuousOn.div (continuous_pow 2).continuousOn
        fun t ht ↦ pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne'
    · intro t ht
      rw [interior_Ioi] at ht
      have ht_pos : 0 < t := ht
      have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hq : HasDerivAt (fun x : ℝ ↦ potential (logPowerNonlinearity s) x / x ^ 2)
          ((logPowerNonlinearity s t * t ^ 2 -
            potential (logPowerNonlinearity s) t * (2 * t)) / (t ^ 2) ^ 2) t :=
        (hasDerivAt_potential hg_cont t).div hden (pow_ne_zero 2 ht_pos.ne')
      let A : ℝ := t ^ (s - 2) * Real.log (1 + t / 2)
      let B : ℝ := t ^ (s - 2) * Real.log (1 + t)
      have hts2_pos : 0 < t ^ (s - 2) := Real.rpow_pos_of_pos ht_pos _
      have hlog_lt : Real.log (1 + t / 2) < Real.log (1 + t) :=
        Real.log_lt_log (by linarith) (by linarith)
      have hAB : A < B := mul_lt_mul_of_pos_left hlog_lt hts2_pos
      have hsplit : potential (logPowerNonlinearity s) t =
          (∫ τ in (0 : ℝ)..(t / 2), logPowerNonlinearity s τ) +
            ∫ τ in (t / 2)..t, logPowerNonlinearity s τ := by
        rw [potential_def, ← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 (t / 2)) (hg_cont.intervalIntegrable (t / 2) t)]
      have hint1 : (∫ τ in (0 : ℝ)..(t / 2), logPowerNonlinearity s τ) ≤
          A / 2 * ((t / 2) ^ 2 - 0 ^ 2) := by
        rw [← integral_linear_eq A 0 (t / 2)]
        refine intervalIntegral.integral_mono_on (half_pos ht_pos).le
          (hg_cont.intervalIntegrable 0 (t / 2))
          ((continuous_const.mul continuous_id).intervalIntegrable 0 (t / 2)) fun τ hτ ↦ ?_
        rw [logPowerNonlinearity_def, abs_of_nonneg hτ.1]
        have h1 : τ ^ (s - 2) ≤ t ^ (s - 2) :=
          Real.rpow_le_rpow hτ.1 (hτ.2.trans (half_le_self ht_pos.le)) hs2.le
        have h2 : Real.log (1 + τ) ≤ Real.log (1 + t / 2) :=
          Real.log_le_log (by linarith [hτ.1]) (by linarith [hτ.2])
        have h3 : τ ^ (s - 2) * Real.log (1 + τ) ≤ A :=
          mul_le_mul h1 h2 (Real.log_nonneg (by linarith [hτ.1])) hts2_pos.le
        calc
          τ ^ (s - 2) * τ * Real.log (1 + τ) = (τ ^ (s - 2) * Real.log (1 + τ)) * τ := by ring
          _ ≤ A * τ := mul_le_mul_of_nonneg_right h3 hτ.1
      have hint2 : (∫ τ in (t / 2)..t, logPowerNonlinearity s τ) ≤
          B / 2 * (t ^ 2 - (t / 2) ^ 2) := by
        rw [← integral_linear_eq B (t / 2) t]
        refine intervalIntegral.integral_mono_on (half_le_self ht_pos.le)
          (hg_cont.intervalIntegrable (t / 2) t)
          ((continuous_const.mul continuous_id).intervalIntegrable (t / 2) t) fun τ hτ ↦ ?_
        have hτ0 : 0 ≤ τ := (half_pos ht_pos).le.trans hτ.1
        rw [logPowerNonlinearity_def, abs_of_nonneg hτ0]
        have h1 : τ ^ (s - 2) ≤ t ^ (s - 2) := Real.rpow_le_rpow hτ0 hτ.2 hs2.le
        have h2 : Real.log (1 + τ) ≤ Real.log (1 + t) :=
          Real.log_le_log (by linarith) (by linarith [hτ.2])
        have h3 : τ ^ (s - 2) * Real.log (1 + τ) ≤ B :=
          mul_le_mul h1 h2 (Real.log_nonneg (by linarith)) hts2_pos.le
        calc
          τ ^ (s - 2) * τ * Real.log (1 + τ) = (τ ^ (s - 2) * Real.log (1 + τ)) * τ := by ring
          _ ≤ B * τ := mul_le_mul_of_nonneg_right h3 hτ0
      have hgt_eq : logPowerNonlinearity s t = B * t := by
        rw [logPowerNonlinearity_def, abs_of_pos ht_pos]
        dsimp [B]
        ring
      have hpot_lt : 2 * potential (logPowerNonlinearity s) t < logPowerNonlinearity s t * t := by
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
        rw [hsplit, hgt_eq]
        nlinarith
      rw [hq.deriv]
      exact div_pos (by nlinarith) (pow_pos (sq_pos_of_pos ht_pos) 2)
  rw [isRayStrictlyIncreasing_iff]
  refine ⟨fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_, hpos_mono⟩
  have h1 : 0 < -t₂ := neg_pos.mpr ht₂
  have h2 : 0 < -t₁ := neg_pos.mpr ht₁
  change potential (logPowerNonlinearity s) t₂ / t₂ ^ 2 <
      potential (logPowerNonlinearity s) t₁ / t₁ ^ 2
  rw [← potential_neg_arg_of_odd (odd_logPowerNonlinearity s) t₁,
    ← potential_neg_arg_of_odd (odd_logPowerNonlinearity s) t₂]
  simpa using hpos_mono h1 h2 (neg_lt_neg hlt)

/-- `logPowerNonlinearity s` satisfies `IsRayNonDecreasing` for every $s > 2$. -/
theorem isRayNonDecreasing_logPowerNonlinearity {s : ℝ} (hs : 2 < s) :
    IsRayNonDecreasing (logPowerNonlinearity s) :=
  (isRayStrictlyIncreasing_logPowerNonlinearity hs).isRayNonDecreasing

/-- `logPowerNonlinearity s` satisfies `ExistsSupercriticalPoint N` in every dimension $N$ when
$s > 2$. -/
theorem existsSupercriticalPoint_logPowerNonlinearity (N : ℕ) {s : ℝ} (hs : 2 < s) :
    ExistsSupercriticalPoint N (logPowerNonlinearity s) := by
  refine existsSupercriticalPoint_of_tendsto_atTop N ?_
  have hs2 : 0 < s - 2 := sub_pos.mpr hs
  have hg_cont := continuous_logPowerNonlinearity hs
  have hlog_atTop : Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.log (1 + t / 2)) atTop atTop := by
    have hinner : Tendsto (fun t : ℝ ↦ 1 + t / 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const two_pos)
    exact (Real.tendsto_log_atTop.comp hinner).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlog_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  have ht_pos : 0 < t := by linarith
  have hsplit : potential (logPowerNonlinearity s) t =
      (∫ τ in (0 : ℝ)..(t / 2), logPowerNonlinearity s τ) +
        ∫ τ in (t / 2)..t, logPowerNonlinearity s τ := by
    rw [potential_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (t / 2)) (hg_cont.intervalIntegrable (t / 2) t)]
  have hint1 : 0 ≤ ∫ τ in (0 : ℝ)..(t / 2), logPowerNonlinearity s τ := by
    refine intervalIntegral.integral_nonneg (half_pos ht_pos).le fun τ hτ ↦ ?_
    rw [logPowerNonlinearity_def, abs_of_nonneg hτ.1]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hτ.1 _) hτ.1)
      (Real.log_nonneg (by linarith [hτ.1]))
  let c : ℝ := t / 2 * Real.log (1 + t / 2)
  have hint2 : (t / 2) * c ≤ ∫ τ in (t / 2)..t, logPowerNonlinearity s τ := by
    have hconst : (∫ _τ in (t / 2)..t, c) = (t / 2) * c := by
      simp [sub_half]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (half_le_self ht_pos.le)
      (continuous_const.intervalIntegrable (t / 2) t)
      (hg_cont.intervalIntegrable (t / 2) t) fun τ hτ ↦ ?_
    have hτ1 : 1 ≤ τ := by linarith [hτ.1]
    have hτ0 : 0 ≤ τ := by linarith
    rw [logPowerNonlinearity_def, abs_of_nonneg hτ0]
    have hrpow : 1 ≤ τ ^ (s - 2) := Real.one_le_rpow hτ1 hs2.le
    have hlog : Real.log (1 + t / 2) ≤ Real.log (1 + τ) :=
      Real.log_le_log (by linarith) (by linarith [hτ.1])
    have hlog_nn : 0 ≤ Real.log (1 + t / 2) := Real.log_nonneg (by linarith)
    calc
      c = 1 * (t / 2) * Real.log (1 + t / 2) := by dsimp [c]; ring
      _ ≤ (τ ^ (s - 2) * τ) * Real.log (1 + τ) := by
        refine mul_le_mul (mul_le_mul hrpow hτ.1 (by positivity) (by positivity))
          hlog hlog_nn (by positivity)
  have hpot_ge : (1 / 4 : ℝ) * Real.log (1 + t / 2) * t ^ 2 ≤
      potential (logPowerNonlinearity s) t := by
    rw [hsplit]
    have hc_eq : (t / 2) * c = (1 / 4 : ℝ) * Real.log (1 + t / 2) * t ^ 2 := by
      dsimp [c]; ring
    linarith
  exact (le_div_iff₀ (sq_pos_of_pos ht_pos)).mpr hpot_ge

/-- Combined logarithmic-power nonlinearity
$f(t) = |t|^{s_1 - 2} t + |t|^{s_2 - 2} t \ln(1 + |t|)$ satisfying continuity, `IsZeroTangent`,
`IsRayStrictlyIncreasing`, `IsRayNonDecreasing`, `IsPotentialAbsMajorized`, and
`ExistsSupercriticalPoint N` whenever $s_1, s_2 > 2$. -/
theorem combinedLogPowerNonlinearity_satisfies_f1_to_f4 (N : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : 2 < s₁) (hs₂ : 2 < s₂) :
    let f := powerNonlinearity s₁ + logPowerNonlinearity s₂
    Continuous f ∧ IsZeroTangent f ∧ IsRayStrictlyIncreasing f ∧ IsRayNonDecreasing f ∧
      IsPotentialAbsMajorized f ∧ ExistsSupercriticalPoint N f := by
  intro f
  have hc₁ := continuous_powerNonlinearity hs₁
  have hc₂ := continuous_logPowerNonlinearity hs₂
  refine ⟨hc₁.add hc₂,
    (isZeroTangent_powerNonlinearity hs₁).add (isZeroTangent_logPowerNonlinearity hs₂),
    (isRayStrictlyIncreasing_powerNonlinearity hs₁).add hc₁ hc₂
      (isRayStrictlyIncreasing_logPowerNonlinearity hs₂),
    (isRayNonDecreasing_powerNonlinearity hs₁).add hc₁ hc₂
      (isRayNonDecreasing_logPowerNonlinearity hs₂),
    (isPotentialAbsMajorized_powerNonlinearity s₁).add hc₁ hc₂
      (isPotentialAbsMajorized_logPowerNonlinearity s₂), ?_⟩
  obtain ⟨ζ, hζ_pos, hζ⟩ := existsSupercriticalPoint_powerNonlinearity N hs₁
  refine ⟨ζ, hζ_pos, ?_⟩
  rw [show potential f ζ =
      potential (powerNonlinearity s₁) ζ + potential (logPowerNonlinearity s₂) ζ
    from potential_add hc₁ hc₂ ζ]
  have hlog_nn : 0 ≤ potential (logPowerNonlinearity s₂) ζ := by
    rw [potential_def]
    refine intervalIntegral.integral_nonneg hζ_pos.le fun τ hτ ↦ ?_
    rw [logPowerNonlinearity_def, abs_of_nonneg hτ.1]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hτ.1 _) hτ.1)
      (Real.log_nonneg (by linarith [hτ.1]))
  linarith

/-- For $1 \le N$, $2 < s_1 < 2 + 4 / N$, and $s_2 > s_1$, the additive combined-power
nonlinearity $f(t) = |t|^{s_1 - 2} t + |t|^{s_2 - 2} t$ satisfies continuity, `IsZeroTangent`,
`IsPotentialAbsMajorized`, `IsL2SubcriticalNonlinearity N`, and
`HasInfiniteCriticalRatioAtZero N`. -/
theorem combinedPowerNonlinearity_subcritical {N : ℕ} (hN : 1 ≤ N) {s₁ s₂ : ℝ}
    (hs₁ : 2 < s₁) (hsN : s₁ < 2 + (4 : ℝ) / (N : ℝ)) (hs₁₂ : s₁ < s₂) :
    let f := powerNonlinearity s₁ + powerNonlinearity s₂
    Continuous f ∧ IsZeroTangent f ∧ IsPotentialAbsMajorized f ∧
      IsL2SubcriticalNonlinearity N f ∧ HasInfiniteCriticalRatioAtZero N f := by
  intro f
  have hs₂ : 2 < s₂ := hs₁.trans hs₁₂
  have hc₁ := continuous_powerNonlinearity hs₁
  have hc₂ := continuous_powerNonlinearity hs₂
  have hsub₁ := isL2SubcriticalNonlinearity_iff.mp
    (isL2SubcriticalNonlinearity_powerNonlinearity hN hs₁ hsN)
  have hf7 : HasInfiniteCriticalRatioAtZero N f := by
    rw [hasInfiniteCriticalRatioAtZero_iff] at hsub₁ ⊢
    refine tendsto_atTop_mono (fun t ↦ ?_) hsub₁
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have hden : 0 < |t| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
        Real.rpow_pos_of_pos (abs_pos.mpr ht) _
      refine div_le_div_of_nonneg_right ?_ hden.le
      rw [show potential f t =
          potential (powerNonlinearity s₁) t + potential (powerNonlinearity s₂) t
        from potential_add hc₁ hc₂ t, potential_powerNonlinearity hs₂]
      have hnn : 0 ≤ |t| ^ s₂ / s₂ :=
        div_nonneg (Real.rpow_nonneg (abs_nonneg t) _) (by linarith)
      linarith
  exact ⟨hc₁.add hc₂,
    (isZeroTangent_powerNonlinearity hs₁).add (isZeroTangent_powerNonlinearity hs₂),
    IsPotentialAbsMajorized.of_odd ((odd_powerNonlinearity s₁).add (odd_powerNonlinearity s₂)),
    isL2SubcriticalNonlinearity_iff.mpr hf7, hf7⟩

/-- For $1 \le N$, $2 < s_1 < 2 + 4 / N$, and $s_2 > s_1$, the competing combined-power
nonlinearity $f(t) = |t|^{s_1 - 2} t - |t|^{s_2 - 2} t$ satisfies continuity, `IsZeroTangent`,
`IsPotentialAbsMajorized`, `IsL2SubcriticalNonlinearity N`, and
`HasInfiniteCriticalRatioAtZero N`. -/
theorem competingPowerNonlinearity_subcritical {N : ℕ} (hN : 1 ≤ N) {s₁ s₂ : ℝ}
    (hs₁ : 2 < s₁) (hsN : s₁ < 2 + (4 : ℝ) / (N : ℝ)) (hs₁₂ : s₁ < s₂) :
    let f := powerNonlinearity s₁ - powerNonlinearity s₂
    Continuous f ∧ IsZeroTangent f ∧ IsPotentialAbsMajorized f ∧
      IsL2SubcriticalNonlinearity N f ∧ HasInfiniteCriticalRatioAtZero N f := by
  intro f
  have hs₂ : 2 < s₂ := hs₁.trans hs₁₂
  have hs₁_pos : 0 < s₁ := by linarith
  have hs₂_pos : 0 < s₂ := by linarith
  have hdiff_pos : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
  have hc₁ := continuous_powerNonlinearity hs₁
  have hc₂ := continuous_powerNonlinearity hs₂
  have hsub₁ := isL2SubcriticalNonlinearity_iff.mp
    (isL2SubcriticalNonlinearity_powerNonlinearity hN hs₁ hsN)
  have hf7 : HasInfiniteCriticalRatioAtZero N f := by
    rw [hasInfiniteCriticalRatioAtZero_iff] at hsub₁ ⊢
    have hhalf : Tendsto
        (fun t : ℝ ↦ (1 / 2 : ℝ) *
          (potential (powerNonlinearity s₁) t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))))
        (𝓝[≠] 0) atTop :=
      hsub₁.const_mul_atTop (by positivity)
    let q : ℝ → ℝ := fun t ↦ |t| ^ (s₂ - s₁) / s₂
    have hq_cont : Continuous q :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hdiff_pos.le).div_const s₂
    have hq0 : q 0 < 1 / (2 * s₁) := by
      simp [q, Real.zero_rpow hdiff_pos.ne', hs₁_pos]
    have hev_nhds : ∀ᶠ t : ℝ in 𝓝 0, q t < 1 / (2 * s₁) :=
      hq_cont.continuousAt.eventually (Iio_mem_nhds hq0)
    refine tendsto_atTop_mono' (𝓝[≠] 0) ?_ hhalf
    filter_upwards [hev_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hqt ht
    have ht_ne : t ≠ 0 := ht
    have habs_pos : 0 < |t| := abs_pos.mpr ht_ne
    have hden_pos : 0 < |t| ^ (2 + (4 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos habs_pos _
    have hs₁_pow : 0 < |t| ^ s₁ := Real.rpow_pos_of_pos habs_pos _
    have hsplit : |t| ^ s₂ = |t| ^ (s₂ - s₁) * |t| ^ s₁ := by
      rw [← Real.rpow_add habs_pos]
      congr 1
      ring
    have hterm_le : |t| ^ s₂ / s₂ ≤ (1 / 2 : ℝ) * (|t| ^ s₁ / s₁) := by
      rw [hsplit]
      have hmul := mul_le_mul_of_nonneg_right hqt.le hs₁_pow.le
      dsimp [q] at hmul
      calc
        |t| ^ (s₂ - s₁) * |t| ^ s₁ / s₂ = (|t| ^ (s₂ - s₁) / s₂) * |t| ^ s₁ := by ring
        _ ≤ 1 / (2 * s₁) * |t| ^ s₁ := hmul
        _ = (1 / 2 : ℝ) * (|t| ^ s₁ / s₁) := by ring
    have hpot_ge : (1 / 2 : ℝ) * potential (powerNonlinearity s₁) t ≤ potential f t := by
      rw [show potential f t =
          potential (powerNonlinearity s₁) t - potential (powerNonlinearity s₂) t
        from potential_sub hc₁ hc₂ t,
        potential_powerNonlinearity hs₁, potential_powerNonlinearity hs₂]
      linarith
    calc
      (1 / 2 : ℝ) * (potential (powerNonlinearity s₁) t / |t| ^ (2 + (4 : ℝ) / (N : ℝ)))
          = ((1 / 2 : ℝ) * potential (powerNonlinearity s₁) t) /
              |t| ^ (2 + (4 : ℝ) / (N : ℝ)) := by ring
      _ ≤ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
          div_le_div_of_nonneg_right hpot_ge hden_pos.le
  exact ⟨hc₁.sub hc₂,
    (isZeroTangent_powerNonlinearity hs₁).sub (isZeroTangent_powerNonlinearity hs₂),
    IsPotentialAbsMajorized.of_odd (fun x ↦ by simp [f]; ring),
    isL2SubcriticalNonlinearity_iff.mpr hf7, hf7⟩

private lemma not_monotoneOn_Ioi_competingPowerNonlinearity {s₁ s₂ : ℝ}
    (hs₁ : 2 < s₁) (hs₁₂ : s₁ < s₂) :
    ¬ MonotoneOn
      (fun t : ℝ ↦ potential (powerNonlinearity s₁ - powerNonlinearity s₂) t / t ^ 2)
      (Set.Ioi 0) := by
  intro hmono
  have hs₂ : 2 < s₂ := hs₁.trans hs₁₂
  have hs₁_pos : 0 < s₁ := by linarith
  have hs₂_pos : 0 < s₂ := by linarith
  have hc₁ := continuous_powerNonlinearity hs₁
  have hc₂ := continuous_powerNonlinearity hs₂
  have h1_pos : 0 < potential (powerNonlinearity s₁ - powerNonlinearity s₂) 1 / 1 ^ 2 := by
    rw [potential_sub hc₁ hc₂, potential_powerNonlinearity hs₁, potential_powerNonlinearity hs₂]
    simp only [abs_one, Real.one_rpow, one_pow, div_one]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hs₁_pos hs₁₂)
  obtain ⟨t₂, ht₂_rpow, ht₂_gt1⟩ :=
    (((tendsto_rpow_atTop (sub_pos.mpr hs₁₂)).eventually_gt_atTop (s₂ / s₁)).and
      (eventually_gt_atTop (1 : ℝ))).exists
  have ht₂_pos : 0 < t₂ := zero_lt_one.trans ht₂_gt1
  have ht₂_neg : potential (powerNonlinearity s₁ - powerNonlinearity s₂) t₂ / t₂ ^ 2 < 0 := by
    rw [potential_sub hc₁ hc₂, potential_powerNonlinearity hs₁, potential_powerNonlinearity hs₂,
      abs_of_pos ht₂_pos]
    have hsplit : t₂ ^ s₂ = t₂ ^ (s₂ - s₁) * t₂ ^ s₁ := by
      rw [← Real.rpow_add ht₂_pos]
      congr 1
      ring
    have ht₂s₁_pos : 0 < t₂ ^ s₁ := Real.rpow_pos_of_pos ht₂_pos _
    have hlt_pot : t₂ ^ s₁ / s₁ < t₂ ^ s₂ / s₂ := by
      rw [hsplit, div_lt_div_iff₀ hs₁_pos hs₂_pos]
      have hmul := mul_lt_mul_of_pos_right ht₂_rpow ht₂s₁_pos
      have hdiv_mul : s₂ / s₁ * t₂ ^ s₁ * s₁ = t₂ ^ s₁ * s₂ := by
        field_simp [hs₁_pos.ne']
      nlinarith
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt_pot) (sq_pos_of_pos ht₂_pos)
  have hle := hmono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr ht₂_pos) ht₂_gt1.le
  linarith

/-- For $2 < s_1 < s_2$, the competing combined-power nonlinearity
$f(t) = |t|^{s_1 - 2} t - |t|^{s_2 - 2} t$ fails `IsRayNonDecreasing`. -/
theorem not_isRayNonDecreasing_competingPowerNonlinearity {s₁ s₂ : ℝ}
    (hs₁ : 2 < s₁) (hs₁₂ : s₁ < s₂) :
    ¬ IsRayNonDecreasing (powerNonlinearity s₁ - powerNonlinearity s₂) :=
  fun h ↦ not_monotoneOn_Ioi_competingPowerNonlinearity hs₁ hs₁₂ h.monotoneOn_Ioi

/-- For $2 < s_1 < s_2$, the competing combined-power nonlinearity
$f(t) = |t|^{s_1 - 2} t - |t|^{s_2 - 2} t$ fails `IsUnionNonDecreasing`. -/
theorem not_isUnionNonDecreasing_competingPowerNonlinearity {s₁ s₂ : ℝ}
    (hs₁ : 2 < s₁) (hs₁₂ : s₁ < s₂) :
    ¬ IsUnionNonDecreasing (powerNonlinearity s₁ - powerNonlinearity s₂) :=
  fun h ↦ not_monotoneOn_Ioi_competingPowerNonlinearity hs₁ hs₁₂ h.monotoneOn_Ioi

/-- Exponential nonlinearity $f(t) = (e^{|t|} - |t| - 1)\,\mathrm{sgn}(t)$. -/
def expNonlinearity (t : ℝ) : ℝ :=
  (Real.exp |t| - |t| - 1) * Real.sign t

theorem expNonlinearity_def (t : ℝ) :
    expNonlinearity t = (Real.exp |t| - |t| - 1) * Real.sign t :=
  rfl

@[simp, grind =]
theorem expNonlinearity_apply (t : ℝ) :
    expNonlinearity t = (Real.exp |t| - |t| - 1) * Real.sign t :=
  rfl

/-- `expNonlinearity` vanishes at $0$. -/
theorem expNonlinearity_zero : expNonlinearity 0 = 0 := by
  simp

/-- `expNonlinearity` is odd. -/
theorem odd_expNonlinearity : Function.Odd expNonlinearity := by
  intro t
  simp [Real.sign_neg]

/-- `expNonlinearity` is continuous on $\mathbb{R}$. -/
theorem continuous_expNonlinearity : Continuous expNonlinearity := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
  · have hev : expNonlinearity =ᶠ[𝓝 t₀] fun t ↦ -(Real.exp (-t) + t - 1) := by
      filter_upwards [Iio_mem_nhds ht₀] with t ht
      rw [expNonlinearity_def, Real.sign_of_neg ht, abs_of_neg ht]
      ring
    have hcont : Continuous fun t : ℝ ↦ -(Real.exp (-t) + t - 1) :=
      (((Real.continuous_exp.comp continuous_neg).add continuous_id).sub continuous_const).neg
    exact hcont.continuousAt.congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let g : ℝ → ℝ := fun t ↦ Real.exp |t| - |t| - 1
    have hg_cont : Continuous g :=
      ((Real.continuous_exp.comp continuous_abs).sub continuous_abs).sub continuous_const
    have hg0 : g 0 = 0 := by simp [g]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, expNonlinearity_zero, sub_zero, expNonlinearity_def, abs_mul]
    have hsign_le : |Real.sign t| ≤ 1 := by
      rcases Real.sign_apply_eq t with h | h | h <;> simp [h]
    have hg_lt : |g t| < ε := by simpa [Real.dist_eq, hg0] using hball ht
    calc
      |Real.exp |t| - |t| - 1| * |Real.sign t| ≤ |g t| * 1 :=
        mul_le_mul_of_nonneg_left hsign_le (abs_nonneg _)
      _ = |g t| := mul_one _
      _ < ε := hg_lt
  · have hev : expNonlinearity =ᶠ[𝓝 t₀] fun t ↦ Real.exp t - t - 1 := by
      filter_upwards [Ioi_mem_nhds ht₀] with t ht
      rw [expNonlinearity_def, Real.sign_of_pos ht, abs_of_pos ht, mul_one]
    exact (((Real.continuous_exp.sub continuous_id).sub continuous_const).continuousAt).congr
      hev.symm

/-- Explicit primitive $F(t) = e^{|t|} - \frac{1}{2}|t|^2 - |t| - 1$ for `expNonlinearity`. -/
@[simp, grind =]
theorem potential_expNonlinearity (t : ℝ) :
    potential expNonlinearity t = Real.exp |t| - (1 / 2 : ℝ) * |t| ^ 2 - |t| - 1 := by
  have hpot_nonneg : ∀ r : ℝ, 0 ≤ r →
      potential expNonlinearity r = Real.exp r - (1 / 2 : ℝ) * r ^ 2 - r - 1 := by
    intro r hr
    have hderiv_on : ∀ τ ∈ Set.uIcc 0 r,
        HasDerivAt (fun x : ℝ ↦ Real.exp x - (1 / 2 : ℝ) * x ^ 2 - x - 1)
          (expNonlinearity τ) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le hr] at hτ
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp x - (1 / 2 : ℝ) * x ^ 2 - x - 1)
          (Real.exp τ - τ - 1) τ := by
        have hsq : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) τ τ := by
          convert (hasDerivAt_pow 2 τ).const_mul (1 / 2 : ℝ) using 1
          ring
        have ha := (Real.hasDerivAt_exp τ).sub hsq
        simpa using (ha.sub (hasDerivAt_id τ)).sub_const (1 : ℝ)
      rcases hτ.1.eq_or_lt with rfl | hτ_pos
      · simpa using h1
      · simpa [expNonlinearity_def, Real.sign_of_pos hτ_pos, abs_of_pos hτ_pos] using h1
    rw [potential_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on
        (continuous_expNonlinearity.intervalIntegrable 0 r)]
    norm_num
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hpot_nonneg t ht
  · rw [← potential_abs_eq_of_odd odd_expNonlinearity t]
    exact hpot_nonneg |t| (abs_nonneg t)

/-- `expNonlinearity` satisfies `IsZeroTangent`. -/
theorem isZeroTangent_expNonlinearity : IsZeroTangent expNonlinearity := by
  rw [isZeroTangent_iff]
  have hnorm : Tendsto (fun t : ℝ ↦ ‖expNonlinearity t / t‖) (𝓝[≠] 0) (𝓝 0) := by
    have htend : Tendsto (fun t : ℝ ↦ (Real.exp |t| - 1 - |t|) / |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1) 1 0 := by
        simpa using (Real.hasDerivAt_exp 0).sub_const (1 : ℝ)
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ |t|)
          (by
            have h0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
              simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
            exact h0.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t (ht : t ∈ ({0}ᶜ : Set ℝ)) ↦
            Set.mem_compl_singleton_iff.mpr (abs_pos.mpr ht).ne'))
      have hslope_sub :
          Tendsto (fun t : ℝ ↦ slope (fun x ↦ Real.exp x - 1) 0 |t| - 1) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hslope.sub_const 1
      refine hslope_sub.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
      have habs : |t| ≠ 0 := (abs_pos.mpr ht).ne'
      simp only [slope, Real.exp_zero, sub_self, vsub_eq_sub, sub_zero, smul_eq_mul]
      field_simp [habs]
    refine (tendsto_zero_iff_norm_tendsto_zero.mp htend).congr'
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
    change |((Real.exp |t| - 1 - |t|) / |t|)| = ‖expNonlinearity t / t‖
    rw [Real.norm_eq_abs, abs_div, expNonlinearity_def, abs_div, abs_mul]
    have hsign_abs : |Real.sign t| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero t ht with h | h <;> simp [h]
    rw [hsign_abs, mul_one]
    have hexp_nonneg : 0 ≤ Real.exp |t| - 1 - |t| := by
      linarith [Real.add_one_le_exp |t|]
    have hnum_eq : Real.exp |t| - |t| - 1 = Real.exp |t| - 1 - |t| := by ring
    rw [hnum_eq, abs_of_nonneg hexp_nonneg, abs_of_nonneg (abs_nonneg t)]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- `expNonlinearity` satisfies `IsPotentialAbsMajorized`. -/
theorem isPotentialAbsMajorized_expNonlinearity : IsPotentialAbsMajorized expNonlinearity :=
  IsPotentialAbsMajorized.of_odd odd_expNonlinearity

/-- `expNonlinearity` satisfies `IsRayStrictlyIncreasing`. -/
theorem isRayStrictlyIncreasing_expNonlinearity :
    IsRayStrictlyIncreasing expNonlinearity := by
  have hpos_mono : StrictMonoOn (fun t : ℝ ↦ potential expNonlinearity t / t ^ 2) (Set.Ioi 0) := by
    let g : ℝ → ℝ := fun t ↦ (Real.exp t - (1 / 2 : ℝ) * t ^ 2 - t - 1) / t ^ 2
    have hmono_g : StrictMonoOn g (Set.Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
      · intro t ht
        have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
        have hnum_c : Continuous fun x : ℝ ↦ Real.exp x - (1 / 2 : ℝ) * x ^ 2 - x - 1 :=
          ((Real.continuous_exp.sub (continuous_const.mul (continuous_pow 2))).sub
            continuous_id).sub continuous_const
        exact (hnum_c.continuousWithinAt.div (continuous_pow 2).continuousWithinAt
          (pow_ne_zero 2 ht_ne))
      · intro t ht
        rw [interior_Ioi] at ht
        have ht_pos : 0 < t := ht
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have hnum : HasDerivAt (fun x : ℝ ↦ Real.exp x - (1 / 2 : ℝ) * x ^ 2 - x - 1)
            (Real.exp t - t - 1) t := by
          have hsq : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) t t := by
            convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1
            ring
          have ha := (Real.hasDerivAt_exp t).sub hsq
          simpa using (ha.sub (hasDerivAt_id t)).sub_const (1 : ℝ)
        have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hq : HasDerivAt g
            (((Real.exp t - t - 1) * t ^ 2 -
              (Real.exp t - (1 / 2 : ℝ) * t ^ 2 - t - 1) * (2 * t)) / (t ^ 2) ^ 2) t :=
          hnum.div hden (pow_ne_zero 2 ht_ne)
        have hnum_pos : 0 < ((Real.exp t - t - 1) * t ^ 2 -
            (Real.exp t - (1 / 2 : ℝ) * t ^ 2 - t - 1) * (2 * t)) := by
          have hfact : (Real.exp t - t - 1) * t ^ 2 -
              (Real.exp t - (1 / 2 : ℝ) * t ^ 2 - t - 1) * (2 * t) =
              t * ((t - 2) * Real.exp t + t + 2) := by ring
          rw [hfact]
          have haux : 0 < (t - 2) * Real.exp t + t + 2 := by
            let φ : ℝ → ℝ := fun x ↦ (x - 2) * Real.exp x + x + 2
            have hφ_strict : StrictMonoOn φ (Set.Ici 0) := by
              refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
              · exact (((continuous_id.sub continuous_const).mul Real.continuous_exp).add
                  continuous_id |>.add continuous_const).continuousOn
              · intro x hx
                rw [interior_Ici] at hx
                have hx_pos : 0 < x := hx
                have hφd : HasDerivAt φ ((x - 1) * Real.exp x + 1) x := by
                  have hd1 := ((hasDerivAt_id x).sub_const (2 : ℝ)).mul (Real.hasDerivAt_exp x)
                  have hd2 := (hd1.add (hasDerivAt_id x)).add_const (2 : ℝ)
                  have hval : 1 * Real.exp x + (x - 2) * Real.exp x + 1 =
                      (x - 1) * Real.exp x + 1 := by ring
                  have hval' : 1 * Real.exp x + (id x - 2) * Real.exp x + 1 =
                      (x - 1) * Real.exp x + 1 := by simpa [id] using hval
                  rw [hval'] at hd2
                  exact hd2
                rw [hφd.deriv]
                rcases le_or_gt 1 x with hx1 | _
                · positivity
                · have h_ineq : 1 - x < Real.exp (-x) := by
                    have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx_pos.ne')
                    linarith
                  have h2 : (1 - x) * Real.exp x < Real.exp (-x) * Real.exp x :=
                    mul_lt_mul_of_pos_right h_ineq (Real.exp_pos x)
                  have hmul1 : Real.exp (-x) * Real.exp x = 1 := by
                    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
                  linarith
            have h0 : φ 0 = 0 := by simp [φ]
            rw [← h0]
            exact hφ_strict Set.self_mem_Ici (Set.mem_Ici.mpr ht_pos.le) ht_pos
          exact mul_pos ht_pos haux
        rw [hq.deriv]
        exact div_pos hnum_pos (pow_pos (sq_pos_of_pos ht_pos) 2)
    refine hmono_g.congr fun t ht ↦ ?_
    rw [potential_expNonlinearity, abs_of_pos ht]
  rw [isRayStrictlyIncreasing_iff]
  refine ⟨fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_, hpos_mono⟩
  have h1 : 0 < -t₂ := neg_pos.mpr ht₂
  have h2 : 0 < -t₁ := neg_pos.mpr ht₁
  have hlt' : -t₂ < -t₁ := neg_lt_neg hlt
  change potential expNonlinearity t₂ / t₂ ^ 2 < potential expNonlinearity t₁ / t₁ ^ 2
  have heven1 : potential expNonlinearity t₁ / t₁ ^ 2 =
      potential expNonlinearity (-t₁) / (-t₁) ^ 2 := by
    rw [potential_neg_arg_of_odd odd_expNonlinearity, neg_sq]
  have heven2 : potential expNonlinearity t₂ / t₂ ^ 2 =
      potential expNonlinearity (-t₂) / (-t₂) ^ 2 := by
    rw [potential_neg_arg_of_odd odd_expNonlinearity, neg_sq]
  rw [heven1, heven2]
  exact hpos_mono h1 h2 hlt'

/-- `expNonlinearity` satisfies `ExistsSupercriticalPoint N` in every dimension $N$. -/
theorem existsSupercriticalPoint_expNonlinearity (N : ℕ) :
    ExistsSupercriticalPoint N expNonlinearity := by
  refine existsSupercriticalPoint_of_tendsto_atTop N ?_
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp t / t ^ 2) atTop atTop :=
    Real.tendsto_exp_div_pow_atTop 2
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp t / t ^ 2 - (1 / 2 : ℝ) - 1 / t - 1 / t ^ 2)
      atTop atTop := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) + 1 / t + 1 / t ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
      have ha : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have hb : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t ^ 2) atTop (𝓝 0) := by
        have hp2 : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
          tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)
        exact (tendsto_inv_atTop_zero.comp hp2).congr fun t ↦ (one_div _).symm
      have hsum := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add ha).add hb
      simpa using hsum
    have hsub : Tendsto (fun t : ℝ ↦ (Real.exp t / t ^ 2) - ((1 / 2 : ℝ) + 1 / t + 1 / t ^ 2))
        atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      have h0' : ∀ᶠ t : ℝ in atTop, dist ((1 / 2 : ℝ) + 1 / t + 1 / t ^ 2) (1 / 2 : ℝ) < 1 :=
        h0 (Metric.ball_mem_nhds (1 / 2 : ℝ) zero_lt_one)
      have h1' : ∀ᶠ t : ℝ in atTop, b + 3 / 2 ≤ Real.exp t / t ^ 2 :=
        Filter.tendsto_atTop.mp h1 (b + 3 / 2)
      filter_upwards [h0', h1'] with t ht0 ht1
      rw [Real.dist_eq] at ht0
      have ht_le : (1 / 2 : ℝ) + 1 / t + 1 / t ^ 2 ≤ 3 / 2 := by
        linarith [(abs_lt.mp ht0).2]
      linarith
    refine hsub.congr fun t ↦ by ring
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [potential_expNonlinearity, abs_of_pos ht]
  field_simp [ht.ne']

end BenchmarkNonlinearities

end Papers.arxiv_2507_01591
