module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roblêdo Mak's Miranda Sette, "Summable Orbits
   and the Minimal Caristi Potential", arXiv:2512.18153 (v2),
   https://arxiv.org/abs/2512.18153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.BoydWong
public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import Papers.arxiv_2512_18153.OrbitSummability

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summable Comparison Contractions and the Boundary Example

This module formalizes Section 5 of Sette, *Summable Orbits and the Minimal Caristi Potential*
(`arXiv:2512.18153v2`), under standard Lean axioms.

We connect Berinde's $(c)$-comparison functions (`IsCComparisonFunction`) to the paper's summable
comparison functions (Definition 5.1), derive Bianchini–Grandolfi contractions (Corollary 5.1) and
the Banach contraction principle (Corollary 5.2) directly from the orbit-summability fixed point
criterion (`OrbitSummability.exists_tendsto_iterate_and_isFixedPt_of_orbitPotential_lt_top`), and
formalize the boundary example $\psi(t) = t / (1 + t)$ (Example 5.1) showing that Boyd–Wong and
Matkowski contractions need not admit summable comparison bounds.

## Main declarations

* `Papers.arxiv_2512_18153.isCComparisonFunction_apply_lt_self`,
  `Papers.arxiv_2512_18153.isCComparisonFunction_continuousWithinAt_zero`,
  `Papers.arxiv_2512_18153.isCComparisonFunction_iff_summableComparison`: characterization of
  summable comparison functions (Definition 5.1) in terms of `IsCComparisonFunction`.
* `Papers.arxiv_2512_18153.continuous_of_dist_le_isCComparisonFunction`,
  `Papers.arxiv_2512_18153.continuous_orbitGap_of_dist_le_isCComparisonFunction`,
  `Papers.arxiv_2512_18153.lowerSemicontinuous_orbitPotential_of_dist_le_isCComparisonFunction`,
  `Papers.arxiv_2512_18153.orbitGap_le_iterate_of_dist_le_isCComparisonFunction`,
  `Papers.arxiv_2512_18153.hasSummableOrbit_of_dist_le_isCComparisonFunction`,
  `Papers.arxiv_2512_18153.bianchini_grandolfi_contraction`,
  `Papers.arxiv_2512_18153.bianchini_grandolfi_existsUnique_fixedPt`: Corollary 5.1
  (Bianchini–Grandolfi contractions) proved via orbit summability.
* `Papers.arxiv_2512_18153.banach_contraction_principle`,
  `Papers.arxiv_2512_18153.banach_contraction_principle_tendsto`,
  `Papers.arxiv_2512_18153.banach_contraction_principle_of_contractingWith`: Corollary 5.2
  (Banach contraction principle) deduced from Bianchini–Grandolfi contractions, including the
  Mathlib `ContractingWith` bridge.
* `Papers.arxiv_2512_18153.ratComparison_eq_div_one_add`,
  `Papers.arxiv_2512_18153.continuousOn_ratComparison`,
  `Papers.arxiv_2512_18153.strictMonoOn_ratComparison`,
  `Papers.arxiv_2512_18153.ratComparison_lt_self`,
  `Papers.arxiv_2512_18153.isBoydWongFunction_ratComparison`,
  `Papers.arxiv_2512_18153.ratComparison_iterate_eq_div_one_add_mul`,
  `Papers.arxiv_2512_18153.tendsto_ratComparison_iterate_zero`,
  `Papers.arxiv_2512_18153.existsUnique_fixedPt_of_dist_le_ratComparison`,
  `Papers.arxiv_2512_18153.not_summable_ratComparison_iterate`,
  `Papers.arxiv_2512_18153.not_isCComparisonFunction_ratComparison_witness`: Example 5.1
  analyzing $\psi(t) = t / (1 + t)$ as a Boyd–Wong and Matkowski gauge whose iterates diverge for
  every $t > 0$.
* `Papers.arxiv_2512_18153.exists_nontrivial_bianchini_grandolfi_witness`,
  `Papers.arxiv_2512_18153.exists_nonBanach_ratComparison_contraction_witness`,
  `Papers.arxiv_2512_18153.BoundaryUltrametric`,
  `Papers.arxiv_2512_18153.boundaryShift`,
  `Papers.arxiv_2512_18153.dist_boundaryShift_eq`,
  `Papers.arxiv_2512_18153.not_hasSummableOrbit_boundaryShift_term_zero`,
  `Papers.arxiv_2512_18153.orbitPotential_boundaryShift_term_zero`: joint non-vacuity and
  separating witnesses, including a complete ultrametric `ratComparison` contraction with a
  non-summable forward orbit.

## Source correspondence

From `summable_orbits.tex` (`arXiv:2512.18153v2`, Section 5,
lines 296–364):

* Definition 5.1 (lines 301–309): `isCComparisonFunction_apply_lt_self`,
  `isCComparisonFunction_continuousWithinAt_zero`, `isCComparisonFunction_iff_summableComparison`.
* Corollary 5.1 (`\label{cor:bg}`, lines 311–334): `continuous_of_dist_le_isCComparisonFunction`,
  `continuous_orbitGap_of_dist_le_isCComparisonFunction`,
  `lowerSemicontinuous_orbitPotential_of_dist_le_isCComparisonFunction`,
  `orbitGap_le_iterate_of_dist_le_isCComparisonFunction`,
  `hasSummableOrbit_of_dist_le_isCComparisonFunction`, `bianchini_grandolfi_contraction`,
  `bianchini_grandolfi_existsUnique_fixedPt`.
* Corollary 5.2 (`\label{cor:banach}`, lines 336–344): `banach_contraction_principle`,
  `banach_contraction_principle_tendsto`, `banach_contraction_principle_of_contractingWith`.
* Example 5.1 (`\label{ex:boundary}`, lines 350–363): `ratComparison_eq_div_one_add`,
  `continuousOn_ratComparison`, `strictMonoOn_ratComparison`, `ratComparison_lt_self`,
  `isBoydWongFunction_ratComparison`, `ratComparison_iterate_eq_div_one_add_mul`,
  `tendsto_ratComparison_iterate_zero`, `existsUnique_fixedPt_of_dist_le_ratComparison`,
  `not_summable_ratComparison_iterate`, `not_isCComparisonFunction_ratComparison_witness`.

## Formalization notes

None.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace Papers.arxiv_2512_18153

/-! ### Definition 5.1: Summable comparison functions -/

section SummableComparison

/-- Every summable comparison function (`IsCComparisonFunction`) satisfies `ψ t < t` for all
`t > 0`. -/
theorem isCComparisonFunction_apply_lt_self {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    {t : ℝ} (ht : 0 < t) : ψ t < t :=
  hψ.isComparisonFunction.apply_lt_self ht

/-- Every summable comparison function (`IsCComparisonFunction`) is continuous within
`Set.Ici 0` at `0`. -/
theorem isCComparisonFunction_continuousWithinAt_zero {ψ : ℝ → ℝ}
    (hψ : IsCComparisonFunction ψ) :
    ContinuousWithinAt ψ (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, hψ.isComparisonFunction.map_zero]
  exact hψ.isComparisonFunction.tendsto_nhdsWithin_zero

/-- Characterization of `IsCComparisonFunction` as a summable comparison function: nondecreasing on
`[0, ∞)`, mapping `0` to `0`, continuous at `0` within `[0, ∞)`, and having summable iterates
at every `t ≥ 0`. -/
theorem isCComparisonFunction_iff_summableComparison {ψ : ℝ → ℝ} :
    IsCComparisonFunction ψ ↔
      Set.MapsTo ψ (Set.Ici 0) (Set.Ici 0) ∧ MonotoneOn ψ (Set.Ici 0) ∧
        ψ 0 = 0 ∧ ContinuousWithinAt ψ (Set.Ici 0) 0 ∧
        ∀ t ≥ 0, Summable (fun n : ℕ ↦ (ψ^[n]) t) :=
  ⟨fun hψ ↦ ⟨hψ.mapsTo, hψ.monotoneOn, hψ.isComparisonFunction.map_zero,
      isCComparisonFunction_continuousWithinAt_zero hψ, fun _ ht ↦ hψ.summable_iterate ht⟩,
    fun ⟨hmaps, hmono, _, _, hsum⟩ ↦ isCComparisonFunction_iff.mpr ⟨hmaps, hmono, hsum⟩⟩

end SummableComparison

/-! ### Corollary 5.1: Bianchini–Grandolfi contractions -/

section BianchiniGrandolfi

/-- A self-map dominated in distance by a summable comparison function `ψ` is continuous, since
`ψ 0 = 0` and `ψ` is right-continuous at `0`. -/
theorem continuous_of_dist_le_isCComparisonFunction {M : Type*} [PseudoMetricSpace M]
    {f : M → M} {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ψ (dist x y)) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (isCComparisonFunction_continuousWithinAt_zero hψ) ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hψ0 : ψ 0 = 0 := hψ.isComparisonFunction.map_zero
  have hnonneg : 0 ≤ ψ (dist y x) := hψ.mapsTo (dist_nonneg : dist y x ∈ Set.Ici 0)
  have hψ_lt : dist (ψ (dist y x)) (ψ 0) < ε :=
    hball (dist_nonneg : dist y x ∈ Set.Ici 0)
      (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hy)
  rw [hψ0, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hψ_lt
  exact (hdist y x).trans_lt hψ_lt

/-- Every orbit gap `orbitGap f n` of a Bianchini–Grandolfi contraction is continuous. -/
theorem continuous_orbitGap_of_dist_le_isCComparisonFunction {M : Type*} [MetricSpace M]
    {f : M → M} {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ψ (dist x y)) (n : ℕ) :
    Continuous (orbitGap f n) := by
  have hf : Continuous f := continuous_of_dist_le_isCComparisonFunction hψ hdist
  rw [orbitGap_def]
  exact (hf.iterate n).dist (hf.iterate (n + 1))

/-- The orbit potential `orbitPotential f` of a Bianchini–Grandolfi contraction is lower
semicontinuous. -/
theorem lowerSemicontinuous_orbitPotential_of_dist_le_isCComparisonFunction
    {M : Type*} [MetricSpace M] {f : M → M} {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ψ (dist x y)) :
    LowerSemicontinuous (orbitPotential f) :=
  lowerSemicontinuous_orbitPotential fun n ↦
    (continuous_orbitGap_of_dist_le_isCComparisonFunction hψ hdist n).lowerSemicontinuous

/-- Inductively, the `n`-th orbit gap of a Bianchini–Grandolfi contraction at `x` is bounded above
by `(ψ^[n]) (dist x (f x))`. -/
theorem orbitGap_le_iterate_of_dist_le_isCComparisonFunction
    {M : Type*} [MetricSpace M] {f : M → M} {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ψ (dist x y)) (n : ℕ) (x : M) :
    orbitGap f n x ≤ (ψ^[n]) (dist x (f x)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [orbitGap_apply, Function.iterate_succ_apply' ψ k,
      Function.iterate_succ_apply' f k, Function.iterate_succ_apply' f (k + 1)]
    refine (hdist (f^[k] x) (f^[k + 1] x)).trans ?_
    rw [← orbitGap_apply]
    exact hψ.monotoneOn (orbitGap_nonneg f k x)
      (hψ.isComparisonFunction.iterate_nonneg k dist_nonneg) ih

/-- Every point in a Bianchini–Grandolfi contraction has a summable forward orbit. -/
theorem hasSummableOrbit_of_dist_le_isCComparisonFunction
    {M : Type*} [MetricSpace M] {f : M → M} {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ψ (dist x y)) (x : M) :
    HasSummableOrbit f x := by
  rw [hasSummableOrbit_iff_summable_orbitGap]
  exact Summable.of_nonneg_of_le (fun n ↦ orbitGap_nonneg f n x)
    (fun n ↦ orbitGap_le_iterate_of_dist_le_isCComparisonFunction hψ hdist n x)
    (hψ.summable_iterate dist_nonneg)

/-- Bianchini–Grandolfi fixed point theorem: on a nonempty complete metric space, a self-map
satisfying `dist (f x) (f y) ≤ ψ (dist x y)` for a summable comparison function `ψ` admits a unique
fixed point `p`, and every Picard orbit `n ↦ f^[n] x` converges to `p`. -/
theorem bianchini_grandolfi_contraction {M : Type*} [MetricSpace M] [CompleteSpace M]
    [Nonempty M] {f : M → M} {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ψ (dist x y)) :
    ∃ p : M, IsFixedPt f p ∧ (∀ q : M, IsFixedPt f q → q = p) ∧
      ∀ x : M, Filter.Tendsto (fun n : ℕ ↦ f^[n] x) Filter.atTop (nhds p) := by
  have hlsc := lowerSemicontinuous_orbitPotential_of_dist_le_isCComparisonFunction hψ hdist
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨p, _, hp_fix⟩ := exists_tendsto_iterate_and_isFixedPt_of_orbitPotential_lt_top hlsc
    (hasSummableOrbit_iff.mp (hasSummableOrbit_of_dist_le_isCComparisonFunction hψ hdist x₀))
  have hp_uniq : ∀ q : M, IsFixedPt f q → q = p := by
    intro q hq
    by_contra hne
    have hpos : 0 < dist q p := dist_pos.mpr hne
    have hle : dist q p ≤ ψ (dist q p) := by
      simpa [hq.eq, hp_fix.eq] using hdist q p
    exact (isCComparisonFunction_apply_lt_self hψ hpos).not_ge hle
  refine ⟨p, hp_fix, hp_uniq, fun x ↦ ?_⟩
  obtain ⟨pₓ, hx_tend, hpx_fix⟩ := exists_tendsto_iterate_and_isFixedPt_of_orbitPotential_lt_top
    hlsc (hasSummableOrbit_iff.mp (hasSummableOrbit_of_dist_le_isCComparisonFunction hψ hdist x))
  rwa [hp_uniq pₓ hpx_fix] at hx_tend

/-- Uniqueness-packaged Bianchini–Grandolfi fixed point theorem: every Bianchini–Grandolfi
contraction on a nonempty complete metric space has a unique fixed point. -/
theorem bianchini_grandolfi_existsUnique_fixedPt {M : Type*} [MetricSpace M] [CompleteSpace M]
    [Nonempty M] {f : M → M} {ψ : ℝ → ℝ} (hψ : IsCComparisonFunction ψ)
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ψ (dist x y)) :
    ∃! p : M, IsFixedPt f p := by
  obtain ⟨p, hp, huniq, _⟩ := bianchini_grandolfi_contraction hψ hdist
  exact ⟨p, hp, huniq⟩

end BianchiniGrandolfi

/-! ### Corollary 5.2: Banach contraction principle -/

section BanachContraction

/-- Banach contraction principle: deduced from Bianchini–Grandolfi contractions using the linear
summable comparison function `t ↦ c * t` for `0 ≤ c < 1`. -/
theorem banach_contraction_principle {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    {f : M → M} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ c * dist x y) :
    ∃! p : M, IsFixedPt f p :=
  bianchini_grandolfi_existsUnique_fixedPt (isCComparisonFunction_const_mul hc0 hc1) hdist

/-- Picard-convergence form of the Banach contraction principle: every Banach contraction on a
nonempty complete metric space has a unique fixed point `p`, and every Picard orbit converges
to `p`. -/
theorem banach_contraction_principle_tendsto {M : Type*} [MetricSpace M] [CompleteSpace M]
    [Nonempty M] {f : M → M} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ c * dist x y) :
    ∃ p : M, IsFixedPt f p ∧ (∀ q : M, IsFixedPt f q → q = p) ∧
      ∀ x : M, Filter.Tendsto (fun n : ℕ ↦ f^[n] x) Filter.atTop (nhds p) :=
  bianchini_grandolfi_contraction (isCComparisonFunction_const_mul hc0 hc1) hdist

/-- Bridge from Mathlib's `ContractingWith K f` to `banach_contraction_principle`. -/
theorem banach_contraction_principle_of_contractingWith {M : Type*} [MetricSpace M]
    [CompleteSpace M] [Nonempty M] {K : ℝ≥0} {f : M → M} (hf : ContractingWith K f) :
    ∃! p : M, IsFixedPt f p :=
  banach_contraction_principle K.coe_nonneg (NNReal.coe_lt_one.mpr hf.1) hf.dist_le_mul

end BanachContraction

/-! ### Example 5.1: Boundary example `ψ(t) = t / (1 + t)` -/

section BoundaryExample

/-- Rewriting `ratComparison t = t / (t + 1)` in the paper's form `t / (1 + t)`. -/
theorem ratComparison_eq_div_one_add (t : ℝ) : ratComparison t = t / (1 + t) := by
  rw [ratComparison_apply, add_comm]

/-- `ratComparison` is continuous on `[0, ∞)`. -/
theorem continuousOn_ratComparison : ContinuousOn ratComparison (Set.Ici 0) :=
  isDFunction_ratComparison.continuousOn

/-- `ratComparison` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_ratComparison : StrictMonoOn ratComparison (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [ratComparison_apply, ratComparison_apply, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- `ratComparison t < t` for every `t > 0`. -/
theorem ratComparison_lt_self {t : ℝ} (ht : 0 < t) : ratComparison t < t :=
  isComparisonFunction_ratComparison.apply_lt_self ht

/-- `ratComparison` is a Boyd–Wong control function. -/
theorem isBoydWongFunction_ratComparison : IsBoydWongFunction ratComparison :=
  isDFunction_ratComparison.isBoydWongFunction (fun _ ht ↦ ratComparison_lt_self ht)

/-- Closed form `(ratComparison^[n]) t = t / (1 + n * t)` for `t ≥ 0`. -/
theorem ratComparison_iterate_eq_div_one_add_mul {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (ratComparison^[n]) t = t / (1 + (n : ℝ) * t) := by
  rw [ratComparison_iterate n ht, add_comm ((n : ℝ) * t) 1]

/-- For every `t ≥ 0`, `(ratComparison^[n]) t → 0` as `n → ∞`. -/
theorem tendsto_ratComparison_iterate_zero {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun n : ℕ ↦ (ratComparison^[n]) t) Filter.atTop (nhds 0) :=
  isBoydWongFunction_ratComparison.tendsto_iterate_of_nonneg ht

/-- Any map satisfying `dist (f x) (f y) ≤ ratComparison (dist x y)` is a Boyd–Wong
contraction. -/
theorem isBoydWongContraction_ratComparison_of_dist_le {M : Type*} [MetricSpace M] {f : M → M}
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ratComparison (dist x y)) :
    IsBoydWongContraction ratComparison f :=
  ⟨isBoydWongFunction_ratComparison, hdist⟩

/-- Any map satisfying `dist (f x) (f y) ≤ ratComparison (dist x y)` is also a Matkowski
`φ`-contraction. -/
theorem isPhiContraction_ratComparison_of_dist_le {M : Type*} [MetricSpace M] {f : M → M}
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ratComparison (dist x y)) :
    IsPhiContraction ratComparison f :=
  ⟨isComparisonFunction_ratComparison, hdist⟩

/-- Any map on a nonempty complete metric space satisfying `dist (f x) (f y) ≤ ratComparison
(dist x y)` has a unique fixed point (via Boyd–Wong, and equivalently via Matkowski's fixed point
theorem `IsPhiContraction.existsUnique_fixedPt`). -/
theorem existsUnique_fixedPt_of_dist_le_ratComparison {M : Type*} [MetricSpace M]
    [CompleteSpace M] [Nonempty M] {f : M → M}
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ratComparison (dist x y)) :
    ∃! p : M, IsFixedPt f p :=
  (isBoydWongContraction_ratComparison_of_dist_le hdist).existsUnique_fixedPt

/-- Matkowski-theorem derivation of fixed-point uniqueness for `ratComparison` contractions on a
nonempty complete metric space. -/
theorem existsUnique_fixedPt_of_dist_le_ratComparison_via_matkowski {M : Type*} [MetricSpace M]
    [CompleteSpace M] [Nonempty M] {f : M → M}
    (hdist : ∀ x y : M, dist (f x) (f y) ≤ ratComparison (dist x y)) :
    ∃! p : M, IsFixedPt f p :=
  (isPhiContraction_ratComparison_of_dist_le hdist).existsUnique_fixedPt

/-- For every `t > 0`, the iterate series `∑' n, (ratComparison^[n]) t` diverges. -/
theorem not_summable_ratComparison_iterate {t : ℝ} (ht : 0 < t) :
    ¬ Summable (fun n : ℕ ↦ (ratComparison^[n]) t) := by
  intro hsum
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / t)
  have hkt : 1 ≤ (k : ℝ) * t := (div_le_iff₀ ht).mp hk
  have hpos_k : (0 : ℝ) < k := by nlinarith
  have hle : ∀ n : ℕ, ((n + k : ℕ) : ℝ)⁻¹ ≤ (ratComparison^[n]) t := fun n ↦ by
    rw [ratComparison_iterate_eq_div_one_add_mul ht.le, inv_eq_one_div]
    have hcast : ((n + k : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := by push_cast; ring
    have hnk_pos : (0 : ℝ) < (n + k : ℕ) := by
      rw [hcast]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden_pos : (0 : ℝ) < 1 + (n : ℝ) * t := by positivity
    rw [div_le_div_iff₀ hnk_pos hden_pos, hcast]
    linarith
  have hsum_tail : Summable (fun n : ℕ ↦ ((n + k : ℕ) : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hle hsum
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff k).mp hsum_tail)

/-- `ratComparison` is not a summable comparison function (`IsCComparisonFunction`). -/
theorem not_isCComparisonFunction_ratComparison_witness :
    ¬ IsCComparisonFunction ratComparison :=
  not_isCComparisonFunction_ratComparison

end BoundaryExample

/-! ### Joint non-vacuity and separating witnesses -/

section Witnesses

/-- `absDivMap` is a Boyd–Wong contraction with control function `ratComparison`. -/
theorem isBoydWongContraction_ratComparison_absDivMap :
    IsBoydWongContraction ratComparison absDivMap :=
  isBoydWongContraction_ratComparison_of_dist_le fun x y ↦ by
    simpa only [ratComparison_apply] using dist_absDivMap_le x y

/-- `absDivMap` admits a unique fixed point in `ℝ`. -/
theorem existsUnique_fixedPt_absDivMap : ∃! p : ℝ, IsFixedPt absDivMap p :=
  existsUnique_fixedPt_of_dist_le_ratComparison fun x y ↦ by
    simpa only [ratComparison_apply] using dist_absDivMap_le x y

/-- Non-vacuity witness for Bianchini–Grandolfi and Banach contractions on `ℝ` via `x ↦ x / 2`. -/
theorem exists_nontrivial_bianchini_grandolfi_witness :
    ∃ (f : ℝ → ℝ) (ψ : ℝ → ℝ),
      IsCComparisonFunction ψ ∧
        (∀ x y : ℝ, dist (f x) (f y) ≤ ψ (dist x y)) ∧
        (∀ x : ℝ, HasSummableOrbit f x) ∧
        (∃! p : ℝ, IsFixedPt f p) ∧
        f ≠ id := by
  let f : ℝ → ℝ := fun x ↦ x / 2
  let ψ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t
  have hψ : IsCComparisonFunction ψ := isCComparisonFunction_const_mul (by norm_num) (by norm_num)
  have hdist : ∀ x y : ℝ, dist (f x) (f y) ≤ ψ (dist x y) := fun x y ↦ by
    dsimp [f, ψ]
    rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hne_id : f ≠ id := fun h ↦ by
    have h1 := congrFun h 1
    dsimp [f] at h1
    linarith
  exact ⟨f, ψ, hψ, hdist, hasSummableOrbit_of_dist_le_isCComparisonFunction hψ hdist,
    bianchini_grandolfi_existsUnique_fixedPt hψ hdist, hne_id⟩

/-- Separating witness for the rational boundary comparison function `ratComparison`: `absDivMap`
on `ℝ` is a Boyd–Wong and Matkowski contraction with control `ratComparison` and a unique fixed
point, fails every linear Banach contraction bound `c < 1`, and `ratComparison` is not a summable
comparison function since its iterates diverge for every `t > 0`. -/
theorem exists_nonBanach_ratComparison_contraction_witness :
    IsBoydWongContraction ratComparison absDivMap ∧
      IsPhiContraction ratComparison absDivMap ∧
      (∃! p : ℝ, IsFixedPt absDivMap p) ∧
      (¬ ∃ c < (1 : ℝ), ∀ x y : ℝ, dist (absDivMap x) (absDivMap y) ≤ c * dist x y) ∧
      ¬ IsCComparisonFunction ratComparison ∧
      ∀ t > (0 : ℝ), ¬ Summable (fun n : ℕ ↦ (ratComparison^[n]) t) :=
  ⟨isBoydWongContraction_ratComparison_absDivMap, isPhiContraction_ratComparison_absDivMap,
    existsUnique_fixedPt_absDivMap, not_exists_lt_one_dist_absDivMap_le_mul,
    not_isCComparisonFunction_ratComparison_witness, fun _ ht ↦
      not_summable_ratComparison_iterate ht⟩

/-- Elements of the harmonic ultrametric space `ℕ ∪ {∞}`, witnessing a `ratComparison`
contraction with a non-summable forward orbit. -/
inductive BoundaryUltrametric : Type
  | term (n : ℕ) : BoundaryUltrametric
  | limit : BoundaryUltrametric
  deriving DecidableEq

instance : Nonempty BoundaryUltrametric :=
  ⟨BoundaryUltrametric.limit⟩

instance : Nontrivial BoundaryUltrametric :=
  ⟨BoundaryUltrametric.term 0, BoundaryUltrametric.limit, by simp⟩

/-- Ultrametric weight `1 / (1 + n)` on `term n` and `0` at `limit`. -/
noncomputable def boundaryWeight : BoundaryUltrametric → ℝ
  | .term n => 1 / (1 + (n : ℝ))
  | .limit => 0

/-- Value of `boundaryWeight` at `BoundaryUltrametric.term n`. -/
@[simp, grind =]
theorem boundaryWeight_term (n : ℕ) :
    boundaryWeight (.term n) = 1 / (1 + (n : ℝ)) := by
  rfl

/-- Value of `boundaryWeight` at `BoundaryUltrametric.limit`. -/
@[simp, grind =]
theorem boundaryWeight_limit : boundaryWeight .limit = 0 := by
  rfl

private lemma boundaryWeight_nonneg (x : BoundaryUltrametric) : 0 ≤ boundaryWeight x := by
  cases x with
  | term n => simp only [boundaryWeight_term]; positivity
  | limit => simp

private lemma boundaryWeight_pos_of_ne_limit {x : BoundaryUltrametric} (hx : x ≠ .limit) :
    0 < boundaryWeight x := by
  cases x with
  | term n => simp only [boundaryWeight_term]; positivity
  | limit => exact (hx rfl).elim

/-- Ultrametric distance on `BoundaryUltrametric`: `0` on the diagonal and
`max (boundaryWeight x) (boundaryWeight y)` for distinct points. -/
noncomputable def boundaryDist (x y : BoundaryUltrametric) : ℝ :=
  if x = y then 0 else max (boundaryWeight x) (boundaryWeight y)

/-- Function-level unfolding of `boundaryDist`. -/
theorem boundaryDist_def :
    boundaryDist = fun x y : BoundaryUltrametric ↦
      if x = y then 0 else max (boundaryWeight x) (boundaryWeight y) := by
  rfl

/-- Diagonal distance on `BoundaryUltrametric` vanishes. -/
@[simp, grind =]
theorem boundaryDist_self (x : BoundaryUltrametric) : boundaryDist x x = 0 := by
  simp [boundaryDist]

/-- Distance between distinct points of `BoundaryUltrametric`. -/
theorem boundaryDist_of_ne {x y : BoundaryUltrametric} (hxy : x ≠ y) :
    boundaryDist x y = max (boundaryWeight x) (boundaryWeight y) := by
  simp [boundaryDist, hxy]

private lemma boundaryDist_nonneg (x y : BoundaryUltrametric) : 0 ≤ boundaryDist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [boundaryDist_of_ne hxy]
    exact le_max_of_le_left (boundaryWeight_nonneg x)

/-- Symmetry of `boundaryDist`. -/
theorem boundaryDist_comm (x y : BoundaryUltrametric) :
    boundaryDist x y = boundaryDist y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [boundaryDist_of_ne hxy, boundaryDist_of_ne (Ne.symm hxy), max_comm]

/-- Triangle inequality for `boundaryDist` (in fact an ultrametric inequality). -/
theorem boundaryDist_triangle (x y z : BoundaryUltrametric) :
    boundaryDist x z ≤ boundaryDist x y + boundaryDist y z := by
  have hultra : boundaryDist x z ≤ max (boundaryDist x y) (boundaryDist y z) := by
    by_cases hxz : x = z
    · subst hxz; simp [boundaryDist_nonneg]
    · by_cases hxy : x = y
      · subst hxy; simp
      · by_cases hyz : y = z
        · subst hyz; simp
        · rw [boundaryDist_of_ne hxz, boundaryDist_of_ne hxy, boundaryDist_of_ne hyz]
          exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
            (le_trans (le_max_right _ _) (le_max_right _ _))
  exact hultra.trans (max_le (le_add_of_nonneg_right (boundaryDist_nonneg y z))
    (le_add_of_nonneg_left (boundaryDist_nonneg x y)))

/-- Separability of `boundaryDist`: zero distance implies equality. -/
theorem eq_of_boundaryDist_eq_zero {x y : BoundaryUltrametric} (h : boundaryDist x y = 0) :
    x = y := by
  by_contra hne
  rw [boundaryDist_of_ne hne] at h
  cases x with
  | term n =>
    have hpos : 0 < boundaryWeight (.term n) := boundaryWeight_pos_of_ne_limit (by simp)
    linarith [le_max_left (boundaryWeight (.term n)) (boundaryWeight y)]
  | limit =>
    have hy : y ≠ .limit := fun hy ↦ hne hy.symm
    have hpos : 0 < boundaryWeight y := boundaryWeight_pos_of_ne_limit hy
    linarith [le_max_right (boundaryWeight .limit) (boundaryWeight y)]

noncomputable instance : MetricSpace BoundaryUltrametric where
  dist := boundaryDist
  dist_self := boundaryDist_self
  dist_comm := boundaryDist_comm
  dist_triangle := boundaryDist_triangle
  eq_of_dist_eq_zero := eq_of_boundaryDist_eq_zero

/-- Unfolding of `dist` on `BoundaryUltrametric` to `boundaryDist`. -/
@[simp]
theorem boundaryUltrametric_dist_eq (x y : BoundaryUltrametric) :
    dist x y = boundaryDist x y := by
  rfl

instance : CompleteSpace BoundaryUltrametric := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  by_cases hev : ∃ N : ℕ, ∀ n ≥ N, u n = u N
  · obtain ⟨N, hN⟩ := hev
    refine ⟨u N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
    simpa [hN n hn] using hε
  · push Not at hev
    refine ⟨.limit, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    have hK' : 1 / (1 + (K : ℝ)) < ε := by simpa [add_comm] using hK
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / (1 + (K : ℝ))) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    cases h_un : u n with
    | limit => simpa using hε
    | term m =>
      obtain ⟨j, hj_ge, hj_ne⟩ := hev n
      have hjN : N ≤ j := hn.trans hj_ge
      have hdist_nj : dist (u n) (u j) < 1 / (1 + (K : ℝ)) := hN n hn j hjN
      have hne_uj : (BoundaryUltrametric.term m) ≠ u j := by
        intro heq
        exact hj_ne (h_un.trans heq).symm
      have hw_le : boundaryWeight (.term m) ≤ dist (u n) (u j) := by
        rw [h_un, boundaryUltrametric_dist_eq, boundaryDist_of_ne hne_uj]
        exact le_max_left _ _
      have hlim_dist :
          dist (BoundaryUltrametric.term m) .limit = boundaryWeight (.term m) := by
        rw [boundaryUltrametric_dist_eq, boundaryDist_of_ne (by simp),
          boundaryWeight_limit, max_eq_left (boundaryWeight_nonneg _)]
      linarith

/-- Forward shift `term n ↦ term (n + 1)` fixing `limit` on `BoundaryUltrametric`. -/
def boundaryShift : BoundaryUltrametric → BoundaryUltrametric
  | .term n => .term (n + 1)
  | .limit => .limit

/-- Value of `boundaryShift` at `BoundaryUltrametric.term n`. -/
@[simp, grind =]
theorem boundaryShift_term (n : ℕ) : boundaryShift (.term n) = .term (n + 1) := by
  rfl

/-- Value of `boundaryShift` at `BoundaryUltrametric.limit`. -/
@[simp, grind =]
theorem boundaryShift_limit : boundaryShift .limit = .limit := by
  rfl

private lemma boundaryWeight_boundaryShift (x : BoundaryUltrametric) :
    boundaryWeight (boundaryShift x) = ratComparison (boundaryWeight x) := by
  cases x with
  | limit => simp [ratComparison_apply]
  | term n =>
    rw [boundaryShift_term, boundaryWeight_term, boundaryWeight_term, ratComparison_apply]
    have hn : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    field_simp
    push_cast
    ring

private lemma boundaryShift_injective : Function.Injective boundaryShift := by
  intro x y h
  cases x <;> cases y <;> simp_all

/-- Exact contraction identity `dist (boundaryShift x) (boundaryShift y) = ratComparison
(dist x y)` on `BoundaryUltrametric`. -/
theorem dist_boundaryShift_eq (x y : BoundaryUltrametric) :
    dist (boundaryShift x) (boundaryShift y) = ratComparison (dist x y) := by
  by_cases hxy : x = y
  · subst hxy
    simp [ratComparison_apply]
  · have hne : boundaryShift x ≠ boundaryShift y := fun h ↦ hxy (boundaryShift_injective h)
    rw [boundaryUltrametric_dist_eq, boundaryDist_of_ne hne, boundaryUltrametric_dist_eq,
      boundaryDist_of_ne hxy, boundaryWeight_boundaryShift, boundaryWeight_boundaryShift]
    rcases le_total (boundaryWeight x) (boundaryWeight y) with hle | hle
    · rw [max_eq_right hle, max_eq_right]
      exact isComparisonFunction_ratComparison.monotoneOn
        (boundaryWeight_nonneg x) (boundaryWeight_nonneg y) hle
    · rw [max_eq_left hle, max_eq_left]
      exact isComparisonFunction_ratComparison.monotoneOn
        (boundaryWeight_nonneg y) (boundaryWeight_nonneg x) hle

private lemma boundaryShift_iterate_term_zero (n : ℕ) :
    (boundaryShift^[n]) (.term 0) = .term n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

/-- `boundaryShift` is a Boyd–Wong contraction on `BoundaryUltrametric` with control
`ratComparison`. -/
theorem isBoydWongContraction_boundaryShift :
    IsBoydWongContraction ratComparison boundaryShift :=
  isBoydWongContraction_ratComparison_of_dist_le fun x y ↦ (dist_boundaryShift_eq x y).le

/-- `boundaryShift` is a Matkowski `φ`-contraction on `BoundaryUltrametric` with control
`ratComparison`. -/
theorem isPhiContraction_boundaryShift :
    IsPhiContraction ratComparison boundaryShift :=
  isPhiContraction_ratComparison_of_dist_le fun x y ↦ (dist_boundaryShift_eq x y).le

/-- `boundaryShift` has a unique fixed point in `BoundaryUltrametric` (namely `.limit`). -/
theorem existsUnique_fixedPt_boundaryShift :
    ∃! p : BoundaryUltrametric, IsFixedPt boundaryShift p :=
  existsUnique_fixedPt_of_dist_le_ratComparison fun x y ↦ (dist_boundaryShift_eq x y).le

/-- The forward orbit of `BoundaryUltrametric.term 0` under `boundaryShift` is not summable. -/
theorem not_hasSummableOrbit_boundaryShift_term_zero :
    ¬ HasSummableOrbit boundaryShift (.term 0) := by
  rw [hasSummableOrbit_iff_summable_orbitGap]
  have heq : (fun n : ℕ ↦ orbitGap boundaryShift n (.term 0)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ := funext fun n ↦ by
    rw [orbitGap_apply, boundaryShift_iterate_term_zero, boundaryShift_iterate_term_zero,
      boundaryUltrametric_dist_eq, boundaryDist_of_ne (by simp), boundaryWeight_term,
      boundaryWeight_term]
    have hle : 1 / (1 + ((n + 1 : ℕ) : ℝ)) ≤ 1 / (1 + (n : ℝ)) := by
      gcongr
      omega
    rw [max_eq_left hle, one_div]
    congr 1
    push_cast
    ring
  rw [heq]
  intro hsum
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsum)

/-- The orbit potential of `BoundaryUltrametric.term 0` under `boundaryShift` equals `⊤`. -/
theorem orbitPotential_boundaryShift_term_zero :
    orbitPotential boundaryShift (.term 0) = ⊤ := by
  by_contra hne
  exact not_hasSummableOrbit_boundaryShift_term_zero
    (hasSummableOrbit_iff.mpr (lt_top_iff_ne_top.mpr hne))

end Witnesses

end Papers.arxiv_2512_18153
