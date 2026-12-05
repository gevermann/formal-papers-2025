module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amira Abbas, Yanlin Chen, Tuyen Nguyen,
   Ronald de Wolf, "QuantumBoost: A lazy, yet fast, quantum algorithm for learning with weak
   hypotheses", arXiv:2510.05089v1, https://arxiv.org/abs/2510.05089v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# High-Density Measures, Smooth Distributions, and Bregman Projections

This module formalizes Section 2.2 (`def:highmeasures`, `def:smoothness`, `fact:density`,
Bregman projection, `thm:bregman`, `lem:implicit_rep`, `defn_approx`, `identity:KLRE`),
the sufficient condition for approximate Bregman projections from Section 3 (`main.tex:470-474`),
and Lemma `lem:RE_approx` (Section 4.1 and Appendix A.2) of `arXiv:2510.05089`
("QuantumBoost: A lazy, yet fast, quantum algorithm for learning with weak hypotheses" by
Amira Abbas, Yanlin Chen, Tuyen Nguyen, and Ronald de Wolf).

## Main definitions

- `IsDiscreteMeasure`, `weight`, `density`, `IsHighDensity` (`def:highmeasures`): discrete
  measures `M : X → [0, 1]` and the high-density set `Γ_ε`.
- `IsDistribution`, `IsSmooth` (`def:smoothness`): probability distributions and `ε`-smooth
  distributions `P_ε`.
- `inducedDist`: the normalized distribution `M / |M|`.
- `klDivReal`, `klDivENN`, `relEntropy`: discrete KL divergence (bridged 1:1 to Mathlib's
  `InformationTheory.klDiv`) and relative entropy.
- `IsBregmanProjection`, `scaleClip`: exact Bregman projection onto `Γ_ε` and its implicit
  scaling-and-clipping representation `min (1, c · N)`.
- `IsApproxBregmanProjection` (`defn_approx`): `α`-approximate Bregman projections onto `Γ_ε`.

## Main results

- `inducedDist_isSmooth` (`fact:density`): normalizing `M ∈ Γ_ε` yields an `ε`-smooth
  distribution.
- `klDiv_toFinMeasure_eq_klDivENN`: exact bridge to Mathlib's `InformationTheory.klDiv`.
- `klDivReal_eq_relEntropy` (`identity:KLRE`): exact KL–RE identity.
- `exists_smallest_scaleClip_density_eq`, `isBregmanProjection_scaleClip` (`lem:implicit_rep`),
  `bregman_pythagorean` (`thm:bregman`), and `existsUnique_bregmanProjection`: existence,
  uniqueness, implicit representation, and Pythagorean inequality for exact Bregman projections.
- `isApproxBregmanProjection_scaleClip`: Barak–Hardt–Kale sufficient condition
  (`ε ≤ μ(min(1, c̃ · N)) ≤ (1 + ζ) ε`).
- `re_approx_counterexample`: public counterexample showing the literal statement of
  `lem:RE_approx` (`main.tex:512-524`) fails without `|M^*| = ε m` (or scaling form), paired
  with sharp repairs `re_approx_of_weight_eq` and `re_approx_of_scaleClip`.
-/

public section

open Finset MeasureTheory InformationTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_05089

section DiscreteMeasures

variable {X : Type*} [Fintype X]

/-- A discrete measure on a finite set `X` takes values in `[0, 1]` (`def:highmeasures`). -/
@[expose] def IsDiscreteMeasure (M : X → ℝ) : Prop :=
  ∀ x, 0 ≤ M x ∧ M x ≤ 1

/-- Total weight `|M| = ∑ x, M x` of a function `M : X → ℝ` (`def:highmeasures`). -/
@[expose] def weight (M : X → ℝ) : ℝ :=
  ∑ x : X, M x

/-- Density `μ(M) = |M| / |X|` of a discrete measure `M` on `X` (`def:highmeasures`). -/
@[expose] noncomputable def density (M : X → ℝ) : ℝ :=
  weight M / (Fintype.card X : ℝ)

/-- High-density measures `Γ_ε = {M : X → [0, 1] | μ(M) ≥ ε}` (`def:highmeasures`). -/
@[expose] def IsHighDensity (ε : ℝ) (M : X → ℝ) : Prop :=
  IsDiscreteMeasure M ∧ ε ≤ density M

/-- A discrete probability distribution on a finite set `X`. -/
@[expose] def IsDistribution (D : X → ℝ) : Prop :=
  (∀ x, 0 ≤ D x) ∧ ∑ x : X, D x = 1

/-- Smooth distributions `P_ε = {D | ∀ x, D x ≤ 1 / (ε * |X|)}` (`def:smoothness`). -/
@[expose] def IsSmooth (ε : ℝ) (D : X → ℝ) : Prop :=
  IsDistribution D ∧ ∀ x, D x ≤ 1 / (ε * (Fintype.card X : ℝ))

/-- The normalized distribution `D_M(x) = M(x) / |M|` induced by a measure `M`. -/
@[expose] noncomputable def inducedDist (M : X → ℝ) (x : X) : ℝ :=
  M x / weight M

/-- Support size `|{x ∈ X | 0 < M x}|` of a measure `M`. -/
noncomputable def supportCard (M : X → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun x : X => 0 < M x).card

/-- If `M` is a discrete measure supported inside `{x | 0 < N x}`, then
`weight M ≤ supportCard N`. -/
theorem weight_le_supportCard {M N : X → ℝ} (hM : IsDiscreteMeasure M)
    (hac : ∀ x, N x ≤ 0 → M x = 0) :
    weight M ≤ (supportCard N : ℝ) := by
  classical
  rw [weight, supportCard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : 0 < N x
  · simp only [hx, ↓reduceIte, Nat.cast_one]; exact (hM x).2
  · simp only [hx, ↓reduceIte, Nat.cast_zero, hac x (not_lt.mp hx), le_rfl]

/-- Pointwise rescaled and clipped measure `x ↦ min 1 (c * N x)` (`lem:implicit_rep`). -/
@[expose] noncomputable def scaleClip (c : ℝ) (N : X → ℝ) (x : X) : ℝ :=
  min 1 (c * N x)

theorem weight_nonneg {M : X → ℝ} (hM : ∀ x, 0 ≤ M x) : 0 ≤ weight M :=
  Finset.sum_nonneg fun x _ => hM x

theorem weight_le_card {M : X → ℝ} (hM : IsDiscreteMeasure M) :
    weight M ≤ (Fintype.card X : ℝ) := by
  calc weight M = ∑ x : X, M x := rfl
    _ ≤ ∑ _x : X, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hM x).2
    _ = (Fintype.card X : ℝ) := by simp

theorem density_nonneg {M : X → ℝ} (hM : ∀ x, 0 ≤ M x) : 0 ≤ density M :=
  div_nonneg (weight_nonneg hM) (Nat.cast_nonneg _)

theorem density_le_one {M : X → ℝ} (hM : IsDiscreteMeasure M) : density M ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · simp [density, h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (weight_le_card hM)

theorem weight_pos_of_isHighDensity [Nonempty X] {ε : ℝ} (hε : 0 < ε)
    {M : X → ℝ} (hM : IsHighDensity ε M) : 0 < weight M := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hle : ε * Fintype.card X ≤ weight M := (le_div_iff₀ hcard).mp hM.2
  linarith [mul_pos hε hcard]

theorem weight_ge_mul_card_of_isHighDensity [Nonempty X] {ε : ℝ}
    {M : X → ℝ} (hM : IsHighDensity ε M) : ε * (Fintype.card X : ℝ) ≤ weight M := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  exact (le_div_iff₀ hcard).mp hM.2

/-- Induced distribution is a genuine probability distribution when `M ≥ 0` and `|M| > 0`. -/
theorem inducedDist_isDistribution {M : X → ℝ} (hM : ∀ x, 0 ≤ M x) (hw : 0 < weight M) :
    IsDistribution (inducedDist M) := by
  refine ⟨fun x => div_nonneg (hM x) hw.le, ?_⟩
  simp only [inducedDist, ← Finset.sum_div]
  exact div_self hw.ne'

/-- **Fact 3 (`fact:density`, `main.tex:305-307`)**: A high-density measure `M ∈ Γ_ε` induces an
`ε`-smooth probability distribution `D_M(x) = M(x) / |M|`. -/
theorem inducedDist_isSmooth [Nonempty X] {ε : ℝ} (hε : 0 < ε)
    {M : X → ℝ} (hM : IsHighDensity ε M) : IsSmooth ε (inducedDist M) := by
  have hw : 0 < weight M := weight_pos_of_isHighDensity hε hM
  refine ⟨inducedDist_isDistribution (fun x => (hM.1 x).1) hw, fun x => ?_⟩
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hge : ε * (Fintype.card X : ℝ) ≤ weight M := weight_ge_mul_card_of_isHighDensity hM
  calc inducedDist M x = M x / weight M := rfl
    _ ≤ 1 / weight M := div_le_div_of_nonneg_right (hM.1 x).2 hw.le
    _ ≤ 1 / (ε * (Fintype.card X : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hε hcard) hge

/-- Converse construction used in the proof of `thm:regret_lqb`: an `ε`-smooth distribution `D`
gives a high-density measure `M_D(x) = D(x) * ε * |X|` of weight `ε * |X|`. -/
theorem smooth_to_highDensity [Nonempty X] {ε : ℝ} (hε : 0 < ε)
    {D : X → ℝ} (hD : IsSmooth ε D) :
    let M : X → ℝ := fun x => D x * (ε * (Fintype.card X : ℝ))
    IsHighDensity ε M ∧ weight M = ε * (Fintype.card X : ℝ) ∧ inducedDist M = D := by
  intro M
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hεm : 0 < ε * (Fintype.card X : ℝ) := mul_pos hε hcard
  have hdisc : IsDiscreteMeasure M := fun x => by
    refine ⟨mul_nonneg (hD.1.1 x) hεm.le, ?_⟩
    calc D x * (ε * (Fintype.card X : ℝ))
        ≤ (1 / (ε * (Fintype.card X : ℝ))) * (ε * (Fintype.card X : ℝ)) :=
          mul_le_mul_of_nonneg_right (hD.2 x) hεm.le
      _ = 1 := one_div_mul_cancel hεm.ne'
  have hw : weight M = ε * (Fintype.card X : ℝ) := by
    simp only [weight, M, ← Finset.sum_mul, hD.1.2, one_mul]
  have hdens : density M = ε := by
    simp only [density, hw, mul_div_cancel_right₀ _ hcard.ne']
  have hind : inducedDist M = D := by
    funext x
    simp only [inducedDist, M, hw, mul_div_cancel_right₀ _ hεm.ne']
  exact ⟨⟨hdisc, hdens.ge⟩, hw, hind⟩

omit [Fintype X] in
theorem scaleClip_isDiscreteMeasure {c : ℝ} (hc : 0 ≤ c) {N : X → ℝ}
    (hN : ∀ x, 0 ≤ N x) : IsDiscreteMeasure (scaleClip c N) := fun x =>
  ⟨le_min zero_le_one (mul_nonneg hc (hN x)), min_le_left _ _⟩

omit [Fintype X] in
theorem scaleClip_one {N : X → ℝ} (hN : IsDiscreteMeasure N) :
    scaleClip 1 N = N := by
  funext x
  simp [scaleClip, (hN x).2]

omit [Fintype X] in
theorem scaleClip_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {N : X → ℝ} (hN : ∀ x, 0 ≤ N x) (x : X) :
    scaleClip c₁ N x ≤ scaleClip c₂ N x :=
  min_le_min_left 1 (mul_le_mul_of_nonneg_right hc (hN x))

theorem weight_scaleClip_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {N : X → ℝ} (hN : ∀ x, 0 ≤ N x) :
    weight (scaleClip c₁ N) ≤ weight (scaleClip c₂ N) :=
  Finset.sum_le_sum fun x _ => scaleClip_mono hc hN x

theorem density_scaleClip_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {N : X → ℝ} (hN : ∀ x, 0 ≤ N x) :
    density (scaleClip c₁ N) ≤ density (scaleClip c₂ N) :=
  div_le_div_of_nonneg_right (weight_scaleClip_mono hc hN) (Nat.cast_nonneg _)

/-- Sub-homogeneity of `c ↦ density (scaleClip c N)` on `(0, ∞)`:
`density (scaleClip c₂ N) ≤ (c₂ / c₁) * density (scaleClip c₁ N)` for `0 < c₁ ≤ c₂`. -/
theorem density_scaleClip_le_mul_div {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂)
    (N : X → ℝ) :
    density (scaleClip c₂ N) ≤ (c₂ / c₁) * density (scaleClip c₁ N) := by
  have hratio : 1 ≤ c₂ / c₁ := (one_le_div hc₁).mpr hle
  have hpt : ∀ x, scaleClip c₂ N x ≤ (c₂ / c₁) * scaleClip c₁ N x := fun x => by
    simp only [scaleClip]
    rcases le_or_gt (c₁ * N x) 1 with h | h
    · rw [min_eq_right h]
      calc min 1 (c₂ * N x) ≤ c₂ * N x := min_le_right _ _
        _ = (c₂ / c₁) * (c₁ * N x) := by field_simp
    · rw [min_eq_left h.le, mul_one]
      exact (min_le_left _ _).trans hratio
  have hsum : weight (scaleClip c₂ N) ≤ (c₂ / c₁) * weight (scaleClip c₁ N) := by
    calc weight (scaleClip c₂ N) ≤ ∑ x : X, (c₂ / c₁) * scaleClip c₁ N x :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (c₂ / c₁) * weight (scaleClip c₁ N) := (Finset.mul_sum _ _ _).symm
  rw [density, density, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

/-- Evaluation of `density` as the unweighted average over `X`. -/
theorem density_eq_sum_div (M : X → ℝ) :
    density M = (∑ x : X, M x) / (Fintype.card X : ℝ) := rfl

/-- The density of a constant measure `fun _ => c` on a nonempty finite set is `c`. -/
theorem density_const [Nonempty X] (c : ℝ) : density (fun _ : X => c) = c := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [density, weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- Pointwise inequality `a * M x ≤ N x` implies `a * density M ≤ density N`. -/
theorem mul_density_le_density {a : ℝ} {M N : X → ℝ} (h : ∀ x, a * M x ≤ N x) :
    a * density M ≤ density N := by
  simp only [density, weight, mul_div_assoc', Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

omit [Fintype X] in
/-- Scaling and clipping a zero entry yields zero. -/
theorem scaleClip_zero_of_eq_zero {c : ℝ} {M : X → ℝ} {x : X} (h : M x = 0) :
    scaleClip c M x = 0 := by
  simp [scaleClip, h]

omit [Fintype X] in
/-- Lower bound on `scaleClip c N x` from bounds `M₀ x ≤ 1` and `M₀ x ≤ c * N x`. -/
theorem le_scaleClip {c : ℝ} {M₀ N : X → ℝ} {x : X} (h1 : M₀ x ≤ 1) (h2 : M₀ x ≤ c * N x) :
    M₀ x ≤ scaleClip c N x :=
  le_min h1 h2

/-- The distribution induced by a nonzero constant measure is uniform on `X`. -/
theorem inducedDist_const [Nonempty X] {c : ℝ} (hc : c ≠ 0) (x : X) :
    inducedDist (fun _ : X => c) x = (Fintype.card X : ℝ)⁻¹ := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [inducedDist, weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hc, hcard]

/-- Scaling a probability distribution `D` by any nonzero scalar `a` leaves `inducedDist` fixed. -/
theorem inducedDist_smul_eq {a : ℝ} (ha : a ≠ 0) {D : X → ℝ} (hD : ∑ x : X, D x = 1) :
    inducedDist (fun x => a * D x) = D := by
  funext x
  simp only [inducedDist, weight, ← Finset.mul_sum, hD, mul_one]
  exact mul_div_cancel_left₀ (D x) ha

/-- Multiplying the inner product against `inducedDist M` by `weight M` recovers `∑ M x * f x`. -/
theorem weight_mul_sum_inducedDist {M f : X → ℝ} (hw : weight M ≠ 0) :
    weight M * ∑ x : X, inducedDist M x * f x = ∑ x : X, M x * f x := by
  simp only [inducedDist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp [hw]

/-- Ratio of two induced distributions at `x` in terms of entrywise and total-weight ratios. -/
theorem inducedDist_div_inducedDist {M N : X → ℝ} (x : X) :
    inducedDist M x / inducedDist N x = (M x / N x) * (weight N / weight M) := by
  simp only [inducedDist, div_eq_mul_inv, mul_inv, inv_inv]
  ring

end DiscreteMeasures

section KLDivergence

variable {X : Type*} [Fintype X]

/-- Real-valued KL divergence formula between finite non-negative weight functions (`main.tex:318`).
Meaningful when `M` is absolutely continuous with respect to `N` (`∀ x, N x = 0 → M x = 0`); see
`klDivENN` and `klDiv_toFinMeasure_eq_klDivENN` for the extended-real guard against `M x > 0`
at `N x = 0`. -/
@[expose] noncomputable def klDivReal (M N : X → ℝ) : ℝ :=
  ∑ x : X, (M x * Real.log (M x / N x) + N x - M x)

/-- Extended-nonnegative KL divergence between discrete weight functions on `X`, taking `⊤`
whenever `M` puts positive mass outside the support of `N`. Matches Mathlib's
`InformationTheory.klDiv` (see `klDiv_toFinMeasure_eq_klDivENN`). -/
@[expose] noncomputable def klDivENN (M N : X → ℝ) : ℝ≥0∞ := by
  classical exact if ∀ x, N x = 0 → M x = 0 then ENNReal.ofReal (klDivReal M N) else ⊤

/-- Relative entropy `RE(D₁ || D₂) = ∑ x, D₁ x * log (D₁ x / D₂ x)` between discrete
distributions (`main.tex:354`). -/
@[expose] noncomputable def relEntropy (D₁ D₂ : X → ℝ) : ℝ :=
  ∑ x : X, D₁ x * Real.log (D₁ x / D₂ x)

/-- The finite Mathlib `Measure` on `X` assigning mass `ENNReal.ofReal (M x)` to `{x}`. -/
noncomputable def toFinMeasure [MeasurableSpace X] (M : X → ℝ) : Measure X :=
  Measure.sum fun x : X => ENNReal.ofReal (M x) • Measure.dirac x

omit [Fintype X] in
theorem isFiniteMeasure_toFinMeasure [Finite X] [MeasurableSpace X] (M : X → ℝ) :
    IsFiniteMeasure (toFinMeasure M) := by
  have := Fintype.ofFinite X
  constructor
  rw [toFinMeasure, Measure.sum_apply_of_countable]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

omit [Fintype X] in
theorem toFinMeasure_singleton [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : X → ℝ) (x : X) :
    toFinMeasure M {x} = ENNReal.ofReal (M x) := by
  classical
  have := Fintype.ofFinite X
  rw [toFinMeasure, Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

omit [Fintype X] in
theorem toFinMeasure_real_singleton [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {M : X → ℝ} (hM : ∀ x, 0 ≤ M x) (x : X) :
    (toFinMeasure M).real {x} = M x := by
  rw [Measure.real, toFinMeasure_singleton, ENNReal.toReal_ofReal (hM x)]

theorem toFinMeasure_real_univ [MeasurableSpace X]
    {M : X → ℝ} (hM : ∀ x, 0 ≤ M x) :
    (toFinMeasure M).real Set.univ = weight M := by
  have := isFiniteMeasure_toFinMeasure M
  rw [Measure.real, toFinMeasure, Measure.sum_apply_of_countable]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, tsum_fintype, weight]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun x _ => ENNReal.toReal_ofReal (hM x)

/-- Termwise Gibbs inequality: `a * log (a / b) + b - a ≥ 0` for `a, b ≥ 0` with `b = 0 → a = 0`. -/
theorem klTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : b = 0 → a = 0) :
    0 ≤ a * Real.log (a / b) + b - a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hb]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h => ha_pos.ne' (hac h.symm))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hmul : a * Real.log (b / a) ≤ b - a := by
      have h1 := mul_le_mul_of_nonneg_left hlog ha_pos.le
      rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at h1
      exact h1
    have hneg : Real.log (a / b) = -Real.log (b / a) := by
      rw [Real.log_div ha_pos.ne' hb_pos.ne', Real.log_div hb_pos.ne' ha_pos.ne']
      ring
    rw [hneg]
    linarith

/-- Termwise Gibbs equality: `a * log (a / b) + b - a = 0 ↔ a = b` under `b = 0 → a = 0`. -/
theorem klTerm_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : b = 0 → a = 0) :
    a * Real.log (a / b) + b - a = 0 ↔ a = b := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp at heq; exact heq.symm
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h => ha_pos.ne' (hac h.symm))
      by_contra hne
      have hratio_ne : b / a ≠ 1 := fun h => hne ((div_eq_one_iff_eq ha_pos.ne').mp h).symm
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hb_pos ha_pos) hratio_ne
      have hmul : a * Real.log (b / a) < b - a := by
        have h1 := mul_lt_mul_of_pos_left hlog ha_pos
        rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at h1
        exact h1
      have hneg : Real.log (a / b) = -Real.log (b / a) := by
        rw [Real.log_div ha_pos.ne' hb_pos.ne', Real.log_div hb_pos.ne' ha_pos.ne']
        ring
      rw [hneg] at heq
      linarith
  · rintro rfl
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · simp [div_self ha_pos.ne']

theorem klDivReal_nonneg {M N : X → ℝ} (hM : ∀ x, 0 ≤ M x) (hN : ∀ x, 0 ≤ N x)
    (hac : ∀ x, N x = 0 → M x = 0) : 0 ≤ klDivReal M N :=
  Finset.sum_nonneg fun x _ => klTerm_nonneg (hM x) (hN x) (hac x)

theorem klDivReal_self (M : X → ℝ) : klDivReal M M = 0 := by
  simp only [klDivReal]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : M x = 0
  · simp [hx]
  · simp [div_self hx]

theorem klDivReal_eq_zero_iff {M N : X → ℝ} (hM : ∀ x, 0 ≤ M x) (hN : ∀ x, 0 ≤ N x)
    (hac : ∀ x, N x = 0 → M x = 0) : klDivReal M N = 0 ↔ M = N := by
  constructor
  · intro h
    funext x
    have hterm : M x * Real.log (M x / N x) + N x - M x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        klTerm_nonneg (hM y) (hN y) (hac y)).mp h x (Finset.mem_univ x)
    exact (klTerm_eq_zero_iff (hM x) (hN x) (hac x)).mp hterm
  · rintro rfl; exact klDivReal_self M

theorem klDivENN_of_ac {M N : X → ℝ} (hac : ∀ x, N x = 0 → M x = 0) :
    klDivENN M N = ENNReal.ofReal (klDivReal M N) := by
  unfold klDivENN
  exact ite_eq_left hac

theorem klDivENN_of_not_ac {M N : X → ℝ} (hnac : ¬ ∀ x, N x = 0 → M x = 0) :
    klDivENN M N = ⊤ := by
  unfold klDivENN
  exact ite_eq_right hnac

theorem klDivENN_self (M : X → ℝ) : klDivENN M M = 0 := by
  rw [klDivENN_of_ac (fun _ h => h), klDivReal_self, ENNReal.ofReal_zero]

theorem klDivENN_eq_zero_iff {M N : X → ℝ} (hM : ∀ x, 0 ≤ M x) (hN : ∀ x, 0 ≤ N x) :
    klDivENN M N = 0 ↔ M = N := by
  classical
  by_cases hac : ∀ x, N x = 0 → M x = 0
  · rw [klDivENN_of_ac hac, ENNReal.ofReal_eq_zero]
    exact ⟨fun h => (klDivReal_eq_zero_iff hM hN hac).mp
      (le_antisymm h (klDivReal_nonneg hM hN hac)),
      fun h => by rw [h, klDivReal_self]⟩
  · rw [klDivENN_of_not_ac hac]
    refine ⟨fun h => absurd h ENNReal.top_ne_zero, fun h => ?_⟩
    subst h
    exact absurd (fun _ hx => hx) hac

/-- **Bridge to Mathlib's `InformationTheory.klDiv`**: for non-negative `M, N : X → ℝ` on any
finite measurable space with measurable singletons, `klDivENN M N` coincides identically with
Mathlib's `InformationTheory.klDiv (toFinMeasure M) (toFinMeasure N)`. -/
theorem klDiv_toFinMeasure_eq_klDivENN [MeasurableSpace X] [MeasurableSingletonClass X]
    {M N : X → ℝ} (hM : ∀ x, 0 ≤ M x) (hN : ∀ x, 0 ≤ N x) :
    InformationTheory.klDiv (toFinMeasure M) (toFinMeasure N) = klDivENN M N := by
  have := isFiniteMeasure_toFinMeasure M
  have := isFiniteMeasure_toFinMeasure N
  classical
  by_cases hac : ∀ x, N x = 0 → M x = 0
  · rw [klDivENN_of_ac hac]
    have hAC : toFinMeasure M ≪ toFinMeasure N := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
      rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hNx : toFinMeasure N {x} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
      rw [toFinMeasure_singleton, ENNReal.ofReal_eq_zero] at hNx
      have hNx0 : N x = 0 := le_antisymm hNx (hN x)
      rw [toFinMeasure_singleton, hac x hNx0, ENNReal.ofReal_zero]
    rw [klDiv_of_ac_of_integrable hAC Integrable.of_finite,
      integral_fintype (f := llr (toFinMeasure M) (toFinMeasure N)) Integrable.of_finite,
      toFinMeasure_real_univ hN, toFinMeasure_real_univ hM]
    congr 1
    have hsum : ∑ x : X, (toFinMeasure M).real {x} • llr (toFinMeasure M) (toFinMeasure N) x =
        ∑ x : X, M x * Real.log (M x / N x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hNx : N x = 0
      · simp [toFinMeasure_real_singleton hM x, hac x hNx]
      · have hNpos : 0 < N x := lt_of_le_of_ne (hN x) (Ne.symm hNx)
        have hNne : toFinMeasure N {x} ≠ 0 := by
          rw [toFinMeasure_singleton]
          exact (ENNReal.ofReal_pos.mpr hNpos).ne'
        simp only [smul_eq_mul, llr, toFinMeasure_real_singleton hM x]
        rw [Measure.rnDeriv_eq_measure_singleton_div hNne (measure_ne_top _ _),
          ENNReal.toReal_div, toFinMeasure_singleton, toFinMeasure_singleton,
          ENNReal.toReal_ofReal (hM x), ENNReal.toReal_ofReal (hN x)]
    rw [hsum, klDivReal, weight, weight]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  · rw [klDivENN_of_not_ac hac]
    push Not at hac
    obtain ⟨x, hNx0, hMxne⟩ := hac
    have hnotAC : ¬ (toFinMeasure M ≪ toFinMeasure N) := by
      intro hAC
      have hNx : toFinMeasure N {x} = 0 := by
        rw [toFinMeasure_singleton, hNx0, ENNReal.ofReal_zero]
      have hMx : toFinMeasure M {x} = 0 := hAC hNx
      rw [toFinMeasure_singleton, ENNReal.ofReal_eq_zero] at hMx
      exact hMxne (le_antisymm hMx (hM x))
    exact klDiv_of_not_ac hnotAC

/-- Relative entropy equals KL divergence for probability distributions. -/
theorem relEntropy_eq_klDivReal {D₁ D₂ : X → ℝ} (hD₁ : IsDistribution D₁)
    (hD₂ : IsDistribution D₂) : relEntropy D₁ D₂ = klDivReal D₁ D₂ := by
  simp only [relEntropy, klDivReal, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hD₁.2, hD₂.2, add_sub_cancel_right]

/-- Pointwise expansion of the difference of two relative entropies with the same first argument. -/
theorem relEntropy_sub_relEntropy (D P Q : X → ℝ) :
    relEntropy D P - relEntropy D Q =
      ∑ x : X, (D x * Real.log (D x / P x) - D x * Real.log (D x / Q x)) := by
  simp only [relEntropy, ← Finset.sum_sub_distrib]

/-- Relative entropy of the uniform distribution on a nonempty subset `E ⊆ X` with respect to the
uniform distribution on `X` equals `log (|X| / |E|)`. -/
theorem relEntropy_uniform_subset [DecidableEq X] {E : Finset X} (hE : E.Nonempty) :
    relEntropy (fun x => if x ∈ E then (E.card : ℝ)⁻¹ else 0) (fun _ => (Fintype.card X : ℝ)⁻¹) =
      Real.log ((Fintype.card X : ℝ) / (E.card : ℝ)) := by
  have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  simp only [relEntropy]
  have hterm : ∀ x : X,
      (if x ∈ E then (E.card : ℝ)⁻¹ else 0) *
        Real.log ((if x ∈ E then (E.card : ℝ)⁻¹ else 0) / (Fintype.card X : ℝ)⁻¹) =
      if x ∈ E then (E.card : ℝ)⁻¹ * Real.log ((Fintype.card X : ℝ) / (E.card : ℝ)) else 0 := by
    intro x
    by_cases hx : x ∈ E
    · simp only [hx, ↓reduceIte, inv_div_inv]
    · simp [hx]
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hE_pos.ne', one_mul]

/-- Gibbs' inequality: relative entropy between probability distributions is non-negative. -/
theorem relEntropy_nonneg {D₁ D₂ : X → ℝ} (hD₁ : IsDistribution D₁)
    (hD₂ : IsDistribution D₂) (hac : ∀ x, D₂ x = 0 → D₁ x = 0) :
    0 ≤ relEntropy D₁ D₂ := by
  rw [relEntropy_eq_klDivReal hD₁ hD₂]
  exact klDivReal_nonneg hD₁.1 hD₂.1 hac

/-- **Fact 8 (`identity:KLRE`, `main.tex:347-356`)**: Exact identity relating the KL divergence
between measures `A, B` and the relative entropy between their normalized distributions
`D_A = A / |A|` and `D_B = B / |B|`. -/
theorem klDivReal_eq_relEntropy {A B : X → ℝ} (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x)
    (hwA : 0 < weight A) (hwB : 0 < weight B) (hac : ∀ x, B x = 0 → A x = 0) :
    klDivReal A B =
      weight A * relEntropy (inducedDist A) (inducedDist B) +
        weight A * Real.log (weight A / weight B) + weight B - weight A := by
  have hterm : ∀ x : X, A x * Real.log (A x / B x) =
      weight A * (inducedDist A x * Real.log (inducedDist A x / inducedDist B x)) +
        A x * Real.log (weight A / weight B) := fun x => by
    rcases eq_or_lt_of_le (hA x) with hAx0 | hAx_pos
    · simp [← hAx0, inducedDist]
    · have hBx_pos : 0 < B x := lt_of_le_of_ne (hB x) (fun h => hAx_pos.ne' (hac x h.symm))
      have hdiv : inducedDist A x / inducedDist B x = (A x / B x) * (weight B / weight A) := by
        simp only [inducedDist]
        field_simp
      have hmul_pos1 : 0 < A x / B x := div_pos hAx_pos hBx_pos
      have hmul_pos2 : 0 < weight B / weight A := div_pos hwB hwA
      have hlog : Real.log (inducedDist A x / inducedDist B x) =
          Real.log (A x / B x) - Real.log (weight A / weight B) := by
        rw [hdiv, Real.log_mul hmul_pos1.ne' hmul_pos2.ne',
          Real.log_div hwB.ne' hwA.ne', Real.log_div hwA.ne' hwB.ne']
        ring
      rw [hlog]
      simp only [inducedDist]
      field_simp
      ring
  have hsum : ∑ x : X, A x * Real.log (A x / B x) =
      weight A * relEntropy (inducedDist A) (inducedDist B) +
        weight A * Real.log (weight A / weight B) := by
    calc ∑ x : X, A x * Real.log (A x / B x)
        = ∑ x : X, (weight A * (inducedDist A x * Real.log (inducedDist A x / inducedDist B x)) +
            A x * Real.log (weight A / weight B)) := Finset.sum_congr rfl fun x _ => hterm x
      _ = weight A * relEntropy (inducedDist A) (inducedDist B) +
            weight A * Real.log (weight A / weight B) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          rfl
  simp only [klDivReal, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum]
  rfl

end KLDivergence

section BregmanProjection

variable {X : Type*} [Fintype X]

/-- `M*` is an exact Bregman projection of `N` onto the high-density set `Γ_ε` (`main.tex:311-322`):
`M* ∈ Γ_ε` and `KL(M* || N) ≤ KL(M || N)` for all `M ∈ Γ_ε`. -/
@[expose] def IsBregmanProjection (ε : ℝ) (N Mstar : X → ℝ) : Prop :=
  IsHighDensity ε Mstar ∧ ∀ M, IsHighDensity ε M → klDivENN Mstar N ≤ klDivENN M N

/-- **Definition 7 (`defn_approx`, `main.tex:338-344`)**: `Mtilde` is an `α`-approximation of the
exact Bregman projection `Mstar` of `N` onto `Γ_ε` if `Mtilde ∈ Γ_ε` and
`KL(M || Mtilde) ≤ KL(M || Mstar) + α` for all `M ∈ Γ_ε`. -/
@[expose] def IsApproxBregmanProjection (ε α : ℝ) (Mstar Mtilde : X → ℝ) : Prop :=
  IsHighDensity ε Mtilde ∧
    ∀ M, IsHighDensity ε M → klDivENN M Mtilde ≤ klDivENN M Mstar + ENNReal.ofReal α

/-- Real three-point identity for discrete KL divergence. -/
private theorem klDivReal_three_point {M Mstar N : X → ℝ}
    (hM : ∀ x, 0 ≤ M x) (hMs : ∀ x, 0 ≤ Mstar x) (hN : ∀ x, 0 ≤ N x)
    (hMsN : ∀ x, N x = 0 → Mstar x = 0) (hMMs : ∀ x, Mstar x = 0 → M x = 0) :
    klDivReal M N - klDivReal M Mstar - klDivReal Mstar N =
      ∑ x : X, (M x - Mstar x) * Real.log (Mstar x / N x) := by
  have hMN : ∀ x, N x = 0 → M x = 0 := fun x h => hMMs x (hMsN x h)
  simp only [klDivReal, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases eq_or_lt_of_le (hMs x) with hMs0 | hMs_pos
  · have hM0 : M x = 0 := hMMs x hMs0.symm
    simp [← hMs0, hM0]
  · have hN_pos : 0 < N x := lt_of_le_of_ne (hN x) (fun h => hMs_pos.ne' (hMsN x h.symm))
    rcases eq_or_lt_of_le (hM x) with hM0 | hM_pos
    · simp [← hM0]
    · have hlog : Real.log (M x / N x) - Real.log (M x / Mstar x) = Real.log (Mstar x / N x) := by
        rw [Real.log_div hM_pos.ne' hN_pos.ne', Real.log_div hM_pos.ne' hMs_pos.ne',
          Real.log_div hMs_pos.ne' hN_pos.ne']
        ring
      linear_combination M x * hlog

/-- Key Pythagorean inequality for the clipped scaling `M* = min(1, c · N)` with `c ≥ 1` and
`density M* = ε`: `KL(M || M*) + KL(M* || N) ≤ KL(M || N)` for every `M ∈ Γ_ε`. -/
theorem klDivENN_pythagorean_scaleClip [Nonempty X] {ε c : ℝ} (hc : 1 ≤ c)
    {N : X → ℝ} (hN : IsDiscreteMeasure N)
    (hdens : density (scaleClip c N) = ε) {M : X → ℝ} (hM : IsHighDensity ε M) :
    klDivENN M (scaleClip c N) + klDivENN (scaleClip c N) N ≤ klDivENN M N := by
  set Mstar := scaleClip c N
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hMs : IsDiscreteMeasure Mstar := scaleClip_isDiscreteMeasure hc0.le (fun x => (hN x).1)
  have hMsN : ∀ x, N x = 0 → Mstar x = 0 := fun x h => by simp [Mstar, scaleClip, h]
  by_cases hMN : ∀ x, N x = 0 → M x = 0
  · have hMMs : ∀ x, Mstar x = 0 → M x = 0 := fun x h => by
      apply hMN x
      by_contra hne
      have hNpos : 0 < N x := lt_of_le_of_ne (hN x).1 (Ne.symm hne)
      have hpos : 0 < Mstar x := lt_min zero_lt_one (mul_pos hc0 hNpos)
      linarith
    rw [klDivENN_of_ac hMMs, klDivENN_of_ac hMsN, klDivENN_of_ac hMN,
      ← ENNReal.ofReal_add (klDivReal_nonneg (fun x => (hM.1 x).1) (fun x => (hMs x).1) hMMs)
        (klDivReal_nonneg (fun x => (hMs x).1) (fun x => (hN x).1) hMsN)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := klDivReal_three_point (fun x => (hM.1 x).1) (fun x => (hMs x).1)
      (fun x => (hN x).1) hMsN hMMs
    have hpt : ∀ x : X, (M x - Mstar x) * Real.log c ≤
        (M x - Mstar x) * Real.log (Mstar x / N x) := fun x => by
      rcases eq_or_lt_of_le (hN x).1 with hNx0 | hNx_pos
      · simp [hMN x hNx0.symm, hMsN x hNx0.symm]
      · rcases le_or_gt (c * N x) 1 with hle | hgt
        · have hMseq : Mstar x = c * N x := min_eq_right hle
          rw [hMseq, mul_div_cancel_right₀ _ hNx_pos.ne']
        · have hMseq : Mstar x = 1 := min_eq_left hgt.le
          have hsub : M x - Mstar x ≤ 0 := by rw [hMseq]; linarith [(hM.1 x).2]
          have hratio : Mstar x / N x < c := by
            rw [hMseq, div_lt_iff₀ hNx_pos]; exact hgt
          have hlog : Real.log (Mstar x / N x) ≤ Real.log c :=
            Real.log_le_log (div_pos (by rw [hMseq]; exact zero_lt_one) hNx_pos) hratio.le
          nlinarith
    have hsum_ge : (weight M - weight Mstar) * Real.log c ≤
        ∑ x : X, (M x - Mstar x) * Real.log (Mstar x / N x) := by
      calc (weight M - weight Mstar) * Real.log c
          = ∑ x : X, (M x - Mstar x) * Real.log c := by
            simp only [weight, ← Finset.sum_sub_distrib, Finset.sum_mul]
        _ ≤ ∑ x : X, (M x - Mstar x) * Real.log (Mstar x / N x) :=
            Finset.sum_le_sum fun x _ => hpt x
    have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    have hw_ge : weight Mstar ≤ weight M := by
      have h1 : weight Mstar = ε * Fintype.card X := by
        rw [← hdens, density, div_mul_cancel₀ _ hcard.ne']
      rw [h1]
      exact weight_ge_mul_card_of_isHighDensity hM
    have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
    have hprod : 0 ≤ (weight M - weight Mstar) * Real.log c :=
      mul_nonneg (sub_nonneg.mpr hw_ge) hlogc
    linarith
  · rw [klDivENN_of_not_ac hMN]
    exact le_top

/-- **Lemma 6 (`lem:implicit_rep`, `main.tex:331-332`)**: If `c ≥ 1` gives `M* = min(1, c · N)`
with `density M* = ε`, then `M*` is the exact Bregman projection of `N` onto `Γ_ε`. -/
theorem isBregmanProjection_scaleClip [Nonempty X] {ε c : ℝ} (hc : 1 ≤ c)
    {N : X → ℝ} (hN : IsDiscreteMeasure N)
    (hdens : density (scaleClip c N) = ε) :
    IsBregmanProjection ε N (scaleClip c N) := by
  refine ⟨⟨scaleClip_isDiscreteMeasure (le_trans zero_le_one hc) (fun x => (hN x).1), hdens.ge⟩,
    fun M hM => ?_⟩
  exact le_trans le_add_self (klDivENN_pythagorean_scaleClip hc hN hdens hM)

/-- When `N ∈ Γ_ε` already, `N` is its own exact Bregman projection onto `Γ_ε`. -/
theorem isBregmanProjection_self {ε : ℝ} {N : X → ℝ} (hN : IsHighDensity ε N) :
    IsBregmanProjection ε N N :=
  ⟨hN, fun _ _ => by rw [klDivENN_self]; exact bot_le⟩

/-- Continuity of `c ↦ density (scaleClip c N)`. -/
theorem continuous_density_scaleClip (N : X → ℝ) :
    Continuous fun c : ℝ => density (scaleClip c N) := by
  unfold density weight scaleClip
  fun_prop

/-- **Existence of the smallest scaling constant `c ≥ 1`** (`lem:implicit_rep`, `main.tex:331-332`):
if `N` is a discrete measure with `density N ≤ ε` and support size at least `ε * |X|` (`ε > 0`),
then there exists a smallest `c ≥ 1` such that `density (min(1, c · N)) = ε`. -/
theorem exists_smallest_scaleClip_density_eq [Nonempty X] {ε : ℝ} (hε : 0 < ε)
    {N : X → ℝ} (hN : IsDiscreteMeasure N) (hNle : density N ≤ ε)
    (hsupp : ε * (Fintype.card X : ℝ) ≤ (supportCard N : ℝ)) :
    ∃ c : ℝ, 1 ≤ c ∧ density (scaleClip c N) = ε ∧
      ∀ c' : ℝ, 1 ≤ c' → density (scaleClip c' N) = ε → c ≤ c' := by
  classical
  set S : Finset X := Finset.univ.filter fun x => 0 < N x
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < S.card := lt_of_lt_of_le (mul_pos hε hcard) hsupp
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
  set cmax : ℝ := max 1 (S.sup' hS_ne fun x => (N x)⁻¹)
  have hcmax_ge : 1 ≤ cmax := le_max_left _ _
  have hf1 : density (scaleClip 1 N) ≤ ε := by rwa [scaleClip_one hN]
  have hfmax : ε ≤ density (scaleClip cmax N) := by
    have hpt : ∀ x ∈ S, scaleClip cmax N x = 1 := fun x hx => by
      have hNx : 0 < N x := (Finset.mem_filter.mp hx).2
      have hle : (N x)⁻¹ ≤ cmax :=
        le_trans (Finset.le_sup' (fun y => (N y)⁻¹) hx) (le_max_right _ _)
      have hmul : 1 ≤ cmax * N x := by
        calc (1 : ℝ) = (N x)⁻¹ * N x := (inv_mul_cancel₀ hNx.ne').symm
          _ ≤ cmax * N x := mul_le_mul_of_nonneg_right hle hNx.le
      exact min_eq_left hmul
    have hw : (S.card : ℝ) ≤ weight (scaleClip cmax N) := by
      calc (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
        _ = ∑ x ∈ S, scaleClip cmax N x := (Finset.sum_congr rfl hpt).symm
        _ ≤ ∑ x : X, scaleClip cmax N x :=
          Finset.sum_le_univ_sum_of_nonneg fun x =>
            (scaleClip_isDiscreteMeasure (le_trans zero_le_one hcmax_ge) (fun y => (hN y).1) x).1
    exact (le_div_iff₀ hcard).mpr (hsupp.trans hw)
  have hivt := intermediate_value_Icc hcmax_ge (continuous_density_scaleClip N).continuousOn
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := hivt ⟨hf1, hfmax⟩
  set T : Set ℝ := {c : ℝ | 1 ≤ c ∧ density (scaleClip c N) = ε}
  have hT_ne : T.Nonempty := ⟨c₀, hc₀_mem.1, hc₀_eq⟩
  have hT_bdd : BddBelow T := ⟨1, fun _ h => h.1⟩
  have hT_closed : IsClosed T :=
    isClosed_Ici.inter (isClosed_eq (continuous_density_scaleClip N) continuous_const)
  have hmem : sInf T ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
  exact ⟨sInf T, hmem.1, hmem.2, fun c' hc' hdens' => csInf_le hT_bdd ⟨hc', hdens'⟩⟩

/-- **Existence and uniqueness of exact Bregman projection** onto `Γ_ε` (`main.tex:321`):
every discrete measure `N` with support size at least `ε * |X|` admits a unique exact Bregman
projection `M* = P_ε(N)` onto `Γ_ε`. -/
theorem existsUnique_bregmanProjection [Nonempty X] {ε : ℝ} (hε : 0 < ε)
    {N : X → ℝ} (hN : IsDiscreteMeasure N)
    (hsupp : ε * (Fintype.card X : ℝ) ≤ (supportCard N : ℝ)) :
    ∃! Mstar : X → ℝ, IsBregmanProjection ε N Mstar := by
  by_cases hNle : density N ≤ ε
  · obtain ⟨c, hc, hdens, -⟩ := exists_smallest_scaleClip_density_eq hε hN hNle hsupp
    refine ⟨scaleClip c N, isBregmanProjection_scaleClip hc hN hdens, fun M' hM' => ?_⟩
    have hpyth := klDivENN_pythagorean_scaleClip hc hN hdens hM'.1
    have hle : klDivENN M' N ≤ klDivENN (scaleClip c N) N :=
      hM'.2 _ (isBregmanProjection_scaleClip hc hN hdens).1
    have hfin : klDivENN (scaleClip c N) N ≠ ⊤ := by
      rw [klDivENN_of_ac (fun x hx => by simp [scaleClip, hx])]
      exact ENNReal.ofReal_ne_top
    have hzero : klDivENN M' (scaleClip c N) = 0 := by
      have h1 : klDivENN M' (scaleClip c N) + klDivENN (scaleClip c N) N ≤
          0 + klDivENN (scaleClip c N) N := by
        simpa using hpyth.trans hle
      exact le_antisymm ((ENNReal.add_le_add_iff_right hfin).mp h1) bot_le
    exact (klDivENN_eq_zero_iff (fun x => (hM'.1.1 x).1)
      (fun x => (scaleClip_isDiscreteMeasure (le_trans zero_le_one hc) (fun y => (hN y).1) x).1)).mp
      hzero
  · push Not at hNle
    have hNhigh : IsHighDensity ε N := ⟨hN, hNle.le⟩
    refine ⟨N, isBregmanProjection_self hNhigh, fun M' hM' => ?_⟩
    have hle : klDivENN M' N ≤ klDivENN N N := hM'.2 N hNhigh
    rw [klDivENN_self] at hle
    exact (klDivENN_eq_zero_iff (fun x => (hM'.1.1 x).1) (fun x => (hN x).1)).mp
      (le_antisymm hle bot_le)

/-- **Theorem 5 (`thm:bregman`, Bregman's theorem, `main.tex:324-328`)**: If `M*` is the exact
Bregman projection of `N` onto `Γ_ε` (with `|supp(N)| ≥ ε |X|`), then for every `M ∈ Γ_ε`,
`KL(M || M*) + KL(M* || N) ≤ KL(M || N)`. -/
theorem bregman_pythagorean [Nonempty X] {ε : ℝ} (hε : 0 < ε)
    {N Mstar M : X → ℝ} (hN : IsDiscreteMeasure N)
    (hsupp : ε * (Fintype.card X : ℝ) ≤ (supportCard N : ℝ))
    (hproj : IsBregmanProjection ε N Mstar) (hM : IsHighDensity ε M) :
    klDivENN M Mstar + klDivENN Mstar N ≤ klDivENN M N := by
  obtain ⟨M₀, hM₀, huniq⟩ := existsUnique_bregmanProjection hε hN hsupp
  by_cases hNle : density N ≤ ε
  · obtain ⟨c, hc, hdens, -⟩ := exists_smallest_scaleClip_density_eq hε hN hNle hsupp
    have heq : Mstar = scaleClip c N := by
      have h1 := huniq Mstar hproj
      have h2 := huniq (scaleClip c N) (isBregmanProjection_scaleClip hc hN hdens)
      exact h1.trans h2.symm
    rw [heq]
    exact klDivENN_pythagorean_scaleClip hc hN hdens hM
  · push Not at hNle
    have heq : Mstar = N := by
      have h1 := huniq Mstar hproj
      have h2 := huniq N (isBregmanProjection_self ⟨hN, hNle.le⟩)
      exact h1.trans h2.symm
    rw [heq, klDivENN_self, add_zero]

/-- **Barak–Hardt–Kale sufficient condition (`main.tex:470-474`)**: If `M*` is the exact Bregman
projection of `N` onto `Γ_ε` and `Mtilde = min(1, c̃ · N)` with `c̃ ≥ 1` satisfies
`ε ≤ density Mtilde ≤ (1 + ζ) ε`, then `Mtilde` is a `ζ ε |X|`-approximate Bregman projection
of `M*` onto `Γ_ε`. -/
theorem isApproxBregmanProjection_scaleClip [Nonempty X] {ε ζ ctilde : ℝ}
    (hε : 0 < ε) (hζ : 0 ≤ ζ) (hctilde : 1 ≤ ctilde)
    {N Mstar : X → ℝ} (hN : IsDiscreteMeasure N)
    (hsupp : ε * (Fintype.card X : ℝ) ≤ (supportCard N : ℝ))
    (hproj : IsBregmanProjection ε N Mstar)
    (hlo : ε ≤ density (scaleClip ctilde N))
    (hhi : density (scaleClip ctilde N) ≤ (1 + ζ) * ε) :
    IsApproxBregmanProjection ε (ζ * ε * (Fintype.card X : ℝ)) Mstar (scaleClip ctilde N) := by
  set Mtilde := scaleClip ctilde N
  have hMt_disc : IsDiscreteMeasure Mtilde :=
    scaleClip_isDiscreteMeasure (le_trans zero_le_one hctilde) (fun x => (hN x).1)
  have hMt_high : IsHighDensity ε Mtilde := ⟨hMt_disc, hlo⟩
  refine ⟨hMt_high, fun M hM => ?_⟩
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  -- First establish pointwise dominance `Mstar x ≤ Mtilde x` for all `x`.
  have hdom : ∀ x, Mstar x ≤ Mtilde x := by
    obtain ⟨M₀, -, huniq⟩ := existsUnique_bregmanProjection hε hN hsupp
    by_cases hNle : density N ≤ ε
    · obtain ⟨c, hc, hdens, -⟩ := exists_smallest_scaleClip_density_eq hε hN hNle hsupp
      have hMseq : Mstar = scaleClip c N :=
        (huniq Mstar hproj).trans (huniq _ (isBregmanProjection_scaleClip hc hN hdens)).symm
      rw [hMseq]
      rcases le_or_gt c ctilde with hcc | hcc
      · exact fun x => scaleClip_mono hcc (fun y => (hN y).1) x
      · -- If `ctilde < c`, then `density Mtilde ≤ density Mstar = ε ≤ density Mtilde`, so equal!
        have hle_pt : ∀ x, Mtilde x ≤ scaleClip c N x :=
          fun x => scaleClip_mono hcc.le (fun y => (hN y).1) x
        have hsum_eq : weight Mtilde = weight (scaleClip c N) := by
          have hd_eq : density Mtilde = density (scaleClip c N) :=
            le_antisymm (density_scaleClip_mono hcc.le (fun y => (hN y).1)) (hdens.symm ▸ hlo)
          exact (div_left_inj₀ hcard.ne').mp hd_eq
        have hpt_eq : ∀ x, Mtilde x = scaleClip c N x := fun x => by
          have h0 : ∑ y : X, (scaleClip c N y - Mtilde y) = 0 := by
            rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hsum_eq.symm
          have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
            sub_nonneg.mpr (hle_pt y)).mp h0 x (Finset.mem_univ x)
          linarith
        exact fun x => (hpt_eq x).ge
    · push Not at hNle
      have hMseq : Mstar = N :=
        (huniq Mstar hproj).trans (huniq N (isBregmanProjection_self ⟨hN, hNle.le⟩)).symm
      rw [hMseq, ← scaleClip_one hN]
      exact fun x => scaleClip_mono hctilde (fun y => (hN y).1) x
  by_cases hMMs : ∀ x, Mstar x = 0 → M x = 0
  · have hMMt : ∀ x, Mtilde x = 0 → M x = 0 := fun x h => by
      apply hMMs x
      exact le_antisymm ((hdom x).trans h.le) (hproj.1.1 x).1
    rw [klDivENN_of_ac hMMt, klDivENN_of_ac hMMs,
      ← ENNReal.ofReal_add (klDivReal_nonneg (fun x => (hM.1 x).1) (fun x => (hproj.1.1 x).1) hMMs)
        (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : klDivReal M Mtilde - klDivReal M Mstar ≤ weight Mtilde - weight Mstar := by
      simp only [klDivReal, weight, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rcases eq_or_lt_of_le (hM.1 x).1 with hMx0 | hMx_pos
      · simp [← hMx0]
      · have hMs_pos : 0 < Mstar x :=
          lt_of_le_of_ne (hproj.1.1 x).1 (fun h => hMx_pos.ne' (hMMs x h.symm))
        have hMt_pos : 0 < Mtilde x := lt_of_lt_of_le hMs_pos (hdom x)
        have hlog_le : Real.log (M x / Mtilde x) ≤ Real.log (M x / Mstar x) :=
          Real.log_le_log (div_pos hMx_pos hMt_pos)
            (div_le_div_of_nonneg_left hMx_pos.le hMs_pos (hdom x))
        nlinarith
    have hwMt : weight Mtilde ≤ (1 + ζ) * ε * Fintype.card X := by
      have := (div_le_iff₀ hcard).mp hhi
      linarith
    have hwMs : ε * Fintype.card X ≤ weight Mstar :=
      weight_ge_mul_card_of_isHighDensity hproj.1
    linarith
  · rw [klDivENN_of_not_ac hMMs, top_add]
    exact le_top

end BregmanProjection

section ApproxProjectionRE

variable {X : Type*} [Fintype X]

/-- Helper inequality: for any `a, b > 0`, `a * log (a / b) + b - a ≥ 0`. -/
private theorem mass_correction_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) + b - a :=
  klTerm_nonneg ha.le hb.le (fun h => absurd h hb.ne')

/-- **Sharp Repair A of Lemma 12 (`lem:RE_approx`, `main.tex:512-524`, Appendix A.2)**:
Under the paper's proof assumption `|M*| = ε * |X|` (used verbatim at `main.tex:775`, and
automatically satisfied whenever `|N| ≤ ε * |X|`), for any measure `M_E` with `|M_E| = ε * |X|`
and any `Mtilde ∈ Γ_ε` satisfying `KL(M_E || Mtilde) - KL(M_E || M*) ≤ ζ * ε * |X|`, BOTH
relative-entropy inequalities hold:
1. `RE(D_E || D_Mtilde) - RE(D_E || D_M*) ≤ ζ`, and
2. `RE(D_E || D_Mtilde) - RE(D_E || D_N) ≤ ζ`. -/
theorem re_approx_of_weight_eq [Nonempty X] {ε ζ : ℝ} (hε : 0 < ε)
    {M_E N Mstar Mtilde : X → ℝ}
    (hME_disc : IsDiscreteMeasure M_E) (hME_w : weight M_E = ε * (Fintype.card X : ℝ))
    (hN_disc : IsDiscreteMeasure N) (hN_w : 0 < weight N)
    (hsupp : ε * (Fintype.card X : ℝ) ≤ (supportCard N : ℝ))
    (hproj : IsBregmanProjection ε N Mstar)
    (hMs_w : weight Mstar = ε * (Fintype.card X : ℝ))
    (hMt_high : IsHighDensity ε Mtilde)
    (hME_ac_N : ∀ x, N x = 0 → M_E x = 0)
    (hME_ac_Ms : ∀ x, Mstar x = 0 → M_E x = 0)
    (hME_ac_Mt : ∀ x, Mtilde x = 0 → M_E x = 0)
    (hkl : klDivReal M_E Mtilde - klDivReal M_E Mstar ≤ ζ * ε * (Fintype.card X : ℝ)) :
    relEntropy (inducedDist M_E) (inducedDist Mtilde) -
        relEntropy (inducedDist M_E) (inducedDist Mstar) ≤ ζ ∧
      relEntropy (inducedDist M_E) (inducedDist Mtilde) -
        relEntropy (inducedDist M_E) (inducedDist N) ≤ ζ := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hεm : 0 < ε * (Fintype.card X : ℝ) := mul_pos hε hcard
  have hwME : 0 < weight M_E := hME_w.symm ▸ hεm
  have hwMs : 0 < weight Mstar := hMs_w.symm ▸ hεm
  have hwMt : 0 < weight Mtilde := weight_pos_of_isHighDensity hε hMt_high
  -- Part 1: Expand `KL(M_E || Mtilde)` and `KL(M_E || M*)` via `identity:KLRE`.
  have h1 : relEntropy (inducedDist M_E) (inducedDist Mtilde) -
      relEntropy (inducedDist M_E) (inducedDist Mstar) ≤ ζ := by
    have hL := klDivReal_eq_relEntropy (fun x => (hME_disc x).1) (fun x => (hMt_high.1 x).1)
      hwME hwMt hME_ac_Mt
    have hR := klDivReal_eq_relEntropy (fun x => (hME_disc x).1) (fun x => (hproj.1.1 x).1)
      hwME hwMs hME_ac_Ms
    rw [hME_w, hMs_w, div_self hεm.ne', Real.log_one, mul_zero, add_zero, add_sub_cancel_right]
      at hR
    have hmc := mass_correction_nonneg hwME hwMt
    rw [hME_w] at hmc hL
    have hmul : ε * (Fintype.card X : ℝ) *
        (relEntropy (inducedDist M_E) (inducedDist Mtilde) -
          relEntropy (inducedDist M_E) (inducedDist Mstar)) ≤
        ε * (Fintype.card X : ℝ) * ζ := by linarith
    exact le_of_mul_le_mul_left hmul hεm
  -- Part 2: Apply Bregman's theorem (`thm:bregman`) and cancel equal mass corrections.
  have h2 : relEntropy (inducedDist M_E) (inducedDist Mstar) ≤
      relEntropy (inducedDist M_E) (inducedDist N) := by
    have hME_high : IsHighDensity ε M_E := ⟨hME_disc, by
      rw [density, hME_w, mul_div_cancel_right₀ _ hcard.ne']⟩
    have hpyth := bregman_pythagorean hε hN_disc hsupp hproj hME_high
    have hMs_ac_N : ∀ x, N x = 0 → Mstar x = 0 := by
      -- Since `KL(M* || N) ≤ KL(M_E || N) < ⊤`, `M* ≪ N`.
      by_contra hnot
      have htop : klDivENN Mstar N = ⊤ := klDivENN_of_not_ac hnot
      have hle := hproj.2 M_E hME_high
      rw [htop, klDivENN_of_ac hME_ac_N] at hle
      exact ENNReal.top_ne_ofReal (le_antisymm hle le_top)
    rw [klDivENN_of_ac hME_ac_Ms, klDivENN_of_ac hMs_ac_N, klDivENN_of_ac hME_ac_N,
      ← ENNReal.ofReal_add (klDivReal_nonneg (fun x => (hME_disc x).1) (fun x => (hproj.1.1 x).1)
        hME_ac_Ms) (klDivReal_nonneg (fun x => (hproj.1.1 x).1) (fun x => (hN_disc x).1) hMs_ac_N)]
      at hpyth
    have hreal : klDivReal M_E Mstar + klDivReal Mstar N ≤ klDivReal M_E N :=
      (ENNReal.ofReal_le_ofReal_iff (klDivReal_nonneg (fun x => (hME_disc x).1)
        (fun x => (hN_disc x).1) hME_ac_N)).mp hpyth
    have hEN := klDivReal_eq_relEntropy (fun x => (hME_disc x).1) (fun x => (hN_disc x).1)
      hwME hN_w hME_ac_N
    have hEMs := klDivReal_eq_relEntropy (fun x => (hME_disc x).1) (fun x => (hproj.1.1 x).1)
      hwME hwMs hME_ac_Ms
    have hMsN := klDivReal_eq_relEntropy (fun x => (hproj.1.1 x).1) (fun x => (hN_disc x).1)
      hwMs hN_w hMs_ac_N
    have hre_nonneg : 0 ≤ relEntropy (inducedDist Mstar) (inducedDist N) :=
      relEntropy_nonneg (inducedDist_isDistribution (fun x => (hproj.1.1 x).1) hwMs)
        (inducedDist_isDistribution (fun x => (hN_disc x).1) hN_w)
        (fun x hx => by
          have hNx0 : N x = 0 := (div_eq_zero_iff.mp hx).resolve_right hN_w.ne'
          simp [inducedDist, hMs_ac_N x hNx0])
    rw [hME_w, hMs_w, div_self hεm.ne', Real.log_one, mul_zero, add_zero, add_sub_cancel_right]
      at hEMs
    rw [hME_w] at hEN
    rw [hMs_w] at hMsN
    have hmul : ε * (Fintype.card X : ℝ) * relEntropy (inducedDist M_E) (inducedDist Mstar) ≤
        ε * (Fintype.card X : ℝ) * relEntropy (inducedDist M_E) (inducedDist N) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hεm
  exact ⟨h1, by linarith⟩

/-- **Sharp Repair B of Lemma 12 (`lem:RE_approx`) for scaling-form approximate projections**:
When `Mtilde = min(1, c̃ · N)` with `c̃ ≥ 1` and `ε ≤ density Mtilde ≤ (1 + ζ) ε` (the exact form
produced by Algorithm 2 via `lem:approx` / `thm:quantum_approx`), BOTH relative-entropy bounds
hold unconditionally — even when `|N| > ε * |X|`! -/
theorem re_approx_of_scaleClip [Nonempty X] {ε ζ ctilde : ℝ}
    (hε : 0 < ε) (hζ : 0 ≤ ζ) (hctilde : 1 ≤ ctilde)
    {M_E N Mstar : X → ℝ}
    (hME_disc : IsDiscreteMeasure M_E) (hME_w : weight M_E = ε * (Fintype.card X : ℝ))
    (hN_disc : IsDiscreteMeasure N) (hN_w : 0 < weight N)
    (hsupp : ε * (Fintype.card X : ℝ) ≤ (supportCard N : ℝ))
    (hproj : IsBregmanProjection ε N Mstar)
    (hlo : ε ≤ density (scaleClip ctilde N))
    (hhi : density (scaleClip ctilde N) ≤ (1 + ζ) * ε)
    (hME_ac_N : ∀ x, N x = 0 → M_E x = 0) :
    relEntropy (inducedDist M_E) (inducedDist (scaleClip ctilde N)) -
        relEntropy (inducedDist M_E) (inducedDist Mstar) ≤ ζ ∧
      relEntropy (inducedDist M_E) (inducedDist (scaleClip ctilde N)) -
        relEntropy (inducedDist M_E) (inducedDist N) ≤ ζ := by
  set Mtilde := scaleClip ctilde N
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hεm : 0 < ε * (Fintype.card X : ℝ) := mul_pos hε hcard
  have hMt_disc : IsDiscreteMeasure Mtilde :=
    scaleClip_isDiscreteMeasure (le_trans zero_le_one hctilde) (fun x => (hN_disc x).1)
  have hMt_high : IsHighDensity ε Mtilde := ⟨hMt_disc, hlo⟩
  have hwME : 0 < weight M_E := hME_w.symm ▸ hεm
  have hwMt : 0 < weight Mtilde := weight_pos_of_isHighDensity hε hMt_high
  obtain ⟨M₀, -, huniq⟩ := existsUnique_bregmanProjection hε hN_disc hsupp
  by_cases hNle : density N ≤ ε
  · obtain ⟨c, hc, hdens, -⟩ := exists_smallest_scaleClip_density_eq hε hN_disc hNle hsupp
    have hMseq : Mstar = scaleClip c N :=
      (huniq Mstar hproj).trans (huniq _ (isBregmanProjection_scaleClip hc hN_disc hdens)).symm
    have hMs_w : weight Mstar = ε * (Fintype.card X : ℝ) := by
      rw [hMseq]; exact (div_eq_iff hcard.ne').mp hdens
    have hME_ac_Ms : ∀ x, Mstar x = 0 → M_E x = 0 := fun x hx => by
      apply hME_ac_N x
      by_contra hne
      have hNpos : 0 < N x := lt_of_le_of_ne (hN_disc x).1 (Ne.symm hne)
      have hpos : 0 < Mstar x := by
        rw [hMseq]; exact lt_min zero_lt_one (mul_pos (lt_of_lt_of_le zero_lt_one hc) hNpos)
      linarith
    have hME_ac_Mt : ∀ x, Mtilde x = 0 → M_E x = 0 := fun x hx => by
      apply hME_ac_N x
      by_contra hne
      have hNpos : 0 < N x := lt_of_le_of_ne (hN_disc x).1 (Ne.symm hne)
      have hpos : 0 < Mtilde x :=
        lt_min zero_lt_one (mul_pos (lt_of_lt_of_le zero_lt_one hctilde) hNpos)
      linarith
    have happrox := isApproxBregmanProjection_scaleClip hε hζ hctilde hN_disc hsupp hproj hlo hhi
    have hME_high : IsHighDensity ε M_E := ⟨hME_disc, by
      rw [density, hME_w, mul_div_cancel_right₀ _ hcard.ne']⟩
    have hklENN := happrox.2 M_E hME_high
    rw [klDivENN_of_ac hME_ac_Mt, klDivENN_of_ac hME_ac_Ms,
      ← ENNReal.ofReal_add (klDivReal_nonneg (fun x => (hME_disc x).1)
        (fun x => (hproj.1.1 x).1) hME_ac_Ms) (by positivity)] at hklENN
    have hkl : klDivReal M_E Mtilde - klDivReal M_E Mstar ≤ ζ * ε * (Fintype.card X : ℝ) := by
      have hle := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (klDivReal_nonneg
        (fun x => (hME_disc x).1) (fun x => (hproj.1.1 x).1) hME_ac_Ms) (by positivity))).mp hklENN
      linarith
    exact re_approx_of_weight_eq hε hME_disc hME_w hN_disc hN_w hsupp hproj hMs_w hMt_high
      hME_ac_N hME_ac_Ms hME_ac_Mt hkl
  · push Not at hNle
    have hMseq : Mstar = N :=
      (huniq Mstar hproj).trans (huniq N (isBregmanProjection_self ⟨hN_disc, hNle.le⟩)).symm
    -- When `density N > ε`, `Mstar = N`, and `Mtilde x ≥ N x` pointwise gives the direct bound!
    have hbound : relEntropy (inducedDist M_E) (inducedDist Mtilde) -
        relEntropy (inducedDist M_E) (inducedDist N) ≤ ζ := by
      have hdom : ∀ x, N x ≤ Mtilde x := fun x => by
        rw [← scaleClip_one hN_disc]
        exact scaleClip_mono hctilde (fun y => (hN_disc y).1) x
      have hterm : ∀ x : X,
          inducedDist M_E x * Real.log (inducedDist M_E x / inducedDist Mtilde x) -
            inducedDist M_E x * Real.log (inducedDist M_E x / inducedDist N x) ≤
          inducedDist M_E x * Real.log (weight Mtilde / weight N) := fun x => by
        rcases eq_or_lt_of_le (hME_disc x).1 with hMx0 | hMx_pos
        · simp [inducedDist, ← hMx0]
        · have hNx_pos : 0 < N x :=
            lt_of_le_of_ne (hN_disc x).1 (fun h => hMx_pos.ne' (hME_ac_N x h.symm))
          have hMtx_pos : 0 < Mtilde x := lt_of_lt_of_le hNx_pos (hdom x)
          have hdE_pos : 0 < inducedDist M_E x := div_pos hMx_pos hwME
          have hdN_pos : 0 < inducedDist N x := div_pos hNx_pos hN_w
          have hdMt_pos : 0 < inducedDist Mtilde x := div_pos hMtx_pos hwMt
          have hlog_eq : Real.log (inducedDist M_E x / inducedDist Mtilde x) -
              Real.log (inducedDist M_E x / inducedDist N x) =
              Real.log (inducedDist N x / inducedDist Mtilde x) := by
            rw [Real.log_div hdE_pos.ne' hdMt_pos.ne', Real.log_div hdE_pos.ne' hdN_pos.ne',
              Real.log_div hdN_pos.ne' hdMt_pos.ne']
            ring
          have hratio : inducedDist N x / inducedDist Mtilde x ≤ weight Mtilde / weight N := by
            simp only [inducedDist]
            rw [div_div_div_eq]
            calc N x * weight Mtilde / (weight N * Mtilde x)
                ≤ Mtilde x * weight Mtilde / (weight N * Mtilde x) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hdom x) hwMt.le)
                    (mul_nonneg hN_w.le hMtx_pos.le)
              _ = weight Mtilde / weight N := by field_simp
          have hlog_le : Real.log (inducedDist N x / inducedDist Mtilde x) ≤
              Real.log (weight Mtilde / weight N) :=
            Real.log_le_log (div_pos hdN_pos hdMt_pos) hratio
          calc inducedDist M_E x * Real.log (inducedDist M_E x / inducedDist Mtilde x) -
                inducedDist M_E x * Real.log (inducedDist M_E x / inducedDist N x)
              = inducedDist M_E x * Real.log (inducedDist N x / inducedDist Mtilde x) := by
                rw [← mul_sub, hlog_eq]
            _ ≤ inducedDist M_E x * Real.log (weight Mtilde / weight N) :=
                mul_le_mul_of_nonneg_left hlog_le hdE_pos.le
      have hsum : relEntropy (inducedDist M_E) (inducedDist Mtilde) -
          relEntropy (inducedDist M_E) (inducedDist N) ≤ Real.log (weight Mtilde / weight N) := by
        calc relEntropy (inducedDist M_E) (inducedDist Mtilde) -
              relEntropy (inducedDist M_E) (inducedDist N)
            = ∑ x : X, (inducedDist M_E x * Real.log (inducedDist M_E x / inducedDist Mtilde x) -
                inducedDist M_E x * Real.log (inducedDist M_E x / inducedDist N x)) := by
              simp only [relEntropy, Finset.sum_sub_distrib]
          _ ≤ ∑ x : X, inducedDist M_E x * Real.log (weight Mtilde / weight N) :=
              Finset.sum_le_sum fun x _ => hterm x
          _ = Real.log (weight Mtilde / weight N) := by
              rw [← Finset.sum_mul, (inducedDist_isDistribution (fun x => (hME_disc x).1) hwME).2,
                one_mul]
      have hwN_ge : ε * (Fintype.card X : ℝ) ≤ weight N :=
        (le_div_iff₀ hcard).mp hNle.le
      have hwMt_le : weight Mtilde ≤ (1 + ζ) * (ε * (Fintype.card X : ℝ)) := by
        have := (div_le_iff₀ hcard).mp hhi
        linarith
      have hrat_le : weight Mtilde / weight N ≤ 1 + ζ := by
        rw [div_le_iff₀ hN_w]
        calc weight Mtilde ≤ (1 + ζ) * (ε * (Fintype.card X : ℝ)) := hwMt_le
          _ ≤ (1 + ζ) * weight N := mul_le_mul_of_nonneg_left hwN_ge (by linarith)
      calc relEntropy (inducedDist M_E) (inducedDist Mtilde) -
            relEntropy (inducedDist M_E) (inducedDist N)
          ≤ Real.log (weight Mtilde / weight N) := hsum
        _ ≤ Real.log (1 + ζ) := Real.log_le_log (div_pos hwMt hN_w) hrat_le
        _ ≤ ζ := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ζ)]
    rw [hMseq]
    exact ⟨hbound, hbound⟩

/-- **Counterexample to the unguarded statement of Lemma 12 (`lem:RE_approx`, `main.tex:512-524`)**:
Without assuming `|M*| = ε m` (or restricting `M^{t+1}` to a scaling projection `min(1, c̃ · N)`),
there exist genuine discrete measures on `Fin 2` with `ε = 1/2`, `ζ = 1/4`, `|M_E| = ε * 2 = 1`,
`N = M* = (1, 1)` (the exact Bregman projection of `N = M^t (1 - γ)^0` onto `Γ_{1/2}`), and
`Mtilde = (1/2, 1)` which IS a genuine `(ζ ε m)`-approximate Bregman projection of `M*` onto
`Γ_{1/2}` (in particular `KL(M_E || Mtilde) - KL(M_E || M*) ≤ ζ ε m`), yet
`RE(D_E || D_Mtilde) - RE(D_E || D_M*)` and `RE(D_E || D_Mtilde) - RE(D_E || D_N)` both equal
`log (3 / 2) > 1 / 4 = ζ`. -/
theorem re_approx_counterexample :
    ∃ (ε ζ : ℝ) (M_E N Mstar Mtilde : Fin 2 → ℝ),
      0 < ε ∧ ε < 1 ∧ 0 < ζ ∧ ζ < 1 / 2 ∧
      IsDiscreteMeasure M_E ∧ weight M_E = ε * (Fintype.card (Fin 2) : ℝ) ∧
      IsDiscreteMeasure N ∧ IsBregmanProjection ε N Mstar ∧
      IsApproxBregmanProjection ε (ζ * ε * (Fintype.card (Fin 2) : ℝ)) Mstar Mtilde ∧
      klDivReal M_E Mtilde - klDivReal M_E Mstar ≤ ζ * ε * (Fintype.card (Fin 2) : ℝ) ∧
      ζ < relEntropy (inducedDist M_E) (inducedDist Mtilde) -
            relEntropy (inducedDist M_E) (inducedDist Mstar) ∧
      ζ < relEntropy (inducedDist M_E) (inducedDist Mtilde) -
            relEntropy (inducedDist M_E) (inducedDist N) := by
  let M_E : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let N : Fin 2 → ℝ := fun _ => 1
  let Mtilde : Fin 2 → ℝ := fun i => if i = 0 then 1 / 2 else 1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlog2 : Real.log 2 < 3 / 4 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hre_gt : (1 / 4 : ℝ) <
      relEntropy (inducedDist M_E) (inducedDist Mtilde) -
        relEntropy (inducedDist M_E) (inducedDist N) := by
    have hwE : weight M_E = 1 := by simp [weight, M_E]
    have hwN : weight N = 2 := by norm_num [weight, N]
    have hwMt : weight Mtilde = 3 / 2 := by norm_num [weight, Mtilde]
    have hre_diff : relEntropy (inducedDist M_E) (inducedDist Mtilde) -
        relEntropy (inducedDist M_E) (inducedDist N) = Real.log (3 / 2) := by
      simp only [relEntropy, Fin.sum_univ_two, inducedDist, hwE, hwN, hwMt, M_E, Mtilde, N,
        ↓reduceIte, h10, div_one, one_mul, zero_div, zero_mul, add_zero]
      have h1 : (1 : ℝ) / (1 / 2 / (3 / 2)) = 3 := by norm_num
      have h2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
      rw [h1, h2, ← Real.log_div (by norm_num) (by norm_num)]
    rw [hre_diff, ← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hexp1 : Real.exp 1 < (3 / 2 : ℝ) ^ 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp (1 / 4)) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hle
    push Not at hle
    have h4 : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 4)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hle 4
    linarith
  refine ⟨1 / 2, 1 / 4, M_E, N, N, Mtilde, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, hre_gt, hre_gt⟩
  · intro i; fin_cases i <;> simp [M_E]
  · simp [weight, M_E]
  · intro i; simp [N]
  · exact isBregmanProjection_self ⟨fun _ => ⟨by norm_num, le_rfl⟩,
      by norm_num [density, weight, N]⟩
  · refine ⟨⟨fun i => by fin_cases i <;> norm_num [Mtilde],
      by norm_num [density, weight, Mtilde]⟩, fun M hM => ?_⟩
    have hacMt : ∀ x, Mtilde x = 0 → M x = 0 := fun x hx => by
      fin_cases x <;> norm_num [Mtilde] at hx
    have hacN : ∀ x, N x = 0 → M x = 0 := fun x hx => by norm_num [N] at hx
    rw [klDivENN_of_ac hacMt, klDivENN_of_ac hacN,
      ← ENNReal.ofReal_add (klDivReal_nonneg (fun x => (hM.1 x).1) (fun _ => zero_le_one) hacN)
        (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : klDivReal M Mtilde - klDivReal M N = M 0 * Real.log 2 - 1 / 2 := by
      simp only [klDivReal, Fin.sum_univ_two, Mtilde, N, ↓reduceIte, h10, div_one]
      have h0 : M 0 * Real.log (M 0 / (1 / 2)) - M 0 * Real.log (M 0) = M 0 * Real.log 2 := by
        rcases eq_or_lt_of_le (hM.1 0).1 with h0 | hpos
        · simp [← h0]
        · rw [div_div_eq_mul_div, div_one, Real.log_mul hpos.ne' two_ne_zero]
          ring
      linarith
    have hM0_le : M 0 ≤ 1 := (hM.1 0).2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : M 0 * Real.log 2 ≤ Real.log 2 := by nlinarith
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [hcard]
    linarith
  · have hval : klDivReal M_E Mtilde - klDivReal M_E N = Real.log 2 - 1 / 2 := by
      simp only [klDivReal, Fin.sum_univ_two, M_E, Mtilde, N, ↓reduceIte, h10, div_one,
        mul_zero, zero_mul, Real.log_one]
      norm_num
      ring
    rw [hval]
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [hcard]
    linarith

end ApproxProjectionRE

end Papers.arxiv_2510_05089
