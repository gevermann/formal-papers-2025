module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajrudin Fejzić, "The
   Marcinkiewicz-Zygmund Property for Riemann Differences with Geometric Nodes",
   arXiv:2507.11463v2, https://arxiv.org/abs/2507.11463. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.OrthogonalDerivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Riemann Differences and the Marcinkiewicz-Zygmund Property

Core definitions and API lemmas for Peano differentiability (reusing `Real.HasPeanoDerivAt`),
Lagrange-weighted Riemann differences, general difference operators, the Marcinkiewicz-Zygmund
(MZ) property, the critical modulus annulus, and geometric / symmetric-geometric operators.

## Main declarations

* `Papers.arxiv_2507_11463.PeanoDifferentiableAt`,
  `Papers.arxiv_2507_11463.peanoDeriv`: pointwise `n`-th order Peano differentiability.
* `Papers.arxiv_2507_11463.riemannWeights`,
  `Papers.arxiv_2507_11463.riemannDiff`,
  `Papers.arxiv_2507_11463.HasRiemannDerivAt`,
  `Papers.arxiv_2507_11463.RiemannDifferentiableAt`,
  `Papers.arxiv_2507_11463.riemannDeriv`: Lagrange-weighted Riemann differences and derivatives.
* `Papers.arxiv_2507_11463.diffOp`,
  `Papers.arxiv_2507_11463.realDiffOp`,
  `Papers.arxiv_2507_11463.IsDifferenceOfOrder`,
  `Papers.arxiv_2507_11463.IsRealDifferenceOfOrder`,
  `Papers.arxiv_2507_11463.HasMZProperty`,
  `Papers.arxiv_2507_11463.HasRealMZProperty`: general difference operators and the MZ property.
* `Papers.arxiv_2507_11463.criticalAnnulus`,
  `Papers.arxiv_2507_11463.geoFinset`,
  `Papers.arxiv_2507_11463.geoCoeffs`,
  `Papers.arxiv_2507_11463.geoNodes`,
  `Papers.arxiv_2507_11463.geoDiffOp`,
  `Papers.arxiv_2507_11463.geoDiffOpNoZero`,
  `Papers.arxiv_2507_11463.geoDiffOpReal`,
  `Papers.arxiv_2507_11463.symmPlusPoly`,
  `Papers.arxiv_2507_11463.symmMinusPoly`,
  `Papers.arxiv_2507_11463.symmPlusPolyReal`,
  `Papers.arxiv_2507_11463.symmMinusPolyReal`,
  `Papers.arxiv_2507_11463.symmGeoFinset`,
  `Papers.arxiv_2507_11463.symmGeoCoeffs`,
  `Papers.arxiv_2507_11463.symmGeoNodes`,
  `Papers.arxiv_2507_11463.symmGeoDiffOp`,
  `Papers.arxiv_2507_11463.symmGeoDiffOpReal`: critical annulus and geometric-node operators.

## Source correspondence

Corresponds to Definitions and Notation in Section 1 (`Th11.tex:62-132`), Section 2
(`Th11.tex:193-241`), Section 3 (`Th11.tex:474-486`), and Section 4 (`Th11.tex:535-611`) of
`arXiv:2507.11463v2`.

## Formalization Notes

None in the definitions themselves.
-/

public section

namespace Papers.arxiv_2507_11463

open Asymptotics Filter Topology
open scoped Nat Polynomial

/-! ### 1. Asymptotic `o(h ^ n)` API along `𝓝[≠] 0` -/

section AsymptoticAPI

/-- Equivalence between `f =o[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n)` and convergence of
`‖f h‖ / |h| ^ n` to `0` along `𝓝[≠] 0`. -/
theorem isLittleO_nhdsWithin_ne_pow_iff_tendsto {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (f : ℝ → 𝕜) (n : ℕ) :
    (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) ↔
      Tendsto (fun h : ℝ ↦ ‖f h‖ / |h| ^ n) (𝓝[≠] 0) (𝓝 0) := by
  rw [← isLittleO_norm_left, ← isLittleO_norm_right]
  have hne : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖h ^ n‖ = 0 → ‖f h‖ = 0 :=
    eventually_mem_nhdsWithin.mono fun h hh h0 ↦ by
      rw [Real.norm_eq_abs, abs_pow] at h0
      exact absurd h0 (pow_pos (abs_pos.mpr hh) n).ne'
  rw [Asymptotics.isLittleO_iff_tendsto' hne]
  simp_rw [Real.norm_eq_abs, abs_pow]

/-- Epsilon-delta characterization of `f =o[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n)`. -/
theorem isLittleO_nhdsWithin_ne_pow_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (f : ℝ → 𝕜) (n : ℕ) :
    (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → ‖f h‖ ≤ ε * |h| ^ n := by
  rw [Asymptotics.isLittleO_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h hε))
    refine ⟨δ, hδ, fun h hh0 hhδ ↦ ?_⟩
    have hmem : dist h 0 < δ := by simpa [Real.dist_eq] using hhδ
    simpa only [Real.norm_eq_abs, abs_pow] using hball hmem hh0
  · obtain ⟨δ, hδ, hle⟩ := h ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun h hmem hh0 ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hmem
    simpa only [Real.norm_eq_abs, abs_pow] using hle h hh0 hmem

/-- Monotonicity in the power exponent: if `m ≤ n` and `f =o[𝓝[≠] 0] (· ^ n)`, then
`f =o[𝓝[≠] 0] (· ^ m)`. -/
theorem isLittleO_nhdsWithin_ne_pow_of_le {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {f : ℝ → 𝕜} {m n : ℕ} (hmn : m ≤ n)
    (hf : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) :
    f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m := by
  refine hf.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun h hh _ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  simp only [Real.norm_eq_abs, abs_pow, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg h) hh.le hmn

/-- Any function `f =o[𝓝[≠] 0] (· ^ n)` converges to `0` along `𝓝[≠] 0`. -/
theorem tendsto_zero_of_isLittleO_nhdsWithin_ne_pow {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {f : ℝ → 𝕜} {n : ℕ} (hf : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) :
    Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  have hf0 : f =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    simpa only [pow_zero] using isLittleO_nhdsWithin_ne_pow_of_le (Nat.zero_le n) hf
  exact hf0.tendsto_zero_of_tendsto tendsto_const_nhds

/-- Rescaling the argument by a nonzero real constant `c ≠ 0` preserves
`· =o[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n)`. -/
theorem isLittleO_nhdsWithin_ne_pow_comp_mul_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (f : ℝ → 𝕜) (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ((fun h : ℝ ↦ f (c * h)) =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) ↔
      (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) := by
  have hmul : Tendsto (fun h : ℝ ↦ c * h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc0 : Tendsto (fun h : ℝ ↦ c * h) (𝓝 0) (𝓝 (c * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [mul_zero] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun h hh ↦ mul_ne_zero hc hh
  have hdiv : Tendsto (fun h : ℝ ↦ c⁻¹ * h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc0 : Tendsto (fun h : ℝ ↦ c⁻¹ * h) (𝓝 0) (𝓝 (c⁻¹ * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [mul_zero] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun h hh ↦ mul_ne_zero (inv_ne_zero hc) hh
  constructor
  · intro hf
    have hcomp := hf.comp_tendsto hdiv
    have hbig : (fun h : ℝ ↦ (c⁻¹ * h) ^ n) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n) := by
      refine Asymptotics.isBigO_iff.mpr ⟨|c⁻¹| ^ n, Eventually.of_forall fun h ↦ ?_⟩
      simp only [Real.norm_eq_abs, abs_pow, abs_mul, mul_pow, le_refl]
    refine (hcomp.trans_isBigO hbig).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun h ↦ by simp [← mul_assoc, mul_inv_cancel₀ hc]
  · intro hf
    have hcomp := hf.comp_tendsto hmul
    have hbig : (fun h : ℝ ↦ (c * h) ^ n) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n) := by
      refine Asymptotics.isBigO_iff.mpr ⟨|c| ^ n, Eventually.of_forall fun h ↦ ?_⟩
      simp only [Real.norm_eq_abs, abs_pow, abs_mul, mul_pow, le_refl]
    exact hcomp.trans_isBigO hbig

/-- A complex-valued function is `o(h ^ n)` along `𝓝[≠] 0` if and only if both its real and
imaginary parts are `o(h ^ n)` along `𝓝[≠] 0`. -/
theorem isLittleO_nhdsWithin_ne_complex_iff (f : ℝ → ℂ) (n : ℕ) :
    (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) ↔
      ((fun h : ℝ ↦ (f h).re) =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) ∧
        ((fun h : ℝ ↦ (f h).im) =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · refine (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun h ↦ ?_⟩).trans_isLittleO hf
      simp only [Real.norm_eq_abs, one_mul]
      exact Complex.abs_re_le_norm (f h)
    · refine (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun h ↦ ?_⟩).trans_isLittleO hf
      simp only [Real.norm_eq_abs, one_mul]
      exact Complex.abs_im_le_norm (f h)
  · rintro ⟨hre, him⟩
    have h1 : (fun h : ℝ ↦ ((f h).re : ℂ)) =o[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n) := by
      rw [isLittleO_nhdsWithin_ne_pow_iff] at hre ⊢
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hre
    have h2 : (fun h : ℝ ↦ ((f h).im : ℂ) * Complex.I) =o[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n) := by
      rw [isLittleO_nhdsWithin_ne_pow_iff] at him ⊢
      simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] using him
    simpa only [Complex.re_add_im] using h1.add h2

theorem isLittleO_nhdsWithin_ne_zero_iff_continuousAt {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    (f =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ)) ↔ ContinuousAt f 0 := by
  rw [Asymptotics.isLittleO_one_iff ℝ, ← continuousWithinAt_compl_self]
  simp [ContinuousWithinAt, hf0]

end AsymptoticAPI

/-! ### 2. Pointwise Peano Differentiability API -/

section PeanoDerivative

/-- `PeanoDifferentiableAt f c n` holds when `f` has an `n`-th order Peano derivative at `c`. -/
@[nolint defsWithUnderscore]
def PeanoDifferentiableAt (f : ℝ → ℝ) (c : ℝ) (n : ℕ) : Prop :=
  ∃ fn : ℝ, Real.HasPeanoDerivAt f c n fn

/-- Definitional characterization of `PeanoDifferentiableAt`. -/
theorem peanoDifferentiableAt_def (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    PeanoDifferentiableAt f c n = ∃ fn : ℝ, Real.HasPeanoDerivAt f c n fn := by rfl

@[simp, grind =]
theorem peanoDifferentiableAt_iff (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    PeanoDifferentiableAt f c n ↔ ∃ fn : ℝ, Real.HasPeanoDerivAt f c n fn := by rfl

/-- The `n`-th Peano derivative of `f` at `c` (chosen via `Classical.choose` when
`PeanoDifferentiableAt f c n` holds, and `0` otherwise). -/
@[nolint defsWithUnderscore]
noncomputable def peanoDeriv (f : ℝ → ℝ) (c : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ fn : ℝ, Real.HasPeanoDerivAt f c n fn then Classical.choose h else 0

/-- If `PeanoDifferentiableAt f c n`, then `peanoDeriv f c n` witnesses `Real.HasPeanoDerivAt`. -/
theorem peanoDeriv_spec {f : ℝ → ℝ} {c : ℝ} {n : ℕ} (h : PeanoDifferentiableAt f c n) :
    Real.HasPeanoDerivAt f c n (peanoDeriv f c n) := by
  have h' : ∃ fn : ℝ, Real.HasPeanoDerivAt f c n fn := (peanoDifferentiableAt_iff f c n).mp h
  unfold peanoDeriv
  split_ifs
  exact Classical.choose_spec h'

/-- When `¬ PeanoDifferentiableAt f c n`, `peanoDeriv f c n = 0`. -/
theorem peanoDeriv_eq_zero {f : ℝ → ℝ} {c : ℝ} {n : ℕ} (h : ¬ PeanoDifferentiableAt f c n) :
    peanoDeriv f c n = 0 := by
  have h' : ¬ ∃ fn : ℝ, Real.HasPeanoDerivAt f c n fn := by
    rwa [← peanoDifferentiableAt_iff]
  unfold peanoDeriv
  split_ifs
  rfl

/-- If `Real.HasPeanoDerivAt f c n fn`, then `peanoDeriv f c n = fn`. -/
theorem peanoDeriv_eq_of_hasPeanoDerivAt {f : ℝ → ℝ} {c : ℝ} {n : ℕ} {fn : ℝ}
    (h : Real.HasPeanoDerivAt f c n fn) : peanoDeriv f c n = fn :=
  (peanoDeriv_spec ⟨fn, h⟩).eq h

/-- Zeroth-order Peano differentiability coincides with continuity at `c` and value `f c`. -/
theorem hasPeanoDerivAt_zero_iff (f : ℝ → ℝ) (c fn : ℝ) :
    Real.HasPeanoDerivAt f c 0 fn ↔ fn = f c ∧ ContinuousAt f c := by
  rw [Real.hasPeanoDerivAt_iff]
  constructor
  · rintro ⟨_, hc⟩
    have hcont : ContinuousAt f c := Real.HasPeanoDerivAt.continuousAt ⟨_, hc⟩
    have hf0 : f (c + 0) - fn = 0 := by
      have h0 : ‖f (c + 0) - fn‖ ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨s, hs, hbs⟩ := (hc.bound hε).exists_mem
        simpa using hbs 0 (mem_of_mem_nhds hs)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h0))
    rw [add_zero, sub_eq_zero] at hf0
    exact ⟨hf0.symm, hcont⟩
  · rintro ⟨rfl, hcont⟩
    refine ⟨Fin.elim0, ?_⟩
    have hshift : Tendsto (fun t : ℝ ↦ f (c + t) - f c) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hadd : Tendsto (fun t : ℝ ↦ c + t) (𝓝 (0 : ℝ)) (𝓝 c) := by
        simpa using (continuous_const_add c).tendsto (0 : ℝ)
      have hct : Tendsto (fun t : ℝ ↦ f (c + t)) (𝓝 (0 : ℝ)) (𝓝 (f c)) :=
        hcont.tendsto.comp hadd
      simpa using hct.sub (tendsto_const_nhds (x := f c))
    simpa [Fin.sum_univ_zero, Nat.factorial_zero] using (isLittleO_one_iff ℝ).mpr hshift

/-- First-order Peano differentiability coincides with `HasDerivAt`. -/
theorem hasPeanoDerivAt_one_iff (f : ℝ → ℝ) (c f' : ℝ) :
    Real.HasPeanoDerivAt f c 1 f' ↔ HasDerivAt f f' c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.hasPeanoDerivAt⟩
  rw [Real.hasPeanoDerivAt_iff] at h
  obtain ⟨v, hv⟩ := h
  have hv0 : v 0 = f c := by
    have hb : ∀ ε > 0, |f (c + 0) - (v 0 + f' * 0)| ≤ ε * |0 ^ 1| := fun ε hε ↦ by
      obtain ⟨s, hs, hbs⟩ := (hv.bound hε).exists_mem
      simpa [Fin.sum_univ_one] using hbs 0 (mem_of_mem_nhds hs)
    have hle : |f c - v 0| ≤ 0 := by
      simpa using hb 1 zero_lt_one
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle)).symm
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine hv.congr (fun t ↦ ?_) (fun t ↦ ?_)
  · simp only [Fin.sum_univ_one, Fin.val_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_zero, mul_one, Nat.factorial_one, pow_one, hv0, smul_eq_mul]
    ring
  · simp

/-- If `Real.HasPeanoDerivAt f c n fn` holds with lower-order coefficients `v : Fin n → ℝ`, then
for any `m < n`, `Real.HasPeanoDerivAt f c m (v ⟨m, hm⟩)` holds as well. -/
theorem hasPeanoDerivAt_lt_of_witness {f : ℝ → ℝ} {c fn : ℝ} {n m : ℕ} (hmn : m < n)
    {v : Fin n → ℝ}
    (hv : (fun t : ℝ ↦
      f (c + t) - (∑ k : Fin n, v k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) +
        fn / (n ! : ℝ) * t ^ n)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ n)) :
    Real.HasPeanoDerivAt f c m (v ⟨m, hmn⟩) := by
  rw [Real.hasPeanoDerivAt_iff]
  refine ⟨fun k ↦ v ⟨k.val, k.isLt.trans hmn⟩, ?_⟩
  let tail : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.Ico (m + 1) n,
      (if hk : k < n then v ⟨k, hk⟩ else 0) / (k ! : ℝ) * t ^ k + fn / (n ! : ℝ) * t ^ n
  have hsplit : ∀ t : ℝ,
      f (c + t) - (∑ k : Fin m, v ⟨k.val, k.isLt.trans hmn⟩ / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) +
        v ⟨m, hmn⟩ / (m ! : ℝ) * t ^ m) =
      (f (c + t) - (∑ k : Fin n, v k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) + fn / (n ! : ℝ) * t ^ n)) +
        tail t := by
    intro t
    let g : ℕ → ℝ := fun k ↦ (if hk : k < n then v ⟨k, hk⟩ else 0) / (k ! : ℝ) * t ^ k
    have hgn : ∑ k : Fin n, v k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) = ∑ k ∈ Finset.range n, g k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [g, k.isLt]
    have hgm : ∑ k : Fin m, v ⟨k.val, k.isLt.trans hmn⟩ / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) =
        ∑ k ∈ Finset.range m, g k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [g, k.isLt.trans hmn]
    have hdecomp : ∑ k ∈ Finset.range n, g k =
        (∑ k ∈ Finset.range m, g k) + g m + ∑ k ∈ Finset.Ico (m + 1) n, g k := by
      rw [← Finset.sum_range_add_sum_Ico g (Nat.succ_le_of_lt hmn), Finset.sum_range_succ]
    have hgm_val : g m = v ⟨m, hmn⟩ / (m ! : ℝ) * t ^ m := by simp [g, hmn]
    rw [hgn, hgm, hdecomp, hgm_val]
    dsimp only [tail, g]
    ring
  simp_rw [hsplit]
  have h1 : (fun t : ℝ ↦
      f (c + t) - (∑ k : Fin n, v k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) +
        fn / (n ! : ℝ) * t ^ n)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ m) := by
    refine hv.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    simp only [Real.norm_eq_abs, abs_pow, one_mul]
    exact pow_le_pow_of_le_one (abs_nonneg t) ht.le hmn.le
  have h2 : tail =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ m) := by
    have hpow : ∀ r : ℕ, m < r →
        (fun t : ℝ ↦ t ^ r) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ m) := fun r hr ↦ by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hε)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have ht1 : |t| ≤ 1 := ht.le.trans (min_le_left _ _)
      have htε : |t| ≤ ε := ht.le.trans (min_le_right _ _)
      simp only [Real.norm_eq_abs, abs_pow]
      calc |t| ^ r ≤ |t| ^ (m + 1) := pow_le_pow_of_le_one (abs_nonneg t) ht1 hr
        _ = |t| * |t| ^ m := pow_succ' _ _
        _ ≤ ε * |t| ^ m := mul_le_mul_of_nonneg_right htε (pow_nonneg (abs_nonneg t) m)
    have hsum : (fun t : ℝ ↦ ∑ k ∈ Finset.Ico (m + 1) n,
        (if hk : k < n then v ⟨k, hk⟩ else 0) / (k ! : ℝ) * t ^ k) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ t ^ m) := by
      have hfun : (fun t : ℝ ↦ ∑ k ∈ Finset.Ico (m + 1) n,
          (if hk : k < n then v ⟨k, hk⟩ else 0) / (k ! : ℝ) * t ^ k) =
          ∑ k ∈ Finset.Ico (m + 1) n,
            fun t : ℝ ↦ (if hk : k < n then v ⟨k, hk⟩ else 0) / (k ! : ℝ) * t ^ k :=
        funext fun t ↦ by simp only [Finset.sum_apply]
      rw [hfun]
      refine Asymptotics.IsLittleO.sum fun k hk ↦ ?_
      exact (Asymptotics.isBigO_const_mul_self
        ((if hk : k < n then v ⟨k, hk⟩ else 0) / (k ! : ℝ))
        (fun t : ℝ ↦ t ^ k) (𝓝 (0 : ℝ))).trans_isLittleO
        (hpow k (Finset.mem_Ico.mp hk).1)
    exact hsum.add ((Asymptotics.isBigO_const_mul_self (fn / (n ! : ℝ))
      (fun t : ℝ ↦ t ^ n) (𝓝 (0 : ℝ))).trans_isLittleO (hpow n hmn))
  exact h1.add h2

/-- Monotonicity of `PeanoDifferentiableAt` in the order `m ≤ n`. -/
theorem PeanoDifferentiableAt.of_le {f : ℝ → ℝ} {c : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hf : PeanoDifferentiableAt f c n) : PeanoDifferentiableAt f c m := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact hf
  · obtain ⟨fn, v, hv⟩ := hf
    exact ⟨v ⟨m, hlt⟩, hasPeanoDerivAt_lt_of_witness hlt hv⟩

/-- When `1 ≤ n` and `PeanoDifferentiableAt f c (n - 1)` holds, the unique lower-order Peano
derivatives `k ↦ peanoDeriv f c k.val` (`k : Fin n`) yield the `(n - 1)`-th Taylor approximation. -/
theorem peanoDeriv_taylor_isLittleO {f : ℝ → ℝ} {c : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : PeanoDifferentiableAt f c (n - 1)) :
    (fun t : ℝ ↦
      f (c + t) - ∑ k : Fin n, peanoDeriv f c k.val / ((k.val)! : ℝ) * t ^ k.val) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ (n - 1)) := by
  obtain ⟨fn_prev, v, hv⟩ := hf
  have hfn : peanoDeriv f c (n - 1) = fn_prev :=
    peanoDeriv_eq_of_hasPeanoDerivAt ⟨v, hv⟩
  have hvk : ∀ k : Fin (n - 1), peanoDeriv f c k.val = v k := fun k ↦
    peanoDeriv_eq_of_hasPeanoDerivAt (hasPeanoDerivAt_lt_of_witness k.isLt hv)
  refine hv.congr_left fun t ↦ ?_
  congr 1
  have hsplit : ∑ k : Fin n, peanoDeriv f c k.val / ((k.val)! : ℝ) * t ^ k.val =
      (∑ k : Fin (n - 1), peanoDeriv f c k.val / ((k.val)! : ℝ) * t ^ k.val) +
        peanoDeriv f c (n - 1) / (((n - 1)!) : ℝ) * t ^ (n - 1) := by
    cases h : n - 1 with
    | zero =>
      have hn1 : n = 1 := by omega
      subst hn1
      simp
    | succ m =>
      have hnm : n = (m + 1) + 1 := by omega
      subst hnm
      rw [Fin.sum_univ_castSucc]
      rfl
  rw [hsplit, hfn]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hvk k]

end PeanoDerivative

/-! ### 3. Lagrange-Weighted Riemann Differences and Derivatives -/

section RiemannDifference

/-- The Lagrange nodal weights `a_k = (∏ j ≠ k, (b k - b j))⁻¹` associated to nodes
`b : Fin (n + 1) → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def riemannWeights {n : ℕ} (b : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  Lagrange.nodalWeight Finset.univ b k

/-- Definitional unfolding of `riemannWeights`. -/
theorem riemannWeights_def {n : ℕ} (b : Fin (n + 1) → ℝ) :
    riemannWeights b = fun k ↦ Lagrange.nodalWeight Finset.univ b k := by rfl

/-- Explicit product formula for `riemannWeights`. -/
@[simp, grind =]
theorem riemannWeights_apply {n : ℕ} (b : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    riemannWeights b k = (∏ j ∈ Finset.univ.erase k, (b k - b j))⁻¹ := by
  rw [riemannWeights, Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal]

/-- When `b` is injective, all `riemannWeights b k` are nonzero. -/
theorem riemannWeights_ne_zero {n : ℕ} {b : Fin (n + 1) → ℝ} (hb : Function.Injective b)
    (k : Fin (n + 1)) : riemannWeights b k ≠ 0 :=
  Lagrange.nodalWeight_ne_zero hb.injOn (Finset.mem_univ k)

/-- The Riemann difference `R_h f(c) = ∑ k, riemannWeights b k * f (c + b k * h)` for nodes
`b : Fin (n + 1) → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def riemannDiff {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (c h : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), riemannWeights b k * f (c + b k * h)

/-- Definitional unfolding of `riemannDiff`. -/
theorem riemannDiff_def {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (c h : ℝ) :
    riemannDiff b f c h = ∑ k : Fin (n + 1), riemannWeights b k * f (c + b k * h) := by rfl

@[simp, grind =]
theorem riemannDiff_apply {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (c h : ℝ) :
    riemannDiff b f c h = ∑ k : Fin (n + 1), riemannWeights b k * f (c + b k * h) := by rfl

/-- `HasRiemannDerivAt b f c L` holds when `n! * riemannDiff b f c h / h ^ n → L` as `h → 0`
along `𝓝[≠] 0`. -/
@[nolint defsWithUnderscore]
def HasRiemannDerivAt {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (c L : ℝ) : Prop :=
  Tendsto (fun h : ℝ ↦ (n ! : ℝ) * riemannDiff b f c h / h ^ n) (𝓝[≠] 0) (𝓝 L)

/-- Definitional unfolding of `HasRiemannDerivAt`. -/
theorem hasRiemannDerivAt_def {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    HasRiemannDerivAt b f c L =
      Tendsto (fun h : ℝ ↦ (n ! : ℝ) * riemannDiff b f c h / h ^ n) (𝓝[≠] 0) (𝓝 L) := by rfl

@[simp, grind =]
theorem hasRiemannDerivAt_iff {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    HasRiemannDerivAt b f c L ↔
      Tendsto (fun h : ℝ ↦ (n ! : ℝ) * riemannDiff b f c h / h ^ n) (𝓝[≠] 0) (𝓝 L) := by rfl

/-- `RiemannDifferentiableAt b f c` holds when the `n`-th Riemann derivative of `f` at `c`
exists. -/
@[nolint defsWithUnderscore]
def RiemannDifferentiableAt {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ L : ℝ, HasRiemannDerivAt b f c L

theorem riemannDifferentiableAt_def {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (c : ℝ) :
    RiemannDifferentiableAt b f c = ∃ L : ℝ, HasRiemannDerivAt b f c L := by rfl

@[simp, grind =]
theorem riemannDifferentiableAt_iff {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (c : ℝ) :
    RiemannDifferentiableAt b f c ↔ ∃ L : ℝ, HasRiemannDerivAt b f c L := by rfl

/-- The `n`-th Riemann derivative of `f` at `c` with nodes `b`, when it exists (`0` otherwise). -/
@[nolint defsWithUnderscore]
noncomputable def riemannDeriv {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (c : ℝ) : ℝ := by
  classical
  exact if h : ∃ L : ℝ, HasRiemannDerivAt b f c L then Classical.choose h else 0

/-- When `RiemannDifferentiableAt b f c` holds, `riemannDeriv b f c` witnesses it. -/
theorem riemannDeriv_spec {n : ℕ} {b : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {c : ℝ}
    (h : RiemannDifferentiableAt b f c) : HasRiemannDerivAt b f c (riemannDeriv b f c) := by
  have h' : ∃ L : ℝ, HasRiemannDerivAt b f c L := (riemannDifferentiableAt_iff b f c).mp h
  unfold riemannDeriv
  split_ifs
  exact Classical.choose_spec h'

/-- When `¬ RiemannDifferentiableAt b f c`, `riemannDeriv b f c = 0`. -/
theorem riemannDeriv_eq_zero {n : ℕ} {b : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {c : ℝ}
    (h : ¬ RiemannDifferentiableAt b f c) : riemannDeriv b f c = 0 := by
  have h' : ¬ ∃ L : ℝ, HasRiemannDerivAt b f c L := by
    rwa [← riemannDifferentiableAt_iff]
  unfold riemannDeriv
  split_ifs
  rfl

/-- Uniqueness of the `n`-th Riemann derivative (`HasRiemannDerivAt`). -/
theorem HasRiemannDerivAt.eq {n : ℕ} {b : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {c L₁ L₂ : ℝ}
    (h₁ : HasRiemannDerivAt b f c L₁) (h₂ : HasRiemannDerivAt b f c L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

end RiemannDifference

/-! ### 4. General Difference Operators, Order, and MZ Property -/

section GeneralDifference

/-- Complex-valued linear difference operator `Df(h) = ∑ k ∈ s, a k * f (b k * h)`. -/
@[nolint defsWithUnderscore]
def diffOp {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ) (f : ℝ → ℂ) (h : ℝ) : ℂ :=
  ∑ k ∈ s, a k * f (b k * h)

/-- Definitional unfolding of `diffOp`. -/
theorem diffOp_def {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ) :
    diffOp s a b = fun f h ↦ ∑ k ∈ s, a k * f (b k * h) := by rfl

@[simp, grind =]
theorem diffOp_apply {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ)
    (f : ℝ → ℂ) (h : ℝ) :
    diffOp s a b f h = ∑ k ∈ s, a k * f (b k * h) := by rfl

/-- Additivity of `diffOp` in the function argument. -/
theorem diffOp_add {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ)
    (f g : ℝ → ℂ) (h : ℝ) :
    diffOp s a b (fun x ↦ f x + g x) h = diffOp s a b f h + diffOp s a b g h := by
  simp only [diffOp_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `diffOp` in the function argument. -/
theorem diffOp_const_mul {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ)
    (c : ℂ) (f : ℝ → ℂ) (h : ℝ) :
    diffOp s a b (fun x ↦ c * f x) h = c * diffOp s a b f h := by
  simp only [diffOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `diffOp` preserves `=o[𝓝[≠] 0] (· ^ m)` whenever the `b k = 0` terms vanish (`a k * f 0 = 0`).
-/
theorem diffOp_isLittleO {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ)
    {f : ℝ → ℂ} {m : ℕ} (hf : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m)
    (hf0 : ∀ k ∈ s, b k = 0 → a k * f 0 = 0) :
    diffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m := by
  have hterm : ∀ k ∈ s, (fun h : ℝ ↦ a k * f (b k * h)) =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m := by
    intro k hk
    by_cases hbk : b k = 0
    · simp only [hbk, zero_mul, hf0 k hk hbk, isLittleO_zero]
    · have hcomp := (isLittleO_nhdsWithin_ne_pow_comp_mul_iff f m hbk).mpr hf
      exact (Asymptotics.isBigO_const_mul_self (a k) _ _).trans_isLittleO hcomp
  have hfun : diffOp s a b f = ∑ k ∈ s, fun h : ℝ ↦ a k * f (b k * h) :=
    funext fun h ↦ by simp only [diffOp_apply, Finset.sum_apply]
  rw [hfun]
  exact Asymptotics.IsLittleO.sum hterm

/-- `diffOp` preserves `=o[𝓝[≠] 0] (· ^ m)` whenever `f 0 = 0`. -/
theorem diffOp_isLittleO_of_apply_zero {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ)
    {f : ℝ → ℂ} {m : ℕ} (hf : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m) (hf0 : f 0 = 0) :
    diffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m :=
  diffOp_isLittleO s a b hf fun _ _ _ ↦ by simp [hf0]

/-- `diffOp` preserves `=o[𝓝[≠] 0] (· ^ m)` whenever all nodes `b k` (`k ∈ s`) are nonzero. -/
theorem diffOp_isLittleO_of_ne_zero {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ)
    {f : ℝ → ℂ} {m : ℕ} (hf : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m)
    (hb : ∀ k ∈ s, b k ≠ 0) :
    diffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m :=
  diffOp_isLittleO s a b hf fun k hk hbk ↦ absurd hbk (hb k hk)

/-- Real-valued linear difference operator `Df(h) = ∑ k ∈ s, a k * f (b k * h)`. -/
@[nolint defsWithUnderscore]
def realDiffOp {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∑ k ∈ s, a k * f (b k * h)

/-- Definitional unfolding of `realDiffOp`. -/
theorem realDiffOp_def {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ) :
    realDiffOp s a b = fun f h ↦ ∑ k ∈ s, a k * f (b k * h) := by rfl

@[simp, grind =]
theorem realDiffOp_apply {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ)
    (f : ℝ → ℝ) (h : ℝ) :
    realDiffOp s a b f h = ∑ k ∈ s, a k * f (b k * h) := by rfl

/-- `realDiffOp` preserves `=o[𝓝[≠] 0] (· ^ m)` whenever `a k * f 0 = 0` for `b k = 0`. -/
theorem realDiffOp_isLittleO {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ)
    {f : ℝ → ℝ} {m : ℕ} (hf : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m)
    (hf0 : ∀ k ∈ s, b k = 0 → a k * f 0 = 0) :
    realDiffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m := by
  have hterm : ∀ k ∈ s, (fun h : ℝ ↦ a k * f (b k * h)) =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m := by
    intro k hk
    by_cases hbk : b k = 0
    · simp only [hbk, zero_mul, hf0 k hk hbk, isLittleO_zero]
    · have hcomp := (isLittleO_nhdsWithin_ne_pow_comp_mul_iff f m hbk).mpr hf
      exact (Asymptotics.isBigO_const_mul_self (a k) _ _).trans_isLittleO hcomp
  have hfun : realDiffOp s a b f = ∑ k ∈ s, fun h : ℝ ↦ a k * f (b k * h) :=
    funext fun h ↦ by simp only [realDiffOp_apply, Finset.sum_apply]
  rw [hfun]
  exact Asymptotics.IsLittleO.sum hterm

/-- `realDiffOp` preserves `=o[𝓝[≠] 0] (· ^ m)` whenever `f 0 = 0`. -/
theorem realDiffOp_isLittleO_of_apply_zero {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ)
    {f : ℝ → ℝ} {m : ℕ} (hf : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m) (hf0 : f 0 = 0) :
    realDiffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m :=
  realDiffOp_isLittleO s a b hf fun _ _ _ ↦ by simp [hf0]

/-- Relation between `riemannDiff b f 0 h` and `realDiffOp Finset.univ (riemannWeights b)`. -/
theorem riemannDiff_zero_eq_realDiffOp {n : ℕ} (b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (h : ℝ) :
    riemannDiff b f 0 h = realDiffOp Finset.univ (riemannWeights b) b f h := by
  simp only [riemannDiff_apply, realDiffOp_apply, zero_add]

/-- Relation between `riemannDiff b f c h` and `realDiffOp` of the translate `t ↦ f (c + t)`. -/
theorem riemannDiff_eq_realDiffOp_translate {n : ℕ} (b : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) (c h : ℝ) :
    riemannDiff b f c h = realDiffOp Finset.univ (riemannWeights b) b (fun t ↦ f (c + t)) h := by
  simp only [riemannDiff_apply, realDiffOp_apply]

/-- A complex difference operator `diffOp s a b` is of order `n` if it annihilates all monomials
`x ^ j` for `j < n` and acts as a nonzero scalar multiple `c * h ^ n` on `x ^ n`. -/
@[nolint defsWithUnderscore]
def IsDifferenceOfOrder {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ) (n : ℕ) : Prop :=
  (∀ j < n, ∀ h : ℝ, diffOp s a b (fun x : ℝ ↦ (x : ℂ) ^ j) h = 0) ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ h : ℝ, diffOp s a b (fun x : ℝ ↦ (x : ℂ) ^ n) h = c * (h : ℂ) ^ n

theorem isDifferenceOfOrder_def {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ) (n : ℕ) :
    IsDifferenceOfOrder s a b n =
      ((∀ j < n, ∀ h : ℝ, diffOp s a b (fun x : ℝ ↦ (x : ℂ) ^ j) h = 0) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∀ h : ℝ, diffOp s a b (fun x : ℝ ↦ (x : ℂ) ^ n) h = c * (h : ℂ) ^ n) :=
  by rfl

@[simp, grind =]
theorem isDifferenceOfOrder_iff {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ) (n : ℕ) :
    IsDifferenceOfOrder s a b n ↔
      (∀ j < n, ∀ h : ℝ, diffOp s a b (fun x : ℝ ↦ (x : ℂ) ^ j) h = 0) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∀ h : ℝ, diffOp s a b (fun x : ℝ ↦ (x : ℂ) ^ n) h = c * (h : ℂ) ^ n :=
  by rfl

/-- Moment-sum characterization of `IsDifferenceOfOrder`. -/
theorem isDifferenceOfOrder_iff_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ) (n : ℕ) :
    IsDifferenceOfOrder s a b n ↔
      (∀ j < n, ∑ k ∈ s, a k * (b k : ℂ) ^ j = 0) ∧
        ∑ k ∈ s, a k * (b k : ℂ) ^ n ≠ 0 := by
  have hev : ∀ (j : ℕ) (h : ℝ),
      diffOp s a b (fun x : ℝ ↦ (x : ℂ) ^ j) h = (∑ k ∈ s, a k * (b k : ℂ) ^ j) * (h : ℂ) ^ j :=
    fun j h ↦ by
      simp only [diffOp_apply, Complex.ofReal_mul, mul_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [isDifferenceOfOrder_iff]
  constructor
  · rintro ⟨h0, c, hc0, hcn⟩
    refine ⟨fun j hj ↦ ?_, fun hsum ↦ ?_⟩
    · simpa [hev j 1] using h0 j hj 1
    · have h1 := hcn 1
      rw [hev n 1, hsum] at h1
      simp only [Complex.ofReal_one, one_pow, mul_one] at h1
      exact hc0 h1.symm
  · rintro ⟨h0, hn⟩
    refine ⟨fun j hj h ↦ ?_, ∑ k ∈ s, a k * (b k : ℂ) ^ n, hn, fun h ↦ hev n h⟩
    rw [hev j h, h0 j hj, zero_mul]

/-- A real difference operator `realDiffOp s a b` is of order `n` if it annihilates all
monomials `x ^ j` for `j < n` and acts as a nonzero multiple `c * h ^ n` on `x ^ n`. -/
@[nolint defsWithUnderscore]
def IsRealDifferenceOfOrder {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ) (n : ℕ) : Prop :=
  (∀ j < n, ∀ h : ℝ, realDiffOp s a b (fun x : ℝ ↦ x ^ j) h = 0) ∧
    ∃ c : ℝ, c ≠ 0 ∧ ∀ h : ℝ, realDiffOp s a b (fun x : ℝ ↦ x ^ n) h = c * h ^ n

theorem isRealDifferenceOfOrder_def {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ) (n : ℕ) :
    IsRealDifferenceOfOrder s a b n =
      ((∀ j < n, ∀ h : ℝ, realDiffOp s a b (fun x : ℝ ↦ x ^ j) h = 0) ∧
        ∃ c : ℝ, c ≠ 0 ∧ ∀ h : ℝ, realDiffOp s a b (fun x : ℝ ↦ x ^ n) h = c * h ^ n) := by rfl

@[simp, grind =]
theorem isRealDifferenceOfOrder_iff {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ) (n : ℕ) :
    IsRealDifferenceOfOrder s a b n ↔
      (∀ j < n, ∀ h : ℝ, realDiffOp s a b (fun x : ℝ ↦ x ^ j) h = 0) ∧
        ∃ c : ℝ, c ≠ 0 ∧ ∀ h : ℝ, realDiffOp s a b (fun x : ℝ ↦ x ^ n) h = c * h ^ n := by rfl

/-- Moment-sum characterization of `IsRealDifferenceOfOrder`. -/
theorem isRealDifferenceOfOrder_iff_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ)
    (n : ℕ) :
    IsRealDifferenceOfOrder s a b n ↔
      (∀ j < n, ∑ k ∈ s, a k * b k ^ j = 0) ∧ ∑ k ∈ s, a k * b k ^ n ≠ 0 := by
  have hev : ∀ (j : ℕ) (h : ℝ),
      realDiffOp s a b (fun x : ℝ ↦ x ^ j) h = (∑ k ∈ s, a k * b k ^ j) * h ^ j :=
    fun j h ↦ by
      simp only [realDiffOp_apply, mul_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [isRealDifferenceOfOrder_iff]
  constructor
  · rintro ⟨h0, c, hc0, hcn⟩
    refine ⟨fun j hj ↦ ?_, fun hsum ↦ ?_⟩
    · simpa [hev j 1] using h0 j hj 1
    · have h1 := hcn 1
      rw [hev n 1, hsum] at h1
      simp only [one_pow, mul_one] at h1
      exact hc0 h1.symm
  · rintro ⟨h0, hn⟩
    refine ⟨fun j hj h ↦ ?_, ∑ k ∈ s, a k * b k ^ n, hn, fun h ↦ hev n h⟩
    rw [hev j h, h0 j hj, zero_mul]

/-- Bridge between real and complex difference-order conditions for real coefficients. -/
theorem isRealDifferenceOfOrder_iff_complex {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ)
    (n : ℕ) :
    IsRealDifferenceOfOrder s a b n ↔
      IsDifferenceOfOrder s (fun k ↦ (a k : ℂ)) b n := by
  rw [isRealDifferenceOfOrder_iff_sum, isDifferenceOfOrder_iff_sum]
  have hcast : ∀ j : ℕ,
      (∑ k ∈ s, (a k : ℂ) * (b k : ℂ) ^ j) = ((∑ k ∈ s, a k * b k ^ j : ℝ) : ℂ) := fun j ↦ by
    push_cast
    rfl
  simp_rw [hcast, ne_eq, Complex.ofReal_eq_zero]

/-- The Marcinkiewicz-Zygmund (MZ) property of order `n` for complex-valued functions:
`f = o(h ^ (n - 1))` and `Df = o(h ^ n)` imply `f = o(h ^ n)` along `𝓝[≠] 0`. -/
@[nolint defsWithUnderscore]
def HasMZProperty {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ) (n : ℕ) : Prop :=
  ∀ f : ℝ → ℂ,
    (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) →
      (diffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) →
        (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n)

theorem hasMZProperty_def {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ) (n : ℕ) :
    HasMZProperty s a b n =
      (∀ f : ℝ → ℂ,
        (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) →
          (diffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) →
            (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n)) := by rfl

@[simp, grind =]
theorem hasMZProperty_iff {ι : Type*} (s : Finset ι) (a : ι → ℂ) (b : ι → ℝ) (n : ℕ) :
    HasMZProperty s a b n ↔
      ∀ f : ℝ → ℂ,
        (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) →
          (diffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) →
            (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) := by rfl

/-- The Marcinkiewicz-Zygmund (MZ) property of order `n` for real-valued functions. -/
@[nolint defsWithUnderscore]
def HasRealMZProperty {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ) (n : ℕ) : Prop :=
  ∀ f : ℝ → ℝ,
    (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) →
      (realDiffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) →
        (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n)

theorem hasRealMZProperty_def {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ) (n : ℕ) :
    HasRealMZProperty s a b n =
      (∀ f : ℝ → ℝ,
        (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) →
          (realDiffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) →
            (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n)) := by rfl

@[simp, grind =]
theorem hasRealMZProperty_iff {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ℝ) (n : ℕ) :
    HasRealMZProperty s a b n ↔
      ∀ f : ℝ → ℝ,
        (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) →
          (realDiffOp s a b f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) →
            (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) := by rfl

/-- Complex MZ property for real coefficients implies real MZ property. -/
theorem HasMZProperty.hasRealMZProperty {ι : Type*} {s : Finset ι} {a : ι → ℝ} {b : ι → ℝ} {n : ℕ}
    (h : HasMZProperty s (fun k ↦ (a k : ℂ)) b n) :
    HasRealMZProperty s a b n := by
  rw [hasRealMZProperty_iff]
  intro f hf hDf
  let g : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hg : g =o[𝓝[≠] 0] fun x : ℝ ↦ x ^ (n - 1) := by
    rw [isLittleO_nhdsWithin_ne_complex_iff]
    exact ⟨by simpa [g] using hf, by simp [g]⟩
  have hDg : diffOp s (fun k ↦ (a k : ℂ)) b g =o[𝓝[≠] 0] fun x : ℝ ↦ x ^ n := by
    have hD_eq : diffOp s (fun k ↦ (a k : ℂ)) b g = fun x ↦ (realDiffOp s a b f x : ℂ) := by
      ext x
      simp only [diffOp_apply, realDiffOp_apply, g]
      push_cast
      rfl
    rw [hD_eq, isLittleO_nhdsWithin_ne_complex_iff]
    refine ⟨?_, by simp⟩
    simpa only [Complex.ofReal_re] using hDf
  have hres := (isLittleO_nhdsWithin_ne_complex_iff g n).mp (h g hg hDg)
  simpa [g] using hres.1

end GeneralDifference

/-! ### 5. Critical Annulus and Geometric-Node Operators -/

section GeometricOperators

/-- The critical modulus annulus `𝒜_q` for order `n`:
`{z ∈ ℂ | |q| ^ (n - 1) < ‖z‖ ≤ |q| ^ n}` when `|q| > 1`, and
`{z ∈ ℂ | |q| ^ n ≤ ‖z‖ < |q| ^ (n - 1)}` when `|q| < 1`. -/
@[nolint defsWithUnderscore]
noncomputable def criticalAnnulus (q : ℝ) (n : ℕ) : Set ℂ :=
  if 1 < |q| then {z : ℂ | |q| ^ (n - 1) < ‖z‖ ∧ ‖z‖ ≤ |q| ^ n}
  else if |q| < 1 then {z : ℂ | |q| ^ n ≤ ‖z‖ ∧ ‖z‖ < |q| ^ (n - 1)}
  else ∅

theorem criticalAnnulus_def (q : ℝ) (n : ℕ) :
    criticalAnnulus q n =
      if 1 < |q| then {z : ℂ | |q| ^ (n - 1) < ‖z‖ ∧ ‖z‖ ≤ |q| ^ n}
      else if |q| < 1 then {z : ℂ | |q| ^ n ≤ ‖z‖ ∧ ‖z‖ < |q| ^ (n - 1)}
      else ∅ := by rfl

/-- Membership in `criticalAnnulus q n` when `|q| > 1`. -/
theorem mem_criticalAnnulus_of_one_lt_abs {q : ℝ} (hq : 1 < |q|) (n : ℕ) (z : ℂ) :
    z ∈ criticalAnnulus q n ↔ |q| ^ (n - 1) < ‖z‖ ∧ ‖z‖ ≤ |q| ^ n := by
  rw [criticalAnnulus_def, ite_eq_left_iff.mpr fun h ↦ absurd hq h]
  rfl

/-- Membership in `criticalAnnulus q n` when `|q| < 1`. -/
theorem mem_criticalAnnulus_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (n : ℕ) (z : ℂ) :
    z ∈ criticalAnnulus q n ↔ |q| ^ n ≤ ‖z‖ ∧ ‖z‖ < |q| ^ (n - 1) := by
  rw [criticalAnnulus_def]
  split_ifs with h1
  · exact absurd (hq.trans h1) (lt_irrefl _)
  · rfl

/-- Whenever `q ≠ 0`, `|q| ≠ 1`, and `1 ≤ n`, `criticalAnnulus q n` is nonempty
(witnessed by `((|q| ^ n : ℝ) : ℂ)`). -/
theorem criticalAnnulus_nonempty {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    (criticalAnnulus q n).Nonempty := by
  refine ⟨((|q| ^ n : ℝ) : ℂ), ?_⟩
  have hqpos : 0 < |q| := abs_pos.mpr hq0
  have hnorm : ‖((|q| ^ n : ℝ) : ℂ)‖ = |q| ^ n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hqpos.le n)]
  have hlt_n : n - 1 < n := Nat.sub_lt hn zero_lt_one
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · rw [mem_criticalAnnulus_of_abs_lt_one hlt, hnorm]
    exact ⟨le_rfl, pow_lt_pow_right_of_lt_one₀ hqpos hlt hlt_n⟩
  · rw [mem_criticalAnnulus_of_one_lt_abs hgt, hnorm]
    exact ⟨pow_lt_pow_right₀ hgt hlt_n, le_rfl⟩

/-- Inversion invariance between `|q| < 1` and `|q⁻¹| > 1` for `criticalAnnulus`. -/
theorem mem_criticalAnnulus_inv_iff {q : ℝ} (hq0 : q ≠ 0) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ ∈ criticalAnnulus q⁻¹ n ↔ z ∈ criticalAnnulus q n := by
  have hqpos : 0 < |q| := abs_pos.mpr hq0
  have hn0 : 0 < |q| ^ n := pow_pos hqpos n
  have hn1 : 0 < |q| ^ (n - 1) := pow_pos hqpos (n - 1)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hqinv : |q⁻¹| = |q|⁻¹ := abs_inv q
  rcases lt_trichotomy |q| 1 with hlt | heq | hgt
  · have hinv_gt : 1 < |q⁻¹| := by rw [hqinv]; exact one_lt_inv₀ hqpos |>.mpr hlt
    rw [mem_criticalAnnulus_of_one_lt_abs hinv_gt, mem_criticalAnnulus_of_abs_lt_one hlt]
    rw [norm_inv, hqinv, inv_pow, inv_pow, inv_lt_inv₀ hn1 hzn, inv_le_inv₀ hzn hn0]
    exact and_comm
  · have hinv_eq : |q⁻¹| = 1 := by rw [hqinv, heq, inv_one]
    simp [criticalAnnulus_def, heq, hinv_eq]
  · have hinv_lt : |q⁻¹| < 1 := by rw [hqinv]; exact inv_lt_one_of_one_lt₀ hgt
    rw [mem_criticalAnnulus_of_abs_lt_one hinv_lt, mem_criticalAnnulus_of_one_lt_abs hgt]
    rw [norm_inv, hqinv, inv_pow, inv_pow, inv_le_inv₀ hn0 hzn, inv_lt_inv₀ hzn hn1]
    exact and_comm

/-- Finite index set `{none} ∪ {some k | k ≤ p.natDegree}` for `geoDiffOp`. -/
@[nolint defsWithUnderscore]
def geoFinset (p : ℂ[X]) : Finset (Option ℕ) :=
  insert none ((Finset.range (p.natDegree + 1)).image some)

/-- Node map `none ↦ 0`, `some k ↦ q ^ k` for `geoDiffOp`. -/
@[nolint defsWithUnderscore]
def geoNodes (q : ℝ) : Option ℕ → ℝ
  | none => 0
  | some k => q ^ k

/-- Coefficient map `none ↦ -p.eval 1`, `some k ↦ p.coeff k` for `geoDiffOp`. -/
@[nolint defsWithUnderscore]
def geoCoeffs (p : ℂ[X]) : Option ℕ → ℂ
  | none => -p.eval 1
  | some k => p.coeff k

/-- Geometric-node difference operator with `0` node weight `-p(1)`:
`Df(h) = -p(1) f(0) + ∑ k ≤ deg p, p_k f(q ^ k * h)`. -/
@[nolint defsWithUnderscore]
def geoDiffOp (p : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) : ℂ :=
  (-p.eval 1) * f 0 + ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * f (q ^ k * h)

theorem geoDiffOp_def (p : ℂ[X]) (q : ℝ) :
    geoDiffOp p q = fun f h ↦
      (-p.eval 1) * f 0 + ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * f (q ^ k * h) :=
  by rfl

@[simp, grind =]
theorem geoDiffOp_apply (p : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    geoDiffOp p q f h =
      (-p.eval 1) * f 0 + ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * f (q ^ k * h) :=
  by rfl

/-- Geometric-node difference operator `geoDiffOpNoZero` without the `f(0)` term:
`Rf(h) = ∑ k ≤ deg p, p_k f(q ^ k * h)`. -/
@[nolint defsWithUnderscore]
def geoDiffOpNoZero (p : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * f (q ^ k * h)

theorem geoDiffOpNoZero_def (p : ℂ[X]) (q : ℝ) :
    geoDiffOpNoZero p q = fun f h ↦
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * f (q ^ k * h) := by rfl

@[simp, grind =]
theorem geoDiffOpNoZero_apply (p : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    geoDiffOpNoZero p q f h =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * f (q ^ k * h) := by rfl

/-- Real-coefficient geometric-node difference operator. -/
@[nolint defsWithUnderscore]
def geoDiffOpReal (p : ℝ[X]) (q : ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  (-p.eval 1) * f 0 + ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * f (q ^ k * h)

theorem geoDiffOpReal_def (p : ℝ[X]) (q : ℝ) :
    geoDiffOpReal p q = fun f h ↦
      (-p.eval 1) * f 0 + ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * f (q ^ k * h) :=
  by rfl

@[simp, grind =]
theorem geoDiffOpReal_apply (p : ℝ[X]) (q : ℝ) (f : ℝ → ℝ) (h : ℝ) :
    geoDiffOpReal p q f h =
      (-p.eval 1) * f 0 + ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * f (q ^ k * h) :=
  by rfl

/-- Expressing `geoDiffOp p q` as `diffOp` on `(geoFinset p, geoCoeffs p, geoNodes q)`. -/
theorem geoDiffOp_eq_diffOp (p : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    geoDiffOp p q f h = diffOp (geoFinset p) (geoCoeffs p) (geoNodes q) f h := by
  simp only [diffOp_apply, geoFinset, geoDiffOp_apply]
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_image (by intro x _ y _ hxy; exact Option.some_injective _ hxy)]
  simp [geoCoeffs, geoNodes]

/-- Expressing `geoDiffOpReal p q` as `realDiffOp` on `(geoFinset (p.map ...), ...)`. -/
theorem geoDiffOpReal_eq_realDiffOp (p : ℝ[X]) (q : ℝ) (f : ℝ → ℝ) (h : ℝ) :
    geoDiffOpReal p q f h =
      realDiffOp (geoFinset (p.map (Complex.ofRealHom)))
        (fun x ↦ match x with | none => -p.eval 1 | some k => p.coeff k) (geoNodes q) f h := by
  simp only [realDiffOp_apply, geoFinset, geoDiffOpReal_apply]
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_image (by intro x _ y _ hxy; exact Option.some_injective _ hxy)]
  have hdeg : (p.map Complex.ofRealHom).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
  simp [hdeg, geoNodes]

/-- Even symbol polynomial `r⁺(x) = pPos + pNeg`. -/
@[nolint defsWithUnderscore]
noncomputable def symmPlusPoly (pPos pNeg : ℂ[X]) : ℂ[X] := pPos + pNeg

theorem symmPlusPoly_def (pPos pNeg : ℂ[X]) :
    symmPlusPoly pPos pNeg = pPos + pNeg := by rfl

@[simp, grind =]
theorem symmPlusPoly_apply (pPos pNeg : ℂ[X]) (x : ℂ) :
    (symmPlusPoly pPos pNeg).eval x = pPos.eval x + pNeg.eval x := by
  rw [symmPlusPoly, Polynomial.eval_add]

/-- Odd symbol polynomial `r⁻(x) = pPos - pNeg`. -/
@[nolint defsWithUnderscore]
noncomputable def symmMinusPoly (pPos pNeg : ℂ[X]) : ℂ[X] := pPos - pNeg

theorem symmMinusPoly_def (pPos pNeg : ℂ[X]) :
    symmMinusPoly pPos pNeg = pPos - pNeg := by rfl

@[simp, grind =]
theorem symmMinusPoly_apply (pPos pNeg : ℂ[X]) (x : ℂ) :
    (symmMinusPoly pPos pNeg).eval x = pPos.eval x - pNeg.eval x := by
  rw [symmMinusPoly, Polynomial.eval_sub]

/-- Real-coefficient even symbol polynomial `r⁺(x) = pPos + pNeg`. -/
@[nolint defsWithUnderscore]
noncomputable def symmPlusPolyReal (pPos pNeg : ℝ[X]) : ℝ[X] := pPos + pNeg

theorem symmPlusPolyReal_def (pPos pNeg : ℝ[X]) :
    symmPlusPolyReal pPos pNeg = pPos + pNeg := by rfl

@[simp, grind =]
theorem symmPlusPolyReal_apply (pPos pNeg : ℝ[X]) (x : ℝ) :
    (symmPlusPolyReal pPos pNeg).eval x = pPos.eval x + pNeg.eval x := by
  rw [symmPlusPolyReal, Polynomial.eval_add]

/-- Real-coefficient odd symbol polynomial `r⁻(x) = pPos - pNeg`. -/
@[nolint defsWithUnderscore]
noncomputable def symmMinusPolyReal (pPos pNeg : ℝ[X]) : ℝ[X] := pPos - pNeg

theorem symmMinusPolyReal_def (pPos pNeg : ℝ[X]) :
    symmMinusPolyReal pPos pNeg = pPos - pNeg := by rfl

@[simp, grind =]
theorem symmMinusPolyReal_apply (pPos pNeg : ℝ[X]) (x : ℝ) :
    (symmMinusPolyReal pPos pNeg).eval x = pPos.eval x - pNeg.eval x := by
  rw [symmMinusPolyReal, Polynomial.eval_sub]

/-- Finite index set `{none} ∪ {some (k, sgn) | k ≤ max deg pPos deg pNeg}` for `symmGeoDiffOp`. -/
@[nolint defsWithUnderscore]
def symmGeoFinset (pPos pNeg : ℂ[X]) : Finset (Option (ℕ × Bool)) :=
  insert none
    ((Finset.range (max pPos.natDegree pNeg.natDegree + 1) ×ˢ Finset.univ).image some)

/-- Node map for `symmGeoDiffOp`: `0`, `q ^ k`, and `-(q ^ k)`. -/
@[nolint defsWithUnderscore]
def symmGeoNodes (q : ℝ) : Option (ℕ × Bool) → ℝ
  | none => 0
  | some (k, true) => q ^ k
  | some (k, false) => -(q ^ k)

/-- Coefficient map for `symmGeoDiffOp`. -/
@[nolint defsWithUnderscore]
def symmGeoCoeffs (pPos pNeg : ℂ[X]) : Option (ℕ × Bool) → ℂ
  | none => -(pPos.eval 1 + pNeg.eval 1)
  | some (k, true) => pPos.coeff k
  | some (k, false) => pNeg.coeff k

/-- Symmetric geometric-node difference operator:
`Df(h) = -(pPos(1) + pNeg(1)) f(0) + ∑ k, (pPos_k f(q^k h) + pNeg_k f(-q^k h))`. -/
@[nolint defsWithUnderscore]
def symmGeoDiffOp (pPos pNeg : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) : ℂ :=
  (-(pPos.eval 1 + pNeg.eval 1)) * f 0 +
    ∑ k ∈ Finset.range (max pPos.natDegree pNeg.natDegree + 1),
      (pPos.coeff k * f (q ^ k * h) + pNeg.coeff k * f (-(q ^ k) * h))

theorem symmGeoDiffOp_def (pPos pNeg : ℂ[X]) (q : ℝ) :
    symmGeoDiffOp pPos pNeg q = fun f h ↦
      (-(pPos.eval 1 + pNeg.eval 1)) * f 0 +
        ∑ k ∈ Finset.range (max pPos.natDegree pNeg.natDegree + 1),
          (pPos.coeff k * f (q ^ k * h) + pNeg.coeff k * f (-(q ^ k) * h)) := by rfl

@[simp, grind =]
theorem symmGeoDiffOp_apply (pPos pNeg : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    symmGeoDiffOp pPos pNeg q f h =
      (-(pPos.eval 1 + pNeg.eval 1)) * f 0 +
        ∑ k ∈ Finset.range (max pPos.natDegree pNeg.natDegree + 1),
          (pPos.coeff k * f (q ^ k * h) + pNeg.coeff k * f (-(q ^ k) * h)) := by rfl

/-- Real-coefficient symmetric geometric-node difference operator. -/
@[nolint defsWithUnderscore]
def symmGeoDiffOpReal (pPos pNeg : ℝ[X]) (q : ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  (-(pPos.eval 1 + pNeg.eval 1)) * f 0 +
    ∑ k ∈ Finset.range (max pPos.natDegree pNeg.natDegree + 1),
      (pPos.coeff k * f (q ^ k * h) + pNeg.coeff k * f (-(q ^ k) * h))

theorem symmGeoDiffOpReal_def (pPos pNeg : ℝ[X]) (q : ℝ) :
    symmGeoDiffOpReal pPos pNeg q = fun f h ↦
      (-(pPos.eval 1 + pNeg.eval 1)) * f 0 +
        ∑ k ∈ Finset.range (max pPos.natDegree pNeg.natDegree + 1),
          (pPos.coeff k * f (q ^ k * h) + pNeg.coeff k * f (-(q ^ k) * h)) := by rfl

@[simp, grind =]
theorem symmGeoDiffOpReal_apply (pPos pNeg : ℝ[X]) (q : ℝ) (f : ℝ → ℝ) (h : ℝ) :
    symmGeoDiffOpReal pPos pNeg q f h =
      (-(pPos.eval 1 + pNeg.eval 1)) * f 0 +
        ∑ k ∈ Finset.range (max pPos.natDegree pNeg.natDegree + 1),
          (pPos.coeff k * f (q ^ k * h) + pNeg.coeff k * f (-(q ^ k) * h)) := by rfl

/-- Expressing `symmGeoDiffOp` as `diffOp`. -/
theorem symmGeoDiffOp_eq_diffOp (pPos pNeg : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    symmGeoDiffOp pPos pNeg q f h =
      diffOp (symmGeoFinset pPos pNeg) (symmGeoCoeffs pPos pNeg) (symmGeoNodes q) f h := by
  simp only [diffOp_apply, symmGeoFinset, symmGeoDiffOp_apply]
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_image (by intro x _ y _ hxy; exact Option.some_injective _ hxy)]
  rw [Finset.sum_product]
  simp [symmGeoCoeffs, symmGeoNodes]

/-- Expressing `symmGeoDiffOpReal` as `realDiffOp`. -/
theorem symmGeoDiffOpReal_eq_realDiffOp (pPos pNeg : ℝ[X]) (q : ℝ) (f : ℝ → ℝ) (h : ℝ) :
    symmGeoDiffOpReal pPos pNeg q f h =
      realDiffOp (symmGeoFinset (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom))
        (fun x ↦ match x with
          | none => -(pPos.eval 1 + pNeg.eval 1)
          | some (k, true) => pPos.coeff k
          | some (k, false) => pNeg.coeff k)
        (symmGeoNodes q) f h := by
  simp only [realDiffOp_apply, symmGeoFinset, symmGeoDiffOpReal_apply]
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_image (by intro x _ y _ hxy; exact Option.some_injective _ hxy)]
  rw [Finset.sum_product]
  have hd1 : (pPos.map Complex.ofRealHom).natDegree = pPos.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
  have hd2 : (pNeg.map Complex.ofRealHom).natDegree = pNeg.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
  simp [hd1, hd2, symmGeoNodes]

end GeometricOperators

end Papers.arxiv_2507_11463
