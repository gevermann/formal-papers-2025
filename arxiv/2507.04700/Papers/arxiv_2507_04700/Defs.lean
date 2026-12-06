module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Joint numerical radius of
   Tuples: Extreme points, subdifferential set and Gateaux derivative", arXiv:2507.04700,
   https://arxiv.org/abs/2507.04700v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BohnenblustKarlin
public import PaperLib.Analysis.Normed.SingerExtreme
public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Definitions and Core Norm Structure for Joint Numerical Radius of Operator Tuples

Foundational definitions, canonical normed-space structure, rank-one tuple functionals, supporting
functional sets, numerical-radius attaining sets, and Gâteaux directional derivatives for
Arpita Mal, *Joint numerical radius of Tuples: Extreme points, subdifferential set and Gateaux
derivative* (`arXiv:2507.04700`, Section 1).

## Main declarations

* `Papers.arxiv_2507_04700.piSet`: the unit-duality pairing set
  `Π = {(x, x*) ∈ X × X* | ‖x‖ = 1 ∧ ‖x*‖ = 1 ∧ x* x = 1}` and its equivalence with
  `TauCeti.dualitySet`.
* `Papers.arxiv_2507_04700.unitBallExt`, `Papers.arxiv_2507_04700.dualUnitBallExt`,
  `Papers.arxiv_2507_04700.unitBallExposed`: extreme and exposed points of the closed unit ball
  via `Set.extremePoints` and `Set.exposedPoints`.
* `Papers.arxiv_2507_04700.lpNorm`: the finite `ℓ^p` coordinate norm `(∑ i, ‖x i‖ ^ p) ^ (1 / p)`
  and its bridge to `PiLp`.
* `Papers.arxiv_2507_04700.jointNumericalRadius`: the joint numerical radius `w_p(T)` of a
  `d`-tuple `T : Fin d → (X →L[𝕜] X)` for `1 < p < ∞`.
* `Papers.arxiv_2507_04700.JointNumRadTuple`: the canonical normed `𝕜`-vector space
  `Z = (L(X)^d, w_p(·))` when `X` has a faithful spatial numerical radius
  (`NormedSpace.IsNumericalRadiusNorm 𝕜 X`).
* `Papers.arxiv_2507_04700.rankOneTupleFunctional`: the elementary rank-one tuple functional
  `(α_1 x* ⊗ x, ..., α_d x* ⊗ x) ∈ Z*`.
* `Papers.arxiv_2507_04700.supportingSet`, `Papers.arxiv_2507_04700.attainingSet`: the
  subdifferential set `J_{w_p}(T)` and the numerical-radius attaining set `M_{w_p(T)}`.
* `Papers.arxiv_2507_04700.rightGateaux`, `Papers.arxiv_2507_04700.leftGateaux`,
  `Papers.arxiv_2507_04700.IsGateauxDiffAt`, `Papers.arxiv_2507_04700.gateauxDeriv`: one-sided
  and two-sided Gâteaux directional derivatives of `w_p(·)` on `Z`, linked to
  `NormedSpace.normTangentPos` and `NormedSpace.normTangentNeg`.

## Source correspondence

Read against `subdiff.tex` (Section 1, lines 69–96, Section 2,
line 190, and Section 3, lines 302–304):
* Lines 71–80: `rightGateaux`, `leftGateaux`, `IsGateauxDiffAt`, `gateauxDeriv`.
* Lines 82–92: `piSet`, `jointNumericalRadius`, `JointNumRadTuple`, `supportingSet`.
* Lines 107–108: `rankOneTupleFunctional`.
* Line 190: `unitBallExposed`.
* Lines 303–304: `attainingSet`.

## Formalization Notes

None in this module; see `Papers/arxiv_2507_04700/README.md` (`## Formalization Notes`) for
discrepancies in Section 3.
-/

namespace Papers.arxiv_2507_04700

public section

open Filter Set Topology
open scoped NNReal

/-! ### Scalar Helpers, Conjugate Exponents, and Finite `ℓ^p` Norms -/

section ConjugateAndLp

/-- A scalar `z` in an `RCLike` field with `‖z‖ ≤ 1` and `Re z = 1` equals `1`. -/
theorem unit_of_norm_le_one_of_re_eq_one {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hzn : ‖z‖ ≤ 1) (hzr : RCLike.re z = 1) : z = 1 := by
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [RCLike.norm_sq_eq_def, hzr] at hsq
  have him : RCLike.im z = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
  apply RCLike.ext <;> simp [hzr, him]

/-- Extreme-point convex combination identity on the closed unit disk in an `RCLike` field. -/
theorem eq_one_of_rclike_convex_comb {𝕜 : Type*} [RCLike 𝕜] {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {z₁ z₂ : 𝕜} (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1)
    (hcomb : ((1 - t : ℝ) : 𝕜) * z₁ + (t : 𝕜) * z₂ = 1) : z₁ = 1 ∧ z₂ = 1 := by
  have hre : (1 - t) * RCLike.re z₁ + t * RCLike.re z₂ = 1 := by
    have := congrArg RCLike.re hcomb
    simpa using this
  have hre₁ : RCLike.re z₁ ≤ 1 := (RCLike.re_le_norm z₁).trans hz₁
  have hre₂ : RCLike.re z₂ ≤ 1 := (RCLike.re_le_norm z₂).trans hz₂
  have h0 : (1 - t) * (1 - RCLike.re z₁) + t * (1 - RCLike.re z₂) = 0 := by linarith
  have h1 : 0 ≤ (1 - t) * (1 - RCLike.re z₁) :=
    mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hre₁)
  have h2 : 0 ≤ t * (1 - RCLike.re z₂) := mul_nonneg ht.1.le (sub_nonneg.mpr hre₂)
  have h1z : RCLike.re z₁ = 1 := by
    have : 1 - RCLike.re z₁ = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr ht.2.ne')
    linarith
  have h2z : RCLike.re z₂ = 1 := by
    have : 1 - RCLike.re z₂ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ht.1.ne'
    linarith
  exact ⟨unit_of_norm_le_one_of_re_eq_one hz₁ h1z, unit_of_norm_le_one_of_re_eq_one hz₂ h2z⟩

/-- For `1 < p`, `1 < Real.conjExponent p`. -/
theorem one_lt_conjExponent {p : ℝ} (hp : 1 < p) : 1 < Real.conjExponent p :=
  (Real.HolderConjugate.conjExponent hp).symm.lt

/-- For `1 < p`, `Real.conjExponent (Real.conjExponent p) = p`. -/
@[simp]
theorem conjExponent_conjExponent {p : ℝ} (hp : 1 < p) :
    Real.conjExponent (Real.conjExponent p) = p :=
  (Real.HolderConjugate.conjExponent hp).symm.conjExponent_eq

/-- The finite `ℓ^p` norm `(∑ i : Fin d, ‖x i‖ ^ p) ^ (1 / p)` on `Fin d → 𝕜`. -/
@[nolint defsWithUnderscore]
noncomputable def lpNorm {𝕜 : Type*} [Norm 𝕜] {d : ℕ} (p : ℝ) (x : Fin d → 𝕜) : ℝ :=
  (∑ i : Fin d, ‖x i‖ ^ p) ^ (1 / p)

theorem lpNorm_def {𝕜 : Type*} [Norm 𝕜] {d : ℕ} (p : ℝ) (x : Fin d → 𝕜) :
    lpNorm p x = (∑ i : Fin d, ‖x i‖ ^ p) ^ (1 / p) := by
  unfold lpNorm; rfl

/-- `lpNorm p x` is always nonnegative. -/
theorem lpNorm_nonneg {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {d : ℕ} (p : ℝ) (x : Fin d → 𝕜) :
    0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p) _

/-- `lpNorm p 0 = 0` for `0 < p`. -/
@[simp]
theorem lpNorm_zero {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {d : ℕ} {p : ℝ} (hp : 0 < p) :
    lpNorm p (0 : Fin d → 𝕜) = 0 := by
  simp only [lpNorm_def, Pi.zero_apply, norm_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, one_div, Real.zero_rpow hp.ne', mul_zero]
  exact Real.zero_rpow (inv_ne_zero hp.ne')

/-- Raising `lpNorm p x` to the `p`-th power recovers `∑ i, ‖x i‖ ^ p` when `0 < p`. -/
theorem lpNorm_rpow {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {d : ℕ} {p : ℝ} (hp : 0 < p)
    (x : Fin d → 𝕜) :
    lpNorm p x ^ p = ∑ i : Fin d, ‖x i‖ ^ p := by
  rw [lpNorm_def,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Positive homogeneity `lpNorm p (c • x) = ‖c‖ * lpNorm p x` for `0 < p`. -/
theorem lpNorm_smul {𝕜 : Type*} [NormedField 𝕜] {d : ℕ} {p : ℝ} (hp : 0 < p)
    (c : 𝕜) (x : Fin d → 𝕜) :
    lpNorm p (c • x) = ‖c‖ * lpNorm p x := by
  have hsum : (∑ i : Fin d, ‖(c • x) i‖ ^ p) = ‖c‖ ^ p * ∑ i : Fin d, ‖x i‖ ^ p := by
    simp_rw [Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (x _)),
      ← Finset.mul_sum]
  rw [lpNorm_def, hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one, lpNorm_def]

/-- `lpNorm p x = 0 ↔ x = 0` for `0 < p`. -/
theorem lpNorm_eq_zero_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜] {d : ℕ} {p : ℝ} (hp : 0 < p)
    {x : Fin d → 𝕜} : lpNorm p x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ lpNorm_zero hp⟩
  have hsum : ∑ i : Fin d, ‖x i‖ ^ p = 0 := by
    rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p] at hsum
  ext i
  have hi := hsum i (Finset.mem_univ i)
  rwa [Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne', norm_eq_zero] at hi

/-- Minkowski triangle inequality for `lpNorm p` when `1 ≤ p`. -/
theorem lpNorm_add_le {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (x y : Fin d → 𝕜) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have htri : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖(x + y) i‖ ≤ ‖x i‖ + ‖y i‖ :=
    fun i _ ↦ norm_add_le (x i) (y i)
  have hmono : (∑ i : Fin d, ‖(x + y) i‖ ^ p) ^ (1 / p) ≤
      (∑ i : Fin d, (‖x i‖ + ‖y i‖) ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg ((x + y) i)) p)
      (Finset.sum_le_sum fun i hi ↦
        Real.rpow_le_rpow (norm_nonneg ((x + y) i)) (htri i hi) (by linarith))
      (one_div_nonneg.mpr (by linarith))
  have hlp := Real.Lp_add_le (Finset.univ : Finset (Fin d)) (fun i ↦ ‖x i‖) (fun i ↦ ‖y i‖) hp
  simp only [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hlp
  simpa only [lpNorm_def] using hmono.trans hlp

/-- Coordinate bound `‖x i‖ ≤ lpNorm p x` for `0 < p`. -/
theorem norm_apply_le_lpNorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {d : ℕ} {p : ℝ} (hp : 0 < p)
    (x : Fin d → 𝕜) (i : Fin d) :
    ‖x i‖ ≤ lpNorm p x := by
  have hle : ‖x i‖ ^ p ≤ ∑ j : Fin d, ‖x j‖ ^ p :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg (x j)) p) (Finset.mem_univ i)
  calc ‖x i‖ = (‖x i‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg (x i)), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ lpNorm p x := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (x i)) p) hle
        (one_div_nonneg.mpr hp.le)

/-- Bridge between `lpNorm p x` and the canonical `PiLp` norm for `1 ≤ p`. -/
theorem lpNorm_eq_norm_toLp {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (x : Fin d → 𝕜) :
    lpNorm p x =
      ‖(WithLp.toLp (ENNReal.ofReal p) x : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ 𝕜))‖ := by
  have hp0 : 0 < p := by linarith
  have hne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hne_zero hne_top), ENNReal.toReal_ofReal hp0.le,
    lpNorm_def]

/-- Continuity of `lpNorm p` on `Fin d → 𝕜` for `0 < p`. -/
theorem continuous_lpNorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {d : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm (𝕜 := 𝕜) (d := d) p) := by
  unfold lpNorm
  fun_prop (disch := positivity)

/-- Compactness of the closed `ℓ^p` ball `{α : Fin d → 𝕜 | lpNorm p α ≤ 1}` over `RCLike 𝕜`
for `1 ≤ p`. -/
theorem isCompact_closedBall_lpNorm {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    IsCompact {α : Fin d → 𝕜 | lpNorm p α ≤ 1} := by
  have hclosed : IsClosed {α : Fin d → 𝕜 | lpNorm p α ≤ 1} :=
    isClosed_le (continuous_lpNorm (by linarith)) continuous_const
  have hsub : {α : Fin d → 𝕜 | lpNorm p α ≤ 1} ⊆ Metric.closedBall (0 : Fin d → 𝕜) 1 := by
    intro α hα
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact (norm_apply_le_lpNorm (by linarith) α i).trans hα
  exact (isCompact_closedBall (0 : Fin d → 𝕜) 1).of_isClosed_subset hclosed hsub

/-- Compactness of the `ℓ^p` unit sphere `{α : Fin d → 𝕜 | lpNorm p α = 1}` over `RCLike 𝕜`
for `1 ≤ p`. -/
theorem isCompact_sphere_lpNorm {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    IsCompact {α : Fin d → 𝕜 | lpNorm p α = 1} := by
  have hsub : {α : Fin d → 𝕜 | lpNorm p α = 1} ⊆ {α : Fin d → 𝕜 | lpNorm p α ≤ 1} :=
    fun α hα ↦ le_of_eq hα
  exact (isCompact_closedBall_lpNorm hp).of_isClosed_subset
    (isClosed_eq (continuous_lpNorm (by linarith)) continuous_const) hsub

/-- Dual `ℓ^p`-attaining coordinate vector `fun i ↦ star (α i) * ‖α i‖ ^ (q - 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def dualLpConjVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (p : ℝ) (α : Fin d → 𝕜) :
    Fin d → 𝕜 :=
  fun i ↦ star (α i) * ((‖α i‖ ^ (Real.conjExponent p - 2) : ℝ) : 𝕜)

/-- For `1 < p` and `lpNorm (Real.conjExponent p) α = 1`, `lpNorm p (dualLpConjVec p α) = 1`. -/
theorem lpNorm_dualLpConjVec_eq_one {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {p : ℝ} (hp : 1 < p)
    {α : Fin d → 𝕜} (hα : lpNorm (Real.conjExponent p) α = 1) :
    lpNorm p (dualLpConjVec p α) = 1 := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < Real.conjExponent p := by linarith [one_lt_conjExponent hp]
  have hconj := Real.HolderConjugate.conjExponent hp
  have hsum : ∑ i : Fin d, ‖dualLpConjVec p α i‖ ^ p = 1 := by
    have hterm : ∀ i : Fin d, ‖dualLpConjVec p α i‖ ^ p = ‖α i‖ ^ Real.conjExponent p :=
      fun i ↦ by
        rcases eq_or_ne (α i) 0 with hi | hi
        · simp [dualLpConjVec, hi, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
        · have hpos : 0 < ‖α i‖ := (norm_pos_iff (a := α i)).mpr hi
          have hnorm_β : ‖dualLpConjVec p α i‖ = ‖α i‖ ^ (Real.conjExponent p - 1) := by
            simp only [dualLpConjVec, norm_mul, norm_star, RCLike.norm_ofReal,
              abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
            calc ‖α i‖ * ‖α i‖ ^ (Real.conjExponent p - 2)
                = ‖α i‖ ^ (1 : ℝ) * ‖α i‖ ^ (Real.conjExponent p - 2) := by rw [Real.rpow_one]
              _ = ‖α i‖ ^ (1 + (Real.conjExponent p - 2)) := (Real.rpow_add hpos _ _).symm
              _ = ‖α i‖ ^ (Real.conjExponent p - 1) := by ring_nf
          rw [hnorm_β, ← Real.rpow_mul hpos.le, hconj.symm.sub_one_mul_conj]
    simp_rw [hterm]
    rw [← lpNorm_rpow hq0 α, hα, Real.one_rpow]
  rw [lpNorm_def, hsum, Real.one_rpow]

/-- Pairing identity `∑ i, α i * dualLpConjVec p α i = 1` when
`lpNorm (Real.conjExponent p) α = 1`. -/
theorem sum_mul_dualLpConjVec_eq_one {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {p : ℝ} (hp : 1 < p)
    {α : Fin d → 𝕜} (hα : lpNorm (Real.conjExponent p) α = 1) :
    ∑ i : Fin d, α i * dualLpConjVec p α i = 1 := by
  have hq0 : 0 < Real.conjExponent p := by linarith [one_lt_conjExponent hp]
  have hterm : ∀ i : Fin d,
      α i * dualLpConjVec p α i = ((‖α i‖ ^ Real.conjExponent p : ℝ) : 𝕜) := fun i ↦ by
    rcases eq_or_ne (α i) 0 with hi | hi
    · simp [dualLpConjVec, hi, Real.zero_rpow hq0.ne']
    · have hpos : 0 < ‖α i‖ := (norm_pos_iff (a := α i)).mpr hi
      calc α i * (star (α i) * ((‖α i‖ ^ (Real.conjExponent p - 2) : ℝ) : 𝕜))
          = (α i * starRingEnd 𝕜 (α i)) *
              ((‖α i‖ ^ (Real.conjExponent p - 2) : ℝ) : 𝕜) := by
                rw [RCLike.star_def]; ring
        _ = ((‖α i‖ ^ (2 : ℝ) : ℝ) : 𝕜) *
              ((‖α i‖ ^ (Real.conjExponent p - 2) : ℝ) : 𝕜) := by
                rw [RCLike.mul_conj, ← RCLike.ofReal_pow, Real.rpow_two]
        _ = ((‖α i‖ ^ (2 + (Real.conjExponent p - 2)) : ℝ) : 𝕜) := by
            rw [← RCLike.ofReal_mul, ← Real.rpow_add hpos]
        _ = ((‖α i‖ ^ Real.conjExponent p : ℝ) : 𝕜) := by ring_nf
  simp_rw [hterm, ← RCLike.ofReal_sum, ← lpNorm_rpow hq0 α, hα, Real.one_rpow,
    RCLike.ofReal_one]

end ConjugateAndLp

/-! ### Unit-Duality Set `Π` and Extreme/Exposed Point Sets -/

section UnitDuality

variable (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The set `Π = {(x, x*) ∈ X × X* | ‖x‖ = 1 ∧ ‖x*‖ = 1 ∧ x* x = 1}` of normalized dual pairs. -/
@[nolint defsWithUnderscore]
def piSet : Set (X × StrongDual 𝕜 X) :=
  {uv | ‖uv.1‖ = 1 ∧ ‖uv.2‖ = 1 ∧ uv.2 uv.1 = 1}

theorem piSet_def :
    piSet 𝕜 X = {uv | ‖uv.1‖ = 1 ∧ ‖uv.2‖ = 1 ∧ uv.2 uv.1 = 1} := by
  unfold piSet; rfl

@[simp]
theorem mem_piSet_iff {uv : X × StrongDual 𝕜 X} :
    uv ∈ piSet 𝕜 X ↔ ‖uv.1‖ = 1 ∧ ‖uv.2‖ = 1 ∧ uv.2 uv.1 = 1 := by
  rw [piSet_def]; rfl

/-- Characterization of `piSet 𝕜 X` via `TauCeti.dualitySet`. -/
theorem mem_piSet_iff_dualitySet {x : X} {xStar : StrongDual 𝕜 X} :
    (x, xStar) ∈ piSet 𝕜 X ↔ ‖x‖ = 1 ∧ xStar ∈ TauCeti.dualitySet 𝕜 x := by
  simp only [mem_piSet_iff, TauCeti.mem_dualitySet_iff]
  refine ⟨fun ⟨hx, hxS, hxx⟩ ↦ ⟨hx, ?_, hxS.trans hx.symm⟩,
    fun ⟨hx, hxx, hxS⟩ ↦ ⟨hx, hxS.trans hx, ?_⟩⟩
  · rw [hx, RCLike.ofReal_one, one_pow]
    exact hxx
  · rwa [hx, RCLike.ofReal_one, one_pow] at hxx

end UnitDuality

section UnitDualityNormed

variable (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `piSet 𝕜 X` is nonempty whenever `X` is nontrivial. -/
theorem piSet_nonempty [Nontrivial X] : (piSet 𝕜 X).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := (norm_pos_iff (a := v)).mpr hv
  let x : X := (‖v‖ : 𝕜)⁻¹ • v
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨xStar, hxStar⟩ := TauCeti.dualitySet_nonempty 𝕜 x
  exact ⟨(x, xStar), (mem_piSet_iff_dualitySet 𝕜 X).mpr ⟨hx, hxStar⟩⟩

/-- When `X` is finite-dimensional, `piSet 𝕜 X` is compact in `X × StrongDual 𝕜 X`. -/
theorem isCompact_piSet [FiniteDimensional 𝕜 X] : IsCompact (piSet 𝕜 X) := by
  have : ProperSpace X := FiniteDimensional.proper 𝕜 X
  have : ProperSpace (StrongDual 𝕜 X) := FiniteDimensional.proper 𝕜 (StrongDual 𝕜 X)
  have hsub : piSet 𝕜 X ⊆
      Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
    rintro ⟨x, xStar⟩ ⟨hx, hxStar, _⟩
    simp [hx, hxStar]
  have hclosed : IsClosed (piSet 𝕜 X) := by
    have heq : piSet 𝕜 X =
        {uv : X × StrongDual 𝕜 X | ‖uv.1‖ = 1} ∩
          ({uv : X × StrongDual 𝕜 X | ‖uv.2‖ = 1} ∩
            {uv : X × StrongDual 𝕜 X | uv.2 uv.1 = 1}) := by
      ext uv; simp
    rw [heq]
    refine (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter ?_
    refine (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const).inter ?_
    exact isClosed_eq
      ((isBoundedBilinearMap_apply (𝕜 := 𝕜) (E := X) (F := 𝕜)).continuous.comp
        (continuous_snd.prodMk continuous_fst))
      continuous_const
  exact ((isCompact_closedBall (0 : X) 1).prod
    (isCompact_closedBall (0 : StrongDual 𝕜 X) 1)).of_isClosed_subset hclosed hsub

/-- On an inner product space `H`, `(x, x*) ∈ piSet 𝕜 H` if and only if `‖x‖ = 1` and
`x* = innerSL 𝕜 x`. -/
theorem mem_piSet_innerProductSpace_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {x : H} {xStar : StrongDual 𝕜 H} :
    (x, xStar) ∈ piSet 𝕜 H ↔ ‖x‖ = 1 ∧ xStar = innerSL 𝕜 x := by
  rw [mem_piSet_iff_dualitySet, NormedSpace.dualitySet_eq_singleton_innerSL, mem_singleton_iff]

/-- The extreme points `E_X` of the closed unit ball `B_X`. -/
@[nolint defsWithUnderscore]
noncomputable def unitBallExt : Set X :=
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  (Metric.closedBall (0 : X) 1).extremePoints ℝ

theorem unitBallExt_def :
    unitBallExt 𝕜 X =
      let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
      (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  unfold unitBallExt; rfl

/-- When `X` already carries a compatible `NormedSpace ℝ X` instance (`IsScalarTower ℝ 𝕜 X`),
`unitBallExt 𝕜 X` coincides with `(Metric.closedBall (0 : X) 1).extremePoints ℝ`. -/
theorem unitBallExt_eq_extremePoints [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] :
    unitBallExt 𝕜 X = (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  have hmod : Module.compHom X (algebraMap ℝ 𝕜) = (inferInstance : Module ℝ X) := by
    ext r v
    change algebraMap ℝ 𝕜 r • v = r • v
    exact algebraMap_smul 𝕜 r v
  rw [unitBallExt_def, hmod]

/-- The extreme points `E_{X*}` of the dual closed unit ball `B_{X*}`. -/
@[nolint defsWithUnderscore]
noncomputable def dualUnitBallExt : Set (StrongDual 𝕜 X) :=
  let _ : Module ℝ (StrongDual 𝕜 X) := Module.compHom (StrongDual 𝕜 X) (algebraMap ℝ 𝕜)
  (Metric.closedBall (0 : StrongDual 𝕜 X) 1).extremePoints ℝ

theorem dualUnitBallExt_def :
    dualUnitBallExt 𝕜 X =
      let _ : Module ℝ (StrongDual 𝕜 X) := Module.compHom (StrongDual 𝕜 X) (algebraMap ℝ 𝕜)
      (Metric.closedBall (0 : StrongDual 𝕜 X) 1).extremePoints ℝ := by
  unfold dualUnitBallExt; rfl

/-- The exposed points of the closed unit ball `B_X` via Mathlib's `Set.exposedPoints`. -/
@[nolint defsWithUnderscore]
noncomputable def unitBallExposed : Set X :=
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  (Metric.closedBall (0 : X) 1).exposedPoints ℝ

theorem unitBallExposed_def :
    unitBallExposed 𝕜 X =
      let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
      (Metric.closedBall (0 : X) 1).exposedPoints ℝ := by
  unfold unitBallExposed; rfl

/-- When `X` already carries a compatible `NormedSpace ℝ X` instance (`IsScalarTower ℝ 𝕜 X`),
`unitBallExposed 𝕜 X` coincides with `(Metric.closedBall (0 : X) 1).exposedPoints ℝ`. -/
theorem unitBallExposed_eq_exposedPoints [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] :
    unitBallExposed 𝕜 X = (Metric.closedBall (0 : X) 1).exposedPoints ℝ := by
  have hmod : Module.compHom X (algebraMap ℝ 𝕜) = (inferInstance : Module ℝ X) := by
    ext r v
    change algebraMap ℝ 𝕜 r • v = r • v
    exact algebraMap_smul 𝕜 r v
  rw [unitBallExposed_def, hmod]

/-- Every exposed point of `B_X` is an extreme point of `B_X`. -/
theorem unitBallExposed_subset_unitBallExt : unitBallExposed 𝕜 X ⊆ unitBallExt 𝕜 X := by
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  exact exposedPoints_subset_extremePoints

/-- Characterization of `x ∈ unitBallExposed 𝕜 X` via an exposing unit functional
`u* ∈ S_{X*}`. -/
theorem mem_unitBallExposed_iff [Nontrivial X] {x : X} :
    x ∈ unitBallExposed 𝕜 X ↔
      ‖x‖ = 1 ∧ ∃ uStar : StrongDual 𝕜 X, ‖uStar‖ = 1 ∧ uStar x = 1 ∧
        ∀ z ∈ Metric.closedBall (0 : X) 1, uStar z = 1 → z = x := by
  let _ : NormedAlgebra ℝ 𝕜 := RCLike.toNormedAlgebra
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := ⟨fun r c v ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  rw [unitBallExposed_eq_exposedPoints, exposed_point_def]
  constructor
  · intro ⟨hx_ball, l, hl⟩
    have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx_ball
    have hlx_pos : 0 < l x := by
      have h0 : 0 ≤ l x := by simpa using (hl 0 (by simp)).1
      refine lt_of_le_of_ne h0 fun h0_eq ↦ ?_
      have hx0 : (0 : X) = x := (hl 0 (by simp)).2 (by simp [← h0_eq])
      obtain ⟨y, hy⟩ := exists_ne (0 : X)
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hy_ball : (‖y‖ : ℝ)⁻¹ • y ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hy_lt : l ((‖y‖ : ℝ)⁻¹ • y) < 0 := by
        refine lt_of_le_of_ne ?_ ?_
        · simpa [← hx0, ← h0_eq] using (hl _ hy_ball).1
        · intro heq
          have hy0 := (hl _ hy_ball).2 (by simp [← h0_eq, heq])
          have hnorm0 := congrArg norm hy0
          rw [← hx0, norm_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
            inv_mul_cancel₀ hy_pos.ne'] at hnorm0
          exact one_ne_zero hnorm0
      have hny_ball : -((‖y‖ : ℝ)⁻¹ • y) ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hny_le : l (-((‖y‖ : ℝ)⁻¹ • y)) ≤ 0 := by
        simpa [← hx0, ← h0_eq] using (hl _ hny_ball).1
      rw [map_neg] at hny_le
      linarith
    let L₀ : StrongDual ℝ X := (l x)⁻¹ • l
    have hL₀_x : L₀ x = 1 := by simp [L₀, inv_mul_cancel₀ hlx_pos.ne']
    have hL₀_ball : ∀ z ∈ Metric.closedBall (0 : X) 1, L₀ z ≤ 1 := fun z hz ↦ by
      change (l x)⁻¹ * l z ≤ 1
      rw [inv_mul_le_iff₀ hlx_pos, mul_one]
      exact (hl z hz).1
    have hL₀_norm : ‖L₀‖ = 1 := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
        rw [one_mul, Real.norm_eq_abs, abs_le]
        rcases eq_or_ne z 0 with rfl | hz0
        · simp
        · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have h1 := hL₀_ball (‖z‖⁻¹ • z)
            (by rw [mem_closedBall_zero_iff, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne'])
          have h2 := hL₀_ball (‖z‖⁻¹ • (-z))
            (by rw [mem_closedBall_zero_iff, norm_smul, norm_neg,
              Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne'])
          simp only [map_smul, map_neg, smul_eq_mul] at h1 h2
          rw [inv_mul_le_iff₀ hz_pos, mul_one] at h1 h2
          exact ⟨by linarith, h1⟩
      · have hop := L₀.le_opNorm x
        rw [hL₀_x, Real.norm_of_nonneg zero_le_one] at hop
        nlinarith [norm_nonneg L₀]
    have hx_norm : ‖x‖ = 1 := by
      refine le_antisymm hx_le ?_
      have hop := L₀.le_opNorm x
      rw [hL₀_x, hL₀_norm, one_mul, Real.norm_of_nonneg zero_le_one] at hop
      exact hop
    let uStar : StrongDual 𝕜 X := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) L₀
    have huStar_norm : ‖uStar‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, hL₀_norm]
    have huStar_re : ∀ z : X, RCLike.re (uStar z) = L₀ z := fun z ↦
      DFunLike.congr_fun ((StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := X)).symm_apply_apply L₀) z
    have huStar_x : uStar x = 1 := by
      refine unit_of_norm_le_one_of_re_eq_one ?_ ?_
      · calc ‖uStar x‖ ≤ ‖uStar‖ * ‖x‖ := uStar.le_opNorm x
          _ = 1 * 1 := by rw [huStar_norm, hx_norm]
          _ = 1 := one_mul 1
      · exact (huStar_re x).trans hL₀_x
    refine ⟨hx_norm, uStar, huStar_norm, huStar_x, fun z hz hzu ↦ ?_⟩
    have hL₀_z : L₀ z = 1 := by
      have hre := congrArg RCLike.re hzu
      rw [RCLike.one_re, huStar_re z] at hre
      exact hre
    exact (hl z hz).2 (by
      have hmul : l x * L₀ z = l x * 1 := by rw [hL₀_z]
      dsimp only [L₀] at hmul
      rw [smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hlx_pos.ne', mul_one] at hmul
      exact hmul.symm.le)
  · rintro ⟨hx_norm, uStar, huStar_norm, huStar_x, hexp⟩
    refine ⟨by rw [mem_closedBall_zero_iff]; exact hx_norm.le, ?_⟩
    let l : StrongDual ℝ X := (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜)).symm uStar
    have hl_apply : ∀ z : X, l z = RCLike.re (uStar z) := fun _ ↦ rfl
    refine ⟨l, fun y hy ↦ ⟨?_, fun hle ↦ ?_⟩⟩
    · rw [hl_apply, hl_apply]
      change RCLike.re (uStar y) ≤ RCLike.re (uStar x)
      rw [huStar_x, RCLike.one_re]
      refine (RCLike.re_le_norm (uStar y)).trans ?_
      calc ‖uStar y‖ ≤ ‖uStar‖ * ‖y‖ := uStar.le_opNorm y
        _ ≤ 1 * 1 := mul_le_mul huStar_norm.le (mem_closedBall_zero_iff.mp hy)
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [hl_apply, hl_apply] at hle
      change RCLike.re (uStar x) ≤ RCLike.re (uStar y) at hle
      rw [huStar_x, RCLike.one_re] at hle
      have hy_norm : ‖uStar y‖ ≤ 1 := by
        calc ‖uStar y‖ ≤ ‖uStar‖ * ‖y‖ := uStar.le_opNorm y
          _ ≤ 1 * 1 := mul_le_mul huStar_norm.le (mem_closedBall_zero_iff.mp hy)
              (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hre1 : RCLike.re (uStar y) = 1 :=
        le_antisymm ((RCLike.re_le_norm (uStar y)).trans hy_norm) hle
      exact hexp y hy (unit_of_norm_le_one_of_re_eq_one hy_norm hre1)

end UnitDualityNormed

/-! ### Joint Numerical Radius `w_p(T)` and Canonical Normed Space `Z` -/

section JointNumericalRadius

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {d : ℕ}

/-- The joint numerical radius `w_p(T)` of a `d`-tuple `T : Fin d → (X →L[𝕜] X)` for `1 < p < ∞`. -/
@[nolint defsWithUnderscore]
noncomputable def jointNumericalRadius (p : ℝ) (T : Fin d → (X →L[𝕜] X)) : ℝ :=
  sSup {lpNorm p (fun i : Fin d ↦ uv.2 (T i uv.1)) | uv ∈ piSet 𝕜 X}

theorem jointNumericalRadius_def (p : ℝ) (T : Fin d → (X →L[𝕜] X)) :
    jointNumericalRadius 𝕜 p T =
      sSup {lpNorm p (fun i : Fin d ↦ uv.2 (T i uv.1)) | uv ∈ piSet 𝕜 X} := by
  unfold jointNumericalRadius; rfl

/-- `jointNumericalRadius 𝕜 p T` is nonnegative. -/
theorem jointNumericalRadius_nonneg (p : ℝ) (T : Fin d → (X →L[𝕜] X)) :
    0 ≤ jointNumericalRadius 𝕜 p T := by
  rw [jointNumericalRadius_def]
  exact Real.sSup_nonneg fun _ ⟨uv, _, h⟩ ↦ h ▸ lpNorm_nonneg p _

private lemma lpNorm_apply_le_lpNorm_opNorm {p : ℝ} (hp : 0 < p) (T : Fin d → (X →L[𝕜] X))
    {uv : X × StrongDual 𝕜 X} (huv : uv ∈ piSet 𝕜 X) :
    lpNorm p (fun i : Fin d ↦ uv.2 (T i uv.1)) ≤ lpNorm p (fun i : Fin d ↦ ‖T i‖) := by
  rcases uv with ⟨x, xStar⟩
  obtain ⟨hx, hxStar, _⟩ := (mem_piSet_iff 𝕜 X).mp huv
  unfold lpNorm
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (xStar (T i x))) p)
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg (xStar (T i x))) ?_ hp.le)
    (one_div_nonneg.mpr hp.le)
  calc ‖xStar (T i x)‖ ≤ ‖xStar‖ * ‖T i x‖ := xStar.le_opNorm _
    _ ≤ 1 * (‖T i‖ * ‖x‖) := by
        rw [hxStar]
        exact mul_le_mul_of_nonneg_left ((T i).le_opNorm x) zero_le_one
    _ = ‖(fun j : Fin d ↦ ‖T j‖) i‖ := by
        rw [hx, one_mul, mul_one, Real.norm_of_nonneg (norm_nonneg (T i))]

private theorem bddAbove_jointNumericalRadius_set {p : ℝ} (hp : 0 < p) (T : Fin d → (X →L[𝕜] X)) :
    BddAbove {lpNorm p (fun i : Fin d ↦ uv.2 (T i uv.1)) | uv ∈ piSet 𝕜 X} := by
  refine ⟨lpNorm p (fun i : Fin d ↦ ‖T i‖), ?_⟩
  rintro _ ⟨uv, huv, rfl⟩
  exact lpNorm_apply_le_lpNorm_opNorm 𝕜 hp T huv

/-- Upper bound `jointNumericalRadius 𝕜 p T ≤ lpNorm p (fun i ↦ ‖T i‖)` for `0 < p`. -/
theorem jointNumericalRadius_le_lpNorm_opNorm {p : ℝ} (hp : 0 < p) (T : Fin d → (X →L[𝕜] X)) :
    jointNumericalRadius 𝕜 p T ≤ lpNorm p (fun i : Fin d ↦ ‖T i‖) := by
  rw [jointNumericalRadius_def]
  refine Real.sSup_le ?_ (lpNorm_nonneg p _)
  rintro _ ⟨uv, huv, rfl⟩
  exact lpNorm_apply_le_lpNorm_opNorm 𝕜 hp T huv

/-- Every `(x, x*) ∈ piSet 𝕜 X` satisfies
`lpNorm p (fun i ↦ x* (T i x)) ≤ jointNumericalRadius 𝕜 p T` for `0 < p`. -/
theorem lpNorm_apply_le_jointNumericalRadius {p : ℝ} (hp : 0 < p) (T : Fin d → (X →L[𝕜] X))
    {uv : X × StrongDual 𝕜 X} (huv : uv ∈ piSet 𝕜 X) :
    lpNorm p (fun i : Fin d ↦ uv.2 (T i uv.1)) ≤ jointNumericalRadius 𝕜 p T := by
  rw [jointNumericalRadius_def]
  exact le_csSup (bddAbove_jointNumericalRadius_set 𝕜 hp T) ⟨uv, huv, rfl⟩

/-- Pair specialization of `lpNorm_apply_le_jointNumericalRadius` for `(x, x*) ∈ piSet 𝕜 X`. -/
theorem lpNorm_pair_le_jointNumericalRadius {p : ℝ} (hp : 0 < p) (T : Fin d → (X →L[𝕜] X))
    {x : X} {xStar : StrongDual 𝕜 X} (hxx : (x, xStar) ∈ piSet 𝕜 X) :
    lpNorm p (fun i : Fin d ↦ xStar (T i x)) ≤ jointNumericalRadius 𝕜 p T :=
  lpNorm_apply_le_jointNumericalRadius 𝕜 hp T (uv := (x, xStar)) hxx

/-- Characterization `jointNumericalRadius 𝕜 p T ≤ r` for `0 ≤ r` and `0 < p`. -/
theorem jointNumericalRadius_le_iff {p : ℝ} (hp : 0 < p) (T : Fin d → (X →L[𝕜] X))
    {r : ℝ} (hr : 0 ≤ r) :
    jointNumericalRadius 𝕜 p T ≤ r ↔
      ∀ uv ∈ piSet 𝕜 X, lpNorm p (fun i : Fin d ↦ uv.2 (T i uv.1)) ≤ r := by
  refine ⟨fun h uv huv ↦ (lpNorm_apply_le_jointNumericalRadius 𝕜 hp T huv).trans h, fun h ↦ ?_⟩
  rw [jointNumericalRadius_def]
  refine Real.sSup_le ?_ hr
  rintro _ ⟨uv, huv, rfl⟩
  exact h uv huv

/-- `jointNumericalRadius 𝕜 p 0 = 0` for `0 < p`. -/
@[simp]
theorem jointNumericalRadius_zero {p : ℝ} (hp : 0 < p) :
    jointNumericalRadius 𝕜 p (0 : Fin d → (X →L[𝕜] X)) = 0 :=
  le_antisymm
    ((jointNumericalRadius_le_iff 𝕜 hp 0 le_rfl).mpr fun uv _ ↦ by
      have hzero : (fun i : Fin d ↦ uv.2 ((0 : Fin d → (X →L[𝕜] X)) i uv.1)) = 0 := by
        ext i; simp
      rw [hzero, lpNorm_zero hp])
    (jointNumericalRadius_nonneg 𝕜 p 0)

/-- Homogeneous scaling `jointNumericalRadius 𝕜 p (c • T) = ‖c‖ * jointNumericalRadius 𝕜 p T`
for `0 < p`. -/
@[simp]
theorem jointNumericalRadius_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (T : Fin d → (X →L[𝕜] X)) :
    jointNumericalRadius 𝕜 p (c • T) = ‖c‖ * jointNumericalRadius 𝕜 p T := by
  have hle : ∀ (a : 𝕜) (S : Fin d → (X →L[𝕜] X)),
      jointNumericalRadius 𝕜 p (a • S) ≤ ‖a‖ * jointNumericalRadius 𝕜 p S := fun a S ↦ by
    rw [jointNumericalRadius_le_iff 𝕜 hp (a • S)
      (mul_nonneg (norm_nonneg a) (jointNumericalRadius_nonneg 𝕜 p S))]
    intro uv huv
    have hfun : (fun i : Fin d ↦ uv.2 ((a • S) i uv.1)) =
        a • (fun i : Fin d ↦ uv.2 (S i uv.1)) := by
      ext i; simp [Pi.smul_apply]
    rw [hfun, lpNorm_smul hp]
    exact mul_le_mul_of_nonneg_left
      (lpNorm_apply_le_jointNumericalRadius 𝕜 hp S huv) (norm_nonneg a)
  refine le_antisymm (hle c T) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [hp]
  have hinv := hle c⁻¹ (c • T)
  rw [inv_smul_smul₀ hc, norm_inv] at hinv
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Negation invariance `jointNumericalRadius 𝕜 p (-T) = jointNumericalRadius 𝕜 p T` for `0 < p`. -/
@[simp]
theorem jointNumericalRadius_neg {p : ℝ} (hp : 0 < p) (T : Fin d → (X →L[𝕜] X)) :
    jointNumericalRadius 𝕜 p (-T) = jointNumericalRadius 𝕜 p T := by
  simpa using jointNumericalRadius_smul 𝕜 hp (-1 : 𝕜) T

/-- Triangle inequality for `jointNumericalRadius 𝕜 p` when `1 ≤ p`. -/
theorem jointNumericalRadius_add_le {p : ℝ} (hp : 1 ≤ p) (T S : Fin d → (X →L[𝕜] X)) :
    jointNumericalRadius 𝕜 p (T + S) ≤
      jointNumericalRadius 𝕜 p T + jointNumericalRadius 𝕜 p S := by
  have hp0 : 0 < p := by linarith
  rw [jointNumericalRadius_le_iff 𝕜 hp0 (T + S)
    (add_nonneg (jointNumericalRadius_nonneg 𝕜 p T) (jointNumericalRadius_nonneg 𝕜 p S))]
  intro uv huv
  have hfun : (fun i : Fin d ↦ uv.2 ((T + S) i uv.1)) =
      (fun i : Fin d ↦ uv.2 (T i uv.1)) + (fun i : Fin d ↦ uv.2 (S i uv.1)) := by
    ext i; simp
  rw [hfun]
  exact (lpNorm_add_le hp _ _).trans <| add_le_add
    (lpNorm_apply_le_jointNumericalRadius 𝕜 hp0 T huv)
    (lpNorm_apply_le_jointNumericalRadius 𝕜 hp0 S huv)

private lemma norm_apply_duality_le_jointNumericalRadius {p : ℝ} (hp : 0 < p)
    (T : Fin d → (X →L[𝕜] X)) (i : Fin d) {x : X} (hx : ‖x‖ = 1)
    {xStar : StrongDual 𝕜 X} (hxStar : xStar ∈ TauCeti.dualitySet 𝕜 x) :
    ‖xStar (T i x)‖ ≤ jointNumericalRadius 𝕜 p T := by
  have huv : (x, xStar) ∈ piSet 𝕜 X := (mem_piSet_iff_dualitySet 𝕜 X).mpr ⟨hx, hxStar⟩
  exact (norm_apply_le_lpNorm hp (fun j : Fin d ↦ xStar (T j x)) i).trans
    (lpNorm_pair_le_jointNumericalRadius 𝕜 hp T huv)

/-- Each coordinate spatial numerical radius is bounded by `jointNumericalRadius 𝕜 p T` for
`0 < p`. -/
theorem spatialNumericalRadius_apply_le_jointNumericalRadius {p : ℝ} (hp : 0 < p)
    (T : Fin d → (X →L[𝕜] X)) (i : Fin d) :
    NormedSpace.spatialNumericalRadius 𝕜 (T i) ≤ jointNumericalRadius 𝕜 p T := by
  rw [NormedSpace.spatialNumericalRadius_def]
  rcases (NormedSpace.spatialNumericalRange 𝕜 (T i)).eq_empty_or_nonempty with h | hne
  · rw [h, Set.image_empty, Real.sSup_empty]
    exact jointNumericalRadius_nonneg 𝕜 p T
  refine csSup_le (hne.image norm) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, xStar, hxStar, rfl⟩ := NormedSpace.mem_spatialNumericalRange_iff.mp hz
  exact norm_apply_duality_le_jointNumericalRadius 𝕜 hp T i hx hxStar

/-- When `X` has a faithful spatial numerical radius (`NormedSpace.IsNumericalRadiusNorm 𝕜 X`),
`jointNumericalRadius 𝕜 p T = 0` implies `T = 0` for `0 < p`. -/
theorem jointNumericalRadius_eq_zero_iff [NormedSpace.IsNumericalRadiusNorm 𝕜 X]
    {p : ℝ} (hp : 0 < p) {T : Fin d → (X →L[𝕜] X)} :
    jointNumericalRadius 𝕜 p T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ jointNumericalRadius_zero 𝕜 hp⟩
  have hi : NormedSpace.spatialNumericalRadius 𝕜 (T i) = 0 :=
    le_antisymm (h ▸ spatialNumericalRadius_apply_le_jointNumericalRadius 𝕜 hp T i)
      (NormedSpace.spatialNumericalRadius_nonneg (T i))
  rw [NormedSpace.spatialNumericalRadius_eq_zero_iff.mp hi, Pi.zero_apply]

/-- For `d = 1` and `0 < p`, `jointNumericalRadius 𝕜 p T` equals
`spatialNumericalRadius 𝕜 (T 0)`. -/
theorem jointNumericalRadius_fin_one {p : ℝ} (hp : 0 < p) (T : Fin 1 → (X →L[𝕜] X)) :
    jointNumericalRadius 𝕜 p T = NormedSpace.spatialNumericalRadius 𝕜 (T 0) := by
  refine le_antisymm ?_ (spatialNumericalRadius_apply_le_jointNumericalRadius 𝕜 hp T 0)
  rw [jointNumericalRadius_le_iff 𝕜 hp T (NormedSpace.spatialNumericalRadius_nonneg (T 0))]
  rintro ⟨x, xStar⟩ huv
  obtain ⟨hx, hxStar⟩ := (mem_piSet_iff_dualitySet 𝕜 X).mp huv
  have hsum : ∑ i : Fin 1, ‖xStar (T i x)‖ ^ p = ‖xStar (T 0 x)‖ ^ p := Fintype.sum_unique _
  rw [lpNorm_def, hsum, ← Real.rpow_mul (norm_nonneg (xStar (T 0 x))),
    mul_one_div_cancel hp.ne', Real.rpow_one]
  exact NormedSpace.norm_le_spatialNumericalRadius
    (NormedSpace.mem_spatialNumericalRange_iff.mpr ⟨x, hx, xStar, hxStar, rfl⟩)

/-- On an inner product space `H`, `jointNumericalRadius 𝕜 p T` is the supremum of
`lpNorm p (fun i ↦ inner 𝕜 x (T i x))` over unit vectors `‖x‖ = 1`. -/
theorem jointNumericalRadius_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (p : ℝ) (T : Fin d → (H →L[𝕜] H)) :
    jointNumericalRadius 𝕜 p T =
      sSup {lpNorm p (fun i : Fin d ↦ inner 𝕜 x (T i x)) | (x : H) (_ : ‖x‖ = 1)} := by
  have hset : {lpNorm p (fun i : Fin d ↦ uv.2 (T i uv.1)) | uv ∈ piSet 𝕜 H} =
      {lpNorm p (fun i : Fin d ↦ inner 𝕜 x (T i x)) | (x : H) (_ : ‖x‖ = 1)} := by
    ext r
    simp only [mem_ofPred_eq, Prod.exists, mem_piSet_innerProductSpace_iff]
    constructor
    · rintro ⟨x, xStar, ⟨hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, innerSL 𝕜 x, ⟨hx, rfl⟩, rfl⟩
  rw [jointNumericalRadius_def, hset]

end JointNumericalRadius

section JointNumericalRadiusNormed

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {d : ℕ}

/-- On a finite-dimensional space `X`, `jointNumericalRadius 𝕜 p T` is attained on `piSet 𝕜 X`
whenever `Nontrivial X` and `0 < p`. -/
theorem exists_mem_piSet_lpNorm_eq_jointNumericalRadius [FiniteDimensional 𝕜 X] [Nontrivial X]
    {p : ℝ} (hp : 0 < p) (T : Fin d → (X →L[𝕜] X)) :
    ∃ uv ∈ piSet 𝕜 X, lpNorm p (fun i : Fin d ↦ uv.2 (T i uv.1)) = jointNumericalRadius 𝕜 p T := by
  let f : X × StrongDual 𝕜 X → ℝ := fun uv ↦ lpNorm p (fun i : Fin d ↦ uv.2 (T i uv.1))
  have hf_cont : Continuous f := by
    refine (continuous_lpNorm hp).comp (continuous_pi fun i ↦ ?_)
    exact (isBoundedBilinearMap_apply (𝕜 := 𝕜) (E := X) (F := 𝕜)).continuous.comp
      (continuous_snd.prodMk ((T i).continuous.comp continuous_fst))
  obtain ⟨uv₀, huv₀, hmax⟩ :=
    (isCompact_piSet 𝕜 X).exists_isMaxOn (piSet_nonempty 𝕜 X) hf_cont.continuousOn
  refine ⟨uv₀, huv₀, le_antisymm (lpNorm_apply_le_jointNumericalRadius 𝕜 hp T huv₀) ?_⟩
  rw [jointNumericalRadius_le_iff 𝕜 hp T (lpNorm_nonneg p _)]
  exact fun uv huv ↦ hmax huv

end JointNumericalRadiusNormed

/-! ### Canonical Normed Space `JointNumRadTuple` -/

/-- The canonical normed `𝕜`-vector space `Z = (L(X)^d, w_p(·))` of `d`-tuples of bounded linear
operators endowed with the joint numerical radius norm (`1 < p`). -/
@[ext]
structure JointNumRadTuple (𝕜 X : Type*) [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (d : ℕ) (p : ℝ) where
  /-- The underlying `d`-tuple of continuous linear operators. -/
  toTuple : Fin d → (X →L[𝕜] X)

attribute [nolint defsWithUnderscore] JointNumRadTuple.toTuple

namespace JointNumRadTuple

section Algebraic

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  {d : ℕ} {p : ℝ}

@[nolint defsWithUnderscore]
instance instAddCommGroup [IsTopologicalAddGroup X] :
    AddCommGroup (JointNumRadTuple 𝕜 X d p) where
  zero := ⟨0⟩
  add T S := ⟨T.toTuple + S.toTuple⟩
  neg T := ⟨-T.toTuple⟩
  sub T S := ⟨T.toTuple - S.toTuple⟩
  nsmul n T := ⟨n • T.toTuple⟩
  zsmul n T := ⟨n • T.toTuple⟩
  nsmul_zero T := JointNumRadTuple.ext (funext fun i ↦ zero_nsmul (T.toTuple i))
  nsmul_succ n T := JointNumRadTuple.ext (funext fun i ↦ succ_nsmul (T.toTuple i) n)
  zsmul_zero' T := JointNumRadTuple.ext (funext fun i ↦ zero_zsmul (T.toTuple i))
  zsmul_succ' n T :=
    JointNumRadTuple.ext (funext fun i ↦ SubNegMonoid.zsmul_succ' n (T.toTuple i))
  zsmul_neg' n T :=
    JointNumRadTuple.ext (funext fun i ↦ SubNegMonoid.zsmul_neg' n (T.toTuple i))
  add_assoc a b c :=
    JointNumRadTuple.ext (funext fun i ↦ add_assoc (a.toTuple i) (b.toTuple i) (c.toTuple i))
  zero_add a := JointNumRadTuple.ext (funext fun i ↦ zero_add (a.toTuple i))
  add_zero a := JointNumRadTuple.ext (funext fun i ↦ add_zero (a.toTuple i))
  neg_add_cancel a := JointNumRadTuple.ext (funext fun i ↦ neg_add_cancel (a.toTuple i))
  add_comm a b := JointNumRadTuple.ext (funext fun i ↦ add_comm (a.toTuple i) (b.toTuple i))
  sub_eq_add_neg a b :=
    JointNumRadTuple.ext (funext fun i ↦ sub_eq_add_neg (a.toTuple i) (b.toTuple i))

@[nolint defsWithUnderscore]
instance instSMul {R : Type*} [Monoid R] [DistribMulAction R X] [SMulCommClass 𝕜 R X]
    [ContinuousConstSMul R X] : SMul R (JointNumRadTuple 𝕜 X d p) :=
  ⟨fun c T ↦ ⟨c • T.toTuple⟩⟩

@[simp] theorem toTuple_zero [IsTopologicalAddGroup X] :
    (0 : JointNumRadTuple 𝕜 X d p).toTuple = 0 := rfl
@[simp] theorem toTuple_add [IsTopologicalAddGroup X] (T S : JointNumRadTuple 𝕜 X d p) :
    (T + S).toTuple = T.toTuple + S.toTuple := rfl
@[simp] theorem toTuple_neg [IsTopologicalAddGroup X] (T : JointNumRadTuple 𝕜 X d p) :
    (-T).toTuple = -T.toTuple := rfl
@[simp] theorem toTuple_sub [IsTopologicalAddGroup X] (T S : JointNumRadTuple 𝕜 X d p) :
    (T - S).toTuple = T.toTuple - S.toTuple := rfl
@[simp] theorem toTuple_smul {R : Type*} [Monoid R] [DistribMulAction R X] [SMulCommClass 𝕜 R X]
    [ContinuousConstSMul R X] (c : R) (T : JointNumRadTuple 𝕜 X d p) :
    (c • T).toTuple = c • T.toTuple := rfl

@[nolint defsWithUnderscore]
instance instModule [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X] :
    Module 𝕜 (JointNumRadTuple 𝕜 X d p) where
  one_smul a := JointNumRadTuple.ext (funext fun i ↦ one_smul 𝕜 (a.toTuple i))
  mul_smul c₁ c₂ a := JointNumRadTuple.ext (funext fun i ↦ mul_smul c₁ c₂ (a.toTuple i))
  smul_zero c := JointNumRadTuple.ext (funext fun _ ↦ smul_zero c)
  smul_add c a b := JointNumRadTuple.ext (funext fun i ↦ smul_add c (a.toTuple i) (b.toTuple i))
  add_smul c₁ c₂ a := JointNumRadTuple.ext (funext fun i ↦ add_smul c₁ c₂ (a.toTuple i))
  zero_smul a := JointNumRadTuple.ext (funext fun i ↦ zero_smul 𝕜 (a.toTuple i))

/-- Canonical `𝕜`-linear equivalence between `JointNumRadTuple 𝕜 X d p` and
`Fin d → (X →L[𝕜] X)`. -/
@[nolint defsWithUnderscore]
def toTupleLinearEquiv [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X] :
    JointNumRadTuple 𝕜 X d p ≃ₗ[𝕜] (Fin d → (X →L[𝕜] X)) where
  toFun := JointNumRadTuple.toTuple
  invFun := JointNumRadTuple.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Algebraic

section RealRestriction

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X] {d : ℕ} {p : ℝ}

@[nolint defsWithUnderscore]
instance instSMulReal : SMul ℝ (JointNumRadTuple 𝕜 X d p) :=
  ⟨fun r T ↦ (algebraMap ℝ 𝕜 r) • T⟩

omit [IsTopologicalAddGroup X] in
theorem real_smul_def (r : ℝ) (T : JointNumRadTuple 𝕜 X d p) :
    r • T = (algebraMap ℝ 𝕜 r) • T := rfl

@[nolint defsWithUnderscore]
instance instModuleReal : Module ℝ (JointNumRadTuple 𝕜 X d p) :=
  Module.compHom (JointNumRadTuple 𝕜 X d p) (algebraMap ℝ 𝕜)

instance instIsScalarTowerReal : IsScalarTower ℝ 𝕜 (JointNumRadTuple 𝕜 X d p) :=
  ⟨fun r c T ↦ by
    change (r • c) • T = (algebraMap ℝ 𝕜 r) • (c • T)
    rw [smul_smul, Algebra.smul_def]⟩

end RealRestriction

section Normed

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {d : ℕ} {p : ℝ}

instance instFiniteDimensional [FiniteDimensional 𝕜 X] :
    FiniteDimensional 𝕜 (JointNumRadTuple 𝕜 X d p) :=
  LinearEquiv.finiteDimensional
    (toTupleLinearEquiv (X := X) (d := d) (p := p)).symm

@[nolint defsWithUnderscore]
noncomputable instance instNorm : Norm (JointNumRadTuple 𝕜 X d p) where
  norm T := jointNumericalRadius 𝕜 p T.toTuple

theorem norm_def (T : JointNumRadTuple 𝕜 X d p) :
    ‖T‖ = jointNumericalRadius 𝕜 p T.toTuple := rfl

/-- Core normed-space structure on `JointNumRadTuple 𝕜 X d p`. -/
theorem normedCore [NormedSpace.IsNumericalRadiusNorm 𝕜 X] [Fact (1 < p)] :
    NormedSpace.Core 𝕜 (JointNumRadTuple 𝕜 X d p) where
  norm_eq_zero_iff {T} := by
    rw [norm_def, jointNumericalRadius_eq_zero_iff 𝕜 (by linarith [Fact.out (p := 1 < p)]),
      JointNumRadTuple.ext_iff, toTuple_zero]
  norm_nonneg T := jointNumericalRadius_nonneg 𝕜 p T.toTuple
  norm_smul c T := by
    rw [norm_def, toTuple_smul, jointNumericalRadius_smul 𝕜 (by linarith [Fact.out (p := 1 < p)]),
      norm_def]
  norm_triangle T S := by
    rw [norm_def, norm_def, norm_def, toTuple_add]
    exact jointNumericalRadius_add_le 𝕜 (by linarith [Fact.out (p := 1 < p)]) _ _

@[nolint defsWithUnderscore]
noncomputable instance instNormedAddCommGroup [NormedSpace.IsNumericalRadiusNorm 𝕜 X]
    [Fact (1 < p)] :
    NormedAddCommGroup (JointNumRadTuple 𝕜 X d p) :=
  NormedAddCommGroup.ofCore normedCore

@[nolint defsWithUnderscore]
noncomputable instance instNormedSpace [NormedSpace.IsNumericalRadiusNorm 𝕜 X]
    [Fact (1 < p)] :
    NormedSpace 𝕜 (JointNumRadTuple 𝕜 X d p) :=
  NormedSpace.ofCore normedCore

@[nolint defsWithUnderscore]
noncomputable instance instNormedSpaceReal [NormedSpace.IsNumericalRadiusNorm 𝕜 X]
    [Fact (1 < p)] :
    NormedSpace ℝ (JointNumRadTuple 𝕜 X d p) where
  norm_smul_le r T := by
    rw [real_smul_def, norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

end Normed

end JointNumRadTuple

/-! ### Elementary Rank-One Tuple Functionals, Subdifferential Set, and Gâteaux Derivatives -/

section RankOneAndGateaux

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace.IsNumericalRadiusNorm 𝕜 X] {d : ℕ} {p : ℝ} [Fact (1 < p)]

/-- Underlying `𝕜`-linear map of `rankOneTupleFunctional`. -/
@[nolint defsWithUnderscore]
noncomputable def rankOneTupleLinearMap (α : Fin d → 𝕜) (x : X)
    (xStar : StrongDual 𝕜 X) : JointNumRadTuple 𝕜 X d p →ₗ[𝕜] 𝕜 where
  toFun T := ∑ i : Fin d, α i * xStar (T.toTuple i x)
  map_add' T S := by
    simp only [JointNumRadTuple.toTuple_add, Pi.add_apply, add_apply, map_add,
      mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    simp only [JointNumRadTuple.toTuple_smul, Pi.smul_apply, smul_apply,
      map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

omit [NormedSpace.IsNumericalRadiusNorm 𝕜 X] [Fact (1 < p)] in
@[simp]
theorem rankOneTupleLinearMap_apply (α : Fin d → 𝕜) (x : X) (xStar : StrongDual 𝕜 X)
    (T : JointNumRadTuple 𝕜 X d p) :
    rankOneTupleLinearMap 𝕜 α x xStar T = ∑ i : Fin d, α i * xStar (T.toTuple i x) := by
  unfold rankOneTupleLinearMap; rfl

omit [NormedSpace.IsNumericalRadiusNorm 𝕜 X] in
/-- Pointwise norm bound for `rankOneTupleLinearMap`. -/
theorem norm_rankOneTupleLinearMap_le (α : Fin d → 𝕜) {x : X} {xStar : StrongDual 𝕜 X}
    (hxx : (x, xStar) ∈ piSet 𝕜 X) (T : JointNumRadTuple 𝕜 X d p) :
    ‖rankOneTupleLinearMap 𝕜 α x xStar T‖ ≤ lpNorm (Real.conjExponent p) α * ‖T‖ := by
  have hp : 1 < p := Fact.out
  have hconj := Real.HolderConjugate.conjExponent hp
  have h1 : ‖∑ i : Fin d, α i * xStar (T.toTuple i x)‖ ≤
      ∑ i : Fin d, ‖α i‖ * ‖xStar (T.toTuple i x)‖ := by
    simpa [norm_mul] using
      norm_sum_le (Finset.univ : Finset (Fin d)) (fun i ↦ α i * xStar (T.toTuple i x))
  have hholder : ∑ i : Fin d, ‖α i‖ * ‖xStar (T.toTuple i x)‖ ≤
      lpNorm (Real.conjExponent p) α * lpNorm p (fun i : Fin d ↦ xStar (T.toTuple i x)) := by
    simpa [lpNorm_def, one_div] using
      Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d))
        (fun i ↦ ‖α i‖) (fun i ↦ ‖xStar (T.toTuple i x)‖) hconj.symm
  have hle : lpNorm p (fun i : Fin d ↦ xStar (T.toTuple i x)) ≤
      jointNumericalRadius 𝕜 p T.toTuple :=
    lpNorm_pair_le_jointNumericalRadius 𝕜 (by linarith) T.toTuple hxx
  exact (h1.trans hholder).trans <| mul_le_mul_of_nonneg_left hle (lpNorm_nonneg _ _)

/-- The rank-one tuple functional `(α_1 x* ⊗ x, ..., α_d x* ⊗ x) ∈ (JointNumRadTuple 𝕜 X d p)*`
for `(x, x*) ∈ piSet 𝕜 X`, evaluating at `T = (T_1, ..., T_d)` to `∑ i, α_i * x* (T_i x)`. -/
@[nolint defsWithUnderscore]
noncomputable def rankOneTupleFunctional (α : Fin d → 𝕜) {x : X} {xStar : StrongDual 𝕜 X}
    (hxx : (x, xStar) ∈ piSet 𝕜 X) :
    StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) where
  toLinearMap := rankOneTupleLinearMap 𝕜 α x xStar
  cont := AddMonoidHomClass.continuous_of_bound (rankOneTupleLinearMap 𝕜 α x xStar)
    (lpNorm (Real.conjExponent p) α) (norm_rankOneTupleLinearMap_le 𝕜 α hxx)

@[simp]
theorem rankOneTupleFunctional_apply (α : Fin d → 𝕜) {x : X} {xStar : StrongDual 𝕜 X}
    (hxx : (x, xStar) ∈ piSet 𝕜 X) (T : JointNumRadTuple 𝕜 X d p) :
    rankOneTupleFunctional 𝕜 α hxx T = ∑ i : Fin d, α i * xStar (T.toTuple i x) := by
  unfold rankOneTupleFunctional rankOneTupleLinearMap; rfl

/-- Operator norm bound `‖rankOneTupleFunctional 𝕜 α hxx‖ ≤ lpNorm (Real.conjExponent p) α`. -/
theorem norm_rankOneTupleFunctional_le (α : Fin d → 𝕜) {x : X} {xStar : StrongDual 𝕜 X}
    (hxx : (x, xStar) ∈ piSet 𝕜 X) :
    ‖rankOneTupleFunctional (p := p) 𝕜 α hxx‖ ≤ lpNorm (Real.conjExponent p) α :=
  ContinuousLinearMap.opNorm_le_bound _ (lpNorm_nonneg _ _) (norm_rankOneTupleLinearMap_le 𝕜 α hxx)

/-- When `lpNorm (Real.conjExponent p) α = 1`, `‖rankOneTupleFunctional 𝕜 α hxx‖ = 1`. -/
theorem norm_rankOneTupleFunctional_eq_one {α : Fin d → 𝕜}
    (hα : lpNorm (Real.conjExponent p) α = 1)
    {x : X} {xStar : StrongDual 𝕜 X} (hxx : (x, xStar) ∈ piSet 𝕜 X) :
    ‖rankOneTupleFunctional (p := p) 𝕜 α hxx‖ = 1 := by
  refine le_antisymm ((norm_rankOneTupleFunctional_le 𝕜 α hxx).trans_eq hα) ?_
  have hp : 1 < p := Fact.out
  have hp0 : 0 < p := by linarith
  let β : Fin d → 𝕜 := dualLpConjVec p α
  have hβ_lp : lpNorm p β = 1 := lpNorm_dualLpConjVec_eq_one hp hα
  let T : JointNumRadTuple 𝕜 X d p := ⟨fun i ↦ β i • ContinuousLinearMap.id 𝕜 X⟩
  have hT_norm : ‖T‖ ≤ 1 := by
    rw [JointNumRadTuple.norm_def, jointNumericalRadius_le_iff 𝕜 hp0 _ zero_le_one]
    rintro ⟨z, zStar⟩ ⟨hz, hzStar, _⟩
    have hcoord : ∀ i : Fin d, ‖zStar (T.toTuple i z)‖ ≤ ‖β i‖ := fun i ↦ by
      simp only [T, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, norm_mul]
      calc ‖β i‖ * ‖zStar z‖ ≤ ‖β i‖ * (‖zStar‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (zStar.le_opNorm z) (norm_nonneg _)
        _ = ‖β i‖ := by rw [hzStar, hz, mul_one, mul_one]
    have hmono : lpNorm p (fun i : Fin d ↦ zStar (T.toTuple i z)) ≤ lpNorm p β := by
      unfold lpNorm
      exact Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (zStar (T.toTuple i z))) p)
        (Finset.sum_le_sum fun i _ ↦
          Real.rpow_le_rpow (norm_nonneg (zStar (T.toTuple i z))) (hcoord i) hp0.le)
        (one_div_nonneg.mpr hp0.le)
    exact hmono.trans_eq hβ_lp
  have heval : rankOneTupleFunctional 𝕜 α hxx T = 1 := by
    have hxx1 : xStar x = 1 := ((mem_piSet_iff 𝕜 X).mp hxx).2.2
    rw [rankOneTupleFunctional_apply]
    have hterm : ∀ i : Fin d, α i * xStar (T.toTuple i x) = α i * β i := fun i ↦ by
      simp [T, hxx1]
    simp_rw [hterm]
    exact sum_mul_dualLpConjVec_eq_one hp hα
  calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
    _ = ‖rankOneTupleFunctional 𝕜 α hxx T‖ := by rw [heval]
    _ ≤ ‖rankOneTupleFunctional 𝕜 α hxx‖ * ‖T‖ := (rankOneTupleFunctional 𝕜 α hxx).le_opNorm T
    _ ≤ ‖rankOneTupleFunctional 𝕜 α hxx‖ * 1 :=
        mul_le_mul_of_nonneg_left hT_norm (norm_nonneg (rankOneTupleFunctional 𝕜 α hxx))
    _ = ‖rankOneTupleFunctional 𝕜 α hxx‖ := mul_one _

/-- The subdifferential set `J_{w_p}(T) = {f ∈ S_{Z*} | f(T) = w_p(T)}` of supporting linear
functionals at `T : JointNumRadTuple 𝕜 X d p`. -/
@[nolint defsWithUnderscore]
def supportingSet (T : JointNumRadTuple 𝕜 X d p) :
    Set (StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) :=
  {f | ‖f‖ = 1 ∧ f T = (‖T‖ : 𝕜)}

theorem supportingSet_def (T : JointNumRadTuple 𝕜 X d p) :
    supportingSet 𝕜 T = {f | ‖f‖ = 1 ∧ f T = (‖T‖ : 𝕜)} := by
  unfold supportingSet; rfl

@[simp]
theorem mem_supportingSet_iff {T : JointNumRadTuple 𝕜 X d p}
    {f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)} :
    f ∈ supportingSet 𝕜 T ↔ ‖f‖ = 1 ∧ f T = (‖T‖ : 𝕜) := by
  rw [supportingSet_def]; rfl

/-- `supportingSet 𝕜 T` coincides with `NormedSpace.unitDualitySet 𝕜 T`. -/
theorem supportingSet_eq_unitDualitySet (T : JointNumRadTuple 𝕜 X d p) :
    supportingSet 𝕜 T = NormedSpace.unitDualitySet 𝕜 T := by
  ext f
  rw [mem_supportingSet_iff, NormedSpace.mem_unitDualitySet_iff]

/-- `supportingSet 𝕜 T` is convex in `StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)` whenever `T ≠ 0`. -/
theorem convex_supportingSet {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0) :
    Convex ℝ (supportingSet 𝕜 T) := by
  intro f hf g hg a b ha hb hab
  rw [mem_supportingSet_iff] at hf hg ⊢
  have hval : (a • f + b • g) T = (‖T‖ : 𝕜) := by
    simp only [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul, hf.2, hg.2]
    calc (a : 𝕜) * (‖T‖ : 𝕜) + (b : 𝕜) * (‖T‖ : 𝕜)
        = ((a + b : ℝ) : 𝕜) * (‖T‖ : 𝕜) := by push_cast; ring
      _ = (‖T‖ : 𝕜) := by rw [hab, RCLike.ofReal_one, one_mul]
  refine ⟨le_antisymm ?_ ?_, hval⟩
  · calc ‖a • f + b • g‖ ≤ ‖a • f‖ + ‖b • g‖ := norm_add_le (a • f) (b • g)
      _ = a * ‖f‖ + b * ‖g‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = 1 := by rw [hf.1, hg.1]; linarith
  · have hpos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT
    have hnorm : ‖(a • f + b • g) T‖ ≤ ‖a • f + b • g‖ * ‖T‖ := (a • f + b • g).le_opNorm T
    rw [hval, RCLike.norm_ofReal, abs_of_nonneg hpos.le] at hnorm
    nlinarith

end RankOneAndGateaux

section AttainingAndGateaux

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {d : ℕ} {p : ℝ}

/-- The joint numerical-radius attaining set
`M_{w_p(T)} = {(x, x*) ∈ Π | lpNorm p (fun i ↦ x* (T_i x)) = w_p(T)}`. -/
@[nolint defsWithUnderscore]
def attainingSet (T : JointNumRadTuple 𝕜 X d p) : Set (X × StrongDual 𝕜 X) :=
  {uv ∈ piSet 𝕜 X | lpNorm p (fun i : Fin d ↦ uv.2 (T.toTuple i uv.1)) = ‖T‖}

theorem attainingSet_def (T : JointNumRadTuple 𝕜 X d p) :
    attainingSet 𝕜 T =
      {uv ∈ piSet 𝕜 X | lpNorm p (fun i : Fin d ↦ uv.2 (T.toTuple i uv.1)) = ‖T‖} := by
  unfold attainingSet; rfl

theorem mem_attainingSet_iff {T : JointNumRadTuple 𝕜 X d p} {uv : X × StrongDual 𝕜 X} :
    uv ∈ attainingSet 𝕜 T ↔
      uv ∈ piSet 𝕜 X ∧ lpNorm p (fun i : Fin d ↦ uv.2 (T.toTuple i uv.1)) = ‖T‖ := by
  rw [attainingSet_def]; rfl

end AttainingAndGateaux

section Gateaux

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace.IsNumericalRadiusNorm 𝕜 X] {d : ℕ} {p : ℝ} [Fact (1 < p)]

/-- Equivalence between subspace norm-minimality `∀ S ∈ V, ‖T‖ ≤ ‖T + S‖` and
`NormedSpace.IsBirkhoffOrthogonal 𝕜 T S` for every `S ∈ V`. -/
theorem isBirkhoffOrthogonal_submodule_iff
    (V : Submodule 𝕜 (JointNumRadTuple 𝕜 X d p)) (T : JointNumRadTuple 𝕜 X d p) :
    (∀ S ∈ V, ‖T‖ ≤ ‖T + S‖) ↔
      ∀ S ∈ V, NormedSpace.IsBirkhoffOrthogonal 𝕜 T S := by
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    exact h (c • S) (V.smul_mem c hS)
  · have hS1 := h S hS
    rw [NormedSpace.isBirkhoffOrthogonal_def] at hS1
    simpa using hS1 1

/-- Right-hand Gâteaux derivative `G_+(T, S)` of `w_p(·)` at `T` in direction `S`. -/
@[nolint defsWithUnderscore]
noncomputable def rightGateaux (T S : JointNumRadTuple 𝕜 X d p) : ℝ :=
  NormedSpace.normTangentPos T S

theorem rightGateaux_def (T S : JointNumRadTuple 𝕜 X d p) :
    rightGateaux 𝕜 T S = NormedSpace.normTangentPos T S := by
  unfold rightGateaux; rfl

/-- Limit characterization `G_+(T, S) = lim_{t → 0+} (w_p(T + (t : 𝕜) S) - w_p(T)) / t`. -/
theorem tendsto_rightGateaux (T S : JointNumRadTuple 𝕜 X d p) :
    Tendsto (fun t : ℝ ↦ (‖T + (t : 𝕜) • S‖ - ‖T‖) / t)
      (𝓝[>] 0) (𝓝 (rightGateaux 𝕜 T S)) := by
  rw [rightGateaux_def]
  exact NormedSpace.tendsto_norm_sub_div_nhdsGT_zero T S

/-- Left-hand Gâteaux derivative `G_-(T, S)` of `w_p(·)` at `T` in direction `S`. -/
@[nolint defsWithUnderscore]
noncomputable def leftGateaux (T S : JointNumRadTuple 𝕜 X d p) : ℝ :=
  NormedSpace.normTangentNeg T S

theorem leftGateaux_def (T S : JointNumRadTuple 𝕜 X d p) :
    leftGateaux 𝕜 T S = NormedSpace.normTangentNeg T S := by
  unfold leftGateaux; rfl

/-- Limit characterization `G_-(T, S) = lim_{t → 0-} (w_p(T + (t : 𝕜) S) - w_p(T)) / t`. -/
theorem tendsto_leftGateaux (T S : JointNumRadTuple 𝕜 X d p) :
    Tendsto (fun t : ℝ ↦ (‖T + (t : 𝕜) • S‖ - ‖T‖) / t)
      (𝓝[<] 0) (𝓝 (leftGateaux 𝕜 T S)) := by
  rw [leftGateaux_def]
  exact NormedSpace.tendsto_norm_sub_div_nhdsLT_zero T S

/-- Gâteaux differentiability of `w_p(·)` at `T : JointNumRadTuple 𝕜 X d p`. -/
@[nolint defsWithUnderscore]
def IsGateauxDiffAt (T : JointNumRadTuple 𝕜 X d p) : Prop :=
  ∀ S : JointNumRadTuple 𝕜 X d p, rightGateaux 𝕜 T S = leftGateaux 𝕜 T S

theorem isGateauxDiffAt_def (T : JointNumRadTuple 𝕜 X d p) :
    IsGateauxDiffAt 𝕜 T ↔
      ∀ S : JointNumRadTuple 𝕜 X d p, rightGateaux 𝕜 T S = leftGateaux 𝕜 T S := by
  unfold IsGateauxDiffAt; rfl

/-- The Gâteaux derivative `G(T, S)` of `w_p(·)` at `T` in direction `S`. -/
@[nolint defsWithUnderscore]
noncomputable def gateauxDeriv (T S : JointNumRadTuple 𝕜 X d p) : ℝ :=
  rightGateaux 𝕜 T S

theorem gateauxDeriv_def (T S : JointNumRadTuple 𝕜 X d p) :
    gateauxDeriv 𝕜 T S = rightGateaux 𝕜 T S := by
  unfold gateauxDeriv; rfl

private lemma supportingSet_real_image_eq_aux
    {T S : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0) :
    (fun f : StrongDual ℝ (JointNumRadTuple 𝕜 X d p) ↦ f S) ''
      {f : StrongDual ℝ (JointNumRadTuple 𝕜 X d p) | ‖f‖ ≤ 1 ∧ f T = ‖T‖} =
    (fun g : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (g S)) '' supportingSet 𝕜 T := by
  have hT_pos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT
  have hre_ext : ∀ (f : StrongDual ℝ (JointNumRadTuple 𝕜 X d p))
      (v : JointNumRadTuple 𝕜 X d p),
      RCLike.re ((StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) f) v) = f v :=
    fun f v ↦ DFunLike.congr_fun
      ((StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := JointNumRadTuple 𝕜 X d p)).symm_apply_apply f) v
  ext y
  simp only [Set.mem_image, mem_supportingSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, ⟨hf1, hfT⟩, rfl⟩
    let g : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) f
    have hgT_re : RCLike.re (g T) = ‖T‖ := (hre_ext f T).trans hfT
    have hg_norm : ‖g‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [LinearIsometryEquiv.norm_map]; exact hf1
      · have hop := g.le_opNorm T
        have hle : ‖T‖ ≤ ‖g‖ * ‖T‖ := (hgT_re ▸ RCLike.re_le_norm (g T)).trans hop
        nlinarith
    have hgT_full : g T = (‖T‖ : 𝕜) := by
      have hscaled_norm : ‖((‖T‖⁻¹ : ℝ) : 𝕜) * g T‖ ≤ 1 := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
        calc ‖T‖⁻¹ * ‖g T‖ ≤ ‖T‖⁻¹ * (‖g‖ * ‖T‖) :=
              mul_le_mul_of_nonneg_left (g.le_opNorm T) (inv_nonneg.mpr hT_pos.le)
          _ = ‖T‖⁻¹ * (1 * ‖T‖) := by rw [hg_norm]
          _ = 1 := by field_simp [hT_pos.ne']
      have hscaled_re : RCLike.re (((‖T‖⁻¹ : ℝ) : 𝕜) * g T) = 1 := by
        rw [RCLike.re_ofReal_mul, hgT_re, inv_mul_cancel₀ hT_pos.ne']
      have hs := unit_of_norm_le_one_of_re_eq_one hscaled_norm hscaled_re
      calc g T = ((‖T‖ : ℝ) : 𝕜) * (((‖T‖⁻¹ : ℝ) : 𝕜) * g T) := by
            rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hT_pos.ne',
              RCLike.ofReal_one, one_mul]
        _ = (‖T‖ : 𝕜) := by rw [hs, mul_one]
    exact ⟨g, ⟨hg_norm, hgT_full⟩, hre_ext f S⟩
  · rintro ⟨g, ⟨hg1, hgT⟩, rfl⟩
    let f : StrongDual ℝ (JointNumRadTuple 𝕜 X d p) :=
      (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜)).symm g
    have hf_norm : ‖f‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact hg1.le
    have hfT : f T = ‖T‖ := by
      change RCLike.re (g T) = ‖T‖
      rw [hgT, RCLike.ofReal_re]
    exact ⟨f, ⟨hf_norm, hfT⟩, rfl⟩

/-- Subdifferential maximum characterization of the right-hand Gâteaux derivative
(`subdiff.tex`): for `T ≠ 0`, `rightGateaux 𝕜 T S` is the greatest element of
`{ Re(f S) | f ∈ supportingSet 𝕜 T }`. -/
theorem isGreatest_rightGateaux {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0)
    (S : JointNumRadTuple 𝕜 X d p) :
    IsGreatest ((fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (f S)) ''
      supportingSet 𝕜 T) (rightGateaux 𝕜 T S) := by
  have hgr := NormedSpace.isGreatest_normTangentPos T S
  rw [supportingSet_real_image_eq_aux 𝕜 (T := T) (S := S) hT] at hgr
  exact hgr

/-- Subdifferential minimum characterization of the left-hand Gâteaux derivative
(`subdiff.tex`): for `T ≠ 0`, `leftGateaux 𝕜 T S` is the least element of
`{ Re(f S) | f ∈ supportingSet 𝕜 T }`. -/
theorem isLeast_leftGateaux {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0)
    (S : JointNumRadTuple 𝕜 X d p) :
    IsLeast ((fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (f S)) ''
      supportingSet 𝕜 T) (leftGateaux 𝕜 T S) := by
  have hle := NormedSpace.isLeast_normTangentNeg T S
  rw [supportingSet_real_image_eq_aux 𝕜 (T := T) (S := S) hT] at hle
  exact hle

private lemma sSup_convexHull_real {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) :
    sSup (convexHull ℝ s) = sSup s := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_ch : BddAbove (convexHull ℝ s) :=
    ⟨M, convexHull_min (fun x hx ↦ hM hx) (convex_Iic M)⟩
  refine le_antisymm ?_ (csSup_le_csSup hbdd_ch hne (subset_convexHull ℝ s))
  refine csSup_le hne.convexHull ?_
  exact convexHull_min (fun x hx ↦ le_csSup ⟨M, hM⟩ hx) (convex_Iic (sSup s))

private lemma sInf_convexHull_real {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddBelow s) :
    sInf (convexHull ℝ s) = sInf s := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_ch : BddBelow (convexHull ℝ s) :=
    ⟨m, convexHull_min (fun x hx ↦ hm hx) (convex_Ici m)⟩
  refine le_antisymm (csInf_le_csInf hbdd_ch hne (subset_convexHull ℝ s)) ?_
  refine le_csInf hne.convexHull ?_
  exact convexHull_min (fun x hx ↦ csInf_le ⟨m, hm⟩ hx) (convex_Ici (sInf s))

private lemma sSup_mul_image_of_nonneg {c : ℝ} (hc : 0 ≤ c) {s : Set ℝ}
    (hne : s.Nonempty) (hbdd : BddAbove s) :
    sSup ((c * ·) '' s) = c * sSup s := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have h0 : ((0 : ℝ) * ·) '' s = {0} := by
      ext x
      simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; obtain ⟨y, hy⟩ := hne; exact ⟨y, hy, rfl⟩⟩
    rw [h0, csSup_singleton, zero_mul]
  · have hub : ∀ y ∈ (c * ·) '' s, y ≤ c * sSup s := by
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc
    have hbdd_img : BddAbove ((c * ·) '' s) := ⟨c * sSup s, hub⟩
    refine le_antisymm (csSup_le (hne.image _) hub) ?_
    rw [← le_div_iff₀' hc_pos]
    refine csSup_le hne fun x hx ↦ ?_
    rw [le_div_iff₀' hc_pos]
    exact le_csSup hbdd_img ⟨x, hx, rfl⟩

private lemma sInf_mul_image_of_nonneg {c : ℝ} (hc : 0 ≤ c) {s : Set ℝ}
    (hne : s.Nonempty) (hbdd : BddBelow s) :
    sInf ((c * ·) '' s) = c * sInf s := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have h0 : ((0 : ℝ) * ·) '' s = {0} := by
      ext x
      simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; obtain ⟨y, hy⟩ := hne; exact ⟨y, hy, rfl⟩⟩
    rw [h0, csInf_singleton, zero_mul]
  · have hlb : ∀ y ∈ (c * ·) '' s, c * sInf s ≤ y := by
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hc
    have hbdd_img : BddBelow ((c * ·) '' s) := ⟨c * sInf s, hlb⟩
    refine le_antisymm ?_ (le_csInf (hne.image _) hlb)
    rw [← div_le_iff₀' hc_pos]
    refine le_csInf hne fun x hx ↦ ?_
    rw [div_le_iff₀' hc_pos]
    exact csInf_le hbdd_img ⟨x, hx, rfl⟩

/-- Helper expressing `rightGateaux 𝕜 T S` as `c * sSup s` when the real parts of
`supportingSet 𝕜 T` evaluated at `S` equal `convexHull ℝ ((c * ·) '' s)` with `0 < c`. -/
theorem rightGateaux_eq_mul_sSup_of_image_eq {T S : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0)
    {c : ℝ} (hc : 0 < c) {s : Set ℝ}
    (himg : (fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (f S)) ''
      supportingSet 𝕜 T = convexHull ℝ ((c * ·) '' s)) :
    rightGateaux 𝕜 T S = c * sSup s := by
  have hgr := isGreatest_rightGateaux 𝕜 hT S
  have hsSup_eq : rightGateaux 𝕜 T S =
      sSup ((fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (f S)) ''
        supportingSet 𝕜 T) := hgr.csSup_eq.symm
  have hne_ch : (convexHull ℝ ((c * ·) '' s)).Nonempty := by
    rw [← himg]
    exact ⟨rightGateaux 𝕜 T S, hgr.1⟩
  have hne_s : s.Nonempty := (convexHull_nonempty_iff.mp hne_ch).of_image
  have hbdd_ch : BddAbove (convexHull ℝ ((c * ·) '' s)) := by
    rw [← himg]
    exact hgr.bddAbove
  have hbdd_img : BddAbove ((c * ·) '' s) := hbdd_ch.mono (subset_convexHull ℝ _)
  have hbdd_s : BddAbove s := by
    rcases hbdd_img with ⟨M, hM⟩
    refine ⟨c⁻¹ * M, fun μ hμ ↦ ?_⟩
    have hle := hM ⟨μ, hμ, rfl⟩
    calc μ = c⁻¹ * (c * μ) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
  rw [hsSup_eq, himg, sSup_convexHull_real (hne_s.image _) hbdd_img,
    sSup_mul_image_of_nonneg hc.le hne_s hbdd_s]

/-- Helper expressing `leftGateaux 𝕜 T S` as `c * sInf s` when the real parts of
`supportingSet 𝕜 T` evaluated at `S` equal `convexHull ℝ ((c * ·) '' s)` with `0 < c`. -/
theorem leftGateaux_eq_mul_sInf_of_image_eq {T S : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0)
    {c : ℝ} (hc : 0 < c) {s : Set ℝ}
    (himg : (fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (f S)) ''
      supportingSet 𝕜 T = convexHull ℝ ((c * ·) '' s)) :
    leftGateaux 𝕜 T S = c * sInf s := by
  have hle := isLeast_leftGateaux 𝕜 hT S
  have hsInf_eq : leftGateaux 𝕜 T S =
      sInf ((fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (f S)) ''
        supportingSet 𝕜 T) := hle.csInf_eq.symm
  have hne_ch : (convexHull ℝ ((c * ·) '' s)).Nonempty := by
    rw [← himg]
    exact ⟨leftGateaux 𝕜 T S, hle.1⟩
  have hne_s : s.Nonempty := (convexHull_nonempty_iff.mp hne_ch).of_image
  have hbdd_ch : BddBelow (convexHull ℝ ((c * ·) '' s)) := by
    rw [← himg]
    exact hle.bddBelow
  have hbdd_img : BddBelow ((c * ·) '' s) := hbdd_ch.mono (subset_convexHull ℝ _)
  have hbdd_s : BddBelow s := by
    rcases hbdd_img with ⟨m, hm⟩
    refine ⟨c⁻¹ * m, fun μ hμ ↦ ?_⟩
    have hge := hm ⟨μ, hμ, rfl⟩
    calc c⁻¹ * m ≤ c⁻¹ * (c * μ) := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hc.le)
      _ = μ := by field_simp [hc.ne']
  rw [hsInf_eq, himg, sInf_convexHull_real (hne_s.image _) hbdd_img,
    sInf_mul_image_of_nonneg hc.le hne_s hbdd_s]

private lemma mem_of_mem_convexHull_of_upperBound {A : Set ℝ} {M : ℝ}
    (hmem : M ∈ convexHull ℝ A) (hub : ∀ y ∈ A, y ≤ M) : M ∈ A := by
  rw [mem_convexHull_iff_exists_fintype] at hmem
  obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hz_eq⟩ := hmem
  have hsum_zero : ∑ i : ι, w i * (M - z i) = 0 := by
    have hlin : ∑ i : ι, w i * (M - z i) =
        (∑ i : ι, w i) * M - ∑ i : ι, w i • z i := by
      simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hlin, hw_sum, hz_eq, one_mul, sub_self]
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i * (M - z i) := fun i _ ↦
    mul_nonneg (hw_nn i) (sub_nonneg.mpr (hub _ (hz_mem i)))
  obtain ⟨i₀, _, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw_sum]; exact one_ne_zero)
  have hi₀_zero : w i₀ * (M - z i₀) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero i₀ (Finset.mem_univ i₀)
  have hz_eq_M : z i₀ = M := by
    rcases mul_eq_zero.mp hi₀_zero with hw0 | hsub0
    · exact absurd hw0 hi₀_ne
    · linarith
  exact hz_eq_M ▸ hz_mem i₀

private lemma mem_of_mem_convexHull_of_lowerBound {A : Set ℝ} {m : ℝ}
    (hmem : m ∈ convexHull ℝ A) (hlb : ∀ y ∈ A, m ≤ y) : m ∈ A := by
  rw [mem_convexHull_iff_exists_fintype] at hmem
  obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hz_eq⟩ := hmem
  have hsum_zero : ∑ i : ι, w i * (z i - m) = 0 := by
    have hlin : ∑ i : ι, w i * (z i - m) =
        (∑ i : ι, w i • z i) - (∑ i : ι, w i) * m := by
      simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hlin, hw_sum, hz_eq, one_mul, sub_self]
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i * (z i - m) := fun i _ ↦
    mul_nonneg (hw_nn i) (sub_nonneg.mpr (hlb _ (hz_mem i)))
  obtain ⟨i₀, _, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw_sum]; exact one_ne_zero)
  have hi₀_zero : w i₀ * (z i₀ - m) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero i₀ (Finset.mem_univ i₀)
  have hz_eq_m : z i₀ = m := by
    rcases mul_eq_zero.mp hi₀_zero with hw0 | hsub0
    · exact absurd hw0 hi₀_ne
    · linarith
  exact hz_eq_m ▸ hz_mem i₀

/-- Attainment characterization for `rightGateaux 𝕜 T S` when the real parts of `supportingSet 𝕜 T`
evaluated at `S` equal `convexHull ℝ A`. -/
theorem isGreatest_of_image_eq {T S : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0)
    {A : Set ℝ}
    (himg : (fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (f S)) ''
      supportingSet 𝕜 T = convexHull ℝ A) :
    IsGreatest A (rightGateaux 𝕜 T S) := by
  have hgr := isGreatest_rightGateaux 𝕜 hT S
  have hub : ∀ y ∈ A, y ≤ rightGateaux 𝕜 T S := fun y hy ↦
    hgr.2 (himg ▸ subset_convexHull ℝ A hy)
  exact ⟨mem_of_mem_convexHull_of_upperBound (himg ▸ hgr.1) hub, hub⟩

/-- Attainment characterization for `leftGateaux 𝕜 T S` when the real parts of `supportingSet 𝕜 T`
evaluated at `S` equal `convexHull ℝ A`. -/
theorem isLeast_of_image_eq {T S : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0)
    {A : Set ℝ}
    (himg : (fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (f S)) ''
      supportingSet 𝕜 T = convexHull ℝ A) :
    IsLeast A (leftGateaux 𝕜 T S) := by
  have hle := isLeast_leftGateaux 𝕜 hT S
  have hlb : ∀ y ∈ A, leftGateaux 𝕜 T S ≤ y := fun y hy ↦
    hle.2 (himg ▸ subset_convexHull ℝ A hy)
  exact ⟨mem_of_mem_convexHull_of_lowerBound (himg ▸ hle.1) hlb, hlb⟩

end Gateaux

end

end Papers.arxiv_2507_04700
