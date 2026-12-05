module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2507_07923.Basic
public import Papers.arxiv_2507_07923.RealQuantization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Constrained Quantization on Straight Lines for the Geometric Distribution (`arXiv:2507.07923v2`)

Part 1 of Section 6 of Prabhat Tamrakar, Bismark Bimpong, S. K. Katiyar,
Sayandip Pandit, and Mrinal Kanti Roychowdhury, *"Optimal Sets and Quantization Errors under
Geometric Constraints for Discrete Distributions"* (`arXiv:2507.07923v2`), covering:

- Infinite geometric distribution `μ = ∑_{n=1}^∞ 2^{-n} δ_n` on `ℝ` and `ℝ²`
  (`Note \label{note11}`),
- Orthogonal projection `U : ℝ → L` onto `L : y = m x + c` and global equivalence between
  constrained `n`-point quantization on `L` and unconstrained `n`-mean quantization on `ℝ`
  (`Proposition \label{propim1}`),
- Block/tail distortion decomposition and partition formula `\label{Megha42}`,
- Tail distortion lower bounds and optimal set and quantization error for `n = 1`
  (`Theorem \label{Theo2}(1)`).

Cases `n = 2`, `n = 3`, and `n ≥ 4` (`Theorem \label{Theo2}(2)–(4)`), constrained quantization
dimension `D(μ; L) = 0` (`Theorem \label{Theo3}`), and `Remark \label{remark467}` are formalized
in `Papers/arxiv_2507_07923/GeometricInfiniteOpt.lean`.

## Source correspondence

- `Pbt.tex` (Section 6):
  - `Note \label{note11}`: `geomMeasureℝ`, `geomMeasure`, `geomLine`, `geomProjU`, `geomProjUInv`.
  - `Proposition \label{propim1}` & Equation `\label{Megha42}`:
    `sqDistReal_geomProjU`, `distortionError_geomMeasure_image`,
    `constrainedQuantizationError_geomLine`, `isConstrainedOptimalSet_geomLine_iff`,
    `constrainedQuantizationError_geomLine_partition`.
  - `Theorem \label{Theo2}(1)`:
    `unconstrainedQuantizationError_geomMeasureℝ_one`,
    `isUnconstrainedOptimalSet_geomMeasureℝ_one_iff`,
    `constrainedQuantizationError_geomLine_one`, `isConstrainedOptimalSet_geomLine_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2507_07923

/-! ### 1. Geometric distribution, moments, and line projection -/

/-- Infinite geometric distribution `μ = ∑_{n=1}^∞ 2^{-n} δ_n` on `ℝ`. -/
def geomMeasureℝ : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac ((n : ℝ) + 1)

/-- Definitional equation for `geomMeasureℝ`. -/
theorem geomMeasureℝ_def : geomMeasureℝ =
    Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac ((n : ℝ) + 1) :=
  rfl

/-- Planar pushforward of `geomMeasureℝ` along `toPlane : ℝ → ℝ²`. -/
def geomMeasure : Measure (EuclideanSpace ℝ (Fin 2)) := geomMeasureℝ.map toPlane

/-- Definitional equation for `geomMeasure`. -/
theorem geomMeasure_def : geomMeasure = geomMeasureℝ.map toPlane := rfl

/-- Summability of `n ↦ (1 / 2) ^ (n + 1) * (n + 1) ^ k`. -/
theorem summable_half_pow_succ_mul_pow (k : ℕ) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ k) :=
  ((summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one k (r := (1 / 2 : ℝ)) (by norm_num))).congr
    fun n ↦ by push_cast; ring

/-- Zeroth moment: `∑_{n=0}^∞ 2^{-(n+1)} = 1`. -/
theorem tsum_half_pow_succ : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  have h0 : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  rw [h1, h0]; norm_num

/-- First moment: `∑_{n=0}^∞ 2^{-(n+1)} (n + 1) = 2`. -/
theorem tsum_half_pow_succ_mul_succ :
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) = 2 := by
  have hs1 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) := by
    simpa using summable_half_pow_succ_mul_pow 1
  have hs0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa using summable_half_pow_succ_mul_pow 0
  have hsplit := hs1.tsum_eq_zero_add
  rw [show (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1 + 1) * (((n + 1 : ℕ) : ℝ) + 1)) =
      (1 / 2 : ℝ) * ((∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) +
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) by
      rw [← hs1.tsum_add hs0, ← tsum_mul_left]; exact tsum_congr fun n ↦ by push_cast; ring,
    tsum_half_pow_succ] at hsplit
  norm_num at hsplit; linarith

/-- Second moment: `∑_{n=0}^∞ 2^{-(n+1)} (n + 1)^2 = 6`. -/
theorem tsum_half_pow_succ_mul_succ_sq :
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2 = 6 := by
  have hs2 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2) := by
    simpa using summable_half_pow_succ_mul_pow 2
  have hs1 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) := by
    simpa using summable_half_pow_succ_mul_pow 1
  have hs0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa using summable_half_pow_succ_mul_pow 0
  have hsplit := hs2.tsum_eq_zero_add
  have h2 : 2 * (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) =
      ∑' n : ℕ, 2 * ((1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) := tsum_mul_left.symm
  rw [show (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1 + 1) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) =
      (1 / 2 : ℝ) * ((∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2) +
        2 * (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) +
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) by
      rw [h2, ← hs2.tsum_add (hs1.mul_left 2), ← (hs2.add (hs1.mul_left 2)).tsum_add hs0,
        ← tsum_mul_left]
      exact tsum_congr fun n ↦ by push_cast; ring,
    tsum_half_pow_succ_mul_succ, tsum_half_pow_succ] at hsplit
  norm_num at hsplit; linarith

instance : IsProbabilityMeasure geomMeasureℝ := by
  refine isProbabilityMeasure_iff.2 ?_
  rw [geomMeasureℝ_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (by simpa using summable_half_pow_succ_mul_pow 0), tsum_half_pow_succ, ENNReal.ofReal_one]

instance : IsProbabilityMeasure geomMeasure := by
  refine isProbabilityMeasure_iff.2 ?_
  rw [geomMeasure_def, Measure.map_apply measurable_toPlane MeasurableSet.univ, preimage_univ,
    measure_univ]

/-- `geomMeasure` is supported on the horizontal axis `Set.range toPlane`. -/
theorem geomMeasure_compl_toPlane_eq_zero : geomMeasure (Set.range toPlane)ᶜ = 0 := by
  have hrange : Set.range toPlane = {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 1 = 0} := by
    ext p; exact ⟨by rintro ⟨x, rfl⟩; simp, fun hp ↦ ⟨p.ofLp 0, by rw [← mkPlane_ofLp p, hp]; rfl⟩⟩
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hmeas : MeasurableSet (Set.range toPlane)ᶜ :=
    hrange ▸ (isClosed_eq hcont continuous_const).measurableSet.compl
  rw [geomMeasure_def, Measure.map_apply measurable_toPlane hmeas,
    show toPlane ⁻¹' (Set.range toPlane)ᶜ = ∅ by ext x; simp, measure_empty]

/-- Straight line `L = {(x, y) ∈ ℝ² | y = m x + c}`. -/
def geomLine (m c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | p.ofLp 1 = m * p.ofLp 0 + c}

/-- Definitional equation for `geomLine`. -/
theorem geomLine_def (m c : ℝ) : geomLine m c = {p | p.ofLp 1 = m * p.ofLp 0 + c} := rfl

@[simp, grind =]
theorem mem_geomLine_iff {m c : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ geomLine m c ↔ p.ofLp 1 = m * p.ofLp 0 + c := Iff.rfl

/-- Orthogonal-projection parameterization `U : ℝ → L` onto `geomLine m c`. -/
def geomProjU (m c x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane ((x - c * m) / (1 + m ^ 2)) ((m * x + c) / (1 + m ^ 2))

/-- Definitional equation for `geomProjU`. -/
theorem geomProjU_def (m c x : ℝ) :
    geomProjU m c x = mkPlane ((x - c * m) / (1 + m ^ 2)) ((m * x + c) / (1 + m ^ 2)) := rfl

@[simp, grind =]
theorem geomProjU_ofLp_zero (m c x : ℝ) :
    (geomProjU m c x).ofLp 0 = (x - c * m) / (1 + m ^ 2) := rfl

@[simp, grind =]
theorem geomProjU_ofLp_one (m c x : ℝ) :
    (geomProjU m c x).ofLp 1 = (m * x + c) / (1 + m ^ 2) := rfl

/-- Inverse map `U⁻¹ : L → ℝ` of `geomProjU m c`. -/
def geomProjUInv (m c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p.ofLp 0 * (1 + m ^ 2) + c * m

/-- Definitional equation for `geomProjUInv`. -/
theorem geomProjUInv_def (m c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    geomProjUInv m c p = p.ofLp 0 * (1 + m ^ 2) + c * m := rfl

/-- Every point `geomProjU m c x` lies on `geomLine m c`. -/
theorem geomProjU_mem_geomLine (m c x : ℝ) : geomProjU m c x ∈ geomLine m c := by
  rw [mem_geomLine_iff, geomProjU_ofLp_zero, geomProjU_ofLp_one]
  have hden : 1 + m ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Left-inverse identity `U⁻¹(U(x)) = x`. -/
@[simp, grind =]
theorem geomProjUInv_geomProjU (m c x : ℝ) : geomProjUInv m c (geomProjU m c x) = x := by
  rw [geomProjUInv_def, geomProjU_ofLp_zero]
  have hden : 1 + m ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Right-inverse identity `U(U⁻¹(p)) = p` for `p ∈ geomLine m c`. -/
theorem geomProjU_geomProjUInv {m c : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ geomLine m c) :
    geomProjU m c (geomProjUInv m c p) = p := by
  rw [mem_geomLine_iff] at hp
  have hden : 1 + m ^ 2 ≠ 0 := by positivity
  have h0 : (geomProjU m c (geomProjUInv m c p)).ofLp 0 = p.ofLp 0 := by
    rw [geomProjU_ofLp_zero, geomProjUInv_def]; field_simp [hden]; ring
  have h1 : (geomProjU m c (geomProjUInv m c p)).ofLp 1 = p.ofLp 1 := by
    rw [geomProjU_ofLp_one, geomProjUInv_def, hp]; field_simp [hden]; ring
  conv_rhs => rw [← mkPlane_ofLp p]
  rw [← mkPlane_ofLp (geomProjU m c (geomProjUInv m c p)), h0, h1]

/-- Injectivity of `geomProjU m c`. -/
theorem geomProjU_injective (m c : ℝ) : Function.Injective (geomProjU m c) :=
  fun _ _ h ↦ by simpa using congrArg (geomProjUInv m c) h

@[simp, grind =]
theorem geomProjU_inj (m c x y : ℝ) : geomProjU m c x = geomProjU m c y ↔ x = y :=
  (geomProjU_injective m c).eq_iff

/-! ### 2. Orthogonal decomposition and equivalence (`Proposition \label{propim1}`) -/

/-- Exact Pythagorean decomposition of `sqDistReal i (geomProjU m c x)`. -/
theorem sqDistReal_geomProjU (m c i x : ℝ) :
    sqDistReal i (geomProjU m c x) = ((i - x) ^ 2 + (m * i + c) ^ 2) / (1 + m ^ 2) := by
  rw [geomProjU_def, sqDistReal_mkPlane]
  have hden : 1 + m ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring

private theorem lintegral_ofReal_geomMeasureℝ {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * f ((n : ℝ) + 1))) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂geomMeasureℝ) =
      ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * f ((n : ℝ) + 1)) := by
  rw [geomMeasureℝ_def, lintegral_sum_measure]
  simp_rw [fun n : ℕ ↦ show (∫⁻ x, ENNReal.ofReal (f x) ∂
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac ((n : ℝ) + 1))) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * f ((n : ℝ) + 1)) by
    rw [lintegral_smul_measure, lintegral_dirac' _ hf_meas.ennreal_ofReal, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity)]]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (by positivity) (hf_nonneg _)) hf_sum).symm

/-- Integrability of nonnegative measurable functions with summable geometric series against
`geomMeasureℝ`. -/
theorem integrable_geomMeasureℝ {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * f ((n : ℝ) + 1))) :
    Integrable f geomMeasureℝ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) from
    funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg x)],
    lintegral_ofReal_geomMeasureℝ hf_meas hf_nonneg hf_sum]
  exact ENNReal.ofReal_lt_top

/-- Bochner integral formula against `geomMeasureℝ` for nonnegative measurable functions. -/
theorem integral_geomMeasureℝ {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * f ((n : ℝ) + 1))) :
    ∫ x, f x ∂geomMeasureℝ = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * f ((n : ℝ) + 1) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg) hf_meas.aestronglyMeasurable,
    lintegral_ofReal_geomMeasureℝ hf_meas hf_nonneg hf_sum,
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hf_nonneg _))]

/-- Summability of the distortion series for any nonempty `γ : Finset ℝ`. -/
theorem summable_realDistortion_geomMeasureℝ {γ : Finset ℝ} (hγ : γ.Nonempty) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * γ.inf' hγ (fun t ↦ ((n + 1 : ℝ) - t) ^ 2)) := by
  rcases hγ with ⟨t₀, ht₀⟩
  have hγ' : γ.Nonempty := ⟨t₀, ht₀⟩
  have hs2 : Summable (fun n : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2)) :=
    (summable_half_pow_succ_mul_pow 2).mul_left 2
  have hs0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (2 * t₀ ^ 2)) := by
    simpa only [pow_zero, mul_one] using (summable_half_pow_succ_mul_pow 0).mul_right (2 * t₀ ^ 2)
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (Finset.le_inf' hγ' _ fun _ _ ↦ sq_nonneg _))
    (fun n ↦ ?_) (hs2.add hs0)
  have h1 : γ.inf' hγ' (fun t ↦ ((n + 1 : ℝ) - t) ^ 2) ≤ 2 * ((n : ℝ) + 1) ^ 2 + 2 * t₀ ^ 2 :=
    (Finset.inf'_le _ ht₀).trans (by nlinarith [sq_nonneg ((n : ℝ) + 1 + t₀)])
  nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity]

/-- Series formula for `realDistortionError geomMeasureℝ γ` on a nonempty finite set `γ`. -/
@[simp, grind =]
theorem realDistortionError_geomMeasureℝ_eq_tsum {γ : Finset ℝ} (hγ : γ.Nonempty) :
    realDistortionError geomMeasureℝ (γ : Set ℝ) =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * γ.inf' hγ (fun t ↦ ((n + 1 : ℝ) - t) ^ 2) := by
  rw [realDistortionError_def]
  have hs : Summable (fun n : ℕ ↦
      (1 / 2 : ℝ) ^ (n + 1) * realPointSqDistToSet ((n : ℝ) + 1) (γ : Set ℝ)) :=
    (summable_realDistortion_geomMeasureℝ hγ).congr fun n ↦ by
      rw [realPointSqDistToSet_finset_eq_inf' _ hγ]
  rw [integral_geomMeasureℝ (measurable_realPointSqDistToSet_finset hγ)
    (fun x ↦ realPointSqDistToSet_nonneg x (γ : Set ℝ)) hs]
  exact tsum_congr fun n ↦ by rw [realPointSqDistToSet_finset_eq_inf' _ hγ]

/-- Distortion error of `γ.image (geomProjU m c)` under `geomMeasure`. -/
theorem distortionError_geomMeasure_image (m c : ℝ) {γ : Finset ℝ} (hγ : γ.Nonempty) :
    distortionError geomMeasure
        ((γ.image (geomProjU m c) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      (realDistortionError geomMeasureℝ (γ : Set ℝ) +
        (c ^ 2 + 4 * c * m + 6 * m ^ 2)) / (1 + m ^ 2) := by
  have hβ : (γ.image (geomProjU m c)).Nonempty := hγ.image _
  rw [geomMeasure_def, distortionError_map_toPlane geomMeasureℝ hβ]
  have hpt : ∀ x : ℝ,
      pointSqDistToSet (toPlane x)
          ((γ.image (geomProjU m c) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        (γ.inf' hγ (fun t ↦ (x - t) ^ 2) + (m * x + c) ^ 2) / (1 + m ^ 2) := by
    intro x
    rw [pointSqDistToSet_finset_eq_inf' _ hβ, Finset.inf'_image]
    have hden : 0 < 1 + m ^ 2 := by positivity
    refine le_antisymm ?_ (Finset.le_inf' hγ _ fun t ht ↦ ?_)
    · obtain ⟨t₀, ht₀, hmin⟩ := γ.exists_min_image (fun t ↦ (x - t) ^ 2) hγ
      calc γ.inf' hγ (fun t ↦ sqDist2D (toPlane x) (geomProjU m c t))
          ≤ sqDistReal x (geomProjU m c t₀) := Finset.inf'_le _ ht₀
        _ = ((x - t₀) ^ 2 + (m * x + c) ^ 2) / (1 + m ^ 2) := sqDistReal_geomProjU m c x t₀
        _ = (γ.inf' hγ (fun t ↦ (x - t) ^ 2) + (m * x + c) ^ 2) / (1 + m ^ 2) := by
            rw [le_antisymm (Finset.inf'_le _ ht₀) (Finset.le_inf' hγ _ hmin)]
    · dsimp only [Function.comp_def]
      rw [← sqDistReal_def, sqDistReal_geomProjU m c x t]; gcongr; exact Finset.inf'_le _ ht
  have hpt_fun :
      (fun x : ℝ ↦ pointSqDistToSet (toPlane x)
        ((γ.image (geomProjU m c) : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) =
      fun x : ℝ ↦ (γ.inf' hγ (fun t ↦ (x - t) ^ 2) + (m * x + c) ^ 2) / (1 + m ^ 2) :=
    funext hpt
  rw [hpt_fun]
  have hmeas : Measurable
      (fun x : ℝ ↦ (γ.inf' hγ (fun t ↦ (x - t) ^ 2) + (m * x + c) ^ 2) / (1 + m ^ 2)) :=
    hpt_fun ▸ (measurable_pointSqDistToSet_finset hβ).comp measurable_toPlane
  have hnonneg : ∀ x : ℝ,
      0 ≤ (γ.inf' hγ (fun t ↦ (x - t) ^ 2) + (m * x + c) ^ 2) / (1 + m ^ 2) :=
    fun x ↦ hpt x ▸ pointSqDistToSet_nonneg _ _
  have hs_u := summable_realDistortion_geomMeasureℝ hγ
  have ha := (summable_half_pow_succ_mul_pow 2).mul_left (m ^ 2)
  have hb : Summable (fun n : ℕ ↦ (2 * c * m) * ((1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1))) := by
    simpa using (summable_half_pow_succ_mul_pow 1).mul_left (2 * c * m)
  have hc : Summable (fun n : ℕ ↦ c ^ 2 * (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa using (summable_half_pow_succ_mul_pow 0).mul_left (c ^ 2)
  have hcongr_lin :
      (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (m * ((n : ℝ) + 1) + c) ^ 2) =
      fun n : ℕ ↦ m ^ 2 * ((1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2) +
        (2 * c * m) * ((1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) +
        c ^ 2 * (1 / 2 : ℝ) ^ (n + 1) := funext fun _ ↦ by ring
  have hs_lin := hcongr_lin ▸ (ha.add hb).add hc
  have hs_tot : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) *
      ((γ.inf' hγ (fun t ↦ (((n : ℝ) + 1) - t) ^ 2) +
        (m * ((n : ℝ) + 1) + c) ^ 2) / (1 + m ^ 2))) :=
    ((hs_u.add hs_lin).div_const (1 + m ^ 2)).congr fun _ ↦ by ring
  rw [integral_geomMeasureℝ hmeas hnonneg hs_tot]
  have hsum_lin : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (m * ((n : ℝ) + 1) + c) ^ 2) =
      c ^ 2 + 4 * c * m + 6 * m ^ 2 := by
    rw [hcongr_lin, (ha.add hb).tsum_add hc, ha.tsum_add hb, tsum_mul_left, tsum_mul_left,
      tsum_mul_left, tsum_half_pow_succ_mul_succ_sq, tsum_half_pow_succ_mul_succ,
      tsum_half_pow_succ]; ring
  have hsplit_tot :
      (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
        ((γ.inf' hγ (fun t ↦ (((n : ℝ) + 1) - t) ^ 2) +
          (m * ((n : ℝ) + 1) + c) ^ 2) / (1 + m ^ 2))) =
      ((∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * γ.inf' hγ (fun t ↦ ((n + 1 : ℝ) - t) ^ 2)) +
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (m * ((n : ℝ) + 1) + c) ^ 2) / (1 + m ^ 2) := by
    rw [← hs_u.tsum_add hs_lin, ← tsum_div_const]; exact tsum_congr fun _ ↦ by ring
  rw [hsplit_tot, hsum_lin, realDistortionError_geomMeasureℝ_eq_tsum hγ]

private theorem image_geomProjU_eq_of_subset {m c : ℝ} {β : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ geomLine m c) :
    β = (β.image (geomProjUInv m c)).image (geomProjU m c) := by
  ext p
  refine ⟨fun hp ↦ Finset.mem_image.2 ⟨geomProjUInv m c p,
    Finset.mem_image.2 ⟨p, hp, rfl⟩, geomProjU_geomProjUInv (hsub hp)⟩, fun hp ↦ ?_⟩
  rcases Finset.mem_image.1 hp with ⟨t, ht, rfl⟩
  rcases Finset.mem_image.1 ht with ⟨q, hq, rfl⟩
  simpa [geomProjU_geomProjUInv (hsub hq)] using hq

/-- Exact relation between `constrainedQuantizationError geomMeasure (geomLine m c) n` and
`unconstrainedQuantizationError geomMeasureℝ n`. -/
theorem constrainedQuantizationError_geomLine (m c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    constrainedQuantizationError geomMeasure (geomLine m c) n =
      (unconstrainedQuantizationError geomMeasureℝ n +
        (c ^ 2 + 4 * c * m + 6 * m ^ 2)) / (1 + m ^ 2) := by
  have hden : 0 < 1 + m ^ 2 := by positivity
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hden]
    have hle_u : constrainedQuantizationError geomMeasure (geomLine m c) n * (1 + m ^ 2) -
        (c ^ 2 + 4 * c * m + 6 * m ^ 2) ≤ unconstrainedQuantizationError geomMeasureℝ n := by
      refine le_unconstrainedQuantizationError hn fun γ h1 hle ↦ ?_
      have hγ : γ.Nonempty := Finset.card_pos.1 (by omega)
      have hsub : ((γ.image (geomProjU m c) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          geomLine m c := by
        rintro p hp
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hp) with ⟨t, _, rfl⟩
        exact geomProjU_mem_geomLine m c t
      have hcard_eq : (γ.image (geomProjU m c)).card = γ.card :=
        Finset.card_image_of_injective _ (geomProjU_injective m c)
      have hq := constrainedQuantizationError_le (μ := geomMeasure) hsub
        (hcard_eq.symm ▸ h1) (hcard_eq.symm ▸ hle)
      rw [distortionError_geomMeasure_image m c hγ, le_div_iff₀ hden] at hq
      linarith
    linarith
  · refine le_constrainedQuantizationError ⟨geomProjU m c 0, geomProjU_mem_geomLine m c 0⟩ hn
      fun β hsub h1 hle ↦ ?_
    set γ : Finset ℝ := β.image (geomProjUInv m c)
    have hγ1 : 1 ≤ γ.card := Finset.card_pos.2 ((Finset.card_pos.1 (by omega)).image _)
    have hγ_ne : γ.Nonempty := Finset.card_pos.1 (by omega)
    conv_rhs => rw [image_geomProjU_eq_of_subset hsub]
    rw [distortionError_geomMeasure_image m c hγ_ne]
    gcongr
    exact unconstrainedQuantizationError_le hγ1 (Finset.card_image_le.trans hle)

/-- Equivalence between constrained optimal `n`-point sets on `geomLine m c` and unconstrained
optimal `n`-mean sets for `geomMeasureℝ` on `ℝ`. -/
theorem isConstrainedOptimalSet_geomLine_iff (m c : ℝ) (n : ℕ)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet geomMeasure (geomLine m c) n β ↔
      ∃ γ : Finset ℝ, IsUnconstrainedOptimalSet geomMeasureℝ n γ ∧
        β = γ.image (geomProjU m c) := by
  have hvor : ∀ (γ : Finset ℝ) (t : ℝ),
      geomMeasure (Metric.openVoronoiCell
          ((γ.image (geomProjU m c) : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))
          (geomProjU m c t)) =
        geomMeasureℝ (Metric.openVoronoiCell (γ : Set ℝ) t) := by
    intro γ t
    have hmeas : MeasurableSet (Metric.openVoronoiCell
        ((γ.image (geomProjU m c) : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))
        (geomProjU m c t)) :=
      (Metric.isOpen_openVoronoiCell_of_finite (γ.image (geomProjU m c)).finite_toSet
        (geomProjU m c t)).measurableSet
    rw [geomMeasure_def, Measure.map_apply measurable_toPlane hmeas]
    congr 1; ext x
    simp only [mem_preimage, mem_openVoronoiCell_iff_sqDist2D, Finset.mem_coe,
      Finset.mem_image, forall_exists_index, and_imp, mem_openVoronoiCell_real_iff_sq]
    have hden : 0 < 1 + m ^ 2 := by positivity
    constructor
    · intro h s hs hne
      have hlt := h (geomProjU m c s) s hs rfl ((geomProjU_injective m c).ne hne)
      change sqDistReal x (geomProjU m c t) < sqDistReal x (geomProjU m c s) at hlt
      rw [sqDistReal_geomProjU, sqDistReal_geomProjU, div_lt_div_iff_of_pos_right hden] at hlt
      linarith
    · rintro h d s hs rfl hne
      change sqDistReal x (geomProjU m c t) < sqDistReal x (geomProjU m c s)
      rw [sqDistReal_geomProjU, sqDistReal_geomProjU, div_lt_div_iff_of_pos_right hden]
      linarith [h s hs (fun heq ↦ hne (heq ▸ rfl))]
  constructor
  · rintro ⟨hsub, hn, hcard, hq, hess⟩
    set γ : Finset ℝ := β.image (geomProjUInv m c)
    have hβ_eq := image_geomProjU_eq_of_subset hsub
    have hγ_card : γ.card = n := by
      rw [← hcard, hβ_eq, Finset.card_image_of_injective _ (geomProjU_injective m c)]
    have hγ_ne : γ.Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨γ, ⟨hn, hγ_card, ?_, fun t ht ↦ ?_⟩, hβ_eq⟩
    · rw [hβ_eq, distortionError_geomMeasure_image m c hγ_ne,
        constrainedQuantizationError_geomLine m c hn] at hq
      have hden : (1 + m ^ 2 : ℝ) ≠ 0 := by positivity
      linarith [mul_right_cancel₀ (inv_ne_zero hden) hq]
    · have hmem : geomProjU m c t ∈ β := hβ_eq ▸ Finset.mem_image_of_mem _ ht
      have hhess := hess (geomProjU m c t) hmem
      rwa [← hvor γ t, ← hβ_eq]
  · rintro ⟨γ, ⟨hn, hcard, hq, hess⟩, rfl⟩
    have hγ_ne : γ.Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨?_, hn, ?_, ?_, ?_⟩
    · rintro p hp
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hp) with ⟨t, _, rfl⟩
      exact geomProjU_mem_geomLine m c t
    · rw [Finset.card_image_of_injective _ (geomProjU_injective m c), hcard]
    · rw [distortionError_geomMeasure_image m c hγ_ne,
        constrainedQuantizationError_geomLine m c hn, hq]
    · rintro b hb
      rcases Finset.mem_image.1 hb with ⟨t, ht, rfl⟩
      rw [hvor γ t]; exact hess t ht

/-! ### 3. Block/tail quantities and partition formula -/

/-- Tail weight `∑_{j=0}^∞ 2^{-(j+k)} = ∑_{n=k}^∞ 2^{-n}`. -/
def geomTailWeight (k : ℕ) : ℝ := ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k)

/-- Definitional equation for `geomTailWeight`. -/
theorem geomTailWeight_def (k : ℕ) :
    geomTailWeight k = ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) := rfl

/-- Tail conditional expectation `Av[k, ∞) = (∑_{n=k}^∞ 2^{-n} n) / (∑_{n=k}^∞ 2^{-n})`. -/
def geomTailAv (k : ℕ) : ℝ :=
  (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) * ((j + k : ℕ) : ℝ)) / geomTailWeight k

/-- Definitional equation for `geomTailAv`. -/
theorem geomTailAv_def (k : ℕ) :
    geomTailAv k = (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) * ((j + k : ℕ) : ℝ)) / geomTailWeight k :=
  rfl

/-- Tail conditional variance `Er[k, ∞) = ∑_{n=k}^∞ 2^{-n} (n - Av[k, ∞))^2`. -/
def geomTailEr (k : ℕ) : ℝ :=
  ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) * (((j + k : ℕ) : ℝ) - geomTailAv k) ^ 2

/-- Definitional equation for `geomTailEr`. -/
theorem geomTailEr_def (k : ℕ) :
    geomTailEr k = ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) * (((j + k : ℕ) : ℝ) - geomTailAv k) ^ 2 :=
  rfl

/-- Weight `∑_{n=a}^b 2^{-n}` of the integer interval `[a, b]`. -/
def geomBlockWeight (a b : ℕ) : ℝ := ∑ n ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ n

/-- Definitional equation for `geomBlockWeight`. -/
theorem geomBlockWeight_def (a b : ℕ) :
    geomBlockWeight a b = ∑ n ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ n := rfl

/-- Conditional expectation `Av[a, b]` on the integer interval `[a, b]`. -/
def geomBlockAv (a b : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ n * (n : ℝ)) / geomBlockWeight a b

/-- Definitional equation for `geomBlockAv`. -/
theorem geomBlockAv_def (a b : ℕ) :
    geomBlockAv a b = (∑ n ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ n * (n : ℝ)) / geomBlockWeight a b :=
  rfl

/-- Conditional variance `Er[a, b] = ∑_{n=a}^b 2^{-n} (n - Av[a, b])^2` on `[a, b]`. -/
def geomBlockEr (a b : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ n * ((n : ℝ) - geomBlockAv a b) ^ 2

/-- Definitional equation for `geomBlockEr`. -/
theorem geomBlockEr_def (a b : ℕ) :
    geomBlockEr a b = ∑ n ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ n * ((n : ℝ) - geomBlockAv a b) ^ 2 :=
  rfl

private theorem tsum_half_pow_add (k : ℕ) :
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + k + 1) = (1 / 2 : ℝ) ^ k := by
  rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + k + 1)) =
    fun n : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n + 1) from funext fun _ ↦ by ring,
    tsum_mul_left, tsum_half_pow_succ, mul_one]

private theorem tsum_half_pow_add_mul (k : ℕ) :
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + k + 1) * ((n + k : ℝ) + 1) = (1 / 2 : ℝ) ^ k * ((k : ℝ) + 2) := by
  have hs1 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1))) := by
    simpa using (summable_half_pow_succ_mul_pow 1).mul_left ((1 / 2 : ℝ) ^ k)
  have hs0 : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ k * (k : ℝ)) * (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa using (summable_half_pow_succ_mul_pow 0).mul_left ((1 / 2 : ℝ) ^ k * (k : ℝ))
  rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + k + 1) * ((n + k : ℝ) + 1)) =
      fun n : ℕ ↦ (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) +
        ((1 / 2 : ℝ) ^ k * (k : ℝ)) * (1 / 2 : ℝ) ^ (n + 1) from funext fun _ ↦ by ring,
    hs1.tsum_add hs0, tsum_mul_left, tsum_mul_left, tsum_half_pow_succ_mul_succ,
    tsum_half_pow_succ]
  ring

/-- Shifted tail second moment `∑_{n=0}^∞ 2^{-(n+k+1)} (n + k + 1 - t)^2`. -/
theorem tsum_half_pow_add_sq_sub (k : ℕ) (t : ℝ) :
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + k + 1) * ((n + k : ℝ) + 1 - t) ^ 2 =
      (1 / 2 : ℝ) ^ k * (2 + ((k : ℝ) + 2 - t) ^ 2) := by
  have hs2 := (summable_half_pow_succ_mul_pow 2).mul_left ((1 / 2 : ℝ) ^ k)
  have hs1 : Summable (fun n : ℕ ↦
      ((1 / 2 : ℝ) ^ k * (2 * ((k : ℝ) - t))) * ((1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1))) := by
    simpa using (summable_half_pow_succ_mul_pow 1).mul_left ((1 / 2 : ℝ) ^ k * (2 * ((k : ℝ) - t)))
  have hs0 : Summable (fun n : ℕ ↦
      ((1 / 2 : ℝ) ^ k * ((k : ℝ) - t) ^ 2) * (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa using (summable_half_pow_succ_mul_pow 0).mul_left ((1 / 2 : ℝ) ^ k * ((k : ℝ) - t) ^ 2)
  rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + k + 1) * ((n + k : ℝ) + 1 - t) ^ 2) =
      fun n : ℕ ↦ (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2) +
        ((1 / 2 : ℝ) ^ k * (2 * ((k : ℝ) - t))) * ((1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) +
        ((1 / 2 : ℝ) ^ k * ((k : ℝ) - t) ^ 2) * (1 / 2 : ℝ) ^ (n + 1) from funext fun _ ↦ by ring,
    (hs2.add hs1).tsum_add hs0, hs2.tsum_add hs1, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_half_pow_succ_mul_succ_sq, tsum_half_pow_succ_mul_succ, tsum_half_pow_succ]
  ring

/-- Closed-form evaluation `geomTailWeight k = (1 / 2) ^ (k - 1)` for `k ≥ 1`. -/
theorem geomTailWeight_eq {k : ℕ} (hk : 1 ≤ k) :
    geomTailWeight k = (1 / 2 : ℝ) ^ (k - 1) := by
  rw [geomTailWeight_def, show (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k)) =
      fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (k - 1) + 1) from funext fun j ↦ by congr 1; omega,
    tsum_half_pow_add]

/-- Closed-form evaluation `geomTailAv k = k + 1` for `k ≥ 1`. -/
theorem geomTailAv_eq {k : ℕ} (hk : 1 ≤ k) :
    geomTailAv k = (k : ℝ) + 1 := by
  have h1 : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * ((j + k : ℕ) : ℝ)) =
      fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (k - 1) + 1) * ((j + (k - 1 : ℕ) : ℝ) + 1) := by
    ext j; rw [show j + k = j + (k - 1) + 1 by omega]; push_cast; ring
  have hw_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k - 1) := by positivity
  rw [geomTailAv_def, geomTailWeight_eq hk, h1, tsum_half_pow_add_mul,
    show ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 by exact_mod_cast (by omega : k - 1 + 2 = k + 1),
    mul_div_cancel_left₀ _ hw_pos.ne']

/-- Closed-form evaluation `geomTailEr k = (1 / 2) ^ (k - 1) * 2` for `k ≥ 1`. -/
theorem geomTailEr_eq {k : ℕ} (hk : 1 ≤ k) :
    geomTailEr k = (1 / 2 : ℝ) ^ (k - 1) * 2 := by
  have h1 : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * (((j + k : ℕ) : ℝ) - geomTailAv k) ^ 2) =
      fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (k - 1) + 1) *
        ((j + (k - 1 : ℕ) : ℝ) + 1 - ((k : ℝ) + 1)) ^ 2 := by
    ext j; rw [geomTailAv_eq hk, show j + k = j + (k - 1) + 1 by omega]; push_cast; ring
  rw [geomTailEr_def, h1, tsum_half_pow_add_sq_sub,
    show ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 by exact_mod_cast (by omega : k - 1 + 2 = k + 1)]
  ring

private theorem sum_Icc_eq_tsum_sub {g : ℕ → ℝ} (hg : Summable (fun i : ℕ ↦ g (i + 1)))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ i ∈ Finset.Icc a b, g i) = (∑' i : ℕ, g (i + a)) - ∑' i : ℕ, g (i + (b + 1)) := by
  have himg : Finset.Icc a b = (Finset.range (b + 1 - a)).image (fun i ↦ i + a) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - a, by omega, by omega⟩, fun ⟨y, hy, hx⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega)]
  have hsplit := (((summable_nat_add_iff (a - 1)).2 hg).congr fun i ↦ by
    rw [show i + (a - 1) + 1 = i + a by omega]).sum_add_tsum_nat_add (b + 1 - a)
  rw [show (fun i : ℕ ↦ g (i + (b + 1 - a) + a)) = fun i : ℕ ↦ g (i + (b + 1)) from
    funext fun i ↦ by rw [show i + (b + 1 - a) + a = i + (b + 1) by omega]] at hsplit
  linarith

private theorem sum_partition_blocks (g : ℕ → ℝ) (hg : Summable (fun i : ℕ ↦ g (i + 1))) :
    ∀ (k : ℕ) (q : Fin (k + 1) → ℕ), q 0 = 1 → (∀ j : Fin k, q j.castSucc < q j.succ) →
      (∑ j : Fin k, ∑ i ∈ Finset.Icc (q j.castSucc) (q j.succ - 1), g i) +
        (∑' i : ℕ, g (i + q (Fin.last k))) = ∑' i : ℕ, g (i + 1) := by
  have htel : ∀ (tailG : ℕ → ℝ) (k : ℕ) (q : Fin (k + 1) → ℕ),
      (∑ j : Fin k, (tailG (q j.castSucc) - tailG (q j.succ))) +
        tailG (q (Fin.last k)) = tailG (q 0) := by
    intro tailG k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q; rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun j ↦ q j.castSucc)
      change (∑ j : Fin k, (tailG (q j.castSucc.castSucc) - tailG (q j.castSucc.succ))) +
        tailG (q (Fin.last k).castSucc) = tailG (q 0) at h1
      change (∑ j : Fin k, (tailG (q j.castSucc.castSucc) - tailG (q j.castSucc.succ))) +
        (tailG (q (Fin.last k).castSucc) - tailG (q (Fin.last k).succ)) +
        tailG (q (Fin.last (k + 1))) = tailG (q 0)
      have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
      rw [hlast]; linarith
  intro k q hq0 hq_mono
  have hq_ge : ∀ j : Fin (k + 1), 1 ≤ q j :=
    Fin.induction (by rw [hq0]) fun j ih ↦ Nat.le_of_lt (ih.trans_lt (hq_mono j))
  have hterm : ∀ j : Fin k,
      (∑ i ∈ Finset.Icc (q j.castSucc) (q j.succ - 1), g i) =
      (∑' i : ℕ, g (i + q j.castSucc)) - ∑' i : ℕ, g (i + q j.succ) := fun j ↦ by
    have hj1 := hq_ge j.castSucc; have hj2 := hq_ge j.succ; have hlt := hq_mono j
    rw [sum_Icc_eq_tsum_sub hg hj1 (by omega), show q j.succ - 1 + 1 = q j.succ by omega]
  simp_rw [hterm]
  simpa [hq0] using htel (fun m ↦ ∑' i : ℕ, g (i + m)) k q

private theorem geomTail_zpow {u : ℕ} (hu : 1 ≤ u) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + u)) = (2 : ℝ) ^ (1 - (u : ℤ)) := by
  rw [show (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + u)) =
      fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + (u - 1) + 1) from funext fun i ↦ by congr 1; omega,
    tsum_half_pow_add, show (1 - (u : ℤ)) = -((u - 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, one_div, ← inv_pow]

private theorem geomTail_moment1 {u : ℕ} (hu : 1 ≤ u) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + u) * ((i + u : ℕ) : ℝ)) =
      geomTailAv u * (2 : ℝ) ^ (1 - (u : ℤ)) := by
  have h1 : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + u) * ((i + u : ℕ) : ℝ)) =
      fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + (u - 1) + 1) * ((i + (u - 1 : ℕ) : ℝ) + 1) := by
    ext i; rw [show i + u = i + (u - 1) + 1 by omega]; push_cast; ring
  have hz : (1 / 2 : ℝ) ^ (u - 1) = (2 : ℝ) ^ (1 - (u : ℤ)) := by
    rw [show (1 - (u : ℤ)) = -((u - 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, one_div, ← inv_pow]
  rw [h1, tsum_half_pow_add_mul, geomTailAv_eq hu,
    show ((u - 1 : ℕ) : ℝ) + 2 = (u : ℝ) + 1 by exact_mod_cast (by omega : u - 1 + 2 = u + 1),
    hz, mul_comm]

private theorem geomTail_moment2 {u : ℕ} (hu : 1 ≤ u) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + u) * ((i + u : ℕ) : ℝ) ^ 2) =
      geomTailEr u + geomTailAv u ^ 2 * (2 : ℝ) ^ (1 - (u : ℤ)) := by
  have hs_w : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
    simpa using summable_half_pow_succ_mul_pow 0
  have hs_m1 : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) * ((i + 1 : ℕ) : ℝ)) := by
    simpa using summable_half_pow_succ_mul_pow 1
  have h1 : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + u) * ((i + u : ℕ) : ℝ) ^ 2) =
      fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + (u - 1) + 1) *
        ((i + (u - 1 : ℕ) : ℝ) + 1 - geomTailAv u) ^ 2 +
      (2 * geomTailAv u) * ((1 / 2 : ℝ) ^ (i + u) * ((i + u : ℕ) : ℝ)) -
      geomTailAv u ^ 2 * (1 / 2 : ℝ) ^ (i + u) := by
    ext i; rw [show i + u = i + (u - 1) + 1 by omega]; push_cast; ring
  have h_er : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (u - 1) + 1) *
      ((i + (u - 1 : ℕ) : ℝ) + 1 - geomTailAv u) ^ 2) = geomTailEr u := by
    rw [tsum_half_pow_add_sq_sub, geomTailAv_eq hu, geomTailEr_eq hu,
      show ((u - 1 : ℕ) : ℝ) + 2 = (u : ℝ) + 1 by exact_mod_cast (by omega : u - 1 + 2 = u + 1)]
    ring
  have hs_a : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + (u - 1) + 1) *
      ((i + (u - 1 : ℕ) : ℝ) + 1 - geomTailAv u) ^ 2) := by
    have h2 := (summable_half_pow_succ_mul_pow 2).mul_left ((1 / 2 : ℝ) ^ (u - 1))
    have h1' : Summable (fun i : ℕ ↦ ((1 / 2 : ℝ) ^ (u - 1) *
        (2 * ((u - 1 : ℕ) - geomTailAv u))) * ((1 / 2 : ℝ) ^ (i + 1) * ((i : ℝ) + 1))) := by
      simpa using (summable_half_pow_succ_mul_pow 1).mul_left
        ((1 / 2 : ℝ) ^ (u - 1) * (2 * ((u - 1 : ℕ) - geomTailAv u)))
    have h0' : Summable (fun i : ℕ ↦ ((1 / 2 : ℝ) ^ (u - 1) *
        ((u - 1 : ℕ) - geomTailAv u) ^ 2) * (1 / 2 : ℝ) ^ (i + 1)) := by
      simpa using (summable_half_pow_succ_mul_pow 0).mul_left
        ((1 / 2 : ℝ) ^ (u - 1) * ((u - 1 : ℕ) - geomTailAv u) ^ 2)
    exact ((h2.add h1').add h0').congr fun _ ↦ by ring
  have hs_b : Summable (fun i : ℕ ↦ (2 * geomTailAv u) *
      ((1 / 2 : ℝ) ^ (i + u) * ((i + u : ℕ) : ℝ))) := by
    refine (((summable_nat_add_iff (u - 1)).2 hs_m1).congr fun i ↦ ?_).mul_left _
    have hi : i + (u - 1) + 1 = i + u := by omega
    exact congrArg₂ (fun a b ↦ (1 / 2 : ℝ) ^ a * (b : ℝ)) hi (congrArg Nat.cast hi)
  have hs_c : Summable (fun i : ℕ ↦ geomTailAv u ^ 2 * (1 / 2 : ℝ) ^ (i + u)) :=
    (((summable_nat_add_iff (u - 1)).2 hs_w).congr fun i ↦ by
      rw [show i + (u - 1) + 1 = i + u by omega]).mul_left _
  rw [h1, (hs_a.add hs_b).tsum_sub hs_c, hs_a.tsum_add hs_b, tsum_mul_left, tsum_mul_left,
    h_er, geomTail_moment1 hu, geomTail_zpow hu]
  ring

/-- Partition-based constrained quantization error formula for any ordered `(k + 1)`-block
partition `q` of `[1, ∞)` whose conditional expectations attain
`unconstrainedQuantizationError geomMeasureℝ (k + 1)`. -/
theorem constrainedQuantizationError_geomLine_partition (m c : ℝ) {k : ℕ}
    (q : Fin (k + 1) → ℕ) (hq0 : q 0 = 1) (hq_mono : ∀ j : Fin k, q j.castSucc < q j.succ)
    (hopt : unconstrainedQuantizationError geomMeasureℝ (k + 1) =
      (∑ j : Fin k, geomBlockEr (q j.castSucc) (q j.succ - 1)) +
        geomTailEr (q (Fin.last k))) :
    constrainedQuantizationError geomMeasure (geomLine m c) (k + 1) =
      unconstrainedQuantizationError geomMeasureℝ (k + 1) +
        (1 / (1 + m ^ 2)) *
          ((∑ j : Fin k,
              (m * geomBlockAv (q j.castSucc) (q j.succ - 1) + c) ^ 2 *
                ((2 : ℝ) ^ (1 - (q j.castSucc : ℤ)) -
                  (2 : ℝ) ^ (-((q j.succ - 1 : ℕ) : ℤ)))) +
            (m * geomTailAv (q (Fin.last k)) + c) ^ 2 *
              (2 : ℝ) ^ (1 - (q (Fin.last k) : ℤ))) := by
  have hq_ge : ∀ j : Fin (k + 1), 1 ≤ q j :=
    Fin.induction (by rw [hq0]) fun j ih ↦ Nat.le_of_lt (ih.trans_lt (hq_mono j))
  have hs_w : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
    simpa using summable_half_pow_succ_mul_pow 0
  have hs_m1 : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) * ((i + 1 : ℕ) : ℝ)) := by
    simpa using summable_half_pow_succ_mul_pow 1
  have hs_m2 : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) * ((i + 1 : ℕ) : ℝ) ^ 2) := by
    simpa using summable_half_pow_succ_mul_pow 2
  have hbw_pos : ∀ a b : ℕ, a ≤ b → 0 < geomBlockWeight a b := fun a b hab ↦
    Finset.sum_pos (fun _ _ ↦ by positivity) ⟨a, Finset.left_mem_Icc.2 hab⟩
  have hbw_zpow : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      geomBlockWeight a b = (2 : ℝ) ^ (1 - (a : ℤ)) - (2 : ℝ) ^ (-(b : ℤ)) := fun a b ha hab ↦ by
    rw [geomBlockWeight_def, sum_Icc_eq_tsum_sub hs_w ha hab, geomTail_zpow ha,
      geomTail_zpow (by omega), show (1 : ℤ) - ((b + 1 : ℕ) : ℤ) = -(b : ℤ) by omega]
  set wt : Fin k → ℝ := fun j ↦
    (2 : ℝ) ^ (1 - (q j.castSucc : ℤ)) - (2 : ℝ) ^ (-((q j.succ - 1 : ℕ) : ℤ))
  set av : Fin k → ℝ := fun j ↦ geomBlockAv (q j.castSucc) (q j.succ - 1)
  set er : Fin k → ℝ := fun j ↦ geomBlockEr (q j.castSucc) (q j.succ - 1)
  set wLast : ℝ := (2 : ℝ) ^ (1 - (q (Fin.last k) : ℤ))
  set avLast : ℝ := geomTailAv (q (Fin.last k))
  set erLast : ℝ := geomTailEr (q (Fin.last k))
  have hsum_w : (∑ j : Fin k, wt j) + wLast = 1 := by
    have h1 : ∀ j : Fin k, wt j =
        ∑ i ∈ Finset.Icc (q j.castSucc) (q j.succ - 1), (1 / 2 : ℝ) ^ i := fun j ↦
      (hbw_zpow _ _ (hq_ge j.castSucc) (by have := hq_mono j; omega)).symm
    simp_rw [h1, wLast, ← geomTail_zpow (hq_ge (Fin.last k))]
    exact (sum_partition_blocks (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) hs_w k q hq0 hq_mono).trans
      tsum_half_pow_succ
  have hsum_m1 : (∑ j : Fin k, av j * wt j) + avLast * wLast = 2 := by
    have h1 : ∀ j : Fin k, av j * wt j =
        ∑ i ∈ Finset.Icc (q j.castSucc) (q j.succ - 1), (1 / 2 : ℝ) ^ i * (i : ℝ) := fun j ↦ by
      have hle : q j.castSucc ≤ q j.succ - 1 := by have := hq_mono j; omega
      have hbwj : geomBlockWeight (q j.castSucc) (q j.succ - 1) = wt j :=
        hbw_zpow _ _ (hq_ge j.castSucc) hle
      dsimp only [av]
      rw [← hbwj, geomBlockAv_def, div_mul_cancel₀ _ (hbw_pos _ _ hle).ne']
    simp_rw [h1, avLast, wLast, ← geomTail_moment1 (hq_ge (Fin.last k))]
    have hrhs : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * ((i + 1 : ℕ) : ℝ)) = 2 := by
      simpa only [Nat.cast_add, Nat.cast_one] using tsum_half_pow_succ_mul_succ
    exact (sum_partition_blocks (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * (i : ℝ))
      hs_m1 k q hq0 hq_mono).trans hrhs
  have hsum_m2 : ((∑ j : Fin k, er j) + erLast) +
      ((∑ j : Fin k, av j ^ 2 * wt j) + avLast ^ 2 * wLast) = 6 := by
    have h1 : ∀ j : Fin k, er j + av j ^ 2 * wt j =
        ∑ i ∈ Finset.Icc (q j.castSucc) (q j.succ - 1), (1 / 2 : ℝ) ^ i * (i : ℝ) ^ 2 := fun j ↦ by
      have hle : q j.castSucc ≤ q j.succ - 1 := by have := hq_mono j; omega
      have hpa := sum_weighted_sq_sub_eq (Finset.Icc (q j.castSucc) (q j.succ - 1))
        (fun i ↦ (1 / 2 : ℝ) ^ i) (fun i ↦ (i : ℝ)) (hbw_pos _ _ hle).ne' 0
      change (∑ i ∈ Finset.Icc (q j.castSucc) (q j.succ - 1),
        (1 / 2 : ℝ) ^ i * ((i : ℝ) - 0) ^ 2) =
        er j + geomBlockWeight (q j.castSucc) (q j.succ - 1) * (av j - 0) ^ 2 at hpa
      have hbwj : geomBlockWeight (q j.castSucc) (q j.succ - 1) = wt j :=
        hbw_zpow _ _ (hq_ge j.castSucc) hle
      have h0 : (∑ i ∈ Finset.Icc (q j.castSucc) (q j.succ - 1),
          (1 / 2 : ℝ) ^ i * ((i : ℝ) - 0) ^ 2) =
          ∑ i ∈ Finset.Icc (q j.castSucc) (q j.succ - 1), (1 / 2 : ℝ) ^ i * (i : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hbwj] at hpa; linarith
    have hadd : (∑ j : Fin k, er j) + (∑ j : Fin k, av j ^ 2 * wt j) =
        ∑ j : Fin k, (er j + av j ^ 2 * wt j) := Finset.sum_add_distrib.symm
    have hrhs : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * ((i + 1 : ℕ) : ℝ) ^ 2) = 6 := by
      simpa only [Nat.cast_add, Nat.cast_one] using tsum_half_pow_succ_mul_succ_sq
    have hsb : (∑ j : Fin k, (er j + av j ^ 2 * wt j)) + (erLast + avLast ^ 2 * wLast) = 6 := by
      simp_rw [h1, erLast, avLast, wLast, ← geomTail_moment2 (hq_ge (Fin.last k))]
      exact (sum_partition_blocks (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * (i : ℝ) ^ 2)
        hs_m2 k q hq0 hq_mono).trans hrhs
    linarith
  rw [constrainedQuantizationError_geomLine m c (by omega)]
  set Q := (∑ j : Fin k, er j) + erLast
  have hQ : unconstrainedQuantizationError geomMeasureℝ (k + 1) = Q := hopt
  rw [hQ]
  have hexp :
      ((∑ j : Fin k, (m * av j + c) ^ 2 * wt j) + (m * avLast + c) ^ 2 * wLast) =
      m ^ 2 * ((∑ j : Fin k, av j ^ 2 * wt j) + avLast ^ 2 * wLast) +
      2 * c * m * ((∑ j : Fin k, av j * wt j) + avLast * wLast) +
      c ^ 2 * ((∑ j : Fin k, wt j) + wLast) := by
    have h1 : ∀ j : Fin k, (m * av j + c) ^ 2 * wt j =
        m ^ 2 * (av j ^ 2 * wt j) + 2 * c * m * (av j * wt j) + c ^ 2 * wt j := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hexp, hsum_w, hsum_m1, show
    ((∑ j : Fin k, av j ^ 2 * wt j) + avLast ^ 2 * wLast) = 6 - Q by linarith [hsum_m2]]
  have hden : 1 + m ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring

/-! ### 4. Tail distortion lower bounds and `n = 1, 2` (`Theorem \label{Theo2}(1)–(2)`) -/

/-- Total weight `∑_{j=0}^{m-1} 2^{-(j+1)}` of a unit block of length `m`. -/
def unitBlockWeight (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1)

/-- Definitional equation for `unitBlockWeight`. -/
theorem unitBlockWeight_def (m : ℕ) :
    unitBlockWeight m = ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) := rfl

/-- Conditional mean of a unit block of length `m`. -/
def unitBlockAv (m : ℕ) : ℝ :=
  (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1)) / unitBlockWeight m

/-- Definitional equation for `unitBlockAv`. -/
theorem unitBlockAv_def (m : ℕ) :
    unitBlockAv m =
      (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1)) / unitBlockWeight m := rfl

/-- Conditional variance of a unit block of length `m`. -/
def unitBlockEr (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) * (((j : ℝ) + 1) - unitBlockAv m) ^ 2

/-- Definitional equation for `unitBlockEr`. -/
theorem unitBlockEr_def (m : ℕ) :
    unitBlockEr m =
      ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) * (((j : ℝ) + 1) - unitBlockAv m) ^ 2 := rfl

/-- Positivity of `unitBlockWeight m` for `m ≥ 1`. -/
theorem unitBlockWeight_pos {m : ℕ} (hm : 1 ≤ m) : 0 < unitBlockWeight m :=
  Finset.sum_pos (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.2 hm⟩

private theorem sum_range_sq_sub_eq (k m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + k + 1) * ((j + k : ℝ) + 1 - t) ^ 2) =
      (1 / 2 : ℝ) ^ k *
        (unitBlockEr m + unitBlockWeight m * ((k : ℝ) + unitBlockAv m - t) ^ 2) := by
  have h1 : (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + k + 1) * ((j + k : ℝ) + 1 - t) ^ 2) =
      (1 / 2 : ℝ) ^ k *
        ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) * (((j : ℝ) + 1) - (t - (k : ℝ))) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpa := sum_weighted_sq_sub_eq (Finset.range m) (fun j ↦ (1 / 2 : ℝ) ^ (j + 1))
    (fun j ↦ (j : ℝ) + 1) (unitBlockWeight_pos hm).ne' (t - (k : ℝ))
  change (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) * (((j : ℝ) + 1) - (t - (k : ℝ))) ^ 2) =
    unitBlockEr m + unitBlockWeight m * (unitBlockAv m - (t - (k : ℝ))) ^ 2 at hpa
  rw [h1, hpa]; ring

/-- Monotonicity of `unitBlockEr` in block length. -/
theorem unitBlockEr_le_of_le {a m : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) :
    unitBlockEr a ≤ unitBlockEr m := by
  have hle : ∑ j ∈ Finset.range a, (1 / 2 : ℝ) ^ (j + 1) * (((j : ℝ) + 1) - unitBlockAv m) ^ 2 ≤
      unitBlockEr m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ham) fun _ _ _ ↦ by positivity
  have hpa := sum_weighted_sq_sub_eq (Finset.range a) (fun j ↦ (1 / 2 : ℝ) ^ (j + 1))
    (fun j ↦ (j : ℝ) + 1) (unitBlockWeight_pos ha).ne' (unitBlockAv m)
  change (∑ j ∈ Finset.range a, (1 / 2 : ℝ) ^ (j + 1) * (((j : ℝ) + 1) - unitBlockAv m) ^ 2) =
    unitBlockEr a + unitBlockWeight a * (unitBlockAv a - unitBlockAv m) ^ 2 at hpa
  nlinarith [unitBlockWeight_pos ha, sq_nonneg (unitBlockAv a - unitBlockAv m)]

/-- Exact value `unitBlockEr 1 = 0`. -/
theorem unitBlockEr_one : unitBlockEr 1 = 0 := by simp [unitBlockEr, unitBlockAv, unitBlockWeight]

/-- Exact value `unitBlockAv 1 = 1`. -/
theorem unitBlockAv_one : unitBlockAv 1 = 1 := by simp [unitBlockAv, unitBlockWeight]

/-- Exact value `unitBlockEr 2 = 1 / 6`. -/
theorem unitBlockEr_two : unitBlockEr 2 = 1 / 6 := by
  simp [unitBlockEr, unitBlockAv, unitBlockWeight, Finset.sum_range_succ]; norm_num

/-- Exact value `unitBlockAv 2 = 4 / 3`. -/
theorem unitBlockAv_two : unitBlockAv 2 = 4 / 3 := by
  simp [unitBlockAv, unitBlockWeight, Finset.sum_range_succ]; norm_num

/-- Exact value `unitBlockEr 3 = 13 / 28`. -/
theorem unitBlockEr_three : unitBlockEr 3 = 13 / 28 := by
  simp [unitBlockEr, unitBlockAv, unitBlockWeight, Finset.sum_range_succ]; norm_num

/-- Exact value `unitBlockEr 4 = 97 / 120`. -/
theorem unitBlockEr_four : unitBlockEr 4 = 97 / 120 := by
  simp [unitBlockEr, unitBlockAv, unitBlockWeight, Finset.sum_range_succ]; norm_num

/-- Tail distortion `∑_{n=0}^∞ 2^{-(n+k+1)} min_{t ∈ γ} (n + k + 1 - t)^2` starting at `k + 1`. -/
def geomTailDist (k : ℕ) (γ : Finset ℝ) (hγ : γ.Nonempty) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + k + 1) * γ.inf' hγ (fun t ↦ ((n + k : ℝ) + 1 - t) ^ 2)

/-- Definitional equation for `geomTailDist`. -/
theorem geomTailDist_def (k : ℕ) (γ : Finset ℝ) (hγ : γ.Nonempty) :
    geomTailDist k γ hγ =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + k + 1) * γ.inf' hγ (fun t ↦ ((n + k : ℝ) + 1 - t) ^ 2) := rfl

/-- At `k = 0`, `geomTailDist 0 γ hγ` equals `realDistortionError geomMeasureℝ γ`. -/
theorem geomTailDist_zero (γ : Finset ℝ) (hγ : γ.Nonempty) :
    geomTailDist 0 γ hγ = realDistortionError geomMeasureℝ (γ : Set ℝ) := by
  rw [geomTailDist, realDistortionError_geomMeasureℝ_eq_tsum hγ]; exact tsum_congr fun n ↦ by simp

/-- Summability of the tail distortion series `geomTailDist k γ hγ`. -/
theorem summable_geomTailDist (k : ℕ) {γ : Finset ℝ} (hγ : γ.Nonempty) :
    Summable (fun n : ℕ ↦
      (1 / 2 : ℝ) ^ (n + k + 1) * γ.inf' hγ (fun t ↦ ((n + k : ℝ) + 1 - t) ^ 2)) := by
  have hs := (summable_realDistortion_geomMeasureℝ (hγ.image (fun t : ℝ ↦ t - (k : ℝ)))).mul_left
    ((1 / 2 : ℝ) ^ k)
  refine hs.congr fun n ↦ ?_
  rw [Finset.inf'_image]; dsimp only [Function.comp_def]
  rw [show (fun t : ℝ ↦ ((n + 1 : ℝ) - (t - (k : ℝ))) ^ 2) =
    fun t : ℝ ↦ ((n + k : ℝ) + 1 - t) ^ 2 from funext fun _ ↦ by ring]
  ring

/-- First-block splitting lemma for `geomTailDist k γ hγ`. -/
theorem geomTailDist_split (k : ℕ) {γ : Finset ℝ} (hγ : γ.Nonempty) :
    (∃ t₁ ∈ γ, (γ.card ≤ 1 → γ = {t₁}) ∧
      geomTailDist k γ hγ = (1 / 2 : ℝ) ^ k * (2 + ((k : ℝ) + 2 - t₁) ^ 2)) ∨
    (∃ t₁ ∈ γ, ∃ γ' : Finset ℝ, ∃ hγ' : γ'.Nonempty, ∃ m : ℕ,
      1 ≤ m ∧ γ'.card ≤ γ.card - 1 ∧
      (γ'.card = γ.card - 1 → γ = insert t₁ γ' ∧ t₁ ∉ γ') ∧
      geomTailDist k γ hγ =
        (1 / 2 : ℝ) ^ k *
          (unitBlockEr m + unitBlockWeight m * ((k : ℝ) + unitBlockAv m - t₁) ^ 2) +
        geomTailDist (k + m) γ' hγ') := by
  obtain ⟨t₀, ht₀, hmin⟩ := γ.exists_min_image (fun t ↦ ((k : ℝ) + 1 - t) ^ 2) hγ
  set S := γ.filter
    (fun t ↦ ((k : ℝ) + 1 - t) ^ 2 = γ.inf' hγ (fun s ↦ ((k : ℝ) + 1 - s) ^ 2))
  have hS : S.Nonempty := ⟨t₀, Finset.mem_filter.2
    ⟨ht₀, le_antisymm (Finset.le_inf' hγ _ hmin) (Finset.inf'_le _ ht₀)⟩⟩
  set t₁ := S.max' hS
  have ht₁_mem : t₁ ∈ γ := Finset.mem_of_mem_filter _ (S.max'_mem hS)
  have ht₁_eq : ((k : ℝ) + 1 - t₁) ^ 2 = γ.inf' hγ (fun s ↦ ((k : ℝ) + 1 - s) ^ 2) :=
    (Finset.mem_filter.1 (S.max'_mem hS)).2
  have ht₁_min : ∀ t ∈ γ, ((k : ℝ) + 1 - t₁) ^ 2 ≤ ((k : ℝ) + 1 - t) ^ 2 :=
    fun t ht ↦ ht₁_eq ▸ Finset.inf'_le _ ht
  have ht₁_strict : ∀ t ∈ γ, t₁ < t → ((k : ℝ) + 1 - t₁) ^ 2 < ((k : ℝ) + 1 - t) ^ 2 :=
    fun t ht hlt ↦ lt_of_le_of_ne (ht₁_min t ht) fun heq ↦
      absurd (S.le_max' t (Finset.mem_filter.2 ⟨ht, heq.symm.trans ht₁_eq⟩)) (not_le.2 hlt)
  have ht₁_dom : ∀ t ∈ γ, t ≤ t₁ → ∀ y : ℝ, (k : ℝ) + 1 ≤ y → (y - t₁) ^ 2 ≤ (y - t) ^ 2 := by
    intro t ht hle y hy
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have h2 : t₁ + t - 2 * ((k : ℝ) + 1) ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith [ht₁_min t ht]) (sub_pos.2 hlt)
      have h3 : (y - t₁) ^ 2 - (y - t) ^ 2 = (t₁ - t) * (t₁ + t - 2 * y) := by ring
      nlinarith
  set γ' := γ.filter (fun t ↦ t₁ < t)
  by_cases hγ' : γ'.Nonempty
  · right
    have hsub : γ' ⊆ γ.erase t₁ := fun t ht ↦
      Finset.mem_erase.2 ⟨(Finset.mem_filter.1 ht).2.ne', Finset.mem_of_mem_filter _ ht⟩
    have hcard_le : γ'.card ≤ γ.card - 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem ht₁_mem)
    have hins : γ'.card = γ.card - 1 → γ = insert t₁ γ' ∧ t₁ ∉ γ' := fun hceq ↦ by
      rw [Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem ht₁_mem, hceq])]
      exact ⟨(Finset.insert_erase ht₁_mem).symm, Finset.notMem_erase t₁ γ⟩
    let P : ℕ → Prop := fun n ↦
      γ'.inf' hγ' (fun t ↦ ((n + k : ℝ) + 1 - t) ^ 2) < ((n + k : ℝ) + 1 - t₁) ^ 2
    have hP0 : ¬ P 0 := by
      rw [not_lt]; refine Finset.le_inf' hγ' _ fun t ht ↦ ?_
      simpa using (ht₁_strict t (Finset.mem_of_mem_filter _ ht) (Finset.mem_filter.1 ht).2).le
    have hPex : ∃ n : ℕ, P n := by
      obtain ⟨t₂, ht₂⟩ := hγ'; have ht₁₂ : t₁ < t₂ := (Finset.mem_filter.1 ht₂).2
      obtain ⟨n, hn⟩ := exists_nat_gt ((t₁ + t₂) / 2 - (k : ℝ))
      refine ⟨n, (Finset.inf'_le _ ht₂).trans_lt ?_⟩
      have hsq : ((n + k : ℝ) + 1 - t₂) ^ 2 - ((n + k : ℝ) + 1 - t₁) ^ 2 =
          (t₁ - t₂) * (2 * ((n + k : ℝ) + 1) - (t₁ + t₂)) := by ring
      nlinarith
    classical
    let m := Nat.find hPex
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ hP0 (hm0 ▸ Nat.find_spec hPex)
    have hinf_lt : ∀ j < m,
        γ.inf' hγ (fun t ↦ ((j + k : ℝ) + 1 - t) ^ 2) = ((j + k : ℝ) + 1 - t₁) ^ 2 := by
      intro j hj; have hnot := not_lt.1 (Nat.find_min hPex hj)
      refine le_antisymm (Finset.inf'_le _ ht₁_mem) (Finset.le_inf' hγ _ fun t ht ↦ ?_)
      by_cases hlt : t₁ < t
      · exact hnot.trans (Finset.inf'_le _ (Finset.mem_filter.2 ⟨ht, hlt⟩))
      · exact ht₁_dom t ht (not_lt.1 hlt) _ (by linarith)
    have hinf_ge : ∀ j ≥ m,
        γ.inf' hγ (fun t ↦ ((j + k : ℝ) + 1 - t) ^ 2) =
          γ'.inf' hγ' (fun t ↦ ((j + k : ℝ) + 1 - t) ^ 2) := by
      intro j hj
      obtain ⟨t₂, ht₂, hmin₂⟩ := γ'.exists_min_image (fun t ↦ ((m + k : ℝ) + 1 - t) ^ 2) hγ'
      have hlt₂ : ((m + k : ℝ) + 1 - t₂) ^ 2 < ((m + k : ℝ) + 1 - t₁) ^ 2 := by
        rw [← le_antisymm (Finset.inf'_le (fun t ↦ ((m + k : ℝ) + 1 - t) ^ 2) ht₂)
          (Finset.le_inf' hγ' (fun t ↦ ((m + k : ℝ) + 1 - t) ^ 2) hmin₂)]
        exact Nat.find_spec hPex
      have ht₁₂ : t₁ < t₂ := (Finset.mem_filter.1 ht₂).2
      have hj_le : (m + k : ℝ) + 1 ≤ (j + k : ℝ) + 1 := by
        have : m ≤ j := hj; exact_mod_cast (by omega : m + k + 1 ≤ j + k + 1)
      have hlt_j : ((j + k : ℝ) + 1 - t₂) ^ 2 < ((j + k : ℝ) + 1 - t₁) ^ 2 := by
        have hpos_m : 0 < 2 * ((m + k : ℝ) + 1) - (t₁ + t₂) :=
          pos_of_mul_neg_right (by linarith) (sub_neg.2 ht₁₂).le
        have hdiff_j : ((j + k : ℝ) + 1 - t₂) ^ 2 - ((j + k : ℝ) + 1 - t₁) ^ 2 =
            (t₁ - t₂) * (2 * ((j + k : ℝ) + 1) - (t₁ + t₂)) := by ring
        nlinarith
      refine le_antisymm ?_ (Finset.le_inf' hγ _ fun t ht ↦ ?_)
      · obtain ⟨t', ht', hmin'⟩ := γ'.exists_min_image (fun t ↦ ((j + k : ℝ) + 1 - t) ^ 2) hγ'
        rw [le_antisymm (Finset.inf'_le (fun t ↦ ((j + k : ℝ) + 1 - t) ^ 2) ht')
          (Finset.le_inf' hγ' (fun t ↦ ((j + k : ℝ) + 1 - t) ^ 2) hmin')]
        exact Finset.inf'_le (fun t ↦ ((j + k : ℝ) + 1 - t) ^ 2) (Finset.mem_of_mem_filter _ ht')
      · by_cases hlt : t₁ < t
        · exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨ht, hlt⟩)
        · exact ((Finset.inf'_le _ ht₂).trans hlt_j.le).trans
            (ht₁_dom t ht (not_lt.1 hlt) _ (by linarith))
    refine ⟨t₁, ht₁_mem, γ', hγ', m, hm1, hcard_le, hins, ?_⟩
    rw [geomTailDist, ← (summable_geomTailDist k hγ).sum_add_tsum_nat_add m]
    have hsum1 : (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + k + 1) *
        γ.inf' hγ (fun t ↦ ((j + k : ℝ) + 1 - t) ^ 2)) = (1 / 2 : ℝ) ^ k *
        (unitBlockEr m + unitBlockWeight m * ((k : ℝ) + unitBlockAv m - t₁) ^ 2) := by
      rw [← sum_range_sq_sub_eq k m hm1 t₁]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hinf_lt j (Finset.mem_range.1 hj)]
    have hsum2 : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + m + k + 1) *
        γ.inf' hγ (fun t ↦ (((i + m : ℕ) : ℝ) + (k : ℝ) + 1 - t) ^ 2)) =
        geomTailDist (k + m) γ' hγ' := by
      rw [geomTailDist]
      refine tsum_congr fun n ↦ ?_
      rw [show n + m + k + 1 = n + (k + m) + 1 by omega]
      congr 1
      rw [show (fun t : ℝ ↦ ((n + (k + m : ℕ) : ℝ) + 1 - t) ^ 2) =
        fun t : ℝ ↦ (((n + m : ℕ) : ℝ) + (k : ℝ) + 1 - t) ^ 2 from
        funext fun _ ↦ by push_cast; ring]
      exact hinf_ge (n + m) (Nat.le_add_left m n)
    rw [hsum1, hsum2]
  · left
    have hall : ∀ t ∈ γ, t ≤ t₁ := fun t ht ↦ by
      by_contra hlt; exact hγ' ⟨t, Finset.mem_filter.2 ⟨ht, not_le.1 hlt⟩⟩
    refine ⟨t₁, ht₁_mem, fun hc ↦ Finset.eq_of_subset_of_card_le
        (fun t ht ↦ Finset.mem_singleton.2 (Finset.card_le_one.1 hc t ht t₁ ht₁_mem))
        (by simp [hγ]), ?_⟩
    rw [geomTailDist, ← tsum_half_pow_add_sq_sub k t₁]
    exact tsum_congr fun n ↦ congrArg _ (le_antisymm (Finset.inf'_le _ ht₁_mem)
      (Finset.le_inf' hγ _ fun t ht ↦ ht₁_dom t ht (hall t ht) _ (by linarith)))

/-- Optimal unconstrained `r`-point error sequence: `2` for `r = 1`, `2 / 3 * (1 / 2) ^ (r - 2)`
for `r ≥ 2`. -/
def optTailErr : ℕ → ℝ
  | 0 => 2
  | 1 => 2
  | r + 2 => (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ r

/-- Definitional equation for `optTailErr 1`. -/
theorem optTailErr_one : optTailErr 1 = 2 := rfl

/-- Definitional equation for `optTailErr (r + 2)`. -/
theorem optTailErr_add_two (r : ℕ) : optTailErr (r + 2) = (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ r := rfl

/-- Exact value `optTailErr 2 = 2 / 3`. -/
theorem optTailErr_two : optTailErr 2 = 2 / 3 := by rw [optTailErr_add_two 0]; norm_num

/-- Strict monotonicity `optTailErr (r + 1) < optTailErr r` for `r ≥ 1`. -/
theorem optTailErr_strictAnti {r : ℕ} (hr : 1 ≤ r) : optTailErr (r + 1) < optTailErr r := by
  rcases r with _ | _ | r
  · omega
  · simp [optTailErr]; norm_num
  · simp only [optTailErr, pow_succ]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
    linarith

/-- Key inequality `optTailErr (r + 1) ≤ unitBlockEr m + 2^{-m} optTailErr r`. -/
theorem unitBlockEr_add_half_pow_optTailErr_ge {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    optTailErr (r + 1) ≤ unitBlockEr m + (1 / 2 : ℝ) ^ m * optTailErr r := by
  rcases r with _ | _ | r
  · omega
  · simp only [optTailErr]
    rcases lt_trichotomy m 2 with hm1 | rfl | hm2
    · rw [show m = 1 by omega, unitBlockEr_one]; norm_num
    · rw [unitBlockEr_two]; norm_num
    · rcases eq_or_lt_of_le (by omega : 3 ≤ m) with rfl | hm3
      · rw [unitBlockEr_three]; norm_num
      · have h97 := unitBlockEr_four ▸ unitBlockEr_le_of_le (by omega) hm3
        have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m * 2 := by positivity
        linarith
  · simp only [optTailErr]
    rcases lt_trichotomy m 2 with hm1 | rfl | hm2
    · rw [show m = 1 by omega, unitBlockEr_one]; ring_nf; exact le_rfl
    · rw [unitBlockEr_two]
      have hp : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      ring_nf at hp ⊢; linarith
    · have h13 := unitBlockEr_three ▸ unitBlockEr_le_of_le (by omega) (by omega : 3 ≤ m)
      have hp1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hp2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m * ((2 / 3 : ℝ) * (1 / 2 : ℝ) ^ r) := by positivity
      rw [pow_succ']
      linarith

/-- Universal lower bound `(1 / 2) ^ k * optTailErr r ≤ geomTailDist k γ hγ` for any
nonempty `γ` with `γ.card ≤ r`. -/
theorem geomTailDist_ge (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (γ : Finset ℝ) (hγ : γ.Nonempty)
    (hcard : γ.card ≤ r) : (1 / 2 : ℝ) ^ k * optTailErr r ≤ geomTailDist k γ hγ := by
  induction r generalizing k γ with
  | zero => omega
  | succ r ih_r =>
    rcases r with _ | r
    · rcases geomTailDist_split k hγ with ⟨t₁, _, _, heq⟩ | ⟨_, _, γ', hγ', _, _, hcard', _, _⟩
      · rw [heq, optTailErr]
        nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity, sq_nonneg ((k : ℝ) + 2 - t₁)]
      · exact False.elim (Finset.card_ne_zero_of_mem hγ'.choose_spec (by omega))
    · have hk_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      rcases geomTailDist_split k hγ with
        ⟨t₁, _, _, heq⟩ | ⟨t₁, _, γ', hγ', m, hm, hcard', _, heq⟩
      · rw [heq]
        have h1 : optTailErr (r + 2) ≤ 2 := by
          simp only [optTailErr]
          have hp : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
        nlinarith [sq_nonneg ((k : ℝ) + 2 - t₁)]
      · have ih := ih_r (by omega) (k + m) γ' hγ' (by omega)
        have hbw : 0 ≤ unitBlockWeight m * ((k : ℝ) + unitBlockAv m - t₁) ^ 2 :=
          mul_nonneg (unitBlockWeight_pos hm).le (sq_nonneg _)
        have hstep := unitBlockEr_add_half_pow_optTailErr_ge (r := r + 1) (by omega) hm
        rw [heq]
        rw [show (1 / 2 : ℝ) ^ (k + m) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ m by ring] at ih
        nlinarith

/-- Helper extracting `d = 0` and `tail = b` from `a * (c + w * d ^ 2) + tail = a * target`
when `b ≤ tail` and `target ≤ c + b / a`. -/
theorem tail_split_eq_extract {a b c w d tail target : ℝ}
    (ha : 0 < a) (hw : 0 < w) (htail : b ≤ tail)
    (heq : a * (c + w * d ^ 2) + tail = a * target)
    (htarg : target ≤ c + b / a) :
    d = 0 ∧ tail = b := by
  have hmul : a * target ≤ a * (c + b / a) := mul_le_mul_of_nonneg_left htarg ha.le
  have hdiv : a * (c + b / a) = a * c + b := by field_simp [ha.ne']
  have h1 : a * w * d ^ 2 ≤ 0 := by linarith
  have hd : d = 0 := sq_eq_zero_iff.1
    (le_antisymm (nonpos_of_mul_nonpos_right h1 (mul_pos ha hw)) (sq_nonneg d))
  subst hd
  have h2 : tail ≤ b := by linarith
  exact ⟨rfl, le_antisymm h2 htail⟩

/-- Exact 2-point shifted tail distortion for `{k + 4/3, k + 4}`. -/
theorem geomTailDist_optCandA_two (k : ℕ) :
    geomTailDist k (({4 / 3, 4} : Finset ℝ).image (fun x ↦ (k : ℝ) + x))
      (by simp) = (1 / 2 : ℝ) ^ k * optTailErr 2 := by
  have hs := summable_geomTailDist k
    (by simp : (({4 / 3, 4} : Finset ℝ).image (fun x ↦ (k : ℝ) + x)).Nonempty)
  have h0 : (({4 / 3, 4} : Finset ℝ).image (fun x ↦ (k : ℝ) + x)).inf' (by simp)
      (fun t ↦ (((0 : ℕ) + k : ℝ) + 1 - t) ^ 2) = 1 / 9 := by
    refine le_antisymm
      ((Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))).trans_eq
        (by ring)) (Finset.le_inf' _ _ fun t ht ↦ ?_)
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ⟨y, rfl | rfl, rfl⟩ <;> nlinarith
  have h1 : (({4 / 3, 4} : Finset ℝ).image (fun x ↦ (k : ℝ) + x)).inf' (by simp)
      (fun t ↦ (((1 : ℕ) + k : ℝ) + 1 - t) ^ 2) = 4 / 9 := by
    refine le_antisymm
      ((Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))).trans_eq
        (by ring)) (Finset.le_inf' _ _ fun t ht ↦ ?_)
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ⟨y, rfl | rfl, rfl⟩ <;> nlinarith
  have hpt : ∀ n : ℕ,
      (1 / 2 : ℝ) ^ (n + 2 + k + 1) *
        (({4 / 3, 4} : Finset ℝ).image (fun x ↦ (k : ℝ) + x)).inf' (by simp)
          (fun t ↦ (((n + 2 : ℕ) : ℝ) + (k : ℝ) + 1 - t) ^ 2) =
      (1 / 2 : ℝ) ^ (n + (k + 2) + 1) *
        ((n + (k + 2 : ℕ) : ℝ) + 1 - (((k + 2 : ℕ) : ℝ) + 2)) ^ 2 := by
    intro n; rw [show n + 2 + k + 1 = n + (k + 2) + 1 by omega]; congr 1
    refine le_antisymm
      ((Finset.inf'_le _ (Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).trans_eq
        (by push_cast; ring))
      (Finset.le_inf' _ _ fun t ht ↦ ?_)
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ⟨y, rfl | rfl, rfl⟩
    · push_cast
      have hdiff : ((n : ℝ) + 2 + (k : ℝ) + 1 - ((k : ℝ) + 4 / 3)) ^ 2 -
          ((n : ℝ) + ((k : ℝ) + 2) + 1 - (((k : ℝ) + 2) + 2)) ^ 2 =
          (16 / 3 : ℝ) * ((n : ℝ) + 1 / 3) := by ring
      nlinarith
    · push_cast; ring_nf; exact le_rfl
  have htail : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2 + k + 1) *
      (({4 / 3, 4} : Finset ℝ).image (fun x ↦ (k : ℝ) + x)).inf' (by simp)
        (fun t ↦ (((n + 2 : ℕ) : ℝ) + (k : ℝ) + 1 - t) ^ 2)) = (1 / 2 : ℝ) ^ (k + 2) * 2 := by
    rw [tsum_congr hpt, tsum_half_pow_add_sq_sub]; ring
  rw [geomTailDist, ← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
    h0, h1, htail, optTailErr]; ring

/-- Positivity of `geomMeasureℝ A` whenever `(k : ℝ) + 1 ∈ A` for some `k : ℕ`. -/
theorem geomMeasureℝ_pos_of_nat_mem {A : Set ℝ} (hA : MeasurableSet A)
    (k : ℕ) (hk : (k : ℝ) + 1 ∈ A) : 0 < geomMeasureℝ A := by
  rw [geomMeasureℝ_def, Measure.sum_apply _ hA]
  have hterm : 0 < (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac ((k : ℝ) + 1)) A := by
    rw [smul_apply, Measure.dirac_apply' _ hA]
    simp only [indicator_of_mem hk, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_pos.2 (by positivity)
  exact hterm.trans_le (le_tsum
    (fun i : ℕ ↦ (ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) • Measure.dirac ((i : ℝ) + 1)) A) k)

/-- Uniqueness of the `1`-point equality-attaining set for `geomTailDist`. -/
theorem geomTailDist_one_eq (k : ℕ) (γ : Finset ℝ) (hγ : γ.Nonempty)
    (hcard : γ.card ≤ 1) (hq : geomTailDist k γ hγ = (1 / 2 : ℝ) ^ k * 2) :
    γ = {(k : ℝ) + 2} := by
  rcases geomTailDist_split k hγ with ⟨t₁, _, hcard1, heq⟩ | ⟨_, _, γ', hγ', _, _, hcard', _, _⟩
  · have hk_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hsq : ((k : ℝ) + 2 - t₁) ^ 2 = 0 := by nlinarith
    rw [hcard1 hcard, show t₁ = (k : ℝ) + 2 by linarith [sq_eq_zero_iff.1 hsq]]
  · exact False.elim (Finset.card_ne_zero_of_mem hγ'.choose_spec (by omega))

/-- Exact unconstrained `1`st quantization error `Q_1^{(u)}(μ) = 2` for `geomMeasureℝ`. -/
theorem unconstrainedQuantizationError_geomMeasureℝ_one :
    unconstrainedQuantizationError geomMeasureℝ 1 = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := unconstrainedQuantizationError_le (μℝ := geomMeasureℝ)
      (show 1 ≤ ({2} : Finset ℝ).card by simp) (show ({2} : Finset ℝ).card ≤ 1 by simp)
    have hq : realDistortionError geomMeasureℝ (({2} : Finset ℝ) : Set ℝ) = 2 := by
      rw [← geomTailDist_zero {2} (by simp), geomTailDist]
      simpa using tsum_half_pow_add_sq_sub 0 2
    linarith
  · refine le_unconstrainedQuantizationError le_rfl fun γ h1 hcard ↦ ?_
    have hγ : γ.Nonempty := Finset.card_pos.1 (by omega)
    rw [← geomTailDist_zero γ hγ]
    simpa [optTailErr] using geomTailDist_ge 1 le_rfl 0 γ hγ hcard

/-- Characterization of unconstrained optimal `1`-mean sets for `geomMeasureℝ`. -/
theorem isUnconstrainedOptimalSet_geomMeasureℝ_one_iff (γ : Finset ℝ) :
    IsUnconstrainedOptimalSet geomMeasureℝ 1 γ ↔ γ = {2} := by
  rw [isUnconstrainedOptimalSet_iff, unconstrainedQuantizationError_geomMeasureℝ_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hcard, hq, _⟩
    have hγ : γ.Nonempty := Finset.card_pos.1 (by omega)
    rw [← geomTailDist_zero γ hγ] at hq
    simpa using geomTailDist_one_eq 0 γ hγ hcard.le (by simpa using hq)
  · rintro rfl
    refine ⟨le_rfl, by simp, ?_, fun t ht ↦ ?_⟩
    · rw [← geomTailDist_zero {2} (by simp), geomTailDist]
      simpa using tsum_half_pow_add_sq_sub 0 2
    · rw [Finset.mem_singleton.1 ht, Finset.coe_singleton, Metric.openVoronoiCell_singleton_self,
        measure_univ]
      exact zero_lt_one

/-- Helper equating `geomProjU m c x` to `mkPlane u v` via cleared denominators. -/
theorem geomProjU_eq_mkPlane_of {m c x u v : ℝ}
    (h0 : (x - c * m) * (3 * m ^ 2 + 3) = u * (1 + m ^ 2) * (3 * m ^ 2 + 3))
    (h1 : (m * x + c) * (3 * m ^ 2 + 3) = v * (1 + m ^ 2) * (3 * m ^ 2 + 3)) :
    geomProjU m c x = mkPlane u v := by
  rw [geomProjU_def, mkPlane_eq_iff]
  have hd1 : 1 + m ^ 2 ≠ 0 := by positivity
  have hd2 : 3 * m ^ 2 + 3 ≠ 0 := by positivity
  exact ⟨(div_eq_iff hd1).2 (mul_right_cancel₀ hd2 (by linarith)),
    (div_eq_iff hd1).2 (mul_right_cancel₀ hd2 (by linarith))⟩

/-- Exact `1`st constrained quantization error `Q_1^{(c)}` on `geomLine m c`. -/
theorem constrainedQuantizationError_geomLine_one (m c : ℝ) :
    constrainedQuantizationError geomMeasure (geomLine m c) 1 =
      (c ^ 2 + 4 * c * m + 6 * m ^ 2 + 2) / (m ^ 2 + 1) := by
  rw [constrainedQuantizationError_geomLine m c le_rfl,
    unconstrainedQuantizationError_geomMeasureℝ_one]
  ring

/-- Characterization of constrained optimal `1`-point sets on `geomLine m c`. -/
theorem isConstrainedOptimalSet_geomLine_one_iff (m c : ℝ)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet geomMeasure (geomLine m c) 1 β ↔
      β = {mkPlane ((2 - c * m) / (m ^ 2 + 1)) ((c + 2 * m) / (m ^ 2 + 1))} := by
  rw [isConstrainedOptimalSet_geomLine_iff]
  simp_rw [isUnconstrainedOptimalSet_geomMeasureℝ_one_iff, exists_eq_left, Finset.image_singleton]
  have hden : m ^ 2 + 1 ≠ 0 := by positivity
  rw [geomProjU_eq_mkPlane_of (u := (2 - c * m) / (m ^ 2 + 1)) (v := (c + 2 * m) / (m ^ 2 + 1))
    (by field_simp [hden]; ring) (by field_simp [hden]; ring)]

end Papers.arxiv_2507_07923
