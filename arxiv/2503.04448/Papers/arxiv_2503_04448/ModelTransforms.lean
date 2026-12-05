module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.GeneratingFunction
public import Papers.arxiv_2503_04448.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Basic

/-!
# Generating Function and Laplace–Stieltjes Transforms for `PollingCircle`

Batch-size probability generating function $\tilde{K}(z)$, service-time Laplace–Stieltjes
transform $\phi_B(\omega)$, first and second derivative power/integral representations, boundary
differentiability (`HasDerivWithinAt`) at $z = 1$ and $\omega = 0$, complete monotonicity, and
circular integral identities for `PollingCircle` (`arXiv:2503.04448`, Sections 2–3, 5, 7).

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle.pgfK`, `pgfKDeriv`, `pgfKDeriv2`.
* `Papers.«arxiv-2503.04448».PollingCircle.hasDerivWithinAt_pgfK`, `hasDerivAt_pgfK`,
  `hasDerivWithinAt_pgfKDeriv`, `hasDerivAt_pgfKDeriv`.
* `Papers.«arxiv-2503.04448».PollingCircle.integral_pgfK_eq_invBatchSuccMean`,
  `integral_one_sub_pgfK_eq_batchRatioMean`, `integral_mul_pgfKDeriv_eq_batchRatioMean`.
* `Papers.«arxiv-2503.04448».PollingCircle.lstB`, `lstBDeriv`, `lstBDeriv2`.
* `Papers.«arxiv-2503.04448».PollingCircle.isContinuousCompletelyMonotoneOnIoi_lstB`,
  `hasDerivWithinAt_lstB`, `hasDerivWithinAt_lstBDeriv`.

## Source correspondence

* Sections 2–3 and 5 (`main.tex`, lines 96–146, 253–260,
  838–844): transforms $\tilde{K}$, $\phi_B$ and moment-derivative / integral identities.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

namespace PollingCircle

private lemma integral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Set.Icc a b, g x = ∫ x in a..b, g x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-! ### Batch-Size PGF $\tilde{K}(z)$ and Its Derivatives -/

/-- Probability generating function $\tilde{K}(z) = \mathbb{E}[z^K]$ of the batch size. -/
def pgfK (pc : PollingCircle) (z : ℝ) : ℝ := TauCeti.Probability.pgf id pc.batchLaw z

/-- Definitional formula for `PollingCircle.pgfK`. -/
theorem pgfK_def (pc : PollingCircle) (z : ℝ) :
    pc.pgfK z = TauCeti.Probability.pgf id pc.batchLaw z := (rfl)

/-- Power-series expansion $\tilde{K}(z) = \sum_{k=0}^\infty p_k z^k$ on `[-1, 1]`. -/
theorem pgfK_eq_tsum (pc : PollingCircle) {z : ℝ} (hz : |z| ≤ 1) :
    pc.pgfK z = ∑' k : ℕ, pc.batchLaw.real {k} * z ^ k :=
  TauCeti.Probability.pgf_eq_tsum pc.batchLaw hz

/-- Evaluating $\tilde{K}$ at `0` gives `0`, since $K \ge 1$ almost surely. -/
@[simp]
theorem pgfK_zero (pc : PollingCircle) : pc.pgfK 0 = 0 := by
  rw [pgfK_def, TauCeti.Probability.pgf_zero, measureReal_def, pc.hbatch_pos, ENNReal.toReal_zero]

/-- Evaluating $\tilde{K}$ at `1` gives `1`. -/
@[simp]
theorem pgfK_one (pc : PollingCircle) : pc.pgfK 1 = 1 := by
  rw [pgfK_def, TauCeti.Probability.pgf_one, measureReal_def]; simp

/-- Nonnegativity of $\tilde{K}(z)$ for $z \ge 0$. -/
theorem pgfK_nonneg (pc : PollingCircle) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ pc.pgfK z := by
  rw [pgfK_def, TauCeti.Probability.pgf_def]
  exact integral_nonneg fun k ↦ pow_nonneg hz k

/-- Upper bound $\tilde{K}(z) \le 1$ on `[-1, 1]`. -/
theorem pgfK_le_one (pc : PollingCircle) {z : ℝ} (hz : |z| ≤ 1) : pc.pgfK z ≤ 1 := by
  rw [pgfK_def, TauCeti.Probability.pgf_def]
  calc ∫ k : ℕ, z ^ k ∂pc.batchLaw ≤ ∫ _ : ℕ, (1 : ℝ) ∂pc.batchLaw :=
        integral_mono (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hz)
          (integrable_const 1) fun k ↦ (le_abs_self (z ^ k)).trans
            (by simpa [abs_pow] using pow_le_one₀ (abs_nonneg z) hz)
    _ = 1 := by simp

/-- Strict bound $\tilde{K}(z) < 1$ for $0 \le z < 1$, since $K \ge 1$ almost surely. -/
theorem pgfK_lt_one (pc : PollingCircle) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    pc.pgfK z < 1 := by
  have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨by linarith, hz1.le⟩
  have hz_int := TauCeti.Probability.integrable_pow_of_abs_le_one
    (μ := pc.batchLaw) aemeasurable_id hz_abs
  have hae : ∀ᵐ (k : ℕ) ∂pc.batchLaw, z ^ k ≤ z := by
    rw [ae_iff]
    have hsub : ({k : ℕ | ¬ z ^ k ≤ z} : Set ℕ) ⊆ {(0 : ℕ)} := fun k hk ↦ by
      rcases k with _ | k
      · simp
      · exfalso; apply hk
        simpa [pow_one] using pow_le_pow_of_le_one hz0 hz1.le (Nat.succ_pos k)
    exact measure_mono_null hsub pc.hbatch_pos
  rw [pgfK_def, TauCeti.Probability.pgf_def]
  calc ∫ k : ℕ, z ^ k ∂pc.batchLaw ≤ ∫ _ : ℕ, z ∂pc.batchLaw :=
        integral_mono_ae (by simpa using hz_int) (integrable_const z) hae
    _ = z := by simp
    _ < 1 := hz1

/-- Mean-value bound $1 - \tilde{K}(z) \le \mathbb{E}[K](1 - z)$ for $0 \le z \le 1$. -/
theorem one_sub_pgfK_le (pc : PollingCircle) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1 - pc.pgfK z ≤ pc.meanBatch * (1 - z) := by
  have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨by linarith, hz1⟩
  have hz_int : Integrable (fun k : ℕ ↦ z ^ k) pc.batchLaw := by
    simpa using TauCeti.Probability.integrable_pow_of_abs_le_one
      (μ := pc.batchLaw) aemeasurable_id hz_abs
  have hconst : (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂pc.batchLaw := by simp
  have h1z : (1 : ℝ) - pc.pgfK z = ∫ k : ℕ, (1 - z ^ k) ∂pc.batchLaw := by
    rw [pgfK_def, TauCeti.Probability.pgf_def]
    simp only [id_eq]
    rw [hconst, ← integral_sub (integrable_const 1) hz_int]
    simp
  rw [h1z, meanBatch_def, ← integral_mul_const]
  refine integral_mono ((integrable_const 1).sub hz_int)
    (pc.integrable_natCast_batchLaw.mul_const (1 - z)) fun k ↦ ?_
  induction k with
  | zero => simp
  | succ n ih =>
      have h1_sub : 1 - z ^ (n + 1) = (1 - z ^ n) + z ^ n * (1 - z) := by ring
      have hle : z ^ n * (1 - z) ≤ 1 * (1 - z) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hz0 hz1) (sub_nonneg.mpr hz1)
      push_cast; nlinarith

/-- First-derivative power series $\tilde{K}'(z) = \mathbb{E}[K z^{K-1}]$. -/
def pgfKDeriv (pc : PollingCircle) (z : ℝ) : ℝ :=
  ∫ k : ℕ, (k : ℝ) * z ^ (k - 1) ∂pc.batchLaw

/-- Definitional formula for `PollingCircle.pgfKDeriv`. -/
theorem pgfKDeriv_def (pc : PollingCircle) (z : ℝ) :
    pc.pgfKDeriv z = ∫ k : ℕ, (k : ℝ) * z ^ (k - 1) ∂pc.batchLaw := (rfl)

/-- Second-derivative power series $\tilde{K}''(z) = \mathbb{E}[K(K-1) z^{K-2}]$. -/
def pgfKDeriv2 (pc : PollingCircle) (z : ℝ) : ℝ :=
  ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * z ^ (k - 2) ∂pc.batchLaw

/-- Definitional formula for `PollingCircle.pgfKDeriv2`. -/
theorem pgfKDeriv2_def (pc : PollingCircle) (z : ℝ) :
    pc.pgfKDeriv2 z = ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * z ^ (k - 2) ∂pc.batchLaw := (rfl)

@[simp]
theorem pgfKDeriv_one (pc : PollingCircle) : pc.pgfKDeriv 1 = pc.meanBatch := by
  simp [pgfKDeriv_def, meanBatch_def]

@[simp]
theorem pgfKDeriv2_one (pc : PollingCircle) : pc.pgfKDeriv2 1 = pc.secondFactBatch := by
  simp [pgfKDeriv2_def, secondFactBatch_def]

/-- Nonnegativity of $\tilde{K}'(z)$ for $z \ge 0$. -/
theorem pgfKDeriv_nonneg (pc : PollingCircle) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ pc.pgfKDeriv z := by
  rw [pgfKDeriv_def]
  exact integral_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hz _)

/-- Monotonicity of $\tilde{K}'$ on `[0, 1]`. -/
theorem pgfKDeriv_mono (pc : PollingCircle) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂)
    (hz₂ : z₂ ≤ 1) : pc.pgfKDeriv z₁ ≤ pc.pgfKDeriv z₂ := by
  have hbd : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun k : ℕ ↦ (k : ℝ) * z ^ (k - 1)) pc.batchLaw := fun z hz ↦
    pc.integrable_natCast_batchLaw.mono' (by fun_prop) (ae_of_all _ fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
        abs_of_nonneg (pow_nonneg hz.1 _)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) (pow_le_one₀ hz.1 hz.2))
  rw [pgfKDeriv_def, pgfKDeriv_def]
  exact integral_mono (hbd z₁ ⟨hz₁, hz₁₂.trans hz₂⟩) (hbd z₂ ⟨hz₁.trans hz₁₂, hz₂⟩) fun k ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₁ hz₁₂ _) (Nat.cast_nonneg k)

/-- Upper bound $\tilde{K}'(z) \le \mathbb{E}[K]$ on `[0, 1]`. -/
theorem pgfKDeriv_le_meanBatch (pc : PollingCircle) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    pc.pgfKDeriv z ≤ pc.meanBatch := by
  rw [pgfKDeriv_def, meanBatch_def]
  refine integral_mono (pc.integrable_natCast_batchLaw.mono' (by fun_prop)
    (ae_of_all _ fun k ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hz0 _))]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) (pow_le_one₀ hz0 hz1)))
    pc.integrable_natCast_batchLaw fun k ↦
      mul_le_of_le_one_right (Nat.cast_nonneg k) (pow_le_one₀ hz0 hz1)

/-- Nonnegativity of $\tilde{K}''(z)$ for $z \ge 0$. -/
theorem pgfKDeriv2_nonneg (pc : PollingCircle) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ pc.pgfKDeriv2 z := by
  rw [pgfKDeriv2_def]
  refine integral_nonneg fun k ↦ ?_
  rw [Pi.zero_apply]
  rcases k with _ | k
  · norm_num
  · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (pow_nonneg hz _)
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
    linarith

/-- Continuity of `pc.pgfKDeriv` on `[-1, 1]`. -/
lemma continuousOn_pgfKDeriv_Icc (pc : PollingCircle) :
    ContinuousOn pc.pgfKDeriv (Set.Icc (-1) 1) := by
  refine continuousOn_of_dominated (μ := pc.batchLaw)
    (F := fun z (k : ℕ) ↦ (k : ℝ) * z ^ (k - 1))
    (bound := fun k : ℕ ↦ (k : ℝ)) (s := Set.Icc (-1 : ℝ) 1)
    (fun z _ ↦ Measurable.aestronglyMeasurable .of_discrete)
    (fun z hz ↦ ae_of_all _ fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) (pow_le_one₀ (abs_nonneg z) (abs_le.mpr hz)))
    pc.integrable_natCast_batchLaw
    (ae_of_all _ fun k ↦ ((continuous_id.pow (k - 1)).const_mul (k : ℝ)).continuousOn)

/-- Continuity of `pc.pgfKDeriv` on `[0, 1]`. -/
lemma continuousOn_pgfKDeriv (pc : PollingCircle) : ContinuousOn pc.pgfKDeriv (Set.Icc 0 1) :=
  pc.continuousOn_pgfKDeriv_Icc.mono fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩

/-- Continuity of `pc.pgfKDeriv2` on `[-1, 1]`. -/
lemma continuousOn_pgfKDeriv2_Icc (pc : PollingCircle) :
    ContinuousOn pc.pgfKDeriv2 (Set.Icc (-1) 1) := by
  refine continuousOn_of_dominated (μ := pc.batchLaw)
    (F := fun z (k : ℕ) ↦ (k : ℝ) * ((k : ℝ) - 1) * z ^ (k - 2))
    (bound := fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1)) (s := Set.Icc (-1 : ℝ) 1)
    (fun z _ ↦ Measurable.aestronglyMeasurable .of_discrete)
    (fun z hz ↦ ae_of_all _ fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      rcases k with _ | k
      · norm_num
      · have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) := by
          have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
          nlinarith
        rw [abs_of_nonneg hk]
        exact mul_le_of_le_one_right hk (pow_le_one₀ (abs_nonneg z) (abs_le.mpr hz)))
    pc.integrable_secondFact_batchLaw
    (ae_of_all _ fun k ↦ ((continuous_id.pow (k - 2)).const_mul _).continuousOn)

/-- Continuity of `pc.pgfKDeriv2` on `[0, 1]`. -/
lemma continuousOn_pgfKDeriv2 (pc : PollingCircle) : ContinuousOn pc.pgfKDeriv2 (Set.Icc 0 1) :=
  pc.continuousOn_pgfKDeriv2_Icc.mono fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩

private lemma hasDerivWithinAt_power_integral {ν : Measure ℕ} (p : ℕ) (m : ℕ → ℝ)
    (f f' : ℝ → ℝ)
    (hf : ∀ z ∈ Set.Icc (-1 : ℝ) 1, f z = ∫ k : ℕ, m k * z ^ (k - p) ∂ν)
    (hf' : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      f' z = ∫ k : ℕ, m k * ((k - p : ℕ) : ℝ) * z ^ (k - p - 1) ∂ν)
    (hint : ∀ z ∈ Set.Icc (-1 : ℝ) 1, Integrable (fun k : ℕ ↦ m k * z ^ (k - p)) ν)
    (hbd : Integrable (fun k : ℕ ↦ |m k * ((k - p : ℕ) : ℝ)|) ν) :
    ∀ z ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt f (f' z) (Set.Icc (-1 : ℝ) 1) z := by
  intro z hz
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let l : Filter ℝ := 𝓝[Set.Icc (-1 : ℝ) 1 \ {z}] z
  have hslope_eq : (fun z' ↦ slope f z z') =ᶠ[l]
      fun z' ↦ ∫ k : ℕ, slope (fun t ↦ m k * t ^ (k - p)) z z' ∂ν := by
    filter_upwards [eventually_mem_nhdsWithin] with z' hz'
    have hzz' : z' ∈ Set.Icc (-1 : ℝ) 1 := hz'.1
    calc slope f z z' = (z' - z)⁻¹ * (f z' - f z) := by rw [slope_def_field, div_eq_inv_mul]
      _ = (z' - z)⁻¹ * ∫ k : ℕ, (m k * z' ^ (k - p) - m k * z ^ (k - p)) ∂ν := by
            rw [hf z' hzz', hf z hz, integral_sub (hint z' hzz') (hint z hz)]
      _ = ∫ k : ℕ, (z' - z)⁻¹ * (m k * z' ^ (k - p) - m k * z ^ (k - p)) ∂ν :=
            (integral_const_mul _ _).symm
      _ = ∫ k : ℕ, slope (fun t ↦ m k * t ^ (k - p)) z z' ∂ν :=
            integral_congr_ae (ae_of_all _ fun k ↦ by
              dsimp only; rw [slope_def_field, div_eq_inv_mul])
  have hlim : Tendsto (fun z' ↦ ∫ k : ℕ, slope (fun t ↦ m k * t ^ (k - p)) z z' ∂ν) l
      (𝓝 (f' z)) := by
    rw [hf' z hz]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : ℕ ↦ |m k * ((k - p : ℕ) : ℝ)|) ?_ ?_ hbd ?_
    · exact Eventually.of_forall fun z' ↦ Measurable.aestronglyMeasurable .of_discrete
    · filter_upwards [eventually_mem_nhdsWithin] with z' hz'
      refine ae_of_all _ fun k ↦ ?_
      have hne : z' ≠ z := hz'.2
      have hmin_le : min z z' < max z z' := min_lt_max.mpr hne.symm
      have hder : ∀ t ∈ Set.Icc (min z z') (max z z'),
          HasDerivAt (fun x ↦ m k * x ^ (k - p))
            (m k * ((k - p : ℕ) : ℝ) * t ^ (k - p - 1)) t := fun t _ ↦ by
        simpa [mul_assoc] using (hasDerivAt_pow (k - p) t).const_mul (m k)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ m k * t ^ (k - p))
        (fun t ↦ m k * ((k - p : ℕ) : ℝ) * t ^ (k - p - 1)) hmin_le
        (Continuous.continuousOn (continuous_const.mul (continuous_pow (k - p))))
        (fun t ht ↦ hder t ⟨ht.1.le, ht.2.le⟩)
      have hc_abs : |c| ≤ 1 := abs_le.mpr
        ⟨(lt_of_le_of_lt (le_min hz.1 hz'.1.1) hc_mem.1).le,
         (lt_of_lt_of_le hc_mem.2 (max_le hz.2 hz'.1.2)).le⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hc_eq
        have hslope_symm : slope (fun t ↦ m k * t ^ (k - p)) z z' =
            (m k * z ^ (k - p) - m k * z' ^ (k - p)) / (z - z') := by
          rw [slope_def_field]; field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
        rw [Real.norm_eq_abs, hslope_symm, ← hc_eq, abs_mul, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg c) hc_abs)
      · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hc_eq
        rw [Real.norm_eq_abs, slope_def_field, ← hc_eq, abs_mul, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg c) hc_abs)
    · refine ae_of_all _ fun k ↦ ?_
      have hd : HasDerivAt (fun t ↦ m k * t ^ (k - p))
          (m k * ((k - p : ℕ) : ℝ) * z ^ (k - p - 1)) z := by
        simpa [mul_assoc] using (hasDerivAt_pow (k - p) z).const_mul (m k)
      exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono z (fun _ h ↦ h.2))
  exact hlim.congr' hslope_eq.symm

/-- Differentiability within `[-1, 1]` of `pc.pgfK`. -/
theorem hasDerivWithinAt_pgfK_Icc (pc : PollingCircle) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivWithinAt pc.pgfK (pc.pgfKDeriv z) (Set.Icc (-1 : ℝ) 1) z :=
  hasDerivWithinAt_power_integral (ν := pc.batchLaw) 0 (fun _ ↦ 1) pc.pgfK pc.pgfKDeriv
    (fun w _ ↦ by simp [pgfK_def, TauCeti.Probability.pgf_def])
    (fun w _ ↦ by simp [pgfKDeriv_def])
    (fun w hw ↦ by
      simpa using TauCeti.Probability.integrable_pow_of_abs_le_one
        (μ := pc.batchLaw) aemeasurable_id (abs_le.mpr hw))
    (MeasureTheory.Integrable.congr pc.integrable_natCast_batchLaw
      (ae_of_all _ fun k ↦ by simp)) z hz

/-- Differentiability within `[0, 1]` (including at `z = 1`) of `pc.pgfK`. -/
theorem hasDerivWithinAt_pgfK (pc : PollingCircle) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt pc.pgfK (pc.pgfKDeriv z) (Set.Icc (0 : ℝ) 1) z :=
  (pc.hasDerivWithinAt_pgfK_Icc ⟨by linarith [hz.1], hz.2⟩).mono
    fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩

/-- Interior differentiability of `pc.pgfK` on `(-1, 1)`. -/
theorem hasDerivAt_pgfK (pc : PollingCircle) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt pc.pgfK (pc.pgfKDeriv z) z :=
  (pc.hasDerivWithinAt_pgfK_Icc ⟨hz.1.le, hz.2.le⟩).hasDerivAt (Icc_mem_nhds hz.1 hz.2)

/-- Differentiability within `[0, 1]` (including at `z = 1`) of `pc.pgfKDeriv`. -/
theorem hasDerivWithinAt_pgfKDeriv (pc : PollingCircle) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt pc.pgfKDeriv (pc.pgfKDeriv2 z) (Set.Icc (0 : ℝ) 1) z := by
  refine (hasDerivWithinAt_power_integral (ν := pc.batchLaw) 1 (fun k : ℕ ↦ (k : ℝ))
    pc.pgfKDeriv pc.pgfKDeriv2
    (fun w _ ↦ by rw [pgfKDeriv_def])
    (fun w _ ↦ by
      rw [pgfKDeriv2_def]; refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
      rcases k with _ | k
      · simp
      · simp)
    (fun w hw ↦ pc.integrable_natCast_batchLaw.mono' (by fun_prop) (ae_of_all _ fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k)
        (pow_le_one₀ (abs_nonneg w) (abs_le.mpr hw))))
    (pc.integrable_secondFact_batchLaw.mono' (by fun_prop) (ae_of_all _ fun k ↦ by
      rcases k with _ | k
      · simp
      · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity),
          Nat.cast_sub (Nat.succ_pos k)]
        simp))
    z ⟨by linarith [hz.1], hz.2⟩).mono fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩

/-- Interior differentiability of `pc.pgfKDeriv` on `(-1, 1)`. -/
theorem hasDerivAt_pgfKDeriv (pc : PollingCircle) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt pc.pgfKDeriv (pc.pgfKDeriv2 z) z := by
  refine (hasDerivWithinAt_power_integral (ν := pc.batchLaw) 1 (fun k : ℕ ↦ (k : ℝ))
    pc.pgfKDeriv pc.pgfKDeriv2
    (fun w _ ↦ by rw [pgfKDeriv_def])
    (fun w _ ↦ by
      rw [pgfKDeriv2_def]; refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
      rcases k with _ | k
      · simp
      · simp)
    (fun w hw ↦ pc.integrable_natCast_batchLaw.mono' (by fun_prop) (ae_of_all _ fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k)
        (pow_le_one₀ (abs_nonneg w) (abs_le.mpr hw))))
    (pc.integrable_secondFact_batchLaw.mono' (by fun_prop) (ae_of_all _ fun k ↦ by
      rcases k with _ | k
      · simp
      · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity),
          Nat.cast_sub (Nat.succ_pos k)]
        simp))
    z ⟨hz.1.le, hz.2.le⟩).hasDerivAt (Icc_mem_nhds hz.1 hz.2)

/-- Integral identity $\int_0^1 \tilde{K}(u)\,\mathrm{d}u = \mathbb{E}[1/(K+1)]$. -/
theorem integral_pgfK_eq_invBatchSuccMean (pc : PollingCircle) :
    ∫ u in (0 : ℝ)..1, pc.pgfK u = pc.invBatchSuccMean := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  have hprod_eq : μ₀.prod pc.batchLaw =
      (volume.prod pc.batchLaw).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    simpa [μ₀] using (Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.univ : Set ℕ)
      (μ := volume) (ν := pc.batchLaw))
  have hint : Integrable (Function.uncurry fun u (k : ℕ) ↦ u ^ k) (μ₀.prod pc.batchLaw) := by
    refine ⟨(measurable_fst.pow measurable_snd).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    rw [hprod_eq]
    refine (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun p hp ↦ ?_
    rw [Function.uncurry, Real.norm_eq_abs, abs_pow, abs_of_nonneg hp.1.1]
    exact pow_le_one₀ hp.1.1 hp.1.2
  rw [← integral_Icc_eq_interval zero_le_one]
  calc ∫ u in Set.Icc (0 : ℝ) 1, pc.pgfK u
        = ∫ u, ∫ k : ℕ, u ^ k ∂pc.batchLaw ∂μ₀ := by
            simp only [pgfK_def, TauCeti.Probability.pgf_def, id_eq]; rfl
    _ = ∫ k : ℕ, ∫ u, u ^ k ∂μ₀ ∂pc.batchLaw := MeasureTheory.integral_integral_swap hint
    _ = ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂pc.batchLaw := integral_congr_ae (ae_of_all _ fun k ↦ by
          change (∫ u in Set.Icc (0 : ℝ) 1, u ^ k) = ((k : ℝ) + 1)⁻¹
          rw [integral_Icc_eq_interval zero_le_one, integral_pow]; simp)
    _ = pc.invBatchSuccMean := (invBatchSuccMean_def pc).symm

/-- Integral identity $\int_0^1 (1 - \tilde{K}(u))\,\mathrm{d}u = \mathbb{E}[K/(K+1)]$. -/
theorem integral_one_sub_pgfK_eq_batchRatioMean (pc : PollingCircle) :
    ∫ u in (0 : ℝ)..1, (1 - pc.pgfK u) = pc.batchRatioMean := by
  have hcont : ContinuousOn pc.pgfK (Set.Icc 0 1) :=
    fun u hu ↦ (pc.hasDerivWithinAt_pgfK hu).continuousWithinAt
  have hint : IntervalIntegrable pc.pgfK volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont).intervalIntegrable
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const,
    pc.integral_pgfK_eq_invBatchSuccMean]
  simp only [sub_zero, smul_eq_mul, mul_one]
  linarith [pc.invBatchSuccMean_add_batchRatioMean]

/-- Integral identity $\int_0^1 u \tilde{K}'(u)\,\mathrm{d}u = \mathbb{E}[K/(K+1)]$. -/
theorem integral_mul_pgfKDeriv_eq_batchRatioMean (pc : PollingCircle) :
    ∫ u in (0 : ℝ)..1, u * pc.pgfKDeriv u = pc.batchRatioMean := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  have hprod_eq : μ₀.prod pc.batchLaw =
      (volume.prod pc.batchLaw).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    simpa [μ₀] using (Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.univ : Set ℕ)
      (μ := volume) (ν := pc.batchLaw))
  have hm_cast : Measurable (fun k : ℕ ↦ (k : ℝ)) := Measurable.of_discrete
  have hint : Integrable (Function.uncurry fun u (k : ℕ) ↦ (k : ℝ) * u ^ k)
      (μ₀.prod pc.batchLaw) := by
    refine ((integrable_const (1 : ℝ)).mul_prod pc.integrable_natCast_batchLaw).mono'
      (((hm_cast.comp measurable_snd).mul (measurable_fst.pow measurable_snd)).aestronglyMeasurable)
      ?_
    rw [hprod_eq]
    refine (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun p hp ↦ ?_
    rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg p.2), abs_pow,
      abs_of_nonneg hp.1.1]
    have hpow : p.1 ^ p.2 ≤ 1 := pow_le_one₀ hp.1.1 hp.1.2
    simpa [one_mul] using mul_le_of_le_one_right (Nat.cast_nonneg p.2) hpow
  rw [← integral_Icc_eq_interval zero_le_one]
  calc ∫ u in Set.Icc (0 : ℝ) 1, u * pc.pgfKDeriv u
        = ∫ u, ∫ k : ℕ, (k : ℝ) * u ^ k ∂pc.batchLaw ∂μ₀ := by
            refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
            rw [pgfKDeriv_def, ← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
            rcases k with _ | k
            · simp
            · simp [pow_succ]; ring
    _ = ∫ k : ℕ, ∫ u, (k : ℝ) * u ^ k ∂μ₀ ∂pc.batchLaw :=
          MeasureTheory.integral_integral_swap hint
    _ = ∫ k : ℕ, (k : ℝ) / ((k : ℝ) + 1) ∂pc.batchLaw := integral_congr_ae (ae_of_all _ fun k ↦ by
          change (∫ u in Set.Icc (0 : ℝ) 1, (k : ℝ) * u ^ k) = (k : ℝ) / ((k : ℝ) + 1)
          rw [integral_Icc_eq_interval zero_le_one, intervalIntegral.integral_const_mul,
            integral_pow]; simp; ring)
    _ = pc.batchRatioMean := (batchRatioMean_def pc).symm

/-! ### Service-Time LST $\phi_B(\omega)$ and Its Derivatives -/

/-- Laplace–Stieltjes transform $\phi_B(\omega) = \mathbb{E}[\exp(-\omega B)]$ of service time. -/
def lstB (pc : PollingCircle) (ω : ℝ) : ℝ := TauCeti.laplaceTransform pc.serviceLaw ω

/-- Definitional formula for `PollingCircle.lstB`. -/
theorem lstB_def (pc : PollingCircle) (ω : ℝ) :
    pc.lstB ω = TauCeti.laplaceTransform pc.serviceLaw ω := (rfl)

/-- Evaluating $\phi_B$ at `0` gives `1`. -/
@[simp]
theorem lstB_zero (pc : PollingCircle) : pc.lstB 0 = 1 := by
  rw [lstB_def, TauCeti.laplaceTransform_zero, measureReal_def]; simp

/-- Nonnegativity of $\phi_B(\omega)$. -/
theorem lstB_nonneg (pc : PollingCircle) (ω : ℝ) : 0 ≤ pc.lstB ω :=
  TauCeti.laplaceTransform_nonneg pc.serviceLaw ω

/-- Upper bound $\phi_B(\omega) \le 1$ for $\omega \ge 0$. -/
theorem lstB_le_one (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) : pc.lstB ω ≤ 1 := by
  rw [lstB_def, TauCeti.laplaceTransform_apply]
  calc ∫ b : ℝ≥0, Real.exp (-(ω * (b : ℝ))) ∂pc.serviceLaw
        ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂pc.serviceLaw :=
          integral_mono (TauCeti.integrable_exp_neg_mul pc.serviceLaw hω) (integrable_const 1)
            fun b ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hω b.coe_nonneg))
    _ = 1 := by simp

/-- Strict bound $\phi_B(\omega) < 1$ for $\omega > 0$, since $\mathbb{E}[B] > 0$. -/
theorem lstB_lt_one (pc : PollingCircle) {ω : ℝ} (hω : 0 < ω) : pc.lstB ω < 1 := by
  by_contra! hge
  have heq1 : pc.lstB ω = 1 := le_antisymm (pc.lstB_le_one hω.le) hge
  have hexp_int : Integrable (fun b : ℝ≥0 ↦ Real.exp (-(ω * (b : ℝ)))) pc.serviceLaw :=
    TauCeti.integrable_exp_neg_mul pc.serviceLaw hω.le
  have hzero : ∫ b : ℝ≥0, (1 - Real.exp (-(ω * (b : ℝ)))) ∂pc.serviceLaw = 0 := by
    rw [integral_sub (integrable_const 1) hexp_int, integral_const, smul_eq_mul, mul_one,
      measureReal_def, measure_univ, ENNReal.toReal_one, ← TauCeti.laplaceTransform_apply,
      ← lstB_def, heq1, sub_self]
  have hae : ∀ᵐ b : ℝ≥0 ∂pc.serviceLaw, (1 : ℝ) - Real.exp (-(ω * (b : ℝ))) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun b : ℝ≥0 ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hω.le b.coe_nonneg))))
      ((integrable_const (1 : ℝ)).sub hexp_int)).mp hzero
  have hb0 : ∀ᵐ b : ℝ≥0 ∂pc.serviceLaw, (b : ℝ) = 0 := hae.mono fun b hb ↦ by
    have he1 : Real.exp (-(ω * (b : ℝ))) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have hmul : ω * (b : ℝ) = 0 := by linarith [Real.exp_injective he1]
    exact (mul_eq_zero.mp hmul).resolve_left hω.ne'
  have hmean0 : pc.meanService = 0 := by
    rw [meanService_def, integral_eq_zero_of_ae hb0]
  linarith [pc.meanService_pos]

/-- Mean-value bound $1 - \phi_B(\omega) \le \mathbb{E}[B]\omega$ for $\omega \ge 0$. -/
theorem one_sub_lstB_le (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    1 - pc.lstB ω ≤ pc.meanService * ω := by
  rw [lstB_def, TauCeti.laplaceTransform_apply, meanService_def, ← integral_mul_const]
  calc (1 : ℝ) - ∫ b : ℝ≥0, Real.exp (-(ω * (b : ℝ))) ∂pc.serviceLaw
        = ∫ b : ℝ≥0, (1 - Real.exp (-(ω * (b : ℝ)))) ∂pc.serviceLaw := by
          rw [integral_sub (integrable_const 1) (TauCeti.integrable_exp_neg_mul pc.serviceLaw hω)]
          simp
    _ ≤ ∫ b : ℝ≥0, (b : ℝ) * ω ∂pc.serviceLaw :=
          integral_mono ((integrable_const 1).sub (TauCeti.integrable_exp_neg_mul pc.serviceLaw hω))
            (pc.integrable_coe_serviceLaw.mul_const ω) fun b ↦ by
              linarith [Real.add_one_le_exp (-(ω * (b : ℝ)))]

/-- Closed-half-line complete monotonicity of $\phi_B$. -/
theorem isContinuousCompletelyMonotoneOnIoi_lstB (pc : PollingCircle) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi pc.lstB :=
  TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform pc.serviceLaw

/-- First negated moment kernel $-\mathbb{E}[B \exp(-\omega B)]$. -/
def lstBDeriv (pc : PollingCircle) (ω : ℝ) : ℝ :=
  - ∫ b : ℝ≥0, (b : ℝ) * Real.exp (-(ω * (b : ℝ))) ∂pc.serviceLaw

/-- Definitional formula for `PollingCircle.lstBDeriv`. -/
theorem lstBDeriv_def (pc : PollingCircle) (ω : ℝ) :
    pc.lstBDeriv ω = - ∫ b : ℝ≥0, (b : ℝ) * Real.exp (-(ω * (b : ℝ))) ∂pc.serviceLaw := (rfl)

/-- Second moment kernel $\mathbb{E}[B^2 \exp(-\omega B)]$. -/
def lstBDeriv2 (pc : PollingCircle) (ω : ℝ) : ℝ :=
  ∫ b : ℝ≥0, (b : ℝ) ^ 2 * Real.exp (-(ω * (b : ℝ))) ∂pc.serviceLaw

/-- Definitional formula for `PollingCircle.lstBDeriv2`. -/
theorem lstBDeriv2_def (pc : PollingCircle) (ω : ℝ) :
    pc.lstBDeriv2 ω = ∫ b : ℝ≥0, (b : ℝ) ^ 2 * Real.exp (-(ω * (b : ℝ))) ∂pc.serviceLaw := (rfl)

@[simp]
theorem lstBDeriv_zero (pc : PollingCircle) : pc.lstBDeriv 0 = -pc.meanService := by
  simp [lstBDeriv_def, meanService_def]

@[simp]
theorem lstBDeriv2_zero (pc : PollingCircle) : pc.lstBDeriv2 0 = pc.secondService := by
  simp [lstBDeriv2_def, secondService_def]

private lemma integrable_coe_mul_exp_neg_mul (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    Integrable (fun b : ℝ≥0 ↦ (b : ℝ) * Real.exp (-(ω * (b : ℝ)))) pc.serviceLaw := by
  refine pc.integrable_coe_serviceLaw.mono' (by fun_prop) (ae_of_all _ fun b ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg b.coe_nonneg, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right b.coe_nonneg
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hω b.coe_nonneg)))

/-- Right-differentiability of `pc.lstB` on `[0, ∞)` with derivative `pc.lstBDeriv`. -/
theorem hasDerivWithinAt_lstB (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    HasDerivWithinAt pc.lstB (pc.lstBDeriv ω) (Set.Ici 0) ω := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let l : Filter ℝ := 𝓝[Set.Ici (0 : ℝ) \ {ω}] ω
  have hslope_eq : (fun ω' ↦ slope pc.lstB ω ω') =ᶠ[l]
      fun ω' ↦ ∫ b : ℝ≥0, slope (fun t ↦ Real.exp (-(t * (b : ℝ)))) ω ω' ∂pc.serviceLaw := by
    filter_upwards [eventually_mem_nhdsWithin] with ω' hω'
    have h1 := TauCeti.integrable_exp_neg_mul pc.serviceLaw hω'.1
    have h2 := TauCeti.integrable_exp_neg_mul pc.serviceLaw hω
    rw [slope_def_field, div_eq_inv_mul, lstB_def, lstB_def,
      TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply, ← integral_sub h1 h2,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun b ↦ by
      dsimp only; rw [slope_def_field, div_eq_inv_mul])
  have hlim : Tendsto
      (fun ω' ↦ ∫ b : ℝ≥0, slope (fun t ↦ Real.exp (-(t * (b : ℝ)))) ω ω' ∂pc.serviceLaw) l
      (𝓝 (pc.lstBDeriv ω)) := by
    rw [lstBDeriv_def, ← integral_neg]
    refine tendsto_integral_filter_of_dominated_convergence (fun b : ℝ≥0 ↦ (b : ℝ))
      (Eventually.of_forall fun ω' ↦ by simp only [slope_def_field]; fun_prop) ?_
      pc.integrable_coe_serviceLaw ?_
    · filter_upwards [eventually_mem_nhdsWithin] with ω' hω'
      refine ae_of_all _ fun b ↦ ?_
      have hne : ω' ≠ ω := hω'.2
      have hder : ∀ t ∈ Set.Icc (min ω ω') (max ω ω'),
          HasDerivAt (fun x ↦ Real.exp (-(x * (b : ℝ))))
            (-(b : ℝ) * Real.exp (-(t * (b : ℝ)))) t := fun t _ ↦ by
        have h := (((hasDerivAt_id t).mul_const (b : ℝ)).neg).exp
        simpa [mul_comm] using h
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.exp (-(t * (b : ℝ))))
        (fun t ↦ -(b : ℝ) * Real.exp (-(t * (b : ℝ)))) (min_lt_max.mpr hne.symm)
        (Continuous.continuousOn (by fun_prop)) (fun t ht ↦ hder t ⟨ht.1.le, ht.2.le⟩)
      have hc0 : 0 ≤ c := (lt_of_le_of_lt (le_min hω hω'.1) hc_mem.1).le
      have hbd_c : |-(b : ℝ) * Real.exp (-(c * (b : ℝ)))| ≤ (b : ℝ) := by
        rw [abs_mul, abs_neg, abs_of_nonneg b.coe_nonneg, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right b.coe_nonneg
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc0 b.coe_nonneg)))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hc_eq
        have hs : slope (fun t ↦ Real.exp (-(t * (b : ℝ)))) ω ω' =
            (Real.exp (-(ω * (b : ℝ))) - Real.exp (-(ω' * (b : ℝ)))) / (ω - ω') := by
          rw [slope_def_field]; field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
        rw [Real.norm_eq_abs, hs, ← hc_eq]; exact hbd_c
      · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hc_eq
        rw [Real.norm_eq_abs, slope_def_field, ← hc_eq]; exact hbd_c
    · refine ae_of_all _ fun b ↦ ?_
      have hd : HasDerivAt (fun t ↦ Real.exp (-(t * (b : ℝ))))
          (-((b : ℝ) * Real.exp (-(ω * (b : ℝ))))) ω := by
        simpa [neg_mul, mul_comm] using (((hasDerivAt_id ω).mul_const (b : ℝ)).neg).exp
      exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono ω (fun _ h ↦ h.2))
  exact hlim.congr' hslope_eq.symm

/-- Right-differentiability of `pc.lstBDeriv` on `[0, ∞)` with derivative `pc.lstBDeriv2`. -/
theorem hasDerivWithinAt_lstBDeriv (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    HasDerivWithinAt pc.lstBDeriv (pc.lstBDeriv2 ω) (Set.Ici 0) ω := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let l : Filter ℝ := 𝓝[Set.Ici (0 : ℝ) \ {ω}] ω
  have hslope_eq : (fun ω' ↦ slope pc.lstBDeriv ω ω') =ᶠ[l]
      fun ω' ↦ ∫ b : ℝ≥0,
        slope (fun t ↦ -((b : ℝ) * Real.exp (-(t * (b : ℝ))))) ω ω' ∂pc.serviceLaw := by
    filter_upwards [eventually_mem_nhdsWithin] with ω' hω'
    have h1 : Integrable (fun b : ℝ≥0 ↦ -((b : ℝ) * Real.exp (-(ω' * (b : ℝ))))) pc.serviceLaw :=
      (pc.integrable_coe_mul_exp_neg_mul hω'.1).neg
    have h2 : Integrable (fun b : ℝ≥0 ↦ -((b : ℝ) * Real.exp (-(ω * (b : ℝ))))) pc.serviceLaw :=
      (pc.integrable_coe_mul_exp_neg_mul hω).neg
    have hneg1 : -∫ b : ℝ≥0, (b : ℝ) * Real.exp (-(ω' * (b : ℝ))) ∂pc.serviceLaw =
        ∫ b : ℝ≥0, -((b : ℝ) * Real.exp (-(ω' * (b : ℝ)))) ∂pc.serviceLaw :=
      (integral_neg _).symm
    have hneg2 : -∫ b : ℝ≥0, (b : ℝ) * Real.exp (-(ω * (b : ℝ))) ∂pc.serviceLaw =
        ∫ b : ℝ≥0, -((b : ℝ) * Real.exp (-(ω * (b : ℝ)))) ∂pc.serviceLaw :=
      (integral_neg _).symm
    rw [slope_def_field, div_eq_inv_mul, lstBDeriv_def, lstBDeriv_def, hneg1, hneg2,
      ← integral_sub h1 h2, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun b ↦ by
      dsimp only; rw [slope_def_field, div_eq_inv_mul])
  have hlim : Tendsto
      (fun ω' ↦ ∫ b : ℝ≥0,
        slope (fun t ↦ -((b : ℝ) * Real.exp (-(t * (b : ℝ))))) ω ω' ∂pc.serviceLaw) l
      (𝓝 (pc.lstBDeriv2 ω)) := by
    rw [lstBDeriv2_def]
    refine tendsto_integral_filter_of_dominated_convergence (fun b : ℝ≥0 ↦ (b : ℝ) ^ 2)
      (Eventually.of_forall fun ω' ↦ by simp only [slope_def_field]; fun_prop) ?_ pc.hservice_sq ?_
    · filter_upwards [eventually_mem_nhdsWithin] with ω' hω'
      refine ae_of_all _ fun b ↦ ?_
      have hne : ω' ≠ ω := hω'.2
      have hder : ∀ t ∈ Set.Icc (min ω ω') (max ω ω'),
          HasDerivAt (fun x ↦ -((b : ℝ) * Real.exp (-(x * (b : ℝ)))))
            ((b : ℝ) ^ 2 * Real.exp (-(t * (b : ℝ)))) t := fun t _ ↦ by
        have h := ((((hasDerivAt_id t).mul_const (b : ℝ)).neg).exp.const_mul (b : ℝ)).neg
        convert h using 1
        · ext x; simp
        · dsimp; ring
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ -((b : ℝ) * Real.exp (-(t * (b : ℝ)))))
        (fun t ↦ (b : ℝ) ^ 2 * Real.exp (-(t * (b : ℝ)))) (min_lt_max.mpr hne.symm)
        (Continuous.continuousOn (by fun_prop)) (fun t ht ↦ hder t ⟨ht.1.le, ht.2.le⟩)
      have hc0 : 0 ≤ c := (lt_of_le_of_lt (le_min hω hω'.1) hc_mem.1).le
      have hbd_c : |(b : ℝ) ^ 2 * Real.exp (-(c * (b : ℝ)))| ≤ (b : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc0 b.coe_nonneg)))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hc_eq
        have hs : slope (fun t ↦ -((b : ℝ) * Real.exp (-(t * (b : ℝ))))) ω ω' =
            (-((b : ℝ) * Real.exp (-(ω * (b : ℝ)))) -
              (-((b : ℝ) * Real.exp (-(ω' * (b : ℝ)))))) / (ω - ω') := by
          rw [slope_def_field]; field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
        rw [Real.norm_eq_abs, hs, ← hc_eq]; exact hbd_c
      · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hc_eq
        rw [Real.norm_eq_abs, slope_def_field, ← hc_eq]; exact hbd_c
    · refine ae_of_all _ fun b ↦ ?_
      have hd : HasDerivAt (fun t ↦ -((b : ℝ) * Real.exp (-(t * (b : ℝ)))))
          ((b : ℝ) ^ 2 * Real.exp (-(ω * (b : ℝ)))) ω := by
        have h := ((((hasDerivAt_id ω).mul_const (b : ℝ)).neg).exp.const_mul (b : ℝ)).neg
        convert h using 1
        · ext x; simp
        · dsimp; ring
      exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono ω (fun _ h ↦ h.2))
  exact hlim.congr' hslope_eq.symm

end PollingCircle

end Papers.arxiv_2503_04448
