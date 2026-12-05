module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences
public import Papers.arxiv_2507_11387.NegEnergyFourier
public import Papers.arxiv_2507_11387.Whitening

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2507_11387.EnergyFourier
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Genuine-Carrier Counterexamples for `arXiv:2507.11387v1`

Formal counterexamples on canonical Euclidean probability carriers satisfying every standing
assumption of Auricchio, Brigati, Giudici, and Toscani, `"From Kinetic Theory to AI: a Rediscovery
of High-Dimensional Divergences and Their Properties"` (`arXiv:2507.11387v1`), under standard Lean
axioms.

## Main declarations (synced with `README.md` `## Formalization Notes`, Items 1–8)

- Item 1 (Sec. 6.3 Remark `L1871`, `L1891`): `cramerDiv_ne_rawEnergyQuadForm_one_dirac`,
  `energyDiv_one_ne_gini_rhs_dirac`.
- Items 2 & 3 (`L2069`, `L2074`): `negEnergy_dirac_hasFiniteMoment_fourierSqEDist_top`,
  `negEnergy_fourier_missing_two_pi_pow`.
- Items 4 & 5 (`L2179–2181`, `L2207`, `L2237`):
  `higherEnergy_three_moment_threshold_counterexample`, `energyQuadForm_two_neg_and_not_metric`,
  `energyDiv_five_not_convSubadditive`, `energyDiv_five_not_convexConvSubadditive`.
- Item 6 (`L2396–2405`): `wasserstein_fourier_signed_moment_counterexample`.
- Item 7 (`L2700–2718`): `badZcaSqrtMat`, `badZcaSqrtSelector`, `badZcaCorProc`,
  `badZcaCorProc_isScaleStableOn`, `badZcaCorProc_not_whitening`.
- Item 8 (`L2988–3022`): `gaussianShiftFamily`, `energySq_one_unbiased_gaussianShiftFamily`,
  `zcaCorr_energySq_one_biased_gaussian_N2`, `cholesky_energySq_one_biased_gaussian_N2`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators Matrix

namespace Papers.arxiv_2507_11387

/-! ### Shared Dirac, Moment, and Fourier-Box Helpers -/

section Helpers

private lemma hasRealMoment_probDirac {n : ℕ} (r : ℝ) (x : EuclidVec n) :
    HasRealMoment r (probDirac x) := by
  rw [hasRealMoment_iff, probDirac_toMeasure]; exact integrable_dirac eNorm_lt_top

private lemma probConv_probDirac {n : ℕ} (x y : EuclidVec n) :
    probConv (probDirac x) (probDirac y) = probDirac (x + y) :=
  ProbabilityMeasure.toMeasure_injective (by simp)

private lemma probScale_probDirac {n : ℕ} (c : ℝ) (x : EuclidVec n) :
    probScale c (probDirac x) = probDirac (c • x) :=
  ProbabilityMeasure.toMeasure_injective (by simp)

private lemma energyCrossIntegral_probDirac_probDirac {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x y : EuclidVec n) : energyCrossIntegral α (probDirac x) (probDirac y) = ‖x - y‖ ^ α := by
  rw [energyCrossIntegral_probDirac_left hα (hasRealMoment_probDirac α y) x,
    probDirac_toMeasure, integral_dirac]

private lemma rawEnergyQuadForm_probDirac_zero_smul {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α)
    {c : ℝ} (hc : 0 ≤ c) :
    rawEnergyQuadForm α (probDirac (0 : EuclidVec n))
        (probDirac (c • EuclideanSpace.single 0 1)) = energySign α * (2 * c ^ α) := by
  let e0 : EuclidVec n := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  rw [rawEnergyQuadForm_def, energyCrossIntegral_probDirac_probDirac hα.le 0 (c • e0),
    energyCrossIntegral_probDirac_probDirac hα.le 0 0,
    energyCrossIntegral_probDirac_probDirac hα.le (c • e0) (c • e0)]
  simp only [zero_sub, sub_self, norm_zero, norm_neg, norm_smul, he0, mul_one, Real.norm_eq_abs,
    abs_of_nonneg hc, Real.zero_rpow hα.ne']; ring

private lemma charFunNeg_probDirac_zero {n : ℕ} (ξ : EuclidVec n) :
    charFunNeg (probDirac 0) ξ = 1 := by
  rw [charFunNeg_apply, probDirac_toMeasure, integral_dirac]; simp

private lemma charFunNeg_probDirac_single_zero {n : ℕ} [NeZero n] (ξ : EuclidVec n) :
    charFunNeg (probDirac (EuclideanSpace.single 0 1)) ξ =
      Complex.exp (-((ξ 0 : ℂ) * Complex.I)) := by
  rw [charFunNeg_apply, probDirac_toMeasure, integral_dirac]
  simp [EuclideanSpace.inner_single_left]

private lemma norm_one_sub_cexp_neg_I_sq (t : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-((t : ℂ) * Complex.I))‖ ^ 2 = 2 - 2 * Real.cos t := by
  have hexp : -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, zero_sub]
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  nlinarith

private lemma energySign_three : energySign 3 = -1 := by
  rw [energySign_def, ite_eq_left_iff.mpr (by norm_num),
    show Int.floor ((3 : ℝ) / 2) = 1 from Int.floor_eq_iff.mpr (by norm_num), zpow_one]

private lemma energySign_five : energySign 5 = 1 := by
  rw [energySign_def, ite_eq_left_iff.mpr (by norm_num),
    show Int.floor ((5 : ℝ) / 2) = 2 from Int.floor_eq_iff.mpr (by norm_num)]; norm_num

private lemma volume_preimage_ofLp_Icc {n : ℕ} [NeZero n] (a b : Fin n → ℝ) :
    volume (WithLp.ofLp ⁻¹' Set.Icc a b : Set (EuclidVec n)) =
      ENNReal.ofReal (b 0 - a 0) *
        ∏ i ∈ Finset.univ.erase (0 : Fin n), ENNReal.ofReal (b i - a i) := by
  have hmp := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet
  rw [show volume (WithLp.ofLp ⁻¹' Set.Icc a b : Set (EuclidVec n)) =
      volume (Set.Icc a b) from hmp, Real.volume_Icc_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)]

private lemma norm_le_of_coord_le {n : ℕ} (ξ : EuclidVec n) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i : Fin n, |ξ i| ≤ R) : ‖ξ‖ ≤ √(n : ℝ) * R := by
  have hsq_le : ‖ξ‖ ^ 2 ≤ (√(n : ℝ) * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖ξ i‖ ^ 2
        ≤ ∑ _ : Fin n, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = (n : ℝ) * R ^ 2 := by simp
      _ = (√(n : ℝ) * R) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact le_of_sq_le_sq hsq_le (by positivity)

private lemma pairwise_disjoint_ofLp_Icc {n : ℕ} [NeZero n] {a b : ℕ → Fin n → ℝ}
    (h : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → b j₁ 0 < a j₂ 0 ∨ b j₂ 0 < a j₁ 0) :
    Pairwise fun k₁ k₂ ↦
      Disjoint (WithLp.ofLp ⁻¹' Set.Icc (a k₁) (b k₁) : Set (EuclidVec n))
        (WithLp.ofLp ⁻¹' Set.Icc (a k₂) (b k₂)) := by
  have hord {j₁ j₂ : ℕ} (hlt : j₁ < j₂) {ξ : EuclidVec n}
      (h1 : ξ ∈ WithLp.ofLp ⁻¹' Set.Icc (a j₁) (b j₁))
      (h2 : ξ ∈ WithLp.ofLp ⁻¹' Set.Icc (a j₂) (b j₂)) : False := by
    rcases h hlt with h12 | h21 <;> linarith [h1.1 0, h1.2 0, h2.1 0, h2.2 0]
  exact fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
    (lt_or_gt_of_ne hne).elim (fun hlt ↦ hord hlt h1 h2) (fun hlt ↦ hord hlt h2 h1)

private lemma setLIntegral_ofReal_mul_le {n : ℕ} {S : Set (EuclidVec n)} (hS : MeasurableSet S)
    {f : EuclidVec n → ℝ≥0∞} {c a v : ℝ} (ha : 0 ≤ a) (hvol : volume S = ENNReal.ofReal v)
    (hca : c ≤ a * v) (hpt : ∀ ξ ∈ S, ENNReal.ofReal a ≤ f ξ) :
    ENNReal.ofReal c ≤ ∫⁻ ξ in S, f ξ := by
  calc ENNReal.ofReal c ≤ ENNReal.ofReal (a * v) := ENNReal.ofReal_le_ofReal hca
    _ = ENNReal.ofReal a * volume S := by rw [ENNReal.ofReal_mul ha, hvol]
    _ = ∫⁻ _ in S, ENNReal.ofReal a := (setLIntegral_const S _).symm
    _ ≤ ∫⁻ ξ in S, f ξ := setLIntegral_mono' hS hpt

private lemma fourierSqEDist_top_of_boxes {n : ℕ} (μ ν : ProbMeasure n) (s : ℝ)
    {S : ℕ → Set (EuclidVec n)} (hm : ∀ k, MeasurableSet (S k))
    (hd : Pairwise fun i j ↦ Disjoint (S i) (S j)) {g : ℕ → ℝ≥0∞}
    (hg : ∀ k, g k ≤ ∫⁻ ξ in S k, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s))
    (htop : ∑' k, g k = ⊤) : fourierSqEDist s μ ν = ⊤ := by
  rw [fourierSqEDist_def]; refine top_unique ?_
  calc ⊤ = ∑' k : ℕ, g k := htop.symm
    _ ≤ ∑' k : ℕ, ∫⁻ ξ in S k, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s) :=
        tsum_le_tsum hg
    _ = ∫⁻ ξ in ⋃ k : ℕ, S k, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s) := by
        rw [lintegral_iUnion₀ (fun k ↦ (hm k).nullMeasurableSet)
          (fun i j hij ↦ (hd hij).aedisjoint)]
    _ ≤ ∫⁻ ξ : EuclidVec n, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s) :=
        setLIntegral_le_lintegral _ _

end Helpers

/-! ### Item 1: Section 6.3 Remark (`L1871`, `L1891`) — Cramér & Gini Missing Squares -/

section Sec63CramerGini

/-- Counterexample for Section 6.3 Remark (`L1871`): on 1D point masses `δ_1` and `δ_4`,
`rawEnergyQuadForm 1 μ ν = 6`, while `cramerDiv μ ν = √3 ≠ 6` (the identity holds only after
squaring `Cr²`, with factor `2`). -/
theorem cramerDiv_ne_rawEnergyQuadForm_one_dirac :
    let e0 : EuclidVec 1 := EuclideanSpace.single 0 1
    let μ : ProbMeasure 1 := probDirac e0
    let ν : ProbMeasure 1 := probDirac ((4 : ℝ) • e0)
    HasRealMoment 1 μ ∧ HasRealMoment 1 ν ∧
      rawEnergyQuadForm 1 μ ν = 6 ∧ cramerDiv μ ν = √3 ∧
      cramerDiv μ ν ≠ rawEnergyQuadForm 1 μ ν := by
  intro e0 μ ν
  have hμ := hasRealMoment_probDirac 1 e0; have hν := hasRealMoment_probDirac 1 ((4 : ℝ) • e0)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hsub : e0 - (4 : ℝ) • e0 = (-3 : ℝ) • e0 := by
    nth_rw 1 [← one_smul ℝ e0]; rw [← sub_smul]; norm_num
  have hraw : rawEnergyQuadForm 1 μ ν = 6 := by
    rw [rawEnergyQuadForm_def, energySign_one, one_mul,
      energyCrossIntegral_probDirac_probDirac zero_le_one e0 ((4 : ℝ) • e0),
      energyCrossIntegral_probDirac_probDirac zero_le_one e0 e0,
      energyCrossIntegral_probDirac_probDirac zero_le_one ((4 : ℝ) • e0) ((4 : ℝ) • e0),
      hsub, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_neg (by norm_num)]; norm_num
  have hcr : cramerDiv μ ν = √3 := by
    have h2 : 2 * cramerSq μ ν = 6 :=
      (rawEnergyQuadForm_one_eq_two_mul_cramerSq hμ hν).symm.trans hraw
    rw [cramerDiv_def, show cramerSq μ ν = 3 by linarith]
  refine ⟨hμ, hν, hraw, hcr, fun h ↦ ?_⟩
  have hsq := congrArg (· ^ 2) h; rw [hcr, hraw, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Counterexample for Section 6.3 Remark (`L1891`): on 1D point masses `δ_1` and `δ_4` (both
with nonzero means), `2 GMD - 2 m_μ 𝒢(μ) - 2 m_ν 𝒢(ν) = 6`, whereas `ℰ_1(μ, ν) = √6 ≠ 6` (the
Gini expression equals `ℰ_1²`, not `ℰ_1`). -/
theorem energyDiv_one_ne_gini_rhs_dirac :
    let e0 : EuclidVec 1 := EuclideanSpace.single 0 1
    let μ : ProbMeasure 1 := probDirac e0
    let ν : ProbMeasure 1 := probDirac ((4 : ℝ) • e0)
    mean1D μ = 1 ∧ mean1D ν = 4 ∧ energyDiv 1 μ ν = √6 ∧
      2 * giniMeanDiff1D μ ν - 2 * mean1D μ * giniIndex1D μ - 2 * mean1D ν * giniIndex1D ν = 6 ∧
      energyDiv 1 μ ν ≠
        2 * giniMeanDiff1D μ ν - 2 * mean1D μ * giniIndex1D μ - 2 * mean1D ν * giniIndex1D ν := by
  intro e0 μ ν
  have hmμ : mean1D μ = 1 := by rw [mean1D_def, probDirac_toMeasure, integral_dirac]; simp [e0]
  have hmν : mean1D ν = 4 := by rw [mean1D_def, probDirac_toMeasure, integral_dirac]; simp [e0]
  obtain ⟨_, _, hraw, _, _⟩ := cramerDiv_ne_rawEnergyQuadForm_one_dirac
  have hg : 2 * giniMeanDiff1D μ ν - 2 * mean1D μ * giniIndex1D μ -
      2 * mean1D ν * giniIndex1D ν = 6 := by
    rw [← rawEnergyQuadForm_one_eq_gini (by rw [hmμ]; norm_num) (by rw [hmν]; norm_num), hraw]
  have he : energyDiv 1 μ ν = √6 := by
    rw [energyDiv_def, energySq_def, hraw, max_eq_left (by norm_num)]
  refine ⟨hmμ, hmν, he, hg, fun h ↦ ?_⟩
  have hsq := congrArg (· ^ 2) h; rw [he, hg, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

end Sec63CramerGini

/-! ### Items 2 & 3 (`L2069`, `L2074`) — Negative-Order Energy Distance -/

section NegEnergyErrata

/-- Item 2 (`L2069`): for any `n ≥ 1` and `0 < β < n`, the Dirac masses `δ_0` and `δ_{e₀}`
belong to `𝒫_p(ℝⁿ)` (`HasFiniteMoment p`, `p = 2n/(2n - β)`), yet both `energyCrossLIntegral (-β)`
and `fourierSqEDist (n - β)` diverge to `⊤`. Thus `L^p` Lebesgue density cannot be replaced by
finite `p`-th moment. -/
theorem negEnergy_dirac_hasFiniteMoment_fourierSqEDist_top {n : ℕ} [NeZero n] {β : ℝ}
    (hβ0 : 0 < β) (hβn : β < n) :
    let p : ℝ≥0∞ := ENNReal.ofReal (negEnergyExponent n β)
    let μ : ProbMeasure n := probDirac 0
    let ν : ProbMeasure n := probDirac (EuclideanSpace.single 0 1)
    HasFiniteMoment p μ ∧ HasFiniteMoment p ν ∧
      energyCrossLIntegral (-β) μ μ = ⊤ ∧
      fourierSqEDist ((n : ℝ) - β) μ ν = ⊤ := by
  intro p μ ν
  have hm (z : EuclidVec n) : HasFiniteMoment p (probDirac z) :=
    hasFiniteMoment_iff.mpr (probDirac_toMeasure z ▸ TauCeti.hasFiniteMoment_dirac p z)
  have hcross : energyCrossLIntegral (-β) μ μ = ⊤ := by
    rw [energyCrossLIntegral_def, probDirac_toMeasure,
      lintegral_prod _ (Continuous.measurable (by fun_prop)).aemeasurable]
    simp [ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβ0)]
  let a : ℕ → Fin n → ℝ := fun k i ↦ if i = 0 then 2 * (k : ℝ) * Real.pi + Real.pi - 1 else 0
  let b : ℕ → Fin n → ℝ :=
    fun k i ↦ if i = 0 then 2 * (k : ℝ) * Real.pi + Real.pi + 1 else (k : ℝ) + 1
  let B : ℕ → Set (EuclidVec n) := fun k ↦ WithLp.ofLp ⁻¹' Set.Icc (a k) (b k)
  have hB_meas (k : ℕ) : MeasurableSet (B k) :=
    measurableSet_Icc.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  have hB_disj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂) :=
    pairwise_disjoint_ofLp_Icc fun {j₁ j₂} hlt ↦ Or.inl <| by
      have hj : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      simp only [a, b, ↓reduceIte]; nlinarith [Real.two_le_pi]
  have hvol (k : ℕ) : volume (B k) = ENNReal.ofReal (2 * ((k : ℝ) + 1) ^ ((n : ℝ) - 1)) := by
    rw [volume_preimage_ofLp_Icc, show b k 0 - a k 0 = 2 by simp only [a, b, ↓reduceIte]; ring,
      Finset.prod_congr rfl fun i hi ↦ show ENNReal.ofReal (b k i - a k i) =
        ENNReal.ofReal ((k : ℝ) + 1) by simp [a, b, (Finset.mem_erase.mp hi).1],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul zero_le_two,
      ← Real.rpow_natCast ((k : ℝ) + 1),
      Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos n)), Nat.cast_one]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let C : ℝ := 8 * √(n : ℝ); have hC_pos : 0 < C := by positivity
  let c₀ : ℝ := 2 * C ^ (-((n : ℝ) - β)); have hc₀_pos : 0 < c₀ := by positivity
  have hB_lower (k : ℕ) : ENNReal.ofReal (c₀ * ((k : ℝ) + 1) ^ (β - 1)) ≤
      ∫⁻ ξ in B k, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-((n : ℝ) - β)) := by
    have hpt (ξ : EuclidVec n) (hξ : ξ ∈ B k) :
        ENNReal.ofReal ((C * ((k : ℝ) + 1)) ^ (-((n : ℝ) - β))) ≤
          ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-((n : ℝ) - β)) := by
      have hξ0_lo : 2 * (k : ℝ) * Real.pi + Real.pi - 1 ≤ ξ 0 := (hξ.1 0).trans' (by simp [a])
      have hξ0_hi : ξ 0 ≤ 2 * (k : ℝ) * Real.pi + Real.pi + 1 := (hξ.2 0).trans_eq (by simp [b])
      have hcos : Real.cos (ξ 0) ≤ 0 := by
        let u : ℝ := ξ 0 - (2 * (k : ℝ) * Real.pi + Real.pi)
        have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [show ξ 0 = (u + Real.pi) + (k : ℝ) * (2 * Real.pi) by dsimp only [u]; ring,
          Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
        nlinarith [Real.one_sub_sq_div_two_le_cos (x := u), abs_le.mp hu_abs]
      have hcf_ge : (1 : ℝ≥0∞) ≤ ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 := by
        rw [charFunNeg_probDirac_zero, charFunNeg_probDirac_single_zero, ← ENNReal.ofReal_one,
          ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_one_sub_cexp_neg_I_sq]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hcoord_bd (i : Fin n) : |ξ i| ≤ 8 * ((k : ℝ) + 1) := by
        by_cases hi : i = 0
        · subst hi
          rw [abs_of_nonneg (by nlinarith [Real.two_le_pi])]; nlinarith [Real.pi_lt_four]
        · have hhi : ξ i ≤ (k : ℝ) + 1 := (hξ.2 i).trans_eq (by simp [b, hi])
          rw [abs_of_nonneg ((hξ.1 i).trans' (by simp [a, hi]))]
          linarith [hhi, show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
      have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (lt_of_lt_of_le
        (by nlinarith [Real.two_le_pi]) (le_abs_self (ξ 0))) (PiLp.norm_apply_le ξ 0)
      have hrpow_ge :
          ENNReal.ofReal ((C * ((k : ℝ) + 1)) ^ (-((n : ℝ) - β))) ≤ ‖ξ‖ₑ ^ (-((n : ℝ) - β)) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hξ_pos]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hξ_pos
          ((norm_le_of_coord_le ξ (by positivity) hcoord_bd).trans_eq (by dsimp only [C]; ring))
          (neg_nonpos.mpr (sub_pos.mpr hβn).le))
      simpa using mul_le_mul' hcf_ge hrpow_ge
    refine setLIntegral_ofReal_mul_le (hB_meas k) (by positivity) (hvol k) (le_of_eq ?_) hpt
    dsimp only [c₀]
    rw [Real.mul_rpow hC_pos.le (by positivity),
      show C ^ (-((n : ℝ) - β)) * ((k : ℝ) + 1) ^ (-((n : ℝ) - β)) *
          (2 * ((k : ℝ) + 1) ^ ((n : ℝ) - 1)) = 2 * C ^ (-((n : ℝ) - β)) *
          (((k : ℝ) + 1) ^ (-((n : ℝ) - β)) * ((k : ℝ) + 1) ^ ((n : ℝ) - 1)) by ring,
      ← Real.rpow_add (by positivity)]
    congr 2; ring
  have hsum_top : ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) = ⊤ := by
    let f : ℕ → ℝ≥0 := fun k ↦ ⟨((k + 1 : ℕ) : ℝ)⁻¹, by positivity⟩
    have hf_coe : (fun k : ℕ ↦ (f k : ℝ≥0∞)) = fun k ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) :=
      funext fun k ↦ (ENNReal.ofReal_coe_nnreal).symm
    rw [← hf_coe, ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
    change ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹)
    rw [summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1]; exact Real.not_summable_natCast_inv
  have hsum_c_top : ∑' k : ℕ, ENNReal.ofReal (c₀ * ((k : ℝ) + 1) ^ (β - 1)) = ⊤ := by
    refine top_unique ?_
    calc ⊤ = ENNReal.ofReal c₀ * ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) := by
          rw [hsum_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₀_pos).ne']
      _ = ∑' k : ℕ, ENNReal.ofReal c₀ * ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (c₀ * ((k : ℝ) + 1) ^ (β - 1)) := tsum_le_tsum fun k ↦ by
          rw [← ENNReal.ofReal_mul hc₀_pos.le]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc₀_pos.le)
          rw [← Real.rpow_neg_one, Nat.cast_add, Nat.cast_one]
          exact Real.rpow_le_rpow_of_exponent_le
            (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]) (by linarith)
  exact ⟨hm 0, hm _, hcross,
    fourierSqEDist_top_of_boxes μ ν ((n : ℝ) - β) hB_meas hB_disj hB_lower hsum_c_top⟩

/-- Item 3 (`L2074`): for any `n ≥ 1` and `0 < β < n`, Eq. `(eq:fourier_negative_energy)`
omits `(2π)⁻ⁿ` and therefore disagrees with `rawEnergyQuadForm (-β)` on `μ = N(0, I)` and
`ν = 2 # N(0, I)`. -/
theorem negEnergy_fourier_missing_two_pi_pow {n : ℕ} [NeZero n] {β : ℝ}
    (hβ0 : 0 < β) (hβn : β < n) :
    let p : ℝ≥0∞ := ENNReal.ofReal (negEnergyExponent n β)
    let μ : ProbMeasure n := stdGaussianProb n
    let ν : ProbMeasure n := probScale 2 (stdGaussianProb n)
    HasDensityInLp p μ ∧ HasDensityInLp p ν ∧
      rawEnergyQuadForm (-β) μ ν ≠
        (Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) - β) *
          Real.Gamma (((n : ℝ) - β) / 2) / Real.Gamma (β / 2)) *
          (fourierSqEDist ((n : ℝ) - β) μ ν).toReal := by
  intro p μ ν
  have hp1 : 1 ≤ p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_lt_negEnergyExponent hβ0 hβn).le
  have hμ := stdGaussianProb_hasDensityInLp n hp1
  have hν := hμ.probScale (by norm_num : (2 : ℝ) ≠ 0)
  have hpos_div : 0 < energyDiv (-β) μ ν := stdGaussianProb_energyDiv_neg_pos hβ0 hβn
  have hpos_f : 0 < (fourierSqEDist ((n : ℝ) - β) μ ν).toReal := by
    have hfin := fourierSqEDist_lt_top_of_hasDensityInLp hβ0 hβn hμ hν
    have hnz : fourierSqEDist ((n : ℝ) - β) μ ν ≠ 0 := fun hz ↦ by
      have h0 : energyDiv (-β) μ ν = 0 := by
        rw [energyDiv_neg_eq_fourier hβ0 hβn hμ hν, fourierDiv_def, fourierDivEDist_def, hz]; simp
      linarith
    exact ENNReal.toReal_pos hnz hfin.ne
  have hconst_ne : negEnergyFourierConst n β ≠ Real.pi ^ ((n : ℝ) / 2) *
      (2 : ℝ) ^ ((n : ℝ) - β) * Real.Gamma (((n : ℝ) - β) / 2) / Real.Gamma (β / 2) := by
    have h1 : (2 * Real.pi) ^ n * negEnergyFourierConst n β = Real.pi ^ ((n : ℝ) / 2) *
        (2 : ℝ) ^ ((n : ℝ) - β) * Real.Gamma (((n : ℝ) - β) / 2) / Real.Gamma (β / 2) := by
      rw [negEnergyFourierConst_def, mul_pow, ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_natCast Real.pi,
        show (Real.pi : ℝ) ^ (n : ℝ) = Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) by
          rw [← Real.rpow_add Real.pi_pos]; congr 1; ring,
        show (2 : ℝ) ^ (n : ℝ) = (2 : ℝ) ^ ((n : ℝ) - β) * (2 : ℝ) ^ β by
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring]
      field_simp [(Real.rpow_pos_of_pos Real.pi_pos _).ne',
        (Real.rpow_pos_of_pos zero_lt_two _).ne', (Real.Gamma_pos_of_pos (half_pos hβ0)).ne']
    have hpi_gt : (1 : ℝ) < (2 * Real.pi) ^ n :=
      one_lt_pow₀ (by linarith [Real.two_le_pi]) (NeZero.ne n)
    intro heq; have hcpos := negEnergyFourierConst_pos hβ0 hβn; nlinarith
  refine ⟨hμ, hν, fun h ↦ hconst_ne ?_⟩
  rw [rawEnergyQuadForm_neg_eq_fourier hβ0 hβn hμ hν] at h; exact mul_right_cancel₀ hpos_f.ne' h

end NegEnergyErrata

/-! ### Items 4 & 5 (`L2179–2181`, `L2207`, `L2237`) — Higher-Order Energy Distance -/

section HigherOrderErrata

/-- Item 4 (`L2179–2181`, `α = 3`, `k = 1`): for `n ≥ 1`, `δ_0` and `δ_{e₀}` match `0`
moments (`= ⌊(3k - α)/2⌋`), yet `rawEnergyQuadForm 3 δ₀ δ_{e₀} = -2 < 0` (refuting the missing
square in `L2179` and the insufficient moment-matching bound `L2181`) and
`fourierSqEDist (n + 3) δ₀ δ_{e₀} = ⊤`. -/
theorem higherEnergy_three_moment_threshold_counterexample {n : ℕ} [NeZero n] :
    let μ : ProbMeasure n := probDirac 0
    let ν : ProbMeasure n := probDirac (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    HasRealMoment 3 μ ∧ HasRealMoment 3 ν ∧
      Int.floor ((3 * (1 : ℝ) - 3) / 2) = 0 ∧ EqualMomentsUpTo 0 μ ν ∧
      rawEnergyQuadForm 3 μ ν = -2 ∧ energyDiv 3 μ ν = 0 ∧
      energyDiv 3 μ ν ≠ rawEnergyQuadForm 3 μ ν ∧
      fourierSqEDist ((n : ℝ) + 3) μ ν = ⊤ := by
  intro μ ν
  have hμ := hasRealMoment_probDirac 3 (0 : EuclidVec n)
  have hν := hasRealMoment_probDirac 3 (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
  have hraw : rawEnergyQuadForm 3 μ ν = -2 := by
    dsimp only [μ, ν]
    rw [show (EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclidVec n) =
        (1 : ℝ) • EuclideanSpace.single 0 1 by simp,
      rawEnergyQuadForm_probDirac_zero_smul (by norm_num) zero_le_one, energySign_three]; norm_num
  have hediv : energyDiv 3 μ ν = 0 := by
    rw [energyDiv_def, energySq_def, hraw, max_eq_right (by norm_num), Real.sqrt_zero]
  let a : ℕ → Fin n → ℝ := fun k i ↦ if i = 0 then (2 : ℝ) ^ (-2 * (k : ℤ) - 1) else 0
  let b : ℕ → Fin n → ℝ := fun k _ ↦ (2 : ℝ) ^ (-2 * (k : ℤ))
  let D : ℕ → Set (EuclidVec n) := fun k ↦ WithLp.ofLp ⁻¹' Set.Icc (a k) (b k)
  have hD_meas (k : ℕ) : MeasurableSet (D k) :=
    measurableSet_Icc.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  have hD_disj : Pairwise fun k₁ k₂ ↦ Disjoint (D k₁) (D k₂) :=
    pairwise_disjoint_ofLp_Icc fun {j₁ j₂} hlt ↦ Or.inr <| by
      simp only [a, b, ↓reduceIte]; exact zpow_lt_zpow_right₀ one_lt_two (by omega)
  have hvol (k : ℕ) :
      volume (D k) = ENNReal.ofReal ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-2 * (k : ℤ))) ^ n) := by
    rw [volume_preimage_ofLp_Icc]
    have h0 : b k 0 - a k 0 = (1 / 2 : ℝ) * (2 : ℝ) ^ (-2 * (k : ℤ)) := by
      simp only [a, b, ↓reduceIte]
      rw [show (-2 * (k : ℤ) - 1 : ℤ) = (-2 * (k : ℤ)) + (-1 : ℤ) by ring, zpow_add₀ two_ne_zero]
      norm_num; ring
    have hrest : ∀ i ∈ Finset.univ.erase (0 : Fin n),
        ENNReal.ofReal (b k i - a k i) = ENNReal.ofReal ((2 : ℝ) ^ (-2 * (k : ℤ))) :=
      fun i hi ↦ by simp [a, b, (Finset.mem_erase.mp hi).1]
    rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      ← pow_succ']; congr 3; exact Nat.sub_add_cancel (NeZero.pos n)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let c₀ : ℝ := (Real.pi)⁻¹ ^ 2 * (√(n : ℝ)) ^ (-((n : ℝ) + 3)) * (1 / 2 : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity
  have hD_lower (k : ℕ) : ENNReal.ofReal c₀ ≤
      ∫⁻ ξ in D k, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-((n : ℝ) + 3)) := by
    let r : ℝ := (2 : ℝ) ^ (-2 * (k : ℤ))
    have hr_pos : 0 < r := by positivity
    have hr_le1 : r ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    have hpt (ξ : EuclidVec n) (hξ : ξ ∈ D k) :
        ENNReal.ofReal (((Real.pi)⁻¹ ^ 2 * r ^ 2) * (√(n : ℝ) * r) ^ (-((n : ℝ) + 3))) ≤
          ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-((n : ℝ) + 3)) := by
      have hξ0_lo : (1 / 2 : ℝ) * r ≤ ξ 0 := by
        have h1 := hξ.1 0; simp only [a, ↓reduceIte] at h1
        rwa [show (-2 * (k : ℤ) - 1 : ℤ) = (-2 * (k : ℤ)) + (-1 : ℤ) by ring,
          zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (-1 : ℤ) = (1 / 2 : ℝ) by norm_num, mul_comm] at h1
      have hξ0_hi : ξ 0 ≤ r := (hξ.2 0).trans_eq (by simp [b, r])
      have hsin : (1 / Real.pi) * r ≤ Real.sin (ξ 0) := by
        have hpi2 : r ≤ Real.pi / 2 := hr_le1.trans (by linarith [Real.two_le_pi])
        have hm := Real.mul_le_sin (by linarith) (hξ0_hi.trans hpi2)
        have hmul : (1 / Real.pi) * r ≤ 2 / Real.pi * ξ 0 := by
          linarith [mul_le_mul_of_nonneg_left hξ0_lo (div_pos zero_lt_two Real.pi_pos).le,
            show (2 / Real.pi) * ((1 / 2 : ℝ) * r) = (1 / Real.pi) * r by ring]
        exact hmul.trans hm
      have hcf_ge :
          ENNReal.ofReal ((Real.pi)⁻¹ ^ 2 * r ^ 2) ≤ ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 := by
        rw [charFunNeg_probDirac_zero, charFunNeg_probDirac_single_zero, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), norm_one_sub_cexp_neg_I_sq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : 2 - 2 * Real.cos (ξ 0) = (1 - Real.cos (ξ 0)) ^ 2 + Real.sin (ξ 0) ^ 2 := by
          nlinarith [Real.cos_sq_add_sin_sq (ξ 0)]
        have hsin2 := pow_le_pow_left₀ (by positivity) hsin 2
        rw [mul_pow, one_div] at hsin2; nlinarith [sq_nonneg (1 - Real.cos (ξ 0))]
      have hcoord_bd (i : Fin n) : |ξ i| ≤ r := by
        have hlo : 0 ≤ ξ i := by
          by_cases hi : i = 0
          · subst hi; linarith
          · have h1 := hξ.1 i; simp only [a, hi, ↓reduceIte] at h1; exact h1
        rw [abs_of_nonneg hlo]; exact (hξ.2 i).trans_eq (by simp [b, r])
      have hξ_pos : 0 < ‖ξ‖ :=
        lt_of_lt_of_le (by linarith) ((le_abs_self (ξ 0)).trans (PiLp.norm_apply_le ξ 0))
      have hrpow_ge :
          ENNReal.ofReal ((√(n : ℝ) * r) ^ (-((n : ℝ) + 3))) ≤ ‖ξ‖ₑ ^ (-((n : ℝ) + 3)) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hξ_pos]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hξ_pos
          (norm_le_of_coord_le ξ hr_pos.le hcoord_bd) (by linarith))
      rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul' hcf_ge hrpow_ge
    refine setLIntegral_ofReal_mul_le (hD_meas k) (by positivity) (hvol k) ?_ hpt
    have hpow : r ^ 2 * r ^ (-((n : ℝ) + 3)) * r ^ n = r ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_natCast r n,
        ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
    have hge1 : (1 : ℝ) ≤ r ^ (-1 : ℝ) := Real.rpow_neg_one r ▸ one_le_inv₀ hr_pos |>.mpr hr_le1
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hr_pos.le,
      show ((Real.pi)⁻¹ ^ 2 * r ^ 2) * ((√(n : ℝ)) ^ (-((n : ℝ) + 3)) *
          r ^ (-((n : ℝ) + 3))) * ((1 / 2 : ℝ) * r ^ n) =
        c₀ * (r ^ 2 * r ^ (-((n : ℝ) + 3)) * r ^ n) by dsimp only [c₀]; ring, hpow]
    exact le_mul_of_one_le_right hc₀_pos.le hge1
  have hsum_top : ∑' _ : ℕ, ENNReal.ofReal c₀ = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc₀_pos).ne'
  refine ⟨hμ, hν, by norm_num, equalMomentsUpTo_zero μ ν, hraw, hediv, ?_,
    fourierSqEDist_top_of_boxes μ ν ((n : ℝ) + 3) hD_meas hD_disj hD_lower hsum_top⟩
  rw [hediv, hraw]; norm_num

/-- At `α = 2`, `rawEnergyQuadForm 2 δ₀ δ_{e₀} = -2 < 0` (so clamping makes `energyDiv 2` vanish
on distinct Dirac measures, refuting both positive-definiteness and `L2179`'s missing square). -/
theorem energyQuadForm_two_neg_and_not_metric {n : ℕ} [NeZero n] :
    let μ : ProbMeasure n := probDirac 0
    let ν : ProbMeasure n := probDirac (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    rawEnergyQuadForm 2 μ ν = -2 ∧ energyDiv 2 μ ν = 0 ∧
      ¬ IsDivMetric (energyDiv 2 (n := n)) := by
  intro μ ν
  have hraw : rawEnergyQuadForm 2 μ ν = -2 := by
    dsimp only [μ, ν]
    rw [show (EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclidVec n) =
        (1 : ℝ) • EuclideanSpace.single 0 1 by simp,
      rawEnergyQuadForm_probDirac_zero_smul zero_lt_two zero_le_one, energySign_two]; norm_num
  have hediv : energyDiv 2 μ ν = 0 := by
    rw [energyDiv_def, energySq_def, hraw, max_eq_right (by norm_num), Real.sqrt_zero]
  exact ⟨hraw, hediv, not_isDivMetric_energyDiv_two⟩

private lemma energyDiv_five_dirac {n : ℕ} [NeZero n] :
    energyDiv 5 (probDirac (0 : EuclidVec n)) (probDirac (EuclideanSpace.single 0 1)) = √2 := by
  rw [energyDiv_def, energySq_def, show (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) =
      (1 : ℝ) • EuclideanSpace.single 0 1 by simp,
    rawEnergyQuadForm_probDirac_zero_smul (by norm_num) zero_le_one, energySign_five]; norm_num

/-- Item 5 (`L2207`, `α = 5`): unrestricted `energyDiv 5` fails convolution sub-additivity
even on `{μ | HasRealMoment 5 μ}` because matching `k = 2` moments is missing (`δ₀, δ_{e₀}` give
`8 > 2√2`). -/
theorem energyDiv_five_not_convSubadditive {n : ℕ} [NeZero n] :
    ¬ IsConvSubadditiveOn (energyDiv (5 : ℝ)) {μ : ProbMeasure n | HasRealMoment 5 μ} ∧
      ¬ IsConvSubadditive (energyDiv (5 : ℝ) (n := n)) := by
  let e0 : EuclidVec n := EuclideanSpace.single 0 1; let μ : ProbMeasure n := probDirac 0
  let ν : ProbMeasure n := probDirac e0
  have hμ : μ ∈ {ρ : ProbMeasure n | HasRealMoment 5 ρ} := hasRealMoment_probDirac 5 0
  have hν : ν ∈ {ρ : ProbMeasure n | HasRealMoment 5 ρ} := hasRealMoment_probDirac 5 e0
  have hconv : energyDiv 5 (probConv μ μ) (probConv ν ν) = 8 := by
    dsimp only [μ, ν]
    rw [probConv_probDirac, probConv_probDirac, zero_add, show e0 + e0 = (2 : ℝ) • e0 by
        rw [two_smul],
      energyDiv_def, energySq_def,
      rawEnergyQuadForm_probDirac_zero_smul (by norm_num) zero_le_two, energySign_five]
    norm_num; rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfail : ¬ energyDiv 5 (probConv μ μ) (probConv ν ν) ≤
      energyDiv 5 μ ν + energyDiv 5 μ ν := by
    rw [hconv, energyDiv_five_dirac]
    have hsq : √2 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num); linarith
  exact ⟨fun h ↦ hfail (h μ hμ ν hν μ hμ ν hν),
    fun h ↦ hfail (h μ (mem_univ _) ν (mem_univ _) μ (mem_univ _) ν (mem_univ _))⟩

/-- Item 5 (`L2237`, `α = 5`): unrestricted `energyDiv 5` fails convex-convolution
sub-additivity at `λ = 1/2` (`√(8√2) > 2`), again because matching `k = 2` moments is required. -/
theorem energyDiv_five_not_convexConvSubadditive {n : ℕ} [NeZero n] :
    ¬ IsConvexConvSubadditiveOn (energyDiv (5 : ℝ)) {μ : ProbMeasure n | HasRealMoment 5 μ} ∧
      ¬ IsConvexConvSubadditive (energyDiv (5 : ℝ) (n := n)) := by
  let e0 : EuclidVec n := EuclideanSpace.single 0 1; let μ : ProbMeasure n := probDirac 0
  let ν : ProbMeasure n := probDirac e0
  have hμ : μ ∈ {ρ : ProbMeasure n | HasRealMoment 5 ρ} := hasRealMoment_probDirac 5 0
  have hν : ν ∈ {ρ : ProbMeasure n | HasRealMoment 5 ρ} := hasRealMoment_probDirac 5 e0
  have hlam : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsum_half : √(1 / 2 : ℝ) + √(1 - 1 / 2 : ℝ) = √2 := by
    have hhalf : √(1 / 2 : ℝ) = √2 / 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two; field_simp; linarith
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hhalf]; ring
  have hlhs : energyDiv 5 (probConv (probScale (√(1 / 2)) μ) (probScale (√(1 - 1 / 2)) μ))
      (probConv (probScale (√(1 / 2)) ν) (probScale (√(1 - 1 / 2)) ν)) = √(8 * √2) := by
    simp only [μ, ν, probScale_probDirac, smul_zero, probConv_probDirac, zero_add, ← add_smul,
      hsum_half]
    rw [energyDiv_def, energySq_def,
      rawEnergyQuadForm_probDirac_zero_smul (by norm_num) (Real.sqrt_nonneg 2), energySign_five,
      one_mul, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast,
      show (√2) ^ 5 = ((√2) ^ 2) ^ 2 * √2 by ring, Real.sq_sqrt zero_le_two,
      show 2 * ((2 : ℝ) ^ 2 * √2) = 8 * √2 by ring, max_eq_left (by positivity)]
  have hrhs : √(1 / 2 : ℝ) * energyDiv 5 μ ν + √(1 - 1 / 2 : ℝ) * energyDiv 5 μ ν = 2 := by
    rw [energyDiv_five_dirac, ← add_mul, hsum_half, ← sq, Real.sq_sqrt zero_le_two]
  have hfail : ¬ energyDiv 5
      (probConv (probScale (√(1 / 2)) μ) (probScale (√(1 - 1 / 2)) μ))
      (probConv (probScale (√(1 / 2)) ν) (probScale (√(1 - 1 / 2)) ν)) ≤
      √(1 / 2) * energyDiv 5 μ ν + √(1 - 1 / 2) * energyDiv 5 μ ν := by
    rw [hlhs, hrhs]; intro hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hgt1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  exact ⟨fun h ↦ hfail (h (1 / 2) hlam μ hμ ν hν μ hμ ν hν),
    fun h ↦ hfail (h (1 / 2) hlam μ (mem_univ _) ν (mem_univ _) μ (mem_univ _) ν (mem_univ _))⟩

end HigherOrderErrata

/-! ### Item 6 (`L2396–2405`) — Signed Second-Moment Difference vs `W_1 ≤ C ℱ` -/

section SignedMomentErratum

/-- Item 6 (`L2396–2405`): assuming only the signed difference `∫ |x|² d(μ - ν) < M` (rather
than uniform second-moment bounds `∫ |x|² dμ ≤ M` and `∫ |x|² dν ≤ M`) fails the
`W_1 ≤ C (ℱ^{...})` inequality for every `n ≥ 1`, `M > 0`, and `C : ℝ`, witnessed by `μ = δ₀`
and `ν = δ_{R e₀}`. -/
theorem wasserstein_fourier_signed_moment_counterexample {n : ℕ} [NeZero n] {M : ℝ} (hM : 0 < M)
    (C : ℝ) :
    ∃ μ ν : ProbMeasure n, HasRealMoment 2 μ ∧ HasRealMoment 2 ν ∧
      (∫ x, ‖x‖ ^ 2 ∂(μ : Measure (EuclidVec n)) -
        ∫ y, ‖y‖ ^ 2 ∂(ν : Measure (EuclidVec n))) < M ∧
      C * (fourierDiv ((n : ℝ) + 1) μ ν ^ (2 / ((n : ℝ) + 2)) +
          fourierDiv ((n : ℝ) + 1) μ ν ^ (4 / ((n : ℝ) + 2) ^ 2)) <
        wassersteinDiv 1 μ ν := by
  let e0 : EuclidVec n := EuclideanSpace.single 0 1; have he0 : ‖e0‖ = 1 := by simp [e0]
  let K : ℝ := energyFourierConst n 1
  have hK : 0 < K := energyFourierConst_pos (k := 0) (by norm_num) (by norm_num)
  let t : ℝ := max 1 (max (2 * K) (2 * max C 0 + 1))
  have ht1 : 1 ≤ t := le_max_left _ _
  have htK : 2 * K ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have htC : 2 * max C 0 + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  let R : ℝ := t ^ 4; have hR_pos : 0 < R := by positivity
  let μ : ProbMeasure n := probDirac 0; let ν : ProbMeasure n := probDirac (R • e0)
  have hμ1 : HasRealMoment 1 μ := hasRealMoment_probDirac 1 0
  have hν1 : HasRealMoment 1 ν := hasRealMoment_probDirac 1 (R • e0)
  have hμ2 : HasRealMoment 2 μ := hasRealMoment_probDirac 2 0
  have hν2 : HasRealMoment 2 ν := hasRealMoment_probDirac 2 (R • e0)
  have hmom_lt : (∫ x, ‖x‖ ^ 2 ∂(μ : Measure (EuclidVec n)) -
      ∫ y, ‖y‖ ^ 2 ∂(ν : Measure (EuclidVec n))) < M := by
    rw [probDirac_toMeasure, integral_dirac, probDirac_toMeasure, integral_dirac, norm_zero,
      norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_pos hR_pos]; linarith [sq_nonneg R]
  have hW : wassersteinDiv 1 μ ν = R := by
    rw [wassersteinDiv_def, wassersteinEDistProb_def, probDirac_toMeasure, probDirac_toMeasure,
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, dist_zero_left,
      ENNReal.toReal_ofReal (norm_nonneg _), norm_smul, he0, mul_one, Real.norm_eq_abs,
      abs_of_pos hR_pos]
  have hE : energyDiv 1 μ ν = √(2 * R) := by
    rw [energyDiv_def, energySq_def, rawEnergyQuadForm_probDirac_zero_smul zero_lt_one hR_pos.le,
      energySign_one, one_mul, Real.rpow_one, max_eq_left (by positivity)]
  have hF_sq : fourierDiv ((n : ℝ) + 1) μ ν = √(2 * K * R) := by
    have hposE := posEnergyFourier_eq zero_lt_one one_lt_two hμ1 hν1
    rw [hE, show energyFourierConst n 1 = K from rfl] at hposE
    have hmul := congrArg (√K * ·) hposE
    rw [← mul_assoc, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr hK).ne', one_mul,
      ← Real.sqrt_mul hK.le, show K * (2 * R) = 2 * K * R by ring] at hmul; exact hmul.symm
  let F : ℝ := fourierDiv ((n : ℝ) + 1) μ ν
  have hF_nn : 0 ≤ F := fourierDiv_nonneg _ _ _
  have hF_le : F ≤ t ^ 3 := by
    rw [show F = √(2 * K * R) from hF_sq]
    have h1 : 2 * K * R ≤ t ^ 6 := by
      calc 2 * K * R ≤ t * t ^ 4 := mul_le_mul_of_nonneg_right htK (by positivity)
        _ = t ^ 5 := by ring
        _ ≤ t ^ 6 := pow_le_pow_right₀ ht1 (by omega)
    calc √(2 * K * R) ≤ √(t ^ 6) := Real.sqrt_le_sqrt h1
      _ = t ^ 3 := by rw [show t ^ 6 = (t ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have ht3_ge1 : 1 ≤ t ^ 3 := one_le_pow₀ ht1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (NeZero.pos n)
  have ha_nonneg : 0 ≤ 2 / ((n : ℝ) + 2) := by positivity
  have ha_le1 : 2 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hb_nonneg : 0 ≤ 4 / ((n : ℝ) + 2) ^ 2 := by positivity
  have hb_le1 : 4 / ((n : ℝ) + 2) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hFa : F ^ (2 / ((n : ℝ) + 2)) ≤ t ^ 3 := (Real.rpow_le_rpow hF_nn hF_le ha_nonneg).trans
    ((Real.rpow_le_rpow_of_exponent_le ht3_ge1 ha_le1).trans_eq (Real.rpow_one _))
  have hFb : F ^ (4 / ((n : ℝ) + 2) ^ 2) ≤ t ^ 3 := (Real.rpow_le_rpow hF_nn hF_le hb_nonneg).trans
    ((Real.rpow_le_rpow_of_exponent_le ht3_ge1 hb_le1).trans_eq (Real.rpow_one _))
  have hbound : C * (F ^ (2 / ((n : ℝ) + 2)) + F ^ (4 / ((n : ℝ) + 2) ^ 2)) < R := by
    have hsum_nn : 0 ≤ F ^ (2 / ((n : ℝ) + 2)) + F ^ (4 / ((n : ℝ) + 2) ^ 2) :=
      add_nonneg (Real.rpow_nonneg hF_nn _) (Real.rpow_nonneg hF_nn _)
    have ht3_pos : 0 < t ^ 3 := by positivity
    calc C * (F ^ (2 / ((n : ℝ) + 2)) + F ^ (4 / ((n : ℝ) + 2) ^ 2))
        ≤ max C 0 * (F ^ (2 / ((n : ℝ) + 2)) + F ^ (4 / ((n : ℝ) + 2) ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hsum_nn
      _ ≤ max C 0 * (t ^ 3 + t ^ 3) :=
          mul_le_mul_of_nonneg_left (add_le_add hFa hFb) (le_max_right C 0)
      _ = (2 * max C 0) * t ^ 3 := by ring
      _ < t * t ^ 3 := mul_lt_mul_of_pos_right (by linarith) ht3_pos
      _ = R := by dsimp only [R]; ring
  exact ⟨μ, ν, hμ2, hν2, hmom_lt, hW ▸ hbound⟩

end SignedMomentErratum

/-! ### Item 7 (`L2700–2718`) — Non-Symmetric Square Root Fails ZCA-cor Whitening -/

section ZcaCorrSquareRootErratum

/-- Non-symmetric square root `R = [[1, 2], [0, -1]]` of the `2 × 2` identity matrix. -/
def badZcaSqrtMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else -1)

/-- Definitional unfolding of `badZcaSqrtMat`. -/
theorem badZcaSqrtMat_def :
    badZcaSqrtMat = Matrix.of (fun i j ↦
      if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else -1)) := by rfl

/-- `badZcaSqrtMat` satisfies `badZcaSqrtMat * badZcaSqrtMat = 1`. -/
theorem badZcaSqrtMat_mul_self : badZcaSqrtMat * badZcaSqrtMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [badZcaSqrtMat_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix square-root selector `IS(P⁻¹)` picking `badZcaSqrtMat` at `P = 1` and canonical
`posDefInvSqrt P` elsewhere. -/
def badZcaSqrtSelector (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let _ := Classical.propDecidable (P = 1)
  if P = 1 then badZcaSqrtMat else Matrix.posDefInvSqrt P

/-- Definitional unfolding of `badZcaSqrtSelector`. -/
theorem badZcaSqrtSelector_def (P : Matrix (Fin 2) (Fin 2) ℝ) :
    badZcaSqrtSelector P = (let _ := Classical.propDecidable (P = 1)
      if P = 1 then badZcaSqrtMat else Matrix.posDefInvSqrt P) := by rfl

/-- For positive definite `P`, `badZcaSqrtSelector P` squares to `P⁻¹`. -/
theorem badZcaSqrtSelector_mul_self {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) :
    badZcaSqrtSelector P * badZcaSqrtSelector P = P⁻¹ := by
  rw [badZcaSqrtSelector_def]; dsimp only; split_ifs with h1
  · subst h1; simp [badZcaSqrtMat_mul_self]
  · exact hP.posDefInvSqrt_mul_self

/-- Scale-stable ZCA-cor selector using `badZcaSqrtSelector` in place of the symmetric inverse
square root. -/
def badZcaCorProc : WhiteningProc 2 :=
  linearWhitenProc fun μ ↦
    badZcaSqrtSelector (Matrix.covToCorr (TauCeti.covMatrix (μ : Measure (EuclidVec 2)))) *
      Matrix.varDiagInvSqrt (TauCeti.covMatrix (μ : Measure (EuclidVec 2)))

/-- Definitional unfolding of `badZcaCorProc`. -/
theorem badZcaCorProc_def :
    badZcaCorProc = linearWhitenProc (fun μ ↦
      badZcaSqrtSelector (Matrix.covToCorr (TauCeti.covMatrix (μ : Measure (EuclidVec 2)))) *
        Matrix.varDiagInvSqrt (TauCeti.covMatrix (μ : Measure (EuclidVec 2)))) := by rfl

/-- `badZcaCorProc` is scale stable on `{μ | MemLp id 2 μ}` (and its selector always squares to
`P⁻¹`), confirming the proof algebra of `thm:ZCAcorrSS`. -/
theorem badZcaCorProc_isScaleStableOn :
    IsScaleStableOn badZcaCorProc {μ | MemLp id 2 (μ : Measure (EuclidVec 2))} :=
  isScaleStableOn_corrSelector badZcaSqrtSelector

/-- Item 7 (`L2700–2718`): `badZcaCorProc` uses a valid matrix square root of `P⁻¹` and is
scale stable, yet fails to whiten `stdGaussianProb 2 ∈ ProbIdCov 2` (mapping it to covariance
`R * 1 * Rᵀ` with `(0, 0)` entry `5 ≠ 1`). -/
theorem badZcaCorProc_not_whitening :
    stdGaussianProb 2 ∈ ProbIdCov 2 ∧
      TauCeti.covMatrix (badZcaCorProc (stdGaussianProb 2) : Measure (EuclidVec 2)) 0 0 = 5 ∧
      badZcaCorProc (stdGaussianProb 2) ∉ ProbIdCov 2 ∧
      ¬ IsWhiteningOn badZcaCorProc (ProbIdCov 2) ∧
      ¬ IsWhiteningOn badZcaCorProc {μ | HasPosDefCov μ} := by
  have hmem := stdGaussianProb_mem_probIdCov 2
  have hval :
      badZcaCorProc (stdGaussianProb 2) = probLinearMap badZcaSqrtMat (stdGaussianProb 2) := by
    rw [badZcaCorProc_def, linearWhitenProc_apply, hmem.2, covToCorr_one, varDiagInvSqrt_one,
      mul_one, badZcaSqrtSelector_def]; simp
  have h00 :
      TauCeti.covMatrix (badZcaCorProc (stdGaussianProb 2) : Measure (EuclidVec 2)) 0 0 = 5 := by
    rw [hval, covMatrix_probLinearMap badZcaSqrtMat hmem.1, hmem.2, mul_one]
    simp only [badZcaSqrtMat_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Fin.reduceEq, ↓reduceIte]; norm_num
  have hnot_id : badZcaCorProc (stdGaussianProb 2) ∉ ProbIdCov 2 := fun h ↦ by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h.2
    rw [h00] at h1; norm_num at h1
  refine ⟨hmem, h00, hnot_id, fun hW ↦ hnot_id (hW _ hmem),
    fun hW ↦ hnot_id (hW _ (hasPosDefCov_of_mem_probIdCov hmem))⟩

end ZcaCorrSquareRootErratum

/-! ### Item 8 (`L2988–3022`) — Non-Degenerate `N = 2` Gaussian Gradient Bias -/

section WhiteningGradientBiasErratum

/-- Location-shifted standard Gaussian family `ν(t) = N(t, 1)` on `EuclidVec 1`. -/
def gaussianShiftFamily (t : ℝ) : ProbMeasure 1 :=
  probMap (stdGaussianProb 1) (continuous_id.add continuous_const : Continuous fun x :
    EuclidVec 1 ↦ x + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).aemeasurable

/-- Definitional unfolding of `gaussianShiftFamily`. -/
theorem gaussianShiftFamily_def (t : ℝ) :
    gaussianShiftFamily t = probMap (stdGaussianProb 1) (continuous_id.add continuous_const :
      Continuous fun x : EuclidVec 1 ↦
        x + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).aemeasurable := by rfl

private def e0_1 : EuclidVec 1 := EuclideanSpace.single 0 1

private lemma stdGaussian1_map_coord :
    (stdGaussianProb 1 : Measure (EuclidVec 1)).map (fun x : EuclidVec 1 ↦ x 0) =
      gaussianReal 0 1 := by
  rw [stdGaussianProb_toMeasure, ← ProbabilityTheory.multivariateGaussian_zero_one]
  simpa using (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (ι := Fin 1) (μ := (0 : EuclidVec 1)) Matrix.PosSemidef.one (i := 0)).map_eq

private lemma gaussianShiftFamily_map_coord (t : ℝ) :
    (gaussianShiftFamily t : Measure (EuclidVec 1)).map (fun x : EuclidVec 1 ↦ x 0) =
      gaussianReal t 1 := by
  have hcont : Continuous (fun x : EuclidVec 1 ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hcomp : (fun x : EuclidVec 1 ↦ x 0) ∘
      (id + fun _ : EuclidVec 1 ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      (· + t) ∘ fun x : EuclidVec 1 ↦ x 0 := by ext x; simp
  rw [gaussianShiftFamily_def, probMap_toMeasure,
    Measure.map_map hcont.measurable (continuous_id.add continuous_const).measurable, hcomp,
    ← Measure.map_map (by fun_prop : Continuous fun z : ℝ ↦ z + t).measurable hcont.measurable,
    stdGaussian1_map_coord, ProbabilityTheory.gaussianReal_map_add_const, zero_add]

private lemma gaussianShiftFamily_memLp (t : ℝ) :
    MemLp id 2 (gaussianShiftFamily t : Measure (EuclidVec 1)) := by
  rw [gaussianShiftFamily_def, probMap_toMeasure, memLp_map_measure_iff
    aestronglyMeasurable_id (continuous_id.add continuous_const).aemeasurable]
  exact (stdGaussianProb_mem_probIdCov 1).1.add (memLp_const (t • e0_1))

/-- Every `gaussianShiftFamily t` has identity covariance. -/
theorem gaussianShiftFamily_mem_probIdCov (t : ℝ) : gaussianShiftFamily t ∈ ProbIdCov 1 := by
  refine mem_probIdCov_iff.mpr ⟨gaussianShiftFamily_memLp t, ?_⟩
  have hcoord :
      MemLp (fun z : EuclidVec 1 ↦ z 0) 2 (stdGaussianProb 1 : Measure (EuclidVec 1)) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (stdGaussianProb_mem_probIdCov 1).1.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj 0)
  ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
  rw [TauCeti.covMatrix_apply, gaussianShiftFamily_def, probMap_toMeasure,
    ProbabilityTheory.covariance_map (by fun_prop) (by fun_prop)
      (continuous_id.add continuous_const).aemeasurable]
  change cov[fun x : EuclidVec 1 ↦ x 0 + (t • e0_1) 0,
    fun x : EuclidVec 1 ↦ x 0 + (t • e0_1) 0; (stdGaussianProb 1 : Measure (EuclidVec 1))] = _
  rw [ProbabilityTheory.covariance_add_const_left (hcoord.integrable one_le_two),
    ProbabilityTheory.covariance_add_const_right (hcoord.integrable one_le_two)]
  simpa [TauCeti.covMatrix_apply] using
    congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (stdGaussianProb_mem_probIdCov 1).2

/-- Every `gaussianShiftFamily t` has finite first real moment. -/
theorem gaussianShiftFamily_hasRealMoment_one (t : ℝ) :
    HasRealMoment 1 (gaussianShiftFamily t) := by
  have h2 : HasRealMoment 2 (gaussianShiftFamily t) := by
    rw [hasRealMoment_iff_hasFiniteMoment zero_lt_two, hasFiniteMoment_iff_memLp_id]
    simpa using gaussianShiftFamily_memLp t
  exact h2.mono zero_le_one (by norm_num)

/-- Every `gaussianShiftFamily t` is absolutely continuous with respect to `volume`. -/
theorem gaussianShiftFamily_ac_volume (t : ℝ) :
    (gaussianShiftFamily t : Measure (EuclidVec 1)) ≪ volume := by
  rw [gaussianShiftFamily_def, probMap_toMeasure,
    ← map_add_right_eq_self (volume : Measure (EuclidVec 1)) (t • e0_1)]
  exact (stdGaussianProb_hasDensityInLp 1 le_rfl).ac_volume.map
    (continuous_id.add continuous_const).measurable

/-- Every `gaussianShiftFamily t` satisfies `|(covMatrix _)⁻¹.det| = 1`. -/
theorem gaussianShiftFamily_det_inv_abs (t : ℝ) :
    |(TauCeti.covMatrix (gaussianShiftFamily t : Measure (EuclidVec 1)))⁻¹.det| = 1 := by
  rw [(gaussianShiftFamily_mem_probIdCov t).2, inv_one, Matrix.det_one, abs_one]

private def gaussianAbsConv (w : ℝ) : ℝ := ∫ r : ℝ, |r + w| ∂(gaussianReal 0 1)

private def derivAbsKer (w r : ℝ) : ℝ := if r ≤ -w then -1 else 1

private lemma measurable_gaussianReal_cdf :
    Measurable (fun c : ℝ ↦ (gaussianReal (0 : ℝ) 1).real (Set.Iic c)) :=
  Monotone.measurable fun _ _ hab ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hab)

private lemma norm_one_sub_two_cdf_le_one (c : ℝ) :
    ‖1 - 2 * (gaussianReal (0 : ℝ) 1).real (Set.Iic c)‖ ≤ 1 := by
  have h0 : 0 ≤ (gaussianReal (0 : ℝ) 1).real (Set.Iic c) := measureReal_nonneg
  have h1 : (gaussianReal (0 : ℝ) 1).real (Set.Iic c) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma integrable_abs_add_gaussianReal (w : ℝ) :
    Integrable (fun r : ℝ ↦ |r + w|) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable le_rfl |>.add (integrable_const w)).norm

private lemma hasDerivAt_gaussianAbsConv (w : ℝ) :
    HasDerivAt gaussianAbsConv (1 - 2 * (gaussianReal 0 1).real (Set.Iic (-w))) w := by
  have hint_id : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have hae_ne : ∀ᵐ r ∂(gaussianReal (0 : ℝ) 1), r ≠ -w := compl_mem_ae_iff.mpr
    (@measure_singleton _ _ (gaussianReal 0 1)
      (ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero) (-w))
  have hae_tend : ∀ᵐ r ∂(gaussianReal (0 : ℝ) 1),
      Tendsto (fun v : ℝ ↦ (|r + v| - |r + w|) / (v - w)) (𝓝[≠] w) (𝓝 (derivAbsKer w r)) := by
    filter_upwards [hae_ne] with r hr
    have hd : HasDerivAt (fun v : ℝ ↦ |r + v|) (derivAbsKer w r) w := by
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · have heq : (fun v : ℝ ↦ |r + v|) =ᶠ[𝓝 w] fun v ↦ -(r + v) := by
          filter_upwards [Iio_mem_nhds (by linarith : w < -r)] with v hv
          rw [abs_of_neg (by linarith [Set.mem_Iio.mp hv])]
        rw [show derivAbsKer w r = -1 by simp [derivAbsKer, hlt.le]]
        exact (((hasDerivAt_id w).const_add r).neg.congr_deriv (by ring)).congr_of_eventuallyEq heq
      · have heq : (fun v : ℝ ↦ |r + v|) =ᶠ[𝓝 w] fun v ↦ r + v := by
          filter_upwards [Ioi_mem_nhds (by linarith : -r < w)] with v hv
          rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hv])]
        rw [show derivAbsKer w r = 1 by simp [derivAbsKer, not_le.mpr hgt]]
        exact (((hasDerivAt_id w).const_add r).congr_deriv (by ring)).congr_of_eventuallyEq heq
    exact (hasDerivAt_iff_tendsto_slope.mp hd).congr'
      (.of_forall fun v ↦ by simp [slope_def_field])
  have hmeas_v (v : ℝ) : AEStronglyMeasurable
      (fun r : ℝ ↦ (|r + v| - |r + w|) / (v - w)) (gaussianReal 0 1) :=
    (((continuous_id.add continuous_const).abs.sub
      (continuous_id.add continuous_const).abs).div_const (v - w)).aestronglyMeasurable
  have hbd_v : ∀ᶠ v in 𝓝[≠] w,
      ∀ᵐ r ∂(gaussianReal (0 : ℝ) 1), ‖(|r + v| - |r + w|) / (v - w)‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with v hv; refine .of_forall fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_div]
    refine (div_le_one (abs_pos.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hv)))).mpr ?_
    calc abs (|r + v| - |r + w|) ≤ |(r + v) - (r + w)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |v - w| := by ring_nf
  have htend := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
    (.of_forall hmeas_v) hbd_v hint_id hae_tend
  have hint_ker : ∫ r : ℝ, derivAbsKer w r ∂(gaussianReal 0 1) =
      1 - 2 * (gaussianReal (0 : ℝ) 1).real (Set.Iic (-w)) := by
    have hrew : (fun r : ℝ ↦ derivAbsKer w r) =
        fun r ↦ (1 : ℝ) - (Set.Iic (-w)).indicator (fun _ ↦ (2 : ℝ)) r := by
      ext r; by_cases h : r ≤ -w <;>
        simp only [derivAbsKer, Set.indicator_apply, Set.mem_Iic, h, ↓reduceIte] <;> norm_num
    rw [hrew, integral_sub hint_id ((integrable_const (2 : ℝ)).indicator measurableSet_Iic),
      integral_const, probReal_univ, one_smul, integral_indicator measurableSet_Iic,
      setIntegral_const, smul_eq_mul]; ring
  rw [hasDerivAt_iff_tendsto_slope, ← hint_ker]; refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v _
  rw [slope_def_field, gaussianAbsConv, gaussianAbsConv, ← integral_sub
    (integrable_abs_add_gaussianReal v) (integrable_abs_add_gaussianReal w), div_eq_mul_inv,
    ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun r ↦ by ring)

private lemma energyCrossIntegral_probDirac_gaussianShiftFamily (u t : ℝ) :
    energyCrossIntegral 1 (probDirac (u • e0_1)) (gaussianShiftFamily t) =
      gaussianAbsConv (t - u) := by
  rw [energyCrossIntegral_probDirac_left zero_le_one (gaussianShiftFamily_hasRealMoment_one t)]
  have hnorm : (fun y : EuclidVec 1 ↦ ‖u • e0_1 - y‖ ^ (1 : ℝ)) = fun y ↦ |u - y 0| := by
    ext y; rw [Real.rpow_one, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
      EuclideanSpace.norm_sq_eq]; simp [e0_1, Real.norm_eq_abs]
  have h1 : ∫ y : EuclidVec 1, |u - y 0| ∂(gaussianShiftFamily t : Measure (EuclidVec 1)) =
      ∫ z : ℝ, |u - z| ∂(gaussianReal t 1) := by
    have hm' : AEStronglyMeasurable (fun z : ℝ ↦ |u - z|)
        ((gaussianShiftFamily t : Measure (EuclidVec 1)).map fun y ↦ y 0) :=
      (gaussianShiftFamily_map_coord t).symm ▸
        (by fun_prop : Continuous fun z : ℝ ↦ |u - z|).aestronglyMeasurable
    conv_rhs => rw [← gaussianShiftFamily_map_coord t]
    exact (integral_map (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).aemeasurable hm').symm
  have h2 : ∫ z : ℝ, |u - z| ∂(gaussianReal t 1) = gaussianAbsConv (t - u) := by
    have hmap_eq : gaussianReal t 1 = (gaussianReal (0 : ℝ) 1).map (· + t) := by
      simpa using (ProbabilityTheory.gaussianReal_map_add_const (μ := (0 : ℝ)) (v := 1) t).symm
    rw [hmap_eq, integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (.of_forall fun r ↦ by
      dsimp only [gaussianAbsConv]; rw [abs_sub_comm]; congr 1; ring)
  rw [hnorm, h1, h2]

private lemma hasDerivAt_energyCrossIntegral_probDirac_gaussianShiftFamily
    (u : EuclidVec 1) (t : ℝ) :
    HasDerivAt (fun s ↦ energyCrossIntegral 1 (probDirac u) (gaussianShiftFamily s))
      (1 - 2 * (gaussianReal 0 1).real (Set.Iic (u 0 - t))) t := by
  have hu : u = u 0 • e0_1 := by ext i; fin_cases i; simp [e0_1]
  rw [show (fun s : ℝ ↦ energyCrossIntegral 1 (probDirac u) (gaussianShiftFamily s)) =
      fun s ↦ gaussianAbsConv (s - u 0) from funext fun s ↦ by
    nth_rw 1 [hu]; exact energyCrossIntegral_probDirac_gaussianShiftFamily _ s]
  simpa only [Function.comp_def, id_eq, mul_one, neg_sub] using
    (hasDerivAt_gaussianAbsConv (t - u 0)).comp t ((hasDerivAt_id t).sub_const (u 0))

private lemma energyCrossIntegral_gaussianShiftFamily_self (t : ℝ) :
    energyCrossIntegral 1 (gaussianShiftFamily t) (gaussianShiftFamily t) =
      energyCrossIntegral 1 (stdGaussianProb 1) (stdGaussianProb 1) := by
  rw [energyCrossIntegral_def, energyCrossIntegral_def, gaussianShiftFamily_def,
    probMap_toMeasure, Measure.map_prod_map _ _ (continuous_id.add continuous_const).measurable
      (continuous_id.add continuous_const).measurable, integral_map (by fun_prop) (by fun_prop)]
  exact integral_congr_ae (.of_forall fun p ↦ by simp [Prod.map_fst, Prod.map_snd])

private lemma gaussianShift_crossDerivData :
    (∀ᵐ u ∂(stdGaussianProb 1 : Measure (EuclidVec 1)), ∀ t ∈ Set.Ici (20 : ℝ),
      HasDerivWithinAt (fun r ↦ energyCrossIntegral 1 (probDirac u) (gaussianShiftFamily r))
        (1 - 2 * (gaussianReal 0 1).real (Set.Iic (u 0 - t))) (Set.Ici 20) t) ∧
    AEStronglyMeasurable (fun u : EuclidVec 1 ↦
      1 - 2 * (gaussianReal 0 1).real (Set.Iic (u 0 - 20)))
      (stdGaussianProb 1 : Measure (EuclidVec 1)) ∧
    DifferentiableWithinAt ℝ (fun t ↦
      energyCrossIntegral 1 (gaussianShiftFamily t) (gaussianShiftFamily t)) (Set.Ici 20) 20 := by
  have hmeas_u : Measurable (fun u : EuclidVec 1 ↦ u 0 - 20) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.sub_const 20
  refine ⟨.of_forall fun u t _ ↦
      (hasDerivAt_energyCrossIntegral_probDirac_gaussianShiftFamily u t).hasDerivWithinAt,
    (measurable_const.sub (measurable_const.mul
      (measurable_gaussianReal_cdf.comp hmeas_u))).aestronglyMeasurable, ?_⟩
  rw [show (fun t ↦ energyCrossIntegral 1 (gaussianShiftFamily t) (gaussianShiftFamily t)) =
      fun _ ↦ energyCrossIntegral 1 (stdGaussianProb 1) (stdGaussianProb 1) from
    funext energyCrossIntegral_gaussianShiftFamily_self]
  exact differentiableWithinAt_const _

/-- `energySq 1` has an unbiased gradient along `(stdGaussianProb 1, gaussianShiftFamily)` at
`θ = 20` on `I = Set.Ici 20`. -/
theorem energySq_one_unbiased_gaussianShiftFamily :
    let μ := stdGaussianProb 1; let I : Set ℝ := Set.Ici (20 : ℝ)
    let Ppi := Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec 1))
    ∫ x : Fin 2 → EuclidVec 1,
        derivWithin (fun t ↦ energySq 1 (empiricalMeasureN x) (gaussianShiftFamily t)) I 20 ∂Ppi =
      derivWithin (fun t ↦ energySq 1 μ (gaussianShiftFamily t)) I 20 := by
  obtain ⟨hF_diff, hF'_meas, hself⟩ := gaussianShift_crossDerivData
  exact energySq_unbiasedGradient (N := 2) zero_lt_one one_lt_two
    (stdGaussianProb_hasRealMoment 1 zero_lt_one) (I := Set.Ici 20) (s := Set.Ici 20) (θ := 20)
    self_mem_nhdsWithin (convex_Ici 20) (by norm_num)
    (fun t _ ↦ gaussianShiftFamily_hasRealMoment_one t) hF_diff hF'_meas
    (.of_forall fun u t _ ↦ norm_one_sub_two_cdf_le_one (u 0 - t)) (integrable_const 1) hself

private lemma covMatrix_empirical_two_fin1 (x : Fin 2 → EuclidVec 1) :
    TauCeti.covMatrix (empiricalMeasureN x : Measure (EuclidVec 1)) =
      Matrix.diagonal (fun _ ↦ (((x 1) 0 - (x 0) 0) / 2) ^ 2) := by
  have hcoord : MemLp (fun z : EuclidVec 1 ↦ z 0) 2
      (empiricalMeasureN x : Measure (EuclidVec 1)) := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ((hasRealMoment_iff.mp
      (hasRealMoment_empiricalMeasureN 2 (by norm_num) x)).mono' (by fun_prop) (.of_forall fun z ↦
      by simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one, abs_pow]; exact le_rfl))
  have hm1 : ∫ z : EuclidVec 1, z 0 ∂(empiricalMeasureN x : Measure (EuclidVec 1)) =
      ((x 0) 0 + (x 1) 0) / 2 := by
    rw [integral_empiricalMeasureN x (by fun_prop), Fin.sum_univ_two]; simp; ring
  have hm2 : ∫ z : EuclidVec 1, z 0 * z 0 ∂(empiricalMeasureN x : Measure (EuclidVec 1)) =
      ((x 0) 0 ^ 2 + (x 1) 0 ^ 2) / 2 := by
    rw [integral_empiricalMeasureN x (by fun_prop), Fin.sum_univ_two]; simp; ring
  ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
  rw [TauCeti.covMatrix_apply, Matrix.diagonal_apply_eq,
    ProbabilityTheory.covariance_eq_sub hcoord hcoord]
  simp only [Pi.mul_apply]; rw [hm1, hm2]; ring

private lemma gaussianReal_zero_one_Iic_zero :
    (gaussianReal (0 : ℝ) 1).real (Set.Iic 0) = 1 / 2 := by
  have hns : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hmap : (gaussianReal (0 : ℝ) 1).map (fun r : ℝ ↦ -r) = gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have hsymm : (gaussianReal (0 : ℝ) 1) (Set.Ioi 0) = (gaussianReal (0 : ℝ) 1) (Set.Iio 0) := by
    have hpre : (fun r : ℝ ↦ -r) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext r; simp
    nth_rw 1 [← hmap]; rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]
  have hiic : (gaussianReal (0 : ℝ) 1) (Set.Iic 0) = (gaussianReal (0 : ℝ) 1) (Set.Iio 0) := by
    rw [← Set.Iio_union_right,
      measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton 0),
      measure_singleton, add_zero]
  have htot : (gaussianReal (0 : ℝ) 1) (Set.Iic 0) + (gaussianReal (0 : ℝ) 1) (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
      add_tsub_cancel_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)]
  rw [hsymm, ← hiic] at htot
  have hreal := congrArg ENNReal.toReal htot
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
  change (gaussianReal (0 : ℝ) 1).real (Set.Iic 0) +
    (gaussianReal (0 : ℝ) 1).real (Set.Iic 0) = 1 at hreal; linarith

private lemma gaussianReal_zero_one_Icc_ge {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1.05) :
    (1 / 9 : ℝ) * (b - a) ≤ (gaussianReal (0 : ℝ) 1).real (Set.Icc a b) := by
  rw [Measure.real_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun r _ ↦ gaussianPDFReal_nonneg 0 1 r)]
  have hsqrt : √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ≤ 3 := by
    simp only [NNReal.coe_one, mul_one]; rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_four]
  have hexp : (1 / 3 : ℝ) ≤ Real.exp (-((1.05 : ℝ) ^ 2) / 2) := (by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le :
    (1 / 3 : ℝ) ≤ Real.exp (-1)).trans (Real.exp_le_exp.mpr (by norm_num))
  have hpt : ∀ r ∈ Set.Icc a b, (1 / 9 : ℝ) ≤ gaussianPDFReal 0 1 r := fun r hr ↦ by
    rw [gaussianPDFReal_def]
    have hinv : (1 / 3 : ℝ) ≤ (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt
    have hrexp : (1 / 3 : ℝ) ≤ Real.exp (-(r - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
      refine hexp.trans (Real.exp_le_exp.mpr ?_)
      have hr2 : r ^ 2 ≤ (1.05 : ℝ) ^ 2 := by nlinarith [hr.1, hr.2]
      simp only [NNReal.coe_one, sub_zero, mul_one]; linarith
    calc (1 / 9 : ℝ) = (1 / 3) * (1 / 3) := by norm_num
      _ ≤ _ := mul_le_mul hinv hrexp (by norm_num) (by positivity)
  have hlow := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
    ((integrable_gaussianPDFReal 0 1).integrableOn) measurableSet_Icc hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm] at hlow; exact hlow

private lemma hasDerivWithinAt_energySq_two_emp (u₀ u₁ : ℝ) :
    HasDerivWithinAt
      (fun t ↦ energySq 1 (empiricalMeasureN ![u₀ • e0_1, u₁ • e0_1]) (gaussianShiftFamily t))
      (2 - 2 * (gaussianReal (0 : ℝ) 1).real (Set.Iic (u₀ - 20)) -
        2 * (gaussianReal (0 : ℝ) 1).real (Set.Iic (u₁ - 20))) (Set.Ici 20) 20 := by
  let ρ : ProbMeasure 1 := empiricalMeasureN ![u₀ • e0_1, u₁ • e0_1]
  have heq_on : Set.EqOn (fun t ↦ energySq 1 ρ (gaussianShiftFamily t))
      (fun t ↦ gaussianAbsConv (t - u₀) + gaussianAbsConv (t - u₁) -
        energyCrossIntegral 1 ρ ρ - energyCrossIntegral 1 (stdGaussianProb 1) (stdGaussianProb 1))
      (Set.Ici 20) := fun t _ ↦ by
    dsimp only
    rw [energySq_eq_rawEnergyQuadForm_pos zero_lt_one one_lt_two
        (hasRealMoment_empiricalMeasureN 1 zero_le_one _) (gaussianShiftFamily_hasRealMoment_one t),
      rawEnergyQuadForm_def, energySign_one, one_mul, energyCrossIntegral_empiricalMeasureN_left
        zero_le_one (gaussianShiftFamily_hasRealMoment_one t)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [energyCrossIntegral_probDirac_gaussianShiftFamily,
      energyCrossIntegral_probDirac_gaussianShiftFamily,
      energyCrossIntegral_gaussianShiftFamily_self]; ring
  have h1 := ((hasDerivAt_gaussianAbsConv (20 - u₀)).comp 20
    ((hasDerivAt_id 20).sub_const u₀)).hasDerivWithinAt (s := Set.Ici 20)
  have h2 := ((hasDerivAt_gaussianAbsConv (20 - u₁)).comp 20
    ((hasDerivAt_id 20).sub_const u₁)).hasDerivWithinAt (s := Set.Ici 20)
  have hd := ((h1.add h2).sub_const (energyCrossIntegral 1 ρ ρ)).sub_const
    (energyCrossIntegral 1 (stdGaussianProb 1) (stdGaussianProb 1))
  refine (hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq_on)
    (heq_on (by norm_num))).congr_deriv (by simp only [mul_one, neg_sub]; ring)

private lemma empiricalMeasureN_two_same {n : ℕ} (u : EuclidVec n) :
    empiricalMeasureN ![u, u] = probDirac u := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [empiricalMeasureN_toMeasure, probDirac_toMeasure, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← two_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_smul]

private lemma probScale_empirical_two_fin1 (c : ℝ) (x : Fin 2 → EuclidVec 1) :
    probScale c (empiricalMeasureN x) =
      empiricalMeasureN ![(c * (x 0) 0) • e0_1, (c * (x 1) 0) • e0_1] := by
  apply ProbabilityMeasure.toMeasure_injective
  have hx0 : x 0 = (x 0) 0 • e0_1 := by ext i; fin_cases i; simp [e0_1]
  have hx1 : x 1 = (x 1) 0 • e0_1 := by ext i; fin_cases i; simp [e0_1]
  have hm : Measurable (fun v : EuclidVec 1 ↦ c • v) := (continuous_const_smul c).measurable
  rw [probScale_toMeasure, empiricalMeasureN_toMeasure, empiricalMeasureN_toMeasure,
    Measure.map_smul]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_zero, ← smul_smul, ← hx0,
      ← hx1]
    rw [Measure.map_add _ _ hm, Measure.map_dirac' hm, Measure.map_dirac' hm]
  · exact hm.aemeasurable

private lemma zcaCorrWhiten_empirical_two_fin1 (x : Fin 2 → EuclidVec 1) :
    zcaCorrWhitenProc 1 (empiricalMeasureN x) =
      if (x 0) 0 = (x 1) 0 then probDirac 0
      else empiricalMeasureN ![((2 / |(x 1) 0 - (x 0) 0|) * (x 0) 0) • e0_1,
        ((2 / |(x 1) 0 - (x 0) 0|) * (x 1) 0) • e0_1] := by
  have hcov := covMatrix_empirical_two_fin1 x
  have hz_zero : Matrix.zcaCorrWhiten (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    have hV : Matrix.varDiagInvSqrt (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [Matrix.zcaCorrWhiten_def, hV, mul_zero]
  split_ifs with hab
  · have hcov0 : TauCeti.covMatrix (empiricalMeasureN x : Measure (EuclidVec 1)) = 0 := by
      rw [hcov, hab, sub_self, zero_div, zero_pow two_ne_zero, Matrix.diagonal_zero]
    rw [zcaCorrWhitenProc_apply, zcaCorrWhitenMat_def, hcov0, hz_zero]
    apply ProbabilityMeasure.toMeasure_injective
    have hmap : ((empiricalMeasureN x : Measure (EuclidVec 1)).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ))) = Measure.dirac 0 := by
      rw [show (Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) :
          EuclidVec 1 → EuclidVec 1) = fun _ ↦ 0 by ext y i; simp,
        Measure.map_const, measure_univ, one_smul]
    rw [probLinearMap_toMeasure, hmap, probDirac_toMeasure]
  · have hpos : 0 < (((x 1) 0 - (x 0) 0) / 2) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) two_ne_zero)
    have hdiag : Matrix.diagonal (fun _ : Fin 1 ↦ (((x 1) 0 - (x 0) 0) / 2) ^ 2) =
        ((((x 1) 0 - (x 0) 0) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp
    have hsqrt : (√((((x 1) 0 - (x 0) 0) / 2) ^ 2))⁻¹ = 2 / |(x 1) 0 - (x 0) 0| := by
      rw [Real.sqrt_sq_eq_abs, abs_div, abs_two, inv_div]
    rw [zcaCorrWhitenProc_apply, zcaCorrWhitenMat_def, hcov, hdiag, zcaCorrWhiten_smul_one 1 hpos,
      hsqrt, probLinearMap_smul_one]; exact probScale_empirical_two_fin1 _ x

private lemma choleskyWhiten_congr {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (heq : S₁ = S₂) (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    Matrix.choleskyWhiten h₁ = Matrix.choleskyWhiten h₂ := by subst heq; rfl

private lemma choleskyWhiten_empirical_two_fin1 (x : Fin 2 → EuclidVec 1) :
    choleskyWhitenProc 1 (empiricalMeasureN x) =
      if (x 0) 0 = (x 1) 0 then probDirac (x 0)
      else empiricalMeasureN ![((2 / |(x 1) 0 - (x 0) 0|) * (x 0) 0) • e0_1,
        ((2 / |(x 1) 0 - (x 0) 0|) * (x 1) 0) • e0_1] := by
  have hcov := covMatrix_empirical_two_fin1 x
  split_ifs with hab
  · have hcov0 : TauCeti.covMatrix (empiricalMeasureN x : Measure (EuclidVec 1)) = 0 := by
      rw [hcov, hab, sub_self, zero_div, zero_pow two_ne_zero, Matrix.diagonal_zero]
    have hnot : ¬ HasPosDefCov (empiricalMeasureN x) := fun hpd ↦ by
      have h0 := hpd.2.diag_pos (i := 0); rw [hcov0] at h0; simp at h0
    have hxm : empiricalMeasureN x = probDirac (x 0) := by
      convert empiricalMeasureN_two_same (x 0)
      ext i j; fin_cases i <;> [simp; (fin_cases j; exact hab.symm)]
    rw [choleskyWhitenProc_apply, choleskyWhitenMat_eq_one_of_not hnot, probLinearMap_one, hxm]
  · have hpos : 0 < (((x 1) 0 - (x 0) 0) / 2) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) two_ne_zero)
    have hcov_eq : TauCeti.covMatrix (empiricalMeasureN x : Measure (EuclidVec 1)) =
        ((((x 1) 0 - (x 0) 0) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hcov]; ext i j; fin_cases i; fin_cases j; simp
    have hmem : MemLp id 2 (empiricalMeasureN x : Measure (EuclidVec 1)) := by
      have h2 := hasFiniteMoment_iff_memLp_id.mp ((hasRealMoment_iff_hasFiniteMoment zero_lt_two).mp
        (hasRealMoment_empiricalMeasureN 2 (by norm_num) x))
      rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h2
    have hpd : HasPosDefCov (empiricalMeasureN x) := ⟨hmem, hcov_eq ▸ Matrix.PosDef.one.smul hpos⟩
    have hsqrt : (√((((x 1) 0 - (x 0) 0) / 2) ^ 2))⁻¹ = 2 / |(x 1) 0 - (x 0) 0| := by
      rw [Real.sqrt_sq_eq_abs, abs_div, abs_two, inv_div]
    rw [choleskyWhitenProc_apply, choleskyWhitenMat_eq_choleskyWhiten hpd,
      choleskyWhiten_congr hcov_eq hpd.2 (Matrix.PosDef.one.smul hpos),
      choleskyWhiten_smul_one hpos, hsqrt, probLinearMap_smul_one]
    exact probScale_empirical_two_fin1 _ x

private lemma hasDerivWithinAt_pop_whitened_gaussianShift (S : WhiteningProc 1)
    (hS_mu : S (stdGaussianProb 1) = stdGaussianProb 1)
    (hS_nu : ∀ t : ℝ, S (gaussianShiftFamily t) = gaussianShiftFamily t) :
    HasDerivWithinAt
      (fun t ↦ whitenedDiv (energySq 1) S (stdGaussianProb 1) (gaussianShiftFamily t))
      (2 * ∫ r : ℝ, (1 - 2 * (gaussianReal (0 : ℝ) 1).real (Set.Iic (r - 20)))
        ∂(gaussianReal 0 1)) (Set.Ici 20) 20 := by
  let μ := stdGaussianProb 1
  have hfun : (fun t ↦ whitenedDiv (energySq 1) S μ (gaussianShiftFamily t)) = fun t ↦
      2 * energyCrossIntegral 1 μ (gaussianShiftFamily t) - energyCrossIntegral 1 μ μ -
        energyCrossIntegral 1 μ μ := funext fun t ↦ by
    rw [whitenedDiv_apply, hS_mu, hS_nu t, energySq_eq_rawEnergyQuadForm_pos zero_lt_one one_lt_two
        (stdGaussianProb_hasRealMoment 1 zero_lt_one) (gaussianShiftFamily_hasRealMoment_one t),
      rawEnergyQuadForm_def, energySign_one, one_mul, energyCrossIntegral_gaussianShiftFamily_self]
  obtain ⟨hF_diff, hF'_meas, _⟩ := gaussianShift_crossDerivData
  obtain ⟨_, hcross_deriv⟩ := hasDerivWithinAt_energyCrossIntegral_left (n := 1) (α := 1)
    zero_le_one (stdGaussianProb_hasRealMoment 1 zero_lt_one) self_mem_nhdsWithin (convex_Ici 20)
    (by norm_num) (fun t _ ↦ gaussianShiftFamily_hasRealMoment_one t) hF_diff hF'_meas
    (.of_forall fun u t _ ↦ norm_one_sub_two_cdf_le_one (u 0 - t)) (integrable_const 1)
  have hmap_int : ∫ r : ℝ, (1 - 2 * (gaussianReal (0 : ℝ) 1).real (Set.Iic (r - 20)))
        ∂(gaussianReal 0 1) =
      ∫ u : EuclidVec 1, (1 - 2 * (gaussianReal (0 : ℝ) 1).real (Set.Iic (u 0 - 20)))
        ∂(μ : Measure (EuclidVec 1)) := by
    have hm_map : AEStronglyMeasurable
        (fun r : ℝ ↦ 1 - 2 * (gaussianReal (0 : ℝ) 1).real (Set.Iic (r - 20)))
        ((μ : Measure (EuclidVec 1)).map fun y ↦ y 0) := stdGaussian1_map_coord.symm ▸
      (measurable_const.sub (measurable_const.mul
        (measurable_gaussianReal_cdf.comp (measurable_id.sub_const 20)))).aestronglyMeasurable
    have hmap_eq := integral_map
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).aemeasurable hm_map
    rwa [show (μ : Measure (EuclidVec 1)).map (fun y ↦ y 0) = gaussianReal 0 1 from
      stdGaussian1_map_coord] at hmap_eq
  rw [hfun, hmap_int]; exact ((hcross_deriv.const_mul 2).sub_const _).sub_const _

private lemma pop_deriv_gaussianShiftFamily_lower (S : WhiteningProc 1)
    (hS_mu : S (stdGaussianProb 1) = stdGaussianProb 1)
    (hS_nu : ∀ t : ℝ, S (gaussianShiftFamily t) = gaussianShiftFamily t) :
    2 - 8 * Real.exp (-50) ≤ derivWithin (fun t ↦
      whitenedDiv (energySq 1) S (stdGaussianProb 1) (gaussianShiftFamily t)) (Set.Ici 20) 20 := by
  have hpop_val := (hasDerivWithinAt_pop_whitened_gaussianShift S hS_mu hS_nu).derivWithin
    (uniqueDiffWithinAt_Ici 20)
  have htail_le : (gaussianReal (0 : ℝ) 1).real (Set.Ici 10) ≤ Real.exp (-50) := by
    have hmgf := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := gaussianReal (0 : ℝ) 1)
      (X := fun r : ℝ ↦ r) 10 (by norm_num) (ProbabilityTheory.integrable_exp_mul_gaussianReal 10)
    rw [ProbabilityTheory.mgf_fun_id_gaussianReal] at hmgf; norm_num at hmgf
    rwa [← Real.exp_add, show (-100 + 50 : ℝ) = -50 by norm_num] at hmgf
  have htail_le' : (gaussianReal (0 : ℝ) 1).real (Set.Iic (-10)) ≤ Real.exp (-50) := by
    have hmgf := ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := gaussianReal (0 : ℝ) 1)
      (X := fun r : ℝ ↦ r) (-10) (by norm_num)
      (ProbabilityTheory.integrable_exp_mul_gaussianReal (-10))
    rw [ProbabilityTheory.mgf_fun_id_gaussianReal] at hmgf; norm_num at hmgf
    rwa [← Real.exp_add, show (-100 + 50 : ℝ) = -50 by norm_num] at hmgf
  have hcdf_int : Integrable (fun r : ℝ ↦ (gaussianReal (0 : ℝ) 1).real (Set.Iic (r - 20)))
      (gaussianReal 0 1) := .of_bound (measurable_gaussianReal_cdf.comp
    (measurable_id.sub_const 20)).aestronglyMeasurable 1 (.of_forall fun r ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hpt_le (r : ℝ) : (gaussianReal (0 : ℝ) 1).real (Set.Iic (r - 20)) ≤
      (Set.Ici (10 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) r +
        (gaussianReal (0 : ℝ) 1).real (Set.Iic (-10)) := by
    by_cases hr : 10 ≤ r
    · rw [Set.indicator_of_mem hr]
      have h1 : (gaussianReal (0 : ℝ) 1).real (Set.Iic (r - 20)) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith [measureReal_nonneg (μ := gaussianReal (0 : ℝ) 1) (s := Set.Iic (-10))]
    · rw [Set.indicator_of_notMem hr, zero_add]
      exact measureReal_mono (Set.Iic_subset_Iic.mpr (by linarith))
  have hint_le : ∫ r : ℝ, (gaussianReal (0 : ℝ) 1).real (Set.Iic (r - 20)) ∂(gaussianReal 0 1) ≤
      2 * Real.exp (-50) := by
    calc ∫ r : ℝ, (gaussianReal (0 : ℝ) 1).real (Set.Iic (r - 20)) ∂(gaussianReal 0 1)
        ≤ ∫ r : ℝ, ((Set.Ici (10 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) r +
            (gaussianReal (0 : ℝ) 1).real (Set.Iic (-10))) ∂(gaussianReal 0 1) := integral_mono
          hcdf_int (((integrable_const (1 : ℝ)).indicator measurableSet_Ici).add
          (integrable_const _)) hpt_le
      _ = (gaussianReal (0 : ℝ) 1).real (Set.Ici 10) +
            (gaussianReal (0 : ℝ) 1).real (Set.Iic (-10)) := by
          rw [integral_add ((integrable_const (1 : ℝ)).indicator measurableSet_Ici)
            (integrable_const _), integral_indicator measurableSet_Ici, setIntegral_const,
            smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul]
      _ ≤ 2 * Real.exp (-50) := by linarith
  rw [hpop_val, integral_sub (integrable_const 1) (hcdf_int.const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul]; linarith

private abbrev biasedGaussianN2Stmt (S : WhiteningProc 1) : Prop :=
  let μ : ProbMeasure 1 := stdGaussianProb 1; let I : Set ℝ := Set.Ici (20 : ℝ)
  let Ppi : Measure (Fin 2 → EuclidVec 1) := Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec 1))
  μ ∈ ProbIdCov 1 ∧ (∀ t : ℝ, gaussianShiftFamily t ∈ ProbIdCov 1 ∧
      HasRealMoment 1 (gaussianShiftFamily t) ∧ (gaussianShiftFamily t : Measure (EuclidVec 1)) ≪
      volume ∧ |(TauCeti.covMatrix (gaussianShiftFamily t : Measure (EuclidVec 1)))⁻¹.det| = 1) ∧
    (∀ x : Fin 2 → EuclidVec 1, HasRealMoment 1 (empiricalMeasureN x) ∧ DifferentiableWithinAt ℝ
      (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t)) I 20) ∧
    DifferentiableWithinAt ℝ (fun t ↦ whitenedDiv (energySq 1) S μ (gaussianShiftFamily t)) I 20 ∧
    Integrable (fun x : Fin 2 → EuclidVec 1 ↦ derivWithin
      (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t)) I 20)
      Ppi ∧
    ∫ x : Fin 2 → EuclidVec 1, derivWithin
        (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t))
        I 20 ∂Ppi <
      derivWithin (fun t ↦ whitenedDiv (energySq 1) S μ (gaussianShiftFamily t)) I 20 ∧
    ¬ HasUnbiasedGradientOn (whitenedDiv (energySq 1) S) {ρ : ProbMeasure 1 | HasRealMoment 1 ρ} ∧
    ¬ HasUnbiasedGradient (whitenedDiv (energySq 1) S)

private lemma biased_gaussian_N2_aux (S : WhiteningProc 1)
    (hS_mu : S (stdGaussianProb 1) = stdGaussianProb 1)
    (hS_nu : ∀ t : ℝ, S (gaussianShiftFamily t) = gaussianShiftFamily t)
    (u_eq : (Fin 2 → EuclidVec 1) → EuclidVec 1) (hu_meas : Measurable u_eq)
    (hS_emp_eq : ∀ x, (x 0) 0 = (x 1) 0 → S (empiricalMeasureN x) = probDirac (u_eq x))
    (hS_emp_ne : ∀ x : Fin 2 → EuclidVec 1, (x 0) 0 ≠ (x 1) 0 → S (empiricalMeasureN x) =
      empiricalMeasureN ![((2 / |(x 1) 0 - (x 0) 0|) * (x 0) 0) • e0_1,
        ((2 / |(x 1) 0 - (x 0) 0|) * (x 1) 0) • e0_1]) : biasedGaussianN2Stmt S := by
  let μ : ProbMeasure 1 := stdGaussianProb 1; let I : Set ℝ := Set.Ici (20 : ℝ)
  let Ppi : Measure (Fin 2 → EuclidVec 1) := Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec 1))
  have hu : UniqueDiffWithinAt ℝ I (20 : ℝ) := uniqueDiffWithinAt_Ici 20
  let G : (Fin 2 → EuclidVec 1) → ℝ := fun x ↦
    let a : ℝ := (x 0) 0; let b : ℝ := (x 1) 0
    if a = b then 2 - 4 * (gaussianReal (0 : ℝ) 1).real (Set.Iic ((u_eq x) 0 - 20))
    else 2 - 2 * (gaussianReal (0 : ℝ) 1).real (Set.Iic ((2 / |b - a|) * a - 20)) -
      2 * (gaussianReal (0 : ℝ) 1).real (Set.Iic ((2 / |b - a|) * b - 20))
  have hS_emp_hasDeriv (x : Fin 2 → EuclidVec 1) : HasDerivWithinAt
      (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t))
      (G x) I 20 := by
    rw [show (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t)) =
      fun t ↦ energySq 1 (S (empiricalMeasureN x)) (gaussianShiftFamily t) from
      funext fun t ↦ by rw [whitenedDiv_apply, hS_nu t]]
    dsimp only [G]; split_ifs with hab
    · rw [hS_emp_eq x hab, show probDirac (u_eq x) =
          empiricalMeasureN ![(u_eq x) 0 • e0_1, (u_eq x) 0 • e0_1] by
        rw [empiricalMeasureN_two_same]; congr 1; ext i; fin_cases i; simp [e0_1]]
      exact (hasDerivWithinAt_energySq_two_emp ((u_eq x) 0) ((u_eq x) 0)).congr_deriv (by ring)
    · rw [hS_emp_ne x hab]
      exact hasDerivWithinAt_energySq_two_emp
        ((2 / |(x 1) 0 - (x 0) 0|) * (x 0) 0) ((2 / |(x 1) 0 - (x 0) 0|) * (x 1) 0)
  have hx_diff (x : Fin 2 → EuclidVec 1) : DifferentiableWithinAt ℝ (fun t ↦
      whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t)) I 20 :=
    (hS_emp_hasDeriv x).differentiableWithinAt
  have hderiv_emp_eq (x : Fin 2 → EuclidVec 1) : derivWithin (fun t ↦
      whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t)) I 20 = G x :=
    (hS_emp_hasDeriv x).derivWithin hu
  have hG_bd (x : Fin 2 → EuclidVec 1) : ‖G x‖ ≤ 2 := by
    have hle1 (c : ℝ) : 0 ≤ (gaussianReal (0 : ℝ) 1).real (Set.Iic c) ∧
        (gaussianReal (0 : ℝ) 1).real (Set.Iic c) ≤ 1 :=
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    dsimp only [G]; split_ifs
    · rcases hle1 ((u_eq x) 0 - 20) with ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · rcases hle1 ((2 / |(x 1) 0 - (x 0) 0|) * (x 0) 0 - 20) with ⟨h0, h1⟩
      rcases hle1 ((2 / |(x 1) 0 - (x 0) 0|) * (x 1) 0 - 20) with ⟨h2, h3⟩
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have h0m : Measurable (fun z : EuclidVec 1 ↦ z 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hG_meas : Measurable G := by
    let fa : (Fin 2 → EuclidVec 1) → ℝ := fun x ↦ (x 0) 0
    let fb : (Fin 2 → EuclidVec 1) → ℝ := fun x ↦ (x 1) 0
    have hfa : Measurable fa := h0m.comp (continuous_apply 0).measurable
    have hfb : Measurable fb := h0m.comp (continuous_apply 1).measurable
    refine Measurable.ite (measurableSet_eq_fun hfa hfb) (measurable_const.sub (measurable_const.mul
      (measurable_gaussianReal_cdf.comp ((h0m.comp hu_meas).sub_const 20)))) ?_
    have hscale : Measurable (fun x ↦ 2 / |fb x - fa x|) :=
      measurable_const.div (continuous_abs.measurable.comp (hfb.sub hfa))
    exact (measurable_const.sub (measurable_const.mul (measurable_gaussianReal_cdf.comp
        ((hscale.mul hfa).sub_const 20)))).sub
      (measurable_const.mul (measurable_gaussianReal_cdf.comp ((hscale.mul hfb).sub_const 20)))
  have hG_int : Integrable G Ppi := .of_bound hG_meas.aestronglyMeasurable 2 (.of_forall hG_bd)
  have hint_emp : Integrable (fun x : Fin 2 → EuclidVec 1 ↦ derivWithin (fun t ↦
      whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t)) I 20) Ppi := by
    simpa only [hderiv_emp_eq] using hG_int
  have hpop_diff : DifferentiableWithinAt ℝ
      (fun t ↦ whitenedDiv (energySq 1) S μ (gaussianShiftFamily t)) I 20 :=
    (hasDerivWithinAt_pop_whitened_gaussianShift S hS_mu hS_nu).differentiableWithinAt
  let S₀ : Set (EuclidVec 1) := {z | z 0 ∈ Set.Icc (1 : ℝ) 1.02}
  let S₁ : Set (EuclidVec 1) := {z | z 0 ∈ Set.Icc (1.03 : ℝ) 1.05}
  let Box : Set (Fin 2 → EuclidVec 1) := Set.pi Set.univ fun i : Fin 2 ↦ if i = 0 then S₀ else S₁
  have hBox_meas : MeasurableSet Box :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Icc.preimage h0m
  have hG_box (x : Fin 2 → EuclidVec 1) (hx : x ∈ Box) : G x ≤ 0 := by
    have hx0 : 1 ≤ (x 0) 0 ∧ (x 0) 0 ≤ 1.02 := by simpa [Box, S₀] using hx 0 (mem_univ 0)
    have hx1 : 1.03 ≤ (x 1) 0 ∧ (x 1) 0 ≤ 1.05 := by simpa [Box, S₁] using hx 1 (mem_univ 1)
    have hne : (x 0) 0 ≠ (x 1) 0 := by linarith
    have hdiff_pos : 0 < |(x 1) 0 - (x 0) 0| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hdiff_le : |(x 1) 0 - (x 0) 0| ≤ 0.05 := by rw [abs_of_pos (by linarith)]; linarith
    have hscale : 40 ≤ 2 / |(x 1) 0 - (x 0) 0| := by rw [le_div_iff₀ hdiff_pos]; linarith
    have hc0 : 1 / 2 ≤ (gaussianReal (0 : ℝ) 1).real
        (Set.Iic ((2 / |(x 1) 0 - (x 0) 0|) * (x 0) 0 - 20)) :=
      gaussianReal_zero_one_Iic_zero ▸ measureReal_mono (Set.Iic_subset_Iic.mpr (by nlinarith))
    have hc1 : 1 / 2 ≤ (gaussianReal (0 : ℝ) 1).real
        (Set.Iic ((2 / |(x 1) 0 - (x 0) 0|) * (x 1) 0 - 20)) :=
      gaussianReal_zero_one_Iic_zero ▸ measureReal_mono (Set.Iic_subset_Iic.mpr (by nlinarith))
    dsimp only [G]; simp only [hne, ↓reduceIte]; linarith
  have hPpi_box : (1 / 202500 : ℝ) ≤ Ppi.real Box := by
    have h0_eq : (μ : Measure (EuclidVec 1)) S₀ = gaussianReal 0 1 (Set.Icc 1 1.02) := by
      rw [← stdGaussian1_map_coord, Measure.map_apply h0m measurableSet_Icc]; rfl
    have h1_eq : (μ : Measure (EuclidVec 1)) S₁ = gaussianReal 0 1 (Set.Icc 1.03 1.05) := by
      rw [← stdGaussian1_map_coord, Measure.map_apply h0m measurableSet_Icc]; rfl
    have hpi : Ppi Box =
        gaussianReal 0 1 (Set.Icc 1 1.02) * gaussianReal 0 1 (Set.Icc 1.03 1.05) := by
      dsimp only [Ppi, Box]; rw [Measure.pi_pi, Fin.prod_univ_two]; simp [h0_eq, h1_eq]
    rw [Measure.real_def, hpi, ENNReal.toReal_mul]
    have h0 := gaussianReal_zero_one_Icc_ge (a := 1) (b := 1.02) (by norm_num) (by norm_num)
      (by norm_num)
    have h1 := gaussianReal_zero_one_Icc_ge (a := 1.03) (b := 1.05) (by norm_num) (by norm_num)
      (by norm_num)
    rw [Measure.real_def] at h0 h1
    exact (by norm_num : (1 / 202500 : ℝ) = (1 / 450) * (1 / 450)) ▸ mul_le_mul
      (by linarith) (by linarith) (by norm_num) ENNReal.toReal_nonneg
  have hgap : (1 / 101250 : ℝ) ≤ 2 - ∫ x : Fin 2 → EuclidVec 1, G x ∂Ppi := by
    have h2sub : (2 - ∫ x, G x ∂Ppi) = ∫ x, (2 - G x) ∂Ppi := by
      rw [integral_sub (integrable_const 2) hG_int, integral_const, probReal_univ, one_smul]
    have hnn : 0 ≤ᵐ[Ppi] fun x ↦ 2 - G x :=
      .of_forall fun x ↦ by change 0 ≤ 2 - G x; linarith [(abs_le.mp (hG_bd x)).2]
    have hset : ∫ x in Box, (2 : ℝ) ∂Ppi ≤ ∫ x, (2 - G x) ∂Ppi :=
      (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top Ppi Box))
        ((integrable_const 2).sub hG_int).integrableOn hBox_meas fun x hx ↦
        show (2 : ℝ) ≤ 2 - G x by linarith [hG_box x hx]).trans
        (setIntegral_le_integral ((integrable_const 2).sub hG_int) hnn)
    rw [setIntegral_const, smul_eq_mul] at hset; linarith
  have hexp_lt : 8 * Real.exp (-50) < (1 / 101250 : ℝ) := by
    have hexp_inv : Real.exp (-50) < (2 : ℝ)⁻¹ ^ (50 : ℕ) := by
      rw [Real.exp_neg, inv_pow]
      exact inv_strictAnti₀ (by positivity) ((pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num)
        (by norm_num)).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
    linarith [show 8 * ((2 : ℝ)⁻¹ ^ (50 : ℕ)) < (1 / 101250 : ℝ) by norm_num]
  have hstrict : ∫ x : Fin 2 → EuclidVec 1, derivWithin (fun t ↦ whitenedDiv (energySq 1) S
        (empiricalMeasureN x) (gaussianShiftFamily t)) I 20 ∂Ppi <
      derivWithin (fun t ↦ whitenedDiv (energySq 1) S μ (gaussianShiftFamily t)) I 20 := by
    simp_rw [hderiv_emp_eq]; linarith [pop_deriv_gaussianShiftFamily_lower S hS_mu hS_nu]
  have hnot_on : ¬ HasUnbiasedGradientOn (whitenedDiv (energySq 1) S)
      {ρ : ProbMeasure 1 | HasRealMoment 1 ρ} := fun hU ↦ hstrict.ne (hU 2 μ
    (stdGaussianProb_hasRealMoment 1 zero_lt_one) gaussianShiftFamily I 20 (by norm_num [I])
    (fun t _ ↦ gaussianShiftFamily_hasRealMoment_one t)
    (fun x ↦ hasRealMoment_empiricalMeasureN 1 zero_le_one x) hx_diff hpop_diff hint_emp)
  have hnot_all : ¬ HasUnbiasedGradient (whitenedDiv (energySq 1) S) := fun hU ↦ hstrict.ne
    (hU 2 μ (mem_univ _) gaussianShiftFamily I 20 (by norm_num [I]) (fun _ _ ↦ mem_univ _)
      (fun _ ↦ mem_univ _) hx_diff hpop_diff hint_emp)
  exact ⟨stdGaussianProb_mem_probIdCov 1, fun t ↦ ⟨gaussianShiftFamily_mem_probIdCov t,
    gaussianShiftFamily_hasRealMoment_one t, gaussianShiftFamily_ac_volume t,
    gaussianShiftFamily_det_inv_abs t⟩, fun x ↦ ⟨hasRealMoment_empiricalMeasureN 1 zero_le_one x,
      hx_diff x⟩, hpop_diff, hint_emp, hstrict, hnot_on, hnot_all⟩

/-- Item 8 (`L2988–3022`, `N = 2` genuine Gaussian counterexample): for `D = energySq 1`,
`S = zcaCorrWhitenProc 1`, `μ = N(0, 1)`, and `ν_t = N(t, 1)` (absolutely continuous with
`|det Σ_t⁻¹| = 1`), all differentiability and integrability hypotheses of
`thm:preserveunbiasedgrad` and Remark `L3020` hold at `θ = 20`, yet empirical sample whitening
induces a strictly biased expected gradient (`∫ derivWithin < derivWithin`), refuting
`HasUnbiasedGradient (whitenedDiv D S)` even on `{ρ | HasRealMoment 1 ρ}`. -/
theorem zcaCorr_energySq_one_biased_gaussian_N2 :
    let μ : ProbMeasure 1 := stdGaussianProb 1
    let S : WhiteningProc 1 := zcaCorrWhitenProc 1
    let I : Set ℝ := Set.Ici (20 : ℝ)
    let Ppi : Measure (Fin 2 → EuclidVec 1) :=
      Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec 1))
    μ ∈ ProbIdCov 1 ∧
      (∀ t : ℝ, gaussianShiftFamily t ∈ ProbIdCov 1 ∧ HasRealMoment 1 (gaussianShiftFamily t) ∧
        (gaussianShiftFamily t : Measure (EuclidVec 1)) ≪ volume ∧
        |(TauCeti.covMatrix (gaussianShiftFamily t : Measure (EuclidVec 1)))⁻¹.det| = 1) ∧
      (∀ x : Fin 2 → EuclidVec 1, HasRealMoment 1 (empiricalMeasureN x) ∧
        DifferentiableWithinAt ℝ
          (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t))
          I 20) ∧
      DifferentiableWithinAt ℝ
        (fun t ↦ whitenedDiv (energySq 1) S μ (gaussianShiftFamily t)) I 20 ∧
      Integrable (fun x : Fin 2 → EuclidVec 1 ↦ derivWithin
        (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t))
        I 20) Ppi ∧
      ∫ x : Fin 2 → EuclidVec 1, derivWithin
          (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t))
          I 20 ∂Ppi <
        derivWithin (fun t ↦ whitenedDiv (energySq 1) S μ (gaussianShiftFamily t)) I 20 ∧
      ¬ HasUnbiasedGradientOn (whitenedDiv (energySq 1) S)
        {ρ : ProbMeasure 1 | HasRealMoment 1 ρ} ∧
      ¬ HasUnbiasedGradient (whitenedDiv (energySq 1) S) :=
  biased_gaussian_N2_aux (zcaCorrWhitenProc 1)
    (isIdFixed_zcaCorrWhitenProc 1 _ (stdGaussianProb_mem_probIdCov 1))
    (fun t ↦ isIdFixed_zcaCorrWhitenProc 1 _ (gaussianShiftFamily_mem_probIdCov t))
    (fun _ ↦ 0) measurable_const
    (fun x hab ↦ (zcaCorrWhiten_empirical_two_fin1 x).trans (ite_eq_left_iff.mpr (absurd hab)))
    (fun x hab ↦ (zcaCorrWhiten_empirical_two_fin1 x).trans
      (ite_eq_right_iff.mpr fun heq ↦ absurd heq hab))

/-- Item 8 (`L2988–3022`, `N = 2` genuine Gaussian counterexample for Cholesky whitening): for
`D = energySq 1`, `S = choleskyWhitenProc 1`, `μ = N(0, 1)`, and `ν_t = N(t, 1)`, all
differentiability and integrability hypotheses of `thm:preserveunbiasedgrad` and Remark `L3020`
hold at `θ = 20`, yet empirical sample whitening induces a strictly biased expected gradient,
refuting `HasUnbiasedGradient (whitenedDiv D S)` even on `{ρ | HasRealMoment 1 ρ}`. -/
theorem cholesky_energySq_one_biased_gaussian_N2 :
    let μ : ProbMeasure 1 := stdGaussianProb 1
    let S : WhiteningProc 1 := choleskyWhitenProc 1
    let I : Set ℝ := Set.Ici (20 : ℝ)
    let Ppi : Measure (Fin 2 → EuclidVec 1) :=
      Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec 1))
    μ ∈ ProbIdCov 1 ∧
      (∀ t : ℝ, gaussianShiftFamily t ∈ ProbIdCov 1 ∧ HasRealMoment 1 (gaussianShiftFamily t) ∧
        (gaussianShiftFamily t : Measure (EuclidVec 1)) ≪ volume ∧
        |(TauCeti.covMatrix (gaussianShiftFamily t : Measure (EuclidVec 1)))⁻¹.det| = 1) ∧
      (∀ x : Fin 2 → EuclidVec 1, HasRealMoment 1 (empiricalMeasureN x) ∧
        DifferentiableWithinAt ℝ
          (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t))
          I 20) ∧
      DifferentiableWithinAt ℝ
        (fun t ↦ whitenedDiv (energySq 1) S μ (gaussianShiftFamily t)) I 20 ∧
      Integrable (fun x : Fin 2 → EuclidVec 1 ↦ derivWithin
        (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t))
        I 20) Ppi ∧
      ∫ x : Fin 2 → EuclidVec 1, derivWithin
          (fun t ↦ whitenedDiv (energySq 1) S (empiricalMeasureN x) (gaussianShiftFamily t))
          I 20 ∂Ppi <
        derivWithin (fun t ↦ whitenedDiv (energySq 1) S μ (gaussianShiftFamily t)) I 20 ∧
      ¬ HasUnbiasedGradientOn (whitenedDiv (energySq 1) S)
        {ρ : ProbMeasure 1 | HasRealMoment 1 ρ} ∧
      ¬ HasUnbiasedGradient (whitenedDiv (energySq 1) S) :=
  biased_gaussian_N2_aux (choleskyWhitenProc 1)
    (isIdFixed_choleskyWhitenProc 1 _ (stdGaussianProb_mem_probIdCov 1))
    (fun t ↦ isIdFixed_choleskyWhitenProc 1 _ (gaussianShiftFamily_mem_probIdCov t))
    (fun x ↦ x 0) (continuous_apply 0).measurable
    (fun x hab ↦ (choleskyWhiten_empirical_two_fin1 x).trans (ite_eq_left_iff.mpr (absurd hab)))
    (fun x hab ↦ (choleskyWhiten_empirical_two_fin1 x).trans
      (ite_eq_right_iff.mpr fun heq ↦ absurd heq hab))

end WhiteningGradientBiasErratum

end Papers.arxiv_2507_11387
