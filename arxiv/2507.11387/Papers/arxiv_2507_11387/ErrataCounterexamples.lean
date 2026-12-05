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
public import Papers.arxiv_2507_11387.DiscreteComplexity
public import Papers.arxiv_2507_11387.Counterexamples

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2507_11387.EnergyFourier
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Additional Genuine-Carrier Counterexamples and Discrepancies for `arXiv:2507.11387v1`

Formal counterexamples on canonical Euclidean probability carriers across Sections 7.1.3,
8.1, and 8.2.3 of Auricchio, Brigati, Giudici, and Toscani (`arXiv:2507.11387v1`), under
standard Lean axioms (see `MomentObstructions` for Sections 6.2 and 7.1.3 moment-threshold
obstructions).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators Matrix

namespace Papers.arxiv_2507_11387

section Helpers
private def e0 (n : ℕ) [NeZero n] : EuclidVec n := EuclideanSpace.single (0 : Fin n) 1
private lemma norm_e0 {n : ℕ} [NeZero n] : ‖e0 n‖ = 1 := by simp [e0]
private lemma hasRealMoment_probDirac {n : ℕ} (r : ℝ) (x : EuclidVec n) :
    HasRealMoment r (probDirac x) :=
  hasRealMoment_iff.mpr (by rw [probDirac_toMeasure]; exact integrable_dirac eNorm_lt_top)
private lemma energyCrossIntegral_probDirac_probDirac {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x y : EuclidVec n) : energyCrossIntegral α (probDirac x) (probDirac y) = ‖x - y‖ ^ α := by
  rw [energyCrossIntegral_probDirac_left hα (hasRealMoment_probDirac α y) x,
    probDirac_toMeasure, integral_dirac]
private lemma charFunNeg_probDirac {n : ℕ} (x ξ : EuclidVec n) :
    charFunNeg (probDirac x) ξ = Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) := by
  rw [charFunNeg_apply, probDirac_toMeasure, integral_dirac]
end Helpers

/-! ### Section 8.2.3: `0 ≤ p < 1` Staged Whitening Complexity Obstruction -/
section Sec823WhiteningComplexity
/-- Constant zero divergence `D₀(μ, ν) = 0`. -/
def zeroDiv {n : ℕ} : ProbDiv n := fun _ _ ↦ 0
/-- Definitional unfolding of `zeroDiv`. -/
theorem zeroDiv_def {n : ℕ} : zeroDiv (n := n) = fun _ _ ↦ 0 := by rfl
/-- Application formula for `zeroDiv`. -/
@[grind =] theorem zeroDiv_apply {n : ℕ} (μ ν : ProbMeasure n) : zeroDiv μ ν = 0 := by rfl
/-- Exact linear-in-`N` operation lower bound for every `stagedWhitenCircuit`. -/
theorem stagedWhitenCircuit_ops_ge (k : WhitenKind) (N n : ℕ)
    (prog : Circuit (discretePairInputDim N n) 1) :
    (4 * n + 14 * n * n) * N ≤ (stagedWhitenCircuit k N n prog).ops := by
  rw [stagedWhitenCircuit_ops, mul_assoc 14 n n]; omega
/-- Staged whitening circuit costs cannot satisfy `HasPolyComplexity p` for `p < 1` when `n ≥ 1`
(`IsDivPolyComplex` and `IsWhitenDivPolyComplex` are opaque outside `DiscreteComplexity`). -/
theorem not_hasPolyComplexity_stagedWhitenCircuit_ops_of_lt_one (k : WhitenKind) {n : ℕ}
    [NeZero n] {p : ℝ} (hp1 : p < 1) (innerProg : ∀ N : ℕ, Circuit (discretePairInputDim N n) 1) :
    ¬ HasPolyComplexity p (fun N ↦ ((stagedWhitenCircuit k N n (innerProg N)).ops : ℝ)) := by
  rw [hasPolyComplexity_iff]; rintro ⟨C, _, hC⟩
  have h18 : (18 : ℝ) ≤ 4 * (n : ℝ) + 14 * n * n := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n); nlinarith
  have hle (N : ℕ) (hN : 1 ≤ N) : (N : ℝ) ^ (1 - p) ≤ C / 18 := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hge : (4 * (n : ℝ) + 14 * n * n) * N ≤ (stagedWhitenCircuit k N n (innerProg N)).ops :=
      by exact_mod_cast stagedWhitenCircuit_ops_ge k N n (innerProg N)
    rw [Real.rpow_sub hN0, div_le_iff₀ (Real.rpow_pos_of_pos hN0 p), Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_right h18 hN0.le, hge.trans (hC N hN)]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (sub_pos.mpr hp1)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (C / 18)))
  exact (hle (max 1 N₀) (le_max_left 1 N₀)).not_gt (hN₀ (max 1 N₀) (le_max_right 1 N₀))
end Sec823WhiteningComplexity

/-! ### Section 7.1.3: Pointwise Non-Differentiability of `ℰ_1` on Dirac Shifts -/
section Sec713DiracNonDiff
/-- Explicit value `ℰ_1(δ_{t e_0}, δ_0) = √(2 |t|)`. -/
theorem energyDiv_one_dirac_shift_eq {n : ℕ} [NeZero n] (t : ℝ) :
    energyDiv 1 (probDirac (t • EuclideanSpace.single (0 : Fin n) 1)) (probDirac 0) =
      √(2 * |t|) := by
  rw [energyDiv_def, energySq_eq_rawEnergyQuadForm_pos zero_lt_one one_lt_two
      (hasRealMoment_probDirac 1 _) (hasRealMoment_probDirac 1 0), rawEnergyQuadForm_def,
    energySign_one, one_mul, energyCrossIntegral_probDirac_probDirac zero_le_one _ 0,
    energyCrossIntegral_probDirac_probDirac zero_le_one _ _,
    energyCrossIntegral_probDirac_probDirac zero_le_one (0 : EuclidVec n) 0, sub_zero, norm_smul,
    Real.norm_eq_abs, show ‖EuclideanSpace.single (0 : Fin n) (1 : ℝ)‖ = 1 from norm_e0, mul_one]
  simp [sub_self, Real.zero_rpow one_ne_zero]
/-- Pointwise non-differentiability of `t ↦ ℰ_1(δ_{t e_0}, δ_0)` at `t = 0` on `[0, ∞)`,
without the quadratic-mean parametric regularity `IsDiffParamFamily` (which Dirac shifts fail
via `Desiderata.not_isDiffParamFamily_probDirac_shift`). -/
theorem not_differentiableWithinAt_energyDiv_one_dirac {n : ℕ} [NeZero n] :
    ¬ DifferentiableWithinAt ℝ (fun t : ℝ ↦
      energyDiv 1 (probDirac (t • EuclideanSpace.single (0 : Fin n) 1)) (probDirac 0))
      (Set.Ici 0) 0 := fun hf ↦ by
  let f : ℝ → ℝ := fun t ↦ energyDiv 1 (probDirac (t • e0 n)) (probDirac 0)
  let L := derivWithin f (Ici 0) 0
  have htend : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 L) := (hasDerivWithinAt_iff_tendsto_slope.mp
    hf.hasDerivWithinAt).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ⟨hx.le, hx.ne'⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Metric.ball_mem_nhds _ one_pos))
  let h : ℝ := min (δ / 2) (1 / (|L| + 2) ^ 2); have hh0 : 0 < h := by positivity
  have hlt := abs_sub_lt_iff.mp (by simpa [Real.dist_eq, slope_def_field, f, e0,
    energyDiv_one_dirac_shift_eq, abs_of_pos hh0] using hball ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)), hh0⟩)
  rw [← Real.sqrt_mul zero_le_two] at hlt
  have hsq : (|L| + 2) ^ 2 ≤ (√(2 * h) / h) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), show 2 * h / h ^ 2 = 2 / h by field_simp]
    exact ((le_div_iff₀ hh0).mpr ((mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by positivity)).trans_eq (mul_one_div_cancel (by positivity)))).trans (by gcongr; norm_num)
  linarith [le_abs_self L, le_of_sq_le_sq hsq (by positivity)]
end Sec713DiracNonDiff

/-! ### Section 7.1.3: Negative-Order Discrete Singularity and Divergence -/
section Sec713DiscreteSingularityAndNeg
/-- Any discrete distribution with `N ≥ 1` points has divergent negative-order self-energy. -/
theorem energyCrossLIntegral_neg_discreteProb_self_top {N n : ℕ} [NeZero N] {β : ℝ}
    (hβ : 0 < β) (w : Convexity.StdSimplex ℝ (Fin N)) (x : Fin N → EuclidVec n) :
    energyCrossLIntegral (-β) (discreteProb w x) (discreteProb w x) = ⊤ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, 0 < w.weights i₀ := by
    by_contra! h
    have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      (h i).trans_lt (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
    rw [w.total_of_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))] at hs; exact lt_irrefl _ hs
  have ha : 0 < (discreteProb w x : Measure _) {x i₀} := by
    rw [discreteProb_toMeasure]; simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_apply, mem_singleton_iff, Pi.one_apply]
    have hs := Finset.single_le_sum (f := fun i : Fin N ↦ ENNReal.ofReal (w.weights i) *
      (if x i = x i₀ then 1 else 0)) (fun _ _ ↦ bot_le) (Finset.mem_univ i₀)
    simp only [↓reduceIte, mul_one] at hs; exact (ENNReal.ofReal_pos.mpr hi₀).trans_le hs
  have hprod : 0 < ((discreteProb w x : Measure (EuclidVec n)).prod
      (discreteProb w x : Measure (EuclidVec n))) {(x i₀, x i₀)} := by
    rw [show ({(x i₀, x i₀)} : Set _) = {x i₀} ×ˢ {x i₀} by ext; simp, Measure.prod_prod]
    exact ENNReal.mul_pos ha.ne' ha.ne'
  rw [energyCrossLIntegral_def]
  refine top_unique (le_trans ?_ (setLIntegral_le_lintegral {(x i₀, x i₀)} _))
  rw [setLIntegral_congr_fun (measurableSet_singleton _) (g := fun _ ↦ ⊤) fun p hp ↦ by
      rw [hp, sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβ)],
    setLIntegral_const, ENNReal.top_mul hprod.ne']
/-- Empirical distributions have divergent negative-order self-energy. -/
theorem energyCrossLIntegral_neg_empiricalMeasureN_top {N n : ℕ} [NeZero N] {β : ℝ}
    (hβ : 0 < β) (x : Fin N → EuclidVec n) :
    energyCrossLIntegral (-β) (empiricalMeasureN x) (empiricalMeasureN x) = ⊤ :=
  discreteProb_uniformSimplex x ▸
    energyCrossLIntegral_neg_discreteProb_self_top hβ (uniformSimplex N) x
/-- Empirical distributions fail `HasDensityInLp` for every `p : ℝ≥0∞`. -/
theorem not_hasDensityInLp_empiricalMeasureN {N n : ℕ} [NeZero N] [NeZero n] (p : ℝ≥0∞)
    (x : Fin N → EuclidVec n) : ¬ HasDensityInLp p (empiricalMeasureN x) := fun h ↦ by
  have hz : (empiricalMeasureN x : Measure _) {x 0} = 0 := @measure_singleton _ _ _ h.noAtoms (x 0)
  rw [empiricalMeasureN_toMeasure] at hz
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), indicator_apply, mem_singleton_iff,
    Pi.one_apply, mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, false_or,
    Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left, ite_eq_right_iff,
    one_ne_zero] at hz
  exact hz 0 rfl
private lemma fourierSqEDist_neg_probDirac_of_charFun_le {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β)
    (u : EuclidVec n) {η : ProbMeasure n} {R : ℝ} (hR : 0 < R)
    (hcf : ∀ ξ : EuclidVec n, R < ‖ξ‖ → ‖charFunNeg η ξ‖ ≤ 1 / 2) :
    fourierSqEDist ((n : ℝ) - β) (probDirac u) η = ⊤ := by
  have hint_top :
      ∫⁻ ξ in (Metric.closedBall (0 : EuclidVec n) R)ᶜ, ‖ξ‖ₑ ^ (-((n : ℝ) - β)) = ⊤ := by
    by_contra hne; refine (mt (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (s := -((n : ℝ) - β)) hR).mp (by rw [finrank_euclideanSpace_fin]; linarith))
      ⟨(by fun_prop : Measurable _).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr
        ((setLIntegral_mono_ae' measurableSet_closedBall.compl (.of_forall fun ξ hξ ↦ by
          have hξ0 : 0 < ‖ξ‖ := hR.trans (by simpa [dist_zero_right] using hξ)
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hξ0.le _),
            ← ENNReal.ofReal_rpow_of_pos hξ0, ofReal_norm])).trans_lt
          (lt_top_iff_ne_top.mpr hne))⟩
  refine top_unique ?_; rw [← ENNReal.mul_top (ENNReal.ofReal_pos.mpr
    (by norm_num : (0 : ℝ) < 1 / 4)).ne', ← hint_top, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top, fourierSqEDist_def]
  refine (setLIntegral_mono' measurableSet_closedBall.compl fun ξ hξ ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hc1 : ‖charFunNeg (probDirac u) ξ‖ = 1 := by
    rw [charFunNeg_probDirac]; simp [Complex.norm_exp]
  have hdiff : 1 / 2 ≤ ‖charFunNeg (probDirac u) ξ - charFunNeg η ξ‖ := by
    linarith [norm_sub_norm_le (charFunNeg (probDirac u) ξ) (charFunNeg η ξ), hc1,
      hcf ξ (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)]
  refine mul_le_mul' ?_ le_rfl; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)
private lemma norm_charFunNeg_probScale_stdGaussian_le_half {n : ℕ} {t : ℝ} (ht : 0 < t)
    (ξ : EuclidVec n) (hξ : √(2 * Real.log 2) / t < ‖ξ‖) :
    ‖charFunNeg (probScale t (stdGaussianProb n)) ξ‖ ≤ 1 / 2 := by
  have hcf : charFunNeg (probScale t (stdGaussianProb n)) ξ =
      ((Real.exp (-((t * ‖ξ‖) ^ 2) / 2) : ℝ) : ℂ) := by
    rw [charFunNeg_probScale, charFunNeg_def, stdGaussianProb_toMeasure, charFun_stdGaussian,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hsq : 2 * Real.log 2 ≤ (t * ‖ξ‖) ^ 2 := by
    rw [← Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by simpa [mul_comm] using (div_le_iff₀ ht).mp hξ.le) 2
  rw [hcf, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (Real.exp_le_exp.mpr (by linarith : -(t * ‖ξ‖) ^ 2 / 2 ≤ -Real.log 2)).trans_eq
    (by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div])
/-- In the negative-order regime (`0 < β < n`), `fourierSqEDist (n - β) δ_u (t • γ_n) = ⊤`. -/
theorem fourierSqEDist_neg_probDirac_stdGaussian_top {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β)
    (_hβn : β < n) {t : ℝ} (ht : 0 < t) (u : EuclidVec n) :
    fourierSqEDist ((n : ℝ) - β) (probDirac u) (probScale t (stdGaussianProb n)) = ⊤ :=
  fourierSqEDist_neg_probDirac_of_charFun_le hβ0 u (R := √(2 * Real.log 2) / t)
    (div_pos (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos one_lt_two))) ht)
    (norm_charFunNeg_probScale_stdGaussian_le_half ht)
end Sec713DiscreteSingularityAndNeg

/-! ### Section 7.1.3: Strict Negativity of `rawEnergyQuadForm 3` Off `EqualMomentsUpTo 1` -/
section Sec713AlphaThree
/-- For any `u ≠ v`, `rawEnergyQuadForm 3 (probDirac u) (probDirac v) = -(2 * ‖u - v‖ ^ 3) < 0`,
showing directly that the unclamped form is strictly negative off `EqualMomentsUpTo 1` (where
clamping via `max _ 0` produces `0`). -/
theorem rawEnergyQuadForm_three_probDirac_neg {n : ℕ} (u v : EuclidVec n) (huv : u ≠ v) :
    rawEnergyQuadForm 3 (probDirac u) (probDirac v) = -(2 * ‖u - v‖ ^ 3) ∧
      rawEnergyQuadForm 3 (probDirac u) (probDirac v) < 0 := by
  have hesign : energySign 3 = -1 := by
    rw [energySign_def, ite_eq_left_iff.mpr (fun h ↦ (h (by norm_num)).elim),
      show Int.floor ((3 : ℝ) / 2) = 1 from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      zpow_one]
  have heq : rawEnergyQuadForm 3 (probDirac u) (probDirac v) = -(2 * ‖u - v‖ ^ 3) := by
    rw [rawEnergyQuadForm_def, hesign,
      energyCrossIntegral_probDirac_probDirac (by norm_num : (0 : ℝ) ≤ 3) u v,
      energyCrossIntegral_probDirac_probDirac (by norm_num : (0 : ℝ) ≤ 3) u u,
      energyCrossIntegral_probDirac_probDirac (by norm_num : (0 : ℝ) ≤ 3) v v]
    simp only [sub_self, norm_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), sub_zero]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact neg_lt_zero.mpr (mul_pos zero_lt_two (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) 3))
end Sec713AlphaThree

/-! ### Section 8.1: Whitening Discrepancies -/
section Sec81Advisories
/-- Literal discrepancy witness for Section 8.1 in `n = 1`: ZCA-cor whitened `ℰ_1`
differs from `rawEnergyQuadForm 1`, and re-applying `zcaCorrWhitenMat μ` shifts the mean. -/
theorem zcaCorr_mahalanobisGini_literal_discrepancies :
    let μ := probScale 2 (gaussianShiftFamily 1)
    let ν := probScale 2 (gaussianShiftFamily 4)
    HasPosDefCov μ ∧ HasPosDefCov ν ∧ (∫ x, x ∂(μ : Measure (EuclidVec 1))) ≠ 0 ∧
      (∫ x, x ∂(ν : Measure (EuclidVec 1))) ≠ 0 ∧
      energyDiv 1 (zcaCorrWhitenProc 1 μ) (zcaCorrWhitenProc 1 ν) ≠
        rawEnergyQuadForm 1 (zcaCorrWhitenProc 1 μ) (zcaCorrWhitenProc 1 ν) ∧
      probLinearMap (zcaCorrWhitenMat μ) (zcaCorrWhitenProc 1 μ) ≠ zcaCorrWhitenProc 1 μ := by
  intro μ ν; have hγ := stdGaussianProb_mem_probIdCov 1
  let γ := (stdGaussianProb 1 : Measure (EuclidVec 1))
  let M (t : ℝ) := (gaussianShiftFamily t : Measure (EuclidVec 1))
  have hg := gaussianShiftFamily_mem_probIdCov
  have hpd (t : ℝ) : HasPosDefCov (probScale 2 (gaussianShiftFamily t)) :=
    probDiagScale_const 2 _ ▸ hasPosDefCov_probDiagScale (isPosDiag_const zero_lt_two)
      (hasPosDefCov_of_mem_probIdCov (hg t))
  have hmean_g (t : ℝ) : ∫ x, x ∂M t = t • e0 1 := by
    have hid : Integrable (fun x : EuclidVec 1 ↦ x) γ := hγ.1.integrable one_le_two
    rw [show M t = (gaussianShiftFamily t : Measure _) from rfl, gaussianShiftFamily_def,
      probMap_toMeasure, integral_map (by fun_prop) (by fun_prop)]
    change ∫ x : EuclidVec 1, x + t • e0 1 ∂γ = t • e0 1
    rw [integral_add hid (integrable_const _), show γ = _ from stdGaussianProb_toMeasure 1,
      integral_id_stdGaussian, integral_const, probReal_univ, one_smul, zero_add]
  have hmean_sc (c t : ℝ) :
      ∫ x, x ∂(probScale c (gaussianShiftFamily t) : Measure (EuclidVec 1)) = (c * t) • e0 1 := by
    rw [probScale_toMeasure, integral_map (by fun_prop) (by fun_prop), integral_smul, hmean_g,
      smul_smul]
  have hnz (t : ℝ) (ht : t ≠ 0) :
      (∫ x, x ∂(probScale 2 (gaussianShiftFamily t) : Measure (EuclidVec 1))) ≠ 0 := fun h0 ↦
    ht (by have h := congrArg (· 0) h0; rw [hmean_sc] at h; simpa [e0] using h)
  have hwh (t : ℝ) :
      zcaCorrWhitenProc 1 (probScale 2 (gaussianShiftFamily t)) = gaussianShiftFamily t := by
    rw [← probDiagScale_const, isScaleStableOn_zcaCorrWhitenProc 1 (isPosDiag_const zero_lt_two) _
      (hasPosDefCov_of_mem_probIdCov (hg t)), isIdFixed_zcaCorrWhitenProc 1 _ (hg t)]
  refine ⟨hpd 1, hpd 4, hnz 1 one_ne_zero, hnz 4 (by norm_num), ?_, ?_⟩
  · rw [hwh 1, hwh 4]; intro heq
    have hm1 (t : ℝ) : HasRealMoment 1 (gaussianShiftFamily t) := hasRealMoment_iff.mpr
      (by simpa [Real.rpow_one] using ((hg t).1.integrable one_le_two).norm)
    have hsq_eq := (congrArg Real.sqrt (energySq_eq_rawEnergyQuadForm_pos zero_lt_one one_lt_two
      (hm1 1) (hm1 4))).symm.trans ((energyDiv_def 1 _ _).symm.trans heq)
    have hcross14 :
        3 ≤ energyCrossIntegral 1 (gaussianShiftFamily 1) (gaussianShiftFamily 4) := by
      have hi1 : Integrable (fun p : EuclidVec 1 × EuclidVec 1 ↦ p.1) ((M 1).prod (M 4)) :=
        ((hg 1).1.integrable one_le_two).comp_fst _
      have hi2 : Integrable (fun p : EuclidVec 1 × EuclidVec 1 ↦ p.2) ((M 1).prod (M 4)) :=
        ((hg 4).1.integrable one_le_two).comp_snd _
      have hni := norm_integral_le_integral_norm
        (fun p : EuclidVec 1 × EuclidVec 1 ↦ p.1 - p.2) (μ := (M 1).prod (M 4))
      rw [integral_sub hi1 hi2, integral_fun_fst (fun x : EuclidVec 1 ↦ x),
        integral_fun_snd (fun y : EuclidVec 1 ↦ y), probReal_univ, probReal_univ, one_smul,
        one_smul, hmean_g 1, hmean_g 4, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_e0,
        mul_one] at hni
      rw [energyCrossIntegral_def]; norm_num at hni; simpa [Real.rpow_one] using hni
    have hstd_sq : ∫ x : EuclidVec 1, ‖x‖ ^ 2 ∂γ = 1 := by
      have hc0 : MemLp (fun x : EuclidVec 1 ↦ x 0) 2 γ :=
        hγ.1.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj 0)
      have hm0 : ∫ x : EuclidVec 1, x 0 ∂γ = 0 := by
        simpa [γ, stdGaussianProb_toMeasure, integral_id_stdGaussian] using
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).integral_comp_comm
            (hγ.1.integrable one_le_two)
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hγ.2
      rw [TauCeti.covMatrix_apply, covariance_self hc0.aemeasurable, variance_eq_sub hc0, hm0,
        zero_pow two_ne_zero, sub_zero] at h00
      exact (integral_congr_ae (.of_forall fun x ↦ by simp [EuclideanSpace.norm_sq_eq])).trans h00
    have hstd_self : energyCrossIntegral 1 (stdGaussianProb 1) (stdGaussianProb 1) ≤ 2 := by
      have hi_sq : Integrable (fun x : EuclidVec 1 ↦ ‖x‖ ^ 2) γ := hγ.1.norm.integrable_sq
      have hs : Integrable (fun p : EuclidVec 1 × EuclidVec 1 ↦ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)
          (γ.prod γ) := ((hi_sq.comp_fst _).add (hi_sq.comp_snd _)).div_const 2
      have hle_sum : energyCrossIntegral 1 (stdGaussianProb 1) (stdGaussianProb 1) ≤
          ∫ p : EuclidVec 1 × EuclidVec 1, (1 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) ∂(γ.prod γ) := by
        rw [energyCrossIntegral_def]; exact integral_mono
          (integrable_norm_sub_rpow_of_hasRealMoment zero_le_one
            (stdGaussianProb_hasRealMoment 1 zero_lt_one)
            (stdGaussianProb_hasRealMoment 1 zero_lt_one)) ((integrable_const (1 : ℝ)).add hs)
          fun p ↦ by change _ ≤ 1 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2; rw [Real.rpow_one]; nlinarith
            [norm_sub_le p.1 p.2, sq_nonneg (‖p.1‖ - 1), sq_nonneg (‖p.2‖ - 1)]
      rw [integral_add (integrable_const 1) hs, integral_div, integral_add (hi_sq.comp_fst _)
        (hi_sq.comp_snd _), integral_const, probReal_univ, one_smul, integral_fun_fst
        (fun x : EuclidVec 1 ↦ ‖x‖ ^ 2), integral_fun_snd (fun y : EuclidVec 1 ↦ ‖y‖ ^ 2),
        probReal_univ, one_smul, hstd_sq] at hle_sum; linarith
    have hself_eq (t : ℝ) :
        energyCrossIntegral 1 (gaussianShiftFamily t) (gaussianShiftFamily t) =
          energyCrossIntegral 1 (stdGaussianProb 1) (stdGaussianProb 1) := by
      rw [energyCrossIntegral_def, energyCrossIntegral_def, gaussianShiftFamily_def,
        probMap_toMeasure, Measure.map_prod_map _ _ (continuous_id.add continuous_const).measurable
          (continuous_id.add continuous_const).measurable, integral_map (by fun_prop) (by fun_prop)]
      exact integral_congr_ae (.of_forall fun p ↦ by simp)
    have h2 : 2 ≤ rawEnergyQuadForm 1 (gaussianShiftFamily 1) (gaussianShiftFamily 4) := by
      rw [rawEnergyQuadForm_def, energySign_one, one_mul]; linarith [hself_eq 1, hself_eq 4]
    have hsq := congrArg (· ^ 2) hsq_eq; rw [Real.sq_sqrt (by linarith)] at hsq; nlinarith
  · rw [hwh 1, zcaCorrWhitenMat_def, show μ = probLinearMap ((2 : ℝ) • 1) (gaussianShiftFamily 1)
        from (probLinearMap_smul_one 2 _).symm, covMatrix_probLinearMap _ (hg 1).1, (hg 1).2,
      show ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * 1 * ((2 : ℝ) • 1)ᵀ = (4 : ℝ) • 1 by
        rw [mul_one, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, mul_one,
          smul_smul, show (2 : ℝ) * 2 = (4 : ℝ) by norm_num],
      zcaCorrWhiten_smul_one 1 (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      probLinearMap_smul_one]
    exact fun heq ↦ absurd (congrArg (fun ρ : ProbMeasure 1 ↦
      (∫ x, x ∂(ρ : Measure (EuclidVec 1))) 0) heq) (by rw [hmean_sc, hmean_g]; simp [e0])
end Sec81Advisories

end Papers.arxiv_2507_11387
