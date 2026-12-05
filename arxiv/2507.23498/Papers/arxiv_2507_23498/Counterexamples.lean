module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason J. Bramburger, "On the lattice
   property of the Koopman operator spectrum", arXiv:2507.23498 (v1),
   https://arxiv.org/abs/2507.23498. Original paper copyright (c) 2025 Jason J. Bramburger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Spectrum
public import Papers.arxiv_2507_23498.Basic
public import Papers.arxiv_2507_23498.Defs
public import Papers.arxiv_2507_23498.StochasticMarkov

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.NumberTheory.Real.Irrational

/-!
# Counterexamples and Source Discrepancy Witnesses for `arXiv:2507.23498v1`

Formalizes compiling counterexamples on genuine canonical carriers (satisfying all standing and
local assumptions of the paper) for every statement discrepancy recorded in
`README.md#formalization-notes` from Jason J. Bramburger,
*On the lattice property of the Koopman operator spectrum* (`arXiv:2507.23498v1`), inside
`namespace Papers.arxiv_2507_23498`:

1. **General Weyl criterion (Section 1 Eq. `(1.4)`, lines 110–113)**:
   for the one-sided Bernoulli shift on `(ℕ → Bool, Measure.infinitePi fun _ ↦ uniformBoolMeasure)`,
   `K` is a bounded isometric Koopman operator on $L^2(\mu)$, `(0 : ℂ) ∈ spectrum ℂ K`, yet
   `(0 : ℂ) ∉ K.approximatePointSpectrum`.
2. **Literal Theorem 1.1 (`thm:Main`, lines 117–119) and Corollary 1.2 (lines 123–129) without
   measure preservation**:
   on `(ℕ, geometricOneFourthMeasure, Nat.succ)`, `Nat.succ` is continuous and induces a bounded
   Koopman operator `K` with `‖K‖ ≤ 2`, `(3 / 2 : ℂ) ∈ spectrum ℂ K` (`1 < ‖3 / 2‖`, refuting
   Corollary 1.2), and `(3 / 2 : ℂ) * (3 / 2 : ℂ) = 9 / 4 ∉ spectrum ℂ K` (refuting literal
   `thm:Main`).
3. **Eq. `(1.2)` (lines 85–92) and literal `thm:Main` without ergodicity (unitary case)**:
   on `(Fin 5, finFiveUniformMeasure, permTwoThreeCycle)`, `K` is unitary (so Weyl's criterion
   holds), `-1` and `ζ = exp(2πi / 3)` are eigenvalues with eigenfunctions `u₁, u₂` whose
   pointwise product `u₁ * u₂ = 0`, and `(-1) * ζ ∉ spectrum ℂ K`.
4. **Line 155 Markov non-lattice criterion (`λ = 0` omission)**:
   the rank-one row-stochastic matrix `[[1, 0], [1, 0]]` has `0 ∈ spectrum ℂ` (`‖0‖ ≠ 1`), yet
   its spectrum `{0, 1}` is multiplicatively closed.
5. **Section 3 Eq. `(3.8)` (line 248) truncation inequality**:
   even on the ergodic unitary irrational circle rotation `(AddCircle 1, haarAddCircle, (√2 + ·))`
   with `λ = 1`, for every `m, k ≥ 1` there is a real-valued `f` of unit $L^2$-norm satisfying
   `|f (√2 + x) - f x| < 1 / k ^ 6` everywhere on `AddCircle 1` (hence `M_m = univ`), yet at a
   sign-change point `|truncObs m k (f (√2 + x)) - truncObs m k (f x)| = 2 / k > 1 / k ^ 6`.

## Main declarations

- `Papers.arxiv_2507_23498.counterexample_weyl_criterion_nonnormal`.
- `Papers.arxiv_2507_23498.hasBoundedKoopmanPullback_succ_geometricOneFourthMeasure`,
  `Papers.arxiv_2507_23498.memLp_threeHalvesPow_geometricOneFourthMeasure`,
  `Papers.arxiv_2507_23498.counterexample_non_measurePreserving_main_and_cor12`.
- `Papers.arxiv_2507_23498.counterexample_eq12_and_nonergodic_unitary_main`.
- `Papers.arxiv_2507_23498.spectrum_koopmanRankOneMarkovMat`,
  `Papers.arxiv_2507_23498.counterexample_markov_line155_zero_eigenvalue`.
- `Papers.arxiv_2507_23498.counterexample_section3_truncation_ineq`.

## Source correspondence

Corresponds to `KoopSpec.tex` (`arXiv:2507.23498v1`):

- Section 1, Eq. `(1.4)` (lines 110–113): `counterexample_weyl_criterion_nonnormal`.
- Section 1, `thm:Main` (lines 117–119) & Corollary 1.2 (lines 123–129):
  `counterexample_non_measurePreserving_main_and_cor12`.
- Section 1, Eq. `(1.2)` (lines 85–92) & `thm:Main` (lines 117–119):
  `counterexample_eq12_and_nonergodic_unitary_main`.
- Section 2, line 155: `spectrum_koopmanRankOneMarkovMat`,
  `counterexample_markov_line155_zero_eigenvalue`.
- Section 3, Eq. `(3.8)` (line 248): `counterexample_section3_truncation_ineq`.

## Formalization Notes

All five counterexamples witness the compiled-source discrepancies documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_23498

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Weyl's criterion fails for non-normal Koopman operators `(1.4)` -/

section WeylCounterexample

/-- **Counterexample to general Weyl's criterion `(1.4)`**: for the continuous
probability-preserving one-sided Bernoulli shift on `ℕ → Bool`, `K` is bounded (`‖K‖ ≤ 1`) and
`(0 : ℂ) ∈ spectrum ℂ K`, yet `(0 : ℂ) ∉ K.approximatePointSpectrum`. -/
theorem counterexample_weyl_criterion_nonnormal :
    let hErg := (Measure.isStronglyMixing_shift_infinitePi_const uniformBoolMeasure).ergodic
    let K := koopmanL2CLM (TauCeti.Probability.shift Bool) hErg.toMeasurePreserving
    Continuous (TauCeti.Probability.shift Bool) ∧ ‖K‖ ≤ 1 ∧
      (0 : ℂ) ∈ spectrum ℂ K ∧ (0 : ℂ) ∉ K.approximatePointSpectrum := by
  intro hErg K
  obtain ⟨h0_spec, h0_ap⟩ := bernoulliShift_zero_notMem_approximatePointSpectrum
  refine ⟨?_, norm_koopmanL2CLM_le _ _, h0_spec, h0_ap⟩
  exact continuous_pi fun n ↦ continuous_apply (n + 1)

end WeylCounterexample

/-! ### 2. Non-measure-preserving counterexample to literal `thm:Main` and Corollary 1.2 -/

section NonMeasurePreservingCounterexample

/-- `Nat.succ` has bounded $L^2$ Koopman pullback with constant `2` on
`(ℕ, geometricOneFourthMeasure)`. -/
theorem hasBoundedKoopmanPullback_succ_geometricOneFourthMeasure :
    Dynamics.Semigroup.HasBoundedKoopmanPullback geometricOneFourthMeasure Nat.succ 2 := by
  refine Dynamics.Semigroup.hasBoundedKoopmanPullback_of_map_le (by norm_num)
    (measurable_of_countable Nat.succ) ?_
  have hpt : ∀ k : ℕ,
      (Measure.map Nat.succ geometricOneFourthMeasure) {k} ≤
        (ENNReal.ofReal (2 ^ 2) • geometricOneFourthMeasure) {k} := by
    intro k
    rw [Measure.map_apply (measurable_of_countable Nat.succ) (measurableSet_singleton k),
      smul_apply, smul_eq_mul]
    cases k with
    | zero =>
      have hpre : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext n; simp
      rw [hpre, measure_empty]
      exact zero_le
    | succ n =>
      have hpre : Nat.succ ⁻¹' ({n + 1} : Set ℕ) = {n} := by
        ext m
        simp [Nat.succ_eq_add_one]
      rw [hpre, geometricOneFourthMeasure_singleton, geometricOneFourthMeasure_singleton,
        pow_succ' (1 / 4 : ℝ≥0∞) n]
      have h4 : ENNReal.ofReal ((2 : ℝ) ^ 2) = 4 := by norm_num
      rw [h4]
      refine le_of_eq ?_
      calc (3 / 4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n
          = (4 * (1 / 4 : ℝ≥0∞)) * ((3 / 4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n) := by
            have h4mul : (4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 1 := by
              refine (ENNReal.toReal_eq_toReal_iff'
                (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.div_ne_top (by norm_num)
                  (by norm_num))) ENNReal.one_ne_top).mp ?_
              rw [ENNReal.toReal_mul, ENNReal.toReal_div]
              norm_num
            rw [h4mul, one_mul]
        _ = 4 * ((3 / 4 : ℝ≥0∞) * ((1 / 4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n)) := by ring
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  conv_lhs => rw [← Measure.sum_smul_dirac (Measure.map Nat.succ geometricOneFourthMeasure)]
  conv_rhs =>
    rw [← Measure.sum_smul_dirac (ENNReal.ofReal ((2 : ℝ) ^ 2) • geometricOneFourthMeasure)]
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  refine tsum_le_tsum fun k ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hpt k) zero_le

/-- The geometric sequence `n ↦ (3 / 2 : ℂ) ^ n` lies in `Lp ℂ 2 geometricOneFourthMeasure`. -/
theorem memLp_threeHalvesPow_geometricOneFourthMeasure :
    MemLp (fun n : ℕ ↦ (3 / 2 : ℂ) ^ n) 2 geometricOneFourthMeasure := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_of_countable _).aestronglyMeasurable).mpr ?_
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  change ∫⁻ n : ℕ, ‖‖(3 / 2 : ℂ) ^ n‖ ^ 2‖ₑ ∂geometricOneFourthMeasure < ⊤
  have hofReal94 : ENNReal.ofReal (9 / 4 : ℝ) = (9 / 4 : ℝ≥0∞) := by
    refine (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp ?_
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_div]
    norm_num
  have hfn : (fun n : ℕ ↦ ‖‖(3 / 2 : ℂ) ^ n‖ ^ 2‖ₑ) = fun n : ℕ ↦ (9 / 4 : ℝ≥0∞) ^ n := by
    ext n
    have hnorm : ‖(3 / 2 : ℂ) ^ n‖ ^ 2 = (9 / 4 : ℝ) ^ n := by
      rw [norm_pow, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat, ← pow_mul,
        mul_comm n 2, pow_mul]
      norm_num
    rw [hnorm, Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_pow (by positivity), hofReal94]
  rw [hfn, lintegral_countable']
  have hterm : (fun n : ℕ ↦ (9 / 4 : ℝ≥0∞) ^ n * geometricOneFourthMeasure {n}) =
      fun n : ℕ ↦ (3 / 4 : ℝ≥0∞) * (9 / 16 : ℝ≥0∞) ^ n := by
    ext n
    rw [geometricOneFourthMeasure_singleton]
    have hpow : (9 / 4 : ℝ≥0∞) ^ n * (1 / 4 : ℝ≥0∞) ^ n = (9 / 16 : ℝ≥0∞) ^ n := by
      rw [← mul_pow]
      congr 1
      refine (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.div_ne_top (by norm_num) (by norm_num)))
        (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp ?_
      simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      norm_num
    calc (9 / 4 : ℝ≥0∞) ^ n * ((3 / 4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n)
        = (3 / 4 : ℝ≥0∞) * ((9 / 4 : ℝ≥0∞) ^ n * (1 / 4 : ℝ≥0∞) ^ n) := by ring
      _ = (3 / 4 : ℝ≥0∞) * (9 / 16 : ℝ≥0∞) ^ n := by rw [hpow]
  rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h16_ne : (1 - 9 / 16 : ℝ≥0∞) ≠ 0 := fun h0 ↦ by
    have hle : (1 : ℝ≥0∞) ≤ 9 / 16 := tsub_eq_zero_iff_le.mp h0
    have hle' := ENNReal.toReal_mono (ENNReal.div_ne_top (by norm_num) (by norm_num)) hle
    simp only [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat] at hle'
    norm_num at hle'
  exact ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num))
    (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h16_ne))

/-- **Counterexample to literal Theorem 1.1 (`thm:Main`) and literal Corollary 1.2**: on the
discrete probability space `(ℕ, geometricOneFourthMeasure)`, `Nat.succ` is continuous and defines a
bounded Koopman operator `K` (`‖K‖ ≤ 2`) with `(3 / 2 : ℂ) ∈ spectrum ℂ K` (`1 < ‖3 / 2‖`),
while `(3 / 2 : ℂ) * (3 / 2 : ℂ) = 9 / 4 ∉ spectrum ℂ K`. -/
theorem counterexample_non_measurePreserving_main_and_cor12 :
    let K := boundedKoopmanL2CLM Nat.succ hasBoundedKoopmanPullback_succ_geometricOneFourthMeasure
    Continuous Nat.succ ∧ IsProbabilityMeasure geometricOneFourthMeasure ∧ ‖K‖ ≤ 2 ∧
      (3 / 2 : ℂ) ∈ spectrum ℂ K ∧ 1 < ‖(3 / 2 : ℂ)‖ ∧
      (3 / 2 : ℂ) * (3 / 2 : ℂ) ∉ spectrum ℂ K := by
  intro K
  let f : ℕ → ℂ := fun n ↦ (3 / 2 : ℂ) ^ n
  let φ : Lp ℂ 2 geometricOneFourthMeasure :=
    memLp_threeHalvesPow_geometricOneFourthMeasure.toLp f
  have hφ0 : φ ≠ 0 := fun h0 ↦ by
    have hae : f =ᵐ[geometricOneFourthMeasure] 0 :=
      memLp_threeHalvesPow_geometricOneFourthMeasure.coeFn_toLp.symm.trans
        ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero _ _ _))
    have hnull : geometricOneFourthMeasure ({0} : Set ℕ) = 0 :=
      measure_mono_null (fun x hx ↦ by
        simp only [mem_singleton_iff] at hx
        subst hx
        simp [f]) (ae_iff.mp hae)
    rw [geometricOneFourthMeasure_singleton] at hnull
    norm_num at hnull
  have hKφ : K φ = (3 / 2 : ℂ) • φ := by
    dsimp only [K, φ]
    rw [boundedKoopmanL2CLM_toLp]
    refine Lp.ext_iff.mpr ?_
    refine (MemLp.coeFn_toLp _).trans ?_
    have hsmul : ⇑((3 / 2 : ℂ) • memLp_threeHalvesPow_geometricOneFourthMeasure.toLp f) =ᵐ[
        geometricOneFourthMeasure] fun n ↦ (3 / 2 : ℂ) * f n :=
      (Lp.coeFn_smul _ _).trans
        (memLp_threeHalvesPow_geometricOneFourthMeasure.coeFn_toLp.mono fun _ hn ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [hn])
    refine EventuallyEq.trans (Eventually.of_forall fun n ↦ ?_) hsmul.symm
    simp [f, pow_succ']
  have hspec_mem : (3 / 2 : ℂ) ∈ spectrum ℂ K :=
    mem_spectrum_of_boundedKoopmanL2CLM_eigenvalue Nat.succ
      hasBoundedKoopmanPullback_succ_geometricOneFourthMeasure hφ0 hKφ
  have hnorm_gt : 1 < ‖(3 / 2 : ℂ)‖ := by norm_num
  have hnot_mem : (3 / 2 : ℂ) * (3 / 2 : ℂ) ∉ spectrum ℂ K := fun hmem ↦ by
    have hball := spectrum_boundedKoopmanL2CLM_subset_closedBall Nat.succ
      hasBoundedKoopmanPullback_succ_geometricOneFourthMeasure hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    norm_num at hball
  exact ⟨continuous_of_discreteTopology, inferInstance,
    norm_boundedKoopmanL2CLM_le Nat.succ hasBoundedKoopmanPullback_succ_geometricOneFourthMeasure,
    hspec_mem, hnorm_gt, hnot_mem⟩

end NonMeasurePreservingCounterexample

/-! ### 3. Unitary non-ergodic counterexample to Eq. `(1.2)` and literal `thm:Main` -/

section NonErgodicUnitaryCounterexample

/-- **Counterexample to Eq. `(1.2)` and unitary literal `thm:Main`**: on the five-state uniform
probability space `(Fin 5, finFiveUniformMeasure)` with `permTwoThreeCycle`, `K` is unitary (so
Weyl's criterion holds), `-1` and `ζ = exp(2πi / 3)` are genuine $L^2$ eigenvalues whose
eigenfunctions `u₁, u₂` satisfy `u₁ * u₂ = 0`, and `(-1 : ℂ) * ζ ∉ spectrum ℂ K`. -/
theorem counterexample_eq12_and_nonergodic_unitary_main :
    let K := koopmanL2CLM permTwoThreeCycle measurePreserving_permTwoThreeCycle
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let u₁ : Fin 5 → ℂ := ![1, -1, 0, 0, 0]
    let u₂ : Fin 5 → ℂ := ![0, 0, 1, ζ, ζ ^ 2]
    Continuous permTwoThreeCycle ∧ IsProbabilityMeasure finFiveUniformMeasure ∧
      K ∈ unitary (Lp ℂ 2 finFiveUniformMeasure →L[ℂ] Lp ℂ 2 finFiveUniformMeasure) ∧
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      (u₁ ∘ permTwoThreeCycle = (-1 : ℂ) • u₁) ∧
      (u₂ ∘ permTwoThreeCycle = ζ • u₂) ∧
      (u₁ * u₂ = 0) ∧
      (-1 : ℂ) ∈ spectrum ℂ K ∧ ζ ∈ spectrum ℂ K ∧
      (-1 : ℂ) * ζ ∉ spectrum ℂ K := by
  intro K ζ u₁ u₂
  have hζ_cube : ζ ^ 3 = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [show (3 : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  have hζ_re : ζ.re = -(1 / 2 : ℝ) := by
    dsimp only [ζ]
    rw [show 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hζ_ne_one : ζ ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    rw [hζ_re, Complex.one_re] at hre
    norm_num at hre
  have hζ_sq_ne_one : ζ ^ 2 ≠ 1 := fun h2 ↦ hζ_ne_one <| by
    calc ζ = ζ * 1 := (mul_one ζ).symm
      _ = ζ * ζ ^ 2 := by rw [h2]
      _ = ζ ^ 3 := by ring
      _ = 1 := hζ_cube
  have hmp_symm : MeasurePreserving permTwoThreeCycle.symm
      finFiveUniformMeasure finFiveUniformMeasure := by
    refine ⟨measurable_of_finite _, Measure.ext_iff_singleton.mpr fun j ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton j)]
    have hpre : permTwoThreeCycle.symm ⁻¹' ({j} : Set (Fin 5)) = {permTwoThreeCycle j} := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hpre, finFiveUniformMeasure_singleton, finFiveUniformMeasure_singleton]
  have hunit : K ∈ unitary (Lp ℂ 2 finFiveUniformMeasure →L[ℂ] Lp ℂ 2 finFiveUniformMeasure) :=
    koopmanL2CLM_mem_unitary measurePreserving_permTwoThreeCycle hmp_symm
      (Eventually.of_forall fun i ↦ by simp)
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 0)
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 2)
  have hu₁_eig : u₁ ∘ permTwoThreeCycle = (-1 : ℂ) • u₁ := by
    ext i
    fin_cases i <;> simp [u₁]
  have hu₂_eig : u₂ ∘ permTwoThreeCycle = ζ • u₂ := by
    ext i
    fin_cases i
    · simp [u₂]
    · simp [u₂]
    · simp [u₂]
    · simp only [Fin.reduceFinMk, Fin.isValue, Function.comp_apply, permTwoThreeCycle_three,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val, u₂]
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, Function.comp_apply, permTwoThreeCycle_four,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val, u₂]
      rw [← pow_succ', hζ_cube]
  have hprod_zero : u₁ * u₂ = 0 := by
    ext i
    fin_cases i <;> simp [u₁, u₂]
  have hmem_u₁ : MemLp u₁ 2 finFiveUniformMeasure :=
    MemLp.of_bound (measurable_of_finite u₁).aestronglyMeasurable 1 (Eventually.of_forall fun i ↦ by
      fin_cases i <;> simp [u₁])
  have hmem_u₂ : MemLp u₂ 2 finFiveUniformMeasure :=
    MemLp.of_bound (measurable_of_finite u₂).aestronglyMeasurable 1 (Eventually.of_forall fun i ↦ by
      have hnorm_ζ : ‖ζ‖ = 1 := by
        dsimp only [ζ]
        rw [show 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      fin_cases i <;> simp [u₂, hnorm_ζ])
  let φ₁ : Lp ℂ 2 finFiveUniformMeasure := hmem_u₁.toLp u₁
  let φ₂ : Lp ℂ 2 finFiveUniformMeasure := hmem_u₂.toLp u₂
  have hφ₁_ne : φ₁ ≠ 0 := fun h0 ↦ by
    have hae : u₁ =ᵐ[finFiveUniformMeasure] 0 :=
      hmem_u₁.coeFn_toLp.symm.trans ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero _ _ _))
    have hnull : finFiveUniformMeasure ({0} : Set (Fin 5)) = 0 :=
      measure_mono_null (fun i hi ↦ by
        simp only [mem_singleton_iff] at hi; subst hi; simp [u₁]) (ae_iff.mp hae)
    rw [finFiveUniformMeasure_singleton] at hnull
    norm_num at hnull
  have hφ₂_ne : φ₂ ≠ 0 := fun h0 ↦ by
    have hae : u₂ =ᵐ[finFiveUniformMeasure] 0 :=
      hmem_u₂.coeFn_toLp.symm.trans ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero _ _ _))
    have hnull : finFiveUniformMeasure ({2} : Set (Fin 5)) = 0 :=
      measure_mono_null (fun i hi ↦ by
        simp only [mem_singleton_iff] at hi; subst hi; simp [u₂]) (ae_iff.mp hae)
    rw [finFiveUniformMeasure_singleton] at hnull
    norm_num at hnull
  have hKφ₁ : K φ₁ = (-1 : ℂ) • φ₁ := by
    dsimp only [K, φ₁]
    rw [← boundedKoopmanL2CLM_eq_koopmanL2CLM, boundedKoopmanL2CLM_toLp]
    refine Lp.ext_iff.mpr <| (MemLp.coeFn_toLp _).trans ?_
    refine EventuallyEq.trans (Eventually.of_forall fun i ↦ congr_fun hu₁_eig i) ?_
    exact ((Lp.coeFn_smul (-1 : ℂ) _).trans
      (hmem_u₁.coeFn_toLp.mono fun _ hi ↦ by simp [hi])).symm
  have hKφ₂ : K φ₂ = ζ • φ₂ := by
    dsimp only [K, φ₂]
    rw [← boundedKoopmanL2CLM_eq_koopmanL2CLM, boundedKoopmanL2CLM_toLp]
    refine Lp.ext_iff.mpr <| (MemLp.coeFn_toLp _).trans ?_
    refine EventuallyEq.trans (Eventually.of_forall fun i ↦ congr_fun hu₂_eig i) ?_
    exact ((Lp.coeFn_smul ζ _).trans
      (hmem_u₂.coeFn_toLp.mono fun _ hi ↦ by simp [hi])).symm
  have hm1_spec : (-1 : ℂ) ∈ spectrum ℂ K :=
    mem_spectrum_of_koopmanL2CLM_eigenvalue permTwoThreeCycle measurePreserving_permTwoThreeCycle
      hφ₁_ne hKφ₁
  have hζ_spec : ζ ∈ spectrum ℂ K :=
    mem_spectrum_of_koopmanL2CLM_eigenvalue permTwoThreeCycle measurePreserving_permTwoThreeCycle
      hφ₂_ne hKφ₂
  have hnot_mem : (-1 : ℂ) * ζ ∉ spectrum ℂ K := by
    let c : ℂ := (-1 : ℂ) * ζ
    let p : Polynomial ℂ := (Polynomial.X ^ 3 - 1) * (Polynomial.X ^ 2 - 1)
    have hp_ann : Polynomial.aeval K p = 0 := by
      ext1 φ
      simp only [p, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, zero_apply,
        mul_apply_eq_comp]
      have hpow : ∀ (n : ℕ) (ψ : Lp ℂ 2 finFiveUniformMeasure),
          ⇑((K ^ n) ψ) =ᵐ[finFiveUniformMeasure] fun i ↦ ⇑ψ (permTwoThreeCycle^[n] i) := by
        intro n ψ
        dsimp only [K]
        rw [← boundedKoopmanL2CLM_eq_koopmanL2CLM, boundedKoopmanL2CLM_pow_apply]
        exact coeFn_boundedKoopmanL2CLM _ _ ψ
      let ψ : Lp ℂ 2 finFiveUniformMeasure := (K ^ 2) φ - φ
      have hψ_eq : (K ^ 2 - (1 : Lp ℂ 2 finFiveUniformMeasure →L[ℂ]
          Lp ℂ 2 finFiveUniformMeasure)) φ = ψ := by
        rw [sub_apply, one_apply_eq_self]
      have hψ : ⇑ψ =ᵐ[finFiveUniformMeasure] fun i ↦ ⇑φ (permTwoThreeCycle^[2] i) - ⇑φ i := by
        have hsub : ⇑ψ =ᵐ[finFiveUniformMeasure] ⇑((K ^ 2) φ) - ⇑φ :=
          Lp.coeFn_sub ((K ^ 2) φ) φ
        exact hsub.trans ((hpow 2 φ).mono fun i hi ↦ by simp [hi])
      have h3 : ⇑((K ^ 3) ψ - ψ) =ᵐ[finFiveUniformMeasure]
          fun i ↦ ⇑ψ (permTwoThreeCycle^[3] i) - ⇑ψ i := by
        have hsub : ⇑((K ^ 3) ψ - ψ) =ᵐ[finFiveUniformMeasure] ⇑((K ^ 3) ψ) - ⇑ψ :=
          Lp.coeFn_sub ((K ^ 3) ψ) ψ
        exact hsub.trans ((hpow 3 ψ).mono fun i hi ↦ by simp [hi])
      have hcomp3 : (fun i ↦ ⇑ψ (permTwoThreeCycle^[3] i)) =ᵐ[finFiveUniformMeasure]
          fun i ↦ ⇑φ (permTwoThreeCycle^[2] (permTwoThreeCycle^[3] i)) -
            ⇑φ (permTwoThreeCycle^[3] i) :=
        (measurePreserving_permTwoThreeCycle.iterate 3).quasiMeasurePreserving.ae_eq_comp hψ
      rw [hψ_eq, sub_apply, one_apply_eq_self]
      refine Lp.ext_iff.mpr ?_
      change ⇑((K ^ 3) ψ - ψ) =ᵐ[finFiveUniformMeasure] ⇑(0 : Lp ℂ 2 finFiveUniformMeasure)
      refine h3.trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 finFiveUniformMeasure).symm
      filter_upwards [hψ, hcomp3] with i hi1 hi2
      simp only [Pi.zero_apply]
      rw [hi1, hi2]
      fin_cases i <;> simp [Function.iterate_succ_apply']
    have hneg : c = -ζ := by ring
    obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := c)
    have hpeval : p.eval c ≠ 0 := by
      simp only [p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, hneg]
      have hc3 : (-ζ) ^ 3 - 1 ≠ 0 := by
        rw [neg_pow, hζ_cube]
        norm_num
      have hc2 : (-ζ) ^ 2 - 1 ≠ 0 := by
        rw [neg_sq]
        exact sub_ne_zero.mpr hζ_sq_ne_one
      exact mul_ne_zero hc3 hc2
    let Q := Polynomial.aeval K q
    have hleft : (K - c • (1 : Lp ℂ 2 finFiveUniformMeasure →L[ℂ] Lp ℂ 2 finFiveUniformMeasure)) *
        Q =
          -(p.eval c) •
            (1 : Lp ℂ 2 finFiveUniformMeasure →L[ℂ] Lp ℂ 2 finFiveUniformMeasure) := by
      have haev := congrArg (Polynomial.aeval K) hq
      simpa only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, hp_ann, zero_sub, neg_smul, Q] using haev.symm
    have hright :
        Q * (K - c • (1 : Lp ℂ 2 finFiveUniformMeasure →L[ℂ] Lp ℂ 2 finFiveUniformMeasure)) =
          -(p.eval c) • (1 : Lp ℂ 2 finFiveUniformMeasure →L[ℂ] Lp ℂ 2 finFiveUniformMeasure) := by
      rw [mul_comm] at hq
      have haev := congrArg (Polynomial.aeval K) hq
      simpa only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, hp_ann, zero_sub, neg_smul, Q] using haev.symm
    have hsub_eq : algebraMap ℂ
        (Lp ℂ 2 finFiveUniformMeasure →L[ℂ] Lp ℂ 2 finFiveUniformMeasure) c - K =
          -(K - c • (1 : Lp ℂ 2 finFiveUniformMeasure →L[ℂ] Lp ℂ 2 finFiveUniformMeasure)) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_sub]
    let u : (Lp ℂ 2 finFiveUniformMeasure →L[ℂ] Lp ℂ 2 finFiveUniformMeasure)ˣ :=
      { val := algebraMap ℂ _ c - K
        inv := (p.eval c)⁻¹ • Q
        val_inv := by
          rw [hsub_eq, neg_mul, mul_smul_comm, hleft, smul_smul, mul_neg,
            inv_mul_cancel₀ hpeval, neg_smul, neg_neg, one_smul]
        inv_val := by
          rw [hsub_eq, mul_neg, smul_mul_assoc, hright, smul_smul, mul_neg,
            inv_mul_cancel₀ hpeval, neg_smul, neg_neg, one_smul] }
    rw [spectrum.mem_iff]
    exact fun hunit ↦ hunit ⟨u, rfl⟩
  exact ⟨continuous_of_discreteTopology, inferInstance, hunit, hu₁_ne, hu₂_ne, hu₁_eig, hu₂_eig,
    hprod_zero, hm1_spec, hζ_spec, hnot_mem⟩

end NonErgodicUnitaryCounterexample

/-! ### 4. Section 2 line 155 Markov non-lattice criterion (`λ = 0` omission) -/

section RankOneMarkovCounterexample

open Matrix

/-- Spectrum of the rank-one Markov transition matrix `koopmanRankOneMarkovMat`
(`[[1, 0], [1, 0]]`) equals `{(0 : ℂ), 1}`. -/
theorem spectrum_koopmanRankOneMarkovMat :
    spectrum ℂ (koopmanRankOneMarkovMat.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) =
      {(0 : ℂ), 1} := by
  ext c
  rw [markovMatrix_mem_spectrum_iff_eigenpair]
  constructor
  · rintro ⟨v, hv_ne, hAv⟩
    have hr0 : v 0 = c * v 0 := by
      simpa only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        koopmanRankOneMarkovMat_col0, koopmanRankOneMarkovMat_col1, NNReal.coe_one,
        NNReal.coe_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero,
        Pi.smul_apply, smul_eq_mul] using congr_fun hAv 0
    have hr1 : v 0 = c * v 1 := by
      simpa only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        koopmanRankOneMarkovMat_col0, koopmanRankOneMarkovMat_col1, NNReal.coe_one,
        NNReal.coe_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero,
        Pi.smul_apply, smul_eq_mul] using congr_fun hAv 1
    by_cases hv0 : v 0 = 0
    · have hc1 : c * v 1 = 0 := by rw [← hr1, hv0]
      have hv1 : v 1 ≠ 0 := fun h1 ↦ hv_ne <| by
        ext i; fin_cases i <;> assumption
      exact Or.inl ((mul_eq_zero.mp hc1).resolve_right hv1)
    · have hc1 : (c - 1) * v 0 = 0 := by linear_combination -hr0
      exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hv0))
  · intro hc
    rcases hc with rfl | rfl
    · refine ⟨![0, 1], fun h0 ↦ one_ne_zero (congr_fun h0 1), ?_⟩
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1, 1], fun h0 ↦ one_ne_zero (congr_fun h0 0), ?_⟩
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- **Counterexample to literal line 155 non-lattice criterion**: `koopmanRankOneMarkovMat`
has eigenvalue `(0 : ℂ)` satisfying `‖(0 : ℂ)‖ ≠ 1`, yet its spectrum `{0, 1}` (both as a matrix
and as the $L^2(\mu)$ stochastic Koopman operator for any full-support finite measure `μ` on
`Fin 2`) is closed under multiplication. -/
theorem counterexample_markov_line155_zero_eigenvalue (μ : Measure (Fin 2))
    [IsFiniteMeasure μ] (hsupp : ∀ i : Fin 2, μ {i} ≠ 0) :
    let K := markovKernelKoopmanL2CLM μ hsupp koopmanRankOneMarkovMat
    (0 : ℂ) ∈ spectrum ℂ K ∧ ‖(0 : ℂ)‖ ≠ 1 ∧
      ∀ ⦃x y : ℂ⦄, x ∈ spectrum ℂ K → y ∈ spectrum ℂ K → x * y ∈ spectrum ℂ K := by
  intro K
  have hspec : spectrum ℂ K = {(0 : ℂ), 1} := by
    rw [show spectrum ℂ K = spectrum ℂ _ from
      spectrum_markovKernelKoopmanL2CLM μ hsupp koopmanRankOneMarkovMat]
    exact spectrum_koopmanRankOneMarkovMat
  refine ⟨by rw [hspec]; simp, by norm_num, fun x y hx hy ↦ ?_⟩
  rw [hspec] at hx hy ⊢
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

end RankOneMarkovCounterexample

/-! ### 5. Section 3 Eq. `(3.8)` truncation inequality counterexample -/

section TruncationCounterexample

open AddCircle

/-- **Counterexample to Section 3 Eq. `(3.8)`**: on the ergodic unitary irrational circle rotation
`(AddCircle 1, haarAddCircle, (√2 + ·))` with spectral value `λ = 1`, for every `m ≥ 1` and
`k ≥ 1` there exists a real-valued `f : AddCircle 1 → ℝ` of $L^2$-norm `1` satisfying the uniform
residual bound `|f (√2 + x) - 1 * f x| < 1 / k ^ 6` everywhere on `AddCircle 1` (so `M_m = univ`
with `μ M_mᶜ = 0 ≤ 1 / (4 * m ^ 6)`), yet at some `x` the piecewise truncation `(3.2)` jumps by
`2 / k > 1 / k ^ 6 > |f (√2 + x) - 1 * f x|`. -/
theorem counterexample_section3_truncation_ineq (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ (f : AddCircle (1 : ℝ) → ℝ)
      (hf : MemLp (fun x ↦ (f x : ℂ)) 2 (@haarAddCircle 1 ⟨zero_lt_one⟩)),
      ‖hf.toLp (fun x ↦ (f x : ℂ))‖ = 1 ∧
        (∀ x : AddCircle (1 : ℝ),
          |f (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + x) - 1 * f x| < 1 / (k : ℝ) ^ 6) ∧
        ∃ x : AddCircle (1 : ℝ),
          |f (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + x) - 1 * f x| < 1 / (k : ℝ) ^ 6 ∧
            1 / (k : ℝ) ^ 6 <
              |truncObs m k (f (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + x)) -
                1 * truncObs m k (f x)| := by
  have hp : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ : Measure (AddCircle (1 : ℝ)) := @haarAddCircle 1 hp
  let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  let u : ℕ → AddCircle (1 : ℝ) := fun j ↦ (j : ℕ) • a
  obtain ⟨y, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq u
  have hdiff_lim :
      Tendsto (fun r ↦ u (φ (r + 1)) - u (φ r)) atTop (𝓝 (0 : AddCircle (1 : ℝ))) := by
    simpa only [Function.comp_def, sub_self] using
      (hφ_lim.comp (tendsto_add_atTop_nat 1)).sub hφ_lim
  have hf1_lim : Tendsto (fun r ↦ (@fourier 1 1 (u (φ (r + 1)) - u (φ r)) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, fourier_eval_zero] using
      ((@fourier 1 1).continuous.tendsto 0).comp hdiff_lim
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hε_pos : (0 : ℝ) < 1 / (2 * (k : ℝ) ^ 6) := by positivity
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp hf1_lim) (1 / (2 * (k : ℝ) ^ 6)) hε_pos
  have hr_self := hr r le_rfl
  rw [dist_eq_norm] at hr_self
  let n : ℤ := (φ (r + 1) : ℤ) - (φ r : ℤ)
  have hn_ge : 1 ≤ n := by
    have hlt : φ r < φ (r + 1) := hφ_mono (Nat.lt_succ_self r)
    omega
  have hn_ne : n ≠ 0 := by omega
  have hu_diff : u (φ (r + 1)) - u (φ r) = n • a := by
    dsimp only [u, n]
    rw [sub_zsmul, natCast_zsmul, natCast_zsmul, sub_eq_add_neg]
  have hf_small : ‖(@fourier 1 n a : ℂ) - 1‖ < 1 / (2 * (k : ℝ) ^ 6) := by
    have heq : (@fourier 1 1 (u (φ (r + 1)) - u (φ r)) : ℂ) = @fourier 1 n a := by
      rw [hu_diff, fourier_apply, one_zsmul, fourier_apply]
    rwa [heq] at hr_self
  let f : AddCircle (1 : ℝ) → ℝ := fun x ↦ Real.sqrt 2 * (@fourier 1 n x).re
  have hcont_f : Continuous f :=
    continuous_const.mul (Complex.continuous_re.comp (@fourier 1 n).continuous)
  have hf : MemLp (fun x ↦ (f x : ℂ)) 2 μ := by
    refine MemLp.of_bound (Complex.continuous_ofReal.comp hcont_f).aestronglyMeasurable
      (Real.sqrt 2) (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc Real.sqrt 2 * |(@fourier 1 n x : ℂ).re|
        ≤ Real.sqrt 2 * ‖(@fourier 1 n x : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := by rw [fourier_apply, Circle.norm_coe, mul_one]
  have hf_lp :
      hf.toLp (fun x ↦ (f x : ℂ)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (@fourierLp 1 hp 2 _ n + @fourierLp 1 hp 2 _ (-n)) := by
    refine Lp.ext_iff.mpr ?_
    refine hf.coeFn_toLp.trans ?_
    have hrhs :
        ⇑(((Real.sqrt 2 / 2 : ℝ) : ℂ) •
            (@fourierLp 1 hp 2 _ n + @fourierLp 1 hp 2 _ (-n))) =ᵐ[μ]
          fun x ↦ ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            ((@fourier 1 n x : ℂ) + (@fourier 1 (-n) x : ℂ)) := by
      refine (Lp.coeFn_smul _ _).trans ?_
      filter_upwards [(Lp.coeFn_add (@fourierLp 1 hp 2 _ n) (@fourierLp 1 hp 2 _ (-n))).trans
        ((coeFn_fourierLp 2 n).add (coeFn_fourierLp 2 (-n)))] with x hx
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hx ⊢
      rw [hx]
    refine EventuallyEq.trans (Eventually.of_forall fun x ↦ ?_) hrhs.symm
    dsimp only [f]
    rw [fourier_neg, Complex.add_conj]
    push_cast
    ring
  have hnorm_lp : ‖hf.toLp (fun x ↦ (f x : ℂ))‖ = 1 := by
    rw [hf_lp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsq : ‖@fourierLp 1 hp 2 _ n + @fourierLp 1 hp 2 _ (-n)‖ ^ 2 = 2 := by
      have hortho := @orthonormal_fourier 1 hp
      have hne_neg : n ≠ -n := by omega
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, inner_add_left, inner_add_right,
        inner_add_right, hortho.inner_eq_zero hne_neg, hortho.inner_eq_zero hne_neg.symm,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hortho.norm_eq_one n, hortho.norm_eq_one (-n)]
      norm_num
    have hsum_norm : ‖@fourierLp 1 hp 2 _ n + @fourierLp 1 hp 2 _ (-n)‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hsum_norm]
    have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hunif : ∀ x : AddCircle (1 : ℝ), |f (a + x) - 1 * f x| < 1 / (k : ℝ) ^ 6 := by
    intro x
    have hadd : (@fourier 1 n (a + x) : ℂ) = @fourier 1 n a * @fourier 1 n x := by
      rw [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul, ← fourier_apply, ← fourier_apply]
    have hdiff : f (a + x) - 1 * f x =
        Real.sqrt 2 * ((@fourier 1 n a - 1) * (@fourier 1 n x : ℂ)).re := by
      dsimp only [f]
      rw [one_mul, hadd]
      have hre : ((@fourier 1 n a - 1) * @fourier 1 n x).re =
          (@fourier 1 n a * @fourier 1 n x).re - (@fourier 1 n x).re := by
        rw [sub_mul, one_mul, Complex.sub_re]
      rw [hre]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hnx_norm : ‖(@fourier 1 n x : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    have hre_le : |((@fourier 1 n a - 1) * (@fourier 1 n x : ℂ)).re| ≤ ‖@fourier 1 n a - 1‖ := by
      calc |((@fourier 1 n a - 1) * (@fourier 1 n x : ℂ)).re|
          ≤ ‖(@fourier 1 n a - 1) * (@fourier 1 n x : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖@fourier 1 n a - 1‖ * ‖(@fourier 1 n x : ℂ)‖ := norm_mul _ _
        _ = ‖@fourier 1 n a - 1‖ := by rw [hnx_norm, mul_one]
    have hsqrt_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    calc Real.sqrt 2 * |((@fourier 1 n a - 1) * (@fourier 1 n x : ℂ)).re|
        ≤ Real.sqrt 2 * ‖@fourier 1 n a - 1‖ :=
          mul_le_mul_of_nonneg_left hre_le (Real.sqrt_nonneg 2)
      _ ≤ 2 * ‖@fourier 1 n a - 1‖ := mul_le_mul_of_nonneg_right hsqrt_lt.le (norm_nonneg _)
      _ < 2 * (1 / (2 * (k : ℝ) ^ 6)) := mul_lt_mul_of_pos_left hf_small (by norm_num)
      _ = 1 / (k : ℝ) ^ 6 := by ring
  have hsign : ∃ x : AddCircle (1 : ℝ), f x < 0 ∧ 0 ≤ f (a + x) := by
    let S : Set (AddCircle (1 : ℝ)) := {x | 0 ≤ f x}
    have hS_closed : IsClosed S := isClosed_le continuous_const hcont_f
    have hS_open : IsOpen {x : AddCircle (1 : ℝ) | 0 < f x} :=
      isOpen_lt continuous_const hcont_f
    have hSc_open : IsOpen Sᶜ := hS_closed.isOpen_compl
    have hf0 : 0 < f 0 := by
      dsimp only [f]
      rw [fourier_eval_zero, Complex.one_re, mul_one]
      exact Real.sqrt_pos.mpr (by norm_num)
    let x₀ : AddCircle (1 : ℝ) := 0 + ((1 / 2 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ))
    have hfx₀ : f x₀ < 0 := by
      dsimp only [f, x₀]
      rw [fourier_add_half_inv_index hn_ne zero_lt_one 0, fourier_eval_zero,
        Complex.neg_re, Complex.one_re, mul_neg, mul_one]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hμ_pos : 0 < μ S := by
      refine lt_of_lt_of_le (hS_open.measure_pos μ ⟨0, hf0⟩) (measure_mono fun x hx ↦ ?_)
      exact (show (0 : ℝ) < f x from hx).le
    have hμc_pos : 0 < μ Sᶜ := hSc_open.measure_pos μ ⟨x₀, not_le.mpr hfx₀⟩
    by_contra hno
    push Not at hno
    have hsub : Sᶜ ⊆ (a + ·) ⁻¹' Sᶜ := fun x hx ↦ by
      have hx' : f x < 0 := not_le.mp hx
      change ¬ (0 ≤ f (a + x))
      exact not_le.mpr (hno x hx')
    have hmp : MeasurePreserving (a + ·) μ μ := measurePreserving_add_left μ a
    have ha_ord : addOrderOf a = 0 := by
      rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
      intro q hq
      rw [div_one] at hq
      exact irrational_sqrt_two ⟨q, hq⟩
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = μ := by
      simpa using (@volume_eq_smul_haarAddCircle 1 hp)
    have hErg : Ergodic (a + ·) μ := hvol ▸ ergodic_add_left.mpr ha_ord
    have hae : (a + ·) ⁻¹' Sᶜ =ᵐ[μ] Sᶜ := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · rw [measure_sdiff hsub hSc_open.measurableSet.nullMeasurableSet (measure_ne_top μ Sᶜ),
          hmp.measure_preimage hSc_open.measurableSet.nullMeasurableSet, tsub_self]
      · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    rcases hErg.toPreErgodic.measure_self_or_compl_eq_zero hSc_open.measurableSet.nullMeasurableSet
        hae with h0 | hc0
    · exact hμc_pos.ne' h0
    · rw [compl_compl] at hc0
      exact hμ_pos.ne' hc0
  obtain ⟨x, hx_neg, hx_nonneg⟩ := hsign
  have hk_le_pow : (k : ℝ) ≤ (k : ℝ) ^ 6 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h5 : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ hk1
    calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) * (k : ℝ) ^ 5 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg k)
      _ = (k : ℝ) ^ 6 := by ring
  have h1k_le : 1 / (k : ℝ) ^ 6 ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le hk_pos hk_le_pow
  have hdiff_lt : |f (a + x) - 1 * f x| < 1 / (k : ℝ) := (hunif x).trans_le h1k_le
  rw [one_mul, abs_lt] at hdiff_lt
  have h_ax_lt : f (a + x) < 1 / (k : ℝ) := by linarith [hdiff_lt.2]
  have h_x_ge : -(1 / (k : ℝ)) ≤ f x := by linarith [hdiff_lt.1]
  have htrunc_ax : truncObs m k (f (a + x)) = 1 / (k : ℝ) :=
    truncObs_of_nonneg_of_lt hm hk hx_nonneg h_ax_lt
  have htrunc_x : truncObs m k (f x) = -(1 / (k : ℝ)) :=
    truncObs_of_neg_of_ge hm hk h_x_ge hx_neg
  refine ⟨f, hf, hnorm_lp, hunif, x, hunif x, ?_⟩
  rw [htrunc_ax, htrunc_x, one_mul, sub_neg_eq_add,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (k : ℝ) + 1 / (k : ℝ))]
  have hk5 : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hk)
  have hlt_num : (1 : ℝ) < 2 * (k : ℝ) ^ 5 := by linarith
  calc 1 / (k : ℝ) ^ 6 = 1 / ((k : ℝ) * (k : ℝ) ^ 5) := by ring
    _ < 2 * (k : ℝ) ^ 5 / ((k : ℝ) * (k : ℝ) ^ 5) :=
        div_lt_div_of_pos_right hlt_num (by positivity)
    _ = 1 / (k : ℝ) + 1 / (k : ℝ) := by field_simp; ring

end TruncationCounterexample

end Papers.arxiv_2507_23498
