module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter W. Glynn, Zeyu Zheng, "Approximation
   of Markov chain expectations and the key role of stationary distribution convergence",
   arXiv:2505.03168, https://arxiv.org/abs/2505.03168, DOI:
   https://doi.org/10.1017/jpr.2026.10093. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.MarkovProcess.CountableJump.RateConvergence
public import PaperLib.Probability.MarkovProcess.CountableJump.Witnesses
public import Papers.arxiv_2505_03168.CountableInterchange

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.MarkovChain.Visits
import TauCeti.Probability.ProductMeasure

/-!
# Extension to Countable-State Markov Jump Processes

This module formalizes Section 5 of Peter W. Glynn and Zeyu Zheng, *Approximation of Markov Chain
Expectations and the Key Role of Stationary Distribution Convergence* (`arXiv:2505.03168`,
`main_in_template.tex`, lines 643–751) under standard Lean axioms:

1. **Embedded jump convergence, integer-time skeleton, and continuous-time strong interchange**:
   `tendsto_jumpHoldingRate`, `tendsto_embeddedJumpMatrix`, `tendsto_embeddedJump_cylinder`,
   `tendsto_holdingTime_joint_tail`, `tendsto_iSup_tvDist_jumpTransitionKernel_nat`,
   `tendsto_iSup_tvDist_jumpTransitionKernel_of_interchange`, and
   `tendsto_iSup_tsum_abs_jumpTransitionKernel_of_interchange`.
2. **Continuous-time exit and re-entry times, embedded reduction, regenerative cycle ratio, and
   source discrepancy**:
   `ctmcExitTime`, `ctmcFirstTransitionExpectation`, `ctmcReentryTime`, `stepDiscount`,
   `stepReward`, `stepDiscount_le_one`, `stepReward_le_zero_of_le`, `stepReward_of_pos`,
   `isRecurrent_embeddedJumpKernel_of_invariant`, `ctmcFirstTransitionExpectation_eq_embedded`,
   `withDensity_jumpHoldingRate_eq_smul_excursionMeasure`, `lintegral_ctmcReentryTime_eq`,
   `ctmcCycleRatio_eq`, `ctmcCycleRatio_real_eq`, `lintegral_indicator_ctmcReentryTime_eq`, and
   `twoStateFlipQ_erratum_unnormalized_cycle`.

Convergence of continuous-time first transition expectations (Proposition 5) and the `ℕ` jump
truncation benchmark (`truncNatResetStepQ`) are formalized in
`Papers.arxiv_2505_03168.JumpFirstTransition`.

## Source correspondence

* `main_in_template.tex` (`arXiv:2505.03168`), Section 5:
  - Eqs. `(5.1)`–`(5.4)` & Proposition 4 (lines 645–722): `tendsto_jumpHoldingRate`,
    `tendsto_embeddedJumpMatrix`, `tendsto_embeddedJump_cylinder`,
    `tendsto_holdingTime_joint_tail`, `tendsto_iSup_tvDist_jumpTransitionKernel_nat`,
    `tendsto_iSup_tvDist_jumpTransitionKernel_of_interchange`,
    `tendsto_iSup_tsum_abs_jumpTransitionKernel_of_interchange`.
  - Cycle ratio Eq. (lines 724–733, line 730) & embedded reduction for Proposition 5 (lines
    735–750): `ctmcExitTime`, `ctmcFirstTransitionExpectation`, `ctmcReentryTime`, `stepDiscount`,
    `stepReward`, `isRecurrent_embeddedJumpKernel_of_invariant`,
    `ctmcFirstTransitionExpectation_eq_embedded`,
    `withDensity_jumpHoldingRate_eq_smul_excursionMeasure`, `lintegral_ctmcReentryTime_eq`,
    `ctmcCycleRatio_eq`, `ctmcCycleRatio_real_eq`, `lintegral_indicator_ctmcReentryTime_eq`.

## Formalization notes

* Line 726 (`main_in_template.tex`) writes `π_n(y) = E_{n,x} ∫_0^{τ(x)} I(X(t) = y) dt` without
  dividing by `E_{n,x}[τ(x)] = (π_n(x) λ_n(x))⁻¹` (whereas line 730 divides by `E_{n,x}[τ(x)]`).
  On `S = Bool`, `Q = twoStateFlipQ 1`, `x = y = true`, `twoStateFlipUniform {true} = 1 / 2` while
  the unnormalized cycle integral is `1` and `E[τ(true)] = 2`
  (`twoStateFlipQ_erratum_unnormalized_cycle`), matching `lintegral_indicator_ctmcReentryTime_eq`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_03168

/-! ### 1. Embedded Jump Convergence, Skeleton Interchange, and Continuous-Time Interchange -/

section EmbeddedAndInterchange

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Entrywise convergence of rate matrices implies pointwise convergence of holding rates. -/
theorem tendsto_jumpHoldingRate {Q : ℕ → S → S → ℝ} {Q_inf : S → S → ℝ}
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y))) (x : S) :
    Tendsto (fun n ↦ jumpHoldingRate (Q n) x) atTop (𝓝 (jumpHoldingRate Q_inf x)) := by
  simp_rw [jumpHoldingRate_def]; exact (hconv x x).neg

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Entrywise convergence of rate matrices implies entrywise convergence of `embeddedJumpMatrix` at
every state `x` with `0 < jumpHoldingRate Q_inf x`. -/
theorem tendsto_embeddedJumpMatrix {Q : ℕ → S → S → ℝ} {Q_inf : S → S → ℝ}
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y))) {x : S}
    (hx : 0 < jumpHoldingRate Q_inf x) (y : S) :
    Tendsto (fun n ↦ embeddedJumpMatrix (Q n) x y) atTop (𝓝 (embeddedJumpMatrix Q_inf x y)) := by
  classical
  have hrate := tendsto_jumpHoldingRate hconv x
  rw [embeddedJumpMatrix_eq_raw_of_pos Q_inf hx y, rawEmbeddedJumpMatrix_def]
  have hev : (fun n ↦ if y = x then 0 else Q n x y / jumpHoldingRate (Q n) x) =ᶠ[atTop]
      fun n ↦ embeddedJumpMatrix (Q n) x y :=
    (hrate.eventually (lt_mem_nhds hx)).mono fun n hn ↦ by
      dsimp only; rw [embeddedJumpMatrix_eq_raw_of_pos (Q n) hn y, rawEmbeddedJumpMatrix_def]
  refine Tendsto.congr' hev ?_
  by_cases hyx : y = x
  · simp [hyx]
  · simp only [hyx, ↓reduceIte]; exact (hconv x y).div hrate hx.ne'

/-- On `[Nontrivial S]`, irreducibility of `embeddedJumpKernel Q` forces `0 < jumpHoldingRate Q x`
at every state `x : S`. -/
theorem jumpHoldingRate_pos_of_isIrreducible [Nontrivial S] (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q)]
    (x : S) : 0 < jumpHoldingRate Q x := by
  classical
  refine lt_of_le_of_ne (jumpHoldingRate_nonneg Q x) fun hzero ↦ ?_
  have hdirac : embeddedJumpKernel Q x = Measure.dirac x := Measure.ext_iff_singleton.mpr fun z ↦ by
    rw [embeddedJumpKernel_apply_singleton, embeddedJumpMatrix_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hzero.symm h,
      Measure.dirac_apply' _ (measurableSet_singleton z)]
    by_cases hzx : z = x <;> simp [hzx]
  have hpow : ∀ k : ℕ, ((embeddedJumpKernel Q) ^ k) x = Measure.dirac x := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    | succ k ih =>
      rw [pow_succ, show (embeddedJumpKernel Q ^ k * embeddedJumpKernel Q) =
        (embeddedJumpKernel Q ^ k) ∘ₖ embeddedJumpKernel Q from rfl,
        Kernel.comp_apply, hdirac, Measure.dirac_bind (Kernel.measurable _), ih]
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨k, hk⟩ := (Kernel.reaches_def x y).mp
    (Kernel.isIrreducible_count_iff_forall_reaches.mp ‹_› x y)
  rw [hpow k, Measure.dirac_apply' _ (measurableSet_singleton y),
    Set.indicator_of_notMem (by simpa [eq_comm] using hyx)] at hk
  exact lt_irrefl 0 hk

private lemma embeddedJump_cylinder_apply (Q' : S → S → ℝ) [IsConservativeRateMatrix Q']
    (x : S) (m : ℕ) (y : Fin (m + 1) → S) [Decidable (x = y 0)] :
    markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q')
      {ξ : ℕ → S | ∀ i : Fin (m + 1), ξ i.1 = y i} =
      (if x = y 0 then 1 else 0) *
        ∏ i : Fin m, ENNReal.ofReal (embeddedJumpMatrix Q' (y i.castSucc) (y i.succ)) := by
  have hpre : Measurable (fun (ξ : ℕ → S) (i : Fin (m + 1)) ↦ ξ i.1) := by fun_prop
  have hset : {ξ : ℕ → S | ∀ i : Fin (m + 1), ξ i.1 = y i} =
      (fun (ξ : ℕ → S) (i : Fin (m + 1)) ↦ ξ i.1) ⁻¹' {y} := by ext ξ; simp [funext_iff]
  rw [hset, ← Measure.map_apply hpre (measurableSet_singleton y),
    markovChainLaw_map_prefix_apply_singleton]
  simp_rw [embeddedJumpKernel_apply_singleton]
  congr 1; rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; split_ifs with h <;> simp [h]

/-- Finite-horizon cylinder convergence of the embedded jump Markov chain under entrywise rate
convergence on `[Nontrivial S]` with irreducible limit. -/
theorem tendsto_embeddedJump_cylinder [Nontrivial S] (Q : ℕ → S → S → ℝ)
    [∀ n, IsConservativeRateMatrix (Q n)] (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf]
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y)))
    (x : S) (m : ℕ) (y : Fin (m + 1) → S) :
    Tendsto (fun n ↦ (markovChainLaw (Measure.dirac x) (embeddedJumpKernel (Q n))).real
        {ξ : ℕ → S | ∀ i : Fin (m + 1), ξ i.1 = y i})
      atTop (𝓝 ((markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q_inf)).real
        {ξ : ℕ → S | ∀ i : Fin (m + 1), ξ i.1 = y i})) := by
  classical
  have hreal : ∀ (Q' : S → S → ℝ) [IsConservativeRateMatrix Q'],
      (markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q')).real
        {ξ : ℕ → S | ∀ i : Fin (m + 1), ξ i.1 = y i} =
        (if x = y 0 then 1 else 0) * ∏ i : Fin m, embeddedJumpMatrix Q' (y i.castSucc) (y i.succ) :=
    fun Q' _ ↦ by
      rw [Measure.real, embeddedJump_cylinder_apply Q' x m y,
        ENNReal.toReal_mul, ENNReal.toReal_prod]
      congr 1
      · split_ifs <;> simp
      · exact Finset.prod_congr rfl fun i _ ↦
          ENNReal.toReal_ofReal ((isStochasticMatrix_embeddedJumpMatrix Q').nonneg _ _)
  simp_rw [hreal]
  exact (tendsto_finsetProd Finset.univ fun i _ ↦ tendsto_embeddedJumpMatrix hconv
    (jumpHoldingRate_pos_of_isIrreducible Q_inf (y i.castSucc)) (y i.succ)).const_mul _

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Conditional joint survival convergence of holding times along `y : Fin (m + 1) → S`. -/
theorem tendsto_holdingTime_joint_tail {Q : ℕ → S → S → ℝ} {Q_inf : S → S → ℝ}
    (hconv : ∀ x z : S, Tendsto (fun n ↦ Q n x z) atTop (𝓝 (Q_inf x z)))
    {m : ℕ} (y : Fin (m + 1) → S) (hy : ∀ j : Fin (m + 1), 0 < jumpHoldingRate Q_inf (y j))
    (t : Fin (m + 1) → ℝ) (ht : ∀ j : Fin (m + 1), 0 ≤ t j) :
    Tendsto (fun n ↦ (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).real
        {η : ℕ → ℝ | ∀ j : Fin (m + 1), t j < η j.1 / jumpHoldingRate (Q n) (y j)})
      atTop (𝓝 ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).real
        {η : ℕ → ℝ | ∀ j : Fin (m + 1), t j < η j.1 / jumpHoldingRate Q_inf (y j)})) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have := isProbabilityMeasure_infinitePi_expOne
  have htail : ∀ (Q' : S → S → ℝ), (∀ j : Fin (m + 1), 0 < jumpHoldingRate Q' (y j)) →
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).real
        {η : ℕ → ℝ | ∀ j : Fin (m + 1), t j < η j.1 / jumpHoldingRate Q' (y j)} =
        ∏ j : Fin (m + 1), Real.exp (-(t j * jumpHoldingRate Q' (y j))) := fun Q' hpos ↦ by
    let U (i : ℕ) : Set ℝ :=
      if hi : i < m + 1 then Set.Ioi (t ⟨i, hi⟩ * jumpHoldingRate Q' (y ⟨i, hi⟩)) else Set.univ
    have hset : {η : ℕ → ℝ | ∀ j : Fin (m + 1), t j < η j.1 / jumpHoldingRate Q' (y j)} =
        Set.pi (Finset.range (m + 1) : Set ℕ) U := by
      ext η; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, U]
      exact ⟨fun h i hi ↦ by simp only [hi, ↓reduceDIte, Set.mem_Ioi]; exact
        (lt_div_iff₀ (hpos ⟨i, hi⟩)).mp (h ⟨i, hi⟩), fun h j ↦ by
        have hj := h j.1 j.2; simp only [j.2, ↓reduceDIte, Set.mem_Ioi] at hj
        exact (lt_div_iff₀ (hpos j)).mpr hj⟩
    rw [Measure.real, hset, Measure.infinitePi_pi _ fun i _ ↦ by
      dsimp only [U]; split_ifs <;> [exact measurableSet_Ioi; exact MeasurableSet.univ],
      Finset.prod_range, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnn : 0 ≤ t j * jumpHoldingRate Q' (y j) := mul_nonneg (ht j) (hpos j).le
    simp only [U, j.2, ↓reduceDIte, measure_Ioi_expMeasure zero_lt_one, one_mul, hnn, ↓reduceIte,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [htail Q_inf hy]
  have hev_pos : ∀ᶠ n in atTop, ∀ j : Fin (m + 1), 0 < jumpHoldingRate (Q n) (y j) :=
    eventually_all.mpr fun j ↦ (tendsto_jumpHoldingRate hconv (y j)).eventually (lt_mem_nhds (hy j))
  exact Tendsto.congr' (hev_pos.mono fun n hn ↦ (htail (Q n) hn).symm)
    (tendsto_finsetProd Finset.univ fun j _ ↦ Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_jumpHoldingRate hconv (y j)).const_mul (t j)).neg))

section StrongInterchange

variable (Q : ℕ → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Q n)]
  (hnonexp : ∀ n, IsNonExplosive (Q n))
  (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf] (hnonexp_inf : IsNonExplosive Q_inf)
  [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
  {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)]
  (hπ : ∀ n t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant (π n))
  {π_inf : Measure S} [IsProbabilityMeasure π_inf]
  (hπ_inf : ∀ t, 0 ≤ t → (jumpTransitionKernel Q_inf t).Invariant π_inf)
  (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y)))
  (hπ_conv : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))

include hnonexp hnonexp_inf hπ hπ_inf hconv hπ_conv in
/-- Discrete integer-time skeleton strong interchange for Markov jump processes. -/
theorem tendsto_iSup_tvDist_jumpTransitionKernel_nat (x : S) :
    Tendsto (fun n ↦ ⨆ m : ℕ,
        tvDist (jumpTransitionKernel (Q n) (m : ℝ) x) (jumpTransitionKernel Q_inf (m : ℝ) x))
      atTop (𝓝 0) := by
  have hpow : ∀ (Q' : S → S → ℝ) [IsConservativeRateMatrix Q'], IsNonExplosive Q' →
      ∀ m : ℕ, jumpTransitionKernel Q' (m : ℝ) = (jumpTransitionKernel Q' 1) ^ m :=
    fun Q' _ hne m ↦ by
      simpa using (isMarkovSemigroup_jumpTransitionKernel Q' hne).mul_nat_eq_pow zero_le_one m
  have h2 : ∀ z y : S, Tendsto (fun m : ℕ ↦ (((jumpTransitionKernel Q_inf 1) ^ m) z).real {y})
      atTop (𝓝 (π_inf.real {y})) := fun z y ↦ by
    simp_rw [← hpow Q_inf hnonexp_inf]; rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_measureReal_sub_le_tvDist (measurableSet_singleton y))
      ((tendsto_tvDist_jumpTransitionKernel_atTop_of_invariant Q_inf hnonexp_inf hπ_inf z).comp
        tendsto_natCast_atTop_atTop)
  simpa only [tvDist_eq_tsum_abs_singleton, hpow (Q _) (hnonexp _), hpow Q_inf hnonexp_inf] using
    tendsto_iSup_tsum_abs_pow_sub_of_pointwise (fun n ↦ jumpTransitionKernel (Q n) 1)
      (jumpTransitionKernel Q_inf 1) (fun n ↦ hπ n 1 zero_le_one) (hπ_inf 1 zero_le_one)
      (fun z y ↦ tendsto_jumpTransitionKernel_real_of_tendsto_rate Q Q_inf hnonexp_inf hconv
        zero_le_one z y) h2 hπ_conv x

include hnonexp hnonexp_inf hπ hπ_inf hconv hπ_conv in
/-- Singleton `ℓ¹` form of discrete integer-time skeleton strong interchange. -/
theorem tendsto_iSup_tsum_abs_jumpTransitionKernel_nat (x : S) :
    Tendsto (fun n ↦ ⨆ m : ℕ, ∑' y : S,
        |(jumpTransitionKernel (Q n) (m : ℝ) x).real {y} -
          (jumpTransitionKernel Q_inf (m : ℝ) x).real {y}|)
      atTop (𝓝 0) := by
  simpa only [← tvDist_eq_tsum_abs_singleton] using
    tendsto_iSup_tvDist_jumpTransitionKernel_nat Q hnonexp Q_inf hnonexp_inf hπ hπ_inf hconv
      hπ_conv x

include hnonexp hnonexp_inf hπ hπ_inf hconv hπ_conv in
/-- Continuous-time total-variation strong interchange for conservative non-explosive Markov jump
processes. -/
theorem tendsto_iSup_tvDist_jumpTransitionKernel_of_interchange (x : S) :
    Tendsto (fun n ↦ ⨆ t : {t : ℝ // 0 ≤ t},
        tvDist (jumpTransitionKernel (Q n) t.1 x) (jumpTransitionKernel Q_inf t.1 x))
      atTop (𝓝 0) := by
  let t0 : {t : ℝ // 0 ≤ t} := ⟨0, le_rfl⟩
  have hbdd : ∀ n : ℕ, BddAbove (range fun t : {t : ℝ // 0 ≤ t} ↦
      tvDist (jumpTransitionKernel (Q n) t.1 x) (jumpTransitionKernel Q_inf t.1 x)) := fun _ ↦
    ⟨2, by rintro _ ⟨_, rfl⟩; exact tvDist_le_two_of_isProbabilityMeasure _ _⟩
  have hbdd_nat : ∀ n : ℕ, BddAbove (range fun m : ℕ ↦
      tvDist (jumpTransitionKernel (Q n) (m : ℝ) x) (jumpTransitionKernel Q_inf (m : ℝ) x)) :=
    fun _ ↦ ⟨2, by rintro _ ⟨_, rfl⟩; exact tvDist_le_two_of_isProbabilityMeasure _ _⟩
  have hπ_tv : Tendsto (fun n ↦ tvDist (π n) π_inf) atTop (𝓝 0) := by
    simp_rw [tvDist_eq_tsum_abs_singleton]
    exact tendsto_tsum_abs_measureReal_singleton_sub_of_pointwise π π_inf hπ_conv
  have hskel := tendsto_iSup_tvDist_jumpTransitionKernel_nat Q hnonexp Q_inf hnonexp_inf
    hπ hπ_inf hconv hπ_conv x
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
    ((tendsto_tvDist_jumpTransitionKernel_atTop_of_invariant Q_inf hnonexp_inf hπ_inf x).comp
      tendsto_natCast_atTop_atTop) (ε / 6) (by linarith))
  have hM_lt : tvDist (jumpTransitionKernel Q_inf (M : ℝ) x) π_inf < ε / 6 := by
    simpa [Real.dist_eq, abs_of_nonneg tvDist_nonneg] using hM M le_rfl
  have hbdd_Icc : ∀ n : ℕ, BddAbove (range fun s : ℝ ↦ ⨆ (_ : s ∈ Set.Icc (0 : ℝ) (M : ℝ)),
      tvDist (jumpTransitionKernel (Q n) s x) (jumpTransitionKernel Q_inf s x)) := fun _ ↦ ⟨2, by
    rintro _ ⟨s, rfl⟩; dsimp only; by_cases hs : s ∈ Set.Icc (0 : ℝ) (M : ℝ)
    · rw [ciSup_pos hs]; exact tvDist_le_two_of_isProbabilityMeasure _ _
    · rw [ciSup_neg hs]; norm_num⟩
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_biSup_tvDist_jumpTransitionKernel_of_tendsto_rate
      Q Q_inf hnonexp_inf hconv (Nat.cast_nonneg M) x) (ε / 6) (by linarith),
    Metric.tendsto_nhds.mp hskel (ε / 6) (by linarith),
    Metric.tendsto_nhds.mp hπ_tv (ε / 6) (by linarith)] with n hn_comp hn_skel hn_π
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le (hbdd_Icc n) 0
    (by rw [ciSup_pos ⟨le_rfl, Nat.cast_nonneg M⟩]; exact tvDist_nonneg))] at hn_comp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le (hbdd_nat n) 0 tvDist_nonneg)]
    at hn_skel
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hn_π
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le (hbdd n) t0 tvDist_nonneg)]
  refine lt_of_le_of_lt (ciSup_le fun t ↦ ?_) (by linarith : 5 * (ε / 6) < ε)
  rcases le_total t.1 (M : ℝ) with htM | hMt
  · exact (le_ciSup_of_le (hbdd_Icc n) t.1 (by rw [ciSup_pos ⟨t.2, htM⟩])).trans hn_comp.le |>.trans
      (by linarith)
  · have ht2 := tvDist_triangle (π n) π_inf (jumpTransitionKernel Q_inf t.1 x)
    have ht4 := tvDist_triangle (jumpTransitionKernel Q_inf (M : ℝ) x) π_inf (π n)
    rw [tvDist_comm π_inf (jumpTransitionKernel Q_inf t.1 x)] at ht2
    rw [tvDist_comm π_inf (π n)] at ht4
    linarith [le_ciSup (hbdd_nat n) M,
      tvDist_jumpTransitionKernel_le_of_le (Q n) (hnonexp n) (hπ n) (Nat.cast_nonneg M) hMt x,
      tvDist_jumpTransitionKernel_le_of_le Q_inf hnonexp_inf hπ_inf (Nat.cast_nonneg M) hMt x,
      tvDist_triangle (jumpTransitionKernel (Q n) t.1 x) (π n) (jumpTransitionKernel Q_inf t.1 x),
      tvDist_triangle (jumpTransitionKernel (Q n) (M : ℝ) x) (jumpTransitionKernel Q_inf (M : ℝ) x)
        (π n)]

include hnonexp hnonexp_inf hπ hπ_inf hconv hπ_conv in
/-- Singleton `ℓ¹` form of continuous-time strong interchange for Markov jump processes. -/
theorem tendsto_iSup_tsum_abs_jumpTransitionKernel_of_interchange (x : S) :
    Tendsto (fun n ↦ ⨆ t : {t : ℝ // 0 ≤ t}, ∑' y : S,
        |(jumpTransitionKernel (Q n) t.1 x).real {y} -
          (jumpTransitionKernel Q_inf t.1 x).real {y}|)
      atTop (𝓝 0) := by
  simpa only [← tvDist_eq_tsum_abs_singleton] using
    tendsto_iSup_tvDist_jumpTransitionKernel_of_interchange Q hnonexp Q_inf hnonexp_inf hπ hπ_inf
      hconv hπ_conv x

end StrongInterchange

end EmbeddedAndInterchange

/-! ### 2. Continuous-Time Exit & Re-entry Times, Regenerative Cycle Ratio, and Discrepancy -/

section ExitAndReentry

variable {S : Type*}

/-- Continuous-time first exit time from `C` on `JumpSampleSpace S`. -/
def ctmcExitTime (Q : S → S → ℝ) (C : Set S) (x : S) (ω : JumpSampleSpace S) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ jumpProcessState Q x ω t ∈ Cᶜ})

theorem ctmcExitTime_def (Q : S → S → ℝ) (C : Set S) (x : S) (ω : JumpSampleSpace S) :
    ctmcExitTime Q C x ω =
      sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ jumpProcessState Q x ω t ∈ Cᶜ}) := by rfl

/-- Continuous-time first re-entry time to `x : S` on `JumpSampleSpace S`. -/
def ctmcReentryTime (Q : S → S → ℝ) (x : S) (ω : JumpSampleSpace S) : ℝ≥0∞ :=
  match hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) {x} 1 ω.1 with
  | ⊤ => ⊤ | (m : ℕ) => jumpSampleEpoch Q ω m

theorem ctmcReentryTime_def (Q : S → S → ℝ) (x : S) (ω : JumpSampleSpace S) :
    ctmcReentryTime Q x ω =
      match hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) {x} 1 ω.1 with
      | ⊤ => ⊤ | (m : ℕ) => jumpSampleEpoch Q ω m := by rfl

private def epochAt (Q : S → S → ℝ) (τ : (ℕ → S) → WithTop ℕ) (ω : JumpSampleSpace S) : ℝ≥0∞ :=
  match τ ω.1 with | ⊤ => ⊤ | (m : ℕ) => jumpSampleEpoch Q ω m

private lemma jumpHoldingTime_pos_of_clock_pos (Q : S → S → ℝ) {ω : JumpSampleSpace S}
    (hpos : ∀ k : ℕ, 0 < ω.2 k) (i : ℕ) : 0 < jumpHoldingTime Q ω i := by
  rw [jumpHoldingTime_def]; split_ifs with hq
  · exact ENNReal.zero_lt_top
  · exact ENNReal.ofReal_pos.mpr (div_pos (hpos i) (not_le.mp hq))

private lemma exists_mem_epoch_Ico_of_lt (Q : S → S → ℝ) (ω : JumpSampleSpace S) :
    ∀ {m : ℕ} {t : ℝ}, 0 ≤ t → ENNReal.ofReal t < jumpSampleEpoch Q ω m →
      ∃ k < m, jumpSampleEpoch Q ω k ≤ ENNReal.ofReal t ∧
        ENNReal.ofReal t < jumpSampleEpoch Q ω (k + 1)
  | 0, _, _, hlt => by simp at hlt
  | m + 1, t, ht, hlt => by
    rcases lt_or_ge (ENNReal.ofReal t) (jumpSampleEpoch Q ω m) with hlt_m | hge_m
    · obtain ⟨k, hkm, hle, hlt'⟩ := exists_mem_epoch_Ico_of_lt Q ω ht hlt_m
      exact ⟨k, Nat.lt_succ_of_lt hkm, hle, hlt'⟩
    · exact ⟨m, Nat.lt_succ_self m, hge_m, hlt⟩

private lemma exists_mem_epoch_Ico_of_nonExplosive (Q : S → S → ℝ) {ω : JumpSampleSpace S}
    (hζ : jumpExplosionTime Q ω = ⊤) {t : ℝ} (ht : 0 ≤ t) :
    ∃ k : ℕ, jumpSampleEpoch Q ω k ≤ ENNReal.ofReal t ∧
      ENNReal.ofReal t < jumpSampleEpoch Q ω (k + 1) := by
  obtain ⟨m, hm⟩ := lt_iSup_iff.mp
    (show ENNReal.ofReal t < ⨆ m : ℕ, jumpSampleEpoch Q ω m by
      rw [← jumpExplosionTime_eq_iSup_jumpSampleEpoch, hζ]; exact ENNReal.ofReal_lt_top)
  obtain ⟨k, _, hle, hlt⟩ := exists_mem_epoch_Ico_of_lt Q ω ht hm
  exact ⟨k, hle, hlt⟩

private lemma epochAt_hittingAfter_eq_sInf (Q : S → S → ℝ) (B : Set S) (k₀ : ℕ) (x : S)
    {ω : JumpSampleSpace S} (hζ : jumpExplosionTime Q ω = ⊤) (hpos : ∀ k : ℕ, 0 < ω.2 k) :
    epochAt Q (hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) B k₀) ω =
      sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ jumpSampleEpoch Q ω k₀ ≤ ENNReal.ofReal t ∧
        jumpProcessState Q x ω t ∈ B}) := by
  dsimp only [epochAt]
  cases hτ : hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) B k₀ ω.1 using WithTop.recTopCoe with
  | top =>
    suffices h : {t : ℝ | 0 ≤ t ∧ jumpSampleEpoch Q ω k₀ ≤ ENNReal.ofReal t ∧
        jumpProcessState Q x ω t ∈ B} = ∅ by rw [h]; simp
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht hge; obtain ⟨k, hle, hlt⟩ := exists_mem_epoch_Ico_of_nonExplosive Q hζ ht
    have hk₀ : k₀ ≤ k := not_lt.mp fun hlt₀ ↦ not_le_of_gt
      (lt_of_lt_of_le hlt (jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt hlt₀))) hge
    rw [jumpProcessState_eq_of_mem_Ico Q x ω ht hle hlt]
    exact notMem_of_lt_hittingAfter (u := fun k (ξ : ℕ → S) ↦ ξ k)
      (by rw [hτ]; exact WithTop.coe_lt_top k) hk₀
  | coe m =>
    have hm₀ : k₀ ≤ m := WithTop.coe_le_coe.mp (hτ ▸ le_hittingAfter ω.1)
    refine le_antisymm (le_sInf ?_) ?_
    · rintro _ ⟨t, ⟨ht, hge, hmem⟩, rfl⟩; by_contra hnot
      obtain ⟨k, hkm, hle, hlt⟩ := exists_mem_epoch_Ico_of_lt Q ω ht (not_le.mp hnot)
      have hk₀ : k₀ ≤ k := not_lt.mp fun hlt₀ ↦ not_le_of_gt
        (lt_of_lt_of_le hlt (jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt hlt₀))) hge
      rw [jumpProcessState_eq_of_mem_Ico Q x ω ht hle hlt] at hmem
      exact notMem_of_lt_hittingAfter (u := fun k (ξ : ℕ → S) ↦ ξ k)
        (by rw [hτ]; exact WithTop.coe_lt_coe.mpr hkm) hk₀ hmem
    · change sInf _ ≤ jumpSampleEpoch Q ω m
      rcases eq_or_ne (jumpSampleEpoch Q ω m) ⊤ with htop | hfin
      · rw [htop]; exact le_top
      · refine sInf_le ⟨(jumpSampleEpoch Q ω m).toReal, ⟨ENNReal.toReal_nonneg,
          by rw [ENNReal.ofReal_toReal hfin]; exact jumpSampleEpoch_mono Q ω hm₀, ?_⟩,
          ENNReal.ofReal_toReal hfin⟩
        have hlt_s : jumpSampleEpoch Q ω m < jumpSampleEpoch Q ω (m + 1) := by
          rw [jumpSampleEpoch_succ]
          exact ENNReal.lt_add_right hfin (jumpHoldingTime_pos_of_clock_pos Q hpos m).ne'
        rw [jumpProcessState_eq_of_mem_Ico Q x ω ENNReal.toReal_nonneg
          (by rw [ENNReal.ofReal_toReal hfin]) (by rwa [ENNReal.ofReal_toReal hfin])]
        have hmem := hittingAfter_mem_set_of_ne_top (by rw [hτ]; exact WithTop.coe_ne_top)
        have huntop : (hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) B k₀ ω.1).untopA = m := by
          rw [hτ]; rfl
        rwa [huntop] at hmem

/-- On non-explosive paths with positive clocks, `ctmcExitTime` coincides with `jumpSampleEpoch`
at the discrete hitting time of `Cᶜ`. -/
theorem ctmcExitTime_eq_of_nonExplosive (Q : S → S → ℝ) (C : Set S) (x : S)
    {ω : JumpSampleSpace S} (hζ : jumpExplosionTime Q ω = ⊤) (hpos : ∀ k : ℕ, 0 < ω.2 k) :
    ctmcExitTime Q C x ω =
      match hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) Cᶜ 0 ω.1 with
      | ⊤ => ⊤ | (m : ℕ) => jumpSampleEpoch Q ω m := by
  have h := (epochAt_hittingAfter_eq_sInf Q Cᶜ 0 x hζ hpos).symm
  dsimp only [epochAt] at h; simp only [jumpSampleEpoch_zero, zero_le, true_and] at h
  rw [ctmcExitTime_def]; exact h

/-- On non-explosive paths with positive clocks, `ctmcReentryTime Q x ω` equals the infimum of
times `t ≥ jumpSampleEpoch Q ω 1` with `jumpProcessState Q x ω t = x`. -/
theorem ctmcReentryTime_eq_sInf_after_first_jump (Q : S → S → ℝ) (x : S)
    {ω : JumpSampleSpace S} (hζ : jumpExplosionTime Q ω = ⊤) (hpos : ∀ k : ℕ, 0 < ω.2 k) :
    ctmcReentryTime Q x ω = sInf (ENNReal.ofReal ''
      {t : ℝ | 0 ≤ t ∧ jumpSampleEpoch Q ω 1 ≤ ENNReal.ofReal t ∧
        jumpProcessState Q x ω t = x}) := by
  rw [ctmcReentryTime_def]; exact epochAt_hittingAfter_eq_sInf Q {x} 1 x hζ hpos

end ExitAndReentry

section ClockIntegrationAndCycleRatio

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Continuous-time first transition expectation
`E_{Q,x}[∫_0^T exp(-∫_0^s α(X(u)) du) r(X(s)) ds]` in `ℝ≥0∞`. -/
def ctmcFirstTransitionExpectation (Q : S → S → ℝ) (C : Set S) (α r : S → ℝ) (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ctmcExitTime Q C x ω},
    ENNReal.ofReal (Real.exp (- ∫ u in Set.Ioc 0 s, α (jumpProcessState Q x ω u)) *
      r (jumpProcessState Q x ω s))) ∂(jumpSampleLaw Q x)

theorem ctmcFirstTransitionExpectation_def (Q : S → S → ℝ) (C : Set S) (α r : S → ℝ) (x : S) :
    ctmcFirstTransitionExpectation Q C α r x =
      ∫⁻ ω, (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ctmcExitTime Q C x ω},
        ENNReal.ofReal (Real.exp (- ∫ u in Set.Ioc 0 s, α (jumpProcessState Q x ω u)) *
          r (jumpProcessState Q x ω s))) ∂(jumpSampleLaw Q x) := by rfl

/-- Measurability of `ctmcReentryTime Q x` on `JumpSampleSpace S`. -/
theorem measurable_ctmcReentryTime (Q : S → S → ℝ) (x : S) :
    Measurable (ctmcReentryTime Q x) := by
  have hτ0 : Measurable (hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) {x} 1) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton x)).measurable'
  have hτ : Measurable fun ω : JumpSampleSpace S ↦
      hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) {x} 1 ω.1 := hτ0.comp measurable_fst
  have heq : ctmcReentryTime Q x = fun ω ↦
      if hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) {x} 1 ω.1 = ⊤ then ⊤
      else ∑' m : ℕ, {ω : JumpSampleSpace S | hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) {x} 1 ω.1 =
          (m : WithTop ℕ)}.indicator (fun ω ↦ jumpSampleEpoch Q ω m) ω := by
    ext ω; rw [ctmcReentryTime_def]
    cases h : hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) {x} 1 ω.1 using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      simp only [WithTop.coe_ne_top, ↓reduceIte]
      rw [tsum_eq_single m fun k hk ↦ Set.indicator_of_notMem (by simp [h, hk.symm]) _]
      simp [h]
  rw [heq]
  exact Measurable.ite ((measurableSet_singleton ⊤).preimage hτ) measurable_const
    (Measurable.tsum fun m ↦ (measurable_jumpSampleEpoch Q m).indicator
      ((measurableSet_singleton (m : WithTop ℕ)).preimage hτ))

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Embedded discrete-time per-step discount factor `λ(z) / (λ(z) + α(z))` for a conservative
rate matrix `Q` and discount rate `α`. -/
def stepDiscount (Q : S → S → ℝ) (α : S → ℝ) (z : S) : ℝ≥0∞ :=
  if jumpHoldingRate Q z ≤ 0 then 0
  else ENNReal.ofReal (jumpHoldingRate Q z / (jumpHoldingRate Q z + α z))

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem stepDiscount_def (Q : S → S → ℝ) (α : S → ℝ) (z : S) :
    stepDiscount Q α z = if jumpHoldingRate Q z ≤ 0 then 0
      else ENNReal.ofReal (jumpHoldingRate Q z / (jumpHoldingRate Q z + α z)) := by rfl

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- For nonnegative discount rates `0 ≤ α z`, `stepDiscount Q α z ≤ 1`. -/
theorem stepDiscount_le_one {Q : S → S → ℝ} {α : S → ℝ} {z : S} (hα : 0 ≤ α z) :
    stepDiscount Q α z ≤ 1 := by
  dsimp only [stepDiscount]; split_ifs with hq
  · exact zero_le_one
  · have hq' : 0 < jumpHoldingRate Q z := not_le.mp hq
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
      (div_le_one_of_le₀ (le_add_of_nonneg_right hα) (by linarith))

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Expected discounted reward earned during a single holding interval at state `z`. -/
def stepReward (Q : S → S → ℝ) (α r : S → ℝ) (z : S) : ℝ≥0∞ :=
  ∫⁻ v in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-((jumpHoldingRate Q z + α z) * v)) * r z)

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem stepReward_def (Q : S → S → ℝ) (α r : S → ℝ) (z : S) :
    stepReward Q α r z = ∫⁻ v in Set.Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-((jumpHoldingRate Q z + α z) * v)) * r z) := by rfl

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Pointwise monotonicity `stepReward Q α r z ≤ stepReward Q 0 w z` whenever `0 ≤ α z` and
`r z ≤ w z`. -/
theorem stepReward_le_zero_of_le {Q : S → S → ℝ} {α r w : S → ℝ} {z : S}
    (hα : 0 ≤ α z) (hrw : r z ≤ w z) : stepReward Q α r z ≤ stepReward Q 0 w z := by
  rcases le_total (r z) 0 with hr0 | hr0
  · simp only [stepReward, lintegral_congr fun v ↦
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hr0),
      lintegral_zero]
    exact bot_le
  · refine setLIntegral_mono_ae (by fun_prop)
      (ae_of_all _ fun v hv ↦ ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) hrw hr0 (Real.exp_nonneg _)
    simp only [Pi.zero_apply, add_zero]; nlinarith [show (0 : ℝ) ≤ v from hv]

private lemma lintegral_Ici_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫⁻ v in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * v))) = ENNReal.ofReal c⁻¹ := by
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have h1 : (1 : ℝ≥0∞) = ∫⁻ v in Set.Ioi (0 : ℝ), exponentialPDF c v := by
    calc (1 : ℝ≥0∞) = expMeasure c Set.univ := measure_univ.symm
      _ = ∫⁻ v in Set.Ioi (0 : ℝ), exponentialPDF c v := by
        rw [expMeasure_eq_withDensity_restrict_Ioi, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ]
  have h2 : ∫⁻ v in Set.Ioi (0 : ℝ), exponentialPDF c v =
      ENNReal.ofReal c * ∫⁻ v in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * v))) := by
    rw [setLIntegral_congr MeasureTheory.Ioi_ae_eq_Ici, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ici fun v (hv : 0 ≤ v) ↦ ?_
    rw [exponentialPDF_eq, ite_eq_left_iff.mpr fun h ↦ absurd hv h, ENNReal.ofReal_mul hc.le]
  have hmul : ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c *
      ∫⁻ v in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * v)))) = ENNReal.ofReal c⁻¹ := by
    rw [← h2, ← h1, mul_one]
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul] at hmul

private lemma lintegral_expMeasure_one_exp_neg_mul {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-(c * z))) ∂expMeasure 1 = ENNReal.ofReal ((1 + c)⁻¹) := by
  have hm_pdf : Measurable (exponentialPDF 1) := by
    rw [funext (exponentialPDF_eq 1)]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ici
        (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_id.const_mul _).neg))
        measurable_const)
  rw [expMeasure_eq_withDensity_restrict_Ioi 1,
    lintegral_withDensity_eq_lintegral_mul _ hm_pdf (by fun_prop),
    setLIntegral_congr MeasureTheory.Ioi_ae_eq_Ici, ← lintegral_Ici_exp_neg_mul (by linarith)]
  refine setLIntegral_congr_fun measurableSet_Ici fun z (hz : 0 ≤ z) ↦ ?_
  rw [Pi.mul_apply, exponentialPDF_eq, ite_eq_left_iff.mpr fun h ↦ absurd hz h, one_mul,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Closed form `ENNReal.ofReal (r z / (jumpHoldingRate Q z + α z))` when `0 < jumpHoldingRate Q z`,
`0 ≤ α z`, and `0 ≤ r z`. -/
theorem stepReward_of_pos {Q : S → S → ℝ} {α r : S → ℝ} {z : S}
    (hz : 0 < jumpHoldingRate Q z) (hα : 0 ≤ α z) (hr : 0 ≤ r z) :
    stepReward Q α r z = ENNReal.ofReal (r z / (jumpHoldingRate Q z + α z)) := by
  dsimp only [stepReward]
  simp_rw [show ∀ v : ℝ, ENNReal.ofReal (Real.exp (-((jumpHoldingRate Q z + α z) * v)) * r z) =
    ENNReal.ofReal (r z) * ENNReal.ofReal (Real.exp (-((jumpHoldingRate Q z + α z) * v)))
    from fun _ ↦ by rw [mul_comm, ENNReal.ofReal_mul hr]]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_Ici_exp_neg_mul (by linarith),
    ← ENNReal.ofReal_mul hr, div_eq_mul_inv]

private lemma infinitePi_expOne_map_zero_shift :
    (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map (fun η : ℕ → ℝ ↦ (η 0, shift ℝ η)) =
      (expMeasure 1).prod (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let e : Option ℕ ≃ ℕ := ⟨fun o ↦ Option.casesOn o 0 Nat.succ,
    fun n ↦ Nat.casesOn n none some, fun o ↦ by cases o <;> rfl, fun n ↦ by cases n <;> rfl⟩
  nth_rw 1 [← Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ ↦ ℝ) (fun _ : ℕ ↦ expMeasure 1) e]
  rw [Measure.map_map ((measurable_pi_apply 0).prodMk measurable_shift)
    (MeasurableEquiv.measurable _)]
  have hcomp : ((fun a : ℕ → ℝ ↦ (a 0, shift ℝ a)) ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e) =
      fun x : Option ℕ → ℝ ↦ (x none, fun i ↦ x (some i)) := by ext x <;> rfl
  rw [hcomp]
  exact TauCeti.MeasureTheory.Measure.infinitePi_map_none_some (fun _ : Option ℕ ↦ expMeasure 1)

private def explicitSeg (Q : S → S → ℝ) (α r : S → ℝ) (ξ : ℕ → S) (η : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ :=
  if ∀ i ∈ Finset.range k, 0 < jumpHoldingRate Q (ξ i) then
    (∏ i ∈ Finset.range k,
      ENNReal.ofReal (Real.exp (-(α (ξ i) * (η i / jumpHoldingRate Q (ξ i)))))) *
      if jumpHoldingRate Q (ξ k) ≤ 0 then stepReward Q α r (ξ k)
      else ∫⁻ v in Set.Ico 0 (η k / jumpHoldingRate Q (ξ k)),
        ENNReal.ofReal (Real.exp (-(α (ξ k) * v)) * r (ξ k))
  else 0

private lemma measurable_explicitSeg (Q : S → S → ℝ) (α r : S → ℝ) (k : ℕ) :
    Measurable fun ω : JumpSampleSpace S ↦ explicitSeg Q α r ω.1 ω.2 k := by
  classical
  have hm_rate : ∀ i, Measurable fun ω : JumpSampleSpace S ↦ jumpHoldingRate Q (ω.1 i) :=
    fun i ↦ (measurable_of_countable (jumpHoldingRate Q)).comp (measurable_jumpCoord i)
  have hcond : MeasurableSet {ω : JumpSampleSpace S |
      ∀ i ∈ Finset.range k, 0 < jumpHoldingRate Q (ω.1 i)} := by
    have hset : {ω : JumpSampleSpace S | ∀ i ∈ Finset.range k, 0 < jumpHoldingRate Q (ω.1 i)} =
        ⋂ i ∈ Finset.range k, {ω | 0 < jumpHoldingRate Q (ω.1 i)} := by ext ω; simp
    rw [hset]; exact (Finset.range k).finite_toSet.measurableSet_biInter fun i _ ↦
      measurableSet_Ioi.preimage (hm_rate i)
  have hm_last : Measurable fun ω : JumpSampleSpace S ↦
      ∫⁻ v in Set.Ico 0 (ω.2 k / jumpHoldingRate Q (ω.1 k)),
        ENNReal.ofReal (Real.exp (-(α (ω.1 k) * v)) * r (ω.1 k)) := by
    let K (p : JumpSampleSpace S × ℝ) : ℝ≥0∞ :=
      {p : JumpSampleSpace S × ℝ | 0 ≤ p.2 ∧ p.2 < p.1.2 k / jumpHoldingRate Q (p.1.1 k)}.indicator
        (fun p ↦ ENNReal.ofReal (Real.exp (-(α (p.1.1 k) * p.2)) * r (p.1.1 k))) p
    have hsw : (fun ω : JumpSampleSpace S ↦ ∫⁻ v in Set.Ico 0 (ω.2 k / jumpHoldingRate Q (ω.1 k)),
        ENNReal.ofReal (Real.exp (-(α (ω.1 k) * v)) * r (ω.1 k))) =
        fun ω ↦ ∫⁻ v, K (ω, v) := by
      ext ω; rw [← lintegral_indicator measurableSet_Ico]; rfl
    rw [hsw]
    exact ((ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
      ((((measurable_of_countable α).comp ((measurable_jumpCoord k).comp measurable_fst)).mul
        measurable_snd).neg)).mul
      ((measurable_of_countable r).comp ((measurable_jumpCoord k).comp measurable_fst)))).indicator
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (((measurable_jumpClock k).comp measurable_fst).div
          ((hm_rate k).comp measurable_fst))))).lintegral_prod_right'
  refine Measurable.ite hcond ((Finset.measurable_prod _ fun i _ ↦ ?_).mul ?_) measurable_const
  · exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((((measurable_of_countable α).comp (measurable_jumpCoord i)).mul
        ((measurable_jumpClock i).div (hm_rate i))).neg))
  · exact Measurable.ite (measurableSet_Iic.preimage (hm_rate k))
      ((measurable_of_countable (stepReward Q α r)).comp (measurable_jumpCoord k)) hm_last

private lemma seg_lintegral_eq_explicitSeg (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (α r : S → ℝ) (x : S) {ω : JumpSampleSpace S} (hη : ∀ i : ℕ, 0 < ω.2 i) (k : ℕ) :
    (∫⁻ s in {s : ℝ | 0 ≤ s ∧ jumpSampleEpoch Q ω k ≤ ENNReal.ofReal s ∧
        ENNReal.ofReal s < jumpSampleEpoch Q ω (k + 1)},
      ENNReal.ofReal (Real.exp (- ∫ u in Set.Ioc 0 s, α (jumpProcessState Q x ω u)) *
        r (jumpProcessState Q x ω s))) = explicitSeg Q α r ω.1 ω.2 k := by
  classical
  dsimp only [explicitSeg]
  by_cases hpos : ∀ i ∈ Finset.range k, 0 < jumpHoldingRate Q (ω.1 i)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    let T (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, ω.2 i / jumpHoldingRate Q (ω.1 i)
    have hT_nn : ∀ j ≤ k, 0 ≤ T j := fun j hj ↦ Finset.sum_nonneg fun i hi ↦
      (div_pos (hη i) (hpos i (Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)))).le
    have hepoch : ∀ j ≤ k, jumpSampleEpoch Q ω j = ENNReal.ofReal (T j) := by
      intro j; induction j with
      | zero => intro _; simp [T]
      | succ j ih =>
        intro hjk; have hj := hpos j (Finset.mem_range.mpr (by omega))
        rw [jumpSampleEpoch_succ, ih (by omega), jumpHoldingTime_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj),
          ← ENNReal.ofReal_add (hT_nn j (by omega)) (div_pos (hη j) hj).le]
        simp [T, Finset.sum_range_succ]
    have hint_bdd : ∀ {m : ℕ} {a b : ℝ}, 0 ≤ a → ENNReal.ofReal b < jumpSampleEpoch Q ω m →
        IntegrableOn (fun u ↦ α (jumpProcessState Q x ω u)) (Set.Ioc a b) := fun {m a b} ha hb ↦ by
      refine Measure.integrableOn_of_bounded (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        (((measurable_of_countable α).comp
          (measurable_jumpProcessState_right Q x ω)).aestronglyMeasurable)
        (M := ∑ i ∈ Finset.range m, |α (ω.1 i)|)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
      obtain ⟨j, hjm, hle, hlt⟩ := exists_mem_epoch_Ico_of_lt Q ω (ha.trans hu.1.le)
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) hb)
      rw [jumpProcessState_eq_of_mem_Ico Q x ω (ha.trans hu.1.le) hle hlt, Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i ↦ |α (ω.1 i)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hjm)
    have hint_Ioc_const : ∀ j ≤ k, ∀ {a b : ℝ}, T j ≤ a → a ≤ b →
        ENNReal.ofReal b ≤ jumpSampleEpoch Q ω (j + 1) →
        ∫ u in Set.Ioc a b, α (jumpProcessState Q x ω u) = α (ω.1 j) * (b - a) := by
      intro j hj a b ha hab hb
      have hae : (fun u ↦ α (jumpProcessState Q x ω u)) =ᵐ[
          volume.restrict (Set.Ioc a b)] fun _ ↦ α (ω.1 j) := by
        rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
        have hpos_b : 0 < b := lt_of_le_of_lt ((hT_nn j hj).trans ha) (hu.1.trans hu.2)
        dsimp only
        rw [jumpProcessState_eq_of_mem_Ico Q x ω ((hT_nn j hj).trans (ha.trans hu.1.le))
          (by rw [hepoch j hj]; exact ENNReal.ofReal_le_ofReal (ha.trans hu.1.le))
          (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hpos_b).mpr hu.2) hb)]
      rw [integral_congr_ae hae, setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]
    have hint_T : ∀ j ≤ k, ∫ u in Set.Ioc 0 (T j), α (jumpProcessState Q x ω u) =
        ∑ i ∈ Finset.range j, α (ω.1 i) * (ω.2 i / jumpHoldingRate Q (ω.1 i)) := by
      intro j; induction j with
      | zero => intro _; simp [T]
      | succ j ih =>
        intro hjk; have hj := hpos j (Finset.mem_range.mpr (by omega))
        have hd : 0 < ω.2 j / jumpHoldingRate Q (ω.1 j) := div_pos (hη j) hj
        have hlt_ep : ENNReal.ofReal (T (j + 1)) < jumpSampleEpoch Q ω (j + 2) := by
          rw [jumpSampleEpoch_succ Q ω (j + 1), hepoch (j + 1) hjk]
          exact ENNReal.lt_add_right ENNReal.ofReal_ne_top
            (jumpHoldingTime_pos_of_clock_pos Q hη (j + 1)).ne'
        have hTj_le : T j ≤ T (j + 1) := by simp [T, Finset.sum_range_succ, hd.le]
        rw [← Set.Ioc_union_Ioc_eq_Ioc (hT_nn j (by omega)) hTj_le,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint_bdd le_rfl (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hTj_le) hlt_ep))
            (hint_bdd (hT_nn j (by omega)) hlt_ep),
          ih (by omega), Finset.sum_range_succ,
          hint_Ioc_const j (by omega) le_rfl hTj_le (by rw [hepoch (j + 1) hjk])]
        simp [T, Finset.sum_range_succ]
    let A_set : Set ℝ := {s : ℝ | 0 ≤ s ∧ jumpSampleEpoch Q ω k ≤ ENNReal.ofReal s ∧
      ENNReal.ofReal s < jumpSampleEpoch Q ω (k + 1)}
    let D_set : Set ℝ := if jumpHoldingRate Q (ω.1 k) ≤ 0 then Set.Ici 0
      else Set.Ico 0 (ω.2 k / jumpHoldingRate Q (ω.1 k))
    have hA_meas : MeasurableSet A_set := measurableSet_Ici.inter
      ((measurableSet_Ici.preimage ENNReal.measurable_ofReal).inter
        (measurableSet_Iio.preimage ENNReal.measurable_ofReal))
    have hD_meas : MeasurableSet D_set := by
      dsimp only [D_set]; split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Ico]
    have hpre : (fun v : ℝ ↦ T k + v) ⁻¹' A_set = D_set := by
      ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_set, D_set, hepoch k le_rfl,
        jumpSampleEpoch_succ, jumpHoldingTime_def]
      split_ifs with hqk
      · simp only [add_top, Set.mem_Ici]
        exact ⟨fun ⟨htv, hle, _⟩ ↦ by linarith [(ENNReal.ofReal_le_ofReal_iff htv).mp hle],
          fun hv ↦ ⟨add_nonneg (hT_nn k le_rfl) hv, ENNReal.ofReal_le_ofReal (by linarith),
            ENNReal.ofReal_lt_top⟩⟩
      · have hd : 0 < ω.2 k / jumpHoldingRate Q (ω.1 k) := div_pos (hη k) (not_le.mp hqk)
        rw [← ENNReal.ofReal_add (hT_nn k le_rfl) hd.le]
        simp only [Set.mem_Ico]
        exact ⟨fun ⟨htv, hle, hlt⟩ ↦ ⟨by linarith [(ENNReal.ofReal_le_ofReal_iff htv).mp hle],
            by linarith [(ENNReal.ofReal_lt_ofReal_iff
              (add_pos_of_nonneg_of_pos (hT_nn k le_rfl) hd)).mp hlt]⟩,
          fun ⟨hv, hlt⟩ ↦ ⟨add_nonneg (hT_nn k le_rfl) hv, ENNReal.ofReal_le_ofReal (by linarith),
            (ENNReal.ofReal_lt_ofReal_iff
              (add_pos_of_nonneg_of_pos (hT_nn k le_rfl) hd)).mpr (by linarith)⟩⟩
    change ∫⁻ s in A_set, _ = _
    rw [← lintegral_indicator hA_meas, ← lintegral_add_left_eq_self _ (T k)]
    simp_rw [← Set.indicator_comp_right (fun v : ℝ ↦ T k + v), hpre]
    rw [lintegral_indicator hD_meas]
    have hD_eval : ∫⁻ v in D_set, ENNReal.ofReal (Real.exp
        (- ∫ u in Set.Ioc 0 (T k + v), α (jumpProcessState Q x ω u)) *
        r (jumpProcessState Q x ω (T k + v))) =
        (∏ i ∈ Finset.range k,
          ENNReal.ofReal (Real.exp (-(α (ω.1 i) * (ω.2 i / jumpHoldingRate Q (ω.1 i)))))) *
        ∫⁻ v in D_set, ENNReal.ofReal (Real.exp (-(α (ω.1 k) * v)) * r (ω.1 k)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun hD_meas fun v hv ↦ ?_
      have hmemA : T k + v ∈ A_set := by rw [← Set.mem_preimage, hpre]; exact hv
      have hv0 : 0 ≤ v := by
        dsimp only [D_set] at hv; split_ifs at hv <;> [exact hv; exact hv.1]
      have hint_tot : ∫ u in Set.Ioc 0 (T k + v), α (jumpProcessState Q x ω u) =
          (∑ i ∈ Finset.range k, α (ω.1 i) * (ω.2 i / jumpHoldingRate Q (ω.1 i))) +
            α (ω.1 k) * v := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc (hT_nn k le_rfl) (le_add_of_nonneg_right hv0),
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint_bdd le_rfl (lt_of_le_of_lt
              (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hv0)) hmemA.2.2))
            (hint_bdd (hT_nn k le_rfl) hmemA.2.2),
          hint_T k le_rfl,
          hint_Ioc_const k le_rfl le_rfl (le_add_of_nonneg_right hv0) hmemA.2.2.le,
          add_sub_cancel_left]
      rw [hint_tot, jumpProcessState_eq_of_mem_Ico Q x ω hmemA.1 hmemA.2.1 hmemA.2.2,
        neg_add, Real.exp_add, mul_assoc, ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Finset.sum_neg_distrib, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
    dsimp only [Function.comp_apply]
    rw [hD_eval]; congr 1; dsimp only [D_set]
    split_ifs with hqk
    · dsimp only [stepReward]
      rw [le_antisymm hqk (jumpHoldingRate_nonneg Q (ω.1 k)), zero_add]
    · rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
    push Not at hpos; obtain ⟨i, hi, hle0⟩ := hpos
    have htop : jumpSampleEpoch Q ω k = ⊤ := top_unique <| by
      have h1 : jumpSampleEpoch Q ω (i + 1) = ⊤ := by
        rw [jumpSampleEpoch_succ, jumpHoldingTime_def, ite_eq_left_iff.mpr fun h ↦ absurd hle0 h,
          add_top]
      exact h1 ▸ jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    have hempty : {s : ℝ | 0 ≤ s ∧ jumpSampleEpoch Q ω k ≤ ENNReal.ofReal s ∧
        ENNReal.ofReal s < jumpSampleEpoch Q ω (k + 1)} = ∅ := by
      ext s; simp [htop, ENNReal.ofReal_ne_top]
    rw [hempty, setLIntegral_empty]

private lemma lintegral_explicitSeg_clock (Q : S → S → ℝ)
    {α r : S → ℝ} (hα : ∀ z, 0 ≤ α z) (hr : ∀ z, 0 ≤ r z) :
    ∀ (k : ℕ) (ξ : ℕ → S),
      ∫⁻ η, explicitSeg Q α r ξ η k ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) =
        (∏ i ∈ Finset.range k, stepDiscount Q α (ξ i)) * stepReward Q α r (ξ k) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have := isProbabilityMeasure_infinitePi_expOne
  intro k; induction k with
  | zero =>
    intro ξ; simp only [explicitSeg, Finset.range_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Finset.prod_empty, one_mul]
    split_ifs with hq
    · rw [lintegral_const, measure_univ, mul_one]
    · have hq_pos : 0 < jumpHoldingRate Q (ξ 0) := not_le.mp hq
      let K (z s : ℝ) : ℝ≥0∞ :=
        {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 * jumpHoldingRate Q (ξ 0) < p.1}.indicator
          (fun p ↦ ENNReal.ofReal (Real.exp (-(α (ξ 0) * p.2)) * r (ξ 0))) (z, s)
      have hK_meas : Measurable (Function.uncurry K) :=
        ((ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
          ((measurable_snd.const_mul _).neg)).mul measurable_const)).indicator
          ((measurableSet_le measurable_const measurable_snd).inter
            (measurableSet_lt (measurable_snd.mul measurable_const) measurable_fst)))
      have hsw : ∀ z : ℝ, (∫⁻ s in Set.Ico 0 (z / jumpHoldingRate Q (ξ 0)),
          ENNReal.ofReal (Real.exp (-(α (ξ 0) * s)) * r (ξ 0))) = ∫⁻ s, K z s := fun z ↦ by
        rw [← lintegral_indicator measurableSet_Ico]
        exact lintegral_congr fun s ↦ by
          dsimp only [K]; simp [Set.indicator_apply, lt_div_iff₀ hq_pos]
      simp_rw [hsw]
      rw [← lintegral_map (f := fun z : ℝ ↦ ∫⁻ s, K z s) hK_meas.lintegral_prod_right'
          (measurable_pi_apply 0),
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) 0,
        lintegral_lintegral_swap hK_meas.aemeasurable]
      dsimp only [stepReward]; rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : 0 ≤ s
      · rw [Set.indicator_of_mem hs]
        have hind : (fun z : ℝ ↦ K z s) = (Set.Ioi (s * jumpHoldingRate Q (ξ 0))).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-(α (ξ 0) * s)) * r (ξ 0))) := by
          ext z; dsimp only [K]; by_cases hz : s * jumpHoldingRate Q (ξ 0) < z <;> simp [hs, hz]
        have hmul_nn : 0 ≤ s * jumpHoldingRate Q (ξ 0) := mul_nonneg hs hq_pos.le
        rw [hind, lintegral_indicator measurableSet_Ioi, lintegral_const,
          Measure.restrict_apply_univ, measure_Ioi_expMeasure zero_lt_one, one_mul,
          ite_eq_left_iff.mpr fun h ↦ absurd hmul_nn h,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (hr (ξ 0)))]
        congr 1; rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      · rw [Set.indicator_of_notMem hs]; simp [K, hs]
  | succ k ih =>
    intro ξ; by_cases hq0 : jumpHoldingRate Q (ξ 0) ≤ 0
    · have hnot : ¬ ∀ i ∈ Finset.range (k + 1), 0 < jumpHoldingRate Q (ξ i) := fun h ↦
        not_le.mpr (h 0 (Finset.mem_range.mpr (Nat.succ_pos k))) hq0
      have hdisc0 : stepDiscount Q α (ξ 0) = 0 := by
        dsimp only [stepDiscount]; exact ite_eq_left_iff.mpr fun h ↦ absurd hq0 h
      rw [Finset.prod_range_succ', hdisc0, mul_zero, zero_mul]
      simp only [explicitSeg, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, lintegral_zero]
    · have hq_pos : 0 < jumpHoldingRate Q (ξ 0) := not_le.mp hq0
      have hrec : ∀ η : ℕ → ℝ, explicitSeg Q α r ξ η (k + 1) =
          ENNReal.ofReal (Real.exp (-((α (ξ 0) / jumpHoldingRate Q (ξ 0)) * η 0))) *
            explicitSeg Q α r (shift S ξ) (shift ℝ η) k := fun η ↦ by
        dsimp only [explicitSeg]
        have hiff : (∀ i ∈ Finset.range (k + 1), 0 < jumpHoldingRate Q (ξ i)) ↔
            ∀ j ∈ Finset.range k, 0 < jumpHoldingRate Q (shift S ξ j) := by
          simp only [Finset.mem_range]
          exact ⟨fun h j hj ↦ by simpa [shift_apply] using h (j + 1) (Nat.succ_lt_succ hj),
            fun h i hi ↦ by cases i with
              | zero => exact hq_pos
              | succ j => simpa [shift_apply] using h j (Nat.lt_of_succ_lt_succ hi)⟩
        by_cases hc : ∀ j ∈ Finset.range k, 0 < jumpHoldingRate Q (shift S ξ j)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hc) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hc h, Finset.prod_range_succ',
            mul_comm _ (ENNReal.ofReal _), mul_assoc]
          simp only [shift_apply]; congr 1; congr 2; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hc,
            ite_eq_right_iff.mpr fun h ↦ absurd h hc, mul_zero]
      simp_rw [hrec]
      have hm_seg : Measurable fun η' : ℕ → ℝ ↦ explicitSeg Q α r (shift S ξ) η' k :=
        (measurable_explicitSeg Q α r k).comp (measurable_const.prodMk measurable_id)
      have hm_fst : Measurable fun z : ℝ ↦
          ENNReal.ofReal (Real.exp (-((α (ξ 0) / jumpHoldingRate Q (ξ 0)) * z))) := by fun_prop
      let Φ (p : ℝ × (ℕ → ℝ)) : ℝ≥0∞ :=
        ENNReal.ofReal (Real.exp (-((α (ξ 0) / jumpHoldingRate Q (ξ 0)) * p.1))) *
          explicitSeg Q α r (shift S ξ) p.2 k
      have hΦ_meas : Measurable Φ := (hm_fst.comp measurable_fst).mul (hm_seg.comp measurable_snd)
      rw [show (fun η : ℕ → ℝ ↦
            ENNReal.ofReal (Real.exp (-((α (ξ 0) / jumpHoldingRate Q (ξ 0)) * η 0))) *
              explicitSeg Q α r (shift S ξ) (shift ℝ η) k) =
          fun η ↦ Φ (η 0, shift ℝ η) from rfl,
        ← lintegral_map hΦ_meas ((measurable_pi_apply 0).prodMk measurable_shift),
        infinitePi_expOne_map_zero_shift]
      dsimp only [Φ]
      rw [lintegral_prod_mul hm_fst.aemeasurable hm_seg.aemeasurable,
        lintegral_expMeasure_one_exp_neg_mul (div_nonneg (hα (ξ 0)) hq_pos.le),
        ih (shift S ξ), Finset.prod_range_succ', mul_comm _ (stepDiscount Q α (ξ 0)), mul_assoc]
      simp only [shift_apply]; congr 1; dsimp only [stepDiscount]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0]; congr 1; field_simp [hq_pos.ne']

private lemma lintegral_discounted_before_epochAt (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hnonexp : IsNonExplosive Q) {τ : (ℕ → S) → WithTop ℕ}
    (hτ_meas : ∀ k : ℕ, MeasurableSet {ξ : ℕ → S | (k : WithTop ℕ) < τ ξ})
    {α r : S → ℝ} (hα : ∀ z, 0 ≤ α z) (hr : ∀ z, 0 ≤ r z) (x : S) :
    ∫⁻ ω, (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < epochAt Q τ ω},
        ENNReal.ofReal (Real.exp (- ∫ u in Set.Ioc 0 s, α (jumpProcessState Q x ω u)) *
          r (jumpProcessState Q x ω s))) ∂jumpSampleLaw Q x =
      ∫⁻ ξ, (∑' k : ℕ, {ξ | (k : WithTop ℕ) < τ ξ}.indicator
        (fun ξ ↦ (∏ i ∈ Finset.range k, stepDiscount Q α (ξ i)) * stepReward Q α r (ξ k)) ξ)
        ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) := by
  have := isProbabilityMeasure_infinitePi_expOne
  have hpath : ∀ᵐ ω ∂jumpSampleLaw Q x,
      (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < epochAt Q τ ω},
        ENNReal.ofReal (Real.exp (- ∫ u in Set.Ioc 0 s, α (jumpProcessState Q x ω u)) *
          r (jumpProcessState Q x ω s))) =
      ∑' k : ℕ, {ξ | (k : WithTop ℕ) < τ ξ}.indicator
        (fun _ ↦ explicitSeg Q α r ω.1 ω.2 k) ω.1 := by
    filter_upwards [isNonExplosive_iff.mp hnonexp x, ae_jumpSampleLaw_clock_pos Q x] with ω hζ hpos
    let I (k : ℕ) : Set ℝ := if (k : WithTop ℕ) < τ ω.1 then
      {s : ℝ | 0 ≤ s ∧ jumpSampleEpoch Q ω k ≤ ENNReal.ofReal s ∧
        ENNReal.ofReal s < jumpSampleEpoch Q ω (k + 1)} else ∅
    have hI_meas : ∀ k, MeasurableSet (I k) := fun k ↦ by
      dsimp only [I]; split_ifs
      · exact measurableSet_Ici.inter ((measurableSet_Ici.preimage ENNReal.measurable_ofReal).inter
          (measurableSet_Iio.preimage ENNReal.measurable_ofReal))
      · exact MeasurableSet.empty
    have hI_disj : Pairwise (Disjoint on I) :=
      fun k₁ k₂ hne ↦ Set.disjoint_iff.mpr fun s ⟨h1, h2⟩ ↦ by
        dsimp only [I] at h1 h2; split_ifs at h1 h2
        · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
          · exact not_le_of_gt h1.2.2
              ((jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt hlt)).trans h2.2.1)
          · exact hne rfl
          · exact not_le_of_gt h2.2.2
              ((jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt hgt)).trans h1.2.1)
        · exact h2
        · exact h1
        · exact h1
    have hI_un : {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < epochAt Q τ ω} = ⋃ k : ℕ, I k := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; dsimp only [epochAt, I]
      cases hτ : τ ω.1 using WithTop.recTopCoe with
      | top =>
        refine ⟨fun ⟨hs, _⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
        · obtain ⟨k, hle, hlt⟩ := exists_mem_epoch_Ico_of_nonExplosive Q hζ hs
          refine ⟨k, ?_⟩
          split_ifs with hlt'
          · exact ⟨hs, hle, hlt⟩
          · exact False.elim (hlt' (WithTop.coe_lt_top k))
        · split_ifs at hk
          · exact ⟨hk.1, ENNReal.ofReal_lt_top⟩
          · exact False.elim hk
      | coe m =>
        refine ⟨fun ⟨hs, hlt⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
        · obtain ⟨k, hkm, hle, hlt_k⟩ := exists_mem_epoch_Ico_of_lt Q ω hs hlt
          refine ⟨k, ?_⟩
          split_ifs with hlt'
          · exact ⟨hs, hle, hlt_k⟩
          · exact False.elim (hlt' (WithTop.coe_lt_coe.mpr hkm))
        · split_ifs at hk with hk_lt
          · exact ⟨hk.1, lt_of_lt_of_le hk.2.2
              (jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hk_lt)))⟩
          · exact False.elim hk
    rw [hI_un, lintegral_iUnion hI_meas hI_disj]
    refine tsum_congr fun k ↦ ?_; dsimp only [I]
    by_cases hk : (k : WithTop ℕ) < τ ω.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Set.indicator_of_mem hk]
      exact seg_lintegral_eq_explicitSeg Q α r x hpos k
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, Set.indicator_of_notMem hk, setLIntegral_empty]
  have hm_term : ∀ k : ℕ, Measurable fun ω : JumpSampleSpace S ↦
      {ξ | (k : WithTop ℕ) < τ ξ}.indicator (fun _ ↦ explicitSeg Q α r ω.1 ω.2 k) ω.1 :=
    fun k ↦ Measurable.ite ((hτ_meas k).preimage measurable_fst)
      (measurable_explicitSeg Q α r k) measurable_const
  rw [lintegral_congr_ae hpath, jumpSampleLaw_def,
    lintegral_prod _ (Measurable.tsum hm_term).aemeasurable]
  refine lintegral_congr fun ξ ↦ ?_
  have hm_η : ∀ k : ℕ, Measurable fun η : ℕ → ℝ ↦
      {ξ' | (k : WithTop ℕ) < τ ξ'}.indicator (fun _ ↦ explicitSeg Q α r ξ η k) ξ :=
    fun k ↦ ((hm_term k).comp (measurable_const.prodMk measurable_id))
  dsimp only; rw [lintegral_tsum fun k ↦ (hm_η k).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : (k : WithTop ℕ) < τ ξ
  · have hk_mem : ξ ∈ {ξ' : ℕ → S | (k : WithTop ℕ) < τ ξ'} := hk
    simp_rw [Set.indicator_of_mem hk_mem]; exact lintegral_explicitSeg_clock Q hα hr k ξ
  · have hk_nmem : ξ ∉ {ξ' : ℕ → S | (k : WithTop ℕ) < τ ξ'} := hk
    simp_rw [Set.indicator_of_notMem hk_nmem]; exact lintegral_zero

private lemma isRecurrent_embeddedJumpKernel_of_invariant_aux (Q' : S → S → ℝ)
    [IsConservativeRateMatrix Q'] (hnonexp : IsNonExplosive Q')
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q' t).Invariant π) {x : S}
    (hπ_pos : 0 < π {x}) (hq_pos : 0 < jumpHoldingRate Q' x) :
    (embeddedJumpKernel Q').IsRecurrent x := by
  classical
  by_contra hnot
  set κ := embeddedJumpKernel Q'
  have htsum_fin : ∑' k : ℕ, (κ ^ k) x {x} ≠ ⊤ :=
    fun htop ↦ hnot (Kernel.isRecurrent_iff_tsum_eq_top.mpr htop)
  have hocc : ∀ y : S, ∫⁻ t in Set.Ici (0 : ℝ), jumpTransitionKernel Q' t y {x} ≤
      (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹ * ∑' k : ℕ, (κ ^ k) x {x} := fun y ↦ by
    have hm_joint : Measurable (fun p : ℝ × JumpSampleSpace S ↦
        ({x} : Set S).indicator (1 : S → ℝ≥0∞) (jumpProcessState Q' y p.2 p.1)) :=
      (measurable_const.indicator (measurableSet_singleton x)).comp
        ((measurable_jumpProcessState Q' y).comp measurable_swap)
    have hsw1 : (∫⁻ t in Set.Ici (0 : ℝ), jumpTransitionKernel Q' t y {x}) =
        ∫⁻ t in Set.Ici (0 : ℝ), ∫⁻ ω,
          ({x} : Set S).indicator 1 (jumpProcessState Q' y ω t) ∂jumpSampleLaw Q' y := by
      rw [setLIntegral_congr MeasureTheory.Ioi_ae_eq_Ici.symm,
        setLIntegral_congr (s := Set.Ici 0) (t := Set.Ioi 0) MeasureTheory.Ioi_ae_eq_Ici.symm]
      refine setLIntegral_congr_fun measurableSet_Ioi fun (t : ℝ) ht ↦ ?_
      rw [jumpTransitionKernel_apply_of_pos Q' ht y,
        Measure.map_apply (measurable_jumpProcessState_left Q' y t) (measurableSet_singleton x),
        ← lintegral_indicator_one ((measurableSet_singleton x).preimage
          (measurable_jumpProcessState_left Q' y t))]; rfl
    have hsw2 : (∫⁻ t in Set.Ici (0 : ℝ), ∫⁻ ω,
          ({x} : Set S).indicator 1 (jumpProcessState Q' y ω t) ∂jumpSampleLaw Q' y) =
        ∫⁻ ω, (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ⊤},
          ENNReal.ofReal (Real.exp (- ∫ u in Set.Ioc 0 s, (fun _ : S ↦ (0 : ℝ))
            (jumpProcessState Q' y ω u)) * ({x} : Set S).indicator 1
            (jumpProcessState Q' y ω s))) ∂jumpSampleLaw Q' y := by
      have : SFinite (volume.restrict (Set.Ici (0 : ℝ))) := inferInstance
      rw [lintegral_lintegral_swap (f := fun t ω ↦
          ({x} : Set S).indicator (1 : S → ℝ≥0∞) (jumpProcessState Q' y ω t))
        hm_joint.aemeasurable]
      refine lintegral_congr fun ω ↦ ?_
      have hset_eq : {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ⊤} = Set.Ici 0 := by
        ext s; simp [ENNReal.ofReal_lt_top]
      rw [hset_eq]
      refine setLIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
      simp only [integral_zero, neg_zero, Real.exp_zero, one_mul]
      by_cases hs : jumpProcessState Q' y ω s = x <;> simp [hs]
    have hconst := lintegral_discounted_before_epochAt Q' hnonexp
      (τ := fun _ : ℕ → S ↦ (⊤ : WithTop ℕ))
      (fun k ↦ by
        have hs : {ξ : ℕ → S | (k : WithTop ℕ) < (⊤ : WithTop ℕ)} = Set.univ := by
          ext _; simp
        rw [hs]; exact MeasurableSet.univ)
      (α := fun _ ↦ 0) (r := ({x} : Set S).indicator 1)
      (fun _ ↦ le_rfl) (fun z ↦ by by_cases hz : z = x <;> simp [hz]) y
    have hconst' : ∫⁻ ω, (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ⊤},
          ENNReal.ofReal (Real.exp (- ∫ u in Set.Ioc 0 s, (fun _ : S ↦ (0 : ℝ))
            (jumpProcessState Q' y ω u)) * ({x} : Set S).indicator 1
            (jumpProcessState Q' y ω s))) ∂jumpSampleLaw Q' y =
        ∫⁻ ξ, (∑' k : ℕ, (∏ i ∈ Finset.range k, stepDiscount Q' (fun _ ↦ 0) (ξ i)) *
            stepReward Q' (fun _ ↦ 0) (({x} : Set S).indicator 1) (ξ k))
          ∂markovChainLaw (Measure.dirac y) κ := by
      convert hconst using 2
      · simp [epochAt]
      · simp
    rw [hsw1, hsw2, hconst']
    have hdisc_le : ∀ (z : S), stepDiscount Q' (fun _ ↦ 0) z ≤ 1 := fun z ↦ by
      dsimp only [stepDiscount]; split_ifs with hq
      · exact zero_le_one
      · have hq' : 0 < jumpHoldingRate Q' z := not_le.mp hq
        rw [add_zero, div_self hq'.ne', ENNReal.ofReal_one]
    have hrew_eq : ∀ z : S, stepReward Q' (fun _ ↦ 0) (({x} : Set S).indicator 1) z =
        if z = x then (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹ else 0 := fun z ↦ by
      by_cases hz : z = x
      · subst hz; rw [ite_eq_left rfl, stepReward_of_pos hq_pos le_rfl (by simp),
          Set.indicator_of_mem (Set.mem_singleton z), Pi.one_apply, add_zero, one_div,
          ENNReal.ofReal_inv_of_pos hq_pos]
      · simp [stepReward, hz]
    calc ∫⁻ ξ, (∑' k : ℕ, (∏ i ∈ Finset.range k, stepDiscount Q' (fun _ ↦ 0) (ξ i)) *
            stepReward Q' (fun _ ↦ 0) (({x} : Set S).indicator 1) (ξ k))
          ∂markovChainLaw (Measure.dirac y) κ
        ≤ ∫⁻ ξ, (∑' k : ℕ, if ξ k = x then (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹ else 0)
            ∂markovChainLaw (Measure.dirac y) κ := by
          refine lintegral_mono fun ξ ↦ tsum_le_tsum fun k ↦ ?_
          rw [hrew_eq]; split_ifs
          · calc (∏ i ∈ Finset.range k, stepDiscount Q' (fun _ ↦ 0) (ξ i)) *
                  (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹
                ≤ 1 * (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹ :=
                  mul_le_mul_left (Finset.prod_le_one fun i _ ↦ hdisc_le (ξ i)) _
              _ = _ := one_mul _
          · simp
      _ = ∑' k : ℕ, (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹ *
            markovChainLaw (Measure.dirac y) κ {ξ | ξ k = x} := by
          have hind_eq : ∀ k : ℕ, (fun ξ : ℕ → S ↦
              if ξ k = x then (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹ else 0) =
              {ξ : ℕ → S | ξ k = x}.indicator
                (fun _ ↦ (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹) := fun k ↦ by
            ext ξ; by_cases h : ξ k = x <;> simp [h]
          rw [lintegral_congr fun ξ ↦ tsum_congr fun k ↦ congrFun (hind_eq k) ξ,
            lintegral_tsum (f := fun k (ξ : ℕ → S) ↦ {ξ' : ℕ → S | ξ' k = x}.indicator
              (fun _ ↦ (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹) ξ)
              fun k ↦ (measurable_const.indicator
                ((measurableSet_singleton x).preimage (measurable_pi_apply k))).aemeasurable]
          refine tsum_congr fun k ↦ ?_
          have hm_k : MeasurableSet {ξ' : ℕ → S | ξ' k = x} :=
            (measurableSet_singleton x).preimage (measurable_pi_apply k)
          rw [lintegral_indicator hm_k, lintegral_const, Measure.restrict_apply_univ]
      _ = (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹ *
            ∑' k : ℕ, ((κ ^ k) ∘ₘ Measure.dirac y) {x} := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun k ↦ by rw [Measure.markovChainLaw_setOf_apply_eq_comp]
      _ ≤ (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹ * ∑' k : ℕ, (κ ^ k) x {x} := by
          rw [Kernel.tsum_pow_comp_apply_singleton κ (Measure.dirac y) x]
          gcongr; exact mul_le_of_le_one_left bot_le prob_le_one
  let B : ℝ≥0∞ := (ENNReal.ofReal (jumpHoldingRate Q' x))⁻¹ * ∑' k : ℕ, (κ ^ k) x {x}
  have hB_top : B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hq_pos).ne') htsum_fin
  let T : ℝ := (B.toReal + 1) / π.real {x}
  have hπx_pos : 0 < π.real {x} := ENNReal.toReal_pos hπ_pos.ne' (measure_ne_top π {x})
  have hT_nn : 0 ≤ T := div_nonneg (by positivity) hπx_pos.le
  have hleft : ENNReal.ofReal T * π {x} ≤ B := by
    have hm_t : ∀ y : S, Measurable fun t : ℝ ↦ jumpTransitionKernel Q' t y {x} := fun y ↦ by
      have hfn : (fun t : ℝ ↦ jumpTransitionKernel Q' t y {x}) = fun t : ℝ ↦
          if t ≤ 0 then ({x} : Set S).indicator 1 y
          else ∑' k : ℕ, jumpStepProbENNReal Q' k t y x := by
        ext t; rcases le_or_gt t 0 with ht | ht
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h,
            jumpTransitionKernel_apply_of_nonpos Q' ht y,
            Measure.dirac_apply' _ (measurableSet_singleton x)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht),
            jumpTransitionKernel_singleton_eq_tsum_jumpStepProb Q' hnonexp ht.le y x]
      rw [hfn]
      exact Measurable.ite measurableSet_Iic measurable_const
        (Measurable.tsum fun k ↦ measurable_jumpStepProbENNReal Q' k y x)
    have hπ_sum : (∫⁻ t in Set.Ioc 0 T, ∫⁻ y, jumpTransitionKernel Q' t y {x} ∂π) =
        ∫⁻ y, (∫⁻ t in Set.Ioc 0 T, jumpTransitionKernel Q' t y {x}) ∂π := by
      have hrew : ∀ t : ℝ, (∫⁻ y, jumpTransitionKernel Q' t y {x} ∂π) =
          ∑' y : S, jumpTransitionKernel Q' t y {x} * π {y} := fun t ↦
        lintegral_countable' (μ := π) fun y ↦ jumpTransitionKernel Q' t y {x}
      simp_rw [hrew]
      rw [lintegral_tsum fun y ↦ ((hm_t y).mul_const _).aemeasurable,
        lintegral_countable' (μ := π)
          (f := fun y : S ↦ ∫⁻ t in Set.Ioc 0 T, jumpTransitionKernel Q' t y {x})]
      refine tsum_congr fun y ↦ ?_
      rw [lintegral_mul_const _ (hm_t y), mul_comm]
    calc ENNReal.ofReal T * π {x}
        = ∫⁻ _ in Set.Ioc 0 T, π {x} := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ = ∫⁻ t in Set.Ioc 0 T, ∫⁻ y, jumpTransitionKernel Q' t y {x} ∂π := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          rw [← Measure.bind_apply (measurableSet_singleton x)
            (jumpTransitionKernel Q' t).measurable.aemeasurable]
          exact congrArg (fun ν : Measure S ↦ ν {x}) (hπ t ht.1.le).symm
      _ = ∫⁻ y, (∫⁻ t in Set.Ioc 0 T, jumpTransitionKernel Q' t y {x}) ∂π := hπ_sum
      _ ≤ ∫⁻ _y, B ∂π := lintegral_mono fun y ↦
          (lintegral_mono_set (t := Set.Ici (0 : ℝ)) fun _ h ↦ le_of_lt (Set.mem_Ioc.mp h).1).trans
            (hocc y)
      _ = B := by rw [lintegral_const, measure_univ, mul_one]
  have hreal := ENNReal.toReal_mono hB_top hleft
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT_nn, ← Measure.real,
    div_mul_cancel₀ _ hπx_pos.ne'] at hreal
  linarith

/-- Any state `x` with positive stationary probability and positive holding rate under a
non-explosive conservative rate matrix `Q'` is recurrent for `embeddedJumpKernel Q'`. -/
theorem isRecurrent_embeddedJumpKernel_of_invariant (Q' : S → S → ℝ)
    [IsConservativeRateMatrix Q'] (hnonexp : IsNonExplosive Q')
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q' t).Invariant π) {x : S}
    (hπ_pos : 0 < π {x}) (hq_pos : 0 < jumpHoldingRate Q' x) :
    (embeddedJumpKernel Q').IsRecurrent x :=
  isRecurrent_embeddedJumpKernel_of_invariant_aux Q' hnonexp hπ hπ_pos hq_pos

/-- Reduction of `ctmcFirstTransitionExpectation` to an embedded discrete-time discounted
excursion sum over `embeddedJumpKernel Q`. -/
theorem ctmcFirstTransitionExpectation_eq_embedded (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hnonexp : IsNonExplosive Q) (C : Set S) {α r : S → ℝ} (hα : ∀ z, 0 ≤ α z)
    (hr : ∀ z, 0 ≤ r z) (x : S) :
    ctmcFirstTransitionExpectation Q C α r x =
      ∫⁻ ξ, (∑' k : ℕ, {ξ | (k : WithTop ℕ) <
          hittingAfter (fun j (w : ℕ → S) ↦ w j) Cᶜ 0 ξ}.indicator
        (fun ξ ↦ (∏ i ∈ Finset.range k, stepDiscount Q α (ξ i)) * stepReward Q α r (ξ k)) ξ)
        ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) := by
  have hτ_meas : ∀ k : ℕ, MeasurableSet {ξ : ℕ → S |
      (k : WithTop ℕ) < hittingAfter (fun j (w : ℕ → S) ↦ w j) Cᶜ 0 ξ} := fun k ↦
    Filtration.le _ k _ ((Filtration.adapted_piLE.isStoppingTime_hittingAfter
      MeasurableSet.of_discrete).measurableSet_gt k)
  rw [ctmcFirstTransitionExpectation_def]
  have hae : ∀ᵐ ω ∂jumpSampleLaw Q x,
      (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ctmcExitTime Q C x ω},
        ENNReal.ofReal (Real.exp (- ∫ u in Set.Ioc 0 s, α (jumpProcessState Q x ω u)) *
          r (jumpProcessState Q x ω s))) =
      ∫⁻ s in {s : ℝ | 0 ≤ s ∧
          ENNReal.ofReal s < epochAt Q (hittingAfter (fun j (w : ℕ → S) ↦ w j) Cᶜ 0) ω},
        ENNReal.ofReal (Real.exp (- ∫ u in Set.Ioc 0 s, α (jumpProcessState Q x ω u)) *
          r (jumpProcessState Q x ω s)) := by
    filter_upwards [isNonExplosive_iff.mp hnonexp x, ae_jumpSampleLaw_clock_pos Q x] with ω hζ hpos
    rw [ctmcExitTime_eq_of_nonExplosive Q C x hζ hpos]; rfl
  rw [lintegral_congr_ae hae]
  exact lintegral_discounted_before_epochAt Q hnonexp hτ_meas hα hr x

/-- On `[Nontrivial S]`, the holding-rate weighted stationary measure coincides with the invariant
excursion measure of `embeddedJumpKernel Q`. -/
theorem withDensity_jumpHoldingRate_eq_smul_excursionMeasure [Nontrivial S] (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q)
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q)]
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π) (x : S) :
    π.withDensity (fun z ↦ ENNReal.ofReal (jumpHoldingRate Q z)) =
      (π {x} * ENNReal.ofReal (jumpHoldingRate Q x)) •
        (embeddedJumpKernel Q).excursionMeasure x := by
  classical
  set κ := embeddedJumpKernel Q
  set μ := π.withDensity fun z ↦ ENNReal.ofReal (jumpHoldingRate Q z)
  have hμ_apply : ∀ z : S, μ {z} = π {z} * ENNReal.ofReal (jumpHoldingRate Q z) := fun z ↦ by
    rw [withDensity_apply _ (measurableSet_singleton z), lintegral_singleton, mul_comm]
  have hμ_inv : κ.Invariant μ :=
    invariant_embeddedJumpKernel_withDensity_jumpHoldingRate Q hnonexp hπ
  have hirr_1 : Kernel.IsIrreducible Measure.count (jumpTransitionKernel Q 1) :=
    isIrreducible_jumpTransitionKernel_of_embedded Q zero_lt_one
  have hx_rec : κ.IsRecurrent x := isRecurrent_embeddedJumpKernel_of_invariant Q hnonexp hπ
    (@Kernel.Invariant.apply_singleton_pos_of_isIrreducible _ _ _ (jumpTransitionKernel Q 1) _
      hirr_1 π _ (hπ 1 zero_le_one) x)
    (jumpHoldingRate_pos_of_isIrreducible Q x)
  set μ₀ : Measure S := μ {x} • κ.excursionMeasure x
  have hμ₀_inv : κ.Invariant μ₀ := by
    rw [Kernel.Invariant, Measure.comp_smul, hx_rec.invariant_excursionMeasure]
  have hle : ∀ y : S, μ₀ {y} ≤ μ {y} :=
    fun y ↦ Kernel.smul_excursionMeasure_le_of_invariant hμ_inv x {y}
  rw [← hμ_apply x]
  refine Measure.ext_iff_singleton.mpr fun y₀ ↦ ?_
  by_contra hne
  have hlt : μ₀ {y₀} < μ {y₀} := lt_of_le_of_ne (hle y₀) (Ne.symm hne)
  obtain ⟨r, hr⟩ := (Kernel.reaches_def y₀ x).mp
    (Kernel.isIrreducible_count_iff_forall_reaches.mp
      ‹Kernel.IsIrreducible Measure.count κ› y₀ x)
  have hmul_lt : μ₀ {y₀} * (κ ^ r) y₀ {x} < μ {y₀} * (κ ^ r) y₀ {x} := by
    rw [mul_comm (μ₀ {y₀}), mul_comm (μ {y₀})]
    exact ENNReal.mul_lt_mul_right hr.ne' (measure_ne_top _ _) hlt
  have hsum_μ₀ : ∑' y : S, μ₀ {y} * (κ ^ r) y {x} = μ {x} := by
    rw [Kernel.invariant_iff_singleton.mp (hμ₀_inv.pow r) x]; simp [μ₀]
  have hsum_μ : ∑' y : S, μ {y} * (κ ^ r) y {x} = μ {x} :=
    Kernel.invariant_iff_singleton.mp (hμ_inv.pow r) x
  have hμx_top : μ {x} ≠ ⊤ := by
    rw [hμ_apply]; exact ENNReal.mul_ne_top (measure_ne_top π {x}) ENNReal.ofReal_ne_top
  have htail_ne_top : (∑' y : S, if y = y₀ then 0 else μ₀ {y} * (κ ^ r) y {x}) ≠ ∞ :=
    ne_top_of_le_ne_top (hsum_μ₀ ▸ hμx_top) (tsum_le_tsum fun y ↦ by split_ifs <;> simp)
  have hstrict : ∑' y : S, μ₀ {y} * (κ ^ r) y {x} < ∑' y : S, μ {y} * (κ ^ r) y {x} := by
    rw [tsum_eq_add_tsum_ite y₀, tsum_eq_add_tsum_ite (f := fun y ↦ μ {y} * _) y₀]
    exact ENNReal.add_lt_add_of_lt_of_le htail_ne_top hmul_lt
      (tsum_le_tsum fun y ↦ by split_ifs; exacts [le_rfl, mul_le_mul_left (hle y) _])
  rw [hsum_μ₀, hsum_μ] at hstrict; exact lt_irrefl _ hstrict

/-- General continuous-time regenerative excursion integral identity on `[Nontrivial S]`. -/
theorem lintegral_ctmcCycle_ofReal_eq [Nontrivial S] (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hnonexp : IsNonExplosive Q) [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q)]
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π) (x : S) (w : S → ℝ) :
    ∫⁻ ω, (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ctmcReentryTime Q x ω},
        ENNReal.ofReal (w (jumpProcessState Q x ω s))) ∂jumpSampleLaw Q x =
      (π {x} * ENNReal.ofReal (jumpHoldingRate Q x))⁻¹ * ∫⁻ z, ENNReal.ofReal (w z) ∂π := by
  let wPos (z : S) : ℝ := max (w z) 0
  have hw_eq : ∀ z, ENNReal.ofReal (w z) = ENNReal.ofReal (wPos z) := fun z ↦ by
    dsimp only [wPos]; rcases le_total 0 (w z) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  simp_rw [hw_eq]
  have hrate_pos := jumpHoldingRate_pos_of_isIrreducible Q
  have hτ_meas : ∀ k : ℕ, MeasurableSet {ξ : ℕ → S |
      (k : WithTop ℕ) < hittingAfter (fun j ξ ↦ ξ j) {x} 1 ξ} := fun k ↦
    Filtration.le _ k _ ((Filtration.adapted_piLE.isStoppingTime_hittingAfter
      (measurableSet_singleton x)).measurableSet_gt k)
  have h0 := lintegral_discounted_before_epochAt Q hnonexp hτ_meas
    (α := fun _ ↦ 0) (r := wPos) (fun _ ↦ le_rfl) (fun _ ↦ le_max_right _ _) x
  simp only [integral_zero, neg_zero, Real.exp_zero, one_mul, epochAt] at h0
  change ∫⁻ ω, (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s <
      match hittingAfter (fun k (ξ : ℕ → S) ↦ ξ k) {x} 1 ω.1 with
      | ⊤ => ⊤ | (m : ℕ) => jumpSampleEpoch Q ω m},
      ENNReal.ofReal (wPos (jumpProcessState Q x ω s))) ∂jumpSampleLaw Q x = _
  rw [h0]
  have hdisc1 : ∀ z : S, stepDiscount Q (fun _ ↦ 0) z = 1 := fun z ↦ by
    dsimp only [stepDiscount]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hrate_pos z)), add_zero,
      div_self (hrate_pos z).ne', ENNReal.ofReal_one]
  have hrew1 : ∀ z : S, stepReward Q (fun _ ↦ 0) wPos z =
      ENNReal.ofReal (wPos z) / ENNReal.ofReal (jumpHoldingRate Q z) := fun z ↦ by
    rw [stepReward_of_pos (hrate_pos z) le_rfl (le_max_right _ _), add_zero,
      ENNReal.ofReal_div_of_pos (hrate_pos z)]
  simp_rw [hdisc1, Finset.prod_const_one, one_mul, hrew1]
  rw [← Kernel.lintegral_excursionMeasure (embeddedJumpKernel Q) x
    (f := fun y ↦ ENNReal.ofReal (wPos y) / ENNReal.ofReal (jumpHoldingRate Q y))
    (measurable_of_countable _)]
  have hmeas_eq := withDensity_jumpHoldingRate_eq_smul_excursionMeasure Q hnonexp hπ x
  have : Kernel.IsIrreducible Measure.count (jumpTransitionKernel Q 1) :=
    isIrreducible_jumpTransitionKernel_of_embedded Q zero_lt_one
  have hc_pos : 0 < π {x} * ENNReal.ofReal (jumpHoldingRate Q x) :=
    ENNReal.mul_pos ((hπ 1 zero_le_one).apply_singleton_pos_of_isIrreducible x).ne'
      (ENNReal.ofReal_pos.mpr (hrate_pos x)).ne'
  have hc_top : π {x} * ENNReal.ofReal (jumpHoldingRate Q x) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top π {x}) ENNReal.ofReal_ne_top
  have hmul : (π {x} * ENNReal.ofReal (jumpHoldingRate Q x)) *
      (∫⁻ y, ENNReal.ofReal (wPos y) / ENNReal.ofReal (jumpHoldingRate Q y)
        ∂(embeddedJumpKernel Q).excursionMeasure x) = ∫⁻ z, ENNReal.ofReal (wPos z) ∂π := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmeas_eq,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
        (measurable_of_countable _)]
    refine lintegral_congr fun z ↦ ?_
    simp only [Pi.mul_apply, div_eq_mul_inv]
    rw [mul_comm (ENNReal.ofReal (jumpHoldingRate Q z)), mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hrate_pos z)).ne' ENNReal.ofReal_ne_top,
      mul_one]
  rw [← hmul, ← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_top, one_mul]

/-- Continuous-time Kac formula for the mean first re-entry time. -/
theorem lintegral_ctmcReentryTime_eq [Nontrivial S] (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hnonexp : IsNonExplosive Q) [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q)]
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π) (x : S) :
    ∫⁻ ω, ctmcReentryTime Q x ω ∂jumpSampleLaw Q x =
        (π {x} * ENNReal.ofReal (jumpHoldingRate Q x))⁻¹ ∧
      (∫⁻ ω, ctmcReentryTime Q x ω ∂jumpSampleLaw Q x).toReal =
        (π.real {x} * jumpHoldingRate Q x)⁻¹ := by
  have h1 := lintegral_ctmcCycle_ofReal_eq Q hnonexp hπ x (fun _ ↦ 1)
  simp only [ENNReal.ofReal_one, lintegral_const, Measure.restrict_apply_univ, measure_univ,
    one_mul, mul_one] at h1
  have hlhs : ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ctmcReentryTime Q x ω}
      ∂jumpSampleLaw Q x = ∫⁻ ω, ctmcReentryTime Q x ω ∂jumpSampleLaw Q x :=
    lintegral_congr fun ω ↦ by
      rcases eq_or_ne (ctmcReentryTime Q x ω) ⊤ with htop | hfin
      · rw [htop, show {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ⊤} = Set.Ici 0 by
          ext s; simp [ENNReal.ofReal_lt_top], Real.volume_Ici]
      · rw [show {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ctmcReentryTime Q x ω} =
            Set.Ico 0 (ctmcReentryTime Q x ω).toReal by
          ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
          exact ⟨fun ⟨hs, hlt⟩ ↦ ⟨hs, (ENNReal.ofReal_lt_iff_lt_toReal hs hfin).mp hlt⟩,
            fun ⟨hs, hlt⟩ ↦ ⟨hs, (ENNReal.ofReal_lt_iff_lt_toReal hs hfin).mpr hlt⟩⟩,
          Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal hfin]
  rw [hlhs] at h1
  refine ⟨h1, ?_⟩
  rw [h1, ENNReal.toReal_inv, ENNReal.toReal_mul, Measure.real,
    ENNReal.toReal_ofReal (jumpHoldingRate_nonneg Q x)]

/-- Continuous-time regenerative cycle ratio identity in `ℝ≥0∞`. -/
theorem ctmcCycleRatio_eq [Nontrivial S] (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hnonexp : IsNonExplosive Q) [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q)]
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π) (x : S) (w : S → ℝ) :
    ∫⁻ z, ENNReal.ofReal (w z) ∂π =
      (∫⁻ ω, (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ctmcReentryTime Q x ω},
          ENNReal.ofReal (w (jumpProcessState Q x ω s))) ∂jumpSampleLaw Q x) /
        ∫⁻ ω, ctmcReentryTime Q x ω ∂jumpSampleLaw Q x := by
  have hrate_pos := jumpHoldingRate_pos_of_isIrreducible Q
  have : Kernel.IsIrreducible Measure.count (jumpTransitionKernel Q 1) :=
    isIrreducible_jumpTransitionKernel_of_embedded Q zero_lt_one
  have hc_pos : 0 < π {x} * ENNReal.ofReal (jumpHoldingRate Q x) :=
    ENNReal.mul_pos ((hπ 1 zero_le_one).apply_singleton_pos_of_isIrreducible x).ne'
      (ENNReal.ofReal_pos.mpr (hrate_pos x)).ne'
  have hc_top : π {x} * ENNReal.ofReal (jumpHoldingRate Q x) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top π {x}) ENNReal.ofReal_ne_top
  rw [lintegral_ctmcCycle_ofReal_eq Q hnonexp hπ x w,
    (lintegral_ctmcReentryTime_eq Q hnonexp hπ x).1, div_eq_mul_inv, inv_inv,
    mul_comm _ (π {x} * _), ← mul_assoc, ENNReal.mul_inv_cancel hc_pos.ne' hc_top, one_mul]

/-- Real-valued continuous-time regenerative cycle ratio identity. -/
theorem ctmcCycleRatio_real_eq [Nontrivial S] (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hnonexp : IsNonExplosive Q) [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q)]
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π) (x : S)
    {w : S → ℝ} (hw_nn : ∀ z : S, 0 ≤ w z) (hw_sum : Summable fun z : S ↦ π.real {z} * w z) :
    (∑' z : S, π.real {z} * w z) =
      (∫⁻ ω, (∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ctmcReentryTime Q x ω},
          ENNReal.ofReal (w (jumpProcessState Q x ω s))) ∂jumpSampleLaw Q x).toReal /
        (∫⁻ ω, ctmcReentryTime Q x ω ∂jumpSampleLaw Q x).toReal := by
  have hlhs : (∫⁻ z, ENNReal.ofReal (w z) ∂π).toReal = ∑' z : S, π.real {z} * w z := by
    rw [lintegral_countable' fun z ↦ ENNReal.ofReal (w z)]
    have htsum_lt : (∑' z : S, ENNReal.ofReal (w z) * π {z}) ≠ ⊤ := by
      simp_rw [show ∀ z : S, ENNReal.ofReal (w z) * π {z} = ENNReal.ofReal (π.real {z} * w z)
        from fun z ↦ by rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm],
        ← ENNReal.ofReal_tsum_of_nonneg (fun z ↦ mul_nonneg measureReal_nonneg (hw_nn z)) hw_sum]
      exact ENNReal.ofReal_ne_top
    rw [ENNReal.tsum_toReal_eq fun z ↦ ne_top_of_tsum_ne_top htsum_lt z]
    exact tsum_congr fun z ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw_nn z), Measure.real, mul_comm]
  rw [← hlhs, ctmcCycleRatio_eq Q hnonexp hπ x w, ENNReal.toReal_div]

/-- Sharp normalized continuous-time excursion occupation identity. -/
theorem lintegral_indicator_ctmcReentryTime_eq [Nontrivial S] (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q)
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q)]
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π) (x y : S) :
    ∫⁻ ω, (∫⁻ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ctmcReentryTime Q x ω},
        ({y} : Set S).indicator 1 (jumpProcessState Q x ω t)) ∂jumpSampleLaw Q x =
      π {y} / (π {x} * ENNReal.ofReal (jumpHoldingRate Q x)) := by
  have hind : ∀ z : S, (({y} : Set S).indicator (1 : S → ℝ≥0∞) z) =
      ENNReal.ofReal (({y} : Set S).indicator (1 : S → ℝ) z) := fun z ↦ by
    by_cases hz : z = y <;> simp [hz]
  simp_rw [hind]; rw [lintegral_ctmcCycle_ofReal_eq Q hnonexp hπ x (({y} : Set S).indicator 1)]
  simp_rw [← hind]
  rw [lintegral_indicator_one (measurableSet_singleton y), div_eq_mul_inv, mul_comm]

/-- Concrete counterexample on `Bool` (`twoStateFlipQ 1`, stationary law `twoStateFlipUniform`)
disproving the unnormalized cycle occupation formula and verifying its sharp normalized repair. -/
theorem twoStateFlipQ_erratum_unnormalized_cycle :
    (∫⁻ ω, (∫⁻ t in {t : ℝ | 0 ≤ t ∧
          ENNReal.ofReal t < ctmcReentryTime (twoStateFlipQ 1) true ω},
        ({true} : Set Bool).indicator 1 (jumpProcessState (twoStateFlipQ 1) true ω t))
        ∂jumpSampleLaw (twoStateFlipQ 1) true) = 1 ∧
      twoStateFlipUniform {true} = 1 / 2 ∧
      (∫⁻ ω, (∫⁻ t in {t : ℝ | 0 ≤ t ∧
            ENNReal.ofReal t < ctmcReentryTime (twoStateFlipQ 1) true ω},
          ({true} : Set Bool).indicator 1 (jumpProcessState (twoStateFlipQ 1) true ω t))
          ∂jumpSampleLaw (twoStateFlipQ 1) true) ≠ twoStateFlipUniform {true} ∧
      (∫⁻ ω, ctmcReentryTime (twoStateFlipQ 1) true ω
          ∂jumpSampleLaw (twoStateFlipQ 1) true) = 2 ∧
      (1 : ℝ) / 2 = twoStateFlipUniform.real {true} := by
  have := isConservativeRateMatrix_twoStateFlipQ (r := 1) zero_le_one
  have := isIrreducible_embeddedJumpKernel_twoStateFlipQ (r := 1) zero_lt_one
  have hnonexp := isNonExplosive_twoStateFlipQ (r := 1) zero_le_one
  have hinv : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel (twoStateFlipQ 1) t).Invariant
      twoStateFlipUniform := fun _ ht ↦
    invariant_jumpTransitionKernel_twoStateFlipQ_uniform zero_le_one ht
  have hπ_true : twoStateFlipUniform {true} = 1 / 2 := by
    rw [twoStateFlipUniform_apply, Measure.count_singleton, mul_one]
  have hrate_true : jumpHoldingRate (twoStateFlipQ 1) true = 1 := by
    simp [jumpHoldingRate_def, twoStateFlipQ_apply]
  have hocc := lintegral_indicator_ctmcReentryTime_eq (twoStateFlipQ 1) hnonexp hinv true true
  rw [hπ_true, hrate_true, ENNReal.ofReal_one, mul_one,
    ENNReal.div_self (by norm_num) (by finiteness)] at hocc
  have hmean := (lintegral_ctmcReentryTime_eq (twoStateFlipQ 1) hnonexp hinv true).1
  rw [hπ_true, hrate_true, ENNReal.ofReal_one, mul_one, one_div, inv_inv] at hmean
  refine ⟨hocc, hπ_true, ?_, hmean, ?_⟩
  · rw [hocc, hπ_true]; intro h; have h' := congrArg ENNReal.toReal h; norm_num at h'
  · rw [Measure.real, hπ_true]; norm_num

end ClockIntegrationAndCycleRatio

end Papers.arxiv_2505_03168
