module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrashekar Muniyappa, Kendall Willets,
   Sriraman Krishnamoorthy, "Real-Time Device Reach Forecasting Using HLL and MinHash Data
   Sketches", arXiv:2502.14785, https://arxiv.org/abs/2502.14785, DOI:
   https://doi.org/10.1109/ISCMI51676.2020.9311573. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14785.Targeting
public import Papers.arxiv_2502_14785.HyperLogLog
public import Papers.arxiv_2502_14785.MinHashMultilevel
public import CslibFrontier.Probability.IID
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbiasedness, Hoeffding Concentration, and End-to-End Device Reach Accuracy Bounds

Proves exact unbiasedness and exponential Hoeffding concentration for the `k`-bin multilevel
MinHash Jaccard estimator (`jaccardRatio`) and the combined HLL + MinHash estimator
`DeviceReach = JaccardRatio * HLLCardinality` (Sections III.B and IV, `paper.tex`)
from "Real-Time Device Reach Forecasting Using HLL and MinHash Data Sketches" (`arXiv:2502.14785`),
together with an unconditional non-degenerate joint-hypothesis witness.

## Main definitions

* `Papers.arxiv_2502_14785.mhMatchInd`: single-bin `{0, 1}` match indicator for multilevel
  MinHash intersection.

## Main results

* `Papers.arxiv_2502_14785.expect_jaccardRatio_eq_multiJaccard`: exact unbiasedness of `k`-bin
  `jaccardRatio` for `multiJaccard` under `k` i.i.d. uniform permutations.
* `Papers.arxiv_2502_14785.expect_deviceReachEst_eq_card_inf'`: exact unbiasedness of the
  multilevel Device Reach estimator when paired with the union cardinality `|⋃ Sᵢ|`.
* `Papers.arxiv_2502_14785.prob_abs_jaccardRatio_sub_multiJaccard_ge_le`: Hoeffding tail bound
  `Pr[|jaccardRatio - multiJaccard| ≥ ε] ≤ 2 * exp (-2 * k * ε^2)`.
* `Papers.arxiv_2502_14785.prob_deviceReachEst_abs_error_ge_le` and
  `prob_relativeError_deviceReachEst_ge_le`: end-to-end probabilistic absolute and percentage
  relative error bounds for `DeviceReach = JaccardRatio * HLLCardinality`.
* `Papers.arxiv_2502_14785.prob_cnf_deviceReachEst_abs_error_ge_le`: end-to-end accuracy bound
  for CNF multilevel queries combining `mhAgg` within dimensions and `mhInterFamilySig` across
  dimensions.
* `Papers.arxiv_2502_14785.nonvacuity_deviceReach_system`: unconditional non-degenerate
  intended-domain witness inhabiting the full targeting, HLL, MinHash, and concentration pipeline.
-/

public section

namespace Papers.arxiv_2502_14785

open Cslib.Probability

section UnbiasednessAndConcentration

variable {ι α : Type*} [LinearOrder α]

/-- Single-bin `{0, 1}` match indicator for the multilevel intermediate intersection signature of
family `S` under permutation `σ`. -/
noncomputable def mhMatchInd (I : Finset ι) (hI : I.Nonempty) (S : ι → Finset α)
    (σ : Equiv.Perm α) : ℝ := by
  classical
  exact if mhInterFamilyBin I hI (fun i => Cslib.Probability.minHash σ (S i)) ≠ ⊤
    then 1 else 0

/-- `mhMatchInd` takes values in `[0, 1]`. -/
theorem mhMatchInd_mem_Icc (I : Finset ι) (hI : I.Nonempty) (S : ι → Finset α)
    (σ : Equiv.Perm α) :
    mhMatchInd I hI S σ ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [mhMatchInd]
  split_ifs <;> simp

/-- `jaccardRatio` on a `k`-bin multilevel intersection signature equals the empirical average of
the per-bin match indicators `mhMatchInd`. -/
theorem jaccardRatio_mhInterFamilySig_eq_avg {k : ℕ} (I : Finset ι) (hI : I.Nonempty)
    (S : ι → Finset α) (σs : Fin k → Equiv.Perm α) :
    jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) =
      (∑ j : Fin k, mhMatchInd I hI S (σs j)) / (k : ℝ) := by
  classical
  rw [jaccardRatio_eq_avg_ite]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mhInterFamilySig_apply, minHashSig_apply, mhMatchInd]

variable [Fintype α]

/-- Expected single-bin match indicator under a uniformly random permutation equals
`multiJaccard I hI S`. -/
theorem sum_uniform_mhMatchInd_eq_multiJaccard {I : Finset ι} (hI : I.Nonempty)
    (S : ι → Finset α) (hU : (I.biUnion S).Nonempty) :
    ∑ σ : Equiv.Perm α,
        ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)) σ).toReal * mhMatchInd I hI S σ =
      (multiJaccard I hI S : ℝ) := by
  classical
  have hprob := prob_mhInterFamilyBin_ne_top hI S hU
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hprob
  rw [← hprob]
  have hsum :
      ∑ σ : Equiv.Perm α,
          ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)) σ).toReal * mhMatchInd I hI S σ =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α =>
            mhInterFamilyBin I hI (fun i => Cslib.Probability.minHash σ (S i)) ≠ ⊤),
          ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)) σ).toReal := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [mhMatchInd]
  rw [hsum]
  have hconst : ∀ σ : Equiv.Perm α,
      ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)) σ).toReal =
        (Fintype.card (Equiv.Perm α) : ℝ)⁻¹ := by
    intro σ
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  simp only [hconst, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rfl

/-- **Exact Unbiasedness of `jaccardRatio`**: under `k > 0` i.i.d. uniformly random permutations,
the expected `k`-bin Jaccard ratio of the multilevel intermediate intersection signature equals
`multiJaccard I hI S`. -/
theorem expect_jaccardRatio_eq_multiJaccard {k : ℕ} (hk : 0 < k) {I : Finset ι} (hI : I.Nonempty)
    (S : ι → Finset α) (hU : (I.biUnion S).Nonempty) :
    ∑ σs : Fin k → Equiv.Perm α,
        (PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k σs).toReal *
          jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) =
      (multiJaccard I hI S : ℝ) := by
  let u := Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)
  let μ := Cslib.Probability.PMF.iid u k
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hterm : ∀ j : Fin k,
      ∑ σs : Fin k → Equiv.Perm α, (μ σs).toReal * mhMatchInd I hI S (σs j) =
        (multiJaccard I hI S : ℝ) := by
    intro j
    have hmap := Cslib.Probability.PMF.sum_map_mul μ (fun σs : Fin k → Equiv.Perm α => σs j)
      (mhMatchInd I hI S)
    have hproj : μ.map (fun σs : Fin k → Equiv.Perm α => σs j) = u := by
      dsimp only [μ]
      rw [← Cslib.Probability.PMF.piFin_const]
      exact Cslib.Probability.PMF.piFin_map_eval (fun _ : Fin k => u) j
    rw [hproj] at hmap
    rw [← hmap]
    exact sum_uniform_mhMatchInd_eq_multiJaccard hI S hU
  calc
    ∑ σs : Fin k → Equiv.Perm α,
        (μ σs).toReal * jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i)))
      = ∑ σs : Fin k → Equiv.Perm α,
          (∑ j : Fin k, (μ σs).toReal * mhMatchInd I hI S (σs j)) / (k : ℝ) := by
        refine Finset.sum_congr rfl fun σs _ => ?_
        rw [jaccardRatio_mhInterFamilySig_eq_avg, mul_div_assoc', Finset.mul_sum]
    _ = (∑ σs : Fin k → Equiv.Perm α,
          ∑ j : Fin k, (μ σs).toReal * mhMatchInd I hI S (σs j)) / (k : ℝ) := by
        rw [Finset.sum_div]
    _ = (∑ j : Fin k,
          ∑ σs : Fin k → Equiv.Perm α, (μ σs).toReal * mhMatchInd I hI S (σs j)) / (k : ℝ) := by
        rw [Finset.sum_comm]
    _ = (∑ _j : Fin k, (multiJaccard I hI S : ℝ)) / (k : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun j _ => hterm j
    _ = (multiJaccard I hI S : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hkR]

/-- **Exact Unbiasedness of the Multilevel Device Reach Estimator**: multiplying `jaccardRatio`
by the union cardinality `|⋃_{i ∈ I} Sᵢ|` yields an unbiased estimator of `|⋂_{i ∈ I} Sᵢ|`. -/
theorem expect_deviceReachEst_eq_card_inf' {k : ℕ} (hk : 0 < k) {I : Finset ι} (hI : I.Nonempty)
    (S : ι → Finset α) (hU : (I.biUnion S).Nonempty) :
    ∑ σs : Fin k → Equiv.Perm α,
        (PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k σs).toReal *
          (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) *
            ((I.biUnion S).card : ℝ)) =
      ((I.inf' hI S).card : ℝ) := by
  have hmul :
      ∑ σs : Fin k → Equiv.Perm α,
          (PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k σs).toReal *
            (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) *
              ((I.biUnion S).card : ℝ)) =
        (∑ σs : Fin k → Equiv.Perm α,
          (PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k σs).toReal *
            jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i)))) *
          ((I.biUnion S).card : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σs _ => by ring
  rw [hmul, expect_jaccardRatio_eq_multiJaccard hk hI S hU]
  have hid : ((I.inf' hI S).card : ℚ) = multiJaccard I hI S * (I.biUnion S).card :=
    card_inf'_eq_multiJaccard_mul_card_biUnion I hI S
  exact_mod_cast hid.symm

/-- **Hoeffding Concentration for `k`-Bin Multilevel `jaccardRatio`**: for any `k > 0` and
`ε ≥ 0`, the `k`-bin Jaccard ratio deviates from `multiJaccard I hI S` by at least `ε` with
probability at most `2 * exp (-2 * k * ε^2)`. -/
theorem prob_abs_jaccardRatio_sub_multiJaccard_ge_le {k : ℕ} (hk : 0 < k)
    {I : Finset ι} (hI : I.Nonempty) (S : ι → Finset α) (hU : (I.biUnion S).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k).toOuterMeasure
      {σs : Fin k → Equiv.Perm α |
        ε ≤ |jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) -
          (multiJaccard I hI S : ℝ)|}).toReal ≤
      2 * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
  let u := Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)
  have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (p := fun _ : Fin k => u)
    (score := fun _ : Fin k => mhMatchInd I hI S)
    (fun _ σ _ => mhMatchInd_mem_Icc I hI S σ) hε
  have hmean :
      ∑ _j : Fin k, ∑ σ : Equiv.Perm α, (u σ).toReal * mhMatchInd I hI S σ =
        (k : ℝ) * (multiJaccard I hI S : ℝ) := by
    simp only [u, sum_uniform_mhMatchInd_eq_multiJaccard hI S hU, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hevent :
      {σs : Fin k → Equiv.Perm α |
        ε ≤ |jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) -
          (multiJaccard I hI S : ℝ)|} =
      {σs : Fin k → Equiv.Perm α |
        (Fintype.card (Fin k) : ℝ) * ε ≤
          |(∑ j : Fin k, mhMatchInd I hI S (σs j)) -
            ∑ _j : Fin k, ∑ σ : Equiv.Perm α, (u σ).toReal * mhMatchInd I hI S σ|} := by
    ext σs
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, hmean, jaccardRatio_mhInterFamilySig_eq_avg]
    have hscale :
        (∑ j : Fin k, mhMatchInd I hI S (σs j)) - (k : ℝ) * (multiJaccard I hI S : ℝ) =
          (k : ℝ) * ((∑ j : Fin k, mhMatchInd I hI S (σs j)) / (k : ℝ) -
            (multiJaccard I hI S : ℝ)) := by
      field_simp
    rw [hscale, abs_mul, abs_of_pos hkpos]
    exact (mul_le_mul_iff_right₀ hkpos).symm
  rw [Cslib.Probability.PMF.iid_eq_pi, hevent]
  simpa [Fintype.card_fin] using hhoeff

/-- **End-to-End Absolute Error Concentration for `DeviceReach = JaccardRatio * HLLCardinality`**:
if an HLL cardinality estimate `Hhat` satisfies `|Hhat - |⋃ Sᵢ|| ≤ η * |⋃ Sᵢ|`, then with
probability at least `1 - 2 * exp (-2 * k * ε^2)`, the multilevel sketch estimate satisfies
`|jaccardRatio * Hhat - |⋂ Sᵢ|| ≤ (ε + η) * |⋃ Sᵢ|`. -/
theorem prob_deviceReachEst_abs_error_ge_le {k : ℕ} (hk : 0 < k)
    {I : Finset ι} (hI : I.Nonempty) (S : ι → Finset α) (hU : (I.biUnion S).Nonempty)
    {Hhat ε η : ℝ} (hε : 0 ≤ ε)
    (hH : |Hhat - ((I.biUnion S).card : ℝ)| ≤ η * ((I.biUnion S).card : ℝ)) :
    ((PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k).toOuterMeasure
      {σs : Fin k → Equiv.Perm α |
        (ε + η) * ((I.biUnion S).card : ℝ) <
          |jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) * Hhat -
            ((I.inf' hI S).card : ℝ)|}).toReal ≤
      2 * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
  let μ := PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k
  have hsub :
      {σs : Fin k → Equiv.Perm α |
        (ε + η) * ((I.biUnion S).card : ℝ) <
          |jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) * Hhat -
            ((I.inf' hI S).card : ℝ)|} ⊆
      {σs : Fin k → Equiv.Perm α |
        ε ≤ |jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) -
          (multiJaccard I hI S : ℝ)|} := by
    intro σs hbad
    simp only [Set.mem_ofPred_eq] at hbad ⊢
    by_contra hlt
    push Not at hlt
    have hreach : ((I.inf' hI S).card : ℝ) =
        (multiJaccard I hI S : ℝ) * ((I.biUnion S).card : ℝ) := by
      exact_mod_cast card_inf'_eq_multiJaccard_mul_card_biUnion I hI S
    have hbound := abs_deviceReachEst_sub_le (Nat.cast_nonneg (I.biUnion S).card)
      (jaccardRatio_nonneg _) (jaccardRatio_le_one _) hlt.le hH
    rw [← hreach] at hbound
    linarith
  have hmono :
      (μ.toOuterMeasure {σs |
          (ε + η) * ((I.biUnion S).card : ℝ) <
            |jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) * Hhat -
              ((I.inf' hI S).card : ℝ)|}).toReal ≤
      (μ.toOuterMeasure {σs |
          ε ≤ |jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) -
            (multiJaccard I hI S : ℝ)|}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (μ.toOuterMeasure.mono hsub)
  exact hmono.trans (prob_abs_jaccardRatio_sub_multiJaccard_ge_le hk hI S hU hε)

/-- **End-to-End Percentage Relative Error Concentration** (Sections III.B and IV,
`paper.tex`): when the true intersection `⋂ Sᵢ` is nonempty and the HLL union cardinality
estimate has relative error at most `η`, the percentage relative error of
`DeviceReach = JaccardRatio * HLLCardinality` exceeds `((ε + η) / multiJaccard) * 100` with
probability at most `2 * exp (-2 * k * ε^2)`. -/
theorem prob_relativeError_deviceReachEst_ge_le {k : ℕ} (hk : 0 < k)
    {I : Finset ι} (hI : I.Nonempty) (S : ι → Finset α) (hInter : (I.inf' hI S).Nonempty)
    {Hhat ε η : ℝ} (hε : 0 ≤ ε)
    (hH : |Hhat - ((I.biUnion S).card : ℝ)| ≤ η * ((I.biUnion S).card : ℝ)) :
    ((PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k).toOuterMeasure
      {σs : Fin k → Equiv.Perm α |
        ((ε + η) / (multiJaccard I hI S : ℝ)) * 100 <
          relativeError ((I.inf' hI S).card : ℝ)
            (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) * Hhat)}).toReal ≤
      2 * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
  have hU : (I.biUnion S).Nonempty := hInter.mono (inf'_subset_biUnion hI S)
  have hUpos : (0 : ℝ) < ((I.biUnion S).card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hU)
  have hInterPos : (0 : ℝ) < ((I.inf' hI S).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 hInter)
  have hJpos : (0 : ℝ) < (multiJaccard I hI S : ℝ) := by
    have hdiv : (multiJaccard I hI S : ℝ) =
        ((I.inf' hI S).card : ℝ) / ((I.biUnion S).card : ℝ) := by
      rw [multiJaccard_eq_div hI hU]
      push_cast
      rfl
    rw [hdiv]
    exact div_pos hInterPos hUpos
  let μ := PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k
  have hsub :
      {σs : Fin k → Equiv.Perm α |
        ((ε + η) / (multiJaccard I hI S : ℝ)) * 100 <
          relativeError ((I.inf' hI S).card : ℝ)
            (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) * Hhat)} ⊆
      {σs : Fin k → Equiv.Perm α |
        ε ≤ |jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) -
          (multiJaccard I hI S : ℝ)|} := by
    intro σs hbad
    simp only [Set.mem_ofPred_eq] at hbad ⊢
    by_contra hlt
    push Not at hlt
    have hreach : ((I.inf' hI S).card : ℝ) =
        (multiJaccard I hI S : ℝ) * ((I.biUnion S).card : ℝ) := by
      exact_mod_cast card_inf'_eq_multiJaccard_mul_card_biUnion I hI S
    have hbound := relativeError_deviceReachEst_le hJpos hUpos
      (jaccardRatio_nonneg _) (jaccardRatio_le_one _) hlt.le hH
    rw [← hreach] at hbound
    linarith
  have hmono :
      (μ.toOuterMeasure {σs |
          ((ε + η) / (multiJaccard I hI S : ℝ)) * 100 <
            relativeError ((I.inf' hI S).card : ℝ)
              (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) *
                Hhat)}).toReal ≤
      (μ.toOuterMeasure {σs |
          ε ≤ |jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) -
            (multiJaccard I hI S : ℝ)|}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (μ.toOuterMeasure.mono hsub)
  exact hmono.trans (prob_abs_jaccardRatio_sub_multiJaccard_ge_le hk hI S hU hε)

/-- **5% Error-Threshold Sufficiency Corollary** (Abstract and Section IV, `paper.tex`):
whenever `((ε + η) / multiJaccard I hI S) * 100 ≤ 5` and `2 * exp (-2 * k * ε^2) ≤ δ`, the
combined HLL + MinHash Device Reach estimate exceeds the 5% relative error threshold with
probability at most `δ`. -/
theorem prob_relativeError_gt_five_le {k : ℕ} (hk : 0 < k)
    {I : Finset ι} (hI : I.Nonempty) (S : ι → Finset α) (hInter : (I.inf' hI S).Nonempty)
    {Hhat ε η δ : ℝ} (hε : 0 ≤ ε)
    (hH : |Hhat - ((I.biUnion S).card : ℝ)| ≤ η * ((I.biUnion S).card : ℝ))
    (hfive : ((ε + η) / (multiJaccard I hI S : ℝ)) * 100 ≤ 5)
    (hδ : 2 * Real.exp (-2 * (k : ℝ) * ε ^ 2) ≤ δ) :
    ((PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k).toOuterMeasure
      {σs : Fin k → Equiv.Perm α |
        (5 : ℝ) <
          relativeError ((I.inf' hI S).card : ℝ)
            (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) *
              Hhat)}).toReal ≤
      δ := by
  let μ := PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k
  have hsub :
      {σs : Fin k → Equiv.Perm α |
        (5 : ℝ) <
          relativeError ((I.inf' hI S).card : ℝ)
            (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) * Hhat)} ⊆
      {σs : Fin k → Equiv.Perm α |
        ((ε + η) / (multiJaccard I hI S : ℝ)) * 100 <
          relativeError ((I.inf' hI S).card : ℝ)
            (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) * Hhat)} := by
    intro σs hgt
    simp only [Set.mem_ofPred_eq] at hgt ⊢
    exact hfive.trans_lt hgt
  have hmono :
      (μ.toOuterMeasure {σs |
          (5 : ℝ) <
            relativeError ((I.inf' hI S).card : ℝ)
              (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) *
                Hhat)}).toReal ≤
      (μ.toOuterMeasure {σs |
          ((ε + η) / (multiJaccard I hI S : ℝ)) * 100 <
            relativeError ((I.inf' hI S).card : ℝ)
              (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) *
                Hhat)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (μ.toOuterMeasure.mono hsub)
  exact hmono.trans ((prob_relativeError_deviceReachEst_ge_le hk hI S hInter hε hH).trans hδ)

/-- **Coupled HLL + Multilevel MinHash Device Reach Theorem** (Section III.B, `paper.tex`):
combining the actual aggregated HyperLogLog sketch `hllRawEst alphaM (fun r ↦ I.sup (hllSketch))`
with the `k`-bin multilevel MinHash ratio `jaccardRatio (mhInterFamilySig ...)` gives an explicit
exponential tail bound on the percentage relative error of `DeviceReach`. -/
theorem prob_hllMinHash_deviceReach_relativeError_ge_le {k : ℕ} (hk : 0 < k)
    (cfg : HllConfig α) (alphaM : ℝ)
    {I : Finset ι} (hI : I.Nonempty) (S : ι → Finset α) (hInter : (I.inf' hI S).Nonempty)
    {ε η : ℝ} (hε : 0 ≤ ε)
    (hHll :
      |hllRawEst alphaM (hllSketch cfg (I.biUnion S)) - ((I.biUnion S).card : ℝ)| ≤
        η * ((I.biUnion S).card : ℝ)) :
    ((PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k).toOuterMeasure
      {σs : Fin k → Equiv.Perm α |
        ((ε + η) / (multiJaccard I hI S : ℝ)) * 100 <
          relativeError ((I.inf' hI S).card : ℝ)
            (jaccardRatio (mhInterFamilySig I hI (fun i => minHashSig σs (S i))) *
              hllRawEst alphaM (fun r => I.sup (fun i => hllSketch cfg (S i) r)))}).toReal ≤
      2 * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
  have hagg : (fun r => I.sup (fun i => hllSketch cfg (S i) r)) =
      hllSketch cfg (I.biUnion S) := by
    funext r
    exact (hllSketch_biUnion cfg I S r).symm
  rw [hagg]
  exact prob_relativeError_deviceReachEst_ge_le hk hI S hInter hε hHll

/-- **End-to-End CNF Multilevel Accuracy Guarantee**: aggregating base cuboids `F i` within each
dimension `i ∈ I` via exact `mhAgg` (`(F i).inf`) and across dimensions via `mhInterFamilySig`
satisfies the exact same exponential Hoeffding concentration bound for estimating
`|⋂_{i ∈ I} ⋃_{B ∈ F i} B|`. -/
theorem prob_cnf_deviceReachEst_abs_error_ge_le {k : ℕ} (hk : 0 < k)
    {I : Finset ι} (hI : I.Nonempty) (F : ι → Finset (Finset α))
    (hU : (I.biUnion (fun i => (F i).biUnion id)).Nonempty)
    {Hhat ε η : ℝ} (hε : 0 ≤ ε)
    (hH : |Hhat - ((I.biUnion (fun i => (F i).biUnion id)).card : ℝ)| ≤
      η * ((I.biUnion (fun i => (F i).biUnion id)).card : ℝ)) :
    ((PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) k).toOuterMeasure
      {σs : Fin k → Equiv.Perm α |
        (ε + η) * ((I.biUnion (fun i => (F i).biUnion id)).card : ℝ) <
          |jaccardRatio
              (mhInterFamilySig I hI
                (fun i j => (F i).inf (fun B => minHashSig σs B j))) * Hhat -
            ((I.inf' hI (fun i => (F i).biUnion id)).card : ℝ)|}).toReal ≤
      2 * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
  have heq : ∀ σs : Fin k → Equiv.Perm α,
      mhInterFamilySig I hI (fun i j => (F i).inf (fun B => minHashSig σs B j)) =
        mhInterFamilySig I hI (fun i => minHashSig σs ((F i).biUnion id)) := by
    intro σs
    funext j
    rw [mhInterFamilySig_apply, mhInterFamilySig_apply]
    congr 1
    funext i
    exact (minHashSig_biUnion σs (F i) id j).symm
  have hset :
      {σs : Fin k → Equiv.Perm α |
        (ε + η) * ((I.biUnion (fun i => (F i).biUnion id)).card : ℝ) <
          |jaccardRatio
              (mhInterFamilySig I hI
                (fun i j => (F i).inf (fun B => minHashSig σs B j))) * Hhat -
            ((I.inf' hI (fun i => (F i).biUnion id)).card : ℝ)|} =
      {σs : Fin k → Equiv.Perm α |
        (ε + η) * ((I.biUnion (fun i => (F i).biUnion id)).card : ℝ) <
          |jaccardRatio
              (mhInterFamilySig I hI (fun i => minHashSig σs ((F i).biUnion id))) * Hhat -
            ((I.inf' hI (fun i => (F i).biUnion id)).card : ℝ)|} := by
    ext σs
    simp only [Set.mem_ofPred_eq, heq σs]
  rw [hset]
  exact prob_deviceReachEst_abs_error_ge_le hk hI (fun i => (F i).biUnion id) hU hε hH

end UnbiasednessAndConcentration

section JointNonVacuityWitness

/-- **Unconditional non-degenerate intended-domain witness**: constructs a concrete 6-device TV
universe `U = Finset.univ : Finset (Fin 6)` with an include target `T₁ = {0, 1, 2, 3}`, an exclude
target `T₂ = evalCriterion U .excludeTarget {3} = {0, 1, 2, 4, 5}`, two distinct creatives
`C₁ = {1, 2, 4}` and `C₂ = {2, 5}`, and a 4-register HLL configuration with non-constant registers
`[1, 2, 1, 2]`, verifying jointly that:
1. `campaignReach q = {1, 2} ⊂ placementReach q = {0, 1, 2} ⊂ U` (all nonempty and strict);
2. the 3-way targeting family `(T₁, T₂, C₁)` has `|⋂ Sᵢ| = 2`, `|⋃ Sᵢ| = 6`, and
   `multiJaccard = 1 / 3` strictly in `(0, 1)`;
3. the concrete aggregated HLL estimate `hllRawEst` is strictly positive and within `0.5%`
   relative error of `|⋃ Sᵢ| = 6`;
4. all hypotheses of the multilevel Broder, unbiasedness, Hoeffding concentration, coupled
   HLL + MinHash, and 5%-error theorems hold simultaneously on this concrete system. -/
theorem nonvacuity_deviceReach_system :
    ∃ (q : CampaignQuery (Fin 6)) (cfg : HllConfig (Fin 6))
      (S : Fin 3 → Finset (Fin 6)) (alphaM ε η : ℝ),
      (campaignReach q).Nonempty ∧
      campaignReach q ⊂ placementReach q ∧
      placementReach q ⊂ q.deviceUniverse ∧
      0 < cfg.numRegisters ∧
      0 < hllRawEst alphaM (hllSketch cfg (Finset.univ.biUnion S)) ∧
      (Finset.univ.inf' Finset.univ_nonempty S).Nonempty ∧
      0 < multiJaccard Finset.univ Finset.univ_nonempty S ∧
      multiJaccard Finset.univ Finset.univ_nonempty S < 1 ∧
      0 ≤ ε ∧
      |hllRawEst alphaM (hllSketch cfg (Finset.univ.biUnion S)) -
          ((Finset.univ.biUnion S).card : ℝ)| ≤
        η * ((Finset.univ.biUnion S).card : ℝ) ∧
      ((ε + η) / (multiJaccard Finset.univ Finset.univ_nonempty S : ℝ)) * 100 ≤ 5 := by
  let U : Finset (Fin 6) := Finset.univ
  let T₁ : Finset (Fin 6) := evalCriterion U .includeTarget {0, 1, 2, 3}
  let T₂ : Finset (Fin 6) := evalCriterion U .excludeTarget {3}
  let C₁ : Finset (Fin 6) := {1, 2, 4}
  let C₂ : Finset (Fin 6) := {2, 5}
  let q : CampaignQuery (Fin 6) := ⟨U, [T₁, T₂], [[C₁], [C₂]]⟩
  let cfg : HllConfig (Fin 6) :=
    ⟨4, fun a => ⟨a.val % 4, Nat.mod_lt _ (by decide)⟩, fun a => 1 + a.val % 2⟩
  let S : Fin 3 → Finset (Fin 6) := fun i =>
    match i.val with
    | 0 => T₁
    | 1 => T₂
    | _ => C₁
  have hT₁ : T₁ = {0, 1, 2, 3} :=
    evalCriterion_include_of_subset (Finset.subset_univ _)
  have hT₂ : T₂ = U \ {3} := evalCriterion_exclude U {3}
  have hS0 : S 0 = {0, 1, 2, 3} := hT₁
  have hS1 : S 1 = U \ {3} := hT₂
  have hS2 : S 2 = C₁ := rfl
  have hUeq : (Finset.univ : Finset (Fin 3)).biUnion S = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hx : x ∈ S 0 ∨ x ∈ S 1 ∨ x ∈ S 2 := by
      rw [hS0, hS1, hS2]
      revert x
      decide
    rcases hx with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  have hIeq : (Finset.univ : Finset (Fin 3)).inf' Finset.univ_nonempty S = {1, 2} := by
    ext x
    simp only [Finset.mem_inf', Finset.mem_univ, forall_const]
    constructor
    · intro hx
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      clear hx
      rw [hS0] at h0
      rw [hS1] at h1
      rw [hS2] at h2
      revert x h0 h1 h2
      decide
    · intro hx i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
        revert i
        decide
      rcases hi with rfl | rfl | rfl
      · rw [hS0]
        revert x hx
        decide
      · rw [hS1]
        revert x hx
        decide
      · rw [hS2]
        revert x hx
        decide
  have hJ : multiJaccard (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty S = 1 / 3 := by
    have h1 : ({1, 2} : Finset (Fin 6)).card = 2 := by decide
    have h2 : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
    rw [multiJaccard_eq_div _ (by rw [hUeq]; exact ⟨0, by decide⟩), hIeq, hUeq, h1, h2]
    norm_num
  have hPR : placementReach q = {0, 1, 2} := by
    ext x
    rw [mem_placementReach_iff]
    simp only [q, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hT₁, hT₂]
    revert x
    decide
  have hCR : campaignReach q = {1, 2} := by
    ext x
    rw [mem_campaignReach_iff]
    simp only [q, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, hT₁, hT₂]
    revert x
    decide
  refine ⟨q, cfg, S, (0.56 : ℝ), (0.01 : ℝ), (0.005 : ℝ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCR]
    exact ⟨1, by decide⟩
  · rw [hCR, hPR]
    decide
  · rw [hPR]
    decide
  · decide
  · exact hllRawEst_pos (by norm_num) (by decide) _
  · rw [hIeq]
    exact ⟨1, by decide⟩
  · rw [hJ]
    norm_num
  · rw [hJ]
    norm_num
  · norm_num
  · have hcard : ((Finset.univ : Finset (Fin 3)).biUnion S).card = 6 := by
      rw [hUeq]
      decide
    have hreg : hllSketch cfg ((Finset.univ : Finset (Fin 3)).biUnion S) =
        fun r : Fin 4 => if r.val % 2 = 0 then 1 else 2 := by
      funext r
      rw [hUeq, hllSketch_apply]
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
        revert r
        decide
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    have huniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    have hsum :
        ∑ r : Fin 4,
            ((2 : ℝ) ^ (hllSketch cfg ((Finset.univ : Finset (Fin 3)).biUnion S) r))⁻¹ =
          3 / 2 := by
      rw [hreg, huniv4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, or_self,
        not_false_eq_true]
      norm_num
    have hest : hllRawEst (0.56 : ℝ) (hllSketch cfg ((Finset.univ : Finset (Fin 3)).biUnion S)) =
        (0.56 : ℝ) * (4 : ℝ) ^ 2 / (3 / 2) := by
      rw [hllRawEst_eq_div, hsum]
      norm_num [cfg]
    rw [hcard, hest]
    norm_num
  · rw [hJ]
    norm_num

end JointNonVacuityWitness

end Papers.arxiv_2502_14785
