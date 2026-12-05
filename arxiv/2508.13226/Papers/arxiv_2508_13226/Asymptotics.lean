module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Edelman, "Worst-case Nonparametric
   Bounds for the Student T-statistic", arXiv:2508.13226, https://arxiv.org/abs/2508.13226.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13226.TailBounds
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpRate
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Universal Equal-Weight Envelope, Gaussian Limit, and Finite-Search Stabilization

Asymptotic behavior of the `k`-sparse equal-weight mid-tail probabilities `equalWeightMidTail k t`
and the finite-horizon equal-weight envelope `maxEqualWeightMidTail n t` for David Edelman's
*Worst-case Nonparametric Bounds for the Student T-statistic* (`arXiv:2508.13226v4`), proved under
standard Lean axioms:

- Boundedness, monotonicity, and convergence
  `maxEqualWeightMidTail n t → universalEqualWeightMidTail t` as `n → ∞`, together with the
  explicit evaluation `universalEqualWeightMidTail t = 1 / 2` for `0 ≤ t < 1`.
- Quantitative Berry–Esseen Gaussian convergence rate
  `|equalWeightMidTail k t - (1 - Φ(t))| ≤ (13 / 4) / √k` for all `k ≥ 1` and `t : ℝ`, yielding
  `equalWeightMidTail k t → 1 - Φ(t)` as `k → ∞`.
- Universal finite-search stabilization: whenever `equalWeightMidTail k₀ t > 1 - Φ(t)` for some
  `k₀ ≥ 1`, there exists `K ≥ 1` such that `maxEqualWeightMidTail n t = maxEqualWeightMidTail K t =
  universalEqualWeightMidTail t` for all `n ≥ K`.
- Non-vacuity witness at `t = 1 / 2` and `k₀ = 1`.

## Main declarations

- `Papers.«arxiv-2508.13226».bddAbove_range_maxEqualWeightMidTail`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_le_universalEqualWeightMidTail`,
  `Papers.«arxiv-2508.13226».maxEqualWeightMidTail_le_universalEqualWeightMidTail`,
  `Papers.«arxiv-2508.13226».universalEqualWeightMidTail_eq_iSup_equalWeight`,
  `Papers.«arxiv-2508.13226».tendsto_maxEqualWeightMidTail_atTop`,
  `Papers.«arxiv-2508.13226».universalEqualWeightMidTail_of_lt_one`.
- `Papers.«arxiv-2508.13226».abs_equalWeightMidTail_sub_gaussian_tail_le`,
  `Papers.«arxiv-2508.13226».tendsto_equalWeightMidTail_atTop`.
- `Papers.«arxiv-2508.13226».eventually_const_maxEqualWeightMidTail_of_gt_gaussian`,
  `Papers.«arxiv-2508.13226».exists_stabilizing_threshold_witness`.

## Source correspondence

- `arXiv-2508.13226v4_WITH_FIGS.tex` (`arXiv:2508.13226v4`):
  - Section 1.4 ("Third", line 91): `eventually_const_maxEqualWeightMidTail_of_gt_gaussian`,
    `exists_stabilizing_threshold_witness`.
  - Section 2.1 (line 155): `abs_equalWeightMidTail_sub_gaussian_tail_le`,
    `tendsto_equalWeightMidTail_atTop`, `eventually_const_maxEqualWeightMidTail_of_gt_gaussian`.
  - Section 4.2 (line 251) and Section 6 (line 482): `tendsto_maxEqualWeightMidTail_atTop`,
    `universalEqualWeightMidTail_of_lt_one`,
    `eventually_const_maxEqualWeightMidTail_of_gt_gaussian`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_13226

/-! ### Universal Equal-Weight Envelope and Limit -/

section UniversalEnvelope

private lemma maxEqualWeightMidTail_le_one (n : ℕ) (t : ℝ) : maxEqualWeightMidTail n t ≤ 1 := by
  rw [maxEqualWeightMidTail_def]
  split_ifs with hn
  · exact Finset.sup'_le (Finset.nonempty_Icc.mpr hn) _ fun k _ ↦ midTail_le_one _ _
  · exact zero_le_one

private lemma maxEqualWeightMidTail_nonneg (n : ℕ) (t : ℝ) : 0 ≤ maxEqualWeightMidTail n t := by
  rw [maxEqualWeightMidTail_def]
  split_ifs with hn
  · exact (midTail_nonneg _ _).trans
      (Finset.le_sup' (fun k ↦ equalWeightMidTail k t) (Finset.left_mem_Icc.mpr hn))
  · exact le_rfl

/-- The sequence `n ↦ maxEqualWeightMidTail n t` is bounded above by `1`. -/
theorem bddAbove_range_maxEqualWeightMidTail (t : ℝ) :
    BddAbove (Set.range (fun n : ℕ ↦ maxEqualWeightMidTail n t)) :=
  ⟨1, Set.forall_mem_range.mpr fun n ↦ maxEqualWeightMidTail_le_one n t⟩

/-- For every `k ≥ 1`, `equalWeightMidTail k t ≤ universalEqualWeightMidTail t`. -/
theorem equalWeightMidTail_le_universalEqualWeightMidTail {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    equalWeightMidTail k t ≤ universalEqualWeightMidTail t := by
  rw [universalEqualWeightMidTail_def]
  exact (equalWeightMidTail_le_maxEqualWeightMidTail hk le_rfl t).trans
    (le_ciSup (bddAbove_range_maxEqualWeightMidTail t) k)

/-- For every `n : ℕ`, `maxEqualWeightMidTail n t ≤ universalEqualWeightMidTail t`. -/
theorem maxEqualWeightMidTail_le_universalEqualWeightMidTail (n : ℕ) (t : ℝ) :
    maxEqualWeightMidTail n t ≤ universalEqualWeightMidTail t := by
  rw [universalEqualWeightMidTail_def]
  exact le_ciSup (bddAbove_range_maxEqualWeightMidTail t) n

/-- The universal envelope `universalEqualWeightMidTail t` equals the supremum over `k ≥ 1` of
`equalWeightMidTail k t`. -/
theorem universalEqualWeightMidTail_eq_iSup_equalWeight (t : ℝ) :
    universalEqualWeightMidTail t = ⨆ k : ℕ, equalWeightMidTail (k + 1) t := by
  symm
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun k ↦ equalWeightMidTail_le_universalEqualWeightMidTail (by omega) t) fun w hw ↦ ?_
  rw [universalEqualWeightMidTail_def] at hw
  obtain ⟨n, hn⟩ := (lt_ciSup_iff (bddAbove_range_maxEqualWeightMidTail t)).mp hw
  rw [maxEqualWeightMidTail_def] at hn
  split_ifs at hn with hn1
  · rw [Finset.lt_sup'_iff] at hn
    obtain ⟨j, hj, hjw⟩ := hn
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    refine ⟨j - 1, ?_⟩
    have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    rwa [hj_eq]
  · exact ⟨0, hn.trans_le (midTail_nonneg _ _)⟩

/-- The finite-horizon envelope `maxEqualWeightMidTail n t` converges to
`universalEqualWeightMidTail t` as `n → ∞`. -/
theorem tendsto_maxEqualWeightMidTail_atTop (t : ℝ) :
    Filter.Tendsto (fun n ↦ maxEqualWeightMidTail n t) Filter.atTop
      (nhds (universalEqualWeightMidTail t)) := by
  have hmono : Monotone (fun m : ℕ ↦ maxEqualWeightMidTail (m + 1) t) :=
    fun a b hab ↦ maxEqualWeightMidTail_mono (by omega) (by omega) t
  have hbdd : BddAbove (Set.range (fun m : ℕ ↦ maxEqualWeightMidTail (m + 1) t)) :=
    ⟨1, Set.forall_mem_range.mpr fun m ↦ maxEqualWeightMidTail_le_one (m + 1) t⟩
  have hsup : (⨆ m : ℕ, maxEqualWeightMidTail (m + 1) t) = universalEqualWeightMidTail t := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun m ↦ maxEqualWeightMidTail_le_universalEqualWeightMidTail (m + 1) t) fun w hw ↦ ?_
    rw [universalEqualWeightMidTail_def] at hw
    obtain ⟨n, hn⟩ := (lt_ciSup_iff (bddAbove_range_maxEqualWeightMidTail t)).mp hw
    by_cases hn1 : 1 ≤ n
    · refine ⟨n - 1, ?_⟩
      have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      rwa [hn_eq]
    · rw [maxEqualWeightMidTail_def] at hn
      split_ifs at hn
      exact ⟨0, hn.trans_le (maxEqualWeightMidTail_nonneg 1 t)⟩
  have ht := tendsto_atTop_ciSup hmono hbdd
  rw [hsup] at ht
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp ht

/-- For every threshold `0 ≤ t < 1`, the universal envelope equals `1 / 2`. -/
theorem universalEqualWeightMidTail_of_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    universalEqualWeightMidTail t = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [universalEqualWeightMidTail_eq_iSup_equalWeight]
    exact ciSup_le fun k ↦ midTail_le_half _ ht0
  · have h1 : equalWeightMidTail 1 t = 1 / 2 := by
      rw [equalWeightMidTail_def, midTail_fin1_unit]
      have hnot_lt_neg1 : ¬ (t < -1) := by linarith
      have hne_neg1 : t ≠ -1 := by linarith
      simp [hnot_lt_neg1, hne_neg1, ht1]
    exact h1 ▸ equalWeightMidTail_le_universalEqualWeightMidTail le_rfl t

end UniversalEnvelope

/-! ### Berry–Esseen Gaussian Convergence Rate for Equal-Weight Sums -/

section BerryEsseenRate

private lemma strictTail_neg_add_geTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    strictTail w (-t) + geTail w t = 1 := by
  classical
  let flip : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun b i ↦ !b i
      invFun := fun b i ↦ !b i
      left_inv := fun b ↦ by ext i; simp
      right_inv := fun b ↦ by ext i; simp }
  have hneg_lt : (Finset.univ.filter (fun b : Fin n → Bool ↦ -t < cubeSum w b)).card =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b < t)).card := by
    refine Finset.card_bij (fun b _ ↦ flip b) (fun b hb ↦ ?_)
      (fun a _ b _ h ↦ flip.injective h) (fun b hb ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      change -t < cubeSum w b at hb
      change cubeSum w (fun i ↦ !b i) < t
      rw [cubeSum_neg]; linarith
    · refine ⟨flip b, ?_, flip.left_inv b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      change cubeSum w b < t at hb
      change -t < cubeSum w (fun i ↦ !b i)
      rw [cubeSum_neg]; linarith
  rw [strictTail_def, geTail_def, uniformBoolCubeMeasure_real_apply,
    uniformBoolCubeMeasure_real_apply]
  have h1 : {b : Fin n → Bool | -t < cubeSum w b}.ncard =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ -t < cubeSum w b)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp
  have h2 : {b : Fin n → Bool | t ≤ cubeSum w b}.ncard =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ t ≤ cubeSum w b)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp
  rw [h1, h2, hneg_lt, Fintype.card_fin]
  have hpart : (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b < t)).card +
      (Finset.univ.filter (fun b : Fin n → Bool ↦ t ≤ cubeSum w b)).card = 2 ^ n := by
    have hdisj : Disjoint (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b < t))
        (Finset.univ.filter (fun b : Fin n → Bool ↦ t ≤ cubeSum w b)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1
    have huniv : Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b < t) ∪
        Finset.univ.filter (fun b : Fin n → Bool ↦ t ≤ cubeSum w b) = Finset.univ := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge (cubeSum w b) t
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpartR : ((Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b < t)).card : ℝ) +
      ((Finset.univ.filter (fun b : Fin n → Bool ↦ t ≤ cubeSum w b)).card : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hpart
  have hne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [hne]
  linarith

private lemma midTail_eq_half_strictTail_add_geTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    midTail w t = (strictTail w t + geTail w t) / 2 := by
  rw [midTail_def, strictTail_def, geTail_def]
  have hdisj : Disjoint {b : Fin n → Bool | t < cubeSum w b} {b | cubeSum w b = t} := by
    rw [Set.disjoint_iff]
    intro b ⟨h1, h2⟩
    change t < cubeSum w b at h1
    change cubeSum w b = t at h2
    linarith
  have hunion : {b : Fin n → Bool | t ≤ cubeSum w b} =
      {b | t < cubeSum w b} ∪ {b | cubeSum w b = t} := by
    ext b
    simp [le_iff_lt_or_eq, eq_comm]
  rw [hunion, measureReal_union hdisj (.of_discrete)]
  ring

private lemma cdf_stdGaussian_neg (t : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-t) =
      1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one, TauCeti.Probability.cdf_gaussianReal_zero_one,
    neg_div, TauCeti.Real.erf_neg]
  ring

/-- Quantitative Berry–Esseen Gaussian convergence rate for `equalWeightMidTail k t`:
for all `k ≥ 1` and `t : ℝ`,
`|equalWeightMidTail k t - (1 - Φ(t))| ≤ (13 / 4) / √k`. -/
theorem abs_equalWeightMidTail_sub_gaussian_tail_le {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    |equalWeightMidTail k t -
        (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t)| ≤
      (13 / 4 : ℝ) / Real.sqrt k := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
        ((hmp 0).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hvar_eq : Var[X 0; P] = 1 :=
    (IdentDistrib.variance_eq
      ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
        (hmp 0).map_eq.trans Measure.map_id.symm⟩).trans
      TauCeti.Probability.variance_id_rademacherMeasure
  have hmean_eq : P[X 0] = 0 := by
    have hm := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hm
    exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hcube_eq : ∫ ω, |X 0 ω - 0| ^ 3 ∂P = 1 := by
    simp only [sub_zero]
    have hc := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ |u| ^ 3) (continuous_abs.pow 3).measurable.aestronglyMeasurable
    rw [(hmp 0).map_eq, TauCeti.Probability.integral_rademacherMeasure] at hc
    exact hc.symm.trans (by norm_num)
  let S : (ℕ → ℝ) → ℝ := fun ω ↦ (√(k : ℝ))⁻¹ * ∑ j ∈ Finset.range k, X j ω
  have hBE : ∀ x : ℝ,
      |P.real {ω | S ω ≤ x} - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x| ≤
        (13 / 4 : ℝ) / Real.sqrt k := by
    intro x
    have hraw := abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_sharp hind hident hint3
      (by rw [hvar_eq]; exact zero_lt_one) hk x
    rw [hvar_eq, hmean_eq, hcube_eq] at hraw
    simpa only [Real.sqrt_one, one_pow, one_mul, mul_one, sub_zero, S] using hraw
  have hS_eq : ∀ ω : ℕ → ℝ,
      S ω = weightedRademacherSum (equalWeightVec k k) (fun i : Fin k ↦ X i.1 ω) := by
    intro ω
    rw [weightedRademacherSum_def]
    have hterm : (∑ i : Fin k, equalWeightVec k k i * X i.1 ω) =
        ∑ i : Fin k, (√(k : ℝ))⁻¹ * X i.1 ω := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [equalWeightVec_apply, i.isLt]
    rw [hterm]
    dsimp [S]
    rw [Finset.sum_range, Finset.mul_sum]
  have hmeas_S : Measurable S := by
    dsimp [S]
    exact (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).const_mul _
  have hind_fin : iIndepFun (fun i : Fin k ↦ X i.1) P :=
    hind.precomp (Fin.val_injective (n := k))
  have hlaw_fin : ∀ i : Fin k, HasLaw (X i.1) ρ P := fun i ↦
    ⟨(measurable_pi_apply i.1).aemeasurable, (hmp i.1).map_eq⟩
  have hstrict_rate : ∀ x : ℝ,
      |strictTail (equalWeightVec k k) x -
          (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)| ≤
        (13 / 4 : ℝ) / Real.sqrt k := by
    intro x
    have hlaw_x := (midTail_cube_eq_general (equalWeightVec k k) hind_fin hlaw_fin x).1
    have hset_x : {ω | x < weightedRademacherSum (equalWeightVec k k) (fun i : Fin k ↦ X i.1 ω)} =
        {ω | S ω ≤ x}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, hS_eq ω]
    have hcompl : P.real {ω | S ω ≤ x}ᶜ = 1 - P.real {ω | S ω ≤ x} :=
      probReal_compl_eq_one_sub (hmeas_S measurableSet_Iic)
    have hstrict_eq : strictTail (equalWeightVec k k) x = 1 - P.real {ω | S ω ≤ x} := by
      rw [← hlaw_x, hset_x, hcompl]
    rw [hstrict_eq]
    have hdiff : (1 - P.real {ω | S ω ≤ x}) -
        (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x) =
        -(P.real {ω | S ω ≤ x} -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x) := by ring
    rw [hdiff, abs_neg]
    exact hBE x
  have hge_rate :
      |geTail (equalWeightVec k k) t -
          (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t)| ≤
        (13 / 4 : ℝ) / Real.sqrt k := by
    have hge_eq : geTail (equalWeightVec k k) t = 1 - strictTail (equalWeightVec k k) (-t) := by
      linarith [strictTail_neg_add_geTail (equalWeightVec k k) t]
    rw [hge_eq, ← cdf_stdGaussian_neg t]
    have hdiff : (1 - strictTail (equalWeightVec k k) (-t)) -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-t) =
        -(strictTail (equalWeightVec k k) (-t) -
          (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-t))) := by ring
    rw [hdiff, abs_neg]
    exact hstrict_rate (-t)
  rw [equalWeightMidTail_def, midTail_eq_half_strictTail_add_geTail]
  have havg :
      (strictTail (equalWeightVec k k) t + geTail (equalWeightVec k k) t) / 2 -
        (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t) =
      ((strictTail (equalWeightVec k k) t -
          (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t)) +
        (geTail (equalWeightVec k k) t -
          (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t))) / 2 := by ring
  rw [havg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le
    (strictTail (equalWeightVec k k) t -
      (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t))
    (geTail (equalWeightVec k k) t -
      (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t))
  linarith [hstrict_rate t, hge_rate]

/-- As `k → ∞`, `equalWeightMidTail k t` converges to the standard Gaussian upper tail
`1 - Φ(t)`. -/
theorem tendsto_equalWeightMidTail_atTop (t : ℝ) :
    Filter.Tendsto (fun k ↦ equalWeightMidTail k t) Filter.atTop
      (nhds (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t)) := by
  let g : ℝ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t
  have hsqrt : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt k) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Filter.Tendsto (fun k : ℕ ↦ (13 / 4 : ℝ) / Real.sqrt k) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hlo : Filter.Tendsto (fun k : ℕ ↦ g - (13 / 4 : ℝ) / Real.sqrt k) Filter.atTop (nhds g) := by
    simpa [g] using tendsto_const_nhds.sub herr
  have hhi : Filter.Tendsto (fun k : ℕ ↦ g + (13 / 4 : ℝ) / Real.sqrt k) Filter.atTop (nhds g) := by
    simpa [g] using tendsto_const_nhds.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hb := (abs_sub_le_iff.mp (abs_equalWeightMidTail_sub_gaussian_tail_le hk t)).2
    dsimp [g]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hb := (abs_sub_le_iff.mp (abs_equalWeightMidTail_sub_gaussian_tail_le hk t)).1
    dsimp [g]
    linarith

end BerryEsseenRate

/-! ### Finite-Search Stabilization and Non-Vacuity Witness -/

section Stabilization

/-- Universal finite-search stabilization: whenever `equalWeightMidTail k₀ t > 1 - Φ(t)` for some
`k₀ ≥ 1`, there exists `K ≥ 1` such that `maxEqualWeightMidTail n t = maxEqualWeightMidTail K t =
universalEqualWeightMidTail t` for all `n ≥ K`. -/
theorem eventually_const_maxEqualWeightMidTail_of_gt_gaussian {t : ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hgt : 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t <
      equalWeightMidTail k₀ t) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, K ≤ n →
      maxEqualWeightMidTail n t = maxEqualWeightMidTail K t ∧
        maxEqualWeightMidTail n t = universalEqualWeightMidTail t := by
  have hev : ∀ᶠ k in Filter.atTop, equalWeightMidTail k t < equalWeightMidTail k₀ t :=
    (tendsto_equalWeightMidTail_atTop t).eventually (Iio_mem_nhds hgt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₁, hK₁⟩ := hev
  let K : ℕ := max k₀ K₁
  have hK1 : 1 ≤ K := hk₀.trans (le_max_left k₀ K₁)
  have hk₀K : k₀ ≤ K := le_max_left k₀ K₁
  have hK₁K : K₁ ≤ K := le_max_right k₀ K₁
  have hconst : ∀ n : ℕ, K ≤ n → maxEqualWeightMidTail n t = maxEqualWeightMidTail K t := by
    intro n hKn
    refine le_antisymm ?_ (maxEqualWeightMidTail_mono hK1 hKn t)
    have hn1 : 1 ≤ n := hK1.trans hKn
    rw [maxEqualWeightMidTail_def]
    split_ifs
    refine Finset.sup'_le (Finset.nonempty_Icc.mpr hn1) _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hkK : k ≤ K
    · exact equalWeightMidTail_le_maxEqualWeightMidTail hk1 hkK t
    · have hkK₁ : K₁ ≤ k := by omega
      exact (hK₁ k hkK₁).le.trans (equalWeightMidTail_le_maxEqualWeightMidTail hk₀ hk₀K t)
  have huniv : maxEqualWeightMidTail K t = universalEqualWeightMidTail t := by
    refine le_antisymm (maxEqualWeightMidTail_le_universalEqualWeightMidTail K t) ?_
    rw [universalEqualWeightMidTail_def]
    refine ciSup_le fun m ↦ ?_
    by_cases hmK : m ≤ K
    · by_cases hm1 : 1 ≤ m
      · exact maxEqualWeightMidTail_mono hm1 hmK t
      · rw [maxEqualWeightMidTail_def]
        split_ifs
        exact maxEqualWeightMidTail_nonneg K t
    · have hKm : K ≤ m := by omega
      exact (hconst m hKm).le
  refine ⟨K, hK1, fun n hKn ↦ ⟨hconst n hKn, (hconst n hKn).trans huniv⟩⟩

/-- Concrete non-vacuity witness at `t = 1 / 2` and `k₀ = 1`: `1 - Φ(1/2) < M₁*(1/2) = 1/2` and
`M_∞*(1/2) = 1/2`. -/
theorem exists_stabilizing_threshold_witness :
    (0 : ℝ) < 1 / 2 ∧
      1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (1 / 2) <
        equalWeightMidTail 1 (1 / 2) ∧
      universalEqualWeightMidTail (1 / 2) = 1 / 2 := by
  have hm1 : equalWeightMidTail 1 (1 / 2) = 1 / 2 := by
    rw [equalWeightMidTail_def, midTail_fin1_unit]
    norm_num
  have hcdf0 : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hcdf_gt :
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 0 <
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (1 / 2) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  refine ⟨by norm_num, ?_, universalEqualWeightMidTail_of_lt_one (by norm_num) (by norm_num)⟩
  linarith

end Stabilization

end Papers.arxiv_2508_13226
