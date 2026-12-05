module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Papers.arxiv_2512_11595.ForwardEntropyIntegral
public import Papers.arxiv_2512_11595.ForwardErgodic
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Kolmogorov–Sinai Entropy Upper Bound for the Forward Gauss Map (`arXiv:2512.11595`)

Develops the finite truncated digit partitions, log-Jacobian observable, and upper
Kolmogorov–Sinai entropy bound toward Proposition 2.1(2) of Niels Langeveld and David Ralston,
*On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`,
`FirstDraft.tex:300-310`), proved under standard Lean axioms.

## Main declarations

* `forwardTruncIndex`, `forwardTruncPartition`, `mem_Ioc_trunc_iff`,
  `forwardTruncIndex_eq_castSucc_iff`, `forwardTruncIndex_eq_last_iff`,
  `measurableSet_of_mem_forwardTruncPartition`, `mem_parts_dynamicalRefinement_ofFibers`: Finite
  truncated digit partitions `P_M` of `ℝ` splitting `(x / (x + M), 1]` into the first `M` branch
  intervals plus a tail complement, and fiber description of dynamical refinements.
* `forwardLogObs`, `measurable_forwardLogObs`, `genGaussNormConst_eq_one_div_log`,
  `integrable_forwardLogObs`, `integral_forwardLogObs`, `ae_orbit_mem_Ioc`: Truncated
  log-Jacobian observable `log (x / t^2)`, its integrability and integral formula against
  `GenContFract.genGaussMeasure x`, and almost-everywhere `(0, 1]`-orbit invariance.
* `kolmogorovSinaiEntropy_forwardGaussMap_le`: Upper bound
  `kolmogorovSinaiEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x) ≤`
  `ENNReal.ofReal (forwardEntropy x)` for `x ≥ 1` via cylinder distortion bounds on `P_M` and
  finite-cylinder approximation of arbitrary measurable finite partitions.

The matching lower bound `le_kolmogorovSinaiEntropy_forwardGaussMap` and full Proposition 2.1(2)
equality live in `Papers.arxiv_2512_11595.ForwardEntropyLower`.
-/

public section

namespace Papers.arxiv_2512_11595

open Filter Function MeasureTheory Set
open scoped ENNReal Topology symmDiff

/-! ### Truncated digit partitions -/

/-- Index in `Fin (M + 1)` recording the first `M` branch intervals of `forwardGaussMap x` on
`(0, 1]` and collapsing the tail onto `Fin.last M`. -/
noncomputable def forwardTruncIndex (x : ℝ) (M : ℕ) (t : ℝ) : Fin (M + 1) :=
  if h : 0 < t ∧ t ≤ 1 ∧ forwardDigit x t ≤ M then
    ⟨forwardDigit x t - 1, by omega⟩
  else
    Fin.last M

theorem forwardTruncIndex_def :
    forwardTruncIndex = fun (x : ℝ) (M : ℕ) (t : ℝ) ↦
      if h : 0 < t ∧ t ≤ 1 ∧ forwardDigit x t ≤ M then
        ⟨forwardDigit x t - 1, by omega⟩
      else
        Fin.last M := by
  rfl

@[simp]
theorem forwardTruncIndex_apply (x : ℝ) (M : ℕ) (t : ℝ) :
    forwardTruncIndex x M t =
      if h : 0 < t ∧ t ≤ 1 ∧ forwardDigit x t ≤ M then
        ⟨forwardDigit x t - 1, by omega⟩
      else
        Fin.last M := by
  rfl

/-- Finite truncated branch partition `P_M` of `Set.univ : Set ℝ`. -/
noncomputable def forwardTruncPartition (x : ℝ) (M : ℕ) : Finpartition (Set.univ : Set ℝ) :=
  Finpartition.ofFibers (forwardTruncIndex x M)

theorem forwardTruncPartition_def :
    forwardTruncPartition = fun (x : ℝ) (M : ℕ) ↦
      Finpartition.ofFibers (forwardTruncIndex x M) := by
  rfl

@[simp]
theorem forwardTruncPartition_apply (x : ℝ) (M : ℕ) :
    forwardTruncPartition x M = Finpartition.ofFibers (forwardTruncIndex x M) := by
  rfl

/-- For `x > 0`, `t` satisfies `0 < t ≤ 1` and `forwardDigit x t ≤ M` iff
`t ∈ (x / (x + M), 1]`. -/
theorem mem_Ioc_trunc_iff {x : ℝ} (hx : 0 < x) (M : ℕ) {t : ℝ} :
    (0 < t ∧ t ≤ 1 ∧ forwardDigit x t ≤ M) ↔ t ∈ Ioc (x / (x + (M : ℝ))) 1 := by
  have hM_pos : 0 < x + (M : ℝ) := by positivity
  constructor
  · rintro ⟨ht0, ht1, hdig⟩
    have hnonneg : 0 ≤ x / t - x := by rw [sub_nonneg, le_div_iff₀ ht0]; nlinarith
    rw [forwardDigit_of_ne_zero ht0.ne'] at hdig
    have hto : Int.toNat ⌊x / t - x⌋ < M := by omega
    have hfl : ⌊x / t - x⌋ < (M : ℤ) := by
      have hcast : ((Int.toNat ⌊x / t - x⌋ : ℕ) : ℤ) = ⌊x / t - x⌋ :=
        Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnonneg)
      omega
    have hlt : x / t - x < (M : ℝ) := Int.floor_lt.mp hfl
    have hdiv : x / t < x + (M : ℝ) := by linarith
    have hmul : x < (x + (M : ℝ)) * t := (div_lt_iff₀ ht0).mp hdiv
    exact ⟨(div_lt_iff₀ hM_pos).mpr (by linarith), ht1⟩
  · rintro ⟨ht0, ht1⟩
    have ht_pos : 0 < t := lt_trans (div_pos hx hM_pos) ht0
    have hnonneg : 0 ≤ x / t - x := by rw [sub_nonneg, le_div_iff₀ ht_pos]; nlinarith
    have hmul : x < t * (x + (M : ℝ)) := (div_lt_iff₀ hM_pos).mp ht0
    have hdiv : x / t < x + (M : ℝ) := (div_lt_iff₀ ht_pos).mpr (by linarith)
    have hlt_cast : x / t - x < ((M : ℤ) : ℝ) := by
      rw [Int.cast_natCast]
      linarith
    have hfl : ⌊x / t - x⌋ < (M : ℤ) := Int.floor_lt.mpr hlt_cast
    have hcast : ((Int.toNat ⌊x / t - x⌋ : ℕ) : ℤ) = ⌊x / t - x⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnonneg)
    have hto : Int.toNat ⌊x / t - x⌋ < M := by omega
    refine ⟨ht_pos, ht1, ?_⟩
    rw [forwardDigit_of_ne_zero ht_pos.ne']
    omega

/-- For `x > 0` and `j : Fin M`, `forwardTruncIndex x M t = j.castSucc` iff `t` lies in the
`j`-th branch interval `(x / (x + j + 1), x / (x + j)]`. -/
theorem forwardTruncIndex_eq_castSucc_iff {x : ℝ} (hx : 0 < x) {M : ℕ} (j : Fin M)
    {t : ℝ} :
    forwardTruncIndex x M t = j.castSucc ↔
      t ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) := by
  constructor
  · intro h
    by_cases hc : 0 < t ∧ t ≤ 1 ∧ forwardDigit x t ≤ M
    · rw [forwardTruncIndex_apply, dite_eq_left hc] at h
      have hval : forwardDigit x t - 1 = j.1 := congrArg Fin.val h
      have hpos : 1 ≤ forwardDigit x t := forwardDigit_pos hc.1
      have hdig : forwardDigit x t = j.1 + 1 := by omega
      exact (forwardDigit_eq_add_one_iff_mem_Ioc hx ⟨hc.1, hc.2.1⟩ j.1).mp hdig
    · rw [forwardTruncIndex_apply, dite_eq_right hc] at h
      have hval : M = j.1 := congrArg Fin.val h
      exact absurd hval (ne_of_gt j.isLt)
  · intro ht
    have hj0 : 0 < x + (j : ℝ) := by positivity
    have hj1 : 0 < x + (j : ℝ) + 1 := by positivity
    have ht0 : 0 < t := lt_trans (div_pos hx hj1) ht.1
    have ht1 : t ≤ 1 := ht.2.trans (by rw [div_le_one hj0]; linarith [Nat.cast_nonneg (α := ℝ) j.1])
    have hdig : forwardDigit x t = j.1 + 1 :=
      (forwardDigit_eq_add_one_iff_mem_Ioc hx ⟨ht0, ht1⟩ j.1).mpr ht
    have hc : 0 < t ∧ t ≤ 1 ∧ forwardDigit x t ≤ M := ⟨ht0, ht1, by omega⟩
    rw [forwardTruncIndex_apply, dite_eq_left hc]
    ext
    simp [hdig]

/-- For `x > 0`, `forwardTruncIndex x M t = Fin.last M` iff `t ∉ (x / (x + M), 1]`. -/
theorem forwardTruncIndex_eq_last_iff {x : ℝ} (hx : 0 < x) (M : ℕ) {t : ℝ} :
    forwardTruncIndex x M t = Fin.last M ↔ t ∉ Ioc (x / (x + (M : ℝ))) 1 := by
  rw [← mem_Ioc_trunc_iff hx M]
  by_cases hc : 0 < t ∧ t ≤ 1 ∧ forwardDigit x t ≤ M
  · rw [forwardTruncIndex_apply, dite_eq_left hc]
    constructor
    · intro h
      have hpos : 1 ≤ forwardDigit x t := forwardDigit_pos hc.1
      have hval : forwardDigit x t - 1 = M := (congrArg Fin.val h).trans (Fin.val_last M)
      omega
    · intro hnc
      exact absurd hc hnc
  · simp [forwardTruncIndex_apply, hc]

/-- Every atom of `forwardTruncPartition x M` is measurable for `x > 0`. -/
theorem measurableSet_of_mem_forwardTruncPartition {x : ℝ} (hx : 0 < x) (M : ℕ)
    {A : Set ℝ} (hA : A ∈ (forwardTruncPartition x M).parts) : MeasurableSet A := by
  rw [forwardTruncPartition_apply] at hA
  obtain ⟨t, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
  by_cases hlast : forwardTruncIndex x M t = Fin.last M
  · have heq : forwardTruncIndex x M ⁻¹' {forwardTruncIndex x M t} =
        (Ioc (x / (x + (M : ℝ))) 1)ᶜ := by
      ext s
      simp only [mem_preimage, mem_singleton_iff, hlast, mem_compl_iff]
      exact forwardTruncIndex_eq_last_iff hx M
    rw [heq]
    exact measurableSet_Ioc.compl
  · have hlt : (forwardTruncIndex x M t).1 < M :=
      lt_of_le_of_ne (Fin.is_le _) fun h ↦ hlast (Fin.ext h)
    let j : Fin M := ⟨(forwardTruncIndex x M t).1, hlt⟩
    have hj : forwardTruncIndex x M t = j.castSucc := Fin.ext rfl
    have heq : forwardTruncIndex x M ⁻¹' {forwardTruncIndex x M t} =
        Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) := by
      ext s
      simp only [mem_preimage, mem_singleton_iff, hj]
      exact forwardTruncIndex_eq_castSucc_iff hx j
    rw [heq]
    exact measurableSet_Ioc

private lemma forwardTruncIndex_eq_of_mem_Ioc_of_digit_eq {x : ℝ} (M : ℕ) {s t : ℝ}
    (hs : s ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) (hdig : forwardDigit x s = forwardDigit x t) :
    forwardTruncIndex x M s = forwardTruncIndex x M t := by
  by_cases hM : forwardDigit x t ≤ M
  · have hcs : 0 < s ∧ s ≤ 1 ∧ forwardDigit x s ≤ M := ⟨hs.1, hs.2, hdig ▸ hM⟩
    have hct : 0 < t ∧ t ≤ 1 ∧ forwardDigit x t ≤ M := ⟨ht.1, ht.2, hM⟩
    simp [forwardTruncIndex_apply, hcs, hct, hdig]
  · have hcs : ¬ (0 < s ∧ s ≤ 1 ∧ forwardDigit x s ≤ M) := by omega
    have hct : ¬ (0 < t ∧ t ≤ 1 ∧ forwardDigit x t ≤ M) := by omega
    simp [forwardTruncIndex_apply, hcs, hct]

/-- Each atom of the `n`-th dynamical refinement of `Finpartition.ofFibers g` containing `t`
consists of points sharing the first `n` `g`-itinerary values with `t`. -/
theorem mem_parts_dynamicalRefinement_ofFibers {X κ : Type*} [Finite κ] (g : X → κ)
    (T : X → X) :
    ∀ (n : ℕ) {A : Set X} {t : X},
      A ∈ ((Finpartition.ofFibers g).dynamicalRefinement T n).parts → t ∈ A →
      A = {s : X | ∀ k < n, g (T^[k] s) = g (T^[k] t)}
  | 0, A, t, hA, _ => by
    rw [Finpartition.dynamicalRefinement_zero] at hA
    have huniv : (Set.univ : Set X) ≠ ⊥ :=
      Set.nonempty_iff_ne_empty.mp ⟨t, Set.mem_univ t⟩
    rw [Finpartition.parts_top huniv, Finset.mem_singleton] at hA
    subst hA
    ext s
    simp
  | n + 1, A, t, hA, ht => by
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
      Finset.mem_image] at hA
    rcases hA with ⟨_, ⟨p, hmem, hAB⟩⟩
    rcases p with ⟨A₀, B'⟩
    rw [Finset.mem_product] at hmem
    rcases hmem with ⟨hA₀, hB'⟩
    rw [Finpartition.mem_parts_preimage_iff] at hB'
    rcases hB' with ⟨_, B, hB, hB'eq⟩
    dsimp only at hAB hA₀ hB'eq
    subst hAB
    rw [← hB'eq] at ht ⊢
    have ht₀ : t ∈ A₀ := ht.1
    have htB : T t ∈ B := ht.2
    obtain ⟨y, hy⟩ := Finpartition.mem_ofFibers_parts.mp hA₀
    have hA₀_eq : A₀ = {s : X | g s = g t} := by
      have hgt : g t = g y := by
        have hty : t ∈ g ⁻¹' {g y} := hy ▸ ht₀
        simpa using hty
      ext s
      rw [← hy, mem_preimage, mem_singleton_iff, mem_ofPred_eq, hgt]
    have hB_eq : B = {s : X | ∀ k < n, g (T^[k] s) = g (T^[k] (T t))} :=
      mem_parts_dynamicalRefinement_ofFibers g T n hB htB
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hA₀_eq, hB_eq]
    constructor
    · rintro ⟨h0, hs⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ m =>
        simpa [Function.iterate_succ_apply] using hs m (Nat.succ_lt_succ_iff.mp hk)
    · intro h
      refine ⟨by simpa using h 0 (Nat.succ_pos n), fun k hk ↦ ?_⟩
      simpa [Function.iterate_succ_apply] using h (k + 1) (Nat.succ_lt_succ hk)

/-! ### Integrability and expectation of `log (x / t^2)` against `genGaussMeasure x` -/

/-- Truncated log-Jacobian observable `log (x / t^2)` on `(0, 1]`, extended by `0` elsewhere. -/
noncomputable def forwardLogObs (x t : ℝ) : ℝ :=
  if t ∈ Ioc 0 1 then Real.log (x / t ^ 2) else 0

theorem forwardLogObs_def :
    forwardLogObs = fun (x t : ℝ) ↦
      if t ∈ Ioc 0 1 then Real.log (x / t ^ 2) else 0 := by
  rfl

@[simp]
theorem forwardLogObs_apply (x t : ℝ) :
    forwardLogObs x t = if t ∈ Ioc 0 1 then Real.log (x / t ^ 2) else 0 := by
  rfl

/-- `forwardLogObs x` is measurable for every `x : ℝ`. -/
theorem measurable_forwardLogObs (x : ℝ) : Measurable (forwardLogObs x) := by
  rw [forwardLogObs_def]
  exact ((measurable_const.div (measurable_id.pow_const 2)).log).ite measurableSet_Ioc
    measurable_const

private lemma intervalIntegrable_log_div_sq_div_add {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (x / t ^ 2) / (x + t)) volume 0 1 := by
  have hbound : IntervalIntegrable (fun t : ℝ ↦ (|Real.log x| + 2 * |Real.log t|) / x)
      volume 0 1 :=
    (intervalIntegrable_const.add
      (intervalIntegral.intervalIntegrable_log'.norm.const_mul 2)).div_const x
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.log (x / t ^ 2) / (x + t))
      (volume.restrict (Set.uIoc 0 1)) :=
    (((measurable_const.div (measurable_id.pow_const 2)).log).div
      (measurable_const.add measurable_id)).aestronglyMeasurable
  refine hbound.mono_fun hmeas ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hxt_pos : 0 < x + t := by linarith [ht.1]
  have hbound_nn : 0 ≤ (|Real.log x| + 2 * |Real.log t|) / x := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbound_nn, abs_div, abs_of_pos hxt_pos]
  have hlog : Real.log (x / t ^ 2) = Real.log x - 2 * Real.log t := by
    rw [Real.log_div hx.ne' (pow_ne_zero 2 ht.1.ne'), Real.log_pow, Nat.cast_ofNat]
  have habs : |Real.log (x / t ^ 2)| ≤ |Real.log x| + 2 * |Real.log t| := by
    rw [hlog, sub_eq_add_neg]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have h1 : |Real.log (x / t ^ 2)| / (x + t) ≤ (|Real.log x| + 2 * |Real.log t|) / (x + t) :=
    div_le_div_of_nonneg_right habs hxt_pos.le
  have h2 : (|Real.log x| + 2 * |Real.log t|) / (x + t) ≤
      (|Real.log x| + 2 * |Real.log t|) / x :=
    div_le_div_of_nonneg_left (by positivity) hx (by linarith [ht.1])
  exact h1.trans h2

/-- For `x > 0`, `GenContFract.genGaussNormConst x = 1 / Real.log ((x + 1) / x)`. -/
theorem genGaussNormConst_eq_one_div_log {x : ℝ} (hx : 0 < x) :
    GenContFract.genGaussNormConst x = 1 / Real.log ((x + 1) / x) := by
  rw [GenContFract.genGaussNormConst_def]
  have heq : 1 + 1 / x = (x + 1) / x := by field_simp [hx.ne']
  rw [heq, one_div]

/-- For `x > 0`, `forwardLogObs x` is integrable against `GenContFract.genGaussMeasure x`. -/
theorem integrable_forwardLogObs {x : ℝ} (hx : 0 < x) :
    Integrable (forwardLogObs x) (GenContFract.genGaussMeasure x) := by
  rw [GenContFract.genGaussMeasure_def, integrable_withDensity_iff
    ((GenContFract.measurable_genGaussDensity x).ennreal_ofReal)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint_unit : IntegrableOn (fun t : ℝ ↦
      GenContFract.genGaussNormConst x * (Real.log (x / t ^ 2) / (x + t))) (Icc 0 1) volume := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦
        GenContFract.genGaussNormConst x * (Real.log (x / t ^ 2) / (x + t))) volume 0 1 :=
      (intervalIntegrable_log_div_sq_div_add hx).const_mul (GenContFract.genGaussNormConst x)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp h1
  refine hint_unit.congr_fun_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), t ≠ 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
    have hsub : {a : ℝ | ¬ a ≠ 0} ∩ Icc (0 : ℝ) 1 ⊆ ({0} : Set ℝ) := by
      intro a ha
      simpa using ha.1
    exact measure_mono_null hsub Real.volume_singleton
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with t ht ht0
  have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
  rw [ENNReal.toReal_ofReal (GenContFract.genGaussDensity_nonneg hx ht.1),
    forwardLogObs_apply, ite_eq_left htIoc, GenContFract.genGaussDensity_def]
  ring

/-- For `x > 0`, the integral of `forwardLogObs x` against `GenContFract.genGaussMeasure x` equals
`(1 / Real.log ((x + 1) / x)) * ∫ t in 0..1, Real.log (x / t ^ 2) / (x + t)`. -/
theorem integral_forwardLogObs {x : ℝ} (hx : 0 < x) :
    ∫ t, forwardLogObs x t ∂(GenContFract.genGaussMeasure x) =
      (1 / Real.log ((x + 1) / x)) * ∫ t in (0 : ℝ)..1, Real.log (x / t ^ 2) / (x + t) := by
  rw [GenContFract.genGaussMeasure_def, integral_withDensity_eq_integral_toReal_smul
    ((GenContFract.measurable_genGaussDensity x).ennreal_ofReal)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun t : ℝ ↦
      (ENNReal.ofReal (GenContFract.genGaussDensity x t)).toReal • forwardLogObs x t) =ᵐ[
      volume.restrict (Icc 0 1)]
      fun t : ℝ ↦ GenContFract.genGaussNormConst x * (Real.log (x / t ^ 2) / (x + t)) := by
    have hne : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), t ≠ 0 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null (fun a ha ↦ by simpa using ha.1) Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with t ht ht0
    have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    rw [smul_eq_mul, ENNReal.toReal_ofReal (GenContFract.genGaussDensity_nonneg hx ht.1),
      forwardLogObs_apply, ite_eq_left htIoc, GenContFract.genGaussDensity_def]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, genGaussNormConst_eq_one_div_log hx]

/-! ### Good orbits and upper entropy bound -/

/-- For `x > 0`, almost every point with respect to `GenContFract.genGaussMeasure x` has its
entire `forwardGaussMap x`-orbit in `(0, 1]`. -/
theorem ae_orbit_mem_Ioc {x : ℝ} (hx : 0 < x) :
    ∀ᵐ t ∂(GenContFract.genGaussMeasure x),
      ∀ k : ℕ, (forwardGaussMap x)^[k] t ∈ Ioc 0 1 := by
  have hIoc : ∀ᵐ t ∂(GenContFract.genGaussMeasure x), t ∈ Ioc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hsub : (Ioc (0 : ℝ) 1)ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ {0} := fun t ht ↦ by
      by_cases ht0 : t = 0
      · exact Or.inr ht0
      · exact Or.inl fun hIcc ↦ ht ⟨lt_of_le_of_ne hIcc.1 (Ne.symm ht0), hIcc.2⟩
    exact measure_mono_null hsub (measure_union_null (GenContFract.genGaussMeasure_compl_Icc x)
      (GenContFract.genGaussMeasure_singleton x 0))
  have hnz : ∀ k : ℕ, ∀ᵐ t ∂(GenContFract.genGaussMeasure x),
      (forwardGaussMap x)^[k] t ≠ 0 := fun k ↦ by
    rw [ae_iff]
    have heq : {a : ℝ | ¬ (forwardGaussMap x)^[k] a ≠ 0} = (forwardGaussMap x)^[k] ⁻¹' {0} := by
      ext a
      simp
    rw [heq, (measurePreserving_iterate_forwardGaussMap hx k).measure_preimage
      (measurableSet_singleton 0).nullMeasurableSet]
    exact GenContFract.genGaussMeasure_singleton x 0
  filter_upwards [hIoc, ae_all_iff.mpr hnz] with t ht0 htk k
  cases k with
  | zero => exact ht0
  | succ m =>
    rw [Function.iterate_succ_apply']
    have hco := forwardGaussMap_mem_Ico x ((forwardGaussMap x)^[m] t)
    have hne : forwardGaussMap x ((forwardGaussMap x)^[m] t) ≠ 0 := by
      simpa [Function.iterate_succ_apply'] using htk (m + 1)
    exact ⟨lt_of_le_of_ne hco.1 (Ne.symm hne), hco.2.le⟩

private lemma dynamicalPartitionEntropy_forwardTruncPartition_le {x : ℝ} (hx : 1 ≤ x) (M : ℕ) :
    dynamicalPartitionEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x)
        (forwardTruncPartition x M) ≤
      (1 / Real.log ((x + 1) / x)) * ∫ t in (0 : ℝ)..1, Real.log (x / t ^ 2) / (x + t) := by
  have hx0 : 0 < x := by linarith
  set μ := GenContFract.genGaussMeasure x
  set T := forwardGaussMap x
  set P := forwardTruncPartition x M
  have : IsProbabilityMeasure μ := GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  have hT : MeasurePreserving T μ μ := measurePreserving_forwardGaussMap hx0
  have hP_meas : ∀ A ∈ P.parts, MeasurableSet A :=
    fun _ hA ↦ measurableSet_of_mem_forwardTruncPartition hx0 M hA
  set H := (1 / Real.log ((x + 1) / x)) * ∫ t in (0 : ℝ)..1, Real.log (x / t ^ 2) / (x + t)
  set c₁ := GenContFract.genGaussNormConst x / (16 * (x + 1))
  have hc₁_pos : 0 < c₁ := by
    have := GenContFract.genGaussNormConst_pos hx0
    positivity
  have hbound : ∀ n : ℕ, 1 ≤ n →
      partitionEntropy μ (P.dynamicalRefinement T n) ≤ -Real.log c₁ + (n : ℝ) * H := by
    intro n hn
    have hPn_meas : ∀ A ∈ (P.dynamicalRefinement T n).parts, MeasurableSet A :=
      fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP_meas hT.measurable n
    have hae : ∀ᵐ t ∂μ, infoFun μ (P.dynamicalRefinement T n) t ≤
        -Real.log c₁ + ∑ k : Fin n, forwardLogObs x (T^[k.1] t) := by
      filter_upwards [ae_orbit_mem_Ioc hx0] with t ht
      have hsup : (⋃ C ∈ (P.dynamicalRefinement T n).parts, C) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using (P.dynamicalRefinement T n).sup_parts
      obtain ⟨A, hA_parts, htA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ t)
      have hA_eq : A = {s : ℝ | ∀ k < n, forwardTruncIndex x M (T^[k] s) =
          forwardTruncIndex x M (T^[k] t)} := by
        dsimp only [P] at hA_parts
        rw [forwardTruncPartition_apply] at hA_parts
        exact mem_parts_dynamicalRefinement_ofFibers (forwardTruncIndex x M) T n hA_parts htA
      let u : Fin n → ℕ := fun k ↦ forwardDigit x (T^[k.1] t) - 1
      have htC : t ∈ forwardCylinder x n u := by
        rw [mem_forwardCylinder_iff]
        refine ⟨ht 0, fun k ↦ ?_⟩
        have hpos : 1 ≤ forwardDigit x ((forwardGaussMap x)^[k.1] t) :=
          forwardDigit_pos (ht k.1).1
        dsimp only [u, T]
        omega
      have hcyl_sub : forwardCylinder x n u ⊆ A := by
        intro s hs
        rw [hA_eq, mem_ofPred_eq]
        intro k hk
        have hks : T^[k] s ∈ Ioc 0 1 :=
          (mem_forwardCylinder_iff x (n - k) _ _ |>.mp
            (iterate_mem_forwardCylinder_of_mem hx0 hs k hk)).1
        have hdig_s : forwardDigit x (T^[k] s) = u ⟨k, hk⟩ + 1 :=
          (mem_forwardCylinder_iff x n u s |>.mp hs).2 ⟨k, hk⟩
        have hpos_t : 1 ≤ forwardDigit x (T^[k] t) := forwardDigit_pos (ht k).1
        have hdig_eq : forwardDigit x (T^[k] s) = forwardDigit x (T^[k] t) := by
          dsimp only [u] at hdig_s
          omega
        exact forwardTruncIndex_eq_of_mem_Ioc_of_digit_eq M hks (ht k) hdig_eq
      have hcyl_le : μ.real (forwardCylinder x n u) ≤ μ.real A := measureReal_mono hcyl_sub
      have hcyl_low := (genGaussMeasure_real_forwardCylinder_bounds hx n u).1
      have hprod_eq := prod_forwardGaussMap_deriv_eq_of_mem_forwardCylinder hx0 u htC
      have hprod_pos : 0 < ∏ k : Fin n, x / (T^[k.1] t) ^ 2 := by
        refine Finset.prod_pos fun k _ ↦ div_pos hx0 (sq_pos_of_pos (ht k.1).1)
      have hq_pos : 0 < (forwardConvQ x n u) ^ 2 / x ^ n :=
        div_pos (sq_pos_of_pos (forwardConvQ_pos hx0 n u)) (pow_pos hx0 n)
      have hprod_ge : (forwardConvQ x n u) ^ 2 / x ^ n ≤ ∏ k : Fin n, x / (T^[k.1] t) ^ 2 := by
        rw [hprod_eq]
        have hq := forwardConvQ_pos hx0 n u
        have hqp := forwardConvQPrev_nonneg hx0 n u
        have hTn0 : 0 ≤ T^[n] t := (ht n).1.le
        have hsum_ge : forwardConvQ x n u ≤
            forwardConvQ x n u + (T^[n] t) * forwardConvQPrev x n u := by nlinarith
        have hsq_le : (forwardConvQ x n u) ^ 2 ≤
            (forwardConvQ x n u + (T^[n] t) * forwardConvQPrev x n u) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_right hsq_le (pow_nonneg hx0.le n)
      have hinv_le : (1 / 4 : ℝ) * (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹ ≤
          x ^ n / (forwardConvQ x n u) ^ 2 := by
        have hrec : (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹ ≤
            ((forwardConvQ x n u) ^ 2 / x ^ n)⁻¹ := inv_anti₀ hq_pos hprod_ge
        rw [inv_div] at hrec
        have hquarter : (1 / 4 : ℝ) * (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹ ≤
            (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹ :=
          mul_le_of_le_one_left (inv_nonneg.mpr hprod_pos.le) (by norm_num)
        exact hquarter.trans hrec
      have hmain_low : c₁ * (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹ ≤ μ.real A := by
        have hc₀ : 0 < GenContFract.genGaussNormConst x / (4 * (x + 1)) := by
          have := GenContFract.genGaussNormConst_pos hx0; positivity
        have h1 : (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
            ((1 / 4 : ℝ) * (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹) =
            c₁ * (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹ := by
          dsimp only [c₁]
          have hx1 : (x + 1 : ℝ) ≠ 0 := by linarith
          field_simp [hx1]
          ring
        calc c₁ * (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹
            = (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
                ((1 / 4 : ℝ) * (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹) := h1.symm
          _ ≤ (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
                (x ^ n / (forwardConvQ x n u) ^ 2) := mul_le_mul_of_nonneg_left hinv_le hc₀.le
          _ ≤ μ.real (forwardCylinder x n u) := hcyl_low
          _ ≤ μ.real A := hcyl_le
      have hlhs_pos : 0 < c₁ * (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹ :=
        mul_pos hc₁_pos (inv_pos.mpr hprod_pos)
      have hlog_le : -Real.log (μ.real A) ≤
          -Real.log (c₁ * (∏ k : Fin n, x / (T^[k.1] t) ^ 2)⁻¹) :=
        neg_le_neg (Real.log_le_log hlhs_pos hmain_low)
      rw [infoFun_apply_of_mem μ hA_parts htA]
      refine hlog_le.trans_eq ?_
      rw [Real.log_mul hc₁_pos.ne' (inv_pos.mpr hprod_pos).ne', Real.log_inv,
        Real.log_prod fun k _ ↦ (div_pos hx0 (sq_pos_of_pos (ht k.1).1)).ne']
      have hsum_eq : ∑ k : Fin n, Real.log (x / (T^[k.1] t) ^ 2) =
          ∑ k : Fin n, forwardLogObs x (T^[k.1] t) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [forwardLogObs_apply, ite_eq_left (ht k.1)]
      rw [hsum_eq]
      ring
    have hint_term : ∀ k : Fin n, Integrable (fun t : ℝ ↦ forwardLogObs x (T^[k.1] t)) μ :=
      fun k ↦ ((hT.iterate k.1).integrable_comp
        (measurable_forwardLogObs x).aestronglyMeasurable).mpr (integrable_forwardLogObs hx0)
    have hint_rhs : Integrable
        (fun t : ℝ ↦ -Real.log c₁ + ∑ k : Fin n, forwardLogObs x (T^[k.1] t)) μ :=
      (integrable_const _).add (integrable_finsetSum Finset.univ fun k _ ↦ hint_term k)
    have hint_eq : ∀ k : Fin n, ∫ t, forwardLogObs x (T^[k.1] t) ∂μ = H := fun k ↦ by
      have hmp := hT.iterate k.1
      dsimp only [H]
      change ∫ t, forwardLogObs x (T^[k.1] t) ∂μ = _
      rw [← integral_forwardLogObs hx0,
        ← integral_map hmp.measurable.aemeasurable
          (measurable_forwardLogObs x).aestronglyMeasurable,
        hmp.map_eq]
    have hle := integral_mono_ae (integrable_infoFun μ hPn_meas) hint_rhs hae
    rw [integral_infoFun_eq_partitionEntropy μ hPn_meas,
      integral_add (integrable_const _) (integrable_finsetSum _ fun k _ ↦ hint_term k),
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_finsetSum _ fun k _ ↦ hint_term k] at hle
    have hsumH : ∑ k : Fin n, ∫ t, forwardLogObs x (T^[k.1] t) ∂μ = (n : ℝ) * H := by
      simp_rw [hint_eq]
      simp [Finset.sum_const, nsmul_eq_mul]
    rwa [hsumH] at hle
  have htend_rhs : Tendsto (fun n : ℕ ↦ -Real.log c₁ / (n : ℝ) + H) atTop (𝓝 (0 + H)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add_const H
  rw [zero_add] at htend_rhs
  refine le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hP_meas) htend_rhs
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ)
      ≤ (-Real.log c₁ + (n : ℝ) * H) / (n : ℝ) :=
        div_le_div_of_nonneg_right (hbound n hn) hn_pos.le
    _ = -Real.log c₁ / (n : ℝ) + H := by
        rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']

/-! ### Finite-cylinder approximation and upper Kolmogorov–Sinai entropy bound -/

private lemma condPartitionEntropy_bipartition_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B V : Set ℝ} (hB : MeasurableSet B) (hV : MeasurableSet V) :
    condPartitionEntropy μ (Finpartition.bipartition B) (Finpartition.bipartition V) ≤
      μ.real (V \ B) + Real.negMulLog (μ.real (V \ B)) +
        μ.real (B \ V) + Real.negMulLog (μ.real (B \ V)) := by
  have hterm_le : ∀ {p r : ℝ}, 0 ≤ p → 0 ≤ r → p + r ≤ 1 →
      Real.negMulLog p + Real.negMulLog r - Real.negMulLog (p + r) ≤ r + Real.negMulLog r := by
    intro p r hp hr hpr1
    rcases eq_or_lt_of_le (add_nonneg hp hr) with h0 | hu
    · have hp0 : p = 0 := by linarith
      have hr0 : r = 0 := by linarith
      simp [hp0, hr0]
    · set u := p + r
      have hp_eq : p = u * (p / u) := (mul_div_cancel₀ _ hu.ne').symm
      have hr_eq : r = u * (r / u) := (mul_div_cancel₀ _ hu.ne').symm
      have h1 : Real.negMulLog p = (p / u) * Real.negMulLog u + u * Real.negMulLog (p / u) := by
        conv_lhs => rw [hp_eq]
        exact Real.negMulLog_mul u (p / u)
      have h2 : Real.negMulLog r = (r / u) * Real.negMulLog u + u * Real.negMulLog (r / u) := by
        conv_lhs => rw [hr_eq]
        exact Real.negMulLog_mul u (r / u)
      have hsum_pr : p / u + r / u = 1 := by
        rw [← add_div, div_self hu.ne']
      have hsplit : Real.negMulLog p + Real.negMulLog r - Real.negMulLog u =
          u * Real.negMulLog (p / u) + u * Real.negMulLog (r / u) := by
        have hlin : (p / u) * Real.negMulLog u + (r / u) * Real.negMulLog u = Real.negMulLog u := by
          rw [← add_mul, hsum_pr, one_mul]
        linarith
      have hfirst : u * Real.negMulLog (p / u) ≤ r := by
        have hle := Real.negMulLog_le_one_sub_self (div_nonneg hp hu.le)
        calc u * Real.negMulLog (p / u) ≤ u * (1 - p / u) :=
              mul_le_mul_of_nonneg_left hle hu.le
          _ = u - p := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hu.ne']
          _ = r := by dsimp only [u]; ring
      have hsecond : u * Real.negMulLog (r / u) ≤ Real.negMulLog r := by
        rcases eq_or_lt_of_le hr with rfl | hr_pos
        · simp
        · have hlog_u : Real.log u ≤ 0 := Real.log_nonpos hu.le hpr1
          rw [Real.negMulLog, Real.negMulLog, Real.log_div hr_pos.ne' hu.ne']
          have heq : u * (-(r / u) * (Real.log r - Real.log u)) =
              -r * Real.log r + r * Real.log u := by
            field_simp [hu.ne']
            ring
          rw [heq]
          linarith [mul_nonpos_of_nonneg_of_nonpos hr_pos.le hlog_u]
      linarith
  have hpartV : partitionEntropy μ (Finpartition.bipartition V) =
      Real.negMulLog (μ.real V) + Real.negMulLog (μ.real Vᶜ) := by
    rw [partitionEntropy_def, Finpartition.parts_bipartition]
    have huniv_ne : (Set.univ : Set ℝ) ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨(0 : ℝ), Set.mem_univ 0⟩
    by_cases hV_empty : V = ∅
    · subst hV_empty
      have heq : ({(∅ : Set ℝ), (∅ : Set ℝ)ᶜ} : Finset (Set ℝ)).erase ⊥ = {Set.univ} := by
        ext s
        simp only [Set.bot_eq_empty, Set.compl_empty, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hs, rfl | rfl⟩
          · exact absurd rfl hs
          · rfl
        · rintro rfl
          exact ⟨huniv_ne, Or.inr rfl⟩
      rw [heq, Finset.sum_singleton, Set.compl_empty, probReal_univ, measureReal_empty,
        Real.negMulLog_zero, Real.negMulLog_one, zero_add]
    · by_cases hVc_empty : Vᶜ = ∅
      · have hVu : V = Set.univ := by rw [← compl_compl V, hVc_empty, Set.compl_empty]
        subst hVu
        have heq : ({(Set.univ : Set ℝ), (Set.univ : Set ℝ)ᶜ} : Finset (Set ℝ)).erase ⊥ =
            {Set.univ} := by
          ext s
          simp only [Set.bot_eq_empty, Set.compl_univ, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hs, rfl | rfl⟩
            · rfl
            · exact absurd rfl hs
          · rintro rfl
            exact ⟨huniv_ne, Or.inl rfl⟩
        rw [heq, Finset.sum_singleton, Set.compl_univ, probReal_univ, measureReal_empty,
          Real.negMulLog_one, Real.negMulLog_zero, add_zero]
      · have hne : V ≠ Vᶜ := fun h ↦ by
          by_cases h0 : (0 : ℝ) ∈ V
          · have h0c : (0 : ℝ) ∈ Vᶜ := h ▸ h0
            exact h0c h0
          · have h0c : (0 : ℝ) ∈ Vᶜ := h0
            rw [← h] at h0c
            exact h0 h0c
        have hnot : (⊥ : Set ℝ) ∉ ({V, Vᶜ} : Finset (Set ℝ)) := by
          simp only [Set.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h) <;> [exact hV_empty h.symm; exact hVc_empty h.symm]
        rw [Finset.erase_eq_of_notMem hnot, Finset.sum_pair hne]
  have hinf_le : partitionEntropy μ (Finpartition.bipartition B ⊓ Finpartition.bipartition V) ≤
      Real.negMulLog (μ.real (B ∩ V)) + Real.negMulLog (μ.real (B \ V)) +
        Real.negMulLog (μ.real (V \ B)) + Real.negMulLog (μ.real (Bᶜ ∩ Vᶜ)) := by
    rw [partitionEntropy_def, Finpartition.parts_inf]
    set S : Finset (Set ℝ) := {B ∩ V, B \ V, V \ B, Bᶜ ∩ Vᶜ}
    have hsub : (((Finpartition.bipartition B).parts ×ˢ (Finpartition.bipartition V).parts).image
        fun x : Set ℝ × Set ℝ ↦ x.1 ∩ x.2).erase ⊥ ⊆ S := by
      intro C hC
      rw [Finset.mem_erase, Finset.mem_image] at hC
      rcases hC with ⟨_, ⟨⟨A, D⟩, hAD, rfl⟩⟩
      rw [Finset.mem_product, Finpartition.parts_bipartition, Finpartition.parts_bipartition] at hAD
      have hA_mem : A = B ∨ A = Bᶜ := by
        simpa using Finset.mem_insert.mp (Finset.erase_subset _ _ hAD.1)
      have hD_mem : D = V ∨ D = Vᶜ := by
        simpa using Finset.mem_insert.mp (Finset.erase_subset _ _ hAD.2)
      rcases hA_mem with rfl | rfl <;> rcases hD_mem with rfl | rfl
      · simp [S]
      · simp [S, Set.sdiff_eq]
      · simp [S, Set.sdiff_eq, Set.inter_comm]
      · simp [S]
    have hnn : ∀ C ∈ S, 0 ≤ Real.negMulLog (μ.real C) := fun C _ ↦
      Real.negMulLog_nonneg measureReal_nonneg
        ((measureReal_mono (Set.subset_univ C)).trans_eq probReal_univ)
    have hsum_insert_le : ∀ (a : Set ℝ) (T : Finset (Set ℝ)), 0 ≤ Real.negMulLog (μ.real a) →
        ∑ C ∈ insert a T, Real.negMulLog (μ.real C) ≤
          Real.negMulLog (μ.real a) + ∑ C ∈ T, Real.negMulLog (μ.real C) := by
      intro a T ha
      by_cases hmem : a ∈ T
      · rw [Finset.insert_eq_of_mem hmem]
        linarith
      · rw [Finset.sum_insert hmem]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun C hCS _ ↦ hnn C hCS).trans ?_
    have h1 := hsum_insert_le (B ∩ V) {B \ V, V \ B, Bᶜ ∩ Vᶜ} (hnn _ (by simp [S]))
    have h2 := hsum_insert_le (B \ V) {V \ B, Bᶜ ∩ Vᶜ} (hnn _ (by simp [S]))
    have h3 := hsum_insert_le (V \ B) {Bᶜ ∩ Vᶜ} (hnn _ (by simp [S]))
    have h4 : ∑ C ∈ ({Bᶜ ∩ Vᶜ} : Finset (Set ℝ)), Real.negMulLog (μ.real C) =
        Real.negMulLog (μ.real (Bᶜ ∩ Vᶜ)) := Finset.sum_singleton _ _
    change ∑ C ∈ insert (B ∩ V) (insert (B \ V) (insert (V \ B) {Bᶜ ∩ Vᶜ})),
        Real.negMulLog (μ.real C) ≤ _
    linarith
  have hsplitV : μ.real (B ∩ V) + μ.real (V \ B) = μ.real V := by
    rw [Set.inter_comm B V]
    exact measureReal_inter_add_sdiff hB
  have hsplitVc : μ.real (Bᶜ ∩ Vᶜ) + μ.real (B \ V) = μ.real Vᶜ := by
    have h1 : Vᶜ ∩ B = B \ V := by ext t; simp [and_comm, Set.sdiff_eq]
    have h2 : Vᶜ \ B = Bᶜ ∩ Vᶜ := by ext t; simp [and_comm]
    have hm := measureReal_inter_add_sdiff (μ := μ) hB (s := Vᶜ)
    rw [h1, h2] at hm
    linarith
  have hV_le_one : μ.real V ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hVc_le_one : μ.real Vᶜ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hb1 := hterm_le (measureReal_nonneg (μ := μ) (s := B ∩ V))
    (measureReal_nonneg (μ := μ) (s := V \ B)) (hsplitV.symm ▸ hV_le_one)
  have hb2 := hterm_le (measureReal_nonneg (μ := μ) (s := Bᶜ ∩ Vᶜ))
    (measureReal_nonneg (μ := μ) (s := B \ V)) (hsplitVc.symm ▸ hVc_le_one)
  rw [hsplitV] at hb1
  rw [hsplitVc] at hb2
  rw [condPartitionEntropy_def, hpartV]
  linarith

private lemma dynamicalRefinement_forwardTruncPartition_le_bipartition {x : ℝ} (hx : 0 < x)
    (M : ℕ) {n : ℕ} (hn : 1 ≤ n) (S : Set (Fin n → Fin M)) :
    (forwardTruncPartition x M).dynamicalRefinement (forwardGaussMap x) n ≤
      Finpartition.bipartition (⋃ u ∈ S, forwardCylinder x n (fun k ↦ (u k : ℕ))) := by
  classical
  set T := forwardGaussMap x
  set A : Set ℝ := ⋃ u ∈ S, forwardCylinder x n (fun k ↦ (u k : ℕ))
  intro C hC
  obtain ⟨t, htC⟩ := Set.nonempty_iff_ne_empty.mpr
    (((forwardTruncPartition x M).dynamicalRefinement T n).ne_bot hC)
  have hC_eq : C = {s : ℝ | ∀ k < n, forwardTruncIndex x M (T^[k] s) =
      forwardTruncIndex x M (T^[k] t)} := by
    rw [forwardTruncPartition_apply] at hC
    exact mem_parts_dynamicalRefinement_ofFibers (forwardTruncIndex x M) T n hC htC
  by_cases hM : ∀ k : Fin n, (forwardTruncIndex x M (T^[k.1] t)).1 < M
  · let u : Fin n → Fin M := fun k ↦ ⟨(forwardTruncIndex x M (T^[k.1] t)).1, hM k⟩
    have hC_cyl : C = forwardCylinder x n (fun k ↦ (u k : ℕ)) := by
      ext s
      rw [hC_eq, mem_ofPred_eq, mem_forwardCylinder_iff]
      constructor
      · intro hs
        have hIoc : ∀ k : Fin n, T^[k.1] s ∈ Ioc (x / (x + ((u k : ℕ) : ℝ) + 1))
            (x / (x + ((u k : ℕ) : ℝ))) := fun k ↦ by
          have hk := hs k.1 k.isLt
          have hu_cast : forwardTruncIndex x M (T^[k.1] t) = (u k).castSucc := Fin.ext rfl
          rw [hu_cast] at hk
          exact (forwardTruncIndex_eq_castSucc_iff hx (u k)).mp hk
        have hsub : ∀ k : Fin n, T^[k.1] s ∈ Ioc 0 1 := fun k ↦ by
          have hmem := hIoc k
          have h0 : 0 < x + ((u k : ℕ) : ℝ) := by positivity
          have h1 : 0 < x + ((u k : ℕ) : ℝ) + 1 := by positivity
          exact ⟨lt_trans (div_pos hx h1) hmem.1,
            hmem.2.trans ((div_le_one h0).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (u k).1]))⟩
        refine ⟨by simpa using hsub ⟨0, hn⟩, fun k ↦ ?_⟩
        exact (forwardDigit_eq_add_one_iff_mem_Ioc hx (hsub k) (u k : ℕ)).mpr (hIoc k)
      · rintro ⟨hs0, hsdig⟩ k hk
        have hs' : s ∈ forwardCylinder x n (fun j ↦ (u j : ℕ)) :=
          (mem_forwardCylinder_iff x n _ s).mpr ⟨hs0, hsdig⟩
        have hks : T^[k] s ∈ Ioc 0 1 :=
          (mem_forwardCylinder_iff x (n - k) _ _ |>.mp
            (iterate_mem_forwardCylinder_of_mem hx hs' k hk)).1
        have hIoc : T^[k] s ∈ Ioc (x / (x + ((u ⟨k, hk⟩ : ℕ) : ℝ) + 1))
            (x / (x + ((u ⟨k, hk⟩ : ℕ) : ℝ))) :=
          (forwardDigit_eq_add_one_iff_mem_Ioc hx hks (u ⟨k, hk⟩ : ℕ)).mp (hsdig ⟨k, hk⟩)
        have hidx : forwardTruncIndex x M (T^[k] s) = (u ⟨k, hk⟩).castSucc :=
          (forwardTruncIndex_eq_castSucc_iff hx (u ⟨k, hk⟩)).mpr hIoc
        exact hidx.trans (Fin.ext rfl)
    by_cases huS : u ∈ S
    · have hCA : C ⊆ A := by
        dsimp only [A]
        rw [hC_cyl]
        exact Set.subset_biUnion_of_mem
          (u := fun v : Fin n → Fin M ↦ forwardCylinder x n (fun k ↦ (v k : ℕ))) huS
      have hAne : A ≠ ⊥ := Set.nonempty_iff_ne_empty.mp ⟨t, hCA htC⟩
      exact ⟨A, Finpartition.mem_bipartition_of_ne_bot hAne, hCA⟩
    · have hCAc : C ⊆ Aᶜ := by
        intro s hs hA
        rw [hC_cyl] at hs
        simp only [A, Set.mem_iUnion, exists_prop] at hA
        rcases hA with ⟨v, hvS, hsv⟩
        have hne_val : (fun k ↦ (v k : ℕ)) ≠ (fun k ↦ (u k : ℕ)) := fun h ↦ huS <| by
          have hvu : v = u := funext fun k ↦ Fin.ext (congrFun h k)
          exact hvu ▸ hvS
        exact (pairwiseDisjoint_forwardCylinder x n hne_val).notMem_of_mem_left hsv hs
      have hAcne : Aᶜ ≠ ⊥ := Set.nonempty_iff_ne_empty.mp ⟨t, hCAc htC⟩
      have hAc_mem : Aᶜ ∈ (Finpartition.bipartition A).parts := by
        rw [Finpartition.parts_bipartition]
        exact Finset.mem_erase.mpr ⟨hAcne, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      exact ⟨Aᶜ, hAc_mem, hCAc⟩
  · push Not at hM
    obtain ⟨k, hk⟩ := hM
    have hlt_M1 := (forwardTruncIndex x M (T^[k.1] t)).isLt
    have hlast : forwardTruncIndex x M (T^[k.1] t) = Fin.last M := by
      rw [Fin.ext_iff, Fin.val_last]
      omega
    have hCAc : C ⊆ Aᶜ := by
      intro s hs hA
      rw [hC_eq, mem_ofPred_eq] at hs
      have hslast : forwardTruncIndex x M (T^[k.1] s) = Fin.last M := (hs k.1 k.isLt).trans hlast
      have hnot_trunc : T^[k.1] s ∉ Ioc (x / (x + (M : ℝ))) 1 :=
        (forwardTruncIndex_eq_last_iff hx M).mp hslast
      simp only [A, Set.mem_iUnion, exists_prop] at hA
      rcases hA with ⟨v, _, hsv⟩
      have hks : T^[k.1] s ∈ Ioc 0 1 :=
        (mem_forwardCylinder_iff x (n - k.1) _ _ |>.mp
          (iterate_mem_forwardCylinder_of_mem hx hsv k.1 k.isLt)).1
      have hdig : forwardDigit x (T^[k.1] s) = (v k : ℕ) + 1 :=
        (mem_forwardCylinder_iff x n _ s |>.mp hsv).2 k
      have hdig_le : forwardDigit x (T^[k.1] s) ≤ M := by
        rw [hdig]
        exact (v k).isLt
      exact hnot_trunc ((mem_Ioc_trunc_iff hx M).mp ⟨hks.1, hks.2, hdig_le⟩)
    have hAcne : Aᶜ ≠ ⊥ := Set.nonempty_iff_ne_empty.mp ⟨t, hCAc htC⟩
    have hAc_mem : Aᶜ ∈ (Finpartition.bipartition A).parts := by
      rw [Finpartition.parts_bipartition]
      exact Finset.mem_erase.mpr ⟨hAcne, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact ⟨Aᶜ, hAc_mem, hCAc⟩

private lemma exists_isCompact_subset_measure_sdiff_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {E : Set ℝ} (hE : MeasurableSet E) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set ℝ, K ⊆ E ∧ IsCompact K ∧ μ (E \ K) ≤ ENNReal.ofReal η := by
  by_cases hE0 : μ E = 0
  · refine ⟨∅, Set.empty_subset E, isCompact_empty, ?_⟩
    rw [Set.sdiff_empty, hE0]
    exact bot_le
  · have hE_ne_top : μ E ≠ ⊤ := measure_ne_top μ E
    have hr : μ E - ENNReal.ofReal η < μ E :=
      ENNReal.sub_lt_self hE_ne_top hE0 (ENNReal.ofReal_pos.mpr hη).ne'
    obtain ⟨K, hKE, hK_comp, hK_lt⟩ :=
      MeasurableSet.exists_lt_isCompact_of_ne_top hE hE_ne_top hr
    refine ⟨K, hKE, hK_comp, ?_⟩
    rw [measure_sdiff hKE hK_comp.measurableSet.nullMeasurableSet (measure_ne_top μ K)]
    exact tsub_le_iff_left.mpr (add_comm (μ K) _ ▸ tsub_le_iff_left.mp hK_lt.le)

private lemma exists_cylinder_approx_partition {x : ℝ} (hx : 1 ≤ x)
    (R : Finpartition (Set.univ : Set ℝ)) (hR : ∀ B ∈ R.parts, MeasurableSet B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n M : ℕ) (S : Set ℝ → Set (Fin n → Fin M)), 1 ≤ n ∧
      ∀ B ∈ R.parts,
        (GenContFract.genGaussMeasure x).real
            (B ∆ ⋃ u ∈ S B, forwardCylinder x n (fun k ↦ (u k : ℕ))) < δ := by
  classical
  have hx0 : 0 < x := by linarith
  set μ := GenContFract.genGaussMeasure x
  have : IsProbabilityMeasure μ := GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  have hB_one : ∀ B : R.parts, ∃ (K L : Set ℝ) (N : ℕ),
      K ⊆ B.1 ∧ IsCompact K ∧ μ (B.1 \ K) ≤ ENNReal.ofReal (δ / 4) ∧
      L ⊆ B.1ᶜ ∧ IsCompact L ∧ μ (B.1ᶜ \ L) ≤ ENNReal.ofReal (δ / 4) ∧
      ∀ n : ℕ, N ≤ n →
        μ.real (B.1 ∆ ⋃ u ∈ {u : Fin n → ℕ | (forwardCylinder x n u ∩ K).Nonempty},
          forwardCylinder x n u) ≤ δ / 2 := by
    intro B
    have hBm : MeasurableSet B.1 := hR B.1 B.2
    obtain ⟨K, hKB, hK_comp, hK_le⟩ :=
      exists_isCompact_subset_measure_sdiff_le (μ := μ) hBm (by linarith : 0 < δ / 4)
    obtain ⟨L, hLBc, hL_comp, hL_le⟩ :=
      exists_isCompact_subset_measure_sdiff_le (μ := μ) hBm.compl (by linarith : 0 < δ / 4)
    set U : Set ℝ := Lᶜ
    have hU_open : IsOpen U := hL_comp.isClosed.isOpen_compl
    have hBU : B.1 ⊆ U := fun t htB htL ↦ hLBc htL htB
    obtain ⟨r, hr_pos, hr_sub⟩ := hK_comp.exists_cthickening_subset_open hU_open (hKB.trans hBU)
    have hfib_ev : ∀ᶠ n in atTop, (1 : ℝ) / (Nat.fib (n + 1) : ℝ) ^ 2 < r :=
      tendsto_inv_fib_succ_sq (gt_mem_nhds hr_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hfib_ev
    refine ⟨K, L, N, hKB, hK_comp, hK_le, hLBc, hL_comp, hL_le, fun n hn ↦ ?_⟩
    set S_inf : Set (Fin n → ℕ) := {u | (forwardCylinder x n u ∩ K).Nonempty}
    set V : Set ℝ := ⋃ u ∈ S_inf, forwardCylinder x n u
    have hV_sub_U : V ⊆ U := by
      intro s hsV
      simp only [V, Set.mem_iUnion] at hsV
      rcases hsV with ⟨u, huS, hsu⟩
      rcases huS with ⟨t, htC, htK⟩
      have hdist : dist s t ≤ r := by
        rw [Real.dist_eq]
        exact (forwardCylinder_diam_le hx n u hsu htC).trans (hN n hn).le
      exact hr_sub (Metric.mem_cthickening_of_dist_le s t r K htK hdist)
    have hKV_null : μ (K \ V) = 0 := by
      have hsub : K \ V ⊆ (⋃ u : Fin n → ℕ, forwardCylinder x n u)ᶜ := by
        intro t ⟨htK, htV⟩ hu
        rcases Set.mem_iUnion.mp hu with ⟨u, htu⟩
        exact htV (Set.mem_biUnion ⟨t, htu, htK⟩ htu)
      exact measure_mono_null hsub (iUnion_forwardCylinder_compl_measure_zero hx0 n)
    have hBV_le : μ (B.1 \ V) ≤ ENNReal.ofReal (δ / 4) := by
      have hsub : B.1 \ V ⊆ (B.1 \ K) ∪ (K \ V) := fun t ⟨htB, htV⟩ ↦ by
        by_cases htK : t ∈ K
        · exact Or.inr ⟨htK, htV⟩
        · exact Or.inl ⟨htB, htK⟩
      calc μ (B.1 \ V) ≤ μ ((B.1 \ K) ∪ (K \ V)) := measure_mono hsub
        _ ≤ μ (B.1 \ K) + μ (K \ V) := measure_union_le _ _
        _ = μ (B.1 \ K) := by rw [hKV_null, add_zero]
        _ ≤ ENNReal.ofReal (δ / 4) := hK_le
    have hVB_le : μ (V \ B.1) ≤ ENNReal.ofReal (δ / 4) := by
      have hUB : U \ B.1 = B.1ᶜ \ L := by
        ext t
        simp only [U, Set.mem_sdiff, Set.mem_compl_iff]
        tauto
      exact (measure_mono (Set.sdiff_subset_sdiff_left hV_sub_U)).trans (hUB ▸ hL_le)
    have hsymm_le : μ (B.1 ∆ V) ≤ ENNReal.ofReal (δ / 2) := by
      rw [Set.symmDiff_def]
      calc μ ((B.1 \ V) ∪ (V \ B.1)) ≤ μ (B.1 \ V) + μ (V \ B.1) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := add_le_add hBV_le hVB_le
        _ = ENNReal.ofReal (δ / 2) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          ring_nf
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsymm_le
    rwa [ENNReal.toReal_ofReal (by linarith), ← measureReal_def] at hreal
  choose K L N hKB hK_comp hK_le hLBc hL_comp hL_le happrox_V using hB_one
  let n : ℕ := (Finset.univ.sup N) ⊔ 1
  have hn1 : 1 ≤ n := le_sup_right
  let W : ℕ → Set ℝ := fun M ↦ ⋃ u : Fin n → Fin M, forwardCylinder x n (fun k ↦ (u k : ℕ))
  have hW_mono : Monotone W := by
    intro M₁ M₂ hM t ht
    simp only [W, Set.mem_iUnion] at ht ⊢
    rcases ht with ⟨u, hu⟩
    exact ⟨Fin.castLE hM ∘ u, by simpa using hu⟩
  have hW_iUnion : (⋃ M : ℕ, W M) = ⋃ u : Fin n → ℕ, forwardCylinder x n u := by
    ext t
    simp only [W, Set.mem_iUnion]
    constructor
    · rintro ⟨M, u, hu⟩
      exact ⟨fun k ↦ (u k : ℕ), hu⟩
    · rintro ⟨u, hu⟩
      let M : ℕ := (Finset.univ.sup u) + 1
      have hu_lt : ∀ k : Fin n, u k < M := fun k ↦
        Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k))
      refine ⟨M, fun k ↦ ⟨u k, hu_lt k⟩, ?_⟩
      simpa using hu
  have hW_meas : ∀ M : ℕ, MeasurableSet (W M) := fun M ↦
    MeasurableSet.iUnion fun u ↦ measurableSet_forwardCylinder x n _
  have hW_lim : Tendsto (fun M : ℕ ↦ μ (W M)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hW_mono
    have huniv : μ (⋃ M : ℕ, W M) = 1 := by
      rw [hW_iUnion]
      exact (prob_compl_eq_zero_iff
        (MeasurableSet.iUnion fun u ↦ measurableSet_forwardCylinder x n u)).mp
        (iUnion_forwardCylinder_compl_measure_zero hx0 n)
    rwa [huniv] at ht
  have hWc_lim : Tendsto (fun M : ℕ ↦ μ.real (W M)ᶜ) atTop (𝓝 0) := by
    have hreal : Tendsto (fun M : ℕ ↦ μ.real (W M)) atTop (𝓝 1) := by
      have h1 := (ENNReal.tendsto_toReal (ENNReal.one_ne_top)).comp hW_lim
      simpa [measureReal_def, Function.comp_def] using h1
    have hsub : Tendsto (fun M : ℕ ↦ 1 - μ.real (W M)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hreal
    rw [sub_self] at hsub
    refine hsub.congr fun M ↦ ?_
    rw [measureReal_compl (hW_meas M), probReal_univ]
  obtain ⟨M, hM_lt⟩ := (hWc_lim.eventually (gt_mem_nhds (by linarith : 0 < δ / 2))).exists
  let S : Set ℝ → Set (Fin n → Fin M) := fun B ↦
    if hB : B ∈ R.parts then
      {u : Fin n → Fin M | ((fun k ↦ (u k : ℕ)) : Fin n → ℕ) ∈
        {v : Fin n → ℕ | (forwardCylinder x n v ∩ K ⟨B, hB⟩).Nonempty}}
    else ∅
  refine ⟨n, M, S, hn1, fun B hB ↦ ?_⟩
  let V : Set ℝ := ⋃ u ∈ {v : Fin n → ℕ | (forwardCylinder x n v ∩ K ⟨B, hB⟩).Nonempty},
    forwardCylinder x n u
  let A : Set ℝ := ⋃ u ∈ S B, forwardCylinder x n (fun k ↦ (u k : ℕ))
  have hA_eq : A = V ∩ W M := by
    ext t
    constructor
    · intro htA
      simp only [A, Set.mem_iUnion, exists_prop] at htA
      rcases htA with ⟨u, huS, htu⟩
      have hu_inf : (forwardCylinder x n (fun k ↦ (u k : ℕ)) ∩ K ⟨B, hB⟩).Nonempty := by
        simpa [S, hB] using huS
      exact ⟨Set.mem_biUnion hu_inf htu, Set.mem_iUnion.mpr ⟨u, htu⟩⟩
    · rintro ⟨htV, htW⟩
      simp only [V, Set.mem_iUnion, exists_prop] at htV
      rcases htV with ⟨v, hv_inf, htv⟩
      simp only [W, Set.mem_iUnion] at htW
      rcases htW with ⟨u, htu⟩
      have hvu : v = fun k ↦ (u k : ℕ) := by
        by_contra hne
        exact (pairwiseDisjoint_forwardCylinder x n hne).notMem_of_mem_left htv htu
      have huS : u ∈ S B := by
        simp only [S, dite_eq_left hB, Set.mem_ofPred_eq]
        exact hvu ▸ hv_inf
      exact Set.mem_biUnion huS htu
  have hVA_le : μ.real (V ∆ A) ≤ μ.real (W M)ᶜ := by
    refine measureReal_mono fun t ht ↦ ?_
    rw [hA_eq, Set.mem_symmDiff] at ht
    rcases ht with ⟨htV, htVW⟩ | ⟨htVW, htV⟩
    · exact fun htW ↦ htVW ⟨htV, htW⟩
    · exact False.elim (htV htVW.1)
  have hBV_le : μ.real (B ∆ V) ≤ δ / 2 :=
    happrox_V ⟨B, hB⟩ n
      ((Finset.le_sup (Finset.mem_univ (⟨B, hB⟩ : R.parts))).trans le_sup_left)
  have hBA_sub : B ∆ A ⊆ (B ∆ V) ∪ (V ∆ A) := fun t ht ↦ by
    rw [Set.mem_symmDiff] at ht
    rw [Set.mem_union, Set.mem_symmDiff, Set.mem_symmDiff]
    tauto
  calc μ.real (B ∆ A) ≤ μ.real ((B ∆ V) ∪ (V ∆ A)) := measureReal_mono hBA_sub
    _ ≤ μ.real (B ∆ V) + μ.real (V ∆ A) := measureReal_union_le _ _
    _ ≤ δ / 2 + μ.real (W M)ᶜ := add_le_add hBV_le hVA_le
    _ < δ / 2 + δ / 2 := by linarith
    _ = δ := by ring

private lemma finset_inf_bipartition_le (R : Finpartition (Set.univ : Set ℝ)) :
    R.parts.inf Finpartition.bipartition ≤ R := by
  classical
  intro C hC
  obtain ⟨t, htC⟩ := Set.nonempty_iff_ne_empty.mpr
    ((R.parts.inf Finpartition.bipartition).ne_bot hC)
  have hsup : (⋃ B ∈ R.parts, B) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
  obtain ⟨B, hB, htB⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ t)
  have hle : R.parts.inf Finpartition.bipartition ≤ Finpartition.bipartition B :=
    Finset.inf_le hB
  obtain ⟨D, hD, hCD⟩ := hle hC
  rw [Finpartition.parts_bipartition] at hD
  rcases Finset.mem_insert.mp (Finset.erase_subset _ _ hD) with hDB | hDc
  · exact ⟨B, hB, hDB ▸ hCD⟩
  · rw [Finset.mem_singleton] at hDc
    subst hDc
    exact absurd htB (hCD htC)

private lemma measurableSet_of_mem_finset_inf (S : Finset (Set ℝ))
    (P : Set ℝ → Finpartition (Set.univ : Set ℝ))
    (hP : ∀ B ∈ S, ∀ C ∈ (P B).parts, MeasurableSet C) :
    ∀ C ∈ (S.inf P).parts, MeasurableSet C := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro C hC
    rw [Finset.inf_empty] at hC
    have hCuniv := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC)
    exact hCuniv ▸ MeasurableSet.univ
  | @insert B S hB ih =>
    intro C hC
    rw [Finset.inf_insert] at hC
    refine Finpartition.measurableSet_of_mem_inf
      (hP B (Finset.mem_insert_self B S))
      (ih fun D hD ↦ hP D (Finset.mem_insert_of_mem hD)) hC

private lemma condPartitionEntropy_mono_left {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R R' Q : Finpartition (Set.univ : Set ℝ)}
    (hR : ∀ C ∈ R.parts, MeasurableSet C) (hQ : ∀ D ∈ Q.parts, MeasurableSet D)
    (hRR' : R ≤ R') :
    condPartitionEntropy μ R' Q ≤ condPartitionEntropy μ R Q := by
  rw [condPartitionEntropy_def, condPartitionEntropy_def]
  have hinf : R ⊓ Q ≤ R' ⊓ Q := inf_le_inf_right Q hRR'
  have hm : ∀ C ∈ (R ⊓ Q).parts, MeasurableSet C :=
    fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hR hQ hC
  linarith [partitionEntropy_anti (μ := μ) hm hinf]

private lemma condPartitionEntropy_finset_inf_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (S : Finset (Set ℝ)) (P₁ P₂ : Set ℝ → Finpartition (Set.univ : Set ℝ))
    (hP₁ : ∀ B ∈ S, ∀ C ∈ (P₁ B).parts, MeasurableSet C)
    (hP₂ : ∀ B ∈ S, ∀ C ∈ (P₂ B).parts, MeasurableSet C) :
    condPartitionEntropy μ (S.inf P₁) (S.inf P₂) ≤
      ∑ B ∈ S, condPartitionEntropy μ (P₁ B) (P₂ B) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [condPartitionEntropy_eq_zero_of_le μ (le_refl _)]
  | @insert B S hB ih =>
    rw [Finset.inf_insert, Finset.inf_insert, Finset.sum_insert hB]
    have hP₁B : ∀ C ∈ (P₁ B).parts, MeasurableSet C := hP₁ B (Finset.mem_insert_self B S)
    have hP₂B : ∀ C ∈ (P₂ B).parts, MeasurableSet C := hP₂ B (Finset.mem_insert_self B S)
    have hP₁S : ∀ C ∈ (S.inf P₁).parts, MeasurableSet C :=
      measurableSet_of_mem_finset_inf S P₁ fun D hD ↦ hP₁ D (Finset.mem_insert_of_mem hD)
    have hP₂S : ∀ C ∈ (S.inf P₂).parts, MeasurableSet C :=
      measurableSet_of_mem_finset_inf S P₂ fun D hD ↦ hP₂ D (Finset.mem_insert_of_mem hD)
    have hP₂inf : ∀ C ∈ (P₂ B ⊓ S.inf P₂).parts, MeasurableSet C :=
      fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hP₂B hP₂S hC
    have hsub := condPartitionEntropy_inf_le_add (μ := μ) hP₁B hP₁S hP₂inf
    have hleft := condPartitionEntropy_mono_right (μ := μ) hP₁B hP₂inf
      (inf_le_left : P₂ B ⊓ S.inf P₂ ≤ P₂ B)
    have hright := condPartitionEntropy_mono_right (μ := μ) hP₁S hP₂inf
      (inf_le_right : P₂ B ⊓ S.inf P₂ ≤ S.inf P₂)
    have ih' := ih (fun D hD ↦ hP₁ D (Finset.mem_insert_of_mem hD))
      (fun D hD ↦ hP₂ D (Finset.mem_insert_of_mem hD))
    linarith

/-- **Proposition 2.1(2) (upper Kolmogorov–Sinai entropy bound for `x ≥ 1`)**:
`h_{μ_x}(T_x) ≤ ENNReal.ofReal (forwardEntropy x)`. -/
theorem kolmogorovSinaiEntropy_forwardGaussMap_le {x : ℝ} (hx : 1 ≤ x) :
    kolmogorovSinaiEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x) ≤
      ENNReal.ofReal (forwardEntropy x) := by
  classical
  have hx0 : 0 < x := by linarith
  set μ := GenContFract.genGaussMeasure x
  set T := forwardGaussMap x
  have : IsProbabilityMeasure μ := GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  have hT : MeasurePreserving T μ μ := measurePreserving_forwardGaussMap hx0
  have huniv_ne : (Set.univ : Set ℝ) ≠ ⊥ :=
    Set.nonempty_iff_ne_empty.mp ⟨(0 : ℝ), Set.mem_univ 0⟩
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun R hR ↦ ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  have hcard_pos : 0 < (R.parts.card : ℝ) :=
    Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  let ε' : ℝ := ε / (R.parts.card : ℝ)
  have hε' : 0 < ε' := div_pos hε hcard_pos
  obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 4) (by linarith)
  let δ : ℝ := min (ε' / 4) δ₁
  have hδ : 0 < δ := lt_min (by linarith) hδ₁
  obtain ⟨n, M, S, hn, happrox⟩ := exists_cylinder_approx_partition hx R hR hδ
  let A : Set ℝ → Set ℝ := fun B ↦ ⋃ u ∈ S B, forwardCylinder x n (fun k ↦ (u k : ℕ))
  have hA_meas : ∀ B : Set ℝ, MeasurableSet (A B) := fun B ↦
    MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_forwardCylinder x n _
  let P := forwardTruncPartition x M
  let Q := P.dynamicalRefinement T n
  have hP_meas : ∀ C ∈ P.parts, MeasurableSet C :=
    fun _ hC ↦ measurableSet_of_mem_forwardTruncPartition hx0 M hC
  have hQ_meas : ∀ C ∈ Q.parts, MeasurableSet C :=
    fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP_meas hT.measurable n
  have hR_inf : R.parts.inf Finpartition.bipartition ≤ R := finset_inf_bipartition_le R
  have hQ_inf : Q ≤ R.parts.inf (fun B ↦ Finpartition.bipartition (A B)) :=
    Finset.le_inf fun B _ ↦ dynamicalRefinement_forwardTruncPartition_le_bipartition hx0 M hn (S B)
  have hR_inf_meas : ∀ C ∈ (R.parts.inf Finpartition.bipartition).parts, MeasurableSet C :=
    measurableSet_of_mem_finset_inf R.parts Finpartition.bipartition fun B hB _ hC ↦
      Finpartition.measurableSet_of_mem_bipartition (hR B hB) hC
  have hA_inf_meas : ∀ B ∈ R.parts, ∀ C ∈ (Finpartition.bipartition (A B)).parts, MeasurableSet C :=
    fun B _ _ hC ↦ Finpartition.measurableSet_of_mem_bipartition (hA_meas B) hC
  have hcond_le : condPartitionEntropy μ R Q ≤
      ∑ B ∈ R.parts, condPartitionEntropy μ (Finpartition.bipartition B)
        (Finpartition.bipartition (A B)) := by
    calc condPartitionEntropy μ R Q
        ≤ condPartitionEntropy μ (R.parts.inf Finpartition.bipartition) Q :=
          condPartitionEntropy_mono_left hR_inf_meas hQ_meas hR_inf
      _ ≤ condPartitionEntropy μ (R.parts.inf Finpartition.bipartition)
            (R.parts.inf (fun B ↦ Finpartition.bipartition (A B))) :=
          condPartitionEntropy_mono_right hR_inf_meas hQ_meas hQ_inf
      _ ≤ ∑ B ∈ R.parts, condPartitionEntropy μ (Finpartition.bipartition B)
            (Finpartition.bipartition (A B)) :=
          condPartitionEntropy_finset_inf_le R.parts Finpartition.bipartition
            (fun B ↦ Finpartition.bipartition (A B))
            (fun B hB _ hC ↦ Finpartition.measurableSet_of_mem_bipartition (hR B hB) hC)
            hA_inf_meas
  have hterm_lt : ∀ B ∈ R.parts,
      condPartitionEntropy μ (Finpartition.bipartition B)
        (Finpartition.bipartition (A B)) < ε' := by
    intro B hB
    have hcb := condPartitionEntropy_bipartition_le (μ := μ) (hR B hB) (hA_meas B)
    have hsymm : μ.real (B ∆ A B) < δ := happrox B hB
    have hAB_lt : μ.real (A B \ B) < δ :=
      (measureReal_mono (show A B \ B ⊆ B ∆ A B from
        fun _ ht ↦ Set.mem_symmDiff.mpr (Or.inr ht))).trans_lt hsymm
    have hBA_lt : μ.real (B \ A B) < δ :=
      (measureReal_mono (show B \ A B ⊆ B ∆ A B from
        fun _ ht ↦ Set.mem_symmDiff.mpr (Or.inl ht))).trans_lt hsymm
    have hη1 : Real.negMulLog (μ.real (A B \ B)) < ε' / 4 := by
      have hd := hη (x := μ.real (A B \ B)) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        exact hAB_lt.trans_le (min_le_right _ _))
      rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    have hη2 : Real.negMulLog (μ.real (B \ A B)) < ε' / 4 := by
      have hd := hη (x := μ.real (B \ A B)) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        exact hBA_lt.trans_le (min_le_right _ _))
      rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    have hAB_eps : μ.real (A B \ B) < ε' / 4 := hAB_lt.trans_le (min_le_left _ _)
    have hBA_eps : μ.real (B \ A B) < ε' / 4 := hBA_lt.trans_le (min_le_left _ _)
    linarith
  have hcond_lt : condPartitionEntropy μ R Q < ε := by
    have hsum_lt : ∑ B ∈ R.parts, condPartitionEntropy μ (Finpartition.bipartition B)
        (Finpartition.bipartition (A B)) < ∑ _B ∈ R.parts, ε' :=
      Finset.sum_lt_sum_of_nonempty (R.parts_nonempty huniv_ne) hterm_lt
    have hsum_eq : ∑ _B ∈ R.parts, ε' = ε := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    linarith
  have hdpe_le : dynamicalPartitionEntropy T μ R ≤
      dynamicalPartitionEntropy T μ P + condPartitionEntropy μ R Q := by
    have h1 := hT.dynamicalPartitionEntropy_le_add hQ_meas hR
    rwa [hT.dynamicalPartitionEntropy_dynamicalRefinement hP_meas hn] at h1
  have hP_le : dynamicalPartitionEntropy T μ P ≤ forwardEntropy x := by
    rw [forwardEntropy_eq_integral_div hx0]
    exact dynamicalPartitionEntropy_forwardTruncPartition_le hx M
  linarith

end Papers.arxiv_2512_11595
