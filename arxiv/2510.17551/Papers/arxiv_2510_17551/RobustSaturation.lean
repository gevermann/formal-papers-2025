module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.WorkedInstance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Saturation Decompression under Interval Uncertainty

Section 10 (`sec:robust`) of Benjamin Marsh, *The Algorithmic Geometry of Decompression
Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `tissueCoord_antitone_rate_of_antitone`: rate-constant antitonicity of the Carathéodory
  variation-of-constants tissue trajectory for nonincreasing inspired inert inputs starting at
  or below the initial tissue tension.
* `SaturationUncertainty`, `SaturationUncertainty.IsRectangular`, `robust_endpoint_state_le`,
  `robust_endpoint_risk_le`, `robust_endpoint_sSup_eq`, `robust_endpoint_scalarized_reduction`,
  `robust_endpoint_capped_reduction`, `SaturationUncertainty.ofDecompressionModels`,
  `ofDecompressionModels_wcRisk_eq`: saturation decompression endpoint principle
  (`thm:robust-endpoint`).

## Source correspondence

* `main.tex`: Section 10.1, lines 1950–2010 (`sec:robust`,
  `thm:robust-endpoint`; numerical check and bounce rate sensitivity appear in
  `SaturationEndpointCheck.lean` and `BounceRateSensitivity.lean`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Local Access Helpers -/

section LocalAccess
variable {G : Type*} (m : DecompressionModel G)

private lemma rs_ambientPressure_val (z : ℝ) : m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma rs_inertFrac_val (g : G) : m.inertFrac g = m.fN2 g + m.fHe g := rfl
private lemma rs_inspiredInert_val (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl
private lemma rs_rateConst_val (i : Fin m.n) : m.rateConst i = Real.log 2 / m.tau i := rfl
private lemma rs_tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl
private lemma rs_pure_drivingInput_val [MeasurableSpace G] (p : PureProfile m) (t : ℝ) :
    p.drivingInput t = m.inspiredInert (p.g t) (p.z t) := rfl
private lemma rs_pure_totalRisk_val [MeasurableSpace G] (p : PureProfile m) :
    p.totalRisk = (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (p.tissueState t)) +
      m.psi (p.tissueState p.horizon) := rfl

end LocalAccess

private lemma hasDerivAt_exp_neg_mul (k t s : ℝ) :
    HasDerivAt (fun x => Real.exp (-k * (t - x))) (k * Real.exp (-k * (t - s))) s := by
  have hd : HasDerivAt (fun x => -k * (t - x)) k s := by
    convert ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul (-k) using 1; ring
  simpa [mul_comm] using hd.exp

/-! ## Rate Antitonicity for Nonincreasing Inputs (`thm:robust-endpoint` core) -/

private noncomputable def stepGrid (t : ℝ) (N j : ℕ) : ℝ := (j : ℝ) * (t / N)

private noncomputable def stepInput {N : ℕ} (t : ℝ) (c : Fin N → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin N, if s ∈ Set.Ico (stepGrid t N j.1) (stepGrid t N (j.1 + 1)) then c j else 0

private lemma stepGrid_mono {t : ℝ} (ht : 0 ≤ t) (N : ℕ) {i j : ℕ} (hij : i ≤ j) :
    stepGrid t N i ≤ stepGrid t N j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg ht (Nat.cast_nonneg N))

private lemma stepGrid_zero (t : ℝ) (N : ℕ) : stepGrid t N 0 = 0 := by simp [stepGrid]

private lemma stepGrid_last (t : ℝ) {N : ℕ} (hN : 0 < N) : stepGrid t N N = t := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp [stepGrid]; field_simp [hN']

private lemma stepGrid_mem_Icc {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) {j : ℕ}
    (hj : j ≤ N) : stepGrid t N j ∈ Set.Icc 0 t :=
  ⟨(stepGrid_zero t N).symm.trans_le (stepGrid_mono ht N (Nat.zero_le j)),
    (stepGrid_mono ht N hj).trans_eq (stepGrid_last t hN)⟩

private lemma stepInput_eq_of_mem_Ico {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (c : Fin N → ℝ)
    (j : Fin N) {s : ℝ} (hs : s ∈ Set.Ico (stepGrid t N j.1) (stepGrid t N (j.1 + 1))) :
    stepInput t c s = c j := by
  dsimp [stepInput]
  rw [Finset.sum_eq_single j]
  · simp [hs]
  · intro j' _ hj'
    rw [ite_eq_right_iff]; intro hs'; exfalso
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj') with hlt | hgt
    · have := stepGrid_mono ht N (Nat.succ_le_of_lt hlt); linarith [hs.1, hs'.2]
    · have := stepGrid_mono ht N (Nat.succ_le_of_lt hgt); linarith [hs.2, hs'.1]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma stepInput_exists_index {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : s ∈ Set.Ico 0 t) :
    ∃ j : Fin N, s ∈ Set.Ico (stepGrid t N j.1) (stepGrid t N (j.1 + 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : 0 < t / N := div_pos ht hNpos
  have hdiv_nn : 0 ≤ s / (t / N) := div_nonneg hs.1 hstep.le
  have hdiv_lt : s / (t / N) < N := by
    rw [div_lt_iff₀ hstep]
    have : (N : ℝ) * (t / N) = t := by field_simp [hNpos.ne']
    linarith [hs.2]
  refine ⟨⟨Nat.floor (s / (t / N)), (Nat.floor_lt hdiv_nn).mpr hdiv_lt⟩, ?_, ?_⟩
  · exact (le_div_iff₀ hstep).mp (Nat.floor_le hdiv_nn)
  · dsimp [stepGrid]; rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one _)

private lemma stepInput_ae_eq_on_subinterval {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (c : Fin N → ℝ)
    (j : Fin N) :
    stepInput t c =ᵐ[volume.restrict (Set.uIoc (stepGrid t N j.1) (stepGrid t N (j.1 + 1)))]
      fun _ => c j := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hle : stepGrid t N j.1 ≤ stepGrid t N (j.1 + 1) := stepGrid_mono ht N (Nat.le_succ _)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ stepGrid t N (j.1 + 1) := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hs_ne hs_mem
  rw [Set.uIoc_of_le hle] at hs_mem
  exact stepInput_eq_of_mem_Ico ht c j ⟨hs_mem.1.le, lt_of_le_of_ne hs_mem.2 hs_ne⟩

private lemma stepInput_intervalIntegrable_sub {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (c : Fin N → ℝ)
    (j : Fin N) :
    IntervalIntegrable (stepInput t c) volume (stepGrid t N j.1) (stepGrid t N (j.1 + 1)) :=
  (intervalIntegrable_const (c := c j)).congr_ae (stepInput_ae_eq_on_subinterval ht c j).symm

private lemma stepInput_intervalIntegrable {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N)
    (c : Fin N → ℝ) : IntervalIntegrable (stepInput t c) volume 0 t := by
  have h := IntervalIntegrable.trans_iterate_Ico (f := stepInput t c) (μ := volume)
    (a := stepGrid t N) (Nat.zero_le N) fun j hj => stepInput_intervalIntegrable_sub ht c ⟨j, hj.2⟩
  rwa [stepGrid_zero, stepGrid_last t hN] at h

private lemma tissueCoord_stepInput_eq {k p0 t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N)
    (c : Fin N → ℝ) :
    tissueCoord k p0 (stepInput t c) t = p0 * Real.exp (-k * t) +
      ∑ j : Fin N, c j * (Real.exp (-k * (t - stepGrid t N (j.1 + 1))) -
        Real.exp (-k * (t - stepGrid t N j.1))) := by
  rw [rs_tissueCoord_val]
  have he_cont : Continuous fun s => Real.exp (-k * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals fun j hj =>
    (stepInput_intervalIntegrable_sub ht c ⟨j, hj⟩).continuousOn_mul he_cont.continuousOn
  rw [stepGrid_zero, stepGrid_last t hN] at hsum
  rw [← hsum, Finset.mul_sum, mul_comm p0]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    k * ∫ s in (stepGrid t N j)..(stepGrid t N (j + 1)),
      Real.exp (-k * (t - s)) * stepInput t c s) N]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcongr : ∫ s in (stepGrid t N j.1)..(stepGrid t N (j.1 + 1)),
      Real.exp (-k * (t - s)) * stepInput t c s =
      ∫ s in (stepGrid t N j.1)..(stepGrid t N (j.1 + 1)),
        Real.exp (-k * (t - s)) * c j := by
    refine intervalIntegral.integral_congr_ae ?_
    exact ((ae_restrict_iff' measurableSet_uIoc).mp
      (stepInput_ae_eq_on_subinterval ht c j)).mono fun s hs hm => by rw [hs hm]
  have hftc : k * ∫ s in (stepGrid t N j.1)..(stepGrid t N (j.1 + 1)), Real.exp (-k * (t - s)) =
      Real.exp (-k * (t - stepGrid t N (j.1 + 1))) - Real.exp (-k * (t - stepGrid t N j.1)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.exp (-k * (t - x))) (fun s _ => hasDerivAt_exp_neg_mul k t s)
      ((he_cont.const_mul k).intervalIntegrable _ _)
  rw [hcongr, intervalIntegral.integral_mul_const, ← mul_assoc, hftc, mul_comm]

private lemma sum_by_parts_finite (p0 : ℝ) (q E : ℕ → ℝ) :
    ∀ N : ℕ, 1 ≤ N →
      p0 * E 0 + ∑ j ∈ Finset.range N, q j * (E (j + 1) - E j) =
        q (N - 1) * E N + (p0 - q 0) * E 0 +
          ∑ j ∈ Finset.Ico 1 N, (q (j - 1) - q j) * E j := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp [Finset.range_one]; ring
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_Ico_succ_top hm]
    simp only [Nat.add_sub_cancel]; ring

/-- **Rate antitonicity (`thm:robust-endpoint`)**: for nonincreasing inspired inert pressure `q`
on `[0, t]` starting at or below `p0`, increasing the compartment rate constant `k` weakly
decreases the tissue pressure `tissueCoord k p0 q t`. -/
theorem tissueCoord_antitone_rate_of_antitone {k₁ k₂ p0 t : ℝ} {q : ℝ → ℝ}
    (ht : 0 ≤ t) (hk₂ : 0 ≤ k₂) (hk : k₂ ≤ k₁) (hq_anti : AntitoneOn q (Set.Icc 0 t))
    (hp0 : q 0 ≤ p0) :
    tissueCoord k₁ p0 q t ≤ tissueCoord k₂ p0 q t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hk₁ : 0 ≤ k₁ := hk₂.trans hk
  have hq_int : IntervalIntegrable q volume 0 t :=
    (Set.uIcc_of_le ht ▸ hq_anti).intervalIntegrable
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hq_diff_nn : 0 ≤ q 0 - q t := sub_nonneg.mpr (hq_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  let C : ℝ := k₂ * t * (q 0 - q t) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt (div_pos hε hC_pos)
  let M : ℕ := N + 1
  have hM : 0 < M := Nat.succ_pos N
  have hbound_lt : k₂ * (t / M) * (q 0 - q t) < ε := by
    have hinv : (1 : ℝ) / M < ε / C := by simpa [M, Nat.cast_add, Nat.cast_one] using hN_lt
    have h1 : k₂ * (t / M) * (q 0 - q t) = (k₂ * t * (q 0 - q t)) * ((1 : ℝ) / M) := by ring
    have h2 : (k₂ * t * (q 0 - q t)) * ((1 : ℝ) / M) ≤ C * ((1 : ℝ) / M) :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
    have h3 : C * ((1 : ℝ) / M) < C * (ε / C) := mul_lt_mul_of_pos_left hinv hC_pos
    have h4 : C * (ε / C) = ε := by field_simp [hC_pos.ne']
    linarith
  let cPlus : Fin M → ℝ := fun j => q (stepGrid t M j.1)
  let cMinus : Fin M → ℝ := fun j => q (stepGrid t M (j.1 + 1))
  let qPlus := stepInput t cPlus
  let qMinus := stepInput t cMinus
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
  have hq_le_plus : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), q s ≤ qPlus s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne] with s hs_ne hs_mem
    obtain ⟨j, hj⟩ := stepInput_exists_index ht_pos hM ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
    dsimp [qPlus]; rw [stepInput_eq_of_mem_Ico ht cPlus j hj]
    exact hq_anti (stepGrid_mem_Icc ht hM j.2.le) hs_mem hj.1
  have hminus_le_q : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), qMinus s ≤ q s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne] with s hs_ne hs_mem
    obtain ⟨j, hj⟩ := stepInput_exists_index ht_pos hM ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
    dsimp [qMinus]; rw [stepInput_eq_of_mem_Ico ht cMinus j hj]
    exact hq_anti hs_mem (stepGrid_mem_Icc ht hM j.2) hj.2.le
  have hP_le_plus : tissueCoord k₁ p0 q t ≤ tissueCoord k₁ p0 qPlus t :=
    tissueCoord_mono ht hk₁ hq_int (stepInput_intervalIntegrable ht hM cPlus) le_rfl hq_le_plus
  have hminus_le_P : tissueCoord k₂ p0 qMinus t ≤ tissueCoord k₂ p0 q t :=
    tissueCoord_mono ht hk₂ (stepInput_intervalIntegrable ht hM cMinus) hq_int le_rfl hminus_le_q
  let E (k : ℝ) (j : ℕ) : ℝ := Real.exp (-k * (t - stepGrid t M j))
  have hplus_anti : tissueCoord k₁ p0 qPlus t ≤ tissueCoord k₂ p0 qPlus t := by
    rw [tissueCoord_stepInput_eq ht hM cPlus, tissueCoord_stepInput_eq ht hM cPlus]
    have hrw : ∀ k, p0 * Real.exp (-k * t) + ∑ j : Fin M,
        cPlus j * (Real.exp (-k * (t - stepGrid t M (j.1 + 1))) -
          Real.exp (-k * (t - stepGrid t M j.1))) =
        p0 * E k 0 + ∑ j ∈ Finset.range M, q (stepGrid t M j) * (E k (j + 1) - E k j) := fun k => by
      have he0 : Real.exp (-k * t) = E k 0 := by simp [E, stepGrid_zero]
      rw [he0, Fin.sum_univ_eq_sum_range (fun j => q (stepGrid t M j) * (E k (j + 1) - E k j)) M]
    rw [hrw k₁, hrw k₂,
      sum_by_parts_finite p0 (fun j => q (stepGrid t M j)) (E k₁) M
        (Nat.succ_le_succ (Nat.zero_le N)),
      sum_by_parts_finite p0 (fun j => q (stepGrid t M j)) (E k₂) M
        (Nat.succ_le_succ (Nat.zero_le N))]
    have hEN : E k₁ M = E k₂ M := by simp [E, stepGrid_last t hM]
    have hE_anti : ∀ j ≤ M, E k₁ j ≤ E k₂ j := fun j hj => by
      dsimp [E]; refine Real.exp_le_exp.mpr ?_
      have := sub_nonneg.mpr (stepGrid_mem_Icc ht hM hj).2; nlinarith
    have h0_le : (p0 - q (stepGrid t M 0)) * E k₁ 0 ≤ (p0 - q (stepGrid t M 0)) * E k₂ 0 :=
      mul_le_mul_of_nonneg_left (hE_anti 0 (Nat.zero_le M))
        (by rw [stepGrid_zero]; exact sub_nonneg.mpr hp0)
    have hsum_le :
        ∑ j ∈ Finset.Ico 1 M, (q (stepGrid t M (j - 1)) - q (stepGrid t M j)) * E k₁ j ≤
        ∑ j ∈ Finset.Ico 1 M, (q (stepGrid t M (j - 1)) - q (stepGrid t M j)) * E k₂ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjM : j < M := (Finset.mem_Ico.mp hj).2
      exact mul_le_mul_of_nonneg_left (hE_anti j hjM.le) (sub_nonneg.mpr (hq_anti
        (stepGrid_mem_Icc ht hM (Nat.le_trans (Nat.sub_le _ _) hjM.le))
        (stepGrid_mem_Icc ht hM hjM.le) (stepGrid_mono ht M (Nat.sub_le j 1))))
    rw [hEN]; linarith
  have hgap : tissueCoord k₂ p0 qPlus t - tissueCoord k₂ p0 qMinus t ≤
      k₂ * (t / M) * (q 0 - q t) := by
    rw [tissueCoord_stepInput_eq ht hM cPlus, tissueCoord_stepInput_eq ht hM cMinus,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hstep_le : ∀ j : Fin M,
        cPlus j * (E k₂ (j.1 + 1) - E k₂ j.1) - cMinus j * (E k₂ (j.1 + 1) - E k₂ j.1) ≤
          (k₂ * (t / M)) * (q (stepGrid t M j.1) - q (stepGrid t M (j.1 + 1))) := fun j => by
      rw [← sub_mul]
      have hc_nn : 0 ≤ cPlus j - cMinus j := sub_nonneg.mpr (hq_anti
        (stepGrid_mem_Icc ht hM j.2.le) (stepGrid_mem_Icc ht hM j.2)
        (stepGrid_mono ht M (Nat.le_succ _)))
      have hE_le : E k₂ (j.1 + 1) - E k₂ j.1 ≤ k₂ * (t / M) := by
        have he_cont : Continuous fun s => Real.exp (-k₂ * (t - s)) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        have hhe : k₂ * ∫ s in (stepGrid t M j.1)..(stepGrid t M (j.1 + 1)),
            Real.exp (-k₂ * (t - s)) = E k₂ (j.1 + 1) - E k₂ j.1 := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun x => Real.exp (-k₂ * (t - x))) (fun s _ => hasDerivAt_exp_neg_mul k₂ t s)
            ((he_cont.const_mul k₂).intervalIntegrable _ _)
        have hint_le : ∫ s in (stepGrid t M j.1)..(stepGrid t M (j.1 + 1)),
            Real.exp (-k₂ * (t - s)) ≤
            ∫ s in (stepGrid t M j.1)..(stepGrid t M (j.1 + 1)), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (stepGrid_mono ht M (Nat.le_succ _))
            (he_cont.intervalIntegrable _ _) intervalIntegrable_const fun s hs =>
            Real.exp_le_one_iff.mpr
              (by have := hs.2.trans (stepGrid_mem_Icc ht hM j.2).2; nlinarith)
        have hlen : ∫ s in (stepGrid t M j.1)..(stepGrid t M (j.1 + 1)), (1 : ℝ) = t / M := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
          dsimp [stepGrid]; push_cast; ring
        rw [← hhe, ← hlen]; exact mul_le_mul_of_nonneg_left hint_le hk₂
      rw [mul_comm (k₂ * (t / M))]; exact mul_le_mul_of_nonneg_left hE_le hc_nn
    refine (Finset.sum_le_sum fun j _ => hstep_le j).trans_eq ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun j => q (stepGrid t M j) - q (stepGrid t M (j + 1))) M,
      Finset.sum_range_sub' (fun j => q (stepGrid t M j)) M, stepGrid_zero, stepGrid_last t hM]
  linarith

/-! ## Saturation Uncertainty Bundle and Endpoint Principle (`thm:robust-endpoint`) -/

/-- Interval uncertainty specification for saturation decompression over scenario type `Theta`
with `n` tissue compartments and horizon `horizon` (`sec:robust`, `thm:robust-endpoint`). -/
structure SaturationUncertainty (n : ℕ) (Theta : Type*) where
  /-- Common decompression time horizon `T ≥ 0`. -/
  horizon : ℝ
  hhorizon : 0 ≤ horizon
  /-- Scenario initial tissue pressures `P_{i,θ}^0`. -/
  p0 : Theta → EuclideanSpace ℝ (Fin n)
  /-- Scenario compartment rate constants `k_{i,θ}`. -/
  k : Theta → Fin n → ℝ
  /-- Scenario inspired inert pressure trajectories `q_θ^π(t)`. -/
  q : Theta → ℝ → ℝ
  /-- Scenario ceiling trajectories `M_{i,θ}^π(t)`. -/
  M : Theta → Fin n → ℝ → ℝ
  /-- Upper endpoint initial tissue pressure `\overline P_i^0`. -/
  p0Bar : EuclideanSpace ℝ (Fin n)
  /-- Lower endpoint compartment rate constants `\underline k_i ≥ 0`. -/
  kLow : Fin n → ℝ
  /-- Upper endpoint compartment rate constants `\overline k_i`. -/
  kHigh : Fin n → ℝ
  /-- Upper endpoint inspired inert pressure trajectory `\overline q_π(t)`. -/
  qBar : ℝ → ℝ
  /-- Lower endpoint ceiling trajectories `\underline M_i^π(t) > 0`. -/
  MLow : Fin n → ℝ → ℝ
  /-- Compartment oversaturation penalty functions `φ_i`. -/
  phi : Fin n → ℝ → ℝ
  /-- Common terminal risk functional `Ψ`. -/
  psi : EuclideanSpace ℝ (Fin n) → ℝ
  hq_nonneg : ∀ θ, ∀ t ∈ Set.Icc 0 horizon, 0 ≤ q θ t
  hq_anti : ∀ θ, AntitoneOn (q θ) (Set.Icc 0 horizon)
  hq_le_p0 : ∀ θ i, q θ 0 ≤ p0 θ i
  hp0_le : ∀ θ i, p0 θ i ≤ p0Bar i
  hkLow_nonneg : ∀ i, 0 ≤ kLow i
  hk_mem : ∀ θ i, k θ i ∈ Set.Icc (kLow i) (kHigh i)
  hq_le : ∀ θ, ∀ t ∈ Set.Icc 0 horizon, q θ t ≤ qBar t
  hMLow_pos : ∀ i, ∀ t ∈ Set.Icc 0 horizon, 0 < MLow i t
  hM_ge : ∀ θ i, ∀ t ∈ Set.Icc 0 horizon, MLow i t ≤ M θ i t
  hM_cont : ∀ θ i, ContinuousOn (M θ i) (Set.Icc 0 horizon)
  hMLow_cont : ∀ i, ContinuousOn (MLow i) (Set.Icc 0 horizon)
  hqBar_nonneg : ∀ t ∈ Set.Icc 0 horizon, 0 ≤ qBar t
  hqBar_anti : AntitoneOn qBar (Set.Icc 0 horizon)
  hqBar_le_p0Bar : ∀ i, qBar 0 ≤ p0Bar i
  hphi_nonneg : ∀ i s, 0 ≤ s → 0 ≤ phi i s
  hphi_mono : ∀ i, MonotoneOn (phi i) (Set.Ici 0)
  hphi_cont : ∀ i, ContinuousOn (phi i) (Set.Ici 0)
  hpsi_nonneg : ∀ P ∈ ODE.nonnegOrthant (Fin n), 0 ≤ psi P
  hpsi_mono : ∀ P Q, P ∈ ODE.nonnegOrthant (Fin n) → (∀ i, P i ≤ Q i) → psi P ≤ psi Q

namespace SaturationUncertainty
variable {n : ℕ} {Theta : Type*} (u : SaturationUncertainty n Theta)

/-- Scenario tissue pressure vector `P_θ(t)`. -/
noncomputable def state (θ : Theta) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => tissueCoord (u.k θ i) (u.p0 θ i) (u.q θ) t)

/-- Definitional formula for `SaturationUncertainty.state`. -/
theorem state_def (θ : Theta) (t : ℝ) :
    u.state θ t = WithLp.toLp 2 (fun i => tissueCoord (u.k θ i) (u.p0 θ i) (u.q θ) t) := by rfl

/-- Coordinatewise evaluation of `SaturationUncertainty.state`. -/
@[simp] theorem state_apply (θ : Theta) (t : ℝ) (i : Fin n) :
    u.state θ t i = tissueCoord (u.k θ i) (u.p0 θ i) (u.q θ) t := by rfl

/-- Worst-case endpoint tissue pressure vector `P^{wc}(t)`. -/
noncomputable def wcState (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => tissueCoord (u.kLow i) (u.p0Bar i) u.qBar t)

/-- Definitional formula for `SaturationUncertainty.wcState`. -/
theorem wcState_def (t : ℝ) :
    u.wcState t = WithLp.toLp 2 (fun i => tissueCoord (u.kLow i) (u.p0Bar i) u.qBar t) := by rfl

/-- Coordinatewise evaluation of `SaturationUncertainty.wcState`. -/
@[simp] theorem wcState_apply (t : ℝ) (i : Fin n) :
    u.wcState t i = tissueCoord (u.kLow i) (u.p0Bar i) u.qBar t := by rfl

/-- Instantaneous running risk under scenario `θ` at time `t`. -/
noncomputable def runningPenalty (θ : Theta) (t : ℝ) : ℝ :=
  ∑ i : Fin n, u.phi i (max 0 ((u.state θ t i - u.M θ i t) / u.M θ i t))

/-- Definitional formula for `SaturationUncertainty.runningPenalty`. -/
theorem runningPenalty_def (θ : Theta) (t : ℝ) :
    u.runningPenalty θ t =
      ∑ i : Fin n, u.phi i (max 0 ((u.state θ t i - u.M θ i t) / u.M θ i t)) := by rfl

/-- Instantaneous running risk under the worst-case endpoint parameters at time `t`. -/
noncomputable def wcRunningPenalty (t : ℝ) : ℝ :=
  ∑ i : Fin n, u.phi i (max 0 ((u.wcState t i - u.MLow i t) / u.MLow i t))

/-- Definitional formula for `SaturationUncertainty.wcRunningPenalty`. -/
theorem wcRunningPenalty_def (t : ℝ) :
    u.wcRunningPenalty t =
      ∑ i : Fin n, u.phi i (max 0 ((u.wcState t i - u.MLow i t) / u.MLow i t)) := by rfl

/-- Total risk `R_θ` of scenario `θ`. -/
noncomputable def risk (θ : Theta) : ℝ :=
  (∫ t in (0 : ℝ)..u.horizon, u.runningPenalty θ t) + u.psi (u.state θ u.horizon)

/-- Definitional formula for `SaturationUncertainty.risk`. -/
theorem risk_def (θ : Theta) :
    u.risk θ = (∫ t in (0 : ℝ)..u.horizon, u.runningPenalty θ t) + u.psi (u.state θ u.horizon) :=
  by rfl

/-- Total risk `R_{wc}` of the worst-case endpoint scenario. -/
noncomputable def wcRisk : ℝ :=
  (∫ t in (0 : ℝ)..u.horizon, u.wcRunningPenalty t) + u.psi (u.wcState u.horizon)

/-- Definitional formula for `SaturationUncertainty.wcRisk`. -/
theorem wcRisk_def :
    u.wcRisk = (∫ t in (0 : ℝ)..u.horizon, u.wcRunningPenalty t) + u.psi (u.wcState u.horizon) :=
  by rfl

/-- Rectangularity: the simultaneous endpoint choice is admissible in `Theta`. -/
def IsRectangular : Prop :=
  ∃ θ_wc : Theta, u.p0 θ_wc = u.p0Bar ∧ u.k θ_wc = u.kLow ∧
    (∀ t ∈ Set.Icc 0 u.horizon, u.q θ_wc t = u.qBar t) ∧
    (∀ i, ∀ t ∈ Set.Icc 0 u.horizon, u.M θ_wc i t = u.MLow i t)

/-- Definitional characterization of `SaturationUncertainty.IsRectangular`. -/
theorem isRectangular_iff :
    u.IsRectangular ↔ ∃ θ_wc : Theta, u.p0 θ_wc = u.p0Bar ∧ u.k θ_wc = u.kLow ∧
      (∀ t ∈ Set.Icc 0 u.horizon, u.q θ_wc t = u.qBar t) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 u.horizon, u.M θ_wc i t = u.MLow i t) := by exact Iff.rfl

private lemma p0_nonneg (θ : Theta) (i : Fin n) : 0 ≤ u.p0 θ i :=
  (u.hq_nonneg θ 0 (Set.left_mem_Icc.mpr u.hhorizon)).trans (u.hq_le_p0 θ i)

private lemma state_mem_nonnegOrthant (θ : Theta) {t : ℝ} (ht : t ∈ Set.Icc 0 u.horizon) :
    u.state θ t ∈ ODE.nonnegOrthant (Fin n) := fun i => by
  rw [state_apply]
  refine tissueCoord_nonneg ht.1 ((u.hkLow_nonneg i).trans (u.hk_mem θ i).1) (u.p0_nonneg θ i) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun s hs => u.hq_nonneg θ s ⟨hs.1, hs.2.trans ht.2⟩

private lemma runningPenalty_continuousOn (θ : Theta) :
    ContinuousOn (u.runningPenalty θ) (Set.Icc 0 u.horizon) := by
  refine continuousOn_finsetSum Finset.univ fun i _ => ?_
  have hq_int : IntervalIntegrable (u.q θ) volume 0 u.horizon :=
    (Set.uIcc_of_le u.hhorizon ▸ u.hq_anti θ).intervalIntegrable
  have hP : ContinuousOn (fun t => u.state θ t i) (Set.Icc 0 u.horizon) := by
    simpa only [state_apply, Set.uIcc_of_le u.hhorizon] using continuousOn_tissueCoord hq_int
  refine (u.hphi_cont i).comp (continuous_max.comp_continuousOn (continuousOn_const.prodMk
    (((hP.sub (u.hM_cont θ i)).div (u.hM_cont θ i) fun t ht =>
      (lt_of_lt_of_le (u.hMLow_pos i t ht) (u.hM_ge θ i t ht)).ne'))))
    fun _ _ => le_max_left _ _

private lemma wcRunningPenalty_continuousOn :
    ContinuousOn u.wcRunningPenalty (Set.Icc 0 u.horizon) := by
  refine continuousOn_finsetSum Finset.univ fun i _ => ?_
  have hq_int : IntervalIntegrable u.qBar volume 0 u.horizon :=
    (Set.uIcc_of_le u.hhorizon ▸ u.hqBar_anti).intervalIntegrable
  have hP : ContinuousOn (fun t => u.wcState t i) (Set.Icc 0 u.horizon) := by
    simpa only [wcState_apply, Set.uIcc_of_le u.hhorizon] using continuousOn_tissueCoord hq_int
  refine (u.hphi_cont i).comp (continuous_max.comp_continuousOn (continuousOn_const.prodMk
    (((hP.sub (u.hMLow_cont i)).div (u.hMLow_cont i) fun t ht => (u.hMLow_pos i t ht).ne'))))
    fun _ _ => le_max_left _ _

end SaturationUncertainty

/-- **State endpoint ordering (`thm:robust-endpoint`)**: for every scenario `θ`, compartment `i`,
and time `t ∈ [0, T]`, `P_{i,θ}(t) ≤ P_i^{wc}(t)`. -/
theorem robust_endpoint_state_le {n : ℕ} {Theta : Type*} (u : SaturationUncertainty n Theta)
    (θ : Theta) (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc 0 u.horizon) :
    u.state θ t i ≤ u.wcState t i := by
  rw [SaturationUncertainty.state_apply, SaturationUncertainty.wcState_apply]
  have hq_int : IntervalIntegrable (u.q θ) volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ (u.hq_anti θ).mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hqBar_int : IntervalIntegrable u.qBar volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ u.hqBar_anti.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hstep1 := tissueCoord_mono ht.1 ((u.hkLow_nonneg i).trans (u.hk_mem θ i).1)
    hq_int hqBar_int (u.hp0_le θ i) (by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs => u.hq_le θ s ⟨hs.1, hs.2.trans ht.2⟩)
  exact hstep1.trans (tissueCoord_antitone_rate_of_antitone ht.1 (u.hkLow_nonneg i)
    (u.hk_mem θ i).1 (u.hqBar_anti.mono (Set.Icc_subset_Icc_right ht.2)) (u.hqBar_le_p0Bar i))

/-- **Risk endpoint ordering (`thm:robust-endpoint`)**: for every scenario `θ`, `R_θ ≤ R_{wc}`. -/
theorem robust_endpoint_risk_le {n : ℕ} {Theta : Type*} (u : SaturationUncertainty n Theta)
    (θ : Theta) : u.risk θ ≤ u.wcRisk := by
  rw [SaturationUncertainty.risk_def, SaturationUncertainty.wcRisk_def]
  have hint_θ : IntervalIntegrable (u.runningPenalty θ) volume 0 u.horizon :=
    (Set.uIcc_of_le u.hhorizon ▸ u.runningPenalty_continuousOn θ).intervalIntegrable
  have hint_wc : IntervalIntegrable u.wcRunningPenalty volume 0 u.horizon :=
    (Set.uIcc_of_le u.hhorizon ▸ u.wcRunningPenalty_continuousOn).intervalIntegrable
  have hrun : (∫ t in (0 : ℝ)..u.horizon, u.runningPenalty θ t) ≤
      ∫ t in (0 : ℝ)..u.horizon, u.wcRunningPenalty t := by
    refine intervalIntegral.integral_mono_on u.hhorizon hint_θ hint_wc fun t ht => ?_
    rw [SaturationUncertainty.runningPenalty_def, SaturationUncertainty.wcRunningPenalty_def]
    refine Finset.sum_le_sum fun i _ => u.hphi_mono i (le_max_left _ _) (le_max_left _ _)
      (max_le_max_left 0 ?_)
    have hMLow := u.hMLow_pos i t ht
    have hM := lt_of_lt_of_le hMLow (u.hM_ge θ i t ht)
    have hP_le := robust_endpoint_state_le u θ i ht
    have hP_nn : 0 ≤ u.state θ t i := u.state_mem_nonnegOrthant θ ht i
    rw [sub_div, sub_div, div_self hM.ne', div_self hMLow.ne']
    exact sub_le_sub_right ((div_le_div_of_nonneg_right hP_le hM.le).trans
      (div_le_div_of_nonneg_left (hP_nn.trans hP_le) hMLow (u.hM_ge θ i t ht))) 1
  exact add_le_add hrun (u.hpsi_mono _ _
    (u.state_mem_nonnegOrthant θ (Set.right_mem_Icc.mpr u.hhorizon))
    fun i => robust_endpoint_state_le u θ i (Set.right_mem_Icc.mpr u.hhorizon))

/-- **Supremum attainment under rectangularity (`thm:robust-endpoint`)**: when the simultaneous
endpoint choice is admissible, `sSup (range R_θ) = R_{wc}`. -/
theorem robust_endpoint_sSup_eq {n : ℕ} {Theta : Type*} (u : SaturationUncertainty n Theta)
    (hrect : u.IsRectangular) : sSup (Set.range fun θ => u.risk θ) = u.wcRisk := by
  obtain ⟨θ_wc, hp0, hk, hq, hM⟩ := hrect
  have hstate : ∀ t ∈ Set.Icc 0 u.horizon, u.state θ_wc t = u.wcState t := fun t ht => by
    apply PiLp.ext (p := 2); intro i
    rw [SaturationUncertainty.state_apply, SaturationUncertainty.wcState_apply, hp0, hk]
    have hq1 : IntervalIntegrable (u.q θ_wc) volume 0 t := (Set.uIcc_of_le ht.1 ▸
      (u.hq_anti θ_wc).mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hq2 : IntervalIntegrable u.qBar volume 0 t :=
      (Set.uIcc_of_le ht.1 ▸ u.hqBar_anti.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    refine le_antisymm (tissueCoord_mono ht.1 (u.hkLow_nonneg i) hq1 hq2 le_rfl ?_)
      (tissueCoord_mono ht.1 (u.hkLow_nonneg i) hq2 hq1 le_rfl ?_)
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs => (hq s ⟨hs.1, hs.2.trans ht.2⟩).le
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs => (hq s ⟨hs.1, hs.2.trans ht.2⟩).symm.le
  have hrisk : u.risk θ_wc = u.wcRisk := by
    rw [SaturationUncertainty.risk_def, SaturationUncertainty.wcRisk_def,
      hstate u.horizon (Set.right_mem_Icc.mpr u.hhorizon)]
    congr 1; refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le u.hhorizon] at ht
    rw [SaturationUncertainty.runningPenalty_def, SaturationUncertainty.wcRunningPenalty_def,
      hstate t ht]
    exact Finset.sum_congr rfl fun i _ => by rw [hM i t ht]
  refine le_antisymm (csSup_le ⟨u.risk θ_wc, θ_wc, rfl⟩ fun _ ⟨θ, hθ⟩ =>
    hθ ▸ robust_endpoint_risk_le u θ) ?_
  rw [← hrisk]
  exact le_csSup ⟨u.wcRisk, fun _ ⟨θ, hθ⟩ => hθ ▸ robust_endpoint_risk_le u θ⟩ ⟨θ_wc, rfl⟩

/-- **Robust scalarized problem reduction (`thm:robust-endpoint`)**: over any policy class `P`
satisfying the saturation hypotheses with a common rectangular endpoint scenario, the minimax
scalarized optimal value equals the deterministic endpoint optimal value. -/
theorem robust_endpoint_scalarized_reduction {n : ℕ} {Theta PClass : Type*}
    (horizon : PClass → ℝ) (unc : PClass → SaturationUncertainty n Theta)
    (hrect : ∀ π : PClass, (unc π).IsRectangular) (lam : ℝ) :
    sInf {v : ℝ | ∃ π : PClass, horizon π + lam * sSup (Set.range fun θ => (unc π).risk θ) = v} =
      sInf {v : ℝ | ∃ π : PClass, horizon π + lam * (unc π).wcRisk = v} := by
  congr 1; ext v; simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨π, rfl⟩ <;> exact ⟨π, by rw [robust_endpoint_sSup_eq (unc π) (hrect π)]⟩

/-- Pointwise scalarized optimality equivalence under a rectangular endpoint scenario. -/
theorem robust_endpoint_scalarOptimal_iff {n : ℕ} {Theta PClass : Type*}
    (horizon : PClass → ℝ) (unc : PClass → SaturationUncertainty n Theta)
    (hrect : ∀ π : PClass, (unc π).IsRectangular) (lam : ℝ) (piStar : PClass) :
    (∀ π : PClass, horizon piStar + lam * sSup (Set.range fun θ => (unc piStar).risk θ) ≤
        horizon π + lam * sSup (Set.range fun θ => (unc π).risk θ)) ↔
      (∀ π : PClass, horizon piStar + lam * (unc piStar).wcRisk ≤
        horizon π + lam * (unc π).wcRisk) :=
  forall_congr' fun π => by
    rw [robust_endpoint_sSup_eq (unc piStar) (hrect piStar),
      robust_endpoint_sSup_eq (unc π) (hrect π)]

private lemma forall_risk_le_iff_wcRisk_le {n : ℕ} {Theta : Type*}
    (u : SaturationUncertainty n Theta) (hrect : u.IsRectangular) (rho : ℝ) :
    (∀ θ : Theta, u.risk θ ≤ rho) ↔ u.wcRisk ≤ rho := by
  refine ⟨fun h => ?_, fun h θ => (robust_endpoint_risk_le u θ).trans h⟩
  rw [← robust_endpoint_sSup_eq u hrect]
  obtain ⟨θ₀, _⟩ := hrect
  exact csSup_le ⟨u.risk θ₀, θ₀, rfl⟩ fun _ ⟨θ, hθ⟩ => hθ ▸ h θ

/-- **Robust capped problem reduction (`thm:robust-endpoint`)**: over any policy class `PClass`
satisfying the saturation hypotheses with a common rectangular endpoint scenario, the minimax
capped optimal duration equals the deterministic endpoint capped optimal duration. -/
theorem robust_endpoint_capped_reduction {n : ℕ} {Theta PClass : Type*}
    (horizon : PClass → ℝ) (unc : PClass → SaturationUncertainty n Theta)
    (hrect : ∀ π : PClass, (unc π).IsRectangular) (rho : ℝ) :
    sInf {T : ℝ | ∃ π : PClass, (∀ θ : Theta, (unc π).risk θ ≤ rho) ∧ horizon π = T} =
      sInf {T : ℝ | ∃ π : PClass, (unc π).wcRisk ≤ rho ∧ horizon π = T} := by
  congr 1; ext T; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun π => and_congr_left fun _ =>
    forall_risk_le_iff_wcRisk_le (unc π) (hrect π) rho

/-- Pointwise capped optimality equivalence under a rectangular endpoint scenario. -/
theorem robust_endpoint_cappedOptimal_iff {n : ℕ} {Theta PClass : Type*}
    (horizon : PClass → ℝ) (unc : PClass → SaturationUncertainty n Theta)
    (hrect : ∀ π : PClass, (unc π).IsRectangular) (rho : ℝ) (piStar : PClass) :
    ((∀ θ : Theta, (unc piStar).risk θ ≤ rho) ∧
        ∀ π : PClass, (∀ θ : Theta, (unc π).risk θ ≤ rho) → horizon piStar ≤ horizon π) ↔
      ((unc piStar).wcRisk ≤ rho ∧
        ∀ π : PClass, (unc π).wcRisk ≤ rho → horizon piStar ≤ horizon π) :=
  and_congr (forall_risk_le_iff_wcRisk_le (unc piStar) (hrect piStar) rho)
    (forall_congr' fun π => imp_congr (forall_risk_le_iff_wcRisk_le (unc π) (hrect π) rho) Iff.rfl)

/-- Construction of a `SaturationUncertainty` instance from a family of `DecompressionModel`
scenarios sharing compartment count, penalties `φ`, terminal functional `Ψ`, and a common
pure-profile depth trajectory `z` (`thm:robust-endpoint` bridge to `DecompressionModel`). -/
noncomputable def SaturationUncertainty.ofDecompressionModels {G Theta : Type*}
    [MeasurableSpace G]
    (m : Theta → DecompressionModel G) (mWc : DecompressionModel G)
    (hm_n : ∀ θ, (m θ).n = mWc.n)
    (pWc : PureProfile mWc) (g : Theta → ℝ → G)
    (hg_anti : ∀ θ, AntitoneOn (fun t => (m θ).inspiredInert (g θ t) (pWc.z t))
      (Set.Icc 0 pWc.horizon))
    (hg_le_p0 : ∀ θ (i : Fin mWc.n),
      (m θ).inspiredInert (g θ 0) (pWc.z 0) ≤ (m θ).pInit (Fin.cast (hm_n θ).symm i))
    (hp0_le : ∀ θ (i : Fin mWc.n),
      (m θ).pInit (Fin.cast (hm_n θ).symm i) ≤ mWc.pInit i)
    (kHigh : Fin mWc.n → ℝ)
    (hk_mem : ∀ θ (i : Fin mWc.n),
      (m θ).rateConst (Fin.cast (hm_n θ).symm i) ∈ Set.Icc (mWc.rateConst i) (kHigh i))
    (hq_le : ∀ θ, ∀ t ∈ Set.Icc 0 pWc.horizon,
      (m θ).inspiredInert (g θ t) (pWc.z t) ≤ pWc.drivingInput t)
    (hM_ge : ∀ θ (i : Fin mWc.n), ∀ t ∈ Set.Icc 0 pWc.horizon,
      mWc.ceiling i (pWc.z t) ≤ (m θ).ceiling (Fin.cast (hm_n θ).symm i) (pWc.z t))
    (hqBar_anti : AntitoneOn pWc.drivingInput (Set.Icc 0 pWc.horizon))
    (hqBar_le_p0Bar : ∀ i : Fin mWc.n, pWc.drivingInput 0 ≤ mWc.pInit i) :
    SaturationUncertainty mWc.n Theta where
  horizon := pWc.horizon
  hhorizon := pWc.hhorizon
  p0 θ := WithLp.toLp 2 fun i => (m θ).pInit (Fin.cast (hm_n θ).symm i)
  k θ i := (m θ).rateConst (Fin.cast (hm_n θ).symm i)
  q θ t := (m θ).inspiredInert (g θ t) (pWc.z t)
  M θ i t := (m θ).ceiling (Fin.cast (hm_n θ).symm i) (pWc.z t)
  p0Bar := mWc.pInit
  kLow := mWc.rateConst
  kHigh := kHigh
  qBar := pWc.drivingInput
  MLow i t := mWc.ceiling i (pWc.z t)
  phi := mWc.phi
  psi := mWc.psi
  hq_nonneg θ t ht := (m θ).inspiredInert_nonneg (g θ t) (pWc.hz_range t ht).1
  hq_anti := hg_anti
  hq_le_p0 := hg_le_p0
  hp0_le := hp0_le
  hkLow_nonneg i := (mWc.rateConst_pos i).le
  hk_mem := hk_mem
  hq_le := hq_le
  hMLow_pos i t ht := mWc.ceiling_pos i (pWc.hz_range t ht).1
  hM_ge := hM_ge
  hM_cont _ _ := continuousOn_const.add (continuousOn_const.mul
    (continuousOn_const.add (continuousOn_const.mul pWc.toDepthTrajectory.z_continuousOn)))
  hMLow_cont _ := continuousOn_const.add (continuousOn_const.mul
    (continuousOn_const.add (continuousOn_const.mul pWc.toDepthTrajectory.z_continuousOn)))
  hqBar_nonneg t ht := by
    rw [rs_pure_drivingInput_val]; exact mWc.inspiredInert_nonneg (pWc.g t) (pWc.hz_range t ht).1
  hqBar_anti := hqBar_anti
  hqBar_le_p0Bar := hqBar_le_p0Bar
  hphi_nonneg := mWc.hphi_nonneg
  hphi_mono := mWc.hphi_mono
  hphi_cont i := (mWc.hphi_lip i).continuousOn
  hpsi_nonneg := mWc.hpsi_nonneg
  hpsi_mono := mWc.hpsi_mono

/-- On a `DecompressionModel` ensemble, `wcRisk` of `ofDecompressionModels` equals
`pWc.totalRisk` identically. -/
theorem ofDecompressionModels_wcRisk_eq {G Theta : Type*} [MeasurableSpace G]
    (m : Theta → DecompressionModel G) (mWc : DecompressionModel G)
    (hm_n : ∀ θ, (m θ).n = mWc.n) (pWc : PureProfile mWc) (g : Theta → ℝ → G)
    (hg_anti : ∀ θ, AntitoneOn (fun t => (m θ).inspiredInert (g θ t) (pWc.z t))
      (Set.Icc 0 pWc.horizon))
    (hg_le_p0 : ∀ θ (i : Fin mWc.n),
      (m θ).inspiredInert (g θ 0) (pWc.z 0) ≤ (m θ).pInit (Fin.cast (hm_n θ).symm i))
    (hp0_le : ∀ θ (i : Fin mWc.n),
      (m θ).pInit (Fin.cast (hm_n θ).symm i) ≤ mWc.pInit i)
    (kHigh : Fin mWc.n → ℝ)
    (hk_mem : ∀ θ (i : Fin mWc.n),
      (m θ).rateConst (Fin.cast (hm_n θ).symm i) ∈ Set.Icc (mWc.rateConst i) (kHigh i))
    (hq_le : ∀ θ, ∀ t ∈ Set.Icc 0 pWc.horizon,
      (m θ).inspiredInert (g θ t) (pWc.z t) ≤ pWc.drivingInput t)
    (hM_ge : ∀ θ (i : Fin mWc.n), ∀ t ∈ Set.Icc 0 pWc.horizon,
      mWc.ceiling i (pWc.z t) ≤ (m θ).ceiling (Fin.cast (hm_n θ).symm i) (pWc.z t))
    (hqBar_anti : AntitoneOn pWc.drivingInput (Set.Icc 0 pWc.horizon))
    (hqBar_le_p0Bar : ∀ i : Fin mWc.n, pWc.drivingInput 0 ≤ mWc.pInit i) :
    (SaturationUncertainty.ofDecompressionModels m mWc hm_n pWc g
      hg_anti hg_le_p0 hp0_le kHigh hk_mem hq_le hM_ge hqBar_anti hqBar_le_p0Bar).wcRisk =
      pWc.totalRisk := by
  let u := SaturationUncertainty.ofDecompressionModels m mWc hm_n pWc g
    hg_anti hg_le_p0 hp0_le kHigh hk_mem hq_le hM_ge hqBar_anti hqBar_le_p0Bar
  change u.wcRisk = pWc.totalRisk
  rw [SaturationUncertainty.wcRisk_def, rs_pure_totalRisk_val]
  congr 1

end Papers.arxiv_2510_17551
end
