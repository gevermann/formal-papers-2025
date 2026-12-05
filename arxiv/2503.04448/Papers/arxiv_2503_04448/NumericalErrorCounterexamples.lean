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

public import Papers.arxiv_2503_04448.NumericalError

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2503_04448.CircleCalculus

/-!
# Boundary Counterexamples for Numerical Discretization Error Bounds

Genuine-carrier `PollingCircle` counterexamples demonstrating the necessity of the arc-exclusion
guards in Lemma `lemma:gproperties` and the pointwise grid-point statement and scaling in
Proposition `prop:error` for Tim Engels, Ivo Adan, Onno Boxma, and Jacques Resing, *Polling on a
circle with non-uniform batch arrivals* (`arXiv:2503.04448`, Appendix C.1). All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04448».counterexample_bounddiffxg_interior`,
  `counterexample_bounddiffxg_empty_Icc`, `counterexample_bounddiffyg_interior`:
  genuine-carrier counterexamples to the unguarded difference inequalities.
* `Papers.«arxiv-2503.04448».counterexample_prop_error_global_supnorm`,
  `stepCombDensity`, `stepCombCircle`, `counterexample_prop_error_spurious_invN`,
  `counterexample_prop_error_spurious_rho`: genuine-carrier counterexamples to the unedited
  global-norm, $1/N$-scaled, and $\rho^2$-weighted discretization error claims.

## Source correspondence

* Appendix C.1 (`main.tex`, `lemma:gproperties`, lines 2268–2287):
  arc-exclusion hypotheses $y \notin [x, u)$, $[0, 1]$-supremum in \eqref{eq:app_bounddiffxg},
  and $x \notin (y, u]$ in \eqref{eq:app_bounddiffyg}.
* Appendix C.1 (`main.tex`, `prop:error`, lines 2378–2389): grid-point LHS and scaling of
  $\epsilon$.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section Helpers

private lemma intervalIntegrable_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable g volume a b :=
  hg.mono_set (Set.uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))

private lemma abs_integral_picardLimit_pair_le (pc : PollingCircle) {b : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) {x z s t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hst : s ≤ t) :
    |∫ v in s..t, (pc.picardLimit b x v + pc.picardLimit b z v)| ≤
      2 * supNormIcc2 b *
        ∫ v in s..t, (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v) := by
  have hg := pc.bddMeasIcc2_picardLimit hb
  have hintL : IntervalIntegrable
      (fun v ↦ |pc.picardLimit b x v + pc.picardLimit b z v|) volume s t :=
    intervalIntegrable_of_mem_Icc hs ht
      (((hg.intervalIntegrable_right hx).add (hg.intervalIntegrable_right hz)).norm)
  have hintW : IntervalIntegrable
      (fun v ↦ 1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v) volume s t :=
    intervalIntegrable_of_mem_Icc hs ht
      (intervalIntegrable_const.add (pc.pi_intervalIntegrable.const_mul _))
  have hnorm : |∫ v in s..t, (pc.picardLimit b x v + pc.picardLimit b z v)| ≤
      ∫ v in s..t, |pc.picardLimit b x v + pc.picardLimit b z v| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun v ↦ pc.picardLimit b x v + pc.picardLimit b z v) (μ := volume) hst
  refine hnorm.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hst hintL (hintW.const_mul _) fun v hv ↦ ?_
  have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.trans hv.1, hv.2.trans ht.2⟩
  have h1 := pc.abs_picardLimit_le hb hx hv01
  have h2 := pc.abs_picardLimit_le hb hz hv01
  linarith [abs_add_le (pc.picardLimit b x v) (pc.picardLimit b z v),
    show 2 * (supNormIcc2 b +
        2 * pc.rho * (1 + pc.rho) * pc.pi v / (1 - pc.rho) * supNormIcc2 b) =
      2 * supNormIcc2 b * (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v) by ring]

private lemma gridPt_mem_Icc {N m : ℕ} (hm : m ≤ N) :
    ((m : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl := Nat.eq_zero_of_le_zero hm; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact ⟨div_nonneg (Nat.cast_nonneg m) hNpos.le, (div_le_one hNpos).mpr (Nat.cast_le.mpr hm)⟩

private lemma gridCellRight_mem_Icc {N m : ℕ} (hm : m < N) :
    (((m : ℝ) + 1) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have heq : ((m : ℝ) + 1) / (N : ℝ) = ((m + 1 : ℕ) : ℝ) / (N : ℝ) := by push_cast; rfl
  rw [heq]; exact gridPt_mem_Icc hm

private lemma integral_Ico_grid {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ u in ((a : ℝ) / (N : ℝ))..((b : ℝ) / (N : ℝ)), f u =
      ∑ m ∈ Finset.Ico a b, ∫ u in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)), f u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hdN : a + d < N := by omega
    rw [show a + (d + 1) = (a + d) + 1 by omega,
      Finset.sum_Ico_succ_top (Nat.le_add_right a d), ← ih hdN.le]
    have h1 := intervalIntegrable_of_mem_Icc (gridPt_mem_Icc (N := N) (m := a) (by omega))
      (gridPt_mem_Icc (N := N) hdN.le) hf
    have h2 := intervalIntegrable_of_mem_Icc (gridPt_mem_Icc (N := N) hdN.le)
      (gridCellRight_mem_Icc hdN) hf
    have hcast : (((a + d) + 1 : ℕ) : ℝ) / (N : ℝ) = (((a + d : ℕ) : ℝ) + 1) / (N : ℝ) := by
      push_cast; ring
    rw [hcast, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

end Helpers

section Counterexamples

private def mkHalfRhoCircle (pi : ℝ → ℝ) (hm : Measurable pi)
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pi x)
    (hbdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pi x ≤ M)
    (hint : ∫ x in (0 : ℝ)..1, pi x = 1) : PollingCircle :=
  { uniformSingleCircle with
    pi := pi
    hpi_meas := hm
    hpi_nonneg := hnn
    hpi_bdd := hbdd
    hpi_int := hint }

private lemma mkHalfRhoCircle_rho (pi : ℝ → ℝ) (hm : Measurable pi)
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pi x)
    (hbdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pi x ≤ M)
    (hint : ∫ x in (0 : ℝ)..1, pi x = 1) :
    (mkHalfRhoCircle pi hm hnn hbdd hint).rho = 1 / 2 := by
  rw [PollingCircle.rho_def, PollingCircle.meanBatch_def, PollingCircle.meanService_def]
  change uniformSingleCircle.lam * (∫ k : ℕ, (k : ℝ) ∂uniformSingleCircle.batchLaw) *
    (∫ b : ℝ≥0, (b : ℝ) ∂uniformSingleCircle.serviceLaw) = 1 / 2
  rw [← PollingCircle.meanBatch_def, ← PollingCircle.meanService_def, ← PollingCircle.rho_def]
  exact uniformSingleCircle_rho

private lemma integral_indicator_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (c : ℝ) :
    ∫ x in (0 : ℝ)..1, (Set.Icc a b).indicator (fun _ ↦ c) x = (b - a) * c := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr (Set.Icc_subset_Icc ha hb),
    setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma intervalIntegrable_of_bdd_meas {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ}
    (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ C) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hC x ⟨hx.1.le, hx.2⟩)⟩

private def uniformHalfCircle : PollingCircle :=
  mkHalfRhoCircle (fun _ ↦ 1) measurable_const (fun _ _ ↦ zero_le_one)
    ⟨1, fun _ _ ↦ le_rfl⟩ (by simp)

private lemma uniformHalfCircle_pi : uniformHalfCircle.pi = fun _ ↦ 1 := rfl
private lemma uniformHalfCircle_rho : uniformHalfCircle.rho = 1 / 2 :=
  mkHalfRhoCircle_rho _ _ _ _ _

private lemma bddMeasIcc2_const_one : BddMeasIcc2 (fun _ _ ↦ (1 : ℝ)) := by
  rw [bddMeasIcc2_iff]
  exact ⟨(measurable_const (a := (1 : ℝ))).indicator (measurableSet_Icc.prod measurableSet_Icc),
    1, fun _ _ _ _ ↦ by norm_num⟩

private lemma supNormIcc2_const_one : supNormIcc2 (fun _ _ ↦ (1 : ℝ)) = 1 :=
  le_antisymm (supNormIcc2_le fun _ _ _ _ ↦ by norm_num)
    (by
      have h := abs_le_supNormIcc2 bddMeasIcc2_const_one
        (x := 0) (y := 0) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
      norm_num at h; exact h)

private lemma supDiffFirst_const (c x u : ℝ) : supDiffFirst (fun _ _ ↦ c) x u = 0 := by
  rw [supDiffFirst_def]
  exact le_antisymm (Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; simp) le_rfl)
    (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; simp))

private lemma gridOscFirst_const (N : ℕ) (c : ℝ) : gridOscFirst N (fun _ _ ↦ c) = 0 := by
  rw [gridOscFirst_def]
  exact le_antisymm (Real.sSup_le (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; simp) le_rfl)
    (Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; simp))

private lemma gridOscSecond_const (N : ℕ) (c : ℝ) : gridOscSecond N (fun _ _ ↦ c) = 0 := by
  rw [gridOscSecond_def]
  exact le_antisymm (Real.sSup_le (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; simp) le_rfl)
    (Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; simp))

private lemma one_le_picardLimit_const_one (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ pc.picardLimit (fun _ _ ↦ 1) x y := by
  let b1 : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hsol := (pc.isPicardSolution_iff b1 (pc.picardLimit b1)).mp
    (pc.isPicardSolution_picardLimit bddMeasIcc2_const_one) x hx y hy
  rw [hsol, PollingCircle.picardStep_def, PollingCircle.picardKernel_def]
  have hnn : 0 ≤ circleIntegral x y
      (fun u ↦ pc.picardLimit b1 x u + pc.picardLimit b1 y u) :=
    circleIntegral_nonneg hx hy fun u hu ↦ add_nonneg
      (pc.picardLimit_nonneg bddMeasIcc2_const_one (fun _ _ _ _ ↦ zero_le_one) hx hu)
      (pc.picardLimit_nonneg bddMeasIcc2_const_one (fun _ _ _ _ ↦ zero_le_one) hy hu)
  linarith [mul_nonneg (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy)) hnn]

private lemma picardLimit_const_one_diag (pc : PollingCircle) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pc.picardLimit (fun _ _ ↦ 1) x x = 1 := by
  have hsol := (pc.isPicardSolution_iff (fun _ _ ↦ 1) _).mp
    (pc.isPicardSolution_picardLimit bddMeasIcc2_const_one) x hx x hx
  rw [hsol, PollingCircle.picardStep_def, PollingCircle.picardKernel_def, circleIntegral_self]
  ring

/-- Counterexample showing the first-coordinate difference bound for `picardLimit` fails without
the arc-exclusion hypothesis `y ∉ [x, u)`: when `x = 0`, `u = 1 / 10`, and `y = 0 ∈ [x, u)` on a
uniform-density `PollingCircle`, the circular integral wraps across `0` and produces a jump
strictly exceeding the unguarded right-hand side. -/
theorem counterexample_bounddiffxg_interior :
    ∃ (pc : PollingCircle) (b : ℝ → ℝ → ℝ) (x u y : ℝ),
      BddMeasIcc2 b ∧ (∀ x' ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b x' y') ∧
      x ∈ Set.Icc (0 : ℝ) 1 ∧ u ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
      x ≤ u ∧ y ∈ Set.Ico x u ∧
      (2 * pc.rho * supNormIcc2 b * pc.pi y / (1 - pc.rho)) *
          (∫ v in x..u, (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v)) +
        supDiffFirst b x u * (1 + 2 * pc.rho * pc.pi y / (1 - pc.rho)) <
      |pc.picardLimit b x y - pc.picardLimit b u y| := by
  let pc := uniformHalfCircle
  let b : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  refine ⟨pc, b, 0, 1 / 10, 0, bddMeasIcc2_const_one, fun _ _ _ _ ↦ zero_le_one,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hg00 : pc.picardLimit b 0 0 = 1 := picardLimit_const_one_diag pc (by norm_num)
  have hsol := (pc.isPicardSolution_iff b (pc.picardLimit b)).mp
    (pc.isPicardSolution_picardLimit bddMeasIcc2_const_one) (1 / 10) (by norm_num) 0 (by norm_num)
  have hg := pc.bddMeasIcc2_picardLimit bddMeasIcc2_const_one
  have hint : IntervalIntegrable
      (fun v ↦ pc.picardLimit b (1 / 10) v + pc.picardLimit b 0 v) volume (1 / 10) 1 :=
    intervalIntegrable_of_mem_Icc (by norm_num) (by norm_num)
      ((hg.intervalIntegrable_right (by norm_num)).add (hg.intervalIntegrable_right (by norm_num)))
  have hge : (9 / 5 : ℝ) ≤ ∫ v in (1 / 10 : ℝ)..1,
      (pc.picardLimit b (1 / 10) v + pc.picardLimit b 0 v) := by
    calc (9 / 5 : ℝ) = ∫ _ in (1 / 10 : ℝ)..1, (2 : ℝ) := by norm_num
      _ ≤ ∫ v in (1 / 10 : ℝ)..1, (pc.picardLimit b (1 / 10) v + pc.picardLimit b 0 v) :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint
            fun v hv ↦ by
              have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
              linarith [one_le_picardLimit_const_one pc (x := 1 / 10) (by norm_num) hv01,
                one_le_picardLimit_const_one pc (x := 0) (by norm_num) hv01]
  have hgu0 : (19 / 10 : ℝ) ≤ pc.picardLimit b (1 / 10) 0 := by
    rw [hsol, PollingCircle.picardStep_def, PollingCircle.picardKernel_def,
      circleIntegral_of_lt (by norm_num : (0 : ℝ) < 1 / 10), intervalIntegral.integral_same,
      add_zero]
    change _ ≤ uniformHalfCircle.rho * uniformHalfCircle.pi 0 * _ + 1
    rw [uniformHalfCircle_rho, uniformHalfCircle_pi]
    linarith
  have hrhs : (2 * pc.rho * supNormIcc2 b * pc.pi 0 / (1 - pc.rho)) *
        (∫ v in (0 : ℝ)..(1 / 10), (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v)) +
      supDiffFirst b 0 (1 / 10) * (1 + 2 * pc.rho * pc.pi 0 / (1 - pc.rho)) = 4 / 5 := by
    change (2 * uniformHalfCircle.rho * supNormIcc2 b * uniformHalfCircle.pi 0 /
        (1 - uniformHalfCircle.rho)) *
        (∫ v in (0 : ℝ)..(1 / 10),
          (1 + 2 * uniformHalfCircle.rho * (1 + uniformHalfCircle.rho) /
            (1 - uniformHalfCircle.rho) * uniformHalfCircle.pi v)) +
      supDiffFirst b 0 (1 / 10) *
        (1 + 2 * uniformHalfCircle.rho * uniformHalfCircle.pi 0 /
          (1 - uniformHalfCircle.rho)) = 4 / 5
    rw [uniformHalfCircle_rho, uniformHalfCircle_pi, supNormIcc2_const_one, supDiffFirst_const]
    norm_num
  rw [hrhs, hg00]
  have : (9 / 10 : ℝ) ≤ |1 - pc.picardLimit b (1 / 10) 0| := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  linarith

/-- Counterexample showing that replacing the full `[0, 1]` slice supremum `supDiffFirst` by a
supremum over `Set.Icc x y` fails when `y < x ≤ u`: then `Set.Icc x y = ∅`, so the restricted
supremum vanishes even though `y ∉ [x, u)` and `b` jumps between `x` and `u`. -/
theorem counterexample_bounddiffxg_empty_Icc :
    ∃ (pc : PollingCircle) (b : ℝ → ℝ → ℝ) (x u y : ℝ),
      BddMeasIcc2 b ∧ (∀ x' ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b x' y') ∧
      x ∈ Set.Icc (0 : ℝ) 1 ∧ u ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
      x ≤ u ∧ y ∉ Set.Ico x u ∧ Set.Icc x y = ∅ ∧
      (2 * pc.rho * supNormIcc2 b * pc.pi y / (1 - pc.rho)) *
          (∫ v in x..u, (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v)) +
        sSup ((fun v ↦ |b x v - b u v|) '' Set.Icc x y) *
          (1 + 2 * pc.rho * pc.pi y / (1 - pc.rho)) <
      |pc.picardLimit b x y - pc.picardLimit b u y| := by
  let pc := uniformHalfCircle
  let b : ℝ → ℝ → ℝ := fun x _ ↦ if x ≤ 99 / 100 then 0 else 1
  have hb : BddMeasIcc2 b := by
    rw [bddMeasIcc2_iff]
    have hF : Measurable (Function.uncurry b) :=
      Measurable.ite (measurableSet_le measurable_fst measurable_const)
        measurable_const measurable_const
    exact ⟨hF.indicator (measurableSet_Icc.prod measurableSet_Icc),
      1, fun x _ _ _ ↦ by dsimp only [b]; split_ifs <;> norm_num⟩
  have hb_sup : supNormIcc2 b ≤ 1 :=
    supNormIcc2_le fun _ _ _ _ ↦ by dsimp only [b]; split_ifs <;> norm_num
  have hempty : Set.Icc (99 / 100 : ℝ) 0 = ∅ := Set.Icc_eq_empty (by norm_num)
  refine ⟨pc, b, 99 / 100, 1, 0, hb,
    fun _ _ _ _ ↦ by dsimp only [b]; split_ifs <;> norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hempty, ?_⟩
  have hsol := (pc.isPicardSolution_iff b (pc.picardLimit b)).mp
    (pc.isPicardSolution_picardLimit hb)
  have hg10 : pc.picardLimit b 1 0 = 1 := by
    rw [hsol 1 (by norm_num) 0 (by norm_num), PollingCircle.picardStep_def,
      PollingCircle.picardKernel_def, circleIntegral_of_lt (by norm_num : (0 : ℝ) < 1),
      intervalIntegral.integral_same, intervalIntegral.integral_same]
    dsimp only [b]; norm_num
  have hg_x0 : |pc.picardLimit b (99 / 100) 0| ≤ 4 / 100 := by
    have h := hsol (99 / 100) (by norm_num) 0 (by norm_num)
    rw [PollingCircle.picardStep_def, PollingCircle.picardKernel_def,
      circleIntegral_of_lt (by norm_num : (0 : ℝ) < 99 / 100), intervalIntegral.integral_same,
      add_zero] at h
    have hbx0 : b (99 / 100) 0 = 0 := by dsimp only [b]; norm_num
    rw [hbx0, add_zero] at h
    have hbd_int : |∫ v in (99 / 100 : ℝ)..1,
        (pc.picardLimit b (99 / 100) v + pc.picardLimit b 0 v)| ≤ 8 / 100 := by
      have hpair := abs_integral_picardLimit_pair_le pc hb (x := 99 / 100) (z := 0)
        (s := 99 / 100) (t := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      have hint_val : ∫ v in (99 / 100 : ℝ)..1,
          (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v) = 4 / 100 := by
        change ∫ v in (99 / 100 : ℝ)..1,
          (1 + 2 * uniformHalfCircle.rho * (1 + uniformHalfCircle.rho) /
            (1 - uniformHalfCircle.rho) * uniformHalfCircle.pi v) = 4 / 100
        rw [uniformHalfCircle_rho, uniformHalfCircle_pi]; norm_num
      rw [hint_val] at hpair
      nlinarith [supNormIcc2_nonneg b]
    rw [h]
    change |uniformHalfCircle.rho * uniformHalfCircle.pi 0 * _| ≤ 4 / 100
    rw [uniformHalfCircle_rho, uniformHalfCircle_pi, abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  have hrhs_le : (2 * pc.rho * supNormIcc2 b * pc.pi 0 / (1 - pc.rho)) *
        (∫ v in (99 / 100 : ℝ)..1, (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v)) +
      sSup ((fun v ↦ |b (99 / 100) v - b 1 v|) '' Set.Icc (99 / 100) 0) *
        (1 + 2 * pc.rho * pc.pi 0 / (1 - pc.rho)) ≤ 8 / 100 := by
    rw [hempty, Set.image_empty, Real.sSup_empty, zero_mul, add_zero]
    change (2 * uniformHalfCircle.rho * supNormIcc2 b * uniformHalfCircle.pi 0 /
        (1 - uniformHalfCircle.rho)) *
      (∫ v in (99 / 100 : ℝ)..1,
        (1 + 2 * uniformHalfCircle.rho * (1 + uniformHalfCircle.rho) /
          (1 - uniformHalfCircle.rho) * uniformHalfCircle.pi v)) ≤ 8 / 100
    rw [uniformHalfCircle_rho, uniformHalfCircle_pi]
    have hint_val : ∫ v in (99 / 100 : ℝ)..1,
        (1 + 2 * (1 / 2 : ℝ) * (1 + 1 / 2) / (1 - 1 / 2) * 1) = 4 / 100 := by norm_num
    rw [hint_val]; norm_num
    linarith [hb_sup]
  have hlhs_ge : (96 / 100 : ℝ) ≤ |pc.picardLimit b (99 / 100) 0 - pc.picardLimit b 1 0| := by
    rw [hg10, abs_sub_comm]
    linarith [abs_le.mp hg_x0, le_abs_self (1 - pc.picardLimit b (99 / 100) 0)]
  linarith

/-- Counterexample showing the second-coordinate difference bound for `picardLimit` fails without
the arc-exclusion hypothesis `x ∉ (y, u]`: when `y = 0` and `x = u = 1 / 20 ∈ (y, u]` on a
uniform-density `PollingCircle`, the circular integral jumps from nearly a full turn to zero. -/
theorem counterexample_bounddiffyg_interior :
    ∃ (pc : PollingCircle) (b : ℝ → ℝ → ℝ) (x y u : ℝ),
      BddMeasIcc2 b ∧ (∀ x' ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b x' y') ∧
      x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧ u ∈ Set.Icc (0 : ℝ) 1 ∧
      y ≤ u ∧ x ∈ Set.Ioc y u ∧
      (2 * pc.rho * (2 - pc.rho) * supNormIcc2 b * pc.pi y / (1 - pc.rho)) *
          (∫ ω in y..u, (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω)) +
        pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi y * supDiffFirst b u y +
        2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b * |pc.pi y - pc.pi u| +
        |b x y - b x u| <
      |pc.picardLimit b x y - pc.picardLimit b x u| := by
  let pc := uniformHalfCircle
  let b : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  refine ⟨pc, b, 1 / 20, 0, 1 / 20, bddMeasIcc2_const_one, fun _ _ _ _ ↦ zero_le_one,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hgu : pc.picardLimit b (1 / 20) (1 / 20) = 1 := picardLimit_const_one_diag pc (by norm_num)
  have hsol := (pc.isPicardSolution_iff b (pc.picardLimit b)).mp
    (pc.isPicardSolution_picardLimit bddMeasIcc2_const_one) (1 / 20) (by norm_num) 0 (by norm_num)
  have hg := pc.bddMeasIcc2_picardLimit bddMeasIcc2_const_one
  have hint : IntervalIntegrable
      (fun v ↦ pc.picardLimit b (1 / 20) v + pc.picardLimit b 0 v) volume (1 / 20) 1 :=
    intervalIntegrable_of_mem_Icc (by norm_num) (by norm_num)
      ((hg.intervalIntegrable_right (by norm_num)).add (hg.intervalIntegrable_right (by norm_num)))
  have hge : (19 / 10 : ℝ) ≤ ∫ v in (1 / 20 : ℝ)..1,
      (pc.picardLimit b (1 / 20) v + pc.picardLimit b 0 v) := by
    calc (19 / 10 : ℝ) = ∫ _ in (1 / 20 : ℝ)..1, (2 : ℝ) := by norm_num
      _ ≤ ∫ v in (1 / 20 : ℝ)..1, (pc.picardLimit b (1 / 20) v + pc.picardLimit b 0 v) :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint
            fun v hv ↦ by
              have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
              linarith [one_le_picardLimit_const_one pc (x := 1 / 20) (by norm_num) hv01,
                one_le_picardLimit_const_one pc (x := 0) (by norm_num) hv01]
  have hgy : (39 / 20 : ℝ) ≤ pc.picardLimit b (1 / 20) 0 := by
    rw [hsol, PollingCircle.picardStep_def, PollingCircle.picardKernel_def,
      circleIntegral_of_lt (by norm_num : (0 : ℝ) < 1 / 20), intervalIntegral.integral_same,
      add_zero]
    change _ ≤ uniformHalfCircle.rho * uniformHalfCircle.pi 0 * _ + 1
    rw [uniformHalfCircle_rho, uniformHalfCircle_pi]; linarith
  have hrhs : (2 * pc.rho * (2 - pc.rho) * supNormIcc2 b * pc.pi 0 / (1 - pc.rho)) *
        (∫ ω in (0 : ℝ)..(1 / 20), (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω)) +
      pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi 0 * supDiffFirst b (1 / 20) 0 +
      2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b * |pc.pi 0 - pc.pi (1 / 20)| +
      |b (1 / 20) 0 - b (1 / 20) (1 / 20)| = 12 / 20 := by
    change (2 * uniformHalfCircle.rho * (2 - uniformHalfCircle.rho) * supNormIcc2 b *
          uniformHalfCircle.pi 0 / (1 - uniformHalfCircle.rho)) *
        (∫ ω in (0 : ℝ)..(1 / 20),
          (1 + 2 * uniformHalfCircle.rho * (1 + uniformHalfCircle.rho) /
            (1 - uniformHalfCircle.rho) * uniformHalfCircle.pi ω)) +
      uniformHalfCircle.rho * (1 + uniformHalfCircle.rho) / (1 - uniformHalfCircle.rho) *
        uniformHalfCircle.pi 0 * supDiffFirst b (1 / 20) 0 +
      2 * uniformHalfCircle.rho * (1 + uniformHalfCircle.rho) / (1 - uniformHalfCircle.rho) *
        supNormIcc2 b * |uniformHalfCircle.pi 0 - uniformHalfCircle.pi (1 / 20)| +
      |(1 : ℝ) - 1| = 12 / 20
    rw [uniformHalfCircle_rho, uniformHalfCircle_pi, supNormIcc2_const_one, supDiffFirst_const]
    norm_num
  rw [hrhs, hgu]
  have : (19 / 20 : ℝ) ≤ |pc.picardLimit b (1 / 20) 0 - 1| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith

/-- Counterexample showing the numerical discretization error bound cannot hold in global
supremum norm on `[0, 1]^2`: for a shifted-uniform density supported on `[99 / 100, 1]` and
`N = 50`, every grid point `j / 50` (`j < 50`) has `pi (j / 50) = 0`, making the right-hand side
vanish for all `j < 50`, whereas `picardLimit` strictly exceeds `1` on `[99 / 100, 1]` while the
piecewise-constant grid extension of `discPicardIter` equals `1` everywhere. -/
theorem counterexample_prop_error_global_supnorm :
    ∃ (pc : PollingCircle) (b : ℝ → ℝ → ℝ) (N n : ℕ) (δ : ℝ) (g₀ : ℕ → ℕ → ℝ),
      BddMeasIcc2 b ∧ (∀ x' ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b x' y') ∧
      0 < N ∧ 1 ≤ n ∧ 0 < δ ∧ pc.piRiemannSum N < 1 / pc.rho ∧
      gridSupNorm N
        (fun u v ↦ pc.discPicardIter N b g₀ n u v - pc.discPicardIter N b g₀ (n - 1) u v) ≤ δ ∧
      ∀ j < N,
        4 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * δ / (1 - pc.rho * pc.piRiemannSum N) +
        2 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * pc.riemannErrorEps N b * pc.piRiemannSum N /
          (1 - pc.rho * pc.piRiemannSum N) +
        pc.pi ((j : ℝ) / (N : ℝ)) * pc.riemannErrorEps N b <
        supNormIcc2 (fun x y ↦ pc.picardLimit b x y -
          pc.discPicardIter N b g₀ n (min (N - 1) ⌊(N : ℝ) * x⌋₊)
            (min (N - 1) ⌊(N : ℝ) * y⌋₊)) := by
  let pi_sh : ℝ → ℝ := (Set.Icc (99 / 100 : ℝ) 1).indicator (fun _ ↦ (100 : ℝ))
  have hm_sh : Measurable pi_sh := measurable_const.indicator measurableSet_Icc
  have hnn_sh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pi_sh x :=
    fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hbdd_sh : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pi_sh x ≤ M :=
    ⟨100, fun x _ ↦ by dsimp only [pi_sh]; rw [Set.indicator_apply]; split_ifs <;> norm_num⟩
  have hint_sh : ∫ x in (0 : ℝ)..1, pi_sh x = 1 := by
    dsimp only [pi_sh]
    rw [integral_indicator_Icc (by norm_num) (by norm_num) le_rfl]; norm_num
  let pc := mkHalfRhoCircle pi_sh hm_sh hnn_sh hbdd_sh hint_sh
  have hpc_pi : pc.pi = pi_sh := rfl
  have hpc_rho : pc.rho = 1 / 2 := mkHalfRhoCircle_rho _ _ _ _ _
  let b : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let g₀ : ℕ → ℕ → ℝ := fun _ _ ↦ 0
  have hpi_grid : ∀ m : ℕ, m < 50 → pc.pi ((m : ℝ) / (50 : ℝ)) = 0 := fun m hm ↦ by
    rw [hpc_pi]; dsimp only [pi_sh]
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    have hm49 : (m : ℝ) ≤ 49 := by exact_mod_cast Nat.lt_succ_iff.mp hm
    linarith [hmem.1]
  have hS : pc.piRiemannSum 50 = 0 := by
    rw [PollingCircle.piRiemannSum_def, Nat.cast_ofNat,
      Finset.sum_eq_zero fun m hm ↦ hpi_grid m (Finset.mem_range.mp hm), mul_zero]
  have hg1 : ∀ u < 50, ∀ v < 50, pc.discPicardIter 50 b g₀ 1 u v = 1 := fun u _ v hv ↦ by
    rw [PollingCircle.discPicardIter_succ, PollingCircle.discPicardIter_zero,
      PollingCircle.discPicardStep_def, PollingCircle.discPicardKernel_def, Nat.cast_ofNat,
      hpi_grid v hv]
    simp [b]
  have hg2 : ∀ u < 50, ∀ v < 50, pc.discPicardIter 50 b g₀ 2 u v = 1 := fun u _ v hv ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, PollingCircle.discPicardIter_succ,
      PollingCircle.discPicardStep_def, PollingCircle.discPicardKernel_def, Nat.cast_ofNat,
      hpi_grid v hv]
    simp [b]
  have hstop : gridSupNorm 50
      (fun u v ↦ pc.discPicardIter 50 b g₀ 2 u v - pc.discPicardIter 50 b g₀ 1 u v) ≤
      1 / 100 := by
    rw [gridSupNorm_le_iff (by norm_num)]
    intro u hu v hv; rw [hg2 u hu v hv, hg1 u hu v hv]; norm_num
  have hext_eq : (fun x y : ℝ ↦
      pc.discPicardIter 50 b g₀ 2 (min 49 ⌊(50 : ℝ) * x⌋₊) (min 49 ⌊(50 : ℝ) * y⌋₊)) =
      fun _ _ ↦ 1 := by
    ext x y
    exact hg2 _ (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
      _ (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have hgt1 : 2 ≤ pc.picardLimit b 0 (995 / 1000) := by
    have hsol := (pc.isPicardSolution_iff b (pc.picardLimit b)).mp
      (pc.isPicardSolution_picardLimit bddMeasIcc2_const_one) 0 (by norm_num)
      (995 / 1000) (by norm_num)
    have hg := pc.bddMeasIcc2_picardLimit bddMeasIcc2_const_one
    have hint_pair : IntervalIntegrable
        (fun v ↦ pc.picardLimit b 0 v + pc.picardLimit b (995 / 1000) v) volume 0 (995 / 1000) :=
      intervalIntegrable_of_mem_Icc (by norm_num) (by norm_num)
        ((hg.intervalIntegrable_right (by norm_num)).add
          (hg.intervalIntegrable_right (by norm_num)))
    have hint_ge : (995 / 500 : ℝ) ≤ ∫ v in (0 : ℝ)..(995 / 1000),
        (pc.picardLimit b 0 v + pc.picardLimit b (995 / 1000) v) := by
      calc (995 / 500 : ℝ) = ∫ _ in (0 : ℝ)..(995 / 1000), (2 : ℝ) := by norm_num
        _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            hint_pair fun v hv ↦ by
              have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1, by linarith [hv.2]⟩
              linarith [one_le_picardLimit_const_one pc (x := 0) (by norm_num) hv01,
                one_le_picardLimit_const_one pc (x := 995 / 1000) (by norm_num) hv01]
    have hpi_y : pc.pi (995 / 1000) = 100 := by
      rw [hpc_pi]; dsimp only [pi_sh]
      exact Set.indicator_of_mem (by norm_num) _
    rw [hsol, PollingCircle.picardStep_def, PollingCircle.picardKernel_def,
      circleIntegral_of_le (by norm_num : (0 : ℝ) ≤ 995 / 1000), hpc_rho, hpi_y]
    dsimp only [b]; linarith
  refine ⟨pc, b, 50, 2, 1 / 100, g₀, bddMeasIcc2_const_one, fun _ _ _ _ ↦ zero_le_one,
    by norm_num, by norm_num, by norm_num, by rw [hS, hpc_rho]; norm_num, hstop, ?_⟩
  intro j hj
  rw [Nat.cast_ofNat, hpi_grid j hj]
  simp only [mul_zero, zero_mul, zero_div, add_zero, show 50 - 1 = 49 from rfl]
  have hsub : (fun x y ↦ pc.picardLimit b x y -
      pc.discPicardIter 50 b g₀ 2 (min 49 ⌊50 * x⌋₊) (min 49 ⌊50 * y⌋₊)) =
      fun x y ↦ pc.picardLimit b x y - 1 := by
    ext x y; exact congr_arg (pc.picardLimit b x y - ·) (congr_fun₂ hext_eq x y)
  rw [hsub]
  have hbd := abs_le_supNormIcc2
    ((pc.bddMeasIcc2_picardLimit bddMeasIcc2_const_one).sub bddMeasIcc2_const_one)
    (x := 0) (y := 995 / 1000) (by norm_num) (by norm_num)
  dsimp only [b] at hgt1 ⊢
  linarith [le_abs_self (pc.picardLimit (fun _ _ ↦ 1) 0 (995 / 1000) - 1)]

/-- Two-interval arrival location density equal to `1` on `[0, 1 / 1000]`, `999 / 49` on
`[951 / 1000, 1]`, and `0` elsewhere, vanishing at every interior `N = 20` grid point `m / 20`
(`1 ≤ m < 20`). -/
def stepCombDensity (x : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) (1 / 1000)).indicator (fun _ ↦ (1 : ℝ)) x +
    (Set.Icc (951 / 1000 : ℝ) 1).indicator (fun _ ↦ (999 / 49 : ℝ)) x

/-- Definitional formula for `stepCombDensity`. -/
theorem stepCombDensity_def (x : ℝ) :
    stepCombDensity x =
      (Set.Icc (0 : ℝ) (1 / 1000)).indicator (fun _ ↦ (1 : ℝ)) x +
        (Set.Icc (951 / 1000 : ℝ) 1).indicator (fun _ ↦ (999 / 49 : ℝ)) x := (rfl)

private lemma measurable_stepCombDensity : Measurable stepCombDensity :=
  (measurable_const.indicator measurableSet_Icc).add
    (measurable_const.indicator measurableSet_Icc)

private lemma stepCombDensity_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ stepCombDensity x :=
  fun x _ ↦ add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (Set.indicator_nonneg (fun _ _ ↦ by norm_num) x)

private lemma stepCombDensity_bdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, stepCombDensity x ≤ M := by
  refine ⟨22, fun x _ ↦ ?_⟩
  rw [stepCombDensity_def]
  have h1 : (Set.Icc (0 : ℝ) (1 / 1000)).indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
    rw [Set.indicator_apply]; split_ifs <;> norm_num
  have h2 : (Set.Icc (951 / 1000 : ℝ) 1).indicator (fun _ ↦ (999 / 49 : ℝ)) x ≤ 999 / 49 := by
    rw [Set.indicator_apply]; split_ifs <;> norm_num
  linarith

private lemma stepCombDensity_integral : ∫ x in (0 : ℝ)..1, stepCombDensity x = 1 := by
  have hi1 : IntervalIntegrable
      ((Set.Icc (0 : ℝ) (1 / 1000)).indicator (fun _ ↦ (1 : ℝ))) volume 0 1 :=
    intervalIntegrable_of_bdd_meas (C := 1) (measurable_const.indicator measurableSet_Icc)
      fun x _ ↦ by rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hi2 : IntervalIntegrable
      ((Set.Icc (951 / 1000 : ℝ) 1).indicator (fun _ ↦ (999 / 49 : ℝ))) volume 0 1 :=
    intervalIntegrable_of_bdd_meas (C := 999 / 49) (measurable_const.indicator measurableSet_Icc)
      fun x _ ↦ by rw [Set.indicator_apply]; split_ifs <;> norm_num
  rw [show stepCombDensity = fun x ↦
      (Set.Icc (0 : ℝ) (1 / 1000)).indicator (fun _ ↦ (1 : ℝ)) x +
        (Set.Icc (951 / 1000 : ℝ) 1).indicator (fun _ ↦ (999 / 49 : ℝ)) x from rfl,
    intervalIntegral.integral_add hi1 hi2,
    integral_indicator_Icc le_rfl (by norm_num) (by norm_num),
    integral_indicator_Icc (by norm_num) (by norm_num) le_rfl]
  norm_num

/-- Genuine `PollingCircle` instance with arrival density `stepCombDensity` and traffic intensity
`rho = 1 / 2`. -/
def stepCombCircle : PollingCircle :=
  mkHalfRhoCircle stepCombDensity measurable_stepCombDensity stepCombDensity_nonneg
    stepCombDensity_bdd stepCombDensity_integral

/-- Definitional characterization of `stepCombCircle`'s density and traffic intensity. -/
theorem stepCombCircle_def :
    stepCombCircle.pi = stepCombDensity ∧ stepCombCircle.rho = 1 / 2 :=
  ⟨rfl, mkHalfRhoCircle_rho _ _ _ _ _⟩

/-- Counterexample showing that multiplying the third term of `riemannErrorEps` by a spurious
`1 / N` factor invalidates the discretization error bound: on `stepCombCircle` at `N = 20`, almost
all density mass lies inside the single open cell `(19 / 20, 1)`, so the `1 / N`-scaled error
underestimates the true discretization error at `(1 / 20, 0)` by an order of magnitude. -/
theorem counterexample_prop_error_spurious_invN :
    let pc := stepCombCircle
    let N : ℕ := 20
    let b : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let g₀ : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    let n : ℕ := 3
    let δ : ℝ := 1 / 1000
    let eps_printed : ℝ :=
      (4 * pc.rho ^ 2 * (2 - pc.rho) * supNormIcc2 b / (1 - pc.rho)) *
        ((1 / (N : ℝ)) * ∑ m ∈ Finset.range N, pc.pi ((m : ℝ) / (N : ℝ)) *
          ∫ ω in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
            (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω)) +
      (2 * pc.rho ^ 2 * (1 + pc.rho) / (1 - pc.rho)) * gridOscFirst N b * pc.piRiemannSum N +
      (4 * pc.rho ^ 2 * (1 + pc.rho) / (1 - pc.rho)) * supNormIcc2 b *
        ((1 / (N : ℝ)) * ∑ m ∈ Finset.range N,
          ∫ u in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
            |pc.pi ((m : ℝ) / (N : ℝ)) - pc.pi u|) +
      2 * pc.rho * gridOscSecond N b
    pc.piRiemannSum N < 1 / pc.rho ∧
    gridSupNorm N
      (fun u v ↦ pc.discPicardIter N b g₀ n u v - pc.discPicardIter N b g₀ (n - 1) u v) ≤ δ ∧
    4 * pc.rho * pc.pi ((0 : ℝ) / (N : ℝ)) * δ / (1 - pc.rho * pc.piRiemannSum N) +
      2 * pc.rho * pc.pi ((0 : ℝ) / (N : ℝ)) * eps_printed * pc.piRiemannSum N /
        (1 - pc.rho * pc.piRiemannSum N) +
      pc.pi ((0 : ℝ) / (N : ℝ)) * eps_printed <
      |pc.picardLimit b ((1 : ℝ) / (N : ℝ)) ((0 : ℝ) / (N : ℝ)) -
        pc.discPicardIter N b g₀ n 1 0| := by
  dsimp only
  obtain ⟨hpc_pi, hpc_rho⟩ := stepCombCircle_def
  let pc := stepCombCircle
  let b : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let g₀ : ℕ → ℕ → ℝ := fun _ _ ↦ 0
  have hpi0 : pc.pi 0 = 1 := by
    rw [hpc_pi, stepCombDensity_def, Set.indicator_of_mem (by norm_num),
      Set.indicator_of_notMem (by norm_num)]; norm_num
  have hpi_pos_m : ∀ m : ℕ, 1 ≤ m → m < 20 → pc.pi ((m : ℝ) / (20 : ℝ)) = 0 :=
    fun m hm1 hm20 ↦ by
      rw [hpc_pi, stepCombDensity_def]
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h2 : (m : ℝ) ≤ 19 := by exact_mod_cast Nat.lt_succ_iff.mp hm20
      rw [Set.indicator_of_notMem (fun h ↦ by linarith [h.2]),
        Set.indicator_of_notMem (fun h ↦ by linarith [h.1]), add_zero]
  have hpi_grid_le_one : ∀ m : ℕ, m < 20 → pc.pi ((m : ℝ) / (20 : ℝ)) ≤ 1 := fun m hm ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simpa using hpi0.le
    · rw [hpi_pos_m m hpos hm]; norm_num
  have hS : pc.piRiemannSum 20 = 1 / 20 := by
    rw [PollingCircle.piRiemannSum_def, Nat.cast_ofNat, Finset.sum_range_succ']
    have hzero : ∑ k ∈ Finset.range 19, pc.pi (((k + 1 : ℕ) : ℝ) / (20 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        hpi_pos_m (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega)
    rw [hzero, zero_add, Nat.cast_zero, zero_div, hpi0]; ring
  have hg1 : ∀ u < 20, ∀ v < 20, pc.discPicardIter 20 b g₀ 1 u v = 1 := fun u _ v _ ↦ by
    rw [PollingCircle.discPicardIter_succ, PollingCircle.discPicardIter_zero,
      PollingCircle.discPicardStep_def, PollingCircle.discPicardKernel_def]
    simp [b, g₀]
  have hg2_pos : ∀ u < 20, ∀ v : ℕ, 1 ≤ v → v < 20 → pc.discPicardIter 20 b g₀ 2 u v = 1 :=
    fun u _ v hv1 hv20 ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, PollingCircle.discPicardIter_succ,
        PollingCircle.discPicardStep_def, PollingCircle.discPicardKernel_def, Nat.cast_ofNat,
        hpi_pos_m v hv1 hv20]
      simp [b]
  have hg3_eq_g2 : ∀ u < 20, ∀ v < 20,
      pc.discPicardIter 20 b g₀ 3 u v = pc.discPicardIter 20 b g₀ 2 u v := by
    intro u hu v hv
    rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · rcases Nat.eq_zero_or_pos u with rfl | hu_pos
      · simp [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl,
          PollingCircle.discPicardStep_def, PollingCircle.discPicardKernel_def]
      · conv_lhs =>
          rw [show (3 : ℕ) = 2 + 1 from rfl, PollingCircle.discPicardIter_succ,
            PollingCircle.discPicardStep_def, PollingCircle.discPicardKernel_def]
        conv_rhs =>
          rw [show (2 : ℕ) = 1 + 1 from rfl, PollingCircle.discPicardIter_succ,
            PollingCircle.discPicardStep_def, PollingCircle.discPicardKernel_def]
        congr 2; refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [gridArc_of_lt hu_pos] at hm
        simp only [Finset.mem_union, Finset.mem_Ico, Nat.not_lt_zero, and_false, or_false] at hm
        rw [hg2_pos u hu m (hu_pos.trans_le hm.1) hm.2,
          hg2_pos 0 (by norm_num) m (hu_pos.trans_le hm.1) hm.2, hg1 u hu m hm.2,
          hg1 0 (by norm_num) m hm.2]
    · rw [show (3 : ℕ) = 2 + 1 from rfl, PollingCircle.discPicardIter_succ,
        PollingCircle.discPicardStep_def, PollingCircle.discPicardKernel_def, Nat.cast_ofNat,
        hpi_pos_m v hv_pos hv, hg2_pos u hu v hv_pos hv]
      simp [b]
  have hg3_10 : pc.discPicardIter 20 b g₀ 3 1 0 = 39 / 20 := by
    rw [hg3_eq_g2 1 (by norm_num) 0 (by norm_num),
      show (2 : ℕ) = 1 + 1 from rfl, PollingCircle.discPicardIter_succ,
      PollingCircle.discPicardStep_def, PollingCircle.discPicardKernel_def,
      Nat.cast_zero, zero_div, hpi0, hpc_rho, gridArc_of_lt (by norm_num : 0 < 1)]
    have hsum : ∑ m ∈ Finset.Ico 1 20 ∪ Finset.Ico 0 0,
        (pc.discPicardIter 20 b g₀ 1 1 m + pc.discPicardIter 20 b g₀ 1 0 m) = 38 := by
      rw [Finset.Ico_self, Finset.union_empty]
      have hc : ∑ m ∈ Finset.Ico 1 20,
          (pc.discPicardIter 20 b g₀ 1 1 m + pc.discPicardIter 20 b g₀ 1 0 m) =
          ∑ _m ∈ Finset.Ico 1 20, (2 : ℝ) :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hm20 := (Finset.mem_Ico.mp hm).2
          rw [hg1 1 (by norm_num) m hm20, hg1 0 (by norm_num) m hm20]; norm_num
      rw [hc, Finset.sum_const]; norm_num
    rw [hsum]; dsimp only [b]; norm_num
  have hstop : gridSupNorm 20
      (fun u v ↦ pc.discPicardIter 20 b g₀ 3 u v - pc.discPicardIter 20 b g₀ 2 u v) ≤
      1 / 1000 := by
    rw [gridSupNorm_le_iff (by norm_num)]
    intro u hu v hv; rw [hg3_eq_g2 u hu v hv]; norm_num
  have hsol := (pc.isPicardSolution_iff b (pc.picardLimit b)).mp
    (pc.isPicardSolution_picardLimit bddMeasIcc2_const_one)
  have hg := pc.bddMeasIcc2_picardLimit bddMeasIcc2_const_one
  have hg_hi : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 20), ∀ u ∈ Set.Icc (951 / 1000 : ℝ) 1,
      1 + (999 / 49 : ℝ) * (9 / 10) ≤ pc.picardLimit b z u := by
    intro z hz u hu
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    have hzu : z ≤ u := by linarith [hz.2, hu.1]
    have hpi_u : pc.pi u = 999 / 49 := by
      rw [hpc_pi, stepCombDensity_def, Set.indicator_of_notMem (fun h ↦ by linarith [hu.1, h.2]),
        Set.indicator_of_mem hu, zero_add]
    have hint_zu : IntervalIntegrable
        (fun v ↦ pc.picardLimit b z v + pc.picardLimit b u v) volume z u :=
      intervalIntegrable_of_mem_Icc hz01 hu01
        ((hg.intervalIntegrable_right hz01).add (hg.intervalIntegrable_right hu01))
    have hge_int : 2 * (u - z) ≤ ∫ v in z..u, (pc.picardLimit b z v + pc.picardLimit b u v) := by
      calc 2 * (u - z) = ∫ _ in z..u, (2 : ℝ) := by rw [intervalIntegral.integral_const]; ring
        _ ≤ _ := intervalIntegral.integral_mono_on hzu intervalIntegrable_const hint_zu
            fun v hv ↦ by
              have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hz01.1.trans hv.1, hv.2.trans hu01.2⟩
              linarith [one_le_picardLimit_const_one pc hz01 hv01,
                one_le_picardLimit_const_one pc hu01 hv01]
    rw [hsol z hz01 u hu01, PollingCircle.picardStep_def, PollingCircle.picardKernel_def,
      circleIntegral_of_le hzu, hpc_rho, hpi_u]
    dsimp only [b]; nlinarith [hz.2, hu.1]
  have hg_1_20_ge : (39 / 20 : ℝ) + 8991 / 10000 ≤ pc.picardLimit b (1 / 20) 0 := by
    let f_pair : ℝ → ℝ := fun v ↦ pc.picardLimit b (1 / 20) v + pc.picardLimit b 0 v
    have hf01 : IntervalIntegrable f_pair volume 0 1 :=
      (hg.intervalIntegrable_right (by norm_num)).add (hg.intervalIntegrable_right (by norm_num))
    have hf1 := intervalIntegrable_of_mem_Icc (by norm_num) (by norm_num) hf01
      (a := 1 / 20) (b := 951 / 1000)
    have hf2 := intervalIntegrable_of_mem_Icc (by norm_num) (by norm_num) hf01
      (a := 951 / 1000) (b := 1)
    have hlow1 : (901 / 500 : ℝ) ≤ ∫ v in (1 / 20 : ℝ)..(951 / 1000), f_pair v := by
      calc (901 / 500 : ℝ) = ∫ _ in (1 / 20 : ℝ)..(951 / 1000), (2 : ℝ) := by norm_num
        _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hf1
            fun v hv ↦ by
              have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
              dsimp only [f_pair]
              linarith [one_le_picardLimit_const_one pc (x := 1 / 20) (by norm_num) hv01,
                one_le_picardLimit_const_one pc (x := 0) (by norm_num) hv01]
    let c_hi : ℝ := 2 + 2 * (999 / 49) * (9 / 10)
    have hlow2 : (49 / 1000 : ℝ) * c_hi ≤ ∫ v in (951 / 1000 : ℝ)..1, f_pair v := by
      calc (49 / 1000 : ℝ) * c_hi = ∫ _ in (951 / 1000 : ℝ)..1, c_hi := by
            rw [intervalIntegral.integral_const]; norm_num
        _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hf2
            fun v hv ↦ by
              dsimp only [f_pair, c_hi]
              linarith [hg_hi (1 / 20) (by norm_num) v hv, hg_hi 0 (by norm_num) v hv]
    rw [hsol (1 / 20) (by norm_num) 0 (by norm_num), PollingCircle.picardStep_def,
      PollingCircle.picardKernel_def, circleIntegral_of_lt (by norm_num : (0 : ℝ) < 1 / 20),
      intervalIntegral.integral_same, add_zero, hpc_rho, hpi0,
      ← intervalIntegral.integral_add_adjacent_intervals hf1 hf2]
    dsimp only [b, c_hi] at hlow2 ⊢; linarith
  have ht1_le : (1 / (20 : ℝ)) * (∑ m ∈ Finset.range 20, pc.pi ((m : ℝ) / (20 : ℝ)) *
      ∫ ω in ((m : ℝ) / (20 : ℝ))..(((m : ℝ) + 1) / (20 : ℝ)),
        (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω)) ≤ 61 / 400 := by
    rw [Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range 19, pc.pi (((k + 1 : ℕ) : ℝ) / (20 : ℝ)) *
        ∫ ω in (((k + 1 : ℕ) : ℝ) / (20 : ℝ))..((((k + 1 : ℕ) : ℝ) + 1) / (20 : ℝ)),
          (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hpi_pos_m (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega), zero_mul]
    rw [htail, zero_add, Nat.cast_zero, zero_div, zero_add, hpi0, one_mul, hpc_rho]
    have hpi_sub : ∫ ω in (0 : ℝ)..(1 / 20), pc.pi ω ≤ 1 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc (by norm_num) (by norm_num)
          pc.pi_intervalIntegrable (a := 0) (b := 1 / 20))
        (intervalIntegrable_of_mem_Icc (by norm_num) (by norm_num)
          pc.pi_intervalIntegrable (a := 1 / 20) (b := 1))
      have hrem : 0 ≤ ∫ ω in (1 / 20 : ℝ)..1, pc.pi ω :=
        intervalIntegral.integral_nonneg (by norm_num) fun ω hω ↦
          pc.hpi_nonneg ω ⟨by linarith [hω.1], hω.2⟩
      linarith [pc.hpi_int]
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (intervalIntegrable_of_mem_Icc (by norm_num) (by norm_num)
          (pc.pi_intervalIntegrable.const_mul _) (a := 0) (b := 1 / 20)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    norm_num at hpi_sub ⊢; linarith
  have ht3_le : ∑ m ∈ Finset.range 20,
      ∫ u in ((m : ℝ) / (20 : ℝ))..(((m : ℝ) + 1) / (20 : ℝ)),
        |pc.pi ((m : ℝ) / (20 : ℝ)) - pc.pi u| ≤ 2 := by
    have hsum_le : ∑ m ∈ Finset.range 20,
        ∫ u in ((m : ℝ) / (20 : ℝ))..(((m : ℝ) + 1) / (20 : ℝ)),
          |pc.pi ((m : ℝ) / (20 : ℝ)) - pc.pi u| ≤
        ∑ m ∈ Finset.range 20,
          ∫ u in ((m : ℝ) / (20 : ℝ))..(((m : ℝ) + 1) / (20 : ℝ)), (1 + pc.pi u) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm20 := Finset.mem_range.mp hm
      have ham : ((m : ℝ) / (20 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
        simpa using gridPt_mem_Icc (N := 20) hm20.le
      have hbm : (((m : ℝ) + 1) / (20 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
        simpa using gridCellRight_mem_Icc (N := 20) hm20
      refine intervalIntegral.integral_mono_on
        (div_le_div_of_nonneg_right (by linarith) (by norm_num))
        (intervalIntegrable_of_mem_Icc ham hbm
          ((intervalIntegrable_const.sub pc.pi_intervalIntegrable).norm))
        (intervalIntegrable_of_mem_Icc ham hbm
          (intervalIntegrable_const.add pc.pi_intervalIntegrable))
        fun u hu ↦ ?_
      have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨ham.1.trans hu.1, hu.2.trans hbm.2⟩
      have hpm0 : 0 ≤ pc.pi ((m : ℝ) / (20 : ℝ)) := pc.hpi_nonneg _ ham
      have hpm1 : pc.pi ((m : ℝ) / (20 : ℝ)) ≤ 1 := by simpa using hpi_grid_le_one m hm20
      linarith [abs_sub_le (pc.pi ((m : ℝ) / (20 : ℝ))) 0 (pc.pi u),
        show |pc.pi ((m : ℝ) / (20 : ℝ)) - 0| = pc.pi ((m : ℝ) / (20 : ℝ)) by
          rw [sub_zero, abs_of_nonneg hpm0],
        show |0 - pc.pi u| = pc.pi u by
          rw [zero_sub, abs_neg, abs_of_nonneg (pc.hpi_nonneg u hu01)]]
    have hpart := integral_Ico_grid (N := 20) (a := 0) (b := 20) (by omega) le_rfl
      ((intervalIntegrable_const (c := (1 : ℝ))).add pc.pi_intervalIntegrable)
    rw [← Finset.range_eq_Ico, Nat.cast_zero, zero_div,
      show ((20 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = 1 by norm_num,
      intervalIntegral.integral_add (intervalIntegrable_const (c := (1 : ℝ)))
        pc.pi_intervalIntegrable,
      intervalIntegral.integral_const, pc.hpi_int] at hpart
    norm_num at hpart; linarith
  refine ⟨by rw [hS, hpc_rho]; norm_num, hstop, ?_⟩
  rw [zero_div, Nat.cast_ofNat,
    hpc_rho, hpi0, hS, supNormIcc2_const_one, gridOscFirst_const, gridOscSecond_const, hg3_10]
  have herr_ge : (8991 / 10000 : ℝ) ≤ |pc.picardLimit b (1 / 20) 0 - 39 / 20| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [hpc_rho] at ht1_le
  dsimp only [pc, b] at ht1_le ht3_le herr_ge ⊢
  norm_num at ht1_le ⊢
  linarith [ht1_le, ht3_le, herr_ge]

/-- Counterexample showing that duplicating the factor `pc.rho` in the middle discretization term
`2 * pc.rho * pc.pi (j / N) * riemannErrorEps N b * (pc.rho * pc.piRiemannSum N) / ...` fails for
light traffic (`pc.rho = 1 / 5 < 1 / 2`): at `N = 40` on a uniform-density `PollingCircle` with
`b` vanishing on the `40` grid lines `y = m / 40` and equal to `1` elsewhere, the true grid error
strictly exceeds the `pc.rho ^ 2`-weighted formula. -/
theorem counterexample_prop_error_spurious_rho :
    ∃ (pc : PollingCircle) (b : ℝ → ℝ → ℝ) (N n i j : ℕ) (δ : ℝ) (g₀ : ℕ → ℕ → ℝ),
      BddMeasIcc2 b ∧ (∀ x' ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b x' y') ∧
      i < N ∧ j < N ∧ 1 ≤ n ∧ 0 < δ ∧ pc.piRiemannSum N < 1 / pc.rho ∧
      gridSupNorm N
        (fun u v ↦ pc.discPicardIter N b g₀ n u v - pc.discPicardIter N b g₀ (n - 1) u v) ≤ δ ∧
      4 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * δ / (1 - pc.rho * pc.piRiemannSum N) +
        2 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * pc.riemannErrorEps N b *
          (pc.rho * pc.piRiemannSum N) / (1 - pc.rho * pc.piRiemannSum N) +
        pc.pi ((j : ℝ) / (N : ℝ)) * pc.riemannErrorEps N b <
      |pc.picardLimit b ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) -
        pc.discPicardIter N b g₀ n i j| := by
  have hprod : uniformHalfCircle.meanBatch * uniformHalfCircle.meanService = 1 := by
    have h1 := uniformHalfCircle_rho
    rw [PollingCircle.rho_def] at h1
    have hlam : uniformHalfCircle.lam = 1 / 2 := uniformSingleCircle_lam
    rw [hlam] at h1; linarith
  let pc := uniformHalfCircle.scaleRate (1 / 5) (by norm_num)
    (by rw [mul_assoc, hprod]; norm_num)
  have hpc_pi : pc.pi = fun _ ↦ 1 := by
    dsimp only [pc]; rw [PollingCircle.scaleRate_pi, uniformHalfCircle_pi]
  have hpc_rho : pc.rho = 1 / 5 := by
    dsimp only [pc]; rw [PollingCircle.scaleRate_rho, mul_assoc, hprod, mul_one]
  let S_grid : Finset ℝ := (Finset.range 40).image (fun m : ℕ ↦ (m : ℝ) / 40)
  let b : ℝ → ℝ → ℝ := fun _ y ↦ if y ∈ S_grid then 0 else 1
  have hb_meas_fn : Measurable (fun y : ℝ ↦ if y ∈ S_grid then (0 : ℝ) else 1) :=
    Measurable.ite S_grid.measurableSet measurable_const measurable_const
  have hb : BddMeasIcc2 b := by
    rw [bddMeasIcc2_iff]
    exact ⟨(hb_meas_fn.comp measurable_snd).indicator (measurableSet_Icc.prod measurableSet_Icc),
      1, fun _ _ y _ ↦ by dsimp only [b]; split_ifs <;> norm_num⟩
  have hb_sup : supNormIcc2 b ≤ 1 :=
    supNormIcc2_le fun _ _ _ _ ↦ by dsimp only [b]; split_ifs <;> norm_num
  have hosc1 : gridOscFirst 40 b = 0 := by
    rw [gridOscFirst_def]
    exact le_antisymm (Real.sSup_le (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; simp [b]) le_rfl)
      (Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; simp))
  have hosc2 : gridOscSecond 40 b ≤ 1 := by
    rw [gridOscSecond_def]
    exact Real.sSup_le (by
      rintro _ ⟨_, _, _, _, _, _, rfl⟩; dsimp only [b]; split_ifs <;> norm_num) zero_le_one
  have hb_grid : ∀ (x : ℝ) (m : ℕ), m < 40 → b x ((m : ℝ) / (40 : ℝ)) = 0 := fun x m hm ↦ by
    dsimp only [b]
    exact ite_eq_left_iff.mpr fun h ↦
      absurd (Finset.mem_image_of_mem (fun k : ℕ ↦ (k : ℝ) / 40) (Finset.mem_range.mpr hm)) h
  let g₀ : ℕ → ℕ → ℝ := fun _ _ ↦ 0
  have hg1 : ∀ u < 40, ∀ v < 40, pc.discPicardIter 40 b g₀ 1 u v = 0 := fun u _ v hv ↦ by
    rw [PollingCircle.discPicardIter_succ, PollingCircle.discPicardIter_zero,
      PollingCircle.discPicardStep_def, PollingCircle.discPicardKernel_def, Nat.cast_ofNat,
      hb_grid ((u : ℝ) / 40) v hv]
    simp [g₀]
  have hstop : gridSupNorm 40
      (fun u v ↦ pc.discPicardIter 40 b g₀ 1 u v - pc.discPicardIter 40 b g₀ 0 u v) ≤
      1 / 10000 := by
    rw [gridSupNorm_le_iff (by norm_num)]
    intro u hu v hv; rw [hg1 u hu v hv, PollingCircle.discPicardIter_zero]; norm_num [g₀]
  have hS : pc.piRiemannSum 40 = 1 := by
    rw [PollingCircle.piRiemannSum_def, hpc_pi]; norm_num
  have hae_one : (fun y ↦ b 0 y) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
    have hnull : volume (S_grid : Set ℝ) = 0 := S_grid.finite_toSet.measure_zero volume
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun y hy ↦ ?_
    dsimp only [b]; exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_coe.mpr h) hy
  have hg_iter_ge : (117 / 250 : ℝ) ≤ pc.picardLimit b (1 / 40) 0 := by
    have hmono : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        pc.picardIter b (fun _ _ ↦ 0) n x y ≤
          pc.picardIter b (fun _ _ ↦ 0) (n + 1) x y := by
      intro n; induction n with
      | zero =>
        intro x _ y _
        rw [PollingCircle.picardIter_zero, PollingCircle.picardIter_succ,
          PollingCircle.picardStep_def, PollingCircle.picardKernel_def]
        dsimp only [b]; split_ifs <;> simp [circleIntegral_def]
      | succ n ih =>
        intro x hx y hy
        have hkn := pc.bddMeasIcc2_picardIter hb BddMeasIcc2.zero n
        have hkn1 := pc.bddMeasIcc2_picardIter hb BddMeasIcc2.zero (n + 1)
        rw [PollingCircle.picardIter_succ, PollingCircle.picardIter_succ,
          PollingCircle.picardStep_def, PollingCircle.picardStep_def, add_le_add_iff_right,
          PollingCircle.picardKernel_def, PollingCircle.picardKernel_def]
        exact mul_le_mul_of_nonneg_left
          (circleIntegral_mono hx hy
            ((hkn.intervalIntegrable_right hx).add (hkn.intervalIntegrable_right hy))
            ((hkn1.intervalIntegrable_right hx).add (hkn1.intervalIntegrable_right hy))
            fun w hw ↦ add_le_add (ih x hx w hw) (ih y hy w hw))
          (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy))
    have hg3_le : pc.picardIter b (fun _ _ ↦ 0) 3 (1 / 40) 0 ≤
        pc.picardLimit b (1 / 40) 0 := by
      have hle_from3 : ∀ m : ℕ, pc.picardIter b (fun _ _ ↦ 0) 3 (1 / 40) 0 ≤
          pc.picardIter b (fun _ _ ↦ 0) (m + 3) (1 / 40) 0 := by
        intro m; induction m with
        | zero => exact le_rfl
        | succ m ihm =>
          exact ihm.trans (by
            simpa only [Nat.succ_add] using
              hmono (m + 3) (1 / 40) (by norm_num) 0 (by norm_num))
      exact ge_of_tendsto'
        ((tendsto_add_atTop_iff_nat 3).mpr
          (pc.tendsto_picardIter hb BddMeasIcc2.zero
            (x := 1 / 40) (by norm_num) (y := 0) (by norm_num)))
        hle_from3
    have hg1_eq : ∀ x y, pc.picardIter b (fun _ _ ↦ 0) 1 x y = b 0 y := fun x y ↦ by
      rw [PollingCircle.picardIter_succ, PollingCircle.picardIter_zero,
        PollingCircle.picardStep_def, PollingCircle.picardKernel_def]
      simp [b, circleIntegral_def]
    have hg2_u : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 40), ∀ u ∈ Set.Icc (1 / 40 : ℝ) 1,
        b 0 u + (2 / 5 : ℝ) * (u - z) ≤ pc.picardIter b (fun _ _ ↦ 0) 2 z u := by
      intro z hz u hu
      have hzu : z ≤ u := hz.2.trans hu.1
      rw [show (2 : ℕ) = 1 + 1 from rfl, PollingCircle.picardIter_succ,
        PollingCircle.picardStep_def, PollingCircle.picardKernel_def,
        circleIntegral_of_le hzu, hpc_rho, hpc_pi]
      have hint_eq : ∫ w in z..u,
          (pc.picardIter b (fun _ _ ↦ 0) 1 z w + pc.picardIter b (fun _ _ ↦ 0) 1 u w) =
          ∫ _ in z..u, (2 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hae_one] with w hw _
        rw [hg1_eq, hg1_eq, hw]; norm_num
      rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul]; dsimp only [b]; linarith
    have hg3_val : (117 / 250 : ℝ) ≤ pc.picardIter b (fun _ _ ↦ 0) 3 (1 / 40) 0 := by
      have hb0 : b (1 / 40) 0 = 0 := by simpa using hb_grid (1 / 40) 0 (by norm_num)
      rw [show (3 : ℕ) = 2 + 1 from rfl, PollingCircle.picardIter_succ,
        PollingCircle.picardStep_def, PollingCircle.picardKernel_def,
        circleIntegral_of_lt (by norm_num : (0 : ℝ) < 1 / 40), intervalIntegral.integral_same,
        add_zero, hb0, add_zero, hpc_rho, hpc_pi]
      have hg2_bm := pc.bddMeasIcc2_picardIter hb BddMeasIcc2.zero 2
      have hint_R := intervalIntegrable_of_mem_Icc (by norm_num) (by norm_num)
        ((hg2_bm.intervalIntegrable_right (x := 1 / 40) (by norm_num)).add
          (hg2_bm.intervalIntegrable_right (x := 0) (by norm_num)))
        (a := 1 / 40) (b := 1)
      let lin_fn : ℝ → ℝ := fun u ↦ (2 - 1 / 100) + (4 / 5) * u
      have hint_L : IntervalIntegrable lin_fn volume (1 / 40) 1 :=
        intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_id.const_mul _)
      have hae_le : lin_fn ≤ᵐ[volume.restrict (Set.Icc (1 / 40 : ℝ) 1)]
          fun u ↦ pc.picardIter b (fun _ _ ↦ 0) 2 (1 / 40) u +
            pc.picardIter b (fun _ _ ↦ 0) 2 0 u := by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hae_one] with u hu hu_mem
        have h_a := hg2_u (1 / 40) ⟨by norm_num, le_rfl⟩ u hu_mem
        have h_b := hg2_u 0 ⟨le_rfl, by norm_num⟩ u hu_mem
        rw [hu] at h_a h_b
        dsimp only [lin_fn]; linarith
      have hint_lin_val : ∫ u in (1 / 40 : ℝ)..1, lin_fn u = 117 / 50 := by
        dsimp only [lin_fn]
        rw [intervalIntegral.integral_add intervalIntegrable_const
            (intervalIntegral.intervalIntegrable_id.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
        norm_num
      have hmono_int := intervalIntegral.integral_mono_ae_restrict (by norm_num) hint_L hint_R
        hae_le
      rw [hint_lin_val] at hmono_int
      linarith
    exact hg3_val.trans hg3_le
  have heps_le : pc.riemannErrorEps 40 b ≤ 259 / 625 := by
    rw [PollingCircle.riemannErrorEps_def, Nat.cast_ofNat, hpc_rho, hpc_pi, hosc1]
    dsimp only
    have ht3 : ∑ m ∈ Finset.range 40,
        ∫ u in ((m : ℝ) / 40)..(((m : ℝ) + 1) / 40), |(1 : ℝ) - 1| = 0 := by
      simp
    rw [ht3]
    have ht1 : ∑ m ∈ Finset.range 40, (1 : ℝ) *
        ∫ ω in ((m : ℝ) / 40)..(((m : ℝ) + 1) / 40),
          (1 + 2 * (1 / 5 : ℝ) * (1 + 1 / 5) / (1 - 1 / 5) * 1) = 8 / 5 := by
      have hc : ∀ m ∈ Finset.range 40, (1 : ℝ) *
          (∫ _ω in ((m : ℝ) / 40)..(((m : ℝ) + 1) / 40),
            (1 + 2 * (1 / 5 : ℝ) * (1 + 1 / 5) / (1 - 1 / 5) * 1)) = 2 / 50 := fun m _ ↦ by
        rw [one_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [Finset.sum_congr rfl hc, Finset.sum_const]; norm_num
    rw [ht1]; norm_num
    linarith [hb_sup, hosc2]
  refine ⟨pc, b, 40, 1, 1, 0, 1 / 10000, g₀, hb,
    fun _ _ _ _ ↦ by dsimp only [b]; split_ifs <;> norm_num,
    by norm_num, by norm_num, le_rfl, by norm_num, by rw [hS, hpc_rho]; norm_num, hstop, ?_⟩
  rw [Nat.cast_one, Nat.cast_zero, zero_div, Nat.cast_ofNat, hpc_rho, hpc_pi, hS,
    hg1 1 (by norm_num) 0 (by norm_num), sub_zero]
  dsimp only
  have herr_ge : (117 / 250 : ℝ) ≤ |pc.picardLimit b (1 / 40) 0| :=
    hg_iter_ge.trans (le_abs_self _)
  norm_num
  linarith [herr_ge, heps_le, pc.riemannErrorEps_nonneg 40 b]

end Counterexamples

end Papers.arxiv_2503_04448
