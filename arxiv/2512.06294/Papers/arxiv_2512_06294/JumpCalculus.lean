module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2512_06294.CountingPaths

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Pathwise Jump Itô Calculus on Random Time Change Trajectories

Pathwise raw and compensated jump Itô formulas, Radon–Nikodym / Girsanov likelihood-ratio product
identities, and quadratic product rules for compensated counting integrals along orderly Random Time
Change (RTC) reaction trajectories under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.pathwise_jump_formula_raw`, `pathwise_jump_formula_compensated`,
  `pathwise_jump_formula_generator`: raw, compensated, and time-homogeneous Markov generator forms
  of the pathwise jump Itô formula.
* `Papers.arxiv_2512_06294.pathwiseLikelihoodRatio`, `pathwiseLikelihoodRatioLeft`: pathwise and
  predictable left-limit Radon–Nikodym likelihood ratios for tilted reaction propensities.
* `Papers.arxiv_2512_06294.pathwise_exponential_likelihood_jump_formula`: pathwise Girsanov
  product identity for solutions of the Kolmogorov backward equation.
* `Papers.arxiv_2512_06294.pathwise_compensated_mul_eq`: pathwise quadratic product rule for sums
  of compensated counting integrals.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Equations (`eq:lr_is`), (`eq:ito`), and (`eq:ito_bis`), lines 2132–2178.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

section PathwiseIto

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
      have h1 := hf i₀ (Finset.mem_insert_self i₀ s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert hi₀] using h1.add h2

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
      have h1 := hf i₀ (Finset.mem_insert_self i₀ s)
      have h2 : IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b :=
        intervalIntegrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert hi₀]
      rw [intervalIntegral.integral_add h1 h2,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem sum_sub_pts {m : ℕ} (pts : Fin (m + 1) → ℝ) (f : ℝ → ℝ) :
    ∑ j : Fin m, (f (pts j.succ) - f (pts j.castSucc)) =
      f (pts (Fin.last m)) - f (pts 0) := by
  induction m with
  | zero => simp [Fin.last]
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have h := ih (fun i ↦ pts i.castSucc)
      simp only [Fin.castSucc_zero] at h
      have hsum : (∑ i : Fin m, (f (pts i.castSucc.succ) - f (pts i.castSucc.castSucc))) =
          ∑ j : Fin m, (f (pts j.succ.castSucc) - f (pts j.castSucc.castSucc)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc]
      rw [hsum, h, Fin.succ_last]
      ring

private theorem intervalIntegrable_pts_aux {F : ℝ → ℝ} :
    ∀ {m : ℕ} (pts : Fin (m + 1) → ℝ),
      (∀ j : Fin m, IntervalIntegrable F volume (pts j.castSucc) (pts j.succ)) →
      IntervalIntegrable F volume (pts 0) (pts (Fin.last m))
  | 0, _, _ => IntervalIntegrable.refl
  | m + 1, pts, hsub => by
      have h1 := intervalIntegrable_pts_aux (fun i ↦ pts i.castSucc) fun j ↦ by
        simpa only [Fin.succ_castSucc] using hsub j.castSucc
      simpa only [Fin.castSucc_zero, Fin.succ_last] using h1.trans (hsub (Fin.last m))

private theorem sum_intervalIntegral_pts_aux {F : ℝ → ℝ} :
    ∀ {m : ℕ} (pts : Fin (m + 1) → ℝ),
      (∀ j : Fin m, IntervalIntegrable F volume (pts j.castSucc) (pts j.succ)) →
      (∑ j : Fin m, ∫ s in (pts j.castSucc)..(pts j.succ), F s) =
        ∫ s in (pts 0)..(pts (Fin.last m)), F s
  | 0, _, _ => by simp [Fin.last]
  | m + 1, pts, hint => by
      rw [Fin.sum_univ_castSucc]
      have h1 : IntervalIntegrable F volume (pts 0) (pts (Fin.last m).castSucc) := by
        simpa only [Fin.castSucc_zero] using
          intervalIntegrable_pts_aux (fun i ↦ pts i.castSucc) fun j ↦ by
            simpa only [Fin.succ_castSucc] using hint j.castSucc
      have hsum : (∑ i : Fin m, ∫ s in (pts i.castSucc.castSucc)..(pts i.castSucc.succ), F s) =
          ∑ j : Fin m, ∫ s in (pts j.castSucc.castSucc)..(pts j.succ.castSucc), F s :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc]
      rw [hsum, sum_intervalIntegral_pts_aux (fun i ↦ pts i.castSucc) fun j ↦ by
        simpa only [Fin.succ_castSucc] using hint j.castSucc]
      simp only [Fin.castSucc_zero]
      rw [intervalIntegral.integral_add_adjacent_intervals h1 (hint (Fin.last m)), Fin.succ_last]

private theorem sum_intervalIntegral_pts {m : ℕ} {pts : Fin (m + 1) → ℝ} {a b : ℝ}
    (hpts0 : pts 0 = a) (hpts_last : pts (Fin.last m) = b)
    {F : ℝ → ℝ} (hint : ∀ j : Fin m, IntervalIntegrable F volume (pts j.castSucc) (pts j.succ)) :
    (∑ j : Fin m, ∫ s in (pts j.castSucc)..(pts j.succ), F s) = ∫ s in a..b, F s := by
  rw [← hpts0, ← hpts_last]
  exact sum_intervalIntegral_pts_aux pts hint

private theorem countingIntegral_eq_sum_pts {C : ℝ → ℕ} (hmono : Monotone C)
    {m : ℕ} {pts : Fin (m + 1) → ℝ} {a b : ℝ}
    (hpts0 : pts 0 = a) (hpts_last : pts (Fin.last m) = b) (hpts_mono : StrictMono pts)
    (hcov : {s ∈ Set.Ioc a b | 0 < countingJump C s} ⊆ Set.range (fun j : Fin m ↦ pts j.succ))
    (Φ : ℝ → ℝ) :
    countingIntegral C Φ a b =
      ∑ j : Fin m, (countingJump C (pts j.succ) : ℝ) * Φ (pts j.succ) := by
  classical
  rw [countingIntegral_eq_sum_toFinset hmono]
  let P : Finset ℝ := Finset.univ.image (fun j : Fin m ↦ pts j.succ)
  have hsub : (finite_jumpSet_Ioc hmono a b).toFinset ⊆ P := by
    intro s hs
    rw [Set.Finite.mem_toFinset] at hs
    obtain ⟨j, hj⟩ := hcov hs
    dsimp only at hj
    subst hj
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    intro j₁ _ j₂ _ heq
    exact Fin.succ_injective _ (hpts_mono.injective heq)
  · intro s hsP hsnot
    rw [Set.Finite.mem_toFinset] at hsnot
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsP
    have hs_Ioc : pts j.succ ∈ Set.Ioc a b :=
      ⟨lt_of_le_of_lt (hpts0 ▸ hpts_mono.monotone (Fin.zero_le _))
        (hpts_mono j.castSucc_lt_succ),
       hpts_last ▸ hpts_mono.monotone (Fin.le_last _)⟩
    have hj0 : countingJump C (pts j.succ) = 0 :=
      Nat.eq_zero_of_not_pos fun hp ↦ hsnot ⟨hs_Ioc, hp⟩
    rw [hj0]
    simp

/-- Raw counting form of the pathwise jump Itô formula along an orderly RTC trajectory. -/
theorem pathwise_jump_formula_raw {N M : ℕ} {net : StochasticReactionNetwork N M}
    {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {x₀ : Fin N → ℕ}
    {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (g g' : (Fin N → ℕ) → ℝ → ℝ)
    (hcont : ∀ y, ContinuousOn (g y) (Set.Icc a b))
    (hderiv : ∀ y, ∀ s ∈ Set.Ioo a b, HasDerivAt (g y) (g' y s) s)
    (hint : ∀ y, IntervalIntegrable (g' y) volume a b) :
    g (X b) b - g (X a) a =
      (∫ s in a..b, g' (X s) s) +
        ∑ k : Fin M, countingIntegral (R k)
          (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ g y s) (rtcPreJumpState net x₀ R s)) a b := by
  classical
  obtain ⟨m, pts, hpts0, hpts_last, hpts_mono, hconst, hpre, hcov⟩ :=
    htraj.piecewise_constant_partition ha hab hb
  have htel := sum_sub_pts pts (fun t ↦ g (X t) t)
  rw [hpts0, hpts_last] at htel
  rw [← htel]
  have hsplit : ∀ j : Fin m,
      g (X (pts j.succ)) (pts j.succ) - g (X (pts j.castSucc)) (pts j.castSucc) =
        (∫ s in (pts j.castSucc)..(pts j.succ), g' (X s) s) +
          ∑ k : Fin M, (countingJump (R k) (pts j.succ) : ℝ) *
            shiftDiff (net.stoich k) (fun y ↦ g y (pts j.succ))
              (rtcPreJumpState net x₀ R (pts j.succ)) := by
    intro j
    let u_L := pts j.castSucc
    let u_R := pts j.succ
    have haL : a ≤ u_L := hpts0 ▸ hpts_mono.monotone (Fin.zero_le _)
    have hRb : u_R ≤ b := hpts_last ▸ hpts_mono.monotone (Fin.le_last _)
    have hLR : u_L < u_R := hpts_mono j.castSucc_lt_succ
    have hdrift : g (X u_L) u_R - g (X u_L) u_L = ∫ s in u_L..u_R, g' (X s) s := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hLR.le
        ((hcont (X u_L)).mono (Set.Icc_subset_Icc haL hRb))
        (fun s hs ↦ hderiv (X u_L) s ⟨lt_of_le_of_lt haL hs.1, lt_of_lt_of_le hs.2 hRb⟩)
        ((hint (X u_L)).mono_set (by
          rw [Set.uIcc_of_le hLR.le, Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc haL hRb))
      rw [← hftc]
      exact intervalIntegral_congr_Ioo hLR.le fun s hs ↦ by
        rw [(hconst j s ⟨hs.1.le, hs.2⟩).1]
    have hjump : g (X u_R) u_R - g (X u_L) u_R =
        ∑ k : Fin M, (countingJump (R k) u_R : ℝ) *
          shiftDiff (net.stoich k) (fun y ↦ g y u_R) (rtcPreJumpState net x₀ R u_R) := by
      have huR_Ioc : u_R ∈ Set.Ioc 0 T :=
        ⟨lt_of_le_of_lt (ha.trans haL) hLR, hRb.trans hb⟩
      rw [← hpre j]
      by_cases hex : ∃ k₀ : Fin M, 0 < countingJump (R k₀) u_R
      · obtain ⟨k₀, hk₀⟩ := hex
        obtain ⟨hk₀_one, hother, _, _, hXeq⟩ := htraj.jump_target_eq huR_Ioc hk₀
        rw [Finset.sum_eq_single k₀]
        · rw [hk₀_one, Nat.cast_one, one_mul, shiftDiff_apply, hXeq]
        · intro k _ hkne
          rw [hother k hkne]
          simp
        · intro hnot
          exact (hnot (Finset.mem_univ k₀)).elim
      · push Not at hex
        have hno : ∀ k : Fin M, countingJump (R k) u_R = 0 :=
          fun k ↦ Nat.eq_zero_of_le_zero (hex k)
        rw [htraj.rtcPreJumpState_eq_of_no_jump huR_Ioc hno]
        simp_rw [hno]
        simp
    linarith
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine sum_intervalIntegral_pts hpts0 hpts_last fun j ↦ ?_
    have haL : a ≤ pts j.castSucc := hpts0 ▸ hpts_mono.monotone (Fin.zero_le _)
    have hRb : pts j.succ ≤ b := hpts_last ▸ hpts_mono.monotone (Fin.le_last _)
    have hle : pts j.castSucc ≤ pts j.succ := (hpts_mono j.castSucc_lt_succ).le
    exact (htraj.intervalIntegrable_comp_state ha hab hb (φ := g') hint).mono_set
      (by rw [Set.uIcc_of_le hle, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc haL hRb)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦
      (countingIntegral_eq_sum_pts (htraj.count_mono k) hpts0 hpts_last hpts_mono ?_
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ g y s) (rtcPreJumpState net x₀ R s))).symm
    exact fun s hs ↦ hcov ⟨hs.1, k, hs.2⟩

/-- Compensated counting form of the pathwise jump Itô formula along an orderly RTC trajectory. -/
theorem pathwise_jump_formula_compensated {N M : ℕ} {net : StochasticReactionNetwork N M}
    {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {x₀ : Fin N → ℕ}
    {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (g g' : (Fin N → ℕ) → ℝ → ℝ)
    (hcont : ∀ y, ContinuousOn (g y) (Set.Icc a b))
    (hderiv : ∀ y, ∀ s ∈ Set.Ioo a b, HasDerivAt (g y) (g' y s) s)
    (hint : ∀ y, IntervalIntegrable (g' y) volume a b)
    (hq_int : ∀ k y, IntegrableOn (q k y) (Set.Icc a b) volume) :
    g (X b) b - g (X a) a =
      (∫ s in a..b, (g' (X s) s +
        ∑ k : Fin M, q k (X s) s * shiftDiff (net.stoich k) (fun y ↦ g y s) (X s))) +
        ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ q k (X s) s)
          (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ g y s) (rtcPreJumpState net x₀ R s)) a b := by
  have hq_ii : ∀ k : Fin M,
      IntervalIntegrable (fun s ↦ q k (X s) s *
        shiftDiff (net.stoich k) (fun y ↦ g y s) (X s)) volume a b := fun k ↦ by
    refine htraj.intervalIntegrable_comp_state ha hab hb
      (φ := fun y s ↦ q k y s * shiftDiff (net.stoich k) (fun z ↦ g z s) y) fun y ↦ ?_
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hcont_sd : ContinuousOn (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ g z s) y)
        (Set.Icc a b) := by
      simp_rw [shiftDiff_apply]
      exact (hcont (displaceState y (net.stoich k))).sub (hcont y)
    exact (hq_int k y).mul_continuousOn hcont_sd isCompact_Icc
  have hg'_ii : IntervalIntegrable (fun s ↦ g' (X s) s) volume a b :=
    htraj.intervalIntegrable_comp_state ha hab hb (φ := g') hint
  have hsum_ii : IntervalIntegrable (fun s ↦ ∑ k : Fin M, q k (X s) s *
      shiftDiff (net.stoich k) (fun y ↦ g y s) (X s)) volume a b :=
    intervalIntegrable_finset_sum Finset.univ fun k _ ↦ hq_ii k
  rw [pathwise_jump_formula_raw htraj ha hab hb g g' hcont hderiv hint,
    intervalIntegral.integral_add hg'_ii hsum_ii,
    intervalIntegral_finset_sum Finset.univ fun k _ ↦ hq_ii k]
  simp only [compensatedIntegral_apply, Finset.sum_sub_distrib]
  have hcongr : ∀ k : Fin M,
      (∫ s in a..b, q k (X s) s *
        shiftDiff (net.stoich k) (fun y ↦ g y s) (rtcPreJumpState net x₀ R s)) =
      ∫ s in a..b, q k (X s) s * shiftDiff (net.stoich k) (fun y ↦ g y s) (X s) := fun k ↦ by
    apply intervalIntegral.integral_congr_ae
    have hae := (ae_restrict_iff' measurableSet_Ioc).mp (htraj.rtcPreJumpState_ae_eq ha hb)
    filter_upwards [hae] with s hs hsI
    rw [Set.uIoc_of_le hab] at hsI
    rw [hs hsI]
  simp_rw [hcongr]
  ring

/-- Time-homogeneous generator specialization of `pathwise_jump_formula_compensated`. -/
theorem pathwise_jump_formula_generator {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectory net x₀ X R) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (g g' : (Fin N → ℕ) → ℝ → ℝ)
    (hcont : ∀ y, ContinuousOn (g y) (Set.Icc a b))
    (hderiv : ∀ y, ∀ s ∈ Set.Ioo a b, HasDerivAt (g y) (g' y s) s)
    (hint : ∀ y, IntervalIntegrable (g' y) volume a b) :
    g (X b) b - g (X a) a =
      (∫ s in a..b, (g' (X s) s + net.generator (fun y ↦ g y s) (X s))) +
        ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
          (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ g y s) (rtcPreJumpState net x₀ R s)) a b := by
  have h := pathwise_jump_formula_compensated (htraj.toOn b) ha hab le_rfl g g'
    hcont hderiv hint (fun _ _ ↦ continuousOn_const.integrableOn_Icc)
  simpa only [StochasticReactionNetwork.generator_apply] using h

/-- Pathwise Radon–Nikodym / Girsanov likelihood ratio on `[a, t]` for tilted propensities `q`. -/
noncomputable def pathwiseLikelihoodRatio {N M : ℕ} (net : StochasticReactionNetwork N M)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (a t : ℝ) : ℝ :=
  Real.exp (
    (∑ k : Fin M, countingIntegral (R k)
      (fun s ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ R s) /
        q k (rtcPreJumpState net x₀ R s) s)) a t) -
    ∑ k : Fin M, ∫ s in a..t, (net.propensity k (X s) - q k (X s) s))

/-- Definitional expansion of `pathwiseLikelihoodRatio`. -/
theorem pathwiseLikelihoodRatio_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (a t : ℝ) :
    pathwiseLikelihoodRatio net q x₀ X R a t =
      Real.exp (
        (∑ k : Fin M, countingIntegral (R k)
          (fun s ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ R s) /
            q k (rtcPreJumpState net x₀ R s) s)) a t) -
        ∑ k : Fin M, ∫ s in a..t, (net.propensity k (X s) - q k (X s) s)) := by rfl

/-- Pointwise evaluation rule for `pathwiseLikelihoodRatio`. -/
@[simp]
theorem pathwiseLikelihoodRatio_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (a t : ℝ) :
    pathwiseLikelihoodRatio net q x₀ X R a t =
      Real.exp (
        (∑ k : Fin M, countingIntegral (R k)
          (fun s ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ R s) /
            q k (rtcPreJumpState net x₀ R s) s)) a t) -
        ∑ k : Fin M, ∫ s in a..t, (net.propensity k (X s) - q k (X s) s)) := by rfl

/-- At the initial endpoint `t = a`, `pathwiseLikelihoodRatio` equals `1`. -/
theorem pathwiseLikelihoodRatio_self {N M : ℕ} (net : StochasticReactionNetwork N M)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (a : ℝ) :
    pathwiseLikelihoodRatio net q x₀ X R a a = 1 := by
  simp [pathwiseLikelihoodRatio_apply]

/-- Strictly-prior (predictable left-limit) pathwise likelihood ratio on `(a, t)`. -/
noncomputable def pathwiseLikelihoodRatioLeft {N M : ℕ} (net : StochasticReactionNetwork N M)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (a t : ℝ) : ℝ :=
  Real.exp (
    (∑ k : Fin M, countingIntegralLeft (R k)
      (fun s ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ R s) /
        q k (rtcPreJumpState net x₀ R s) s)) a t) -
    ∑ k : Fin M, ∫ s in a..t, (net.propensity k (X s) - q k (X s) s))

/-- Definitional expansion of `pathwiseLikelihoodRatioLeft`. -/
theorem pathwiseLikelihoodRatioLeft_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (a t : ℝ) :
    pathwiseLikelihoodRatioLeft net q x₀ X R a t =
      Real.exp (
        (∑ k : Fin M, countingIntegralLeft (R k)
          (fun s ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ R s) /
            q k (rtcPreJumpState net x₀ R s) s)) a t) -
        ∑ k : Fin M, ∫ s in a..t, (net.propensity k (X s) - q k (X s) s)) := by rfl

/-- Pointwise evaluation rule for `pathwiseLikelihoodRatioLeft`. -/
@[simp]
theorem pathwiseLikelihoodRatioLeft_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (a t : ℝ) :
    pathwiseLikelihoodRatioLeft net q x₀ X R a t =
      Real.exp (
        (∑ k : Fin M, countingIntegralLeft (R k)
          (fun s ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ R s) /
            q k (rtcPreJumpState net x₀ R s) s)) a t) -
        ∑ k : Fin M, ∫ s in a..t, (net.propensity k (X s) - q k (X s) s)) := by rfl

private theorem ac_of_hasDerivAt_intervalIntegrable {f f' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v))
    (hderiv : ∀ s ∈ Set.Ioo u v, HasDerivAt f (f' s) s)
    (hint : IntervalIntegrable f' volume u v) :
    AbsolutelyContinuousOnInterval f u v := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f u) u v :=
    (LipschitzWith.const' (K := 0) (f u)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hi : AbsolutelyContinuousOnInterval (fun x ↦ ∫ r in u..x, f' r) u v :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (c := u) (by simp)
  refine (hc.add hi).congr ?_
  intro x hx
  rw [Set.uIcc_of_le huv] at hx
  simp only [Pi.add_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hcont.mono (Set.Icc_subset_Icc le_rfl hx.2))
    (fun s hs ↦ hderiv s ⟨hs.1, lt_of_lt_of_le hs.2 hx.2⟩)
    (hint.mono_set (by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le huv]
      exact Set.Icc_subset_Icc le_rfl hx.2))
  linarith

private theorem ac_exp_comp {E : ℝ → ℝ} {u v : ℝ} (hE : AbsolutelyContinuousOnInterval E u v) :
    AbsolutelyContinuousOnInterval (fun x ↦ Real.exp (E x)) u v := by
  obtain ⟨B, hB⟩ := (isCompact_uIcc.image_of_continuousOn hE.continuousOn).bddAbove
  have hmaps : Set.MapsTo E (Set.uIcc u v) (Set.Iic B) := fun x hx ↦ hB ⟨x, hx, rfl⟩
  let K : NNReal := ⟨Real.exp B, (Real.exp_pos B).le⟩
  have hlip : LipschitzOnWith K Real.exp (Set.Iic B) := by
    refine (convex_Iic B).lipschitzOnWith_of_nnNorm_deriv_le
      (fun z _ ↦ Real.differentiableAt_exp) fun z hz ↦ ?_
    rw [Real.deriv_exp, Real.nnNorm_of_nonneg (Real.exp_pos z).le]
    exact Subtype.mk_le_mk.mpr (Real.exp_le_exp.mpr hz)
  exact hlip.comp_absolutelyContinuousOnInterval hmaps hE

/-- Pathwise exponential likelihood-ratio jump formula (Girsanov representation for solutions of
the Kolmogorov backward equation along tilted RTC trajectories). -/
theorem pathwise_exponential_likelihood_jump_formula {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ}
    {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {x₀ : Fin N → ℕ}
    {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hq_nonneg : ∀ k y, ∀ s ∈ Set.Icc a b, 0 ≤ q k y s)
    (hq_int : ∀ k y, IntegrableOn (q k y) (Set.Icc a b) volume)
    (V V' : (Fin N → ℕ) → ℝ → ℝ)
    (hcont : ∀ y, ContinuousOn (V y) (Set.Icc a b))
    (hderiv : ∀ y, ∀ s ∈ Set.Ioo a b, HasDerivAt (V y) (V' y s) s)
    (hint : ∀ y, IntervalIntegrable (V' y) volume a b)
    (hkbe : ∀ y, ∀ s ∈ Set.Icc a b, V' y s + net.generator (fun z ↦ V z s) y = 0)
    (hq_pos : ∀ k y, ∀ s ∈ Set.Icc a b, 0 < net.propensity k y → 0 < q k y s)
    (hjump_pos : ∀ k, ∀ s ∈ Set.Ioc a b, 0 < countingJump (R k) s →
      0 < net.propensity k (rtcPreJumpState net x₀ R s)) :
    V (X b) b * pathwiseLikelihoodRatio net q x₀ X R a b - V (X a) a =
      ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ q k (X s) s)
        (fun s ↦ pathwiseLikelihoodRatioLeft net q x₀ X R a s *
          (if 0 < q k (rtcPreJumpState net x₀ R s) s then
            V (displaceState (rtcPreJumpState net x₀ R s) (net.stoich k)) s *
              (net.propensity k (rtcPreJumpState net x₀ R s) /
                q k (rtcPreJumpState net x₀ R s) s) -
              V (rtcPreJumpState net x₀ R s) s
           else 0)) a b := by
  classical
  obtain ⟨m, pts, hpts0, hpts_last, hpts_mono, hconst, hpre, hcov⟩ :=
    htraj.piecewise_constant_partition ha hab hb
  let Φ (k : Fin M) (s : ℝ) : ℝ :=
    Real.log (net.propensity k (rtcPreJumpState net x₀ R s) /
      q k (rtcPreJumpState net x₀ R s) s)
  let Ψ (k : Fin M) (s : ℝ) : ℝ :=
    pathwiseLikelihoodRatioLeft net q x₀ X R a s *
      (if 0 < q k (rtcPreJumpState net x₀ R s) s then
        V (displaceState (rtcPreJumpState net x₀ R s) (net.stoich k)) s *
          (net.propensity k (rtcPreJumpState net x₀ R s) /
            q k (rtcPreJumpState net x₀ R s) s) -
          V (rtcPreJumpState net x₀ R s) s
       else 0)
  have htel := sum_sub_pts pts (fun t ↦ V (X t) t * pathwiseLikelihoodRatio net q x₀ X R a t)
  rw [hpts0, hpts_last, pathwiseLikelihoodRatio_self, mul_one] at htel
  rw [← htel]
  have hd_ii_ab : ∀ k : Fin M,
      IntervalIntegrable (fun u ↦ net.propensity k (X u) - q k (X u) u) volume a b := fun k ↦ by
    refine htraj.intervalIntegrable_comp_state ha hab hb
      (φ := fun y u ↦ net.propensity k y - q k y u) fun y ↦ ?_
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact continuousOn_const.integrableOn_Icc.sub (hq_int k y)
  have hstep : ∀ j : Fin m,
      V (X (pts j.succ)) (pts j.succ) * pathwiseLikelihoodRatio net q x₀ X R a (pts j.succ) -
        V (X (pts j.castSucc)) (pts j.castSucc) *
          pathwiseLikelihoodRatio net q x₀ X R a (pts j.castSucc) =
      (∑ k : Fin M, (countingJump (R k) (pts j.succ) : ℝ) * Ψ k (pts j.succ)) -
        ∑ k : Fin M, ∫ s in (pts j.castSucc)..(pts j.succ), q k (X s) s * Ψ k s := by
    intro j
    let u_L := pts j.castSucc
    let u_R := pts j.succ
    let y := X u_L
    have haL : a ≤ u_L := hpts0 ▸ hpts_mono.monotone (Fin.zero_le _)
    have hRb : u_R ≤ b := hpts_last ▸ hpts_mono.monotone (Fin.le_last _)
    have hLR : u_L < u_R := hpts_mono j.castSucc_lt_succ
    have hno_j : ∀ (k : Fin M), ∀ s ∈ Set.Ioo u_L u_R, countingJump (R k) s = 0 := by
      intro k s hs
      by_contra hne
      obtain ⟨j', hj'⟩ := hcov ⟨⟨lt_of_le_of_lt haL hs.1, hs.2.le.trans hRb⟩,
        k, Nat.pos_of_ne_zero hne⟩
      dsimp only at hj'
      subst hj'
      have h1 : (j : ℕ) < (j' : ℕ) + 1 := Fin.lt_def.mp (hpts_mono.lt_iff_lt.mp hs.1)
      have h2 : (j' : ℕ) + 1 < (j : ℕ) + 1 := Fin.lt_def.mp (hpts_mono.lt_iff_lt.mp hs.2)
      omega
    let c₀ : ℝ := (∑ k : Fin M, countingIntegral (R k) (Φ k) a u_L) -
      ∑ k : Fin M, ∫ u in a..u_L, (net.propensity k (X u) - q k (X u) u)
    let D (u : ℝ) : ℝ := ∑ k : Fin M, (net.propensity k y - q k y u)
    let E (s : ℝ) : ℝ := c₀ - ∫ u in u_L..s, D u
    let Z (s : ℝ) : ℝ := Real.exp (E s)
    have hZ_uL : Z u_L = pathwiseLikelihoodRatio net q x₀ X R a u_L := by
      simp [Z, E, c₀, pathwiseLikelihoodRatio_apply, Φ]
    have hZ_Ioc : ∀ s ∈ Set.Ioc u_L u_R, Z s = pathwiseLikelihoodRatioLeft net q x₀ X R a s := by
      intro s hs
      have hc_eq : ∀ k : Fin M,
          countingIntegral (R k) (Φ k) a u_L = countingIntegralLeft (R k) (Φ k) a s := fun k ↦
        (countingIntegralLeft_eq_countingIntegral_of_no_jumps (htraj.count_mono k) (Φ k)
          hs.1 (fun r hr ↦ hno_j k r ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩)).symm
      have hi_eq : ∀ k : Fin M,
          (∫ u in a..u_L, (net.propensity k (X u) - q k (X u) u)) +
            (∫ u in u_L..s, (net.propensity k y - q k y u)) =
          ∫ u in a..s, (net.propensity k (X u) - q k (X u) u) := fun k ↦ by
        have hcongr_sub : (∫ u in u_L..s, (net.propensity k y - q k y u)) =
            ∫ u in u_L..s, (net.propensity k (X u) - q k (X u) u) :=
          intervalIntegral_congr_Ioo hs.1.le fun u hu ↦ by
            have hu' : u ∈ Set.Ico u_L u_R := ⟨hu.1.le, lt_of_lt_of_le hu.2 hs.2⟩
            rw [(hconst j u hu').1]
        rw [hcongr_sub]
        exact intervalIntegral.integral_add_adjacent_intervals
          ((hd_ii_ab k).mono_set (by
            rw [Set.uIcc_of_le haL, Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc le_rfl (hLR.le.trans hRb)))
          ((hd_ii_ab k).mono_set (by
            rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc haL (hs.2.trans hRb)))
      have hD_int : ∫ u in u_L..s, D u =
          ∑ k : Fin M, ∫ u in u_L..s, (net.propensity k y - q k y u) := by
        refine intervalIntegral_finset_sum Finset.univ fun k _ ↦ ?_
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le]
        exact continuousOn_const.integrableOn_Icc.sub
          ((hq_int k y).mono_set (Set.Icc_subset_Icc haL (hs.2.trans hRb)))
      dsimp only [Z, E, c₀]
      rw [pathwiseLikelihoodRatioLeft_apply, hD_int]
      congr 1
      change ((∑ k : Fin M, countingIntegral (R k) (Φ k) a u_L) -
        ∑ k : Fin M, ∫ u in a..u_L, (net.propensity k (X u) - q k (X u) u)) -
        ∑ k : Fin M, ∫ u in u_L..s, (net.propensity k y - q k y u) =
        (∑ k : Fin M, countingIntegralLeft (R k) (Φ k) a s) -
        ∑ k : Fin M, ∫ u in a..s, (net.propensity k (X u) - q k (X u) u)
      simp_rw [hc_eq, ← hi_eq, Finset.sum_add_distrib]
      ring
    have hD_ii : IntervalIntegrable D volume u_L u_R := by
      refine intervalIntegrable_finset_sum Finset.univ fun k _ ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLR.le]
      exact continuousOn_const.integrableOn_Icc.sub
        ((hq_int k y).mono_set (Set.Icc_subset_Icc haL hRb))
    have hV_ac : AbsolutelyContinuousOnInterval (V y) u_L u_R :=
      ac_of_hasDerivAt_intervalIntegrable hLR.le
        ((hcont y).mono (Set.Icc_subset_Icc haL hRb))
        (fun s hs ↦ hderiv y s ⟨lt_of_le_of_lt haL hs.1, lt_of_lt_of_le hs.2 hRb⟩)
        ((hint y).mono_set (by
          rw [Set.uIcc_of_le hLR.le, Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc haL hRb))
    have hE_ac : AbsolutelyContinuousOnInterval E u_L u_R :=
      ((LipschitzWith.const' (K := 0) c₀).lipschitzOnWith.absolutelyContinuousOnInterval).sub
        (hD_ii.absolutelyContinuousOnInterval_intervalIntegral (c := u_L) (by simp))
    have hZ_ac : AbsolutelyContinuousOnInterval Z u_L u_R := ac_exp_comp hE_ac
    have hdrift_prod := hV_ac.integral_deriv_mul_eq_sub hZ_ac
    have hae_ends : ∀ᵐ s ∂volume, s ≠ u_L ∧ s ≠ u_R := by
      refine Filter.eventually_and.mpr ⟨?_, ?_⟩
      · have hset : {s : ℝ | ¬ s ≠ u_L} = {u_L} := by ext s; simp
        rw [ae_iff, hset]
        exact measure_singleton u_L
      · have hset : {s : ℝ | ¬ s ≠ u_R} = {u_R} := by ext s; simp
        rw [ae_iff, hset]
        exact measure_singleton u_R
    have hdrift_eq : (∫ s in u_L..u_R, (deriv (V y) s * Z s + V y s * deriv Z s)) =
        - ∑ k : Fin M, ∫ s in u_L..u_R, q k (X s) s * Ψ k s := by
      have hterm_ii : ∀ k : Fin M,
          IntervalIntegrable (fun s ↦
            (net.propensity k y * V (displaceState y (net.stoich k)) s - q k y s * V y s) *
              Z s) volume u_L u_R := fun k ↦ by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLR.le]
        have h1 : IntegrableOn (fun s ↦ net.propensity k y *
            V (displaceState y (net.stoich k)) s) (Set.Icc u_L u_R) volume :=
          (continuousOn_const.mul ((hcont _).mono (Set.Icc_subset_Icc haL hRb))).integrableOn_Icc
        have h2 : IntegrableOn (fun s ↦ q k y s * V y s) (Set.Icc u_L u_R) volume :=
          ((hq_int k y).mono_set (Set.Icc_subset_Icc haL hRb)).mul_continuousOn
            ((hcont y).mono (Set.Icc_subset_Icc haL hRb)) isCompact_Icc
        exact (h1.sub h2).mul_continuousOn
          (by simpa [Set.uIcc_of_le hLR.le] using hZ_ac.continuousOn) isCompact_Icc
      have hterm_eq_Ioo : ∀ (k : Fin M), ∀ s ∈ Set.Ioo u_L u_R,
          (net.propensity k y * V (displaceState y (net.stoich k)) s - q k y s * V y s) * Z s =
            q k (X s) s * Ψ k s := by
        intro k s hs
        have hs_ab : s ∈ Set.Icc a b := ⟨haL.trans hs.1.le, hs.2.le.trans hRb⟩
        have hs_0T : s ∈ Set.Ioc 0 T := ⟨lt_of_le_of_lt (ha.trans haL) hs.1,
          (hs.2.le.trans hRb).trans hb⟩
        have hXs : X s = y := (hconst j s ⟨hs.1.le, hs.2⟩).1
        have hpre_s : rtcPreJumpState net x₀ R s = y :=
          (htraj.rtcPreJumpState_eq_of_no_jump hs_0T fun k' ↦ hno_j k' s hs).trans hXs
        have hZs : Z s = pathwiseLikelihoodRatioLeft net q x₀ X R a s := hZ_Ioc s ⟨hs.1, hs.2.le⟩
        simp only [Ψ, hXs, hpre_s, ← hZs]
        by_cases hqpos : 0 < q k y s
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hqpos).elim]
          have hqne : q k y s ≠ 0 := hqpos.ne'
          field_simp [hqne]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hqpos h).elim]
          have hq0 : q k y s = 0 := le_antisymm (not_lt.mp hqpos) (hq_nonneg k y s hs_ab)
          have hlam0 : net.propensity k y = 0 := by
            by_contra hne
            have hpos := lt_of_le_of_ne (net.propensity_nonneg k y) (Ne.symm hne)
            exact hqpos (hq_pos k y s hs_ab hpos)
          simp [hq0, hlam0]
      have hcongr_ae : (∫ s in u_L..u_R, (deriv (V y) s * Z s + V y s * deriv Z s)) =
          ∫ s in u_L..u_R,
            - ∑ k : Fin M, (net.propensity k y * V (displaceState y (net.stoich k)) s -
              q k y s * V y s) * Z s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hD_ii.ae_hasDerivAt_integral, hae_ends] with s hsD ⟨_, hsR⟩ hsI
        rw [Set.uIoc_of_le hLR.le] at hsI
        have hs_Ioo : s ∈ Set.Ioo u_L u_R := ⟨hsI.1, hsI.2.lt_of_ne hsR⟩
        have hs_uIcc : s ∈ Set.uIcc u_L u_R := by
          rw [Set.uIcc_of_le hLR.le]; exact ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
        have hs_ab_oo : s ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_lt haL hs_Ioo.1, lt_of_lt_of_le hs_Ioo.2 hRb⟩
        have hdV : deriv (V y) s = V' y s := (hderiv y s hs_ab_oo).deriv
        have hdE := (hsD hs_uIcc u_L Set.left_mem_uIcc).const_sub c₀
        have hdZ : deriv Z s = Real.exp (E s) * (- D s) := hdE.exp.deriv
        have hkbe_s := hkbe y s ⟨hs_ab_oo.1.le, hs_ab_oo.2.le⟩
        rw [StochasticReactionNetwork.generator_apply] at hkbe_s
        have hV'_eq : V' y s =
            - ∑ k : Fin M, net.propensity k y *
              (V (displaceState y (net.stoich k)) s - V y s) := by
          simp only [shiftDiff_apply] at hkbe_s
          linarith
        rw [hdV, hdZ, hV'_eq]
        have h1 : (- ∑ k : Fin M, net.propensity k y *
            (V (displaceState y (net.stoich k)) s - V y s)) * Z s =
            ∑ k : Fin M, -(net.propensity k y *
              (V (displaceState y (net.stoich k)) s - V y s) * Z s) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        have h2 : V y s * (Real.exp (E s) * - D s) =
            ∑ k : Fin M, -(V y s * Z s * (net.propensity k y - q k y s)) := by
          change V y s * (Z s * - ∑ k : Fin M, (net.propensity k y - q k y s)) = _
          rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hcongr_ae, intervalIntegral.integral_neg,
        intervalIntegral_finset_sum Finset.univ fun k _ ↦ hterm_ii k]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦
        intervalIntegral_congr_Ioo hLR.le (hterm_eq_Ioo k)
    have hjump_eq : V (X u_R) u_R * pathwiseLikelihoodRatio net q x₀ X R a u_R -
        V y u_R * Z u_R =
        ∑ k : Fin M, (countingJump (R k) u_R : ℝ) * Ψ k u_R := by
      have huR_ab : u_R ∈ Set.Ioc a b := ⟨lt_of_le_of_lt haL hLR, hRb⟩
      have huR_0T : u_R ∈ Set.Ioc 0 T := ⟨lt_of_le_of_lt ha huR_ab.1, huR_ab.2.trans hb⟩
      have hZ_uR : Z u_R = pathwiseLikelihoodRatioLeft net q x₀ X R a u_R :=
        hZ_Ioc u_R ⟨hLR, le_rfl⟩
      have hpre_uR : rtcPreJumpState net x₀ R u_R = y := hpre j
      by_cases hex : ∃ k₀ : Fin M, 0 < countingJump (R k₀) u_R
      · obtain ⟨k₀, hk₀⟩ := hex
        obtain ⟨hk₀_one, hother, hqpos_k₀, _, hX_uR⟩ := htraj.jump_target_eq huR_0T hk₀
        have hlam_pos : 0 < net.propensity k₀ (rtcPreJumpState net x₀ R u_R) :=
          hjump_pos k₀ u_R huR_ab hk₀
        have hratio_uR : pathwiseLikelihoodRatio net q x₀ X R a u_R =
            pathwiseLikelihoodRatioLeft net q x₀ X R a u_R *
              (net.propensity k₀ y / q k₀ y u_R) := by
          rw [pathwiseLikelihoodRatio_apply, pathwiseLikelihoodRatioLeft_apply]
          have hcsum : (∑ k : Fin M, countingIntegral (R k) (Φ k) a u_R) =
              (∑ k : Fin M, countingIntegralLeft (R k) (Φ k) a u_R) + Φ k₀ u_R := by
            simp_rw [countingIntegral_eq_left_add_jump (htraj.count_mono _) _ huR_ab.1,
              Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single k₀]
            · rw [hk₀_one]
              simp
            · intro k _ hkne
              rw [hother k hkne]
              simp
            · intro hnot
              exact (hnot (Finset.mem_univ k₀)).elim
          change Real.exp ((∑ k : Fin M, countingIntegral (R k) (Φ k) a u_R) - _) = _
          rw [hcsum, add_sub_right_comm, Real.exp_add]
          congr 1
          simp only [Φ, hpre_uR]
          rw [hpre_uR] at hlam_pos hqpos_k₀
          exact Real.exp_log (div_pos hlam_pos hqpos_k₀)
        rw [Finset.sum_eq_single k₀]
        · simp only [Ψ, hk₀_one, Nat.cast_one, one_mul, hZ_uR, hratio_uR, hX_uR, hpre_uR]
          rw [hpre_uR] at hqpos_k₀
          rw [ite_eq_left_iff.mpr fun h ↦ (h hqpos_k₀).elim]
          ring
        · intro k _ hkne
          rw [hother k hkne]
          simp
        · intro hnot
          exact (hnot (Finset.mem_univ k₀)).elim
      · push Not at hex
        have hno_uR : ∀ k : Fin M, countingJump (R k) u_R = 0 := fun k ↦
          Nat.eq_zero_of_le_zero (hex k)
        have hX_uR : X u_R = y :=
          (htraj.rtcPreJumpState_eq_of_no_jump huR_0T hno_uR).symm.trans hpre_uR
        have hratio_uR : pathwiseLikelihoodRatio net q x₀ X R a u_R =
            pathwiseLikelihoodRatioLeft net q x₀ X R a u_R := by
          simp only [pathwiseLikelihoodRatio_apply, pathwiseLikelihoodRatioLeft_apply]
          congr 2
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [countingIntegral_eq_left_add_jump (htraj.count_mono k) _ huR_ab.1, hno_uR k]
          simp
        rw [hX_uR, hZ_uR, hratio_uR, sub_self]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hno_uR k]
        simp
    rw [hZ_uL] at hdrift_prod
    linarith [hdrift_prod, hdrift_eq, hjump_eq]
  simp_rw [hstep, Finset.sum_sub_distrib]
  simp only [compensatedIntegral_apply, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ (countingIntegral_eq_sum_pts (htraj.count_mono k)
      hpts0 hpts_last hpts_mono ?_ (Ψ k)).symm
    exact fun s hs ↦ hcov ⟨hs.1, k, hs.2⟩
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ sum_intervalIntegral_pts hpts0 hpts_last fun j ↦ ?_
    let u_L := pts j.castSucc
    let u_R := pts j.succ
    let y := X u_L
    have haL : a ≤ u_L := hpts0 ▸ hpts_mono.monotone (Fin.zero_le _)
    have hRb : u_R ≤ b := hpts_last ▸ hpts_mono.monotone (Fin.le_last _)
    have hLR : u_L < u_R := hpts_mono j.castSucc_lt_succ
    have hno_j : ∀ (k' : Fin M), ∀ s ∈ Set.Ioo u_L u_R, countingJump (R k') s = 0 := by
      intro k' s hs
      by_contra hne
      obtain ⟨j', hj'⟩ := hcov ⟨⟨lt_of_le_of_lt haL hs.1, hs.2.le.trans hRb⟩,
        k', Nat.pos_of_ne_zero hne⟩
      dsimp only at hj'
      subst hj'
      have h1 : (j : ℕ) < (j' : ℕ) + 1 := Fin.lt_def.mp (hpts_mono.lt_iff_lt.mp hs.1)
      have h2 : (j' : ℕ) + 1 < (j : ℕ) + 1 := Fin.lt_def.mp (hpts_mono.lt_iff_lt.mp hs.2)
      omega
    let c₀ : ℝ := (∑ k' : Fin M, countingIntegral (R k') (Φ k') a u_L) -
      ∑ k' : Fin M, ∫ u in a..u_L, (net.propensity k' (X u) - q k' (X u) u)
    let D (u : ℝ) : ℝ := ∑ k' : Fin M, (net.propensity k' y - q k' y u)
    let E (s : ℝ) : ℝ := c₀ - ∫ u in u_L..s, D u
    let Z (s : ℝ) : ℝ := Real.exp (E s)
    have hD_ii : IntervalIntegrable D volume u_L u_R := by
      refine intervalIntegrable_finset_sum Finset.univ fun k' _ ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLR.le]
      exact continuousOn_const.integrableOn_Icc.sub
        ((hq_int k' y).mono_set (Set.Icc_subset_Icc haL hRb))
    have hE_ac : AbsolutelyContinuousOnInterval E u_L u_R :=
      ((LipschitzWith.const' (K := 0) c₀).lipschitzOnWith.absolutelyContinuousOnInterval).sub
        (hD_ii.absolutelyContinuousOnInterval_intervalIntegral (c := u_L) (by simp))
    have hZ_ac : AbsolutelyContinuousOnInterval Z u_L u_R := ac_exp_comp hE_ac
    have hbase_ii : IntervalIntegrable (fun s ↦
        (net.propensity k y * V (displaceState y (net.stoich k)) s - q k y s * V y s) *
          Z s) volume u_L u_R := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLR.le]
      have h1 : IntegrableOn (fun s ↦ net.propensity k y *
          V (displaceState y (net.stoich k)) s) (Set.Icc u_L u_R) volume :=
        (continuousOn_const.mul ((hcont _).mono (Set.Icc_subset_Icc haL hRb))).integrableOn_Icc
      have h2 : IntegrableOn (fun s ↦ q k y s * V y s) (Set.Icc u_L u_R) volume :=
        ((hq_int k y).mono_set (Set.Icc_subset_Icc haL hRb)).mul_continuousOn
          ((hcont y).mono (Set.Icc_subset_Icc haL hRb)) isCompact_Icc
      exact (h1.sub h2).mul_continuousOn
        (by simpa [Set.uIcc_of_le hLR.le] using hZ_ac.continuousOn) isCompact_Icc
    refine intervalIntegrable_congr_Ioo hLR.le (fun s hs ↦ ?_) hbase_ii
    have hs_ab : s ∈ Set.Icc a b := ⟨haL.trans hs.1.le, hs.2.le.trans hRb⟩
    have hs_0T : s ∈ Set.Ioc 0 T := ⟨lt_of_le_of_lt (ha.trans haL) hs.1,
      (hs.2.le.trans hRb).trans hb⟩
    have hXs : X s = y := (hconst j s ⟨hs.1.le, hs.2⟩).1
    have hpre_s : rtcPreJumpState net x₀ R s = y :=
      (htraj.rtcPreJumpState_eq_of_no_jump hs_0T fun k' ↦ hno_j k' s hs).trans hXs
    have hZs : Z s = pathwiseLikelihoodRatioLeft net q x₀ X R a s := by
      have hc_eq : ∀ k' : Fin M,
          countingIntegral (R k') (Φ k') a u_L = countingIntegralLeft (R k') (Φ k') a s :=
        fun k' ↦ (countingIntegralLeft_eq_countingIntegral_of_no_jumps (htraj.count_mono k')
          (Φ k') hs.1 (fun r hr ↦ hno_j k' r ⟨hr.1, hr.2.trans hs.2⟩)).symm
      have hi_eq : ∀ k' : Fin M,
          (∫ u in a..u_L, (net.propensity k' (X u) - q k' (X u) u)) +
            (∫ u in u_L..s, (net.propensity k' y - q k' y u)) =
          ∫ u in a..s, (net.propensity k' (X u) - q k' (X u) u) := fun k' ↦ by
        have hcongr_sub : (∫ u in u_L..s, (net.propensity k' y - q k' y u)) =
            ∫ u in u_L..s, (net.propensity k' (X u) - q k' (X u) u) :=
          intervalIntegral_congr_Ioo hs.1.le fun u hu ↦ by
            rw [(hconst j u ⟨hu.1.le, hu.2.trans hs.2⟩).1]
        rw [hcongr_sub]
        exact intervalIntegral.integral_add_adjacent_intervals
          ((hd_ii_ab k').mono_set (by
            rw [Set.uIcc_of_le haL, Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc le_rfl (hLR.le.trans hRb)))
          ((hd_ii_ab k').mono_set (by
            rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc haL (hs.2.le.trans hRb)))
      have hD_int : ∫ u in u_L..s, D u =
          ∑ k' : Fin M, ∫ u in u_L..s, (net.propensity k' y - q k' y u) := by
        refine intervalIntegral_finset_sum Finset.univ fun k' _ ↦ ?_
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le]
        exact continuousOn_const.integrableOn_Icc.sub
          ((hq_int k' y).mono_set (Set.Icc_subset_Icc haL (hs.2.le.trans hRb)))
      dsimp only [Z, E, c₀]
      rw [pathwiseLikelihoodRatioLeft_apply, hD_int]
      congr 1
      change ((∑ k' : Fin M, countingIntegral (R k') (Φ k') a u_L) -
        ∑ k' : Fin M, ∫ u in a..u_L, (net.propensity k' (X u) - q k' (X u) u)) -
        ∑ k' : Fin M, ∫ u in u_L..s, (net.propensity k' y - q k' y u) =
        (∑ k' : Fin M, countingIntegralLeft (R k') (Φ k') a s) -
        ∑ k' : Fin M, ∫ u in a..s, (net.propensity k' (X u) - q k' (X u) u)
      simp_rw [hc_eq, ← hi_eq, Finset.sum_add_distrib]
      ring
    simp only [Ψ, hXs, hpre_s, ← hZs]
    by_cases hqpos : 0 < q k y s
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hqpos).elim]
      have hqne : q k y s ≠ 0 := hqpos.ne'
      field_simp [hqne]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hqpos h).elim]
      have hq0 : q k y s = 0 := le_antisymm (not_lt.mp hqpos) (hq_nonneg k y s hs_ab)
      have hlam0 : net.propensity k y = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (net.propensity_nonneg k y) (Ne.symm hne)
        exact hqpos (hq_pos k y s hs_ab hpos)
      simp [hq0, hlam0]

/-- Pathwise quadratic product rule for sums of compensated counting integrals (yielding the
stochastic jump integral isometry and covariance formulas upon taking expectation). -/
theorem pathwise_compensated_mul_eq {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ}
    {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {x₀ : Fin N → ℕ}
    {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hq_int : ∀ k y, IntegrableOn (q k y) (Set.Icc a b) volume)
    (H G : Fin M → (Fin N → ℕ) → ℝ → ℝ)
    (hH_cont : ∀ k y, ContinuousOn (H k y) (Set.Icc a b))
    (hG_cont : ∀ k y, ContinuousOn (G k y) (Set.Icc a b)) :
    let M_val (t : ℝ) : ℝ := ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ q k (X s) s)
      (fun s ↦ H k (rtcPreJumpState net x₀ R s) s) a t
    let N_val (t : ℝ) : ℝ := ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ q k (X s) s)
      (fun s ↦ G k (rtcPreJumpState net x₀ R s) s) a t
    let M_left (s : ℝ) : ℝ := ∑ k : Fin M, compensatedIntegralLeft (R k) (fun u ↦ q k (X u) u)
      (fun u ↦ H k (rtcPreJumpState net x₀ R u) u) a s
    let N_left (s : ℝ) : ℝ := ∑ k : Fin M, compensatedIntegralLeft (R k) (fun u ↦ q k (X u) u)
      (fun u ↦ G k (rtcPreJumpState net x₀ R u) u) a s
    M_val b * N_val b =
      (∫ s in a..b, ∑ k : Fin M, q k (X s) s * H k (X s) s * G k (X s) s) +
        ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ q k (X s) s)
          (fun s ↦ M_left s * G k (rtcPreJumpState net x₀ R s) s +
            N_left s * H k (rtcPreJumpState net x₀ R s) s +
            H k (rtcPreJumpState net x₀ R s) s * G k (rtcPreJumpState net x₀ R s) s) a b := by
  classical
  intro M_val N_val M_left N_left
  obtain ⟨m, pts, hpts0, hpts_last, hpts_mono, hconst, hpre, hcov⟩ :=
    htraj.piecewise_constant_partition ha hab hb
  have hMa : M_val a = 0 := by
    simp [M_val, compensatedIntegral_apply]
  have htel := sum_sub_pts pts (fun t ↦ M_val t * N_val t)
  rw [hpts0, hpts_last, hMa, zero_mul, sub_zero] at htel
  rw [← htel]
  let Φ (k : Fin M) (s : ℝ) : ℝ :=
    M_left s * G k (rtcPreJumpState net x₀ R s) s +
      N_left s * H k (rtcPreJumpState net x₀ R s) s +
      H k (rtcPreJumpState net x₀ R s) s * G k (rtcPreJumpState net x₀ R s) s
  have hqH_ii : ∀ k : Fin M,
      IntervalIntegrable (fun u ↦ q k (X u) u * H k (rtcPreJumpState net x₀ R u) u)
        volume a b := by
    intro k
    have hbase : IntervalIntegrable (fun u ↦ q k (X u) u * H k (X u) u) volume a b := by
      refine htraj.intervalIntegrable_comp_state ha hab hb
        (φ := fun y u ↦ q k y u * H k y u) fun y ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact (hq_int k y).mul_continuousOn (hH_cont k y) isCompact_Icc
    refine hbase.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hae := (ae_restrict_iff' measurableSet_Ioc).mp (htraj.rtcPreJumpState_ae_eq ha hb)
    filter_upwards [hae] with u hu huI
    rw [Set.uIoc_of_le hab] at huI
    rw [hu huI]
  have hqG_ii : ∀ k : Fin M,
      IntervalIntegrable (fun u ↦ q k (X u) u * G k (rtcPreJumpState net x₀ R u) u)
        volume a b := by
    intro k
    have hbase : IntervalIntegrable (fun u ↦ q k (X u) u * G k (X u) u) volume a b := by
      refine htraj.intervalIntegrable_comp_state ha hab hb
        (φ := fun y u ↦ q k y u * G k y u) fun y ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact (hq_int k y).mul_continuousOn (hG_cont k y) isCompact_Icc
    refine hbase.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hae := (ae_restrict_iff' measurableSet_Ioc).mp (htraj.rtcPreJumpState_ae_eq ha hb)
    filter_upwards [hae] with u hu huI
    rw [Set.uIoc_of_le hab] at huI
    rw [hu huI]
  have hqHG_ii : IntervalIntegrable (fun s ↦
      ∑ k : Fin M, q k (X s) s * H k (X s) s * G k (X s) s) volume a b := by
    refine intervalIntegrable_finset_sum Finset.univ fun k _ ↦ ?_
    refine htraj.intervalIntegrable_comp_state ha hab hb
      (φ := fun y s ↦ q k y s * H k y s * G k y s) fun y ↦ ?_
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((hq_int k y).mul_continuousOn (hH_cont k y) isCompact_Icc).mul_continuousOn
      (hG_cont k y) isCompact_Icc
  have hstep : ∀ j : Fin m,
      (M_val (pts j.succ) * N_val (pts j.succ) -
        M_val (pts j.castSucc) * N_val (pts j.castSucc) =
        (∫ s in (pts j.castSucc)..(pts j.succ),
          ∑ k : Fin M, q k (X s) s * H k (X s) s * G k (X s) s) +
          (∑ k : Fin M, (countingJump (R k) (pts j.succ) : ℝ) * Φ k (pts j.succ)) -
          ∑ k : Fin M, ∫ s in (pts j.castSucc)..(pts j.succ), q k (X s) s * Φ k s) ∧
      (∀ k : Fin M, IntervalIntegrable (fun s ↦ q k (X s) s * Φ k s) volume
        (pts j.castSucc) (pts j.succ)) := by
    intro j
    let u_L := pts j.castSucc
    let u_R := pts j.succ
    let y := X u_L
    have haL : a ≤ u_L := hpts0 ▸ hpts_mono.monotone (Fin.zero_le _)
    have hRb : u_R ≤ b := hpts_last ▸ hpts_mono.monotone (Fin.le_last _)
    have hLR : u_L < u_R := hpts_mono j.castSucc_lt_succ
    have hno_j : ∀ (k : Fin M), ∀ s ∈ Set.Ioo u_L u_R, countingJump (R k) s = 0 := by
      intro k s hs
      by_contra hne
      obtain ⟨j', hj'⟩ := hcov ⟨⟨lt_of_le_of_lt haL hs.1, hs.2.le.trans hRb⟩,
        k, Nat.pos_of_ne_zero hne⟩
      dsimp only at hj'
      subst hj'
      have h1 : (j : ℕ) < (j' : ℕ) + 1 := Fin.lt_def.mp (hpts_mono.lt_iff_lt.mp hs.1)
      have h2 : (j' : ℕ) + 1 < (j : ℕ) + 1 := Fin.lt_def.mp (hpts_mono.lt_iff_lt.mp hs.2)
      omega
    let dM (u : ℝ) : ℝ := ∑ k : Fin M, q k y u * H k y u
    let dN (u : ℝ) : ℝ := ∑ k : Fin M, q k y u * G k y u
    let m_j (s : ℝ) : ℝ := M_val u_L - ∫ u in u_L..s, dM u
    let n_j (s : ℝ) : ℝ := N_val u_L - ∫ u in u_L..s, dN u
    have hdM_ii : IntervalIntegrable dM volume u_L u_R := by
      refine intervalIntegrable_finset_sum Finset.univ fun k _ ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLR.le]
      exact ((hq_int k y).mono_set (Set.Icc_subset_Icc haL hRb)).mul_continuousOn
        ((hH_cont k y).mono (Set.Icc_subset_Icc haL hRb)) isCompact_Icc
    have hdN_ii : IntervalIntegrable dN volume u_L u_R := by
      refine intervalIntegrable_finset_sum Finset.univ fun k _ ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLR.le]
      exact ((hq_int k y).mono_set (Set.Icc_subset_Icc haL hRb)).mul_continuousOn
        ((hG_cont k y).mono (Set.Icc_subset_Icc haL hRb)) isCompact_Icc
    have hm_ac : AbsolutelyContinuousOnInterval m_j u_L u_R :=
      ((LipschitzWith.const' (K := 0) (M_val u_L)).lipschitzOnWith.absolutelyContinuousOnInterval
        ).sub (hdM_ii.absolutelyContinuousOnInterval_intervalIntegral (c := u_L) (by simp))
    have hn_ac : AbsolutelyContinuousOnInterval n_j u_L u_R :=
      ((LipschitzWith.const' (K := 0) (N_val u_L)).lipschitzOnWith.absolutelyContinuousOnInterval
        ).sub (hdN_ii.absolutelyContinuousOnInterval_intervalIntegral (c := u_L) (by simp))
    have hm_Ioc : ∀ s ∈ Set.Ioc u_L u_R, m_j s = M_left s := by
      intro s hs
      have hc : ∀ k : Fin M,
          countingIntegralLeft (R k) (fun u ↦ H k (rtcPreJumpState net x₀ R u) u) a s =
            countingIntegral (R k) (fun u ↦ H k (rtcPreJumpState net x₀ R u) u) a u_L := fun k ↦
        countingIntegralLeft_eq_countingIntegral_of_no_jumps (htraj.count_mono k)
          (fun u ↦ H k (rtcPreJumpState net x₀ R u) u) hs.1 fun r hr ↦
            hno_j k r ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩
      have hi : ∀ k : Fin M,
          (∫ u in a..u_L, q k (X u) u * H k (rtcPreJumpState net x₀ R u) u) +
            (∫ u in u_L..s, q k y u * H k y u) =
          ∫ u in a..s, q k (X u) u * H k (rtcPreJumpState net x₀ R u) u := fun k ↦ by
        have hsub_eq : (∫ u in u_L..s, q k y u * H k y u) =
            ∫ u in u_L..s, q k (X u) u * H k (rtcPreJumpState net x₀ R u) u :=
          intervalIntegral_congr_Ioo hs.1.le fun u hu ↦ by
            have hu_0T : u ∈ Set.Ioc 0 T := ⟨lt_of_le_of_lt (ha.trans haL) hu.1,
              ((hu.2.le.trans hs.2).trans hRb).trans hb⟩
            have hXu : X u = y := (hconst j u ⟨hu.1.le, lt_of_lt_of_le hu.2 hs.2⟩).1
            have hpre_u : rtcPreJumpState net x₀ R u = y :=
              (htraj.rtcPreJumpState_eq_of_no_jump hu_0T fun k' ↦
                hno_j k' u ⟨hu.1, lt_of_lt_of_le hu.2 hs.2⟩).trans hXu
            rw [hXu, hpre_u]
        rw [hsub_eq]
        exact intervalIntegral.integral_add_adjacent_intervals
          ((hqH_ii k).mono_set (by
            rw [Set.uIcc_of_le haL, Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc le_rfl (hLR.le.trans hRb)))
          ((hqH_ii k).mono_set (by
            rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc haL (hs.2.trans hRb)))
      have hdM_int : ∫ u in u_L..s, dM u =
          ∑ k : Fin M, ∫ u in u_L..s, q k y u * H k y u := by
        refine intervalIntegral_finset_sum Finset.univ fun k _ ↦ ?_
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le]
        exact ((hq_int k y).mono_set (Set.Icc_subset_Icc haL (hs.2.trans hRb))).mul_continuousOn
          ((hH_cont k y).mono (Set.Icc_subset_Icc haL (hs.2.trans hRb))) isCompact_Icc
      simp only [m_j, M_val, M_left, hdM_int, compensatedIntegral_apply,
        compensatedIntegralLeft_apply]
      simp_rw [hc, ← hi, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have hn_Ioc : ∀ s ∈ Set.Ioc u_L u_R, n_j s = N_left s := by
      intro s hs
      have hc : ∀ k : Fin M,
          countingIntegralLeft (R k) (fun u ↦ G k (rtcPreJumpState net x₀ R u) u) a s =
            countingIntegral (R k) (fun u ↦ G k (rtcPreJumpState net x₀ R u) u) a u_L := fun k ↦
        countingIntegralLeft_eq_countingIntegral_of_no_jumps (htraj.count_mono k)
          (fun u ↦ G k (rtcPreJumpState net x₀ R u) u) hs.1 fun r hr ↦
            hno_j k r ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩
      have hi : ∀ k : Fin M,
          (∫ u in a..u_L, q k (X u) u * G k (rtcPreJumpState net x₀ R u) u) +
            (∫ u in u_L..s, q k y u * G k y u) =
          ∫ u in a..s, q k (X u) u * G k (rtcPreJumpState net x₀ R u) u := fun k ↦ by
        have hsub_eq : (∫ u in u_L..s, q k y u * G k y u) =
            ∫ u in u_L..s, q k (X u) u * G k (rtcPreJumpState net x₀ R u) u :=
          intervalIntegral_congr_Ioo hs.1.le fun u hu ↦ by
            have hu_0T : u ∈ Set.Ioc 0 T := ⟨lt_of_le_of_lt (ha.trans haL) hu.1,
              ((hu.2.le.trans hs.2).trans hRb).trans hb⟩
            have hXu : X u = y := (hconst j u ⟨hu.1.le, lt_of_lt_of_le hu.2 hs.2⟩).1
            have hpre_u : rtcPreJumpState net x₀ R u = y :=
              (htraj.rtcPreJumpState_eq_of_no_jump hu_0T fun k' ↦
                hno_j k' u ⟨hu.1, lt_of_lt_of_le hu.2 hs.2⟩).trans hXu
            rw [hXu, hpre_u]
        rw [hsub_eq]
        exact intervalIntegral.integral_add_adjacent_intervals
          ((hqG_ii k).mono_set (by
            rw [Set.uIcc_of_le haL, Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc le_rfl (hLR.le.trans hRb)))
          ((hqG_ii k).mono_set (by
            rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc haL (hs.2.trans hRb)))
      have hdN_int : ∫ u in u_L..s, dN u =
          ∑ k : Fin M, ∫ u in u_L..s, q k y u * G k y u := by
        refine intervalIntegral_finset_sum Finset.univ fun k _ ↦ ?_
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le]
        exact ((hq_int k y).mono_set (Set.Icc_subset_Icc haL (hs.2.trans hRb))).mul_continuousOn
          ((hG_cont k y).mono (Set.Icc_subset_Icc haL (hs.2.trans hRb))) isCompact_Icc
      simp only [n_j, N_val, N_left, hdN_int, compensatedIntegral_apply,
        compensatedIntegralLeft_apply]
      simp_rw [hc, ← hi, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have hΦ_model_ii : ∀ k : Fin M,
        IntervalIntegrable (fun s ↦ q k y s *
          (m_j s * G k y s + n_j s * H k y s + H k y s * G k y s)) volume u_L u_R := fun k ↦ by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLR.le]
      have hm_c : ContinuousOn m_j (Set.Icc u_L u_R) := by
        simpa [Set.uIcc_of_le hLR.le] using hm_ac.continuousOn
      have hn_c : ContinuousOn n_j (Set.Icc u_L u_R) := by
        simpa [Set.uIcc_of_le hLR.le] using hn_ac.continuousOn
      have hH_c := (hH_cont k y).mono (Set.Icc_subset_Icc haL hRb)
      have hG_c := (hG_cont k y).mono (Set.Icc_subset_Icc haL hRb)
      exact ((hq_int k y).mono_set (Set.Icc_subset_Icc haL hRb)).mul_continuousOn
        (((hm_c.mul hG_c).add (hn_c.mul hH_c)).add (hH_c.mul hG_c)) isCompact_Icc
    have hΦ_ii : ∀ k : Fin M,
        IntervalIntegrable (fun s ↦ q k (X s) s * Φ k s) volume u_L u_R := fun k ↦ by
      refine intervalIntegrable_congr_Ioo hLR.le (fun s hs ↦ ?_) (hΦ_model_ii k)
      have hs_0T : s ∈ Set.Ioc 0 T := ⟨lt_of_le_of_lt (ha.trans haL) hs.1,
        (hs.2.le.trans hRb).trans hb⟩
      have hXs : X s = y := (hconst j s ⟨hs.1.le, hs.2⟩).1
      have hpre_s : rtcPreJumpState net x₀ R s = y :=
        (htraj.rtcPreJumpState_eq_of_no_jump hs_0T fun k' ↦ hno_j k' s hs).trans hXs
      simp only [Φ, hXs, hpre_s, hm_Ioc s ⟨hs.1, hs.2.le⟩, hn_Ioc s ⟨hs.1, hs.2.le⟩]
    refine ⟨?_, hΦ_ii⟩
    have hdrift_prod := hm_ac.integral_deriv_mul_eq_sub hn_ac
    have hm_uL : m_j u_L = M_val u_L := by simp [m_j]
    have hn_uL : n_j u_L = N_val u_L := by simp [n_j]
    have hae_R : ∀ᵐ s ∂volume, s ≠ u_R := by
      have hset : {s : ℝ | ¬ s ≠ u_R} = {u_R} := by ext s; simp
      rw [ae_iff, hset]
      exact measure_singleton u_R
    have hdrift_eq : (∫ s in u_L..u_R, (deriv m_j s * n_j s + m_j s * deriv n_j s)) =
        (∫ s in u_L..u_R, ∑ k : Fin M, q k (X s) s * H k (X s) s * G k (X s) s) -
          ∑ k : Fin M, ∫ s in u_L..u_R, q k (X s) s * Φ k s := by
      have hsum_Φ : ∑ k : Fin M, ∫ s in u_L..u_R, q k (X s) s * Φ k s =
          ∫ s in u_L..u_R, ∑ k : Fin M, q k (X s) s * Φ k s :=
        (intervalIntegral_finset_sum Finset.univ fun k _ ↦ hΦ_ii k).symm
      rw [hsum_Φ, ← intervalIntegral.integral_sub
        (hqHG_ii.mono_set (by
          rw [Set.uIcc_of_le hLR.le, Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc haL hRb))
        (intervalIntegrable_finset_sum Finset.univ fun k _ ↦ hΦ_ii k)]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hdM_ii.ae_hasDerivAt_integral, hdN_ii.ae_hasDerivAt_integral, hae_R]
        with s hsdM hsdN hsR hsI
      rw [Set.uIoc_of_le hLR.le] at hsI
      have hs_Ioo : s ∈ Set.Ioo u_L u_R := ⟨hsI.1, hsI.2.lt_of_ne hsR⟩
      have hs_uIcc : s ∈ Set.uIcc u_L u_R := by
        rw [Set.uIcc_of_le hLR.le]; exact ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
      have hs_0T : s ∈ Set.Ioc 0 T := ⟨lt_of_le_of_lt (ha.trans haL) hs_Ioo.1,
        (hs_Ioo.2.le.trans hRb).trans hb⟩
      have hXs : X s = y := (hconst j s ⟨hs_Ioo.1.le, hs_Ioo.2⟩).1
      have hpre_s : rtcPreJumpState net x₀ R s = y :=
        (htraj.rtcPreJumpState_eq_of_no_jump hs_0T fun k' ↦ hno_j k' s hs_Ioo).trans hXs
      have hdm : deriv m_j s = - dM s :=
        ((hsdM hs_uIcc u_L Set.left_mem_uIcc).const_sub (M_val u_L)).deriv
      have hdn : deriv n_j s = - dN s :=
        ((hsdN hs_uIcc u_L Set.left_mem_uIcc).const_sub (N_val u_L)).deriv
      rw [hdm, hdn, hm_Ioc s ⟨hs_Ioo.1, hs_Ioo.2.le⟩, hn_Ioc s ⟨hs_Ioo.1, hs_Ioo.2.le⟩]
      have h1 : - dM s * N_left s =
          ∑ k : Fin M, -(q k y s * H k y s * N_left s) := by
        dsimp only [dM]
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      have h2 : M_left s * - dN s =
          ∑ k : Fin M, -(M_left s * q k y s * G k y s) := by
        dsimp only [dN]
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      simp only [Φ, hXs, hpre_s, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hjump_eq : M_val u_R * N_val u_R - m_j u_R * n_j u_R =
        ∑ k : Fin M, (countingJump (R k) u_R : ℝ) * Φ k u_R := by
      have huR_ab : u_R ∈ Set.Ioc a b := ⟨lt_of_le_of_lt haL hLR, hRb⟩
      have huR_0T : u_R ∈ Set.Ioc 0 T := ⟨lt_of_le_of_lt ha huR_ab.1, huR_ab.2.trans hb⟩
      have hm_uR : m_j u_R = M_left u_R := hm_Ioc u_R ⟨hLR, le_rfl⟩
      have hn_uR : n_j u_R = N_left u_R := hn_Ioc u_R ⟨hLR, le_rfl⟩
      have hM_uR : M_val u_R = M_left u_R +
          ∑ k : Fin M, (countingJump (R k) u_R : ℝ) * H k (rtcPreJumpState net x₀ R u_R) u_R := by
        simp only [M_val, M_left,
          compensatedIntegral_eq_left_add_jump (htraj.count_mono _) _ _ huR_ab.1,
          Finset.sum_add_distrib]
      have hN_uR : N_val u_R = N_left u_R +
          ∑ k : Fin M, (countingJump (R k) u_R : ℝ) * G k (rtcPreJumpState net x₀ R u_R) u_R := by
        simp only [N_val, N_left,
          compensatedIntegral_eq_left_add_jump (htraj.count_mono _) _ _ huR_ab.1,
          Finset.sum_add_distrib]
      rw [hm_uR, hn_uR, hM_uR, hN_uR]
      by_cases hex : ∃ k₀ : Fin M, 0 < countingJump (R k₀) u_R
      · obtain ⟨k₀, hk₀⟩ := hex
        obtain ⟨hk₀_one, hother, _, _, _⟩ := htraj.jump_target_eq huR_0T hk₀
        have hsumH : (∑ k : Fin M, (countingJump (R k) u_R : ℝ) *
            H k (rtcPreJumpState net x₀ R u_R) u_R) =
            H k₀ (rtcPreJumpState net x₀ R u_R) u_R := by
          rw [Finset.sum_eq_single k₀]
          · rw [hk₀_one]
            simp
          · intro k _ hkne
            rw [hother k hkne]
            simp
          · intro hnot
            exact (hnot (Finset.mem_univ k₀)).elim
        have hsumG : (∑ k : Fin M, (countingJump (R k) u_R : ℝ) *
            G k (rtcPreJumpState net x₀ R u_R) u_R) =
            G k₀ (rtcPreJumpState net x₀ R u_R) u_R := by
          rw [Finset.sum_eq_single k₀]
          · rw [hk₀_one]
            simp
          · intro k _ hkne
            rw [hother k hkne]
            simp
          · intro hnot
            exact (hnot (Finset.mem_univ k₀)).elim
        have hsumΦ : (∑ k : Fin M, (countingJump (R k) u_R : ℝ) * Φ k u_R) = Φ k₀ u_R := by
          rw [Finset.sum_eq_single k₀]
          · rw [hk₀_one]
            simp
          · intro k _ hkne
            rw [hother k hkne]
            simp
          · intro hnot
            exact (hnot (Finset.mem_univ k₀)).elim
        rw [hsumH, hsumG, hsumΦ]
        simp only [Φ]
        ring
      · push Not at hex
        have hno_uR : ∀ k : Fin M, countingJump (R k) u_R = 0 := fun k ↦
          Nat.eq_zero_of_le_zero (hex k)
        simp_rw [hno_uR]
        simp
    rw [hm_uL, hn_uL] at hdrift_prod
    linarith [hdrift_prod, hdrift_eq, hjump_eq]
  have hstep_eq := fun j : Fin m ↦ (hstep j).1
  simp_rw [hstep_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [compensatedIntegral_apply, Finset.sum_sub_distrib]
  have hpart1 : (∑ j : Fin m, ∫ s in (pts j.castSucc)..(pts j.succ),
      ∑ k : Fin M, q k (X s) s * H k (X s) s * G k (X s) s) =
      ∫ s in a..b, ∑ k : Fin M, q k (X s) s * H k (X s) s * G k (X s) s :=
    sum_intervalIntegral_pts hpts0 hpts_last fun j ↦ by
      have haL : a ≤ pts j.castSucc := hpts0 ▸ hpts_mono.monotone (Fin.zero_le _)
      have hRb : pts j.succ ≤ b := hpts_last ▸ hpts_mono.monotone (Fin.le_last _)
      have hle : pts j.castSucc ≤ pts j.succ := (hpts_mono j.castSucc_lt_succ).le
      exact hqHG_ii.mono_set
        (by rw [Set.uIcc_of_le hle, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc haL hRb)
  have hpart2 : (∑ j : Fin m, ∑ k : Fin M,
      (countingJump (R k) (pts j.succ) : ℝ) * Φ k (pts j.succ)) =
      ∑ k : Fin M, countingIntegral (R k) (Φ k) a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ (countingIntegral_eq_sum_pts (htraj.count_mono k)
      hpts0 hpts_last hpts_mono ?_ (Φ k)).symm
    exact fun s hs ↦ hcov ⟨hs.1, k, hs.2⟩
  have hpart3 : (∑ j : Fin m, ∑ k : Fin M,
      ∫ s in (pts j.castSucc)..(pts j.succ), q k (X s) s * Φ k s) =
      ∑ k : Fin M, ∫ s in a..b, q k (X s) s * Φ k s := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ sum_intervalIntegral_pts hpts0 hpts_last fun j ↦
      (hstep j).2 k
  rw [hpart1, hpart2, hpart3]
  ring

end PathwiseIto

end Papers.arxiv_2512_06294
