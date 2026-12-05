module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.ForwardSubsetRecurrence

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subset Flooding Survival Equivalence Between Forward Gossip and Reversed Percolation

This module differentiates the uniformized forward subset survival power series term-by-term to
derive the same Volterra integral equation proved for `auxCutSurvProb` in
`ReversedCutVolterra.lean`, establishing by downward induction on `Fintype.card V - S.card` that
for every nonempty vertex subset $S \subseteq \mathcal{N}$ and horizon $t \ge 0$, the survival
probability that no vertex in $S$ has received any fresh packet in $(0, t]$ equals
$\mathbb{P}_{G'}(t < T(S, n_0))$:

1. `hasDerivAt_fwdCutExpSeries`, `hasDerivAt_fwdCutSeries`: term-by-term differentiation via
   `hasDerivAt_tsum_of_isPreconnected` and the 5-case recurrence `fwdCutDiscreteCoeff_succ`.
2. `fwdCutSeries_volterra`: Fundamental Theorem of Calculus Volterra identity matching
   `auxCutSurvProb_volterra`.
3. `fwdCutSurvProb_eq_auxCutSurvProb`: strong downward induction on `Fintype.card V - S.card`.

## Main declarations

* `Papers.arxiv_2501_13086.fwdCutSurvProb_eq_auxCutSurvProb`

## Source correspondence

* Section III (`\label{sec:general_proof}`, lines 166--183):
  `fwdCutSurvProb_eq_auxCutSurvProb`.

## Formalization notes

None in this subset flooding equivalence.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Nat Topology

section ForwardVolterraAndEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def fwdCutSeries (rate : ℝ) (S : Finset V) (t : ℝ) : ℝ :=
  ∑' m : ℕ, Real.exp (-(fwdTotalRate G rate * t)) *
    ((fwdTotalRate G rate * t) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate S m

private lemma fwdCutSeries_coe [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (t : ℝ≥0) :
    fwdCutSeries G rate S (t : ℝ) = fwdCutSurvProb G rate S t :=
  (fwdCutSurvProb_eq_tsum_poisson G hrate S t).symm

private lemma fwdCutSeries_zero [Nonempty V] {rate : ℝ} (hrate : 0 < rate) (S : Finset V) :
    fwdCutSeries G rate S 0 = 1 := by
  have h := fwdCutSeries_coe G hrate S 0
  rw [fwdCutSurvProb_def] at h
  simp_rw [orderedTimedEvents_def] at h
  rw [show orderedTimedEventsOn G 0 0 = fun _ ↦ [] from funext fun η ↦ by
      rw [← orderedChannelEventsOn_fwdEdge_eq, orderedChannelEventsOn_zero]] at h
  simp only [freshRun_nil, freshInit_apply, implies_true, Set.ofPred_true, Measure.real_def,
    measure_univ, ENNReal.toReal_one, NNReal.coe_zero] at h
  exact h

private lemma hasDerivAt_fwdCutExpSeries [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∑' m : ℕ, ((fwdTotalRate G rate * y) ^ m / (m ! : ℝ)) *
        fwdCutDiscreteCoeff G rate S m)
      (∑' m : ℕ, fwdTotalRate G rate * ((fwdTotalRate G rate * t) ^ m / (m ! : ℝ)) *
        fwdCutDiscreteCoeff G rate S (m + 1)) t := by
  let R := fwdTotalRate G rate
  have hR_pos : 0 < R := fwdTotalRate_pos G hrate
  let T : ℝ := |t| + 1
  have hT_pos : 0 < T := by positivity
  let s : Set ℝ := Set.Ioo (-T) T
  have hs_open : IsOpen s := isOpen_Ioo
  have hs_conn : IsPreconnected s := isPreconnected_Ioo
  have ht_mem : t ∈ s := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h0_mem : (0 : ℝ) ∈ s := ⟨by linarith, by linarith⟩
  let g : ℕ → ℝ → ℝ := fun m y ↦ ((R * y) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate S m
  let g' : ℕ → ℝ → ℝ := fun m y ↦ match m with
    | 0 => 0
    | k + 1 => R * ((R * y) ^ k / (k ! : ℝ)) * fwdCutDiscreteCoeff G rate S (k + 1)
  let u : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0
    | k + 1 => R * ((R * T) ^ k / (k ! : ℝ))
  have hu : Summable u := by
    have hs : Summable fun k : ℕ ↦ R * ((R * T) ^ k / (k ! : ℝ)) :=
      (Real.summable_pow_div_factorial (R * T)).mul_left R
    exact (summable_nat_add_iff 1).mp (by simpa [u] using hs)
  have hg : ∀ m y, y ∈ s → HasDerivAt (g m) (g' m y) y := by
    intro m y _
    cases m with
    | zero =>
      simp only [g, g', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact hasDerivAt_const y _
    | succ k =>
      have hp : HasDerivAt (fun z : ℝ ↦ (R * z) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (R * y) ^ k * R) y := by
        have hlin : HasDerivAt (fun z : ℝ ↦ R * z) R y := by
          simpa using (hasDerivAt_id y).const_mul R
        exact hlin.pow (k + 1)
      have hdiv := hp.div_const (((k + 1) ! : ℝ))
      have hmul := hdiv.mul_const (fwdCutDiscreteCoeff G rate S (k + 1))
      refine hmul.congr_deriv ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk_fac : (((k + 1) ! : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      dsimp only [g']
      rw [hk_fac]
      field_simp [hk1]
  have hg' : ∀ m y, y ∈ s → ‖g' m y‖ ≤ u m := by
    intro m y hy
    cases m with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Real.norm_eq_abs]
      have hy_abs : |y| ≤ T := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hpow : |R * y| ^ k ≤ (R * T) ^ k := by
        rw [abs_mul, abs_of_pos hR_pos]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hy_abs hR_pos.le) k
      have hc := fwdCutDiscreteCoeff_abs_le G hrate S (k + 1)
      rw [abs_mul, abs_mul, abs_of_pos hR_pos, abs_div, abs_pow,
        abs_of_nonneg (a := (k ! : ℝ)) (Nat.cast_nonneg _)]
      calc R * (|R * y| ^ k / (k ! : ℝ)) * |fwdCutDiscreteCoeff G rate S (k + 1)|
          ≤ R * ((R * T) ^ k / (k ! : ℝ)) * 1 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _))
                hR_pos.le)
              hc (abs_nonneg _) (by positivity)
        _ = R * ((R * T) ^ k / (k ! : ℝ)) := mul_one _
  have hg0 : Summable fun m ↦ g m 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    rcases m with _ | k
    · exact absurd (Finset.mem_singleton_self 0) hm
    · simp [g]
  have hd := hasDerivAt_tsum_of_isPreconnected hu hs_open hs_conn hg hg' h0_mem hg0 ht_mem
  have htsum_eq :
      (∑' m : ℕ, g' m t) =
        ∑' k : ℕ, R * ((R * t) ^ k / (k ! : ℝ)) * fwdCutDiscreteCoeff G rate S (k + 1) := by
    have hsumm : Summable fun k : ℕ ↦
        R * ((R * t) ^ k / (k ! : ℝ)) * fwdCutDiscreteCoeff G rate S (k + 1) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ ↦ R * ((R * T) ^ k / (k ! : ℝ)))
        ((Real.summable_pow_div_factorial (R * T)).mul_left R) fun k ↦ ?_
      have htmp := hg' (k + 1) t ht_mem
      dsimp only [g', u, Real.norm_eq_abs] at htmp ⊢
      exact htmp
    have hsumm' : Summable fun m : ℕ ↦ g' m t :=
      (summable_nat_add_iff 1).mp (by simpa [g'] using hsumm)
    rw [hsumm'.tsum_eq_zero_add]
    simp [g']
  simpa only [g, htsum_eq] using hd

private lemma hasDerivAt_fwdCutSeries [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (t : ℝ) :
    HasDerivAt (fwdCutSeries G rate S)
      (-cutTotalRate G rate S * fwdCutSeries G rate S t +
        ∑ e ∈ cutOutIntEdges G S, auxEdgeRate G rate e *
          (match e.val.2 with
           | none => 0
           | some v => fwdCutSeries G rate (insert v S) t)) t := by
  let R := fwdTotalRate G rate
  have hR_pos : 0 < R := fwdTotalRate_pos G hrate
  let g : Finset V → ℝ → ℝ := fun A y ↦
    ∑' m : ℕ, ((R * y) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate A m
  have hsumm_g : ∀ A y, Summable fun m : ℕ ↦
      ((R * y) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate A m := by
    intro A y
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (R * |y|) ^ m / (m ! : ℝ))
      (Real.summable_pow_div_factorial (R * |y|)) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos hR_pos,
      abs_of_nonneg (a := (m ! : ℝ)) (Nat.cast_nonneg _)]
    calc ((R * |y|) ^ m / (m ! : ℝ)) * |fwdCutDiscreteCoeff G rate A m|
        ≤ ((R * |y|) ^ m / (m ! : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (fwdCutDiscreteCoeff_abs_le G hrate A m) (by positivity)
      _ = (R * |y|) ^ m / (m ! : ℝ) := mul_one _
  have hcongr : ∀ A : Finset V,
      fwdCutSeries G rate A = fun y ↦ Real.exp (-(R * y)) * g A y := by
    intro A
    funext y
    dsimp only [fwdCutSeries, g]
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    ring
  rw [hcongr S]
  have hexp_d : HasDerivAt (fun y ↦ Real.exp (-(R * y))) (-R * Real.exp (-(R * t))) t := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -(R * y)) (-R) t := by
      simpa [neg_mul] using (hasDerivAt_id t).const_mul (-R)
    simpa [mul_comm] using hlin.exp
  have hg_d := hasDerivAt_fwdCutExpSeries G hrate S t
  have hprod := hexp_d.mul hg_d
  refine hprod.congr_deriv ?_
  have hsum_succ :
      (∑' m : ℕ, R * ((R * t) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate S (m + 1)) =
        (R - cutTotalRate G rate S) * g S t +
          ∑ e ∈ cutOutIntEdges G S, auxEdgeRate G rate e *
            (match e.val.2 with | none => 0 | some v => g (insert v S) t) := by
    have hterm_eq : ∀ m : ℕ,
        R * ((R * t) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate S (m + 1) =
          (R - cutTotalRate G rate S) *
            (((R * t) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate S m) +
            ∑ e ∈ cutOutIntEdges G S, auxEdgeRate G rate e *
              (match e.val.2 with
               | none => 0
               | some v =>
                 ((R * t) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate (insert v S) m) := by
      intro m
      have hrec := fwdCutDiscreteCoeff_succ G hrate S m
      have h1 : R * ((R * t) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate S (m + 1) =
          ((R * t) ^ m / (m ! : ℝ)) * (R * fwdCutDiscreteCoeff G rate S (m + 1)) := by ring
      rw [h1, hrec, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        cases e.val.2 with
        | none => simp
        | some v => dsimp only; ring
    simp_rw [hterm_eq]
    have hs1 : Summable fun m : ℕ ↦ (R - cutTotalRate G rate S) *
        (((R * t) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate S m) :=
      (hsumm_g S t).mul_left _
    have hs2_e : ∀ e ∈ cutOutIntEdges G S, Summable fun m : ℕ ↦
        auxEdgeRate G rate e * (match e.val.2 with
          | none => 0
          | some v => ((R * t) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate (insert v S) m) := by
      intro e _
      cases hval : e.val.2 with
      | none => simp [summable_zero]
      | some v => simp [(hsumm_g (insert v S) t).mul_left _]
    have hs2 : Summable fun m : ℕ ↦ ∑ e ∈ cutOutIntEdges G S,
        auxEdgeRate G rate e * (match e.val.2 with
          | none => 0
          | some v => ((R * t) ^ m / (m ! : ℝ)) * fwdCutDiscreteCoeff G rate (insert v S) m) :=
      summable_sum hs2_e
    rw [hs1.tsum_add hs2, tsum_mul_left, Summable.tsum_finsetSum hs2_e]
    congr 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    cases hval : e.val.2 with
    | none => simp
    | some v => simp [g, tsum_mul_left]
  rw [hsum_succ]
  simp_rw [hcongr]
  have hdistrib : Real.exp (-(R * t)) *
      ((R - cutTotalRate G rate S) * g S t +
        ∑ e ∈ cutOutIntEdges G S, auxEdgeRate G rate e *
          (match e.val.2 with | none => 0 | some v => g (insert v S) t)) =
      (R - cutTotalRate G rate S) * (Real.exp (-(R * t)) * g S t) +
        ∑ e ∈ cutOutIntEdges G S, auxEdgeRate G rate e *
          (match e.val.2 with
           | none => 0
           | some v => Real.exp (-(R * t)) * g (insert v S) t) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases e.val.2 with
      | none => simp
      | some v => ring
  rw [hdistrib]
  ring

private lemma fwdCutSeries_volterra [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (t : ℝ) :
    fwdCutSeries G rate S t =
      Real.exp (-(cutTotalRate G rate S * t)) +
        ∑ e ∈ cutOutIntEdges G S,
          auxEdgeRate G rate e *
            ∫ x in (0 : ℝ)..t,
              Real.exp (-(cutTotalRate G rate S * x)) *
                (match e.val.2 with
                 | none => 0
                 | some v => fwdCutSeries G rate (insert v S) (t - x)) := by
  let RS := cutTotalRate G rate S
  let phi : ℝ → ℝ := fun y ↦ Real.exp (RS * y) * fwdCutSeries G rate S y
  let rhsDeriv : ℝ → ℝ := fun y ↦ Real.exp (RS * y) *
    ∑ e ∈ cutOutIntEdges G S, auxEdgeRate G rate e *
      (match e.val.2 with
       | none => 0
       | some v => fwdCutSeries G rate (insert v S) y)
  have hderiv : ∀ y : ℝ, HasDerivAt phi (rhsDeriv y) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (RS * z)) (RS * Real.exp (RS * y)) y := by
      have hlin : HasDerivAt (fun z : ℝ ↦ RS * z) RS y := by
        simpa using (hasDerivAt_id y).const_mul RS
      simpa [mul_comm] using hlin.exp
    have h2 := hasDerivAt_fwdCutSeries G hrate S y
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [RS, rhsDeriv]
    ring
  have hcont_rhs : Continuous rhsDeriv := by
    have hcont_ser : ∀ A : Finset V, Continuous (fwdCutSeries G rate A) := fun A ↦
      continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_fwdCutSeries G hrate A y).continuousAt
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
    have hcont_elem : ∀ e ∈ cutOutIntEdges G S, Continuous fun y : ℝ ↦ auxEdgeRate G rate e *
        (match e.val.2 with | none => 0 | some v => fwdCutSeries G rate (insert v S) y) := by
      intro e _
      refine continuous_const.mul ?_
      cases e.val.2 with
      | none => exact continuous_const
      | some v => exact hcont_ser (insert v S)
    have hcont_sum : ∀ A : Finset (AuxEdge G),
        (∀ e ∈ A, Continuous fun y : ℝ ↦ auxEdgeRate G rate e *
          (match e.val.2 with | none => 0 | some v => fwdCutSeries G rate (insert v S) y)) →
        Continuous fun y : ℝ ↦ ∑ e ∈ A, auxEdgeRate G rate e *
          (match e.val.2 with | none => 0 | some v => fwdCutSeries G rate (insert v S) y) := by
      intro A hA
      induction A using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a A ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hA a (Finset.mem_insert_self a A)).add
          (ih fun e he ↦ hA e (Finset.mem_insert_of_mem he))
    exact hcont_sum _ hcont_elem
  have hint_deriv : IntervalIntegrable rhsDeriv volume 0 t := hcont_rhs.intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y) hint_deriv
  have hphi0 : phi 0 = 1 := by
    dsimp only [phi]
    rw [mul_zero, Real.exp_zero, one_mul, fwdCutSeries_zero G hrate S]
  rw [hphi0] at hftc
  have hmul : fwdCutSeries G rate S t =
      Real.exp (-(RS * t)) * (1 + ∫ y in (0 : ℝ)..t, rhsDeriv y) := by
    dsimp only [phi] at hftc
    have heq : Real.exp (RS * t) * fwdCutSeries G rate S t = 1 + ∫ y in (0 : ℝ)..t, rhsDeriv y := by
      linarith
    calc fwdCutSeries G rate S t
        = Real.exp (-(RS * t)) * (Real.exp (RS * t) * fwdCutSeries G rate S t) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-(RS * t)) * (1 + ∫ y in (0 : ℝ)..t, rhsDeriv y) := by rw [heq]
  have hint_split :
      Real.exp (-(RS * t)) * (∫ y in (0 : ℝ)..t, rhsDeriv y) =
        ∑ e ∈ cutOutIntEdges G S, auxEdgeRate G rate e *
          ∫ x in (0 : ℝ)..t, Real.exp (-(RS * x)) *
            (match e.val.2 with
             | none => 0
             | some v => fwdCutSeries G rate (insert v S) (t - x)) := by
    have hcont_e : ∀ e ∈ cutOutIntEdges G S,
        IntervalIntegrable (fun y : ℝ ↦ Real.exp (RS * y) * (auxEdgeRate G rate e *
          (match e.val.2 with
           | none => 0
           | some v => fwdCutSeries G rate (insert v S) y))) volume 0 t := by
      intro e _
      have hcont_ser : ∀ A : Finset V, Continuous (fwdCutSeries G rate A) := fun A ↦
        continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_fwdCutSeries G hrate A y).continuousAt
      refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul ?_)).intervalIntegrable 0 t
      cases e.val.2 with
      | none => exact continuous_const
      | some v => exact hcont_ser (insert v S)
    have hrhs_eq :
        (fun y : ℝ ↦ rhsDeriv y) = fun y ↦ ∑ e ∈ cutOutIntEdges G S,
          Real.exp (RS * y) * (auxEdgeRate G rate e *
            (match e.val.2 with
             | none => 0
             | some v => fwdCutSeries G rate (insert v S) y)) := by
      funext y; dsimp only [rhsDeriv]; rw [Finset.mul_sum]
    have hint_sum_gen : ∀ (B : Finset (AuxEdge G)) (F : AuxEdge G → ℝ → ℝ),
        (∀ e ∈ B, IntervalIntegrable (F e) volume 0 t) →
        (IntervalIntegrable (fun y ↦ ∑ e ∈ B, F e y) volume 0 t) ∧
          (∫ y in (0 : ℝ)..t, (∑ e ∈ B, F e y) = ∑ e ∈ B, ∫ y in (0 : ℝ)..t, F e y) := by
      intro B F hF
      induction B using Finset.induction_on with
      | empty => simp [IntervalIntegrable]
      | @insert a B ha ih =>
        have hF_a : IntervalIntegrable (F a) volume 0 t := hF a (Finset.mem_insert_self a B)
        have ih' := ih fun e he ↦ hF e (Finset.mem_insert_of_mem he)
        simp_rw [Finset.sum_insert ha]
        exact ⟨hF_a.add ih'.1, by rw [intervalIntegral.integral_add hF_a ih'.1, ih'.2]⟩
    rw [hrhs_eq, (hint_sum_gen _ _ hcont_e).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hconst :
        (fun y : ℝ ↦ Real.exp (RS * y) * (auxEdgeRate G rate e *
            (match e.val.2 with
             | none => 0
             | some v => fwdCutSeries G rate (insert v S) y))) =
          fun y ↦ auxEdgeRate G rate e * (Real.exp (RS * y) *
            (match e.val.2 with
             | none => 0
             | some v => fwdCutSeries G rate (insert v S) y)) := by
      funext y; ring
    rw [hconst, intervalIntegral.integral_const_mul,
      mul_left_comm (Real.exp (-(RS * t))) (auxEdgeRate G rate e)]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ Real.exp (-(RS * t)) * (Real.exp (RS * y) *
        (match e.val.2 with
         | none => 0
         | some v => fwdCutSeries G rate (insert v S) y))) t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hexp_eq : Real.exp (-(RS * t)) * (Real.exp (RS * (t - x)) *
        (match e.val.2 with
         | none => 0
         | some v => fwdCutSeries G rate (insert v S) (t - x))) =
        Real.exp (-(RS * x)) *
          (match e.val.2 with
           | none => 0
           | some v => fwdCutSeries G rate (insert v S) (t - x)) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    exact hexp_eq
  rw [hmul, mul_add, mul_one, hint_split]

/-- **Main Forward-Reversed Subset Flooding Equivalence**:
for every nonempty `S : Finset V`, `rate > 0`, and `t : ℝ≥0`, the probability under
`forwardPoissonMeasure G rate` that no vertex in `S` has received a fresh packet in `(0, t]`
equals `auxCutSurvProb G rate S hS t = P_{G'}(t < T(S, n_0))`. -/
theorem fwdCutSurvProb_eq_auxCutSurvProb {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (hS : S.Nonempty) (t : ℝ≥0) :
    fwdCutSurvProb G rate S t = auxCutSurvProb G rate S hS t := by
  have : Nonempty V := hS.nonempty
  have hstrong : ∀ k : ℕ, ∀ A : Finset V, (hA : A.Nonempty) →
      Fintype.card V - A.card ≤ k →
      ∀ s : ℝ≥0, fwdCutSeries G rate A (s : ℝ) = auxCutSurvProb G rate A hA (s : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro A hA hk s
      have hcard_eq : A.card = Fintype.card V := by
        have hle : A.card ≤ Fintype.card V := A.card_le_univ
        omega
      have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A hcard_eq
      have hint_empty : cutOutIntEdges G A = ∅ := by
        ext e
        rw [mem_cutOutIntEdges_iff]
        simp [hA_univ]
      rw [fwdCutSeries_volterra G hrate A s,
        auxCutSurvProb_volterra G hrate A hA s.coe_nonneg, hint_empty,
        Finset.sum_empty, Finset.sum_empty]
    | succ k ih =>
      intro A hA hk s
      rw [fwdCutSeries_volterra G hrate A s,
        auxCutSurvProb_volterra G hrate A hA s.coe_nonneg]
      congr 1
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [mem_cutOutIntEdges_iff] at he
      rcases he.2 with ⟨v, hv, hval⟩
      congr 1
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le s.coe_nonneg] at hx
      have hsub_nn : 0 ≤ (s : ℝ) - x := sub_nonneg.mpr hx.2
      let y : ℝ≥0 := ⟨(s : ℝ) - x, hsub_nn⟩
      have hy_coe : (y : ℝ) = (s : ℝ) - x := rfl
      have hcard_lt : A.card < (insert v A).card := by
        rw [Finset.card_insert_of_notMem hv]; exact lt_add_one _
      have hcard_le : (insert v A).card ≤ Fintype.card V := (insert v A).card_le_univ
      have hdiff_le : Fintype.card V - (insert v A).card ≤ k := by omega
      have hih := ih (insert v A) (Finset.insert_nonempty v A) hdiff_le y
      rw [hy_coe] at hih
      simp [hval, hih]
  rw [← fwdCutSeries_coe G hrate S t]
  exact hstrong (Fintype.card V - S.card) S hS le_rfl t

end ForwardVolterraAndEquivalence

end Papers.arxiv_2501_13086
