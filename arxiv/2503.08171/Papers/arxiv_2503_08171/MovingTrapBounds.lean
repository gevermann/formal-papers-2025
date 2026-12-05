module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2503_08171.CharEq
public import Papers.arxiv_2503_08171.Model

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Moving-Trap Survival Lower Bound and Logarithmic Floor Trap

This module establishes the Markov restart survival lower bound for the trapped Sisyphus walk
and constructs the canonical monotone unit-step logarithmic floor trap `logFloorTrap a b` in
`arXiv:2503.08171v1`, under standard Lean axioms.

## Main declarations

* `markov_restart_survival_lower_bound`: path-restart lower bound comparing `survivalProb q xT t`
  with `survivalProb q xT u` via the union-bound absorption tail over `u + 2 ≤ r ≤ t`.
* `logFloorThreshold`, `logFloorTrap`: canonical monotone unit-step integer trap trajectory
  matching `Int.toNat ⌊a * log t + b⌋` for `t ≥ logFloorThreshold a b`.
* `hodTrapProfile_div_logFloorTrap_sub_one_isBigO`: `O(1 / log t)` relative accuracy of the
  floored logarithmic trap profile.

## Source correspondence

* Section 5, Eq. (20) `\label{Eq20}` and Endnote `\bibitem{Noteflo}`: `logFloorTrap`,
  `hodTrapProfile_div_logFloorTrap_sub_one_isBigO`.
-/

public section

namespace Papers.arxiv_2503_08171

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

/-! ### Markov restart survival lower bound -/

private theorem sisyphusKernel_ae_step_or_zero (q : unitInterval) (k : ℕ) :
    ∀ᵐ m ∂(sisyphusKernel q k), m = k + 1 ∨ m = 0 := by
  rw [sisyphusKernel_apply, ae_iff]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem q
    (Set.to_countable _).measurableSet (by simp) (by simp)

private theorem sisyphusPathLaw_step_eq_ae (q : unitInterval) :
    ∀ᵐ x ∂(sisyphusPathLaw q), ∀ t, x (t + 1) = x t + 1 ∨ x (t + 1) = 0 := by
  refine ae_all_iff.2 fun t ↦ ?_
  have hpair : ∀ᵐ z ∂((sisyphusPathLaw q).map (fun x ↦ (x t, x (t + 1)))),
      z.2 = z.1 + 1 ∨ z.2 = 0 := by
    rw [sisyphusPathLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ]
    refine Measure.ae_compProd_of_ae_ae (Set.to_countable _).measurableSet ?_
    exact ae_of_all _ (sisyphusKernel_ae_step_or_zero q)
  exact ae_of_ae_map (by fun_prop) hpair

private def stepStreakSet (m d : ℕ) (S : Set (Fin (m + 1) → ℕ)) :
    Set (Fin (m + d + 1) → ℕ) :=
  {w | (fun i : Fin (m + 1) ↦ w ⟨i.1, by omega⟩) ∈ S ∧
    ∀ j : ℕ, ∀ hj : m ≤ j ∧ j < m + d, w ⟨j + 1, by omega⟩ = w ⟨j, by omega⟩ + 1}

private theorem measurableSet_stepStreakSet {m d : ℕ} {S : Set (Fin (m + 1) → ℕ)}
    (hS : MeasurableSet S) : MeasurableSet (stepStreakSet m d S) := by
  have h1 : Measurable (fun (w : Fin (m + d + 1) → ℕ) (i : Fin (m + 1)) ↦
      w ⟨i.1, by omega⟩) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin (m + d + 1))
  have h2 : MeasurableSet {w : Fin (m + d + 1) → ℕ |
      ∀ j : ℕ, ∀ hj : m ≤ j ∧ j < m + d,
        w ⟨j + 1, by omega⟩ = w ⟨j, by omega⟩ + 1} := by
    have heq : {w : Fin (m + d + 1) → ℕ |
        ∀ j : ℕ, ∀ hj : m ≤ j ∧ j < m + d,
          w ⟨j + 1, by omega⟩ = w ⟨j, by omega⟩ + 1} =
        ⋂ j : ℕ, ⋂ (hj : m ≤ j ∧ j < m + d),
          {w : Fin (m + d + 1) → ℕ | w ⟨j + 1, by omega⟩ = w ⟨j, by omega⟩ + 1} := by
      ext w
      simp
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
    have hdiag : MeasurableSet ({p : ℕ × ℕ | p.1 = p.2 + 1}) :=
      (Set.to_countable ({p : ℕ × ℕ | p.1 = p.2 + 1})).measurableSet
    change MeasurableSet
      ((fun w : Fin (m + d + 1) → ℕ ↦ (w ⟨j + 1, by omega⟩, w ⟨j, by omega⟩)) ⁻¹'
        {p : ℕ × ℕ | p.1 = p.2 + 1})
    exact hdiag.preimage (by fun_prop)
  exact (hS.preimage h1).inter h2

private theorem sisyphusPathLaw_map_stepStreakSet (q : unitInterval) (m d : ℕ)
    {S : Set (Fin (m + 1) → ℕ)} (hS : MeasurableSet S) :
    ((sisyphusPathLaw q).map (fun x (i : Fin (m + d + 1)) ↦ x i.1)) (stepStreakSet m d S) =
      (unitInterval.toNNReal q : ℝ≥0∞) ^ d *
        ((sisyphusPathLaw q).map (fun x (i : Fin (m + 1)) ↦ x i.1)) S := by
  induction d with
  | zero =>
    have heq : stepStreakSet m 0 S = S := by
      ext w
      simp only [stepStreakSet, Set.mem_ofPred_eq, Nat.add_zero]
      have hw : (fun i : Fin (m + 1) ↦ w ⟨i.1, by omega⟩) = w := by
        ext i; rfl
      rw [hw]
      exact ⟨And.left, fun h ↦ ⟨h, fun j hj ↦ by omega⟩⟩
    rw [pow_zero, one_mul, heq]
  | succ d ih =>
    let n := m + d
    let proj : (Fin (n + 1) → ℕ) × ℕ → (Fin (n + 2) → ℕ) :=
      fun p i ↦ if h : i.1 < n + 1 then p.1 ⟨i.1, h⟩ else p.2
    have hproj : Measurable proj := by
      refine measurable_pi_iff.2 fun i ↦ ?_
      dsimp only [proj]
      split_ifs <;> fun_prop
    have hcomp : proj ∘ (fun x : ℕ → ℕ ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
        (fun x (i : Fin (n + 2)) ↦ x i.1) := by
      ext x i
      dsimp only [Function.comp_apply, proj]
      split_ifs with hi
      · rfl
      · have hieq : i.1 = n + 1 := by omega
        rw [hieq]
    have hpre : proj ⁻¹' stepStreakSet m (d + 1) S =
        {p : (Fin (n + 1) → ℕ) × ℕ |
          p.1 ∈ stepStreakSet m d S ∧ p.2 = p.1 (Fin.last n) + 1} := by
      ext ⟨u, y⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, stepStreakSet]
      constructor
      · rintro ⟨huS, hsteps⟩
        refine ⟨⟨?_, fun j hj ↦ ?_⟩, ?_⟩
        · convert huS using 1
          ext i
          dsimp only [proj]
          rw [dite_eq_left (show i.1 < n + 1 by omega)]
        · have h1 := hsteps j ⟨hj.1, by omega⟩
          dsimp only [proj] at h1
          rw [dite_eq_left (show j + 1 < n + 1 by omega),
            dite_eq_left (show j < n + 1 by omega)] at h1
          exact h1
        · have h1 := hsteps n ⟨by omega, by omega⟩
          dsimp only [proj] at h1
          rw [dite_eq_right (show ¬ (n + 1 < n + 1) by omega),
            dite_eq_left (show n < n + 1 by omega)] at h1
          exact h1
      · rintro ⟨⟨huS, hsteps⟩, hy⟩
        refine ⟨?_, fun j hj ↦ ?_⟩
        · convert huS using 1
          ext i
          dsimp only [proj]
          rw [dite_eq_left (show i.1 < n + 1 by omega)]
        · dsimp only [proj]
          have hjn : j < n + 1 := by omega
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hjn) with hlt | rfl
          · rw [dite_eq_left (show j + 1 < n + 1 by omega),
              dite_eq_left (show j < n + 1 by omega)]
            exact hsteps j ⟨hj.1, hlt⟩
          · rw [dite_eq_right (show ¬ (n + 1 < n + 1) by omega),
              dite_eq_left (show n < n + 1 by omega)]
            exact hy
    have hm_pair : Measurable (fun x : ℕ → ℕ ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) :=
      by fun_prop
    have hm_step : MeasurableSet (stepStreakSet m (d + 1) S) :=
      measurableSet_stepStreakSet hS
    change ((sisyphusPathLaw q).map (fun x (i : Fin (n + 2)) ↦ x i.1))
        (stepStreakSet m (d + 1) S) =
      (unitInterval.toNNReal q : ℝ≥0∞) ^ (d + 1) *
        ((sisyphusPathLaw q).map (fun x (i : Fin (m + 1)) ↦ x i.1)) S
    rw [← hcomp, ← Measure.map_map hproj hm_pair,
      Measure.map_apply hproj hm_step, sisyphusPathLaw_def,
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
      Measure.compProd_apply (hm_step.preimage hproj), hpre]
    have hslice : ∀ u : Fin (n + 1) → ℕ,
        ((sisyphusKernel q).comap (fun w : Fin (n + 1) → ℕ ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n)) u)
          (Prod.mk u ⁻¹' {p : (Fin (n + 1) → ℕ) × ℕ |
            p.1 ∈ stepStreakSet m d S ∧ p.2 = p.1 (Fin.last n) + 1}) =
          (stepStreakSet m d S).indicator (fun _ ↦ (unitInterval.toNNReal q : ℝ≥0∞)) u := by
      intro u
      rw [Kernel.comap_apply]
      by_cases hu : u ∈ stepStreakSet m d S
      · have heq : Prod.mk u ⁻¹' {p : (Fin (n + 1) → ℕ) × ℕ |
            p.1 ∈ stepStreakSet m d S ∧ p.2 = p.1 (Fin.last n) + 1} =
            {u (Fin.last n) + 1} := by
          ext y
          simp [hu]
        rw [heq, Set.indicator_of_mem hu, sisyphusKernel_apply,
          ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem q
            (measurableSet_singleton _) (by simp) (by simp)]
      · have heq : Prod.mk u ⁻¹' {p : (Fin (n + 1) → ℕ) × ℕ |
            p.1 ∈ stepStreakSet m d S ∧ p.2 = p.1 (Fin.last n) + 1} = ∅ := by
          ext y
          simp [hu]
        rw [heq, Set.indicator_of_notMem hu, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator (measurableSet_stepStreakSet hS), setLIntegral_const,
      ← sisyphusPathLaw_def, ih, pow_succ', mul_assoc]

/-- Path-restart lower bound on the survival probability of the Sisyphus walk with a monotone
positive moving trap `xT`: walkers surviving at time `u` and resetting to `0` at time `u + 1`
survive through time `t` except for at most the union-bound absorption tail over `u + 2 ≤ r ≤ t`.
-/
theorem markov_restart_survival_lower_bound (q : unitInterval) (xT : ℕ → ℕ)
    (hm : Monotone xT) (hx0 : 0 < xT 0) (u t : ℕ) :
    (1 - (q : ℝ)) * survivalProb q xT u *
        (1 - ∑ r ∈ Finset.Icc (u + 2) t, (q : ℝ) ^ xT r) ≤
      survivalProb q xT t := by
  classical
  let A : Set (ℕ → ℕ) := {x | survivesUpTo xT u x ∧ x (u + 1) = 0}
  have hA_eq : A = {x | survivesUpTo xT (u + 1) x ∧ x (u + 1) = 0} := by
    ext x
    simp only [A, Set.mem_ofPred_eq, survivesUpTo_succ]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ?_⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [h2]
    exact hx0.trans_le (hm (Nat.zero_le _))
  have hA_real : (sisyphusPathLaw q).real A = (1 - (q : ℝ)) * survivalProb q xT u := by
    rw [hA_eq, ← popAt_def, popAt_succ_zero q xT u (hx0.trans_le (hm (Nat.zero_le _))),
      survivalProb_def]
  let B : ℕ → Set (ℕ → ℕ) := fun r ↦
    if u + 1 + xT r ≤ r then
      A ∩ {x | ∀ j : ℕ, r - xT r ≤ j ∧ j < r → x (j + 1) = x j + 1}
    else ∅
  have hB_le : ∀ r, (sisyphusPathLaw q) (B r) ≤
      (unitInterval.toNNReal q : ℝ≥0∞) ^ xT r * sisyphusPathLaw q A := by
    intro r
    dsimp only [B]
    split_ifs with hr
    · let m := r - xT r
      let d := xT r
      have hum : u + 1 ≤ m := by omega
      have hmr : m + d = r := by omega
      let S : Set (Fin (m + 1) → ℕ) :=
        {w | (∀ s : Fin (m + 1), s.1 ≤ u → w s < xT s.1) ∧ w ⟨u + 1, by omega⟩ = 0}
      have hS_meas : MeasurableSet S := by
        have heq : S = (⋂ s : Fin (m + 1), ⋂ (_ : s.1 ≤ u),
            (fun w : Fin (m + 1) → ℕ ↦ w s) ⁻¹' {k | k < xT s.1}) ∩
            ((fun w : Fin (m + 1) → ℕ ↦ w ⟨u + 1, by omega⟩) ⁻¹' {0}) := by
          ext w
          simp [S]
        rw [heq]
        refine (MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦
          (Set.to_countable _).measurableSet.preimage (measurable_pi_apply s)).inter ?_
        exact (measurableSet_singleton 0).preimage
          (measurable_pi_apply (⟨u + 1, by omega⟩ : Fin (m + 1)))
      have hpreA : (fun x (i : Fin (m + 1)) ↦ x i.1) ⁻¹' S = A := by
        ext x
        simp only [S, A, Set.mem_preimage, Set.mem_ofPred_eq, survivesUpTo_def]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 ⟨s, by omega⟩ hs, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s.1 hs, h2⟩⟩
      have hpreB : (fun x (i : Fin (m + d + 1)) ↦ x i.1) ⁻¹' (stepStreakSet m d S) =
          A ∩ {x | ∀ j : ℕ, m ≤ j ∧ j < r → x (j + 1) = x j + 1} := by
        ext x
        simp only [stepStreakSet, S, A, Set.mem_preimage, Set.mem_ofPred_eq, survivesUpTo_def]
        refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨fun s hs ↦ h1 ⟨s, by omega⟩ hs, h2⟩, fun j hj ↦ ?_⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨fun s hs ↦ h1 s.1 hs, h2⟩, fun j hj ↦ ?_⟩⟩
        · exact h3 j ⟨hj.1, by dsimp only [m, d] at *; omega⟩
        · exact h3 j ⟨hj.1, by dsimp only [m, d] at *; omega⟩
      have hm1 : Measurable (fun x : ℕ → ℕ ↦ fun i : Fin (m + 1) ↦ x i.1) := by fun_prop
      have hm2 : Measurable (fun x : ℕ → ℕ ↦ fun i : Fin (m + d + 1) ↦ x i.1) := by fun_prop
      rw [← hpreB, ← Measure.map_apply hm2 (measurableSet_stepStreakSet hS_meas),
        sisyphusPathLaw_map_stepStreakSet q m d hS_meas, Measure.map_apply hm1 hS_meas, hpreA]
    · simp
  have hcover : (A ∩ {x | ¬ survivesUpTo xT t x}) ≤ᵐ[sisyphusPathLaw q]
      ⋃ r ∈ Finset.Icc (u + 2) t, B r := by
    filter_upwards [sisyphusPathLaw_step_eq_ae q] with x hsteps
    intro ⟨hxA, hnot⟩
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    have hle : ∀ a b, a ≤ b → x b ≤ x a + (b - a) := by
      intro a b hab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Nat.add_sub_cancel_left]
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : x (a + k + 1) ≤ x (a + k) + 1 := by
          rcases hsteps (a + k) with h | h <;> omega
        rw [← add_assoc]
        omega
    have hex : ∃ r, r ≤ t ∧ ¬ (x r < xT r) := by
      by_contra h
      push Not at h
      exact hnot h
    let r := Nat.find hex
    have hr_spec : r ≤ t ∧ ¬ (x r < xT r) := Nat.find_spec hex
    have hr_min : ∀ s < r, ¬ (s ≤ t ∧ ¬ (x s < xT s)) := fun s hs ↦ Nat.find_min hex hs
    have hru : u + 2 ≤ r := by
      by_contra hlt
      have hle_u1 : r ≤ u + 1 := by omega
      rcases Nat.lt_or_eq_of_le hle_u1 with hlt_u1 | heq_u1
      · exact hr_spec.2 (hxA.1 r (Nat.lt_succ_iff.1 hlt_u1))
      · have hxT : 0 < xT (u + 1) := hx0.trans_le (hm (Nat.zero_le _))
        rw [heq_u1, hxA.2] at hr_spec
        exact hr_spec.2 hxT
    have hr_prev : x (r - 1) < xT (r - 1) := by
      by_contra h
      exact hr_min (r - 1) (by omega) ⟨by omega, h⟩
    have hxT_mono : xT (r - 1) ≤ xT r := hm (Nat.sub_le r 1)
    have hr_step : x r = x (r - 1) + 1 := by
      have h1 := hsteps (r - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h1
      rcases h1 with h | h
      · exact h
      · have hxTr : 0 < xT r := hx0.trans_le (hm (Nat.zero_le r))
        rw [h] at hr_spec
        exact absurd hxTr hr_spec.2
    have hxr_eq : x r = xT r := by omega
    have hur_bound : u + 1 + xT r ≤ r := by
      have h1 := hle (u + 1) r (by omega)
      rw [hxA.2, zero_add, hxr_eq] at h1
      omega
    refine ⟨r, ⟨hru, hr_spec.1⟩, ?_⟩
    dsimp only [B]
    rw [ite_eq_left hur_bound]
    refine ⟨hxA, fun j hj ↦ ?_⟩
    rcases hsteps j with h | h
    · exact h
    · have h1 := hle (j + 1) r (by omega)
      rw [h, zero_add, hxr_eq] at h1
      omega
  have hsub : A ∩ {x | survivesUpTo xT t x} ⊆ {x | survivesUpTo xT t x} := Set.inter_subset_right
  have hcompl : (sisyphusPathLaw q) (A ∩ {x | ¬ survivesUpTo xT t x}) ≤
      ∑ r ∈ Finset.Icc (u + 2) t, (unitInterval.toNNReal q : ℝ≥0∞) ^ xT r * sisyphusPathLaw q A :=
    (measure_mono_ae hcover).trans ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun r _ ↦ hB_le r))
  have hpart : sisyphusPathLaw q A ≤
      sisyphusPathLaw q {x | survivesUpTo xT t x} +
        sisyphusPathLaw q (A ∩ {x | ¬ survivesUpTo xT t x}) := by
    have hunion : A ⊆ (A ∩ {x | survivesUpTo xT t x}) ∪ (A ∩ {x | ¬ survivesUpTo xT t x}) := by
      intro x hx
      by_cases ht : survivesUpTo xT t x
      · exact Or.inl ⟨hx, ht⟩
      · exact Or.inr ⟨hx, ht⟩
    exact (measure_mono hunion).trans ((measure_union_le _ _).trans
      (add_le_add (measure_mono hsub) le_rfl))
  have hfin_A : sisyphusPathLaw q A ≠ ∞ := measure_ne_top _ _
  have hfin_S : sisyphusPathLaw q {x | survivesUpTo xT t x} ≠ ∞ := measure_ne_top _ _
  have hfin_C : sisyphusPathLaw q (A ∩ {x | ¬ survivesUpTo xT t x}) ≠ ∞ := measure_ne_top _ _
  have hreal_part : (sisyphusPathLaw q).real A ≤
      survivalProb q xT t + (sisyphusPathLaw q).real (A ∩ {x | ¬ survivesUpTo xT t x}) := by
    rw [survivalProb_def, totalPop_def, Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_add hfin_S hfin_C]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin_S, hfin_C⟩) hpart
  have hreal_compl : (sisyphusPathLaw q).real (A ∩ {x | ¬ survivesUpTo xT t x}) ≤
      (∑ r ∈ Finset.Icc (u + 2) t, (q : ℝ) ^ xT r) * (sisyphusPathLaw q).real A := by
    have hfin_sum : (∑ r ∈ Finset.Icc (u + 2) t,
        (unitInterval.toNNReal q : ℝ≥0∞) ^ xT r * sisyphusPathLaw q A) ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun r _ ↦ ENNReal.mul_ne_top (by simp) hfin_A
    have h1 : (sisyphusPathLaw q).real (A ∩ {x | ¬ survivesUpTo xT t x}) ≤
        (∑ r ∈ Finset.Icc (u + 2) t,
          (unitInterval.toNNReal q : ℝ≥0∞) ^ xT r * sisyphusPathLaw q A).toReal :=
      ENNReal.toReal_mono hfin_sum hcompl
    rw [ENNReal.toReal_sum (fun r _ ↦ ENNReal.mul_ne_top (by simp) hfin_A)] at h1
    have hsum_eq : ∑ r ∈ Finset.Icc (u + 2) t,
        ((unitInterval.toNNReal q : ℝ≥0∞) ^ xT r * sisyphusPathLaw q A).toReal =
        (∑ r ∈ Finset.Icc (u + 2) t, (q : ℝ) ^ xT r) * (sisyphusPathLaw q).real A := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ENNReal.toReal_mul, ← ENNReal.coe_pow, ENNReal.coe_toReal, NNReal.coe_pow,
        unitInterval.coe_toNNReal, Measure.real]
    rwa [hsum_eq] at h1
  rw [hA_real] at hreal_part hreal_compl
  linarith

/-! ### Logarithmic floor trap construction -/

/-- Explicit threshold `T₀ ≥ 2` above which `a * log t + b` is at least `3`, at most `t`, and
grows by less than `1` per integer step. -/
@[expose]
noncomputable def logFloorThreshold (a b : ℝ) : ℕ :=
  if 0 < a then
    Nat.ceil (max (Real.exp ((|b| + 3) / a))
      (max (16 * a ^ 2) (max (2 * a + 2) (2 * |b| + 4))))
  else 2

/-- Definitional expansion of `logFloorThreshold`. -/
theorem logFloorThreshold_def (a b : ℝ) :
    logFloorThreshold a b =
      if 0 < a then
        Nat.ceil (max (Real.exp ((|b| + 3) / a))
          (max (16 * a ^ 2) (max (2 * a + 2) (2 * |b| + 4))))
      else 2 :=
  rfl

/-- Lower bound `2 ≤ logFloorThreshold a b` for all parameters `a, b : ℝ`. -/
theorem two_le_logFloorThreshold (a b : ℝ) : 2 ≤ logFloorThreshold a b := by
  rw [logFloorThreshold_def]
  split_ifs with ha
  · have h2 : (2 : ℝ) ≤ max (Real.exp ((|b| + 3) / a))
        (max (16 * a ^ 2) (max (2 * a + 2) (2 * |b| + 4))) := by
      have : (2 : ℝ) ≤ 2 * |b| + 4 := by linarith [abs_nonneg b]
      exact this.trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact (Nat.ceil_natCast 2).symm.trans_le (Nat.ceil_mono h2)
  · exact le_rfl

private theorem real_log_le_two_mul_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    conv_lhs => rw [← Real.sq_sqrt ht.le]
    rw [Real.log_pow]
    ring
  have h2 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs
  linarith

private theorem logFloorThreshold_prop {a b : ℝ} (ha : 0 < a) {t : ℕ}
    (ht : logFloorThreshold a b ≤ t) :
    3 ≤ a * Real.log (t : ℝ) + b ∧
      a * Real.log (t : ℝ) + b ≤ (t : ℝ) ∧
      2 * a + 2 ≤ (t : ℝ) := by
  have ht_ceil : Nat.ceil (max (Real.exp ((|b| + 3) / a))
      (max (16 * a ^ 2) (max (2 * a + 2) (2 * |b| + 4)))) ≤ t := by
    rwa [logFloorThreshold_def, ite_eq_left ha] at ht
  have hT_real : max (Real.exp ((|b| + 3) / a))
      (max (16 * a ^ 2) (max (2 * a + 2) (2 * |b| + 4))) ≤ (t : ℝ) :=
    Nat.ceil_le.1 ht_ceil
  have ht_exp : Real.exp ((|b| + 3) / a) ≤ (t : ℝ) :=
    (le_max_left _ _).trans hT_real
  have ht_sq : 16 * a ^ 2 ≤ (t : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hT_real)
  have ht_2a : 2 * a + 2 ≤ (t : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hT_real))
  have ht_2b : 2 * |b| + 4 ≤ (t : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hT_real))
  have ht_pos : 0 < (t : ℝ) := by linarith [abs_nonneg b]
  have hlog_lo : (|b| + 3) / a ≤ Real.log (t : ℝ) := by
    rw [← Real.log_exp ((|b| + 3) / a)]
    exact Real.log_le_log (Real.exp_pos _) ht_exp
  have h1 : 3 ≤ a * Real.log (t : ℝ) + b := by
    have hmul : |b| + 3 ≤ a * Real.log (t : ℝ) := (div_le_iff₀' ha).1 hlog_lo
    linarith [neg_le_abs b]
  have hsqrt : 4 * a ≤ Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * a)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hlog_hi : Real.log (t : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := real_log_le_two_mul_sqrt ht_pos
  have ha_log_le : a * Real.log (t : ℝ) ≤ (t : ℝ) / 2 := by
    have h2 : a * (2 * Real.sqrt (t : ℝ)) ≤ (Real.sqrt (t : ℝ)) ^ 2 / 2 := by nlinarith
    rw [Real.sq_sqrt ht_pos.le] at h2
    exact (mul_le_mul_of_nonneg_left hlog_hi ha.le).trans h2
  have h2 : a * Real.log (t : ℝ) + b ≤ (t : ℝ) := by
    linarith [le_abs_self b]
  exact ⟨h1, h2, ht_2a⟩

/-- Canonical monotone, unit-step integer trap trajectory equal to `Int.toNat ⌊a * log t + b⌋`
for all `t ≥ logFloorThreshold a b`, with a linear unit-step ramp from `1` on `[0, T₀)`. -/
@[expose]
noncomputable def logFloorTrap (a b : ℝ) (t : ℕ) : ℕ :=
  if t < logFloorThreshold a b then
    min (1 + t) (Int.toNat ⌊a * Real.log (logFloorThreshold a b : ℝ) + b⌋)
  else Int.toNat ⌊a * Real.log (t : ℝ) + b⌋

/-- Definitional expansion of `logFloorTrap`. -/
theorem logFloorTrap_def (a b : ℝ) (t : ℕ) :
    logFloorTrap a b t =
      if t < logFloorThreshold a b then
        min (1 + t) (Int.toNat ⌊a * Real.log (logFloorThreshold a b : ℝ) + b⌋)
      else Int.toNat ⌊a * Real.log (t : ℝ) + b⌋ :=
  rfl

/-- Initial value `logFloorTrap a b 0 = 1` whenever `0 < a`. -/
theorem logFloorTrap_zero {a b : ℝ} (ha : 0 < a) : logFloorTrap a b 0 = 1 := by
  have hT₀ : 2 ≤ logFloorThreshold a b := two_le_logFloorThreshold a b
  have hprop := (logFloorThreshold_prop ha (le_rfl : logFloorThreshold a b ≤ _)).1
  have h3 : (3 : ℤ) ≤ ⌊a * Real.log (logFloorThreshold a b : ℝ) + b⌋ :=
    Int.le_floor.2 (by exact_mod_cast hprop)
  rw [logFloorTrap_def, ite_eq_left (by omega), add_zero]
  exact min_eq_left (by omega)

/-- Exact identification `logFloorTrap a b t = Int.toNat ⌊a * log t + b⌋` for
`logFloorThreshold a b ≤ t`. -/
theorem logFloorTrap_eq_of_ge (a b : ℝ) {t : ℕ} (ht : logFloorThreshold a b ≤ t) :
    logFloorTrap a b t = Int.toNat ⌊a * Real.log (t : ℝ) + b⌋ := by
  rw [logFloorTrap_def, ite_eq_right (not_lt.2 ht)]

/-- Strict positivity `0 < logFloorTrap a b t` for all times `t` when `0 < a`. -/
theorem logFloorTrap_pos {a b : ℝ} (ha : 0 < a) (t : ℕ) : 0 < logFloorTrap a b t := by
  rw [logFloorTrap_def]
  split_ifs with h
  · have hprop := (logFloorThreshold_prop ha (le_rfl : logFloorThreshold a b ≤ _)).1
    have h3 : (3 : ℤ) ≤ ⌊a * Real.log (logFloorThreshold a b : ℝ) + b⌋ :=
      Int.le_floor.2 (by exact_mod_cast hprop)
    exact lt_min (by omega : 0 < 1 + t) (by omega)
  · have hprop := (logFloorThreshold_prop ha (not_lt.1 h)).1
    have h3 : (3 : ℤ) ≤ ⌊a * Real.log (t : ℝ) + b⌋ := Int.le_floor.2 (by exact_mod_cast hprop)
    omega

/-- Monotonicity of `logFloorTrap a b` in `t` for `0 < a`. -/
theorem monotone_logFloorTrap {a b : ℝ} (ha : 0 < a) : Monotone (logFloorTrap a b) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  let T₀ := logFloorThreshold a b
  by_cases h1 : t + 1 < T₀
  · rw [logFloorTrap_def, ite_eq_left (Nat.lt_of_succ_lt h1),
      logFloorTrap_def, ite_eq_left h1]
    exact min_le_min (Nat.le_succ _) le_rfl
  · by_cases h2 : t < T₀
    · have hT_eq : t + 1 = T₀ := by omega
      have hprop := logFloorThreshold_prop ha (le_rfl : T₀ ≤ T₀)
      have h3 : (3 : ℤ) ≤ ⌊a * Real.log (T₀ : ℝ) + b⌋ :=
        Int.le_floor.2 (by exact_mod_cast hprop.1)
      rw [logFloorTrap_def, ite_eq_left h2, logFloorTrap_eq_of_ge a b (by omega), hT_eq]
      exact min_le_right _ _
    · have ht_ge : T₀ ≤ t := not_lt.1 h2
      rw [logFloorTrap_eq_of_ge a b ht_ge, logFloorTrap_eq_of_ge a b (ht_ge.trans (Nat.le_succ t)),
        Nat.succ_eq_add_one]
      have ht_pos : (0 : ℝ) < (t : ℝ) := by
        have := two_le_logFloorThreshold a b
        exact_mod_cast (by omega : 0 < t)
      have hlog_le : a * Real.log (t : ℝ) + b ≤ a * Real.log ((t + 1 : ℕ) : ℝ) + b := by
        gcongr
        linarith
      have hprop := (logFloorThreshold_prop ha ht_ge).1
      have h3 : (3 : ℤ) ≤ ⌊a * Real.log (t : ℝ) + b⌋ := Int.le_floor.2 (by exact_mod_cast hprop)
      have hfl := Int.floor_mono hlog_le
      omega

/-- Unit-bounded upward step condition `logFloorTrap a b s - logFloorTrap a b (s - 1) ≤ 1` for
all `s ≥ 1` when `0 < a`. -/
theorem logFloorTrap_step_le_one {a b : ℝ} (ha : 0 < a) (s : ℕ) (hs : 1 ≤ s) :
    logFloorTrap a b s - logFloorTrap a b (s - 1) ≤ 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Nat.add_sub_cancel]
  let T₀ := logFloorThreshold a b
  by_cases h1 : t + 1 < T₀
  · rw [logFloorTrap_def, ite_eq_left h1, logFloorTrap_def, ite_eq_left (Nat.lt_of_succ_lt h1)]
    omega
  · by_cases h2 : t < T₀
    · have hT_eq : t + 1 = T₀ := by omega
      have hprop := logFloorThreshold_prop ha (le_rfl : T₀ ≤ T₀)
      have hT_le : Int.toNat ⌊a * Real.log (T₀ : ℝ) + b⌋ ≤ T₀ := by
        have hfl := Int.floor_le (a * Real.log (T₀ : ℝ) + b)
        have h3 : (3 : ℤ) ≤ ⌊a * Real.log (T₀ : ℝ) + b⌋ :=
          Int.le_floor.2 (by exact_mod_cast hprop.1)
        have hle_R : (⌊a * Real.log (T₀ : ℝ) + b⌋ : ℝ) ≤ (T₀ : ℝ) := hfl.trans hprop.2.1
        have hle_Z : ⌊a * Real.log (T₀ : ℝ) + b⌋ ≤ (T₀ : ℤ) := by exact_mod_cast hle_R
        omega
      rw [logFloorTrap_eq_of_ge a b (by omega), hT_eq, logFloorTrap_def, ite_eq_left h2]
      have hmin : min (1 + t) (Int.toNat ⌊a * Real.log (T₀ : ℝ) + b⌋) =
          Int.toNat ⌊a * Real.log (T₀ : ℝ) + b⌋ := min_eq_right (by omega)
      rw [hmin, Nat.sub_self]
      omega
    · have ht_ge : T₀ ≤ t := not_lt.1 h2
      have hprop := logFloorThreshold_prop ha ht_ge
      have ht_pos : (0 : ℝ) < (t : ℝ) := by
        have := two_le_logFloorThreshold a b
        exact_mod_cast (by omega : 0 < t)
      have hdiff_log : a * Real.log ((t + 1 : ℕ) : ℝ) + b - (a * Real.log (t : ℝ) + b) ≤ 1 / 2 := by
        have hlog : Real.log (((t : ℝ) + 1) / (t : ℝ)) ≤ 1 / (t : ℝ) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp [ht_pos.ne']; ring)
        have h1 : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) ≤ 1 / (t : ℝ) := by
          push_cast
          rwa [← Real.log_div (by positivity) ht_pos.ne']
        have h2 : a * (1 / (t : ℝ)) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ ht_pos]
          linarith [hprop.2.2]
        linarith [mul_le_mul_of_nonneg_left h1 ha.le]
      have h3 : (3 : ℤ) ≤ ⌊a * Real.log (t : ℝ) + b⌋ :=
        Int.le_floor.2 (by exact_mod_cast hprop.1)
      have h3' : (3 : ℤ) ≤ ⌊a * Real.log ((t + 1 : ℕ) : ℝ) + b⌋ := by
        have hge : 3 ≤ a * Real.log ((t + 1 : ℕ) : ℝ) + b := by
          have : Real.log (t : ℝ) ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
            Real.log_le_log ht_pos (by push_cast; linarith)
          nlinarith [hprop.1]
        exact Int.le_floor.2 (by exact_mod_cast hge)
      have hfl1 : ⌊a * Real.log ((t + 1 : ℕ) : ℝ) + b⌋ ≤ ⌊a * Real.log (t : ℝ) + b⌋ + 1 := by
        have hlt : a * Real.log ((t + 1 : ℕ) : ℝ) + b < (⌊a * Real.log (t : ℝ) + b⌋ : ℝ) + 2 := by
          linarith [Int.lt_floor_add_one (a * Real.log (t : ℝ) + b)]
        have hlt2 : ⌊a * Real.log ((t + 1 : ℕ) : ℝ) + b⌋ < ⌊a * Real.log (t : ℝ) + b⌋ + 2 := by
          exact_mod_cast (Int.floor_le _).trans_lt hlt
        omega
      rw [logFloorTrap_eq_of_ge a b (ht_ge.trans (Nat.le_succ t)), logFloorTrap_eq_of_ge a b ht_ge,
        Nat.succ_eq_add_one]
      omega

/-- Floor bracket `a * log t + b - 1 < logFloorTrap a b t ≤ a * log t + b` for
`logFloorThreshold a b ≤ t`. -/
theorem logFloorTrap_bounds {a b : ℝ} (ha : 0 < a) {t : ℕ} (ht : logFloorThreshold a b ≤ t) :
    a * Real.log (t : ℝ) + b - 1 < (logFloorTrap a b t : ℝ) ∧
      (logFloorTrap a b t : ℝ) ≤ a * Real.log (t : ℝ) + b := by
  have hprop := (logFloorThreshold_prop ha ht).1
  have hnonneg : 0 ≤ ⌊a * Real.log (t : ℝ) + b⌋ :=
    Int.floor_nonneg.2 (by linarith)
  rw [logFloorTrap_eq_of_ge a b ht]
  have hcast : ((Int.toNat ⌊a * Real.log (t : ℝ) + b⌋ : ℕ) : ℝ) =
      (⌊a * Real.log (t : ℝ) + b⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  rw [hcast]
  exact ⟨by linarith [Int.lt_floor_add_one (a * Real.log (t : ℝ) + b)], Int.floor_le _⟩

/-- Relative accuracy `x_T(t) / ⌊x_T(t)⌋ = 1 + O(1 / log t)` for `logFloorTrap a b`. -/
theorem hodTrapProfile_div_logFloorTrap_sub_one_isBigO {a b : ℝ} (ha : 0 < a) :
    (fun t : ℕ ↦ hodTrapProfile a b (t : ℝ) / (logFloorTrap a b t : ℝ) - 1) =O[atTop]
      fun t : ℕ ↦ (Real.log (t : ℝ))⁻¹ := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / a, ?_⟩
  filter_upwards [eventually_ge_atTop (logFloorThreshold a b),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (2 * (|b| + 1) / a + 1)] with t ht hlog
  dsimp only [Function.comp_def] at hlog
  have hbd := logFloorTrap_bounds ha ht
  have htrap_pos : 0 < (logFloorTrap a b t : ℝ) := by
    exact_mod_cast logFloorTrap_pos ha t
  have hlog_pos : 0 < Real.log (t : ℝ) := by
    have : 0 ≤ 2 * (|b| + 1) / a := by positivity
    linarith
  have htrap_lo : (a / 2) * Real.log (t : ℝ) ≤ (logFloorTrap a b t : ℝ) := by
    have hmul : 2 * (|b| + 1) ≤ a * Real.log (t : ℝ) := by
      have h1 : 2 * (|b| + 1) / a ≤ Real.log (t : ℝ) := by linarith
      exact (div_le_iff₀' ha).1 h1
    linarith [neg_le_abs b, hbd.1]
  have hnum : |hodTrapProfile a b (t : ℝ) - (logFloorTrap a b t : ℝ)| ≤ 1 := by
    rw [hodTrapProfile_def, abs_le]
    exact ⟨by linarith [hbd.2], by linarith [hbd.1]⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hlog_pos),
    show hodTrapProfile a b (t : ℝ) / (logFloorTrap a b t : ℝ) - 1 =
      (hodTrapProfile a b (t : ℝ) - (logFloorTrap a b t : ℝ)) / (logFloorTrap a b t : ℝ) by
      field_simp [htrap_pos.ne'], abs_div, abs_of_pos htrap_pos]
  calc |hodTrapProfile a b (t : ℝ) - (logFloorTrap a b t : ℝ)| / (logFloorTrap a b t : ℝ)
      ≤ 1 / ((a / 2) * Real.log (t : ℝ)) :=
        div_le_div₀ zero_le_one hnum (by positivity) htrap_lo
    _ = (2 / a) * (Real.log (t : ℝ))⁻¹ := by ring

end Papers.arxiv_2503_08171
