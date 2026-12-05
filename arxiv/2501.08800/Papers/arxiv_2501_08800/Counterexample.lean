module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Delattre, Nicolas Fournier, "Markov
   Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm",
   arXiv:2501.08800, https://arxiv.org/abs/2501.08800, DOI: https://doi.org/10.1137/25m1726200.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08800.CounterexampleSetup

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexample for Discount Factor $\gamma \in (1/2, 1)$ (Proposition 4)

This module completes the formalization of Subsection 2.3 Proposition 4 and
Section 8 (`\label{counterex}`, Figure 1 `Dessin.pdf`, Steps 2–3, and Remark 13 `\label{rkHH}`) of
Sylvain Delattre and Nicolas Fournier, *Markov Decision Processes: On the Convergence of the
Monte-Carlo First-Visit Algorithm* (`arXiv:2501.08800`).

The single-state two-action MDP (`counterexMDP`), extremal policies (`counterexPi0`,
`counterexPi1`), countable dense set $\mathbb{H}$ (`counterexDenseSet`), zones
$Z_1, Z_2, Z_3, Z_4$, state recursion `CounterexState` / `detCounterexState`, and single-step
zone transitions `det_step_zone1`–`det_step_zone4` are established in
`Papers.arxiv_2501_08800.CounterexampleSetup`. Building on that setup, this module proves:

1. **Global orbit invariant and cyclic recurrence (Section 8, Steps 2–3)**: invariance of
   $Z_1 \cup Z_2 \cup Z_3 \cup Z_4$ and $\mathbb{H} \times (\mathbb{R} \setminus \mathbb{H})$
   (`det_orbit_invariant`), finite-time exit from each zone
   $Z_1 \to Z_2 \to Z_3 \to Z_4 \to Z_1$, infinitely frequent visits to $Z_1$ and $Z_2$
   (`det_orbit_visits_zones_frequently`), and the Robbins–Monro divergence and square-summability
   properties of effective step sizes.
2. **Deterministic episode laws in `counterexMDP`**: exact point-mass characterization of
   `FiniteMDP.episodeLawFromInit` (`episodeLawFromInit_counterexMDP_singleton`).
3. **Probabilistic realization of Proposition 4**: canonical Ionescu–Tulcea
   multi-episode law `FiniteMDP.multiEpisodeLaw` realizing Algorithm 1 with
   $\varepsilon_k \equiv 0$ and satisfying `\eqref{cqdev}` almost surely, while
   $V_{\hat\pi^k}(e)$ almost surely fails to converge
   (`exists_counterexample_generalAlgorithm_of_gt_half`).

## Main declarations

* `Papers.arxiv_2501_08800.det_orbit_invariant`,
  `Papers.arxiv_2501_08800.det_orbit_visits_zones_frequently`.
* `Papers.arxiv_2501_08800.episodeLawFromInit_counterexMDP_singleton`.
* `Papers.arxiv_2501_08800.exists_counterexample_generalAlgorithm_of_gt_half`.

## Source correspondence

* Subsection 2.3, Proposition 4 in
  `3revision.tex` (lines 466–474).
* Section 8 (`\label{counterex}`, Steps 2–3, Remark 13 `\label{rkHH}`) in
  `3revision.tex` (lines 1390–1578).

## Formalization Notes

None (all results in this module are proved under standard Lean axioms).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### Global orbit invariant and cyclic zone exits -/

section ZonesAndOrbit

/-- Global orbit invariant: for every `k : ℕ`, `(u_k, v_k)` stays in `Z₁ ∪ Z₂ ∪ Z₃ ∪ Z₄` with
`u_k ∈ ℍ` and `v_k ∉ ℍ`. -/
theorem det_orbit_invariant {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq_quarter : (q : ℝ) < 1 / 4)
    (hq_sub : (q : ℝ) < γ - 1 / 2) (hq_half : (q : ℝ) < γ / 2 - 1 / 4)
    (hq_frac : (q : ℝ) < (2 * γ - 1) / (3 - 2 * γ))
    {u₀ v₀ : ℝ} (hz0 : (u₀, v₀) ∈ zone1 γ)
    (hu0 : u₀ ∈ counterexDenseSet γ) (hv0 : v₀ ∉ counterexDenseSet γ) :
    ∀ k : ℕ,
      (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈
        zone1 γ ∪ zone2 γ ∪ zone3 γ ∪ zone4 γ ∧
      detU γ (by linarith) hγ_hi q u₀ v₀ k ∈ counterexDenseSet γ ∧
      detV γ (by linarith) hγ_hi q u₀ v₀ k ∉ counterexDenseSet γ := by
  intro k
  induction k with
  | zero =>
    refine ⟨Or.inl (Or.inl (Or.inl ?_)), ?_, ?_⟩
    · rwa [detU_zero, detV_zero]
    · rwa [detU_zero]
    · rwa [detV_zero]
  | succ k ih =>
    rcases ih with ⟨hz, huH, hvH⟩
    rcases hz with ((h1 | h2) | h3) | h4
    · obtain ⟨_, _, hnext, hu', hv'⟩ := det_step_zone1 hγ_lo hγ_hi hq0 hq_quarter h1 huH hvH
      refine ⟨?_, hu', hv'⟩
      rcases hnext with h1' | h2'
      · exact Or.inl (Or.inl (Or.inl h1'))
      · exact Or.inl (Or.inl (Or.inr h2'))
    · obtain ⟨_, _, hnext, hu', hv'⟩ := det_step_zone2 hγ_lo hγ_hi hq0 hq_sub h2 huH hvH
      refine ⟨?_, hu', hv'⟩
      rcases hnext with h2' | h3'
      · exact Or.inl (Or.inl (Or.inr h2'))
      · exact Or.inl (Or.inr h3')
    · obtain ⟨_, _, hnext, hu', hv'⟩ := det_step_zone3 hγ_lo hγ_hi hq0 hq_frac h3 huH hvH
      refine ⟨?_, hu', hv'⟩
      rcases hnext with h3' | h4'
      · exact Or.inl (Or.inr h3')
      · exact Or.inr h4'
    · obtain ⟨_, _, hnext, hu', hv'⟩ := det_step_zone4 hγ_lo hγ_hi hq0 hq_half h4 huH hvH
      refine ⟨?_, hu', hv'⟩
      rcases hnext with h4' | h1'
      · exact Or.inr h4'
      · exact Or.inl (Or.inl (Or.inl h1'))

/-- If every step `k + j + 1` chooses action `a`, then `detL` at `a` increases by `j`. -/
private lemma detL_add_of_action_eq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {q : ℚ} {u₀ v₀ : ℝ} {k : ℕ} {a : Bool}
    (hact : ∀ j : ℕ, counterexAction γ (detCounterexState γ hγ0 hγ1 q u₀ v₀ (k + j + 1)).Q = a)
    (j : ℕ) :
    detL γ hγ0 hγ1 q u₀ v₀ (k + j) a = detL γ hγ0 hγ1 q u₀ v₀ k a + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k + (j + 1) = (k + j) + 1 by omega, detL_eq_sum, Finset.sum_range_succ,
      ← detL_eq_sum, ih, hact j]
    simp only [↓reduceIte]
    omega

/-- Exit from `zone1` into `zone2`. -/
private lemma det_exit_zone1 {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq_quarter : (q : ℝ) < 1 / 4)
    (hq_sub : (q : ℝ) < γ - 1 / 2) (hq_half : (q : ℝ) < γ / 2 - 1 / 4)
    (hq_frac : (q : ℝ) < (2 * γ - 1) / (3 - 2 * γ))
    {u₀ v₀ : ℝ} (hz0 : (u₀, v₀) ∈ zone1 γ)
    (hu0 : u₀ ∈ counterexDenseSet γ) (hv0 : v₀ ∉ counterexDenseSet γ)
    {k : ℕ}
    (hk : (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈
      zone1 γ) :
    ∃ l > k, (detU γ (by linarith) hγ_hi q u₀ v₀ l, detV γ (by linarith) hγ_hi q u₀ v₀ l) ∈
      zone2 γ := by
  have hγ0 : 0 ≤ γ := by linarith
  have hinv := det_orbit_invariant hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac hz0 hu0 hv0
  have hex : ∃ m : ℕ, (detU γ hγ0 hγ_hi q u₀ v₀ (k + m),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + m)) ∉ zone1 γ := by
    by_contra hall
    push Not at hall
    have hL : ∀ j : ℕ, detL γ hγ0 hγ_hi q u₀ v₀ (k + j) false =
        detL γ hγ0 hγ_hi q u₀ v₀ k false + j :=
      detL_add_of_action_eq hγ0 hγ_hi fun j ↦ by
        have hmem := hall (j + 1)
        rw [show k + (j + 1) = k + j + 1 by omega, detU_def, detV_def] at hmem
        exact counterexAction_eq_false (Or.inl hmem)
    have h1m : 0 < 1 - γ := by linarith
    have h2g : 0 < 2 * γ - 1 := by linarith
    have hc_pos : 0 < (2 * γ - 1) * (q : ℝ) / (4 * (1 - γ)) := by positivity
    have hlb : ∀ m : ℕ, detU γ hγ0 hγ_hi q u₀ v₀ k +
        ((2 * γ - 1) * (q : ℝ) / (4 * (1 - γ))) *
          ∑ j ∈ Finset.range m, (1 : ℝ) / ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) + j) ≤
        detU γ hγ0 hγ_hi q u₀ v₀ (k + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := det_step_zone1 hγ_lo hγ_hi hq0 hq_quarter (hall m) (hinv (k + m)).2.1
          (hinv (k + m)).2.2
        rw [show k + (m + 1) = (k + m) + 1 by omega, hstep.1, Finset.sum_range_succ, mul_add]
        have hm_z := (mem_zone1_iff _ _).1 (hall m)
        have hu_lt : detU γ hγ0 hγ_hi q u₀ v₀ (k + m) < (1 + 2 * γ) / (4 * (1 - γ)) :=
          lt_trans hm_z.2.1 hm_z.2.2.2
        have hgap : (2 * γ - 1) / (4 * (1 - γ)) ≤
            γ / (1 - γ) - detU γ hγ0 hγ_hi q u₀ v₀ (k + m) := by
          have : γ / (1 - γ) - (1 + 2 * γ) / (4 * (1 - γ)) = (2 * γ - 1) / (4 * (1 - γ)) := by
            field_simp [h1m.ne']; ring
          linarith
        have hden : 1 + (detL γ hγ0 hγ_hi q u₀ v₀ (k + m) false : ℝ) =
            ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m := by
          rw [hL m]; push_cast; ring
        rw [hden]
        have hpos_d : 0 < ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m := by positivity
        have hterm : ((2 * γ - 1) * (q : ℝ) / (4 * (1 - γ))) *
            ((1 : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m)) ≤
            ((q : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m)) *
              (γ / (1 - γ) - detU γ hγ0 hγ_hi q u₀ v₀ (k + m)) := by
          have hlhs : ((2 * γ - 1) * (q : ℝ) / (4 * (1 - γ))) *
              ((1 : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m)) =
              ((q : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m)) *
                ((2 * γ - 1) / (4 * (1 - γ))) := by ring
          rw [hlhs]
          exact mul_le_mul_of_nonneg_left hgap (by positivity)
        linarith
    obtain ⟨m, hm⟩ := exists_shifted_harmonic_gt (1 + detL γ hγ0 hγ_hi q u₀ v₀ k false)
      (by omega) (((1 + 2 * γ) / (4 * (1 - γ)) - detU γ hγ0 hγ_hi q u₀ v₀ k) /
        ((2 * γ - 1) * (q : ℝ) / (4 * (1 - γ))))
    have hbig : (1 + 2 * γ) / (4 * (1 - γ)) < detU γ hγ0 hγ_hi q u₀ v₀ (k + m) := by
      have hm' := (div_lt_iff₀ hc_pos).1 hm
      linarith [hlb m]
    have hm_z := (mem_zone1_iff _ _).1 (hall m)
    linarith [lt_trans hm_z.2.1 hm_z.2.2.2]
  classical
  let m := Nat.find hex
  have hm_spec : (detU γ hγ0 hγ_hi q u₀ v₀ (k + m),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + m)) ∉ zone1 γ := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm_spec (by simpa [h0] using hk)
  have hm_prev : (detU γ hγ0 hγ_hi q u₀ v₀ (k + (m - 1)),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + (m - 1))) ∈ zone1 γ :=
    not_not.1 (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))
  have hstep := det_step_zone1 hγ_lo hγ_hi hq0 hq_quarter hm_prev
    (hinv (k + (m - 1))).2.1 (hinv (k + (m - 1))).2.2
  have hidx : k + (m - 1) + 1 = k + m := by omega
  rw [hidx] at hstep
  rcases hstep.2.2.1 with h1 | h2
  · exact absurd h1 hm_spec
  · exact ⟨k + m, by omega, h2⟩

/-- Exit from `zone2` into `zone3`. -/
private lemma det_exit_zone2 {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq_quarter : (q : ℝ) < 1 / 4)
    (hq_sub : (q : ℝ) < γ - 1 / 2) (hq_half : (q : ℝ) < γ / 2 - 1 / 4)
    (hq_frac : (q : ℝ) < (2 * γ - 1) / (3 - 2 * γ))
    {u₀ v₀ : ℝ} (hz0 : (u₀, v₀) ∈ zone1 γ)
    (hu0 : u₀ ∈ counterexDenseSet γ) (hv0 : v₀ ∉ counterexDenseSet γ)
    {k : ℕ}
    (hk : (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈
      zone2 γ) :
    ∃ l > k, (detU γ (by linarith) hγ_hi q u₀ v₀ l, detV γ (by linarith) hγ_hi q u₀ v₀ l) ∈
      zone3 γ := by
  have hγ0 : 0 ≤ γ := by linarith
  have hinv := det_orbit_invariant hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac hz0 hu0 hv0
  have hex : ∃ m : ℕ, (detU γ hγ0 hγ_hi q u₀ v₀ (k + m),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + m)) ∉ zone2 γ := by
    by_contra hall
    push Not at hall
    have hL : ∀ j : ℕ, detL γ hγ0 hγ_hi q u₀ v₀ (k + j) true =
        detL γ hγ0 hγ_hi q u₀ v₀ k true + j :=
      detL_add_of_action_eq hγ0 hγ_hi fun j ↦ by
        have hmem := hall (j + 1)
        rw [show k + (j + 1) = k + j + 1 by omega, detU_def, detV_def] at hmem
        exact counterexAction_eq_true (Or.inl hmem)
    have h1m : 0 < 1 - γ := by linarith
    have h2g : 0 < 2 * γ - 1 := by linarith
    have hc_pos : 0 < (2 * γ - 1) * (q : ℝ) / (2 * (1 - γ)) := by positivity
    have hub : ∀ m : ℕ, detV γ hγ0 hγ_hi q u₀ v₀ (k + m) ≤
        detV γ hγ0 hγ_hi q u₀ v₀ k -
        ((2 * γ - 1) * (q : ℝ) / (2 * (1 - γ))) *
          ∑ j ∈ Finset.range m, (1 : ℝ) / ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) + j) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := det_step_zone2 hγ_lo hγ_hi hq0 hq_sub (hall m) (hinv (k + m)).2.1
          (hinv (k + m)).2.2
        rw [show k + (m + 1) = (k + m) + 1 by omega, hstep.2.1, Finset.sum_range_succ, mul_add]
        have hm_z := (mem_zone2_iff _ _).1 (hall m)
        have hgap : (2 * γ - 1) / (2 * (1 - γ)) ≤ detV γ hγ0 hγ_hi q u₀ v₀ (k + m) - 1 := by
          have : 1 / (2 * (1 - γ)) - 1 = (2 * γ - 1) / (2 * (1 - γ)) := by
            field_simp [h1m.ne']; ring
          linarith [hm_z.2.2.1]
        have hden : 1 + (detL γ hγ0 hγ_hi q u₀ v₀ (k + m) true : ℝ) =
            ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m := by
          rw [hL m]; push_cast; ring
        rw [hden]
        have hpos_d : 0 < ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m := by positivity
        have hterm : ((2 * γ - 1) * (q : ℝ) / (2 * (1 - γ))) *
            ((1 : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m)) ≤
            ((q : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m)) *
              (detV γ hγ0 hγ_hi q u₀ v₀ (k + m) - 1) := by
          have hlhs : ((2 * γ - 1) * (q : ℝ) / (2 * (1 - γ))) *
              ((1 : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m)) =
              ((q : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m)) *
                ((2 * γ - 1) / (2 * (1 - γ))) := by ring
          rw [hlhs]
          exact mul_le_mul_of_nonneg_left hgap (by positivity)
        linarith
    obtain ⟨m, hm⟩ := exists_shifted_harmonic_gt (1 + detL γ hγ0 hγ_hi q u₀ v₀ k true)
      (by omega) ((detV γ hγ0 hγ_hi q u₀ v₀ k - 1 / (2 * (1 - γ))) /
        ((2 * γ - 1) * (q : ℝ) / (2 * (1 - γ))))
    have hsm : detV γ hγ0 hγ_hi q u₀ v₀ (k + m) < 1 / (2 * (1 - γ)) := by
      have hm' := (div_lt_iff₀ hc_pos).1 hm
      linarith [hub m]
    have hm_z := (mem_zone2_iff _ _).1 (hall m)
    linarith [hm_z.2.2.1]
  classical
  let m := Nat.find hex
  have hm_spec : (detU γ hγ0 hγ_hi q u₀ v₀ (k + m),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + m)) ∉ zone2 γ := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm_spec (by simpa [h0] using hk)
  have hm_prev : (detU γ hγ0 hγ_hi q u₀ v₀ (k + (m - 1)),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + (m - 1))) ∈ zone2 γ :=
    not_not.1 (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))
  have hstep := det_step_zone2 hγ_lo hγ_hi hq0 hq_sub hm_prev
    (hinv (k + (m - 1))).2.1 (hinv (k + (m - 1))).2.2
  have hidx : k + (m - 1) + 1 = k + m := by omega
  rw [hidx] at hstep
  rcases hstep.2.2.1 with h2 | h3
  · exact absurd h2 hm_spec
  · exact ⟨k + m, by omega, h3⟩

/-- Exit from `zone3` into `zone4`. -/
private lemma det_exit_zone3 {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq_quarter : (q : ℝ) < 1 / 4)
    (hq_sub : (q : ℝ) < γ - 1 / 2) (hq_half : (q : ℝ) < γ / 2 - 1 / 4)
    (hq_frac : (q : ℝ) < (2 * γ - 1) / (3 - 2 * γ))
    {u₀ v₀ : ℝ} (hz0 : (u₀, v₀) ∈ zone1 γ)
    (hu0 : u₀ ∈ counterexDenseSet γ) (hv0 : v₀ ∉ counterexDenseSet γ)
    {k : ℕ}
    (hk : (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈
      zone3 γ) :
    ∃ l > k, (detU γ (by linarith) hγ_hi q u₀ v₀ l, detV γ (by linarith) hγ_hi q u₀ v₀ l) ∈
      zone4 γ := by
  have hγ0 : 0 ≤ γ := by linarith
  have hinv := det_orbit_invariant hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac hz0 hu0 hv0
  have ht := zone_thresholds_lt hγ_lo hγ_hi
  have hex : ∃ m : ℕ, (detU γ hγ0 hγ_hi q u₀ v₀ (k + m),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + m)) ∉ zone3 γ := by
    by_contra hall
    push Not at hall
    have hL : ∀ j : ℕ, detL γ hγ0 hγ_hi q u₀ v₀ (k + j) false =
        detL γ hγ0 hγ_hi q u₀ v₀ k false + j :=
      detL_add_of_action_eq hγ0 hγ_hi fun j ↦ by
        have hmem := hall (j + 1)
        rw [show k + (j + 1) = k + j + 1 by omega, detU_def, detV_def] at hmem
        exact counterexAction_eq_false (Or.inr hmem)
    have hub : ∀ m : ℕ, detU γ hγ0 hγ_hi q u₀ v₀ (k + m) ≤
        detU γ hγ0 hγ_hi q u₀ v₀ k -
        (q : ℝ) *
          ∑ j ∈ Finset.range m, (1 : ℝ) / ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) + j) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := det_step_zone3 hγ_lo hγ_hi hq0 hq_frac (hall m) (hinv (k + m)).2.1
          (hinv (k + m)).2.2
        rw [show k + (m + 1) = (k + m) + 1 by omega, hstep.1, Finset.sum_range_succ, mul_add]
        have hm_z := (mem_zone3_iff _ _).1 (hall m)
        have hu1 : 1 ≤ detU γ hγ0 hγ_hi q u₀ v₀ (k + m) :=
          le_of_lt (lt_trans ht.1 (lt_trans hm_z.2.2.1 hm_z.1))
        have hden : 1 + (detL γ hγ0 hγ_hi q u₀ v₀ (k + m) false : ℝ) =
            ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m := by
          rw [hL m]; push_cast; ring
        rw [hden]
        have hpos_d : 0 < ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m := by positivity
        have hterm : (q : ℝ) *
            ((1 : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m)) ≤
            ((q : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m)) *
              detU γ hγ0 hγ_hi q u₀ v₀ (k + m) := by
          have hlhs : (q : ℝ) *
              ((1 : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m)) =
              ((q : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k false : ℕ) : ℝ) + m)) * 1 := by ring
          rw [hlhs]
          exact mul_le_mul_of_nonneg_left hu1 (by positivity)
        linarith
    obtain ⟨m, hm⟩ := exists_shifted_harmonic_gt (1 + detL γ hγ0 hγ_hi q u₀ v₀ k false)
      (by omega) ((detU γ hγ0 hγ_hi q u₀ v₀ k - 1) / (q : ℝ))
    have hsm : detU γ hγ0 hγ_hi q u₀ v₀ (k + m) < 1 := by
      have hm' := (div_lt_iff₀ hq0).1 hm
      linarith [hub m]
    have hm_z := (mem_zone3_iff _ _).1 (hall m)
    linarith [lt_trans ht.1 (lt_trans hm_z.2.2.1 hm_z.1)]
  classical
  let m := Nat.find hex
  have hm_spec : (detU γ hγ0 hγ_hi q u₀ v₀ (k + m),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + m)) ∉ zone3 γ := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm_spec (by simpa [h0] using hk)
  have hm_prev : (detU γ hγ0 hγ_hi q u₀ v₀ (k + (m - 1)),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + (m - 1))) ∈ zone3 γ :=
    not_not.1 (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))
  have hstep := det_step_zone3 hγ_lo hγ_hi hq0 hq_frac hm_prev
    (hinv (k + (m - 1))).2.1 (hinv (k + (m - 1))).2.2
  have hidx : k + (m - 1) + 1 = k + m := by omega
  rw [hidx] at hstep
  rcases hstep.2.2.1 with h3 | h4
  · exact absurd h3 hm_spec
  · exact ⟨k + m, by omega, h4⟩

/-- Exit from `zone4` into `zone1`. -/
private lemma det_exit_zone4 {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq_quarter : (q : ℝ) < 1 / 4)
    (hq_sub : (q : ℝ) < γ - 1 / 2) (hq_half : (q : ℝ) < γ / 2 - 1 / 4)
    (hq_frac : (q : ℝ) < (2 * γ - 1) / (3 - 2 * γ))
    {u₀ v₀ : ℝ} (hz0 : (u₀, v₀) ∈ zone1 γ)
    (hu0 : u₀ ∈ counterexDenseSet γ) (hv0 : v₀ ∉ counterexDenseSet γ)
    {k : ℕ}
    (hk : (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈
      zone4 γ) :
    ∃ l > k, (detU γ (by linarith) hγ_hi q u₀ v₀ l, detV γ (by linarith) hγ_hi q u₀ v₀ l) ∈
      zone1 γ := by
  have hγ0 : 0 ≤ γ := by linarith
  have hinv := det_orbit_invariant hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac hz0 hu0 hv0
  have hex : ∃ m : ℕ, (detU γ hγ0 hγ_hi q u₀ v₀ (k + m),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + m)) ∉ zone4 γ := by
    by_contra hall
    push Not at hall
    have hL : ∀ j : ℕ, detL γ hγ0 hγ_hi q u₀ v₀ (k + j) true =
        detL γ hγ0 hγ_hi q u₀ v₀ k true + j :=
      detL_add_of_action_eq hγ0 hγ_hi fun j ↦ by
        have hmem := hall (j + 1)
        rw [show k + (j + 1) = k + j + 1 by omega, detU_def, detV_def] at hmem
        exact counterexAction_eq_true (Or.inr hmem)
    have h1m : 0 < 1 - γ := by linarith
    have hc_pos : 0 < (q : ℝ) / (2 * (1 - γ)) := by positivity
    have hlb : ∀ m : ℕ, detV γ hγ0 hγ_hi q u₀ v₀ k +
        ((q : ℝ) / (2 * (1 - γ))) *
          ∑ j ∈ Finset.range m, (1 : ℝ) / ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) + j) ≤
        detV γ hγ0 hγ_hi q u₀ v₀ (k + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := det_step_zone4 hγ_lo hγ_hi hq0 hq_half (hall m) (hinv (k + m)).2.1
          (hinv (k + m)).2.2
        rw [show k + (m + 1) = (k + m) + 1 by omega, hstep.2.1, Finset.sum_range_succ, mul_add]
        have hm_z := (mem_zone4_iff _ _).1 (hall m)
        have hgap : 1 / (2 * (1 - γ)) ≤ 1 / (1 - γ) - detV γ hγ0 hγ_hi q u₀ v₀ (k + m) := by
          have : 1 / (1 - γ) - 1 / (2 * (1 - γ)) = 1 / (2 * (1 - γ)) := by
            field_simp [h1m.ne']; ring
          linarith [hm_z.2.2.2]
        have hden : 1 + (detL γ hγ0 hγ_hi q u₀ v₀ (k + m) true : ℝ) =
            ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m := by
          rw [hL m]; push_cast; ring
        rw [hden]
        have hpos_d : 0 < ((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m := by positivity
        have hterm : ((q : ℝ) / (2 * (1 - γ))) *
            ((1 : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m)) ≤
            ((q : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m)) *
              (1 / (1 - γ) - detV γ hγ0 hγ_hi q u₀ v₀ (k + m)) := by
          have hlhs : ((q : ℝ) / (2 * (1 - γ))) *
              ((1 : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m)) =
              ((q : ℝ) / (((1 + detL γ hγ0 hγ_hi q u₀ v₀ k true : ℕ) : ℝ) + m)) *
                (1 / (2 * (1 - γ))) := by ring
          rw [hlhs]
          exact mul_le_mul_of_nonneg_left hgap (by positivity)
        linarith
    obtain ⟨m, hm⟩ := exists_shifted_harmonic_gt (1 + detL γ hγ0 hγ_hi q u₀ v₀ k true)
      (by omega) ((1 / (2 * (1 - γ)) - detV γ hγ0 hγ_hi q u₀ v₀ k) /
        ((q : ℝ) / (2 * (1 - γ))))
    have hbig : 1 / (2 * (1 - γ)) < detV γ hγ0 hγ_hi q u₀ v₀ (k + m) := by
      have hm' := (div_lt_iff₀ hc_pos).1 hm
      linarith [hlb m]
    have hm_z := (mem_zone4_iff _ _).1 (hall m)
    linarith [hm_z.2.2.2]
  classical
  let m := Nat.find hex
  have hm_spec : (detU γ hγ0 hγ_hi q u₀ v₀ (k + m),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + m)) ∉ zone4 γ := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm_spec (by simpa [h0] using hk)
  have hm_prev : (detU γ hγ0 hγ_hi q u₀ v₀ (k + (m - 1)),
      detV γ hγ0 hγ_hi q u₀ v₀ (k + (m - 1))) ∈ zone4 γ :=
    not_not.1 (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))
  have hstep := det_step_zone4 hγ_lo hγ_hi hq0 hq_half hm_prev
    (hinv (k + (m - 1))).2.1 (hinv (k + (m - 1))).2.2
  have hidx : k + (m - 1) + 1 = k + m := by omega
  rw [hidx] at hstep
  rcases hstep.2.2.1 with h4 | h1
  · exact absurd h4 hm_spec
  · exact ⟨k + m, by omega, h1⟩

/-- The deterministic orbit visits `zone1` and `zone2` (hence also `Z₁ ∪ Z₄`, `Z₂ ∪ Z₃`,
`Z₁ ∪ Z₃`, and `Z₂ ∪ Z₄`) infinitely often. -/
theorem det_orbit_visits_zones_frequently {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq_quarter : (q : ℝ) < 1 / 4)
    (hq_sub : (q : ℝ) < γ - 1 / 2) (hq_half : (q : ℝ) < γ / 2 - 1 / 4)
    (hq_frac : (q : ℝ) < (2 * γ - 1) / (3 - 2 * γ))
    {u₀ v₀ : ℝ} (hz0 : (u₀, v₀) ∈ zone1 γ)
    (hu0 : u₀ ∈ counterexDenseSet γ) (hv0 : v₀ ∉ counterexDenseSet γ) :
    (∀ N : ℕ, ∃ k ≥ N,
      (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈ zone1 γ) ∧
    (∀ N : ℕ, ∃ k ≥ N,
      (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈ zone2 γ) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hinv := det_orbit_invariant hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac hz0 hu0 hv0
  have h1 : ∀ N : ℕ, ∃ k ≥ N,
      (detU γ hγ0 hγ_hi q u₀ v₀ k, detV γ hγ0 hγ_hi q u₀ v₀ k) ∈ zone1 γ := by
    intro N
    rcases (hinv N).1 with ((h1 | h2) | h3) | h4
    · exact ⟨N, le_rfl, h1⟩
    · obtain ⟨k3, hk3, hz3⟩ := det_exit_zone2 hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac
        hz0 hu0 hv0 h2
      obtain ⟨k4, hk4, hz4⟩ := det_exit_zone3 hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac
        hz0 hu0 hv0 hz3
      obtain ⟨k1, hk1, hz1⟩ := det_exit_zone4 hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac
        hz0 hu0 hv0 hz4
      exact ⟨k1, by omega, hz1⟩
    · obtain ⟨k4, hk4, hz4⟩ := det_exit_zone3 hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac
        hz0 hu0 hv0 h3
      obtain ⟨k1, hk1, hz1⟩ := det_exit_zone4 hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac
        hz0 hu0 hv0 hz4
      exact ⟨k1, by omega, hz1⟩
    · obtain ⟨k1, hk1, hz1⟩ := det_exit_zone4 hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac
        hz0 hu0 hv0 h4
      exact ⟨k1, by omega, hz1⟩
  refine ⟨h1, fun N ↦ ?_⟩
  obtain ⟨k1, hk1, hz1⟩ := h1 N
  obtain ⟨k2, hk2, hz2⟩ := det_exit_zone1 hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac
    hz0 hu0 hv0 hz1
  exact ⟨k2, by omega, hz2⟩

/-- General Step 3 helper: for any infinite predicate `p : ℕ → Prop` and constant `q > 0`, the
sequence `k ↦ if p k then q / (1 + #{i ≤ k | p i}) else 0` is not summable, while its square is
summable. -/
private lemma step3_harmonic_and_sq {p : ℕ → Prop} [DecidablePred p]
    (hinf : {k : ℕ | p k}.Infinite) {q : ℝ} (hq : 0 < q) :
    ¬ Summable (fun k : ℕ ↦
        if p k then q / (1 + ((∑ i ∈ Finset.range (k + 1), if p i then 1 else 0 : ℕ) : ℝ))
        else 0) ∧
    Summable (fun k : ℕ ↦
        (if p k then q / (1 + ((∑ i ∈ Finset.range (k + 1), if p i then 1 else 0 : ℕ) : ℝ))
        else 0) ^ 2) := by
  let f : ℕ → ℝ := fun k ↦
    if p k then q / (1 + ((∑ i ∈ Finset.range (k + 1), if p i then 1 else 0 : ℕ) : ℝ)) else 0
  let e : ℕ → ℕ := Nat.nth p
  have he_inj : Function.Injective e := (Nat.nth_strictMono hinf).injective
  have he_mem : ∀ m : ℕ, p (e m) := fun m ↦ Nat.nth_mem_of_infinite hinf m
  have hcount : ∀ m : ℕ, (∑ i ∈ Finset.range (e m + 1), if p i then 1 else 0) = m + 1 := by
    intro m
    have hc : Nat.count p (e m) = m := Nat.count_nth_of_infinite hinf m
    have hsum : (∑ i ∈ Finset.range (e m), if p i then 1 else 0) = Nat.count p (e m) := by
      rw [Nat.count_eq_card_filter_range, Finset.sum_boole]
      simp
    rw [Finset.sum_range_succ, hsum, hc, ite_eq_left_iff.mpr fun h ↦ absurd (he_mem m) h]
  have hfe : ∀ m : ℕ, f (e m) = q / ((m : ℝ) + 2) := fun m ↦ by
    simp only [f, ite_eq_left_iff.mpr fun h ↦ absurd (he_mem m) h, hcount m]
    push_cast
    ring
  constructor
  · intro hsum
    have h1 : Summable (fun m : ℕ ↦ q / ((m : ℝ) + 2)) :=
      (hsum.comp_injective he_inj).congr hfe
    have h2 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) := by
      refine (h1.mul_left q⁻¹).congr fun m ↦ ?_
      field_simp [hq.ne']
    have h3 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
      (summable_nat_add_iff 2).1 (by simpa only [Nat.cast_add, Nat.cast_ofNat] using h2)
    exact Real.not_summable_one_div_natCast h3
  · have hsupp : ∀ k ∉ Set.range e, (f k) ^ 2 = 0 := by
      intro k hk
      have hnp : ¬ p k := fun hpk ↦ hk ⟨Nat.count p k, Nat.nth_count hpk⟩
      simp [f, hnp]
    rw [← he_inj.summable_iff hsupp]
    have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    have hshift : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2) ^ 2) :=
      ((summable_nat_add_iff 2).2 hbase).congr fun m ↦ by push_cast; rfl
    refine (hshift.mul_left (q ^ 2)).congr fun m ↦ ?_
    simp only [Function.comp_apply, hfe m]
    field_simp [show (m : ℝ) + 2 ≠ 0 by positivity]

end ZonesAndOrbit

/-! ### Deterministic episode laws in `counterexMDP` -/

section DeterministicLaw

private lemma stepDistFrom_counterexMDP (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (z : StateAction Unit (fun _ ↦ Bool)) (b : Bool) :
    (counterexMDP γ hγ0 hγ1).stepDistFrom z (counterexPi b) =
      Measure.dirac (⟨(), b⟩, if z.2 then (1 : ℝ) else 0) := by
  ext s hs
  rw [(counterexMDP γ hγ0 hγ1).stepDistFrom_apply z (counterexPi b) hs,
    Measure.dirac_apply' _ hs, Fintype.sum_sigma, Fintype.sum_unique]
  have hterm : ∀ a : Bool,
      (counterexMDP γ hγ0 hγ1).P z () * counterexPi b () a *
        (counterexMDP γ hγ0 hγ1).S z () ((fun r : ℝ ↦ (⟨(), a⟩, r)) ⁻¹' s) =
      if a = b then s.indicator 1 (⟨(), b⟩, if z.2 then (1 : ℝ) else 0) else 0 := fun a ↦ by
    by_cases hab : a = b
    · subst hab
      have hpre : MeasurableSet ((fun r : ℝ ↦ (⟨(), a⟩, r)) ⁻¹' s) :=
        hs.preimage (measurable_const.prodMk measurable_id)
      simp only [counterexMDP_P, counterexPi_apply, PMF.pure_apply_self, mul_one, one_mul,
        counterexMDP_S, Measure.dirac_apply' _ hpre, ↓reduceIte]
      rfl
    · simp [hab]
  simp_rw [hterm, Fintype.sum_bool]
  cases b <;> simp

private lemma episodeLawFromInit_counterexMDP_map_eval (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (a₀ b : Bool) (t : ℕ) :
    ((counterexMDP γ hγ0 hγ1).episodeLawFromInit (PMF.pure ⟨(), a₀⟩) (counterexPi b)).map
      (fun w : EpisodePath Unit (fun _ ↦ Bool) ↦ w t) =
      Measure.dirac (counterexDetPath a₀ b t) := by
  have _ : IsMarkovKernel ((counterexMDP γ hγ0 hγ1).smStepKernel (counterexPi b)) :=
    (counterexMDP γ hγ0 hγ1).isMarkovKernel_smStepKernel (counterexPi b)
  rw [FiniteMDP.episodeLawFromInit_def, initFromPMF_pure]
  induction t with
  | zero =>
    rw [markovChainLaw_map_eval_zero, counterexDetPath_zero]
  | succ t ih =>
    rw [markovChainLaw_map_eval_succ, ih, Measure.dirac_bind (Kernel.measurable _),
      FiniteMDP.smStepKernel_apply, stepDistFrom_counterexMDP]
    cases t with
    | zero =>
      simp [counterexDetPath_zero, counterexDetPath_one]
    | succ n =>
      cases n <;> simp [counterexDetPath_one, counterexDetPath_succ_succ]

/-- The singleton `{w₀}` in `EpisodePath Unit (fun _ ↦ Bool)` is measurable. -/
private lemma measurableSet_singleton_episodePath (w₀ : EpisodePath Unit (fun _ ↦ Bool)) :
    MeasurableSet ({w₀} : Set (EpisodePath Unit (fun _ ↦ Bool))) := by
  have _ : DiscreteMeasurableSpace (StateAction Unit (fun _ ↦ Bool)) :=
    discreteMeasurableSpace_stateAction
  have heq : ({w₀} : Set (EpisodePath Unit (fun _ ↦ Bool))) =
      ⋂ t : ℕ, (fun w : EpisodePath Unit (fun _ ↦ Bool) ↦ w t) ⁻¹' {w₀ t} := by
    ext w
    simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun t ↦
    (measurableSet_singleton (w₀ t)).preimage (measurable_pi_apply t)

/-- In `counterexMDP`, the episode law starting from `PMF.pure ⟨(), a₀⟩` under `counterexPi b`
assigns mass `1` to the unique deterministic path `counterexDetPath a₀ b`. -/
theorem episodeLawFromInit_counterexMDP_singleton (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (a₀ b : Bool) :
    (counterexMDP γ hγ0 hγ1).episodeLawFromInit (PMF.pure ⟨(), a₀⟩) (counterexPi b)
      {counterexDetPath a₀ b} = 1 := by
  have _ : IsProbabilityMeasure
      ((counterexMDP γ hγ0 hγ1).episodeLawFromInit (PMF.pure ⟨(), a₀⟩) (counterexPi b)) :=
    (counterexMDP γ hγ0 hγ1).isProbabilityMeasure_episodeLawFromInit _ _
  have _ : DiscreteMeasurableSpace (StateAction Unit (fun _ ↦ Bool)) :=
    discreteMeasurableSpace_stateAction
  have hae : ∀ᵐ w ∂((counterexMDP γ hγ0 hγ1).episodeLawFromInit
      (PMF.pure ⟨(), a₀⟩) (counterexPi b)), w = counterexDetPath a₀ b := by
    have hall : ∀ᵐ w ∂((counterexMDP γ hγ0 hγ1).episodeLawFromInit
        (PMF.pure ⟨(), a₀⟩) (counterexPi b)), ∀ t : ℕ, w t = counterexDetPath a₀ b t := by
      rw [ae_all_iff]
      intro t
      have hmeas : MeasurableSet
          ({counterexDetPath a₀ b t} : Set (EpisodeStep Unit (fun _ ↦ Bool))) :=
        measurableSet_singleton _
      have h1 : (counterexMDP γ hγ0 hγ1).episodeLawFromInit (PMF.pure ⟨(), a₀⟩) (counterexPi b)
          ((fun w : EpisodePath Unit (fun _ ↦ Bool) ↦ w t) ⁻¹' {counterexDetPath a₀ b t}) = 1 := by
        rw [← Measure.map_apply (measurable_pi_apply t) hmeas,
          episodeLawFromInit_counterexMDP_map_eval γ hγ0 hγ1 a₀ b t,
          Measure.dirac_apply' _ hmeas]
        simp
      rw [ae_iff]
      have hcompl : {w : EpisodePath Unit (fun _ ↦ Bool) | ¬ w t = counterexDetPath a₀ b t} =
          ((fun w : EpisodePath Unit (fun _ ↦ Bool) ↦ w t) ⁻¹' {counterexDetPath a₀ b t})ᶜ := rfl
      rw [hcompl, prob_compl_eq_one_sub (hmeas.preimage (measurable_pi_apply t)), h1, tsub_self]
    exact hall.mono fun w hw ↦ funext hw
  have hzero : (counterexMDP γ hγ0 hγ1).episodeLawFromInit (PMF.pure ⟨(), a₀⟩) (counterexPi b)
      ({counterexDetPath a₀ b} : Set (EpisodePath Unit (fun _ ↦ Bool)))ᶜ = 0 := by
    rw [ae_iff] at hae
    exact hae
  have hadd := measure_add_measure_compl
    (μ := (counterexMDP γ hγ0 hγ1).episodeLawFromInit (PMF.pure ⟨(), a₀⟩) (counterexPi b))
    (measurableSet_singleton_episodePath (counterexDetPath a₀ b))
  rw [hzero, add_zero, measure_univ] at hadd
  exact hadd

end DeterministicLaw

/-! ### Stochastic Algorithm 1 realization and Proposition 4 -/

section Proposition4

private def counterexDefaultEp : EpisodePath Unit (fun _ ↦ Bool) :=
  fun _ ↦ (⟨(), false⟩, 0)

private def counterexExtend (n : ℕ)
    (u : (i : Finset.Iic n) → EpisodePath Unit (fun _ ↦ Bool)) :
    ℕ → EpisodePath Unit (fun _ ↦ Bool) :=
  fun i ↦ if hi : i ≤ n then u ⟨i, Finset.mem_Iic.2 hi⟩ else counterexDefaultEp

private lemma measurable_counterexExtend (n : ℕ) :
    Measurable (counterexExtend n) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  dsimp only [counterexExtend]
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceDIte]
    exact measurable_pi_apply (⟨i, Finset.mem_Iic.2 hi⟩ : Finset.Iic n)
  · simp only [hi, ↓reduceDIte]
    exact measurable_const

/-- Stochastic Algorithm 1 state sequence on `ℕ → EpisodePath Unit (fun _ ↦ Bool)`. -/
private def stochCounterexState (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) :
    ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → CounterexState
  | 0, _ => ⟨fun z ↦ if z.2 then v₀ else u₀, 0, 0⟩
  | k + 1, ω => (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).update γ hγ0 hγ1 q (ω k)

private lemma stochCounterexState_congr (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) :
    ∀ {k : ℕ} {ω₁ ω₂ : ℕ → EpisodePath Unit (fun _ ↦ Bool)},
      (∀ i < k, ω₁ i = ω₂ i) →
      stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω₁ = stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω₂
  | 0, _, _, _ => rfl
  | k + 1, ω₁, ω₂, h => by
    have hprev := stochCounterexState_congr γ hγ0 hγ1 q u₀ v₀
      (k := k) fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hk : ω₁ k = ω₂ k := h k (Nat.lt_succ_self k)
    simp only [stochCounterexState, hprev, hk]

private lemma stochCounterexState_eq_det (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ)
    {ω : ℕ → EpisodePath Unit (fun _ ↦ Bool)} :
    ∀ {k : ℕ}, (∀ i < k, ω i = detCounterexEp γ hγ0 hγ1 q u₀ v₀ i) →
      stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω = detCounterexState γ hγ0 hγ1 q u₀ v₀ k
  | 0, _ => by
    simp [stochCounterexState, detCounterexState_zero]
  | k + 1, h => by
    have hprev := stochCounterexState_eq_det γ hγ0 hγ1 q u₀ v₀
      (k := k) fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hk : ω k = detCounterexEp γ hγ0 hγ1 q u₀ v₀ k := h k (Nat.lt_succ_self k)
    simp only [stochCounterexState, detCounterexState_succ, detCounterexEp_def, hprev, hk]

private lemma measurable_stochCounterexState (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ)
    (u₀ v₀ : ℝ) :
    ∀ k : ℕ,
      (∀ z, Measurable[pastFiltration (fun i (ω : ℕ → EpisodePath Unit (fun _ ↦ Bool)) ↦ ω i)
          (fun i ↦ measurable_pi_apply i) k]
        (fun ω ↦ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).Q z)) ∧
      Measurable[pastFiltration (fun i (ω : ℕ → EpisodePath Unit (fun _ ↦ Bool)) ↦ ω i)
          (fun i ↦ measurable_pi_apply i) k]
        (fun ω ↦ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).prevL0) ∧
      Measurable[pastFiltration (fun i (ω : ℕ → EpisodePath Unit (fun _ ↦ Bool)) ↦ ω i)
          (fun i ↦ measurable_pi_apply i) k]
        (fun ω ↦ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).prevL1) := by
  let ep : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → EpisodePath Unit (fun _ ↦ Bool) :=
    fun i ω ↦ ω i
  let h : ∀ i, Measurable (ep i) := fun i ↦ measurable_pi_apply i
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ ↦ measurable_const, measurable_const, measurable_const⟩
  | succ k ih =>
    rcases ih with ⟨hQ, hL0, hL1⟩
    have hact : Measurable[pastFiltration ep h k]
        (fun ω ↦ counterexAction γ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).Q) :=
      measurable_counterexAction_comp γ hQ
    have hcnt : ∀ a : Bool, Measurable[pastFiltration ep h k]
        (fun ω ↦ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).countAt γ a) := fun a ↦ by
      let : MeasurableSpace (ℕ → EpisodePath Unit (fun _ ↦ Bool)) := pastFiltration ep h k
      cases a with
      | false =>
        simp_rw [CounterexState.countAt_false]
        have hact0 : MeasurableSet
            {ω | counterexAction γ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).Q = false} :=
          hact (measurableSet_singleton false)
        exact hL0.add (Measurable.ite hact0 measurable_const measurable_const)
      | true =>
        simp_rw [CounterexState.countAt_true]
        have hact1 : MeasurableSet
            {ω | counterexAction γ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).Q = true} :=
          hact (measurableSet_singleton true)
        exact hL1.add (Measurable.ite hact1 measurable_const measurable_const)
    have hmono := (pastFiltration ep h).mono (Nat.le_succ k)
    refine ⟨fun z ↦ ?_, ?_, ?_⟩
    · let : MeasurableSpace (ℕ → EpisodePath Unit (fun _ ↦ Bool)) := pastFiltration ep h (k + 1)
      have hα_k : Measurable (fun ω ↦
          (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).stepSize γ q z) := by
        have hact' : Measurable (fun ω ↦
            counterexAction γ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).Q) :=
          hact.mono hmono le_rfl
        have hcnt' : Measurable (fun ω ↦
            ((stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).countAt γ z.2 : ℝ)) :=
          measurable_from_top.comp ((hcnt z.2).mono hmono le_rfl)
        have heq_set : MeasurableSet {ω | z.2 =
            counterexAction γ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).Q} := by
          have : {ω | z.2 = counterexAction γ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).Q} =
              (fun ω ↦ counterexAction γ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).Q) ⁻¹'
                {z.2} := by
            ext ω; simp [eq_comm]
          rw [this]
          exact hact' (measurableSet_singleton z.2)
        simp_rw [CounterexState.stepSize_apply]
        exact Measurable.ite heq_set (measurable_const.div (measurable_const.add hcnt'))
          measurable_const
      have hind_k : Measurable (fun (ω : ℕ → EpisodePath Unit (fun _ ↦ Bool)) ↦
          if firstVisitTime z (ω k) ≠ ⊤ then (1 : ℝ) else 0) :=
        Measurable.ite
          (infoSigma_le_pastFiltration_succ ep h k z _
            (measurableSet_firstVisitTime_ne_top_infoSigma ep h k z))
          measurable_const measurable_const
      have hG_k : Measurable (fun (ω : ℕ → EpisodePath Unit (fun _ ↦ Bool)) ↦
          (counterexMDP γ hγ0 hγ1).firstVisitReturn z (ω k)) :=
        ((counterexMDP γ hγ0 hγ1).stronglyMeasurable_firstVisitReturn_pastFiltration_succ
          ep h k z).measurable
      have hQ_k : Measurable (fun ω ↦ (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).Q z) :=
        (hQ z).mono hmono le_rfl
      have hlam : Measurable (fun (ω : ℕ → EpisodePath Unit (fun _ ↦ Bool)) ↦
          (stochCounterexState γ hγ0 hγ1 q u₀ v₀ k ω).stepSize γ q z *
            (if firstVisitTime z (ω k) ≠ ⊤ then (1 : ℝ) else 0)) :=
        hα_k.mul hind_k
      simp_rw [stochCounterexState, CounterexState.update_Q]
      exact ((measurable_const.sub hlam).mul hQ_k).add (hlam.mul hG_k)
    · simp_rw [stochCounterexState, CounterexState.update_prevL0]
      exact (hcnt false).mono hmono le_rfl
    · simp_rw [stochCounterexState, CounterexState.update_prevL1]
      exact (hcnt true).mono hmono le_rfl

/-- Proposition 4 and Remark 13: for every discount factor
`γ ∈ (1/2, 1)` (rational or irrational), on the single-state two-action MDP `counterexMDP γ`,
there exists a genuine Algorithm 1 execution with `ε_k ≡ 0` satisfying every measurability,
conditional-episode-law, step-size-bound, and Robbins–Monro condition (`\eqref{cqdev}`) almost
surely, for which the value sequence `V_{\hat\pi^k}(())` almost surely has no limit. -/
theorem exists_counterexample_generalAlgorithm_of_gt_half
    {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1) :
    let M := counterexMDP γ (by linarith) hγ_hi
    ∃ (μ : Measure (ℕ → EpisodePath Unit (fun _ ↦ Bool)))
      (q0 : StateAction Unit (fun _ ↦ Bool) → ℝ)
      (qHat : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) →
        StateAction Unit (fun _ ↦ Bool) → ℝ)
      (ε : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → Unit → ℝ)
      (ν : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) →
        PMF (StateAction Unit (fun _ ↦ Bool)))
      (α : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) →
        StateAction Unit (fun _ ↦ Bool) → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ ω, qHat 0 ω = q0) ∧
      (∀ k ω x, ε k ω x = 0) ∧
      (∀ k x, Measurable[pastFiltration (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i) k]
        (fun ω ↦ ε k ω x)) ∧
      (∀ k ω x, ε k ω x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k z, Measurable[pastFiltration (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i) k]
        (fun ω ↦ ν k ω z)) ∧
      (∀ k z, Measurable[infoSigma (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i) k z]
        (fun ω ↦ α k ω z)) ∧
      (∀ k ω z, α k ω z ∈ Set.Icc (0 : ℝ) 1) ∧
      M.HasCondEpisodeLaw μ (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i) ν
        (fun k ω ↦ epsGreedyPolicy (ε k ω) (qHat k ω)) ∧
      (∀ k ω z,
        qHat (k + 1) ω z =
          (1 - α k ω z * (if firstVisitTime z (ω k) ≠ ⊤ then (1 : ℝ) else 0)) *
              qHat k ω z +
            α k ω z * (if firstVisitTime z (ω k) ≠ ⊤ then (1 : ℝ) else 0) *
              M.firstVisitReturn z (ω k)) ∧
      (∀ᵐ ω ∂μ, ∀ x, Tendsto (fun k ↦ ε k ω x) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, ∀ z,
        ¬ Summable (fun k ↦ α k ω z * (if firstVisitTime z (ω k) ≠ ⊤ then (1 : ℝ) else 0))) ∧
      (∀ᵐ ω ∂μ, ∀ z,
        Summable (fun k ↦
          (α k ω z * (if firstVisitTime z (ω k) ≠ ⊤ then (1 : ℝ) else 0)) ^ 2)) ∧
      (∀ᵐ ω ∂μ, ¬ ∃ L : ℝ,
        Tendsto (fun k ↦ M.valueSM (epsGreedyPolicy (ε k ω) (qHat k ω)) ())
          atTop (𝓝 L)) := by
  have hγ0 : 0 ≤ γ := by linarith
  let M := counterexMDP γ hγ0 hγ_hi
  obtain ⟨u₀, v₀, hz0, hu0, hv0⟩ := exists_init_mem_zone1 hγ_lo hγ_hi
  obtain ⟨q, hq0, hq_quarter, hq_sub, hq_half, hq_frac⟩ := exists_rat_step_const hγ_lo hγ_hi
  let ep : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → EpisodePath Unit (fun _ ↦ Bool) :=
    fun i ω ↦ ω i
  let h : ∀ i, Measurable (ep i) := fun i ↦ measurable_pi_apply i
  let q0 : StateAction Unit (fun _ ↦ Bool) → ℝ := fun z ↦ if z.2 then v₀ else u₀
  let st : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → CounterexState :=
    stochCounterexState γ hγ0 hγ_hi q u₀ v₀
  let qHat : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) →
      StateAction Unit (fun _ ↦ Bool) → ℝ := fun k ω ↦ (st k ω).Q
  let ε : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → Unit → ℝ := fun _ _ _ ↦ 0
  let ν : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) →
      PMF (StateAction Unit (fun _ ↦ Bool)) :=
    fun k ω ↦ PMF.pure ⟨(), counterexAction γ (qHat k ω)⟩
  let α : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) →
      StateAction Unit (fun _ ↦ Bool) → ℝ :=
    fun k ω z ↦ (st k ω).stepSize γ q z
  have hst_meas := measurable_stochCounterexState γ hγ0 hγ_hi q u₀ v₀
  have hact_meas : ∀ k, Measurable[pastFiltration ep h k]
      (fun ω ↦ counterexAction γ (qHat k ω)) := fun k ↦
    measurable_counterexAction_comp γ (hst_meas k).1
  have hν_meas : ∀ k z, Measurable[pastFiltration ep h k] (fun ω ↦ ν k ω z) := fun k z ↦ by
    let : MeasurableSpace (ℕ → EpisodePath Unit (fun _ ↦ Bool)) := pastFiltration ep h k
    have hfn : (fun ω ↦ ν k ω z) =
        fun ω ↦ if z = ⟨(), counterexAction γ (qHat k ω)⟩ then (1 : ℝ≥0∞) else 0 := by
      funext ω
      simp [ν, PMF.pure_apply]
    rw [hfn]
    have hset : MeasurableSet {ω | z = ⟨(), counterexAction γ (qHat k ω)⟩} := by
      rcases z with ⟨⟨⟩, a⟩
      have : {ω | (⟨(), a⟩ : StateAction Unit (fun _ ↦ Bool)) =
          ⟨(), counterexAction γ (qHat k ω)⟩} =
          (fun ω ↦ counterexAction γ (qHat k ω)) ⁻¹' {a} := by
        ext ω; simp [eq_comm]
      rw [this]
      exact hact_meas k (measurableSet_singleton a)
    exact Measurable.ite hset measurable_const measurable_const
  have hα_past : ∀ k z, Measurable[pastFiltration ep h k] (fun ω ↦ α k ω z) := fun k z ↦ by
    let : MeasurableSpace (ℕ → EpisodePath Unit (fun _ ↦ Bool)) := pastFiltration ep h k
    have hcnt : Measurable (fun ω ↦ ((st k ω).countAt γ z.2 : ℝ)) := by
      refine measurable_from_top.comp ?_
      cases z.2 with
      | false =>
        simp_rw [CounterexState.countAt_false]
        have hact0 : MeasurableSet {ω | counterexAction γ (qHat k ω) = false} :=
          hact_meas k (measurableSet_singleton false)
        exact (hst_meas k).2.1.add (Measurable.ite hact0 measurable_const measurable_const)
      | true =>
        simp_rw [CounterexState.countAt_true]
        have hact1 : MeasurableSet {ω | counterexAction γ (qHat k ω) = true} :=
          hact_meas k (measurableSet_singleton true)
        exact (hst_meas k).2.2.add (Measurable.ite hact1 measurable_const measurable_const)
    have hset : MeasurableSet {ω | z.2 = counterexAction γ (qHat k ω)} := by
      have : {ω | z.2 = counterexAction γ (qHat k ω)} =
          (fun ω ↦ counterexAction γ (qHat k ω)) ⁻¹' {z.2} := by
        ext ω; simp [eq_comm]
      rw [this]
      exact hact_meas k (measurableSet_singleton z.2)
    simp_rw [α, CounterexState.stepSize_apply]
    exact Measurable.ite hset (measurable_const.div (measurable_const.add hcnt)) measurable_const
  have hα_meas : ∀ k z, Measurable[infoSigma ep h k z] (fun ω ↦ α k ω z) := fun k z ↦
    (hα_past k z).mono (pastFiltration_le_infoSigma ep h k z) le_rfl
  let ν₀ : PMF (StateAction Unit (fun _ ↦ Bool)) := PMF.pure ⟨(), counterexAction γ q0⟩
  let π₀ : SMPolicy Unit (fun _ ↦ Bool) := epsGreedyPolicy (fun _ ↦ 0) q0
  let νStep : (n : ℕ) → ((i : Finset.Iic n) → EpisodePath Unit (fun _ ↦ Bool)) →
      PMF (StateAction Unit (fun _ ↦ Bool)) :=
    fun n u ↦ ν (n + 1) (counterexExtend n u)
  let πStep : (n : ℕ) → ((i : Finset.Iic n) → EpisodePath Unit (fun _ ↦ Bool)) →
      SMPolicy Unit (fun _ ↦ Bool) :=
    fun n u ↦ epsGreedyPolicy (fun _ ↦ 0) (qHat (n + 1) (counterexExtend n u))
  have hνStep : ∀ n z, Measurable (fun u ↦ νStep n u z) := fun n z ↦
    ((hν_meas (n + 1) z).mono ((pastFiltration ep h).le (n + 1)) le_rfl).comp
      (measurable_counterexExtend n)
  have hπStep : ∀ n x a, Measurable (fun u ↦ πStep n u x a) := fun n x a ↦
    measurable_epsGreedyPolicy_apply (fun _ ↦ measurable_const)
      (fun z ↦ (((hst_meas (n + 1)).1 z).mono ((pastFiltration ep h).le (n + 1)) le_rfl).comp
        (measurable_counterexExtend n)) x a
  let μ := M.multiEpisodeLaw ν₀ π₀ νStep πStep hνStep hπStep
  have hprob : IsProbabilityMeasure μ :=
    M.isProbabilityMeasure_multiEpisodeLaw ν₀ π₀ νStep πStep hνStep hπStep
  have hν_eq : multiEpisodeInit ν₀ νStep = ν := by
    funext k ω
    cases k with
    | zero =>
      rw [multiEpisodeInit_zero]
      rfl
    | succ n =>
      rw [multiEpisodeInit_succ]
      dsimp only [νStep, ν, qHat, st]
      congr 2
      have hst_eq := stochCounterexState_congr γ hγ0 hγ_hi q u₀ v₀ (k := n + 1)
        (ω₁ := counterexExtend n (frestrictLe n ω)) (ω₂ := ω) fun i hi ↦ by
          have hle : i ≤ n := Nat.lt_succ_iff.1 hi
          simp [counterexExtend, hle, frestrictLe]
      rw [hst_eq]
  have hπ_eq : multiEpisodePolicy π₀ πStep = fun k ω ↦ epsGreedyPolicy (ε k ω) (qHat k ω) := by
    funext k ω
    cases k with
    | zero =>
      rw [multiEpisodePolicy_zero]
      rfl
    | succ n =>
      rw [multiEpisodePolicy_succ]
      dsimp only [πStep, ε, qHat, st]
      congr 1
      have hst_eq := stochCounterexState_congr γ hγ0 hγ_hi q u₀ v₀ (k := n + 1)
        (ω₁ := counterexExtend n (frestrictLe n ω)) (ω₂ := ω) fun i hi ↦ by
          have hle : i ≤ n := Nat.lt_succ_iff.1 hi
          simp [counterexExtend, hle, frestrictLe]
      rw [hst_eq]
  have hLaw : M.HasCondEpisodeLaw μ ep h ν (fun k ω ↦ epsGreedyPolicy (ε k ω) (qHat k ω)) := by
    rw [← hν_eq, ← hπ_eq]
    exact M.hasCondEpisodeLaw_multiEpisodeLaw ν₀ π₀ νStep πStep hνStep hπStep
  have hinv := det_orbit_invariant hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half hq_frac hz0 hu0 hv0
  have hfreq := det_orbit_visits_zones_frequently hγ_lo hγ_hi hq0 hq_quarter hq_sub hq_half
    hq_frac hz0 hu0 hv0
  have hpol_det : ∀ k : ℕ,
      epsGreedyPolicy (fun _ ↦ (0 : ℝ)) (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q =
        counterexPi (counterexGreedyAct (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q) := fun k ↦ by
    have hne : detU γ hγ0 hγ_hi q u₀ v₀ k ≠ detV γ hγ0 hγ_hi q u₀ v₀ k := fun h ↦
      (hinv k).2.2 (h ▸ (hinv k).2.1)
    rw [detU_def, detV_def] at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgr : counterexGreedyAct (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q = true :=
        (counterexGreedyAct_eq_true_iff _).2 hlt
      rw [hgr, epsGreedyPolicy_zero_of_lt hlt]
    · have hgr : counterexGreedyAct (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q = false :=
        (counterexGreedyAct_eq_false_iff _).2 hgt.le
      rw [hgr, epsGreedyPolicy_zero_of_gt hgt]
  have hae_det_prefix : ∀ k : ℕ,
      μ {ω | ∀ i < k, ω i = detCounterexEp γ hγ0 hγ_hi q u₀ v₀ i} = 1 := by
    intro k
    induction k with
    | zero =>
      have : {ω : ℕ → EpisodePath Unit (fun _ ↦ Bool) |
          ∀ i < 0, ω i = detCounterexEp γ hγ0 hγ_hi q u₀ v₀ i} = Set.univ := by
        ext ω; simp
      rw [this, measure_univ]
    | succ k ih =>
      let S : Set (ℕ → EpisodePath Unit (fun _ ↦ Bool)) :=
        {ω | ∀ i < k, ω i = detCounterexEp γ hγ0 hγ_hi q u₀ v₀ i}
      have hS_meas : MeasurableSet[pastFiltration ep h k] S := by
        have hSeq : S = ⋂ i ∈ Finset.range k,
            ep i ⁻¹' {detCounterexEp γ hγ0 hγ_hi q u₀ v₀ i} := by
          ext ω; simp [S, ep]
        rw [hSeq]
        refine Finset.measurableSet_biInter (Finset.range k) fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.1 hi
        have hepi : Measurable[pastFiltration ep h k] (ep i) :=
          (comap_measurable (ep i)).mono (epFullSigma_le_pastFiltration_of_lt ep h hik) le_rfl
        exact hepi (measurableSet_singleton_episodePath _)
      have hB_meas : MeasurableSet ({detCounterexEp γ hγ0 hγ_hi q u₀ v₀ k} :
          Set (EpisodePath Unit (fun _ ↦ Bool))) :=
        measurableSet_singleton_episodePath _
      have hset_eq : {ω | ∀ i < k + 1, ω i = detCounterexEp γ hγ0 hγ_hi q u₀ v₀ i} =
          S ∩ ep k ⁻¹' {detCounterexEp γ hγ0 hγ_hi q u₀ v₀ k} := by
        ext ω
        simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          ep]
        constructor
        · intro hall
          exact ⟨fun i hi ↦ hall i (Nat.lt_succ_of_lt hi), hall k (Nat.lt_succ_self k)⟩
        · rintro ⟨hprev, hk⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
          · exact hprev i hlt
          · exact hk
      rw [hset_eq, hLaw.measure_inter_preimage k hS_meas hB_meas]
      have hS_m0 : MeasurableSet S := (pastFiltration ep h).le k _ hS_meas
      have hcongr : ∫⁻ ω in S,
          M.episodeLawFromInit (ν k ω) (epsGreedyPolicy (ε k ω) (qHat k ω))
            {detCounterexEp γ hγ0 hγ_hi q u₀ v₀ k} ∂μ = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂μ := by
        refine setLIntegral_congr_fun hS_m0 fun ω hω ↦ ?_
        have hst_eq : st k ω = detCounterexState γ hγ0 hγ_hi q u₀ v₀ k :=
          stochCounterexState_eq_det γ hγ0 hγ_hi q u₀ v₀ hω
        have hq_eq : qHat k ω = (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q := by
          simp [qHat, hst_eq]
        have hνk : ν k ω = PMF.pure ⟨(), counterexAction γ
            (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q⟩ := by
          simp [ν, hq_eq]
        have hπk : epsGreedyPolicy (ε k ω) (qHat k ω) =
            counterexPi (counterexGreedyAct (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q) := by
          simp only [ε, hq_eq]
          exact hpol_det k
        rw [hνk, hπk, detCounterexEp_def]
        exact episodeLawFromInit_counterexMDP_singleton γ hγ0 hγ_hi _ _
      rw [hcongr, setLIntegral_one, ih]
  have hae_det : ∀ᵐ ω ∂μ, ∀ k : ℕ, ω k = detCounterexEp γ hγ0 hγ_hi q u₀ v₀ k := by
    rw [ae_all_iff]
    intro k
    have h1 := hae_det_prefix (k + 1)
    let T : Set (ℕ → EpisodePath Unit (fun _ ↦ Bool)) :=
      {ω | ∀ i < k + 1, ω i = detCounterexEp γ hγ0 hγ_hi q u₀ v₀ i}
    have hT_meas : MeasurableSet T := by
      have hTeq : T = ⋂ i ∈ Finset.range (k + 1),
          ep i ⁻¹' {detCounterexEp γ hγ0 hγ_hi q u₀ v₀ i} := by
        ext ω; simp [T, ep]
      rw [hTeq]
      exact Finset.measurableSet_biInter (Finset.range (k + 1)) fun i _ ↦
        (measurableSet_singleton_episodePath _).preimage (h i)
    have haeT : ∀ᵐ ω ∂μ, ω ∈ T := by
      rw [ae_iff]
      change μ Tᶜ = 0
      rw [prob_compl_eq_one_sub hT_meas, h1, tsub_self]
    exact haeT.mono fun ω hω ↦ hω k (Nat.lt_succ_self k)
  have hα_mem : ∀ k ω z, α k ω z ∈ Set.Icc (0 : ℝ) 1 := fun k ω z ↦ by
    dsimp only [α]
    rw [CounterexState.stepSize_apply]
    split_ifs
    · refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
      have hnonneg : (0 : ℝ) ≤ ((st k ω).countAt γ z.2 : ℝ) := Nat.cast_nonneg _
      linarith
    · exact ⟨le_rfl, zero_le_one⟩
  have hinf_act : ∀ a : Bool,
      {k : ℕ | counterexAction γ (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q = a}.Infinite := by
    intro a
    rw [Set.infinite_iff_exists_gt]
    intro N
    cases a with
    | false =>
      obtain ⟨k, hk, hz1⟩ := hfreq.1 (N + 1)
      rw [detU_def, detV_def] at hz1
      exact ⟨k, counterexAction_eq_false (Or.inl hz1), by omega⟩
    | true =>
      obtain ⟨k, hk, hz2⟩ := hfreq.2 (N + 1)
      rw [detU_def, detV_def] at hz2
      exact ⟨k, counterexAction_eq_true (Or.inl hz2), by omega⟩
  have hdet_eff : ∀ (ω : ℕ → EpisodePath Unit (fun _ ↦ Bool)),
      (∀ k, ω k = detCounterexEp γ hγ0 hγ_hi q u₀ v₀ k) →
      ∀ (a : Bool) (k : ℕ),
        α k ω ⟨(), a⟩ * (if firstVisitTime ⟨(), a⟩ (ω k) ≠ ⊤ then (1 : ℝ) else 0) =
          if counterexAction γ (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q = a then
            (q : ℝ) / (1 + ((∑ i ∈ Finset.range (k + 1),
              if counterexAction γ (detCounterexState γ hγ0 hγ_hi q u₀ v₀ i).Q = a then 1 else 0
              : ℕ) : ℝ))
          else 0 := by
    intro ω hω a k
    have hst_eq : st k ω = detCounterexState γ hγ0 hγ_hi q u₀ v₀ k :=
      stochCounterexState_eq_det γ hγ0 hγ_hi q u₀ v₀ fun i _ ↦ hω i
    dsimp only [α]
    rw [CounterexState.stepSize_apply, hst_eq, hω k]
    by_cases ha : counterexAction γ (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q = a
    · have hvis : firstVisitTime ⟨(), a⟩ (detCounterexEp γ hγ0 hγ_hi q u₀ v₀ k) ≠ ⊤ := by
        rw [detCounterexEp_def, ha, firstVisitTime_counterexDetPath_init]
        exact WithTop.coe_ne_top
      simp only [ha, ↓reduceIte]
      split_ifs
      rw [mul_one, ← detL_def, detL_eq_sum]
    · have hne : ¬ a = counterexAction γ (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q := fun h ↦
        ha h.symm
      simp only [ha, hne, ↓reduceIte, zero_mul]
  have hα_div : ∀ᵐ ω ∂μ, ∀ z,
      ¬ Summable (fun k ↦ α k ω z * (if firstVisitTime z (ω k) ≠ ⊤ then (1 : ℝ) else 0)) := by
    refine hae_det.mono fun ω hω z ↦ ?_
    rcases z with ⟨⟨⟩, a⟩
    have hcongr : (fun k ↦ α k ω ⟨(), a⟩ *
        (if firstVisitTime ⟨(), a⟩ (ω k) ≠ ⊤ then (1 : ℝ) else 0)) =
        fun k ↦ if counterexAction γ (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q = a then
          (q : ℝ) / (1 + ((∑ i ∈ Finset.range (k + 1),
            if counterexAction γ (detCounterexState γ hγ0 hγ_hi q u₀ v₀ i).Q = a then 1 else 0
            : ℕ) : ℝ))
        else 0 := funext (hdet_eff ω hω a)
    rw [hcongr]
    exact (step3_harmonic_and_sq (hinf_act a) hq0).1
  have hα_sq : ∀ᵐ ω ∂μ, ∀ z,
      Summable (fun k ↦
        (α k ω z * (if firstVisitTime z (ω k) ≠ ⊤ then (1 : ℝ) else 0)) ^ 2) := by
    refine hae_det.mono fun ω hω z ↦ ?_
    rcases z with ⟨⟨⟩, a⟩
    have hcongr : (fun k ↦ (α k ω ⟨(), a⟩ *
        (if firstVisitTime ⟨(), a⟩ (ω k) ≠ ⊤ then (1 : ℝ) else 0)) ^ 2) =
        fun k ↦ (if counterexAction γ (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q = a then
          (q : ℝ) / (1 + ((∑ i ∈ Finset.range (k + 1),
            if counterexAction γ (detCounterexState γ hγ0 hγ_hi q u₀ v₀ i).Q = a then 1 else 0
            : ℕ) : ℝ))
        else 0) ^ 2 := funext fun k ↦ by rw [hdet_eff ω hω a k]
    rw [hcongr]
    exact (step3_harmonic_and_sq (hinf_act a) hq0).2
  have hno_lim : ∀ᵐ ω ∂μ, ¬ ∃ L : ℝ,
      Tendsto (fun k ↦ M.valueSM (epsGreedyPolicy (ε k ω) (qHat k ω)) ()) atTop (𝓝 L) := by
    refine hae_det.mono fun ω hω ⟨L, hL⟩ ↦ ?_
    have hval : ∀ k : ℕ, M.valueSM (epsGreedyPolicy (ε k ω) (qHat k ω)) () =
        if (detU γ hγ0 hγ_hi q u₀ v₀ k) < (detV γ hγ0 hγ_hi q u₀ v₀ k) then 1 / (1 - γ) else 0 :=
      fun k ↦ by
        have hst_eq : st k ω = detCounterexState γ hγ0 hγ_hi q u₀ v₀ k :=
          stochCounterexState_eq_det γ hγ0 hγ_hi q u₀ v₀ fun i _ ↦ hω i
        have hq_eq : qHat k ω = (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q := by
          simp [qHat, hst_eq]
        rw [show ε k ω = fun _ ↦ (0 : ℝ) from rfl, hq_eq, hpol_det k]
        by_cases hlt : detU γ hγ0 hγ_hi q u₀ v₀ k < detV γ hγ0 hγ_hi q u₀ v₀ k
        · have hlt' : (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q ⟨(), false⟩ <
              (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q ⟨(), true⟩ := by
            rwa [← detU_def, ← detV_def]
          rw [(counterexGreedyAct_eq_true_iff _).2 hlt', ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
          exact valueSM_counterexPi1 γ hγ0 hγ_hi
        · have hle' : (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q ⟨(), true⟩ ≤
              (detCounterexState γ hγ0 hγ_hi q u₀ v₀ k).Q ⟨(), false⟩ := by
            rw [← detU_def, ← detV_def]
            exact not_lt.1 hlt
          rw [(counterexGreedyAct_eq_false_iff _).2 hle',
            ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
          exact valueSM_counterexPi0 γ hγ0 hγ_hi
    have hgap : (0 : ℝ) < 1 / (2 * (1 - γ)) := by
      have : 0 < 1 - γ := by linarith
      positivity
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨N, hN⟩ := hL (1 / (2 * (1 - γ))) hgap
    obtain ⟨k1, hk1, hz1⟩ := hfreq.1 N
    obtain ⟨k2, hk2, hz2⟩ := hfreq.2 N
    have hv1 : M.valueSM (epsGreedyPolicy (ε k1 ω) (qHat k1 ω)) () = 1 / (1 - γ) := by
      have hz1' := (mem_zone1_iff _ _).1 hz1
      rw [hval k1, ite_eq_left_iff.mpr (fun h ↦ absurd hz1'.2.1 h)]
    have hv2 : M.valueSM (epsGreedyPolicy (ε k2 ω) (qHat k2 ω)) () = 0 := by
      have hz2' := (mem_zone2_iff _ _).1 hz2
      rw [hval k2, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hz2'.1.le))]
    have hd1 : dist (1 / (1 - γ)) L < 1 / (2 * (1 - γ)) := hv1 ▸ hN k1 hk1
    have hd2 : dist (0 : ℝ) L < 1 / (2 * (1 - γ)) := hv2 ▸ hN k2 hk2
    rw [Real.dist_eq, abs_lt] at hd1 hd2
    have h1m : 0 < 1 - γ := by linarith
    have hsum_eq : 1 / (2 * (1 - γ)) + 1 / (2 * (1 - γ)) = 1 / (1 - γ) := by
      field_simp [h1m.ne']; ring
    linarith
  exact ⟨μ, q0, qHat, ε, ν, α, hprob, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ measurable_const,
    fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, hν_meas, hα_meas, hα_mem, hLaw,
    fun k ω z ↦ CounterexState.update_Q γ hγ0 hγ_hi q (st k ω) (ω k) z,
    ae_of_all _ fun _ _ ↦ tendsto_const_nhds, hα_div, hα_sq, hno_lim⟩

end Proposition4

end Papers.arxiv_2501_08800
