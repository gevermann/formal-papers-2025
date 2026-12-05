module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2512_17790.Algorithm

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gadget and Vertex Counts

Formalization of gadget-count bounds (`\label{gadget_counts}`, `\label{K_size}`) and
vertex-count bounds (`\label{Sec.vertexcounts}`: `\label{vertex_step}`, `\label{vertex_jump}`,
`\label{vertex_count_thm}`) of Katz, Lian, Malekshahian, and Shapiro (`arXiv:2512.17790`),
together with `erratum_K_size_ineq_counterexample` documenting why `200 * Δ^9 ≤ n` replaces
`20 * Δ^7 ≤ n` in `\label{K_size}`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17790

open SimpleGraph Finset

/-! ### 1. Arithmetic Bounds and Counterexample for Gadget Counts -/

section GadgetCountArithmetic

/-- Explicit counterexample showing `20 * Δ^7 ≤ n` alone does not suffice for the gadget-count
inequality: at `Δ = 2` and `n = 2560`, the lower bound holds while the sum exceeds
`2 * n / alpha Δ`. -/
theorem erratum_K_size_ineq_counterexample :
    let Δ : ℕ := 2; let n : ℕ := 2560
    20 * Δ ^ 7 ≤ n ∧ (2 * (n : ℝ)) / (alpha Δ : ℝ) <
      (n : ℝ) / ((beta Δ : ℝ) - 1) + (n : ℝ) / (alpha Δ : ℝ) + (Nat.log 2 n : ℝ) := by
  refine ⟨by decide, ?_⟩; rw [alpha_def, beta_def]; norm_num
  linarith [show (11 : ℝ) ≤ Nat.log 2 2560 by
    exact_mod_cast Nat.le_log_of_pow_le (by omega) (by decide : 2 ^ 11 ≤ 2560)]

private lemma pow3_lt_two_pow {k : ℕ} (hk : 10 ≤ k) : k ^ 3 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 10 * k ^ 2 ≤ k ^ 3 := by nlinarith
    have h2 : (k + 1) ^ 3 < 2 * k ^ 3 := by nlinarith
    simpa [pow_succ'] using h2.trans (Nat.mul_lt_mul_of_pos_left ih (by omega))

/-- Logarithmic domination `30 * Δ ^ 6 * Nat.log 2 n < n` whenever `2 ≤ Δ` and
`200 * Δ ^ 9 ≤ n`. -/
theorem log2_mul_pow6_lt_of_ge {Δ n : ℕ} (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ n) :
    30 * Δ ^ 6 * Nat.log 2 n < n := by
  have hk := (pow3_lt_two_pow (Nat.le_log_of_pow_le (by omega)
    ((by decide : 2 ^ 10 ≤ 200 * 2 ^ 9).trans
      ((Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left hΔ 9)).trans hn)))).trans_le
    (Nat.pow_log_le_self 2 (lt_of_lt_of_le (by positivity) hn).ne')
  have h27 : 27000 * Δ ^ 18 ≤ (200 * Δ ^ 9) ^ 2 := by
    rw [show (200 * Δ ^ 9) ^ 2 = 40000 * Δ ^ 18 by ring]; gcongr; decide
  have hcube : (30 * Δ ^ 6 * Nat.log 2 n) ^ 3 < n ^ 3 := calc
    _ = 27000 * Δ ^ 18 * (Nat.log 2 n) ^ 3 := by ring
    _ < 27000 * Δ ^ 18 * n := Nat.mul_lt_mul_of_pos_left hk (by positivity)
    _ ≤ (200 * Δ ^ 9) ^ 2 * n := Nat.mul_le_mul_right n h27
    _ ≤ n ^ 3 := (Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn 2)).trans_eq (by ring)
  exact lt_of_pow_lt_pow_left' 3 hcube

/-- Real arithmetic bound `(n / (beta Δ - 1)) + (n / alpha Δ) + log₂ n < 2 * n / alpha Δ` and
`2 * n / alpha Δ = n / (5 * Δ^6)` for `2 ≤ Δ` and `200 * Δ^9 ≤ n`. -/
theorem kSize_sum_lt_of_ge {Δ n : ℕ} (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ n) :
    (n : ℝ) / ((beta Δ : ℝ) - 1) + (n : ℝ) / (alpha Δ : ℝ) + (Nat.log 2 n : ℝ) <
      (2 * (n : ℝ)) / (alpha Δ : ℝ) ∧
      (2 * (n : ℝ)) / (alpha Δ : ℝ) = (n : ℝ) / (5 * (Δ : ℝ) ^ 6) := by
  refine ⟨?_, by rw [alpha_def]; push_cast; ring⟩
  have hα10 : 10 ≤ alpha Δ := by
    rw [alpha_def]; exact (by decide : 10 ≤ 10 * 2 ^ 6).trans (by gcongr)
  have hβ_eq := beta_eq_two_mul_alpha Δ
  have h3α : 3 * alpha Δ * Nat.log 2 n < n := by
    rw [show 3 * alpha Δ * Nat.log 2 n = 30 * Δ ^ 6 * Nat.log 2 n by rw [alpha_def]; ring]
    exact log2_mul_pow6_lt_of_ge hΔ hn
  have hnat : Nat.log 2 n * (alpha Δ * (beta Δ - 1)) < (alpha Δ - 1) * n := calc
    _ ≤ Nat.log 2 n * (alpha Δ * (3 * (alpha Δ - 1))) := by gcongr; omega
    _ = (alpha Δ - 1) * (3 * alpha Δ * Nat.log 2 n) := by ring
    _ < (alpha Δ - 1) * n := Nat.mul_lt_mul_of_pos_left h3α (by omega)
  have hreal : (Nat.log 2 n : ℝ) * ((alpha Δ : ℝ) * ((beta Δ : ℝ) - 1)) <
      ((alpha Δ : ℝ) - 1) * (n : ℝ) := by
    have hα1 : 1 ≤ alpha Δ := alpha_pos (by omega)
    have hβ1 : 1 ≤ beta Δ := beta_pos (by omega)
    have hc : ((Nat.log 2 n * (alpha Δ * (beta Δ - 1)) : ℕ) : ℝ) <
        (((alpha Δ - 1) * n : ℕ) : ℝ) := by exact_mod_cast hnat
    simp only [Nat.cast_mul, Nat.cast_sub hα1, Nat.cast_sub hβ1, Nat.cast_one] at hc; exact hc
  have hα_pos : (0 : ℝ) < alpha Δ := by exact_mod_cast alpha_pos (by omega)
  have hβ_r : (beta Δ : ℝ) = 2 * alpha Δ := by exact_mod_cast hβ_eq
  have hα10_r : (10 : ℝ) ≤ alpha Δ := by exact_mod_cast hα10
  have hdiv := (lt_div_iff₀ (mul_pos hα_pos (by linarith))).mpr hreal
  have heq : (n : ℝ) / (alpha Δ : ℝ) - (n : ℝ) / ((beta Δ : ℝ) - 1) =
      ((alpha Δ : ℝ) - 1) * n / (alpha Δ * (beta Δ - 1)) := by
    have h2α : (2 * (alpha Δ : ℝ) - 1) ≠ 0 := by linarith
    rw [hβ_r, div_sub_div _ _ hα_pos.ne' h2α]; congr 1; ring
  linarith [show (2 * (n : ℝ)) / (alpha Δ : ℝ) = n / alpha Δ + n / alpha Δ by ring]

end GadgetCountArithmetic

/-! ### 2. Outer-Loop Steps, Quotient Bound, and Blueprint-Pair Counts -/

section AlgoRunSection

variable {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀]
  {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ' κ : ℕ} {wb : WellBehavedTuple c₀ Δ' κ}
  {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)} {Δ : ℕ}
  {hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping}
  {hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
    Disjoint (P0.part u) (P0.part v)}

private lemma beta_sub_one_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) : (0 : ℝ) < (beta Δ : ℝ) - 1 := by
  have h20 : 20 ≤ beta Δ := by
    rw [beta_def]; exact Nat.le_mul_of_pos_right 20 (Nat.one_le_pow 6 Δ (by omega))
  linarith [show (20 : ℝ) ≤ beta Δ by exact_mod_cast h20]

private lemma real_le_div_beta_sub_one {Δ a b k : ℕ} (hΔ : 1 ≤ Δ) (hba : b ≤ a)
    (hk : k * (beta Δ - 1) ≤ a - b) : (k : ℝ) ≤ ((a : ℝ) - b) / ((beta Δ : ℝ) - 1) := by
  have := beta_pos hΔ; refine (le_div_iff₀ (beta_sub_one_pos hΔ)).mpr ?_
  have hc : ((k * (beta Δ - 1) : ℕ) : ℝ) ≤ ((a - b : ℕ) : ℝ) := by exact_mod_cast hk
  rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hba, Nat.cast_one] at hc

private lemma inPhase1Eff_false_alpha_lt {st : AlgoPhaseState wb P0 K₀ Δ} {q₁ q₂ : ℕ}
    (heff0 : st.inPhase1Eff = false) (hq₂ : q₂ = Nat.card (wb.Γ ⧸ st.H'))
    (hph1 : st.inPhase1 = true → q₁ = q₂ ∧ q₂ = Nat.card (wb.Γ ⧸ st.H'))
    (hph0 : st.inPhase1 = false → alpha Δ * q₁ < Nat.card Γ₀ ∧ q₂ = Nat.card (wb.Γ ⧸ st.H')) :
    alpha Δ * q₁ < Nat.card Γ₀ := by
  rcases (AlgoPhaseState.inPhase1Eff_eq_false_iff st).mp heff0 with h0 | hlt
  · exact (hph0 h0).1
  · cases h1 : st.inPhase1 <;> [exact (hph0 h1).1; (rw [(hph1 h1).1, hq₂]; exact hlt)]

private lemma init_natCard_quotient_eq :
    Nat.card (wb.Γ ⧸ (AlgoPhaseState.init wb P0 K₀ Δ).H') = wb.size := by
  rw [AlgoPhaseState.init_H', Nat.card_congr QuotientAddGroup.quotientBot.toEquiv,
    WellBehavedTuple.size_def]

/-- Number of outer-loop iterations completed in an `AlgoRun`. -/
def AlgoRun.steps : {st : AlgoPhaseState wb P0 K₀ Δ} → AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st → ℕ
  | _, .init _ => 0
  | _, @AlgoRun.step (hK_pw := hK_pw) (hP0_disj := hP0_disj) (prev := prev) .. => prev.steps + 1

/-- An initial `AlgoRun` has `0` steps. -/
@[simp] theorem AlgoRun.steps_init {st : AlgoPhaseState wb P0 K₀ Δ}
    (h_init : st = AlgoPhaseState.init wb P0 K₀ Δ) :
    (AlgoRun.init (hK_pw := hK_pw) (hP0_disj := hP0_disj) h_init).steps = 0 := by rfl

/-- Each outer-loop step increments `AlgoRun.steps` by `1`. -/
@[simp] theorem AlgoRun.steps_step {st st' : AlgoPhaseState wb P0 K₀ Δ}
    (prev : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (hm : 1 < Nat.card (wb.Γ ⧸ st.H'))
    [DecidableEq (wb.Γ ⧸ st.H')] (res : FinderResult wb P0 st.H' st.effPool st.K st.effLam Δ
      (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj))
    (h_eq : st' = st.step hK_pw hP0_disj res) :
    (AlgoRun.step prev hm res h_eq).steps = prev.steps + 1 := by rfl

/-- Halving invariant along `AlgoRun`: `2 ^ run.steps * |wb.Γ / st.H'| ≤ wb.size`. -/
theorem AlgoRun.two_pow_steps_mul_card_le {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) :
    2 ^ run.steps * Nat.card (wb.Γ ⧸ st.H') ≤ wb.size := by
  induction run with
  | init h => subst h; rw [AlgoRun.steps_init, pow_zero, one_mul, init_natCard_quotient_eq]
  | @step st st' prev _ _ res h_eq ih =>
    subst h_eq; rw [AlgoRun.steps_step, AlgoPhaseState.step_H', pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _
      (two_mul_natCard_quotient_liftSubgroup_le st.H' res.H_ne_bot)).trans ih

/-- Logarithmic step bound while the quotient remains nontrivial (`1 < |wb.Γ / st.H'|`). -/
theorem AlgoRun.steps_add_one_le_log2 {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (hm : 1 < Nat.card (wb.Γ ⧸ st.H')) :
    run.steps + 1 ≤ Nat.log 2 (Nat.card Γ₀) :=
  Nat.le_log_of_pow_le (by omega) <| (pow_succ _ _).trans_le
    ((Nat.mul_le_mul_left _ hm).trans (run.two_pow_steps_mul_card_le.trans wb.size_le_natCard))

/-- Telescoping bound on `st.usedPairs.card` split at the Phase 1 to Phase 2 transition quotient
size `q₁`. -/
theorem AlgoRun.exists_split_card_usedPairs_le (hΔ : 1 ≤ Δ) {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) :
    ∃ q₁ q₂ : ℕ, 1 ≤ q₂ ∧ q₂ ≤ q₁ ∧ q₁ ≤ wb.size ∧
      (st.inPhase1 = true → q₁ = q₂ ∧ q₂ = Nat.card (wb.Γ ⧸ st.H')) ∧
      (st.inPhase1 = false → alpha Δ * q₁ < Nat.card Γ₀ ∧ q₂ = Nat.card (wb.Γ ⧸ st.H')) ∧
      (st.usedPairs.card : ℝ) ≤ ((wb.size : ℝ) - (q₁ : ℝ)) / ((beta Δ : ℝ) - 1) +
        ((q₁ : ℝ) - (q₂ : ℝ)) + (run.steps : ℝ) := by
  induction run with
  | init h =>
    subst h; refine ⟨wb.size, wb.size, wb.size_pos, le_rfl, le_rfl,
      fun _ ↦ ⟨rfl, init_natCard_quotient_eq.symm⟩,
      fun h0 ↦ ⟨by simpa [AlgoPhaseState.init_inPhase1, WellBehavedTuple.size_def] using h0,
        init_natCard_quotient_eq.symm⟩, by simp⟩
  | @step st st' prev _ _ res h_eq ih =>
    subst h_eq; obtain ⟨q₁, q₂, _, hq₂q₁, hq₁wb, hph1, hph0, hbound⟩ := ih
    set q₃ := Nat.card (wb.Γ ⧸ liftSubgroup st.H' res.H)
    have hq₂_eq : q₂ = Nat.card (wb.Γ ⧸ st.H') := by
      cases h : st.inPhase1 <;> [exact (hph0 h).2; exact (hph1 h).2]
    have hq₃q₂ : q₃ ≤ q₂ := by
      have := two_mul_natCard_quotient_liftSubgroup_le st.H' res.H_ne_bot; omega
    have hres_bnd := res.card_usedPairs_bound (st.one_le_effLam hΔ); rw [← hq₂_eq] at hres_bnd
    have hcard_eq := st.card_step_usedPairs hK_pw hP0_disj res
    by_cases heff : st.inPhase1Eff = true
    · obtain ⟨hq₁₂, _⟩ := hph1 ((AlgoPhaseState.inPhase1Eff_eq_true_iff st).mp heff).1
      rw [show st.effLam - 1 = beta Δ - 1 by rw [st.effLam_of_inPhase1Eff heff]] at hres_bnd
      have hres_r := real_le_div_beta_sub_one hΔ hq₃q₂ (k := res.state.usedPairs.card - 1)
        (by omega)
      rw [Nat.cast_sub (card_pos.mpr res.usedPairs_nonempty)] at hres_r
      have hβ1 := beta_sub_one_pos hΔ; rw [hq₁₂] at hbound
      refine ⟨q₃, q₃, Nat.card_pos, le_rfl, hq₃q₂.trans (hq₂q₁.trans hq₁wb),
        fun _ ↦ ⟨rfl, by rw [AlgoPhaseState.step_H']⟩, fun h0 ↦ by simp [heff] at h0, ?_⟩
      rw [AlgoRun.steps_step, hcard_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith [show ((wb.size : ℝ) - q₂) / (beta Δ - 1) + ((q₂ : ℝ) - q₃) / (beta Δ - 1) =
        ((wb.size : ℝ) - q₃) / (beta Δ - 1) by field_simp; ring]
    · have heff0 : st.inPhase1Eff = false := Bool.eq_false_iff.mpr heff
      rw [show st.effLam - 1 = 1 by rw [st.effLam_of_not_inPhase1Eff heff0], mul_one] at hres_bnd
      have hres_r : (res.state.usedPairs.card : ℝ) + q₃ ≤ q₂ := by exact_mod_cast (by omega : _)
      refine ⟨q₁, q₃, Nat.card_pos, hq₃q₂.trans hq₂q₁, hq₁wb, fun h1 ↦ by simp [heff0] at h1,
        fun _ ↦ ⟨inPhase1Eff_false_alpha_lt heff0 hq₂_eq hph1 hph0,
          by rw [AlgoPhaseState.step_H']⟩, ?_⟩
      rw [AlgoRun.steps_step, hcard_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith

/-- Combined outer and inner blueprint-pair count stays strictly below `K₀.card`. -/
theorem AlgoRun.card_usedPairs_add_finder_lt_card_K₀ (hΔ : 2 ≤ Δ)
    (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hK₀ : Nat.card Γ₀ ≤ 5 * Δ ^ 6 * K₀.card)
    {st : AlgoPhaseState wb P0 K₀ Δ} (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st)
    (hm : 1 < Nat.card (wb.Γ ⧸ st.H')) [DecidableEq (wb.Γ ⧸ st.H')]
    {stF : FinderState wb P0 st.effPool st.K}
    (f_run : FinderRun wb P0 st.H' st.effPool st.K st.effLam Δ
      (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj) stF)
    (hno : ¬ HasNontrivialCoset (evalSet wb.Γ st.H' (finderColoring wb st.H') wb.C stF.F)) :
    st.usedPairs.card + stF.usedPairs.card < K₀.card := by
  set n := Nat.card Γ₀; set m := Nat.card (wb.Γ ⧸ st.H')
  obtain ⟨q₁, q₂, _, _, _, hph1, hph0, hbound⟩ := run.exists_split_card_usedPairs_le (by omega)
  have hq₂_eq : q₂ = m := by cases h : st.inPhase1 <;> [exact (hph0 h).2; exact (hph1 h).2]
  have hsteps : (run.steps : ℝ) ≤ Nat.log 2 n :=
    Nat.cast_le.mpr ((Nat.le_succ _).trans (run.steps_add_one_le_log2 hm))
  have hf_lt := f_run.card_usedPairs_lt_of_nontrivial (st.one_le_effLam (by omega)) hm hno
  have hα_pos : (0 : ℝ) < alpha Δ := by exact_mod_cast alpha_pos (by omega)
  have hβ1 := beta_sub_one_pos (by omega : 1 ≤ Δ)
  have hwb_le_n : (wb.size : ℝ) ≤ n := by exact_mod_cast wb.size_le_natCard
  have hsum_real : (st.usedPairs.card : ℝ) + stF.usedPairs.card ≤
      (n : ℝ) / (beta Δ - 1) + (n : ℝ) / alpha Δ + Nat.log 2 n := by
    by_cases heff : st.inPhase1Eff = true
    · obtain ⟨hq₁₂, _⟩ := hph1 ((AlgoPhaseState.inPhase1Eff_eq_true_iff st).mp heff).1
      rw [show st.effLam - 1 = beta Δ - 1 by rw [st.effLam_of_inPhase1Eff heff]] at hf_lt
      have hf_r := real_le_div_beta_sub_one (by omega : 1 ≤ Δ) (Nat.zero_le m)
        (k := stF.usedPairs.card) (by omega)
      simp only [Nat.cast_zero, sub_zero] at hf_r; rw [hq₁₂, hq₂_eq] at hbound
      linarith [div_le_div_of_nonneg_right hwb_le_n hβ1.le,
        (by positivity : (0 : ℝ) ≤ n / alpha Δ),
        show ((wb.size : ℝ) - m) / (beta Δ - 1) + (m : ℝ) / (beta Δ - 1) =
          wb.size / (beta Δ - 1) by field_simp; ring]
    · have heff0 : st.inPhase1Eff = false := Bool.eq_false_iff.mpr heff
      rw [show st.effLam - 1 = 1 by rw [st.effLam_of_not_inPhase1Eff heff0], mul_one] at hf_lt
      have hf_r : (stF.usedPairs.card : ℝ) ≤ m := by exact_mod_cast (by omega : _ ≤ m)
      have hq₁_div : (q₁ : ℝ) ≤ (n : ℝ) / alpha Δ := (le_div_iff₀ hα_pos).mpr (by
        rw [mul_comm]; exact_mod_cast (inPhase1Eff_false_alpha_lt heff0 hq₂_eq hph1 hph0).le)
      have h1_le := div_le_div_of_nonneg_right (by linarith : (wb.size : ℝ) - q₁ ≤ n) hβ1.le
      rw [hq₂_eq] at hbound; linarith
  obtain ⟨hlt, heq⟩ := kSize_sum_lt_of_ge hΔ hn
  have hK₀_real : (n : ℝ) / (5 * (Δ : ℝ) ^ 6) ≤ K₀.card :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 5 * (Δ : ℝ) ^ 6)).mpr
      (by rw [mul_comm]; exact_mod_cast hK₀)
  exact_mod_cast hsum_real.trans_lt (hlt.trans_le (heq ▸ hK₀_real))

/-- **Theorem `\ref{K_size}` (inner finder state)**: during any partial `FinderRun` without a
nontrivial coset, `stF.K` remains nonempty. -/
theorem AlgoRun.finder_K_nonempty (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀)
    (hK₀ : Nat.card Γ₀ ≤ 5 * Δ ^ 6 * K₀.card) {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (hm : 1 < Nat.card (wb.Γ ⧸ st.H'))
    [DecidableEq (wb.Γ ⧸ st.H')] {stF : FinderState wb P0 st.effPool st.K}
    (f_run : FinderRun wb P0 st.H' st.effPool st.K st.effLam Δ
      (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj) stF)
    (hno : ¬ HasNontrivialCoset (evalSet wb.Γ st.H' (finderColoring wb st.H') wb.C stF.F)) :
    stF.K.Nonempty := by
  have hlt := run.card_usedPairs_add_finder_lt_card_K₀ hΔ hn hK₀ hm f_run hno
  have hsubF : stF.usedPairs ⊆ K₀ \ st.usedPairs := fun p hp ↦ st.K_eq ▸ stF.usedPairs_sub hp
  have hKe : stF.K = K₀ \ (st.usedPairs ∪ stF.usedPairs) := by
    ext p; simp only [stF.K_eq, st.K_eq, mem_sdiff, mem_union]; tauto
  have hcard : stF.K.card + (st.usedPairs.card + stF.usedPairs.card) = K₀.card := by
    rw [hKe, ← card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hsubF)]
    exact card_sdiff_add_card_eq_card (union_subset st.usedPairs_sub (hsubF.trans sdiff_subset))
  exact card_pos.mp (by omega)

/-- **Theorem `\ref{K_size}` (outer state)**: at every nontrivial-quotient step of `AlgoRun`,
`st.K` remains nonempty. -/
theorem AlgoRun.K_nonempty (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀)
    (hK₀ : Nat.card Γ₀ ≤ 5 * Δ ^ 6 * K₀.card) {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (hm : 1 < Nat.card (wb.Γ ⧸ st.H')) :
    st.K.Nonempty := by
  classical
  have hno : ¬ HasNontrivialCoset (evalSet wb.Γ st.H' (finderColoring wb st.H') wb.C
      (FinderState.init wb P0 st.effPool st.K).F) := by
    rw [FinderState.init_F, evalSet_empty]; exact not_hasNontrivialCoset_singleton _
  simpa [FinderState.init_K] using run.finder_K_nonempty hΔ hn hK₀ hm (FinderRun.init rfl) hno

end AlgoRunSection

/-! ### 3. Single-Step and Telescoping Vertex-Count Bounds -/

section VertexStepAndJump

variable {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀]
  {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ' κ : ℕ} {wb : WellBehavedTuple c₀ Δ' κ}
  {P0 : Finpartition (Finset.univ : Finset V)} {H' : AddSubgroup wb.Γ} {R_init : Finset R₀}
  {K_init : Finset (BlueprintPair G)} {Δ : ℕ}
  {hK_pw : (K_init : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping}
  {hP0_disj : ∀ p ∈ K_init, ∀ q ∈ K_init, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
    Disjoint (P0.part u) (P0.part v)}

private lemma phase1_step_cost_le {Δ κ : ℕ} (hΔ : 2 ≤ Δ) (hκ_le : κ ≤ Δ) :
    (2 * beta Δ - 2 + 2 * Δ * κ) + (2 * Δ ^ 2 - 1) ≤ 3 * (beta Δ - 1) ∧
      (2 * beta Δ - 2 + 2 * Δ * κ) + (2 * Δ ^ 2 - 1) ≤ 60 * Δ ^ 6 := by
  have := beta_def Δ; have : 2 * Δ * κ ≤ 2 * Δ ^ 2 := by nlinarith
  have : Δ ^ 2 ≤ Δ ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 1 ≤ Δ ^ 2 := Nat.one_le_pow 2 Δ (by omega); omega

private lemma phase2_step_cost_le {Δ κ : ℕ} (hΔ : 2 ≤ Δ) (hκ_le : κ ≤ Δ) :
    (2 * 2 - 2 + 2 * Δ * κ) + (2 * Δ ^ 2 - 1) * (2 * 2 - 2 + 2 * Δ) ≤ 7 * Δ ^ 3 := by
  have h2 : (2 * Δ ^ 2 - 1) * (2 + 2 * Δ) + (2 + 2 * Δ) = 4 * Δ ^ 3 + 4 * Δ ^ 2 := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by nlinarith : 1 ≤ 2 * Δ ^ 2)]; ring
  have : 2 * Δ * κ ≤ 2 * Δ ^ 2 := by nlinarith
  have : 6 * Δ ^ 2 ≤ 3 * Δ ^ 3 := by nlinarith
  change (2 + 2 * Δ * κ) + (2 * Δ ^ 2 - 1) * (2 + 2 * Δ) ≤ 7 * Δ ^ 3; omega

private lemma finderResult_cast_eq [DecidableEq (wb.Γ ⧸ H')] {lam lam' : ℕ} (h : lam = lam')
    (res : FinderResult wb P0 H' R_init K_init lam Δ hK_pw hP0_disj) :
    (h ▸ res).state = res.state ∧ (h ▸ res).H = res.H := by subst h; exact ⟨rfl, rfl⟩

/-- Phase 1 vertex-step bound (`Lemma \ref{vertex_step}`) for a completed `FinderResult`. -/
theorem finderResult_card_R_sub_le_phase1 [DecidableEq (wb.Γ ⧸ H')] (hΔ : 2 ≤ Δ) (hκ : 1 ≤ κ)
    (hκ_le : κ ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀)
    (hα : Nat.card Γ₀ ≤ alpha Δ * Nat.card (wb.Γ ⧸ H')) (h0 : ∀ x ∈ R_init, wb.C x = 0)
    (hdeg : ∀ p ∈ K_init, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K_init, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ)
    (res : FinderResult wb P0 H' R_init K_init (beta Δ) Δ hK_pw hP0_disj) :
    R_init.card - res.state.R.card ≤
      7 * Δ ^ 3 * (Nat.card (wb.Γ ⧸ H') - Nat.card (wb.Γ ⧸ liftSubgroup H' res.H)) := by
  obtain ⟨hc1, hc2⟩ := phase1_step_cost_le hΔ hκ_le
  set M₁ := (2 * beta Δ - 2 + 2 * Δ * κ) + (2 * Δ ^ 2 - 1)
  set m := Nat.card (wb.Γ ⧸ H'); set m' := Nat.card (wb.Γ ⧸ liftSubgroup H' res.H)
  have hu := res.card_usedPairs_bound (beta_pos (by omega))
  have hm_ge : 20 * Δ ^ 3 ≤ m := by
    rw [alpha_def] at hα
    exact Nat.le_of_mul_le_mul_left ((by ring : 10 * Δ ^ 6 * (20 * Δ ^ 3) =
      200 * Δ ^ 9).trans_le (hn.trans hα)) (by positivity)
  have h2m' := two_mul_natCard_quotient_liftSubgroup_le H' res.H_ne_bot
  have h8 : 8 ≤ Δ ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hΔ 3)
  have h1 : (res.state.usedPairs.card - 1) * M₁ ≤ Δ ^ 3 * (m - m') :=
    (Nat.mul_le_mul_left _ hc1).trans (((by ring : _ = 3 * ((res.state.usedPairs.card - 1) *
      (beta Δ - 1))).trans_le (Nat.mul_le_mul_left 3 (by omega))).trans
      (Nat.mul_le_mul_right _ (by omega)))
  have h2 : M₁ ≤ 6 * Δ ^ 3 * (m - m') := by
    nlinarith [show 10 * Δ ^ 3 ≤ m - m' by omega, show Δ ^ 6 = Δ ^ 3 * Δ ^ 3 by ring]
  have hmul : res.state.usedPairs.card * M₁ = (res.state.usedPairs.card - 1) * M₁ + M₁ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr res.usedPairs_nonempty).ne'
    rw [hk, Nat.succ_sub_one, Nat.succ_mul]
  exact (res.run.card_R_sub_le_of_color_zero h0 hκ hdeg hP0_κ).trans
    (hmul.symm ▸ (Nat.add_le_add h1 h2).trans_eq (by ring))

/-- Phase 1 vertex-step bound for a partial `FinderRun` without a nontrivial coset. -/
theorem finderRun_card_R_sub_le_phase1 [DecidableEq (wb.Γ ⧸ H')] (hΔ : 2 ≤ Δ) (hκ : 1 ≤ κ)
    (hκ_le : κ ≤ Δ) (h0 : ∀ x ∈ R_init, wb.C x = 0)
    (hdeg : ∀ p ∈ K_init, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K_init, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ)
    {stF : FinderState wb P0 R_init K_init}
    (f_run : FinderRun wb P0 H' R_init K_init (beta Δ) Δ hK_pw hP0_disj stF)
    (hno : ¬ HasNontrivialCoset (evalSet wb.Γ H' (finderColoring wb H') wb.C stF.F)) :
    R_init.card - stF.R.card ≤ 7 * Δ ^ 3 * Nat.card (wb.Γ ⧸ H') := by
  have hu_le : stF.usedPairs.card * (beta Δ - 1) ≤ Nat.card (wb.Γ ⧸ H') := by
    let _ := Fintype.ofFinite (wb.Γ ⧸ H')
    have hev := f_run.card_usedPairs_le_evalSet (beta_pos (by omega)) hno
    have hc : (evalSet wb.Γ H' (finderColoring wb H') wb.C stF.F).card ≤
        Nat.card (wb.Γ ⧸ H') := by rw [Nat.card_eq_fintype_card]; exact card_le_univ _
    omega
  have h3le : 3 ≤ 7 * Δ ^ 3 :=
    le_trans (by decide) (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hΔ 3))
  exact (f_run.card_R_sub_le_of_color_zero h0 hκ hdeg hP0_κ).trans
    ((Nat.mul_le_mul_left _ (phase1_step_cost_le hΔ hκ_le).1).trans ((by ring : _ =
      3 * (stF.usedPairs.card * (beta Δ - 1))).trans_le
      ((Nat.mul_le_mul_left 3 hu_le).trans (Nat.mul_le_mul_right _ h3le))))

/-- Phase 2 vertex-step bound (`Lemma \ref{vertex_step}`) for a completed `FinderResult`. -/
theorem finderResult_card_R_sub_le_phase2 [DecidableEq Γ₀] [DecidableEq (wb.Γ ⧸ H')]
    (hΔ : 2 ≤ Δ) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ) (hinit : HasLargeColorClasses wb.C Δ R_init)
    (hdeg : ∀ p ∈ K_init, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K_init, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ)
    (res : FinderResult wb P0 H' R_init K_init 2 Δ hK_pw hP0_disj) :
    R_init.card - res.state.R.card ≤
      7 * Δ ^ 3 * (Nat.card (wb.Γ ⧸ H') - Nat.card (wb.Γ ⧸ liftSubgroup H' res.H)) :=
  (res.run.card_R_sub_le_of_hasLargeColorClasses hinit hκ hdeg hP0_κ).trans
    ((Nat.mul_le_mul_left _ (phase2_step_cost_le hΔ hκ_le)).trans
    ((Nat.mul_le_mul_right _ res.card_usedPairs_le_of_two).trans_eq (mul_comm _ _)))

/-- Phase 2 vertex-step bound for a partial `FinderRun` without a nontrivial coset. -/
theorem finderRun_card_R_sub_le_phase2 [DecidableEq Γ₀] [DecidableEq (wb.Γ ⧸ H')]
    (hΔ : 2 ≤ Δ) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ) (hinit : HasLargeColorClasses wb.C Δ R_init)
    (hdeg : ∀ p ∈ K_init, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K_init, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) (hm : 1 < Nat.card (wb.Γ ⧸ H'))
    {stF : FinderState wb P0 R_init K_init}
    (f_run : FinderRun wb P0 H' R_init K_init 2 Δ hK_pw hP0_disj stF)
    (hno : ¬ HasNontrivialCoset (evalSet wb.Γ H' (finderColoring wb H') wb.C stF.F)) :
    R_init.card - stF.R.card ≤ 7 * Δ ^ 3 * Nat.card (wb.Γ ⧸ H') := by
  have hlt := f_run.card_usedPairs_lt_of_nontrivial (by omega : 1 ≤ 2) hm hno
  rw [show (2 : ℕ) - 1 = 1 by rfl, mul_one] at hlt
  exact (f_run.card_R_sub_le_of_hasLargeColorClasses hinit hκ hdeg hP0_κ).trans
    ((Nat.mul_le_mul_left _ (phase2_step_cost_le hΔ hκ_le)).trans
    ((Nat.mul_le_mul_right _ (by omega : stF.usedPairs.card ≤ _)).trans_eq (mul_comm _ _)))

section JumpBounds

variable {K₀ : Finset (BlueprintPair G)}
  {hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping}
  {hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
    Disjoint (P0.part u) (P0.part v)}

private lemma jump_step_le {p r s m m' B c E : ℕ} (hs : r ≤ p) (hr : s ≤ r) (hm : 2 * m' ≤ m)
    (hmb : m ≤ B) (h1 : p - r ≤ c * (B - m) + E) (h2 : r - s ≤ c * (m - m')) :
    p - s ≤ c * (B - m') + E := by
  have : c * (B - m) + c * (m - m') = c * (B - m') := by rw [← mul_add]; congr 1; omega
  omega

private lemma algoRun_le_alpha_mul_size_of_inPhase1 {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (h1 : st.inPhase1 = true) :
    Nat.card Γ₀ ≤ alpha Δ * wb.size := by
  induction run with
  | init h =>
    subst h; simp only [AlgoPhaseState.init_inPhase1, decide_eq_true_eq] at h1
    rwa [WellBehavedTuple.size_def]
  | @step st _ _ _ _ res h_eq ih =>
    subst h_eq; rw [AlgoPhaseState.step_inPhase1] at h1
    exact ih ((AlgoPhaseState.inPhase1Eff_eq_true_iff st).mp h1).1

private lemma AlgoRun.natCard_quotient_le_wb_size {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) : Nat.card (wb.Γ ⧸ st.H') ≤ wb.size :=
  (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))).trans run.two_pow_steps_mul_card_le

/-- Phase 1 telescoping vertex-jump bound (`Corollary \ref{vertex_jump}`). -/
theorem AlgoRun.phase1_card_R_sub_le (hΔ : 2 ≤ Δ) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (h1 : st.inPhase1 = true) :
    (phase1Pool wb).card - st.R.card ≤ 7 * Δ ^ 3 * (wb.size - Nat.card (wb.Γ ⧸ st.H')) := by
  induction run with
  | init h =>
    subst h; rw [AlgoPhaseState.init_R, ite_eq_left_iff.mpr fun h ↦ absurd (by simpa using h1) h]
    simp
  | @step st st' prev _ _ res h_eq ih =>
    subst h_eq; rw [AlgoPhaseState.step_inPhase1] at h1
    obtain ⟨h1_prev, hα⟩ := (AlgoPhaseState.inPhase1Eff_eq_true_iff st).mp h1
    have heff := st.effPool_of_not_needReset
      ((AlgoPhaseState.needReset_eq_false_iff st).mpr (.inr hα))
    have h0 : ∀ x ∈ st.effPool, wb.C x = 0 := fun x hx ↦
      C_eq_zero_of_mem_phase1Pool wb (st.R_sub_phase1 h1_prev (heff ▸ hx))
    have hlam := st.effLam_of_inPhase1Eff h1
    have hstep := finderResult_card_R_sub_le_phase1 hΔ hκ hκ_le hn hα h0
      (fun p hp ↦ hdeg p (sdiff_subset (st.K_eq ▸ hp)))
      (fun p hp ↦ hP0_κ p (sdiff_subset (st.K_eq ▸ hp))) (hlam ▸ res)
    rcases finderResult_cast_eq hlam res with ⟨hs, hh⟩
    have hcp : st.effPool.card = st.R.card := by rw [heff]
    rw [hs, hh, hcp] at hstep; rw [AlgoPhaseState.step_R, AlgoPhaseState.step_H']
    exact jump_step_le (E := 0) (card_le_card (st.R_sub_phase1 h1_prev))
      ((card_le_card res.state.R_sub).trans_eq hcp)
      (two_mul_natCard_quotient_liftSubgroup_le st.H' res.H_ne_bot)
      prev.natCard_quotient_le_wb_size (ih h1_prev) hstep

private lemma effPool_card_sub_of_needReset (hΔ : 2 ≤ Δ) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (hnr : st.needReset = true) :
    wb.R.card - st.effPool.card ≤
      7 * Δ ^ 3 * (wb.size - Nat.card (wb.Γ ⧸ st.H')) + 2 * Δ ^ 2 * wb.T.card := by
  have h1 := ((AlgoPhaseState.needReset_eq_true_iff st).mp hnr).1
  have := run.phase1_card_R_sub_le hΔ hκ hκ_le hn hdeg hP0_κ h1
  have hU := card_sdiff_add_card_eq_card (st.R_sub_phase1 h1); rw [← st.phase1U_eq h1] at hU
  have := card_R_le_card_phase2PoolAfter_add wb Δ st.phase1U
  rw [st.effPool_of_needReset hnr]; omega

/-- Phase 2 telescoping vertex-jump bound on `st.R` (`Corollary \ref{vertex_jump}`). -/
theorem AlgoRun.phase2_card_R_sub_le (hΔ : 2 ≤ Δ) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (h0 : st.inPhase1 = false) :
    wb.R.card - st.R.card ≤
      7 * Δ ^ 3 * (wb.size - Nat.card (wb.Γ ⧸ st.H')) + 2 * Δ ^ 2 * wb.T.card := by
  classical
  induction run with
  | init h =>
    subst h; rw [AlgoPhaseState.init_R, ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h)
      (by simpa using h0)]
    have := card_le_card_phase2Pool_add wb Δ; omega
  | @step st st' prev _ _ res h_eq ih =>
    subst h_eq; rw [AlgoPhaseState.step_inPhase1] at h0
    have heff_bnd : wb.R.card - st.effPool.card ≤
        7 * Δ ^ 3 * (wb.size - Nat.card (wb.Γ ⧸ st.H')) + 2 * Δ ^ 2 * wb.T.card := by
      by_cases hnr : st.needReset = true
      · exact effPool_card_sub_of_needReset hΔ hκ hκ_le hn hdeg hP0_κ prev hnr
      · have hnr0 : st.needReset = false := Bool.eq_false_iff.mpr hnr
        rw [st.effPool_of_not_needReset hnr0]; rw [AlgoPhaseState.inPhase1Eff_def, hnr0] at h0
        exact ih (by simpa using h0)
    have hlam := st.effLam_of_not_inPhase1Eff h0
    have hstep := finderResult_card_R_sub_le_phase2 hΔ hκ hκ_le
      (prev.hasLargeColorClasses_effPool_of_not_inPhase1Eff h0)
      (fun p hp ↦ hdeg p (sdiff_subset (st.K_eq ▸ hp)))
      (fun p hp ↦ hP0_κ p (sdiff_subset (st.K_eq ▸ hp))) (hlam ▸ res)
    rcases finderResult_cast_eq hlam res with ⟨hs, hh⟩
    rw [hs, hh] at hstep; rw [AlgoPhaseState.step_R, AlgoPhaseState.step_H']
    exact jump_step_le (card_le_card st.effPool_subset_wb_R) (card_le_card res.state.R_sub)
      (two_mul_natCard_quotient_liftSubgroup_le st.H' res.H_ne_bot)
      prev.natCard_quotient_le_wb_size heff_bnd hstep

/-- Phase 2 telescoping vertex-jump bound on `st.effPool` (`Corollary \ref{vertex_jump}`). -/
theorem AlgoRun.phase2_card_effPool_sub_le (hΔ : 2 ≤ Δ) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (heff : st.inPhase1Eff = false) :
    wb.R.card - st.effPool.card ≤
      7 * Δ ^ 3 * (wb.size - Nat.card (wb.Γ ⧸ st.H')) + 2 * Δ ^ 2 * wb.T.card := by
  by_cases hnr : st.needReset = true
  · exact effPool_card_sub_of_needReset hΔ hκ hκ_le hn hdeg hP0_κ run hnr
  · have hnr0 : st.needReset = false := Bool.eq_false_iff.mpr hnr
    rw [st.effPool_of_not_needReset hnr0]; rw [AlgoPhaseState.inPhase1Eff_def, hnr0] at heff
    exact run.phase2_card_R_sub_le hΔ hκ hκ_le hn hdeg hP0_κ (by simpa using heff)

/-- Phase 1 partial `FinderRun` vertex-jump bound (`Corollary \ref{vertex_jump}`). -/
theorem AlgoRun.phase1_card_finder_R_sub_le (hΔ : 2 ≤ Δ) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (heff : st.inPhase1Eff = true)
    [DecidableEq (wb.Γ ⧸ st.H')] {stF : FinderState wb P0 st.effPool st.K}
    (f_run : FinderRun wb P0 st.H' st.effPool st.K st.effLam Δ
      (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj) stF)
    (hno : ¬ HasNontrivialCoset (evalSet wb.Γ st.H' (finderColoring wb st.H') wb.C stF.F)) :
    (phase1Pool wb).card - stF.R.card ≤ 7 * Δ ^ 3 * wb.size := by
  obtain ⟨h1, hα⟩ := (AlgoPhaseState.inPhase1Eff_eq_true_iff st).mp heff
  have hpool := st.effPool_of_not_needReset
    ((AlgoPhaseState.needReset_eq_false_iff st).mpr (.inr hα))
  have h0 : ∀ x ∈ st.effPool, wb.C x = 0 := fun x hx ↦
    C_eq_zero_of_mem_phase1Pool wb (st.R_sub_phase1 h1 (hpool ▸ hx))
  have hf := finderRun_card_R_sub_le_phase1 hΔ hκ hκ_le h0
    (fun p hp ↦ hdeg p (sdiff_subset (st.K_eq ▸ hp)))
    (fun p hp ↦ hP0_κ p (sdiff_subset (st.K_eq ▸ hp))) (st.effLam_of_inPhase1Eff heff ▸ f_run) hno
  have hcp : st.effPool.card = st.R.card := by rw [hpool]
  rw [hcp] at hf
  simpa using jump_step_le (m' := 0) (E := 0) (card_le_card (st.R_sub_phase1 h1))
    ((card_le_card stF.R_sub).trans_eq hcp) (Nat.zero_le _) run.natCard_quotient_le_wb_size
    (run.phase1_card_R_sub_le hΔ hκ hκ_le hn hdeg hP0_κ h1) (by simpa using hf)

/-- Phase 2 partial `FinderRun` vertex-jump bound (`Corollary \ref{vertex_jump}`). -/
theorem AlgoRun.phase2_card_finder_R_sub_le (hΔ : 2 ≤ Δ) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (heff : st.inPhase1Eff = false)
    (hm : 1 < Nat.card (wb.Γ ⧸ st.H')) [DecidableEq (wb.Γ ⧸ st.H')]
    {stF : FinderState wb P0 st.effPool st.K}
    (f_run : FinderRun wb P0 st.H' st.effPool st.K st.effLam Δ
      (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj) stF)
    (hno : ¬ HasNontrivialCoset (evalSet wb.Γ st.H' (finderColoring wb st.H') wb.C stF.F)) :
    wb.R.card - stF.R.card ≤ 7 * Δ ^ 3 * wb.size + 2 * Δ ^ 2 * wb.T.card := by
  classical
  have hf := finderRun_card_R_sub_le_phase2 hΔ hκ hκ_le
    (run.hasLargeColorClasses_effPool_of_not_inPhase1Eff heff)
    (fun p hp ↦ hdeg p (sdiff_subset (st.K_eq ▸ hp)))
    (fun p hp ↦ hP0_κ p (sdiff_subset (st.K_eq ▸ hp))) hm
    (st.effLam_of_not_inPhase1Eff heff ▸ f_run) hno
  simpa using jump_step_le (m' := 0) (card_le_card st.effPool_subset_wb_R)
    (card_le_card stF.R_sub) (Nat.zero_le _) run.natCard_quotient_le_wb_size
    (run.phase2_card_effPool_sub_le hΔ hκ hκ_le hn hdeg hP0_κ heff) (by simpa using hf)

end JumpBounds

end VertexStepAndJump

/-! ### 4. Vertex-Count Lower Bound (`Theorem \ref{vertex_count_thm}`) -/

section VertexCountTheorem

/-- Vertex-pool size factor `100 * α * β^(2Δ) * Δ^(2β)` required per group element. -/
def vertexThreshold (Δ : ℕ) : ℕ := 100 * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ)

/-- Definitional unfolding of `vertexThreshold`. -/
theorem vertexThreshold_def (Δ : ℕ) :
    vertexThreshold Δ = 100 * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ) := by rfl

/-- Positivity of `vertexThreshold Δ` for `1 ≤ Δ`. -/
theorem vertexThreshold_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < vertexThreshold Δ := by
  rw [vertexThreshold_def]; have := alpha_pos hΔ; have := beta_pos hΔ; positivity

variable {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀]
  {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}

private lemma sub_threshold_err_le (wb : WellBehavedTuple c₀ Δ κ) :
    14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) +
      6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) ≤
      (14 * (Δ : ℝ) ^ 3 + 6 * (Δ : ℝ) ^ 2) * (Nat.card Γ₀ : ℝ) := by
  have hs1 : (1 : ℝ) ≤ wb.size := by exact_mod_cast wb.size_pos
  linarith [
    mul_le_mul_of_nonneg_left (sub_le_self (Nat.card Γ₀ : ℝ) (Nat.cast_nonneg wb.size))
      (by positivity : (0 : ℝ) ≤ 14 * Δ ^ 3),
    mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg (Nat.card Γ₀)) hs1)
      (by positivity : (0 : ℝ) ≤ 6 * Δ ^ 2)]

private lemma eight_mul_sq_add_seven_mul_cube_le_card_R (wb : WellBehavedTuple c₀ Δ κ)
    (hR₀ : 100 * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ) * Nat.card Γ₀ ≤ Fintype.card R₀)
    (hΔ : 2 ≤ Δ) :
    8 * Δ ^ 2 * Nat.card Γ₀ + 7 * Δ ^ 3 * wb.size + 2 * Δ ^ 2 * wb.T.card ≤ wb.R.card := by
  have hdiv := wb.card_R_ge_div (by omega : 1 ≤ Δ); have herr := sub_threshold_err_le wb
  have hden : (0 : ℝ) < (alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ) :=
    mul_pos (by exact_mod_cast alpha_pos (by omega))
      (pow_pos (by exact_mod_cast beta_pos (by omega)) _)
  have hR₀_r : 100 * (Δ : ℝ) ^ (2 * beta Δ) * (Nat.card Γ₀ : ℝ) ≤
      (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) :=
    (le_div_iff₀ hden).mpr (by exact_mod_cast le_of_eq_of_le (by ring) hR₀)
  have hpow : 21 * Δ ^ 3 + 16 * Δ ^ 2 ≤ 100 * Δ ^ (2 * beta Δ) := by
    have h2β : 4 ≤ 2 * beta Δ := by
      rw [beta_def]; have : 1 ≤ Δ ^ 6 := Nat.one_le_pow 6 Δ (by omega); omega
    have : 2 * Δ ^ 3 ≤ Δ ^ (2 * beta Δ) :=
      ((Nat.mul_le_mul_right _ hΔ).trans_eq (by ring)).trans (Nat.pow_le_pow_right (by omega) h2β)
    nlinarith
  have hpow_r : (21 * (Δ : ℝ) ^ 3 + 16 * (Δ : ℝ) ^ 2) * (Nat.card Γ₀ : ℝ) ≤
      100 * (Δ : ℝ) ^ (2 * beta Δ) * (Nat.card Γ₀ : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (Nat.card Γ₀) hpow
  have h7 : 7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) ≤ 7 * Δ ^ 3 * Nat.card Γ₀ := by
    exact_mod_cast Nat.mul_le_mul_left (7 * Δ ^ 3) wb.size_le_natCard
  have h2 : 2 * (Δ : ℝ) ^ 2 * (wb.T.card : ℝ) ≤ 2 * Δ ^ 2 * Nat.card Γ₀ := by
    exact_mod_cast Nat.mul_le_mul_left (2 * Δ ^ 2) wb.card_T_le_natCard
  exact_mod_cast (by linarith [show (8 * (Δ : ℝ) ^ 2 + 7 * Δ ^ 3 + 2 * Δ ^ 2 +
      (14 * Δ ^ 3 + 6 * Δ ^ 2)) * Nat.card Γ₀ = (21 * Δ ^ 3 + 16 * Δ ^ 2) * Nat.card Γ₀ by ring] :
    8 * (Δ : ℝ) ^ 2 * Nat.card Γ₀ + 7 * Δ ^ 3 * wb.size + 2 * Δ ^ 2 * wb.T.card ≤ wb.R.card)

private lemma eight_mul_sq_add_seven_mul_cube_le_card_phase1Pool [DecidableEq Γ₀]
    (wb : WellBehavedTuple c₀ Δ κ)
    (hR₀ : 100 * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ) * Nat.card Γ₀ ≤ Fintype.card R₀)
    (hΔ : 2 ≤ Δ) (hT_mul : wb.T.card * wb.size ≤ Nat.card Γ₀)
    (h0max : wb.R.Nonempty → ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card)
    (hα : Nat.card Γ₀ ≤ alpha Δ * wb.size) :
    8 * Δ ^ 2 * Nat.card Γ₀ + 7 * Δ ^ 3 * wb.size ≤ (phase1Pool wb).card := by
  have hRne : wb.R.Nonempty := by
    have := eight_mul_sq_add_seven_mul_cube_le_card_R wb hR₀ hΔ
    have : 0 < 8 * Δ ^ 2 * Nat.card Γ₀ := Nat.mul_pos (by positivity) Nat.card_pos
    exact card_pos.mp (by omega)
  have hph1 := (card_phase1Pool_ge wb hRne hT_mul hα (h0max hRne)).2
  have hR_ge := wb.card_R_ge_of_le_alpha_mul hα; have herr := sub_threshold_err_le wb
  have hα_pos : (0 : ℝ) < alpha Δ := by exact_mod_cast alpha_pos (by omega)
  have h2000 : 21 * Δ ^ 3 + 14 * Δ ^ 2 ≤ 100 * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ) := by
    have h8 : 8 ≤ Δ ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hΔ 3)
    have : 8 * Δ ^ 3 ≤ Δ ^ 6 := (Nat.mul_le_mul_right _ h8).trans_eq (by ring)
    have hβ : 21 * Δ ^ 3 + 14 * Δ ^ 2 ≤ 100 * beta Δ := by rw [beta_def]; nlinarith
    exact hβ.trans ((Nat.mul_le_mul_left 100 (Nat.le_self_pow (by omega) _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow (2 * beta Δ) Δ (by omega))))
  have hF_r : (21 * (Δ : ℝ) ^ 3 + 14 * Δ ^ 2) * alpha Δ * Nat.card Γ₀ ≤ Fintype.card R₀ := by
    exact_mod_cast ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2000)).trans_eq
      (by ring)).trans hR₀
  have h7 : 7 * (Δ : ℝ) ^ 3 * wb.size ≤ 7 * Δ ^ 3 * Nat.card Γ₀ := by
    exact_mod_cast Nat.mul_le_mul_left (7 * Δ ^ 3) wb.size_le_natCard
  have hα_err := le_mul_of_one_le_right
    (by positivity : (0 : ℝ) ≤ (14 * (Δ : ℝ) ^ 3 + 6 * Δ ^ 2) * Nat.card Γ₀)
    (by exact_mod_cast Nat.succ_le_of_lt (alpha_pos (by omega)) : (1 : ℝ) ≤ alpha Δ)
  have hmul := mul_le_mul_of_nonneg_right (show 8 * (Δ : ℝ) ^ 2 * Nat.card Γ₀ +
      7 * Δ ^ 3 * wb.size ≤ (8 * Δ ^ 2 + 7 * Δ ^ 3) * Nat.card Γ₀ by linarith) hα_pos.le
  have hgoal_r : 8 * (Δ : ℝ) ^ 2 * Nat.card Γ₀ + 7 * Δ ^ 3 * wb.size ≤
      (wb.R.card : ℝ) / alpha Δ := (le_div_iff₀ hα_pos).mpr (by
    linarith [show ((8 * (Δ : ℝ) ^ 2 + 7 * Δ ^ 3) * Nat.card Γ₀) * alpha Δ +
        ((14 * Δ ^ 3 + 6 * Δ ^ 2) * Nat.card Γ₀) * alpha Δ =
        (21 * Δ ^ 3 + 14 * Δ ^ 2) * alpha Δ * Nat.card Γ₀ by ring])
  exact_mod_cast hgoal_r.trans hph1

section AlgoRunVertexCounts

variable {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)}
  {hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping}
  {hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
    Disjoint (P0.part u) (P0.part v)}

/-- **Theorem `\ref{vertex_count_thm}` (outer pool `st.R`)**: throughout `AlgoRun`,
`8 * Δ ^ 2 * Nat.card Γ₀ ≤ st.R.card`. -/
theorem AlgoRun.eight_mul_sq_card_le_R [DecidableEq Γ₀] {wb : WellBehavedTuple c₀ Δ κ}
    (hR₀ : 100 * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ) * Nat.card Γ₀ ≤ Fintype.card R₀)
    (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ)
    (hT_mul : wb.T.card * wb.size ≤ Nat.card Γ₀)
    (h0max : wb.R.Nonempty → ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card)
    {st : AlgoPhaseState wb P0 K₀ Δ} (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) :
    8 * Δ ^ 2 * Nat.card Γ₀ ≤ st.R.card := by
  have : 7 * Δ ^ 3 * (wb.size - Nat.card (wb.Γ ⧸ st.H')) ≤ 7 * Δ ^ 3 * wb.size :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  cases h1 : st.inPhase1
  · have := run.phase2_card_R_sub_le hΔ hκ hκ_le hn hdeg hP0_κ h1
    have := eight_mul_sq_add_seven_mul_cube_le_card_R wb hR₀ hΔ; omega
  · have := run.phase1_card_R_sub_le hΔ hκ hκ_le hn hdeg hP0_κ h1
    have := eight_mul_sq_add_seven_mul_cube_le_card_phase1Pool wb hR₀ hΔ hT_mul h0max
      (algoRun_le_alpha_mul_size_of_inPhase1 run h1); omega

/-- **Theorem `\ref{vertex_count_thm}` (effective pool `st.effPool`)**: throughout `AlgoRun`,
`8 * Δ ^ 2 * Nat.card Γ₀ ≤ st.effPool.card`. -/
theorem AlgoRun.eight_mul_sq_card_le_effPool [DecidableEq Γ₀] {wb : WellBehavedTuple c₀ Δ κ}
    (hR₀ : 100 * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ) * Nat.card Γ₀ ≤ Fintype.card R₀)
    (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ)
    (hT_mul : wb.T.card * wb.size ≤ Nat.card Γ₀)
    (h0max : wb.R.Nonempty → ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card)
    {st : AlgoPhaseState wb P0 K₀ Δ} (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) :
    8 * Δ ^ 2 * Nat.card Γ₀ ≤ st.effPool.card := by
  by_cases heff : st.inPhase1Eff = true
  · have hα := ((AlgoPhaseState.inPhase1Eff_eq_true_iff st).mp heff).2
    rw [st.effPool_of_not_needReset ((AlgoPhaseState.needReset_eq_false_iff st).mpr (.inr hα))]
    exact run.eight_mul_sq_card_le_R hR₀ hΔ hn hκ hκ_le hdeg hP0_κ hT_mul h0max
  · have := run.phase2_card_effPool_sub_le hΔ hκ hκ_le hn hdeg hP0_κ (Bool.eq_false_iff.mpr heff)
    have := eight_mul_sq_add_seven_mul_cube_le_card_R wb hR₀ hΔ
    have : 7 * Δ ^ 3 * (wb.size - Nat.card (wb.Γ ⧸ st.H')) ≤ 7 * Δ ^ 3 * wb.size :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _); omega

/-- **Theorem `\ref{vertex_count_thm}` (inner finder pool `stF.R`)**: during any partial
`FinderRun` without a nontrivial coset, `8 * Δ ^ 2 * Nat.card Γ₀ ≤ stF.R.card`. -/
theorem AlgoRun.eight_mul_sq_card_le_finder_R [DecidableEq Γ₀] {wb : WellBehavedTuple c₀ Δ κ}
    (hR₀ : 100 * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ) * Nat.card Γ₀ ≤ Fintype.card R₀)
    (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ)
    (hT_mul : wb.T.card * wb.size ≤ Nat.card Γ₀)
    (h0max : wb.R.Nonempty → ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card)
    {st : AlgoPhaseState wb P0 K₀ Δ} (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st)
    (hm : 1 < Nat.card (wb.Γ ⧸ st.H')) [DecidableEq (wb.Γ ⧸ st.H')]
    {stF : FinderState wb P0 st.effPool st.K}
    (f_run : FinderRun wb P0 st.H' st.effPool st.K st.effLam Δ
      (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj) stF)
    (hno : ¬ HasNontrivialCoset (evalSet wb.Γ st.H' (finderColoring wb st.H') wb.C stF.F)) :
    8 * Δ ^ 2 * Nat.card Γ₀ ≤ stF.R.card := by
  by_cases heff : st.inPhase1Eff = true
  · have := run.phase1_card_finder_R_sub_le hΔ hκ hκ_le hn hdeg hP0_κ heff f_run hno
    have := eight_mul_sq_add_seven_mul_cube_le_card_phase1Pool wb hR₀ hΔ hT_mul h0max
      (algoRun_le_alpha_mul_size_of_inPhase1 run
        ((AlgoPhaseState.inPhase1Eff_eq_true_iff st).mp heff).1); omega
  · have := run.phase2_card_finder_R_sub_le hΔ hκ hκ_le hn hdeg hP0_κ (Bool.eq_false_iff.mpr heff)
      hm f_run hno
    have := eight_mul_sq_add_seven_mul_cube_le_card_R wb hR₀ hΔ; omega

end AlgoRunVertexCounts

end VertexCountTheorem

end Papers.arxiv_2512_17790
end
