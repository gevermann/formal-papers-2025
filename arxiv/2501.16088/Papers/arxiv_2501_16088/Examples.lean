module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "Automating the Analysis of Quantitative Automata with QuAK",
   arXiv:2501.16088, https://arxiv.org/abs/2501.16088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16088.LimitAvgReductions
public import Papers.arxiv_2501_16088.ThreePartDecomp
import Mathlib.Tactic

/-!
# Worked Examples from Figures 1 and 3 of the QuAK Paper

This module formalizes the running power-consumption example of Figure 1 (`fig:avgDecomp`,
`main.tex:297-377`) and the library usage example of Figure 3 (`fig:program`, `main.tex:555-578`),
together with non-degenerate intended-domain witnesses for the main definitions and theorems.

## Main definitions

* `Mode`: two-letter operating-mode alphabet `{hi, lo}`.
* `quakA`: the 4-state nondeterministic `LimInfAvg`-automaton $\mathcal{A}$ of Figure 1.
* `quakB`: the 3-state deterministic safety-closure automaton $\mathcal{B}$ of Figure 1.
* `quakC`: the 7-state nondeterministic liveness component $\mathcal{C}$ of Figure 1.

## Main results

* `quakA_not_isDeterministic`: $\mathcal{A}$ is genuinely nondeterministic (`|δ(q3, lo)| = 2`).
* `quakA_val_eq`: exact closed-form evaluation of $\mathcal{A}_{\mathrm{LimInfAvg}}(w)$ and
  $\mathcal{A}_{\mathrm{LimSupAvg}}(w)$ on every infinite word $w \in \{\mathrm{hi},
  \mathrm{lo}\}^\omega$.
* `quakA_topVal_eq` and `quakA_botVal_eq`: $\top_{\mathcal{A}} = 6$ (witness $\mathrm{hi}^\omega$)
  and $\bot_{\mathcal{A}} = 2$ (witness $\mathrm{lo}^\omega$).
* `quakB_eq_safetyClosure`: $\mathcal{B}$ expresses the exact safety closure of $\mathcal{A}$.
* `quakA_safetyLiveness_decomp`: $\mathcal{A}(w) = \min(\mathcal{B}(w), \mathcal{C}(w))$ for all
  $w$ and $\mathcal{C}$ is quantitatively live.
* `quakA_isNonEmpty_five` and `quakA_not_isSafe`: formal verification of the queries in Figure 3
  (`main.tex:555-578`), including the compiling witness showing `isNonEmpty(LimInfAvg, 5)` is `true`
  (noting the slip `false` in `main.tex:557`).
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

section Figure1Automata

/-- Two-letter operating-mode alphabet $\Sigma = \{\textit{hi}, \textit{lo}\}$ (`main.tex:374`). -/
inductive Mode : Type
  | hi : Mode
  | lo : Mode
  deriving DecidableEq

instance : Fintype Mode where
  elems := {.hi, .lo}
  complete x := by cases x <;> simp

instance : Nonempty Mode := ⟨.hi⟩

/-- The 4-state nondeterministic $\mathrm{LimInfAvg}$-automaton $\mathcal{A}$ of Figure 1
(`main.tex:302-318`), with states `0 = q₀`, `1 = q₁`, `2 = q₂`, `3 = q₃`. -/
def quakA : QuantAutomaton Mode (Fin 4) where
  init := 0
  trans q a :=
    match q.1, a with
    | 0, .hi => {(6, 1)}
    | 0, .lo => {(3, 2)}
    | 1, _ => {(6, 1)}
    | 2, .lo => {(2, 2)}
    | 2, .hi => {(5, 3)}
    | 3, .lo => {(3, 2), (4, 3)}
    | _, _ => {(4, 3)}
  total q a := by
    fin_cases q <;> cases a <;> simp

/-- The 3-state deterministic safety-closure automaton $\mathcal{B}$ of Figure 1
(`main.tex:322-334`), with states `0 = q₀`, `1 = q₁`, `2 = q`. -/
def quakB : QuantAutomaton Mode (Fin 3) where
  init := 0
  trans q a :=
    match q.1, a with
    | 0, .hi => {(6, 1)}
    | 0, .lo => {(4, 2)}
    | 1, _ => {(6, 1)}
    | _, _ => {(4, 2)}
  total q a := by
    fin_cases q <;> cases a <;> simp

/-- The 7-state nondeterministic liveness component $\mathcal{C}$ of Figure 1
(`main.tex:339-370`), with states `0 = q₀`, `1 = q₁`, `2 = q₂`, `3 = q₃`, `4 = q'₁`,
`5 = q'₃`, `6 = q_⊥`. -/
def quakC : QuantAutomaton Mode (Fin 7) where
  init := 0
  trans q a :=
    match q.1, a with
    | 0, .hi => {(6, 1)}
    | 0, .lo => {(3, 2)}
    | 1, .hi => {(6, 1), (6, 4)}
    | 1, .lo => {(6, 1)}
    | 2, .lo => {(2, 2)}
    | 2, .hi => {(5, 3)}
    | 3, .hi => {(4, 3), (6, 5)}
    | 3, .lo => {(3, 2), (4, 3)}
    | 4, .hi => {(6, 4), (2, 6)}
    | 4, .lo => {(2, 6)}
    | 5, .hi => {(6, 5), (2, 6)}
    | 5, .lo => {(2, 6)}
    | _, _ => {(2, 6)}
  total q a := by
    fin_cases q <;> cases a <;> simp

/-- `quakA` is genuinely nondeterministic (`δ(q₃, lo) = {(3, q₂), (4, q₃)}` has cardinality 2). -/
theorem quakA_not_isDeterministic : ¬ quakA.IsDeterministic := by
  rw [QuantAutomaton.isDeterministic_iff]
  intro h
  have h3 := h 3 .lo
  have hcard : (quakA.trans 3 .lo).card = 2 := by
    change ({((3 : ℚ), (2 : Fin 4)), (4, 3)} : Finset (ℚ × Fin 4)).card = 2
    decide
  omega

/-- `quakB` is deterministic. -/
theorem quakB_isDeterministic : quakB.IsDeterministic := by
  rw [QuantAutomaton.isDeterministic_iff]
  intro q a
  fin_cases q <;> cases a <;> rfl

/-- Potential on `{q₂, q₃}` of `quakA` proving the sharp upper bound `≤ 4` for all runs after a
leading `lo`. -/
private def quakPot (q : Fin 4) : ℚ :=
  if q.1 = 3 then 1 else 0

private theorem quakPot_two : quakPot 2 = 0 := rfl

private theorem quakPot_three : quakPot 3 = 1 := rfl

private theorem quakA_lo_run_le_four {w : ωSequence Mode} (hw0 : w 0 = .lo) (ρ : Run quakA w) :
    valLimSupAvg ρ.weights ≤ 4 := by
  have hst1 : ρ.states 1 = 2 := by
    have htr := ρ.step 0
    rw [ρ.init_eq, hw0] at htr
    have h : ρ.weights 0 = 3 ∧ ρ.states 1 = 2 := by simpa [quakA] using htr
    exact h.2
  have hstay23 : ∀ k ≥ 1, ρ.states k = 2 ∨ ρ.states k = 3 := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_or_lt_of_le hk with heq | hlt
      · have ht0 : t = 0 := by omega
        subst ht0; exact Or.inl hst1
      · have ht := ih (Nat.lt_succ_iff.1 hlt)
        have htr := ρ.step t
        rcases ht with h2 | h3
        · rw [h2] at htr
          cases hwt : w t <;> rw [hwt] at htr
          · have h : ρ.weights t = 5 ∧ ρ.states (t + 1) = 3 := by simpa [quakA] using htr
            exact Or.inr h.2
          · have h : ρ.weights t = 2 ∧ ρ.states (t + 1) = 2 := by simpa [quakA] using htr
            exact Or.inl h.2
        · rw [h3] at htr
          cases hwt : w t <;> rw [hwt] at htr
          · have h : ρ.weights t = 4 ∧ ρ.states (t + 1) = 3 := by simpa [quakA] using htr
            exact Or.inr h.2
          · have h : (ρ.weights t = 3 ∧ ρ.states (t + 1) = 2) ∨
                (ρ.weights t = 4 ∧ ρ.states (t + 1) = 3) := by simpa [quakA] using htr
            rcases h with ⟨_, h2⟩ | ⟨_, h3'⟩
            · exact Or.inl h2
            · exact Or.inr h3'
  have hpot_step : ∀ k ≥ 1,
      (ρ.weights k : ℝ) ≤ 4 + (quakPot (ρ.states (k + 1)) : ℝ) - (quakPot (ρ.states k) : ℝ) := by
    intro k hk
    have htr := ρ.step k
    rcases hstay23 k hk with h2 | h3
    · rw [h2] at htr ⊢
      cases hwk : w k <;> rw [hwk] at htr
      · have h : ρ.weights k = 5 ∧ ρ.states (k + 1) = 3 := by simpa [quakA] using htr
        rw [h.1, h.2, quakPot_two, quakPot_three]; norm_num
      · have h : ρ.weights k = 2 ∧ ρ.states (k + 1) = 2 := by simpa [quakA] using htr
        rw [h.1, h.2, quakPot_two]; norm_num
    · rw [h3] at htr ⊢
      cases hwk : w k <;> rw [hwk] at htr
      · have h : ρ.weights k = 4 ∧ ρ.states (k + 1) = 3 := by simpa [quakA] using htr
        rw [h.1, h.2, quakPot_three]; norm_num
      · have h : (ρ.weights k = 3 ∧ ρ.states (k + 1) = 2) ∨
            (ρ.weights k = 4 ∧ ρ.states (k + 1) = 3) := by simpa [quakA] using htr
        rcases h with ⟨hw1, hs1⟩ | ⟨hw1, hs1⟩
        · rw [hw1, hs1, quakPot_two, quakPot_three]; norm_num
        · rw [hw1, hs1, quakPot_three]; norm_num
  have hsum_drop : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, ((ρ.weights.drop 1 i : ℚ) : ℝ) ≤
        4 * (n : ℝ) + (quakPot (ρ.states (n + 1)) : ℝ) - (quakPot (ρ.states 1) : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := hpot_step (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      have hdm : ρ.weights.drop 1 m = ρ.weights (m + 1) := by
        change ρ.weights (m + 1) = ρ.weights (m + 1); rfl
      rw [hdm]
      push_cast
      linarith
  have hpot_ub : ∀ q : Fin 4, (0 : ℝ) ≤ (quakPot q : ℝ) ∧ (quakPot q : ℝ) ≤ 1 := fun q ↦ by
    by_cases h : q.1 = 3 <;> simp [quakPot, h]
  have hpref_ub : ∀ n ≥ 1, prefixAvg (ρ.weights.drop 1) n ≤ 4 + 1 / (n : ℝ) := fun n hn ↦ by
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    rw [prefixAvg_eq, div_le_iff₀ hn0]
    have hs := hsum_drop n
    have hp1 := (hpot_ub (ρ.states 1)).1
    have hpn := (hpot_ub (ρ.states (n + 1))).2
    have hne0 : (n : ℝ) ≠ 0 := ne_of_gt hn0
    field_simp
    linarith
  rw [← valLimSupAvg_drop (fun i ↦ (ρ.weight_bounds i).1) (fun i ↦ (ρ.weight_bounds i).2) 1,
    valLimSupAvg_eq]
  have hbd := isBoundedUnder_prefixAvg (x := ρ.weights.drop 1)
    (fun i ↦ (ρ.weight_bounds (i + 1)).1) (fun i ↦ (ρ.weight_bounds (i + 1)).2)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ (4 : ℝ) + 1 / (n : ℝ)) atTop (nhds 4) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_add (4 : ℝ)
  have hev1 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) + 1 / (n : ℝ) < 4 + δ :=
    hlim.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n : ℕ in atTop, prefixAvg (ρ.weights.drop 1) n ≤ 4 + δ :=
    ((eventually_ge_atTop 1).and hev1).mono fun n ⟨h1, h2⟩ ↦ le_trans (hpref_ub n h1) (le_of_lt h2)
  exact limsup_le_of_le hbd.2.isCoboundedUnder_le hev2

/-- Exact closed-form evaluation of `quakA` on every infinite word `w` under both `LimInfAvg` and
`LimSupAvg` (`main.tex:297-318`). -/
theorem quakA_val_eq (w : ωSequence Mode) :
    (w 0 = .hi → quakA.val valLimInfAvg w = 6 ∧ quakA.val valLimSupAvg w = 6) ∧
    (w = ωSequence.const .lo → quakA.val valLimInfAvg w = 2 ∧ quakA.val valLimSupAvg w = 2) ∧
    (w 0 = .lo → (∃ k ≥ 1, w k = .hi) →
      quakA.val valLimInfAvg w = 4 ∧ quakA.val valLimSupAvg w = 4) := by
  have hbI := (valBoundedOn_six quakA).2.2.2.2.1
  have hbS := (valBoundedOn_six quakA).2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro hw0
    have hrun6 : ∀ ρ : Run quakA w, ρ.weights = ωSequence.const 6 := fun ρ ↦ by
      have hst : ∀ k ≥ 1, ρ.states k = 1 := fun k hk ↦ by
        induction k with
        | zero => omega
        | succ t ih =>
          rcases Nat.eq_or_lt_of_le hk with heq | hlt
          · have ht0 : t = 0 := by omega
            subst ht0
            have htr := ρ.step 0; rw [ρ.init_eq, hw0] at htr
            have h : ρ.weights 0 = 6 ∧ ρ.states 1 = 1 := by simpa [quakA] using htr
            exact h.2
          · have ht := ih (Nat.lt_succ_iff.1 hlt)
            have htr := ρ.step t; rw [ht] at htr
            have h : ρ.weights t = 6 ∧ ρ.states (t + 1) = 1 := by simpa [quakA] using htr
            exact h.2
      refine DFunLike.ext _ _ fun k ↦ ?_
      cases k with
      | zero =>
        have htr := ρ.step 0; rw [ρ.init_eq, hw0] at htr
        have h : ρ.weights 0 = 6 ∧ ρ.states 1 = 1 := by simpa [quakA] using htr
        exact h.1
      | succ t =>
        have htr := ρ.step (t + 1); rw [hst (t + 1) (Nat.succ_le_succ (Nat.zero_le t))] at htr
        have h : ρ.weights (t + 1) = 6 ∧ ρ.states (t + 2) = 1 := by simpa [quakA] using htr
        exact h.1
    obtain ⟨ρ⟩ := quakA.nonempty_run w
    have h6I : valLimInfAvg ρ.weights = 6 := by rw [hrun6 ρ, valLimInfAvg_const]; norm_num
    have h6S : valLimSupAvg ρ.weights = 6 := by rw [hrun6 ρ, valLimSupAvg_const]; norm_num
    exact ⟨le_antisymm (quakA.val_le_of_forall_run fun r ↦ by
        rw [hrun6 r, valLimInfAvg_const]; norm_num) (h6I ▸ quakA.le_val_of_run hbI ρ),
      le_antisymm (quakA.val_le_of_forall_run fun r ↦ by
        rw [hrun6 r, valLimSupAvg_const]; norm_num) (h6S ▸ quakA.le_val_of_run hbS ρ)⟩
  · rintro rfl
    have hrun2 : ∀ ρ : Run quakA (ωSequence.const .lo),
        ρ.weights.drop 1 = ωSequence.const 2 := fun ρ ↦ by
      have hst : ∀ k ≥ 1, ρ.states k = 2 := fun k hk ↦ by
        induction k with
        | zero => omega
        | succ t ih =>
          rcases Nat.eq_or_lt_of_le hk with heq | hlt
          · have ht0 : t = 0 := by omega
            subst ht0
            have htr := ρ.step 0; rw [ρ.init_eq] at htr
            have h : ρ.weights 0 = 3 ∧ ρ.states 1 = 2 := by
              simpa [quakA] using htr
            exact h.2
          · have ht := ih (Nat.lt_succ_iff.1 hlt)
            have htr := ρ.step t; rw [ht] at htr
            have h : ρ.weights t = 2 ∧ ρ.states (t + 1) = 2 := by
              simpa [quakA] using htr
            exact h.2
      refine DFunLike.ext _ _ fun k ↦ ?_
      change ρ.weights (k + 1) = 2
      have htr := ρ.step (k + 1); rw [hst (k + 1) (Nat.succ_le_succ (Nat.zero_le k))] at htr
      have h : ρ.weights (k + 1) = 2 ∧ ρ.states (k + 2) = 2 := by
        simpa [quakA] using htr
      exact h.1
    have hval2 : ∀ ρ : Run quakA (ωSequence.const .lo),
        valLimInfAvg ρ.weights = 2 ∧ valLimSupAvg ρ.weights = 2 := fun ρ ↦ by
      rw [← valLimInfAvg_drop (fun i ↦ (ρ.weight_bounds i).1) (fun i ↦ (ρ.weight_bounds i).2) 1,
        ← valLimSupAvg_drop (fun i ↦ (ρ.weight_bounds i).1) (fun i ↦ (ρ.weight_bounds i).2) 1,
        hrun2 ρ, valLimInfAvg_const, valLimSupAvg_const]
      norm_num
    obtain ⟨ρ⟩ := quakA.nonempty_run (ωSequence.const .lo)
    exact ⟨le_antisymm (quakA.val_le_of_forall_run fun r ↦ le_of_eq (hval2 r).1)
        ((hval2 ρ).1 ▸ quakA.le_val_of_run hbI ρ),
      le_antisymm (quakA.val_le_of_forall_run fun r ↦ le_of_eq (hval2 r).2)
        ((hval2 ρ).2 ▸ quakA.le_val_of_run hbS ρ)⟩
  · intro hw0 hhi
    classical
    let k0 := Nat.find hhi
    have hk0_spec : k0 ≥ 1 ∧ w k0 = .hi := Nat.find_spec hhi
    have hk0_min : ∀ i, 1 ≤ i → i < k0 → w i = .lo := fun i hi1 hilt ↦ by
      cases hwi : w i with
      | lo => rfl
      | hi => exact absurd ⟨hi1, hwi⟩ (Nat.find_min hhi hilt)
    let st : ℕ → Fin 4 := fun i ↦ if i = 0 then 0 else if i ≤ k0 then 2 else 3
    let wt : ℕ → ℚ := fun i ↦
      if i = 0 then 3 else if i < k0 then 2 else if i = k0 then 5 else 4
    let ρ4 : Run quakA w :=
      ⟨⟨st⟩, ⟨wt⟩, rfl, fun i ↦ by
        change (wt i, st (i + 1)) ∈ quakA.trans (st i) (w i)
        by_cases h0 : i = 0
        · subst h0
          have h1 : 1 ≤ k0 := hk0_spec.1
          simp [st, wt, h1, hw0, quakA]
        · by_cases hlt : i < k0
          · have hi1 : i + 1 ≤ k0 := hlt
            have hwi := hk0_min i (by omega) hlt
            simp [st, wt, h0, hlt, le_of_lt hlt, hi1, hwi, quakA]
          · by_cases heq : i = k0
            · subst heq
              have hnot : ¬ (k0 + 1 ≤ k0) := by omega
              simp [st, wt, h0, hnot, hk0_spec.2, quakA]
            · have hgt : k0 < i := by omega
              have hn1 : ¬ (i ≤ k0) := by omega
              have hn2 : ¬ (i + 1 ≤ k0) := by omega
              cases w i <;> simp [st, wt, h0, hlt, heq, hn1, hn2, quakA]⟩
    have hdrop4 : ρ4.weights.drop (k0 + 1) = ωSequence.const 4 := DFunLike.ext _ _ fun i ↦ by
      change wt (i + (k0 + 1)) = 4
      dsimp [wt]
      have h2 : ¬ (i + (k0 + 1) < k0) := by omega
      have h3 : i + (k0 + 1) ≠ k0 := by omega
      simp [h2, h3]
    have h4I : valLimInfAvg ρ4.weights = 4 := by
      rw [← valLimInfAvg_drop (fun i ↦ (ρ4.weight_bounds i).1) (fun i ↦ (ρ4.weight_bounds i).2)
        (k0 + 1), hdrop4, valLimInfAvg_const]
      norm_num
    have h4S : valLimSupAvg ρ4.weights = 4 := by
      rw [← valLimSupAvg_drop (fun i ↦ (ρ4.weight_bounds i).1) (fun i ↦ (ρ4.weight_bounds i).2)
        (k0 + 1), hdrop4, valLimSupAvg_const]
      norm_num
    have hubS : quakA.val valLimSupAvg w ≤ 4 :=
      quakA.val_le_of_forall_run fun r ↦ quakA_lo_run_le_four hw0 r
    have hubI : quakA.val valLimInfAvg w ≤ 4 :=
      quakA.val_le_of_forall_run fun r ↦
        le_trans (valLimInfAvg_le_valLimSupAvg (fun i ↦ (r.weight_bounds i).1)
          (fun i ↦ (r.weight_bounds i).2)) (quakA_lo_run_le_four hw0 r)
    exact ⟨le_antisymm hubI (h4I ▸ quakA.le_val_of_run hbI ρ4),
      le_antisymm hubS (h4S ▸ quakA.le_val_of_run hbS ρ4)⟩

/-- Top and bottom values of `quakA` (`main.tex:557-558`): $\top_{\mathcal{A}} = 6$ (attained on
`hi^ω`) and $\bot_{\mathcal{A}} = 2$ (attained on `lo^ω`). -/
theorem quakA_topVal_and_botVal :
    quakA.topVal valLimInfAvg = 6 ∧
    quakA.val valLimInfAvg (ωSequence.const .hi) = 6 ∧
    quakA.botVal valLimInfAvg = 2 ∧
    quakA.val valLimInfAvg (ωSequence.const .lo) = 2 := by
  have hbI := (valBoundedOn_six quakA).2.2.2.2.1
  have hhi : quakA.val valLimInfAvg (ωSequence.const .hi) = 6 :=
    (quakA_val_eq (ωSequence.const .hi)).1 rfl |>.1
  have hlo : quakA.val valLimInfAvg (ωSequence.const .lo) = 2 :=
    (quakA_val_eq (ωSequence.const .lo)).2.1 rfl |>.1
  have hle6 : ∀ w, quakA.val valLimInfAvg w ≤ 6 := fun w ↦ by
    cases hw0 : w 0 with
    | hi => exact le_of_eq ((quakA_val_eq w).1 hw0).1
    | lo =>
      by_cases hhi' : ∃ k ≥ 1, w k = .hi
      · linarith [((quakA_val_eq w).2.2 hw0 hhi').1]
      · push Not at hhi'
        have hconst : w = ωSequence.const .lo := DFunLike.ext _ _ fun k ↦ by
          cases k with
          | zero => exact hw0
          | succ t =>
            cases hwk : w (t + 1) with
            | lo => rfl
            | hi => exact absurd hwk (hhi' (t + 1) (Nat.succ_le_succ (Nat.zero_le t)))
        rw [hconst, hlo]; norm_num
  have hge2 : ∀ w, 2 ≤ quakA.val valLimInfAvg w := fun w ↦ by
    cases hw0 : w 0 with
    | hi => linarith [((quakA_val_eq w).1 hw0).1]
    | lo =>
      by_cases hhi' : ∃ k ≥ 1, w k = .hi
      · linarith [((quakA_val_eq w).2.2 hw0 hhi').1]
      · push Not at hhi'
        have hconst : w = ωSequence.const .lo := DFunLike.ext _ _ fun k ↦ by
          cases k with
          | zero => exact hw0
          | succ t =>
            cases hwk : w (t + 1) with
            | lo => rfl
            | hi => exact absurd hwk (hhi' (t + 1) (Nat.succ_le_succ (Nat.zero_le t)))
        rw [hconst, hlo]
  refine ⟨le_antisymm ?_ ?_, hhi, le_antisymm ?_ ?_, hlo⟩
  · rw [QuantAutomaton.topVal_eq_sSup]
    exact csSup_le ⟨_, ωSequence.const .hi, rfl⟩ (by rintro _ ⟨w, rfl⟩; exact hle6 w)
  · rw [← hhi]; exact (quakA.botVal_le_val_le_topVal hbI _).2
  · rw [← hlo]; exact (quakA.botVal_le_val_le_topVal hbI _).1
  · rw [QuantAutomaton.botVal_eq_sInf]
    exact le_csInf ⟨_, ωSequence.const .lo, rfl⟩ (by rintro _ ⟨w, rfl⟩; exact hge2 w)

/-- Exact evaluation of `quakB`: `6` on words starting with `hi`, and `4` on words starting with
`lo`. -/
theorem quakB_val_eq (w : ωSequence Mode) :
    (w 0 = .hi → quakB.val valLimInfAvg w = 6) ∧
    (w 0 = .lo → quakB.val valLimInfAvg w = 4) := by
  constructor
  · intro hw0
    let ρ : Run quakB w :=
      ⟨0 ::ω ωSequence.const 1, ωSequence.const 6, rfl, fun i ↦ by
        cases i with
        | zero => simp [quakB, hw0]
        | succ k => cases w (k + 1) <;> simp [quakB]⟩
    rw [quakB.val_eq_of_isDeterministic quakB_isDeterministic valLimInfAvg ρ]
    change valLimInfAvg (ωSequence.const 6) = 6
    rw [valLimInfAvg_const]; norm_num
  · intro hw0
    let ρ : Run quakB w :=
      ⟨0 ::ω ωSequence.const 2, ωSequence.const 4, rfl, fun i ↦ by
        cases i with
        | zero => simp [quakB, hw0]
        | succ k => cases w (k + 1) <;> simp [quakB]⟩
    rw [quakB.val_eq_of_isDeterministic quakB_isDeterministic valLimInfAvg ρ]
    change valLimInfAvg (ωSequence.const 4) = 4
    rw [valLimInfAvg_const]; norm_num

/-- `quakB` expresses the exact safety closure of `quakA` under `LimInfAvg` (`fig:avgDecomp`,
`main.tex:374,450-451`). -/
theorem quakB_eq_safetyClosure (w : ωSequence Mode) :
    quakB.val valLimInfAvg w = realSafetyClosure (quakA.val valLimInfAvg) w := by
  have hbA := (valBoundedOn_six quakA).2.2.2.2.1
  have htop6 := quakA_topVal_and_botVal.1
  cases hw0 : w 0 with
  | hi =>
    rw [(quakB_val_eq w).1 hw0]
    apply le_antisymm
    · have hle := le_safetyClosure (quakA.toProperty valLimInfAvg hbA) w
      have hcoe : (quakA.toProperty valLimInfAvg hbA w).1 ≤
          (safetyClosure (quakA.toProperty valLimInfAvg hbA) w).1 := hle
      rw [quakA.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
      have h1 := EReal.coe_le_coe_iff.1 hcoe
      rw [((quakA_val_eq w).1 hw0).1] at h1
      exact h1
    · rw [realSafetyClosure_eq_iInf_iSup]
      refine ciInf_le_of_le ⟨(quakA.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩ 0 ?_
      · have hbdd : BddAbove (Set.range fun w' : ωSequence Mode ↦
            quakA.val valLimInfAvg (w.take k ++ω w')) :=
          ⟨(quakA.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (quakA.val_mem_Icc hbA _).2⟩
        exact le_trans (quakA.val_mem_Icc hbA _).1 (le_ciSup hbdd w)
      · rw [iSup]
        refine csSup_le ⟨_, ωSequence.const .hi, rfl⟩ ?_
        rintro _ ⟨w', rfl⟩
        rw [← htop6]; exact (quakA.botVal_le_val_le_topVal hbA _).2
  | lo =>
    rw [(quakB_val_eq w).2 hw0, realSafetyClosure_eq_iInf_iSup]
    have hsup_ge1 : ∀ k ≥ 1, (⨆ w' : ωSequence Mode, quakA.val valLimInfAvg (w.take k ++ω w')) =
      4 :=
      fun k hk ↦ by
      have hbdd : BddAbove (Set.range fun w' : ωSequence Mode ↦
          quakA.val valLimInfAvg (w.take k ++ω w')) :=
        ⟨(quakA.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (quakA.val_mem_Icc hbA _).2⟩
      apply le_antisymm
      · rw [iSup]
        refine csSup_le ⟨_, ωSequence.const .hi, rfl⟩ ?_
        rintro _ ⟨w', rfl⟩
        have h0' : (w.take k ++ω w') 0 = .lo := by
          rw [appendωSequence_get_lt _ _ (by rw [length_take_eq]; omega),
            getElem_take_eq]; exact hw0
        by_cases hhi' : ∃ j ≥ 1, (w.take k ++ω w') j = .hi
        · exact le_of_eq ((quakA_val_eq _).2.2 h0' hhi').1
        · push Not at hhi'
          have hconst : w.take k ++ω w' = ωSequence.const .lo := DFunLike.ext _ _ fun j ↦ by
            cases j with
            | zero => exact h0'
            | succ t =>
              cases h : (w.take k ++ω w') (t + 1) with
              | lo => rfl
              | hi => exact absurd h (hhi' (t + 1) (Nat.succ_le_succ (Nat.zero_le t)))
          dsimp only; rw [hconst, quakA_topVal_and_botVal.2.2.2]; norm_num
      · refine le_trans ?_ (le_ciSup hbdd (ωSequence.const .hi))
        have h0' : (w.take k ++ω ωSequence.const .hi) 0 = .lo := by
          rw [appendωSequence_get_lt _ _ (by rw [length_take_eq]; omega),
            getElem_take_eq]; exact hw0
        have hk' : (w.take k ++ω ωSequence.const .hi) k = .hi := by
          rw [appendωSequence_get_ge _ _ (by rw [length_take_eq])]; rfl
        exact le_of_eq ((quakA_val_eq _).2.2 h0' ⟨k, hk, hk'⟩).1.symm
    apply le_antisymm
    · refine le_ciInf fun k ↦ ?_
      cases k with
      | zero =>
        have hbdd : BddAbove (Set.range fun w' : ωSequence Mode ↦
            quakA.val valLimInfAvg (w.take 0 ++ω w')) :=
          ⟨(quakA.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (quakA.val_mem_Icc hbA _).2⟩
        refine le_trans ?_ (le_ciSup hbdd (ωSequence.const .hi))
        have heq : w.take 0 ++ω ωSequence.const .hi = ωSequence.const .hi :=
          DFunLike.ext _ _ fun _ ↦ rfl
        rw [heq, quakA_topVal_and_botVal.2.1]; norm_num
      | succ t => rw [hsup_ge1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t))]
    · have hbdd_inf : BddBelow (Set.range fun k ↦
          ⨆ w' : ωSequence Mode, quakA.val valLimInfAvg (w.take k ++ω w')) :=
        ⟨(quakA.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ by
          have hbdd : BddAbove (Set.range fun w' : ωSequence Mode ↦
              quakA.val valLimInfAvg (w.take k ++ω w')) :=
            ⟨(quakA.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (quakA.val_mem_Icc hbA _).2⟩
          exact le_trans (quakA.val_mem_Icc hbA _).1 (le_ciSup hbdd w)⟩
      exact le_trans (ciInf_le hbdd_inf 1) (le_of_eq (hsup_ge1 1 le_rfl))

/-- Figure 1 safety-liveness decomposition (`fig:avgDecomp`, `main.tex:374,450-452`):
`quakA(w) = min(quakB(w), quakC(w))` for all `w` and `quakC` is quantitatively live. -/
theorem quakA_safetyLiveness_decomp :
    (∀ w, quakB.val valLimInfAvg w = realSafetyClosure (quakA.val valLimInfAvg) w) ∧
    (∀ w, quakA.val valLimInfAvg w =
      min (quakB.val valLimInfAvg w) (quakC.val valLimInfAvg w)) ∧
    IsLive (quakC.toProperty valLimInfAvg (valBoundedOn_six quakC).2.2.2.2.1) := by
  have hbA := (valBoundedOn_six quakA).2.2.2.2.1
  have hbC := (valBoundedOn_six quakC).2.2.2.2.1
  -- Embed every run of `quakA` into states `{0, 1, 2, 3}` of `quakC`
  have hAleC : ∀ w, quakA.val valLimInfAvg w ≤ quakC.val valLimInfAvg w := fun w ↦ by
    refine quakA.val_le_of_forall_run fun ρA ↦ ?_
    let emb : Fin 4 → Fin 7 := fun q ↦ ⟨q.1, by omega⟩
    let ρC : Run quakC w :=
      ⟨ρA.states.map emb, ρA.weights, by
          change emb (ρA.states 0) = 0; rw [ρA.init_eq]; rfl,
        fun i ↦ by
          have htr := ρA.step i
          change (ρA.weights i, emb (ρA.states (i + 1))) ∈ quakC.trans (emb (ρA.states i)) (w i)
          generalize hq : ρA.states i = q at htr ⊢
          generalize ha : w i = a at htr ⊢
          fin_cases q <;> cases a
          · have h : ρA.weights i = 6 ∧ ρA.states (i + 1) = 1 := by simpa [quakA] using htr
            rw [h.1, h.2]; simp [quakC, emb]
          · have h : ρA.weights i = 3 ∧ ρA.states (i + 1) = 2 := by simpa [quakA] using htr
            rw [h.1, h.2]; simp [quakC, emb]
          · have h : ρA.weights i = 6 ∧ ρA.states (i + 1) = 1 := by simpa [quakA] using htr
            rw [h.1, h.2]; simp [quakC, emb]
          · have h : ρA.weights i = 6 ∧ ρA.states (i + 1) = 1 := by simpa [quakA] using htr
            rw [h.1, h.2]; simp [quakC, emb]
          · have h : ρA.weights i = 5 ∧ ρA.states (i + 1) = 3 := by simpa [quakA] using htr
            rw [h.1, h.2]; simp [quakC, emb]
          · have h : ρA.weights i = 2 ∧ ρA.states (i + 1) = 2 := by simpa [quakA] using htr
            rw [h.1, h.2]; simp [quakC, emb]
          · have h : ρA.weights i = 4 ∧ ρA.states (i + 1) = 3 := by simpa [quakA] using htr
            rw [h.1, h.2]; simp [quakC, emb]
          · have h : (ρA.weights i = 3 ∧ ρA.states (i + 1) = 2) ∨
                (ρA.weights i = 4 ∧ ρA.states (i + 1) = 3) := by simpa [quakA] using htr
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [quakC, emb]⟩
    exact quakC.le_val_of_run hbC ρC
  -- Every weight in `quakC` is `≤ 6`
  have hC_le6 : ∀ w, quakC.val valLimInfAvg w ≤ 6 := fun w ↦ by
    refine quakC.val_le_of_forall_run fun ρ ↦ ?_
    have hw_le6 : ∀ i, (ρ.weights i : ℝ) ≤ 6 := fun i ↦ by
      have htr := ρ.step i
      generalize hq : ρ.states i = q at htr
      generalize ha : w i = a at htr
      fin_cases q <;> cases a <;>
        (simp only [quakC, Fin.isValue, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at htr)
      all_goals
        first
        | (rcases htr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num)
        | (rw [htr.1]; norm_num)
    exact le_trans (valLimInfAvg_le_valLimSupAvg (fun i ↦ (ρ.weight_bounds i).1)
        (fun i ↦ (ρ.weight_bounds i).2))
      (le_trans (valLimSupAvg_le_valLimSup (fun i ↦ (ρ.weight_bounds i).1)
          (fun i ↦ (ρ.weight_bounds i).2))
        (le_trans (valLimSup_le_valSup (fun i ↦ (ρ.weight_bounds i).1)
            (fun i ↦ (ρ.weight_bounds i).2))
          (valSup_le hw_le6)))
  -- On `const .lo`, `quakC` equals `2`
  have hC_lo : quakC.val valLimInfAvg (ωSequence.const .lo) = 2 := by
    apply le_antisymm
    · refine quakC.val_le_of_forall_run fun ρ ↦ ?_
      have hst : ∀ k ≥ 1, ρ.states k = 2 := fun k hk ↦ by
        induction k with
        | zero => omega
        | succ t ih =>
          rcases Nat.eq_or_lt_of_le hk with heq | hlt
          · have ht0 : t = 0 := by omega
            subst ht0
            have htr := ρ.step 0; rw [ρ.init_eq] at htr
            have h : ρ.weights 0 = 3 ∧ ρ.states 1 = 2 := by
              simpa [quakC] using htr
            exact h.2
          · have ht := ih (Nat.lt_succ_iff.1 hlt)
            have htr := ρ.step t; rw [ht] at htr
            have h : ρ.weights t = 2 ∧ ρ.states (t + 1) = 2 := by
              simpa [quakC] using htr
            exact h.2
      have hdrop : ρ.weights.drop 1 = ωSequence.const 2 := DFunLike.ext _ _ fun k ↦ by
        change ρ.weights (k + 1) = 2
        have htr := ρ.step (k + 1); rw [hst (k + 1) (Nat.succ_le_succ (Nat.zero_le k))] at htr
        have h : ρ.weights (k + 1) = 2 ∧ ρ.states (k + 2) = 2 := by
          simpa [quakC] using htr
        exact h.1
      rw [← valLimInfAvg_drop (fun i ↦ (ρ.weight_bounds i).1) (fun i ↦ (ρ.weight_bounds i).2) 1,
        hdrop, valLimInfAvg_const]
      norm_num
    · rw [← quakA_topVal_and_botVal.2.2.2]; exact hAleC _
  -- From every finite prefix `u`, `u ++ω const .hi` achieves value `6` in `quakC`
  have hC_ext6 : ∀ u : List Mode, quakC.val valLimInfAvg (u ++ω ωSequence.const .hi) = 6 := by
    intro u
    apply le_antisymm (hC_le6 _)
    cases u with
    | nil =>
      have hconst : ([] : List Mode) ++ω ωSequence.const .hi = ωSequence.const .hi :=
        DFunLike.ext _ _ fun _ ↦ rfl
      rw [hconst, ← quakA_topVal_and_botVal.2.1]; exact hAleC _
    | cons a u' =>
      cases a with
      | hi =>
        have h0 : ((Mode.hi :: u') ++ω ωSequence.const .hi) 0 = .hi := rfl
        have hA6 := ((quakA_val_eq _).1 h0).1
        rw [← hA6]; exact hAleC _
      | lo =>
        let wtot := (Mode.lo :: u') ++ω ωSequence.const .hi
        -- Deterministic helper run: stay in `{2, 3}` during `u'`, then enter `5` via `hi:6`
        let stepA : Fin 7 → Mode → ℚ × Fin 7 := fun q m ↦
          match q.1, m with
          | 0, .lo => (3, 2)
          | 2, .lo => (2, 2)
          | 2, .hi => (5, 3)
          | 3, .lo => (4, 3)
          | 3, .hi => (4, 3)
          | _, _ => (6, 5)
        let stPre : ℕ → Fin 7 := fun n ↦
          Nat.rec 0 (fun i q ↦ (stepA q (wtot i)).2) n
        have hpre23 : ∀ n ≥ 1, stPre n = 2 ∨ stPre n = 3 := fun n hn ↦ by
          induction n with
          | zero => omega
          | succ t ih =>
            rcases Nat.eq_or_lt_of_le hn with heq | hlt
            · have ht0 : t = 0 := by omega
              subst ht0
              have hw0 : wtot 0 = .lo := rfl
              change (stepA 0 (wtot 0)).2 = 2 ∨ _
              rw [hw0]; left; rfl
            · rcases ih (Nat.lt_succ_iff.1 hlt) with h2 | h3
              · change (stepA (stPre t) (wtot t)).2 = 2 ∨ (stepA (stPre t) (wtot t)).2 = 3
                rw [h2]; cases wtot t <;> simp [stepA]
              · change (stepA (stPre t) (wtot t)).2 = 2 ∨ (stepA (stPre t) (wtot t)).2 = 3
                rw [h3]; cases wtot t <;> simp [stepA]
        let N := (Mode.lo :: u').length
        have hN1 : 1 ≤ N := by simp [N]
        have hwt_hi : ∀ k ≥ N, wtot k = .hi := fun k hk ↦ by
          dsimp [wtot]; rw [appendωSequence_get_ge _ _ hk]; rfl
        let st : ℕ → Fin 7 := fun k ↦
          if k ≤ N then stPre k
          else if k = N + 1 then (if (stPre N).1 = 2 then 3 else 5)
          else 5
        let wt : ℕ → ℚ := fun k ↦
          if k < N then (stepA (stPre k) (wtot k)).1
          else if k = N then (if (stPre N).1 = 2 then 5 else 6)
          else 6
        let ρ6 : Run quakC wtot :=
          ⟨⟨st⟩, ⟨wt⟩, by simp [st, stPre, quakC], fun k ↦ by
            change (wt k, st (k + 1)) ∈ quakC.trans (st k) (wtot k)
            by_cases hk : k < N
            · have hk1 : k + 1 ≤ N := hk
              simp only [st, wt, hk, le_of_lt hk, hk1, ↓reduceIte]
              cases k with
              | zero =>
                have hw0 : wtot 0 = .lo := rfl
                change (stepA 0 (wtot 0)) ∈ quakC.trans 0 (wtot 0)
                rw [hw0]; simp [stepA, quakC]
              | succ t =>
                rcases hpre23 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) with h2 | h3
                · change stepA (stPre (t + 1)) (wtot (t + 1)) ∈
                    quakC.trans (stPre (t + 1)) (wtot (t + 1))
                  rw [h2]; cases wtot (t + 1) <;> simp [stepA, quakC]
                · change stepA (stPre (t + 1)) (wtot (t + 1)) ∈
                    quakC.trans (stPre (t + 1)) (wtot (t + 1))
                  rw [h3]; cases wtot (t + 1) <;> simp [stepA, quakC]
            · by_cases hkeq : k = N
              · subst hkeq
                have hnot1 : ¬ (N + 1 ≤ N) := by omega
                have hwhi := hwt_hi N le_rfl
                simp only [st, wt, hk, le_rfl, hnot1, ↓reduceIte, hwhi]
                rcases hpre23 N hN1 with h2 | h3
                · simp [h2, quakC]
                · simp [h3, quakC]
              · have hgt : N < k := by omega
                have hn1 : ¬ (k ≤ N) := by omega
                have hn2 : ¬ (k + 1 ≤ N) := by omega
                have hn3 : k + 1 ≠ N + 1 := by omega
                have hwhi := hwt_hi k (le_of_lt hgt)
                simp only [st, wt, hk, hkeq, hn1, hn2, hn3, ↓reduceIte, hwhi]
                by_cases hk1 : k = N + 1
                · simp only [hk1, ↓reduceIte]
                  rcases hpre23 N hN1 with h2 | h3
                  · simp [h2, quakC]
                  · simp [h3, quakC]
                · simp [hk1, quakC]⟩
        have hdrop6 : ρ6.weights.drop (N + 1) = ωSequence.const 6 := DFunLike.ext _ _ fun k ↦ by
          change wt (k + (N + 1)) = 6
          dsimp [wt]
          have h1 : ¬ (k + (N + 1) < N) := by omega
          have h2 : k + (N + 1) ≠ N := by omega
          simp [h1, h2]
        have hval6 : valLimInfAvg ρ6.weights = 6 := by
          rw [← valLimInfAvg_drop (fun i ↦ (ρ6.weight_bounds i).1) (fun i ↦ (ρ6.weight_bounds i).2)
            (N + 1), hdrop6, valLimInfAvg_const]
          norm_num
        rw [← hval6]; exact quakC.le_val_of_run hbC ρ6
  have hC_top : quakC.topVal valLimInfAvg = 6 := by
    apply le_antisymm
    · rw [QuantAutomaton.topVal_eq_sSup]
      exact csSup_le ⟨_, ωSequence.const .hi, rfl⟩ (by rintro _ ⟨w, rfl⟩; exact hC_le6 w)
    · have h0 := hC_ext6 []
      rw [← h0]; exact (quakC.botVal_le_val_le_topVal hbC _).2
  refine ⟨quakB_eq_safetyClosure, ?_, ?_⟩
  · intro w
    cases hw0 : w 0 with
    | hi =>
      have hA := ((quakA_val_eq w).1 hw0).1
      have hB := (quakB_val_eq w).1 hw0
      have hC : quakC.val valLimInfAvg w = 6 := le_antisymm (hC_le6 w) (hA ▸ hAleC w)
      rw [hA, hB, hC, min_self]
    | lo =>
      by_cases hhi' : ∃ k ≥ 1, w k = .hi
      · have hA := ((quakA_val_eq w).2.2 hw0 hhi').1
        have hB := (quakB_val_eq w).2 hw0
        have hC_ge : 4 ≤ quakC.val valLimInfAvg w := hA ▸ hAleC w
        rw [hA, hB, min_eq_left hC_ge]
      · push Not at hhi'
        have hconst : w = ωSequence.const .lo := DFunLike.ext _ _ fun k ↦ by
          cases k with
          | zero => exact hw0
          | succ t =>
            cases hwk : w (t + 1) with
            | lo => rfl
            | hi => exact absurd hwk (hhi' (t + 1) (Nat.succ_le_succ (Nat.zero_le t)))
        rw [hconst, quakA_topVal_and_botVal.2.2.2, (quakB_val_eq _).2 rfl, hC_lo]
        norm_num
  · rw [(isLive_automaton_iff_six quakC).2.2.2.2.1]
    intro w
    rw [hC_top, realSafetyClosure_eq_iInf_iSup]
    apply le_antisymm
    · refine ciInf_le_of_le ⟨(quakC.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩ 0 ?_
      · have hbdd : BddAbove (Set.range fun w' : ωSequence Mode ↦
            quakC.val valLimInfAvg (w.take k ++ω w')) :=
          ⟨(quakC.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (quakC.val_mem_Icc hbC _).2⟩
        exact le_trans (quakC.val_mem_Icc hbC _).1 (le_ciSup hbdd w)
      · rw [iSup]
        refine csSup_le ⟨_, ωSequence.const .hi, rfl⟩ ?_
        rintro _ ⟨w', rfl⟩; exact hC_le6 _
    · refine le_ciInf fun k ↦ ?_
      have hbdd : BddAbove (Set.range fun w' : ωSequence Mode ↦
          quakC.val valLimInfAvg (w.take k ++ω w')) :=
        ⟨(quakC.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (quakC.val_mem_Icc hbC _).2⟩
      rw [← hC_ext6 (w.take k)]
      exact le_ciSup hbdd (ωSequence.const .hi)

/-- Figure 3 (`fig:program`, `main.tex:557,568`): `quakA` IS nonempty for threshold `5` under
`LimInfAvg`, witnessed by the ultimately periodic word `hi^ω` (`u = [hi], v = [hi]`) with
`quakA(hi^ω) = 6 ≥ 5`. (This formally documents the slip in `main.tex:557` stating `false`.) -/
theorem quakA_isNonEmpty_five :
    quakA.IsNonEmpty valLimInfAvg 5 ∧
    IsUltimatelyPeriodic (ωSequence.const Mode.hi) ∧
    (5 : ℝ) ≤ quakA.val valLimInfAvg (ωSequence.const Mode.hi) := by
  have hup : IsUltimatelyPeriodic (ωSequence.const Mode.hi) := by
    rw [isUltimatelyPeriodic_iff]
    refine ⟨[Mode.hi], [Mode.hi], List.cons_ne_nil _ _, DFunLike.ext _ _ fun k ↦ ?_⟩
    cases k with
    | zero => rfl
    | succ t => simp [periodicWord_apply]
  have h6 : quakA.val valLimInfAvg (ωSequence.const Mode.hi) = 6 :=
    quakA_topVal_and_botVal.2.1
  have hge5 : (5 : ℝ) ≤ quakA.val valLimInfAvg (ωSequence.const Mode.hi) := by rw [h6]; norm_num
  exact ⟨(quakA.isNonEmpty_iff valLimInfAvg 5).2 ⟨ωSequence.const Mode.hi, hge5⟩, hup, hge5⟩

/-- Figure 3 (`fig:program`, `main.tex:558,569`): `quakA` is NOT safe under `LimInfAvg`, witnessed
by the ultimately periodic word `lo^ω` (`u = [lo], v = [lo]`) where `quakA(lo^ω) = 2 < 4 =
quakB(lo^ω) = SafetyCl(quakA)(lo^ω)`. -/
theorem quakA_not_isSafe :
    ¬ IsSafe (quakA.toProperty valLimInfAvg (valBoundedOn_six quakA).2.2.2.2.1) ∧
    IsUltimatelyPeriodic (ωSequence.const Mode.lo) ∧
    quakA.val valLimInfAvg (ωSequence.const Mode.lo) <
      realSafetyClosure (quakA.val valLimInfAvg) (ωSequence.const Mode.lo) := by
  have hup : IsUltimatelyPeriodic (ωSequence.const Mode.lo) := by
    rw [isUltimatelyPeriodic_iff]
    refine ⟨[Mode.lo], [Mode.lo], List.cons_ne_nil _ _, DFunLike.ext _ _ fun k ↦ ?_⟩
    cases k with
    | zero => rfl
    | succ t => simp [periodicWord_apply]
  have hlt : quakA.val valLimInfAvg (ωSequence.const Mode.lo) <
      realSafetyClosure (quakA.val valLimInfAvg) (ωSequence.const Mode.lo) := by
    rw [quakA_topVal_and_botVal.2.2.2, ← quakB_eq_safetyClosure, (quakB_val_eq _).2 rfl]
    norm_num
  refine ⟨?_, hup, hlt⟩
  intro hsafe
  have heq := (isSafe_iff_eq_safetyClosure _).1 hsafe (ωSequence.const Mode.lo)
  have hcoe := congrArg Subtype.val heq
  rw [quakA.coe_toProperty, coe_safetyClosure_toProperty, EReal.coe_eq_coe_iff] at hcoe
  linarith

end Figure1Automata

end Papers.arxiv_2501_16088
