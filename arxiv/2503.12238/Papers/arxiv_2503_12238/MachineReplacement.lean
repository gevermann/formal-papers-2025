module

public import Papers.arxiv_2503_12238.BilinearSOCP

/-!
# Machine Replacement Problem (Section 4)

Formalization of the machine replacement constrained Markov decision process (CMDP) and its
generalized polyhedral–second-order cone transition uncertainty set `\mathfrak{U}` from Section 4
(`\label{Machine replacement problem}`, lines 410–579) of V Varagapriya,
*Transition Uncertainties in Constrained Markov Decision Models: A Robust Optimization Approach*
(arXiv:2503.12238).

## Main declarations

- **Observed transition kernels (`\eqref{observed_TPMs}`, lines 413–440)**:
  `MachineAction`, `mrObservedProb`, `mrObservedProb_nonneg`, `mrObservedProb_sum_eq_one`,
  `mrObservedProb_le_one`, `mrObservedProb_seven_a0`, `mrObservedProb_seven_a1`.
- **Machine replacement uncertainty set (`\eqref{Uncertainty_set_MR}`, lines 452–478)**:
  `mrLowerBound`, `mrUpperBound`, `mrUncertaintySet`, `mrUncertaintySet_isPolyFeasible_iff`,
  `mrUncertaintySet_isFeasible_iff`, `mrUncertaintySet_isStrictlySOCFeasible`.
- **7-state numerical instance and bilinear-SOCP reformulations (lines 560–568)**:
  `mrCostVec7`, `mrConstraintCost7`, `mrCMDP7`, `mrCMDP7_startS1`,
  `mrCMDP7_eq_bilinearSOCP`, `mrCMDP7_startS1_minTransition_pos`,
  `mrCMDP7_startS1_eq_altBilinearSOCP`.

## Source correspondence

Corresponds to `sn-article.tex`, Section 4 (lines 410–579):
- State space `S = \{s^1, \ldots, s^n\}` (`n \ge 7`) and action space
  `A = \{a^1 \text{ (do not repair)}, a^2 \text{ (repair)}\}` (line 413): `Fin n` (0-indexed:
  `0` corresponds to `s^1`, `n - 2` to `s^{n-1}`, `n - 1` to `s^n`) and `MachineAction := Fin 2`.
- Observed transition matrices `\bar{P}(a^1)` and `\bar{P}(a^2)` (`\eqref{observed_TPMs}`,
  lines 413–440): `mrObservedProb`, verified row-by-row for `n = 7` in
  `mrObservedProb_seven_a0` and `mrObservedProb_seven_a1`.
- Uncertainty set `\mathfrak{U}` (`\eqref{Uncertainty_set_MR}`, lines 452–478) combining
  state-`s^{n-1}` bounds and coupled constraint `\eqref{constr_n-1_state}`, state-`s^i`
  (`3 \le i \le n - 2`) bounds `\eqref{constr_3_n_2_state}`, scaled box bounds
  `\eqref{constr_all_states_scale}`, zero-sum simplex constraints `\eqref{constr_sum_0}`, and
  Euclidean norm balls `\eqref{Norm_constraint}`: `mrUncertaintySet`, proved strictly SOC
  feasible (`TransitionUncertaintySet.IsStrictlySOCFeasible`) for `y(s) > 0` via `u = 0`.
- 7-state parameters (`\alpha = 0.6`, `\gamma = e_{s^1}`, `\xi_1 = 170`, running costs `c` and
  `d^1`, lines 560–568): `mrCMDP7`, `mrCMDP7_startS1`, instantiating Theorem 1
  (`mrCMDP7_eq_bilinearSOCP`) and Appendix A Theorem 2 (`mrCMDP7_startS1_eq_altBilinearSOCP`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2503_12238

/-! ### 1. Observed Transition Kernel (`\eqref{observed_TPMs}`, lines 413–440) -/

/-- Binary action space `A = \{a^1 \text{ (do not repair)}, a^2 \text{ (repair)}\}` (line 413). -/
abbrev MachineAction := Fin 2

/-- Observed transition probabilities `\bar{p}(s^{j+1} \mid s^{i+1}, a^1)` under action `a^1`
("do not repair") for `n \ge 7` states (`\eqref{observed_TPMs}`, lines 419–428). -/
def mrObservedProbA0 (n : ℕ) (s s' : Fin n) : ℝ :=
  if s.val = 0 then
    if s'.val = 0 then 0.3
    else if s'.val = 1 then 0.6
    else if s'.val = n - 2 then 0.1
    else 0
  else if 1 ≤ s.val ∧ s.val ≤ n - 5 then
    if s'.val = s.val - 1 then 0.05
    else if s'.val = s.val then 0.2
    else if s'.val = s.val + 1 then 0.6
    else if s'.val = s.val + 2 then 0.05
    else if s'.val = n - 2 then 0.1
    else 0
  else if s.val = n - 4 then
    if s'.val = n - 5 then 0.1
    else if s'.val = n - 4 then 0.2
    else if s'.val = n - 3 then 0.6
    else if s'.val = n - 2 then 0.1
    else 0
  else if s.val = n - 3 then
    if s'.val = n - 4 then 0.1
    else if s'.val = n - 3 then 0.8
    else if s'.val = n - 1 then 0.1
    else 0
  else if s.val = n - 2 then
    if s'.val = 0 then 0.8
    else if s'.val = n - 2 then 0.2
    else 0
  else if s.val = n - 1 then
    if s'.val = n - 3 then 0.1
    else if s'.val = n - 2 then 0.1
    else if s'.val = n - 1 then 0.8
    else 0
  else 0

/-- Observed transition probabilities `\bar{p}(s^{j+1} \mid s^{i+1}, a^2)` under action `a^2`
("repair") for `n \ge 7` states (`\eqref{observed_TPMs}`, lines 429–439). -/
def mrObservedProbA1 (n : ℕ) (s s' : Fin n) : ℝ :=
  if s.val = 0 then
    if s'.val = 0 then 0.7
    else if s'.val = 1 then 0.3
    else 0
  else if 1 ≤ s.val ∧ s.val ≤ n - 5 then
    if s'.val = s.val - 1 then 0.7
    else if s'.val = s.val then 0.15
    else if s'.val = s.val + 1 then 0.05
    else if s'.val = s.val + 2 then 0.05
    else if s'.val = n - 2 then 0.05
    else 0
  else if s.val = n - 4 then
    if s'.val = n - 5 then 0.7
    else if s'.val = n - 4 then 0.2
    else if s'.val = n - 3 then 0.05
    else if s'.val = n - 2 then 0.05
    else 0
  else if s.val = n - 3 then
    if s'.val = n - 4 then 0.7
    else if s'.val = n - 3 then 0.25
    else if s'.val = n - 1 then 0.05
    else 0
  else if s.val = n - 2 then
    if s'.val = 0 then 0.1
    else if s'.val = n - 2 then 0.9
    else 0
  else if s.val = n - 1 then
    if s'.val = 0 then 0.05
    else if s'.val = n - 2 then 0.6
    else if s'.val = n - 1 then 0.35
    else 0
  else 0

/-- Observed transition probability `\bar{p}(s^{j+1} \mid s^{i+1}, a^{m+1})` for `n \ge 7` states
(`\eqref{observed_TPMs}`, lines 413–440). -/
def mrObservedProb (n : ℕ) (s : Fin n) (a : MachineAction) (s' : Fin n) : ℝ :=
  if a.val = 0 then mrObservedProbA0 n s s' else mrObservedProbA1 n s s'

private lemma ite_nonneg {p : Prop} [Decidable p] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ if p then a else b := by
  split_ifs <;> assumption

private lemma mrObservedProbA0_nonneg (n : ℕ) (s s' : Fin n) : 0 ≤ mrObservedProbA0 n s s' := by
  unfold mrObservedProbA0
  repeat' apply ite_nonneg
  all_goals norm_num

private lemma mrObservedProbA1_nonneg (n : ℕ) (s s' : Fin n) : 0 ≤ mrObservedProbA1 n s s' := by
  unfold mrObservedProbA1
  repeat' apply ite_nonneg
  all_goals norm_num

theorem mrObservedProb_nonneg (n : ℕ) (s : Fin n) (a : MachineAction) (s' : Fin n) :
    0 ≤ mrObservedProb n s a s' := by
  unfold mrObservedProb
  exact ite_nonneg (mrObservedProbA0_nonneg n s s') (mrObservedProbA1_nonneg n s s')

private lemma sum_fin_eq_of_support₅ {n : ℕ} (f : Fin n → ℝ)
    (j₁ j₂ j₃ j₄ j₅ : Fin n)
    (h12 : j₁.val ≠ j₂.val) (h13 : j₁.val ≠ j₃.val) (h14 : j₁.val ≠ j₄.val)
    (h15 : j₁.val ≠ j₅.val) (h23 : j₂.val ≠ j₃.val) (h24 : j₂.val ≠ j₄.val)
    (h25 : j₂.val ≠ j₅.val) (h34 : j₃.val ≠ j₄.val) (h35 : j₃.val ≠ j₅.val)
    (h45 : j₄.val ≠ j₅.val)
    (hsupp : ∀ j : Fin n, j.val ≠ j₁.val → j.val ≠ j₂.val → j.val ≠ j₃.val →
      j.val ≠ j₄.val → j.val ≠ j₅.val → f j = 0) :
    ∑ j : Fin n, f j = f j₁ + f j₂ + f j₃ + f j₄ + f j₅ := by
  have f12 : j₁ ≠ j₂ := fun h ↦ h12 (congrArg Fin.val h)
  have f13 : j₁ ≠ j₃ := fun h ↦ h13 (congrArg Fin.val h)
  have f14 : j₁ ≠ j₄ := fun h ↦ h14 (congrArg Fin.val h)
  have f15 : j₁ ≠ j₅ := fun h ↦ h15 (congrArg Fin.val h)
  have f23 : j₂ ≠ j₃ := fun h ↦ h23 (congrArg Fin.val h)
  have f24 : j₂ ≠ j₄ := fun h ↦ h24 (congrArg Fin.val h)
  have f25 : j₂ ≠ j₅ := fun h ↦ h25 (congrArg Fin.val h)
  have f34 : j₃ ≠ j₄ := fun h ↦ h34 (congrArg Fin.val h)
  have f35 : j₃ ≠ j₅ := fun h ↦ h35 (congrArg Fin.val h)
  have f45 : j₄ ≠ j₅ := fun h ↦ h45 (congrArg Fin.val h)
  have hsub : ({j₁, j₂, j₃, j₄, j₅} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.mem_insert, Finset.mem_singleton, f12, f13, f14, f15, f23, f24, f25,
      f34, f35, f45, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, or_self]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hsupp j
      (fun h ↦ hj.1 (Fin.ext h))
      (fun h ↦ hj.2.1 (Fin.ext h))
      (fun h ↦ hj.2.2.1 (Fin.ext h))
      (fun h ↦ hj.2.2.2.1 (Fin.ext h))
      (fun h ↦ hj.2.2.2.2 (Fin.ext h))

private lemma mrObservedProbA0_sum_eq_one {n : ℕ} (hn : 7 ≤ n) (s : Fin n) :
    ∑ s' : Fin n, mrObservedProbA0 n s s' = 1 := by
  by_cases hs0 : s.val = 0
  · rw [sum_fin_eq_of_support₅ _ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      ⟨3, by omega⟩ ⟨n - 2, by omega⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
    · have t1 : mrObservedProbA0 n s ⟨0, by omega⟩ = 0.3 := by
        simp [mrObservedProbA0, hs0]
      have t2 : mrObservedProbA0 n s ⟨1, by omega⟩ = 0.6 := by
        simp [mrObservedProbA0, hs0]
      have t3 : mrObservedProbA0 n s ⟨2, by omega⟩ = 0 := by
        simp only [mrObservedProbA0, ite_eq_left hs0]
        split_ifs <;> (solve | norm_num | contradiction | omega)
      have t4 : mrObservedProbA0 n s ⟨3, by omega⟩ = 0 := by
        simp only [mrObservedProbA0, ite_eq_left hs0]
        split_ifs <;> (solve | norm_num | contradiction | omega)
      have t5 : mrObservedProbA0 n s ⟨n - 2, by omega⟩ = 0.1 := by
        simp only [mrObservedProbA0, ite_eq_left hs0]
        split_ifs <;> (solve | norm_num | omega)
      rw [t1, t2, t3, t4, t5]; norm_num
    · intro j hj1 hj2 _ _ hj5
      dsimp only at hj1 hj2 hj5
      simp [mrObservedProbA0, hs0, hj1, hj2, hj5]
  · by_cases hsmid : 1 ≤ s.val ∧ s.val ≤ n - 5
    · rw [sum_fin_eq_of_support₅ _
        ⟨s.val - 1, by omega⟩ ⟨s.val, s.isLt⟩ ⟨s.val + 1, by omega⟩
        ⟨s.val + 2, by omega⟩ ⟨n - 2, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      · have t1 : mrObservedProbA0 n s ⟨s.val - 1, by omega⟩ = 0.05 := by
          simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_left hsmid]
          split_ifs <;> norm_num
        have t2 : mrObservedProbA0 n s ⟨s.val, s.isLt⟩ = 0.2 := by
          simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_left hsmid]
          split_ifs <;> (solve | norm_num | omega)
        have t3 : mrObservedProbA0 n s ⟨s.val + 1, by omega⟩ = 0.6 := by
          simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_left hsmid]
          split_ifs <;> (solve | norm_num | omega)
        have t4 : mrObservedProbA0 n s ⟨s.val + 2, by omega⟩ = 0.05 := by
          simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_left hsmid]
          split_ifs <;> (solve | norm_num | omega)
        have t5 : mrObservedProbA0 n s ⟨n - 2, by omega⟩ = 0.1 := by
          simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_left hsmid]
          split_ifs <;> (solve | norm_num | omega)
        rw [t1, t2, t3, t4, t5]; norm_num
      · intro j hj1 hj2 hj3 hj4 hj5
        dsimp only at hj1 hj2 hj3 hj4 hj5
        simp [mrObservedProbA0, hs0, hsmid, hj1, hj2, hj3, hj4, hj5]
    · by_cases hsn4 : s.val = n - 4
      · rw [sum_fin_eq_of_support₅ _
          ⟨n - 5, by omega⟩ ⟨n - 4, by omega⟩ ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        · have t1 : mrObservedProbA0 n s ⟨n - 5, by omega⟩ = 0.1 := by
            simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4]
            split_ifs <;> norm_num
          have t2 : mrObservedProbA0 n s ⟨n - 4, by omega⟩ = 0.2 := by
            simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4]
            split_ifs <;> (solve | norm_num | omega)
          have t3 : mrObservedProbA0 n s ⟨n - 3, by omega⟩ = 0.6 := by
            simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4]
            split_ifs <;> (solve | norm_num | omega)
          have t4 : mrObservedProbA0 n s ⟨n - 2, by omega⟩ = 0.1 := by
            simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4]
            split_ifs <;> (solve | norm_num | omega)
          have t5 : mrObservedProbA0 n s ⟨n - 1, by omega⟩ = 0 := by
            simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4]
            split_ifs <;> (solve | norm_num | omega)
          rw [t1, t2, t3, t4, t5]; norm_num
        · intro j hj1 hj2 hj3 hj4 _
          dsimp only at hj1 hj2 hj3 hj4
          simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4,
            hj1, hj2, hj3, hj4, ↓reduceIte]
      · by_cases hsn3 : s.val = n - 3
        · rw [sum_fin_eq_of_support₅ _
            ⟨0, by omega⟩ ⟨n - 4, by omega⟩ ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega)]
          · have t1 : mrObservedProbA0 n s ⟨0, by omega⟩ = 0 := by
              simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_left hsn3]
              split_ifs <;> (solve | norm_num | omega)
            have t2 : mrObservedProbA0 n s ⟨n - 4, by omega⟩ = 0.1 := by
              simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_left hsn3]
              split_ifs <;> norm_num
            have t3 : mrObservedProbA0 n s ⟨n - 3, by omega⟩ = 0.8 := by
              simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_left hsn3]
              split_ifs <;> (solve | norm_num | omega)
            have t4 : mrObservedProbA0 n s ⟨n - 2, by omega⟩ = 0 := by
              simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_left hsn3]
              split_ifs <;> (solve | norm_num | omega)
            have t5 : mrObservedProbA0 n s ⟨n - 1, by omega⟩ = 0.1 := by
              simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_left hsn3]
              split_ifs <;> (solve | norm_num | omega)
            rw [t1, t2, t3, t4, t5]; norm_num
          · intro j _ hj2 hj3 _ hj5
            dsimp only at hj2 hj3 hj5
            simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
              ite_eq_right hsn4, ite_eq_left hsn3, hj2, hj3, hj5, ↓reduceIte]
        · by_cases hsn2 : s.val = n - 2
          · rw [sum_fin_eq_of_support₅ _
              ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨n - 2, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) (by dsimp; omega)]
            · have t1 : mrObservedProbA0 n s ⟨0, by omega⟩ = 0.8 := by
                simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2]
                split_ifs <;> norm_num
              have t2 : mrObservedProbA0 n s ⟨1, by omega⟩ = 0 := by
                simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2]
                split_ifs <;> (solve | norm_num | contradiction | omega)
              have t3 : mrObservedProbA0 n s ⟨2, by omega⟩ = 0 := by
                simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2]
                split_ifs <;> (solve | norm_num | contradiction | omega)
              have t4 : mrObservedProbA0 n s ⟨3, by omega⟩ = 0 := by
                simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2]
                split_ifs <;> (solve | norm_num | contradiction | omega)
              have t5 : mrObservedProbA0 n s ⟨n - 2, by omega⟩ = 0.2 := by
                simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2]
                split_ifs <;> (solve | norm_num | omega)
              rw [t1, t2, t3, t4, t5]; norm_num
            · intro j hj1 _ _ _ hj5
              dsimp only at hj1 hj5
              simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2, hj1, hj5, ↓reduceIte]
          · have hsn1 : s.val = n - 1 := by omega
            rw [sum_fin_eq_of_support₅ _
              ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) (by dsimp; omega)]
            · have t1 : mrObservedProbA0 n s ⟨0, by omega⟩ = 0 := by
                simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1]
                split_ifs <;> (solve | norm_num | omega)
              have t2 : mrObservedProbA0 n s ⟨1, by omega⟩ = 0 := by
                simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1]
                split_ifs <;> (solve | norm_num | omega)
              have t3 : mrObservedProbA0 n s ⟨n - 3, by omega⟩ = 0.1 := by
                simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1]
                split_ifs <;> norm_num
              have t4 : mrObservedProbA0 n s ⟨n - 2, by omega⟩ = 0.1 := by
                simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1]
                split_ifs <;> norm_num
              have t5 : mrObservedProbA0 n s ⟨n - 1, by omega⟩ = 0.8 := by
                simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1]
                split_ifs <;> (solve | norm_num | omega)
              rw [t1, t2, t3, t4, t5]; norm_num
            · intro j _ _ hj3 hj4 hj5
              dsimp only at hj3 hj4 hj5
              simp only [mrObservedProbA0, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1,
                hj3, hj4, hj5, ↓reduceIte]

private lemma mrObservedProbA1_sum_eq_one {n : ℕ} (hn : 7 ≤ n) (s : Fin n) :
    ∑ s' : Fin n, mrObservedProbA1 n s s' = 1 := by
  by_cases hs0 : s.val = 0
  · rw [sum_fin_eq_of_support₅ _ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      ⟨3, by omega⟩ ⟨n - 2, by omega⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
    · have t1 : mrObservedProbA1 n s ⟨0, by omega⟩ = 0.7 := by
        simp [mrObservedProbA1, hs0]
      have t2 : mrObservedProbA1 n s ⟨1, by omega⟩ = 0.3 := by
        simp [mrObservedProbA1, hs0]
      have t3 : mrObservedProbA1 n s ⟨2, by omega⟩ = 0 := by
        simp only [mrObservedProbA1, ite_eq_left hs0]
        split_ifs <;> (solve | norm_num | contradiction)
      have t4 : mrObservedProbA1 n s ⟨3, by omega⟩ = 0 := by
        simp only [mrObservedProbA1, ite_eq_left hs0]
        split_ifs <;> (solve | norm_num | contradiction)
      have t5 : mrObservedProbA1 n s ⟨n - 2, by omega⟩ = 0 := by
        simp only [mrObservedProbA1, ite_eq_left hs0]
        split_ifs <;> (solve | norm_num | omega)
      rw [t1, t2, t3, t4, t5]; norm_num
    · intro j hj1 hj2 _ _ _
      dsimp only at hj1 hj2
      simp [mrObservedProbA1, hs0, hj1, hj2]
  · by_cases hsmid : 1 ≤ s.val ∧ s.val ≤ n - 5
    · rw [sum_fin_eq_of_support₅ _
        ⟨s.val - 1, by omega⟩ ⟨s.val, s.isLt⟩ ⟨s.val + 1, by omega⟩
        ⟨s.val + 2, by omega⟩ ⟨n - 2, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      · have t1 : mrObservedProbA1 n s ⟨s.val - 1, by omega⟩ = 0.7 := by
          simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_left hsmid]
          split_ifs <;> norm_num
        have t2 : mrObservedProbA1 n s ⟨s.val, s.isLt⟩ = 0.15 := by
          simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_left hsmid]
          split_ifs <;> (solve | norm_num | omega)
        have t3 : mrObservedProbA1 n s ⟨s.val + 1, by omega⟩ = 0.05 := by
          simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_left hsmid]
          split_ifs <;> (solve | norm_num | omega)
        have t4 : mrObservedProbA1 n s ⟨s.val + 2, by omega⟩ = 0.05 := by
          simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_left hsmid]
          split_ifs <;> (solve | norm_num | omega)
        have t5 : mrObservedProbA1 n s ⟨n - 2, by omega⟩ = 0.05 := by
          simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_left hsmid]
          split_ifs <;> (solve | norm_num | omega)
        rw [t1, t2, t3, t4, t5]; norm_num
      · intro j hj1 hj2 hj3 hj4 hj5
        dsimp only at hj1 hj2 hj3 hj4 hj5
        simp [mrObservedProbA1, hs0, hsmid, hj1, hj2, hj3, hj4, hj5]
    · by_cases hsn4 : s.val = n - 4
      · rw [sum_fin_eq_of_support₅ _
          ⟨n - 5, by omega⟩ ⟨n - 4, by omega⟩ ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        · have t1 : mrObservedProbA1 n s ⟨n - 5, by omega⟩ = 0.7 := by
            simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4]
            split_ifs <;> norm_num
          have t2 : mrObservedProbA1 n s ⟨n - 4, by omega⟩ = 0.2 := by
            simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4]
            split_ifs <;> (solve | norm_num | omega)
          have t3 : mrObservedProbA1 n s ⟨n - 3, by omega⟩ = 0.05 := by
            simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4]
            split_ifs <;> (solve | norm_num | omega)
          have t4 : mrObservedProbA1 n s ⟨n - 2, by omega⟩ = 0.05 := by
            simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4]
            split_ifs <;> (solve | norm_num | omega)
          have t5 : mrObservedProbA1 n s ⟨n - 1, by omega⟩ = 0 := by
            simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4]
            split_ifs <;> (solve | norm_num | omega)
          rw [t1, t2, t3, t4, t5]; norm_num
        · intro j hj1 hj2 hj3 hj4 _
          dsimp only at hj1 hj2 hj3 hj4
          simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid, ite_eq_left hsn4,
            hj1, hj2, hj3, hj4, ↓reduceIte]
      · by_cases hsn3 : s.val = n - 3
        · rw [sum_fin_eq_of_support₅ _
            ⟨0, by omega⟩ ⟨n - 4, by omega⟩ ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega)]
          · have t1 : mrObservedProbA1 n s ⟨0, by omega⟩ = 0 := by
              simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_left hsn3]
              split_ifs <;> (solve | norm_num | omega)
            have t2 : mrObservedProbA1 n s ⟨n - 4, by omega⟩ = 0.7 := by
              simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_left hsn3]
              split_ifs <;> norm_num
            have t3 : mrObservedProbA1 n s ⟨n - 3, by omega⟩ = 0.25 := by
              simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_left hsn3]
              split_ifs <;> (solve | norm_num | omega)
            have t4 : mrObservedProbA1 n s ⟨n - 2, by omega⟩ = 0 := by
              simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_left hsn3]
              split_ifs <;> (solve | norm_num | omega)
            have t5 : mrObservedProbA1 n s ⟨n - 1, by omega⟩ = 0.05 := by
              simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_left hsn3]
              split_ifs <;> (solve | norm_num | omega)
            rw [t1, t2, t3, t4, t5]; norm_num
          · intro j _ hj2 hj3 _ hj5
            dsimp only at hj2 hj3 hj5
            simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
              ite_eq_right hsn4, ite_eq_left hsn3, hj2, hj3, hj5, ↓reduceIte]
        · by_cases hsn2 : s.val = n - 2
          · rw [sum_fin_eq_of_support₅ _
              ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨n - 2, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) (by dsimp; omega)]
            · have t1 : mrObservedProbA1 n s ⟨0, by omega⟩ = 0.1 := by
                simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2]
                split_ifs <;> norm_num
              have t2 : mrObservedProbA1 n s ⟨1, by omega⟩ = 0 := by
                simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2]
                split_ifs <;> (solve | norm_num | contradiction | omega)
              have t3 : mrObservedProbA1 n s ⟨2, by omega⟩ = 0 := by
                simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2]
                split_ifs <;> (solve | norm_num | contradiction | omega)
              have t4 : mrObservedProbA1 n s ⟨3, by omega⟩ = 0 := by
                simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2]
                split_ifs <;> (solve | norm_num | contradiction | omega)
              have t5 : mrObservedProbA1 n s ⟨n - 2, by omega⟩ = 0.9 := by
                simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2]
                split_ifs <;> (solve | norm_num | omega)
              rw [t1, t2, t3, t4, t5]; norm_num
            · intro j hj1 _ _ _ hj5
              dsimp only at hj1 hj5
              simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hsn2, hj1, hj5, ↓reduceIte]
          · have hsn1 : s.val = n - 1 := by omega
            rw [sum_fin_eq_of_support₅ _
              ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) (by dsimp; omega)]
            · have t1 : mrObservedProbA1 n s ⟨0, by omega⟩ = 0.05 := by
                simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1]
                split_ifs <;> norm_num
              have t2 : mrObservedProbA1 n s ⟨1, by omega⟩ = 0 := by
                simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1]
                split_ifs <;> (solve | norm_num | contradiction | omega)
              have t3 : mrObservedProbA1 n s ⟨n - 3, by omega⟩ = 0 := by
                simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1]
                split_ifs <;> (solve | norm_num | omega)
              have t4 : mrObservedProbA1 n s ⟨n - 2, by omega⟩ = 0.6 := by
                simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1]
                split_ifs <;> (solve | norm_num | omega)
              have t5 : mrObservedProbA1 n s ⟨n - 1, by omega⟩ = 0.35 := by
                simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                  ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1]
                split_ifs <;> (solve | norm_num | omega)
              rw [t1, t2, t3, t4, t5]; norm_num
            · intro j hj1 _ _ hj4 hj5
              dsimp only at hj1 hj4 hj5
              simp only [mrObservedProbA1, ite_eq_right hs0, ite_eq_right hsmid,
                ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_right hsn2, ite_eq_left hsn1,
                hj1, hj4, hj5, ↓reduceIte]

theorem mrObservedProb_sum_eq_one {n : ℕ} (hn : 7 ≤ n) (s : Fin n) (a : MachineAction) :
    ∑ s' : Fin n, mrObservedProb n s a s' = 1 := by
  unfold mrObservedProb
  split_ifs
  · exact mrObservedProbA0_sum_eq_one hn s
  · exact mrObservedProbA1_sum_eq_one hn s

theorem mrObservedProb_le_one {n : ℕ} (hn : 7 ≤ n) (s : Fin n) (a : MachineAction) (s' : Fin n) :
    mrObservedProb n s a s' ≤ 1 := by
  calc mrObservedProb n s a s'
      ≤ ∑ t : Fin n, mrObservedProb n s a t :=
        Finset.single_le_sum (fun t _ ↦ mrObservedProb_nonneg n s a t) (Finset.mem_univ s')
    _ = 1 := mrObservedProb_sum_eq_one hn s a

/-- Exact `7 × 7` observed transition matrix `\bar{P}(a^1)` (`\eqref{observed_TPMs}`,
lines 419–428). -/
theorem mrObservedProb_seven_a0 :
    Matrix.of (fun s s' : Fin 7 ↦ mrObservedProb 7 s 0 s') =
      ![![0.3,  0.6,  0,    0,    0,   0.1, 0],
        ![0.05, 0.2,  0.6,  0.05, 0,   0.1, 0],
        ![0,    0.05, 0.2,  0.6,  0.05, 0.1, 0],
        ![0,    0,    0.1,  0.2,  0.6, 0.1, 0],
        ![0,    0,    0,    0.1,  0.8, 0,   0.1],
        ![0.8,  0,    0,    0,    0,   0.2, 0],
        ![0,    0,    0,    0,    0.1, 0.1, 0.8]] := by
  ext s s'
  fin_cases s <;> fin_cases s' <;>
    simp [mrObservedProb, mrObservedProbA0, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Exact `7 × 7` observed transition matrix `\bar{P}(a^2)` (`\eqref{observed_TPMs}`,
lines 429–439). -/
theorem mrObservedProb_seven_a1 :
    Matrix.of (fun s s' : Fin 7 ↦ mrObservedProb 7 s 1 s') =
      ![![0.7,  0.3,  0,    0,    0,    0,    0],
        ![0.7,  0.15, 0.05, 0.05, 0,    0.05, 0],
        ![0,    0.7,  0.15, 0.05, 0.05, 0.05, 0],
        ![0,    0,    0.7,  0.2,  0.05, 0.05, 0],
        ![0,    0,    0,    0.7,  0.25, 0,    0.05],
        ![0.1,  0,    0,    0,    0,    0.9,  0],
        ![0.05, 0,    0,    0,    0,    0.6,  0.35]] := by
  ext s s'
  fin_cases s <;> fin_cases s' <;>
    simp [mrObservedProb, mrObservedProbA1, Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### 2. Machine Replacement Uncertainty Set (`\eqref{Uncertainty_set_MR}`, lines 452–478) -/

/-- Entrywise lower bound on `u(s^{j+1} \mid s^{i+1}, a^{m+1})` combining
`\eqref{constr_n-1_state}`, `\eqref{constr_3_n_2_state}`, and `\eqref{constr_all_states_scale}`
(lines 458–469). -/
def mrLowerBound (n : ℕ) (σ : ℝ) (s : Fin n) (a : MachineAction) (s' : Fin n) : ℝ :=
  if s.val = n - 2 ∧ a.val = 0 ∧ s'.val = 0 then -0.5
  else if s.val = n - 2 ∧ a.val = 0 ∧ s'.val = n - 2 then -0.1
  else if s.val = n - 2 ∧ a.val = 0 ∧ s'.val = n - 1 then 0
  else if s.val = n - 2 ∧ a.val = 1 ∧ s'.val = 0 then 0
  else if s.val = n - 2 ∧ a.val = 1 ∧ s'.val = n - 2 then -0.8
  else if (2 ≤ s.val ∧ s.val ≤ n - 3) ∧ a.val = 1 ∧ s'.val = 0 then 0
  else if (2 ≤ s.val ∧ s.val ≤ n - 3) ∧ a.val = 1 ∧ s'.val = s.val - 1 then -0.4
  else -σ * mrObservedProb n s a s'

/-- Entrywise upper bound on `u(s^{j+1} \mid s^{i+1}, a^{m+1})` combining
`\eqref{constr_n-1_state}`, `\eqref{constr_3_n_2_state}`, and `\eqref{constr_all_states_scale}`
(lines 458–469). -/
def mrUpperBound (n : ℕ) (σ : ℝ) (s : Fin n) (a : MachineAction) (s' : Fin n) : ℝ :=
  if s.val = n - 2 ∧ a.val = 0 ∧ s'.val = 0 then 0
  else if s.val = n - 2 ∧ a.val = 0 ∧ s'.val = n - 2 then 0.1
  else if s.val = n - 2 ∧ a.val = 0 ∧ s'.val = n - 1 then 0.6
  else if s.val = n - 2 ∧ a.val = 1 ∧ s'.val = 0 then 0.7
  else if s.val = n - 2 ∧ a.val = 1 ∧ s'.val = n - 2 then 0
  else if (2 ≤ s.val ∧ s.val ≤ n - 3) ∧ a.val = 1 ∧ s'.val = 0 then 0.7
  else if (2 ≤ s.val ∧ s.val ≤ n - 3) ∧ a.val = 1 ∧ s'.val = s.val - 1 then 0.1
  else σ * (1 - mrObservedProb n s a s')

theorem mrLowerBound_nonpos {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (s : Fin n) (a : MachineAction)
    (s' : Fin n) :
    mrLowerBound n σ s a s' ≤ 0 := by
  unfold mrLowerBound
  split_ifs
  all_goals norm_num
  have hp := mrObservedProb_nonneg n s a s'
  nlinarith

theorem mrUpperBound_nonneg {n : ℕ} (hn : 7 ≤ n) {σ : ℝ} (hσ0 : 0 ≤ σ) (s : Fin n)
    (a : MachineAction) (s' : Fin n) :
    0 ≤ mrUpperBound n σ s a s' := by
  unfold mrUpperBound
  split_ifs
  all_goals try norm_num
  have hp := mrObservedProb_le_one hn s a s'
  nlinarith

theorem zero_le_mrObservedProb_add_mrLowerBound {n : ℕ} (hn : 7 ≤ n) {σ : ℝ}
    (_hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (s : Fin n) (a : MachineAction) (s' : Fin n) :
    0 ≤ mrObservedProb n s a s' + mrLowerBound n σ s a s' := by
  unfold mrLowerBound
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · obtain ⟨hs, ha, hs'⟩ := h1
    have hs0 : ¬(s.val = 0) := by omega
    have hsmid : ¬(1 ≤ s.val ∧ s.val ≤ n - 5) := by omega
    have hsn4 : ¬(s.val = n - 4) := by omega
    have hsn3 : ¬(s.val = n - 3) := by omega
    simp only [mrObservedProb, ha, ↓reduceIte, mrObservedProbA0, ite_eq_right hs0,
      ite_eq_right hsmid, ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hs, hs']
    norm_num
  · obtain ⟨hs, ha, hs'⟩ := h2
    have hs0 : ¬(s.val = 0) := by omega
    have hsmid : ¬(1 ≤ s.val ∧ s.val ≤ n - 5) := by omega
    have hsn4 : ¬(s.val = n - 4) := by omega
    have hsn3 : ¬(s.val = n - 3) := by omega
    simp only [mrObservedProb, ha, ↓reduceIte, mrObservedProbA0, ite_eq_right hs0,
      ite_eq_right hsmid, ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hs, hs']
    split_ifs <;> norm_num
  · linarith [mrObservedProb_nonneg n s a s']
  · linarith [mrObservedProb_nonneg n s a s']
  · obtain ⟨hs, ha, hs'⟩ := h5
    have ha0 : a.val ≠ 0 := by omega
    have hs0 : ¬(s.val = 0) := by omega
    have hsmid : ¬(1 ≤ s.val ∧ s.val ≤ n - 5) := by omega
    have hsn4 : ¬(s.val = n - 4) := by omega
    have hsn3 : ¬(s.val = n - 3) := by omega
    simp only [mrObservedProb, ha0, ↓reduceIte, mrObservedProbA1, ite_eq_right hs0,
      ite_eq_right hsmid, ite_eq_right hsn4, ite_eq_right hsn3, ite_eq_left hs, hs']
    split_ifs <;> (solve | norm_num | omega)
  · linarith [mrObservedProb_nonneg n s a s']
  · obtain ⟨⟨hs_lo, hs_hi⟩, ha, hs'⟩ := h7
    have ha0 : a.val ≠ 0 := by omega
    have hs0 : ¬(s.val = 0) := by omega
    by_cases hsmid : 1 ≤ s.val ∧ s.val ≤ n - 5
    · simp only [mrObservedProb, ha0, ↓reduceIte, mrObservedProbA1, ite_eq_right hs0,
        ite_eq_left hsmid, hs']
      norm_num
    · by_cases hsn4 : s.val = n - 4
      · have hs'5 : s'.val = n - 5 := by omega
        simp only [mrObservedProb, ha0, ↓reduceIte, mrObservedProbA1, ite_eq_right hs0,
          ite_eq_right hsmid, ite_eq_left hsn4, hs'5]
        norm_num
      · have hsn3 : s.val = n - 3 := by omega
        have hs'4 : s'.val = n - 4 := by omega
        simp only [mrObservedProb, ha0, ↓reduceIte, mrObservedProbA1, ite_eq_right hs0,
          ite_eq_right hsmid, ite_eq_right hsn4, ite_eq_left hsn3, hs'4]
        norm_num
  · have hp := mrObservedProb_nonneg n s a s'
    nlinarith

/-- Row index type for the polyhedral constraints `\eqref{constr_n-1_state}`–`\eqref{constr_sum_0}`
at state `s : Fin n`. -/
abbrev MRPolyRow (n : ℕ) :=
  (MachineAction × Fin n) ⊕ (MachineAction × Fin n) ⊕ MachineAction ⊕ MachineAction ⊕ Unit

/-- Polyhedral constraint matrix `B(s)` for `\eqref{Uncertainty_set_MR}` at state `s : Fin n`. -/
def mrPolyMatrix (n : ℕ) (s : Fin n) :
    Matrix (MRPolyRow n) (MachineAction × Fin n) ℝ :=
  Matrix.of fun row col ↦
    match row with
    | Sum.inl as' => if col = as' then -1 else 0
    | Sum.inr (Sum.inl as') => if col = as' then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl a)) => if col.1 = a then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl a))) => if col.1 = a then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
      if s.val = n - 2 then
        (if col.1.val = 0 ∧ col.2.val = 0 then 1 else 0) +
        (if col.1.val = 0 ∧ col.2.val = n - 2 then 2 else 0) +
        (if col.1.val = 1 ∧ col.2.val = 0 then 5 else 0)
      else 0

/-- Polyhedral right-hand side vector `b(s)` for `\eqref{Uncertainty_set_MR}` at state `s`. -/
def mrPolyRHS (n : ℕ) (σ : ℝ) (s : Fin n) : MRPolyRow n → ℝ := fun
  | Sum.inl ⟨a, s'⟩ => -mrLowerBound n σ s a s'
  | Sum.inr (Sum.inl ⟨a, s'⟩) => mrUpperBound n σ s a s'
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => if s.val = n - 2 then 1 else 0

private lemma mrCoupledSum_eq {n : ℕ} (hn : 7 ≤ n) (v : MachineAction × Fin n → ℝ) :
    (∑ col : MachineAction × Fin n,
      ((if col.1.val = 0 ∧ col.2.val = 0 then (1 : ℝ) else 0) +
       (if col.1.val = 0 ∧ col.2.val = n - 2 then 2 else 0) +
       (if col.1.val = 1 ∧ col.2.val = 0 then 5 else 0)) * v col) =
    v (0, ⟨0, by omega⟩) + 2 * v (0, ⟨n - 2, by omega⟩) + 5 * v (1, ⟨0, by omega⟩) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hsum0 : ∑ y : Fin n,
      ((if y.val = 0 then (1 : ℝ) else 0) + (if y.val = n - 2 then 2 else 0)) * v (0, y) =
      v (0, ⟨0, by omega⟩) + 2 * v (0, ⟨n - 2, by omega⟩) := by
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro y _ hy; have : y.val ≠ 0 := fun h ↦ hy (Fin.ext h); simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
      · simp
      · intro y _ hy; have : y.val ≠ n - 2 := fun h ↦ hy (Fin.ext h); simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum1 : ∑ y : Fin n, (if y.val = 0 then (5 : ℝ) else 0) * v (1, y) =
      5 * v (1, ⟨0, by omega⟩) := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro y _ hy; have : y.val ≠ 0 := fun h ↦ hy (Fin.ext h); simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h0eq : (∑ y : Fin n,
      ((if (0 : MachineAction).val = 0 ∧ y.val = 0 then (1 : ℝ) else 0) +
       (if (0 : MachineAction).val = 0 ∧ y.val = n - 2 then 2 else 0) +
       (if (0 : MachineAction).val = 1 ∧ y.val = 0 then 5 else 0)) * v (0, y)) =
      v (0, ⟨0, by omega⟩) + 2 * v (0, ⟨n - 2, by omega⟩) := by
    convert hsum0 using 2
    simp
  have h1eq : (∑ y : Fin n,
      ((if (1 : MachineAction).val = 0 ∧ y.val = 0 then (1 : ℝ) else 0) +
       (if (1 : MachineAction).val = 0 ∧ y.val = n - 2 then 2 else 0) +
       (if (1 : MachineAction).val = 1 ∧ y.val = 0 then 5 else 0)) * v (1, y)) =
      5 * v (1, ⟨0, by omega⟩) := by
    convert hsum1 using 2
    simp
  rw [h0eq, h1eq]

theorem mrPolyMatrix_mulVec_le_iff {n : ℕ} (hn : 7 ≤ n) (σ : ℝ) (s : Fin n)
    (v : MachineAction × Fin n → ℝ) :
    mrPolyMatrix n s *ᵥ v ≤ mrPolyRHS n σ s ↔
      (∀ (a : MachineAction) (s' : Fin n),
        mrLowerBound n σ s a s' ≤ v (a, s') ∧ v (a, s') ≤ mrUpperBound n σ s a s') ∧
      (∀ a : MachineAction, ∑ s' : Fin n, v (a, s') = 0) ∧
      (s.val = n - 2 →
        v (0, ⟨0, by omega⟩) + 2 * v (0, ⟨n - 2, by omega⟩) + 5 * v (1, ⟨0, by omega⟩) ≤ 1) := by
  rw [Pi.le_def]
  constructor
  · intro h
    refine ⟨fun a s' ↦ ⟨?_, ?_⟩, fun a ↦ ?_, fun hs ↦ ?_⟩
    · have h1 := h (Sum.inl (a, s'))
      simp only [Matrix.mulVec, dotProduct, mrPolyMatrix, Matrix.of_apply, mrPolyRHS] at h1
      rw [Finset.sum_eq_single (a, s')] at h1
      · simp at h1; linarith
      · intro b _ hb; simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have h2 := h (Sum.inr (Sum.inl (a, s')))
      simp only [Matrix.mulVec, dotProduct, mrPolyMatrix, Matrix.of_apply, mrPolyRHS] at h2
      rw [Finset.sum_eq_single (a, s')] at h2
      · simp at h2; linarith
      · intro b _ hb; simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have h3 := h (Sum.inr (Sum.inr (Sum.inl a)))
      have h4 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
      simp only [Matrix.mulVec, dotProduct, mrPolyMatrix, Matrix.of_apply, mrPolyRHS,
        Fintype.sum_prod_type] at h3 h4
      have hsum : (∑ x : MachineAction, ∑ y : Fin n, (if x = a then (1 : ℝ) else 0) * v (x, y)) =
          ∑ y : Fin n, v (a, y) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hx; simp [hx]
        · intro hmem; exact absurd (Finset.mem_univ a) hmem
      have hsum' : (∑ x : MachineAction, ∑ y : Fin n, (if x = a then (-1 : ℝ) else 0) * v (x, y)) =
          -∑ y : Fin n, v (a, y) := by
        rw [Finset.sum_eq_single a]
        · simp [Finset.sum_neg_distrib]
        · intro x _ hx; simp [hx]
        · intro hmem; exact absurd (Finset.mem_univ a) hmem
      rw [hsum] at h3
      rw [hsum'] at h4
      linarith
    · have h5 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      simp only [Matrix.mulVec, dotProduct, mrPolyMatrix, Matrix.of_apply, mrPolyRHS, hs,
        ↓reduceIte, mrCoupledSum_eq hn] at h5
      exact h5
  · rintro ⟨hbox, hsum, hcoup⟩ row
    rcases row with ⟨a, s'⟩ | ⟨a, s'⟩ | a | a | ⟨⟩
    · simp only [Matrix.mulVec, dotProduct, mrPolyMatrix, Matrix.of_apply, mrPolyRHS]
      rw [Finset.sum_eq_single (a, s')]
      · simp; linarith [(hbox a s').1]
      · intro b _ hb; simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [Matrix.mulVec, dotProduct, mrPolyMatrix, Matrix.of_apply, mrPolyRHS]
      rw [Finset.sum_eq_single (a, s')]
      · simp; linarith [(hbox a s').2]
      · intro b _ hb; simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [Matrix.mulVec, dotProduct, mrPolyMatrix, Matrix.of_apply, mrPolyRHS,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp [hsum a]
      · intro x _ hx; simp [hx]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    · simp only [Matrix.mulVec, dotProduct, mrPolyMatrix, Matrix.of_apply, mrPolyRHS,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp [Finset.sum_neg_distrib, hsum a]
      · intro x _ hx; simp [hx]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    · simp only [Matrix.mulVec, dotProduct, mrPolyMatrix, Matrix.of_apply, mrPolyRHS]
      by_cases hs : s.val = n - 2
      · simp only [hs, ↓reduceIte, mrCoupledSum_eq hn]
        exact hcoup hs
      · simp [hs]

/-- Machine replacement transition uncertainty set `\mathfrak{U}` (`\eqref{Uncertainty_set_MR}`,
lines 452–478) for `n \ge 7` states, scale parameter `\sigma \in [0, 1]`, and Euclidean norm
radii `y : \mathrm{Fin}\ n \to \mathbb{R}_{\ge 0}`. -/
@[expose] def mrUncertaintySet (n : ℕ) (hn : 7 ≤ n) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (y : Fin n → ℝ) : TransitionUncertaintySet (Fin n) (fun _ ↦ MachineAction) where
  ℓp _ := MRPolyRow n
  ℓsc _ := MachineAction × Fin n
  pbar sa s' := mrObservedProb n sa.1 sa.2 s'
  pbar_nonneg sa s' := mrObservedProb_nonneg n sa.1 sa.2 s'
  pbar_sum sa := mrObservedProb_sum_eq_one hn sa.1 sa.2
  B s := mrPolyMatrix n s
  b s := mrPolyRHS n σ s
  M _ := 1
  m _ := 0
  x _ := 0
  y s := y s
  uLower sa s' := mrLowerBound n σ sa.1 sa.2 s'
  uUpper sa s' := mrUpperBound n σ sa.1 sa.2 s'
  pbar_add_uLower_nonneg sa s' := zero_le_mrObservedProb_add_mrLowerBound hn hσ0 hσ1 sa.1 sa.2 s'
  box_of_poly u hu sa s' :=
    ((mrPolyMatrix_mulVec_le_iff hn σ sa.1 (stateSlice u sa.1)).mp (hu sa.1)).1 sa.2 s'
  sum_zero_of_poly u hu sa :=
    ((mrPolyMatrix_mulVec_le_iff hn σ sa.1 (stateSlice u sa.1)).mp (hu sa.1)).2.1 sa.2

instance instFintypeMRUncertaintySetEllP (n : ℕ) (hn : 7 ≤ n) (σ : ℝ) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (y : Fin n → ℝ) (_s : Fin n) :
    Fintype ((mrUncertaintySet n hn σ hσ0 hσ1 y).ℓp _s) :=
  inferInstanceAs (Fintype (MRPolyRow n))

instance instFintypeMRUncertaintySetEllSC (n : ℕ) (hn : 7 ≤ n) (σ : ℝ) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (y : Fin n → ℝ) (_s : Fin n) :
    Fintype ((mrUncertaintySet n hn σ hσ0 hσ1 y).ℓsc _s) :=
  inferInstanceAs (Fintype (MachineAction × Fin n))

/-- Characterization of polyhedral feasibility (`\eqref{constr_n-1_state}`–`\eqref{constr_sum_0}`)
in `mrUncertaintySet`. -/
theorem mrUncertaintySet_isPolyFeasible_iff {n : ℕ} (hn : 7 ≤ n) (σ : ℝ) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (y : Fin n → ℝ) (u : ((_ : Fin n) × MachineAction) → Fin n → ℝ) :
    (mrUncertaintySet n hn σ hσ0 hσ1 y).IsPolyFeasible u ↔
      ∀ s : Fin n,
        (∀ (a : MachineAction) (s' : Fin n),
          mrLowerBound n σ s a s' ≤ u ⟨s, a⟩ s' ∧ u ⟨s, a⟩ s' ≤ mrUpperBound n σ s a s') ∧
        (∀ a : MachineAction, ∑ s' : Fin n, u ⟨s, a⟩ s' = 0) ∧
        (s.val = n - 2 →
          u ⟨s, 0⟩ ⟨0, by omega⟩ + 2 * u ⟨s, 0⟩ ⟨n - 2, by omega⟩ +
            5 * u ⟨s, 1⟩ ⟨0, by omega⟩ ≤ 1) := by
  refine forall_congr' fun s ↦ ?_
  exact mrPolyMatrix_mulVec_le_iff hn σ s (stateSlice u s)

/-- Characterization of full feasibility (`\eqref{Uncertainty_set_MR}`, lines 452–478) in
`mrUncertaintySet`. -/
theorem mrUncertaintySet_isFeasible_iff {n : ℕ} (hn : 7 ≤ n) (σ : ℝ) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (y : Fin n → ℝ) (u : ((_ : Fin n) × MachineAction) → Fin n → ℝ) :
    (mrUncertaintySet n hn σ hσ0 hσ1 y).IsFeasible u ↔
      (mrUncertaintySet n hn σ hσ0 hσ1 y).IsPolyFeasible u ∧
      ∀ s : Fin n, ‖WithLp.toLp 2 (stateSlice u s)‖ ≤ y s := by
  rw [TransitionUncertaintySet.isFeasible_iff, TransitionUncertaintySet.isPolyFeasible_iff,
    forall_and]
  refine and_congr_right fun _ ↦ forall_congr' fun s ↦ ?_
  have h1 : ((mrUncertaintySet n hn σ hσ0 hσ1 y).M s)ᵀ *ᵥ stateSlice u s +
      (mrUncertaintySet n hn σ hσ0 hσ1 y).m s = stateSlice u s :=
    (by simp : (1 : Matrix (MachineAction × Fin n) (MachineAction × Fin n) ℝ)ᵀ *ᵥ
      stateSlice u s + 0 = stateSlice u s)
  have h2 : (mrUncertaintySet n hn σ hσ0 hσ1 y).x s ⬝ᵥ stateSlice u s +
      (mrUncertaintySet n hn σ hσ0 hσ1 y).y s = y s :=
    (by simp : (0 : MachineAction × Fin n → ℝ) ⬝ᵥ stateSlice u s + y s = y s)
  rw [h1, h2]
  dsimp only [mrUncertaintySet]
  rfl

/-- Strict second-order cone feasibility (`TransitionUncertaintySet.IsStrictlySOCFeasible`,
Assumption 3) of `mrUncertaintySet` witnessed by `u_0 = 0` whenever `y(s) > 0` for all `s`. -/
theorem mrUncertaintySet_isStrictlySOCFeasible {n : ℕ} (hn : 7 ≤ n) (σ : ℝ) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) {y : Fin n → ℝ} (hy : ∀ s : Fin n, 0 < y s) :
    (mrUncertaintySet n hn σ hσ0 hσ1 y).IsStrictlySOCFeasible := by
  let U := mrUncertaintySet n hn σ hσ0 hσ1 y
  have hpoly0 : U.IsPolyFeasible 0 := by
    rw [mrUncertaintySet_isPolyFeasible_iff]
    intro s
    refine ⟨fun a s' ↦ ⟨mrLowerBound_nonpos hσ0 s a s', mrUpperBound_nonneg hn hσ0 s a s'⟩,
      fun a ↦ by simp, fun _ ↦ by simp⟩
  have hnorm0 : ∀ s : Fin n,
      WithLp.toLp 2 ((U.M s)ᵀ *ᵥ
        stateSlice (0 : ((_ : Fin n) × MachineAction) → Fin n → ℝ) s + U.m s) = 0 := by
    intro s
    ext as'
    change ((1 : Matrix (MachineAction × Fin n) (MachineAction × Fin n) ℝ)ᵀ *ᵥ
      (fun _ : MachineAction × Fin n ↦ (0 : ℝ)) + 0) as' = 0
    simp
  refine ⟨0, fun s ↦ ⟨hpoly0 s, ?_⟩, fun s ↦ ?_⟩
  · rw [hnorm0 s, norm_zero]
    simp [mrUncertaintySet, (hy s).le]
  · rw [hnorm0 s, norm_zero]
    simp [mrUncertaintySet, hy s]

/-! ### 3. 7-State Instance and Bilinear-SOCP Reformulations (lines 560–568) -/

/-- State-dependent working cost vector `c = (61.08, 62.17, 144.44, 174.36, 800, 300, 600)`
for `n = 7` (lines 562–563). -/
def mrCostVec7 : Fin 7 → ℝ :=
  ![61.08, 62.17, 144.44, 174.36, 800, 300, 600]

/-- Action-dependent opportunity cost `d^1(s, a)` for `n = 7` (lines 564–566). -/
def mrConstraintCost7 (s : Fin 7) (a : MachineAction) : ℝ :=
  if a.val = 0 then
    (![113.64, 154.73, 173.2, 191.32, 600, 800, 900] : Fin 7 → ℝ) s
  else
    (![179.33, 269.52, 189.51, 258.9, 200, 250, 350] : Fin 7 → ℝ) s

/-- 7-state nominal machine replacement CMDP with `\alpha = 0.6`, `|\mathbb{K}| = 1`, and
`\xi_1 = 170` (lines 560–568) for an arbitrary initial distribution `\gamma`. -/
def mrCMDP7 (γ : Fin 7 → ℝ) (hγ_nonneg : ∀ s, 0 ≤ γ s) (hγ_sum : ∑ s, γ s = 1) :
    ConstrainedMDP (Fin 7) (fun _ ↦ MachineAction) (Fin 1) where
  γ := γ
  γ_nonneg := hγ_nonneg
  γ_sum := hγ_sum
  p sa s' := mrObservedProb 7 sa.1 sa.2 s'
  p_nonneg sa s' := mrObservedProb_nonneg 7 sa.1 sa.2 s'
  p_sum sa := mrObservedProb_sum_eq_one (by decide) sa.1 sa.2
  c sa := mrCostVec7 sa.1
  d _ sa := mrConstraintCost7 sa.1 sa.2
  ξ _ := 170
  α := 0.6
  α_pos := by norm_num
  α_lt_one := by norm_num

/-- Paper's concrete 7-state instance starting at `s^1` (`\gamma = e_{s^1}`, line 560). -/
def mrCMDP7_startS1 :
    ConstrainedMDP (Fin 7) (fun _ ↦ MachineAction) (Fin 1) :=
  mrCMDP7 (Pi.single 0 1)
    (fun s ↦ by by_cases hs : s = 0 <;> simp [hs])
    (by simp)

/-- Instantiation of **Theorem 1** (`robustStationaryOptVal_eq_bilinearSOCPOptVal`) on the
7-state machine replacement CMDP for any positive initial state distribution `\gamma > 0`,
`\sigma \in [0, 1]`, and `y > 0`. -/
theorem mrCMDP7_eq_bilinearSOCP (γ : Fin 7 → ℝ) (hγ_pos : ∀ s, 0 < γ s) (hγ_sum : ∑ s, γ s = 1)
    (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {y : Fin 7 → ℝ} (hy : ∀ s, 0 < y s) :
    robustStationaryOptVal (mrCMDP7 γ (fun s ↦ (hγ_pos s).le) hγ_sum)
        (mrUncertaintySet 7 (by decide) σ hσ0 hσ1 y) =
      bilinearSOCPOptVal (mrCMDP7 γ (fun s ↦ (hγ_pos s).le) hγ_sum)
        (mrUncertaintySet 7 (by decide) σ hσ0 hσ1 y) :=
  robustStationaryOptVal_eq_bilinearSOCPOptVal
    (mrCMDP7 γ (fun s ↦ (hγ_pos s).le) hγ_sum)
    (mrUncertaintySet 7 (by decide) σ hσ0 hσ1 y)
    hγ_pos
    (mrUncertaintySet_isStrictlySOCFeasible (by decide) σ hσ0 hσ1 hy)

private def mrMinLowerMatrix7 : Matrix (Fin 7) (Fin 7) ℝ :=
  (1 / 10 : ℝ) • Matrix.of fun s s' : Fin 7 ↦
    min (mrObservedProb 7 s 0 s') (mrObservedProb 7 s 1 s')

private lemma mrMinLowerMatrix7_nonneg (s s' : Fin 7) : 0 ≤ mrMinLowerMatrix7 s s' := by
  simp only [mrMinLowerMatrix7, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact mul_nonneg (by norm_num)
    (le_min (mrObservedProb_nonneg 7 s 0 s') (mrObservedProb_nonneg 7 s 1 s'))

private lemma mrMinLowerMatrix7_isRowSubstochastic :
    mrMinLowerMatrix7.IsRowSubstochastic := by
  refine ⟨mrMinLowerMatrix7_nonneg, fun s ↦ ?_⟩
  simp only [mrMinLowerMatrix7, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum]
  have hle : ∑ s' : Fin 7, min (mrObservedProb 7 s 0 s') (mrObservedProb 7 s 1 s') ≤
      ∑ s' : Fin 7, mrObservedProb 7 s 0 s' :=
    Finset.sum_le_sum fun s' _ ↦ min_le_left _ _
  rw [mrObservedProb_sum_eq_one (by decide) s 0] at hle
  linarith

private lemma mrMinTransitionMatrix7_isRowSubstochastic {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (y : Fin 7 → ℝ) :
    (mrUncertaintySet 7 (by decide) σ hσ0 hσ1 y).minTransitionMatrix.IsRowSubstochastic := by
  refine ⟨(mrUncertaintySet 7 (by decide) σ hσ0 hσ1 y).minTransitionMatrix_nonneg, fun s ↦ ?_⟩
  have hle : ∑ s' : Fin 7,
      (mrUncertaintySet 7 (by decide) σ hσ0 hσ1 y).minTransitionMatrix s s' ≤
      ∑ s' : Fin 7, mrObservedProb 7 s 0 s' := by
    refine Finset.sum_le_sum fun s' _ ↦ ?_
    have hinf : (mrUncertaintySet 7 (by decide) σ hσ0 hσ1 y).minTransitionMatrix s s' ≤
        mrObservedProb 7 s 0 s' + mrLowerBound 7 σ s 0 s' :=
      Finset.inf'_le _ (Finset.mem_univ (0 : MachineAction))
    linarith [mrLowerBound_nonpos hσ0 s 0 s']
  linarith [mrObservedProb_sum_eq_one (by decide) s 0]

private lemma mrMinLowerMatrix7_le_entry {σ : ℝ} (_hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 0.3)
    (s s' : Fin 7) (a : MachineAction) :
    mrMinLowerMatrix7 s s' ≤ mrObservedProb 7 s a s' + mrLowerBound 7 σ s a s' := by
  have hmin0 : mrMinLowerMatrix7 s s' ≤ (1 / 10 : ℝ) * mrObservedProb 7 s 0 s' := by
    simp only [mrMinLowerMatrix7, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hmin1 : mrMinLowerMatrix7 s s' ≤ (1 / 10 : ℝ) * mrObservedProb 7 s 1 s' := by
    simp only [mrMinLowerMatrix7, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have hmin_le_one : mrMinLowerMatrix7 s s' ≤ (1 / 10 : ℝ) := by
    linarith [mrObservedProb_le_one (by decide) s 0 s']
  unfold mrLowerBound
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · obtain ⟨hs, ha, hs'⟩ := h1
    have h5 : s = 5 := Fin.ext hs
    have h0' : s' = 0 := Fin.ext hs'
    subst h5 h0'
    have hp : mrObservedProb 7 5 a 0 = 0.8 := by
      simp [mrObservedProb, ha, mrObservedProbA0]
    linarith
  · obtain ⟨hs, ha, hs'⟩ := h2
    have h5 : s = 5 := Fin.ext hs
    have h5' : s' = 5 := Fin.ext hs'
    subst h5 h5'
    have hp : mrObservedProb 7 5 a 5 = 0.2 := by
      simp [mrObservedProb, ha, mrObservedProbA0]
    linarith
  · have ha0 : a = 0 := Fin.ext h3.2.1
    subst ha0
    linarith [mrObservedProb_nonneg 7 s 0 s']
  · have ha1 : a = 1 := Fin.ext (by omega)
    subst ha1
    linarith [mrObservedProb_nonneg 7 s 1 s']
  · obtain ⟨hs, ha, hs'⟩ := h5
    have ha1 : a = 1 := Fin.ext (by omega)
    have h5 : s = 5 := Fin.ext hs
    have h5' : s' = 5 := Fin.ext hs'
    subst ha1 h5 h5'
    have hp : mrObservedProb 7 5 1 5 = 0.9 := by
      simp [mrObservedProb, mrObservedProbA1]
    linarith
  · have ha1 : a = 1 := Fin.ext (by omega)
    subst ha1
    linarith [mrObservedProb_nonneg 7 s 1 s']
  · obtain ⟨⟨hs_lo, hs_hi⟩, ha, hs'⟩ := h7
    have ha1 : a = 1 := Fin.ext (by omega)
    subst ha1
    have hp : mrObservedProb 7 s 1 s' = 0.7 := by
      fin_cases s <;> fin_cases s' <;> simp at hs_lo hs_hi hs' <;>
        simp [mrObservedProb, mrObservedProbA1]
    linarith
  · rcases Nat.eq_zero_or_pos a.val with ha | ha
    · have ha0 : a = 0 := Fin.ext ha
      subst ha0
      have hp := mrObservedProb_nonneg 7 s 0 s'
      nlinarith
    · have ha1 : a = 1 := Fin.ext (by omega)
      subst ha1
      have hp := mrObservedProb_nonneg 7 s 1 s'
      nlinarith

/-- Seven-state machine replacement transition uncertainty set `\mathfrak{U}`
(`\eqref{Uncertainty_set_MR}`, Section 4) for `\sigma \in [0, 0.3]`. -/
def mrUncertaintySet7 (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 0.3) (y : Fin 7 → ℝ) :
    TransitionUncertaintySet (Fin 7) (fun _ ↦ MachineAction) :=
  mrUncertaintySet 7 (by decide) σ hσ0 (by linarith) y

instance instFintypeMRUncertaintySet7EllP (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 0.3)
    (y : Fin 7 → ℝ) (_s : Fin 7) :
    Fintype ((mrUncertaintySet7 σ hσ0 hσ3 y).ℓp _s) :=
  inferInstanceAs (Fintype (MRPolyRow 7))

instance instFintypeMRUncertaintySet7EllSC (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 0.3)
    (y : Fin 7 → ℝ) (_s : Fin 7) :
    Fintype ((mrUncertaintySet7 σ hσ0 hσ3 y).ℓsc _s) :=
  inferInstanceAs (Fintype (MachineAction × Fin 7))

private lemma mrMinLowerMatrix7_le_minTransitionMatrix {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 0.3)
    (y : Fin 7 → ℝ) (s s' : Fin 7) :
    mrMinLowerMatrix7 s s' ≤ (mrUncertaintySet7 σ hσ0 hσ3 y).minTransitionMatrix s s' := by
  rw [TransitionUncertaintySet.minTransitionMatrix_apply, Finset.le_inf'_iff]
  intro a _
  exact mrMinLowerMatrix7_le_entry hσ0 hσ3 s s' a

private lemma partialSum_pow_le_inv_one_sub_smul {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsRowSubstochastic) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (m : ℕ) (i j : Fin n) :
    (∑ k ∈ Finset.range m, (α • L) ^ k) i j ≤ (1 - α • L)⁻¹ i j := by
  have hunit : IsUnit (1 - α • L) :=
    (Matrix.isNonsingularMMatrix_one_sub_smul_of_isRowSubstochastic hL hα0 hα1).isUnit
  have hinv_nonneg : ∀ a b, 0 ≤ (1 - α • L)⁻¹ a b :=
    (Matrix.isNonsingularMMatrix_one_sub_smul_of_isRowSubstochastic hL hα0 hα1).inv_nonneg
  have hstep : (1 - α • L)⁻¹ = 1 + (α • L) * (1 - α • L)⁻¹ := by
    have hmul : (1 - α • L) * (1 - α • L)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hmul
    exact hmul
  have hA_nonneg : ∀ a b, 0 ≤ (α • L) a b := fun a b ↦ mul_nonneg hα0 (hL.1 a b)
  induction m generalizing i j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Matrix.zero_apply]
    exact hinv_nonneg i j
  | succ m ih =>
    rw [Finset.sum_range_succ', add_comm]
    have hsum_mul : ∑ k ∈ Finset.range m, (α • L) ^ (k + 1) =
        (α • L) * ∑ k ∈ Finset.range m, (α • L) ^ k := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    rw [pow_zero, hsum_mul, hstep]
    simp only [Matrix.add_apply, Matrix.mul_apply]
    refine add_le_add (le_refl _) (Finset.sum_le_sum fun k _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left (ih k j) (hA_nonneg i k)

/-- Verification of Assumption 2 (`\gamma^T (I - \alpha P_{\min})^{-1} > 0`, line 603) for the
7-state machine replacement problem
starting at `s^1` (`\gamma = e_{s^1}`, `\alpha = 0.6`) across `\sigma \in [0, 0.3]`. -/
theorem mrCMDP7_startS1_minTransition_pos (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 0.3)
    {y : Fin 7 → ℝ} :
    MinTransitionReachable mrCMDP7_startS1 (mrUncertaintySet7 σ hσ0 hσ3 y) := by
  rw [minTransitionReachable_iff]
  intro s'
  let U := mrUncertaintySet7 σ hσ0 hσ3 y
  have hγ_eq : (mrCMDP7_startS1.γ ᵥ* (1 - mrCMDP7_startS1.α • U.minTransitionMatrix)⁻¹) s' =
      (1 - (0.6 : ℝ) • U.minTransitionMatrix)⁻¹ 0 s' := by
    simp only [mrCMDP7_startS1, mrCMDP7, Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  rw [hγ_eq]
  have hmono : (1 - (0.6 : ℝ) • mrMinLowerMatrix7)⁻¹ 0 s' ≤
      (1 - (0.6 : ℝ) • U.minTransitionMatrix)⁻¹ 0 s' :=
    (Matrix.inv_one_sub_smul_mono_of_isRowSubstochastic
      mrMinLowerMatrix7_nonneg
      (mrMinLowerMatrix7_le_minTransitionMatrix hσ0 hσ3 y)
      (mrMinTransitionMatrix7_isRowSubstochastic hσ0 (by linarith) y)
      (by norm_num) (by norm_num) 0 s').2
  have hpart : (∑ k ∈ Finset.range 7, ((0.6 : ℝ) • mrMinLowerMatrix7) ^ k) 0 s' ≤
      (1 - (0.6 : ℝ) • mrMinLowerMatrix7)⁻¹ 0 s' :=
    partialSum_pow_le_inv_one_sub_smul mrMinLowerMatrix7
      mrMinLowerMatrix7_isRowSubstochastic (by norm_num) (by norm_num) 7 0 s'
  suffices hpos : 0 < (∑ k ∈ Finset.range 7, ((0.6 : ℝ) • mrMinLowerMatrix7) ^ k) 0 s' by
    linarith
  let A : Matrix (Fin 7) (Fin 7) ℝ := (0.6 : ℝ) • mrMinLowerMatrix7
  have hA_nonneg : ∀ i j : Fin 7, 0 ≤ A i j := fun i j ↦
    mul_nonneg (by norm_num) (mrMinLowerMatrix7_nonneg i j)
  have hpow_nonneg : ∀ (k : ℕ) (i j : Fin 7), 0 ≤ (A ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; by_cases h : i = j <;> simp [h]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih i m) (hA_nonneg m j)
  have hpow_step : ∀ (k : ℕ) (i m j : Fin 7), (A ^ k) i m * A m j ≤ (A ^ (k + 1)) i j := by
    intro k i m j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.single_le_sum (fun l _ ↦ mul_nonneg (hpow_nonneg k i l) (hA_nonneg l j))
      (Finset.mem_univ m)
  have h01 : 0 < A 0 1 := by
    simp [A, mrMinLowerMatrix7, mrObservedProb, mrObservedProbA0, mrObservedProbA1]; norm_num
  have h12 : 0 < A 1 2 := by
    simp [A, mrMinLowerMatrix7, mrObservedProb, mrObservedProbA0, mrObservedProbA1]; norm_num
  have h23 : 0 < A 2 3 := by
    simp [A, mrMinLowerMatrix7, mrObservedProb, mrObservedProbA0, mrObservedProbA1]; norm_num
  have h34 : 0 < A 3 4 := by
    simp [A, mrMinLowerMatrix7, mrObservedProb, mrObservedProbA0, mrObservedProbA1]; norm_num
  have h46 : 0 < A 4 6 := by
    simp [A, mrMinLowerMatrix7, mrObservedProb, mrObservedProbA0, mrObservedProbA1]; norm_num
  have h65 : 0 < A 6 5 := by
    simp [A, mrMinLowerMatrix7, mrObservedProb, mrObservedProbA0, mrObservedProbA1]; norm_num
  have hp0 : 0 < (A ^ 0) 0 0 := by simp
  have hp1 : 0 < (A ^ 1) 0 1 := by simpa using h01
  have hp2 : 0 < (A ^ 2) 0 2 := lt_of_lt_of_le (mul_pos hp1 h12) (hpow_step 1 0 1 2)
  have hp3 : 0 < (A ^ 3) 0 3 := lt_of_lt_of_le (mul_pos hp2 h23) (hpow_step 2 0 2 3)
  have hp4 : 0 < (A ^ 4) 0 4 := lt_of_lt_of_le (mul_pos hp3 h34) (hpow_step 3 0 3 4)
  have hp5 : 0 < (A ^ 5) 0 6 := lt_of_lt_of_le (mul_pos hp4 h46) (hpow_step 4 0 4 6)
  have hp6 : 0 < (A ^ 6) 0 5 := lt_of_lt_of_le (mul_pos hp5 h65) (hpow_step 5 0 6 5)
  have hterm : ∀ k ∈ Finset.range 7, (A ^ k) 0 s' ≤ (∑ m ∈ Finset.range 7, A ^ m) 0 s' := by
    intro k hk
    rw [Matrix.sum_apply]
    exact Finset.single_le_sum (fun m _ ↦ hpow_nonneg m 0 s') hk
  fin_cases s'
  · exact lt_of_lt_of_le hp0 (hterm 0 (by decide))
  · exact lt_of_lt_of_le hp1 (hterm 1 (by decide))
  · exact lt_of_lt_of_le hp2 (hterm 2 (by decide))
  · exact lt_of_lt_of_le hp3 (hterm 3 (by decide))
  · exact lt_of_lt_of_le hp4 (hterm 4 (by decide))
  · exact lt_of_lt_of_le hp6 (hterm 6 (by decide))
  · exact lt_of_lt_of_le hp5 (hterm 5 (by decide))

/-- Instantiation of **Appendix A Theorem 2** (`robustStationaryOptVal_eq_altBilinearSOCPOptVal`)
on the 7-state machine replacement CMDP starting at `s^1` (`\gamma = e_{s^1}`, line 560) for
`\sigma \in [0, 0.3]` and `y > 0`. -/
theorem mrCMDP7_startS1_eq_altBilinearSOCP (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 0.3)
    {y : Fin 7 → ℝ} (hy : ∀ s, 0 < y s) :
    robustStationaryOptVal mrCMDP7_startS1 (mrUncertaintySet7 σ hσ0 hσ3 y) =
      altBilinearSOCPOptVal mrCMDP7_startS1 (mrUncertaintySet7 σ hσ0 hσ3 y) :=
  robustStationaryOptVal_eq_altBilinearSOCPOptVal
    mrCMDP7_startS1
    (mrUncertaintySet7 σ hσ0 hσ3 y)
    ((minTransitionReachable_iff _ _).mp (mrCMDP7_startS1_minTransition_pos σ hσ0 hσ3))
    (mrUncertaintySet_isStrictlySOCFeasible (by decide) σ hσ0 (by linarith) hy)

end Papers.arxiv_2503_12238
