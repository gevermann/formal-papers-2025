module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Chen, Xianping Guo, Xin Guo, Junyu
   Zhang, "Algorithms for zero-sum stochastic games with the risk-sensitive average criterion",
   arXiv:2505.04546, https://arxiv.org/abs/2505.04546. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2505_04546.Game

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Trajectory Space, Ionescu-Tulcea Path Law, and Markov Shift Laws

This module defines the infinite trajectory space `Trajectory E A B`, coordinate maps,
cumulative stage cost, and the canonical Ionescu-Tulcea trajectory probability measure
`pathLaw G i π σ`, proves existence and uniqueness under the conditional one-step specification
`IsPathLawSpec`, establishes finite-prefix probability formulas, almost-everywhere admissibility,
one-step dynamic programming expectation identities, and Markov shift laws.

## Main declarations

* `Papers.arxiv_2505_04546.Trajectory`, `Papers.arxiv_2505_04546.stateAt`,
  `Papers.arxiv_2505_04546.action1At`, `Papers.arxiv_2505_04546.action2At`,
  `Papers.arxiv_2505_04546.historyAt`, `Papers.arxiv_2505_04546.shiftTrajectory`,
  `Papers.arxiv_2505_04546.cumCost`: trajectory space, coordinates, shift, and cumulative cost.
* `Papers.arxiv_2505_04546.pathLaw`, `Papers.arxiv_2505_04546.IsPathLawSpec`,
  `Papers.arxiv_2505_04546.isPathLawSpec_pathLaw`,
  `Papers.arxiv_2505_04546.existsUnique_isPathLawSpec`: Ionescu-Tulcea trajectory law and
  uniqueness characterization.
* `Papers.arxiv_2505_04546.historyProb_snoc`,
  `Papers.arxiv_2505_04546.ae_admissible_pathLaw`,
  `Papers.arxiv_2505_04546.integral_historyAt_mul_step_eq`,
  `Papers.arxiv_2505_04546.integral_historyAt_mul_exp_cost_mul_nextState`: finite-prefix laws
  and dynamic programming expectation identities.

## Source correspondence

* Equation `\label{Yn}` and Ionescu-Tulcea path law (Section 2): `Trajectory`, `stateAt`,
  `action1At`, `action2At`, `historyAt`, `pathLaw`, `IsPathLawSpec`, `isPathLawSpec_pathLaw`,
  `existsUnique_isPathLawSpec`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2505_04546

/-! ### Trajectory space and measurable coordinates -/

/-- Infinite trajectory space $(E \times A \times B)^\infty$ of the stochastic game. -/
abbrev Trajectory (E A B : Type*) : Type _ := ℕ → E × A × B

section Trajectories

variable {E A B : Type*}

/-- State coordinate $X_n(\omega) = i_n$ at stage $n$. -/
def stateAt (n : ℕ) (ω : Trajectory E A B) : E := (ω n).1

/-- Player 1 action coordinate $A_n(\omega) = a_n$ at stage $n$. -/
def action1At (n : ℕ) (ω : Trajectory E A B) : A := (ω n).2.1

/-- Player 2 action coordinate $B_n(\omega) = b_n$ at stage $n$. -/
def action2At (n : ℕ) (ω : Trajectory E A B) : B := (ω n).2.2

/-- History coordinate $Y_n(\omega) = (i_0, a_0, b_0, \dots, i_{n-1}, a_{n-1}, b_{n-1}, i_n)$ up to
stage $n$. -/
def historyAt (n : ℕ) (ω : Trajectory E A B) : History E A B n := (fun k : Fin n ↦ ω k.1, (ω n).1)

/-- One-step trajectory shift $(\theta_{\mathrm{shift}} \omega)_n = \omega_{n+1}$. -/
def shiftTrajectory (ω : Trajectory E A B) : Trajectory E A B := fun n ↦ ω (n + 1)

@[simp] lemma stateAt_apply (n : ℕ) (ω : Trajectory E A B) : stateAt n ω = (ω n).1 := rfl
@[simp] lemma action1At_apply (n : ℕ) (ω : Trajectory E A B) : action1At n ω = (ω n).2.1 := rfl
@[simp] lemma action2At_apply (n : ℕ) (ω : Trajectory E A B) : action2At n ω = (ω n).2.2 := rfl
@[simp] lemma historyAt_snd (n : ℕ) (ω : Trajectory E A B) : (historyAt n ω).2 = stateAt n ω := rfl

@[simp]
lemma historyAt_fst_apply (n : ℕ) (ω : Trajectory E A B) (k : Fin n) :
    (historyAt n ω).1 k = ω k.1 := rfl

lemma historyAt_zero (ω : Trajectory E A B) :
    historyAt 0 ω = historyZeroEquiv.symm (stateAt 0 ω) := (historyZeroEquiv_symm_snd_eq _).symm

lemma historyAt_succ (n : ℕ) (ω : Trajectory E A B) :
    historyAt (n + 1) ω =
      snocHistory (historyAt n ω) (action1At n ω) (action2At n ω) (stateAt (n + 1) ω) :=
  Prod.ext (funext fun k ↦ Fin.lastCases
    (by simp only [historyAt, snocHistory_fst_last, stateAt, action1At, action2At]; rfl)
    (fun _ ↦ by simp only [historyAt, snocHistory_fst_castSucc]; rfl) k) rfl

lemma history_action_nextState_set_eq_snoc {n : ℕ} (h : History E A B n)
    (a : A) (b : B) (j : E) :
    {ω : Trajectory E A B |
        historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b ∧ stateAt (n + 1) ω = j} =
      {ω | historyAt (n + 1) ω = snocHistory h a b j} := by
  ext ω; simp only [Set.mem_ofPred_eq, historyAt_succ, snocHistory_inj]

lemma stateAt_shiftTrajectory (n : ℕ) (ω : Trajectory E A B) :
    stateAt n (shiftTrajectory ω) = stateAt (n + 1) ω := rfl

lemma action1At_shiftTrajectory (n : ℕ) (ω : Trajectory E A B) :
    action1At n (shiftTrajectory ω) = action1At (n + 1) ω := rfl

lemma action2At_shiftTrajectory (n : ℕ) (ω : Trajectory E A B) :
    action2At n (shiftTrajectory ω) = action2At (n + 1) ω := rfl

lemma historyAt_shiftTrajectory (n : ℕ) (ω : Trajectory E A B) :
    historyAt (n + 1) ω =
      prependHistory (stateAt 0 ω) (action1At 0 ω) (action2At 0 ω)
        (historyAt n (shiftTrajectory ω)) :=
  Prod.ext (funext fun k ↦ Fin.cases
    (by simp only [historyAt, prependHistory_fst_zero, stateAt, action1At, action2At]; rfl)
    (fun _ ↦ by simp only [historyAt, prependHistory_fst_succ, shiftTrajectory]; rfl) k) rfl

/-- Appends a next state `j` to a finite trajectory prefix `x : Π k : Iic n, E × A × B` to form
an `(n + 1)`-step history. -/
def prefixHistory {n : ℕ} (x : Π _k : Iic n, E × A × B) (j : E) : History E A B (n + 1) :=
  (fun k : Fin (n + 1) ↦ x ⟨k.1, mem_Iic.mpr (Nat.le_of_lt_succ k.2)⟩, j)

/-- Extends an `n`-step history `h` with current actions `(a, b)` into a finite trajectory prefix
indexed by `Iic n`. -/
def historyActionToPrefix {n : ℕ} (h : History E A B n) (a : A) (b : B) :
    Π _k : Iic n, E × A × B :=
  fun k ↦ if hlt : k.1 < n then h.1 ⟨k.1, hlt⟩ else (h.2, a, b)

lemma prefix_eta {n : ℕ} (x : Π _k : Iic n, E × A × B) :
    x = historyActionToPrefix
      (fun k : Fin n ↦ x ⟨k.1, mem_Iic.mpr (Nat.le_of_lt k.2)⟩,
        (x ⟨n, mem_Iic.mpr le_rfl⟩).1)
      (x ⟨n, mem_Iic.mpr le_rfl⟩).2.1
      (x ⟨n, mem_Iic.mpr le_rfl⟩).2.2 := by
  funext ⟨k, hk⟩
  simp only [historyActionToPrefix]
  rcases lt_or_eq_of_le (mem_Iic.mp hk) with hlt | rfl
  · rw [dite_eq_left hlt]
  · rw [dite_eq_right (lt_irrefl k)]

lemma historyAt_and_actions_iff_frestrictLe {n : ℕ} {ω : Trajectory E A B}
    {h : History E A B n} {a : A} {b : B} :
    (historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b) ↔
      frestrictLe (π := fun _ : ℕ ↦ E × A × B) n ω = historyActionToPrefix h a b := by
  refine ⟨?_, fun hpre ↦ ?_⟩
  · rintro ⟨hh, ha, hb⟩
    funext ⟨k, hk⟩
    simp only [frestrictLe_apply, historyActionToPrefix]
    rcases lt_or_eq_of_le (mem_Iic.mp hk) with hlt | rfl
    · rw [dite_eq_left hlt, ← hh]; rfl
    · rw [dite_eq_right (lt_irrefl k), ← hh, ← ha, ← hb]; rfl
  · have hlast := congrFun hpre ⟨n, mem_Iic.mpr le_rfl⟩
    simp only [frestrictLe_apply, historyActionToPrefix, lt_irrefl, dite_false] at hlast
    refine ⟨Prod.ext (funext fun k ↦ ?_) (congrArg Prod.fst hlast),
      congrArg (fun p ↦ p.2.1) hlast, congrArg (fun p ↦ p.2.2) hlast⟩
    have hk := congrFun hpre ⟨k.1, mem_Iic.mpr (Nat.le_of_lt k.2)⟩
    simpa [frestrictLe_apply, historyActionToPrefix, k.2] using hk

private lemma frestrictLe₂_historyActionToPrefix_snoc {n : ℕ} (h : History E A B n)
    (a₀ : A) (b₀ : B) (j : E) (a : A) (b : B) :
    frestrictLe₂ (π := fun _ : ℕ ↦ E × A × B) n.le_succ
      (historyActionToPrefix (snocHistory h a₀ b₀ j) a b) =
      historyActionToPrefix h a₀ b₀ := by
  funext ⟨k, hk⟩
  simp only [frestrictLe₂_apply, historyActionToPrefix]
  rw [dite_eq_left (Nat.lt_succ_of_le (mem_Iic.mp hk))]
  rcases lt_or_eq_of_le (mem_Iic.mp hk) with hlt | rfl
  · rw [dite_eq_left hlt]
    have hc : (⟨k, Nat.lt_succ_of_le (mem_Iic.mp hk)⟩ : Fin (n + 1)) =
        (⟨k, hlt⟩ : Fin n).castSucc := rfl
    rw [hc, snocHistory_fst_castSucc]
  · rw [dite_eq_right (lt_irrefl k)]
    have hl : (⟨k, Nat.lt_succ_of_le (mem_Iic.mp hk)⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hl, snocHistory_fst_last]

private lemma prefixHistory_historyActionToPrefix {n : ℕ} (h : History E A B n)
    (a₀ : A) (b₀ : B) (j : E) :
    prefixHistory (historyActionToPrefix h a₀ b₀) j = snocHistory h a₀ b₀ j :=
  Prod.ext (funext fun k ↦ Fin.lastCases
    (by simp [prefixHistory, historyActionToPrefix])
    (fun m ↦ by simp [prefixHistory, historyActionToPrefix, m.2]) k) rfl

/-- Cumulative $n$-stage cost $\sum_{k=0}^{n-1} c(X_k, A_k, B_k)$ along a trajectory $\omega$. -/
def cumCost [Fintype E] (G : RiskSensitiveGame E A B) (n : ℕ) (ω : Trajectory E A B) : ℝ :=
  ∑ k ∈ Finset.range n, G.cost (stateAt k ω) (action1At k ω) (action2At k ω)

lemma cumCost_def [Fintype E] (G : RiskSensitiveGame E A B) (n : ℕ) (ω : Trajectory E A B) :
    cumCost G n ω =
      ∑ k ∈ Finset.range n, G.cost (stateAt k ω) (action1At k ω) (action2At k ω) := rfl

@[simp]
lemma cumCost_zero [Fintype E] (G : RiskSensitiveGame E A B) (ω : Trajectory E A B) :
    cumCost G 0 ω = 0 := rfl

lemma cumCost_succ [Fintype E] (G : RiskSensitiveGame E A B) (n : ℕ) (ω : Trajectory E A B) :
    cumCost G (n + 1) ω =
      cumCost G n ω + G.cost (stateAt n ω) (action1At n ω) (action2At n ω) :=
  Finset.sum_range_succ _ n

lemma cumCost_shiftTrajectory [Fintype E] (G : RiskSensitiveGame E A B) (n : ℕ)
    (ω : Trajectory E A B) :
    cumCost G (n + 1) ω =
      G.cost (stateAt 0 ω) (action1At 0 ω) (action2At 0 ω) +
        cumCost G n (shiftTrajectory ω) := by
  rw [cumCost, Finset.sum_range_succ', add_comm]; rfl

section Measurability

variable [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]

@[fun_prop]
lemma measurable_stateAt (n : ℕ) : Measurable (stateAt n : Trajectory E A B → E) :=
  measurable_fst.comp (measurable_pi_apply n)

@[fun_prop]
lemma measurable_action1At (n : ℕ) : Measurable (action1At n : Trajectory E A B → A) :=
  measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n))

@[fun_prop]
lemma measurable_action2At (n : ℕ) : Measurable (action2At n : Trajectory E A B → B) :=
  measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n))

@[fun_prop]
lemma measurable_historyAt (n : ℕ) :
    Measurable (historyAt n : Trajectory E A B → History E A B n) :=
  (Measurable.of_eval fun k : Fin n ↦ measurable_pi_apply k.1).prodMk (measurable_stateAt n)

@[fun_prop]
lemma measurable_shiftTrajectory :
    Measurable (shiftTrajectory : Trajectory E A B → Trajectory E A B) :=
  Measurable.of_eval fun n : ℕ ↦ measurable_pi_apply (n + 1)

lemma measurableSet_stateAt_eq [MeasurableSingletonClass E] (n : ℕ) (j : E) :
    MeasurableSet {ω : Trajectory E A B | stateAt n ω = j} :=
  measurable_stateAt n (measurableSet_singleton j)

lemma measurableSet_historyAt_eq [MeasurableSingletonClass E] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (n : ℕ) (h : History E A B n) :
    MeasurableSet {ω : Trajectory E A B | historyAt n ω = h} :=
  measurable_historyAt n (measurableSet_singleton h)

lemma measurableSet_historyAt_actions_eq [MeasurableSingletonClass E] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (n : ℕ) (h : History E A B n) (a : A) (b : B) :
    MeasurableSet {ω : Trajectory E A B |
      historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b} := by
  change MeasurableSet (historyAt n ⁻¹' {h} ∩ (action1At n ⁻¹' {a} ∩ action2At n ⁻¹' {b}))
  exact (measurableSet_historyAt_eq n h).inter
    ((measurable_action1At n (measurableSet_singleton a)).inter
      (measurable_action2At n (measurableSet_singleton b)))

end Measurability

end Trajectories

/-! ### Transition weights and Ionescu-Tulcea trajectory law -/

section TransitionWeights

variable {E A B : Type*} [Fintype E]

/-- Totalized state transition probability extending `G.transProb` by self-looping outside
`G.admA i_n ×ˢ G.admB i_n`. -/
noncomputable def extTransProb (G : RiskSensitiveGame E A B) (i_n : E) (a_n : A)
    (b_n : B) (j : E) : ℝ := by
  classical
  exact if a_n ∈ G.admA i_n ∧ b_n ∈ G.admB i_n then G.transProb i_n a_n b_n j
    else if j = i_n then 1 else 0

lemma extTransProb_eq_of_mem (G : RiskSensitiveGame E A B) {i_n : E} {a_n : A} {b_n : B}
    (ha : a_n ∈ G.admA i_n) (hb : b_n ∈ G.admB i_n) (j : E) :
    extTransProb G i_n a_n b_n j = G.transProb i_n a_n b_n j := by
  classical simp [extTransProb, ha, hb]

lemma extTransProb_nonneg (G : RiskSensitiveGame E A B) (i_n : E) (a_n : A) (b_n : B)
    (j : E) : 0 ≤ extTransProb G i_n a_n b_n j := by
  classical
  unfold extTransProb; split_ifs with h
  · exact G.transProb_nonneg i_n a_n h.1 b_n h.2 j
  · exact zero_le_one
  · exact le_rfl

lemma sum_extTransProb_eq_one (G : RiskSensitiveGame E A B) (i_n : E) (a_n : A)
    (b_n : B) : ∑ j : E, extTransProb G i_n a_n b_n j = 1 := by
  classical
  unfold extTransProb
  by_cases h : a_n ∈ G.admA i_n ∧ b_n ∈ G.admB i_n
  · simp_rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
    exact G.transProb_sum_eq_one i_n a_n h.1 b_n h.2
  · simp_rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]; simp

/-- Initial step probability weight for `(X₀, A₀, B₀)` given initial state `i` and policies
`(π, σ)`. -/
noncomputable def initStepWeight (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (p : E × A × B) : ℝ := by
  classical
  exact (if p.1 = i then 1 else 0) *
    π.kernel 0 (historyZeroEquiv.symm p.1) p.2.1 *
    σ.kernel 0 (historyZeroEquiv.symm p.1) p.2.2

lemma initStepWeight_nonneg (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (p : E × A × B) : 0 ≤ initStepWeight G i π σ p := by
  classical
  unfold initStepWeight
  refine mul_nonneg (mul_nonneg ?_ ((π.isProbDistOn 0 _).nonneg _))
    ((σ.isProbDistOn 0 _).nonneg _)
  split_ifs <;> norm_num

/-- Finite support set `{i} × G.admA i × G.admB i` of the initial stage triple `(X₀, A₀, B₀)`. -/
noncomputable def initStepFinset (G : RiskSensitiveGame E A B) (i : E) :
    Finset (E × A × B) := by
  classical exact (G.admA i ×ˢ G.admB i).image (fun ab ↦ (i, ab))

lemma initStepWeight_eq_zero_of_notMem (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) {p : E × A × B} (hp : p ∉ initStepFinset G i) :
    initStepWeight G i π σ p = 0 := by
  classical
  rcases p with ⟨i₀, a₀, b₀⟩
  unfold initStepWeight
  by_cases hi : i₀ = i
  · subst hi
    by_cases ha : a₀ ∈ G.admA i₀
    · have hb : b₀ ∉ G.admB i₀ := fun hb ↦ hp <| by
        simp only [initStepFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
        exact ⟨a₀, b₀, ⟨ha, hb⟩, rfl⟩
      simp [(σ.isProbDistOn 0 (historyZeroEquiv.symm i₀)).eq_zero_of_notMem hb]
    · simp [(π.isProbDistOn 0 (historyZeroEquiv.symm i₀)).eq_zero_of_notMem ha]
  · simp [hi]

lemma sum_initStepWeight_eq_one (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    ∑ p ∈ initStepFinset G i, ENNReal.ofReal (initStepWeight G i π σ p) = 1 := by
  classical
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ initStepWeight_nonneg G i π σ p)]
  suffices ∑ p ∈ initStepFinset G i, initStepWeight G i π σ p = 1 by rw [this, ENNReal.ofReal_one]
  rw [initStepFinset, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2), Finset.sum_product]
  unfold initStepWeight
  simp only [↓reduceIte, one_mul]
  have h1 : ∀ a ∈ G.admA i,
      ∑ b ∈ G.admB i,
        π.kernel 0 (historyZeroEquiv.symm i) a * σ.kernel 0 (historyZeroEquiv.symm i) b =
        π.kernel 0 (historyZeroEquiv.symm i) a := fun a _ ↦ by
    rw [← Finset.mul_sum]
    have hs : ∑ b ∈ G.admB i, σ.kernel 0 (historyZeroEquiv.symm i) b = 1 :=
      (σ.isProbDistOn 0 (historyZeroEquiv.symm i)).sum_mem_eq_one
    rw [hs, mul_one]
  rw [Finset.sum_congr rfl h1]
  exact (π.isProbDistOn 0 (historyZeroEquiv.symm i)).sum_mem_eq_one

/-- Probability mass function of the initial stage triple `(X₀, A₀, B₀)`. -/
noncomputable def initStepPMF (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) : PMF (E × A × B) :=
  PMF.ofFinset (fun p ↦ ENNReal.ofReal (initStepWeight G i π σ p)) (initStepFinset G i)
    (sum_initStepWeight_eq_one G i π σ)
    (fun p hp ↦ by rw [initStepWeight_eq_zero_of_notMem G i π σ hp, ENNReal.ofReal_zero])

/-- One-step transition weight from finite trajectory prefix `x` to the next triple `q`. -/
noncomputable def stepWeight (G : RiskSensitiveGame E A B) (π : Policy1 G) (σ : Policy2 G)
    (n : ℕ) (x : Π _k : Iic n, E × A × B) (q : E × A × B) : ℝ :=
  let p_n := x ⟨n, mem_Iic.mpr le_rfl⟩
  let h_next := prefixHistory x q.1
  extTransProb G p_n.1 p_n.2.1 p_n.2.2 q.1 *
    π.kernel (n + 1) h_next q.2.1 *
    σ.kernel (n + 1) h_next q.2.2

lemma stepWeight_nonneg (G : RiskSensitiveGame E A B) (π : Policy1 G) (σ : Policy2 G)
    (n : ℕ) (x : Π _k : Iic n, E × A × B) (q : E × A × B) : 0 ≤ stepWeight G π σ n x q :=
  mul_nonneg (mul_nonneg (extTransProb_nonneg G _ _ _ _)
    ((π.isProbDistOn (n + 1) _).nonneg _)) ((σ.isProbDistOn (n + 1) _).nonneg _)

lemma stepWeight_eq_zero_of_notMem (G : RiskSensitiveGame E A B)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) (x : Π _k : Iic n, E × A × B)
    {q : E × A × B} (hq : q ∉ admissibleTriples G) : stepWeight G π σ n x q = 0 := by
  rcases q with ⟨j, a, b⟩
  rw [mem_admissibleTriples_iff] at hq
  unfold stepWeight
  by_cases ha : a ∈ G.admA j
  · have hb : b ∉ G.admB j := fun hb ↦ hq ⟨ha, hb⟩
    simp [(σ.isProbDistOn (n + 1) (prefixHistory x j)).eq_zero_of_notMem hb]
  · simp [(π.isProbDistOn (n + 1) (prefixHistory x j)).eq_zero_of_notMem ha]

lemma sum_stepWeight_eq_one (G : RiskSensitiveGame E A B) (π : Policy1 G) (σ : Policy2 G)
    (n : ℕ) (x : Π _k : Iic n, E × A × B) :
    ∑ q ∈ admissibleTriples G, ENNReal.ofReal (stepWeight G π σ n x q) = 1 := by
  classical
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ stepWeight_nonneg G π σ n x q)]
  suffices ∑ q ∈ admissibleTriples G, stepWeight G π σ n x q = 1 by rw [this, ENNReal.ofReal_one]
  rw [admissibleTriples_def, Finset.sum_biUnion]
  · have hj : ∀ j : E,
        ∑ q ∈ (G.admA j ×ˢ G.admB j).image (fun ab ↦ (j, ab)),
          stepWeight G π σ n x q =
          extTransProb G (x ⟨n, mem_Iic.mpr le_rfl⟩).1 (x ⟨n, mem_Iic.mpr le_rfl⟩).2.1
            (x ⟨n, mem_Iic.mpr le_rfl⟩).2.2 j := fun j ↦ by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2), Finset.sum_product]
      unfold stepWeight
      have ha : ∀ a ∈ G.admA j,
          ∑ b ∈ G.admB j,
            extTransProb G (x ⟨n, mem_Iic.mpr le_rfl⟩).1 (x ⟨n, mem_Iic.mpr le_rfl⟩).2.1
                (x ⟨n, mem_Iic.mpr le_rfl⟩).2.2 j *
              π.kernel (n + 1) (prefixHistory x j) a *
              σ.kernel (n + 1) (prefixHistory x j) b =
            extTransProb G (x ⟨n, mem_Iic.mpr le_rfl⟩).1 (x ⟨n, mem_Iic.mpr le_rfl⟩).2.1
                (x ⟨n, mem_Iic.mpr le_rfl⟩).2.2 j *
              π.kernel (n + 1) (prefixHistory x j) a := fun a _ ↦ by
        rw [← Finset.mul_sum]
        have hs : ∑ b ∈ G.admB j, σ.kernel (n + 1) (prefixHistory x j) b = 1 :=
          (σ.isProbDistOn (n + 1) (prefixHistory x j)).sum_mem_eq_one
        rw [hs, mul_one]
      rw [Finset.sum_congr rfl ha, ← Finset.mul_sum]
      have hp : ∑ a ∈ G.admA j, π.kernel (n + 1) (prefixHistory x j) a = 1 :=
        (π.isProbDistOn (n + 1) (prefixHistory x j)).sum_mem_eq_one
      rw [hp, mul_one]
    simp_rw [hj]
    exact sum_extTransProb_eq_one G _ _ _
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at hq₁ hq₂
    rcases hq₁ with ⟨_, _, _, rfl⟩; rcases hq₂ with ⟨_, _, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Conditional probability mass function of `(X_{n+1}, A_{n+1}, B_{n+1})` given prefix `x`. -/
noncomputable def stepPMF (G : RiskSensitiveGame E A B) (π : Policy1 G) (σ : Policy2 G)
    (n : ℕ) (x : Π _k : Iic n, E × A × B) : PMF (E × A × B) :=
  PMF.ofFinset (fun q ↦ ENNReal.ofReal (stepWeight G π σ n x q)) (admissibleTriples G)
    (sum_stepWeight_eq_one G π σ n x)
    (fun q hq ↦ by rw [stepWeight_eq_zero_of_notMem G π σ n x hq, ENNReal.ofReal_zero])

/-- Exact cylinder probability $\mathbb{P}_i^{\pi,\sigma}(H_n = h)$ of an `n`-step history `h`. -/
noncomputable def historyRealWeight (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) : ∀ n : ℕ, History E A B n → ℝ
  | 0, h => by classical exact if h.2 = i then 1 else 0
  | n + 1, h =>
      let p_last := h.1 (Fin.last n)
      let h_prev : History E A B n := (fun k ↦ h.1 k.castSucc, p_last.1)
      historyRealWeight G i π σ n h_prev *
        π.kernel n h_prev p_last.2.1 *
        σ.kernel n h_prev p_last.2.2 *
        extTransProb G p_last.1 p_last.2.1 p_last.2.2 h.2

lemma historyRealWeight_zero (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (h : History E A B 0) :
    historyRealWeight G i π σ 0 h = by classical exact if h.2 = i then 1 else 0 := rfl

lemma historyRealWeight_nonneg (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) : ∀ n h, 0 ≤ historyRealWeight G i π σ n h
  | 0, _ => by classical unfold historyRealWeight; split_ifs <;> norm_num
  | n + 1, _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (historyRealWeight_nonneg G i π σ n _)
        ((π.isProbDistOn n _).nonneg _)) ((σ.isProbDistOn n _).nonneg _))
        (extTransProb_nonneg G _ _ _ _)

lemma historyRealWeight_snocHistory (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) {n : ℕ} (h : History E A B n) (a : A) (b : B) (j : E) :
    historyRealWeight G i π σ (n + 1) (snocHistory h a b j) =
      historyRealWeight G i π σ n h * π.kernel n h a * σ.kernel n h b *
        extTransProb G h.2 a b j := by
  simp only [historyRealWeight, snocHistory_fst_last, snocHistory_snd]
  have hprev : (fun k : Fin n ↦ (snocHistory h a b j).1 k.castSucc, h.2) = h :=
    Prod.ext (funext fun k ↦ by simp) rfl
  rw [hprev]

lemma historyRealWeight_succ_eq_zero_of_first_ne (G : RiskSensitiveGame E A B) (j : E)
    (π : Policy1 G) (σ : Policy2 G) :
    ∀ (k : ℕ) (h' : History E A B (k + 1)), (h'.1 0).1 ≠ j →
      historyRealWeight G j π σ (k + 1) h' = 0
  | 0, _, hne => by classical simp [historyRealWeight, hne]
  | k + 1, h', hne => by
      let p_last := h'.1 (Fin.last (k + 1))
      let h_prev : History E A B (k + 1) := (fun r ↦ h'.1 r.castSucc, p_last.1)
      have hsnoc : h' = snocHistory h_prev p_last.2.1 p_last.2.2 h'.2 := (snocHistory_eta h').symm
      rw [hsnoc, historyRealWeight_snocHistory]
      have hprev0 : (h_prev.1 0).1 ≠ j := hne
      rw [historyRealWeight_succ_eq_zero_of_first_ne G j π σ k h_prev hprev0]; ring

lemma historyRealWeight_prependHistory_markov (G : RiskSensitiveGame E A B)
    (i i₀ : E) (a₀ : A) (b₀ : B) (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G) :
    ∀ (n : ℕ) (h : History E A B n),
      historyRealWeight G i φ.toPolicy1 ψ.toPolicy2 (n + 1) (prependHistory i₀ a₀ b₀ h) =
        (by classical exact if i₀ = i then (1 : ℝ) else 0) *
          φ.kernel 0 i₀ a₀ * ψ.kernel 0 i₀ b₀ *
          (∑ i₁ : E, extTransProb G i₀ a₀ b₀ i₁ *
            historyRealWeight G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2 n h)
  | 0, h => by
    classical
    simp only [historyRealWeight, prependHistory_snd,
      MarkovPolicy1.toPolicy1_kernel, MarkovPolicy2.toPolicy2_kernel]
    rw [Finset.sum_eq_single h.2]
    · simp
    · intro i₁ _ hi₁; simp [hi₁.symm]
    · intro hm; exact (hm (Finset.mem_univ h.2)).elim
  | n + 1, h => by
    classical
    let p_last := h.1 (Fin.last n)
    let h_prev : History E A B n := (fun k ↦ h.1 k.castSucc, p_last.1)
    have hsnoc : h = snocHistory h_prev p_last.2.1 p_last.2.2 h.2 := (snocHistory_eta h).symm
    rw [hsnoc, prependHistory_snocHistory, historyRealWeight_snocHistory,
      historyRealWeight_prependHistory_markov G i i₀ a₀ b₀ φ ψ n h_prev]
    simp only [MarkovPolicy1.toPolicy1_kernel, MarkovPolicy2.toPolicy2_kernel,
      prependHistory_snd, historyRealWeight_snocHistory, MarkovPolicy1.tail_kernel,
      MarkovPolicy2.tail_kernel]
    have hsum :
        (∑ i₁ : E, extTransProb G i₀ a₀ b₀ i₁ *
            historyRealWeight G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2 n h_prev) *
          φ.kernel (n + 1) h_prev.2 p_last.2.1 *
          ψ.kernel (n + 1) h_prev.2 p_last.2.2 *
          extTransProb G h_prev.2 p_last.2.1 p_last.2.2 h.2 =
        ∑ i₁ : E, extTransProb G i₀ a₀ b₀ i₁ *
          (historyRealWeight G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2 n h_prev *
            φ.kernel (n + 1) h_prev.2 p_last.2.1 *
            ψ.kernel (n + 1) h_prev.2 p_last.2.2 *
            extTransProb G h_prev.2 p_last.2.1 p_last.2.2 h.2) := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc
      ((if i₀ = i then (1 : ℝ) else 0) * φ.kernel 0 i₀ a₀ * ψ.kernel 0 i₀ b₀ *
          ∑ i₁ : E, extTransProb G i₀ a₀ b₀ i₁ *
            historyRealWeight G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2 n h_prev) *
          φ.kernel (n + 1) h_prev.2 p_last.2.1 *
          ψ.kernel (n + 1) h_prev.2 p_last.2.2 *
          extTransProb G h_prev.2 p_last.2.1 p_last.2.2 h.2
        = (if i₀ = i then (1 : ℝ) else 0) * φ.kernel 0 i₀ a₀ * ψ.kernel 0 i₀ b₀ *
          ((∑ i₁ : E, extTransProb G i₀ a₀ b₀ i₁ *
              historyRealWeight G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2 n h_prev) *
            φ.kernel (n + 1) h_prev.2 p_last.2.1 *
            ψ.kernel (n + 1) h_prev.2 p_last.2.2 *
            extTransProb G h_prev.2 p_last.2.1 p_last.2.2 h.2) := by ring
      _ = _ := by rw [hsum]

private noncomputable def prefixRealWeight (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) : ∀ n : ℕ, (Π _k : Iic n, E × A × B) → ℝ
  | 0, x => initStepWeight G i π σ (x ⟨0, mem_Iic.mpr le_rfl⟩)
  | n + 1, x =>
      prefixRealWeight G i π σ n (frestrictLe₂ (π := fun _ : ℕ ↦ E × A × B) n.le_succ x) *
        stepWeight G π σ n (frestrictLe₂ (π := fun _ : ℕ ↦ E × A × B) n.le_succ x)
          (x ⟨n + 1, mem_Iic.mpr le_rfl⟩)

private lemma prefixRealWeight_nonneg (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) : ∀ n x, 0 ≤ prefixRealWeight G i π σ n x
  | 0, _ => by dsimp [prefixRealWeight]; exact initStepWeight_nonneg G i π σ _
  | n + 1, _ => by
      dsimp [prefixRealWeight]
      exact mul_nonneg (prefixRealWeight_nonneg G i π σ n _) (stepWeight_nonneg G π σ n _ _)

private lemma prefixRealWeight_historyActionToPrefix (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    ∀ (n : ℕ) (h : History E A B n) (a : A) (b : B),
      prefixRealWeight G i π σ n (historyActionToPrefix h a b) =
        historyRealWeight G i π σ n h * π.kernel n h a * σ.kernel n h b
  | 0, h, a, b => by
    have h0 : historyActionToPrefix h a b ⟨0, mem_Iic.mpr le_rfl⟩ = (h.2, a, b) := by
      simp [historyActionToPrefix]
    dsimp only [prefixRealWeight]
    rw [h0]
    dsimp only [initStepWeight, historyRealWeight]
    rw [historyZeroEquiv_symm_snd_eq h]
  | n + 1, h, a, b => by
    let p_last := h.1 (Fin.last n)
    let h_prev : History E A B n := (fun k ↦ h.1 k.castSucc, p_last.1)
    have hsnoc : h = snocHistory h_prev p_last.2.1 p_last.2.2 h.2 := (snocHistory_eta h).symm
    rw [hsnoc]
    dsimp only [prefixRealWeight]
    rw [frestrictLe₂_historyActionToPrefix_snoc,
      prefixRealWeight_historyActionToPrefix G i π σ n h_prev p_last.2.1 p_last.2.2]
    have hlast_eval :
        historyActionToPrefix (snocHistory h_prev p_last.2.1 p_last.2.2 h.2) a b
          ⟨n + 1, mem_Iic.mpr le_rfl⟩ = (h.2, a, b) := by simp [historyActionToPrefix]
    have hprev_eval :
        historyActionToPrefix h_prev p_last.2.1 p_last.2.2 ⟨n, mem_Iic.mpr le_rfl⟩ =
          (h_prev.2, p_last.2.1, p_last.2.2) := by simp [historyActionToPrefix]
    simp only [stepWeight, hlast_eval, hprev_eval, prefixHistory_historyActionToPrefix,
      historyRealWeight_snocHistory]
    have hp1 : h_prev.2 = p_last.1 := rfl
    rw [hp1]; ring

end TransitionWeights

section PathLaw

variable {E A B : Type*} [Fintype E] [Finite A] [Finite B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

/-- Probability measure on `E × A × B` induced by `initStepPMF` for the initial stage triple. -/
noncomputable def initStepMeasure (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) : Measure (E × A × B) :=
  (initStepPMF G i π σ).toMeasure

instance instIsProbabilityMeasureInitStepMeasure (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    IsProbabilityMeasure (initStepMeasure G i π σ) :=
  PMF.toMeasure.isProbabilityMeasure (initStepPMF G i π σ)

/-- One-step transition probability kernel from `Iic n`-indexed prefixes to `E × A × B` for
Ionescu-Tulcea trajectory construction. -/
noncomputable def stepKernel (G : RiskSensitiveGame E A B) (π : Policy1 G) (σ : Policy2 G)
    (n : ℕ) : Kernel (Π _k : Iic n, E × A × B) (E × A × B) where
  toFun x := (stepPMF G π σ n x).toMeasure
  measurable' := Measurable.of_discrete

instance instIsMarkovKernelStepKernel (G : RiskSensitiveGame E A B) (π : Policy1 G)
    (σ : Policy2 G) (n : ℕ) : IsMarkovKernel (stepKernel G π σ n) :=
  ⟨fun x ↦ PMF.toMeasure.isProbabilityMeasure (stepPMF G π σ n x)⟩

/-- Canonical trajectory probability measure $\mathbb{P}_i^{\pi,\sigma}$ on
$(E \times A \times B)^\infty$ constructed via the Ionescu-Tulcea theorem (`Kernel.trajMeasure`). -/
noncomputable def pathLaw (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) : Measure (Trajectory E A B) :=
  Kernel.trajMeasure (X := fun _ : ℕ ↦ E × A × B)
    (initStepMeasure G i π σ) (stepKernel G π σ)

/-- `pathLaw G i π σ` is a probability measure on trajectories. -/
instance instIsProbabilityMeasurePathLaw (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    IsProbabilityMeasure (pathLaw G i π σ) := by
  unfold pathLaw; infer_instance

lemma measure_set_eq_sum_singletons {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) (S : Set α) :
    ν S = ∑ x : α, S.indicator (fun y ↦ ν {y}) x := by
  classical
  have hS : S = ⋃ x ∈ Finset.univ.filter (· ∈ S), ({x} : Set α) := by ext x; simp
  nth_rw 1 [hS]
  rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx]

private lemma map_frestrictLe_zero_pathLaw_singleton (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (x : Π _k : Iic 0, E × A × B) :
    ((pathLaw G i π σ).map (frestrictLe 0)) {x} =
      ENNReal.ofReal (prefixRealWeight G i π σ 0 x) := by
  have hmap : (pathLaw G i π σ).map (frestrictLe (π := fun _ : ℕ ↦ E × A × B) 0) =
      (initStepMeasure G i π σ).map
        (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E × A × B)).symm := by
    rw [pathLaw, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  rw [hmap, Measure.map_apply (MeasurableEquiv.measurable _) (measurableSet_singleton x)]
  have hpre : (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E × A × B)).symm ⁻¹' {x} =
      {x ⟨0, mem_Iic.mpr le_rfl⟩} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ by simpa [MeasurableEquiv.piUnique] using congrFun hp ⟨0, mem_Iic.mpr le_rfl⟩,
      fun hp ↦ funext fun ⟨k, hk⟩ ↦ ?_⟩
    cases Nat.eq_zero_of_le_zero (mem_Iic.mp hk)
    simpa [MeasurableEquiv.piUnique] using hp
  rw [hpre, initStepMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    initStepPMF, PMF.ofFinset_apply, prefixRealWeight]

private lemma map_frestrictLe_pathLaw_singleton (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    ∀ (n : ℕ) (x : Π _k : Iic n, E × A × B),
      ((pathLaw G i π σ).map (frestrictLe n)) {x} =
        ENNReal.ofReal (prefixRealWeight G i π σ n x)
  | 0, x => map_frestrictLe_zero_pathLaw_singleton G i π σ x
  | n + 1, x => by
    let x_prev : Π _k : Iic n, E × A × B :=
      frestrictLe₂ (π := fun _ : ℕ ↦ E × A × B) n.le_succ x
    let q : E × A × B := x ⟨n + 1, mem_Iic.mpr le_rfl⟩
    have hx_pre :
        frestrictLe (π := fun _ : ℕ ↦ E × A × B) (n + 1) ⁻¹' {x} =
          (fun ω : Trajectory E A B ↦
            (frestrictLe (π := fun _ : ℕ ↦ E × A × B) n ω, ω (n + 1))) ⁻¹' {(x_prev, q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨fun hω ↦ ⟨funext fun ⟨k, hk⟩ ↦ ?_, ?_⟩,
        fun ⟨hprev, hlast⟩ ↦ funext fun ⟨k, hk⟩ ↦ ?_⟩
      · simpa [x_prev, frestrictLe, frestrictLe₂] using
          congrFun hω ⟨k, mem_Iic.mpr ((mem_Iic.mp hk).trans n.le_succ)⟩
      · simpa [q, frestrictLe] using congrFun hω ⟨n + 1, mem_Iic.mpr le_rfl⟩
      · rcases Nat.of_le_succ (mem_Iic.mp hk) with hkn | rfl
        · simpa [x_prev, frestrictLe, frestrictLe₂] using congrFun hprev ⟨k, mem_Iic.mpr hkn⟩
        · simpa [q, frestrictLe] using hlast
    rw [Measure.map_apply (measurable_frestrictLe (n + 1)) (measurableSet_singleton x), hx_pre,
      ← Measure.map_apply (by fun_prop) (measurableSet_singleton (x_prev, q))]
    have hcomp :
        (pathLaw G i π σ).map
            (fun ω : Trajectory E A B ↦
              (frestrictLe (π := fun _ : ℕ ↦ E × A × B) n ω, ω (n + 1))) =
          ((pathLaw G i π σ).map (frestrictLe (π := fun _ : ℕ ↦ E × A × B) n)) ⊗ₘ
            stepKernel G π σ n := by
      rw [pathLaw]
      exact (@Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (fun _ : ℕ ↦ E × A × B) (fun _ ↦ inferInstance) (stepKernel G π σ)
        (fun m ↦ instIsMarkovKernelStepKernel G π σ m) (initStepMeasure G i π σ)
        (instIsProbabilityMeasureInitStepMeasure G i π σ) n).symm
    have hsing : ({(x_prev, q)} : Set _) = ({x_prev} : Set _) ×ˢ ({q} : Set _) := by
      ext ⟨u, v⟩; simp
    rw [hcomp, hsing, Measure.compProd_apply_prod (measurableSet_singleton x_prev)
      (measurableSet_singleton q), lintegral_singleton]
    have hstep : stepKernel G π σ n x_prev {q} = ENNReal.ofReal (stepWeight G π σ n x_prev q) := by
      change (stepPMF G π σ n x_prev).toMeasure {q} = _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q), stepPMF,
        PMF.ofFinset_apply]
    rw [hstep, mul_comm, map_frestrictLe_pathLaw_singleton G i π σ n x_prev,
      ← ENNReal.ofReal_mul (prefixRealWeight_nonneg G i π σ n x_prev)]
    rfl

lemma pathLaw_history_action_eq_ofReal (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) (h : History E A B n) (a : A) (b : B) :
    pathLaw G i π σ {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b} =
      ENNReal.ofReal (historyRealWeight G i π σ n h * π.kernel n h a * σ.kernel n h b) := by
  have hset : {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b} =
      frestrictLe (π := fun _ : ℕ ↦ E × A × B) n ⁻¹' {historyActionToPrefix h a b} := by
    ext ω; exact historyAt_and_actions_iff_frestrictLe
  rw [hset, ← Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _),
    map_frestrictLe_pathLaw_singleton, prefixRealWeight_historyActionToPrefix]

lemma pathLaw_history_eq_ofReal (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) (h : History E A B n) :
    pathLaw G i π σ {ω | historyAt n ω = h} =
      ENNReal.ofReal (historyRealWeight G i π σ n h) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have hpart : {ω : Trajectory E A B | historyAt n ω = h} =
      ⋃ p : A × B, {ω | historyAt n ω = h ∧ action1At n ω = p.1 ∧ action2At n ω = p.2} := by
    ext ω; simp
  rw [hpart, measure_iUnion]
  · rw [tsum_fintype]
    simp_rw [pathLaw_history_action_eq_ofReal]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a : A,
          ∑ b : B, historyRealWeight G i π σ n h * π.kernel n h a * σ.kernel n h b =
            historyRealWeight G i π σ n h * π.kernel n h a := fun a ↦ by
        rw [← Finset.mul_sum, (σ.isProbDistOn n h).sum_univ_eq_one, mul_one]
      simp_rw [h1, ← Finset.mul_sum]
      rw [(π.isProbDistOn n h).sum_univ_eq_one, mul_one]
    · intro p _
      exact mul_nonneg (mul_nonneg (historyRealWeight_nonneg G i π σ n h)
        ((π.isProbDistOn n h).nonneg p.1)) ((σ.isProbDistOn n h).nonneg p.2)
  · intro p q hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, ha1, hb1⟩ ⟨_, ha2, hb2⟩
    exact hpq (Prod.ext (ha1.symm.trans ha2) (hb1.symm.trans hb2))
  · exact fun p ↦ measurableSet_historyAt_actions_eq n h p.1 p.2

private lemma pathLaw_history_action_nextState_eq_ofReal (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) (h : History E A B n) (a : A) (b : B) (j : E) :
    pathLaw G i π σ
      {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b ∧ stateAt (n + 1) ω = j} =
      ENNReal.ofReal
        (historyRealWeight G i π σ n h * π.kernel n h a * σ.kernel n h b *
          extTransProb G h.2 a b j) := by
  rw [history_action_nextState_set_eq_snoc, pathLaw_history_eq_ofReal,
    historyRealWeight_snocHistory]

/-! #### Ionescu-Tulcea specification, existence, and uniqueness -/

/-- Specification of the trajectory probability measure $\mathbb{P}_i^{\pi,\sigma}$ from the
initial state distribution and one-step conditional action and state transition laws on all
admissible histories. -/
structure IsPathLawSpec (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (μ : Measure (Trajectory E A B)) : Prop where
  /-- `μ` is a probability measure on trajectories. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Initial state condition $\mu(X_0 = i) = 1$. -/
  init_state_eq_one : μ {ω | stateAt 0 ω = i} = 1
  /-- Conditional action distribution given any admissible history $h_n \in H_n$. -/
  action_step : ∀ (n : ℕ) (h : History E A B n), IsAdmissibleHistory G n h → ∀ (a : A) (b : B),
    μ {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b} =
      μ {ω | historyAt n ω = h} * ENNReal.ofReal (π.kernel n h a * σ.kernel n h b)
  /-- Conditional next-state distribution given an admissible history $h_n \in H_n$ and admissible
  actions $a_n \in A(i_n)$, $b_n \in B(i_n)$. -/
  state_step : ∀ (n : ℕ) (h : History E A B n), IsAdmissibleHistory G n h →
    ∀ a ∈ G.admA h.2, ∀ b ∈ G.admB h.2, ∀ j : E,
      μ {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b ∧ stateAt (n + 1) ω = j} =
        μ {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b} *
          ENNReal.ofReal (G.transProb h.2 a b j)

/-- `pathLaw G i π σ` satisfies the full Ionescu-Tulcea trajectory specification. -/
theorem isPathLawSpec_pathLaw (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    IsPathLawSpec G i π σ (pathLaw G i π σ) where
  isProbabilityMeasure := inferInstance
  init_state_eq_one := by
    have hset : {ω : Trajectory E A B | stateAt 0 ω = i} =
        {ω | historyAt 0 ω = historyZeroEquiv.symm i} := by ext ω; simp [historyAt_zero]
    rw [hset, pathLaw_history_eq_ofReal]
    classical simp [historyRealWeight]
  action_step n h _ a b := by
    rw [pathLaw_history_action_eq_ofReal, pathLaw_history_eq_ofReal, mul_assoc,
      ENNReal.ofReal_mul (historyRealWeight_nonneg G i π σ n h)]
  state_step n h _ a ha b hb j := by
    rw [pathLaw_history_action_nextState_eq_ofReal, pathLaw_history_action_eq_ofReal,
      extTransProb_eq_of_mem G ha hb,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (historyRealWeight_nonneg G i π σ n h)
        ((π.isProbDistOn n h).nonneg a)) ((σ.isProbDistOn n h).nonneg b))]

omit [Finite A] [Finite B] in
/-- Conditional probability form of the action-selection law under any `IsPathLawSpec` measure
whenever the conditioning history has nonzero probability. -/
theorem IsPathLawSpec.cond_action_eq {G : RiskSensitiveGame E A B} {i : E}
    {π : Policy1 G} {σ : Policy2 G} {μ : Measure (Trajectory E A B)}
    (hspec : IsPathLawSpec G i π σ μ) {n : ℕ} {h : History E A B n}
    (hadm : IsAdmissibleHistory G n h) (hpos : μ {ω | historyAt n ω = h} ≠ 0) (a : A) (b : B) :
    μ[{ω | action1At n ω = a ∧ action2At n ω = b} | {ω | historyAt n ω = h}] =
      ENNReal.ofReal (π.kernel n h a * σ.kernel n h b) := by
  let _ := hspec.isProbabilityMeasure
  rw [ProbabilityTheory.cond_apply (measurableSet_historyAt_eq n h)]
  have hinter :
      ({ω | historyAt n ω = h} ∩ {ω | action1At n ω = a ∧ action2At n ω = b}) =
        {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b} := by ext ω; simp
  rw [hinter, hspec.action_step n h hadm a b, ← mul_assoc,
    ENNReal.inv_mul_cancel hpos (measure_ne_top μ _), one_mul]

omit [Finite A] [Finite B] in
/-- Conditional probability form of the state-transition law under any `IsPathLawSpec` measure
whenever the conditioning state-action history has nonzero probability. -/
theorem IsPathLawSpec.cond_nextState_eq {G : RiskSensitiveGame E A B} {i : E}
    {π : Policy1 G} {σ : Policy2 G} {μ : Measure (Trajectory E A B)}
    (hspec : IsPathLawSpec G i π σ μ) {n : ℕ} {h : History E A B n}
    (hadm : IsAdmissibleHistory G n h) {a : A} (ha : a ∈ G.admA h.2) {b : B}
    (hb : b ∈ G.admB h.2)
    (hpos : μ {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b} ≠ 0) (j : E) :
    μ[{ω | stateAt (n + 1) ω = j} |
        {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b}] =
      ENNReal.ofReal (G.transProb h.2 a b j) := by
  let _ := hspec.isProbabilityMeasure
  rw [ProbabilityTheory.cond_apply (measurableSet_historyAt_actions_eq n h a b)]
  have hinter :
      ({ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b} ∩
          {ω | stateAt (n + 1) ω = j}) =
        {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b ∧
          stateAt (n + 1) ω = j} := by
    ext ω; simp [and_assoc]
  rw [hinter, hspec.state_step n h hadm a ha b hb j, ← mul_assoc,
    ENNReal.inv_mul_cancel hpos (measure_ne_top μ _), one_mul]

omit [Finite A] [Finite B] [MeasurableSingletonClass E] [MeasurableSingletonClass A]
  [MeasurableSingletonClass B] in
private lemma IsPathLawSpec.history_eq_zero_of_not_admissible {G : RiskSensitiveGame E A B} {i : E}
    {π : Policy1 G} {σ : Policy2 G} {μ : Measure (Trajectory E A B)}
    (hspec : IsPathLawSpec G i π σ μ) :
    ∀ (n : ℕ) (h : History E A B n), ¬ IsAdmissibleHistory G n h →
      μ {ω | historyAt n ω = h} = 0
  | 0, h, hnot => (hnot (isAdmissibleHistory_zero G h)).elim
  | n + 1, h, hnot => by
    let p_last := h.1 (Fin.last n)
    let h_prev : History E A B n := (fun k ↦ h.1 k.castSucc, p_last.1)
    have hsnoc : h = snocHistory h_prev p_last.2.1 p_last.2.2 h.2 := (snocHistory_eta h).symm
    rw [hsnoc] at hnot ⊢
    rw [isAdmissibleHistory_snocHistory_iff] at hnot
    rw [← history_action_nextState_set_eq_snoc]
    have hsub1 :
        {ω : Trajectory E A B |
          historyAt n ω = h_prev ∧ action1At n ω = p_last.2.1 ∧
            action2At n ω = p_last.2.2 ∧ stateAt (n + 1) ω = h.2} ⊆
        {ω | historyAt n ω = h_prev ∧ action1At n ω = p_last.2.1 ∧ action2At n ω = p_last.2.2} :=
      fun _ hω ↦ ⟨hω.1, hω.2.1, hω.2.2.1⟩
    by_cases hadm : IsAdmissibleHistory G n h_prev
    · have hab : ¬ (p_last.2.1 ∈ G.admA h_prev.2 ∧ p_last.2.2 ∈ G.admB h_prev.2) :=
        fun h2 ↦ hnot ⟨hadm, h2⟩
      have hzero : π.kernel n h_prev p_last.2.1 * σ.kernel n h_prev p_last.2.2 = 0 := by
        by_cases ha : p_last.2.1 ∈ G.admA h_prev.2
        · have hb : p_last.2.2 ∉ G.admB h_prev.2 := fun hb ↦ hab ⟨ha, hb⟩
          rw [(σ.isProbDistOn n h_prev).eq_zero_of_notMem hb, mul_zero]
        · rw [(π.isProbDistOn n h_prev).eq_zero_of_notMem ha, zero_mul]
      refine measure_mono_null hsub1 ?_
      rw [hspec.action_step n h_prev hadm, hzero, ENNReal.ofReal_zero, mul_zero]
    · have hsub2 :
          {ω : Trajectory E A B |
            historyAt n ω = h_prev ∧ action1At n ω = p_last.2.1 ∧ action2At n ω = p_last.2.2} ⊆
          {ω | historyAt n ω = h_prev} := fun _ hω ↦ hω.1
      exact measure_mono_null (hsub1.trans hsub2)
        (hspec.history_eq_zero_of_not_admissible n h_prev hadm)

private lemma IsPathLawSpec.history_measure_eq {G : RiskSensitiveGame E A B} {i : E}
    {π : Policy1 G} {σ : Policy2 G} {μ : Measure (Trajectory E A B)}
    (hspec : IsPathLawSpec G i π σ μ) :
    ∀ (n : ℕ) (h : History E A B n),
      μ {ω | historyAt n ω = h} = pathLaw G i π σ {ω | historyAt n ω = h}
  | 0, h => by
    let _ := hspec.isProbabilityMeasure
    classical
    have hh : h = historyZeroEquiv.symm h.2 := (historyZeroEquiv_symm_snd_eq h).symm
    have hset : {ω : Trajectory E A B | historyAt 0 ω = h} = {ω | stateAt 0 ω = h.2} := by
      ext ω; rw [Set.mem_ofPred_eq, historyAt_zero, hh]; simp
    rw [pathLaw_history_eq_ofReal, hset]
    by_cases h2 : h.2 = i
    · rw [h2, hspec.init_state_eq_one]
      have hwt : historyRealWeight G i π σ 0 h = 1 := by simp [historyRealWeight, h2]
      rw [hwt, ENNReal.ofReal_one]
    · have hsub : {ω : Trajectory E A B | stateAt 0 ω = h.2} ⊆ {ω | stateAt 0 ω = i}ᶜ :=
        fun _ hω hωi ↦ h2 (hω.symm.trans hωi)
      have hcompl : μ {ω | stateAt 0 ω = i}ᶜ = 0 := by
        rw [measure_compl (measurableSet_stateAt_eq 0 i) (measure_ne_top μ _),
          hspec.init_state_eq_one, measure_univ, tsub_self]
      rw [measure_mono_null hsub hcompl]; simp [historyRealWeight, h2]
  | n + 1, h => by
    by_cases hadm : IsAdmissibleHistory G (n + 1) h
    · let p_last := h.1 (Fin.last n)
      let h_prev : History E A B n := (fun k ↦ h.1 k.castSucc, p_last.1)
      have hsnoc : h = snocHistory h_prev p_last.2.1 p_last.2.2 h.2 := (snocHistory_eta h).symm
      rw [hsnoc] at hadm ⊢
      obtain ⟨hadm_prev, ha, hb⟩ := isAdmissibleHistory_snocHistory_iff.mp hadm
      rw [← history_action_nextState_set_eq_snoc,
        hspec.state_step n h_prev hadm_prev p_last.2.1 ha p_last.2.2 hb h.2,
        hspec.action_step n h_prev hadm_prev p_last.2.1 p_last.2.2,
        hspec.history_measure_eq n h_prev,
        ← (isPathLawSpec_pathLaw G i π σ).action_step n h_prev hadm_prev p_last.2.1 p_last.2.2,
        ← (isPathLawSpec_pathLaw G i π σ).state_step n h_prev hadm_prev p_last.2.1 ha
          p_last.2.2 hb h.2]
    · rw [hspec.history_eq_zero_of_not_admissible (n + 1) h hadm,
        (isPathLawSpec_pathLaw G i π σ).history_eq_zero_of_not_admissible (n + 1) h hadm]

/-- Any probability measure satisfying `IsPathLawSpec G i π σ` coincides with `pathLaw G i π σ`. -/
theorem IsPathLawSpec.eq_pathLaw {G : RiskSensitiveGame E A B} {i : E}
    {π : Policy1 G} {σ : Policy2 G} {μ : Measure (Trajectory E A B)}
    (hspec : IsPathLawSpec G i π σ μ) : μ = pathLaw G i π σ := by
  let _ := hspec.isProbabilityMeasure
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have h_univ : μ Set.univ = pathLaw G i π σ Set.univ := by rw [measure_univ, measure_univ]
  refine ext_of_generate_finite (measurableCylinders fun _ : ℕ ↦ E × A × B)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun C hC ↦ ?_) h_univ
  rw [measurableCylinders_nat] at hC
  simp only [Set.mem_iUnion, exists_prop, Set.mem_singleton_iff] at hC
  rcases hC with ⟨n, T, hT, rfl⟩
  have hcyl : cylinder (Iic n) T =
      frestrictLe (π := fun _ : ℕ ↦ E × A × B) n ⁻¹' T := rfl
  rw [hcyl, ← Measure.map_apply (measurable_frestrictLe n) hT,
    ← Measure.map_apply (measurable_frestrictLe n) hT,
    measure_set_eq_sum_singletons, measure_set_eq_sum_singletons]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ T
  · simp only [Set.indicator_of_mem hx]
    let h_x : History E A B n :=
      (fun k : Fin n ↦ x ⟨k.1, mem_Iic.mpr (Nat.le_of_lt k.2)⟩,
        (x ⟨n, mem_Iic.mpr le_rfl⟩).1)
    let a_x : A := (x ⟨n, mem_Iic.mpr le_rfl⟩).2.1
    let b_x : B := (x ⟨n, mem_Iic.mpr le_rfl⟩).2.2
    have hx_eq : x = historyActionToPrefix h_x a_x b_x := prefix_eta x
    rw [hx_eq, Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _),
      Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _)]
    have hpre :
        frestrictLe (π := fun _ : ℕ ↦ E × A × B) n ⁻¹' {historyActionToPrefix h_x a_x b_x} =
          {ω | historyAt n ω = h_x ∧ action1At n ω = a_x ∧ action2At n ω = b_x} := by
      ext ω; exact historyAt_and_actions_iff_frestrictLe.symm
    rw [hpre]
    by_cases hadm : IsAdmissibleHistory G n h_x
    · rw [hspec.action_step n h_x hadm a_x b_x,
        (isPathLawSpec_pathLaw G i π σ).action_step n h_x hadm a_x b_x,
        hspec.history_measure_eq n h_x]
    · have hsub :
          {ω : Trajectory E A B |
            historyAt n ω = h_x ∧ action1At n ω = a_x ∧ action2At n ω = b_x} ⊆
          {ω | historyAt n ω = h_x} := fun _ hω ↦ hω.1
      rw [measure_mono_null hsub (hspec.history_eq_zero_of_not_admissible n h_x hadm),
        measure_mono_null hsub
          ((isPathLawSpec_pathLaw G i π σ).history_eq_zero_of_not_admissible n h_x hadm)]
  · simp [hx]

/-- **Ionescu-Tulcea existence and uniqueness theorem** for the stochastic game trajectory measure
$\mathbb{P}_i^{\pi,\sigma}$. -/
theorem existsUnique_isPathLawSpec (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    ∃! μ : Measure (Trajectory E A B), IsPathLawSpec G i π σ μ :=
  ⟨pathLaw G i π σ, isPathLawSpec_pathLaw G i π σ, fun _ hμ ↦ hμ.eq_pathLaw⟩

/-! #### Almost-everywhere admissibility, prefix probabilities, and expectations -/

lemma historyProb_zero [DecidableEq E] (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (h₀ : History E A B 0) :
    (pathLaw G i π σ).real {ω | historyAt 0 ω = h₀} = if h₀.2 = i then 1 else 0 := by
  rw [measureReal_def, pathLaw_history_eq_ofReal]
  unfold historyRealWeight; split_ifs <;> simp

lemma stateAt_zero_prob [DecidableEq E] (G : RiskSensitiveGame E A B) (i j : E)
    (π : Policy1 G) (σ : Policy2 G) :
    (pathLaw G i π σ).real {ω | stateAt 0 ω = j} = if j = i then 1 else 0 := by
  have hset : {ω : Trajectory E A B | stateAt 0 ω = j} =
      {ω | historyAt 0 ω = historyZeroEquiv.symm j} := by ext ω; simp [historyAt_zero]
  rw [hset, historyProb_zero]; rfl

lemma stateAt_zero_prob_self (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    (pathLaw G i π σ).real {ω | stateAt 0 ω = i} = 1 := by
  classical
  have h0 := stateAt_zero_prob G i i π σ
  simpa using h0

lemma historyActionProb_eq (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) (h : History E A B n) (a : A) (b : B) :
    (pathLaw G i π σ).real {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b} =
      (pathLaw G i π σ).real {ω | historyAt n ω = h} * π.kernel n h a * σ.kernel n h b := by
  rw [measureReal_def, measureReal_def, pathLaw_history_action_eq_ofReal,
    pathLaw_history_eq_ofReal,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (historyRealWeight_nonneg G i π σ n h)
      ((π.isProbDistOn n h).nonneg a)) ((σ.isProbDistOn n h).nonneg b)),
    ENNReal.toReal_ofReal (historyRealWeight_nonneg G i π σ n h)]

/-- Recursive real probability formula for $(n+1)$-step histories `snocHistory h a b j` under
`pathLaw G i π σ`, valid for all `(a, b, j)` since policy kernels vanish outside admissible
actions. -/
theorem historyProb_snoc (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) {n : ℕ} (h : History E A B n) (a : A) (b : B) (j : E) :
    (pathLaw G i π σ).real {ω | historyAt (n + 1) ω = snocHistory h a b j} =
      (pathLaw G i π σ).real {ω | historyAt n ω = h} *
        π.kernel n h a * σ.kernel n h b * G.transProb h.2 a b j := by
  rw [measureReal_def, measureReal_def, pathLaw_history_eq_ofReal, pathLaw_history_eq_ofReal,
    historyRealWeight_snocHistory,
    ENNReal.toReal_ofReal (historyRealWeight_nonneg G i π σ n h)]
  by_cases hab : a ∈ G.admA h.2 ∧ b ∈ G.admB h.2
  · rw [extTransProb_eq_of_mem G hab.1 hab.2,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_nonneg
        (historyRealWeight_nonneg G i π σ n h) ((π.isProbDistOn n h).nonneg a))
        ((σ.isProbDistOn n h).nonneg b)) (G.transProb_nonneg h.2 a hab.1 b hab.2 j))]
  · have hprod : π.kernel n h a * σ.kernel n h b = 0 := by
      by_cases ha : a ∈ G.admA h.2
      · have hb : b ∉ G.admB h.2 := fun hb ↦ hab ⟨ha, hb⟩
        rw [(σ.isProbDistOn n h).eq_zero_of_notMem hb, mul_zero]
      · rw [(π.isProbDistOn n h).eq_zero_of_notMem ha, zero_mul]
    have hzero1 : historyRealWeight G i π σ n h * π.kernel n h a * σ.kernel n h b *
        extTransProb G h.2 a b j = 0 := by
      rw [mul_assoc (historyRealWeight G i π σ n h), hprod, mul_zero, zero_mul]
    have hzero2 : historyRealWeight G i π σ n h * π.kernel n h a * σ.kernel n h b *
        G.transProb h.2 a b j = 0 := by
      rw [mul_assoc (historyRealWeight G i π σ n h), hprod, mul_zero, zero_mul]
    rw [hzero1, hzero2, ENNReal.ofReal_zero, ENNReal.toReal_zero]

lemma historyActionNextStateProb_eq (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) (h : History E A B n) (a : A) (b : B) (j : E) :
    (pathLaw G i π σ).real
      {ω | historyAt n ω = h ∧ action1At n ω = a ∧ action2At n ω = b ∧ stateAt (n + 1) ω = j} =
      (pathLaw G i π σ).real {ω | historyAt n ω = h} *
        π.kernel n h a * σ.kernel n h b * G.transProb h.2 a b j := by
  rw [history_action_nextState_set_eq_snoc, historyProb_snoc]

/-- Almost every trajectory under `pathLaw G i π σ` starts at `i` and chooses admissible actions
and admissible histories at every stage. -/
theorem ae_admissible_pathLaw (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    ∀ᵐ ω ∂(pathLaw G i π σ),
      stateAt 0 ω = i ∧
        ∀ n : ℕ, action1At n ω ∈ G.admA (stateAt n ω) ∧
          action2At n ω ∈ G.admB (stateAt n ω) ∧
          IsAdmissibleHistory G n (historyAt n ω) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have h0 : ∀ᵐ ω ∂(pathLaw G i π σ), stateAt 0 ω = i := by
    rw [ae_iff]
    change pathLaw G i π σ {ω | stateAt 0 ω = i}ᶜ = 0
    rw [measure_compl (measurableSet_stateAt_eq 0 i) (measure_ne_top _ _),
      (isPathLawSpec_pathLaw G i π σ).init_state_eq_one, measure_univ, tsub_self]
  have h_all : ∀ n : ℕ, ∀ᵐ ω ∂(pathLaw G i π σ),
      action1At n ω ∈ G.admA (stateAt n ω) ∧
        action2At n ω ∈ G.admB (stateAt n ω) ∧
        IsAdmissibleHistory G n (historyAt n ω) := fun n ↦ by
    classical
    have hadm_hist : ∀ᵐ ω ∂(pathLaw G i π σ), IsAdmissibleHistory G n (historyAt n ω) := by
      rw [ae_iff]
      let badH := Finset.univ.filter (fun h : History E A B n ↦ ¬ IsAdmissibleHistory G n h)
      have hsub : {ω : Trajectory E A B | ¬ IsAdmissibleHistory G n (historyAt n ω)} ⊆
          ⋃ h ∈ badH, {ω | historyAt n ω = h} := fun ω hω ↦ by
        simp only [badH, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨historyAt n ω, hω, rfl⟩
      have hzero_sum : ∑ h ∈ badH, pathLaw G i π σ {ω | historyAt n ω = h} = 0 :=
        Finset.sum_eq_zero fun h hh ↦ by
          simp only [badH, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          exact (isPathLawSpec_pathLaw G i π σ).history_eq_zero_of_not_admissible n h hh
      exact measure_mono_null hsub (nonpos_iff_eq_zero.mp
        ((measure_biUnion_finset_le badH _).trans_eq hzero_sum))
    have hadm_act : ∀ᵐ ω ∂(pathLaw G i π σ),
        action1At n ω ∈ G.admA (stateAt n ω) ∧ action2At n ω ∈ G.admB (stateAt n ω) := by
      rw [ae_iff]
      let badP := Finset.univ.filter
        (fun p : History E A B n × A × B ↦ ¬ (p.2.1 ∈ G.admA p.1.2 ∧ p.2.2 ∈ G.admB p.1.2))
      have hsub :
          {ω : Trajectory E A B |
              ¬ (action1At n ω ∈ G.admA (stateAt n ω) ∧ action2At n ω ∈ G.admB (stateAt n ω))} ⊆
            ⋃ p ∈ badP,
              {ω | historyAt n ω = p.1 ∧ action1At n ω = p.2.1 ∧ action2At n ω = p.2.2} :=
        fun ω hω ↦ by
          simp only [badP, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(historyAt n ω, action1At n ω, action2At n ω), hω, rfl, rfl, rfl⟩
      have hzero_sum :
          ∑ p ∈ badP, pathLaw G i π σ
            {ω | historyAt n ω = p.1 ∧ action1At n ω = p.2.1 ∧ action2At n ω = p.2.2} = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          simp only [badP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [pathLaw_history_action_eq_ofReal]
          have hzero : π.kernel n p.1 p.2.1 * σ.kernel n p.1 p.2.2 = 0 := by
            by_cases ha : p.2.1 ∈ G.admA p.1.2
            · have hb : p.2.2 ∉ G.admB p.1.2 := fun hb ↦ hp ⟨ha, hb⟩
              rw [(σ.isProbDistOn n p.1).eq_zero_of_notMem hb, mul_zero]
            · rw [(π.isProbDistOn n p.1).eq_zero_of_notMem ha, zero_mul]
          rw [mul_assoc, hzero, mul_zero, ENNReal.ofReal_zero]
      exact measure_mono_null hsub (nonpos_iff_eq_zero.mp
        ((measure_biUnion_finset_le badP _).trans_eq hzero_sum))
    filter_upwards [hadm_act, hadm_hist] with ω h1 h2 using ⟨h1.1, h1.2, h2⟩
  filter_upwards [h0, ae_all_iff.mpr h_all] with ω h0' hn' using ⟨h0', hn'⟩

omit [Fintype E] in
/-- Any function factoring through a finite prefix `frestrictLe n` is integrable with respect to
any finite measure on trajectories. -/
lemma integrable_comp_frestrictLe [Finite E] {μ : Measure (Trajectory E A B)} [IsFiniteMeasure μ]
    (n : ℕ) (F : (Π _k : Iic n, E × A × B) → ℝ) :
    Integrable (fun ω ↦ F (frestrictLe n ω)) μ :=
  (Integrable.of_finite (μ := μ.map (frestrictLe n)) (f := F)).comp_measurable
    (measurable_frestrictLe n)

end PathLaw

section HistoryExpectation

variable {E A B : Type*} [Fintype E] [Fintype A] [Fintype B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

/-- Integral of a function of the stage-$n$ history $Y_n$ equals the finite sum weighted by
history probabilities. -/
theorem integral_historyAt_eq_sum (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) (F : History E A B n → ℝ) :
    ∫ ω, F (historyAt n ω) ∂(pathLaw G i π σ) =
      ∑ h : History E A B n, (pathLaw G i π σ).real {ω | historyAt n ω = h} * F h := by
  have hf_map : Integrable F ((pathLaw G i π σ).map (historyAt n)) := Integrable.of_finite
  rw [← integral_map (measurable_historyAt n).aemeasurable hf_map.aestronglyMeasurable,
    integral_fintype hf_map]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [smul_eq_mul, map_measureReal_apply (measurable_historyAt n) (measurableSet_singleton h)]
  rfl

end HistoryExpectation

section PathLaw

variable {E A B : Type*} [Fintype E] [Finite A] [Finite B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

omit [Fintype E] in
lemma integrable_historyAt_action_nextState [Finite E] {μ : Measure (Trajectory E A B)}
    [IsFiniteMeasure μ] (n : ℕ) (F : History E A B n → A → B → E → ℝ) :
    Integrable (fun ω ↦ F (historyAt n ω) (action1At n ω) (action2At n ω) (stateAt (n + 1) ω))
      μ := by
  let G_pre : (Π _k : Iic (n + 1), E × A × B) → ℝ := fun x ↦
    F (fun k : Fin n ↦ x ⟨k.1, mem_Iic.mpr (Nat.le_of_lt (k.2.trans n.lt_succ_self))⟩,
        (x ⟨n, mem_Iic.mpr n.le_succ⟩).1)
      (x ⟨n, mem_Iic.mpr n.le_succ⟩).2.1
      (x ⟨n, mem_Iic.mpr n.le_succ⟩).2.2
      (x ⟨n + 1, mem_Iic.mpr le_rfl⟩).1
  exact integrable_comp_frestrictLe (n + 1) G_pre

/-- General one-step conditional expectation / dynamic programming identity along stage $n$:
integrating `g (Y_n) * φ (X_n, A_n, B_n, X_{n+1})` against `pathLaw G i π σ` replaces the stage-$n$
transition by its conditional expectation over admissible actions and next states. -/
theorem integral_historyAt_mul_step_eq (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ)
    (g : History E A B n → ℝ) (φ : E → A → B → E → ℝ) :
    ∫ ω, g (historyAt n ω) * φ (stateAt n ω) (action1At n ω) (action2At n ω) (stateAt (n + 1) ω)
        ∂(pathLaw G i π σ) =
      ∫ ω, g (historyAt n ω) *
        (∑ a ∈ G.admA (stateAt n ω), ∑ b ∈ G.admB (stateAt n ω), ∑ j : E,
          φ (stateAt n ω) a b j * G.transProb (stateAt n ω) a b j *
            π.kernel n (historyAt n ω) a * σ.kernel n (historyAt n ω) b)
        ∂(pathLaw G i π σ) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let F₁ : History E A B (n + 1) → ℝ := fun h' ↦
    let p := h'.1 (Fin.last n)
    g (fun k ↦ h'.1 k.castSucc, p.1) * φ p.1 p.2.1 p.2.2 h'.2
  have hlhs_eq :
      (fun ω : Trajectory E A B ↦
        g (historyAt n ω) * φ (stateAt n ω) (action1At n ω) (action2At n ω) (stateAt (n + 1) ω)) =
      (fun ω ↦ F₁ (historyAt (n + 1) ω)) := by
    funext ω
    simp only [F₁, historyAt_succ, snocHistory_fst_last, snocHistory_snd]
    have hprev : (fun k : Fin n ↦
        (snocHistory (historyAt n ω) (action1At n ω) (action2At n ω) (stateAt (n + 1) ω)).1
          k.castSucc, (historyAt n ω).2) = historyAt n ω :=
      Prod.ext (funext fun k ↦ by simp) rfl
    rw [hprev]; rfl
  rw [hlhs_eq, integral_historyAt_eq_sum]
  let e : (History E A B n × A × B × E) ≃ History E A B (n + 1) :=
    { toFun := fun ⟨h, a, b, j⟩ ↦ snocHistory h a b j
      invFun := fun h' ↦
        let p := h'.1 (Fin.last n)
        ((fun k ↦ h'.1 k.castSucc, p.1), p.2.1, p.2.2, h'.2)
      left_inv := fun ⟨h, a, b, j⟩ ↦ by
        simp only [snocHistory_fst_last, snocHistory_snd, Prod.mk.injEq, and_true]
        exact Prod.ext (funext fun k ↦ by simp) rfl
      right_inv := fun h' ↦ snocHistory_eta h' }
  rw [← Equiv.sum_comp e]
  have heval : ∀ q : History E A B n × A × B × E,
      (pathLaw G i π σ).real {ω | historyAt (n + 1) ω = e q} * F₁ (e q) =
        (pathLaw G i π σ).real {ω | historyAt n ω = q.1} * g q.1 *
          (φ q.1.2 q.2.1 q.2.2.1 q.2.2.2 * G.transProb q.1.2 q.2.1 q.2.2.1 q.2.2.2 *
            π.kernel n q.1 q.2.1 * σ.kernel n q.1 q.2.2.1) := by
    rintro ⟨h, a, b, j⟩
    have hF₁ : F₁ (snocHistory h a b j) = g h * φ h.2 a b j := by
      simp only [F₁, snocHistory_fst_last, snocHistory_snd]
      have hprev : (fun k : Fin n ↦ (snocHistory h a b j).1 k.castSucc, h.2) = h :=
        Prod.ext (funext fun k ↦ by simp) rfl
      rw [hprev]
    change (pathLaw G i π σ).real {ω | historyAt (n + 1) ω = snocHistory h a b j} *
        F₁ (snocHistory h a b j) = _
    rw [historyProb_snoc, hF₁]; ring
  simp_rw [heval]
  rw [Fintype.sum_prod_type]
  let F₂ : History E A B n → ℝ := fun h ↦
    g h * (∑ a ∈ G.admA h.2, ∑ b ∈ G.admB h.2, ∑ j : E,
      φ h.2 a b j * G.transProb h.2 a b j * π.kernel n h a * σ.kernel n h b)
  change _ = ∫ ω, F₂ (historyAt n ω) ∂(pathLaw G i π σ)
  rw [integral_historyAt_eq_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (G.admA h.2))]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ (G.admB h.2))]
    intro b _ hb; simp [(σ.isProbDistOn n h).eq_zero_of_notMem hb]
  · intro a _ ha; simp [(π.isProbDistOn n h).eq_zero_of_notMem ha]

/-- **One-step exponential dynamic programming identity**: for any history functional `g` and
next-state value `u`, the expectation of `g(Y_n) * exp(θ c(X_n, A_n, B_n)) * u(X_{n+1})` equals the
expectation of `g(Y_n)` times the one-step risk-sensitive Bellman backup at `(X_n, Y_n)`. -/
theorem integral_historyAt_mul_exp_cost_mul_nextState (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ)
    (g : History E A B n → ℝ) (u : E → ℝ) :
    ∫ ω, g (historyAt n ω) *
        Real.exp (G.theta * G.cost (stateAt n ω) (action1At n ω) (action2At n ω)) *
        u (stateAt (n + 1) ω) ∂(pathLaw G i π σ) =
      ∫ ω, g (historyAt n ω) *
        (∑ a ∈ G.admA (stateAt n ω), ∑ b ∈ G.admB (stateAt n ω), ∑ j : E,
          Real.exp (G.theta * G.cost (stateAt n ω) a b) * u j *
            G.transProb (stateAt n ω) a b j *
            π.kernel n (historyAt n ω) a * σ.kernel n (historyAt n ω) b)
        ∂(pathLaw G i π σ) := by
  simpa only [mul_assoc] using
    integral_historyAt_mul_step_eq G i π σ n g
      (fun s a b j ↦ Real.exp (G.theta * G.cost s a b) * u j)

end PathLaw

end Papers.arxiv_2505_04546
