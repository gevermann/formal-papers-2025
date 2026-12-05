module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Guo, Xin Wen, "Nonstationary
   nonzero-sum Markov games under a probability criterion", arXiv:2505.10126,
   https://arxiv.org/abs/2505.10126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10126.Continuity

/-!
# Nonstationary Nonzero-Sum Markov Games: Unreachable-State Counterexamples

This module constructs a concrete two-player game `unreachableStateGame` satisfying all Section 2
standing hypotheses and `AssumptionA` under standard Lean axioms, with an unreachable state
$2 \in S_1 \setminus D$. Using this game, we prove compiling counterexamples refuting the
unguarded all-state $(S_n \setminus D) \times \mathbb{Q}^N$ claims under `AssumptionA` alone of
Theorem 1(b), Theorem 1(c), Lemma 1, and Theorem 2(a) uniqueness at stage $1$, state $2$.

## Main declarations

- `unreachableStateGame`, `unreachableState2`, `unreachableStateGame_not_isReachableState`,
  `unreachableStateGame_assumptionA`, `unreachableStateGame_not_assumptionATraj`: concrete
  two-player game with unreachable state $2 \in S_{n+1} \setminus D$ satisfying `AssumptionA` but
  not `AssumptionATraj`.
- `stayMultipolicy`, `exitSeqMultipolicy`, `stayBellmanSolution`: explicit Markov multipolicies
  and Bellman solutions witnessing the counterexamples.
- `theorem1bc_unreachable_counterexample`, `lemma1_unreachable_counterexample`,
  `theorem2a_uniqueness_unreachable_counterexample`: refutations of unguarded Theorem 1(b)–(c),
  Lemma 1, and Theorem 2(a) uniqueness at stage $1$, state $2$.

## Source correspondence

- `\label{sec3}` (Assumption A), `\label{thm1}` (Theorem 1(b)–(c)), `\label{lem1}` (Lemma 1),
  `\label{thm2}` (Theorem 2(a) uniqueness): `unreachableStateGame`,
  `unreachableStateGame_assumptionA`, `theorem1bc_unreachable_counterexample`,
  `lemma1_unreachable_counterexample`, `theorem2a_uniqueness_unreachable_counterexample`.

## Formalization Notes

- **Unguarded all-state claims under Assumption A**: Assumption A constrains $\tau_D^n < \infty$
  only on positive-probability
  histories starting from $S_0$, leaving transitions from unreachable states
  $i \in S_n \setminus D$ ($n \ge 1$) unconstrained. On `unreachableStateGame`, `AssumptionA`
  holds, yet unguarded Theorem 1(b)–(c), Lemma 1, and Theorem 2(a) uniqueness fail at stage $1$,
  state $2$.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_10126

open scoped NonstationaryMarkovGame

/-! ### 1. Concrete game with an unreachable state -/

/-- Two-player nonstationary Markov game with $S_0 = \{0, 1\}$, $S_{n+1} = \{0, 1, 2\}$,
$D = \{0\}$, actions $A_n^0(2) = \{\mathrm{false}, \mathrm{true}\}$ and $\{\mathrm{false}\}$
elsewhere, immediate absorption into $D$ from $\{0, 1\}$, and from state $2$ a self-loop on
$\mathrm{false}$ or absorption into $0$ with reward $1$ for player $0$ on $\mathrm{true}$. -/
noncomputable def unreachableStateGame :
    NonstationaryMarkovGame 2 (Fin 3) (fun _ _ ↦ Bool) where
  S := fun n ↦ match n with | 0 => ({0, 1} : Set (Fin 3)) | _ + 1 => Set.univ
  D := {0}
  hD_ne := ⟨0, rfl⟩
  hD_sub := fun n ↦ by cases n <;> simp
  avail := fun _ k i ↦ if i.1 = 2 ∧ k = 0 then {false, true} else {false}
  avail_nonempty := fun _ k i ↦ ⟨false, by split_ifs <;> simp⟩
  trans := fun _ i a ↦
    if i.1 = 2 then
      if (a 0).1 = true then PMF.pure ⟨0, trivial⟩ else PMF.pure ⟨2, trivial⟩
    else PMF.pure ⟨0, trivial⟩
  reward := fun _ k i a ↦ if i.1 = 2 ∧ k = 0 ∧ (a 0).1 = true then 1 else 0
  reward_nonneg := fun _ k i a ↦ by by_cases h : i.1 = 2 ∧ k = 0 ∧ (a 0).1 = true <;> simp [h]

/-- The unreachable state $2 \in S_{n+1} \setminus D$ at stage $n + 1$. -/
def unreachableState2 (n : ℕ) : unreachableStateGame.OutsideD (n + 1) :=
  ⟨⟨2, trivial⟩, by simp [unreachableStateGame]⟩

/-- The underlying `Fin 3` value of `unreachableState2 n` is `2`. -/
@[simp]
lemma unreachableState2_val (n : ℕ) : (unreachableState2 n).1.1 = 2 := by simp [unreachableState2]

private lemma ne_two_of_S_zero (i : unreachableStateGame.S 0) : i.1 ≠ 2 := by
  rcases (by simpa [unreachableStateGame] using i.2 : i.1 = 0 ∨ i.1 = 1) with h | h <;> simp [h]

private lemma trans_of_ne_two {n : ℕ} {i : unreachableStateGame.S n} (hi : i.1 ≠ 2)
    (a : unreachableStateGame.JointAction n i) :
    unreachableStateGame.trans n i a = PMF.pure ⟨0, trivial⟩ := by
  simp [unreachableStateGame, hi]

private def actFalse (n : ℕ) (k : Fin 2) (i : unreachableStateGame.S n) :
    unreachableStateGame.avail n k i :=
  ⟨false, by simp only [unreachableStateGame]; split_ifs <;> simp⟩

private def actTrue (n : ℕ) (i : unreachableStateGame.S n) (hi : i.1 = 2) :
    unreachableStateGame.avail n 0 i :=
  ⟨true, by simp [unreachableStateGame, hi]⟩

private lemma eq_actFalse_of_not_branch {n : ℕ} {k : Fin 2} {i : unreachableStateGame.S n}
    (h : ¬ (i.1 = 2 ∧ k = 0)) (a : unreachableStateGame.avail n k i) : a = actFalse n k i := by
  refine Subtype.ext ?_; have ha := a.2; simpa [unreachableStateGame, actFalse, h] using ha

private lemma pmf_eq_pure_actFalse {n : ℕ} {k : Fin 2} {i : unreachableStateGame.S n}
    (h : ¬ (i.1 = 2 ∧ k = 0)) (P : PMF (unreachableStateGame.avail n k i)) :
    P = PMF.pure (actFalse n k i) := by
  ext a; rw [eq_actFalse_of_not_branch h a, PMF.pure_apply_self, ← P.tsum_coe,
    tsum_eq_single (actFalse n k i) fun x hx ↦ absurd (eq_actFalse_of_not_branch h x) hx]

private def jointActionEquivBool (n : ℕ) (i : unreachableStateGame.S n) (hi : i.1 = 2) :
    Bool ≃ unreachableStateGame.JointAction n i where
  toFun b l :=
    if hl : l = 0 then ⟨b, by subst hl; simp [unreachableStateGame, hi]⟩ else actFalse n l i
  invFun a := (a 0).1
  left_inv b := by simp
  right_inv a := by
    funext l; fin_cases l
    · exact Subtype.ext (by simp)
    · exact (eq_actFalse_of_not_branch (fun ⟨_, h⟩ ↦ absurd h (by decide)) (a 1)).symm

private lemma jointActionEquivBool_apply_zero (n : ℕ) (i : unreachableStateGame.S n)
    (hi : i.1 = 2) (b : Bool) : ((jointActionEquivBool n i hi b) 0).1 = b := by
  simp [jointActionEquivBool]

/-! ### 2. Unreachability of state `2` and verification of `AssumptionA` -/

private lemma ne_two_of_isReachableState :
    ∀ (n : ℕ) (i : unreachableStateGame.S n),
      unreachableStateGame.IsReachableState n i → i.1 ≠ 2
  | 0, i, _ => ne_two_of_S_zero i
  | n + 1, j, hreach => by
    obtain ⟨i, hi, a, hpos⟩ := (unreachableStateGame.isReachableState_succ n j).1 hreach
    rw [trans_of_ne_two (ne_two_of_isReachableState n i hi), PMF.pure_apply] at hpos
    by_cases hj : j = ⟨0, trivial⟩ <;> simp [hj] at hpos ⊢

/-- At every stage $n + 1 \ge 1$, state $2 \in S_{n+1} \setminus D$ is unreachable from $S_0$. -/
theorem unreachableStateGame_not_isReachableState (n : ℕ) :
    ¬ unreachableStateGame.IsReachableState (n + 1) (unreachableState2 n).1 :=
  fun h ↦ ne_two_of_isReachableState (n + 1) (unreachableState2 n).1 h (unreachableState2_val n)

private lemma trajMeasure_historyRV_succ_eq_zero_of_ne_zero
    (γ : PMF (unreachableStateGame.S 0 × (Fin 2 → ℚ))) (π : unreachableStateGame.Multipolicy) :
    ∀ (m : ℕ) (h : unreachableStateGame.History (m + 1)), h.curState.1 ≠ 0 →
      unreachableStateGame.trajMeasure γ π
        {ω | unreachableStateGame.historyRV (m + 1) ω = h} = 0
  | 0, h, hne => by
    rw [unreachableStateGame.trajMeasure_historyRV_succ, trans_of_ne_two (ne_two_of_S_zero _),
      PMF.pure_apply_of_ne _ _ fun hc ↦ hne (congrArg Subtype.val hc)]
    split_ifs <;> simp
  | m + 1, h, hne => by
    rw [unreachableStateGame.trajMeasure_historyRV_succ,
      unreachableStateGame.trajMeasure_historyRV_and_action_eq]
    by_cases h0 : h.init.curState.1 = 0
    · rw [trans_of_ne_two (by rw [h0]; decide),
        PMF.pure_apply_of_ne _ _ fun hc ↦ hne (congrArg Subtype.val hc)]
      split_ifs <;> simp
    · rw [trajMeasure_historyRV_succ_eq_zero_of_ne_zero γ π m h.init h0]; simp

/-- `unreachableStateGame` satisfies `AssumptionA`. -/
theorem unreachableStateGame_assumptionA : unreachableStateGame.AssumptionA := by
  intro γ π n h hnotD hpos
  cases n with
  | zero =>
    let μ := unreachableStateGame.trajMeasure γ π
    have hstep : ∀ a : unreachableStateGame.JointAction 0 h.curState,
        μ ({ω | unreachableStateGame.tauD 0 ω < ⊤} ∩
            {ω | Preorder.frestrictLe 0 ω = unreachableStateGame.historyActionToPrefix h a}) =
          μ {ω | Preorder.frestrictLe 0 ω = unreachableStateGame.historyActionToPrefix h a} := by
      intro a
      let P := {ω : unreachableStateGame.Path |
        Preorder.frestrictLe 0 ω = unreachableStateGame.historyActionToPrefix h a}
      by_cases hP : μ P = 0
      · exact (measure_mono_null Set.inter_subset_right hP).trans hP.symm
      · have hP_pos : 0 < μ.real P := ENNReal.toReal_pos hP (measure_ne_top μ P)
        have hP_eq : {ω | unreachableStateGame.historyRV 0 ω = h ∧
            unreachableStateGame.actionValRV 0 ω = fun l ↦ (a l).1} = P :=
          Set.ext fun ω ↦ unreachableStateGame.historyRV_eq_and_actionValRV_eq_iff h a ω
        have hc := unreachableStateGame.condProb_stateRV_succ_eq γ π 0 h a ⟨0, trivial⟩
          (by rwa [hP_eq])
        rw [NonstationaryMarkovGame.condProb_def, hP_eq, trans_of_ne_two (ne_two_of_S_zero _),
          PMF.pure_apply_self, ENNReal.toReal_one, div_eq_one_iff_eq hP_pos.ne'] at hc
        have hS_eq : μ ({ω | unreachableStateGame.stateRV 1 ω = ⟨0, trivial⟩} ∩ P) = μ P :=
          (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).1 hc
        refine le_antisymm (measure_mono Set.inter_subset_right) (hS_eq ▸ measure_mono ?_)
        rintro ω ⟨hs, hp⟩
        refine ⟨unreachableStateGame.tauD_lt_top_iff.2 ⟨1, Nat.zero_le 1, ?_⟩, hp⟩
        have hs' : (ω 1).state = ⟨0, trivial⟩ := hs; simp [unreachableStateGame, hs']
    have hinter : μ ({ω | unreachableStateGame.tauD 0 ω < ⊤} ∩
          {ω | unreachableStateGame.historyRV 0 ω = h}) =
        μ {ω | unreachableStateGame.historyRV 0 ω = h} := by
      rw [unreachableStateGame.historyRV_eq_iUnion_prefix h, Set.inter_iUnion,
        measure_iUnion (fun _ _ hab ↦ (unreachableStateGame.pairwise_disjoint_historyActionPrefix
            h hab).mono Set.inter_subset_right Set.inter_subset_right)
          (fun _ ↦ (unreachableStateGame.measurableSet_tauD_lt_top 0).inter
            ((Preorder.measurable_frestrictLe 0) (MeasurableSet.singleton _))),
        measure_iUnion (unreachableStateGame.pairwise_disjoint_historyActionPrefix h)
          fun _ ↦ (Preorder.measurable_frestrictLe 0) (MeasurableSet.singleton _)]
      exact tsum_congr hstep
    rw [unreachableStateGame.historyProb_def] at hpos
    rw [NonstationaryMarkovGame.condProb_def, Measure.real, Measure.real, hinter]
    exact div_self hpos.ne'
  | succ m =>
    have h0 := trajMeasure_historyRV_succ_eq_zero_of_ne_zero γ π m h
      (by simpa [unreachableStateGame] using hnotD)
    rw [unreachableStateGame.historyProb_def, Measure.real, h0, ENNReal.toReal_zero] at hpos
    exact absurd hpos (lt_irrefl 0)

/-! ### 3. Bellman operator formulas and explicit policies -/

private lemma targetTransProb_of_pure {n : ℕ} {i : unreachableStateGame.S n}
    {a : unreachableStateGame.JointAction n i} {s : unreachableStateGame.S (n + 1)}
    (htr : unreachableStateGame.trans n i a = PMF.pure s) :
    unreachableStateGame.targetTransProb n i a =
      {j : unreachableStateGame.S (n + 1) | j.1 ∈ unreachableStateGame.D}.indicator
        (fun _ ↦ 1) s := by
  rw [unreachableStateGame.targetTransProb_def, htr, tsum_eq_single s]
  · by_cases hs : s ∈ {j : unreachableStateGame.S (n + 1) | j.1 ∈ unreachableStateGame.D}
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, PMF.pure_apply_self,
        ENNReal.toReal_one]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
  · intro j hj
    by_cases hD : j ∈ {j : unreachableStateGame.S (n + 1) | j.1 ∈ unreachableStateGame.D}
    · rw [Set.indicator_of_mem hD, PMF.pure_apply_of_ne _ _ hj, ENNReal.toReal_zero]
    · rw [Set.indicator_of_notMem hD]

private lemma stageActionOp_of_pure_zero {n : ℕ} {k : Fin 2}
    (u : unreachableStateGame.OutsideD (n + 1) → (Fin 2 → ℚ) → ℝ)
    {i : unreachableStateGame.OutsideD n} {a : unreachableStateGame.JointAction n i.1}
    (htr : unreachableStateGame.trans n i.1 a = PMF.pure ⟨0, trivial⟩) (lam : Fin 2 → ℚ) :
    unreachableStateGame.stageActionOp n k u i a lam =
      if lam k ≤ unreachableStateGame.reward n k i.1 a then 1 else 0 := by
  rw [unreachableStateGame.stageActionOp_def, targetTransProb_of_pure htr,
    Set.indicator_of_mem (show (⟨0, trivial⟩ : unreachableStateGame.S (n + 1)) ∈
      {j : unreachableStateGame.S (n + 1) | j.1 ∈ unreachableStateGame.D} from
      Set.mem_singleton (0 : Fin 3))]
  have htsum : (∑' j : unreachableStateGame.OutsideD (n + 1),
      u j (lam - unreachableStateGame.rewardVec n i.1 a) *
        (unreachableStateGame.trans n i.1 a j.1).toReal) = 0 :=
    (tsum_congr fun j ↦ by
      have hj : j.1 ≠ ⟨0, trivial⟩ := fun h ↦ j.2 (by simp [unreachableStateGame, h])
      rw [htr, PMF.pure_apply_of_ne _ _ hj, ENNReal.toReal_zero, mul_zero]).trans tsum_zero
  rw [htsum, add_zero]

private lemma stageMixedOp_of_ne_two (n : ℕ) (k : Fin 2)
    (u : unreachableStateGame.OutsideD (n + 1) → (Fin 2 → ℚ) → ℝ)
    (i : unreachableStateGame.OutsideD n) (hi : i.1.1 ≠ 2)
    (ψ : (l : Fin 2) → PMF (unreachableStateGame.avail n l i.1)) (lam : Fin 2 → ℚ) :
    unreachableStateGame.stageMixedOp n k u i ψ lam = if lam k ≤ 0 then 1 else 0 := by
  rw [unreachableStateGame.stageMixedOp_eq_sum_prodPMF]
  have hact : ∀ a : unreachableStateGame.JointAction n i.1,
      unreachableStateGame.stageActionOp n k u i a lam = if lam k ≤ 0 then 1 else 0 := fun a ↦ by
    rw [stageActionOp_of_pure_zero u (trans_of_ne_two hi a)]; simp [unreachableStateGame, hi]
  simp_rw [hact, ← Finset.mul_sum, unreachableStateGame.sum_prodPMF_toReal_eq_one, mul_one]

private lemma stageActionOp_two_false (n : ℕ) (k : Fin 2)
    (u : unreachableStateGame.OutsideD (n + 1) → (Fin 2 → ℚ) → ℝ)
    (i : unreachableStateGame.OutsideD n) (hi : i.1.1 = 2)
    (a : unreachableStateGame.JointAction n i.1) (ha : (a 0).1 = false) (lam : Fin 2 → ℚ) :
    unreachableStateGame.stageActionOp n k u i a lam = u (unreachableState2 n) lam := by
  have htr : unreachableStateGame.trans n i.1 a = PMF.pure ⟨2, trivial⟩ := by
    simp [unreachableStateGame, hi, ha]
  have hrv : unreachableStateGame.rewardVec n i.1 a = 0 := by
    ext l; rw [unreachableStateGame.rewardVec_apply]; simp [unreachableStateGame, ha]
  rw [unreachableStateGame.stageActionOp_def, targetTransProb_of_pure htr,
    Set.indicator_of_notMem (show (⟨2, trivial⟩ : unreachableStateGame.S (n + 1)) ∉
      {j : unreachableStateGame.S (n + 1) | j.1 ∈ unreachableStateGame.D} from
      by change (2 : Fin 3) ∉ ({0} : Set (Fin 3)); simp),
    ite_self, zero_add, hrv, sub_zero, tsum_eq_single (unreachableState2 n)]
  · rw [htr, show (unreachableState2 n).1 = ⟨2, trivial⟩ by simp [unreachableState2],
      PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
  · intro j hj
    have hj' : j.1 ≠ ⟨2, trivial⟩ := fun h ↦ hj (Subtype.ext h)
    rw [htr, PMF.pure_apply_of_ne _ _ hj', ENNReal.toReal_zero, mul_zero]

private lemma stageMixedOp_two (n : ℕ) (k : Fin 2)
    (u : unreachableStateGame.OutsideD (n + 1) → (Fin 2 → ℚ) → ℝ)
    (i : unreachableStateGame.OutsideD n) (hi : i.1.1 = 2)
    (ψ : (l : Fin 2) → PMF (unreachableStateGame.avail n l i.1)) (lam : Fin 2 → ℚ) :
    unreachableStateGame.stageMixedOp n k u i ψ lam =
      unreachableStateGame.stageActionOp n k u i (jointActionEquivBool n i.1 hi true) lam *
          (ψ 0 (actTrue n i.1 hi)).toReal +
        u (unreachableState2 n) lam * (ψ 0 (actFalse n 0 i.1)).toReal := by
  rw [unreachableStateGame.stageMixedOp_def,
    ← Fintype.sum_equiv (jointActionEquivBool n i.1 hi) _ _ (fun _ ↦ rfl), Fintype.sum_bool]
  have h1 : ∀ a : unreachableStateGame.JointAction n i.1,
      (∏ l : Fin 2, (ψ l (a l)).toReal) = (ψ 0 (a 0)).toReal := fun a ↦ by
    have hnb : ¬ (i.1.1 = 2 ∧ (1 : Fin 2) = 0) := fun ⟨_, h⟩ ↦ absurd h (by decide)
    rw [Fin.prod_univ_two, pmf_eq_pure_actFalse hnb (ψ 1), eq_actFalse_of_not_branch hnb (a 1),
      PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
  simp_rw [h1]
  rw [stageActionOp_two_false n k u i hi _ (jointActionEquivBool_apply_zero n i.1 hi false) lam,
    show jointActionEquivBool n i.1 hi true 0 = actTrue n i.1 hi from
      Subtype.ext (jointActionEquivBool_apply_zero n i.1 hi true),
    show jointActionEquivBool n i.1 hi false 0 = actFalse n 0 i.1 from
      Subtype.ext (jointActionEquivBool_apply_zero n i.1 hi false)]

/-- Deterministic Markov multipolicy selecting `false` at every stage, state, and goal. -/
noncomputable def stayMultipolicy : unreachableStateGame.MarkovMultipolicy :=
  fun k n i _ ↦ PMF.pure (actFalse n k i)

/-- Explicit Bellman solution in $\mathscr{U}_n^k$ parameterized by its value $c \in [0, 1]$ on
state $2$ at positive goals $\lambda^k > 0$. -/
def stayBellmanSolution (k : Fin 2) (c : ℝ) (n : ℕ) (i : unreachableStateGame.OutsideD n)
    (lam : Fin 2 → ℚ) : ℝ :=
  if lam k ≤ 0 then 1 else if i.1.1 = 2 then c else 0

/-- Evaluation of `stayBellmanSolution`. -/
@[simp]
lemma stayBellmanSolution_apply (k : Fin 2) (c : ℝ) (n : ℕ)
    (i : unreachableStateGame.OutsideD n) (lam : Fin 2 → ℚ) :
    stayBellmanSolution k c n i lam = if lam k ≤ 0 then 1 else if i.1.1 = 2 then c else 0 := by
  simp [stayBellmanSolution]

/-- `stayBellmanSolution k c n` belongs to `criterionSet k n` whenever $c \in [0, 1]$. -/
lemma stayBellmanSolution_mem_criterionSet (k : Fin 2) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (n : ℕ) : stayBellmanSolution k c n ∈ unreachableStateGame.criterionSet k n :=
  ⟨fun _ _ ↦ by dsimp only [stayBellmanSolution]; split_ifs <;> constructor <;> linarith,
    fun _ _ hlam ↦ by simp [stayBellmanSolution, hlam.le]⟩

/-- `stayBellmanSolution k c` solves the exact Markov Bellman equation under `stayMultipolicy`. -/
lemma stayBellmanSolution_bellman_eq (k : Fin 2) (c : ℝ) (n : ℕ)
    (i : unreachableStateGame.OutsideD n) (lam : Fin 2 → ℚ) :
    stayBellmanSolution k c n i lam =
      unreachableStateGame.stageMixedOp n k (stayBellmanSolution k c (n + 1)) i
        (fun l ↦ stayMultipolicy l n i.1 lam) lam := by
  by_cases hi : i.1.1 = 2
  · rw [stageMixedOp_two n k _ i hi _ lam]
    have hne : actTrue n i.1 hi ≠ actFalse n 0 i.1 := fun h ↦ by
      have := congrArg Subtype.val h; simp [actTrue, actFalse] at this
    rw [stayMultipolicy, PMF.pure_apply_of_ne _ _ hne, PMF.pure_apply_self, ENNReal.toReal_zero,
      ENNReal.toReal_one, mul_zero, zero_add, mul_one]
    simp [stayBellmanSolution, hi]
  · rw [stageMixedOp_of_ne_two n k _ i hi _ lam]; simp [stayBellmanSolution, hi]

/-! ### 4. Markov value under `stayMultipolicy` and approximating sequence `exitSeqMultipolicy` -/

private lemma stepPMF_stayMultipolicy_eq_zero_of_true (m : ℕ)
    (x : (s : Finset.Iic m) → unreachableStateGame.StagePoint s.1)
    (q : unreachableStateGame.StagePoint (m + 1)) (hq : (q.action 0).1 ≠ false) :
    unreachableStateGame.stepPMF (unreachableStateGame.markovToMultipolicy stayMultipolicy)
      m x q = 0 := by
  rw [unreachableStateGame.stepPMF_apply]
  split_ifs
  · have h0 : stayMultipolicy 0 (m + 1) q.state q.goal (q.action 0) = 0 :=
      PMF.pure_apply_of_ne _ _ fun h ↦ hq (congrArg Subtype.val h)
    have hprod : (∏ k : Fin 2, unreachableStateGame.markovToMultipolicy stayMultipolicy k (m + 1)
        ((unreachableStateGame.prefixToHistory m x).snoc
          (x ⟨m, Finset.mem_Iic.2 le_rfl⟩).action q.state q.goal) (q.action k)) = 0 := by
      rw [Fin.prod_univ_two]; simp [h0]
    rw [hprod, mul_zero]
  · rfl

private lemma markovStartMeasure_stayMultipolicy_action_ne_false (t : ℕ) :
    unreachableStateGame.markovStartMeasure 1 (unreachableState2 0).1 ![1, 0] stayMultipolicy
      {ω | ((ω (1 + t)).action 0).1 ≠ false} = 0 := by
  let π := unreachableStateGame.markovToMultipolicy stayMultipolicy
  let κ := unreachableStateGame.stepKernel π
  have hmE : MeasurableSet {ω : unreachableStateGame.Path | ((ω (1 + t)).action 0).1 ≠ false} :=
    (measurable_pi_apply (1 + t)) (MeasurableSet.of_discrete :
      MeasurableSet {p : unreachableStateGame.StagePoint (1 + t) | (p.action 0).1 ≠ false})
  rw [unreachableStateGame.markovStartMeasure_apply_eq 1 (unreachableState2 0).1 ![1, 0]
    stayMultipolicy hmE]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  cases t with
  | zero =>
    by_cases ha : (a 0).1 = false
    · have h1 := unreachableStateGame.traj_frestrictLe_eq_one π 1
        (unreachableStateGame.defaultPrefix 1 (unreachableState2 0).1 ![1, 0] a)
      have hdisj : {ω : unreachableStateGame.Path | ((ω 1).action 0).1 ≠ false} ⊆
          {ω | Preorder.frestrictLe 1 ω =
            unreachableStateGame.defaultPrefix 1 (unreachableState2 0).1 ![1, 0] a}ᶜ := by
        intro ω hω hpre
        have hlast := congrFun hpre ⟨1, Finset.mem_Iic.2 le_rfl⟩
        rw [Preorder.frestrictLe_apply, unreachableStateGame.defaultPrefix_apply_last] at hlast
        exact hω (by rw [hlast]; exact ha)
      rw [measure_mono_null hdisj ((prob_compl_eq_zero_iff
        ((Preorder.measurable_frestrictLe 1) (MeasurableSet.singleton _))).2 h1), mul_zero]
    · have h0 : stayMultipolicy 0 1 (unreachableState2 0).1 ![1, 0] (a 0) = 0 :=
        PMF.pure_apply_of_ne _ _ fun h ↦ ha (congrArg Subtype.val h)
      rw [Fin.prod_univ_two, h0, zero_mul, zero_mul]
  | succ s =>
    let m : ℕ := 1 + s
    let z := unreachableStateGame.defaultPrefix 1 (unreachableState2 0).1 ![1, 0] a
    let A : Set ((j : Finset.Iic (m + 1)) → unreachableStateGame.StagePoint j.1) :=
      {y | ((y ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩).action 0).1 ≠ false}
    have htraj0 : Kernel.traj κ 1 z {ω | ((ω (m + 1)).action 0).1 ≠ false} = 0 := by
      change Kernel.traj κ 1 z (Preorder.frestrictLe (m + 1) ⁻¹' A) = 0
      rw [← Measure.map_apply (Preorder.measurable_frestrictLe (m + 1)) .of_discrete,
        ← Kernel.map_apply _ (Preorder.measurable_frestrictLe (m + 1)),
        Kernel.traj_map_frestrictLe,
        ← Kernel.partialTraj_comp_partialTraj (κ := κ) (show 1 ≤ m by omega) (Nat.le_succ m),
        Kernel.comp_apply, Measure.bind_apply .of_discrete
          (Kernel.partialTraj κ m (m + 1)).aemeasurable]
      refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ .of_discrete)).2
        (Filter.Eventually.of_forall fun y ↦ ?_)
      change Kernel.partialTraj κ m (m + 1) y A = 0
      rw [unreachableStateGame.partialTraj_succ_self_eq_map π m y,
        Measure.map_apply Measurable.of_discrete .of_discrete,
        unreachableStateGame.stepKernel_apply, PMF.toMeasure_apply _ .of_discrete]
      refine (tsum_congr fun q ↦ ?_).trans tsum_zero
      by_cases hq : (q.action 0).1 ≠ false
      · by_cases hmem : q ∈ (fun q ↦ IicProdIoc m (m + 1)
            (y, MeasurableEquiv.piSingleton m q)) ⁻¹' A
        · rw [Set.indicator_of_mem hmem]
          exact stepPMF_stayMultipolicy_eq_zero_of_true m y q hq
        · rw [Set.indicator_of_notMem hmem]
      · have hnot : q ∉ (fun q ↦ IicProdIoc m (m + 1)
            (y, MeasurableEquiv.piSingleton m q)) ⁻¹' A := by
          intro hmem
          have hf : IicProdIoc m (m + 1) (y, MeasurableEquiv.piSingleton m q)
              ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ = q := by
            apply eq_of_heq; dsimp only [IicProdIoc_def, MeasurableEquiv.piSingleton]
            rw [dite_eq_right (Nat.not_succ_le_self m)]; exact cast_heq rfl q
          have hmem' : ((IicProdIoc m (m + 1) (y, MeasurableEquiv.piSingleton m q)
              ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩).action 0).1 ≠ false := hmem
          rw [hf] at hmem'; exact hq hmem'
        rw [Set.indicator_of_notMem hnot]
    rw [show 1 + (s + 1) = m + 1 by omega, htraj0, mul_zero]

/-- Under `stayMultipolicy`, player `0` never earns a positive reward from stage `1`, state `2`,
so $F_1^0(2, (1, 0), \bm{\phi}_{\mathrm{stay}}) = 0$. -/
theorem markovValue_stayMultipolicy_eq_zero :
    unreachableStateGame.markovValue 0 1 (unreachableState2 0).1 ![1, 0] stayMultipolicy = 0 := by
  have hsub : unreachableStateGame.goalReachedEvent 0 1 ![1, 0] ⊆
      ⋃ t : ℕ, {ω : unreachableStateGame.Path | ((ω (1 + t)).action 0).1 ≠ false} := by
    intro ω hmem; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnot
    have hcum : unreachableStateGame.cumRewardENNReal 0 1 ω = 0 := by
      rw [unreachableStateGame.cumRewardENNReal_def]
      refine (tsum_congr fun s ↦ ?_).trans tsum_zero
      split_ifs with hs
      · have h1s : 1 ≤ s := Nat.cast_le.1 hs.1
        have hact : ((ω s).action 0).1 = false := by
          have := hnot (s - 1); rwa [show 1 + (s - 1) = s by omega] at this
        simp [unreachableStateGame, hact]
      · rfl
    rw [unreachableStateGame.mem_goalReachedEvent_iff, hcum] at hmem; simp at hmem
  have h0 : unreachableStateGame.markovStartMeasure 1 (unreachableState2 0).1 ![1, 0]
      stayMultipolicy (unreachableStateGame.goalReachedEvent 0 1 ![1, 0]) = 0 :=
    measure_mono_null hsub
      (measure_iUnion_null markovStartMeasure_stayMultipolicy_action_ne_false)
  rw [unreachableStateGame.markovValue_def, Measure.real, h0, ENNReal.toReal_zero]

private noncomputable def twoPointPMF (t : ℕ) {n : ℕ} {k : Fin 2} {i : unreachableStateGame.S n}
    (hi : i.1 = 2 ∧ k = 0) : PMF (unreachableStateGame.avail n k i) :=
  ⟨fun a ↦ if a.1 then ENNReal.ofReal (1 / ((t : ℝ) + 2))
      else ENNReal.ofReal (1 - 1 / ((t : ℝ) + 2)), by
    let f : unreachableStateGame.avail n k i → ℝ≥0∞ := fun a ↦
      if a.1 then ENNReal.ofReal (1 / ((t : ℝ) + 2))
      else ENNReal.ofReal (1 - 1 / ((t : ℝ) + 2))
    let e : Bool ≃ unreachableStateGame.avail n k i :=
      { toFun := fun b ↦ ⟨b, by simp [unreachableStateGame, hi]⟩
        invFun := fun a ↦ a.1, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hp0 : 0 ≤ (1 : ℝ) / ((t : ℝ) + 2) := by positivity
    have hp1 : (1 : ℝ) / ((t : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hsum : (∑ a : unreachableStateGame.avail n k i, f a) = 1 := by
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_bool,
        show f (e true) = ENNReal.ofReal (1 / ((t : ℝ) + 2)) by simp [f, e],
        show f (e false) = ENNReal.ofReal (1 - 1 / ((t : ℝ) + 2)) by simp [f, e],
        ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1), add_sub_cancel, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype f⟩

private lemma twoPointPMF_apply (t : ℕ) {n : ℕ} {k : Fin 2} {i : unreachableStateGame.S n}
    (hi : i.1 = 2 ∧ k = 0) (a : unreachableStateGame.avail n k i) :
    twoPointPMF t hi a = if a.1 then ENNReal.ofReal (1 / ((t : ℝ) + 2))
      else ENNReal.ofReal (1 - 1 / ((t : ℝ) + 2)) := rfl

/-- Sequence of Markov multipolicies placing probability $1 / (t + 2)$ on $\mathrm{true}$ at
$(i = 2, k = 0)$ and converging pointwise to `stayMultipolicy`. -/
noncomputable def exitSeqMultipolicy (t : ℕ) : unreachableStateGame.MarkovMultipolicy :=
  fun k n i _ ↦
    if h : i.1 = 2 ∧ k = 0 then twoPointPMF t h else PMF.pure (actFalse n k i)

/-- The sequence `exitSeqMultipolicy` converges to `stayMultipolicy` in `MarkovMultipolicy`. -/
theorem tendsto_exitSeqMultipolicy :
    Tendsto exitSeqMultipolicy atTop (𝓝 stayMultipolicy) := by
  rw [unreachableStateGame.tendsto_markovMultipolicy_iff]
  intro k n i lam a
  by_cases h : i.1 = 2 ∧ k = 0
  · have hzero : Tendsto (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    cases ha : a.1
    · have hlhs : (fun t : ℕ ↦ (exitSeqMultipolicy t k n i lam a).toReal) =
          fun t : ℕ ↦ 1 - 1 / ((t : ℝ) + 2) := funext fun t ↦ by
        have hp1 : (1 : ℝ) / ((t : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        simp only [exitSeqMultipolicy, dite_eq_left h, twoPointPMF_apply, ha, Bool.false_eq_true,
          ↓reduceIte, ENNReal.toReal_ofReal (sub_nonneg.2 hp1)]
      have hrhs : (stayMultipolicy k n i lam a).toReal = 1 := by
        rw [show a = actFalse n k i from Subtype.ext ha, stayMultipolicy, PMF.pure_apply_self,
          ENNReal.toReal_one]
      rw [hlhs, hrhs]; simpa using tendsto_const_nhds.sub hzero
    · have hlhs : (fun t : ℕ ↦ (exitSeqMultipolicy t k n i lam a).toReal) =
          fun t : ℕ ↦ 1 / ((t : ℝ) + 2) := funext fun t ↦ by
        simp only [exitSeqMultipolicy, dite_eq_left h, twoPointPMF_apply, ha, ↓reduceIte,
          ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / ((t : ℝ) + 2) by positivity)]
      have hrhs : (stayMultipolicy k n i lam a).toReal = 0 := by
        have hne : a ≠ actFalse n k i := fun hc ↦ by
          have := congrArg Subtype.val hc; simp [actFalse, ha] at this
        rw [stayMultipolicy, PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero]
      rw [hlhs, hrhs]; exact hzero
  · have hconst : (fun t : ℕ ↦ (exitSeqMultipolicy t k n i lam a).toReal) =
        fun _ ↦ (stayMultipolicy k n i lam a).toReal := funext fun t ↦ by
      simp [exitSeqMultipolicy, stayMultipolicy, h]
    rw [hconst]; exact tendsto_const_nhds

/-- For every $t \in \mathbb{N}$, under `exitSeqMultipolicy t`, player `0` eventually exits state
`2` with reward $1$ almost surely, so $F_1^0(2, (1, 0), \bm{\phi}^{(t)}) = 1$. -/
theorem markovValue_exitSeqMultipolicy_eq_one (t : ℕ) :
    unreachableStateGame.markovValue 0 1 (unreachableState2 0).1 ![1, 0]
      (exitSeqMultipolicy t) = 1 := by
  let p : ℝ := 1 / ((t : ℝ) + 2)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := (div_lt_one (by positivity)).2 (by linarith)
  let F : ℕ → ℝ := fun m ↦
    unreachableStateGame.markovValue 0 (m + 1) (unreachableState2 m).1 ![1, 0]
      (exitSeqMultipolicy t)
  have hstep : ∀ m : ℕ, 1 - F m = (1 - p) * (1 - F (m + 1)) := fun m ↦ by
    have hbell := unreachableStateGame.markovValue_bellman_eq 0 (m + 1) (unreachableState2 m)
      ![1, 0] (exitSeqMultipolicy t)
    have hi : (unreachableState2 m).1.1 = 2 := unreachableState2_val m
    have hbranch : (unreachableState2 m).1.1 = 2 ∧ (0 : Fin 2) = 0 := ⟨hi, rfl⟩
    rw [stageMixedOp_two (m + 1) 0 _ (unreachableState2 m) hi _ ![1, 0]] at hbell
    have hact_zero :
        ((jointActionEquivBool (m + 1) (unreachableState2 m).1 hi true) 0).1 = true :=
      jointActionEquivBool_apply_zero (m + 1) (unreachableState2 m).1 hi true
    have hact1 : unreachableStateGame.stageActionOp (m + 1) 0
        (fun j g ↦ unreachableStateGame.markovValue 0 (m + 2) j.1 g (exitSeqMultipolicy t))
        (unreachableState2 m) (jointActionEquivBool (m + 1) (unreachableState2 m).1 hi true)
        ![1, 0] = 1 := by
      have htr : unreachableStateGame.trans (m + 1) (unreachableState2 m).1
          (jointActionEquivBool (m + 1) (unreachableState2 m).1 hi true) =
            PMF.pure ⟨0, trivial⟩ := by
        have hgen : ∀ (a : unreachableStateGame.JointAction (m + 1) (unreachableState2 m).1),
            (a 0).1 = true → unreachableStateGame.trans (m + 1) (unreachableState2 m).1 a =
              PMF.pure ⟨0, trivial⟩ := fun a ha ↦ by simp [unreachableStateGame, ha]
        exact hgen _ hact_zero
      have hrew : unreachableStateGame.reward (m + 1) 0 (unreachableState2 m).1
          (jointActionEquivBool (m + 1) (unreachableState2 m).1 hi true) = 1 := by
        have hgen : ∀ (a : unreachableStateGame.JointAction (m + 1) (unreachableState2 m).1),
            (a 0).1 = true →
              unreachableStateGame.reward (m + 1) 0 (unreachableState2 m).1 a = 1 :=
          fun a ha ↦ by simp [unreachableStateGame, ha]
        exact hgen _ hact_zero
      rw [stageActionOp_of_pure_zero _ htr, hrew]; simp
    have htrue : (exitSeqMultipolicy t 0 (m + 1) (unreachableState2 m).1 ![1, 0]
        (actTrue (m + 1) (unreachableState2 m).1 hi)).toReal = p := by
      dsimp only [exitSeqMultipolicy]; rw [dite_eq_left hbranch, twoPointPMF_apply]
      simp only [actTrue, ↓reduceIte]; exact ENNReal.toReal_ofReal hp0.le
    have hfalse : (exitSeqMultipolicy t 0 (m + 1) (unreachableState2 m).1 ![1, 0]
        (actFalse (m + 1) 0 (unreachableState2 m).1)).toReal = 1 - p := by
      dsimp only [exitSeqMultipolicy]; rw [dite_eq_left hbranch, twoPointPMF_apply]
      simp only [actFalse, Bool.false_eq_true, ↓reduceIte]
      exact ENNReal.toReal_ofReal (sub_nonneg.2 hp1.le)
    have hEq : F m = p + F (m + 1) * (1 - p) := by
      simpa [F, hact1, htrue, hfalse] using hbell
    linarith
  have hiter : ∀ r : ℕ, 1 - F 0 = (1 - p) ^ r * (1 - F r) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [ih, hstep r, pow_succ]; ring
  have hle : ∀ r : ℕ, 1 - F 0 ≤ (1 - p) ^ r := fun r ↦ by
    rw [hiter r]
    have hnn : 0 ≤ F r := unreachableStateGame.markovValue_nonneg 0 (r + 1)
      (unreachableState2 r).1 ![1, 0] (exitSeqMultipolicy t)
    exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 hp1.le) r) (by linarith)
  have h1le : 1 - F 0 ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hp1.le) (by linarith)) hle
  exact le_antisymm
    (unreachableStateGame.markovValue_le_one 0 1 (unreachableState2 0).1 ![1, 0]
      (exitSeqMultipolicy t))
    (by linarith)

/-! ### 5. Counterexamples to the unguarded all-state claims under Assumption A -/

/-- **Counterexample to unguarded Theorem 1(b) and Theorem 1(c)**: `unreachableStateGame`
satisfies `AssumptionA`, state $2 \in S_1 \setminus D$ is unreachable, and
`stayBellmanSolution 0 1` lies in $\mathscr{U}_n^0$ and solves the exact Markov Bellman equation
under `stayMultipolicy` for all $n, i, \bm{\lambda}$, yet at stage $1$, state $2$, goal $(1, 0)$
it equals $1$ whereas $F_1^0(2, (1, 0), \bm{\phi}_{\mathrm{stay}}) = 0$. -/
theorem theorem1bc_unreachable_counterexample :
    unreachableStateGame.AssumptionA ∧
      ¬ unreachableStateGame.IsReachableState 1 (unreachableState2 0).1 ∧
      (∀ n, stayBellmanSolution 0 1 n ∈ unreachableStateGame.criterionSet 0 n) ∧
      (∀ n (i : unreachableStateGame.OutsideD n) lam,
        stayBellmanSolution 0 1 n i lam =
          unreachableStateGame.stageMixedOp n 0 (stayBellmanSolution 0 1 (n + 1)) i
            (fun l ↦ stayMultipolicy l n i.1 lam) lam) ∧
      stayBellmanSolution 0 1 1 (unreachableState2 0) ![1, 0] = 1 ∧
      unreachableStateGame.markovValue 0 1 (unreachableState2 0).1 ![1, 0] stayMultipolicy = 0 ∧
      ¬ (stayBellmanSolution 0 1 1 (unreachableState2 0) ![1, 0] ≤
          unreachableStateGame.markovValue 0 1 (unreachableState2 0).1 ![1, 0] stayMultipolicy) ∧
      stayBellmanSolution 0 1 1 (unreachableState2 0) ![1, 0] ≠
        unreachableStateGame.markovValue 0 1 (unreachableState2 0).1 ![1, 0] stayMultipolicy := by
  have hu : stayBellmanSolution 0 1 1 (unreachableState2 0) ![1, 0] = 1 := by simp
  have hF := markovValue_stayMultipolicy_eq_zero
  exact ⟨unreachableStateGame_assumptionA, unreachableStateGame_not_isReachableState 0,
    fun n ↦ stayBellmanSolution_mem_criterionSet 0 zero_le_one le_rfl n,
    fun n i lam ↦ stayBellmanSolution_bellman_eq 0 1 n i lam, hu, hF,
    by rw [hu, hF]; norm_num, by rw [hu, hF]; norm_num⟩

/-- `unreachableStateGame` does not satisfy `AssumptionATraj`, separating `AssumptionA` from
`AssumptionATraj`. -/
theorem unreachableStateGame_not_assumptionATraj : ¬ unreachableStateGame.AssumptionATraj := by
  intro hAT
  have h := theorem1bc_unreachable_counterexample
  exact h.2.2.2.2.2.2.1 (unreachableStateGame.comparison_markov_le hAT 0 stayMultipolicy
    (stayBellmanSolution 0 1) h.2.2.1 (fun n i lam ↦ (h.2.2.2.1 n i lam).le) 1
    (unreachableState2 0) ![1, 0])

/-- **Counterexample to unguarded Lemma 1**: under `AssumptionA`, on the unreachable state
$2 \in S_1 \setminus D$, `exitSeqMultipolicy` converges to `stayMultipolicy` in
`MarkovMultipolicy` with constant continuation value $1$ along the sequence and limit value $0$,
refuting both continuity and uniform continuity of `markovValue`. -/
theorem lemma1_unreachable_counterexample :
    unreachableStateGame.AssumptionA ∧
      ¬ unreachableStateGame.IsReachableState 1 (unreachableState2 0).1 ∧
      Tendsto exitSeqMultipolicy atTop (𝓝 stayMultipolicy) ∧
      (∀ t, unreachableStateGame.markovValue 0 1 (unreachableState2 0).1 ![1, 0]
        (exitSeqMultipolicy t) = 1) ∧
      unreachableStateGame.markovValue 0 1 (unreachableState2 0).1 ![1, 0] stayMultipolicy = 0 ∧
      ¬ Continuous (fun φ ↦
        unreachableStateGame.markovValue 0 1 (unreachableState2 0).1 ![1, 0] φ) ∧
      ¬ UniformContinuous (fun φ ↦
        unreachableStateGame.markovValue 0 1 (unreachableState2 0).1 ![1, 0] φ) := by
  have hnotCont : ¬ Continuous (fun φ ↦
      unreachableStateGame.markovValue 0 1 (unreachableState2 0).1 ![1, 0] φ) := by
    intro hcont
    have ht := (hcont.tendsto stayMultipolicy).comp tendsto_exitSeqMultipolicy
    dsimp only [Function.comp_def] at ht
    simp_rw [markovValue_exitSeqMultipolicy_eq_one, markovValue_stayMultipolicy_eq_zero] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  exact ⟨unreachableStateGame_assumptionA, unreachableStateGame_not_isReachableState 0,
    tendsto_exitSeqMultipolicy, markovValue_exitSeqMultipolicy_eq_one,
    markovValue_stayMultipolicy_eq_zero, hnotCont, fun huc ↦ hnotCont huc.continuous⟩

private lemma stayBellmanSolution_optimality_eq_player1 (c : ℝ) (n : ℕ)
    (i : unreachableStateGame.OutsideD n) (lam : Fin 2 → ℚ) :
    stayBellmanSolution 1 c n i lam =
      ⨆ ψ : PMF (unreachableStateGame.avail n 1 i.1),
        unreachableStateGame.stageMixedOp n 1 (stayBellmanSolution 1 c (n + 1)) i
          (Function.update (fun l ↦ stayMultipolicy l n i.1 lam) 1 ψ) lam := by
  have hupd : ∀ ψ : PMF (unreachableStateGame.avail n 1 i.1),
      Function.update (fun l ↦ stayMultipolicy l n i.1 lam) 1 ψ =
        fun l ↦ stayMultipolicy l n i.1 lam := fun ψ ↦ by
    funext l; fin_cases l
    · simp
    · simp [stayMultipolicy, pmf_eq_pure_actFalse (fun ⟨_, h⟩ ↦ absurd h (by decide)) ψ]
  have _ : Nonempty (PMF (unreachableStateGame.avail n 1 i.1)) := ⟨PMF.pure (actFalse n 1 i.1)⟩
  simp_rw [hupd]; rw [ciSup_const]; exact stayBellmanSolution_bellman_eq 1 c n i lam

/-- **Counterexample to unguarded Theorem 2(a) uniqueness**: under `AssumptionA`, for player $1$
(whose available action set is a singleton everywhere), both `stayBellmanSolution 1 1` and
`stayBellmanSolution 1 0` lie in $\mathscr{U}_n^1$ and solve the Bellman optimality equation for
all $n, i, \bm{\lambda}$ under `stayMultipolicy`, yet disagree at stage $1$, state $2$, goal
$(0, 1)$ ($1 \ne 0$). -/
theorem theorem2a_uniqueness_unreachable_counterexample :
    unreachableStateGame.AssumptionA ∧
      ¬ unreachableStateGame.IsReachableState 1 (unreachableState2 0).1 ∧
      (∀ n, stayBellmanSolution 1 1 n ∈ unreachableStateGame.criterionSet 1 n) ∧
      (∀ n, stayBellmanSolution 1 0 n ∈ unreachableStateGame.criterionSet 1 n) ∧
      (∀ n (i : unreachableStateGame.OutsideD n) lam,
        stayBellmanSolution 1 1 n i lam =
          ⨆ ψ : PMF (unreachableStateGame.avail n 1 i.1),
            unreachableStateGame.stageMixedOp n 1 (stayBellmanSolution 1 1 (n + 1)) i
              (Function.update (fun l ↦ stayMultipolicy l n i.1 lam) 1 ψ) lam) ∧
      (∀ n (i : unreachableStateGame.OutsideD n) lam,
        stayBellmanSolution 1 0 n i lam =
          ⨆ ψ : PMF (unreachableStateGame.avail n 1 i.1),
            unreachableStateGame.stageMixedOp n 1 (stayBellmanSolution 1 0 (n + 1)) i
              (Function.update (fun l ↦ stayMultipolicy l n i.1 lam) 1 ψ) lam) ∧
      stayBellmanSolution 1 1 1 (unreachableState2 0) ![0, 1] = 1 ∧
      stayBellmanSolution 1 0 1 (unreachableState2 0) ![0, 1] = 0 ∧
      stayBellmanSolution 1 1 1 (unreachableState2 0) ![0, 1] ≠
        stayBellmanSolution 1 0 1 (unreachableState2 0) ![0, 1] := by
  have hu : stayBellmanSolution 1 1 1 (unreachableState2 0) ![0, 1] = 1 := by simp
  have hv : stayBellmanSolution 1 0 1 (unreachableState2 0) ![0, 1] = 0 := by simp
  exact ⟨unreachableStateGame_assumptionA, unreachableStateGame_not_isReachableState 0,
    fun n ↦ stayBellmanSolution_mem_criterionSet 1 zero_le_one le_rfl n,
    fun n ↦ stayBellmanSolution_mem_criterionSet 1 le_rfl zero_le_one n,
    fun n i lam ↦ stayBellmanSolution_optimality_eq_player1 1 n i lam,
    fun n i lam ↦ stayBellmanSolution_optimality_eq_player1 0 n i lam,
    hu, hv, by rw [hu, hv]; norm_num⟩

end Papers.arxiv_2505_10126
