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

public import Papers.arxiv_2505_10126.Reachability

/-!
# Nonstationary Nonzero-Sum Markov Games: Comparison Theorem

This module formalizes the Section 3 Comparison Theorem (Theorem 1(a)-(c)) for history-dependent
and randomized Markov multipolicies (building on `Papers.arxiv_2505_10126.Reachability`, which
it publicly re-exports) from
*Nonstationary nonzero-sum Markov games under a probability criterion* (arXiv:2505.10126) under
standard Lean axioms.

## Main declarations

- `NonstationaryMarkovGame.comparison_history_le`,
  `NonstationaryMarkovGame.comparison_history_ge`: Comparison Theorem part (a) for
  history-dependent multipolicies under Assumption A.
- `NonstationaryMarkovGame.comparison_markov_le_of_isReachableState`,
  `NonstationaryMarkovGame.comparison_markov_ge_of_isReachableState`,
  `NonstationaryMarkovGame.comparison_markov_le`,
  `NonstationaryMarkovGame.comparison_markov_ge`: Comparison Theorem part (b) for randomized
  Markov multipolicies.
- `NonstationaryMarkovGame.markovValue_bellman_eq`,
  `NonstationaryMarkovGame.eq_markovValue_of_bellman_of_isReachableState`,
  `NonstationaryMarkovGame.eq_markovValue_of_bellman`: Comparison Theorem part (c) establishing
  the unconditional Bellman equation and uniqueness of its solution in $\mathscr{U}_n^k$.

## Source correspondence

- `\label{sec3}`, `\label{thm1}` (parts (a), (b), (c)): `comparison_history_le`,
  `comparison_history_ge`, `comparison_markov_le_of_isReachableState`,
  `comparison_markov_ge_of_isReachableState`, `comparison_markov_le`, `comparison_markov_ge`,
  `markovValue_bellman_eq`, `eq_markovValue_of_bellman_of_isReachableState`,
  `eq_markovValue_of_bellman`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_10126

namespace NonstationaryMarkovGame

section ComparisonTheorem

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

private abbrev GoodHist (n : ℕ) : Type _ :=
  {h : G.History n // (∀ m : Fin n, (h.past m).state.1 ∉ G.D) ∧ h.curState.1 ∉ G.D}

private def noHitThrough (n : ℕ) : Set G.Path :=
  {ω : G.Path | ∀ m ≤ n, (ω m).state.1 ∉ G.D}

private lemma measurableSet_noHitThrough (n : ℕ) : MeasurableSet (G.noHitThrough n) := by
  have hEq : G.noHitThrough n = {ω : G.Path | (n : ℕ∞) < G.tauD 0 ω} := by
    ext ω; simp only [noHitThrough, Set.mem_ofPred_eq, G.coe_lt_tauD_iff, Finset.mem_Icc,
      Nat.zero_le, true_and]
  rw [hEq]
  exact (G.measurable_tauD 0) (MeasurableSet.of_discrete : MeasurableSet {a : ℕ∞ | (n : ℕ∞) < a})

private lemma noHitThrough_eq_iUnion (n : ℕ) :
    G.noHitThrough n = ⋃ h : G.GoodHist n, {ω : G.Path | G.historyRV n ω = h.1} := by
  ext ω; simp only [noHitThrough, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hω
    refine ⟨⟨G.historyRV n ω, fun m ↦ ?_, ?_⟩, rfl⟩
    · have hp : ((G.historyRV n ω).past m).state = (ω m.1).state := by
        rw [G.historyRV_apply]; rfl
      rw [hp]; exact hω m.1 m.2.le
    · rw [historyRV_curState]; exact hω n le_rfl
  · rintro ⟨⟨h, hp, hc⟩, hEq⟩ m hm
    have hEq' : G.historyRV n ω = h := hEq
    rcases lt_or_eq_of_le hm with hlt | hmeq
    · have hst : (ω m).state = (h.past ⟨m, hlt⟩).state := by
        rw [← hEq', G.historyRV_apply]; rfl
      rw [hst]; exact hp ⟨m, hlt⟩
    · subst hmeq; rw [← historyRV_curState (G := G) m ω, hEq']; exact hc

private lemma pairwise_disjoint_goodHist (n : ℕ) :
    Pairwise fun h₁ h₂ : G.GoodHist n ↦
      Disjoint {ω : G.Path | G.historyRV n ω = h₁.1} {ω : G.Path | G.historyRV n ω = h₂.1} := by
  intro h₁ h₂ hne; rw [Set.disjoint_iff]; rintro ω ⟨h1, h2⟩
  exact hne (Subtype.ext (h1.symm.trans h2))

private lemma diracTrajMeasure_goodHist_sum [Countable State] (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) (n : ℕ) :
    Summable (fun h : G.GoodHist n ↦
      (G.diracTrajMeasure i lam π).real {ω | G.historyRV n ω = h.1}) ∧
      ∑' h : G.GoodHist n, (G.diracTrajMeasure i lam π).real {ω | G.historyRV n ω = h.1} =
        (G.diracTrajMeasure i lam π).real (G.noHitThrough n) := by
  let μ := G.diracTrajMeasure i lam π
  have hU : μ (G.noHitThrough n) = ∑' h : G.GoodHist n, μ {ω | G.historyRV n ω = h.1} := by
    rw [G.noHitThrough_eq_iUnion n, measure_iUnion (G.pairwise_disjoint_goodHist n)
      fun _ ↦ (G.measurable_historyRV n) (MeasurableSet.singleton _)]
  have hsum_enn : (∑' h : G.GoodHist n, μ {ω | G.historyRV n ω = h.1}) ≠ ⊤ := by
    rw [← hU]; exact measure_ne_top μ _
  refine ⟨ENNReal.summable_toReal hsum_enn, ?_⟩
  change (∑' h : G.GoodHist n, (μ {ω | G.historyRV n ω = h.1}).toReal) =
    (μ (G.noHitThrough n)).toReal
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _), hU]

private lemma diracTrajMeasure_curGoal_of_ne_zero [Countable State] (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) : ∀ (n : ℕ) (h : G.History n),
    G.diracTrajMeasure i lam π {ω | G.historyRV n ω = h} ≠ 0 →
    h.curGoal = lam - ∑ m : Fin n, G.rewardVec m.1 (h.past m).state (h.past m).action
  | 0, h, hpos => by
    rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_zero, PMF.pure_apply] at hpos
    by_cases heq : (h.curState, h.curGoal) = (i, lam)
    · rw [(Prod.mk.inj heq).2]; simp
    · simp [heq] at hpos
  | n + 1, h, hpos => by
    have hpos' : G.diracTrajMeasure i lam π {ω | G.historyRV (n + 1) ω = h} ≠ 0 := hpos
    rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_succ,
      G.trajMeasure_historyRV_and_action_eq, ← G.diracTrajMeasure_def] at hpos'
    have hgoal_eq : h.curGoal = h.init.curGoal - G.rewardVec n h.init.curState h.lastAction := by
      by_contra hne; exact hpos' (by simp [ite_eq_right_iff.2 fun h1 ↦ absurd h1 hne])
    have hinit_ne : G.diracTrajMeasure i lam π {ω | G.historyRV n ω = h.init} ≠ 0 := by
      intro hz; apply hpos'; simp only [hz, zero_mul]
    rw [hgoal_eq, diracTrajMeasure_curGoal_of_ne_zero i lam π n h.init hinit_ne, sub_sub]
    congr 1; rw [Fin.sum_univ_castSucc]; rfl

private lemma diracTrajMeasure_target_inter_prefix [Countable State] (i : G.S 0)
    (lam : Fin N → ℚ) (π : G.Multipolicy) (n : ℕ) (h : G.History n)
    (a : G.JointAction n h.curState) :
    (G.diracTrajMeasure i lam π).real ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩
        {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix h a}) =
      G.targetTransProb n h.curState a *
        (G.diracTrajMeasure i lam π).real
          {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix h a} := by
  classical
  let μ := G.diracTrajMeasure i lam π
  let P := {ω : G.Path | Preorder.frestrictLe n ω = G.historyActionToPrefix h a}
  by_cases hP : μ.real P = 0
  · have hP0 : μ P = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 hP).resolve_right (measure_ne_top μ P)
    change (μ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩ P)).toReal =
      G.targetTransProb n h.curState a * μ.real P
    rw [measure_mono_null Set.inter_subset_right hP0, ENNReal.toReal_zero, hP, mul_zero]
  · have hP_pos : 0 < μ.real P := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hP)
    have hP_pos' : 0 < μ.real {ω | G.historyRV n ω = h ∧ G.actionValRV n ω = fun l ↦ (a l).1} := by
      convert hP_pos using 2; ext ω; exact G.historyRV_eq_and_actionValRV_eq_iff h a ω
    have hsplit : {ω : G.Path | (ω (n + 1)).state.1 ∈ G.D} ∩ P =
        ⋃ j : {j : G.S (n + 1) // j.1 ∈ G.D}, {ω | G.stateRV (n + 1) ω = j.1} ∩ P := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, G.stateRV_apply]
      exact ⟨fun ⟨hD, hω⟩ ↦ ⟨⟨(ω (n + 1)).state, hD⟩, rfl, hω⟩,
        fun ⟨j, hj, hω⟩ ↦ ⟨hj ▸ j.2, hω⟩⟩
    have hdisj : Pairwise fun j₁ j₂ : {j : G.S (n + 1) // j.1 ∈ G.D} ↦
        Disjoint ({ω : G.Path | G.stateRV (n + 1) ω = j₁.1} ∩ P)
          ({ω : G.Path | G.stateRV (n + 1) ω = j₂.1} ∩ P) := fun j₁ j₂ hne ↦ by
      dsimp only; rw [Set.disjoint_iff]; rintro ω ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hmP : MeasurableSet P := (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton _)
    have hmS : ∀ j : {j : G.S (n + 1) // j.1 ∈ G.D},
        MeasurableSet ({ω : G.Path | G.stateRV (n + 1) ω = j.1} ∩ P) := fun j ↦
      ((measurable_pi_apply (n + 1)) (MeasurableSet.of_discrete :
        MeasurableSet {p : G.StagePoint (n + 1) | p.state = j.1})).inter hmP
    have hcond_eq : ∀ j : G.S (n + 1),
        μ.real ({ω | G.stateRV (n + 1) ω = j} ∩ P) = (G.trans n h.curState a j).toReal * μ.real P :=
      fun j ↦ by
        have hc := G.condProb_stateRV_succ_eq (PMF.pure (i, lam)) π n h a j hP_pos'
        rw [condProb_def,
          show {ω | G.historyRV n ω = h ∧ G.actionValRV n ω = fun l ↦ (a l).1} = P from
            Set.ext fun ω ↦ G.historyRV_eq_and_actionValRV_eq_iff h a ω,
          ← G.diracTrajMeasure_def] at hc
        exact (div_eq_iff hP).1 hc
    have hU : μ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩ P) =
        ∑' j : {j : G.S (n + 1) // j.1 ∈ G.D}, μ ({ω | G.stateRV (n + 1) ω = j.1} ∩ P) := by
      rw [hsplit, measure_iUnion hdisj hmS]
    change (μ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩ P)).toReal = _
    rw [hU, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top μ _]
    simp_rw [show ∀ j : {j : G.S (n + 1) // j.1 ∈ G.D},
        (μ ({ω | G.stateRV (n + 1) ω = j.1} ∩ P)).toReal =
          (G.trans n h.curState a j.1).toReal * μ.real P
      from fun j ↦ hcond_eq j.1, tsum_mul_right, G.targetTransProb_def]
    congr 1; exact tsum_subtype {j : G.S (n + 1) | j.1 ∈ G.D}
      fun j ↦ (G.trans n h.curState a j).toReal

private lemma sigma_goodHist_ext {n : ℕ} {h₁ h₂ : G.GoodHist n} (hh : h₁.1 = h₂.1)
    {a₁ : G.JointAction n h₁.1.curState} {a₂ : G.JointAction n h₂.1.curState} (ha : HEq a₁ a₂)
    {j₁ j₂ : G.OutsideD (n + 1)} (hj : j₁ = j₂) :
    (⟨h₁, a₁, j₁⟩ : (h : G.GoodHist n) × G.JointAction n h.1.curState × G.OutsideD (n + 1)) =
      ⟨h₂, a₂, j₂⟩ := by
  rcases h₁ with ⟨h₁, _, _⟩; rcases h₂ with ⟨h₂, _, _⟩
  dsimp only at hh; subst hh; cases eq_of_heq ha; subst hj; rfl

private def goodHistSuccEquivSigma (n : ℕ) :
    {h' : G.GoodHist (n + 1) //
        h'.1.curGoal = h'.1.init.curGoal - G.rewardVec n h'.1.init.curState h'.1.lastAction} ≃
      (h : G.GoodHist n) × G.JointAction n h.1.curState × G.OutsideD (n + 1) where
  toFun := fun ⟨⟨h', hp', hc'⟩, _⟩ ↦
    ⟨⟨h'.init, fun m ↦ by simpa using hp' m.castSucc, by simpa using hp' (Fin.last n)⟩,
      h'.lastAction, ⟨h'.curState, hc'⟩⟩
  invFun := fun ⟨⟨h, hp, hc⟩, a, ⟨j, hj⟩⟩ ↦
    ⟨⟨h.snoc a j (h.curGoal - G.rewardVec n h.curState a), fun m ↦ by
        refine Fin.lastCases ?_ (fun r ↦ ?_) m
        · change (Fin.snoc (α := fun q : Fin (n + 1) ↦ G.StagePoint q.1)
              h.past ⟨h.curState, h.curGoal, a⟩ (Fin.last n)).state.1 ∉ G.D
          rw [Fin.snoc_last]; exact hc
        · change (Fin.snoc (α := fun q : Fin (n + 1) ↦ G.StagePoint q.1)
              h.past ⟨h.curState, h.curGoal, a⟩ r.castSucc).state.1 ∉ G.D
          rw [Fin.snoc_castSucc]; exact hp r, hj⟩,
      by
        have hcongr : ∀ {h₁ h₂ : G.History n}, h₁ = h₂ →
            ∀ {a₁ : G.JointAction n h₁.curState} {a₂ : G.JointAction n h₂.curState}, HEq a₁ a₂ →
              h₁.curGoal - G.rewardVec n h₁.curState a₁ =
                h₂.curGoal - G.rewardVec n h₂.curState a₂ := by
          rintro h₁ _ rfl a₁ a₂ hha; cases eq_of_heq hha; rfl
        rw [History.snoc_curGoal, hcongr (History.init_snoc h a j _)
          (G.history_lastAction_snoc h a j _)]⟩
  left_inv := by
    rintro ⟨⟨h', _, _⟩, hg⟩; apply Subtype.ext; apply Subtype.ext
    change h'.init.snoc h'.lastAction h'.curState
      (h'.init.curGoal - G.rewardVec n h'.init.curState h'.lastAction) = h'
    rw [← hg]; exact History.snoc_init_lastAction h'
  right_inv := by
    rintro ⟨⟨h, _, _⟩, a, ⟨j, _⟩⟩
    exact G.sigma_goodHist_ext (History.init_snoc h a j _) (G.history_lastAction_snoc h a j _) rfl

private lemma comparison_step_L_eq [Countable State] (k : Fin N) (i : G.OutsideD 0)
    (lam : Fin N → ℚ) (π : G.Multipolicy) (n : ℕ) :
    let μ := G.diracTrajMeasure i.1 lam π
    let L (m : ℕ) := μ.real (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < ((m + 1 : ℕ) : ℕ∞)})
    Summable (fun h : G.GoodHist n ↦
      (∑ a : G.JointAction n h.1.curState,
        (if h.1.curGoal k ≤ G.reward n k h.1.curState a then
          G.targetTransProb n h.1.curState a else 0) *
          ∏ l : Fin N, (π l n h.1 (a l)).toReal) *
        μ.real {ω | G.historyRV n ω = h.1}) ∧
      L (n + 1) - L n =
        ∑' h : G.GoodHist n,
          (∑ a : G.JointAction n h.1.curState,
            (if h.1.curGoal k ≤ G.reward n k h.1.curState a then
              G.targetTransProb n h.1.curState a else 0) *
              ∏ l : Fin N, (π l n h.1 (a l)).toReal) *
            μ.real {ω | G.historyRV n ω = h.1} := by
  classical
  intro μ L
  have hdisj_L : Disjoint (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < ((n + 1 : ℕ) : ℕ∞)})
      (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω = ((n + 1 : ℕ) : ℕ∞)}) := by
    rw [Set.disjoint_iff]; rintro ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    change G.tauD 0 ω < _ at h1; change G.tauD 0 ω = _ at h2; rw [h2] at h1; exact lt_irrefl _ h1
  have hunion_L : G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < ((n + 1 + 1 : ℕ) : ℕ∞)} =
      (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < ((n + 1 : ℕ) : ℕ∞)}) ∪
      (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω = ((n + 1 : ℕ) : ℕ∞)}) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hg, hlt⟩
      have hle : G.tauD 0 ω ≤ ((n + 1 : ℕ) : ℕ∞) := by
        rcases eq_or_ne (G.tauD 0 ω) ⊤ with htop | hne
        · rw [htop] at hlt; exact absurd hlt (not_lt_of_ge le_top)
        · lift G.tauD 0 ω to ℕ using hne with c; norm_cast at hlt ⊢; omega
      exact (lt_or_eq_of_le hle).imp (fun h ↦ ⟨hg, h⟩) (fun h ↦ ⟨hg, h⟩)
    · rintro (⟨hg, hlt⟩ | ⟨hg, heq⟩)
      · exact ⟨hg, lt_trans hlt (Nat.cast_lt.2 (Nat.lt_succ_self (n + 1)))⟩
      · exact ⟨hg, heq ▸ (Nat.cast_lt.2 (Nat.lt_succ_self (n + 1)))⟩
  have hmG := G.measurableSet_goalReachedEvent k 0 lam
  have hmL2 : MeasurableSet {ω : G.Path | G.tauD 0 ω = ((n + 1 : ℕ) : ℕ∞)} :=
    (G.measurable_tauD 0) (MeasurableSet.singleton _)
  have hL_diff : L (n + 1) - L n =
      μ.real (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω = ((n + 1 : ℕ) : ℕ∞)}) := by
    dsimp only [L]; rw [hunion_L, measureReal_union hdisj_L (hmG.inter hmL2), add_sub_cancel_left]
  have htau_eq_set : {ω : G.Path | G.tauD 0 ω = ((n + 1 : ℕ) : ℕ∞)} =
      ⋃ h : G.GoodHist n, ⋃ a : G.JointAction n h.1.curState,
        {ω | (ω (n + 1)).state.1 ∈ G.D} ∩
          {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix h.1 a} := by
    have hno : {ω : G.Path | G.tauD 0 ω = ((n + 1 : ℕ) : ℕ∞)} =
        {ω | (ω (n + 1)).state.1 ∈ G.D} ∩ G.noHitThrough n := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, G.tauD_eq_coe_iff, noHitThrough]
      exact ⟨fun ⟨_, hD, ht⟩ ↦ ⟨hD, fun m hm ↦ ht m (Nat.zero_le m) (Nat.lt_succ_of_le hm)⟩,
        fun ⟨hD, ht⟩ ↦ ⟨Nat.zero_le _, hD, fun m _ hm ↦ ht m (Nat.lt_succ_iff.1 hm)⟩⟩
    rw [hno, G.noHitThrough_eq_iUnion n]; simp_rw [G.historyRV_eq_iUnion_prefix, Set.inter_iUnion]
  have hterm_hit : ∀ (h : G.GoodHist n) (a : G.JointAction n h.1.curState),
      μ.real (G.goalReachedEvent k 0 lam ∩ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩
          {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix h.1 a})) =
        (if h.1.curGoal k ≤ G.reward n k h.1.curState a then
          G.targetTransProb n h.1.curState a else 0) *
          (μ.real {ω | G.historyRV n ω = h.1} * ∏ l : Fin N, (π l n h.1 (a l)).toReal) := by
    intro h a; let P := {ω : G.Path | Preorder.frestrictLe n ω = G.historyActionToPrefix h.1 a}
    have hP_eq : μ.real P =
        μ.real {ω | G.historyRV n ω = h.1} * ∏ l : Fin N, (π l n h.1 (a l)).toReal := by
      simp only [P, Measure.real, μ, G.diracTrajMeasure_def,
        G.trajMeasure_historyRV_and_action_eq, ENNReal.toReal_mul, ENNReal.toReal_prod]
    rw [← hP_eq]
    by_cases hP0 : μ P = 0
    · rw [Measure.real, measure_mono_null (Set.inter_subset_right.trans Set.inter_subset_right) hP0,
        ENNReal.toReal_zero, show μ.real P = 0 by simp [Measure.real, hP0], mul_zero]
    · have hhist_ne : μ {ω | G.historyRV n ω = h.1} ≠ 0 := fun hz ↦ hP0 <| by
        change G.diracTrajMeasure i.1 lam π P = 0
        rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_and_action_eq, ← G.diracTrajMeasure_def]
        change μ {ω | G.historyRV n ω = h.1} * _ = 0; rw [hz, zero_mul]
      have hcur := G.diracTrajMeasure_curGoal_of_ne_zero i.1 lam π n h.1 hhist_ne
      have hgoal_iff : ∀ ω ∈ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩ P),
          ω ∈ G.goalReachedEvent k 0 lam ↔ h.1.curGoal k ≤ G.reward n k h.1.curState a := by
        rintro ω ⟨hD, hωP⟩
        have hhh : G.historyRV n ω = h.1 :=
          ((G.historyRV_eq_and_actionValRV_eq_iff h.1 a ω).2 hωP).1
        have hnoHit : ∀ m ≤ n, (ω m).state.1 ∉ G.D := by
          have : ω ∈ G.noHitThrough n := by
            rw [G.noHitThrough_eq_iUnion n, Set.mem_iUnion]; exact ⟨h, hhh⟩
          exact this
        have htau_n1 : G.tauD 0 ω = ((n + 1 : ℕ) : ℕ∞) :=
          (G.tauD_eq_coe_iff (n := 0) (m := n + 1)).2
            ⟨Nat.zero_le _, hD, fun m _ hm ↦ hnoHit m (Nat.lt_succ_iff.1 hm)⟩
        rw [G.mem_goalReachedEvent_iff, G.cumRewardENNReal_of_tauD_eq_coe (k := k) htau_n1,
          ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun t _ ↦
            Rat.cast_nonneg.2 (G.reward_nonneg t k (ω t).state (ω t).action))]
        have hlast : ω n = ⟨h.1.curState, h.1.curGoal, a⟩ := by
          have := congrArg (fun x : (m : Finset.Iic n) → G.StagePoint m.1 ↦
            x ⟨n, Finset.mem_Iic.2 le_rfl⟩) hωP
          rwa [G.historyActionToPrefix_apply_last] at this
        have hpast : ∀ m : Fin n, ω m.1 = h.1.past m := fun m ↦ by
          have hp : (G.historyRV n ω).past m = h.1.past m := by rw [hhh]
          simpa [G.historyRV_apply] using hp
        have hsum_eq : (∑ t ∈ Finset.Ico 0 (n + 1), G.reward t k (ω t).state (ω t).action) =
            (∑ m : Fin n, G.rewardVec m.1 (h.1.past m).state (h.1.past m).action k) +
              G.reward n k h.1.curState a := by
          rw [Nat.Ico_zero_eq_range, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun m _ ↦ by rw [hpast m, G.rewardVec_apply]) (by rw [hlast])
        rw [← Rat.cast_sum, hsum_eq, hcur, Pi.sub_apply, Finset.sum_apply]
        norm_cast; constructor <;> intro hle <;> linarith
      by_cases hk : h.1.curGoal k ≤ G.reward n k h.1.curState a
      · rw [ite_eq_left hk, Set.inter_eq_right.2 fun ω hω ↦ (hgoal_iff ω hω).2 hk]
        exact G.diracTrajMeasure_target_inter_prefix i.1 lam π n h.1 a
      · have hset_eq : G.goalReachedEvent k 0 lam ∩ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩ P) = ∅ := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩; exact hk ((hgoal_iff ω h2).1 h1)
        rw [ite_eq_right_iff.2 fun h1 ↦ absurd h1 hk, hset_eq, measureReal_empty, zero_mul]
  have hdisj_ha : Pairwise fun p q : (h : G.GoodHist n) × G.JointAction n h.1.curState ↦
      Disjoint (G.goalReachedEvent k 0 lam ∩ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩
          {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix p.1.1 p.2}))
        (G.goalReachedEvent k 0 lam ∩ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩
          {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix q.1.1 q.2})) := by
    rintro ⟨h₁, a₁⟩ ⟨h₂, a₂⟩ hne; rw [Set.disjoint_iff]; rintro ω ⟨⟨_, _, hω₁⟩, ⟨_, _, hω₂⟩⟩
    have hheq : h₁ = h₂ := Subtype.ext
      (((G.historyRV_eq_and_actionValRV_eq_iff h₁.1 a₁ ω).2 hω₁).1.symm.trans
        ((G.historyRV_eq_and_actionValRV_eq_iff h₂.1 a₂ ω).2 hω₂).1)
    subst hheq
    exact (Set.disjoint_iff.1 ((G.pairwise_disjoint_historyActionPrefix h₁.1)
      fun ha ↦ hne (by subst ha; rfl))) ⟨hω₁, hω₂⟩
  have hm_ha : ∀ p : (h : G.GoodHist n) × G.JointAction n h.1.curState,
      MeasurableSet (G.goalReachedEvent k 0 lam ∩ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩
        {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix p.1.1 p.2})) := fun _ ↦
    hmG.inter (((measurable_pi_apply (n + 1)) (MeasurableSet.of_discrete :
      MeasurableSet {q : G.StagePoint (n + 1) | q.state.1 ∈ G.D})).inter
        ((Preorder.measurable_frestrictLe n) (MeasurableSet.singleton _)))
  have hset_sigma : G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω = ((n + 1 : ℕ) : ℕ∞)} =
      ⋃ p : (h : G.GoodHist n) × G.JointAction n h.1.curState,
        G.goalReachedEvent k 0 lam ∩ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩
          {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix p.1.1 p.2}) := by
    rw [htau_eq_set, Set.inter_iUnion, Set.iUnion_sigma]
    exact Set.iUnion_congr fun h ↦ by rw [Set.inter_iUnion]
  have hU_L : μ (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω = ((n + 1 : ℕ) : ℕ∞)}) =
      ∑' p : (h : G.GoodHist n) × G.JointAction n h.1.curState,
        μ (G.goalReachedEvent k 0 lam ∩ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩
          {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix p.1.1 p.2})) := by
    rw [hset_sigma, measure_iUnion hdisj_ha hm_ha]
  have hsum_L_sigma : Summable fun p : (h : G.GoodHist n) × G.JointAction n h.1.curState ↦
      μ.real (G.goalReachedEvent k 0 lam ∩ ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩
        {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix p.1.1 p.2})) :=
    ENNReal.summable_toReal (by rw [← hU_L]; exact measure_ne_top μ _)
  have hcongr_h : ∀ h : G.GoodHist n,
      (∑' a : G.JointAction n h.1.curState, μ.real (G.goalReachedEvent k 0 lam ∩
        ({ω | (ω (n + 1)).state.1 ∈ G.D} ∩
          {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix h.1 a}))) =
        (∑ a : G.JointAction n h.1.curState, (if h.1.curGoal k ≤ G.reward n k h.1.curState a
          then G.targetTransProb n h.1.curState a else 0) * ∏ l : Fin N, (π l n h.1 (a l)).toReal) *
          μ.real {ω | G.historyRV n ω = h.1} := fun h ↦ by
    rw [tsum_fintype, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hterm_hit h a]; ring
  refine ⟨(hsum_L_sigma.sigma' fun b ↦ hsum_L_sigma.sigma_factor b).congr hcongr_h, ?_⟩
  rw [hL_diff]; change (μ _).toReal = _
  rw [hU_L, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top μ _]
  exact (hsum_L_sigma.tsum_sigma' fun b ↦ hsum_L_sigma.sigma_factor b).trans (tsum_congr hcongr_h)

private lemma goodHistSuccEquivSigma_symm_val (n : ℕ) (h : G.GoodHist n)
    (a : G.JointAction n h.1.curState) (j : G.OutsideD (n + 1)) :
    ((G.goodHistSuccEquivSigma n).symm ⟨h, a, j⟩).1.1 =
      h.1.snoc a j.1 (h.1.curGoal - G.rewardVec n h.1.curState a) := rfl

private lemma comparison_step_R_eq [Countable State] (k : Fin N) (i : G.OutsideD 0)
    (lam : Fin N → ℚ) (π : G.Multipolicy)
    (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ) (hu : ∀ n, u n ∈ G.criterionSet k n)
    (n : ℕ) :
    let μ := G.diracTrajMeasure i.1 lam π
    let R (m : ℕ) := ∑' h : G.GoodHist m,
      u m ⟨h.1.curState, h.2.2⟩ h.1.curGoal * μ.real {ω | G.historyRV m ω = h.1}
    Summable (fun h : G.GoodHist n ↦
      (∑ a : G.JointAction n h.1.curState,
        (∑' j : G.OutsideD (n + 1),
          u (n + 1) j (h.1.curGoal - G.rewardVec n h.1.curState a) *
            (G.trans n h.1.curState a j.1).toReal) *
          ∏ l : Fin N, (π l n h.1 (a l)).toReal) *
        μ.real {ω | G.historyRV n ω = h.1}) ∧
      R (n + 1) =
        ∑' h : G.GoodHist n,
          (∑ a : G.JointAction n h.1.curState,
            (∑' j : G.OutsideD (n + 1),
              u (n + 1) j (h.1.curGoal - G.rewardVec n h.1.curState a) *
                (G.trans n h.1.curState a j.1).toReal) *
              ∏ l : Fin N, (π l n h.1 (a l)).toReal) *
            μ.real {ω | G.historyRV n ω = h.1} := by
  classical
  intro μ R
  let g : G.GoodHist (n + 1) → ℝ := fun h' ↦
    u (n + 1) ⟨h'.1.curState, h'.2.2⟩ h'.1.curGoal * μ.real {ω | G.historyRV (n + 1) ω = h'.1}
  have hsum_R_full : Summable g :=
    (G.diracTrajMeasure_goodHist_sum i.1 lam π (n + 1)).1.of_nonneg_of_le
      (fun h' ↦ mul_nonneg ((hu (n + 1)).1 _ _).1 ENNReal.toReal_nonneg)
      (fun h' ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg ((hu (n + 1)).1 _ _).2)
  let s_goal := {h' : G.GoodHist (n + 1) |
    h'.1.curGoal = h'.1.init.curGoal - G.rewardVec n h'.1.init.curState h'.1.lastAction}
  have hR_sub : R (n + 1) = ∑' h' : s_goal, g h'.1 := by
    change (∑' h' : G.GoodHist (n + 1), g h') = ∑' h' : s_goal, g h'.1
    symm; refine tsum_subtype_eq_of_support_subset (f := g) ?_
    intro h' hh'; simp only [g, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hh'
    by_contra hne; apply hh'.2
    have hzero : μ {ω | G.historyRV (n + 1) ω = h'.1} = 0 := by
      dsimp only [μ]; rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_succ]
      have hite : (if h'.1.curGoal = h'.1.init.curGoal -
          G.rewardVec n h'.1.init.curState h'.1.lastAction
          then (G.trans n h'.1.init.curState h'.1.lastAction) h'.1.curState else 0) = 0 :=
        ite_eq_right_iff.2 fun h1 ↦ absurd h1 hne
      rw [hite, mul_zero]
    change (μ {ω | G.historyRV (n + 1) ω = h'.1}).toReal = 0; rw [hzero, ENNReal.toReal_zero]
  let fR : (h : G.GoodHist n) × G.JointAction n h.1.curState × G.OutsideD (n + 1) → ℝ :=
    fun p ↦ u (n + 1) p.2.2 (p.1.1.curGoal - G.rewardVec n p.1.1.curState p.2.1) *
      (G.trans n p.1.1.curState p.2.1 p.2.2.1).toReal *
      (μ.real {ω | G.historyRV n ω = p.1.1} * ∏ l : Fin N, (π l n p.1.1 (p.2.1 l)).toReal)
  have hcongr_fR : ∀ p, g ((G.goodHistSuccEquivSigma n).symm p).1 = fR p := by
    rintro ⟨h, a, j⟩
    have hsnoc := G.goodHistSuccEquivSigma_symm_val n h a j; dsimp only [g, fR]
    have hst_val : ((G.goodHistSuccEquivSigma n).symm ⟨h, a, j⟩).1.1.curState = j.1 := by
      rw [hsnoc, History.snoc_curState]
    have hst : (⟨((G.goodHistSuccEquivSigma n).symm ⟨h, a, j⟩).1.1.curState,
        ((G.goodHistSuccEquivSigma n).symm ⟨h, a, j⟩).1.2.2⟩ : G.OutsideD (n + 1)) = j :=
      Subtype.ext hst_val
    have hgl : ((G.goodHistSuccEquivSigma n).symm ⟨h, a, j⟩).1.1.curGoal =
        h.1.curGoal - G.rewardVec n h.1.curState a := by rw [hsnoc, History.snoc_curGoal]
    have hu_eq : u (n + 1) ⟨((G.goodHistSuccEquivSigma n).symm ⟨h, a, j⟩).1.1.curState,
          ((G.goodHistSuccEquivSigma n).symm ⟨h, a, j⟩).1.2.2⟩
          ((G.goodHistSuccEquivSigma n).symm ⟨h, a, j⟩).1.1.curGoal =
        u (n + 1) j (h.1.curGoal - G.rewardVec n h.1.curState a) := by rw [hst, hgl]
    rw [hu_eq, hsnoc]
    change u (n + 1) j (h.1.curGoal - G.rewardVec n h.1.curState a) *
        (G.diracTrajMeasure i.1 lam π {ω | G.historyRV (n + 1) ω =
          h.1.snoc a j.1 (h.1.curGoal - G.rewardVec n h.1.curState a)}).toReal = _
    rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_snoc, ite_eq_left rfl, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_prod, ← G.diracTrajMeasure_def]
    change u (n + 1) j (h.1.curGoal - G.rewardVec n h.1.curState a) *
        (μ.real {ω | G.historyRV n ω = h.1} * (∏ l : Fin N, (π l n h.1 (a l)).toReal) *
          (G.trans n h.1.curState a j.1).toReal) = _
    ring
  have hsum_R_sigma : Summable fR :=
    (((G.goodHistSuccEquivSigma n).symm.summable_iff (f := fun x : s_goal ↦ g x.1)).2
      (hsum_R_full.subtype fun h' ↦ h' ∈ s_goal)).congr hcongr_fR
  have hR_factor : ∀ h : G.GoodHist n,
      (∑' q : G.JointAction n h.1.curState × G.OutsideD (n + 1), fR ⟨h, q⟩) =
        (∑ a : G.JointAction n h.1.curState,
          (∑' j : G.OutsideD (n + 1),
            u (n + 1) j (h.1.curGoal - G.rewardVec n h.1.curState a) *
              (G.trans n h.1.curState a j.1).toReal) *
            ∏ l : Fin N, (π l n h.1 (a l)).toReal) *
          μ.real {ω | G.historyRV n ω = h.1} := fun h ↦ by
    rw [(hsum_R_sigma.sigma_factor h).tsum_prod' fun a ↦
        (hsum_R_sigma.sigma_factor h).comp_injective fun _ _ hc ↦ (Prod.mk.inj hc).2,
      tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← tsum_mul_right, ← tsum_mul_right]; exact tsum_congr fun j ↦ by dsimp only [fR]; ring
  refine ⟨(hsum_R_sigma.sigma' fun h ↦ hsum_R_sigma.sigma_factor h).congr hR_factor, ?_⟩
  have hR_eq : (∑' h' : s_goal, g h'.1) = ∑' p, g ((G.goodHistSuccEquivSigma n).symm p).1 :=
    ((G.goodHistSuccEquivSigma n).symm.tsum_eq fun x : s_goal ↦ g x.1).symm
  rw [hR_sub, hR_eq, tsum_congr hcongr_fR,
    hsum_R_sigma.tsum_sigma' fun h ↦ hsum_R_sigma.sigma_factor h]
  exact tsum_congr hR_factor

private lemma comparison_step_eq [Countable State] (k : Fin N) (i : G.OutsideD 0)
    (lam : Fin N → ℚ) (π : G.Multipolicy)
    (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ) (hu : ∀ n, u n ∈ G.criterionSet k n) (n : ℕ) :
    let μ := G.diracTrajMeasure i.1 lam π
    let L (m : ℕ) := μ.real (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < ((m + 1 : ℕ) : ℕ∞)})
    let R (m : ℕ) := ∑' h : G.GoodHist m,
      u m ⟨h.1.curState, h.2.2⟩ h.1.curGoal * μ.real {ω | G.historyRV m ω = h.1}
    (L (n + 1) - L n) + R (n + 1) =
      ∑' h : G.GoodHist n,
        G.stageMixedOp n k (u (n + 1)) ⟨h.1.curState, h.2.2⟩ (fun l ↦ π l n h.1) h.1.curGoal *
          μ.real {ω | G.historyRV n ω = h.1} := by
  intro μ L R
  obtain ⟨hsumL, hL⟩ := G.comparison_step_L_eq k i lam π n
  obtain ⟨hsumR, hR⟩ := G.comparison_step_R_eq k i lam π u hu n
  dsimp only [L, R] at hL hR ⊢
  rw [hL, hR, ← hsumL.tsum_add hsumR]
  refine tsum_congr fun h ↦ ?_; dsimp only [μ]; conv_rhs => rw [G.stageMixedOp_def]
  rw [← add_mul, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [G.stageActionOp_def, add_mul]

private lemma comparison_base_eq [Countable State] (k : Fin N) (i : G.OutsideD 0)
    (lam : Fin N → ℚ) (π : G.Multipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ) :
    let μ := G.diracTrajMeasure i.1 lam π
    μ.real (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < (1 : ℕ∞)}) = 0 ∧
      ∑' h : G.GoodHist 0,
        u 0 ⟨h.1.curState, h.2.2⟩ h.1.curGoal * μ.real {ω | G.historyRV 0 ω = h.1} =
          u 0 i lam := by
  classical
  intro μ
  have hstate1 : μ {ω | (ω 0).state = i.1} = 1 := by
    simpa only [G.stateRV_apply] using G.diracTrajMeasure_stateRV_zero_eq i.1 lam π
  have hnotD : μ {ω | G.tauD 0 ω < (1 : ℕ∞)} = 0 := by
    have hsub : {ω : G.Path | G.tauD 0 ω < (1 : ℕ∞)} ⊆ ({ω : G.Path | (ω 0).state = i.1})ᶜ := by
      intro ω hω hst; change G.tauD 0 ω < (1 : ℕ∞) at hω
      have htau0 : G.tauD 0 ω = 0 := by
        rcases eq_or_ne (G.tauD 0 ω) ⊤ with htop | hne
        · rw [htop] at hω; exact absurd hω (not_lt_of_ge le_top)
        · lift G.tauD 0 ω to ℕ using hne with c; norm_cast at hω ⊢; omega
      have hmemD : (ω 0).state.1 ∈ G.D :=
        (G.tauD_eq_coe_iff (n := 0) (m := 0) (ω := ω)).1 (by simpa using htau0) |>.2.1
      change (ω 0).state = i.1 at hst; rw [hst] at hmemD; exact i.2 hmemD
    exact measure_mono_null hsub ((prob_compl_eq_zero_iff ((measurable_pi_apply 0)
      (MeasurableSet.of_discrete : MeasurableSet {p : G.StagePoint 0 | p.state = i.1}))).2 hstate1)
  refine ⟨?_, ?_⟩
  · rw [Measure.real, measure_mono_null Set.inter_subset_right hnotD, ENNReal.toReal_zero]
  · let h₀ : G.GoodHist 0 := ⟨History.zero G i.1 lam, fun m ↦ Fin.elim0 m, i.2⟩
    rw [tsum_eq_single h₀]
    · have h1 : μ {ω | G.historyRV 0 ω = h₀.1} = 1 := by
        dsimp only [μ]; rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_zero]
        exact PMF.pure_apply_self _
      change u 0 ⟨h₀.1.curState, h₀.2.2⟩ h₀.1.curGoal * (μ {ω | G.historyRV 0 ω = h₀.1}).toReal = _
      rw [h1, ENNReal.toReal_one, mul_one]
    · intro h hne
      have hne' : (h.1.curState, h.1.curGoal) ≠ (i.1, lam) := fun heq ↦ hne <| by
        apply Subtype.ext; apply History.ext
        · funext m; exact Fin.elim0 m
        · exact (Prod.mk.inj heq).1
        · exact (Prod.mk.inj heq).2
      have h0 : μ {ω | G.historyRV 0 ω = h.1} = 0 := by
        dsimp only [μ]; rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_zero, PMF.pure_apply]
        split_ifs with h1
        · exact absurd h1 hne'
        · rfl
      change u 0 ⟨h.1.curState, h.2.2⟩ h.1.curGoal * (μ {ω | G.historyRV 0 ω = h.1}).toReal = 0
      rw [h0, ENNReal.toReal_zero, mul_zero]

private lemma comparison_LR_tendsto [Countable State] (k : Fin N) (i : G.OutsideD 0)
    (lam : Fin N → ℚ) (π : G.Multipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hτ : G.diracTrajMeasure i.1 lam π {ω | G.tauD 0 ω < ⊤} = 1) :
    let μ := G.diracTrajMeasure i.1 lam π
    let L (n : ℕ) := μ.real (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < ((n + 1 : ℕ) : ℕ∞)})
    let R (n : ℕ) := ∑' h : G.GoodHist n,
      u n ⟨h.1.curState, h.2.2⟩ h.1.curGoal * μ.real {ω | G.historyRV n ω = h.1}
    Tendsto (fun n ↦ L n + R n) atTop (𝓝 (G.valueFun k i.1 lam π)) := by
  intro μ L R
  have hL_lim : Tendsto L atTop (𝓝 (G.valueFun k i.1 lam π)) := by
    let A (n : ℕ) : Set G.Path :=
      G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < ((n + 1 : ℕ) : ℕ∞)}
    have hmonoA : Monotone A := fun n₁ n₂ hn ω ⟨h1, h2⟩ ↦ by
      change G.tauD 0 ω < _ at h2
      exact ⟨h1, lt_of_lt_of_le h2 (Nat.cast_le.2 (Nat.add_le_add_right hn 1))⟩
    have hUnionA : (⋃ n : ℕ, A n) = G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < ⊤} := by
      ext ω; simp only [A, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, hg, hlt⟩ ↦ ⟨hg, lt_of_lt_of_le hlt le_top⟩, fun ⟨hg, hlt⟩ ↦ ?_⟩
      have hne : G.tauD 0 ω ≠ ⊤ := hlt.ne; lift G.tauD 0 ω to ℕ using hne with c
      exact ⟨c, hg, Nat.cast_lt.2 (Nat.lt_succ_self c)⟩
    have ht1 := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmonoA
    rw [hUnionA, measure_inter_eq_of_eq_one μ (G.measurableSet_tauD_lt_top 0) hτ] at ht1
    have ht2 := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht1
    change Tendsto L atTop (𝓝 (G.valueFun k i.1 lam π)) at ht2; exact ht2
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    have hnoHit_lim : Tendsto (fun n ↦ μ.real (G.noHitThrough n)) atTop (𝓝 0) := by
      have hanti : Antitone G.noHitThrough := fun _ _ hn _ hω m hm ↦ hω m (hm.trans hn)
      have hInter : (⋂ n : ℕ, G.noHitThrough n) = {ω : G.Path | G.tauD 0 ω = ⊤} := by
        ext ω; simp only [Set.mem_iInter, noHitThrough, Set.mem_ofPred_eq, G.tauD_eq_top_iff]
        exact ⟨fun h m _ ↦ h m m le_rfl, fun h n m hm ↦ h m (Nat.zero_le m)⟩
      have ht1 := MeasureTheory.tendsto_measure_iInter_atTop (μ := μ)
        (fun n ↦ (G.measurableSet_noHitThrough n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      have htop0 : μ {ω : G.Path | G.tauD 0 ω = ⊤} = 0 := by
        have hcompl : {ω : G.Path | G.tauD 0 ω = ⊤} = ({ω : G.Path | G.tauD 0 ω < ⊤})ᶜ := by
          ext ω; simp [lt_top_iff_ne_top]
        rw [hcompl, prob_compl_eq_zero_iff (G.measurableSet_tauD_lt_top 0)]; exact hτ
      rw [hInter, htop0] at ht1
      simpa [Function.comp_def, Measure.real] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnoHit_lim
      (fun n ↦ tsum_nonneg fun _ ↦ mul_nonneg ((hu n).1 _ _).1 ENNReal.toReal_nonneg) fun n ↦ ?_
    rw [← (G.diracTrajMeasure_goodHist_sum i.1 lam π n).2]
    have hsum1 : Summable fun h : G.GoodHist n ↦
        u n ⟨h.1.curState, h.2.2⟩ h.1.curGoal * μ.real {ω | G.historyRV n ω = h.1} :=
      (G.diracTrajMeasure_goodHist_sum i.1 lam π n).1.of_nonneg_of_le
        (fun _ ↦ mul_nonneg ((hu n).1 _ _).1 ENNReal.toReal_nonneg)
        (fun _ ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg ((hu n).1 _ _).2)
    exact hsum1.tsum_le_tsum (fun _ ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg ((hu n).1 _ _).2)
      (G.diracTrajMeasure_goodHist_sum i.1 lam π n).1
  simpa only [add_zero] using hL_lim.add hR_lim

private lemma goodHist_summable_of_bound [Countable State] (i : G.OutsideD 0)
    (lam : Fin N → ℚ) (π : G.Multipolicy) (n : ℕ) (f : G.GoodHist n → ℝ)
    (hf : ∀ h, 0 ≤ f h ∧ f h ≤ 1) :
    Summable fun h : G.GoodHist n ↦
      f h * (G.diracTrajMeasure i.1 lam π).real {ω | G.historyRV n ω = h.1} :=
  (G.diracTrajMeasure_goodHist_sum i.1 lam π n).1.of_nonneg_of_le
    (fun h ↦ mul_nonneg (hf h).1 ENNReal.toReal_nonneg)
    (fun h ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (hf h).2)

private lemma comparison_history_le_of_tauD [Countable State]
    (k : Fin N) (π : G.Multipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hle : ∀ n (h : G.History n) (hi : h.curState.1 ∉ G.D),
      u n ⟨h.curState, hi⟩ h.curGoal ≤
        G.stageMixedOp n k (u (n + 1)) ⟨h.curState, hi⟩ (fun l ↦ π l n h) h.curGoal)
    (i : G.OutsideD 0) (lam : Fin N → ℚ)
    (hτ : G.diracTrajMeasure i.1 lam π {ω | G.tauD 0 ω < ⊤} = 1) :
    u 0 i lam ≤ G.valueFun k i.1 lam π := by
  let μ := G.diracTrajMeasure i.1 lam π
  let L (n : ℕ) := μ.real (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < ((n + 1 : ℕ) : ℕ∞)})
  let R (n : ℕ) := ∑' h : G.GoodHist n,
    u n ⟨h.1.curState, h.2.2⟩ h.1.curGoal * μ.real {ω | G.historyRV n ω = h.1}
  have hmono : ∀ n, L n + R n ≤ L (n + 1) + R (n + 1) := fun n ↦ by
    have hstep := G.comparison_step_eq k i lam π u hu n
    have hsum1 := G.goodHist_summable_of_bound i lam π n
      (fun h ↦ u n ⟨h.1.curState, h.2.2⟩ h.1.curGoal) (fun h ↦ (hu n).1 _ _)
    have hsum2 := G.goodHist_summable_of_bound i lam π n
      (fun h ↦ G.stageMixedOp n k (u (n + 1)) ⟨h.1.curState, h.2.2⟩ (fun l ↦ π l n h.1) h.1.curGoal)
      (fun _ ↦ ⟨G.stageMixedOp_nonneg n k (hu (n + 1)) _ _ _,
        G.stageMixedOp_le_one n k (hu (n + 1)) _ _ _⟩)
    have hR_le : R n ≤ _ := hsum1.tsum_le_tsum
      (fun h ↦ mul_le_mul_of_nonneg_right (hle n h.1 h.2.2) ENNReal.toReal_nonneg) hsum2
    linarith [hstep]
  have hle_n : ∀ n, u 0 i lam ≤ L n + R n := fun n ↦ by
    induction n with
    | zero =>
      obtain ⟨hL0, hR0⟩ := G.comparison_base_eq k i lam π u
      change L 0 = 0 at hL0; change R 0 = u 0 i lam at hR0; linarith
    | succ n ih => exact ih.trans (hmono n)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (G.comparison_LR_tendsto k i lam π u hu hτ)
    (Eventually.of_forall (fun n ↦ hle_n n))

private lemma comparison_history_ge_of_tauD [Countable State]
    (k : Fin N) (π : G.Multipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hge : ∀ n (h : G.History n) (hi : h.curState.1 ∉ G.D),
      G.stageMixedOp n k (u (n + 1)) ⟨h.curState, hi⟩ (fun l ↦ π l n h) h.curGoal ≤
        u n ⟨h.curState, hi⟩ h.curGoal)
    (i : G.OutsideD 0) (lam : Fin N → ℚ)
    (hτ : G.diracTrajMeasure i.1 lam π {ω | G.tauD 0 ω < ⊤} = 1) :
    G.valueFun k i.1 lam π ≤ u 0 i lam := by
  let μ := G.diracTrajMeasure i.1 lam π
  let L (n : ℕ) := μ.real (G.goalReachedEvent k 0 lam ∩ {ω | G.tauD 0 ω < ((n + 1 : ℕ) : ℕ∞)})
  let R (n : ℕ) := ∑' h : G.GoodHist n,
    u n ⟨h.1.curState, h.2.2⟩ h.1.curGoal * μ.real {ω | G.historyRV n ω = h.1}
  have hanti : ∀ n, L (n + 1) + R (n + 1) ≤ L n + R n := fun n ↦ by
    have hstep := G.comparison_step_eq k i lam π u hu n
    have hsum1 := G.goodHist_summable_of_bound i lam π n
      (fun h ↦ G.stageMixedOp n k (u (n + 1)) ⟨h.1.curState, h.2.2⟩ (fun l ↦ π l n h.1) h.1.curGoal)
      (fun _ ↦ ⟨G.stageMixedOp_nonneg n k (hu (n + 1)) _ _ _,
        G.stageMixedOp_le_one n k (hu (n + 1)) _ _ _⟩)
    have hsum2 := G.goodHist_summable_of_bound i lam π n
      (fun h ↦ u n ⟨h.1.curState, h.2.2⟩ h.1.curGoal) (fun h ↦ (hu n).1 _ _)
    have hle_R : _ ≤ R n := hsum1.tsum_le_tsum
      (fun h ↦ mul_le_mul_of_nonneg_right (hge n h.1 h.2.2) ENNReal.toReal_nonneg) hsum2
    linarith [hstep]
  have hge_n : ∀ n, L n + R n ≤ u 0 i lam := fun n ↦ by
    induction n with
    | zero =>
      obtain ⟨hL0, hR0⟩ := G.comparison_base_eq k i lam π u
      change L 0 = 0 at hL0; change R 0 = u 0 i lam at hR0; linarith
    | succ n ih => exact (hanti n).trans ih
  exact le_of_tendsto_of_tendsto (G.comparison_LR_tendsto k i lam π u hu hτ) tendsto_const_nhds
    (Eventually.of_forall (fun n ↦ hge_n n))

private lemma diracTrajMeasure_tauD_lt_top_of_assumptionA [Countable State] (hA : G.AssumptionA)
    (i : G.OutsideD 0) (lam : Fin N → ℚ) (π : G.Multipolicy) :
    G.diracTrajMeasure i.1 lam π {ω | G.tauD 0 ω < ⊤} = 1 := by
  let h0 := History.zero G i.1 lam
  have h1 : G.diracTrajMeasure i.1 lam π {ω | G.historyRV 0 ω = h0} = 1 := by
    rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_zero, History.zero_curState,
      History.zero_curGoal, PMF.pure_apply, ite_eq_left rfl]
  have hpos : 0 < G.historyProb (PMF.pure (i.1, lam)) π 0 h0 := by
    rw [G.historyProb_def, Measure.real, ← G.diracTrajMeasure_def, h1]; simp
  have hc := (G.assumptionA_def).1 hA (PMF.pure (i.1, lam)) π 0 h0 i.2 hpos
  rw [condProb_def, Measure.real, Measure.real, ← G.diracTrajMeasure_def, h1, ENNReal.toReal_one,
    div_one] at hc
  have hinter : G.diracTrajMeasure i.1 lam π ({ω | G.tauD 0 ω < ⊤} ∩ {ω | G.historyRV 0 ω = h0}) =
      G.diracTrajMeasure i.1 lam π {ω | G.tauD 0 ω < ⊤} :=
    measure_inter_eq_of_eq_one _ ((G.measurable_historyRV 0) (MeasurableSet.singleton _)) h1
  rw [hinter] at hc; exact (ENNReal.toReal_eq_one_iff _).1 hc

/-- **Comparison Theorem (history-dependent lower bound)**: under Assumption A, any subsolution
sequence $u_n \in \mathscr{U}_n^k$ of the stage Bellman inequality is bounded above at stage $0$
by $F_0^k(i, \bm{\lambda}, \bm{\pi})$. -/
theorem comparison_history_le [Countable State] (hA : G.AssumptionA) (k : Fin N)
    (π : G.Multipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hle : ∀ n (h : G.History n) (hi : h.curState.1 ∉ G.D),
      u n ⟨h.curState, hi⟩ h.curGoal ≤
        G.stageMixedOp n k (u (n + 1)) ⟨h.curState, hi⟩ (fun l ↦ π l n h) h.curGoal)
    (i : G.OutsideD 0) (lam : Fin N → ℚ) : u 0 i lam ≤ G.valueFun k i.1 lam π :=
  G.comparison_history_le_of_tauD k π u hu hle i lam
    (G.diracTrajMeasure_tauD_lt_top_of_assumptionA hA i lam π)

/-- **Comparison Theorem (history-dependent upper bound)**: under Assumption A, any supersolution
sequence $u_n \in \mathscr{U}_n^k$ of the stage Bellman inequality is bounded below at stage $0$
by $F_0^k(i, \bm{\lambda}, \bm{\pi})$. -/
theorem comparison_history_ge [Countable State] (hA : G.AssumptionA) (k : Fin N)
    (π : G.Multipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hge : ∀ n (h : G.History n) (hi : h.curState.1 ∉ G.D),
      G.stageMixedOp n k (u (n + 1)) ⟨h.curState, hi⟩ (fun l ↦ π l n h) h.curGoal ≤
        u n ⟨h.curState, hi⟩ h.curGoal)
    (i : G.OutsideD 0) (lam : Fin N → ℚ) : G.valueFun k i.1 lam π ≤ u 0 i lam :=
  G.comparison_history_ge_of_tauD k π u hu hge i lam
    (G.diracTrajMeasure_tauD_lt_top_of_assumptionA hA i lam π)

private abbrev shiftGame (m : ℕ) :
    NonstationaryMarkovGame N State (fun t k ↦ Act (m + t) k) where
  S t := G.S (m + t); D := G.D; hD_ne := G.hD_ne; hD_sub t := G.hD_sub (m + t)
  avail t k i := G.avail (m + t) k i; avail_nonempty t k i := G.avail_nonempty (m + t) k i
  trans t i a := G.trans (m + t) i a; reward t k i a := G.reward (m + t) k i a
  reward_nonneg t k i a := G.reward_nonneg (m + t) k i a

private abbrev shiftMarkov (m : ℕ) (φ : G.MarkovMultipolicy) : (G.shiftGame m).MarkovMultipolicy :=
  fun k t i lam ↦ φ k (m + t) i lam

private def shiftStagePoint {m t : ℕ} (p : G.StagePoint (m + t)) :
    (G.shiftGame m).StagePoint t := ⟨p.state, p.goal, p.action⟩

private def shiftPath (m : ℕ) (ω : G.Path) : (G.shiftGame m).Path :=
  fun t ↦ G.shiftStagePoint (ω (m + t))

private lemma measurable_shiftPath (m : ℕ) : Measurable (G.shiftPath m) :=
  Measurable.of_eval fun t ↦ (Measurable.of_discrete (f := fun p : G.StagePoint (m + t) ↦
    G.shiftStagePoint (m := m) (t := t) p)).comp (measurable_pi_apply (m + t))

private def shiftPrefix (m t : ℕ) (p : (s : Finset.Iic (m + t)) → G.StagePoint s.1) :
    (j : Finset.Iic t) → (G.shiftGame m).StagePoint j.1 :=
  fun j ↦ G.shiftStagePoint (p ⟨m + j.1, Finset.mem_Iic.2
    (Nat.add_le_add_left (Finset.mem_Iic.1 j.2) m)⟩)

private lemma map_stepKernel_shiftStagePoint [Countable State] (m t : ℕ) (φ : G.MarkovMultipolicy)
    (z : (s : Finset.Iic (m + t)) → G.StagePoint s.1) :
    (G.stepKernel (G.markovToMultipolicy φ) (m + t) z).map
        (fun p : G.StagePoint (m + t + 1) ↦ G.shiftStagePoint (m := m) (t := t + 1) p) =
      (G.shiftGame m).stepKernel ((G.shiftGame m).markovToMultipolicy (G.shiftMarkov m φ)) t
        (G.shiftPrefix m t z) := by
  classical
  rw [stepKernel_apply, stepKernel_apply, PMF.toMeasure_map _ _ Measurable.of_discrete]
  congr 1; ext q'
  rw [PMF.map_apply, tsum_eq_single (⟨q'.state, q'.goal, q'.action⟩ : G.StagePoint (m + t + 1))]
  · rw [ite_eq_left (by cases q'; rfl), G.stepPMF_apply, (G.shiftGame m).stepPMF_apply]
    simp only [markovToMultipolicy_apply, markovToPolicy_apply, shiftMarkov, shiftPrefix,
      shiftStagePoint]; rfl
  · intro q hq; refine ite_eq_right_iff.2 fun h1 ↦ absurd ?_ hq; cases q'; cases h1; rfl

private lemma heq_shiftStagePoint_cast {m t : ℕ} {q : G.StagePoint (m + t + 1)}
    {p : G.StagePoint (m + (t + 1))} (hp : HEq p q) :
    HEq (G.shiftStagePoint p) (G.shiftStagePoint (m := m) (t := t + 1) q) := by
  cases eq_of_heq hp; rfl

private lemma map_markovStartMeasure_shiftPath [Countable State] (m : ℕ) (i : G.S m)
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    (G.markovStartMeasure m i lam φ).map (G.shiftPath m) =
      (G.shiftGame m).diracTrajMeasure i lam
        ((G.shiftGame m).markovToMultipolicy (G.shiftMarkov m φ)) := by
  classical
  let π := G.markovToMultipolicy φ
  let πm := (G.shiftGame m).markovToMultipolicy (G.shiftMarkov m φ)
  let ν₁ := (G.markovStartMeasure m i lam φ).map (G.shiftPath m)
  let ν₂ := (G.shiftGame m).diracTrajMeasure i lam πm
  refine isProjective_eq_of_frestrictLe ν₁ ν₂ fun t ↦ ?_
  have hL : ν₁.map (Preorder.frestrictLe t) =
      ((ProbabilityTheory.prodPMF fun k ↦ φ k m i lam).map (G.defaultPrefix m i lam)).toMeasure.bind
        fun x ↦ (Kernel.partialTraj (G.stepKernel π) m (m + t) x).map (G.shiftPrefix m t) := by
    dsimp only [ν₁]
    rw [Measure.map_map (Preorder.measurable_frestrictLe t) (G.measurable_shiftPath m),
      G.markovStartMeasure_def]
    change Measure.map (Preorder.frestrictLe t ∘ G.shiftPath m)
        (Measure.bind _ (fun a ↦ Kernel.traj (G.stepKernel π) m a)) = _
    rw [Measure.map_bind (Kernel.traj (G.stepKernel π) m).aemeasurable
        ((Preorder.measurable_frestrictLe t).comp (G.measurable_shiftPath m)).aemeasurable]
    congr 1; funext x
    have hcomp : Preorder.frestrictLe t ∘ G.shiftPath m =
        G.shiftPrefix m t ∘ Preorder.frestrictLe (m + t) := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_discrete) (Preorder.measurable_frestrictLe (m + t)),
      ← Kernel.map_apply _ (Preorder.measurable_frestrictLe (m + t)), Kernel.traj_map_frestrictLe]
  have hR : ν₂.map (Preorder.frestrictLe t) =
      (((G.shiftGame m).initStagePMF (PMF.pure (i, lam)) πm).map
        (MeasurableEquiv.piUnique
          (fun j : Finset.Iic 0 ↦ (G.shiftGame m).StagePoint j.1)).symm).toMeasure.bind
        fun y ↦ Kernel.partialTraj ((G.shiftGame m).stepKernel πm) 0 t y := by
    dsimp only [ν₂]
    rw [(G.shiftGame m).diracTrajMeasure_def, (G.shiftGame m).trajMeasure_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe t), Kernel.traj_map_frestrictLe]
    change (Kernel.partialTraj ((G.shiftGame m).stepKernel πm) 0 t) ∘ₘ
        (((G.shiftGame m).initStagePMF (PMF.pure (i, lam)) πm).toMeasure.map
          (MeasurableEquiv.piUnique
            (fun j : Finset.Iic 0 ↦ (G.shiftGame m).StagePoint j.1)).symm) = _
    rw [PMF.toMeasure_map _ _ (MeasurableEquiv.piUnique _).symm.measurable]
  rw [hL, hR]
  let μ₀ : Measure ((j : Finset.Iic 0) → (G.shiftGame m).StagePoint j.1) :=
    ((ProbabilityTheory.prodPMF fun k ↦ φ k m i lam).map (fun a ↦ (MeasurableEquiv.piUnique
      (fun j : Finset.Iic 0 ↦ (G.shiftGame m).StagePoint j.1)).symm
      (⟨i, lam, a⟩ : (G.shiftGame m).StagePoint 0))).toMeasure
  have hbaseL : (((ProbabilityTheory.prodPMF fun k ↦ φ k m i lam).map
      (G.defaultPrefix m i lam)).toMeasure).map (G.shiftPrefix m 0) = μ₀ := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.map_comp]
    have hfun : G.shiftPrefix m 0 ∘ G.defaultPrefix m i lam = fun a ↦ (MeasurableEquiv.piUnique
        (fun j : Finset.Iic 0 ↦ (G.shiftGame m).StagePoint j.1)).symm
        (⟨i, lam, a⟩ : (G.shiftGame m).StagePoint 0) := by
      funext a ⟨j, hj⟩; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hj)
      dsimp only [Function.comp_apply]
      have h0 : G.shiftPrefix m 0 (G.defaultPrefix m i lam a) ⟨0, hj⟩ =
          G.shiftStagePoint (m := m) (t := 0)
            (G.defaultPrefix m i lam a ⟨m, Finset.mem_Iic.2 le_rfl⟩) := rfl
      rw [h0, G.defaultPrefix_apply_last]; rfl
    rw [hfun]
  have hbaseR : (((G.shiftGame m).initStagePMF (PMF.pure (i, lam)) πm).map
      (MeasurableEquiv.piUnique
        (fun j : Finset.Iic 0 ↦ (G.shiftGame m).StagePoint j.1)).symm).toMeasure = μ₀ := by
    have hinit : (G.shiftGame m).initStagePMF (PMF.pure (i, lam)) πm =
        (ProbabilityTheory.prodPMF fun k ↦ φ k m i lam).map
          (fun a ↦ (⟨i, lam, a⟩ : (G.shiftGame m).StagePoint 0)) := by
      rw [initStagePMF_def, PMF.pure_bind]; rfl
    rw [hinit, PMF.map_comp]; rfl
  rw [hbaseR]
  have hmain : ∀ s, ((ProbabilityTheory.prodPMF fun k ↦ φ k m i lam).map
      (G.defaultPrefix m i lam)).toMeasure.bind
        (fun x ↦ (Kernel.partialTraj (G.stepKernel π) m (m + s) x).map (G.shiftPrefix m s)) =
      μ₀.bind fun y ↦ Kernel.partialTraj ((G.shiftGame m).stepKernel πm) 0 s y := by
    intro s; induction s with
    | zero =>
      simp only [Nat.add_zero, Kernel.partialTraj_self, Kernel.id_apply,
        Measure.map_dirac' (Measurable.of_discrete)]
      rw [← Measure.bind_map (Measurable.of_discrete).aemeasurable
          (Measurable.of_discrete).aemeasurable, Measure.bind_dirac, Measure.bind_dirac, hbaseL]
    | succ s ih =>
      let stepM : ((j : Finset.Iic s) → (G.shiftGame m).StagePoint j.1) →
          Measure ((j : Finset.Iic (s + 1)) → (G.shiftGame m).StagePoint j.1) :=
        fun y ↦ ((G.shiftGame m).stepKernel πm s y).map
          (fun q ↦ IicProdIoc s (s + 1) (y, MeasurableEquiv.piSingleton s q))
      have hstepL : ∀ x,
          (Kernel.partialTraj (G.stepKernel π) m (m + (s + 1)) x).map (G.shiftPrefix m (s + 1)) =
            ((Kernel.partialTraj (G.stepKernel π) m (m + s) x).map (G.shiftPrefix m s)).bind
              stepM := fun x ↦ by
        rw [G.partialTraj_add_succ π m s, Kernel.comp_apply]
        change Measure.map (G.shiftPrefix m (s + 1))
            (Measure.bind (Kernel.partialTraj (G.stepKernel π) m (m + s) x)
              (fun z ↦ Kernel.partialTraj (G.stepKernel π) (m + s) (m + s + 1) z)) = _
        rw [Measure.map_bind (by fun_prop) (Measurable.of_discrete).aemeasurable,
          Measure.bind_map (Measurable.of_discrete).aemeasurable
            (Measurable.of_discrete).aemeasurable]
        congr 1; funext z
        rw [G.partialTraj_succ_self_eq_map π (m + s) z,
          Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete)]
        dsimp only [π, stepM, πm]
        rw [← G.map_stepKernel_shiftStagePoint m s φ z,
          Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete)]
        congr 1; funext q ⟨j, hj⟩
        dsimp only [Function.comp_apply, shiftPrefix, IicProdIoc_def]
        by_cases hjt : j ≤ s
        · simp [hjt, show m + j ≤ m + s by omega]
        · obtain rfl : j = s + 1 := by have := Finset.mem_Iic.1 hj; omega
          apply eq_of_heq
          simp only [show ¬ s + 1 ≤ s by omega, show ¬ m + (s + 1) ≤ m + s by omega, ↓reduceDIte,
            MeasurableEquiv.piSingleton]
          exact (G.heq_shiftStagePoint_cast (cast_heq (by rw [Nat.add_assoc]) q)).trans
            (cast_heq rfl _).symm
      have hstepR : ∀ y,
          Kernel.partialTraj ((G.shiftGame m).stepKernel πm) 0 (s + 1) y =
            (Kernel.partialTraj ((G.shiftGame m).stepKernel πm) 0 s y).bind stepM := fun y ↦ by
        rw [← Kernel.partialTraj_comp_partialTraj (κ := (G.shiftGame m).stepKernel πm)
            (Nat.zero_le s) (Nat.le_succ s), Kernel.comp_apply]
        change (Kernel.partialTraj ((G.shiftGame m).stepKernel πm) 0 s y).bind
            (Kernel.partialTraj ((G.shiftGame m).stepKernel πm) s (s + 1)) = _
        congr 1; funext z; exact (G.shiftGame m).partialTraj_succ_self_eq_map πm s z
      simp_rw [hstepL, hstepR]
      change (((ProbabilityTheory.prodPMF fun k ↦ φ k m i lam).map
          (G.defaultPrefix m i lam)).toMeasure.bind
          fun x ↦ ((Kernel.partialTraj (G.stepKernel π) m (m + s) x).map
            (G.shiftPrefix m s)).bind stepM) =
        (μ₀.bind fun y ↦ (Kernel.partialTraj ((G.shiftGame m).stepKernel πm) 0 s y).bind stepM)
      rw [← Measure.bind_bind (by fun_prop) (Measurable.of_discrete).aemeasurable,
        ← Measure.bind_bind (by fun_prop) (Measurable.of_discrete).aemeasurable, ih]
  exact hmain t

private lemma shiftPath_preimage_tauD (m : ℕ) :
    G.shiftPath m ⁻¹' {ψ | (G.shiftGame m).tauD 0 ψ < ⊤} = {ω | G.tauD m ω < ⊤} := by
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, tauD_lt_top_iff]
  refine ⟨fun ⟨t, _, ht⟩ ↦ ⟨m + t, Nat.le_add_right m t, ht⟩, fun ⟨t, hmt, ht⟩ ↦
    ⟨t - m, Nat.zero_le _, ?_⟩⟩
  change (ω (m + (t - m))).state.1 ∈ G.D; rwa [Nat.add_sub_cancel' hmt]

private lemma shiftPath_cumRewardENNReal (k : Fin N) (m : ℕ) (ω : G.Path) :
    (G.shiftGame m).cumRewardENNReal k 0 (G.shiftPath m ω) = G.cumRewardENNReal k m ω := by
  have hlt_iff : ∀ t : ℕ, (t : ℕ∞) < (G.shiftGame m).tauD 0 (G.shiftPath m ω) ↔
      ((m + t : ℕ) : ℕ∞) < G.tauD m ω := fun t ↦ by
    simp only [coe_lt_tauD_iff, Finset.mem_Icc, Nat.zero_le, true_and]
    refine ⟨fun h r hr ↦ ?_,
      fun h s hs ↦ h (m + s) ⟨Nat.le_add_right m s, Nat.add_le_add_left hs m⟩⟩
    have := h (r - m) (Nat.sub_le_of_le_add (by omega))
    change (ω (m + (r - m))).state.1 ∉ G.D at this; rwa [Nat.add_sub_cancel' hr.1] at this
  rw [cumRewardENNReal_def, cumRewardENNReal_def]
  refine (tsum_congr fun t ↦ ?_).trans (Function.Injective.tsum_eq (add_right_injective m) ?_)
  · by_cases ht : (t : ℕ∞) < (G.shiftGame m).tauD 0 (G.shiftPath m ω)
    · have ht' : ((m + t : ℕ) : ℕ∞) < G.tauD m ω := (hlt_iff t).1 ht
      have hmt : (m : ℕ∞) ≤ ((m + t : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_add_right m t
      rw [ite_eq_left ⟨zero_le, ht⟩, ite_eq_left ⟨hmt, ht'⟩]; rfl
    · have ht' : ¬ ((m + t : ℕ) : ℕ∞) < G.tauD m ω := fun h ↦ ht ((hlt_iff t).2 h)
      rw [ite_eq_right (not_and.2 fun _ ↦ ht), ite_eq_right (not_and.2 fun _ ↦ ht')]
  · intro r hr; by_contra hmem; apply hr
    have hnr : ¬ m ≤ r := fun hm ↦ hmem ⟨r - m, Nat.add_sub_cancel' hm⟩
    have hnr' : ¬ (m : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast hnr
    dsimp only; rw [ite_eq_right (not_and.2 fun h ↦ absurd h hnr')]

private lemma shiftPath_preimage_goalReachedEvent (k : Fin N) (m : ℕ) (lam : Fin N → ℚ) :
    G.shiftPath m ⁻¹' ((G.shiftGame m).goalReachedEvent k 0 lam) = G.goalReachedEvent k m lam := by
  ext ω; simp only [Set.mem_preimage, mem_goalReachedEvent_iff, G.shiftPath_cumRewardENNReal]

private lemma markovValue_eq_shift_valueFun [Countable State] (k : Fin N) (m : ℕ) (i : G.S m)
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    G.markovValue k m i lam φ =
      (G.shiftGame m).valueFun k i lam
        ((G.shiftGame m).markovToMultipolicy (G.shiftMarkov m φ)) := by
  rw [markovValue_def, valueFun_def, ← G.map_markovStartMeasure_shiftPath m i lam φ,
    Measure.real, Measure.real, Measure.map_apply (G.measurable_shiftPath m)
      ((G.shiftGame m).measurableSet_goalReachedEvent k 0 lam),
    G.shiftPath_preimage_goalReachedEvent]

private lemma stageMixedOp_shiftGame_eq (m t : ℕ) (k : Fin N)
    (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (i : (G.shiftGame m).OutsideD t) (μ : ∀ l, PMF ((G.shiftGame m).avail t l i.1))
    (g : Fin N → ℚ) :
    (G.shiftGame m).stageMixedOp t k (u (m + (t + 1))) i μ g =
      G.stageMixedOp (m + t) k (u (m + t + 1)) i μ g := by
  rw [stageMixedOp_def, stageMixedOp_def]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg₂ (· * ·) ?_ rfl
  simp only [stageActionOp_def, targetTransProb_def, rewardVec_def, shiftGame]; rfl

private lemma comparison_markov_le_of_tauD [Countable State]
    (k : Fin N) (φ : G.MarkovMultipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hle : ∀ n (i : G.OutsideD n) lam,
      u n i lam ≤ G.stageMixedOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam)
    (m : ℕ) (i : G.OutsideD m) (lam : Fin N → ℚ)
    (hτ : G.markovStartMeasure m i.1 lam φ {ω | G.tauD m ω < ⊤} = 1) :
    u m i lam ≤ G.markovValue k m i.1 lam φ := by
  rw [G.markovValue_eq_shift_valueFun k m i.1 lam φ]
  refine (G.shiftGame m).comparison_history_le_of_tauD k
    ((G.shiftGame m).markovToMultipolicy (G.shiftMarkov m φ)) (fun t ↦ u (m + t))
    (fun t ↦ hu (m + t)) (fun t h hi ↦ ?_) i lam ?_
  · simp only [markovToMultipolicy_apply, markovToPolicy_apply, shiftMarkov]
    exact (hle (m + t) ⟨h.curState, hi⟩ h.curGoal).trans_eq
      (G.stageMixedOp_shiftGame_eq m t k u ⟨h.curState, hi⟩ _ h.curGoal).symm
  · rw [← G.map_markovStartMeasure_shiftPath m i.1 lam φ,
      Measure.map_apply (G.measurable_shiftPath m) ((G.shiftGame m).measurableSet_tauD_lt_top 0),
      G.shiftPath_preimage_tauD, hτ]

private lemma comparison_markov_ge_of_tauD [Countable State]
    (k : Fin N) (φ : G.MarkovMultipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hge : ∀ n (i : G.OutsideD n) lam,
      G.stageMixedOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam ≤ u n i lam)
    (m : ℕ) (i : G.OutsideD m) (lam : Fin N → ℚ)
    (hτ : G.markovStartMeasure m i.1 lam φ {ω | G.tauD m ω < ⊤} = 1) :
    G.markovValue k m i.1 lam φ ≤ u m i lam := by
  rw [G.markovValue_eq_shift_valueFun k m i.1 lam φ]
  refine (G.shiftGame m).comparison_history_ge_of_tauD k
    ((G.shiftGame m).markovToMultipolicy (G.shiftMarkov m φ)) (fun t ↦ u (m + t))
    (fun t ↦ hu (m + t)) (fun t h hi ↦ ?_) i lam ?_
  · simp only [markovToMultipolicy_apply, markovToPolicy_apply, shiftMarkov]
    exact (G.stageMixedOp_shiftGame_eq m t k u ⟨h.curState, hi⟩ _ h.curGoal).trans_le
      (hge (m + t) ⟨h.curState, hi⟩ h.curGoal)
  · rw [← G.map_markovStartMeasure_shiftPath m i.1 lam φ,
      Measure.map_apply (G.measurable_shiftPath m) ((G.shiftGame m).measurableSet_tauD_lt_top 0),
      G.shiftPath_preimage_tauD, hτ]

/-- **Comparison Theorem (Markov lower bound, reachable states)**: under Assumption A, any
subsolution sequence $u_n \in \mathscr{U}_n^k$ of the Markov Bellman inequality is bounded above at
every reachable state $i \in S_n \setminus D$ by $F_n^k(i, \bm{\lambda}, \bm{\phi})$. -/
theorem comparison_markov_le_of_isReachableState [Countable State] (hA : G.AssumptionA)
    (k : Fin N) (φ : G.MarkovMultipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hle : ∀ n (i : G.OutsideD n) lam,
      u n i lam ≤ G.stageMixedOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam)
    (n : ℕ) (i : G.OutsideD n) (hreach : G.IsReachableState n i.1) (lam : Fin N → ℚ) :
    u n i lam ≤ G.markovValue k n i.1 lam φ :=
  G.comparison_markov_le_of_tauD k φ u hu hle n i lam
    (G.markovStartMeasure_tauD_lt_top_of_isReachableState hA n hreach i.2 lam φ)

/-- **Comparison Theorem (Markov upper bound, reachable states)**: under Assumption A, any
supersolution sequence $u_n \in \mathscr{U}_n^k$ of the Markov Bellman inequality is bounded below
at every reachable state $i \in S_n \setminus D$ by $F_n^k(i, \bm{\lambda}, \bm{\phi})$. -/
theorem comparison_markov_ge_of_isReachableState [Countable State] (hA : G.AssumptionA)
    (k : Fin N) (φ : G.MarkovMultipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hge : ∀ n (i : G.OutsideD n) lam,
      G.stageMixedOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam ≤ u n i lam)
    (n : ℕ) (i : G.OutsideD n) (hreach : G.IsReachableState n i.1) (lam : Fin N → ℚ) :
    G.markovValue k n i.1 lam φ ≤ u n i lam :=
  G.comparison_markov_ge_of_tauD k φ u hu hge n i lam
    (G.markovStartMeasure_tauD_lt_top_of_isReachableState hA n hreach i.2 lam φ)

/-- **Comparison Theorem (Markov lower bound, all states)**: under `AssumptionATraj`, any
subsolution sequence $u_n \in \mathscr{U}_n^k$ of the Markov Bellman inequality satisfies
$u_n(i, \bm{\lambda}) \le F_n^k(i, \bm{\lambda}, \bm{\phi})$ at every stage and state. -/
theorem comparison_markov_le [Countable State] (hAT : G.AssumptionATraj) (k : Fin N)
    (φ : G.MarkovMultipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hle : ∀ n (i : G.OutsideD n) lam,
      u n i lam ≤ G.stageMixedOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam)
    (n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    u n i lam ≤ G.markovValue k n i.1 lam φ :=
  G.comparison_markov_le_of_tauD k φ u hu hle n i lam
    (G.markovStartMeasure_tauD_lt_top hAT n i.2 lam φ)

/-- **Comparison Theorem (Markov upper bound, all states)**: under `AssumptionATraj`, any
supersolution sequence $u_n \in \mathscr{U}_n^k$ of the Markov Bellman inequality satisfies
$F_n^k(i, \bm{\lambda}, \bm{\phi}) \le u_n(i, \bm{\lambda})$ at every stage and state. -/
theorem comparison_markov_ge [Countable State] (hAT : G.AssumptionATraj) (k : Fin N)
    (φ : G.MarkovMultipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (hge : ∀ n (i : G.OutsideD n) lam,
      G.stageMixedOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam ≤ u n i lam)
    (n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    G.markovValue k n i.1 lam φ ≤ u n i lam :=
  G.comparison_markov_ge_of_tauD k φ u hu hge n i lam
    (G.markovStartMeasure_tauD_lt_top hAT n i.2 lam φ)

private lemma traj_goalReachedEvent_step_eq [Countable State] (k : Fin N) (n : ℕ)
    (i : G.OutsideD n) (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) (a : G.JointAction n i.1) :
    (Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n (G.defaultPrefix n i.1 lam a)
        (G.goalReachedEvent k n lam)).toReal =
      G.stageActionOp n k (fun j g ↦ G.markovValue k (n + 1) j.1 g φ) i a lam := by
  classical
  let π := G.markovToMultipolicy φ; let x := G.defaultPrefix n i.1 lam a
  let lam' := lam - G.rewardVec n i.1 a
  let f : G.StagePoint (n + 1) → (m : Finset.Iic (n + 1)) → G.StagePoint m.1 :=
    fun q ↦ IicProdIoc n (n + 1) (x, MeasurableEquiv.piSingleton n q)
  have hck : Kernel.traj (G.stepKernel π) n x (G.goalReachedEvent k n lam) =
      ∑' q : G.StagePoint (n + 1), G.stepPMF π n x q *
        Kernel.traj (G.stepKernel π) (n + 1) (f q) (G.goalReachedEvent k n lam) := by
    rw [← Kernel.traj_comp_partialTraj (κ := G.stepKernel π) (Nat.le_succ n), Kernel.comp_apply,
      Measure.bind_apply (G.measurableSet_goalReachedEvent k n lam)
        (Kernel.traj _ (n + 1)).aemeasurable, G.partialTraj_succ_self_eq_map π n x,
      lintegral_map (Kernel.measurable_coe _ (G.measurableSet_goalReachedEvent k n lam))
        Measurable.of_discrete, G.stepKernel_apply, lintegral_countable']
    refine tsum_congr fun q ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mul_comm]
  have hf_n : ∀ q, f q ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩ = ⟨i.1, lam, a⟩ := fun q ↦ by
    dsimp only [f, IicProdIoc_def, x]; rw [dite_eq_left le_rfl, G.defaultPrefix_apply_last]
  have hf_succ : ∀ q, f q ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ = q := fun q ↦ by
    apply eq_of_heq; dsimp only [f, IicProdIoc_def, MeasurableEquiv.piSingleton]
    rw [dite_eq_right (Nat.not_succ_le_self n)]; exact cast_heq rfl q
  have hcaseD : ∀ (j : G.S (n + 1)) (b : G.JointAction (n + 1) j), j.1 ∈ G.D →
      Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j, lam', b⟩) (G.goalReachedEvent k n lam) =
        if lam k ≤ G.reward n k i.1 a then 1 else 0 := fun j b hjD ↦ by
    have h1 := G.traj_frestrictLe_eq_one π (n + 1) (f ⟨j, lam', b⟩)
    have hsub : ∀ ω ∈ {ω : G.Path | Preorder.frestrictLe (n + 1) ω = f ⟨j, lam', b⟩},
        ω ∈ G.goalReachedEvent k n lam ↔ lam k ≤ G.reward n k i.1 a := fun ω hω ↦ by
      have hωn : ω n = ⟨i.1, lam, a⟩ := by
        simpa [Preorder.frestrictLe_apply] using
          (congrFun hω ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩).trans (hf_n _)
      have hωn1 : ω (n + 1) = ⟨j, lam', b⟩ := by
        simpa [Preorder.frestrictLe_apply] using
          (congrFun hω ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩).trans (hf_succ _)
      have htau : G.tauD n ω = ((n + 1 : ℕ) : ℕ∞) := (G.tauD_eq_coe_iff (n := n) (m := n + 1)).2
        ⟨Nat.le_succ n, by rw [hωn1]; exact hjD, fun m hnm hm ↦ by
          obtain rfl : m = n := by omega
          rw [hωn]; exact i.2⟩
      rw [G.mem_goalReachedEvent_iff, G.cumRewardENNReal_of_tauD_eq_coe (k := k) htau,
        Nat.Ico_succ_singleton, Finset.sum_singleton, hωn,
        ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.2 (G.reward_nonneg n k i.1 a)), Rat.cast_le]
    split_ifs with hle
    · exact le_antisymm prob_le_one
        (h1.symm.trans_le (measure_mono fun ω hω ↦ (hsub ω hω).2 hle))
    · refine measure_mono_null (fun ω hg ↦ ?_) ((prob_compl_eq_zero_iff
          ((Preorder.measurable_frestrictLe (n + 1)) (MeasurableSet.singleton _))).2 h1)
      rw [Set.mem_compl_iff]; intro hmem; exact hle ((hsub ω hmem).1 hg)
  have hcaseND : ∀ (j : G.S (n + 1)) (b : G.JointAction (n + 1) j), j.1 ∉ G.D →
      Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j, lam', b⟩) (G.goalReachedEvent k n lam) =
        Kernel.traj (G.stepKernel π) (n + 1) (G.defaultPrefix (n + 1) j lam' b)
          (G.goalReachedEvent k (n + 1) lam') := fun j b hjND ↦ by
    have h1 := G.traj_frestrictLe_eq_one π (n + 1) (f ⟨j, lam', b⟩)
    have hiff : ∀ ω ∈ {ω : G.Path | Preorder.frestrictLe (n + 1) ω = f ⟨j, lam', b⟩},
        ω ∈ G.goalReachedEvent k n lam ↔ ω ∈ G.goalReachedEvent k (n + 1) lam' := fun ω hω ↦ by
      have hωn : ω n = ⟨i.1, lam, a⟩ := by
        simpa [Preorder.frestrictLe_apply] using
          (congrFun hω ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩).trans (hf_n _)
      have htau : G.tauD n ω = G.tauD (n + 1) ω :=
        G.tauD_eq_succ_of_notMem (by rw [hωn]; exact i.2)
      have hlt : (n : ℕ∞) < G.tauD n ω :=
        htau ▸ lt_of_lt_of_le (Nat.cast_lt.2 (Nat.lt_succ_self n)) (G.le_tauD (n + 1) ω)
      have hrew : G.cumRewardENNReal k n ω =
          ENNReal.ofReal (G.reward n k i.1 a) + G.cumRewardENNReal k (n + 1) ω := by
        rw [cumRewardENNReal_def, tsum_eq_add_tsum_ite n, ite_eq_left ⟨le_rfl, hlt⟩, hωn]
        congr 1; rw [cumRewardENNReal_def]; refine tsum_congr fun t ↦ ?_
        by_cases hte : t = n
        · have hns : ¬ ((n : ℕ∞) + 1 ≤ (n : ℕ∞)) := by exact_mod_cast Nat.not_succ_le_self n
          simp [hte, hns]
        · by_cases hnt : n + 1 ≤ t
          · have hnt0 : (n : ℕ∞) ≤ (t : ℕ∞) := by exact_mod_cast Nat.le_of_succ_le hnt
            have hnt1 : ((n + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞) := by exact_mod_cast hnt
            have hnt1' : (n : ℕ∞) + 1 ≤ (t : ℕ∞) := by simpa using hnt1
            simp [hte, hnt0, hnt1', htau]
          · have hlt0 : ¬ (n : ℕ∞) ≤ (t : ℕ∞) := by exact_mod_cast (show ¬ n ≤ t by omega)
            have hlt1 : ¬ (n : ℕ∞) + 1 ≤ (t : ℕ∞) := by
              intro h; apply hnt; exact_mod_cast h
            simp [hte, hlt0, hlt1]
      simp only [mem_goalReachedEvent_iff, hrew]
      by_cases hle : lam' k ≤ 0
      · have hle_r : lam k ≤ G.reward n k i.1 a := by
          simp only [lam', Pi.sub_apply, G.rewardVec_apply] at hle; linarith
        have h0 : ENNReal.ofReal (lam' k) = 0 := ENNReal.ofReal_of_nonpos (by exact_mod_cast hle)
        simp only [h0, zero_le, iff_true]
        exact (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 hle_r)).trans le_self_add
      · have hpos : 0 ≤ lam' k := le_of_not_ge hle
        have hsum : (lam k : ℝ) = (G.reward n k i.1 a : ℝ) + (lam' k : ℝ) := by
          simp [lam', Pi.sub_apply]
        rw [hsum, ENNReal.ofReal_add (Rat.cast_nonneg.2 (G.reward_nonneg n k i.1 a))
          (Rat.cast_nonneg.2 hpos), ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top]
    have hm_pref : MeasurableSet {ω : G.Path | Preorder.frestrictLe (n + 1) ω = f ⟨j, lam', b⟩} :=
      (Preorder.measurable_frestrictLe (n + 1)) (MeasurableSet.singleton _)
    have hEq_inter : Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j, lam', b⟩)
          (G.goalReachedEvent k n lam) =
        Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j, lam', b⟩)
          (G.goalReachedEvent k (n + 1) lam') := by
      have hsub1 : G.goalReachedEvent k n lam ∩
            {ω | Preorder.frestrictLe (n + 1) ω = f ⟨j, lam', b⟩} =
          G.goalReachedEvent k (n + 1) lam' ∩
            {ω | Preorder.frestrictLe (n + 1) ω = f ⟨j, lam', b⟩} := by
        ext ω; exact ⟨fun ⟨h, hp⟩ ↦ ⟨(hiff ω hp).1 h, hp⟩, fun ⟨h, hp⟩ ↦ ⟨(hiff ω hp).2 h, hp⟩⟩
      rw [← measure_inter_eq_of_eq_one _ hm_pref h1, hsub1, measure_inter_eq_of_eq_one _ hm_pref h1]
    rw [hEq_inter]
    refine G.traj_goalReachedEvent_eq_of_last_eq k (n + 1) lam' φ ?_
    rw [hf_succ, G.defaultPrefix_apply_last]
  have hstep_eq : ∀ q : G.StagePoint (n + 1),
      G.stepPMF π n x q = if q.goal = lam' then
        G.trans n i.1 a q.state * ∏ l : Fin N, φ l (n + 1) q.state q.goal (q.action l) else 0 := by
    intro q; rw [G.stepPMF_apply]
    simp only [π, markovToMultipolicy_apply, markovToPolicy_apply]
    have hlast : x ⟨n, Finset.mem_Iic.2 le_rfl⟩ = ⟨i.1, lam, a⟩ :=
      G.defaultPrefix_apply_last n i.1 lam a
    change (if q.goal = (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).goal -
          G.rewardVec n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state
            (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action then
        G.trans n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state
          (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action q.state *
          ∏ l : Fin N, φ l (n + 1) q.state q.goal (q.action l) else 0) = _
    rw [hlast]
  let e : (j : G.S (n + 1)) × (Fin N → ℚ) × G.JointAction (n + 1) j ≃ G.StagePoint (n + 1) :=
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, invFun := fun q ↦ ⟨q.state, q.goal, q.action⟩,
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsum_step : ∀ j : G.S (n + 1),
      (∑' p : (Fin N → ℚ) × G.JointAction (n + 1) j,
        G.stepPMF π n x ⟨j, p.1, p.2⟩ *
          Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j, p.1, p.2⟩) (G.goalReachedEvent k n lam)) =
      G.trans n i.1 a j * ∑ b : G.JointAction (n + 1) j,
        (∏ l : Fin N, φ l (n + 1) j lam' (b l)) *
          Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j, lam', b⟩) (G.goalReachedEvent k n lam) := by
    intro j
    rw [tsum_prod', tsum_eq_single lam']
    · rw [tsum_fintype, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hstep_eq, ite_eq_left rfl]; dsimp only; rw [mul_assoc]
    · intro g hg; refine tsum_eq_zero_iff.2 fun b ↦ ?_
      rw [hstep_eq, ite_eq_right_iff.2 fun h1 ↦ absurd h1 hg, zero_mul]
  rw [← e.tsum_eq, tsum_sigma'] at hck
  dsimp [e] at hck; simp_rw [hsum_step] at hck
  rw [← (Equiv.sumCompl fun j : G.S (n + 1) ↦ j.1 ∈ G.D).tsum_eq,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hck
  have hD_part : (∑' j : {j : G.S (n + 1) // j.1 ∈ G.D},
      G.trans n i.1 a j.1 * ∑ b : G.JointAction (n + 1) j.1,
        (∏ l : Fin N, φ l (n + 1) j.1 lam' (b l)) *
          Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j.1, lam', b⟩) (G.goalReachedEvent k n lam)) =
      if lam k ≤ G.reward n k i.1 a then
        ∑' j : {j : G.S (n + 1) // j.1 ∈ G.D}, G.trans n i.1 a j.1 else 0 := by
    simp_rw [show ∀ (j : {j : G.S (n + 1) // j.1 ∈ G.D}) (b : G.JointAction (n + 1) j.1),
        Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j.1, lam', b⟩) (G.goalReachedEvent k n lam) =
          if lam k ≤ G.reward n k i.1 a then 1 else 0
      from fun j b ↦ hcaseD j.1 b j.2, ← Finset.sum_mul, G.sum_prodPMF_eq_one]
    split_ifs <;> simp
  have hND_part : (∑' j : {j : G.S (n + 1) // ¬ j.1 ∈ G.D},
      G.trans n i.1 a j.1 * ∑ b : G.JointAction (n + 1) j.1,
        (∏ l : Fin N, φ l (n + 1) j.1 lam' (b l)) *
          Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j.1, lam', b⟩) (G.goalReachedEvent k n lam)) =
      ∑' j : G.OutsideD (n + 1), G.trans n i.1 a j.1 *
        G.markovStartMeasure (n + 1) j.1 lam' φ (G.goalReachedEvent k (n + 1) lam') := by
    refine tsum_congr fun j ↦ ?_; congr 1
    rw [G.markovStartMeasure_apply_eq (n + 1) j.1 lam' φ
      (G.measurableSet_goalReachedEvent k (n + 1) lam')]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hcaseND j.1 b j.2]
  have hck' : Kernel.traj (G.stepKernel π) n x (G.goalReachedEvent k n lam) =
      (∑' j : {j : G.S (n + 1) // j.1 ∈ G.D}, G.trans n i.1 a j.1 *
        ∑ b : G.JointAction (n + 1) j.1, (∏ l : Fin N, φ l (n + 1) j.1 lam' (b l)) *
          Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j.1, lam', b⟩) (G.goalReachedEvent k n lam)) +
      (∑' j : {j : G.S (n + 1) // ¬ j.1 ∈ G.D}, G.trans n i.1 a j.1 *
        ∑ b : G.JointAction (n + 1) j.1, (∏ l : Fin N, φ l (n + 1) j.1 lam' (b l)) *
          Kernel.traj (G.stepKernel π) (n + 1) (f ⟨j.1, lam', b⟩)
            (G.goalReachedEvent k n lam)) := hck
  rw [hck', hD_part, hND_part, ENNReal.toReal_add]
  · rw [G.stageActionOp_def]; congr 1
    · split_ifs
      · rw [ENNReal.tsum_toReal_eq fun _ ↦ PMF.apply_ne_top _ _, G.targetTransProb_def]
        exact tsum_subtype {j : G.S (n + 1) | j.1 ∈ G.D} fun j ↦ (G.trans n i.1 a j).toReal
      · simp
    · rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (measure_ne_top _ _)]
      exact tsum_congr fun j ↦ by rw [ENNReal.toReal_mul, mul_comm]; rfl
  · split_ifs
    · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc ∑' j : {j : G.S (n + 1) // j.1 ∈ G.D}, G.trans n i.1 a j.1
        _ = ∑' j : G.S (n + 1), {j : G.S (n + 1) | j.1 ∈ G.D}.indicator
              (fun q ↦ G.trans n i.1 a q) j :=
            tsum_subtype {j : G.S (n + 1) | j.1 ∈ G.D} (fun q ↦ G.trans n i.1 a q)
        _ ≤ ∑' j : G.S (n + 1), G.trans n i.1 a j :=
            CompleteLattice.summable.tsum_le_tsum (fun j ↦ by
              by_cases hj : j.1 ∈ G.D <;> simp [hj]) CompleteLattice.summable
        _ = 1 := (G.trans n i.1 a).tsum_coe
    · exact ENNReal.zero_ne_top
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' j : G.OutsideD (n + 1), G.trans n i.1 a j.1 *
          G.markovStartMeasure (n + 1) j.1 lam' φ (G.goalReachedEvent k (n + 1) lam')
      _ ≤ ∑' j : G.OutsideD (n + 1), G.trans n i.1 a j.1 * 1 :=
          CompleteLattice.summable.tsum_le_tsum
            (fun j ↦ mul_le_mul_of_nonneg_left prob_le_one zero_le) CompleteLattice.summable
      _ = ∑' j : G.S (n + 1), {j : G.S (n + 1) | j.1 ∉ G.D}.indicator
            (fun q ↦ G.trans n i.1 a q) j := by
          simp_rw [mul_one]
          exact tsum_subtype {j : G.S (n + 1) | j.1 ∉ G.D} (fun q ↦ G.trans n i.1 a q)
      _ ≤ ∑' j : G.S (n + 1), G.trans n i.1 a j :=
          CompleteLattice.summable.tsum_le_tsum (fun j ↦ by
            by_cases hj : j.1 ∉ G.D <;> simp [hj]) CompleteLattice.summable
      _ = 1 := (G.trans n i.1 a).tsum_coe

/-- **Comparison Theorem (Bellman equation for Markov continuation values)**: unconditionally for
every game, player $k$, stage $n \ge 0$, state $i \in S_n \setminus D$, goal $\bm{\lambda}$, and
Markov multipolicy $\bm{\phi}$,
$$F_n^k(i, \bm{\lambda}, \bm{\phi}) =
  T_{n,k}^{\bm{\phi}_n(\cdot \mid i, \bm{\lambda})} F_{n+1}^k(i, \bm{\lambda}, \bm{\phi}).$$ -/
theorem markovValue_bellman_eq [Countable State] (k : Fin N) (n : ℕ) (i : G.OutsideD n)
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    G.markovValue k n i.1 lam φ =
      G.stageMixedOp n k (fun j g ↦ G.markovValue k (n + 1) j.1 g φ) i
        (fun l ↦ φ l n i.1 lam) lam := by
  rw [G.markovValue_def, Measure.real,
    G.markovStartMeasure_apply_eq n i.1 lam φ (G.measurableSet_goalReachedEvent k n lam),
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top
      (ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _) (measure_ne_top _ _),
    G.stageMixedOp_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod, G.traj_goalReachedEvent_step_eq, mul_comm]

/-- **Comparison Theorem (uniqueness on reachable states)**: under Assumption A, any solution
sequence $u_n \in \mathscr{U}_n^k$ of the Markov Bellman equation agrees with
$F_n^k(i, \bm{\lambda}, \bm{\phi})$ at every reachable state $i \in S_n \setminus D$. -/
theorem eq_markovValue_of_bellman_of_isReachableState [Countable State] (hA : G.AssumptionA)
    (k : Fin N) (φ : G.MarkovMultipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (heq : ∀ n (i : G.OutsideD n) lam,
      u n i lam = G.stageMixedOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam)
    (n : ℕ) (i : G.OutsideD n) (hreach : G.IsReachableState n i.1) (lam : Fin N → ℚ) :
    u n i lam = G.markovValue k n i.1 lam φ :=
  le_antisymm
    (G.comparison_markov_le_of_isReachableState hA k φ u hu (fun m j g ↦ (heq m j g).le) n i
      hreach lam)
    (G.comparison_markov_ge_of_isReachableState hA k φ u hu (fun m j g ↦ (heq m j g).ge) n i
      hreach lam)

/-- **Comparison Theorem (uniqueness on all states)**: under `AssumptionATraj`, $\{F_n^k(\cdot,
\cdot, \bm{\phi}), n \ge 0\}$ is the unique solution in $\{\mathscr{U}_n^k, n \ge 0\}$ of the
Markov Bellman equations. -/
theorem eq_markovValue_of_bellman [Countable State] (hAT : G.AssumptionATraj)
    (k : Fin N) (φ : G.MarkovMultipolicy) (u : ∀ n, G.OutsideD n → (Fin N → ℚ) → ℝ)
    (hu : ∀ n, u n ∈ G.criterionSet k n)
    (heq : ∀ n (i : G.OutsideD n) lam,
      u n i lam = G.stageMixedOp n k (u (n + 1)) i (fun l ↦ φ l n i.1 lam) lam)
    (n : ℕ) (i : G.OutsideD n) (lam : Fin N → ℚ) :
    u n i lam = G.markovValue k n i.1 lam φ :=
  le_antisymm
    (G.comparison_markov_le hAT k φ u hu (fun m j g ↦ (heq m j g).le) n i lam)
    (G.comparison_markov_ge hAT k φ u hu (fun m j g ↦ (heq m j g).ge) n i lam)

end ComparisonTheorem

end NonstationaryMarkovGame

end Papers.arxiv_2505_10126
