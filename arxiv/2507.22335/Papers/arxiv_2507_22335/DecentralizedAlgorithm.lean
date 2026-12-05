module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia,
   "Team Variance Optimization of n-Player Stochastic Games with Separately Controlled Chains",
   arXiv:2507.22335 (v1, 2025-07-30), https://arxiv.org/abs/2507.22335v1.
   Original paper copyright (c) 2025 Li Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2507_22335.VarianceDerivative

/-!
# Decentralized Policy Iteration Algorithm and Fixed-Point Characterization

Algorithm 1, strict per-iteration team-variance reduction, finite-step
termination, fixed-point optimality characterization, directional derivative
nonnegativity, and zero-derivative vs. strict-ascent direction partition for Li Xia's preprint
*Team Variance Optimization of $n$-Player Stochastic Games
with Separately Controlled Chains* (`arXiv:2507.22335v1`), proved under standard Lean axioms:

1. **Algorithm 1**: local action objective `algoActionObj`, general
   tie-breaking step relation `IsAlgoOneStep` and trajectory predicate `IsAlgoOneTrajectory`, plus
   the canonical executable update `algoOneStep` and iterate sequence `algoIter`.
2. **Strict descent and finite-step termination**: nonpositivity and strict negativity of
   `teamDetAdvantage` on non-stationary steps, strict reduction of `teamVar` and
   `jointTeamHistoryVar`, and finite-step convergence `exists_stop_of_isAlgoOneTrajectory` (with
   explicit `< Fintype.card` bound `exists_stop_lt_card_of_isAlgoOneTrajectory`).
3. **Fixed-point optimality and perturbation partition**: equivalence between Algorithm 1 fixed
points and `\label{eq29}`,
   nonnegativity of directional derivatives, and partition of
   $\mathcal{U}^{\mathrm{SD}}$ into `stationaryPerturbationSet` and its strict-ascent complement.

## Main declarations

* `algoActionObj`, `teamDetAdvantage_eq_algoActionObj_sub`, `IsAlgoOneStep`,
  `eq_of_isAlgoOneStep_self`, `algoOneStep`, `isAlgoOneStep_algoOneStep`,
  `algoOneStep_eq_self_iff`, `IsAlgoOneTrajectory`, `algoIter`, `isAlgoOneTrajectory_algoIter`,
  `eq_of_ge_stop_of_isAlgoOneTrajectory`.
* `teamDetAdvantage_nonpos_of_isAlgoOneStep`, `exists_teamDetAdvantage_neg_of_isAlgoOneStep_ne`,
  `teamVar_le_of_isAlgoOneStep`, `teamVar_lt_of_isAlgoOneStep_ne`,
  `jointTeamHistoryVar_lt_of_isAlgoOneStep_ne`, `exists_stop_of_isAlgoOneTrajectory`,
  `exists_stop_lt_card_of_isAlgoOneTrajectory`.
* `isAlgoOneStep_self_iff_teamDetAdvantage_nonneg`, `isAlgoOneStep_self_iff_necessary_condition`,
  `derivWithin_mixedTeamVar_zero_nonneg`, `stationaryPerturbationSet`,
  `self_mem_stationaryPerturbationSet`, `compl_stationaryPerturbationSet_eq`,
  `mem_stationaryPerturbationSet_iff_teamDetAdvantage_eq_zero`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`),
Section `\label{section_result}` (lines 804–941):
* Algorithm 1 and `\label{eq_policyimprov}` (lines 818–862): `algoActionObj`, `IsAlgoOneStep`,
  `algoOneStep`, `IsAlgoOneTrajectory`, `algoIter`.
* Theorem 5 finite-iteration stopping step (lines 869–905): `teamVar_lt_of_isAlgoOneStep_ne`,
  `exists_stop_of_isAlgoOneTrajectory`, `exists_stop_lt_card_of_isAlgoOneTrajectory`.
* `\label{eq29}`, `\label{eq31}` (lines 906–941):
  `isAlgoOneStep_self_iff_necessary_condition`, `derivWithin_mixedTeamVar_zero_nonneg`,
  `stationaryPerturbationSet`, `compl_stationaryPerturbationSet_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22335

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

/-! ### 1. Algorithm 1 Local Policy Improvement and Iteration Trajectories -/

section AlgorithmOneDefs

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- Player `i`'s local policy-improvement action objective
$(r_i(s, a) - \mu^d)^2 + \sum_{s' \in S_i} P_i(s, a, s') g_i^{d_i}(s')$ in Algorithm 1. -/
noncomputable def algoActionObj {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) (s : S i) (a : A i) : ℝ :=
  (r i s a - teamMean r hPd) ^ 2 + ∑ s' : S i, P i s a s' * teamPlayerPotential r hPd i s'

lemma algoActionObj_def {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) (s : S i) (a : A i) :
    algoActionObj r hPd i s a =
      (r i s a - teamMean r hPd) ^ 2 +
        ∑ s' : S i, P i s a s' * teamPlayerPotential r hPd i s' := by rfl

@[simp, grind =]
lemma algoActionObj_apply {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) (s : S i) (a : A i) :
    algoActionObj r hPd i s a =
      (r i s a - teamMean r hPd) ^ 2 +
        ∑ s' : S i, P i s a s' * teamPlayerPotential r hPd i s' := by rfl

/-- Exact identification `teamDetAdvantage r hPd i dᵢ' s =
algoActionObj r hPd i s (dᵢ' s) - algoActionObj r hPd i s (d i s)`. -/
theorem teamDetAdvantage_eq_algoActionObj_sub {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) (dᵢ' : S i → A i) (s : S i) :
    teamDetAdvantage r hPd i dᵢ' s =
      algoActionObj r hPd i s (dᵢ' s) - algoActionObj r hPd i s (d i s) := by
  rw [teamDetAdvantage_apply, Matrix.sub_mulVec, Pi.sub_apply,
    mulVec_deterministicPolicyMatrix_apply, mulVec_deterministicPolicyMatrix_apply,
    algoActionObj_apply, algoActionObj_apply]
  ring

/-- **Algorithm 1 one-step policy improvement relation:** `d'` is a
valid decentralized update of `d` if every `d' i s` minimizes `algoActionObj` over `A i`, retaining
`d' i s = d i s` whenever `d i s` already attains that minimum (oscillation-free tie breaking). -/
def IsAlgoOneStep {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i) : Prop :=
  (∀ (i : ι) (s : S i) (a : A i),
    algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s (d' i s) ≤
      algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s a) ∧
  (∀ (i : ι) (s : S i),
    (∀ a : A i,
      algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s (d i s) ≤
        algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s a) →
    d' i s = d i s)

lemma isAlgoOneStep_def {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i) :
    IsAlgoOneStep hU r d d' =
      ((∀ (i : ι) (s : S i) (a : A i),
        algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s (d' i s) ≤
          algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s a) ∧
      (∀ (i : ι) (s : S i),
        (∀ a : A i,
          algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s (d i s) ≤
            algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s a) →
        d' i s = d i s)) := by rfl

@[simp, grind =]
lemma isAlgoOneStep_iff {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i) :
    IsAlgoOneStep hU r d d' ↔
      (∀ (i : ι) (s : S i) (a : A i),
        algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s (d' i s) ≤
          algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s a) ∧
      (∀ (i : ι) (s : S i),
        (∀ a : A i,
          algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s (d i s) ≤
            algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s a) →
        d' i s = d i s) := Iff.rfl

/-- At a fixed point `IsAlgoOneStep hU r d d`, oscillation-free tie breaking uniquely forces any
valid update `d'` to equal `d`. -/
theorem eq_of_isAlgoOneStep_self {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) {d d' : ∀ i, S i → A i}
    (hd : IsAlgoOneStep hU r d d) (hd' : IsAlgoOneStep hU r d d') : d' = d :=
  funext fun i ↦ funext fun s ↦ hd'.2 i s (hd.1 i s)

/-- Canonical executable one-step operator for Algorithm 1, preserving
`d i s` whenever optimal and otherwise selecting an `inf'`-attaining action in `A i`. -/
noncomputable def algoOneStep [∀ i, Nonempty (A i)] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    (d : ∀ i, S i → A i) (i : ι) (s : S i) : A i :=
  @ite _ (∀ a : A i,
      algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s (d i s) ≤
        algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s a)
    (Classical.propDecidable _)
    (d i s)
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s)).choose

/-- `algoOneStep hU r d` satisfies `IsAlgoOneStep hU r d (algoOneStep hU r d)`. -/
theorem isAlgoOneStep_algoOneStep [∀ i, Nonempty (A i)] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) :
    IsAlgoOneStep hU r d (algoOneStep hU r d) := by
  classical
  refine ⟨fun i s a ↦ ?_, fun i s hopt ↦ ?_⟩
  · dsimp only [algoOneStep]
    split_ifs with h
    · exact h a
    · exact (Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i s)).choose_spec.2
        |>.symm.trans_le (Finset.inf'_le _ (Finset.mem_univ a))
  · dsimp only [algoOneStep]
    split_ifs
    rfl

/-- `algoOneStep hU r d = d` iff `d` is a fixed point of `IsAlgoOneStep`. -/
theorem algoOneStep_eq_self_iff [∀ i, Nonempty (A i)] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) :
    algoOneStep hU r d = d ↔ IsAlgoOneStep hU r d d :=
  ⟨fun h ↦ by
    have hstep := isAlgoOneStep_algoOneStep hU r d
    rwa [h] at hstep,
   fun hd ↦ eq_of_isAlgoOneStep_self hU r hd (isAlgoOneStep_algoOneStep hU r d)⟩

/-- A sequence `u : ℕ → ∀ i, S i → A i` is a valid **Algorithm 1 trajectory** if every step
`u l → u (l + 1)` satisfies `IsAlgoOneStep hU r (u l) (u (l + 1))`. -/
def IsAlgoOneTrajectory {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (u : ℕ → ∀ i, S i → A i) : Prop :=
  ∀ l : ℕ, IsAlgoOneStep hU r (u l) (u (l + 1))

lemma isAlgoOneTrajectory_def {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (u : ℕ → ∀ i, S i → A i) :
    IsAlgoOneTrajectory hU r u = ∀ l : ℕ, IsAlgoOneStep hU r (u l) (u (l + 1)) := by rfl

/-- Canonical Algorithm 1 iteration sequence $u^{(l)}$ starting from `d₀`. -/
noncomputable def algoIter [∀ i, Nonempty (A i)] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    (d₀ : ∀ i, S i → A i) : ℕ → ∀ i, S i → A i
  | 0 => d₀
  | l + 1 => algoOneStep hU r (algoIter hU r d₀ l)

@[simp]
lemma algoIter_zero [∀ i, Nonempty (A i)] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d₀ : ∀ i, S i → A i) :
    algoIter hU r d₀ 0 = d₀ := by rfl

@[simp]
lemma algoIter_succ [∀ i, Nonempty (A i)] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d₀ : ∀ i, S i → A i) (l : ℕ) :
    algoIter hU r d₀ (l + 1) = algoOneStep hU r (algoIter hU r d₀ l) := by rfl

/-- `algoIter hU r d₀` is a valid Algorithm 1 trajectory for every initial profile `d₀`. -/
theorem isAlgoOneTrajectory_algoIter [∀ i, Nonempty (A i)] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d₀ : ∀ i, S i → A i) :
    IsAlgoOneTrajectory hU r (algoIter hU r d₀) :=
  fun l ↦ isAlgoOneStep_algoOneStep hU r (algoIter hU r d₀ l)

/-- Stopping rule absorption: once `u (L + 1) = u L` on an Algorithm 1 trajectory, `u m = u L` for
all `m ≥ L`. -/
theorem eq_of_ge_stop_of_isAlgoOneTrajectory {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {u : ℕ → ∀ i, S i → A i} (hu : IsAlgoOneTrajectory hU r u)
    {L : ℕ} (hstop : u (L + 1) = u L) :
    ∀ m : ℕ, L ≤ m → u m = u L := by
  have hfix : IsAlgoOneStep hU r (u L) (u L) := by
    have hL := hu L
    rwa [hstop] at hL
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : IsAlgoOneStep hU r (u (L + k)) (u (L + k + 1)) := hu (L + k)
    rw [ih] at hstep
    exact eq_of_isAlgoOneStep_self hU r hfix hstep

end AlgorithmOneDefs

/-! ### 2. Strict Per-Step Descent and Finite-Iteration Termination -/

section FiniteConvergence

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- Every Algorithm 1 step achieves `teamDetAdvantage ≤ 0` elementwise. -/
theorem teamDetAdvantage_nonpos_of_isAlgoOneStep {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {d d' : ∀ i, S i → A i} (hstep : IsAlgoOneStep hU r d d') (i : ι) (s : S i) :
    teamDetAdvantage r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i (d' i) s ≤ 0 := by
  rw [teamDetAdvantage_eq_algoActionObj_sub]
  linarith [hstep.1 i s (d i s)]

/-- Every non-stationary Algorithm 1 step (`d' ≠ d`) achieves `teamDetAdvantage < 0` at some
`(i₀, s₀)`. -/
theorem exists_teamDetAdvantage_neg_of_isAlgoOneStep_ne {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {d d' : ∀ i, S i → A i} (hstep : IsAlgoOneStep hU r d d') (hne : d' ≠ d) :
    ∃ (i₀ : ι) (s₀ : S i₀),
      teamDetAdvantage r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i₀ (d' i₀) s₀ < 0 := by
  have hex : ∃ (i₀ : ι) (s₀ : S i₀), d' i₀ s₀ ≠ d i₀ s₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i ↦ funext fun s ↦ hall i s)
  obtain ⟨i₀, s₀, hne_is⟩ := hex
  have hnot_opt : ¬ ∀ a : A i₀,
      algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i₀ s₀ (d i₀ s₀) ≤
        algoActionObj r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i₀ s₀ a :=
    fun hopt ↦ hne_is (hstep.2 i₀ s₀ hopt)
  push Not at hnot_opt
  obtain ⟨a₀, ha₀⟩ := hnot_opt
  refine ⟨i₀, s₀, ?_⟩
  rw [teamDetAdvantage_eq_algoActionObj_sub]
  linarith [hstep.1 i₀ s₀ a₀]

/-- Weak team-variance monotonicity across every Algorithm 1 step. -/
theorem teamVar_le_of_isAlgoOneStep {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {d d' : ∀ i, S i → A i} (hstep : IsAlgoOneStep hU r d d') :
    teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d' i)) ≤
      teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i)) :=
  teamVar_le_of_elementwise_nonpos hU r (teamDetAdvantage_nonpos_of_isAlgoOneStep hU r hstep)

/-- **Strict team-variance reduction per non-stationary step of Algorithm 1:** in finite ergodic
MDPs, whenever `d' ≠ d` satisfies `IsAlgoOneStep`, `teamVar` strictly decreases. -/
theorem teamVar_lt_of_isAlgoOneStep_ne [∀ i, Nonempty (S i)] {P : ∀ i, S i → A i → S i → ℝ}
    (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {d d' : ∀ i, S i → A i}
    (hstep : IsAlgoOneStep (fun j ↦ (hE j).isUnichainMDP) r d d') (hne : d' ≠ d) :
    teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (d' i)) <
      teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (d i)) :=
  teamVar_lt_of_elementwise_neg hE r
    (teamDetAdvantage_nonpos_of_isAlgoOneStep (fun j ↦ (hE j).isUnichainMDP) r hstep)
    (exists_teamDetAdvantage_neg_of_isAlgoOneStep_ne (fun j ↦ (hE j).isUnichainMDP) r hstep hne)

/-- Coupled joint-chain strict descent of `jointTeamHistoryVar` across every non-stationary step of
Algorithm 1. -/
theorem jointTeamHistoryVar_lt_of_isAlgoOneStep_ne [DecidableEq ι] [∀ i, Nonempty (S i)]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) {d d' : ∀ i, S i → A i}
    (hstep : IsAlgoOneStep (fun j ↦ (hE j).isUnichainMDP) r d d') (hne : d' ≠ d) :
    jointTeamHistoryVar P r ν (fun i ↦ HistoryPolicy.ofDeterministic (d' i)) <
      jointTeamHistoryVar P r ν (fun i ↦ HistoryPolicy.ofDeterministic (d i)) := by
  have hP : ∀ i, IsMDPTransitionKernel (P i) := fun i ↦ (hE i).isMDPTransitionKernel
  have hνm : ∀ i, IsProbDist (marginalStateDist ν i) := fun i ↦ isProbDist_marginalStateDist hν i
  let hPd := fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (d i)
  let hPd' := fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (d' i)
  have hd : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i)
      (HistoryPolicy.ofDeterministic (d i)) :=
    fun i ↦ isConvergentHistoryPolicy_ofDeterministic (r i) (hνm i) (hPd i)
  have hd' : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i)
      (HistoryPolicy.ofDeterministic (d' i)) :=
    fun i ↦ isConvergentHistoryPolicy_ofDeterministic (r i) (hνm i) (hPd' i)
  rw [jointTeamHistoryVar_eq_teamHistoryVar hP hν hd',
    jointTeamHistoryVar_eq_teamHistoryVar hP hν hd,
    teamHistoryVar_ofDeterministic r hνm hPd', teamHistoryVar_ofDeterministic r hνm hPd]
  exact teamVar_lt_of_isAlgoOneStep_ne hE r hstep hne

/-- **Finite-step termination of Algorithm 1 (Theorem 5, Part 1):** every Algorithm 1 trajectory in
finite ergodic MDPs strictly decreases `teamVar` up to a finite stopping step `L`, at which it
reaches a fixed point `u L` and remains constant thereafter. -/
theorem exists_stop_of_isAlgoOneTrajectory [∀ i, Nonempty (S i)]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {u : ℕ → ∀ i, S i → A i}
    (hu : IsAlgoOneTrajectory (fun j ↦ (hE j).isUnichainMDP) r u) :
    ∃ L : ℕ,
      (∀ l < L,
        teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (u (l + 1) i)) <
          teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (u l i))) ∧
      (∀ m : ℕ, L ≤ m → u m = u L) ∧
      IsAlgoOneStep (fun j ↦ (hE j).isUnichainMDP) r (u L) (u L) := by
  let f : (∀ i, S i → A i) → ℝ := fun d ↦
    teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (d i))
  have hex : ∃ l : ℕ, u (l + 1) = u l := by
    by_contra hno
    push Not at hno
    have hanti : StrictAnti (fun l : ℕ ↦ f (u l)) :=
      strictAnti_nat_of_succ_lt fun l ↦ teamVar_lt_of_isAlgoOneStep_ne hE r (hu l) (hno l)
    have hinj : Function.Injective u := fun a b hab ↦
      hanti.injective (congrArg f hab)
    exact not_injective_infinite_finite u hinj
  classical
  let L := Nat.find hex
  have hL : u (L + 1) = u L := Nat.find_spec hex
  have hfix : IsAlgoOneStep (fun j ↦ (hE j).isUnichainMDP) r (u L) (u L) := by
    have hstep := hu L
    rwa [hL] at hstep
  refine ⟨L, fun l hl ↦ teamVar_lt_of_isAlgoOneStep_ne hE r (hu l) (Nat.find_min hex hl),
    eq_of_ge_stop_of_isAlgoOneTrajectory (fun j ↦ (hE j).isUnichainMDP) r hu hL, hfix⟩

/-- Explicit cardinality bound `L < Fintype.card (∀ i, S i → A i)` on the stopping iteration of
Algorithm 1. -/
theorem exists_stop_lt_card_of_isAlgoOneTrajectory [DecidableEq ι] [∀ i, Nonempty (S i)]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {u : ℕ → ∀ i, S i → A i}
    (hu : IsAlgoOneTrajectory (fun j ↦ (hE j).isUnichainMDP) r u) :
    ∃ L < Fintype.card (∀ i, S i → A i),
      (∀ l < L,
        teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (u (l + 1) i)) <
          teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (u l i))) ∧
      (∀ m : ℕ, L ≤ m → u m = u L) ∧
      IsAlgoOneStep (fun j ↦ (hE j).isUnichainMDP) r (u L) (u L) := by
  obtain ⟨L, hlt, habs, hfix⟩ := exists_stop_of_isAlgoOneTrajectory hE r hu
  let f : (∀ i, S i → A i) → ℝ := fun d ↦
    teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (d i))
  have hanti_on : ∀ ⦃a b : Fin (L + 1)⦄, a < b → f (u b.val) < f (u a.val) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    change a < b at hab
    obtain ⟨k, hk_pos, rfl⟩ : ∃ k > 0, b = a + k := ⟨b - a, Nat.sub_pos_of_lt hab, by omega⟩
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; exact hlt a (by omega)
      · exact (hlt (a + k) (by omega)).trans
          (ih (Nat.pos_of_ne_zero hk0) (by omega) (by omega))
  have hinj : Function.Injective (fun x : Fin (L + 1) ↦ u x.val) := by
    intro x y hxy
    have hfxy : f (u x.val) = f (u y.val) := congrArg f hxy
    rcases lt_trichotomy x y with h | rfl | h
    · exact ((hanti_on h).ne' hfxy).elim
    · rfl
    · exact ((hanti_on h).ne hfxy).elim
  have hcard : L + 1 ≤ Fintype.card (∀ i, S i → A i) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  exact ⟨L, by omega, hlt, habs, hfix⟩

end FiniteConvergence

/-! ### 3. Fixed-Point Characterization and Zero-Derivative Perturbation Set -/

section FixedPointProperties

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- `d` is a fixed point of Algorithm 1 iff `0 ≤ teamDetAdvantage` for every player, local rule,
and state. -/
theorem isAlgoOneStep_self_iff_teamDetAdvantage_nonneg {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) :
    IsAlgoOneStep hU r d d ↔
      ∀ (i : ι) (dᵢ' : S i → A i) (s : S i),
        0 ≤ teamDetAdvantage r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i dᵢ' s := by
  classical
  constructor
  · intro hd i dᵢ' s
    rw [teamDetAdvantage_eq_algoActionObj_sub]
    linarith [hd.1 i s (dᵢ' s)]
  · intro h
    refine ⟨fun i s a ↦ ?_, fun _ _ _ ↦ rfl⟩
    have hadv := h i (Function.update (d i) s a) s
    rw [teamDetAdvantage_eq_algoActionObj_sub, Function.update_self] at hadv
    linarith

/-- **Fixed-point necessary optimality condition:** `d` is a fixed point of
Algorithm 1 iff it satisfies the elementwise Bellman-type optimality inequality of Theorem 4. -/
theorem isAlgoOneStep_self_iff_necessary_condition {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) :
    IsAlgoOneStep hU r d d ↔
      ∀ (i : ι) (dᵢ' : S i → A i) (s : S i),
        (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i)) *ᵥ
            teamPlayerPotential r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i) s +
          (r i s (d i s) - teamMean r (fun j ↦ (hU j).isUnichain_deterministic (d j))) ^ 2 ≤
        (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ') *ᵥ
            teamPlayerPotential r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i) s +
          (r i s (dᵢ' s) - teamMean r (fun j ↦ (hU j).isUnichain_deterministic (d j))) ^ 2 := by
  rw [isAlgoOneStep_self_iff_teamDetAdvantage_nonneg]
  refine ⟨fun h i dᵢ' s ↦ ?_, fun h i dᵢ' s ↦ ?_⟩
  · have hadv := h i dᵢ' s
    simp only [teamDetAdvantage_apply, Matrix.sub_mulVec, Pi.sub_apply] at hadv
    linarith
  · have hineq := h i dᵢ' s
    simp only [teamDetAdvantage_apply, Matrix.sub_mulVec, Pi.sub_apply]
    linarith

/-- **Directional derivative nonnegativity at Algorithm 1 fixed points:**
$\left.\frac{\partial J^{\delta_d^{d'}}_\sigma}{\partial \delta}\right|_{\delta = 0} \ge 0$ for
every $d' \in \mathcal{U}^{\mathrm{SD}}$. -/
theorem derivWithin_mixedTeamVar_zero_nonneg {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {d : ∀ i, S i → A i} (hd : IsAlgoOneStep hU r d d) (d' : ∀ i, S i → A i) :
    0 ≤ derivWithin (mixedTeamVar hU r d d') (Set.Icc 0 1) 0 := by
  rw [derivWithin_mixedTeamVar_zero, teamVarDirectionalDeriv_def]
  have hnn := (isAlgoOneStep_self_iff_teamDetAdvantage_nonneg hU r d).mp hd
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg ((isProbDist_policyStationary ((hU i).isUnichain_deterministic (d i))).1 s)
      (hnn i (d' i) s)

/-- Zero-derivative perturbation set $\tilde{\mathcal{U}}_d^{\mathrm{SD}} :=
\{d' \in \mathcal{U}^{\mathrm{SD}} : \left.\frac{\partial J^{\delta_d^{d'}}_\sigma}{\partial\delta}
\right|_{\delta=0} = 0\}$. -/
def stationaryPerturbationSet {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    (d : ∀ i, S i → A i) : Set (∀ i, S i → A i) :=
  {d' | derivWithin (mixedTeamVar hU r d d') (Set.Icc 0 1) 0 = 0}

lemma stationaryPerturbationSet_def {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) :
    stationaryPerturbationSet hU r d =
      {d' | derivWithin (mixedTeamVar hU r d d') (Set.Icc 0 1) 0 = 0} := by rfl

@[simp, grind =]
lemma mem_stationaryPerturbationSet_iff {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i) :
    d' ∈ stationaryPerturbationSet hU r d ↔
      derivWithin (mixedTeamVar hU r d d') (Set.Icc 0 1) 0 = 0 := Iff.rfl

/-- `d` always belongs to `stationaryPerturbationSet hU r d`. -/
theorem self_mem_stationaryPerturbationSet {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) :
    d ∈ stationaryPerturbationSet hU r d := by
  rw [mem_stationaryPerturbationSet_iff, derivWithin_mixedTeamVar_zero,
    teamVarDirectionalDeriv_self]

/-- **Complement characterization (`\label{eq31}` complement, lines 937–941):** at any Algorithm 1
fixed point `d`, $\mathcal{U}^{\mathrm{SD}} \setminus \tilde{\mathcal{U}}_d^{\mathrm{SD}} =
\{d' : \left.\frac{\partial J^{\delta_d^{d'}}_\sigma}{\partial\delta}\right|_{\delta=0} > 0\}$. -/
theorem compl_stationaryPerturbationSet_eq {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {d : ∀ i, S i → A i} (hd : IsAlgoOneStep hU r d d) :
    (stationaryPerturbationSet hU r d)ᶜ =
      {d' | 0 < derivWithin (mixedTeamVar hU r d d') (Set.Icc 0 1) 0} := by
  ext d'
  simp only [Set.mem_compl_iff, mem_stationaryPerturbationSet_iff, Set.mem_ofPred]
  exact ⟨fun hne ↦ lt_of_le_of_ne (derivWithin_mixedTeamVar_zero_nonneg hU r hd d') (Ne.symm hne),
    ne_of_gt⟩

/-- In finite ergodic MDPs, at an Algorithm 1 fixed point `d`, `d' ∈ stationaryPerturbationSet` iff
`teamDetAdvantage = 0` at every `(i, s)`. -/
theorem mem_stationaryPerturbationSet_iff_teamDetAdvantage_eq_zero [∀ i, Nonempty (S i)]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {d : ∀ i, S i → A i}
    (hd : IsAlgoOneStep (fun j ↦ (hE j).isUnichainMDP) r d d) (d' : ∀ i, S i → A i) :
    d' ∈ stationaryPerturbationSet (fun j ↦ (hE j).isUnichainMDP) r d ↔
      ∀ (i : ι) (s : S i),
        teamDetAdvantage r
          (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) i (d' i) s = 0 := by
  let hU := fun j ↦ (hE j).isUnichainMDP
  let hPd := fun j ↦ (hU j).isUnichain_deterministic (d j)
  have hnn := (isAlgoOneStep_self_iff_teamDetAdvantage_nonneg hU r d).mp hd
  rw [mem_stationaryPerturbationSet_iff, derivWithin_mixedTeamVar_zero,
    teamVarDirectionalDeriv_def]
  constructor
  · intro h0 i s
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ((isProbDist_policyStationary (hPd j)).1 s') (hnn j (d' j) s')).mp h0
      i (Finset.mem_univ i)
    have hs := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
      mul_nonneg ((isProbDist_policyStationary (hPd i)).1 s') (hnn i (d' i) s')).mp hi
      s (Finset.mem_univ s)
    rcases mul_eq_zero.mp hs with hstat | hadv
    · exact (((hE i).policyStationary_deterministic_pos (d i) s).ne' hstat).elim
    · exact hadv
  · intro h0
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s _ ↦ by rw [h0 i s, mul_zero]

end FixedPointProperties

end Papers.arxiv_2507_22335
