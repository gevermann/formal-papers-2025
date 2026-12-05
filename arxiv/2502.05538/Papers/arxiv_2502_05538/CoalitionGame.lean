module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Qi, Haoxuan Liu, Theodoros A. Tsiftsis, Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou,
Shi Jin, and Qihui Wu, "Coalition Formation for Heterogeneous Federated Learning Enabled Channel
Estimation in RIS-assisted Cell-free MIMO", arXiv:2502.05538 (v1),
https://arxiv.org/abs/2502.05538. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2502_05538.DqnQmix

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FL User Coalition Formation Game, Altruistic Order, Potential Game, and Theorem 1

This module formalizes Sections III-D.3 and III-D.4 (Definition 1 and Theorem 1) and Appendix A
(Equations (15)–(23)) of Nan Qi, Haoxuan Liu, Theodoros A. Tsiftsis,
Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou, Shi Jin, and Qihui Wu,
*Coalition Formation for Heterogeneous Federated Learning Enabled Channel Estimation in
RIS-assisted Cell-free MIMO* (`arXiv:2502.05538v1`), connecting the altruistic coalition formation
game directly to the canonical `GameTheory` exact-potential and Nash-equilibrium framework.

## Main declarations

- **Coalition partitions and DQN action bridge (Section III-D.3, Eq. (15))**:
  `coalitionSet`, `disjoint_coalitionSet`, `sum_card_coalitionSet`, `dqnActionToCoalition`,
  `coalitionSet_dqnActionToCoalition_inl`, `coalitionSet_dqnActionToCoalition_inr`.
- **FL user coalition formation game & proportional payoff allocation (Section III-D.3,
  Eqs. (15)–(17))**:
  `FlCoalitionGame`, `coalitionUtility`, `coalitionUtility_nonneg`, `rawCoalitionUtility`,
  `totalUtility`, `totalUtility_eq_of_all_nonempty`, `userUtility`, `userUtility_nonneg`,
  `sum_userUtility_eq_coalitionUtility`.
- **Altruistic preference order & exact potential identity (Section III-D.4 & Appendix A,
  Definition 1, Eqs. (18)–(23))**:
  `altruisticCriterion`, `altruisticUtility`, `potentialFunction`, `moveCoalition`,
  `altruisticUtility_diff_eq_terms`, `unaffectedCoalitionsDiff_eq_zero`,
  `potentialFunction_moveCoalition_sub_eq_altruisticUtility_sub`,
  `altruisticCriterion_moveCoalition_iff_potentialFunction_lt`,
  `potentialFunction_eq_totalUtility`.
- **Canonical `GameTheory` exact potential, Nash equilibrium, FIP & Theorem 1**:
  `IsStableCoalitionStructure`, `isStableCoalitionStructure_iff_potential_local_max`,
  `altruisticPayoff`, `altruisticPayoff_moveCoalition_sub_eq_altruisticUtility_sub`,
  `isExactPotential_altruisticPayoff`, `isStableCoalitionStructure_iff_isNashEquilibrium`,
  `isStableCoalitionStructure_of_isMaxPotential`,
  `isStableCoalitionStructure_of_isMaxTotalUtility`,
  `exists_max_potential_and_stable`, `exists_stableCoalitionStructure`,
  `altruisticImprovementPath_length_le_pred`, `thm_one_stable_coalition_structure`.

## Source correspondence

- `single_col.tex` (`arXiv:2502.05538v1`):
  Section III-D.3 ($\mathcal{G} = \{\mathcal{K}, U(S), S\}$, $U(S_j)$, $u(a_{j,p})$,
  Equations (15)–(17), lines 457–477), Section III-D.4 (Definition 1, Equation (18), and
  Theorem 1, lines 478–501), and Appendix A (Equations (19)–(23), `\label{proof}`, `\label{eqp}`,
  lines 693–746).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_05538

open scoped BigOperators

/-! ### 1. Coalition Partitions and DQN Action Bridge (Section III-D.3, Equation (15)) -/

/-- Coalition member set $S_j(c) = \{k \in \mathcal{K} : c(k) = j\}$ formed under coalition
assignment $c : K \to C$ (Section III-D.3, Equation (15)). -/
def coalitionSet {K C : Type*} [Fintype K] [DecidableEq C] (c : K → C) (j : C) : Finset K :=
  Finset.univ.filter (fun k ↦ c k = j)

/-- Definitional expansion of `coalitionSet`. -/
lemma coalitionSet_def {K C : Type*} [Fintype K] [DecidableEq C] (c : K → C) (j : C) :
    coalitionSet c j = Finset.univ.filter (fun k ↦ c k = j) := by rfl

/-- Membership characterization for `coalitionSet`. -/
@[simp, grind =]
lemma mem_coalitionSet {K C : Type*} [Fintype K] [DecidableEq C]
    (c : K → C) (j : C) (k : K) :
    k ∈ coalitionSet c j ↔ c k = j := by
  simp [coalitionSet]

/-- Distinct coalitions $S_{j_1}(c)$ and $S_{j_2}(c)$ ($j_1 \ne j_2$) in a coalition structure are
disjoint. -/
theorem disjoint_coalitionSet {K C : Type*} [Fintype K] [DecidableEq C]
    (c : K → C) {j₁ j₂ : C} (hne : j₁ ≠ j₂) :
    Disjoint (coalitionSet c j₁) (coalitionSet c j₂) := by
  rw [coalitionSet_def, coalitionSet_def, Finset.disjoint_filter]
  intro k _ hk1 hk2
  exact hne (hk1.symm.trans hk2)

/-- The coalitions $\{S_j(c)\}_{j \in C}$ partition the entire UE set $\mathcal{K}$:
$\sum_{j \in C} |S_j(c)| = |\mathcal{K}|$. -/
theorem sum_card_coalitionSet {K C : Type*} [Fintype K] [Fintype C] [DecidableEq C]
    (c : K → C) :
    ∑ j : C, (coalitionSet c j).card = Fintype.card K := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1
    ext k
    simp
  · intro j₁ _ j₂ _ hne
    exact disjoint_coalitionSet c hne

/-- Embeds a Section III-D.1 DQN coalition choice vector $C : K \to \mathrm{Fin}(J + 1)$ into a
Section III-D.3 coalition assignment $K \to \mathrm{Fin}\,J \oplus K$, mapping standalone users
($C(k) = 0$) to singleton coalitions `Sum.inr k` and active choices $j + 1$ to `Sum.inl j`. -/
def dqnActionToCoalition {K : Type*} {J : ℕ} (C : K → Fin (J + 1)) (k : K) : Fin J ⊕ K :=
  Fin.cases (Sum.inr k) Sum.inl (C k)

/-- Definitional expansion of `dqnActionToCoalition`. -/
lemma dqnActionToCoalition_def {K : Type*} {J : ℕ} (C : K → Fin (J + 1)) :
    dqnActionToCoalition C = fun k ↦ Fin.cases (Sum.inr k) Sum.inl (C k) := by rfl

/-- Evaluation of `dqnActionToCoalition` at a standalone user ($C(k) = 0$). -/
@[simp]
lemma dqnActionToCoalition_of_eq_zero {K : Type*} {J : ℕ}
    {C : K → Fin (J + 1)} {k : K} (h : C k = 0) :
    dqnActionToCoalition C k = Sum.inr k := by
  rw [dqnActionToCoalition, h]
  rfl

/-- Evaluation of `dqnActionToCoalition` at a user choosing active coalition $j$ ($C(k) = j+1$). -/
@[simp]
lemma dqnActionToCoalition_of_eq_succ {K : Type*} {J : ℕ}
    {C : K → Fin (J + 1)} {k : K} {j : Fin J} (h : C k = j.succ) :
    dqnActionToCoalition C k = Sum.inl j := by
  rw [dqnActionToCoalition, h]
  rfl

/-- Under `dqnActionToCoalition`, each active coalition index `Sum.inl j` recovers the exact
Section III-D.1 member set `dqnCoalitionMembers C j`. -/
theorem coalitionSet_dqnActionToCoalition_inl {K : Type*} [Fintype K] [DecidableEq K] {J : ℕ}
    (C : K → Fin (J + 1)) (j : Fin J) :
    coalitionSet (dqnActionToCoalition C) (Sum.inl j) = dqnCoalitionMembers C j := by
  ext k
  simp only [mem_coalitionSet, mem_dqnCoalitionMembers, dqnActionToCoalition]
  cases h : C k using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero j).symm]
  | succ i => simp

/-- Under `dqnActionToCoalition`, each standalone slot `Sum.inr k` contains `{k}` if UE $k$ chose
standalone training ($C(k) = 0$) and is empty otherwise. -/
theorem coalitionSet_dqnActionToCoalition_inr {K : Type*} [Fintype K] [DecidableEq K] {J : ℕ}
    (C : K → Fin (J + 1)) (k : K) :
    coalitionSet (dqnActionToCoalition C) (Sum.inr k) = if C k = 0 then {k} else ∅ := by
  ext x
  simp only [mem_coalitionSet, dqnActionToCoalition]
  cases h : C x using Fin.cases with
  | zero =>
    by_cases hxk : x = k
    · subst hxk
      simp [h]
    · split_ifs <;> simp [hxk]
  | succ i =>
    by_cases hxk : x = k
    · subst hxk
      simp [h]
    · split_ifs <;> simp [hxk]

/-! ### 2. FL User Coalition Formation Game (Section III-D.3, Equations (15)–(17)) -/

noncomputable section

/-- Coalition formation game model $\mathcal{G} = \{\mathcal{K}, U(S), S\}$ for federated learning
channel estimation (Section III-D.3, Equations (15)–(17)). -/
@[ext]
structure FlCoalitionGame (K : Type*) where
  /-- Positive constant $A > 0$ ensuring non-negativity of coalition utilities. -/
  A : ℝ
  /-- Data volume $|a_{j,p}|$ contributed by each UE $p \in \mathcal{K}$. -/
  dataVol : K → ℝ
  /-- Normalized mean squared error (NMSE) $e_{j,p}$ for UE $p$ within coalition $S_j$. -/
  nmse : Finset K → K → ℝ

/-- Coalition utility $U(S_j) = A - \sum_{p \in S_j} e_{j,p}$ of a nonempty coalition $S_j$, and
$0$ for an empty coalition $S_j = \emptyset$ so that $U(S_j) = \sum_{p \in S_j} u(a_{j,p})$ on all
subsets $S_j \subseteq \mathcal{K}$ (Section III-D.3, Equation (16), and Appendix A,
Equation (20)). -/
def FlCoalitionGame.coalitionUtility {K : Type*} (G : FlCoalitionGame K) (S : Finset K) : ℝ :=
  if S.Nonempty then G.A - ∑ p ∈ S, G.nmse S p else 0

/-- Raw affine expression $A - \sum_{p \in S_j} e_{j,p}$ from Equation (16). -/
def FlCoalitionGame.rawCoalitionUtility {K : Type*} (G : FlCoalitionGame K) (S : Finset K) : ℝ :=
  G.A - ∑ p ∈ S, G.nmse S p

/-- Definitional expansion of `FlCoalitionGame.coalitionUtility`. -/
lemma FlCoalitionGame.coalitionUtility_def {K : Type*}
    (G : FlCoalitionGame K) (S : Finset K) :
    G.coalitionUtility S = if S.Nonempty then G.A - ∑ p ∈ S, G.nmse S p else 0 := by rfl

/-- Definitional expansion of `FlCoalitionGame.rawCoalitionUtility`. -/
lemma FlCoalitionGame.rawCoalitionUtility_def {K : Type*}
    (G : FlCoalitionGame K) (S : Finset K) :
    G.rawCoalitionUtility S = G.A - ∑ p ∈ S, G.nmse S p := by rfl

/-- The utility of the empty coalition is zero. -/
@[simp, grind =]
lemma FlCoalitionGame.coalitionUtility_empty {K : Type*} (G : FlCoalitionGame K) :
    G.coalitionUtility ∅ = 0 := by
  simp [FlCoalitionGame.coalitionUtility]

/-- On every nonempty coalition $S_j \ne \emptyset$, `coalitionUtility` is given by
$U(S_j) = A - \sum_{p \in S_j} e_{j,p}$ (Equation (16)). -/
lemma FlCoalitionGame.coalitionUtility_of_nonempty {K : Type*}
    (G : FlCoalitionGame K) {S : Finset K} (hS : S.Nonempty) :
    G.coalitionUtility S = G.A - ∑ p ∈ S, G.nmse S p := by
  simp [FlCoalitionGame.coalitionUtility, hS]

/-- On every nonempty coalition $S_j \ne \emptyset$, `coalitionUtility` and `rawCoalitionUtility`
coincide. -/
lemma FlCoalitionGame.coalitionUtility_eq_rawCoalitionUtility {K : Type*}
    (G : FlCoalitionGame K) {S : Finset K} (hS : S.Nonempty) :
    G.coalitionUtility S = G.rawCoalitionUtility S := by
  simp [FlCoalitionGame.coalitionUtility, FlCoalitionGame.rawCoalitionUtility, hS]

/-- Non-negativity of coalition utility $U(S_j) \ge 0$ when $A$ upper-bounds the coalition NMSE
sum $\sum_{p \in S_j} e_{j,p} \le A$ (Section III-D.3, Equation (16)). -/
theorem FlCoalitionGame.coalitionUtility_nonneg {K : Type*}
    (G : FlCoalitionGame K) (S : Finset K)
    (hnmse : ∑ p ∈ S, G.nmse S p ≤ G.A) :
    0 ≤ G.coalitionUtility S := by
  rw [FlCoalitionGame.coalitionUtility_def]
  split_ifs
  · exact sub_nonneg.mpr hnmse
  · exact le_rfl

/-- Aggregate utility of all coalitions in a coalition structure $S = \{S_1, \dots, S_J\}$
(Equation (16), Section III-D.3): $U = \sum_{S_j \in S} U(S_j)$. -/
def FlCoalitionGame.totalUtility {K C : Type*} [Fintype K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) : ℝ :=
  ∑ j : C, G.coalitionUtility (coalitionSet c j)

/-- Definitional expansion of `FlCoalitionGame.totalUtility`. -/
lemma FlCoalitionGame.totalUtility_def {K C : Type*} [Fintype K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) :
    G.totalUtility c = ∑ j : C, G.coalitionUtility (coalitionSet c j) := by rfl

/-- When all $J$ coalitions in the coalition structure $c$ are nonempty, the total network utility
is $U = J \cdot A - \sum_{j \in C} \sum_{p \in S_j} e_{j,p}$, so maximizing $U$ is equivalent to
minimizing the aggregate network channel estimation NMSE. -/
theorem FlCoalitionGame.totalUtility_eq_of_all_nonempty
    {K C : Type*} [Fintype K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C)
    (hne : ∀ j : C, (coalitionSet c j).Nonempty) :
    G.totalUtility c =
      (Fintype.card C : ℝ) * G.A -
        ∑ j : C, ∑ p ∈ coalitionSet c j, G.nmse (coalitionSet c j) p := by
  rw [FlCoalitionGame.totalUtility_def]
  simp_rw [G.coalitionUtility_of_nonempty (hne _)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Proportional payoff allocation (utility assigned to UE $p$ in coalition $S_j$, Equation (17),
Section III-D.3): $u(a_{j,p}) = \frac{|a_{j,p}|}{\sum_{q \in S_j} |a_{j,q}|} U(S_j)$. -/
def FlCoalitionGame.userUtility {K : Type*}
    (G : FlCoalitionGame K) (S : Finset K) (p : K) : ℝ :=
  (G.dataVol p / ∑ q ∈ S, G.dataVol q) * G.coalitionUtility S

/-- Definitional expansion of `FlCoalitionGame.userUtility`. -/
lemma FlCoalitionGame.userUtility_def {K : Type*}
    (G : FlCoalitionGame K) (S : Finset K) (p : K) :
    G.userUtility S p = (G.dataVol p / ∑ q ∈ S, G.dataVol q) * G.coalitionUtility S := by rfl

/-- Individual user utility in the empty coalition is zero. -/
@[simp, grind =]
lemma FlCoalitionGame.userUtility_empty {K : Type*} (G : FlCoalitionGame K) (p : K) :
    G.userUtility ∅ p = 0 := by
  simp [FlCoalitionGame.userUtility]

/-- Non-negativity of individual user utility $u(a_{j,p}) \ge 0$ under non-negative data volumes
$|a_{j,q}| \ge 0$ and $\sum_{q \in S_j} e_{j,q} \le A$ (Section III-D.3, Equations (16)–(17)). -/
theorem FlCoalitionGame.userUtility_nonneg {K : Type*}
    (G : FlCoalitionGame K) (S : Finset K) (p : K)
    (hvol : ∀ q : K, 0 ≤ G.dataVol q)
    (hnmse : ∑ q ∈ S, G.nmse S q ≤ G.A) :
    0 ≤ G.userUtility S p := by
  rw [FlCoalitionGame.userUtility_def]
  exact mul_nonneg (div_nonneg (hvol p) (Finset.sum_nonneg fun q _ ↦ hvol q))
    (G.coalitionUtility_nonneg S hnmse)

/-- **Budget-balance identity for Equation (17)**:
For any coalition $S \subseteq \mathcal{K}$ whose members contribute positive data volumes
$|a_{j,q}| > 0$, $\sum_{p \in S} u(a_{j,p}) = U(S)$. -/
@[simp]
theorem FlCoalitionGame.sum_userUtility_eq_coalitionUtility {K : Type*}
    (G : FlCoalitionGame K) (S : Finset K)
    (hvol : ∀ q ∈ S, 0 < G.dataVol q) :
    ∑ p ∈ S, G.userUtility S p = G.coalitionUtility S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp_rw [FlCoalitionGame.userUtility_def]
    rw [← Finset.sum_mul]
    have hsum_pos : 0 < ∑ q ∈ S, G.dataVol q := Finset.sum_pos hvol hne
    have hdiv : (∑ p ∈ S, G.dataVol p / ∑ q ∈ S, G.dataVol q) = 1 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hsum_pos.ne']
    rw [hdiv, one_mul]

/-! ### 3. Altruistic Preference Order and Potential Identity (Section III-D.4 & App. A) -/

/-- **Definition 1 (Altruistic Preference Criterion, Equation (18), Section III-D.4)**:
For UE $j \in \mathcal{K}$ and two coalitions $\mathcal{S}_1$ and $\mathcal{S}_2$,
$\mathcal{S}_1 \succ_j \mathcal{S}_2$ holds iff
$u_j(\mathcal{S}_1) + \sum_{k \in \mathcal{S}_1 \setminus \{j\}} u_k(\mathcal{S}_1) +
\sum_{k \in \mathcal{S}_2 \setminus \{j\}} u_k(\mathcal{S}_2 \setminus \{j\}) >
u_j(\mathcal{S}_2) + \sum_{k \in \mathcal{S}_1 \setminus \{j\}} u_k(\mathcal{S}_1 \setminus \{j\})
+ \sum_{k \in \mathcal{S}_2 \setminus \{j\}} u_k(\mathcal{S}_2)$. -/
def FlCoalitionGame.altruisticCriterion {K : Type*} [DecidableEq K]
    (G : FlCoalitionGame K) (j : K) (S₁ S₂ : Finset K) : Prop :=
  G.userUtility S₁ j +
      (∑ k ∈ S₁ \ {j}, G.userUtility S₁ k) +
      (∑ k ∈ S₂ \ {j}, G.userUtility (S₂ \ {j}) k) >
    G.userUtility S₂ j +
      (∑ k ∈ S₁ \ {j}, G.userUtility (S₁ \ {j}) k) +
      (∑ k ∈ S₂ \ {j}, G.userUtility S₂ k)

/-- Logical characterization of `FlCoalitionGame.altruisticCriterion`. -/
@[simp, grind =]
lemma FlCoalitionGame.altruisticCriterion_iff {K : Type*} [DecidableEq K]
    (G : FlCoalitionGame K) (j : K) (S₁ S₂ : Finset K) :
    G.altruisticCriterion j S₁ S₂ ↔
      G.userUtility S₁ j +
          (∑ k ∈ S₁ \ {j}, G.userUtility S₁ k) +
          (∑ k ∈ S₂ \ {j}, G.userUtility (S₂ \ {j}) k) >
        G.userUtility S₂ j +
          (∑ k ∈ S₁ \ {j}, G.userUtility (S₁ \ {j}) k) +
          (∑ k ∈ S₂ \ {j}, G.userUtility S₂ k) := by rfl

/-- Altruistic utility function of UE $j$ associated with its current coalition $S_m$ and a second
coalition $S_n$ (Appendix A, Equation (19)):
$U = u(a_{m,j}) + \sum_{i \in S_m \setminus \{j\}} u(a_{m,i}) + \sum_{i \in S_n} u(a_{n,i})$. -/
def FlCoalitionGame.altruisticUtility {K : Type*} [DecidableEq K]
    (G : FlCoalitionGame K) (j : K) (S_m S_n : Finset K) : ℝ :=
  G.userUtility S_m j +
    (∑ i ∈ S_m \ {j}, G.userUtility S_m i) +
    (∑ i ∈ S_n, G.userUtility S_n i)

/-- Definitional expansion of `FlCoalitionGame.altruisticUtility`. -/
lemma FlCoalitionGame.altruisticUtility_def {K : Type*} [DecidableEq K]
    (G : FlCoalitionGame K) (j : K) (S_m S_n : Finset K) :
    G.altruisticUtility j S_m S_n =
      G.userUtility S_m j +
        (∑ i ∈ S_m \ {j}, G.userUtility S_m i) +
        (∑ i ∈ S_n, G.userUtility S_n i) := by rfl

/-- When $j \in S$, the split sum $u_j(S) + \sum_{i \in S \setminus \{j\}} u_i(S)$ recombines into
$\sum_{i \in S} u_i(S)$. -/
lemma FlCoalitionGame.userUtility_add_sum_sdiff_singleton {K : Type*} [DecidableEq K]
    (G : FlCoalitionGame K) {j : K} {S : Finset K} (hj : j ∈ S) :
    G.userUtility S j + (∑ i ∈ S \ {j}, G.userUtility S i) =
      ∑ i ∈ S, G.userUtility S i := by
  have hins : insert j (S \ {j}) = S := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases hx : x = j
    · subst hx
      simp [hj]
    · simp [hx]
  rw [← Finset.sum_insert (by simp : j ∉ S \ {j}), hins]

/-- When $j \in S_m$, UE $j$'s altruistic utility in Equation (19) simplifies to
$\sum_{i \in S_m} u_i(S_m) + \sum_{i \in S_n} u_i(S_n)$. -/
lemma FlCoalitionGame.altruisticUtility_eq_sum_add_sum {K : Type*} [DecidableEq K]
    (G : FlCoalitionGame K) {j : K} {S_m : Finset K} (hj : j ∈ S_m) (S_n : Finset K) :
    G.altruisticUtility j S_m S_n =
      (∑ i ∈ S_m, G.userUtility S_m i) + (∑ i ∈ S_n, G.userUtility S_n i) := by
  rw [FlCoalitionGame.altruisticUtility_def, G.userUtility_add_sum_sdiff_singleton hj]

/-- **Appendix A Equation (21)**:
When UE $j$ unilaterally changes its coalition from $S_m$ to $S_n$ (forming $S_n'$ and leaving
$S_m'$), $U' - U$ decomposes into the three braced terms $\textcircled{1} + \textcircled{2} +
\textcircled{3}$. -/
theorem FlCoalitionGame.altruisticUtility_diff_eq_terms {K : Type*} [DecidableEq K]
    (G : FlCoalitionGame K) (j : K) (S_m S_n S_m' S_n' : Finset K) :
    G.altruisticUtility j S_n' S_m' - G.altruisticUtility j S_m S_n =
      (G.userUtility S_n' j - G.userUtility S_m j) +
        ((∑ i ∈ S_n' \ {j}, G.userUtility S_n' i) - (∑ i ∈ S_n, G.userUtility S_n i)) +
        ((∑ i ∈ S_m', G.userUtility S_m' i) - (∑ i ∈ S_m \ {j}, G.userUtility S_m i)) := by
  rw [FlCoalitionGame.altruisticUtility_def, FlCoalitionGame.altruisticUtility_def]
  ring

/-- Equivalence between Definition 1 (Equation (18)) and positive altruistic utility gain
$U' - U > 0$ (Equation (21)). -/
theorem FlCoalitionGame.altruisticCriterion_iff_altruisticUtility_sub_pos
    {K : Type*} [DecidableEq K]
    (G : FlCoalitionGame K) (j : K) (S₁ S₂ : Finset K) :
    G.altruisticCriterion j S₁ S₂ ↔
      0 < G.altruisticUtility j S₁ (S₂ \ {j}) - G.altruisticUtility j S₂ (S₁ \ {j}) := by
  rw [FlCoalitionGame.altruisticCriterion_iff,
    FlCoalitionGame.altruisticUtility_def, FlCoalitionGame.altruisticUtility_def]
  constructor <;> intro h <;> linarith

/-- Global potential function $\varphi(S)$ of the coalition formation game (Appendix A,
Equation (20)): $\varphi = \sum_{S_k \in S} \sum_{j \in S_k} u(a_{k,j})$. -/
def FlCoalitionGame.potentialFunction {K C : Type*} [Fintype K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) : ℝ :=
  ∑ k : C, ∑ j ∈ coalitionSet c k, G.userUtility (coalitionSet c k) j

/-- Definitional expansion of `FlCoalitionGame.potentialFunction`. -/
lemma FlCoalitionGame.potentialFunction_def {K C : Type*} [Fintype K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) :
    G.potentialFunction c =
      ∑ k : C, ∑ j ∈ coalitionSet c k, G.userUtility (coalitionSet c k) j := by rfl

/-- Under positive UE data volumes $|a_p| > 0$, the global potential function $\varphi(c)$ in
Equation (20) equals the total network coalition utility $U(c)$ in Equation (16). -/
theorem FlCoalitionGame.potentialFunction_eq_totalUtility
    {K C : Type*} [Fintype K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (hvol : ∀ p : K, 0 < G.dataVol p) (c : K → C) :
    G.potentialFunction c = G.totalUtility c := by
  rw [FlCoalitionGame.potentialFunction_def, FlCoalitionGame.totalUtility_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact G.sum_userUtility_eq_coalitionUtility (coalitionSet c k) (fun q _ ↦ hvol q)

/-- Unilateral coalition switch by UE $j \in \mathcal{K}$ to target coalition $n \in C$
(Appendix A). -/
def moveCoalition {K C : Type*} [DecidableEq K] (c : K → C) (j : K) (n : C) : K → C :=
  Function.update c j n

/-- Definitional expansion of `moveCoalition`. -/
lemma moveCoalition_def {K C : Type*} [DecidableEq K] (c : K → C) (j : K) (n : C) :
    moveCoalition c j n = Function.update c j n := by rfl

/-- Switching UE $j$ to its current coalition leaves the assignment unchanged. -/
@[simp, grind =]
lemma moveCoalition_self {K C : Type*} [DecidableEq K] (c : K → C) (j : K) :
    moveCoalition c j (c j) = c := by
  rw [moveCoalition_def]
  exact Function.update_eq_self j c

/-- Evaluation of `moveCoalition` at the switching user $j$. -/
@[simp, grind =]
lemma moveCoalition_apply_same {K C : Type*} [DecidableEq K] (c : K → C) (j : K) (n : C) :
    moveCoalition c j n j = n := by
  simp [moveCoalition]

/-- Evaluation of `moveCoalition` at any user $k \ne j$. -/
@[simp, grind =]
lemma moveCoalition_apply_ne {K C : Type*} [DecidableEq K]
    (c : K → C) {j k : K} (n : C) (h : k ≠ j) :
    moveCoalition c j n k = c k := by
  simp [moveCoalition, h]

/-- When UE $j$ unilaterally moves from $m = c(j)$ to $n \ne c(j)$, the departing coalition
becomes $S_m' = S_m \setminus \{j\}$. -/
theorem coalitionSet_moveCoalition_source {K C : Type*} [Fintype K] [DecidableEq K] [DecidableEq C]
    (c : K → C) (j : K) {n : C} (hn : n ≠ c j) :
    coalitionSet (moveCoalition c j n) (c j) = coalitionSet c (c j) \ {j} := by
  ext k
  simp only [mem_coalitionSet, Finset.mem_sdiff, Finset.mem_singleton]
  by_cases hkj : k = j
  · subst hkj; simp [hn]
  · simp [hkj]

/-- When UE $j$ unilaterally moves to coalition $n$, the destination coalition becomes
$S_n' = S_n \cup \{j\}$. -/
theorem coalitionSet_moveCoalition_target {K C : Type*} [Fintype K] [DecidableEq K] [DecidableEq C]
    (c : K → C) (j : K) (n : C) :
    coalitionSet (moveCoalition c j n) n = insert j (coalitionSet c n) := by
  ext k
  simp only [mem_coalitionSet, Finset.mem_insert]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-- For $n \ne c(j)$, removing $j$ from the destination coalition recovers $S_n(c)$. -/
theorem coalitionSet_moveCoalition_target_sdiff {K C : Type*}
    [Fintype K] [DecidableEq K] [DecidableEq C]
    (c : K → C) (j : K) {n : C} (hn : n ≠ c j) :
    coalitionSet (moveCoalition c j n) n \ {j} = coalitionSet c n := by
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_coalitionSet]
  by_cases hkj : k = j
  · subst hkj; simp [hn.symm]
  · simp [hkj]

/-- Any coalition $k \notin \{c(j), n\}$ is unaffected by UE $j$'s unilateral move: $S_k' = S_k$. -/
theorem coalitionSet_moveCoalition_other {K C : Type*} [Fintype K] [DecidableEq K] [DecidableEq C]
    (c : K → C) (j : K) (n : C) {k : C} (hkm : k ≠ c j) (hkn : k ≠ n) :
    coalitionSet (moveCoalition c j n) k = coalitionSet c k := by
  ext i
  simp only [mem_coalitionSet]
  by_cases hij : i = j
  · subst hij; simp [hkn.symm, hkm.symm]
  · simp [hij]

/-- **Vanishing of Term $\textcircled{7}$ in Equation (22) (Appendix A)**:
When UE $j$ unilaterally moves from $m = c(j)$ to $n$, the difference in total user utility across
all other coalitions $k \in C \setminus \{c(j), n\}$ is zero. -/
theorem FlCoalitionGame.unaffectedCoalitionsDiff_eq_zero
    {K C : Type*} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) (j : K) (n : C) :
    (∑ k ∈ (Finset.univ : Finset C) \ {c j, n},
      ∑ i ∈ coalitionSet (moveCoalition c j n) k,
        G.userUtility (coalitionSet (moveCoalition c j n) k) i) -
    (∑ k ∈ (Finset.univ : Finset C) \ {c j, n},
      ∑ i ∈ coalitionSet c k, G.userUtility (coalitionSet c k) i) = 0 := by
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hk
  rw [coalitionSet_moveCoalition_other c j n hk.1 hk.2]

/-- **Exact Potential Game Identity (Equation (23), Appendix A)**:
When UE $j \in \mathcal{K}$ unilaterally changes its coalition from $S_{c(j)}(c)$ to $S_n(c)$
($n \ne c(j)$), the potential change $\varphi(c') - \varphi(c)$ equals the altruistic utility
change $U' - U$. -/
theorem FlCoalitionGame.potentialFunction_moveCoalition_sub_eq_altruisticUtility_sub
    {K C : Type*} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) (j : K) {n : C} (hn : n ≠ c j) :
    G.potentialFunction (moveCoalition c j n) - G.potentialFunction c =
      G.altruisticUtility j
          (coalitionSet (moveCoalition c j n) n)
          (coalitionSet (moveCoalition c j n) (c j)) -
        G.altruisticUtility j (coalitionSet c (c j)) (coalitionSet c n) := by
  set c' := moveCoalition c j n
  set m := c j
  have hsplit : ∀ f : C → ℝ,
      (∑ k : C, f k) = f m + f n + ∑ k ∈ (Finset.univ : Finset C) \ {m, n}, f k := by
    intro f
    have hn_in : n ∈ (Finset.univ : Finset C).erase m := by simp [hn]
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ m), ← Finset.add_sum_erase _ f hn_in]
    have hset : ((Finset.univ : Finset C).erase m).erase n = (Finset.univ : Finset C) \ {m, n} := by
      ext k; simp [and_comm]
    rw [hset, add_assoc]
  rw [FlCoalitionGame.potentialFunction_def, FlCoalitionGame.potentialFunction_def]
  rw [hsplit (fun k ↦ ∑ i ∈ coalitionSet c' k, G.userUtility (coalitionSet c' k) i),
    hsplit (fun k ↦ ∑ i ∈ coalitionSet c k, G.userUtility (coalitionSet c k) i)]
  have h7 := G.unaffectedCoalitionsDiff_eq_zero c j n
  have hjm : j ∈ coalitionSet c m := by simp [m]
  have hjn' : j ∈ coalitionSet c' n := by simp [c']
  rw [G.altruisticUtility_eq_sum_add_sum hjn', G.altruisticUtility_eq_sum_add_sum hjm]
  linarith

/-- Under the altruistic preference criterion (Definition 1, Equation (18)), UE $j$ strictly
prefers moving from $S_{c(j)}(c)$ to $n \ne c(j)$ if and only if the move strictly increases the
global potential function $\varphi$. -/
theorem FlCoalitionGame.altruisticCriterion_moveCoalition_iff_potentialFunction_lt
    {K C : Type*} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) (j : K) {n : C} (hn : n ≠ c j) :
    G.altruisticCriterion j (coalitionSet (moveCoalition c j n) n) (coalitionSet c (c j)) ↔
      G.potentialFunction c < G.potentialFunction (moveCoalition c j n) := by
  rw [G.altruisticCriterion_iff_altruisticUtility_sub_pos,
    coalitionSet_moveCoalition_target_sdiff c j hn,
    ← coalitionSet_moveCoalition_source c j hn,
    ← G.potentialFunction_moveCoalition_sub_eq_altruisticUtility_sub c j hn,
    sub_pos]

/-! ### 4. Canonical Potential Game, Nash Equilibrium, FIP, and Theorem 1 -/

/-- A coalition structure $c : K \to C$ is **stable under the altruistic criterion**
(Section III-D.4 & Appendix A) if no UE $j \in \mathcal{K}$ has an improving unilateral move to
another coalition $n \ne c(j)$ under Definition 1. -/
def FlCoalitionGame.IsStableCoalitionStructure
    {K C : Type*} [Fintype K] [DecidableEq K] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) : Prop :=
  ∀ (j : K) (n : C), n ≠ c j →
    ¬G.altruisticCriterion j (coalitionSet (moveCoalition c j n) n) (coalitionSet c (c j))

/-- Logical characterization of `FlCoalitionGame.IsStableCoalitionStructure`. -/
lemma FlCoalitionGame.isStableCoalitionStructure_iff
    {K C : Type*} [Fintype K] [DecidableEq K] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) :
    G.IsStableCoalitionStructure c ↔
      ∀ (j : K) (n : C), n ≠ c j →
        ¬G.altruisticCriterion j (coalitionSet (moveCoalition c j n) n) (coalitionSet c (c j)) :=
  by rfl

/-- By Equation (23), a coalition structure $c$ is stable under the altruistic criterion iff no
single-user coalition switch strictly increases the potential function $\varphi$. -/
theorem FlCoalitionGame.isStableCoalitionStructure_iff_potential_local_max
    {K C : Type*} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) :
    G.IsStableCoalitionStructure c ↔
      ∀ (j : K) (n : C), G.potentialFunction (moveCoalition c j n) ≤ G.potentialFunction c := by
  constructor
  · intro hstab j n
    by_cases hn : n = c j
    · subst hn; simp
    · have hnot := hstab j n hn
      rw [G.altruisticCriterion_moveCoalition_iff_potentialFunction_lt c j hn] at hnot
      exact not_lt.mp hnot
  · intro hmax j n hn
    rw [G.altruisticCriterion_moveCoalition_iff_potentialFunction_lt c j hn]
    exact not_lt.mpr (hmax j n)

/-- Marginal altruistic payoff of UE $j \in \mathcal{K}$ under coalition structure $c : K \to C$,
encoding Definition 1 (Equation (18)) as a normal-form game over `K → C`:
$$v_j(c) = u_j(S_{c(j)}) + \sum_{i \in S_{c(j)} \setminus \{j\}} u_i(S_{c(j)})
  - \sum_{i \in S_{c(j)} \setminus \{j\}} u_i(S_{c(j)} \setminus \{j\}).$$
This depends solely on UE $j$'s own coalition $S_{c(j)}$ and equals UE $j$'s individual utility
plus the total externality it imparts on the remaining members of $S_{c(j)}$. -/
def FlCoalitionGame.altruisticPayoff {K C : Type*} [Fintype K] [DecidableEq K] [DecidableEq C]
    (G : FlCoalitionGame K) (j : K) (c : K → C) : ℝ :=
  G.userUtility (coalitionSet c (c j)) j +
    (∑ i ∈ coalitionSet c (c j) \ {j}, G.userUtility (coalitionSet c (c j)) i) -
    (∑ i ∈ coalitionSet c (c j) \ {j}, G.userUtility (coalitionSet c (c j) \ {j}) i)

/-- Definitional expansion of `FlCoalitionGame.altruisticPayoff`. -/
lemma FlCoalitionGame.altruisticPayoff_def {K C : Type*}
    [Fintype K] [DecidableEq K] [DecidableEq C] (G : FlCoalitionGame K) :
    G.altruisticPayoff (C := C) = fun j c ↦
      G.userUtility (coalitionSet c (c j)) j +
        (∑ i ∈ coalitionSet c (c j) \ {j}, G.userUtility (coalitionSet c (c j)) i) -
        (∑ i ∈ coalitionSet c (c j) \ {j}, G.userUtility (coalitionSet c (c j) \ {j}) i) := by
  rfl

/-- Evaluation of `FlCoalitionGame.altruisticPayoff`. -/
lemma FlCoalitionGame.altruisticPayoff_apply {K C : Type*}
    [Fintype K] [DecidableEq K] [DecidableEq C] (G : FlCoalitionGame K) (j : K) (c : K → C) :
    G.altruisticPayoff j c =
      G.userUtility (coalitionSet c (c j)) j +
        (∑ i ∈ coalitionSet c (c j) \ {j}, G.userUtility (coalitionSet c (c j)) i) -
        (∑ i ∈ coalitionSet c (c j) \ {j}, G.userUtility (coalitionSet c (c j) \ {j}) i) := by
  rfl

/-- For any unilateral coalition switch $n \ne c(j)$, the payoff difference of
`altruisticPayoff` equals the Appendix A Equation (21) altruistic utility change $U' - U$. -/
theorem FlCoalitionGame.altruisticPayoff_moveCoalition_sub_eq_altruisticUtility_sub
    {K C : Type*} [Fintype K] [DecidableEq K] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) (j : K) {n : C} (hn : n ≠ c j) :
    G.altruisticPayoff j (moveCoalition c j n) - G.altruisticPayoff j c =
      G.altruisticUtility j
          (coalitionSet (moveCoalition c j n) n)
          (coalitionSet (moveCoalition c j n) (c j)) -
        G.altruisticUtility j (coalitionSet c (c j)) (coalitionSet c n) := by
  rw [FlCoalitionGame.altruisticPayoff_apply, FlCoalitionGame.altruisticPayoff_apply,
    moveCoalition_apply_same, FlCoalitionGame.altruisticUtility_def,
    FlCoalitionGame.altruisticUtility_def, coalitionSet_moveCoalition_target_sdiff c j hn,
    coalitionSet_moveCoalition_source c j hn]
  ring

/-- The altruistic FL coalition formation game with per-player payoff `G.altruisticPayoff` is an
exact potential game with potential `G.potentialFunction` in the canonical
`GameTheory.IsExactPotential` framework (Appendix A, Equation (23)). -/
theorem FlCoalitionGame.isExactPotential_altruisticPayoff
    {K C : Type*} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) :
    GameTheory.IsExactPotential (G.altruisticPayoff (C := C)) G.potentialFunction := by
  rw [GameTheory.isExactPotential_iff]
  intro c j n
  change G.altruisticPayoff j (moveCoalition c j n) - G.altruisticPayoff j c =
    G.potentialFunction (moveCoalition c j n) - G.potentialFunction c
  by_cases hn : n = c j
  · subst hn; simp
  · rw [G.altruisticPayoff_moveCoalition_sub_eq_altruisticUtility_sub c j hn,
      G.potentialFunction_moveCoalition_sub_eq_altruisticUtility_sub c j hn]

/-- Stability under the altruistic criterion coincides with pure-strategy Nash equilibrium
`GameTheory.IsNashEquilibrium` for `G.altruisticPayoff` (Section III-D.4 & Appendix A). -/
theorem FlCoalitionGame.isStableCoalitionStructure_iff_isNashEquilibrium
    {K C : Type*} [Fintype K] [DecidableEq K] [DecidableEq C]
    (G : FlCoalitionGame K) (c : K → C) :
    G.IsStableCoalitionStructure c ↔
      GameTheory.IsNashEquilibrium (G.altruisticPayoff (C := C)) c := by
  rw [FlCoalitionGame.isStableCoalitionStructure_iff, GameTheory.isNashEquilibrium_iff]
  constructor
  · intro hstab j n
    by_cases hn : n = c j
    · subst hn; simp
    · have hnot := hstab j n hn
      rw [G.altruisticCriterion_iff_altruisticUtility_sub_pos,
        coalitionSet_moveCoalition_target_sdiff c j hn,
        ← coalitionSet_moveCoalition_source c j hn,
        ← G.altruisticPayoff_moveCoalition_sub_eq_altruisticUtility_sub c j hn,
        sub_pos, not_lt, moveCoalition_def] at hnot
      exact hnot
  · intro hne j n hn
    rw [G.altruisticCriterion_iff_altruisticUtility_sub_pos,
      coalitionSet_moveCoalition_target_sdiff c j hn,
      ← coalitionSet_moveCoalition_source c j hn,
      ← G.altruisticPayoff_moveCoalition_sub_eq_altruisticUtility_sub c j hn,
      sub_pos, not_lt, moveCoalition_def]
    exact hne j n

/-- Any global maximizer $c^*$ of $\varphi$ is a stable coalition structure, via the canonical
`GameTheory.IsExactPotentialOn.isNashEquilibriumOn_of_isMaxOn`. -/
theorem FlCoalitionGame.isStableCoalitionStructure_of_isMaxPotential
    {K C : Type*} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) {c_star : K → C}
    (hmax : ∀ c : K → C, G.potentialFunction c ≤ G.potentialFunction c_star) :
    G.IsStableCoalitionStructure c_star := by
  have hpot := (G.isExactPotential_altruisticPayoff (C := C)).isExactPotentialOn
    (fun _ : K ↦ (Set.univ : Set C))
  have hne := hpot.isNashEquilibriumOn_of_isMaxOn
    (fun _ _ ↦ Set.mem_univ _) (isMaxOn_iff.mpr fun c _ ↦ hmax c)
  exact (G.isStableCoalitionStructure_iff_isNashEquilibrium c_star).mpr
    (GameTheory.isNashEquilibriumOn_univ_iff.mp hne)

/-- **Theorem 1, Part 1 (Optimality Implies Stability, Section III-D.4 & Appendix A)**:
Under positive UE data volumes $|a_p| > 0$, any optimal coalition structure $c^*$ maximizing
the whole-network utility $U(c)$ is a stable coalition structure under the altruistic criterion. -/
theorem FlCoalitionGame.isStableCoalitionStructure_of_isMaxTotalUtility
    {K C : Type*} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) (hvol : ∀ p : K, 0 < G.dataVol p) {c_star : K → C}
    (hmax : ∀ c : K → C, G.totalUtility c ≤ G.totalUtility c_star) :
    G.IsStableCoalitionStructure c_star := by
  refine G.isStableCoalitionStructure_of_isMaxPotential fun c ↦ ?_
  rw [G.potentialFunction_eq_totalUtility hvol c, G.potentialFunction_eq_totalUtility hvol c_star]
  exact hmax c

/-- **Existence of a Potential-Maximizing Stable Coalition Structure (Appendix A)**:
For any finite UE set $K$ and nonempty finite coalition index set $C$, there exists a stable
coalition structure $c^* : K \to C$ globally maximizing $\varphi$. -/
theorem FlCoalitionGame.exists_max_potential_and_stable
    {K C : Type*} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C] [Nonempty C]
    (G : FlCoalitionGame K) :
    ∃ c_star : K → C,
      (∀ c : K → C, G.potentialFunction c ≤ G.potentialFunction c_star) ∧
        G.IsStableCoalitionStructure c_star := by
  have huniv : (Finset.univ : Finset (K → C)).Nonempty :=
    ⟨fun _ ↦ Classical.arbitrary C, Finset.mem_univ _⟩
  obtain ⟨c_star, _, hmax⟩ := Finset.exists_max_image Finset.univ G.potentialFunction huniv
  have hmax' : ∀ c : K → C, G.potentialFunction c ≤ G.potentialFunction c_star :=
    fun c ↦ hmax c (Finset.mem_univ c)
  exact ⟨c_star, hmax', G.isStableCoalitionStructure_of_isMaxPotential hmax'⟩

/-- **Theorem 1 (Existence of a Stable Coalition Structure, Section III-D.4)**:
There is at least one stable coalition structure under the altruistic criterion, proved via the
canonical `GameTheory.exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite`. -/
theorem FlCoalitionGame.exists_stableCoalitionStructure
    {K C : Type*} [Fintype K] [DecidableEq K] [Finite C] [DecidableEq C] [Nonempty C]
    (G : FlCoalitionGame K) :
    ∃ c_star : K → C, G.IsStableCoalitionStructure c_star := by
  let _ : Fintype C := Fintype.ofFinite C
  have hpot :=
    ((G.isExactPotential_altruisticPayoff (C := C)).isExactPotentialOn
      (fun _ : K ↦ (Set.univ : Set C))).isOrdinalPotentialOn
  have hfin : (Set.pi Set.univ (fun _ : K ↦ (Set.univ : Set C))).Finite := Set.toFinite _
  have hne : (Set.pi Set.univ (fun _ : K ↦ (Set.univ : Set C))).Nonempty :=
    ⟨fun _ ↦ Classical.arbitrary C, fun _ _ ↦ Set.mem_univ _⟩
  obtain ⟨c_star, hne_eq⟩ :=
    GameTheory.exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite hfin hne hpot
  exact ⟨c_star, (G.isStableCoalitionStructure_iff_isNashEquilibrium c_star).mpr
    (GameTheory.isNashEquilibriumOn_univ_iff.mp hne_eq)⟩

/-- **Finite Improvement Property (FIP) Bound**:
Every finite strict altruistic improvement path under Definition 1 has length at most
$|\mathcal{K} \to C| - 1$, proved via
`GameTheory.IsOrdinalPotentialOn.improvementPath_length_le_pred`. -/
theorem FlCoalitionGame.altruisticImprovementPath_length_le_pred
    {K C : Type*} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    (G : FlCoalitionGame K) {m : ℕ} (path : Fin (m + 1) → (K → C))
    (hpath : ∀ t : Fin m, ∃ (j : K) (n : C), n ≠ path t.castSucc j ∧
      path t.succ = moveCoalition (path t.castSucc) j n ∧
      G.altruisticCriterion j
        (coalitionSet (moveCoalition (path t.castSucc) j n) n)
        (coalitionSet (path t.castSucc) (path t.castSucc j))) :
    m ≤ Fintype.card (K → C) - 1 := by
  have hpot :=
    ((G.isExactPotential_altruisticPayoff (C := C)).isExactPotentialOn
      (fun _ : K ↦ (Set.univ : Set C))).isOrdinalPotentialOn
  have hfin : (Set.pi Set.univ (fun _ : K ↦ (Set.univ : Set C))).Finite := Set.toFinite _
  have hpot_eq := GameTheory.isExactPotential_iff.mp (G.isExactPotential_altruisticPayoff (C := C))
  have hip : GameTheory.IsImprovementPathOn (fun _ : K ↦ (Set.univ : Set C))
      (G.altruisticPayoff (C := C)) path := by
    rw [GameTheory.isImprovementPathOn_iff]
    refine ⟨fun _ _ _ ↦ Set.mem_univ _, fun t ↦ ?_⟩
    rw [GameTheory.betterResponseStepOn_iff]
    rcases hpath t with ⟨j, n, hne, hupd, hcrit⟩
    refine ⟨fun _ _ ↦ Set.mem_univ _, j, n, Set.mem_univ _, ?_, ?_⟩
    · rw [hupd, moveCoalition_def]
    · have hdiff := hpot_eq (path t.castSucc) j n
      have hlt := (G.altruisticCriterion_moveCoalition_iff_potentialFunction_lt
        (path t.castSucc) j hne).mp hcrit
      rw [hupd, moveCoalition_def]
      rw [moveCoalition_def] at hlt
      linarith
  have hle := hpot.improvementPath_length_le_pred hfin hip
  have hcard : hfin.toFinset.card = Fintype.card (K → C) := by
    have hset : hfin.toFinset = Finset.univ := by ext c; simp
    rw [hset, Finset.card_univ]
  rwa [hcard] at hle

/-- **Theorem 1 (Full Statement, Section III-D.4 & Appendix A)**:
Under positive UE data volumes $|a_p| > 0$:
1. Every optimal solution $c^*$ maximizing whole-network utility $U(c)$ is a stable coalition
   structure under the altruistic criterion; and
2. There exists at least one coalition structure $c^* : K \to C$ that simultaneously maximizes
   $U(c)$ and is stable under the altruistic criterion. -/
theorem thm_one_stable_coalition_structure
    {K C : Type*} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C] [Nonempty C]
    (G : FlCoalitionGame K) (hvol : ∀ p : K, 0 < G.dataVol p) :
    (∀ c_star : K → C,
      (∀ c : K → C, G.totalUtility c ≤ G.totalUtility c_star) →
      G.IsStableCoalitionStructure c_star) ∧
    (∃ c_star : K → C,
      (∀ c : K → C, G.totalUtility c ≤ G.totalUtility c_star) ∧
        G.IsStableCoalitionStructure c_star) := by
  refine ⟨fun c_star hmax ↦ G.isStableCoalitionStructure_of_isMaxTotalUtility hvol hmax, ?_⟩
  obtain ⟨c_star, hmax_pot, hstab⟩ := G.exists_max_potential_and_stable (C := C)
  refine ⟨c_star, fun c ↦ ?_, hstab⟩
  rw [← G.potentialFunction_eq_totalUtility hvol c,
    ← G.potentialFunction_eq_totalUtility hvol c_star]
  exact hmax_pot c

end

end Papers.arxiv_2502_05538
