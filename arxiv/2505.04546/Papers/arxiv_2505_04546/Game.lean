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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Finite Two-Person Zero-Sum Risk-Sensitive Average Stochastic Games: Model and Policies

This module defines finite-support probability distributions, the two-person zero-sum
risk-sensitive stochastic game structure, admissible state-action triples and stage-cost span,
histories, and the hierarchy of history-dependent, Markov, stationary, and deterministic
stationary policies for both players.

## Main declarations

* `Papers.arxiv_2505_04546.IsProbDistOn`, `Papers.arxiv_2505_04546.diracDist`,
  `Papers.arxiv_2505_04546.probDistSet`: finite-support probability distributions on `s`.
* `Papers.arxiv_2505_04546.RiskSensitiveGame`: finite-state, finite-action two-person zero-sum
  stochastic game with `theta > 0`, nonempty admissible action sets, transition kernel, and cost.
* `Papers.arxiv_2505_04546.admissibleTriples`, `Papers.arxiv_2505_04546.minCost`,
  `Papers.arxiv_2505_04546.maxCost`, `Papers.arxiv_2505_04546.costSpan`: admissible triples
  $\mathbb{K}$ and stage-cost extrema and span $M_c$.
* `Papers.arxiv_2505_04546.History`, `Papers.arxiv_2505_04546.Policy1`,
  `Papers.arxiv_2505_04546.MarkovPolicy1`, `Papers.arxiv_2505_04546.StationaryPolicy1`,
  `Papers.arxiv_2505_04546.DetStationaryPolicy1`, `Papers.arxiv_2505_04546.Policy2`,
  `Papers.arxiv_2505_04546.MarkovPolicy2`, `Papers.arxiv_2505_04546.StationaryPolicy2`,
  `Papers.arxiv_2505_04546.DetStationaryPolicy2`: policy classes and characterizing predicates.
* `Papers.arxiv_2505_04546.stationaryTransMatrix`: stationary state transition matrix
  $P^{\varphi,\psi}$.

## Source correspondence

* Equation (2.1) (Section 2): `RiskSensitiveGame`, `IsNonnegCost`, `IsAdmissibleTriple`,
  `admissibleTriples`.
* Definition 2.1 (Section 2): `History`, `IsAdmissibleHistory`, `Policy1`,
  `MarkovPolicy1`, `StationaryPolicy1`, `DetStationaryPolicy1`, `IsMarkovPolicy1`,
  `IsStationaryPolicy1`, `IsDetStationaryPolicy1`, `Policy2`, `MarkovPolicy2`,
  `StationaryPolicy2`, `DetStationaryPolicy2`, `IsMarkovPolicy2`, `IsStationaryPolicy2`,
  `IsDetStationaryPolicy2`.
* Equation (4.4) (Section 4): `minCost`, `maxCost`, `costSpan`.
-/

@[expose] public section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2505_04546

/-! ### Finite-support probability distributions -/

section ProbDist

variable {α : Type*}

/-- Predicate asserting that `μ : α → ℝ` is a probability distribution supported on `s : Finset α`:
all weights are nonnegative, weights outside `s` vanish, and weights on `s` sum to `1`. -/
def IsProbDistOn (s : Finset α) (μ : α → ℝ) : Prop :=
  (∀ a, 0 ≤ μ a) ∧ (∀ a, a ∉ s → μ a = 0) ∧ ∑ a ∈ s, μ a = 1

lemma isProbDistOn_def (s : Finset α) (μ : α → ℝ) :
    IsProbDistOn s μ = ((∀ a, 0 ≤ μ a) ∧ (∀ a, a ∉ s → μ a = 0) ∧ ∑ a ∈ s, μ a = 1) := rfl

@[simp, grind =]
lemma isProbDistOn_iff {s : Finset α} {μ : α → ℝ} :
    IsProbDistOn s μ ↔ (∀ a, 0 ≤ μ a) ∧ (∀ a, a ∉ s → μ a = 0) ∧ ∑ a ∈ s, μ a = 1 := Iff.rfl

namespace IsProbDistOn

lemma nonneg {s : Finset α} {μ : α → ℝ} (hμ : IsProbDistOn s μ) (a : α) : 0 ≤ μ a := hμ.1 a

lemma eq_zero_of_notMem {s : Finset α} {μ : α → ℝ} (hμ : IsProbDistOn s μ) {a : α} (ha : a ∉ s) :
    μ a = 0 := hμ.2.1 a ha

lemma sum_mem_eq_one {s : Finset α} {μ : α → ℝ} (hμ : IsProbDistOn s μ) :
    ∑ a ∈ s, μ a = 1 := hμ.2.2

lemma sum_univ_eq_one [Fintype α] {s : Finset α} {μ : α → ℝ} (hμ : IsProbDistOn s μ) :
    ∑ a : α, μ a = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun a _ ha ↦ hμ.eq_zero_of_notMem ha)]
  exact hμ.sum_mem_eq_one

lemma le_one {s : Finset α} {μ : α → ℝ} (hμ : IsProbDistOn s μ) (a : α) : μ a ≤ 1 := by
  by_cases ha : a ∈ s
  · exact hμ.sum_mem_eq_one ▸ Finset.single_le_sum (fun b _ ↦ hμ.nonneg b) ha
  · exact (hμ.eq_zero_of_notMem ha).trans_le zero_le_one

lemma nonempty_of_isProbDistOn {s : Finset α} {μ : α → ℝ} (hμ : IsProbDistOn s μ) :
    s.Nonempty := by
  by_contra hs
  have hsum := hμ.sum_mem_eq_one
  rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty] at hsum
  exact zero_ne_one hsum

end IsProbDistOn

/-- Set of probability distributions on `α` supported on `s : Finset α`. -/
def probDistSet (s : Finset α) : Set (α → ℝ) := {μ | IsProbDistOn s μ}

@[simp, grind =]
lemma mem_probDistSet_iff {s : Finset α} {μ : α → ℝ} :
    μ ∈ probDistSet s ↔ IsProbDistOn s μ := Iff.rfl

/-- Real-valued Dirac point mass concentrated at `a : α`. -/
def diracDist [DecidableEq α] (a : α) : α → ℝ := Pi.single a 1

lemma diracDist_def [DecidableEq α] (a : α) : diracDist a = Pi.single a 1 := rfl

@[simp, grind =]
lemma diracDist_apply [DecidableEq α] (a x : α) :
    diracDist a x = if x = a then 1 else 0 := Pi.single_apply a (1 : ℝ) x

lemma diracDist_apply_self [DecidableEq α] (a : α) : diracDist a a = 1 := by simp [diracDist]

lemma diracDist_apply_of_ne [DecidableEq α] {a x : α} (h : x ≠ a) : diracDist a x = 0 := by
  simp [diracDist, h]

lemma isProbDistOn_diracDist [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s) :
    IsProbDistOn s (diracDist a) := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, by simp [ha]⟩
  · rw [diracDist_apply]; split_ifs <;> norm_num
  · rw [diracDist_apply, ite_eq_right_iff]; rintro rfl; exact (hx ha).elim

end ProbDist

/-! ### Finite risk-sensitive stochastic game model and stage-cost span -/

/-- A two-person zero-sum risk-sensitive stochastic game over finite state space `E` and action
types `A` and `B`, consisting of a risk-sensitivity parameter `theta > 0`, nonempty finite
admissible action sets `admA i` and `admB i` at each state `i`, a stochastic transition kernel
`transProb` on admissible triples, and a real-valued stage cost `cost`. -/
@[ext]
structure RiskSensitiveGame (E A B : Type*) [Fintype E] where
  /-- Risk-sensitivity parameter $\theta \in (0, \infty)$. -/
  theta : ℝ
  /-- Positivity of the risk-sensitivity parameter. -/
  theta_pos : 0 < theta
  /-- Admissible action set $A(i)$ of Player 1 at state $i$. -/
  admA : E → Finset A
  /-- Nonemptiness of $A(i)$ at every state $i$. -/
  admA_nonempty : ∀ i, (admA i).Nonempty
  /-- Admissible action set $B(i)$ of Player 2 at state $i$. -/
  admB : E → Finset B
  /-- Nonemptiness of $B(i)$ at every state $i$. -/
  admB_nonempty : ∀ i, (admB i).Nonempty
  /-- Transition kernel $P(j \mid i, a, b)$ giving the probability of moving from $i$ to $j$. -/
  transProb : E → A → B → E → ℝ
  /-- Nonnegativity of transition probabilities on admissible state-action triples. -/
  transProb_nonneg : ∀ i, ∀ a ∈ admA i, ∀ b ∈ admB i, ∀ j, 0 ≤ transProb i a b j
  /-- Normalization $\sum_{j \in E} P(j \mid i, a, b) = 1$ on admissible state-action triples. -/
  transProb_sum_eq_one : ∀ i, ∀ a ∈ admA i, ∀ b ∈ admB i, ∑ j : E, transProb i a b j = 1
  /-- Stage cost/reward function $c(i, a, b)$ paid by Player 1 to Player 2. -/
  cost : E → A → B → ℝ

section GameModel

variable {E A B : Type*} [Fintype E]

lemma RiskSensitiveGame.theta_ne_zero (G : RiskSensitiveGame E A B) : G.theta ≠ 0 :=
  G.theta_pos.ne'

lemma RiskSensitiveGame.transProb_le_one (G : RiskSensitiveGame E A B) {i : E} {a : A} {b : B}
    (ha : a ∈ G.admA i) (hb : b ∈ G.admB i) (j : E) : G.transProb i a b j ≤ 1 :=
  G.transProb_sum_eq_one i a ha b hb ▸
    Finset.single_le_sum (fun k _ ↦ G.transProb_nonneg i a ha b hb k) (Finset.mem_univ j)

lemma RiskSensitiveGame.isProbDistOn_transProb (G : RiskSensitiveGame E A B) {i : E} {a : A}
    {b : B} (ha : a ∈ G.admA i) (hb : b ∈ G.admB i) :
    IsProbDistOn Finset.univ (G.transProb i a b) :=
  ⟨G.transProb_nonneg i a ha b hb, fun j hj ↦ (hj (Finset.mem_univ j)).elim,
    G.transProb_sum_eq_one i a ha b hb⟩

/-- Nonnegativity condition on the stage cost across all admissible state-action triples. -/
def IsNonnegCost (G : RiskSensitiveGame E A B) : Prop :=
  ∀ i, ∀ a ∈ G.admA i, ∀ b ∈ G.admB i, 0 ≤ G.cost i a b

lemma isNonnegCost_def (G : RiskSensitiveGame E A B) :
    IsNonnegCost G = ∀ i, ∀ a ∈ G.admA i, ∀ b ∈ G.admB i, 0 ≤ G.cost i a b := rfl

@[simp, grind =]
lemma isNonnegCost_iff {G : RiskSensitiveGame E A B} :
    IsNonnegCost G ↔ ∀ i, ∀ a ∈ G.admA i, ∀ b ∈ G.admB i, 0 ≤ G.cost i a b := Iff.rfl

/-- Predicate characterizing admissible state-action triples $(i, a, b) \in \mathbb{K}$, where
$a \in A(i)$ and $b \in B(i)$. -/
def IsAdmissibleTriple (G : RiskSensitiveGame E A B) (p : E × A × B) : Prop :=
  p.2.1 ∈ G.admA p.1 ∧ p.2.2 ∈ G.admB p.1

lemma isAdmissibleTriple_def (G : RiskSensitiveGame E A B) (p : E × A × B) :
    IsAdmissibleTriple G p = (p.2.1 ∈ G.admA p.1 ∧ p.2.2 ∈ G.admB p.1) := rfl

@[simp, grind =]
lemma isAdmissibleTriple_iff {G : RiskSensitiveGame E A B} {p : E × A × B} :
    IsAdmissibleTriple G p ↔ p.2.1 ∈ G.admA p.1 ∧ p.2.2 ∈ G.admB p.1 := Iff.rfl

/-- Finite set $\mathbb{K} = \{(i, a, b) \mid i \in E,\, a \in A(i),\, b \in B(i)\}$ of admissible
state-action triples. -/
noncomputable def admissibleTriples (G : RiskSensitiveGame E A B) : Finset (E × A × B) := by
  classical
  exact Finset.univ.biUnion fun i ↦ (G.admA i ×ˢ G.admB i).image (fun ab ↦ (i, ab))

lemma admissibleTriples_def (G : RiskSensitiveGame E A B) :
    admissibleTriples G = by
      classical
      exact Finset.univ.biUnion fun i ↦ (G.admA i ×ˢ G.admB i).image (fun ab ↦ (i, ab)) := by
  classical rfl

@[simp, grind =]
lemma mem_admissibleTriples_iff {G : RiskSensitiveGame E A B} {p : E × A × B} :
    p ∈ admissibleTriples G ↔ p.2.1 ∈ G.admA p.1 ∧ p.2.2 ∈ G.admB p.1 := by
  classical
  rcases p with ⟨i, a, b⟩
  simp only [admissibleTriples, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_product, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, _, hab, rfl, rfl, rfl⟩ ↦ hab, fun hab ↦ ⟨i, a, b, hab, rfl, rfl, rfl⟩⟩

lemma admissibleTriples_nonempty [Nonempty E] (G : RiskSensitiveGame E A B) :
    (admissibleTriples G).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty E›
  obtain ⟨a, ha⟩ := G.admA_nonempty i
  obtain ⟨b, hb⟩ := G.admB_nonempty i
  exact ⟨(i, a, b), mem_admissibleTriples_iff.mpr ⟨ha, hb⟩⟩

/-- Maximum stage cost $\max_{(i,a,b) \in \mathbb{K}} c(i,a,b)$ over admissible triples. -/
noncomputable def maxCost [Nonempty E] (G : RiskSensitiveGame E A B) : ℝ :=
  (admissibleTriples G).sup' (admissibleTriples_nonempty G) (fun p ↦ G.cost p.1 p.2.1 p.2.2)

lemma maxCost_def [Nonempty E] (G : RiskSensitiveGame E A B) :
    maxCost G =
      (admissibleTriples G).sup' (admissibleTriples_nonempty G) (fun p ↦ G.cost p.1 p.2.1 p.2.2) :=
  rfl

/-- Minimum stage cost $\min_{(i,a,b) \in \mathbb{K}} c(i,a,b)$ over admissible triples. -/
noncomputable def minCost [Nonempty E] (G : RiskSensitiveGame E A B) : ℝ :=
  (admissibleTriples G).inf' (admissibleTriples_nonempty G) (fun p ↦ G.cost p.1 p.2.1 p.2.2)

lemma minCost_def [Nonempty E] (G : RiskSensitiveGame E A B) :
    minCost G =
      (admissibleTriples G).inf' (admissibleTriples_nonempty G) (fun p ↦ G.cost p.1 p.2.1 p.2.2) :=
  rfl

/-- Stage-cost span $M_c := \max_{\mathbb{K}} c - \min_{\mathbb{K}} c$. -/
noncomputable def costSpan [Nonempty E] (G : RiskSensitiveGame E A B) : ℝ :=
  maxCost G - minCost G

lemma costSpan_def [Nonempty E] (G : RiskSensitiveGame E A B) :
    costSpan G = maxCost G - minCost G := rfl

lemma cost_le_maxCost [Nonempty E] (G : RiskSensitiveGame E A B)
    {i : E} {a : A} {b : B} (ha : a ∈ G.admA i) (hb : b ∈ G.admB i) :
    G.cost i a b ≤ maxCost G :=
  Finset.le_sup' (s := admissibleTriples G) (f := fun p : E × A × B ↦ G.cost p.1 p.2.1 p.2.2)
    (b := (i, a, b)) (mem_admissibleTriples_iff.mpr ⟨ha, hb⟩)

lemma minCost_le_cost [Nonempty E] (G : RiskSensitiveGame E A B)
    {i : E} {a : A} {b : B} (ha : a ∈ G.admA i) (hb : b ∈ G.admB i) :
    minCost G ≤ G.cost i a b :=
  Finset.inf'_le (s := admissibleTriples G) (f := fun p : E × A × B ↦ G.cost p.1 p.2.1 p.2.2)
    (b := (i, a, b)) (mem_admissibleTriples_iff.mpr ⟨ha, hb⟩)

lemma minCost_le_maxCost [Nonempty E] (G : RiskSensitiveGame E A B) :
    minCost G ≤ maxCost G := by
  obtain ⟨i⟩ := ‹Nonempty E›
  obtain ⟨a, ha⟩ := G.admA_nonempty i
  obtain ⟨b, hb⟩ := G.admB_nonempty i
  exact (minCost_le_cost G ha hb).trans (cost_le_maxCost G ha hb)

lemma exists_admissible_cost_eq_maxCost [Nonempty E] (G : RiskSensitiveGame E A B) :
    ∃ i : E, ∃ a ∈ G.admA i, ∃ b ∈ G.admB i, G.cost i a b = maxCost G := by
  obtain ⟨⟨i, a, b⟩, hp, heq⟩ := Finset.exists_mem_eq_sup' (admissibleTriples_nonempty G)
    (fun p : E × A × B ↦ G.cost p.1 p.2.1 p.2.2)
  exact ⟨i, a, (mem_admissibleTriples_iff.mp hp).1, b, (mem_admissibleTriples_iff.mp hp).2,
    heq.symm⟩

lemma exists_admissible_cost_eq_minCost [Nonempty E] (G : RiskSensitiveGame E A B) :
    ∃ i : E, ∃ a ∈ G.admA i, ∃ b ∈ G.admB i, G.cost i a b = minCost G := by
  obtain ⟨⟨i, a, b⟩, hp, heq⟩ := Finset.exists_mem_eq_inf' (admissibleTriples_nonempty G)
    (fun p : E × A × B ↦ G.cost p.1 p.2.1 p.2.2)
  exact ⟨i, a, (mem_admissibleTriples_iff.mp hp).1, b, (mem_admissibleTriples_iff.mp hp).2,
    heq.symm⟩

lemma minCost_nonneg_of_isNonnegCost [Nonempty E] {G : RiskSensitiveGame E A B}
    (hc : IsNonnegCost G) : 0 ≤ minCost G := by
  obtain ⟨i, a, ha, b, hb, heq⟩ := exists_admissible_cost_eq_minCost G
  exact heq ▸ hc i a ha b hb

lemma costSpan_nonneg [Nonempty E] (G : RiskSensitiveGame E A B) : 0 ≤ costSpan G :=
  sub_nonneg.mpr (minCost_le_maxCost G)

/-- The stage-cost span vanishes if and only if `cost` is constant across all admissible
state-action triples. -/
theorem costSpan_eq_zero_iff [Nonempty E] (G : RiskSensitiveGame E A B) :
    costSpan G = 0 ↔
      ∀ i₁, ∀ a₁ ∈ G.admA i₁, ∀ b₁ ∈ G.admB i₁,
      ∀ i₂, ∀ a₂ ∈ G.admA i₂, ∀ b₂ ∈ G.admB i₂,
        G.cost i₁ a₁ b₁ = G.cost i₂ a₂ b₂ := by
  rw [costSpan, sub_eq_zero]
  refine ⟨fun hEq i₁ a₁ ha₁ b₁ hb₁ i₂ a₂ ha₂ b₂ hb₂ ↦ ?_, fun hConst ↦ ?_⟩
  · have h₁ := le_antisymm ((cost_le_maxCost G ha₁ hb₁).trans_eq hEq) (minCost_le_cost G ha₁ hb₁)
    have h₂ := le_antisymm ((cost_le_maxCost G ha₂ hb₂).trans_eq hEq) (minCost_le_cost G ha₂ hb₂)
    exact h₁.trans h₂.symm
  · obtain ⟨i₁, a₁, ha₁, b₁, hb₁, hmax⟩ := exists_admissible_cost_eq_maxCost G
    obtain ⟨i₂, a₂, ha₂, b₂, hb₂, hmin⟩ := exists_admissible_cost_eq_minCost G
    exact hmax ▸ hmin ▸ hConst i₁ a₁ ha₁ b₁ hb₁ i₂ a₂ ha₂ b₂ hb₂

lemma cost_eq_minCost_of_costSpan_eq_zero [Nonempty E] {G : RiskSensitiveGame E A B}
    (hspan : costSpan G = 0) {i : E} {a : A} {b : B} (ha : a ∈ G.admA i) (hb : b ∈ G.admB i) :
    G.cost i a b = minCost G :=
  le_antisymm ((cost_le_maxCost G ha hb).trans_eq (sub_eq_zero.mp hspan))
    (minCost_le_cost G ha hb)

end GameModel

/-! ### Histories and policy hierarchy -/

/-- A game history up to decision epoch `n`: `h.1 k` records the state-action triple
$(i_k, a_k, b_k)$ for $0 \le k < n$, and `h.2` records the current state $i_n$. -/
abbrev History (E A B : Type*) (n : ℕ) : Type _ := (Fin n → E × A × B) × E

section Histories

variable {E A B : Type*}

/-- Canonical equivalence identifying $0$-step histories with initial states $E$. -/
def historyZeroEquiv : History E A B 0 ≃ E where
  toFun h := h.2
  invFun i := (Fin.elim0, i)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

@[simp] lemma historyZeroEquiv_apply (h : History E A B 0) : historyZeroEquiv h = h.2 := rfl

@[simp]
lemma historyZeroEquiv_symm_snd (i : E) : (historyZeroEquiv.symm i : History E A B 0).2 = i := rfl

lemma historyZeroEquiv_symm_snd_eq (h : History E A B 0) : historyZeroEquiv.symm h.2 = h :=
  historyZeroEquiv.symm_apply_apply h

/-- Appends the stage-$n$ action pair $(a, b)$ at current state `h.2` and transitions to next state
`j`, producing an $(n+1)$-step history. -/
def snocHistory {n : ℕ} (h : History E A B n) (a : A) (b : B) (j : E) : History E A B (n + 1) :=
  (Fin.snoc (α := fun _ ↦ E × A × B) h.1 (h.2, a, b), j)

@[simp]
lemma snocHistory_snd {n : ℕ} (h : History E A B n) (a : A) (b : B) (j : E) :
    (snocHistory h a b j).2 = j := rfl

@[simp]
lemma snocHistory_fst_castSucc {n : ℕ} (h : History E A B n) (a : A) (b : B) (j : E) (k : Fin n) :
    (snocHistory h a b j).1 k.castSucc = h.1 k :=
  Fin.snoc_castSucc (α := fun _ ↦ E × A × B) (h.2, a, b) h.1 k

@[simp]
lemma snocHistory_fst_last {n : ℕ} (h : History E A B n) (a : A) (b : B) (j : E) :
    (snocHistory h a b j).1 (Fin.last n) = (h.2, a, b) :=
  Fin.snoc_last (α := fun _ ↦ E × A × B) (h.2, a, b) h.1

lemma snocHistory_eta {n : ℕ} (h : History E A B (n + 1)) :
    snocHistory (fun k : Fin n ↦ h.1 k.castSucc, (h.1 (Fin.last n)).1)
      (h.1 (Fin.last n)).2.1 (h.1 (Fin.last n)).2.2 h.2 = h :=
  Prod.ext (funext fun k ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) k) rfl

lemma snocHistory_inj {n : ℕ} {h₁ h₂ : History E A B n} {a₁ a₂ : A} {b₁ b₂ : B} {j₁ j₂ : E} :
    snocHistory h₁ a₁ b₁ j₁ = snocHistory h₂ a₂ b₂ j₂ ↔
      h₁ = h₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ j₁ = j₂ := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hlast := congrFun (congrArg Prod.fst heq) (Fin.last n)
    simp only [snocHistory_fst_last, Prod.mk.injEq] at hlast
    refine ⟨Prod.ext (funext fun k ↦ ?_) hlast.1, hlast.2.1, hlast.2.2,
      by simpa using congrArg Prod.snd heq⟩
    simpa using congrFun (congrArg Prod.fst heq) k.castSucc
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Prepends initial step $(i_0, a_0, b_0)$ to an $n$-step history `h`, producing an $(n+1)$-step
history with the same terminal state `h.2`. -/
def prependHistory (i₀ : E) (a₀ : A) (b₀ : B) {n : ℕ} (h : History E A B n) :
    History E A B (n + 1) :=
  (Fin.cons (α := fun _ ↦ E × A × B) (i₀, a₀, b₀) h.1, h.2)

@[simp]
lemma prependHistory_snd (i₀ : E) (a₀ : A) (b₀ : B) {n : ℕ} (h : History E A B n) :
    (prependHistory i₀ a₀ b₀ h).2 = h.2 := rfl

@[simp]
lemma prependHistory_fst_zero (i₀ : E) (a₀ : A) (b₀ : B) {n : ℕ} (h : History E A B n) :
    (prependHistory i₀ a₀ b₀ h).1 0 = (i₀, a₀, b₀) :=
  Fin.cons_zero (α := fun _ ↦ E × A × B) (i₀, a₀, b₀) h.1

@[simp]
lemma prependHistory_fst_succ (i₀ : E) (a₀ : A) (b₀ : B) {n : ℕ} (h : History E A B n)
    (k : Fin n) : (prependHistory i₀ a₀ b₀ h).1 k.succ = h.1 k :=
  Fin.cons_succ (α := fun _ ↦ E × A × B) (i₀, a₀, b₀) h.1 k

lemma prependHistory_snocHistory (i₀ : E) (a₀ : A) (b₀ : B) {n : ℕ} (h : History E A B n)
    (a : A) (b : B) (j : E) :
    prependHistory i₀ a₀ b₀ (snocHistory h a b j) =
      snocHistory (prependHistory i₀ a₀ b₀ h) a b j := by
  refine Prod.ext (funext fun k ↦ ?_) rfl
  refine Fin.cases ?_ (fun m ↦ Fin.lastCases ?_ (fun r ↦ ?_) m) k
  · rw [prependHistory_fst_zero]
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, snocHistory_fst_castSucc, prependHistory_fst_zero]
  · rw [prependHistory_fst_succ, snocHistory_fst_last]
    have hl : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hl, snocHistory_fst_last, prependHistory_snd]
  · rw [prependHistory_fst_succ, snocHistory_fst_castSucc]
    have hr : r.castSucc.succ = r.succ.castSucc := rfl
    rw [hr, snocHistory_fst_castSucc, prependHistory_fst_succ]

/-- Admissibility predicate for an $n$-step history $h_n \in H_n = \mathbb{K}^n \times E$:
every past triple $(i_k, a_k, b_k)$ belongs to $\mathbb{K}$. -/
def IsAdmissibleHistory [Fintype E] (G : RiskSensitiveGame E A B) (n : ℕ)
    (h : History E A B n) : Prop :=
  ∀ k : Fin n, (h.1 k).2.1 ∈ G.admA (h.1 k).1 ∧ (h.1 k).2.2 ∈ G.admB (h.1 k).1

lemma isAdmissibleHistory_def [Fintype E] (G : RiskSensitiveGame E A B) (n : ℕ)
    (h : History E A B n) :
    IsAdmissibleHistory G n h =
      ∀ k : Fin n, (h.1 k).2.1 ∈ G.admA (h.1 k).1 ∧ (h.1 k).2.2 ∈ G.admB (h.1 k).1 := rfl

@[simp]
lemma isAdmissibleHistory_zero [Fintype E] (G : RiskSensitiveGame E A B) (h : History E A B 0) :
    IsAdmissibleHistory G 0 h := fun k ↦ Fin.elim0 k

lemma isAdmissibleHistory_snocHistory_iff [Fintype E] {G : RiskSensitiveGame E A B} {n : ℕ}
    {h : History E A B n} {a : A} {b : B} {j : E} :
    IsAdmissibleHistory G (n + 1) (snocHistory h a b j) ↔
      IsAdmissibleHistory G n h ∧ a ∈ G.admA h.2 ∧ b ∈ G.admB h.2 := by
  refine ⟨fun hadm ↦ ⟨fun k ↦ by simpa using hadm k.castSucc,
    by simpa using hadm (Fin.last n)⟩, ?_⟩
  rintro ⟨hadm, ha, hb⟩ k
  exact Fin.lastCases (by simpa using And.intro ha hb) (fun m ↦ by simpa using hadm m) k

lemma isAdmissibleHistory_prependHistory_iff [Fintype E] {G : RiskSensitiveGame E A B}
    {i₀ : E} {a₀ : A} {b₀ : B} {n : ℕ} {h : History E A B n} :
    IsAdmissibleHistory G (n + 1) (prependHistory i₀ a₀ b₀ h) ↔
      a₀ ∈ G.admA i₀ ∧ b₀ ∈ G.admB i₀ ∧ IsAdmissibleHistory G n h := by
  refine ⟨fun hadm ↦ ?_, ?_⟩
  · have h0 := hadm 0
    simp only [prependHistory_fst_zero] at h0
    exact ⟨h0.1, h0.2, fun k ↦ by simpa using hadm k.succ⟩
  · rintro ⟨ha₀, hb₀, hadm⟩ k
    exact Fin.cases (by simpa using And.intro ha₀ hb₀) (fun m ↦ by simpa using hadm m) k

end Histories

section Policies

variable {E A B : Type*} [Fintype E]

/-- Randomized history-dependent policy $\pi \in \Pi_1$ for Player 1. -/
@[ext]
structure Policy1 (G : RiskSensitiveGame E A B) where
  /-- Decision kernel $\pi_n(a \mid h_n)$ at stage $n$ and history $h_n$. -/
  kernel : ∀ n : ℕ, History E A B n → A → ℝ
  /-- Each $\pi_n(\cdot \mid h_n)$ is a probability distribution supported on $A(i_n)$. -/
  isProbDistOn : ∀ n h, IsProbDistOn (G.admA h.2) (kernel n h)

/-- Markov policy $\varphi \in \Pi_1^m$ for Player 1. -/
@[ext]
structure MarkovPolicy1 (G : RiskSensitiveGame E A B) where
  /-- Stage-$n$ state-dependent kernel $\varphi_n(a \mid i)$. -/
  kernel : ℕ → E → A → ℝ
  /-- Each $\varphi_n(\cdot \mid i)$ is a probability distribution supported on $A(i)$. -/
  isProbDistOn : ∀ n i, IsProbDistOn (G.admA i) (kernel n i)

/-- Stationary randomized policy $\varphi \in \Pi_1^s$ for Player 1. -/
@[ext]
structure StationaryPolicy1 (G : RiskSensitiveGame E A B) where
  /-- Time-homogeneous state-dependent kernel $\varphi(a \mid i)$. -/
  kernel : E → A → ℝ
  /-- Each $\varphi(\cdot \mid i)$ is a probability distribution supported on $A(i)$. -/
  isProbDistOn : ∀ i, IsProbDistOn (G.admA i) (kernel i)

/-- Deterministic stationary policy $f \in \Pi_1^{sd}$ for Player 1. -/
@[ext]
structure DetStationaryPolicy1 (G : RiskSensitiveGame E A B) where
  /-- Action selector $f : E \to A$. -/
  act : E → A
  /-- Admissibility $f(i) \in A(i)$ at every state $i$. -/
  act_mem : ∀ i, act i ∈ G.admA i

/-- Embeds a Markov policy for Player 1 as a general history-dependent policy. -/
def MarkovPolicy1.toPolicy1 {G : RiskSensitiveGame E A B} (φ : MarkovPolicy1 G) : Policy1 G where
  kernel n h := φ.kernel n h.2
  isProbDistOn n h := φ.isProbDistOn n h.2

@[simp]
lemma MarkovPolicy1.toPolicy1_kernel {G : RiskSensitiveGame E A B} (φ : MarkovPolicy1 G)
    (n : ℕ) (h : History E A B n) : φ.toPolicy1.kernel n h = φ.kernel n h.2 := rfl

/-- One-step time shift $\pi^1 = \{\varphi_1, \varphi_2, \dots\}$ of a Markov policy for Player 1.
-/
def MarkovPolicy1.tail {G : RiskSensitiveGame E A B} (φ : MarkovPolicy1 G) : MarkovPolicy1 G where
  kernel n := φ.kernel (n + 1)
  isProbDistOn n := φ.isProbDistOn (n + 1)

@[simp]
lemma MarkovPolicy1.tail_kernel {G : RiskSensitiveGame E A B} (φ : MarkovPolicy1 G) (n : ℕ) :
    φ.tail.kernel n = φ.kernel (n + 1) := rfl

/-- Prepends an initial Markov kernel `μ₀` at stage `0` to a Markov policy `φ` for Player 1. -/
def MarkovPolicy1.cons {G : RiskSensitiveGame E A B} (μ₀ : E → A → ℝ)
    (hμ₀ : ∀ i, IsProbDistOn (G.admA i) (μ₀ i)) (φ : MarkovPolicy1 G) : MarkovPolicy1 G where
  kernel | 0 => μ₀ | n + 1 => φ.kernel n
  isProbDistOn | 0 => hμ₀ | n + 1 => φ.isProbDistOn n

@[simp]
lemma MarkovPolicy1.cons_kernel_zero {G : RiskSensitiveGame E A B} (μ₀ : E → A → ℝ)
    (hμ₀ : ∀ i, IsProbDistOn (G.admA i) (μ₀ i)) (φ : MarkovPolicy1 G) :
    (MarkovPolicy1.cons μ₀ hμ₀ φ).kernel 0 = μ₀ := rfl

@[simp]
lemma MarkovPolicy1.cons_kernel_succ {G : RiskSensitiveGame E A B} (μ₀ : E → A → ℝ)
    (hμ₀ : ∀ i, IsProbDistOn (G.admA i) (μ₀ i)) (φ : MarkovPolicy1 G) (n : ℕ) :
    (MarkovPolicy1.cons μ₀ hμ₀ φ).kernel (n + 1) = φ.kernel n := rfl

@[simp]
lemma MarkovPolicy1.tail_cons {G : RiskSensitiveGame E A B} (μ₀ : E → A → ℝ)
    (hμ₀ : ∀ i, IsProbDistOn (G.admA i) (μ₀ i)) (φ : MarkovPolicy1 G) :
    (MarkovPolicy1.cons μ₀ hμ₀ φ).tail = φ := by ext n i a; rfl

/-- Embeds a stationary policy for Player 1 as a Markov policy. -/
def StationaryPolicy1.toMarkovPolicy1 {G : RiskSensitiveGame E A B}
    (φ : StationaryPolicy1 G) : MarkovPolicy1 G where
  kernel _ := φ.kernel
  isProbDistOn _ := φ.isProbDistOn

/-- Embeds a stationary policy for Player 1 as a general history-dependent policy. -/
def StationaryPolicy1.toPolicy1 {G : RiskSensitiveGame E A B}
    (φ : StationaryPolicy1 G) : Policy1 G := φ.toMarkovPolicy1.toPolicy1

lemma StationaryPolicy1.toPolicy1_def {G : RiskSensitiveGame E A B} (φ : StationaryPolicy1 G) :
    φ.toPolicy1 = φ.toMarkovPolicy1.toPolicy1 := rfl

@[simp]
lemma StationaryPolicy1.toMarkovPolicy1_kernel {G : RiskSensitiveGame E A B}
    (φ : StationaryPolicy1 G) (n : ℕ) : φ.toMarkovPolicy1.kernel n = φ.kernel := rfl

@[simp]
lemma StationaryPolicy1.toPolicy1_kernel {G : RiskSensitiveGame E A B}
    (φ : StationaryPolicy1 G) (n : ℕ) (h : History E A B n) :
    φ.toPolicy1.kernel n h = φ.kernel h.2 := rfl

@[simp]
lemma StationaryPolicy1.tail_toMarkovPolicy1 {G : RiskSensitiveGame E A B}
    (φ : StationaryPolicy1 G) : φ.toMarkovPolicy1.tail = φ.toMarkovPolicy1 := rfl

/-- Embeds a deterministic stationary policy for Player 1 as a stationary policy via Dirac
measures. -/
noncomputable def DetStationaryPolicy1.toStationaryPolicy1 {G : RiskSensitiveGame E A B}
    (f : DetStationaryPolicy1 G) : StationaryPolicy1 G := by
  classical
  exact ⟨fun i ↦ diracDist (f.act i), fun i ↦ isProbDistOn_diracDist (f.act_mem i)⟩

/-- Embeds a deterministic stationary policy for Player 1 as a Markov policy. -/
noncomputable def DetStationaryPolicy1.toMarkovPolicy1 {G : RiskSensitiveGame E A B}
    (f : DetStationaryPolicy1 G) : MarkovPolicy1 G := f.toStationaryPolicy1.toMarkovPolicy1

/-- Embeds a deterministic stationary policy for Player 1 as a general policy. -/
noncomputable def DetStationaryPolicy1.toPolicy1 {G : RiskSensitiveGame E A B}
    (f : DetStationaryPolicy1 G) : Policy1 G := f.toStationaryPolicy1.toPolicy1

lemma DetStationaryPolicy1.toStationaryPolicy1_kernel_self {G : RiskSensitiveGame E A B}
    (f : DetStationaryPolicy1 G) (i : E) :
    f.toStationaryPolicy1.kernel i (f.act i) = 1 := by
  classical simp [DetStationaryPolicy1.toStationaryPolicy1]

lemma DetStationaryPolicy1.toStationaryPolicy1_kernel_of_ne {G : RiskSensitiveGame E A B}
    (f : DetStationaryPolicy1 G) {i : E} {a : A} (ha : a ≠ f.act i) :
    f.toStationaryPolicy1.kernel i a = 0 := by
  classical simp [DetStationaryPolicy1.toStationaryPolicy1, ha]

lemma DetStationaryPolicy1.sum_kernel_mul {G : RiskSensitiveGame E A B}
    (f : DetStationaryPolicy1 G) (i : E) (g : A → ℝ) :
    ∑ a ∈ G.admA i, f.toStationaryPolicy1.kernel i a * g a = g (f.act i) := by
  classical
  rw [Finset.sum_eq_single (f.act i)]
  · rw [f.toStationaryPolicy1_kernel_self, one_mul]
  · intro a _ ha; rw [f.toStationaryPolicy1_kernel_of_ne ha, zero_mul]
  · intro hnot; exact (hnot (f.act_mem i)).elim

/-- Predicate characterizing when a Player 1 policy $\pi \in \Pi_1$ is Markov on admissible
histories. -/
def IsMarkovPolicy1 {G : RiskSensitiveGame E A B} (π : Policy1 G) : Prop :=
  ∃ φ : MarkovPolicy1 G, ∀ n h, IsAdmissibleHistory G n h → π.kernel n h = φ.kernel n h.2

/-- Predicate characterizing when a Player 1 policy $\pi \in \Pi_1$ is stationary on admissible
histories. -/
def IsStationaryPolicy1 {G : RiskSensitiveGame E A B} (π : Policy1 G) : Prop :=
  ∃ φ : StationaryPolicy1 G, ∀ n h, IsAdmissibleHistory G n h → π.kernel n h = φ.kernel h.2

/-- Predicate characterizing when a Player 1 policy $\pi \in \Pi_1$ is deterministic stationary on
admissible histories. -/
def IsDetStationaryPolicy1 {G : RiskSensitiveGame E A B} (π : Policy1 G) : Prop :=
  ∃ f : DetStationaryPolicy1 G,
    ∀ n h, IsAdmissibleHistory G n h → π.kernel n h = f.toStationaryPolicy1.kernel h.2

lemma MarkovPolicy1.isMarkovPolicy1 {G : RiskSensitiveGame E A B} (φ : MarkovPolicy1 G) :
    IsMarkovPolicy1 φ.toPolicy1 := ⟨φ, fun _ _ _ ↦ rfl⟩

lemma StationaryPolicy1.isStationaryPolicy1 {G : RiskSensitiveGame E A B}
    (φ : StationaryPolicy1 G) : IsStationaryPolicy1 φ.toPolicy1 := ⟨φ, fun _ _ _ ↦ rfl⟩

lemma IsStationaryPolicy1.isMarkovPolicy1 {G : RiskSensitiveGame E A B} {π : Policy1 G}
    (hπ : IsStationaryPolicy1 π) : IsMarkovPolicy1 π :=
  let ⟨φ, hφ⟩ := hπ; ⟨φ.toMarkovPolicy1, hφ⟩

lemma DetStationaryPolicy1.isDetStationaryPolicy1 {G : RiskSensitiveGame E A B}
    (f : DetStationaryPolicy1 G) : IsDetStationaryPolicy1 f.toPolicy1 := ⟨f, fun _ _ _ ↦ rfl⟩

lemma IsDetStationaryPolicy1.isStationaryPolicy1 {G : RiskSensitiveGame E A B} {π : Policy1 G}
    (hπ : IsDetStationaryPolicy1 π) : IsStationaryPolicy1 π :=
  let ⟨f, hf⟩ := hπ; ⟨f.toStationaryPolicy1, hf⟩

/-- Randomized history-dependent policy $\sigma \in \Pi_2$ for Player 2. -/
@[ext]
structure Policy2 (G : RiskSensitiveGame E A B) where
  /-- Decision kernel $\sigma_n(b \mid h_n)$ at stage $n$ and history $h_n$. -/
  kernel : ∀ n : ℕ, History E A B n → B → ℝ
  /-- Each $\sigma_n(\cdot \mid h_n)$ is a probability distribution supported on $B(i_n)$. -/
  isProbDistOn : ∀ n h, IsProbDistOn (G.admB h.2) (kernel n h)

/-- Markov policy $\psi \in \Pi_2^m$ for Player 2. -/
@[ext]
structure MarkovPolicy2 (G : RiskSensitiveGame E A B) where
  /-- Stage-$n$ state-dependent kernel $\psi_n(b \mid i)$. -/
  kernel : ℕ → E → B → ℝ
  /-- Each $\psi_n(\cdot \mid i)$ is a probability distribution supported on $B(i)$. -/
  isProbDistOn : ∀ n i, IsProbDistOn (G.admB i) (kernel n i)

/-- Stationary randomized policy $\psi \in \Pi_2^s$ for Player 2. -/
@[ext]
structure StationaryPolicy2 (G : RiskSensitiveGame E A B) where
  /-- Time-homogeneous state-dependent kernel $\psi(b \mid i)$. -/
  kernel : E → B → ℝ
  /-- Each $\psi(\cdot \mid i)$ is a probability distribution supported on $B(i)$. -/
  isProbDistOn : ∀ i, IsProbDistOn (G.admB i) (kernel i)

/-- Deterministic stationary policy $g \in \Pi_2^{sd}$ for Player 2. -/
@[ext]
structure DetStationaryPolicy2 (G : RiskSensitiveGame E A B) where
  /-- Action selector $g : E \to B$. -/
  act : E → B
  /-- Admissibility $g(i) \in B(i)$ at every state $i$. -/
  act_mem : ∀ i, act i ∈ G.admB i

/-- Embeds a Markov policy for Player 2 as a general history-dependent policy. -/
def MarkovPolicy2.toPolicy2 {G : RiskSensitiveGame E A B} (ψ : MarkovPolicy2 G) : Policy2 G where
  kernel n h := ψ.kernel n h.2
  isProbDistOn n h := ψ.isProbDistOn n h.2

@[simp]
lemma MarkovPolicy2.toPolicy2_kernel {G : RiskSensitiveGame E A B} (ψ : MarkovPolicy2 G)
    (n : ℕ) (h : History E A B n) : ψ.toPolicy2.kernel n h = ψ.kernel n h.2 := rfl

/-- One-step time shift $\sigma^1 = \{\psi_1, \psi_2, \dots\}$ of a Markov policy for Player 2. -/
def MarkovPolicy2.tail {G : RiskSensitiveGame E A B} (ψ : MarkovPolicy2 G) : MarkovPolicy2 G where
  kernel n := ψ.kernel (n + 1)
  isProbDistOn n := ψ.isProbDistOn (n + 1)

@[simp]
lemma MarkovPolicy2.tail_kernel {G : RiskSensitiveGame E A B} (ψ : MarkovPolicy2 G) (n : ℕ) :
    ψ.tail.kernel n = ψ.kernel (n + 1) := rfl

/-- Prepends an initial Markov kernel `ν₀` at stage `0` to a Markov policy `ψ` for Player 2. -/
def MarkovPolicy2.cons {G : RiskSensitiveGame E A B} (ν₀ : E → B → ℝ)
    (hν₀ : ∀ i, IsProbDistOn (G.admB i) (ν₀ i)) (ψ : MarkovPolicy2 G) : MarkovPolicy2 G where
  kernel | 0 => ν₀ | n + 1 => ψ.kernel n
  isProbDistOn | 0 => hν₀ | n + 1 => ψ.isProbDistOn n

@[simp]
lemma MarkovPolicy2.cons_kernel_zero {G : RiskSensitiveGame E A B} (ν₀ : E → B → ℝ)
    (hν₀ : ∀ i, IsProbDistOn (G.admB i) (ν₀ i)) (ψ : MarkovPolicy2 G) :
    (MarkovPolicy2.cons ν₀ hν₀ ψ).kernel 0 = ν₀ := rfl

@[simp]
lemma MarkovPolicy2.cons_kernel_succ {G : RiskSensitiveGame E A B} (ν₀ : E → B → ℝ)
    (hν₀ : ∀ i, IsProbDistOn (G.admB i) (ν₀ i)) (ψ : MarkovPolicy2 G) (n : ℕ) :
    (MarkovPolicy2.cons ν₀ hν₀ ψ).kernel (n + 1) = ψ.kernel n := rfl

@[simp]
lemma MarkovPolicy2.tail_cons {G : RiskSensitiveGame E A B} (ν₀ : E → B → ℝ)
    (hν₀ : ∀ i, IsProbDistOn (G.admB i) (ν₀ i)) (ψ : MarkovPolicy2 G) :
    (MarkovPolicy2.cons ν₀ hν₀ ψ).tail = ψ := by ext n i b; rfl

/-- Embeds a stationary policy for Player 2 as a Markov policy. -/
def StationaryPolicy2.toMarkovPolicy2 {G : RiskSensitiveGame E A B}
    (ψ : StationaryPolicy2 G) : MarkovPolicy2 G where
  kernel _ := ψ.kernel
  isProbDistOn _ := ψ.isProbDistOn

/-- Embeds a stationary policy for Player 2 as a general history-dependent policy. -/
def StationaryPolicy2.toPolicy2 {G : RiskSensitiveGame E A B}
    (ψ : StationaryPolicy2 G) : Policy2 G := ψ.toMarkovPolicy2.toPolicy2

lemma StationaryPolicy2.toPolicy2_def {G : RiskSensitiveGame E A B} (ψ : StationaryPolicy2 G) :
    ψ.toPolicy2 = ψ.toMarkovPolicy2.toPolicy2 := rfl

@[simp]
lemma StationaryPolicy2.toMarkovPolicy2_kernel {G : RiskSensitiveGame E A B}
    (ψ : StationaryPolicy2 G) (n : ℕ) : ψ.toMarkovPolicy2.kernel n = ψ.kernel := rfl

@[simp]
lemma StationaryPolicy2.toPolicy2_kernel {G : RiskSensitiveGame E A B}
    (ψ : StationaryPolicy2 G) (n : ℕ) (h : History E A B n) :
    ψ.toPolicy2.kernel n h = ψ.kernel h.2 := rfl

@[simp]
lemma StationaryPolicy2.tail_toMarkovPolicy2 {G : RiskSensitiveGame E A B}
    (ψ : StationaryPolicy2 G) : ψ.toMarkovPolicy2.tail = ψ.toMarkovPolicy2 := rfl

/-- Embeds a deterministic stationary policy for Player 2 as a stationary policy via Dirac
measures. -/
noncomputable def DetStationaryPolicy2.toStationaryPolicy2 {G : RiskSensitiveGame E A B}
    (g : DetStationaryPolicy2 G) : StationaryPolicy2 G := by
  classical
  exact ⟨fun i ↦ diracDist (g.act i), fun i ↦ isProbDistOn_diracDist (g.act_mem i)⟩

/-- Embeds a deterministic stationary policy for Player 2 as a Markov policy. -/
noncomputable def DetStationaryPolicy2.toMarkovPolicy2 {G : RiskSensitiveGame E A B}
    (g : DetStationaryPolicy2 G) : MarkovPolicy2 G := g.toStationaryPolicy2.toMarkovPolicy2

/-- Embeds a deterministic stationary policy for Player 2 as a general policy. -/
noncomputable def DetStationaryPolicy2.toPolicy2 {G : RiskSensitiveGame E A B}
    (g : DetStationaryPolicy2 G) : Policy2 G := g.toStationaryPolicy2.toPolicy2

lemma DetStationaryPolicy2.toStationaryPolicy2_kernel_self {G : RiskSensitiveGame E A B}
    (g : DetStationaryPolicy2 G) (i : E) :
    g.toStationaryPolicy2.kernel i (g.act i) = 1 := by
  classical simp [DetStationaryPolicy2.toStationaryPolicy2]

lemma DetStationaryPolicy2.toStationaryPolicy2_kernel_of_ne {G : RiskSensitiveGame E A B}
    (g : DetStationaryPolicy2 G) {i : E} {b : B} (hb : b ≠ g.act i) :
    g.toStationaryPolicy2.kernel i b = 0 := by
  classical simp [DetStationaryPolicy2.toStationaryPolicy2, hb]

lemma DetStationaryPolicy2.sum_kernel_mul {G : RiskSensitiveGame E A B}
    (g : DetStationaryPolicy2 G) (i : E) (f : B → ℝ) :
    ∑ b ∈ G.admB i, g.toStationaryPolicy2.kernel i b * f b = f (g.act i) := by
  classical
  rw [Finset.sum_eq_single (g.act i)]
  · rw [g.toStationaryPolicy2_kernel_self, one_mul]
  · intro b _ hb; rw [g.toStationaryPolicy2_kernel_of_ne hb, zero_mul]
  · intro hnot; exact (hnot (g.act_mem i)).elim

/-- Predicate characterizing when a Player 2 policy $\sigma \in \Pi_2$ is Markov on admissible
histories. -/
def IsMarkovPolicy2 {G : RiskSensitiveGame E A B} (σ : Policy2 G) : Prop :=
  ∃ ψ : MarkovPolicy2 G, ∀ n h, IsAdmissibleHistory G n h → σ.kernel n h = ψ.kernel n h.2

/-- Predicate characterizing when a Player 2 policy $\sigma \in \Pi_2$ is stationary on admissible
histories. -/
def IsStationaryPolicy2 {G : RiskSensitiveGame E A B} (σ : Policy2 G) : Prop :=
  ∃ ψ : StationaryPolicy2 G, ∀ n h, IsAdmissibleHistory G n h → σ.kernel n h = ψ.kernel h.2

/-- Predicate characterizing when a Player 2 policy $\sigma \in \Pi_2$ is deterministic stationary
on admissible histories. -/
def IsDetStationaryPolicy2 {G : RiskSensitiveGame E A B} (σ : Policy2 G) : Prop :=
  ∃ g : DetStationaryPolicy2 G,
    ∀ n h, IsAdmissibleHistory G n h → σ.kernel n h = g.toStationaryPolicy2.kernel h.2

lemma MarkovPolicy2.isMarkovPolicy2 {G : RiskSensitiveGame E A B} (ψ : MarkovPolicy2 G) :
    IsMarkovPolicy2 ψ.toPolicy2 := ⟨ψ, fun _ _ _ ↦ rfl⟩

lemma StationaryPolicy2.isStationaryPolicy2 {G : RiskSensitiveGame E A B}
    (ψ : StationaryPolicy2 G) : IsStationaryPolicy2 ψ.toPolicy2 := ⟨ψ, fun _ _ _ ↦ rfl⟩

lemma IsStationaryPolicy2.isMarkovPolicy2 {G : RiskSensitiveGame E A B} {σ : Policy2 G}
    (hσ : IsStationaryPolicy2 σ) : IsMarkovPolicy2 σ :=
  let ⟨ψ, hψ⟩ := hσ; ⟨ψ.toMarkovPolicy2, hψ⟩

lemma DetStationaryPolicy2.isDetStationaryPolicy2 {G : RiskSensitiveGame E A B}
    (g : DetStationaryPolicy2 G) : IsDetStationaryPolicy2 g.toPolicy2 := ⟨g, fun _ _ _ ↦ rfl⟩

lemma IsDetStationaryPolicy2.isStationaryPolicy2 {G : RiskSensitiveGame E A B} {σ : Policy2 G}
    (hσ : IsDetStationaryPolicy2 σ) : IsStationaryPolicy2 σ :=
  let ⟨g, hg⟩ := hσ; ⟨g.toStationaryPolicy2, hg⟩

/-- Every game admits at least one deterministic stationary policy for Player 1. -/
instance instNonemptyDetStationaryPolicy1 (G : RiskSensitiveGame E A B) :
    Nonempty (DetStationaryPolicy1 G) :=
  ⟨⟨fun i ↦ (G.admA_nonempty i).choose, fun i ↦ (G.admA_nonempty i).choose_spec⟩⟩

/-- Every game admits at least one stationary policy for Player 1. -/
instance instNonemptyStationaryPolicy1 (G : RiskSensitiveGame E A B) :
    Nonempty (StationaryPolicy1 G) :=
  ⟨(Classical.arbitrary (DetStationaryPolicy1 G)).toStationaryPolicy1⟩

/-- Every game admits at least one Markov policy for Player 1. -/
instance instNonemptyMarkovPolicy1 (G : RiskSensitiveGame E A B) :
    Nonempty (MarkovPolicy1 G) :=
  ⟨(Classical.arbitrary (StationaryPolicy1 G)).toMarkovPolicy1⟩

/-- Every game admits at least one history-dependent policy for Player 1. -/
instance instNonemptyPolicy1 (G : RiskSensitiveGame E A B) : Nonempty (Policy1 G) :=
  ⟨(Classical.arbitrary (MarkovPolicy1 G)).toPolicy1⟩

/-- Every game admits at least one deterministic stationary policy for Player 2. -/
instance instNonemptyDetStationaryPolicy2 (G : RiskSensitiveGame E A B) :
    Nonempty (DetStationaryPolicy2 G) :=
  ⟨⟨fun i ↦ (G.admB_nonempty i).choose, fun i ↦ (G.admB_nonempty i).choose_spec⟩⟩

/-- Every game admits at least one stationary policy for Player 2. -/
instance instNonemptyStationaryPolicy2 (G : RiskSensitiveGame E A B) :
    Nonempty (StationaryPolicy2 G) :=
  ⟨(Classical.arbitrary (DetStationaryPolicy2 G)).toStationaryPolicy2⟩

/-- Every game admits at least one Markov policy for Player 2. -/
instance instNonemptyMarkovPolicy2 (G : RiskSensitiveGame E A B) :
    Nonempty (MarkovPolicy2 G) :=
  ⟨(Classical.arbitrary (StationaryPolicy2 G)).toMarkovPolicy2⟩

/-- Every game admits at least one history-dependent policy for Player 2. -/
instance instNonemptyPolicy2 (G : RiskSensitiveGame E A B) : Nonempty (Policy2 G) :=
  ⟨(Classical.arbitrary (MarkovPolicy2 G)).toPolicy2⟩

/-- One-step state transition probability from `i` to `i₁` at stage `0` under Markov policies
`(φ, ψ)`. -/
noncomputable def markovStepZeroProb (G : RiskSensitiveGame E A B)
    (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G) (i i₁ : E) : ℝ :=
  ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, φ.kernel 0 i a * ψ.kernel 0 i b * G.transProb i a b i₁

lemma markovStepZeroProb_apply (G : RiskSensitiveGame E A B)
    (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G) (i i₁ : E) :
    markovStepZeroProb G φ ψ i i₁ =
      ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, φ.kernel 0 i a * ψ.kernel 0 i b * G.transProb i a b i₁ := rfl

lemma markovStepZeroProb_nonneg (G : RiskSensitiveGame E A B)
    (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G) (i i₁ : E) :
    0 ≤ markovStepZeroProb G φ ψ i i₁ :=
  Finset.sum_nonneg fun a ha ↦ Finset.sum_nonneg fun b hb ↦
    mul_nonneg (mul_nonneg ((φ.isProbDistOn 0 i).nonneg a) ((ψ.isProbDistOn 0 i).nonneg b))
      (G.transProb_nonneg i a ha b hb i₁)

lemma sum_markovStepZeroProb_eq_one (G : RiskSensitiveGame E A B)
    (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G) (i : E) :
    ∑ i₁ : E, markovStepZeroProb G φ ψ i i₁ = 1 := by
  unfold markovStepZeroProb
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ)]
  have h1 : ∀ a ∈ G.admA i, ∀ b ∈ G.admB i,
      ∑ i₁ : E, φ.kernel 0 i a * ψ.kernel 0 i b * G.transProb i a b i₁ =
        φ.kernel 0 i a * ψ.kernel 0 i b := fun a ha b hb ↦ by
    rw [← Finset.mul_sum, G.transProb_sum_eq_one i a ha b hb, mul_one]
  calc
    ∑ a ∈ G.admA i, ∑ b ∈ G.admB i,
        ∑ i₁ : E, φ.kernel 0 i a * ψ.kernel 0 i b * G.transProb i a b i₁
      = ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, φ.kernel 0 i a * ψ.kernel 0 i b :=
        Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ h1 a ha b hb
    _ = ∑ a ∈ G.admA i, φ.kernel 0 i a * ∑ b ∈ G.admB i, ψ.kernel 0 i b := by
        simp_rw [← Finset.mul_sum]
    _ = 1 := by
        simp_rw [(ψ.isProbDistOn 0 i).sum_mem_eq_one, mul_one]
        exact (φ.isProbDistOn 0 i).sum_mem_eq_one

/-- State transition matrix $P^{\varphi,\psi}(i, j) = \sum_{a \in A(i)} \sum_{b \in B(i)}
\varphi(a \mid i)\psi(b \mid i)P(j \mid i, a, b)$ induced by a stationary policy pair
$(\varphi, \psi) \in \Pi_1^s \times \Pi_2^s$. -/
noncomputable def stationaryTransMatrix (G : RiskSensitiveGame E A B)
    (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G) : Matrix E E ℝ :=
  Matrix.of fun i j ↦
    ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, φ.kernel i a * ψ.kernel i b * G.transProb i a b j

@[simp]
lemma stationaryTransMatrix_apply (G : RiskSensitiveGame E A B)
    (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G) (i j : E) :
    stationaryTransMatrix G φ ψ i j =
      ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, φ.kernel i a * ψ.kernel i b * G.transProb i a b j := rfl

lemma stationaryTransMatrix_nonneg (G : RiskSensitiveGame E A B)
    (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G) (i j : E) :
    0 ≤ stationaryTransMatrix G φ ψ i j :=
  markovStepZeroProb_nonneg G φ.toMarkovPolicy1 ψ.toMarkovPolicy2 i j

lemma stationaryTransMatrix_row_sum_eq_one (G : RiskSensitiveGame E A B)
    (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G) (i : E) :
    ∑ j : E, stationaryTransMatrix G φ ψ i j = 1 :=
  sum_markovStepZeroProb_eq_one G φ.toMarkovPolicy1 ψ.toMarkovPolicy2 i

lemma stationaryTransMatrix_det_apply (G : RiskSensitiveGame E A B)
    (f : DetStationaryPolicy1 G) (g : DetStationaryPolicy2 G) (i j : E) :
    stationaryTransMatrix G f.toStationaryPolicy1 g.toStationaryPolicy2 i j =
      G.transProb i (f.act i) (g.act i) j := by
  rw [stationaryTransMatrix_apply]
  have h1 : ∀ a ∈ G.admA i,
      ∑ b ∈ G.admB i, f.toStationaryPolicy1.kernel i a * g.toStationaryPolicy2.kernel i b *
          G.transProb i a b j =
        f.toStationaryPolicy1.kernel i a * G.transProb i a (g.act i) j := fun a _ ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [g.sum_kernel_mul]
  rw [Finset.sum_congr rfl h1, f.sum_kernel_mul]

end Policies

end Papers.arxiv_2505_04546
