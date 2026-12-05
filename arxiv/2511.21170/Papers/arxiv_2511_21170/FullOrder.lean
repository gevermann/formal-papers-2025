module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, Sayinath Udupa N. V., B. R.
   Rakshith, "Secure coalitions in graphs", arXiv:2511.21170, https://arxiv.org/abs/2511.21170.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2511_21170.Defs

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Graphs Achieving Full-Order Secure Coalition Number

Characterizations of finite graphs $G$ of order $n = |V(G)|$ satisfying $\mathrm{SEC}(G) = n$,
including the general pairwise secure-domination criterion, the four neighborhood-partition
families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_4$, connected counterexamples
and sharp repaired theorems for the connected case, and exact characterizations for disconnected
graphs and graphs of minimum degree zero, proved under standard Lean axioms.

## Main declarations

- **General pairwise characterization**:
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_iff`.
- **Families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_4$**:
  `Papers.arxiv_2511_21170.IsIndepLeTwoOn`,
  `Papers.arxiv_2511_21170.isIndepLeTwoOn_def`,
  `Papers.arxiv_2511_21170.isIndepLeTwoOn_iff`,
  `Papers.arxiv_2511_21170.IsFamily1At`,
  `Papers.arxiv_2511_21170.isFamily1At_def`,
  `Papers.arxiv_2511_21170.isFamily1At_iff`,
  `Papers.arxiv_2511_21170.IsFamily2At`,
  `Papers.arxiv_2511_21170.isFamily2At_def`,
  `Papers.arxiv_2511_21170.isFamily2At_iff`,
  `Papers.arxiv_2511_21170.IsFamily3At`,
  `Papers.arxiv_2511_21170.isFamily3At_def`,
  `Papers.arxiv_2511_21170.isFamily3At_iff`,
  `Papers.arxiv_2511_21170.IsFamily4At`,
  `Papers.arxiv_2511_21170.isFamily4At_def`,
  `Papers.arxiv_2511_21170.isFamily4At_iff`,
  `Papers.arxiv_2511_21170.InFamily1`,
  `Papers.arxiv_2511_21170.inFamily1_def`,
  `Papers.arxiv_2511_21170.inFamily1_iff`,
  `Papers.arxiv_2511_21170.InFamily2`,
  `Papers.arxiv_2511_21170.inFamily2_def`,
  `Papers.arxiv_2511_21170.inFamily2_iff`,
  `Papers.arxiv_2511_21170.InFamily3`,
  `Papers.arxiv_2511_21170.inFamily3_def`,
  `Papers.arxiv_2511_21170.inFamily3_iff`,
  `Papers.arxiv_2511_21170.InFamily4`,
  `Papers.arxiv_2511_21170.inFamily4_def`,
  `Papers.arxiv_2511_21170.inFamily4_iff`,
  `Papers.arxiv_2511_21170.IsFamily3At.isFamily2At`,
  `Papers.arxiv_2511_21170.IsFamily2At.isFamily1At_of_isIndepLeTwoOn`,
  `Papers.arxiv_2511_21170.IsFamily3At.isFamily1At_of_isIndepLeTwoOn`.
- **Connected counterexamples to the literal family equivalence**:
  - `Papers.arxiv_2511_21170.wheelSix`,
    `Papers.arxiv_2511_21170.wheelSix_connected`,
    `Papers.arxiv_2511_21170.wheelSix_ne_top`,
    `Papers.arxiv_2511_21170.secCoalitionNumber_wheelSix`,
    `Papers.arxiv_2511_21170.not_inFamilies_wheelSix`.
  - `Papers.arxiv_2511_21170.f3Counterexample`,
    `Papers.arxiv_2511_21170.f3Counterexample_connected`,
    `Papers.arxiv_2511_21170.isFamily2At_and_isFamily3At_f3Counterexample_of_minDegree`,
    `Papers.arxiv_2511_21170.inFamily2_f3Counterexample`,
    `Papers.arxiv_2511_21170.inFamily3_f3Counterexample`,
    `Papers.arxiv_2511_21170.secCoalitionNumber_f3Counterexample_lt_card`.
  - `Papers.arxiv_2511_21170.f1Counterexample`,
    `Papers.arxiv_2511_21170.f1Counterexample_connected`,
    `Papers.arxiv_2511_21170.isFamily1At_f1Counterexample_of_minDegree`,
    `Papers.arxiv_2511_21170.inFamily1_f1Counterexample`,
    `Papers.arxiv_2511_21170.secCoalitionNumber_f1Counterexample_lt_card`.
- **Sharp repaired structural and sufficiency theorems**:
  `Papers.arxiv_2511_21170.structural_of_secCoalitionNumber_eq_card`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_of_isFamily4At`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_of_inFamily4`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_of_isFamily2At_of_isIndepLeTwoOn`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_of_inFamily2_of_indepLeTwo`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_of_inFamily3_of_indepLeTwo`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_of_isFamily1At_of_isClique_full`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_of_inFamily1_of_isClique_full`.
- **Connected non-complete witnesses for the repaired families**:
  `Papers.arxiv_2511_21170.f4Witness`,
  `Papers.arxiv_2511_21170.f4Witness_connected_and_inFamily4`,
  `Papers.arxiv_2511_21170.f23Witness`, `Papers.arxiv_2511_21170.f23Witness_repaired_families`,
  `Papers.arxiv_2511_21170.f1Witness`, `Papers.arxiv_2511_21170.f1Witness_repaired_family1`.
- **Disconnected graphs and minimum-degree-zero graphs**:
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_iff_of_not_connected`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_iff_of_minDegree_eq_zero`.

## Source correspondence

Corresponds to Section 3 of `securecoalitioningraphsupdated.tex`
(`arXiv:2511.21170`, lines 265–389):
- Complete-graph observation (line 267) and pairwise criterion:
  `secCoalitionNumber_eq_card_iff`.
- Definitions of $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_4$ (lines 269–288):
  `IsIndepLeTwoOn`, `IsFamily1At`–`IsFamily4At`, `InFamily1`–`InFamily4`.
- Theorem 3.1 (`\label{nsecnumber}`, lines 289–352): analyzed via connected counterexamples
  `wheelSix`, `f3Counterexample`, and `f1Counterexample`, together with the sharp structural
  necessity theorem `structural_of_secCoalitionNumber_eq_card` and repaired sufficiency theorems
  `secCoalitionNumber_eq_card_of_isFamily4At`, `secCoalitionNumber_eq_card_of_inFamily4`,
  `secCoalitionNumber_eq_card_of_isFamily2At_of_isIndepLeTwoOn`,
  `secCoalitionNumber_eq_card_of_inFamily2_of_indepLeTwo`,
  `secCoalitionNumber_eq_card_of_inFamily3_of_indepLeTwo`,
  `secCoalitionNumber_eq_card_of_isFamily1At_of_isClique_full`, and
  `secCoalitionNumber_eq_card_of_inFamily1_of_isClique_full`.
- Theorem 3.2 (lines 353–376): `secCoalitionNumber_eq_card_iff_of_not_connected`.
- Corollary 3.3 (lines 380–389): `secCoalitionNumber_eq_card_iff_of_minDegree_eq_zero`.

## Formalization Notes

In `arXiv:2511.21170` (Section 3, Theorem 3.1, lines 289–352), the literal
equivalence stating that a connected graph $G$ of order $n$ satisfies $\mathrm{SEC}(G) = n$ if and
only if $G \in \mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3 \cup \mathcal{F}_4$ does not
hold in either direction as written:
1. For the forward direction, beside complete graphs $K_n$ (where $Q = V(G) \setminus N[v]$ is
   empty so $G \notin \mathcal{F}_4$), the non-complete connected wheel $W_6 = K_1 + C_5$ of order
   $6$ satisfies $\mathrm{SEC}(W_6) = 6$, yet for every vertex $v$ of minimum degree
   $\delta(W_6) = 3$, its open neighborhood $P = N(v)$ contains two nonadjacent rim neighbors each
   missing a vertex of $Q$, so
   $W_6 \notin \mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3 \cup \mathcal{F}_4$
   (`wheelSix`, `secCoalitionNumber_wheelSix`, `not_inFamilies_wheelSix`). In Subcase 3.1
   (line 329), the assertion that $\{v_{q_1}, w\}$ fails to dominate $\{v_1, v_2\}$ for $w \in P$
   overlooks the case where $w$ (such as the hub of $W_6$) is adjacent to both $v_1$ and $v_2$.
   The sharp necessary conditions valid around every vertex $v$ when $G \neq K_n$ and
   $\mathrm{SEC}(G) = n$ are proved in `structural_of_secCoalitionNumber_eq_card`.
2. For the reverse direction on $\mathcal{F}_2$ and $\mathcal{F}_3$, the definitions of
   $\mathcal{F}_2$ and $\mathcal{F}_3$ (lines 282–285) omit the bound $\alpha(G[P]) \le 2$
   (`IsIndepLeTwoOn G P`) required in Case 2 (line 307) when swapping a vertex of $Q$ with a
   vertex of $P$. A $7$-vertex connected graph with unique minimum-degree vertex $v$ ($\delta = 3$),
   $G[P] \cong \overline{K}_3$, $G[Q] \cong K_3$, and complete join between $P$ and $Q$ belongs to
   $\mathcal{F}_2 \cap \mathcal{F}_3$ at its unique minimum-degree vertex yet satisfies
   $\mathrm{SEC}(G) < 7$ (`f3Counterexample`, `inFamily2_f3Counterexample`,
   `inFamily3_f3Counterexample`, `secCoalitionNumber_f3Counterexample_lt_card`). Restoring
   `IsIndepLeTwoOn G (G.neighborSet v)` repairs sufficiency for both $\mathcal{F}_2$ and
   $\mathcal{F}_3$ (`secCoalitionNumber_eq_card_of_isFamily2At_of_isIndepLeTwoOn`,
   `secCoalitionNumber_eq_card_of_inFamily2_of_indepLeTwo`,
   `secCoalitionNumber_eq_card_of_inFamily3_of_indepLeTwo`), while $\mathcal{F}_4$ is
   unconditionally sufficient (`secCoalitionNumber_eq_card_of_inFamily4`).
3. For the reverse direction on $\mathcal{F}_1$ (lines 348–349), pairing a vertex $x \in P$ that
   misses both $Q$ and $y \in P$ with $\{y\}$ requires $\{y\}$ to remain dominating on the subset
   of $P$ adjacent to all of $Q$ after swapping $x$ with another vertex $x' \in P$ missing $Q$. A
   $13$-vertex connected graph in $\mathcal{F}_1$ at its unique minimum-degree vertex ($\delta = 6$)
   satisfies $\mathrm{SEC}(G) < 13$ (`f1Counterexample`, `inFamily1_f1Counterexample`,
   `secCoalitionNumber_f1Counterexample_lt_card`), whereas requiring the subset of $P$ adjacent to
   all of $Q$ to form a clique repairs sufficiency
   (`secCoalitionNumber_eq_card_of_isFamily1At_of_isClique_full`,
   `secCoalitionNumber_eq_card_of_inFamily1_of_isClique_full`).
-/

@[expose] public section

namespace Papers.arxiv_2511_21170

/-! ### 1. Exact Pairwise Characterization of $\mathrm{SEC}(G) = |V|$ -/

section PairwiseCharacterization

variable {V : Type*}

/-- A finite graph `G` satisfies $\mathrm{SEC}(G) = |V|$ if and only if either `G = ⊤` is complete
or every vertex `x` admits a distinct partner `y ≠ x` such that `{x, y}` is a secure dominating set
of `G`. -/
theorem secCoalitionNumber_eq_card_iff [Fintype V] (G : SimpleGraph V) :
    secCoalitionNumber G = Fintype.card V ↔
      G = ⊤ ∨ ∀ x : V, ∃ y : V, y ≠ x ∧ IsSecureDominatingSet G ({x, y} : Set V) := by
  by_cases hG : G = ⊤
  · subst hG
    simp [secCoalitionNumber_top]
  · rw [secCoalitionNumber_eq_card_iff_of_ne_top hG]
    refine ⟨fun h ↦ Or.inr fun x ↦ ?_, fun h x ↦ ?_⟩
    · obtain ⟨y, hxy, hsd⟩ := h x
      exact ⟨y, hxy.symm, hsd⟩
    · rcases h with rfl | h'
      · exact absurd rfl hG
      · obtain ⟨y, hyx, hsd⟩ := h' x
        exact ⟨y, hyx.symm, hsd⟩

end PairwiseCharacterization

/-! ### 2. Families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_4$ -/

section Families

variable {V : Type*}

/-- No vertex of `S` is nonadjacent to two mutually nonadjacent vertices of `S`; equivalently,
every three pairwise distinct vertices in `S` span at least one edge of `G` ($\alpha(G[S]) \le 2$).
-/
def IsIndepLeTwoOn (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

lemma isIndepLeTwoOn_def (G : SimpleGraph V) (S : Set V) :
    IsIndepLeTwoOn G S =
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) := rfl

@[simp, grind =]
lemma isIndepLeTwoOn_iff (G : SimpleGraph V) (S : Set V) :
    IsIndepLeTwoOn G S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := Iff.rfl

lemma IsIndepLeTwoOn.of_isClique {G : SimpleGraph V} {S : Set V} (h : G.IsClique S) :
    IsIndepLeTwoOn G S :=
  fun _ ha _ hb _ _ hab _ _ ↦ Or.inl (h ha hb hab)

/-- Local conditions for family $\mathcal{F}_1$ centered at vertex `v`, with $P = N(v)$ and
$Q = V \setminus N[v]$: $G[Q]$ is complete, $G[P]$ is not complete, whenever $x \in P$ misses at
least one vertex of $Q$ every $y \in P \setminus \{x\}$ nonadjacent to $x$ is adjacent to all of
$Q$, and $\alpha(G[P]) \le 2$. -/
def IsFamily1At (G : SimpleGraph V) (v : V) : Prop :=
  G.IsClique (G.closedNeighborSet v)ᶜ ∧
    ¬ G.IsClique (G.neighborSet v) ∧
    (∀ x ∈ G.neighborSet v, (∃ q ∈ (G.closedNeighborSet v)ᶜ, ¬ G.Adj x q) →
      ∀ y ∈ G.neighborSet v, y ≠ x → ¬ G.Adj x y →
        ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj y q) ∧
    IsIndepLeTwoOn G (G.neighborSet v)

lemma isFamily1At_def (G : SimpleGraph V) (v : V) :
    IsFamily1At G v =
      (G.IsClique (G.closedNeighborSet v)ᶜ ∧
        ¬ G.IsClique (G.neighborSet v) ∧
        (∀ x ∈ G.neighborSet v, (∃ q ∈ (G.closedNeighborSet v)ᶜ, ¬ G.Adj x q) →
          ∀ y ∈ G.neighborSet v, y ≠ x → ¬ G.Adj x y →
            ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj y q) ∧
        IsIndepLeTwoOn G (G.neighborSet v)) := rfl

@[simp, grind =]
lemma isFamily1At_iff (G : SimpleGraph V) (v : V) :
    IsFamily1At G v ↔
      G.IsClique (G.closedNeighborSet v)ᶜ ∧
        ¬ G.IsClique (G.neighborSet v) ∧
        (∀ x ∈ G.neighborSet v, (∃ q ∈ (G.closedNeighborSet v)ᶜ, ¬ G.Adj x q) →
          ∀ y ∈ G.neighborSet v, y ≠ x → ¬ G.Adj x y →
            ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj y q) ∧
        IsIndepLeTwoOn G (G.neighborSet v) := Iff.rfl

/-- Local conditions for family $\mathcal{F}_2$ centered at vertex `v`, with $P = N(v)$ and
$Q = V \setminus N[v]$: $G[Q]$ is complete, $G[P]$ is not complete, and every vertex of $P$
nonadjacent to at least one vertex of $Q$ is adjacent to every other vertex of $P$. -/
def IsFamily2At (G : SimpleGraph V) (v : V) : Prop :=
  G.IsClique (G.closedNeighborSet v)ᶜ ∧
    ¬ G.IsClique (G.neighborSet v) ∧
    (∀ x ∈ G.neighborSet v, (∃ q ∈ (G.closedNeighborSet v)ᶜ, ¬ G.Adj x q) →
      ∀ y ∈ G.neighborSet v, y ≠ x → G.Adj x y)

lemma isFamily2At_def (G : SimpleGraph V) (v : V) :
    IsFamily2At G v =
      (G.IsClique (G.closedNeighborSet v)ᶜ ∧
        ¬ G.IsClique (G.neighborSet v) ∧
        (∀ x ∈ G.neighborSet v, (∃ q ∈ (G.closedNeighborSet v)ᶜ, ¬ G.Adj x q) →
          ∀ y ∈ G.neighborSet v, y ≠ x → G.Adj x y)) := rfl

@[simp, grind =]
lemma isFamily2At_iff (G : SimpleGraph V) (v : V) :
    IsFamily2At G v ↔
      G.IsClique (G.closedNeighborSet v)ᶜ ∧
        ¬ G.IsClique (G.neighborSet v) ∧
        (∀ x ∈ G.neighborSet v, (∃ q ∈ (G.closedNeighborSet v)ᶜ, ¬ G.Adj x q) →
          ∀ y ∈ G.neighborSet v, y ≠ x → G.Adj x y) := Iff.rfl

/-- Local conditions for family $\mathcal{F}_3$ centered at vertex `v`, with $P = N(v)$ and
$Q = V \setminus N[v]$: $G[Q]$ is complete, $G[P]$ is not complete, and every vertex of $P$ is
adjacent to every vertex of $Q$. -/
def IsFamily3At (G : SimpleGraph V) (v : V) : Prop :=
  G.IsClique (G.closedNeighborSet v)ᶜ ∧
    ¬ G.IsClique (G.neighborSet v) ∧
    (∀ x ∈ G.neighborSet v, ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj x q)

lemma isFamily3At_def (G : SimpleGraph V) (v : V) :
    IsFamily3At G v =
      (G.IsClique (G.closedNeighborSet v)ᶜ ∧
        ¬ G.IsClique (G.neighborSet v) ∧
        (∀ x ∈ G.neighborSet v, ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj x q)) := rfl

@[simp, grind =]
lemma isFamily3At_iff (G : SimpleGraph V) (v : V) :
    IsFamily3At G v ↔
      G.IsClique (G.closedNeighborSet v)ᶜ ∧
        ¬ G.IsClique (G.neighborSet v) ∧
        (∀ x ∈ G.neighborSet v, ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj x q) := Iff.rfl

/-- Local conditions for family $\mathcal{F}_4$ centered at vertex `v`, with $P = N(v)$ and
$Q = V \setminus N[v]$: $G[Q]$ is complete, $G[P]$ is complete, and at least one vertex of $P$ is
adjacent to at least one vertex of $Q$. -/
def IsFamily4At (G : SimpleGraph V) (v : V) : Prop :=
  G.IsClique (G.closedNeighborSet v)ᶜ ∧
    G.IsClique (G.neighborSet v) ∧
    (∃ x ∈ G.neighborSet v, ∃ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj x q)

lemma isFamily4At_def (G : SimpleGraph V) (v : V) :
    IsFamily4At G v =
      (G.IsClique (G.closedNeighborSet v)ᶜ ∧
        G.IsClique (G.neighborSet v) ∧
        (∃ x ∈ G.neighborSet v, ∃ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj x q)) := rfl

@[simp, grind =]
lemma isFamily4At_iff (G : SimpleGraph V) (v : V) :
    IsFamily4At G v ↔
      G.IsClique (G.closedNeighborSet v)ᶜ ∧
        G.IsClique (G.neighborSet v) ∧
        (∃ x ∈ G.neighborSet v, ∃ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj x q) := Iff.rfl

/-- Membership in family $\mathcal{F}_1$: there exists a vertex `v` of minimum degree satisfying
`IsFamily1At G v`. -/
def InFamily1 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v : V, G.degree v = G.minDegree ∧ IsFamily1At G v

lemma inFamily1_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    InFamily1 G = (∃ v : V, G.degree v = G.minDegree ∧ IsFamily1At G v) := rfl

@[simp, grind =]
lemma inFamily1_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    InFamily1 G ↔ ∃ v : V, G.degree v = G.minDegree ∧ IsFamily1At G v := Iff.rfl

/-- Membership in family $\mathcal{F}_2$: there exists a vertex `v` of minimum degree satisfying
`IsFamily2At G v`. -/
def InFamily2 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v : V, G.degree v = G.minDegree ∧ IsFamily2At G v

lemma inFamily2_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    InFamily2 G = (∃ v : V, G.degree v = G.minDegree ∧ IsFamily2At G v) := rfl

@[simp, grind =]
lemma inFamily2_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    InFamily2 G ↔ ∃ v : V, G.degree v = G.minDegree ∧ IsFamily2At G v := Iff.rfl

/-- Membership in family $\mathcal{F}_3$: there exists a vertex `v` of minimum degree satisfying
`IsFamily3At G v`. -/
def InFamily3 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v : V, G.degree v = G.minDegree ∧ IsFamily3At G v

lemma inFamily3_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    InFamily3 G = (∃ v : V, G.degree v = G.minDegree ∧ IsFamily3At G v) := rfl

@[simp, grind =]
lemma inFamily3_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    InFamily3 G ↔ ∃ v : V, G.degree v = G.minDegree ∧ IsFamily3At G v := Iff.rfl

/-- Membership in family $\mathcal{F}_4$: there exists a vertex `v` of minimum degree satisfying
`IsFamily4At G v`. -/
def InFamily4 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v : V, G.degree v = G.minDegree ∧ IsFamily4At G v

lemma inFamily4_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    InFamily4 G = (∃ v : V, G.degree v = G.minDegree ∧ IsFamily4At G v) := rfl

@[simp, grind =]
lemma inFamily4_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    InFamily4 G ↔ ∃ v : V, G.degree v = G.minDegree ∧ IsFamily4At G v := Iff.rfl

/-- Every vertex satisfying `IsFamily3At` vacuously satisfies `IsFamily2At`. -/
lemma IsFamily3At.isFamily2At {G : SimpleGraph V} {v : V} (h : IsFamily3At G v) :
    IsFamily2At G v :=
  ⟨h.1, h.2.1, fun x hx ⟨q, hq, hnq⟩ ↦ absurd (h.2.2 x hx q hq) hnq⟩

/-- Under `IsIndepLeTwoOn G (G.neighborSet v)`, `IsFamily2At G v` implies `IsFamily1At G v`. -/
lemma IsFamily2At.isFamily1At_of_isIndepLeTwoOn {G : SimpleGraph V} {v : V}
    (h : IsFamily2At G v) (hind : IsIndepLeTwoOn G (G.neighborSet v)) :
    IsFamily1At G v :=
  ⟨h.1, h.2.1, fun x hx hxq y hy hyx hnxy ↦ absurd (h.2.2 x hx hxq y hy hyx) hnxy, hind⟩

/-- Under `IsIndepLeTwoOn G (G.neighborSet v)`, `IsFamily3At G v` implies `IsFamily1At G v`. -/
lemma IsFamily3At.isFamily1At_of_isIndepLeTwoOn {G : SimpleGraph V} {v : V}
    (h : IsFamily3At G v) (hind : IsIndepLeTwoOn G (G.neighborSet v)) :
    IsFamily1At G v :=
  h.isFamily2At.isFamily1At_of_isIndepLeTwoOn hind

end Families

/-! ### 3. Connected Counterexamples to the Literal Family Equivalence -/

section Counterexamples

/-- The $6$-vertex wheel graph $W_6 = K_1 + C_5$ on `Fin 6`, with hub vertex `0` adjacent to all
rim vertices `1, 2, 3, 4, 5` and rim cycle `(1, 2, 3, 4, 5)`. -/
def wheelSix : SimpleGraph (Fin 6) where
  Adj i j :=
    i ≠ j ∧
      (i.val = 0 ∨ j.val = 0 ∨
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 1 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h0 | h0 | h1 | h1 | ⟨h1, h5⟩ | ⟨h5, h1⟩
    · exact Or.inr (Or.inl h0)
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h5⟩))))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelWheelSixAdj : DecidableRel wheelSix.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧
    (i.val = 0 ∨ j.val = 0 ∨
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 1 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 1))))

/-- The wheel graph `wheelSix` is connected. -/
theorem wheelSix_connected : wheelSix.Connected := by
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨0, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw
    exact SimpleGraph.Reachable.rfl
  · refine SimpleGraph.Adj.reachable ?_
    fin_cases w <;> first | exact absurd rfl hw | decide

/-- The wheel graph `wheelSix` is not complete (`1` and `3` are nonadjacent). -/
theorem wheelSix_ne_top : wheelSix ≠ ⊤ := by
  intro h
  have hadj : wheelSix.Adj 1 3 := by rw [h]; decide
  exact absurd hadj (by decide)

private lemma wheelSix_minDegree : wheelSix.minDegree = 3 := by
  refine le_antisymm ?_ ?_
  · exact (wheelSix.minDegree_le_degree 1).trans (by decide)
  · refine wheelSix.le_minDegree_of_forall_le_degree 3 fun v ↦ ?_
    fin_cases v <;> decide

/-- The wheel graph $W_6$ achieves full-order secure coalition number $\mathrm{SEC}(W_6) = 6$. -/
theorem secCoalitionNumber_wheelSix : secCoalitionNumber wheelSix = 6 := by
  change secCoalitionNumber wheelSix = Fintype.card (Fin 6)
  rw [secCoalitionNumber_eq_card_iff_of_ne_top wheelSix_ne_top]
  intro v
  by_cases hv : v = 0
  · subst hv
    refine ⟨1, by decide, ?_⟩
    have hfin : ({(0 : Fin 6), 1} : Set (Fin 6)) = (({0, 1} : Finset (Fin 6)) : Set (Fin 6)) := by
      simp
    rw [hfin]
    decide
  · refine ⟨0, hv, ?_⟩
    have hfin : ({v, 0} : Set (Fin 6)) = (({v, 0} : Finset (Fin 6)) : Set (Fin 6)) := by simp
    rw [hfin]
    fin_cases v <;> first | exact absurd rfl hv | decide

private lemma not_isFamily_at_rim_wheelSix {v : Fin 6} (hv : v ≠ 0) :
    ¬ IsFamily1At wheelSix v ∧ ¬ IsFamily2At wheelSix v ∧
      ¬ IsFamily3At wheelSix v ∧ ¬ IsFamily4At wheelSix v := by
  have hwitness :
      ∃ a b q q' : Fin 6,
        wheelSix.Adj v a ∧ wheelSix.Adj v b ∧
        (q ≠ v ∧ ¬ wheelSix.Adj v q) ∧ (q' ≠ v ∧ ¬ wheelSix.Adj v q') ∧
        a ≠ b ∧ ¬ wheelSix.Adj a b ∧ ¬ wheelSix.Adj a q ∧ ¬ wheelSix.Adj b q' := by
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨2, 5, 4, 3, by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
        by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 3, 4, 5, by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
        by decide, by decide, by decide, by decide⟩
    · exact ⟨2, 4, 5, 1, by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
        by decide, by decide, by decide, by decide⟩
    · exact ⟨3, 5, 1, 2, by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
        by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 4, 3, 2, by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
        by decide, by decide, by decide, by decide⟩
  obtain ⟨a, b, q, q', ha, hb, hq, hq', hab, hnab, hnaq, hnbq'⟩ := hwitness
  have hq_mem : q ∈ (wheelSix.closedNeighborSet v)ᶜ := by simp [hq.1, hq.2]
  have hq'_mem : q' ∈ (wheelSix.closedNeighborSet v)ᶜ := by simp [hq'.1, hq'.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hf1
    exact hnbq' (hf1.2.2.1 a ha ⟨q, hq_mem, hnaq⟩ b hb hab.symm hnab q' hq'_mem)
  · intro hf2
    exact hnab (hf2.2.2 a ha ⟨q, hq_mem, hnaq⟩ b hb hab.symm)
  · intro hf3
    exact hnaq (hf3.2.2 a ha q hq_mem)
  · intro hf4
    exact hnab (hf4.2.1 ha hb hab)

/-- Although `wheelSix` is connected, non-complete, and satisfies $\mathrm{SEC}(W_6) = 6$, it
belongs to none of the four families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_4$.
-/
theorem not_inFamilies_wheelSix :
    ¬ InFamily1 wheelSix ∧ ¬ InFamily2 wheelSix ∧
      ¬ InFamily3 wheelSix ∧ ¬ InFamily4 wheelSix := by
  have hmin : ∀ v : Fin 6, wheelSix.degree v = wheelSix.minDegree → v ≠ 0 := by
    intro v hdeg rfl
    rw [wheelSix_minDegree] at hdeg
    exact absurd hdeg (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨v, hdeg, hf⟩
    exact (not_isFamily_at_rim_wheelSix (hmin v hdeg)).1 hf
  · rintro ⟨v, hdeg, hf⟩
    exact (not_isFamily_at_rim_wheelSix (hmin v hdeg)).2.1 hf
  · rintro ⟨v, hdeg, hf⟩
    exact (not_isFamily_at_rim_wheelSix (hmin v hdeg)).2.2.1 hf
  · rintro ⟨v, hdeg, hf⟩
    exact (not_isFamily_at_rim_wheelSix (hmin v hdeg)).2.2.2 hf

/-- A $7$-vertex connected graph on `Fin 7` in which `{0, 1, 2}` induces $K_3$, vertex `3` is
adjacent exclusively to `{4, 5, 6}`, `{4, 5, 6}` is an independent set, and every vertex in
`{4, 5, 6}` is adjacent to every vertex in `{0, 1, 2}`. Vertex `3` is the unique vertex of minimum
degree `3`. -/
def f3Counterexample : SimpleGraph (Fin 7) where
  Adj i j :=
    i ≠ j ∧
      ((i.val < 3 ∧ j.val < 3) ∨
        (i = 3 ∧ 4 ≤ j.val) ∨ (j = 3 ∧ 4 ≤ i.val) ∨
        (i.val < 3 ∧ 4 ≤ j.val) ∨ (j.val < 3 ∧ 4 ≤ i.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelF3CounterexampleAdj : DecidableRel f3Counterexample.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧
    ((i.val < 3 ∧ j.val < 3) ∨
      (i = 3 ∧ 4 ≤ j.val) ∨ (j = 3 ∧ 4 ≤ i.val) ∨
      (i.val < 3 ∧ 4 ≤ j.val) ∨ (j.val < 3 ∧ 4 ≤ i.val))))

/-- The graph `f3Counterexample` is connected. -/
theorem f3Counterexample_connected : f3Counterexample.Connected := by
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨4, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Reachable.rfl
  · exact (SimpleGraph.Adj.reachable (by decide : f3Counterexample.Adj 4 3)).trans
      (SimpleGraph.Adj.reachable (by decide : f3Counterexample.Adj 3 5))
  · exact (SimpleGraph.Adj.reachable (by decide : f3Counterexample.Adj 4 3)).trans
      (SimpleGraph.Adj.reachable (by decide : f3Counterexample.Adj 3 6))

private lemma f3Counterexample_minDegree : f3Counterexample.minDegree = 3 := by
  refine le_antisymm ?_ ?_
  · exact (f3Counterexample.minDegree_le_degree 3).trans (by decide)
  · refine f3Counterexample.le_minDegree_of_forall_le_degree 3 fun v ↦ ?_
    fin_cases v <;> decide

private lemma f3Counterexample_eq_three_of_degree_eq_minDegree {v : Fin 7}
    (h : f3Counterexample.degree v = f3Counterexample.minDegree) : v = 3 := by
  rw [f3Counterexample_minDegree] at h
  fin_cases v <;> first | rfl | exact absurd h (by decide)

private lemma isFamily3At_f3Counterexample_three : IsFamily3At f3Counterexample 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or] at hx hy
    fin_cases x <;> fin_cases y <;>
      first
        | exact absurd rfl hxy
        | exact absurd rfl hx.1
        | exact absurd rfl hy.1
        | exact absurd (by decide : f3Counterexample.Adj 3 _) hx.2
        | exact absurd (by decide : f3Counterexample.Adj 3 _) hy.2
        | decide
  · intro hcl
    have hadj : f3Counterexample.Adj 4 5 :=
      hcl (by decide : (4 : Fin 7) ∈ f3Counterexample.neighborSet 3)
        (by decide : (5 : Fin 7) ∈ f3Counterexample.neighborSet 3) (by decide)
    exact absurd hadj (by decide)
  · intro x hx q hq
    simp only [SimpleGraph.mem_neighborSet] at hx
    simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or] at hq
    fin_cases x <;> fin_cases q <;>
      first
        | exact absurd hx (by decide)
        | exact absurd rfl hq.1
        | exact absurd (by decide : f3Counterexample.Adj 3 _) hq.2
        | decide

/-- Every minimum-degree vertex of `f3Counterexample` (uniquely `v = 3`) satisfies both
`IsFamily2At` and `IsFamily3At`. -/
theorem isFamily2At_and_isFamily3At_f3Counterexample_of_minDegree (v : Fin 7)
    (hv : f3Counterexample.degree v = f3Counterexample.minDegree) :
    IsFamily2At f3Counterexample v ∧ IsFamily3At f3Counterexample v := by
  rw [f3Counterexample_eq_three_of_degree_eq_minDegree hv]
  exact ⟨isFamily3At_f3Counterexample_three.isFamily2At, isFamily3At_f3Counterexample_three⟩

/-- `f3Counterexample` belongs to family $\mathcal{F}_2$. -/
theorem inFamily2_f3Counterexample : InFamily2 f3Counterexample :=
  ⟨3, by rw [f3Counterexample_minDegree]; decide,
    isFamily3At_f3Counterexample_three.isFamily2At⟩

/-- `f3Counterexample` belongs to family $\mathcal{F}_3$. -/
theorem inFamily3_f3Counterexample : InFamily3 f3Counterexample :=
  ⟨3, by rw [f3Counterexample_minDegree]; decide, isFamily3At_f3Counterexample_three⟩

/-- Although `f3Counterexample` is connected and belongs to $\mathcal{F}_2 \cap \mathcal{F}_3$ at
its unique minimum-degree vertex, its secure coalition number is strictly less than `7`. -/
theorem secCoalitionNumber_f3Counterexample_lt_card :
    secCoalitionNumber f3Counterexample < 7 := by
  have hle : secCoalitionNumber f3Counterexample ≤ 7 :=
    secCoalitionNumber_le_card f3Counterexample
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hne_top : f3Counterexample ≠ ⊤ := by
    intro htop
    have hadj : f3Counterexample.Adj 4 5 := by rw [htop]; decide
    exact absurd hadj (by decide)
  obtain ⟨w, hw4, hsd⟩ := (secCoalitionNumber_eq_card_iff_of_ne_top hne_top).mp heq 4
  have hfin : ({4, w} : Set (Fin 7)) = (({4, w} : Finset (Fin 7)) : Set (Fin 7)) := by simp
  rw [hfin] at hsd
  fin_cases w <;> first | exact absurd rfl hw4 | exact absurd hsd (by decide)

/-- A $13$-vertex connected graph on `Fin 13` with unique minimum-degree vertex `0` ($\delta = 6$),
$P = N(0) = \{1, 2, 3, 4, 5, 6\}$ (`{1, 2, 3}` induces $K_3$, `{4, 5, 6}` has the single edge
`5`–`6`, and `x ∈ {1, 2, 3}` is adjacent to `y ∈ {4, 5, 6}` whenever `y.val ≠ x.val + 3`),
$Q = \{7, \dots, 12\}$ inducing $K_6$, `{4, 5, 6}` adjacent to all of $Q$, and `{1, 2, 3}`
matched to disjoint pairs `{7, 8}`, `{9, 10}`, `{11, 12}` in $Q$. -/
def f1Counterexample : SimpleGraph (Fin 13) where
  Adj i j :=
    i ≠ j ∧
      ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ 6) ∨ (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ 6) ∨
        (1 ≤ i.val ∧ i.val ≤ 3 ∧ 1 ≤ j.val ∧ j.val ≤ 3) ∨
        ((i.val = 5 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 5)) ∨
        (1 ≤ i.val ∧ i.val ≤ 3 ∧ 4 ≤ j.val ∧ j.val ≤ 6 ∧ j.val ≠ i.val + 3) ∨
        (1 ≤ j.val ∧ j.val ≤ 3 ∧ 4 ≤ i.val ∧ i.val ≤ 6 ∧ i.val ≠ j.val + 3) ∨
        (7 ≤ i.val ∧ 7 ≤ j.val) ∨
        (4 ≤ i.val ∧ i.val ≤ 6 ∧ 7 ≤ j.val) ∨ (4 ≤ j.val ∧ j.val ≤ 6 ∧ 7 ≤ i.val) ∨
        (1 ≤ i.val ∧ i.val ≤ 3 ∧ (j.val = 2 * i.val + 5 ∨ j.val = 2 * i.val + 6)) ∨
        (1 ≤ j.val ∧ j.val ≤ 3 ∧ (i.val = 2 * j.val + 5 ∨ i.val = 2 * j.val + 6)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h1 | h2 | h3 | (h4a | h4b) | h5 | h6 | h7 | h8 | h9 | h10 | h11
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl ⟨h3.2.2.1, h3.2.2.2, h3.1, h3.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨h4a.2, h4a.1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h4b.2, h4b.1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7.2, h7.1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h10)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11)))))))))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelF1CounterexampleAdj : DecidableRel f1Counterexample.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧
    ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ 6) ∨ (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ 6) ∨
      (1 ≤ i.val ∧ i.val ≤ 3 ∧ 1 ≤ j.val ∧ j.val ≤ 3) ∨
      ((i.val = 5 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 5)) ∨
      (1 ≤ i.val ∧ i.val ≤ 3 ∧ 4 ≤ j.val ∧ j.val ≤ 6 ∧ j.val ≠ i.val + 3) ∨
      (1 ≤ j.val ∧ j.val ≤ 3 ∧ 4 ≤ i.val ∧ i.val ≤ 6 ∧ i.val ≠ j.val + 3) ∨
      (7 ≤ i.val ∧ 7 ≤ j.val) ∨
      (4 ≤ i.val ∧ i.val ≤ 6 ∧ 7 ≤ j.val) ∨ (4 ≤ j.val ∧ j.val ≤ 6 ∧ 7 ≤ i.val) ∨
      (1 ≤ i.val ∧ i.val ≤ 3 ∧ (j.val = 2 * i.val + 5 ∨ j.val = 2 * i.val + 6)) ∨
      (1 ≤ j.val ∧ j.val ≤ 3 ∧ (i.val = 2 * j.val + 5 ∨ i.val = 2 * j.val + 6)))))

/-- The graph `f1Counterexample` is connected. -/
theorem f1Counterexample_connected : f1Counterexample.Connected := by
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨5, fun w ↦ ?_⟩
  by_cases hw5 : w = 5
  · subst hw5
    exact SimpleGraph.Reachable.rfl
  · by_cases hw2 : w = 2
    · subst hw2
      exact (SimpleGraph.Adj.reachable (by decide : f1Counterexample.Adj 5 0)).trans
        (SimpleGraph.Adj.reachable (by decide : f1Counterexample.Adj 0 2))
    · by_cases hw4 : w = 4
      · subst hw4
        exact (SimpleGraph.Adj.reachable (by decide : f1Counterexample.Adj 5 0)).trans
          (SimpleGraph.Adj.reachable (by decide : f1Counterexample.Adj 0 4))
      · refine SimpleGraph.Adj.reachable ?_
        fin_cases w <;>
          first | exact absurd rfl hw5 | exact absurd rfl hw2 | exact absurd rfl hw4 | decide

private lemma f1Counterexample_minDegree : f1Counterexample.minDegree = 6 := by
  refine le_antisymm ?_ ?_
  · exact (f1Counterexample.minDegree_le_degree 0).trans (by decide)
  · refine f1Counterexample.le_minDegree_of_forall_le_degree 6 fun v ↦ ?_
    fin_cases v <;> decide

private lemma f1Counterexample_eq_zero_of_degree_eq_minDegree {v : Fin 13}
    (h : f1Counterexample.degree v = f1Counterexample.minDegree) : v = 0 := by
  rw [f1Counterexample_minDegree] at h
  fin_cases v <;> first | rfl | exact absurd h (by decide)

private lemma isFamily1At_f1Counterexample_zero : IsFamily1At f1Counterexample 0 := by
  have hmemP : ∀ u : Fin 13, u ∈ f1Counterexample.neighborSet 0 ↔ 1 ≤ u.val ∧ u.val ≤ 6 := by
    intro u
    rw [SimpleGraph.mem_neighborSet]
    fin_cases u <;> decide
  have hmemQ : ∀ u : Fin 13, u ∈ (f1Counterexample.closedNeighborSet 0)ᶜ ↔ 7 ≤ u.val := by
    intro u
    rw [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, ← SimpleGraph.mem_neighborSet,
      hmemP]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hlt
      apply h
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      · have hne0 : u.val ≠ 0 := Fin.val_ne_of_ne hu0
        exact Or.inr ⟨by omega, by omega⟩
    · rintro (rfl | _) <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx7 := (hmemQ x).mp hx
    have hy7 := (hmemQ y).mp hy
    exact ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx7, hy7⟩))))))⟩
  · intro hcl
    have hadj : f1Counterexample.Adj 4 5 :=
      hcl ((hmemP 4).mpr ⟨by decide, by decide⟩)
        ((hmemP 5).mpr ⟨by decide, by decide⟩) (by decide)
    exact absurd hadj (by decide)
  · intro x hx ⟨q₀, hq₀, hnxq₀⟩ y hy hyx hnxy q hq
    have hxP := (hmemP x).mp hx
    have hq₀Q := (hmemQ q₀).mp hq₀
    have hyP := (hmemP y).mp hy
    have hqQ := (hmemQ q).mp hq
    have hxle3 : x.val ≤ 3 := by
      by_contra hx4
      apply hnxq₀
      refine ⟨fun heq ↦ by subst heq; omega, ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by omega, hxP.2, hq₀Q⟩)))))))
    have hyge4 : 4 ≤ y.val := by
      by_contra hy3
      apply hnxy
      exact ⟨hyx.symm, Or.inr (Or.inr (Or.inl ⟨hxP.1, hxle3, hyP.1, by omega⟩))⟩
    refine ⟨fun heq ↦ by subst heq; omega, ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hyge4, hyP.2, hqQ⟩)))))))
  · intro a ha b hb c hc hab hac hbc
    have haP := (hmemP a).mp ha
    have hbP := (hmemP b).mp hb
    have hcP := (hmemP c).mp hc
    by_contra hnone
    push Not at hnone
    obtain ⟨hnab, hnac, hnbc⟩ := hnone
    have hn3 : ¬ (a.val ≤ 3 ∧ b.val ≤ 3) ∧ ¬ (a.val ≤ 3 ∧ c.val ≤ 3) ∧
        ¬ (b.val ≤ 3 ∧ c.val ≤ 3) := by
      refine ⟨fun h ↦ hnab ⟨hab, Or.inr (Or.inr (Or.inl ⟨haP.1, h.1, hbP.1, h.2⟩))⟩,
        fun h ↦ hnac ⟨hac, Or.inr (Or.inr (Or.inl ⟨haP.1, h.1, hcP.1, h.2⟩))⟩,
        fun h ↦ hnbc ⟨hbc, Or.inr (Or.inr (Or.inl ⟨hbP.1, h.1, hcP.1, h.2⟩))⟩⟩
    have hn56 : ¬ ((a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5)) ∧
        ¬ ((a.val = 5 ∧ c.val = 6) ∨ (a.val = 6 ∧ c.val = 5)) ∧
        ¬ ((b.val = 5 ∧ c.val = 6) ∨ (b.val = 6 ∧ c.val = 5)) := by
      refine ⟨fun h ↦ hnab ⟨hab, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩,
        fun h ↦ hnac ⟨hac, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩,
        fun h ↦ hnbc ⟨hbc, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩⟩
    have hcross_ab : a.val ≤ 3 → 4 ≤ b.val → b.val = a.val + 3 := fun h1 h2 ↦ by
      by_contra hne
      exact hnab ⟨hab, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨haP.1, h1, h2, hbP.2, hne⟩))))⟩
    have hcross_ba : b.val ≤ 3 → 4 ≤ a.val → a.val = b.val + 3 := fun h1 h2 ↦ by
      by_contra hne
      exact hnab ⟨hab,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbP.1, h1, h2, haP.2, hne⟩)))))⟩
    have hcross_ac : a.val ≤ 3 → 4 ≤ c.val → c.val = a.val + 3 := fun h1 h2 ↦ by
      by_contra hne
      exact hnac ⟨hac, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨haP.1, h1, h2, hcP.2, hne⟩))))⟩
    have hcross_ca : c.val ≤ 3 → 4 ≤ a.val → a.val = c.val + 3 := fun h1 h2 ↦ by
      by_contra hne
      exact hnac ⟨hac,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcP.1, h1, h2, haP.2, hne⟩)))))⟩
    have hcross_bc : b.val ≤ 3 → 4 ≤ c.val → c.val = b.val + 3 := fun h1 h2 ↦ by
      by_contra hne
      exact hnbc ⟨hbc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbP.1, h1, h2, hcP.2, hne⟩))))⟩
    have hcross_cb : c.val ≤ 3 → 4 ≤ b.val → b.val = c.val + 3 := fun h1 h2 ↦ by
      by_contra hne
      exact hnbc ⟨hbc,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcP.1, h1, h2, hbP.2, hne⟩)))))⟩
    have habv : a.val ≠ b.val := Fin.val_ne_of_ne hab
    have hacv : a.val ≠ c.val := Fin.val_ne_of_ne hac
    have hbcv : b.val ≠ c.val := Fin.val_ne_of_ne hbc
    omega

/-- Every minimum-degree vertex of `f1Counterexample` (uniquely `v = 0`) satisfies
`IsFamily1At`. -/
theorem isFamily1At_f1Counterexample_of_minDegree (v : Fin 13)
    (hv : f1Counterexample.degree v = f1Counterexample.minDegree) :
    IsFamily1At f1Counterexample v := by
  rw [f1Counterexample_eq_zero_of_degree_eq_minDegree hv]
  exact isFamily1At_f1Counterexample_zero

/-- `f1Counterexample` belongs to family $\mathcal{F}_1$. -/
theorem inFamily1_f1Counterexample : InFamily1 f1Counterexample :=
  ⟨0, by rw [f1Counterexample_minDegree]; decide, isFamily1At_f1Counterexample_zero⟩

/-- Although `f1Counterexample` is connected and belongs to $\mathcal{F}_1$ at its unique
minimum-degree vertex, its secure coalition number is strictly less than `13`. -/
theorem secCoalitionNumber_f1Counterexample_lt_card :
    secCoalitionNumber f1Counterexample < 13 := by
  have hle : secCoalitionNumber f1Counterexample ≤ 13 :=
    secCoalitionNumber_le_card f1Counterexample
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hne_top : f1Counterexample ≠ ⊤ := by
    intro htop
    have hadj : f1Counterexample.Adj 4 5 := by rw [htop]; decide
    exact absurd hadj (by decide)
  obtain ⟨w, hw1, hsd⟩ := (secCoalitionNumber_eq_card_iff_of_ne_top hne_top).mp heq 1
  have hfin : ({1, w} : Set (Fin 13)) = (({1, w} : Finset (Fin 13)) : Set (Fin 13)) := by simp
  rw [hfin] at hsd
  fin_cases w <;> first | exact absurd rfl hw1 | exact absurd hsd (by decide)

end Counterexamples

/-! ### 4. Sharp Repaired Structural and Sufficiency Theorems -/

section RepairedTheorems

variable {V : Type*}

private lemma isDominatingSet_pair_iff {G : SimpleGraph V} {x y : V} :
    G.IsDominatingSet ({x, y} : Set V) ↔
      ∀ z : V, z ≠ x → z ≠ y → G.Adj z x ∨ G.Adj z y := by
  rw [SimpleGraph.isDominatingSet_iff]
  refine ⟨fun h z hzx hzy ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz : z ∉ ({x, y} : Set V) := by simp [hzx, hzy]
    obtain ⟨w, hw, hadj⟩ := h z hz
    rcases hw with rfl | rfl
    · exact Or.inl hadj
    · exact Or.inr hadj
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    rcases h z hz.1 hz.2 with hadj | hadj
    · exact ⟨x, Or.inl rfl, hadj⟩
    · exact ⟨y, Or.inr rfl, hadj⟩

/-- Sharp structural necessary conditions for $\mathrm{SEC}(G) = |V|$ on any non-complete finite
graph `G ≠ ⊤`: around **every** vertex `v : V`, letting $P = N(v)$ and $Q = V \setminus N[v]$,
1. $G[Q]$ is a clique (`G.IsClique (G.closedNeighborSet v)ᶜ`),
2. $G[P]$ has independence number at most $2$ (`IsIndepLeTwoOn G (G.neighborSet v)`), and
3. for every pair of distinct nonadjacent vertices $x, y \in P$, every $q \in Q$ is adjacent to
   $x$ or $y$. -/
theorem structural_of_secCoalitionNumber_eq_card [Fintype V] {G : SimpleGraph V}
    (hG : G ≠ ⊤) (hsec : secCoalitionNumber G = Fintype.card V) (v : V) :
    G.IsClique (G.closedNeighborSet v)ᶜ ∧
      IsIndepLeTwoOn G (G.neighborSet v) ∧
      (∀ x ∈ G.neighborSet v, ∀ y ∈ G.neighborSet v, x ≠ y → ¬ G.Adj x y →
        ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj x q ∨ G.Adj y q) := by
  have hpair := (secCoalitionNumber_eq_card_iff_of_ne_top hG).mp hsec
  refine ⟨?_, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ hqne
    simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or] at hq₁ hq₂
    obtain ⟨w, hvw, hsd⟩ := hpair v
    have hdom_vw := hsd.isDominatingSet
    rw [isDominatingSet_pair_iff] at hdom_vw
    rw [isSecureDominatingSet_pair_iff hvw] at hsd
    by_cases hq₁w : q₁ = w
    · subst hq₁w
      rcases hdom_vw q₂ hq₂.1 hqne.symm with hadj | hadj
      · exact absurd hadj.symm hq₂.2
      · exact hadj.symm
    · rcases hsd q₁ hq₁.1 hq₁w with ⟨hadj, _⟩ | ⟨_, hdom⟩
      · exact absurd hadj.symm hq₁.2
      · rw [isDominatingSet_pair_iff] at hdom
        rcases hdom q₂ hq₂.1 hqne.symm with hadj | hadj
        · exact absurd hadj.symm hq₂.2
        · exact hadj.symm
  · intro a ha b hb c hc hab hac hbc
    simp only [SimpleGraph.mem_neighborSet] at ha hb hc
    by_contra hnone
    push Not at hnone
    obtain ⟨hnab, hnac, hnbc⟩ := hnone
    obtain ⟨y, hay, hsd⟩ := hpair a
    have hdom_ay := hsd.isDominatingSet
    rw [isDominatingSet_pair_iff] at hdom_ay
    rw [isSecureDominatingSet_pair_iff hay] at hsd
    have hby : b ≠ y → False := fun hby ↦ by
      rcases hdom_ay b hab.symm hby with hadj | _
      · exact hnab hadj.symm
      · rcases hsd b hab.symm hby with ⟨hadj, _⟩ | ⟨_, hdom_ab⟩
        · exact hnab hadj.symm
        · rw [isDominatingSet_pair_iff] at hdom_ab
          rcases hdom_ab c hac.symm hbc.symm with hadj | hadj
          · exact hnac hadj.symm
          · exact hnbc hadj.symm
    have hcy : c ≠ y → False := fun hcy ↦ by
      rcases hdom_ay c hac.symm hcy with hadj | _
      · exact hnac hadj.symm
      · rcases hsd c hac.symm hcy with ⟨hadj, _⟩ | ⟨_, hdom_ac⟩
        · exact hnac hadj.symm
        · rw [isDominatingSet_pair_iff] at hdom_ac
          rcases hdom_ac b hab.symm hbc with hadj | hadj
          · exact hnab hadj.symm
          · exact hnbc hadj
    by_cases heq : b = y
    · exact hcy (heq ▸ hbc.symm)
    · exact hby heq
  · intro x hx y hy hxy hnxy q hq
    simp only [SimpleGraph.mem_neighborSet] at hx hy
    simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or] at hq
    by_contra hnone
    push Not at hnone
    obtain ⟨hnxq, hnyq⟩ := hnone
    obtain ⟨z, hqz, hsd⟩ := hpair q
    have hdom_qz := hsd.isDominatingSet
    rw [isDominatingSet_pair_iff] at hdom_qz
    rw [isSecureDominatingSet_pair_iff hqz] at hsd
    have hxq : x ≠ q := fun hxq ↦ hq.2 (hxq ▸ hx)
    have hyq : y ≠ q := fun hyq ↦ hq.2 (hyq ▸ hy)
    have hxz : x ≠ z := fun hxz ↦ by
      subst hxz
      rcases hdom_qz y hyq hxy.symm with hadj | hadj
      · exact hnyq hadj
      · exact hnxy hadj.symm
    have hyz : y ≠ z := fun hyz ↦ by
      subst hyz
      rcases hdom_qz x hxq hxy with hadj | hadj
      · exact hnxq hadj
      · exact hnxy hadj
    rcases hsd x hxq hxz with ⟨hadj, _⟩ | ⟨_, hdom_qx⟩
    · exact hnxq hadj
    · rw [isDominatingSet_pair_iff] at hdom_qx
      rcases hdom_qx y hyq hxy.symm with hadj | hadj
      · exact hnyq hadj
      · exact hnxy hadj.symm

private lemma closedNeighborSet_compl_nonempty_of_ne_top_of_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊤) {v : V}
    (hv : G.degree v = G.minDegree) : ((G.closedNeighborSet v)ᶜ : Set V).Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have huniv_v : G.IsUniversal v := fun w hvw ↦ by
    have hw : w ∈ G.closedNeighborSet v := by
      by_contra hnw
      exact Set.notMem_empty w (hEmpty ▸ hnw)
    exact (G.mem_closedNeighborSet v w).mp hw |>.resolve_left hvw.symm
  have hdeg_v : G.degree v = Fintype.card V - 1 :=
    (G.degree_eq_card_sub_one v).mpr huniv_v
  apply hG
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro x y hxy
  have hdeg_x : G.degree x = Fintype.card V - 1 := by
    have hle := G.minDegree_le_degree x
    have hlt := G.degree_lt_card_verts x
    omega
  exact (G.degree_eq_card_sub_one x).mp hdeg_x hxy

private lemma tripartition_mem {G : SimpleGraph V} (v u : V) :
    u = v ∨ u ∈ G.neighborSet v ∨ u ∈ (G.closedNeighborSet v)ᶜ := by
  by_cases huv : u = v
  · exact Or.inl huv
  · by_cases hadj : G.Adj v u
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr (by simp [huv, hadj]))

private lemma isDominatingSet_v_q {G : SimpleGraph V} {v q : V}
    (hclQ : G.IsClique (G.closedNeighborSet v)ᶜ)
    (hq : q ∈ (G.closedNeighborSet v)ᶜ) :
    G.IsDominatingSet ({v, q} : Set V) := by
  rw [isDominatingSet_pair_iff]
  intro z hzv hzq
  rcases tripartition_mem (G := G) v z with rfl | hzP | hzQ
  · exact absurd rfl hzv
  · exact Or.inl hzP.symm
  · exact Or.inr (hclQ hzQ hq hzq)

private lemma isDominatingSet_p_other {G : SimpleGraph V} {v x y : V}
    (hx : x ∈ G.neighborSet v)
    (hP : ∀ z ∈ G.neighborSet v, z ≠ x → z ≠ y → G.Adj z x ∨ G.Adj z y)
    (hQ : ∀ z ∈ (G.closedNeighborSet v)ᶜ, z ≠ y → G.Adj z y) :
    G.IsDominatingSet ({x, y} : Set V) := by
  rw [isDominatingSet_pair_iff]
  intro z hzx hzy
  rcases tripartition_mem (G := G) v z with rfl | hzP | hzQ
  · exact Or.inl hx
  · exact hP z hzP hzx hzy
  · exact Or.inr (hQ z hzQ hzy)

/-- Unconditional sufficiency of $\mathcal{F}_4$: if `IsFamily4At G v` holds at some vertex `v`,
then $\mathrm{SEC}(G) = |V|$. -/
theorem secCoalitionNumber_eq_card_of_isFamily4At [Fintype V] {G : SimpleGraph V} {v : V}
    (h : IsFamily4At G v) : secCoalitionNumber G = Fintype.card V := by
  rw [secCoalitionNumber_eq_card_iff]
  obtain ⟨hclQ, hclP, x₀, hx₀P, q₀, hq₀Q, _⟩ := h
  refine Or.inr fun u ↦ ?_
  have hdom_xq : ∀ x ∈ G.neighborSet v, ∀ q ∈ (G.closedNeighborSet v)ᶜ,
      G.IsDominatingSet ({x, q} : Set V) :=
    fun x hx q hq ↦ isDominatingSet_p_other hx
      (fun z hzP hzx _ ↦ Or.inl (hclP hzP hx hzx))
      (fun z hzQ hzq ↦ hclQ hzQ hq hzq)
  have hsd_xq : ∀ x ∈ G.neighborSet v, ∀ q ∈ (G.closedNeighborSet v)ᶜ,
      IsSecureDominatingSet G ({x, q} : Set V) := by
    intro x hx q hq
    have hxq_ne : x ≠ q := fun heq ↦
      hq (heq ▸ G.neighborSet_subset_closedNeighborSet v hx)
    rw [isSecureDominatingSet_pair_iff hxq_ne]
    intro w hwx hwq
    rcases tripartition_mem (G := G) v w with rfl | hwP | hwQ
    · exact Or.inl ⟨hx, isDominatingSet_v_q hclQ hq⟩
    · exact Or.inl ⟨hclP hwP hx hwx, hdom_xq w hwP q hq⟩
    · exact Or.inr ⟨hclQ hwQ hq hwq, hdom_xq x hx w hwQ⟩
  rcases tripartition_mem (G := G) v u with hu_eq | huP | huQ
  · subst hu_eq
    have hvq₀ : q₀ ≠ u := fun heq ↦ hq₀Q (heq ▸ G.self_mem_closedNeighborSet u)
    refine ⟨q₀, hvq₀, ?_⟩
    rw [isSecureDominatingSet_pair_iff hvq₀.symm]
    intro w hwu hwq₀
    rcases tripartition_mem (G := G) u w with rfl | hwP | hwQ
    · exact absurd rfl hwu
    · exact Or.inl ⟨hwP.symm, hdom_xq w hwP q₀ hq₀Q⟩
    · exact Or.inr ⟨hclQ hwQ hq₀Q hwq₀, isDominatingSet_v_q hclQ hwQ⟩
  · have hq₀u : q₀ ≠ u := fun heq ↦ hq₀Q (heq ▸ G.neighborSet_subset_closedNeighborSet v huP)
    exact ⟨q₀, hq₀u, hsd_xq u huP q₀ hq₀Q⟩
  · have hx₀u : x₀ ≠ u := fun heq ↦ huQ (heq ▸ G.neighborSet_subset_closedNeighborSet v hx₀P)
    exact ⟨x₀, hx₀u, Set.pair_comm x₀ u ▸ hsd_xq x₀ hx₀P u huQ⟩

/-- Any finite graph in family $\mathcal{F}_4$ satisfies $\mathrm{SEC}(G) = |V|$. -/
theorem secCoalitionNumber_eq_card_of_inFamily4 [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : InFamily4 G) : secCoalitionNumber G = Fintype.card V := by
  obtain ⟨_, _, hf4⟩ := h
  exact secCoalitionNumber_eq_card_of_isFamily4At hf4

/-- Repaired sufficiency of $\mathcal{F}_2$: if `IsFamily2At G v` and
`IsIndepLeTwoOn G (G.neighborSet v)` hold at a vertex `v` whose non-neighborhood
`(G.closedNeighborSet v)ᶜ` is nonempty, then $\mathrm{SEC}(G) = |V|$. -/
theorem secCoalitionNumber_eq_card_of_isFamily2At_of_isIndepLeTwoOn [Fintype V]
    {G : SimpleGraph V} {v : V} (h : IsFamily2At G v)
    (hind : IsIndepLeTwoOn G (G.neighborSet v))
    (hQne : ((G.closedNeighborSet v)ᶜ : Set V).Nonempty) :
    secCoalitionNumber G = Fintype.card V := by
  rw [secCoalitionNumber_eq_card_iff]
  obtain ⟨hclQ, _, hf2⟩ := h
  obtain ⟨q₀, hq₀⟩ := hQne
  have hdom_xq : ∀ x ∈ G.neighborSet v, ∀ q ∈ (G.closedNeighborSet v)ᶜ,
      G.IsDominatingSet ({x, q} : Set V) :=
    fun x hx q hq ↦ isDominatingSet_p_other hx
      (fun z hzP hzx _ ↦ by
        by_cases hzq_adj : G.Adj z q
        · exact Or.inr hzq_adj
        · exact Or.inl (hf2 z hzP ⟨q, hq, hzq_adj⟩ x hx hzx.symm))
      (fun z hzQ hzq ↦ hclQ hzQ hq hzq)
  have hsd_vq : ∀ q ∈ (G.closedNeighborSet v)ᶜ,
      IsSecureDominatingSet G ({v, q} : Set V) := by
    intro q hq
    have hvq : v ≠ q := fun heq ↦ hq (heq ▸ G.self_mem_closedNeighborSet v)
    rw [isSecureDominatingSet_pair_iff hvq]
    intro w hwv hwq
    rcases tripartition_mem (G := G) v w with rfl | hwP | hwQ
    · exact absurd rfl hwv
    · exact Or.inl ⟨hwP.symm, hdom_xq w hwP q hq⟩
    · exact Or.inr ⟨hclQ hwQ hq hwq, isDominatingSet_v_q hclQ hwQ⟩
  refine Or.inr fun u ↦ ?_
  rcases tripartition_mem (G := G) v u with hu_eq | huP | huQ
  · subst hu_eq
    have hq₀v : q₀ ≠ u := fun heq ↦ hq₀ (heq ▸ G.self_mem_closedNeighborSet u)
    exact ⟨q₀, hq₀v, hsd_vq q₀ hq₀⟩
  · have hq₀u : q₀ ≠ u := fun heq ↦ hq₀ (heq ▸ G.neighborSet_subset_closedNeighborSet v huP)
    refine ⟨q₀, hq₀u, ?_⟩
    rw [isSecureDominatingSet_pair_iff hq₀u.symm]
    intro y hyu hyq₀
    rcases tripartition_mem (G := G) v y with rfl | hyP | hyQ
    · exact Or.inl ⟨huP, isDominatingSet_v_q hclQ hq₀⟩
    · by_cases hyu_adj : G.Adj y u
      · exact Or.inl ⟨hyu_adj, hdom_xq y hyP q₀ hq₀⟩
      · have hyQ_all : ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj y q := by
          intro q hq
          by_contra hnyq
          exact hyu_adj (hf2 y hyP ⟨q, hq, hnyq⟩ u huP hyu.symm)
        refine Or.inr ⟨hyQ_all q₀ hq₀, isDominatingSet_p_other huP ?_ fun z hzQ _ ↦
          (hyQ_all z hzQ).symm⟩
        intro z hzP hzu hzy
        rcases hind u huP y hyP z hzP hyu.symm hzu.symm hzy.symm with hadj | hadj | hadj
        · exact absurd hadj.symm hyu_adj
        · exact Or.inl hadj.symm
        · exact Or.inr hadj.symm
    · exact Or.inr ⟨hclQ hyQ hq₀ hyq₀, hdom_xq u huP y hyQ⟩
  · have hvu : v ≠ u := fun heq ↦ huQ (heq ▸ G.self_mem_closedNeighborSet v)
    exact ⟨v, hvu, Set.pair_comm v u ▸ hsd_vq u huQ⟩

/-- Any non-complete finite graph admitting a minimum-degree vertex `v` satisfying `IsFamily2At G v`
and `IsIndepLeTwoOn G (G.neighborSet v)` achieves $\mathrm{SEC}(G) = |V|$. -/
theorem secCoalitionNumber_eq_card_of_inFamily2_of_indepLeTwo [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊤)
    (h : ∃ v : V, G.degree v = G.minDegree ∧ IsFamily2At G v ∧
      IsIndepLeTwoOn G (G.neighborSet v)) :
    secCoalitionNumber G = Fintype.card V := by
  obtain ⟨v, hv, hf2, hind⟩ := h
  exact secCoalitionNumber_eq_card_of_isFamily2At_of_isIndepLeTwoOn hf2 hind
    (closedNeighborSet_compl_nonempty_of_ne_top_of_minDegree hG hv)

/-- Any non-complete finite graph admitting a minimum-degree vertex `v` satisfying `IsFamily3At G v`
and `IsIndepLeTwoOn G (G.neighborSet v)` achieves $\mathrm{SEC}(G) = |V|$. -/
theorem secCoalitionNumber_eq_card_of_inFamily3_of_indepLeTwo [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊤)
    (h : ∃ v : V, G.degree v = G.minDegree ∧ IsFamily3At G v ∧
      IsIndepLeTwoOn G (G.neighborSet v)) :
    secCoalitionNumber G = Fintype.card V := by
  obtain ⟨v, hv, hf3, hind⟩ := h
  exact secCoalitionNumber_eq_card_of_isFamily2At_of_isIndepLeTwoOn hf3.isFamily2At hind
    (closedNeighborSet_compl_nonempty_of_ne_top_of_minDegree hG hv)

/-- Repaired sufficiency of $\mathcal{F}_1$: if `IsFamily1At G v` holds at `v`, the non-neighborhood
`(G.closedNeighborSet v)ᶜ` is nonempty, and the subset of `G.neighborSet v` adjacent to all of
`(G.closedNeighborSet v)ᶜ` forms a clique, then $\mathrm{SEC}(G) = |V|$. -/
theorem secCoalitionNumber_eq_card_of_isFamily1At_of_isClique_full [Fintype V]
    {G : SimpleGraph V} {v : V} (h : IsFamily1At G v)
    (hQne : ((G.closedNeighborSet v)ᶜ : Set V).Nonempty)
    (hclFull : G.IsClique {y ∈ G.neighborSet v | ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj y q}) :
    secCoalitionNumber G = Fintype.card V := by
  rw [secCoalitionNumber_eq_card_iff]
  obtain ⟨hclQ, hnclP, hf1, _⟩ := h
  obtain ⟨q₀, hq₀⟩ := hQne
  set Pfull : Set V := {y ∈ G.neighborSet v | ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj y q}
  set Pmiss : Set V := {x ∈ G.neighborSet v | ∃ q ∈ (G.closedNeighborSet v)ᶜ, ¬ G.Adj x q}
  have hPsplit : ∀ x ∈ G.neighborSet v, x ∈ Pfull ∨ x ∈ Pmiss := by
    intro x hx
    by_cases hall : ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj x q
    · exact Or.inl ⟨hx, hall⟩
    · push Not at hall
      exact Or.inr ⟨hx, hall⟩
  have hclMiss : G.IsClique Pmiss := by
    intro x₁ hx₁ x₂ hx₂ hne
    by_contra hnad
    exact let ⟨q, hq, hnq⟩ := hx₂.2; hnq (hf1 x₁ hx₁.1 hx₁.2 x₂ hx₂.1 hne.symm hnad q hq)
  have hexFull : Pfull.Nonempty := by
    rw [SimpleGraph.not_isClique_iff] at hnclP
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab_sub, hnab⟩ := hnclP
    have hab : a ≠ b := Subtype.coe_ne_coe.mpr hab_sub
    rcases hPsplit a ha with haF | haM
    · exact ⟨a, haF⟩
    · exact ⟨b, hb, hf1 a ha haM.2 b hb hab.symm hnab⟩
  obtain ⟨y₀, hy₀⟩ := hexFull
  have hdom_vy : ∀ y ∈ Pfull, G.IsDominatingSet ({v, y} : Set V) := by
    intro y hy
    rw [isDominatingSet_pair_iff]
    intro z hzv _
    rcases tripartition_mem (G := G) v z with rfl | hzP | hzQ
    · exact absurd rfl hzv
    · exact Or.inl hzP.symm
    · exact Or.inr (hy.2 z hzQ).symm
  have hdom_xq : ∀ x ∈ Pmiss, ∀ q ∈ (G.closedNeighborSet v)ᶜ,
      G.IsDominatingSet ({x, q} : Set V) :=
    fun x hx q hq ↦ isDominatingSet_p_other hx.1
      (fun z hzP hzx _ ↦ (hPsplit z hzP).elim (fun hzF ↦ Or.inr (hzF.2 q hq))
        fun hzM ↦ Or.inl (hclMiss hzM hx hzx))
      (fun z hzQ hzq ↦ hclQ hzQ hq hzq)
  have hdom_xy : ∀ x ∈ Pmiss, ∀ y ∈ Pfull, G.IsDominatingSet ({x, y} : Set V) :=
    fun x hx y hy ↦ isDominatingSet_p_other hx.1
      (fun z hzP hzx hzy ↦ (hPsplit z hzP).elim (fun hzF ↦ Or.inr (hclFull hzF hy hzy))
        fun hzM ↦ Or.inl (hclMiss hzM hx hzx))
      (fun z hzQ _ ↦ (hy.2 z hzQ).symm)
  have hsd_vy : ∀ y ∈ Pfull, IsSecureDominatingSet G ({v, y} : Set V) := by
    intro y hy
    have hvy : v ≠ y := G.ne_of_adj hy.1
    rw [isSecureDominatingSet_pair_iff hvy]
    intro w hwv hwy
    rcases tripartition_mem (G := G) v w with rfl | hwP | hwQ
    · exact absurd rfl hwv
    · rcases hPsplit w hwP with hwF | hwM
      · exact Or.inr ⟨hclFull hwF hy hwy, hdom_vy w hwF⟩
      · exact Or.inl ⟨hwP.symm, hdom_xy w hwM y hy⟩
    · exact Or.inr ⟨(hy.2 w hwQ).symm, isDominatingSet_v_q hclQ hwQ⟩
  have hsd_vq : ∀ q ∈ (G.closedNeighborSet v)ᶜ, IsSecureDominatingSet G ({v, q} : Set V) := by
    intro q hq
    have hvq : v ≠ q := fun heq ↦ hq (heq ▸ G.self_mem_closedNeighborSet v)
    rw [isSecureDominatingSet_pair_iff hvq]
    intro w hwv hwq
    rcases tripartition_mem (G := G) v w with rfl | hwP | hwQ
    · exact absurd rfl hwv
    · rcases hPsplit w hwP with hwF | hwM
      · exact Or.inr ⟨hwF.2 q hq, hdom_vy w hwF⟩
      · exact Or.inl ⟨hwP.symm, hdom_xq w hwM q hq⟩
    · exact Or.inr ⟨hclQ hwQ hq hwq, isDominatingSet_v_q hclQ hwQ⟩
  refine Or.inr fun u ↦ ?_
  rcases tripartition_mem (G := G) v u with hu_eq | huP | huQ
  · subst hu_eq
    have hvq₀ : q₀ ≠ u := fun heq ↦ hq₀ (heq ▸ G.self_mem_closedNeighborSet u)
    exact ⟨q₀, hvq₀, hsd_vq q₀ hq₀⟩
  · rcases hPsplit u huP with huF | huM
    · have hvu : v ≠ u := G.ne_of_adj huP
      exact ⟨v, hvu, Set.pair_comm v u ▸ hsd_vy u huF⟩
    · have hy₀u : y₀ ≠ u := fun heq ↦
        let ⟨q, hq, hnq⟩ := huM.2; hnq (heq ▸ hy₀.2 q hq)
      refine ⟨y₀, hy₀u, ?_⟩
      rw [isSecureDominatingSet_pair_iff hy₀u.symm]
      intro w hwu hwy₀
      rcases tripartition_mem (G := G) v w with rfl | hwP | hwQ
      · exact Or.inl ⟨huP, hdom_vy y₀ hy₀⟩
      · rcases hPsplit w hwP with hwF | hwM
        · exact Or.inr ⟨hclFull hwF hy₀ hwy₀, hdom_xy u huM w hwF⟩
        · exact Or.inl ⟨hclMiss hwM huM hwu, hdom_xy w hwM y₀ hy₀⟩
      · exact Or.inr ⟨(hy₀.2 w hwQ).symm, hdom_xq u huM w hwQ⟩
  · have hvu : v ≠ u := fun heq ↦ huQ (heq ▸ G.self_mem_closedNeighborSet v)
    exact ⟨v, hvu, Set.pair_comm v u ▸ hsd_vq u huQ⟩

/-- Any non-complete finite graph admitting a minimum-degree vertex `v` satisfying `IsFamily1At G v`
for which the subset of `G.neighborSet v` adjacent to all of `(G.closedNeighborSet v)ᶜ` forms a
clique achieves $\mathrm{SEC}(G) = |V|$. -/
theorem secCoalitionNumber_eq_card_of_inFamily1_of_isClique_full [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊤)
    (h : ∃ v : V, G.degree v = G.minDegree ∧ IsFamily1At G v ∧
      G.IsClique {y ∈ G.neighborSet v | ∀ q ∈ (G.closedNeighborSet v)ᶜ, G.Adj y q}) :
    secCoalitionNumber G = Fintype.card V := by
  obtain ⟨v, hv, hf1, hcl⟩ := h
  exact secCoalitionNumber_eq_card_of_isFamily1At_of_isClique_full hf1
    (closedNeighborSet_compl_nonempty_of_ne_top_of_minDegree hG hv) hcl

open SimpleGraph Set
/-- The $4$-vertex path graph $P_4$ on `Fin 4` with edges `(0, 1)`, `(1, 2)`, and `(2, 3)`. -/
def f4Witness : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ _ ↦ by omega⟩
instance : DecidableRel f4Witness.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- `f4Witness` is connected, non-complete, in $\mathcal{F}_4$, with $\mathrm{SEC}(P_4) = 4$. -/
theorem f4Witness_connected_and_inFamily4 :
    f4Witness.Connected ∧ f4Witness ≠ ⊤ ∧ InFamily4 f4Witness ∧
      secCoalitionNumber f4Witness = 4 := by
  have hne : f4Witness ≠ ⊤ := fun h ↦ absurd (by rw [h]; decide : f4Witness.Adj 0 2) (by decide)
  have hf4 : InFamily4 f4Witness := ⟨0, le_antisymm
    (f4Witness.le_minDegree_of_forall_le_degree _ fun u ↦ by fin_cases u <;> decide)
    (f4Witness.minDegree_le_degree 0), by
    simp only [IsFamily4At, IsClique, Set.Pairwise, mem_compl_iff, mem_closedNeighborSet,
      mem_neighborSet]; decide⟩
  refine ⟨connected_iff_exists_forall_reachable _ |>.mpr ⟨1, fun w ↦ by
    fin_cases w; exacts [(by decide : f4Witness.Adj 1 0).reachable, .rfl,
      (by decide : f4Witness.Adj 1 2).reachable,
      (by decide : f4Witness.Adj 1 2).reachable.trans (by decide : f4Witness.Adj 2 3).reachable]⟩,
    hne, hf4, secCoalitionNumber_eq_card_of_inFamily4 hf4⟩

/-- The $4$-cycle graph $C_4$ on `Fin 4` with edges `(0, 1)`, `(1, 2)`, `(2, 3)`, and `(3, 0)`. -/
def f23Witness : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ _ ↦ by omega⟩
instance : DecidableRel f23Witness.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- `f23Witness` ($C_4$) satisfies repaired $\mathcal{F}_2, \mathcal{F}_3$ at `0` with
$\mathrm{SEC}(C_4) = 4$. -/
theorem f23Witness_repaired_families :
    f23Witness.Connected ∧ f23Witness ≠ ⊤ ∧
      (∃ v : Fin 4, f23Witness.degree v = f23Witness.minDegree ∧ IsFamily3At f23Witness v ∧
        IsFamily2At f23Witness v ∧ IsIndepLeTwoOn f23Witness (f23Witness.neighborSet v)) ∧
      secCoalitionNumber f23Witness = 4 := by
  have hne : f23Witness ≠ ⊤ := fun h ↦ absurd (by rw [h]; decide : f23Witness.Adj 0 2) (by decide)
  have hdeg : f23Witness.degree 0 = f23Witness.minDegree :=
    le_antisymm (f23Witness.le_minDegree_of_forall_le_degree _ fun u ↦ by fin_cases u <;> decide)
      (f23Witness.minDegree_le_degree 0)
  have hf3 : IsFamily3At f23Witness 0 := by
    simp only [IsFamily3At, IsClique, Set.Pairwise, mem_compl_iff, mem_closedNeighborSet,
      mem_neighborSet]; decide
  have hind : IsIndepLeTwoOn f23Witness (f23Witness.neighborSet 0) := by
    simp only [IsIndepLeTwoOn, mem_neighborSet]; decide
  refine ⟨connected_iff_exists_forall_reachable _ |>.mpr ⟨0, fun w ↦ by
    fin_cases w; exacts [.rfl, (by decide : f23Witness.Adj 0 1).reachable,
      (by decide : f23Witness.Adj 0 1).reachable.trans (by decide : f23Witness.Adj 1 2).reachable,
      (by decide : f23Witness.Adj 0 3).reachable]⟩,
    hne, ⟨0, hdeg, hf3, hf3.isFamily2At, hind⟩,
    secCoalitionNumber_eq_card_of_inFamily3_of_indepLeTwo hne ⟨0, hdeg, hf3, hind⟩⟩

/-- The $5$-vertex graph on `Fin 5` with edges `(0,1), (0,3), (0,4), (1,2), (1,4), (2,3)`. -/
def f1Witness : SimpleGraph (Fin 5) where
  Adj i j :=
    let p := (min i j, max i j)
    p = (0, 1) ∨ p = (0, 3) ∨ p = (0, 4) ∨ p = (1, 2) ∨ p = (1, 4) ∨ p = (2, 3)
  symm := ⟨fun i j h ↦ by simpa only [min_comm i j, max_comm i j] using h⟩
  loopless := ⟨fun i ↦ by fin_cases i <;> decide⟩
instance : DecidableRel f1Witness.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- `f1Witness` satisfies repaired $\mathcal{F}_1$ at `2` and achieves $\mathrm{SEC}(G) = 5$. -/
theorem f1Witness_repaired_family1 :
    f1Witness.Connected ∧ f1Witness ≠ ⊤ ∧
      (∃ v : Fin 5, f1Witness.degree v = f1Witness.minDegree ∧ IsFamily1At f1Witness v ∧
        f1Witness.IsClique {y ∈ f1Witness.neighborSet v |
          ∀ q ∈ (f1Witness.closedNeighborSet v)ᶜ, f1Witness.Adj y q}) ∧
      secCoalitionNumber f1Witness = 5 := by
  have hne : f1Witness ≠ ⊤ := fun h ↦ absurd (by rw [h]; decide : f1Witness.Adj 1 3) (by decide)
  have hdeg : f1Witness.degree 2 = f1Witness.minDegree :=
    le_antisymm (f1Witness.le_minDegree_of_forall_le_degree _ fun u ↦ by fin_cases u <;> decide)
      (f1Witness.minDegree_le_degree 2)
  have hf1 : IsFamily1At f1Witness 2 :=
    ⟨by simp only [IsClique, Set.Pairwise, mem_compl_iff, mem_closedNeighborSet]; decide,
      by simp only [IsClique, Set.Pairwise, mem_neighborSet]; decide,
      by simp only [mem_neighborSet, mem_compl_iff, mem_closedNeighborSet]; decide,
      by simp only [IsIndepLeTwoOn, mem_neighborSet]; decide⟩
  have hcl : f1Witness.IsClique {y ∈ f1Witness.neighborSet 2 |
      ∀ q ∈ (f1Witness.closedNeighborSet 2)ᶜ, f1Witness.Adj y q} := by
    simp only [IsClique, Set.Pairwise, mem_ofPred_eq, mem_compl_iff, mem_closedNeighborSet,
      mem_neighborSet]; decide
  refine ⟨connected_iff_exists_forall_reachable _ |>.mpr ⟨0, fun w ↦ by
    fin_cases w; exacts [.rfl, (by decide : f1Witness.Adj 0 1).reachable,
      (by decide : f1Witness.Adj 0 1).reachable.trans (by decide : f1Witness.Adj 1 2).reachable,
      (by decide : f1Witness.Adj 0 3).reachable, (by decide : f1Witness.Adj 0 4).reachable]⟩,
    hne, ⟨2, hdeg, hf1, hcl⟩,
    secCoalitionNumber_eq_card_of_inFamily1_of_isClique_full hne ⟨2, hdeg, hf1, hcl⟩⟩

end RepairedTheorems

/-! ### 5. Disconnected Graphs and Graphs with $\delta(G) = 0$ -/

section DisconnectedAndMinDegreeZero

variable {V : Type*}

private lemma isSecureDominatingSet_sum_top_pair {p q : ℕ} (i : Fin p) (j : Fin q) :
    IsSecureDominatingSet ((⊤ : SimpleGraph (Fin p)) ⊕g (⊤ : SimpleGraph (Fin q)))
      ({Sum.inl i, Sum.inr j} : Set (Fin p ⊕ Fin q)) := by
  have hdom : ∀ (i' : Fin p) (j' : Fin q),
      ((⊤ : SimpleGraph (Fin p)) ⊕g (⊤ : SimpleGraph (Fin q))).IsDominatingSet
        ({Sum.inl i', Sum.inr j'} : Set (Fin p ⊕ Fin q)) := by
    intro i' j'
    rw [isDominatingSet_pair_iff]
    rintro (a | b) hne₁ hne₂
    · exact Or.inl (by simp [show a ≠ i' from fun h ↦ hne₁ (congrArg Sum.inl h)])
    · exact Or.inr (by simp [show b ≠ j' from fun h ↦ hne₂ (congrArg Sum.inr h)])
  rw [isSecureDominatingSet_pair_iff Sum.inl_ne_inr]
  rintro (a | b) hne₁ hne₂
  · exact Or.inl ⟨by simp [show a ≠ i from fun h ↦ hne₁ (congrArg Sum.inl h)], hdom a j⟩
  · exact Or.inr ⟨by simp [show b ≠ j from fun h ↦ hne₂ (congrArg Sum.inr h)], hdom i b⟩

/-- A nonempty finite disconnected graph `G` satisfies $\mathrm{SEC}(G) = |V|$ if and only if `G`
is isomorphic to the disjoint union $K_p \cup K_q$ of two nonempty complete graphs with
$p + q = |V|$. -/
theorem secCoalitionNumber_eq_card_iff_of_not_connected [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hconn : ¬ G.Connected) :
    secCoalitionNumber G = Fintype.card V ↔
      ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p + q = Fintype.card V ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin p)) ⊕g (⊤ : SimpleGraph (Fin q))) := by
  refine ⟨fun hsec ↦ ?_, fun ⟨p, q, hp, hq, hpq, ⟨iso⟩⟩ ↦ ?_⟩
  · classical
    have hnpre : ¬ G.Preconnected := fun hp ↦ hconn ⟨hp⟩
    rw [SimpleGraph.Preconnected] at hnpre
    push Not at hnpre
    obtain ⟨u₀, w₀, hnreach⟩ := hnpre
    have hG : G ≠ ⊤ := fun htop ↦ hconn (htop ▸ SimpleGraph.connected_top)
    have hpair := (secCoalitionNumber_eq_card_iff_of_ne_top hG).mp hsec
    set S : Set V := {z : V | G.Reachable u₀ z}
    have hu₀S : u₀ ∈ S := SimpleGraph.Reachable.rfl
    have hw₀T : w₀ ∈ (Sᶜ : Set V) := hnreach
    have hno_cross : ∀ a ∈ S, ∀ b ∈ (Sᶜ : Set V), ¬ G.Adj a b :=
      fun _ ha _ hb hadj ↦ hb (ha.trans hadj.reachable)
    have hclS : G.IsClique S := by
      intro a₁ ha₁ a₂ ha₂ hne
      obtain ⟨y, _, hsd⟩ := hpair a₁
      have hdom := hsd.isDominatingSet
      rw [isDominatingSet_pair_iff] at hdom
      have hyT : y ∈ (Sᶜ : Set V) := by
        by_contra hyS
        rw [Set.notMem_compl_iff] at hyS
        have hw₀a₁ : w₀ ≠ a₁ := fun h ↦ hw₀T (h ▸ ha₁)
        have hw₀y : w₀ ≠ y := fun h ↦ hw₀T (h ▸ hyS)
        rcases hdom w₀ hw₀a₁ hw₀y with hadj | hadj
        · exact hno_cross a₁ ha₁ w₀ hw₀T hadj.symm
        · exact hno_cross y hyS w₀ hw₀T hadj.symm
      have ha₂y : a₂ ≠ y := fun h ↦ hyT (h ▸ ha₂)
      rcases hdom a₂ hne.symm ha₂y with hadj | hadj
      · exact hadj.symm
      · exact absurd hadj (hno_cross a₂ ha₂ y hyT)
    have hclT : G.IsClique (Sᶜ : Set V) := by
      intro b₁ hb₁ b₂ hb₂ hne
      obtain ⟨y, _, hsd⟩ := hpair b₁
      have hdom := hsd.isDominatingSet
      rw [isDominatingSet_pair_iff] at hdom
      have hyS : y ∈ S := by
        by_contra hyT
        have hu₀b₁ : u₀ ≠ b₁ := fun h ↦ hb₁ (h ▸ hu₀S)
        have hu₀y : u₀ ≠ y := fun h ↦ hyT (h ▸ hu₀S)
        rcases hdom u₀ hu₀b₁ hu₀y with hadj | hadj
        · exact hno_cross u₀ hu₀S b₁ hb₁ hadj
        · exact hno_cross u₀ hu₀S y hyT hadj
      have hb₂y : b₂ ≠ y := fun h ↦ hb₂ (h ▸ hyS)
      rcases hdom b₂ hne.symm hb₂y with hadj | hadj
      · exact hadj.symm
      · exact absurd hadj.symm (hno_cross y hyS b₂ hb₂)
    let p : ℕ := Fintype.card S
    let q : ℕ := Fintype.card (Sᶜ : Set V)
    have : Nonempty S := ⟨⟨u₀, hu₀S⟩⟩
    have : Nonempty (Sᶜ : Set V) := ⟨⟨w₀, hw₀T⟩⟩
    have hp : 0 < p := Fintype.card_pos
    have hq : 0 < q := Fintype.card_pos
    let eS : S ≃ Fin p := Fintype.equivFin S
    let eT : (Sᶜ : Set V) ≃ Fin q := Fintype.equivFin (Sᶜ : Set V)
    let f : Fin p ⊕ Fin q ≃ V := (eS.symm.sumCongr eT.symm).trans (Equiv.sumCompl (· ∈ S))
    have hpq : p + q = Fintype.card V := by
      have hcard := Fintype.card_congr f
      simpa using hcard
    have hiso : (⊤ : SimpleGraph (Fin p)) ⊕g (⊤ : SimpleGraph (Fin q)) ≃g G :=
      { toEquiv := f
        map_rel_iff' := by
          rintro (i | j) (i' | j')
          · simp only [f, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
              SimpleGraph.sum_adj, SimpleGraph.top_adj]
            exact ⟨fun hadj h ↦ G.ne_of_adj hadj (congrArg (fun x ↦ (eS.symm x : V)) h),
              fun hne ↦ hclS (eS.symm i).2 (eS.symm i').2
                (Subtype.coe_ne_coe.mpr (eS.symm.injective.ne hne))⟩
          · simp only [f, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
              SimpleGraph.sum_adj]
            exact ⟨fun hadj ↦ hno_cross _ (eS.symm i).2 _ (eT.symm j').2 hadj, False.elim⟩
          · simp only [f, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
              SimpleGraph.sum_adj]
            exact ⟨fun hadj ↦ hno_cross _ (eS.symm i').2 _ (eT.symm j).2 hadj.symm, False.elim⟩
          · simp only [f, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
              SimpleGraph.sum_adj, SimpleGraph.top_adj]
            exact ⟨fun hadj h ↦ G.ne_of_adj hadj (congrArg (fun x ↦ (eT.symm x : V)) h),
              fun hne ↦ hclT (eT.symm j).2 (eT.symm j').2
                (Subtype.coe_ne_coe.mpr (eT.symm.injective.ne hne))⟩ }
    exact ⟨p, q, hp, hq, hpq, ⟨hiso.symm⟩⟩
  · rw [secCoalitionNumber_eq_of_iso iso, ← hpq]
    have hcard : p + q = Fintype.card (Fin p ⊕ Fin q) := by simp
    rw [hcard, secCoalitionNumber_eq_card_iff]
    refine Or.inr ?_
    let i₀ : Fin p := ⟨0, hp⟩
    let j₀ : Fin q := ⟨0, hq⟩
    rintro (i | j)
    · exact ⟨Sum.inr j₀, Sum.inl_ne_inr.symm, isSecureDominatingSet_sum_top_pair i j₀⟩
    · exact ⟨Sum.inl i₀, Sum.inl_ne_inr,
        Set.pair_comm (Sum.inl i₀) (Sum.inr j) ▸ isSecureDominatingSet_sum_top_pair i₀ j⟩

/-- A nonempty finite graph `G` with minimum degree $\delta(G) = 0$ satisfies
$\mathrm{SEC}(G) = |V|$ if and only if `G` is isomorphic to $K_1 \cup K_{|V| - 1}$. -/
theorem secCoalitionNumber_eq_card_iff_of_minDegree_eq_zero [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : G.minDegree = 0) :
    secCoalitionNumber G = Fintype.card V ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 1)) ⊕g
        (⊤ : SimpleGraph (Fin (Fintype.card V - 1)))) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases eq_or_lt_of_le hpos with h1 | h2
  · have hcard1 : Fintype.card V = 1 := h1.symm
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hcard_rhs : Fintype.card (Fin 1 ⊕ Fin (Fintype.card V - 1)) = 1 := by
      simp [hcard1]
    have : Subsingleton (Fin 1 ⊕ Fin (Fintype.card V - 1)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let e : V ≃ Fin 1 ⊕ Fin (Fintype.card V - 1) :=
      Fintype.equivOfCardEq (by omega)
    refine ⟨fun _ ↦ ⟨{
      toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        rw [Subsingleton.elim x y]
        exact ⟨fun h ↦ False.elim ((SimpleGraph.loopless _).irrefl _ h),
          fun h ↦ False.elim (G.loopless.irrefl _ h)⟩ }⟩,
      fun _ ↦ secCoalitionNumber_of_subsingleton G⟩
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2
    obtain ⟨v₀, hv₀⟩ := G.minDegree_eq_zero_iff.mp hδ
    have hnot_conn : ¬ G.Connected := fun hc ↦ hc.preconnected.not_isIsolated v₀ hv₀
    rw [secCoalitionNumber_eq_card_iff_of_not_connected hnot_conn]
    refine ⟨fun ⟨p, q, hp, hq, hpq, ⟨iso⟩⟩ ↦ ?_, fun ⟨iso⟩ ↦ ?_⟩
    · cases hcases : iso v₀ with
      | inl i =>
        have hp1 : p = 1 := by
          by_contra hpne
          have : Nontrivial (Fin p) :=
            Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (by omega : 1 < p))
          obtain ⟨i', hi'⟩ := exists_ne i
          have hadj_sum :
              ((⊤ : SimpleGraph (Fin p)) ⊕g (⊤ : SimpleGraph (Fin q))).Adj
                (iso v₀) (Sum.inl i') := by
            rw [hcases]
            simp [hi'.symm]
          have hadj_G : G.Adj v₀ (iso.symm (Sum.inl i')) := by
            rw [← iso.map_adj_iff, iso.apply_symm_apply]
            exact hadj_sum
          exact hv₀ _ hadj_G
        have hq_eq : q = Fintype.card V - 1 := by omega
        subst hp1 hq_eq
        exact ⟨iso⟩
      | inr j =>
        have hq1 : q = 1 := by
          by_contra hqne
          have : Nontrivial (Fin q) :=
            Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (by omega : 1 < q))
          obtain ⟨j', hj'⟩ := exists_ne j
          have hadj_sum :
              ((⊤ : SimpleGraph (Fin p)) ⊕g (⊤ : SimpleGraph (Fin q))).Adj
                (iso v₀) (Sum.inr j') := by
            rw [hcases]
            simp [hj'.symm]
          have hadj_G : G.Adj v₀ (iso.symm (Sum.inr j')) := by
            rw [← iso.map_adj_iff, iso.apply_symm_apply]
            exact hadj_sum
          exact hv₀ _ hadj_G
        have hp_eq : p = Fintype.card V - 1 := by omega
        subst hq1 hp_eq
        exact ⟨iso.trans SimpleGraph.Iso.sumComm⟩
    · exact ⟨1, Fintype.card V - 1, Nat.zero_lt_one, by omega, by omega, ⟨iso⟩⟩

end DisconnectedAndMinDegreeZero

end Papers.arxiv_2511_21170
