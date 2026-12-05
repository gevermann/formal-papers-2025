module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2511_08333.Defs

/-!
# Lift Graphs, Lift Tournaments, Walk Polynomials, and Almost-Transitive Tournaments

Graph, digraph, and tournament constructions and lift-structure predicates for the formalization
of `arXiv:2511.08333v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.08333».directedPathDigraph`, `Papers.«arxiv-2511.08333».graphCopies`,
  `Papers.«arxiv-2511.08333».IsPathLeaf`, `Papers.«arxiv-2511.08333».IsCCentral`: directed path
  $\vec{P}_n$, disjoint graph copies $d\Gamma$, leaf vertices, and $c$-central path vertices.
- `Papers.«arxiv-2511.08333».IsLiftGraphTypeI`, `Papers.«arxiv-2511.08333».IsLiftGraphTypeII`:
  lift graphs of types I and II.
- `Papers.«arxiv-2511.08333».tournamentJoin`, `Papers.«arxiv-2511.08333».tournamentCopies`,
  `Papers.«arxiv-2511.08333».tournamentIndexedJoin`: tournament joins $\Gamma_1 \oplus \Gamma_2$,
  $d\Gamma$, and $\bigoplus_{t=0}^{m-1} a_t \Gamma_t$.
- `Papers.«arxiv-2511.08333».walkPoly`, `Papers.«arxiv-2511.08333».almostTransitiveTournament`:
  walk polynomial $\mathrm{Walk}_{\Gamma, d}$ and almost-transitive tournament $T_t$.
- `Papers.«arxiv-2511.08333».IsLiftTournamentTypeI`,
  `Papers.«arxiv-2511.08333».IsLiftTournamentTypeII`: lift tournaments of types I and II.
- `Papers.«arxiv-2511.08333».charpoly_adjMatrix_sum`: characteristic polynomial of disjoint graph
  sums.

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 2 (`paper.tex:324-338`): digraphs, graphs, tournaments, and copies.
  - Section 3 (`paper.tex:397`): directed path $\vec{P}_n$.
  - Section 4 (`paper.tex:531-565`, `paper.tex:638-647`): lift graphs of types I and II, $C_n$,
    $P_n$, and $c$-central vertices.
  - Section 6 (`paper.tex:1127-1238`, `\label{fig:T3}`): lift tournaments of types I and II,
    tournament joins, walk polynomials $\mathrm{Walk}_{\Gamma, d}$, and almost-transitive
    tournaments $T_t$.

## Formalization notes

None in this module (see `## Formalization Notes` in `Papers/arxiv-2511.08333/README.md` for notes
on downstream statements).
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Directed paths, disjoint graph unions, $c$-central path vertices, and lift graphs -/

/-- The directed path digraph $\vec{P}_n$ on `Fin n` with arcs $i \to i + 1$. -/
def directedPathDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := (j : ℕ) = (i : ℕ) + 1

lemma directedPathDigraph_def (n : ℕ) :
    directedPathDigraph n = ⟨fun i j : Fin n ↦ (j : ℕ) = (i : ℕ) + 1⟩ := by
  rfl

@[simp]
theorem directedPathDigraph_adj {n : ℕ} (i j : Fin n) :
    (directedPathDigraph n).Adj i j ↔ (j : ℕ) = (i : ℕ) + 1 := by
  rfl

/-- Disjoint union $d \Gamma$ of $d$ copies of a simple graph $\Gamma$. -/
def graphCopies {V : Type*} (d : ℕ) (G : SimpleGraph V) : SimpleGraph (Σ _ : Fin d, V) :=
  SimpleGraph.disjointUnion fun _ : Fin d ↦ G

lemma graphCopies_def {V : Type*} (d : ℕ) (G : SimpleGraph V) :
    graphCopies d G = SimpleGraph.disjointUnion fun _ : Fin d ↦ G := by
  rfl

@[simp]
theorem adjMatrix_sum_toDigraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).toDigraph.adjMatrix ℤ =
      Matrix.fromBlocks (G₁.toDigraph.adjMatrix ℤ) 0 0 (G₂.toDigraph.adjMatrix ℤ) := by
  classical
  ext (u₁ | u₂) (v₁ | v₂) <;> simp

theorem charpoly_adjMatrix_sum {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ((G₁ ⊕g G₂).toDigraph.adjMatrix ℤ).charpoly =
      (G₁.toDigraph.adjMatrix ℤ).charpoly * (G₂.toDigraph.adjMatrix ℤ).charpoly := by
  have h := adjMatrix_sum_toDigraph G₁ G₂
  rw [h]
  rw [Matrix.charpoly_fromBlocks_zero₁₂]

theorem walkSum_fromBlocks_diag {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (A₁ : Matrix V₁ V₁ ℤ) (A₂ : Matrix V₂ V₂ ℤ) (k : ℕ) :
    walkSum (Matrix.fromBlocks A₁ 0 0 A₂) k = walkSum A₁ k + walkSum A₂ k := by
  have hpow : (Matrix.fromBlocks A₁ 0 0 A₂) ^ k = Matrix.fromBlocks (A₁ ^ k) 0 0 (A₂ ^ k) := by
    induction k with
    | zero => simp [Matrix.fromBlocks_one]
    | succ m ih => simp [pow_succ, ih, Matrix.fromBlocks_multiply]
  rw [walkSum_eq_sum, hpow, walkSum_eq_sum, walkSum_eq_sum, Fintype.sum_sum_type]
  congr 1 <;> refine sum_congr rfl fun u _ ↦ ?_ <;> simp [Fintype.sum_sum_type]

theorem walkSum_adjMatrix_sum {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    walkSum ((G₁ ⊕g G₂).toDigraph.adjMatrix ℤ) k =
      walkSum (G₁.toDigraph.adjMatrix ℤ) k + walkSum (G₂.toDigraph.adjMatrix ℤ) k := by
  rw [adjMatrix_sum_toDigraph, walkSum_fromBlocks_diag]

/-- A leaf vertex of the path graph $P_n$ (`SimpleGraph.pathGraph n`), i.e., a vertex of degree
$1$. -/
def IsPathLeaf {n : ℕ} (v : Fin n) : Prop :=
  (SimpleGraph.pathGraph n).degree v = 1

lemma isPathLeaf_def {n : ℕ} (v : Fin n) :
    IsPathLeaf v = ((SimpleGraph.pathGraph n).degree v = 1) := by
  rfl

@[simp]
theorem isPathLeaf_iff {n : ℕ} {v : Fin n} :
    IsPathLeaf v ↔ (SimpleGraph.pathGraph n).degree v = 1 := by
  rfl

/-- A vertex $v \in V(P_n)$ is $c$-central if the minimum graph distance in $P_n$ from $v$ to a
leaf vertex of $P_n$ is $c$. -/
def IsCCentral {n : ℕ} (c : ℕ) (v : Fin n) : Prop :=
  (∃ u : Fin n, IsPathLeaf u ∧ (SimpleGraph.pathGraph n).dist v u = c) ∧
    ∀ u : Fin n, IsPathLeaf u → c ≤ (SimpleGraph.pathGraph n).dist v u

lemma isCCentral_def {n : ℕ} (c : ℕ) (v : Fin n) :
    IsCCentral c v =
      ((∃ u : Fin n, IsPathLeaf u ∧ (SimpleGraph.pathGraph n).dist v u = c) ∧
        ∀ u : Fin n, IsPathLeaf u → c ≤ (SimpleGraph.pathGraph n).dist v u) := by
  rfl

/-- An $(e, f)$-lift graph of type I (`paper.tex:531-541`), with integer-exponent range guards
$e \ge 2$ and $1 \le f \le e - 1$ ensuring $e - 2 \ge 0$ in `(L1a)` and $e - f - 1 \ge 0$ in
`(L1b)`. -/
def IsLiftGraphTypeI {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e f : ℕ) : Prop :=
  2 ≤ e ∧ 1 ≤ f ∧ f + 1 ≤ e ∧
    (∀ k : ℕ, (2 : ℤ) ^ (e - 2) ∣ walkSum (G.toDigraph.adjMatrix ℤ) k) ∧
    ∀ k ∈ Icc 1 (e - 1),
      polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k ≡
        (if k = f then (2 : ℤ) ^ (e - f - 1) else 0) [ZMOD (2 : ℤ) ^ (e - k)]

lemma isLiftGraphTypeI_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e f : ℕ) :
    IsLiftGraphTypeI G e f =
      (2 ≤ e ∧ 1 ≤ f ∧ f + 1 ≤ e ∧
        (∀ k : ℕ, (2 : ℤ) ^ (e - 2) ∣ walkSum (G.toDigraph.adjMatrix ℤ) k) ∧
        ∀ k ∈ Icc 1 (e - 1),
          polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k ≡
            (if k = f then (2 : ℤ) ^ (e - f - 1) else 0) [ZMOD (2 : ℤ) ^ (e - k)]) := by
  rfl

/-- An $e$-lift graph of type II (`paper.tex:549-559`). -/
def IsLiftGraphTypeII {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e : ℕ) : Prop :=
  (∀ k ∈ Icc 0 e,
    walkSum (G.toDigraph.adjMatrix ℤ) k ≡
      (if k = e then 2 else 0) [ZMOD (2 : ℤ) ^ (e + 2 - k)]) ∧
  ∀ k ∈ Icc 1 (e + 1),
    (2 : ℤ) ^ (e + 2 - k) ∣ polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k

lemma isLiftGraphTypeII_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e : ℕ) :
    IsLiftGraphTypeII G e =
      ((∀ k ∈ Icc 0 e,
        walkSum (G.toDigraph.adjMatrix ℤ) k ≡
          (if k = e then 2 else 0) [ZMOD (2 : ℤ) ^ (e + 2 - k)]) ∧
      ∀ k ∈ Icc 1 (e + 1),
        (2 : ℤ) ^ (e + 2 - k) ∣ polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k) := by
  rfl

/-! ### Tournament joins, walk polynomials, almost-transitive tournaments, and lift tournaments -/

/-- The join $\Gamma_1 \oplus \Gamma_2$ of two digraphs (tournaments), having components $\Gamma_1$
and $\Gamma_2$ together with arcs from every vertex of $\Gamma_2$ to every vertex of $\Gamma_1$
(`paper.tex:1151-1158`). -/
def tournamentJoin {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂) : Digraph (V₁ ⊕ V₂) where
  Adj u v :=
    match u, v with
    | .inl u₁, .inl v₁ => D₁.Adj u₁ v₁
    | .inl _, .inr _ => False
    | .inr _, .inl _ => True
    | .inr u₂, .inr v₂ => D₂.Adj u₂ v₂

lemma tournamentJoin_def {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    tournamentJoin D₁ D₂ =
      ⟨fun u v ↦ match u, v with
        | .inl u₁, .inl v₁ => D₁.Adj u₁ v₁
        | .inl _, .inr _ => False
        | .inr _, .inl _ => True
        | .inr u₂, .inr v₂ => D₂.Adj u₂ v₂⟩ := by
  rfl

@[simp]
theorem tournamentJoin_adj_inl_inl {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (u v : V₁) : (tournamentJoin D₁ D₂).Adj (.inl u) (.inl v) ↔ D₁.Adj u v := by
  rfl

@[simp]
theorem tournamentJoin_adj_inr_inr {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (u v : V₂) : (tournamentJoin D₁ D₂).Adj (.inr u) (.inr v) ↔ D₂.Adj u v := by
  rfl

@[simp]
theorem tournamentJoin_adj_inl_inr {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (u : V₁) (v : V₂) : ¬ (tournamentJoin D₁ D₂).Adj (.inl u) (.inr v) := by
  exact not_false

@[simp]
theorem tournamentJoin_adj_inr_inl {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (u : V₂) (v : V₁) : (tournamentJoin D₁ D₂).Adj (.inr u) (.inl v) := by
  trivial

theorem adjMatrix_tournamentJoin {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    (tournamentJoin D₁ D₂).adjMatrix ℤ =
      Matrix.fromBlocks (D₁.adjMatrix ℤ) 0 (Matrix.of fun _ _ ↦ 1) (D₂.adjMatrix ℤ) := by
  classical
  ext (u₁ | u₂) (v₁ | v₂) <;> simp

theorem charpoly_adjMatrix_tournamentJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    ((tournamentJoin D₁ D₂).adjMatrix ℤ).charpoly =
      (D₁.adjMatrix ℤ).charpoly * (D₂.adjMatrix ℤ).charpoly := by
  rw [adjMatrix_tournamentJoin, Matrix.charpoly_fromBlocks_zero₁₂]

theorem isTournament_tournamentJoin {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (h₁ : D₁.IsTournament) (h₂ : D₂.IsTournament) :
    (tournamentJoin D₁ D₂).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · rintro (v₁ | v₂)
    · exact h₁.1 v₁
    · exact h₂.1 v₂
  · rintro (u₁ | u₂) (v₁ | v₂) hne
    · exact h₁.2 fun h ↦ hne (congrArg Sum.inl h)
    · simp
    · simp
    · exact h₂.2 fun h ↦ hne (congrArg Sum.inr h)

/-- The $d$-fold join $d\Gamma = \bigoplus_{i=1}^d \Gamma$ of a tournament $\Gamma$ with itself
(`paper.tex:1159`). -/
def tournamentCopies {V : Type*} (d : ℕ) (D : Digraph V) : Digraph (Fin d × V) where
  Adj x y := y.1 < x.1 ∨ (x.1 = y.1 ∧ D.Adj x.2 y.2)

lemma tournamentCopies_def {V : Type*} (d : ℕ) (D : Digraph V) :
    tournamentCopies d D =
      ⟨fun x y : Fin d × V ↦ y.1 < x.1 ∨ (x.1 = y.1 ∧ D.Adj x.2 y.2)⟩ := by
  rfl

@[simp]
theorem tournamentCopies_adj {V : Type*} (d : ℕ) (D : Digraph V) (x y : Fin d × V) :
    (tournamentCopies d D).Adj x y ↔ y.1 < x.1 ∨ (x.1 = y.1 ∧ D.Adj x.2 y.2) := by
  rfl

theorem isTournament_tournamentCopies {V : Type*} (d : ℕ) {D : Digraph V} (hD : D.IsTournament) :
    (tournamentCopies d D).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne] at hD ⊢
  refine ⟨fun ⟨i, v⟩ ↦ ?_, fun ⟨i, u⟩ ⟨j, v⟩ hne ↦ ?_⟩
  · simp [hD.1 v]
  · simp only [tournamentCopies_adj]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr (le_of_lt hij), ne_of_lt hij, (ne_of_lt hij).symm]
    · have huv : u ≠ v := fun h ↦ hne (Prod.ext rfl h)
      simp [hD.2 huv]
    · simp [hji, not_lt.mpr (le_of_lt hji), ne_of_lt hji, (ne_of_lt hji).symm]

/-- Iterated join $\bigoplus_{t=0}^{m-1} a_t D_t$ of an indexed family of tournaments with
multiplicities $a_t \in \mathbb{N}$. -/
def tournamentIndexedJoin {m : ℕ} {V : Fin m → Type*} (a : Fin m → ℕ)
    (D : ∀ t : Fin m, Digraph (V t)) : Digraph (Σ t : Fin m, Fin (a t) × V t) where
  Adj x y :=
    y.1 < x.1 ∨
      ∃ h : x.1 = y.1,
        (h ▸ x.2).1 > y.2.1 ∨ ((h ▸ x.2).1 = y.2.1 ∧ (D y.1).Adj (h ▸ x.2).2 y.2.2)

lemma tournamentIndexedJoin_def {m : ℕ} {V : Fin m → Type*} (a : Fin m → ℕ)
    (D : ∀ t : Fin m, Digraph (V t)) :
    tournamentIndexedJoin a D =
      ⟨fun x y ↦ y.1 < x.1 ∨
        ∃ h : x.1 = y.1,
          (h ▸ x.2).1 > y.2.1 ∨ ((h ▸ x.2).1 = y.2.1 ∧ (D y.1).Adj (h ▸ x.2).2 y.2.2)⟩ := by
  rfl

theorem isTournament_tournamentIndexedJoin {m : ℕ} {V : Fin m → Type*} (a : Fin m → ℕ)
    {D : ∀ t : Fin m, Digraph (V t)} (hD : ∀ t, (D t).IsTournament) :
    (tournamentIndexedJoin a D).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun ⟨t, r, v⟩ ↦ ?_, fun ⟨t₁, r₁, u₁⟩ ⟨t₂, r₂, u₂⟩ hne ↦ ?_⟩
  · have hloop := (Digraph.isTournament_iff_isLoopless_and_forall_ne.mp (hD t)).1 v
    simp [tournamentIndexedJoin_def, hloop]
  · simp only [tournamentIndexedJoin_def]
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt), ne_of_lt hlt, (ne_of_lt hlt).symm]
    · simp only [lt_irrefl, exists_prop, true_and, false_or]
      rcases lt_trichotomy r₁ r₂ with hrlt | rfl | hrgt
      · simp [hrlt, not_lt.mpr (le_of_lt hrlt), ne_of_lt hrlt, (ne_of_lt hrlt).symm]
      · have hu : u₁ ≠ u₂ := fun h ↦ hne (by subst h; rfl)
        have ht := (Digraph.isTournament_iff_isLoopless_and_forall_ne.mp (hD t₁)).2 hu
        simpa using ht
      · simp [hrgt, not_lt.mpr (le_of_lt hrgt), ne_of_lt hrgt, (ne_of_lt hrgt).symm]
    · simp [hgt, not_lt.mpr (le_of_lt hgt), ne_of_lt hgt, (ne_of_lt hgt).symm]

/-- The walk polynomial $\mathrm{Walk}_{\Gamma, d}(x) = x^d + \sum_{i=1}^d (\mathbf{1}^\top A^{i-1}
\mathbf{1}) x^{d-i}$ of a finite digraph $\Gamma$ (`paper.tex:1182-1186`). -/
noncomputable def walkPoly {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (d : ℕ) : ℤ[X] :=
  X ^ d + ∑ i ∈ Icc 1 d, C (walkSum (D.adjMatrix ℤ) (i - 1)) * X ^ (d - i)

lemma walkPoly_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (d : ℕ) :
    walkPoly D d =
      X ^ d + ∑ i ∈ Icc 1 d, C (walkSum (D.adjMatrix ℤ) (i - 1)) * X ^ (d - i) := by
  rfl

private theorem walkPoly_tail_degree_lt {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (d : ℕ) :
    (∑ i ∈ Icc 1 d, C (walkSum (D.adjMatrix ℤ) (i - 1)) * X ^ (d - i)).degree <
      (X ^ d : ℤ[X]).degree := by
  refine (degree_sum_le _ _).trans_lt ?_
  rw [degree_X_pow]
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi ↦ ?_
  rw [mem_Icc] at hi
  calc
    (C (walkSum (D.adjMatrix ℤ) (i - 1)) * X ^ (d - i)).degree
        ≤ (C (walkSum (D.adjMatrix ℤ) (i - 1))).degree + (X ^ (d - i) : ℤ[X]).degree :=
          degree_mul_le _ _
    _ ≤ 0 + ((d - i : ℕ) : WithBot ℕ) := add_le_add degree_C_le (by simp)
    _ < ((d : ℕ) : WithBot ℕ) := by
        rw [zero_add]
        exact Nat.cast_lt.mpr (by omega)

theorem monic_walkPoly {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (d : ℕ) :
    (walkPoly D d).Monic := by
  rw [walkPoly_def]
  exact (monic_X_pow d).add_of_left (walkPoly_tail_degree_lt D d)

@[simp]
theorem natDegree_walkPoly {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (d : ℕ) :
    (walkPoly D d).natDegree = d := by
  rw [walkPoly_def, natDegree_add_eq_left_of_degree_lt (walkPoly_tail_degree_lt D d),
    natDegree_X_pow]

@[simp]
theorem leadingCoeff_walkPoly {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (d : ℕ) :
    (walkPoly D d).leadingCoeff = 1 :=
  (monic_walkPoly D d).leadingCoeff

theorem polyTopCoeff_walkPoly_zero {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (d : ℕ) :
    polyTopCoeff (walkPoly D d) 0 = 1 :=
  polyTopCoeff_monic_zero (monic_walkPoly D d)

theorem polyTopCoeff_walkPoly {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) {d k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    polyTopCoeff (walkPoly D d) k = walkSum (D.adjMatrix ℤ) (k - 1) := by
  rw [polyTopCoeff_of_le (by rw [natDegree_walkPoly]; exact hkd), natDegree_walkPoly, walkPoly_def,
    coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add]
  change (Polynomial.lcoeff ℤ (d - k))
    (∑ i ∈ Icc 1 d, C (walkSum (D.adjMatrix ℤ) (i - 1)) * X ^ (d - i)) =
      walkSum (D.adjMatrix ℤ) (k - 1)
  rw [map_sum]
  have hmem : k ∈ Icc 1 d := mem_Icc.mpr ⟨hk1, hkd⟩
  rw [sum_eq_single k]
  · simp
  · intro i hi hne
    rw [mem_Icc] at hi
    have hsub : d - k ≠ d - i := by omega
    simp [lcoeff_apply, coeff_X_pow, hsub]
  · intro hnot
    exact absurd hmem hnot

/-- The almost-transitive tournament $T_t$ on `Fin (t + 2)`, obtained from the transitive
tournament $0 < 1 < \dots < t + 1$ by reversing the single arc $(0, t + 1)$ to $(t + 1, 0)$
(`paper.tex:1203-1238`, `\label{fig:T3}`). -/
def almostTransitiveTournament (t : ℕ) : Digraph (Fin (t + 2)) where
  Adj i j :=
    ((i : ℕ) < (j : ℕ) ∧ ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = t + 1)) ∨
      ((i : ℕ) = t + 1 ∧ (j : ℕ) = 0)

lemma almostTransitiveTournament_def (t : ℕ) :
    almostTransitiveTournament t =
      ⟨fun i j : Fin (t + 2) ↦
        ((i : ℕ) < (j : ℕ) ∧ ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = t + 1)) ∨
          ((i : ℕ) = t + 1 ∧ (j : ℕ) = 0)⟩ := by
  rfl

@[simp]
theorem almostTransitiveTournament_adj (t : ℕ) (i j : Fin (t + 2)) :
    (almostTransitiveTournament t).Adj i j ↔
      ((i : ℕ) < (j : ℕ) ∧ ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = t + 1)) ∨
        ((i : ℕ) = t + 1 ∧ (j : ℕ) = 0) := by
  rfl

theorem isTournament_almostTransitiveTournament (t : ℕ) :
    (almostTransitiveTournament t).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [almostTransitiveTournament_adj]
    rintro (⟨hlt, _⟩ | ⟨h1, h2⟩) <;> omega
  · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp only [almostTransitiveTournament_adj]
    omega

/-- An $(e, f)$-lift tournament of type I (`paper.tex:1127-1137`), with integer-exponent range
guards $1 \le f \le e - 1$ ensuring $e - f - 1 \ge 0$ in `(LT1b)`. -/
def IsLiftTournamentTypeI {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (e f : ℕ) : Prop :=
  D.IsTournament ∧ 1 ≤ f ∧ f + 1 ≤ e ∧
    (∀ k ∈ Icc 0 (e - 1), (2 : ℤ) ^ (e - k) ∣ walkSum (D.adjMatrix ℤ) k) ∧
    ∀ k ∈ Icc 1 (e - 1),
      polyTopCoeff (D.adjMatrix ℤ).charpoly k ≡
        (if k = f then (2 : ℤ) ^ (e - f - 1) else 0) [ZMOD (2 : ℤ) ^ (e - k)]

lemma isLiftTournamentTypeI_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (e f : ℕ) :
    IsLiftTournamentTypeI D e f =
      (D.IsTournament ∧ 1 ≤ f ∧ f + 1 ≤ e ∧
        (∀ k ∈ Icc 0 (e - 1), (2 : ℤ) ^ (e - k) ∣ walkSum (D.adjMatrix ℤ) k) ∧
        ∀ k ∈ Icc 1 (e - 1),
          polyTopCoeff (D.adjMatrix ℤ).charpoly k ≡
            (if k = f then (2 : ℤ) ^ (e - f - 1) else 0) [ZMOD (2 : ℤ) ^ (e - k)]) := by
  rfl

/-- An $e$-lift tournament of type II (`paper.tex:1140-1145`). -/
def IsLiftTournamentTypeII {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (e : ℕ) : Prop :=
  D.IsTournament ∧ 2 ≤ e ∧
    (∀ k : ℕ, k + 3 ≤ e → (2 : ℤ) ^ e ∣ walkSum (D.adjMatrix ℤ) k) ∧
    walkSum (D.adjMatrix ℤ) (e - 2) ≡ 2 [ZMOD 4] ∧
    walkSum (D.adjMatrix ℤ) (e - 1) ≡ 1 [ZMOD 2] ∧
    ∀ k : ℕ, 1 ≤ k → k + 2 ≤ e → (2 : ℤ) ^ e ∣ polyTopCoeff (D.adjMatrix ℤ).charpoly k

lemma isLiftTournamentTypeII_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (e : ℕ) :
    IsLiftTournamentTypeII D e =
      (D.IsTournament ∧ 2 ≤ e ∧
        (∀ k : ℕ, k + 3 ≤ e → (2 : ℤ) ^ e ∣ walkSum (D.adjMatrix ℤ) k) ∧
        walkSum (D.adjMatrix ℤ) (e - 2) ≡ 2 [ZMOD 4] ∧
        walkSum (D.adjMatrix ℤ) (e - 1) ≡ 1 [ZMOD 2] ∧
        ∀ k : ℕ, 1 ≤ k → k + 2 ≤ e →
          (2 : ℤ) ^ e ∣ polyTopCoeff (D.adjMatrix ℤ).charpoly k) := by
  rfl

/-! ### Matrix-to-digraph, graph, and tournament correspondences -/

theorem isUnitDiagPmOneMatrix_pmOneMatrixOfDigraph {V : Type*} {D : Digraph V}
    (hD : D.IsLoopless) :
    IsUnitDiagPmOneMatrix (pmOneMatrixOfDigraph D) := by
  classical
  rw [isUnitDiagPmOneMatrix_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · simp [pmOneMatrixOfDigraph_apply, hD i]
  · rw [pmOneMatrixOfDigraph_apply]
    split_ifs <;> simp

theorem pmOneMatrixOfDigraph_mem_unitDiagPmOneMatrices {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsLoopless) :
    pmOneMatrixOfDigraph D ∈ unitDiagPmOneMatrices n :=
  mem_unitDiagPmOneMatrices.mpr (isUnitDiagPmOneMatrix_pmOneMatrixOfDigraph hD)

theorem pmOneMatrixOfGraph_mem_symmUnitDiagPmOneMatrices {n : ℕ} (G : SimpleGraph (Fin n)) :
    pmOneMatrixOfGraph G ∈ symmUnitDiagPmOneMatrices n := by
  classical
  rw [mem_symmUnitDiagPmOneMatrices]
  refine ⟨?_, ?_⟩
  · rw [← pmOneMatrixOfDigraph_toDigraph]
    exact isUnitDiagPmOneMatrix_pmOneMatrixOfDigraph fun i ↦ G.loopless.irrefl i
  · ext i j
    rw [Matrix.transpose_apply, ← pmOneMatrixOfDigraph_toDigraph, pmOneMatrixOfDigraph_apply,
      pmOneMatrixOfDigraph_apply]
    simp [G.adj_comm]

theorem pmOneMatrixOfDigraph_mem_skewUnitDiagPmOneMatrices {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsTournament) :
    pmOneMatrixOfDigraph D ∈ skewUnitDiagPmOneMatrices n := by
  classical
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne] at hD
  rw [mem_skewUnitDiagPmOneMatrices]
  refine ⟨isUnitDiagPmOneMatrix_pmOneMatrixOfDigraph hD.1, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [pmOneMatrixOfDigraph_apply, hD.1 i]
  · have hji : j ≠ i := Ne.symm hij
    have hadj := hD.2 hji
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, hij,
      hji, ↓reduceIte, sub_zero, pmOneMatrixOfDigraph_apply]
    by_cases h : D.Adj j i
    · have hn : ¬ D.Adj i j := fun hij' ↦ (hadj.mp h) hij'
      simp [h, hn]
    · have hp : D.Adj i j := hadj.not_left.mp h
      simp [h, hp]

theorem exists_loopless_digraph_of_mem_unitDiagPmOneMatrices {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M ∈ unitDiagPmOneMatrices n) :
    ∃ D : Digraph (Fin n), D.IsLoopless ∧ pmOneMatrixOfDigraph D = M := by
  rw [mem_unitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff] at hM
  refine ⟨⟨fun i j ↦ M i j = -1⟩, fun i ↦ ?_, ?_⟩
  · change ¬ M i i = -1
    rw [hM.1 i]
    decide
  · classical
    ext i j
    rw [pmOneMatrixOfDigraph_apply]
    rcases hM.2 i j with h1 | hm1
    · simp [h1]
    · simp [hm1]

theorem exists_graph_of_mem_symmUnitDiagPmOneMatrices {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M ∈ symmUnitDiagPmOneMatrices n) :
    ∃ G : SimpleGraph (Fin n), pmOneMatrixOfGraph G = M := by
  rw [mem_symmUnitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff] at hM
  refine ⟨{
    Adj := fun i j ↦ M i j = -1
    symm := ⟨fun i j h ↦ by
      have ht := congrFun (congrFun hM.2 i) j
      simpa [Matrix.transpose_apply, h] using ht⟩
    loopless := ⟨fun i h ↦ by
      rw [hM.1.1 i] at h
      omega⟩
  }, ?_⟩
  classical
  rw [← pmOneMatrixOfDigraph_toDigraph]
  ext i j
  rw [pmOneMatrixOfDigraph_apply]
  rcases hM.1.2 i j with h1 | hm1
  · simp [h1]
  · simp [hm1]

theorem exists_tournament_of_mem_skewUnitDiagPmOneMatrices {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M ∈ skewUnitDiagPmOneMatrices n) :
    ∃ D : Digraph (Fin n), D.IsTournament ∧ pmOneMatrixOfDigraph D = M := by
  rw [mem_skewUnitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff] at hM
  refine ⟨⟨fun i j ↦ M i j = -1⟩, ?_, ?_⟩
  · rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun i h ↦ ?_, fun i j hij ↦ ?_⟩
    · change M i i = -1 at h
      rw [hM.1.1 i] at h
      omega
    · have hskew := congrFun (congrFun hM.2 j) i
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, hij,
        Ne.symm hij, ↓reduceIte, sub_zero] at hskew
      change M i j = -1 ↔ ¬ M j i = -1
      rcases hM.1.2 i j with h1 | hm1 <;> omega
  · classical
    ext i j
    rw [pmOneMatrixOfDigraph_apply]
    rcases hM.1.2 i j with h1 | hm1
    · simp [h1]
    · simp [hm1]

private def digraphMapEquiv {U V : Type*} (e : U ≃ V) (D : Digraph U) : Digraph V where
  Adj u v := D.Adj (e.symm u) (e.symm v)

private theorem reindex_pmOneMatrixOfDigraph {U V : Type*} (e : U ≃ V) (D : Digraph U) :
    Matrix.reindex e e (pmOneMatrixOfDigraph D) = pmOneMatrixOfDigraph (digraphMapEquiv e D) := by
  classical
  ext u v
  simp [pmOneMatrixOfDigraph_apply, digraphMapEquiv]

theorem charpolyResidue_of_loopless_digraph_mem_charpolyModSet {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hD : D.IsLoopless) {n : ℕ} (hn : Fintype.card V = n) (e : ℕ) :
    (fun i : Icc 2 e ↦ ((polyTopCoeff (pmOneMatrixOfDigraph D).charpoly (i : ℕ) : ℤ) :
        ZMod (2 ^ e))) ∈ charpolyModSet e (unitDiagPmOneMatrices n) := by
  rw [mem_charpolyModSet]
  let φ : V ≃ Fin n := hn ▸ Fintype.equivFin V
  refine ⟨pmOneMatrixOfDigraph (digraphMapEquiv φ D), ?_, ?_⟩
  · exact pmOneMatrixOfDigraph_mem_unitDiagPmOneMatrices fun v ↦ hD (φ.symm v)
  · ext i
    rw [charpolyResidueTuple_apply, ← reindex_pmOneMatrixOfDigraph φ D, Matrix.charpoly_reindex]

theorem charpolyResidue_of_graph_mem_charpolyModSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hn : Fintype.card V = n) (e : ℕ) :
    (fun i : Icc 2 e ↦ ((polyTopCoeff (pmOneMatrixOfGraph G).charpoly (i : ℕ) : ℤ) :
        ZMod (2 ^ e))) ∈ charpolyModSet e (symmUnitDiagPmOneMatrices n) := by
  rw [mem_charpolyModSet]
  let φ : V ≃ Fin n := hn ▸ Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap φ.symm G
  have hmat : Matrix.reindex φ φ (pmOneMatrixOfGraph G) = pmOneMatrixOfGraph G' := by
    rw [← pmOneMatrixOfDigraph_toDigraph, ← pmOneMatrixOfDigraph_toDigraph]
    exact reindex_pmOneMatrixOfDigraph φ G.toDigraph
  refine ⟨pmOneMatrixOfGraph G', pmOneMatrixOfGraph_mem_symmUnitDiagPmOneMatrices G', ?_⟩
  ext i
  rw [charpolyResidueTuple_apply, ← hmat, Matrix.charpoly_reindex]

theorem charpolyResidue_of_tournament_mem_charpolyModSet {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament) {n : ℕ} (hn : Fintype.card V = n) (e : ℕ) :
    (fun i : Icc 2 e ↦ ((polyTopCoeff (pmOneMatrixOfDigraph D).charpoly (i : ℕ) : ℤ) :
        ZMod (2 ^ e))) ∈ charpolyModSet e (skewUnitDiagPmOneMatrices n) := by
  rw [mem_charpolyModSet]
  let φ : V ≃ Fin n := hn ▸ Fintype.equivFin V
  have hT : (digraphMapEquiv φ D).IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne] at hD ⊢
    exact ⟨fun v ↦ hD.1 (φ.symm v),
      fun u v huv ↦ hD.2 (fun h ↦ huv (φ.symm.injective h))⟩
  refine ⟨pmOneMatrixOfDigraph (digraphMapEquiv φ D),
    pmOneMatrixOfDigraph_mem_skewUnitDiagPmOneMatrices hT, ?_⟩
  ext i
  rw [charpolyResidueTuple_apply, ← reindex_pmOneMatrixOfDigraph φ D, Matrix.charpoly_reindex]

end Papers.arxiv_2511_08333
