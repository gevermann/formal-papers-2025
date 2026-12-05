module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Riazanov, Anastasia Sofronova, Dmitry
   Sokolov, Weiqiang Yuan, "Searching for Falsified Clause in Random (log n)-CNFs is Hard for
   Randomized Communication", arXiv:2507.12124, https://arxiv.org/abs/2507.12124. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for randomized communication lower bounds on random `(log n)`-CNFs

This module defines the mathematical objects used throughout the formalization of
arXiv:2507.12124 ("Searching for Falsified Clause in Random `(log n)`-CNFs is Hard for Randomized
Communication"):

## Main definitions

* `KClause`, `KCNF`, `randomCNF`: exact-width `Δ`-clauses over `Fin n`, `m`-clause `Δ`-CNFs
  bridged to `Cslib.Logic.PL.CNF`, and the uniform distribution `𝔉(m, n, Δ)` with repetitions
  (`def:random-formulas`).
* `combineAssignment`, `searchRel`: the Falsified Clause Search Problem `Search_φ` over a variable
  partition `A ⊔ Aᶜ = Fin n`, paired with `Cslib.Communication.Protocol` and
  `Cslib.Communication.PublicCoin`.
* `BipartiteGraph`, `BipartiteGraph.IsExpander`, `BipartiteCNF`: bipartite graphs,
  `(r, Δ, αΔ)`-expanders, and bipartite CNFs (`thm:bipartite-main`).
* `errClauses`, `IsGoodPartition`: `δ`-good variable partitions (`sec:random_from_bipartite`).
* `binEntropyTwo`: base-2 binary entropy `H(p) = p log₂(1/p) + (1 - p) log₂(1/(1 - p))`.
* `coordMarginal`, `IsSpread`, `IsSpreadOn`, `IsStructured`, `fixedCoords`, `IsSubcubeLikeRect`,
  `rectDeficiency`, `ProtocolTree`: min-entropy spread/structured variables, subcube-like
  rectangles and protocols, codimension, entropy deficiency, and protocol-tree shaving
  (`sec:machinery`).
-/

public section

namespace Papers.arxiv_2507_12124

open Cslib Cslib.Logic.PL Cslib.Communication Cslib.Probability

/-! ### Exact-width `Δ`-clauses, `Δ`-CNFs, and the random CNF distribution -/

/-- A `Δ`-clause on `n` Boolean variables: a set of `Δ` distinct variables together with a polarity
for each variable in the set (normalized to `false` off `vars` for canonicality). -/
@[ext]
structure KClause (n Δ : ℕ) where
  /-- The `Δ` distinct variables appearing in the clause. -/
  vars : Finset (Fin n)
  /-- Exact width `Δ`. -/
  card_vars : vars.card = Δ
  /-- Literal polarity (`true` for positive `x_j`, `false` for negated `¬x_j`). -/
  sign : Fin n → Bool
  /-- Normalization outside `vars`. -/
  sign_eq_false : ∀ v ∉ vars, sign v = false
  deriving DecidableEq

/-- An `m`-clause `Δ`-CNF over `n` Boolean variables. -/
abbrev KCNF (m n Δ : ℕ) : Type := Fin m → KClause n Δ

namespace KClause

/-- Canonical equivalence between `KClause n Δ` and pairs of a `Δ`-subset of `Fin n` with signs on
its elements. -/
def equivSigma (n Δ : ℕ) :
    KClause n Δ ≃ (s : { s : Finset (Fin n) // s.card = Δ }) × (s.1 → Bool) where
  toFun c := ⟨⟨c.vars, c.card_vars⟩, fun v ↦ c.sign v.1⟩
  invFun p :=
    { vars := p.1.1
      card_vars := p.1.2
      sign := fun v ↦ if hv : v ∈ p.1.1 then p.2 ⟨v, hv⟩ else false
      sign_eq_false := fun v hv ↦ dite_eq_right_iff.mpr fun h ↦ (hv h).elim }
  left_inv c := by
    ext v
    · rfl
    · by_cases hv : v ∈ c.vars
      · simp [hv]
      · simp [hv, c.sign_eq_false v hv]
  right_inv p := by
    cases p with
    | mk s f =>
      ext
      · rfl
      · simp

instance instFintype (n Δ : ℕ) : Fintype (KClause n Δ) :=
  Fintype.ofEquiv _ (equivSigma n Δ).symm

/-- There are exactly `C(n, Δ) * 2 ^ Δ` distinct `Δ`-clauses on `n` variables. -/
theorem card_eq (n Δ : ℕ) : Fintype.card (KClause n Δ) = n.choose Δ * 2 ^ Δ := by
  rw [Fintype.card_congr (equivSigma n Δ), Fintype.card_sigma]
  have hterm : ∀ s : { s : Finset (Fin n) // s.card = Δ },
      Fintype.card (s.1 → Bool) = 2 ^ Δ := fun s ↦ by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, s.2]
  simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsub : Fintype.card { s : Finset (Fin n) // s.card = Δ } = n.choose Δ := by
    have h1 : Fintype.card { s : Finset (Fin n) // s.card = Δ } =
        (Finset.powersetCard Δ (Finset.univ : Finset (Fin n))).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
          invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hsub]

/-- `KClause n Δ` is nonempty whenever `Δ ≤ n`. -/
theorem nonempty_of_le {n Δ : ℕ} (hΔ : Δ ≤ n) : Nonempty (KClause n Δ) := by
  have hpos : 0 < Fintype.card (KClause n Δ) := by
    rw [card_eq]
    exact Nat.mul_pos (Nat.choose_pos hΔ) (by positivity)
  exact Fintype.card_pos_iff.mp hpos

/-- Convert a `KClause n Δ` into a `Cslib.Logic.PL.Clause (Fin n)`. -/
def toClause {n Δ : ℕ} (c : KClause n Δ) : Clause (Fin n) :=
  (c.vars.sort (· ≤ ·)).map fun v ↦ (v, c.sign v)

/-- Evaluate a `KClause` under a Boolean assignment via `Cslib.Logic.PL.Clause.eval`. -/
def eval {n Δ : ℕ} (c : KClause n Δ) (σ : BitString n) : Bool :=
  c.toClause.eval σ

/-- A `KClause` evaluates to `true` iff at least one of its literals agrees with `σ`. -/
theorem eval_eq_true_iff {n Δ : ℕ} (c : KClause n Δ) (σ : BitString n) :
    c.eval σ = true ↔ ∃ v ∈ c.vars, σ v = c.sign v := by
  rw [eval, Clause.eval_eq_true_iff]
  simp only [toClause, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hσ⟩
    exact ⟨v, hv, hσ⟩
  · rintro ⟨v, hv, hσ⟩
    exact ⟨(v, c.sign v), ⟨v, hv, rfl⟩, hσ⟩

/-- A `KClause` is falsified by `σ` iff every variable in `c.vars` gets the opposite sign. -/
theorem eval_eq_false_iff {n Δ : ℕ} (c : KClause n Δ) (σ : BitString n) :
    c.eval σ = false ↔ ∀ v ∈ c.vars, σ v = !c.sign v := by
  rw [← Bool.not_eq_true, eval_eq_true_iff]
  push Not
  refine forall₂_congr fun v _ ↦ ?_
  cases σ v <;> cases c.sign v <;> simp

/-- Whether a partial assignment on `A` already satisfies clause `c` regardless of variables outside
`A` (written `C_i(x, ·) ≡ 1` in Section 3.1). -/
def satOn {n Δ : ℕ} (c : KClause n Δ) (A : Finset (Fin n)) (x : A → Bool) : Prop :=
  ∃ v : Fin n, ∃ hv : v ∈ A, v ∈ c.vars ∧ x ⟨v, hv⟩ = c.sign v

instance instDecidableSatOn {n Δ : ℕ} (c : KClause n Δ) (A : Finset (Fin n)) (x : A → Bool) :
    Decidable (c.satOn A x) :=
  inferInstanceAs (Decidable (∃ v : Fin n, ∃ hv : v ∈ A, v ∈ c.vars ∧ x ⟨v, hv⟩ = c.sign v))

/-- Characterization of `KClause.satOn`. -/
theorem satOn_iff {n Δ : ℕ} (c : KClause n Δ) (A : Finset (Fin n)) (x : A → Bool) :
    c.satOn A x ↔ ∃ v : Fin n, ∃ hv : v ∈ A, v ∈ c.vars ∧ x ⟨v, hv⟩ = c.sign v :=
  ⟨fun h ↦ h, fun h ↦ h⟩

end KClause

namespace KCNF

/-- Convert a `KCNF m n Δ` into a `Cslib.Logic.PL.CNF (Fin n)`. -/
def toCNF {m n Δ : ℕ} (φ : KCNF m n Δ) : CNF (Fin n) :=
  (List.finRange m).map fun i ↦ (φ i).toClause

/-- Evaluate a `KCNF` under `σ` via `Cslib.Logic.PL.CNF.eval`. -/
def eval {m n Δ : ℕ} (φ : KCNF m n Δ) (σ : BitString n) : Bool :=
  φ.toCNF.eval σ

/-- Satisfiability of a `KCNF` via `Cslib.Logic.PL.CNF.Satisfiable`. -/
def Satisfiable {m n Δ : ℕ} (φ : KCNF m n Δ) : Prop :=
  φ.toCNF.Satisfiable

/-- A `KCNF` evaluates to `true` iff every clause evaluates to `true`. -/
theorem eval_eq_true_iff {m n Δ : ℕ} (φ : KCNF m n Δ) (σ : BitString n) :
    φ.eval σ = true ↔ ∀ i : Fin m, (φ i).eval σ = true := by
  rw [eval, CNF.eval_eq_true_iff]
  simp [toCNF, KClause.eval]

/-- `KCNF.Satisfiable` holds iff some assignment satisfies every clause. -/
theorem satisfiable_iff {m n Δ : ℕ} (φ : KCNF m n Δ) :
    φ.Satisfiable ↔ ∃ σ : BitString n, ∀ i : Fin m, (φ i).eval σ = true := by
  simp only [Satisfiable, CNF.Satisfiable]
  exact exists_congr fun σ ↦ φ.eval_eq_true_iff σ

end KCNF

/-- The random `Δ`-CNF distribution `𝔉(m, n, Δ)` sampling `m` clauses independently and uniformly
with repetitions from all `C(n, Δ) 2 ^ Δ` clauses (`def:random-formulas`). -/
noncomputable def randomCNF (m n Δ : ℕ) (hΔ : Δ ≤ n) : PMF (KCNF m n Δ) :=
  let _ : Nonempty (KClause n Δ) := KClause.nonempty_of_le hΔ
  PMF.uniformOfFintype (KCNF m n Δ)

/-- Real-valued probability of an event under `randomCNF`. -/
theorem toOuterMeasure_randomCNF_toReal {m n Δ : ℕ} (hΔ : Δ ≤ n) (E : Set (KCNF m n Δ))
    [DecidablePred (· ∈ E)] :
    ((randomCNF m n Δ hΔ).toOuterMeasure E).toReal =
      ((Finset.univ.filter fun φ : KCNF m n Δ ↦ φ ∈ E).card : ℝ) /
        (Fintype.card (KCNF m n Δ) : ℝ) := by
  let _ : Nonempty (KClause n Δ) := KClause.nonempty_of_le hΔ
  rw [randomCNF, PMF.toOuterMeasure_uniformOfFintype_toReal]

/-- Reassemble a full assignment on `Fin n` from Alice's assignment on `A` and Bob's assignment on
`Aᶜ`. -/
def combineAssignment {n : ℕ} (A : Finset (Fin n)) (x : A → Bool)
    (y : (Aᶜ : Finset (Fin n)) → Bool) : BitString n :=
  fun j ↦ if h : j ∈ A then x ⟨j, h⟩ else y ⟨j, Finset.mem_compl.mpr h⟩

/-- Value of `combineAssignment` on a coordinate in `A`. -/
@[simp]
theorem combineAssignment_of_mem {n : ℕ} {A : Finset (Fin n)} (x : A → Bool)
    (y : (Aᶜ : Finset (Fin n)) → Bool) {j : Fin n} (hj : j ∈ A) :
    combineAssignment A x y j = x ⟨j, hj⟩ := by
  rw [combineAssignment]
  simp [hj]

/-- Value of `combineAssignment` on a coordinate outside `A`. -/
@[simp]
theorem combineAssignment_of_not_mem {n : ℕ} {A : Finset (Fin n)} (x : A → Bool)
    (y : (Aᶜ : Finset (Fin n)) → Bool) {j : Fin n} (hj : j ∉ A) :
    combineAssignment A x y j = y ⟨j, Finset.mem_compl.mpr hj⟩ := by
  rw [combineAssignment]
  simp [hj]

/-- If `c` is satisfied on `A` by `x`, then `c` evaluates to `true` on `combineAssignment A x y`
for every `y`. -/
theorem KClause.eval_combineAssignment_of_satOn {n Δ : ℕ} {c : KClause n Δ}
    {A : Finset (Fin n)} {x : A → Bool} (h : c.satOn A x) (y : (Aᶜ : Finset (Fin n)) → Bool) :
    c.eval (combineAssignment A x y) = true := by
  obtain ⟨v, hvA, hvc, hx⟩ := h
  rw [KClause.eval_eq_true_iff]
  exact ⟨v, hvc, by simp [combineAssignment, hvA, hx]⟩

/-- If `c` is satisfied on `Aᶜ` by `y`, then `c` evaluates to `true` on `combineAssignment A x y`
for every `x`. -/
theorem KClause.eval_combineAssignment_of_satOn_compl {n Δ : ℕ} {c : KClause n Δ}
    {A : Finset (Fin n)} {y : (Aᶜ : Finset (Fin n)) → Bool} (h : c.satOn Aᶜ y)
    (x : A → Bool) : c.eval (combineAssignment A x y) = true := by
  obtain ⟨v, hvAc, hvc, hy⟩ := h
  rw [KClause.eval_eq_true_iff]
  have hvA : v ∉ A := Finset.mem_compl.mp hvAc
  exact ⟨v, hvc, by simp [combineAssignment, hvA, hy]⟩

/-- The Falsified Clause Search Problem `Search_φ` associated with a CNF formula `φ` and a variable
partition `(A, Aᶜ)` (`intro.tex:6-14`): on input `(x, y) ∈ {0,1}^A × {0,1}^{Aᶜ}`, output a clause
index `i ∈ Fin m` falsified by `(x, y)`. -/
def searchRel {m n Δ : ℕ} (φ : KCNF m n Δ) (A : Finset (Fin n))
    (x : A → Bool) (y : (Aᶜ : Finset (Fin n)) → Bool) (i : Fin m) : Prop :=
  (φ i).eval (combineAssignment A x y) = false

/-- Characterization of `searchRel`. -/
theorem searchRel_iff {m n Δ : ℕ} (φ : KCNF m n Δ) (A : Finset (Fin n))
    (x : A → Bool) (y : (Aᶜ : Finset (Fin n)) → Bool) (i : Fin m) :
    searchRel φ A x y i ↔ (φ i).eval (combineAssignment A x y) = false :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-! ### Bipartite graphs, `(r, Δ, αΔ)`-expanders, and bipartite CNFs -/

/-- A bipartite graph between left vertices `L` and right vertices `R`, given by left neighborhoods.
-/
@[ext]
structure BipartiteGraph (L R : Type*) where
  /-- The right-neighborhood of each left vertex. -/
  neighbors : L → Finset R

namespace BipartiteGraph

variable {L R : Type*}

/-- The neighborhood `N_G(S)` of a set `S` of left vertices. -/
def neighborsSet [DecidableEq R] (G : BipartiteGraph L R) (S : Finset L) : Finset R :=
  S.biUnion G.neighbors

/-- Membership in `G.neighborsSet S`. -/
theorem mem_neighborsSet_iff [DecidableEq R] (G : BipartiteGraph L R) {S : Finset L} {v : R} :
    v ∈ G.neighborsSet S ↔ ∃ u ∈ S, v ∈ G.neighbors u := by
  rw [neighborsSet, Finset.mem_biUnion]

/-- Monotonicity of `neighborsSet`. -/
theorem neighborsSet_mono [DecidableEq R] (G : BipartiteGraph L R) {S T : Finset L}
    (hST : S ⊆ T) : G.neighborsSet S ⊆ G.neighborsSet T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hST

/-- `neighborsSet` of the empty set is empty. -/
@[simp]
theorem neighborsSet_empty [DecidableEq R] (G : BipartiteGraph L R) :
    G.neighborsSet ∅ = ∅ :=
  Finset.biUnion_empty

/-- `neighborsSet` of a singleton is `G.neighbors u`. -/
@[simp]
theorem neighborsSet_singleton [DecidableEq R] (G : BipartiteGraph L R) (u : L) :
    G.neighborsSet {u} = G.neighbors u :=
  Finset.singleton_biUnion

/-- `neighborsSet` distributes over unions. -/
theorem neighborsSet_union [DecidableEq R] [DecidableEq L] (G : BipartiteGraph L R)
    (S T : Finset L) : G.neighborsSet (S ∪ T) = G.neighborsSet S ∪ G.neighborsSet T :=
  Finset.union_biUnion

/-- Cardinality of `neighborsSet S` is at most `Δ * |S|` when left degrees are at most `Δ`. -/
theorem card_neighborsSet_le [DecidableEq R] (G : BipartiteGraph L R) {Δ : ℕ}
    (hdeg : ∀ u, (G.neighbors u).card ≤ Δ) (S : Finset L) :
    (G.neighborsSet S).card ≤ Δ * S.card := by
  calc (G.neighborsSet S).card
      ≤ ∑ u ∈ S, (G.neighbors u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, Δ := Finset.sum_le_sum fun u _ ↦ hdeg u
    _ = S.card * Δ := by simp
    _ = Δ * S.card := Nat.mul_comm _ _

/-- A bipartite graph `G = (L, R, E)` is an `(r, Δ, αΔ)`-expander if every left vertex has degree
at most `Δ` and every `S ⊆ L` with `|S| ≤ r` satisfies `|N_G(S)| ≥ α Δ |S|`
(`random-cnf-cc.tex:41-46`). -/
def IsExpander [DecidableEq R] (G : BipartiteGraph L R) (r Δ : ℕ) (α : ℝ) : Prop :=
  (∀ u, (G.neighbors u).card ≤ Δ) ∧
    ∀ S : Finset L, S.card ≤ r → α * Δ * S.card ≤ (G.neighborsSet S).card

/-- Characterization of `BipartiteGraph.IsExpander`. -/
theorem isExpander_iff [DecidableEq R] {G : BipartiteGraph L R} {r Δ : ℕ} {α : ℝ} :
    G.IsExpander r Δ α ↔
      (∀ u, (G.neighbors u).card ≤ Δ) ∧
        ∀ S : Finset L, S.card ≤ r → α * Δ * S.card ≤ (G.neighborsSet S).card :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Degree bound for an expander. -/
theorem IsExpander.card_neighbors_le [DecidableEq R] {G : BipartiteGraph L R} {r Δ : ℕ} {α : ℝ}
    (hG : G.IsExpander r Δ α) (u : L) : (G.neighbors u).card ≤ Δ :=
  hG.1 u

/-- Expansion bound for any subset `S` of size at most `r`. -/
theorem IsExpander.card_neighborsSet_ge [DecidableEq R] {G : BipartiteGraph L R} {r Δ : ℕ} {α : ℝ}
    (hG : G.IsExpander r Δ α) {S : Finset L} (hS : S.card ≤ r) :
    α * Δ * S.card ≤ (G.neighborsSet S).card :=
  hG.2 S hS

/-- Decreasing the expansion parameter `α` preserves expansion. -/
theorem IsExpander.mono_alpha [DecidableEq R] {G : BipartiteGraph L R} {r Δ : ℕ} {α α' : ℝ}
    (hG : G.IsExpander r Δ α) (hα : α' ≤ α) : G.IsExpander r Δ α' :=
  ⟨hG.1, fun S hS ↦ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg Δ)) (Nat.cast_nonneg _)).trans (hG.2 S hS)⟩

/-- Decreasing the size threshold `r` preserves expansion. -/
theorem IsExpander.mono_r [DecidableEq R] {G : BipartiteGraph L R} {r r' Δ : ℕ} {α : ℝ}
    (hG : G.IsExpander r Δ α) (hr : r' ≤ r) : G.IsExpander r' Δ α :=
  ⟨hG.1, fun S hS ↦ hG.2 S (hS.trans hr)⟩

/-- Restrict right endpoints of edges to a subset `A ⊆ R`. -/
def restrictRight [DecidableEq R] (G : BipartiteGraph L R) (A : Finset R) : BipartiteGraph L R :=
  ⟨fun u ↦ G.neighbors u ∩ A⟩

/-- Neighborhoods in `G.restrictRight A`. -/
@[simp]
theorem restrictRight_neighbors [DecidableEq R] (G : BipartiteGraph L R) (A : Finset R) (u : L) :
    (G.restrictRight A).neighbors u = G.neighbors u ∩ A := by
  rw [restrictRight]

/-- Delete a set `D ⊆ R` of right vertices from `G`. -/
def deleteRight [DecidableEq R] (G : BipartiteGraph L R) (D : Finset R) : BipartiteGraph L R :=
  ⟨fun u ↦ G.neighbors u \ D⟩

/-- Neighborhoods in `G.deleteRight D`. -/
@[simp]
theorem deleteRight_neighbors [DecidableEq R] (G : BipartiteGraph L R) (D : Finset R) (u : L) :
    (G.deleteRight D).neighbors u = G.neighbors u \ D := by
  rw [deleteRight]

/-- Delete a set `T ⊆ L` of left vertices from `G`. -/
def deleteLeft (G : BipartiteGraph L R) (T : Finset L) :
    BipartiteGraph { u : L // u ∉ T } R :=
  ⟨fun u ↦ G.neighbors u.1⟩

/-- Neighborhoods in `G.deleteLeft T`. -/
@[simp]
theorem deleteLeft_neighbors (G : BipartiteGraph L R) (T : Finset L) (u : { u : L // u ∉ T }) :
    (G.deleteLeft T).neighbors u = G.neighbors u.1 := by
  rw [deleteLeft]

/-- The induced subgraph `G - T - N_G(T) - S` obtained by removing left vertices `T` together with
their neighbors `N_G(T)` and right vertices `S`. -/
def deleteClosure [DecidableEq R] (G : BipartiteGraph L R) (T : Finset L) (S : Finset R) :
    BipartiteGraph { u : L // u ∉ T } R :=
  ⟨fun u ↦ G.neighbors u.1 \ (G.neighborsSet T ∪ S)⟩

/-- Neighborhoods in `G.deleteClosure T S`. -/
@[simp]
theorem deleteClosure_neighbors [DecidableEq R] (G : BipartiteGraph L R) (T : Finset L)
    (S : Finset R) (u : { u : L // u ∉ T }) :
    (G.deleteClosure T S).neighbors u = G.neighbors u.1 \ (G.neighborsSet T ∪ S) := by
  rw [deleteClosure]

/-- Neighborhood of a subset in `G.deleteClosure T S` equals `N_G(U) \ (N_G(T) ∪ S)`. -/
theorem neighborsSet_deleteClosure [DecidableEq R] (G : BipartiteGraph L R)
    (T : Finset L) (S : Finset R) (U : Finset { u : L // u ∉ T }) :
    (G.deleteClosure T S).neighborsSet U =
      G.neighborsSet (U.map ⟨Subtype.val, Subtype.val_injective⟩) \ (G.neighborsSet T ∪ S) := by
  ext v
  simp only [neighborsSet, deleteClosure, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨u, hu, hv, hnot⟩
    exact ⟨⟨u.1, ⟨u, hu, rfl⟩, hv⟩, hnot⟩
  · rintro ⟨⟨w, ⟨u, hu, rfl⟩, hv⟩, hnot⟩
    exact ⟨u, hu, hv, hnot⟩

end BipartiteGraph

/-- The clause-variable incidence graph `G_φ = ([m], [n], E)` of a `Δ`-CNF `φ`. -/
def KCNF.graph {m n Δ : ℕ} (φ : KCNF m n Δ) : BipartiteGraph (Fin m) (Fin n) :=
  ⟨fun i ↦ (φ i).vars⟩

/-- Neighborhoods of `φ.graph` are the clause variable sets. -/
@[simp]
theorem KCNF.graph_neighbors {m n Δ : ℕ} (φ : KCNF m n Δ) (i : Fin m) :
    φ.graph.neighbors i = (φ i).vars := by
  rw [KCNF.graph]

/-- Error clauses `Err_A = { i ∈ [m] | |N_{G_A}(i)| > (1 - δ) Δ }` for a variable subset `A`. -/
noncomputable def errClauses {m n Δ : ℕ} (φ : KCNF m n Δ) (A : Finset (Fin n)) (δ : ℝ) :
    Finset (Fin m) :=
  let _ := Classical.decPred fun i : Fin m ↦ (1 - δ) * Δ < ((φ i).vars ∩ A).card
  Finset.univ.filter fun i ↦ (1 - δ) * Δ < ((φ i).vars ∩ A).card

/-- Membership in `errClauses φ A δ`. -/
theorem mem_errClauses_iff {m n Δ : ℕ} (φ : KCNF m n Δ) (A : Finset (Fin n)) (δ : ℝ)
    (i : Fin m) : i ∈ errClauses φ A δ ↔ (1 - δ) * Δ < ((φ i).vars ∩ A).card := by
  rw [errClauses]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A variable partition `(A, Aᶜ)` is `(δ, c_sat, r)`-good for `φ` (`random-cnf-cc.tex:110-118`)
when:
1. With probability at least `1 - 2 ^ (-c_sat * Δ)` over uniform `x ∈ {0,1}^A`, every clause in
   `Err_A` is already satisfied by `x`.
2. With probability at least `1 - 2 ^ (-c_sat * Δ)` over uniform `y ∈ {0,1}^{Aᶜ}`, every clause in
   `Err_{Aᶜ}` is already satisfied by `y`.
3. Deleting `Err_A ∪ Err_{Aᶜ}` from the left side of `G_A` and `G_{Aᶜ}` yields
   `(r, Δ, (δ / 2) Δ)`-expanders. -/
structure IsGoodPartition {m n Δ : ℕ} (φ : KCNF m n Δ) (A : Finset (Fin n))
    (δ c_sat : ℝ) (r : ℕ) : Prop where
  /-- Condition (1): `Err_A` is satisfied by a uniform assignment to `A` w.h.p. -/
  whp_satA :
    1 - (2 : ℝ) ^ (-c_sat * Δ) ≤
      ((PMF.uniformOfFintype (A → Bool)).toOuterMeasure
        { x | ∀ i ∈ errClauses φ A δ, (φ i).satOn A x }).toReal
  /-- Condition (2): `Err_{Aᶜ}` is satisfied by a uniform assignment to `Aᶜ` w.h.p. -/
  whp_satB :
    1 - (2 : ℝ) ^ (-c_sat * Δ) ≤
      ((PMF.uniformOfFintype ((Aᶜ : Finset (Fin n)) → Bool)).toOuterMeasure
        { y | ∀ i ∈ errClauses φ Aᶜ δ, (φ i).satOn Aᶜ y }).toReal
  /-- Condition (3a): `G_A - Err_A - Err_{Aᶜ}` is an `(r, Δ, (δ / 2) Δ)`-expander. -/
  expA :
    ((φ.graph.restrictRight A).deleteLeft (errClauses φ A δ ∪ errClauses φ Aᶜ δ)).IsExpander
      r Δ (δ / 2)
  /-- Condition (3b): `G_{Aᶜ} - Err_A - Err_{Aᶜ}` is an `(r, Δ, (δ / 2) Δ)`-expander. -/
  expB :
    ((φ.graph.restrictRight Aᶜ).deleteLeft (errClauses φ A δ ∪ errClauses φ Aᶜ δ)).IsExpander
      r Δ (δ / 2)

/-- A bipartite CNF formula over Alice's variables `x : BitString n` and Bob's variables
`y : BitString n` (`thm:bipartite-main`): clause `i` is a disjunction of literals over
`N_{G₁}(i)` in `x` and `N_{G₂}(i)` in `y` with arbitrary signs. -/
@[ext]
structure BipartiteCNF (m n : ℕ) where
  /-- Left incidence graph (clauses to Alice's variables). -/
  G₁ : BipartiteGraph (Fin m) (Fin n)
  /-- Right incidence graph (clauses to Bob's variables). -/
  G₂ : BipartiteGraph (Fin m) (Fin n)
  /-- Signs of Alice's literals in each clause. -/
  sign₁ : Fin m → Fin n → Bool
  /-- Signs of Bob's literals in each clause. -/
  sign₂ : Fin m → Fin n → Bool

namespace BipartiteCNF

/-- Convert the `i`-th bipartite clause to a `Cslib.Logic.PL.Clause (Fin n ⊕ Fin n)`. -/
def toClause {m n : ℕ} (φ : BipartiteCNF m n) (i : Fin m) : Clause (Fin n ⊕ Fin n) :=
  ((φ.G₁.neighbors i).sort (· ≤ ·)).map (fun j ↦ (Sum.inl j, φ.sign₁ i j)) ++
    ((φ.G₂.neighbors i).sort (· ≤ ·)).map (fun j ↦ (Sum.inr j, φ.sign₂ i j))

/-- Evaluate the `i`-th clause on `(x, y)` via `Cslib.Logic.PL.Clause.eval`. -/
def clauseEval {m n : ℕ} (φ : BipartiteCNF m n) (i : Fin m) (x y : BitString n) : Bool :=
  (φ.toClause i).eval (Sum.elim x y)

/-- Clause `i` evaluates to `true` iff some literal in `G₁` or `G₂` is satisfied. -/
theorem clauseEval_eq_true_iff {m n : ℕ} (φ : BipartiteCNF m n) (i : Fin m)
    (x y : BitString n) :
    φ.clauseEval i x y = true ↔
      (∃ j ∈ φ.G₁.neighbors i, x j = φ.sign₁ i j) ∨
        (∃ j ∈ φ.G₂.neighbors i, y j = φ.sign₂ i j) := by
  rw [clauseEval, Clause.eval_eq_true_iff]
  simp only [toClause, List.mem_append, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨l, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, hl⟩
    · exact Or.inl ⟨j, hj, hl⟩
    · exact Or.inr ⟨j, hj, hl⟩
  · rintro (⟨j, hj, hx⟩ | ⟨j, hj, hy⟩)
    · exact ⟨(Sum.inl j, φ.sign₁ i j), Or.inl ⟨j, hj, rfl⟩, hx⟩
    · exact ⟨(Sum.inr j, φ.sign₂ i j), Or.inr ⟨j, hj, rfl⟩, hy⟩

/-- Clause `i` is falsified by `(x, y)` iff all its Alice literals and all its Bob literals are
falsified. -/
theorem clauseEval_eq_false_iff {m n : ℕ} (φ : BipartiteCNF m n) (i : Fin m)
    (x y : BitString n) :
    φ.clauseEval i x y = false ↔
      (∀ j ∈ φ.G₁.neighbors i, x j = !φ.sign₁ i j) ∧
        (∀ j ∈ φ.G₂.neighbors i, y j = !φ.sign₂ i j) := by
  rw [← Bool.not_eq_true, clauseEval_eq_true_iff]
  push Not
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hne := h1 j hj; cases hx : x j <;> cases hs : φ.sign₁ i j <;> simp_all
    · have hne := h2 j hj; cases hy : y j <;> cases hs : φ.sign₂ i j <;> simp_all
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have heq := h1 j hj; cases hx : x j <;> cases hs : φ.sign₁ i j <;> simp_all
    · have heq := h2 j hj; cases hy : y j <;> cases hs : φ.sign₂ i j <;> simp_all

end BipartiteCNF

/-! ### Base-2 binary entropy -/

/-- The base-2 binary entropy function `H(p) = p log₂(1/p) + (1 - p) log₂(1/(1 - p))`, defined via
Mathlib's natural-log `Real.binEntropy` divided by `Real.log 2` (`random-cnf-cc.tex:38`). -/
noncomputable def binEntropyTwo (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- For `p ∈ (0, 1)`, `binEntropyTwo p` equals `p log₂(1/p) + (1 - p) log₂(1/(1 - p))`. -/
theorem binEntropyTwo_eq {p : ℝ} :
    binEntropyTwo p = p * Real.logb 2 (1 / p) + (1 - p) * Real.logb 2 (1 / (1 - p)) := by
  rw [binEntropyTwo, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog, Real.logb, one_div, Real.log_inv]
  ring

/-- `binEntropyTwo` is strictly increasing on `[0, 1/2]`. -/
theorem binEntropyTwo_strictMonoOn : StrictMonoOn binEntropyTwo (Set.Icc 0 (2⁻¹ : ℝ)) := by
  intro a ha b hb hab
  unfold binEntropyTwo
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn ha hb hab) (Real.log_pos one_lt_two)

/-- `binEntropyTwo` is nonnegative on `[0, 1]`. -/
theorem binEntropyTwo_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyTwo p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos one_lt_two).le

/-- Exponential identity `p ^ p * (1 - p) ^ (1 - p) = 2 ^ (-binEntropyTwo p)` for `0 < p < 1`. -/
theorem rpow_neg_binEntropyTwo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 : ℝ) ^ (-binEntropyTwo p) = p ^ p * (1 - p) ^ (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos h1p, ← Real.exp_add]
  congr 1
  rw [binEntropyTwo, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]
  ring

/-! ### Min-entropy, spread & structured variables, subcube-like rectangles, and protocol trees -/

/-- Marginal distribution of a random Boolean vector `μ` on a coordinate subset `I ⊆ Fin n`. -/
noncomputable def coordMarginal {n : ℕ} (μ : PMF (BitString n)) (I : Finset (Fin n)) :
    PMF (I → Bool) :=
  μ.map I.restrict

/-- `coordMarginal` evaluated at `a` equals the cylinder probability `{ x | I.restrict x = a }`. -/
theorem coordMarginal_apply_toReal {n : ℕ} (ν : PMF (BitString n)) (I : Finset (Fin n))
    (a : I → Bool) :
    (coordMarginal ν I a).toReal =
      (ν.toOuterMeasure { x : BitString n | I.restrict x = a }).toReal := by
  classical
  rw [coordMarginal, PMF.map_apply_toReal, PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : I.restrict x = a <;> simp [h, eq_comm]

/-- `coordMarginal` of a uniform distribution on `X` equals the fiber density in `X`. -/
theorem coordMarginal_uniformOfFinset_apply_toReal {n : ℕ} {X : Finset (BitString n)}
    (hX : X.Nonempty) (I : Finset (Fin n)) (a : I → Bool) :
    (coordMarginal (PMF.uniformOfFinset X hX) I a).toReal =
      ((X.filter fun x ↦ I.restrict x = a).card : ℝ) / X.card := by
  rw [coordMarginal_apply_toReal, PMF.toOuterMeasure_uniformOfFinset_toReal]
  rfl

/-- `μ` is `γ`-spread on a coordinate subset `F ⊆ Fin n` if `H_∞(x_I) ≥ γ |I|` for all `I ⊆ F`. -/
def IsSpreadOn {n : ℕ} (μ : PMF (BitString n)) (F : Finset (Fin n)) (γ : ℝ) : Prop :=
  ∀ I ⊆ F, γ * I.card ≤ PMF.minEntropy (coordMarginal μ I)

/-- Characterization of `IsSpreadOn`. -/
theorem isSpreadOn_iff {n : ℕ} {μ : PMF (BitString n)} {F : Finset (Fin n)} {γ : ℝ} :
    IsSpreadOn μ F γ ↔ ∀ I ⊆ F, γ * I.card ≤ PMF.minEntropy (coordMarginal μ I) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- `μ` is `γ`-spread if `H_∞(x_I) ≥ γ |I|` for all `I ⊆ Fin n` (`random-cnf-cc.tex:165-168`). -/
def IsSpread {n : ℕ} (μ : PMF (BitString n)) (γ : ℝ) : Prop :=
  IsSpreadOn μ Finset.univ γ

/-- Characterization of `IsSpread`. -/
theorem isSpread_iff {n : ℕ} {μ : PMF (BitString n)} {γ : ℝ} :
    IsSpread μ γ ↔ IsSpreadOn μ Finset.univ γ :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- `μ` is `(I, γ)`-structured (`random-cnf-cc.tex:170-177`): there exists `a_I : I → Bool` with
`Pr[x_I = a_I] = 1` and `x_{[n] \ I}` is `γ`-spread. -/
def IsStructured {n : ℕ} (μ : PMF (BitString n)) (I : Finset (Fin n)) (γ : ℝ) : Prop :=
  (∃ a : I → Bool, (coordMarginal μ I a).toReal = 1) ∧ IsSpreadOn μ Iᶜ γ

/-- Characterization of `IsStructured`. -/
theorem isStructured_iff {n : ℕ} {μ : PMF (BitString n)} {I : Finset (Fin n)} {γ : ℝ} :
    IsStructured μ I γ ↔ (∃ a : I → Bool, (coordMarginal μ I a).toReal = 1) ∧ IsSpreadOn μ Iᶜ γ :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- An `(I, γ)`-structured distribution is `γ`-spread on `Iᶜ`. -/
theorem IsStructured.isSpreadOn {n : ℕ} {μ : PMF (BitString n)} {I : Finset (Fin n)} {γ : ℝ}
    (h : IsStructured μ I γ) : IsSpreadOn μ Iᶜ γ :=
  h.2

/-- An `(I, γ)`-structured distribution is constant on `I`. -/
theorem IsStructured.exists_fixed {n : ℕ} {μ : PMF (BitString n)} {I : Finset (Fin n)} {γ : ℝ}
    (h : IsStructured μ I γ) : ∃ a : I → Bool, (coordMarginal μ I a).toReal = 1 :=
  h.1

/-- The coordinates on which a set `X ⊆ BitString n` is constant. -/
def fixedCoords {n : ℕ} (X : Finset (BitString n)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∀ x ∈ X, ∀ x' ∈ X, x j = x' j

/-- Monotonicity of `fixedCoords`: passing to a subset can only fix more coordinates. -/
theorem fixedCoords_anti {n : ℕ} {X Y : Finset (BitString n)} (hXY : X ⊆ Y) :
    fixedCoords Y ⊆ fixedCoords X := by
  intro j hj
  simp only [fixedCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact fun x hx x' hx' ↦ hj x (hXY hx) x' (hXY hx')

/-- No coordinates are fixed on the full hypercube `Finset.univ : Finset (BitString n)`. -/
@[simp]
theorem fixedCoords_univ (n : ℕ) : fixedCoords (Finset.univ : Finset (BitString n)) = ∅ := by
  ext j
  simp only [fixedCoords, Finset.mem_filter, Finset.mem_univ, true_and, true_imp_iff,
    Finset.notMem_empty, iff_false, not_forall]
  exact ⟨fun _ ↦ false, fun _ ↦ true, by simp⟩

/-- Every `j ∈ fixedCoords X` takes a constant value on `X`. -/
theorem eq_of_mem_fixedCoords {n : ℕ} {X : Finset (BitString n)} {j : Fin n}
    (hj : j ∈ fixedCoords X) {x x' : BitString n} (hx : x ∈ X) (hx' : x' ∈ X) :
    x j = x' j :=
  (Finset.mem_filter.mp hj).2 x hx x' hx'

/-- Characterization of `IsSpreadOn` for the uniform distribution on a nonempty `Finset`:
for every `I ⊆ F` and `a : I → Bool`, the fiber agreeing with `a` on `I` has size at most
`2 ^ (-γ |I|) * |X|`. -/
theorem isSpreadOn_uniformOfFinset_iff {n : ℕ} {X : Finset (BitString n)} (hX : X.Nonempty)
    {F : Finset (Fin n)} {γ : ℝ} :
    IsSpreadOn (PMF.uniformOfFinset X hX) F γ ↔
      ∀ I ⊆ F, ∀ a : I → Bool,
        ((X.filter fun x ↦ I.restrict x = a).card : ℝ) ≤ (2 : ℝ) ^ (-(γ * I.card)) * X.card := by
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  constructor
  · intro h I hIF a
    have hmin := (PMF.le_minEntropy_iff _).mp (h I hIF) a
    rw [coordMarginal_uniformOfFinset_apply_toReal hX I a, div_le_iff₀ hXpos] at hmin
    exact hmin
  · intro h I hIF
    rw [PMF.le_minEntropy_iff]
    intro a
    rw [coordMarginal_uniformOfFinset_apply_toReal hX I a, div_le_iff₀ hXpos]
    exact h I hIF a

/-- When `γ > 0`, the fixed set `I` of an `(I, γ)`-structured uniform distribution on `X` is
uniquely determined and equals `fixedCoords X`. -/
theorem eq_fixedCoords_of_isStructured {n : ℕ} {X : Finset (BitString n)} (hX : X.Nonempty)
    {I : Finset (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hS : IsStructured (PMF.uniformOfFinset X hX) I γ) : I = fixedCoords X := by
  obtain ⟨⟨a, ha⟩, hspread⟩ := hS
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hfix : ∀ x ∈ X, I.restrict x = a := by
    rw [coordMarginal_uniformOfFinset_apply_toReal hX I a, div_eq_one_iff_eq hXpos.ne'] at ha
    have hcardN : (X.filter fun x ↦ I.restrict x = a).card = X.card := Nat.cast_injective ha
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ X) hcardN.ge
    intro x hx
    rw [← heq] at hx
    exact (Finset.mem_filter.mp hx).2
  ext j
  constructor
  · intro hj
    simp only [fixedCoords, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx x' hx'
    have h1 := congrFun (hfix x hx) ⟨j, hj⟩
    have h2 := congrFun (hfix x' hx') ⟨j, hj⟩
    exact h1.trans h2.symm
  · intro hj
    by_contra hjI
    have hsub : ({j} : Finset (Fin n)) ⊆ Iᶜ :=
      Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hjI)
    have ⟨x₀, hx₀⟩ := hX
    have hbd :=
      (isSpreadOn_uniformOfFinset_iff hX).mp hspread {j} hsub (({j} : Finset _).restrict x₀)
    have hall :
        X.filter (fun x ↦ ({j} : Finset _).restrict x = ({j} : Finset _).restrict x₀) = X := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      funext ⟨k, hk⟩
      have hkj : k = j := Finset.mem_singleton.mp hk
      subst hkj
      exact eq_of_mem_fixedCoords hj hx hx₀
    rw [hall, Finset.card_singleton, Nat.cast_one, mul_one] at hbd
    have hlt : (2 : ℝ) ^ (-γ) < 1 := by
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hγ)
    nlinarith

/-- The uniform distribution on `Finset.univ : Finset (BitString n)` is `(∅, γ)`-structured for
every `γ ≤ 1`. -/
theorem isStructured_univ {n : ℕ} {γ : ℝ} (hγ : γ ≤ 1) :
    IsStructured (PMF.uniformOfFinset (Finset.univ : Finset (BitString n)) Finset.univ_nonempty)
      ∅ γ := by
  let emptyAssign : (∅ : Finset (Fin n)) → Bool := fun i ↦ (Finset.notMem_empty i.1 i.2).elim
  refine ⟨⟨emptyAssign, ?_⟩, ?_⟩
  · rw [coordMarginal, PMF.map_apply_toReal]
    have hsub : ∀ x : BitString n, (∅ : Finset (Fin n)).restrict x = emptyAssign := by
      intro x; funext ⟨i, h⟩; exact (Finset.notMem_empty i h).elim
    simp only [hsub, ↓reduceIte, PMF.uniformOfFinset_apply, Finset.mem_univ,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp [hpos.ne']
  · rw [isSpreadOn_uniformOfFinset_iff Finset.univ_nonempty]
    intro I _ a
    have hcard : ((Finset.univ.filter fun x : BitString n ↦ I.restrict x = a).card : ℝ) =
        (2 : ℝ) ^ (n - I.card) := by
      have heq : (Finset.univ.filter fun x : BitString n ↦ I.restrict x = a).card =
          Fintype.card ((Iᶜ : Finset (Fin n)) → Bool) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x j ↦ x.1 j.1
            invFun := fun y ↦
              ⟨fun j ↦ if h : j ∈ I then a ⟨j, h⟩ else y ⟨j, Finset.mem_compl.mpr h⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by funext ⟨j, hj⟩; simp [hj]⟩⟩
            left_inv := fun ⟨x, hx⟩ ↦ by
              ext j
              by_cases hj : j ∈ I
              · simp [hj, ← congrFun (Finset.mem_filter.mp hx).2 ⟨j, hj⟩]
              · simp [hj]
            right_inv := fun y ↦ by
              funext ⟨j, hj⟩
              simp [Finset.mem_compl.mp hj] }
      rw [heq, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl,
        Fintype.card_fin]
      push_cast
      rfl
    rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hI : I.card ≤ n := by simpa using Finset.card_le_univ I
    have hpow : (2 : ℝ) ^ (n - I.card : ℕ) = (2 : ℝ) ^ (-(I.card : ℝ)) * (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast (2 : ℝ) (n - I.card),
        ← Real.rpow_add two_pos, Nat.cast_sub hI]
      ring_nf
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
    gcongr
    · norm_num
    · nlinarith [Nat.cast_nonneg (α := ℝ) I.card]

/-- A rectangle `X × Y ⊆ BitString n × BitString n` is `γ`-subcube-like with respect to `(I, J)`
(`random-cnf-cc.tex:179-184`). -/
def IsSubcubeLikeRect {n : ℕ} (X Y : Finset (BitString n)) (I J : Finset (Fin n)) (γ : ℝ) : Prop :=
  ∃ (hX : X.Nonempty) (hY : Y.Nonempty),
    IsStructured (PMF.uniformOfFinset X hX) I γ ∧
      IsStructured (PMF.uniformOfFinset Y hY) J γ

/-- Characterization of `IsSubcubeLikeRect`. -/
theorem isSubcubeLikeRect_iff {n : ℕ} {X Y : Finset (BitString n)} {I J : Finset (Fin n)} {γ : ℝ} :
    IsSubcubeLikeRect X Y I J γ ↔
      ∃ (hX : X.Nonempty) (hY : Y.Nonempty),
        IsStructured (PMF.uniformOfFinset X hX) I γ ∧
          IsStructured (PMF.uniformOfFinset Y hY) J γ :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Left side of a subcube-like rectangle is nonempty. -/
theorem IsSubcubeLikeRect.nonempty_left {n : ℕ} {X Y : Finset (BitString n)} {I J : Finset (Fin n)}
    {γ : ℝ} (h : IsSubcubeLikeRect X Y I J γ) : X.Nonempty :=
  h.1

/-- Right side of a subcube-like rectangle is nonempty. -/
theorem IsSubcubeLikeRect.nonempty_right {n : ℕ} {X Y : Finset (BitString n)}
    {I J : Finset (Fin n)} {γ : ℝ} (h : IsSubcubeLikeRect X Y I J γ) : Y.Nonempty :=
  h.2.1

/-- Left side of a subcube-like rectangle is `(I, γ)`-structured. -/
theorem IsSubcubeLikeRect.isStructured_left {n : ℕ} {X Y : Finset (BitString n)}
    {I J : Finset (Fin n)} {γ : ℝ} (h : IsSubcubeLikeRect X Y I J γ) :
    IsStructured (PMF.uniformOfFinset X h.nonempty_left) I γ :=
  h.2.2.1

/-- Right side of a subcube-like rectangle is `(J, γ)`-structured. -/
theorem IsSubcubeLikeRect.isStructured_right {n : ℕ} {X Y : Finset (BitString n)}
    {I J : Finset (Fin n)} {γ : ℝ} (h : IsSubcubeLikeRect X Y I J γ) :
    IsStructured (PMF.uniformOfFinset Y h.nonempty_right) J γ :=
  h.2.2.2

/-- Entropy deficiency of a nonempty subset `X ⊆ BitString n` with fixed coordinates `I`
(`random-cnf-cc.tex:286-288`): `D_∞(X) = n - |I| - log₂ |X|`. -/
noncomputable def rectDeficiency {n : ℕ} (X : Finset (BitString n)) (I : Finset (Fin n)) : ℝ :=
  (n : ℝ) - I.card - Real.logb 2 X.card

/-- Change in entropy deficiency between `(X, I)` and `(X', I')`. -/
theorem rectDeficiency_sub_eq {n : ℕ} (X X' : Finset (BitString n)) (I I' : Finset (Fin n)) :
    rectDeficiency X' I' - rectDeficiency X I =
      -((I'.card : ℝ) - I.card) + (Real.logb 2 X.card - Real.logb 2 X'.card) := by
  unfold rectDeficiency
  ring

/-- When `X` is fixed on `I`, its min-entropy on `[n] \ I` equals `log₂ |X|`, so `rectDeficiency`
matches `n - |I| - H_∞(x_{[n] \ I})`. -/
theorem minEntropy_coordMarginal_compl_eq {n : ℕ} {X : Finset (BitString n)} (hX : X.Nonempty)
    {I : Finset (Fin n)} (hfix : ∃ a : I → Bool, ∀ x ∈ X, I.restrict x = a) :
    PMF.minEntropy (coordMarginal (PMF.uniformOfFinset X hX) Iᶜ) = Real.logb 2 X.card := by
  obtain ⟨a, ha⟩ := hfix
  have hinj : Set.InjOn Iᶜ.restrict (X : Set (BitString n)) := by
    intro x hx x' hx' h
    funext j
    by_cases hj : j ∈ I
    · exact (congrFun (ha x hx) ⟨j, hj⟩).trans (congrFun (ha x' hx') ⟨j, hj⟩).symm
    · exact congrFun h ⟨j, Finset.mem_compl.mpr hj⟩
  have heq : coordMarginal (PMF.uniformOfFinset X hX) Iᶜ =
      PMF.uniformOfFinset (X.image Iᶜ.restrict) (hX.image _) := by
    ext y
    rw [coordMarginal, _root_.PMF.map_apply, PMF.uniformOfFinset_apply]
    by_cases hy : y ∈ X.image Iᶜ.restrict
    · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hy
      rw [tsum_eq_single x₀]
      · simp [PMF.uniformOfFinset_apply, hx₀, hy, Finset.card_image_of_injOn hinj]
      · intro x hxne
        by_cases hx : x ∈ X
        · have : Iᶜ.restrict x₀ ≠ Iᶜ.restrict x := fun h ↦ hxne (hinj hx₀ hx h).symm
          simp [this]
        · simp [PMF.uniformOfFinset_apply, hx]
    · simp only [hy, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      by_cases hx : x ∈ X
      · have : y ≠ Iᶜ.restrict x := fun h ↦ hy (Finset.mem_image.mpr ⟨x, hx, h.symm⟩)
        simp [this]
      · simp [PMF.uniformOfFinset_apply, hx]
  rw [heq, PMF.minEntropy_uniformOfFinset, Finset.card_image_of_injOn hinj]

/-- Entropy deficiency is nonnegative whenever `X` is nonempty and constant on `I`. -/
theorem rectDeficiency_nonneg {n : ℕ} {X : Finset (BitString n)} (hX : X.Nonempty)
    {I : Finset (Fin n)} (hfix : ∃ a : I → Bool, ∀ x ∈ X, I.restrict x = a) :
    0 ≤ rectDeficiency X I := by
  have hmin := minEntropy_coordMarginal_compl_eq hX hfix
  have hle := PMF.minEntropy_le_logb_card (coordMarginal (PMF.uniformOfFinset X hX) Iᶜ)
  rw [hmin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin] at hle
  have hI : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hlog : Real.logb 2 ((2 ^ (n - I.card) : ℕ) : ℝ) = (n : ℝ) - I.card := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_sub hI]
  rw [hlog] at hle
  unfold rectDeficiency
  linarith

/-- Entropy deficiency of the root `{0,1}^n` with `I = ∅` is `0`. -/
@[simp]
theorem rectDeficiency_univ (n : ℕ) :
    rectDeficiency (Finset.univ : Finset (BitString n)) ∅ = 0 := by
  unfold rectDeficiency
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one, sub_self]

/-- A multi-way (possibly partial/shaved) communication protocol tree on `BitString n × BitString n`
with outputs in `S`, where every node carries its combinatorial rectangle `(X, Y)`
(`random-cnf-cc.tex:155-201`). -/
inductive ProtocolTree (n : ℕ) (S : Type*) where
  /-- A leaf outputting `out : S` on rectangle `X × Y`. -/
  | leaf (X Y : Finset (BitString n)) (out : S)
  /-- An internal node where Alice partitions (a subset of) `X` among `children`. -/
  | alice (X Y : Finset (BitString n)) (children : List (ProtocolTree n S))
  /-- An internal node where Bob partitions (a subset of) `Y` among `children`. -/
  | bob (X Y : Finset (BitString n)) (children : List (ProtocolTree n S))

namespace ProtocolTree

variable {n : ℕ} {S : Type*}

/-- Alice's side of the root rectangle of `t`. -/
def rectX : ProtocolTree n S → Finset (BitString n)
  | leaf X _ _ => X
  | alice X _ _ => X
  | bob X _ _ => X

/-- `rectX` of a leaf node. -/
@[simp] theorem rectX_leaf (X Y : Finset (BitString n)) (out : S) :
    (leaf X Y out).rectX = X := by rw [rectX]

/-- `rectX` of an Alice node. -/
@[simp] theorem rectX_alice (X Y : Finset (BitString n)) (cs : List (ProtocolTree n S)) :
    (alice X Y cs).rectX = X := by rw [rectX]

/-- `rectX` of a Bob node. -/
@[simp] theorem rectX_bob (X Y : Finset (BitString n)) (cs : List (ProtocolTree n S)) :
    (bob X Y cs).rectX = X := by rw [rectX]

/-- Bob's side of the root rectangle of `t`. -/
def rectY : ProtocolTree n S → Finset (BitString n)
  | leaf _ Y _ => Y
  | alice _ Y _ => Y
  | bob _ Y _ => Y

/-- `rectY` of a leaf node. -/
@[simp] theorem rectY_leaf (X Y : Finset (BitString n)) (out : S) :
    (leaf X Y out).rectY = Y := by rw [rectY]

/-- `rectY` of an Alice node. -/
@[simp] theorem rectY_alice (X Y : Finset (BitString n)) (cs : List (ProtocolTree n S)) :
    (alice X Y cs).rectY = Y := by rw [rectY]

/-- `rectY` of a Bob node. -/
@[simp] theorem rectY_bob (X Y : Finset (BitString n)) (cs : List (ProtocolTree n S)) :
    (bob X Y cs).rectY = Y := by rw [rectY]

/-- Codimension of the root rectangle of `t`: `|fix(X)| + |fix(Y)|`. -/
def nodeCodim (t : ProtocolTree n S) : ℕ :=
  (fixedCoords t.rectX).card + (fixedCoords t.rectY).card

/-- Expansion of `nodeCodim` as the sum of Alice and Bob fixed-coordinate counts. -/
theorem nodeCodim_eq_add (t : ProtocolTree n S) :
    t.nodeCodim = (fixedCoords t.rectX).card + (fixedCoords t.rectY).card := by
  rw [nodeCodim]

/-- Maximum codimension over all nodes in `t` (`random-cnf-cc.tex:191-196`). -/
def codim : ProtocolTree n S → ℕ
  | leaf X Y _ => (fixedCoords X).card + (fixedCoords Y).card
  | alice X Y cs =>
      max ((fixedCoords X).card + (fixedCoords Y).card) (cs.foldr (fun c acc ↦ max c.codim acc) 0)
  | bob X Y cs =>
      max ((fixedCoords X).card + (fixedCoords Y).card) (cs.foldr (fun c acc ↦ max c.codim acc) 0)

/-- Every child's `codim` is bounded by the parent's `codim`. -/
theorem codim_le_of_mem_children_alice {X Y : Finset (BitString n)} {cs : List (ProtocolTree n S)}
    {c : ProtocolTree n S} (hc : c ∈ cs) : c.codim ≤ (alice X Y cs).codim := by
  rw [codim]
  have hfold : ∀ l : List (ProtocolTree n S), c ∈ l →
      c.codim ≤ l.foldr (fun t acc ↦ max t.codim acc) 0 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact le_max_left _ _
      · exact (ih hl').trans (le_max_right _ _)
  exact (hfold cs hc).trans (le_max_right _ _)

/-- Every child's `codim` is bounded by the parent's `codim` (Bob node). -/
theorem codim_le_of_mem_children_bob {X Y : Finset (BitString n)} {cs : List (ProtocolTree n S)}
    {c : ProtocolTree n S} (hc : c ∈ cs) : c.codim ≤ (bob X Y cs).codim := by
  rw [codim]
  have hfold : ∀ l : List (ProtocolTree n S), c ∈ l →
      c.codim ≤ l.foldr (fun t acc ↦ max t.codim acc) 0 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact le_max_left _ _
      · exact (ih hl').trans (le_max_right _ _)
  exact (hfold cs hc).trans (le_max_right _ _)

/-- The root node's codimension is at most `t.codim`. -/
theorem nodeCodim_le_codim (t : ProtocolTree n S) : t.nodeCodim ≤ t.codim := by
  cases t with
  | leaf X Y _ => rw [codim, nodeCodim, rectX, rectY]
  | alice X Y cs => rw [codim, nodeCodim, rectX, rectY]; exact le_max_left _ _
  | bob X Y cs => rw [codim, nodeCodim, rectX, rectY]; exact le_max_left _ _

/-- Structural validity of a (possibly partial/shaved) communication protocol tree: every node has
nonempty rectangle, Alice splits `X` into pairwise disjoint subsets keeping `Y`, and Bob splits
`Y` into pairwise disjoint subsets keeping `X`. -/
def Valid : ProtocolTree n S → Prop
  | leaf X Y _ => X.Nonempty ∧ Y.Nonempty
  | alice X Y cs =>
      X.Nonempty ∧ Y.Nonempty ∧
        (∀ c ∈ cs, c.Valid ∧ c.rectX ⊆ X ∧ c.rectY = Y) ∧
        cs.Pairwise fun c₁ c₂ ↦ Disjoint c₁.rectX c₂.rectX
  | bob X Y cs =>
      X.Nonempty ∧ Y.Nonempty ∧
        (∀ c ∈ cs, c.Valid ∧ c.rectX = X ∧ c.rectY ⊆ Y) ∧
        cs.Pairwise fun c₁ c₂ ↦ Disjoint c₁.rectY c₂.rectY

/-- Validity of a leaf node. -/
theorem valid_leaf_iff (X Y : Finset (BitString n)) (out : S) :
    (leaf X Y out).Valid ↔ X.Nonempty ∧ Y.Nonempty := by rw [Valid]

/-- Validity of an Alice node. -/
theorem valid_alice_iff (X Y : Finset (BitString n)) (cs : List (ProtocolTree n S)) :
    (alice X Y cs).Valid ↔
      X.Nonempty ∧ Y.Nonempty ∧
        (∀ c ∈ cs, c.Valid ∧ c.rectX ⊆ X ∧ c.rectY = Y) ∧
        cs.Pairwise fun c₁ c₂ ↦ Disjoint c₁.rectX c₂.rectX := by rw [Valid]

/-- Validity of a Bob node. -/
theorem valid_bob_iff (X Y : Finset (BitString n)) (cs : List (ProtocolTree n S)) :
    (bob X Y cs).Valid ↔
      X.Nonempty ∧ Y.Nonempty ∧
        (∀ c ∈ cs, c.Valid ∧ c.rectX = X ∧ c.rectY ⊆ Y) ∧
        cs.Pairwise fun c₁ c₂ ↦ Disjoint c₁.rectY c₂.rectY := by rw [Valid]

/-- Totality of a valid protocol tree: at every internal node, the children cover the entire parent
rectangle. -/
def IsTotal : ProtocolTree n S → Prop
  | leaf _ _ _ => True
  | alice X _ cs => (∀ x ∈ X, ∃ c ∈ cs, x ∈ c.rectX) ∧ ∀ c ∈ cs, c.IsTotal
  | bob _ Y cs => (∀ y ∈ Y, ∃ c ∈ cs, y ∈ c.rectY) ∧ ∀ c ∈ cs, c.IsTotal

/-- Every leaf node is total. -/
theorem isTotal_leaf (X Y : Finset (BitString n)) (out : S) :
    (leaf X Y out).IsTotal := by rw [IsTotal]; trivial

/-- Totality of an Alice node. -/
theorem isTotal_alice_iff (X Y : Finset (BitString n)) (cs : List (ProtocolTree n S)) :
    (alice X Y cs).IsTotal ↔ (∀ x ∈ X, ∃ c ∈ cs, x ∈ c.rectX) ∧ ∀ c ∈ cs, c.IsTotal := by
  rw [IsTotal]

/-- Totality of a Bob node. -/
theorem isTotal_bob_iff (X Y : Finset (BitString n)) (cs : List (ProtocolTree n S)) :
    (bob X Y cs).IsTotal ↔ (∀ y ∈ Y, ∃ c ∈ cs, y ∈ c.rectY) ∧ ∀ c ∈ cs, c.IsTotal := by
  rw [IsTotal]

/-- A protocol tree is `γ`-subcube-like if every node's rectangle is `γ`-subcube-like with respect
to `(fixedCoords X, fixedCoords Y)` (`random-cnf-cc.tex:186-189`). -/
def IsSubcubeLike (γ : ℝ) : ProtocolTree n S → Prop
  | leaf X Y _ => IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ
  | alice X Y cs =>
      IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ ∧ ∀ c ∈ cs, c.IsSubcubeLike γ
  | bob X Y cs =>
      IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ ∧ ∀ c ∈ cs, c.IsSubcubeLike γ

/-- Subcube-likeness of a leaf node. -/
theorem isSubcubeLike_leaf_iff (γ : ℝ) (X Y : Finset (BitString n)) (out : S) :
    (leaf X Y out).IsSubcubeLike γ ↔ IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ := by
  rw [IsSubcubeLike]

/-- Subcube-likeness of an Alice node. -/
theorem isSubcubeLike_alice_iff (γ : ℝ) (X Y : Finset (BitString n))
    (cs : List (ProtocolTree n S)) :
    (alice X Y cs).IsSubcubeLike γ ↔
      IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ ∧
        ∀ c ∈ cs, c.IsSubcubeLike γ := by
  rw [IsSubcubeLike]

/-- Subcube-likeness of a Bob node. -/
theorem isSubcubeLike_bob_iff (γ : ℝ) (X Y : Finset (BitString n))
    (cs : List (ProtocolTree n S)) :
    (bob X Y cs).IsSubcubeLike γ ↔
      IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ ∧
        ∀ c ∈ cs, c.IsSubcubeLike γ := by
  rw [IsSubcubeLike]

/-- The root rectangle of a `γ`-subcube-like protocol tree is `γ`-subcube-like. -/
theorem IsSubcubeLike.rootRect {γ : ℝ} {t : ProtocolTree n S} (h : t.IsSubcubeLike γ) :
    IsSubcubeLikeRect t.rectX t.rectY (fixedCoords t.rectX) (fixedCoords t.rectY) γ := by
  cases t with
  | leaf _ _ _ => rw [IsSubcubeLike] at h; simpa using h
  | alice _ _ _ => rw [IsSubcubeLike] at h; simpa using h.1
  | bob _ _ _ => rw [IsSubcubeLike] at h; simpa using h.1

/-- Evaluate a protocol tree on `(x, y)`, returning `some out` if `(x, y)` reaches a leaf with
output `out`, and `none` if `(x, y)` lies outside the root rectangle or enters a shaved branch. -/
def run (t : ProtocolTree n S) (x y : BitString n) : Option S :=
  match t with
  | leaf X Y out => if x ∈ X ∧ y ∈ Y then some out else none
  | alice X Y cs =>
      if x ∈ X ∧ y ∈ Y then
        match _h : cs.find? fun c ↦ decide (x ∈ c.rectX) with
        | some c => c.run x y
        | none => none
      else none
  | bob X Y cs =>
      if x ∈ X ∧ y ∈ Y then
        match _h : cs.find? fun c ↦ decide (y ∈ c.rectY) with
        | some c => c.run x y
        | none => none
      else none
termination_by sizeOf t
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some _h)
    simp only [alice.sizeOf_spec]
    omega
  · have hlt := List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some _h)
    simp only [bob.sizeOf_spec]
    omega

/-- Equation lemma for `run` at a leaf node. -/
@[simp]
theorem run_leaf (X Y : Finset (BitString n)) (out : S) (x y : BitString n) :
    (leaf X Y out).run x y = if x ∈ X ∧ y ∈ Y then some out else none := by
  rw [run]

/-- Equation lemma for `run` at an `alice` node when `find?` returns `some c`. -/
theorem run_alice_of_find {X Y : Finset (BitString n)} {cs : List (ProtocolTree n S)}
    {x y : BitString n} (hx : x ∈ X) (hy : y ∈ Y) {c : ProtocolTree n S}
    (hc : cs.find? (fun t ↦ decide (x ∈ t.rectX)) = some c) :
    (alice X Y cs).run x y = c.run x y := by
  rw [run]
  simp only [hx, hy, and_self, ↓reduceIte]
  split
  · next c' hc' => rw [hc] at hc'; cases hc'; rfl
  · next hnone => rw [hc] at hnone; cases hnone

/-- If an Alice node returns `some out`, some child containing `x` returns `some out`. -/
theorem exists_child_of_run_alice_eq_some {X Y : Finset (BitString n)}
    {cs : List (ProtocolTree n S)} {x y : BitString n} {out : S}
    (h : (alice X Y cs).run x y = some out) :
    x ∈ X ∧ y ∈ Y ∧ ∃ c ∈ cs, x ∈ c.rectX ∧ c.run x y = some out := by
  rw [run] at h
  by_cases hxy : x ∈ X ∧ y ∈ Y
  · simp only [hxy, and_self, ↓reduceIte] at h
    split at h
    · next c hf =>
      have hcm : c ∈ cs := List.mem_of_find?_eq_some hf
      have hcx : x ∈ c.rectX :=
        decide_eq_true_eq.mp
          (List.find?_some (p := fun t : ProtocolTree n S ↦ decide (x ∈ t.rectX)) hf)
      exact ⟨hxy.1, hxy.2, c, hcm, hcx, h⟩
    · cases h
  · simp [hxy] at h

/-- Equation lemma for `run` at a `bob` node when `find?` returns `some c`. -/
theorem run_bob_of_find {X Y : Finset (BitString n)} {cs : List (ProtocolTree n S)}
    {x y : BitString n} (hx : x ∈ X) (hy : y ∈ Y) {c : ProtocolTree n S}
    (hc : cs.find? (fun t ↦ decide (y ∈ t.rectY)) = some c) :
    (bob X Y cs).run x y = c.run x y := by
  rw [run]
  simp only [hx, hy, and_self, ↓reduceIte]
  split
  · next c' hc' => rw [hc] at hc'; cases hc'; rfl
  · next hnone => rw [hc] at hnone; cases hnone

/-- If a Bob node returns `some out`, some child containing `y` returns `some out`. -/
theorem exists_child_of_run_bob_eq_some {X Y : Finset (BitString n)}
    {cs : List (ProtocolTree n S)} {x y : BitString n} {out : S}
    (h : (bob X Y cs).run x y = some out) :
    x ∈ X ∧ y ∈ Y ∧ ∃ c ∈ cs, y ∈ c.rectY ∧ c.run x y = some out := by
  rw [run] at h
  by_cases hxy : x ∈ X ∧ y ∈ Y
  · simp only [hxy, and_self, ↓reduceIte] at h
    split at h
    · next c hf =>
      have hcm : c ∈ cs := List.mem_of_find?_eq_some hf
      have hcy : y ∈ c.rectY :=
        decide_eq_true_eq.mp
          (List.find?_some (p := fun t : ProtocolTree n S ↦ decide (y ∈ t.rectY)) hf)
      exact ⟨hxy.1, hxy.2, c, hcm, hcy, h⟩
    · cases h
  · simp [hxy] at h

/-- Shave (prune) all subtrees rooted at nodes whose codimension exceeds `B`
(`random-cnf-cc.tex:277-278`). -/
def shave (B : ℕ) : ProtocolTree n S → ProtocolTree n S
  | leaf X Y out => leaf X Y out
  | alice X Y cs => alice X Y ((cs.filter fun c ↦ decide (c.nodeCodim ≤ B)).map (shave B))
  | bob X Y cs => bob X Y ((cs.filter fun c ↦ decide (c.nodeCodim ≤ B)).map (shave B))

/-- Shaving preserves the root rectangle `rectX`. -/
@[simp]
theorem rectX_shave (B : ℕ) (t : ProtocolTree n S) : (t.shave B).rectX = t.rectX := by
  cases t <;> rw [shave] <;> rfl

/-- Shaving preserves the root rectangle `rectY`. -/
@[simp]
theorem rectY_shave (B : ℕ) (t : ProtocolTree n S) : (t.shave B).rectY = t.rectY := by
  cases t <;> rw [shave] <;> rfl

/-- Shaving preserves `Valid`. -/
theorem Valid.shave {B : ℕ} {t : ProtocolTree n S} (ht : t.Valid) : (t.shave B).Valid := by
  match t with
  | leaf X Y out => rw [ProtocolTree.shave]; exact ht
  | alice X Y cs =>
    rw [ProtocolTree.shave, Valid]
    rw [Valid] at ht
    obtain ⟨hX, hY, hcs, hpw⟩ := ht
    refine ⟨hX, hY, ?_, ?_⟩
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      have hcm : c ∈ cs := (List.mem_filter.mp hc).1
      obtain ⟨hcv, hcx, hcy⟩ := hcs c hcm
      exact ⟨hcv.shave, by simpa using hcx, by simpa using hcy⟩
    · rw [List.pairwise_map]
      refine (hpw.filter _).imp fun h ↦ ?_
      simpa using h
  | bob X Y cs =>
    rw [ProtocolTree.shave, Valid]
    rw [Valid] at ht
    obtain ⟨hX, hY, hcs, hpw⟩ := ht
    refine ⟨hX, hY, ?_, ?_⟩
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      have hcm : c ∈ cs := (List.mem_filter.mp hc).1
      obtain ⟨hcv, hcx, hcy⟩ := hcs c hcm
      exact ⟨hcv.shave, by simpa using hcx, by simpa using hcy⟩
    · rw [List.pairwise_map]
      refine (hpw.filter _).imp fun h ↦ ?_
      simpa using h

/-- Shaving preserves `IsSubcubeLike γ`. -/
theorem IsSubcubeLike.shave {γ : ℝ} {B : ℕ} {t : ProtocolTree n S} (ht : t.IsSubcubeLike γ) :
    (t.shave B).IsSubcubeLike γ := by
  match t with
  | leaf X Y out => rw [ProtocolTree.shave]; exact ht
  | alice X Y cs =>
    rw [ProtocolTree.shave, IsSubcubeLike]
    rw [IsSubcubeLike] at ht
    refine ⟨ht.1, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have hcm : c ∈ cs := (List.mem_filter.mp hc).1
    exact (ht.2 c hcm).shave
  | bob X Y cs =>
    rw [ProtocolTree.shave, IsSubcubeLike]
    rw [IsSubcubeLike] at ht
    refine ⟨ht.1, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have hcm : c ∈ cs := (List.mem_filter.mp hc).1
    exact (ht.2 c hcm).shave

/-- If the root has codimension at most `B`, then `t.shave B` has codimension at most `B`. -/
theorem codim_shave_le {B : ℕ} {t : ProtocolTree n S} (hroot : t.nodeCodim ≤ B) :
    (t.shave B).codim ≤ B := by
  have hfold : ∀ l : List (ProtocolTree n S), (∀ c ∈ l, c.codim ≤ B) →
      l.foldr (fun c acc ↦ max c.codim acc) 0 ≤ B := by
    intro l hl
    induction l with
    | nil => exact Nat.zero_le B
    | cons a l ih =>
      exact max_le (hl a List.mem_cons_self) (ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))
  match t with
  | leaf X Y out => rw [shave, codim]; exact hroot
  | alice X Y cs =>
    rw [shave, codim]
    refine max_le hroot (hfold _ fun c' hc' ↦ ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have hcm : c ∈ cs := (List.mem_filter.mp hc).1
    exact codim_shave_le (decide_eq_true_eq.mp (List.mem_filter.mp hc).2)
  | bob X Y cs =>
    rw [shave, codim]
    refine max_le hroot (hfold _ fun c' hc' ↦ ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have hcm : c ∈ cs := (List.mem_filter.mp hc).1
    exact codim_shave_le (decide_eq_true_eq.mp (List.mem_filter.mp hc).2)
termination_by sizeOf t
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem hcm
    simp only [alice.sizeOf_spec]
    omega
  · have hlt := List.sizeOf_lt_of_mem hcm
    simp only [bob.sizeOf_spec]
    omega

/-- The codimension of the leaf reached by `(x, y)` in a protocol tree (or `0` if `(x, y)` does
not reach a leaf). -/
def leafCodim (t : ProtocolTree n S) (x y : BitString n) : ℕ :=
  match t with
  | leaf X Y _ => if x ∈ X ∧ y ∈ Y then (fixedCoords X).card + (fixedCoords Y).card else 0
  | alice X Y cs =>
      if x ∈ X ∧ y ∈ Y then
        match _h : cs.find? fun c ↦ decide (x ∈ c.rectX) with
        | some c => c.leafCodim x y
        | none => 0
      else 0
  | bob X Y cs =>
      if x ∈ X ∧ y ∈ Y then
        match _h : cs.find? fun c ↦ decide (y ∈ c.rectY) with
        | some c => c.leafCodim x y
        | none => 0
      else 0
termination_by sizeOf t
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some _h)
    simp only [alice.sizeOf_spec]
    omega
  · have hlt := List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some _h)
    simp only [bob.sizeOf_spec]
    omega

/-- Equation lemma for `leafCodim` at a leaf node. -/
@[simp]
theorem leafCodim_leaf (X Y : Finset (BitString n)) (out : S) (x y : BitString n) :
    (leaf X Y out).leafCodim x y =
      if x ∈ X ∧ y ∈ Y then (fixedCoords X).card + (fixedCoords Y).card else 0 := by
  rw [leafCodim]

/-- Equation lemma for `leafCodim` at an `alice` node when `find?` returns `some c`. -/
theorem leafCodim_alice_of_find {X Y : Finset (BitString n)} {cs : List (ProtocolTree n S)}
    {x y : BitString n} (hx : x ∈ X) (hy : y ∈ Y) {c : ProtocolTree n S}
    (hc : cs.find? (fun t ↦ decide (x ∈ t.rectX)) = some c) :
    (alice X Y cs).leafCodim x y = c.leafCodim x y := by
  rw [leafCodim]
  simp only [hx, hy, and_self, ↓reduceIte]
  split
  · next c' hc' => rw [hc] at hc'; cases hc'; rfl
  · next hnone => rw [hc] at hnone; cases hnone

/-- Equation lemma for `leafCodim` at a `bob` node when `find?` returns `some c`. -/
theorem leafCodim_bob_of_find {X Y : Finset (BitString n)} {cs : List (ProtocolTree n S)}
    {x y : BitString n} (hx : x ∈ X) (hy : y ∈ Y) {c : ProtocolTree n S}
    (hc : cs.find? (fun t ↦ decide (y ∈ t.rectY)) = some c) :
    (bob X Y cs).leafCodim x y = c.leafCodim x y := by
  rw [leafCodim]
  simp only [hx, hy, and_self, ↓reduceIte]
  split
  · next c' hc' => rw [hc] at hc'; cases hc'; rfl
  · next hnone => rw [hc] at hnone; cases hnone

/-- Helper: in a pairwise-disjoint list, `find?` returns the unique member containing `a`. -/
theorem find?_eq_some_of_pairwise_disjoint {α : Type*} [DecidableEq α]
    {l : List (ProtocolTree n S)} (f : ProtocolTree n S → Finset α)
    (hpw : l.Pairwise fun c₁ c₂ ↦ Disjoint (f c₁) (f c₂))
    {c : ProtocolTree n S} (hc : c ∈ l) {a : α} (ha : a ∈ f c) :
    l.find? (fun t ↦ decide (a ∈ f t)) = some c := by
  induction l with
  | nil => cases hc
  | cons hd tl ih =>
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hc with rfl | htl
    · simp [ha]
    · have hdisj := (List.pairwise_cons.mp hpw).1 c htl
      have hnot : a ∉ f hd := Finset.disjoint_right.mp hdisj ha
      simp only [hnot, decide_false]
      exact ih (List.pairwise_cons.mp hpw).2 htl

/-- For a valid total protocol tree, `nodeCodim t ≤ t.leafCodim x y` for every `(x, y)` in the
root rectangle. -/
theorem nodeCodim_le_leafCodim {t : ProtocolTree n S} (hv : t.Valid) (ht : t.IsTotal)
    {x y : BitString n} (hx : x ∈ t.rectX) (hy : y ∈ t.rectY) :
    t.nodeCodim ≤ t.leafCodim x y := by
  match t with
  | leaf X Y out =>
    rw [leafCodim, nodeCodim, rectX, rectY]
    simp only [rectX] at hx
    simp only [rectY] at hy
    simp [hx, hy]
  | alice X Y cs =>
    simp only [rectX] at hx
    simp only [rectY] at hy
    rw [Valid] at hv
    rw [IsTotal] at ht
    obtain ⟨_, _, hcs, hpw⟩ := hv
    obtain ⟨hcov, htot⟩ := ht
    obtain ⟨c, hcm, hcx⟩ := hcov x hx
    have hc : cs.find? (fun t ↦ decide (x ∈ t.rectX)) = some c :=
      find?_eq_some_of_pairwise_disjoint rectX hpw hcm hcx
    obtain ⟨hcv, hsubX, heqY⟩ := hcs c hcm
    have hstep : (alice X Y cs).nodeCodim ≤ c.nodeCodim := by
      simp only [nodeCodim]
      rw [heqY]
      exact Nat.add_le_add_right (Finset.card_le_card (fixedCoords_anti hsubX)) _
    have hih := nodeCodim_le_leafCodim hcv (htot c hcm) hcx (heqY.symm ▸ hy)
    rw [leafCodim_alice_of_find hx hy hc]
    exact hstep.trans hih
  | bob X Y cs =>
    simp only [rectX] at hx
    simp only [rectY] at hy
    rw [Valid] at hv
    rw [IsTotal] at ht
    obtain ⟨_, _, hcs, hpw⟩ := hv
    obtain ⟨hcov, htot⟩ := ht
    obtain ⟨c, hcm, hcy⟩ := hcov y hy
    have hc : cs.find? (fun t ↦ decide (y ∈ t.rectY)) = some c :=
      find?_eq_some_of_pairwise_disjoint rectY hpw hcm hcy
    obtain ⟨hcv, heqX, hsubY⟩ := hcs c hcm
    have hstep : (bob X Y cs).nodeCodim ≤ c.nodeCodim := by
      simp only [nodeCodim]
      rw [heqX]
      exact Nat.add_le_add_left (Finset.card_le_card (fixedCoords_anti hsubY)) _
    have hih := nodeCodim_le_leafCodim hcv (htot c hcm) (heqX.symm ▸ hx) hcy
    rw [leafCodim_bob_of_find hx hy hc]
    exact hstep.trans hih
termination_by sizeOf t
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem hcm
    simp only [alice.sizeOf_spec]
    omega
  · have hlt := List.sizeOf_lt_of_mem hcm
    simp only [bob.sizeOf_spec]
    omega

/-- If `(x, y)` has `t.leafCodim x y ≤ B` in a valid total protocol tree `t`, then shaving at `B`
preserves the output of `t` on `(x, y)`. -/
theorem run_shave_eq_of_leafCodim_le {B : ℕ} {t : ProtocolTree n S} (hv : t.Valid)
    (ht : t.IsTotal) {x y : BitString n} (hx : x ∈ t.rectX) (hy : y ∈ t.rectY)
    (hB : t.leafCodim x y ≤ B) : (t.shave B).run x y = t.run x y := by
  match t with
  | leaf X Y out =>
    rw [shave]
  | alice X Y cs =>
    simp only [rectX] at hx
    simp only [rectY] at hy
    rw [Valid] at hv
    rw [IsTotal] at ht
    obtain ⟨_, _, hcs, hpw⟩ := hv
    obtain ⟨hcov, htot⟩ := ht
    obtain ⟨c, hcm, hcx⟩ := hcov x hx
    have hfind : cs.find? (fun t ↦ decide (x ∈ t.rectX)) = some c :=
      find?_eq_some_of_pairwise_disjoint rectX hpw hcm hcx
    obtain ⟨hcv, _, heqY⟩ := hcs c hcm
    have hleaf : c.leafCodim x y ≤ B := by
      rwa [leafCodim_alice_of_find hx hy hfind] at hB
    have hnode : c.nodeCodim ≤ B :=
      (nodeCodim_le_leafCodim hcv (htot c hcm) hcx (heqY.symm ▸ hy)).trans hleaf
    have hsh_mem : c.shave B ∈ (cs.filter fun t ↦ decide (t.nodeCodim ≤ B)).map (shave B) :=
      List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcm, decide_eq_true hnode⟩, rfl⟩
    have hpw_sh : ((cs.filter fun t ↦ decide (t.nodeCodim ≤ B)).map (shave B)).Pairwise
        fun c₁ c₂ ↦ Disjoint c₁.rectX c₂.rectX := by
      rw [List.pairwise_map]
      exact (hpw.filter _).imp fun h ↦ by simpa using h
    have hfind_sh :
        ((cs.filter fun t ↦ decide (t.nodeCodim ≤ B)).map (shave B)).find?
          (fun t ↦ decide (x ∈ t.rectX)) = some (c.shave B) :=
      find?_eq_some_of_pairwise_disjoint rectX hpw_sh hsh_mem (by simpa using hcx)
    rw [shave, run_alice_of_find hx hy hfind_sh, run_alice_of_find hx hy hfind]
    exact run_shave_eq_of_leafCodim_le hcv (htot c hcm) hcx (heqY.symm ▸ hy) hleaf
  | bob X Y cs =>
    simp only [rectX] at hx
    simp only [rectY] at hy
    rw [Valid] at hv
    rw [IsTotal] at ht
    obtain ⟨_, _, hcs, hpw⟩ := hv
    obtain ⟨hcov, htot⟩ := ht
    obtain ⟨c, hcm, hcy⟩ := hcov y hy
    have hfind : cs.find? (fun t ↦ decide (y ∈ t.rectY)) = some c :=
      find?_eq_some_of_pairwise_disjoint rectY hpw hcm hcy
    obtain ⟨hcv, heqX, _⟩ := hcs c hcm
    have hleaf : c.leafCodim x y ≤ B := by
      rwa [leafCodim_bob_of_find hx hy hfind] at hB
    have hnode : c.nodeCodim ≤ B :=
      (nodeCodim_le_leafCodim hcv (htot c hcm) (heqX.symm ▸ hx) hcy).trans hleaf
    have hsh_mem : c.shave B ∈ (cs.filter fun t ↦ decide (t.nodeCodim ≤ B)).map (shave B) :=
      List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcm, decide_eq_true hnode⟩, rfl⟩
    have hpw_sh : ((cs.filter fun t ↦ decide (t.nodeCodim ≤ B)).map (shave B)).Pairwise
        fun c₁ c₂ ↦ Disjoint c₁.rectY c₂.rectY := by
      rw [List.pairwise_map]
      exact (hpw.filter _).imp fun h ↦ by simpa using h
    have hfind_sh :
        ((cs.filter fun t ↦ decide (t.nodeCodim ≤ B)).map (shave B)).find?
          (fun t ↦ decide (y ∈ t.rectY)) = some (c.shave B) :=
      find?_eq_some_of_pairwise_disjoint rectY hpw_sh hsh_mem (by simpa using hcy)
    rw [shave, run_bob_of_find hx hy hfind_sh, run_bob_of_find hx hy hfind]
    exact run_shave_eq_of_leafCodim_le hcv (htot c hcm) (heqX.symm ▸ hx) hcy hleaf
termination_by sizeOf t
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem hcm
    simp only [alice.sizeOf_spec]
    omega
  · have hlt := List.sizeOf_lt_of_mem hcm
    simp only [bob.sizeOf_spec]
    omega

end ProtocolTree

end Papers.arxiv_2507_12124
