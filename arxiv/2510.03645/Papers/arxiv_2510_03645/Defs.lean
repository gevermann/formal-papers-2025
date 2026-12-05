module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.Circuit.OutputDistribution
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for "The Power of Quantum Circuits in Sampling"

This module defines the shared combinatorial, coding-theoretic, decision-tree, and probabilistic
objects used throughout the formalization of Blanc–Koch–Lange–Strassle–Tan (`arXiv:2510.03645`).

## Main definitions

* `Papers.arxiv_2510_03645.tvDist`: total variation distance on finite `PMF`s, reusing
  `Cslib.Probability.PMF.dist` (Definition `def:TV`, `Preliminaries.tex:6-12`).
* `Papers.arxiv_2510_03645.uniformFinsetPMF`: the uniform distribution `Unif(H)` over a nonempty
  finset `H`.
* `Papers.arxiv_2510_03645.tQueried`: the set `C[S, t]` of codewords having at least `t`
  coordinates in `S` (Definition `def:t-queried`, `Preliminaries.tex:21-27`).
* `Papers.arxiv_2510_03645.IsListRecoverable`: `(ℓ, L, t)`-list recoverability of a block code
  (Definition `def:list recoverability`, `Preliminaries.tex:30-34`).
* `Papers.arxiv_2510_03645.nullCodewords`: the solution set `C_O` of `NullCodeword`
  (`HittingProof.tex:157-161`).
* `Papers.arxiv_2510_03645.IsValidTree`, `Papers.arxiv_2510_03645.makeValid`: valid decision
  trees that query all coordinates of their output (Definition `def:valid-tree`,
  `Preliminaries.tex:66-70`).
* `Papers.arxiv_2510_03645.ForestSucceeds`, `Papers.arxiv_2510_03645.IsWellSpread`:
  `k`-success of a forest (Definition `def:k-succeeds`, `HittingProof.tex:168-171`) and
  `t`-well-spread sequences of trees (Definition `def:well-spread`, `HittingProof.tex:335-341`).
* `Papers.arxiv_2510_03645.oracleProb`, `Papers.arxiv_2510_03645.oracleCondProb`:
  exact uniform-oracle probabilities and conditional probabilities over finite Boolean oracles.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open scoped Cslib.Probability.PMF

/-! ### Total variation distance and uniform distributions -/

/-- Total variation distance between two distributions over a finite domain
(`Preliminaries.tex:6-12`, Definition `def:TV`), matching `Cslib.Probability.PMF.dist`. -/
noncomputable abbrev tvDist {X : Type*} [Fintype X] (p q : PMF X) : ℝ :=
  dist p q

/-- The total variation distance equals half the `L¹` distance. -/
theorem tvDist_eq {X : Type*} [Fintype X] (p q : PMF X) :
    tvDist p q = (∑ x : X, |(p x).toReal - (q x).toReal|) / 2 :=
  Cslib.Probability.PMF.dist_eq p q

/-- Uniform probability distribution `Unif(H)` over a nonempty finite set `H`. -/
noncomputable abbrev uniformFinsetPMF {X : Type*} (H : Finset X) (hH : H.Nonempty) : PMF X :=
  Cslib.Probability.PMF.uniformOfFinset H hH

/-! ### Block codes, `t`-queried sets, list recoverability, and `NullCodeword` -/

section BlockCodes

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

/-- The finset of tagged symbols `⟨i, c i⟩` appearing in a codeword `c : (i : ι) → α i`. -/
def codewordSymbols [DecidableEq (Sigma α)] (c : (i : ι) → α i) : Finset (Sigma α) :=
  Finset.univ.image fun i => ⟨i, c i⟩

/-- Membership characterization for `codewordSymbols`. -/
theorem mem_codewordSymbols [DecidableEq (Sigma α)] {c : (i : ι) → α i} {x : Sigma α} :
    x ∈ codewordSymbols c ↔ ∃ i : ι, (⟨i, c i⟩ : Sigma α) = x := by
  simp [codewordSymbols]

/-- Every codeword over `ι` has exactly `Fintype.card ι` distinct tagged symbols. -/
@[simp]
theorem card_codewordSymbols [DecidableEq (Sigma α)] (c : (i : ι) → α i) :
    (codewordSymbols c).card = Fintype.card ι := by
  classical
  rw [codewordSymbols, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro i j h
    exact congrArg Sigma.fst h

/-- Number of coordinates of `c` whose tagged symbol lies in `S`. -/
def queriedCoordCount [DecidableEq (Sigma α)]
    (c : (i : ι) → α i) (S : Finset (Sigma α)) : ℕ :=
  (Finset.univ.filter fun i : ι => (⟨i, c i⟩ : Sigma α) ∈ S).card

/-- Formula for `queriedCoordCount` as a filtered cardinality. -/
theorem queriedCoordCount_eq_card_filter [DecidableEq (Sigma α)]
    (c : (i : ι) → α i) (S : Finset (Sigma α)) :
    queriedCoordCount c S = (Finset.univ.filter fun i : ι => (⟨i, c i⟩ : Sigma α) ∈ S).card := by
  rfl

/-- The number of queried coordinates equals `|(codewordSymbols c) ∩ S|`. -/
theorem queriedCoordCount_eq_card_inter [DecidableEq (Sigma α)]
    (c : (i : ι) → α i) (S : Finset (Sigma α)) :
    queriedCoordCount c S = (codewordSymbols c ∩ S).card := by
  classical
  unfold queriedCoordCount codewordSymbols
  rw [← Finset.card_image_of_injective (s := Finset.univ.filter fun i : ι =>
      (⟨i, c i⟩ : Sigma α) ∈ S) (f := fun i : ι => (⟨i, c i⟩ : Sigma α))]
  · congr 1
    ext ⟨i, a⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, Sigma.mk.inj_iff]
    constructor
    · rintro ⟨j, hj, rfl, heq⟩
      have ha : c j = a := eq_of_heq heq
      subst ha
      exact ⟨⟨j, rfl, HEq.rfl⟩, hj⟩
    · rintro ⟨⟨j, rfl, heq⟩, hS⟩
      have ha : c j = a := eq_of_heq heq
      subst ha
      exact ⟨j, hS, rfl, HEq.rfl⟩
  · intro i j h
    exact congrArg Sigma.fst h

/-- A codeword `c` has at most `Fintype.card ι` coordinates queried by `S`. -/
theorem queriedCoordCount_le_card [DecidableEq (Sigma α)]
    (c : (i : ι) → α i) (S : Finset (Sigma α)) :
    queriedCoordCount c S ≤ Fintype.card ι :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- `queriedCoordCount c S` is monotone in `S`. -/
@[gcongr]
theorem queriedCoordCount_mono [DecidableEq (Sigma α)]
    {S₁ S₂ : Finset (Sigma α)} (hS : S₁ ⊆ S₂) (c : (i : ι) → α i) :
    queriedCoordCount c S₁ ≤ queriedCoordCount c S₂ :=
  Finset.card_le_card fun _ hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hS hi

/-- Codewords of `C` that are `t`-queried by `S` (`Preliminaries.tex:21-27`, Definition
`def:t-queried`): `C[S, t] = {c ∈ C | |{c_1, ..., c_n} ∩ S| ≥ t}`. -/
def tQueried [DecidableEq (Sigma α)]
    (C : Finset ((i : ι) → α i)) (S : Finset (Sigma α)) (t : ℕ) :
    Finset ((i : ι) → α i) :=
  C.filter fun c => t ≤ queriedCoordCount c S

/-- Membership characterization for `tQueried`. -/
theorem mem_tQueried [DecidableEq (Sigma α)]
    {C : Finset ((i : ι) → α i)} {S : Finset (Sigma α)} {t : ℕ}
    {c : (i : ι) → α i} :
    c ∈ tQueried C S t ↔ c ∈ C ∧ t ≤ queriedCoordCount c S :=
  Finset.mem_filter

/-- `tQueried C S t` is monotone in `S`. -/
@[gcongr]
theorem tQueried_mono_set [DecidableEq (Sigma α)]
    (C : Finset ((i : ι) → α i)) {S₁ S₂ : Finset (Sigma α)} (hS : S₁ ⊆ S₂) (t : ℕ) :
    tQueried C S₁ t ⊆ tQueried C S₂ t := by
  intro c hc
  rw [mem_tQueried] at hc ⊢
  exact ⟨hc.1, hc.2.trans (queriedCoordCount_mono hS c)⟩

/-- A code `C` over `∏ i, α i` is `(ℓ, L, t)`-list recoverable if for every symbol set `S`
of size at most `ℓ`, at most `L` codewords of `C` are `t`-queried by `S`
(`Preliminaries.tex:30-34`, Definition `def:list recoverability`). -/
def IsListRecoverable [DecidableEq (Sigma α)]
    (C : Finset ((i : ι) → α i)) (ℓ L t : ℕ) : Prop :=
  ∀ S : Finset (Sigma α), S.card ≤ ℓ → (tQueried C S t).card ≤ L

/-- Characterization of `IsListRecoverable`. -/
theorem isListRecoverable_iff [DecidableEq (Sigma α)]
    {C : Finset ((i : ι) → α i)} {ℓ L t : ℕ} :
    IsListRecoverable C ℓ L t ↔
      ∀ S : Finset (Sigma α), S.card ≤ ℓ → (tQueried C S t).card ≤ L :=
  Iff.rfl

/-- Applying `(ℓ, L, t)`-list recoverability to a symbol set `S` of size `≤ ℓ`. -/
theorem IsListRecoverable.card_tQueried_le [DecidableEq (Sigma α)]
    {C : Finset ((i : ι) → α i)} {ℓ L t : ℕ} (hC : IsListRecoverable C ℓ L t)
    {S : Finset (Sigma α)} (hS : S.card ≤ ℓ) :
    (tQueried C S t).card ≤ L :=
  hC S hS

/-- The `NullCodeword` solution set `C_O = {c ∈ C | ∀ i, O ⟨i, c i⟩ = false}`
(`HittingProof.tex:157-161`). -/
def nullCodewords (C : Finset ((i : ι) → α i)) (O : Sigma α → Bool) :
    Finset ((i : ι) → α i) :=
  C.filter fun c => ∀ i : ι, O ⟨i, c i⟩ = false

/-- Membership characterization for `nullCodewords`. -/
theorem mem_nullCodewords {C : Finset ((i : ι) → α i)} {O : Sigma α → Bool}
    {c : (i : ι) → α i} :
    c ∈ nullCodewords C O ↔ c ∈ C ∧ ∀ i : ι, O ⟨i, c i⟩ = false :=
  Finset.mem_filter

end BlockCodes

/-! ### Decision trees, validity, forests, `k`-success, and `t`-well-spread sequences -/

section TreesAndForests

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

/-- A decision tree over `Sigma α` outputting in `(i : ι) → α i` is *valid* if on every oracle `O`,
every coordinate of its output `T.eval O` is queried on the root-to-leaf path `T.queries O`
(`Preliminaries.tex:66-69`, Definition `def:valid-tree`). -/
def IsValidTree [DecidableEq (Sigma α)]
    (T : DecisionTree (Sigma α) ((i : ι) → α i)) : Prop :=
  ∀ (O : Sigma α → Bool) (i : ι), (⟨i, T.eval O i⟩ : Sigma α) ∈ T.queries O

omit [Fintype ι] in
/-- Characterization of `IsValidTree`. -/
theorem isValidTree_iff [DecidableEq (Sigma α)]
    {T : DecisionTree (Sigma α) ((i : ι) → α i)} :
    IsValidTree T ↔
      ∀ (O : Sigma α → Bool) (i : ι), (⟨i, T.eval O i⟩ : Sigma α) ∈ T.queries O :=
  Iff.rfl

omit [Fintype ι] in
/-- Every coordinate of a valid tree's output is queried on its root-to-leaf path. -/
theorem IsValidTree.mem_queries [DecidableEq (Sigma α)]
    {T : DecisionTree (Sigma α) ((i : ι) → α i)} (hT : IsValidTree T)
    (O : Sigma α → Bool) (i : ι) :
    (⟨i, T.eval O i⟩ : Sigma α) ∈ T.queries O :=
  hT O i

/-- Append queries of a list of symbols to a leaf outputting `c`. -/
def queryListLeaf {κ β : Type*} : List κ → β → DecisionTree κ β
  | [], b => .leaf b
  | a :: l, b => .node a (queryListLeaf l b) (queryListLeaf l b)

@[simp]
theorem eval_queryListLeaf {κ β : Type*} (l : List κ) (b : β) (O : κ → Bool) :
    (queryListLeaf l b).eval O = b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [queryListLeaf, DecisionTree.eval_node]
    cases O a <;> simpa using ih

@[simp]
theorem depth_queryListLeaf {κ β : Type*} (l : List κ) (b : β) :
    (queryListLeaf l b).depth = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [queryListLeaf, ih]

theorem mem_queries_queryListLeaf {κ β : Type*} [DecidableEq κ]
    (l : List κ) (b : β) (O : κ → Bool) {x : κ} (hx : x ∈ l) :
    x ∈ (queryListLeaf l b).queries O := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [queryListLeaf, DecisionTree.queries_node, Finset.mem_insert]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    · right
      cases O a <;> exact ih hx

/-- Replace each leaf of a decision tree with a continuation tree. -/
def bindLeaves {κ β γ : Type*} :
    DecisionTree κ β → (β → DecisionTree κ γ) → DecisionTree κ γ
  | .leaf b, k => k b
  | .node a t₀ t₁, k => .node a (bindLeaves t₀ k) (bindLeaves t₁ k)

theorem eval_bindLeaves {κ β γ : Type*} (T : DecisionTree κ β) (k : β → DecisionTree κ γ)
    (O : κ → Bool) :
    (bindLeaves T k).eval O = (k (T.eval O)).eval O := by
  induction T with
  | leaf b => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [bindLeaves, DecisionTree.eval_node]
    cases O a <;> simpa using ‹_›

theorem depth_bindLeaves_le {κ β γ : Type*} (T : DecisionTree κ β) (k : β → DecisionTree κ γ)
    {d : ℕ} (hk : ∀ b, (k b).depth ≤ d) :
    (bindLeaves T k).depth ≤ T.depth + d := by
  induction T with
  | leaf b => simpa [bindLeaves] using hk b
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [bindLeaves, DecisionTree.depth_node]
    omega

theorem subset_queries_bindLeaves_right {κ β γ : Type*} [DecidableEq κ]
    (T : DecisionTree κ β) (k : β → DecisionTree κ γ) (O : κ → Bool) :
    (k (T.eval O)).queries O ⊆ (bindLeaves T k).queries O := by
  induction T with
  | leaf b => exact Finset.Subset.rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [bindLeaves, DecisionTree.queries_node, DecisionTree.eval_node]
    cases O a
    · exact ih₀.trans (Finset.subset_insert a _)
    · exact ih₁.trans (Finset.subset_insert a _)

/-- Convert any decision tree `T` into an equivalent valid decision tree by querying every
coordinate of its output at each leaf (`Preliminaries.tex:70`), increasing depth by at most
`Fintype.card ι`. -/
noncomputable def makeValid
    (T : DecisionTree (Sigma α) ((i : ι) → α i)) :
    DecisionTree (Sigma α) ((i : ι) → α i) :=
  bindLeaves T fun c => queryListLeaf ((Finset.univ : Finset ι).toList.map fun i => ⟨i, c i⟩) c

/-- `makeValid T` has the exact same input-output behavior as `T`. -/
theorem eval_makeValid
    (T : DecisionTree (Sigma α) ((i : ι) → α i)) (O : Sigma α → Bool) :
    (makeValid T).eval O = T.eval O := by
  rw [makeValid, eval_bindLeaves, eval_queryListLeaf]

/-- `makeValid T` is a valid decision tree. -/
theorem isValidTree_makeValid [DecidableEq (Sigma α)]
    (T : DecisionTree (Sigma α) ((i : ι) → α i)) :
    IsValidTree (makeValid T) := by
  intro O i
  rw [eval_makeValid, makeValid]
  apply subset_queries_bindLeaves_right
  apply mem_queries_queryListLeaf
  exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩

/-- `makeValid T` increases depth by at most `Fintype.card ι`. -/
theorem depth_makeValid_le
    (T : DecisionTree (Sigma α) ((i : ι) → α i)) :
    (makeValid T).depth ≤ T.depth + Fintype.card ι := by
  rw [makeValid]
  apply depth_bindLeaves_le
  intro c
  rw [depth_queryListLeaf, List.length_map, Finset.length_toList, Finset.card_univ]

/-- The set of distinct `NullCodeword` solutions output by a forest `F` on oracle `O`. -/
def forestHits [DecidableEq ((i : ι) → α i)] {m : ℕ}
    (C : Finset ((i : ι) → α i))
    (F : Fin m → DecisionTree (Sigma α) ((i : ι) → α i))
    (O : Sigma α → Bool) : Finset ((i : ι) → α i) :=
  (Finset.univ.image fun j : Fin m => (F j).eval O) ∩ nullCodewords C O

/-- Explicit formula for `forestHits`. -/
theorem forestHits_eq [DecidableEq ((i : ι) → α i)] {m : ℕ}
    (C : Finset ((i : ι) → α i))
    (F : Fin m → DecisionTree (Sigma α) ((i : ι) → α i))
    (O : Sigma α → Bool) :
    forestHits C F O = (Finset.univ.image fun j : Fin m => (F j).eval O) ∩ nullCodewords C O := by
  rfl

/-- Membership characterization for `forestHits`. -/
theorem mem_forestHits [DecidableEq ((i : ι) → α i)] {m : ℕ}
    {C : Finset ((i : ι) → α i)}
    {F : Fin m → DecisionTree (Sigma α) ((i : ι) → α i)}
    {O : Sigma α → Bool} {c : (i : ι) → α i} :
    c ∈ forestHits C F O ↔ (∃ j : Fin m, (F j).eval O = c) ∧ c ∈ nullCodewords C O := by
  simp [forestHits]

/-- A forest `F` of `m` trees *`k`-succeeds* on oracle `O` if its trees collectively output at
least `k` distinct elements of `C_O` (`HittingProof.tex:168-171`, Definition `def:k-succeeds`). -/
def ForestSucceeds [DecidableEq ((i : ι) → α i)] {m : ℕ}
    (C : Finset ((i : ι) → α i))
    (F : Fin m → DecisionTree (Sigma α) ((i : ι) → α i))
    (k : ℕ) (O : Sigma α → Bool) : Prop :=
  k ≤ (forestHits C F O).card

/-- Characterization of `ForestSucceeds`. -/
theorem forestSucceeds_iff [DecidableEq ((i : ι) → α i)] {m : ℕ}
    {C : Finset ((i : ι) → α i)}
    {F : Fin m → DecisionTree (Sigma α) ((i : ι) → α i)}
    {k : ℕ} {O : Sigma α → Bool} :
    ForestSucceeds C F k O ↔ k ≤ (forestHits C F O).card :=
  Iff.rfl

/-- Decidability of `ForestSucceeds`. -/
instance instDecidableForestSucceeds [DecidableEq ((i : ι) → α i)] {m : ℕ}
    (C : Finset ((i : ι) → α i))
    (F : Fin m → DecisionTree (Sigma α) ((i : ι) → α i))
    (k : ℕ) (O : Sigma α → Bool) :
    Decidable (ForestSucceeds C F k O) :=
  decidable_of_iff (k ≤ (forestHits C F O).card) forestSucceeds_iff.symm

/-- `ForestSucceeds` is antitone in the threshold `k`. -/
theorem ForestSucceeds.of_le [DecidableEq ((i : ι) → α i)] {m : ℕ}
    {C : Finset ((i : ι) → α i)}
    {F : Fin m → DecisionTree (Sigma α) ((i : ι) → α i)}
    {k₁ k₂ : ℕ} {O : Sigma α → Bool} (hk : k₁ ≤ k₂)
    (h : ForestSucceeds C F k₂ O) : ForestSucceeds C F k₁ O :=
  hk.trans h

/-- The union of symbols queried by the first `i` trees of a sequence `F` on oracle `O`. -/
def prefixQueries [DecidableEq (Sigma α)] {r : ℕ}
    (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i))
    (i : ℕ) (O : Sigma α → Bool) : Finset (Sigma α) :=
  (Finset.univ.filter fun j : Fin r => (j : ℕ) < i).biUnion fun j => (F j).queries O

omit [Fintype ι] in
/-- Explicit formula for `prefixQueries`. -/
theorem prefixQueries_eq [DecidableEq (Sigma α)] {r : ℕ}
    (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i))
    (i : ℕ) (O : Sigma α → Bool) :
    prefixQueries F i O =
      (Finset.univ.filter fun j : Fin r => (j : ℕ) < i).biUnion fun j => (F j).queries O := by
  rfl

omit [Fintype ι] in
/-- Membership characterization for `prefixQueries`. -/
theorem mem_prefixQueries [DecidableEq (Sigma α)] {r : ℕ}
    {F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i)}
    {i : ℕ} {O : Sigma α → Bool} {x : Sigma α} :
    x ∈ prefixQueries F i O ↔ ∃ j : Fin r, (j : ℕ) < i ∧ x ∈ (F j).queries O := by
  simp [prefixQueries]

omit [Fintype ι] in
/-- Each prefix query set of depth-`q` trees has size at most `i * q`. -/
theorem card_prefixQueries_le [DecidableEq (Sigma α)] {r q : ℕ}
    (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i))
    (hdepth : ∀ j, (F j).depth ≤ q) (i : ℕ) (O : Sigma α → Bool) :
    (prefixQueries F i O).card ≤ i * q := by
  calc (prefixQueries F i O).card
      ≤ ∑ j ∈ Finset.univ.filter fun j : Fin r => (j : ℕ) < i, ((F j).queries O).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.univ.filter fun j : Fin r => (j : ℕ) < i, q :=
        Finset.sum_le_sum fun j _ => (DecisionTree.card_queries_le_depth _ _).trans (hdepth j)
    _ = (Finset.univ.filter fun j : Fin r => (j : ℕ) < i).card * q := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ i * q := by
        gcongr
        have hsub : (Finset.univ.filter fun j : Fin r => (j : ℕ) < i).image Fin.val ⊆
            Finset.range i := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]
          exact (Finset.mem_filter.mp hj).2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hcard
        exact hcard

/-- A sequence of `r` trees `F` is *`t`-well-spread* on oracle `O` if for every step `i`,
the output `(F i).eval O` has strictly fewer than `t` coordinates queried by the previous trees
`F 0, ..., F (i - 1)` (`HittingProof.tex:335-341`, Definition `def:well-spread`). -/
def IsWellSpread [DecidableEq (Sigma α)] {r : ℕ}
    (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i))
    (t : ℕ) (O : Sigma α → Bool) : Prop :=
  ∀ i : Fin r, queriedCoordCount ((F i).eval O) (prefixQueries F i.val O) < t

/-- Characterization of `IsWellSpread`. -/
theorem isWellSpread_iff [DecidableEq (Sigma α)] {r : ℕ}
    {F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i)}
    {t : ℕ} {O : Sigma α → Bool} :
    IsWellSpread F t O ↔
      ∀ i : Fin r, queriedCoordCount ((F i).eval O) (prefixQueries F i.val O) < t :=
  Iff.rfl

/-- Decidability of `IsWellSpread`. -/
instance instDecidableIsWellSpread [DecidableEq (Sigma α)] {r : ℕ}
    (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i))
    (t : ℕ) (O : Sigma α → Bool) :
    Decidable (IsWellSpread F t O) :=
  decidable_of_iff
    (∀ i : Fin r, queriedCoordCount ((F i).eval O) (prefixQueries F i.val O) < t)
    isWellSpread_iff.symm

end TreesAndForests

/-! ### Exact uniform probability and conditional probability over finite oracles -/

section OracleProb

variable {Ω : Type*} [Fintype Ω]

/-- Exact uniform probability of an event `E` over a finite sample space `Ω`. -/
noncomputable def unifProb (E : Ω → Prop) [DecidablePred E] : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Explicit formula for `unifProb`. -/
theorem unifProb_eq (E : Ω → Prop) [DecidablePred E] :
    unifProb E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rfl

/-- `unifProb` depends only on the extensional predicate (independent of `DecidablePred`). -/
theorem unifProb_congr {E₁ E₂ : Ω → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ ω, E₁ ω ↔ E₂ ω) : unifProb E₁ = unifProb E₂ := by
  unfold unifProb
  have heq : Finset.univ.filter E₁ = Finset.univ.filter E₂ := by
    ext ω
    simp [h ω]
  rw [heq]

/-- Exact conditional probability `Pr[E | F]` under the uniform distribution on `Ω`.
Returns `0` when `F` has zero probability. -/
noncomputable def unifCondProb (E F : Ω → Prop) [DecidablePred E] [DecidablePred F] : ℝ :=
  ((Finset.univ.filter fun ω => E ω ∧ F ω).card : ℝ) / ((Finset.univ.filter F).card : ℝ)

/-- Explicit formula for `unifCondProb`. -/
theorem unifCondProb_eq (E F : Ω → Prop) [DecidablePred E] [DecidablePred F] :
    unifCondProb E F =
      ((Finset.univ.filter fun ω => E ω ∧ F ω).card : ℝ) / ((Finset.univ.filter F).card : ℝ) := by
  rfl

/-- `unifCondProb` depends only on the extensional predicates (independent of `DecidablePred`). -/
theorem unifCondProb_congr {E₁ E₂ F₁ F₂ : Ω → Prop}
    [DecidablePred E₁] [DecidablePred E₂] [DecidablePred F₁] [DecidablePred F₂]
    (hE : ∀ ω, E₁ ω ↔ E₂ ω) (hF : ∀ ω, F₁ ω ↔ F₂ ω) :
    unifCondProb E₁ F₁ = unifCondProb E₂ F₂ := by
  unfold unifCondProb
  have h1 : (Finset.univ.filter fun ω => E₁ ω ∧ F₁ ω) =
      (Finset.univ.filter fun ω => E₂ ω ∧ F₂ ω) := by
    ext ω
    simp [hE ω, hF ω]
  have h2 : Finset.univ.filter F₁ = Finset.univ.filter F₂ := by
    ext ω
    simp [hF ω]
  rw [h1, h2]

theorem unifProb_nonneg (E : Ω → Prop) [DecidablePred E] : 0 ≤ unifProb E := by
  unfold unifProb
  positivity

theorem unifProb_le_one (E : Ω → Prop) [DecidablePred E] : unifProb E ≤ 1 := by
  unfold unifProb
  by_cases h0 : Fintype.card Ω = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

theorem unifProb_mono {E₁ E₂ : Ω → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ ω, E₁ ω → E₂ ω) : unifProb E₁ ≤ unifProb E₂ := by
  unfold unifProb
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _)
  intro ω hω
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h ω (Finset.mem_filter.mp hω).2⟩

theorem unifCondProb_nonneg (E F : Ω → Prop) [DecidablePred E] [DecidablePred F] :
    0 ≤ unifCondProb E F := by
  unfold unifCondProb
  positivity

theorem unifProb_and_eq_mul_cond (E F : Ω → Prop) [DecidablePred E] [DecidablePred F] :
    unifProb (fun ω => E ω ∧ F ω) = unifProb F * unifCondProb E F := by
  unfold unifProb unifCondProb
  by_cases hF : (Finset.univ.filter F).card = 0
  · have hEF : (Finset.univ.filter fun ω => E ω ∧ F ω).card = 0 := by
      have hsub : Finset.univ.filter (fun ω => E ω ∧ F ω) ⊆ Finset.univ.filter F := by
        intro ω hω
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (Finset.mem_filter.mp hω).2.2⟩
      exact Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub).trans_eq hF)
    simp [hF, hEF]
  · have hF' : ((Finset.univ.filter F).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF
    field_simp [hF']

/-- Partial-oracle consistency event: `O` agrees with `O_S` on every symbol in `S`. -/
@[expose] def ConsistentWith {κ : Type*} (S : Finset κ) (O_S : S → Bool) (O : κ → Bool) : Prop :=
  ∀ x : S, O x.1 = O_S x

/-- Decidability of partial-oracle consistency on a finite set `S`. -/
instance instDecidablePredConsistentWith {κ : Type*} (S : Finset κ) (O_S : S → Bool) :
    DecidablePred (ConsistentWith S O_S) :=
  fun O => @Fintype.decidableForallFintype S (fun x => O x.1 = O_S x)
    (fun x => inferInstanceAs (Decidable (O x.1 = O_S x)))
    (Finset.fintypeCoeSort S)

/-- Exact count of oracles `O : κ → Bool` consistent with a fixed assignment on `S`. -/
theorem card_consistentWith {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset κ) (O_S : S → Bool) :
    (Finset.univ.filter (ConsistentWith S O_S)).card = 2 ^ (Fintype.card κ - S.card) := by
  let e : {O : κ → Bool // ConsistentWith S O_S O} ≃ ({x : κ // x ∉ S} → Bool) :=
    { toFun := fun ⟨O, _⟩ x => O x.1
      invFun := fun f =>
        ⟨fun x => if hx : x ∈ S then O_S ⟨x, hx⟩ else f ⟨x, hx⟩, fun ⟨x, hx⟩ => by simp [hx]⟩
      left_inv := fun ⟨O, hO⟩ => by
        ext x
        by_cases hx : x ∈ S
        · simp [hx, hO ⟨x, hx⟩]
        · simp [hx]
      right_inv := fun f => by
        ext ⟨x, hx⟩
        simp [hx] }
  have h1 : (Finset.univ.filter (ConsistentWith S O_S)).card =
      Fintype.card {O : κ → Bool // ConsistentWith S O_S O} :=
    (Fintype.card_subtype (ConsistentWith S O_S)).symm
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- Exact probability that a uniform oracle agrees with `O_S` on `S`. -/
theorem unifProb_consistentWith {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset κ) (O_S : S → Bool) :
    unifProb (ConsistentWith S O_S) = (2 : ℝ)⁻¹ ^ S.card := by
  unfold unifProb
  rw [card_consistentWith, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat]
  have hle : S.card ≤ Fintype.card κ := Finset.card_le_univ S
  have hpow : (2 : ℝ) ^ Fintype.card κ =
      (2 : ℝ) ^ (Fintype.card κ - S.card) * (2 : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, inv_pow, ← one_div]
  have hne : (2 : ℝ) ^ (Fintype.card κ - S.card) ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  field_simp [hne, hne2]

end OracleProb

end Papers.arxiv_2510_03645
