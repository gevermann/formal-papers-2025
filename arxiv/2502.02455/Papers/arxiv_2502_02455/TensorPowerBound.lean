module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "A note on Ordered
   Ruzsa-Szemer\'edi graphs", arXiv:2502.02455 (v1), https://arxiv.org/abs/2502.02455. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2502_02455.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sliced Tensor-Power Construction and Lemma 2.1 (`\label{aux}`)

Formalization of the literal undirected sliced tensor-power graph $H_s$ and Lemma 2.1
($\mathrm{RS}(n^k, r^k) \ge \mathrm{ORS}(n, r)^{k-1} / k$) from Section 2 of Kevin Pratt,
*"A note on Ordered Ruzsa-Szemerédi graphs"* (`arXiv:2502.02455v1`), under standard Lean axioms.

## Main declarations

- **Matching index map $f(u, v)$ (`ors.tex` line 131)**:
  - `edgeIndex`, `mem_edgeIndex`, `edgeIndex_eq_of_mem`.
- **Undirected product matchings $M_a$ and sliced tensor-power graph $H_s$ (`ors.tex` 133–140)**:
  - `allOrientedPairs`, `tensorOrderedPairs`, `tensorMatching`, `card_tensorMatching`
    (proving the exact undirected edge count $|M_a| = 2^{k-1} r^k$).
  - `sliceTuples`, `slicedTensorGraph`, `slicedTensorGraph_adj_iff_edgeIndex`,
    `edgeSet_slicedTensorGraph`, `isRSGraph_slicedTensorGraph`,
    `exists_isRSGraph_fin_pow_sliceTuples`.
- **Counterexample to literal undirected $|M_a| = r^k$ (`ors.tex` line 137) and witness**:
  - `card_tensorMatching_ne_pow`, `tensorMatching_sepGraph_card_eq_eight_ne_four`,
    `isRSGraph_slicedTensorGraph_sepGraph`.
- **Pigeonhole slice bound and Lemma 2.1 (`\label{aux}`, `ors.tex` lines 127–142)**:
  - `sum_card_sliceTuples`, `exists_sliceTuples_mul_card_ge`.
  - Strengthened form: `mul_rs_pow_two_pow_ge_ors_pow`, `rs_pow_two_pow_ge_ors_pow_div`.
  - Exact Lemma 2.1: `mul_rs_pow_ge_ors_pow`, `rs_pow_ge_ors_pow_div_nat`,
    `rs_pow_ge_ors_pow_div`, `mul_rs_pow_ge_ors_pow_of_two_le`,
    `rs_pow_ge_ors_pow_div_of_two_le`.

## Source correspondence

- Section 2, Lemma 2.1 (`\label{aux}`, `ors.tex` lines 127–142):
  `edgeIndex`, `tensorMatching`, `slicedTensorGraph`, `isRSGraph_slicedTensorGraph`,
  `exists_sliceTuples_mul_card_ge`, `mul_rs_pow_two_pow_ge_ors_pow`,
  `mul_rs_pow_ge_ors_pow`, `rs_pow_ge_ors_pow_div`.
-/

public section

namespace Papers.arxiv_2502_02455

open SimpleGraph
open scoped BigOperators

/-! ### 1. Matching Index Map $f(u, v)$ and Product Matchings $M_a$ -/

section TensorMatchings

variable {V : Type*}

private lemma exists_eq_mk_of_mem_sym2 {e : Sym2 V} {u : V} (hu : u ∈ e) :
    ∃ v : V, e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨a, Sym2.eq_swap⟩

/-- Given an `(r, t)`-`ORS` decomposition `M` of `G` and an edge `e ∈ G.edgeSet`, `edgeIndex hM he`
is the unique index `f(e) : Fin t` of the matching `M (f(e))` containing `e` (`ors.tex` 131). -/
noncomputable def edgeIndex {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)}
    (hM : IsORSDecomposition G r t M) {e : Sym2 V} (he : e ∈ G.edgeSet) : Fin t :=
  Classical.choose (Set.mem_iUnion.mp (hM.edgeSet_eq ▸ he))

/-- Every edge `e ∈ G.edgeSet` belongs to the matching `M (edgeIndex hM he)`. -/
theorem mem_edgeIndex {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)}
    (hM : IsORSDecomposition G r t M) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∈ M (edgeIndex hM he) :=
  Classical.choose_spec (Set.mem_iUnion.mp (hM.edgeSet_eq ▸ he))

/-- Uniqueness of `edgeIndex`: if `e ∈ M i`, then `edgeIndex hM he = i`. -/
theorem edgeIndex_eq_of_mem {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)}
    (hM : IsORSDecomposition G r t M) {e : Sym2 V} (he : e ∈ G.edgeSet)
    {i : Fin t} (hi : e ∈ M i) :
    edgeIndex hM he = i := by
  by_contra hne
  exact Finset.disjoint_left.mp (hM.pairwise_disjoint hne) (mem_edgeIndex hM he) hi

/-- The finset of all ordered vertex pairs `(u, v) : V × V` whose unordered pair `s(u, v)` belongs
to `K : Finset (Sym2 V)`. -/
noncomputable def allOrientedPairs [Fintype V] (K : Finset (Sym2 V)) : Finset (V × V) := by
  classical exact Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) ∈ K

/-- Definitional expansion of `allOrientedPairs`. -/
lemma allOrientedPairs_def [Fintype V] (K : Finset (Sym2 V)) :
    allOrientedPairs K =
      let := Classical.decEq V
      Finset.univ.filter (fun p : V × V ↦ s(p.1, p.2) ∈ K) := by
  classical rfl

/-- Membership characterization for `allOrientedPairs`. -/
@[simp, grind =]
theorem mem_allOrientedPairs [Fintype V] {K : Finset (Sym2 V)} {p : V × V} :
    p ∈ allOrientedPairs K ↔ s(p.1, p.2) ∈ K := by
  classical simp [allOrientedPairs]

/-- If `K` contains no diagonal self-loops, every edge `s(u, v) ∈ K` has exactly `2` ordered
orientations `(u, v)` and `(v, u)`, so `(allOrientedPairs K).card = 2 * K.card`. -/
theorem card_allOrientedPairs_of_not_isDiag [Fintype V] {K : Finset (Sym2 V)}
    (hK : ∀ e ∈ K, ¬ e.IsDiag) :
    (allOrientedPairs K).card = 2 * K.card := by
  classical
  have hfib :=
    Finset.card_eq_sum_card_fiberwise
      (f := fun p : V × V ↦ s(p.1, p.2))
      (s := allOrientedPairs K)
      (t := K)
      (fun p hp ↦ mem_allOrientedPairs.mp hp)
  rw [hfib]
  have htwo : ∀ e ∈ K, ({p ∈ allOrientedPairs K | s(p.1, p.2) = e}).card = 2 := by
    intro e he
    have hnd : ¬ e.IsDiag := hK e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
      have hset :
          {p ∈ allOrientedPairs K | s(p.1, p.2) = s(u, v)} =
            ({(u, v), (v, u)} : Finset (V × V)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, mem_allOrientedPairs, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨by rwa [Sym2.eq_swap], Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro hEq
      exact huv (congrArg Prod.fst hEq)
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- In an `(r, t)`-`ORS` decomposition `M`, each `allOrientedPairs (M i)` has cardinality
`2 * r`. -/
theorem IsORSDecomposition.card_allOrientedPairs [Fintype V] {r t : ℕ} {G : SimpleGraph V}
    {M : Fin t → Finset (Sym2 V)} (hM : IsORSDecomposition G r t M) (i : Fin t) :
    (allOrientedPairs (M i)).card = 2 * r := by
  rw [card_allOrientedPairs_of_not_isDiag, hM.card_eq i]
  intro e he
  exact G.not_isDiag_of_mem_edgeSet ((hM.isMatchingSet i).1 he)

/-- For an index tuple `a : Fin k → Fin t`, `tensorOrderedPairs M a` is the Cartesian product finset
of `allOrientedPairs (M (a i))` over `i : Fin k`. -/
noncomputable def tensorOrderedPairs [Fintype V] {t k : ℕ} (M : Fin t → Finset (Sym2 V))
    (a : Fin k → Fin t) : Finset (Fin k → V × V) :=
  Fintype.piFinset fun i : Fin k ↦ allOrientedPairs (M (a i))

/-- Membership characterization for `tensorOrderedPairs`. -/
@[simp, grind =]
theorem mem_tensorOrderedPairs [Fintype V] {t k : ℕ} {M : Fin t → Finset (Sym2 V)}
    {a : Fin k → Fin t} {p : Fin k → V × V} :
    p ∈ tensorOrderedPairs M a ↔ ∀ i : Fin k, s((p i).1, (p i).2) ∈ M (a i) := by
  simp [tensorOrderedPairs]

/-- In an `(r, t)`-`ORS` decomposition `M`, `tensorOrderedPairs M a` has cardinality
`(2 * r) ^ k`. -/
theorem IsORSDecomposition.card_tensorOrderedPairs [Fintype V] {r t k : ℕ} {G : SimpleGraph V}
    {M : Fin t → Finset (Sym2 V)} (hM : IsORSDecomposition G r t M) (a : Fin k → Fin t) :
    (tensorOrderedPairs M a).card = (2 * r) ^ k := by
  simp [tensorOrderedPairs, hM.card_allOrientedPairs]

/-- The literal undirected product matching $M_a$ on `Fin k → V` associated to an index tuple
`a : Fin k → Fin t`, consisting of all unordered pairs `s(U, V)` with `s(U i, V i) ∈ M (a i)`
for every coordinate `i : Fin k` (`ors.tex` line 137). -/
noncomputable def tensorMatching [Fintype V] {t k : ℕ} (M : Fin t → Finset (Sym2 V))
    (a : Fin k → Fin t) : Finset (Sym2 (Fin k → V)) := by
  classical
  exact (tensorOrderedPairs M a).image fun p ↦ s((fun i ↦ (p i).1), (fun i ↦ (p i).2))

/-- Membership characterization for `tensorMatching` on an explicit unordered pair `s(U, V)`. -/
@[simp, grind =]
theorem mk_mem_tensorMatching [Fintype V] {t k : ℕ} {M : Fin t → Finset (Sym2 V)}
    {a : Fin k → Fin t} {U W : Fin k → V} :
    s(U, W) ∈ tensorMatching M a ↔ ∀ i : Fin k, s(U i, W i) ∈ M (a i) := by
  classical
  simp only [tensorMatching, Finset.mem_image, mem_tensorOrderedPairs]
  constructor
  · rintro ⟨p, hp, hEq⟩ i
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp i
    · rw [Sym2.eq_swap]; exact hp i
  · intro h
    exact ⟨fun i ↦ (U i, W i), h, rfl⟩

/-- When `0 < k` and `M` is an `ORS` decomposition, no edge in `tensorMatching M a` is diagonal. -/
theorem IsORSDecomposition.not_isDiag_of_mem_tensorMatching [Fintype V] {r t k : ℕ}
    {G : SimpleGraph V} {M : Fin t → Finset (Sym2 V)} (hM : IsORSDecomposition G r t M)
    (hk : 0 < k) {a : Fin k → Fin t} {e : Sym2 (Fin k → V)} (he : e ∈ tensorMatching M a) :
    ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ U W =>
    rw [Sym2.mk_isDiag_iff]
    intro hEq
    have h0 : s(U ⟨0, hk⟩, W ⟨0, hk⟩) ∈ M (a ⟨0, hk⟩) :=
      mk_mem_tensorMatching.mp he ⟨0, hk⟩
    have hne : U ⟨0, hk⟩ ≠ W ⟨0, hk⟩ :=
      ((hM.isMatchingSet (a ⟨0, hk⟩)).1 h0 : G.Adj _ _).ne
    exact hne (congrFun hEq ⟨0, hk⟩)

/-- Exact undirected cardinality of the literal product matching $M_a$: when `0 < k` and `M` is an
`(r, t)`-`ORS` decomposition, `(tensorMatching M a).card = 2 ^ (k - 1) * r ^ k`. -/
theorem card_tensorMatching [Fintype V] {r t k : ℕ} {G : SimpleGraph V}
    {M : Fin t → Finset (Sym2 V)} (hM : IsORSDecomposition G r t M) (hk : 0 < k)
    (a : Fin k → Fin t) :
    (tensorMatching M a).card = 2 ^ (k - 1) * r ^ k := by
  classical
  let π : (Fin k → V × V) → Sym2 (Fin k → V) :=
    fun p ↦ s((fun i ↦ (p i).1), (fun i ↦ (p i).2))
  have hfib :=
    Finset.card_eq_sum_card_fiberwise
      (f := π)
      (s := tensorOrderedPairs M a)
      (t := tensorMatching M a)
      (fun p hp ↦ Finset.mem_image_of_mem π hp)
  have htwo : ∀ e ∈ tensorMatching M a,
      ({p ∈ tensorOrderedPairs M a | π p = e}).card = 2 := by
    intro e he
    have hnd : ¬ e.IsDiag := hM.not_isDiag_of_mem_tensorMatching hk he
    induction e using Sym2.ind with
    | _ U W =>
      have hUW : U ≠ W := Sym2.mk_isDiag_iff.not.mp hnd
      have hcoord : ∀ i : Fin k, s(U i, W i) ∈ M (a i) := mk_mem_tensorMatching.mp he
      let p₁ : Fin k → V × V := fun i ↦ (U i, W i)
      let p₂ : Fin k → V × V := fun i ↦ (W i, U i)
      have hp_ne : p₁ ≠ p₂ := fun hEq ↦ hUW (funext fun i ↦ congrArg Prod.fst (congrFun hEq i))
      have hset : {p ∈ tensorOrderedPairs M a | π p = s(U, W)} = ({p₁, p₂} : Finset _) := by
        ext p
        simp only [Finset.mem_filter, mem_tensorOrderedPairs, Finset.mem_insert,
          Finset.mem_singleton, π, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact Or.inl (funext fun i ↦ Prod.ext (congrFun h1 i) (congrFun h2 i))
          · exact Or.inr (funext fun i ↦ Prod.ext (congrFun h1 i) (congrFun h2 i))
        · rintro (rfl | rfl)
          · exact ⟨hcoord, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨fun i ↦ by rw [Sym2.eq_swap]; exact hcoord i, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair hp_ne]
  have hmul : (tensorOrderedPairs M a).card = 2 * (tensorMatching M a).card := by
    rw [hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hpow : (2 * r) ^ k = 2 * (2 ^ (k - 1) * r ^ k) := by
    rw [mul_pow, ← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
  rw [hM.card_tensorOrderedPairs a, hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul.symm

/-- For every `0 < r` and `2 ≤ k`, the literal undirected product matching `tensorMatching M a`
has cardinality `2 ^ (k - 1) * r ^ k ≠ r ^ k`, refuting the literal claim $|M_a| = r^k$ at
`ors.tex:137` (`arXiv:2502.02455v1`). -/
theorem card_tensorMatching_ne_pow [Fintype V] {r t k : ℕ} {G : SimpleGraph V}
    {M : Fin t → Finset (Sym2 V)} (hM : IsORSDecomposition G r t M)
    (hr : 0 < r) (hk : 2 ≤ k) (a : Fin k → Fin t) :
    (tensorMatching M a).card ≠ r ^ k := by
  rw [card_tensorMatching hM (by omega) a]
  have hrk : 0 < r ^ k := Nat.pow_pos hr
  have h2 : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  intro hEq
  have hgt : r ^ k < 2 ^ (k - 1) * r ^ k := by nlinarith
  exact hgt.ne' hEq

/-- Concrete non-degenerate counterexample to the literal cardinality claim $|M_a| = r^k$ at
`ors.tex:137` (`arXiv:2502.02455v1`): on the `(2, 2)`-`ORS` graph `sepGraph` on `Fin 6` with
`k = 2` and `a = (0, 0)`, `tensorMatching sepMatching a` has `8` edges rather than `2 ^ 2 = 4`. -/
theorem tensorMatching_sepGraph_card_eq_eight_ne_four :
    IsORSDecomposition sepGraph 2 2 sepMatching ∧
      (tensorMatching sepMatching (fun _ : Fin 2 ↦ (0 : Fin 2))).card = 8 ∧
      (tensorMatching sepMatching (fun _ : Fin 2 ↦ (0 : Fin 2))).card ≠ 2 ^ 2 := by
  have hcard := card_tensorMatching isORSDecomposition_sepGraph (by decide : 0 < 2)
    (fun _ : Fin 2 ↦ (0 : Fin 2))
  exact ⟨isORSDecomposition_sepGraph, by simpa using hcard, by omega⟩

/-- If `U ∈ matchingVerts (tensorMatching M a)`, then `U i ∈ matchingVerts (M (a i))` for every
coordinate `i : Fin k`. -/
theorem mem_matchingVerts_coord_of_mem_matchingVerts_tensorMatching [Fintype V] {t k : ℕ}
    {M : Fin t → Finset (Sym2 V)} {a : Fin k → Fin t} {U : Fin k → V}
    (hU : U ∈ matchingVerts (tensorMatching M a : Set (Sym2 (Fin k → V)))) (i : Fin k) :
    U i ∈ matchingVerts (M (a i) : Set (Sym2 V)) := by
  rcases mem_matchingVerts.mp hU with ⟨e, he, hUe⟩
  obtain ⟨W, rfl⟩ := exists_eq_mk_of_mem_sym2 hUe
  exact mem_matchingVerts.mpr
    ⟨s(U i, W i), mk_mem_tensorMatching.mp (Finset.mem_coe.mp he) i, Sym2.mem_mk_left _ _⟩

/-- In an `ORS` decomposition `M`, the product matchings `tensorMatching M a` and
`tensorMatching M b` are disjoint whenever `a ≠ b`. -/
theorem IsORSDecomposition.disjoint_tensorMatching [Fintype V] {r t k : ℕ} {G : SimpleGraph V}
    {M : Fin t → Finset (Sym2 V)} (hM : IsORSDecomposition G r t M)
    {a b : Fin k → Fin t} (hab : a ≠ b) :
    Disjoint (tensorMatching M a) (tensorMatching M b) := by
  rw [Finset.disjoint_left]
  intro e hea heb
  induction e using Sym2.ind with
  | _ U W =>
    refine hab (funext fun i ↦ ?_)
    by_contra hne
    exact Finset.disjoint_left.mp (hM.pairwise_disjoint hne)
      (mk_mem_tensorMatching.mp hea i) (mk_mem_tensorMatching.mp heb i)

/-- In an `ORS` decomposition `M`, distinct edges in `tensorMatching M a` share no vertices. -/
theorem IsORSDecomposition.not_mem_tensorMatching_of_ne [Fintype V] {r t k : ℕ}
    {G : SimpleGraph V} {M : Fin t → Finset (Sym2 V)} (hM : IsORSDecomposition G r t M)
    {a : Fin k → Fin t} {e₁ e₂ : Sym2 (Fin k → V)}
    (he₁ : e₁ ∈ tensorMatching M a) (he₂ : e₂ ∈ tensorMatching M a) (hne : e₁ ≠ e₂)
    {U : Fin k → V} (hU₁ : U ∈ e₁) (hU₂ : U ∈ e₂) :
    False := by
  obtain ⟨W₁, rfl⟩ := exists_eq_mk_of_mem_sym2 hU₁
  obtain ⟨W₂, rfl⟩ := exists_eq_mk_of_mem_sym2 hU₂
  have hW : W₁ = W₂ := by
    funext i
    have h₁ : s(U i, W₁ i) ∈ M (a i) := mk_mem_tensorMatching.mp he₁ i
    have h₂ : s(U i, W₂ i) ∈ M (a i) := mk_mem_tensorMatching.mp he₂ i
    have hEdge := hM.isMatchingSet (a i)
    have hPairEq : s(U i, W₁ i) = s(U i, W₂ i) :=
      eq_of_mem_of_mem_of_isMatchingSet hEdge h₁ h₂ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hAdj : G.Adj (U i) (W₁ i) := hEdge.1 h₁
    rcases Sym2.eq_iff.mp hPairEq with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact False.elim (hAdj.ne h.symm)
  exact hne (hW ▸ rfl)

end TensorMatchings

/-! ### 2. The Sliced Tensor-Power Graph $H_s$ and Lemma 2.1 (`\label{aux}`) -/

section SlicedTensorGraph

variable {V : Type*}

/-- The slice of index tuples `a : Fin k → Fin t` whose coordinate values sum to `s`:
`{a ∈ [t]^k | ∑ i, (a i).1 = s}`. -/
def sliceTuples (t k s : ℕ) : Finset (Fin k → Fin t) :=
  Finset.univ.filter fun a : Fin k → Fin t ↦ ∑ i : Fin k, (a i).1 = s

/-- Definitional expansion of `sliceTuples`. -/
lemma sliceTuples_def (t k s : ℕ) :
    sliceTuples t k s =
      Finset.univ.filter (fun a : Fin k → Fin t ↦ ∑ i : Fin k, (a i).1 = s) := by rfl

/-- Membership characterization for `sliceTuples`. -/
@[simp, grind =]
theorem mem_sliceTuples {t k s : ℕ} {a : Fin k → Fin t} :
    a ∈ sliceTuples t k s ↔ ∑ i : Fin k, (a i).1 = s := by
  simp [sliceTuples]

/-- The literal undirected sliced tensor-power graph $H_s$ on `Fin k → V` (`ors.tex` lines 133–135):
two distinct vertex tuples `U, W : Fin k → V` are adjacent if and only if there exists
`a : Fin k → Fin t` with `∑ i, (a i).1 = s` and `s(U i, W i) ∈ M (a i)` for all `i : Fin k`. -/
def slicedTensorGraph {t : ℕ} (M : Fin t → Finset (Sym2 V)) (k s : ℕ) :
    SimpleGraph (Fin k → V) where
  Adj U W :=
    U ≠ W ∧ ∃ a : Fin k → Fin t, (∑ i : Fin k, (a i).1 = s) ∧
      ∀ i : Fin k, s(U i, W i) ∈ M (a i)
  symm := ⟨fun _ _ ⟨hne, a, hsum, hmem⟩ ↦
    ⟨hne.symm, a, hsum, fun i ↦ by rw [Sym2.eq_swap]; exact hmem i⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Direct equivalence with the paper's `f(u_i, v_i)` definition (`ors.tex` lines 134–135):
for an `ORS` decomposition `M` of `G` and `0 < k`, `U` and `W` are adjacent in
`slicedTensorGraph M k s` if and only if `G.Adj (U i) (W i)` for all `i` and
`∑ i, (edgeIndex hM (G.mem_edgeSet.mpr (h i))).1 = s`. -/
theorem slicedTensorGraph_adj_iff_edgeIndex {r t k s : ℕ} {G : SimpleGraph V}
    {M : Fin t → Finset (Sym2 V)} (hM : IsORSDecomposition G r t M) (hk : 0 < k)
    {U W : Fin k → V} :
    (slicedTensorGraph M k s).Adj U W ↔
      ∃ h : ∀ i : Fin k, G.Adj (U i) (W i),
        ∑ i : Fin k, (edgeIndex hM (G.mem_edgeSet.mpr (h i))).1 = s := by
  constructor
  · rintro ⟨_, a, hsum, hmem⟩
    have hadj : ∀ i : Fin k, G.Adj (U i) (W i) := fun i ↦
      G.mem_edgeSet.mp ((hM.isMatchingSet (a i)).1 (hmem i))
    refine ⟨hadj, ?_⟩
    have hidx : ∀ i : Fin k, edgeIndex hM (G.mem_edgeSet.mpr (hadj i)) = a i := fun i ↦
      edgeIndex_eq_of_mem hM (G.mem_edgeSet.mpr (hadj i)) (hmem i)
    simpa [hidx] using hsum
  · rintro ⟨hadj, hsum⟩
    have hne : U ≠ W := fun hEq ↦ (hadj ⟨0, hk⟩).ne (congrFun hEq ⟨0, hk⟩)
    exact ⟨hne, fun i ↦ edgeIndex hM (G.mem_edgeSet.mpr (hadj i)), hsum,
      fun i ↦ mem_edgeIndex hM (G.mem_edgeSet.mpr (hadj i))⟩

/-- When `[Fintype V]` and `0 < k`, the edge set of `slicedTensorGraph M k s` is the exact union of
`tensorMatching M a` over all `a ∈ sliceTuples t k s`. -/
theorem edgeSet_slicedTensorGraph [Fintype V] {r t k s : ℕ} {G : SimpleGraph V}
    {M : Fin t → Finset (Sym2 V)} (hM : IsORSDecomposition G r t M) (hk : 0 < k) :
    (slicedTensorGraph M k s).edgeSet =
      ⋃ a ∈ sliceTuples t k s, (tensorMatching M a : Set (Sym2 (Fin k → V))) := by
  ext e
  induction e using Sym2.ind with
  | _ U W =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_iUnion, Finset.mem_coe, mem_sliceTuples,
      mk_mem_tensorMatching]
    constructor
    · rintro ⟨_, a, hsum, hmem⟩; exact ⟨a, hsum, hmem⟩
    · rintro ⟨a, hsum, hmem⟩
      have hne : U ≠ W := fun hEq ↦
        ((hM.isMatchingSet (a ⟨0, hk⟩)).1 (hmem ⟨0, hk⟩) : G.Adj _ _).ne
          (congrFun hEq ⟨0, hk⟩)
      exact ⟨hne, a, hsum, hmem⟩

/-- Key `ORS`-to-`RS` promotion property (`ors.tex` line 139): if `a, b ∈ sliceTuples t k s` and an
edge `e ∈ tensorMatching M b` has both endpoints in `matchingVerts (tensorMatching M a)`, then
`a = b`. -/
theorem IsORSDecomposition.eq_of_mem_tensorMatching_of_mem_sliceTuples [Fintype V] {r t k s : ℕ}
    {G : SimpleGraph V} {M : Fin t → Finset (Sym2 V)}
    (hM : IsORSDecomposition G r t M) {a b : Fin k → Fin t}
    (ha : a ∈ sliceTuples t k s) (hb : b ∈ sliceTuples t k s)
    {e : Sym2 (Fin k → V)} (he : e ∈ tensorMatching M b)
    (hall : ∀ U ∈ e, U ∈ matchingVerts (tensorMatching M a : Set (Sym2 (Fin k → V)))) :
    a = b := by
  induction e using Sym2.ind with
  | _ U W =>
    have hU : U ∈ matchingVerts (tensorMatching M a : Set (Sym2 (Fin k → V))) :=
      hall U (Sym2.mem_mk_left U W)
    have hW : W ∈ matchingVerts (tensorMatching M a : Set (Sym2 (Fin k → V))) :=
      hall W (Sym2.mem_mk_right U W)
    have hle : ∀ i : Fin k, (b i).1 ≤ (a i).1 := fun i ↦ by
      by_contra hnot
      have hlt : a i < b i := Nat.lt_of_not_ge hnot
      have he_coord : s(U i, W i) ∈ M (b i) := mk_mem_tensorMatching.mp he i
      refine hM.not_forall_mem_matchingVerts_of_lt hlt he_coord fun w hw ↦ ?_
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact mem_matchingVerts_coord_of_mem_matchingVerts_tensorMatching hU i
      · exact mem_matchingVerts_coord_of_mem_matchingVerts_tensorMatching hW i
    have hsum_eq : ∑ i : Fin k, (b i).1 = ∑ i : Fin k, (a i).1 := by
      rw [mem_sliceTuples.mp hb, mem_sliceTuples.mp ha]
    have hEq_coord : ∀ i : Fin k, (b i).1 = (a i).1 := fun i ↦
      (Finset.sum_eq_sum_iff_of_le (by intro j _; exact hle j)).mp hsum_eq i (Finset.mem_univ i)
    ext i
    exact (hEq_coord i).symm

/-- For any `(r, t)`-`ORS` decomposition `M` on a finite vertex type `V` and `0 < k`, the literal
undirected sliced tensor-power graph `slicedTensorGraph M k s` is a
`(2 ^ (k - 1) * r ^ k, (sliceTuples t k s).card)`-`RS` graph. -/
theorem isRSGraph_slicedTensorGraph [Finite V] {r t k : ℕ}
    {G : SimpleGraph V} {M : Fin t → Finset (Sym2 V)}
    (hM : IsORSDecomposition G r t M) (hk : 0 < k) (s : ℕ) :
    IsRSGraph (slicedTensorGraph M k s) (2 ^ (k - 1) * r ^ k) (sliceTuples t k s).card := by
  have : Fintype V := Fintype.ofFinite V
  let equiv := (sliceTuples t k s).equivFin
  let L : Fin (sliceTuples t k s).card → Finset (Sym2 (Fin k → V)) :=
    fun idx ↦ tensorMatching M (equiv.symm idx).1
  refine isRSGraph_iff.mpr ⟨L, isRSDecomposition_iff_forall_ne.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [edgeSet_slicedTensorGraph hM hk]
    ext e
    simp only [Set.mem_iUnion, Finset.mem_coe, L]
    constructor
    · rintro ⟨a, ha, he⟩
      exact ⟨equiv ⟨a, ha⟩, by simpa using he⟩
    · rintro ⟨idx, he⟩
      exact ⟨(equiv.symm idx).1, (equiv.symm idx).2, he⟩
  · intro i j hij
    exact hM.disjoint_tensorMatching fun hEq ↦
      hij (equiv.symm.injective (Subtype.ext hEq))
  · intro idx
    refine ⟨card_tensorMatching hM hk (equiv.symm idx).1, fun e he ↦ ?_,
      fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun U hU₁ hU₂ ↦
        hM.not_mem_tensorMatching_of_ne he₁ he₂ hne hU₁ hU₂⟩
    rw [edgeSet_slicedTensorGraph hM hk, Set.mem_iUnion]
    exact ⟨(equiv.symm idx).1, Set.mem_iUnion.mpr ⟨(equiv.symm idx).2, he⟩⟩
  · intro i j hij e he hall
    have hEq : (equiv.symm i).1 = (equiv.symm j).1 :=
      hM.eq_of_mem_tensorMatching_of_mem_sliceTuples
        (equiv.symm i).2 (equiv.symm j).2 he hall
    exact hij (equiv.symm.injective (Subtype.ext hEq))

/-- Transferring `slicedTensorGraph M k s` along `(Fin k → Fin n) ≃ Fin (n ^ k)` produces a
`(2 ^ (k - 1) * r ^ k, (sliceTuples t k s).card)`-`RS` graph on `Fin (n ^ k)`. -/
theorem exists_isRSGraph_fin_pow_sliceTuples {n r t k : ℕ}
    {G : SimpleGraph (Fin n)} {M : Fin t → Finset (Sym2 (Fin n))}
    (hM : IsORSDecomposition G r t M) (hk : 0 < k) (s : ℕ) :
    ∃ H : SimpleGraph (Fin (n ^ k)),
      IsRSGraph H (2 ^ (k - 1) * r ^ k) (sliceTuples t k s).card := by
  have hcard : Fintype.card (Fin k → Fin n) = Fintype.card (Fin (n ^ k)) := by simp
  let e : (Fin k → Fin n) ≃ Fin (n ^ k) := Fintype.equivOfCardEq hcard
  refine ⟨SimpleGraph.map e.toEmbedding (slicedTensorGraph M k s), ?_⟩
  exact (isRSGraph_slicedTensorGraph hM hk s).of_iso
    (SimpleGraph.Iso.map e (G := slicedTensorGraph M k s))

/-- Nontrivial witness exercising the tensor-power `ORS`-to-`RS` promotion on the non-`RS`
`(2, 2)`-`ORS` graph `sepGraph`: for `k = 2` and `s = 1`, `slicedTensorGraph sepMatching 2 1` is an
`(8, 2)`-`RS` graph on `Fin 2 → Fin 6`, giving `2 ≤ rs 36 8` and `2 ≤ rs 36 4`. -/
theorem isRSGraph_slicedTensorGraph_sepGraph :
    IsRSGraph (slicedTensorGraph sepMatching 2 1) 8 2 ∧ 2 ≤ rs 36 8 ∧ 2 ≤ rs 36 4 := by
  have hcard : (sliceTuples 2 2 1).card = 2 := by
    have hEq : sliceTuples 2 2 1 =
        ({fun i : Fin 2 ↦ if i = 0 then 0 else 1,
          fun i : Fin 2 ↦ if i = 0 then 1 else 0} : Finset (Fin 2 → Fin 2)) := by
      decide
    rw [hEq, Finset.card_pair]
    decide
  have hRS : IsRSGraph (slicedTensorGraph sepMatching 2 1) 8 2 := by
    simpa [hcard] using
      isRSGraph_slicedTensorGraph isORSDecomposition_sepGraph (by decide : 0 < 2) 1
  obtain ⟨H, hH⟩ := exists_isRSGraph_fin_pow_sliceTuples isORSDecomposition_sepGraph
    (by decide : 0 < 2) 1
  have hH' : IsRSGraph H 8 2 := by simpa [hcard] using hH
  have hrs8 : 2 ≤ rs 36 8 := le_rs_of_isRSGraph (by decide : 0 < 8) (by simpa using hH')
  have hrs4 : 2 ≤ rs 36 4 := hrs8.trans (rs_anti_right (by decide : 0 < 4) (by decide : 4 ≤ 8))
  exact ⟨hRS, hrs8, hrs4⟩

/-- If `0 < t` and `0 < k`, then for every tuple `a : Fin k → Fin t`, the coordinate sum
`∑ i, (a i).1` is strictly less than `k * t`. -/
theorem sum_fin_lt_mul {t k : ℕ} (ht : 0 < t) (hk : 0 < k) (a : Fin k → Fin t) :
    ∑ i : Fin k, (a i).1 < k * t := by
  have hle : ∑ i : Fin k, (a i).1 ≤ ∑ _ : Fin k, (t - 1) :=
    Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (a i).2
  have hconst : ∑ _ : Fin k, (t - 1) = k * (t - 1) := by simp
  have hlt : k * (t - 1) < k * t :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_lt ht Nat.one_pos) hk
  exact (hle.trans_eq hconst).trans_lt hlt

/-- When `0 < t` and `0 < k`, the slice cardinalities `(sliceTuples t k s).card` for
`s ∈ Finset.range (k * t)` sum to `t ^ k`. -/
theorem sum_card_sliceTuples {t k : ℕ} (ht : 0 < t) (hk : 0 < k) :
    ∑ s ∈ Finset.range (k * t), (sliceTuples t k s).card = t ^ k := by
  have hfib :=
    Finset.card_eq_sum_card_fiberwise
      (f := fun a : Fin k → Fin t ↦ ∑ i : Fin k, (a i).1)
      (s := (Finset.univ : Finset (Fin k → Fin t)))
      (t := Finset.range (k * t))
      (fun a _ ↦ Finset.mem_range.mpr (sum_fin_lt_mul ht hk a))
  simpa [sliceTuples] using hfib.symm

/-- Pigeonhole principle on the `k * t` slices: when `0 < t` and `0 < k`, there exists a slice sum
`s < k * t` such that `t ^ (k - 1) ≤ k * (sliceTuples t k s).card`. -/
theorem exists_sliceTuples_mul_card_ge {t k : ℕ} (ht : 0 < t) (hk : 0 < k) :
    ∃ s < k * t, t ^ (k - 1) ≤ k * (sliceTuples t k s).card := by
  by_contra! hlt
  have hne : (Finset.range (k * t)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.mul_pos hk ht).ne'
  have hsum_lt :
      ∑ s ∈ Finset.range (k * t), k * (sliceTuples t k s).card <
        ∑ _ ∈ Finset.range (k * t), t ^ (k - 1) :=
    Finset.sum_lt_sum_of_nonempty hne fun s hs ↦ hlt s (Finset.mem_range.mp hs)
  have hL :
      ∑ s ∈ Finset.range (k * t), k * (sliceTuples t k s).card = k * t ^ k := by
    rw [← Finset.mul_sum, sum_card_sliceTuples ht hk]
  have hR :
      ∑ _ ∈ Finset.range (k * t), t ^ (k - 1) = k * t ^ k := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_assoc,
      ← pow_succ', Nat.sub_add_cancel hk]
  exact (hsum_lt.trans_eq hR).ne hL

/-- Strengthened multiplicative tensor-power bound for the literal undirected sliced tensor-power
graph: for `0 < r`, `2 * r ≤ n`, and `0 < k`,
`ors n r ^ (k - 1) ≤ k * rs (n ^ k) (2 ^ (k - 1) * r ^ k)`. -/
theorem mul_rs_pow_two_pow_ge_ors_pow {n r k : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n) (hk : 0 < k) :
    ors n r ^ (k - 1) ≤ k * rs (n ^ k) (2 ^ (k - 1) * r ^ k) := by
  let t := ors n r
  have ht : 0 < t := one_le_ors_of_two_mul_le hr hn
  obtain ⟨G, hG⟩ := ors_spec n r
  rcases isORSGraph_iff.mp hG with ⟨M, hM⟩
  obtain ⟨s, _, hs⟩ := exists_sliceTuples_mul_card_ge ht hk
  obtain ⟨H, hH⟩ := exists_isRSGraph_fin_pow_sliceTuples hM hk s
  have hrk : 0 < 2 ^ (k - 1) * r ^ k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hr)
  have hle : (sliceTuples t k s).card ≤ rs (n ^ k) (2 ^ (k - 1) * r ^ k) :=
    le_rs_of_isRSGraph hrk hH
  exact hs.trans (Nat.mul_le_mul_left k hle)

/-- Strengthened real-division tensor-power bound: for `0 < r`, `2 * r ≤ n`, and `0 < k`,
`((ors n r : ℝ) ^ (k - 1)) / (k : ℝ) ≤ (rs (n ^ k) (2 ^ (k - 1) * r ^ k) : ℝ)`. -/
theorem rs_pow_two_pow_ge_ors_pow_div {n r k : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n) (hk : 0 < k) :
    ((ors n r : ℝ) ^ (k - 1)) / (k : ℝ) ≤ (rs (n ^ k) (2 ^ (k - 1) * r ^ k) : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hkR, mul_comm]
  exact_mod_cast mul_rs_pow_two_pow_ge_ors_pow hr hn hk

/-- Multiplicative tensor-power lower bound on `rs` in terms of `ors`: for `0 < r`, `2 * r ≤ n`,
and `0 < k`, `ors n r ^ (k - 1) ≤ k * rs (n ^ k) (r ^ k)`. -/
theorem mul_rs_pow_ge_ors_pow {n r k : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n) (hk : 0 < k) :
    ors n r ^ (k - 1) ≤ k * rs (n ^ k) (r ^ k) := by
  have h1 := mul_rs_pow_two_pow_ge_ors_pow hr hn hk
  have hrk : 0 < r ^ k := Nat.pow_pos hr
  have hle : r ^ k ≤ 2 ^ (k - 1) * r ^ k :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  exact h1.trans (Nat.mul_le_mul_left k (rs_anti_right hrk hle))

/-- Natural-division tensor-power lower bound on `rs` in terms of `ors`: for `0 < r`, `2 * r ≤ n`,
and `0 < k`, `ors n r ^ (k - 1) / k ≤ rs (n ^ k) (r ^ k)`. -/
theorem rs_pow_ge_ors_pow_div_nat {n r k : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n) (hk : 0 < k) :
    ors n r ^ (k - 1) / k ≤ rs (n ^ k) (r ^ k) := by
  rw [Nat.div_le_iff_le_mul_add_pred hk]
  have h := mul_rs_pow_ge_ors_pow hr hn hk
  omega

/-- Real-division tensor-power lower bound on `rs` in terms of `ors`: for `0 < r`, `2 * r ≤ n`,
and `0 < k`, `((ors n r : ℝ) ^ (k - 1)) / (k : ℝ) ≤ (rs (n ^ k) (r ^ k) : ℝ)`. -/
theorem rs_pow_ge_ors_pow_div {n r k : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n) (hk : 0 < k) :
    ((ors n r : ℝ) ^ (k - 1)) / (k : ℝ) ≤ (rs (n ^ k) (r ^ k) : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hkR, mul_comm]
  exact_mod_cast mul_rs_pow_ge_ors_pow hr hn hk

/-- Multiplicative tensor-power lower bound for `2 ≤ k` and arbitrary `n : ℕ` (when `n < 2 * r`,
`ors n r = 0` and `0 ^ (k - 1) = 0`). -/
theorem mul_rs_pow_ge_ors_pow_of_two_le {n r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k) :
    ors n r ^ (k - 1) ≤ k * rs (n ^ k) (r ^ k) := by
  by_cases hn : 2 * r ≤ n
  · exact mul_rs_pow_ge_ors_pow hr hn (by omega)
  · rw [ors_eq_zero_of_lt_two_mul (Nat.lt_of_not_ge hn), zero_pow (by omega)]
    exact Nat.zero_le _

/-- Real-division tensor-power lower bound for `2 ≤ k` and arbitrary `n : ℕ`:
`((ors n r : ℝ) ^ (k - 1)) / (k : ℝ) ≤ (rs (n ^ k) (r ^ k) : ℝ)`. -/
theorem rs_pow_ge_ors_pow_div_of_two_le {n r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k) :
    ((ors n r : ℝ) ^ (k - 1)) / (k : ℝ) ≤ (rs (n ^ k) (r ^ k) : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hkR, mul_comm]
  exact_mod_cast mul_rs_pow_ge_ors_pow_of_two_le hr hk

end SlicedTensorGraph

end Papers.arxiv_2502_02455
