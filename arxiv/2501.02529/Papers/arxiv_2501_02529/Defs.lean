module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shamik Ghosh, "Prime Multiple Missing Graphs", arXiv:2501.02529,
https://arxiv.org/abs/2501.02529 (published in Intelligent Computing, CompCom 2025, LNNS vol. 1423,
Springer, 2025, DOI: 10.1007/978-3-031-92602-0_11). Original paper copyright (c) 2025 Shamik Ghosh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Dist
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Odd-Even Graphs, Prime Multiple Missing Graphs, and Near Goldbach Graphs

Foundational definitions, structural lemmas, and open conjectures from Sections 1, 2, 3, and 7 of
Shamik Ghosh, *Prime Multiple Missing Graphs* (`arXiv:2501.02529`,
`PMMG_ArXive_new.tex`).

## Main declarations

* `Papers.arxiv_2501_02529.oddEvenGraph`, `Papers.arxiv_2501_02529.evenVertexSet`,
  `Papers.arxiv_2501_02529.nonnegEvenVertexSet`,
  `Papers.arxiv_2501_02529.evenVertexEquivFin`,
  `Papers.arxiv_2501_02529.nonnegEvenVertexEquivFin`:
  odd-even graphs and canonical finite vertex sets `{2, 4, ..., 2n}` and `{0, 2, 4, ..., 2n}`.
* `Papers.arxiv_2501_02529.isNonTrivialMultiple`, `Papers.arxiv_2501_02529.pmmgOddSet`,
  `Papers.arxiv_2501_02529.primeMultipleMissingGraph`,
  `Papers.arxiv_2501_02529.primeMultipleMissingGraph_adj_iff_mod4`:
  non-trivial multiples and the prime multiple missing graph `G(p, n)`.
* `Papers.arxiv_2501_02529.evenPartX`, `Papers.arxiv_2501_02529.evenPartY`,
  `Papers.arxiv_2501_02529.evenPartXEquivFin`, `Papers.arxiv_2501_02529.evenPartYEquivFin`,
  `Papers.arxiv_2501_02529.isBipartiteWith_oddEvenGraph`,
  `Papers.arxiv_2501_02529.isBipartiteWith_primeMultipleMissingGraph`,
  `Papers.arxiv_2501_02529.isBipartite_primeMultipleMissingGraph`:
  canonical bipartition `{x | x % 4 = 0} ⊔ {y | y % 4 = 2}` of odd-even graphs and `G(p, n)`.
* `Papers.arxiv_2501_02529.evenVertexSetIncl`,
  `Papers.arxiv_2501_02529.primeMultipleMissingGraphInducedEmb`,
  `Papers.arxiv_2501_02529.pmmgInterOddSet`, `Papers.arxiv_2501_02529.pmmgInter`,
  `Papers.arxiv_2501_02529.pmmgInter_eq_inf'`, `Papers.arxiv_2501_02529.pmmgInter_pair`,
  `Papers.arxiv_2501_02529.pmmgInterInducedEmb`,
  `Papers.arxiv_2501_02529.hasHamiltonianPath_of_isHamiltonian_succ`:
  induced subgraph monotonicity under `m ≤ n`, finite intersections of prime multiple missing
  graphs, and the vertex-deletion reduction from a Hamiltonian cycle in `G (n + 1)` to a
  Hamiltonian path in `G n`.
* `Papers.arxiv_2501_02529.goldbachOddSet`, `Papers.arxiv_2501_02529.nearGoldbachOddSet`,
  `Papers.arxiv_2501_02529.finiteGoldbachGraph`,
  `Papers.arxiv_2501_02529.nearGoldbachGraph`,
  `Papers.arxiv_2501_02529.nearGoldbachGraph_eq_pmmgInter`,
  `Papers.arxiv_2501_02529.nearGoldbachGraph_eq_inf'_primeMultipleMissingGraph`,
  `Papers.arxiv_2501_02529.nearGoldbachGraph_eq_pmmg_three`,
  `Papers.arxiv_2501_02529.nearGoldbachGraph_eq_pmmg_three_five`,
  `Papers.arxiv_2501_02529.nearGoldbachGraph_eq_pmmgInter_Icc`:
  finite Goldbach and near Goldbach graphs and their representation as finite intersections of
  prime multiple missing graphs.
* `Papers.arxiv_2501_02529.biadjMatrix`, `Papers.arxiv_2501_02529.IsPathMatrix`,
  `Papers.arxiv_2501_02529.isPathMatrix_iff`:
  biadjacency matrix and alternating path matrix characterization.
* `Papers.arxiv_2501_02529.ex318Path`, `Papers.arxiv_2501_02529.ex318Path_isPath`,
  `Papers.arxiv_2501_02529.ex318Path_support_val`, `Papers.arxiv_2501_02529.ex318_indepSet`,
  `Papers.arxiv_2501_02529.ex318_adj_eight`, `Papers.arxiv_2501_02529.ex318_adj_ten`:
  explicit path, independent set, and adjacencies in `G(3, 18)`.
* `Papers.arxiv_2501_02529.FiniteGoldbachDiamBoundedConjecture`,
  `Papers.arxiv_2501_02529.NearGoldbachDiamBoundedConjecture`:
  diameter boundedness conjectures for finite Goldbach and near Goldbach graphs.

## Source correspondence

* Section 1: `oddEvenGraph`, `nonnegEvenVertexSet`, `goldbachOddSet`, `finiteGoldbachGraph`.
* `\label{defgpn}`: `isNonTrivialMultiple`, `evenVertexSet`, `pmmgOddSet`,
  `primeMultipleMissingGraph`.
* `\label{rem1}`: `evenPartX`, `evenPartY`, `isBipartiteWith_oddEvenGraph`,
  `isBipartiteWith_primeMultipleMissingGraph`, `isBipartite_primeMultipleMissingGraph`.
* `\label{ex1:318}`: `ex318_pmmgOddSet_eq`, `ex318Path`, `ex318Path_isPath`,
  `ex318Path_support_val`, `ex318_indepSet`, `ex318_adj_eight`, `ex318_adj_ten`.
* `\label{thmgind}`: `evenVertexSetIncl`, `primeMultipleMissingGraphInducedEmb`,
  `pmmgInterInducedEmb`.
* `\label{propngb}` and line 273 remarks: `nearGoldbachOddSet`, `nearGoldbachGraph`,
  `nearGoldbachGraph_eq_pmmgInter`, `nearGoldbachGraph_eq_inf'_primeMultipleMissingGraph`,
  `nearGoldbachGraph_eq_pmmg_three`, `nearGoldbachGraph_eq_pmmg_three_five`,
  `nearGoldbachGraph_eq_pmmgInter_Icc`.
* Section 3 (biadjacency & path matrix): `biadjMatrix`, `IsPathMatrix`, `isPathMatrix_iff`.
* Section 7 (diameter conjecture): `FiniteGoldbachDiamBoundedConjecture`,
  `NearGoldbachDiamBoundedConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02529

open SimpleGraph

section OddEvenGraphs

/-- The odd-even graph on a set `A ⊆ ℕ` with respect to an odd set `O ⊆ ℕ`, in which distinct
vertices `a, b ∈ A` are adjacent if and only if `(a + b) / 2 ∈ O` and `|a - b| / 2 ∈ O`. -/
def oddEvenGraph (A O : Set ℕ) : SimpleGraph A where
  Adj a b := a ≠ b ∧ (a.1 + b.1) / 2 ∈ O ∧ Nat.dist a.1 b.1 / 2 ∈ O
  symm.symm _ _ h := by
    rw [ne_comm, add_comm, Nat.dist_comm]
    exact h
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `oddEvenGraph`. -/
theorem oddEvenGraph_def (A O : Set ℕ) :
    oddEvenGraph A O =
      { Adj := fun a b ↦ a ≠ b ∧ (a.1 + b.1) / 2 ∈ O ∧ Nat.dist a.1 b.1 / 2 ∈ O
        symm.symm := fun _ _ h ↦ by rw [ne_comm, add_comm, Nat.dist_comm]; exact h
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

/-- Adjacency characterization of `oddEvenGraph`. -/
@[simp, grind =]
theorem oddEvenGraph_adj (A O : Set ℕ) (a b : A) :
    (oddEvenGraph A O).Adj a b ↔
      a ≠ b ∧ (a.1 + b.1) / 2 ∈ O ∧ Nat.dist a.1 b.1 / 2 ∈ O :=
  Iff.rfl

/-- Decidable adjacency instance for `oddEvenGraph` when membership in `O` is
decidable. -/
instance instDecidableRelOddEvenGraph (A O : Set ℕ) [DecidablePred (· ∈ O)] :
    DecidableRel (oddEvenGraph A O).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Monotonicity of `oddEvenGraph` in the odd set `O`. -/
@[gcongr, mono]
theorem oddEvenGraph_mono {A O₁ O₂ : Set ℕ} (hO : O₁ ⊆ O₂) :
    oddEvenGraph A O₁ ≤ oddEvenGraph A O₂ :=
  fun _ _ h ↦ ⟨h.1, hO h.2.1, hO h.2.2⟩

/-- Intersecting the odd sets of two odd-even graphs on `A` corresponds to the graph infimum. -/
theorem oddEvenGraph_inter (A O₁ O₂ : Set ℕ) :
    oddEvenGraph A (O₁ ∩ O₂) = oddEvenGraph A O₁ ⊓ oddEvenGraph A O₂ := by
  ext a b
  simp only [oddEvenGraph_adj, inf_adj, Set.mem_inter_iff]
  tauto

/-- The canonical vertex set `{2, 4, ..., 2n}` of positive even integers at most `2 * n`. -/
def evenVertexSet (n : ℕ) : Set ℕ :=
  { x : ℕ | Even x ∧ 2 ≤ x ∧ x ≤ 2 * n }

/-- Definitional expansion of `evenVertexSet`. -/
theorem evenVertexSet_def (n : ℕ) :
    evenVertexSet n = { x : ℕ | Even x ∧ 2 ≤ x ∧ x ≤ 2 * n } :=
  rfl

/-- Membership characterization for `evenVertexSet`. -/
@[simp, grind =]
theorem mem_evenVertexSet_iff (n x : ℕ) :
    x ∈ evenVertexSet n ↔ Even x ∧ 2 ≤ x ∧ x ≤ 2 * n :=
  Iff.rfl

/-- Decidable membership predicate for `evenVertexSet`. -/
instance instDecidablePredMemEvenVertexSet (n : ℕ) : DecidablePred (· ∈ evenVertexSet n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Canonical bijection between `evenVertexSet n` and `Fin n`, matching `2 * (i.val + 1)` with
`i : Fin n`. -/
def evenVertexEquivFin (n : ℕ) : evenVertexSet n ≃ Fin n where
  toFun x := ⟨x.1 / 2 - 1, by
    have hx := x.2
    rw [mem_evenVertexSet_iff, Nat.even_iff] at hx
    omega⟩
  invFun i := ⟨2 * (i.val + 1), by
    rw [mem_evenVertexSet_iff]
    exact ⟨even_two_mul _, by omega, by omega⟩⟩
  left_inv x := by
    have hx := x.2
    rw [mem_evenVertexSet_iff, Nat.even_iff] at hx
    exact Subtype.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

/-- Forward evaluation of `evenVertexEquivFin`. -/
@[simp]
theorem evenVertexEquivFin_apply_val (n : ℕ) (x : evenVertexSet n) :
    (evenVertexEquivFin n x).val = x.1 / 2 - 1 :=
  rfl

/-- Inverse evaluation of `evenVertexEquivFin`. -/
@[simp]
theorem evenVertexEquivFin_symm_apply_val (n : ℕ) (i : Fin n) :
    ((evenVertexEquivFin n).symm i).1 = 2 * (i.val + 1) :=
  rfl

/-- `evenVertexSet n` is finite for every `n : ℕ`. -/
instance instFintypeEvenVertexSet (n : ℕ) : Fintype (evenVertexSet n) :=
  Fintype.ofEquiv (Fin n) (evenVertexEquivFin n).symm

/-- Cardinality of `evenVertexSet n` as a `Set.ncard`. -/
@[simp]
theorem ncard_evenVertexSet (n : ℕ) : (evenVertexSet n).ncard = n := by
  rw [← Set.fintypeCard_eq_ncard,
    (Fintype.card_congr (evenVertexEquivFin n)).trans (Fintype.card_fin n)]

/-- Cardinality of `evenVertexSet n`. -/
theorem card_evenVertexSet (n : ℕ) : Fintype.card (evenVertexSet n) = n :=
  (Fintype.card_congr (evenVertexEquivFin n)).trans (Fintype.card_fin n)

/-- The canonical vertex set `{0, 2, 4, ..., 2n}` of non-negative even integers at most
`2 * n`. -/
def nonnegEvenVertexSet (n : ℕ) : Set ℕ :=
  { x : ℕ | Even x ∧ x ≤ 2 * n }

/-- Definitional expansion of `nonnegEvenVertexSet`. -/
theorem nonnegEvenVertexSet_def (n : ℕ) :
    nonnegEvenVertexSet n = { x : ℕ | Even x ∧ x ≤ 2 * n } :=
  rfl

/-- Membership characterization for `nonnegEvenVertexSet`. -/
@[simp, grind =]
theorem mem_nonnegEvenVertexSet_iff (n x : ℕ) :
    x ∈ nonnegEvenVertexSet n ↔ Even x ∧ x ≤ 2 * n :=
  Iff.rfl

/-- Decidable membership predicate for `nonnegEvenVertexSet`. -/
instance instDecidablePredMemNonnegEvenVertexSet (n : ℕ) :
    DecidablePred (· ∈ nonnegEvenVertexSet n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Canonical bijection between `nonnegEvenVertexSet n` and `Fin (n + 1)`, matching `2 * i.val`
with `i : Fin (n + 1)`. -/
def nonnegEvenVertexEquivFin (n : ℕ) : nonnegEvenVertexSet n ≃ Fin (n + 1) where
  toFun x := ⟨x.1 / 2, by
    have hx := x.2
    rw [mem_nonnegEvenVertexSet_iff, Nat.even_iff] at hx
    omega⟩
  invFun i := ⟨2 * i.val, by
    rw [mem_nonnegEvenVertexSet_iff]
    exact ⟨even_two_mul _, by omega⟩⟩
  left_inv x := by
    have hx := x.2
    rw [mem_nonnegEvenVertexSet_iff, Nat.even_iff] at hx
    exact Subtype.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

/-- Forward evaluation of `nonnegEvenVertexEquivFin`. -/
@[simp]
theorem nonnegEvenVertexEquivFin_apply_val (n : ℕ) (x : nonnegEvenVertexSet n) :
    (nonnegEvenVertexEquivFin n x).val = x.1 / 2 :=
  rfl

/-- Inverse evaluation of `nonnegEvenVertexEquivFin`. -/
@[simp]
theorem nonnegEvenVertexEquivFin_symm_apply_val (n : ℕ) (i : Fin (n + 1)) :
    ((nonnegEvenVertexEquivFin n).symm i).1 = 2 * i.val :=
  rfl

/-- `nonnegEvenVertexSet n` is finite for every `n : ℕ`. -/
instance instFintypeNonnegEvenVertexSet (n : ℕ) : Fintype (nonnegEvenVertexSet n) :=
  Fintype.ofEquiv (Fin (n + 1)) (nonnegEvenVertexEquivFin n).symm

/-- Cardinality of `nonnegEvenVertexSet n` as a `Set.ncard`. -/
@[simp]
theorem ncard_nonnegEvenVertexSet (n : ℕ) : (nonnegEvenVertexSet n).ncard = n + 1 := by
  rw [← Set.fintypeCard_eq_ncard,
    (Fintype.card_congr (nonnegEvenVertexEquivFin n)).trans (Fintype.card_fin (n + 1))]

/-- Cardinality of `nonnegEvenVertexSet n`. -/
theorem card_nonnegEvenVertexSet (n : ℕ) : Fintype.card (nonnegEvenVertexSet n) = n + 1 :=
  (Fintype.card_congr (nonnegEvenVertexEquivFin n)).trans (Fintype.card_fin (n + 1))

/-- Every positive even vertex at most `2 * n` lies in `nonnegEvenVertexSet n`. -/
theorem evenVertexSet_subset_nonnegEvenVertexSet (n : ℕ) :
    evenVertexSet n ⊆ nonnegEvenVertexSet n :=
  fun _ h ↦ ⟨h.1, h.2.2⟩

end OddEvenGraphs

section PrimeMultipleMissing

/-- A natural number `y` is a *non-trivial multiple* of `p` if `y = p * k` for some `k > 1`. -/
def isNonTrivialMultiple (p y : ℕ) : Prop :=
  ∃ k : ℕ, 1 < k ∧ y = p * k

/-- Definitional expansion of `isNonTrivialMultiple`. -/
theorem isNonTrivialMultiple_def (p y : ℕ) :
    isNonTrivialMultiple p y = (∃ k : ℕ, 1 < k ∧ y = p * k) :=
  rfl

/-- Logical characterization of `isNonTrivialMultiple`. -/
@[simp, grind =]
theorem isNonTrivialMultiple_iff (p y : ℕ) :
    isNonTrivialMultiple p y ↔ ∃ k : ℕ, 1 < k ∧ y = p * k :=
  Iff.rfl

/-- For `0 < p`, `y` is a non-trivial multiple of `p` if and only if `p ∣ y` and `p < y`. -/
theorem isNonTrivialMultiple_iff_dvd_and_lt {p y : ℕ} (hp : 0 < p) :
    isNonTrivialMultiple p y ↔ p ∣ y ∧ p < y := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hlt : p < p * k := by
      have := Nat.mul_lt_mul_of_pos_left hk hp
      simpa using this
    exact ⟨dvd_mul_right p k, hlt⟩
  · rintro ⟨⟨k, rfl⟩, hlt⟩
    refine ⟨k, ?_, rfl⟩
    by_contra! hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simp at hlt
    · simp at hlt

/-- Decidability of `isNonTrivialMultiple`. -/
instance instDecidableIsNonTrivialMultiple (p y : ℕ) : Decidable (isNonTrivialMultiple p y) :=
  if hp : p = 0 then
    decidable_of_iff (y = 0) (by
      subst hp
      exact ⟨fun rfl ↦ ⟨2, by decide, rfl⟩, fun ⟨_, _, hk⟩ ↦ by simpa using hk⟩)
  else
    decidable_of_iff (p ∣ y ∧ p < y)
      (isNonTrivialMultiple_iff_dvd_and_lt (Nat.pos_of_ne_zero hp)).symm

/-- The odd set of the prime multiple missing graph `G(p, n)`: positive odd integers at most
`2 * n - 1` that are not non-trivial multiples of `p`. -/
def pmmgOddSet (p n : ℕ) : Set ℕ :=
  { y : ℕ | Odd y ∧ 1 ≤ y ∧ y ≤ 2 * n - 1 ∧ ¬ isNonTrivialMultiple p y }

/-- Definitional expansion of `pmmgOddSet`. -/
theorem pmmgOddSet_def (p n : ℕ) :
    pmmgOddSet p n = { y : ℕ | Odd y ∧ 1 ≤ y ∧ y ≤ 2 * n - 1 ∧ ¬ isNonTrivialMultiple p y } :=
  rfl

/-- Membership characterization for `pmmgOddSet`. -/
@[simp, grind =]
theorem mem_pmmgOddSet_iff (p n y : ℕ) :
    y ∈ pmmgOddSet p n ↔ Odd y ∧ 1 ≤ y ∧ y ≤ 2 * n - 1 ∧ ¬ isNonTrivialMultiple p y :=
  Iff.rfl

/-- Decidable membership predicate for `pmmgOddSet`. -/
instance instDecidablePredMemPmmgOddSet (p n : ℕ) : DecidablePred (· ∈ pmmgOddSet p n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The prime multiple missing graph `G(p, n)` on vertex set `{2, 4, ..., 2n}`. -/
def primeMultipleMissingGraph (p n : ℕ) : SimpleGraph (evenVertexSet n) :=
  oddEvenGraph (evenVertexSet n) (pmmgOddSet p n)

/-- Definitional expansion of `primeMultipleMissingGraph`. -/
theorem primeMultipleMissingGraph_def (p n : ℕ) :
    primeMultipleMissingGraph p n = oddEvenGraph (evenVertexSet n) (pmmgOddSet p n) :=
  rfl

/-- Adjacency characterization of `primeMultipleMissingGraph` in terms of
`pmmgOddSet`. -/
theorem primeMultipleMissingGraph_adj_iff (p n : ℕ) (a b : evenVertexSet n) :
    (primeMultipleMissingGraph p n).Adj a b ↔
      a ≠ b ∧ (a.1 + b.1) / 2 ∈ pmmgOddSet p n ∧ Nat.dist a.1 b.1 / 2 ∈ pmmgOddSet p n :=
  Iff.rfl

/-- Decidable adjacency instance for `primeMultipleMissingGraph`. -/
instance instDecidableRelPrimeMultipleMissingGraphAdj (p n : ℕ) :
    DecidableRel (primeMultipleMissingGraph p n).Adj :=
  instDecidableRelOddEvenGraph (evenVertexSet n) (pmmgOddSet p n)

private lemma even_add_div_two_odd_and_dist_odd_of_mod_four {a b : ℕ}
    (ha : Even a) (hb : Even b) (hmod : (a + b) % 4 = 2) :
    Odd ((a + b) / 2) ∧ Odd (Nat.dist a b / 2) ∧ a ≠ b := by
  rw [Nat.even_iff] at ha hb
  rw [Nat.odd_iff, Nat.odd_iff]
  have h1 : (a + b) / 2 % 2 = 1 := by omega
  have h2 : Nat.dist a b / 2 % 2 = 1 := by
    rcases le_total a b with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab]; omega
    · rw [Nat.dist_eq_sub_of_le_right hba]; omega
  refine ⟨h1, h2, fun heq ↦ by subst heq; omega⟩

/-- On vertices `a, b : evenVertexSet n`, adjacency in `primeMultipleMissingGraph p n` reduces
cleanly to `(a.1 + b.1) % 4 = 2` together with non-multiple conditions for `(a.1 + b.1) / 2` and
`Nat.dist a.1 b.1 / 2`. -/
theorem primeMultipleMissingGraph_adj_iff_mod4 {p n : ℕ} (a b : evenVertexSet n) :
    (primeMultipleMissingGraph p n).Adj a b ↔
      (a.1 + b.1) % 4 = 2 ∧
        ¬ isNonTrivialMultiple p ((a.1 + b.1) / 2) ∧
        ¬ isNonTrivialMultiple p (Nat.dist a.1 b.1 / 2) := by
  have ha := a.2
  have hb := b.2
  rw [mem_evenVertexSet_iff] at ha hb
  rw [primeMultipleMissingGraph_adj_iff, mem_pmmgOddSet_iff, mem_pmmgOddSet_iff]
  constructor
  · rintro ⟨_, ⟨hs_odd, _, _, hnm1⟩, ⟨_, _, _, hnm2⟩⟩
    have ha2 : a.1 % 2 = 0 := Nat.even_iff.mp ha.1
    have hb2 : b.1 % 2 = 0 := Nat.even_iff.mp hb.1
    have hs2 : (a.1 + b.1) / 2 % 2 = 1 := Nat.odd_iff.mp hs_odd
    exact ⟨by omega, hnm1, hnm2⟩
  · rintro ⟨hmod, hnm1, hnm2⟩
    obtain ⟨hs_odd, hd_odd, hne⟩ := even_add_div_two_odd_and_dist_odd_of_mod_four ha.1 hb.1 hmod
    have hs_odd' : (a.1 + b.1) / 2 % 2 = 1 := Nat.odd_iff.mp hs_odd
    have hd_odd' : Nat.dist a.1 b.1 / 2 % 2 = 1 := Nat.odd_iff.mp hd_odd
    have hdist_le : Nat.dist a.1 b.1 ≤ 2 * n - 2 := by
      rcases le_total a.1 b.1 with hab | hba
      · rw [Nat.dist_eq_sub_of_le hab]; omega
      · rw [Nat.dist_eq_sub_of_le_right hba]; omega
    refine ⟨fun heq ↦ hne (congrArg Subtype.val heq),
      ⟨hs_odd, by omega, by omega, hnm1⟩, ⟨hd_odd, by omega, by omega, hnm2⟩⟩

end PrimeMultipleMissing

section Bipartition

/-- The partite set `X = {x ∈ evenVertexSet n | x % 4 = 0}` of multiples of `4`. -/
def evenPartX (n : ℕ) : Set (evenVertexSet n) :=
  { x | x.1 % 4 = 0 }

/-- The partite set `Y = {y ∈ evenVertexSet n | y % 4 = 2}` of even integers congruent to `2`
modulo `4`. -/
def evenPartY (n : ℕ) : Set (evenVertexSet n) :=
  { y | y.1 % 4 = 2 }

/-- Definitional expansion of `evenPartX`. -/
theorem evenPartX_def (n : ℕ) : evenPartX n = { x : evenVertexSet n | x.1 % 4 = 0 } :=
  rfl

/-- Definitional expansion of `evenPartY`. -/
theorem evenPartY_def (n : ℕ) : evenPartY n = { y : evenVertexSet n | y.1 % 4 = 2 } :=
  rfl

/-- Membership characterization for `evenPartX`. -/
@[simp, grind =]
theorem mem_evenPartX_iff (n : ℕ) (x : evenVertexSet n) : x ∈ evenPartX n ↔ x.1 % 4 = 0 :=
  Iff.rfl

/-- Membership characterization for `evenPartY`. -/
@[simp, grind =]
theorem mem_evenPartY_iff (n : ℕ) (y : evenVertexSet n) : y ∈ evenPartY n ↔ y.1 % 4 = 2 :=
  Iff.rfl

/-- The two canonical partite sets `evenPartX n` and `evenPartY n` are disjoint. -/
theorem disjoint_evenPartX_evenPartY (n : ℕ) : Disjoint (evenPartX n) (evenPartY n) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rw [mem_evenPartX_iff] at hx
  rw [mem_evenPartY_iff] at hy
  omega

/-- The union of `evenPartX n` and `evenPartY n` covers `evenVertexSet n`. -/
theorem evenPartX_union_evenPartY (n : ℕ) : evenPartX n ∪ evenPartY n = Set.univ := by
  ext x
  have hx := x.2
  rw [mem_evenVertexSet_iff, Nat.even_iff] at hx
  simp only [Set.mem_union, mem_evenPartX_iff, mem_evenPartY_iff, Set.mem_univ, iff_true]
  omega

/-- Canonical bijection between `evenPartX n` and `Fin (n / 2)`, matching `4 * (j.val + 1)` with
`j : Fin (n / 2)`. -/
def evenPartXEquivFin (n : ℕ) : evenPartX n ≃ Fin (n / 2) where
  toFun x := ⟨x.1.1 / 4 - 1, by
    have hx := x.1.2
    have hmod := x.2
    rw [mem_evenVertexSet_iff] at hx
    rw [mem_evenPartX_iff] at hmod
    omega⟩
  invFun j := ⟨⟨4 * (j.val + 1), by
    rw [mem_evenVertexSet_iff, Nat.even_iff]
    omega⟩, by
    rw [mem_evenPartX_iff]
    dsimp
    omega⟩
  left_inv x := by
    have hx := x.1.2
    have hmod := x.2
    rw [mem_evenVertexSet_iff] at hx
    rw [mem_evenPartX_iff] at hmod
    exact Subtype.ext (Subtype.ext (by dsimp; omega))
  right_inv j := Fin.ext (by dsimp; omega)

/-- Forward evaluation of `evenPartXEquivFin`. -/
@[simp]
theorem evenPartXEquivFin_apply_val (n : ℕ) (x : evenPartX n) :
    (evenPartXEquivFin n x).val = x.1.1 / 4 - 1 :=
  rfl

/-- Inverse evaluation of `evenPartXEquivFin`. -/
@[simp]
theorem evenPartXEquivFin_symm_apply_val (n : ℕ) (j : Fin (n / 2)) :
    ((evenPartXEquivFin n).symm j).1.1 = 4 * (j.val + 1) :=
  rfl

/-- Canonical bijection between `evenPartY n` and `Fin ((n + 1) / 2)`, matching `4 * j.val + 2`
with `j : Fin ((n + 1) / 2)`. -/
def evenPartYEquivFin (n : ℕ) : evenPartY n ≃ Fin ((n + 1) / 2) where
  toFun y := ⟨y.1.1 / 4, by
    have hy := y.1.2
    have hmod := y.2
    rw [mem_evenVertexSet_iff] at hy
    rw [mem_evenPartY_iff] at hmod
    omega⟩
  invFun j := ⟨⟨4 * j.val + 2, by
    rw [mem_evenVertexSet_iff, Nat.even_iff]
    omega⟩, by
    rw [mem_evenPartY_iff]
    dsimp
    omega⟩
  left_inv y := by
    have hy := y.1.2
    have hmod := y.2
    rw [mem_evenVertexSet_iff] at hy
    rw [mem_evenPartY_iff] at hmod
    exact Subtype.ext (Subtype.ext (by dsimp; omega))
  right_inv j := Fin.ext (by dsimp; omega)

/-- Forward evaluation of `evenPartYEquivFin`. -/
@[simp]
theorem evenPartYEquivFin_apply_val (n : ℕ) (y : evenPartY n) :
    (evenPartYEquivFin n y).val = y.1.1 / 4 :=
  rfl

/-- Inverse evaluation of `evenPartYEquivFin`. -/
@[simp]
theorem evenPartYEquivFin_symm_apply_val (n : ℕ) (j : Fin ((n + 1) / 2)) :
    ((evenPartYEquivFin n).symm j).1.1 = 4 * j.val + 2 :=
  rfl

/-- Cardinality of `evenPartX n`. -/
@[simp]
theorem ncard_evenPartX (n : ℕ) : (evenPartX n).ncard = n / 2 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (evenPartXEquivFin n), Nat.card_fin]

/-- Cardinality of `evenPartY n`. -/
@[simp]
theorem ncard_evenPartY (n : ℕ) : (evenPartY n).ncard = (n + 1) / 2 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (evenPartYEquivFin n), Nat.card_fin]

/-- Any odd-even graph on `evenVertexSet n` with `O ⊆ {y | Odd y}` is bipartite with parts
`evenPartX n` and `evenPartY n`. -/
theorem isBipartiteWith_oddEvenGraph {n : ℕ} {O : Set ℕ} (hO : O ⊆ { y : ℕ | Odd y }) :
    (oddEvenGraph (evenVertexSet n) O).IsBipartiteWith (evenPartX n) (evenPartY n) where
  disjoint := disjoint_evenPartX_evenPartY n
  mem_of_adj v w hvw := by
    rw [oddEvenGraph_adj] at hvw
    have hv := v.2
    have hw := w.2
    rw [mem_evenVertexSet_iff, Nat.even_iff] at hv hw
    have hodd : Odd ((v.1 + w.1) / 2) := hO hvw.2.1
    rw [Nat.odd_iff] at hodd
    rw [mem_evenPartX_iff, mem_evenPartY_iff, mem_evenPartY_iff, mem_evenPartX_iff]
    omega

/-- The prime multiple missing graph `G(p, n)` is bipartite with parts `evenPartX n` and
`evenPartY n`. -/
theorem isBipartiteWith_primeMultipleMissingGraph (p n : ℕ) :
    (primeMultipleMissingGraph p n).IsBipartiteWith (evenPartX n) (evenPartY n) :=
  isBipartiteWith_oddEvenGraph fun _ hy ↦ (mem_pmmgOddSet_iff p n _).mp hy |>.1

/-- The prime multiple missing graph `G(p, n)` is bipartite. -/
theorem isBipartite_primeMultipleMissingGraph (p n : ℕ) :
    (primeMultipleMissingGraph p n).IsBipartite :=
  (isBipartiteWith_primeMultipleMissingGraph p n).isBipartite

end Bipartition

section InducedAndIntersections

/-- Inclusion embedding of `evenVertexSet m` into `evenVertexSet n` for `m ≤ n`. -/
def evenVertexSetIncl {m n : ℕ} (hmn : m ≤ n) : evenVertexSet m ↪ evenVertexSet n where
  toFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.trans (by omega)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : evenVertexSet n ↦ x.1) h)

/-- Evaluation of `evenVertexSetIncl` on underlying values. -/
@[simp]
theorem evenVertexSetIncl_apply_val {m n : ℕ} (hmn : m ≤ n) (v : evenVertexSet m) :
    (evenVertexSetIncl hmn v).1 = v.1 :=
  rfl

/-- For `m ≤ n`, `primeMultipleMissingGraph p m` embeds as an induced subgraph into
`primeMultipleMissingGraph p n`. -/
def primeMultipleMissingGraphInducedEmb {p m n : ℕ} (hmn : m ≤ n) :
    primeMultipleMissingGraph p m ↪g primeMultipleMissingGraph p n where
  toEmbedding := evenVertexSetIncl hmn
  map_rel_iff' {a b} := by
    simp only [primeMultipleMissingGraph_adj_iff_mod4, evenVertexSetIncl_apply_val]

/-- Evaluation of `primeMultipleMissingGraphInducedEmb` on underlying values. -/
@[simp]
theorem primeMultipleMissingGraphInducedEmb_apply_val {p m n : ℕ} (hmn : m ≤ n)
    (v : evenVertexSet m) :
    (primeMultipleMissingGraphInducedEmb (p := p) hmn v).1 = v.1 :=
  rfl

/-- Odd set for the intersection of prime multiple missing graphs over a finite set `ps` of primes
(or natural numbers): positive odd integers at most `2 * n - 1` that are not non-trivial
multiples of any `p ∈ ps`. -/
def pmmgInterOddSet (ps : Finset ℕ) (n : ℕ) : Set ℕ :=
  { y : ℕ | Odd y ∧ 1 ≤ y ∧ y ≤ 2 * n - 1 ∧ ∀ p ∈ ps, ¬ isNonTrivialMultiple p y }

/-- Definitional expansion of `pmmgInterOddSet`. -/
theorem pmmgInterOddSet_def (ps : Finset ℕ) (n : ℕ) :
    pmmgInterOddSet ps n =
      { y : ℕ | Odd y ∧ 1 ≤ y ∧ y ≤ 2 * n - 1 ∧ ∀ p ∈ ps, ¬ isNonTrivialMultiple p y } :=
  rfl

/-- Membership characterization for `pmmgInterOddSet`. -/
@[simp, grind =]
theorem mem_pmmgInterOddSet_iff (ps : Finset ℕ) (n y : ℕ) :
    y ∈ pmmgInterOddSet ps n ↔
      Odd y ∧ 1 ≤ y ∧ y ≤ 2 * n - 1 ∧ ∀ p ∈ ps, ¬ isNonTrivialMultiple p y :=
  Iff.rfl

/-- Decidable membership predicate for `pmmgInterOddSet`. -/
instance instDecidablePredMemPmmgInterOddSet (ps : Finset ℕ) (n : ℕ) :
    DecidablePred (· ∈ pmmgInterOddSet ps n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Finite intersection of prime multiple missing graphs indexed by `ps : Finset ℕ` on
`evenVertexSet n`. -/
def pmmgInter (ps : Finset ℕ) (n : ℕ) : SimpleGraph (evenVertexSet n) :=
  oddEvenGraph (evenVertexSet n) (pmmgInterOddSet ps n)

/-- Definitional expansion of `pmmgInter`. -/
theorem pmmgInter_def (ps : Finset ℕ) (n : ℕ) :
    pmmgInter ps n = oddEvenGraph (evenVertexSet n) (pmmgInterOddSet ps n) :=
  rfl

/-- Adjacency characterization of `pmmgInter` in terms of
`pmmgInterOddSet`. -/
theorem pmmgInter_adj_iff (ps : Finset ℕ) (n : ℕ) (a b : evenVertexSet n) :
    (pmmgInter ps n).Adj a b ↔
      a ≠ b ∧ (a.1 + b.1) / 2 ∈ pmmgInterOddSet ps n ∧
        Nat.dist a.1 b.1 / 2 ∈ pmmgInterOddSet ps n :=
  Iff.rfl

/-- Decidable adjacency instance for `pmmgInter`. -/
instance instDecidableRelPmmgInterAdj (ps : Finset ℕ) (n : ℕ) :
    DecidableRel (pmmgInter ps n).Adj :=
  instDecidableRelOddEvenGraph (evenVertexSet n) (pmmgInterOddSet ps n)

/-- Modular adjacency characterization for `pmmgInter`. -/
theorem pmmgInter_adj_iff_mod4 {ps : Finset ℕ} {n : ℕ} (a b : evenVertexSet n) :
    (pmmgInter ps n).Adj a b ↔
      (a.1 + b.1) % 4 = 2 ∧
        (∀ p ∈ ps, ¬ isNonTrivialMultiple p ((a.1 + b.1) / 2)) ∧
        (∀ p ∈ ps, ¬ isNonTrivialMultiple p (Nat.dist a.1 b.1 / 2)) := by
  have ha := a.2
  have hb := b.2
  rw [mem_evenVertexSet_iff] at ha hb
  rw [pmmgInter_adj_iff, mem_pmmgInterOddSet_iff, mem_pmmgInterOddSet_iff]
  constructor
  · rintro ⟨_, ⟨hs_odd, _, _, hnm1⟩, ⟨_, _, _, hnm2⟩⟩
    have ha2 : a.1 % 2 = 0 := Nat.even_iff.mp ha.1
    have hb2 : b.1 % 2 = 0 := Nat.even_iff.mp hb.1
    have hs2 : (a.1 + b.1) / 2 % 2 = 1 := Nat.odd_iff.mp hs_odd
    exact ⟨by omega, hnm1, hnm2⟩
  · rintro ⟨hmod, hnm1, hnm2⟩
    obtain ⟨hs_odd, hd_odd, hne⟩ := even_add_div_two_odd_and_dist_odd_of_mod_four ha.1 hb.1 hmod
    have hs_odd' : (a.1 + b.1) / 2 % 2 = 1 := Nat.odd_iff.mp hs_odd
    have hd_odd' : Nat.dist a.1 b.1 / 2 % 2 = 1 := Nat.odd_iff.mp hd_odd
    have hdist_le : Nat.dist a.1 b.1 ≤ 2 * n - 2 := by
      rcases le_total a.1 b.1 with hab | hba
      · rw [Nat.dist_eq_sub_of_le hab]; omega
      · rw [Nat.dist_eq_sub_of_le_right hba]; omega
    refine ⟨fun heq ↦ hne (congrArg Subtype.val heq),
      ⟨hs_odd, by omega, by omega, hnm1⟩, ⟨hd_odd, by omega, by omega, hnm2⟩⟩

/-- For a nonempty finite set `ps`, `pmmgInter ps n` equals the graph infimum
`ps.inf' hps (fun p ↦ primeMultipleMissingGraph p n)`. -/
theorem pmmgInter_eq_inf' {ps : Finset ℕ} (hps : ps.Nonempty) (n : ℕ) :
    pmmgInter ps n = ps.inf' hps (fun p ↦ primeMultipleMissingGraph p n) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hps _ fun p hp a b hab ↦ ?_
    rw [pmmgInter_adj_iff_mod4] at hab
    rw [primeMultipleMissingGraph_adj_iff_mod4]
    exact ⟨hab.1, hab.2.1 p hp, hab.2.2 p hp⟩
  · intro a b hab
    obtain ⟨p₀, hp₀⟩ := hps
    have h0 := Finset.inf'_le (fun p ↦ primeMultipleMissingGraph p n) hp₀ hab
    rw [primeMultipleMissingGraph_adj_iff_mod4] at h0
    rw [pmmgInter_adj_iff_mod4]
    refine ⟨h0.1, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · exact ((primeMultipleMissingGraph_adj_iff_mod4 a b).mp
        (Finset.inf'_le (fun q ↦ primeMultipleMissingGraph q n) hp hab)).2.1
    · exact ((primeMultipleMissingGraph_adj_iff_mod4 a b).mp
        (Finset.inf'_le (fun q ↦ primeMultipleMissingGraph q n) hp hab)).2.2

/-- A singleton intersection `pmmgInter {p} n` coincides with `primeMultipleMissingGraph p n`. -/
theorem pmmgInter_singleton (p n : ℕ) :
    pmmgInter {p} n = primeMultipleMissingGraph p n := by
  rw [pmmgInter_eq_inf' (Finset.singleton_nonempty p), Finset.inf'_singleton]

/-- A pair intersection `pmmgInter {p, q} n` equals the graph meet
`primeMultipleMissingGraph p n ⊓ primeMultipleMissingGraph q n`. -/
theorem pmmgInter_pair (p q n : ℕ) :
    pmmgInter {p, q} n = primeMultipleMissingGraph p n ⊓ primeMultipleMissingGraph q n := by
  ext a b
  simp only [pmmgInter_adj_iff_mod4, inf_adj, primeMultipleMissingGraph_adj_iff_mod4,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  tauto

/-- Every intersection graph `pmmgInter ps n` is bipartite with parts `evenPartX n` and
`evenPartY n`. -/
theorem isBipartiteWith_pmmgInter (ps : Finset ℕ) (n : ℕ) :
    (pmmgInter ps n).IsBipartiteWith (evenPartX n) (evenPartY n) :=
  isBipartiteWith_oddEvenGraph fun _ hy ↦ (mem_pmmgInterOddSet_iff ps n _).mp hy |>.1

/-- Every intersection graph `pmmgInter ps n` is bipartite. -/
theorem isBipartite_pmmgInter (ps : Finset ℕ) (n : ℕ) : (pmmgInter ps n).IsBipartite :=
  (isBipartiteWith_pmmgInter ps n).isBipartite

/-- For `m ≤ n`, `pmmgInter ps m` embeds as an induced subgraph into `pmmgInter ps n`. -/
def pmmgInterInducedEmb (ps : Finset ℕ) {m n : ℕ} (hmn : m ≤ n) :
    pmmgInter ps m ↪g pmmgInter ps n where
  toEmbedding := evenVertexSetIncl hmn
  map_rel_iff' {a b} := by
    simp only [pmmgInter_adj_iff_mod4, evenVertexSetIncl_apply_val]

/-- Evaluation of `pmmgInterInducedEmb` on underlying values. -/
@[simp]
theorem pmmgInterInducedEmb_apply_val (ps : Finset ℕ) {m n : ℕ} (hmn : m ≤ n)
    (v : evenVertexSet m) :
    (pmmgInterInducedEmb ps hmn v).1 = v.1 :=
  rfl

private lemma lift_walk_of_embedding {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}
    (e : H ↪g K) {a b : W} (w : K.Walk a b) (hw : ∀ x ∈ w.support, x ∈ Set.range e) :
    ∃ (u v : V) (_ : e u = a) (_ : e v = b) (p : H.Walk u v),
      p.support.map e = w.support := by
  induction w with
  | @nil a =>
    obtain ⟨u, hu⟩ := hw a (Walk.start_mem_support _)
    exact ⟨u, u, hu, hu, .nil, by simp [hu]⟩
  | @cons a c b hadj w' ih =>
    obtain ⟨u, hu⟩ := hw a (Walk.start_mem_support _)
    obtain ⟨u₀, v, hu₀, hv, p', hp'⟩ := ih fun x hx ↦ hw x (by rw [Walk.support_cons]; simp [hx])
    have hadj' : H.Adj u u₀ := e.map_adj_iff.mp (hu ▸ hu₀ ▸ hadj)
    exact ⟨u, v, hu, hv, .cons hadj' p', by
      rw [Walk.support_cons, Walk.support_cons, List.map_cons, hu, hp']⟩

/-- **Vertex-deletion Hamiltonian-path reduction**: if `G n` embeds into `G (n + 1)` via the
natural inclusion `(hemb n v).1 = v.1`, `1 ≤ n`, and `G (n + 1)` is Hamiltonian, then deleting
the top vertex `2 * (n + 1)` from a Hamiltonian cycle of `G (n + 1)` leaves a Hamiltonian path
in `G n`. -/
theorem hasHamiltonianPath_of_isHamiltonian_succ
    {G : ∀ n, SimpleGraph (evenVertexSet n)}
    (hemb : ∀ n, G n ↪g G (n + 1))
    (hmap : ∀ n (v : evenVertexSet n), (hemb n v).1 = v.1)
    {n : ℕ} (hn : 1 ≤ n) (hham : (G (n + 1)).IsHamiltonian) :
    (G n).HasHamiltonianPath := by
  have hcard_succ : Fintype.card (evenVertexSet (n + 1)) = n + 1 := card_evenVertexSet (n + 1)
  have hne1 : Fintype.card (evenVertexSet (n + 1)) ≠ 1 := by omega
  obtain ⟨_, c₀, hc₀⟩ := hham hne1
  let vTop : evenVertexSet (n + 1) :=
    ⟨2 * (n + 1), by rw [mem_evenVertexSet_iff]; exact ⟨even_two_mul _, by omega, by omega⟩⟩
  let c : (G (n + 1)).Walk vTop vTop := c₀.rotate vTop (hc₀.mem_support vTop)
  have hc : c.IsHamiltonianCycle := hc₀.rotate (hc₀.mem_support vTop)
  have hlen_c : c.length = n + 1 := by rw [hc.length_eq, hcard_succ]
  have h3 : 3 ≤ c.length := hc.isCycle.three_le_length
  have htail_not_nil : ¬ c.tail.Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.length_tail]; omega
  let q := c.tail.dropLast
  have htop_not_mem : vTop ∉ q.support := by
    intro hmem
    have hnd := hc.isCycle.isPath_tail.support_nodup
    rw [← c.tail.support_dropLast_concat htail_not_nil, List.nodup_append'] at hnd
    exact hnd.2.2 hmem (List.mem_singleton_self vTop)
  have hrange : ∀ x ∈ q.support, x ∈ Set.range (hemb n) := by
    intro x hx
    have hx_ne : x ≠ vTop := fun heq ↦ htop_not_mem (heq ▸ hx)
    have hx_mem := x.2
    rw [mem_evenVertexSet_iff, Nat.even_iff] at hx_mem
    have hx_ne_val : x.1 ≠ 2 * (n + 1) := fun hv ↦ hx_ne (Subtype.ext hv)
    let x' : evenVertexSet n := ⟨x.1, by
      rw [mem_evenVertexSet_iff, Nat.even_iff]; exact ⟨hx_mem.1, hx_mem.2.1, by omega⟩⟩
    exact ⟨x', Subtype.ext (hmap n x')⟩
  obtain ⟨u, v, _, _, p, hp_supp⟩ := lift_walk_of_embedding (hemb n) q hrange
  have hp_path : p.IsPath := Walk.isPath_def p |>.mpr
    (List.Nodup.of_map (hemb n) (hp_supp.symm ▸ hc.isCycle.isPath_tail.dropLast.support_nodup))
  have hp_len : p.length = Fintype.card (evenVertexSet n) - 1 := by
    have hlen_supp := congrArg List.length hp_supp
    rw [List.length_map, Walk.length_support, Walk.length_support,
      Walk.length_dropLast, Walk.length_tail, hlen_c] at hlen_supp
    rw [card_evenVertexSet]
    omega
  exact ⟨u, v, p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp_path, hp_len⟩⟩

end InducedAndIntersections

section GoldbachAndNearGoldbach

/-- The odd set of the finite Goldbach graph: odd primes strictly less than `2 * n`. -/
def goldbachOddSet (n : ℕ) : Set ℕ :=
  { y : ℕ | Nat.Prime y ∧ Odd y ∧ y < 2 * n }

/-- Definitional expansion of `goldbachOddSet`. -/
theorem goldbachOddSet_def (n : ℕ) :
    goldbachOddSet n = { y : ℕ | Nat.Prime y ∧ Odd y ∧ y < 2 * n } :=
  rfl

/-- Membership characterization for `goldbachOddSet`. -/
@[simp, grind =]
theorem mem_goldbachOddSet_iff (n y : ℕ) :
    y ∈ goldbachOddSet n ↔ Nat.Prime y ∧ Odd y ∧ y < 2 * n :=
  Iff.rfl

/-- Decidable membership predicate for `goldbachOddSet`. -/
instance instDecidablePredMemGoldbachOddSet (n : ℕ) : DecidablePred (· ∈ goldbachOddSet n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The odd set of the near Goldbach graph: odd primes strictly less than `2 * n` together with
`1`. -/
def nearGoldbachOddSet (n : ℕ) : Set ℕ :=
  goldbachOddSet n ∪ {1}

/-- Definitional expansion of `nearGoldbachOddSet`. -/
theorem nearGoldbachOddSet_def (n : ℕ) : nearGoldbachOddSet n = goldbachOddSet n ∪ {1} :=
  rfl

/-- Membership characterization for `nearGoldbachOddSet`. -/
@[simp, grind =]
theorem mem_nearGoldbachOddSet_iff (n y : ℕ) :
    y ∈ nearGoldbachOddSet n ↔ (Nat.Prime y ∧ Odd y ∧ y < 2 * n) ∨ y = 1 :=
  Iff.rfl

/-- Decidable membership predicate for `nearGoldbachOddSet`. -/
instance instDecidablePredMemNearGoldbachOddSet (n : ℕ) :
    DecidablePred (· ∈ nearGoldbachOddSet n) :=
  fun _ ↦ inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ _))

/-- The finite Goldbach graph `G_n` on `{0, 2, 4, ..., 2n}` whose odd set consists of all odd
primes strictly less than `2 * n`. -/
def finiteGoldbachGraph (n : ℕ) : SimpleGraph (nonnegEvenVertexSet n) :=
  oddEvenGraph (nonnegEvenVertexSet n) (goldbachOddSet n)

/-- Definitional expansion of `finiteGoldbachGraph`. -/
theorem finiteGoldbachGraph_def (n : ℕ) :
    finiteGoldbachGraph n = oddEvenGraph (nonnegEvenVertexSet n) (goldbachOddSet n) :=
  rfl

/-- Adjacency characterization of `finiteGoldbachGraph`. -/
theorem finiteGoldbachGraph_adj_iff (n : ℕ) (a b : nonnegEvenVertexSet n) :
    (finiteGoldbachGraph n).Adj a b ↔
      a ≠ b ∧ (a.1 + b.1) / 2 ∈ goldbachOddSet n ∧ Nat.dist a.1 b.1 / 2 ∈ goldbachOddSet n :=
  Iff.rfl

/-- Decidable adjacency instance for `finiteGoldbachGraph`. -/
instance instDecidableRelFiniteGoldbachGraphAdj (n : ℕ) :
    DecidableRel (finiteGoldbachGraph n).Adj :=
  instDecidableRelOddEvenGraph (nonnegEvenVertexSet n) (goldbachOddSet n)

/-- The finite near Goldbach graph `G(n)` on `{2, 4, ..., 2n}` whose odd set consists of `1`
together with all odd primes strictly less than `2 * n`. -/
def nearGoldbachGraph (n : ℕ) : SimpleGraph (evenVertexSet n) :=
  oddEvenGraph (evenVertexSet n) (nearGoldbachOddSet n)

/-- Definitional expansion of `nearGoldbachGraph`. -/
theorem nearGoldbachGraph_def (n : ℕ) :
    nearGoldbachGraph n = oddEvenGraph (evenVertexSet n) (nearGoldbachOddSet n) :=
  rfl

/-- Adjacency characterization of `nearGoldbachGraph`. -/
theorem nearGoldbachGraph_adj_iff (n : ℕ) (a b : evenVertexSet n) :
    (nearGoldbachGraph n).Adj a b ↔
      a ≠ b ∧ (a.1 + b.1) / 2 ∈ nearGoldbachOddSet n ∧
        Nat.dist a.1 b.1 / 2 ∈ nearGoldbachOddSet n :=
  Iff.rfl

/-- Decidable adjacency instance for `nearGoldbachGraph`. -/
instance instDecidableRelNearGoldbachGraphAdj (n : ℕ) :
    DecidableRel (nearGoldbachGraph n).Adj :=
  instDecidableRelOddEvenGraph (evenVertexSet n) (nearGoldbachOddSet n)

/-- The near Goldbach graph `G(n)` is bipartite with parts `evenPartX n` and `evenPartY n`. -/
theorem isBipartiteWith_nearGoldbachGraph (n : ℕ) :
    (nearGoldbachGraph n).IsBipartiteWith (evenPartX n) (evenPartY n) :=
  isBipartiteWith_oddEvenGraph fun y hy ↦ by
    rcases (mem_nearGoldbachOddSet_iff n y).mp hy with ⟨_, hodd, _⟩ | rfl
    · exact hodd
    · exact odd_one

/-- The near Goldbach graph `G(n)` is bipartite. -/
theorem isBipartite_nearGoldbachGraph (n : ℕ) : (nearGoldbachGraph n).IsBipartite :=
  (isBipartiteWith_nearGoldbachGraph n).isBipartite

private lemma not_isNonTrivialMultiple_one {p : ℕ} (hp : 2 ≤ p) :
    ¬ isNonTrivialMultiple p 1 := by
  rintro ⟨k, hk, hk1⟩
  have : 2 * 2 ≤ p * k := Nat.mul_le_mul hp hk
  omega

private lemma not_isNonTrivialMultiple_of_prime {p y : ℕ} (hp : 2 ≤ p) (hy : Nat.Prime y) :
    ¬ isNonTrivialMultiple p y := by
  rintro ⟨k, hk, rfl⟩
  exact Nat.not_prime_mul (by omega) (by omega) hy

private lemma odd_and_prime_minFac_of_odd_composite {y : ℕ} (hy_odd : Odd y) (hy2 : 2 ≤ y)
    (hy_np : ¬ Nat.Prime y) :
    Nat.Prime y.minFac ∧ Odd y.minFac ∧ 3 ≤ y.minFac ∧
      y.minFac ^ 2 ≤ y ∧ isNonTrivialMultiple y.minFac y := by
  have hp : Nat.Prime y.minFac := Nat.minFac_prime (by omega)
  have hdvd : y.minFac ∣ y := Nat.minFac_dvd y
  have hodd : Odd y.minFac := by
    rw [← Nat.not_even_iff_odd]
    intro heven
    exact hy_odd.not_two_dvd_nat (heven.two_dvd.trans hdvd)
  have h3 : 3 ≤ y.minFac := hp.odd_iff.mp hodd
  have hsq : y.minFac ^ 2 ≤ y := Nat.minFac_sq_le_self (by omega) hy_np
  have hlt : y.minFac < y := (Nat.not_prime_iff_minFac_lt hy2).mp hy_np
  have hmul : isNonTrivialMultiple y.minFac y :=
    (isNonTrivialMultiple_iff_dvd_and_lt hp.pos).mpr ⟨hdvd, hlt⟩
  exact ⟨hp, hodd, h3, hsq, hmul⟩

private lemma nearGoldbachOddSet_eq_pmmgInterOddSet {n : ℕ} (hn : 1 ≤ n) :
    nearGoldbachOddSet n =
      pmmgInterOddSet
        ((Finset.range (2 * n)).filter fun p ↦ Nat.Prime p ∧ Odd p ∧ p ^ 2 < 2 * n) n := by
  ext y
  rw [mem_nearGoldbachOddSet_iff, mem_pmmgInterOddSet_iff]
  constructor
  · rintro (⟨hy_prime, hy_odd, hy_lt⟩ | rfl)
    · refine ⟨hy_odd, hy_prime.one_lt.le, by omega, fun p hp ↦ ?_⟩
      rw [Finset.mem_filter] at hp
      exact not_isNonTrivialMultiple_of_prime hp.2.1.two_le hy_prime
    · refine ⟨odd_one, le_rfl, by omega, fun p hp ↦ ?_⟩
      rw [Finset.mem_filter] at hp
      exact not_isNonTrivialMultiple_one hp.2.1.two_le
  · rintro ⟨hy_odd, hy1, hy_le, hnm⟩
    by_cases hy_eq1 : y = 1
    · exact Or.inr hy_eq1
    · have hy2 : 2 ≤ y := by omega
      by_cases hy_prime : Nat.Prime y
      · exact Or.inl ⟨hy_prime, hy_odd, by omega⟩
      · obtain ⟨hp, hodd, _, hsq, hmul⟩ :=
          odd_and_prime_minFac_of_odd_composite hy_odd hy2 hy_prime
        exfalso
        have hmem : y.minFac ∈
            (Finset.range (2 * n)).filter fun p ↦ Nat.Prime p ∧ Odd p ∧ p ^ 2 < 2 * n := by
          rw [Finset.mem_filter, Finset.mem_range]
          have hp_lt_sq : y.minFac ≤ y.minFac ^ 2 := by
            rw [sq]; exact Nat.le_mul_self _
          exact ⟨by omega, hp, hodd, by omega⟩
        exact hnm y.minFac hmem hmul

/-- **Intersection representation of near Goldbach graphs**: for every `n : ℕ`,
`nearGoldbachGraph n` equals the intersection of `primeMultipleMissingGraph p n` over all odd
primes `p` with `p ^ 2 < 2 * n`. -/
theorem nearGoldbachGraph_eq_pmmgInter (n : ℕ) :
    nearGoldbachGraph n =
      pmmgInter ((Finset.range (2 * n)).filter fun p ↦ Nat.Prime p ∧ Odd p ∧ p ^ 2 < 2 * n) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext a
    have ha := a.2
    rw [mem_evenVertexSet_iff] at ha
    omega
  · rw [nearGoldbachGraph_def, pmmgInter_def, nearGoldbachOddSet_eq_pmmgInterOddSet hn]

/-- For `5 ≤ n`, `nearGoldbachGraph n` equals the `Finset.inf'` of `primeMultipleMissingGraph p n`
over all odd primes `p` with `p ^ 2 < 2 * n`. -/
theorem nearGoldbachGraph_eq_inf'_primeMultipleMissingGraph {n : ℕ} (hn : 5 ≤ n) :
    nearGoldbachGraph n =
      ((Finset.range (2 * n)).filter fun p ↦
        Nat.Prime p ∧ Odd p ∧ p ^ 2 < 2 * n).inf'
        ⟨3, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), Nat.prime_three, by decide, by omega⟩⟩
        (fun p ↦ primeMultipleMissingGraph p n) := by
  rw [nearGoldbachGraph_eq_pmmgInter n,
    pmmgInter_eq_inf' ⟨3, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.prime_three, by decide, by omega⟩⟩]

/-- For `n ≤ 12`, the near Goldbach graph `G(n)` coincides with `G(3, n)`. -/
theorem nearGoldbachGraph_eq_pmmg_three {n : ℕ} (hn : n ≤ 12) :
    nearGoldbachGraph n = primeMultipleMissingGraph 3 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · ext a
    have ha := a.2
    rw [mem_evenVertexSet_iff] at ha
    omega
  · rw [nearGoldbachGraph_def, primeMultipleMissingGraph_def]
    congr 1
    ext y
    rw [mem_nearGoldbachOddSet_iff, mem_pmmgOddSet_iff]
    constructor
    · rintro (⟨hy_prime, hy_odd, hy_lt⟩ | rfl)
      · exact ⟨hy_odd, hy_prime.one_lt.le, by omega,
          not_isNonTrivialMultiple_of_prime (by decide) hy_prime⟩
      · exact ⟨odd_one, le_rfl, by omega, not_isNonTrivialMultiple_one (by decide)⟩
    · rintro ⟨hy_odd, hy1, hy_le, hnm⟩
      by_cases hy1_eq : y = 1
      · exact Or.inr hy1_eq
      · have hy2 : 2 ≤ y := by omega
        by_cases hy_prime : Nat.Prime y
        · exact Or.inl ⟨hy_prime, hy_odd, by omega⟩
        · obtain ⟨_, hodd, _, hsq, hmul⟩ :=
            odd_and_prime_minFac_of_odd_composite hy_odd hy2 hy_prime
          exfalso
          have hlt5 : y.minFac < 5 := by
            by_contra! hle
            have := Nat.pow_le_pow_left hle 2
            omega
          have h3_eq : y.minFac = 3 := by
            have hodd_mod := Nat.odd_iff.mp hodd
            omega
          exact hnm (h3_eq ▸ hmul)

/-- For `n ≤ 24`, the near Goldbach graph `G(n)` coincides with `G(3, n) ⊓ G(5, n)`. -/
theorem nearGoldbachGraph_eq_pmmg_three_five {n : ℕ} (hn : n ≤ 24) :
    nearGoldbachGraph n = primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · ext a
    have ha := a.2
    rw [mem_evenVertexSet_iff] at ha
    omega
  · rw [← pmmgInter_pair, nearGoldbachGraph_def, pmmgInter_def]
    congr 1
    ext y
    rw [mem_nearGoldbachOddSet_iff, mem_pmmgInterOddSet_iff]
    constructor
    · rintro (⟨hy_prime, hy_odd, hy_lt⟩ | rfl)
      · refine ⟨hy_odd, hy_prime.one_lt.le, by omega, fun p hp ↦ ?_⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> exact not_isNonTrivialMultiple_of_prime (by decide) hy_prime
      · refine ⟨odd_one, le_rfl, by omega, fun p hp ↦ ?_⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> exact not_isNonTrivialMultiple_one (by decide)
    · rintro ⟨hy_odd, hy1, hy_le, hnm⟩
      by_cases hy1_eq : y = 1
      · exact Or.inr hy1_eq
      · have hy2 : 2 ≤ y := by omega
        by_cases hy_prime : Nat.Prime y
        · exact Or.inl ⟨hy_prime, hy_odd, by omega⟩
        · obtain ⟨_, hodd, _, hsq, hmul⟩ :=
            odd_and_prime_minFac_of_odd_composite hy_odd hy2 hy_prime
          exfalso
          have hlt7 : y.minFac < 7 := by
            by_contra! hle
            have := Nat.pow_le_pow_left hle 2
            omega
          have hodd_mod := Nat.odd_iff.mp hodd
          have h35 : y.minFac = 3 ∨ y.minFac = 5 := by omega
          rcases h35 with h3_eq | h5_eq
          · exact hnm 3 (by simp) (h3_eq ▸ hmul)
          · exact hnm 5 (by simp) (h5_eq ▸ hmul)

/-- For an odd prime `p` and `n ≤ (p + 1) ^ 2 / 2`, the near Goldbach graph `G(n)` coincides with
the intersection of `primeMultipleMissingGraph q n` over all odd primes `q ∈ [3, p]`. -/
theorem nearGoldbachGraph_eq_pmmgInter_Icc {p n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hn : n ≤ (p + 1) ^ 2 / 2) :
    nearGoldbachGraph n = pmmgInter ((Finset.Icc 3 p).filter fun q ↦ Nat.Prime q ∧ Odd q) n := by
  have heven_sq : Even ((p + 1) ^ 2) := by
    rw [sq]
    exact hodd.add_one.mul_left _
  have hmul_sq : 2 * ((p + 1) ^ 2 / 2) = (p + 1) ^ 2 := Nat.mul_div_cancel' heven_sq.two_dvd
  have h2n_le : 2 * n ≤ (p + 1) ^ 2 := by
    calc 2 * n ≤ 2 * ((p + 1) ^ 2 / 2) := Nat.mul_le_mul_left 2 hn
      _ = (p + 1) ^ 2 := hmul_sq
  have hp3 : 3 ≤ p := hp.odd_iff.mp hodd
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · ext a
    have ha := a.2
    rw [mem_evenVertexSet_iff] at ha
    omega
  · rw [nearGoldbachGraph_def, pmmgInter_def]
    congr 1
    ext y
    rw [mem_nearGoldbachOddSet_iff, mem_pmmgInterOddSet_iff]
    constructor
    · rintro (⟨hy_prime, hy_odd, hy_lt⟩ | rfl)
      · refine ⟨hy_odd, hy_prime.one_lt.le, by omega, fun q hq ↦ ?_⟩
        rw [Finset.mem_filter] at hq
        exact not_isNonTrivialMultiple_of_prime hq.2.1.two_le hy_prime
      · refine ⟨odd_one, le_rfl, by omega, fun q hq ↦ ?_⟩
        rw [Finset.mem_filter] at hq
        exact not_isNonTrivialMultiple_one hq.2.1.two_le
    · rintro ⟨hy_odd, hy1, hy_le, hnm⟩
      by_cases hy1_eq : y = 1
      · exact Or.inr hy1_eq
      · have hy2 : 2 ≤ y := by omega
        by_cases hy_prime : Nat.Prime y
        · exact Or.inl ⟨hy_prime, hy_odd, by omega⟩
        · obtain ⟨hq_prime, hq_odd, hq3, hsq, hmul⟩ :=
            odd_and_prime_minFac_of_odd_composite hy_odd hy2 hy_prime
          exfalso
          have hsq_lt : y.minFac ^ 2 < (p + 1) ^ 2 := by omega
          have hqp : y.minFac ≤ p := by
            by_contra! hlt
            have : (p + 1) ^ 2 ≤ y.minFac ^ 2 := Nat.pow_le_pow_left hlt 2
            omega
          rcases eq_or_lt_of_le hqp with heq | hlt
          · have hmem : p ∈ (Finset.Icc 3 p).filter fun q ↦ Nat.Prime q ∧ Odd q :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, le_rfl⟩, hp, hodd⟩
            exact hnm p hmem (heq ▸ hmul)
          · have hmem : y.minFac ∈ (Finset.Icc 3 p).filter fun q ↦ Nat.Prime q ∧ Odd q :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, hlt.le⟩, hq_prime, hq_odd⟩
            exact hnm y.minFac hmem hmul

end GoldbachAndNearGoldbach

section BiadjacencyAndPathMatrix

/-- The `r × c` biadjacency matrix of a simple graph `G` with respect to vertex listings
`row : Fin r → V` and `col : Fin c → V`, having entry `1` at `(i, j)` when `G.Adj (row i) (col j)`
and `0` otherwise. -/
def biadjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {r c : ℕ}
    (row : Fin r → V) (col : Fin c → V) : Matrix (Fin r) (Fin c) ℕ :=
  Matrix.of fun i j ↦ if G.Adj (row i) (col j) then 1 else 0

/-- Definitional expansion of `biadjMatrix`. -/
theorem biadjMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {r c : ℕ}
    (row : Fin r → V) (col : Fin c → V) :
    biadjMatrix G row col = Matrix.of fun i j ↦ if G.Adj (row i) (col j) then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `biadjMatrix`. -/
@[simp, grind =]
theorem biadjMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {r c : ℕ}
    (row : Fin r → V) (col : Fin c → V) (i : Fin r) (j : Fin c) :
    biadjMatrix G row col i j = if G.Adj (row i) (col j) then 1 else 0 :=
  rfl

/-- Transposing a biadjacency matrix swaps the row and column vertex listings. -/
@[simp]
theorem biadjMatrix_transpose {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {r c : ℕ}
    (row : Fin r → V) (col : Fin c → V) :
    (biadjMatrix G row col).transpose = biadjMatrix G col row := by
  ext j i
  simp [biadjMatrix_apply, adj_comm]

/-- A matrix `M : Matrix (Fin r) (Fin c) ℕ` is a *path matrix* if it is the biadjacency matrix of
`pathGraph (r + c)` with its vertices arranged alternatively in rows (`Fin r`) and columns
(`Fin c`), starting either at a row vertex (`2 * i` vs `2 * j + 1`) or at a column vertex
(`2 * i + 1` vs `2 * j`). -/
def IsPathMatrix {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℕ) : Prop :=
  ∃ (row : Fin r → Fin (r + c)) (col : Fin c → Fin (r + c)),
    (((r = c ∨ r = c + 1) ∧
        (∀ i : Fin r, (row i).val = 2 * i.val) ∧
        (∀ j : Fin c, (col j).val = 2 * j.val + 1)) ∨
      ((c = r ∨ c = r + 1) ∧
        (∀ i : Fin r, (row i).val = 2 * i.val + 1) ∧
        (∀ j : Fin c, (col j).val = 2 * j.val))) ∧
    biadjMatrix (pathGraph (r + c)) row col = M

/-- Definitional expansion of `IsPathMatrix`. -/
theorem isPathMatrix_def {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℕ) :
    IsPathMatrix M =
      (∃ (row : Fin r → Fin (r + c)) (col : Fin c → Fin (r + c)),
        (((r = c ∨ r = c + 1) ∧
            (∀ i : Fin r, (row i).val = 2 * i.val) ∧
            (∀ j : Fin c, (col j).val = 2 * j.val + 1)) ∨
          ((c = r ∨ c = r + 1) ∧
            (∀ i : Fin r, (row i).val = 2 * i.val + 1) ∧
            (∀ j : Fin c, (col j).val = 2 * j.val))) ∧
        biadjMatrix (pathGraph (r + c)) row col = M) :=
  rfl

/-- Explicit bidiagonal characterization of `IsPathMatrix`: `M` is a path matrix if and
only if either `r ∈ {c, c + 1}` with `M i j = 1 ↔ i = j ∨ i = j + 1`, or `c ∈ {r, r + 1}` with
`M i j = 1 ↔ j = i ∨ j = i + 1`. -/
theorem isPathMatrix_iff {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℕ) :
    IsPathMatrix M ↔
      ((r = c ∨ r = c + 1) ∧
        ∀ (i : Fin r) (j : Fin c),
          M i j = if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0) ∨
      ((c = r ∨ c = r + 1) ∧
        ∀ (i : Fin r) (j : Fin c),
          M i j = if j.val = i.val ∨ j.val = i.val + 1 then 1 else 0) := by
  constructor
  · rintro ⟨row, col, (⟨hrc, hrow, hcol⟩ | ⟨hcr, hrow, hcol⟩), hM⟩
    · left
      refine ⟨hrc, fun i j ↦ ?_⟩
      have hij := congrArg (fun N : Matrix (Fin r) (Fin c) ℕ ↦ N i j) hM
      rw [biadjMatrix_apply] at hij
      have hadj : (pathGraph (r + c)).Adj (row i) (col j) ↔
          i.val = j.val ∨ i.val = j.val + 1 := by
        rw [pathGraph_adj, hrow i, hcol j]
        omega
      rw [← hij]
      simp [hadj]
    · right
      refine ⟨hcr, fun i j ↦ ?_⟩
      have hij := congrArg (fun N : Matrix (Fin r) (Fin c) ℕ ↦ N i j) hM
      rw [biadjMatrix_apply] at hij
      have hadj : (pathGraph (r + c)).Adj (row i) (col j) ↔
          j.val = i.val ∨ j.val = i.val + 1 := by
        rw [pathGraph_adj, hrow i, hcol j]
        omega
      rw [← hij]
      simp [hadj]
  · rintro (⟨hrc, hM⟩ | ⟨hcr, hM⟩)
    · let row : Fin r → Fin (r + c) := fun i ↦ ⟨2 * i.val, by omega⟩
      let col : Fin c → Fin (r + c) := fun j ↦ ⟨2 * j.val + 1, by omega⟩
      refine ⟨row, col, Or.inl ⟨hrc, fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩
      ext i j
      rw [biadjMatrix_apply, hM i j]
      have hadj : (pathGraph (r + c)).Adj (row i) (col j) ↔
          i.val = j.val ∨ i.val = j.val + 1 := by
        rw [pathGraph_adj]
        dsimp [row, col]
        omega
      simp [hadj]
    · let row : Fin r → Fin (r + c) := fun i ↦ ⟨2 * i.val + 1, by omega⟩
      let col : Fin c → Fin (r + c) := fun j ↦ ⟨2 * j.val, by omega⟩
      refine ⟨row, col, Or.inr ⟨hcr, fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩
      ext i j
      rw [biadjMatrix_apply, hM i j]
      have hadj : (pathGraph (r + c)).Adj (row i) (col j) ↔
          j.val = i.val ∨ j.val = i.val + 1 := by
        rw [pathGraph_adj]
        dsimp [row, col]
        omega
      simp [hadj]

/-- Transposing a matrix preserves the `IsPathMatrix` property. -/
@[simp]
theorem isPathMatrix_transpose_iff {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℕ) :
    IsPathMatrix M.transpose ↔ IsPathMatrix M := by
  simp only [isPathMatrix_iff, Matrix.transpose_apply]
  constructor
  · rintro (⟨h, hM⟩ | ⟨h, hM⟩)
    · exact Or.inr ⟨h, fun i j ↦ hM j i⟩
    · exact Or.inl ⟨h, fun i j ↦ hM j i⟩
  · rintro (⟨h, hM⟩ | ⟨h, hM⟩)
    · exact Or.inr ⟨h, fun j i ↦ hM i j⟩
    · exact Or.inl ⟨h, fun j i ↦ hM i j⟩

end BiadjacencyAndPathMatrix

section Example318

/-- The odd set of `G(3, 18)` equals `{1, 3, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35}`. -/
theorem ex318_pmmgOddSet_eq :
    pmmgOddSet 3 18 = {1, 3, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35} := by
  ext y
  simp only [mem_pmmgOddSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy_odd, hy1, hy_le, hnm⟩
    have hmod2 : y % 2 = 1 := Nat.odd_iff.mp hy_odd
    have hnot3 : ¬ (3 ∣ y ∧ 3 < y) := by
      rwa [← isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 3)]
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      decide

/-- The explicit `12`-vertex walk `(32, 26, 20, 14, 8, 2, 4, 10, 16, 22, 28, 34)` in `G(3, 18)`. -/
def ex318Path : (primeMultipleMissingGraph 3 18).Walk ⟨32, by decide⟩ ⟨34, by decide⟩ :=
  Walk.cons (v := ⟨26, by decide⟩) (by decide)
    (Walk.cons (v := ⟨20, by decide⟩) (by decide)
      (Walk.cons (v := ⟨14, by decide⟩) (by decide)
        (Walk.cons (v := ⟨8, by decide⟩) (by decide)
          (Walk.cons (v := ⟨2, by decide⟩) (by decide)
            (Walk.cons (v := ⟨4, by decide⟩) (by decide)
              (Walk.cons (v := ⟨10, by decide⟩) (by decide)
                (Walk.cons (v := ⟨16, by decide⟩) (by decide)
                  (Walk.cons (v := ⟨22, by decide⟩) (by decide)
                    (Walk.cons (v := ⟨28, by decide⟩) (by decide)
                      (Walk.cons (v := ⟨34, by decide⟩) (by decide) Walk.nil))))))))))

/-- The walk `ex318Path` in `G(3, 18)` is a simple path. -/
theorem ex318Path_isPath : ex318Path.IsPath := by
  rw [Walk.isPath_def]
  decide

/-- The vertex values along `ex318Path` are `[32, 26, 20, 14, 8, 2, 4, 10, 16, 22, 28, 34]`. -/
theorem ex318Path_support_val :
    ex318Path.support.map Subtype.val = [32, 26, 20, 14, 8, 2, 4, 10, 16, 22, 28, 34] :=
  rfl

/-- The subset `{12, 24, 36, 6, 18, 30}` is an independent set in `G(3, 18)`. -/
theorem ex318_indepSet :
    (primeMultipleMissingGraph 3 18).IsIndepSet
      ({⟨12, by decide⟩, ⟨24, by decide⟩, ⟨36, by decide⟩,
        ⟨6, by decide⟩, ⟨18, by decide⟩, ⟨30, by decide⟩} : Set (evenVertexSet 18)) := by
  have hfin : (primeMultipleMissingGraph 3 18).IsIndepSet
      (({⟨12, by decide⟩, ⟨24, by decide⟩, ⟨36, by decide⟩,
        ⟨6, by decide⟩, ⟨18, by decide⟩, ⟨30, by decide⟩} : Finset (evenVertexSet 18)) :
          Set (evenVertexSet 18)) := by
    decide
  simpa only [Finset.coe_insert, Finset.coe_singleton] using hfin

/-- In `G(3, 18)`, vertex `8` is adjacent to `6`, `18`, and `30`. -/
theorem ex318_adj_eight :
    ∀ y ∈ ({⟨6, by decide⟩, ⟨18, by decide⟩, ⟨30, by decide⟩} : Set (evenVertexSet 18)),
      (primeMultipleMissingGraph 3 18).Adj ⟨8, by decide⟩ y := by
  rintro y (rfl | rfl | rfl) <;> decide

/-- In `G(3, 18)`, vertex `10` is adjacent to `12`, `24`, and `36`. -/
theorem ex318_adj_ten :
    ∀ y ∈ ({⟨12, by decide⟩, ⟨24, by decide⟩, ⟨36, by decide⟩} : Set (evenVertexSet 18)),
      (primeMultipleMissingGraph 3 18).Adj ⟨10, by decide⟩ y := by
  rintro y (rfl | rfl | rfl) <;> decide

end Example318

section Conjecture71

/-- The extended diameters of finite Goldbach graphs `finiteGoldbachGraph n` (`7 ≤ n`, where
`finiteGoldbachGraph n` is connected) are bounded above by a universal constant `C : ℕ` (note
`finiteGoldbachGraph n` is disconnected for `1 ≤ n ≤ 6`). -/
def FiniteGoldbachDiamBoundedConjecture : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 7 ≤ n → (finiteGoldbachGraph n).ediam ≤ C

/-- Definitional expansion of `FiniteGoldbachDiamBoundedConjecture`. -/
theorem finiteGoldbachDiamBoundedConjecture_def :
    FiniteGoldbachDiamBoundedConjecture =
      (∃ C : ℕ, ∀ n : ℕ, 7 ≤ n → (finiteGoldbachGraph n).ediam ≤ C) :=
  rfl

/-- Logical characterization of `FiniteGoldbachDiamBoundedConjecture`. -/
theorem finiteGoldbachDiamBoundedConjecture_iff :
    FiniteGoldbachDiamBoundedConjecture ↔
      ∃ C : ℕ, ∀ n : ℕ, 7 ≤ n → (finiteGoldbachGraph n).ediam ≤ C :=
  Iff.rfl

/-- The extended diameters of finite near Goldbach graphs `nearGoldbachGraph n` (`1 ≤ n`) are
bounded above by a universal constant `C : ℕ`. -/
def NearGoldbachDiamBoundedConjecture : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → (nearGoldbachGraph n).ediam ≤ C

/-- Definitional expansion of `NearGoldbachDiamBoundedConjecture`. -/
theorem nearGoldbachDiamBoundedConjecture_def :
    NearGoldbachDiamBoundedConjecture =
      (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → (nearGoldbachGraph n).ediam ≤ C) :=
  rfl

/-- Logical characterization of `NearGoldbachDiamBoundedConjecture`. -/
theorem nearGoldbachDiamBoundedConjecture_iff :
    NearGoldbachDiamBoundedConjecture ↔
      ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → (nearGoldbachGraph n).ediam ≤ C :=
  Iff.rfl

end Conjecture71

end Papers.arxiv_2501_02529
