module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, Andrew Summers, "On the
   Number of Disconnected Character Degree Graphs Satisfying Pálfy's Inequality",
   arXiv:2504.01158, https://arxiv.org/abs/2504.01158. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Prime.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Table

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.RepresentationTheory.CharacterTable.Dixon.Rational.SymmetricFour.Basic
import TauCeti.RepresentationTheory.CharacterTable.Specification

/-!
# Character Degree Graphs, Pálfy's Condition, and Pálfy's Inequality

This module formalizes the character-degree-graph framework and Pálfy's condition / inequality
from Section 1 of Lewis and Summers (`arXiv:2504.01158`).

For a finite group `G`, we define the irreducible character degree set `\mathrm{cd}(G)`
(`characterDegreeSet G`), the prime divisor vertex set `\rho(G)` (`characterDegreePrimes G`), and
the character degree graph `\Delta(G)` (`characterDegreeGraph G`) on top of
`TauCeti.irreducibleCharacters ℂ G` and `SimpleGraph`. We then formalize Pálfy's condition
(`SatisfiesPalfyCondition`) via `Γᶜ.CliqueFree 3` (equivalently `Γ.IndepSetFree 3`), prove the
graph-theoretic structure theorem that any disconnected graph satisfying Pálfy's condition has
exactly two connected components and each component is a complete graph, define Pálfy's inequality
(`SatisfiesPalfyInequality`) on component size pairs, and verify a concrete non-abelian finite
solvable group witness on `S₄ = Equiv.Perm (Fin 4)` whose character degree graph has two
complete components of size `1`.

## Main declarations

* `Papers.arxiv_2504_01158.characterDegreeSet`: `\mathrm{cd}(G) = \{\chi(1) : \chi \in
  \mathrm{Irr}(G)\}`.
* `Papers.arxiv_2504_01158.characterDegreePrimes`: `\rho(G)`, the set of primes dividing elements
  of `\mathrm{cd}(G)`.
* `Papers.arxiv_2504_01158.characterDegreeGraph`: `\Delta(G)`, the simple graph on `\rho(G)`
  with `p \sim q` iff `pq \mid d` for some `d \in \mathrm{cd}(G)`.
* `Papers.arxiv_2504_01158.SatisfiesPalfyCondition`: Pálfy's condition (`\overline{\Gamma}` is
  triangle-free).
* `Papers.arxiv_2504_01158.card_connectedComponent_eq_two_of_palfy` and
  `Papers.arxiv_2504_01158.isClique_connectedComponent_supp_of_palfy`: a disconnected graph
  satisfying Pálfy's condition has exactly two connected components, each complete.
* `Papers.arxiv_2504_01158.SatisfiesPalfyInequality`: Pálfy's inequality `1 \le a \le b` and
  `2^a - 1 \le b`.
* `Papers.arxiv_2504_01158.symmetricGroupFour_characterDegreeGraph_witness`: concrete
  finite solvable group witness `S₄` with disconnected `\Delta(S₄)` on `\{2, 3\}`.

## Source correspondence

* `MainPaper.tex`, Section 1 (, L46-L50):
  - L46: `characterDegreeSet`, `characterDegreePrimes`, `characterDegreeGraph`.
  - L48: `SatisfiesPalfyCondition`, `satisfiesPalfyCondition_iff_three_vertices`,
    `card_connectedComponent_eq_two_of_palfy`, `isClique_connectedComponent_supp_of_palfy`.
  - L50: `SatisfiesPalfyInequality`, `satisfiesPalfyInequality_iff`.

## Formalization Notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2504_01158

section CharacterDegreeGraph

variable {G : Type*} [Group G]

variable (G) in
/-- The set `\mathrm{cd}(G) = \{\chi(1) : \chi \in \mathrm{Irr}(G)\}` of complex irreducible
character degrees of a group `G`. -/
def characterDegreeSet : Set ℕ :=
  {d : ℕ | ∃ χ ∈ TauCeti.irreducibleCharacters ℂ G, χ 1 = (d : ℂ)}

variable (G) in
/-- Definitional expansion of `characterDegreeSet`. -/
theorem characterDegreeSet_def :
    characterDegreeSet G = {d : ℕ | ∃ χ ∈ TauCeti.irreducibleCharacters ℂ G, χ 1 = (d : ℂ)} :=
  (rfl)

/-- Membership characterization for `characterDegreeSet`. -/
@[simp]
theorem mem_characterDegreeSet_iff {d : ℕ} :
    d ∈ characterDegreeSet G ↔ ∃ χ ∈ TauCeti.irreducibleCharacters ℂ G, χ 1 = (d : ℂ) :=
  (Iff.rfl)

/-- Every irreducible character degree in `characterDegreeSet G` is strictly positive. -/
theorem pos_of_mem_characterDegreeSet {d : ℕ} (hd : d ∈ characterDegreeSet G) : 0 < d := by
  obtain ⟨χ, hχ, h1⟩ := hd
  rw [TauCeti.mem_irreducibleCharacters_iff] at hχ
  obtain ⟨n, ρ, hρ, rfl⟩ := hχ
  rw [Representation.char_one, Module.finrank_fin_fun] at h1
  have hn : n = d := by exact_mod_cast h1
  subst hn
  have hpos : 0 < Module.finrank ℂ (Fin n → ℂ) := hρ.finrank_pos
  simpa using hpos

/-- For a finite group `G`, the trivial character witnesses `1 ∈ characterDegreeSet G`. -/
theorem one_mem_characterDegreeSet [Finite G] : 1 ∈ characterDegreeSet G := by
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq_one ℂ G
  have h1 : (TauCeti.irreducibleCharacter ℂ i) 1 = (1 : ℕ) := by
    rw [hi]
    simp
  exact ⟨TauCeti.irreducibleCharacter ℂ i, TauCeti.irreducibleCharacter_mem ℂ i, h1⟩

/-- For a finite group `G`, `characterDegreeSet G` coincides with the range of
`TauCeti.characterDegree ℂ`. -/
theorem characterDegreeSet_eq_range_characterDegree [Finite G] [Invertible (Nat.card G : ℂ)] :
    characterDegreeSet G = Set.range (TauCeti.characterDegree ℂ (G := G)) := by
  ext d
  simp only [mem_characterDegreeSet_iff, Set.mem_range]
  constructor
  · rintro ⟨χ, hχ, h1⟩
    obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hχ
    rw [TauCeti.irreducibleCharacter_one] at h1
    exact ⟨i, by exact_mod_cast h1⟩
  · rintro ⟨i, rfl⟩
    exact ⟨TauCeti.irreducibleCharacter ℂ i, TauCeti.irreducibleCharacter_mem ℂ i,
      TauCeti.irreducibleCharacter_one ℂ i⟩

/-- Every element of `characterDegreeSet G` divides `Nat.card G` for a finite group `G`. -/
theorem dvd_card_of_mem_characterDegreeSet [Finite G] {d : ℕ}
    (hd : d ∈ characterDegreeSet G) : d ∣ Nat.card G := by
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  rw [characterDegreeSet_eq_range_characterDegree] at hd
  obtain ⟨i, rfl⟩ := hd
  exact TauCeti.characterDegree_dvd_card ℂ i

/-- For a finite group `G`, `characterDegreeSet G` is finite. -/
theorem finite_characterDegreeSet [Finite G] : (characterDegreeSet G).Finite := by
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  rw [characterDegreeSet_eq_range_characterDegree]
  exact Set.finite_range _

variable (G) in
/-- The vertex set `\rho(G)` of the character degree graph: the set of primes dividing elements of
`\mathrm{cd}(G)`. -/
def characterDegreePrimes : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ d ∈ characterDegreeSet G, p ∣ d}

variable (G) in
/-- Definitional expansion of `characterDegreePrimes`. -/
theorem characterDegreePrimes_def :
    characterDegreePrimes G = {p : ℕ | p.Prime ∧ ∃ d ∈ characterDegreeSet G, p ∣ d} :=
  (rfl)

/-- Membership characterization for `characterDegreePrimes`. -/
@[simp]
theorem mem_characterDegreePrimes_iff {p : ℕ} :
    p ∈ characterDegreePrimes G ↔ p.Prime ∧ ∃ d ∈ characterDegreeSet G, p ∣ d :=
  (Iff.rfl)

/-- Every element of `characterDegreePrimes G` is prime. -/
theorem prime_of_mem_characterDegreePrimes {p : ℕ} (hp : p ∈ characterDegreePrimes G) :
    p.Prime :=
  hp.1

/-- For a finite group `G`, every prime in `characterDegreePrimes G` divides `Nat.card G`. -/
theorem dvd_card_of_mem_characterDegreePrimes [Finite G] {p : ℕ}
    (hp : p ∈ characterDegreePrimes G) : p ∣ Nat.card G := by
  obtain ⟨_, d, hd, hpd⟩ := hp
  exact dvd_trans hpd (dvd_card_of_mem_characterDegreeSet hd)

/-- For a finite group `G`, `characterDegreePrimes G` is finite. -/
theorem finite_characterDegreePrimes [Finite G] : (characterDegreePrimes G).Finite := by
  refine (Nat.card G).primeFactors.finite_toSet.subset ?_
  intro p hp
  rw [Finset.mem_coe, Nat.mem_primeFactors]
  exact ⟨prime_of_mem_characterDegreePrimes hp, dvd_card_of_mem_characterDegreePrimes hp,
    Nat.card_pos.ne'⟩

variable (G) in
/-- The character degree graph `\Delta(G)` of a group `G`: vertices are primes in
`characterDegreePrimes G`, and distinct vertices `p, q` are adjacent iff `p * q` divides some
irreducible character degree `d \in \mathrm{cd}(G)`. -/
def characterDegreeGraph : SimpleGraph (characterDegreePrimes G) where
  Adj u v := (u : ℕ) ≠ (v : ℕ) ∧ ∃ d ∈ characterDegreeSet G, (u : ℕ) * (v : ℕ) ∣ d
  symm := ⟨fun u v ⟨hne, d, hd, hdvd⟩ ↦ ⟨hne.symm, d, hd, mul_comm (u : ℕ) (v : ℕ) ▸ hdvd⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

variable (G) in
/-- Definitional expansion of `characterDegreeGraph`. -/
theorem characterDegreeGraph_def :
    characterDegreeGraph G =
      { Adj := fun u v : characterDegreePrimes G ↦
          (u : ℕ) ≠ (v : ℕ) ∧ ∃ d ∈ characterDegreeSet G, (u : ℕ) * (v : ℕ) ∣ d
        symm := ⟨fun u v ⟨hne, d, hd, hdvd⟩ ↦ ⟨hne.symm, d, hd, mul_comm (u : ℕ) (v : ℕ) ▸ hdvd⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  (rfl)

/-- Adjacency characterization for `characterDegreeGraph`. -/
@[simp]
theorem characterDegreeGraph_adj_iff {u v : characterDegreePrimes G} :
    (characterDegreeGraph G).Adj u v ↔
      (u : ℕ) ≠ (v : ℕ) ∧ ∃ d ∈ characterDegreeSet G, (u : ℕ) * (v : ℕ) ∣ d :=
  (Iff.rfl)

/-- Equivalent divisibility form of adjacency in `characterDegreeGraph`: distinct primes `u, v` are
adjacent iff some `d \in \mathrm{cd}(G)` is divisible by both `u` and `v`. -/
theorem characterDegreeGraph_adj_iff_dvd_and_dvd {u v : characterDegreePrimes G} :
    (characterDegreeGraph G).Adj u v ↔
      (u : ℕ) ≠ (v : ℕ) ∧ ∃ d ∈ characterDegreeSet G, (u : ℕ) ∣ d ∧ (v : ℕ) ∣ d := by
  rw [characterDegreeGraph_adj_iff]
  refine and_congr_right fun hne ↦ exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
  · rintro ⟨hu, hv⟩
    have hcop : Nat.Coprime (u : ℕ) (v : ℕ) :=
      (Nat.coprime_primes u.2.1 v.2.1).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hu hv

end CharacterDegreeGraph

section PalfyCondition

variable {V : Type*} (Γ : SimpleGraph V)

/-- Pálfy's condition on a simple graph `Γ`: the complement graph `Γᶜ` is triangle-free
(`Γᶜ.CliqueFree 3`), equivalently among any three distinct vertices of `Γ` at least two are
adjacent. -/
def SatisfiesPalfyCondition : Prop :=
  Γᶜ.CliqueFree 3

/-- Definitional expansion of `SatisfiesPalfyCondition`. -/
theorem satisfiesPalfyCondition_def :
    SatisfiesPalfyCondition Γ = Γᶜ.CliqueFree 3 :=
  (rfl)

/-- `SatisfiesPalfyCondition Γ` holds iff `Γ` has no independent set of size `3`. -/
@[simp]
theorem satisfiesPalfyCondition_iff_indepSetFree :
    SatisfiesPalfyCondition Γ ↔ Γ.IndepSetFree 3 := by
  rw [satisfiesPalfyCondition_def, SimpleGraph.cliqueFree_compl]

/-- Three-vertex characterization of Pálfy's condition: for any three distinct vertices `u, v, w`,
at least two are adjacent in `Γ`. -/
theorem satisfiesPalfyCondition_iff_three_vertices :
    SatisfiesPalfyCondition Γ ↔
      ∀ u v w : V, u ≠ v → v ≠ w → u ≠ w → Γ.Adj u v ∨ Γ.Adj v w ∨ Γ.Adj u w := by
  classical
  rw [satisfiesPalfyCondition_iff_indepSetFree]
  constructor
  · intro h u v w huv hvw huw
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨huv', hvw', huw'⟩
    have hind : Γ.IsIndepSet ({u, v, w} : Finset V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact huv'
      · exact huw'
      · exact fun h ↦ huv' h.symm
      · exact (hxy rfl).elim
      · exact hvw'
      · exact fun h ↦ huw' h.symm
      · exact fun h ↦ hvw' h.symm
      · exact (hxy rfl).elim
    have hcard : ({u, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
      simp [huv, huw]
    exact h {u, v, w} ⟨hind, hcard⟩
  · intro h s hs
    have hcard : s.card = 3 := hs.card_eq
    obtain ⟨u, v, w, huv, hvw, huw, rfl⟩ := Finset.card_eq_three.mp hcard
    have hind := hs.isIndepSet
    have hu_mem : u ∈ ({u, v, w} : Finset V) := by simp
    have hv_mem : v ∈ ({u, v, w} : Finset V) := by simp
    have hw_mem : w ∈ ({u, v, w} : Finset V) := by simp
    rcases h u v w huv huw hvw with hadj | hadj | hadj
    · exact hind hu_mem hv_mem huv hadj
    · exact hind hv_mem hw_mem huw hadj
    · exact hind hu_mem hw_mem hvw hadj

variable {Γ}

/-- A disconnected graph on a nonempty vertex type satisfying Pálfy's condition admits a bijection
from `Γ.ConnectedComponent` to `Bool`, so it has exactly two connected components. -/
theorem exists_equiv_bool_connectedComponent_of_palfy [Nonempty V]
    (hP : SatisfiesPalfyCondition Γ) (hdisc : ¬ Γ.Connected) :
    Nonempty (Γ.ConnectedComponent ≃ Bool) := by
  classical
  have hpre : ¬ Γ.Preconnected := fun hp ↦ hdisc ⟨hp⟩
  rw [SimpleGraph.Preconnected] at hpre
  push Not at hpre
  obtain ⟨u, v, huv⟩ := hpre
  have hmk_ne : Γ.connectedComponentMk u ≠ Γ.connectedComponentMk v := by
    intro heq
    exact huv (SimpleGraph.ConnectedComponent.exact heq)
  have htwo : ∀ C : Γ.ConnectedComponent,
      C = Γ.connectedComponentMk u ∨ C = Γ.connectedComponentMk v := by
    intro C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h w =>
      by_contra hneither
      push Not at hneither
      obtain ⟨hCu, hCv⟩ := hneither
      have huw : ¬ Γ.Reachable u w := fun hr ↦ hCu (SimpleGraph.ConnectedComponent.sound hr).symm
      have hvw : ¬ Γ.Reachable v w := fun hr ↦ hCv (SimpleGraph.ConnectedComponent.sound hr).symm
      have huv_ne : u ≠ v := fun h ↦ huv (h ▸ SimpleGraph.Reachable.refl u)
      have hvw_ne : v ≠ w := fun h ↦ hvw (h ▸ SimpleGraph.Reachable.refl v)
      have huw_ne : u ≠ w := fun h ↦ huw (h ▸ SimpleGraph.Reachable.refl u)
      have hadj := (satisfiesPalfyCondition_iff_three_vertices Γ).mp hP u v w huv_ne hvw_ne huw_ne
      rcases hadj with h1 | h2 | h3
      · exact huv h1.reachable
      · exact hvw h2.reachable
      · exact huw h3.reachable
  let f : Γ.ConnectedComponent → Bool := fun C ↦ decide (C = Γ.connectedComponentMk u)
  refine ⟨Equiv.ofBijective f ⟨fun C₁ C₂ hC ↦ ?_, fun b ↦ ?_⟩⟩
  · rcases htwo C₁ with rfl | rfl <;> rcases htwo C₂ with rfl | rfl
    · rfl
    · simp [f, hmk_ne.symm] at hC
    · simp [f, hmk_ne.symm] at hC
    · rfl
  · cases b
    · exact ⟨Γ.connectedComponentMk v, by simp [f, hmk_ne.symm]⟩
    · exact ⟨Γ.connectedComponentMk u, by simp [f]⟩

/-- A disconnected graph on a nonempty vertex type satisfying Pálfy's condition has exactly
two connected components (`Nat.card Γ.ConnectedComponent = 2`). -/
theorem card_connectedComponent_eq_two_of_palfy [Nonempty V]
    (hP : SatisfiesPalfyCondition Γ) (hdisc : ¬ Γ.Connected) :
    Nat.card Γ.ConnectedComponent = 2 := by
  obtain ⟨e⟩ := exists_equiv_bool_connectedComponent_of_palfy hP hdisc
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Fintype cardinality version of `card_connectedComponent_eq_two_of_palfy`. -/
theorem fintype_card_connectedComponent_eq_two_of_palfy [Nonempty V]
    [Fintype Γ.ConnectedComponent] (hP : SatisfiesPalfyCondition Γ) (hdisc : ¬ Γ.Connected) :
    Fintype.card Γ.ConnectedComponent = 2 := by
  rw [← Nat.card_eq_fintype_card]
  exact card_connectedComponent_eq_two_of_palfy hP hdisc

/-- In a disconnected graph satisfying Pálfy's condition, every connected component is a clique
(complete induced subgraph). -/
theorem isClique_connectedComponent_supp_of_palfy
    (hP : SatisfiesPalfyCondition Γ) (hdisc : ¬ Γ.Connected)
    (C : Γ.ConnectedComponent) : Γ.IsClique C.supp := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h u =>
    have : Nonempty V := ⟨u⟩
    have htwo := card_connectedComponent_eq_two_of_palfy hP hdisc
    have hex : ∃ D : Γ.ConnectedComponent, D ≠ Γ.connectedComponentMk u := by
      by_contra hall
      push Not at hall
      let _ : Unique Γ.ConnectedComponent :=
        { default := Γ.connectedComponentMk u
          uniq := hall }
      rw [Nat.card_unique] at htwo
      omega
    obtain ⟨D, hD⟩ := hex
    induction D using SimpleGraph.ConnectedComponent.ind with
    | h w =>
      intro x hx y hy hxy
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx hy
      have hxw : ¬ Γ.Reachable x w := by
        intro hr
        apply hD
        rw [← hx, SimpleGraph.ConnectedComponent.sound hr]
      have hyw : ¬ Γ.Reachable y w := by
        intro hr
        apply hD
        rw [← hy, SimpleGraph.ConnectedComponent.sound hr]
      have hxw_ne : x ≠ w := fun h ↦ hxw (h ▸ SimpleGraph.Reachable.refl x)
      have hyw_ne : y ≠ w := fun h ↦ hyw (h ▸ SimpleGraph.Reachable.refl y)
      rcases (satisfiesPalfyCondition_iff_three_vertices Γ).mp hP x y w hxy hyw_ne hxw_ne with
        h1 | h2 | h3
      · exact h1
      · exact (hyw h2.reachable).elim
      · exact (hxw h3.reachable).elim

/-- Induced-graph completeness form of `isClique_connectedComponent_supp_of_palfy`: each
connected component's induced graph `C.toSimpleGraph` is the complete graph `⊤`. -/
theorem connectedComponent_toSimpleGraph_eq_top_of_palfy
    (hP : SatisfiesPalfyCondition Γ) (hdisc : ¬ Γ.Connected)
    (C : Γ.ConnectedComponent) : C.toSimpleGraph = ⊤ := by
  rw [SimpleGraph.ConnectedComponent.toSimpleGraph, SimpleGraph.induce_eq_top]
  exact isClique_connectedComponent_supp_of_palfy hP hdisc C

/-- Conversely, any graph with at most two connected components, each of which is complete,
satisfies Pálfy's condition. -/
theorem satisfiesPalfyCondition_of_card_connectedComponent_le_two
    (hcard : Nat.card Γ.ConnectedComponent ≤ 2) [Finite Γ.ConnectedComponent]
    (hclique : ∀ C : Γ.ConnectedComponent, Γ.IsClique C.supp) :
    SatisfiesPalfyCondition Γ := by
  rw [satisfiesPalfyCondition_iff_three_vertices]
  intro u v w huv hvw huw
  by_cases huvc : Γ.connectedComponentMk u = Γ.connectedComponentMk v
  · exact Or.inl (hclique (Γ.connectedComponentMk v) huvc rfl huv)
  · by_cases hvwc : Γ.connectedComponentMk v = Γ.connectedComponentMk w
    · exact Or.inr (Or.inl (hclique (Γ.connectedComponentMk w) hvwc rfl hvw))
    · by_cases huwc : Γ.connectedComponentMk u = Γ.connectedComponentMk w
      · exact Or.inr (Or.inr (hclique (Γ.connectedComponentMk w) huwc rfl huw))
      · exfalso
        have hinj : Function.Injective
            (fun x : Fin 3 ↦ Γ.connectedComponentMk (![u, v, w] x)) := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact (huvc hij).elim
          · exact (huwc hij).elim
          · exact (huvc hij.symm).elim
          · rfl
          · exact (hvwc hij).elim
          · exact (huwc hij.symm).elim
          · exact (hvwc hij.symm).elim
          · rfl
        have hle := Nat.card_le_card_of_injective _ hinj
        rw [Nat.card_fin] at hle
        omega

end PalfyCondition

section PalfyInequality

/-- Pálfy's inequality for a pair `(a, b)` of component sizes with `1 ≤ a ≤ b`:
`b ≥ 2^a - 1`. -/
def SatisfiesPalfyInequality (a b : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ 2 ^ a - 1 ≤ b

/-- Definitional expansion of `SatisfiesPalfyInequality`. -/
theorem satisfiesPalfyInequality_def (a b : ℕ) :
    SatisfiesPalfyInequality a b = (1 ≤ a ∧ a ≤ b ∧ 2 ^ a - 1 ≤ b) :=
  (rfl)

private lemma le_two_pow_sub_one (a : ℕ) : a ≤ 2 ^ a - 1 := by
  have hlt : a < 2 ^ a := Nat.lt_two_pow_self
  omega

/-- Simplified characterization of `SatisfiesPalfyInequality`: since `a ≤ 2 ^ a - 1` for all
`a`, the bound `a ≤ b` is redundant once `1 ≤ a` and `2 ^ a - 1 ≤ b`. -/
@[simp]
theorem satisfiesPalfyInequality_iff {a b : ℕ} :
    SatisfiesPalfyInequality a b ↔ 1 ≤ a ∧ 2 ^ a - 1 ≤ b := by
  refine ⟨fun ⟨ha, _, hb⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, ?_, hb⟩⟩
  exact le_trans (le_two_pow_sub_one a) hb

end PalfyInequality

section SymmetricFourWitness

private theorem symmetricGroupFour_characterDegreeSet_eq :
    characterDegreeSet (Equiv.Perm (Fin 4)) = {1, 2, 3} := by
  have hspec := TauCeti.isCharacterTableSpec_symmetricGroupFour
  obtain ⟨σ, hσ⟩ := TauCeti.characterTable_unique_rows hspec
  let e5 : Fin 5 ≃ TauCeti.SymmetricGroupFourClassIndex :=
    (finCongr TauCeti.numClasses_symmetricGroupFourClassData).symm
  let eC : Fin 5 ≃ Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 4)))) :=
    e5.trans (finCongr TauCeti.symmetricGroupFourClassData.numClasses_eq_card_conjClasses)
  have hdeg : ∀ k : Fin 5,
      TauCeti.characterDegree ℂ (G := Equiv.Perm (Fin 4)) (σ (eC k)) =
        TauCeti.symmetricGroupFourCharacterDegrees (e5 k) := by
    intro k
    let d := TauCeti.symmetricGroupFourClassData
    have h1 := congrFun (congrFun hσ (eC k)) (ConjClasses.mk 1)
    simp only [Matrix.submatrix_apply, id_eq, TauCeti.characterTable_one] at h1
    have h2 : d.complexTableOfInteger TauCeti.symmetricGroupFourCharacterTable (eC k)
        (ConjClasses.mk (1 : Equiv.Perm (Fin 4))) =
        ((TauCeti.symmetricGroupFourCharacterDegrees (e5 k) : ℕ) : ℂ) := by
      change d.complexTableOfInteger TauCeti.symmetricGroupFourCharacterTable
        (finCongr d.numClasses_eq_card_conjClasses (e5 k))
        (ConjClasses.mk (1 : Equiv.Perm (Fin 4))) = _
      rw [← d.classOf_index (1 : Equiv.Perm (Fin 4)),
        TauCeti.ClassData.complexTableOfInteger_apply_classOf,
        TauCeti.isIntegerCharacterTableSpec_symmetricGroupFour.table_index_one]
      simp
    have h3 : (TauCeti.characterDegree ℂ (G := Equiv.Perm (Fin 4)) (σ (eC k)) : ℂ) =
        (TauCeti.symmetricGroupFourCharacterDegrees (e5 k) : ℂ) := h1.symm.trans h2
    exact_mod_cast h3
  have hdeg_vals : ∀ k : Fin 5,
      TauCeti.characterDegree ℂ (G := Equiv.Perm (Fin 4)) (σ (eC k)) = ![1, 1, 2, 3, 3] k := by
    intro k
    rw [hdeg k, TauCeti.symmetricGroupFourCharacterDegrees_apply]
    fin_cases k <;> rfl
  rw [characterDegreeSet_eq_range_characterDegree]
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have hval := hdeg_vals (eC.symm (σ.symm i))
    simp only [Equiv.apply_symm_apply] at hval
    rw [hval]
    generalize eC.symm (σ.symm i) = k
    fin_cases k <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨σ (eC 0), by simpa using hdeg_vals 0⟩
    · exact ⟨σ (eC 2), by simpa using hdeg_vals 2⟩
    · exact ⟨σ (eC 3), by simpa using hdeg_vals 3⟩

private theorem symmetricGroupFour_characterDegreePrimes_eq :
    characterDegreePrimes (Equiv.Perm (Fin 4)) = {2, 3} := by
  ext p
  simp only [mem_characterDegreePrimes_iff, symmetricGroupFour_characterDegreeSet_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, d, rfl | rfl | rfl, hpd⟩
    · exact (hp.not_dvd_one hpd).elim
    · left
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd
    · right
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpd
  · rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, 2, Or.inr (Or.inl rfl), dvd_rfl⟩
    · exact ⟨Nat.prime_three, 3, Or.inr (Or.inr rfl), dvd_rfl⟩

/-- Non-degenerate finite solvable group witness: `S₄ = Equiv.Perm (Fin 4)` is finite and
solvable, its irreducible character degrees are `{1, 2, 3}`, its prime set is `{2, 3}`, and its
character degree graph `\Delta(S₄)` has no edges, satisfies Pálfy's condition, is disconnected
with two complete components of size `1`, and its component size pair `(1, 1)` satisfies Pálfy's
inequality. -/
theorem symmetricGroupFour_characterDegreeGraph_witness :
    Group.IsSolvable (Equiv.Perm (Fin 4)) ∧
      characterDegreeSet (Equiv.Perm (Fin 4)) = {1, 2, 3} ∧
      characterDegreePrimes (Equiv.Perm (Fin 4)) = {2, 3} ∧
      characterDegreeGraph (Equiv.Perm (Fin 4)) = ⊥ ∧
      SatisfiesPalfyCondition (characterDegreeGraph (Equiv.Perm (Fin 4))) ∧
      ¬ (characterDegreeGraph (Equiv.Perm (Fin 4))).Connected ∧
      Nat.card (characterDegreeGraph (Equiv.Perm (Fin 4))).ConnectedComponent = 2 ∧
      SatisfiesPalfyInequality 1 1 := by
  have hsolv : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
    apply Equiv.Perm.isSolvable
    rw [Nat.card_fin]
  have hcd := symmetricGroupFour_characterDegreeSet_eq
  have hrho := symmetricGroupFour_characterDegreePrimes_eq
  have hbot : characterDegreeGraph (Equiv.Perm (Fin 4)) = ⊥ := by
    ext u v
    simp only [characterDegreeGraph_adj_iff, hcd, Set.mem_insert_iff, Set.mem_singleton_iff,
      SimpleGraph.bot_adj, iff_false, not_and]
    intro huv ⟨d, hd, hmul⟩
    have hu : (u : ℕ) = 2 ∨ (u : ℕ) = 3 := by
      have hu' : (u : ℕ) ∈ ({2, 3} : Set ℕ) := hrho ▸ u.2
      simpa using hu'
    have hv : (v : ℕ) = 2 ∨ (v : ℕ) = 3 := by
      have hv' : (v : ℕ) ∈ ({2, 3} : Set ℕ) := hrho ▸ v.2
      simpa using hv'
    have h6 : (u : ℕ) * (v : ℕ) = 6 := by
      rcases hu with hu2 | hu3 <;> rcases hv with hv2 | hv3
      · exact (huv (hu2.trans hv2.symm)).elim
      · rw [hu2, hv3]
      · rw [hu3, hv2]
      · exact (huv (hu3.trans hv3.symm)).elim
    rw [h6] at hmul
    rcases hd with rfl | rfl | rfl <;> omega
  have hnt : Nontrivial (characterDegreePrimes (Equiv.Perm (Fin 4))) := by
    refine ⟨⟨⟨2, hrho ▸ Set.mem_insert 2 {3}⟩, ⟨3, hrho ▸ Set.mem_insert_of_mem 2 rfl⟩, ?_⟩⟩
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have hdisc : ¬ (characterDegreeGraph (Equiv.Perm (Fin 4))).Connected := by
    rw [hbot]
    intro hconn
    exact SimpleGraph.not_preconnected_bot hconn.preconnected
  have hpalfy : SatisfiesPalfyCondition (characterDegreeGraph (Equiv.Perm (Fin 4))) := by
    rw [hbot, satisfiesPalfyCondition_iff_indepSetFree]
    intro s hs
    have hsub : (s.image Subtype.val) ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨v, _, rfl⟩ := hp
      have hv' : (v : ℕ) ∈ ({2, 3} : Set ℕ) := hrho ▸ v.2
      simpa using hv'
    have hcard_le : s.card ≤ 2 := by
      rw [← Finset.card_image_of_injective s Subtype.val_injective]
      exact (Finset.card_le_card hsub).trans (by decide)
    have := hs.card_eq
    omega
  have hcard2 := card_connectedComponent_eq_two_of_palfy hpalfy hdisc
  refine ⟨hsolv, hcd, hrho, hbot, hpalfy, hdisc, hcard2, ?_⟩
  simp [SatisfiesPalfyInequality]

end SymmetricFourWitness

end Papers.arxiv_2504_01158
