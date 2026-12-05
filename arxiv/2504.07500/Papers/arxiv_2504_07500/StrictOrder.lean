module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javad-Kalbasi, Shahrokh Valaee,
   "Energy-Efficient UAV Replacement in Software-Defined UAV Networks", arXiv:2504.07500 (v1),
   https://arxiv.org/abs/2504.07500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Tournament
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Binary Relations, Strict Total Orderings, Tournaments, and Longest Directed Paths

This module formalizes binary relations, their canonical directed graph representations, strict
total ordering relations, their characterization as transitive tournaments, the bijection between
strict total orderings on `Fin N` and permutations `Equiv.Perm (Fin N)`, and the uniqueness of the
longest directed path inducing the linear hierarchy from Section III of Mohammad Javad-Kalbasi and
Shahrokh Valaee, *"Energy-Efficient UAV Replacement in Software-Defined UAV Networks"*,
arXiv:2504.07500v1.

All proofs are carried out under standard Lean axioms.

## Main declarations

* `BinaryRel`, `relDigraph`, `relDigraph_adj`, `arcSet_relDigraph`, `relDigraph_arcSet`,
  `relDigraphEquiv`:
  binary relations on a vertex type `α` and their canonical equivalence with `Digraph α`.
* `IsStrictTotalOrderRel`, `isStrictTotalOrderRel_iff`, `IsStrictTotalOrderRel.ne_of_mem`,
  `IsStrictTotalOrderRel.exactly_one_edge`, `isStrictTotalOrderRel_iff_isStrictTotalOrder`,
  `isStrictTotalOrderRel_iff_isTournament_and_isTrans`:
  strict total ordering relations (irreflexive, comparable on distinct elements, asymmetric, and
  transitive) and their equivalence with Mathlib's `IsStrictTotalOrder` and with transitive
  tournaments (`Digraph.IsTournament ∧ IsTrans`).
* `strictOrderOfPerm`, `isStrictTotalOrderRel_strictOrderOfPerm`,
  `strictOrderOfPerm_castSucc_succ`, `exists_perm_of_isStrictTotalOrderRel`,
  `strictOrderOfPerm_injective`, `existsUnique_perm_of_isStrictTotalOrderRel`:
  the bijection between strict total ordering relations on `Fin N` and linear hierarchy
  permutations `π : Equiv.Perm (Fin N)`.
* `isPath_arrowWalk_of_isStrictTotalOrderRel`, `arrowWalk_length_le_pred`,
  `chain_length_le_of_isStrictTotalOrderRel`, `chain_eq_ofFn_of_length_eq`,
  `exists_longest_arrowWalk_of_strictOrderOfPerm`, `longest_arrowWalk_vertices_eq`:
  every directed walk in the digraph of a strict total ordering relation is a simple path of at
  most `N` vertices, and there is a unique longest directed path of `N` vertices whose vertex list
  equals `List.ofFn π`.

## Source correspondence

* Section III (`\label{formsec}`), Definition 1: `BinaryRel`, `relDigraph`, `relDigraph_adj`,
  `arcSet_relDigraph`, `relDigraph_arcSet`, `relDigraphEquiv`.
* Section III, Definition 2: `IsStrictTotalOrderRel`, `isStrictTotalOrderRel_iff`,
  `IsStrictTotalOrderRel.ne_of_mem`, `IsStrictTotalOrderRel.exactly_one_edge`,
  `isStrictTotalOrderRel_iff_isStrictTotalOrder`,
  `isStrictTotalOrderRel_iff_isTournament_and_isTrans`.
* Section III, linear hierarchy and longest directed path characterization:
  `strictOrderOfPerm`, `exists_perm_of_isStrictTotalOrderRel`, `strictOrderOfPerm_injective`,
  `existsUnique_perm_of_isStrictTotalOrderRel`, `isPath_arrowWalk_of_isStrictTotalOrderRel`,
  `arrowWalk_length_le_pred`, `chain_length_le_of_isStrictTotalOrderRel`,
  `chain_eq_ofFn_of_length_eq`, `exists_longest_arrowWalk_of_strictOrderOfPerm`,
  `longest_arrowWalk_vertices_eq`.
-/

public section

namespace Papers.arxiv_2504_07500

/-! ### Binary Relations and Directed Graph Representation -/

/-- A binary relation $\mathbb{R}$ on a vertex set $\alpha$ is a subset of
$\alpha \times \alpha$. -/
abbrev BinaryRel (α : Type*) : Type _ := Set (α × α)

/-- The directed graph representation of a binary relation `R` on `α`, having a directed arc from
`a` to `b` if and only if `(a, b) ∈ R`. -/
@[expose] def relDigraph {α : Type*} (R : Set (α × α)) : Digraph α :=
  ⟨fun a b ↦ (a, b) ∈ R⟩

/-- Adjacency in `relDigraph R` is membership in the relation `R`. -/
@[simp, grind =]
theorem relDigraph_adj {α : Type*} (R : Set (α × α)) (a b : α) :
    (relDigraph R).Adj a b ↔ (a, b) ∈ R :=
  Iff.rfl

/-- The arc set of `relDigraph R` recovers the binary relation `R`. -/
@[simp, grind =]
theorem arcSet_relDigraph {α : Type*} (R : Set (α × α)) :
    (relDigraph R).arcSet = R := by
  ext ⟨a, b⟩
  simp

/-- Building `relDigraph` from the arc set of a digraph `D` recovers `D`. -/
@[simp, grind =]
theorem relDigraph_arcSet {α : Type*} (D : Digraph α) :
    relDigraph D.arcSet = D := by
  ext a b
  simp

/-- Canonical equivalence between binary relations `Set (α × α)` and directed graphs
`Digraph α`. -/
def relDigraphEquiv (α : Type*) : Set (α × α) ≃ Digraph α where
  toFun := relDigraph
  invFun := Digraph.arcSet
  left_inv := arcSet_relDigraph
  right_inv := relDigraph_arcSet

/-- Forward evaluation of `relDigraphEquiv`. -/
@[simp]
theorem relDigraphEquiv_apply {α : Type*} (R : Set (α × α)) :
    relDigraphEquiv α R = relDigraph R := by
  rfl

/-- Inverse evaluation of `relDigraphEquiv`. -/
@[simp]
theorem relDigraphEquiv_symm_apply {α : Type*} (D : Digraph α) :
    (relDigraphEquiv α).symm D = D.arcSet := by
  rfl

/-! ### Strict Total Ordering Relations and Transitive Tournaments -/

/-- A binary relation `R` on `α` is a strict total ordering relation if it is irreflexive,
comparable on distinct elements, asymmetric, and transitive. -/
structure IsStrictTotalOrderRel {α : Type*} (R : Set (α × α)) : Prop where
  /-- Irreflexivity: `(a, a) ∉ R` for every `a`. -/
  irrefl : ∀ a : α, (a, a) ∉ R
  /-- Comparability of distinct elements: `(a, b) ∈ R` or `(b, a) ∈ R` whenever `a ≠ b`. -/
  comparable : ∀ a b : α, a ≠ b → (a, b) ∈ R ∨ (b, a) ∈ R
  /-- Asymmetry: `(a, b) ∈ R` implies `(b, a) ∉ R`. -/
  asymm : ∀ a b : α, (a, b) ∈ R → (b, a) ∉ R
  /-- Transitivity: `(a, b) ∈ R` and `(b, c) ∈ R` imply `(a, c) ∈ R`. -/
  trans : ∀ a b c : α, (a, b) ∈ R → (b, c) ∈ R → (a, c) ∈ R

/-- Characterization of `IsStrictTotalOrderRel` in terms of its four defining properties. -/
theorem isStrictTotalOrderRel_iff {α : Type*} (R : Set (α × α)) :
    IsStrictTotalOrderRel R ↔
      (∀ a : α, (a, a) ∉ R) ∧
      (∀ a b : α, a ≠ b → (a, b) ∈ R ∨ (b, a) ∈ R) ∧
      (∀ a b : α, (a, b) ∈ R → (b, a) ∉ R) ∧
      (∀ a b c : α, (a, b) ∈ R → (b, c) ∈ R → (a, c) ∈ R) :=
  ⟨fun h ↦ ⟨h.irrefl, h.comparable, h.asymm, h.trans⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Any directed edge in a strict total ordering relation connects distinct vertices. -/
theorem IsStrictTotalOrderRel.ne_of_mem {α : Type*} {R : Set (α × α)}
    (hR : IsStrictTotalOrderRel R) {a b : α} (hab : (a, b) ∈ R) : a ≠ b := by
  rintro rfl
  exact hR.irrefl a hab

/-- Tournament property of a strict total ordering relation: between any two distinct vertices `a`
and `b`, there is a directed edge in exactly one direction. -/
theorem IsStrictTotalOrderRel.exactly_one_edge {α : Type*} {R : Set (α × α)}
    (hR : IsStrictTotalOrderRel R) {a b : α} (hab : a ≠ b) :
    ((a, b) ∈ R ∧ (b, a) ∉ R) ∨ ((b, a) ∈ R ∧ (a, b) ∉ R) := by
  rcases hR.comparable a b hab with h | h
  · exact Or.inl ⟨h, hR.asymm a b h⟩
  · exact Or.inr ⟨h, hR.asymm b a h⟩

/-- Equivalence between `IsStrictTotalOrderRel R` and Mathlib's `IsStrictTotalOrder` typeclass on
the binary predicate `fun a b ↦ (a, b) ∈ R`. -/
theorem isStrictTotalOrderRel_iff_isStrictTotalOrder {α : Type*} (R : Set (α × α)) :
    IsStrictTotalOrderRel R ↔ IsStrictTotalOrder α (fun a b ↦ (a, b) ∈ R) := by
  constructor
  · intro hR
    refine
      { trichotomous := fun a b hab hba ↦ ?_
        irrefl := hR.irrefl
        trans := hR.trans }
    by_contra hne
    rcases hR.comparable a b hne with h | h
    · exact hab h
    · exact hba h
  · intro h
    refine
      { irrefl := fun a ↦ irrefl_of (fun x y ↦ (x, y) ∈ R) a
        comparable := fun a b hab ↦ ?_
        asymm := fun a b hab ↦ asymm_of (fun x y ↦ (x, y) ∈ R) hab
        trans := fun a b c hab hbc ↦ trans_of (fun x y ↦ (x, y) ∈ R) hab hbc }
    rcases trichotomous_of (fun x y ↦ (x, y) ∈ R) a b with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact absurd rfl hab
    · exact Or.inr hgt

/-- A binary relation `R` is a strict total ordering relation if and only if its directed graph
`relDigraph R` is a transitive tournament. -/
theorem isStrictTotalOrderRel_iff_isTournament_and_isTrans {α : Type*} (R : Set (α × α)) :
    IsStrictTotalOrderRel R ↔ (relDigraph R).IsTournament ∧ IsTrans α (relDigraph R).Adj := by
  constructor
  · intro hR
    refine ⟨?_, ⟨fun a b c hab hbc ↦ hR.trans a b c hab hbc⟩⟩
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
    refine ⟨fun a ↦ hR.irrefl a, fun u v hne ↦ ⟨fun huv ↦ hR.asymm u v huv, fun hvu ↦ ?_⟩⟩
    rcases hR.comparable u v hne with h | h
    · exact h
    · exact absurd h hvu
  · rintro ⟨hT, hTrans⟩
    refine
      { irrefl := fun a ↦ hT.isLoopless.not_adj_self a
        comparable := fun a b hab ↦ hT.adj_or_adj hab
        asymm := fun a b hab ↦ ?_
        trans := fun a b c hab hbc ↦ hTrans.trans a b c hab hbc }
    have hne : a ≠ b := hT.isLoopless.ne_of_adj hab
    exact (hT.adj_iff_not_adj hne).mp hab

/-! ### Finite Linear Hierarchy and Permutation Bijection -/

/-- The strict total ordering relation on `Fin N` induced by a hierarchy permutation
`π : Equiv.Perm (Fin N)`, where `π k` is the `k`-th element in the linear hierarchy
$\pi(0) \to \pi(1) \to \cdots \to \pi(N-1)$. -/
@[expose] def strictOrderOfPerm {N : ℕ} (π : Equiv.Perm (Fin N)) : Set (Fin N × Fin N) :=
  {p | π.symm p.1 < π.symm p.2}

/-- Decidability of membership in `strictOrderOfPerm π`. -/
instance instDecidableMemStrictOrderOfPerm {N : ℕ} (π : Equiv.Perm (Fin N))
    (p : Fin N × Fin N) : Decidable (p ∈ strictOrderOfPerm π) :=
  inferInstanceAs (Decidable (π.symm p.1 < π.symm p.2))

/-- Membership in `strictOrderOfPerm π` compares positions under `π.symm`. -/
@[simp, grind =]
theorem mem_strictOrderOfPerm_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (u v : Fin N) :
    (u, v) ∈ strictOrderOfPerm π ↔ π.symm u < π.symm v :=
  Iff.rfl

/-- For every permutation `π : Equiv.Perm (Fin N)`, `strictOrderOfPerm π` is a strict total
ordering relation. -/
theorem isStrictTotalOrderRel_strictOrderOfPerm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    IsStrictTotalOrderRel (strictOrderOfPerm π) where
  irrefl a := lt_irrefl (π.symm a)
  comparable a b hab := lt_or_gt_of_ne (π.symm.injective.ne hab)
  asymm a b hab := by
    simp only [mem_strictOrderOfPerm_iff] at hab ⊢
    exact lt_asymm hab
  trans a b c hab hbc := by
    simp only [mem_strictOrderOfPerm_iff] at hab hbc ⊢
    exact lt_trans hab hbc

/-- Consecutive elements `π k.castSucc` and `π k.succ` along the hierarchy permutation `π` are
connected by a directed edge in `strictOrderOfPerm π`. -/
theorem strictOrderOfPerm_castSucc_succ {N : ℕ} (π : Equiv.Perm (Fin (N + 1))) (k : Fin N) :
    (π k.castSucc, π k.succ) ∈ strictOrderOfPerm π := by
  simp

/-- In a strict total ordering relation `R` on `Fin N`, the number of strict predecessors of any
element `u` is strictly less than `N`. -/
private theorem card_filter_lt_of_isStrictTotalOrderRel {N : ℕ} {R : Set (Fin N × Fin N)}
    (hR : IsStrictTotalOrderRel R) [DecidablePred (· ∈ R)] (u : Fin N) :
    (Finset.univ.filter (fun v : Fin N ↦ (v, u) ∈ R)).card < N := by
  have hss : Finset.univ.filter (fun v : Fin N ↦ (v, u) ∈ R) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro hAll
    have hu : u ∈ Finset.univ := Finset.mem_univ u
    rw [← hAll, Finset.mem_filter] at hu
    exact hR.irrefl u hu.2
  simpa using Finset.card_lt_card hss

/-- In a strict total ordering relation `R` on `Fin N`, if `(u, v) ∈ R`, then `u` has strictly
fewer predecessors than `v`. -/
private theorem card_filter_strictMono_of_isStrictTotalOrderRel {N : ℕ} {R : Set (Fin N × Fin N)}
    (hR : IsStrictTotalOrderRel R) [DecidablePred (· ∈ R)] {u v : Fin N} (huv : (u, v) ∈ R) :
    (Finset.univ.filter (fun w : Fin N ↦ (w, u) ∈ R)).card <
      (Finset.univ.filter (fun w : Fin N ↦ (w, v) ∈ R)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ w, hR.trans w u v hw.2 huv⟩
  · intro hEq
    have hu : u ∈ Finset.univ.filter (fun w : Fin N ↦ (w, v) ∈ R) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩
    rw [← hEq, Finset.mem_filter] at hu
    exact hR.irrefl u hu.2

/-- Every strict total ordering relation `R` on `Fin N` is induced by a hierarchy permutation
`π : Equiv.Perm (Fin N)` via `R = strictOrderOfPerm π`. -/
theorem exists_perm_of_isStrictTotalOrderRel {N : ℕ} {R : Set (Fin N × Fin N)}
    (hR : IsStrictTotalOrderRel R) :
    ∃ π : Equiv.Perm (Fin N), R = strictOrderOfPerm π := by
  classical
  let rankFn : Fin N → Fin N := fun u ↦
    ⟨(Finset.univ.filter (fun v : Fin N ↦ (v, u) ∈ R)).card,
      card_filter_lt_of_isStrictTotalOrderRel hR u⟩
  have hRankLt : ∀ u v : Fin N, (u, v) ∈ R ↔ rankFn u < rankFn v := by
    intro u v
    constructor
    · intro huv
      exact card_filter_strictMono_of_isStrictTotalOrderRel hR huv
    · intro hlt
      by_cases huv : u = v
      · subst huv
        exact absurd hlt (lt_irrefl _)
      · rcases hR.comparable u v huv with h | h
        · exact h
        · exact absurd (card_filter_strictMono_of_isStrictTotalOrderRel hR h) (not_lt_of_gt hlt)
  have hInj : Function.Injective rankFn := by
    intro u v huv
    by_contra hne
    rcases hR.comparable u v hne with h | h
    · exact (ne_of_lt ((hRankLt u v).mp h)) huv
    · exact (ne_of_gt ((hRankLt v u).mp h)) huv
  let e : Equiv.Perm (Fin N) :=
    Equiv.ofBijective rankFn ((Fintype.bijective_iff_injective_and_card rankFn).mpr ⟨hInj, rfl⟩)
  refine ⟨e.symm, ?_⟩
  ext ⟨u, v⟩
  change (u, v) ∈ R ↔ e.symm.symm u < e.symm.symm v
  simpa [e] using hRankLt u v

/-- The map `strictOrderOfPerm` from permutations `Equiv.Perm (Fin N)` to strict total ordering
relations on `Fin N` is injective: distinct hierarchy permutations induce distinct strict total
ordering relations. -/
theorem strictOrderOfPerm_injective {N : ℕ} :
    Function.Injective (@strictOrderOfPerm N) := by
  intro π₁ π₂ hEq
  have hOrder : ∀ u v : Fin N, π₁.symm u < π₁.symm v ↔ π₂.symm u < π₂.symm v := by
    intro u v
    have hMem : (u, v) ∈ strictOrderOfPerm π₁ ↔ (u, v) ∈ strictOrderOfPerm π₂ := by
      rw [hEq]
    simpa using hMem
  have hSymmEq : ∀ u : Fin N, π₁.symm u = π₂.symm u := by
    intro u
    have hCard₁ :
        (Finset.univ.filter (fun v : Fin N ↦ π₁.symm v < π₁.symm u)).card = (π₁.symm u).val := by
      have hMap :
          (Finset.univ.filter (fun v : Fin N ↦ π₁.symm v < π₁.symm u)).map π₁.symm.toEmbedding =
            Finset.Iio (π₁.symm u) := by
        ext k
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, Finset.mem_Iio]
        exact ⟨fun ⟨v, hv, hvk⟩ ↦ hvk ▸ hv, fun hk ↦ ⟨π₁ k, by simpa using hk, by simp⟩⟩
      simpa [Fin.card_Iio] using congrArg Finset.card hMap
    have hCard₂ :
        (Finset.univ.filter (fun v : Fin N ↦ π₂.symm v < π₂.symm u)).card = (π₂.symm u).val := by
      have hMap :
          (Finset.univ.filter (fun v : Fin N ↦ π₂.symm v < π₂.symm u)).map π₂.symm.toEmbedding =
            Finset.Iio (π₂.symm u) := by
        ext k
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, Finset.mem_Iio]
        exact ⟨fun ⟨v, hv, hvk⟩ ↦ hvk ▸ hv, fun hk ↦ ⟨π₂ k, by simpa using hk, by simp⟩⟩
      simpa [Fin.card_Iio] using congrArg Finset.card hMap
    ext
    rw [← hCard₁, ← hCard₂]
    congr 1
    ext v
    simp [hOrder v u]
  exact Equiv.symm_bijective.injective (Equiv.ext hSymmEq)

/-- Every strict total ordering relation `R` on `Fin N` is induced by a unique hierarchy
permutation `π : Equiv.Perm (Fin N)`. -/
theorem existsUnique_perm_of_isStrictTotalOrderRel {N : ℕ} {R : Set (Fin N × Fin N)}
    (hR : IsStrictTotalOrderRel R) :
    ∃! π : Equiv.Perm (Fin N), R = strictOrderOfPerm π := by
  obtain ⟨π, hπ⟩ := exists_perm_of_isStrictTotalOrderRel hR
  refine ⟨π, hπ, fun π' hπ' ↦ ?_⟩
  exact strictOrderOfPerm_injective (hπ'.symm.trans hπ)

/-! ### Unique Longest Directed Path and Induced Linear Ordering -/

/-- Any directed chain in the digraph of a strict total ordering relation has pairwise distinct
vertices. -/
theorem nodup_of_isChain_of_isStrictTotalOrderRel {α : Type*} {R : Set (α × α)}
    (hR : IsStrictTotalOrderRel R) {l : List α} (hl : l.IsChain (relDigraph R).Adj) :
    l.Nodup := by
  have : IsTrans α (relDigraph R).Adj := ⟨fun a b c hab hbc ↦ hR.trans a b c hab hbc⟩
  exact hl.pairwise.imp (fun {a b} hab ↦ hR.ne_of_mem hab)

/-- Every directed walk in the digraph of a strict total ordering relation visits distinct
vertices and is therefore a simple directed path. -/
theorem isPath_arrowWalk_of_isStrictTotalOrderRel {α : Type*} {R : Set (α × α)}
    (hR : IsStrictTotalOrderRel R) {s t : α}
    (p : TauCeti.ArrowWalk (relDigraph R).AdjHom s t) :
    p.vertices.Nodup ∧ p.IsPath := by
  have hnd : p.vertices.Nodup :=
    nodup_of_isChain_of_isStrictTotalOrderRel hR ((relDigraph R).isChain_vertices p)
  exact ⟨hnd, (TauCeti.ArrowWalk.isPath_def p).mpr hnd⟩

/-- Every directed chain in the digraph of a strict total ordering relation on `Fin N` has no
duplicate vertices and length at most `N`. -/
theorem chain_length_le_of_isStrictTotalOrderRel {N : ℕ} {R : Set (Fin N × Fin N)}
    (hR : IsStrictTotalOrderRel R) {l : List (Fin N)} (hl : l.IsChain (relDigraph R).Adj) :
    l.Nodup ∧ l.length ≤ N := by
  have hnd : l.Nodup := nodup_of_isChain_of_isStrictTotalOrderRel hR hl
  exact ⟨hnd, by simpa using hnd.length_le_card⟩

/-- The number of vertices in any directed walk equals its edge length plus one. -/
private theorem arrowWalk_vertices_length {α : Type*} {D : Digraph α} {s t : α}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    p.vertices.length = p.length + 1 := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p, List.length_cons, List.length_map,
    TauCeti.ArrowWalk.length_arrows]

/-- Every directed walk in the digraph of a strict total ordering relation on `Fin N` visits at
most `N` vertices, so its length satisfies `p.length + 1 ≤ N`. -/
theorem arrowWalk_length_le_pred {N : ℕ} {R : Set (Fin N × Fin N)}
    (hR : IsStrictTotalOrderRel R) {s t : Fin N}
    (p : TauCeti.ArrowWalk (relDigraph R).AdjHom s t) :
    p.vertices.length ≤ N ∧ p.length + 1 ≤ N := by
  have hlen : p.vertices.length ≤ N :=
    (chain_length_le_of_isStrictTotalOrderRel hR ((relDigraph R).isChain_vertices p)).2
  exact ⟨hlen, arrowWalk_vertices_length p ▸ hlen⟩

/-- Every strictly monotone self-map of `Fin N` is the identity function. -/
private theorem strictMono_fin_eq_id {N : ℕ} {g : Fin N → Fin N} (hg : StrictMono g) (k : Fin N) :
    g k = k := by
  have hle : ∀ (m : ℕ) (hm : m < N), m ≤ (g ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hm' : m < N := Nat.lt_of_succ_lt hm
      have hlt : (g ⟨m, hm'⟩).val < (g ⟨m + 1, hm⟩).val := hg (by exact Nat.lt_succ_self m)
      have hih := ih hm'
      omega
  have hstep : ∀ (d : ℕ) (k : Fin N) (hk : k.val + d < N),
      (g k).val + d ≤ (g ⟨k.val + d, hk⟩).val := by
    intro d
    induction d with
    | zero =>
      intro k hk
      simp
    | succ d ih =>
      intro k hk
      have hk' : k.val + d < N := Nat.lt_of_succ_lt hk
      have hlt : (g ⟨k.val + d, hk'⟩).val < (g ⟨k.val + (d + 1), hk⟩).val :=
        hg (show (⟨k.val + d, hk'⟩ : Fin N) < ⟨k.val + (d + 1), hk⟩ by
          exact Fin.mk_lt_mk.mpr (by omega))
      have hih := ih k hk'
      omega
  have hge : (g k).val ≤ k.val := by
    have hk : k.val + (N - 1 - k.val) < N := by omega
    have hbound := hstep (N - 1 - k.val) k hk
    have hltN : (g ⟨k.val + (N - 1 - k.val), hk⟩).val < N := (g _).isLt
    omega
  exact Fin.ext (le_antisymm hge (hle k.val k.isLt))

/-- Any directed chain of length `N` in the digraph of `strictOrderOfPerm π` equals `List.ofFn π`,
uniquely recovering the linear hierarchy permutation `π`. -/
theorem chain_eq_ofFn_of_length_eq {N : ℕ} (π : Equiv.Perm (Fin N)) {l : List (Fin N)}
    (hl : l.IsChain (relDigraph (strictOrderOfPerm π)).Adj) (hlen : l.length = N) :
    l = List.ofFn π := by
  have hR : IsStrictTotalOrderRel (strictOrderOfPerm π) :=
    isStrictTotalOrderRel_strictOrderOfPerm π
  have : IsTrans (Fin N) (relDigraph (strictOrderOfPerm π)).Adj :=
    ⟨fun a b c hab hbc ↦ hR.trans a b c hab hbc⟩
  have hpw : l.Pairwise (relDigraph (strictOrderOfPerm π)).Adj := hl.pairwise
  let g : Fin N → Fin N := fun k ↦ π.symm (l[k.val]'(by omega))
  have hg : StrictMono g := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hij
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
  have hgi : g ⟨i, hlen ▸ hi⟩ = ⟨i, hlen ▸ hi⟩ := strictMono_fin_eq_id hg ⟨i, hlen ▸ hi⟩
  have hpi : π (g ⟨i, hlen ▸ hi⟩) = π ⟨i, hlen ▸ hi⟩ := congrArg π hgi
  simpa [g, List.getElem_ofFn] using hpi

/-- For every `0 < N` and permutation `π : Equiv.Perm (Fin N)`, the digraph of
`strictOrderOfPerm π` admits a directed Hamiltonian path of length `N - 1` (visiting `N` vertices)
from `π ⟨0, hN⟩` to `π ⟨N - 1, _⟩` whose vertex sequence is `List.ofFn π`. -/
theorem exists_longest_arrowWalk_of_strictOrderOfPerm {N : ℕ} (hN : 0 < N)
    (π : Equiv.Perm (Fin N)) :
    ∃ p : TauCeti.ArrowWalk (relDigraph (strictOrderOfPerm π)).AdjHom
        (π ⟨0, hN⟩) (π ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩),
      p.IsPath ∧ p.length + 1 = N ∧ p.vertices = List.ofFn π := by
  have hchain : (List.ofFn π).IsChain (relDigraph (strictOrderOfPerm π)).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, relDigraph_adj, mem_strictOrderOfPerm_iff,
      Equiv.symm_apply_apply]
    exact Nat.lt_succ_self i
  have hhead : (List.ofFn π).head? = some (π ⟨0, hN⟩) := by
    rw [List.head?_eq_getElem?]
    simp [hN]
  have hlast : (List.ofFn π).getLast? = some (π ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) := by
    rw [List.getLast?_eq_getElem?]
    simp [Nat.sub_lt hN Nat.one_pos]
  let p := ((relDigraph (strictOrderOfPerm π)).arrowWalkEquiv
      (π ⟨0, hN⟩) (π ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)).symm
      ⟨List.ofFn π, hchain, hhead, hlast⟩
  have hverts : p.vertices = List.ofFn π :=
    Digraph.vertices_arrowWalkEquiv_symm_apply _
  refine ⟨p, (isPath_arrowWalk_of_isStrictTotalOrderRel
      (isStrictTotalOrderRel_strictOrderOfPerm π) p).2, ?_, hverts⟩
  have hlen := arrowWalk_vertices_length p
  rw [hverts, List.length_ofFn] at hlen
  exact hlen.symm

/-- Any directed walk of maximum length (`p.length + 1 = N`) in the digraph of a strict total
ordering relation `R = strictOrderOfPerm π` on `Fin N` has vertex list `List.ofFn π`, starts at
`π ⟨0, _⟩`, and ends at `π ⟨N - 1, _⟩`. -/
theorem longest_arrowWalk_vertices_eq {N : ℕ} {R : Set (Fin N × Fin N)}
    {π : Equiv.Perm (Fin N)} (hR : R = strictOrderOfPerm π) {s t : Fin N}
    (p : TauCeti.ArrowWalk (relDigraph R).AdjHom s t) (hlen : p.length + 1 = N) :
    p.vertices = List.ofFn π ∧
      s = π ⟨0, Fin.pos s⟩ ∧
      t = π ⟨N - 1, Nat.sub_lt (Fin.pos s) Nat.one_pos⟩ := by
  subst hR
  have hverts : p.vertices = List.ofFn π :=
    chain_eq_ofFn_of_length_eq π ((relDigraph (strictOrderOfPerm π)).isChain_vertices p)
      ((arrowWalk_vertices_length p).trans hlen)
  have hN : 0 < N := Fin.pos s
  have hs : s = π ⟨0, hN⟩ := by
    have hphead : p.vertices.head? = some s := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p]
      rfl
    have hofhead : (List.ofFn π).head? = some (π ⟨0, hN⟩) := by
      rw [List.head?_eq_getElem?]
      simp [hN]
    rw [hverts] at hphead
    exact Option.some.inj (hphead.symm.trans hofhead)
  have ht : t = π ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
    have hplast : p.vertices.getLast? = some t := TauCeti.ArrowWalk.vertices_getLast? p
    have hoflast : (List.ofFn π).getLast? = some (π ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) := by
      rw [List.getLast?_eq_getElem?]
      simp [Nat.sub_lt hN Nat.one_pos]
    rw [hverts] at hplast
    exact Option.some.inj (hplast.symm.trans hoflast)
  exact ⟨hverts, hs, ht⟩

/-- In the digraph of `strictOrderOfPerm π` (`0 < N`), there is a unique directed walk of maximum
length (`p.length + 1 = N`) from `π ⟨0, hN⟩` to `π ⟨N - 1, _⟩`, and it is a simple path with
vertex sequence `List.ofFn π`. -/
theorem existsUnique_longest_arrowWalk_of_strictOrderOfPerm {N : ℕ} (hN : 0 < N)
    (π : Equiv.Perm (Fin N)) :
    ∃! p : TauCeti.ArrowWalk (relDigraph (strictOrderOfPerm π)).AdjHom
        (π ⟨0, hN⟩) (π ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩),
      p.IsPath ∧ p.length + 1 = N ∧ p.vertices = List.ofFn π := by
  obtain ⟨p, hp⟩ := exists_longest_arrowWalk_of_strictOrderOfPerm hN π
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  exact TauCeti.ArrowWalk.vertices_injective (hq.2.2.trans hp.2.2.symm)

end Papers.arxiv_2504_07500
