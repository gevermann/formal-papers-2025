module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2512_08554.InducedTrees

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 1 Size Bounds, `K_n` Lower Bound, and `C_4` Boundedness Remark

This module complements `InducedTrees.lean` with:

## Main results

- `treeCone_nonTrivialInequalities_card_le`, `treePolytopeSystem_exists_linearSystem`,
  `treePolytopeSystem_exists_quadratic_linearSystem_of_isChordal` (Corollary 1.4, part 2 — sharp
  size bounds): the non-trivial clique inequalities (1) number at most `|V| · |𝒦|`, and the full
  system (1)–(4) has at most `|V| · |𝒦| + |V| + |E|` inequality rows (at most `2 |V|²` on
  nonempty chordal graphs).
- `completeGraph_treePolytope_system_size_lower_bound`, `refute_treePolytope_linearSystem_O_V_K`
  (Formalization Note witness for Corollary 1.4): on the chordal complete graph `K_n` (`n ≥ 2`),
  `|𝒦| = 1` so `|V| · |𝒦| = n`, yet `𝒯(K_n)` has `n + n.choose 2` distinct facets and every
  linear inequality-and-equality system describing `𝒯(K_n)` requires at least `n + n.choose 2`
  inequality rows.
- `cycleGraph4_treePolytopeSystem_unbounded_and_binary_extremePoints`: on `C_4`,
  `𝒯(C_4) = 𝒫(C_4)` is unbounded (so not a binary polytope), yet all of its extreme points
  are binary `{0, 1}` vectors.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph
open scoped Matrix

/-! ### Corollary 1.4, Part 2: Sharp System Size Bounds -/

/-- The non-trivial clique inequalities (1) of `𝒞_T(G)` number at most `|V| · |𝒦|`. -/
theorem treeCone_nonTrivialInequalities_card_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)}] :
    Fintype.card {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)} ≤
      Fintype.card V * G.maximalCliquesFinset.card := by
  classical
  let f : {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)} →
      V × G.maximalCliquesFinset := fun p ↦
    (p.1.1, ⟨p.1.2, SimpleGraph.mem_maximalCliquesFinset_iff.mpr p.2.2⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨v₁, K₁⟩, _, _⟩ ⟨⟨v₂, K₂⟩, _, _⟩ h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  calc Fintype.card {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)}
      ≤ Fintype.card (V × G.maximalCliquesFinset) := Fintype.card_le_of_injective f hf
    _ = Fintype.card V * G.maximalCliquesFinset.card := by
        rw [Fintype.card_prod, Fintype.card_coe]

/-- On a nonempty chordal graph, the non-trivial clique inequalities (1) number at most `|V|²`. -/
theorem treeCone_nonTrivialInequalities_card_le_sq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChordal)
    [Fintype {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)}] :
    Fintype.card {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)} ≤
      Fintype.card V ^ 2 := by
  calc Fintype.card {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)}
      ≤ Fintype.card V * G.maximalCliquesFinset.card :=
        treeCone_nonTrivialInequalities_card_le G
    _ ≤ Fintype.card V * Fintype.card V :=
        Nat.mul_le_mul_left _ (card_maximalCliquesFinset_le_card_of_isChordal hG)
    _ = Fintype.card V ^ 2 := by ring

/-- **Corollary 1.4, part 2 (general graph)** (`main.tex:429-431`):
`𝒯(G)` is described by a linear inequality-and-equality system with at most
`|V| · |𝒦| + |V| + |E|` inequality rows and `1` equality row (`x(V) - y(E) = 1`). -/
theorem treePolytopeSystem_exists_linearSystem.{u} {V : Type u} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ (μ : Type u) (_ : Fintype μ) (A : Matrix μ (ExtIdx G) ℝ) (b : μ → ℝ)
      (E : Matrix (Fin 1) (ExtIdx G) ℝ) (d : Fin 1 → ℝ),
      Fintype.card μ ≤
        Fintype.card V * G.maximalCliquesFinset.card + Fintype.card V + Fintype.card G.edgeSet ∧
      treePolytopeSystem G = {z : ExtVec G | A *ᵥ z ≤ b ∧ E *ᵥ z = d} := by
  classical
  let CliqueRow := {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)}
  let μ := CliqueRow ⊕ ExtIdx G
  let A : Matrix μ (ExtIdx G) ℝ := Matrix.of fun r idx ↦
    match r with
    | .inl row =>
      match idx with
      | .inl x => if x = row.1.1 then -1 else 0
      | .inr e => if ∃ u ∈ row.1.2, e.1 = s(row.1.1, u) then 1 else 0
    | .inr j => if idx = j then -1 else 0
  let b : μ → ℝ := 0
  let E : Matrix (Fin 1) (ExtIdx G) ℝ := Matrix.of fun _ idx ↦
    match idx with
    | .inl _ => 1
    | .inr _ => -1
  let d : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨μ, inferInstance, A, b, E, d, ?_, ?_⟩
  · have hcl := treeCone_nonTrivialInequalities_card_le G
    have hcard : Fintype.card μ =
        Fintype.card {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)} +
          Fintype.card V + Fintype.card G.edgeSet := by
      have h1 : Fintype.card μ = Fintype.card CliqueRow + Fintype.card (V ⊕ G.edgeSet) :=
        Fintype.card_sum
      rw [h1, Fintype.card_sum, add_assoc]
    omega
  · ext z
    rw [mem_treePolytopeSystem_iff, mem_treeCone_iff, Set.mem_ofPred_eq]
    have hE : (E *ᵥ z = d) ↔ eulerFunctional G z = 1 := by
      rw [eulerFunctional_eq]
      constructor
      · intro h
        have h0 := congrFun h 0
        simp only [Matrix.mulVec, dotProduct, E, d, Matrix.of_apply, Fintype.sum_sum_type,
          one_mul, neg_one_mul, Finset.sum_neg_distrib] at h0
        linarith
      · intro h
        funext i
        fin_cases i
        simp only [Matrix.mulVec, dotProduct, E, d, Matrix.of_apply, Fintype.sum_sum_type,
          one_mul, neg_one_mul, Finset.sum_neg_distrib]
        linarith
    have hrow_cl : ∀ row : CliqueRow,
        (A *ᵥ z) (.inl row) = (∑ u ∈ row.1.2, edgeVal z row.1.1 u) - z (.inl row.1.1) := by
      rintro ⟨⟨v, K⟩, hvK, hKmax⟩
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Fintype.sum_sum_type]
      have hv : ∑ x : V, (if x = v then (-1 : ℝ) else 0) * z (.inl x) = -z (.inl v) := by
        simp
      have hKsub : ∀ u ∈ K, u ≠ v → G.Adj v u := fun u hu hne ↦ hKmax.prop hvK hu hne.symm
      have he : ∑ e : G.edgeSet,
          (if ∃ u ∈ K, e.1 = s(v, u) then (1 : ℝ) else 0) * z (.inr e) =
          ∑ u ∈ K, edgeVal z v u := by
        have h1 : ∀ e : G.edgeSet,
            (if ∃ u ∈ K, e.1 = s(v, u) then (1 : ℝ) else 0) * z (.inr e) =
              if ∃ u ∈ K, e.1 = s(v, u) then z (.inr e) else 0 := by
          intro e; split_ifs <;> simp
        simp_rw [h1]
        rw [← Finset.sum_filter, ← Finset.sum_erase_add _ _ hvK,
          edgeVal_of_not_adj _ (G.loopless.irrefl v), add_zero]
        symm
        refine Finset.sum_bij (fun u hu ↦
            ⟨s(v, u), hKsub u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)⟩)
          ?_ ?_ ?_ ?_
        · intro u hu
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨u, Finset.mem_of_mem_erase hu, rfl⟩⟩
        · intro u₁ _ u₂ _ h
          have h' : s(v, u₁) = s(v, u₂) := congrArg Subtype.val h
          rw [Sym2.eq_iff] at h'
          rcases h' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · rintro ⟨e, he⟩ hmem
          obtain ⟨_, u, huK, rfl⟩ := Finset.mem_filter.mp hmem
          exact ⟨u, Finset.mem_erase.mpr ⟨(G.ne_of_adj he).symm, huK⟩, rfl⟩
        · intro u hu
          exact edgeVal_of_adj z
            (hKsub u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu))
      rw [hv, he]
      ring
    have hrow_neg : ∀ j : ExtIdx G, (A *ᵥ z) (.inr j) = -z j := by
      intro j
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      have h1 : ∀ x : ExtIdx G, (if x = j then (-1 : ℝ) else 0) * z x =
          if x = j then -z x else 0 := by
        intro x; split_ifs <;> simp
      simp_rw [h1]
      simp
    constructor
    · rintro ⟨⟨hv, he, hcl⟩, heul⟩
      refine ⟨?_, hE.mpr heul⟩
      rintro (row | j)
      · simp only [b, Pi.zero_apply]
        rw [hrow_cl row]
        linarith [hcl row.1.1 row.1.2 row.2.1 row.2.2]
      · simp only [b, Pi.zero_apply]
        rw [hrow_neg j]
        cases j with
        | inl v => linarith [hv v]
        | inr e => linarith [he e]
    · rintro ⟨hA, hEz⟩
      refine ⟨⟨fun v ↦ ?_, fun e ↦ ?_, fun v K hvK hKmax ↦ ?_⟩, hE.mp hEz⟩
      · have h : (A *ᵥ z) (.inr (.inl v)) ≤ 0 := hA (.inr (.inl v))
        rw [hrow_neg (.inl v)] at h
        linarith
      · have h : (A *ᵥ z) (.inr (.inr e)) ≤ 0 := hA (.inr (.inr e))
        rw [hrow_neg (.inr e)] at h
        linarith
      · have h : (A *ᵥ z) (.inl ⟨⟨v, K⟩, hvK, hKmax⟩) ≤ 0 := hA (.inl ⟨⟨v, K⟩, hvK, hKmax⟩)
        rw [hrow_cl ⟨⟨v, K⟩, hvK, hKmax⟩] at h
        linarith

/-- Any simple graph on `n` vertices has at most `n.choose 2` edges. -/
theorem card_edgeSet_le_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Fintype.card G.edgeSet ≤ (Fintype.card V).choose 2 := by
  classical
  let f : G.edgeSet → {s : Finset V // s.card = 2} := fun e ↦
    ⟨e.1.toFinset, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.toFinset_mk_eq, Finset.card_pair (G.ne_of_adj he)]⟩
  have hf : Function.Injective f := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    apply Subtype.ext
    have hset : e₁.toFinset = e₂.toFinset := congrArg Subtype.val h
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hset' : ({a₁, b₁} : Finset V) = {a₂, b₂} := by
          simpa [Sym2.toFinset_mk_eq] using hset
        have ha₁ : a₁ ∈ ({a₂, b₂} : Finset V) := by rw [← hset']; simp
        have hb₁ : b₁ ∈ ({a₂, b₂} : Finset V) := by rw [← hset']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
        rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
        · exact absurd rfl (G.ne_of_adj he₁)
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl (G.ne_of_adj he₁)
  calc Fintype.card G.edgeSet
      ≤ Fintype.card {s : Finset V // s.card = 2} := Fintype.card_le_of_injective f hf
    _ = ((Finset.univ : Finset V).powersetCard 2).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext s
        simp [Finset.mem_powersetCard]
    _ = (Fintype.card V).choose 2 := by
        rw [Finset.card_powersetCard, Finset.card_univ]

/-- **Corollary 1.4, part 2 (chordal `O(|V|²)` bound)** (`main.tex:429-431`):
For every nonempty chordal graph `G`, `𝒯(G)` is described by a linear inequality-and-equality
system with at most `2 |V|²` inequality rows and `1` equality row. -/
theorem treePolytopeSystem_exists_quadratic_linearSystem_of_isChordal.{u} {V : Type u} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (hG : G.IsChordal) [Fintype G.edgeSet] :
    ∃ (μ : Type u) (_ : Fintype μ) (A : Matrix μ (ExtIdx G) ℝ) (b : μ → ℝ)
      (E : Matrix (Fin 1) (ExtIdx G) ℝ) (d : Fin 1 → ℝ),
      Fintype.card μ ≤ 2 * Fintype.card V ^ 2 ∧
      treePolytopeSystem G = {z : ExtVec G | A *ᵥ z ≤ b ∧ E *ᵥ z = d} := by
  obtain ⟨μ, hF, A, b, E, d, hle, heq⟩ := treePolytopeSystem_exists_linearSystem G
  refine ⟨μ, hF, A, b, E, d, ?_, heq⟩
  have hK : G.maximalCliquesFinset.card ≤ Fintype.card V :=
    card_maximalCliquesFinset_le_card_of_isChordal hG
  have hE : Fintype.card G.edgeSet ≤ (Fintype.card V).choose 2 := card_edgeSet_le_choose_two G
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hch : (Fintype.card V).choose 2 * 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ Fintype.card V * (Fintype.card V - 1) := Nat.even_mul_pred_self _ |>.two_dvd
    exact Nat.div_mul_cancel heven
  have hVK : Fintype.card V * G.maximalCliquesFinset.card ≤ Fintype.card V * Fintype.card V :=
    Nat.mul_le_mul_left _ hK
  have hsq : Fintype.card V ^ 2 = Fintype.card V * Fintype.card V := by ring
  have hbound : Fintype.card V + (Fintype.card V).choose 2 ≤ Fintype.card V * Fintype.card V := by
    have hmul : Fintype.card V * (Fintype.card V - 1) + Fintype.card V =
        Fintype.card V * Fintype.card V := by
      cases hn : Fintype.card V with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega
  omega

/-! ### Formalization Note Witness for Corollary 1.4: The Complete Graph `K_n` -/

/-- Every complete graph `K_n` is chordal (every vertex is simplicial). -/
theorem completeGraph_isChordal (n : ℕ) : (⊤ : SimpleGraph (Fin n)).IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  refine ⟨finCongr (Fintype.card_fin n), ?_⟩
  intro i j k _ _ hjk _ _
  exact fun h ↦ hjk ((finCongr (Fintype.card_fin n)).injective h)

/-- For every `n`, `K_n` has exactly `1` maximal clique (namely the entire vertex set `Fin n`). -/
theorem completeGraph_maximalCliquesFinset_card (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).maximalCliquesFinset.card = 1 := by
  classical
  have huniv : (⊤ : SimpleGraph (Fin n)).maximalCliquesFinset = {Finset.univ} := by
    ext K
    rw [SimpleGraph.mem_maximalCliquesFinset_iff, Finset.mem_singleton]
    constructor
    · intro hK
      have hcl : (⊤ : SimpleGraph (Fin n)).IsClique (Set.univ : Set (Fin n)) :=
        fun _ _ _ _ hab ↦ hab
      have hsub := hK.le_of_ge hcl (Set.subset_univ _)
      ext x
      simp only [Finset.mem_univ, iff_true]
      exact hsub (Set.mem_univ x)
    · rintro rfl
      refine ⟨fun _ _ _ _ hab ↦ hab, fun S _ _ ↦ ?_⟩
      simp
  rw [huniv, Finset.card_singleton]

/-- `K_n` has exactly `n.choose 2` edges. -/
theorem completeGraph_card_edgeSet (n : ℕ) [Fintype (⊤ : SimpleGraph (Fin n)).edgeSet] :
    Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet = n.choose 2 := by
  classical
  let toF : (⊤ : SimpleGraph (Fin n)).edgeSet → {s : Finset (Fin n) // s.card = 2} := fun e ↦
    ⟨e.1.toFinset, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b => rw [Sym2.toFinset_mk_eq, Finset.card_pair he]⟩
  have hbij : Function.Bijective toF := by
    constructor
    · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
      apply Subtype.ext
      have hset : e₁.toFinset = e₂.toFinset := congrArg Subtype.val h
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hset' : ({a₁, b₁} : Finset (Fin n)) = {a₂, b₂} := by
            simpa [Sym2.toFinset_mk_eq] using hset
          have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by rw [← hset']; simp
          have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by rw [← hset']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
          rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
          · exact absurd rfl he₁
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl he₁
    · rintro ⟨s, hs⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
      refine ⟨⟨s(a, b), hab⟩, Subtype.ext ?_⟩
      simp [toF, Sym2.toFinset_mk_eq]
  calc Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet
      = Fintype.card {s : Finset (Fin n) // s.card = 2} :=
        Fintype.card_congr (Equiv.ofBijective toF hbij)
    _ = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
        rw [Fintype.card_subtype]; congr 1; ext s; simp [Finset.mem_powersetCard]
    _ = n.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Helper: every vertex `idx : ExtIdx (⊤ : SimpleGraph (Fin n))` defines an induced tree
`{v}` (for `.inl v`) or `{a, b}` (for `.inr e`), and these `n + n.choose 2` vectors form
a basis of `ExtVec (⊤ : SimpleGraph (Fin n))` (hence `𝒯(K_n)` is a simplex with
`n + n.choose 2` distinct facets). -/
theorem completeGraph_treePolytope_system_size_lower_bound {n : ℕ} (hn : 2 ≤ n)
    {μ τ : Type*} [Fintype μ] [Finite τ]
    {A : Matrix μ (ExtIdx (⊤ : SimpleGraph (Fin n))) ℝ} {b : μ → ℝ}
    {E : Matrix τ (ExtIdx (⊤ : SimpleGraph (Fin n))) ℝ} {d : τ → ℝ}
    (hsys : treePolytopeSystem (⊤ : SimpleGraph (Fin n)) = {z | A *ᵥ z ≤ b ∧ E *ᵥ z = d}) :
    n + n.choose 2 ≤ Fintype.card μ := by
  classical
  let G : SimpleGraph (Fin n) := ⊤
  let N := Fintype.card (ExtIdx G)
  have hN : N = n + n.choose 2 := by
    change Fintype.card (Fin n ⊕ G.edgeSet) = n + n.choose 2
    rw [Fintype.card_sum, Fintype.card_fin]
    exact congrArg (n + ·) (completeGraph_card_edgeSet n)
  let Wof (idx : ExtIdx G) : Finset (Fin n) :=
    match idx with
    | .inl v => {v}
    | .inr e => e.1.toFinset
  have hW_tree : ∀ idx : ExtIdx G, IsInducedTree G (Wof idx) := by
    rintro (v | ⟨e, he⟩)
    · exact isInducedTree_singleton G v
    · induction e using Sym2.ind with
      | _ a b =>
        simpa [Wof, Sym2.toFinset_mk_eq] using isInducedTree_pair (G := G) he
  have hW_mem : ∀ idx : ExtIdx G, extIncidence G (Wof idx) ∈ treePolytopeSystem G := fun idx ↦ by
    rw [treePolytopeSystem_eq_inducedTreePolytope (completeGraph_isChordal n),
      inducedTreePolytope_eq]
    exact subset_convexHull ℝ _ (mem_inducedTreeVectors_iff.mpr ⟨Wof idx, hW_tree idx, rfl⟩)
  -- Coordinate evaluation of `extIncidence G (Wof idx)`
  have hW_inr_inl : ∀ (v : Fin n) (e : G.edgeSet), extIncidence G (Wof (.inl v)) (.inr e) = 0 := by
    intro v ⟨e, he⟩
    refine extIncidence_inr_of_notMem G ?_
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      have ha : a = v := Finset.mem_singleton.mp (h a (Sym2.mem_mk_left a b))
      have hb : b = v := Finset.mem_singleton.mp (h b (Sym2.mem_mk_right a b))
      exact he (ha.trans hb.symm)
  have hW_inr_inr : ∀ (e₁ e₂ : G.edgeSet),
      extIncidence G (Wof (.inr e₁)) (.inr e₂) = if e₁ = e₂ then 1 else 0 := by
    intro e₁ e₂
    by_cases heq : e₁ = e₂
    · subst heq
      simp only [ite_true]
      refine extIncidence_inr_of_mem G ?_
      intro x hx
      exact Sym2.mem_toFinset.mpr hx
    · simp only [heq, ite_false]
      rcases e₁ with ⟨e₁, he₁⟩
      rcases e₂ with ⟨e₂, he₂⟩
      refine extIncidence_inr_of_notMem G fun h ↦ heq (Subtype.ext ?_)
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have ha₂ : a₂ ∈ ({a₁, b₁} : Finset (Fin n)) := by
            simpa [Wof, Sym2.toFinset_mk_eq] using h a₂ (Sym2.mem_mk_left a₂ b₂)
          have hb₂ : b₂ ∈ ({a₁, b₁} : Finset (Fin n)) := by
            simpa [Wof, Sym2.toFinset_mk_eq] using h b₂ (Sym2.mem_mk_right a₂ b₂)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha₂ hb₂
          rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl
          · exact absurd rfl he₂
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl he₂
  -- The `N` vectors `extIncidence G (Wof idx)` are linearly independent!
  have hli : LinearIndependent ℝ (fun idx : ExtIdx G ↦ extIncidence G (Wof idx)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hce : ∀ e : G.edgeSet, c (.inr e) = 0 := by
      intro e
      have h0 := congrFun hc (.inr e)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type] at h0
      have hv0 : ∑ v : Fin n, c (.inl v) * extIncidence G (Wof (.inl v)) (.inr e) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by rw [hW_inr_inl, mul_zero]
      have he0 : ∑ e' : G.edgeSet, c (.inr e') * extIncidence G (Wof (.inr e')) (.inr e) =
          c (.inr e) := by
        simp_rw [hW_inr_inr]
        simp
      linarith
    intro idx
    cases idx with
    | inr e => exact hce e
    | inl v =>
      have h0 := congrFun hc (.inl v)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type] at h0
      have he0 : ∑ e : G.edgeSet, c (.inr e) * extIncidence G (Wof (.inr e)) (.inl v) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by rw [hce e, zero_mul]
      have hv0 : ∑ x : Fin n, c (.inl x) * extIncidence G (Wof (.inl x)) (.inl v) =
          c (.inl v) := by
        have hterm : ∀ x : Fin n,
            c (.inl x) * extIncidence G (Wof (.inl x)) (.inl v) =
              if x = v then c (.inl x) else 0 := by
          intro x
          by_cases hxv : x = v
          · subst hxv; simp [Wof, extIncidence_inl_of_mem G (Finset.mem_singleton_self x)]
          · simp only [hxv, ite_false]
            rw [extIncidence_inl_of_notMem G (by simp [Wof, Ne.symm hxv]), mul_zero]
        simp_rw [hterm]
        simp
      linarith
  have haff : AffineIndependent ℝ (fun idx : ExtIdx G ↦ extIncidence G (Wof idx)) :=
    affineIndependent_of_linearIndependent hli
  -- Hence `affineDim (treePolytopeSystem G) = N - 1`
  have hdim_P : affineDim (treePolytopeSystem G) = (N : ℤ) - 1 := by
    apply le_antisymm
    · refine affineDim_le_of_forall fun k hk ↦ ?_
      -- Every `z ∈ 𝒯(G)` satisfies `eulerFunctional G z = 1`, a surjective `Fin 1` linear map
      let Φ : ExtVec G →ₗ[ℝ] (Fin 1 → ℝ) :=
        { toFun := fun z _ ↦ eulerFunctional G z
          map_add' := fun z₁ z₂ ↦ by funext _; exact eulerFunctional_add G z₁ z₂
          map_smul' := fun r z ↦ by funext _; simpa using eulerFunctional_smul G r z }
      have hsurj : Function.Surjective Φ := by
        intro y
        let v₀ : Fin n := ⟨0, by omega⟩
        refine ⟨(y 0) • extIncidence G {v₀}, ?_⟩
        funext i
        fin_cases i
        change eulerFunctional G ((y 0) • extIncidence G {v₀}) = y 0
        rw [eulerFunctional_smul,
          eulerFunctional_extIncidence_of_isInducedTree (isInducedTree_singleton G v₀), mul_one]
      have hle := hasAffIndepCard_le_of_surjective_eq Φ hsurj (fun _ ↦ 1)
        (fun z hz ↦ by funext _; exact (mem_treePolytopeSystem_iff.mp hz).2) hk
      omega
    · refine le_affineDim_of_hasAffIndepCard ?_
      rw [hasAffIndepCard_iff]
      let eN : Fin N ≃ ExtIdx G := (Fintype.equivFin (ExtIdx G)).symm
      refine ⟨fun i ↦ extIncidence G (Wof (eN i)), fun i ↦ hW_mem (eN i),
        haff.comp_embedding eN.toEmbedding⟩
  -- Define `N` facet-defining linear functionals `a_idx ⬝ᵥ z ≤ 0` (tight on all `idx' ≠ idx`)
  let aVec (idx₀ : ExtIdx G) : ExtVec G :=
    match idx₀ with
    | .inl v => fun idx ↦
      match idx with
      | .inl x => if x = v then -1 else 0
      | .inr e => if v ∈ e.1 then 1 else 0
    | .inr e₀ => fun idx ↦ if idx = .inr e₀ then -1 else 0
  have ha_dot_inl : ∀ (v : Fin n) (z : ExtVec G),
      aVec (.inl v) ⬝ᵥ z = (∑ u : Fin n, edgeVal z v u) - z (.inl v) := by
    intro v z
    simp only [dotProduct, aVec, Fintype.sum_sum_type]
    have hv : ∑ x : Fin n, (if x = v then (-1 : ℝ) else 0) * z (.inl x) = -z (.inl v) := by
      simp
    have he : ∑ e : G.edgeSet, (if v ∈ e.1 then (1 : ℝ) else 0) * z (.inr e) =
        ∑ u : Fin n, edgeVal z v u := by
      have h1 : ∀ e : G.edgeSet, (if v ∈ e.1 then (1 : ℝ) else 0) * z (.inr e) =
          if v ∈ e.1 then z (.inr e) else 0 := fun e ↦ by split_ifs <;> simp
      simp_rw [h1]
      rw [← Finset.sum_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ v),
        edgeVal_of_not_adj _ (G.loopless.irrefl v), add_zero]
      symm
      refine Finset.sum_bij (fun u hu ↦ ⟨s(v, u), (Finset.ne_of_mem_erase hu).symm⟩) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩
      · intro u₁ _ u₂ _ h
        have h' : s(v, u₁) = s(v, u₂) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · rintro ⟨e, he⟩ hmem
        have hv_in : v ∈ e := (Finset.mem_filter.mp hmem).2
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mem_iff] at hv_in
          rcases hv_in with rfl | rfl
          · exact ⟨b, Finset.mem_erase.mpr ⟨Ne.symm he, Finset.mem_univ b⟩, rfl⟩
          · exact ⟨a, Finset.mem_erase.mpr ⟨he, Finset.mem_univ a⟩, Subtype.ext Sym2.eq_swap⟩
      · intro u hu
        exact edgeVal_of_adj z (Finset.ne_of_mem_erase hu).symm
    rw [hv, he]
    ring
  have ha_dot_inr : ∀ (e₀ : G.edgeSet) (z : ExtVec G), aVec (.inr e₀) ⬝ᵥ z = -z (.inr e₀) := by
    intro e₀ z
    simp only [dotProduct, aVec]
    have h1 : ∀ x : ExtIdx G, (if x = .inr e₀ then (-1 : ℝ) else 0) * z x =
        if x = .inr e₀ then -z x else 0 := fun x ↦ by split_ifs <;> simp
    simp_rw [h1]
    simp
  have ha_valid : ∀ idx₀ : ExtIdx G, IsValidInequality (treePolytopeSystem G) (aVec idx₀) 0 := by
    intro idx₀
    rw [isValidInequality_iff]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · intro h0
      cases idx₀ with
      | inl v =>
        have hv := congrFun h0 (.inl v)
        simp [aVec] at hv
      | inr e₀ =>
        have he := congrFun h0 (.inr e₀)
        simp [aVec] at he
    · obtain ⟨hzC, _⟩ := mem_treePolytopeSystem_iff.mp hz
      cases idx₀ with
      | inl v =>
        rw [ha_dot_inl]
        have hcl : G.IsClique ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
          fun _ _ _ _ hab ↦ hab
        linarith [sum_edgeVal_le_of_mem_treeCone hzC (Finset.mem_univ v) hcl]
      | inr e₀ =>
        rw [ha_dot_inr]
        linarith [(mem_treeCone_iff.mp hzC).2.1 e₀]
  have ha_eval : ∀ idx₀ idx : ExtIdx G,
      aVec idx₀ ⬝ᵥ extIncidence G (Wof idx) = if idx = idx₀ then -1 else 0 := by
    intro idx₀ idx
    cases idx₀ with
    | inr e₀ =>
      rw [ha_dot_inr]
      cases idx with
      | inl v =>
        rw [hW_inr_inl v e₀, neg_zero]
        simp
      | inr e =>
        rw [hW_inr_inr e e₀]
        by_cases h : e = e₀ <;> simp [h]
    | inl v =>
      rw [ha_dot_inl]
      cases idx with
      | inl x =>
        have h0 : ∑ u : Fin n, edgeVal (extIncidence G {x}) v u = 0 :=
          Finset.sum_eq_zero fun u _ ↦ edgeVal_extIncidence_of_not fun ⟨hadj, hv, hu⟩ ↦
            hadj ((Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hu).symm)
        simp only [Wof, h0, zero_sub]
        by_cases hxv : x = v
        · subst hxv
          rw [extIncidence_inl_of_mem G (Finset.mem_singleton_self x)]
          simp
        · rw [extIncidence_inl_of_notMem G (by simp [Ne.symm hxv]), neg_zero]
          simp [hxv]
      | inr e =>
        simp only [Sum.inr_ne_inl, ite_false]
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hW : Wof (.inr ⟨s(a, b), he⟩) = {a, b} := by simp [Wof, Sym2.toFinset_mk_eq]
          rw [hW]
          by_cases hva : v = a
          · subst hva
            rw [extIncidence_inl_of_mem G (by simp)]
            have hsum : ∑ u : Fin n, edgeVal (extIncidence G {v, b}) v u = 1 := by
              have hterm : ∀ u : Fin n,
                  edgeVal (extIncidence G {v, b}) v u = if u = b then 1 else 0 := by
                intro u
                by_cases hub : u = b
                · subst hub
                  simp only [ite_true]
                  exact edgeVal_extIncidence_of_mem (G := G) he (by simp) (by simp)
                · simp only [hub, ite_false]
                  refine edgeVal_extIncidence_of_not fun ⟨hadj, _, hu⟩ ↦ ?_
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl
                  · exact hadj rfl
                  · exact hub rfl
              simp_rw [hterm]
              simp
            linarith
          · by_cases hvb : v = b
            · subst hvb
              rw [extIncidence_inl_of_mem G (by simp)]
              have hsum : ∑ u : Fin n, edgeVal (extIncidence G {a, v}) v u = 1 := by
                have hterm : ∀ u : Fin n,
                    edgeVal (extIncidence G {a, v}) v u = if u = a then 1 else 0 := by
                  intro u
                  by_cases hua : u = a
                  · subst hua
                    simp only [ite_true]
                    exact edgeVal_extIncidence_of_mem (G := G) he.symm (by simp) (by simp)
                  · simp only [hua, ite_false]
                    refine edgeVal_extIncidence_of_not fun ⟨hadj, _, hu⟩ ↦ ?_
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl
                    · exact hua rfl
                    · exact hadj rfl
                simp_rw [hterm]
                simp
              linarith
            · rw [extIncidence_inl_of_notMem G (by simp [hva, hvb])]
              have hsum : ∑ u : Fin n, edgeVal (extIncidence G {a, b}) v u = 0 :=
                Finset.sum_eq_zero fun u _ ↦
                  edgeVal_extIncidence_of_not fun ⟨_, hv, _⟩ ↦ by simp [hva, hvb] at hv
              linarith
  -- Apply `card_inequalities_ge_of_distinct_facets` to the `N` facets indexed by `Fin N ≃ ExtIdx G`
  let eN : Fin N ≃ ExtIdx G := (Fintype.equivFin (ExtIdx G)).symm
  have hN_ge : 2 ≤ N := by
    have : 2 ≤ n + n.choose 2 := by omega
    omega
  have hfacet : ∀ j : Fin N, IsFacetDefining (treePolytopeSystem G) (aVec (eN j)) 0 := by
    intro j
    rw [isFacetDefining_iff]
    refine ⟨ha_valid (eN j), le_antisymm ?_ ?_⟩
    · -- `affineDim F ≤ N - 2` since `F ⊆ {z | eulerFunctional G z = 1 ∧ aVec (eN j) ⬝ᵥ z = 0}`
      have hFsub :
          affineDim (treePolytopeSystem G ∩ {z | aVec (eN j) ⬝ᵥ z = 0}) ≤ (N - 1 : ℕ) - 1 := by
        refine affineDim_le_of_forall fun k hk ↦ ?_
        let Φ : ExtVec G →ₗ[ℝ] (Fin 2 → ℝ) :=
          { toFun := fun z i ↦ if i = 0 then eulerFunctional G z else aVec (eN j) ⬝ᵥ z
            map_add' := fun z₁ z₂ ↦ by
              funext i; fin_cases i
              · simp [eulerFunctional_add]
              · simp [dotProduct_add]
            map_smul' := fun r z ↦ by
              funext i; fin_cases i
              · simp [eulerFunctional_smul]
              · simp [dotProduct_smul] }
        have hsurj : Function.Surjective Φ := by
          intro y
          -- `extIncidence G (Wof (eN j))` maps to `(1, -1)`; another `j' ≠ j` maps to `(1, 0)`
          have hex_other : ∃ j' : Fin N, j' ≠ j := by
            by_cases hj0 : j.val = 0
            · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
          obtain ⟨j', hj'⟩ := hex_other
          let u₁ := extIncidence G (Wof (eN j'))
          let u₂ := extIncidence G (Wof (eN j))
          refine ⟨(y 0 + y 1) • u₁ + (-y 1) • u₂, ?_⟩
          funext i
          have h1e : eulerFunctional G u₁ = 1 :=
            eulerFunctional_extIncidence_of_isInducedTree (hW_tree _)
          have h2e : eulerFunctional G u₂ = 1 :=
            eulerFunctional_extIncidence_of_isInducedTree (hW_tree _)
          have h1a : aVec (eN j) ⬝ᵥ u₁ = 0 := by
            rw [ha_eval]; simp [eN.injective.ne hj']
          have h2a : aVec (eN j) ⬝ᵥ u₂ = -1 := by
            rw [ha_eval]; simp
          fin_cases i
          · change eulerFunctional G ((y 0 + y 1) • u₁ + (-y 1) • u₂) = y 0
            rw [eulerFunctional_add, eulerFunctional_smul, eulerFunctional_smul, h1e, h2e]
            ring
          · change aVec (eN j) ⬝ᵥ ((y 0 + y 1) • u₁ + (-y 1) • u₂) = y 1
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              h1a, h2a]
            ring
        have hle := hasAffIndepCard_le_of_surjective_eq Φ hsurj (fun i ↦ if i = 0 then 1 else 0)
          (fun z hz ↦ by
            funext i; fin_cases i
            · exact (mem_treePolytopeSystem_iff.mp hz.1).2
            · exact hz.2) hk
        omega
      rw [hdim_P]
      omega
    · -- `affineDim F ≥ N - 2` via the `N - 1` affinely independent vectors `Wof (eN j')` (`j' ≠ j`)
      rw [hdim_P]
      have hge : ((N - 1 : ℕ) : ℤ) - 1 ≤
          affineDim (treePolytopeSystem G ∩ {z | aVec (eN j) ⬝ᵥ z = 0}) := by
        refine le_affineDim_of_hasAffIndepCard ?_
        rw [hasAffIndepCard_iff]
        have hcard_ne : Fintype.card {i : Fin N // i ≠ j} = N - 1 := by
          have h1 := Fintype.card_subtype_compl (fun i : Fin N ↦ i = j)
          have h0 : Fintype.card {i : Fin N // i = j} = 1 := Fintype.card_unique
          rw [h0, Fintype.card_fin] at h1
          exact (Fintype.card_congr (Equiv.refl _)).trans h1
        let eSub : Fin (N - 1) ≃ {i : Fin N // i ≠ j} :=
          (Fintype.equivFinOfCardEq hcard_ne).symm
        let emb : Fin (N - 1) ↪ ExtIdx G :=
          ⟨fun t ↦ eN (eSub t).1, fun t₁ t₂ h ↦
            eSub.injective (Subtype.ext (eN.injective h))⟩
        refine ⟨fun t ↦ extIncidence G (Wof (emb t)), fun t ↦ ?_, haff.comp_embedding emb⟩
        refine ⟨hW_mem (emb t), ?_⟩
        rw [Set.mem_ofPred_eq, ha_eval]
        have hne : emb t ≠ eN j := eN.injective.ne (eSub t).2
        simp [hne]
      omega
  have hne : ∀ j : Fin N, (treePolytopeSystem G ∩ {z | aVec (eN j) ⬝ᵥ z = 0}).Nonempty := by
    intro j
    have hex_other : ∃ j' : Fin N, j' ≠ j := by
      by_cases hj0 : j.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
    obtain ⟨j', hj'⟩ := hex_other
    refine ⟨extIncidence G (Wof (eN j')), hW_mem (eN j'), ?_⟩
    rw [Set.mem_ofPred_eq, ha_eval]
    simp [eN.injective.ne hj']
  have hdist : Pairwise fun j k : Fin N ↦
      treePolytopeSystem G ∩ {z | aVec (eN j) ⬝ᵥ z = 0} ≠
      treePolytopeSystem G ∩ {z | aVec (eN k) ⬝ᵥ z = 0} := by
    intro j k hjk heq
    have hmem : extIncidence G (Wof (eN k)) ∈
        treePolytopeSystem G ∩ {z | aVec (eN j) ⬝ᵥ z = 0} := by
      refine ⟨hW_mem (eN k), ?_⟩
      rw [Set.mem_ofPred_eq, ha_eval]
      simp [eN.injective.ne hjk.symm]
    rw [heq] at hmem
    have hval : aVec (eN k) ⬝ᵥ extIncidence G (Wof (eN k)) = 0 := hmem.2
    rw [ha_eval] at hval
    simp at hval
  have hle := card_inequalities_ge_of_distinct_facets hsys hfacet hne hdist
  omega

/-- Formalization Note disproof of the literal `O(|V| · |𝒦|)` all-inequalities size reading of
Corollary 1.4 (`main.tex:429-431` with `main.tex:203`): for every constant `C : ℝ`, there is a
chordal graph `G = K_n` (`n ≥ 2`, `|𝒦| = 1`) such that EVERY linear inequality-and-equality system
describing `𝒯(G)` has strictly more than `C · |V| · |𝒦|` inequality rows. -/
theorem refute_treePolytope_linearSystem_O_V_K (C : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ (⊤ : SimpleGraph (Fin n)).IsChordal ∧
      ∀ {μ τ : Type*} [Fintype μ] [Finite τ]
        {A : Matrix μ (ExtIdx (⊤ : SimpleGraph (Fin n))) ℝ} {b : μ → ℝ}
        {E : Matrix τ (ExtIdx (⊤ : SimpleGraph (Fin n))) ℝ} {d : τ → ℝ},
        treePolytopeSystem (⊤ : SimpleGraph (Fin n)) = {z | A *ᵥ z ≤ b ∧ E *ᵥ z = d} →
        C * (Fintype.card (Fin n) : ℝ) *
            ((⊤ : SimpleGraph (Fin n)).maximalCliquesFinset.card : ℝ) <
          (Fintype.card μ : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
  let n : ℕ := 2 * k + 3
  have hn : 2 ≤ n := by omega
  refine ⟨n, hn, completeGraph_isChordal n, ?_⟩
  intro μ τ _ _ A b E d hsys
  have hlb := completeGraph_treePolytope_system_size_lower_bound hn hsys
  rw [Fintype.card_fin, completeGraph_maximalCliquesFinset_card n, Nat.cast_one, mul_one]
  have hch : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
  have hmul : (n : ℝ) * ((k : ℝ) + 1) ≤ (n + n.choose 2 : ℕ) := by
    have hnat : n * (k + 1) ≤ n + n.choose 2 := by
      have h2 : n * (n - 1) = (2 * k + 3) * (2 * k + 2) := by simp [n]
      have hdiv : n.choose 2 = (2 * k + 3) * (k + 1) := by
        rw [hch, h2]
        have : (2 * k + 3) * (2 * k + 2) = (2 * k + 3) * (k + 1) * 2 := by ring
        rw [this, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv]
      simp only [n]
      nlinarith
    exact_mod_cast hnat
  have hlbR : ((n + n.choose 2 : ℕ) : ℝ) ≤ (Fintype.card μ : ℝ) := by exact_mod_cast hlb
  have hC : C < (k : ℝ) := lt_of_le_of_lt (le_max_left C 0) hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  nlinarith

/-! ### Boundedness Remark on `C_4` (Theorems 1.3 and 2.13) -/

private theorem cycleGraph4_no_triangle :
    ∀ w u v : Fin 4, (cycleGraph 4).Adj w u → (cycleGraph 4).Adj w v →
      ¬ (cycleGraph 4).Adj u v := by
  decide

private theorem cycleGraph4_card_edgeSet :
    Fintype.card (cycleGraph 4).edgeSet = 4 := by
  classical
  have hall : (Finset.univ : Finset (cycleGraph 4).edgeSet) =
      Finset.univ.image (fun i : Fin 4 ↦
        (⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one (by omega) i⟩ :
          (cycleGraph 4).edgeSet)) := by
    ext ⟨e, he⟩
    simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
    induction e using Sym2.ind with
    | _ a b =>
      have hfin : ∀ x y : Fin 4, (cycleGraph 4).Adj x y → ∃ i : Fin 4, s(i, i + 1) = s(x, y) := by
        decide
      obtain ⟨i, hi⟩ := hfin a b he
      exact ⟨i, Subtype.ext hi⟩
  have h1 : (Finset.univ : Finset (cycleGraph 4).edgeSet).card = 4 := by
    rw [hall, Finset.card_image_of_injective]
    · simp
    · intro i j h
      have hpair : s(i, i + 1) = s(j, j + 1) := congrArg Subtype.val h
      have hinj : ∀ a b : Fin 4, s(a, a + 1) = s(b, b + 1) → a = b := by decide
      exact hinj i j hpair
  simpa [Finset.card_univ] using h1

/-- On `C_4`, `𝒫(C_4) = 𝒯(C_4)`: every clique in `N(w)` has size `≤ 1` and `C_4` is triangle-free,
so the path inequalities (6) are equivalent to the edge-clique inequalities `y_{wu} ≤ x_w`. -/
theorem pathPolytopeSystem_cycleGraph4_eq_treePolytopeSystem :
    pathPolytopeSystem (cycleGraph 4) = treePolytopeSystem (cycleGraph 4) := by
  classical
  ext z
  rw [mem_pathPolytopeSystem_iff, mem_treePolytopeSystem_iff]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ pathCone_subset_treeCone _ h, fun hz ↦ ?_⟩
  obtain ⟨hzv, hze, _⟩ := mem_treeCone_iff.mp hz
  rw [mem_pathCone_iff]
  refine ⟨hzv, hze, fun w K hKsub hKcl ↦ ?_⟩
  rw [pathInequalityLHS_eq]
  have hKcard : K.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact cycleGraph4_no_triangle w a b (hKsub ha) (hKsub hb) (hKcl ha hb hab)
  have hbound : ∀ u : Fin 4, edgeVal z w u ≤ z (.inl w) := fun u ↦ by
    by_cases hadj : (cycleGraph 4).Adj w u
    · have hcl : (cycleGraph 4).IsClique (({w, u} : Finset (Fin 4)) : Set (Fin 4)) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hab
      have h := sum_edgeVal_le_of_mem_treeCone hz (by simp : w ∈ ({w, u} : Finset (Fin 4))) hcl
      rw [Finset.sum_pair hadj.ne, edgeVal_of_not_adj _ ((cycleGraph 4).loopless.irrefl w),
        zero_add] at h
      exact h
    · rw [edgeVal_of_not_adj _ hadj]
      exact hzv w
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hKcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
    simp only [Finset.sum_empty, mul_zero, add_zero]
    have hCsub : commonNeighborsFinset (cycleGraph 4) (insert w (∅ : Finset (Fin 4))) ⊆
        {w - 1, w + 1} := by
      intro u hu
      rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff] at hu
      have hadj : (cycleGraph 4).Adj u w := hu.2 w (Set.mem_insert w _)
      have hmem : ∀ a b : Fin 4, (cycleGraph 4).Adj b a → b = a - 1 ∨ b = a + 1 := by decide
      rcases hmem w u hadj with rfl | rfl <;> simp
    calc ∑ u ∈ commonNeighborsFinset (cycleGraph 4) (insert w (∅ : Finset (Fin 4))),
            edgeVal z w u
        ≤ ∑ u ∈ ({w - 1, w + 1} : Finset (Fin 4)), edgeVal z w u :=
          Finset.sum_le_sum_of_subset_of_nonneg hCsub fun u _ _ ↦ edgeVal_nonneg hze w u
      _ = edgeVal z w (w - 1) + edgeVal z w (w + 1) := by
          refine Finset.sum_pair ?_
          fin_cases w <;> decide
      _ ≤ 2 * z (.inl w) := by linarith [hbound (w - 1), hbound (w + 1)]
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
    have hwu : (cycleGraph 4).Adj w u := hKsub (Finset.mem_singleton_self u)
    have hCempty : commonNeighborsFinset (cycleGraph 4) (insert w ({u} : Finset (Fin 4))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff] at hx
      exact cycleGraph4_no_triangle w u x hwu (hx.2 w (Set.mem_insert w _)).symm
        (hx.2 u (Set.mem_insert_of_mem w (by simp))).symm
    rw [hCempty, Finset.sum_singleton, Finset.sum_empty, zero_add]
    linarith [hbound u]

/-- **Boundedness remark on `C_4`** (clarifying Theorems 1.3 and 2.13):
On the non-chordal graph `C_4`, `𝒯(C_4) = 𝒫(C_4)` is unbounded (hence not a binary polytope),
yet EVERY extreme point of `𝒯(C_4) = 𝒫(C_4)` is binary (`∈ {0, 1}^{V ⊕ E}`). -/
theorem cycleGraph4_treePolytopeSystem_unbounded_and_binary_extremePoints :
    ¬ IsBinaryPolytope (treePolytopeSystem (cycleGraph 4)) ∧
    ∀ z ∈ (treePolytopeSystem (cycleGraph 4)).extremePoints ℝ, IsBinaryVec z := by
  classical
  have hnc : ¬ (cycleGraph 4).IsChordal := by
    rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
    push Not
    exact ⟨4, le_rfl, ⟨SimpleGraph.Embedding.refl⟩⟩
  refine ⟨fun hbin ↦ hnc ((isChordal_iff_isBinaryPolytope_treePolytopeSystem _).mpr hbin), ?_⟩
  intro z hzext
  have hzT : z ∈ treePolytopeSystem (cycleGraph 4) := extremePoints_subset hzext
  obtain ⟨hzC, hzeul⟩ := mem_treePolytopeSystem_iff.mp hzT
  obtain ⟨hzv, hze, _⟩ := mem_treeCone_iff.mp hzC
  -- Step 1: Some edge `e₀` of `C_4` has `z (.inr e₀) = 0` (else `z ± ε·1 ∈ 𝒯`)
  have hex_zero : ∃ e₀ : (cycleGraph 4).edgeSet, z (.inr e₀) = 0 := by
    by_contra hpos
    push Not at hpos
    have hpos' : ∀ e : (cycleGraph 4).edgeSet, 0 < z (.inr e) := fun e ↦
      lt_of_le_of_ne (hze e) (Ne.symm (hpos e))
    have hneE : (Finset.univ : Finset (cycleGraph 4).edgeSet).Nonempty :=
      ⟨⟨s(0, 1), by simp [cycleGraph_adj]⟩, Finset.mem_univ _⟩
    obtain ⟨e_min, _, he_min⟩ := Finset.exists_min_image Finset.univ (fun e ↦ z (.inr e)) hneE
    let ε : ℝ := z (.inr e_min) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hpos' e_min]
    have hε_le_e : ∀ e : (cycleGraph 4).edgeSet, ε ≤ z (.inr e) := fun e ↦ by
      have hmin := he_min e (Finset.mem_univ e)
      dsimp only [ε]
      linarith [hpos' e_min]
    have hε_le_v : ∀ v : Fin 4, ε ≤ z (.inl v) := fun v ↦ by
      have hadj : (cycleGraph 4).Adj v (v + 1) := TauCeti.cycleGraph_adj_add_one (by omega) v
      have hcl : (cycleGraph 4).IsClique (({v, v + 1} : Finset (Fin 4)) : Set (Fin 4)) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hab
      have hle :=
        sum_edgeVal_le_of_mem_treeCone hzC (by simp : v ∈ ({v, v + 1} : Finset (Fin 4))) hcl
      rw [Finset.sum_pair hadj.ne, edgeVal_of_not_adj _ ((cycleGraph 4).loopless.irrefl v),
        zero_add, edgeVal_of_adj _ hadj] at hle
      linarith [hε_le_e ⟨s(v, v + 1), hadj⟩]
    let ones : ExtVec (cycleGraph 4) := fun _ ↦ 1
    have hones_eul : eulerFunctional (cycleGraph 4) ones = 0 := by
      rw [eulerFunctional_eq]
      simp only [ones, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hcard4 : Fintype.card (cycleGraph 4).edgeSet = 4 := by
        convert cycleGraph4_card_edgeSet
      rw [hcard4]
      norm_num
    have hshift : ∀ t : ℝ, -ε ≤ t → z + t • ones ∈ treePolytopeSystem (cycleGraph 4) := by
      intro t ht
      rw [mem_treePolytopeSystem_iff, mem_treeCone_iff]
      refine ⟨⟨fun v ↦ ?_, fun e ↦ ?_, fun v K hvK hKmax ↦ ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, ones, smul_eq_mul, mul_one]
        linarith [hε_le_v v]
      · simp only [Pi.add_apply, Pi.smul_apply, ones, smul_eq_mul, mul_one]
        linarith [hε_le_e e]
      · -- Every maximal clique of `C_4` has size 2 (an edge `{v, u}`)
        have hKpair : ∃ u : Fin 4, (cycleGraph 4).Adj v u ∧ K = {v, u} := by
          have hex_u : ∃ u ∈ K, u ≠ v := by
            by_contra hno
            push Not at hno
            have hKeq : K = {v} := by
              ext x; simp only [Finset.mem_singleton]
              exact ⟨hno x, fun h ↦ h ▸ hvK⟩
            have hadj : (cycleGraph 4).Adj v (v + 1) :=
              TauCeti.cycleGraph_adj_add_one (by omega) v
            have hcl : (cycleGraph 4).IsClique (({v, v + 1} : Finset (Fin 4)) : Set (Fin 4)) := by
              intro a ha b hb hab
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact absurd rfl hab
              · exact hadj
              · exact hadj.symm
              · exact absurd rfl hab
            have hsub := hKmax.le_of_ge hcl (by rw [hKeq]; simp)
            have hmem : v + 1 ∈ K := hsub (by simp)
            exact hadj.ne.symm (hno (v + 1) hmem)
          obtain ⟨u, huK, huv⟩ := hex_u
          refine ⟨u, hKmax.prop hvK huK huv.symm, ?_⟩
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hxK
            by_cases hxv : x = v
            · exact Or.inl hxv
            · by_cases hxu : x = u
              · exact Or.inr hxu
              · exact absurd (hKmax.prop huK hxK (Ne.symm hxu))
                  (cycleGraph4_no_triangle v u x (hKmax.prop hvK huK huv.symm)
                    (hKmax.prop hvK hxK (Ne.symm hxv)))
          · rintro (rfl | rfl) <;> assumption
        obtain ⟨u, hvu, rfl⟩ := hKpair
        rw [Finset.sum_pair hvu.ne, edgeVal_of_not_adj _ ((cycleGraph 4).loopless.irrefl v),
          zero_add, edgeVal_of_adj _ hvu]
        have hle := (mem_treeCone_iff.mp hzC).2.2 v {v, u} (by simp) hKmax
        rw [Finset.sum_pair hvu.ne, edgeVal_of_not_adj _ ((cycleGraph 4).loopless.irrefl v),
          zero_add, edgeVal_of_adj _ hvu] at hle
        simp only [Pi.add_apply, Pi.smul_apply, ones, smul_eq_mul, mul_one]
        linarith
      · rw [eulerFunctional_add, eulerFunctional_smul, hones_eul, mul_zero, add_zero, hzeul]
    have hmem_open : z ∈ openSegment ℝ (z + (-ε) • ones) (z + ε • ones) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext idx
      simp only [Pi.add_apply, Pi.smul_apply, ones, smul_eq_mul]
      ring
    have heq := (mem_extremePoints_iff_left.mp hzext).2
      _ (hshift (-ε) le_rfl) _ (hshift ε (by linarith)) hmem_open
    have h0 := congrFun heq (.inl 0)
    simp only [Pi.add_apply, Pi.smul_apply, ones, smul_eq_mul, mul_one] at h0
    linarith
  -- Step 2: Delete `e₀` from `C_4` to obtain a chordal path `P` on `Fin 4`
  obtain ⟨e₀, he₀⟩ := hex_zero
  let P : SimpleGraph (Fin 4) := (cycleGraph 4).deleteEdges {e₀.1}
  have hP_le : P ≤ cycleGraph 4 := SimpleGraph.deleteEdges_le _
  have hP_chordal : P.IsChordal := by
    rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
    intro m hm
    refine ⟨fun f ↦ ?_⟩
    have hm4 : m ≤ 4 := by
      have hcard := Fintype.card_le_of_injective f f.injective
      simpa [Fintype.card_fin] using hcard
    have hmeq : m = 4 := by omega
    subst hmeq
    have hP_card : Fintype.card P.edgeSet ≤ 3 := by
      have hsub : (Finset.univ.filter fun e : (cycleGraph 4).edgeSet ↦ e.1 ∈ P.edgeSet) ⊆
          (Finset.univ : Finset (cycleGraph 4).edgeSet).erase e₀ := by
        intro e he
        refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ e⟩
        have hmemP : e.1 ∈ P.edgeSet := (Finset.mem_filter.mp he).2
        rw [h] at hmemP
        rcases e₀ with ⟨e₀v, _⟩
        induction e₀v using Sym2.ind with
        | _ a b => exact (SimpleGraph.deleteEdges_adj.mp hmemP).2 (Set.mem_singleton _)
      have hle_filt : Fintype.card P.edgeSet ≤
          (Finset.univ.filter fun e : (cycleGraph 4).edgeSet ↦ e.1 ∈ P.edgeSet).card := by
        let g : P.edgeSet → {e : (cycleGraph 4).edgeSet // e.1 ∈ P.edgeSet} := fun e ↦
          ⟨⟨e.1, SimpleGraph.edgeSet_mono hP_le e.2⟩, e.2⟩
        have hg : Function.Injective g := fun e₁ e₂ h ↦ Subtype.ext (by
          have := congrArg (fun x ↦ x.1.1) h; exact this)
        simpa [Fintype.card_subtype] using Fintype.card_le_of_injective g hg
      have herase : ((Finset.univ : Finset (cycleGraph 4).edgeSet).erase e₀).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ,
          cycleGraph4_card_edgeSet]
      exact le_trans hle_filt (le_trans (Finset.card_le_card hsub) (le_of_eq herase))
    have hge4 : 4 ≤ Fintype.card P.edgeSet := by
      let g : Fin 4 → P.edgeSet := fun i ↦
        ⟨s(f i, f (i + 1)), f.map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)⟩
      have hg : Function.Injective g := by
        intro i j h
        have hp : s(f i, f (i + 1)) = s(f j, f (j + 1)) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hp
        rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact f.injective h1
        · have hi1 := f.injective h1
          have hi2 := f.injective h2
          fin_cases i <;> fin_cases j <;> simp at hi1 hi2
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hg
    omega
  -- Restrict `z` to `P` and define the zero-extension linear map `L : ExtVec P → ExtVec C_4`
  let zP : ExtVec P := fun idx ↦
    match idx with
    | .inl v => z (.inl v)
    | .inr e => z (.inr ⟨e.1, SimpleGraph.edgeSet_mono hP_le e.2⟩)
  let L : ExtVec P →ₗ[ℝ] ExtVec (cycleGraph 4) :=
    { toFun := fun w idx ↦
        match idx with
        | .inl v => w (.inl v)
        | .inr e => if h : e.1 ∈ P.edgeSet then w (.inr ⟨e.1, h⟩) else 0
      map_add' := fun w₁ w₂ ↦ by
        funext idx
        cases idx with
        | inl v => rfl
        | inr e => dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c w ↦ by
        funext idx
        cases idx with
        | inl v => rfl
        | inr e => dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  have hLz : L zP = z := by
    funext idx
    cases idx with
    | inl v => rfl
    | inr e =>
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, zP]
      by_cases h : e.1 ∈ P.edgeSet
      · simp [h]
      · simp only [h, dite_false]
        have heq : e = e₀ := by
          apply Subtype.ext
          rcases e with ⟨ev, hev⟩
          induction ev using Sym2.ind with
          | _ a b =>
            by_contra hne
            exact h (SimpleGraph.deleteEdges_adj.mpr ⟨hev, hne⟩)
        rw [heq, he₀]
  have hzP_mem : zP ∈ treePolytopeSystem P := by
    rw [mem_treePolytopeSystem_iff, mem_treeCone_iff]
    refine ⟨⟨fun v ↦ hzv v, fun e ↦ hze _, fun v K hvK hKmax ↦ ?_⟩, ?_⟩
    · have hKcl : (cycleGraph 4).IsClique (K : Set (Fin 4)) :=
        fun a ha b hb hab ↦ hP_le (hKmax.prop ha hb hab)
      calc ∑ u ∈ K, edgeVal zP v u
          ≤ ∑ u ∈ K, edgeVal z v u := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            by_cases hP : P.Adj v u
            · rw [edgeVal_of_adj _ hP, edgeVal_of_adj _ (hP_le hP)]
            · rw [edgeVal_of_not_adj _ hP]; exact edgeVal_nonneg hze v u
        _ ≤ z (.inl v) := sum_edgeVal_le_of_mem_treeCone hzC hvK hKcl
    · rw [eulerFunctional_eq] at hzeul ⊢
      have he_eq : ∑ e : P.edgeSet, zP (.inr e) = ∑ e : (cycleGraph 4).edgeSet, z (.inr e) := by
        symm
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e₀), he₀, add_zero]
        symm
        refine Finset.sum_bij (fun e _ ↦ ⟨e.1, SimpleGraph.edgeSet_mono hP_le e.2⟩) ?_ ?_ ?_ ?_
        · intro e _
          refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
          have hmem : e₀.1 ∈ P.edgeSet := by rw [← congrArg Subtype.val h]; exact e.2
          rcases e₀ with ⟨e₀v, _⟩
          induction e₀v using Sym2.ind with
          | _ a b => exact (SimpleGraph.deleteEdges_adj.mp hmem).2 (Set.mem_singleton _)
        · intro e₁ _ e₂ _ h
          exact Subtype.ext (congrArg (Subtype.val : (cycleGraph 4).edgeSet → Sym2 (Fin 4)) h)
        · rintro ⟨e, he⟩ hmem
          have hne : (⟨e, he⟩ : (cycleGraph 4).edgeSet) ≠ e₀ := Finset.ne_of_mem_erase hmem
          have hmemP : e ∈ P.edgeSet := by
            induction e using Sym2.ind with
            | _ a b =>
              exact SimpleGraph.deleteEdges_adj.mpr ⟨he, fun h ↦ hne (Subtype.ext h)⟩
          exact ⟨⟨e, hmemP⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [he_eq]
      exact hzeul
  -- Since `P` is chordal, `zP ∈ conv(inducedTreeVectors P)`, so `z = L zP ∈ conv(L '' ...)`
  rw [treePolytopeSystem_eq_inducedTreePolytope hP_chordal, inducedTreePolytope_eq] at hzP_mem
  have hz_conv : z ∈ convexHull ℝ (L '' inducedTreeVectors P) := by
    rw [← hLz, ← LinearMap.image_convexHull]
    exact Set.mem_image_of_mem L hzP_mem
  have himg_sub : L '' inducedTreeVectors P ⊆ treePolytopeSystem (cycleGraph 4) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨W, hW, rfl⟩ := mem_inducedTreeVectors_iff.mp hw
    rw [mem_treePolytopeSystem_iff, mem_treeCone_iff]
    refine ⟨⟨fun v ↦ ?_, fun e ↦ ?_, fun v K hvK hKmax ↦ ?_⟩, ?_⟩
    · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rcases extIncidence_binary P W (.inl v) with h | h <;> linarith
    · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs
      · rcases extIncidence_binary P W (.inr _) with h | h <;> linarith
      · exact le_rfl
    · -- On `C_4`, every maximal clique `K` containing `v` is an edge `{v, u}`
      have hKcard : K.card ≤ 2 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨a, haK, b, hbK, c, hcK, hab, hac, hbc⟩ :=
          Finset.two_lt_card.mp hgt
        have h1 : (cycleGraph 4).Adj a b := hKmax.prop haK hbK hab
        have h2 : (cycleGraph 4).Adj b c := hKmax.prop hbK hcK hbc
        have h3 : (cycleGraph 4).Adj a c := hKmax.prop haK hcK hac
        exact cycleGraph4_no_triangle a b c h1 h3 h2
      have hK_erase : (K.erase v).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hvK]; omega
      rw [← Finset.sum_erase_add _ _ hvK,
        edgeVal_of_not_adj _ ((cycleGraph 4).loopless.irrefl v), add_zero]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK_erase with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        rcases extIncidence_binary P W (.inl v) with h | h <;> linarith
      · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
        rw [hu_eq, Finset.sum_singleton]
        have huK : u ∈ K := Finset.mem_of_mem_erase (hu_eq ▸ Finset.mem_singleton_self u)
        have huv : u ≠ v := Finset.ne_of_mem_erase (hu_eq ▸ Finset.mem_singleton_self u)
        have hvu : (cycleGraph 4).Adj v u := hKmax.prop hvK huK huv.symm
        rw [edgeVal_of_adj _ hvu]
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hmemP
        · have hle := extIncidence_mem_treeCone hW
          have hclP : P.IsClique (({v, u} : Finset (Fin 4)) : Set (Fin 4)) := by
            intro a ha b hb hab
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · exact hmemP
            · exact hmemP.symm
            · exact absurd rfl hab
          have h :=
            sum_edgeVal_le_of_mem_treeCone hle (by simp : v ∈ ({v, u} : Finset (Fin 4))) hclP
          rw [Finset.sum_pair huv.symm, edgeVal_of_not_adj _ (P.loopless.irrefl v),
            zero_add, edgeVal_of_adj _ hmemP] at h
          exact h
        · rcases extIncidence_binary P W (.inl v) with h | h <;> linarith
    · rw [eulerFunctional_eq]
      have heulP := eulerFunctional_extIncidence_of_isInducedTree hW
      rw [eulerFunctional_eq] at heulP
      have he_eq : ∑ e : (cycleGraph 4).edgeSet, L (extIncidence P W) (.inr e) =
          ∑ e : P.edgeSet, extIncidence P W (.inr e) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e₀)]
        have h0 : L (extIncidence P W) (.inr e₀) = 0 := by
          dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with h
          · exfalso
            rcases e₀ with ⟨e₀v, _⟩
            induction e₀v using Sym2.ind with
            | _ a b => exact (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton _)
          · rfl
        rw [h0, add_zero]
        symm
        refine Finset.sum_bij (fun e _ ↦ ⟨e.1, SimpleGraph.edgeSet_mono hP_le e.2⟩) ?_ ?_ ?_ ?_
        · intro e _
          refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
          have hmem : e₀.1 ∈ P.edgeSet := by rw [← congrArg Subtype.val h]; exact e.2
          rcases e₀ with ⟨e₀v, _⟩
          induction e₀v using Sym2.ind with
          | _ a b => exact (SimpleGraph.deleteEdges_adj.mp hmem).2 (Set.mem_singleton _)
        · intro e₁ _ e₂ _ h
          exact Subtype.ext (congrArg (Subtype.val : (cycleGraph 4).edgeSet → Sym2 (Fin 4)) h)
        · rintro ⟨e, he⟩ hmem
          have hne : (⟨e, he⟩ : (cycleGraph 4).edgeSet) ≠ e₀ := Finset.ne_of_mem_erase hmem
          have hmemP : e ∈ P.edgeSet := by
            induction e using Sym2.ind with
            | _ a b => exact SimpleGraph.deleteEdges_adj.mpr ⟨he, fun h ↦ hne (Subtype.ext h)⟩
          exact ⟨⟨e, hmemP⟩, Finset.mem_univ _, rfl⟩
        · intro e _
          dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          simp [e.2]
      rw [he_eq]
      exact heulP
  -- Since `z ∈ convexHull ℝ S ⊆ 𝒯(C_4)` and `z` is extreme in `𝒯(C_4)`, `z` is extreme in `conv S`!
  have hz_ext_conv : z ∈ (convexHull ℝ (L '' inducedTreeVectors P)).extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hz_conv, fun a ha b hb hseg ↦ ?_⟩
    have hconv_sub :
        convexHull ℝ (L '' inducedTreeVectors P) ⊆ treePolytopeSystem (cycleGraph 4) := by
      refine convexHull_min himg_sub ?_
      -- `treePolytopeSystem` is convex
      intro x hx y hy a' b' ha' hb' hab
      rw [mem_treePolytopeSystem_iff, mem_treeCone_iff] at hx hy ⊢
      refine ⟨⟨fun v ↦ add_nonneg (mul_nonneg ha' (hx.1.1 v)) (mul_nonneg hb' (hy.1.1 v)),
        fun e ↦ add_nonneg (mul_nonneg ha' (hx.1.2.1 e)) (mul_nonneg hb' (hy.1.2.1 e)),
        fun v K hvK hKmax ↦ ?_⟩, ?_⟩
      · simp only [edgeVal_add, edgeVal_smul, Finset.sum_add_distrib, ← Finset.mul_sum,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx.1.2.2 v K hvK hKmax, hy.1.2.2 v K hvK hKmax]
      · rw [eulerFunctional_add, eulerFunctional_smul, eulerFunctional_smul, hx.2, hy.2]
        linarith
    exact (mem_extremePoints_iff_left.mp hzext).2 a (hconv_sub ha) b (hconv_sub hb) hseg
  -- Every element of `L '' inducedTreeVectors P` is binary!
  have hS_bin : ∀ v ∈ L '' inducedTreeVectors P, IsBinaryVec v := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨W, _, rfl⟩ := mem_inducedTreeVectors_iff.mp hw
    rw [isBinaryVec_iff]
    rintro (v | e)
    · exact extIncidence_binary P W (.inl v)
    · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs
      · exact extIncidence_binary P W (.inr _)
      · exact Or.inl rfl
  rw [extremePoints_convexHull_binary hS_bin] at hz_ext_conv
  exact hS_bin z hz_ext_conv

end Papers.arxiv_2512_08554
