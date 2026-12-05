module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merina Aruja, Lisa Mathew, Jayakrishna
   Vijayakumar, "On Quantum Context-Free Grammars", arXiv:2505.13937,
   https://arxiv.org/abs/2505.13937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13937.Defs

import Mathlib.Data.Set.Finite.Range
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Finite-Support Evolution Operators, Leftmost Uniqueness, and Finite-Matrix Unitarity

This file establishes three structural foundations for `arXiv:2505.13937`:

1. **Leftmost derivation uniqueness**: Every leftmost rewrite decomposes the source sentential form
   uniquely into terminal prefix, leftmost nonterminal, and suffix, so a `LeftmostDeriv` is
   uniquely determined by its sequence of applied production rules.
2. **Finite single-step branching (`main.tex:219`)**: From any sentential form, only finitely many
   sentential forms are reachable in one step, and conversely any sentential form is reachable in
   one step from only finitely many distinct sentential forms. Consequently, every row and every
   column of the evolution matrix `U_a` (both unrestricted and leftmost) has finite support.
3. **Finite-matrix unitarity bridge**: When `n = 1` and `RowIndex G ≃ ColIndex G a` is finite,
   `QuantumCFG.IsUnitaryEvolution` coincides with `Matrix.unitaryGroup`; moreover, for arbitrary
   `n`, any finite unitary evolution matrix must have equal row and column cardinalities.
-/

public section

namespace Papers.arxiv_2505_13937

open scoped InnerProductSpace Matrix

/-! ### Leftmost Rewrite and Derivation Uniqueness -/

/-- Decomposition of a sentential form at its leftmost nonterminal is unique. -/
theorem leftmost_decomposition_unique {T N : Type*}
    {x₁ x₂ : List T} {A₁ A₂ : N} {y₁ y₂ : List (Symbol T N)}
    (h : x₁.map Symbol.terminal ++ [Symbol.nonterminal A₁] ++ y₁ =
      x₂.map Symbol.terminal ++ [Symbol.nonterminal A₂] ++ y₂) :
    x₁ = x₂ ∧ A₁ = A₂ ∧ y₁ = y₂ := by
  induction x₁ generalizing x₂ with
  | nil =>
    cases x₂ with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
        Symbol.nonterminal.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
    | cons t₂ x₂' =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append,
        List.cons.injEq, reduceCtorEq, false_and] at h
  | cons t₁ x₁' ih =>
    cases x₂ with
    | nil =>
      simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append,
        List.cons.injEq, reduceCtorEq, false_and] at h
    | cons t₂ x₂' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Symbol.terminal.injEq] at h
      rcases ih h.2 with ⟨hx, hA, hy⟩
      exact ⟨congrArg₂ List.cons h.1 hx, hA, hy⟩

/-- Two leftmost rewrites from the same source string necessarily rewrite the same nonterminal. -/
theorem LeftmostRewrites.unique_input {T N : Type*} {r₁ r₂ : ContextFreeRule T N}
    {s t₁ t₂ : List (Symbol T N)}
    (h₁ : LeftmostRewrites r₁ s t₁) (h₂ : LeftmostRewrites r₂ s t₂) :
    r₁.input = r₂.input := by
  rcases leftmostRewrites_iff.mp h₁ with ⟨x₁, y₁, hs₁, _⟩
  rcases leftmostRewrites_iff.mp h₂ with ⟨x₂, y₂, hs₂, _⟩
  exact (leftmost_decomposition_unique (hs₁.symm.trans hs₂)).2.1

/-- A given rule `r` determines at most one leftmost rewrite target from a source string `s`. -/
theorem LeftmostRewrites.unique_target {T N : Type*} {r : ContextFreeRule T N}
    {s t₁ t₂ : List (Symbol T N)}
    (h₁ : LeftmostRewrites r s t₁) (h₂ : LeftmostRewrites r s t₂) :
    t₁ = t₂ := by
  rcases leftmostRewrites_iff.mp h₁ with ⟨x₁, y₁, hs₁, ht₁⟩
  rcases leftmostRewrites_iff.mp h₂ with ⟨x₂, y₂, hs₂, ht₂⟩
  rcases leftmost_decomposition_unique (hs₁.symm.trans hs₂) with ⟨hx, _, hy⟩
  subst hx
  subst hy
  exact ht₁.trans ht₂.symm

/-- A purely terminal string admits no leftmost rewrite step. -/
theorem LeftmostRewrites.not_map_terminal {T N : Type*} {r : ContextFreeRule T N}
    {w : List T} {v : List (Symbol T N)} :
    ¬ LeftmostRewrites r (w.map Symbol.terminal) v := by
  intro h
  rcases leftmostRewrites_iff.mp h with ⟨x, y, hx, _⟩
  have hmem : Symbol.nonterminal r.input ∈ w.map Symbol.terminal := by
    rw [hx]
    simp only [List.mem_append, List.mem_singleton, true_or, or_true]
  simp only [List.mem_map, reduceCtorEq, and_false, exists_false] at hmem

/-- A leftmost derivation is uniquely determined by its list of applied rules. -/
theorem LeftmostDeriv.ext_rules {T : Type*} {N : Type} {n : ℕ} {G : QuantumCFG T N n}
    {s u : List (Symbol T N)} {d₁ d₂ : LeftmostDeriv G s u}
    (h : d₁.rules = d₂.rules) : d₁ = d₂ := by
  induction d₁ with
  | nil s =>
    cases d₂ with
    | nil _ => rfl
    | cons _ _ _ => simp only [LeftmostDeriv.rules_nil, LeftmostDeriv.rules_cons,
        reduceCtorEq] at h
  | cons hr₁ hstep₁ rest₁ ih =>
    cases d₂ with
    | nil _ => simp only [LeftmostDeriv.rules_cons, LeftmostDeriv.rules_nil,
        reduceCtorEq] at h
    | cons hr₂ hstep₂ rest₂ =>
      simp only [LeftmostDeriv.rules_cons, List.cons.injEq] at h
      rcases h with ⟨hr_eq, hrest_eq⟩
      subst hr_eq
      have ht : _ = _ := LeftmostRewrites.unique_target hstep₁ hstep₂
      subst ht
      have hrest : rest₁ = rest₂ := ih hrest_eq
      subst hrest
      rfl

/-- Any leftmost derivation starting from a purely terminal string is the empty derivation. -/
theorem LeftmostDeriv.rules_eq_nil_of_map_terminal {T : Type*} {N : Type} {n : ℕ}
    {G : QuantumCFG T N n} {w : List T} {u : List (Symbol T N)}
    (d : LeftmostDeriv G (w.map Symbol.terminal) u) :
    d.rules = [] := by
  cases d with
  | nil _ => exact LeftmostDeriv.rules_nil _
  | cons _ hstep _ => exact (LeftmostRewrites.not_map_terminal hstep).elim

/-! ### Finite Single-Step Branching (`main.tex:219`) -/

/-- Applying a fixed context-free rule `r` to a fixed string `s` yields only finitely many target
strings. -/
theorem finite_rewrites_from {T N : Type*}
    (r : ContextFreeRule T N) (s : List (Symbol T N)) :
    { w : List (Symbol T N) | r.Rewrites s w }.Finite := by
  refine (Set.finite_range fun k : Fin (s.length + 1) ↦
    s.take k.1 ++ r.output ++ s.drop (k.1 + 1)).subset ?_
  intro w hw
  rw [Set.mem_ofPred_eq, ContextFreeRule.rewrites_iff] at hw
  rcases hw with ⟨p, q, hs, rfl⟩
  have hk : p.length < s.length + 1 := by
    rw [hs]
    simp only [List.length_append, List.length_singleton]
    omega
  refine ⟨⟨p.length, hk⟩, ?_⟩
  have htake : s.take p.length = p := by
    rw [hs, List.append_assoc, List.take_left]
  have hdrop : s.drop (p.length + 1) = q := by
    rw [hs]
    have hlen : (p ++ [Symbol.nonterminal r.input]).length = p.length + 1 := by
      simp only [List.length_append, List.length_singleton]
    rw [← hlen, List.drop_left]
  dsimp only
  rw [htake, hdrop]

/-- A fixed string `w` can be obtained by a single application of a fixed rule `r` from only
finitely many predecessor strings (including when `r.output = []`). -/
theorem finite_rewrites_to {T N : Type*}
    (r : ContextFreeRule T N) (w : List (Symbol T N)) :
    { s : List (Symbol T N) | r.Rewrites s w }.Finite := by
  refine (Set.finite_range fun k : Fin (w.length + 1) ↦
    w.take k.1 ++ [Symbol.nonterminal r.input] ++ w.drop (k.1 + r.output.length)).subset ?_
  intro s hs
  rw [Set.mem_ofPred_eq, ContextFreeRule.rewrites_iff] at hs
  rcases hs with ⟨p, q, rfl, hw⟩
  have hk : p.length < w.length + 1 := by
    rw [hw]
    simp only [List.length_append]
    omega
  refine ⟨⟨p.length, hk⟩, ?_⟩
  have htake : w.take p.length = p := by
    rw [hw, List.append_assoc, List.take_left]
  have hdrop : w.drop (p.length + r.output.length) = q := by
    rw [hw]
    have hlen : (p ++ r.output).length = p.length + r.output.length := by
      simp only [List.length_append]
    rw [← hlen, List.drop_left]
  dsimp only
  rw [htake, hdrop]

namespace QuantumCFG

variable {T : Type*} {N : Type} {n : ℕ}

/-- Forward finiteness (`main.tex:219`): from any given sentential form `s`, only finitely many
sentential forms are reachable in a single derivation step. -/
theorem finite_one_step_from (G : QuantumCFG T N n) (s : List (Symbol T N)) :
    { w : List (Symbol T N) | G.Produces s w }.Finite := by
  have hsub : { w : List (Symbol T N) | G.Produces s w } ⊆
      ⋃ r ∈ (G.rules : Set (ContextFreeRule T N)), { w | r.Rewrites s w } := by
    intro w hw
    rcases hw with ⟨r, hr, hrw⟩
    exact Set.mem_biUnion hr hrw
  exact (G.rules.finite_toSet.biUnion fun r _ ↦ finite_rewrites_from r s).subset hsub

/-- Backward finiteness (`main.tex:219`): any given sentential form `w` can be reached in a single
derivation step from only finitely many distinct sentential forms. -/
theorem finite_one_step_to (G : QuantumCFG T N n) (w : List (Symbol T N)) :
    { s : List (Symbol T N) | G.Produces s w }.Finite := by
  have hsub : { s : List (Symbol T N) | G.Produces s w } ⊆
      ⋃ r ∈ (G.rules : Set (ContextFreeRule T N)), { s | r.Rewrites s w } := by
    intro s hs
    rcases hs with ⟨r, hr, hrw⟩
    exact Set.mem_biUnion hr hrw
  exact (G.rules.finite_toSet.biUnion fun r _ ↦ finite_rewrites_to r w).subset hsub

/-- Every row of the evolution matrix `U_a` has finite support (`main.tex:219, 240`). -/
theorem evolutionMatrix_row_finite_support (G : QuantumCFG T N n) (a : T) (i : RowIndex G) :
    { j : ColIndex G a | G.evolutionMatrix a i j ≠ 0 }.Finite := by
  let f : ColIndex G a → ContextFreeRule T N × List (Symbol T N) :=
    fun j ↦ (j.rule, j.form)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    rcases Prod.mk.inj h with ⟨hr, hform⟩
    exact ColIndex.ext hform hr
  have hfin : (⋃ r ∈ (G.rules : Set (ContextFreeRule T N)),
      (Prod.mk r) '' { w | r.Rewrites i.form w }).Finite :=
    G.rules.finite_toSet.biUnion fun r _ ↦ (finite_rewrites_from r i.form).image _
  refine (hfin.preimage hf_inj.injOn).subset ?_
  intro j hj
  rw [Set.mem_ofPred_eq] at hj
  by_contra hnot
  have hrw : ¬ j.rule.Rewrites i.form j.form := by
    intro hrw
    exact hnot (Set.mem_biUnion j.rule_mem ⟨j.form, hrw, rfl⟩)
  exact hj (G.evolutionMatrix_of_not_rewrites a i j hrw)

/-- Every column of the evolution matrix `U_a` has finite support (`main.tex:219, 240`). -/
theorem evolutionMatrix_col_finite_support (G : QuantumCFG T N n) (a : T) (j : ColIndex G a) :
    { i : RowIndex G | G.evolutionMatrix a i j ≠ 0 }.Finite := by
  have hf_inj : Function.Injective (RowIndex.form (G := G)) := fun _ _ h ↦ RowIndex.ext h
  refine ((finite_rewrites_to j.rule j.form).preimage hf_inj.injOn).subset ?_
  intro i hi
  rw [Set.mem_ofPred_eq] at hi
  by_contra hnot
  exact hi (G.evolutionMatrix_of_not_rewrites a i j hnot)

/-- Every row of the leftmost evolution matrix `U_a` has finite support. -/
theorem leftmostEvolutionMatrix_row_finite_support (G : QuantumCFG T N n) (a : T) (i : RowIndex G) :
    { j : LeftmostColIndex G a | G.leftmostEvolutionMatrix a i j ≠ 0 }.Finite := by
  let f : LeftmostColIndex G a → ContextFreeRule T N × List (Symbol T N) :=
    fun j ↦ (j.rule, j.form)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    rcases Prod.mk.inj h with ⟨hr, hform⟩
    exact LeftmostColIndex.ext hform hr
  have hfin : (⋃ r ∈ (G.rules : Set (ContextFreeRule T N)),
      (Prod.mk r) '' { w | r.Rewrites i.form w }).Finite :=
    G.rules.finite_toSet.biUnion fun r _ ↦ (finite_rewrites_from r i.form).image _
  refine (hfin.preimage hf_inj.injOn).subset ?_
  intro j hj
  rw [Set.mem_ofPred_eq] at hj
  by_contra hnot
  have hrw : ¬ LeftmostRewrites j.rule i.form j.form := by
    intro hrw
    exact hnot (Set.mem_biUnion j.rule_mem ⟨j.form, hrw.toRewrites, rfl⟩)
  exact hj (G.leftmostEvolutionMatrix_of_not_rewrites a i j hrw)

/-- Every column of the leftmost evolution matrix `U_a` has finite support. -/
theorem leftmostEvolutionMatrix_col_finite_support (G : QuantumCFG T N n) (a : T)
    (j : LeftmostColIndex G a) :
    { i : RowIndex G | G.leftmostEvolutionMatrix a i j ≠ 0 }.Finite := by
  have hf_inj : Function.Injective (RowIndex.form (G := G)) := fun _ _ h ↦ RowIndex.ext h
  refine ((finite_rewrites_to j.rule j.form).preimage hf_inj.injOn).subset ?_
  intro i hi
  rw [Set.mem_ofPred_eq] at hi
  by_contra hnot
  exact hi (G.leftmostEvolutionMatrix_of_not_rewrites a i j (fun h ↦ hnot h.toRewrites))

/-! ### Finite-Matrix Unitarity Bridge and Row/Column Cardinality Identity -/

/-- Any finite unitary evolution matrix `U_a` has equal numbers of rows and columns (valid for all
amplitude dimensions `n : ℕ`). -/
theorem card_rowIndex_eq_card_colIndex_of_isUnitaryEvolution (G : QuantumCFG T N n) (a : T)
    [Fintype (RowIndex G)] [Fintype (ColIndex G a)] (h : G.IsUnitaryEvolution a) :
    Fintype.card (RowIndex G) = Fintype.card (ColIndex G a) := by
  have hrows :
      ∑ i : RowIndex G, ∑ j : ColIndex G a,
        inner ℂ (G.evolutionMatrix a i j) (G.evolutionMatrix a i j) =
      (Fintype.card (RowIndex G) : ℂ) := by
    have hi : ∀ i : RowIndex G,
        ∑ j : ColIndex G a, inner ℂ (G.evolutionMatrix a i j) (G.evolutionMatrix a i j) = 1 := by
      intro i
      simpa only [tsum_fintype] using h.row_norm i
    simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcols :
      ∑ j : ColIndex G a, ∑ i : RowIndex G,
        inner ℂ (G.evolutionMatrix a i j) (G.evolutionMatrix a i j) =
      (Fintype.card (ColIndex G a) : ℂ) := by
    have hj : ∀ j : ColIndex G a,
        ∑ i : RowIndex G, inner ℂ (G.evolutionMatrix a i j) (G.evolutionMatrix a i j) = 1 := by
      intro j
      simpa only [tsum_fintype] using h.col_norm j
    simp only [hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have heq : (Fintype.card (RowIndex G) : ℂ) = (Fintype.card (ColIndex G a) : ℂ) := by
    rw [← hrows, Finset.sum_comm, hcols]
  exact Nat.cast_injective heq

/-- Leftmost-derivation counterpart of `card_rowIndex_eq_card_colIndex_of_isUnitaryEvolution`. -/
theorem card_rowIndex_eq_card_leftmostColIndex_of_isUnitaryLeftmostEvolution
    (G : QuantumCFG T N n) (a : T)
    [Fintype (RowIndex G)] [Fintype (LeftmostColIndex G a)]
    (h : G.IsUnitaryLeftmostEvolution a) :
    Fintype.card (RowIndex G) = Fintype.card (LeftmostColIndex G a) := by
  have hrows :
      ∑ i : RowIndex G, ∑ j : LeftmostColIndex G a,
        inner ℂ (G.leftmostEvolutionMatrix a i j) (G.leftmostEvolutionMatrix a i j) =
      (Fintype.card (RowIndex G) : ℂ) := by
    have hi : ∀ i : RowIndex G,
        ∑ j : LeftmostColIndex G a,
          inner ℂ (G.leftmostEvolutionMatrix a i j) (G.leftmostEvolutionMatrix a i j) = 1 := by
      intro i
      simpa only [tsum_fintype] using h.row_norm i
    simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcols :
      ∑ j : LeftmostColIndex G a, ∑ i : RowIndex G,
        inner ℂ (G.leftmostEvolutionMatrix a i j) (G.leftmostEvolutionMatrix a i j) =
      (Fintype.card (LeftmostColIndex G a) : ℂ) := by
    have hj : ∀ j : LeftmostColIndex G a,
        ∑ i : RowIndex G,
          inner ℂ (G.leftmostEvolutionMatrix a i j) (G.leftmostEvolutionMatrix a i j) = 1 := by
      intro j
      simpa only [tsum_fintype] using h.col_norm j
    simp only [hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have heq : (Fintype.card (RowIndex G) : ℂ) = (Fintype.card (LeftmostColIndex G a) : ℂ) := by
    rw [← hrows, Finset.sum_comm, hcols]
  exact Nat.cast_injective heq

/-- Exact equivalence between `QuantumCFG.IsUnitaryEvolution` and `Matrix.unitaryGroup` when
`n = 1` and the row and column index sets are finite and identified via `e`. -/
theorem isUnitaryEvolution_iff_mem_unitaryGroup (G : QuantumCFG T N 1) (a : T)
    [Fintype (RowIndex G)] [DecidableEq (RowIndex G)]
    (e : RowIndex G ≃ ColIndex G a) :
    G.IsUnitaryEvolution a ↔
      (G.scalarEvolutionMatrix a).submatrix id e ∈ Matrix.unitaryGroup (RowIndex G) ℂ := by
  have hcol_fin : Fintype (ColIndex G a) := Fintype.ofEquiv (RowIndex G) e
  let U : Matrix (RowIndex G) (RowIndex G) ℂ := (G.scalarEvolutionMatrix a).submatrix id e
  have hinner : ∀ (u v : EuclideanSpace ℂ (Fin 1)),
      inner ℂ u v = starRingEnd ℂ (u.ofLp 0) * v.ofLp 0 := by
    intro u v
    rw [inner_eq_sum_conj_mul, Fin.sum_univ_one]
  have hrow_eq : ∀ i₁ i₂ : RowIndex G,
      (U * Uᴴ) i₁ i₂ =
        ∑' j : ColIndex G a, inner ℂ (G.evolutionMatrix a i₂ j) (G.evolutionMatrix a i₁ j) := by
    intro i₁ i₂
    rw [tsum_fintype, Matrix.mul_apply]
    rw [← e.sum_comp (fun j ↦ inner ℂ (G.evolutionMatrix a i₂ j) (G.evolutionMatrix a i₁ j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [U, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      scalarEvolutionMatrix_apply, hinner, mul_comm]
    rfl
  have hcol_eq : ∀ k₁ k₂ : RowIndex G,
      (Uᴴ * U) k₁ k₂ =
        ∑' i : RowIndex G,
          inner ℂ (G.evolutionMatrix a i (e k₁)) (G.evolutionMatrix a i (e k₂)) := by
    intro k₁ k₂
    rw [tsum_fintype, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [U, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      scalarEvolutionMatrix_apply, hinner]
    rfl
  rw [mem_unitaryGroup_iff_mul_conjTranspose_and_conjTranspose_mul]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i₁ i₂
      rw [hrow_eq i₁ i₂, Matrix.one_apply]
      by_cases hij : i₁ = i₂
      · subst hij; simp only [ite_true]; exact h.row_norm i₁
      · simp only [hij, ite_false]; exact h.row_orth i₁ i₂ hij
    · ext k₁ k₂
      rw [hcol_eq k₁ k₂, Matrix.one_apply]
      by_cases hkk : k₁ = k₂
      · subst hkk; simp only [ite_true]; exact h.col_norm (e k₁)
      · simp only [hkk, ite_false]; exact h.col_orth (e k₁) (e k₂) (fun heq ↦ hkk (e.injective heq))
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have h' := congrFun (congrFun h1 i) i
      rw [hrow_eq i i, Matrix.one_apply] at h'
      simpa only [↓reduceIte] using h'
    · intro i₁ i₂ hij
      have h' := congrFun (congrFun h1 i₁) i₂
      rw [hrow_eq i₁ i₂, Matrix.one_apply] at h'
      simp only [hij, ↓reduceIte] at h'
      exact h'
    · intro j
      have h' := congrFun (congrFun h2 (e.symm j)) (e.symm j)
      rw [hcol_eq (e.symm j) (e.symm j), Matrix.one_apply, Equiv.apply_symm_apply] at h'
      simpa only [↓reduceIte] using h'
    · intro j₁ j₂ hj
      have hne : e.symm j₁ ≠ e.symm j₂ := fun heq ↦ hj (e.symm.injective heq)
      have h' := congrFun (congrFun h2 (e.symm j₁)) (e.symm j₂)
      rw [hcol_eq (e.symm j₁) (e.symm j₂), Matrix.one_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply] at h'
      simp only [hne, ↓reduceIte] at h'
      exact h'

end QuantumCFG

/-! ### Auxiliary Rewrite and Finite-Matrix Orthonormality Lemmas -/

/-- A context-free rule `r` rewrites a singleton nonterminal `[A]` to `v` iff `r.input = A` and
`v = r.output`. -/
theorem rewrites_singleton_iff {T N : Type*} {r : ContextFreeRule T N} {A : N}
    {v : List (Symbol T N)} :
    r.Rewrites [Symbol.nonterminal A] v ↔ r.input = A ∧ v = r.output := by
  rw [ContextFreeRule.rewrites_iff]
  constructor
  · rintro ⟨p, q, hu, rfl⟩
    cases p with
    | nil =>
      simp only [List.nil_append, List.singleton_append, List.cons.injEq,
        Symbol.nonterminal.injEq] at hu
      rcases hu with ⟨hA, hq⟩
      subst hq
      exact ⟨hA.symm, by simp only [List.nil_append, List.append_nil]⟩
    | cons x p' =>
      simp only [List.cons_append, List.cons.injEq] at hu
      have hlen := congrArg List.length hu.2
      simp only [List.length_nil, List.length_append, List.length_singleton] at hlen
      omega
  · rintro ⟨hA, rfl⟩
    exact ⟨[], [], by simp only [hA, List.nil_append, List.append_nil],
      by simp only [List.nil_append, List.append_nil]⟩

/-- A context-free rule `r` rewrites `[terminal a, nonterminal B]` to `v` iff `r.input = B` and
`v = terminal a :: r.output`. -/
theorem rewrites_term_nt_iff {T N : Type*} {r : ContextFreeRule T N} {a : T} {B : N}
    {v : List (Symbol T N)} :
    r.Rewrites [Symbol.terminal a, Symbol.nonterminal B] v ↔
      r.input = B ∧ v = Symbol.terminal a :: r.output := by
  rw [ContextFreeRule.rewrites_iff]
  constructor
  · rintro ⟨p, q, hu, rfl⟩
    cases p with
    | nil =>
      simp only [List.nil_append, List.singleton_append, List.cons.injEq, reduceCtorEq,
        false_and] at hu
    | cons x p' =>
      cases p' with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at hu
        rcases hu with ⟨rfl, hB, hq⟩
        subst hq
        exact ⟨hB.symm, by simp only [List.cons_append, List.nil_append, List.append_nil]⟩
      | cons y p'' =>
        simp only [List.cons_append, List.cons.injEq] at hu
        have hlen := congrArg List.length hu.2.2
        simp only [List.length_nil, List.length_append, List.length_singleton] at hlen
        omega
  · rintro ⟨hB, rfl⟩
    exact ⟨[Symbol.terminal a], [],
      by simp only [hB, List.cons_append, List.nil_append, List.append_nil],
      by simp only [List.cons_append, List.nil_append, List.append_nil]⟩

/-- No context-free rule rewrites a purely terminal string. -/
theorem not_rewrites_map_terminal {T N : Type*} {r : ContextFreeRule T N}
    {w : List T} {v : List (Symbol T N)} :
    ¬ r.Rewrites (w.map Symbol.terminal) v := by
  intro h
  have hmem := h.nonterminal_input_mem
  simp only [List.mem_map, reduceCtorEq, and_false, exists_false] at hmem

/-- Any set of sentential forms containing `[G.initial]` and closed under `G.Produces` contains
all sentential forms generated by `G`. -/
theorem generates_mem_of_closed {T : Type*} {N : Type} {n : ℕ} {G : QuantumCFG T N n}
    {S : Set (List (Symbol T N))}
    (hinit : [Symbol.nonterminal G.initial] ∈ S)
    (hclosed : ∀ s ∈ S, ∀ t, G.Produces s t → t ∈ S)
    {u : List (Symbol T N)} (hu : G.Generates u) : u ∈ S := by
  induction hu with
  | refl => exact hinit
  | tail _ hprod ih => exact hclosed _ ih _ hprod

/-- Orthonormality of rows and columns for a `2 × 2` block-diagonal vector-valued matrix. -/
theorem isUnitary_two_diag {ι κ : Type*} {n : ℕ}
    (M : ι → κ → EuclideanSpace ℂ (Fin n))
    (r₀ r₁ : ι) (hrne : r₀ ≠ r₁) (hr : ∀ i : ι, i = r₀ ∨ i = r₁)
    (c₀ c₁ : κ) (hcne : c₀ ≠ c₁) (hc : ∀ j : κ, j = c₀ ∨ j = c₁)
    (h00 : inner ℂ (M r₀ c₀) (M r₀ c₀) = 1)
    (h01 : M r₀ c₁ = 0) (h10 : M r₁ c₀ = 0)
    (h11 : inner ℂ (M r₁ c₁) (M r₁ c₁) = 1) :
    (∀ i : ι, ∑' j : κ, inner ℂ (M i j) (M i j) = (1 : ℂ)) ∧
    (∀ i₁ i₂ : ι, i₁ ≠ i₂ → ∑' j : κ, inner ℂ (M i₂ j) (M i₁ j) = (0 : ℂ)) ∧
    (∀ j : κ, ∑' i : ι, inner ℂ (M i j) (M i j) = (1 : ℂ)) ∧
    (∀ j₁ j₂ : κ, j₁ ≠ j₂ → ∑' i : ι, inner ℂ (M i j₁) (M i j₂) = (0 : ℂ)) := by
  classical
  have hrf : Fintype ι := Fintype.ofList [r₀, r₁] fun i ↦ by
    rcases hr i with rfl | rfl <;> simp
  have hcf : Fintype κ := Fintype.ofList [c₀, c₁] fun j ↦ by
    rcases hc j with rfl | rfl <;> simp
  have huniv_r : (Finset.univ : Finset ι) = {r₀, r₁} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hr i
  have huniv_c : (Finset.univ : Finset κ) = {c₀, c₁} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hc j
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [tsum_fintype, huniv_c, Finset.sum_pair hcne]
    rcases hr i with rfl | rfl
    · simp only [h00, h01, inner_zero_left, add_zero]
    · simp only [h10, h11, inner_zero_left, zero_add]
  · intro i₁ i₂ hne
    rw [tsum_fintype, huniv_c, Finset.sum_pair hcne]
    rcases hr i₁ with rfl | rfl <;> rcases hr i₂ with rfl | rfl
    · exact (hne rfl).elim
    · simp only [h01, h10, inner_zero_left, inner_zero_right, add_zero]
    · simp only [h01, h10, inner_zero_left, inner_zero_right, add_zero]
    · exact (hne rfl).elim
  · intro j
    rw [tsum_fintype, huniv_r, Finset.sum_pair hrne]
    rcases hc j with rfl | rfl
    · simp only [h00, h10, inner_zero_left, add_zero]
    · simp only [h01, h11, inner_zero_left, zero_add]
  · intro j₁ j₂ hne
    rw [tsum_fintype, huniv_r, Finset.sum_pair hrne]
    rcases hc j₁ with rfl | rfl <;> rcases hc j₂ with rfl | rfl
    · exact (hne rfl).elim
    · simp only [h01, h10, inner_zero_left, inner_zero_right, add_zero]
    · simp only [h01, h10, inner_zero_left, inner_zero_right, add_zero]
    · exact (hne rfl).elim

end Papers.arxiv_2505_13937
