module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Siyue Liu, Roshan Raj,
   László A. Végh, "Matroids are Equitable", arXiv:2507.12100, https://arxiv.org/abs/2507.12100.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.ExchangeDigraph

import PaperLib.Combinatorics.Matroid.Rank

/-!
# Errata Counterexamples for *Matroids are Equitable* (`arXiv:2507.12100`)

This module formalizes, under standard Lean axioms, a concrete counterexample and repaired
characterization for the fundamental-circuit basis-exchange formula in
`prelim-journal.tex`.

In `prelim-journal.tex` (footnote 2 on `X - x + y`), the notation `X - x + y` is explicitly
defined left-associatively as `(X \ {x}) ∪ {y}`. In the fundamental circuit lemma of
`prelim-journal.tex`, the set `{f ∈ B + e | B - f + e ∈ B}` is equated with `C(B, e)`. When
`f = e ∉ B`, strict left-associative expansion gives `(B \ {e}) ∪ {e} = B ∪ {e}`, which is
dependent and not a basis of the matroid, so `e` is omitted from the literal left-associative
filter even though `e ∈ C(B, e)`.

## Main declarations

- `Papers.arxiv_2507_12100.fundCircuit_leftAssoc_fails`: general failure of the literal
  left-associative expansion `(B \ {f}) ∪ {e}` at `f = e ∈ M.E \ B` for any matroid `M`.
- `Papers.arxiv_2507_12100.fundCircuit_leftAssoc_counterexample`: concrete counterexample on the
  uniform matroid `U_{1,2}` (`unif 1 2` on `Fin 2`) with `B = {0}` and `e = 1`.
- `Papers.arxiv_2507_12100.fundCircuit_repaired_characterization`: both valid characterizations
  `{f ∈ insert e B | M.IsBase (insert e B \ {f})}` and
  `insert e {f ∈ B | M.IsBase (insert e (B \ {f}))}`.
-/

public section

namespace Papers.arxiv_2507_12100

open Set Matroid

/-- For any matroid `M`, base `B`, and element `e ∈ M.E \ B`, the literal left-associative
expansion `insert e (B \ {e})` is not a base of `M` and differs from `insert e B \ {e}`, so the
filter `{f ∈ insert e B | M.IsBase (insert e (B \ {f}))}` does not equal `M.fundCircuit e B`. -/
theorem fundCircuit_leftAssoc_fails {α : Type*} {M : Matroid α} {B : Set α} {e : α}
    (hB : M.IsBase B) (he : e ∈ M.E \ B) :
    ¬ M.IsBase (insert e (B \ {e})) ∧
      insert e (B \ {e}) ≠ insert e B \ {e} ∧
      {f ∈ insert e B | M.IsBase (insert e (B \ {f}))} ≠ M.fundCircuit e B := by
  have hnotBase : ¬ M.IsBase (insert e (B \ {e})) := by
    rw [sdiff_singleton_eq_self he.2]
    intro hBase
    have hecl : e ∈ M.closure B := hB.closure_eq ▸ he.1
    exact (hB.indep.insert_dep_iff.mpr ⟨hecl, he.2⟩).not_indep hBase.indep
  have hneSet : insert e (B \ {e}) ≠ insert e B \ {e} := by
    intro hEq
    have heL : e ∈ insert e (B \ {e}) := mem_insert e _
    rw [hEq] at heL
    exact heL.2 rfl
  have hneCircuit : {f ∈ insert e B | M.IsBase (insert e (B \ {f}))} ≠ M.fundCircuit e B := by
    intro hEq
    have heFC : e ∈ M.fundCircuit e B := by
      rw [hB.mem_fundCircuit_iff_isBase he]
      refine ⟨mem_insert e B, ?_⟩
      simpa [sdiff_singleton_eq_self he.2] using hB
    rw [← hEq, mem_sep_iff] at heFC
    exact hnotBase heFC.2
  exact ⟨hnotBase, hneSet, hneCircuit⟩

/-- Concrete counterexample on `U_{1,2}` (`unif 1 2` on `Fin 2`) with `B = {0}` and `e = 1`:
`B` is a base, `e ∈ (unif 1 2).E \ B`, `e ∈ (unif 1 2).fundCircuit e B`, yet `insert e (B \ {e})`
is not a base, differs from `insert e B \ {e}`, and the literal left-associative filter differs
from `(unif 1 2).fundCircuit e B`. -/
theorem fundCircuit_leftAssoc_counterexample :
    (unif 1 2).IsBase ({0} : Set (Fin 2)) ∧
      (1 : Fin 2) ∈ (unif 1 2).E \ ({0} : Set (Fin 2)) ∧
      (1 : Fin 2) ∈ (unif 1 2).fundCircuit 1 ({0} : Set (Fin 2)) ∧
      ¬ (unif 1 2).IsBase (insert (1 : Fin 2) (({0} : Set (Fin 2)) \ {1})) ∧
      insert (1 : Fin 2) (({0} : Set (Fin 2)) \ {1}) ≠
        insert (1 : Fin 2) ({0} : Set (Fin 2)) \ {1} ∧
      {f ∈ insert (1 : Fin 2) ({0} : Set (Fin 2)) |
        (unif 1 2).IsBase (insert (1 : Fin 2) (({0} : Set (Fin 2)) \ {f}))} ≠
        (unif 1 2).fundCircuit 1 ({0} : Set (Fin 2)) := by
  have hB : (unif 1 2).IsBase ({0} : Set (Fin 2)) := by
    rw [unif_isBase_iff (by decide), encard_singleton]
    rfl
  have he : (1 : Fin 2) ∈ (unif 1 2).E \ ({0} : Set (Fin 2)) := by
    refine ⟨?_, by decide⟩
    rw [unif_ground]
    exact mem_univ 1
  have heFC : (1 : Fin 2) ∈ (unif 1 2).fundCircuit 1 ({0} : Set (Fin 2)) := by
    rw [hB.mem_fundCircuit_iff_isBase he]
    refine ⟨mem_insert 1 _, ?_⟩
    simpa [sdiff_singleton_eq_self he.2] using hB
  obtain ⟨hnotBase, hneSet, hneCircuit⟩ := fundCircuit_leftAssoc_fails hB he
  exact ⟨hB, he, heFC, hnotBase, hneSet, hneCircuit⟩

/-- **Fact (`fact:closure`)**: elementary closure properties for subsets of the ground set of a
matroid `M` (`S ⊆ M.closure S`, monotonicity `M.closure S ⊆ M.closure T`, and idempotence
`M.closure (M.closure S) = M.closure S`). -/
theorem fact_closure {α : Type*} (M : Matroid α) :
    (∀ ⦃S : Set α⦄, S ⊆ M.E → S ⊆ M.closure S) ∧
      (∀ ⦃S T : Set α⦄, S ⊆ T → T ⊆ M.E → M.closure S ⊆ M.closure T) ∧
      (∀ ⦃S : Set α⦄, S ⊆ M.E → M.closure (M.closure S) = M.closure S) :=
  ⟨fun _ hS ↦ M.subset_closure _ hS, fun _ _ hST _ ↦ M.closure_subset_closure hST,
    fun _ _ ↦ M.closure_closure _⟩

/-- **Unique fundamental circuit + repaired characterization** (`prelim-journal.tex:253-258`):
for any base `B` of `M` and `e ∈ M.E \ B`, `M.fundCircuit e B` is the unique circuit of `M`
contained in `insert e B`, and equals both `{f ∈ insert e B | M.IsBase (insert e B \ {f})}` and
`insert e {f ∈ B | M.IsBase (insert e (B \ {f}))}`. -/
theorem fundCircuit_repaired_characterization {α : Type*} {M : Matroid α} {B : Set α} {e : α}
    (hB : M.IsBase B) (he : e ∈ M.E \ B) :
    (∃! C, C ⊆ insert e B ∧ M.IsCircuit C) ∧
      M.IsCircuit (M.fundCircuit e B) ∧
      M.fundCircuit e B ⊆ insert e B ∧
      M.fundCircuit e B = {f ∈ insert e B | M.IsBase (insert e B \ {f})} ∧
      M.fundCircuit e B = insert e {f ∈ B | M.IsBase (insert e (B \ {f}))} := by
  have hecl : e ∈ M.closure B := hB.closure_eq ▸ he.1
  have hC : M.IsCircuit (M.fundCircuit e B) := hB.indep.fundCircuit_isCircuit hecl he.2
  have hsub : M.fundCircuit e B ⊆ insert e B := M.fundCircuit_subset_insert e B
  have huniq : ∀ C, C ⊆ insert e B → M.IsCircuit C → C = M.fundCircuit e B :=
    fun C hCB hCcir ↦ hCcir.eq_fundCircuit_of_subset hB.indep hCB
  refine ⟨⟨M.fundCircuit e B, ⟨hsub, hC⟩, fun C ⟨hCB, hCcir⟩ ↦ huniq C hCB hCcir⟩,
    hC, hsub, ?_, hB.fundCircuit_eq_insert_filter he⟩
  ext f
  rw [mem_sep_iff]
  exact hB.mem_fundCircuit_iff_isBase he

/-- **Observation (`obs:span`)**: for a base `B` of `M` and `e ∈ M.E \ B`, `e` belongs to the
closure of its in-neighbors `{x | (M.exchangeDigraph B).Adj x e}` in `D(B)`. -/
theorem mem_closure_inNeighbors {α : Type*} {M : Matroid α} {B : Set α} {e : α}
    (hB : M.IsBase B) (he : e ∈ M.E \ B) :
    e ∈ M.closure {x : α | (M.exchangeDigraph B).Adj x e} :=
  hB.mem_closure_inNeighbors_exchangeDigraph he

end Papers.arxiv_2507_12100
