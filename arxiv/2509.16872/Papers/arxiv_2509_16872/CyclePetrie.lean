module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16872.PetrieGraph

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases

/-!
# Cycle Petrie Matrices and Column Endpoint Recurrence

Develops cycle Petrie matrices (`IsRawCyclePetrieMatrix`, `IsCyclePetrieMatrix`), the genuine
`4 × 3` counterexample showing why `IsTotallyPetrie` is required
(`exists_rawCyclePetrie_counterexample`),
the alternating row-sum identity (`sum_neg_one_pow_smul_row_eq_zero`), the column-endpoint
recurrence (`colStart_add_colEnd_succ`, `colStart_add_colEnd`), and linear independence of columns
over `ℚ` (`linearIndependent_cols_of_isCyclePetrieMatrix`).

## Main declarations

* `appendZeroCol`, `IsRawCyclePetrieMatrix`, `IsCyclePetrieMatrix`, `colStart`, `colEnd`,
  `exists_rawCyclePetrie_counterexample`.
* `sum_neg_one_pow_smul_row_eq_zero`, `col_eq_intervalVec`, `colStart_lt_colEnd`,
  `even_colEnd_sub_colStart`, `colStart_add_colEnd_succ`, `colStart_add_colEnd`,
  `linearIndependent_cols_of_isCyclePetrieMatrix`.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
* `\label{lemma:cycleCaseLemma}` (§6.1): `sum_neg_one_pow_smul_row_eq_zero`,
  `colStart_add_colEnd_succ`, `col_eq_intervalVec`, `colStart_lt_colEnd`,
  `even_colEnd_sub_colStart`.

## Formalization notes

* `sec:proofMotzkin` (§6.1, `L1837` vs `\label{lemma:cycleCase}` and
  `\label{lemma:cycleCaseLemma}`): defining `\mathcal{CP}(n)` without the totally Petrie
  condition admits the `4 × 3` matrix `[[1, 1, 0], [0, 1, 0], [1, 1, 1], [0, 1, 1]]`
  (`exists_rawCyclePetrie_counterexample`), whose Petrie graph is the `4`-cycle `0-2-1-3-0`, yet
  `∑ i, (-1)^i • A i ≠ 0` and column `0` is `[1, 0, 1, 0]`. `IsCyclePetrieMatrix` incorporates
  `IsTotallyPetrie A`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset
open scoped Graph

section CyclePetrieMatrices
/-! ### Cycle Petrie Matrices and Column Recurrence -/

/-- Append a final column of zeros to an `m × n` integer matrix. -/
def appendZeroCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin (n + 1)) ℤ :=
  Matrix.of fun i ↦ Fin.snoc (A i) 0

/-- Definitional expansion of `appendZeroCol`. -/
theorem appendZeroCol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    appendZeroCol A = Matrix.of fun i ↦ Fin.snoc (A i) 0 := (rfl)

/-- Evaluating `appendZeroCol A` on embedded columns `j.castSucc`. -/
@[simp, grind =] theorem appendZeroCol_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) : appendZeroCol A i j.castSucc = A i j := by
  simp [appendZeroCol_def]

/-- Evaluating `appendZeroCol A` on the appended zero column `Fin.last n`. -/
@[simp, grind =] theorem appendZeroCol_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) : appendZeroCol A i (Fin.last n) = 0 := by
  simp [appendZeroCol_def]

/-- Appending a zero column lifts `petrieMatrixEndpoints` via `Fin.castSucc`. -/
theorem petrieMatrixEndpoints_appendZeroCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) :
    petrieMatrixEndpoints (appendZeroCol A) i =
      ((petrieMatrixEndpoints A i).1.castSucc, (petrieMatrixEndpoints A i).2.castSucc) := by
  rw [petrieMatrixEndpoints_def, petrieMatrixEndpoints_def]
  let S : Finset (Fin n) := univ.filter fun j ↦ A i j ≠ 0
  let S' : Finset (Fin (n + 1)) := univ.filter fun j ↦ appendZeroCol A i j ≠ 0
  have hS' : S' = S.map Fin.castSuccEmb := by
    ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [S, S']
  by_cases hS : S.Nonempty
  · have hS'ne : S'.Nonempty := hS'.symm ▸ hS.map (f := Fin.castSuccEmb)
    change (if h : S'.Nonempty then ((S'.min' h).castSucc, (S'.max' h).succ) else (0, 0)) =
      ((if h : S.Nonempty then ((S.min' h).castSucc, (S.max' h).succ) else (0, 0)).1.castSucc,
       (if h : S.Nonempty then ((S.min' h).castSucc, (S.max' h).succ) else (0, 0)).2.castSucc)
    rw [dite_eq_left hS'ne, dite_eq_left hS]
    have hmin : S'.min' hS'ne = (S.min' hS).castSucc := by
      refine le_antisymm (min'_le _ _ (hS' ▸ mem_map.mpr ⟨_, S.min'_mem hS, rfl⟩)) ?_
      exact le_min' _ _ _ fun j hj ↦ by
        obtain ⟨k, hk, rfl⟩ := mem_map.mp (hS' ▸ hj)
        exact Fin.castSucc_le_castSucc_iff.mpr (S.min'_le _ hk)
    have hmax : S'.max' hS'ne = (S.max' hS).castSucc := by
      refine le_antisymm ?_ (le_max' _ _ (hS' ▸ mem_map.mpr ⟨_, S.max'_mem hS, rfl⟩))
      exact max'_le _ _ _ fun j hj ↦ by
        obtain ⟨k, hk, rfl⟩ := mem_map.mp (hS' ▸ hj)
        exact Fin.castSucc_le_castSucc_iff.mpr (S.le_max' _ hk)
    rw [hmin, hmax]; ext <;> simp
  · have hS'emp : ¬ S'.Nonempty := by rw [hS']; simpa using hS
    change (if h : S'.Nonempty then ((S'.min' h).castSucc, (S'.max' h).succ) else (0, 0)) =
      ((if h : S.Nonempty then ((S.min' h).castSucc, (S.max' h).succ) else (0, 0)).1.castSucc,
       (if h : S.Nonempty then ((S.min' h).castSucc, (S.max' h).succ) else (0, 0)).2.castSucc)
    rw [dite_eq_right hS'emp, dite_eq_right hS]; rfl

/-- Raw cycle Petrie matrix predicate: `A` has Petrie rows and appending a zero column gives an
avoid-last cycle covering all `n + 1` rows. -/
def IsRawCyclePetrieMatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) ℤ) : Prop :=
  IsPetrieMatrix A ∧ IsCycleEdgeSet (petrieMatrixEndpoints (appendZeroCol A)) Finset.univ

/-- Unfolding characterization of `IsRawCyclePetrieMatrix`. -/
theorem isRawCyclePetrieMatrix_iff {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) ℤ) :
    IsRawCyclePetrieMatrix A ↔
      IsPetrieMatrix A ∧ IsCycleEdgeSet (petrieMatrixEndpoints (appendZeroCol A)) Finset.univ :=
  Iff.rfl

/-- Cycle Petrie matrix predicate (`IsTotallyPetrie A` together with an avoid-last full cycle). -/
def IsCyclePetrieMatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) ℤ) : Prop :=
  IsTotallyPetrie A ∧ IsCycleEdgeSet (petrieMatrixEndpoints (appendZeroCol A)) Finset.univ

/-- Unfolding characterization of `IsCyclePetrieMatrix`. -/
theorem isCyclePetrieMatrix_iff {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) ℤ) :
    IsCyclePetrieMatrix A ↔
      IsTotallyPetrie A ∧ IsCycleEdgeSet (petrieMatrixEndpoints (appendZeroCol A)) Finset.univ :=
  Iff.rfl

/-- Every cycle Petrie matrix is a raw cycle Petrie matrix. -/
theorem IsCyclePetrieMatrix.isRawCyclePetrieMatrix {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) : IsRawCyclePetrieMatrix A :=
  ⟨hA.1.isPetrieMatrix, hA.2⟩

/-- Every cycle Petrie matrix is totally Petrie. -/
theorem IsCyclePetrieMatrix.isTotallyPetrie {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) : IsTotallyPetrie A := hA.1

/-- Every cycle Petrie matrix is a Petrie matrix. -/
theorem IsCyclePetrieMatrix.isPetrieMatrix {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) : IsPetrieMatrix A := hA.1.isPetrieMatrix

private theorem walk_isLink_getElem {α β : Type*} {G : Graph α β} {a b : α}
    (q : G.Walk a b) (i : ℕ) (hi : i < q.length) :
    G.IsLink (q.edges[i]'(by rw [q.length_edges]; exact hi))
      (q.support[i]'(by rw [q.length_support]; omega))
      (q.support[i + 1]'(by rw [q.length_support]; omega)) := by
  induction q generalizing i with
  | nil => simp at hi
  | @cons x y z e h p ih =>
    cases i with
    | zero =>
      have hy : p.support[0]'(by simp) = y := by
        rw [← List.head_eq_getElem (Graph.Walk.support_ne_nil p), Graph.Walk.head_support]
      simpa [Graph.Walk.edges_cons, Graph.Walk.support_cons, hy] using h
    | succ j =>
      rw [Graph.Walk.length_cons] at hi
      simpa [Graph.Walk.edges_cons, Graph.Walk.support_cons] using ih j (by omega)

private theorem isLink_petrieGraph_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (e : Fin m) (x y : Fin (n + 1)) :
    (petrieGraph A).IsLink e x y ↔
      (x = (petrieMatrixEndpoints A e).1 ∧ y = (petrieMatrixEndpoints A e).2) ∨
      (x = (petrieMatrixEndpoints A e).2 ∧ y = (petrieMatrixEndpoints A e).1) := by
  rw [petrieGraph_def, isLink_petrieGraphOfEndpoints_iff]

private def cycleWalkAux {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (es vs' : Fin (n + 1) → Fin (n + 1))
    (hlink' : ∀ r : Fin (n + 1), (petrieGraph A).IsLink (es r) (vs' r)
      (vs' ⟨(r.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)) :
    ∀ d : ℕ, d ≤ n + 1 →
      (petrieGraph A).Walk (vs' ⟨(n + 1 - d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) (vs' 0)
  | 0, _ => (Graph.Walk.nil : (petrieGraph A).Walk (vs' 0) (vs' 0)).copy
      (congrArg vs' (Fin.ext (Nat.mod_self _).symm)) rfl
  | d + 1, hd =>
    let r : Fin (n + 1) := ⟨n - d, by omega⟩
    have hidx_succ : (⟨(n + 1 - (d + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
        r := by
      ext; dsimp [r]; rw [show n + 1 - (d + 1) = n - d by omega, Nat.mod_eq_of_lt (by omega)]
    have hnext : (⟨(r.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
        ⟨(n + 1 - d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
      ext; dsimp [r]; rw [show n - d + 1 = n + 1 - d by omega]
    (Graph.Walk.cons (es r) (hnext ▸ hlink' r) (cycleWalkAux A es vs' hlink' d (by omega))).copy
      (congrArg vs' hidx_succ.symm) rfl

/-- Appending a zero column and having an avoid-last full cycle is equivalent to `petrieGraph A`
having a Hamiltonian cycle covering all `n + 1` rows and all `n + 1` vertices. -/
theorem isCycleEdgeSet_appendZeroCol_iff_walk {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) ℤ) :
    IsCycleEdgeSet (petrieMatrixEndpoints (appendZeroCol A)) Finset.univ ↔
      ∃ (u : Fin (n + 1)) (c : (petrieGraph A).Walk u u),
        c.IsCycle ∧ (∀ i : Fin (n + 1), i ∈ c.edges) ∧ (∀ v : Fin (n + 1), v ∈ c.support) := by
  classical
  rw [isCycleEdgeSet_iff]
  constructor
  · rintro ⟨k, hk, es, vs, hes, hvs, hlast, hcov, hlink⟩
    have hkeq : k = n + 1 := by
      have hsub := Fintype.card_le_of_injective es hes
      have hsup := Fintype.card_le_of_surjective es fun i ↦ (hcov i).mp (mem_univ i)
      simp only [Fintype.card_fin] at hsub hsup; omega
    subst hkeq
    let vs' : Fin (n + 1) → Fin (n + 1) := fun r ↦
      ⟨(vs r).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (vs r).2) fun h ↦ hlast r (Fin.ext h)⟩
    have hvs'_cast : ∀ r, (vs' r).castSucc = vs r := fun r ↦ Fin.ext rfl
    have hvs'_inj : Function.Injective vs' := fun r₁ r₂ h ↦
      hvs (by rw [← hvs'_cast r₁, ← hvs'_cast r₂, h])
    have hvs'_surj : Function.Surjective vs' := (Finite.injective_iff_bijective).mp hvs'_inj |>.2
    have hlink' : ∀ r : Fin (n + 1), (petrieGraph A).IsLink (es r) (vs' r)
        (vs' ⟨(r.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) := fun r ↦ by
      have hl := hlink r
      rw [isLink_petrieGraphOfEndpoints_iff, petrieMatrixEndpoints_appendZeroCol] at hl
      rw [petrieGraph_def, isLink_petrieGraphOfEndpoints_iff]
      simp only [← hvs'_cast, Fin.castSucc_inj] at hl; exact hl
    let idx (d : ℕ) : Fin (n + 1) := ⟨(n + 1 - d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    let walkStep := cycleWalkAux A es vs' hlink'
    have hstep_edges : ∀ (d : ℕ) (hd : d ≤ n + 1),
        (walkStep d hd).edges = List.ofFn fun j : Fin d ↦ es ⟨n + 1 - d + j.1, by omega⟩ := by
      intro d; induction d with
      | zero => intro _; simp [walkStep, cycleWalkAux]
      | succ d ih =>
        intro hd
        dsimp only [walkStep, cycleWalkAux]
        rw [Graph.Walk.edges_copy, Graph.Walk.edges_cons, ih (by omega), List.ofFn_succ]
        congr 1
        · congr 1; ext; dsimp; omega
        · exact congrArg List.ofFn (funext fun j ↦ congrArg es (Fin.ext (by dsimp; omega)))
    have hstep_supp : ∀ (d : ℕ) (hd : d ≤ n + 1),
        (walkStep d hd).support.dropLast =
          List.ofFn fun j : Fin d ↦ vs' ⟨n + 1 - d + j.1, by omega⟩ := by
      intro d; induction d with
      | zero => intro _; simp [walkStep, cycleWalkAux]
      | succ d ih =>
        intro hd
        dsimp only [walkStep, cycleWalkAux]
        rw [Graph.Walk.support_copy, Graph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (Graph.Walk.support_ne_nil _), ih (by omega),
          List.ofFn_succ]
        congr 1
        · congr 1; ext; dsimp; omega
        · exact congrArg List.ofFn (funext fun j ↦ congrArg vs' (Fin.ext (by dsimp; omega)))
    have hidx_full : idx (n + 1) = 0 := by ext; simp [idx]
    let c : (petrieGraph A).Walk (vs' 0) (vs' 0) :=
      (walkStep (n + 1) le_rfl).copy (congrArg vs' hidx_full) rfl
    have hc_edges : c.edges = List.ofFn es := by
      dsimp only [c]; rw [Graph.Walk.edges_copy, hstep_edges (n + 1) le_rfl]
      exact congrArg List.ofFn (funext fun j ↦ congrArg es (Fin.ext (by simp)))
    have hc_drop : c.support.dropLast = List.ofFn vs' := by
      dsimp only [c]; rw [Graph.Walk.support_copy, hstep_supp (n + 1) le_rfl]
      exact congrArg List.ofFn (funext fun j ↦ congrArg vs' (Fin.ext (by simp)))
    have hc_cyc : c.IsCycle := by
      rw [Graph.Walk.isCycle_def]
      refine ⟨fun hnil ↦ ?_, ?_, ?_⟩
      · have hlen := congrArg List.length hc_edges
        rw [hnil, Graph.Walk.edges_nil, List.length_nil, List.length_ofFn] at hlen; omega
      · rw [hc_edges, List.nodup_ofFn]; exact hes
      · rw [c.tail_support_perm_dropLast_support.nodup_iff, hc_drop, List.nodup_ofFn]
        exact hvs'_inj
    refine ⟨vs' 0, c, hc_cyc, fun i ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := (Finite.injective_iff_bijective).mp hes |>.2 i
      rw [hc_edges, List.mem_ofFn]; exact ⟨r, rfl⟩
    · obtain ⟨r, rfl⟩ := hvs'_surj v
      have hmem : vs' r ∈ c.support.dropLast := by rw [hc_drop, List.mem_ofFn]; exact ⟨r, rfl⟩
      exact List.dropLast_subset _ hmem
  · rintro ⟨u, c, hc, hedg, _⟩
    have hk : 0 < c.length :=
      Nat.pos_of_ne_zero fun h ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h)
    let es : Fin c.length → Fin (n + 1) :=
      fun r ↦ c.edges[r.1]'(by rw [c.length_edges]; exact r.2)
    let vs : Fin c.length → Fin (n + 2) :=
      fun r ↦ (c.support[r.1]'(by rw [c.length_support]; omega)).castSucc
    have htr : c.edges.Nodup := (Graph.Walk.isTrail_def c).mp hc.isTrail
    have hes : Function.Injective es := fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff htr).mp h)
    have hdrop : c.support.dropLast.Nodup :=
      (c.tail_support_perm_dropLast_support.nodup_iff).mp hc.support_tail_nodup
    have hvs : Function.Injective vs := fun r₁ r₂ h ↦ by
      have h' := Fin.castSucc_injective _ h
      have h1 : c.support.dropLast[r₁.1]'(by rw [List.length_dropLast, c.length_support]; omega) =
          c.support[r₁.1]'(by rw [c.length_support]; omega) := List.getElem_dropLast _
      have h2 : c.support.dropLast[r₂.1]'(by rw [List.length_dropLast, c.length_support]; omega) =
          c.support[r₂.1]'(by rw [c.length_support]; omega) := List.getElem_dropLast _
      exact Fin.ext ((List.Nodup.getElem_inj_iff hdrop).mp (h1.trans (h'.trans h2.symm)))
    refine ⟨c.length, hk, es, vs, hes, hvs, fun r ↦ Fin.castSucc_ne_last _, fun i ↦ ?_,
      fun r ↦ ?_⟩
    · simp only [mem_univ, true_iff, Set.mem_range]
      obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp (hedg i)
      exact ⟨⟨j, c.length_edges ▸ hj⟩, hji⟩
    · have hstep := walk_isLink_getElem c r.1 r.2
      rw [isLink_petrieGraph_iff] at hstep
      rw [isLink_petrieGraphOfEndpoints_iff, petrieMatrixEndpoints_appendZeroCol]
      by_cases hlt : r.1 + 1 < c.length
      · simpa [es, vs, Nat.mod_eq_of_lt hlt, Fin.castSucc_inj] using hstep
      · have heq : r.1 + 1 = c.length := by omega
        have hlast_eq : c.support[r.1 + 1]'(by rw [c.length_support]; omega) =
            c.support[0]'(by simp) := by
          have hgl := List.getLast_eq_getElem (Graph.Walk.support_ne_nil c)
          have hhd := List.head_eq_getElem (Graph.Walk.support_ne_nil c)
          rw [Graph.Walk.getLast_support] at hgl; rw [Graph.Walk.head_support] at hhd
          simp only [Graph.Walk.length_support, Nat.add_sub_cancel] at hgl
          simpa [heq, hhd] using hgl.symm
        simpa [es, vs, show (r.1 + 1) % c.length = 0 by rw [heq, Nat.mod_self], hlast_eq,
          Fin.castSucc_inj] using hstep

/-- Start (first row index) of column `j` of `A` in `Fin (m + 1)`. -/
def colStart {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) : Fin (m + 1) :=
  (petrieMatrixEndpoints A.transpose j).1

/-- End (one past last row index) of column `j` of `A` in `Fin (m + 1)`. -/
def colEnd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) : Fin (m + 1) :=
  (petrieMatrixEndpoints A.transpose j).2

/-- Definitional expansion of `colStart`. -/
theorem colStart_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    colStart A j = (petrieMatrixEndpoints A.transpose j).1 := (rfl)

/-- Definitional expansion of `colEnd`. -/
theorem colEnd_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    colEnd A j = (petrieMatrixEndpoints A.transpose j).2 := (rfl)

/-- For every column `j`, `colStart A j ≤ colEnd A j`. -/
theorem colStart_le_colEnd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    colStart A j ≤ colEnd A j := petrieMatrixEndpoints_fst_le_snd A.transpose j

/-- Counterexample showing why `IsTotallyPetrie` is essential in `\mathcal{CP}(n)`: the `4 × 3`
matrix `[[1, 1, 0], [0, 1, 0], [1, 1, 1], [0, 1, 1]]` satisfies `IsRawCyclePetrieMatrix`, yet its
alternating row sum is nonzero and its column `0` (`[1, 0, 1, 0]`) is not an interval vector. -/
theorem exists_rawCyclePetrie_counterexample :
    ∃ B : Matrix (Fin 4) (Fin 3) ℤ,
      IsRawCyclePetrieMatrix B ∧
        (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • B i) ≠ 0 ∧
        ¬ IsPetrieRow (fun i : Fin 4 ↦ B i 0) := by
  let a : Fin 4 → Fin 4 := ![0, 1, 0, 1]
  let b : Fin 4 → Fin 4 := ![2, 2, 3, 3]
  let B : Matrix (Fin 4) (Fin 3) ℤ := Matrix.of fun i j ↦ intervalVec (a i) (b i) j
  have hB : IsPetrieMatrix B := by
    rw [isPetrieMatrix_iff]; intro i; rw [isPetrieRow_iff]
    exact ⟨a i, b i, by fin_cases i <;> decide, funext fun j ↦ by simp [B]⟩
  have hep : petrieMatrixEndpoints (appendZeroCol B) =
      fun i ↦ ((a i).castSucc, (b i).castSucc) := by
    funext i; rw [petrieMatrixEndpoints_appendZeroCol]
    have hpi : petrieMatrixEndpoints B i = (a i, b i) :=
      petrieMatrixEndpoints_eq_of_lt B i (by fin_cases i <;> decide)
        (funext fun j ↦ by simp [B])
    rw [hpi]
  have hcyc : IsCycleEdgeSet (petrieMatrixEndpoints (appendZeroCol B)) Finset.univ := by
    rw [isCycleEdgeSet_iff]
    refine ⟨4, by decide, ![0, 1, 3, 2], ![0, 2, 1, 3], by decide, by decide,
      fun r ↦ by fin_cases r <;> decide, fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;> decide
    · rw [isLink_petrieGraphOfEndpoints_iff, hep]
      fin_cases r <;> decide
  refine ⟨B, ⟨hB, hcyc⟩, ?_, ?_⟩
  · intro hsum
    have h0 := congrFun hsum 0
    have hval : (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • B i) 0 = 2 := by
      simp [B, a, b, Fin.sum_univ_four, intervalVec_def]
    rw [hval] at h0; simp at h0
  · rw [isPetrieRow_iff]; rintro ⟨x, y, hxy, hrow⟩
    have h0 : B 0 0 = 1 := by simp [B, a, b, intervalVec_def]
    have h1 : B 1 0 = 0 := by simp [B, a, b, intervalVec_def]
    have h2 : B 2 0 = 1 := by simp [B, a, b, intervalVec_def]
    have h0' := congrFun hrow 0; have h1' := congrFun hrow 1; have h2' := congrFun hrow 2
    rw [h0, intervalVec_of_le hxy] at h0'
    rw [h1, intervalVec_of_le hxy] at h1'
    rw [h2, intervalVec_of_le hxy] at h2'
    split_ifs at h0' h1' h2' <;> omega

/-- Every monotone submatrix of a totally Petrie matrix is totally Petrie. -/
theorem IsTotallyPetrie.submatrix {m n m' n' : ℕ} {P : Matrix (Fin m) (Fin n) ℤ}
    (hP : IsTotallyPetrie P) {f : Fin m' → Fin m} {g : Fin n' → Fin n}
    (hf : Monotone f) (hg : Monotone g) : IsTotallyPetrie (P.submatrix f g) := by
  rw [isTotallyPetrie_iff] at hP ⊢
  refine ⟨fun i j ↦ hP.1 (f i) (g j), fun i j h0 ↦ ?_⟩
  rcases hP.2 (f i) (g j) h0 with hNE | hSW
  · left; intro i' hi' j' hj'; exact hNE (f i') (hf hi') (g j') (hg hj')
  · right; intro i' hi' j' hj'; exact hSW (f i') (hf hi') (g j') (hg hj')

/-- Any matrix whose rows are `intervalVec (a i) (b i)` with `Monotone a`, `Monotone b`, and
`a ≤ b` is totally Petrie. -/
theorem isTotallyPetrie_of_monotone_intervalVec {m n : ℕ} (a b : Fin m → Fin (n + 1))
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, a i ≤ b i) :
    IsTotallyPetrie (Matrix.of fun i j ↦ intervalVec (a i) (b i) j) := by
  rw [isTotallyPetrie_iff]
  refine ⟨fun i j ↦ ?_, fun i j h0 ↦ ?_⟩
  · simp only [Matrix.of_apply, intervalVec_of_le (hab i)]; split_ifs <;> simp
  · simp only [Matrix.of_apply, intervalVec_of_le (hab i), ite_eq_right_iff,
      one_ne_zero, imp_false, not_and, not_lt] at h0
    by_cases hja : (j : ℕ) < (a i : ℕ)
    · right; intro i' hi' j' hj'
      simp only [Matrix.of_apply, intervalVec_of_le (hab i'), ite_eq_right_iff]
      intro hmem; exfalso
      have hai : (a i : ℕ) ≤ (a i' : ℕ) := ha hi'
      omega
    · left; intro i' hi' j' hj'
      have hbi : (b i : ℕ) ≤ (j : ℕ) := h0 (not_lt.mp hja)
      simp only [Matrix.of_apply, intervalVec_of_le (hab i'), ite_eq_right_iff]
      intro hmem; exfalso
      have hbi' : (b i' : ℕ) ≤ (b i : ℕ) := hb hi'
      omega

/-- In a totally Petrie matrix, canonical row endpoints are monotone across nonzero rows. -/
theorem monotone_petrieMatrixEndpoints_of_isTotallyPetrie {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℤ} (hP : IsTotallyPetrie P) {i₁ i₂ : Fin m} (hi : i₁ ≤ i₂)
    (h₁ : (petrieMatrixEndpoints P i₁).1 < (petrieMatrixEndpoints P i₁).2)
    (h₂ : (petrieMatrixEndpoints P i₂).1 < (petrieMatrixEndpoints P i₂).2) :
    (petrieMatrixEndpoints P i₁).1 ≤ (petrieMatrixEndpoints P i₂).1 ∧
      (petrieMatrixEndpoints P i₁).2 ≤ (petrieMatrixEndpoints P i₂).2 := by
  have hP' := (isTotallyPetrie_iff P).mp hP
  have hrow₁ := hP.isPetrieMatrix.intervalVec_petrieMatrixEndpoints i₁
  have hrow₂ := hP.isPetrieMatrix.intervalVec_petrieMatrixEndpoints i₂
  let a₁ := (petrieMatrixEndpoints P i₁).1
  let b₁ := (petrieMatrixEndpoints P i₁).2
  let a₂ := (petrieMatrixEndpoints P i₂).1
  let b₂ := (petrieMatrixEndpoints P i₂).2
  change a₁ ≤ a₂ ∧ b₁ ≤ b₂
  have ha : a₁ ≤ a₂ := by
    by_contra hlt; rw [not_le] at hlt
    let j : Fin n := ⟨a₂.1, lt_of_lt_of_le h₂ (Nat.lt_succ_iff.mp b₂.isLt)⟩
    have hj0 : P i₁ j = 0 := by
      rw [← hrow₁, intervalVec_of_le h₁.le]; split_ifs with hm
      · exfalso; have : (a₁ : ℕ) ≤ (a₂ : ℕ) := hm.1; have : (a₂ : ℕ) < (a₁ : ℕ) := hlt; omega
      · rfl
    rcases hP'.2 i₁ j hj0 with hNE | hSW
    · let j₁ : Fin n := ⟨a₁.1, lt_of_lt_of_le h₁ (Nat.lt_succ_iff.mp b₁.isLt)⟩
      have h0 : P i₁ j₁ = 0 := hNE i₁ le_rfl j₁ (show (j : ℕ) ≤ (j₁ : ℕ) from hlt.le)
      have h1 : P i₁ j₁ = 1 := by
        rw [← hrow₁, intervalVec_of_le h₁.le]; exact ite_eq_left ⟨le_rfl, h₁⟩
      omega
    · have h0 : P i₂ j = 0 := hSW i₂ hi j le_rfl
      have h1 : P i₂ j = 1 := by
        rw [← hrow₂, intervalVec_of_le h₂.le]; exact ite_eq_left ⟨le_rfl, h₂⟩
      omega
  have hb : b₁ ≤ b₂ := by
    by_contra hlt; rw [not_le] at hlt
    let j : Fin n := ⟨b₂.1, lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp b₁.isLt)⟩
    have hj0 : P i₂ j = 0 := by
      rw [← hrow₂, intervalVec_of_le h₂.le]; split_ifs with hm
      · exfalso; have : (j : ℕ) < (b₂ : ℕ) := hm.2; dsimp [j] at this; omega
      · rfl
    rcases hP'.2 i₂ j hj0 with hNE | hSW
    · have h0 : P i₁ j = 0 := hNE i₁ hi j le_rfl
      have h1 : P i₁ j = 1 := by
        rw [← hrow₁, intervalVec_of_le h₁.le]
        exact ite_eq_left ⟨by dsimp [j]; omega, hlt⟩
      omega
    · have hb₂_pos : 0 < (b₂ : ℕ) := lt_of_le_of_lt (Nat.zero_le _) h₂
      let j₂ : Fin n := ⟨b₂.1 - 1, lt_of_lt_of_le (by omega) (Nat.lt_succ_iff.mp b₂.isLt)⟩
      have h0 : P i₂ j₂ = 0 := hSW i₂ le_rfl j₂ (show (j₂ : ℕ) ≤ (j : ℕ) by dsimp [j, j₂]; omega)
      have h1 : P i₂ j₂ = 1 := by
        rw [← hrow₂, intervalVec_of_le h₂.le]
        exact ite_eq_left ⟨by dsimp [j₂]; omega, by dsimp [j₂]; omega⟩
      omega
  exact ⟨ha, hb⟩

/-- In a cycle Petrie matrix with `1 ≤ n` columns, every row is nonzero. -/
theorem IsCyclePetrieMatrix.row_lt {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (petrieMatrixEndpoints A i).1 < (petrieMatrixEndpoints A i).2 := by
  rcases (petrieMatrixEndpoints_fst_le_snd A i).eq_or_lt with heq | hlt
  · exfalso
    obtain ⟨k, hk, es, vs, hes, hvs, _, hcov, hlink⟩ := (isCycleEdgeSet_iff _ _).mp hA.2
    have hkeq : k = n + 1 := by
      have hsub := Fintype.card_le_of_injective es hes
      have hsup := Fintype.card_le_of_surjective es fun x ↦ (hcov x).mp (mem_univ x)
      simp only [Fintype.card_fin] at hsub hsup; omega
    subst hkeq
    obtain ⟨r, hr⟩ := (hcov i).mp (mem_univ i)
    have hl := hlink r
    rw [hr, isLink_petrieGraphOfEndpoints_iff, petrieMatrixEndpoints_appendZeroCol, heq] at hl
    have hneq : r ≠ ⟨(r.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv
      rcases Nat.lt_or_eq_of_le (show r.1 + 1 ≤ n + 1 from r.2) with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [h1, Nat.mod_self] at hv; omega
    have hvs_eq : vs r = vs ⟨(r.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
    exact hneq (hvs hvs_eq)
  · exact hlt

/-- In a cycle Petrie matrix with `1 ≤ n` columns, `i ↦ (petrieMatrixEndpoints A i).1` is
monotone. -/
theorem IsCyclePetrieMatrix.rowStart_mono {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) (hn : 1 ≤ n) :
    Monotone (fun i : Fin (n + 1) ↦ (petrieMatrixEndpoints A i).1) :=
  fun i₁ i₂ hi ↦ (monotone_petrieMatrixEndpoints_of_isTotallyPetrie hA.1 hi
    (hA.row_lt hn i₁) (hA.row_lt hn i₂)).1

/-- In a cycle Petrie matrix with `1 ≤ n` columns, `i ↦ (petrieMatrixEndpoints A i).2` is
monotone. -/
theorem IsCyclePetrieMatrix.rowEnd_mono {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) (hn : 1 ≤ n) :
    Monotone (fun i : Fin (n + 1) ↦ (petrieMatrixEndpoints A i).2) :=
  fun i₁ i₂ hi ↦ (monotone_petrieMatrixEndpoints_of_isTotallyPetrie hA.1 hi
    (hA.row_lt hn i₁) (hA.row_lt hn i₂)).2

/-- Every column of a cycle Petrie matrix is a Petrie interval vector `intervalVec (colStart A j)
(colEnd A j)`. -/
theorem col_eq_intervalVec {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) (j : Fin n) :
    (fun i : Fin (n + 1) ↦ A i j) = intervalVec (colStart A j) (colEnd A j) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ by subst h; exact j.elim0)
  have hTP := (isTotallyPetrie_iff A).mp hA.1
  let S : Finset (Fin (n + 1)) := univ.filter fun i ↦ A i j = 1
  have hcol : IsPetrieRow (A.transpose j) := by
    rw [isPetrieRow_iff]
    by_cases hS : S.Nonempty
    · have hle : (S.min' hS).castSucc ≤ (S.max' hS).succ :=
        Nat.le_succ_of_le (S.min'_le _ (S.max'_mem hS))
      refine ⟨(S.min' hS).castSucc, (S.max' hS).succ, hle, funext fun i ↦ ?_⟩
      rw [Matrix.transpose_apply, intervalVec_of_le hle]
      split_ifs with hi
      · have h1 := (mem_filter.mp (S.min'_mem hS)).2
        have h3 := (mem_filter.mp (S.max'_mem hS)).2
        have hrow₁ := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints (S.min' hS)
        have hrow₂ := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints i
        have hrow₃ := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints (S.max' hS)
        rw [← congrFun hrow₁ j, intervalVec_of_le (hA.row_lt hn _).le] at h1
        rw [← congrFun hrow₃ j, intervalVec_of_le (hA.row_lt hn _).le] at h3
        have h1' : ((petrieMatrixEndpoints A (S.min' hS)).1 : ℕ) ≤ j ∧
            (j : ℕ) < (petrieMatrixEndpoints A (S.min' hS)).2 := by
          by_contra hc; simp [hc] at h1
        have h3' : ((petrieMatrixEndpoints A (S.max' hS)).1 : ℕ) ≤ j ∧
            (j : ℕ) < (petrieMatrixEndpoints A (S.max' hS)).2 := by
          by_contra hc; simp [hc] at h3
        have ha : ((petrieMatrixEndpoints A i).1 : ℕ) ≤
            ((petrieMatrixEndpoints A (S.max' hS)).1 : ℕ) :=
          hA.rowStart_mono hn (Nat.lt_succ_iff.mp hi.2)
        have hb : ((petrieMatrixEndpoints A (S.min' hS)).2 : ℕ) ≤
            ((petrieMatrixEndpoints A i).2 : ℕ) :=
          hA.rowEnd_mono hn hi.1
        rw [← congrFun hrow₂ j, intervalVec_of_le (hA.row_lt hn _).le]
        exact ite_eq_left ⟨by omega, by omega⟩
      · exact (hTP.1 i j).elim id fun h1 ↦ (hi ⟨S.min'_le i (mem_filter.mpr ⟨mem_univ i, h1⟩),
          Nat.lt_succ_of_le (S.le_max' i (mem_filter.mpr ⟨mem_univ i, h1⟩))⟩).elim
    · refine ⟨0, 0, le_rfl, funext fun i ↦ ?_⟩
      rw [Matrix.transpose_apply, intervalVec_self, Pi.zero_apply]
      exact (hTP.1 i j).elim id fun h1 ↦ (hS ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩⟩).elim
  obtain ⟨a', b', hab', hcol_eq⟩ := (isPetrieRow_iff _).mp hcol
  rw [colStart_def, colEnd_def]
  exact (intervalVec_petrieMatrixEndpoints_of_le A.transpose j hab' hcol_eq).symm

/-- Every column of a cycle Petrie matrix is nonzero (`colStart A j < colEnd A j`). -/
theorem colStart_lt_colEnd {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) (j : Fin n) : colStart A j < colEnd A j := by
  rcases (colStart_le_colEnd A j).eq_or_lt with heq | hlt
  · exfalso
    have hzero : ∀ i : Fin (n + 1), A i j = 0 := fun i ↦ by
      have hc := congrFun (col_eq_intervalVec hA j) i
      rw [hc, heq, intervalVec_self, Pi.zero_apply]
    have hcut : ∀ i : Fin (n + 1),
        ((petrieMatrixEndpoints A i).2 : ℕ) ≤ j.1 ∨
          j.1 < ((petrieMatrixEndpoints A i).1 : ℕ) := fun i ↦ by
      have hrow := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints i
      have hlt := hA.row_lt (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ by
        subst h; exact j.elim0)) i
      have hi0 := hzero i
      rw [← hrow, intervalVec_of_le hlt.le] at hi0
      split_ifs at hi0 with hm
      · omega
      · rw [not_and_or, not_le, not_lt] at hm; exact hm.symm
    obtain ⟨u, c, _, _, hsupp⟩ := (isCycleEdgeSet_appendZeroCol_iff_walk A).mp hA.2
    have hwalk_stay : ∀ {x y : Fin (n + 1)}, (petrieGraph A).Walk x y →
        (x : ℕ) ≤ j.1 → (y : ℕ) ≤ j.1 := by
      intro x y w hx
      induction w with
      | nil => exact hx
      | @cons a b d e h p ih =>
        apply ih
        rw [petrieGraph_def, isLink_petrieGraphOfEndpoints_iff] at h
        rcases hcut e with hb | ha
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hb
          · have hle := petrieMatrixEndpoints_fst_le_snd A e; omega
        · exfalso; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · have hle := petrieMatrixEndpoints_fst_le_snd A e; omega
    obtain ⟨q, r, _⟩ := Graph.Walk.mem_support_iff_exists_append.mp (hsupp 0)
    obtain ⟨q', _, _⟩ := Graph.Walk.mem_support_iff_exists_append.mp (hsupp (Fin.last n))
    have hlast_le : ((Fin.last n : Fin (n + 1)) : ℕ) ≤ j.1 :=
      hwalk_stay (r.append q') (Nat.zero_le _)
    simp only [Fin.val_last] at hlast_le; have := j.isLt; omega
  · exact hlt

private theorem exists_cycle_signs {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) (hn : 1 ≤ n) :
    ∃ s : Fin (n + 1) → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ∑ i : Fin (n + 1), s i • A i = 0 := by
  obtain ⟨k, hk, es, vs, hes, hvs, hlast, hcov, hlink⟩ := (isCycleEdgeSet_iff _ _).mp hA.2
  have hkeq : k = n + 1 := by
    have hsub := Fintype.card_le_of_injective es hes
    have hsup := Fintype.card_le_of_surjective es fun x ↦ (hcov x).mp (mem_univ x)
    simp only [Fintype.card_fin] at hsub hsup; omega
  subst hkeq
  let vs' : Fin (n + 1) → Fin (n + 1) := fun r ↦
    ⟨(vs r).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (vs r).2) fun h ↦ hlast r (Fin.ext h)⟩
  have hvs'_cast : ∀ r, (vs' r).castSucc = vs r := fun r ↦ Fin.ext rfl
  let nxt (r : Fin (n + 1)) : Fin (n + 1) :=
    ⟨(r.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hnxt_bij : Function.Bijective nxt := (Finite.injective_iff_bijective).mp fun r₁ r₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp [nxt] at hv; apply Fin.ext
    rcases Nat.lt_or_eq_of_le (show r₁.1 + 1 ≤ n + 1 from r₁.2) with h1 | h1 <;>
      rcases Nat.lt_or_eq_of_le (show r₂.1 + 1 ≤ n + 1 from r₂.2) with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at hv; omega
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
    · omega
  have hes_bij : Function.Bijective es := (Finite.injective_iff_bijective).mp hes
  let s : Fin (n + 1) → ℤ := fun i ↦
    if (petrieMatrixEndpoints A i).1 = vs' (hes_bij.surjective i).choose then 1 else -1
  refine ⟨s, fun i ↦ by dsimp [s]; split_ifs <;> simp, ?_⟩
  have hterm : ∀ r : Fin (n + 1),
      s (es r) • A (es r) =
        intervalVec (vs' r) (Fin.last n) - intervalVec (vs' (nxt r)) (Fin.last n) := by
    intro r
    have hr_eq : (hes_bij.surjective (es r)).choose = r :=
      hes (hes_bij.surjective (es r)).choose_spec
    have hl := hlink r
    rw [isLink_petrieGraphOfEndpoints_iff, petrieMatrixEndpoints_appendZeroCol] at hl
    simp only [← hvs'_cast, Fin.castSucc_inj] at hl
    have hrow := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints (es r)
    have hne : (petrieMatrixEndpoints A (es r)).1 ≠ (petrieMatrixEndpoints A (es r)).2 :=
      (hA.row_lt hn (es r)).ne
    dsimp [s]; rw [hr_eq]
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1.symm, one_smul, ← hrow, ← h1, ← h2,
        ← intervalVec_add_intervalVec (vs' r) (vs' (nxt r)) (Fin.last n)]
      abel
    · rw [ite_eq_right fun h ↦ absurd (h.trans h1) hne, neg_one_smul, ← hrow, ← h1, ← h2,
        intervalVec_swap, ← intervalVec_add_intervalVec (vs' r) (vs' (nxt r)) (Fin.last n)]
      abel
  rw [← Equiv.sum_comp (Equiv.ofBijective es hes_bij)]
  simp only [Equiv.ofBijective_apply, hterm, sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.ofBijective nxt hnxt_bij)
    (fun r ↦ intervalVec (vs' r) (Fin.last n))).symm

/-- Every column of a cycle Petrie matrix has a positive even number of `1`s. -/
theorem even_colEnd_sub_colStart {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) (j : Fin n) :
    Even ((colEnd A j : ℕ) - (colStart A j : ℕ)) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ by subst h; exact j.elim0)
  obtain ⟨s, hs, hsum⟩ := exists_cycle_signs hA hn
  have hj0 := congrFun hsum j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj0
  have heven : Even (∑ i : Fin (n + 1), A i j) := by
    have hdiff : ∑ i : Fin (n + 1), (1 - s i) * A i j = ∑ i : Fin (n + 1), A i j := by
      rw [← sub_zero (∑ i : Fin (n + 1), A i j), ← hj0, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ by ring
    have h2 : ∀ i : Fin (n + 1), ∃ k : ℤ, (1 - s i) * A i j = 2 * k := fun i ↦ by
      rcases hs i with h | h <;> [exact ⟨0, by rw [h]; ring⟩; exact ⟨A i j, by rw [h]; ring⟩]
    choose f hf using h2
    rw [← hdiff]; simp_rw [hf, ← mul_sum]
    exact ⟨∑ i : Fin (n + 1), f i, by ring⟩
  have hsum_eq : ∑ i : Fin (n + 1), A i j = ((colEnd A j : ℕ) - (colStart A j : ℕ) : ℤ) := by
    have hle : colStart A j ≤ colEnd A j := colStart_le_colEnd A j
    have hcol : ∀ i : Fin (n + 1), A i j =
        if (colStart A j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (colEnd A j : ℕ) then 1 else 0 := fun i ↦ by
      rw [congrFun (col_eq_intervalVec hA j) i, intervalVec_of_le hle]
    simp_rw [hcol, Finset.sum_boole]
    have hcard : (univ.filter fun i : Fin (n + 1) ↦
        (colStart A j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (colEnd A j : ℕ)).card =
        (colEnd A j : ℕ) - (colStart A j : ℕ) := by
      rw [← Nat.card_Ico]
      refine Finset.card_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_Ico.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2
          (Nat.lt_succ_iff.mp (colEnd A j).isLt)⟩,
          mem_filter.mpr ⟨mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩)
    have hb : (colStart A j : ℕ) ≤ (colEnd A j : ℕ) := hle
    rw [hcard, Int.ofNat_sub hb]
  rw [hsum_eq] at heven; obtain ⟨k, hk⟩ := heven; exact ⟨k.toNat, by omega⟩

/-- **Lemma (`lemma:cycleCaseLemma` (1))**: for any cycle Petrie matrix `A`, the alternating sum
of its rows vanishes: `∑ i, (-1)^i • A i = 0`. -/
theorem sum_neg_one_pow_smul_row_eq_zero {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) :
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • A i = 0 := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hle : colStart A j ≤ colEnd A j := colStart_le_colEnd A j
  have hcol : ∀ i : Fin (n + 1), A i j =
      if (colStart A j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (colEnd A j : ℕ) then 1 else 0 := fun i ↦ by
    rw [congrFun (col_eq_intervalVec hA j) i, intervalVec_of_le hle]
  simp_rw [hcol, mul_ite, mul_one, mul_zero, ← sum_filter]
  have hsum_Ico : ∀ a m : ℕ, ∑ x ∈ Finset.Ico a (a + 2 * m), (-1 : ℤ) ^ x = 0 := by
    intro a m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show a + 2 * (m + 1) = (a + 2 * m + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
        Finset.sum_Ico_succ_top (by omega), ih, zero_add,
        show a + 2 * m + 1 = (a + 2 * m) + 1 by omega, pow_succ]
      ring
  obtain ⟨m, hm⟩ := even_colEnd_sub_colStart hA j
  have hend : (colEnd A j : ℕ) = (colStart A j : ℕ) + 2 * m := by omega
  have hbij : ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦
      (colStart A j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (colEnd A j : ℕ)), (-1 : ℤ) ^ (i : ℕ) =
      ∑ x ∈ Finset.Ico (colStart A j : ℕ) (colEnd A j : ℕ), (-1 : ℤ) ^ x := by
    refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [mem_filter, mem_univ, true_and] at hi; exact Finset.mem_Ico.mpr hi
    · simp only [Finset.mem_Ico] at hx
      exact ⟨⟨x, by omega⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  rw [hbij, hend, hsum_Ico]

/-- Column start indices are monotone across columns in a cycle Petrie matrix. -/
theorem colStart_mono {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) : Monotone (colStart A) := by
  have hTP := (isTotallyPetrie_iff A).mp hA.1
  intro j₁ j₂ hj
  rcases hj.eq_or_lt with rfl | hjlt
  · exact le_rfl
  · by_contra hlt; rw [not_le] at hlt
    have hlt₁ := colStart_lt_colEnd hA j₁
    have hlt₂ := colStart_lt_colEnd hA j₂
    let i₁ : Fin (n + 1) :=
      ⟨(colStart A j₂).1, lt_of_lt_of_le hlt₂ (Nat.lt_succ_iff.mp (colEnd A j₂).isLt)⟩
    let i₂ : Fin (n + 1) :=
      ⟨(colStart A j₁).1, lt_of_lt_of_le hlt₁ (Nat.lt_succ_iff.mp (colEnd A j₁).isLt)⟩
    have hi₁_j₁ : A i₁ j₁ = 0 := by
      rw [congrFun (col_eq_intervalVec hA j₁) i₁, intervalVec_of_le hlt₁.le]
      exact ite_eq_right fun hm ↦ by
        have : (colStart A j₁ : ℕ) ≤ (i₁ : ℕ) := hm.1; dsimp [i₁] at this; omega
    have hi₁_j₂ : A i₁ j₂ = 1 := by
      rw [congrFun (col_eq_intervalVec hA j₂) i₁, intervalVec_of_le hlt₂.le]
      exact ite_eq_left ⟨le_rfl, hlt₂⟩
    have hi₂_j₁ : A i₂ j₁ = 1 := by
      rw [congrFun (col_eq_intervalVec hA j₁) i₂, intervalVec_of_le hlt₁.le]
      exact ite_eq_left ⟨le_rfl, hlt₁⟩
    rcases hTP.2 i₁ j₁ hi₁_j₁ with hNE | hSW
    · have := hNE i₁ le_rfl j₂ hjlt.le; omega
    · have := hSW i₂ (show (i₁ : ℕ) ≤ (i₂ : ℕ) from hlt.le) j₁ le_rfl; omega

/-- Column end indices are monotone across columns in a cycle Petrie matrix. -/
theorem colEnd_mono {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) : Monotone (colEnd A) := by
  have hTP := (isTotallyPetrie_iff A).mp hA.1
  intro j₁ j₂ hj
  rcases hj.eq_or_lt with rfl | hjlt
  · exact le_rfl
  · by_contra hlt; rw [not_le] at hlt
    have hlt₁ := colStart_lt_colEnd hA j₁
    have hlt₂ := colStart_lt_colEnd hA j₂
    let i₁ : Fin (n + 1) :=
      ⟨(colEnd A j₂).1, lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp (colEnd A j₁).isLt)⟩
    let i₀ : Fin (n + 1) :=
      ⟨(colStart A j₂).1, lt_of_lt_of_le hlt₂ (Nat.lt_succ_iff.mp (colEnd A j₂).isLt)⟩
    let i₂ : Fin (n + 1) :=
      ⟨(colEnd A j₁).1 - 1, by
        have hpos : 0 < (colEnd A j₁ : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hlt₁
        exact lt_of_lt_of_le (by omega) (Nat.lt_succ_iff.mp (colEnd A j₁).isLt)⟩
    have hi₁_j₂ : A i₁ j₂ = 0 := by
      rw [congrFun (col_eq_intervalVec hA j₂) i₁, intervalVec_of_le hlt₂.le]
      exact ite_eq_right fun hm ↦ by
        have : (i₁ : ℕ) < (colEnd A j₂ : ℕ) := hm.2; dsimp [i₁] at this; omega
    have hi₀_j₂ : A i₀ j₂ = 1 := by
      rw [congrFun (col_eq_intervalVec hA j₂) i₀, intervalVec_of_le hlt₂.le]
      exact ite_eq_left ⟨le_rfl, hlt₂⟩
    have hi₂_j₁ : A i₂ j₁ = 1 := by
      rw [congrFun (col_eq_intervalVec hA j₁) i₂, intervalVec_of_le hlt₁.le]
      have : (colStart A j₁ : ℕ) < (colEnd A j₁ : ℕ) := hlt₁
      exact ite_eq_left ⟨by dsimp [i₂]; omega, by dsimp [i₂]; omega⟩
    rcases hTP.2 i₁ j₂ hi₁_j₂ with hNE | hSW
    · have := hNE i₀ (show (i₀ : ℕ) ≤ (i₁ : ℕ) from hlt₂.le) j₂ le_rfl; omega
    · have hle_i : (i₁ : ℕ) ≤ (i₂ : ℕ) := by
        dsimp [i₁, i₂]; have : (colEnd A j₂ : ℕ) < (colEnd A j₁ : ℕ) := hlt; omega
      have := hSW i₂ hle_i j₁ hjlt.le; omega

private theorem exists_isLink_of_isCycle {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    {u : Fin (n + 1)} {c : (petrieGraph A).Walk u u} (hc : c.IsCycle)
    (hsupp : ∀ v : Fin (n + 1), v ∈ c.support) (v : Fin (n + 1)) :
    ∃ e : Fin (n + 1), ∃ w : Fin (n + 1), (petrieGraph A).IsLink e v w := by
  have hpos : 0 < c.length :=
    Nat.pos_of_ne_zero fun h ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h)
  obtain ⟨r, hr_lt, hrv⟩ := List.mem_iff_getElem.mp (hsupp v)
  have hlen : c.support.length = c.length + 1 := c.length_support
  by_cases hlt : r < c.length
  · exact ⟨c.edges[r]'(by rw [c.length_edges]; exact hlt),
      c.support[r + 1]'(by rw [hlen]; omega), hrv ▸ walk_isLink_getElem c r hlt⟩
  · have hlast : c.support[r]'hr_lt = u := by
      have hgl := List.getLast_eq_getElem (Graph.Walk.support_ne_nil c)
      rw [Graph.Walk.getLast_support] at hgl
      have hidx : r = c.support.length - 1 := by omega
      simpa [hidx] using hgl.symm
    have hhd : c.support[0]'(by rw [hlen]; omega) = u := by
      have h := List.head_eq_getElem (Graph.Walk.support_ne_nil c)
      rw [Graph.Walk.head_support] at h; exact h.symm
    let e0 := c.edges[0]'(by rw [c.length_edges]; exact hpos)
    let x0 := c.support[0]'(by rw [hlen]; omega)
    let x1 := c.support[1]'(by rw [hlen]; omega)
    have hl0 : (petrieGraph A).IsLink e0 x0 x1 := walk_isLink_getElem c 0 hpos
    have hx0 : x0 = v := hhd.trans (hlast.symm.trans hrv)
    rw [hx0] at hl0
    exact ⟨e0, x1, hl0⟩

/-- In a cycle Petrie matrix with `1 ≤ n` columns, `colStart A ⟨0, hn⟩ = 0`. -/
theorem colStart_zero {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) (hn : 1 ≤ n) : colStart A ⟨0, hn⟩ = 0 := by
  obtain ⟨u, c, hc, _, hsupp⟩ := (isCycleEdgeSet_appendZeroCol_iff_walk A).mp hA.2
  obtain ⟨e, w, hw⟩ := exists_isLink_of_isCycle hc hsupp 0
  rw [petrieGraph_def, isLink_petrieGraphOfEndpoints_iff] at hw
  have hae : (petrieMatrixEndpoints A e).1 = 0 := by
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.symm
    · have := (hA.row_lt hn e); rw [← h1] at this; exact absurd this (Fin.not_lt_zero _)
  have ha0 : (petrieMatrixEndpoints A 0).1 = 0 :=
    le_antisymm (le_trans (hA.rowStart_mono hn (Fin.zero_le e)) hae.le) (Fin.zero_le _)
  have h1 : A 0 ⟨0, hn⟩ = 1 := by
    have hrow := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints 0
    have hlt := hA.row_lt hn 0
    rw [← hrow, intervalVec_of_le hlt.le]; rw [ha0] at hlt
    exact ite_eq_left ⟨by simp [ha0], hlt⟩
  have hcol := congrFun (col_eq_intervalVec hA ⟨0, hn⟩) 0
  rw [h1, intervalVec_of_le (colStart_lt_colEnd hA ⟨0, hn⟩).le] at hcol
  split_ifs at hcol with hm
  · exact Fin.ext (Nat.eq_zero_of_le_zero hm.1)
  · simp at hcol

/-- In a cycle Petrie matrix with `1 ≤ n` columns, `colEnd A ⟨n - 1, _⟩ = Fin.last (n + 1)`. -/
theorem colEnd_last {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) (hn : 1 ≤ n) :
    colEnd A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = Fin.last (n + 1) := by
  obtain ⟨u, c, hc, _, hsupp⟩ := (isCycleEdgeSet_appendZeroCol_iff_walk A).mp hA.2
  obtain ⟨e, w, hw⟩ := exists_isLink_of_isCycle hc hsupp (Fin.last n)
  rw [petrieGraph_def, isLink_petrieGraphOfEndpoints_iff] at hw
  have hbe : (petrieMatrixEndpoints A e).2 = Fin.last n := by
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := (hA.row_lt hn e); rw [← h1] at this; exact absurd this (not_lt_of_ge (Fin.le_last _))
    · exact h1.symm
  have hbn : (petrieMatrixEndpoints A (Fin.last n)).2 = Fin.last n :=
    le_antisymm (Fin.le_last _) (le_trans hbe.symm.le (hA.rowEnd_mono hn (Fin.le_last e)))
  let jlast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have h1 : A (Fin.last n) jlast = 1 := by
    have hrow := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints (Fin.last n)
    have hlt := hA.row_lt hn (Fin.last n)
    rw [← hrow, intervalVec_of_le hlt.le]; rw [hbn] at hlt
    exact ite_eq_left ⟨by
      dsimp [jlast]; have : ((petrieMatrixEndpoints A (Fin.last n)).1 : ℕ) < n := by
        simpa [Fin.lt_def, Fin.val_last] using hlt
      omega, by dsimp [jlast]; rw [hbn]; simp; omega⟩
  have hcol := congrFun (col_eq_intervalVec hA jlast) (Fin.last n)
  rw [h1, intervalVec_of_le (colStart_lt_colEnd hA jlast).le] at hcol
  split_ifs at hcol with hm
  · exact le_antisymm (Fin.le_last _) (by simpa [Fin.le_def] using hm.2)
  · simp at hcol

private theorem col_ne_succ {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) (j : Fin m) :
    (fun i ↦ A i j.castSucc) ≠ (fun i ↦ A i j.succ) := by
  intro heq
  let v : Fin (m + 2) := j.succ.castSucc
  obtain ⟨u, c, hc, _, hsupp⟩ := (isCycleEdgeSet_appendZeroCol_iff_walk A).mp hA.2
  obtain ⟨e, w, hw⟩ := exists_isLink_of_isCycle hc hsupp v
  rw [petrieGraph_def, isLink_petrieGraphOfEndpoints_iff] at hw
  have hrow := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints e
  have hlt := hA.row_lt (Nat.succ_pos m) e
  have hAe : A e j.castSucc = A e j.succ := congrFun heq e
  rw [← hrow, intervalVec_of_le hlt.le, intervalVec_of_le hlt.le] at hAe
  rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
  · have ha : (petrieMatrixEndpoints A e).1 = v := h1.symm
    have h0 : (if (petrieMatrixEndpoints A e).1.1 ≤ j.castSucc.1 ∧
        j.castSucc.1 < (petrieMatrixEndpoints A e).2.1 then (1 : ℤ) else 0) = 0 :=
      ite_eq_right fun hm ↦ by rw [ha] at hm; simp [v] at hm
    have h1' : (if (petrieMatrixEndpoints A e).1.1 ≤ j.succ.1 ∧
        j.succ.1 < (petrieMatrixEndpoints A e).2.1 then (1 : ℤ) else 0) = 1 :=
      ite_eq_left ⟨by rw [ha]; simp [v], by rw [ha] at hlt; exact hlt⟩
    omega
  · have hb : (petrieMatrixEndpoints A e).2 = v := h1.symm
    have h1' : (if (petrieMatrixEndpoints A e).1.1 ≤ j.castSucc.1 ∧
        j.castSucc.1 < (petrieMatrixEndpoints A e).2.1 then (1 : ℤ) else 0) = 1 :=
      ite_eq_left ⟨by rw [hb] at hlt; exact Nat.le_of_lt_succ hlt, by rw [hb]; simp [v]⟩
    have h0 : (if (petrieMatrixEndpoints A e).1.1 ≤ j.succ.1 ∧
        j.succ.1 < (petrieMatrixEndpoints A e).2.1 then (1 : ℤ) else 0) = 0 :=
      ite_eq_right fun hm ↦ by rw [hb] at hm; simp [v] at hm
    omega

/-- **Lemma (`lemma:cycleCaseLemma` (2))**: in any `(m + 2) × (m + 1)` cycle Petrie matrix `A`,
`(colStart A j.succ : ℕ) + (colEnd A j.succ : ℕ) =
(colStart A j.castSucc : ℕ) + (colEnd A j.castSucc : ℕ) + 2` for all `j : Fin m`. -/
theorem colStart_add_colEnd_succ {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) (j : Fin m) :
    (colStart A j.succ : ℕ) + (colEnd A j.succ : ℕ) =
      (colStart A j.castSucc : ℕ) + (colEnd A j.castSucc : ℕ) + 2 := by
  have hstep : ∀ k : Fin m, (colStart A k.castSucc : ℕ) + (colEnd A k.castSucc : ℕ) + 2 ≤
      (colStart A k.succ : ℕ) + (colEnd A k.succ : ℕ) := fun k ↦ by
    have ha : (colStart A k.castSucc : ℕ) ≤ (colStart A k.succ : ℕ) :=
      colStart_mono hA (Fin.castSucc_le_succ k)
    have hb : (colEnd A k.castSucc : ℕ) ≤ (colEnd A k.succ : ℕ) :=
      colEnd_mono hA (Fin.castSucc_le_succ k)
    have hne : colStart A k.castSucc ≠ colStart A k.succ ∨
        colEnd A k.castSucc ≠ colEnd A k.succ := by
      by_contra hnot; push Not at hnot
      exact col_ne_succ hA k (by rw [col_eq_intervalVec hA k.castSucc,
        col_eq_intervalVec hA k.succ, hnot.1, hnot.2])
    have hlt_sum : (colStart A k.castSucc : ℕ) + (colEnd A k.castSucc : ℕ) <
        (colStart A k.succ : ℕ) + (colEnd A k.succ : ℕ) := by
      rcases hne with h | h <;> omega
    have hev₁ : Even ((colStart A k.castSucc : ℕ) + (colEnd A k.castSucc : ℕ)) := by
      obtain ⟨r, hr⟩ := even_colEnd_sub_colStart hA k.castSucc
      have hle : (colStart A k.castSucc : ℕ) ≤ (colEnd A k.castSucc : ℕ) := colStart_le_colEnd A _
      exact ⟨(colStart A k.castSucc : ℕ) + r, by omega⟩
    have hev₂ : Even ((colStart A k.succ : ℕ) + (colEnd A k.succ : ℕ)) := by
      obtain ⟨r, hr⟩ := even_colEnd_sub_colStart hA k.succ
      have hle : (colStart A k.succ : ℕ) ≤ (colEnd A k.succ : ℕ) := colStart_le_colEnd A _
      exact ⟨(colStart A k.succ : ℕ) + r, by omega⟩
    obtain ⟨s₁, hs₁⟩ := hev₁; obtain ⟨s₂, hs₂⟩ := hev₂; omega
  have hval : ∀ t : ℕ, (ht : t ≤ m) →
      (colStart A 0 : ℕ) + (colEnd A 0 : ℕ) + 2 * t ≤
        (colStart A ⟨t, by omega⟩ : ℕ) + (colEnd A ⟨t, by omega⟩ : ℕ) := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht; have hst := hstep ⟨t, by omega⟩; have iht := ih (by omega)
      have h1 : (⟨t, by omega⟩ : Fin m).castSucc = ⟨t, by omega⟩ := rfl
      have h2 : (⟨t, by omega⟩ : Fin m).succ = ⟨t + 1, by omega⟩ := rfl
      rw [h1, h2] at hst; omega
  have htail : ∀ d t : ℕ, (hd : t + d ≤ m) →
      (colStart A ⟨t, by omega⟩ : ℕ) + (colEnd A ⟨t, by omega⟩ : ℕ) + 2 * d ≤
        (colStart A ⟨t + d, by omega⟩ : ℕ) + (colEnd A ⟨t + d, by omega⟩ : ℕ) := by
    intro d; induction d with
    | zero => intro t _; simp
    | succ d ihd =>
      intro t hd; have hst := hstep ⟨t + d, by omega⟩; have ihd' := ihd t (by omega)
      have h1 : (⟨t + d, by omega⟩ : Fin m).castSucc = ⟨t + d, by omega⟩ := rfl
      have h2 : (⟨t + d, by omega⟩ : Fin m).succ = ⟨t + (d + 1), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [h1, h2] at hst; omega
  have h0_lt := colStart_lt_colEnd hA 0; obtain ⟨r₀, hr₀⟩ := even_colEnd_sub_colStart hA 0
  have hl_lt := colStart_lt_colEnd hA (Fin.last m)
  obtain ⟨r₁, hr₁⟩ := even_colEnd_sub_colStart hA (Fin.last m)
  have hl_eq : (colEnd A (Fin.last m) : ℕ) = m + 2 := by
    have hlast_idx : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
        Fin.last m := Fin.ext (by simp)
    have hc := congrArg Fin.val (colEnd_last hA (Nat.succ_pos m))
    rw [hlast_idx, Fin.val_last] at hc
    exact hc
  have h1 := hval j.1 j.isLt.le; have h2 := hstep j
  have h3 := htail (m - (j.1 + 1)) (j.1 + 1) (by omega)
  have hj_succ : (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) = j.succ := rfl
  have hj_cast : (⟨j.1, by omega⟩ : Fin (m + 1)) = j.castSucc := rfl
  have hj_last : (⟨j.1 + 1 + (m - (j.1 + 1)), by omega⟩ : Fin (m + 1)) = Fin.last m :=
    Fin.ext (by simp)
  rw [hj_succ, hj_last] at h3; rw [hj_cast] at h1
  omega

/-- Explicit formula `colStart A j + colEnd A j = 2 * j + 2` for `j : Fin (m + 1)`. -/
theorem colStart_add_colEnd {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) (j : Fin (m + 1)) :
    (colStart A j : ℕ) + (colEnd A j : ℕ) = 2 * (j : ℕ) + 2 := by
  have hrec : ∀ t : ℕ, (ht : t < m + 1) →
      (colStart A ⟨t, ht⟩ : ℕ) + (colEnd A ⟨t, ht⟩ : ℕ) =
        (colStart A 0 : ℕ) + (colEnd A 0 : ℕ) + 2 * t := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht; have hst := colStart_add_colEnd_succ hA ⟨t, by omega⟩; have iht := ih (by omega)
      have h1 : (⟨t, by omega⟩ : Fin m).castSucc = ⟨t, by omega⟩ := rfl
      have h2 : (⟨t, by omega⟩ : Fin m).succ = ⟨t + 1, ht⟩ := rfl
      rw [h1, h2] at hst; omega
  have hlast := hrec m (Nat.lt_succ_self m)
  have h0_lt := colStart_lt_colEnd hA 0; obtain ⟨r₀, hr₀⟩ := even_colEnd_sub_colStart hA 0
  have hl_lt := colStart_lt_colEnd hA (Fin.last m)
  obtain ⟨r₁, hr₁⟩ := even_colEnd_sub_colStart hA (Fin.last m)
  have hl_eq : (colEnd A (Fin.last m) : ℕ) = m + 2 := by
    have hlast_idx : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
        Fin.last m := Fin.ext (by simp)
    have hc := congrArg Fin.val (colEnd_last hA (Nat.succ_pos m))
    rw [hlast_idx, Fin.val_last] at hc
    exact hc
  have hfm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hfm] at hlast
  have h0_eq : (colStart A 0 : ℕ) + (colEnd A 0 : ℕ) = 2 := by omega
  have hj := hrec j.1 j.isLt
  have heta : (⟨j.1, j.isLt⟩ : Fin (m + 1)) = j := rfl
  rw [heta, h0_eq] at hj; omega

/-- In a cycle Petrie matrix, `colEnd A 0 = 2`. -/
theorem colEnd_zero {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) : (colEnd A 0 : ℕ) = 2 := by
  have h0 := colStart_add_colEnd hA 0
  have hs := congrArg Fin.val (colStart_zero hA (Nat.succ_pos m))
  change (colStart A 0 : ℕ) = 0 at hs
  simp only [Fin.val_zero] at h0; omega

/-- In a cycle Petrie matrix, `colStart A j ≤ j` for every column `j`. -/
theorem colStart_le_val {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) (j : Fin (m + 1)) : (colStart A j : ℕ) ≤ (j : ℕ) := by
  have hs := colStart_add_colEnd hA j; have hlt := colStart_lt_colEnd hA j
  omega

/-- In a cycle Petrie matrix, `j + 2 ≤ colEnd A j` for every column `j`. -/
theorem val_add_two_le_colEnd {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) (j : Fin (m + 1)) : (j : ℕ) + 2 ≤ (colEnd A j : ℕ) := by
  have hs := colStart_add_colEnd hA j; have hle := colStart_le_val hA j; omega

/-- The columns of a cycle Petrie matrix are linearly independent over `ℚ`. -/
theorem linearIndependent_cols_of_isCyclePetrieMatrix {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin n) ℤ} (hA : IsCyclePetrieMatrix A) :
    LinearIndependent ℚ (fun j : Fin n ↦ fun i : Fin (n + 1) ↦ (A i j : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let S : Fin (n + 1) → ℚ := fun v ↦ ∑ k : Fin n, if (k : ℕ) < (v : ℕ) then c k else 0
  have hS0 : S 0 = 0 := by simp [S]
  have hS_step : ∀ k : Fin n, S k.succ - S k.castSucc = c k := fun k ↦ by
    simp only [S, Fin.val_succ, Fin.val_castSucc, ← sum_sub_distrib]
    rw [Finset.sum_eq_single k (fun r _ hr ↦ by
      have hne : r.1 ≠ k.1 := fun h ↦ hr (Fin.ext h)
      by_cases h1 : r.1 < k.1 + 1 <;> by_cases h2 : r.1 < k.1 <;> simp [h1, h2] <;> omega)
      (fun h ↦ (h (mem_univ k)).elim)]
    simp
  have hS_edge : ∀ i : Fin (n + 1),
      S (petrieMatrixEndpoints A i).2 - S (petrieMatrixEndpoints A i).1 = 0 := fun i ↦ by
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ by subst h; exact j.elim0)
    have hlt := hA.row_lt hn i
    have hrow := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints i
    have hsum : ∑ k : Fin n, c k * (A i k : ℚ) = 0 := by
      have hci := congrFun hc i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hci
    rw [← hsum]; simp only [S, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun hrow k; rw [intervalVec_of_le hlt.le] at hk; rw [← hk]
    by_cases h1 : ((petrieMatrixEndpoints A i).1 : ℕ) ≤ k.1 <;>
      by_cases h2 : k.1 < ((petrieMatrixEndpoints A i).2 : ℕ)
    · have h3 : ¬ k.1 < ((petrieMatrixEndpoints A i).1 : ℕ) := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ k.1 < ((petrieMatrixEndpoints A i).1 : ℕ) := by omega
      simp [h1, h2, h3]
    · have h2' : k.1 < ((petrieMatrixEndpoints A i).2 : ℕ) := by omega
      have h3 : k.1 < ((petrieMatrixEndpoints A i).1 : ℕ) := by omega
      simp [h1, h2', h3]
    · have h3 : ¬ k.1 < ((petrieMatrixEndpoints A i).1 : ℕ) := by omega
      simp [h1, h2, h3]
  have hS_const : ∀ v : Fin (n + 1), S v = 0 := by
    obtain ⟨u, cyc, _, _, hsupp⟩ := (isCycleEdgeSet_appendZeroCol_iff_walk A).mp hA.2
    have hwalk : ∀ {x y : Fin (n + 1)}, (petrieGraph A).Walk x y → S x = S y := by
      intro x y w; induction w with
      | nil => rfl
      | @cons a b d e h p ih =>
        rw [petrieGraph_def, isLink_petrieGraphOfEndpoints_iff] at h
        have he := hS_edge e
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (sub_eq_zero.mp he).symm.trans ih
        · exact (sub_eq_zero.mp he).trans ih
    intro v
    obtain ⟨q, r, _⟩ := Graph.Walk.mem_support_iff_exists_append.mp (hsupp 0)
    obtain ⟨q', _, _⟩ := Graph.Walk.mem_support_iff_exists_append.mp (hsupp v)
    exact (hwalk (r.append q')).symm.trans hS0
  rw [← hS_step j, hS_const j.succ, hS_const j.castSucc, sub_zero]

/-- Unconditional non-degenerate witness for `IsCyclePetrieMatrix` (`4 × 3`, `n = 3`):
`[[1, 0, 0], [1, 1, 0], [0, 1, 1], [0, 0, 1]]` is totally Petrie and its augmented graph is
the `4`-cycle `0 - 1 - 3 - 2 - 0`. -/
theorem exists_cyclePetrieMatrix_witness :
    ∃ A : Matrix (Fin 4) (Fin 3) ℤ,
      IsCyclePetrieMatrix A ∧ A = ![![1, 0, 0], ![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] := by
  let a : Fin 4 → Fin 4 := ![0, 0, 1, 2]
  let b : Fin 4 → Fin 4 := ![1, 2, 3, 3]
  let A : Matrix (Fin 4) (Fin 3) ℤ := Matrix.of fun i j ↦ intervalVec (a i) (b i) j
  have hA : IsTotallyPetrie A :=
    isTotallyPetrie_of_monotone_intervalVec a b (by decide) (by decide) (by decide)
  have hep : petrieMatrixEndpoints (appendZeroCol A) =
      fun i ↦ ((a i).castSucc, (b i).castSucc) := by
    funext i; rw [petrieMatrixEndpoints_appendZeroCol]
    have hpi : petrieMatrixEndpoints A i = (a i, b i) :=
      petrieMatrixEndpoints_eq_of_lt A i (by fin_cases i <;> decide)
        (funext fun j ↦ by simp [A])
    rw [hpi]
  have hcyc : IsCycleEdgeSet (petrieMatrixEndpoints (appendZeroCol A)) Finset.univ := by
    rw [isCycleEdgeSet_iff]
    refine ⟨4, by decide, ![0, 2, 3, 1], ![0, 1, 3, 2], by decide, by decide,
      fun r ↦ by fin_cases r <;> decide, fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;> decide
    · rw [isLink_petrieGraphOfEndpoints_iff, hep]
      fin_cases r <;> decide
  refine ⟨A, ⟨hA, hcyc⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, a, b, intervalVec_def]

end CyclePetrieMatrices

end Papers.arxiv_2509_16872
