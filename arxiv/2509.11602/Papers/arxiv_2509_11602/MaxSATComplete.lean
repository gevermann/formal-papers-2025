module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.Factorization
public import Papers.arxiv_2509_11602.MaxSATDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 MAX-SAT Size Bound and Completeness

This module establishes the explicit `O(n^4)` literal-occurrence size bound
(`icsMaxSAT_totalSize_le`, `main.tex:649-651`) and the completeness direction
(`icsMaxSAT_of_validRefStructure`) of the sharp repaired Section 4 Partial MAX-SAT formulation
`icsMaxSAT`.

## Main results

* `Papers.arxiv_2509_11602.icsMaxSAT_totalSize_le`: explicit `≤ 100 * |T|^4` size bound.
* `Papers.arxiv_2509_11602.icsMaxSAT_of_validRefStructure`: every valid reference structure
  induces a hard-satisfying assignment with soft cost `|F| + #(Type-C)`.
-/

public section

namespace Papers.arxiv_2509_11602

open Cslib.Logic.PL

/-! ### Part 1: Explicit `O(n^4)` Size Bound (`main.tex:649-651`) -/

section SizeBound

variable {α : Type*}

private theorem length_flatMap_le {ι β : Type} (l : List ι) (f : ι → List β) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := hB a List.mem_cons_self
    have htl := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    omega

private theorem vars_map_const_len {ι : Type} (l : List ι) (f : ι → Clause ICSVar) (c : ℕ)
    (hf : ∀ x ∈ l, (f x).length = c) : (CNF.vars (l.map f)).length = c * l.length := by
  induction l with
  | nil => simp [CNF.length_vars]
  | cons a tl ih =>
    rw [List.map_cons, CNF.length_vars, List.map_cons, List.sum_cons, hf a List.mem_cons_self]
    have htl := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    rw [CNF.length_vars] at htl
    simp only [List.length_cons, Nat.mul_succ]; omega

private theorem length_allDref_le [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) :
    (allDref cfg T).length ≤ T.length * T.length * T.length := by
  have h1 := length_flatMap_le (allFPairs T.length)
    (fun p => ((List.range T.length).filter fun i => !(drefSources cfg T p.1 p.2 i).isEmpty).map
      fun i => (p.1, p.2, i)) T.length
    (fun p _ => by
      rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp))
  exact le_trans h1 (Nat.mul_le_mul_right _ (length_allFPairs_le T.length))

private theorem length_allQ_le [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) :
    (allQ cfg T).length ≤ T.length * T.length :=
  le_trans (List.length_filter_le _ _) (length_allFPairs_le T.length)

private theorem length_allRefC_le (cfg : MaxSATConfig α) (T : List α) :
    (allRefC cfg T).length ≤ T.length * T.length * (T.length * T.length) := by
  have h1 := length_flatMap_le (allFPairs T.length)
    (fun p => ((allFPairs T.length).filter fun q => cfg.refCPred T p.1 p.2 q.1 q.2).map
      fun q => (p.1, p.2, q.1, q.2)) (T.length * T.length)
    (fun p _ => by
      rw [List.length_map]
      exact le_trans (List.length_filter_le _ _) (length_allFPairs_le T.length))
  exact le_trans h1 (Nat.mul_le_mul_right _ (length_allFPairs_le T.length))

/-- Explicit `O(n^4)` literal-occurrence size bound for `icsMaxSAT T` (`main.tex:649-651`). -/
theorem icsMaxSAT_totalSize_le [DecidableEq α] {T : List α} (hT : T ≠ []) :
    (icsMaxSAT T).totalSize ≤ 100 * T.length ^ 4 := by
  set n := T.length
  have hn : 1 ≤ n := List.length_pos_of_ne_nil hT
  have hn2 : n ≤ n * n := Nat.le_mul_self n
  have hn3 : n * n ≤ n * n * n := by nlinarith
  have hn4 : n * n * n ≤ n * n * n * n := by nlinarith
  have hpow : n ^ 4 = n * n * n * n := by ring
  set cfg := repairedMaxSATConfig (α := α)
  rw [PartialMaxSAT.totalSize_eq]
  simp only [icsMaxSAT_hard, icsMaxSAT_soft, buildICSMaxSAT_hard, cnf_vars_append]
  have hB : (clausesBoundary n).vars.length ≤ 2 := vars_clausesBoundary_le n
  have h1 : (clausesEq1 n).vars.length ≤ n * n * (3 * n + 4) := by
    have hf := cnf_vars_flatMap_le (allFPairs n)
      (fun p => equivConj (ICSVar.f p.1 p.2)
        ((ICSVar.p p.1, true) ::
          ((List.range (p.2 - 1)).map fun d => (ICSVar.p (p.1 + 1 + d), false)) ++
          [(ICSVar.p (p.1 + p.2), true)])) (3 * n + 4) (fun p hp => by
      rw [vars_equivConj_le]
      have hmem := mem_allFPairs_iff.mp hp
      simp only [List.length_cons, List.length_append, List.length_map, List.length_range,
        List.length_nil]
      omega)
    exact le_trans hf (Nat.mul_le_mul_right _ (length_allFPairs_le n))
  have h2 : (clausesEq2 cfg T).vars.length ≤ n * n := vars_clausesEq2_le cfg T
  have h3 : (clausesEq3 cfg T).vars.length ≤ n * n * (9 * (n * n) + 1) := by
    have hf := cnf_vars_flatMap_le
      ((allFPairs n).filter fun p => decide (1 < p.2) && !(refCands cfg T p.1 p.2).isEmpty)
      (fun p => equivDisj (ICSVar.f p.1 p.2) (refCands cfg T p.1 p.2))
      (9 * (n * n) + 1) (fun p _ => by
        rw [vars_equivDisj]
        have hrc : (refCands cfg T p.1 p.2).length ≤ n + n + n * n :=
          length_refCands_le cfg T p.1 p.2
        omega)
    exact le_trans hf (Nat.mul_le_mul_right _
      (le_trans (List.length_filter_le _ _) (length_allFPairs_le n)))
  have h4 : (clausesEq4 cfg T).vars.length ≤ n * n * (18 * (n * n)) := by
    have hf := cnf_vars_flatMap_le ((allFPairs n).filter fun p => decide (1 < p.2))
      (fun p => sinzAtMostOne (refCands cfg T p.1 p.2) (fun idx => ICSVar.sinz p.1 p.2 idx))
      (18 * (n * n)) (fun p _ => by
        have hs := vars_sinzAtMostOne_le (refCands cfg T p.1 p.2)
          (fun idx => ICSVar.sinz p.1 p.2 idx)
        have hrc : (refCands cfg T p.1 p.2).length ≤ n + n + n * n :=
          length_refCands_le cfg T p.1 p.2
        omega)
    exact le_trans hf (Nat.mul_le_mul_right _
      (le_trans (List.length_filter_le _ _) (length_allFPairs_le n)))
  have h5 : (clausesEq5 cfg T).vars.length ≤ n * n * n * (6 * n + 10) := by
    have hf := cnf_vars_flatMap_le (allDref cfg T)
      (fun t => equivDisj (ICSVar.dref t.1 t.2.1 t.2.2) (drefSources cfg T t.1 t.2.1 t.2.2))
      (6 * n + 10) (fun t _ => by
        rw [vars_equivDisj]
        have hds := length_drefSources_le cfg T t.1 t.2.1 t.2.2
        omega)
    exact le_trans hf (Nat.mul_le_mul_right _ (length_allDref_le cfg T))
  have h6 : (clausesEq6 cfg T).vars.length ≤ n * n * (6 * n + 1) := by
    have hf := cnf_vars_flatMap_le (allQ cfg T)
      (fun p => equivDisj (ICSVar.q p.1 p.2) (qSources cfg T p.1 p.2))
      (6 * n + 1) (fun p _ => by
        rw [vars_equivDisj]
        have hqs := length_qSources_le cfg T p.1 p.2
        omega)
    exact le_trans hf (Nat.mul_le_mul_right _ (length_allQ_le cfg T))
  have h7 : (clausesEq7 cfg T).vars.length ≤ n * n * 4 := by
    have hf := cnf_vars_flatMap_le (allQ cfg T)
      (fun p => if cfg.includeEndBoundary then
        [[(ICSVar.q p.1 p.2, false), (ICSVar.p p.1, true)],
         [(ICSVar.q p.1 p.2, false), (ICSVar.p (p.1 + p.2), true)]]
        else [[(ICSVar.q p.1 p.2, false), (ICSVar.p p.1, true)]]) 4
      (fun _ _ => by simp [cfg, CNF.length_vars])
    exact le_trans hf (Nat.mul_le_mul_right _ (length_allQ_le cfg T))
  have h8 : (clausesEq8 cfg T).vars.length ≤ n * n * (2 * n) := by
    have hf := cnf_vars_flatMap_le (allQ cfg T)
      (fun p => ((List.range n).filter fun i'' => isValidRefB T i'' p.1 p.2).map fun i'' =>
        [(ICSVar.q p.1 p.2, false), (ICSVar.refB i'' p.1 p.2, false)]) (2 * n) (fun p _ => by
      rw [vars_map_const_len _ _ 2 (fun _ _ => rfl)]
      have hflt : ((List.range n).filter fun i'' => isValidRefB T i'' p.1 p.2).length ≤ n :=
        le_trans (List.length_filter_le _ _) (by simp)
      omega)
    exact le_trans hf (Nat.mul_le_mul_right _ (length_allQ_le cfg T))
  have h9 : (clausesEq9 cfg T).vars.length ≤ n * n * (2 * (n * n)) := by
    have hf := cnf_vars_flatMap_le (allQ cfg T)
      (fun p₁ => ((allQ cfg T).filter fun p₂ =>
          decide (p₁.1 < p₂.1 ∧ p₂.1 < p₁.1 + p₁.2 ∧ p₁.1 + p₁.2 < p₂.1 + p₂.2)).map fun p₂ =>
        [(ICSVar.q p₁.1 p₁.2, false), (ICSVar.q p₂.1 p₂.2, false)]) (2 * (n * n)) (fun p₁ _ => by
      rw [vars_map_const_len _ _ 2 (fun _ _ => rfl)]
      have hflt : ((allQ cfg T).filter fun p₂ =>
          decide (p₁.1 < p₂.1 ∧ p₂.1 < p₁.1 + p₁.2 ∧ p₁.1 + p₁.2 < p₂.1 + p₂.2)).length ≤
          n * n :=
        le_trans (List.length_filter_le _ _) (length_allQ_le cfg T)
      omega)
    exact le_trans hf (Nat.mul_le_mul_right _ (length_allQ_le cfg T))
  have h10 : (clausesEq10 cfg.includeDepthBound n).vars.length ≤ n * 2 :=
    vars_clausesEq10_le cfg.includeDepthBound n
  have h11 : (clausesEq11 n).vars.length ≤ n * (2 * n) := vars_clausesEq11_le n
  have h12 : (clausesEq12 n).vars.length ≤ (n - 1) * ((n + 1) * 6) := vars_clausesEq12_le n
  have h13 : (clausesEq13 n).vars.length ≤ n * n * ((n + 1) * (3 * n + 1)) := by
    have hf := cnf_vars_flatMap_le (allFPairs n)
      (fun p => (List.range (n + 1)).flatMap fun d =>
        equivDisj (ICSVar.depth p.1 p.2 d)
          ((List.range p.2).map fun off => ICSVar.depth (p.1 + off) 1 d))
      ((n + 1) * (3 * n + 1)) (fun p hp => by
        have hmem := mem_allFPairs_iff.mp hp
        have hinner := cnf_vars_flatMap_le (List.range (n + 1))
          (fun d => equivDisj (ICSVar.depth p.1 p.2 d)
            ((List.range p.2).map fun off => ICSVar.depth (p.1 + off) 1 d))
          (3 * n + 1) (fun d _ => by
            rw [vars_equivDisj, List.length_map, List.length_range]; omega)
        simpa [List.length_range] using hinner)
    exact le_trans hf (Nat.mul_le_mul_right _ (length_allFPairs_le n))
  have h14 : (clausesEq14 cfg T).vars.length ≤ n * n * n * (3 * n) := by
    have hf := cnf_vars_flatMap_le (allDref cfg T)
      (fun t => (List.range n).map fun k =>
        [(ICSVar.dref t.1 t.2.1 t.2.2, false), (ICSVar.depth t.2.2 1 (k + 1), true),
         (ICSVar.depth t.1 t.2.1 k, false)]) (3 * n)
      (fun _ _ => by rw [vars_map_const_len _ _ 3 (fun _ _ => rfl), List.length_range])
    exact le_trans hf (Nat.mul_le_mul_right _ (length_allDref_le cfg T))
  have hsoft : (softClauses cfg T).vars.length ≤ n + n * n * (n * n) := by
    have hs := vars_softClauses_le cfg T
    have hc : (allRefC cfg T).length ≤ n * n * (n * n) := length_allRefC_le cfg T
    omega
  have h12' : (n - 1) * ((n + 1) * 6) ≤ 6 * (n * n) := by
    have : (n - 1) * (n + 1) ≤ n * n := by
      rcases n with _ | m
      · omega
      · simp only [Nat.add_sub_cancel]; nlinarith
    nlinarith
  rw [hpow]
  nlinarith

end SizeBound

/-! ### Part 2: Completeness (`ValidReferenceStructure → icsMaxSAT`) -/

section Completeness

variable {α : Type*}

private def compressedDepth {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (k : Fin F.length) : ℕ :=
  (Finset.univ.filter fun t : Fin F.length => S.depth t < S.depth k).card

private theorem compressedDepth_lt_length {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (k : Fin F.length) :
    compressedDepth S k < F.length := by
  unfold compressedDepth
  have hsub : (Finset.univ.filter fun t : Fin F.length => S.depth t < S.depth k) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hmem : k ∈ Finset.univ.filter fun t : Fin F.length => S.depth t < S.depth k := by
      rw [heq]; exact Finset.mem_univ k
    simp at hmem
  simpa using Finset.card_lt_card hsub

private theorem compressedDepth_lt_of_lt {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {t k : Fin F.length} (h : S.depth t < S.depth k) :
    compressedDepth S t < compressedDepth S k := by
  unfold compressedDepth
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    omega
  · intro heq
    have hmem : t ∈ Finset.univ.filter fun u : Fin F.length => S.depth u < S.depth k := by
      simp [h]
    rw [← heq] at hmem
    simp at hmem

private theorem length_le_of_isFactorization {T : List α} {F : List (List α)}
    (hF : IsFactorization T F) : F.length ≤ T.length := by
  have hfac := (isFactorization_iff T F).mp hF
  rw [← hfac.1, List.length_flatten]
  have hge : ∀ L : List (List α), (∀ w ∈ L, w ≠ []) → L.length ≤ (L.map List.length).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons w tl ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hw : 0 < w.length := List.length_pos_of_ne_nil (hL w List.mem_cons_self)
      have htl := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
      omega
  exact hge F hfac.2.2

private theorem exists_factor_of_pos {T : List α} {F : List (List α)}
    (hF : IsFactorization T F) {pos : ℕ} (hpos : pos < T.length) :
    ∃ k : Fin F.length, factorStarts F k.1 ≤ pos ∧ pos < factorStarts F (k.1 + 1) := by
  set L := (List.range F.length).filter fun k => decide (factorStarts F k ≤ pos)
  have hL : ∀ k, k ∈ L ↔ k < F.length ∧ factorStarts F k ≤ pos := by intro k; simp [L]
  have hfac := (isFactorization_iff T F).mp hF
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hfac.2.1
  obtain ⟨_, hmem, hmax⟩ := foldl_max_spec L 0
  set k := L.foldl max 0
  have hk_lt : k < F.length ∧ factorStarts F k ≤ pos := by
    rcases hmem with h0 | hm
    · rw [h0]; exact ⟨hFpos, by simp⟩
    · exact (hL k).mp hm
  refine ⟨⟨k, hk_lt.1⟩, hk_lt.2, ?_⟩
  by_contra hge; push Not at hge
  by_cases hlt : k + 1 < F.length
  · have := hmax (k + 1) ((hL (k + 1)).mpr ⟨hlt, hge⟩); omega
  · have heq : k + 1 = F.length := by omega
    rw [heq, factorStarts_eq_length hF le_rfl] at hge; omega

private noncomputable def charDepthOf {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (pos : ℕ) : ℕ :=
  match (List.finRange F.length).find? fun k =>
      decide (factorStarts F k.1 ≤ pos ∧ pos < factorStarts F (k.1 + 1)) with
  | some k => compressedDepth S k
  | none => 0

private theorem charDepthOf_eq {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (k : Fin F.length) {pos : ℕ}
    (hp1 : factorStarts F k.1 ≤ pos) (hp2 : pos < factorStarts F (k.1 + 1)) :
    charDepthOf S pos = compressedDepth S k := by
  unfold charDepthOf
  cases hfind : (List.finRange F.length).find? (fun m =>
      decide (factorStarts F m.1 ≤ pos ∧ pos < factorStarts F (m.1 + 1))) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind k (List.mem_finRange k)
    simp [hp1, hp2] at hnone
  | some m =>
    have hm := List.find?_some hfind
    simp only [decide_eq_true_eq] at hm
    have hkm : m = k := by
      apply Fin.ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := factorStarts_le_of_le (F := F) (show m.1 + 1 ≤ k.1 by omega); omega
      · have := factorStarts_le_of_le (F := F) (show k.1 + 1 ≤ m.1 by omega); omega
    rw [hkm]

private noncomputable def assignCoreOf {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : ICSVar → Bool
  | .p i =>
      (List.range (F.length + 1)).any fun k => decide (factorStarts F k = i)
  | .f i ℓ =>
      (List.finRange F.length).any fun k =>
        decide (factorStarts F k.1 = i ∧ F[k.1].length = ℓ)
  | .refA i' i ℓ =>
      (List.finRange F.length).any fun k =>
        match S.ref k with
        | .typeA a _ =>
            decide (1 < F[k.1].length ∧ factorStarts F k.1 = i ∧ F[k.1].length = ℓ ∧
              factorStarts F a = i')
        | _ => false
  | .refB i' i ℓ =>
      (List.finRange F.length).any fun k =>
        match S.ref k with
        | .typeB a _ =>
            decide (1 < F[k.1].length ∧ factorStarts F k.1 = i ∧ F[k.1].length = ℓ ∧
              factorStarts F a = i')
        | _ => false
  | .refC i' ℓ' i ℓ =>
      (List.finRange F.length).any fun k =>
        match S.ref k with
        | .typeC a b _ =>
            decide (1 < F[k.1].length ∧ factorStarts F k.1 = i ∧ F[k.1].length = ℓ ∧
              factorStarts F a = i' ∧ factorStarts F (b + 1) - factorStarts F a = ℓ')
        | _ => false
  | .dref i' ℓ' i =>
      (List.finRange F.length).any fun k =>
        decide (1 < F[k.1].length ∧ factorStarts F k.1 = i ∧
          factorStarts F (S.ref k).leftIdx = i' ∧
          factorStarts F ((S.ref k).rightIdx k.1 + 1) - factorStarts F (S.ref k).leftIdx = ℓ')
  | .q i' ℓ' =>
      @decide (refCharIntervals F S.ref i' (i' + ℓ')) (Classical.propDecidable _)
  | .depth i ℓ d =>
      (List.range ℓ).any fun off => decide (d ≤ charDepthOf S (i + off))
  | .sinz _ _ _ => false

private noncomputable def assignOf [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : ICSVar → Bool
  | .sinz i ℓ idx =>
      let xs := refCands repairedMaxSATConfig T i ℓ
      @decide (∃ t, ∃ ht : t < xs.length, t ≤ idx ∧ assignCoreOf S (xs[t]'ht) = true)
        (Classical.propDecidable _)
  | v => assignCoreOf S v

private theorem assignOf_p_iff [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i : ℕ) :
    assignOf S (.p i) = true ↔ ∃ k ≤ F.length, factorStarts F k = i := by
  simp [assignOf, assignCoreOf]

private theorem assignOf_f_iff [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i ℓ : ℕ) :
    assignOf S (.f i ℓ) = true ↔
      ∃ k : Fin F.length, factorStarts F k.1 = i ∧ F[k.1].length = ℓ := by
  simp [assignOf, assignCoreOf]

private theorem assignOf_refA_iff [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i' i ℓ : ℕ) :
    assignOf S (.refA i' i ℓ) = true ↔
      ∃ k : Fin F.length, 1 < F[k.1].length ∧ factorStarts F k.1 = i ∧ F[k.1].length = ℓ ∧
        ∃ a b, S.ref k = .typeA a b ∧ factorStarts F a = i' := by
  simp only [assignOf, assignCoreOf, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, hk⟩
    cases hr : S.ref k with
    | typeA a b =>
      rw [hr] at hk; simp only [decide_eq_true_eq] at hk
      exact ⟨k, hk.1, hk.2.1, hk.2.2.1, a, b, hr, hk.2.2.2⟩
    | typeB _ _ => rw [hr] at hk; cases hk
    | typeC _ _ _ => rw [hr] at hk; cases hk
  · rintro ⟨k, hk, hsk, hlen, a, b, hr, ha⟩
    subst hlen; exact ⟨k, by rw [hr]; simp [hk, hsk, ha]⟩

private theorem assignOf_refB_iff [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i' i ℓ : ℕ) :
    assignOf S (.refB i' i ℓ) = true ↔
      ∃ k : Fin F.length, 1 < F[k.1].length ∧ factorStarts F k.1 = i ∧ F[k.1].length = ℓ ∧
        ∃ a r, S.ref k = .typeB a r ∧ factorStarts F a = i' := by
  simp only [assignOf, assignCoreOf, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, hk⟩
    cases hr : S.ref k with
    | typeA _ _ => rw [hr] at hk; cases hk
    | typeB a r =>
      rw [hr] at hk; simp only [decide_eq_true_eq] at hk
      exact ⟨k, hk.1, hk.2.1, hk.2.2.1, a, r, hr, hk.2.2.2⟩
    | typeC _ _ _ => rw [hr] at hk; cases hk
  · rintro ⟨k, hk, hsk, hlen, a, r, hr, ha⟩
    subst hlen; exact ⟨k, by rw [hr]; simp [hk, hsk, ha]⟩

private theorem assignOf_refC_iff [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i' ℓ' i ℓ : ℕ) :
    assignOf S (.refC i' ℓ' i ℓ) = true ↔
      ∃ k : Fin F.length, 1 < F[k.1].length ∧ factorStarts F k.1 = i ∧ F[k.1].length = ℓ ∧
        ∃ a b off, S.ref k = .typeC a b off ∧ factorStarts F a = i' ∧
          factorStarts F (b + 1) - factorStarts F a = ℓ' := by
  simp only [assignOf, assignCoreOf, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, hk⟩
    cases hr : S.ref k with
    | typeA _ _ => rw [hr] at hk; cases hk
    | typeB _ _ => rw [hr] at hk; cases hk
    | typeC a b off =>
      rw [hr] at hk; simp only [decide_eq_true_eq] at hk
      exact ⟨k, hk.1, hk.2.1, hk.2.2.1, a, b, off, hr, hk.2.2.2.1, hk.2.2.2.2⟩
  · rintro ⟨k, hk, hsk, hlen, a, b, off, hr, ha, hb⟩
    subst hlen ha; exact ⟨k, by rw [hr]; simp [hk, hsk, hb]⟩

private theorem assignOf_dref_iff [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i' ℓ' i : ℕ) :
    assignOf S (.dref i' ℓ' i) = true ↔
      ∃ k : Fin F.length, 1 < F[k.1].length ∧ factorStarts F k.1 = i ∧
        factorStarts F (S.ref k).leftIdx = i' ∧
        factorStarts F ((S.ref k).rightIdx k.1 + 1) - factorStarts F (S.ref k).leftIdx = ℓ' := by
  simp [assignOf, assignCoreOf]

private theorem assignOf_q_iff [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i' ℓ' : ℕ) :
    assignOf S (.q i' ℓ') = true ↔ refCharIntervals F S.ref i' (i' + ℓ') := by
  simp [assignOf, assignCoreOf]

private theorem assignOf_depth_iff [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i ℓ d : ℕ) :
    assignOf S (.depth i ℓ d) = true ↔ ∃ off < ℓ, d ≤ charDepthOf S (i + off) := by
  simp [assignOf, assignCoreOf]

private theorem assignOf_cand_of_k [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (k : Fin F.length) (hk : 1 < F[k.1].length) :
    ∃ w ∈ refCands repairedMaxSATConfig T (factorStarts F k.1) F[k.1].length,
      assignOf S w = true := by
  set n := T.length
  have hv := S.ref_valid k hk
  have hsk_le : factorStarts F k.1 + F[k.1].length ≤ n := by
    rw [← factorStarts_succ k.2]; exact factorStarts_le_length S.isFac _
  have hsk_slice : slice T (factorStarts F k.1) (factorStarts F k.1 + F[k.1].length) = F[k.1] := by
    rw [← factorStarts_succ k.2]; exact slice_factorStarts_single S.isFac k.2
  cases hr : S.ref k with
  | typeA a b =>
    rw [hr] at hv; dsimp only at hv
    have ha_lt : factorStarts F a < n :=
      lt_of_lt_of_le (factorStarts_strictMono S.isFac (by omega) (le_of_lt k.2))
        (factorStarts_le_length S.isFac k.1)
    have hlen_ab : factorStarts F a + F[k.1].length = factorStarts F (b + 1) := by
      have := congrArg List.length hv.2.2
      rw [length_slice (factorStarts_le_length S.isFac _)] at this
      have := factorStarts_le_of_le (F := F) (show a ≤ b + 1 by omega)
      omega
    have hvalA : isValidRefA T (factorStarts F a) (factorStarts F k.1) F[k.1].length = true := by
      rw [isValidRefA_eq_true_iff]
      refine ⟨by omega, hsk_le, ?_, ?_⟩
      · rw [hlen_ab]; exact factorStarts_le_of_le (by omega)
      · rw [hlen_ab, hsk_slice, hv.2.2]
    refine ⟨.refA (factorStarts F a) (factorStarts F k.1) F[k.1].length, ?_, ?_⟩
    · exact mem_refCands_iff.mpr (Or.inl ⟨factorStarts F a, ha_lt, hvalA, rfl⟩)
    · exact (assignOf_refA_iff S _ _ _).mpr ⟨k, hk, rfl, rfl, a, b, hr, rfl⟩
  | typeB a r =>
    rw [hr] at hv; dsimp only at hv
    have hsa_lt_sk : factorStarts F a < factorStarts F k.1 :=
      factorStarts_strictMono S.isFac (by omega) (le_of_lt k.2)
    have ha_lt : factorStarts F a < n :=
      lt_of_lt_of_le hsa_lt_sk (factorStarts_le_length S.isFac k.1)
    have hper_pos : 0 < factorStarts F k.1 - factorStarts F a := by omega
    have hlen_u : (slice T (factorStarts F a) (factorStarts F k.1)).length =
        factorStarts F k.1 - factorStarts F a :=
      length_slice (factorStarts_le_length S.isFac k.1)
    have hlen_F : F[k.1].length = (r - 1) * (factorStarts F k.1 - factorStarts F a) := by
      rw [hv.2.2.2, length_repeatStr, hlen_u]
    have hdiv : (factorStarts F k.1 - factorStarts F a) ∣ F[k.1].length :=
      ⟨r - 1, by rw [hlen_F, mul_comm]⟩
    have hq : F[k.1].length / (factorStarts F k.1 - factorStarts F a) = r - 1 := by
      rw [hlen_F, Nat.mul_div_cancel _ hper_pos]
    have hov : slice T (factorStarts F a) (factorStarts F a + F[k.1].length) =
        slice T (factorStarts F k.1) (factorStarts F k.1 + F[k.1].length) := by
      have hrep : slice T (factorStarts F k.1) (factorStarts F k.1 + F[k.1].length) =
          repeatStr (slice T (factorStarts F a) (factorStarts F k.1))
            (F[k.1].length / (factorStarts F k.1 - factorStarts F a)) := by
        rw [hq, hsk_slice, hv.2.2.2]
      exact (slice_eq_repeatStr_iff_overlap hsa_lt_sk hdiv hsk_le).mp hrep
    have hvalB : isValidRefB T (factorStarts F a) (factorStarts F k.1) F[k.1].length = true := by
      rw [isValidRefB_eq_true_iff]
      have hr1 : 2 ≤ r - 1 := by omega
      have hlt_add : factorStarts F k.1 < factorStarts F a + F[k.1].length := by
        have : 2 * (factorStarts F k.1 - factorStarts F a) ≤ F[k.1].length := by
          rw [hlen_F]; exact Nat.mul_le_mul_right _ hr1
        omega
      exact ⟨by omega, hsk_le, hsa_lt_sk, hlt_add, hdiv, hov⟩
    refine ⟨.refB (factorStarts F a) (factorStarts F k.1) F[k.1].length, ?_, ?_⟩
    · exact mem_refCands_iff.mpr (Or.inr (Or.inl ⟨factorStarts F a, ha_lt, hvalB, rfl⟩))
    · exact (assignOf_refB_iff S _ _ _).mpr ⟨k, hk, rfl, rfl, a, r, hr, rfl⟩
  | typeC a b off =>
    rw [hr] at hv; dsimp only at hv
    set i' := factorStarts F a
    set ℓ' := factorStarts F (b + 1) - factorStarts F a
    have ha_le_b1 : factorStarts F a ≤ factorStarts F (b + 1) :=
      factorStarts_le_of_le (by omega)
    have hb1_le : factorStarts F (b + 1) ≤ n := factorStarts_le_length S.isFac _
    have hi'_add : i' + ℓ' = factorStarts F (b + 1) := by omega
    have ha_lt : i' < n :=
      lt_of_lt_of_le (factorStarts_strictMono S.isFac (by omega) (by omega)) hb1_le
    have hℓ'_ge : 2 ≤ ℓ' := by have := hv.2.2.2.1; omega
    have hdisj : factorStarts F k.1 + F[k.1].length ≤ i' ∨ i' + ℓ' ≤ factorStarts F k.1 := by
      rw [← factorStarts_succ k.2, hi'_add]
      rcases hv.2.2.1 with hlt | hlt
      · exact Or.inl (factorStarts_le_of_le (by omega))
      · exact Or.inr (factorStarts_le_of_le (by omega))
    have hsub : isSubstrBool (slice T (factorStarts F k.1) (factorStarts F k.1 + F[k.1].length))
        (slice T i' (i' + ℓ')) = true := by
      rw [isSubstrBool_eq_true_iff]
      refine ⟨off, ?_, ?_⟩
      · rw [length_slice hsk_le, length_slice (by omega), hi'_add]; have := hv.2.2.2.1; omega
      · rw [hsk_slice, hi'_add]; exact hv.2.2.2.2.symm
    have hvalC : isValidRefC T i' ℓ' (factorStarts F k.1) F[k.1].length = true := by
      rw [isValidRefC_eq_true_iff]
      exact ⟨⟨by omega, hsk_le, hℓ'_ge, by omega, hdisj⟩, hsub⟩
    refine ⟨.refC i' ℓ' (factorStarts F k.1) F[k.1].length, ?_, ?_⟩
    · exact mem_refCands_iff.mpr (Or.inr (Or.inr
        ⟨i', ℓ', mem_allFPairs_iff.mpr ⟨ha_lt, by omega, by omega⟩, hvalC, rfl⟩))
    · exact (assignOf_refC_iff S _ _ _ _).mpr ⟨k, hk, rfl, rfl, a, b, off, hr, rfl, rfl⟩

private theorem assignOf_cand_unique [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i ℓ : ℕ) (v₁ v₂ : ICSVar)
    (hv1 : v₁ ∈ refCands repairedMaxSATConfig T i ℓ)
    (hv2 : v₂ ∈ refCands repairedMaxSATConfig T i ℓ)
    (hs1 : assignOf S v₁ = true) (hs2 : assignOf S v₂ = true) : v₁ = v₂ := by
  have hdec : ∀ v, v ∈ refCands repairedMaxSATConfig T i ℓ → assignOf S v = true →
      ∃ k : Fin F.length, factorStarts F k.1 = i ∧
        match S.ref k with
        | .typeA a _ => v = .refA (factorStarts F a) i ℓ
        | .typeB a _ => v = .refB (factorStarts F a) i ℓ
        | .typeC a b _ =>
            v = .refC (factorStarts F a) (factorStarts F (b + 1) - factorStarts F a) i ℓ := by
    intro v hv hs
    rw [mem_refCands_iff] at hv
    rcases hv with ⟨i', _, _, rfl⟩ | ⟨i', _, _, rfl⟩ | ⟨i', ℓ', _, _, rfl⟩
    · obtain ⟨k, _, hsk, _, a, b, hr, ha⟩ := (assignOf_refA_iff S _ _ _).mp hs
      exact ⟨k, hsk, by simp [hr, ha]⟩
    · obtain ⟨k, _, hsk, _, a, r, hr, ha⟩ := (assignOf_refB_iff S _ _ _).mp hs
      exact ⟨k, hsk, by simp [hr, ha]⟩
    · obtain ⟨k, _, hsk, _, a, b, off, hr, ha, hb⟩ := (assignOf_refC_iff S _ _ _ _).mp hs
      exact ⟨k, hsk, by simp [hr, ← ha, ← hb]⟩
  obtain ⟨k₁, hsk1, hm1⟩ := hdec v₁ hv1 hs1
  obtain ⟨k₂, hsk2, hm2⟩ := hdec v₂ hv2 hs2
  have hk : k₁ = k₂ :=
    Fin.ext (factorStarts_inj S.isFac (le_of_lt k₁.2) (le_of_lt k₂.2) (hsk1.trans hsk2.symm))
  subst hk
  cases hr : S.ref k₁ <;> rw [hr] at hm1 hm2 <;> exact hm1.trans hm2.symm

private theorem assignOf_dref_src [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i' ℓ' i : ℕ) :
    assignOf S (.dref i' ℓ' i) = true ↔
      ∃ w ∈ drefSources repairedMaxSATConfig T i' ℓ' i, assignOf S w = true := by
  set n := T.length
  constructor
  · intro hd
    obtain ⟨k, hk, hsk, hli, hri⟩ := (assignOf_dref_iff S _ _ _).mp hd
    obtain ⟨w, hw_mem, hw_t⟩ := assignOf_cand_of_k S k hk
    refine ⟨w, ?_, hw_t⟩
    have hsk_le : factorStarts F k.1 + F[k.1].length ≤ n := by
      rw [← factorStarts_succ k.2]; exact factorStarts_le_length S.isFac _
    have hv := S.ref_valid k hk
    rw [mem_refCands_iff] at hw_mem
    rcases hw_mem with ⟨j', _, hvalA, rfl⟩ | ⟨j', _, hvalB, rfl⟩ | ⟨j', m', _, hvalC, rfl⟩
    · obtain ⟨k', _, hsk', _, a, b, hr', ha'⟩ := (assignOf_refA_iff S _ _ _).mp hw_t
      have hkk : k' = k :=
        Fin.ext (factorStarts_inj S.isFac (le_of_lt k'.2) (le_of_lt k.2) hsk')
      subst k'
      rw [hr'] at hv hli hri
      simp only [FactorRef.leftIdx_typeA, FactorRef.rightIdx_typeA] at hli hri
      have hlen_ab : factorStarts F (b + 1) - factorStarts F a = F[k.1].length := by
        have := congrArg List.length hv.2.2
        rw [length_slice (factorStarts_le_length S.isFac _)] at this; omega
      have hj' : j' = i' := ha'.symm.trans hli
      have hm' : F[k.1].length = ℓ' := hlen_ab.symm.trans hri
      rw [← hj', ← hm']
      rw [hsk] at hvalA
      exact mem_drefSources_iff.mpr (Or.inl ⟨hvalA, by rw [hsk]⟩)
    · obtain ⟨k', _, hsk', _, a, r, hr', ha'⟩ := (assignOf_refB_iff S _ _ _).mp hw_t
      have hkk : k' = k :=
        Fin.ext (factorStarts_inj S.isFac (le_of_lt k'.2) (le_of_lt k.2) hsk')
      subst k'
      rw [hr'] at hv hli hri
      simp only [FactorRef.leftIdx_typeB, FactorRef.rightIdx_typeB] at hli hri
      have hksub : k.1 - 1 + 1 = k.1 := by omega
      rw [hksub] at hri
      have hj' : j' = i' := ha'.symm.trans hli
      have hadd : i' + ℓ' = i := by
        have := factorStarts_le_of_le (F := F) (show a ≤ k.1 by omega); omega
      subst hj'
      exact mem_drefSources_iff.mpr
        (Or.inr (Or.inl ⟨hadd, F[k.1].length, by omega, by simpa [hsk] using hvalB, by rw [hsk]⟩))
    · obtain ⟨k', _, hsk', _, a, b, off, hr', ha', hb'⟩ := (assignOf_refC_iff S _ _ _ _).mp hw_t
      have hkk : k' = k :=
        Fin.ext (factorStarts_inj S.isFac (le_of_lt k'.2) (le_of_lt k.2) hsk')
      subst k'
      rw [hr'] at hli hri
      simp only [FactorRef.leftIdx_typeC, FactorRef.rightIdx_typeC] at hli hri
      have hj' : j' = i' := ha'.symm.trans hli
      have hm' : m' = ℓ' := hb'.symm.trans hri
      subst hj' hm'
      exact mem_drefSources_iff.mpr
        (Or.inr (Or.inr ⟨F[k.1].length, by omega, by simpa [hsk] using hvalC, by rw [hsk]⟩))
  · rintro ⟨w, hw_mem, hw_t⟩
    rw [mem_drefSources_iff] at hw_mem
    rcases hw_mem with ⟨_, rfl⟩ | ⟨hadd, ℓ, _, _, rfl⟩ | ⟨ℓ, _, _, rfl⟩
    · obtain ⟨k, hk, hsk, hlen, a, b, hr, ha⟩ := (assignOf_refA_iff S _ _ _).mp hw_t
      have hv := S.ref_valid k hk; rw [hr] at hv; dsimp only at hv
      have hlen_ab : factorStarts F (b + 1) - factorStarts F a = ℓ' := by
        have := congrArg List.length hv.2.2
        rw [length_slice (factorStarts_le_length S.isFac _)] at this; omega
      exact (assignOf_dref_iff S _ _ _).mpr ⟨k, hk, hsk, by simp [hr, ha],
        by simp [hr, hlen_ab]⟩
    · obtain ⟨k, hk, hsk, _, a, r, hr, ha⟩ := (assignOf_refB_iff S _ _ _).mp hw_t
      have hv := S.ref_valid k hk; rw [hr] at hv; dsimp only at hv
      have hksub : k.1 - 1 + 1 = k.1 := by omega
      exact (assignOf_dref_iff S _ _ _).mpr ⟨k, hk, hsk, by simp [hr, ha],
        by simp [hr, hksub, ha, hsk]; omega⟩
    · obtain ⟨k, hk, hsk, _, a, b, off, hr, ha, hb⟩ := (assignOf_refC_iff S _ _ _ _).mp hw_t
      exact (assignOf_dref_iff S _ _ _).mpr ⟨k, hk, hsk, by simp [hr, ha],
        by simp [hr, hb]⟩

private theorem assignOf_q_src [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (i' ℓ' : ℕ) :
    assignOf S (.q i' ℓ') = true ↔
      ∃ w ∈ qSources repairedMaxSATConfig T i' ℓ', assignOf S w = true := by
  set n := T.length
  rw [assignOf_q_iff, refCharIntervals_iff]
  constructor
  · rintro ⟨a, b, hleaf, hi', hi'ℓ'⟩
    rw [refLeafIntervals_iff] at hleaf
    obtain ⟨k, hk, hm⟩ := hleaf
    have hsk_lt : factorStarts F k.1 < n :=
      lt_of_lt_of_le (factorStarts_strictMono S.isFac (Nat.lt_succ_self k.1) k.2)
        (factorStarts_le_length S.isFac _)
    cases hr : S.ref k with
    | typeA i₀ j₀ =>
      rw [hr] at hm; rcases hm with ⟨rfl, rfl⟩
      have hd : assignOf S (.dref i' ℓ' (factorStarts F k.1)) = true :=
        (assignOf_dref_iff S _ _ _).mpr ⟨k, hk, rfl, by simp [hr, hi'],
          by simp [hr]; omega⟩
      obtain ⟨w, hw, _⟩ := (assignOf_dref_src S _ _ _).mp hd
      exact ⟨.dref i' ℓ' (factorStarts F k.1),
        mem_qSources_iff.mpr (Or.inl ⟨factorStarts F k.1, hsk_lt, List.ne_nil_of_mem hw, rfl⟩), hd⟩
    | typeB i₀ r =>
      rw [hr] at hm
      have hv := S.ref_valid k hk; rw [hr] at hv; dsimp only at hv
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hksub : k.1 - 1 + 1 = k.1 := by omega
        have hd : assignOf S (.dref i' ℓ' (factorStarts F k.1)) = true :=
          (assignOf_dref_iff S _ _ _).mpr ⟨k, hk, rfl, by simp [hr, hi'],
            by simp [hr, hksub]; omega⟩
        obtain ⟨w, hw, _⟩ := (assignOf_dref_src S _ _ _).mp hd
        exact ⟨.dref i' ℓ' (factorStarts F k.1),
          mem_qSources_iff.mpr (Or.inl ⟨factorStarts F k.1, hsk_lt, List.ne_nil_of_mem hw, rfl⟩),
          hd⟩
      · obtain ⟨w, hw_mem, hw_t⟩ := assignOf_cand_of_k S k hk
        have hwb : w = .refB i' (factorStarts F k.1) F[k.1].length := by
          rw [mem_refCands_iff] at hw_mem
          rcases hw_mem with ⟨j', _, _, rfl⟩ | ⟨j', _, _, rfl⟩ | ⟨j', m', _, _, rfl⟩
          · obtain ⟨k', _, hsk', _, _, _, hr', _⟩ := (assignOf_refA_iff S _ _ _).mp hw_t
            have : k' = k :=
              Fin.ext (factorStarts_inj S.isFac (le_of_lt k'.2) (le_of_lt k.2) hsk')
            subst k'; rw [hr] at hr'; cases hr'
          · obtain ⟨k', _, hsk', _, a', _, hr', ha'⟩ := (assignOf_refB_iff S _ _ _).mp hw_t
            have : k' = k :=
              Fin.ext (factorStarts_inj S.isFac (le_of_lt k'.2) (le_of_lt k.2) hsk')
            subst k'; rw [hr] at hr'; injection hr' with ha_eq _; subst ha_eq
            rw [← ha', hi']
          · obtain ⟨k', _, hsk', _, _, _, _, hr', _, _⟩ := (assignOf_refC_iff S _ _ _ _).mp hw_t
            have : k' = k :=
              Fin.ext (factorStarts_inj S.isFac (le_of_lt k'.2) (le_of_lt k.2) hsk')
            subst k'; rw [hr] at hr'; cases hr'
        subst hwb
        have hvalB : isValidRefB T i' (factorStarts F k.1) F[k.1].length = true := by
          rw [mem_refCands_iff] at hw_mem
          rcases hw_mem with ⟨_, _, _, h⟩ | ⟨j', _, hvb, h⟩ | ⟨_, _, _, _, h⟩
          · cases h
          · injection h with hj; subst hj; exact hvb
          · cases h
        have hlt1 : i' < factorStarts F k.1 := by
          rw [hi']; exact factorStarts_strictMono S.isFac (by omega) (le_of_lt k.2)
        have hlt2 : factorStarts F k.1 < i' + ℓ' := by
          rw [hi'ℓ', factorStarts_succ k.2]; omega
        have hsub : ℓ' - (factorStarts F k.1 - i') = F[k.1].length := by
          rw [factorStarts_succ k.2] at hi'ℓ'; omega
        refine ⟨.refB i' (factorStarts F k.1) (ℓ' - (factorStarts F k.1 - i')), ?_, ?_⟩
        · exact mem_qSources_iff.mpr
            (Or.inr ⟨factorStarts F k.1, hsk_lt, hlt1, hlt2, by rwa [hsub], rfl⟩)
        · rwa [hsub]
    | typeC i₀ j₀ off =>
      rw [hr] at hm; rcases hm with ⟨rfl, rfl⟩
      have hd : assignOf S (.dref i' ℓ' (factorStarts F k.1)) = true :=
        (assignOf_dref_iff S _ _ _).mpr ⟨k, hk, rfl, by simp [hr, hi'],
          by simp [hr]; omega⟩
      obtain ⟨w, hw, _⟩ := (assignOf_dref_src S _ _ _).mp hd
      exact ⟨.dref i' ℓ' (factorStarts F k.1),
        mem_qSources_iff.mpr (Or.inl ⟨factorStarts F k.1, hsk_lt, List.ne_nil_of_mem hw, rfl⟩), hd⟩
  · rintro ⟨w, hw_mem, hw_t⟩
    rw [mem_qSources_iff] at hw_mem
    rcases hw_mem with ⟨i, _, _, rfl⟩ | ⟨i, _, hi'i, hi_lt, _, rfl⟩
    · obtain ⟨k, hk, _, hli, hri⟩ := (assignOf_dref_iff S _ _ _).mp hw_t
      have hv := S.ref_valid k hk
      cases hr : S.ref k with
      | typeA a b =>
        rw [hr] at hv hli hri
        simp only [FactorRef.leftIdx_typeA, FactorRef.rightIdx_typeA] at hli hri
        have hle := factorStarts_le_of_le (F := F) (show a ≤ b + 1 by omega)
        exact ⟨a, b + 1, (refLeafIntervals_iff _ _ _ _).mpr ⟨k, hk, by simp [hr]⟩,
          hli.symm, by omega⟩
      | typeB a r =>
        rw [hr] at hv hli hri
        simp only [FactorRef.leftIdx_typeB, FactorRef.rightIdx_typeB] at hli hri
        have hksub : k.1 - 1 + 1 = k.1 := by omega
        rw [hksub] at hri
        have hle := factorStarts_le_of_le (F := F) (show a ≤ k.1 by omega)
        exact ⟨a, k.1, (refLeafIntervals_iff _ _ _ _).mpr ⟨k, hk, by simp [hr]⟩,
          hli.symm, by omega⟩
      | typeC a b off =>
        rw [hr] at hv hli hri
        simp only [FactorRef.leftIdx_typeC, FactorRef.rightIdx_typeC] at hli hri
        have hle := factorStarts_le_of_le (F := F) (show a ≤ b + 1 by omega)
        exact ⟨a, b + 1, (refLeafIntervals_iff _ _ _ _).mpr ⟨k, hk, by simp [hr]⟩,
          hli.symm, by omega⟩
    · obtain ⟨k, hk, hsk, hlen, a, r, hr, ha⟩ := (assignOf_refB_iff S _ _ _).mp hw_t
      refine ⟨a, k.1 + 1, (refLeafIntervals_iff _ _ _ _).mpr ⟨k, hk, by simp [hr]⟩,
        ha.symm, ?_⟩
      rw [factorStarts_succ k.2, hsk, hlen]; omega

private theorem assignOf_eval_part1 [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    (clausesBoundary T.length).eval (assignOf S) = true ∧
    (clausesEq1 T.length).eval (assignOf S) = true ∧
    (clausesEq2 repairedMaxSATConfig T).eval (assignOf S) = true ∧
    (clausesEq3 repairedMaxSATConfig T).eval (assignOf S) = true ∧
    (clausesEq4 repairedMaxSATConfig T).eval (assignOf S) = true := by
  set n := T.length
  set σ := assignOf S
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_clausesBoundary_iff]
    exact ⟨(assignOf_p_iff S 0).mpr ⟨0, Nat.zero_le _, factorStarts_zero F⟩,
      (assignOf_p_iff S n).mpr ⟨F.length, le_rfl, factorStarts_eq_length S.isFac le_rfl⟩⟩
  · rw [eval_clausesEq1_iff]
    intro ⟨i, ℓ⟩ hp
    have hpair := mem_allFPairs_iff.mp hp
    rw [assignOf_f_iff]
    constructor
    · rintro ⟨k, rfl, rfl⟩ l hl
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at hl
      rcases hl with (rfl | ⟨d, hd, rfl⟩) | rfl
      · exact (assignOf_p_iff S _).mpr ⟨k.1, le_of_lt k.2, rfl⟩
      · exact Bool.eq_false_iff.mpr fun htrue => by
          obtain ⟨m, hm, hsm⟩ := (assignOf_p_iff S _).mp htrue
          by_cases hle : m ≤ k.1
          · have := factorStarts_le_of_le (F := F) hle; omega
          · have := factorStarts_le_of_le (F := F) (show k.1 + 1 ≤ m by omega)
            rw [factorStarts_succ k.2] at this; omega
      · exact (assignOf_p_iff S _).mpr ⟨k.1 + 1, k.2, factorStarts_succ k.2⟩
    · intro hall
      have hp_i := (assignOf_p_iff S i).mp (hall (.p i, true) (by simp))
      have hp_e := (assignOf_p_iff S (i + ℓ)).mp (hall (.p (i + ℓ), true) (by simp))
      obtain ⟨k₁, hk₁, hsk1⟩ := hp_i
      obtain ⟨k₂, hk₂, hsk2⟩ := hp_e
      have hk12 : k₁ < k₂ := (factorStarts_lt_iff S.isFac hk₂).mp (by omega)
      have hstep : k₂ = k₁ + 1 := by
        by_contra hne
        have hlt1 : k₁ + 1 < k₂ := by omega
        have hs1 : factorStarts F k₁ < factorStarts F (k₁ + 1) :=
          factorStarts_strictMono S.isFac (Nat.lt_succ_self _) (by omega)
        have hs2 : factorStarts F (k₁ + 1) < factorStarts F k₂ :=
          factorStarts_strictMono S.isFac hlt1 hk₂
        have hmid := hall (.p (factorStarts F (k₁ + 1)), false) (by
          simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
            List.not_mem_nil, or_false]
          exact Or.inl (Or.inr ⟨factorStarts F (k₁ + 1) - (i + 1), by omega, by
            congr 2; omega⟩))
        have htrue : σ (.p (factorStarts F (k₁ + 1))) = true :=
          (assignOf_p_iff S _).mpr ⟨k₁ + 1, by omega, rfl⟩
        rw [htrue] at hmid; cases hmid
      refine ⟨⟨k₁, by omega⟩, hsk1, ?_⟩
      have := factorStarts_succ (F := F) (show k₁ < F.length by omega)
      rw [hstep] at hsk2; dsimp only; omega
  · rw [eval_clausesEq2_iff]
    rintro ⟨i, ℓ⟩ _ hℓ hemp
    rw [List.isEmpty_iff] at hemp
    cases hval : σ (.f i ℓ) with
    | false => rfl
    | true =>
      obtain ⟨k, rfl, rfl⟩ := (assignOf_f_iff S i ℓ).mp hval
      obtain ⟨w, hw, _⟩ := assignOf_cand_of_k S k hℓ
      rw [hemp] at hw; simp at hw
  · rw [eval_clausesEq3_iff]
    rintro ⟨i, ℓ⟩ _ hℓ _
    constructor
    · intro hf
      obtain ⟨k, rfl, rfl⟩ := (assignOf_f_iff S i ℓ).mp hf
      exact assignOf_cand_of_k S k hℓ
    · rintro ⟨w, hw_mem, hw_t⟩
      rw [mem_refCands_iff] at hw_mem
      rcases hw_mem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · obtain ⟨k, _, hsk, hlen, _, _, _, _⟩ := (assignOf_refA_iff S _ _ _).mp hw_t
        exact (assignOf_f_iff S _ _).mpr ⟨k, hsk, hlen⟩
      · obtain ⟨k, _, hsk, hlen, _, _, _, _⟩ := (assignOf_refB_iff S _ _ _).mp hw_t
        exact (assignOf_f_iff S _ _).mpr ⟨k, hsk, hlen⟩
      · obtain ⟨k, _, hsk, hlen, _, _, _, _, _, _⟩ := (assignOf_refC_iff S _ _ _ _).mp hw_t
        exact (assignOf_f_iff S _ _).mpr ⟨k, hsk, hlen⟩
  · rw [eval_clausesEq4_iff]
    rintro ⟨i, ℓ⟩ _ _
    refine sinzAtMostOne_complete (fun a b ha hb hab hsa hsb => ?_) (fun j _ => ?_)
    · have heq := assignOf_cand_unique S i ℓ _ _ (List.getElem_mem ha) (List.getElem_mem hb)
        hsa hsb
      have hij := (List.Nodup.getElem_inj_iff (nodup_refCands repairedMaxSATConfig T i ℓ)).mp heq
      omega
    · have hcore : ∀ v ∈ refCands repairedMaxSATConfig T i ℓ, assignCoreOf S v = σ v := by
        intro v hv
        rw [mem_refCands_iff] at hv
        rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
      change (let xs := refCands repairedMaxSATConfig T i ℓ;
        @decide (∃ t, ∃ ht : t < xs.length, t ≤ j ∧ assignCoreOf S (xs[t]'ht) = true)
          (Classical.propDecidable _)) = _
      dsimp only
      congr 1
      apply propext
      constructor
      · rintro ⟨t, ht, htj, hst⟩
        exact ⟨t, ht, htj, by rwa [← hcore _ (List.getElem_mem ht)]⟩
      · rintro ⟨t, ht, htj, hst⟩
        exact ⟨t, ht, htj, by rwa [hcore _ (List.getElem_mem ht)]⟩

private theorem assignOf_eval_part2 [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    (clausesEq5 repairedMaxSATConfig T).eval (assignOf S) = true ∧
    (clausesEq6 repairedMaxSATConfig T).eval (assignOf S) = true ∧
    (clausesEq7 repairedMaxSATConfig T).eval (assignOf S) = true ∧
    (clausesEq8 repairedMaxSATConfig T).eval (assignOf S) = true ∧
    (clausesEq9 repairedMaxSATConfig T).eval (assignOf S) = true := by
  set σ := assignOf S
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_clausesEq5_iff]
    rintro ⟨i', ℓ', i⟩ _
    exact assignOf_dref_src S i' ℓ' i
  · rw [eval_clausesEq6_iff]
    rintro ⟨i', ℓ'⟩ _
    exact assignOf_q_src S i' ℓ'
  · rw [eval_clausesEq7_true_iff repairedMaxSATConfig_includeEndBoundary]
    rintro ⟨i', ℓ'⟩ _
    by_cases hq : σ (.q i' ℓ') = true
    · obtain ⟨a, b, hleaf, hi', hi'ℓ'⟩ :=
        (refCharIntervals_iff _ _ _ _).mp ((assignOf_q_iff S _ _).mp hq)
      have hab : a ≤ F.length ∧ b ≤ F.length := by
        rw [refLeafIntervals_iff] at hleaf
        obtain ⟨k, hk, hm⟩ := hleaf
        have hv := S.ref_valid k hk
        cases hr : S.ref k <;> rw [hr] at hv hm <;> dsimp only at hv hm
        · rcases hm with ⟨rfl, rfl⟩; omega
        · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · rcases hm with ⟨rfl, rfl⟩; omega
      exact ⟨Or.inr ((assignOf_p_iff S _).mpr ⟨a, hab.1, hi'.symm⟩),
        Or.inr ((assignOf_p_iff S _).mpr ⟨b, hab.2, hi'ℓ'.symm⟩)⟩
    · have hqf : σ (.q i' ℓ') = false := Bool.eq_false_iff.mpr hq
      exact ⟨Or.inl hqf, Or.inl hqf⟩
  · rw [eval_clausesEq8_iff]
    rintro ⟨i', ℓ'⟩ _ i'' _ _
    by_cases hB : σ (.refB i'' i' ℓ') = true
    · left
      cases hq : σ (.q i' ℓ') with
      | false => rfl
      | true =>
        obtain ⟨k, hk, hsk, hlen, a, r, hr, _⟩ := (assignOf_refB_iff S _ _ _).mp hB
        have hci := (assignOf_q_iff S _ _).mp hq
        rw [← hsk, ← hlen, ← factorStarts_succ k.2] at hci
        exact False.elim (S.typeB_not_mem k hk (by rw [hr]; rfl) hci)
    · exact Or.inr (Bool.eq_false_iff.mpr hB)
  · rw [eval_clausesEq9_iff]
    rintro ⟨i₁, ℓ₁⟩ _ ⟨i₂, ℓ₂⟩ _ hcross
    by_cases h1 : σ (.q i₁ ℓ₁) = true
    · right
      cases h2 : σ (.q i₂ ℓ₂) with
      | false => rfl
      | true =>
        have hnc := S.laminar i₁ (i₁ + ℓ₁) i₂ (i₂ + ℓ₂)
          ((assignOf_q_iff S _ _).mp h1) ((assignOf_q_iff S _ _).mp h2)
        rw [ParseTree.nonCrossing_iff] at hnc
        omega
    · exact Or.inl (Bool.eq_false_iff.mpr h1)

private theorem assignOf_eval_part3 [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    (clausesEq10 true T.length).eval (assignOf S) = true ∧
    (clausesEq11 T.length).eval (assignOf S) = true ∧
    (clausesEq12 T.length).eval (assignOf S) = true ∧
    (clausesEq13 T.length).eval (assignOf S) = true ∧
    (clausesEq14 repairedMaxSATConfig T).eval (assignOf S) = true := by
  set n := T.length
  set σ := assignOf S
  have hlen_le : F.length ≤ n := length_le_of_isFactorization S.isFac
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_clausesEq10_true_iff]
    intro i hi
    refine ⟨(assignOf_depth_iff S i 1 0).mpr ⟨0, by omega, Nat.zero_le _⟩, ?_⟩
    cases hval : σ (.depth i 1 n) with
    | false => rfl
    | true =>
      obtain ⟨off, hoff, hle⟩ := (assignOf_depth_iff S i 1 n).mp hval
      have ho : off = 0 := by omega
      subst ho
      obtain ⟨k, hk1, hk2⟩ := exists_factor_of_pos S.isFac hi
      rw [Nat.add_zero, charDepthOf_eq S k hk1 hk2] at hle
      have hlt := compressedDepth_lt_length S k
      omega
  · rw [eval_clausesEq11_iff]
    intro i _ k _
    by_cases ht : σ (.depth i 1 (k + 1)) = true
    · right
      obtain ⟨off, hoff, hle⟩ := (assignOf_depth_iff S i 1 (k + 1)).mp ht
      exact (assignOf_depth_iff S i 1 k).mpr ⟨off, hoff, by omega⟩
    · exact Or.inl (Bool.eq_false_iff.mpr ht)
  · rw [eval_clausesEq12_iff]
    intro k hk d _
    by_cases hp : σ (.p (k + 1)) = true
    · exact ⟨Or.inl hp, Or.inl hp⟩
    · obtain ⟨m, hm1, hm2⟩ := exists_factor_of_pos S.isFac (show k < n by omega)
      have hm3 : k + 1 < factorStarts F (m.1 + 1) := by
        by_contra hge
        have heq : factorStarts F (m.1 + 1) = k + 1 := by omega
        exact hp ((assignOf_p_iff S _).mpr ⟨m.1 + 1, m.2, heq⟩)
      have hcd : charDepthOf S (k + 1) = charDepthOf S k := by
        rw [charDepthOf_eq S m (by omega) hm3, charDepthOf_eq S m hm1 hm2]
      constructor
      · by_cases h1 : σ (.depth (k + 1) 1 d) = true
        · right; right
          obtain ⟨off, hoff, hle⟩ := (assignOf_depth_iff S (k + 1) 1 d).mp h1
          have ho : off = 0 := by omega
          subst ho; rw [Nat.add_zero, hcd] at hle
          exact (assignOf_depth_iff S k 1 d).mpr ⟨0, by omega, by simpa using hle⟩
        · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr h1))
      · by_cases h1 : σ (.depth k 1 d) = true
        · right; right
          obtain ⟨off, hoff, hle⟩ := (assignOf_depth_iff S k 1 d).mp h1
          have ho : off = 0 := by omega
          subst ho; rw [Nat.add_zero, ← hcd] at hle
          exact (assignOf_depth_iff S (k + 1) 1 d).mpr ⟨0, by omega, by simpa using hle⟩
        · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr h1))
  · rw [eval_clausesEq13_iff]
    rintro ⟨i, ℓ⟩ _ d _
    rw [assignOf_depth_iff]
    constructor
    · rintro ⟨off, hoff, hle⟩
      exact ⟨off, hoff, (assignOf_depth_iff S _ 1 d).mpr ⟨0, by omega, by simpa⟩⟩
    · rintro ⟨off, hoff, hd⟩
      obtain ⟨o, ho, hle⟩ := (assignOf_depth_iff S _ 1 d).mp hd
      have ho0 : o = 0 := by omega
      subst ho0; exact ⟨off, hoff, by simpa using hle⟩
  · rw [eval_clausesEq14_iff]
    rintro ⟨i', ℓ', i⟩ _ d _
    by_cases hd : σ (.dref i' ℓ' i) = true
    · by_cases hdep : σ (.depth i' ℓ' d) = true
      · right; left
        obtain ⟨k, hk, hsk, hli, hri⟩ := (assignOf_dref_iff S _ _ _).mp hd
        obtain ⟨off, hoff, hle⟩ := (assignOf_depth_iff S i' ℓ' d).mp hdep
        have hv := S.ref_valid k hk
        have hle_i' : i' + ℓ' ≤ factorStarts F ((S.ref k).rightIdx k.1 + 1) := by
          have : factorStarts F (S.ref k).leftIdx ≤
              factorStarts F ((S.ref k).rightIdx k.1 + 1) := by
            cases hr : S.ref k with
            | typeA _ _ =>
              rw [hr] at hv; simp only [FactorRef.leftIdx_typeA, FactorRef.rightIdx_typeA]
              exact factorStarts_le_of_le (by omega)
            | typeB _ _ =>
              rw [hr] at hv; simp only [FactorRef.leftIdx_typeB, FactorRef.rightIdx_typeB]
              exact factorStarts_le_of_le (by omega)
            | typeC _ _ _ =>
              rw [hr] at hv; simp only [FactorRef.leftIdx_typeC, FactorRef.rightIdx_typeC]
              exact factorStarts_le_of_le (by omega)
          omega
        have hpos_lt : i' + off < n :=
          lt_of_lt_of_le (by omega) (factorStarts_le_length S.isFac ((S.ref k).rightIdx k.1 + 1))
        obtain ⟨t, ht1, ht2⟩ := exists_factor_of_pos S.isFac hpos_lt
        have hti1 : (S.ref k).leftIdx ≤ t.1 := by
          by_contra hlt; push Not at hlt
          have := factorStarts_le_of_le (F := F) (show t.1 + 1 ≤ (S.ref k).leftIdx by omega)
          omega
        have hti2 : t.1 ≤ (S.ref k).rightIdx k.1 := by
          by_contra hgt; push Not at hgt
          have := factorStarts_le_of_le (F := F)
            (show (S.ref k).rightIdx k.1 + 1 ≤ t.1 by omega)
          omega
        have hlt_dep := compressedDepth_lt_of_lt S (S.depth_gt k hk t hti1 hti2)
        rw [charDepthOf_eq S t ht1 ht2] at hle
        have hcd_i : charDepthOf S i = compressedDepth S k := by
          rw [← hsk]
          exact charDepthOf_eq S k le_rfl (by rw [factorStarts_succ k.2]; omega)
        exact (assignOf_depth_iff S i 1 (d + 1)).mpr
          ⟨0, by omega, by simp only [Nat.add_zero]; rw [hcd_i]; omega⟩
      · exact Or.inr (Or.inr (Bool.eq_false_iff.mpr hdep))
    · exact Or.inl (Bool.eq_false_iff.mpr hd)

private theorem assignOf_soft_count [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    (softClauses repairedMaxSATConfig T).countUnsat (assignOf S) = F.length + S.numTypeC := by
  classical
  set n := T.length
  set σ := assignOf S
  set cfg := repairedMaxSATConfig (α := α)
  rw [countUnsat_softClauses]
  have hp_count : (List.range n).countP (fun i => assignOf S (.p i)) = F.length := by
    rw [List.countP_eq_length_filter]
    have hcard : ((List.range n).filter fun i => assignOf S (.p i)).toFinset.card =
        ((List.range n).filter fun i => assignOf S (.p i)).length :=
      List.toFinset_card_of_nodup (List.nodup_range.filter _)
    rw [← hcard]
    have heq : ((List.range n).filter fun i => assignOf S (.p i)).toFinset =
        Finset.univ.image (fun k : Fin F.length => factorStarts F k.1) := by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image,
        Finset.mem_univ, true_and, assignOf_p_iff]
      constructor
      · rintro ⟨hi, k, hk, rfl⟩
        have hklt : k < F.length := by
          by_contra hge
          have : k = F.length := by omega
          subst this; rw [factorStarts_eq_length S.isFac le_rfl] at hi; omega
        exact ⟨⟨k, hklt⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        refine ⟨?_, k.1, le_of_lt k.2, rfl⟩
        exact lt_of_lt_of_le (factorStarts_strictMono S.isFac (Nat.lt_succ_self _) k.2)
          (factorStarts_le_length S.isFac _)
    rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ hEq =>
      Fin.ext (factorStarts_inj S.isFac (le_of_lt k₁.2) (le_of_lt k₂.2) hEq))]
    simp
  have hC_count : (allRefC cfg T).countP (fun t => assignOf S (.refC t.1 t.2.1 t.2.2.1 t.2.2.2)) =
      S.numTypeC := by
    rw [List.countP_eq_length_filter]
    have hcard : ((allRefC cfg T).filter fun t =>
        assignOf S (.refC t.1 t.2.1 t.2.2.1 t.2.2.2)).toFinset.card =
        ((allRefC cfg T).filter fun t => assignOf S (.refC t.1 t.2.1 t.2.2.1 t.2.2.2)).length :=
      List.toFinset_card_of_nodup ((nodup_allRefC cfg T).filter _)
    rw [← hcard]
    let g : Fin F.length → ℕ × ℕ × ℕ × ℕ := fun k =>
      match S.ref k with
      | .typeC a b _ =>
          (factorStarts F a, factorStarts F (b + 1) - factorStarts F a,
            factorStarts F k.1, F[k.1].length)
      | _ => (0, 0, 0, 0)
    let sc : Finset (Fin F.length) :=
      Finset.univ.filter fun k : Fin F.length => 1 < F[k.1].length ∧ (S.ref k).isTypeC = true
    have heq : ((allRefC cfg T).filter fun t =>
        assignOf S (.refC t.1 t.2.1 t.2.2.1 t.2.2.2)).toFinset = sc.image g := by
      ext ⟨i', ℓ', i, ℓ⟩
      simp only [List.mem_toFinset, List.mem_filter, mem_allRefC_iff, assignOf_refC_iff,
        Finset.mem_image, sc, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, k, hk, rfl, rfl, a, b, off, hr, rfl, rfl⟩
        exact ⟨k, ⟨hk, by rw [hr]; rfl⟩, by simp [g, hr]⟩
      · rintro ⟨k, ⟨hk, hC⟩, hgk⟩
        cases hr : S.ref k with
        | typeA _ _ => rw [hr] at hC; cases hC
        | typeB _ _ => rw [hr] at hC; cases hC
        | typeC a b off =>
          simp only [g, hr, Prod.mk.injEq] at hgk
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hgk
          obtain ⟨w, hw_mem, hw_t⟩ := assignOf_cand_of_k S k hk
          have hwb : w = .refC (factorStarts F a) (factorStarts F (b + 1) - factorStarts F a)
              (factorStarts F k.1) F[k.1].length := by
            rw [mem_refCands_iff] at hw_mem
            rcases hw_mem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨j', m', _, _, rfl⟩
            · obtain ⟨k', _, hsk', _, _, _, hr', _⟩ := (assignOf_refA_iff S _ _ _).mp hw_t
              have : k' = k :=
                Fin.ext (factorStarts_inj S.isFac (le_of_lt k'.2) (le_of_lt k.2) hsk')
              subst k'; rw [hr] at hr'; cases hr'
            · obtain ⟨k', _, hsk', _, _, _, hr', _⟩ := (assignOf_refB_iff S _ _ _).mp hw_t
              have : k' = k :=
                Fin.ext (factorStarts_inj S.isFac (le_of_lt k'.2) (le_of_lt k.2) hsk')
              subst k'; rw [hr] at hr'; cases hr'
            · obtain ⟨k', _, hsk', _, a', b', off', hr', ha', hb'⟩ :=
                (assignOf_refC_iff S _ _ _ _).mp hw_t
              have : k' = k :=
                Fin.ext (factorStarts_inj S.isFac (le_of_lt k'.2) (le_of_lt k.2) hsk')
              subst k'; rw [hr] at hr'; injection hr' with h1 h2 _; subst h1 h2
              rw [← ha', ← hb']
          subst hwb
          rw [mem_refCands_iff] at hw_mem
          rcases hw_mem with ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨j', m', hmemp, hvalC, hc⟩
          · cases hc
          · cases hc
          · injection hc with hj hm _ _; subst hj hm
            have hp1 := mem_allFPairs_iff.mp hmemp
            have hsk_lt : factorStarts F k.1 < n :=
              lt_of_lt_of_le (factorStarts_strictMono S.isFac (Nat.lt_succ_self _) k.2)
                (factorStarts_le_length S.isFac _)
            have hsk_le : factorStarts F k.1 + F[k.1].length ≤ n := by
              rw [← factorStarts_succ k.2]; exact factorStarts_le_length S.isFac _
            exact ⟨⟨hp1.1, hp1.2.1, hp1.2.2, hsk_lt, by omega, hsk_le, hvalC⟩,
              k, hk, rfl, rfl, a, b, off, hr, rfl, rfl⟩
    rw [heq, Finset.card_image_of_injOn]
    · rw [ValidReferenceStructure.numTypeC_eq_card]
      exact congrArg Finset.card (by ext k; simp [sc])
    · intro k₁ hk1 k₂ hk2 hEq
      simp only [Finset.mem_coe, sc, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      cases hr1 : S.ref k₁ <;> rw [hr1] at hk1
      · cases hk1.2
      · cases hk1.2
      · cases hr2 : S.ref k₂ <;> rw [hr2] at hk2
        · cases hk2.2
        · cases hk2.2
        · simp only [g, hr1, hr2, Prod.mk.injEq] at hEq
          exact Fin.ext (factorStarts_inj S.isFac (le_of_lt k₁.2) (le_of_lt k₂.2) hEq.2.2.1)
  rw [hp_count, hC_count]

/-- **Completeness of `icsMaxSAT`**: every `ValidReferenceStructure T F` yields an assignment
satisfying `(icsMaxSAT T).hard` with soft unsatisfied count `F.length + S.numTypeC`. -/
theorem icsMaxSAT_of_validRefStructure [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    ∃ σ : ICSVar → Bool,
      (icsMaxSAT T).hard.eval σ = true ∧
      (icsMaxSAT T).soft.countUnsat σ = F.length + S.numTypeC := by
  refine ⟨assignOf S, ?_, assignOf_soft_count S⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := assignOf_eval_part1 S
  obtain ⟨h5, h6, h7, h8, h9⟩ := assignOf_eval_part2 S
  obtain ⟨h10, h11, h12, h13, h14⟩ := assignOf_eval_part3 S
  simp only [icsMaxSAT_hard, buildICSMaxSAT_hard, repairedMaxSATConfig_includeDepthBound,
    CNF.eval_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩

end Completeness

end Papers.arxiv_2509_11602
