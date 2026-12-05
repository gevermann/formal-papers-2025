module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.Families
import Mathlib.Tactic.IntervalCases

/-!
# Kernel-Verified Sporadic Long-Refinement Graphs and Source-Note Witnesses

This module proves `IsLongRefinement` and `degreeSet` for `graphDeg13`, all `19` sporadic `{2, 4}`
templates `sporadicDeg24`, all `18` sporadic `{3, 4}` templates `sporadicDeg34`, the `4` fixed
`{2, 3}` strings (`evenLR23_1`, `oddLR23_1`, `oddLR23_2_base`, `oddLR23_3_base`), `oddLR23_4 0`,
and the base `ℓ = 0` members `table1Col2 0`, `table2Col2 0`, `table3Col2 0`, together with
compiling counterexample and non-isomorphism witnesses for `README.md` `## Formalization Notes`,
using pure kernel `decide` (`verifySingleLRTrace`, `verifyNotLRTrace`, `fastDegreeSetEq`, zero
`native_decide`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

/-- Canonical computable bijection `LRVertex T ≃ Fin (2 * T.nP + T.nS)` mapping `.inl (i, β)` to
`2 * i + β.toNat` and `.inr s` to `2 * T.nP + s`. -/
@[expose] def lrTemplateFinEquiv (T : LRTemplate) : LRVertex T ≃ Fin (2 * T.nP + T.nS) where
  toFun
    | .inl (i, β) => ⟨2 * i.1 + β.toNat, by have := i.2; cases β <;> simp <;> omega⟩
    | .inr s => ⟨2 * T.nP + s.1, by have := s.2; omega⟩
  invFun m :=
    if hm : m.1 < 2 * T.nP then
      .inl (⟨m.1 / 2, by omega⟩, decide (m.1 % 2 = 1))
    else
      .inr ⟨m.1 - 2 * T.nP, by have := m.2; omega⟩
  left_inv x := by
    rcases x with ⟨i, false | true⟩ | s
    · have hi := i.2
      have hlt : 2 * i.1 < 2 * T.nP := by omega
      simp only [Bool.toNat_false, Nat.add_zero, hlt, ↓reduceDIte]
      apply congrArg Sum.inl
      refine Prod.ext (Fin.ext ?_) ?_
      · dsimp; omega
      · simp [Nat.mul_mod_right]
    · have hi := i.2
      have hlt : 2 * i.1 + 1 < 2 * T.nP := by omega
      simp only [Bool.toNat_true, hlt, ↓reduceDIte]
      apply congrArg Sum.inl
      refine Prod.ext (Fin.ext ?_) ?_
      · dsimp; omega
      · have hm : (2 * i.1 + 1) % 2 = 1 := by omega
        simp [hm]
    · have hs := s.2
      have hnlt : ¬ (2 * T.nP + s.1 < 2 * T.nP) := by omega
      simp only [hnlt, ↓reduceDIte]
      apply congrArg Sum.inr
      exact Fin.ext (by dsimp; omega)
  right_inv m := by
    ext
    by_cases hm : m.1 < 2 * T.nP
    · simp only [hm, ↓reduceDIte]
      by_cases hmod : m.1 % 2 = 1 <;> simp [hmod] <;> omega
    · simp only [hm, ↓reduceDIte]; omega

/-- Canonical `Fin (2 * T.nP + T.nS)` copy of `T.toGraph` with computable `DecidableRel`. -/
@[expose] def lrTemplateFinGraph (T : LRTemplate) : SimpleGraph (Fin (2 * T.nP + T.nS)) where
  Adj x y := T.toGraph.Adj ((lrTemplateFinEquiv T).symm x) ((lrTemplateFinEquiv T).symm y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ T.toGraph.loopless.irrefl _ h⟩

instance instDecidableRelLRTemplateFinGraph (T : LRTemplate) :
    DecidableRel (lrTemplateFinGraph T).Adj := fun x y ↦
  inferInstanceAs (Decidable (T.toGraph.Adj ((lrTemplateFinEquiv T).symm x)
    ((lrTemplateFinEquiv T).symm y)))

/-- Canonical graph isomorphism `T.toGraph ≃g lrTemplateFinGraph T`. -/
def lrTemplateIsoFin (T : LRTemplate) : T.toGraph ≃g lrTemplateFinGraph T where
  toEquiv := lrTemplateFinEquiv T
  map_rel_iff' {x y} := by
    change T.toGraph.Adj ((lrTemplateFinEquiv T).symm (lrTemplateFinEquiv T x))
      ((lrTemplateFinEquiv T).symm (lrTemplateFinEquiv T y)) ↔ T.toGraph.Adj x y
    simp

/-- Single-graph Colour Refinement step avoiding list-doubling `sigs ++ sigs` (halving kernel
recursion depth so `n = 27` runs comfortably below default `maxRecDepth = 512`). -/
@[expose] def fastSingleCRStep (adj : List (List ℕ)) (col : List ℕ) : List ℕ :=
  let sigs : List (ℕ × List ℕ) :=
    (col.zip adj).map (fun p ↦ (p.1, natSort (p.2.map (fun u ↦ col.getD u 0))))
  let pal := dedupKeep sigs
  sigs.map (fun s ↦ idxIn s pal)

private lemma dedupKeep_any_eq_true {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ {l : List α}, a ∈ l → (dedupKeep l).any (· == a) = true
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [dedupKeep_cons]
    rcases List.mem_cons.1 h with rfl | hxs
    · by_cases hx : (dedupKeep xs).any (· == a) = true <;> simp [hx]
    · have ih := dedupKeep_any_eq_true a hxs
      by_cases hx : (dedupKeep xs).any (· == x) = true <;> simp [hx, ih]

private lemma dedupKeep_append_self {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    dedupKeep (l ++ l) = dedupKeep l := by
  suffices ∀ l₁, (∀ a ∈ l₁, a ∈ l) → dedupKeep (l₁ ++ l) = dedupKeep l from
    this l (fun _ h ↦ h)
  intro l₁ hl₁
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih (fun a ha ↦ hl₁ a (List.mem_cons_of_mem _ ha))
    have hmem : ((dedupKeep l).any (· == x)) = true :=
      dedupKeep_any_eq_true x (hl₁ x List.mem_cons_self)
    simp only [List.cons_append, dedupKeep_cons, ih', hmem, ↓reduceIte]

private lemma fastSingleCRStep_eq_fst (adj : List (List ℕ)) (col : List ℕ) :
    fastSingleCRStep adj col = (fastCRPairStep adj adj col col).1 := by
  simp only [fastSingleCRStep, fastCRPairStep_self_fst, dedupKeep_append_self]

/-- Step loop for `verifySingleLRTrace`, checking single-graph compressed refinement steps. -/
@[expose] def verifySingleLRTraceGo (adj : List (List ℕ)) (i : ℕ) (col : List ℕ) :
    List (List ℕ) → Bool
  | [] => (dedupKeep col).length == i + 1
  | nxt :: rs =>
    ((dedupKeep col).length == i + 1) &&
      (fastSingleCRStep adj col == nxt) &&
      verifySingleLRTraceGo adj (i + 1) nxt rs

/-- Single-graph long-refinement trace verifier equivalent to `verifyLRTrace` with half the
per-step palette length. -/
@[expose] def verifySingleLRTrace (n : ℕ) (adj : List (List ℕ)) (tr : List (List ℕ)) : Bool :=
  (0 < n) && (tr.length + 1 == n) && verifySingleLRTraceGo adj 0 (List.replicate n 0) tr

private lemma verifySingleLRTrace_go_eq (adj : List (List ℕ)) :
    ∀ (tr : List (List ℕ)) (i : ℕ) (col : List ℕ),
      verifySingleLRTraceGo adj i col tr = verifyLRTraceGo adj i col tr
  | [], _, _ => rfl
  | nxt :: rs, i, col => by
    simp only [verifySingleLRTraceGo, verifyLRTraceGo, fastSingleCRStep_eq_fst,
      verifySingleLRTrace_go_eq adj rs (i + 1) nxt]

private lemma verifySingleLRTrace_eq (n : ℕ) (adj : List (List ℕ)) (tr : List (List ℕ)) :
    verifySingleLRTrace n adj tr = verifyLRTrace n adj tr := by
  simp only [verifySingleLRTrace, verifyLRTrace_eq_and, verifySingleLRTrace_go_eq]

/-- Prove `IsLongRefinement T.toGraph ∧ degreeSet T.toGraph = {d₁, d₂}` from ground `Fin`-graph
certificates. -/
theorem lrTemplate_verify_spec (T : LRTemplate) (d₁ d₂ : ℕ)
    (adj : List (List ℕ)) (tr : List (List ℕ))
    (hadj : adj = adjTableOf (lrTemplateFinGraph T))
    (htr : verifySingleLRTrace (2 * T.nP + T.nS) adj tr = true)
    (hdeg : fastDegreeSetEq (lrTemplateFinGraph T) d₁ d₂ = true) :
    IsLongRefinement T.toGraph ∧ degreeSet T.toGraph = {d₁, d₂} :=
  ⟨isLongRefinement_of_iso (lrTemplateIsoFin T).symm
      (isLongRefinement_of_verifyLRTrace (lrTemplateFinGraph T) adj tr hadj
        ((verifySingleLRTrace_eq _ _ _).symm.trans htr)),
    (degreeSet_eq_of_iso (lrTemplateIsoFin T)).trans
      ((fastDegreeSetEq_eq_true_iff (lrTemplateFinGraph T) d₁ d₂).1 hdeg)⟩

private def graphDeg13_adj : List (List ℕ) :=
  [[2, 8, 9], [3, 10, 11], [0, 4, 12], [1, 5, 12], [2, 5, 6], [3, 4, 7], [4, 7, 8], [5, 6, 9],
   [0, 6, 10], [0, 7, 11], [1, 8, 11], [1, 9, 10], [2, 3, 13], [12]]

private def graphDeg13_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], [1,
   1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3], [1, 1, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 4], [0, 0, 1,
   1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 6], [0, 0, 1, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 6, 7], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8], [0, 1, 2, 3, 4, 4, 5,
   5, 6, 6, 7, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8,
   8, 9, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8,
   9, 10, 11, 12, 13]]

theorem graphDeg13_spec :
    IsLongRefinement (graphDeg13).toGraph ∧
      degreeSet (graphDeg13).toGraph = {1, 3} :=
  lrTemplate_verify_spec (graphDeg13) 1 3 graphDeg13_adj graphDeg13_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_0_adj : List (List ℕ) :=
  [[1, 2, 8, 9], [0, 3, 10, 11], [0, 4], [1, 5], [2, 6], [3, 7], [4, 7, 8, 16], [5, 6, 9, 16],
   [0, 6, 9, 10], [0, 7, 8, 11], [1, 8, 11, 12], [1, 9, 10, 13], [10, 13, 14, 16], [11, 12, 15,
   16], [12, 15], [13, 14], [6, 7, 12, 13]]

private def sporadicDeg24_0_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1], [0, 0, 1, 1, 1, 1, 0, 0, 2, 2, 2, 2, 0,
   0, 1, 1, 2], [1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 2, 3], [0, 0, 3, 3, 3, 3, 2, 2, 1,
   1, 1, 1, 2, 2, 3, 3, 4], [0, 0, 1, 1, 4, 4, 3, 3, 2, 2, 2, 2, 3, 3, 4, 4, 5], [0, 0, 1, 1, 2,
   2, 4, 4, 3, 3, 3, 3, 4, 4, 5, 5, 6], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7], [0,
   0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8,
   8, 9], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8,
   8, 9, 9, 10, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12,
   13, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15], [0, 1, 2, 3, 4, 5, 6,
   7, 8, 9, 10, 11, 12, 13, 14, 15, 16]]

theorem sporadicDeg24_0_spec :
    IsLongRefinement (sporadicDeg24 0).toGraph ∧
      degreeSet (sporadicDeg24 0).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 0) 2 4 sporadicDeg24_0_adj sporadicDeg24_0_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_1_adj : List (List ℕ) :=
  [[1, 2, 6, 7], [0, 3, 8, 9], [0, 4], [1, 5], [2, 5, 6, 13], [3, 4, 7, 13], [0, 4, 7, 8], [0,
   5, 6, 9], [1, 6, 9, 10], [1, 7, 8, 11], [8, 11, 12, 13], [9, 10, 12, 13], [10, 11], [4, 5, 10,
   11]]

private def sporadicDeg24_1_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], [0, 0, 1, 1, 0, 0, 2, 2, 2, 2, 0, 0, 1, 2], [1,
   1, 2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 3], [0, 0, 3, 3, 2, 2, 1, 1, 1, 1, 2, 2, 3, 4], [0, 0, 1,
   1, 3, 3, 2, 2, 2, 2, 3, 3, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 5, 6], [0, 0, 1, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 6, 7], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8], [0, 1, 2, 3, 4, 4, 5,
   5, 6, 6, 7, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8,
   8, 9, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8,
   9, 10, 11, 12, 13]]

theorem sporadicDeg24_1_spec :
    IsLongRefinement (sporadicDeg24 1).toGraph ∧
      degreeSet (sporadicDeg24 1).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 1) 2 4 sporadicDeg24_1_adj sporadicDeg24_1_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_2_adj : List (List ℕ) :=
  [[1, 2, 4, 5], [0, 3, 8, 9], [0, 4, 10, 11], [1, 5, 10, 11], [0, 2, 5, 6], [0, 3, 4, 7], [4,
   8], [5, 9], [1, 6, 9, 10], [1, 7, 8, 11], [2, 3, 8, 11], [2, 3, 9, 10]]

private def sporadicDeg24_2_tr : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1], [2, 2, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2], [0, 0, 3, 3, 2,
   2, 1, 1, 2, 2, 3, 3], [0, 0, 1, 1, 3, 3, 2, 2, 3, 3, 4, 4], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5,
   5], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7], [0, 1, 2, 3,
   4, 5, 6, 6, 7, 7, 8, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]

theorem sporadicDeg24_2_spec :
    IsLongRefinement (sporadicDeg24 2).toGraph ∧
      degreeSet (sporadicDeg24 2).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 2) 2 4 sporadicDeg24_2_adj sporadicDeg24_2_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_3_adj : List (List ℕ) :=
  [[1, 2, 6, 7], [0, 3, 8, 9], [0, 4], [1, 5], [2, 6, 10, 11], [3, 7, 10, 11], [0, 4, 7, 8], [0,
   5, 6, 9], [1, 6, 9, 10], [1, 7, 8, 11], [4, 5, 8, 12], [4, 5, 9, 12], [10, 11]]

private def sporadicDeg24_3_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2], [0, 0, 3,
   3, 2, 2, 1, 1, 1, 1, 2, 2, 3], [0, 0, 1, 1, 3, 3, 2, 2, 2, 2, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3,
   3, 3, 3, 4, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6,
   6, 7], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12]]

theorem sporadicDeg24_3_spec :
    IsLongRefinement (sporadicDeg24 3).toGraph ∧
      degreeSet (sporadicDeg24 3).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 3) 2 4 sporadicDeg24_3_adj sporadicDeg24_3_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_4_adj : List (List ℕ) :=
  [[1, 2, 8, 9], [0, 3, 10, 11], [0, 4], [1, 5], [2, 6], [3, 7], [4, 8, 12, 13], [5, 9, 12, 13],
   [0, 6, 9, 10], [0, 7, 8, 11], [1, 8, 11, 12], [1, 9, 10, 13], [6, 7, 10, 14], [6, 7, 11, 15],
   [12, 15], [13, 14]]

private def sporadicDeg24_4_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 1, 1,
   2, 2], [0, 0, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 2, 2, 3, 3], [0, 0, 1, 1, 4, 4, 3, 3, 2, 2, 2, 2,
   3, 3, 4, 4], [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 3, 3, 4, 4, 5, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4,
   4, 4, 5, 5, 6, 6], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7], [0, 1, 2, 2, 3, 3, 4, 4,
   5, 5, 6, 6, 7, 7, 8, 8], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9], [0, 1, 2, 3, 4, 5,
   6, 6, 7, 7, 8, 8, 9, 9, 10, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11], [0, 1,
   2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
   12, 13, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14], [0, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 10, 11, 12, 13, 14, 15]]

theorem sporadicDeg24_4_spec :
    IsLongRefinement (sporadicDeg24 4).toGraph ∧
      degreeSet (sporadicDeg24 4).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 4) 2 4 sporadicDeg24_4_adj sporadicDeg24_4_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_5_adj : List (List ℕ) :=
  [[1, 2, 8, 9], [0, 3, 12, 13], [0, 4], [1, 5], [2, 6], [3, 7], [4, 8, 14, 15], [5, 9, 14, 15],
   [0, 6, 9, 10], [0, 7, 8, 11], [8, 12], [9, 13], [1, 10, 13, 14], [1, 11, 12, 15], [6, 7, 12,
   16], [6, 7, 13, 17], [14, 17], [15, 16]]

private def sporadicDeg24_5_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0,
   1, 1, 1, 1, 2, 2], [2, 2, 3, 3, 3, 3, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3], [0, 0, 4, 4, 4, 4,
   3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4], [0, 0, 1, 1, 5, 5, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5, 5],
   [0, 0, 1, 1, 2, 2, 5, 5, 4, 4, 3, 3, 4, 4, 5, 5, 6, 6], [0, 0, 1, 1, 2, 2, 3, 3, 5, 5, 4, 4,
   5, 5, 6, 6, 7, 7], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8], [0, 1, 2, 2, 3, 3,
   4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10],
   [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9,
   9, 10, 10, 11, 11, 12, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 11, 12, 13, 14, 14, 15, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]]

theorem sporadicDeg24_5_spec :
    IsLongRefinement (sporadicDeg24 5).toGraph ∧
      degreeSet (sporadicDeg24 5).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 5) 2 4 sporadicDeg24_5_adj sporadicDeg24_5_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_6_adj : List (List ℕ) :=
  [[1, 2, 10, 11], [0, 3, 14, 15], [0, 4], [1, 5], [2, 5, 6, 20], [3, 4, 7, 20], [4, 8], [5, 9],
   [6, 10, 16, 17], [7, 11, 16, 17], [0, 8, 11, 12], [0, 9, 10, 13], [10, 14], [11, 15], [1, 12,
   15, 16], [1, 13, 14, 17], [8, 9, 14, 18], [8, 9, 15, 19], [16, 20], [17, 20], [4, 5, 18, 19]]

private def sporadicDeg24_6_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1], [0, 0, 1, 1, 2, 2, 1, 1, 0,
   0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 2], [1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2,
   2, 3], [2, 2, 3, 3, 4, 4, 3, 3, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 4], [0, 0, 4, 4, 5, 5, 4,
   4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 0, 1, 1, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 3, 3, 4,
   4, 5, 5, 6], [0, 0, 1, 1, 2, 2, 6, 6, 5, 5, 4, 4, 3, 3, 4, 4, 5, 5, 6, 6, 7], [0, 0, 1, 1, 2,
   2, 3, 3, 6, 6, 5, 5, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 5, 5, 6,
   6, 7, 7, 8, 8, 9], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10], [0, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7,
   8, 8, 9, 9, 10, 10, 11, 11, 12], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11,
   12, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14], [0, 1,
   2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
   13, 14, 14, 15, 15, 16, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   16, 17, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 18, 19],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]]

theorem sporadicDeg24_6_spec :
    IsLongRefinement (sporadicDeg24 6).toGraph ∧
      degreeSet (sporadicDeg24 6).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 6) 2 4 sporadicDeg24_6_adj sporadicDeg24_6_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_7_adj : List (List ℕ) :=
  [[1, 2, 14, 15], [0, 3, 18, 19], [0, 4], [1, 5], [2, 5, 6, 26], [3, 4, 7, 26], [4, 8, 24, 25],
   [5, 9, 24, 25], [6, 9, 10, 26], [7, 8, 11, 26], [8, 12], [9, 13], [10, 14, 20, 21], [11, 15,
   20, 21], [0, 12, 15, 16], [0, 13, 14, 17], [14, 18], [15, 19], [1, 16, 19, 20], [1, 17, 18,
   21], [12, 13, 18, 22], [12, 13, 19, 23], [20, 24], [21, 25], [6, 7, 22, 25], [6, 7, 23, 24],
   [4, 5, 8, 9]]

private def sporadicDeg24_7_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1], [1, 1, 0,
   0, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 2], [0, 0, 1, 1, 2, 2, 3,
   3, 2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 2, 2, 3], [1, 1, 2, 2, 3, 3, 4, 4, 3, 3, 2,
   2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4], [2, 2, 3, 3, 4, 4, 5, 5, 4, 4, 3, 3, 2, 2, 1,
   1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 0, 4, 4, 5, 5, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 6], [0, 0, 1, 1, 6, 6, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5,
   5, 6, 6, 7], [0, 0, 1, 1, 2, 2, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7,
   8], [0, 0, 1, 1, 2, 2, 3, 3, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9], [0, 0,
   1, 1, 2, 2, 3, 3, 4, 4, 8, 8, 7, 7, 6, 6, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10], [0, 0, 1, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 8, 8, 7, 7, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11], [0, 0, 1, 1, 2, 2, 3, 3,
   4, 4, 5, 5, 6, 6, 8, 8, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4,
   5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6,
   6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7,
   8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8,
   9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9,
   9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19], [0, 1, 2, 3, 4, 5,
   6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21], [0, 1,
   2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22,
   23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 22,
   23, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
   22, 23, 24, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
   20, 21, 22, 23, 24, 25, 26]]

theorem sporadicDeg24_7_spec :
    IsLongRefinement (sporadicDeg24 7).toGraph ∧
      degreeSet (sporadicDeg24 7).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 7) 2 4 sporadicDeg24_7_adj sporadicDeg24_7_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_8_adj : List (List ℕ) :=
  [[1, 2, 6, 7], [0, 3, 8, 9], [0, 4], [1, 5], [2, 6], [3, 7], [0, 4, 8, 12], [0, 5, 9, 12], [1,
   6, 10, 12], [1, 7, 11, 12], [8, 11], [9, 10], [6, 7, 8, 9]]

private def sporadicDeg24_8_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1], [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 2], [0, 0, 2,
   2, 2, 2, 1, 1, 1, 1, 2, 2, 3], [0, 0, 1, 1, 3, 3, 2, 2, 2, 2, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3,
   3, 3, 3, 4, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6,
   6, 7], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12]]

theorem sporadicDeg24_8_spec :
    IsLongRefinement (sporadicDeg24 8).toGraph ∧
      degreeSet (sporadicDeg24 8).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 8) 2 4 sporadicDeg24_8_adj sporadicDeg24_8_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_9_adj : List (List ℕ) :=
  [[1, 2, 4, 5], [0, 3, 6, 7], [0, 4], [1, 5], [0, 2, 6, 9], [0, 3, 7, 9], [1, 4, 8, 9], [1, 5,
   8, 9], [6, 7], [4, 5, 6, 7]]

private def sporadicDeg24_9_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 0, 1], [0, 0, 1, 1, 0, 0, 0, 0, 1, 2], [0, 0, 2, 2, 1, 1, 1, 1, 2,
   3], [0, 0, 1, 1, 2, 2, 2, 2, 3, 4], [0, 0, 1, 1, 2, 2, 3, 3, 4, 5], [0, 1, 2, 2, 3, 3, 4, 4,
   5, 6], [0, 1, 2, 3, 4, 4, 5, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6,
   7, 8, 9]]

theorem sporadicDeg24_9_spec :
    IsLongRefinement (sporadicDeg24 9).toGraph ∧
      degreeSet (sporadicDeg24 9).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 9) 2 4 sporadicDeg24_9_adj sporadicDeg24_9_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_10_adj : List (List ℕ) :=
  [[1, 2, 6, 7], [0, 3, 10, 11], [0, 4], [1, 5], [2, 6], [3, 7], [0, 4, 7, 8], [0, 5, 6, 9], [6,
   9, 10, 14], [7, 8, 11, 14], [1, 8, 11, 12], [1, 9, 10, 13], [10, 13], [11, 12], [8, 9]]

private def sporadicDeg24_10_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2],
   [1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3], [0, 0, 3, 3, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4],
   [0, 0, 1, 1, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5], [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 4, 4, 5, 5, 6],
   [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8],
   [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11,
   11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 11, 12, 13, 14]]

theorem sporadicDeg24_10_spec :
    IsLongRefinement (sporadicDeg24 10).toGraph ∧
      degreeSet (sporadicDeg24 10).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 10) 2 4 sporadicDeg24_10_adj sporadicDeg24_10_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_11_adj : List (List ℕ) :=
  [[1, 2, 12, 13], [0, 3, 16, 17], [0, 4], [1, 5], [2, 5, 6, 22], [3, 4, 7, 22], [4, 8, 20, 21],
   [5, 9, 20, 21], [6, 9, 10, 22], [7, 8, 11, 22], [8, 12], [9, 13], [0, 10, 13, 14], [0, 11, 12,
   15], [12, 15, 16, 23], [13, 14, 17, 23], [1, 14, 17, 18], [1, 15, 16, 19], [16, 20], [17, 21],
   [6, 7, 18, 21], [6, 7, 19, 20], [4, 5, 8, 9], [14, 15]]

private def sporadicDeg24_11_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1], [0, 0, 2, 2, 0, 0,
   1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 1, 2], [0, 0, 3, 3, 1, 1, 2, 2, 1, 1, 3, 3, 0,
   0, 0, 0, 0, 0, 3, 3, 1, 1, 2, 3], [0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1,
   2, 2, 3, 4], [1, 1, 2, 2, 3, 3, 4, 4, 3, 3, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5], [0, 0,
   3, 3, 4, 4, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6], [0, 0, 1, 1, 5, 5, 6, 6, 5,
   5, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7], [0, 0, 1, 1, 2, 2, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3,
   4, 4, 5, 5, 6, 6, 7, 8], [0, 0, 1, 1, 2, 2, 3, 3, 7, 7, 6, 6, 5, 5, 4, 4, 5, 5, 6, 6, 7, 7, 8,
   9], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 7, 7, 6, 6, 5, 5, 6, 6, 7, 7, 8, 8, 9, 10], [0, 0, 1, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 7, 7, 6, 6, 7, 7, 8, 8, 9, 9, 10, 11], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5,
   5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 12], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8,
   9, 9, 10, 10, 11, 11, 12, 13], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11,
   11, 12, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
   13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15,
   16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 18], [0, 1,
   2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 19], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 17, 17, 18, 18, 19, 20], [0, 1, 2, 3, 4, 5,
   6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 18, 19, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]

theorem sporadicDeg24_11_spec :
    IsLongRefinement (sporadicDeg24 11).toGraph ∧
      degreeSet (sporadicDeg24 11).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 11) 2 4 sporadicDeg24_11_adj sporadicDeg24_11_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_12_adj : List (List ℕ) :=
  [[1, 2, 4, 5], [0, 3, 8, 9], [0, 4, 10, 11], [1, 5, 10, 11], [0, 2, 5, 6], [0, 3, 4, 7], [4,
   7, 8, 12], [5, 6, 9, 12], [1, 6, 9, 10], [1, 7, 8, 11], [2, 3, 8, 11], [2, 3, 9, 10], [6, 7]]

private def sporadicDeg24_12_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2], [2, 2, 2,
   2, 1, 1, 0, 0, 1, 1, 2, 2, 3], [0, 0, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4], [0, 0, 1, 1, 3, 3, 2,
   2, 3, 3, 4, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6,
   6, 7], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12]]

theorem sporadicDeg24_12_spec :
    IsLongRefinement (sporadicDeg24 12).toGraph ∧
      degreeSet (sporadicDeg24 12).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 12) 2 4 sporadicDeg24_12_adj sporadicDeg24_12_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_13_adj : List (List ℕ) :=
  [[1, 2, 8, 9], [0, 3, 12, 13], [0, 4], [1, 5], [2, 5, 6, 16], [3, 4, 7, 16], [4, 8], [5, 9],
   [0, 6, 9, 10], [0, 7, 8, 11], [8, 11, 12, 17], [9, 10, 13, 17], [1, 10, 13, 14], [1, 11, 12,
   15], [12, 16], [13, 16], [4, 5, 14, 15], [10, 11]]

private def sporadicDeg24_13_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1], [0, 0, 2, 2, 1, 1, 2, 2, 0, 0, 0, 0,
   0, 0, 2, 2, 1, 2], [0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 3], [1, 1, 2, 2, 3, 3,
   2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 4], [0, 0, 3, 3, 4, 4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 5],
   [0, 0, 1, 1, 5, 5, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5, 6], [0, 0, 1, 1, 2, 2, 5, 5, 4, 4, 3, 3,
   4, 4, 5, 5, 6, 7], [0, 0, 1, 1, 2, 2, 3, 3, 5, 5, 4, 4, 5, 5, 6, 6, 7, 8], [0, 0, 1, 1, 2, 2,
   3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 10],
   [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8,
   9, 9, 10, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 13], [0, 1, 2,
   3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
   12, 12, 13, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 16], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]]

theorem sporadicDeg24_13_spec :
    IsLongRefinement (sporadicDeg24 13).toGraph ∧
      degreeSet (sporadicDeg24 13).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 13) 2 4 sporadicDeg24_13_adj sporadicDeg24_13_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_14_adj : List (List ℕ) :=
  [[1, 2, 6, 7], [0, 3, 10, 11], [0, 4], [1, 5], [2, 6, 12, 13], [3, 7, 12, 13], [0, 4, 7, 8],
   [0, 5, 6, 9], [6, 10, 16, 17], [7, 11, 16, 17], [1, 8, 11, 12], [1, 9, 10, 13], [4, 5, 10,
   14], [4, 5, 11, 15], [12, 16], [13, 17], [8, 9, 14, 17], [8, 9, 15, 16]]

private def sporadicDeg24_14_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1], [2, 2, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0,
   2, 2, 1, 1, 2, 2], [3, 3, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3], [4, 4, 3, 3, 2, 2,
   1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4], [0, 0, 4, 4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5],
   [0, 0, 1, 1, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6], [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 4, 4,
   5, 5, 6, 6, 7, 7], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8], [0, 1, 2, 2, 3, 3,
   4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10],
   [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9,
   9, 10, 10, 11, 11, 12, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 11, 12, 13, 14, 14, 15, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]]

theorem sporadicDeg24_14_spec :
    IsLongRefinement (sporadicDeg24 14).toGraph ∧
      degreeSet (sporadicDeg24 14).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 14) 2 4 sporadicDeg24_14_adj sporadicDeg24_14_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg24_15_adj : List (List ℕ) :=
  [[1, 2, 6, 7], [0, 3, 10, 11], [0, 4], [1, 5], [2, 5, 6, 18], [3, 4, 7, 18], [0, 4, 7, 8], [0,
   5, 6, 9], [6, 10, 16, 17], [7, 11, 16, 17], [1, 8, 11, 12], [1, 9, 10, 13], [10, 13, 14, 18],
   [11, 12, 15, 18], [12, 16], [13, 17], [8, 9, 14, 17], [8, 9, 15, 16], [4, 5, 12, 13]]

private def sporadicDeg24_15_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1], [1, 1, 0, 0, 1, 1, 2, 2, 2, 2, 2,
   2, 1, 1, 0, 0, 1, 1, 2], [2, 2, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 2, 3], [3, 3, 2,
   2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4], [4, 4, 3, 3, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3,
   3, 4, 4, 5], [0, 0, 4, 4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [0, 0, 1, 1, 4, 4, 3,
   3, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7], [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7,
   8], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5,
   6, 6, 7, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11], [0,
   1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9,
   9, 10, 10, 11, 11, 12, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13,
   14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15], [0, 1, 2, 3, 4, 5, 6,
   7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
   14, 15, 16, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]]

theorem sporadicDeg24_15_spec :
    IsLongRefinement (sporadicDeg24 15).toGraph ∧
      degreeSet (sporadicDeg24 15).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 15) 2 4 sporadicDeg24_15_adj sporadicDeg24_15_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_0_adj : List (List ℕ) :=
  [[2, 4, 5], [3, 6, 7], [0, 4, 10], [1, 5, 10], [0, 2, 5, 6], [0, 3, 4, 7], [1, 4, 7, 8], [1,
   5, 6, 9], [6, 9, 10], [7, 8, 10], [2, 3, 8, 9]]

private def sporadicDeg34_0_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1], [1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 2], [0, 0, 2, 2, 1, 1, 1,
   1, 2, 2, 3], [0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]

theorem sporadicDeg34_0_spec :
    IsLongRefinement (sporadicDeg34 0).toGraph ∧
      degreeSet (sporadicDeg34 0).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 0) 3 4 sporadicDeg34_0_adj sporadicDeg34_0_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_1_adj : List (List ℕ) :=
  [[1, 2, 4, 5], [0, 3, 6, 7], [0, 4, 8, 9], [1, 5, 8, 9], [0, 2, 6], [0, 3, 7], [1, 4, 8], [1,
   5, 9], [2, 3, 6, 9], [2, 3, 7, 8]]

private def sporadicDeg34_1_tr : List (List ℕ) :=
  [[1, 1, 1, 1, 0, 0, 0, 0, 1, 1], [0, 0, 2, 2, 1, 1, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2, 2, 2, 3,
   3], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5], [0, 1, 2, 3, 4, 4, 5, 5,
   6, 6], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8], [0, 1, 2, 3, 4, 5, 6,
   7, 8, 9]]

theorem sporadicDeg34_1_spec :
    IsLongRefinement (sporadicDeg34 1).toGraph ∧
      degreeSet (sporadicDeg34 1).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 1) 3 4 sporadicDeg34_1_adj sporadicDeg34_1_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_2_adj : List (List ℕ) :=
  [[1, 2, 4, 5], [0, 3, 8, 9], [0, 4, 10, 11], [1, 5, 10, 11], [0, 2, 5, 6], [0, 3, 4, 7], [4,
   7, 8], [5, 6, 9], [1, 6, 9, 10], [1, 7, 8, 11], [2, 3, 8, 11], [2, 3, 9, 10]]

private def sporadicDeg34_2_tr : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1], [2, 2, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2], [0, 0, 3, 3, 2,
   2, 1, 1, 2, 2, 3, 3], [0, 0, 1, 1, 3, 3, 2, 2, 3, 3, 4, 4], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5,
   5], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7], [0, 1, 2, 3,
   4, 5, 6, 6, 7, 7, 8, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]

theorem sporadicDeg34_2_spec :
    IsLongRefinement (sporadicDeg34 2).toGraph ∧
      degreeSet (sporadicDeg34 2).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 2) 3 4 sporadicDeg34_2_adj sporadicDeg34_2_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_3_adj : List (List ℕ) :=
  [[1, 2, 6, 7], [0, 3, 10, 11], [0, 4, 15], [1, 5, 15], [2, 6, 12, 13], [3, 7, 12, 13], [0, 4,
   7, 8], [0, 5, 6, 9], [6, 9, 10], [7, 8, 11], [1, 8, 11, 12], [1, 9, 10, 13], [4, 5, 10, 14],
   [4, 5, 11, 14], [12, 13, 15], [2, 3, 14]]

private def sporadicDeg34_3_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0,
   1, 2], [1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2, 3], [2, 2, 3, 3, 2, 2, 1, 1, 0, 0, 1, 1,
   2, 2, 3, 4], [0, 0, 4, 4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 5], [0, 0, 1, 1, 4, 4, 3, 3, 2, 2,
   3, 3, 4, 4, 5, 6], [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 4, 4, 5, 5, 6, 7], [0, 0, 1, 1, 2, 2, 3, 3,
   4, 4, 5, 5, 6, 6, 7, 8], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9], [0, 1, 2, 3, 4, 4,
   5, 5, 6, 6, 7, 7, 8, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 11], [0, 1, 2,
   3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12,
   13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 11, 12, 13, 14, 15]]

theorem sporadicDeg34_3_spec :
    IsLongRefinement (sporadicDeg34 3).toGraph ∧
      degreeSet (sporadicDeg34 3).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 3) 3 4 sporadicDeg34_3_adj sporadicDeg34_3_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_4_adj : List (List ℕ) :=
  [[1, 2, 10, 11], [0, 3, 14, 15], [0, 3, 4], [1, 2, 5], [2, 5, 6, 20], [3, 4, 7, 20], [4, 7,
   8], [5, 6, 9], [6, 10, 16, 17], [7, 11, 16, 17], [0, 8, 11, 12], [0, 9, 10, 13], [10, 13, 14],
   [11, 12, 15], [1, 12, 15, 16], [1, 13, 14, 17], [8, 9, 14, 18], [8, 9, 15, 19], [16, 19, 20],
   [17, 18, 20], [4, 5, 18, 19]]

private def sporadicDeg34_4_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1], [0, 0, 1, 1, 2, 2, 1, 1, 0,
   0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 2], [1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2,
   2, 3], [2, 2, 3, 3, 4, 4, 3, 3, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 4], [0, 0, 4, 4, 5, 5, 4,
   4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 0, 1, 1, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 3, 3, 4,
   4, 5, 5, 6], [0, 0, 1, 1, 2, 2, 6, 6, 5, 5, 4, 4, 3, 3, 4, 4, 5, 5, 6, 6, 7], [0, 0, 1, 1, 2,
   2, 3, 3, 6, 6, 5, 5, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 5, 5, 6,
   6, 7, 7, 8, 8, 9], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10], [0, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7,
   8, 8, 9, 9, 10, 10, 11, 11, 12], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11,
   12, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14], [0, 1,
   2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
   13, 14, 14, 15, 15, 16, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   16, 17, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 18, 19],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]]

theorem sporadicDeg34_4_spec :
    IsLongRefinement (sporadicDeg34 4).toGraph ∧
      degreeSet (sporadicDeg34 4).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 4) 3 4 sporadicDeg34_4_adj sporadicDeg34_4_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_5_adj : List (List ℕ) :=
  [[1, 2, 14, 15], [0, 3, 18, 19], [0, 3, 4], [1, 2, 5], [2, 5, 6, 26], [3, 4, 7, 26], [4, 8,
   24, 25], [5, 9, 24, 25], [6, 9, 10, 26], [7, 8, 11, 26], [8, 11, 12], [9, 10, 13], [10, 14,
   20, 21], [11, 15, 20, 21], [0, 12, 15, 16], [0, 13, 14, 17], [14, 17, 18], [15, 16, 19], [1,
   16, 19, 20], [1, 17, 18, 21], [12, 13, 18, 22], [12, 13, 19, 23], [20, 23, 24], [21, 22, 25],
   [6, 7, 22, 25], [6, 7, 23, 24], [4, 5, 8, 9]]

private def sporadicDeg34_5_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1], [1, 1, 0,
   0, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 2], [0, 0, 1, 1, 2, 2, 3,
   3, 2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 2, 2, 3], [1, 1, 2, 2, 3, 3, 4, 4, 3, 3, 2,
   2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4], [2, 2, 3, 3, 4, 4, 5, 5, 4, 4, 3, 3, 2, 2, 1,
   1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 0, 4, 4, 5, 5, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 6], [0, 0, 1, 1, 6, 6, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5,
   5, 6, 6, 7], [0, 0, 1, 1, 2, 2, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7,
   8], [0, 0, 1, 1, 2, 2, 3, 3, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9], [0, 0,
   1, 1, 2, 2, 3, 3, 4, 4, 8, 8, 7, 7, 6, 6, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10], [0, 0, 1, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 8, 8, 7, 7, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11], [0, 0, 1, 1, 2, 2, 3, 3,
   4, 4, 5, 5, 6, 6, 8, 8, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4,
   5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6,
   6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7,
   8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8,
   9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9,
   9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19], [0, 1, 2, 3, 4, 5,
   6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21], [0, 1,
   2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22,
   23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 22,
   23, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
   22, 23, 24, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
   20, 21, 22, 23, 24, 25, 26]]

theorem sporadicDeg34_5_spec :
    IsLongRefinement (sporadicDeg34 5).toGraph ∧
      degreeSet (sporadicDeg34 5).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 5) 3 4 sporadicDeg34_5_adj sporadicDeg34_5_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_6_adj : List (List ℕ) :=
  [[2, 6, 7, 13], [3, 10, 11, 13], [0, 3, 4, 14], [1, 2, 5, 14], [2, 5, 6, 12], [3, 4, 7, 12],
   [0, 4, 7, 8], [0, 5, 6, 9], [6, 9, 10], [7, 8, 11], [1, 8, 11, 12], [1, 9, 10, 12], [4, 5, 10,
   11], [0, 1, 14], [2, 3, 13]]

private def sporadicDeg34_6_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 1, 2, 2],
   [0, 0, 1, 1, 2, 2, 1, 1, 3, 3, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 2, 1, 1, 4, 4, 1, 1, 2, 3, 4],
   [0, 0, 2, 2, 3, 3, 2, 2, 1, 1, 2, 2, 3, 4, 5], [0, 0, 1, 1, 4, 4, 3, 3, 2, 2, 3, 3, 4, 5, 6],
   [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 4, 4, 5, 6, 7], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8],
   [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10],
   [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 11,
   12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
   11, 12, 13, 14]]

theorem sporadicDeg34_6_spec :
    IsLongRefinement (sporadicDeg34 6).toGraph ∧
      degreeSet (sporadicDeg34 6).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 6) 3 4 sporadicDeg34_6_adj sporadicDeg34_6_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_7_adj : List (List ℕ) :=
  [[2, 6, 7, 13], [3, 10, 11, 13], [0, 4, 12, 14], [1, 5, 12, 14], [2, 6, 10, 11], [3, 7, 10,
   11], [0, 4, 8, 12], [0, 5, 9, 12], [6, 9, 10], [7, 8, 11], [1, 4, 5, 8], [1, 4, 5, 9], [2, 3,
   6, 7], [0, 1, 14], [2, 3, 13]]

private def sporadicDeg34_7_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 1, 2, 2],
   [0, 0, 1, 1, 2, 2, 1, 1, 3, 3, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 2, 1, 1, 4, 4, 1, 1, 2, 3, 4],
   [0, 0, 2, 2, 3, 3, 2, 2, 1, 1, 2, 2, 3, 4, 5], [0, 0, 1, 1, 4, 4, 3, 3, 2, 2, 3, 3, 4, 5, 6],
   [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 4, 4, 5, 6, 7], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8],
   [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10],
   [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 11,
   12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
   11, 12, 13, 14]]

theorem sporadicDeg34_7_spec :
    IsLongRefinement (sporadicDeg34 7).toGraph ∧
      degreeSet (sporadicDeg34 7).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 7) 3 4 sporadicDeg34_7_adj sporadicDeg34_7_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_8_adj : List (List ℕ) :=
  [[1, 2, 4, 5], [0, 3, 8, 9], [0, 3, 4], [1, 2, 5], [0, 2, 6], [0, 3, 7], [4, 7, 8], [5, 6, 9],
   [1, 6, 9], [1, 7, 8]]

private def sporadicDeg34_8_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 1, 1, 1, 1, 1, 1], [0, 0, 2, 2, 2, 2, 1, 1, 2, 2], [0, 0, 1, 1, 3, 3, 2, 2, 3,
   3], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5], [0, 1, 2, 3, 4, 4, 5, 5,
   6, 6], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8], [0, 1, 2, 3, 4, 5, 6,
   7, 8, 9]]

theorem sporadicDeg34_8_spec :
    IsLongRefinement (sporadicDeg34 8).toGraph ∧
      degreeSet (sporadicDeg34 8).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 8) 3 4 sporadicDeg34_8_adj sporadicDeg34_8_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_9_adj : List (List ℕ) :=
  [[2, 4, 5, 10], [3, 8, 9, 10], [0, 3, 4], [1, 2, 5], [0, 2, 6], [0, 3, 7], [4, 8, 10], [5, 9,
   10], [1, 6, 9], [1, 7, 8], [0, 1, 6, 7]]

private def sporadicDeg34_9_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2], [0, 0, 2, 2, 2, 2, 1,
   1, 2, 2, 3], [0, 0, 1, 1, 3, 3, 2, 2, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]

theorem sporadicDeg34_9_spec :
    IsLongRefinement (sporadicDeg34 9).toGraph ∧
      degreeSet (sporadicDeg34 9).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 9) 3 4 sporadicDeg34_9_adj sporadicDeg34_9_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_10_adj : List (List ℕ) :=
  [[2, 6, 7], [3, 8, 9], [0, 3, 4], [1, 2, 5], [2, 6, 8, 9], [3, 7, 8, 9], [0, 4, 7, 8], [0, 5,
   6, 9], [1, 4, 5, 6], [1, 4, 5, 7]]

private def sporadicDeg34_10_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [0, 0, 1, 1, 2, 2, 2, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3, 3, 3,
   3], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5], [0, 1, 2, 3, 4, 4, 5, 5,
   6, 6], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8], [0, 1, 2, 3, 4, 5, 6,
   7, 8, 9]]

theorem sporadicDeg34_10_spec :
    IsLongRefinement (sporadicDeg34 10).toGraph ∧
      degreeSet (sporadicDeg34 10).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 10) 3 4 sporadicDeg34_10_adj sporadicDeg34_10_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_11_adj : List (List ℕ) :=
  [[2, 4, 5], [3, 8, 9], [0, 3, 4], [1, 2, 5], [0, 2, 5, 6], [0, 3, 4, 7], [4, 8, 12, 13], [5,
   9, 12, 13], [1, 6, 9, 10], [1, 7, 8, 11], [8, 11, 12], [9, 10, 13], [6, 7, 10], [6, 7, 11]]

private def sporadicDeg34_11_tr : List (List ℕ) :=
  [[1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2], [3,
   3, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3], [0, 0, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4], [0, 0, 1,
   1, 3, 3, 2, 2, 3, 3, 4, 4, 5, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6], [0, 1, 2, 2, 3,
   3, 4, 4, 5, 5, 6, 6, 7, 7], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8], [0, 1, 2, 3, 4, 5, 6,
   6, 7, 7, 8, 8, 9, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10], [0, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 10, 10, 11, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12], [0, 1, 2, 3, 4, 5, 6,
   7, 8, 9, 10, 11, 12, 13]]

theorem sporadicDeg34_11_spec :
    IsLongRefinement (sporadicDeg34 11).toGraph ∧
      degreeSet (sporadicDeg34 11).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 11) 3 4 sporadicDeg34_11_adj sporadicDeg34_11_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_12_adj : List (List ℕ) :=
  [[2, 4, 5], [3, 8, 9], [0, 4, 14], [1, 5, 14], [0, 2, 5, 6], [0, 3, 4, 7], [4, 8, 12, 13], [5,
   9, 12, 13], [1, 6, 9, 10], [1, 7, 8, 11], [8, 12, 14], [9, 13, 14], [6, 7, 10], [6, 7, 11],
   [2, 3, 10, 11]]

private def sporadicDeg34_12_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1], [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2],
   [2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3], [3, 3, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 4],
   [0, 0, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 0, 1, 1, 3, 3, 2, 2, 3, 3, 4, 4, 5, 5, 6],
   [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8],
   [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11,
   11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 11, 12, 13, 14]]

theorem sporadicDeg34_12_spec :
    IsLongRefinement (sporadicDeg34 12).toGraph ∧
      degreeSet (sporadicDeg34 12).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 12) 3 4 sporadicDeg34_12_adj sporadicDeg34_12_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_13_adj : List (List ℕ) :=
  [[1, 2, 6, 7], [0, 3, 10, 11], [0, 3, 4], [1, 2, 5], [2, 6, 12, 13], [3, 7, 12, 13], [0, 4, 7,
   8], [0, 5, 6, 9], [6, 10, 16, 17], [7, 11, 16, 17], [1, 8, 11, 12], [1, 9, 10, 13], [4, 5, 10,
   14], [4, 5, 11, 15], [12, 15, 16], [13, 14, 17], [8, 9, 14, 17], [8, 9, 15, 16]]

private def sporadicDeg34_13_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1], [2, 2, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0,
   2, 2, 1, 1, 2, 2], [3, 3, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3], [4, 4, 3, 3, 2, 2,
   1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4], [0, 0, 4, 4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5],
   [0, 0, 1, 1, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6], [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 4, 4,
   5, 5, 6, 6, 7, 7], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8], [0, 1, 2, 2, 3, 3,
   4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10],
   [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9,
   9, 10, 10, 11, 11, 12, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 11, 12, 13, 14, 14, 15, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]]

theorem sporadicDeg34_13_spec :
    IsLongRefinement (sporadicDeg34 13).toGraph ∧
      degreeSet (sporadicDeg34 13).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 13) 3 4 sporadicDeg34_13_adj sporadicDeg34_13_tr
    (by decide) (by decide) (by decide)

private def sporadicDeg34_14_adj : List (List ℕ) :=
  [[1, 2, 6, 7], [0, 3, 10, 11], [0, 3, 4], [1, 2, 5], [2, 5, 6, 18], [3, 4, 7, 18], [0, 4, 7,
   8], [0, 5, 6, 9], [6, 10, 16, 17], [7, 11, 16, 17], [1, 8, 11, 12], [1, 9, 10, 13], [10, 13,
   14, 18], [11, 12, 15, 18], [12, 15, 16], [13, 14, 17], [8, 9, 14, 17], [8, 9, 15, 16], [4, 5,
   12, 13]]

private def sporadicDeg34_14_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1], [1, 1, 0, 0, 1, 1, 2, 2, 2, 2, 2,
   2, 1, 1, 0, 0, 1, 1, 2], [2, 2, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 2, 3], [3, 3, 2,
   2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4], [4, 4, 3, 3, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3,
   3, 4, 4, 5], [0, 0, 4, 4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [0, 0, 1, 1, 4, 4, 3,
   3, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7], [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7,
   8], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5,
   6, 6, 7, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11], [0,
   1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9,
   9, 10, 10, 11, 11, 12, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13,
   14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15], [0, 1, 2, 3, 4, 5, 6,
   7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
   14, 15, 16, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]]

theorem sporadicDeg34_14_spec :
    IsLongRefinement (sporadicDeg34 14).toGraph ∧
      degreeSet (sporadicDeg34 14).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 14) 3 4 sporadicDeg34_14_adj sporadicDeg34_14_tr
    (by decide) (by decide) (by decide)

private def evenLR23_1_adj : List (List ℕ) :=
  [[2, 8, 9], [3, 10, 11], [0, 4], [1, 5], [2, 5, 6], [3, 4, 7], [4, 7, 8], [5, 6, 9], [0, 6,
   10], [0, 7, 11], [1, 8, 11], [1, 9, 10]]

private def evenLR23_1_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2], [0, 0, 1, 1, 2,
   2, 3, 3, 3, 3, 3, 3], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5,
   5], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7], [0, 1, 2, 3,
   4, 5, 6, 6, 7, 7, 8, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]

theorem evenLR23_1_spec :
    IsLongRefinement (stringTemplate evenLR23_1).toGraph ∧
      degreeSet (stringTemplate evenLR23_1).toGraph = {2, 3} :=
  lrTemplate_verify_spec (stringTemplate evenLR23_1) 2 3 evenLR23_1_adj evenLR23_1_tr
    (by decide) (by decide) (by decide)

private def oddLR23_1_adj : List (List ℕ) :=
  [[2, 8, 9], [3, 10, 11], [0, 4, 12], [1, 5, 12], [2, 5, 6], [3, 4, 7], [4, 7, 8], [5, 6, 9],
   [0, 6, 10], [0, 7, 11], [1, 8, 11], [1, 9, 10], [2, 3]]

private def oddLR23_1_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2], [1, 1, 0,
   0, 1, 1, 2, 2, 2, 2, 2, 2, 3], [0, 0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3,
   3, 4, 4, 4, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6,
   6, 7], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12]]

theorem oddLR23_1_spec :
    IsLongRefinement (stringTemplate oddLR23_1).toGraph ∧
      degreeSet (stringTemplate oddLR23_1).toGraph = {2, 3} :=
  lrTemplate_verify_spec (stringTemplate oddLR23_1) 2 3 oddLR23_1_adj oddLR23_1_tr
    (by decide) (by decide) (by decide)

private def oddLR23_2_base_adj : List (List ℕ) :=
  [[2, 4, 5], [3, 8, 9], [0, 4], [1, 5], [0, 2, 6], [0, 3, 7], [4, 7, 8], [5, 6, 9], [1, 6, 10],
   [1, 7, 10], [8, 9]]

private def oddLR23_2_base_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 2], [0, 0, 3, 3, 2, 2, 1,
   1, 2, 2, 3], [0, 0, 1, 1, 3, 3, 2, 2, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]

theorem oddLR23_2_base_spec :
    IsLongRefinement (stringTemplate oddLR23_2_base).toGraph ∧
      degreeSet (stringTemplate oddLR23_2_base).toGraph = {2, 3} :=
  lrTemplate_verify_spec (stringTemplate oddLR23_2_base) 2 3 oddLR23_2_base_adj oddLR23_2_base_tr
    (by decide) (by decide) (by decide)

private def oddLR23_3_base_adj : List (List ℕ) :=
  [[2, 8, 9], [3, 10, 11], [0, 3, 4], [1, 2, 5], [2, 5, 6], [3, 4, 7], [4, 8], [5, 9], [0, 6,
   10], [0, 7, 11], [1, 8, 12], [1, 9, 12], [10, 11]]

private def oddLR23_3_base_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 2], [0, 0, 1,
   1, 2, 2, 3, 3, 2, 2, 2, 2, 3], [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3,
   3, 4, 4, 4, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6,
   6, 7], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12]]

theorem oddLR23_3_base_spec :
    IsLongRefinement (stringTemplate oddLR23_3_base).toGraph ∧
      degreeSet (stringTemplate oddLR23_3_base).toGraph = {2, 3} :=
  lrTemplate_verify_spec (stringTemplate oddLR23_3_base) 2 3 oddLR23_3_base_adj oddLR23_3_base_tr
    (by decide) (by decide) (by decide)

private def oddLR23_4_0_adj : List (List ℕ) :=
  [[2, 6, 7], [3, 8, 9], [0, 4], [1, 5], [2, 5, 6], [3, 4, 7], [0, 4, 8], [0, 5, 9], [1, 6, 10],
   [1, 7, 11], [8, 11, 12], [9, 10, 12], [10, 11]]

private def oddLR23_4_0_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2], [0, 0, 3,
   3, 2, 2, 1, 1, 1, 1, 2, 2, 3], [0, 0, 1, 1, 3, 3, 2, 2, 2, 2, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3,
   3, 3, 3, 4, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6,
   6, 7], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12]]

theorem oddLR23_4_0_spec :
    IsLongRefinement (stringTemplate (oddLR23_4 0)).toGraph ∧
      degreeSet (stringTemplate (oddLR23_4 0)).toGraph = {2, 3} :=
  lrTemplate_verify_spec (stringTemplate (oddLR23_4 0)) 2 3 oddLR23_4_0_adj oddLR23_4_0_tr
    (by decide) (by decide) (by decide)

private def table1Col2_0_adj : List (List ℕ) :=
  [[2, 6, 7], [3, 8, 9], [0, 3, 4, 12], [1, 2, 5, 12], [2, 5, 6], [3, 4, 7], [0, 4, 8], [0, 5,
   9], [1, 6, 10], [1, 7, 11], [8, 11, 12], [9, 10, 12], [2, 3, 10, 11]]

private def table1Col2_0_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2], [0, 0, 3,
   3, 2, 2, 1, 1, 1, 1, 2, 2, 3], [0, 0, 1, 1, 3, 3, 2, 2, 2, 2, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3,
   3, 3, 3, 4, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6,
   6, 7], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12]]

theorem table1Col2_0_spec :
    IsLongRefinement (table1Col2 0).toGraph ∧
      degreeSet (table1Col2 0).toGraph = {3, 4} :=
  lrTemplate_verify_spec (table1Col2 0) 3 4 table1Col2_0_adj table1Col2_0_tr
    (by decide) (by decide) (by decide)

private def table2Col2_0_adj : List (List ℕ) :=
  [[2, 4, 5], [3, 8, 9], [0, 3, 4, 10], [1, 2, 5, 10], [0, 2, 6], [0, 3, 7], [4, 7, 8], [5, 6,
   9], [1, 6, 10], [1, 7, 10], [2, 3, 8, 9]]

private def table2Col2_0_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 2], [0, 0, 3, 3, 2, 2, 1,
   1, 2, 2, 3], [0, 0, 1, 1, 3, 3, 2, 2, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 1, 2,
   2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]

theorem table2Col2_0_spec :
    IsLongRefinement (table2Col2 0).toGraph ∧
      degreeSet (table2Col2 0).toGraph = {3, 4} :=
  lrTemplate_verify_spec (table2Col2 0) 3 4 table2Col2_0_adj table2Col2_0_tr
    (by decide) (by decide) (by decide)

private def table3Col2_0_adj : List (List ℕ) :=
  [[2, 8, 9], [3, 10, 11], [0, 3, 4], [1, 2, 5], [2, 5, 6], [3, 4, 7], [4, 7, 8, 12], [5, 6, 9,
   12], [0, 6, 10], [0, 7, 11], [1, 8, 12], [1, 9, 12], [6, 7, 10, 11]]

private def table3Col2_0_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 2], [0, 0, 1,
   1, 2, 2, 3, 3, 2, 2, 2, 2, 3], [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 3, 3, 4], [0, 0, 1, 1, 2, 2, 3,
   3, 4, 4, 4, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6,
   6, 7], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11], [0, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12]]

theorem table3Col2_0_spec :
    IsLongRefinement (table3Col2 0).toGraph ∧
      degreeSet (table3Col2 0).toGraph = {3, 4} :=
  lrTemplate_verify_spec (table3Col2 0) 3 4 table3Col2_0_adj table3Col2_0_tr
    (by decide) (by decide) (by decide)

private def s24_16_adj : List (List ℕ) :=
  [[2, 6, 7, 14], [3, 10, 11, 14], [0, 4], [1, 5], [2, 6], [3, 7], [0, 4, 7, 8], [0, 5, 6, 9], [6,
   10, 15, 16], [7, 11, 15, 16], [1, 8, 11, 12], [1, 9, 10, 13], [10, 13], [11, 12], [0, 1, 15,
   17], [8, 9, 14, 17], [8, 9], [14, 15]]

private def s24_16_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0,
   0, 1, 1, 2, 2], [0, 0, 1, 1, 1, 1, 0, 0, 2, 2, 0, 0, 1, 1, 2, 2, 3, 3], [0, 0, 1, 1, 1, 1, 0, 0,
   2, 2, 0, 0, 1, 1, 2, 3, 4, 4], [0, 0, 1, 1, 1, 1, 0, 0, 2, 2, 0, 0, 1, 1, 2, 3, 4, 5], [1, 1, 2,
   2, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6], [0, 0, 3, 3, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 5,
   6, 7], [0, 0, 1, 1, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5, 6, 7, 8], [0, 0, 1, 1, 2, 2, 4, 4, 3, 3, 4,
   4, 5, 5, 6, 7, 8, 9], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10], [0, 1, 2, 2, 3,
   3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 10, 11,
   12], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8,
   9, 9, 10, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 13, 14, 15],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 11, 12, 13, 14, 15, 16, 17]]

theorem sporadicDeg24_16_spec :
    IsLongRefinement (sporadicDeg24 16).toGraph ∧
      degreeSet (sporadicDeg24 16).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 16) 2 4 s24_16_adj s24_16_tr
    (by decide) (by decide) (by decide)

private def s24_17_adj : List (List ℕ) :=
  [[2, 8, 9, 16], [3, 12, 13, 16], [0, 4], [1, 5], [2, 5, 6, 20], [3, 4, 7, 20], [4, 8], [5, 9],
   [0, 6, 9, 10], [0, 7, 8, 11], [8, 12, 17, 18], [9, 13, 17, 18], [1, 10, 13, 14], [1, 11, 12,
   15], [12, 20], [13, 20], [0, 1, 17, 19], [10, 11, 16, 19], [10, 11], [16, 17], [4, 5, 14, 15]]

private def s24_17_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 2, 2, 1, 1, 0, 0,
   0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 2], [1, 1, 0, 0, 3, 3, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 2, 2,
   3], [0, 0, 1, 1, 4, 4, 1, 1, 0, 0, 2, 2, 0, 0, 1, 1, 2, 2, 3, 3, 4], [0, 0, 1, 1, 5, 5, 1, 1, 0,
   0, 2, 2, 0, 0, 1, 1, 2, 3, 4, 4, 5], [0, 0, 1, 1, 6, 6, 1, 1, 0, 0, 2, 2, 0, 0, 1, 1, 2, 3, 4,
   5, 6], [1, 1, 2, 2, 7, 7, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7], [0, 0, 3, 3, 8, 8, 3, 3,
   2, 2, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 8], [0, 0, 1, 1, 9, 9, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5, 6,
   7, 8, 9], [0, 0, 1, 1, 2, 2, 5, 5, 4, 4, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10], [0, 0, 1, 1, 2, 2,
   3, 3, 5, 5, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10, 11], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7,
   8, 9, 10, 11, 12], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 10, 11, 12, 13], [0, 1,
   2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8,
   8, 9, 9, 10, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12,
   13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 14, 15, 16, 17], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 10, 11, 12, 13, 14, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
   13, 14, 15, 16, 17, 18, 19, 20]]

theorem sporadicDeg24_17_spec :
    IsLongRefinement (sporadicDeg24 17).toGraph ∧
      degreeSet (sporadicDeg24 17).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 17) 2 4 s24_17_adj s24_17_tr
    (by decide) (by decide) (by decide)

private def s24_18_adj : List (List ℕ) :=
  [[2, 12, 13, 22], [3, 16, 17, 22], [0, 4], [1, 5], [2, 5, 6, 26], [3, 4, 7, 26], [4, 8, 20, 21],
   [5, 9, 20, 21], [6, 9, 10, 26], [7, 8, 11, 26], [8, 12], [9, 13], [0, 10, 13, 14], [0, 11, 12,
   15], [12, 16, 23, 24], [13, 17, 23, 24], [1, 14, 17, 18], [1, 15, 16, 19], [16, 20], [17, 21],
   [6, 7, 18, 21], [6, 7, 19, 20], [0, 1, 23, 25], [14, 15, 22, 25], [14, 15], [22, 23], [4, 5, 8,
   9]]

private def s24_18_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1], [0, 0, 1, 1,
   0, 0, 2, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 2], [1, 1, 2, 2, 0, 0, 3, 3,
   0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 0, 1, 1, 2, 2, 3], [2, 2, 0, 0, 1, 1, 4, 4, 1, 1, 0, 0,
   2, 2, 2, 2, 2, 2, 0, 0, 1, 1, 2, 2, 3, 3, 4], [0, 0, 1, 1, 2, 2, 5, 5, 2, 2, 1, 1, 0, 0, 3, 3,
   0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 0, 1, 1, 2, 2, 6, 6, 2, 2, 1, 1, 0, 0, 3, 3, 0, 0, 1, 1,
   2, 2, 3, 4, 5, 5, 6], [0, 0, 1, 1, 2, 2, 7, 7, 2, 2, 1, 1, 0, 0, 3, 3, 0, 0, 1, 1, 2, 2, 3, 4,
   5, 6, 7], [1, 1, 2, 2, 3, 3, 8, 8, 3, 3, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 8], [0,
   0, 3, 3, 4, 4, 9, 9, 4, 4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6, 7, 8, 9], [0, 0, 1, 1, 5,
   5, 10, 10, 5, 5, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10], [0, 0, 1, 1, 2, 2, 11, 11,
   6, 6, 5, 5, 4, 4, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10, 11], [0, 0, 1, 1, 2, 2, 3, 3, 7, 7, 6, 6,
   5, 5, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10, 11, 12], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 7, 7, 6, 6, 5,
   5, 6, 6, 7, 7, 8, 8, 9, 10, 11, 12, 13], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 7, 7, 6, 6, 7, 7,
   8, 8, 9, 9, 10, 11, 12, 13, 14], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9,
   10, 10, 11, 12, 13, 14, 15], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11,
   11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12,
   12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
   13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13,
   14, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14,
   14, 15, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14,
   15, 15, 16, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15,
   15, 16, 16, 17, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
   16, 16, 17, 17, 18, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
   15, 16, 17, 18, 18, 19, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
   14, 15, 16, 17, 18, 19, 20, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
   13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]]

theorem sporadicDeg24_18_spec :
    IsLongRefinement (sporadicDeg24 18).toGraph ∧
      degreeSet (sporadicDeg24 18).toGraph = {2, 4} :=
  lrTemplate_verify_spec (sporadicDeg24 18) 2 4 s24_18_adj s24_18_tr
    (by decide) (by decide) (by decide)

private def s34_15_adj : List (List ℕ) :=
  [[2, 4, 5, 10], [3, 8, 9, 10], [0, 4, 15], [1, 5, 15], [0, 2, 5, 6], [0, 3, 4, 7], [4, 8, 11,
   12], [5, 9, 11, 12], [1, 6, 9, 14], [1, 7, 8, 14], [0, 1, 11, 13], [6, 7, 10, 13], [6, 7, 13],
   [10, 11, 12], [8, 9, 15], [2, 3, 14]]

private def s34_15_tr : List (List ℕ) :=
  [[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1,
   2], [0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 3], [0, 0, 3, 3, 0, 0, 1, 1, 0, 0, 1, 1, 2, 2,
   3, 4], [0, 0, 4, 4, 0, 0, 1, 1, 0, 0, 1, 2, 3, 3, 4, 5], [0, 0, 5, 5, 0, 0, 1, 1, 0, 0, 1, 2, 3,
   4, 5, 6], [1, 1, 6, 6, 1, 1, 0, 0, 1, 1, 2, 3, 4, 5, 6, 7], [0, 0, 7, 7, 2, 2, 1, 1, 2, 2, 3, 4,
   5, 6, 7, 8], [0, 0, 1, 1, 3, 3, 2, 2, 3, 3, 4, 5, 6, 7, 8, 9], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5,
   6, 7, 8, 9, 10], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 4, 5, 5, 6,
   6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4,
   5, 6, 7, 8, 8, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]

theorem sporadicDeg34_15_spec :
    IsLongRefinement (sporadicDeg34 15).toGraph ∧
      degreeSet (sporadicDeg34 15).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 15) 3 4 s34_15_adj s34_15_tr
    (by decide) (by decide) (by decide)

private def s34_16_adj : List (List ℕ) :=
  [[2, 8, 9, 16], [3, 12, 13, 16], [0, 3, 4], [1, 2, 5], [2, 5, 6, 20], [3, 4, 7, 20], [4, 7, 8],
   [5, 6, 9], [0, 6, 9, 10], [0, 7, 8, 11], [8, 12, 17, 18], [9, 13, 17, 18], [1, 10, 13, 14], [1,
   11, 12, 15], [12, 15, 20], [13, 14, 20], [0, 1, 17, 19], [10, 11, 16, 19], [10, 11, 19], [16,
   17, 18], [4, 5, 14, 15]]

private def s34_16_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 2, 2, 1, 1, 0, 0,
   0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 2], [1, 1, 0, 0, 3, 3, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 2, 2,
   3], [0, 0, 1, 1, 4, 4, 1, 1, 0, 0, 2, 2, 0, 0, 1, 1, 2, 2, 3, 3, 4], [0, 0, 1, 1, 5, 5, 1, 1, 0,
   0, 2, 2, 0, 0, 1, 1, 2, 3, 4, 4, 5], [0, 0, 1, 1, 6, 6, 1, 1, 0, 0, 2, 2, 0, 0, 1, 1, 2, 3, 4,
   5, 6], [1, 1, 2, 2, 7, 7, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7], [0, 0, 3, 3, 8, 8, 3, 3,
   2, 2, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 8], [0, 0, 1, 1, 9, 9, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5, 6,
   7, 8, 9], [0, 0, 1, 1, 2, 2, 5, 5, 4, 4, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10], [0, 0, 1, 1, 2, 2,
   3, 3, 5, 5, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10, 11], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7,
   8, 9, 10, 11, 12], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 10, 11, 12, 13], [0, 1,
   2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8,
   8, 9, 9, 10, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12,
   13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 14, 15, 16, 17], [0,
   1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 10, 11, 12, 13, 14, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
   13, 14, 15, 16, 17, 18, 19, 20]]

theorem sporadicDeg34_16_spec :
    IsLongRefinement (sporadicDeg34 16).toGraph ∧
      degreeSet (sporadicDeg34 16).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 16) 3 4 s34_16_adj s34_16_tr
    (by decide) (by decide) (by decide)

private def s34_17_adj : List (List ℕ) :=
  [[2, 12, 13, 22], [3, 16, 17, 22], [0, 3, 4], [1, 2, 5], [2, 5, 6, 26], [3, 4, 7, 26], [4, 8,
   20, 21], [5, 9, 20, 21], [6, 9, 10, 26], [7, 8, 11, 26], [8, 11, 12], [9, 10, 13], [0, 10, 13,
   14], [0, 11, 12, 15], [12, 16, 23, 24], [13, 17, 23, 24], [1, 14, 17, 18], [1, 15, 16, 19], [16,
   19, 20], [17, 18, 21], [6, 7, 18, 21], [6, 7, 19, 20], [0, 1, 23, 25], [14, 15, 22, 25], [14,
   15, 25], [22, 23, 24], [4, 5, 8, 9]]

private def s34_17_tr : List (List ℕ) :=
  [[1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1], [0, 0, 1, 1,
   0, 0, 2, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 2], [1, 1, 2, 2, 0, 0, 3, 3,
   0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 0, 1, 1, 2, 2, 3], [2, 2, 0, 0, 1, 1, 4, 4, 1, 1, 0, 0,
   2, 2, 2, 2, 2, 2, 0, 0, 1, 1, 2, 2, 3, 3, 4], [0, 0, 1, 1, 2, 2, 5, 5, 2, 2, 1, 1, 0, 0, 3, 3,
   0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5], [0, 0, 1, 1, 2, 2, 6, 6, 2, 2, 1, 1, 0, 0, 3, 3, 0, 0, 1, 1,
   2, 2, 3, 4, 5, 5, 6], [0, 0, 1, 1, 2, 2, 7, 7, 2, 2, 1, 1, 0, 0, 3, 3, 0, 0, 1, 1, 2, 2, 3, 4,
   5, 6, 7], [1, 1, 2, 2, 3, 3, 8, 8, 3, 3, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 8], [0,
   0, 3, 3, 4, 4, 9, 9, 4, 4, 3, 3, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6, 7, 8, 9], [0, 0, 1, 1, 5,
   5, 10, 10, 5, 5, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10], [0, 0, 1, 1, 2, 2, 11, 11,
   6, 6, 5, 5, 4, 4, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10, 11], [0, 0, 1, 1, 2, 2, 3, 3, 7, 7, 6, 6,
   5, 5, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10, 11, 12], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 7, 7, 6, 6, 5,
   5, 6, 6, 7, 7, 8, 8, 9, 10, 11, 12, 13], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 7, 7, 6, 6, 7, 7,
   8, 8, 9, 9, 10, 11, 12, 13, 14], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9,
   10, 10, 11, 12, 13, 14, 15], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11,
   11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12,
   12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
   13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13,
   14, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14,
   14, 15, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14,
   15, 15, 16, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15,
   15, 16, 16, 17, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
   16, 16, 17, 17, 18, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
   15, 16, 17, 18, 18, 19, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
   14, 15, 16, 17, 18, 19, 20, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
   13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]]

theorem sporadicDeg34_17_spec :
    IsLongRefinement (sporadicDeg34 17).toGraph ∧
      degreeSet (sporadicDeg34 17).toGraph = {3, 4} :=
  lrTemplate_verify_spec (sporadicDeg34 17) 3 4 s34_17_adj s34_17_tr
    (by decide) (by decide) (by decide)

/-- Every `sporadicDeg24 i` (`i : Fin 19`) is a long-refinement graph with `degreeSet = {2, 4}`. -/
theorem sporadicDeg24_spec :
    ∀ i : Fin 19, IsLongRefinement (sporadicDeg24 i).toGraph ∧
      degreeSet (sporadicDeg24 i).toGraph = {2, 4}
  | ⟨0, _⟩ => sporadicDeg24_0_spec
  | ⟨1, _⟩ => sporadicDeg24_1_spec
  | ⟨2, _⟩ => sporadicDeg24_2_spec
  | ⟨3, _⟩ => sporadicDeg24_3_spec
  | ⟨4, _⟩ => sporadicDeg24_4_spec
  | ⟨5, _⟩ => sporadicDeg24_5_spec
  | ⟨6, _⟩ => sporadicDeg24_6_spec
  | ⟨7, _⟩ => sporadicDeg24_7_spec
  | ⟨8, _⟩ => sporadicDeg24_8_spec
  | ⟨9, _⟩ => sporadicDeg24_9_spec
  | ⟨10, _⟩ => sporadicDeg24_10_spec
  | ⟨11, _⟩ => sporadicDeg24_11_spec
  | ⟨12, _⟩ => sporadicDeg24_12_spec
  | ⟨13, _⟩ => sporadicDeg24_13_spec
  | ⟨14, _⟩ => sporadicDeg24_14_spec
  | ⟨15, _⟩ => sporadicDeg24_15_spec
  | ⟨16, _⟩ => sporadicDeg24_16_spec
  | ⟨17, _⟩ => sporadicDeg24_17_spec
  | ⟨18, _⟩ => sporadicDeg24_18_spec
  | ⟨_ + 19, h⟩ => absurd h (by omega)

/-- Every `sporadicDeg34 i` (`i : Fin 18`) is a long-refinement graph with `degreeSet = {3, 4}`. -/
theorem sporadicDeg34_spec :
    ∀ i : Fin 18, IsLongRefinement (sporadicDeg34 i).toGraph ∧
      degreeSet (sporadicDeg34 i).toGraph = {3, 4}
  | ⟨0, _⟩ => sporadicDeg34_0_spec
  | ⟨1, _⟩ => sporadicDeg34_1_spec
  | ⟨2, _⟩ => sporadicDeg34_2_spec
  | ⟨3, _⟩ => sporadicDeg34_3_spec
  | ⟨4, _⟩ => sporadicDeg34_4_spec
  | ⟨5, _⟩ => sporadicDeg34_5_spec
  | ⟨6, _⟩ => sporadicDeg34_6_spec
  | ⟨7, _⟩ => sporadicDeg34_7_spec
  | ⟨8, _⟩ => sporadicDeg34_8_spec
  | ⟨9, _⟩ => sporadicDeg34_9_spec
  | ⟨10, _⟩ => sporadicDeg34_10_spec
  | ⟨11, _⟩ => sporadicDeg34_11_spec
  | ⟨12, _⟩ => sporadicDeg34_12_spec
  | ⟨13, _⟩ => sporadicDeg34_13_spec
  | ⟨14, _⟩ => sporadicDeg34_14_spec
  | ⟨15, _⟩ => sporadicDeg34_15_spec
  | ⟨16, _⟩ => sporadicDeg34_16_spec
  | ⟨17, _⟩ => sporadicDeg34_17_spec
  | ⟨_ + 18, h⟩ => absurd h (by omega)

/-! ### Compiling counterexample and non-isomorphism witnesses for `## Formalization Notes` -/

private def s1x_adj : List (List ℕ) :=
  [[2, 4, 5], [3, 8, 9], [0, 3, 4], [1, 2, 5], [0, 2, 6], [0, 3, 7], [4, 8, 10], [5, 9, 10], [1,
   6, 9], [1, 7, 8], [6, 7]]

private def s1x_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 2], [0, 0, 0, 0, 2, 2, 1,
   1, 2, 2, 3], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5]]

/-- `G(S 1 X 1_2 X)` (mentioned in Lemma 5.14, `main.tex:1411, 1479`) has `deg = {2, 3}` but is
not a long-refinement graph (at iteration `4` it jumps from `4` to `6` color classes). -/
theorem not_isLongRefinement_stringS1X1_2X :
    degreeSet (stringGraph stringS1X1_2X) = {2, 3} ∧
    ¬ IsLongRefinement (stringGraph stringS1X1_2X) := by
  refine ⟨(degreeSet_eq_of_iso (lrTemplateIsoFin _)).trans
    ((fastDegreeSetEq_eq_true_iff _ 2 3).1 (by decide)), fun h ↦ ?_⟩
  exact not_isLongRefinement_of_verifyNotLRTrace
    (lrTemplateFinGraph (stringTemplate stringS1X1_2X)) s1x_adj s1x_tr (by decide) (by decide)
    (isLongRefinement_of_iso (lrTemplateIsoFin _) h)

private def s11_adj : List (List ℕ) :=
  [[2, 6, 7], [3, 8, 9], [0, 3, 4], [1, 2, 5], [2, 5, 6], [3, 4, 7], [0, 4, 8], [0, 5, 9], [1,
   6, 9], [1, 7, 8]]

private def s11_tr : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `G(S 1 1 X X)` (mentioned in Lemma 5.15, `main.tex:1498`) is `3`-regular and hence not a
long-refinement graph. -/
theorem not_isLongRefinement_stringS11XX :
    ¬ IsLongRefinement (stringGraph stringS11XX) := fun h ↦
  not_isLongRefinement_of_verifyNotLRTrace
    (lrTemplateFinGraph (stringTemplate stringS11XX)) s11_adj s11_tr (by decide) (by decide)
    (isLongRefinement_of_iso (lrTemplateIsoFin _) h)

private def lit2_adj : List (List ℕ) :=
  [[3, 4, 7, 8], [3, 9, 10], [4, 11, 12], [0, 1, 5], [0, 2, 6], [3, 7, 13, 14], [4, 8, 13, 14],
   [0, 5, 9], [0, 6, 10], [1, 7, 11], [1, 8, 12], [2, 9, 13], [2, 10, 14], [5, 6, 11], [5, 6,
   12]]

private def lit2_tr : List (List ℕ) :=
  [[0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 1, 1, 2, 2],
   [0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 1, 1, 2, 2]]

/-- The literal `k = 0` (`N = 15`) graph of printed Table 2, Column 1 (`main.tex:1436-1456`) has
`degreeSet = {3, 4}` but stabilizes after `2 < 14` iterations (`¬ IsLongRefinement`). -/
theorem counterexample_literal_table2_col1_zero :
    degreeSet literalTable2Col1_0 = {3, 4} ∧ ¬ IsLongRefinement literalTable2Col1_0 :=
  ⟨(fastDegreeSetEq_eq_true_iff literalTable2Col1_0 3 4).1 (by decide),
    not_isLongRefinement_of_verifyNotLRTrace literalTable2Col1_0 lit2_adj lit2_tr
      (by decide) (by decide)⟩

/-- Counterexample to unguarded Lemma 4.8 (`lem:first-symmetry-neighbours`, `main.tex:707-714`) at
`h = 0, b = a + 2`: in `G(S 0 X 1 X_2)` (`oddLR23_2_base`, `a = 2, b = 4`), `C_{p-1} = P_2 ∪ P_4`
has uniform degree `1` (neither `0` nor `|P_3| = 2`) into `P_3 ∈ π^{p-2}`. -/
theorem counterexample_lem_first_symmetry_neighbours_mid :
    let T := stringTemplate oddLR23_2_base
    IsLongRefinement T.toGraph ∧
    T.a = 2 ∧ T.b = 4 ∧
    classDeg T.toGraph (T.c4 0) (T.pSet 3) = some 1 := by
  refine ⟨oddLR23_2_base_spec.1, by decide, by decide, ?_⟩
  let T := stringTemplate oddLR23_2_base
  have ha : 2 ≤ T.a := by decide
  have hab : T.a < T.b := by decide
  have h1 : classDeg T.toGraph (T.pSet 2) (T.pSet 3) = some 1 :=
    T.classDeg_pSet_consec ha hab (by decide) (by decide) (Or.inl rfl)
  have h2 : classDeg T.toGraph (T.pSet 4) (T.pSet 3) = some 1 :=
    T.classDeg_pSet_consec ha hab (by decide) (by decide) (Or.inr rfl)
  exact classDeg_union_left h1 h2

/-- Counterexample to Theorem 6.4 (`thm:deg-24`, `main.tex:1620-1624`) and Theorem 6.5
(`thm:deg-34`, `main.tex:1626-1630`): `sporadicDeg24 15` (order `19`, `deg = {2, 4}`) is a
long-refinement graph not isomorphic to any of the `12` Figure graphs `sporadicDeg24 0..11` (none
of which has order `19`), `sporadicDeg24 12` (`fig:d=l-deg34-13A`, listed in Theorem 6.5) has
`degreeSet = {2, 4} ≠ {3, 4}`, and `sporadicDeg34 11` (order `14`, `deg = {3, 4}`) is a
long-refinement graph not isomorphic to any of `sporadicDeg34 0..6` or any member of Tables 1–3. -/
theorem counterexample_thm_deg_24_and_34 :
    (IsLongRefinement (sporadicDeg24 15).toGraph ∧
      degreeSet (sporadicDeg24 15).toGraph = {2, 4} ∧
      ∀ i : Fin 12,
        IsEmpty ((sporadicDeg24 15).toGraph ≃g (sporadicDeg24 ⟨i.1, by omega⟩).toGraph)) ∧
    (IsLongRefinement (sporadicDeg24 12).toGraph ∧
      degreeSet (sporadicDeg24 12).toGraph = {2, 4} ∧
      degreeSet (sporadicDeg24 12).toGraph ≠ {3, 4}) ∧
    (IsLongRefinement (sporadicDeg34 11).toGraph ∧
      degreeSet (sporadicDeg34 11).toGraph = {3, 4} ∧
      (∀ i : Fin 7,
        IsEmpty ((sporadicDeg34 11).toGraph ≃g (sporadicDeg34 ⟨i.1, by omega⟩).toGraph)) ∧
      (∀ T, IsInfiniteDeg34Template T →
        IsEmpty ((sporadicDeg34 11).toGraph ≃g T.toGraph))) := by
  refine ⟨⟨(sporadicDeg24_spec 15).1, (sporadicDeg24_spec 15).2, fun i ↦ ⟨fun e ↦ ?_⟩⟩,
    ⟨(sporadicDeg24_spec 12).1, (sporadicDeg24_spec 12).2, ?_⟩,
    ⟨(sporadicDeg34_spec 11).1, (sporadicDeg34_spec 11).2, fun i ↦ ⟨fun e ↦ ?_⟩,
      fun T hT ↦ ⟨fun e ↦ ?_⟩⟩⟩
  · have hc := Fintype.card_congr e.toEquiv
    rw [LRTemplate.card_vertex, LRTemplate.card_vertex] at hc
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp [sporadicDeg24_eq_cases] at hc
  · rw [(sporadicDeg24_spec 12).2]; decide
  · have hc := Fintype.card_congr e.toEquiv
    rw [LRTemplate.card_vertex, LRTemplate.card_vertex] at hc
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp [sporadicDeg34_eq_cases] at hc
  · have hc := Fintype.card_congr e.toEquiv
    rw [LRTemplate.card_vertex, LRTemplate.card_vertex,
      show 2 * (sporadicDeg34 11).nP + (sporadicDeg34 11).nS = 14 from rfl] at hc
    rcases hT with ⟨k, rfl⟩ | ⟨n, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩ <;>
      simp only [table1Col1_eq_mk, table1Col2_eq_mk, table2Col1_eq_mk, table2Col2_eq_mk,
        table3Col1_eq_mk, table3Col2_eq_mk, mkLRTemplate_nP, mkLRTemplate_nS] at hc <;> omega

end Papers.arxiv_2510_20802
