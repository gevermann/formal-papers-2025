module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05176.HenselGcdProg
public import Papers.arxiv_2511_05176.LocalSplit
public import Papers.arxiv_2511_05176.WordListProg

import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Uselessness/Stability Checks, GS Refinement Invariants, and Codeword Extraction

Deterministic `FieldProg F` tests for uselessness and point stability (`bivarIsUselessProg`,
`isStableAtProg`, `findUnstablePointProg`), the Guruswami--Sudan Step 2 potential function and
refinement invariants (`gsPotential`, `IsValidGSState`), and deterministic Step 3
codeword extraction (`extractFromStableProg`, `extractFromStableListProg`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2511_05176.bivarIsUselessProg`,
  `Papers.arxiv_2511_05176.eval_bivarIsUselessProg`,
  `Papers.arxiv_2511_05176.cost_bivarIsUselessProg`: deterministic uselessness check on `αs`.
* `Papers.arxiv_2511_05176.isStableAtProg`, `Papers.arxiv_2511_05176.eval_isStableAtProg`,
  `Papers.arxiv_2511_05176.findUnstablePointProg`,
  `Papers.arxiv_2511_05176.findUnstablePointProg_spec`: deterministic point and word stability
  tests.
* `Papers.arxiv_2511_05176.gsPotential`, `Papers.arxiv_2511_05176.gsPotential_drop_of_split`,
  `Papers.arxiv_2511_05176.IsValidGSState`, `Papers.arxiv_2511_05176.isValidGSState_step`,
  `Papers.arxiv_2511_05176.zeros_match_agreements_of_isValidGSState`: refinement potential drop,
  state invariant preservation, survival of list polynomials, and zero-agreement matching.
* `Papers.arxiv_2511_05176.extractFromStableProg`,
  `Papers.arxiv_2511_05176.extractFromStableListProg`,
  `Papers.arxiv_2511_05176.extractFromStableListProg_spec`: deterministic Step 3 interpolation
  from stable bivariate factors.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  Section 5.2–5.4 (`\label{algo:det-gs-algo}`, Step 2 potential-drop
  termination lemma, Step 3 extraction).

## Formalization notes

* The Step 2 loop-termination lemma uses `IsStableTypeB` with
  `1 ≤ (evalBivarXRingHom α g).natDegree` from `LocalSplit.lean`, ensuring every primitive
  non-useless `Y`-degree-`1` factor is stable.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

universe u

/-! ### 1. Deterministic Uselessness and Stability Checks (`FieldProg F`) -/

/-- Deterministically tests whether `g ∈ F[X][Y]` is useless at any point `α ∈ αs`, i.e., whether
`g(α, Y)` is a nonzero field constant (`natDegree = 0`). -/
noncomputable def bivarIsUselessProg {F : Type u} [Field F] (g : F[X][Y]) (αs : List F)
    (dX dY : ℕ) : FieldProg F Bool :=
  match αs with
  | [] => .pure false
  | α :: rest =>
      (bivarEvalXProg g α dX dY).bind fun p ↦
        (polyFindDegProg p dY).bind fun optDeg ↦
          if optDeg == some 0 then .pure true else bivarIsUselessProg g rest dX dY

/-- Correctness of `bivarIsUselessProg` when `degX g ≤ dX` and `g.natDegree ≤ dY`. -/
theorem eval_bivarIsUselessProg {F : Type u} [Field F] [DecidableEq F] (g : F[X][Y])
    (αs : List F) (dX dY : ℕ) (hdX : degX g ≤ dX) (hdY : g.natDegree ≤ dY) :
    (bivarIsUselessProg g αs dX dY).eval =
      @decide (IsUseless g {α | α ∈ αs}) (Classical.propDecidable _) := by
  classical
  induction αs with
  | nil => simp [bivarIsUselessProg, isUseless_iff]
  | cons α rest ih =>
    have hspec_deg : (evalBivarXRingHom α g).natDegree ≤ dY := by
      rw [evalBivarXRingHom_apply]; exact Polynomial.natDegree_map_le.trans hdY
    have hev_x := eval_bivarEvalXProg g α dX dY hdX hdY
    have hev_d := eval_polyFindDegProg (evalBivarXRingHom α g) dY hspec_deg
    rw [bivarIsUselessProg, FieldProg.eval_bind, hev_x, FieldProg.eval_bind, hev_d]
    by_cases huse : IsUselessAt g α
    · obtain ⟨hd0, hne⟩ := isUselessAt_iff.mp huse
      simp only [hne, ↓reduceIte, hd0, beq_self_eq_true, FieldProg.eval_pure]
      exact (decide_eq_true (isUseless_iff.mpr ⟨α, List.mem_cons_self, huse⟩)).symm
    · have hopt : ((if evalBivarXRingHom α g = 0 then none
          else some (evalBivarXRingHom α g).natDegree) == some 0) = false := by
        by_cases h0 : evalBivarXRingHom α g = 0
        · simp [h0]
        · have hdne : (evalBivarXRingHom α g).natDegree ≠ 0 :=
            fun hd0 ↦ huse (isUselessAt_iff.mpr ⟨hd0, h0⟩)
          simp [h0, hdne]
      simp only [hopt, Bool.false_eq_true, ↓reduceIte, ih]
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · rw [isUseless_iff, isUseless_iff]
        rintro ⟨γ, hγ, hg⟩; exact ⟨γ, List.mem_cons_of_mem α hγ, hg⟩
      · rw [isUseless_iff, isUseless_iff]
        rintro ⟨γ, hγ, hg⟩
        rcases List.mem_cons.mp hγ with rfl | hrest
        · exact absurd hg huse
        · exact ⟨γ, hrest, hg⟩

/-- `bivarIsUselessProg g αs dX dY` executes at most
`αs.length * (2 * (dX + 1) * (dY + 1) + dY + 1)` elementary field operations. -/
theorem cost_bivarIsUselessProg {F : Type u} [Field F] [DecidableEq F] (g : F[X][Y])
    (αs : List F) (dX dY : ℕ) :
    (bivarIsUselessProg g αs dX dY).cost ≤
      αs.length * (2 * (dX + 1) * (dY + 1) + dY + 1) := by
  induction αs with
  | nil => simp [bivarIsUselessProg]
  | cons α rest ih =>
    rw [bivarIsUselessProg, FieldProg.cost_bind, FieldProg.cost_bind, List.length_cons]
    have h1 := cost_bivarEvalXProg g α dX dY
    have h2 := cost_polyFindDegProg (bivarEvalXProg g α dX dY).eval dY
    split_ifs
    · simp only [FieldProg.cost_pure]; nlinarith
    · nlinarith

/-- Deterministically tests whether `g ∈ F[X][Y]` is stable at `(α, β)`. -/
noncomputable def isStableAtProg {F : Type u} [Field F] (g : F[X][Y]) (α β : F)
    (dX dY : ℕ) : FieldProg F Bool :=
  (bivarEvalXProg g α dX dY).bind fun p ↦
    (polyFindDegProg p dY).bind fun optDeg ↦
      match optDeg with
      | none => .pure false
      | some dP =>
          (polySplitRootPowerProg p β dY).bind fun mp ↦
            (polyFindDegProg mp.2 dY).map fun optHat ↦
              decide (1 ≤ dP) && (decide (mp.1 = 0) || (optHat == some 0))

private lemma isStableAt_iff_split {F : Type*} [Field F] (g : F[X][Y]) (α β : F) :
    IsStableAt g α β ↔
      1 ≤ (evalBivarXRingHom α g).natDegree ∧
        (localRootMult g α β = 0 ∨ (localRootCofactor g α β).natDegree = 0) := by
  by_cases hg : evalBivarXRingHom α g = 0
  · simp [isStableAt_iff, isStableTypeA_iff, isStableTypeB_iff, hg]
  · obtain ⟨hA0, hB0, hC0, hD0⟩ := evalBivarXRingHom_localParts_ne_zero g α β
    have hAB0 : evalBivarXRingHom α (localPartA g α β * localPartB g α β) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero hA0 hB0
    have hABC0 : evalBivarXRingHom α
        (localPartA g α β * localPartB g α β * localPartC g α β) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero hAB0 hC0
    have hmB : localRootMult (localPartB g α β) α β = 0 := by
      rcases localPartB_eq_one_or_isClassB g α β with h1 | hB
      · rw [h1, localRootMult_one]
      · exact ((isClassB_iff_localRoot hB0).mp hB).1
    have hmD : localRootMult (localPartD g α β) α β = 0 :=
      ((isClassD_iff_localRoot hD0).mp (isClassD_localPartD g α β)).1
    have hdA : (localRootCofactor (localPartA g α β) α β).natDegree = 0 := by
      rcases localPartA_eq_one_or_isClassA g α β with h1 | hA
      · rw [h1, localRootCofactor_one, Polynomial.natDegree_one]
      · exact ((isClassA_iff_localRoot hA0).mp hA).2
    have hdD : (localRootCofactor (localPartD g α β) α β).natDegree = 0 :=
      ((isClassD_iff_localRoot hD0).mp (isClassD_localPartD g α β)).2
    have hroot_eq := localRoot_of_associated
      (associated_mul_localParts_of_evalBivarXRingHom_ne_zero hg β) α β
    have hm_lt : localRootMult g α β = 0 ↔
        localRootMult (localPartA g α β) α β = 0 ∧
          localRootMult (localPartC g α β) α β = 0 := by
      rw [hroot_eq.1, localRootMult_mul hABC0 hD0, localRootMult_mul hAB0 hC0,
        localRootMult_mul hA0 hB0, hmB, hmD]
      omega
    have hd_lt : (localRootCofactor g α β).natDegree = 0 ↔
        (localRootCofactor (localPartB g α β) α β).natDegree = 0 ∧
          (localRootCofactor (localPartC g α β) α β).natDegree = 0 := by
      rw [hroot_eq.2, natDegree_localRootCofactor_mul hABC0 hD0,
        natDegree_localRootCofactor_mul hAB0 hC0, natDegree_localRootCofactor_mul hA0 hB0,
        hdA, hdD]
      omega
    have hA1 : localPartA g α β = 1 ↔ localRootMult (localPartA g α β) α β = 0 := by
      rcases localPartA_eq_one_or_isClassA g α β with h1 | hA
      · simp [h1]
      · have hne : localPartA g α β ≠ 1 := fun h1 ↦ by
          rw [h1] at hA; exact absurd (isClassA_iff.mp hA).1 (by simp)
        have hm := ((isClassA_iff_localRoot hA0).mp hA).1
        exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩
    have hB1 : localPartB g α β = 1 ↔
        (localRootCofactor (localPartB g α β) α β).natDegree = 0 := by
      rcases localPartB_eq_one_or_isClassB g α β with h1 | hB
      · rw [h1, localRootCofactor_one, Polynomial.natDegree_one]; simp
      · have hne : localPartB g α β ≠ 1 := fun h1 ↦ by
          rw [h1] at hB; exact absurd (isClassB_iff.mp hB).2 (by simp)
        have hd := ((isClassB_iff_localRoot hB0).mp hB).2
        exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩
    have hC1m : localPartC g α β = 1 ↔ localRootMult (localPartC g α β) α β = 0 := by
      rcases localPartC_eq_one_or_isClassC g α β with h1 | hC
      · simp [h1]
      · have hne : localPartC g α β ≠ 1 := fun h1 ↦ by
          rw [h1] at hC; have := hC.two_le_natDegree_evalBivarXRingHom; simp at this
        have hm := ((isClassC_iff_localRoot hC0).mp hC).1
        exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩
    have hC1d : localPartC g α β = 1 ↔
        (localRootCofactor (localPartC g α β) α β).natDegree = 0 := by
      rcases localPartC_eq_one_or_isClassC g α β with h1 | hC
      · rw [h1, localRootCofactor_one, Polynomial.natDegree_one]; simp
      · have hne : localPartC g α β ≠ 1 := fun h1 ↦ by
          rw [h1] at hC; have := hC.two_le_natDegree_evalBivarXRingHom; simp at this
        have hd := ((isClassC_iff_localRoot hC0).mp hC).2
        exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩
    rw [isStableAt_iff, isStableTypeA_iff_localParts, isStableTypeB_iff_localParts,
      hm_lt, hd_lt, ← hA1, ← hB1, ← hC1m, ← hC1d]
    constructor
    · rintro (⟨hd, hB, hC⟩ | ⟨hd, hA, hC⟩)
      · exact ⟨hd, Or.inr ⟨hB, hC⟩⟩
      · exact ⟨hd, Or.inl ⟨hA, hC⟩⟩
    · rintro ⟨hd, ⟨hA, hC⟩ | ⟨hB, hC⟩⟩
      · exact Or.inr ⟨hd, hA, hC⟩
      · exact Or.inl ⟨hd, hB, hC⟩

/-- Correctness of `isStableAtProg` when `degX g ≤ dX` and `g.natDegree ≤ dY`. -/
theorem eval_isStableAtProg {F : Type u} [Field F] [DecidableEq F] (g : F[X][Y]) (α β : F)
    (dX dY : ℕ) (hdX : degX g ≤ dX) (hdY : g.natDegree ≤ dY) :
    (isStableAtProg g α β dX dY).eval =
      @decide (IsStableAt g α β) (Classical.propDecidable _) := by
  classical
  have hspec_deg : (evalBivarXRingHom α g).natDegree ≤ dY := by
    rw [evalBivarXRingHom_apply]; exact Polynomial.natDegree_map_le.trans hdY
  have hev_x := eval_bivarEvalXProg g α dX dY hdX hdY
  have hev_d := eval_polyFindDegProg (evalBivarXRingHom α g) dY hspec_deg
  rw [isStableAtProg, FieldProg.eval_bind, hev_x, FieldProg.eval_bind, hev_d]
  by_cases hg0 : evalBivarXRingHom α g = 0
  · have hns : ¬ IsStableAt g α β := by
      rw [isStableAt_iff_split, hg0, Polynomial.natDegree_zero]; omega
    simp only [hg0, ↓reduceIte, FieldProg.eval_pure]
    exact (decide_eq_false hns).symm
  · simp only [hg0, ↓reduceIte, FieldProg.eval_bind, FieldProg.eval_map]
    obtain ⟨hfac, hne, hdeg_add⟩ :=
      polySplitRootPowerProg_spec (evalBivarXRingHom α g) β dY hg0 hspec_deg
    obtain ⟨hm, hcof⟩ := eq_localRootMult_and_cofactor hfac hne
    set mp := (polySplitRootPowerProg (evalBivarXRingHom α g) β dY).eval
    have hcof_deg : mp.2.natDegree ≤ dY := by omega
    have hhat0 : mp.2 ≠ 0 := fun h0 ↦ hne (by simp [h0])
    rw [eval_polyFindDegProg mp.2 dY hcof_deg]
    simp only [hhat0, ↓reduceIte]
    have hst : IsStableAt g α β ↔
        1 ≤ (evalBivarXRingHom α g).natDegree ∧ (mp.1 = 0 ∨ mp.2.natDegree = 0) := by
      rw [isStableAt_iff_split, ← hm, ← hcof]
    have hbeq : (some mp.2.natDegree == some 0) = decide (mp.2.natDegree = 0) := by
      by_cases h : mp.2.natDegree = 0 <;> simp [h]
    rw [hbeq]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact hst.symm

/-- `isStableAtProg g α β dX dY` executes at most `25 * (dX + dY + 1) ^ 2` elementary field
operations. -/
theorem cost_isStableAtProg {F : Type u} [Field F] [DecidableEq F] (g : F[X][Y]) (α β : F)
    (dX dY : ℕ) : (isStableAtProg g α β dX dY).cost ≤ 25 * (dX + dY + 1) ^ 2 := by
  rw [isStableAtProg, FieldProg.cost_bind, FieldProg.cost_bind]
  have h1 := cost_bivarEvalXProg g α dX dY
  set p := (bivarEvalXProg g α dX dY).eval
  have h2 := cost_polyFindDegProg p dY
  cases (polyFindDegProg p dY).eval with
  | none =>
    simp only [FieldProg.cost_pure, add_zero]
    nlinarith
  | some dP =>
    rw [FieldProg.cost_bind, FieldProg.cost_map]
    have h3 := cost_polySplitRootPowerProg p β dY
    have h4 := cost_polyFindDegProg (polySplitRootPowerProg p β dY).eval.2 dY
    nlinarith

private noncomputable def findUnstableAux {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (g : F[X][Y]) (dX dY : ℕ) : List (Fin n) → FieldProg F (Option (Fin n))
  | [] => .pure none
  | j :: js =>
      (isStableAtProg g (w j).1 (w j).2 dX dY).bind fun ok ↦
        if ok then findUnstableAux w g dX dY js else .pure (some j)

private theorem findUnstableAux_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (g : F[X][Y]) (dX dY : ℕ) (hdX : degX g ≤ dX) (hdY : g.natDegree ≤ dY)
    (js : List (Fin n)) :
    (match (findUnstableAux w g dX dY js).eval with
      | some j => ¬ IsStableAt g (w j).1 (w j).2
      | none => ∀ j ∈ js, IsStableAt g (w j).1 (w j).2) ∧
      (findUnstableAux w g dX dY js).cost ≤ js.length * (25 * (dX + dY + 1) ^ 2) := by
  classical
  induction js with
  | nil => simp [findUnstableAux]
  | cons j js ih =>
    have hev := eval_isStableAtProg g (w j).1 (w j).2 dX dY hdX hdY
    have hcost := cost_isStableAtProg g (w j).1 (w j).2 dX dY
    refine ⟨?_, ?_⟩
    · rw [findUnstableAux, FieldProg.eval_bind, hev]
      by_cases hst : IsStableAt g (w j).1 (w j).2
      · rw [decide_eq_true hst]
        simp only [↓reduceIte]
        cases hrec : (findUnstableAux w g dX dY js).eval with
        | some j' => rw [hrec] at ih; exact ih.1
        | none =>
          rw [hrec] at ih
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hrest
          · exact hst
          · exact ih.1 k hrest
      · rw [decide_eq_false hst]
        simp only [Bool.false_eq_true, ↓reduceIte, FieldProg.eval_pure]
        exact hst
    · rw [findUnstableAux, FieldProg.cost_bind, hev, List.length_cons]
      split_ifs
      · linarith [ih.2]
      · simp only [FieldProg.cost_pure]; nlinarith

/-- Deterministically scans `w : Fin n → F × F` for an index `j` where `g` is not stable at
`(w j).1, (w j).2`, returning `none` if `IsStableWord g w`. -/
noncomputable def findUnstablePointProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (g : F[X][Y]) (dX dY : ℕ) : FieldProg F (Option (Fin n)) :=
  findUnstableAux w g dX dY (List.finRange n)

/-- Correctness of `findUnstablePointProg` when `degX g ≤ dX` and `g.natDegree ≤ dY`. -/
theorem findUnstablePointProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (g : F[X][Y]) (dX dY : ℕ) (hdX : degX g ≤ dX) (hdY : g.natDegree ≤ dY) :
    match (findUnstablePointProg w g dX dY).eval with
    | some j => ¬ IsStableAt g (w j).1 (w j).2
    | none => IsStableWord g w := by
  have h := (findUnstableAux_spec w g dX dY hdX hdY (List.finRange n)).1
  rw [findUnstablePointProg]
  cases hev : (findUnstableAux w g dX dY (List.finRange n)).eval with
  | some j => rw [hev] at h; exact h
  | none =>
    rw [hev] at h
    exact isStableWord_iff.mpr fun j ↦ h j (List.mem_finRange j)

/-- `findUnstablePointProg w g dX dY` executes at most `25 * n * (dX + dY + 1) ^ 2` elementary
field operations when `degX g ≤ dX` and `g.natDegree ≤ dY`. -/
theorem cost_findUnstablePointProg {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (g : F[X][Y]) (dX dY : ℕ) (hdX : degX g ≤ dX) (hdY : g.natDegree ≤ dY) :
    (findUnstablePointProg w g dX dY).cost ≤ 25 * n * (dX + dY + 1) ^ 2 := by
  have h := (findUnstableAux_spec w g dX dY hdX hdY (List.finRange n)).2
  simpa [findUnstablePointProg, List.length_finRange, mul_left_comm, mul_assoc] using h

/-! ### 2. Potential Function & Refinement Step Invariants (`Section 5.3–5.4`) -/

/-- Step 2 refinement potential `Φ(S) := ∑ g ∈ S, (deg_Y(g) - 1)` on lists `S : List F[X][Y]`. -/
noncomputable def gsPotential {F : Type*} [Semiring F] (S : List F[X][Y]) : ℕ :=
  (S.map fun g ↦ g.natDegree - 1).sum

theorem gsPotential_def {F : Type*} [Semiring F] :
    gsPotential (F := F) = fun S ↦ (S.map fun g ↦ g.natDegree - 1).sum := by rfl

@[simp] theorem gsPotential_nil {F : Type*} [Semiring F] :
    gsPotential ([] : List F[X][Y]) = 0 := by rfl

@[simp] theorem gsPotential_cons {F : Type*} [Semiring F] (g : F[X][Y]) (S : List F[X][Y]) :
    gsPotential (g :: S) = (g.natDegree - 1) + gsPotential S := by
  simp [gsPotential]

@[simp] theorem gsPotential_append {F : Type*} [Semiring F] (S₁ S₂ : List F[X][Y]) :
    gsPotential (S₁ ++ S₂) = gsPotential S₁ + gsPotential S₂ := by
  simp [gsPotential, List.map_append, List.sum_append]

private lemma gsPotential_erase_add {F : Type*} [Field F] [DecidableEq F] {S : List F[X][Y]}
    {g : F[X][Y]} (hg : g ∈ S) :
    (g.natDegree - 1) + gsPotential (S.erase g) = gsPotential S := by
  induction S with
  | nil => simp at hg
  | cons a S ih =>
    rcases List.mem_cons.mp hg with rfl | hmem
    · simp
    · by_cases ha : a = g
      · subst ha; simp
      · have hne : (a == g) = false := beq_false_of_ne ha
        rw [List.erase_cons_tail (by simp [hne]), gsPotential_cons, gsPotential_cons]
        have hih := ih hmem
        omega

/-- Pure Step 2 potential-drop lemma (matching `deterministicGS.tex`, lines 814–845): replacing
`g ∈ S` (`2 ≤ g.natDegree`) by any kept sublist `kept` of `[g₁', g₂']` where each `h ∈ kept`
satisfies `1 ≤ h.natDegree < g.natDegree`, and `g₁'.natDegree + g₂'.natDegree ≤ g.natDegree` when
both are kept, strictly decreases `gsPotential` by at least `1` and increases `S.length` by at most
`1`. -/
theorem gsPotential_drop_of_split {F : Type*} [Field F] [DecidableEq F] {S : List F[X][Y]}
    {g g₁' g₂' : F[X][Y]} (hg_mem : g ∈ S) (hg_deg : 2 ≤ g.natDegree) (keep₁ keep₂ : Bool)
    (hkeep₁ : keep₁ = true → 1 ≤ g₁'.natDegree ∧ g₁'.natDegree < g.natDegree)
    (hkeep₂ : keep₂ = true → 1 ≤ g₂'.natDegree ∧ g₂'.natDegree < g.natDegree)
    (hboth : keep₁ = true → keep₂ = true → g₁'.natDegree + g₂'.natDegree ≤ g.natDegree) :
    let kept : List F[X][Y] :=
      (if keep₁ then [g₁'] else []) ++ (if keep₂ then [g₂'] else [])
    let S' := kept ++ S.erase g
    gsPotential S' + 1 ≤ gsPotential S ∧ S'.length ≤ S.length + 1 := by
  have hsum_er := gsPotential_erase_add hg_mem
  have hlen_er : (S.erase g).length + 1 = S.length := by
    rw [List.length_erase_of_mem hg_mem]
    exact Nat.sub_add_cancel (List.length_pos_of_mem hg_mem)
  cases keep₁ <;> cases keep₂
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append]
    omega
  · obtain ⟨h1, h2⟩ := hkeep₂ rfl
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, gsPotential_append,
      gsPotential_cons, gsPotential_nil, List.length_append, List.length_cons, List.length_nil]
    omega
  · obtain ⟨h1, h2⟩ := hkeep₁ rfl
    simp only [↓reduceIte, Bool.false_eq_true, List.append_nil, gsPotential_append,
      gsPotential_cons, gsPotential_nil, List.length_append, List.length_cons, List.length_nil]
    omega
  · obtain ⟨h1a, _⟩ := hkeep₁ rfl
    obtain ⟨h1b, _⟩ := hkeep₂ rfl
    have hb := hboth rfl rfl
    simp only [↓reduceIte, gsPotential_append, gsPotential_cons, gsPotential_nil,
      List.length_append, List.length_cons, List.length_nil]
    omega

/-- Refinement invariant: every `g ∈ S` is primitive, has
positive `Y`-degree, is not useless on `{ (w j).1 | j }`, divides `Q₀`, and satisfies
`degX g ≤ dX ∧ g.natDegree ≤ dY`. -/
def IsValidGSState {F : Type*} [Field F] {n : ℕ} (w : Fin n → F × F) (Q₀ : F[X][Y])
    (dX dY : ℕ) (S : List F[X][Y]) : Prop :=
  ∀ g ∈ S, g.IsPrimitive ∧ 1 ≤ g.natDegree ∧ ¬ IsUseless g (Set.range fun j ↦ (w j).1) ∧
    g ∣ Q₀ ∧ degX g ≤ dX ∧ g.natDegree ≤ dY

theorem isValidGSState_def {F : Type*} [Field F] {n : ℕ} (w : Fin n → F × F) (Q₀ : F[X][Y])
    (dX dY : ℕ) :
    IsValidGSState w Q₀ dX dY = fun S ↦
      ∀ g ∈ S, g.IsPrimitive ∧ 1 ≤ g.natDegree ∧ ¬ IsUseless g (Set.range fun j ↦ (w j).1) ∧
        g ∣ Q₀ ∧ degX g ≤ dX ∧ g.natDegree ≤ dY := by rfl

@[simp] theorem isValidGSState_iff {F : Type*} [Field F] {n : ℕ} {w : Fin n → F × F}
    {Q₀ : F[X][Y]} {dX dY : ℕ} {S : List F[X][Y]} :
    IsValidGSState w Q₀ dX dY S ↔
      ∀ g ∈ S, g.IsPrimitive ∧ 1 ≤ g.natDegree ∧ ¬ IsUseless g (Set.range fun j ↦ (w j).1) ∧
        g ∣ Q₀ ∧ degX g ≤ dX ∧ g.natDegree ≤ dY := Iff.rfl

/-- Base-case initialization for `IsValidGSState`: when `C c * Q' = Q₀`, `Q'.IsPrimitive`,
`1 ≤ Q'.natDegree`, `¬ IsUseless Q' (Set.range fun j ↦ (w j).1)`, `degX Q' ≤ dX`, and
`Q'.natDegree ≤ dY`, the singleton `[Q']` satisfies `IsValidGSState w Q' dX dY [Q']`. -/
theorem isValidGSState_singleton_primPart {F : Type*} [Field F] {n : ℕ} (w : Fin n → F × F)
    {Q₀ Q' : F[X][Y]} {c : F[X]} (hmul : C c * Q' = Q₀) (hprim : Q'.IsPrimitive)
    (hdeg : 1 ≤ Q'.natDegree) (hnu : ¬ IsUseless Q' (Set.range fun j ↦ (w j).1))
    {dX dY : ℕ} (hdX : degX Q' ≤ dX) (hdY : Q'.natDegree ≤ dY) :
    IsValidGSState w Q' dX dY [Q'] ∧ IsValidGSState w Q₀ dX dY [Q'] := by
  refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · rcases List.mem_singleton.mp hg with rfl
    exact ⟨hprim, hdeg, hnu, dvd_rfl, hdX, hdY⟩
  · rcases List.mem_singleton.mp hg with rfl
    exact ⟨hprim, hdeg, hnu, ⟨C c, by rw [mul_comm, hmul]⟩, hdX, hdY⟩

private lemma primPart_keep_props {F : Type u} [Field F] [DecidableEq F]
    {dX dY : ℕ} {g gi : F[X][Y]} (hdvd : gi ∣ g) (hg_ne : g ≠ 0)
    (hgi_deg : 1 ≤ gi.natDegree) (hdXg : degX g ≤ dX) (hdYg : g.natDegree ≤ dY)
    (hgi_lt : gi.natDegree < g.natDegree) :
    let gi' := (bivarPrimPartProg gi dX dY).eval.2
    gi ≠ 0 ∧ degX gi ≤ dX ∧ gi.natDegree ≤ dY ∧ gi'.IsPrimitive ∧
      gi'.natDegree = gi.natDegree ∧ 1 ≤ gi'.natDegree ∧ gi'.natDegree < g.natDegree ∧
      degX gi' ≤ dX ∧ gi'.natDegree ≤ dY ∧ gi' ∣ g := by
  have hgi_ne : gi ≠ 0 := fun h0 ↦ by simp [h0] at hgi_deg
  have hgi_dX : degX gi ≤ dX := (degX_of_dvd hdvd hg_ne).trans hdXg
  have hgi_dY : gi.natDegree ≤ dY := (Polynomial.natDegree_le_of_dvd hdvd hg_ne).trans hdYg
  have hspec := bivarPrimPartProg_spec gi dX dY hgi_dX hgi_dY
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgi_ne] at hspec
  obtain ⟨_, hmul, hprim', _, hdeg_eq, hdX'_le⟩ := hspec
  set c := (bivarPrimPartProg gi dX dY).eval.1
  set gi' := (bivarPrimPartProg gi dX dY).eval.2
  refine ⟨hgi_ne, hgi_dX, hgi_dY, hprim', hdeg_eq, by omega, by omega, hdX'_le.trans hgi_dX,
    by omega, dvd_trans ⟨C c, by rw [mul_comm, hmul]⟩ hdvd⟩

private lemma split_factors_dvd_of_isSplitOutput {F : Type*} [Field F] {g : F[X][Y]}
    (hg_prim : g.IsPrimitive) {α β : F} {g₁ g₂ : F[X][Y]}
    (hsplit : IsSplitOutput g α β g₁ g₂) : g₁ ∣ g ∧ g₂ ∣ g := by
  rcases isSplitOutput_iff.mp hsplit with ⟨R₁, R₂, h₁_eq, h₂_eq, hR_dvd⟩
  have hassoc := (associated_mul_localParts hg_prim α β).symm.dvd
  refine ⟨?_, ?_⟩
  · have h1 : localPartA g α β * R₁ ∣ localPartA g α β * localPartB g α β *
        localPartC g α β * localPartD g α β := by
      have hsub := mul_dvd_mul_left (localPartA g α β) (dvd_trans (dvd_mul_right R₁ R₂) hR_dvd)
      exact hsub.trans ⟨localPartB g α β * localPartC g α β, by ring⟩
    rw [← h₁_eq] at h1
    exact h1.trans hassoc
  · have h2 : localPartB g α β * R₂ ∣ localPartA g α β * localPartB g α β *
        localPartC g α β * localPartD g α β := by
      have hsub := mul_dvd_mul_left (localPartB g α β) (dvd_trans (dvd_mul_left R₂ R₁) hR_dvd)
      exact hsub.trans ⟨localPartA g α β * localPartC g α β, by ring⟩
    rw [← h₂_eq] at h2
    exact h2.trans hassoc

private lemma Y_sub_C_dvd_primPartProg {F : Type u} [Field F] [DecidableEq F]
    {dX dY : ℕ} {g gi : F[X][Y]} {E : Set F} {f : F[X]}
    (hg_ne : g ≠ 0) (hdXg : degX g ≤ dX) (hdYg : g.natDegree ≤ dY)
    (hgi_g : gi ∣ g) (hf_gi : (Y - C f) ∣ gi) :
    (Y - C f) ∣ (bivarPrimPartProg gi dX dY).eval.2 ∧ 1 ≤ gi.natDegree ∧
      ¬ IsUseless (bivarPrimPartProg gi dX dY).eval.2 E := by
  have hgi0 : gi ≠ 0 := ne_zero_of_dvd_ne_zero hg_ne hgi_g
  have hlin_deg : (Y - C f).natDegree = 1 := Polynomial.natDegree_X_sub_C f
  have hdeg_gi : 1 ≤ gi.natDegree := hlin_deg ▸ Polynomial.natDegree_le_of_dvd hf_gi hgi0
  have hsp := bivarPrimPartProg_spec gi dX dY ((degX_of_dvd hgi_g hg_ne).trans hdXg)
    ((Polynomial.natDegree_le_of_dvd hgi_g hg_ne).trans hdYg)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgi0] at hsp
  obtain ⟨hc_mon, hmul, _, _, _, _⟩ := hsp
  set c := (bivarPrimPartProg gi dX dY).eval.1
  set gi' := (bivarPrimPartProg gi dX dY).eval.2
  have hfg' : (Y - C f) ∣ gi' := by
    have hlin_prim : (Y - C f).IsPrimitive := (monic_X_sub_C f).isPrimitive
    have hmul' : (Y - C f) ∣ C c * gi' := hmul ▸ hf_gi
    refine hlin_prim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc F) ?_
    have hφc : algebraMap F[X] (RatFunc F) c ≠ 0 :=
      (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
        (IsFractionRing.injective F[X] (RatFunc F))).mpr hc_mon.ne_zero
    obtain ⟨Q, hQ⟩ := Polynomial.map_dvd (algebraMap F[X] (RatFunc F)) hmul'
    rw [Polynomial.map_mul, Polynomial.map_C] at hQ
    refine ⟨C (algebraMap F[X] (RatFunc F) c)⁻¹ * Q, ?_⟩
    have h1 := congrArg (C (algebraMap F[X] (RatFunc F) c)⁻¹ * ·) hQ
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hφc, Polynomial.C_1,
      one_mul] at h1
    rw [h1]
    ring
  exact ⟨hfg', hdeg_gi, fun huse ↦ not_Y_sub_C_dvd_of_isUseless huse f hfg'⟩

/-- Combined Step 2 refinement theorem (`\label{obs:useful-and-content}` +
`\label{lem:list-survive}` + potential drop): splitting an unstable `g ∈ S` (`2 ≤ g.natDegree`) at
`((w j).1, (w j).2)` via `(g₁, g₂)` and shaving pure-`X` content via `bivarPrimPartProg` preserves
`IsValidGSState`, strictly decreases `gsPotential` by at least `1`, increases `S.length` by at most
`1`, and preserves divisibility by `Y - C f` for every list polynomial `f`. -/
theorem isValidGSState_step {F : Type u} [Field F] [DecidableEq F] {n : ℕ} {w : Fin n → F × F}
    {Q₀ : F[X][Y]} {dX dY : ℕ} {S : List F[X][Y]} (hvalid : IsValidGSState w Q₀ dX dY S)
    {g : F[X][Y]} (hg_mem : g ∈ S) (hg_deg : 2 ≤ g.natDegree) {j : Fin n}
    (hunst : ¬ IsStableAt g (w j).1 (w j).2) {g₁ g₂ : F[X][Y]}
    (hsplit : IsSplitOutput g (w j).1 (w j).2 g₁ g₂) :
    let E : Set F := Set.range fun j ↦ (w j).1
    let g₁' := (bivarPrimPartProg g₁ dX dY).eval.2
    let g₂' := (bivarPrimPartProg g₂ dX dY).eval.2
    let keep₁ : Bool := @decide (1 ≤ g₁.natDegree ∧ ¬ IsUseless g₁' E) (Classical.propDecidable _)
    let keep₂ : Bool := @decide (1 ≤ g₂.natDegree ∧ ¬ IsUseless g₂' E) (Classical.propDecidable _)
    let kept : List F[X][Y] := (if keep₁ then [g₁'] else []) ++ (if keep₂ then [g₂'] else [])
    let S' := kept ++ S.erase g
    (∀ h ∈ kept, h.IsPrimitive ∧ 1 ≤ h.natDegree ∧ ¬ IsUseless h E ∧ h ∣ g ∧
        h.natDegree < g.natDegree) ∧
      (keep₁ = true → keep₂ = true → g₁'.natDegree + g₂'.natDegree ≤ g.natDegree) ∧
      IsValidGSState w Q₀ dX dY S' ∧
      gsPotential S' + 1 ≤ gsPotential S ∧
      S'.length ≤ S.length + 1 ∧
      (∀ f : F[X], (∃ h ∈ S, (Y - C f) ∣ h) → ∃ h' ∈ S', (Y - C f) ∣ h') := by
  classical
  obtain ⟨hg_prim, _, hg_nu, hg_dvd, hdXg, hdYg⟩ := hvalid g hg_mem
  have hg_ne : g ≠ 0 := hg_prim.ne_zero
  have hg_ev_ne : evalBivarXRingHom (w j).1 g ≠ 0 :=
    evalBivarXRingHom_ne_zero_of_isPrimitive hg_prim (w j).1
  have hg_ev_deg : 1 ≤ (evalBivarXRingHom (w j).1 g).natDegree := by
    by_contra h0
    have h0' : (evalBivarXRingHom (w j).1 g).natDegree = 0 := by omega
    exact hg_nu (isUseless_iff.mpr ⟨(w j).1, ⟨j, rfl⟩, isUselessAt_iff.mpr ⟨h0', hg_ev_ne⟩⟩)
  obtain ⟨hg₁_lt, hg₂_lt, hg₁₂_le⟩ :=
    natDegree_lt_and_add_le_of_not_isStableAt hg_ev_deg hunst hsplit
  obtain ⟨hg₁_dvd, hg₂_dvd⟩ := split_factors_dvd_of_isSplitOutput hg_prim hsplit
  set E : Set F := Set.range fun j ↦ (w j).1
  set g₁' := (bivarPrimPartProg g₁ dX dY).eval.2
  set g₂' := (bivarPrimPartProg g₂ dX dY).eval.2
  set keep₁ : Bool := @decide (1 ≤ g₁.natDegree ∧ ¬ IsUseless g₁' E) (Classical.propDecidable _)
  set keep₂ : Bool := @decide (1 ≤ g₂.natDegree ∧ ¬ IsUseless g₂' E) (Classical.propDecidable _)
  have hp₁ : keep₁ = true → g₁'.IsPrimitive ∧ 1 ≤ g₁'.natDegree ∧ ¬ IsUseless g₁' E ∧
      g₁' ∣ g ∧ g₁'.natDegree < g.natDegree ∧ degX g₁' ≤ dX ∧ g₁'.natDegree ≤ dY ∧
      g₁'.natDegree = g₁.natDegree := fun hk ↦ by
    obtain ⟨hdeg1, hnu1⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hk
    obtain ⟨_, _, _, hprim', hdeq, h1', hlt', hdX', hdY', hdvd'⟩ :=
      primPart_keep_props hg₁_dvd hg_ne hdeg1 hdXg hdYg hg₁_lt
    exact ⟨hprim', h1', hnu1, hdvd', hlt', hdX', hdY', hdeq⟩
  have hp₂ : keep₂ = true → g₂'.IsPrimitive ∧ 1 ≤ g₂'.natDegree ∧ ¬ IsUseless g₂' E ∧
      g₂' ∣ g ∧ g₂'.natDegree < g.natDegree ∧ degX g₂' ≤ dX ∧ g₂'.natDegree ≤ dY ∧
      g₂'.natDegree = g₂.natDegree := fun hk ↦ by
    obtain ⟨hdeg2, hnu2⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hk
    obtain ⟨_, _, _, hprim', hdeq, h1', hlt', hdX', hdY', hdvd'⟩ :=
      primPart_keep_props hg₂_dvd hg_ne hdeg2 hdXg hdYg hg₂_lt
    exact ⟨hprim', h1', hnu2, hdvd', hlt', hdX', hdY', hdeq⟩
  have hkept_all : ∀ h ∈ ((if keep₁ then [g₁'] else []) ++ (if keep₂ then [g₂'] else [])),
      h.IsPrimitive ∧ 1 ≤ h.natDegree ∧ ¬ IsUseless h E ∧ h ∣ g ∧ h.natDegree < g.natDegree ∧
        degX h ≤ dX ∧ h.natDegree ≤ dY := by
    intro h hh
    rcases List.mem_append.mp hh with h1 | h2
    · cases hk1 : keep₁
      · simp [hk1] at h1
      · simp only [hk1, ↓reduceIte, List.mem_singleton] at h1; subst h1
        obtain ⟨a, b, c, d, e, f, g', _⟩ := hp₁ hk1; exact ⟨a, b, c, d, e, f, g'⟩
    · cases hk2 : keep₂
      · simp [hk2] at h2
      · simp only [hk2, ↓reduceIte, List.mem_singleton] at h2; subst h2
        obtain ⟨a, b, c, d, e, f, g', _⟩ := hp₂ hk2; exact ⟨a, b, c, d, e, f, g'⟩
  have hboth : keep₁ = true → keep₂ = true → g₁'.natDegree + g₂'.natDegree ≤ g.natDegree := by
    intro hk1 hk2
    rw [(hp₁ hk1).2.2.2.2.2.2.2, (hp₂ hk2).2.2.2.2.2.2.2]
    exact hg₁₂_le
  have hdrop := gsPotential_drop_of_split hg_mem hg_deg keep₁ keep₂
    (fun hk ↦ ⟨(hp₁ hk).2.1, (hp₁ hk).2.2.2.2.1⟩)
    (fun hk ↦ ⟨(hp₂ hk).2.1, (hp₂ hk).2.2.2.2.1⟩) hboth
  refine ⟨fun h hh ↦ ?_, hboth, fun h hh ↦ ?_, hdrop.1, hdrop.2, fun f ⟨h, hh, hfh⟩ ↦ ?_⟩
  · obtain ⟨a, b, c, d, e, _, _⟩ := hkept_all h hh; exact ⟨a, b, c, d, e⟩
  · rcases List.mem_append.mp hh with hkept | her
    · obtain ⟨a, b, c, d, _, f, g'⟩ := hkept_all h hkept
      exact ⟨a, b, c, d.trans hg_dvd, f, g'⟩
    · exact hvalid h (List.mem_of_mem_erase her)
  · by_cases hhg : h = g
    · subst hhg
      obtain ⟨hf1, hf2⟩ := Y_sub_C_dvd_of_isSplitOutput hg_ne hfh hsplit
      by_cases hfev : f.eval (w j).1 = (w j).2
      · obtain ⟨hfg1, hdeg1, hnu1⟩ := Y_sub_C_dvd_primPartProg hg_ne hdXg hdYg hg₁_dvd (hf1 hfev)
        have hk1 : keep₁ = true := @decide_eq_true _ (Classical.propDecidable _) ⟨hdeg1, hnu1⟩
        refine ⟨g₁', List.mem_append_left _ (List.mem_append_left _ ?_), hfg1⟩
        change g₁' ∈ if keep₁ = true then [g₁'] else []
        rw [hk1]; simp
      · obtain ⟨hfg2, hdeg2, hnu2⟩ := Y_sub_C_dvd_primPartProg hg_ne hdXg hdYg hg₂_dvd (hf2 hfev)
        have hk2 : keep₂ = true := @decide_eq_true _ (Classical.propDecidable _) ⟨hdeg2, hnu2⟩
        refine ⟨g₂', List.mem_append_left _ (List.mem_append_right _ ?_), hfg2⟩
        change g₂' ∈ if keep₂ = true then [g₂'] else []
        rw [hk2]; simp
    · exact ⟨h, List.mem_append_right _ ((List.mem_erase_of_ne hhg).mpr hh), hfh⟩

/-- Lemma `\label{lem:zeros-match-agreements}`: if `S` satisfies `IsValidGSState w Q₀ dX dY S` and
every `g ∈ S` is stable with respect to `w`, then for any `f : F[X]` with `(Y - C f) ∣ g` for some
`g ∈ S`, the bivariate zero locus of `g` on `w` equals the agreement set of `f` with `w`. -/
theorem zeros_match_agreements_of_isValidGSState {F : Type*} [Field F] {n : ℕ}
    {w : Fin n → F × F} {Q₀ : F[X][Y]} {dX dY : ℕ} {S : List F[X][Y]}
    (_hvalid : IsValidGSState w Q₀ dX dY S) (hstab : ∀ g ∈ S, IsStableWord g w)
    {f : F[X]} {g : F[X][Y]} (hg : g ∈ S) (hdvd : (Y - C f) ∣ g) :
    ∀ j : Fin n, g.evalEval (w j).1 (w j).2 = 0 ↔ f.eval (w j).1 = (w j).2 :=
  fun j ↦ evalEval_eq_zero_iff_of_isStableAt hdvd ((isStableWord_iff.mp (hstab g hg)) j)

/-! ### 3. Step 3 Codeword Extraction (`extractFromStableListProg`) -/

/-- Step 3 deterministic extraction for a single stable polynomial `g ∈ F[X][Y]`: partitions the
indices `j : Fin n` where `g((w j).1, (w j).2) = 0` and interpolates a polynomial of degree `< k`.
-/
noncomputable def extractFromStableProg {F : Type u} [Field F] {n : ℕ} (w : Fin n → F × F)
    (k dX dY : ℕ) (g : F[X][Y]) : FieldProg F (List F[X]) :=
  (partitionZeroPointsProg w g (max dX dY) (List.finRange n)).bind fun pr ↦
    (interpolateSubwordProg (pr.1.map w) k).map fun
      | some f => [f]
      | none => []

/-- Step 3 deterministic extraction across a list `S : List F[X][Y]` of stable polynomials. -/
noncomputable def extractFromStableListProg {F : Type u} [Field F] {n : ℕ} (w : Fin n → F × F)
    (k dX dY : ℕ) : List F[X][Y] → FieldProg F (List F[X])
  | [] => .pure []
  | g :: gs =>
      (extractFromStableProg w k dX dY g).bind fun fs ↦
        (extractFromStableListProg w k dX dY gs).map (fs ++ ·)

private lemma extractFromStableProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (k dX dY : ℕ) (g : F[X][Y]) (hdX : degX g ≤ dX) (hdY : g.natDegree ≤ dY) :
    (∀ h ∈ (extractFromStableProg w k dX dY g).eval, h ∈ Polynomial.degreeLT F k) ∧
      (extractFromStableProg w k dX dY g).eval.length ≤ 1 ∧
      (extractFromStableProg w k dX dY g).cost ≤
        n * (4 * (max dX dY + 1) ^ 2 + 1) + 5 * (n + k + 1) ^ 3 := by
  set D := max dX dY
  obtain ⟨hm1, _, hlen1, _, hc_part⟩ :=
    partitionZeroPointsProg_spec w g D (hdX.trans (le_max_left dX dY))
      (hdY.trans (le_max_right dX dY)) (List.finRange n)
  set pr := (partitionZeroPointsProg w g D (List.finRange n)).eval
  have hinterp := interpolateSubwordProg_spec (pr.1.map w) k
  have hc_interp := cost_interpolateSubwordProg (pr.1.map w) k
  have hpr1_len : pr.1.length ≤ n := by simpa using hlen1
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    rw [extractFromStableProg, FieldProg.eval_bind, FieldProg.eval_map] at hh
    cases hres : (interpolateSubwordProg (pr.1.map w) k).eval with
    | none => rw [hres] at hh; simp at hh
    | some f =>
      rw [hres] at hinterp hh; simp only [List.mem_singleton] at hh
      subst hh; exact hinterp.1
  · rw [extractFromStableProg, FieldProg.eval_bind, FieldProg.eval_map]
    cases (interpolateSubwordProg (pr.1.map w) k).eval <;> simp
  · rw [extractFromStableProg, FieldProg.cost_bind, FieldProg.cost_map]
    simp only [List.length_finRange] at hc_part
    have hpow : (pr.1.map w).length + k + 1 ≤ n + k + 1 := by simp; omega
    have h5 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hpow 3)
    linarith

private lemma extractFromStableProg_complete {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    {w : Fin n → F × F} (hα : Function.Injective fun j ↦ (w j).1) {k dX dY : ℕ} {g : F[X][Y]}
    (hdX : degX g ≤ dX) (hdY : g.natDegree ≤ dY) {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k)
    (hk : k ≤ wordAgreement w f)
    (hmatch : ∀ j : Fin n, g.evalEval (w j).1 (w j).2 = 0 ↔ f.eval (w j).1 = (w j).2) :
    f ∈ (extractFromStableProg w k dX dY g).eval := by
  set D := max dX dY
  obtain ⟨hm1, _, _, _, _⟩ := partitionZeroPointsProg_spec w g D (hdX.trans (le_max_left dX dY))
    (hdY.trans (le_max_right dX dY)) (List.finRange n)
  set pr := (partitionZeroPointsProg w g D (List.finRange n)).eval
  have hagree_pts : ∀ p ∈ pr.1.map w, f.eval p.1 = p.2 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact (hmatch j).mp ((hm1 j).mp hj).2
  have hcard : k ≤ ((pr.1.map w).map Prod.fst).toFinset.card := by
    have hsub : (wordAgreeSet w f).image (fun j ↦ (w j).1) ⊆
        ((pr.1.map w).map Prod.fst).toFinset := by
      intro α hαS
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hαS
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨w j, List.mem_map.mpr ⟨j, (hm1 j).mpr ⟨List.mem_finRange j,
        (hmatch j).mpr (mem_wordAgreeSet.mp hj)⟩, rfl⟩, rfl⟩
    calc k ≤ wordAgreement w f := hk
      _ = ((wordAgreeSet w f).image fun j ↦ (w j).1).card := by
          rw [wordAgreement_def, Finset.card_image_of_injective _ hα]
      _ ≤ ((pr.1.map w).map Prod.fst).toFinset.card := Finset.card_le_card hsub
  have heq := interpolateSubwordProg_eq_some_of_unique (pr.1.map w) k f hf hagree_pts hcard
  rw [extractFromStableProg, FieldProg.eval_bind, FieldProg.eval_map, heq]
  simp

/-- Specification of `extractFromStableListProg`: every extracted polynomial has degree `< k`,
the output list has length `≤ S.length`, every polynomial `f` matching the zeros of some `g ∈ S`
with agreement `≥ k` is recovered, and the field-operation count is bounded by
`S.length * (n * (4 * (max dX dY + 1) ^ 2 + 1) + 5 * (n + k + 1) ^ 3)`. -/
theorem extractFromStableListProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (k dX dY : ℕ) (S : List F[X][Y])
    (hS : ∀ g ∈ S, degX g ≤ dX ∧ g.natDegree ≤ dY) :
    (∀ h ∈ (extractFromStableListProg w k dX dY S).eval, h ∈ Polynomial.degreeLT F k) ∧
      (extractFromStableListProg w k dX dY S).eval.length ≤ S.length ∧
      ((Function.Injective fun j ↦ (w j).1) → ∀ (f : F[X]),
        f ∈ Polynomial.degreeLT F k → k ≤ wordAgreement w f →
        (∃ g ∈ S, ∀ j : Fin n, g.evalEval (w j).1 (w j).2 = 0 ↔ f.eval (w j).1 = (w j).2) →
        f ∈ (extractFromStableListProg w k dX dY S).eval) ∧
      (extractFromStableListProg w k dX dY S).cost ≤
        S.length * (n * (4 * (max dX dY + 1) ^ 2 + 1) + 5 * (n + k + 1) ^ 3) := by
  induction S with
  | nil => simp [extractFromStableListProg]
  | cons g gs ih =>
    obtain ⟨hdX, hdY⟩ := hS g List.mem_cons_self
    obtain ⟨hdeg1, hlen1, hcost1⟩ := extractFromStableProg_spec w k dX dY g hdX hdY
    obtain ⟨hdeg_r, hlen_r, hcomp_r, hcost_r⟩ :=
      ih fun h hh ↦ hS h (List.mem_cons_of_mem g hh)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h hh
      rw [extractFromStableListProg, FieldProg.eval_bind, FieldProg.eval_map, List.mem_append] at hh
      exact hh.elim (hdeg1 h) (hdeg_r h)
    · rw [extractFromStableListProg, FieldProg.eval_bind, FieldProg.eval_map, List.length_append,
        List.length_cons]
      omega
    · intro hα f hf hk ⟨g', hg', hmatch⟩
      rw [extractFromStableListProg, FieldProg.eval_bind, FieldProg.eval_map, List.mem_append]
      rcases List.mem_cons.mp hg' with rfl | hmem_gs
      · exact Or.inl (extractFromStableProg_complete hα hdX hdY hf hk hmatch)
      · exact Or.inr (hcomp_r hα f hf hk ⟨g', hmem_gs, hmatch⟩)
    · rw [extractFromStableListProg, FieldProg.cost_bind, FieldProg.cost_map, List.length_cons]
      nlinarith

end Papers.arxiv_2511_05176
