module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.ModelCheckingPSPACEHard

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic

/-!
# Classical Kripke Semantics & Unconditional `KB₁` PSPACE-Hardness (Section 4)

This module defines classical Kripke models (`KripkeModel`, `KripkeModels`) and the four
classical satisfiability problems referenced in Section 4 of Liang and Wáng (`arXiv:2504.01733`):
* `KB1Sat` (single-agent symmetric Kripke logic `KB₁`),
* `KDnSat` (multi-agent Kripke logic with distributed knowledge `K^D_n`),
* `S5C2Sat` (two-agent `S5` epistemic logic with common knowledge `S5^C_2`),
* `KU2Sat` (two-agent Kripke logic with the universal modality `K^U_2`).

It then proves unconditionally that `KB1Sat` is `PSPACEHard` (`KB1Sat_pspaceHard`) via a
polynomial-time Ladner-style reduction from `TQBFCNF` whose variable-persistence clauses are
guarded by exact-depth propositions so that symmetric backward edges never interfere.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Classical Kripke models and satisfiability problems -/

/-- A classical multi-agent Kripke model `N = (W, R, V)`. -/
structure KripkeModel (W : Type) where
  /-- Accessibility relation for each agent `a : ℕ`. -/
  R : ℕ → W → W → Prop
  /-- Valuation assigning each world its set of true atomic propositions. -/
  V : W → ℕ → Prop

/-- A Kripke model is symmetric when `R a` is symmetric for every agent `a`. -/
@[expose] def KripkeModel.isSymmetric {W : Type} (M : KripkeModel W) : Prop :=
  ∀ a u v, M.R a u v → M.R a v u

/-- A Kripke model is an `S5` model when `R a` is reflexive, symmetric, and transitive for `a`. -/
@[expose] def KripkeModel.isS5 {W : Type} (M : KripkeModel W) : Prop :=
  ∀ a, (∀ u, M.R a u u) ∧ (∀ u v, M.R a u v → M.R a v u) ∧
    (∀ u v w, M.R a u v → M.R a v w → M.R a u w)

/-- Classical `G`-reachability (nonempty path of `R a` edges with `a ∈ G`). -/
@[expose] def KripkeReach {W : Type} (M : KripkeModel W) (G : AgentGroup) : W → W → Prop :=
  Relation.TransGen (fun u v => ∃ a, a ∈ G.toList ∧ M.R a u v)

/-- Classical Kripke satisfaction `N, w ⊨ φ` for formulas without updates or quantifiers. -/
@[expose] def KripkeModels {W : Type} (M : KripkeModel W) : W → Formula → Prop
  | w, .atom p => M.V w p
  | w, .neg φ => ¬ KripkeModels M w φ
  | w, .imp φ ψ => KripkeModels M w φ → KripkeModels M w ψ
  | w, .know a φ => ∀ u, M.R a w u → KripkeModels M u φ
  | w, .common G φ => ∀ u, KripkeReach M G w u → KripkeModels M u φ
  | w, .distrib G φ => ∀ u, (∀ a ∈ G.toList, M.R a w u) → KripkeModels M u φ
  | w, .every G φ => ∀ a ∈ G.toList, ∀ u, M.R a w u → KripkeModels M u φ
  | _, .univ φ => ∀ u, KripkeModels M u φ
  | _, _ => False

/-- Checks that every agent occurring in `φ` belongs to the allowed list `S`. -/
@[expose] def Formula.usesOnlyAgents (S : List ℕ) : Formula → Bool
  | .atom _ => true
  | .neg φ => φ.usesOnlyAgents S
  | .imp φ ψ => φ.usesOnlyAgents S && ψ.usesOnlyAgents S
  | .know a φ => S.elem a && φ.usesOnlyAgents S
  | .common G φ | .distrib G φ | .every G φ | .field G φ =>
    G.toList.all (fun a => S.elem a) && φ.usesOnlyAgents S
  | .univ φ => φ.usesOnlyAgents S
  | _ => false

/-- Satisfiability in single-agent symmetric Kripke logic `KB₁` (agent `0`). -/
@[expose] def KB1Sat : Set Formula :=
  {φ | φ.inLang LangMask.L = true ∧ φ.usesOnlyAgents [0] = true ∧
    ∃ (W : Type) (M : KripkeModel W) (w : W), M.isSymmetric ∧ KripkeModels M w φ}

/-- Satisfiability in multi-agent Kripke logic with distributed knowledge `K^D_n`. -/
@[expose] def KDnSat : Set Formula :=
  {φ | φ.inLang LangMask.LD = true ∧
    ∃ (W : Type) (M : KripkeModel W) (w : W), KripkeModels M w φ}

/-- Satisfiability in two-agent `S5` epistemic logic with common knowledge `S5^C_2`
(agents `0` and `1`). -/
@[expose] def S5C2Sat : Set Formula :=
  {φ | φ.inLang LangMask.LC = true ∧ φ.usesOnlyAgents [0, 1] = true ∧
    ∃ (W : Type) (M : KripkeModel W) (w : W), M.isS5 ∧ KripkeModels M w φ}

/-- Satisfiability in two-agent Kripke logic with the universal modality `K^U_2`
(agents `0` and `1`). -/
@[expose] def KU2Sat : Set Formula :=
  {φ | φ.inLang LangMask.LU = true ∧ φ.usesOnlyAgents [0, 1] = true ∧
    ∃ (W : Type) (M : KripkeModel W) (w : W), KripkeModels M w φ}

section KripkeHelpers

variable {W : Type} {M : KripkeModel W} {w : W}

@[simp]
theorem kripkeModels_bot : ¬ KripkeModels M w .bot := by
  simp [Formula.bot_def, KripkeModels]

@[simp]
theorem kripkeModels_top : KripkeModels M w .top := by
  simp [Formula.top_def, Formula.bot_def, KripkeModels]

theorem kripkeModels_neg {φ : Formula} :
    KripkeModels M w (.neg φ) ↔ ¬ KripkeModels M w φ := Iff.rfl

theorem kripkeModels_and {φ ψ : Formula} :
    KripkeModels M w (φ.and ψ) ↔ KripkeModels M w φ ∧ KripkeModels M w ψ := by
  simp only [Formula.and_def, KripkeModels]; tauto

theorem kripkeModels_or {φ ψ : Formula} :
    KripkeModels M w (φ.or ψ) ↔ KripkeModels M w φ ∨ KripkeModels M w ψ := by
  simp only [Formula.or_def, KripkeModels]; tauto

theorem kripkeModels_iff {φ ψ : Formula} :
    KripkeModels M w (φ.iff ψ) ↔ (KripkeModels M w φ ↔ KripkeModels M w ψ) := by
  simp only [Formula.iff_def, kripkeModels_and, KripkeModels]; tauto

theorem kripkeModels_hatK {a : ℕ} {φ : Formula} :
    KripkeModels M w (Formula.hatK a φ) ↔ ∃ u : W, M.R a w u ∧ KripkeModels M u φ := by
  simp [Formula.hatK_def, KripkeModels]

theorem kripkeModels_bigAnd {fs : List Formula} :
    KripkeModels M w (Formula.bigAnd fs) ↔ ∀ φ ∈ fs, KripkeModels M w φ := by
  induction fs with
  | nil => simp
  | cons φ fs ih =>
    cases fs with
    | nil => simp
    | cons ψ rest =>
      simp only [Formula.bigAnd_cons_cons, kripkeModels_and, ih, List.mem_cons, forall_eq_or_imp]

theorem kripkeModels_bigOr {fs : List Formula} :
    KripkeModels M w (Formula.bigOr fs) ↔ ∃ φ ∈ fs, KripkeModels M w φ := by
  induction fs with
  | nil => simp
  | cons φ fs ih =>
    cases fs with
    | nil => simp
    | cons ψ rest =>
      simp only [Formula.bigOr_cons_cons, kripkeModels_or, ih, List.mem_cons, exists_eq_or_imp]

theorem usesOnlyAgents_neg {S : List ℕ} {φ : Formula} :
    (Formula.neg φ).usesOnlyAgents S = φ.usesOnlyAgents S := rfl

theorem usesOnlyAgents_bot {S : List ℕ} :
    Formula.bot.usesOnlyAgents S = true := by
  simp [Formula.bot_def, Formula.usesOnlyAgents]

theorem usesOnlyAgents_top {S : List ℕ} :
    Formula.top.usesOnlyAgents S = true := by
  simp [Formula.top_def, Formula.bot_def, Formula.usesOnlyAgents]

theorem usesOnlyAgents_and {S : List ℕ} {φ ψ : Formula} :
    (φ.and ψ).usesOnlyAgents S = (φ.usesOnlyAgents S && ψ.usesOnlyAgents S) := by
  simp [Formula.and_def, Formula.usesOnlyAgents]

theorem usesOnlyAgents_or {S : List ℕ} {φ ψ : Formula} :
    (φ.or ψ).usesOnlyAgents S = (φ.usesOnlyAgents S && ψ.usesOnlyAgents S) := by
  simp [Formula.or_def, Formula.usesOnlyAgents]

theorem usesOnlyAgents_iff {S : List ℕ} {φ ψ : Formula} :
    (φ.iff ψ).usesOnlyAgents S = (φ.usesOnlyAgents S && ψ.usesOnlyAgents S) := by
  simp only [Formula.iff_def, usesOnlyAgents_and, Formula.usesOnlyAgents]
  cases φ.usesOnlyAgents S <;> cases ψ.usesOnlyAgents S <;> rfl

theorem usesOnlyAgents_hatK {S : List ℕ} {a : ℕ} {φ : Formula} :
    (Formula.hatK a φ).usesOnlyAgents S = (S.elem a && φ.usesOnlyAgents S) := by
  simp [Formula.hatK_def, Formula.usesOnlyAgents]

theorem usesOnlyAgents_bigAnd {S : List ℕ} {fs : List Formula} :
    (Formula.bigAnd fs).usesOnlyAgents S = fs.all (Formula.usesOnlyAgents S) := by
  induction fs with
  | nil => simp [usesOnlyAgents_top]
  | cons φ fs ih =>
    cases fs with
    | nil => simp
    | cons ψ rest => simp only [Formula.bigAnd_cons_cons, usesOnlyAgents_and, ih, List.all_cons]

theorem usesOnlyAgents_bigOr {S : List ℕ} {fs : List Formula} :
    (Formula.bigOr fs).usesOnlyAgents S = fs.all (Formula.usesOnlyAgents S) := by
  induction fs with
  | nil => simp [usesOnlyAgents_bot]
  | cons φ fs ih =>
    cases fs with
    | nil => simp
    | cons ψ rest => simp only [Formula.bigOr_cons_cons, usesOnlyAgents_or, ih, List.all_cons]

end KripkeHelpers

/-! ### Unconditional `PSPACEHard` for `KB₁` via symmetric Ladner reduction -/

section KB1Hardness

/-- Exact-depth atom `d_k := 2 * k`. -/
@[expose] def kb1DepthAtom (d : ℕ) : ℕ := 2 * d

/-- Variable-assignment atom `v_i := 2 * i + 1`. -/
@[expose] def kb1VarAtom (i : ℕ) : ℕ := 2 * i + 1

/-- Iterated modal box `K_0^n ψ`. -/
@[expose] def boxK0 : ℕ → Formula → Formula
  | 0, ψ => ψ
  | n + 1, ψ => .know 0 (boxK0 n ψ)

/-- Bounded universal box `⋀_{0 ≤ j ≤ N} K_0^j ψ`. -/
@[expose] def boxLeK0 (N : ℕ) (ψ : Formula) : Formula :=
  Formula.bigAnd ((List.range (N + 1)).map fun j => boxK0 j ψ)

/-- Encode a CNF matrix using variable atoms indexed by `lastBinderIdx bs lit.1`. -/
@[expose] def kb1Matrix (bs : List ℕ) (cnf : CNF ℕ) : Formula :=
  Formula.bigAnd (cnf.map fun cl =>
    Formula.bigOr (cl.map fun lit =>
      if lit.2 then .atom (kb1VarAtom (lastBinderIdx bs lit.1))
      else .neg (.atom (kb1VarAtom (lastBinderIdx bs lit.1)))))

/-- Global Ladner invariant for a closed `PrenexCNF`, guarded by depth atoms so symmetric
backward edges (`d → d - 1`) never interfere with forward variable persistence. -/
@[expose] def kb1Inv (x : PrenexCNF) : Formula :=
  let N := 2 * x.rounds.length
  let uniqDepth := Formula.bigAnd ((List.range (N + 1)).flatMap fun d =>
    ((List.range (N + 1)).filter fun d' => decide (d' ≠ d)).map fun d' =>
      .imp (.atom (kb1DepthAtom d)) (.neg (.atom (kb1DepthAtom d'))))
  let branchEx := Formula.bigAnd ((List.range x.rounds.length).map fun k =>
    .imp (.atom (kb1DepthAtom (2 * k))) (Formula.hatK 0 (.atom (kb1DepthAtom (2 * k + 1)))))
  let branchAll := Formula.bigAnd ((List.range x.rounds.length).map fun k =>
    .imp (.atom (kb1DepthAtom (2 * k + 1)))
      (Formula.and
        (Formula.hatK 0 (Formula.and (.atom (kb1DepthAtom (2 * k + 2)))
          (.atom (kb1VarAtom (2 * k + 1)))))
        (Formula.hatK 0 (Formula.and (.atom (kb1DepthAtom (2 * k + 2)))
          (.neg (.atom (kb1VarAtom (2 * k + 1))))))))
  let persist := Formula.bigAnd ((List.range N).flatMap fun d =>
    (List.range d).map fun i =>
      .imp (.atom (kb1DepthAtom d))
        (Formula.and
          (.imp (.atom (kb1VarAtom i))
            (.know 0 (.imp (.atom (kb1DepthAtom (d + 1))) (.atom (kb1VarAtom i)))))
          (.imp (.neg (.atom (kb1VarAtom i)))
            (.know 0 (.imp (.atom (kb1DepthAtom (d + 1))) (.neg (.atom (kb1VarAtom i))))))))
  let mat := .imp (.atom (kb1DepthAtom N)) (kb1Matrix (prenexBinders x) x.matrix)
  Formula.bigAnd [uniqDepth, branchEx, branchAll, persist, mat]

/-- Polynomial-time Ladner reduction from `TQBFCNF` to `KB1Sat`. -/
@[expose] def qbfToKB1 (x : PrenexCNF) : Formula :=
  if prenexIsClosed x then
    Formula.and (.atom (kb1DepthAtom 0)) (boxLeK0 (2 * x.rounds.length) (kb1Inv x))
  else .bot

private theorem boxK0_inLang (n : ℕ) {ψ : Formula} (h : ψ.inLang LangMask.L = true) :
    (boxK0 n ψ).inLang LangMask.L = true := by
  induction n with
  | zero => exact h
  | succ n ih => simp [boxK0, ih]

private theorem boxK0_usesOnlyAgents (n : ℕ) {ψ : Formula} (h : ψ.usesOnlyAgents [0] = true) :
    (boxK0 n ψ).usesOnlyAgents [0] = true := by
  induction n with
  | zero => exact h
  | succ n ih => simp [boxK0, Formula.usesOnlyAgents, ih]

private theorem kb1Matrix_inLang (bs : List ℕ) (cnf : CNF ℕ) :
    (kb1Matrix bs cnf).inLang LangMask.L = true := by
  refine Formula.inLang_bigAnd ?_
  intro φ hφ
  simp only [List.mem_map] at hφ
  rcases hφ with ⟨cl, _, rfl⟩
  refine Formula.inLang_bigOr ?_
  intro ψ hψ
  simp only [List.mem_map] at hψ
  rcases hψ with ⟨lit, _, rfl⟩
  cases lit.2 <;> rfl

private theorem kb1Matrix_usesOnlyAgents (bs : List ℕ) (cnf : CNF ℕ) :
    (kb1Matrix bs cnf).usesOnlyAgents [0] = true := by
  simp only [kb1Matrix, usesOnlyAgents_bigAnd, List.all_map, List.all_eq_true, Function.comp_apply]
  intro cl _
  simp only [usesOnlyAgents_bigOr, List.all_map, List.all_eq_true, Function.comp_apply]
  intro lit _
  cases lit.2 <;> simp [Formula.usesOnlyAgents, usesOnlyAgents_neg]

private theorem kb1Inv_inLang (x : PrenexCNF) : (kb1Inv x).inLang LangMask.L = true := by
  unfold kb1Inv
  refine Formula.inLang_bigAnd ?_
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · refine Formula.inLang_bigAnd ?_
    rintro _ h
    simp only [List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨d, _, d', _, rfl⟩; rfl
  · refine Formula.inLang_bigAnd ?_
    rintro _ h
    simp only [List.mem_map] at h
    rcases h with ⟨k, _, rfl⟩; rfl
  · refine Formula.inLang_bigAnd ?_
    rintro _ h
    simp only [List.mem_map] at h
    rcases h with ⟨k, _, rfl⟩; rfl
  · refine Formula.inLang_bigAnd ?_
    rintro _ h
    simp only [List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨d, _, i, _, rfl⟩; rfl
  · simp [kb1Matrix_inLang]

private theorem kb1Inv_usesOnlyAgents (x : PrenexCNF) :
    (kb1Inv x).usesOnlyAgents [0] = true := by
  unfold kb1Inv
  simp only [usesOnlyAgents_bigAnd, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.all_eq_true, List.mem_flatMap, List.mem_map]
    rintro _ ⟨d, _, d', _, rfl⟩; simp [Formula.usesOnlyAgents]
  · simp only [List.all_map, List.all_eq_true, Function.comp_apply]
    intro _ _; simp [Formula.usesOnlyAgents, usesOnlyAgents_hatK]
  · simp only [List.all_map, List.all_eq_true, Function.comp_apply]
    intro _ _; simp [Formula.usesOnlyAgents, usesOnlyAgents_and, usesOnlyAgents_hatK]
  · simp only [List.all_eq_true, List.mem_flatMap, List.mem_map]
    rintro _ ⟨d, _, i, _, rfl⟩; simp [Formula.usesOnlyAgents, usesOnlyAgents_and]
  · simp [Formula.usesOnlyAgents, kb1Matrix_usesOnlyAgents]

theorem qbfToKB1_inLang (x : PrenexCNF) : (qbfToKB1 x).inLang LangMask.L = true := by
  unfold qbfToKB1
  split_ifs
  · refine Formula.inLang_and rfl (Formula.inLang_bigAnd ?_)
    intro φ hφ
    simp only [List.mem_map] at hφ
    rcases hφ with ⟨j, _, rfl⟩
    exact boxK0_inLang j (kb1Inv_inLang x)
  · exact Formula.inLang_bot LangMask.L

theorem qbfToKB1_usesOnlyAgents (x : PrenexCNF) :
    (qbfToKB1 x).usesOnlyAgents [0] = true := by
  unfold qbfToKB1
  split_ifs
  · simp only [usesOnlyAgents_and, Formula.usesOnlyAgents, Bool.true_and, boxLeK0,
      usesOnlyAgents_bigAnd, List.all_map, List.all_eq_true, Function.comp_apply]
    intro j _; exact boxK0_usesOnlyAgents j (kb1Inv_usesOnlyAgents x)
  · exact usesOnlyAgents_bot

private inductive Step0 {W : Type} (M : KripkeModel W) : ℕ → W → W → Prop
  | refl (w : W) : Step0 M 0 w w
  | step {n : ℕ} {w u v : W} : M.R 0 w u → Step0 M n u v → Step0 M (n + 1) w v

private theorem step0_snoc {W : Type} {M : KripkeModel W} {n : ℕ} {w u v : W}
    (h1 : Step0 M n w u) (h2 : M.R 0 u v) : Step0 M (n + 1) w v := by
  induction h1 with
  | refl _ => exact Step0.step h2 (Step0.refl _)
  | step hr _ ih => exact Step0.step hr (ih h2)

private theorem kripkeModels_boxK0_iff {W : Type} {M : KripkeModel W} {n : ℕ} {w : W}
    {ψ : Formula} :
    KripkeModels M w (boxK0 n ψ) ↔ ∀ u, Step0 M n w u → KripkeModels M u ψ := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro h u hu; cases hu; exact h
    · intro h; exact h w (Step0.refl w)
  | succ n ih =>
    simp only [boxK0, KripkeModels]
    constructor
    · intro h v hv; cases hv with | step hr hs => exact (ih.mp (h _ hr)) _ hs
    · intro h u hr; exact ih.mpr fun v hs => h v (Step0.step hr hs)

private theorem kripkeModels_boxLeK0_iff {W : Type} {M : KripkeModel W} {N : ℕ} {w : W}
    {ψ : Formula} :
    KripkeModels M w (boxLeK0 N ψ) ↔ ∀ j ≤ N, ∀ u, Step0 M j w u → KripkeModels M u ψ := by
  simp only [boxLeK0, kripkeModels_bigAnd, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, kripkeModels_boxK0_iff]
  constructor
  · intro h j hj u hu; exact h j (by omega) u hu
  · intro h j hj u hu; exact h j (by omega) u hu

private theorem kb1Inv_at_world {W : Type} {M : KripkeModel W} {x : PrenexCNF} {u : W}
    (h : KripkeModels M u (kb1Inv x)) :
    (∀ d ≤ 2 * x.rounds.length, ∀ d' ≤ 2 * x.rounds.length, d' ≠ d →
      M.V u (kb1DepthAtom d) → ¬ M.V u (kb1DepthAtom d')) ∧
    (∀ k < x.rounds.length, M.V u (kb1DepthAtom (2 * k)) →
      ∃ v, M.R 0 u v ∧ M.V v (kb1DepthAtom (2 * k + 1))) ∧
    (∀ k < x.rounds.length, M.V u (kb1DepthAtom (2 * k + 1)) →
      (∃ v, M.R 0 u v ∧ M.V v (kb1DepthAtom (2 * k + 2)) ∧ M.V v (kb1VarAtom (2 * k + 1))) ∧
      (∃ v, M.R 0 u v ∧ M.V v (kb1DepthAtom (2 * k + 2)) ∧ ¬ M.V v (kb1VarAtom (2 * k + 1)))) ∧
    (∀ d < 2 * x.rounds.length, ∀ i < d, M.V u (kb1DepthAtom d) →
      ∀ v, M.R 0 u v → M.V v (kb1DepthAtom (d + 1)) →
        (M.V u (kb1VarAtom i) ↔ M.V v (kb1VarAtom i))) ∧
    (M.V u (kb1DepthAtom (2 * x.rounds.length)) →
      KripkeModels M u (kb1Matrix (prenexBinders x) x.matrix)) := by
  unfold kb1Inv at h
  simp only [kripkeModels_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨huniq, hex, hall, hper, hmat⟩
  refine ⟨?_, ?_, ?_, ?_, hmat⟩
  · intro d hd d' hd' hne hdu
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq] at huniq
    have h1 := huniq _ ⟨d, by omega, d', ⟨by omega, hne⟩, rfl⟩
    exact h1 hdu
  · intro k hk hdu
    simp only [List.mem_map, List.mem_range] at hex
    have h1 := hex _ ⟨k, hk, rfl⟩
    simp only [KripkeModels, kripkeModels_hatK] at h1
    exact h1 hdu
  · intro k hk hdu
    simp only [List.mem_map, List.mem_range] at hall
    have h1 := hall _ ⟨k, hk, rfl⟩
    simp only [KripkeModels, kripkeModels_and, kripkeModels_hatK] at h1
    exact h1 hdu
  · intro d hd i hi hdu v hru hdv
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hper
    have h1 := hper _ ⟨d, hd, i, hi, rfl⟩
    simp only [KripkeModels, kripkeModels_and] at h1
    have hp := h1 hdu
    exact ⟨fun hu => hp.1 hu v hru hdv,
      fun hv => Classical.byContradiction fun hnu => hp.2 hnu v hru hdv hv⟩

private theorem kb1Matrix_models_iff {W : Type} {M : KripkeModel W} {u : W}
    (bs : List ℕ) (cnf : CNF ℕ) (σ : ℕ → Bool)
    (hσ : ∀ cl ∈ cnf, ∀ lit ∈ cl,
      σ lit.1 = true ↔ M.V u (kb1VarAtom (lastBinderIdx bs lit.1))) :
    KripkeModels M u (kb1Matrix bs cnf) ↔ CNF.eval σ cnf = true := by
  simp only [kb1Matrix, kripkeModels_bigAnd, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, CNF.eval, List.all_eq_true]
  refine forall_congr' fun cl => imp_congr_right fun hcl => ?_
  simp only [kripkeModels_bigOr, List.mem_map, Clause.eval, List.any_eq_true]
  constructor
  · rintro ⟨_, ⟨lit, hlit, rfl⟩, hmod⟩
    refine ⟨lit, hlit, ?_⟩
    have hv := hσ cl hcl lit hlit
    unfold Literal.eval
    cases hpol : lit.2 with
    | false =>
      simp only [hpol, Bool.false_eq_true, ↓reduceIte, KripkeModels] at hmod
      simp only [beq_iff_eq]
      cases hval : σ lit.1
      · rfl
      · exact absurd (hv.mp hval) hmod
    | true =>
      simp only [hpol, ↓reduceIte, KripkeModels] at hmod
      simp only [beq_iff_eq]
      exact hv.mpr hmod
  · rintro ⟨lit, hlit, hev⟩
    refine ⟨_, ⟨lit, hlit, rfl⟩, ?_⟩
    have hv := hσ cl hcl lit hlit
    unfold Literal.eval at hev
    cases hpol : lit.2 with
    | false =>
      simp only [hpol, beq_iff_eq] at hev
      simp only [Bool.false_eq_true, ↓reduceIte, KripkeModels]
      intro hmv
      have := hv.mpr hmv
      rw [hev] at this
      exact Bool.false_ne_true this
    | true =>
      simp only [hpol, beq_iff_eq] at hev
      simp only [↓reduceIte, KripkeModels]
      exact hv.mp hev

private theorem prenexBinders_def (x : PrenexCNF) :
    prenexBinders x = x.rounds.flatMap fun p => [p.1, p.2] := rfl

private theorem lastBinderIdx_def (binders : List ℕ) (v : ℕ) :
    lastBinderIdx binders v = binders.length - 1 - binders.reverse.idxOf v := rfl

private theorem prenexIsClosed_def (x : PrenexCNF) :
    prenexIsClosed x = x.matrix.all fun c => c.all fun l => (prenexBinders x).elem l.1 := rfl

private theorem prenexBinders_len (x : PrenexCNF) :
    (prenexBinders x).length = 2 * x.rounds.length := by
  rw [prenexBinders_def]
  induction x.rounds with
  | nil => simp
  | cons r rs ih => simp; omega

private theorem prenexBinders_get_even (rs : List (ℕ × ℕ)) (i : ℕ) (hi : i < rs.length) :
    (rs.flatMap fun r => [r.1, r.2])[2 * i]'(by
      have hlen : (rs.flatMap fun r => [r.1, r.2]).length = 2 * rs.length := by
        induction rs with | nil => simp | cons _ _ _ih => simp; omega
      omega) = rs[i].1 := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append, h,
        List.getElem_cons_succ] using ih i (by simpa using hi)

private theorem prenexBinders_get_odd (rs : List (ℕ × ℕ)) (i : ℕ) (hi : i < rs.length) :
    (rs.flatMap fun r => [r.1, r.2])[2 * i + 1]'(by
      have hlen : (rs.flatMap fun r => [r.1, r.2]).length = 2 * rs.length := by
        induction rs with | nil => simp | cons _ _ _ih => simp; omega
      omega) = rs[i].2 := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : 2 * (i + 1) + 1 = (2 * i + 2) + 1 := by omega
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append, h,
        List.getElem_cons_succ] using ih i (by simpa using hi)

private theorem idxOf_getElem_le_self_local {α : Type} [DecidableEq α] :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), l.idxOf l[i] ≤ i := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      split_ifs
      · omega
      · exact Nat.succ_le_succ (ih i (Nat.lt_of_succ_lt_succ hi))

private theorem lastBinderIdx_spec_local {bs : List ℕ} {v : ℕ} (hv : v ∈ bs) :
    lastBinderIdx bs v < bs.length ∧
    bs[lastBinderIdx bs v]'(by
      have hlt : bs.reverse.idxOf v < bs.reverse.length :=
        List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hv)
      simp only [List.length_reverse] at hlt
      rw [lastBinderIdx_def]; omega) = v ∧
    ∀ j (hj : j < bs.length), lastBinderIdx bs v < j → bs[j] ≠ v := by
  have hrev : v ∈ bs.reverse := List.mem_reverse.mpr hv
  have hidx_lt : bs.reverse.idxOf v < bs.reverse.length := List.idxOf_lt_length_of_mem hrev
  have hrev_len : bs.reverse.length = bs.length := List.length_reverse
  have hlt : lastBinderIdx bs v < bs.length := by rw [lastBinderIdx_def]; omega
  refine ⟨hlt, ?_, ?_⟩
  · have hget := List.getElem_idxOf hidx_lt
    rw [List.getElem_reverse] at hget
    convert hget using 2
    rw [lastBinderIdx_def]
  · intro j hj hgt heq
    have hk : bs.length - 1 - j < bs.reverse.length := by rw [hrev_len]; omega
    have hget : bs.reverse[bs.length - 1 - j]'hk = v := by
      rw [List.getElem_reverse]
      convert heq using 2
      omega
    have hle : bs.reverse.idxOf v ≤ bs.length - 1 - j := by
      rw [← hget]; exact idxOf_getElem_le_self_local bs.reverse _ hk
    rw [lastBinderIdx_def] at hgt; omega

private theorem prenexIsClosed_eq_true_iff (x : PrenexCNF) :
    prenexIsClosed x = true ↔ QBF.Closed (QBF.rounds x.rounds (QBF.ofCNF x.matrix)) := by
  rw [prenexIsClosed_def, prenexBinders_def]
  unfold QBF.Closed
  simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  rw [Finset.eq_empty_iff_forall_notMem]
  have hfv : ∀ v, v ∈ (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).freeVars ↔
      (∃ c ∈ x.matrix, ∃ l ∈ c, l.1 = v) ∧ ∀ p ∈ x.rounds, v ≠ p.1 ∧ v ≠ p.2 := by
    intro v
    induction x.rounds with
    | nil =>
      simp only [QBF.rounds, List.foldr_nil, QBF.mem_freeVars_ofCNF, CNF.vars, List.mem_map,
        List.mem_flatten, List.not_mem_nil, false_implies, forall_const, and_true]
      constructor
      · rintro ⟨l, ⟨c, hc, hl⟩, rfl⟩; exact ⟨c, hc, l, hl, rfl⟩
      · rintro ⟨c, hc, l, hl, rfl⟩; exact ⟨l, ⟨c, hc, hl⟩, rfl⟩
    | cons p ps ih =>
      simp only [QBF.rounds, List.foldr_cons, QBF.freeVars, Finset.mem_erase, List.mem_cons,
        forall_eq_or_imp] at ih ⊢
      rw [ih]; tauto
  simp_rw [hfv]
  constructor
  · intro h v ⟨⟨c, hc, l, hl, hv⟩, hnot⟩
    subst hv
    rcases h c hc l hl with ⟨p, hp, hpeq | hpeq⟩
    · exact (hnot p hp).1 hpeq
    · exact (hnot p hp).2 hpeq
  · intro h c hc l hl
    by_contra hno
    push Not at hno
    exact h l.1 ⟨⟨c, hc, l, hl, rfl⟩, hno⟩

private theorem qbfToKB1_sound (x : PrenexCNF) (h : qbfToKB1 x ∈ KB1Sat) :
    x ∈ TQBFCNF := by
  classical
  rw [mem_TQBFCNF, TQBF, Set.mem_ofPred_eq]
  by_cases hcl : prenexIsClosed x = true
  · rcases h with ⟨_, _, W, M, w, _, hmod⟩
    simp only [qbfToKB1, hcl, ↓reduceIte, kripkeModels_and, KripkeModels,
      kripkeModels_boxLeK0_iff] at hmod
    rcases hmod with ⟨hd0, hbox⟩
    have hmain : ∀ (pre suf : List (ℕ × ℕ)), pre ++ suf = x.rounds →
        ∀ (u : W) (σ : ℕ → Bool),
          Step0 M (2 * pre.length) w u →
          M.V u (kb1DepthAtom (2 * pre.length)) →
          (∀ v ∈ prenexBinders x, lastBinderIdx (prenexBinders x) v < 2 * pre.length →
            (σ v = true ↔ M.V u (kb1VarAtom (lastBinderIdx (prenexBinders x) v)))) →
          (QBF.rounds suf (QBF.ofCNF x.matrix)).eval σ = true := by
      intro pre suf
      induction suf generalizing pre with
      | nil =>
        intro hsplit u σ hstep hdu hagree
        have hlen : pre.length = x.rounds.length := by
          have := congrArg List.length hsplit; simpa using this
        have hinv := kb1Inv_at_world (hbox (2 * pre.length) (by omega) u hstep)
        have hmat := hinv.2.2.2.2 (by rwa [← hlen])
        simp only [QBF.rounds, List.foldr_nil, QBF.eval_ofCNF]
        refine (kb1Matrix_models_iff (prenexBinders x) x.matrix σ ?_).mp hmat
        intro cl hcl_mem lit hlit_mem
        have hv : lit.1 ∈ prenexBinders x := by
          rw [prenexIsClosed_def] at hcl
          simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hcl
          exact hcl cl hcl_mem lit hlit_mem
        have hlt : lastBinderIdx (prenexBinders x) lit.1 < 2 * pre.length := by
          rw [hlen, ← prenexBinders_len]
          exact (lastBinderIdx_spec_local hv).1
        exact hagree lit.1 hv hlt
      | cons r rest ih =>
        rcases r with ⟨exV, allV⟩
        intro hsplit u σ hstep hdu hagree
        set t := pre.length
        have hlt_r : t < x.rounds.length := by
          have := congrArg List.length hsplit; simp at this; omega
        have hinv0 := kb1Inv_at_world (hbox (2 * t) (by omega) u hstep)
        rcases hinv0.2.1 t hlt_r hdu with ⟨u₁, hru₁, hdu₁⟩
        have hstep₁ : Step0 M (2 * t + 1) w u₁ := step0_snoc hstep hru₁
        have hinv1 := kb1Inv_at_world (hbox (2 * t + 1) (by omega) u₁ hstep₁)
        have hper0 : ∀ i < 2 * t, M.V u (kb1VarAtom i) ↔ M.V u₁ (kb1VarAtom i) :=
          fun i hi => hinv0.2.2.2.1 (2 * t) (by omega) i hi hdu u₁ hru₁ hdu₁
        let b₁ : Bool := decide (M.V u₁ (kb1VarAtom (2 * t)))
        simp only [QBF.rounds, List.foldr_cons, QBF.eval_ex, QBF.eval_all,
          Bool.or_eq_true, Bool.and_eq_true]
        have hget_ex : (prenexBinders x)[2 * t]'(by rw [prenexBinders_len]; omega) = exV := by
          have h1 := prenexBinders_get_even x.rounds t hlt_r
          have h2 : x.rounds[t]'hlt_r = (exV, allV) := by
            have := List.getElem_append_right (as := pre) (bs := (exV, allV) :: rest) (i := t)
              (le_refl t) (h₂ := by simp [t])
            simp only [t, Nat.sub_self, List.getElem_cons_zero] at this
            simpa [hsplit] using this
          simpa [prenexBinders_def, h2] using h1
        have hget_all : (prenexBinders x)[2 * t + 1]'(by rw [prenexBinders_len]; omega) = allV := by
          have h1 := prenexBinders_get_odd x.rounds t hlt_r
          have h2 : x.rounds[t]'hlt_r = (exV, allV) := by
            have := List.getElem_append_right (as := pre) (bs := (exV, allV) :: rest) (i := t)
              (le_refl t) (h₂ := by simp [t])
            simp only [t, Nat.sub_self, List.getElem_cons_zero] at this
            simpa [hsplit] using this
          simpa [prenexBinders_def, h2] using h1
        have hboth : ∀ b₂ : Bool,
            (QBF.rounds rest (QBF.ofCNF x.matrix)).eval
              (Function.update (Function.update σ exV b₁) allV b₂) = true := by
          intro b₂
          have hbr := hinv1.2.2.1 t hlt_r hdu₁
          obtain ⟨u₂, hru₂, hdu₂, hv₂⟩ :
              ∃ u₂, M.R 0 u₁ u₂ ∧ M.V u₂ (kb1DepthAtom (2 * t + 2)) ∧
                (b₂ = true ↔ M.V u₂ (kb1VarAtom (2 * t + 1))) := by
            cases b₂ with
            | true =>
              rcases hbr.1 with ⟨u₂, h1, h2, h3⟩
              exact ⟨u₂, h1, h2, by simp [h3]⟩
            | false =>
              rcases hbr.2 with ⟨u₂, h1, h2, h3⟩
              exact ⟨u₂, h1, h2, by simp [h3]⟩
          have hstep₂ : Step0 M (2 * (pre ++ [(exV, allV)]).length) w u₂ := by
            have heq : 2 * (pre ++ [(exV, allV)]).length = (2 * t + 1) + 1 := by simp [t]; omega
            rw [heq]; exact step0_snoc hstep₁ hru₂
          have hper1 : ∀ i < 2 * t + 1, M.V u₁ (kb1VarAtom i) ↔ M.V u₂ (kb1VarAtom i) :=
            fun i hi => hinv1.2.2.2.1 (2 * t + 1) (by omega) i hi hdu₁ u₂ hru₂ hdu₂
          refine ih (pre ++ [(exV, allV)]) (by simpa [List.append_assoc] using hsplit)
            u₂ (Function.update (Function.update σ exV b₁) allV b₂) hstep₂
            (by simpa [t, show 2 * (t + 1) = 2 * t + 2 by omega] using hdu₂) ?_
          intro v hv hltv
          have hltv' : lastBinderIdx (prenexBinders x) v < 2 * t + 2 := by
            simp only [List.length_append, List.length_singleton] at hltv; omega
          have hspec := lastBinderIdx_spec_local hv
          by_cases hA : lastBinderIdx (prenexBinders x) v = 2 * t + 1
          · have hvall : v = allV := by
              rw [← hspec.2.1, ← hget_all]; congr 1
            subst hvall
            simp only [Function.update_self, hA]
            exact hv₂
          · have hneA : v ≠ allV := by
              intro heq; subst heq
              exact hspec.2.2 (2 * t + 1) (by rw [prenexBinders_len]; omega) (by omega) hget_all
            by_cases hE : lastBinderIdx (prenexBinders x) v = 2 * t
            · have hvex : v = exV := by
                rw [← hspec.2.1, ← hget_ex]; congr 1
              subst hvex
              rw [Function.update_of_ne hneA, Function.update_self, hE]
              simp only [b₁, decide_eq_true_eq]
              exact hper1 (2 * t) (by omega)
            · have hneE : v ≠ exV := by
                intro heq; subst heq
                exact hspec.2.2 (2 * t) (by rw [prenexBinders_len]; omega) (by omega) hget_ex
              have hlt0 : lastBinderIdx (prenexBinders x) v < 2 * t := by omega
              rw [Function.update_of_ne hneA, Function.update_of_ne hneE]
              exact (hagree v hv hlt0).trans ((hper0 _ hlt0).trans (hper1 _ (by omega)))
        cases hb₁ : b₁ with
        | false =>
          exact Or.inl ⟨by simpa [hb₁, QBF.rounds] using hboth false,
            by simpa [hb₁, QBF.rounds] using hboth true⟩
        | true =>
          exact Or.inr ⟨by simpa [hb₁, QBF.rounds] using hboth false,
            by simpa [hb₁, QBF.rounds] using hboth true⟩
    refine ⟨(prenexIsClosed_eq_true_iff x).mp hcl, ?_⟩
    exact hmain [] x.rounds rfl w (fun _ => false) (Step0.refl w) hd0
      (fun _ _ hlt => by simp at hlt)
  · rcases h with ⟨_, _, _, _, _, _, hmod⟩
    simp [qbfToKB1, hcl] at hmod

private def assignOfBits (bs : List ℕ) (s : List Bool) : ℕ → Bool :=
  (bs.zip s).foldl (fun σ p => Function.update σ p.1 p.2) (fun _ => false)

private theorem assignOfBits_snoc (bs : List ℕ) (s : List Bool) (b : Bool)
    (hs : s.length < bs.length) :
    assignOfBits bs (s ++ [b]) = Function.update (assignOfBits bs s) (bs[s.length]'hs) b := by
  unfold assignOfBits
  have hzip : bs.zip (s ++ [b]) = bs.zip s ++ [(bs[s.length]'hs, b)] := by
    induction bs generalizing s with
    | nil => simp at hs
    | cons a bs ih =>
      cases s with
      | nil => simp
      | cons c s =>
        simp only [List.cons_append, List.zip_cons_cons, List.length_cons, List.getElem_cons_succ]
        congr 1
        exact ih s (by simpa using hs)
  rw [hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem assignOfBits_eq_lastBinderIdx (bs : List ℕ) (s : List Bool)
    (hlen : s.length = bs.length) {v : ℕ} (hv : v ∈ bs) :
    assignOfBits bs s v = decide (s[lastBinderIdx bs v]? = some true) := by
  have hspec := lastBinderIdx_spec_local hv
  set idx := lastBinderIdx bs v
  have hfold : ∀ (l : List (ℕ × Bool)) (σ : ℕ → Bool),
      (∀ p ∈ l, p.1 ≠ v) →
      l.foldl (fun τ p => Function.update τ p.1 p.2) σ v = σ v := by
    intro l
    induction l with
    | nil => intro σ _; rfl
    | cons p l ih =>
      intro σ hall
      simp only [List.foldl_cons]
      rw [ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))]
      exact Function.update_of_ne (Ne.symm (hall p (List.mem_cons_self ..))) _ _
  have hzip_len : (bs.zip s).length = bs.length := by simp [hlen]
  have hsplit : bs.zip s = (bs.zip s).take idx ++ [(v, s[idx]'(by omega))] ++
      (bs.zip s).drop (idx + 1) := by
    have h1 := List.take_append_drop idx (bs.zip s)
    have h2 : (bs.zip s).drop idx = (bs.zip s)[idx]'(by omega) :: (bs.zip s).drop (idx + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have h3 : (bs.zip s)[idx]'(by omega) = (v, s[idx]'(by omega)) := by
      rw [List.getElem_zip]
      exact Prod.ext hspec.2.1 rfl
    conv_lhs => rw [← h1, h2, h3]
    simp [List.append_assoc]
  unfold assignOfBits
  rw [hsplit, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hfold]
  · simp only [Function.update_self]
    rw [List.getElem?_eq_getElem (by omega)]
    cases s[idx]'(by omega) <;> rfl
  · intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
    simp only [List.getElem_drop, List.getElem_zip]
    have hlt : idx + 1 + j < bs.length := by
      simp only [List.length_drop, hzip_len] at hj; omega
    exact hspec.2.2 (idx + 1 + j) hlt (by omega)

private def evalAtPrefix (x : PrenexCNF) (s : List Bool) : Prop :=
  if s.length % 2 = 0 then
    (QBF.rounds (x.rounds.drop (s.length / 2)) (QBF.ofCNF x.matrix)).eval
      (assignOfBits (prenexBinders x) s) = true
  else
    ∃ hk : s.length / 2 < x.rounds.length,
      ∀ b₂ : Bool,
        (QBF.rounds (x.rounds.drop (s.length / 2 + 1)) (QBF.ofCNF x.matrix)).eval
          (Function.update (assignOfBits (prenexBinders x) s) (x.rounds[s.length / 2]'hk).2 b₂) =
            true

private theorem qbfToKB1_complete (x : PrenexCNF) (hx : x ∈ TQBFCNF) :
    qbfToKB1 x ∈ KB1Sat := by
  classical
  rw [mem_TQBFCNF, TQBF, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨hclosed, heval⟩
  have hcl : prenexIsClosed x = true := (prenexIsClosed_eq_true_iff x).mpr hclosed
  refine ⟨qbfToKB1_inLang x, qbfToKB1_usesOnlyAgents x, ?_⟩
  let W := {s : List Bool // s.length ≤ 2 * x.rounds.length ∧ evalAtPrefix x s}
  let M : KripkeModel W :=
    { R := fun _ s₁ s₂ => (∃ b, s₂.1 = s₁.1 ++ [b]) ∨ (∃ b, s₁.1 = s₂.1 ++ [b])
      V := fun s p => (∃ d, p = kb1DepthAtom d ∧ s.1.length = d) ∨
        (∃ i, p = kb1VarAtom i ∧ s.1[i]? = some true) }
  have hsym : M.isSymmetric := by
    intro _ u v h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hroot_mem : evalAtPrefix x [] := by
    simp [evalAtPrefix, assignOfBits, heval]
  let w0 : W := ⟨[], Nat.zero_le _, hroot_mem⟩
  refine ⟨W, M, w0, hsym, ?_⟩
  simp only [qbfToKB1, hcl, ↓reduceIte, kripkeModels_and, KripkeModels, kripkeModels_boxLeK0_iff]
  refine ⟨Or.inl ⟨0, rfl, rfl⟩, fun _ _ s _ => ?_⟩
  have hVdepth : ∀ (u : W) (d : ℕ), M.V u (kb1DepthAtom d) ↔ u.1.length = d := by
    intro u d; simp only [M, kb1DepthAtom, kb1VarAtom]
    constructor
    · rintro (⟨d', hd', hlen⟩ | ⟨i, hi, _⟩)
      · omega
      · omega
    · intro h; exact Or.inl ⟨d, rfl, h⟩
  have hVvar : ∀ (u : W) (i : ℕ), M.V u (kb1VarAtom i) ↔ u.1[i]? = some true := by
    intro u i; simp only [M, kb1DepthAtom, kb1VarAtom]
    constructor
    · rintro (⟨d, hd, _⟩ | ⟨i', hi', hget⟩)
      · omega
      · have : i' = i := by omega
        rwa [← this]
    · intro h; exact Or.inr ⟨i, rfl, h⟩
  unfold kb1Inv
  simp only [kripkeModels_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    rintro _ ⟨d, _, d', ⟨_, hne⟩, rfl⟩ h1 h2
    simp only [KripkeModels, hVdepth] at h1 h2
    omega
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, hk, rfl⟩ hlen
    simp only [KripkeModels, kripkeModels_hatK, hVdepth] at hlen ⊢
    have hev := s.2.2
    unfold evalAtPrefix at hev
    rw [hlen] at hev
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)] at hev
    rw [List.drop_eq_getElem_cons hk] at hev
    simp only [QBF.rounds, List.foldr_cons, QBF.eval_ex, QBF.eval_all,
      Bool.or_eq_true, Bool.and_eq_true] at hev
    obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Bool, ∀ b₂ : Bool,
        (QBF.rounds (x.rounds.drop (k + 1)) (QBF.ofCNF x.matrix)).eval
          (Function.update (Function.update (assignOfBits (prenexBinders x) s.1)
            (x.rounds[k]'hk).1 b₁) (x.rounds[k]'hk).2 b₂) = true := by
      rcases hev with ⟨hf, ht⟩ | ⟨hf, ht⟩
      · exact ⟨false, fun b₂ => by cases b₂ <;> assumption⟩
      · exact ⟨true, fun b₂ => by cases b₂ <;> assumption⟩
    have hslt : s.1.length < (prenexBinders x).length := by rw [prenexBinders_len]; omega
    have hget : (prenexBinders x)[s.1.length]'hslt = (x.rounds[k]'hk).1 := by
      have h1 := prenexBinders_get_even x.rounds k hk
      simpa [prenexBinders_def, hlen] using h1
    have hmem1 : evalAtPrefix x (s.1 ++ [b₁]) := by
      have hlen1 : (s.1 ++ [b₁]).length = 2 * k + 1 := by simp [hlen]
      have hmod : (s.1 ++ [b₁]).length % 2 ≠ 0 := by omega
      have hdiv : (s.1 ++ [b₁]).length / 2 = k := by omega
      simp only [evalAtPrefix, hmod, ↓reduceIte, hdiv]
      refine ⟨hk, fun b₂ => ?_⟩
      rw [assignOfBits_snoc (prenexBinders x) s.1 b₁ hslt, hget]
      exact hb₁ b₂
    exact ⟨⟨s.1 ++ [b₁], by simp [hlen]; omega, hmem1⟩, Or.inl ⟨b₁, rfl⟩, by simp [hlen]⟩
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, hk, rfl⟩ hlen
    simp only [KripkeModels, kripkeModels_and, kripkeModels_hatK, hVdepth, hVvar] at hlen ⊢
    have hev := s.2.2
    have hmod : s.1.length % 2 ≠ 0 := by omega
    have hdiv : s.1.length / 2 = k := by omega
    simp only [evalAtPrefix, hmod, ↓reduceIte, hdiv] at hev
    rcases hev with ⟨_, hall⟩
    have hslt : s.1.length < (prenexBinders x).length := by rw [prenexBinders_len]; omega
    have hget : (prenexBinders x)[s.1.length]'hslt = (x.rounds[k]'hk).2 := by
      have h1 := prenexBinders_get_odd x.rounds k hk
      simpa [prenexBinders_def, hlen] using h1
    have hmk : ∀ b₂ : Bool, evalAtPrefix x (s.1 ++ [b₂]) := by
      intro b₂
      have hlen2 : (s.1 ++ [b₂]).length = 2 * (k + 1) := by simp [hlen]; omega
      simp only [evalAtPrefix, hlen2, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by omega : 0 < 2)]
      rw [assignOfBits_snoc (prenexBinders x) s.1 b₂ hslt, hget]
      exact hall b₂
    refine ⟨⟨⟨s.1 ++ [true], by simp [hlen]; omega, hmk true⟩, Or.inl ⟨true, rfl⟩,
        by simp [hlen], by simp [← hlen]⟩,
      ⟨⟨s.1 ++ [false], by simp [hlen]; omega, hmk false⟩, Or.inl ⟨false, rfl⟩,
        by simp [hlen], by simp [← hlen]⟩⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    rintro _ ⟨d, _, i, hi, rfl⟩ hlen
    simp only [KripkeModels, kripkeModels_and, hVdepth, hVvar] at hlen ⊢
    refine ⟨fun hvi v hrv hlenv => ?_, fun hvi v hrv hlenv => ?_⟩
    · rcases hrv with ⟨b, hb⟩ | ⟨b, hb⟩
      · rw [hb, List.getElem?_append_left (by omega)]; exact hvi
      · have := congrArg List.length hb; simp at this; omega
    · rcases hrv with ⟨b, hb⟩ | ⟨b, hb⟩
      · rw [hb, List.getElem?_append_left (by omega)]; exact hvi
      · have := congrArg List.length hb; simp at this; omega
  · simp only [KripkeModels, hVdepth]
    intro hlen
    have hev := s.2.2
    unfold evalAtPrefix at hev
    rw [hlen] at hev
    simp only [Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by omega : 0 < 2), List.drop_length, QBF.rounds,
      List.foldr_nil, QBF.eval_ofCNF] at hev
    refine (kb1Matrix_models_iff (prenexBinders x) x.matrix
      (assignOfBits (prenexBinders x) s.1) ?_).mpr hev
    intro cl hcl_mem lit hlit_mem
    have hv : lit.1 ∈ prenexBinders x := by
      rw [prenexIsClosed_def] at hcl
      simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hcl
      exact hcl cl hcl_mem lit hlit_mem
    rw [assignOfBits_eq_lastBinderIdx (prenexBinders x) s.1
      (by rw [hlen, prenexBinders_len]) hv, decide_eq_true_eq, hVvar]

/-! ### Polynomial-time computability of `qbfToKB1` -/

private theorem boxK0_tokens (j : ℕ) (ψ : Formula) :
    (boxK0 j ψ).tokens = List.replicate j (.know, 0, []) ++ ψ.tokens := by
  induction j with
  | zero => simp [boxK0]
  | succ j ih => simp [boxK0, List.replicate_succ, ih]

private theorem computableInPolyTime_boxK0_pair :
    ComputableInPolyTime (fun p : ℕ × Formula => boxK0 p.1 p.2)
      (encPair encUnary encFormula) encFormula := by
  refine computableInPolyTime_of_formulaTokens
    (l := fun p : ℕ × Formula => List.replicate p.1 (.know, 0, []) ++ p.2.tokens)
    ?_ (fun p => boxK0_tokens p.1 p.2)
  have hrep : ComputableInPolyTime
      (fun p : ℕ × Formula => List.replicate p.1 ((FormulaKind.know, 0, []) : FormulaToken))
      (encPair encUnary encFormula) (encList encFormulaToken) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.fst encUnary encFormula)
      (ComputableInPolyTime.const ((FormulaKind.know, 0, []) : FormulaToken))
  have htoks : ComputableInPolyTime (fun p : ℕ × Formula => p.2.tokens)
      (encPair encUnary encFormula) (encList encFormulaToken) :=
    ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.snd encUnary encFormula)
      (fun p => encFormula_apply p.2)
  exact (ComputableInPolyTime.listAppend encFormulaToken).comp (hrep.prod htoks)

@[fun_prop]
private theorem computableInPolyTime_lastBinderIdx_local :
    ComputableInPolyTime (fun p : List ℕ × ℕ => lastBinderIdx p.1 p.2)
      (encPair (encList encNat) encNat) encNat := by
  simp only [lastBinderIdx_def]
  exact ComputableInPolyTime.unary_to_binary.comp (by polytime : ComputableInPolyTime
    (fun p : List ℕ × ℕ => p.1.length - 1 - p.1.reverse.idxOf p.2)
    (encPair (encList encNat) encNat) encUnary)

@[fun_prop]
private theorem computableInPolyTime_kb1VarAtom :
    ComputableInPolyTime kb1VarAtom encNat encNat := by
  unfold kb1VarAtom
  have hm := ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.const 2).prod ComputableInPolyTime.id')
  exact ComputableInPolyTime.binary_add' hm (ComputableInPolyTime.const 1)

@[fun_prop]
private theorem computableInPolyTime_kb1Lit :
    ComputableInPolyTime
      (fun p : List ℕ × Literal ℕ =>
        if p.2.2 then Formula.atom (kb1VarAtom (lastBinderIdx p.1 p.2.1))
        else .neg (.atom (kb1VarAtom (lastBinderIdx p.1 p.2.1))))
      (encPair (encList encNat) (encPair encNat encBool)) encFormula := by
  have hat : ComputableInPolyTime
      (fun p : List ℕ × Literal ℕ => Formula.atom (kb1VarAtom (lastBinderIdx p.1 p.2.1)))
      (encPair (encList encNat) (encPair encNat encBool)) encFormula :=
    computableInPolyTime_formula_atom (by polytime)
  have hcond : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => p.2.2)
      (encPair (encList encNat) (encPair encNat encBool)) encBool := by polytime
  exact ComputableInPolyTime.ite hcond hat (computableInPolyTime_formula_neg hat)

private theorem computableInPolyTime_kb1Matrix :
    ComputableInPolyTime (fun x : PrenexCNF => kb1Matrix (prenexBinders x) x.matrix)
      encPrenexCNF encFormula := by
  unfold kb1Matrix
  simp only [prenexBinders_def]
  polytime

private theorem computableInPolyTime_kb1InvUniq :
    ComputableInPolyTime
      (fun n : ℕ => Formula.bigAnd ((List.range (n + 1)).flatMap fun d =>
        ((List.range (n + 1)).filter fun d' => decide (d' ≠ d)).map fun d' =>
          Formula.imp (.atom (kb1DepthAtom d)) (.neg (.atom (kb1DepthAtom d')))))
      encUnary encFormula := by
  have h2u : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (by polytime : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary)
  have hitem : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        Formula.imp (.atom (kb1DepthAtom p.1.2)) (.neg (.atom (kb1DepthAtom p.2))))
      (encPair (encPair encUnary encUnary) encUnary) encFormula := by
    unfold kb1DepthAtom
    have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      h2u.comp (by polytime)
    have hd' : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.2)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      h2u.comp (ComputableInPolyTime.snd _ encUnary)
    exact computableInPolyTime_formula_imp (computableInPolyTime_formula_atom hd)
      (computableInPolyTime_formula_neg (computableInPolyTime_formula_atom hd'))
  have hfilt : ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.range (q.1 + 1)).filter fun d' => decide (d' ≠ q.2))
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (by polytime) (by polytime)
  have hinner : ComputableInPolyTime
      (fun q : ℕ × ℕ => ((List.range (q.1 + 1)).filter fun d' => decide (d' ≠ q.2)).map fun d' =>
        Formula.imp (.atom (kb1DepthAtom q.2)) (.neg (.atom (kb1DepthAtom d'))))
      (encPair encUnary encUnary) (encList encFormula) :=
    ComputableInPolyTime.mapWithInput hfilt hitem
  have houter : ComputableInPolyTime
      (fun n : ℕ => (List.range (n + 1)).map fun d =>
        ((List.range (n + 1)).filter fun d' => decide (d' ≠ d)).map fun d' =>
          Formula.imp (.atom (kb1DepthAtom d)) (.neg (.atom (kb1DepthAtom d'))))
      encUnary (encList (encList encFormula)) :=
    ComputableInPolyTime.mapWithInput (by polytime) hinner
  have hflat : ComputableInPolyTime
      (fun n : ℕ => (List.range (n + 1)).flatMap fun d =>
        ((List.range (n + 1)).filter fun d' => decide (d' ≠ d)).map fun d' =>
          Formula.imp (.atom (kb1DepthAtom d)) (.neg (.atom (kb1DepthAtom d'))))
      encUnary (encList encFormula) := by
    simpa only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
      (ComputableInPolyTime.flatten encFormula).comp houter
  exact computableInPolyTime_formula_bigAnd hflat

private theorem computableInPolyTime_kb1InvBrEx :
    ComputableInPolyTime
      (fun m : ℕ => Formula.bigAnd ((List.range m).map fun k =>
        Formula.imp (.atom (kb1DepthAtom (2 * k)))
          (Formula.hatK 0 (.atom (kb1DepthAtom (2 * k + 1))))))
      encUnary encFormula := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.unary_range' ComputableInPolyTime.id'
  have hitem : ComputableInPolyTime
      (fun k : ℕ => Formula.imp (.atom (kb1DepthAtom (2 * k)))
        (Formula.hatK 0 (.atom (kb1DepthAtom (2 * k + 1)))))
      encUnary encFormula := by
    unfold kb1DepthAtom
    have ha : ComputableInPolyTime (fun k : ℕ => 2 * (2 * k)) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    have hb : ComputableInPolyTime (fun k : ℕ => 2 * (2 * k + 1)) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    exact computableInPolyTime_formula_imp (computableInPolyTime_formula_atom ha)
      (computableInPolyTime_formula_hatK (ComputableInPolyTime.const 0)
        (computableInPolyTime_formula_atom hb))
  exact computableInPolyTime_formula_bigAnd ((ComputableInPolyTime.map hitem).comp hrange)

private theorem computableInPolyTime_kb1InvBrAll :
    ComputableInPolyTime
      (fun m : ℕ => Formula.bigAnd ((List.range m).map fun k =>
        Formula.imp (.atom (kb1DepthAtom (2 * k + 1)))
          (Formula.and
            (Formula.hatK 0 (Formula.and (.atom (kb1DepthAtom (2 * k + 2)))
              (.atom (kb1VarAtom (2 * k + 1)))))
            (Formula.hatK 0 (Formula.and (.atom (kb1DepthAtom (2 * k + 2)))
              (.neg (.atom (kb1VarAtom (2 * k + 1)))))))))
      encUnary encFormula := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.unary_range' ComputableInPolyTime.id'
  have hitem : ComputableInPolyTime
      (fun k : ℕ => Formula.imp (.atom (kb1DepthAtom (2 * k + 1)))
        (Formula.and
          (Formula.hatK 0 (Formula.and (.atom (kb1DepthAtom (2 * k + 2)))
            (.atom (kb1VarAtom (2 * k + 1)))))
          (Formula.hatK 0 (Formula.and (.atom (kb1DepthAtom (2 * k + 2)))
            (.neg (.atom (kb1VarAtom (2 * k + 1))))))))
      encUnary encFormula := by
    unfold kb1DepthAtom kb1VarAtom
    have hd1 : ComputableInPolyTime (fun k : ℕ => 2 * (2 * k + 1)) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    have hd2 : ComputableInPolyTime (fun k : ℕ => 2 * (2 * k + 2)) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    have hv1 : ComputableInPolyTime (fun k : ℕ => 2 * (2 * k + 1) + 1) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    have hA := computableInPolyTime_formula_atom hd2
    have hV := computableInPolyTime_formula_atom hv1
    exact computableInPolyTime_formula_imp (computableInPolyTime_formula_atom hd1)
      (computableInPolyTime_formula_and
        (computableInPolyTime_formula_hatK (ComputableInPolyTime.const 0)
          (computableInPolyTime_formula_and hA hV))
        (computableInPolyTime_formula_hatK (ComputableInPolyTime.const 0)
          (computableInPolyTime_formula_and hA (computableInPolyTime_formula_neg hV))))
  exact computableInPolyTime_formula_bigAnd ((ComputableInPolyTime.map hitem).comp hrange)

private theorem computableInPolyTime_kb1InvPers :
    ComputableInPolyTime
      (fun n : ℕ => Formula.bigAnd ((List.range n).flatMap fun d =>
        (List.range d).map fun i =>
          Formula.imp (.atom (kb1DepthAtom d))
            (Formula.and
              (.imp (.atom (kb1VarAtom i))
                (.know 0 (.imp (.atom (kb1DepthAtom (d + 1))) (.atom (kb1VarAtom i)))))
              (.imp (.neg (.atom (kb1VarAtom i)))
                (.know 0 (.imp (.atom (kb1DepthAtom (d + 1))) (.neg (.atom (kb1VarAtom i)))))))))
      encUnary encFormula := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.unary_range' ComputableInPolyTime.id'
  have h2u : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (by polytime : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary)
  have h2u1 : ComputableInPolyTime (fun n : ℕ => 2 * n + 1) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (by polytime : ComputableInPolyTime (fun n : ℕ => 2 * n + 1) encUnary encUnary)
  have hitem : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        Formula.imp (.atom (kb1DepthAtom p.1))
          (Formula.and
            (.imp (.atom (kb1VarAtom p.2))
              (.know 0 (.imp (.atom (kb1DepthAtom (p.1 + 1))) (.atom (kb1VarAtom p.2)))))
            (.imp (.neg (.atom (kb1VarAtom p.2)))
              (.know 0 (.imp (.atom (kb1DepthAtom (p.1 + 1))) (.neg (.atom (kb1VarAtom p.2))))))))
      (encPair encUnary encUnary) encFormula := by
    unfold kb1DepthAtom kb1VarAtom
    have hd : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1)
        (encPair encUnary encUnary) encNat :=
      h2u.comp (ComputableInPolyTime.fst encUnary encUnary)
    have hd1 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * (p.1 + 1))
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    have hi : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2 + 1)
        (encPair encUnary encUnary) encNat :=
      h2u1.comp (ComputableInPolyTime.snd encUnary encUnary)
    have hAd := computableInPolyTime_formula_atom hd
    have hAd1 := computableInPolyTime_formula_atom hd1
    have hAi := computableInPolyTime_formula_atom hi
    have hNAi := computableInPolyTime_formula_neg hAi
    exact computableInPolyTime_formula_imp hAd
      (computableInPolyTime_formula_and
        (computableInPolyTime_formula_imp hAi
          (computableInPolyTime_formula_know (ComputableInPolyTime.const 0)
            (computableInPolyTime_formula_imp hAd1 hAi)))
        (computableInPolyTime_formula_imp hNAi
          (computableInPolyTime_formula_know (ComputableInPolyTime.const 0)
            (computableInPolyTime_formula_imp hAd1 hNAi))))
  have hinner : ComputableInPolyTime
      (fun d : ℕ => (List.range d).map fun i =>
        Formula.imp (.atom (kb1DepthAtom d))
          (Formula.and
            (.imp (.atom (kb1VarAtom i))
              (.know 0 (.imp (.atom (kb1DepthAtom (d + 1))) (.atom (kb1VarAtom i)))))
            (.imp (.neg (.atom (kb1VarAtom i)))
              (.know 0 (.imp (.atom (kb1DepthAtom (d + 1))) (.neg (.atom (kb1VarAtom i))))))))
      encUnary (encList encFormula) :=
    ComputableInPolyTime.mapWithInput hrange hitem
  have hflat : ComputableInPolyTime
      (fun n : ℕ => (List.range n).flatMap fun d =>
        (List.range d).map fun i =>
          Formula.imp (.atom (kb1DepthAtom d))
            (Formula.and
              (.imp (.atom (kb1VarAtom i))
                (.know 0 (.imp (.atom (kb1DepthAtom (d + 1))) (.atom (kb1VarAtom i)))))
              (.imp (.neg (.atom (kb1VarAtom i)))
                (.know 0 (.imp (.atom (kb1DepthAtom (d + 1))) (.neg (.atom (kb1VarAtom i))))))))
      encUnary (encList encFormula) := by
    simpa only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
      (ComputableInPolyTime.flatten encFormula).comp
        ((ComputableInPolyTime.map hinner).comp hrange)
  exact computableInPolyTime_formula_bigAnd hflat

private theorem computableInPolyTime_kb1Inv :
    ComputableInPolyTime kb1Inv encPrenexCNF encFormula := by
  have hR : ComputableInPolyTime (fun x : PrenexCNF => x.rounds.length) encPrenexCNF encUnary := by
    polytime
  have hN : ComputableInPolyTime (fun x : PrenexCNF => 2 * x.rounds.length)
      encPrenexCNF encUnary :=
    (by polytime : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary).comp hR
  have h2u : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (by polytime : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary)
  have hmat : ComputableInPolyTime
      (fun x : PrenexCNF =>
        Formula.imp (.atom (kb1DepthAtom (2 * x.rounds.length)))
          (kb1Matrix (prenexBinders x) x.matrix))
      encPrenexCNF encFormula :=
    computableInPolyTime_formula_imp
      (computableInPolyTime_formula_atom (h2u.comp hN))
      computableInPolyTime_kb1Matrix
  have h1 := computableInPolyTime_kb1InvUniq.comp hN
  have h2 := computableInPolyTime_kb1InvBrEx.comp hR
  have h3 := computableInPolyTime_kb1InvBrAll.comp hR
  have h4 := computableInPolyTime_kb1InvPers.comp hN
  have hlist :=
    (ComputableInPolyTime.cons encFormula).comp
      (h1.prod ((ComputableInPolyTime.cons encFormula).comp
        (h2.prod ((ComputableInPolyTime.cons encFormula).comp
          (h3.prod ((ComputableInPolyTime.cons encFormula).comp
            (h4.prod ((ComputableInPolyTime.cons encFormula).comp
              (hmat.prod (ComputableInPolyTime.const []))))))))))
  exact (computableInPolyTime_formula_bigAnd hlist).of_enc_eq fun x => by
    simp only [kb1Inv, Function.comp_def]

theorem computableInPolyTime_qbfToKB1 :
    ComputableInPolyTime qbfToKB1 encPrenexCNF encFormula := by
  unfold qbfToKB1
  have hcl : ComputableInPolyTime prenexIsClosed encPrenexCNF encBool :=
    (show ComputableInPolyTime (fun x : PrenexCNF =>
      x.matrix.all fun c => c.all fun l => (x.rounds.flatMap fun p => [p.1, p.2]).elem l.1)
      encPrenexCNF encBool from by polytime).of_enc_eq fun _ => rfl
  have hboxLe : ComputableInPolyTime
      (fun x : PrenexCNF => boxLeK0 (2 * x.rounds.length) (kb1Inv x))
      encPrenexCNF encFormula := by
    unfold boxLeK0
    have hlist : ComputableInPolyTime
        (fun x : PrenexCNF => (List.range (2 * x.rounds.length + 1)).map fun j =>
          boxK0 j (kb1Inv x))
        encPrenexCNF (encList encFormula) := by
      have hitem : ComputableInPolyTime
          (fun p : PrenexCNF × ℕ => boxK0 p.2 (kb1Inv p.1))
          (encPair encPrenexCNF encUnary) encFormula :=
        computableInPolyTime_boxK0_pair.comp
          ((ComputableInPolyTime.snd encPrenexCNF encUnary).prod
            (computableInPolyTime_kb1Inv.comp (ComputableInPolyTime.fst encPrenexCNF encUnary)))
      exact ComputableInPolyTime.mapWithInput (by polytime) hitem
    exact computableInPolyTime_formula_bigAnd hlist
  exact ComputableInPolyTime.ite hcl
    (computableInPolyTime_formula_and (ComputableInPolyTime.const (Formula.atom (kb1DepthAtom 0)))
      hboxLe)
    (ComputableInPolyTime.const Formula.bot)

/-- Unconditional `PSPACE`-hardness of single-agent symmetric modal logic `KB₁`. -/
theorem KB1Sat_pspaceHard : PSPACEHard encFormula KB1Sat :=
  TQBFCNF_pspaceHard.trans
    ⟨qbfToKB1, computableInPolyTime_qbfToKB1,
      fun x => ⟨qbfToKB1_complete x, qbfToKB1_sound x⟩⟩

end KB1Hardness

/-! ### Public equation API -/

section SatKripkeAPI

@[simp] theorem Formula.usesOnlyAgents_atom (S : List ℕ) (p : ℕ) :
    (Formula.atom p).usesOnlyAgents S = true := rfl
@[simp] theorem Formula.usesOnlyAgents_neg (S : List ℕ) (φ : Formula) :
    (Formula.neg φ).usesOnlyAgents S = φ.usesOnlyAgents S := rfl
@[simp] theorem Formula.usesOnlyAgents_imp (S : List ℕ) (φ ψ : Formula) :
    (Formula.imp φ ψ).usesOnlyAgents S = (φ.usesOnlyAgents S && ψ.usesOnlyAgents S) := rfl
@[simp] theorem Formula.usesOnlyAgents_know (S : List ℕ) (a : ℕ) (φ : Formula) :
    (Formula.know a φ).usesOnlyAgents S = (S.elem a && φ.usesOnlyAgents S) := rfl
@[simp] theorem Formula.usesOnlyAgents_common (S : List ℕ) (G : AgentGroup) (φ : Formula) :
    (Formula.common G φ).usesOnlyAgents S =
      (G.toList.all (fun a => S.elem a) && φ.usesOnlyAgents S) := rfl
@[simp] theorem Formula.usesOnlyAgents_distrib (S : List ℕ) (G : AgentGroup) (φ : Formula) :
    (Formula.distrib G φ).usesOnlyAgents S =
      (G.toList.all (fun a => S.elem a) && φ.usesOnlyAgents S) := rfl
@[simp] theorem Formula.usesOnlyAgents_every (S : List ℕ) (G : AgentGroup) (φ : Formula) :
    (Formula.every G φ).usesOnlyAgents S =
      (G.toList.all (fun a => S.elem a) && φ.usesOnlyAgents S) := rfl
@[simp] theorem Formula.usesOnlyAgents_field (S : List ℕ) (G : AgentGroup) (φ : Formula) :
    (Formula.field G φ).usesOnlyAgents S =
      (G.toList.all (fun a => S.elem a) && φ.usesOnlyAgents S) := rfl
@[simp] theorem Formula.usesOnlyAgents_univ (S : List ℕ) (φ : Formula) :
    (Formula.univ φ).usesOnlyAgents S = φ.usesOnlyAgents S := rfl
@[simp] theorem Formula.usesOnlyAgents_upskill (S : List ℕ) (T : List ℕ) (a : ℕ) (φ : Formula) :
    (Formula.upskill T a φ).usesOnlyAgents S = false := rfl
@[simp] theorem Formula.usesOnlyAgents_downskill (S : List ℕ) (T : List ℕ) (a : ℕ) (φ : Formula) :
    (Formula.downskill T a φ).usesOnlyAgents S = false := rfl
@[simp] theorem Formula.usesOnlyAgents_reskill (S : List ℕ) (T : List ℕ) (a : ℕ) (φ : Formula) :
    (Formula.reskill T a φ).usesOnlyAgents S = false := rfl
@[simp] theorem Formula.usesOnlyAgents_learn (S : List ℕ) (b a : ℕ) (φ : Formula) :
    (Formula.learn b a φ).usesOnlyAgents S = false := rfl
@[simp] theorem Formula.usesOnlyAgents_boxPlus (S : List ℕ) (a : ℕ) (φ : Formula) :
    (Formula.boxPlus a φ).usesOnlyAgents S = false := rfl
@[simp] theorem Formula.usesOnlyAgents_boxMinus (S : List ℕ) (a : ℕ) (φ : Formula) :
    (Formula.boxMinus a φ).usesOnlyAgents S = false := rfl
@[simp] theorem Formula.usesOnlyAgents_boxReskill (S : List ℕ) (a : ℕ) (φ : Formula) :
    (Formula.boxReskill a φ).usesOnlyAgents S = false := rfl

section KripkeModelsAPI

variable {W : Type} {M : KripkeModel W} {w : W}

theorem KripkeModels_atom (p : ℕ) : KripkeModels M w (.atom p) ↔ M.V w p := Iff.rfl
theorem KripkeModels_neg (φ : Formula) :
    KripkeModels M w (.neg φ) ↔ ¬ KripkeModels M w φ := Iff.rfl
theorem KripkeModels_imp (φ ψ : Formula) :
    KripkeModels M w (.imp φ ψ) ↔ (KripkeModels M w φ → KripkeModels M w ψ) := Iff.rfl
theorem KripkeModels_know (a : ℕ) (φ : Formula) :
    KripkeModels M w (.know a φ) ↔ ∀ u, M.R a w u → KripkeModels M u φ := Iff.rfl
theorem KripkeModels_common (G : AgentGroup) (φ : Formula) :
    KripkeModels M w (.common G φ) ↔ ∀ u, KripkeReach M G w u → KripkeModels M u φ := Iff.rfl
theorem KripkeModels_distrib (G : AgentGroup) (φ : Formula) :
    KripkeModels M w (.distrib G φ) ↔ ∀ u, (∀ a ∈ G.toList, M.R a w u) → KripkeModels M u φ :=
  Iff.rfl
theorem KripkeModels_every (G : AgentGroup) (φ : Formula) :
    KripkeModels M w (.every G φ) ↔ ∀ a ∈ G.toList, ∀ u, M.R a w u → KripkeModels M u φ := Iff.rfl
theorem KripkeModels_univ (φ : Formula) :
    KripkeModels M w (.univ φ) ↔ ∀ u, KripkeModels M u φ := Iff.rfl

end KripkeModelsAPI

end SatKripkeAPI

end Papers.arxiv_2504_01733
