module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Balakrishnan, Sheryl Paul, Simone
   Silvetti, Laura Nenzi, Jyotirmoy V. Deshmukh, "Monitoring Spatially Distributed
   Cyber-Physical Systems with Alternating Finite Automata", arXiv:2503.21906,
   https://arxiv.org/abs/2503.21906, DOI: https://doi.org/10.1145/3716863.3718033. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2503_21906.Algebra
public import Papers.arxiv_2503_21906.AutomataDefs
public import Papers.arxiv_2503_21906.Polynomials
public import Papers.arxiv_2503_21906.STREL
public import Papers.arxiv_2503_21906.SpatialModel

import Mathlib.Tactic.Ring

/-!
# Linear-Sized SpLTL-to-AFA and SpLTL-to-AWA Constructions

This module formalizes Section 3.2 (`main.tex:968-1094`, Theorem "Linear-sized SpLTL automata")
and Section 3.3 (`main.tex:1133-1244`) of `arXiv:2503.21906`:

- `SpLTLState φ L`: linear-sized state space `Q` of triples `(ψ, l, endAcc)` satisfying
  `|Q| ≤ 4 * |L| * |sub(φ)| ≤ 4 * |L| * |φ|` (`spLTLState_card_le`).
- `spLTLToAWA`: quantitative alternating weighted automaton over any `DeMorganAlgebra K`, with
  exact soundness `(spLTLToAWA distFn ν φ l₀).weight σ = φ.eval distFn ν σ l₀ 0` for all nonempty
  finite traces (`spLTLToAWA_weight_eq_eval`).
- `spLTLToAFA`: Boolean alternating finite automaton with **Theorem (Linear-sized SpLTL automata,
  `main.tex:1068-1074`)** proved in `spLTLToAFA_linear_and_sound`.
- **Counterexample to the paper's literal infinite-word `F = { q_{¬(α U γ)} }` construction on
  finite traces** (`literal_afa_next_neg_counterexample`), proving that on any 1-step trace `[S₀]`
  the literal transition maps both `¬(○ μ)` and `○(¬μ)` to the identical state `q_{¬μ}` and
  rejects both `○ μ` and `¬(○ μ)`.
-/

public section

namespace Papers.arxiv_2503_21906

/-! ### Linear-Sized SpLTL-to-AWA and SpLTL-to-AFA Constructions -/

/-- Automaton state space `Q` for an SpLTL formula `φ` over finite location universe `L`:
triples `(ψ, l, endAcc)` where `ψ ∈ φ.toNNF.subformulas`, `l ∈ L`, and `endAcc : Bool` records
whether the state accepts if the finite trace terminates immediately (distinguishing strong next
`○` / `Until` with `endAcc = false` from weak next `○̃` / `Release` with `endAcc = true`). -/
abbrev SpLTLState {A F D : Type*} (φ : SpLTLFormula A F D) (L : Type*) :=
  { ψ : NNFSpLTL A F D // ψ ∈ φ.toNNF.subformulas } × L × Bool

/-- Exact linear state-space cardinality bound: `|Q| ≤ 4 * |L| * |sub(φ)| ≤ 4 * |L| * |φ|`
(`O(|L| · |φ|)`, matching Theorem "Linear-sized SpLTL automata", `main.tex:1068-1074`). -/
theorem spLTLState_card_le {A F D L : Type*} [Fintype L] (φ : SpLTLFormula A F D) :
    Fintype.card (SpLTLState φ L) ≤ 4 * Fintype.card L * φ.subformulas.card ∧
    Fintype.card (SpLTLState φ L) ≤ 4 * Fintype.card L * φ.size := by
  have hcard : Fintype.card (SpLTLState φ L) =
      φ.toNNF.subformulas.card * Fintype.card L * 2 := by
    simp only [SpLTLState, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    ring
  have hnnf := φ.subformulas_toNNF_card_le
  have hsize := φ.subformulas_card_le_size
  rw [hcard]
  constructor
  · calc φ.toNNF.subformulas.card * Fintype.card L * 2
        ≤ (2 * φ.subformulas.card) * Fintype.card L * 2 := by gcongr
      _ = 4 * Fintype.card L * φ.subformulas.card := by ring
  · calc φ.toNNF.subformulas.card * Fintype.card L * 2
        ≤ (2 * φ.subformulas.card) * Fintype.card L * 2 := by gcongr
      _ ≤ (2 * φ.size) * Fintype.card L * 2 := by gcongr
      _ = 4 * Fintype.card L * φ.size := by ring

/-- Recursive polynomial transition function `Δ(q_ψ^l, S) ∈ K[Q]` on NNF subformulas of `φ`
(`main.tex:1196-1226`). -/
noncomputable def nnfDeltaPoly {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] [DeMorganAlgebra K]
    (distFn : F → W → D) (ν : Labeling L W A K) (φ : SpLTLFormula A F D)
    (S : SpatialModel L W) :
    (ψ : NNFSpLTL A F D) → ψ ∈ φ.toNNF.subformulas → L →
      MultilinearPoly K (SpLTLState φ L)
  | .top, _, _ => MultilinearPoly.top
  | .bot, _, _ => MultilinearPoly.bot
  | .lit pos μ, _, l =>
    MultilinearPoly.const (if pos then ν S l μ else DeMorganAlgebra.dmNeg (ν S l μ))
  | .and ψ₁ ψ₂, hψ, l =>
    (nnfDeltaPoly distFn ν φ S ψ₁ (NNFSpLTL.mem_subformulas_of_and hψ).1 l).mul
      (nnfDeltaPoly distFn ν φ S ψ₂ (NNFSpLTL.mem_subformulas_of_and hψ).2 l)
  | .or ψ₁ ψ₂, hψ, l =>
    (nnfDeltaPoly distFn ν φ S ψ₁ (NNFSpLTL.mem_subformulas_of_or hψ).1 l).add
      (nnfDeltaPoly distFn ν φ S ψ₂ (NNFSpLTL.mem_subformulas_of_or hψ).2 l)
  | .next ψ, hψ, l =>
    MultilinearPoly.var (⟨ψ, NNFSpLTL.mem_subformulas_of_next hψ⟩, l, false)
  | .weakNext ψ, hψ, l =>
    MultilinearPoly.var (⟨ψ, NNFSpLTL.mem_subformulas_of_weakNext hψ⟩, l, true)
  | .tUntil ψ₁ ψ₂, hψ, l =>
    (nnfDeltaPoly distFn ν φ S ψ₂ (NNFSpLTL.mem_subformulas_of_tUntil hψ).2 l).add
      ((nnfDeltaPoly distFn ν φ S ψ₁ (NNFSpLTL.mem_subformulas_of_tUntil hψ).1 l).mul
        (MultilinearPoly.var (⟨.tUntil ψ₁ ψ₂, hψ⟩, l, false)))
  | .release ψ₁ ψ₂, hψ, l =>
    (nnfDeltaPoly distFn ν φ S ψ₂ (NNFSpLTL.mem_subformulas_of_release hψ).2 l).mul
      ((nnfDeltaPoly distFn ν φ S ψ₁ (NNFSpLTL.mem_subformulas_of_release hψ).1 l).add
        (MultilinearPoly.var (⟨.release ψ₁ ψ₂, hψ⟩, l, true)))
  | .reach d₁ d₂ f ψ₁ ψ₂, hψ, l =>
    MultilinearPoly.finsetSup (routesFrom S l) fun τ ↦
      MultilinearPoly.finsetSup (Finset.univ : Finset (Fin τ.nodes.length)) fun i ↦
        if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
            τ.prefixDistance (distFn f) i.val ≤ d₂ then
          (nnfDeltaPoly distFn ν φ S ψ₂ (NNFSpLTL.mem_subformulas_of_reach hψ).2 τ.nodes[i]).mul
            (MultilinearPoly.finsetInf
              (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val)
              fun j ↦
                nnfDeltaPoly distFn ν φ S ψ₁ (NNFSpLTL.mem_subformulas_of_reach hψ).1 τ.nodes[j])
        else MultilinearPoly.bot
  | .dualReach d₁ d₂ f ψ₁ ψ₂, hψ, l =>
    MultilinearPoly.finsetInf (routesFrom S l) fun τ ↦
      MultilinearPoly.finsetInf (Finset.univ : Finset (Fin τ.nodes.length)) fun i ↦
        if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
            τ.prefixDistance (distFn f) i.val ≤ d₂ then
          (nnfDeltaPoly distFn ν φ S ψ₂
              (NNFSpLTL.mem_subformulas_of_dualReach hψ).2 τ.nodes[i]).add
            (MultilinearPoly.finsetSup
              (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val)
              fun j ↦
                nnfDeltaPoly distFn ν φ S ψ₁
                  (NNFSpLTL.mem_subformulas_of_dualReach hψ).1 τ.nodes[j])
        else MultilinearPoly.top
  | .escape d₁ d₂ f ψ, hψ, l =>
    MultilinearPoly.finsetSup (routesFrom S l) fun τ ↦
      MultilinearPoly.finsetSup (Finset.univ : Finset (Fin τ.nodes.length)) fun j ↦
        if d₁ ≤ S.shortestDistance (distFn f) l τ.nodes[j] ∧
            S.shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
          MultilinearPoly.finsetInf
            (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val)
            fun i ↦
              nnfDeltaPoly distFn ν φ S ψ (NNFSpLTL.mem_subformulas_of_escape hψ) τ.nodes[i]
        else MultilinearPoly.bot
  | .dualEscape d₁ d₂ f ψ, hψ, l =>
    MultilinearPoly.finsetInf (routesFrom S l) fun τ ↦
      MultilinearPoly.finsetInf (Finset.univ : Finset (Fin τ.nodes.length)) fun j ↦
        if d₁ ≤ S.shortestDistance (distFn f) l τ.nodes[j] ∧
            S.shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
          MultilinearPoly.finsetSup
            (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val)
            fun i ↦
              nnfDeltaPoly distFn ν φ S ψ (NNFSpLTL.mem_subformulas_of_dualEscape hψ) τ.nodes[i]
        else MultilinearPoly.top

/-- Alternating weighted automaton `A_φ^{l₀}` associated with an SpLTL specification `φ`,
labeling `ν`, and ego location `l₀` over any `DeMorganAlgebra K` (`main.tex:1133-1226`). -/
noncomputable def spLTLToAWA {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] [DeMorganAlgebra K]
    (distFn : F → W → D) (ν : Labeling L W A K) (φ : SpLTLFormula A F D) (l₀ : L) :
    AlternatingWeightedAutomaton K (SpatialModel L W) (SpLTLState φ L) where
  delta q S := nnfDeltaPoly distFn ν φ S q.1.1 q.1.2 q.2.1
  init := MultilinearPoly.var (⟨φ.toNNF, NNFSpLTL.self_mem_subformulas _⟩, l₀, false)
  term q := if q.2.2 then ⊤ else ⊥

/-- Terminal weight of `spLTLToAWA` is `⊤` when `q.2.2 = true` and `⊥` otherwise. -/
@[simp] theorem spLTLToAWA_term {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] [DeMorganAlgebra K]
    (distFn : F → W → D) (ν : Labeling L W A K) (φ : SpLTLFormula A F D) (l₀ : L)
    (q : SpLTLState φ L) :
    (spLTLToAWA distFn ν φ l₀).term q = if q.2.2 then ⊤ else ⊥ := by
  unfold spLTLToAWA; rfl

/-- One-step evaluation invariant for `nnfDeltaPoly`: given any suffix valuation `v` matching
`eval` on `σ'` (or terminal weights when `σ' = []`), evaluating `nnfDeltaPoly` at `v` recovers
`ψ.eval` on `S :: σ'` at time `0`. -/
private theorem eval_nnfDeltaPoly_cons {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] [DeMorganAlgebra K]
    (distFn : F → W → D) (ν : Labeling L W A K) (φ : SpLTLFormula A F D)
    (S : SpatialModel L W) (σ' : Trace L W) (v : SpLTLState φ L → K)
    (hv : ∀ (ψ : NNFSpLTL A F D) (hψ : ψ ∈ φ.toNNF.subformulas) (l : L) (b : Bool),
      v (⟨ψ, hψ⟩, l, b) = if σ' = [] then (if b then ⊤ else ⊥) else ψ.eval distFn ν σ' l 0) :
    ∀ (ψ : NNFSpLTL A F D) (hψ : ψ ∈ φ.toNNF.subformulas) (l : L),
      (nnfDeltaPoly distFn ν φ S ψ hψ l).eval v = ψ.eval distFn ν (S :: σ') l 0 := by
  intro ψ
  induction ψ with
  | top => intro _ _; simp [nnfDeltaPoly]
  | bot => intro _ _; simp [nnfDeltaPoly]
  | lit pos μ => intro _ _; cases pos <;> simp [nnfDeltaPoly]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    simp only [nnfDeltaPoly, MultilinearPoly.eval_mul, NNFSpLTL.eval_and, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    simp only [nnfDeltaPoly, MultilinearPoly.eval_add, NNFSpLTL.eval_or, ih₁, ih₂]
  | next ψ _ =>
    intro hψ l
    simp only [nnfDeltaPoly, MultilinearPoly.eval_var, hv, NNFSpLTL.eval_next]
    cases σ' with
    | nil => simp
    | cons S' σ'' =>
      simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons, Nat.add_lt_add_iff_right,
        Nat.zero_lt_succ]
      exact (NNFSpLTL.eval_cons_succ distFn ν S (S' :: σ'') ψ l 0).symm
  | weakNext ψ _ =>
    intro hψ l
    simp only [nnfDeltaPoly, MultilinearPoly.eval_var, hv, NNFSpLTL.eval_weakNext]
    cases σ' with
    | nil => simp
    | cons S' σ'' =>
      simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons, Nat.add_lt_add_iff_right,
        Nat.zero_lt_succ]
      exact (NNFSpLTL.eval_cons_succ distFn ν S (S' :: σ'') ψ l 0).symm
  | tUntil ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    rw [NNFSpLTL.eval_tUntil_cons]
    simp only [nnfDeltaPoly, MultilinearPoly.eval_add, MultilinearPoly.eval_mul,
      MultilinearPoly.eval_var, ih₁, ih₂, hv, Bool.false_eq_true, ↓reduceIte]
  | release ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    rw [NNFSpLTL.eval_release_cons]
    simp only [nnfDeltaPoly, MultilinearPoly.eval_mul, MultilinearPoly.eval_add,
      MultilinearPoly.eval_var, ih₁, ih₂, hv, ↓reduceIte]
  | reach d₁ d₂ f ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    simp only [nnfDeltaPoly, MultilinearPoly.eval_finsetSup, NNFSpLTL.eval_reach,
      List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    refine Finset.sup_congr rfl fun τ _ ↦ Finset.sup_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp only [MultilinearPoly.eval_mul, MultilinearPoly.eval_finsetInf, ih₁, ih₂]
    · simp
  | dualReach d₁ d₂ f ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    simp only [nnfDeltaPoly, MultilinearPoly.eval_finsetInf, NNFSpLTL.eval_dualReach,
      List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    refine Finset.inf_congr rfl fun τ _ ↦ Finset.inf_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp only [MultilinearPoly.eval_add, MultilinearPoly.eval_finsetSup, ih₁, ih₂]
    · simp
  | escape d₁ d₂ f ψ ih =>
    intro hψ l
    simp only [nnfDeltaPoly, MultilinearPoly.eval_finsetSup, NNFSpLTL.eval_escape,
      List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    refine Finset.sup_congr rfl fun τ _ ↦ Finset.sup_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [MultilinearPoly.eval_finsetInf, ih]
    · simp
  | dualEscape d₁ d₂ f ψ ih =>
    intro hψ l
    simp only [nnfDeltaPoly, MultilinearPoly.eval_finsetInf, NNFSpLTL.eval_dualEscape,
      List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    refine Finset.inf_congr rfl fun τ _ ↦ Finset.inf_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [MultilinearPoly.eval_finsetSup, ih]
    · simp

/-- Key inductive invariant: on every nonempty trace `S :: σ'`, evaluating `(spLTLToAWA ...)` from
any state `(⟨ψ, hψ⟩, l, b)` recovers `ψ.eval distFn ν (S :: σ') l 0` identically. -/
theorem spLTLToAWA_evalState_cons {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] [DeMorganAlgebra K]
    (distFn : F → W → D) (ν : Labeling L W A K) (φ : SpLTLFormula A F D) (l₀ : L) :
    ∀ (σ' : Trace L W) (S : SpatialModel L W) (ψ : NNFSpLTL A F D)
      (hψ : ψ ∈ φ.toNNF.subformulas) (l : L) (b : Bool),
      (spLTLToAWA distFn ν φ l₀).evalState (⟨ψ, hψ⟩, l, b) (S :: σ') =
        ψ.eval distFn ν (S :: σ') l 0 := by
  intro σ'
  induction σ' with
  | nil =>
    intro S ψ hψ l b
    rw [AlternatingWeightedAutomaton.evalState_cons]
    refine eval_nnfDeltaPoly_cons distFn ν φ S [] _ ?_ ψ hψ l
    intro ψ' hψ' l' b'
    simp [spLTLToAWA]
  | cons S' σ'' ihσ =>
    intro S ψ hψ l b
    rw [AlternatingWeightedAutomaton.evalState_cons]
    refine eval_nnfDeltaPoly_cons distFn ν φ S (S' :: σ'') _ ?_ ψ hψ l
    intro ψ' hψ' l' b'
    simp only [List.cons_ne_nil, ↓reduceIte]
    exact ihσ S' ψ' hψ' l' b'

/-- **Quantitative AWA Soundness Theorem (Section 3.3 / Section 4, `main.tex:1271-1275`)**:
For every De Morgan algebra `K` (including `Bool` and `EReal`), every SpLTL specification `φ`,
every ego location `l₀`, and every nonempty trace `σ`, the weight of `σ` under
`spLTLToAWA distFn ν φ l₀` equals `ρ_{l₀}(σ, φ, 0)` identically. -/
theorem spLTLToAWA_weight_eq_eval {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] [DeMorganAlgebra K]
    (distFn : F → W → D) (ν : Labeling L W A K) (φ : SpLTLFormula A F D) (l₀ : L)
    (σ : Trace L W) (hσ : σ ≠ []) :
    (spLTLToAWA distFn ν φ l₀).weight σ = φ.eval distFn ν σ l₀ 0 := by
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons S σ' =>
    rw [AlternatingWeightedAutomaton.weight_eq_eval_evalState]
    have hinit : (spLTLToAWA distFn ν φ l₀).init =
        MultilinearPoly.var (⟨φ.toNNF, NNFSpLTL.self_mem_subformulas _⟩, l₀, false) := rfl
    rw [hinit, MultilinearPoly.eval_var,
      spLTLToAWA_evalState_cons distFn ν φ l₀ σ' S φ.toNNF (NNFSpLTL.self_mem_subformulas _)
        l₀ false]
    exact SpLTLFormula.eval_toNNF distFn ν (S :: σ') φ l₀ 0 (by simp)

/-! ### Boolean AFA Construction and Theorem "Linear-sized SpLTL automata" (`main.tex:1068-1074`) -/

/-- Recursive positive-Boolean transition function `Δ(q_ψ^l, S) ∈ B[Q]` for the Boolean AFA. -/
noncomputable def nnfDeltaForm {L W A F D : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D]
    (distFn : F → W → D) (ν : Labeling L W A Bool) (φ : SpLTLFormula A F D)
    (S : SpatialModel L W) :
    (ψ : NNFSpLTL A F D) → ψ ∈ φ.toNNF.subformulas → L →
      PosBoolForm (SpLTLState φ L)
  | .top, _, _ => .top
  | .bot, _, _ => .bot
  | .lit pos μ, _, l => if (if pos then ν S l μ else !(ν S l μ)) then .top else .bot
  | .and ψ₁ ψ₂, hψ, l =>
    .and (nnfDeltaForm distFn ν φ S ψ₁ (NNFSpLTL.mem_subformulas_of_and hψ).1 l)
      (nnfDeltaForm distFn ν φ S ψ₂ (NNFSpLTL.mem_subformulas_of_and hψ).2 l)
  | .or ψ₁ ψ₂, hψ, l =>
    .or (nnfDeltaForm distFn ν φ S ψ₁ (NNFSpLTL.mem_subformulas_of_or hψ).1 l)
      (nnfDeltaForm distFn ν φ S ψ₂ (NNFSpLTL.mem_subformulas_of_or hψ).2 l)
  | .next ψ, hψ, l =>
    .var (⟨ψ, NNFSpLTL.mem_subformulas_of_next hψ⟩, l, false)
  | .weakNext ψ, hψ, l =>
    .var (⟨ψ, NNFSpLTL.mem_subformulas_of_weakNext hψ⟩, l, true)
  | .tUntil ψ₁ ψ₂, hψ, l =>
    .or (nnfDeltaForm distFn ν φ S ψ₂ (NNFSpLTL.mem_subformulas_of_tUntil hψ).2 l)
      (.and (nnfDeltaForm distFn ν φ S ψ₁ (NNFSpLTL.mem_subformulas_of_tUntil hψ).1 l)
        (.var (⟨.tUntil ψ₁ ψ₂, hψ⟩, l, false)))
  | .release ψ₁ ψ₂, hψ, l =>
    .and (nnfDeltaForm distFn ν φ S ψ₂ (NNFSpLTL.mem_subformulas_of_release hψ).2 l)
      (.or (nnfDeltaForm distFn ν φ S ψ₁ (NNFSpLTL.mem_subformulas_of_release hψ).1 l)
        (.var (⟨.release ψ₁ ψ₂, hψ⟩, l, true)))
  | .reach d₁ d₂ f ψ₁ ψ₂, hψ, l =>
    PosBoolForm.finsetOr (routesFrom S l) fun τ ↦
      PosBoolForm.finsetOr (Finset.univ : Finset (Fin τ.nodes.length)) fun i ↦
        if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
            τ.prefixDistance (distFn f) i.val ≤ d₂ then
          .and (nnfDeltaForm distFn ν φ S ψ₂ (NNFSpLTL.mem_subformulas_of_reach hψ).2 τ.nodes[i])
            (PosBoolForm.finsetAnd
              (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val)
              fun j ↦
                nnfDeltaForm distFn ν φ S ψ₁ (NNFSpLTL.mem_subformulas_of_reach hψ).1 τ.nodes[j])
        else .bot
  | .dualReach d₁ d₂ f ψ₁ ψ₂, hψ, l =>
    PosBoolForm.finsetAnd (routesFrom S l) fun τ ↦
      PosBoolForm.finsetAnd (Finset.univ : Finset (Fin τ.nodes.length)) fun i ↦
        if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
            τ.prefixDistance (distFn f) i.val ≤ d₂ then
          .or (nnfDeltaForm distFn ν φ S ψ₂
              (NNFSpLTL.mem_subformulas_of_dualReach hψ).2 τ.nodes[i])
            (PosBoolForm.finsetOr
              (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val)
              fun j ↦
                nnfDeltaForm distFn ν φ S ψ₁
                  (NNFSpLTL.mem_subformulas_of_dualReach hψ).1 τ.nodes[j])
        else .top
  | .escape d₁ d₂ f ψ, hψ, l =>
    PosBoolForm.finsetOr (routesFrom S l) fun τ ↦
      PosBoolForm.finsetOr (Finset.univ : Finset (Fin τ.nodes.length)) fun j ↦
        if d₁ ≤ S.shortestDistance (distFn f) l τ.nodes[j] ∧
            S.shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
          PosBoolForm.finsetAnd
            (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val)
            fun i ↦
              nnfDeltaForm distFn ν φ S ψ (NNFSpLTL.mem_subformulas_of_escape hψ) τ.nodes[i]
        else .bot
  | .dualEscape d₁ d₂ f ψ, hψ, l =>
    PosBoolForm.finsetAnd (routesFrom S l) fun τ ↦
      PosBoolForm.finsetAnd (Finset.univ : Finset (Fin τ.nodes.length)) fun j ↦
        if d₁ ≤ S.shortestDistance (distFn f) l τ.nodes[j] ∧
            S.shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
          PosBoolForm.finsetOr
            (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val)
            fun i ↦
              nnfDeltaForm distFn ν φ S ψ (NNFSpLTL.mem_subformulas_of_dualEscape hψ) τ.nodes[i]
        else .top

/-- Boolean alternating finite automaton constructed from an SpLTL formula `φ` and ego location
`l₀` (`main.tex:978-1074`). -/
noncomputable def spLTLToAFA {L W A F D : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] (distFn : F → W → D)
    (ν : Labeling L W A Bool) (φ : SpLTLFormula A F D) (l₀ : L) :
    AlternatingAutomaton (SpatialModel L W) (SpLTLState φ L) where
  start := (⟨φ.toNNF, NNFSpLTL.self_mem_subformulas _⟩, l₀, false)
  delta q S := nnfDeltaForm distFn ν φ S q.1.1 q.1.2 q.2.1
  accept := { q | q.2.2 = true }

private theorem eval_nnfDeltaForm_eq_eval_nnfDeltaPoly {L W A F D : Type*} [Fintype L]
    [DecidableEq L] [DecidableEq A] [DecidableEq F] [DistanceDomain D]
    (distFn : F → W → D) (ν : Labeling L W A Bool)
    (φ : SpLTLFormula A F D) (S : SpatialModel L W) (v : SpLTLState φ L → Bool) :
    ∀ (ψ : NNFSpLTL A F D) (hψ : ψ ∈ φ.toNNF.subformulas) (l : L),
      (nnfDeltaForm distFn ν φ S ψ hψ l).eval v =
        (nnfDeltaPoly distFn ν φ S ψ hψ l).eval v := by
  intro ψ
  induction ψ with
  | top => intro _ _; simp [nnfDeltaForm, nnfDeltaPoly]
  | bot => intro _ _; simp [nnfDeltaForm, nnfDeltaPoly]
  | lit pos μ =>
    intro _ l
    simp only [nnfDeltaForm, nnfDeltaPoly, MultilinearPoly.eval_const]
    cases pos <;> cases h : ν S l μ <;> simp
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    simp only [nnfDeltaForm, nnfDeltaPoly, PosBoolForm.eval_and, MultilinearPoly.eval_mul,
      ih₁, ih₂]
    cases (nnfDeltaPoly distFn ν φ S ψ₁ _ l).eval v <;>
      cases (nnfDeltaPoly distFn ν φ S ψ₂ _ l).eval v <;> rfl
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    simp only [nnfDeltaForm, nnfDeltaPoly, PosBoolForm.eval_or, MultilinearPoly.eval_add,
      ih₁, ih₂]
    cases (nnfDeltaPoly distFn ν φ S ψ₁ _ l).eval v <;>
      cases (nnfDeltaPoly distFn ν φ S ψ₂ _ l).eval v <;> rfl
  | next ψ _ => intro _ _; simp [nnfDeltaForm, nnfDeltaPoly]
  | weakNext ψ _ => intro _ _; simp [nnfDeltaForm, nnfDeltaPoly]
  | tUntil ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    simp only [nnfDeltaForm, nnfDeltaPoly, PosBoolForm.eval_or, PosBoolForm.eval_and,
      PosBoolForm.eval_var, MultilinearPoly.eval_add, MultilinearPoly.eval_mul,
      MultilinearPoly.eval_var, ih₁, ih₂]
    cases (nnfDeltaPoly distFn ν φ S ψ₂ _ l).eval v <;>
      cases (nnfDeltaPoly distFn ν φ S ψ₁ _ l).eval v <;>
      cases v (⟨.tUntil ψ₁ ψ₂, hψ⟩, l, false) <;> rfl
  | release ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    simp only [nnfDeltaForm, nnfDeltaPoly, PosBoolForm.eval_and, PosBoolForm.eval_or,
      PosBoolForm.eval_var, MultilinearPoly.eval_mul, MultilinearPoly.eval_add,
      MultilinearPoly.eval_var, ih₁, ih₂]
    cases (nnfDeltaPoly distFn ν φ S ψ₂ _ l).eval v <;>
      cases (nnfDeltaPoly distFn ν φ S ψ₁ _ l).eval v <;>
      cases v (⟨.release ψ₁ ψ₂, hψ⟩, l, true) <;> rfl
  | reach d₁ d₂ f ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    simp only [nnfDeltaForm, nnfDeltaPoly, PosBoolForm.eval_finsetOr,
      MultilinearPoly.eval_finsetSup]
    refine Finset.sup_congr rfl fun τ _ ↦ Finset.sup_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp only [PosBoolForm.eval_and, PosBoolForm.eval_finsetAnd, MultilinearPoly.eval_mul,
        MultilinearPoly.eval_finsetInf, ih₁, ih₂]
      cases (nnfDeltaPoly distFn ν φ S ψ₂ _ τ.nodes[i]).eval v <;>
        cases ((Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
          (nnfDeltaPoly distFn ν φ S ψ₁ _ τ.nodes[j]).eval v) <;> rfl
    · simp
  | dualReach d₁ d₂ f ψ₁ ψ₂ ih₁ ih₂ =>
    intro hψ l
    simp only [nnfDeltaForm, nnfDeltaPoly, PosBoolForm.eval_finsetAnd,
      MultilinearPoly.eval_finsetInf]
    refine Finset.inf_congr rfl fun τ _ ↦ Finset.inf_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp only [PosBoolForm.eval_or, PosBoolForm.eval_finsetOr, MultilinearPoly.eval_add,
        MultilinearPoly.eval_finsetSup, ih₁, ih₂]
      cases (nnfDeltaPoly distFn ν φ S ψ₂ _ τ.nodes[i]).eval v <;>
        cases ((Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).sup fun j ↦
          (nnfDeltaPoly distFn ν φ S ψ₁ _ τ.nodes[j]).eval v) <;> rfl
    · simp
  | escape d₁ d₂ f ψ ih =>
    intro hψ l
    simp only [nnfDeltaForm, nnfDeltaPoly, PosBoolForm.eval_finsetOr,
      MultilinearPoly.eval_finsetSup]
    refine Finset.sup_congr rfl fun τ _ ↦ Finset.sup_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [PosBoolForm.eval_finsetAnd, MultilinearPoly.eval_finsetInf, ih]
    · simp
  | dualEscape d₁ d₂ f ψ ih =>
    intro hψ l
    simp only [nnfDeltaForm, nnfDeltaPoly, PosBoolForm.eval_finsetAnd,
      MultilinearPoly.eval_finsetInf]
    refine Finset.inf_congr rfl fun τ _ ↦ Finset.inf_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [PosBoolForm.eval_finsetOr, MultilinearPoly.eval_finsetSup, ih]
    · simp

/-- **Theorem (Linear-sized SpLTL automata, `main.tex:1068-1074`)**:
Given an SpLTL formula `φ` and finite location universe `L`, `spLTLToAFA distFn ν φ l₀` is an
alternating finite automaton with `|Q| ≤ 4 * |L| * |sub(φ)| ≤ 4 * |L| * |φ|` (`O(|L| · |φ|)`)
whose accepted language over nonempty finite traces is exactly the set of traces satisfying `φ` at
ego location `l₀`. -/
theorem spLTLToAFA_linear_and_sound {L W A F D : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] (distFn : F → W → D)
    (ν : Labeling L W A Bool) (φ : SpLTLFormula A F D) (l₀ : L) :
    Fintype.card (SpLTLState φ L) ≤ 4 * Fintype.card L * φ.size ∧
    ∀ σ : Trace L W, σ ≠ [] →
      (σ ∈ Cslib.Automata.Acceptor.language (spLTLToAFA distFn ν φ l₀) ↔
        φ.Satisfies distFn ν l₀ σ) := by
  refine ⟨(spLTLState_card_le φ).2, ?_⟩
  intro σ hσ
  rw [AlternatingAutomaton.mem_language_iff]
  rw [AlternatingAutomaton.acceptingRun_iff_evalRun _ (fun q ↦ q.2.2) (fun _ ↦ Iff.rfl)]
  have heq : ∀ (w : List (SpatialModel L W)) (q : SpLTLState φ L),
      (spLTLToAFA distFn ν φ l₀).evalRun (fun r ↦ r.2.2) q w =
        (spLTLToAWA distFn ν φ l₀).evalState q w := by
    intro w
    induction w with
    | nil =>
      intro q
      simp only [AlternatingAutomaton.evalRun_nil, AlternatingWeightedAutomaton.evalState_nil,
        spLTLToAWA]
      cases q.2.2 <;> rfl
    | cons S w ih =>
      intro q
      rw [AlternatingAutomaton.evalRun_cons, AlternatingWeightedAutomaton.evalState_cons]
      have hfun : (fun q' ↦ (spLTLToAFA distFn ν φ l₀).evalRun (fun r ↦ r.2.2) q' w) =
          (fun q' ↦ (spLTLToAWA distFn ν φ l₀).evalState q' w) := funext ih
      rw [hfun]
      exact eval_nnfDeltaForm_eq_eval_nnfDeltaPoly distFn ν φ S _ q.1.1 q.1.2 q.2.1
  have hwt := spLTLToAWA_weight_eq_eval distFn ν φ l₀ σ hσ
  rw [AlternatingWeightedAutomaton.weight_eq_eval_evalState] at hwt
  have hinit : (spLTLToAWA distFn ν φ l₀).init =
      MultilinearPoly.var (spLTLToAFA distFn ν φ l₀).start := rfl
  rw [hinit, MultilinearPoly.eval_var] at hwt
  rw [heq σ (spLTLToAFA distFn ν φ l₀).start, hwt, SpLTLFormula.satisfies_iff]

/-! ### Counterexample to Literal Infinite-Word `F` Construction (`main.tex:989-1036`) -/

/-- Literal state dualization from `main.tex:1008-1018`: flips `top`/`bot`, swaps `and`/`or`, and
maps `q_ψ` to `q_{¬ψ}`. -/
def literalDual {A F D L : Type*} :
    PosBoolForm (SpLTLFormula A F D × L) → PosBoolForm (SpLTLFormula A F D × L)
  | .top => .bot
  | .bot => .top
  | .var (ψ, l) => .var (.neg ψ, l)
  | .and θ₁ θ₂ => .or (literalDual θ₁) (literalDual θ₂)
  | .or θ₁ θ₂ => .and (literalDual θ₁) (literalDual θ₂)

/-- Literal transition relation from `main.tex:1026-1039` on Boolean/next/until formulas. -/
def literalDelta {L W A F D : Type*} (ν : Labeling L W A Bool) :
    SpLTLFormula A F D × L → SpatialModel L W → PosBoolForm (SpLTLFormula A F D × L)
  | (.top, _), _ => .top
  | (.bot, _), _ => .bot
  | (.atom μ, l), S => if ν S l μ then .top else .bot
  | (.neg φ, l), S => literalDual (literalDelta ν (φ, l) S)
  | (.and φ₁ φ₂, l), S => .and (literalDelta ν (φ₁, l) S) (literalDelta ν (φ₂, l) S)
  | (.or φ₁ φ₂, l), S => .or (literalDelta ν (φ₁, l) S) (literalDelta ν (φ₂, l) S)
  | (.next φ, l), _ => .var (φ, l)
  | (.tUntil φ₁ φ₂, l), S =>
    .or (literalDelta ν (φ₂, l) S)
      (.and (literalDelta ν (φ₁, l) S) (.var (.tUntil φ₁ φ₂, l)))
  | (.reach _ _ _ _ _, _), _ => .bot
  | (.escape _ _ _ _, _), _ => .bot

/-- Literal accepting state set `F` from `main.tex:989-993`: states representing formulas of the
form `¬(φ U ψ)`. -/
def literalAccept {A F D L : Type*} : Set (SpLTLFormula A F D × L) :=
  { q | ∃ φ₁ φ₂, q.1 = .neg (.tUntil φ₁ φ₂) }

/-- **Counterexample to the paper's literal Vardi-style AFA construction on finite traces
(`main.tex:989-1036`)**:
On any 1-step trace `[S₀]` and atomic predicate `μ`:
1. The literal transition maps `¬(○ μ)` and `○(¬μ)` to the **exact same state** `(¬μ, l)`:
   `literalDelta ν (¬(○ μ), l) S₀ = .var (¬μ, l) = literalDelta ν (○(¬μ), l) S₀`, so *no* choice
   of accepting state set `F` can distinguish `¬(○ μ)` from `○(¬μ)` on `[S₀]`.
2. Under the paper's accepting set `F = { q_{¬(α U γ)} }`, the literal automaton rejects *both*
   `○ μ` and `¬(○ μ)` on `[S₀]`, whereas under finite-trace semantics `¬(○ μ)` is satisfied
   (`true`) on `[S₀]`. -/
theorem literal_afa_next_neg_counterexample :
    let S₀ : SpatialModel Unit Unit := ⟨fun _ _ ↦ none⟩
    let ν : Labeling Unit Unit Unit Bool := fun _ _ _ ↦ true
    let φ₁ : SpLTLFormula Unit Unit ENat := .next (.atom ())
    let φ₂ : SpLTLFormula Unit Unit ENat := .neg (.next (.atom ()))
    let φ₃ : SpLTLFormula Unit Unit ENat := .next (.neg (.atom ()))
    literalDelta ν (φ₂, ()) S₀ = PosBoolForm.var (.neg (.atom ()), ()) ∧
    literalDelta ν (φ₃, ()) S₀ = PosBoolForm.var (.neg (.atom ()), ()) ∧
    (¬ (AlternatingAutomaton.mk (φ₁, ()) (literalDelta ν) literalAccept).AcceptingRun
      (φ₁, ()) [S₀]) ∧
    (¬ (AlternatingAutomaton.mk (φ₂, ()) (literalDelta ν) literalAccept).AcceptingRun
      (φ₂, ()) [S₀]) ∧
    φ₂.Satisfies (fun _ _ ↦ (1 : ENat)) ν () [S₀] ∧
    ¬ φ₃.Satisfies (fun _ _ ↦ (1 : ENat)) ν () [S₀] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [literalDelta, literalDual]
  · simp [literalDelta]
  · intro h
    simp only [AlternatingAutomaton.acceptingRun_cons, AlternatingAutomaton.acceptingRun_nil,
      literalDelta, PosBoolForm.holds_var, literalAccept, Set.mem_ofPred_eq] at h
    rcases h with ⟨_, _, hcontra⟩
    cases hcontra
  · intro h
    simp only [AlternatingAutomaton.acceptingRun_cons, AlternatingAutomaton.acceptingRun_nil,
      literalDelta, literalDual, PosBoolForm.holds_var, literalAccept, Set.mem_ofPred_eq] at h
    rcases h with ⟨_, _, hcontra⟩
    cases hcontra
  · rw [SpLTLFormula.satisfies_iff]; simp
  · rw [SpLTLFormula.satisfies_iff]; simp

end Papers.arxiv_2503_21906

end
