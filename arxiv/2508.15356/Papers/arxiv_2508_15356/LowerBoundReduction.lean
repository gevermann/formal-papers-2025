module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.ComplexityInstances
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Logics.Propositional.CNF.Compact
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic

/-!
# Polynomial-Time SAT Reduction Construction for Appendix C

This module constructs the polynomial-time Karp reduction `satGameInstance : CNF ℕ → GameInstance`
of **Appendix C (`main.tex:1328-1396`)** and establishes its well-formedness and vertex API:

* `Norm3CNF`, `norm3CNF`: polynomial-time normalization of any `φ : CNF ℕ` into an equisatisfiable
  exact 3-CNF with `m ≥ 8` clauses and unary-indexed variables `< numVars`.
* `satGameOfNorm`, `satGameInstance`, `computableInPolyTime_satGameInstance`: polynomial-time
  construction of the `(k + 1)`-player stochastic graph game `𝒢^φ`.
* `satGameOfNorm_wellFormed` and vertex lookup lemmas (`satGame_clV_owner`, `satGame_clV_edges`,
  `satGame_litV_info`, `satGame_sV_info`, `satGame_terminal_iff`, `satGame_terminal_payoff`).
-/

public section

namespace Papers.arxiv_2508_15356

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Normalized exact 3-CNF formulas -/

/-- A literal `(var, polarity)` with unary-bounded variable index. -/
abbrev Lit3 := ℕ × Bool

/-- An exact 3-literal clause `(l₀, (l₁, l₂))`. -/
abbrev Clause3 := Lit3 × (Lit3 × Lit3)

/-- Access the `r`-th literal (`r ∈ {0, 1, 2}`) of a `Clause3`. -/
@[expose] def Clause3.litAt (c : Clause3) (r : ℕ) : Lit3 :=
  if r = 0 then c.1 else if r = 1 then c.2.1 else c.2.2

theorem Clause3.litAt_zero (c : Clause3) : c.litAt 0 = c.1 := rfl
theorem Clause3.litAt_one (c : Clause3) : c.litAt 1 = c.2.1 := rfl
theorem Clause3.litAt_two (c : Clause3) : c.litAt 2 = c.2.2 := rfl

/-- A normalized exact 3-CNF formula with `numVars` variables and `clauses.length` 3-clauses. -/
@[ext]
structure Norm3CNF where
  /-- Number of propositional variables `k ≥ 1`. -/
  numVars : ℕ
  /-- List of exact 3-clauses. -/
  clauses : List Clause3
  deriving DecidableEq

/-- Default tautological 3-clause `(x₀ ∨ ¬x₀ ∨ x₀)`. -/
@[expose] def tautClause3 : Clause3 := ((0, true), ((0, false), (0, true)))

/-- Fixed 8-clause unsatisfiable `Norm3CNF` on 1 variable. -/
@[expose] def unsatNorm3CNF : Norm3CNF :=
  ⟨1, [((0, true), ((0, true), (0, true))), ((0, false), ((0, false), (0, false)))] ++
    List.replicate 6 tautClause3⟩

/-- Evaluation of a `Norm3CNF` under a Boolean assignment `ν : ℕ → Bool`. -/
@[expose] def Norm3CNF.Eval (φ : Norm3CNF) (ν : ℕ → Bool) : Prop :=
  ∀ c ∈ φ.clauses, ν c.1.1 = c.1.2 ∨ ν c.2.1.1 = c.2.1.2 ∨ ν c.2.2.1 = c.2.2.2

theorem Norm3CNF.eval_iff (φ : Norm3CNF) (ν : ℕ → Bool) :
    φ.Eval ν ↔ ∀ c ∈ φ.clauses, ν c.1.1 = c.1.2 ∨ ν c.2.1.1 = c.2.1.2 ∨ ν c.2.2.1 = c.2.2.2 :=
  Iff.rfl

/-- Satisfiability of a `Norm3CNF`. -/
@[expose] def Norm3CNF.Satisfiable (φ : Norm3CNF) : Prop :=
  ∃ ν : ℕ → Bool, φ.Eval ν

/-- Well-formedness of a `Norm3CNF`: at least 1 variable, at least 8 clauses, and all literal
variable indices strictly below `numVars`. -/
structure Norm3CNF.Valid (φ : Norm3CNF) : Prop where
  /-- At least one variable. -/
  numVars_pos : 1 ≤ φ.numVars
  /-- At least 8 clauses (`2^8 = 256 > 144` closes Proposition 2 uniformly). -/
  clauses_ge : 8 ≤ φ.clauses.length
  /-- All variable indices lie in `0 .. numVars - 1`. -/
  vars_lt : ∀ c ∈ φ.clauses, c.1.1 < φ.numVars ∧ c.2.1.1 < φ.numVars ∧ c.2.2.1 < φ.numVars

theorem unsatNorm3CNF_numVars : unsatNorm3CNF.numVars = 1 := rfl
theorem unsatNorm3CNF_clauses_length : unsatNorm3CNF.clauses.length = 8 := rfl

theorem unsatNorm3CNF_valid : unsatNorm3CNF.Valid where
  numVars_pos := by decide
  clauses_ge := by decide
  vars_lt := by
    intro c hc
    simp only [unsatNorm3CNF, tautClause3, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_replicate] at hc
    rcases hc with (rfl | rfl) | ⟨_, rfl⟩ <;> decide

theorem unsatNorm3CNF_unsat : ¬ unsatNorm3CNF.Satisfiable := by
  rintro ⟨ν, hν⟩
  have h1 := hν ((0, true), ((0, true), (0, true))) (by simp [unsatNorm3CNF])
  have h2 := hν ((0, false), ((0, false), (0, false))) (by simp [unsatNorm3CNF])
  cases h : ν 0 <;> simp [h] at h1 h2

/-- Binary encoding of a `Lit3` using unary variable index. -/
abbrev encLit3 : Lit3 ↪ List Bool := encPair encUnary encBool

/-- Binary encoding of a `Clause3`. -/
abbrev encClause3 : Clause3 ↪ List Bool := encPair encLit3 (encPair encLit3 encLit3)

/-- Binary encoding of a `Norm3CNF`. -/
@[expose] def encNorm3CNF : Norm3CNF ↪ List Bool :=
  ⟨fun φ => encPair encUnary (encList encClause3) (φ.numVars, φ.clauses), fun a b h => by
    have h' := (encPair encUnary (encList encClause3)).injective h
    exact Norm3CNF.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

/-- Normalize any `CNF ℕ` into an equisatisfiable `Norm3CNF` with `m ≥ 8` clauses via `toThreeSAT`,
`CNF.compact`, 3-literal padding, and 8 appended tautologies. -/
@[expose] def norm3CNF (φ : CNF ℕ) : Norm3CNF :=
  let ψ := (toThreeSAT φ).compact
  if ψ.any List.isEmpty then unsatNorm3CNF
  else
    let padClause : Clause ℕ → Clause3 := fun c =>
      let d := c.headD (0, true)
      (c.getD 0 d, (c.getD 1 d, c.getD 2 d))
    ⟨ψ.vars.length + 1, ψ.map padClause ++ List.replicate 8 tautClause3⟩

theorem norm3CNF_valid (φ : CNF ℕ) : (norm3CNF φ).Valid := by
  unfold norm3CNF
  dsimp only
  split_ifs with hemp
  · refine ⟨by decide, by decide, ?_⟩
    intro c hc
    simp only [unsatNorm3CNF, tautClause3, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_replicate] at hc
    rcases hc with (rfl | rfl) | ⟨_, rfl⟩ <;> simp [unsatNorm3CNF]
  · refine ⟨by dsimp only; omega, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]; omega
    · intro c hc
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hc
      rcases hc with ⟨cl, hcl, rfl⟩ | ⟨_, rfl⟩
      · have hne : cl ≠ [] := by
          intro hnil
          apply hemp
          rw [List.any_eq_true]
          exact ⟨cl, hcl, by simp [hnil]⟩
        have hmem_head : cl.headD (0, true) ∈ cl := by
          cases cl with
          | nil => exact absurd rfl hne
          | cons a as => simp
        have hmem_getD : ∀ j, cl.getD j (cl.headD (0, true)) ∈ cl := fun j => by
          rw [List.getD_eq_getElem?_getD]
          cases h : cl[j]? with
          | none => simpa using hmem_head
          | some l => exact List.mem_of_getElem? h
        have hlt_of_mem : ∀ l ∈ cl, l.1 < (toThreeSAT φ).compact.vars.length + 1 := fun l hl => by
          have hv : l.1 ∈ (toThreeSAT φ).compact.vars :=
            CNF.mem_vars.mpr ⟨cl, hcl, l.2, by cases l; exact hl⟩
          have hlt := CNF.mem_vars_compact_lt (toThreeSAT φ) hv
          have hlen : (toThreeSAT φ).compact.vars.length = (toThreeSAT φ).vars.length := by
            simp [CNF.compact, CNF.vars_relabel]
          omega
        exact ⟨hlt_of_mem _ (hmem_getD 0), hlt_of_mem _ (hmem_getD 1), hlt_of_mem _ (hmem_getD 2)⟩
      · simp [tautClause3]

theorem norm3CNF_satisfiable_iff (φ : CNF ℕ) :
    (norm3CNF φ).Satisfiable ↔ φ ∈ SAT := by
  have h3 : (toThreeSAT φ).compact.Satisfiable ↔ φ ∈ SAT := by
    rw [CNF.satisfiable_compact, mem_SAT]
    unfold toThreeSAT
    rw [CNF.satisfiable_relabel splitVarToNat_injective, CNF.satisfiable_to3CNF]
  have hlen3 : ∀ c ∈ (toThreeSAT φ).compact, c.length ≤ 3 := by
    intro c hc
    have hmem : c.length ∈ (toThreeSAT φ).compact.map List.length := List.mem_map_of_mem hc
    rw [CNF.map_length_compact] at hmem
    obtain ⟨c', hc', hceq⟩ := List.mem_map.mp hmem
    rw [← hceq]
    unfold toThreeSAT at hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
    simpa [Clause.length_relabel] using CNF.length_le_three_of_mem_to3CNF hd
  unfold norm3CNF
  dsimp only
  split_ifs with hemp
  · constructor
    · rintro ⟨ν, hν⟩
      have h1 := hν ((0, true), ((0, true), (0, true))) (by simp [unsatNorm3CNF])
      have h2 := hν ((0, false), ((0, false), (0, false))) (by simp [unsatNorm3CNF])
      cases h : ν 0 <;> simp [h] at h1 h2
    · intro hsat
      obtain ⟨ν, hν⟩ := h3.mpr hsat
      rw [List.any_eq_true] at hemp
      obtain ⟨c, hc, hce⟩ := hemp
      have hnil : c = [] := List.isEmpty_iff.mp hce
      have he := (CNF.eval_eq_true_iff ν _).mp hν c hc
      rw [hnil, Clause.eval_nil] at he
      exact Bool.noConfusion he
  · rw [← h3]
    constructor
    · rintro ⟨ν, hν⟩
      refine ⟨ν, (CNF.eval_eq_true_iff ν _).mpr fun c hc => ?_⟩
      have hne : c ≠ [] := fun hnil => hemp (List.any_eq_true.mpr ⟨c, hc, by simp [hnil]⟩)
      have hmem_head : c.headD (0, true) ∈ c := by
        cases c with | nil => exact absurd rfl hne | cons _ _ => simp
      have hmem_getD : ∀ j, c.getD j (c.headD (0, true)) ∈ c := fun j => by
        rw [List.getD_eq_getElem?_getD]
        cases h : c[j]? with
        | none => simpa using hmem_head
        | some l => exact List.mem_of_getElem? h
      have hpad := hν _ (List.mem_append_left _ (List.mem_map_of_mem hc))
      rw [Clause.eval_eq_true_iff]
      rcases hpad with h0 | h1 | h2
      · exact ⟨c.getD 0 (c.headD (0, true)), hmem_getD 0, h0⟩
      · exact ⟨c.getD 1 (c.headD (0, true)), hmem_getD 1, h1⟩
      · exact ⟨c.getD 2 (c.headD (0, true)), hmem_getD 2, h2⟩
    · rintro ⟨ν, hν⟩
      refine ⟨ν, fun c hc => ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hc
      rcases hc with ⟨cl, hcl, rfl⟩ | ⟨_, rfl⟩
      · have he := (Clause.eval_eq_true_iff ν cl).mp ((CNF.eval_eq_true_iff ν _).mp hν cl hcl)
        obtain ⟨l, hl, hle⟩ := he
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hl
        have hlen := hlen3 cl hcl
        have hget : cl.getD idx (cl.headD (0, true)) = cl[idx] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
        have hidx3 : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
        rcases hidx3 with rfl | rfl | rfl
        · left; rw [hget]; exact hle
        · right; left; rw [hget]; exact hle
        · right; right; rw [hget]; exact hle
      · simp only [tautClause3]
        cases h : ν 0
        · right; left; rfl
        · left; rfl

private theorem computableInPolyTime_norm3CNF :
    ComputableInPolyTime norm3CNF encCNF encNorm3CNF := by
  have hψ : ComputableInPolyTime (fun φ : CNF ℕ => (toThreeSAT φ).compact)
      encCNF (encCNFOver encUnary) :=
    (CNF.isPolyTime_compact encNat).comp computableInPolyTime_toThreeSAT
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ => (toThreeSAT φ).compact.any List.isEmpty)
      encCNF encBool :=
    ComputableInPolyTime.anyWith (encP := encCNF) (encA := encClause encUnary)
      (test := fun q : CNF ℕ × Clause ℕ => q.2.isEmpty)
      (par := fun φ => φ) (list := fun φ => (toThreeSAT φ).compact)
      ((ComputableInPolyTime.listIsEmpty' encLit3).comp (ComputableInPolyTime.snd _ _))
      ComputableInPolyTime.id' hψ
  have hnumV : ComputableInPolyTime (fun φ : CNF ℕ => (toThreeSAT φ).compact.vars.length + 1)
      encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (CNF.computableInPolyTime_vars_length (encV := encUnary) hψ)
      (ComputableInPolyTime.const 1)
  have hpad : ComputableInPolyTime
      (fun c : Clause ℕ =>
        let d := c.headD (0, true)
        (c.getD 0 d, (c.getD 1 d, c.getD 2 d)))
      (encClause encUnary) encClause3 := by
    have hd : ComputableInPolyTime (fun c : Clause ℕ => c.headD (0, true))
        (encClause encUnary) encLit3 :=
      ComputableInPolyTime.headD (encL := encClause encUnary) (0, true)
    have hget : ∀ j : ℕ, ComputableInPolyTime
        (fun c : Clause ℕ => c.getD j (c.headD (0, true)))
        (encClause encUnary) encLit3 := fun j => by
      have hdrop : ComputableInPolyTime (fun c : Clause ℕ => c.drop j)
          (encClause encUnary) (encClause encUnary) :=
        ComputableInPolyTime.listDropWithInput ComputableInPolyTime.id'
          (ComputableInPolyTime.const j)
      have hhd := ComputableInPolyTime.listHeadDWithInput hdrop hd
      have heq : (fun c : Clause ℕ => (c.drop j).headD (c.headD (0, true))) =
          fun c : Clause ℕ => c.getD j (c.headD (0, true)) := funext fun c => by
        rw [List.headD_eq_head?, List.head?_drop, List.getD_eq_getElem?_getD]
      exact heq ▸ hhd
    exact (hget 0).prod ((hget 1).prod (hget 2))
  have hclauses : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (toThreeSAT φ).compact.map (fun c =>
          let d := c.headD (0, true)
          (c.getD 0 d, (c.getD 1 d, c.getD 2 d))) ++
        List.replicate 8 tautClause3)
      encCNF (encList encClause3) :=
    (ComputableInPolyTime.listAppend encClause3).comp
      (((ComputableInPolyTime.map hpad).comp hψ).prod
        (ComputableInPolyTime.const (List.replicate 8 tautClause3)))
  have hbranch : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (⟨(toThreeSAT φ).compact.vars.length + 1,
          (toThreeSAT φ).compact.map (fun c =>
            let d := c.headD (0, true)
            (c.getD 0 d, (c.getD 1 d, c.getD 2 d))) ++
          List.replicate 8 tautClause3⟩ : Norm3CNF))
      encCNF encNorm3CNF :=
    (hnumV.prod hclauses).of_enc_eq fun _ => rfl
  unfold norm3CNF
  exact hemp.ite (ComputableInPolyTime.const unsatNorm3CNF) hbranch

/-! ### Block-list indexing helpers -/

theorem flatMap_triple_length {α : Type*} (m : ℕ) (f : ℕ → ℕ → α) :
    ((List.range m).flatMap fun i => [f i 0, f i 1, f i 2]).length = 3 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.mul_succ]

private theorem flatMap_triple_getD {α : Type*} (m : ℕ) (f : ℕ → ℕ → α) (d : α)
    {i r : ℕ} (hi : i < m) (hr : r < 3) :
    ((List.range m).flatMap fun j => [f j 0, f j 1, f j 2]).getD (3 * i + r) d = f i r := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases him : i < m
    · have hlt : 3 * i + r < ((List.range m).flatMap fun j => [f j 0, f j 1, f j 2]).length := by
        rw [flatMap_triple_length]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ih him
    · have hieq : i = m := by omega
      subst hieq
      have hlen : ((List.range i).flatMap fun j => [f j 0, f j 1, f j 2]).length = 3 * i :=
        flatMap_triple_length i f
      have hge : ((List.range i).flatMap fun j => [f j 0, f j 1, f j 2]).length ≤ 3 * i + r := by
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen, Nat.add_sub_cancel_left]
      interval_cases r <;> rfl

private theorem getD_append_left {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : i < l₁.length) (d : α) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

private theorem getD_append_right {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : l₁.length ≤ i)
    (d : α) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hi, ← List.getD_eq_getElem?_getD]

/-! ### Construction of the Appendix C game `𝒢^φ` (`main.tex:1336-1396`) -/

/-- Next vertex index after a literal of clause `i`: `C_{i+1}` if `i + 1 < m`, else `s = 4m`. -/
@[expose] def satNextV (m i : ℕ) : ℕ :=
  if i + 1 < m then i + 1 else 4 * m

/-- Probability row with `1/2` at two distinct indices `a, b` and `0` elsewhere. -/
@[expose] def twoHalfRow (n a b : ℕ) : List BinRat :=
  (List.range n).map fun w =>
    if w = a then BinRat.mk 1 2 else if w = b then BinRat.mk 1 2 else BinRat.zero

/-- Construct the `(k + 1)`-player `GameInstance` `𝒢^φ` (`main.tex:1336-1396`) from a `Norm3CNF`
`φ` (`m = φ.clauses.length`, `k = φ.numVars`, `N = 4m + k + 3`, `ε = 2^{-3m}`). -/
@[expose] def satGameOfNorm (φ : Norm3CNF) : GameInstance :=
  let m := φ.clauses.length
  let k := φ.numVars
  let n := 4 * m + k + 3
  let zeroRow := List.replicate n BinRat.zero
  let zeroPay := List.replicate (k + 1) BinRat.zero
  let litOwner : Lit3 → Option ℕ := fun l => if l.2 then none else some (l.1 + 1)
  let litEdges : ℕ → Lit3 → List ℕ := fun i l =>
    if l.2 then [4 * m + 3 + l.1, satNextV m i] else [4 * m + 2, satNextV m i]
  let litProb : ℕ → Lit3 → List BinRat := fun i l =>
    if l.2 then twoHalfRow n (4 * m + 3 + l.1) (satNextV m i) else zeroRow
  let owners : List (Option ℕ) :=
    List.replicate m (some 0) ++
    ((List.range m).flatMap fun i =>
      let c := φ.clauses.getD i tautClause3
      [litOwner c.1, litOwner c.2.1, litOwner c.2.2]) ++
    List.replicate (k + 3) none
  let edges : List (List ℕ) :=
    ((List.range m).map fun i => [m + 3 * i, m + 3 * i + 1, m + 3 * i + 2]) ++
    ((List.range m).flatMap fun i =>
      let c := φ.clauses.getD i tautClause3
      [litEdges i c.1, litEdges i c.2.1, litEdges i c.2.2]) ++
    ([0, 4 * m + 1] :: List.replicate (k + 2) [])
  let probs : List (List BinRat) :=
    List.replicate m zeroRow ++
    ((List.range m).flatMap fun i =>
      let c := φ.clauses.getD i tautClause3
      [litProb i c.1, litProb i c.2.1, litProb i c.2.2]) ++
    (twoHalfRow n 0 (4 * m + 1) :: List.replicate (k + 2) zeroRow)
  let payoffs : List (List BinRat) :=
    List.replicate (4 * m + 1) zeroPay ++
    [List.replicate (k + 1) BinRat.one, BinRat.zero :: List.replicate k BinRat.one] ++
    ((List.range k).map fun x =>
      (List.range (k + 1)).map fun p => if p = x + 1 then BinRat.zero else BinRat.one)
  { numVertices := n
    numPlayers := k + 1
    init := 0
    owners := owners
    edges := edges
    probs := probs
    payoffs := payoffs
    lower := BinRat.one :: List.replicate k BinRat.zero
    upper := List.replicate (k + 1) BinRat.one
    eps := BinRat.mk 1 (2 ^ (3 * m)) }

/-- The full Karp reduction `CNF ℕ → GameInstance` mapping `φ` to `𝒢^{norm3CNF φ}`. -/
@[expose] def satGameInstance (φ : CNF ℕ) : GameInstance :=
  satGameOfNorm (norm3CNF φ)

theorem satGameInstance_eq (φ : CNF ℕ) : satGameInstance φ = satGameOfNorm (norm3CNF φ) := rfl
theorem satGameOfNorm_numVertices (φ : Norm3CNF) :
    (satGameOfNorm φ).numVertices = 4 * φ.clauses.length + φ.numVars + 3 := rfl
theorem satGameOfNorm_numPlayers (φ : Norm3CNF) :
    (satGameOfNorm φ).numPlayers = φ.numVars + 1 := rfl
theorem satGameOfNorm_init (φ : Norm3CNF) : (satGameOfNorm φ).init = 0 := rfl
theorem satGameOfNorm_lower (φ : Norm3CNF) :
    (satGameOfNorm φ).lower = BinRat.one :: List.replicate φ.numVars BinRat.zero := rfl
theorem satGameOfNorm_upper (φ : Norm3CNF) :
    (satGameOfNorm φ).upper = List.replicate (φ.numVars + 1) BinRat.one := rfl
theorem satGameOfNorm_eps (φ : Norm3CNF) :
    (satGameOfNorm φ).eps = BinRat.mk 1 (2 ^ (3 * φ.clauses.length)) := rfl

/-! ### Polynomial-time computability of `satGameInstance` -/

private theorem computableInPolyTime_option_some_unary {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a => some (f a)) enc (encOption encUnary) := by
  have hbits : ComputableInPolyTime (fun a => encUnary (f a)) enc encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl).comp hf
  have hcons : ComputableInPolyTime (fun a => [true] ++ encUnary (f a)) enc encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hbits
  exact hcons.of_enc_eq fun a => by simp [encOption_some]

private theorem computableInPolyTime_unary_lt_local {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a => decide (f a < g a)) enc encBool :=
  ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp hf)
    (ComputableInPolyTime.unary_to_binary.comp hg)

private theorem computableInPolyTime_twoHalfRow {α : Type} {enc : α ↪ List Bool}
    {n a b : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => twoHalfRow (n x) (a x) (b x)) enc (encList encBinRat) := by
  unfold twoHalfRow
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBinRat)
    (ComputableInPolyTime.range.comp hn) ?_
  have hw := ComputableInPolyTime.snd enc encUnary
  have ha1 := ha.comp (ComputableInPolyTime.fst enc encUnary)
  have hb1 := hb.comp (ComputableInPolyTime.fst enc encUnary)
  have h1 : ComputableInPolyTime
      (fun p : α × ℕ =>
        if decide (p.2 = a p.1) = true then BinRat.mk 1 2
        else if decide (p.2 = b p.1) = true then BinRat.mk 1 2 else BinRat.zero)
      (encPair enc encUnary) encBinRat :=
    (ComputableInPolyTime.decide_eq' hw ha1).ite
      (ComputableInPolyTime.const (BinRat.mk 1 2))
      ((ComputableInPolyTime.decide_eq' hw hb1).ite
        (ComputableInPolyTime.const (BinRat.mk 1 2))
        (ComputableInPolyTime.const BinRat.zero))
  simpa only [decide_eq_true_eq] using h1

private theorem computableInPolyTime_satNextV {α : Type} {enc : α ↪ List Bool}
    {m i : α → ℕ} (hm : ComputableInPolyTime m enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => satNextV (m x) (i x)) enc encUnary := by
  unfold satNextV
  have hi1 := ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)
  have h4m := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hm
  simpa only [decide_eq_true_eq] using (computableInPolyTime_unary_lt_local hi1 hm).ite hi1 h4m

private theorem cpt_triple {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f₁ f₂ f₃ : α → β} (h1 : ComputableInPolyTime f₁ eA eB) (h2 : ComputableInPolyTime f₂ eA eB)
    (h3 : ComputableInPolyTime f₃ eA eB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x, f₃ x]) eA (encList eB) :=
  (ComputableInPolyTime.cons eB).comp (h1.prod
    ((ComputableInPolyTime.cons eB).comp (h2.prod
      ((ComputableInPolyTime.cons eB).comp (h3.prod (ComputableInPolyTime.const []))))))

private theorem cpt_pair_list {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f₁ f₂ : α → β} (h1 : ComputableInPolyTime f₁ eA eB) (h2 : ComputableInPolyTime f₂ eA eB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x]) eA (encList eB) :=
  (ComputableInPolyTime.cons eB).comp (h1.prod
    ((ComputableInPolyTime.cons eB).comp (h2.prod (ComputableInPolyTime.const []))))

private theorem cpt_norm_pair :
    ComputableInPolyTime (fun φ : Norm3CNF => (φ.numVars, φ.clauses))
      encNorm3CNF (encPair encUnary (encList encClause3)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem cpt_norm_numVars :
    ComputableInPolyTime (fun φ : Norm3CNF => φ.numVars) encNorm3CNF encUnary :=
  (ComputableInPolyTime.fst encUnary (encList encClause3)).comp cpt_norm_pair

private theorem cpt_norm_clauses :
    ComputableInPolyTime (fun φ : Norm3CNF => φ.clauses) encNorm3CNF (encList encClause3) :=
  (ComputableInPolyTime.snd encUnary (encList encClause3)).comp cpt_norm_pair

private theorem cpt_norm_m :
    ComputableInPolyTime (fun φ : Norm3CNF => φ.clauses.length) encNorm3CNF encUnary :=
  (ComputableInPolyTime.length encClause3).comp cpt_norm_clauses

private theorem cpt_norm_n :
    ComputableInPolyTime (fun φ : Norm3CNF => 4 * φ.clauses.length + φ.numVars + 3)
      encNorm3CNF encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) cpt_norm_m)
      cpt_norm_numVars)
    (ComputableInPolyTime.const 3)

private theorem cpt_clause_at :
    ComputableInPolyTime (fun q : Norm3CNF × ℕ => q.1.clauses.getD q.2 tautClause3)
      (encPair encNorm3CNF encUnary) encClause3 :=
  ComputableInPolyTime.listGetDWithInput (cpt_norm_clauses.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _) tautClause3

private theorem cpt_lit0 :
    ComputableInPolyTime (fun q : Norm3CNF × ℕ => (q.1.clauses.getD q.2 tautClause3).1)
      (encPair encNorm3CNF encUnary) encLit3 :=
  (ComputableInPolyTime.fst encLit3 (encPair encLit3 encLit3)).comp cpt_clause_at

private theorem cpt_lit1 :
    ComputableInPolyTime (fun q : Norm3CNF × ℕ => (q.1.clauses.getD q.2 tautClause3).2.1)
      (encPair encNorm3CNF encUnary) encLit3 :=
  (ComputableInPolyTime.fst encLit3 encLit3).comp
    ((ComputableInPolyTime.snd encLit3 (encPair encLit3 encLit3)).comp cpt_clause_at)

private theorem cpt_lit2 :
    ComputableInPolyTime (fun q : Norm3CNF × ℕ => (q.1.clauses.getD q.2 tautClause3).2.2)
      (encPair encNorm3CNF encUnary) encLit3 :=
  (ComputableInPolyTime.snd encLit3 encLit3).comp
    ((ComputableInPolyTime.snd encLit3 (encPair encLit3 encLit3)).comp cpt_clause_at)

private theorem cpt_satGame_owners :
    ComputableInPolyTime (fun φ => (satGameOfNorm φ).owners) encNorm3CNF
      (encList (encOption encUnary)) := by
  have hlitOwner : ∀ {l : Norm3CNF × ℕ → Lit3},
      ComputableInPolyTime l (encPair encNorm3CNF encUnary) encLit3 →
      ComputableInPolyTime (fun q => if (l q).2 then (none : Option ℕ) else some ((l q).1 + 1))
        (encPair encNorm3CNF encUnary) (encOption encUnary) := fun hl =>
    ((ComputableInPolyTime.snd encUnary encBool).comp hl).ite
      (ComputableInPolyTime.const none)
      (computableInPolyTime_option_some_unary
        (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.fst encUnary encBool).comp hl) (ComputableInPolyTime.const 1)))
  have hown_mid : ComputableInPolyTime
      (fun φ : Norm3CNF => (List.range φ.clauses.length).flatMap fun i =>
        let c := φ.clauses.getD i tautClause3
        [if c.1.2 then none else some (c.1.1 + 1),
         if c.2.1.2 then none else some (c.2.1.1 + 1),
         if c.2.2.2 then none else some (c.2.2.1 + 1)])
      encNorm3CNF (encList (encOption encUnary)) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp cpt_norm_m)
      (cpt_triple (hlitOwner cpt_lit0) (hlitOwner cpt_lit1) (hlitOwner cpt_lit2))
  exact (ComputableInPolyTime.listAppend (encOption encUnary)).comp
    (((ComputableInPolyTime.listAppend (encOption encUnary)).comp
      ((ComputableInPolyTime.replicate cpt_norm_m (ComputableInPolyTime.const (some 0))).prod
        hown_mid)).prod
      (ComputableInPolyTime.replicate
        (ComputableInPolyTime.unary_add' cpt_norm_numVars (ComputableInPolyTime.const 3))
        (ComputableInPolyTime.const none)))

private theorem cpt_satGame_edges :
    ComputableInPolyTime (fun φ => (satGameOfNorm φ).edges) encNorm3CNF
      (encList (encList encUnary)) := by
  have h4m := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) cpt_norm_m
  have h4m_q := h4m.comp (ComputableInPolyTime.fst encNorm3CNF encUnary)
  have hm_q := cpt_norm_m.comp (ComputableInPolyTime.fst encNorm3CNF encUnary)
  have hi_q := ComputableInPolyTime.snd encNorm3CNF encUnary
  have hnxt_q := computableInPolyTime_satNextV hm_q hi_q
  have hlitEdges : ∀ {l : Norm3CNF × ℕ → Lit3},
      ComputableInPolyTime l (encPair encNorm3CNF encUnary) encLit3 →
      ComputableInPolyTime
        (fun q =>
          if (l q).2 then [4 * q.1.clauses.length + 3 + (l q).1, satNextV q.1.clauses.length q.2]
          else [4 * q.1.clauses.length + 2, satNextV q.1.clauses.length q.2])
        (encPair encNorm3CNF encUnary) (encList encUnary) := fun hl =>
    ((ComputableInPolyTime.snd encUnary encBool).comp hl).ite
      (cpt_pair_list
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' h4m_q (ComputableInPolyTime.const 3))
          ((ComputableInPolyTime.fst encUnary encBool).comp hl)) hnxt_q)
      (cpt_pair_list (ComputableInPolyTime.unary_add' h4m_q (ComputableInPolyTime.const 2)) hnxt_q)
  have hbase := ComputableInPolyTime.unary_add' hm_q
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hi_q)
  have hedg_top : ComputableInPolyTime
      (fun φ : Norm3CNF => (List.range φ.clauses.length).map fun i =>
        [φ.clauses.length + 3 * i, φ.clauses.length + 3 * i + 1, φ.clauses.length + 3 * i + 2])
      encNorm3CNF (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp cpt_norm_m)
      (cpt_triple hbase
        (ComputableInPolyTime.unary_add' hbase (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.unary_add' hbase (ComputableInPolyTime.const 2)))
  have hedg_mid : ComputableInPolyTime
      (fun φ : Norm3CNF => (List.range φ.clauses.length).flatMap fun i =>
        let c := φ.clauses.getD i tautClause3
        [if c.1.2 then [4 * φ.clauses.length + 3 + c.1.1, satNextV φ.clauses.length i]
           else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i],
         if c.2.1.2 then [4 * φ.clauses.length + 3 + c.2.1.1, satNextV φ.clauses.length i]
           else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i],
         if c.2.2.2 then [4 * φ.clauses.length + 3 + c.2.2.1, satNextV φ.clauses.length i]
           else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i]])
      encNorm3CNF (encList (encList encUnary)) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp cpt_norm_m)
      (cpt_triple (hlitEdges cpt_lit0) (hlitEdges cpt_lit1) (hlitEdges cpt_lit2))
  have hedg_bot : ComputableInPolyTime
      (fun φ : Norm3CNF => [0, 4 * φ.clauses.length + 1] :: List.replicate (φ.numVars + 2) [])
      encNorm3CNF (encList (encList encUnary)) :=
    (ComputableInPolyTime.cons (encList encUnary)).comp
      ((cpt_pair_list (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.unary_add' h4m (ComputableInPolyTime.const 1))).prod
        (ComputableInPolyTime.replicate
          (ComputableInPolyTime.unary_add' cpt_norm_numVars (ComputableInPolyTime.const 2))
          (ComputableInPolyTime.const [])))
  exact (ComputableInPolyTime.listAppend (encList encUnary)).comp
    (((ComputableInPolyTime.listAppend (encList encUnary)).comp (hedg_top.prod hedg_mid)).prod
      hedg_bot)

private theorem cpt_satGame_probs :
    ComputableInPolyTime (fun φ => (satGameOfNorm φ).probs) encNorm3CNF
      (encList (encList encBinRat)) := by
  have h4m := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) cpt_norm_m
  have h4m_q := h4m.comp (ComputableInPolyTime.fst encNorm3CNF encUnary)
  have hm_q := cpt_norm_m.comp (ComputableInPolyTime.fst encNorm3CNF encUnary)
  have hn_q := cpt_norm_n.comp (ComputableInPolyTime.fst encNorm3CNF encUnary)
  have hi_q := ComputableInPolyTime.snd encNorm3CNF encUnary
  have hnxt_q := computableInPolyTime_satNextV hm_q hi_q
  have hzeroRow : ComputableInPolyTime
      (fun φ : Norm3CNF => List.replicate (4 * φ.clauses.length + φ.numVars + 3) BinRat.zero)
      encNorm3CNF (encList encBinRat) :=
    ComputableInPolyTime.replicate cpt_norm_n (ComputableInPolyTime.const BinRat.zero)
  have hlitProb : ∀ {l : Norm3CNF × ℕ → Lit3},
      ComputableInPolyTime l (encPair encNorm3CNF encUnary) encLit3 →
      ComputableInPolyTime
        (fun q => if (l q).2 then
            twoHalfRow (4 * q.1.clauses.length + q.1.numVars + 3)
              (4 * q.1.clauses.length + 3 + (l q).1) (satNextV q.1.clauses.length q.2)
          else List.replicate (4 * q.1.clauses.length + q.1.numVars + 3) BinRat.zero)
        (encPair encNorm3CNF encUnary) (encList encBinRat) := fun hl =>
    ((ComputableInPolyTime.snd encUnary encBool).comp hl).ite
      (computableInPolyTime_twoHalfRow hn_q
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' h4m_q (ComputableInPolyTime.const 3))
          ((ComputableInPolyTime.fst encUnary encBool).comp hl)) hnxt_q)
      (hzeroRow.comp (ComputableInPolyTime.fst _ _))
  have hprob_mid : ComputableInPolyTime
      (fun φ : Norm3CNF => (List.range φ.clauses.length).flatMap fun i =>
        let c := φ.clauses.getD i tautClause3
        let n := 4 * φ.clauses.length + φ.numVars + 3
        let z := List.replicate n BinRat.zero
        [if c.1.2 then twoHalfRow n (4 * φ.clauses.length + 3 + c.1.1) (satNextV φ.clauses.length i)
           else z,
         if c.2.1.2 then twoHalfRow n (4 * φ.clauses.length + 3 + c.2.1.1)
             (satNextV φ.clauses.length i) else z,
         if c.2.2.2 then twoHalfRow n (4 * φ.clauses.length + 3 + c.2.2.1)
             (satNextV φ.clauses.length i) else z])
      encNorm3CNF (encList (encList encBinRat)) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp cpt_norm_m)
      (cpt_triple (hlitProb cpt_lit0) (hlitProb cpt_lit1) (hlitProb cpt_lit2))
  have hprob_bot : ComputableInPolyTime
      (fun φ : Norm3CNF =>
        twoHalfRow (4 * φ.clauses.length + φ.numVars + 3) 0 (4 * φ.clauses.length + 1) ::
        List.replicate (φ.numVars + 2)
          (List.replicate (4 * φ.clauses.length + φ.numVars + 3) BinRat.zero))
      encNorm3CNF (encList (encList encBinRat)) :=
    (ComputableInPolyTime.cons (encList encBinRat)).comp
      ((computableInPolyTime_twoHalfRow cpt_norm_n (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.unary_add' h4m (ComputableInPolyTime.const 1))).prod
        (ComputableInPolyTime.replicate
          (ComputableInPolyTime.unary_add' cpt_norm_numVars (ComputableInPolyTime.const 2))
          hzeroRow))
  exact (ComputableInPolyTime.listAppend (encList encBinRat)).comp
    (((ComputableInPolyTime.listAppend (encList encBinRat)).comp
      ((ComputableInPolyTime.replicate cpt_norm_m hzeroRow).prod hprob_mid)).prod hprob_bot)

private theorem cpt_satGame_payoffs :
    ComputableInPolyTime (fun φ => (satGameOfNorm φ).payoffs) encNorm3CNF
      (encList (encList encBinRat)) := by
  have h4m := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) cpt_norm_m
  have hk1 := ComputableInPolyTime.unary_add' cpt_norm_numVars (ComputableInPolyTime.const 1)
  have hzeroPay : ComputableInPolyTime
      (fun φ : Norm3CNF => List.replicate (φ.numVars + 1) BinRat.zero)
      encNorm3CNF (encList encBinRat) :=
    ComputableInPolyTime.replicate hk1 (ComputableInPolyTime.const BinRat.zero)
  have hpay_bot : ComputableInPolyTime
      (fun φ : Norm3CNF => (List.range φ.numVars).map fun x =>
        (List.range (φ.numVars + 1)).map fun p => if p = x + 1 then BinRat.zero else BinRat.one)
      encNorm3CNF (encList (encList encBinRat)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList encBinRat)
      (ComputableInPolyTime.range.comp cpt_norm_numVars) ?_
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBinRat)
      (ComputableInPolyTime.range.comp
        (hk1.comp (ComputableInPolyTime.fst encNorm3CNF encUnary))) ?_
    have hp := ComputableInPolyTime.snd (encPair encNorm3CNF encUnary) encUnary
    have hx1 : ComputableInPolyTime (fun q : (Norm3CNF × ℕ) × ℕ => q.1.2 + 1)
        (encPair (encPair encNorm3CNF encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.snd encNorm3CNF encUnary).comp
          (ComputableInPolyTime.fst (encPair encNorm3CNF encUnary) encUnary))
        (ComputableInPolyTime.const 1)
    have hite : ComputableInPolyTime
        (fun q : (Norm3CNF × ℕ) × ℕ =>
          if decide (q.2 = q.1.2 + 1) = true then BinRat.zero else BinRat.one)
        (encPair (encPair encNorm3CNF encUnary) encUnary) encBinRat :=
      (ComputableInPolyTime.decide_eq' hp hx1).ite
        (ComputableInPolyTime.const BinRat.zero) (ComputableInPolyTime.const BinRat.one)
    simpa only [decide_eq_true_eq] using hite
  exact (ComputableInPolyTime.listAppend (encList encBinRat)).comp
    (((ComputableInPolyTime.listAppend (encList encBinRat)).comp
      ((ComputableInPolyTime.replicate
        (ComputableInPolyTime.unary_add' h4m (ComputableInPolyTime.const 1)) hzeroPay).prod
        (cpt_pair_list (ComputableInPolyTime.replicate hk1 (ComputableInPolyTime.const BinRat.one))
          ((ComputableInPolyTime.cons encBinRat).comp
            ((ComputableInPolyTime.const BinRat.zero).prod
              (ComputableInPolyTime.replicate cpt_norm_numVars
                (ComputableInPolyTime.const BinRat.one))))))).prod
      hpay_bot)

private theorem cpt_satGame_lower :
    ComputableInPolyTime (fun φ => (satGameOfNorm φ).lower) encNorm3CNF
      (encList encBinRat) := by
  have h1 : ComputableInPolyTime (fun _ : Norm3CNF => BinRat.one) encNorm3CNF encBinRat :=
    ComputableInPolyTime.const BinRat.one
  have h2 : ComputableInPolyTime (fun φ : Norm3CNF => List.replicate φ.numVars BinRat.zero)
      encNorm3CNF (encList encBinRat) :=
    ComputableInPolyTime.replicate cpt_norm_numVars (ComputableInPolyTime.const BinRat.zero)
  have h3 := (ComputableInPolyTime.cons encBinRat).comp (h1.prod h2)
  have heq : ((fun p : BinRat × List BinRat => p.1 :: p.2) ∘
      fun φ : Norm3CNF => (BinRat.one, List.replicate φ.numVars BinRat.zero)) =
      fun φ => (satGameOfNorm φ).lower := rfl
  exact heq ▸ h3

private theorem cpt_satGame_upper :
    ComputableInPolyTime (fun φ => (satGameOfNorm φ).upper) encNorm3CNF
      (encList encBinRat) :=
  ComputableInPolyTime.replicate
    (ComputableInPolyTime.unary_add' cpt_norm_numVars (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const BinRat.one)

private theorem cpt_satGame_eps :
    ComputableInPolyTime (fun φ => (satGameOfNorm φ).eps) encNorm3CNF encBinRat :=
  computableInPolyTime_binRat_mk (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) cpt_norm_m))

private theorem gameInstance_eta (g : GameInstance) :
    GameInstance.mk g.numVertices g.numPlayers g.init g.owners g.edges g.probs
      g.payoffs g.lower g.upper g.eps = g := by
  cases g; rfl

private theorem computableInPolyTime_satGameOfNorm :
    ComputableInPolyTime satGameOfNorm encNorm3CNF encGameInstance := by
  have hn : ComputableInPolyTime (fun φ => (satGameOfNorm φ).numVertices) encNorm3CNF encUnary :=
    cpt_norm_n
  have hk1 : ComputableInPolyTime (fun φ => (satGameOfNorm φ).numPlayers) encNorm3CNF encUnary :=
    ComputableInPolyTime.unary_add' cpt_norm_numVars (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime (fun φ => (satGameOfNorm φ).init) encNorm3CNF encUnary :=
    ComputableInPolyTime.const 0
  have hmk := computableInPolyTime_game_mk hn hk1 hinit
    cpt_satGame_owners cpt_satGame_edges cpt_satGame_probs cpt_satGame_payoffs
    cpt_satGame_lower cpt_satGame_upper cpt_satGame_eps
  have heq : (fun φ => GameInstance.mk (satGameOfNorm φ).numVertices (satGameOfNorm φ).numPlayers
      (satGameOfNorm φ).init (satGameOfNorm φ).owners (satGameOfNorm φ).edges
      (satGameOfNorm φ).probs (satGameOfNorm φ).payoffs (satGameOfNorm φ).lower
      (satGameOfNorm φ).upper (satGameOfNorm φ).eps) = satGameOfNorm :=
    funext fun φ => gameInstance_eta (satGameOfNorm φ)
  exact heq ▸ hmk

theorem computableInPolyTime_satGameInstance :
    ComputableInPolyTime satGameInstance encCNF encGameInstance :=
  computableInPolyTime_satGameOfNorm.comp computableInPolyTime_norm3CNF

/-! ### Well-formedness and vertex API of `satGameOfNorm φ` -/

private theorem twoHalfRow_length (n a b : ℕ) : (twoHalfRow n a b).length = n := by
  simp [twoHalfRow]

private theorem twoHalfRow_getD {n a b w : ℕ} (hw : w < n) :
    (twoHalfRow n a b).getD w BinRat.zero =
      if w = a then BinRat.mk 1 2 else if w = b then BinRat.mk 1 2 else BinRat.zero := by
  unfold twoHalfRow
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw]
  rfl

private theorem twoHalfRow_sum_one {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    ∑ w : Fin n, ((twoHalfRow n a b).getD w.1 BinRat.zero).val = 1 := by
  let fa : Fin n := ⟨a, ha⟩
  let fb : Fin n := ⟨b, hb⟩
  have hfab : fa ≠ fb := fun h => hab (congrArg Fin.val h)
  have hsub : ∑ w : Fin n, ((twoHalfRow n a b).getD w.1 BinRat.zero).val =
      ∑ w ∈ ({fa, fb} : Finset (Fin n)), ((twoHalfRow n a b).getD w.1 BinRat.zero).val := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hwa : w.1 ≠ a := fun h => hw.1 (Fin.ext h)
    have hwb : w.1 ≠ b := fun h => hw.2 (Fin.ext h)
    rw [twoHalfRow_getD w.2]; simp [hwa, hwb, BinRat.val_zero]
  rw [hsub, Finset.sum_pair hfab, twoHalfRow_getD ha, twoHalfRow_getD hb]
  simp only [↓reduceIte, hab.symm, BinRat.val_mk]
  norm_num

private theorem satOwnMid_len (φ : Norm3CNF) :
    ((List.range φ.clauses.length).flatMap fun i =>
      let c := φ.clauses.getD i tautClause3
      [(if c.1.2 then none else some (c.1.1 + 1)),
       (if c.2.1.2 then none else some (c.2.1.1 + 1)),
       (if c.2.2.2 then none else some (c.2.2.1 + 1))]).length = 3 * φ.clauses.length := by
  simpa [Clause3.litAt] using flatMap_triple_length φ.clauses.length
    (fun i r => let l := (φ.clauses.getD i tautClause3).litAt r
      if l.2 then (none : Option ℕ) else some (l.1 + 1))

private theorem satEdgMid_len (φ : Norm3CNF) :
    ((List.range φ.clauses.length).flatMap fun i =>
      let c := φ.clauses.getD i tautClause3
      [(if c.1.2 then [4 * φ.clauses.length + 3 + c.1.1, satNextV φ.clauses.length i]
          else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i]),
       (if c.2.1.2 then [4 * φ.clauses.length + 3 + c.2.1.1, satNextV φ.clauses.length i]
          else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i]),
       (if c.2.2.2 then [4 * φ.clauses.length + 3 + c.2.2.1, satNextV φ.clauses.length i]
          else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i])]).length =
      3 * φ.clauses.length := by
  simpa [Clause3.litAt] using flatMap_triple_length φ.clauses.length
    (fun i r => let l := (φ.clauses.getD i tautClause3).litAt r
      if l.2 then [4 * φ.clauses.length + 3 + l.1, satNextV φ.clauses.length i]
      else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i])

private theorem satProbMid_len (φ : Norm3CNF) :
    ((List.range φ.clauses.length).flatMap fun i =>
      let c := φ.clauses.getD i tautClause3
      let n := 4 * φ.clauses.length + φ.numVars + 3
      [(if c.1.2 then twoHalfRow n (4 * φ.clauses.length + 3 + c.1.1)
            (satNextV φ.clauses.length i) else List.replicate n BinRat.zero),
       (if c.2.1.2 then twoHalfRow n (4 * φ.clauses.length + 3 + c.2.1.1)
            (satNextV φ.clauses.length i) else List.replicate n BinRat.zero),
       (if c.2.2.2 then twoHalfRow n (4 * φ.clauses.length + 3 + c.2.2.1)
            (satNextV φ.clauses.length i) else List.replicate n BinRat.zero)]).length =
      3 * φ.clauses.length := by
  simpa [Clause3.litAt] using flatMap_triple_length φ.clauses.length
    (fun i r => let l := (φ.clauses.getD i tautClause3).litAt r
      if l.2 then twoHalfRow (4 * φ.clauses.length + φ.numVars + 3)
          (4 * φ.clauses.length + 3 + l.1) (satNextV φ.clauses.length i)
      else List.replicate (4 * φ.clauses.length + φ.numVars + 3) BinRat.zero)

private theorem satGameOfNorm_owners_cl (φ : Norm3CNF) {i : ℕ} (hi : i < φ.clauses.length) :
    (satGameOfNorm φ).owners.getD i none = some 0 := by
  dsimp only [satGameOfNorm]
  rw [getD_append_left _ _ (by rw [List.length_append, List.length_replicate]; omega),
    getD_append_left _ _ (by rw [List.length_replicate]; exact hi),
    List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp [hi]

private theorem satGameOfNorm_owners_lit (φ : Norm3CNF) {i r : ℕ}
    (hi : i < φ.clauses.length) (hr : r < 3) :
    (satGameOfNorm φ).owners.getD (φ.clauses.length + 3 * i + r) none =
      if ((φ.clauses.getD i tautClause3).litAt r).2 then none
      else some (((φ.clauses.getD i tautClause3).litAt r).1 + 1) := by
  dsimp only [satGameOfNorm]
  have hsub : φ.clauses.length + 3 * i + r - φ.clauses.length = 3 * i + r := by omega
  rw [getD_append_left _ _ (by
      rw [List.length_append, List.length_replicate, satOwnMid_len]; omega),
    getD_append_right _ _ (by rw [List.length_replicate]; omega), List.length_replicate, hsub]
  simpa [Clause3.litAt] using flatMap_triple_getD φ.clauses.length
    (fun j s => let l := (φ.clauses.getD j tautClause3).litAt s
      if l.2 then (none : Option ℕ) else some (l.1 + 1)) none hi hr

private theorem satGameOfNorm_owners_ge (φ : Norm3CNF) {v : ℕ}
    (hv : 4 * φ.clauses.length ≤ v) :
    (satGameOfNorm φ).owners.getD v none = none := by
  dsimp only [satGameOfNorm]
  rw [getD_append_right _ _ (by
      rw [List.length_append, List.length_replicate, satOwnMid_len]; omega),
    List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

private theorem satGameOfNorm_edges_cl (φ : Norm3CNF) {i : ℕ} (hi : i < φ.clauses.length) :
    (satGameOfNorm φ).edges.getD i [] =
      [φ.clauses.length + 3 * i, φ.clauses.length + 3 * i + 1, φ.clauses.length + 3 * i + 2] := by
  dsimp only [satGameOfNorm]
  rw [getD_append_left _ _ (by
      rw [List.length_append, List.length_map, List.length_range]; omega),
    getD_append_left _ _ (by rw [List.length_map, List.length_range]; exact hi),
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem satGameOfNorm_edges_lit (φ : Norm3CNF) {i r : ℕ}
    (hi : i < φ.clauses.length) (hr : r < 3) :
    (satGameOfNorm φ).edges.getD (φ.clauses.length + 3 * i + r) [] =
      let l := (φ.clauses.getD i tautClause3).litAt r
      if l.2 then [4 * φ.clauses.length + 3 + l.1, satNextV φ.clauses.length i]
      else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i] := by
  dsimp only [satGameOfNorm]
  have hsub : φ.clauses.length + 3 * i + r - φ.clauses.length = 3 * i + r := by omega
  rw [getD_append_left _ _ (by
      rw [List.length_append, List.length_map, List.length_range, satEdgMid_len]; omega),
    getD_append_right _ _ (by rw [List.length_map, List.length_range]; omega),
    List.length_map, List.length_range, hsub]
  simpa [Clause3.litAt] using flatMap_triple_getD φ.clauses.length
    (fun j s => let l := (φ.clauses.getD j tautClause3).litAt s
      if l.2 then [4 * φ.clauses.length + 3 + l.1, satNextV φ.clauses.length j]
      else [4 * φ.clauses.length + 2, satNextV φ.clauses.length j]) [] hi hr

private theorem satGameOfNorm_edges_s (φ : Norm3CNF) :
    (satGameOfNorm φ).edges.getD (4 * φ.clauses.length) [] = [0, 4 * φ.clauses.length + 1] := by
  dsimp only [satGameOfNorm]
  have hlen : ((List.range φ.clauses.length).map fun i =>
      [φ.clauses.length + 3 * i, φ.clauses.length + 3 * i + 1,
        φ.clauses.length + 3 * i + 2]).length +
      ((List.range φ.clauses.length).flatMap fun i =>
        let c := φ.clauses.getD i tautClause3
        [(if c.1.2 then [4 * φ.clauses.length + 3 + c.1.1, satNextV φ.clauses.length i]
            else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i]),
         (if c.2.1.2 then [4 * φ.clauses.length + 3 + c.2.1.1, satNextV φ.clauses.length i]
            else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i]),
         (if c.2.2.2 then [4 * φ.clauses.length + 3 + c.2.2.1, satNextV φ.clauses.length i]
            else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i])]).length =
      4 * φ.clauses.length := by
    rw [List.length_map, List.length_range, satEdgMid_len]; omega
  rw [getD_append_right _ _ (by rw [List.length_append, hlen])]
  rw [List.length_append, hlen, Nat.sub_self]; rfl

private theorem satGameOfNorm_edges_term (φ : Norm3CNF) {v : ℕ}
    (hv : 4 * φ.clauses.length + 1 ≤ v) :
    (satGameOfNorm φ).edges.getD v [] = [] := by
  dsimp only [satGameOfNorm]
  have hlen : ((List.range φ.clauses.length).map fun i =>
      [φ.clauses.length + 3 * i, φ.clauses.length + 3 * i + 1,
        φ.clauses.length + 3 * i + 2]).length +
      ((List.range φ.clauses.length).flatMap fun i =>
        let c := φ.clauses.getD i tautClause3
        [(if c.1.2 then [4 * φ.clauses.length + 3 + c.1.1, satNextV φ.clauses.length i]
            else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i]),
         (if c.2.1.2 then [4 * φ.clauses.length + 3 + c.2.1.1, satNextV φ.clauses.length i]
            else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i]),
         (if c.2.2.2 then [4 * φ.clauses.length + 3 + c.2.2.1, satNextV φ.clauses.length i]
            else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i])]).length =
      4 * φ.clauses.length := by
    rw [List.length_map, List.length_range, satEdgMid_len]; omega
  rw [getD_append_right _ _ (by rw [List.length_append, hlen]; omega), List.length_append, hlen]
  have hsub : v - 4 * φ.clauses.length = (v - 4 * φ.clauses.length - 1) + 1 := by omega
  rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
  split_ifs <;> rfl

private theorem satGameOfNorm_probs_lit (φ : Norm3CNF) {i r : ℕ}
    (hi : i < φ.clauses.length) (hr : r < 3) :
    (satGameOfNorm φ).probs.getD (φ.clauses.length + 3 * i + r) [] =
      let l := (φ.clauses.getD i tautClause3).litAt r
      if l.2 then twoHalfRow (4 * φ.clauses.length + φ.numVars + 3)
          (4 * φ.clauses.length + 3 + l.1) (satNextV φ.clauses.length i)
      else List.replicate (4 * φ.clauses.length + φ.numVars + 3) BinRat.zero := by
  dsimp only [satGameOfNorm]
  have hsub : φ.clauses.length + 3 * i + r - φ.clauses.length = 3 * i + r := by omega
  rw [getD_append_left _ _ (by
      rw [List.length_append, List.length_replicate, satProbMid_len]; omega),
    getD_append_right _ _ (by rw [List.length_replicate]; omega), List.length_replicate, hsub]
  simpa [Clause3.litAt] using flatMap_triple_getD φ.clauses.length
    (fun j s => let l := (φ.clauses.getD j tautClause3).litAt s
      if l.2 then twoHalfRow (4 * φ.clauses.length + φ.numVars + 3)
          (4 * φ.clauses.length + 3 + l.1) (satNextV φ.clauses.length j)
      else List.replicate (4 * φ.clauses.length + φ.numVars + 3) BinRat.zero) [] hi hr

private theorem satGameOfNorm_probs_s (φ : Norm3CNF) :
    (satGameOfNorm φ).probs.getD (4 * φ.clauses.length) [] =
      twoHalfRow (4 * φ.clauses.length + φ.numVars + 3) 0 (4 * φ.clauses.length + 1) := by
  dsimp only [satGameOfNorm]
  have hlen : (List.replicate φ.clauses.length
      (List.replicate (4 * φ.clauses.length + φ.numVars + 3) BinRat.zero)).length +
      ((List.range φ.clauses.length).flatMap fun i =>
        let c := φ.clauses.getD i tautClause3
        let n := 4 * φ.clauses.length + φ.numVars + 3
        [(if c.1.2 then twoHalfRow n (4 * φ.clauses.length + 3 + c.1.1)
              (satNextV φ.clauses.length i) else List.replicate n BinRat.zero),
         (if c.2.1.2 then twoHalfRow n (4 * φ.clauses.length + 3 + c.2.1.1)
              (satNextV φ.clauses.length i) else List.replicate n BinRat.zero),
         (if c.2.2.2 then twoHalfRow n (4 * φ.clauses.length + 3 + c.2.2.1)
              (satNextV φ.clauses.length i) else List.replicate n BinRat.zero)]).length =
      4 * φ.clauses.length := by
    rw [List.length_replicate, satProbMid_len]; omega
  rw [getD_append_right _ _ (by rw [List.length_append, hlen])]
  rw [List.length_append, hlen, Nat.sub_self]; rfl

private theorem satGameOfNorm_payoffs_nonterm (φ : Norm3CNF) {v p : ℕ}
    (hv : v < 4 * φ.clauses.length + 1) (hp : p < φ.numVars + 1) :
    ((satGameOfNorm φ).payoffs.getD v []).getD p BinRat.zero = BinRat.zero := by
  have hrow : (satGameOfNorm φ).payoffs.getD v [] = List.replicate (φ.numVars + 1) BinRat.zero := by
    dsimp only [satGameOfNorm]
    rw [getD_append_left _ _ (by simp; omega), getD_append_left _ _ (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp only [hv, ↓reduceIte, Option.getD_some]
  rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp only [hp, ↓reduceIte, Option.getD_some]

private theorem satGameOfNorm_payoffs_term (φ : Norm3CNF) {v p : ℕ}
    (hv1 : 4 * φ.clauses.length + 1 ≤ v) (hv2 : v < 4 * φ.clauses.length + φ.numVars + 3)
    (hp : p < φ.numVars + 1) :
    (((satGameOfNorm φ).payoffs.getD v []).getD p BinRat.zero).val =
      if v = 4 * φ.clauses.length + 2 + p then 0 else 1 := by
  by_cases h1 : v = 4 * φ.clauses.length + 1
  · have hrow : (satGameOfNorm φ).payoffs.getD v [] =
        List.replicate (φ.numVars + 1) BinRat.one := by
      dsimp only [satGameOfNorm]
      rw [getD_append_left _ _ (by simp; omega), getD_append_right _ _ (by simp; omega),
        List.length_replicate, h1, Nat.sub_self]; rfl
    rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    have hne : v ≠ 4 * φ.clauses.length + 2 + p := by omega
    simp only [hp, ↓reduceIte, Option.getD_some, hne, BinRat.val_one]
  · by_cases h2 : v = 4 * φ.clauses.length + 2
    · have hrow : (satGameOfNorm φ).payoffs.getD v [] =
          BinRat.zero :: List.replicate φ.numVars BinRat.one := by
        dsimp only [satGameOfNorm]
        rw [getD_append_left _ _ (by simp; omega), getD_append_right _ _ (by simp; omega),
          List.length_replicate, h2]
        have hsub : 4 * φ.clauses.length + 2 - (4 * φ.clauses.length + 1) = 1 := by omega
        rw [hsub]; rfl
      rw [hrow]
      cases p with
      | zero => simp [h2, BinRat.val_zero]
      | succ q =>
        have hq : q < φ.numVars := by omega
        have hne : v ≠ 4 * φ.clauses.length + 2 + (q + 1) := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
        simp only [hq, ↓reduceIte, Option.getD_some, hne, BinRat.val_one]
    · set x := v - (4 * φ.clauses.length + 1 + 2)
      have hx : x < φ.numVars := by omega
      have hrow : (satGameOfNorm φ).payoffs.getD v [] =
          (List.range (φ.numVars + 1)).map fun q =>
            if q = x + 1 then BinRat.zero else BinRat.one := by
        dsimp only [satGameOfNorm]
        rw [getD_append_right _ _ (by simp; omega)]
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]
        rfl
      rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
      simp only [Option.map_some, Option.getD_some]
      have hiff : (p = x + 1) ↔ (v = 4 * φ.clauses.length + 2 + p) := by omega
      by_cases hpx : p = x + 1
      · simp only [hpx, hiff.mp hpx, ↓reduceIte, BinRat.val_zero]
      · simp only [hpx, show ¬ (v = 4 * φ.clauses.length + 2 + p) from fun h => hpx (hiff.mpr h),
          ↓reduceIte, BinRat.val_one]

theorem satGameOfNorm_wellFormed {φ : Norm3CNF} (hφ : φ.Valid) :
    (satGameOfNorm φ).WellFormed := by
  have hm8 : 8 ≤ φ.clauses.length := hφ.clauses_ge
  have hk1 : 1 ≤ φ.numVars := hφ.numVars_pos
  have hcl_lt : ∀ i < φ.clauses.length, ∀ r < 3,
      ((φ.clauses.getD i tautClause3).litAt r).1 < φ.numVars := by
    intro i hi r hr
    have hmem : φ.clauses.getD i tautClause3 ∈ φ.clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    rcases hφ.vars_lt _ hmem with ⟨h0, h1, h2⟩
    unfold Clause3.litAt
    interval_cases r
    · exact h0
    · exact h1
    · exact h2
  refine
    { numVertices_pos := by dsimp [satGameOfNorm]; omega
      numPlayers_pos := by dsimp [satGameOfNorm]; omega
      init_lt := by dsimp [satGameOfNorm]; omega
      owners_len := by
        dsimp [satGameOfNorm]
        rw [List.length_append, List.length_append, List.length_replicate,
          List.length_replicate, satOwnMid_len]
        omega
      owners_lt := by
        intro o ho p rfl
        dsimp only [satGameOfNorm] at ho ⊢
        simp only [List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (⟨_, h⟩ | ⟨i, hi, h⟩) | ⟨_, h⟩
        · cases h; omega
        · have hmem : φ.clauses.getD i tautClause3 ∈ φ.clauses := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
          rcases hφ.vars_lt _ hmem with ⟨h0, h1, h2⟩
          rcases h with h | h | h
          · split_ifs at h
            cases h; omega
          · split_ifs at h
            cases h; omega
          · split_ifs at h
            cases h; omega
        · cases h
      edges_len := by
        dsimp [satGameOfNorm]
        rw [List.length_append, List.length_append, List.length_map, List.length_range,
          List.length_cons, List.length_replicate, satEdgMid_len]
        omega
      edges_lt := by
        intro r hr w hw
        dsimp only [satGameOfNorm] at hr ⊢
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_replicate] at hr
        rcases hr with (⟨i, hi, rfl⟩ | ⟨i, hi, h⟩) | (rfl | ⟨_, rfl⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> omega
        · have hnxt : satNextV φ.clauses.length i < 4 * φ.clauses.length + φ.numVars + 3 := by
            unfold satNextV; split_ifs <;> omega
          have hmem : φ.clauses.getD i tautClause3 ∈ φ.clauses := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
          rcases hφ.vars_lt _ hmem with ⟨h0, h1, h2⟩
          rcases h with rfl | rfl | rfl <;> (split_ifs at hw <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
            rcases hw with rfl | rfl <;> omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
        · exact absurd hw (List.not_mem_nil)
      probs_len := by
        dsimp [satGameOfNorm]
        rw [List.length_append, List.length_append, List.length_replicate, List.length_cons,
          List.length_replicate, satProbMid_len]
        omega
      probs_row_len := by
        intro r hr
        dsimp only [satGameOfNorm] at hr ⊢
        simp only [List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with (⟨_, rfl⟩ | ⟨i, _, h⟩) | (rfl | ⟨_, rfl⟩)
        · simp
        · rcases h with rfl | rfl | rfl <;> (split_ifs <;> simp [twoHalfRow_length])
        · simp [twoHalfRow_length]
        · simp
      probs_den_pos := by
        have hth : ∀ a b q, q ∈ twoHalfRow (4 * φ.clauses.length + φ.numVars + 3) a b →
            0 < q.den := by
          intro a b q hq
          unfold twoHalfRow at hq
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq
          split_ifs <;> decide
        intro r hr q hq
        dsimp only [satGameOfNorm] at hr
        simp only [List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with (⟨_, rfl⟩ | ⟨i, _, h⟩) | (rfl | ⟨_, rfl⟩)
        · rw [List.mem_replicate] at hq; rw [hq.2]; decide
        · rcases h with rfl | rfl | rfl <;>
            (split_ifs at hq
             · exact hth _ _ _ hq
             · rw [List.mem_replicate] at hq; rw [hq.2]; decide)
        · exact hth _ _ _ hq
        · rw [List.mem_replicate] at hq; rw [hq.2]; decide
      probs_support := ?_
      probs_sum_one := ?_
      payoffs_len := by
        dsimp [satGameOfNorm]
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
          List.length_map, List.length_range]
        omega
      payoffs_row_len := by
        intro r hr
        dsimp only [satGameOfNorm] at hr ⊢
        simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at hr
        rcases hr with (⟨_, rfl⟩ | (rfl | rfl)) | ⟨x, _, rfl⟩ <;> simp
      payoffs_valid := by
        intro r hr q hq
        dsimp only [satGameOfNorm] at hr
        simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at hr
        rcases hr with (⟨_, rfl⟩ | (rfl | rfl)) | ⟨x, _, rfl⟩
        · rw [List.mem_replicate] at hq; rw [hq.2]; decide
        · rw [List.mem_replicate] at hq; rw [hq.2]; decide
        · rcases List.mem_cons.mp hq with rfl | hq
          · decide
          · rw [List.mem_replicate] at hq; rw [hq.2]; decide
        · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq; split_ifs <;> decide
      payoffs_nonterm := ?_
      lower_len := by dsimp [satGameOfNorm]; simp
      upper_len := by dsimp [satGameOfNorm]; simp
      lower_valid := by
        intro q hq; dsimp only [satGameOfNorm] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · decide
        · rw [List.mem_replicate] at hq; rw [hq.2]; decide
      upper_valid := by
        intro q hq; dsimp only [satGameOfNorm] at hq
        rw [List.mem_replicate] at hq; rw [hq.2]; decide
      eps_den_pos := by dsimp [satGameOfNorm]; exact Nat.two_pow_pos _ }
  -- Prove `probs_support`, `probs_sum_one`, `payoffs_nonterm` using raw `ℕ`-indexed lemmas
  · intro v ho hne w hw
    have hw_lt : w.1 < 4 * φ.clauses.length + φ.numVars + 3 := w.2
    by_cases hv1 : v.1 < φ.clauses.length
    · rw [satGameOfNorm_owners_cl φ hv1] at ho; exact absurd ho (by decide)
    · by_cases hv2 : v.1 < 4 * φ.clauses.length
      · set i := (v.1 - φ.clauses.length) / 3
        set r := (v.1 - φ.clauses.length) % 3
        have hi : i < φ.clauses.length := by omega
        have hr : r < 3 := Nat.mod_lt _ (by decide)
        have hv_eq : v.1 = φ.clauses.length + 3 * i + r := by omega
        rw [hv_eq, satGameOfNorm_owners_lit φ hi hr] at ho
        have hsign : ((φ.clauses.getD i tautClause3).litAt r).2 = true := by
          cases hs : ((φ.clauses.getD i tautClause3).litAt r).2
          · rw [hs] at ho; simp at ho
          · rfl
        rw [hv_eq, satGameOfNorm_edges_lit φ hi hr] at hw
        simp only [hsign, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
        rw [hv_eq, satGameOfNorm_probs_lit φ hi hr]
        simp only [hsign, ↓reduceIte]
        rw [twoHalfRow_getD hw_lt]
        simp only [hw.1, hw.2, ↓reduceIte, BinRat.zero_num]
      · by_cases hvs : v.1 = 4 * φ.clauses.length
        · rw [hvs, satGameOfNorm_edges_s φ] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
          rw [hvs, satGameOfNorm_probs_s φ, twoHalfRow_getD hw_lt]
          simp only [hw.1, hw.2, ↓reduceIte, BinRat.zero_num]
        · exact absurd (satGameOfNorm_edges_term φ (by omega)) hne
  · intro v ho hne
    by_cases hv1 : v.1 < φ.clauses.length
    · rw [satGameOfNorm_owners_cl φ hv1] at ho; exact absurd ho (by decide)
    · by_cases hv2 : v.1 < 4 * φ.clauses.length
      · set i := (v.1 - φ.clauses.length) / 3
        set r := (v.1 - φ.clauses.length) % 3
        have hi : i < φ.clauses.length := by omega
        have hr : r < 3 := Nat.mod_lt _ (by decide)
        have hv_eq : v.1 = φ.clauses.length + 3 * i + r := by omega
        rw [hv_eq, satGameOfNorm_owners_lit φ hi hr] at ho
        have hsign : ((φ.clauses.getD i tautClause3).litAt r).2 = true := by
          cases hs : ((φ.clauses.getD i tautClause3).litAt r).2
          · rw [hs] at ho; simp at ho
          · rfl
        have hlt_x := hcl_lt i hi r hr
        have hnxt_le : satNextV φ.clauses.length i ≤ 4 * φ.clauses.length := by
          unfold satNextV; split_ifs <;> omega
        rw [hv_eq, satGameOfNorm_probs_lit φ hi hr]
        simp only [hsign, ↓reduceIte]
        change ∑ w : Fin (4 * φ.clauses.length + φ.numVars + 3),
          ((twoHalfRow (4 * φ.clauses.length + φ.numVars + 3)
            (4 * φ.clauses.length + 3 + ((φ.clauses.getD i tautClause3).litAt r).1)
            (satNextV φ.clauses.length i)).getD w.1 BinRat.zero).val = 1
        exact twoHalfRow_sum_one (by omega) (by omega) (by omega)
      · by_cases hvs : v.1 = 4 * φ.clauses.length
        · rw [hvs, satGameOfNorm_probs_s φ]
          change ∑ w : Fin (4 * φ.clauses.length + φ.numVars + 3),
            ((twoHalfRow (4 * φ.clauses.length + φ.numVars + 3) 0
              (4 * φ.clauses.length + 1)).getD w.1 BinRat.zero).val = 1
          exact twoHalfRow_sum_one (by omega) (by omega) (by omega)
        · exact absurd (satGameOfNorm_edges_term φ (by omega)) hne
  · intro v hne p
    have hv_lt : v.1 < 4 * φ.clauses.length + 1 := by
      by_contra hge
      exact hne (satGameOfNorm_edges_term φ (by omega))
    have hp_lt : p.1 < φ.numVars + 1 := p.2
    rw [satGameOfNorm_payoffs_nonterm φ hv_lt hp_lt]; rfl

/-! ### Named vertex constructors and lookup lemmas for `satGameOfNorm φ` -/

/-- Clause vertex `C_i` (`0 ≤ i < m`). -/
@[expose] def satClV {φ : Norm3CNF} (i : Fin φ.clauses.length) :
    Fin (satGameOfNorm φ).numVertices :=
  ⟨i.1, by dsimp [satGameOfNorm]; omega⟩

/-- Literal vertex `(C_i, r)` (`0 ≤ i < m`, `r < 3`). -/
@[expose] def satLitV {φ : Norm3CNF} (i : Fin φ.clauses.length) (r : Fin 3) :
    Fin (satGameOfNorm φ).numVertices :=
  ⟨φ.clauses.length + 3 * i.1 + r.1, by dsimp [satGameOfNorm]; omega⟩

/-- Stochastic restart vertex `s = 4m`. -/
@[expose] def satSV (φ : Norm3CNF) : Fin (satGameOfNorm φ).numVertices :=
  ⟨4 * φ.clauses.length, by dsimp [satGameOfNorm]; omega⟩

/-- Terminal vertex `t = 4m + 1` paying `1` to all players. -/
@[expose] def satTAllV (φ : Norm3CNF) : Fin (satGameOfNorm φ).numVertices :=
  ⟨4 * φ.clauses.length + 1, by dsimp [satGameOfNorm]; omega⟩

/-- Terminal vertex `t_solver = 4m + 2` paying `0` to Solver. -/
@[expose] def satTSolverV (φ : Norm3CNF) : Fin (satGameOfNorm φ).numVertices :=
  ⟨4 * φ.clauses.length + 2, by dsimp [satGameOfNorm]; omega⟩

/-- Terminal vertex `t_x = 4m + 3 + x` paying `0` to player `x + 1`. -/
@[expose] def satTVarV {φ : Norm3CNF} (x : Fin φ.numVars) : Fin (satGameOfNorm φ).numVertices :=
  ⟨4 * φ.clauses.length + 3 + x.1, by dsimp [satGameOfNorm]; omega⟩

/-- Next vertex `C_{i+1}` (or `s` when `i + 1 = m`). -/
@[expose] def satNextFin {φ : Norm3CNF} (i : Fin φ.clauses.length) :
    Fin (satGameOfNorm φ).numVertices :=
  if h : i.1 + 1 < φ.clauses.length then satClV ⟨i.1 + 1, h⟩ else satSV φ

/-- Solver player index `0`. -/
@[expose] def satSolverPl (φ : Norm3CNF) : Fin (satGameOfNorm φ).numPlayers :=
  ⟨0, by dsimp [satGameOfNorm]; omega⟩

/-- Variable player index `x + 1`. -/
@[expose] def satVarPl {φ : Norm3CNF} (x : Fin φ.numVars) : Fin (satGameOfNorm φ).numPlayers :=
  ⟨x.1 + 1, by dsimp [satGameOfNorm]; omega⟩

theorem satClV_val {φ : Norm3CNF} (i : Fin φ.clauses.length) : (satClV i).1 = i.1 := rfl
theorem satLitV_val {φ : Norm3CNF} (i : Fin φ.clauses.length) (r : Fin 3) :
    (satLitV i r).1 = φ.clauses.length + 3 * i.1 + r.1 := rfl
theorem satSV_val (φ : Norm3CNF) : (satSV φ).1 = 4 * φ.clauses.length := rfl
theorem satTAllV_val (φ : Norm3CNF) : (satTAllV φ).1 = 4 * φ.clauses.length + 1 := rfl
theorem satTSolverV_val (φ : Norm3CNF) : (satTSolverV φ).1 = 4 * φ.clauses.length + 2 := rfl
theorem satTVarV_val {φ : Norm3CNF} (x : Fin φ.numVars) :
    (satTVarV x).1 = 4 * φ.clauses.length + 3 + x.1 := rfl
theorem satNextFin_eq {φ : Norm3CNF} (i : Fin φ.clauses.length) :
    satNextFin i = if h : i.1 + 1 < φ.clauses.length then satClV ⟨i.1 + 1, h⟩ else satSV φ := rfl
theorem satSolverPl_val (φ : Norm3CNF) : (satSolverPl φ).1 = 0 := rfl
theorem satVarPl_val {φ : Norm3CNF} (x : Fin φ.numVars) : (satVarPl x).1 = x.1 + 1 := rfl

theorem satGame_clV_owner {φ : Norm3CNF} (hφ : φ.Valid) (i : Fin φ.clauses.length) :
    ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).owner (satClV i) =
      some (satSolverPl φ) := by
  rw [(satGameOfNorm φ).toStochasticGame_owner_some_iff]
  exact satGameOfNorm_owners_cl φ i.2

theorem satGame_clV_edges {φ : Norm3CNF} (hφ : φ.Valid) (i : Fin φ.clauses.length) :
    ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).edges (satClV i) =
      {satLitV i 0, satLitV i 1, satLitV i 2} := by
  rw [(satGameOfNorm φ).toStochasticGame_edges]
  ext w
  rw [GameInstance.mem_edgeFinset]
  change w.1 ∈ (satGameOfNorm φ).edges.getD i.1 [] ↔ _
  rw [satGameOfNorm_edges_cl φ i.2]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff, satLitV, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]

theorem satGame_litV_info {φ : Norm3CNF} (hφ : φ.Valid)
    (i : Fin φ.clauses.length) (r : Fin 3) :
    let hg := satGameOfNorm_wellFormed hφ
    let G := (satGameOfNorm φ).toStochasticGame hg
    let l := (φ.clauses.getD i.1 tautClause3).litAt r.1
    (l.2 = true → ∃ hx : l.1 < φ.numVars,
      G.owner (satLitV i r) = none ∧
      G.edges (satLitV i r) = {satTVarV ⟨l.1, hx⟩, satNextFin i} ∧
      (∀ w, G.prob (satLitV i r) w =
        if w = satTVarV ⟨l.1, hx⟩ then (1 : ℝ) / 2
        else if w = satNextFin i then (1 : ℝ) / 2 else 0)) ∧
    (l.2 = false → ∃ hx : l.1 < φ.numVars,
      G.owner (satLitV i r) = some (satVarPl ⟨l.1, hx⟩) ∧
      G.edges (satLitV i r) = {satTSolverV φ, satNextFin i}) := by
  have hlx : ((φ.clauses.getD i.1 tautClause3).litAt r.1).1 < φ.numVars := by
    have hmem : φ.clauses.getD i.1 tautClause3 ∈ φ.clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; exact List.getElem_mem i.2
    rcases hφ.vars_lt _ hmem with ⟨h0, h1, h2⟩
    unfold Clause3.litAt
    fin_cases r
    · exact h0
    · exact h1
    · exact h2
  have hown_raw : (satGameOfNorm φ).owners.getD (satLitV i r).1 none =
      if ((φ.clauses.getD i.1 tautClause3).litAt r.1).2 then none
      else some (((φ.clauses.getD i.1 tautClause3).litAt r.1).1 + 1) :=
    satGameOfNorm_owners_lit φ i.2 r.2
  have hedg_raw : (satGameOfNorm φ).edges.getD (satLitV i r).1 [] =
      if ((φ.clauses.getD i.1 tautClause3).litAt r.1).2 then
        [4 * φ.clauses.length + 3 + ((φ.clauses.getD i.1 tautClause3).litAt r.1).1,
          satNextV φ.clauses.length i.1]
      else [4 * φ.clauses.length + 2, satNextV φ.clauses.length i.1] :=
    satGameOfNorm_edges_lit φ i.2 r.2
  have hprob_raw : (satGameOfNorm φ).probs.getD (satLitV i r).1 [] =
      if ((φ.clauses.getD i.1 tautClause3).litAt r.1).2 then
        twoHalfRow (4 * φ.clauses.length + φ.numVars + 3)
          (4 * φ.clauses.length + 3 + ((φ.clauses.getD i.1 tautClause3).litAt r.1).1)
          (satNextV φ.clauses.length i.1)
      else List.replicate (4 * φ.clauses.length + φ.numVars + 3) BinRat.zero :=
    satGameOfNorm_probs_lit φ i.2 r.2
  have hnxt_val : (satNextFin i).1 = satNextV φ.clauses.length i.1 := by
    unfold satNextFin satNextV; split_ifs <;> rfl
  constructor
  · intro ht
    refine ⟨hlx, ?_, ?_, ?_⟩
    · rw [(satGameOfNorm φ).toStochasticGame_owner_none_iff, hown_raw, ht]; rfl
    · rw [(satGameOfNorm φ).toStochasticGame_edges]
      ext w; rw [GameInstance.mem_edgeFinset, hedg_raw, ht]
      simp [satTVarV, Fin.ext_iff, hnxt_val]
    · intro w
      have hw_lt : w.1 < 4 * φ.clauses.length + φ.numVars + 3 := w.2
      rw [(satGameOfNorm φ).toStochasticGame_prob, hown_raw, hedg_raw, hprob_raw, ht]
      simp only [↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
      rw [twoHalfRow_getD hw_lt]
      have heq1 : (w.1 = 4 * φ.clauses.length + 3 +
          ((φ.clauses.getD i.1 tautClause3).litAt r.1).1) ↔
          (w = satTVarV ⟨((φ.clauses.getD i.1 tautClause3).litAt r.1).1, hlx⟩) := by
        simp [satTVarV, Fin.ext_iff]
      have heq2 : (w.1 = satNextV φ.clauses.length i.1) ↔ (w = satNextFin i) := by
        rw [← hnxt_val, Fin.ext_iff]
      simp only [heq1, heq2]
      split_ifs <;> simp [BinRat.val_mk, BinRat.val_zero]
  · intro hf
    refine ⟨hlx, ?_, ?_⟩
    · rw [(satGameOfNorm φ).toStochasticGame_owner_some_iff, hown_raw, hf]; rfl
    · rw [(satGameOfNorm φ).toStochasticGame_edges]
      ext w; rw [GameInstance.mem_edgeFinset, hedg_raw, hf]
      simp [satTSolverV, Fin.ext_iff, hnxt_val]

theorem satGame_sV_info {φ : Norm3CNF} (hφ : φ.Valid) :
    let hg := satGameOfNorm_wellFormed hφ
    let G := (satGameOfNorm φ).toStochasticGame hg
    G.owner (satSV φ) = none ∧
    G.edges (satSV φ) = {satClV ⟨0, by have := hφ.clauses_ge; omega⟩, satTAllV φ} ∧
    (∀ w, G.prob (satSV φ) w =
      if w = satClV ⟨0, by have := hφ.clauses_ge; omega⟩ then (1 : ℝ) / 2
      else if w = satTAllV φ then (1 : ℝ) / 2 else 0) := by
  have hown_s : (satGameOfNorm φ).owners.getD (satSV φ).1 none = none :=
    satGameOfNorm_owners_ge φ le_rfl
  have hedg_s : (satGameOfNorm φ).edges.getD (satSV φ).1 [] = [0, 4 * φ.clauses.length + 1] :=
    satGameOfNorm_edges_s φ
  have hprob_s : (satGameOfNorm φ).probs.getD (satSV φ).1 [] =
      twoHalfRow (4 * φ.clauses.length + φ.numVars + 3) 0 (4 * φ.clauses.length + 1) :=
    satGameOfNorm_probs_s φ
  refine ⟨?_, ?_, ?_⟩
  · rw [(satGameOfNorm φ).toStochasticGame_owner_none_iff]; exact hown_s
  · rw [(satGameOfNorm φ).toStochasticGame_edges]
    ext w; rw [GameInstance.mem_edgeFinset, hedg_s]
    simp [satClV, satTAllV, Fin.ext_iff]
  · intro w
    have hw_lt : w.1 < 4 * φ.clauses.length + φ.numVars + 3 := w.2
    rw [(satGameOfNorm φ).toStochasticGame_prob, hown_s, hedg_s, hprob_s]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte]
    rw [twoHalfRow_getD hw_lt]
    have heq1 : (w.1 = 0) ↔ (w = satClV ⟨0, by have := hφ.clauses_ge; omega⟩) := by
      simp [satClV, Fin.ext_iff]
    have heq2 : (w.1 = 4 * φ.clauses.length + 1) ↔ (w = satTAllV φ) := by
      simp [satTAllV, Fin.ext_iff]
    simp only [heq1, heq2]
    split_ifs <;> simp [BinRat.val_mk, BinRat.val_zero]

theorem satGame_terminal_iff {φ : Norm3CNF} (hφ : φ.Valid)
    (v : Fin (satGameOfNorm φ).numVertices) :
    v ∈ ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).terminals ↔
      4 * φ.clauses.length + 1 ≤ v.1 := by
  rw [StochasticGame.mem_terminals, StochasticGame.isTerminal_iff,
    (satGameOfNorm φ).toStochasticGame_edges, ← Finset.not_nonempty_iff_eq_empty,
    GameInstance.edgeFinset_nonempty_iff (satGameOfNorm_wellFormed hφ), not_not]
  constructor
  · intro hnil
    by_contra hlt
    push Not at hlt
    by_cases hv1 : v.1 < φ.clauses.length
    · rw [satGameOfNorm_edges_cl φ hv1] at hnil; simp at hnil
    · by_cases hv2 : v.1 < 4 * φ.clauses.length
      · set i := (v.1 - φ.clauses.length) / 3
        set r := (v.1 - φ.clauses.length) % 3
        have hi : i < φ.clauses.length := by omega
        have hr : r < 3 := Nat.mod_lt _ (by decide)
        have hveq : v.1 = φ.clauses.length + 3 * i + r := by omega
        rw [hveq, satGameOfNorm_edges_lit φ hi hr] at hnil
        dsimp only at hnil; split_ifs at hnil
      · have hvs : v.1 = 4 * φ.clauses.length := by omega
        rw [hvs, satGameOfNorm_edges_s φ] at hnil; simp at hnil
  · intro hge
    exact satGameOfNorm_edges_term φ hge

theorem satGame_owner_none_of_ge {φ : Norm3CNF} (hφ : φ.Valid)
    (v : Fin (satGameOfNorm φ).numVertices) (hv : 4 * φ.clauses.length ≤ v.1) :
    ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).owner v = none := by
  rw [(satGameOfNorm φ).toStochasticGame_owner_none_iff]
  exact satGameOfNorm_owners_ge φ hv

theorem satGame_terminal_payoff {φ : Norm3CNF} (hφ : φ.Valid)
    (v : Fin (satGameOfNorm φ).numVertices) (hv : 4 * φ.clauses.length + 1 ≤ v.1)
    (p : Fin (satGameOfNorm φ).numPlayers) :
    ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).payoff v p =
      if v.1 = 4 * φ.clauses.length + 2 + p.1 then 0 else 1 := by
  rw [(satGameOfNorm φ).toStochasticGame_payoff]
  exact satGameOfNorm_payoffs_term φ hv v.2 p.2

end Papers.arxiv_2508_15356
