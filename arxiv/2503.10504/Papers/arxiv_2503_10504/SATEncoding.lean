module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Amadou Keita, Brett Stevens,
   "Myrvold's Results on Orthogonal Triples of 10 × 10 Latin Squares: A SAT Investigation",
   arXiv:2503.10504v2, https://arxiv.org/abs/2503.10504, DOI: https://doi.org/10.37236/13960.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2503_10504.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Propositional SAT Encodings and Myrvold Coloured TRP Soundness and Completeness

Propositional CNF encodings, cardinality constraints, Bailleux–Boufkhad totalizer circuits, clause
counts, and soundness/completeness equivalences for `arXiv:2503.10504v2` under standard Lean axioms
(`SatLit`/`SatClause`/`SatCNF`, `impClause`, `cardEqConstraint`, `totalizerEqCNF`,
`latinPairwiseCNF`, `latinTotalizerCNF`, `directTRPCNF`, `compTRPTernaryCNF`,
`zhangOrthoCNF`/`zhangPhiSquare`, `MyrvoldSATVar`, `MyrvoldSATSpec`, and `myrvoldTotalizerCNF`).

## Main declarations

- `Papers.«arxiv-2503.10504».SatLit`, `Papers.«arxiv-2503.10504».SatClause`,
  `Papers.«arxiv-2503.10504».SatCNF`, `Papers.«arxiv-2503.10504».impClause`,
  `Papers.«arxiv-2503.10504».cardEqConstraint`,
  `Papers.«arxiv-2503.10504».totalizerEqCNF`,
  `Papers.«arxiv-2503.10504».exists_totalizerEqCNF_iff_cardEqConstraint`
- `Papers.«arxiv-2503.10504».latinPairwiseCNF`, `Papers.«arxiv-2503.10504».length_latinPairwiseCNF`,
  `Papers.«arxiv-2503.10504».eval_latinPairwiseCNF_iff_existsUnique_latinSquare`,
  `Papers.«arxiv-2503.10504».latinTotalizerCNF`,
  `Papers.«arxiv-2503.10504».exists_latinTotalizerCNF_iff_existsUnique_latinSquare`
- `Papers.«arxiv-2503.10504».directTRPCNF`, `Papers.«arxiv-2503.10504».compTRPTernaryCNF`,
  `Papers.«arxiv-2503.10504».eval_compTRPTernaryCNF_eq_eval_primary`,
  `Papers.«arxiv-2503.10504».exists_compTRPTernaryCNF_iff_isTRP`
- `Papers.«arxiv-2503.10504».zhangOrthoCNF`, `Papers.«arxiv-2503.10504».zhangPhiSquare`,
  `Papers.«arxiv-2503.10504».exists_zhangOrthoCNF_iff_orthogonal`
- `Papers.«arxiv-2503.10504».MyrvoldSATVar`, `Papers.«arxiv-2503.10504».MyrvoldSATSpec`,
  `Papers.«arxiv-2503.10504».colourCardTotalizerCNF`,
  `Papers.«arxiv-2503.10504».myrvoldTotalizerCNF`,
  `Papers.«arxiv-2503.10504».exists_satisfying_myrvoldSATSpec_iff`,
  `Papers.«arxiv-2503.10504».satisfiable_myrvoldTotalizerCNF_iff`

## Source correspondence
- `main-arxiv.tex` (`arXiv:2503.10504v2`): Sections 2.3 (lines
  394–416), 4.1 (lines 812–835), 4.2 (lines 836–902), and 4.3–4.5 (lines 903–1025, 1193–1223).
-/

public section
namespace Papers.arxiv_2503_10504

open LatinSquare

/-! ### Propositional CNF formulas, implication clauses, and cardinality constraints -/
/-- A propositional literal over variable type `V`: either `pos v` or `neg v`. -/
inductive SatLit (V : Type*) : Type _ | pos (v : V) | neg (v : V) deriving DecidableEq, Repr
/-- A propositional clause is a disjunction of literals, represented as a list. -/
abbrev SatClause (V : Type*) := List (SatLit V)
/-- A propositional formula in conjunctive normal form (CNF) is a conjunction of clauses. -/
abbrev SatCNF (V : Type*) := List (SatClause V)

section SatAPI
variable {α V W : Type*}
/-- Truth value of a literal `l : SatLit V` under Boolean assignment `σ : V → Bool`. -/
def SatLit.eval : SatLit V → (V → Bool) → Bool | .pos v, σ => σ v | .neg v, σ => !(σ v)
@[simp] lemma SatLit.eval_pos (v : V) (σ : V → Bool) : (pos v).eval σ = σ v := by rfl
@[simp] lemma SatLit.eval_neg (v : V) (σ : V → Bool) : (neg v).eval σ = !(σ v) := by rfl
/-- Literal negation eliminating double negations (`pos v ↦ neg v`, `neg v ↦ pos v`). -/
def SatLit.negate : SatLit V → SatLit V | .pos v => .neg v | .neg v => .pos v
/-- Negating a literal flips its truth value under every assignment. -/
@[simp] theorem eval_negate (l : SatLit V) (σ : V → Bool) : (l.negate).eval σ = !(l.eval σ) := by
  cases l <;> simp [SatLit.negate]
/-- Disjunctive evaluation of a clause `c : SatClause V` under assignment `σ : V → Bool`. -/
def SatClause.eval (c : SatClause V) (σ : V → Bool) : Bool := c.any (·.eval σ)
/-- A clause evaluates to `true` iff at least one of its literals evaluates to `true`. -/
theorem SatClause.eval_eq_true_iff {c : SatClause V} {σ : V → Bool} :
    c.eval σ = true ↔ ∃ l ∈ c, l.eval σ = true := List.any_eq_true
@[simp] lemma SatClause.eval_nil (σ : V → Bool) : SatClause.eval [] σ = false := by rfl
@[simp] lemma SatClause.eval_cons (l : SatLit V) (c : List (SatLit V)) (σ : V → Bool) :
    SatClause.eval (l :: c) σ = (l.eval σ || SatClause.eval c σ) := by rfl
@[simp] lemma SatClause.eval_append (c₁ c₂ : List (SatLit V)) (σ : V → Bool) :
    SatClause.eval (c₁ ++ c₂) σ = (SatClause.eval c₁ σ || SatClause.eval c₂ σ) := List.any_append
@[simp] lemma SatClause.eval_map_eq_true (l : List α) (f : α → SatLit V) (σ : V → Bool) :
    SatClause.eval (l.map f) σ = true ↔ ∃ a ∈ l, (f a).eval σ = true := by simp [SatClause.eval]
/-- Conjunctive evaluation of a CNF formula `φ : SatCNF V` under assignment `σ : V → Bool`. -/
def SatCNF.eval (φ : SatCNF V) (σ : V → Bool) : Bool := φ.all (SatClause.eval · σ)
/-- A CNF formula evaluates to `true` iff every clause in it evaluates to `true`. -/
theorem SatCNF.eval_eq_true_iff {φ : SatCNF V} {σ : V → Bool} :
    φ.eval σ = true ↔ ∀ c ∈ φ, c.eval σ = true := List.all_eq_true
@[simp] lemma SatCNF.eval_nil (σ : V → Bool) : SatCNF.eval [] σ = true := by rfl
@[simp] lemma SatCNF.eval_cons (c : SatClause V) (φ : List (SatClause V)) (σ : V → Bool) :
    SatCNF.eval (c :: φ) σ = (SatClause.eval c σ && SatCNF.eval φ σ) := by rfl
@[simp] lemma SatCNF.eval_append (φ₁ φ₂ : List (SatClause V)) (σ : V → Bool) :
    SatCNF.eval (φ₁ ++ φ₂) σ = (SatCNF.eval φ₁ σ && SatCNF.eval φ₂ σ) := List.all_append
@[simp] lemma SatCNF.eval_flatMap_eq_true (l : List α) (f : α → SatCNF V) (σ : V → Bool) :
    SatCNF.eval (l.flatMap f) σ = true ↔ ∀ a ∈ l, (f a).eval σ = true := by simp [SatCNF.eval]
@[simp] lemma SatCNF.eval_map_eq_true (l : List α) (f : α → SatClause V) (σ : V → Bool) :
    SatCNF.eval (l.map f) σ = true ↔ ∀ a ∈ l, (f a).eval σ = true := by simp [SatCNF.eval]
/-- A CNF formula `φ : SatCNF V` is satisfiable when some assignment evaluates it to `true`. -/
def SatCNF.Satisfiable (φ : SatCNF V) : Prop := ∃ σ : V → Bool, φ.eval σ = true
@[simp] lemma SatCNF.satisfiable_iff {φ : SatCNF V} :
    φ.Satisfiable ↔ ∃ σ : V → Bool, φ.eval σ = true := by rfl
/-- Rename variables inside a literal along `f : V → W`. -/
def SatLit.map (f : V → W) : SatLit V → SatLit W | .pos v => .pos (f v) | .neg v => .neg (f v)
@[simp] lemma SatLit.eval_map (f : V → W) (l : SatLit V) (σ : W → Bool) :
    (l.map f).eval σ = l.eval (σ ∘ f) := by cases l <;> rfl
/-- Rename variables across every clause of a CNF formula along `f : V → W`. -/
def SatCNF.mapVars (f : V → W) (φ : SatCNF V) : SatCNF W := φ.map (·.map (SatLit.map f))
@[simp] lemma SatCNF.eval_mapVars (f : V → W) (φ : SatCNF V) (σ : W → Bool) :
    (SatCNF.mapVars f φ).eval σ = φ.eval (σ ∘ f) := by
  simp [SatCNF.mapVars, SatCNF.eval, SatClause.eval, List.all_map, List.any_map,
    Function.comp_def]
/-- Clause shorthand `(⋀_{a ∈ ants} a) → (⋁_{b ∈ conseqs} b)` as `ants.map negate ++ conseqs`. -/
def impClause (ants conseqs : List (SatLit V)) : SatClause V := ants.map SatLit.negate ++ conseqs
@[simp] lemma length_impClause (ants conseqs : List (SatLit V)) :
    (impClause ants conseqs).length = ants.length + conseqs.length := by simp [impClause]
/-- `impClause ants conseqs` holds iff truth of all `ants` implies truth of one of `conseqs`. -/
@[simp] theorem eval_impClause_eq_true_iff (ants conseqs : List (SatLit V)) (σ : V → Bool) :
    (impClause ants conseqs).eval σ = true ↔
      ((∀ a ∈ ants, a.eval σ = true) → ∃ b ∈ conseqs, b.eval σ = true) := by
  simp [impClause, SatClause.eval_eq_true_iff, imp_iff_not_or]
/-- Exact Boolean cardinality constraint `∑_{v ∈ vars} σ(v) = r`. -/
def cardEqConstraint (vars : List V) (r : ℕ) (σ : V → Bool) : Prop := vars.countP σ = r
@[simp] lemma cardEqConstraint_iff {vars : List V} {r : ℕ} {σ : V → Bool} :
    cardEqConstraint vars r σ ↔ vars.countP σ = r := by rfl
end SatAPI
/-! ### Bailleux–Boufkhad (2003) totalizer CNF cardinality encoding -/
/-- Auxiliary unary-counter wire identifier `(path, k)` inside a Bailleux–Boufkhad totalizer tree,
representing `count ≥ k + 1` at the internal node addressed by `path`. -/
abbrev TotalizerAux : Type := List Bool × ℕ

/-- Binary summation tree over input variables `V` for the Bailleux–Boufkhad totalizer. -/
inductive TotalizerTree (V : Type*) : Type _
  | leaf (v : V)
  | node (left right : TotalizerTree V)
  deriving DecidableEq, Repr

section Totalizer
variable {V : Type*}

/-- Leaf variable list of a `TotalizerTree`. -/
def TotalizerTree.leaves : TotalizerTree V → List V
  | .leaf v => [v]
  | .node l r => l.leaves ++ r.leaves

/-- Number of leaves (and unary output wires) of a `TotalizerTree`. -/
def TotalizerTree.size : TotalizerTree V → ℕ
  | .leaf _ => 1
  | .node l r => l.size + r.size

lemma TotalizerTree.size_pos (t : TotalizerTree V) : 0 < t.size := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | node _ _ ihl _ => simp [TotalizerTree.size]; omega

lemma TotalizerTree.size_eq_length_leaves (t : TotalizerTree V) : t.size = t.leaves.length := by
  induction t with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [TotalizerTree.size, TotalizerTree.leaves, ihl, ihr]

/-- Balanced `TotalizerTree` built from a non-empty variable list `vars`. -/
def TotalizerTree.ofList : (vars : List V) → vars ≠ [] → TotalizerTree V
  | [v], _ => .leaf v
  | v₁ :: v₂ :: rest, _ =>
    let xs := v₁ :: v₂ :: rest
    let mid := xs.length / 2
    .node
      (ofList (xs.take mid) fun ht ↦ by
        have hlen := congrArg List.length ht
        simp only [List.length_take, List.length_nil] at hlen
        dsimp [mid, xs] at hlen; omega)
      (ofList (xs.drop mid) fun hd ↦ by
        have hlen := congrArg List.length hd
        simp only [List.length_drop, List.length_nil] at hlen
        dsimp [mid, xs] at hlen; omega)
termination_by vars => vars.length
decreasing_by
  · simp; omega
  · simp; omega

lemma TotalizerTree.leaves_ofList :
    ∀ (vars : List V) (h : vars ≠ []), (TotalizerTree.ofList vars h).leaves = vars
  | [v], h => by simp [TotalizerTree.ofList, TotalizerTree.leaves]
  | v₁ :: v₂ :: rest, h => by
    let xs := v₁ :: v₂ :: rest
    let mid := xs.length / 2
    rw [TotalizerTree.ofList, TotalizerTree.leaves,
      TotalizerTree.leaves_ofList (xs.take mid) _, TotalizerTree.leaves_ofList (xs.drop mid) _]
    exact List.take_append_drop mid xs
termination_by vars => vars.length
decreasing_by
  · simp; omega
  · simp; omega

/-- Root unary output wire of `t` at 0-based index `k` (encoding `count ≥ k + 1`). -/
def TotalizerTree.outVar : TotalizerTree V → ℕ → V ⊕ TotalizerAux
  | .leaf v, _ => .inl v
  | .node _ _, k => .inr ([], k)

private def liftTotalizerVar (b : Bool) : V ⊕ TotalizerAux → V ⊕ TotalizerAux :=
  Sum.map id fun (q, k) ↦ (b :: q, k)

private def totalizerMergeLower (l r : TotalizerTree V) : SatCNF (V ⊕ TotalizerAux) :=
  (List.range (l.size + 1)).flatMap fun i ↦
    (List.range (r.size + 1)).flatMap fun j ↦
      if 0 < i + j then
        let antL := if i = 0 then [] else [.pos (liftTotalizerVar false (l.outVar (i - 1)))]
        let antR := if j = 0 then [] else [.pos (liftTotalizerVar true (r.outVar (j - 1)))]
        [impClause (antL ++ antR) [.pos (.inr ([], i + j - 1))]]
      else []

private def totalizerMergeUpper (l r : TotalizerTree V) : SatCNF (V ⊕ TotalizerAux) :=
  (List.range (l.size + 1)).flatMap fun i ↦
    (List.range (r.size + 1)).flatMap fun j ↦
      if i + j < l.size + r.size then
        let antL := if i < l.size then [.neg (liftTotalizerVar false (l.outVar i))] else []
        let antR := if j < r.size then [.neg (liftTotalizerVar true (r.outVar j))] else []
        [impClause (antL ++ antR) [.neg (.inr ([], i + j))]]
      else []

/-- Bailleux–Boufkhad unary-adder clauses at an internal node `(l, r)`. -/
def totalizerMergeCNF (l r : TotalizerTree V) : SatCNF (V ⊕ TotalizerAux) :=
  totalizerMergeLower l r ++ totalizerMergeUpper l r

/-- Full Bailleux–Boufkhad totalizer circuit CNF for a `TotalizerTree V`. -/
def TotalizerTree.cnf : TotalizerTree V → SatCNF (V ⊕ TotalizerAux)
  | .leaf _ => []
  | .node l r =>
    l.cnf.mapVars (liftTotalizerVar false) ++
      r.cnf.mapVars (liftTotalizerVar true) ++
      totalizerMergeCNF l r

/-- Canonical auxiliary wire assignment `count ≥ k + 1` for `TotalizerTree.cnf`. -/
def TotalizerTree.auxAssign : TotalizerTree V → (V → Bool) → TotalizerAux → Bool
  | .leaf _, _, _ => false
  | .node l r, σ, (q, k) =>
    match q with
    | [] => decide (k < l.leaves.countP σ + r.leaves.countP σ)
    | false :: q' => l.auxAssign σ (q', k)
    | true :: q' => r.auxAssign σ (q', k)

private lemma comp_liftTotalizerVar_auxAssign (l r : TotalizerTree V) (σ : V → Bool) :
    (Sum.elim σ ((TotalizerTree.node l r).auxAssign σ) ∘ liftTotalizerVar false =
        Sum.elim σ (l.auxAssign σ)) ∧
      (Sum.elim σ ((TotalizerTree.node l r).auxAssign σ) ∘ liftTotalizerVar true =
        Sum.elim σ (r.auxAssign σ)) := by
  constructor <;> funext x <;> rcases x with v | ⟨q, k⟩ <;> rfl

private lemma eval_totalizerMergeLower_eq_true_iff (l r : TotalizerTree V)
    (τ : V ⊕ TotalizerAux → Bool) :
    (totalizerMergeLower l r).eval τ = true ↔
      ∀ i ≤ l.size, ∀ j ≤ r.size, 0 < i + j →
        (i = 0 ∨ τ (liftTotalizerVar false (l.outVar (i - 1))) = true) →
        (j = 0 ∨ τ (liftTotalizerVar true (r.outVar (j - 1))) = true) →
        τ (.inr ([], i + j - 1)) = true := by
  simp only [totalizerMergeLower, SatCNF.eval_flatMap_eq_true, List.mem_range, Nat.lt_succ_iff]
  refine ⟨fun h i hi j hj hij hi' hj' ↦ ?_, fun h i hi j hj ↦ ?_⟩
  · have hc := h i hi j hj
    simp only [hij, ↓reduceIte, SatCNF.eval_cons, SatCNF.eval_nil, Bool.and_true,
      eval_impClause_eq_true_iff] at hc
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · subst hi0
      simp only [↓reduceIte, hj0, List.nil_append, List.mem_singleton, forall_eq,
        SatLit.eval_pos, exists_eq_left] at hc
      exact hc (hj'.resolve_left hj0)
    · subst hj0
      simp only [hi0, ↓reduceIte, List.append_nil, List.mem_singleton, forall_eq,
        SatLit.eval_pos, exists_eq_left] at hc
      exact hc (hi'.resolve_left hi0)
    · simp only [hi0, ↓reduceIte, hj0, List.mem_append, List.mem_singleton, SatLit.eval_pos,
        exists_eq_left] at hc
      exact hc fun a ha ↦ ha.elim (fun e ↦ e ▸ hi'.resolve_left hi0)
        (fun e ↦ e ▸ hj'.resolve_left hj0)
  · by_cases hij : 0 < i + j
    · by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      · omega
      · simpa [hi0, hj0, Nat.pos_of_ne_zero hj0] using
          fun hr ↦ h i hi j hj hij (Or.inl hi0) (Or.inr hr)
      · simpa [hi0, hj0, Nat.pos_of_ne_zero hi0] using
          fun hl ↦ h i hi j hj hij (Or.inr hl) (Or.inl hj0)
      · simpa [hij, hi0, hj0] using fun hl hr ↦ h i hi j hj hij (Or.inr hl) (Or.inr hr)
    · simp [hij]

private lemma eval_totalizerMergeUpper_eq_true_iff (l r : TotalizerTree V)
    (τ : V ⊕ TotalizerAux → Bool) :
    (totalizerMergeUpper l r).eval τ = true ↔
      ∀ i ≤ l.size, ∀ j ≤ r.size, i + j < l.size + r.size →
        (l.size ≤ i ∨ τ (liftTotalizerVar false (l.outVar i)) = false) →
        (r.size ≤ j ∨ τ (liftTotalizerVar true (r.outVar j)) = false) →
        τ (.inr ([], i + j)) = false := by
  simp only [totalizerMergeUpper, SatCNF.eval_flatMap_eq_true, List.mem_range, Nat.lt_succ_iff]
  refine ⟨fun h i hi j hj hij hi' hj' ↦ ?_, fun h i hi j hj ↦ ?_⟩
  · have hc := h i hi j hj
    simp only [hij, ↓reduceIte, SatCNF.eval_cons, SatCNF.eval_nil, Bool.and_true,
      eval_impClause_eq_true_iff] at hc
    by_cases hilt : i < l.size <;> by_cases hjlt : j < r.size
    · simp only [hilt, ↓reduceIte, hjlt, List.mem_append, List.mem_singleton, SatLit.eval_neg,
        Bool.not_eq_true', exists_eq_left] at hc
      exact hc fun a ha ↦ ha.elim
        (fun e ↦ by simpa [e] using hi'.resolve_left (Nat.not_le.mpr hilt))
        (fun e ↦ by simpa [e] using hj'.resolve_left (Nat.not_le.mpr hjlt))
    · simp only [hilt, ↓reduceIte, hjlt, List.append_nil, List.mem_singleton, forall_eq,
        SatLit.eval_neg, Bool.not_eq_true', exists_eq_left] at hc
      exact hc (hi'.resolve_left (Nat.not_le.mpr hilt))
    · simp only [hilt, ↓reduceIte, hjlt, List.nil_append, List.mem_singleton, forall_eq,
        SatLit.eval_neg, Bool.not_eq_true', exists_eq_left] at hc
      exact hc (hj'.resolve_left (Nat.not_le.mpr hjlt))
    · omega
  · by_cases hij : i + j < l.size + r.size
    · by_cases hilt : i < l.size <;> by_cases hjlt : j < r.size
      · simpa [hij, hilt, hjlt] using fun hl hr ↦ h i hi j hj hij (Or.inr hl) (Or.inr hr)
      · simpa [hij, hilt, hjlt] using
          fun hl ↦ h i hi j hj hij (Or.inr hl) (Or.inl (Nat.le_of_not_lt hjlt))
      · simpa [hij, hilt, hjlt] using
          fun hr ↦ h i hi j hj hij (Or.inl (Nat.le_of_not_lt hilt)) (Or.inr hr)
      · omega
    · simp [hij]

lemma eval_totalizerTreeCNF_outVar :
    ∀ (t : TotalizerTree V) (τ : V ⊕ TotalizerAux → Bool),
      t.cnf.eval τ = true → ∀ {k : ℕ}, k < t.size →
        τ (t.outVar k) = decide (k < t.leaves.countP (τ ∘ Sum.inl))
  | .leaf v, τ, _, k, hk => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    cases hσ : τ (.inl v) <;> simp [TotalizerTree.outVar, TotalizerTree.leaves, hσ]
  | .node l r, τ, h, k, hk => by
    simp only [TotalizerTree.cnf, totalizerMergeCNF, SatCNF.eval_append, Bool.and_eq_true,
      SatCNF.eval_mapVars] at h
    rcases h with ⟨⟨hl, hr⟩, hlow, hupp⟩
    have ihL : ∀ {m}, m < l.size →
        τ (liftTotalizerVar false (l.outVar m)) = decide (m < l.leaves.countP (τ ∘ Sum.inl)) :=
      fun hm ↦ eval_totalizerTreeCNF_outVar l (τ ∘ liftTotalizerVar false) hl hm
    have ihR : ∀ {m}, m < r.size →
        τ (liftTotalizerVar true (r.outVar m)) = decide (m < r.leaves.countP (τ ∘ Sum.inl)) :=
      fun hm ↦ eval_totalizerTreeCNF_outVar r (τ ∘ liftTotalizerVar true) hr hm
    set c₁ := l.leaves.countP (τ ∘ Sum.inl)
    set c₂ := r.leaves.countP (τ ∘ Sum.inl)
    have hc₁ : c₁ ≤ l.size := by rw [l.size_eq_length_leaves]; exact List.countP_le_length
    have hc₂ : c₂ ≤ r.size := by rw [r.size_eq_length_leaves]; exact List.countP_le_length
    have hcnt : (TotalizerTree.node l r).leaves.countP (τ ∘ Sum.inl) = c₁ + c₂ := by
      simp [TotalizerTree.leaves, List.countP_append, c₁, c₂]
    rw [TotalizerTree.outVar, hcnt]
    by_cases hlt : k < c₁ + c₂
    · rw [decide_eq_true hlt]
      let i := min (k + 1) c₁
      let j := k + 1 - i
      have hi : i ≤ l.size := (min_le_right _ _).trans hc₁
      have hj : j ≤ r.size := by dsimp [i, j]; omega
      have hij : 0 < i + j := by dsimp [i, j]; omega
      have hij_eq : i + j - 1 = k := by dsimp [i, j]; omega
      rw [← hij_eq]
      refine (eval_totalizerMergeLower_eq_true_iff l r τ).mp hlow i hi j hj hij ?_ ?_
      · by_cases h0 : i = 0
        · exact Or.inl h0
        · right
          have hilt : i - 1 < l.size := by dsimp [i] at *; omega
          rw [ihL hilt, decide_eq_true_eq]
          dsimp [i] at *; omega
      · by_cases h0 : j = 0
        · exact Or.inl h0
        · right
          have hjlt : j - 1 < r.size := by dsimp [i, j] at *; omega
          rw [ihR hjlt, decide_eq_true_eq]
          dsimp [i, j] at *; omega
    · rw [decide_eq_false hlt]
      have hk_size : k < l.size + r.size := hk
      let i := min (k - c₂) l.size
      let j := k - i
      have hi : i ≤ l.size := min_le_right _ _
      have hj : j ≤ r.size := by dsimp [i, j]; omega
      have hij : i + j < l.size + r.size := by dsimp [i, j]; omega
      have hij_eq : i + j = k := by dsimp [i, j]; omega
      rw [← hij_eq]
      refine (eval_totalizerMergeUpper_eq_true_iff l r τ).mp hupp i hi j hj hij ?_ ?_
      · by_cases hlt' : i < l.size
        · right
          rw [ihL hlt', decide_eq_false_iff_not]
          dsimp [i] at *; omega
        · exact Or.inl (Nat.le_of_not_lt hlt')
      · by_cases hlt' : j < r.size
        · right
          rw [ihR hlt', decide_eq_false_iff_not]
          dsimp [i, j] at *; omega
        · exact Or.inl (Nat.le_of_not_lt hlt')

lemma eval_totalizerTreeCNF_auxAssign :
    ∀ (t : TotalizerTree V) (σ : V → Bool),
      t.cnf.eval (Sum.elim σ (t.auxAssign σ)) = true
  | .leaf _, _ => rfl
  | .node l r, σ => by
    simp only [TotalizerTree.cnf, totalizerMergeCNF, SatCNF.eval_append, Bool.and_eq_true,
      SatCNF.eval_mapVars]
    have ⟨hcompL, hcompR⟩ := comp_liftTotalizerVar_auxAssign l r σ
    have hsubL : Sum.elim σ (l.auxAssign σ) ∘ Sum.inl = σ := rfl
    have hsubR : Sum.elim σ (r.auxAssign σ) ∘ Sum.inl = σ := rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hcompL]; exact eval_totalizerTreeCNF_auxAssign l σ
    · rw [hcompR]; exact eval_totalizerTreeCNF_auxAssign r σ
    · rw [eval_totalizerMergeLower_eq_true_iff]
      intro i hi j hj hij hi' hj'
      have hic : i ≤ l.leaves.countP σ := by
        by_cases h0 : i = 0
        · subst h0; exact Nat.zero_le _
        · have hL := hi'.resolve_left h0
          have hi_lt : i - 1 < l.size := by omega
          have hev := eval_totalizerTreeCNF_outVar l (Sum.elim σ (l.auxAssign σ))
            (eval_totalizerTreeCNF_auxAssign l σ) hi_lt
          rw [hsubL] at hev
          change (Sum.elim σ ((TotalizerTree.node l r).auxAssign σ) ∘ liftTotalizerVar false)
            (l.outVar (i - 1)) = true at hL
          rw [hcompL, hev, decide_eq_true_eq] at hL
          omega
      have hjc : j ≤ r.leaves.countP σ := by
        by_cases h0 : j = 0
        · subst h0; exact Nat.zero_le _
        · have hR := hj'.resolve_left h0
          have hj_lt : j - 1 < r.size := by omega
          have hev := eval_totalizerTreeCNF_outVar r (Sum.elim σ (r.auxAssign σ))
            (eval_totalizerTreeCNF_auxAssign r σ) hj_lt
          rw [hsubR] at hev
          change (Sum.elim σ ((TotalizerTree.node l r).auxAssign σ) ∘ liftTotalizerVar true)
            (r.outVar (j - 1)) = true at hR
          rw [hcompR, hev, decide_eq_true_eq] at hR
          omega
      simp only [Sum.elim_inr, TotalizerTree.auxAssign, decide_eq_true_eq]
      omega
    · rw [eval_totalizerMergeUpper_eq_true_iff]
      intro i hi j hj hij hi' hj'
      have hleL : l.leaves.countP σ ≤ l.size := by
        rw [l.size_eq_length_leaves]; exact List.countP_le_length
      have hleR : r.leaves.countP σ ≤ r.size := by
        rw [r.size_eq_length_leaves]; exact List.countP_le_length
      have hic : l.leaves.countP σ ≤ i := by
        by_cases hlt : i < l.size
        · have hL := hi'.resolve_left (Nat.not_le.mpr hlt)
          have hev := eval_totalizerTreeCNF_outVar l (Sum.elim σ (l.auxAssign σ))
            (eval_totalizerTreeCNF_auxAssign l σ) hlt
          rw [hsubL] at hev
          change (Sum.elim σ ((TotalizerTree.node l r).auxAssign σ) ∘ liftTotalizerVar false)
            (l.outVar i) = false at hL
          rw [hcompL, hev, decide_eq_false_iff_not] at hL
          omega
        · omega
      have hjc : r.leaves.countP σ ≤ j := by
        by_cases hlt : j < r.size
        · have hR := hj'.resolve_left (Nat.not_le.mpr hlt)
          have hev := eval_totalizerTreeCNF_outVar r (Sum.elim σ (r.auxAssign σ))
            (eval_totalizerTreeCNF_auxAssign r σ) hlt
          rw [hsubR] at hev
          change (Sum.elim σ ((TotalizerTree.node l r).auxAssign σ) ∘ liftTotalizerVar true)
            (r.outVar j) = false at hR
          rw [hcompR, hev, decide_eq_false_iff_not] at hR
          omega
        · omega
      simp only [Sum.elim_inr, TotalizerTree.auxAssign, decide_eq_false_iff_not]
      omega

/-- Bailleux–Boufkhad (2003) totalizer CNF encoding `∑_{v ∈ vars} v = r`. -/
def totalizerEqCNF (vars : List V) (r : ℕ) : SatCNF (V ⊕ TotalizerAux) :=
  match vars with
  | [] => if r = 0 then [] else [[]]
  | v :: vs =>
    if r ≤ (v :: vs).length then
      let t := TotalizerTree.ofList (v :: vs) (List.cons_ne_nil v vs)
      t.cnf ++
        (if 0 < r then [[.pos (t.outVar (r - 1))]] else []) ++
        (if r < t.size then [[.neg (t.outVar r)]] else [])
    else [[]]

/-- Soundness and completeness of `totalizerEqCNF`: an assignment `σ : V → Bool` extends to a
satisfying assignment of `totalizerEqCNF vars r` iff `cardEqConstraint vars r σ`. -/
theorem exists_totalizerEqCNF_iff_cardEqConstraint (vars : List V) (r : ℕ) (σ : V → Bool) :
    (∃ aux : TotalizerAux → Bool, (totalizerEqCNF vars r).eval (Sum.elim σ aux) = true) ↔
      cardEqConstraint vars r σ := by
  cases vars with
  | nil =>
    by_cases hr : r = 0
    · simp [totalizerEqCNF, hr, cardEqConstraint]
    · simp [totalizerEqCNF, hr, cardEqConstraint, Ne.symm hr]
  | cons v vs =>
    by_cases hle : r ≤ (v :: vs).length
    · simp only [totalizerEqCNF, hle, ↓reduceIte, cardEqConstraint_iff]
      set t := TotalizerTree.ofList (v :: vs) (List.cons_ne_nil v vs)
      have hleaves : t.leaves = v :: vs := TotalizerTree.leaves_ofList _ _
      have hsize : t.size = (v :: vs).length := by rw [t.size_eq_length_leaves, hleaves]
      refine ⟨fun ⟨aux, hev⟩ ↦ ?_, fun hcnt ↦ ⟨t.auxAssign σ, ?_⟩⟩
      · simp only [SatCNF.eval_append, Bool.and_eq_true] at hev
        rcases hev with ⟨⟨ht, hlow⟩, hupp⟩
        have hcomp : Sum.elim σ aux ∘ Sum.inl = σ := rfl
        have hge : r ≤ (v :: vs).countP σ := by
          by_cases hr0 : 0 < r
          · simp only [hr0, ↓reduceIte, SatCNF.eval_cons, SatCNF.eval_nil, Bool.and_true,
              SatClause.eval_cons, SatLit.eval_pos, SatClause.eval_nil, Bool.or_false] at hlow
            have hlt_size : r - 1 < t.size := by omega
            have hout := eval_totalizerTreeCNF_outVar t (Sum.elim σ aux) ht hlt_size
            rw [hcomp, hleaves] at hout
            rw [hout, decide_eq_true_eq] at hlow
            omega
          · omega
        have hle' : (v :: vs).countP σ ≤ r := by
          by_cases hrt : r < t.size
          · simp only [hrt, ↓reduceIte, SatCNF.eval_cons, SatCNF.eval_nil, Bool.and_true,
              SatClause.eval_cons, SatLit.eval_neg, SatClause.eval_nil, Bool.or_false,
              Bool.not_eq_true'] at hupp
            have hout := eval_totalizerTreeCNF_outVar t (Sum.elim σ aux) ht hrt
            rw [hcomp, hleaves] at hout
            rw [hout, decide_eq_false_iff_not] at hupp
            omega
          · have : (v :: vs).countP σ ≤ (v :: vs).length := List.countP_le_length
            omega
        exact le_antisymm hle' hge
      · have hev := eval_totalizerTreeCNF_auxAssign t σ
        have hcomp : Sum.elim σ (t.auxAssign σ) ∘ Sum.inl = σ := rfl
        simp only [SatCNF.eval_append, Bool.and_eq_true]
        refine ⟨⟨hev, ?_⟩, ?_⟩
        · by_cases hr0 : 0 < r
          · have hout := eval_totalizerTreeCNF_outVar t (Sum.elim σ (t.auxAssign σ)) hev
              (by omega : r - 1 < t.size)
            rw [hcomp, hleaves, hcnt] at hout
            simp [hr0, hout, show r - 1 < r by omega]
          · simp [hr0]
        · by_cases hrt : r < t.size
          · have hout := eval_totalizerTreeCNF_outVar t (Sum.elim σ (t.auxAssign σ)) hev hrt
            rw [hcomp, hleaves, hcnt] at hout
            simp [hrt, hout]
          · simp [hrt]
    · have hcnt : (v :: vs).countP σ ≤ (v :: vs).length := List.countP_le_length
      have hne : (v :: vs).countP σ ≠ r := by omega
      simp only [List.length_cons] at hle
      simp [totalizerEqCNF, hle, cardEqConstraint_iff, hne]

/-- Conjunction of Bailleux–Boufkhad totalizer circuits for a key-indexed family of cardinality
constraints, with disjoint auxiliary variables tagged by key `id : ι`. -/
def totalizerFamilyCNF {ι : Type*} (keys : List ι) (f : ι → List V × ℕ) :
    SatCNF (V ⊕ (ι × TotalizerAux)) :=
  keys.flatMap fun id ↦ (totalizerEqCNF (f id).1 (f id).2).mapVars (Sum.map _root_.id (id, ·))

/-- Equisatisfiability of `totalizerFamilyCNF keys f` with simultaneous satisfaction of all
indexed `cardEqConstraint`s. -/
theorem exists_totalizerFamilyCNF_iff {ι : Type*} (keys : List ι) (f : ι → List V × ℕ)
    (σ : V → Bool) :
    (∃ aux : ι × TotalizerAux → Bool,
        (totalizerFamilyCNF keys f).eval (Sum.elim σ aux) = true) ↔
      ∀ id ∈ keys, cardEqConstraint (f id).1 (f id).2 σ := by
  simp only [totalizerFamilyCNF, SatCNF.eval_flatMap_eq_true, SatCNF.eval_mapVars]
  refine ⟨fun ⟨aux, h⟩ id hid ↦ (exists_totalizerEqCNF_iff_cardEqConstraint _ _ σ).mp
    ⟨fun a ↦ aux (id, a), by
      have hev := h id hid
      have hcomp : Sum.elim σ aux ∘ Sum.map _root_.id (id, ·) =
          Sum.elim σ (fun a ↦ aux (id, a)) := by
        ext x; rcases x with v | a <;> rfl
      rwa [← hcomp]⟩, fun h ↦ ?_⟩
  classical
  have hex : ∀ id : ι, ∃ aux : TotalizerAux → Bool,
      id ∈ keys → (totalizerEqCNF (f id).1 (f id).2).eval (Sum.elim σ aux) = true := fun id ↦
    if hid : id ∈ keys then
      let ⟨aux, haux⟩ := (exists_totalizerEqCNF_iff_cardEqConstraint _ _ σ).mpr (h id hid)
      ⟨aux, fun _ ↦ haux⟩
    else ⟨fun _ ↦ false, fun h' ↦ absurd h' hid⟩
  refine ⟨fun ⟨id, a⟩ ↦ (Classical.choose (hex id)) a, fun id hid ↦ ?_⟩
  have hcomp : Sum.elim σ (fun p : ι × TotalizerAux ↦ (Classical.choose (hex p.1)) p.2) ∘
      Sum.map _root_.id (id, ·) = Sum.elim σ (Classical.choose (hex id)) := by
    ext x; rcases x with v | a <;> rfl
  rw [hcomp]
  exact Classical.choose_spec (hex id) hid
end Totalizer
/-! ### Pairwise Latin square CNF and cardinality equivalence -/
private lemma eq_of_lt_irrefl {α : Type*} [LinearOrder α] (R : α → α → Prop)
    (hs : ∀ a b, R a b → R b a) (hi : ∀ a b, a < b → ¬ R a b) {x y : α} (h : R x y) : x = y :=
  (lt_trichotomy x y).elim (fun hlt ↦ (hi x y hlt h).elim)
    (·.elim id fun hgt ↦ (hi y x hgt (hs x y h)).elim)
private def finLtPairs : (n : ℕ) → List (Fin n × Fin n)
  | 0 => []
  | n + 1 => (List.finRange n).map (0, ·.succ) ++ (finLtPairs n).map fun p ↦ (p.1.succ, p.2.succ)
private lemma length_finLtPairs (n : ℕ) : (finLtPairs n).length = Nat.choose n 2 := by
  induction n with | zero => rfl | succ n ih => simp [finLtPairs, ih, Nat.choose_succ_succ]
@[simp] private lemma mem_finLtPairs_iff {n : ℕ} {pq : Fin n × Fin n} :
    pq ∈ finLtPairs n ↔ pq.1 < pq.2 := by
  induction n with | zero => exact pq.1.elim0 | succ n ih =>
    rcases pq with ⟨i, j⟩; cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [finLtPairs, ih, (Fin.succ_ne_zero _).symm]
private lemma countP_finRange_eq_card {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = ((Finset.univ : Finset (Fin n)).filter (p · = true)).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]; congr 1; ext; simp
private lemma countP_finRange_eq_one_iff {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = 1 ↔ ∃! i : Fin n, p i = true := by
  rw [countP_finRange_eq_card, ← Fintype.existsUnique_iff_card_one]
private def exactlyOneCNF {V : Type*} (n : ℕ) (f : Fin n → V) : SatCNF V :=
  [(List.finRange n).map fun i ↦ .pos (f i)] ++
    (finLtPairs n).map fun ij ↦ [.neg (f ij.1), .neg (f ij.2)]
private lemma eval_exactlyOneCNF_iff_existsUnique {V : Type*} {n : ℕ} {f : Fin n → V}
    {σ : V → Bool} : (exactlyOneCNF n f).eval σ = true ↔ ∃! i : Fin n, σ (f i) = true := by
  simpa [exactlyOneCNF] using
    ⟨fun ⟨⟨i₀, hi₀⟩, hpair⟩ ↦ ⟨i₀, hi₀, fun j hj ↦ eq_of_lt_irrefl
      (fun a b ↦ σ (f a) = true ∧ σ (f b) = true) (fun _ _ h ↦ ⟨h.2, h.1⟩)
      (fun a b hab ⟨ha, hb⟩ ↦ by rcases hpair a b hab <;> simp_all) ⟨hj, hi₀⟩⟩,
      fun ⟨i₀, hi₀, huniq⟩ ↦ ⟨⟨i₀, hi₀⟩, fun a b hab ↦
        if ha : σ (f a) = true then Or.inr (Bool.eq_false_of_ne_true fun hb ↦
          (ne_of_lt hab) ((huniq a ha).trans (huniq b hb).symm))
        else Or.inl (Bool.eq_false_of_ne_true ha)⟩⟩
private lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with | nil => simp | cons a l ih =>
    simp [hk _ List.mem_cons_self, ih fun x hx ↦ hk x (List.mem_cons_of_mem a hx),
      Nat.succ_mul, Nat.add_comm]
private lemma length_finFlatMap {β : Type*} (n k : ℕ) (f : Fin n → List β)
    (hk : ∀ i, (f i).length = k) : ((List.finRange n).flatMap f).length = n * k := by
  rw [length_flatMap_const _ _ k fun i _ ↦ hk i, List.length_finRange]
/-- Propositional variable `(p, q, r)` asserting `P[p, q] = r` for an `n × n` square `P`. -/
abbrev SquareVar (n : ℕ) := Fin n × Fin n × Fin n

section SquareEncodings
variable {n : ℕ}
/-- Indicator truth assignment on `SquareVar n` associated to `M : Fin n → Fin n → Fin n`. -/
def tableAssign (M : Fin n → Fin n → Fin n) : SquareVar n → Bool | (p, q, r) => decide (M p q = r)
@[simp] lemma tableAssign_apply (M : Fin n → Fin n → Fin n) (p q r) :
    tableAssign M (p, q, r) = decide (M p q = r) := by rfl
/-- Indicator truth assignment on `SquareVar n` associated to `L : LatinSquare (Fin n)`. -/
abbrev squareAssign (L : LatinSquare (Fin n)) : SquareVar n → Bool := tableAssign L
private def squareBlockCNF (n : ℕ) (g : Fin n → Fin n → Fin n → SquareVar n) :=
  (List.finRange n).flatMap fun a ↦ (List.finRange n).flatMap fun b ↦ exactlyOneCNF n (g a b)
/-- Direct pairwise CNF encoding of an `n × n` Latin square. -/
def latinPairwiseCNF (n : ℕ) : SatCNF (SquareVar n) :=
  squareBlockCNF n (fun p q ↦ (p, q, ·)) ++ squareBlockCNF n (fun q r ↦ (·, q, r)) ++
    squareBlockCNF n (fun p r ↦ (p, ·, r))
/-- The `3 * n ^ 2` unit cardinality constraints specifying an `n × n` Latin square. -/
def latinCardSpec (n : ℕ) (σ : SquareVar n → Bool) : Prop := ∀ p q : Fin n,
  cardEqConstraint ((List.finRange n).map (p, q, ·)) 1 σ ∧
    cardEqConstraint ((List.finRange n).map (·, p, q)) 1 σ ∧
    cardEqConstraint ((List.finRange n).map (p, ·, q)) 1 σ
@[simp] lemma latinCardSpec_iff {σ : SquareVar n → Bool} : latinCardSpec n σ ↔ ∀ p q : Fin n,
    cardEqConstraint ((List.finRange n).map (p, q, ·)) 1 σ ∧
      cardEqConstraint ((List.finRange n).map (·, p, q)) 1 σ ∧
      cardEqConstraint ((List.finRange n).map (p, ·, q)) 1 σ := by rfl
/-- Exact clause count of `latinPairwiseCNF n`: `3 * n ^ 2 * (Nat.choose n 2 + 1)`. -/
theorem length_latinPairwiseCNF (n : ℕ) :
    (latinPairwiseCNF n).length = 3 * n ^ 2 * (Nat.choose n 2 + 1) := by
  have hblk : ∀ g, (squareBlockCNF n g).length = n ^ 2 * (Nat.choose n 2 + 1) := fun g ↦ by
    rw [squareBlockCNF, length_finFlatMap n (n * (Nat.choose n 2 + 1)) _ fun _ ↦
      length_finFlatMap n _ _ fun _ ↦ by simp [exactlyOneCNF, length_finLtPairs, add_comm]]; ring
  simp only [latinPairwiseCNF, List.length_append, hblk]; ring
/-- Equivalence between `latinPairwiseCNF n` and the `3 * n ^ 2` unit cardinality constraints. -/
theorem eval_latinPairwiseCNF_iff_latinCardSpec (σ : SquareVar n → Bool) :
    (latinPairwiseCNF n).eval σ = true ↔ latinCardSpec n σ := by
  simpa [latinPairwiseCNF, squareBlockCNF, eval_exactlyOneCNF_iff_existsUnique,
    countP_finRange_eq_one_iff, Function.comp_def] using
    ⟨fun ⟨h1, h2, h3⟩ p q ↦ ⟨h1 p q, h2 p q, h3 p q⟩,
      fun h ↦ ⟨fun p q ↦ (h p q).1, fun p q ↦ (h p q).2.1, fun p q ↦ (h p q).2.2⟩⟩
/-- Soundness and completeness of `latinPairwiseCNF n` for `LatinSquare (Fin n)`. -/
theorem eval_latinPairwiseCNF_iff_existsUnique_latinSquare (σ : SquareVar n → Bool) :
    (latinPairwiseCNF n).eval σ = true ↔
      ∃! L : LatinSquare (Fin n), ∀ p q r : Fin n, σ (p, q, r) = decide (L p q = r) := by
  rw [eval_latinPairwiseCNF_iff_latinCardSpec, latinCardSpec_iff]
  simp only [cardEqConstraint_iff, List.countP_map, countP_finRange_eq_one_iff, Function.comp_def]
  refine ⟨fun h ↦ ?_, fun ⟨L, hL, _⟩ p q ↦ ?_⟩
  · let M : Fin n → Fin n → Fin n := fun p q ↦ Classical.choose (h p q).1.exists
    have hM (p q r : Fin n) : σ (p, q, r) = true ↔ M p q = r :=
      ⟨(h p q).1.unique (Classical.choose_spec (h p q).1.exists),
        fun e ↦ e ▸ Classical.choose_spec (h p q).1.exists⟩
    have hσ (p q r : Fin n) : σ (p, q, r) = decide (M p q = r) :=
      Bool.eq_iff_iff.mpr ((hM p q r).trans decide_eq_true_iff.symm)
    refine ⟨⟨M, fun p ↦ ⟨fun a b hab ↦ (h p (M p a)).2.2.unique ((hM p a _).mpr rfl)
        ((hM p b _).mpr hab.symm), fun r ↦ let ⟨j, hj, _⟩ := (h p r).2.2; ⟨j, (hM p j r).mp hj⟩⟩,
      fun q ↦ ⟨fun a b hab ↦ (h q (M a q)).2.1.unique ((hM a q _).mpr rfl)
        ((hM b q _).mpr hab.symm), fun r ↦ let ⟨i, hi, _⟩ := (h q r).2.1; ⟨i, (hM i q r).mp hi⟩⟩⟩,
      hσ, fun L' hL' ↦ LatinSquare.ext fun p q ↦ of_decide_eq_true
        ((hL' p q (M p q)).symm.trans ((hσ p q (M p q)).trans (decide_eq_true rfl)))⟩
  · simp only [hL, decide_eq_true_eq]; exact ⟨⟨L p q, rfl, fun _ hr ↦ hr.symm⟩,
      (L.col_bijective p).existsUnique q, (L.row_bijective p).existsUnique q⟩
/-- Every `L : LatinSquare (Fin n)` satisfies `latinPairwiseCNF n` under `squareAssign L`. -/
@[simp] theorem eval_latinPairwiseCNF_squareAssign (L : LatinSquare (Fin n)) :
    (latinPairwiseCNF n).eval (squareAssign L) = true :=
  (eval_latinPairwiseCNF_iff_existsUnique_latinSquare (squareAssign L)).mpr
    ⟨L, fun _ _ _ ↦ rfl, fun _ hL' ↦ LatinSquare.ext fun p q ↦
      of_decide_eq_true ((hL' p q (L p q)).symm.trans (decide_eq_true rfl))⟩

/-- Bailleux–Boufkhad totalizer CNF encoding of an `n × n` Latin square via `3 * n ^ 2` unit
cardinality circuits. -/
def latinTotalizerCNF (n : ℕ) :
    SatCNF (SquareVar n ⊕ ((Fin 3 × Fin n × Fin n) × TotalizerAux)) :=
  totalizerFamilyCNF
    ((List.finRange 3).flatMap fun c ↦ (List.finRange n).flatMap fun p ↦
      (List.finRange n).map fun q ↦ (c, p, q))
    fun (c, p, q) ↦ match c with
      | 0 => ((List.finRange n).map (p, q, ·), 1)
      | 1 => ((List.finRange n).map (·, p, q), 1)
      | 2 => ((List.finRange n).map (p, ·, q), 1)

/-- Equisatisfiability of `latinTotalizerCNF n` with `latinCardSpec n`. -/
theorem exists_latinTotalizerCNF_iff_latinCardSpec (σ : SquareVar n → Bool) :
    (∃ aux : (Fin 3 × Fin n × Fin n) × TotalizerAux → Bool,
        (latinTotalizerCNF n).eval (Sum.elim σ aux) = true) ↔
      latinCardSpec n σ := by
  rw [latinTotalizerCNF, exists_totalizerFamilyCNF_iff, latinCardSpec_iff]
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun h p q ↦ ⟨h (0, p, q) (by simp), h (1, p, q) (by simp), h (2, p, q) (by simp)⟩,
    fun h ⟨c, p, q⟩ _ ↦ ?_⟩
  fin_cases c
  · exact (h p q).1
  · exact (h p q).2.1
  · exact (h p q).2.2

/-- Equisatisfiability of `latinTotalizerCNF n` with `latinPairwiseCNF n`. -/
theorem exists_latinTotalizerCNF_iff_eval_latinPairwiseCNF (σ : SquareVar n → Bool) :
    (∃ aux : (Fin 3 × Fin n × Fin n) × TotalizerAux → Bool,
        (latinTotalizerCNF n).eval (Sum.elim σ aux) = true) ↔
      (latinPairwiseCNF n).eval σ = true :=
  (exists_latinTotalizerCNF_iff_latinCardSpec σ).trans
    (eval_latinPairwiseCNF_iff_latinCardSpec σ).symm

/-- Soundness and completeness of `latinTotalizerCNF n` for `LatinSquare (Fin n)`. -/
theorem exists_latinTotalizerCNF_iff_existsUnique_latinSquare (σ : SquareVar n → Bool) :
    (∃ aux : (Fin 3 × Fin n × Fin n) × TotalizerAux → Bool,
        (latinTotalizerCNF n).eval (Sum.elim σ aux) = true) ↔
      ∃! L : LatinSquare (Fin n), ∀ p q r : Fin n, σ (p, q, r) = decide (L p q = r) :=
  (exists_latinTotalizerCNF_iff_eval_latinPairwiseCNF σ).trans
    (eval_latinPairwiseCNF_iff_existsUnique_latinSquare σ)

/-! ### Direct TRP, composition TRP, and Zhang orthogonality encodings -/
/-- Joint indicator assignment on `Bool × SquareVar n` (`false` for `P`, `true` for `Q`). -/
def pairSquareAssign (P Q : LatinSquare (Fin n)) : Bool × SquareVar n → Bool
  | (false, v) => squareAssign P v | (true, v) => squareAssign Q v
@[simp] lemma pairSquareAssign_false (P Q : LatinSquare (Fin n)) (v) :
    pairSquareAssign P Q (false, v) = squareAssign P v := by rfl
@[simp] lemma pairSquareAssign_true (P Q : LatinSquare (Fin n)) (v) :
    pairSquareAssign P Q (true, v) = squareAssign Q v := by rfl
/-- Direct contrapositive CNF encoding of `(P, Q)` being a transversal representation pair. -/
def directTRPCNF (n : ℕ) : SatCNF (Bool × SquareVar n) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).flatMap fun i' ↦
    (finLtPairs n).flatMap fun jj' ↦ (List.finRange n).flatMap fun k ↦
      (List.finRange n).map fun k' ↦ impClause [.pos (false, (i, jj'.1, k)),
        .pos (false, (i, jj'.2, k')), .pos (true, (i', jj'.1, k))] [.neg (true, (i', jj'.2, k'))]
/-- Exact clause count of `directTRPCNF n`: `n ^ 4 * Nat.choose n 2`. -/
theorem length_directTRPCNF (n : ℕ) : (directTRPCNF n).length = n ^ 4 * Nat.choose n 2 := by
  rw [directTRPCNF, length_finFlatMap n (n * (Nat.choose n 2 * (n * n))) _ fun _ ↦
    length_finFlatMap n _ _ fun _ ↦ by
      rw [length_flatMap_const _ _ (n * n) fun _ _ ↦
        length_finFlatMap n n _ fun _ ↦ by simp, length_finLtPairs]]; ring
/-- Every clause in `directTRPCNF n` has length `4`. -/
theorem clause_length_directTRPCNF {c : SatClause (Bool × SquareVar n)}
    (hc : c ∈ directTRPCNF n) : c.length = 4 := by
  simp only [directTRPCNF, List.mem_flatMap, List.mem_map] at hc
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; rfl
/-- `pairSquareAssign P Q` satisfies `directTRPCNF n` iff `(P, Q)` is a TRP. -/
theorem eval_directTRPCNF_eq_true_iff (P Q : LatinSquare (Fin n)) :
    (directTRPCNF n).eval (pairSquareAssign P Q) = true ↔
      P.toColLatinSquare.IsTRP Q.toColLatinSquare := by
  simpa [directTRPCNF, ColLatinSquare.isTRP_iff] using
    ⟨fun h i i' j j' hj hj' ↦ eq_of_lt_irrefl
        (fun a b ↦ P i a = Q i' a ∧ P i b = Q i' b) (fun _ _ hr ↦ ⟨hr.2, hr.1⟩)
        (fun a b hab ⟨ha, hb⟩ ↦ h i i' a b hab ha.symm hb.symm) ⟨hj, hj'⟩,
      fun htrp i i' j j' hlt hQ hQ' ↦ (ne_of_lt hlt) (htrp i i' j j' hQ.symm hQ'.symm)⟩
/-- Joint indicator assignment on `Fin 3 × SquareVar n` for three tables `M₀, M₁, M₂`. -/
def tripleTableAssign (M₀ M₁ M₂ : Fin n → Fin n → Fin n) : Fin 3 × SquareVar n → Bool
  | (0, v) => tableAssign M₀ v | (1, v) => tableAssign M₁ v | (2, v) => tableAssign M₂ v
/-- Joint indicator assignment on `Fin 3 × SquareVar n` (`0 = P`, `1 = Q`, `2 = Z`). -/
abbrev tripleSquareAssign (P Q Z : LatinSquare (Fin n)) := tripleTableAssign P Q Z
@[simp] lemma tripleTableAssign_zero (M₀ M₁ M₂ : Fin n → Fin n → Fin n) (v : SquareVar n) :
    tripleTableAssign M₀ M₁ M₂ (0, v) = tableAssign M₀ v := by rfl
@[simp] lemma tripleTableAssign_one (M₀ M₁ M₂ : Fin n → Fin n → Fin n) (v : SquareVar n) :
    tripleTableAssign M₀ M₁ M₂ (1, v) = tableAssign M₁ v := by rfl
@[simp] lemma tripleTableAssign_two (M₀ M₁ M₂ : Fin n → Fin n → Fin n) (v : SquareVar n) :
    tripleTableAssign M₀ M₁ M₂ (2, v) = tableAssign M₂ v := by rfl
private def quadFinFlatMap {V : Type*} (n : ℕ)
    (f : Fin n → Fin n → Fin n → Fin n → SatClause V) : SatCNF V :=
  (List.finRange n).flatMap fun a ↦ (List.finRange n).flatMap fun b ↦
    (List.finRange n).flatMap fun c ↦ (List.finRange n).map fun d ↦ f a b c d
private lemma length_quadFinFlatMap {V : Type*} (n : ℕ)
    (f : Fin n → Fin n → Fin n → Fin n → SatClause V) : (quadFinFlatMap n f).length = n ^ 4 := by
  rw [quadFinFlatMap, length_finFlatMap n (n * (n * n)) _ fun _ ↦
    length_finFlatMap n (n * n) _ fun _ ↦ length_finFlatMap n n _ fun _ ↦ by simp]; ring
@[simp] private lemma eval_quadFinFlatMap_eq_true {V : Type*}
    (f : Fin n → Fin n → Fin n → Fin n → SatClause V) (σ : V → Bool) :
    (quadFinFlatMap n f).eval σ = true ↔ ∀ a b c d, (f a b c d).eval σ = true := by
  simp [quadFinFlatMap]
/-- Primary `n ^ 4` ternary composition clauses `(Z_{i,j,i'} ∧ P_{i',j,k}) → Q_{i,j,k}`. -/
def compTRPPrimaryCNF (n : ℕ) : SatCNF (Fin 3 × SquareVar n) := quadFinFlatMap n fun i i' j k ↦
  impClause [.pos (2, (i, j, i')), .pos (0, (i', j, k))] [.pos (1, (i, j, k))]
/-- Redundant inverse ternary clauses for `Q = P * Z` (`2 * n ^ 4` clauses). -/
def compTRPRedundantCNF (n : ℕ) : SatCNF (Fin 3 × SquareVar n) :=
  (quadFinFlatMap n fun i i' j k ↦
      impClause [.pos (2, (i, j, i')), .pos (1, (i, j, k))] [.pos (0, (i', j, k))]) ++
    quadFinFlatMap n fun i i' j k ↦
      impClause [.pos (0, (i', j, k)), .pos (1, (i, j, k))] [.pos (2, (i, j, i'))]
/-- Full `3 * n ^ 4` ternary composition TRP encoding. -/
def compTRPTernaryCNF (n : ℕ) : SatCNF (Fin 3 × SquareVar n) :=
  compTRPPrimaryCNF n ++ compTRPRedundantCNF n
/-- Exact clause count of `compTRPTernaryCNF n`: `3 * n ^ 4`. -/
theorem length_compTRPTernaryCNF (n : ℕ) : (compTRPTernaryCNF n).length = 3 * n ^ 4 := by
  simp only [compTRPTernaryCNF, compTRPPrimaryCNF, compTRPRedundantCNF, List.length_append,
    length_quadFinFlatMap]; ring
/-- Every clause in `compTRPTernaryCNF n` is ternary (length `3`). -/
theorem clause_length_compTRPTernaryCNF {c : SatClause (Fin 3 × SquareVar n)}
    (hc : c ∈ compTRPTernaryCNF n) : c.length = 3 := by
  simp only [compTRPTernaryCNF, compTRPPrimaryCNF, compTRPRedundantCNF, quadFinFlatMap,
    List.mem_append, List.mem_flatMap, List.mem_map] at hc
  rcases hc with ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> rfl
/-- Over Latin squares `P, Q, Z`, `compTRPPrimaryCNF n` holds iff `P * Z = Q`. -/
theorem eval_compTRPPrimaryCNF_eq_true_iff (P Q Z : LatinSquare (Fin n)) :
    (compTRPPrimaryCNF n).eval (tripleSquareAssign P Q Z) = true ↔
      P.toColLatinSquare * Z.toColLatinSquare = Q.toColLatinSquare := by
  simpa [compTRPPrimaryCNF, ColLatinSquare.ext_iff] using
    ⟨fun h i j ↦ (h i (Z i j) j rfl).symm, fun h i i' j hZ ↦ by rw [← hZ, h i j]⟩
/-- Redundancy of `compTRPRedundantCNF n` over Latin squares `P, Q, Z`. -/
theorem eval_compTRPTernaryCNF_eq_eval_primary (P Q Z : LatinSquare (Fin n)) :
    (compTRPTernaryCNF n).eval (tripleSquareAssign P Q Z) =
      (compTRPPrimaryCNF n).eval (tripleSquareAssign P Q Z) := by
  rw [compTRPTernaryCNF, SatCNF.eval_append, Bool.eq_iff_iff, Bool.and_eq_true,
    and_iff_left_iff_imp]
  intro hp; have hPZ (i j : Fin n) : P (Z i j) j = Q i j := congrFun (congrFun
    (congrArg ColLatinSquare.toFun ((eval_compTRPPrimaryCNF_eq_true_iff P Q Z).mp hp)) i) j
  simpa [compTRPRedundantCNF] using
    ⟨fun i i' j hZ ↦ hZ ▸ hPZ i j, fun i i' j hPQ ↦ P.col_injective j ((hPZ i j).trans hPQ)⟩
/-- Over Latin squares `P, Q, Z`, `compTRPTernaryCNF n` evaluates to `true` iff `P * Z = Q`. -/
theorem eval_compTRPTernaryCNF_eq_true_iff (P Q Z : LatinSquare (Fin n)) :
    (compTRPTernaryCNF n).eval (tripleSquareAssign P Q Z) = true ↔
      P.toColLatinSquare * Z.toColLatinSquare = Q.toColLatinSquare := by
  rw [eval_compTRPTernaryCNF_eq_eval_primary, eval_compTRPPrimaryCNF_eq_true_iff]
/-- Equisatisfiability of the composition TRP encoding with `ColLatinSquare.IsTRP`. -/
theorem exists_compTRPTernaryCNF_iff_isTRP (P Q : LatinSquare (Fin n)) :
    (∃ Z : LatinSquare (Fin n), (compTRPTernaryCNF n).eval (tripleSquareAssign P Q Z) = true) ↔
      P.toColLatinSquare.IsTRP Q.toColLatinSquare := by
  simp_rw [eval_compTRPTernaryCNF_eq_true_iff, ColLatinSquare.isTRP_iff_exists_isLatin_mul]
  exact ⟨fun ⟨Z, hZ⟩ ↦ ⟨Z.toColLatinSquare, ColLatinSquare.isLatin_toColLatinSquare Z, hZ⟩,
    fun ⟨Z, hZ, hmul⟩ ↦ ⟨hZ.toLatinSquare, by rwa [hZ.toColLatinSquare_toLatinSquare]⟩⟩
/-- Propositional orthogonality CNF over `Fin 3 × SquareVar n` (`0 = A`, `1 = B`, `2 = Φ`)
encoding `A.Orthogonal B` via row-wise composition `Φ i k = B i (A.ldiv i k)`. -/
def zhangOrthoCNF (n : ℕ) : SatCNF (Fin 3 × SquareVar n) :=
  (quadFinFlatMap n fun i j k l ↦
      impClause [.pos (0, (i, j, k)), .pos (1, (i, j, l))] [.pos (2, (i, k, l))]) ++
    ((List.finRange n).flatMap fun k ↦ (List.finRange n).flatMap fun l ↦
      (finLtPairs n).map fun ii' ↦ [.neg (2, (ii'.1, k, l)), .neg (2, (ii'.2, k, l))])
/-- `zhangOrthoCNF n` holds iff `Φ i k = B i (A.ldiv i k)` and columns of `Φ` are injective. -/
theorem eval_zhangOrthoCNF_eq_true_iff (A B : LatinSquare (Fin n)) (Φ : Fin n → Fin n → Fin n) :
    (zhangOrthoCNF n).eval (tripleTableAssign A B Φ) = true ↔
      (∀ i k : Fin n, Φ i k = B i (A.ldiv i k)) ∧
        ∀ k : Fin n, Function.Injective (fun i ↦ Φ i k) := by
  simpa [zhangOrthoCNF] using and_congr
    ⟨fun h i k ↦ by simpa [A.apply_ldiv] using h i (A.ldiv i k), fun h i j ↦ by simp [h]⟩
    ⟨fun h k i₁ i₂ heq ↦ eq_of_lt_irrefl (fun a b ↦ Φ a k = Φ b k) (fun _ _ e ↦ e.symm)
        (fun a b hab hab_eq ↦ by rcases h k (Φ a k) a b hab with h1 | h2 <;> simp_all) heq,
      fun hinj k l a b hlt ↦
        if h₁ : Φ a k = l then Or.inr fun h₂ ↦ (ne_of_lt hlt) (hinj k (h₁.trans h₂.symm))
        else Or.inl h₁⟩
/-- Row-wise composition table `Φ i k = B i (A.ldiv i k)` bundled as a `LatinSquare (Fin n)`
from an orthogonal pair `hAB : A.Orthogonal B`. -/
noncomputable def zhangPhiSquare {A B : LatinSquare (Fin n)} (hAB : A.Orthogonal B) :
    LatinSquare (Fin n) where
  toFun i k := B i (A.ldiv i k)
  row_bijective i := (B.row_bijective i).comp (A.ldiv_bijective i)
  col_bijective k := Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦
    (Prod.mk.inj ((LatinSquare.orthogonal_iff_injective.mp hAB)
      (Prod.ext ((A.apply_ldiv i₁ k).trans (A.apply_ldiv i₂ k).symm) heq))).1
@[simp] lemma zhangPhiSquare_apply {A B : LatinSquare (Fin n)} (hAB : A.Orthogonal B)
    (i k : Fin n) : zhangPhiSquare hAB i k = B i (A.ldiv i k) := by rfl
/-- Existence of a table `Φ` satisfying `zhangOrthoCNF n` for `(A, B)` iff `A.Orthogonal B`. -/
theorem exists_zhangOrthoCNF_iff_orthogonal (A B : LatinSquare (Fin n)) :
    (∃ Φ : Fin n → Fin n → Fin n, (zhangOrthoCNF n).eval (tripleTableAssign A B Φ) = true) ↔
      A.Orthogonal B := by
  refine ⟨fun ⟨Φ, h⟩ ↦ LatinSquare.orthogonal_iff_injective.mpr fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hp ↦ ?_,
    fun hAB ↦ ⟨zhangPhiSquare hAB, (eval_zhangOrthoCNF_eq_true_iff A B _).mpr
      ⟨fun _ _ ↦ rfl, (zhangPhiSquare hAB).col_injective⟩⟩⟩
  obtain ⟨hΦ, hinj⟩ := (eval_zhangOrthoCNF_eq_true_iff A B Φ).mp h
  obtain ⟨hA, hB⟩ := Prod.mk.inj hp; dsimp only at hA hB
  have hi : i₁ = i₂ := hinj (A i₁ j₁) (by
    dsimp only; rw [hΦ i₁ (A i₁ j₁), hΦ i₂ (A i₁ j₁), A.ldiv_apply, hA, A.ldiv_apply, hB])
  subst hi; exact Prod.ext rfl (A.row_injective i₁ hA)
/-- `zhangPhiSquare hAB` satisfies `zhangOrthoCNF`, gives a transpose TRP, and traces `B`. -/
theorem zhangPhiSquare_properties {A B : LatinSquare (Fin n)} (hAB : A.Orthogonal B) :
    (zhangOrthoCNF n).eval (tripleTableAssign A B (zhangPhiSquare hAB)) = true ∧
      (zhangPhiSquare hAB).transpose.toColLatinSquare.IsTRP B.transpose.toColLatinSquare ∧
      ∀ k : Fin n, B.IsTransversal (fun i ↦ A.ldiv i k) := by
  refine ⟨(eval_zhangOrthoCNF_eq_true_iff A B _).mpr
    ⟨fun _ _ ↦ rfl, (zhangPhiSquare hAB).col_injective⟩, ColLatinSquare.isTRP_iff.mpr
      fun k j i i' hi hi' ↦ ?_, fun k ↦ hAB.symm.isTransversal_ldiv k⟩
  simp only [LatinSquare.toColLatinSquare_apply, LatinSquare.transpose_apply,
    zhangPhiSquare_apply] at hi hi'
  exact A.col_injective j ((A.ldiv_eq_iff.mp (B.row_injective i hi)).trans
    (A.ldiv_eq_iff.mp (B.row_injective i' hi')).symm)
end SquareEncodings
/-! ### Full Myrvold SAT instance and soundness/completeness -/
/-- Propositional variables of the full `10 × 10` Myrvold coloured TRP SAT encoding. -/
inductive MyrvoldSATVar : Type
  | cellP (i j k : Fin 10) | cellQ (i j k : Fin 10) | cellZ (i j k : Fin 10)
  | whiteP (i : Fin 10) (j : Fin 4) | darkP (i : Fin 10) (j : Fin 6)
  | whiteQ (i : Fin 10) (j : Fin 4) | darkQ (i : Fin 10) (j : Fin 6) | omegaChoice1 | omegaChoice2
  deriving DecidableEq, Repr
/-- Colour CNF clauses for white indicators on `6..9` and dark indicators on `0..5`. -/
def squareColourCNF (cell : Fin 10 → Fin 10 → Fin 10 → MyrvoldSATVar)
    (white : Fin 10 → Fin 4 → MyrvoldSATVar) (dark : Fin 10 → Fin 6 → MyrvoldSATVar) :
    SatCNF MyrvoldSATVar :=
  ((List.finRange 10).flatMap fun i ↦ (List.finRange 4).flatMap fun c ↦ (List.finRange 4).map
      fun s ↦ impClause [.pos (cell i (omegaIdx c) (whiteSym s))] [.pos (white i c)]) ++
    ((List.finRange 10).flatMap fun i ↦ (List.finRange 4).map fun c ↦ impClause [.pos (white i c)]
      ((List.finRange 4).map fun s ↦ .pos (cell i (omegaIdx c) (whiteSym s)))) ++
    ((List.finRange 10).flatMap fun i ↦ (List.finRange 6).map fun j ↦ impClause [.pos (dark i j)]
      ((List.finRange 6).map fun s ↦ .pos (cell i (sigmaIdx j) (nonWhiteSym s))))
/-- Bidirectional dark colour consistency clauses across columns `0..5` of `P` and `Q`. -/
def colourConsistencyCNF : SatCNF MyrvoldSATVar :=
  (List.finRange 10).flatMap fun i ↦ (List.finRange 10).flatMap fun i' ↦
    (List.finRange 6).flatMap fun j ↦ (List.finRange 6).flatMap fun s ↦
      [(.darkP i j, .darkQ i' j), (.darkQ i' j, .darkP i j)].map fun (d₁, d₂) ↦ impClause
        [.pos (.cellP i (sigmaIdx j) (nonWhiteSym s)), .pos d₁,
         .pos (.cellQ i' (sigmaIdx j) (nonWhiteSym s))] [.pos d₂]
/-- Subsquare consistency CNF clauses for `omega1` (`ω₁`) and `omega2` (`ω₂`). -/
def squareSubsquareCNF (cell : Fin 10 → Fin 10 → Fin 10 → MyrvoldSATVar) : SatCNF MyrvoldSATVar :=
  ((List.finRange 10).flatMap fun i ↦ (finLtPairs 4).map fun cc ↦ impClause
      [.pos (cell i (omegaIdx cc.1) (whiteSym cc.1))]
      [.neg (cell i (omegaIdx cc.2) (whiteSym cc.2))]) ++
    ((List.finRange 10).flatMap fun i ↦ (List.finRange 3).flatMap fun r₀ ↦
      (finLtPairs 4).flatMap fun cc ↦ [(.omegaChoice1, omega1), (.omegaChoice2, omega2)].map
        fun (v, Ω) ↦ impClause [.pos v, .pos (cell i (omegaIdx cc.1) (whiteSym (Ω r₀.succ cc.1)))]
          [.neg (cell i (omegaIdx cc.2) (whiteSym (Ω r₀.succ cc.2)))])
/-- Normal-form symmetry-breaking unit and binary clauses on row `0` of `P`. -/
def rowZeroNormalCNF : SatCNF MyrvoldSATVar :=
  ([.cellP 0 0 0, .cellP 0 3 4, .cellP 0 4 5, .cellP 0 5 6, .cellP 0 7 7, .cellP 0 8 8,
      .cellP 0 9 9].map fun v ↦ [.pos v]) ++
    ([(3, 1, 1), (3, 2, 2), (2, 1, 1), (2, 2, 3), (1, 1, 2), (1, 2, 3)] :
      List (Fin 10 × Fin 10 × Fin 10)).map fun ⟨a, j, b⟩ ↦
        impClause [.pos (.cellP 0 6 a)] [.pos (.cellP 0 j b)]
/-- Initial-entry ordering clauses `S_{i,0,k} → ¬ S_{i+1,0,l}` (`l < k`) for equal row types. -/
def rowOrderCNF (mt : MyrvoldType) (cell : Fin 10 → Fin 10 → Fin 10 → MyrvoldSATVar) :
    SatCNF MyrvoldSATVar := (List.finRange 9).flatMap fun r ↦
  if mt.sortedRowType r.castSucc = mt.sortedRowType r.succ then (finLtPairs 10).map fun lk ↦
    impClause [.pos (cell r.castSucc 0 lk.2)] [.neg (cell r.succ 0 lk.1)] else []
/-- Combined CNF clauses of the Myrvold SAT instance for ordered pair `(mt₁, mt₂)`. -/
def myrvoldCNF (mt₁ mt₂ : MyrvoldType) : SatCNF MyrvoldSATVar :=
  SatCNF.mapVars (fun ⟨i, j, k⟩ ↦ .cellP i j k) (latinPairwiseCNF 10) ++
    SatCNF.mapVars (fun ⟨i, j, k⟩ ↦ .cellQ i j k) (latinPairwiseCNF 10) ++
    SatCNF.mapVars (fun ⟨i, j, k⟩ ↦ .cellZ i j k) (latinPairwiseCNF 10) ++
    SatCNF.mapVars (fun ⟨t, i, j, k⟩ ↦ match t with
      | 0 => .cellP i j k | 1 => .cellQ i j k | 2 => .cellZ i j k) (compTRPTernaryCNF 10) ++
    squareColourCNF .cellP .whiteP .darkP ++ squareColourCNF .cellQ .whiteQ .darkQ ++
    colourConsistencyCNF ++ squareSubsquareCNF .cellP ++ squareSubsquareCNF .cellQ ++
    [[.pos .omegaChoice1, .pos .omegaChoice2]] ++ rowZeroNormalCNF ++ rowOrderCNF mt₁ .cellP ++
    rowOrderCNF mt₂ .cellQ
/-- Sorted row-type and column-dark cardinality constraints for a square of Myrvold type `mt`. -/
def squareColourCardSpec (mt : MyrvoldType) (white : Fin 10 → Fin 4 → MyrvoldSATVar)
    (dark : Fin 10 → Fin 6 → MyrvoldSATVar) (σ : MyrvoldSATVar → Bool) : Prop :=
  (∀ i, cardEqConstraint ((List.finRange 6).map (dark i ·)) (2 * mt.sortedRowType i - 2) σ ∧
    cardEqConstraint ((List.finRange 4).map (white i ·)) (mt.sortedRowType i) σ) ∧
    ∀ j, cardEqConstraint ((List.finRange 10).map (dark · j)) 2 σ
/-- Full Myrvold SAT specification for ordered pair `(mt₁, mt₂)`. -/
def MyrvoldSATSpec (mt₁ mt₂ : MyrvoldType) (σ : MyrvoldSATVar → Bool) : Prop :=
  (myrvoldCNF mt₁ mt₂).eval σ = true ∧
    squareColourCardSpec mt₁ .whiteP .darkP σ ∧ squareColourCardSpec mt₂ .whiteQ .darkQ σ
@[simp] lemma myrvoldSATSpec_iff {mt₁ mt₂ : MyrvoldType} {σ : MyrvoldSATVar → Bool} :
    MyrvoldSATSpec mt₁ mt₂ σ ↔ (myrvoldCNF mt₁ mt₂).eval σ = true ∧
      squareColourCardSpec mt₁ .whiteP .darkP σ ∧
      squareColourCardSpec mt₂ .whiteQ .darkQ σ := by rfl

section MyrvoldProofs
private abbrev CellMap := Fin 10 → Fin 10 → Fin 10 → MyrvoldSATVar
private abbrev WhiteMap := Fin 10 → Fin 4 → MyrvoldSATVar
private abbrev DarkMap := Fin 10 → Fin 6 → MyrvoldSATVar
private lemma sortedRowType_zero : ∀ mt : MyrvoldType, mt.sortedRowType 0 = 1 := by decide
private lemma sortedRowType_bounds (mt : MyrvoldType) (i : Fin 10) :
    1 ≤ mt.sortedRowType i ∧ mt.sortedRowType i ≤ 4 := by revert i; cases mt <;> decide
private lemma sortedRowType_mono (mt : MyrvoldType) {i i' : Fin 10} (h : i ≤ i') :
    mt.sortedRowType i ≤ mt.sortedRowType i' := by revert i i' h; cases mt <;> decide
private lemma card_filter_sortedRowType (mt : MyrvoldType) (m : Fin 4) :
    ((Finset.univ : Finset (Fin 10)).filter fun i ↦ mt.sortedRowType i = m.val + 1).card =
      mt.typeCount m := by revert m; cases mt <;> decide
private lemma eq_sortedRowType_of_mono_and_card {mt : MyrvoldType} {f : Fin 10 → ℕ}
    (hmono : ∀ i i', i ≤ i' → f i ≤ f i') (hbds : ∀ i, 1 ≤ f i ∧ f i ≤ 4)
    (hcard : ∀ m, (Finset.univ.filter (f · = m.val + 1)).card = mt.typeCount m) (i : Fin 10) :
    f i = mt.sortedRowType i := by
  have hp : List.Pairwise (· ≤ ·) (List.finRange 10) := by decide
  have hcnt (g : Fin 10 → ℕ) (v : ℕ) : ((List.finRange 10).map g).count v =
      (Finset.univ.filter (g · = v)).card := by
    rw [List.count_eq_countP, List.countP_map, Function.comp_def, countP_finRange_eq_card]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ beq_iff_eq)
  have heq : (List.finRange 10).map f = (List.finRange 10).map mt.sortedRowType :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) (hp.map f hmono)
      (hp.map mt.sortedRowType fun _ _ ↦ sortedRowType_mono mt) <| List.perm_iff_count.mpr
        fun v ↦ by
          rw [hcnt, hcnt]; by_cases hv : 1 ≤ v ∧ v ≤ 4
          · have hm : (⟨v - 1, by omega⟩ : Fin 4).val + 1 = v := by simp; omega
            rw [← hm, hcard, card_filter_sortedRowType]
          · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ ↦ by
                have := hbds x; omega), Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
                fun x _ ↦ by have := sortedRowType_bounds mt x; omega)]
  simpa using congrArg (·[i.val]?) heq
private lemma cardEq_finRange_iff {n : ℕ} (v : Fin n → MyrvoldSATVar) (p : Fin n → Prop)
    [DecidablePred p] (r : ℕ) (σ : MyrvoldSATVar → Bool) (hp : ∀ x, σ (v x) = true ↔ p x) :
    cardEqConstraint ((List.finRange n).map v) r σ ↔ (Finset.univ.filter p).card = r := by
  rw [cardEqConstraint_iff, List.countP_map, Function.comp_def, countP_finRange_eq_card,
    Finset.filter_congr fun x _ ↦ hp x]
private lemma exists_latin_of_mapVars (cell : CellMap) (σ : MyrvoldSATVar → Bool)
    (h : (SatCNF.mapVars (fun ⟨i, j, k⟩ ↦ cell i j k) (latinPairwiseCNF 10)).eval σ = true) :
    ∃ S : LatinSquare (Fin 10), ∀ i j k, σ (cell i j k) = decide (S i j = k) :=
  let ⟨S, hS, _⟩ := (eval_latinPairwiseCNF_iff_existsUnique_latinSquare _).mp
    ((SatCNF.eval_mapVars _ _ σ).symm.trans h); ⟨S, hS⟩
private lemma eval_mapVars_latin (cell : CellMap) (S : LatinSquare (Fin 10))
    (σ : MyrvoldSATVar → Bool) (h : ∀ i j k, σ (cell i j k) = decide (S i j = k)) :
    (SatCNF.mapVars (fun ⟨i, j, k⟩ ↦ cell i j k) (latinPairwiseCNF 10)).eval σ = true := by
  rw [SatCNF.eval_mapVars]; exact (congrArg (SatCNF.eval (latinPairwiseCNF 10))
    (by ext ⟨i, j, k⟩; exact h i j k)).trans (eval_latinPairwiseCNF_squareAssign S)
private lemma eval_mapVars_compTRP {P Q Z : LatinSquare (Fin 10)} {σ : MyrvoldSATVar → Bool}
    (hP : ∀ i j k, σ (.cellP i j k) = decide (P i j = k))
    (hQ : ∀ i j k, σ (.cellQ i j k) = decide (Q i j = k))
    (hZ : ∀ i j k, σ (.cellZ i j k) = decide (Z i j = k)) :
    (SatCNF.mapVars (fun ⟨t, i, j, k⟩ ↦ match t with
      | 0 => .cellP i j k | 1 => .cellQ i j k | 2 => .cellZ i j k)
      (compTRPTernaryCNF 10)).eval σ =
      (compTRPTernaryCNF 10).eval (tripleSquareAssign P Q Z) := by
  rw [SatCNF.eval_mapVars]; congr 1; ext ⟨t, i, j, k⟩; fin_cases t <;> simp [hP, hQ, hZ]
private def reconstructCol (S : LatinSquare (Fin 10)) (dark : Fin 10 → Fin 6 → Bool)
    (i j : Fin 10) : CellColour := if (S i j).val < 4 then .white
  else if hj : j.val < 6 then (if dark i ⟨j.val, hj⟩ then .dark else .light) else .light
private lemma exists_nonWhiteSym_of_dark {CS : ColouredSquare} (hv : CS.IsValidColouring)
    {i : Fin 10} {j : Fin 6} (hd : CS.col i (sigmaIdx j) = .dark) :
    ∃ s, CS.sq i (sigmaIdx j) = nonWhiteSym s :=
  ⟨⟨(CS.sq i (sigmaIdx j)).val - 4, by have := (hv.dark_bounds hd).1; omega⟩,
    Fin.ext (by have := (hv.dark_bounds hd).1; simp; omega)⟩
private lemma hasMyrvoldType_reconstruct {S : LatinSquare (Fin 10)} {mt : MyrvoldType}
    {cell : CellMap} {white : WhiteMap} {dark : DarkMap} {σ : MyrvoldSATVar → Bool}
    (hcell : ∀ i j k, σ (cell i j k) = decide (S i j = k))
    (hcol : (squareColourCNF cell white dark).eval σ = true)
    (hcard : squareColourCardSpec mt white dark σ) :
    let CS : ColouredSquare := ⟨S, reconstructCol S (fun i j ↦ σ (dark i j))⟩
    CS.HasMyrvoldType mt ∧ (∀ i, CS.rowOmegaWhiteCount i = mt.sortedRowType i) ∧
      ∀ i j, CS.col i (sigmaIdx j) = .dark ↔ σ (dark i j) = true := by
  intro CS
  have ⟨hc1, hc2, hc3⟩ : (∀ i c s, S i (omegaIdx c) = whiteSym s → σ (white i c) = true) ∧
      (∀ i c, σ (white i c) = true → ∃ s, S i (omegaIdx c) = whiteSym s) ∧
      ∀ i j, σ (dark i j) = true → ∃ s, S i (sigmaIdx j) = nonWhiteSym s := by
    simpa [squareColourCNF, hcell] using hcol
  have hw_iff (i j) : CS.col i j = .white ↔ (S i j).val < 4 := by
    dsimp [CS, reconstructCol]; split_ifs with h1 <;> simp [h1]
  have hd_iff (i j) : CS.col i (sigmaIdx j) = .dark ↔ σ (dark i j) = true := by
    dsimp [CS, reconstructCol]; exact ⟨fun hd ↦ by split_ifs at hd with h1 h2 h3; exact h3,
      fun hd ↦ let ⟨s, hs⟩ := hc3 i j hd; by simp [hs, hd, j.isLt]⟩
  have ho_iff (i c) : CS.col i (omegaIdx c) = .white ↔ σ (white i c) = true :=
    (hw_iff i _).trans ⟨fun hlt ↦ hc1 i c ⟨(S i _).val, hlt⟩ (Fin.ext rfl),
      fun hw ↦ let ⟨s, hs⟩ := hc2 i c hw; hs ▸ s.isLt⟩
  have hrowW (i) : CS.rowOmegaWhiteCount i = mt.sortedRowType i :=
    ColouredSquare.rowOmegaWhiteCount_def CS i ▸
      (cardEq_finRange_iff _ _ _ σ fun c ↦ (ho_iff i c).symm).mp (hcard.1 i).2
  have hrowD (i) : CS.rowDarkCount i = 2 * mt.sortedRowType i - 2 :=
    ColouredSquare.rowDarkCount_def CS i ▸
      (cardEq_finRange_iff _ _ _ σ fun j ↦ (hd_iff i j).symm).mp (hcard.1 i).1
  exact ⟨ColouredSquare.hasMyrvoldType_iff.mpr ⟨ColouredSquare.isValidColouring_iff.mpr
    ⟨hw_iff, fun i c ↦ by
      simp only [CS, reconstructCol, show ¬ (omegaIdx c).val < 6 by simp, ↓reduceDIte]
      split_ifs <;> decide,
      fun j ↦ ColouredSquare.colDarkCount_def CS j ▸
        (cardEq_finRange_iff _ _ _ σ fun i ↦ (hd_iff i j).symm).mp (hcard.2 j),
      fun i ↦ ⟨hrowW i ▸ (sortedRowType_bounds mt i).1, by rw [hrowW i, hrowD i]⟩⟩,
    fun m ↦ by simp_rw [hrowW]; exact card_filter_sortedRowType mt m⟩, hrowW, hd_iff⟩
private lemma eval_squareColourCNF_and_card_of_hasMyrvoldType {CS : ColouredSquare}
    {mt : MyrvoldType} (cell : CellMap) (white : WhiteMap) (dark : DarkMap)
    (σ : MyrvoldSATVar → Bool) (hCS : CS.HasMyrvoldType mt) (hsort : CS.IsRowsSorted)
    (hcell : ∀ i j k, σ (cell i j k) = decide (CS.sq i j = k))
    (hw : ∀ i c, σ (white i c) = decide (CS.col i (omegaIdx c) = .white))
    (hd : ∀ i j, σ (dark i j) = decide (CS.col i (sigmaIdx j) = .dark)) :
    (squareColourCNF cell white dark).eval σ = true ∧ squareColourCardSpec mt white dark σ ∧
      ∀ i, CS.rowOmegaWhiteCount i = mt.sortedRowType i := by
  obtain ⟨hval, htype⟩ := ColouredSquare.hasMyrvoldType_iff.mp hCS
  obtain ⟨hwhite_iff, -, hcolD, hrowWD⟩ := ColouredSquare.isValidColouring_iff.mp hval
  have hrow_eq := eq_sortedRowType_of_mono_and_card (ColouredSquare.isRowsSorted_iff.mp hsort).1
    (fun i ↦ hval.rowOmegaWhiteCount_bounds i) htype
  refine ⟨by simpa [squareColourCNF, hcell, hw, hd] using
      ⟨fun i c s hs ↦ (hwhite_iff i (omegaIdx c)).mpr (hs ▸ s.isLt),
        fun i c hc ↦ ⟨⟨(CS.sq i (omegaIdx c)).val, (hwhite_iff i _).mp hc⟩, Fin.ext rfl⟩,
        fun _ _ ↦ exists_nonWhiteSym_of_dark hval⟩, ⟨fun i ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩, hrow_eq⟩
  · rw [cardEq_finRange_iff _ (fun j ↦ CS.col i (sigmaIdx j) = .dark) _ σ fun j ↦ by simp [hd],
      ← ColouredSquare.rowDarkCount_def, (hrowWD i).2, hrow_eq i]
  · rw [cardEq_finRange_iff _ (fun c ↦ CS.col i (omegaIdx c) = .white) _ σ fun c ↦ by simp [hw],
      ← ColouredSquare.rowOmegaWhiteCount_def, hrow_eq i]
  · rw [cardEq_finRange_iff _ (fun i ↦ CS.col i (sigmaIdx j) = .dark) _ σ fun i ↦ by simp [hd],
      ← ColouredSquare.colDarkCount_def, hcolD j]
private lemma eval_colourConsistencyCNF_iff {P Q : ColouredSquare} {σ : MyrvoldSATVar → Bool}
    (hvP : P.IsValidColouring) (hvQ : Q.IsValidColouring)
    (hP : ∀ i j k, σ (.cellP i j k) = decide (P.sq i j = k))
    (hQ : ∀ i j k, σ (.cellQ i j k) = decide (Q.sq i j = k))
    (hdP : ∀ i j, P.col i (sigmaIdx j) = .dark ↔ σ (.darkP i j) = true)
    (hdQ : ∀ i j, Q.col i (sigmaIdx j) = .dark ↔ σ (.darkQ i j) = true) :
    colourConsistencyCNF.eval σ = true ↔ AreColourConsistent P Q := by
  simpa [colourConsistencyCNF, hP, hQ, ← hdP, ← hdQ, areColourConsistent_iff] using
    ⟨fun h i i' j heq ↦ ⟨fun hp ↦ let ⟨s, hs⟩ := exists_nonWhiteSym_of_dark hvP hp
        (h i i' j s).1 hs hp (heq.symm.trans hs), fun hq ↦
        let ⟨s, hs⟩ := exists_nonWhiteSym_of_dark hvQ hq; (h i i' j s).2 (heq.trans hs) hq hs⟩,
      fun hcc i i' j s ↦ ⟨fun hp hd hq ↦ (hcc i i' j (hp.trans hq.symm)).mp hd,
        fun hp hd hq ↦ (hcc i i' j (hp.trans hq.symm)).mpr hd⟩⟩
private lemma subsquare_lt_iff {S : LatinSquare (Fin 10)} {Ω : LatinSquare (Fin 4)}
    (h0 : ∀ c : Fin 4, Ω 0 c = c) : IsSquareSubsquareConsistentWith S Ω ↔
      (∀ i (c₁ c₂ : Fin 4), c₁ < c₂ → S i (omegaIdx c₁) = whiteSym c₁ →
          S i (omegaIdx c₂) ≠ whiteSym c₂) ∧ ∀ i (r₀ : Fin 3) (c₁ c₂ : Fin 4), c₁ < c₂ →
        S i (omegaIdx c₁) = whiteSym (Ω r₀.succ c₁) →
        S i (omegaIdx c₂) ≠ whiteSym (Ω r₀.succ c₂) := by
  rw [isSquareSubsquareConsistentWith_iff]
  refine ⟨fun hc ↦ ⟨fun i c₁ c₂ hlt h1 h2 ↦ (ne_of_lt hlt)
      (hc i 0 c₁ c₂ (by rwa [h0]) (by rwa [h0])),
    fun i r₀ c₁ c₂ hlt h1 h2 ↦ (ne_of_lt hlt) (hc i r₀.succ c₁ c₂ h1 h2)⟩,
    fun ⟨hr0, hs⟩ i r c₁ c₂ h1 h2 ↦ eq_of_lt_irrefl
      (fun a b ↦ S i (omegaIdx a) = whiteSym (Ω r a) ∧ S i (omegaIdx b) = whiteSym (Ω r b))
      (fun _ _ h ↦ ⟨h.2, h.1⟩) (Fin.cases (fun a b hab ⟨ha, hb⟩ ↦ by
          rw [h0 a] at ha; rw [h0 b] at hb; exact hr0 i a b hab ha hb)
        (fun r₀ a b hab ⟨ha, hb⟩ ↦ hs i r₀ a b hab ha hb) r) ⟨h1, h2⟩⟩
private lemma eval_squareSubsquareCNF_iff_of_or {S : LatinSquare (Fin 10)} {cell : CellMap}
    {σ : MyrvoldSATVar → Bool} (hcell : ∀ i j k, σ (cell i j k) = decide (S i j = k))
    (ho : σ .omegaChoice1 = true ∨ σ .omegaChoice2 = true) :
    (squareSubsquareCNF cell).eval σ = true ↔
      (σ .omegaChoice1 = true → IsSquareSubsquareConsistentWith S omega1) ∧
        (σ .omegaChoice2 = true → IsSquareSubsquareConsistentWith S omega2) := by
  have h1 := subsquare_lt_iff (S := S) (Ω := omega1) (by simp)
  have h2 := subsquare_lt_iff (S := S) (Ω := omega2) (fun c ↦ by fin_cases c <;> decide)
  simpa [-isSquareSubsquareConsistentWith_iff, -omega1_apply, -omega2_apply,
      squareSubsquareCNF, hcell] using ⟨fun ⟨hr0, hrr⟩ ↦
    ⟨fun hω ↦ h1.mpr ⟨hr0, fun i r₀ c₁ c₂ hlt hc ↦ (hrr i r₀ c₁ c₂ hlt).1 hω hc⟩,
     fun hω ↦ h2.mpr ⟨hr0, fun i r₀ c₁ c₂ hlt hc ↦ (hrr i r₀ c₁ c₂ hlt).2 hω hc⟩⟩,
    fun ⟨ho1, ho2⟩ ↦ ⟨ho.elim (fun hw ↦ (h1.mp (ho1 hw)).1) (fun hw ↦ (h2.mp (ho2 hw)).1),
      fun i r₀ c₁ c₂ hlt ↦ ⟨fun hω hc ↦ (h1.mp (ho1 hω)).2 i r₀ c₁ c₂ hlt hc,
        fun hω hc ↦ (h2.mp (ho2 hω)).2 i r₀ c₁ c₂ hlt hc⟩⟩⟩
private lemma eval_rowOrderCNF_iff_isRowsSorted {CS : ColouredSquare} {mt : MyrvoldType}
    {cell : CellMap} {σ : MyrvoldSATVar → Bool}
    (hrowW : ∀ i, CS.rowOmegaWhiteCount i = mt.sortedRowType i)
    (hcell : ∀ i j k, σ (cell i j k) = decide (CS.sq i j = k)) :
    (rowOrderCNF mt cell).eval σ = true ↔ CS.IsRowsSorted := by
  rw [ColouredSquare.isRowsSorted_iff]
  refine ⟨fun hord ↦ ⟨fun i i' hle ↦ by rw [hrowW, hrowW]; exact sortedRowType_mono mt hle,
      fun i i' hlt heq ↦ (row_lex_lt_iff_col_zero_lt CS.sq (ne_of_lt hlt)).mpr ?_⟩,
    fun ⟨_, hlex⟩ ↦ ?_⟩
  · simp only [rowOrderCNF, SatCNF.eval_flatMap_eq_true, List.mem_finRange, forall_const] at hord
    have hadj (r : Fin 9) (heq' : mt.sortedRowType r.castSucc = mt.sortedRowType r.succ) :
        CS.sq r.castSucc 0 < CS.sq r.succ 0 :=
      (lt_trichotomy (CS.sq r.castSucc 0) (CS.sq r.succ 0)).resolve_right fun h ↦ h.elim
        (fun he ↦ (Fin.castSucc_lt_succ).ne (CS.sq.col_injective 0 he)) fun hg ↦
          (by simpa [heq', hcell] using hord r : ∀ l k, l < k → CS.sq r.castSucc 0 = k →
            CS.sq r.succ 0 ≠ l) _ _ hg rfl rfl
    exact Fin.induction (motive := fun b ↦ i < b → mt.sortedRowType i = mt.sortedRowType b →
        CS.sq i 0 < CS.sq b 0) (fun h ↦ (Fin.not_lt_zero i h).elim)
      (fun r ih hlt' _ ↦ by
        have hle := Fin.le_castSucc_iff.mpr hlt'
        have h1 : mt.sortedRowType r.castSucc = mt.sortedRowType r.succ := by
          have := sortedRowType_mono mt hle
          have := sortedRowType_mono mt r.castSucc_lt_succ.le; omega
        exact (lt_or_eq_of_le hle).elim (fun h2 ↦ lt_trans (ih h2 (by omega)) (hadj r h1))
          (· ▸ hadj r h1)) i' hlt ((hrowW i).symm.trans (heq.trans (hrowW i')))
  · simp only [rowOrderCNF, SatCNF.eval_flatMap_eq_true, List.mem_finRange, forall_const]
    intro r; split_ifs with heq
    · simpa [hcell] using fun l k hlt_lk hk hl ↦ not_lt_of_gt hlt_lk <| hk ▸ hl ▸
        (row_lex_lt_iff_col_zero_lt CS.sq (Fin.castSucc_lt_succ).ne).mp (hlex r.castSucc r.succ
          Fin.castSucc_lt_succ ((hrowW r.castSucc).trans (heq.trans (hrowW r.succ).symm)))
    · exact SatCNF.eval_nil σ
private lemma row_eq_of_vals (r t : Fin 10 → Fin 10)
    (h0 : r 0 = t 0) (h1 : r 1 = t 1) (h2 : r 2 = t 2) (h3 : r 3 = t 3) (h4 : r 4 = t 4)
    (h5 : r 5 = t 5) (h6 : r 6 = t 6) (h7 : r 7 = t 7) (h8 : r 8 = t 8) (h9 : r 9 = t 9) :
    r = t := by funext j; fin_cases j <;> assumption
private lemma row_zero_normal_of_clauses {S : LatinSquare (Fin 10)} {σ : MyrvoldSATVar → Bool}
    (hcell : ∀ i j k, σ (.cellP i j k) = decide (S i j = k))
    (hr0 : rowZeroNormalCNF.eval σ = true) (hnd : ∀ j : Fin 6, σ (.darkP 0 j) = false) :
    reconstructCol S (fun i j ↦ σ (.darkP i j)) 0 = initialRowColour ∧
      (S 0 = initialRow1 ∨ S 0 = initialRow2 ∨ S 0 = initialRow3) := by
  have ⟨h00, h03, h04, h05, h07, h08, h09, hb31, hb32, hb21, hb22, hb11, hb12⟩ :
      S 0 0 = 0 ∧ S 0 3 = 4 ∧ S 0 4 = 5 ∧ S 0 5 = 6 ∧ S 0 7 = 7 ∧ S 0 8 = 8 ∧ S 0 9 = 9 ∧
        (S 0 6 = 3 → S 0 1 = 1) ∧ (S 0 6 = 3 → S 0 2 = 2) ∧ (S 0 6 = 2 → S 0 1 = 1) ∧
        (S 0 6 = 2 → S 0 2 = 3) ∧ (S 0 6 = 1 → S 0 1 = 2) ∧ (S 0 6 = 1 → S 0 2 = 3) := by
    simpa [rowZeroNormalCNF, hcell] using hr0
  have hne (j v : Fin 10) (hj : j ≠ 6) (hv : S 0 j = v) : S 0 6 ≠ v :=
    fun h ↦ hj (S.row_injective 0 (hv.trans h.symm))
  have h6 : S 0 6 = 3 ∨ S 0 6 = 2 ∨ S 0 6 = 1 :=
    (by decide : ∀ x : Fin 10, x ∉ ([0, 4, 5, 6, 7, 8, 9] : List (Fin 10)) →
        x = 3 ∨ x = 2 ∨ x = 1) (S 0 6) (by
      simp [hne 0 0 (by decide) h00, hne 3 4 (by decide) h03, hne 4 5 (by decide) h04,
        hne 5 6 (by decide) h05, hne 7 7 (by decide) h07, hne 8 8 (by decide) h08,
        hne 9 9 (by decide) h09])
  have hrow : S 0 = initialRow1 ∨ S 0 = initialRow2 ∨ S 0 = initialRow3 :=
    h6.imp (fun h3 ↦ row_eq_of_vals _ _ h00 (hb31 h3) (hb32 h3) h03 h04 h05 h3 h07 h08 h09) <|
      Or.imp (fun h2 ↦ row_eq_of_vals _ _ h00 (hb21 h2) (hb22 h2) h03 h04 h05 h2 h07 h08 h09)
        (fun h1 ↦ row_eq_of_vals _ _ h00 (hb11 h1) (hb12 h1) h03 h04 h05 h1 h07 h08 h09)
  exact ⟨by ext j; rcases hrow with hr | hr | hr <;>
    (simp only [reconstructCol, hnd, Bool.false_eq_true, ↓reduceIte, hr]; fin_cases j <;> decide),
    hrow⟩
end MyrvoldProofs
/-- Master soundness and completeness: `MyrvoldSATSpec mt₁ mt₂` is satisfiable iff there exists a
subsquare-consistent coloured TRP `(P, Q)` of ordered types `(mt₁, mt₂)` in normal form. -/
theorem exists_satisfying_myrvoldSATSpec_iff (mt₁ mt₂ : MyrvoldType) :
    (∃ σ : MyrvoldSATVar → Bool, MyrvoldSATSpec mt₁ mt₂ σ) ↔ ∃ P Q : ColouredSquare,
      IsColouredTRP P Q ∧ P.HasMyrvoldType mt₁ ∧ Q.HasMyrvoldType mt₂ ∧
        IsInNormalForm P Q ∧ IsSubsquareConsistent P.sq Q.sq := by
  refine ⟨fun ⟨σ, hspec⟩ ↦ ?_, fun ⟨P, Q, htrp, hmt₁, hmt₂, hnf, hsub⟩ ↦ ?_⟩
  · obtain ⟨hcnf, hcardP, hcardQ⟩ := myrvoldSATSpec_iff.mp hspec
    simp only [myrvoldCNF, SatCNF.eval_append, Bool.and_eq_true] at hcnf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLP, hLQ⟩, hLZ⟩, hcomp⟩, hcolP⟩, hcolQ⟩, hcons⟩, hsubP⟩, hsubQ⟩,
      homega⟩, hr0⟩, hordP⟩, hordQ⟩ := hcnf
    obtain ⟨P_sq, hP_sq⟩ := exists_latin_of_mapVars .cellP σ hLP
    obtain ⟨Q_sq, hQ_sq⟩ := exists_latin_of_mapVars .cellQ σ hLQ
    obtain ⟨Z_sq, hZ_sq⟩ := exists_latin_of_mapVars .cellZ σ hLZ
    obtain ⟨hP_mt, hP_rowW, hP_dark⟩ := hasMyrvoldType_reconstruct hP_sq hcolP hcardP
    obtain ⟨hQ_mt, hQ_rowW, hQ_dark⟩ := hasMyrvoldType_reconstruct hQ_sq hcolQ hcardQ
    have hvP := (ColouredSquare.hasMyrvoldType_iff.mp hP_mt).1
    have hvQ := (ColouredSquare.hasMyrvoldType_iff.mp hQ_mt).1
    have ho : σ .omegaChoice1 = true ∨ σ .omegaChoice2 = true := by simpa using homega
    obtain ⟨hP1, hP2⟩ := (eval_squareSubsquareCNF_iff_of_or hP_sq ho).mp hsubP
    obtain ⟨hQ1, hQ2⟩ := (eval_squareSubsquareCNF_iff_of_or hQ_sq ho).mp hsubQ
    obtain ⟨hcol0, hrow0⟩ := row_zero_normal_of_clauses hP_sq hr0 (by
      simpa [cardEqConstraint_iff, sortedRowType_zero mt₁, List.countP_eq_zero] using
        (hcardP.1 0).1)
    exact ⟨_, _, isColouredTRP_iff.mpr ⟨hvP, hvQ,
        (exists_compTRPTernaryCNF_iff_isTRP P_sq Q_sq).mp
          ⟨Z_sq, (eval_mapVars_compTRP hP_sq hQ_sq hZ_sq).symm.trans hcomp⟩,
        (eval_colourConsistencyCNF_iff hvP hvQ hP_sq hQ_sq hP_dark hQ_dark).mp hcons⟩,
      hP_mt, hQ_mt, isInNormalForm_iff.mpr
        ⟨(eval_rowOrderCNF_iff_isRowsSorted hP_rowW hP_sq).mp hordP,
         (eval_rowOrderCNF_iff_isRowsSorted hQ_rowW hQ_sq).mp hordQ, hcol0, hrow0⟩,
      isSubsquareConsistent_iff.mpr (ho.imp (fun h1 ↦ isSubsquareConsistentWith_iff.mpr
        ⟨hP1 h1, hQ1 h1⟩) (fun h2 ↦ isSubsquareConsistentWith_iff.mpr ⟨hP2 h2, hQ2 h2⟩))⟩
  · obtain ⟨hvP, hvQ, hisTRP, hcc⟩ := isColouredTRP_iff.mp htrp
    obtain ⟨hsortP, hsortQ, _, hrow0⟩ := isInNormalForm_iff.mp hnf
    obtain ⟨Z_sq, hPZ⟩ := (exists_compTRPTernaryCNF_iff_isTRP P.sq Q.sq).mpr hisTRP
    let chk (Ω : LatinSquare (Fin 4)) :=
      checkSquareSubsquareConsistent10 P.sq Ω && checkSquareSubsquareConsistent10 Q.sq Ω
    let σ : MyrvoldSATVar → Bool
      | .cellP i j k => decide (P.sq i j = k) | .cellQ i j k => decide (Q.sq i j = k)
      | .cellZ i j k => decide (Z_sq i j = k) | .omegaChoice1 => chk omega1
      | .whiteP i j => decide (P.col i (omegaIdx j) = .white)
      | .darkP i j => decide (P.col i (sigmaIdx j) = .dark)
      | .whiteQ i j => decide (Q.col i (omegaIdx j) = .white)
      | .darkQ i j => decide (Q.col i (sigmaIdx j) = .dark) | .omegaChoice2 => chk omega2
    obtain ⟨hcolP_ev, hcardP_ev, hrwP⟩ := eval_squareColourCNF_and_card_of_hasMyrvoldType
      .cellP .whiteP .darkP σ hmt₁ hsortP (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    obtain ⟨hcolQ_ev, hcardQ_ev, hrwQ⟩ := eval_squareColourCNF_and_card_of_hasMyrvoldType
      .cellQ .whiteQ .darkQ σ hmt₂ hsortQ (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hchk (Ω) : chk Ω = true ↔ IsSubsquareConsistentWith P.sq Q.sq Ω := by
      simp [chk, ← isSquareSubsquareConsistentWith_iff_check10, isSubsquareConsistentWith_iff]
    have ho : σ .omegaChoice1 = true ∨ σ .omegaChoice2 = true :=
      (isSubsquareConsistent_iff.mp hsub).imp (hchk omega1).mpr (hchk omega2).mpr
    refine ⟨σ, myrvoldSATSpec_iff.mpr ⟨?_, hcardP_ev, hcardQ_ev⟩⟩
    simp only [myrvoldCNF, SatCNF.eval_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eval_mapVars_latin .cellP P.sq σ fun _ _ _ ↦ rfl,
      eval_mapVars_latin .cellQ Q.sq σ fun _ _ _ ↦ rfl⟩,
      eval_mapVars_latin .cellZ Z_sq σ fun _ _ _ ↦ rfl⟩,
      (eval_mapVars_compTRP (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)).trans hPZ⟩,
      hcolP_ev⟩, hcolQ_ev⟩, (eval_colourConsistencyCNF_iff hvP hvQ (fun _ _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl) (fun _ _ ↦ by simp [σ]) (fun _ _ ↦ by simp [σ])).mpr hcc⟩,
      (eval_squareSubsquareCNF_iff_of_or (fun _ _ _ ↦ rfl) ho).mpr
        ⟨fun h ↦ (isSubsquareConsistentWith_iff.mp ((hchk omega1).mp h)).1,
         fun h ↦ (isSubsquareConsistentWith_iff.mp ((hchk omega2).mp h)).1⟩⟩,
      (eval_squareSubsquareCNF_iff_of_or (fun _ _ _ ↦ rfl) ho).mpr
        ⟨fun h ↦ (isSubsquareConsistentWith_iff.mp ((hchk omega1).mp h)).2,
         fun h ↦ (isSubsquareConsistentWith_iff.mp ((hchk omega2).mp h)).2⟩⟩, by simpa using ho⟩,
      by rcases hrow0 with hr | hr | hr <;> simpa [rowZeroNormalCNF, σ, hr] using by decide⟩,
      (eval_rowOrderCNF_iff_isRowsSorted hrwP fun _ _ _ ↦ rfl).mpr hsortP⟩,
      (eval_rowOrderCNF_iff_isRowsSorted hrwQ fun _ _ _ ↦ rfl).mpr hsortQ⟩

/-! ### Full Bailleux–Boufkhad totalizer CNF encoding for Myrvold coloured TRPs -/

/-- Identifier for the `52` colour-cardinality constraints in `squareColourCardSpec` for `P`
and `Q`. -/
inductive ColourCardId : Type
  | rowDarkP (i : Fin 10)
  | rowWhiteP (i : Fin 10)
  | colDarkP (j : Fin 6)
  | rowDarkQ (i : Fin 10)
  | rowWhiteQ (i : Fin 10)
  | colDarkQ (j : Fin 6)
  deriving DecidableEq, Repr

private def colourCardKeys : List ColourCardId :=
  (List.finRange 10).map .rowDarkP ++ (List.finRange 10).map .rowWhiteP ++
    (List.finRange 6).map .colDarkP ++ (List.finRange 10).map .rowDarkQ ++
    (List.finRange 10).map .rowWhiteQ ++ (List.finRange 6).map .colDarkQ

private def colourCardConstraint (mt₁ mt₂ : MyrvoldType) :
    ColourCardId → List MyrvoldSATVar × ℕ
  | .rowDarkP i => ((List.finRange 6).map (.darkP i ·), 2 * mt₁.sortedRowType i - 2)
  | .rowWhiteP i => ((List.finRange 4).map (.whiteP i ·), mt₁.sortedRowType i)
  | .colDarkP j => ((List.finRange 10).map (.darkP · j), 2)
  | .rowDarkQ i => ((List.finRange 6).map (.darkQ i ·), 2 * mt₂.sortedRowType i - 2)
  | .rowWhiteQ i => ((List.finRange 4).map (.whiteQ i ·), mt₂.sortedRowType i)
  | .colDarkQ j => ((List.finRange 10).map (.darkQ · j), 2)

/-- Expanded Bailleux–Boufkhad totalizer CNF for the row-type and column-dark cardinality
constraints of `(mt₁, mt₂)` (`52` constraints). -/
def colourCardTotalizerCNF (mt₁ mt₂ : MyrvoldType) :
    SatCNF (MyrvoldSATVar ⊕ (ColourCardId × TotalizerAux)) :=
  totalizerFamilyCNF colourCardKeys (colourCardConstraint mt₁ mt₂)

/-- Equisatisfiability of `colourCardTotalizerCNF mt₁ mt₂` with `squareColourCardSpec` on `P` and
`Q`. -/
theorem exists_colourCardTotalizerCNF_iff_squareColourCardSpec (mt₁ mt₂ : MyrvoldType)
    (σ : MyrvoldSATVar → Bool) :
    (∃ aux : ColourCardId × TotalizerAux → Bool,
        (colourCardTotalizerCNF mt₁ mt₂).eval (Sum.elim σ aux) = true) ↔
      squareColourCardSpec mt₁ .whiteP .darkP σ ∧
        squareColourCardSpec mt₂ .whiteQ .darkQ σ := by
  rw [colourCardTotalizerCNF, exists_totalizerFamilyCNF_iff]
  simp only [colourCardKeys, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun h ↦ ⟨⟨fun i ↦ ⟨h (.rowDarkP i) (by left; left; left; left; left; exact ⟨i, rfl⟩),
      h (.rowWhiteP i) (by left; left; left; left; right; exact ⟨i, rfl⟩)⟩,
      fun j ↦ h (.colDarkP j) (by left; left; left; right; exact ⟨j, rfl⟩)⟩,
      ⟨fun i ↦ ⟨h (.rowDarkQ i) (by left; left; right; exact ⟨i, rfl⟩),
        h (.rowWhiteQ i) (by left; right; exact ⟨i, rfl⟩)⟩,
        fun j ↦ h (.colDarkQ j) (by right; exact ⟨j, rfl⟩)⟩⟩,
    fun ⟨hP, hQ⟩ id hid ↦ ?_⟩
  rcases id with i | i | j | i | i | j
  · exact (hP.1 i).1
  · exact (hP.1 i).2
  · exact hP.2 j
  · exact (hQ.1 i).1
  · exact (hQ.1 i).2
  · exact hQ.2 j

/-- Auxiliary totalizer variables for the full `10 × 10` Myrvold CNF encoding (covering the `300`
Latin-square unit cardinality circuits for each of `P, Q, Z` and the `52` colour cardinality
circuits). -/
abbrev MyrvoldTotalizerAux : Type :=
  (Fin 3 × (Fin 3 × Fin 10 × Fin 10) × TotalizerAux) ⊕ (ColourCardId × TotalizerAux)

/-- Core Myrvold SAT CNF clauses excluding the Latin-square cardinality clauses. -/
private def myrvoldCoreCNF (mt₁ mt₂ : MyrvoldType) : SatCNF MyrvoldSATVar :=
  SatCNF.mapVars (fun ⟨t, i, j, k⟩ ↦ match t with
      | 0 => .cellP i j k | 1 => .cellQ i j k | 2 => .cellZ i j k) (compTRPTernaryCNF 10) ++
    squareColourCNF .cellP .whiteP .darkP ++ squareColourCNF .cellQ .whiteQ .darkQ ++
    colourConsistencyCNF ++ squareSubsquareCNF .cellP ++ squareSubsquareCNF .cellQ ++
    [[.pos .omegaChoice1, .pos .omegaChoice2]] ++ rowZeroNormalCNF ++ rowOrderCNF mt₁ .cellP ++
    rowOrderCNF mt₂ .cellQ

private lemma myrvoldCNF_eq_append (mt₁ mt₂ : MyrvoldType) :
    myrvoldCNF mt₁ mt₂ =
      SatCNF.mapVars (fun ⟨i, j, k⟩ ↦ .cellP i j k) (latinPairwiseCNF 10) ++
        SatCNF.mapVars (fun ⟨i, j, k⟩ ↦ .cellQ i j k) (latinPairwiseCNF 10) ++
        SatCNF.mapVars (fun ⟨i, j, k⟩ ↦ .cellZ i j k) (latinPairwiseCNF 10) ++
        myrvoldCoreCNF mt₁ mt₂ := by
  simp [myrvoldCNF, myrvoldCoreCNF, List.append_assoc]

/-- Pure propositional CNF encoding of the full `10 × 10` Myrvold search instance for ordered pair
`(mt₁, mt₂)`, expanding all Latin-square and colour-cardinality constraints via Bailleux–Boufkhad
totalizer circuits. -/
def myrvoldTotalizerCNF (mt₁ mt₂ : MyrvoldType) : SatCNF (MyrvoldSATVar ⊕ MyrvoldTotalizerAux) :=
  (latinTotalizerCNF 10).mapVars (Sum.map (fun ⟨i, j, k⟩ ↦ .cellP i j k) (fun a ↦ .inl (0, a))) ++
    (latinTotalizerCNF 10).mapVars
      (Sum.map (fun ⟨i, j, k⟩ ↦ .cellQ i j k) (fun a ↦ .inl (1, a))) ++
    (latinTotalizerCNF 10).mapVars
      (Sum.map (fun ⟨i, j, k⟩ ↦ .cellZ i j k) (fun a ↦ .inl (2, a))) ++
    (myrvoldCoreCNF mt₁ mt₂).mapVars Sum.inl ++
    (colourCardTotalizerCNF mt₁ mt₂).mapVars (Sum.map id Sum.inr)

/-- Pointwise equisatisfiability of `MyrvoldSATSpec mt₁ mt₂ σ` with extending `σ` to a satisfying
assignment of the expanded Bailleux–Boufkhad totalizer CNF `myrvoldTotalizerCNF mt₁ mt₂`. -/
theorem myrvoldSATSpec_iff_exists_myrvoldTotalizerCNF (mt₁ mt₂ : MyrvoldType)
    (σ : MyrvoldSATVar → Bool) :
    MyrvoldSATSpec mt₁ mt₂ σ ↔
      ∃ aux : MyrvoldTotalizerAux → Bool,
        (myrvoldTotalizerCNF mt₁ mt₂).eval (Sum.elim σ aux) = true := by
  rw [myrvoldSATSpec_iff, myrvoldCNF_eq_append]
  simp only [myrvoldTotalizerCNF, SatCNF.eval_append, Bool.and_eq_true, SatCNF.eval_mapVars]
  have hL (f : SquareVar 10 → MyrvoldSATVar) (t : Fin 3)
      (aux : MyrvoldTotalizerAux → Bool) :
      Sum.elim σ aux ∘ Sum.map f (fun a ↦ .inl (t, a)) =
        Sum.elim (σ ∘ f) (fun a ↦ aux (.inl (t, a))) := by
    ext x; rcases x with v | a <;> rfl
  have hC (aux : MyrvoldTotalizerAux → Bool) :
      Sum.elim σ aux ∘ Sum.map id Sum.inr = Sum.elim σ (fun a ↦ aux (.inr a)) := by
    ext x; rcases x with v | a <;> rfl
  have hcore (aux : MyrvoldTotalizerAux → Bool) : Sum.elim σ aux ∘ Sum.inl = σ := rfl
  refine ⟨fun ⟨⟨⟨⟨hP, hQ⟩, hZ⟩, hcore_ev⟩, hcardP, hcardQ⟩ ↦ ?_, fun ⟨aux, h⟩ ↦ ?_⟩
  · obtain ⟨auxP, hauxP⟩ := (exists_latinTotalizerCNF_iff_eval_latinPairwiseCNF
      (σ ∘ fun ⟨i, j, k⟩ ↦ .cellP i j k)).mpr hP
    obtain ⟨auxQ, hauxQ⟩ := (exists_latinTotalizerCNF_iff_eval_latinPairwiseCNF
      (σ ∘ fun ⟨i, j, k⟩ ↦ .cellQ i j k)).mpr hQ
    obtain ⟨auxZ, hauxZ⟩ := (exists_latinTotalizerCNF_iff_eval_latinPairwiseCNF
      (σ ∘ fun ⟨i, j, k⟩ ↦ .cellZ i j k)).mpr hZ
    obtain ⟨auxCol, hauxCol⟩ := (exists_colourCardTotalizerCNF_iff_squareColourCardSpec
      mt₁ mt₂ σ).mpr ⟨hcardP, hcardQ⟩
    let aux : MyrvoldTotalizerAux → Bool
      | .inl (0, a) => auxP a
      | .inl (1, a) => auxQ a
      | .inl (2, a) => auxZ a
      | .inr a => auxCol a
    refine ⟨aux, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [hL _ 0 aux]; exact hauxP
    · rw [hL _ 1 aux]; exact hauxQ
    · rw [hL _ 2 aux]; exact hauxZ
    · rw [hcore]; exact hcore_ev
    · rw [hC]; exact hauxCol
  · rcases h with ⟨⟨⟨⟨hP, hQ⟩, hZ⟩, hcore_ev⟩, hCol⟩
    rw [hL _ 0 aux] at hP
    rw [hL _ 1 aux] at hQ
    rw [hL _ 2 aux] at hZ
    rw [hcore] at hcore_ev
    rw [hC] at hCol
    have hP' := (exists_latinTotalizerCNF_iff_eval_latinPairwiseCNF _).mp ⟨_, hP⟩
    have hQ' := (exists_latinTotalizerCNF_iff_eval_latinPairwiseCNF _).mp ⟨_, hQ⟩
    have hZ' := (exists_latinTotalizerCNF_iff_eval_latinPairwiseCNF _).mp ⟨_, hZ⟩
    obtain ⟨hcardP, hcardQ⟩ :=
      (exists_colourCardTotalizerCNF_iff_squareColourCardSpec mt₁ mt₂ σ).mp ⟨_, hCol⟩
    exact ⟨⟨⟨⟨hP', hQ'⟩, hZ'⟩, hcore_ev⟩, hcardP, hcardQ⟩

/-- Equisatisfiability of the expanded Bailleux–Boufkhad CNF `myrvoldTotalizerCNF mt₁ mt₂` with
`MyrvoldSATSpec mt₁ mt₂`. -/
theorem satisfiable_myrvoldTotalizerCNF_iff_exists_myrvoldSATSpec (mt₁ mt₂ : MyrvoldType) :
    (myrvoldTotalizerCNF mt₁ mt₂).Satisfiable ↔
      ∃ σ : MyrvoldSATVar → Bool, MyrvoldSATSpec mt₁ mt₂ σ := by
  rw [SatCNF.satisfiable_iff]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ ∘ Sum.inl, (myrvoldSATSpec_iff_exists_myrvoldTotalizerCNF mt₁ mt₂ _).mpr
    ⟨τ ∘ Sum.inr, by
      have heq : Sum.elim (τ ∘ Sum.inl) (τ ∘ Sum.inr) = τ := by ext x; cases x <;> rfl
      rwa [heq]⟩⟩,
    fun ⟨σ, hσ⟩ ↦ let ⟨aux, haux⟩ :=
      (myrvoldSATSpec_iff_exists_myrvoldTotalizerCNF mt₁ mt₂ σ).mp hσ; ⟨Sum.elim σ aux, haux⟩⟩

/-- Master soundness and completeness of the expanded Bailleux–Boufkhad totalizer CNF
`myrvoldTotalizerCNF mt₁ mt₂`: it is satisfiable iff there exists a subsquare-consistent coloured
TRP `(P, Q)` of ordered types `(mt₁, mt₂)` in normal form. -/
theorem satisfiable_myrvoldTotalizerCNF_iff (mt₁ mt₂ : MyrvoldType) :
    (myrvoldTotalizerCNF mt₁ mt₂).Satisfiable ↔ ∃ P Q : ColouredSquare,
      IsColouredTRP P Q ∧ P.HasMyrvoldType mt₁ ∧ Q.HasMyrvoldType mt₂ ∧
        IsInNormalForm P Q ∧ IsSubsquareConsistent P.sq Q.sq :=
  (satisfiable_myrvoldTotalizerCNF_iff_exists_myrvoldSATSpec mt₁ mt₂).trans
    (exists_satisfying_myrvoldSATSpec_iff mt₁ mt₂)

attribute [nolint defsWithUnderscore]
  instReprMyrvoldSATVar instReprMyrvoldSATVar.repr TotalizerTree.outVar cardEqConstraint
  totalizerMergeCNF MyrvoldSATSpec SatCNF.eval latinCardSpec instDecidableEqTotalizerTree
  instDecidableEqTotalizerTree.decEq zhangOrthoCNF instReprTotalizerTree instReprTotalizerTree.repr
  directTRPCNF squareColourCNF zhangPhiSquare tripleTableAssign instReprColourCardId
  instReprColourCardId.repr myrvoldTotalizerCNF totalizerFamilyCNF squareAssign myrvoldCNF
  colourCardTotalizerCNF pairSquareAssign tripleSquareAssign squareSubsquareCNF
  instDecidableEqColourCardId instDecidableEqColourCardId.decEq latinTotalizerCNF
  MyrvoldTotalizerAux impClause SatLit.map latinPairwiseCNF SatCNF.Satisfiable
  TotalizerTree.auxAssign instDecidableEqSatLit instDecidableEqSatLit.decEq instReprSatLit
  instReprSatLit.repr totalizerEqCNF compTRPRedundantCNF SatCNF.mapVars SatCNF rowZeroNormalCNF
  colourConsistencyCNF SquareVar TotalizerTree.size TotalizerTree.cnf SatLit.eval
  TotalizerTree.ofList SatClause instDecidableEqMyrvoldSATVar instDecidableEqMyrvoldSATVar.decEq
  tableAssign TotalizerTree.leaves compTRPPrimaryCNF SatLit.negate TotalizerAux SatClause.eval
  compTRPTernaryCNF squareColourCardSpec rowOrderCNF

end Papers.arxiv_2503_10504
