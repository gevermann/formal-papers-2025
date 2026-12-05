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

Propositional CNF encodings, cardinality constraints, clause counts, and soundness/completeness
equivalences for `arXiv:2503.10504v2` under standard Lean axioms (`SatLit`/`SatClause`/`SatCNF`,
`impClause`, `cardEqConstraint`, `latinPairwiseCNF`, `directTRPCNF`, `compTRPTernaryCNF`,
`zhangOrthoCNF`/`zhangPhiSquare`, `MyrvoldSATVar`, and `MyrvoldSATSpec`).

## Main declarations

- `Papers.«arxiv-2503.10504».SatLit`, `Papers.«arxiv-2503.10504».SatClause`,
  `Papers.«arxiv-2503.10504».SatCNF`, `Papers.«arxiv-2503.10504».impClause`,
  `Papers.«arxiv-2503.10504».cardEqConstraint`
- `Papers.«arxiv-2503.10504».latinPairwiseCNF`, `Papers.«arxiv-2503.10504».length_latinPairwiseCNF`,
  `Papers.«arxiv-2503.10504».eval_latinPairwiseCNF_iff_existsUnique_latinSquare`
- `Papers.«arxiv-2503.10504».directTRPCNF`, `Papers.«arxiv-2503.10504».compTRPTernaryCNF`,
  `Papers.«arxiv-2503.10504».eval_compTRPTernaryCNF_eq_eval_primary`,
  `Papers.«arxiv-2503.10504».exists_compTRPTernaryCNF_iff_isTRP`
- `Papers.«arxiv-2503.10504».zhangOrthoCNF`, `Papers.«arxiv-2503.10504».zhangPhiSquare`,
  `Papers.«arxiv-2503.10504».exists_zhangOrthoCNF_iff_orthogonal`
- `Papers.«arxiv-2503.10504».MyrvoldSATVar`, `Papers.«arxiv-2503.10504».MyrvoldSATSpec`,
  `Papers.«arxiv-2503.10504».exists_satisfying_myrvoldSATSpec_iff`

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
end Papers.arxiv_2503_10504
