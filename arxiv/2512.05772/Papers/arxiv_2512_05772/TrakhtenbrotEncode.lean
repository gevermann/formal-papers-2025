module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.Encoding
public import Papers.arxiv_2512_05772.Semantics
public import CslibFrontier.Logics.FirstOrder.Raw.Primrec

/-!
# Trakhtenbrot Reduction Encoding for Non-R.E. Gödel Logics

This module builds the syntactic and semantic building blocks for the non-r.e. (`→`) direction of
the Baaz–Preining–Zach theorem (`main.tex:663-669`):

## Main definitions and results

- `transRaw`, `closeEx`, `congAxiom`, `rawAllPred`, `rawExPred`, `rawStrictLtA`: primitive
  recursive translation and crisp/strict-inequality formula combinators from
  `Cslib.Logic.FO.RawFormula` to `RawGFormula`.
- Semantic evaluation lemmas (`eval_rawDneg`, `eval_rawConjList_eq_one_iff`,
  `eval_rawAllPred_eq_one_iff`, `eval_rawExPred`, `eval_rawStrictLtA_eq_one`,
  `lt_of_eval_rawStrictLtA_gt`, `eval_congAxiom_eq_one_iff`, `eval_transRaw`, `eval_closeEx`).
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

/-! ### Relation indices and crisp translation of `Cslib.Logic.FO.RawFormula` -/

section Translation

/-- 0-ary conclusion atom index `A`. -/ abbrev relA : ℕ := 0

/-- 1-ary domain predicate index `Dom`. -/ abbrev relDom : ℕ := 0
/-- 1-ary zero predicate index `Zero`. -/ abbrev relZero : ℕ := 1
/-- 1-ary tree-node predicate index `Tree`. -/ abbrev relTree : ℕ := 2
/-- 1-ary tree-value predicate index `Q₁`. -/ abbrev relQ1 : ℕ := 3
/-- 1-ary threshold-domain predicate index `Thr`. -/ abbrev relThr : ℕ := 4
/-- 1-ary threshold-value predicate index `T`. -/ abbrev relT : ℕ := 5

/-- 2-ary domain equality index `Eq`. -/ abbrev relEq : ℕ := 0
/-- 2-ary domain strict-order index `Lt`. -/ abbrev relLt : ℕ := 1
/-- 2-ary successor-relation index `Succ`. -/ abbrev relSucc : ℕ := 2
/-- 2-ary tree-level relation index `Level`. -/ abbrev relLevel : ℕ := 3
/-- 2-ary tree-descendant relation index `Desc`. -/ abbrev relDesc : ℕ := 4
/-- 2-ary tree inorder strict-order index `LtT`. -/ abbrev relLtT : ℕ := 5
/-- 2-ary parameterized tree-value index `Q₂`. -/ abbrev relQ2 : ℕ := 6

/-- Double negation `¬¬φ` in `RawGFormula`. -/
def rawDneg (φ : RawGFormula) : RawGFormula := .imp (.imp φ .bot) .bot

/-- `rawTrue` sentence `⊥ ⊃ ⊥` for empty conjunctions. -/
private def rawTop : RawGFormula := .imp .bot .bot

/-- Conjunction of a list of raw formulas. -/
def rawConjList : List RawGFormula → RawGFormula
  | [] => rawTop
  | a :: rest => .and a (rawConjList rest)

/-- Prefix `k` universal quantifiers on a raw formula. -/
def rawAlls : ℕ → RawGFormula → RawGFormula
  | 0, φ => φ
  | k + 1, φ => .all (rawAlls k φ)

/-- Crisp unary atom `¬¬R(x_i)`. -/
def rawRel1 (R i : ℕ) : RawGFormula := rawDneg (.rel R [.var i])

/-- Crisp binary atom `¬¬R(x_i, x_j)`. -/
def rawRel2 (R i j : ℕ) : RawGFormula := rawDneg (.rel R [.var i, .var j])

/-- Bounded universal quantifier `∀ x_k, ¬¬R(x_k) → φ`. -/
def rawAllPred (R k : ℕ) (φ : RawGFormula) : RawGFormula := .all (.imp (rawRel1 R k) φ)

/-- Bounded existential quantifier `∃ x_k, ¬¬R(x_k) ∧ φ`. -/
def rawExPred (R k : ℕ) (φ : RawGFormula) : RawGFormula := .ex (.and (rawRel1 R k) φ)

/-- Strict inequality gadget `(ψ ⊃ φ) ⊃ A` relative to conclusion atom `A`. -/
def rawStrictLtA (φ ψ : RawGFormula) : RawGFormula :=
  .imp (.imp ψ φ) (.rel relA [])

@[simp] theorem varBound_rawRel1 (R i : ℕ) : (rawRel1 R i).varBound = i + 1 := by
  simp [rawRel1, rawDneg]

@[simp] theorem varBound_rawRel2 (R i j : ℕ) :
    (rawRel2 R i j).varBound = max (i + 1) (j + 1) := by
  simp [rawRel2, rawDneg]

@[simp] theorem varBound_rawAllPred (R k : ℕ) (φ : RawGFormula) :
    (rawAllPred R k φ).varBound = max (k + 1) φ.varBound - 1 := by
  simp [rawAllPred]

@[simp] theorem varBound_rawExPred (R k : ℕ) (φ : RawGFormula) :
    (rawExPred R k φ).varBound = max (k + 1) φ.varBound - 1 := by
  simp [rawExPred]

@[simp] theorem varBound_rawStrictLtA (φ ψ : RawGFormula) :
    (rawStrictLtA φ ψ).varBound = max ψ.varBound φ.varBound := by
  simp [rawStrictLtA]

@[simp] theorem varBound_rawConjList_nil : (rawConjList []).varBound = 0 := by
  simp [rawConjList, rawTop]

@[simp] theorem varBound_rawConjList_cons (a : RawGFormula) (rest : List RawGFormula) :
    (rawConjList (a :: rest)).varBound = max a.varBound (rawConjList rest).varBound := by
  simp [rawConjList]

private abbrev rawAllDom (k : ℕ) (φ : RawGFormula) : RawGFormula := rawAllPred relDom k φ
private abbrev rawExDom (k : ℕ) (φ : RawGFormula) : RawGFormula := rawExPred relDom k φ

/-- Replace every occurrence of variable `x` with variable `lvl` in a raw term. -/
def substVarTerm (x lvl : ℕ) : RawGTerm → RawGTerm
  | .var i => if i = x then .var lvl else .var i
  | .func f args => .func f (args.map (substVarTerm x lvl))
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [RawGTerm.func.sizeOf_spec]; omega

theorem substVarTerm_var (x lvl i : ℕ) :
    substVarTerm x lvl (.var i) = if i = x then .var lvl else .var i := by rw [substVarTerm]

theorem substVarTerm_func (x lvl f : ℕ) (args : List RawGTerm) :
    substVarTerm x lvl (.func f args) = .func f (args.map (substVarTerm x lvl)) := by
  rw [substVarTerm]

/-- Replace every occurrence of variable `x` with variable `lvl` in a raw formula. -/
def substVar (x lvl : ℕ) : RawGFormula → RawGFormula
  | .bot => .bot
  | .rel R args => .rel R (args.map (substVarTerm x lvl))
  | .and φ ψ => .and (substVar x lvl φ) (substVar x lvl ψ)
  | .or φ ψ => .or (substVar x lvl φ) (substVar x lvl ψ)
  | .imp φ ψ => .imp (substVar x lvl φ) (substVar x lvl ψ)
  | .all φ => .all (substVar x lvl φ)
  | .ex φ => .ex (substVar x lvl φ)

theorem varBound_substVarTerm {x lvl d : ℕ} (hlvl : lvl < d) :
    ∀ {t : RawGTerm}, t.varBound ≤ d → (substVarTerm x lvl t).varBound ≤ d
  | .var i, ht => by
    rw [substVarTerm_var]
    split_ifs <;> simp only [RawGTerm.varBound_var] at ht ⊢ <;> omega
  | .func f args, ht => by
    rw [substVarTerm_func, RawGTerm.varBound_func]
    have hfold : ∀ l : List RawGTerm, (∀ u ∈ l, (substVarTerm x lvl u).varBound ≤ d) →
        (l.map (substVarTerm x lvl)).foldr (fun u acc ↦ max u.varBound acc) 0 ≤ d := by
      intro l
      induction l with
      | nil => intro _; exact Nat.zero_le d
      | cons a rest ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (h a List.mem_cons_self) (ih fun u hu ↦ h u (List.mem_cons_of_mem a hu))
    exact hfold args fun u hu ↦
      varBound_substVarTerm hlvl (le_trans (RawGTerm.mem_le_varBound_func hu) ht)
termination_by t _ => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hu
  simp only [RawGTerm.func.sizeOf_spec]; omega

theorem varBound_substVar {x lvl : ℕ} :
    ∀ {d : ℕ} {φ : RawGFormula}, lvl < d → φ.varBound ≤ d → (substVar x lvl φ).varBound ≤ d
  | _, .bot, _, _ => by simp only [substVar, RawGFormula.varBound_bot]; exact Nat.zero_le _
  | d, .rel R args, hlvl, hφ => by
    simp only [substVar, RawGFormula.varBound_rel]
    have hfold : ∀ l : List RawGTerm, (∀ u ∈ l, u.varBound ≤ d) →
        (l.map (substVarTerm x lvl)).foldr (fun u acc ↦ max u.varBound acc) 0 ≤ d := by
      intro l
      induction l with
      | nil => intro _; exact Nat.zero_le d
      | cons a rest ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (varBound_substVarTerm hlvl (h a List.mem_cons_self))
          (ih fun u hu ↦ h u (List.mem_cons_of_mem a hu))
    exact hfold args fun u hu ↦
      le_trans (mem_le_foldr_max hu) (RawGFormula.varBound_rel R args ▸ hφ)
  | d, .and φ ψ, hlvl, hφ => by
    simp only [substVar, RawGFormula.varBound_and, max_le_iff] at hφ ⊢
    exact ⟨varBound_substVar hlvl hφ.1, varBound_substVar hlvl hφ.2⟩
  | d, .or φ ψ, hlvl, hφ => by
    simp only [substVar, RawGFormula.varBound_or, max_le_iff] at hφ ⊢
    exact ⟨varBound_substVar hlvl hφ.1, varBound_substVar hlvl hφ.2⟩
  | d, .imp φ ψ, hlvl, hφ => by
    simp only [substVar, RawGFormula.varBound_imp, max_le_iff] at hφ ⊢
    exact ⟨varBound_substVar hlvl hφ.1, varBound_substVar hlvl hφ.2⟩
  | d, .all φ, hlvl, hφ => by
    simp only [substVar, RawGFormula.varBound_all] at hφ ⊢
    have h1 : φ.varBound ≤ d + 1 := by omega
    have h2 := varBound_substVar (x := x) (lvl := lvl) (d := d + 1) (by omega) h1
    omega
  | d, .ex φ, hlvl, hφ => by
    simp only [substVar, RawGFormula.varBound_ex] at hφ ⊢
    have h1 : φ.varBound ≤ d + 1 := by omega
    have h2 := varBound_substVar (x := x) (lvl := lvl) (d := d + 1) (by omega) h1
    omega

/-- Translate a `Cslib.Logic.FO.RawFormula` with all variable indices `< B` at quantifier depth `d`
into a crisp `RawGFormula` with free variables in `{0, …, B + d - 1}`. -/
def transRaw (B : ℕ) : ℕ → Cslib.Logic.FO.RawFormula → RawGFormula
  | _, .falsum => .bot
  | _, .equal x y => rawRel2 relEq x y
  | _, .rel r args => rawDneg (.rel (r + 10) (args.map .var))
  | d, .imp φ ψ => .imp (transRaw B d φ) (transRaw B d ψ)
  | d, .all x φ => rawAllDom (B + d) (substVar x (B + d) (transRaw B (d + 1) φ))

@[simp] theorem transRaw_falsum (B d : ℕ) : transRaw B d .falsum = .bot := by rfl
@[simp] theorem transRaw_equal (B d x y : ℕ) : transRaw B d (.equal x y) = rawRel2 relEq x y := by
  rfl
@[simp] theorem transRaw_rel (B d r : ℕ) (args : List ℕ) :
    transRaw B d (.rel r args) = rawDneg (.rel (r + 10) (args.map .var)) := by rfl
@[simp] theorem transRaw_imp (B d : ℕ) (φ ψ : Cslib.Logic.FO.RawFormula) :
    transRaw B d (.imp φ ψ) = .imp (transRaw B d φ) (transRaw B d ψ) := by rfl
@[simp] theorem transRaw_all (B d x : ℕ) (φ : Cslib.Logic.FO.RawFormula) :
    transRaw B d (.all x φ) =
      rawAllPred relDom (B + d) (substVar x (B + d) (transRaw B (d + 1) φ)) := by rfl

theorem varBound_transRaw {B : ℕ} :
    ∀ (φ : Cslib.Logic.FO.RawFormula) (d : ℕ),
      φ.varBound ≤ B → (transRaw B d φ).varBound ≤ B + d
  | .falsum, _, _ => by simp only [transRaw, RawGFormula.varBound_bot]; exact Nat.zero_le _
  | .equal x y, d, h => by
    simp only [Cslib.Logic.FO.RawFormula.varBound] at h
    simp only [transRaw, rawRel2, rawDneg, RawGFormula.varBound_imp, RawGFormula.varBound_bot,
      RawGFormula.varBound_rel, List.foldr_cons, List.foldr_nil, RawGTerm.varBound_var]
    omega
  | .rel r args, d, h => by
    simp only [Cslib.Logic.FO.RawFormula.varBound] at h
    simp only [transRaw, rawDneg, RawGFormula.varBound_imp, RawGFormula.varBound_bot,
      RawGFormula.varBound_rel, max_eq_left (Nat.zero_le _)]
    have hfold : ∀ l : List ℕ, (l.map (· + 1)).foldr max 0 ≤ B →
        (l.map RawGTerm.var).foldr (fun t acc ↦ max t.varBound acc) 0 ≤ B + d := by
      intro l
      induction l with
      | nil => intro _; exact Nat.zero_le _
      | cons a rest ih =>
        intro hl
        simp only [List.map_cons, List.foldr_cons, RawGTerm.varBound_var] at hl ⊢
        have h1 : a + 1 ≤ B := le_trans (le_max_left _ _) hl
        have h2 := ih (le_trans (le_max_right _ _) hl)
        omega
    exact hfold args h
  | .imp φ ψ, d, h => by
    simp only [Cslib.Logic.FO.RawFormula.varBound, max_le_iff] at h
    simp only [transRaw, RawGFormula.varBound_imp, max_le_iff]
    exact ⟨varBound_transRaw φ d h.1, varBound_transRaw ψ d h.2⟩
  | .all x φ, d, h => by
    simp only [Cslib.Logic.FO.RawFormula.varBound, max_le_iff] at h
    have hsub := varBound_substVar (x := x) (lvl := B + d) (d := B + d + 1) (by omega)
      (varBound_transRaw φ (d + 1) h.2)
    simp only [transRaw, rawAllDom, varBound_rawAllPred]
    omega

/-- Existentially close free variables `0, …, B - 1` inside `Dom`. -/
def closeEx : ℕ → RawGFormula → RawGFormula
  | 0, φ => φ
  | k + 1, φ => closeEx k (rawExDom k φ)

theorem varBound_closeEx :
    ∀ (k : ℕ) (φ : RawGFormula), φ.varBound ≤ k → (closeEx k φ).varBound = 0
  | 0, φ, h => Nat.eq_zero_of_le_zero h
  | k + 1, φ, h => by
    refine varBound_closeEx k _ ?_
    simp only [rawExDom, varBound_rawExPred]
    omega

/-- Congruence axiom for relation `r + 10` of arity `k` with respect to `relEq` on `Dom`. -/
def congAxiom (rk : ℕ × ℕ) : RawGFormula :=
  let r := rk.1
  let k := rk.2
  let prems := (List.range k).map fun i ↦
    RawGFormula.and (RawGFormula.and (rawRel1 relDom i) (rawRel1 relDom (k + i)))
      (rawRel2 relEq i (k + i))
  let lhs := rawDneg (.rel (r + 10) ((List.range k).map .var))
  let rhs := rawDneg (.rel (r + 10) ((List.range k).map fun i ↦ .var (k + i)))
  rawAlls (2 * k) (.imp (rawConjList prems) (.imp lhs rhs))

theorem varBound_rawAlls : ∀ (k : ℕ) (φ : RawGFormula), (rawAlls k φ).varBound = φ.varBound - k
  | 0, _ => rfl
  | k + 1, φ => by
    simp only [rawAlls, RawGFormula.varBound_all, varBound_rawAlls k φ]
    omega

theorem varBound_rawConjList :
    ∀ {l : List RawGFormula} {d : ℕ}, (∀ a ∈ l, a.varBound ≤ d) → (rawConjList l).varBound ≤ d
  | [], d, _ => by simp [rawConjList, rawTop]
  | a :: rest, d, hl => by
    simp only [rawConjList, RawGFormula.varBound_and]
    exact max_le (hl a List.mem_cons_self)
      (varBound_rawConjList fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

theorem varBound_congAxiom (rk : ℕ × ℕ) : (congAxiom rk).varBound = 0 := by
  rcases rk with ⟨r, k⟩
  dsimp only [congAxiom]
  rw [varBound_rawAlls]
  have hprems : (rawConjList ((List.range k).map fun i ↦
      RawGFormula.and (RawGFormula.and (rawRel1 relDom i) (rawRel1 relDom (k + i)))
        (rawRel2 relEq i (k + i)))).varBound ≤ 2 * k := by
    refine varBound_rawConjList fun a ha ↦ ?_
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    have hik : i < k := List.mem_range.mp hi
    simp only [rawRel1, rawRel2, rawDneg, RawGFormula.varBound_and, RawGFormula.varBound_imp,
      RawGFormula.varBound_bot, RawGFormula.varBound_rel, List.foldr_cons, List.foldr_nil,
      RawGTerm.varBound_var]
    omega
  have hargs : ∀ (f : ℕ → ℕ), (∀ i < k, f i < 2 * k) →
      (((List.range k).map fun i ↦ RawGTerm.var (f i)).foldr
        (fun t acc ↦ max t.varBound acc) 0) ≤ 2 * k := by
    intro f hf
    have hgen : ∀ l : List ℕ, (∀ i ∈ l, f i < 2 * k) →
        (l.map fun i ↦ RawGTerm.var (f i)).foldr (fun t acc ↦ max t.varBound acc) 0 ≤ 2 * k := by
      intro l
      induction l with
      | nil => intro _; exact Nat.zero_le _
      | cons a rest ih =>
        intro hl
        simp only [List.map_cons, List.foldr_cons, RawGTerm.varBound_var]
        have h1 := hl a List.mem_cons_self
        have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
        omega
    exact hgen (List.range k) fun i hi ↦ hf i (List.mem_range.mp hi)
  have hlhs : ((List.range k).map RawGTerm.var).foldr (fun t acc ↦ max t.varBound acc) 0 ≤ 2 * k :=
    hargs (fun i ↦ i) (fun i hi ↦ by omega)
  have hrhs := hargs (fun i ↦ k + i) (fun i hi ↦ by omega)
  simp only [rawDneg, RawGFormula.varBound_imp, RawGFormula.varBound_bot,
    RawGFormula.varBound_rel]
  omega

end Translation

/-! ### Primitive recursiveness of translation building blocks -/

section PrimrecReduction

open Primrec

theorem primrec_rawDneg : Primrec rawDneg :=
  RawGFormula.primrec_imp (RawGFormula.primrec_imp Primrec.id (const RawGFormula.bot))
    (const RawGFormula.bot)

theorem primrec_rawConjList : Primrec rawConjList :=
  (list_foldr Primrec.id (const rawTop)
    (RawGFormula.primrec_and (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l ↦ by
      induction l with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.foldr_cons, id_eq] at ih ⊢
        simp only [rawConjList]
        exact congrArg (RawGFormula.and a) ih

private theorem primrec₂_rawAlls : Primrec₂ rawAlls := by
  have hfold : ∀ (k : ℕ) (φ : RawGFormula),
      (List.range k).foldr (fun _ acc ↦ RawGFormula.all acc) φ = rawAlls k φ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro φ
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih]
      clear ih
      induction k with
      | zero => rfl
      | succ m ihm => simp only [rawAlls, ihm]
  exact (list_foldr (list_range.comp fst) snd
    (RawGFormula.primrec_all (snd.comp snd)).to₂).of_eq fun p ↦ hfold p.1 p.2

private theorem primrec₂_substVarTerm : Primrec₂ (fun p : ℕ × ℕ ↦ substVarTerm p.1 p.2) := by
  refine RawGTerm.primrec₂_of_rec (fun p : ℕ × ℕ ↦ substVarTerm p.1 p.2)
    (Primrec.ite (Primrec.eq.comp snd (fst.comp fst))
      (RawGTerm.primrec_var.comp (snd.comp fst)) (RawGTerm.primrec_var.comp snd)).to₂
    (RawGTerm.primrec_func.comp (fst.comp snd) (snd.comp snd)).to₂
    (fun p i ↦ by simp [substVarTerm_var])
    (fun p f args ↦ by simp [substVarTerm_func])

private theorem primrec₂_substVar : Primrec₂ (fun p : ℕ × ℕ ↦ substVar p.1 p.2) := by
  refine RawGFormula.primrec₂_of_rec (fun p : ℕ × ℕ ↦ substVar p.1 p.2)
    (const .bot)
    (RawGFormula.primrec_rel (fst.comp snd)
      (list_map (snd.comp snd) (primrec₂_substVarTerm.comp (fst.comp fst) snd).to₂)).to₂
    (RawGFormula.primrec_and (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (RawGFormula.primrec_or (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (RawGFormula.primrec_imp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (RawGFormula.primrec_all (snd.comp snd)).to₂
    (RawGFormula.primrec_ex (snd.comp snd)).to₂
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def transTableAux (BD : ℕ × ℕ) : Cslib.Logic.FO.RawFormula → List RawGFormula
  | .falsum => (List.range (BD.2 + 1)).map fun _ ↦ .bot
  | .equal x y => (List.range (BD.2 + 1)).map fun _ ↦ rawRel2 relEq x y
  | .rel r args => (List.range (BD.2 + 1)).map fun _ ↦ rawDneg (.rel (r + 10) (args.map .var))
  | .imp φ ψ =>
    let l₁ := transTableAux BD φ
    let l₂ := transTableAux BD ψ
    (List.range (BD.2 + 1)).map fun d ↦ .imp (l₁.getD d .bot) (l₂.getD d .bot)
  | .all x φ =>
    let l := transTableAux BD φ
    (List.range (BD.2 + 1)).map fun d ↦
      rawAllDom (BD.1 + d) (substVar x (BD.1 + d) (l.getD (d + 1) .bot))

private theorem transTableAux_getD {B D : ℕ} :
    ∀ (φ : Cslib.Logic.FO.RawFormula) {d : ℕ}, d + φ.quantifierDepth ≤ D →
      (transTableAux (B, D) φ).getD d .bot = transRaw B d φ
  | .falsum, d, hd => by
    simp only [transTableAux, transRaw, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show d < D + 1 by omega), Option.map_some, Option.getD_some]
  | .equal x y, d, hd => by
    simp only [transTableAux, transRaw, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show d < D + 1 by omega), Option.map_some, Option.getD_some]
  | .rel r args, d, hd => by
    simp only [transTableAux, transRaw, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show d < D + 1 by omega), Option.map_some, Option.getD_some]
  | .imp φ ψ, d, hd => by
    simp only [Cslib.Logic.FO.RawFormula.quantifierDepth_imp] at hd
    have hd1 : d + φ.quantifierDepth ≤ D := by omega
    have hd2 : d + ψ.quantifierDepth ≤ D := by omega
    simp only [transTableAux, transRaw, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show d < D + 1 by omega), Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
      transTableAux_getD φ hd1, transTableAux_getD ψ hd2]
  | .all x φ, d, hd => by
    simp only [Cslib.Logic.FO.RawFormula.quantifierDepth_all] at hd
    have hd1 : (d + 1) + φ.quantifierDepth ≤ D := by omega
    simp only [transTableAux, transRaw, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show d < D + 1 by omega), Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, transTableAux_getD φ hd1]

private theorem primrec₂_transTableAux : Primrec₂ transTableAux := by
  have hrep : ∀ {α : Type} [Primcodable α] {n : α → ℕ} {f : α → RawGFormula},
      Primrec n → Primrec f → Primrec fun a ↦ (List.range (n a)).map (fun _ ↦ f a) :=
    fun hn hf ↦ list_map (list_range.comp hn) (hf.comp fst).to₂
  let hD1 : Primrec fun BD : ℕ × ℕ ↦ BD.2 + 1 := succ.comp snd
  have hbot : Primrec fun BD : ℕ × ℕ ↦ (List.range (BD.2 + 1)).map fun _ ↦ RawGFormula.bot :=
    hrep hD1 (const RawGFormula.bot)
  have heq : Primrec₂ fun (BD : ℕ × ℕ) (xy : ℕ × ℕ) ↦
      (List.range (BD.2 + 1)).map fun _ ↦ rawRel2 relEq xy.1 xy.2 :=
    (hrep (hD1.comp fst)
      (primrec_rawDneg.comp (RawGFormula.primrec_rel (const relEq)
        (list_cons.comp (RawGTerm.primrec_var.comp (fst.comp snd))
          (list_cons.comp (RawGTerm.primrec_var.comp (snd.comp snd)) (const [])))))).to₂
  have hrel : Primrec₂ fun (BD : ℕ × ℕ) (ra : ℕ × List ℕ) ↦
      (List.range (BD.2 + 1)).map fun _ ↦ rawDneg (.rel (ra.1 + 10) (ra.2.map .var)) :=
    (hrep (hD1.comp fst)
      (primrec_rawDneg.comp (RawGFormula.primrec_rel
        (nat_add.comp (fst.comp snd) (const 10))
        (list_map (snd.comp snd) (RawGTerm.primrec_var.comp snd).to₂)))).to₂
  have himp : Primrec₂ fun (BD : ℕ × ℕ)
      (p : (Cslib.Logic.FO.RawFormula × Cslib.Logic.FO.RawFormula) ×
        (List RawGFormula × List RawGFormula)) ↦
      (List.range (BD.2 + 1)).map fun d ↦
        RawGFormula.imp (p.2.1.getD d .bot) (p.2.2.getD d .bot) :=
    (list_map (list_range.comp (hD1.comp fst))
      (RawGFormula.primrec_imp
        (option_getD.comp (list_getElem?.comp (fst.comp (snd.comp (snd.comp fst))) snd)
          (const RawGFormula.bot))
        (option_getD.comp (list_getElem?.comp (snd.comp (snd.comp (snd.comp fst))) snd)
          (const .bot))).to₂).to₂
  have hall : Primrec₂ fun (BD : ℕ × ℕ)
      (p : (ℕ × Cslib.Logic.FO.RawFormula) × List RawGFormula) ↦
      (List.range (BD.2 + 1)).map fun d ↦
        rawAllDom (BD.1 + d) (substVar p.1.1 (BD.1 + d) (p.2.getD (d + 1) .bot)) := by
    let hBd : Primrec fun q : ((ℕ × ℕ) × (ℕ × Cslib.Logic.FO.RawFormula) × List RawGFormula) × ℕ ↦
        q.1.1.1 + q.2 := nat_add.comp (fst.comp (fst.comp fst)) snd
    let hdom : Primrec fun q :
        ((ℕ × ℕ) × (ℕ × Cslib.Logic.FO.RawFormula) × List RawGFormula) × ℕ ↦
        rawRel1 relDom (q.1.1.1 + q.2) :=
      primrec_rawDneg.comp (RawGFormula.primrec_rel (const relDom)
        (list_cons.comp (RawGTerm.primrec_var.comp hBd) (const [])))
    let hinner : Primrec fun q :
        ((ℕ × ℕ) × (ℕ × Cslib.Logic.FO.RawFormula) × List RawGFormula) × ℕ ↦
        substVar q.1.2.1.1 (q.1.1.1 + q.2) (q.1.2.2.getD (q.2 + 1) .bot) :=
      primrec₂_substVar.comp
        (pair (fst.comp (fst.comp (snd.comp fst))) hBd)
        (option_getD.comp (list_getElem?.comp (snd.comp (snd.comp fst)) (succ.comp snd))
          (const RawGFormula.bot))
    exact (list_map (list_range.comp (hD1.comp fst))
      (RawGFormula.primrec_all (RawGFormula.primrec_imp hdom hinner)).to₂).to₂
  exact Cslib.Logic.FO.RawFormula.primrec₂_of_rec transTableAux hbot heq hrel himp hall
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem primrec₂_closeEx : Primrec₂ closeEx := by
  have hfold : ∀ (k : ℕ) (φ : RawGFormula),
      (List.range k).foldr (fun i acc ↦ rawExDom i acc) φ = closeEx k φ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro φ
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, closeEx]
      exact ih (rawExDom k φ)
  have hstep : Primrec₂ fun (_ : ℕ × RawGFormula) (q : ℕ × RawGFormula) ↦ rawExDom q.1 q.2 :=
    (RawGFormula.primrec_ex (RawGFormula.primrec_and
      (primrec_rawDneg.comp (RawGFormula.primrec_rel (const relDom)
        (list_cons.comp (RawGTerm.primrec_var.comp (fst.comp snd)) (const []))))
      (snd.comp snd))).to₂
  exact (list_foldr (list_range.comp fst) snd hstep).of_eq fun p ↦ hfold p.1 p.2

theorem primrec_congAxiom : Primrec congAxiom := by
  have hprems : Primrec fun rk : ℕ × ℕ ↦
      (List.range rk.2).map fun i ↦
        RawGFormula.and (RawGFormula.and (rawRel1 relDom i) (rawRel1 relDom (rk.2 + i)))
          (rawRel2 relEq i (rk.2 + i)) := by
    let hki : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 + q.2 := nat_add.comp (snd.comp fst) snd
    let hd1 : Primrec fun q : (ℕ × ℕ) × ℕ ↦ rawRel1 relDom q.2 :=
      primrec_rawDneg.comp (RawGFormula.primrec_rel (const relDom)
        (list_cons.comp (RawGTerm.primrec_var.comp snd) (const [])))
    let hd2 : Primrec fun q : (ℕ × ℕ) × ℕ ↦ rawRel1 relDom (q.1.2 + q.2) :=
      primrec_rawDneg.comp (RawGFormula.primrec_rel (const relDom)
        (list_cons.comp (RawGTerm.primrec_var.comp hki) (const [])))
    let heq : Primrec fun q : (ℕ × ℕ) × ℕ ↦ rawRel2 relEq q.2 (q.1.2 + q.2) :=
      primrec_rawDneg.comp (RawGFormula.primrec_rel (const relEq)
        (list_cons.comp (RawGTerm.primrec_var.comp snd)
          (list_cons.comp (RawGTerm.primrec_var.comp hki) (const []))))
    exact list_map (list_range.comp snd)
      (RawGFormula.primrec_and (RawGFormula.primrec_and hd1 hd2) heq).to₂
  have hlhs : Primrec fun rk : ℕ × ℕ ↦
      rawDneg (.rel (rk.1 + 10) ((List.range rk.2).map .var)) :=
    primrec_rawDneg.comp (RawGFormula.primrec_rel (nat_add.comp fst (const 10))
      (list_map (list_range.comp snd) (RawGTerm.primrec_var.comp snd).to₂))
  have hrhs : Primrec fun rk : ℕ × ℕ ↦
      rawDneg (.rel (rk.1 + 10) ((List.range rk.2).map fun i ↦ .var (rk.2 + i))) :=
    primrec_rawDneg.comp (RawGFormula.primrec_rel (nat_add.comp fst (const 10))
      (list_map (list_range.comp snd)
        (RawGTerm.primrec_var.comp (nat_add.comp (snd.comp fst) snd)).to₂))
  exact primrec₂_rawAlls.comp (nat_mul.comp (const 2) snd)
    (RawGFormula.primrec_imp (primrec_rawConjList.comp hprems)
      (RawGFormula.primrec_imp hlhs hrhs))

theorem primrec_transClosed :
    Primrec fun φ : Cslib.Logic.FO.RawFormula ↦ closeEx φ.varBound (transRaw φ.varBound 0 φ) := by
  have h1 : Primrec fun φ : Cslib.Logic.FO.RawFormula ↦
      (transTableAux (φ.varBound, φ.quantifierDepth) φ).getD 0 .bot :=
    option_getD.comp
      (list_getElem?.comp
        (primrec₂_transTableAux.comp
          (pair Cslib.Logic.FO.RawFormula.primrec_varBound
            Cslib.Logic.FO.RawFormula.primrec_quantifierDepth)
          Primrec.id)
        (const 0))
      (const RawGFormula.bot)
  have h2 : Primrec fun φ : Cslib.Logic.FO.RawFormula ↦ transRaw φ.varBound 0 φ :=
    h1.of_eq fun φ ↦ by
      simpa using transTableAux_getD (B := φ.varBound) (D := φ.quantifierDepth) φ (d := 0)
        (by simp)
  exact primrec₂_closeEx.comp Cslib.Logic.FO.RawFormula.primrec_varBound h2

theorem primrec_toGSentence {α : Type*} [Primcodable α] {f : α → RawGFormula}
    (hf : Primrec f) (hvb : ∀ a, (f a).varBound = 0) :
    Primrec fun a ↦ toGFormula (f a) 0 (le_of_eq (hvb a)) := by
  let _ : Primcodable { φ : RawGFormula // φ.varBound = 0 } :=
    Primcodable.subtype primrecPred_varBound_eq_zero
  have hsub : Primrec fun a ↦ (⟨f a, hvb a⟩ : { φ : RawGFormula // φ.varBound = 0 }) :=
    hf.subtype_mk
  exact ((Primrec.of_equiv_symm (e := gSentenceEquivRaw)).comp hsub).of_eq fun a ↦
    gSentenceEquivRaw_symm_apply ⟨f a, hvb a⟩

end PrimrecReduction

/-! ### Semantic evaluation lemmas for crisp formulas and axioms -/

section ReductionSemantics

theorem eval_rawDneg {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp stdLang V M)
    {d : ℕ} (xs : Fin d → M) (φ : RawGFormula) (hφ : (rawDneg φ).varBound ≤ d) :
    I.eval Empty.elim xs (toGFormula (rawDneg φ) d hφ) =
      if 0 < I.eval Empty.elim xs (toGFormula φ d (by
        simp only [rawDneg, RawGFormula.varBound_imp, RawGFormula.varBound_bot,
          max_eq_left (Nat.zero_le _)] at hφ; exact hφ))
      then 1 else 0 := by
  simp only [rawDneg, toGFormula_imp, toGFormula_bot, GInterp.eval_imp, GInterp.eval_bot]
  set x := I.eval Empty.elim xs (toGFormula φ d _)
  by_cases hx : 0 < x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), goedelImp_of_gt hx, goedelImp_of_le le_rfl]
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hx) (I.eval_nonneg _ _ _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx), hx0, goedelImp_of_le le_rfl,
      goedelImp_of_gt (by norm_num : (0 : ℝ) < 1)]

theorem eval_rawConjList_eq_one_iff {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d : ℕ} (xs : Fin d → M) :
    ∀ (l : List RawGFormula) (hl : (rawConjList l).varBound ≤ d),
      I.eval Empty.elim xs (toGFormula (rawConjList l) d hl) = 1 ↔
        ∀ a (ha : a ∈ l),
          I.eval Empty.elim xs (toGFormula a d (by
            induction l with
            | nil => cases ha
            | cons b bs ih =>
              simp only [rawConjList, RawGFormula.varBound_and, max_le_iff] at hl
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact hl.1
              · exact ih hl.2 ha')) = 1
  | [], hl => by
    simp only [rawConjList, rawTop, toGFormula_imp, toGFormula_bot, GInterp.eval_imp,
      GInterp.eval_bot, goedelImp_of_le le_rfl, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | a :: rest, hl => by
    have ha_le : a.varBound ≤ d := by
      simp only [rawConjList, RawGFormula.varBound_and, max_le_iff] at hl; exact hl.1
    have hrest_le : (rawConjList rest).varBound ≤ d := by
      simp only [rawConjList, RawGFormula.varBound_and, max_le_iff] at hl; exact hl.2
    simp only [rawConjList, toGFormula_and, GInterp.eval_and]
    have hmin : min (I.eval Empty.elim xs (toGFormula a d ha_le))
        (I.eval Empty.elim xs (toGFormula (rawConjList rest) d hrest_le)) = 1 ↔
        I.eval Empty.elim xs (toGFormula a d ha_le) = 1 ∧
        I.eval Empty.elim xs (toGFormula (rawConjList rest) d hrest_le) = 1 := by
      constructor
      · intro h
        have h1 : 1 ≤ I.eval Empty.elim xs (toGFormula a d ha_le) := h ▸ min_le_left _ _
        have h2 : 1 ≤ I.eval Empty.elim xs (toGFormula (rawConjList rest) d hrest_le) :=
          h ▸ min_le_right _ _
        exact ⟨le_antisymm (I.eval_le_one _ _ _) h1, le_antisymm (I.eval_le_one _ _ _) h2⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2, min_self]
    rw [hmin, eval_rawConjList_eq_one_iff I xs rest hrest_le]
    constructor
    · rintro ⟨h1, h2⟩ b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact h1
      · exact h2 b hb'
    · intro h
      exact ⟨h a List.mem_cons_self, fun b hb ↦ h b (List.mem_cons_of_mem a hb)⟩

theorem eval_rawConjList_le_mem {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d : ℕ} (xs : Fin d → M) :
    ∀ {l : List RawGFormula} (hl : (rawConjList l).varBound ≤ d) {a : RawGFormula},
      a ∈ l → ∀ (ha_le : a.varBound ≤ d),
        I.eval Empty.elim xs (toGFormula (rawConjList l) d hl) ≤
          I.eval Empty.elim xs (toGFormula a d ha_le)
  | [], _, _, ha, _ => by cases ha
  | b :: rest, hl, a, ha, ha_le => by
    simp only [rawConjList, toGFormula_and, GInterp.eval_and]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (eval_rawConjList_le_mem I xs _ ha' ha_le)

private theorem eval_toGFormula_append_snoc_cons {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d n : ℕ} (xs : Fin d → M) (u : M) (ys : Fin n → M)
    (ψ : RawGFormula) (h1 : ψ.varBound ≤ d + 1 + n) (h2 : ψ.varBound ≤ d + (n + 1)) :
    I.eval Empty.elim (Fin.append (Fin.snoc xs u) ys) (toGFormula ψ (d + 1 + n) h1) =
      I.eval Empty.elim (Fin.append xs (Fin.cons u ys)) (toGFormula ψ (d + (n + 1)) h2) := by
  have heq : d + 1 + n = d + (n + 1) := by omega
  have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (as : Fin n₁ → M) (bs : Fin n₂ → M)
      (hab : ∀ i : Fin n₁, as i = bs (i.cast hn))
      (h1 : ψ.varBound ≤ n₁) (h2 : ψ.varBound ≤ n₂),
      I.eval Empty.elim as (toGFormula ψ n₁ h1) =
        I.eval Empty.elim bs (toGFormula ψ n₂ h2) := by
    intro n₁ n₂ hn as bs hab h1 h2; subst hn; congr 1; exact funext hab
  refine hcast _ _ heq _ _ (fun i ↦ ?_) h1 h2
  by_cases hi : i.1 < d
  · have h1' : (i : Fin (d + 1 + n)) = Fin.castAdd n (Fin.castSucc ⟨i.1, hi⟩) := by ext; rfl
    have h2' : i.cast heq = Fin.castAdd (n + 1) ⟨i.1, hi⟩ := by ext; rfl
    rw [h2']; conv_lhs => rw [h1']
    rw [Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
  · by_cases hid : i.1 = d
    · have h1' : (i : Fin (d + 1 + n)) = Fin.castAdd n (Fin.last d) := by ext; simp [hid]
      have h2' : i.cast heq = Fin.natAdd d (0 : Fin (n + 1)) := by ext; simp [hid]
      rw [h2', h1', Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.cons_zero]
    · let j : Fin n := ⟨i.1 - (d + 1), by omega⟩
      have h1' : (i : Fin (d + 1 + n)) = Fin.natAdd (d + 1) j := by ext; dsimp [j]; omega
      have h2' : i.cast heq = Fin.natAdd d j.succ := by ext; dsimp [j]; omega
      rw [h2', h1', Fin.append_right, Fin.append_right, Fin.cons_succ]

theorem eval_rawAlls_eq_one_iff {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) :
    ∀ (k : ℕ) {d : ℕ} (xs : Fin d → M) (φ : RawGFormula) (hφ : (rawAlls k φ).varBound ≤ d),
      I.eval Empty.elim xs (toGFormula (rawAlls k φ) d hφ) = 1 ↔
        ∀ ys : Fin k → M,
          I.eval Empty.elim (Fin.append xs ys)
            (toGFormula φ (d + k) (by rw [varBound_rawAlls] at hφ; omega)) = 1
  | 0, d, xs, φ, hφ => by
    simp only [rawAlls]
    constructor
    · intro h ys
      have happ : Fin.append xs ys = xs := by funext i; exact Fin.append_left xs ys i
      simpa [happ] using h
    · intro h
      have happ : Fin.append xs (Fin.elim0 (α := M)) = xs := by
        funext i; exact Fin.append_left xs Fin.elim0 i
      simpa [happ] using h Fin.elim0
  | k + 1, d, xs, φ, hφ => by
    simp only [rawAlls, toGFormula_all, GInterp.eval_all]
    have hvb : (rawAlls k φ).varBound ≤ d + 1 := by
      simp only [rawAlls, RawGFormula.varBound_all] at hφ; omega
    have hsInf : sInf (Set.range fun u : M ↦
        I.eval Empty.elim (Fin.snoc xs u) (toGFormula (rawAlls k φ) (d + 1) hvb)) = 1 ↔
        ∀ u : M, I.eval Empty.elim (Fin.snoc xs u)
          (toGFormula (rawAlls k φ) (d + 1) hvb) = 1 := by
      constructor
      · intro h u
        have hle := csInf_le
          (V.bddBelow_range (f := fun w : M ↦
            I.eval Empty.elim (Fin.snoc xs w) (toGFormula (rawAlls k φ) (d + 1) hvb))
            fun w ↦ I.eval_mem _ _ _) ⟨u, rfl⟩
        rw [h] at hle
        exact le_antisymm (I.eval_le_one _ _ _) hle
      · intro h
        apply le_antisymm
        · exact le_trans (csInf_le
            (V.bddBelow_range (f := fun w : M ↦
              I.eval Empty.elim (Fin.snoc xs w) (toGFormula (rawAlls k φ) (d + 1) hvb))
              fun w ↦ I.eval_mem _ _ _)
            ⟨Classical.arbitrary M, rfl⟩) (I.eval_le_one _ _ _)
        · refine le_csInf (Set.range_nonempty _) ?_
          rintro _ ⟨u, rfl⟩; exact le_of_eq (h u).symm
    rw [hsInf]
    constructor
    · intro h ys
      have h1 := (eval_rawAlls_eq_one_iff I k (Fin.snoc xs (ys 0)) φ hvb).mp (h (ys 0))
        (Fin.tail ys)
      rw [eval_toGFormula_append_snoc_cons I xs (ys 0) (Fin.tail ys) φ _
        (by rw [varBound_rawAlls] at hφ; omega), Fin.cons_self_tail] at h1
      exact h1
    · intro h u
      refine (eval_rawAlls_eq_one_iff I k (Fin.snoc xs u) φ hvb).mpr fun ys ↦ ?_
      rw [eval_toGFormula_append_snoc_cons I xs u ys φ _
        (by rw [varBound_rawAlls] at hφ; omega)]
      exact h (Fin.cons u ys)

private theorem realizeTerm_substVarTerm {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d x lvl : ℕ} (hx : x < d) (hlvl : lvl < d) (xs : Fin d → M) :
    ∀ (t : RawGTerm) (ht : t.varBound ≤ d) (ht' : (substVarTerm x lvl t).varBound ≤ d),
      I.realizeTerm (Sum.elim Empty.elim xs) (toGTerm (substVarTerm x lvl t) d ht') =
        I.realizeTerm (Sum.elim Empty.elim (Function.update xs ⟨x, hx⟩ (xs ⟨lvl, hlvl⟩)))
          (toGTerm t d ht)
  | .var i, ht, ht' => by
    have hi : i < d := by rw [RawGTerm.varBound_var] at ht; omega
    by_cases hix : i = x
    · subst hix
      simp only [substVarTerm_var, ↓reduceIte, toGTerm_var, GInterp.realizeTerm_var, Sum.elim_inr]
      simp
    · simp only [substVarTerm_var, hix, ↓reduceIte, toGTerm_var, GInterp.realizeTerm_var,
        Sum.elim_inr]
      have hne : (⟨i, hi⟩ : Fin d) ≠ ⟨x, hx⟩ := fun h ↦ hix (congrArg Fin.val h)
      simp [hne]
  | .func f args, ht, ht' => by
    simp only [substVarTerm_func, toGTerm_func, GInterp.realizeTerm_func]
    have hfun : ∀ (m : ℕ) (hm : m = args.length) (ys : Fin m → M) (zs : Fin args.length → M),
        (∀ i : Fin m, ys i = zs (i.cast hm)) →
        I.funMap (n := m) f ys = I.funMap (n := args.length) f zs := by
      intro m hm ys zs h; subst hm; congr 1; exact funext h
    refine hfun _ (List.length_map _) _ _ fun i ↦ ?_
    simp only [List.getElem_map]
    exact realizeTerm_substVarTerm I hx hlvl xs args[i.1]
      (le_trans (RawGTerm.mem_le_varBound_func (List.getElem_mem (by simpa using i.2))) ht) _
termination_by t _ _ => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem (by simpa using i.2))
  simp only [RawGTerm.func.sizeOf_spec]; omega

private theorem update_snoc_eq {M : Type*} {d x lvl : ℕ} (hx : x < d) (hlvl : lvl < d)
    (xs : Fin d → M) (u : M) :
    Function.update (Fin.snoc (α := fun _ ↦ M) xs u) ⟨x, Nat.lt_succ_of_lt hx⟩
      ((Fin.snoc (α := fun _ ↦ M) xs u) ⟨lvl, Nat.lt_succ_of_lt hlvl⟩) =
      Fin.snoc (α := fun _ ↦ M) (Function.update xs ⟨x, hx⟩ (xs ⟨lvl, hlvl⟩)) u := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hne : (Fin.last d : Fin (d + 1)) ≠ ⟨x, Nat.lt_succ_of_lt hx⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rw [Function.update_of_ne hne, Fin.snoc_last, Fin.snoc_last]
  · have hl_eq : (⟨lvl, Nat.lt_succ_of_lt hlvl⟩ : Fin (d + 1)) =
        (⟨lvl, hlvl⟩ : Fin d).castSucc := rfl
    rw [hl_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
    by_cases hjx : j = ⟨x, hx⟩
    · subst hjx
      have hx_eq : (⟨x, hx⟩ : Fin d).castSucc = ⟨x, Nat.lt_succ_of_lt hx⟩ := rfl
      rw [hx_eq, Function.update_self, Function.update_self]
    · have hjx' : j.castSucc ≠ ⟨x, Nat.lt_succ_of_lt hx⟩ := fun h ↦
        hjx (Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) h))
      rw [Function.update_of_ne hjx', Function.update_of_ne hjx, Fin.snoc_castSucc]

theorem eval_substVar {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {x lvl : ℕ} :
    ∀ {d : ℕ} (hx : x < d) (hlvl : lvl < d) (xs : Fin d → M) (φ : RawGFormula)
      (hφ : φ.varBound ≤ d) (hφ' : (substVar x lvl φ).varBound ≤ d),
      I.eval Empty.elim xs (toGFormula (substVar x lvl φ) d hφ') =
        I.eval Empty.elim (Function.update xs ⟨x, hx⟩ (xs ⟨lvl, hlvl⟩)) (toGFormula φ d hφ)
  | _, _, _, _, .bot, _, _ => by simp [substVar, GInterp.eval_bot]
  | d, hx, hlvl, xs, .rel R args, hφ, hφ' => by
    simp only [substVar, toGFormula_rel, GInterp.eval_rel]
    have hrel : ∀ (m : ℕ) (hm : m = args.length) (ys : Fin m → M) (zs : Fin args.length → M),
        (∀ i : Fin m, ys i = zs (i.cast hm)) →
        I.relMap (n := m) R ys = I.relMap (n := args.length) R zs := by
      intro m hm ys zs h; subst hm; congr 1; exact funext h
    refine hrel _ (List.length_map _) _ _ fun i ↦ ?_
    simp only [List.getElem_map]
    exact realizeTerm_substVarTerm I hx hlvl xs args[i.1]
      (le_trans (mem_le_foldr_max (List.getElem_mem (by simpa using i.2)))
        (RawGFormula.varBound_rel R args ▸ hφ)) _
  | d, hx, hlvl, xs, .and a b, hφ, hφ' => by
    simp only [substVar, toGFormula_and, GInterp.eval_and]
    rw [eval_substVar I hx hlvl xs a _ _, eval_substVar I hx hlvl xs b _ _]
  | d, hx, hlvl, xs, .or a b, hφ, hφ' => by
    simp only [substVar, toGFormula_or, GInterp.eval_or]
    rw [eval_substVar I hx hlvl xs a _ _, eval_substVar I hx hlvl xs b _ _]
  | d, hx, hlvl, xs, .imp a b, hφ, hφ' => by
    simp only [substVar, toGFormula_imp, GInterp.eval_imp]
    rw [eval_substVar I hx hlvl xs a _ _, eval_substVar I hx hlvl xs b _ _]
  | d, hx, hlvl, xs, .all a, hφ, hφ' => by
    simp only [substVar, toGFormula_all, GInterp.eval_all]
    congr 1; ext v; simp only [Set.mem_range]
    refine exists_congr fun u ↦ ?_
    rw [eval_substVar I (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hlvl) (Fin.snoc xs u) a _ _,
      update_snoc_eq hx hlvl xs u]
  | d, hx, hlvl, xs, .ex a, hφ, hφ' => by
    simp only [substVar, toGFormula_ex, GInterp.eval_ex]
    congr 1; ext v; simp only [Set.mem_range]
    refine exists_congr fun u ↦ ?_
    rw [eval_substVar I (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hlvl) (Fin.snoc xs u) a _ _,
      update_snoc_eq hx hlvl xs u]

/-- Semantic equivalence between the crisp Gödel translation `transRaw B d φ` and classical
realization of `φ` on the quotient of `Dom = {x : M | 0 < I.relMap relDom ![x]}` by
`E x y ↔ 0 < I.relMap relEq ![x, y]`. -/
theorem eval_transRaw {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp stdLang V M)
    {D : Type*} (q : { x : M // 0 < I.relMap (n := 1) relDom ![x] } → D)
    (hq_surj : Function.Surjective q)
    (hq_eq : ∀ a b, q a = q b ↔ 0 < I.relMap (n := 2) relEq ![a.1, b.1])
    (J : ℕ → List D → Prop)
    (B : ℕ) :
    ∀ (φ : Cslib.Logic.FO.RawFormula) (hφB : φ.varBound ≤ B),
      (∀ (r : ℕ) (k : ℕ), (r, k) ∈ φ.atoms →
        ∀ (as : Fin k → { x : M // 0 < I.relMap (n := 1) relDom ![x] }),
          J r (List.ofFn fun i ↦ q (as i)) ↔
            0 < I.relMap (n := k) (r + 10) (fun i ↦ (as i).1)) →
      ∀ (d : ℕ) (xs : Fin (B + d) → M) (v : ℕ → D),
      (∀ (y : ℕ) (hy : y < B),
        ∃ hdom : 0 < I.relMap (n := 1) relDom ![xs ⟨y, by omega⟩],
          q ⟨xs ⟨y, by omega⟩, hdom⟩ = v y) →
      I.eval Empty.elim xs (toGFormula (transRaw B d φ) (B + d) (varBound_transRaw φ d hφB)) =
        @ite ℝ (φ.Realize J v) (Classical.propDecidable _) 1 0
  | .falsum, _, _, _, _, _, _ => by
    classical
    simp [transRaw, GInterp.eval_bot]
  | .equal x y, hφB, _, d, xs, v, hxs => by
    classical
    simp only [Cslib.Logic.FO.RawFormula.varBound] at hφB
    have hxB : x < B := by omega
    have hyB : y < B := by omega
    obtain ⟨hdx, hqx⟩ := hxs x hxB
    obtain ⟨hdy, hqy⟩ := hxs y hyB
    simp only [transRaw, rawRel2]
    rw [eval_rawDneg]
    have hrel_vb : (RawGFormula.rel relEq [.var x, .var y]).varBound ≤ B + d := by
      simp only [RawGFormula.varBound_rel, List.foldr_cons, List.foldr_nil,
        RawGTerm.varBound_var]
      omega
    have hrel_eq : I.eval Empty.elim xs
        (toGFormula (.rel relEq [.var x, .var y]) (B + d) hrel_vb) =
        I.relMap (n := 2) relEq ![xs ⟨x, by omega⟩, xs ⟨y, by omega⟩] := by
      simp only [toGFormula_rel, GInterp.eval_rel]
      congr 1; funext i; fin_cases i <;> simp [toGTerm_var, GInterp.realizeTerm_var]
    simp only [hrel_eq, ← hq_eq ⟨xs ⟨x, by omega⟩, hdx⟩ ⟨xs ⟨y, by omega⟩, hdy⟩, hqx, hqy,
      Cslib.Logic.FO.RawFormula.realize_equal]
  | .rel r args, hφB, hJ_rel, d, xs, v, hxs => by
    classical
    simp only [transRaw]
    rw [eval_rawDneg]
    have hmem_all : ∀ i : Fin args.length, args[i.1] < B := fun i ↦ by
      have h1 := Cslib.Logic.FO.RawFormula.lt_varBound_of_mem (List.getElem_mem i.2)
      simp only [Cslib.Logic.FO.RawFormula.varBound] at hφB
      omega
    choose hdom hq using fun i : Fin args.length ↦ hxs args[i.1] (hmem_all i)
    let as : Fin args.length → { x : M // 0 < I.relMap (n := 1) relDom ![x] } :=
      fun i ↦ ⟨xs ⟨args[i.1], by have := hmem_all i; omega⟩, hdom i⟩
    have hJ := hJ_rel r args.length (by simp [Cslib.Logic.FO.RawFormula.atoms]) as
    have hlist : (List.ofFn fun i ↦ q (as i)) = args.map v := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.getElem_ofFn, List.getElem_map]
        exact hq ⟨i, by simpa using hi₁⟩
    have hrel_vb : (RawGFormula.rel (r + 10) (args.map .var)).varBound ≤ B + d := by
      have h1 := varBound_transRaw (.rel r args) d hφB
      simp only [transRaw, rawDneg, RawGFormula.varBound_imp, RawGFormula.varBound_bot,
        max_eq_left (Nat.zero_le _)] at h1
      exact h1
    have hev : I.eval Empty.elim xs
        (toGFormula (.rel (r + 10) (args.map .var)) (B + d) hrel_vb) =
        I.relMap (n := args.length) (r + 10) (fun i ↦ (as i).1) := by
      simp only [toGFormula_rel, GInterp.eval_rel]
      have hrel : ∀ (m : ℕ) (hm : m = args.length) (ys : Fin m → M) (zs : Fin args.length → M),
          (∀ i : Fin m, ys i = zs (i.cast hm)) →
          I.relMap (n := m) (r + 10) ys = I.relMap (n := args.length) (r + 10) zs := by
        intro m hm ys zs h; subst hm; congr 1; exact funext h
      refine hrel _ (List.length_map _) _ _ fun i ↦ ?_
      simp [as, toGTerm_var, GInterp.realizeTerm_var]
    simp only [hev, ← hJ, hlist, Cslib.Logic.FO.RawFormula.realize_rel]
  | .imp a b, hφB, hJ_rel, d, xs, v, hxs => by
    classical
    simp only [Cslib.Logic.FO.RawFormula.varBound, max_le_iff] at hφB
    simp only [transRaw, toGFormula_imp, GInterp.eval_imp]
    rw [eval_transRaw I q hq_surj hq_eq J B a hφB.1
          (fun r k hk ↦ hJ_rel r k (by simp [Cslib.Logic.FO.RawFormula.atoms, hk])) d xs v hxs,
        eval_transRaw I q hq_surj hq_eq J B b hφB.2
          (fun r k hk ↦ hJ_rel r k (by simp [Cslib.Logic.FO.RawFormula.atoms, hk])) d xs v hxs]
    by_cases ha : a.Realize J v <;> by_cases hb : b.Realize J v <;>
      simp [ha, hb, goedelImp_of_le le_rfl, goedelImp_of_le (by norm_num : (0 : ℝ) ≤ 1),
        goedelImp_of_gt (by norm_num : (0 : ℝ) < 1)]
  | .all x a, hφB, hJ_rel, d, xs, v, hxs => by
    classical
    simp only [Cslib.Logic.FO.RawFormula.varBound, max_le_iff] at hφB
    have hxB : x < B := by omega
    simp only [transRaw, rawAllDom, rawAllPred, toGFormula_all, toGFormula_imp, GInterp.eval_all,
      GInterp.eval_imp]
    have hdom_vb : (rawRel1 relDom (B + d)).varBound ≤ B + d + 1 := by
      simp only [rawRel1, rawDneg, RawGFormula.varBound_imp, RawGFormula.varBound_bot,
        RawGFormula.varBound_rel, List.foldr_cons, List.foldr_nil, RawGTerm.varBound_var]
      omega
    have hsub_vb : (substVar x (B + d) (transRaw B (d + 1) a)).varBound ≤ B + d + 1 :=
      varBound_substVar (by omega) (varBound_transRaw a (d + 1) hφB.2)
    have hbody : ∀ u : M,
        goedelImp
          (I.eval Empty.elim (Fin.snoc xs u) (toGFormula (rawRel1 relDom (B + d)) (B + d + 1)
            hdom_vb))
          (I.eval Empty.elim (Fin.snoc xs u)
            (toGFormula (substVar x (B + d) (transRaw B (d + 1) a)) (B + d + 1) hsub_vb)) =
        if hdu : 0 < I.relMap (n := 1) relDom ![u] then
          if a.Realize J (Function.update v x (q ⟨u, hdu⟩)) then 1 else 0
        else 1 := by
      intro u
      have hdom_eval : I.eval Empty.elim (Fin.snoc xs u)
          (toGFormula (rawRel1 relDom (B + d)) (B + d + 1) hdom_vb) =
          if 0 < I.relMap (n := 1) relDom ![u] then 1 else 0 := by
        simp only [rawRel1]
        rw [eval_rawDneg]
        have hrel_vb : (RawGFormula.rel relDom [.var (B + d)]).varBound ≤ B + d + 1 := by
          simp only [RawGFormula.varBound_rel, List.foldr_cons, List.foldr_nil,
            RawGTerm.varBound_var]
          omega
        have hrel_u : I.eval Empty.elim (Fin.snoc xs u)
            (toGFormula (.rel relDom [.var (B + d)]) (B + d + 1) hrel_vb) =
            I.relMap (n := 1) relDom ![u] := by
          simp only [toGFormula_rel, GInterp.eval_rel]
          congr 1; funext i; fin_cases i
          simp only [List.getElem_cons_zero, toGTerm_var, GInterp.realizeTerm_var, Sum.elim_inr]
          exact Fin.snoc_last (α := fun _ ↦ M) u xs
        rw [hrel_u]
      rw [hdom_eval]
      by_cases hdu : 0 < I.relMap (n := 1) relDom ![u]
      · simp only [hdu, ↓reduceIte, ↓reduceDIte]
        rw [eval_substVar I (by omega : x < B + d + 1) (by omega : B + d < B + d + 1)
          (Fin.snoc xs u) (transRaw B (d + 1) a) (varBound_transRaw a (d + 1) hφB.2) hsub_vb]
        have hsnoc_last :
            (Fin.snoc (α := fun _ ↦ M) xs u) (⟨B + d, by omega⟩ : Fin (B + d + 1)) = u :=
          Fin.snoc_last (α := fun _ ↦ M) u xs
        rw [hsnoc_last]
        let xs' : Fin (B + (d + 1)) → M :=
          Function.update (Fin.snoc (α := fun _ ↦ M) xs u) ⟨x, by omega⟩ u
        have hxs' : ∀ (y : ℕ) (hy : y < B),
            ∃ hdom : 0 < I.relMap (n := 1) relDom ![xs' ⟨y, by omega⟩],
              q ⟨xs' ⟨y, by omega⟩, hdom⟩ = Function.update v x (q ⟨u, hdu⟩) y := by
          intro y hy
          by_cases hyx : y = x
          · subst hyx
            have heq : xs' ⟨y, by omega⟩ = u := Function.update_self _ _ _
            refine ⟨by simpa [heq] using hdu, ?_⟩
            simp [heq]
          · have hne : (⟨y, by omega⟩ : Fin (B + d + 1)) ≠ ⟨x, by omega⟩ := fun h ↦
              hyx (congrArg Fin.val h)
            have heq : xs' ⟨y, by omega⟩ = xs ⟨y, by omega⟩ := by
              change Function.update (Fin.snoc (α := fun _ ↦ M) xs u)
                ⟨x, by omega⟩ u ⟨y, by omega⟩ = _
              rw [Function.update_of_ne hne]
              exact Fin.snoc_castSucc (α := fun _ ↦ M) u xs ⟨y, by omega⟩
            obtain ⟨hdy, hqy⟩ := hxs y hy
            refine ⟨by simpa [heq] using hdy, ?_⟩
            simp [heq, hyx, hqy]
        have hrec := eval_transRaw I q hq_surj hq_eq J B a hφB.2
          (fun r k hk ↦ hJ_rel r k (by simpa [Cslib.Logic.FO.RawFormula.atoms] using hk))
          (d + 1) xs' (Function.update v x (q ⟨u, hdu⟩)) hxs'
        change goedelImp 1 (I.eval Empty.elim xs'
          (toGFormula (transRaw B (d + 1) a) (B + (d + 1)) (varBound_transRaw a (d + 1) hφB.2))) = _
        rw [hrec]
        split_ifs <;> simp [goedelImp_of_le le_rfl, goedelImp_of_gt (by norm_num : (0 : ℝ) < 1)]
      · simp only [hdu, ↓reduceIte, ↓reduceDIte, goedelImp_of_le (I.eval_nonneg _ _ _)]
    have hfun : (fun u : M ↦ goedelImp
        (I.eval Empty.elim (Fin.snoc xs u) (toGFormula (rawRel1 relDom (B + d)) (B + d + 1)
          hdom_vb))
        (I.eval Empty.elim (Fin.snoc xs u)
          (toGFormula (substVar x (B + d) (transRaw B (d + 1) a)) (B + d + 1) hsub_vb))) =
        fun u : M ↦ if hdu : 0 < I.relMap (n := 1) relDom ![u] then
          if a.Realize J (Function.update v x (q ⟨u, hdu⟩)) then 1 else 0
        else 1 := funext hbody
    rw [hfun]
    by_cases hall : (Cslib.Logic.FO.RawFormula.all x a).Realize J v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      simp only [Cslib.Logic.FO.RawFormula.realize_all] at hall
      have hall1 : (fun u : M ↦ if hdu : 0 < I.relMap (n := 1) relDom ![u] then
          if a.Realize J (Function.update v x (q ⟨u, hdu⟩)) then (1 : ℝ) else 0
        else 1) = fun _ ↦ 1 := by
        funext u; split_ifs with hdu hreal
        · rfl
        · exact (hreal (hall (q ⟨u, hdu⟩))).elim
        · rfl
      rw [hall1, Set.range_const, csInf_singleton]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
      simp only [Cslib.Logic.FO.RawFormula.realize_all, not_forall] at hall
      rcases hall with ⟨d₀, hd₀⟩
      rcases hq_surj d₀ with ⟨⟨u₀, hdu₀⟩, hu₀⟩
      apply le_antisymm
      · have hle := csInf_le (⟨0, by rintro _ ⟨u, rfl⟩; dsimp only; split_ifs <;> norm_num⟩ :
          BddBelow (Set.range fun u : M ↦ if hdu : 0 < I.relMap (n := 1) relDom ![u] then
            if a.Realize J (Function.update v x (q ⟨u, hdu⟩)) then (1 : ℝ) else 0 else 1))
          ⟨u₀, rfl⟩
        simpa [hdu₀, hu₀, hd₀] using hle
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩; dsimp only; split_ifs <;> norm_num

theorem eval_rawRel1 {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp stdLang V M)
    {d R i : ℕ} (xs : Fin d → M) (hi : i < d) :
    I.eval Empty.elim xs (toGFormula (rawRel1 R i) d (by simp; omega)) =
      if 0 < I.relMap (n := 1) R ![xs ⟨i, hi⟩] then 1 else 0 := by
  simp only [rawRel1]
  rw [eval_rawDneg]
  have hrel : I.eval Empty.elim xs (toGFormula (.rel R [.var i]) d (by simp; omega)) =
      I.relMap (n := 1) R ![xs ⟨i, hi⟩] := by
    simp only [toGFormula_rel, GInterp.eval_rel]
    congr 1; funext j; fin_cases j; simp [toGTerm_var, GInterp.realizeTerm_var]
  rw [hrel]

theorem eval_rawRel2 {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp stdLang V M)
    {d R i j : ℕ} (xs : Fin d → M) (hi : i < d) (hj : j < d) :
    I.eval Empty.elim xs (toGFormula (rawRel2 R i j) d (by simp; omega)) =
      if 0 < I.relMap (n := 2) R ![xs ⟨i, hi⟩, xs ⟨j, hj⟩] then 1 else 0 := by
  simp only [rawRel2]
  rw [eval_rawDneg]
  have hrel : I.eval Empty.elim xs (toGFormula (.rel R [.var i, .var j]) d (by simp; omega)) =
      I.relMap (n := 2) R ![xs ⟨i, hi⟩, xs ⟨j, hj⟩] := by
    simp only [toGFormula_rel, GInterp.eval_rel]
    congr 1; funext t; fin_cases t <;> simp [toGTerm_var, GInterp.realizeTerm_var]
  rw [hrel]

theorem eval_rawConjList_crisp {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d : ℕ} (xs : Fin d → M) :
    ∀ (l : List RawGFormula) (hl : (rawConjList l).varBound ≤ d),
      (∀ a ∈ l, ∀ ha : a.varBound ≤ d,
        I.eval Empty.elim xs (toGFormula a d ha) = 0 ∨
          I.eval Empty.elim xs (toGFormula a d ha) = 1) →
      I.eval Empty.elim xs (toGFormula (rawConjList l) d hl) = 0 ∨
        I.eval Empty.elim xs (toGFormula (rawConjList l) d hl) = 1
  | [], hl, _ => Or.inr (by simp [rawConjList, rawTop, goedelImp_of_le le_rfl])
  | a :: rest, hl, hcrisp => by
    simp only [rawConjList, toGFormula_and, GInterp.eval_and]
    rcases hcrisp a List.mem_cons_self _ with h0 | h1
    · rw [h0, min_eq_left (I.eval_nonneg _ _ _)]; exact Or.inl rfl
    · rw [h1, min_eq_right (I.eval_le_one _ _ _)]
      exact eval_rawConjList_crisp I xs rest _ fun b hb hb' ↦
        hcrisp b (List.mem_cons_of_mem a hb) hb'

theorem eval_rawAllPred_le {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp stdLang V M)
    {d R : ℕ} (xs : Fin d → M) (φ : RawGFormula) (hφ : φ.varBound ≤ d + 1)
    {u : M} (hu : 0 < I.relMap (n := 1) R ![u]) :
    I.eval Empty.elim xs (toGFormula (rawAllPred R d φ) d (by simp; omega)) ≤
      I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) := by
  simp only [rawAllPred, toGFormula_all, toGFormula_imp, GInterp.eval_all, GInterp.eval_imp]
  have hle := csInf_le
    (V.bddBelow_range (f := fun w : M ↦ goedelImp
      (I.eval Empty.elim (Fin.snoc xs w) (toGFormula (rawRel1 R d) (d + 1) (by simp)))
      (I.eval Empty.elim (Fin.snoc xs w) (toGFormula φ (d + 1) hφ)))
      fun w ↦ goedelImp_mem (I.eval_mem _ _ _)) ⟨u, rfl⟩
  have hrel := eval_rawRel1 I (R := R) (i := d) (Fin.snoc (α := fun _ ↦ M) xs u) (by omega)
  have hsnoc : (Fin.snoc (α := fun _ ↦ M) xs u) ⟨d, by omega⟩ = u :=
    Fin.snoc_last (α := fun _ ↦ M) u xs
  rw [hsnoc, ite_eq_left_of_eq_true _ _ (eq_true hu)] at hrel
  dsimp only at hle
  rw [hrel, goedelImp_one_left (I.eval_le_one _ _ _)] at hle
  exact hle

theorem le_eval_rawAllPred {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp stdLang V M)
    {d R : ℕ} (xs : Fin d → M) (φ : RawGFormula) (hφ : φ.varBound ≤ d + 1) {c : ℝ}
    (hc1 : c ≤ 1) (h : ∀ u : M, 0 < I.relMap (n := 1) R ![u] →
      c ≤ I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ)) :
    c ≤ I.eval Empty.elim xs (toGFormula (rawAllPred R d φ) d (by simp; omega)) := by
  simp only [rawAllPred, toGFormula_all, toGFormula_imp, GInterp.eval_all, GInterp.eval_imp]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  have hrel := eval_rawRel1 I (R := R) (i := d) (Fin.snoc (α := fun _ ↦ M) xs u) (by omega)
  have hsnoc : (Fin.snoc (α := fun _ ↦ M) xs u) ⟨d, by omega⟩ = u :=
    Fin.snoc_last (α := fun _ ↦ M) u xs
  rw [hsnoc] at hrel; dsimp only; rw [hrel]
  by_cases hu : 0 < I.relMap (n := 1) R ![u]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hu), goedelImp_one_left (I.eval_le_one _ _ _)]
    exact h u hu
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hu), goedelImp_of_le (I.eval_nonneg _ _ _)]
    exact hc1

theorem eval_rawAllPred_eq_one_iff {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d R : ℕ} (xs : Fin d → M) (φ : RawGFormula)
    (hφ : φ.varBound ≤ d + 1) :
    I.eval Empty.elim xs (toGFormula (rawAllPred R d φ) d (by simp; omega)) = 1 ↔
      ∀ u : M, 0 < I.relMap (n := 1) R ![u] →
        I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 1 :=
  ⟨fun h _ hu ↦ le_antisymm (I.eval_le_one _ _ _) (h ▸ eval_rawAllPred_le I xs φ hφ hu),
    fun h ↦ le_antisymm (I.eval_le_one _ _ _)
      (le_eval_rawAllPred I xs φ hφ le_rfl fun u hu ↦ (h u hu).ge)⟩

theorem eval_rawAllPred_crisp {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d R : ℕ} (xs : Fin d → M) (φ : RawGFormula)
    (hφ : φ.varBound ≤ d + 1)
    (hcrisp : ∀ u : M, I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 0 ∨
      I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 1) :
    I.eval Empty.elim xs (toGFormula (rawAllPred R d φ) d (by simp; omega)) = 0 ∨
      I.eval Empty.elim xs (toGFormula (rawAllPred R d φ) d (by simp; omega)) = 1 := by
  by_cases hall : ∀ u : M, 0 < I.relMap (n := 1) R ![u] →
      I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 1
  · exact Or.inr ((eval_rawAllPred_eq_one_iff I xs φ hφ).mpr hall)
  · push Not at hall
    rcases hall with ⟨u, hu, hne⟩
    have h0 : I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 0 :=
      (hcrisp u).resolve_right hne
    have hle := eval_rawAllPred_le I xs φ hφ hu
    rw [h0] at hle
    exact Or.inl (le_antisymm hle (I.eval_nonneg _ _ _))

theorem eval_rawExPred {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp stdLang V M)
    {d R : ℕ} (xs : Fin d → M) (φ : RawGFormula) (hφ : φ.varBound ≤ d + 1)
    (hcrisp : ∀ u : M, I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 0 ∨
      I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 1) :
    I.eval Empty.elim xs (toGFormula (rawExPred R d φ) d (by simp; omega)) =
      @ite ℝ (∃ u : M, 0 < I.relMap (n := 1) R ![u] ∧
          I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 1)
        (Classical.propDecidable _) 1 0 := by
  classical
  simp only [rawExPred, toGFormula_ex, toGFormula_and, GInterp.eval_ex, GInterp.eval_and]
  have hterm : ∀ u : M, min
      (I.eval Empty.elim (Fin.snoc xs u) (toGFormula (rawRel1 R d) (d + 1) (by simp)))
      (I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ)) =
      if 0 < I.relMap (n := 1) R ![u] ∧
          I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 1
      then 1 else 0 := by
    intro u
    have hrel := eval_rawRel1 I (R := R) (i := d) (Fin.snoc (α := fun _ ↦ M) xs u) (by omega)
    have hsnoc : (Fin.snoc (α := fun _ ↦ M) xs u) ⟨d, by omega⟩ = u :=
      Fin.snoc_last (α := fun _ ↦ M) u xs
    rw [hsnoc] at hrel; rw [hrel]
    rcases hcrisp u with h0 | h1
    · by_cases hu : 0 < I.relMap (n := 1) R ![u] <;> simp [h0, hu]
    · by_cases hu : 0 < I.relMap (n := 1) R ![u] <;> simp [h1, hu]
  have hfun : (fun u : M ↦ min
      (I.eval Empty.elim (Fin.snoc xs u) (toGFormula (rawRel1 R d) (d + 1) (by simp)))
      (I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ))) =
      fun u : M ↦ if 0 < I.relMap (n := 1) R ![u] ∧
          I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 1
      then (1 : ℝ) else 0 := funext hterm
  rw [hfun]
  by_cases hex : ∃ u : M, 0 < I.relMap (n := 1) R ![u] ∧
      I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
    rcases hex with ⟨u₀, hu₀⟩
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩; dsimp only; split_ifs <;> norm_num
    · have hge := le_csSup (⟨1, by rintro _ ⟨u, rfl⟩; dsimp only; split_ifs <;> norm_num⟩ :
        BddAbove (Set.range fun u : M ↦
          if 0 < I.relMap (n := 1) R ![u] ∧
              I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 1
          then (1 : ℝ) else 0)) ⟨u₀, rfl⟩
      simpa [hu₀] using hge
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hex)]
    have h0 : (fun u : M ↦ if 0 < I.relMap (n := 1) R ![u] ∧
        I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (d + 1) hφ) = 1
      then (1 : ℝ) else 0) = fun _ ↦ 0 := by
      funext u; split_ifs with h
      · exact (hex ⟨u, h⟩).elim
      · rfl
    rw [h0, Set.range_const, csSup_singleton]

theorem eval_rawStrictLtA_eq_one {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d : ℕ} (xs : Fin d → M) (φ ψ : RawGFormula)
    (hφ : φ.varBound ≤ d) (hψ : ψ.varBound ≤ d)
    (hlt : I.eval Empty.elim xs (toGFormula φ d hφ) < I.eval Empty.elim xs (toGFormula ψ d hψ))
    (hle : I.eval Empty.elim xs (toGFormula φ d hφ) ≤ I.relMap (n := 0) relA ![]) :
    I.eval Empty.elim xs (toGFormula (rawStrictLtA φ ψ) d (by simp; omega)) = 1 := by
  have hvb : ((ψ.imp φ).imp (.rel relA [])).varBound ≤ d := by simp; omega
  change I.eval Empty.elim xs (toGFormula ((ψ.imp φ).imp (.rel relA [])) d hvb) = 1
  simp only [toGFormula_imp, toGFormula_rel, GInterp.eval_imp, GInterp.eval_rel]
  have hrelA : ∀ (v : Fin (([] : List RawGTerm).length) → M),
      I.relMap (n := ([] : List RawGTerm).length) relA v = I.relMap (n := 0) relA ![] :=
    fun _ ↦ by congr 1; funext i; exact Fin.elim0 i
  rw [hrelA, goedelImp_of_gt hlt, goedelImp_of_le hle]

theorem lt_of_eval_rawStrictLtA_gt {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d : ℕ} (xs : Fin d → M) (φ ψ : RawGFormula)
    (hφ : φ.varBound ≤ d) (hψ : ψ.varBound ≤ d)
    (hgt : I.relMap (n := 0) relA ![] <
      I.eval Empty.elim xs (toGFormula (rawStrictLtA φ ψ) d (by simp; omega))) :
    I.eval Empty.elim xs (toGFormula φ d hφ) < I.eval Empty.elim xs (toGFormula ψ d hψ) := by
  have hvb : ((ψ.imp φ).imp (.rel relA [])).varBound ≤ d := by simp; omega
  change I.relMap (n := 0) relA ![] <
      I.eval Empty.elim xs (toGFormula ((ψ.imp φ).imp (.rel relA [])) d hvb) at hgt
  simp only [toGFormula_imp, toGFormula_rel, GInterp.eval_imp, GInterp.eval_rel] at hgt
  have hrelA : ∀ (v : Fin (([] : List RawGTerm).length) → M),
      I.relMap (n := ([] : List RawGTerm).length) relA v = I.relMap (n := 0) relA ![] :=
    fun _ ↦ by congr 1; funext i; exact Fin.elim0 i
  by_contra hle
  rw [goedelImp_of_le (not_lt.mp hle), goedelImp_one_left (V.le_one (I.relMap_mem _ _))] at hgt
  simp only [hrelA] at hgt
  exact lt_irrefl _ hgt

theorem eval_congAxiom_eq_one_iff {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (r k : ℕ) :
    I.eval Empty.elim Fin.elim0
        (toGFormula (congAxiom (r, k)) 0 (le_of_eq (varBound_congAxiom (r, k)))) = 1 ↔
      ∀ (as bs : Fin k → M),
        (∀ i : Fin k, 0 < I.relMap (n := 1) relDom ![as i] ∧
          0 < I.relMap (n := 1) relDom ![bs i] ∧
          0 < I.relMap (n := 2) relEq ![as i, bs i]) →
        0 < I.relMap (n := k) (r + 10) as →
        0 < I.relMap (n := k) (r + 10) bs := by
  simp only [congAxiom]
  rw [eval_rawAlls_eq_one_iff]
  let prems := (List.range k).map fun i ↦
    RawGFormula.and (RawGFormula.and (rawRel1 relDom i) (rawRel1 relDom (k + i)))
      (rawRel2 relEq i (k + i))
  have hbody_vb : (RawGFormula.imp (rawConjList prems)
      (.imp (rawDneg (.rel (r + 10) ((List.range k).map .var)))
        (rawDneg (.rel (r + 10) ((List.range k).map fun i ↦ .var (k + i)))))).varBound ≤
      0 + 2 * k := by
    have h := varBound_congAxiom (r, k)
    simp only [congAxiom, varBound_rawAlls] at h; dsimp only [prems]; omega
  have hpre_vb : (rawConjList prems).varBound ≤ 0 + 2 * k := by
    simp only [RawGFormula.varBound_imp, max_le_iff] at hbody_vb; exact hbody_vb.1
  have hcast : ∀ (ys : Fin (2 * k) → M), Fin.append (Fin.elim0 (α := M)) ys =
      ys ∘ Fin.cast (Nat.zero_add (2 * k)) := fun ys ↦ by
    funext i
    have hi : i = Fin.natAdd 0 (i.cast (Nat.zero_add (2 * k))) := by ext; simp
    conv_lhs => rw [hi]
    exact Fin.append_right Fin.elim0 ys (i.cast (Nat.zero_add (2 * k)))
  have hinner : ∀ (ys : Fin (0 + 2 * k) → M),
      (I.eval Empty.elim ys (toGFormula (.imp (rawConjList prems)
        (.imp (rawDneg (.rel (r + 10) ((List.range k).map .var)))
          (rawDneg (.rel (r + 10) ((List.range k).map fun i ↦ .var (k + i))))))
        (0 + 2 * k) hbody_vb) = 1) ↔
      ((∀ i : Fin k, 0 < I.relMap (n := 1) relDom ![ys ⟨i.1, by omega⟩] ∧
          0 < I.relMap (n := 1) relDom ![ys ⟨k + i.1, by omega⟩] ∧
          0 < I.relMap (n := 2) relEq ![ys ⟨i.1, by omega⟩, ys ⟨k + i.1, by omega⟩]) →
        0 < I.relMap (n := k) (r + 10) (fun i ↦ ys ⟨i.1, by omega⟩) →
        0 < I.relMap (n := k) (r + 10) (fun i ↦ ys ⟨k + i.1, by omega⟩)) := by
    intro ys
    simp only [toGFormula_imp, GInterp.eval_imp]
    have hpre_crisp : I.eval Empty.elim ys (toGFormula (rawConjList prems) (0 + 2 * k) hpre_vb) =
        0 ∨ I.eval Empty.elim ys (toGFormula (rawConjList prems) (0 + 2 * k) hpre_vb) = 1 := by
      refine eval_rawConjList_crisp I ys _ hpre_vb fun a ha ha_le ↦ ?_
      rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
      have hik : i < k := List.mem_range.mp hi
      simp only [toGFormula_and, GInterp.eval_and]
      rw [eval_rawRel1 I ys (by omega), eval_rawRel1 I ys (by omega),
        eval_rawRel2 I ys (by omega) (by omega)]
      split_ifs <;> simp
    have hpre_one : I.eval Empty.elim ys (toGFormula (rawConjList prems) (0 + 2 * k) hpre_vb) =
        1 ↔ ∀ i : Fin k, 0 < I.relMap (n := 1) relDom ![ys ⟨i.1, by omega⟩] ∧
          0 < I.relMap (n := 1) relDom ![ys ⟨k + i.1, by omega⟩] ∧
          0 < I.relMap (n := 2) relEq ![ys ⟨i.1, by omega⟩, ys ⟨k + i.1, by omega⟩] := by
      rw [eval_rawConjList_eq_one_iff]
      constructor
      · intro h i
        have hi := h _ (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩)
        simp only [toGFormula_and, GInterp.eval_and] at hi
        rw [eval_rawRel1 I ys (by omega), eval_rawRel1 I ys (by omega),
          eval_rawRel2 I ys (by omega) (by omega)] at hi
        split_ifs at hi with h1 h2 h3
        · exact ⟨h1, h2, h3⟩
        all_goals norm_num at hi
      · intro h a ha
        rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
        have hik : i < k := List.mem_range.mp hi
        obtain ⟨h1, h2, h3⟩ := h ⟨i, hik⟩
        simp only [toGFormula_and, GInterp.eval_and]
        rw [eval_rawRel1 I ys (by omega), eval_rawRel1 I ys (by omega),
          eval_rawRel2 I ys (by omega) (by omega)]
        simp [h1, h2, h3]
    have hrel_eval : ∀ (f : ℕ → ℕ) (hf : ∀ i < k, f i < 0 + 2 * k)
        (hvb : (rawDneg (.rel (r + 10) ((List.range k).map fun i ↦ .var (f i)))).varBound ≤
          0 + 2 * k),
        I.eval Empty.elim ys (toGFormula
          (rawDneg (.rel (r + 10) ((List.range k).map fun i ↦ .var (f i)))) (0 + 2 * k) hvb) =
          if 0 < I.relMap (n := k) (r + 10) (fun i ↦ ys ⟨f i.1, hf i.1 i.2⟩) then 1 else 0 := by
      intro f hf hvb
      rw [eval_rawDneg]
      have hrel_vb : (RawGFormula.rel (r + 10) ((List.range k).map fun i ↦ .var (f i))).varBound ≤
          0 + 2 * k := by
        simp only [rawDneg, RawGFormula.varBound_imp, RawGFormula.varBound_bot,
          max_eq_left (Nat.zero_le _)] at hvb; exact hvb
      have hrel : I.eval Empty.elim ys (toGFormula
          (.rel (r + 10) ((List.range k).map fun i ↦ .var (f i))) (0 + 2 * k) hrel_vb) =
          I.relMap (n := k) (r + 10) (fun i ↦ ys ⟨f i.1, hf i.1 i.2⟩) := by
        simp only [toGFormula_rel, GInterp.eval_rel]
        have hlen : ((List.range k).map fun i ↦ RawGTerm.var (f i)).length = k := by simp
        have hrc : ∀ (m : ℕ) (hm : m = k) (u : Fin m → M) (v : Fin k → M),
            (∀ i : Fin m, u i = v (i.cast hm)) →
            I.relMap (n := m) (r + 10) u = I.relMap (n := k) (r + 10) v := by
          intro m hm u v huv; subst hm; congr 1; exact funext huv
        refine hrc _ hlen _ _ fun i ↦ ?_
        simp [List.getElem_map, List.getElem_range, toGTerm_var, GInterp.realizeTerm_var]
      rw [hrel]
    have hlhs := hrel_eval (fun i ↦ i) (fun i hi ↦ by omega)
      (by simp only [RawGFormula.varBound_imp, max_le_iff] at hbody_vb; exact hbody_vb.2.1)
    have hrhs := hrel_eval (fun i ↦ k + i) (fun i hi ↦ by omega)
      (by simp only [RawGFormula.varBound_imp, max_le_iff] at hbody_vb; exact hbody_vb.2.2)
    rw [hlhs, hrhs]
    rcases hpre_crisp with h0 | h1
    · rw [h0, goedelImp_of_le (V.nonneg (goedelImp_mem
        (by split_ifs <;> first | exact V.one_mem | exact V.zero_mem)))]
      simp only [true_iff]
      intro hall; have := hpre_one.mpr hall; rw [h0] at this; norm_num at this
    · rw [h1, goedelImp_one_left (V.le_one (goedelImp_mem
        (by split_ifs <;> first | exact V.one_mem | exact V.zero_mem)))]
      have hall := hpre_one.mp h1
      split_ifs with hL hR
      · simp [goedelImp_of_le le_rfl, hR]
      · simp [goedelImp_of_gt (by norm_num : (0 : ℝ) < 1), hall, hL, hR]
      · simp [goedelImp_of_le (by norm_num : (0 : ℝ) ≤ 1), hL]
      · simp [goedelImp_of_le le_rfl, hL]
  constructor
  · intro h as bs hab hL
    let ys : Fin (2 * k) → M := fun j ↦
      if hj : j.1 < k then as ⟨j.1, hj⟩ else bs ⟨j.1 - k, by omega⟩
    have hys := (hinner (Fin.append Fin.elim0 ys)).mp (h ys)
    have ha_eq : (fun i : Fin k ↦ Fin.append Fin.elim0 ys ⟨i.1, by omega⟩) = as := by
      funext i; rw [hcast]; dsimp [ys]; simp [i.2]
    have hb_eq : (fun i : Fin k ↦ Fin.append Fin.elim0 ys ⟨k + i.1, by omega⟩) = bs := by
      funext i; rw [hcast]; dsimp [ys]
      have hnot : ¬k + i.1 < k := by omega
      simp [hnot]
    rw [ha_eq, hb_eq] at hys
    exact hys (fun i ↦ by
      have hi := hab i
      have h1 : Fin.append Fin.elim0 ys ⟨i.1, by omega⟩ = as i := congrFun ha_eq i
      have h2 : Fin.append Fin.elim0 ys ⟨k + i.1, by omega⟩ = bs i := congrFun hb_eq i
      simpa [h1, h2] using hi) hL
  · intro h ys
    refine (hinner (Fin.append Fin.elim0 ys)).mpr (h _ _)

theorem eval_congAxiom_crisp {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (rk : ℕ × ℕ) :
    I.eval Empty.elim Fin.elim0 (toGFormula (congAxiom rk) 0 (le_of_eq (varBound_congAxiom rk))) =
        0 ∨
      I.eval Empty.elim Fin.elim0 (toGFormula (congAxiom rk) 0 (le_of_eq (varBound_congAxiom rk))) =
        1 := by
  have hall_crisp : ∀ (n : ℕ) {d : ℕ} (xs : Fin d → M) (ψ : RawGFormula)
      (hψ : (rawAlls n ψ).varBound ≤ d),
      (∀ ys : Fin n → M, I.eval Empty.elim (Fin.append xs ys)
        (toGFormula ψ (d + n) (by rw [varBound_rawAlls] at hψ; omega)) = 0 ∨
        I.eval Empty.elim (Fin.append xs ys)
        (toGFormula ψ (d + n) (by rw [varBound_rawAlls] at hψ; omega)) = 1) →
      I.eval Empty.elim xs (toGFormula (rawAlls n ψ) d hψ) = 0 ∨
        I.eval Empty.elim xs (toGFormula (rawAlls n ψ) d hψ) = 1 := by
    intro n
    induction n with
    | zero =>
      intro d xs ψ hψ hc
      simp only [rawAlls]
      have happ : Fin.append xs (Fin.elim0 (α := M)) = xs := by
        funext i; exact Fin.append_left xs Fin.elim0 i
      simpa [happ] using hc Fin.elim0
    | succ n ih =>
      intro d xs ψ hψ hc
      have hvb : (rawAlls n ψ).varBound ≤ d + 1 := by
        simp only [rawAlls, RawGFormula.varBound_all] at hψ; omega
      have hstep : ∀ u : M, I.eval Empty.elim (Fin.snoc xs u)
          (toGFormula (rawAlls n ψ) (d + 1) hvb) = 0 ∨
          I.eval Empty.elim (Fin.snoc xs u) (toGFormula (rawAlls n ψ) (d + 1) hvb) = 1 := fun u ↦
        ih (Fin.snoc xs u) ψ hvb fun ys ↦ by
          rw [eval_toGFormula_append_snoc_cons I xs u ys ψ]
          exact hc (Fin.cons u ys)
      by_cases hall1 : ∀ u : M, I.eval Empty.elim (Fin.snoc xs u)
          (toGFormula (rawAlls n ψ) (d + 1) hvb) = 1
      · refine Or.inr ?_
        simp only [rawAlls, toGFormula_all, GInterp.eval_all]
        have hfun : (fun u : M ↦ I.eval Empty.elim (Fin.snoc xs u)
            (toGFormula (rawAlls n ψ) (d + 1) hvb)) = fun _ ↦ 1 := funext hall1
        rw [hfun, Set.range_const, csInf_singleton]
      · push Not at hall1
        rcases hall1 with ⟨u₀, hu₀⟩
        have h0 : I.eval Empty.elim (Fin.snoc xs u₀) (toGFormula (rawAlls n ψ) (d + 1) hvb) = 0 :=
          (hstep u₀).resolve_right hu₀
        refine Or.inl (le_antisymm ?_ (I.eval_nonneg _ _ _))
        simp only [rawAlls, toGFormula_all, GInterp.eval_all]
        have hle := csInf_le (V.bddBelow_range (f := fun w : M ↦
          I.eval Empty.elim (Fin.snoc xs w) (toGFormula (rawAlls n ψ) (d + 1) hvb))
          fun w ↦ I.eval_mem _ _ _) ⟨u₀, rfl⟩
        dsimp only at hle; rw [h0] at hle; exact hle
  rcases rk with ⟨r, k⟩
  simp only [congAxiom]
  refine hall_crisp (2 * k) Fin.elim0 _ _ fun ys ↦ ?_
  simp only [toGFormula_imp, GInterp.eval_imp]
  have hpre_vb : (rawConjList ((List.range k).map fun i ↦
      RawGFormula.and (RawGFormula.and (rawRel1 relDom i) (rawRel1 relDom (k + i)))
        (rawRel2 relEq i (k + i)))).varBound ≤ 0 + 2 * k := by
    refine varBound_rawConjList fun a ha ↦ ?_
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    have hik : i < k := List.mem_range.mp hi
    simp only [RawGFormula.varBound_and, varBound_rawRel1, varBound_rawRel2]; omega
  have h1 : I.eval Empty.elim (Fin.append Fin.elim0 ys) (toGFormula (rawConjList
      ((List.range k).map fun i ↦
        RawGFormula.and (RawGFormula.and (rawRel1 relDom i) (rawRel1 relDom (k + i)))
          (rawRel2 relEq i (k + i)))) (0 + 2 * k) hpre_vb) = 0 ∨
      I.eval Empty.elim (Fin.append Fin.elim0 ys) (toGFormula (rawConjList
      ((List.range k).map fun i ↦
        RawGFormula.and (RawGFormula.and (rawRel1 relDom i) (rawRel1 relDom (k + i)))
          (rawRel2 relEq i (k + i)))) (0 + 2 * k) hpre_vb) = 1 := by
    refine eval_rawConjList_crisp I _ _ hpre_vb fun a ha ha_le ↦ ?_
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    have hik : i < k := List.mem_range.mp hi
    simp only [toGFormula_and, GInterp.eval_and]
    rw [eval_rawRel1 I _ (by omega), eval_rawRel1 I _ (by omega),
      eval_rawRel2 I _ (by omega) (by omega)]
    split_ifs <;> simp
  rw [eval_rawDneg, eval_rawDneg]
  rcases h1 with h0 | h1'
  · rw [h0]; split_ifs <;>
      simp [goedelImp_of_le le_rfl, goedelImp_of_le (by norm_num : (0 : ℝ) ≤ 1),
        goedelImp_of_gt (by norm_num : (0 : ℝ) < 1)]
  · rw [h1']; split_ifs <;>
      simp [goedelImp_of_le le_rfl, goedelImp_of_le (by norm_num : (0 : ℝ) ≤ 1),
        goedelImp_of_gt (by norm_num : (0 : ℝ) < 1)]

theorem eval_closeEx {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp stdLang V M) :
    ∀ (k : ℕ) (φ : RawGFormula) (hφ : φ.varBound ≤ k),
      (∀ xs : Fin k → M,
        I.eval Empty.elim xs (toGFormula φ k hφ) = 0 ∨
          I.eval Empty.elim xs (toGFormula φ k hφ) = 1) →
      I.eval Empty.elim Fin.elim0
          (toGFormula (closeEx k φ) 0 (le_of_eq (varBound_closeEx k φ hφ))) =
        @ite ℝ (∃ xs : Fin k → M,
            (∀ i : Fin k, 0 < I.relMap (n := 1) relDom ![xs i]) ∧
            I.eval Empty.elim xs (toGFormula φ k hφ) = 1)
          (Classical.propDecidable _) 1 0
  | 0, φ, hφ, hcrisp => by
    classical
    simp only [closeEx]
    rcases hcrisp Fin.elim0 with h0 | h1
    · rw [h0]
      have hnot : ¬∃ xs : Fin 0 → M,
          (∀ i : Fin 0, 0 < I.relMap (n := 1) relDom ![xs i]) ∧
          I.eval Empty.elim xs (toGFormula φ 0 hφ) = 1 := by
        rintro ⟨xs, _, hxs⟩
        have heq : xs = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        rw [heq, h0] at hxs; norm_num at hxs
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    · rw [h1]
      have hex : ∃ xs : Fin 0 → M,
          (∀ i : Fin 0, 0 < I.relMap (n := 1) relDom ![xs i]) ∧
          I.eval Empty.elim xs (toGFormula φ 0 hφ) = 1 :=
        ⟨Fin.elim0, fun i ↦ Fin.elim0 i, h1⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
  | k + 1, φ, hφ, hcrisp => by
    classical
    simp only [closeEx]
    have hψ_vb : (rawExDom k φ).varBound ≤ k := by simp [rawExDom]; omega
    have hψ_eval : ∀ xs : Fin k → M,
        I.eval Empty.elim xs (toGFormula (rawExDom k φ) k hψ_vb) =
          if ∃ u : M, 0 < I.relMap (n := 1) relDom ![u] ∧
              I.eval Empty.elim (Fin.snoc xs u) (toGFormula φ (k + 1) hφ) = 1
          then 1 else 0 := fun xs ↦
      eval_rawExPred I (R := relDom) xs φ hφ fun u ↦ hcrisp (Fin.snoc xs u)
    have hψ_crisp : ∀ xs : Fin k → M,
        I.eval Empty.elim xs (toGFormula (rawExDom k φ) k hψ_vb) = 0 ∨
          I.eval Empty.elim xs (toGFormula (rawExDom k φ) k hψ_vb) = 1 := fun xs ↦ by
      rw [hψ_eval xs]; split_ifs <;> simp
    rw [eval_closeEx I k (rawExDom k φ) hψ_vb hψ_crisp]
    congr 1; apply propext
    constructor
    · rintro ⟨xs, hdom, hev⟩
      rw [hψ_eval xs] at hev
      split_ifs at hev with hex
      · rcases hex with ⟨u, hdu, hφu⟩
        refine ⟨Fin.snoc xs u, fun i ↦ ?_, hφu⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using hdu
        · simpa [Fin.snoc_castSucc] using hdom j
      · norm_num at hev
    · rintro ⟨ys, hdom, hφy⟩
      refine ⟨Fin.init ys, fun j ↦ by simpa [Fin.init] using hdom j.castSucc, ?_⟩
      rw [hψ_eval (Fin.init ys)]
      have hex : ∃ u : M, 0 < I.relMap (n := 1) relDom ![u] ∧
          I.eval Empty.elim (Fin.snoc (Fin.init ys) u) (toGFormula φ (k + 1) hφ) = 1 :=
        ⟨ys (Fin.last k), hdom (Fin.last k), by simpa [Fin.snoc_init_self] using hφy⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]

end ReductionSemantics

end Papers.arxiv_2512_05772

