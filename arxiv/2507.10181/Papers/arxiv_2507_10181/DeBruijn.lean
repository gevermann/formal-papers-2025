module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalmer Apinis, Danel Ahman, "A simple
   formalization of alpha-equivalence", arXiv:2507.10181 (v7), https://arxiv.org/abs/2507.10181,
   DOI: https://doi.org/10.46298/lmcs-22(4:15)2026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10181.Defs

/-!
# Native De Bruijn Representation and De Bruijn Detour Equivalence

Formalization of Section 11 (`\ref{s:debruijn}`) of Apinis and Ahman (*A simple formalization of
alpha-equivalence*, `arXiv:2507.10181v7`, LMCS 22(4:15), 2026) under standard Lean axioms.

## Main definitions & results

- Section 11.1 (`LamDB.v`): `LamDB`, `AlphaDBNative`, `globals`, `lift`, `substGlobalDB`, and
  native equivalence, congruence, free-variable, and composition laws (`alphaDBNative_*`,
  `substGlobalDB_congr`, `substDBCtx_congr`, `substGlobalDB_comp`).
- Section 11.2 (`LamDBdetour.v:120-235, 373-963, 998-1022`): `findVarRev`, `findVar`, `lam2DB`,
  `substDBCtx`, `bindGlobal`, `AlphaDB`, equivalence/congruence/FV laws (`alphaDBRefl`,
  `alphaDBSym`, `alphaDBTrans`, `globals_lam2DB`, `alphaDBFV`, `alphaDBConvApp`,
  `alphaDBConvAbsCtx`, `alphaDBConvAbs`), index-algebra and correspondence laws
  (`substDBCtx_lift_cancel`, `lift_lift_comm`, `substDBCtx_lift_binder`, `substDBCtx_swap`,
  `subst_lam2DB_contextual`), and compatibility/contraction/swap theorems
  (`alphaDBSubstAlphaMain`, `alphaDBSubstAlpha`, `alphaDBSubstAlphaSimple`,
  `alphaDBSubstitutivity`, `alphaDBCongruence`, `alphaDBContraction`, `alphaDBSubstFunctional`,
  `alphaDBSubstSwapRel`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_10181

open scoped Papers.arxiv_2507_10181

/-! ### Section 11.1: Native De Bruijn Terms -/

/-- Locally nameless de Bruijn $\lambda$-terms over global variable type `V`. -/
inductive LamDB (V : Type*) where
  | varDB : V → LamDB V                  -- named global variable occurrence
  | relDB : ℕ → LamDB V                  -- relative de Bruijn index (`0` = innermost binder)
  | appDB : LamDB V → LamDB V → LamDB V  -- function application
  | absDB : LamDB V → LamDB V            -- unnamed $\lambda$-abstraction
  deriving DecidableEq

/-- Native de Bruijn $\alpha$-equivalence, defined simply as propositional equality. -/
@[expose] def AlphaDBNative {V : Type*} (t u : LamDB V) : Prop := t = u

/-- Decidability of `AlphaDBNative` when `V` has decidable equality. -/
scoped instance instDecidableAlphaDBNative {V : Type*} [DecidableEq V] (t u : LamDB V) :
    Decidable (AlphaDBNative t u) := inferInstanceAs (Decidable (t = u))

/-- List of named global variable occurrences in a de Bruijn term. -/
@[expose] def globals {V : Type*} : LamDB V → List V
  | .varDB x => [x]
  | .relDB _ => []
  | .appDB f a => globals f ++ globals a
  | .absDB b => globals b

/-- Global variables of a named variable node. -/
@[simp] theorem globals_varDB {V : Type*} (x : V) : globals (LamDB.varDB x) = [x] := rfl
/-- Relative de Bruijn indices have no global variables. -/
@[simp] theorem globals_relDB {V : Type*} (i : ℕ) : globals (LamDB.relDB i : LamDB V) = [] := rfl
/-- Global variables of an application concatenate those of its subterms. -/
@[simp] theorem globals_appDB {V : Type*} (f a : LamDB V) :
    globals (LamDB.appDB f a) = globals f ++ globals a := rfl
/-- Global variables of an abstraction are those of its body. -/
@[simp] theorem globals_absDB {V : Type*} (b : LamDB V) : globals (LamDB.absDB b) = globals b := rfl

/-- Shift relative de Bruijn indices `≥ k` upward by `d`. -/
@[expose] def lift {V : Type*} (d k : ℕ) : LamDB V → LamDB V
  | .varDB x => .varDB x
  | .relDB i => if i < k then .relDB i else .relDB (d + i)
  | .appDB f a => .appDB (lift d k f) (lift d k a)
  | .absDB b => .absDB (lift d (k + 1) b)

/-- Shifting leaves named global variables unchanged. -/
@[simp] theorem lift_varDB {V : Type*} (d k : ℕ) (x : V) :
    lift d k (LamDB.varDB x) = .varDB x := rfl
/-- Shifting a relative index adds `d` when `k ≤ i`. -/
@[simp] theorem lift_relDB {V : Type*} (d k i : ℕ) :
    lift d k (LamDB.relDB i : LamDB V) = if i < k then .relDB i else .relDB (d + i) := rfl
/-- Shifting distributes over application. -/
@[simp] theorem lift_appDB {V : Type*} (d k : ℕ) (f a : LamDB V) :
    lift d k (LamDB.appDB f a) = .appDB (lift d k f) (lift d k a) := rfl
/-- Shifting under an abstraction increments the cutoff `k`. -/
@[simp] theorem lift_absDB {V : Type*} (d k : ℕ) (b : LamDB V) :
    lift d k (LamDB.absDB b) = .absDB (lift d (k + 1) b) := rfl

/-- Shifting by `0` is the identity. -/
@[simp] theorem lift_zero {V : Type*} (k : ℕ) (t : LamDB V) : lift 0 k t = t := by
  induction t generalizing k with
  | varDB => rfl
  | relDB i => by_cases hik : i < k <;> simp [hik]
  | appDB f a ihf iha => simp [ihf k, iha k]
  | absDB b ih => simp [ih (k + 1)]

/-- Shifting relative indices preserves the list of global variables. -/
@[simp] theorem globals_lift {V : Type*} (d k : ℕ) (t : LamDB V) :
    globals (lift d k t) = globals t := by
  induction t generalizing k with
  | varDB => rfl
  | relDB i => by_cases hik : i < k <;> simp [hik]
  | appDB f a ihf iha => simp [ihf k, iha k]
  | absDB b ih => simp [ih (k + 1)]

/-- Capture-free substitution for a named global variable `x` in `t`, shifting `u` by `lift 1 0`
under each abstraction so open relative indices in `u` are not captured. -/
@[expose] def substGlobalDB {V : Type*} [DecidableEq V] : LamDB V → V → LamDB V → LamDB V
  | .varDB y, x, u => if y = x then u else .varDB y
  | .relDB i, _, _ => .relDB i
  | .appDB f a, x, u => .appDB (substGlobalDB f x u) (substGlobalDB a x u)
  | .absDB b, x, u => .absDB (substGlobalDB b x (lift 1 0 u))

/-- Global substitution on a named variable node. -/
@[simp] theorem substGlobalDB_varDB {V : Type*} [DecidableEq V] (y x : V) (u : LamDB V) :
    substGlobalDB (.varDB y) x u = if y = x then u else .varDB y := rfl
/-- Global substitution leaves relative indices unchanged. -/
@[simp] theorem substGlobalDB_relDB {V : Type*} [DecidableEq V] (i : ℕ) (x : V) (u : LamDB V) :
    substGlobalDB (.relDB i) x u = .relDB i := rfl
/-- Global substitution distributes over application. -/
@[simp] theorem substGlobalDB_appDB {V : Type*} [DecidableEq V] (f a : LamDB V) (x : V)
    (u : LamDB V) :
    substGlobalDB (.appDB f a) x u = .appDB (substGlobalDB f x u) (substGlobalDB a x u) := rfl
/-- Global substitution under an abstraction shifts `u` by `lift 1 0`. -/
@[simp] theorem substGlobalDB_absDB {V : Type*} [DecidableEq V] (b : LamDB V) (x : V)
    (u : LamDB V) :
    substGlobalDB (.absDB b) x u = .absDB (substGlobalDB b x (lift 1 0 u)) := rfl

/-- Reflexivity of native de Bruijn $\alpha$-equivalence. -/
theorem alphaDBNative_refl {V : Type*} (t : LamDB V) : AlphaDBNative t t := rfl
/-- Symmetry of native de Bruijn $\alpha$-equivalence. -/
theorem alphaDBNative_symm {V : Type*} {t u : LamDB V} (h : AlphaDBNative t u) :
    AlphaDBNative u t := h.symm
/-- Transitivity of native de Bruijn $\alpha$-equivalence. -/
theorem alphaDBNative_trans {V : Type*} {t u v : LamDB V}
    (h₁ : AlphaDBNative t u) (h₂ : AlphaDBNative u v) : AlphaDBNative t v := h₁.trans h₂
/-- Application congruence for native de Bruijn $\alpha$-equivalence. -/
theorem alphaDBNative_app {V : Type*} {f g a b : LamDB V}
    (hf : AlphaDBNative f g) (ha : AlphaDBNative a b) :
    AlphaDBNative (.appDB f a) (.appDB g b) := by rw [AlphaDBNative] at hf ha ⊢; rw [hf, ha]
/-- Abstraction congruence for native de Bruijn $\alpha$-equivalence. -/
theorem alphaDBNative_abs {V : Type*} {t u : LamDB V} (h : AlphaDBNative t u) :
    AlphaDBNative (.absDB t) (.absDB u) := congrArg LamDB.absDB h
/-- Native de Bruijn $\alpha$-equivalence preserves global variables. -/
theorem alphaDBNative_globals {V : Type*} {t u : LamDB V} (h : AlphaDBNative t u) :
    globals t = globals u := congrArg globals h
/-- Congruence of global variable substitution under native de Bruijn $\alpha$-equivalence. -/
theorem substGlobalDB_congr {V : Type*} [DecidableEq V] {t t' u u' : LamDB V} (x : V)
    (ht : AlphaDBNative t t') (hu : AlphaDBNative u u') :
    AlphaDBNative (substGlobalDB t x u) (substGlobalDB t' x u') := by
  rw [AlphaDBNative] at ht hu ⊢; rw [ht, hu]

private lemma substGlobalDB_unused {V : Type*} [DecidableEq V] (t : LamDB V) (x : V)
    (u : LamDB V) (hx : x ∉ globals t) : substGlobalDB t x u = t := by
  induction t generalizing u with
  | varDB v => simp only [globals_varDB, List.mem_singleton] at hx; simp [Ne.symm hx]
  | relDB => rfl
  | appDB f a ihf iha =>
    simp only [globals_appDB, List.mem_append, not_or] at hx; simp [ihf u hx.1, iha u hx.2]
  | absDB b ih => simp only [globals_absDB] at hx; simp [ih (lift 1 0 u) hx]

private lemma lift_lift_comm_gen {V : Type*} (t : LamDB V) (a c d k : ℕ) (hdk : d ≤ k) :
    lift a (k + c) (lift c d t) = lift c d (lift a k t) := by
  induction t generalizing d k with
  | varDB => rfl
  | relDB i =>
    by_cases hid : i < d <;> by_cases hik : i < k
    · simp [hid, hik, show i < k + c by omega]
    · omega
    · simp [hid, hik, show c + i < k + c by omega]
    · simp only [lift_relDB, hid, hik, ite_false, show ¬ c + i < k + c by omega,
        show ¬ a + i < d by omega]; congr 1; omega
  | appDB f b ihf ihb => simp [ihf d k hdk, ihb d k hdk]
  | absDB b ih =>
    simp only [lift_absDB]; congr 1
    rw [show k + c + 1 = (k + 1) + c by omega]; exact ih (d + 1) (k + 1) (by omega)

private lemma substGlobalDB_lift {V : Type*} [DecidableEq V] (t : LamDB V) (d k : ℕ) (x : V)
    (u : LamDB V) :
    substGlobalDB (lift d k t) x (lift d k u) = lift d k (substGlobalDB t x u) := by
  induction t generalizing k u with
  | varDB v => by_cases hvx : v = x <;> simp [hvx]
  | relDB i => by_cases hik : i < k <;> simp [hik]
  | appDB f a ihf iha => simp [ihf k u, iha k u]
  | absDB b ih =>
    simp only [lift_absDB, substGlobalDB_absDB]; congr 1
    rw [← lift_lift_comm_gen u d 1 0 k (Nat.zero_le k)]; exact ih (k + 1) (lift 1 0 u)

/-- Substitution-composition (swap) theorem for global variables on `LamDB`: when `x ≠ y` and
`x ∉ globals u₂`, sequential global substitutions commute with outer substitution inside `u₁`. -/
theorem substGlobalDB_comp {V : Type*} [DecidableEq V]
    (t u₁ u₂ : LamDB V) (x y : V) (hxy : x ≠ y) (hx : x ∉ globals u₂) :
    substGlobalDB (substGlobalDB t x u₁) y u₂ =
      substGlobalDB (substGlobalDB t y u₂) x (substGlobalDB u₁ y u₂) := by
  induction t generalizing u₁ u₂ with
  | varDB v =>
    by_cases hvx : v = x
    · subst hvx; simp [hxy]
    · by_cases hvy : v = y
      · subst hvy; simp [hxy.symm, substGlobalDB_unused u₂ x _ hx]
      · simp [hvx, hvy]
  | relDB => rfl
  | appDB f a ihf iha => simp [ihf u₁ u₂ hx, iha u₁ u₂ hx]
  | absDB b ih =>
    simp only [substGlobalDB_absDB]; congr 1
    have hx' : x ∉ globals (lift 1 0 u₂) := by simpa using hx
    rw [ih (lift 1 0 u₁) (lift 1 0 u₂) hx', substGlobalDB_lift]

/-! ### Section 11.2a: De Bruijn Translation and Basic Laws -/

/-- Auxiliary lookup in a reversed binder context (innermost-to-outermost), returning either a
relative index or a named global variable. -/
@[expose] def findVarRev {V : Type*} [DecidableEq V] : List V → ℕ → V → LamDB V
  | [], _, x => .varDB x
  | y :: ys, n, x => if x = y then .relDB n else findVarRev ys (n + 1) x

/-- Lookup in an empty reversed context yields a named global variable. -/
@[simp] theorem findVarRev_nil {V : Type*} [DecidableEq V] (n : ℕ) (x : V) :
    findVarRev ([] : List V) n x = .varDB x := rfl
/-- Cons step for `findVarRev`, matching the innermost binder `y` at index `n`. -/
@[simp] theorem findVarRev_cons {V : Type*} [DecidableEq V] (y : V) (ys : List V) (n : ℕ)
    (x : V) :
    findVarRev (y :: ys) n x = if x = y then .relDB n else findVarRev ys (n + 1) x := rfl

/-- Look up variable `x` in an outermost-to-innermost binder context `ctx`, starting at `n`. -/
@[expose] def findVar {V : Type*} [DecidableEq V] (ctx : List V) (n : ℕ) (x : V) : LamDB V :=
  findVarRev ctx.reverse n x

/-- Lookup in an empty binder context yields a named global variable. -/
@[simp] theorem findVar_nil {V : Type*} [DecidableEq V] (n : ℕ) (x : V) :
    findVar ([] : List V) n x = .varDB x := rfl
/-- Lookup in a right-extended (`snoc`) binder context checks the innermost binder `y` first. -/
@[simp] theorem findVar_snoc {V : Type*} [DecidableEq V] (ctx : List V) (y : V) (n : ℕ)
    (x : V) :
    findVar (ctx ++ [y]) n x = if x = y then .relDB n else findVar ctx (n + 1) x := by
      simp [findVar]

/-- Translate a named $\lambda$-term `t : Lam V` to a de Bruijn term `LamDB V` in context `ctx`. -/
@[expose] def lam2DB {V : Type*} [DecidableEq V] (ctx : List V) : Lam V → LamDB V
  | .var x => findVar ctx 0 x
  | .app f a => .appDB (lam2DB ctx f) (lam2DB ctx a)
  | .abs x b => .absDB (lam2DB (ctx ++ [x]) b)

/-- Translation of a named variable looks up its index in `ctx`. -/
@[simp] theorem lam2DB_var {V : Type*} [DecidableEq V] (ctx : List V) (x : V) :
    lam2DB ctx (.var x) = findVar ctx 0 x := rfl
/-- Translation distributes over application. -/
@[simp] theorem lam2DB_app {V : Type*} [DecidableEq V] (ctx : List V) (f a : Lam V) :
    lam2DB ctx (.app f a) = .appDB (lam2DB ctx f) (lam2DB ctx a) := rfl
/-- Translation of an abstraction extends the binder context on the right. -/
@[simp] theorem lam2DB_abs {V : Type*} [DecidableEq V] (ctx : List V) (x : V) (b : Lam V) :
    lam2DB ctx (.abs x b) = .absDB (lam2DB (ctx ++ [x]) b) := rfl

/-- Substitute `u` for relative de Bruijn index `k`, decrementing indices strictly above `k` and
lifting `u` by `lift 1 0` under each abstraction. -/
@[expose] def substDBCtx {V : Type*} (u : LamDB V) (k : ℕ) : LamDB V → LamDB V
  | .varDB x => .varDB x
  | .relDB i => if i < k then .relDB i else if i = k then u else .relDB (i - 1)
  | .appDB f a => .appDB (substDBCtx u k f) (substDBCtx u k a)
  | .absDB b => .absDB (substDBCtx (lift 1 0 u) (k + 1) b)

/-- Relative index substitution leaves named global variables unchanged. -/
@[simp] theorem substDBCtx_varDB {V : Type*} (u : LamDB V) (k : ℕ) (x : V) :
    substDBCtx u k (.varDB x) = .varDB x := rfl
/-- Relative index substitution on a relative de Bruijn index. -/
@[simp] theorem substDBCtx_relDB {V : Type*} (u : LamDB V) (k i : ℕ) :
    substDBCtx u k (.relDB i) =
      if i < k then .relDB i else if i = k then u else .relDB (i - 1) := rfl
/-- Relative index substitution distributes over application. -/
@[simp] theorem substDBCtx_appDB {V : Type*} (u : LamDB V) (k : ℕ) (f a : LamDB V) :
    substDBCtx u k (.appDB f a) = .appDB (substDBCtx u k f) (substDBCtx u k a) := rfl
/-- Relative index substitution under an abstraction shifts `u` and increments `k`. -/
@[simp] theorem substDBCtx_absDB {V : Type*} (u : LamDB V) (k : ℕ) (b : LamDB V) :
    substDBCtx u k (.absDB b) = .absDB (substDBCtx (lift 1 0 u) (k + 1) b) := rfl

/-- Congruence of relative-index substitution under native de Bruijn $\alpha$-equivalence. -/
theorem substDBCtx_congr {V : Type*} {t t' u u' : LamDB V} (k : ℕ)
    (ht : AlphaDBNative t t') (hu : AlphaDBNative u u') :
    AlphaDBNative (substDBCtx u k t) (substDBCtx u' k t') := by
  rw [AlphaDBNative] at ht hu ⊢; rw [ht, hu]

/-- Translation-induced context-indexed $\alpha$-equivalence on named $\lambda$-terms. -/
@[expose] def AlphaDB {V : Type*} [DecidableEq V] (xs ys : List V) (t u : Lam V) : Prop :=
  lam2DB xs t = lam2DB ys u

/-- Decidability of `AlphaDB` via decidable equality on `LamDB`. -/
scoped instance instDecidableAlphaDB {V : Type*} [DecidableEq V] (xs ys : List V) (t u : Lam V) :
    Decidable (AlphaDB xs ys t u) := inferInstanceAs (Decidable (lam2DB xs t = lam2DB ys u))

/-- Bind free occurrences of global variable `x` at relative index `k` (shifting indices `≥ k`). -/
@[expose] def bindGlobal {V : Type*} [DecidableEq V] (x : V) (k : ℕ) : LamDB V → LamDB V
  | .varDB y => if y = x then .relDB k else .varDB y
  | .relDB i => if i < k then .relDB i else .relDB (i + 1)
  | .appDB f a => .appDB (bindGlobal x k f) (bindGlobal x k a)
  | .absDB b => .absDB (bindGlobal x (k + 1) b)

/-- Binding a global variable at a named variable node. -/
@[simp] theorem bindGlobal_varDB {V : Type*} [DecidableEq V] (x y : V) (k : ℕ) :
    bindGlobal x k (.varDB y) = if y = x then .relDB k else .varDB y := rfl
/-- Binding a global variable shifts relative indices `≥ k` upward by `1`. -/
@[simp] theorem bindGlobal_relDB {V : Type*} [DecidableEq V] (x : V) (k i : ℕ) :
    bindGlobal x k (.relDB i) = if i < k then .relDB i else .relDB (i + 1) := rfl
/-- Binding a global variable distributes over application. -/
@[simp] theorem bindGlobal_appDB {V : Type*} [DecidableEq V] (x : V) (k : ℕ) (f a : LamDB V) :
    bindGlobal x k (.appDB f a) = .appDB (bindGlobal x k f) (bindGlobal x k a) := rfl
/-- Binding a global variable under an abstraction increments the target index `k`. -/
@[simp] theorem bindGlobal_absDB {V : Type*} [DecidableEq V] (x : V) (k : ℕ) (b : LamDB V) :
    bindGlobal x k (.absDB b) = .absDB (bindGlobal x (k + 1) b) := rfl

/-- Reflexivity of translation-induced $\alpha$-equivalence `AlphaDB`. -/
theorem alphaDBRefl {V : Type*} [DecidableEq V] (xs : List V) (t : Lam V) :
    AlphaDB xs xs t t := rfl
/-- Symmetry of translation-induced $\alpha$-equivalence `AlphaDB`. -/
theorem alphaDBSym {V : Type*} [DecidableEq V] {xs ys : List V} {t u : Lam V}
    (h : AlphaDB xs ys t u) : AlphaDB ys xs u t := h.symm
/-- Transitivity of translation-induced $\alpha$-equivalence `AlphaDB`. -/
theorem alphaDBTrans {V : Type*} [DecidableEq V] {xs ys zs : List V} {t u v : Lam V}
    (h₁ : AlphaDB xs ys t u) (h₂ : AlphaDB ys zs u v) : AlphaDB xs zs t v := h₁.trans h₂

private lemma listDiff_eq_filter {V : Type*} [DecidableEq V] (xs ys : List V) :
    listDiff xs ys = xs.filter (fun y => decide (y ∉ ys)) := rfl

private lemma listDiff_swap {V : Type*} [DecidableEq V] (xs ys zs : List V) :
    listDiff (listDiff xs ys) zs = listDiff (listDiff xs zs) ys := by
  rw [listDiff_eq_filter, listDiff_eq_filter, listDiff_eq_filter, listDiff_eq_filter,
    List.filter_filter, List.filter_filter]
  congr 1; ext v; simp [Bool.and_comm]

private lemma globals_findVar {V : Type*} [DecidableEq V] (ctx : List V) (n : ℕ) (x : V) :
    globals (findVar ctx n x) = listDiff [x] ctx := by
  induction ctx using List.reverseRecOn generalizing n with
  | nil => rw [findVar_nil, globals_varDB, listDiff_nil]
  | append_singleton ctx' y ih =>
    rw [findVar_snoc, listDiff_snoc]
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, globals_relDB, listDiff_eq_filter, List.filter_cons,
        List.filter_nil]; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hxy), ih (n + 1), listDiff_swap]
      have hxy' : listDiff [x] [y] = [x] := by rw [listDiff_eq_filter]; simp [hxy]
      rw [hxy']

/-- The global variables of `lam2DB ctx t` are precisely the free variables of `t` outside
`ctx`. -/
theorem globals_lam2DB {V : Type*} [DecidableEq V] (ctx : List V) (t : Lam V) :
    globals (lam2DB ctx t) = listDiff (fv t) ctx := by
  induction t generalizing ctx with
  | var x => exact globals_findVar ctx 0 x
  | app f a ihf iha => simp [ihf ctx, iha ctx]
  | abs x b ih =>
    have hfv : fv (.abs x b) = listDiff (fv b) [x] := by
      rw [fv_abs, listDiff_eq_filter]; congr 1; ext y; simp [ne_comm]
    rw [lam2DB_abs, globals_absDB, ih (ctx ++ [x]), listDiff_snoc, hfv, listDiff_swap]

/-- Translation-induced $\alpha$-equivalence preserves free variables outside the contexts. -/
theorem alphaDBFV {V : Type*} [DecidableEq V] {xs ys : List V} {t u : Lam V}
    (h : AlphaDB xs ys t u) : listDiff (fv t) xs = listDiff (fv u) ys := by
  rw [← globals_lam2DB xs t, ← globals_lam2DB ys u, h]

/-- Application congruence for `AlphaDB`. -/
theorem alphaDBConvApp {V : Type*} [DecidableEq V] {xs ys : List V} {f g a b : Lam V}
    (hf : AlphaDB xs ys f g) (ha : AlphaDB xs ys a b) :
    AlphaDB xs ys (.app f a) (.app g b) := by
  change lam2DB xs f = lam2DB ys g at hf; change lam2DB xs a = lam2DB ys b at ha
  change lam2DB xs (.app f a) = lam2DB ys (.app g b); simp [hf, ha]

/-- Context-extended abstraction congruence for `AlphaDB`. -/
theorem alphaDBConvAbsCtx {V : Type*} [DecidableEq V] {xs ys : List V} {x y : V}
    {t u : Lam V} (h : AlphaDB (xs ++ [x]) (ys ++ [y]) t u) :
    AlphaDB xs ys (.abs x t) (.abs y u) := by
  change lam2DB (xs ++ [x]) t = lam2DB (ys ++ [y]) u at h
  change lam2DB xs (.abs x t) = lam2DB ys (.abs y u); simp [h]

private lemma findVar_bindGlobal {V : Type*} [DecidableEq V] (bs : List V) (x : V) (n : ℕ)
    (z : V) :
    findVar (x :: bs) n z = bindGlobal x (n + bs.length) (findVar bs n z) := by
  induction bs using List.reverseRecOn generalizing n with
  | nil => rw [← List.nil_append [x], findVar_snoc, findVar_nil]; by_cases hzx : z =
    x <;> simp [hzx]
  | append_singleton bs' y ih =>
    rw [← List.cons_append, findVar_snoc, findVar_snoc]
    by_cases hzy : z = y
    · simp [hzy, show n < n + (bs'.length + 1) by omega]
    · simp only [hzy, ite_false, List.length_append, List.length_singleton]
      rw [show n + (bs'.length + 1) = (n + 1) + bs'.length by omega]; exact ih (n + 1)

/-- Prepending an outermost binder `x` to a context equals binding `x` at index `bs.length`. -/
theorem lam2DB_bindGlobal {V : Type*} [DecidableEq V] (bs : List V) (x : V) (t : Lam V) :
    lam2DB (x :: bs) t = bindGlobal x bs.length (lam2DB bs t) := by
  induction t generalizing bs with
  | var v => simpa [lam2DB_var] using findVar_bindGlobal bs x 0 v
  | app f a ihf iha => simp [ihf bs, iha bs]
  | abs v b ih =>
    simp only [lam2DB_abs, bindGlobal_absDB]; congr 1; rw [List.cons_append]
    simpa [List.length_append, List.length_singleton] using ih (bs ++ [v])

/-- Translating under singleton context `[x]` binds `x` at index `0` in `lam2DB [] t`. -/
theorem lam2DB_singleton {V : Type*} [DecidableEq V] (x : V) (t : Lam V) :
    lam2DB [x] t = bindGlobal x 0 (lam2DB [] t) := lam2DB_bindGlobal [] x t

/-- Abstraction congruence for `AlphaDB` on closed contexts. -/
theorem alphaDBConvAbs {V : Type*} [DecidableEq V] (x : V) {t u : Lam V}
    (h : AlphaDB [] [] t u) : AlphaDB [] [] (.abs x t) (.abs x u) := by
  apply alphaDBConvAbsCtx
  change lam2DB [] t = lam2DB [] u at h; change lam2DB [x] t = lam2DB [x] u
  rw [lam2DB_singleton, lam2DB_singleton, h]

/-! ### Section 11.2a: Index Algebra and Substitution Compatibility -/

private def addRel {V : Type*} (d : ℕ) : LamDB V → LamDB V
  | .relDB i => .relDB (d + i)
  | t => t

private lemma findVar_offset {V : Type*} [DecidableEq V] (ctx : List V) (n d : ℕ) (v : V) :
    findVar ctx (n + d) v = addRel d (findVar ctx n v) := by
  induction ctx using List.reverseRecOn generalizing n with
  | nil => rfl
  | append_singleton ctx' z ih =>
    rw [findVar_snoc, findVar_snoc]; by_cases hvz : v = z
    · simp [hvz, addRel, Nat.add_comm]
    · simp only [hvz, ite_false]; rw [show n + d + 1 = (n + 1) + d by omega]; exact ih (n + 1)

private lemma lift_findVar {V : Type*} [DecidableEq V] (ctx : List V) (n k d : ℕ) (v : V)
    (hkn : k ≤ n) : lift d k (findVar ctx n v) = addRel d (findVar ctx n v) := by
  induction ctx using List.reverseRecOn generalizing n with
  | nil => rfl
  | append_singleton ctx' z ih =>
    rw [findVar_snoc]; by_cases hvz : v = z
    · simp [hvz, show ¬ (n < k) by omega, addRel]
    · simp only [hvz, ite_false]; exact ih (n + 1) (by omega)

private lemma findVar_app_fresh {V : Type*} [DecidableEq V] (outer inserted : List V) (n : ℕ)
    (v : V) (hv : v ∉ inserted) :
    findVar (outer ++ inserted) n v = findVar outer (n + inserted.length) v := by
  induction inserted using List.reverseRecOn generalizing n with
  | nil => simp
  | append_singleton ins' z ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at hv
    rw [← List.append_assoc, findVar_snoc, ite_eq_right_iff.mpr (fun h => absurd h hv.2),
      List.length_append, List.length_singleton,
      show n + (ins'.length + 1) = (n + 1) + ins'.length by omega]
    exact ih (n + 1) hv.1

private lemma findVar_insert {V : Type*} [DecidableEq V] (outer inserted suffix : List V)
    (n : ℕ) (v : V) (hv : v ∉ inserted ∨ v ∈ suffix) :
    findVar (outer ++ inserted ++ suffix) n v =
      lift inserted.length (n + suffix.length) (findVar (outer ++ suffix) n v) := by
  induction suffix using List.reverseRecOn generalizing n with
  | nil =>
    rcases hv with h | h
    · simp only [List.append_nil, List.length_nil, Nat.add_zero]
      rw [findVar_app_fresh outer inserted n v h, findVar_offset,
        lift_findVar outer n n inserted.length v le_rfl]
    · simp at h
  | append_singleton suf' z ih =>
    rw [← List.append_assoc, findVar_snoc, ← List.append_assoc outer suf' [z], findVar_snoc]
    by_cases hvz : v = z
    · simp [hvz]
    · simp only [hvz, ite_false, List.length_append, List.length_singleton]
      rw [show n + (suf'.length + 1) = (n + 1) + suf'.length by omega]
      exact ih (n + 1) (hv.imp id (fun h => by
        simpa [List.mem_append, List.mem_singleton, hvz] using h))

private def FreshOrShadowed {V : Type*} [DecidableEq V]
    (inserted suffix : List V) (t : Lam V) : Prop :=
  ∀ z ∈ inserted, z ∉ fv t ∨ z ∈ suffix

private lemma not_fv_abs_body {V : Type*} [DecidableEq V] (z x : V) (t : Lam V)
    (hzx : z ≠ x) (habs : z ∉ fv (Lam.abs x t)) : z ∉ fv t :=
  fun ht => habs (by simp [ht, hzx.symm])

private lemma lam2DB_lift {V : Type*} [DecidableEq V]
    (outer inserted suffix : List V) (t : Lam V) (h : FreshOrShadowed inserted suffix t) :
    lam2DB (outer ++ inserted ++ suffix) t =
      lift inserted.length suffix.length (lam2DB (outer ++ suffix) t) := by
  induction t generalizing outer suffix with
  | var v =>
    simp only [lam2DB_var]
    simpa using findVar_insert outer inserted suffix 0 v (by
      by_cases hv : v ∈ inserted
      · rcases h v hv with hfv | hsuf
        · exact absurd (by simp : v ∈ fv (.var v)) hfv
        · exact Or.inr hsuf
      · exact Or.inl hv)
  | app f a ihf iha =>
    simp only [lam2DB_app, lift_appDB]; congr 1
    · exact ihf outer suffix (fun z hz => (h z hz).imp (fun hfv h' => hfv (by simp [h'])) id)
    · exact iha outer suffix (fun z hz => (h z hz).imp (fun hfv h' => hfv (by simp [h'])) id)
  | abs x b ih =>
    simp only [lam2DB_abs, lift_absDB]; congr 1
    rw [List.append_assoc (outer ++ inserted) suffix [x], List.append_assoc outer suffix [x]]
    have h' : FreshOrShadowed inserted (suffix ++ [x]) b := fun z hz =>
      if hzx : z = x then Or.inr (by simp [hzx])
      else (h z hz).imp (not_fv_abs_body z x b hzx) (fun hs => by simp [hs])
    simpa [List.length_append, List.length_singleton] using ih outer (suffix ++ [x]) h'

/-- Extending a binder context by a fresh variable `x ∉ fv t` shifts all relative indices in
`lam2DB ctx t` upward by `1`. -/
theorem lam2DB_extend_fresh {V : Type*} [DecidableEq V] (ctx : List V) (x : V) (t : Lam V)
    (hx : x ∉ fv t) : lam2DB (ctx ++ [x]) t = lift 1 0 (lam2DB ctx t) := by
  have h := lam2DB_lift ctx [x] [] t (fun z hz => by
    simp only [List.mem_singleton] at hz; subst hz; exact Or.inl hx)
  simpa using h

/-- Substituting at index `k` immediately after shifting upward by `1` at `k` cancels out. -/
theorem substDBCtx_lift_cancel {V : Type*} (t u : LamDB V) (k : ℕ) :
    substDBCtx u k (lift 1 k t) = t := by
  induction t generalizing k u with
  | varDB => rfl
  | relDB i =>
    by_cases hik : i < k
    · simp [hik]
    · simp only [lift_relDB, hik, ite_false, substDBCtx_relDB,
        show ¬ 1 + i < k by omega, show 1 + i ≠ k by omega]; congr 1; omega
  | appDB f a ihf iha => simp [ihf, iha]
  | absDB b ih => simp [ih]

/-- Two unit shifts at `d ≤ k` commute with the outer cutoff incremented by `1`. -/
theorem lift_lift_comm {V : Type*} (t : LamDB V) (d k : ℕ) (hdk : d ≤ k) :
    lift 1 (k + 1) (lift 1 d t) = lift 1 d (lift 1 k t) := lift_lift_comm_gen t 1 1 d k hdk

/-- Commutation of relative substitution with a unit shift at `d ≤ k`. -/
theorem substDBCtx_lift_binder {V : Type*} (t u : LamDB V) (d k : ℕ) (hdk : d ≤ k) :
    substDBCtx (lift 1 d u) (k + 1) (lift 1 d t) = lift 1 d (substDBCtx u k t) := by
  induction t generalizing u d k with
  | varDB => rfl
  | relDB i =>
    by_cases hid : i < d <;> by_cases hik : i < k
    · simp [hid, hik, show i < k + 1 by omega]
    · omega
    · simp [hid, hik, show 1 + i < k + 1 by omega]
    · by_cases hieq : i = k
      · subst hieq; simp [hid, show 1 + i = i + 1 by omega]
      · simp only [lift_relDB, hid, hik, hieq, ite_false, substDBCtx_relDB,
          show ¬ 1 + i < k + 1 by omega, show 1 + i ≠ k + 1 by omega, show ¬ i - 1 < d by omega]
        congr 1; omega
  | appDB f a ihf iha => simp [ihf u d k hdk, iha u d k hdk]
  | absDB b ih =>
    simp only [lift_absDB, substDBCtx_absDB]; congr 1
    rw [← lift_lift_comm u 0 d (Nat.zero_le d)]; exact ih (lift 1 0 u) (d + 1) (k + 1) (by omega)

/-- De Bruijn substitution composition / swap lemma at index `k`. -/
theorem substDBCtx_swap {V : Type*} (t u v : LamDB V) (k : ℕ) :
    substDBCtx v k (substDBCtx u (k + 1) t) =
      substDBCtx (substDBCtx v k u) k (substDBCtx (lift 1 k v) k t) := by
  induction t generalizing u v k with
  | varDB => rfl
  | relDB i =>
    by_cases hik : i < k
    · simp [hik, show i < k + 1 by omega]
    · by_cases hieq : i = k
      · subst hieq; simp [substDBCtx_lift_cancel]
      · by_cases his : i = k + 1
        · subst his; simp [show ¬ k + 1 < k by omega]
        · simp only [substDBCtx_relDB, show ¬ i < k + 1 by omega, his, hik, hieq, ite_false,
            show ¬ i - 1 < k by omega, show i - 1 ≠ k by omega]
  | appDB f a ihf iha => simp [ihf, iha]
  | absDB b ih =>
    simp only [substDBCtx_absDB]; congr 1
    rw [ih, substDBCtx_lift_binder u v 0 k (Nat.zero_le k), lift_lift_comm v 0 k (Nat.zero_le k)]

private lemma substDBCtx_shadowed {V : Type*} [DecidableEq V]
    (outer : List V) (x : V) (suffix : List V) (t : Lam V) (u : LamDB V) (hx : x ∈ suffix) :
    substDBCtx u suffix.length (lam2DB (outer ++ [x] ++ suffix) t) =
      lam2DB (outer ++ suffix) t := by
  have hlift := lam2DB_lift outer [x] suffix t (fun z hz => by
    simp only [List.mem_singleton] at hz; subst hz; exact Or.inr hx)
  simp only [List.length_singleton] at hlift; rw [hlift]
  exact substDBCtx_lift_cancel (lam2DB (outer ++ suffix) t) u suffix.length

/-- Central correspondence theorem between relational capture-avoiding substitution `Subst` on
named terms and relative index substitution `substDBCtx` under `lam2DB`. -/
theorem subst_lam2DB_contextual {V : Type*} [DecidableEq V]
    (xs xs' : List V) (x : V) (t u v : Lam V) (hx : x ∉ xs') (hsub : Subst x u t v) :
    substDBCtx (lam2DB (xs ++ xs') u) xs'.length (lam2DB (xs ++ [x] ++ xs') t) =
      lam2DB (xs ++ xs') v := by
  induction hsub generalizing xs' with
  | varEq =>
    simp only [lam2DB_var]
    rw [findVar_app_fresh (xs ++ [x]) xs' 0 x hx, Nat.zero_add, findVar_snoc]; simp
  | varNeq w hwx =>
    simp only [lam2DB_var]
    have hfind := findVar_insert xs [x] xs' 0 w (Or.inl (by simp [hwx]))
    simp only [List.length_singleton, Nat.zero_add] at hfind; rw [hfind, substDBCtx_lift_cancel]
  | app f f' a a' _ _ ihf iha =>
    simp only [lam2DB_app, substDBCtx_appDB, ihf xs' hx, iha xs' hx]
  | absEq b =>
    simp only [lam2DB_abs, substDBCtx_absDB]; congr 1
    simpa [List.append_assoc] using
      substDBCtx_shadowed xs x (xs' ++ [x]) b (lift 1 0 (lam2DB (xs ++ xs') u)) (by simp)
  | absNF y b b' hyx hyu _ ih =>
    simp only [lam2DB_abs, substDBCtx_absDB]; congr 1
    have hu : lam2DB (xs ++ (xs' ++ [y])) u = lift 1 0 (lam2DB (xs ++ xs') u) := by
      rw [← List.append_assoc]; exact lam2DB_extend_fresh (xs ++ xs') y u hyu
    rw [← hu]; simpa [List.append_assoc] using ih (xs' ++ [y]) (by simp [hx, hyx.symm])

/-- Main context-indexed substitution compatibility theorem via the de Bruijn detour. -/
theorem alphaDBSubstAlphaMain {V : Type*} [DecidableEq V]
    (t t' u u' v v' : Lam V) (xs ys : List V) (x y : V) (xs' ys' : List V)
    (hlen : xs'.length = ys'.length) (hx : x ∉ xs') (hy : y ∉ ys')
    (hu : AlphaDB (xs ++ xs') (ys ++ ys') u u')
    (ht : AlphaDB (xs ++ [x] ++ xs') (ys ++ [y] ++ ys') t t')
    (hsub : Subst x u t v) (hsub' : Subst y u' t' v') :
    AlphaDB (xs ++ xs') (ys ++ ys') v v' := by
  have ev := subst_lam2DB_contextual xs xs' x t u v hx hsub
  have ev' := subst_lam2DB_contextual ys ys' y t' u' v' hy hsub'
  change lam2DB (xs ++ xs') u = lam2DB (ys ++ ys') u' at hu
  change lam2DB (xs ++ [x] ++ xs') t = lam2DB (ys ++ [y] ++ ys') t' at ht
  change lam2DB (xs ++ xs') v = lam2DB (ys ++ ys') v'; rw [← ev, ← ev', hu, ht, hlen]

/-- Substitution compatibility under `AlphaDB` at the top of binder contexts. -/
theorem alphaDBSubstAlpha {V : Type*} [DecidableEq V]
    (t t' u u' v v' : Lam V) (xs ys : List V) (x y : V)
    (hu : AlphaDB xs ys u u') (habs : AlphaDB xs ys (.abs x t) (.abs y t'))
    (hsub : Subst x u t v) (hsub' : Subst y u' t' v') : AlphaDB xs ys v v' := by
  change lam2DB xs (.abs x t) = lam2DB ys (.abs y t') at habs
  simp only [lam2DB_abs, LamDB.absDB.injEq] at habs
  have hu' : AlphaDB (xs ++ []) (ys ++ []) u u' := by simpa [AlphaDB] using hu
  have ht' : AlphaDB (xs ++ [x] ++ []) (ys ++ [y] ++ []) t t' := by simpa [AlphaDB] using habs
  simpa [AlphaDB] using
    alphaDBSubstAlphaMain t t' u u' v v' xs ys x y [] [] rfl (by simp) (by simp) hu' ht' hsub hsub'

/-- Closed-context substitution compatibility when `u` is substituted into `AlphaDB` terms. -/
theorem alphaDBSubstAlphaSimple {V : Type*} [DecidableEq V]
    (t t' : Lam V) (x : V) (u v v' : Lam V)
    (ht : AlphaDB [] [] t t') (hsub : Subst x u t v) (hsub' : Subst x u t' v') :
    AlphaDB [] [] v v' :=
  alphaDBSubstAlpha t t' u u v v' [] [] x x (alphaDBRefl [] u) (alphaDBConvAbs x ht) hsub hsub'

/-- Substitutivity for `AlphaDB`: substituting `AlphaDB`-equivalent arguments into `t` yields
`AlphaDB`-equivalent results. -/
theorem alphaDBSubstitutivity {V : Type*} [DecidableEq V]
    (t : Lam V) (x : V) (u u' v v' : Lam V)
    (hu : AlphaDB [] [] u u') (hsub : Subst x u t v) (hsub' : Subst x u' t v') :
    AlphaDB [] [] v v' :=
  alphaDBSubstAlpha t t u u' v v' [] [] x x hu (alphaDBRefl [] (.abs x t)) hsub hsub'

/-- General contextual congruence for `AlphaDB` under relational substitution. -/
theorem alphaDBCongruence {V : Type*} [DecidableEq V]
    (t t' u v v' : Lam V) (xs ys : List V) (x y : V) (xs' ys' : List V)
    (hlen : xs'.length = ys'.length) (hx : x ∉ xs') (hy : y ∉ ys')
    (hu : AlphaDB (xs ++ xs') (ys ++ ys') u u)
    (ht : AlphaDB (xs ++ [x] ++ xs') (ys ++ [y] ++ ys') t t')
    (hsub : Subst x u t v) (hsub' : Subst y u t' v') : AlphaDB (xs ++ xs') (ys ++ ys') v v' :=
  alphaDBSubstAlphaMain t t' u u v v' xs ys x y xs' ys' hlen hx hy hu ht hsub hsub'

private lemma alphaBoundVar {V : Type*} [DecidableEq V]
    (xs ys xs' ys' : List V) (x y : V)
    (hlen : xs.length = ys.length) (hx : x ∉ xs) (hy : y ∉ ys) :
    AlphaDB (xs' ++ [x] ++ xs) (ys' ++ [y] ++ ys) (.var x) (.var y) := by
  change lam2DB (xs' ++ [x] ++ xs) (.var x) = lam2DB (ys' ++ [y] ++ ys) (.var y)
  simp only [lam2DB_var]
  rw [findVar_app_fresh (xs' ++ [x]) xs 0 x hx, findVar_snoc,
    findVar_app_fresh (ys' ++ [y]) ys 0 y hy, findVar_snoc]
  simp [hlen]

/-- Contraction rule for `AlphaDB`: replacing two adjacent parameters by one preserves
translation-induced $\alpha$-equivalence. -/
theorem alphaDBContraction {V : Type*} [DecidableEq V]
    (t t' v v' : Lam V) (xs ys xs' ys' : List V) (x₁ x₂ y₁ y₂ : V)
    (hlen : xs.length = ys.length) (hx₁ : x₁ ∉ xs) (hy₁ : y₁ ∉ ys)
    (hx₂ : x₂ ∉ [x₁] ++ xs) (hy₂ : y₂ ∉ [y₁] ++ ys)
    (ht : AlphaDB (xs' ++ [x₂, x₁] ++ xs) (ys' ++ [y₂, y₁] ++ ys) t t')
    (hsub : Subst x₂ (.var x₁) t v) (hsub' : Subst y₂ (.var y₁) t' v') :
    AlphaDB (xs' ++ [x₁] ++ xs) (ys' ++ [y₁] ++ ys) v v' := by
  have ht' : AlphaDB (xs' ++ [x₂] ++ ([x₁] ++ xs)) (ys' ++ [y₂] ++ ([y₁] ++ ys)) t t' := by
    simpa [List.append_assoc] using ht
  have hu : AlphaDB (xs' ++ ([x₁] ++ xs)) (ys' ++ ([y₁] ++ ys)) (.var x₁) (.var y₁) := by
    simpa [List.append_assoc] using alphaBoundVar xs ys xs' ys' x₁ y₁ hlen hx₁ hy₁
  simpa [List.append_assoc] using alphaDBSubstAlphaMain t t' (.var x₁) (.var y₁) v v' xs' ys'
    x₂ y₂ ([x₁] ++ xs) ([y₁] ++ ys) (by simp [hlen]) hx₂ hy₂ hu ht' hsub hsub'

/-- Functionality up to `AlphaDB`: any two results of `Subst x u t` are `AlphaDB`-equivalent. -/
theorem alphaDBSubstFunctional {V : Type*} [DecidableEq V]
    (t : Lam V) (x : V) (u v v' : Lam V)
    (hsub : Subst x u t v) (hsub' : Subst x u t v') : AlphaDB [] [] v v' :=
  alphaDBSubstAlphaSimple t t x u v v' (alphaDBRefl [] t) hsub hsub'

/-- Relational substitution composition (swap) theorem under `AlphaDB`. -/
theorem alphaDBSubstSwapRel {V : Type*} [DecidableEq V]
    (t₁ t₂ t₃ u₁ u₂ : Lam V) (x y : V) (u₁' t₂' t₃' : Lam V)
    (hxy : x ≠ y) (hfresh : x ∉ fv u₂)
    (h₁₂ : Subst x u₁ t₁ t₂) (h₂₃ : Subst y u₂ t₂ t₃) (hu : Subst y u₂ u₁ u₁')
    (h₁₂' : Subst y u₂ t₁ t₂') (h₂₃' : Subst x u₁' t₂' t₃') : AlphaDB [] [] t₃ t₃' := by
  have ex₁ := subst_lam2DB_contextual [] [y] x t₁ u₁ t₂ (by simp [hxy]) h₁₂
  have ey₂ := subst_lam2DB_contextual [] [] y t₂ u₂ t₃ (by simp) h₂₃
  have euy := subst_lam2DB_contextual [] [] y u₁ u₂ u₁' (by simp) hu
  have ey₁ := subst_lam2DB_contextual [x] [] y t₁ u₂ t₂' (by simp) h₁₂'
  have ex₂ := subst_lam2DB_contextual [] [] x t₂' u₁' t₃' (by simp) h₂₃'
  have efresh := lam2DB_extend_fresh [] x u₂ hfresh
  simp only [List.nil_append, List.append_nil, List.length_singleton, List.length_nil]
    at ex₁ ey₂ euy ey₁ ex₂ efresh
  change lam2DB [] t₃ = lam2DB [] t₃'
  rw [← ey₂, ← ex₁, ← ex₂, ← ey₁, ← euy, efresh]
  exact substDBCtx_swap (lam2DB [x, y] t₁) (lam2DB [y] u₁) (lam2DB [] u₂) 0

end Papers.arxiv_2507_10181
