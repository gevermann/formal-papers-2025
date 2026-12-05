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

public import Mathlib.Basic.Denumerable

/-!
# Shared Definitions for Inductive Alpha-Equivalence of Untyped Lambda Terms

Shared data types, typeclasses, inductive relations, computable functions, and `@[simp]`
unfolding equations from Apinis and Ahman (*A simple formalization of alpha-equivalence*,
`arXiv:2507.10181v7`, LMCS 22(4:15), 2026).
-/

public section

namespace Papers.arxiv_2507_10181

/-! ### Fresh Variable Supply -/

/-- Typeclass providing a fresh variable generator `fresh : List V → V` avoiding any finite list
of variables (`LamConf.fresh` / `LamConf.fresh_prop`). -/
class FreshSupply (V : Type*) where
  /-- Generate a fresh variable not occurring in the given list. -/
  fresh : List V → V
  /-- `fresh xs` does not belong to `xs`. -/
  fresh_not_mem : ∀ xs : List V, fresh xs ∉ xs

/-- Typeclass providing an injective enumeration `var : ℕ → V` of fresh variable names together
with a partial inverse `toNat : V → Option ℕ`. -/
class VarSupply (V : Type*) where
  /-- Injection from natural numbers into variable names. -/
  var : ℕ → V
  /-- Partial inverse recovering the index of a generated variable, or `none` otherwise. -/
  toNat : V → Option ℕ
  /-- `var` is injective. -/
  var_inj : Function.Injective var
  /-- If `toNat v = some n`, then `v = var n`. -/
  toNat_var : ∀ v n, toNat v = some n → v = var n
  /-- If `toNat v = none`, then `v` is not in the range of `var`. -/
  toNat_none : ∀ v, toNat v = none → ∀ n, v ≠ var n

/-- Applying `VarSupply.toNat` to `VarSupply.var n` recovers `some n`. -/
@[simp] theorem toNat_var_self {V : Type*} [VarSupply V] (n : ℕ) :
    VarSupply.toNat (VarSupply.var n : V) = some n := by
  cases h : VarSupply.toNat (VarSupply.var n : V) with
  | none => exact absurd rfl (VarSupply.toNat_none (VarSupply.var n : V) h n)
  | some m => rw [VarSupply.var_inj (VarSupply.toNat_var (VarSupply.var n : V) m h)]

/-- Characterization of `VarSupply.toNat v = some n` as `v = VarSupply.var n`. -/
@[simp] theorem toNat_eq_some_iff {V : Type*} [VarSupply V] (v : V) (n : ℕ) :
    VarSupply.toNat v = some n ↔ v = VarSupply.var n :=
  ⟨VarSupply.toNat_var v n, fun h => h ▸ toNat_var_self n⟩

/-- Injectivity equivalence for `VarSupply.var`. -/
@[simp] theorem var_inj_iff {V : Type*} [VarSupply V] (x y : ℕ) :
    (VarSupply.var x : V) = VarSupply.var y ↔ x = y :=
  VarSupply.var_inj.eq_iff

/-- Canonical `VarSupply` instance on `ℕ` using the identity map. -/
scoped instance instVarSupplyNat : VarSupply ℕ where
  var := id
  toNat := some
  var_inj _ _ h := h
  toNat_var _ _ h := Option.some.inj h
  toNat_none _ h := absurd h (Option.some_ne_none _)

/-- Bijective base-2 encoding of a natural number as a list of `'0'` and `'1'` characters. -/
@[expose] protected def natToBits : ℕ → List Char
  | 0 => []
  | n + 1 => (if n % 2 = 0 then '0' else '1') :: Papers.arxiv_2507_10181.natToBits (n / 2)

/-- Partial inverse to `natToBits` decoding `'0'`/`'1'` character lists into `Option ℕ`. -/
@[expose] protected def bitsToNat : List Char → Option ℕ
  | [] => some 0
  | c :: cs =>
    if c = '0' then (Papers.arxiv_2507_10181.bitsToNat cs).map (fun k => 2 * k + 1)
    else if c = '1' then (Papers.arxiv_2507_10181.bitsToNat cs).map (fun k => 2 * k + 2)
    else none

/-- Partial inverse for string variable names prefixed by `'_'`. -/
@[expose] protected def charsToNat : List Char → Option ℕ
  | c :: cs => if c = '_' then Papers.arxiv_2507_10181.bitsToNat cs else none
  | [] => none

private lemma bitsToNat_natToBits (n : ℕ) :
    Papers.arxiv_2507_10181.bitsToNat (Papers.arxiv_2507_10181.natToBits n) = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [Papers.arxiv_2507_10181.natToBits, Papers.arxiv_2507_10181.bitsToNat]
    | succ m =>
      have hm : m / 2 < m + 1 := Nat.lt_succ_of_le (Nat.div_le_self m 2)
      rw [Papers.arxiv_2507_10181.natToBits]
      split_ifs with hmod
      · rw [Papers.arxiv_2507_10181.bitsToNat]
        simp only [ite_true, ih (m / 2) hm, Option.map_some]; congr 1; omega
      · rw [Papers.arxiv_2507_10181.bitsToNat]
        simp only [ih (m / 2) hm, Option.map_some]
        split_ifs with h01
        · exact absurd h01 (by decide)
        · congr 1; omega

private lemma natToBits_of_bitsToNat {cs : List Char} {n : ℕ}
    (h : Papers.arxiv_2507_10181.bitsToNat cs = some n) :
    Papers.arxiv_2507_10181.natToBits n = cs := by
  induction cs generalizing n with
  | nil =>
    simp only [Papers.arxiv_2507_10181.bitsToNat, Option.some.injEq] at h
    subst h; simp [Papers.arxiv_2507_10181.natToBits]
  | cons c rest ih =>
    simp only [Papers.arxiv_2507_10181.bitsToNat] at h
    split_ifs at h with hc0 hc1
    · subst hc0; rcases Option.map_eq_some_iff.mp h with ⟨k, hk, rfl⟩
      rw [Papers.arxiv_2507_10181.natToBits]
      simp [show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega, ih hk]
    · subst hc1; rcases Option.map_eq_some_iff.mp h with ⟨k, hk, rfl⟩
      have hsucc : 2 * k + 2 = (2 * k + 1) + 1 := rfl
      rw [hsucc, Papers.arxiv_2507_10181.natToBits]
      simp [show (2 * k + 1) / 2 = k by omega, ih hk]

/-- Concrete `VarSupply` instance on `String` encoding `n : ℕ` in bijective binary prefixed by
`'_'`. -/
scoped instance instVarSupplyString : VarSupply String where
  var n := String.ofList ('_' :: Papers.arxiv_2507_10181.natToBits n)
  toNat s := Papers.arxiv_2507_10181.charsToNat s.toList
  var_inj m n h := by
    have h1 : Papers.arxiv_2507_10181.natToBits m =
        Papers.arxiv_2507_10181.natToBits n := by simpa using congrArg String.toList h
    have h2 := congrArg Papers.arxiv_2507_10181.bitsToNat h1
    simp only [bitsToNat_natToBits, Option.some.injEq] at h2; exact h2
  toNat_var s n h := by
    cases hlist : s.toList with
    | nil => simp [Papers.arxiv_2507_10181.charsToNat, hlist] at h
    | cons c cs =>
      simp only [Papers.arxiv_2507_10181.charsToNat, hlist] at h
      split_ifs at h with hc
      · subst hc; have hbits := natToBits_of_bitsToNat h
        simpa [hbits] using congrArg String.ofList hlist
  toNat_none s h n hvn := by
    subst hvn; simp [Papers.arxiv_2507_10181.charsToNat, bitsToNat_natToBits] at h

/-- Construct a `VarSupply V` from any `[Denumerable V]` instance. -/
@[expose, instance_reducible] def VarSupply.ofDenumerable (V : Type*) [Denumerable V] :
    VarSupply V where
  var := Denumerable.ofNat V
  toNat v := some (Encodable.encode v)
  var_inj m n h := by simpa using congrArg Encodable.encode h
  toNat_var v n h := by rw [← Option.some.inj h, Denumerable.ofNat_encode]
  toNat_none _ h := absurd h (Option.some_ne_none _)

/-- Natural number index of a variable under `VarSupply.toNat`, defaulting to `0`. -/
@[expose] def varToOrZero {V : Type*} [VarSupply V] (v : V) : ℕ :=
  match VarSupply.toNat v with | none => 0 | some b => b

/-- Unfolding equation for `varToOrZero`. -/
theorem varToOrZero_def {V : Type*} [VarSupply V] (v : V) :
    varToOrZero v = match VarSupply.toNat v with | none => 0 | some b => b := rfl

/-- `varToOrZero` recovers `n` on `VarSupply.var n`. -/
@[simp] theorem varToOrZero_var {V : Type*} [VarSupply V] (n : ℕ) :
    varToOrZero (VarSupply.var n : V) = n := by simp [varToOrZero_def]

/-- Maximum variable index across a list of variables. -/
@[expose] def varListMaxVar {V : Type*} [VarSupply V] : List V → ℕ
  | [] => 0
  | v :: vs => max (varToOrZero v) (varListMaxVar vs)

/-- `varListMaxVar` on the empty list. -/
@[simp] theorem varListMaxVar_nil {V : Type*} [VarSupply V] :
    varListMaxVar ([] : List V) = 0 := rfl

/-- `varListMaxVar` on a cons list. -/
@[simp] theorem varListMaxVar_cons {V : Type*} [VarSupply V] (v : V) (vs : List V) :
    varListMaxVar (v :: vs) = max (varToOrZero v) (varListMaxVar vs) := rfl

private lemma var_ne_of_varToOrZero_lt {V : Type*} [VarSupply V] {v : V} {n : ℕ}
    (h : varToOrZero v < n) : v ≠ VarSupply.var n := by
  rw [varToOrZero_def] at h
  cases htn : VarSupply.toNat v with
  | none => exact VarSupply.toNat_none v htn n
  | some b =>
    simp only [htn] at h
    intro hvn
    have hb : b = n := by
      have := (toNat_eq_some_iff v n).mpr hvn
      rw [htn] at this
      exact Option.some.inj this
    omega

private lemma varToOrZero_le_varListMaxVar {V : Type*} [VarSupply V] {vs : List V} {v : V}
    (hv : v ∈ vs) : varToOrZero v ≤ varListMaxVar vs := by
  induction vs with
  | nil => simp at hv
  | cons v' vs' ih =>
    simp only [List.mem_cons] at hv
    simp only [varListMaxVar_cons]
    rcases hv with rfl | hv
    · exact le_max_left _ _
    · exact le_trans (ih hv) (le_max_right _ _)

/-- Any `[VarSupply V]` induces a computable `FreshSupply V` via `1 + varListMaxVar xs`. -/
scoped instance instFreshSupplyOfVarSupply {V : Type*} [VarSupply V] :
    FreshSupply V where
  fresh xs := VarSupply.var (1 + varListMaxVar xs)
  fresh_not_mem xs hmem := by
    exact var_ne_of_varToOrZero_lt
      (lt_of_le_of_lt (varToOrZero_le_varListMaxVar hmem) (by omega)) rfl

/-! ### Untyped Lambda Terms -/

/-- Untyped $\lambda$-terms parameterized over a variable type `V`. -/
inductive Lam (V : Type*) where
  | var : V → Lam V              -- variable occurrence `x`
  | app : Lam V → Lam V → Lam V  -- function application `f t`
  | abs : V → Lam V → Lam V      -- $\lambda$-abstraction `λx. t`
  deriving DecidableEq

section
variable {V : Type*}

/-- `Lam V` is nontrivial whenever `V` is nonempty. -/
scoped instance instNontrivialLam [Nonempty V] : Nontrivial (Lam V) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨⟨.var v, .abs v (.var v), fun h => by cases h⟩⟩

namespace Lam
/-- Map a function `f : V → W` over all variable names (free and bound) in a $\lambda$-term. -/
@[expose] def map {W : Type*} (f : V → W) : Lam V → Lam W
  | .var v => .var (f v)
  | .app t u => .app (t.map f) (u.map f)
  | .abs x t => .abs (f x) (t.map f)
/-- Mapping over a variable term applies `f` to the variable. -/
@[simp] theorem map_var {W : Type*} (f : V → W) (v : V) : (Lam.var v).map f = .var (f v) := rfl
/-- Mapping over an application distributes over both subterms. -/
@[simp] theorem map_app {W : Type*} (f : V → W) (t u : Lam V) :
    (Lam.app t u).map f = .app (t.map f) (u.map f) := rfl
/-- Mapping over an abstraction applies `f` to the binder and the body. -/
@[simp] theorem map_abs {W : Type*} (f : V → W) (x : V) (t : Lam V) :
    (Lam.abs x t).map f = .abs (f x) (t.map f) := rfl
end Lam

/-- List difference `xs -- ys`, retaining elements of `xs` not occurring in `ys`. -/
@[expose] def listDiff [DecidableEq V] (xs ys : List V) : List V :=
  xs.filter (fun y => decide (y ∉ ys))

/-- List difference with the empty list leaves `xs` unchanged. -/
@[simp] theorem listDiff_nil [DecidableEq V] (xs : List V) : listDiff xs [] = xs := by
  simp [listDiff]

/-- List difference distributes over `++` on the left. -/
@[simp] theorem listDiff_append [DecidableEq V] (xs₁ xs₂ ys : List V) :
    listDiff (xs₁ ++ xs₂) ys = listDiff xs₁ ys ++ listDiff xs₂ ys := by
  simp [listDiff, List.filter_append]

/-- List difference with a snoc-extended exclusion list `ys ++ [a]`. -/
theorem listDiff_snoc [DecidableEq V] (xs ys : List V) (a : V) :
    listDiff xs (ys ++ [a]) = listDiff (listDiff xs ys) [a] := by
  simp only [listDiff, List.filter_filter, List.mem_append, List.mem_singleton, not_or]
  congr 1; ext y; simp [Bool.and_comm]

/-- List of free variable occurrences in a $\lambda$-term. -/
@[expose] def fv [DecidableEq V] : Lam V → List V
  | .var v => [v]
  | .app f u => fv f ++ fv u
  | .abs x u => (fv u).filter (fun y => decide (x ≠ y))
/-- Free variables of a variable term. -/
@[simp] theorem fv_var [DecidableEq V] (v : V) : fv (Lam.var v) = [v] := rfl
/-- Free variables of an application. -/
@[simp] theorem fv_app [DecidableEq V] (f u : Lam V) : fv (Lam.app f u) = fv f ++ fv u := rfl
/-- Free variables of an abstraction. -/
@[simp] theorem fv_abs [DecidableEq V] (x : V) (u : Lam V) :
    fv (Lam.abs x u) = (fv u).filter (fun y => decide (x ≠ y)) := rfl

/-- List of all variable occurrences (both free and bound) in a $\lambda$-term. -/
@[expose] def vars : Lam V → List V
  | .var v => [v]
  | .app f u => vars f ++ vars u
  | .abs x u => vars u ++ [x]
/-- Occurring variables of a variable term. -/
@[simp] theorem vars_var (v : V) : vars (Lam.var v) = [v] := rfl
/-- Occurring variables of an application. -/
@[simp] theorem vars_app (f u : Lam V) : vars (Lam.app f u) = vars f ++ vars u := rfl
/-- Occurring variables of an abstraction. -/
@[simp] theorem vars_abs (x : V) (u : Lam V) : vars (Lam.abs x u) = vars u ++ [x] := rfl

/-- Syntactic height (depth) of a $\lambda$-term, always at least `1`. -/
@[expose] def height : Lam V → ℕ
  | .var _ => 1
  | .app f u => 1 + max (height f) (height u)
  | .abs _ u => 1 + height u
/-- Height of a variable term is `1`. -/
@[simp] theorem height_var (v : V) : height (Lam.var v) = 1 := rfl
/-- Height of an application is `1 + max (height f) (height u)`. -/
@[simp] theorem height_app (f u : Lam V) :
    height (Lam.app f u) = 1 + max (height f) (height u) := rfl
/-- Height of an abstraction is `1 + height u`. -/
@[simp] theorem height_abs (x : V) (u : Lam V) : height (Lam.abs x u) = 1 + height u := rfl

/-! ### Inductive Alpha-Equivalence -/

/-- Context-indexed $\alpha$-equivalence for variables: `VarAlpha s l x y` means `x` under binder
context `s` is $\alpha$-equivalent to `y` under binder context `l` (outermost to innermost). -/
inductive VarAlpha : List V → List V → V → V → Prop where
  | global (x : V) : VarAlpha [] [] x x
  | here (s l : List V) (x y : V) : VarAlpha (s ++ [x]) (l ++ [y]) x y
  | there (s l : List V) (x y a b : V) :
      x ≠ a → y ≠ b → VarAlpha s l x y → VarAlpha (s ++ [a]) (l ++ [b]) x y

/-- Context-indexed $\alpha$-equivalence for untyped $\lambda$-terms: `Alpha s l t u` holds when
`t` under binder context `s` is $\alpha$-equivalent to `u` under binder context `l`. -/
inductive Alpha : List V → List V → Lam V → Lam V → Prop where
  | var (s l : List V) (x y : V) : VarAlpha s l x y → Alpha s l (.var x) (.var y)
  | app (s l : List V) (f g t u : Lam V) :
      Alpha s l f g → Alpha s l t u → Alpha s l (.app f t) (.app g u)
  | abs (s l : List V) (x y : V) (t u : Lam V) :
      Alpha (s ++ [x]) (l ++ [y]) t u → Alpha s l (.abs x t) (.abs y u)

/-! ### Substitution -/

/-- Non-capture-avoiding (simple) substitution `ssubst t x u`, replacing free occurrences of `x`
in `t` by `u` without renaming bound variables. -/
@[expose] def ssubst [DecidableEq V] : Lam V → V → Lam V → Lam V
  | .var v, x, u => if v = x then u else .var v
  | .app f v, x, u => .app (ssubst f x u) (ssubst v x u)
  | .abs y v, x, u => if y = x then .abs y v else .abs y (ssubst v x u)
/-- Simple substitution on a variable term. -/
@[simp] theorem ssubst_var [DecidableEq V] (v x : V) (u : Lam V) :
    ssubst (.var v) x u = if v = x then u else .var v := rfl
/-- Simple substitution distributes over application. -/
@[simp] theorem ssubst_app [DecidableEq V] (f v : Lam V) (x : V) (u : Lam V) :
    ssubst (.app f v) x u = .app (ssubst f x u) (ssubst v x u) := rfl
/-- Simple substitution on an abstraction. -/
@[simp] theorem ssubst_abs [DecidableEq V] (y : V) (v : Lam V) (x : V) (u : Lam V) :
    ssubst (.abs y v) x u = if y = x then .abs y v else .abs y (ssubst v x u) := rfl

/-- Simple substitution by a variable `.var z` preserves syntactic term height. -/
@[simp] theorem ssubst_height [DecidableEq V] (t : Lam V) (x z : V) :
    height (ssubst t x (.var z)) = height t := by
  induction t with
  | var v => by_cases h : v = x <;> simp [h]
  | app f u ihf ihu => simp [ihf, ihu]
  | abs y u ih => by_cases h : y = x <;> simp [h, ih]

/-- Relational capture-avoiding substitution specification `Subst x u t v` (`t[x → u] ~ v`),
explicitly leaving capturing abstractions undefined so that substitution is partial on raw
unrenamed syntax. -/
inductive Subst [DecidableEq V] : V → Lam V → Lam V → Lam V → Prop where
  | varEq {y : V} {u : Lam V} : Subst y u (.var y) u
  | varNeq {y : V} {u : Lam V} (x : V) : x ≠ y → Subst y u (.var x) (.var x)
  | app {y : V} {u : Lam V} (f f' t t' : Lam V) :
      Subst y u f f' → Subst y u t t' → Subst y u (.app f t) (.app f' t')
  | absEq {y : V} {u : Lam V} (t : Lam V) : Subst y u (.abs y t) (.abs y t)
  | absNF {y : V} {u : Lam V} (x : V) (t t' : Lam V) :
      x ≠ y → x ∉ fv u → Subst y u t t' → Subst y u (.abs x t) (.abs x t')

/-- Well-founded executable capture-avoiding substitution `subst t x u`, renaming capturing
binders via `FreshSupply.fresh` and `ssubst` while decreasing syntactic `height t`. -/
@[expose] def subst [DecidableEq V] [FreshSupply V] (t : Lam V) (x : V) (u : Lam V) : Lam V :=
  match t with
  | .var v => if v = x then u else .var v
  | .app f t' => .app (subst f x u) (subst t' x u)
  | .abs y t' =>
    if y = x then .abs y t'
    else if y ∈ fv u then
      let z := FreshSupply.fresh (vars t' ++ fv u ++ [y, x])
      .abs z (subst (ssubst t' y (.var z)) x u)
    else .abs y (subst t' x u)
termination_by height t
decreasing_by
  all_goals simp [height, ssubst_height]
  all_goals omega

/-- Unfolding equation for `subst` on a variable term. -/
@[simp] theorem subst_var [DecidableEq V] [FreshSupply V] (v x : V) (u : Lam V) :
    subst (.var v) x u = if v = x then u else .var v := by
  rw [subst]

/-- Unfolding equation for `subst` on an application term. -/
@[simp] theorem subst_app [DecidableEq V] [FreshSupply V] (f t : Lam V) (x : V) (u : Lam V) :
    subst (.app f t) x u = .app (subst f x u) (subst t x u) := by
  rw [subst]

/-- Unfolding equation for `subst` on an abstraction term. -/
@[simp] theorem subst_abs [DecidableEq V] [FreshSupply V] (y : V) (t : Lam V) (x : V) (u : Lam V) :
    subst (.abs y t) x u =
      if y = x then .abs y t
      else if y ∈ fv u then
        let z := FreshSupply.fresh (vars t ++ fv u ++ [y, x])
        .abs z (subst (ssubst t y (.var z)) x u)
      else .abs y (subst t x u) := by
  conv_lhs => rw [subst]

/-! ### Decision Procedures for Alpha-Equivalence -/

/-- Auxiliary decision procedure for variable $\alpha$-equivalence on reversed binder contexts. -/
@[expose] def decVarAlphaRev [DecidableEq V] : List V → List V → V → V → Bool
  | [], [], x, y => decide (x = y)
  | x' :: xs', y' :: ys', x, y =>
    if x = x' then decide (y = y')
    else if y = y' then false
    else decVarAlphaRev xs' ys' x y
  | _, _, _, _ => false
/-- Empty reversed contexts decide variable $\alpha$-equivalence by equality. -/
@[simp] theorem decVarAlphaRev_nil_nil [DecidableEq V] (x y : V) :
    decVarAlphaRev [] [] x y = decide (x = y) := rfl
/-- Empty left reversed context and non-empty right reversed context are not $\alpha$-equivalent. -/
@[simp] theorem decVarAlphaRev_nil_cons [DecidableEq V] (y' : V) (ys : List V) (x y : V) :
    decVarAlphaRev [] (y' :: ys) x y = false := rfl
/-- Non-empty left reversed context and empty right reversed context are not $\alpha$-equivalent. -/
@[simp] theorem decVarAlphaRev_cons_nil [DecidableEq V] (x' : V) (xs : List V) (x y : V) :
    decVarAlphaRev (x' :: xs) [] x y = false := rfl
/-- Cons step for `decVarAlphaRev` comparing innermost binders `x'` and `y'`. -/
@[simp] theorem decVarAlphaRev_cons_cons [DecidableEq V] (x' y' : V) (xs ys : List V) (x y : V) :
    decVarAlphaRev (x' :: xs) (y' :: ys) x y =
      if x = x' then decide (y = y')
      else if y = y' then false
      else decVarAlphaRev xs ys x y := rfl

/-- Computable decision procedure for context-indexed variable $\alpha$-equivalence `VarAlpha`. -/
@[expose] def decVarAlpha [DecidableEq V] (xs ys : List V) (x y : V) : Bool :=
  decVarAlphaRev xs.reverse ys.reverse x y
/-- Unfolding characterization of `decVarAlpha` in terms of `decVarAlphaRev`. -/
theorem decVarAlpha_def [DecidableEq V] (xs ys : List V) (x y : V) :
    decVarAlpha xs ys x y = decVarAlphaRev xs.reverse ys.reverse x y := rfl

/-- Computable decision procedure for context-indexed $\alpha$-equivalence `Alpha xs ys t u` of
untyped $\lambda$-terms. -/
@[expose] def decAlpha [DecidableEq V] (xs ys : List V) : Lam V → Lam V → Bool
  | .var x, .var y => decVarAlpha xs ys x y
  | .app f1 t1, .app f2 t2 => decAlpha xs ys f1 f2 && decAlpha xs ys t1 t2
  | .abs a t1, .abs b t2 => decAlpha (xs ++ [a]) (ys ++ [b]) t1 t2
  | _, _ => false
/-- Variable-variable equation for `decAlpha`. -/
@[simp] theorem decAlpha_var_var [DecidableEq V] (xs ys : List V) (x y : V) :
    decAlpha xs ys (.var x) (.var y) = decVarAlpha xs ys x y := rfl
/-- Variable-application mismatch equation for `decAlpha`. -/
@[simp] theorem decAlpha_var_app [DecidableEq V] (xs ys : List V) (x : V) (f2 t2 : Lam V) :
    decAlpha xs ys (.var x) (.app f2 t2) = false := rfl
/-- Variable-abstraction mismatch equation for `decAlpha`. -/
@[simp] theorem decAlpha_var_abs [DecidableEq V] (xs ys : List V) (x b : V) (t2 : Lam V) :
    decAlpha xs ys (.var x) (.abs b t2) = false := rfl
/-- Application-variable mismatch equation for `decAlpha`. -/
@[simp] theorem decAlpha_app_var [DecidableEq V] (xs ys : List V) (f1 t1 : Lam V) (y : V) :
    decAlpha xs ys (.app f1 t1) (.var y) = false := rfl
/-- Application-application equation for `decAlpha`. -/
@[simp] theorem decAlpha_app_app [DecidableEq V] (xs ys : List V) (f1 t1 f2 t2 : Lam V) :
    decAlpha xs ys (.app f1 t1) (.app f2 t2) = (decAlpha xs ys f1 f2 && decAlpha xs ys t1 t2) := rfl
/-- Application-abstraction mismatch equation for `decAlpha`. -/
@[simp] theorem decAlpha_app_abs [DecidableEq V] (xs ys : List V) (f1 t1 : Lam V) (b : V)
    (t2 : Lam V) : decAlpha xs ys (.app f1 t1) (.abs b t2) = false := rfl
/-- Abstraction-variable mismatch equation for `decAlpha`. -/
@[simp] theorem decAlpha_abs_var [DecidableEq V] (xs ys : List V) (a : V) (t1 : Lam V) (y : V) :
    decAlpha xs ys (.abs a t1) (.var y) = false := rfl
/-- Abstraction-application mismatch equation for `decAlpha`. -/
@[simp] theorem decAlpha_abs_app [DecidableEq V] (xs ys : List V) (a : V) (t1 : Lam V)
    (f2 t2 : Lam V) : decAlpha xs ys (.abs a t1) (.app f2 t2) = false := rfl
/-- Abstraction-abstraction equation for `decAlpha`. -/
@[simp] theorem decAlpha_abs_abs [DecidableEq V] (xs ys : List V) (a : V) (t1 : Lam V) (b : V)
    (t2 : Lam V) :
    decAlpha xs ys (.abs a t1) (.abs b t2) = decAlpha (xs ++ [a]) (ys ++ [b]) t1 t2 := rfl

/-! ### Barendregt's Variable Convention -/

/-- Barendregt's Variable Convention predicate: `BVC xs t` holds when no variable in `xs` is used
as the bound variable of any $\lambda$-abstraction inside `t`. -/
inductive BVC (xs : List V) : Lam V → Prop where
  | var (v : V) : BVC xs (.var v)
  | app (f t : Lam V) : BVC xs f → BVC xs t → BVC xs (.app f t)
  | abs (v : V) (t : Lam V) : v ∉ xs → BVC xs t → BVC xs (.abs v t)

/-- Well-founded binder-refreshing procedure `vcRefresh t xs`, renaming any abstraction binder
occurring in `xs` to a fresh variable using `FreshSupply.fresh` and `ssubst`. -/
@[expose] def vcRefresh [DecidableEq V] [FreshSupply V] (t : Lam V) (xs : List V) : Lam V :=
  match t with
  | .var x => .var x
  | .app f u => .app (vcRefresh f xs) (vcRefresh u xs)
  | .abs y u =>
    if y ∈ xs then
      let y' := FreshSupply.fresh ((vars u ++ xs) ++ [y])
      .abs y' (vcRefresh (ssubst u y (.var y')) xs)
    else .abs y (vcRefresh u xs)
termination_by height t
decreasing_by
  all_goals simp [height, ssubst_height]
  all_goals omega

/-- Unfolding equation for `vcRefresh` on a variable term. -/
@[simp] theorem vcRefresh_var [DecidableEq V] [FreshSupply V] (x : V) (xs : List V) :
    vcRefresh (.var x) xs = .var x := by
  rw [vcRefresh]

/-- Unfolding equation for `vcRefresh` on an application term. -/
@[simp] theorem vcRefresh_app [DecidableEq V] [FreshSupply V] (f u : Lam V) (xs : List V) :
    vcRefresh (.app f u) xs = .app (vcRefresh f xs) (vcRefresh u xs) := by
  rw [vcRefresh]

/-- Unfolding equation for `vcRefresh` on an abstraction term. -/
@[simp] theorem vcRefresh_abs [DecidableEq V] [FreshSupply V] (y : V) (u : Lam V) (xs : List V) :
    vcRefresh (.abs y u) xs =
      if y ∈ xs then
        let y' := FreshSupply.fresh ((vars u ++ xs) ++ [y])
        .abs y' (vcRefresh (ssubst u y (.var y')) xs)
      else .abs y (vcRefresh u xs) := by
  conv_lhs => rw [vcRefresh]

end

end Papers.arxiv_2507_10181
