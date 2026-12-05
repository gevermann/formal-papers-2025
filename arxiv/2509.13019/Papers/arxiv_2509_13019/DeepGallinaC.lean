module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fort, David Nowak, Vlad Rusu,
   "Pleasant Imperative Program Proofs with GallinaC", arXiv:2509.13019,
   https://arxiv.org/abs/2509.13019, DOI: https://doi.org/10.4204/EPTCS.427.2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13019.ListReverse

/-!
# Deep GallinaC AST, Denotational Semantics, and Reification Verification

Formalization of Section 3 (`fig:exprcmd`, `main.tex:250-289`) and Section 5.1 (`fig:shallowdeep`,
`main.tex:513-585`) of Frédéric Fort, David Nowak, and Vlad Rusu, *Pleasant Imperative Program
Proofs with GallinaC* (`arXiv:2509.13019`, DOI `10.4204/EPTCS.427.2`).

## Main definitions

- `Expr`, `Cmd`: deeply embedded GallinaC expression and command ASTs covering all constructs in
  `fig:exprcmd` and `fig:shallowdeep/deep`.
- `TempEnv`: immutable `do`-bound temporary variable environment (distinct from mutable store
  `var` variables, `main.tex:311-316`).
- `evalExpr`, `evalExprs`, `denoteCmd`: pure expression evaluation and denotational semantics
  mapping deep GallinaC back to shallow `Program State Val`.
- `FunTable`, `FunSem`, `denoteFunTable`: Kleene least fixed-point denotation of deep function
  tables supporting recursive function calls.
- `derefNextDeep`, `derefNextShallow`, `reverseDeep`, `reverseShallow`: deep and shallow versions
  of the running examples from `fig:programs` and `fig:shallowdeep`.

## Main results

- `ωScottContinuous_whileProg`, `ωScottContinuous_denoteCmd`, `denoteFunTable_eq_unfold`:
  continuity of `denoteCmd` and Kleene fixed-point characterization of recursive function tables.
- `derefNext_denote_eq` (`fig:shallowdeep/denote` `Lemma reverse_eq`, `main.tex:559-563`):
  `denoteCmd fenv TempEnv.empty derefNextDeep = derefNextShallow` proved directly by `rfl`.
- `reverseDeep_denote_eq`, `reverseDeep_eq_map_reverse`, `reverseDeep_hoare`,
  `reverseDeep_terminates`: reflexivity denotation and separation-logic correctness of
  `reverseDeep`.
-/

public section

namespace Papers.arxiv_2509_13019

open OmegaCompletePartialOrder

/-- Deeply embedded GallinaC expressions (`fig:exprcmd/expr`, `fig:shallowdeep/deep`,
`main.tex:254-261, 548-551`). -/
public inductive Expr where
  /-- Immutable temporary variable reference (`e_fvar`). -/
  | fvar (x : String)
  /-- Unit literal `tt`. -/
  | unit
  /-- Boolean literal `true | false`. -/
  | bool (b : Bool)
  /-- Boolean negation `! e`. -/
  | not (e : Expr)
  /-- Unsigned integer literal (`e_nat n`, 64-bit unsigned semantics). -/
  | nat (n : ℕ)
  /-- Null pointer sentinel `NULL`. -/
  | null
  /-- Fixed-width unsigned integer addition `e₁ + e₂`. -/
  | add (e₁ e₂ : Expr)
  /-- Value equality test `e₁ = e₂`. -/
  | eq (e₁ e₂ : Expr)
  /-- Provenance-preserving forward pointer shift (`e_ptr_shift_fw`). -/
  | ptrShiftFw (e₁ e₂ : Expr)
  deriving DecidableEq, Repr

/-- Deeply embedded GallinaC commands (`fig:exprcmd/cmd`, `fig:shallowdeep/deep`,
`main.tex:268-282, 543-551`). -/
public inductive Cmd where
  /-- Return pure expression (`c_ret e`). -/
  | ret (e : Expr)
  /-- Monadic bind into an immutable temporary (`c_bind x c₁ c₂`). -/
  | bind (x : String) (c₁ c₂ : Cmd)
  /-- Discarding sequential composition (`c₁ ;; c₂`). -/
  | seq (c₁ c₂ : Cmd)
  /-- Function call (`id (e₁, ..., eₖ)`). -/
  | call (f : String) (args : List Expr)
  /-- Conditional command (`if e then c₁ else c₂`). -/
  | ite (e : Expr) (c₁ c₂ : Cmd)
  /-- Unbounded `while` loop (`while cond {{ body }}`) with a command condition. -/
  | whileLoop (cond body : Cmd)
  /-- Scoped mutable store variable declaration (`var v <- init; body`). -/
  | var (v : String) (init body : Cmd)
  /-- Read mutable store variable (`c_read_var v`). -/
  | readVar (v : String)
  /-- Write mutable store variable (`c_write_var v e`). -/
  | writeVar (v : String) (e : Expr)
  /-- Allocate `n` initialized heap words with fresh provenance (`alloc n e`). -/
  | alloc (n : ℕ) (e : Expr)
  /-- Read heap cell at pointer expression (`c_read_ptr e`). -/
  | readPtr (e : Expr)
  /-- Write heap cell at pointer expression (`write_ptr e₁ e₂`). -/
  | writePtr (e₁ e₂ : Expr)
  /-- Free allocated heap block (`free e`). -/
  | free (e : Expr)
  deriving DecidableEq, Repr

/-- Immutable environment for `do`-bound temporary variables (`main.tex:311-316`). -/
public abbrev TempEnv := String → Option Val

namespace TempEnv

/-- Empty temporary environment. -/
@[expose]
public def empty : TempEnv := fun _ ↦ none

/-- Extend a temporary environment with binding `x ↦ v`. -/
@[expose]
public def insert (env : TempEnv) (x : String) (v : Val) : TempEnv :=
  fun y ↦ if y == x then some v else env y

/-- Build a callee temporary environment from formal parameter names and argument values. Fails
(`none`) on arity mismatch. -/
@[expose]
public def ofParams : List String → List Val → Option TempEnv
  | [], [] => some empty
  | x :: xs, v :: vs => (ofParams xs vs).map (fun env ↦ env.insert x v)
  | _, _ => none

/-- Pointwise characterization of `TempEnv.insert`. -/
theorem insert_eq (env : TempEnv) (x y : String) (v : Val) :
    env.insert x v y = if y == x then some v else env y := rfl

/-- Looking up the newly inserted temporary returns its bound value. -/
@[simp]
theorem insert_same (env : TempEnv) (x : String) (v : Val) :
    env.insert x v x = some v := by
  simp [insert]

/-- Looking up a distinct temporary is unaffected by `insert`. -/
@[simp]
theorem insert_ne (env : TempEnv) {x y : String} (h : y ≠ x) (v : Val) :
    env.insert x v y = env y := by
  simp [insert, h]

/-- Building a temporary environment from empty parameter and argument lists yields `empty`. -/
@[simp]
theorem ofParams_nil_nil : ofParams [] [] = some empty := rfl

/-- Mismatched empty parameter list with nonempty arguments fails. -/
@[simp]
theorem ofParams_nil_cons (v : Val) (vs : List Val) : ofParams [] (v :: vs) = none := rfl

/-- Mismatched nonempty parameter list with empty arguments fails. -/
@[simp]
theorem ofParams_cons_nil (x : String) (xs : List String) : ofParams (x :: xs) [] = none := rfl

/-- Recursive step of `TempEnv.ofParams`. -/
@[simp]
theorem ofParams_cons_cons (x : String) (xs : List String) (v : Val) (vs : List Val) :
    ofParams (x :: xs) (v :: vs) = (ofParams xs vs).map (fun env ↦ env.insert x v) := rfl

end TempEnv

/-- Pure evaluation of a GallinaC expression in temporary environment `env` (`main.tex:297-301`).
Returns `none` on unbound temporaries or type mismatches. -/
@[expose]
public def evalExpr (env : TempEnv) : Expr → Option Val
  | .fvar x => env x
  | .unit => some .unit
  | .bool b => some (.bool b)
  | .not e =>
    match evalExpr env e with
    | some (.bool b) => some (.bool (!b))
    | _ => none
  | .nat n => some (.uint (BitVec.ofNat 64 n))
  | .null => some (.ptr .null)
  | .add e₁ e₂ =>
    match evalExpr env e₁, evalExpr env e₂ with
    | some (.uint a), some (.uint b) => some (.uint (a + b))
    | _, _ => none
  | .eq e₁ e₂ =>
    match evalExpr env e₁, evalExpr env e₂ with
    | some v₁, some v₂ => some (.bool (decide (v₁ = v₂)))
    | _, _ => none
  | .ptrShiftFw e₁ e₂ =>
    match evalExpr env e₁, evalExpr env e₂ with
    | some (.ptr p), some (.uint k) => (ptrShiftFw p k.toNat).map Val.ptr
    | _, _ => none

/-- Evaluating a temporary variable reference `Expr.fvar x`. -/
@[simp] theorem evalExpr_fvar (env : TempEnv) (x : String) :
    evalExpr env (.fvar x) = env x := rfl
/-- Evaluating the unit literal `Expr.unit`. -/
@[simp] theorem evalExpr_unit (env : TempEnv) :
    evalExpr env .unit = some .unit := rfl
/-- Evaluating a boolean literal `Expr.bool b`. -/
@[simp] theorem evalExpr_bool (env : TempEnv) (b : Bool) :
    evalExpr env (.bool b) = some (.bool b) := rfl
/-- Evaluating boolean negation `Expr.not e`. -/
@[simp] theorem evalExpr_not (env : TempEnv) (e : Expr) :
    evalExpr env (.not e) =
      match evalExpr env e with
      | some (.bool b) => some (.bool (!b))
      | _ => none := rfl
/-- Evaluating an unsigned 64-bit integer literal `Expr.nat n`. -/
@[simp] theorem evalExpr_nat (env : TempEnv) (n : ℕ) :
    evalExpr env (.nat n) = some (.uint (BitVec.ofNat 64 n)) := rfl
/-- Evaluating the null pointer literal `Expr.null`. -/
@[simp] theorem evalExpr_null (env : TempEnv) :
    evalExpr env .null = some (.ptr .null) := rfl
/-- Evaluating unsigned 64-bit addition `Expr.add e₁ e₂`. -/
@[simp] theorem evalExpr_add (env : TempEnv) (e₁ e₂ : Expr) :
    evalExpr env (.add e₁ e₂) =
      match evalExpr env e₁, evalExpr env e₂ with
      | some (.uint a), some (.uint b) => some (.uint (a + b))
      | _, _ => none := rfl
/-- Evaluating value equality `Expr.eq e₁ e₂`. -/
@[simp] theorem evalExpr_eq (env : TempEnv) (e₁ e₂ : Expr) :
    evalExpr env (.eq e₁ e₂) =
      match evalExpr env e₁, evalExpr env e₂ with
      | some v₁, some v₂ => some (.bool (decide (v₁ = v₂)))
      | _, _ => none := rfl
/-- Evaluating forward pointer shift `Expr.ptrShiftFw e₁ e₂`. -/
@[simp] theorem evalExpr_ptrShiftFw (env : TempEnv) (e₁ e₂ : Expr) :
    evalExpr env (.ptrShiftFw e₁ e₂) =
      match evalExpr env e₁, evalExpr env e₂ with
      | some (.ptr p), some (.uint k) => (ptrShiftFw p k.toNat).map Val.ptr
      | _, _ => none := rfl

/-- Evaluate a list of argument expressions left-to-right. -/
@[expose]
public def evalExprs (env : TempEnv) : List Expr → Option (List Val)
  | [] => some []
  | e :: es =>
    match evalExpr env e, evalExprs env es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Evaluating an empty argument list yields `some []`. -/
@[simp] theorem evalExprs_nil (env : TempEnv) : evalExprs env [] = some [] := rfl

/-- Evaluating a nonempty argument list evaluates head and tail. -/
@[simp] theorem evalExprs_cons (env : TempEnv) (e : Expr) (es : List Expr) :
    evalExprs env (e :: es) =
      match evalExpr env e, evalExprs env es with
      | some v, some vs => some (v :: vs)
      | _, _ => none := rfl

/-- Lift pure expression evaluation into `Program State Val`, turning expression errors into
`fail`. -/
@[expose]
public def evalExprProg (env : TempEnv) (e : Expr) : Program State Val :=
  match evalExpr env e with
  | none => fail
  | some v => ret v

/-- Characterization of `evalExprProg`. -/
theorem evalExprProg_eq (env : TempEnv) (e : Expr) :
    evalExprProg env e =
      match evalExpr env e with
      | none => fail
      | some v => ret v := rfl

/-- Semantic interpretation of named functions (`f ↦ args ↦ Program State Val`). -/
public abbrev FunSem := String → List Val → Program State Val

/-- Deep function table mapping function names to `(formalParams, body)`. -/
public abbrev FunTable := String → Option (List String × Cmd)

/-- Empty function semantics where every call fails. -/
@[expose]
public def emptyFunSem : FunSem := fun _ _ ↦ fail

/-- Bottom function semantics where every call diverges (`loop`), used to start Kleene iteration
for recursive function tables. -/
@[expose]
public def botFunSem : FunSem := fun _ _ ↦ loop

/-- Empty deep function table. -/
@[expose]
public def emptyFunTable : FunTable := fun _ ↦ none

/-- Denotational semantics `denoteCmd` mapping deep GallinaC commands back to shallow
`Program State Val` (`fig:shallowdeep/denote`, `main.tex:559-585`). -/
@[expose]
public noncomputable def denoteCmd (fenv : FunSem) (env : TempEnv) : Cmd → Program State Val
  | .ret e => evalExprProg env e
  | .bind x c₁ c₂ => bind (denoteCmd fenv env c₁) fun v ↦ denoteCmd fenv (env.insert x v) c₂
  | .seq c₁ c₂ => seq (denoteCmd fenv env c₁) (denoteCmd fenv env c₂)
  | .call f args =>
    match evalExprs env args with
    | none => fail
    | some vs => fenv f vs
  | .ite e c₁ c₂ =>
    match evalExpr env e with
    | some (.bool true) => denoteCmd fenv env c₁
    | some (.bool false) => denoteCmd fenv env c₂
    | _ => fail
  | .whileLoop cond body =>
    seq
      (whileProg
        (bind (denoteCmd fenv env cond) expectBool)
        (bind (denoteCmd fenv env body) expectUnit))
      (ret .unit)
  | .var v init body => varBind v (denoteCmd fenv env init) (denoteCmd fenv env body)
  | .readVar v => readVar v
  | .writeVar v e =>
    match evalExpr env e with
    | none => fail
    | some val => seq (writeVar v val) (ret .unit)
  | .alloc n e =>
    match evalExpr env e with
    | none => fail
    | some val => bind (alloc n val) fun p ↦ ret (.ptr p)
  | .readPtr e =>
    match evalExpr env e with
    | some (.ptr p) => readPtr p
    | _ => fail
  | .writePtr e₁ e₂ =>
    match evalExpr env e₁, evalExpr env e₂ with
    | some (.ptr p), some val => seq (writePtr p val) (ret .unit)
    | _, _ => fail
  | .free e =>
    match evalExpr env e with
    | some (.ptr p) => seq (free p) (ret .unit)
    | _ => fail

/-- Denotation equation for `Cmd.ret`. -/
@[simp] theorem denoteCmd_ret (fenv : FunSem) (env : TempEnv) (e : Expr) :
    denoteCmd fenv env (.ret e) = evalExprProg env e := rfl
/-- Denotation equation for `Cmd.bind`. -/
@[simp] theorem denoteCmd_bind (fenv : FunSem) (env : TempEnv) (x : String) (c₁ c₂ : Cmd) :
    denoteCmd fenv env (.bind x c₁ c₂) =
      bind (denoteCmd fenv env c₁) (fun v ↦ denoteCmd fenv (env.insert x v) c₂) := rfl
/-- Denotation equation for `Cmd.seq`. -/
@[simp] theorem denoteCmd_seq (fenv : FunSem) (env : TempEnv) (c₁ c₂ : Cmd) :
    denoteCmd fenv env (.seq c₁ c₂) = seq (denoteCmd fenv env c₁) (denoteCmd fenv env c₂) := rfl
/-- Denotation equation for `Cmd.call`. -/
@[simp] theorem denoteCmd_call (fenv : FunSem) (env : TempEnv) (f : String) (args : List Expr) :
    denoteCmd fenv env (.call f args) =
      match evalExprs env args with
      | none => fail
      | some vs => fenv f vs := rfl
/-- Denotation equation for `Cmd.ite`. -/
@[simp] theorem denoteCmd_ite (fenv : FunSem) (env : TempEnv) (e : Expr) (c₁ c₂ : Cmd) :
    denoteCmd fenv env (.ite e c₁ c₂) =
      match evalExpr env e with
      | some (.bool true) => denoteCmd fenv env c₁
      | some (.bool false) => denoteCmd fenv env c₂
      | _ => fail := rfl
/-- Denotation equation for `Cmd.whileLoop`. -/
@[simp] theorem denoteCmd_whileLoop (fenv : FunSem) (env : TempEnv) (cond body : Cmd) :
    denoteCmd fenv env (.whileLoop cond body) =
      seq
        (whileProg
          (bind (denoteCmd fenv env cond) expectBool)
          (bind (denoteCmd fenv env body) expectUnit))
        (ret .unit) := rfl
/-- Denotation equation for `Cmd.var`. -/
@[simp] theorem denoteCmd_var (fenv : FunSem) (env : TempEnv) (v : String) (init body : Cmd) :
    denoteCmd fenv env (.var v init body) =
      varBind v (denoteCmd fenv env init) (denoteCmd fenv env body) := rfl
/-- Denotation equation for `Cmd.readVar`. -/
@[simp] theorem denoteCmd_readVar (fenv : FunSem) (env : TempEnv) (v : String) :
    denoteCmd fenv env (.readVar v) = readVar v := rfl
/-- Denotation equation for `Cmd.writeVar`. -/
@[simp] theorem denoteCmd_writeVar (fenv : FunSem) (env : TempEnv) (v : String) (e : Expr) :
    denoteCmd fenv env (.writeVar v e) =
      match evalExpr env e with
      | none => fail
      | some val => seq (writeVar v val) (ret .unit) := rfl
/-- Denotation equation for `Cmd.alloc`. -/
@[simp] theorem denoteCmd_alloc (fenv : FunSem) (env : TempEnv) (n : ℕ) (e : Expr) :
    denoteCmd fenv env (.alloc n e) =
      match evalExpr env e with
      | none => fail
      | some val => bind (alloc n val) fun p ↦ ret (.ptr p) := rfl
/-- Denotation equation for `Cmd.readPtr`. -/
@[simp] theorem denoteCmd_readPtr (fenv : FunSem) (env : TempEnv) (e : Expr) :
    denoteCmd fenv env (.readPtr e) =
      match evalExpr env e with
      | some (.ptr p) => readPtr p
      | _ => fail := rfl
/-- Denotation equation for `Cmd.writePtr`. -/
@[simp] theorem denoteCmd_writePtr (fenv : FunSem) (env : TempEnv) (e₁ e₂ : Expr) :
    denoteCmd fenv env (.writePtr e₁ e₂) =
      match evalExpr env e₁, evalExpr env e₂ with
      | some (.ptr p), some val => seq (writePtr p val) (ret .unit)
      | _, _ => fail := rfl
/-- Denotation equation for `Cmd.free`. -/
@[simp] theorem denoteCmd_free (fenv : FunSem) (env : TempEnv) (e : Expr) :
    denoteCmd fenv env (.free e) =
      match evalExpr env e with
      | some (.ptr p) => seq (free p) (ret .unit)
      | _ => fail := rfl

/-- `varBind` is `ω`-Scott-continuous in both `init` and `body`. -/
theorem ωScottContinuous_varBind {α : Type*} [OmegaCompletePartialOrder α] {A : Type*}
    (v : String) {init : α → Program State Val} {body : α → Program State A}
    (hi : ωScottContinuous init) (hb : ωScottContinuous body) :
    ωScottContinuous (fun x ↦ varBind v (init x) (body x)) := by
  refine ωScottContinuous_bind hi ?_
  apply ωScottContinuous.of_apply₂
  intro initVal
  have hmono : Monotone (fun (x : α) (s : State) ↦
      (body x { s with store := s.store.set v initVal }).bind fun r ↦
        match r with
        | Option.none => Part.some Option.none
        | Option.some (a, s₂) =>
          Part.some (Option.some (a, { s₂ with store := s₂.store.update v (s.store v) }))) := by
    intro x y hxy s r hr
    simp only [Part.mem_bind_iff] at hr ⊢
    rcases hr with ⟨r₀, hr₀, hr₁⟩
    exact ⟨r₀, hb.monotone hxy _ r₀ hr₀, hr₁⟩
  refine ωScottContinuous.of_monotone_map_ωSup ⟨hmono, fun c ↦ ?_⟩
  funext s
  apply Part.ext
  intro r
  simp only [Pi.ωSup_apply, Part.mem_ωSup, Part.mem_bind_iff]
  constructor
  · rintro ⟨r₀, hr₀, hr₁⟩
    rw [hb.map_ωSup c] at hr₀
    simp only [Pi.ωSup_apply, Part.mem_ωSup] at hr₀
    rcases hr₀ with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change Part.some r = (body (c n) { s with store := s.store.set v initVal }).bind fun r₀ ↦
      match r₀ with
      | Option.none => Part.some Option.none
      | Option.some (a, s₂) =>
        Part.some (Option.some (a, { s₂ with store := s₂.store.update v (s.store v) }))
    symm
    rw [Part.eq_some_iff, Part.mem_bind_iff]
    exact ⟨r₀, Part.eq_some_iff.mp hn.symm, hr₁⟩
  · rintro ⟨n, hn⟩
    have hn' : r ∈ (body (c n) { s with store := s.store.set v initVal }).bind fun r₀ ↦
        match r₀ with
        | Option.none => Part.some Option.none
        | Option.some (a, s₂) =>
          Part.some (Option.some (a, { s₂ with store := s₂.store.update v (s.store v) })) :=
      Part.eq_some_iff.mp hn.symm
    simp only [Part.mem_bind_iff] at hn'
    rcases hn' with ⟨r₀, hr₀, hr₁⟩
    exact ⟨r₀, hb.monotone (le_ωSup c n) _ r₀ hr₀, hr₁⟩

/-- `whileProg` is `ω`-Scott-continuous when its condition and body vary continuously. -/
theorem ωScottContinuous_whileProg {α : Type*} [OmegaCompletePartialOrder α] {S : Type*}
    {cond : α → Program S Bool} {body : α → Program S Unit}
    (hc : ωScottContinuous cond) (hb : ωScottContinuous body) :
    ωScottContinuous (fun x ↦ whileProg (cond x) (body x)) := by
  have hiter : ∀ n : ℕ, ωScottContinuous (fun x ↦ whileIter (cond x) (body x) n) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hseq : ωScottContinuous (fun x ↦ seq (body x) (whileIter (cond x) (body x) n)) :=
        ωScottContinuous_bind hb (ωScottContinuous.of_apply₂ fun _ ↦ ih)
      simpa [whileIter_succ, whileStep_eq] using
        ωScottContinuous_ifProg hc hseq ωScottContinuous.const
  have hmono : Monotone (fun x ↦ whileProg (cond x) (body x)) := by
    intro x y hxy s r hr
    rw [whileProg_mem_iff_exists_iter] at hr ⊢
    rcases hr with ⟨n, hn⟩
    exact ⟨n, (hiter n).monotone hxy s r hn⟩
  refine ωScottContinuous.of_monotone_map_ωSup ⟨hmono, fun c ↦ ?_⟩
  funext s
  apply Part.ext
  intro r
  rw [whileProg_mem_iff_exists_iter]
  simp only [Pi.ωSup_apply, Part.mem_ωSup]
  constructor
  · rintro ⟨n, hn⟩
    rw [(hiter n).map_ωSup c] at hn
    simp only [Pi.ωSup_apply, Part.mem_ωSup] at hn
    rcases hn with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change Part.some r = whileProg (cond (c i)) (body (c i)) s
    symm
    rw [Part.eq_some_iff, whileProg_mem_iff_exists_iter]
    exact ⟨n, Part.eq_some_iff.mp hi.symm⟩
  · rintro ⟨i, hi⟩
    have hi' : r ∈ whileProg (cond (c i)) (body (c i)) s := Part.eq_some_iff.mp hi.symm
    rw [whileProg_mem_iff_exists_iter] at hi'
    rcases hi' with ⟨n, hn⟩
    exact ⟨n, (hiter n).monotone (le_ωSup c i) s r hn⟩

/-- `denoteCmd · env c` is `ω`-Scott-continuous as a function of the function semantics `fenv`. -/
theorem ωScottContinuous_denoteCmd (env : TempEnv) (c : Cmd) :
    ωScottContinuous (fun fenv : FunSem ↦ denoteCmd fenv env c) := by
  induction c generalizing env with
  | ret e => exact ωScottContinuous.const
  | bind x c₁ c₂ ih₁ ih₂ =>
    exact ωScottContinuous_bind (ih₁ env)
      (ωScottContinuous.of_apply₂ fun v ↦ ih₂ (env.insert x v))
  | seq c₁ c₂ ih₁ ih₂ =>
    exact ωScottContinuous_bind (ih₁ env) (ωScottContinuous.of_apply₂ fun _ ↦ ih₂ env)
  | call f args =>
    cases h : evalExprs env args with
    | none => simp [denoteCmd, h]
    | some vs =>
      have h1 : ωScottContinuous (fun fenv : FunSem ↦ fenv f vs) :=
        (ωScottContinuous.apply f).apply₂ vs
      simpa [denoteCmd, h] using h1
  | ite e c₁ c₂ ih₁ ih₂ =>
    cases h : evalExpr env e with
    | none => simp [denoteCmd, h]
    | some v =>
      cases v with
      | bool b =>
        cases b
        · simpa [denoteCmd, h] using ih₂ env
        · simpa [denoteCmd, h] using ih₁ env
      | unit | uint _ | ptr _ => simp [denoteCmd, h]
  | whileLoop cond body ihc ihb =>
    have hc' : ωScottContinuous (fun fenv : FunSem ↦ bind (denoteCmd fenv env cond) expectBool) :=
      ωScottContinuous_bind (ihc env) ωScottContinuous.const
    have hb' : ωScottContinuous (fun fenv : FunSem ↦ bind (denoteCmd fenv env body) expectUnit) :=
      ωScottContinuous_bind (ihb env) ωScottContinuous.const
    exact ωScottContinuous_bind (ωScottContinuous_whileProg hc' hb') ωScottContinuous.const
  | var v init body ihi ihb =>
    exact ωScottContinuous_varBind v (ihi env) (ihb env)
  | readVar _ => exact ωScottContinuous.const
  | writeVar _ _ => exact ωScottContinuous.const
  | alloc _ _ => exact ωScottContinuous.const
  | readPtr _ => exact ωScottContinuous.const
  | writePtr _ _ => exact ωScottContinuous.const
  | free _ => exact ωScottContinuous.const

/-- One-step semantic transformer for a deep function table `ftab`. -/
public noncomputable def funTableStep (ftab : FunTable) (fenv : FunSem) : FunSem :=
  fun f vs ↦
    match ftab f with
    | none => fail
    | some (params, body) =>
      match TempEnv.ofParams params vs with
      | none => fail
      | some env => denoteCmd fenv env body

/-- Semantic evaluation equation for `funTableStep`. -/
theorem funTableStep_apply (ftab : FunTable) (fenv : FunSem) (f : String) (vs : List Val) :
    funTableStep ftab fenv f vs =
      match ftab f with
      | none => fail
      | some (params, body) =>
        match TempEnv.ofParams params vs with
        | none => fail
        | some env => denoteCmd fenv env body := by rfl

/-- `funTableStep ftab` is `ω`-Scott-continuous on `FunSem`. -/
theorem ωScottContinuous_funTableStep (ftab : FunTable) :
    ωScottContinuous (funTableStep ftab) := by
  apply ωScottContinuous.of_apply₂
  intro f
  apply ωScottContinuous.of_apply₂
  intro vs
  cases hf : ftab f with
  | none => simp [funTableStep, hf]
  | some p =>
    rcases p with ⟨params, body⟩
    cases he : TempEnv.ofParams params vs with
    | none => simp [funTableStep, hf, he]
    | some env =>
      simpa [funTableStep, hf, he] using ωScottContinuous_denoteCmd env body

/-- Finite `n`-step Kleene approximation of `denoteFunTable ftab`. -/
public noncomputable def funTableIter (ftab : FunTable) : ℕ → FunSem
  | 0 => botFunSem
  | n + 1 => funTableStep ftab (funTableIter ftab n)

@[simp]
theorem funTableIter_zero (ftab : FunTable) : funTableIter ftab 0 = botFunSem := by rfl

@[simp]
theorem funTableIter_succ (ftab : FunTable) (n : ℕ) :
    funTableIter ftab (n + 1) = funTableStep ftab (funTableIter ftab n) := by rfl

theorem funTableIter_eq_iterate (ftab : FunTable) (n : ℕ) :
    funTableIter ftab n = (funTableStep ftab)^[n] botFunSem := by
  induction n with
  | zero => rfl
  | succ n ih => rw [funTableIter_succ, ih, Function.iterate_succ_apply']

private theorem botFunSem_le (x : FunSem) : botFunSem ≤ x :=
  fun _ _ ↦ loop_le _

/-- Kleene least fixed-point denotation of a deep function table `ftab`. -/
public noncomputable def denoteFunTable (ftab : FunTable) : FunSem :=
  kleeneLfp botFunSem botFunSem_le (funTableStep ftab)
    (ωScottContinuous_funTableStep ftab)

/-- Fixed-point unfolding equation for `denoteFunTable`. -/
theorem denoteFunTable_eq_unfold (ftab : FunTable) :
    funTableStep ftab (denoteFunTable ftab) = denoteFunTable ftab :=
  kleeneLfp_eq botFunSem botFunSem_le (funTableStep ftab)
    (ωScottContinuous_funTableStep ftab)

/-- Membership characterization of `denoteFunTable` via finite Kleene approximations. -/
theorem denoteFunTable_mem_iff_exists_iter (ftab : FunTable) (f : String) (vs : List Val)
    (s : State) (r : Option (Val × State)) :
    r ∈ denoteFunTable ftab f vs s ↔ ∃ n : ℕ, r ∈ funTableIter ftab n f vs s := by
  have hsup : denoteFunTable ftab =
      ωSup (fixedPoints.iterateChain
        (ContinuousHom.ofFun (funTableStep ftab) (ωScottContinuous_funTableStep ftab)).toOrderHom
        botFunSem (botFunSem_le (funTableStep ftab botFunSem))) :=
    kleeneLfp_eq_ωSup botFunSem botFunSem_le (funTableStep ftab)
      (ωScottContinuous_funTableStep ftab)
  rw [hsup]
  simp only [Pi.ωSup_apply, Part.mem_ωSup]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change Part.some r = ((funTableStep ftab)^[n] botFunSem) f vs s at hn
    rw [← funTableIter_eq_iterate] at hn
    exact Part.eq_some_iff.mp hn.symm
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change Part.some r = ((funTableStep ftab)^[n] botFunSem) f vs s
    rw [← funTableIter_eq_iterate]
    exact (Part.eq_some_iff.mpr hn).symm

/-- Monotonicity of `denoteCmd` in its function semantics argument. -/
theorem denoteCmd_mono {fenv₁ fenv₂ : FunSem} (h : fenv₁ ≤ fenv₂) (env : TempEnv) (c : Cmd) :
    denoteCmd fenv₁ env c ≤ denoteCmd fenv₂ env c :=
  (ωScottContinuous_denoteCmd env c).monotone h

/-- Deep GallinaC AST of `deref_next` verbatim from `fig:shallowdeep/deep` (`main.tex:543-551`). -/
@[expose]
public def derefNextDeep : Cmd :=
  .bind "ptr" (.readVar "node")
    (.bind "val" (.readPtr (.ptrShiftFw (.fvar "ptr") (.nat 1)))
      (.ret (.fvar "val")))

/-- Shallow GallinaC `deref_next` (`fig:shallowdeep/shallow`, `main.tex:532-535`) matching the
denotation of `derefNextDeep` directly on `Val`. -/
@[expose]
public def derefNextShallow : Program State Val :=
  bind (readVar "node") fun vptr ↦
    bind (match vptr with
      | .ptr p =>
        match ptrShiftFw p 1 with
        | some p' => readPtr p'
        | none => fail
      | _ => fail) fun val ↦
      ret val

/-- Correctness of reification by denotation (`fig:shallowdeep/denote` `Lemma reverse_eq`,
`main.tex:559-563`): `denote deref_next_deep = deref_next`. -/
theorem derefNext_denote_eq (fenv : FunSem) :
    denoteCmd fenv TempEnv.empty derefNextDeep = derefNextShallow := by
  funext s
  simp only [derefNextDeep, derefNextShallow, denoteCmd, evalExprProg, evalExpr,
    TempEnv.insert_same, bind_eval, readVar_eval]
  cases h : s.store "node" with
  | none => simp
  | some v =>
    cases v with
    | ptr p =>
      cases p with
      | null => simp [fail_eval]
      | addr b off => simp [readPtr_eval]
    | unit | bool _ | uint _ => simp [fail_eval]

/-- Pure reflexivity witness matching `fig:shallowdeep/denote`: for `derefNextDeep`, `denoteCmd`
reduces definitionally to the exact shallow GallinaC monadic term. -/
@[expose]
public noncomputable def derefNextShallowDef : Program State Val :=
  denoteCmd emptyFunSem TempEnv.empty derefNextDeep

/-- Exact `rfl` denotation equality (`fig:shallowdeep/denote`, `main.tex:559-563`). -/
theorem derefNext_denote_rfl :
    denoteCmd emptyFunSem TempEnv.empty derefNextDeep = derefNextShallowDef := rfl

/-- Deep GallinaC AST of the full in-place linked-list reversal program (`fig:programs`,
`main.tex:154-206`, writing to `curr + 1`). Expects entry pointer bound to temporary `"ptr"`. -/
@[expose]
public def reverseDeep : Cmd :=
  .var "node" (.ret (.fvar "ptr"))
    (.var "new_next" (.ret .null)
      (.seq
        (.whileLoop
          (.bind "curr" (.readVar "node")
            (.ret (.not (.eq (.fvar "curr") .null))))
          (.bind "curr" (.readVar "node")
            (.bind "next" derefNextDeep
              (.bind "prev" (.readVar "new_next")
                (.seq (.writePtr (.ptrShiftFw (.fvar "curr") (.nat 1)) (.fvar "prev"))
                  (.seq (.writeVar "node" (.fvar "next"))
                    (.writeVar "new_next" (.fvar "curr"))))))))
        (.readVar "new_next")))

/-- Shallow `Val`-typed denotation of `reverseDeep` on entry pointer `p`. -/
@[expose]
public noncomputable def reverseShallow (p : Ptr) : Program State Val :=
  denoteCmd emptyFunSem (TempEnv.empty.insert "ptr" (.ptr p)) reverseDeep

/-- Exact `rfl` denotation equality for the full `reverseDeep` procedure (`main.tex:559-584`). -/
theorem reverseDeep_denote_rfl (p : Ptr) :
    denoteCmd emptyFunSem (TempEnv.empty.insert "ptr" (.ptr p)) reverseDeep =
      reverseShallow p := rfl

private theorem derefNextDeep_eq_bind_derefNext (fenv : FunSem) (env : TempEnv) :
    denoteCmd fenv env derefNextDeep =
      bind (readVar "node") fun vptr ↦
        match vptr with
        | .ptr p =>
          match ptrShiftFw p 1 with
          | some p' => readPtr p'
          | none => fail
        | _ => fail := by
  funext s
  simp only [derefNextDeep, denoteCmd, bind_eval, evalExprProg, evalExpr, TempEnv.insert_same,
    readVar_eval]
  cases h : s.store "node" with
  | none => simp
  | some v =>
    cases v with
    | ptr p =>
      cases p with
      | null => simp [fail_eval]
      | addr b off =>
        simp only [ptrShiftFw_addr, Option.map_some, Part.bind_some]
        cases hc : s.heap.cells (b, off + 1) with
        | none => simp [readPtr_eval, hc]
        | some val => simp [readPtr_eval, hc, ret_eval]
    | unit | bool _ | uint _ => simp [fail_eval]

/-- Equivalence between the denoted deep `reverseDeep` and the shallow typed `reverse` from
`ListReverse.lean` on every linked-list state (for any function environment `fenv`, since
`reverseDeep` is call-free). -/
theorem reverseDeep_denote_agrees_with_reverse (fenv : FunSem) (p : Ptr) (xs : List Val)
    (s : State) (h : linkedList p xs s) :
    denoteCmd fenv (TempEnv.empty.insert "ptr" (.ptr p)) reverseDeep s =
      bind (reverse p) (fun res ↦ ret (.ptr res)) s := by
  obtain ⟨res, s', hmem_rev, _, _⟩ := reverse_terminates p xs s h
  have hrev_eq : bind (reverse p) (fun r ↦ ret (Val.ptr r)) s =
      Part.some (Option.some (Val.ptr res, s')) := by
    rw [Part.eq_some_iff, mem_bind_iff]
    exact Or.inr ⟨res, s', hmem_rev, Part.mem_some _⟩
  rw [hrev_eq, Part.eq_some_iff]
  -- Evaluate `denoteCmd fenv ... reverseDeep s` directly along the exact same loop invariant!
  let env0 := TempEnv.empty.insert "ptr" (.ptr p)
  let cCond : Cmd := .bind "curr" (.readVar "node") (.ret (.not (.eq (.fvar "curr") .null)))
  let cBody : Cmd :=
    .bind "curr" (.readVar "node")
      (.bind "next" derefNextDeep
        (.bind "prev" (.readVar "new_next")
          (.seq (.writePtr (.ptrShiftFw (.fvar "curr") (.nat 1)) (.fvar "prev"))
            (.seq (.writeVar "node" (.fvar "next"))
              (.writeVar "new_next" (.fvar "curr"))))))
  have hcond_step : ∀ (st : State) (curr : Ptr),
      st.store "node" = some (.ptr curr) →
      bind (denoteCmd fenv env0 cCond) expectBool st =
        Part.some (Option.some (decide (curr ≠ Ptr.null), st)) := by
    intro st curr hnode
    simp only [cCond, denoteCmd, readVar_eval, evalExprProg, evalExpr, TempEnv.insert_same,
      expectBool_bool, bind_eval, ret_eval, hnode, Part.bind_some]
    by_cases hq : curr = Ptr.null <;> simp [hq]
  have hbody_step : ∀ (st : State) (curr prev next : Ptr) (b : BlockId) (off : ℕ),
      curr = Ptr.addr b off →
      st.store "node" = some (.ptr curr) →
      st.store "new_next" = some (.ptr prev) →
      st.heap.cells (b, off + 1) = some (.ptr next) →
      bind (denoteCmd fenv env0 cBody) expectUnit st =
        Part.some (Option.some ((),
          { store := (st.store.set "node" (.ptr next)).set "new_next" (.ptr curr),
            heap := st.heap.writeCell (b, off + 1) (.ptr prev) })) := by
    intro st curr prev next b off rfl hnode hnew hcell
    have hbv : (BitVec.ofNat 64 1).toNat = 1 := by decide
    simp [cBody, denoteCmd, derefNextDeep_eq_bind_derefNext, readVar_eval, evalExpr,
      TempEnv.insert_same, TempEnv.insert_ne, hbv, readPtr_eval, writePtr_eval, writeVar_eval,
      expectUnit_unit, bind_eval, seq_eq_bind, ret_eval, hnode, hnew, hcell]
  -- Prove that the deep `while` loop produces the exact same `s_end` as `reverse`
  let s₀ : State :=
    { s with store := (s.store.set "node" (.ptr p)).set "new_next" (.ptr Ptr.null) }
  have hloop_eq : ∀ (rem acc : List Val) (curr prev : Ptr) (st : State),
      st.store "node" = some (.ptr curr) →
      st.store "new_next" = some (.ptr prev) →
      star (linkedList curr rem) (linkedList prev acc) st →
      whileProg (bind (denoteCmd fenv env0 cCond) expectBool)
        (bind (denoteCmd fenv env0 cBody) expectUnit) st =
      whileProg reverseCond reverseBody st := by
    intro rem
    induction rem with
    | nil =>
      intro acc curr prev st hnode hnew hstar
      rw [star_iff] at hstar
      rcases hstar with ⟨_, _, _, _, _, hrem, _⟩
      have hnull : curr = Ptr.null := (linkedList_nil_iff curr _).mp hrem |>.1
      subst hnull
      have hc1 := hcond_step st Ptr.null hnode
      have hc2 : reverseCond st = Part.some (Option.some (false, st)) := by
        simp [reverseCond_eq, readVarPtr_eq, readVar_eval, expectPtr_ptr, bind_eval, ret_eval,
          hnode]
      rw [whileProg_eq_unfold, ifProg_eq_bind, bind_eval, hc1]
      conv_rhs => rw [whileProg_eq_unfold, ifProg_eq_bind, bind_eval, hc2]
      simp
    | cons v rem' ih =>
      intro acc curr prev st hnode hnew hstar
      rw [star_iff] at hstar
      rcases hstar with ⟨s₁, s₂, hst₁, hst₂, hp₁, hll1, hacc⟩
      rw [linkedList_cons_iff] at hll1
      rcases hll1 with ⟨b, off, next, rfl, hstar₂⟩
      rw [star_iff] at hstar₂
      rcases hstar₂ with ⟨s_v, s_rest, _, _, hp₂, hpt₀, hstar₃⟩
      rw [star_iff] at hstar₃
      rcases hstar₃ with ⟨s_n, s_rem, _, _, hp₃, hpt₁, hrem⟩
      rw [pointsTo_iff] at hpt₀ hpt₁
      rcases hpt₀ with ⟨b₀, off₀, hEq₀, hhv⟩
      cases hEq₀
      rcases hpt₁ with ⟨b₁, off₁, hEq₁, hhn⟩
      cases hEq₁
      have hcell_rest : s_rest.heap.cells (b, off + 1) = some (.ptr next) :=
        hp₃.cells_left_some (by rw [hhn]; simp)
      have hcell_s1 : s₁.heap.cells (b, off + 1) = some (.ptr next) :=
        hp₂.comm.cells_left_some hcell_rest
      have hcell_s : st.heap.cells (b, off + 1) = some (.ptr next) :=
        hp₁.cells_left_some hcell_s1
      have hc1 := hcond_step st (Ptr.addr b off) hnode
      have hc2 : reverseCond st = Part.some (Option.some (true, st)) := by
        simp [reverseCond_eq, readVarPtr_eq, readVar_eval, expectPtr_ptr, bind_eval, ret_eval,
          hnode]
      have hb1 := hbody_step st (Ptr.addr b off) prev next b off rfl hnode hnew hcell_s
      let st₁ : State :=
        { store := (st.store.set "node" (.ptr next)).set "new_next" (.ptr (Ptr.addr b off)),
          heap := st.heap.writeCell (b, off + 1) (.ptr prev) }
      have hb2 : reverseBody st = Part.some (Option.some ((), st₁)) := by
        simp [reverseBody_eq, derefNext_eq, readVarPtr_eq, readVar_eval, expectPtr_ptr,
          ptrShiftFwProg_addr, readPtr_eval, writePtr_eval, writeVar_eval, bind_eval, seq_eq_bind,
          ret_eval, hnode, hnew, hcell_s, st₁]
      have hsn_write : s_n.heap.writeCell (b, off + 1) (.ptr prev) =
          Heap.singletonCell (b, off + 1) (.ptr prev) := by
        apply Heap.ext
        · funext ℓ
          by_cases hℓ : ℓ = (b, off + 1)
          · subst hℓ; simp
          · simp [hℓ, hhn]
        · funext blk; simp [hhn]
      have hp₃' : Heap.Partition (s_rest.heap.writeCell (b, off + 1) (.ptr prev))
          (Heap.singletonCell (b, off + 1) (.ptr prev)) s_rem.heap := by
        rw [← hsn_write]
        exact Heap.writeCell_partition hp₃ (v₀ := .ptr next) (by rw [hhn]; simp) (.ptr prev)
      have hp₂' : Heap.Partition (s₁.heap.writeCell (b, off + 1) (.ptr prev))
          s_v.heap (s_rest.heap.writeCell (b, off + 1) (.ptr prev)) :=
        (Heap.writeCell_partition hp₂.comm hcell_rest (.ptr prev)).comm
      have hp₁' : Heap.Partition st₁.heap (s₁.heap.writeCell (b, off + 1) (.ptr prev)) s₂.heap :=
        Heap.writeCell_partition hp₁ hcell_s1 (.ptr prev)
      obtain ⟨h_n_rem_2, hpA, hpB⟩ := Heap.Partition.assoc_left hp₁' hp₂'
      obtain ⟨h_rem_2, hpC, hpD⟩ := Heap.Partition.assoc_left hpB hp₃'
      obtain ⟨h_n_2, hpE, hpF⟩ := Heap.Partition.assoc_right hpC hpD.comm
      obtain ⟨h_v_n_2, hpG, hpH⟩ := Heap.Partition.assoc_right hpA hpE
      have hstar₁ : star (linkedList next rem') (linkedList (Ptr.addr b off) (v :: acc)) st₁ :=
        star_iff.mpr ⟨⟨st₁.store, s_rem.heap⟩, ⟨st₁.store, h_v_n_2⟩, rfl, rfl, hpG.comm,
          linkedList_store_independent next rem' s_rem.store st₁.store s_rem.heap hrem,
          (linkedList_cons_iff _ _ _ _).mpr ⟨b, off, prev, rfl,
            star_iff.mpr ⟨⟨st₁.store, s_v.heap⟩, ⟨st₁.store, h_n_2⟩, rfl, rfl,
              hpH, pointsTo_iff.mpr ⟨b, off, rfl, hhv⟩,
              star_iff.mpr ⟨⟨st₁.store, Heap.singletonCell (b, off + 1) (.ptr prev)⟩,
                ⟨st₁.store, s₂.heap⟩, rfl, rfl, hpF, pointsTo_iff.mpr ⟨b, off + 1, rfl, rfl⟩,
                linkedList_store_independent prev acc s₂.store st₁.store s₂.heap hacc⟩⟩⟩⟩
      have htail := ih (v :: acc) next (Ptr.addr b off) st₁ (by simp [st₁]) (by simp [st₁]) hstar₁
      have hdec : decide (Ptr.addr b off ≠ Ptr.null) = true := decide_eq_true Ptr.noConfusion
      rw [hdec] at hc1
      rw [whileProg_eq_unfold, ifProg_eq_bind, bind_eval, hc1]
      conv_rhs => rw [whileProg_eq_unfold, ifProg_eq_bind, bind_eval, hc2]
      simp only [Part.bind_some, ite_true, seq_eq_bind]
      rw [bind_eval, hb1]
      conv_rhs => rw [bind_eval, hb2]
      simp only [Part.bind_some]
      exact htail
  have hstar₀ : star (linkedList p xs) (linkedList Ptr.null []) s₀ :=
    star_iff.mpr ⟨s₀, ⟨s₀.store, Heap.empty⟩, rfl, rfl, Heap.Partition.empty_right s.heap,
      linkedList_store_independent p xs s.store s₀.store s.heap h,
      (linkedList_nil_iff _ _).mpr ⟨rfl, rfl⟩⟩
  have hloop := hloop_eq xs [] p Ptr.null s₀ (by simp [s₀]) (by simp [s₀]) hstar₀
  rw [reverse_eq, varBind_eval, bind_ret_left] at hmem_rev
  simp only [Part.mem_bind_iff] at hmem_rev
  rcases hmem_rev with ⟨r₁, hr₁, hr₁'⟩
  cases r₁ with
  | none => simp at hr₁'
  | some p1 =>
    rcases p1 with ⟨res₁, s₁⟩
    simp only [Part.mem_some_iff, Option.some.injEq, Prod.mk.injEq] at hr₁'
    rcases hr₁' with ⟨rfl, hs'⟩
    rw [varBind_eval, bind_ret_left] at hr₁
    simp only [Part.mem_bind_iff] at hr₁
    rcases hr₁ with ⟨r₂, hr₂, hr₂'⟩
    cases r₂ with
    | none => simp at hr₂'
    | some p2 =>
      rcases p2 with ⟨res₂, s₂⟩
      simp only [Part.mem_some_iff, Option.some.injEq, Prod.mk.injEq] at hr₂'
      rcases hr₂' with ⟨rfl, hs₁⟩
      rw [seq_eq_bind, mem_bind_iff] at hr₂
      rcases hr₂ with ⟨hEq, _⟩ | ⟨_, s_end, hwhile, hread⟩
      · cases hEq
      · simp only [readVarPtr_eq, readVar_eval, bind_eval] at hread
        cases hnv : s_end.store "new_next" with
        | none => simp [hnv] at hread
        | some v =>
          cases v with
          | ptr q =>
            simp only [hnv, expectPtr_ptr, ret_eval, Part.bind_some, Part.mem_some_iff,
              Option.some.injEq, Prod.mk.injEq] at hread
            rcases hread with ⟨rfl, rfl⟩
            change Option.some (.ptr res, s') ∈ denoteCmd fenv env0 reverseDeep s
            simp only [reverseDeep, denoteCmd, evalExprProg, evalExpr, env0, TempEnv.insert_same]
            rw [varBind_eval, bind_ret_left]
            simp only [Part.mem_bind_iff]
            refine ⟨Option.some (.ptr res, s₁), ?_, ?_⟩
            · rw [varBind_eval, bind_ret_left]
              simp only [Part.mem_bind_iff]
              refine ⟨Option.some (.ptr res, s₂), ?_, ?_⟩
              · rw [seq_eq_bind, mem_bind_iff]
                refine Or.inr ⟨Val.unit, s₂, ?_, ?_⟩
                · rw [seq_eq_bind, mem_bind_iff]
                  refine Or.inr ⟨(), s₂, ?_, Part.mem_some _⟩
                  change Option.some ((), s₂) ∈
                    whileProg (bind (denoteCmd fenv env0 cCond) expectBool)
                      (bind (denoteCmd fenv env0 cBody) expectUnit) s₀
                  rw [hloop]
                  exact hwhile
                · simp [readVar_eval, hnv]
              · simp [hs₁]
            · simp [hs']
          | unit | bool _ | uint _ => simp [hnv, fail_eval] at hread

/-- Separation-logic partial correctness of the deeply embedded `reverseDeep` via its denotation. -/
theorem reverseDeep_hoare (fenv : FunSem) (p : Ptr) (xs : List Val) :
    Hoare (linkedList p xs)
      (denoteCmd fenv (TempEnv.empty.insert "ptr" (.ptr p)) reverseDeep)
      (fun v s ↦ ∃ res : Ptr, v = .ptr res ∧ linkedList res xs.reverse s) := by
  rw [hoare_iff]
  intro s h r hr
  rw [reverseDeep_denote_agrees_with_reverse fenv p xs s h, mem_bind_iff] at hr
  rcases hr with ⟨rfl, hnone⟩ | ⟨res, s', hmem, hr'⟩
  · obtain ⟨_, _, hEq, _⟩ := (hoare_iff.mp (reverse_hoare p xs)) s h Option.none hnone
    cases hEq
  · simp only [ret_eval, Part.mem_some_iff] at hr'
    obtain ⟨_, _, hEq, hll'⟩ := (hoare_iff.mp (reverse_hoare p xs)) s h _ hmem
    cases hEq
    exact ⟨.ptr res, s', hr', res, rfl, hll'⟩

/-- Total correctness of the deeply embedded `reverseDeep` via its denotation. -/
theorem reverseDeep_terminates (fenv : FunSem) (p : Ptr) (xs : List Val) (s : State)
    (h : linkedList p xs s) :
    ∃ (res : Ptr) (s' : State),
      Option.some (.ptr res, s') ∈
        denoteCmd fenv (TempEnv.empty.insert "ptr" (.ptr p)) reverseDeep s ∧
      linkedList res xs.reverse s' ∧
      s'.store = s.store := by
  obtain ⟨res, s', hmem, hll', hst⟩ := reverse_terminates p xs s h
  refine ⟨res, s', ?_, hll', hst⟩
  rw [reverseDeep_denote_agrees_with_reverse fenv p xs s h, mem_bind_iff]
  exact Or.inr ⟨res, s', hmem, Part.mem_some _⟩

end Papers.arxiv_2509_13019
