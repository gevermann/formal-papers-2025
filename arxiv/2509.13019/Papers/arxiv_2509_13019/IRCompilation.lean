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

public import Cslib.Foundations.Semantics.LTS.Simulation
public import Mathlib.Data.PNat.Defs
public import Papers.arxiv_2509_13019.OpSemEquiv

/-!
# GallinaC Intermediate Representation (IR) and Forward Simulation

Formalization of Section 5.2 (`main.tex:586-613, 661-668`) of Frédéric Fort, David Nowak, and
Vlad Rusu, *Pleasant Imperative Program Proofs with GallinaC* (`arXiv:2509.13019`,
DOI `10.4204/EPTCS.427.2`).

## Main definitions

- `IdentMap`, `canonicalIdentMap`: injective translation from GallinaC string identifiers to
  CompCert-style positive integers `ℕ+` (`main.tex:602-603`).
- `IRExpr`, `IRCmd`, `IRTempEnv`, `IRStore`, `IRFunTable`: Intermediate Representation with
  positive integer identifiers (`ℕ+`).
- `IRState`, `IRState.Coherent`: IR execution state performing all side-effectful operations in
  lockstep on the `ℕ+`-indexed IR store/heap and the shadow GallinaC `State` (`main.tex:603-605`).
- `compileExpr`, `compileCmd`, `compileFunTable`: translation from deep GallinaC to IR.
- `irStep`, `irLTS`, `MatchDeepIR`: IR small-step operational semantics as a `Cslib.LTS` and
  source-to-IR lockstep matching relation.

## Main results

- `deep_to_ir_forward_simulation` (`main.tex:609-612`): formal `Cslib.LTS.IsSimulation` forward
  simulation from `deepLTS ftab` to `irLTS imap (compileFunTable imap ftab)`.
- `deep_to_ir_similarity`, `deep_to_ir_preserves_termination`, `deep_to_ir_preserves_failure`,
  `deep_to_ir_preserves_divergence`: behavior preservation across compilation (termination,
  failure, and `Cslib.LTS.OmegaExecution` divergence).
- `shallow_to_ir_end_to_end` (`main.tex:666-668`): end-to-end transfer of any shallow
  separation-logic Hoare proof directly to the compiled IR operational semantics.
- `reverse_ir_end_to_end_correct` and `reverse_ir_twoNode_witness`: end-to-end correctness and
  concrete non-vacuity witness for compiled `reverseDeep` on linked lists of arbitrary length.
-/

public section

namespace Papers.arxiv_2509_13019

/-- Injective identifier table mapping GallinaC string identifiers to CompCert-style positive
integers `ℕ+` (`main.tex:602-603`). -/
@[ext]
public structure IdentMap where
  /-- Translation from string identifier to positive integer identifier. -/
  toFun : String → ℕ+
  /-- Injectivity ensuring distinct source identifiers map to distinct IR positives. -/
  injective : Function.Injective toFun

namespace IdentMap

/-- Partial inverse of `imap.toFun`, recovering the unique source `String` identifier when `pid`
is in the range of `imap.toFun`. -/
public noncomputable def decode (imap : IdentMap) (pid : ℕ+) : Option String := by
  classical
  exact if h : ∃ v : String, imap.toFun v = pid then some (Classical.choose h) else none

/-- Decoding a positive identifier produced by `imap.toFun` recovers the original string. -/
@[simp]
theorem decode_toFun (imap : IdentMap) (v : String) :
    imap.decode (imap.toFun v) = some v := by
  classical
  have hex : ∃ w : String, imap.toFun w = imap.toFun v := ⟨v, rfl⟩
  simp only [decode, hex, ↓reduceDIte, Option.some.injEq]
  exact imap.injective (Classical.choose_spec hex)

end IdentMap

private def encodeChars : List Char → ℕ
  | [] => 1
  | c :: cs => 1 + c.val.toNat + 4294967296 * encodeChars cs

private theorem encodeChars_pos (cs : List Char) : 0 < encodeChars cs := by
  cases cs with
  | nil => decide
  | cons c cs => simp only [encodeChars]; omega

private theorem encodeChars_injective : Function.Injective encodeChars := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hpos := encodeChars_pos ys
      simp only [encodeChars] at h
      omega
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have hpos := encodeChars_pos xs
      simp only [encodeChars] at h
      omega
    | cons y ys =>
      simp only [encodeChars] at h
      have hx : x.val.toNat < 4294967296 := x.val.toBitVec.isLt
      have hy : y.val.toNat < 4294967296 := y.val.toBitVec.isLt
      have hval : x.val.toNat = y.val.toNat := by omega
      have htail : encodeChars xs = encodeChars ys := by omega
      have hxy : x = y := by
        rcases x with ⟨⟨⟨vx, _⟩⟩, _⟩
        rcases y with ⟨⟨⟨vy, _⟩⟩, _⟩
        have hEq : vx = vy := hval
        subst hEq
        rfl
      rw [hxy, ih htail]

/-- Canonical computable injective encoding of `String` identifiers into positive integers `ℕ+`,
witnessing non-vacuity of `IdentMap`. -/
public def canonicalIdentMap : IdentMap where
  toFun s := ⟨encodeChars s.toList, encodeChars_pos s.toList⟩
  injective := by
    intro s₁ s₂ h
    have hEq : encodeChars s₁.toList = encodeChars s₂.toList := congrArg PNat.val h
    have hlist : s₁.toList = s₂.toList := encodeChars_injective hEq
    exact String.toList_inj.mp hlist

/-- GallinaC IR expressions using positive integer identifiers `ℕ+` (`main.tex:600-603`). -/
public inductive IRExpr where
  /-- Immutable temporary variable reference indexed by `ℕ+`. -/
  | fvar (x : ℕ+)
  /-- Unit literal `tt`. -/
  | unit
  /-- Boolean literal. -/
  | bool (b : Bool)
  /-- Boolean negation. -/
  | not (e : IRExpr)
  /-- Unsigned 64-bit integer literal. -/
  | nat (n : ℕ)
  /-- Null pointer sentinel `NULL`. -/
  | null
  /-- Fixed-width unsigned addition. -/
  | add (e₁ e₂ : IRExpr)
  /-- Value equality test. -/
  | eq (e₁ e₂ : IRExpr)
  /-- Provenance-preserving pointer forward shift. -/
  | ptrShiftFw (e₁ e₂ : IRExpr)
  deriving DecidableEq, Repr

/-- GallinaC IR commands using positive integer identifiers `ℕ+` (`main.tex:600-603`). -/
public inductive IRCmd where
  /-- Return pure expression. -/
  | ret (e : IRExpr)
  /-- Bind into positive-indexed temporary. -/
  | bind (x : ℕ+) (c₁ c₂ : IRCmd)
  /-- Sequential composition. -/
  | seq (c₁ c₂ : IRCmd)
  /-- Function call by positive identifier. -/
  | call (f : ℕ+) (args : List IRExpr)
  /-- Conditional command. -/
  | ite (e : IRExpr) (c₁ c₂ : IRCmd)
  /-- Unbounded `while` loop. -/
  | whileLoop (cond body : IRCmd)
  /-- Scoped mutable store variable declaration. -/
  | var (v : ℕ+) (init body : IRCmd)
  /-- Read mutable store variable. -/
  | readVar (v : ℕ+)
  /-- Write mutable store variable. -/
  | writeVar (v : ℕ+) (e : IRExpr)
  /-- Allocate `n` initialized heap words. -/
  | alloc (n : ℕ) (e : IRExpr)
  /-- Read heap cell. -/
  | readPtr (e : IRExpr)
  /-- Write heap cell. -/
  | writePtr (e₁ e₂ : IRExpr)
  /-- Free allocated heap block. -/
  | free (e : IRExpr)
  deriving DecidableEq, Repr

/-- Positive-indexed temporary environment for IR evaluation. -/
public abbrev IRTempEnv := ℕ+ → Option Val

namespace IRTempEnv

/-- Empty IR temporary environment. -/
@[expose]
public def empty : IRTempEnv := fun _ ↦ none

/-- Insert binding `x ↦ v` in an IR temporary environment. -/
@[expose]
public def insert (env : IRTempEnv) (x : ℕ+) (v : Val) : IRTempEnv :=
  fun y ↦ if y == x then some v else env y

/-- Build an IR callee temporary environment from positive parameter IDs and argument values. -/
@[expose]
public def ofParams : List ℕ+ → List Val → Option IRTempEnv
  | [], [] => some empty
  | x :: xs, v :: vs => (ofParams xs vs).map (fun env ↦ env.insert x v)
  | _, _ => none

end IRTempEnv

/-- Positive-indexed mutable variable store for IR evaluation. -/
public abbrev IRStore := ℕ+ → Option Val

namespace IRStore

/-- Update positive store identifier `v` to optional value `val`. -/
@[expose]
public def update (σ : IRStore) (v : ℕ+) (val : Option Val) : IRStore :=
  fun w ↦ if w = v then val else σ w

/-- Set positive store identifier `v` to `some val`. -/
@[expose]
public def set (σ : IRStore) (v : ℕ+) (val : Val) : IRStore :=
  σ.update v (some val)

end IRStore

/-- Positive-indexed IR function table. -/
public abbrev IRFunTable := ℕ+ → Option (List ℕ+ × IRCmd)

/-- IR state performing all side-effectful operations in lockstep on the `ℕ+`-indexed IR memory
and the shadow GallinaC `State` to guarantee coherence (`main.tex:603-605`). -/
@[ext]
public structure IRState where
  /-- Positive-identifier mutable variable store. -/
  irStore : IRStore
  /-- IR provenance-tagged heap. -/
  irHeap : Heap
  /-- Lockstep shadow GallinaC state. -/
  gallinaState : State

/-- Lockstep coherence invariant between the IR store/heap and the shadow GallinaC `State`
under identifier map `imap` (`main.tex:603-605`). -/
public def IRState.Coherent (imap : IdentMap) (st : IRState) : Prop :=
  (∀ v : String, st.irStore (imap.toFun v) = st.gallinaState.store v) ∧
  st.irHeap = st.gallinaState.heap

/-- Characterization of `IRState.Coherent`. -/
theorem IRState.coherent_iff (imap : IdentMap) (st : IRState) :
    st.Coherent imap ↔
      (∀ v : String, st.irStore (imap.toFun v) = st.gallinaState.store v) ∧
      st.irHeap = st.gallinaState.heap := Iff.rfl

/-- Pure evaluation of an IR expression under `IRTempEnv`. -/
@[expose]
public def evalIRExpr (env : IRTempEnv) : IRExpr → Option Val
  | .fvar x => env x
  | .unit => some .unit
  | .bool b => some (.bool b)
  | .not e =>
    match evalIRExpr env e with
    | some (.bool b) => some (.bool (!b))
    | _ => none
  | .nat n => some (.uint (BitVec.ofNat 64 n))
  | .null => some (.ptr .null)
  | .add e₁ e₂ =>
    match evalIRExpr env e₁, evalIRExpr env e₂ with
    | some (.uint a), some (.uint b) => some (.uint (a + b))
    | _, _ => none
  | .eq e₁ e₂ =>
    match evalIRExpr env e₁, evalIRExpr env e₂ with
    | some v₁, some v₂ => some (.bool (decide (v₁ = v₂)))
    | _, _ => none
  | .ptrShiftFw e₁ e₂ =>
    match evalIRExpr env e₁, evalIRExpr env e₂ with
    | some (.ptr p), some (.uint k) => (ptrShiftFw p k.toNat).map Val.ptr
    | _, _ => none

/-- Evaluate a list of IR argument expressions left-to-right. -/
@[expose]
public def evalIRExprs (env : IRTempEnv) : List IRExpr → Option (List Val)
  | [] => some []
  | e :: es =>
    match evalIRExpr env e, evalIRExprs env es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Continuation frame for small-step IR evaluation. -/
public inductive IRContFrame where
  /-- Waiting for the first command of `bind x c₁ c₂`. -/
  | bind (x : ℕ+) (env : IRTempEnv) (c₂ : IRCmd)
  /-- Waiting for the first command of `seq c₁ c₂`. -/
  | seq (env : IRTempEnv) (c₂ : IRCmd)
  /-- Waiting for the condition of `whileLoop cond body`. -/
  | whileCond (env : IRTempEnv) (cond body : IRCmd)
  /-- Waiting for the body of `whileLoop cond body`. -/
  | whileBody (env : IRTempEnv) (cond body : IRCmd)
  /-- Waiting for the initializer of `var v init body`. -/
  | varInit (v : ℕ+) (env : IRTempEnv) (body : IRCmd)
  /-- Restoring outer store binding `old` of `v` upon leaving `var`. -/
  | varRestore (v : ℕ+) (old : Option Val)

/-- IR continuation stack. -/
public abbrev IRCont := List IRContFrame

/-- Small-step operational configuration of GallinaC IR. -/
public inductive IRConfig where
  /-- Evaluating IR command `c` under `env`, continuation `k`, and lockstep state `st`. -/
  | eval (c : IRCmd) (env : IRTempEnv) (k : IRCont) (st : IRState)
  /-- Returning value `v` to continuation `k` in lockstep state `st`. -/
  | cont (v : Val) (k : IRCont) (st : IRState)
  /-- Terminal runtime-failure configuration. -/
  | failed

/-- Initial IR operational configuration. -/
@[expose]
public def initIRConfig (c : IRCmd) (env : IRTempEnv) (st : IRState) : IRConfig :=
  .eval c env [] st

/-- Lockstep update of store variable `pid` in `IRState`. -/
public noncomputable def IRState.updateVar (imap : IdentMap) (st : IRState)
    (pid : ℕ+) (val : Option Val) : IRState :=
  { irStore := st.irStore.update pid val
    irHeap := st.irHeap
    gallinaState :=
      match imap.decode pid with
      | none => st.gallinaState
      | some v => { st.gallinaState with store := st.gallinaState.store.update v val } }

/-- Lockstep set of store variable `pid` in `IRState`. -/
public noncomputable def IRState.setVar (imap : IdentMap) (st : IRState)
    (pid : ℕ+) (val : Val) : IRState :=
  st.updateVar imap pid (some val)

/-- Lockstep heap cell write in `IRState`. -/
public def IRState.writeCell (st : IRState) (ℓ : Loc) (val : Val) : IRState :=
  { irStore := st.irStore
    irHeap := st.irHeap.writeCell ℓ val
    gallinaState := { st.gallinaState with heap := st.gallinaState.heap.writeCell ℓ val } }

/-- Lockstep block allocation in `IRState`. -/
public noncomputable def IRState.allocFresh (st : IRState) (n : ℕ) (val : Val) :
    BlockId × IRState :=
  let b := st.irHeap.freshBlock
  (b, { irStore := st.irStore
        irHeap := st.irHeap.union (Heap.allocBlock b n val)
        gallinaState :=
          { st.gallinaState with heap := st.gallinaState.heap.union (Heap.allocBlock b n val) } })

/-- Lockstep block deallocation in `IRState`. -/
public def IRState.freeBlock (st : IRState) (b : BlockId) (n : ℕ) : IRState :=
  { irStore := st.irStore
    irHeap := st.irHeap.freeBlock b n
    gallinaState := { st.gallinaState with heap := st.gallinaState.heap.freeBlock b n } }

/-- Deterministic small-step operational semantics of GallinaC IR (`main.tex:600-612`). -/
public noncomputable def irStep (imap : IdentMap) (irTab : IRFunTable) :
    IRConfig → Option IRConfig
  | .failed => none
  | .cont _ [] _ => none
  | .cont v (frame :: k) st =>
    match frame with
    | .bind x env c₂ => some (.eval c₂ (env.insert x v) k st)
    | .seq env c₂ => some (.eval c₂ env k st)
    | .whileCond env cond body =>
      match v with
      | .bool true => some (.eval body env (.whileBody env cond body :: k) st)
      | .bool false => some (.cont .unit k st)
      | _ => some .failed
    | .whileBody env cond body =>
      match v with
      | .unit => some (.eval (.whileLoop cond body) env k st)
      | _ => some .failed
    | .varInit vpid env body =>
      some (.eval body env (.varRestore vpid (st.irStore vpid) :: k) (st.setVar imap vpid v))
    | .varRestore vpid old =>
      some (.cont v k (st.updateVar imap vpid old))
  | .eval c env k st =>
    match c with
    | .ret e =>
      match evalIRExpr env e with
      | none => some .failed
      | some v => some (.cont v k st)
    | .bind x c₁ c₂ => some (.eval c₁ env (.bind x env c₂ :: k) st)
    | .seq c₁ c₂ => some (.eval c₁ env (.seq env c₂ :: k) st)
    | .call f args =>
      match evalIRExprs env args with
      | none => some .failed
      | some vs =>
        match irTab f with
        | none => some .failed
        | some (params, body) =>
          match IRTempEnv.ofParams params vs with
          | none => some .failed
          | some calleeEnv => some (.eval body calleeEnv k st)
    | .ite e c₁ c₂ =>
      match evalIRExpr env e with
      | some (.bool true) => some (.eval c₁ env k st)
      | some (.bool false) => some (.eval c₂ env k st)
      | _ => some .failed
    | .whileLoop cond body => some (.eval cond env (.whileCond env cond body :: k) st)
    | .var vpid init body => some (.eval init env (.varInit vpid env body :: k) st)
    | .readVar vpid =>
      match st.irStore vpid with
      | none => some .failed
      | some val => some (.cont val k st)
    | .writeVar vpid e =>
      match evalIRExpr env e with
      | none => some .failed
      | some val =>
        match st.irStore vpid with
        | none => some .failed
        | some _ => some (.cont .unit k (st.setVar imap vpid val))
    | .alloc n e =>
      match evalIRExpr env e with
      | none => some .failed
      | some val =>
        let (b, st') := st.allocFresh n val
        some (.cont (.ptr (.addr b 0)) k st')
    | .readPtr e =>
      match evalIRExpr env e with
      | some (.ptr (.addr b off)) =>
        match st.irHeap.cells (b, off) with
        | none => some .failed
        | some val => some (.cont val k st)
      | _ => some .failed
    | .writePtr e₁ e₂ =>
      match evalIRExpr env e₁, evalIRExpr env e₂ with
      | some (.ptr (.addr b off)), some val =>
        match st.irHeap.cells (b, off) with
        | none => some .failed
        | some _ => some (.cont .unit k (st.writeCell (b, off) val))
      | _, _ => some .failed
    | .free e =>
      match evalIRExpr env e with
      | some (.ptr (.addr b off)) =>
        if off = 0 then
          match st.irHeap.blocks b with
          | none => some .failed
          | some n =>
            if (List.range n).all (fun k' ↦ (st.irHeap.cells (b, k')).isSome) then
              some (.cont .unit k (st.freeBlock b n))
            else
              some .failed
        else
          some .failed
      | _ => some .failed

/-- GallinaC IR operational semantics packaged as a `Cslib.LTS`. -/
public noncomputable def irLTS (imap : IdentMap) (irTab : IRFunTable) :
    Cslib.LTS IRConfig Unit where
  Tr cfg _ cfg' := irStep imap irTab cfg = some cfg'

/-- Characterization of transitions in `irLTS`. -/
theorem irLTS_tr_iff (imap : IdentMap) (irTab : IRFunTable) (cfg cfg' : IRConfig) (μ : Unit) :
    (irLTS imap irTab).Tr cfg μ cfg' ↔ irStep imap irTab cfg = some cfg' := Iff.rfl

/-- `irLTS` is deterministic. -/
theorem irLTS_deterministic (imap : IdentMap) (irTab : IRFunTable)
    {cfg cfg₁ cfg₂ : IRConfig} {μ₁ μ₂ : Unit}
    (h₁ : (irLTS imap irTab).Tr cfg μ₁ cfg₁) (h₂ : (irLTS imap irTab).Tr cfg μ₂ cfg₂) :
    cfg₁ = cfg₂ := by
  have hEq : some cfg₁ = some cfg₂ := h₁.symm.trans h₂
  injection hEq

/-- Compile a deep GallinaC expression into an IR expression using `imap`. -/
public def compileExpr (imap : IdentMap) : Expr → IRExpr
  | .fvar x => .fvar (imap.toFun x)
  | .unit => .unit
  | .bool b => .bool b
  | .not e => .not (compileExpr imap e)
  | .nat n => .nat n
  | .null => .null
  | .add e₁ e₂ => .add (compileExpr imap e₁) (compileExpr imap e₂)
  | .eq e₁ e₂ => .eq (compileExpr imap e₁) (compileExpr imap e₂)
  | .ptrShiftFw e₁ e₂ => .ptrShiftFw (compileExpr imap e₁) (compileExpr imap e₂)

/-- Compile a deep GallinaC command into an IR command using `imap`. -/
public def compileCmd (imap : IdentMap) : Cmd → IRCmd
  | .ret e => .ret (compileExpr imap e)
  | .bind x c₁ c₂ => .bind (imap.toFun x) (compileCmd imap c₁) (compileCmd imap c₂)
  | .seq c₁ c₂ => .seq (compileCmd imap c₁) (compileCmd imap c₂)
  | .call f args => .call (imap.toFun f) (args.map (compileExpr imap))
  | .ite e c₁ c₂ => .ite (compileExpr imap e) (compileCmd imap c₁) (compileCmd imap c₂)
  | .whileLoop cond body => .whileLoop (compileCmd imap cond) (compileCmd imap body)
  | .var v init body => .var (imap.toFun v) (compileCmd imap init) (compileCmd imap body)
  | .readVar v => .readVar (imap.toFun v)
  | .writeVar v e => .writeVar (imap.toFun v) (compileExpr imap e)
  | .alloc n e => .alloc n (compileExpr imap e)
  | .readPtr e => .readPtr (compileExpr imap e)
  | .writePtr e₁ e₂ => .writePtr (compileExpr imap e₁) (compileExpr imap e₂)
  | .free e => .free (compileExpr imap e)

/-- Compile a deep `TempEnv` to an `IRTempEnv` via `imap.decode`. -/
public noncomputable def compileTempEnv (imap : IdentMap) (env : TempEnv) : IRTempEnv :=
  fun pid ↦
    match imap.decode pid with
    | none => none
    | some x => env x

/-- Compile a deep `State` to a coherent lockstep `IRState`. -/
public noncomputable def compileState (imap : IdentMap) (s : State) : IRState where
  irStore pid :=
    match imap.decode pid with
    | none => none
    | some v => s.store v
  irHeap := s.heap
  gallinaState := s

/-- `compileState imap s` satisfies lockstep coherence `IRState.Coherent imap`. -/
theorem compileState_coherent (imap : IdentMap) (s : State) :
    (compileState imap s).Coherent imap := by
  rw [IRState.coherent_iff]
  exact ⟨fun v ↦ by simp [compileState], rfl⟩

/-- Compile a deep `FunTable` to an `IRFunTable` via `imap`. -/
public noncomputable def compileFunTable (imap : IdentMap) (ftab : FunTable) : IRFunTable :=
  fun pid ↦
    match imap.decode pid with
    | none => none
    | some f =>
      match ftab f with
      | none => none
      | some (params, body) => some (params.map imap.toFun, compileCmd imap body)

/-- Environment matching between source `TempEnv` and compiled `IRTempEnv`. -/
public def TempEnvMatches (imap : IdentMap) (env : TempEnv) (irEnv : IRTempEnv) : Prop :=
  ∀ x : String, irEnv (imap.toFun x) = env x

theorem compileTempEnv_matches (imap : IdentMap) (env : TempEnv) :
    TempEnvMatches imap env (compileTempEnv imap env) :=
  fun x ↦ by simp [compileTempEnv]

private theorem tempEnvMatches_insert {imap : IdentMap} {env : TempEnv} {irEnv : IRTempEnv}
    (hm : TempEnvMatches imap env irEnv) (x : String) (v : Val) :
    TempEnvMatches imap (env.insert x v) (irEnv.insert (imap.toFun x) v) := by
  intro y
  simp only [TempEnv.insert_eq, IRTempEnv.insert]
  by_cases h : y = x
  · subst h; simp
  · have hne : imap.toFun y ≠ imap.toFun x := fun hEq ↦ h (imap.injective hEq)
    simp [h, hne, hm y]

private theorem evalIRExpr_compileExpr {imap : IdentMap} {env : TempEnv} {irEnv : IRTempEnv}
    (hm : TempEnvMatches imap env irEnv) (e : Expr) :
    evalIRExpr irEnv (compileExpr imap e) = evalExpr env e := by
  induction e with
  | fvar x => exact hm x
  | unit => rfl
  | bool b => rfl
  | not e ih =>
    simp only [compileExpr, evalIRExpr, evalExpr_not, ih]
    cases evalExpr env e with
    | none => rfl
    | some v => cases v <;> rfl
  | nat n => rfl
  | null => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [compileExpr, evalIRExpr, evalExpr_add, ih₁, ih₂]
    cases evalExpr env e₁ with
    | none => rfl
    | some v₁ =>
      cases evalExpr env e₂ with
      | none => cases v₁ <;> rfl
      | some v₂ => cases v₁ <;> cases v₂ <;> rfl
  | eq e₁ e₂ ih₁ ih₂ =>
    simp only [compileExpr, evalIRExpr, evalExpr_eq, ih₁, ih₂]
    cases evalExpr env e₁ <;> cases evalExpr env e₂ <;> rfl
  | ptrShiftFw e₁ e₂ ih₁ ih₂ =>
    simp only [compileExpr, evalIRExpr, evalExpr_ptrShiftFw, ih₁, ih₂]
    cases evalExpr env e₁ with
    | none => rfl
    | some v₁ =>
      cases evalExpr env e₂ with
      | none => cases v₁ <;> rfl
      | some v₂ => cases v₁ <;> cases v₂ <;> rfl

private theorem evalIRExprs_compileExpr {imap : IdentMap} {env : TempEnv} {irEnv : IRTempEnv}
    (hm : TempEnvMatches imap env irEnv) (es : List Expr) :
    evalIRExprs irEnv (es.map (compileExpr imap)) = evalExprs env es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, evalIRExprs, evalExprs_cons, evalIRExpr_compileExpr hm e, ih]
    cases evalExpr env e <;> cases evalExprs env es <;> rfl

private theorem ofParams_compile (imap : IdentMap) (params : List String) (vs : List Val) :
    (TempEnv.ofParams params vs = none ∧ IRTempEnv.ofParams (params.map imap.toFun) vs = none) ∨
    (∃ env irEnv, TempEnv.ofParams params vs = some env ∧
      IRTempEnv.ofParams (params.map imap.toFun) vs = some irEnv ∧
      TempEnvMatches imap env irEnv) := by
  induction params generalizing vs with
  | nil =>
    cases vs with
    | nil => exact Or.inr ⟨TempEnv.empty, IRTempEnv.empty, rfl, rfl, fun _ ↦ rfl⟩
    | cons _ _ => exact Or.inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases vs with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons v vs =>
      rcases ih vs with ⟨h1, h2⟩ | ⟨env, irEnv, h1, h2, hm⟩
      · exact Or.inl ⟨by simp [h1], by simp [IRTempEnv.ofParams, h2]⟩
      · exact Or.inr ⟨env.insert x v, irEnv.insert (imap.toFun x) v,
          by simp [h1], by simp [IRTempEnv.ofParams, h2],
          tempEnvMatches_insert hm x v⟩

/-- Continuation-frame matching between deep GallinaC and IR. -/
public inductive ContFrameMatches (imap : IdentMap) : ContFrame → IRContFrame → Prop where
  /-- Matching `bind` continuation frames. -/
  | bind {x env irEnv c₂} :
      TempEnvMatches imap env irEnv →
      ContFrameMatches imap (.bind x env c₂) (.bind (imap.toFun x) irEnv (compileCmd imap c₂))
  /-- Matching `seq` continuation frames. -/
  | seq {env irEnv c₂} :
      TempEnvMatches imap env irEnv →
      ContFrameMatches imap (.seq env c₂) (.seq irEnv (compileCmd imap c₂))
  /-- Matching `whileCond` continuation frames. -/
  | whileCond {env irEnv cond body} :
      TempEnvMatches imap env irEnv →
      ContFrameMatches imap (.whileCond env cond body)
        (.whileCond irEnv (compileCmd imap cond) (compileCmd imap body))
  /-- Matching `whileBody` continuation frames. -/
  | whileBody {env irEnv cond body} :
      TempEnvMatches imap env irEnv →
      ContFrameMatches imap (.whileBody env cond body)
        (.whileBody irEnv (compileCmd imap cond) (compileCmd imap body))
  /-- Matching `varInit` continuation frames. -/
  | varInit {v env irEnv body} :
      TempEnvMatches imap env irEnv →
      ContFrameMatches imap (.varInit v env body)
        (.varInit (imap.toFun v) irEnv (compileCmd imap body))
  /-- Matching `varRestore` continuation frames. -/
  | varRestore {v old} :
      ContFrameMatches imap (.varRestore v old) (.varRestore (imap.toFun v) old)

/-- Matching relation `MatchDeepIR` between deep GallinaC configurations and IR configurations
for the `Cslib.LTS.IsSimulation` forward simulation (`main.tex:600-613`). -/
public inductive MatchDeepIR (imap : IdentMap) : DeepConfig → IRConfig → Prop where
  /-- Matching evaluation configurations with coherent lockstep state. -/
  | eval {c env irEnv k irK s st} :
      TempEnvMatches imap env irEnv →
      List.Forall₂ (ContFrameMatches imap) k irK →
      st.gallinaState = s →
      st.Coherent imap →
      MatchDeepIR imap (.eval c env k s) (.eval (compileCmd imap c) irEnv irK st)
  /-- Matching value-return configurations with coherent lockstep state. -/
  | cont {v k irK s st} :
      List.Forall₂ (ContFrameMatches imap) k irK →
      st.gallinaState = s →
      st.Coherent imap →
      MatchDeepIR imap (.cont v k s) (.cont v irK st)
  /-- Matching failure configurations. -/
  | failed : MatchDeepIR imap .failed .failed

/-- Initial compiled configurations satisfy `MatchDeepIR`. -/
theorem matchDeepIR_init (imap : IdentMap) (c : Cmd) (env : TempEnv) (s : State) :
    MatchDeepIR imap (initDeepConfig c env s)
      (initIRConfig (compileCmd imap c) (compileTempEnv imap env) (compileState imap s)) :=
  .eval (compileTempEnv_matches imap env) .nil rfl (compileState_coherent imap s)

private theorem coherent_updateVar {imap : IdentMap} {st : IRState} (hcoh : st.Coherent imap)
    (v : String) (val : Option Val) :
    (st.updateVar imap (imap.toFun v) val).Coherent imap ∧
    (st.updateVar imap (imap.toFun v) val).gallinaState =
      { st.gallinaState with store := st.gallinaState.store.update v val } := by
  rw [IRState.coherent_iff] at hcoh ⊢
  refine ⟨⟨fun w ↦ ?_, by simp [IRState.updateVar, hcoh.2]⟩, by simp [IRState.updateVar]⟩
  simp only [IRState.updateVar, IdentMap.decode_toFun, IRStore.update, Store.update_eq]
  by_cases h : w = v
  · subst h; simp
  · have hne : imap.toFun w ≠ imap.toFun v := fun hEq ↦ h (imap.injective hEq)
    simp [h, hne, hcoh.1 w]

private theorem coherent_setVar {imap : IdentMap} {st : IRState} (hcoh : st.Coherent imap)
    (v : String) (val : Val) :
    (st.setVar imap (imap.toFun v) val).Coherent imap ∧
    (st.setVar imap (imap.toFun v) val).gallinaState =
      { st.gallinaState with store := st.gallinaState.store.set v val } :=
  coherent_updateVar hcoh v (some val)

private theorem coherent_writeCell {imap : IdentMap} {st : IRState} (hcoh : st.Coherent imap)
    (ℓ : Loc) (val : Val) :
    (st.writeCell ℓ val).Coherent imap ∧
    (st.writeCell ℓ val).gallinaState =
      { st.gallinaState with heap := st.gallinaState.heap.writeCell ℓ val } := by
  rw [IRState.coherent_iff] at hcoh ⊢
  exact ⟨⟨hcoh.1, by simp [IRState.writeCell, hcoh.2]⟩, rfl⟩

private theorem coherent_allocFresh {imap : IdentMap} {st : IRState} (hcoh : st.Coherent imap)
    (n : ℕ) (val : Val) :
    (st.allocFresh n val).1 = st.gallinaState.heap.freshBlock ∧
    (st.allocFresh n val).2.Coherent imap ∧
    (st.allocFresh n val).2.gallinaState =
      { st.gallinaState with
        heap := st.gallinaState.heap.union
          (Heap.allocBlock st.gallinaState.heap.freshBlock n val) } := by
  rw [IRState.coherent_iff] at hcoh
  refine ⟨by simp [IRState.allocFresh, hcoh.2], ?_, by simp [IRState.allocFresh, hcoh.2]⟩
  rw [IRState.coherent_iff]
  exact ⟨hcoh.1, by simp [IRState.allocFresh, hcoh.2]⟩

private theorem coherent_freeBlock {imap : IdentMap} {st : IRState} (hcoh : st.Coherent imap)
    (b : BlockId) (n : ℕ) :
    (st.freeBlock b n).Coherent imap ∧
    (st.freeBlock b n).gallinaState =
      { st.gallinaState with heap := st.gallinaState.heap.freeBlock b n } := by
  rw [IRState.coherent_iff] at hcoh ⊢
  exact ⟨⟨hcoh.1, by simp [IRState.freeBlock, hcoh.2]⟩, rfl⟩

/-- Forward simulation (`Cslib.LTS.IsSimulation`) from Deep GallinaC (`deepLTS`) to GallinaC IR
(`irLTS`) (`main.tex:609-612`). Every single-step transition of `deepLTS` is matched lockstep by
`irLTS` while preserving `MatchDeepIR` and lockstep state coherence. -/
theorem deep_to_ir_forward_simulation (imap : IdentMap) (ftab : FunTable) :
    Cslib.LTS.IsSimulation (deepLTS ftab) (irLTS imap (compileFunTable imap ftab))
      (MatchDeepIR imap) := by
  intro dcfg ircfg hmatch μ dcfg' htr
  rw [deepLTS_tr_iff] at htr
  cases hmatch with
  | failed => simp at htr
  | @cont v k irK s st hk hgs hcoh =>
    subst hgs
    cases hk with
    | nil => simp at htr
    | @cons f f' k irK hf hk' =>
      cases hf with
      | bind htenv =>
        simp only [deepStep_cont_bind, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep],
          .eval (tempEnvMatches_insert htenv _ v) hk' rfl hcoh⟩
      | seq htenv =>
        simp only [deepStep_cont_seq, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep], .eval htenv hk' rfl hcoh⟩
      | whileCond htenv =>
        cases v with
        | bool b =>
          cases b
          · simp only [deepStep_cont_whileCond, Option.some.injEq] at htr
            subst htr
            exact ⟨_, by simp [irLTS_tr_iff, irStep], .cont hk' rfl hcoh⟩
          · simp only [deepStep_cont_whileCond, Option.some.injEq] at htr
            subst htr
            exact ⟨_, by simp [irLTS_tr_iff, irStep],
              .eval htenv (.cons (.whileBody htenv) hk') rfl hcoh⟩
        | unit | uint _ | ptr _ =>
          simp only [deepStep_cont_whileCond, Option.some.injEq] at htr
          subst htr
          exact ⟨_, by simp [irLTS_tr_iff, irStep], .failed⟩
      | whileBody htenv =>
        cases v with
        | unit =>
          simp only [deepStep_cont_whileBody, Option.some.injEq] at htr
          subst htr
          exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd], .eval htenv hk' rfl hcoh⟩
        | bool _ | uint _ | ptr _ =>
          simp only [deepStep_cont_whileBody, Option.some.injEq] at htr
          subst htr
          exact ⟨_, by simp [irLTS_tr_iff, irStep], .failed⟩
      | @varInit vname env irEnv body htenv =>
        simp only [deepStep_cont_varInit, Option.some.injEq] at htr
        subst htr
        have hstore := (IRState.coherent_iff imap st).mp hcoh |>.1 vname
        obtain ⟨hcoh', hgs'⟩ := coherent_setVar hcoh vname v
        refine ⟨.eval (compileCmd imap body) irEnv
            (.varRestore (imap.toFun vname) (st.irStore (imap.toFun vname)) :: irK)
            (st.setVar imap (imap.toFun vname) v),
          by simp [irLTS_tr_iff, irStep], ?_⟩
        rw [hstore]
        exact .eval htenv (.cons .varRestore hk') hgs' hcoh'
      | @varRestore vname old =>
        simp only [deepStep_cont_varRestore, Option.some.injEq] at htr
        subst htr
        obtain ⟨hcoh', hgs'⟩ := coherent_updateVar hcoh vname old
        exact ⟨_, by simp [irLTS_tr_iff, irStep], .cont hk' hgs' hcoh'⟩
  | @eval c env irEnv k irK s st htenv hk hgs hcoh =>
    subst hgs
    have hst_eq := (IRState.coherent_iff imap st).mp hcoh |>.1
    have hhp_eq := (IRState.coherent_iff imap st).mp hcoh |>.2
    cases c with
    | ret e =>
      rw [deepStep_eval_ret] at htr
      have hev := evalIRExpr_compileExpr htenv e
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
      | some v =>
        simp only [he, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .cont hk rfl hcoh⟩
    | bind x c₁ c₂ =>
      simp only [deepStep_eval_bind, Option.some.injEq] at htr
      subst htr
      exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd],
        .eval htenv (.cons (.bind htenv) hk) rfl hcoh⟩
    | seq c₁ c₂ =>
      simp only [deepStep_eval_seq, Option.some.injEq] at htr
      subst htr
      exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd],
        .eval htenv (.cons (.seq htenv) hk) rfl hcoh⟩
    | call f args =>
      rw [deepStep_eval_call] at htr
      have hev := evalIRExprs_compileExpr htenv args
      cases he : evalExprs env args with
      | none =>
        simp only [he, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
      | some vs =>
        simp only [he] at htr
        cases hf : ftab f with
        | none =>
          simp only [hf, Option.some.injEq] at htr
          subst htr
          exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, compileFunTable, hev, he, hf],
            .failed⟩
        | some p =>
          rcases p with ⟨params, body⟩
          simp only [hf] at htr
          rcases ofParams_compile imap params vs with ⟨h1, h2⟩ | ⟨cenv, ircenv, h1, h2, hcm⟩
          · simp only [h1, Option.some.injEq] at htr
            subst htr
            exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, compileFunTable, hev, he, hf, h2],
              .failed⟩
          · simp only [h1, Option.some.injEq] at htr
            subst htr
            exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, compileFunTable, hev, he, hf, h2],
              .eval hcm hk rfl hcoh⟩
    | ite e c₁ c₂ =>
      rw [deepStep_eval_ite] at htr
      have hev := evalIRExpr_compileExpr htenv e
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
      | some v =>
        cases v with
        | bool b =>
          cases b
          · simp only [he, Option.some.injEq] at htr
            subst htr
            exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .eval htenv hk rfl hcoh⟩
          · simp only [he, Option.some.injEq] at htr
            subst htr
            exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .eval htenv hk rfl hcoh⟩
        | unit | uint _ | ptr _ =>
          simp only [he, Option.some.injEq] at htr
          subst htr
          exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
    | whileLoop cond body =>
      simp only [deepStep_eval_whileLoop, Option.some.injEq] at htr
      subst htr
      exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd],
        .eval htenv (.cons (.whileCond htenv) hk) rfl hcoh⟩
    | var vname init body =>
      simp only [deepStep_eval_var, Option.some.injEq] at htr
      subst htr
      exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd],
        .eval htenv (.cons (.varInit htenv) hk) rfl hcoh⟩
    | readVar vname =>
      rw [deepStep_eval_readVar] at htr
      cases hv : st.gallinaState.store vname with
      | none =>
        simp only [hv, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hst_eq vname, hv], .failed⟩
      | some val =>
        simp only [hv, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hst_eq vname, hv], .cont hk rfl hcoh⟩
    | writeVar vname e =>
      rw [deepStep_eval_writeVar] at htr
      have hev := evalIRExpr_compileExpr htenv e
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
      | some val =>
        simp only [he] at htr
        cases hv : st.gallinaState.store vname with
        | none =>
          simp only [hv, Option.some.injEq] at htr
          subst htr
          exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he, hst_eq vname, hv], .failed⟩
        | some old =>
          simp only [hv, Option.some.injEq] at htr
          subst htr
          obtain ⟨hcoh', hgs'⟩ := coherent_setVar hcoh vname val
          exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he, hst_eq vname, hv],
            .cont hk hgs' hcoh'⟩
    | alloc n e =>
      rw [deepStep_eval_alloc] at htr
      have hev := evalIRExpr_compileExpr htenv e
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
      | some val =>
        simp only [he, Option.some.injEq] at htr
        subst htr
        obtain ⟨hb, hcoh', hgs'⟩ := coherent_allocFresh hcoh n val
        refine ⟨.cont (.ptr (.addr (st.allocFresh n val).1 0)) irK (st.allocFresh n val).2,
          by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], ?_⟩
        rw [hb]
        exact .cont hk hgs' hcoh'
    | readPtr e =>
      rw [deepStep_eval_readPtr] at htr
      have hev := evalIRExpr_compileExpr htenv e
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
      | some v =>
        cases v with
        | ptr p =>
          cases p with
          | null =>
            simp only [he, Option.some.injEq] at htr
            subst htr
            exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
          | addr b off =>
            simp only [he] at htr
            cases hc : st.gallinaState.heap.cells (b, off) with
            | none =>
              simp only [hc, Option.some.injEq] at htr
              subst htr
              exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he, hhp_eq, hc], .failed⟩
            | some val =>
              simp only [hc, Option.some.injEq] at htr
              subst htr
              exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he, hhp_eq, hc],
                .cont hk rfl hcoh⟩
        | unit | bool _ | uint _ =>
          simp only [he, Option.some.injEq] at htr
          subst htr
          exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
    | writePtr e₁ e₂ =>
      rw [deepStep_eval_writePtr] at htr
      have hev₁ := evalIRExpr_compileExpr htenv e₁
      have hev₂ := evalIRExpr_compileExpr htenv e₂
      cases he₁ : evalExpr env e₁ with
      | none =>
        simp only [he₁, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev₁, he₁], .failed⟩
      | some v₁ =>
        cases he₂ : evalExpr env e₂ with
        | none =>
          cases v₁ with
          | ptr p =>
            cases p <;>
              (simp only [he₁, he₂, Option.some.injEq] at htr; subst htr;
                exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev₁, hev₂, he₁, he₂],
                  .failed⟩)
          | unit | bool _ | uint _ =>
            simp only [he₁, he₂, Option.some.injEq] at htr
            subst htr
            exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev₁, hev₂, he₁, he₂], .failed⟩
        | some v₂ =>
          cases v₁ with
          | ptr p =>
            cases p with
            | null =>
              simp only [he₁, he₂, Option.some.injEq] at htr
              subst htr
              exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev₁, hev₂, he₁, he₂], .failed⟩
            | addr b off =>
              simp only [he₁, he₂] at htr
              cases hc : st.gallinaState.heap.cells (b, off) with
              | none =>
                simp only [hc, Option.some.injEq] at htr
                subst htr
                exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev₁, hev₂, he₁, he₂, hhp_eq,
                  hc], .failed⟩
              | some old =>
                simp only [hc, Option.some.injEq] at htr
                subst htr
                obtain ⟨hcoh', hgs'⟩ := coherent_writeCell hcoh (b, off) v₂
                exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev₁, hev₂, he₁, he₂, hhp_eq,
                  hc], .cont hk hgs' hcoh'⟩
          | unit | bool _ | uint _ =>
            simp only [he₁, he₂, Option.some.injEq] at htr
            subst htr
            exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev₁, hev₂, he₁, he₂], .failed⟩
    | free e =>
      rw [deepStep_eval_free] at htr
      have hev := evalIRExpr_compileExpr htenv e
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at htr
        subst htr
        exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
      | some v =>
        cases v with
        | ptr p =>
          cases p with
          | null =>
            simp only [he, Option.some.injEq] at htr
            subst htr
            exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩
          | addr b off =>
            simp only [he] at htr
            by_cases hoff : off = 0
            · simp only [hoff, ↓reduceIte] at htr
              cases hb : st.gallinaState.heap.blocks b with
              | none =>
                simp only [hb, Option.some.injEq] at htr
                subst htr
                exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he, hoff, hhp_eq, hb],
                  .failed⟩
              | some n =>
                simp only [hb] at htr
                by_cases hall :
                    (List.range n).all (fun k' ↦ (st.gallinaState.heap.cells (b, k')).isSome) = true
                · simp only [hall, ↓reduceIte, Option.some.injEq] at htr
                  subst htr
                  obtain ⟨hcoh', hgs'⟩ := coherent_freeBlock hcoh b n
                  exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he, hoff, hhp_eq, hb,
                    hall], .cont hk hgs' hcoh'⟩
                · simp only [hall, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at htr
                  subst htr
                  exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he, hoff, hhp_eq, hb,
                    hall], .failed⟩
            · simp only [hoff, ↓reduceIte, Option.some.injEq] at htr
              subst htr
              exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he, hoff], .failed⟩
        | unit | bool _ | uint _ =>
          simp only [he, Option.some.injEq] at htr
          subst htr
          exact ⟨_, by simp [irLTS_tr_iff, irStep, compileCmd, hev, he], .failed⟩

/-- Every matching source–IR pair is related by `Cslib.LTS.Similarity`. -/
theorem deep_to_ir_similarity (imap : IdentMap) (ftab : FunTable)
    {dcfg : DeepConfig} {ircfg : IRConfig} (h : MatchDeepIR imap dcfg ircfg) :
    Cslib.LTS.Similarity (deepLTS ftab) (irLTS imap (compileFunTable imap ftab)) dcfg ircfg :=
  ⟨MatchDeepIR imap, h, deep_to_ir_forward_simulation imap ftab⟩

/-- Compilation preserves terminating behaviors: every terminating `deepLTS` execution is matched
by a terminating `irLTS` execution with the same value and a coherent final lockstep state. -/
theorem deep_to_ir_preserves_termination (imap : IdentMap) (ftab : FunTable)
    (c : Cmd) (env : TempEnv) (s : State) (v : Val) (s' : State)
    {μs : List Unit} (hmtr : (deepLTS ftab).MTr (initDeepConfig c env s) μs (.cont v [] s')) :
    ∃ st' : IRState,
      (irLTS imap (compileFunTable imap ftab)).MTr
        (initIRConfig (compileCmd imap c) (compileTempEnv imap env) (compileState imap s))
        μs (.cont v [] st') ∧
      st'.gallinaState = s' ∧
      st'.Coherent imap := by
  obtain ⟨ircfg', hmtr', hm'⟩ :=
    (deep_to_ir_forward_simulation imap ftab).sim_trace (matchDeepIR_init imap c env s) μs _ hmtr
  cases hm' with
  | @cont _ _ irK _ st' hk hgs hcoh =>
    cases hk
    exact ⟨st', hmtr', hgs, hcoh⟩

/-- Compilation preserves runtime failure behaviors. -/
theorem deep_to_ir_preserves_failure (imap : IdentMap) (ftab : FunTable)
    (c : Cmd) (env : TempEnv) (s : State) {μs : List Unit}
    (hmtr : (deepLTS ftab).MTr (initDeepConfig c env s) μs .failed) :
    (irLTS imap (compileFunTable imap ftab)).MTr
      (initIRConfig (compileCmd imap c) (compileTempEnv imap env) (compileState imap s))
      μs .failed := by
  obtain ⟨ircfg', hmtr', hm'⟩ :=
    (deep_to_ir_forward_simulation imap ftab).sim_trace (matchDeepIR_init imap c env s) μs _ hmtr
  cases hm'
  exact hmtr'

/-- Compilation preserves diverging `Cslib.LTS.OmegaExecution` behaviors. -/
theorem deep_to_ir_preserves_divergence (imap : IdentMap) (ftab : FunTable)
    (c : Cmd) (env : TempEnv) (s : State)
    {ss : Cslib.ωSequence DeepConfig} {μs : Cslib.ωSequence Unit}
    (hω : (deepLTS ftab).OmegaExecution ss μs) (h0 : ss 0 = initDeepConfig c env s) :
    ∃ irss : Cslib.ωSequence IRConfig,
      (irLTS imap (compileFunTable imap ftab)).OmegaExecution irss μs ∧
      irss 0 = initIRConfig (compileCmd imap c)
        (compileTempEnv imap env) (compileState imap s) := by
  let ir0 := initIRConfig (compileCmd imap c) (compileTempEnv imap env) (compileState imap s)
  let nextIR : IRConfig → IRConfig := fun cfg ↦
    match irStep imap (compileFunTable imap ftab) cfg with
    | some cfg' => cfg'
    | none => cfg
  let irss : Cslib.ωSequence IRConfig := ⟨fun n ↦ nextIR^[n] ir0⟩
  have hinv : ∀ n, MatchDeepIR imap (ss n) (irss n) := by
    intro n
    induction n with
    | zero =>
      change MatchDeepIR imap (ss 0) ir0
      rw [h0]
      exact matchDeepIR_init imap c env s
    | succ n ih =>
      obtain ⟨ircfg', htr', hm'⟩ :=
        deep_to_ir_forward_simulation imap ftab ih (μs n) (ss (n + 1)) (hω n)
      have hsucc : irss (n + 1) = ircfg' := by
        change nextIR^[n + 1] ir0 = ircfg'
        rw [Function.iterate_succ_apply']
        change nextIR (irss n) = ircfg'
        rw [irLTS_tr_iff] at htr'
        simp only [nextIR, htr']
      rw [hsucc]
      exact hm'
  refine ⟨irss, fun i ↦ ?_, rfl⟩
  obtain ⟨ircfg', htr', _⟩ :=
    deep_to_ir_forward_simulation imap ftab (hinv i) (μs i) (ss (i + 1)) (hω i)
  have hsucc : irss (i + 1) = ircfg' := by
    change nextIR^[i + 1] ir0 = ircfg'
    rw [Function.iterate_succ_apply']
    change nextIR (irss i) = ircfg'
    rw [irLTS_tr_iff] at htr'
    simp only [nextIR, htr']
  rw [hsucc]
  exact htr'

/-- Backward reflection of IR multi-step traces via determinism of `irLTS` and lockstep
forward simulation: any `irLTS` trace from a matched configuration is simulated by a matching
`deepLTS` trace of the same length. -/
private theorem ir_mtr_reflects_to_deep (imap : IdentMap) (ftab : FunTable) :
    ∀ {μs : List Unit} {dcfg : DeepConfig} {ircfg ircfg' : IRConfig},
      MatchDeepIR imap dcfg ircfg →
      (irLTS imap (compileFunTable imap ftab)).MTr ircfg μs ircfg' →
      ∃ dcfg', (deepLTS ftab).MTr dcfg μs dcfg' ∧ MatchDeepIR imap dcfg' ircfg' := by
  intro μs
  induction μs with
  | nil =>
    intro dcfg ircfg ircfg' hm hmtr
    obtain rfl := hmtr.nil_eq
    exact ⟨dcfg, .refl, hm⟩
  | cons μ μs ih =>
    intro dcfg ircfg ircfg' hm hmtr
    cases hmtr with
    | stepL htr hrest =>
      have hstep_d : ∃ dcfg₁, (deepLTS ftab).Tr dcfg μ dcfg₁ := by
        cases hds : deepStep ftab dcfg with
        | some dcfg₁ => exact ⟨dcfg₁, (deepLTS_tr_iff ftab dcfg dcfg₁ μ).mpr hds⟩
        | none =>
          exfalso
          have hterm : (deepLTS ftab).IsTerminal dcfg := by
            intro μ' c' h'
            rw [deepLTS_tr_iff, hds] at h'
            cases h'
          rcases (deepLTS_isTerminal_iff ftab dcfg).mp hterm with rfl | ⟨v, s, rfl⟩
          · cases hm
            simp [irLTS_tr_iff, irStep] at htr
          · cases hm with
            | cont hk _ _ =>
              cases hk
              simp [irLTS_tr_iff, irStep] at htr
      obtain ⟨dcfg₁, htr_d⟩ := hstep_d
      obtain ⟨ircfg₁', htr_ir', hm₁⟩ :=
        deep_to_ir_forward_simulation imap ftab hm μ dcfg₁ htr_d
      have hEq : _ = ircfg₁' := irLTS_deterministic imap (compileFunTable imap ftab) htr htr_ir'
      rw [hEq] at hrest
      obtain ⟨dcfg', hmtr_d, hm'⟩ := ih hm₁ hrest
      exact ⟨dcfg', .stepL htr_d hmtr_d, hm'⟩

/-- End-to-end correctness transfer (`main.tex:666-668`): any shallow separation-logic Hoare
triple `Hoare P (denoteCmd (denoteFunTable ftab) env c) Q` guarantees that compiled IR execution
under `irLTS` never fails and every terminating execution yields a coherent lockstep `IRState`
satisfying `Q`. -/
theorem shallow_to_ir_end_to_end (imap : IdentMap) (ftab : FunTable) (c : Cmd) (env : TempEnv)
    {P : Pred} {Q : Val → Pred}
    (hHoare : Hoare P (denoteCmd (denoteFunTable ftab) env c) Q)
    {s : State} (hP : P s) :
    let ir0 := initIRConfig (compileCmd imap c) (compileTempEnv imap env) (compileState imap s)
    (∀ μs, ¬ (irLTS imap (compileFunTable imap ftab)).MTr ir0 μs .failed) ∧
    (∀ μs v st', (irLTS imap (compileFunTable imap ftab)).MTr ir0 μs (.cont v [] st') →
      Q v st'.gallinaState ∧ st'.Coherent imap) := by
  dsimp only
  have hdeep := shallow_hoare_transfers_to_deepLTS ftab c env hHoare hP
  constructor
  · intro μs hfail
    obtain ⟨dcfg', hmtr_d, hm'⟩ :=
      ir_mtr_reflects_to_deep imap ftab (matchDeepIR_init imap c env s) hfail
    cases hm'
    exact hdeep.1 μs hmtr_d
  · intro μs v st' hterm
    obtain ⟨dcfg', hmtr_d, hm'⟩ :=
      ir_mtr_reflects_to_deep imap ftab (matchDeepIR_init imap c env s) hterm
    cases hm' with
    | @cont _ k _ s' _ hk hgs hcoh =>
      cases hk
      rw [hgs]
      exact ⟨hdeep.2 μs v s' hmtr_d, hcoh⟩

/-- End-to-end correctness of compiled `reverseDeep` (`sec:running`, `sec:archi`,
`main.tex:142-146, 597-621, 666-668`): for ANY injective identifier map `imap`, ANY function
table `ftab`, and ANY linked list `xs` of arbitrary length at pointer `p` in state `s`, the
compiled IR execution of `compileCmd imap reverseDeep` never crashes and terminates returning
`Val.ptr res` in a coherent lockstep `IRState` representing `xs.reverse`. -/
theorem reverse_ir_end_to_end_correct (imap : IdentMap) (ftab : FunTable)
    (p : Ptr) (xs : List Val) (s : State) (h : linkedList p xs s) :
    let env := TempEnv.empty.insert "ptr" (.ptr p)
    let ir0 := initIRConfig (compileCmd imap reverseDeep) (compileTempEnv imap env)
      (compileState imap s)
    (∀ μs, ¬ (irLTS imap (compileFunTable imap ftab)).MTr ir0 μs .failed) ∧
    (∃ (μs : List Unit) (res : Ptr) (st' : IRState),
      (irLTS imap (compileFunTable imap ftab)).MTr ir0 μs (.cont (.ptr res) [] st') ∧
      linkedList res xs.reverse st'.gallinaState ∧
      st'.gallinaState.store = s.store ∧
      st'.Coherent imap) := by
  dsimp only
  let env := TempEnv.empty.insert "ptr" (.ptr p)
  have hsafe := (shallow_to_ir_end_to_end imap ftab reverseDeep env
    (reverseDeep_hoare (denoteFunTable ftab) p xs) h).1
  obtain ⟨res, s', hden, hll', hst_eq⟩ := reverseDeep_terminates (denoteFunTable ftab) p xs s h
  obtain ⟨μs, hmtr_d⟩ :=
    (opsem_terminates_iff_denote ftab reverseDeep env s (.ptr res) s').mpr hden
  obtain ⟨st', hmtr_ir, hgs, hcoh⟩ :=
    deep_to_ir_preserves_termination imap ftab reverseDeep env s (.ptr res) s' hmtr_d
  refine ⟨hsafe, μs, res, st', hmtr_ir, ?_, ?_, hcoh⟩
  · rwa [hgs]
  · rwa [hgs]

/-- Concrete non-vacuity witness instantiating the entire end-to-end GallinaC pipeline
(`canonicalIdentMap` + `twoNodeListState` `[Val.uint 10, Val.uint 20]`). -/
theorem reverse_ir_twoNode_witness :
    let env := TempEnv.empty.insert "ptr" (.ptr (Ptr.addr 1 0))
    let ir0 := initIRConfig (compileCmd canonicalIdentMap reverseDeep)
      (compileTempEnv canonicalIdentMap env) (compileState canonicalIdentMap twoNodeListState)
    ∃ (μs : List Unit) (res : Ptr) (st' : IRState),
      (irLTS canonicalIdentMap (compileFunTable canonicalIdentMap emptyFunTable)).MTr
        ir0 μs (.cont (.ptr res) [] st') ∧
      linkedList res [Val.uint 20, Val.uint 10] st'.gallinaState ∧
      st'.Coherent canonicalIdentMap := by
  obtain ⟨_, μs, res, st', hmtr, hll, _, hcoh⟩ :=
    reverse_ir_end_to_end_correct canonicalIdentMap emptyFunTable
      (Ptr.addr 1 0) [Val.uint 10, Val.uint 20] twoNodeListState twoNodeListState_spec
  exact ⟨μs, res, st', hmtr, hll, hcoh⟩

end Papers.arxiv_2509_13019
