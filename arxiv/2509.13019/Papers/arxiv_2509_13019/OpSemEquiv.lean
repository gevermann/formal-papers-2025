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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Papers.arxiv_2509_13019.DeepGallinaC

/-!
# Operational Semantics of Deep GallinaC and Equivalence with Denotation

Formalization of Section 5.2 (`main.tex:614-621, 666-668`) of Frédéric Fort, David Nowak, and
Vlad Rusu, *Pleasant Imperative Program Proofs with GallinaC* (`arXiv:2509.13019`,
DOI `10.4204/EPTCS.427.2`).

## Main definitions

- `ContFrame`, `Cont`, `DeepConfig`: CompCert-style continuation-stack configurations for
  small-step operational evaluation of deep GallinaC.
- `deepStep`, `deepLTS`: deterministic small-step transition function wrapped directly as a
  `Cslib.LTS DeepConfig Unit`.
- `denoteContFrame`, `denoteCont`, `denoteConfig`: denotational semantics lifted to
  operational configurations.

## Main results

- `deepLTS_step_preserves_denote` and `deepLTS_mtr_preserves_denote` (`main.tex:619-620`):
  evaluation of the operational semantics preserves denotation across single and multi-step
  `Cslib.LTS.MTr` transitions.
- `opsem_terminates_iff_denote`: full equivalence for successful termination between
  `deepLTS.MTr` and `denoteCmd (denoteFunTable ftab)`.
- `opsem_fails_iff_denote`: full equivalence for runtime failure.
- `opsem_diverges_iff_denote`: full equivalence for non-termination using
  `Cslib.LTS.OmegaExecution`.
- `shallow_hoare_transfers_to_deepLTS`: transfers any shallow separation-logic Hoare triple on
  `denoteCmd` directly to crash-freedom and postcondition preservation of `deepLTS`.
-/

public section

namespace Papers.arxiv_2509_13019

/-- Continuation frame for small-step operational evaluation of deep GallinaC. -/
public inductive ContFrame where
  /-- Waiting for the first command of `c_bind x c₁ c₂`. -/
  | bind (x : String) (env : TempEnv) (c₂ : Cmd)
  /-- Waiting for the first command of `c₁ ;; c₂`. -/
  | seq (env : TempEnv) (c₂ : Cmd)
  /-- Waiting for the condition of `while cond {{ body }}`. -/
  | whileCond (env : TempEnv) (cond body : Cmd)
  /-- Waiting for the body of `while cond {{ body }}`. -/
  | whileBody (env : TempEnv) (cond body : Cmd)
  /-- Waiting for the initializer of `var v <- init; body`. -/
  | varInit (v : String) (env : TempEnv) (body : Cmd)
  /-- Restoring outer store binding `old` of `v` after `var v <- init; body` finishes. -/
  | varRestore (v : String) (old : Option Val)

/-- Continuation stack for small-step evaluation. -/
public abbrev Cont := List ContFrame

/-- Small-step operational configuration of deep GallinaC. -/
public inductive DeepConfig where
  /-- Evaluating command `c` under temporary environment `env`, continuation `k`, and state `s`. -/
  | eval (c : Cmd) (env : TempEnv) (k : Cont) (s : State)
  /-- Returning value `v` to continuation `k` in state `s` (`k = []` is terminal success). -/
  | cont (v : Val) (k : Cont) (s : State)
  /-- Terminal runtime-failure configuration. -/
  | failed

/-- Initial operational configuration for running deep command `c` from environment `env` and
state `s`. -/
@[expose]
public def initDeepConfig (c : Cmd) (env : TempEnv) (s : State) : DeepConfig :=
  .eval c env [] s

/-- Deterministic single-step operational semantics of deep GallinaC (`main.tex:614-621`).
Returns `none` exclusively on terminal configurations (`.cont v [] s` and `.failed`). -/
public noncomputable def deepStep (ftab : FunTable) : DeepConfig → Option DeepConfig
  | .failed => none
  | .cont _ [] _ => none
  | .cont v (frame :: k) s =>
    match frame with
    | .bind x env c₂ => some (.eval c₂ (env.insert x v) k s)
    | .seq env c₂ => some (.eval c₂ env k s)
    | .whileCond env cond body =>
      match v with
      | .bool true => some (.eval body env (.whileBody env cond body :: k) s)
      | .bool false => some (.cont .unit k s)
      | _ => some .failed
    | .whileBody env cond body =>
      match v with
      | .unit => some (.eval (.whileLoop cond body) env k s)
      | _ => some .failed
    | .varInit vname env body =>
      some (.eval body env (.varRestore vname (s.store vname) :: k)
        { s with store := s.store.set vname v })
    | .varRestore vname old =>
      some (.cont v k { s with store := s.store.update vname old })
  | .eval c env k s =>
    match c with
    | .ret e =>
      match evalExpr env e with
      | none => some .failed
      | some v => some (.cont v k s)
    | .bind x c₁ c₂ => some (.eval c₁ env (.bind x env c₂ :: k) s)
    | .seq c₁ c₂ => some (.eval c₁ env (.seq env c₂ :: k) s)
    | .call f args =>
      match evalExprs env args with
      | none => some .failed
      | some vs =>
        match ftab f with
        | none => some .failed
        | some (params, body) =>
          match TempEnv.ofParams params vs with
          | none => some .failed
          | some calleeEnv => some (.eval body calleeEnv k s)
    | .ite e c₁ c₂ =>
      match evalExpr env e with
      | some (.bool true) => some (.eval c₁ env k s)
      | some (.bool false) => some (.eval c₂ env k s)
      | _ => some .failed
    | .whileLoop cond body => some (.eval cond env (.whileCond env cond body :: k) s)
    | .var vname init body => some (.eval init env (.varInit vname env body :: k) s)
    | .readVar vname =>
      match s.store vname with
      | none => some .failed
      | some val => some (.cont val k s)
    | .writeVar vname e =>
      match evalExpr env e with
      | none => some .failed
      | some val =>
        match s.store vname with
        | none => some .failed
        | some _ => some (.cont .unit k { s with store := s.store.set vname val })
    | .alloc n e =>
      match evalExpr env e with
      | none => some .failed
      | some val =>
        let b := s.heap.freshBlock
        some (.cont (.ptr (.addr b 0)) k { s with heap := s.heap.union (Heap.allocBlock b n val) })
    | .readPtr e =>
      match evalExpr env e with
      | some (.ptr (.addr b off)) =>
        match s.heap.cells (b, off) with
        | none => some .failed
        | some val => some (.cont val k s)
      | _ => some .failed
    | .writePtr e₁ e₂ =>
      match evalExpr env e₁, evalExpr env e₂ with
      | some (.ptr (.addr b off)), some val =>
        match s.heap.cells (b, off) with
        | none => some .failed
        | some _ => some (.cont .unit k { s with heap := s.heap.writeCell (b, off) val })
      | _, _ => some .failed
    | .free e =>
      match evalExpr env e with
      | some (.ptr (.addr b off)) =>
        if off = 0 then
          match s.heap.blocks b with
          | none => some .failed
          | some n =>
            if (List.range n).all (fun k' ↦ (s.heap.cells (b, k')).isSome) then
              some (.cont .unit k { s with heap := s.heap.freeBlock b n })
            else
              some .failed
        else
          some .failed
      | _ => some .failed

/-- Deep GallinaC operational semantics packaged as a `Cslib.LTS`. -/
public noncomputable def deepLTS (ftab : FunTable) : Cslib.LTS DeepConfig Unit where
  Tr cfg _ cfg' := deepStep ftab cfg = some cfg'

@[simp] theorem deepStep_failed (ftab : FunTable) :
    deepStep ftab .failed = none := by rfl

@[simp] theorem deepStep_cont_nil (ftab : FunTable) (v : Val) (s : State) :
    deepStep ftab (.cont v [] s) = none := by rfl

@[simp] theorem deepStep_cont_bind (ftab : FunTable) (v : Val) (x : String) (env : TempEnv)
    (c₂ : Cmd) (k : Cont) (s : State) :
    deepStep ftab (.cont v (.bind x env c₂ :: k) s) = some (.eval c₂ (env.insert x v) k s) := by
  rfl

@[simp] theorem deepStep_cont_seq (ftab : FunTable) (v : Val) (env : TempEnv) (c₂ : Cmd)
    (k : Cont) (s : State) :
    deepStep ftab (.cont v (.seq env c₂ :: k) s) = some (.eval c₂ env k s) := by rfl

@[simp] theorem deepStep_cont_whileCond (ftab : FunTable) (v : Val) (env : TempEnv)
    (cond body : Cmd) (k : Cont) (s : State) :
    deepStep ftab (.cont v (.whileCond env cond body :: k) s) =
      match v with
      | .bool true => some (.eval body env (.whileBody env cond body :: k) s)
      | .bool false => some (.cont .unit k s)
      | _ => some .failed := by rfl

@[simp] theorem deepStep_cont_whileBody (ftab : FunTable) (v : Val) (env : TempEnv)
    (cond body : Cmd) (k : Cont) (s : State) :
    deepStep ftab (.cont v (.whileBody env cond body :: k) s) =
      match v with
      | .unit => some (.eval (.whileLoop cond body) env k s)
      | _ => some .failed := by rfl

@[simp] theorem deepStep_cont_varInit (ftab : FunTable) (v : Val) (vname : String) (env : TempEnv)
    (body : Cmd) (k : Cont) (s : State) :
    deepStep ftab (.cont v (.varInit vname env body :: k) s) =
      some (.eval body env (.varRestore vname (s.store vname) :: k)
        { s with store := s.store.set vname v }) := by rfl

@[simp] theorem deepStep_cont_varRestore (ftab : FunTable) (v : Val) (vname : String)
    (old : Option Val) (k : Cont) (s : State) :
    deepStep ftab (.cont v (.varRestore vname old :: k) s) =
      some (.cont v k { s with store := s.store.update vname old }) := by rfl

@[simp] theorem deepStep_eval_ret (ftab : FunTable) (e : Expr) (env : TempEnv)
    (k : Cont) (s : State) :
    deepStep ftab (.eval (.ret e) env k s) =
      match evalExpr env e with
      | none => some .failed
      | some v => some (.cont v k s) := by rfl

@[simp] theorem deepStep_eval_bind (ftab : FunTable) (x : String) (c₁ c₂ : Cmd) (env : TempEnv)
    (k : Cont) (s : State) :
    deepStep ftab (.eval (.bind x c₁ c₂) env k s) =
      some (.eval c₁ env (.bind x env c₂ :: k) s) := by rfl

@[simp] theorem deepStep_eval_seq (ftab : FunTable) (c₁ c₂ : Cmd) (env : TempEnv)
    (k : Cont) (s : State) :
    deepStep ftab (.eval (.seq c₁ c₂) env k s) =
      some (.eval c₁ env (.seq env c₂ :: k) s) := by rfl

@[simp] theorem deepStep_eval_call (ftab : FunTable) (f : String) (args : List Expr)
    (env : TempEnv) (k : Cont) (s : State) :
    deepStep ftab (.eval (.call f args) env k s) =
      match evalExprs env args with
      | none => some .failed
      | some vs =>
        match ftab f with
        | none => some .failed
        | some (params, body) =>
          match TempEnv.ofParams params vs with
          | none => some .failed
          | some calleeEnv => some (.eval body calleeEnv k s) := by rfl

@[simp] theorem deepStep_eval_ite (ftab : FunTable) (e : Expr) (c₁ c₂ : Cmd) (env : TempEnv)
    (k : Cont) (s : State) :
    deepStep ftab (.eval (.ite e c₁ c₂) env k s) =
      match evalExpr env e with
      | some (.bool true) => some (.eval c₁ env k s)
      | some (.bool false) => some (.eval c₂ env k s)
      | _ => some .failed := by rfl

@[simp] theorem deepStep_eval_whileLoop (ftab : FunTable) (cond body : Cmd) (env : TempEnv)
    (k : Cont) (s : State) :
    deepStep ftab (.eval (.whileLoop cond body) env k s) =
      some (.eval cond env (.whileCond env cond body :: k) s) := by rfl

@[simp] theorem deepStep_eval_var (ftab : FunTable) (vname : String) (init body : Cmd)
    (env : TempEnv) (k : Cont) (s : State) :
    deepStep ftab (.eval (.var vname init body) env k s) =
      some (.eval init env (.varInit vname env body :: k) s) := by rfl

@[simp] theorem deepStep_eval_readVar (ftab : FunTable) (vname : String) (env : TempEnv)
    (k : Cont) (s : State) :
    deepStep ftab (.eval (.readVar vname) env k s) =
      match s.store vname with
      | none => some .failed
      | some val => some (.cont val k s) := by rfl

@[simp] theorem deepStep_eval_writeVar (ftab : FunTable) (vname : String) (e : Expr)
    (env : TempEnv) (k : Cont) (s : State) :
    deepStep ftab (.eval (.writeVar vname e) env k s) =
      match evalExpr env e with
      | none => some .failed
      | some val =>
        match s.store vname with
        | none => some .failed
        | some _ => some (.cont .unit k { s with store := s.store.set vname val }) := by rfl

@[simp] theorem deepStep_eval_alloc (ftab : FunTable) (n : ℕ) (e : Expr) (env : TempEnv)
    (k : Cont) (s : State) :
    deepStep ftab (.eval (.alloc n e) env k s) =
      match evalExpr env e with
      | none => some .failed
      | some val =>
        let b := s.heap.freshBlock
        some (.cont (.ptr (.addr b 0)) k
          { s with heap := s.heap.union (Heap.allocBlock b n val) }) := by rfl

@[simp] theorem deepStep_eval_readPtr (ftab : FunTable) (e : Expr) (env : TempEnv)
    (k : Cont) (s : State) :
    deepStep ftab (.eval (.readPtr e) env k s) =
      match evalExpr env e with
      | some (.ptr (.addr b off)) =>
        match s.heap.cells (b, off) with
        | none => some .failed
        | some val => some (.cont val k s)
      | _ => some .failed := by rfl

@[simp] theorem deepStep_eval_writePtr (ftab : FunTable) (e₁ e₂ : Expr) (env : TempEnv)
    (k : Cont) (s : State) :
    deepStep ftab (.eval (.writePtr e₁ e₂) env k s) =
      match evalExpr env e₁, evalExpr env e₂ with
      | some (.ptr (.addr b off)), some val =>
        match s.heap.cells (b, off) with
        | none => some .failed
        | some _ => some (.cont .unit k { s with heap := s.heap.writeCell (b, off) val })
      | _, _ => some .failed := by rfl

@[simp] theorem deepStep_eval_free (ftab : FunTable) (e : Expr) (env : TempEnv)
    (k : Cont) (s : State) :
    deepStep ftab (.eval (.free e) env k s) =
      match evalExpr env e with
      | some (.ptr (.addr b off)) =>
        if off = 0 then
          match s.heap.blocks b with
          | none => some .failed
          | some n =>
            if (List.range n).all (fun k' ↦ (s.heap.cells (b, k')).isSome) then
              some (.cont .unit k { s with heap := s.heap.freeBlock b n })
            else
              some .failed
        else
          some .failed
      | _ => some .failed := by rfl

/-- Characterization of transitions in `deepLTS`. -/
theorem deepLTS_tr_iff (ftab : FunTable) (cfg cfg' : DeepConfig) (μ : Unit) :
    (deepLTS ftab).Tr cfg μ cfg' ↔ deepStep ftab cfg = some cfg' := Iff.rfl

/-- `deepLTS` is deterministic: every configuration has at most one successor. -/
theorem deepLTS_deterministic (ftab : FunTable) {cfg cfg₁ cfg₂ : DeepConfig} {μ₁ μ₂ : Unit}
    (h₁ : (deepLTS ftab).Tr cfg μ₁ cfg₁) (h₂ : (deepLTS ftab).Tr cfg μ₂ cfg₂) :
    cfg₁ = cfg₂ := by
  have hEq : some cfg₁ = some cfg₂ := h₁.symm.trans h₂
  injection hEq

/-- Terminal configurations of `deepLTS` are exactly `.failed` and `.cont v [] s`. -/
theorem deepLTS_isTerminal_iff (ftab : FunTable) (cfg : DeepConfig) :
    (deepLTS ftab).IsTerminal cfg ↔ cfg = .failed ∨ ∃ v s, cfg = .cont v [] s := by
  constructor
  · intro hterm
    cases cfg with
    | failed => exact Or.inl rfl
    | cont v k s =>
      cases k with
      | nil => exact Or.inr ⟨v, s, rfl⟩
      | cons f k' =>
        exfalso
        have hnot : ∀ cfg', deepStep ftab (.cont v (f :: k') s) ≠ some cfg' :=
          fun cfg' h ↦ hterm () cfg' ((deepLTS_tr_iff ftab _ _ ()).mpr h)
        cases f with
        | bind _ _ _ | seq _ _ | varInit _ _ _ | varRestore _ _ => exact hnot _ rfl
        | whileCond _ _ _ =>
          cases v with
          | bool b => cases b <;> exact hnot _ rfl
          | unit | uint _ | ptr _ => exact hnot _ rfl
        | whileBody _ _ _ =>
          cases v with
          | unit => exact hnot _ rfl
          | bool _ | uint _ | ptr _ => exact hnot _ rfl
    | eval c env k s =>
      exfalso
      cases h : deepStep ftab (.eval c env k s) with
      | some cfg' => exact hterm () cfg' h
      | none =>
        cases c <;> simp only [deepStep] at h <;>
          repeat (first | cases h | split at h)
  · rintro (rfl | ⟨v, s, rfl⟩) μ cfg' htr
    · simp [deepLTS_tr_iff, deepStep] at htr
    · simp [deepLTS_tr_iff, deepStep] at htr

/-- Denotation of a single continuation frame. -/
public noncomputable def denoteContFrame (fenv : FunSem) : ContFrame → Val → Program State Val
  | .bind x env c₂, v => denoteCmd fenv (env.insert x v) c₂
  | .seq env c₂, _ => denoteCmd fenv env c₂
  | .whileCond env cond body, v =>
    match v with
    | .bool true =>
      seq (bind (denoteCmd fenv env body) expectUnit)
        (seq
          (whileProg
            (bind (denoteCmd fenv env cond) expectBool)
            (bind (denoteCmd fenv env body) expectUnit))
          (ret .unit))
    | .bool false => ret .unit
    | _ => fail
  | .whileBody env cond body, v =>
    match v with
    | .unit => denoteCmd fenv env (.whileLoop cond body)
    | _ => fail
  | .varInit vname env body, initVal =>
    fun s ↦
      let old := s.store vname
      (denoteCmd fenv env body { s with store := s.store.set vname initVal }).bind fun r ↦
        match r with
        | Option.none => Part.some Option.none
        | Option.some (a, s₂) =>
          Part.some (Option.some (a, { s₂ with store := s₂.store.update vname old }))
  | .varRestore vname old, v =>
    fun s ↦ Part.some (Option.some (v, { s with store := s.store.update vname old }))

/-- Denotation of a continuation stack `k : Cont`. -/
public noncomputable def denoteCont (fenv : FunSem) : Cont → Val → Program State Val
  | [], v => ret v
  | f :: k, v => bind (denoteContFrame fenv f v) (denoteCont fenv k)

/-- Denotation of an operational configuration `cfg : DeepConfig`. -/
public noncomputable def denoteConfig (ftab : FunTable) :
    DeepConfig → Part (Option (Val × State))
  | .eval c env k s =>
    bind (denoteCmd (denoteFunTable ftab) env c) (denoteCont (denoteFunTable ftab) k) s
  | .cont v k s => denoteCont (denoteFunTable ftab) k v s
  | .failed => Part.some Option.none

@[simp]
theorem denoteConfig_init (ftab : FunTable) (c : Cmd) (env : TempEnv) (s : State) :
    denoteConfig ftab (initDeepConfig c env s) = denoteCmd (denoteFunTable ftab) env c s := by
  simp [initDeepConfig, denoteConfig, denoteCont]

@[simp]
theorem denoteConfig_cont_nil (ftab : FunTable) (v : Val) (s : State) :
    denoteConfig ftab (.cont v [] s) = Part.some (Option.some (v, s)) := by
  simp [denoteConfig, denoteCont, ret_eval]

@[simp]
theorem denoteConfig_failed (ftab : FunTable) :
    denoteConfig ftab .failed = Part.some Option.none := by
  simp [denoteConfig]

private theorem bind_denoteCont_whileCond (fenv : FunSem) (env : TempEnv) (cond body : Cmd) :
    bind (denoteCmd fenv env cond) (denoteContFrame fenv (.whileCond env cond body)) =
      denoteCmd fenv env (.whileLoop cond body) := by
  rw [denoteCmd_whileLoop, whileProg_eq_unfold, ifProg_eq_bind, seq_eq_bind, bind_assoc,
    bind_assoc]
  congr 1
  funext v
  cases v with
  | bool b =>
    cases b
    · simp [denoteContFrame]
    · simp [denoteContFrame, seq_eq_bind, bind_assoc]
  | unit | uint _ | ptr _ =>
    simp [denoteContFrame]

private theorem bind_denoteCont_whileBody (fenv : FunSem) (env : TempEnv) (cond body : Cmd) :
    bind (denoteCmd fenv env body) (denoteContFrame fenv (.whileBody env cond body)) =
      seq (bind (denoteCmd fenv env body) expectUnit)
        (seq
          (whileProg
            (bind (denoteCmd fenv env cond) expectBool)
            (bind (denoteCmd fenv env body) expectUnit))
          (ret .unit)) := by
  rw [seq_eq_bind, bind_assoc]
  congr 1
  funext v
  cases v with
  | unit => simp [denoteContFrame]
  | bool _ | uint _ | ptr _ => simp [denoteContFrame]

private theorem bind_denoteCont_varRestore (fenv : FunSem) (vname : String) (env : TempEnv)
    (body : Cmd) (k : Cont) (initVal : Val) (s : State) :
    bind (denoteCmd fenv env body)
      (fun v ↦ bind (denoteContFrame fenv (.varRestore vname (s.store vname)) v)
        (denoteCont fenv k))
      { s with store := s.store.set vname initVal } =
    bind (denoteContFrame fenv (.varInit vname env body) initVal) (denoteCont fenv k) s := by
  apply Part.ext
  intro r
  simp only [bind_eval, denoteContFrame, Part.mem_bind_iff]
  constructor
  · rintro ⟨r₀, hr₀, hr₁⟩
    cases r₀ with
    | none =>
      simp only [Part.mem_some_iff] at hr₁
      exact ⟨Option.none, ⟨Option.none, hr₀, Part.mem_some _⟩, by simp [hr₁]⟩
    | some p =>
      rcases p with ⟨a, s₂⟩
      simp only [Part.bind_some] at hr₁
      exact ⟨Option.some (a, { s₂ with store := s₂.store.update vname (s.store vname) }),
        ⟨Option.some (a, s₂), hr₀, Part.mem_some _⟩, hr₁⟩
  · rintro ⟨r₁, ⟨r₀, hr₀, hr₁⟩, hr₂⟩
    cases r₀ with
    | none =>
      simp only [Part.mem_some_iff] at hr₁
      subst hr₁
      simp only [Part.mem_some_iff] at hr₂
      exact ⟨Option.none, hr₀, by simp [hr₂]⟩
    | some p =>
      rcases p with ⟨a, s₂⟩
      simp only [Part.mem_some_iff] at hr₁
      subst hr₁
      exact ⟨Option.some (a, s₂), hr₀, by simpa using hr₂⟩

/-- Single-step denotation preservation (`main.tex:619-620`: "evaluation of the operational
semantics preserves denotation"): every transition in `deepLTS ftab` preserves `denoteConfig`. -/
theorem deepLTS_step_preserves_denote (ftab : FunTable)
    {cfg cfg' : DeepConfig} {μ : Unit}
    (h : (deepLTS ftab).Tr cfg μ cfg') :
    denoteConfig ftab cfg' = denoteConfig ftab cfg := by
  rw [deepLTS_tr_iff] at h
  cases cfg with
  | failed => simp [deepStep] at h
  | cont v k s =>
    cases k with
    | nil => simp [deepStep] at h
    | cons frame k =>
      cases frame with
      | bind x env c₂ =>
        simp only [deepStep, Option.some.injEq] at h
        subst h
        rfl
      | seq env c₂ =>
        simp only [deepStep, Option.some.injEq] at h
        subst h
        rfl
      | whileCond env cond body =>
        cases v with
        | bool b =>
          cases b
          · simp only [deepStep, Option.some.injEq] at h
            subst h
            simp [denoteConfig, denoteCont, denoteContFrame]
          · simp only [deepStep, Option.some.injEq] at h
            subst h
            simp only [denoteConfig, denoteCont]
            rw [← bind_assoc, bind_denoteCont_whileBody]
            rfl
        | unit | uint _ | ptr _ =>
          simp only [deepStep, Option.some.injEq] at h
          subst h
          simp [denoteConfig, denoteCont, denoteContFrame, fail_eval]
      | whileBody env cond body =>
        cases v with
        | unit =>
          simp only [deepStep, Option.some.injEq] at h
          subst h
          rfl
        | bool _ | uint _ | ptr _ =>
          simp only [deepStep, Option.some.injEq] at h
          subst h
          simp [denoteConfig, denoteCont, denoteContFrame, fail_eval]
      | varInit vname env body =>
        simp only [deepStep, Option.some.injEq] at h
        subst h
        exact bind_denoteCont_varRestore (denoteFunTable ftab) vname env body k v s
      | varRestore vname old =>
        simp only [deepStep, Option.some.injEq] at h
        subst h
        simp [denoteConfig, denoteCont, denoteContFrame, bind_eval]
  | eval c env k s =>
    cases c with
    | ret e =>
      simp only [deepStep] at h
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [denoteConfig, evalExprProg_eq, he, fail_eval]
      | some v =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [denoteConfig, evalExprProg_eq, he]
    | bind x c₁ c₂ =>
      simp only [deepStep, Option.some.injEq] at h
      subst h
      simp only [denoteConfig, denoteCmd_bind, denoteCont, denoteContFrame]
      rw [bind_assoc]
    | seq c₁ c₂ =>
      simp only [deepStep, Option.some.injEq] at h
      subst h
      simp only [denoteConfig, denoteCmd_seq, seq_eq_bind, denoteCont, denoteContFrame]
      rw [bind_assoc]
    | call f args =>
      simp only [deepStep] at h
      cases he : evalExprs env args with
      | none =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [denoteConfig, he, fail_eval]
      | some vs =>
        simp only [he] at h
        have hunf : denoteFunTable ftab f vs = funTableStep ftab (denoteFunTable ftab) f vs :=
          congrFun (congrFun (denoteFunTable_eq_unfold ftab).symm f) vs
        cases hf : ftab f with
        | none =>
          simp only [hf, Option.some.injEq] at h
          subst h
          simp [denoteConfig, he, hunf, funTableStep_apply, hf, fail_eval]
        | some p =>
          rcases p with ⟨params, body⟩
          simp only [hf] at h
          cases hp : TempEnv.ofParams params vs with
          | none =>
            simp only [hp, Option.some.injEq] at h
            subst h
            simp [denoteConfig, he, hunf, funTableStep_apply, hf, hp, fail_eval]
          | some calleeEnv =>
            simp only [hp, Option.some.injEq] at h
            subst h
            simp [denoteConfig, he, hunf, funTableStep_apply, hf, hp]
    | ite e c₁ c₂ =>
      simp only [deepStep] at h
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [denoteConfig, he, fail_eval]
      | some v =>
        cases v with
        | bool b =>
          cases b
          · simp only [he, Option.some.injEq] at h
            subst h
            simp [denoteConfig, he]
          · simp only [he, Option.some.injEq] at h
            subst h
            simp [denoteConfig, he]
        | unit | uint _ | ptr _ =>
          simp only [he, Option.some.injEq] at h
          subst h
          simp [denoteConfig, he, fail_eval]
    | whileLoop cond body =>
      simp only [deepStep, Option.some.injEq] at h
      subst h
      simp only [denoteConfig, denoteCont]
      rw [← bind_assoc, bind_denoteCont_whileCond]
    | var vname init body =>
      simp only [deepStep, Option.some.injEq] at h
      subst h
      have hv : varBind vname (denoteCmd (denoteFunTable ftab) env init)
          (denoteCmd (denoteFunTable ftab) env body) =
          bind (denoteCmd (denoteFunTable ftab) env init)
            (denoteContFrame (denoteFunTable ftab) (.varInit vname env body)) := by
        funext s'
        rw [varBind_eval]
        congr 1; funext x; funext s₀
        simp only [denoteContFrame]; congr 1; funext r; cases r <;> rfl
      simp only [denoteConfig, denoteCmd_var, hv, denoteCont, bind_assoc]
    | readVar vname =>
      simp only [deepStep] at h
      cases hv : s.store vname with
      | none =>
        simp only [hv, Option.some.injEq] at h
        subst h
        simp [denoteConfig, readVar_eval, bind_eval, hv]
      | some val =>
        simp only [hv, Option.some.injEq] at h
        subst h
        simp [denoteConfig, readVar_eval, bind_eval, hv]
    | writeVar vname e =>
      simp only [deepStep] at h
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [denoteConfig, he, fail_eval]
      | some val =>
        simp only [he] at h
        cases hv : s.store vname with
        | none =>
          simp only [hv, Option.some.injEq] at h
          subst h
          simp [denoteConfig, he, seq_eq_bind, writeVar_eval, bind_eval, hv]
        | some old =>
          simp only [hv, Option.some.injEq] at h
          subst h
          simp [denoteConfig, he, seq_eq_bind, writeVar_eval, bind_eval, ret_eval, hv]
    | alloc n e =>
      simp only [deepStep] at h
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [denoteConfig, he, fail_eval]
      | some val =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [denoteConfig, he, bind_eval, alloc_eq, ret_eval]
    | readPtr e =>
      simp only [deepStep] at h
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [denoteConfig, he, fail_eval]
      | some v =>
        cases v with
        | ptr p =>
          cases p with
          | null =>
            simp only [he, Option.some.injEq] at h
            subst h
            simp [denoteConfig, he, fail_eval]
          | addr b off =>
            simp only [he] at h
            cases hc : s.heap.cells (b, off) with
            | none =>
              simp only [hc, Option.some.injEq] at h
              subst h
              simp [denoteConfig, he, readPtr_eval, bind_eval, hc]
            | some val =>
              simp only [hc, Option.some.injEq] at h
              subst h
              simp [denoteConfig, he, readPtr_eval, bind_eval, hc]
        | unit | bool _ | uint _ =>
          simp only [he, Option.some.injEq] at h
          subst h
          simp [denoteConfig, he, fail_eval]
    | writePtr e₁ e₂ =>
      simp only [deepStep] at h
      cases he₁ : evalExpr env e₁ with
      | none =>
        simp only [he₁, Option.some.injEq] at h
        subst h
        simp [denoteConfig, he₁, fail_eval]
      | some v₁ =>
        cases he₂ : evalExpr env e₂ with
        | none =>
          simp only [he₁, he₂] at h
          cases v₁ with
          | ptr p =>
            cases p <;> simp only [Option.some.injEq] at h <;> subst h <;>
              simp [denoteConfig, he₁, he₂, fail_eval]
          | unit | bool _ | uint _ =>
            simp only [Option.some.injEq] at h
            subst h
            simp [denoteConfig, he₁, he₂, fail_eval]
        | some v₂ =>
          cases v₁ with
          | ptr p =>
            cases p with
            | null =>
              simp only [he₁, he₂, Option.some.injEq] at h
              subst h
              simp [denoteConfig, he₁, he₂, fail_eval]
            | addr b off =>
              simp only [he₁, he₂] at h
              cases hc : s.heap.cells (b, off) with
              | none =>
                simp only [hc, Option.some.injEq] at h
                subst h
                simp [denoteConfig, he₁, he₂, seq_eq_bind, writePtr_eval, bind_eval, hc]
              | some old =>
                simp only [hc, Option.some.injEq] at h
                subst h
                simp [denoteConfig, he₁, he₂, seq_eq_bind, writePtr_eval, bind_eval, ret_eval, hc]
          | unit | bool _ | uint _ =>
            simp only [he₁, he₂, Option.some.injEq] at h
            subst h
            simp [denoteConfig, he₁, he₂, fail_eval]
    | free e =>
      simp only [deepStep] at h
      cases he : evalExpr env e with
      | none =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [denoteConfig, he, fail_eval]
      | some v =>
        cases v with
        | ptr p =>
          cases p with
          | null =>
            simp only [he, Option.some.injEq] at h
            subst h
            simp [denoteConfig, he, fail_eval]
          | addr b off =>
            simp only [he] at h
            by_cases hoff : off = 0
            · simp only [hoff, ↓reduceIte] at h
              cases hb : s.heap.blocks b with
              | none =>
                simp only [hb, Option.some.injEq] at h
                subst h
                simp [denoteConfig, he, seq_eq_bind, free_eval, bind_eval, hoff, hb]
              | some n =>
                simp only [hb] at h
                by_cases hall : (List.range n).all (fun k' ↦ (s.heap.cells (b, k')).isSome) = true
                · simp only [hall, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp [denoteConfig, he, seq_eq_bind, free_eval, bind_eval, ret_eval, hoff, hb,
                    hall]
                · simp only [hall, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp [denoteConfig, he, seq_eq_bind, free_eval, bind_eval, hoff, hb, hall]
            · simp only [hoff, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp [denoteConfig, he, seq_eq_bind, free_eval, bind_eval, hoff]
        | unit | bool _ | uint _ =>
          simp only [he, Option.some.injEq] at h
          subst h
          simp [denoteConfig, he, fail_eval]

/-- Multi-step denotation preservation across any `Cslib.LTS.MTr` trace in `deepLTS`. -/
theorem deepLTS_mtr_preserves_denote (ftab : FunTable)
    {cfg cfg' : DeepConfig} {μs : List Unit}
    (h : (deepLTS ftab).MTr cfg μs cfg') :
    denoteConfig ftab cfg' = denoteConfig ftab cfg := by
  induction h with
  | refl => rfl
  | stepL htr _ ih => exact ih.trans (deepLTS_step_preserves_denote ftab htr)

/-- Operational adequacy invariant for a function-table approximation `fenv`: every finite
denotational outcome of `fenv` is matched by a finite `deepLTS.MTr` execution from `call`. -/
private def FunSemAdequate (ftab : FunTable) (fenv : FunSem) : Prop :=
  ∀ (f : String) (vs : List Val) (k : Cont) (s : State) (r : Option (Val × State)),
    r ∈ fenv f vs s →
    match ftab f with
    | none => r = Option.none
    | some (params, body) =>
      match TempEnv.ofParams params vs with
      | none => r = Option.none
      | some calleeEnv =>
        match r with
        | Option.none => ∃ μs, (deepLTS ftab).MTr (.eval body calleeEnv k s) μs .failed
        | Option.some (v, s') =>
          ∃ μs, (deepLTS ftab).MTr (.eval body calleeEnv k s) μs (.cont v k s')

/-- Inner structural completeness: for any operationally adequate `fenv`, every outcome in
`denoteCmd fenv env c s` is reached by a finite `deepLTS.MTr` trace for any continuation `k`. -/
private theorem denoteCmd_complete_of_adequate (ftab : FunTable) (fenv : FunSem)
    (hadeq : FunSemAdequate ftab fenv) (c : Cmd) :
    ∀ (env : TempEnv) (k : Cont) (s : State) (r : Option (Val × State)),
      r ∈ denoteCmd fenv env c s →
      match r with
      | Option.none => ∃ μs, (deepLTS ftab).MTr (.eval c env k s) μs .failed
      | Option.some (v, s') => ∃ μs, (deepLTS ftab).MTr (.eval c env k s) μs (.cont v k s') := by
  induction c with
  | ret e =>
    intro env k s r hr
    cases he : evalExpr env e with
    | none =>
      simp only [denoteCmd_ret, evalExprProg_eq, he, fail_eval, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
    | some v =>
      simp only [denoteCmd_ret, evalExprProg_eq, he, ret_eval, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
  | bind x c₁ c₂ ih₁ ih₂ =>
    intro env k s r hr
    rw [denoteCmd_bind, mem_bind_iff] at hr
    have hstep0 : (deepLTS ftab).Tr (.eval (.bind x c₁ c₂) env k s) ()
        (.eval c₁ env (.bind x env c₂ :: k) s) := by
      simp [deepLTS_tr_iff, deepStep]
    rcases hr with ⟨rfl, hnone⟩ | ⟨v₁, s₁, hsome, hr₂⟩
    · obtain ⟨μs, hm⟩ := ih₁ env (.bind x env c₂ :: k) s Option.none hnone
      exact ⟨() :: μs, .stepL hstep0 hm⟩
    · obtain ⟨μs₁, hm₁⟩ := ih₁ env (.bind x env c₂ :: k) s (Option.some (v₁, s₁)) hsome
      have hpop : (deepLTS ftab).Tr (.cont v₁ (.bind x env c₂ :: k) s₁) ()
          (.eval c₂ (env.insert x v₁) k s₁) := by
        simp [deepLTS_tr_iff, deepStep]
      cases r with
      | none =>
        obtain ⟨μs₂, hm₂⟩ := ih₂ (env.insert x v₁) k s₁ Option.none hr₂
        exact ⟨() :: (μs₁ ++ () :: μs₂), .stepL hstep0 (hm₁.comp _ (.stepL hpop hm₂))⟩
      | some p =>
        rcases p with ⟨v₂, s₂⟩
        obtain ⟨μs₂, hm₂⟩ := ih₂ (env.insert x v₁) k s₁ (Option.some (v₂, s₂)) hr₂
        exact ⟨() :: (μs₁ ++ () :: μs₂), .stepL hstep0 (hm₁.comp _ (.stepL hpop hm₂))⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    intro env k s r hr
    rw [denoteCmd_seq, seq_eq_bind, mem_bind_iff] at hr
    have hstep0 : (deepLTS ftab).Tr (.eval (.seq c₁ c₂) env k s) ()
        (.eval c₁ env (.seq env c₂ :: k) s) := by
      simp [deepLTS_tr_iff, deepStep]
    rcases hr with ⟨rfl, hnone⟩ | ⟨v₁, s₁, hsome, hr₂⟩
    · obtain ⟨μs, hm⟩ := ih₁ env (.seq env c₂ :: k) s Option.none hnone
      exact ⟨() :: μs, .stepL hstep0 hm⟩
    · obtain ⟨μs₁, hm₁⟩ := ih₁ env (.seq env c₂ :: k) s (Option.some (v₁, s₁)) hsome
      have hpop : (deepLTS ftab).Tr (.cont v₁ (.seq env c₂ :: k) s₁) ()
          (.eval c₂ env k s₁) := by
        simp [deepLTS_tr_iff, deepStep]
      cases r with
      | none =>
        obtain ⟨μs₂, hm₂⟩ := ih₂ env k s₁ Option.none hr₂
        exact ⟨() :: (μs₁ ++ () :: μs₂), .stepL hstep0 (hm₁.comp _ (.stepL hpop hm₂))⟩
      | some p =>
        rcases p with ⟨v₂, s₂⟩
        obtain ⟨μs₂, hm₂⟩ := ih₂ env k s₁ (Option.some (v₂, s₂)) hr₂
        exact ⟨() :: (μs₁ ++ () :: μs₂), .stepL hstep0 (hm₁.comp _ (.stepL hpop hm₂))⟩
  | call f args =>
    intro env k s r hr
    cases he : evalExprs env args with
    | none =>
      simp only [denoteCmd_call, he, fail_eval, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
    | some vs =>
      simp only [denoteCmd_call, he] at hr
      have h := hadeq f vs k s r hr
      cases hf : ftab f with
      | none =>
        simp only [hf] at h
        subst h
        exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he, hf])⟩
      | some p =>
        rcases p with ⟨params, body⟩
        simp only [hf] at h
        cases hp : TempEnv.ofParams params vs with
        | none =>
          simp only [hp] at h
          subst h
          exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he, hf, hp])⟩
        | some calleeEnv =>
          simp only [hp] at h
          have hstep0 : (deepLTS ftab).Tr (.eval (.call f args) env k s) ()
              (.eval body calleeEnv k s) := by
            simp [deepLTS_tr_iff, deepStep, he, hf, hp]
          cases r with
          | none =>
            rcases h with ⟨μs, hm⟩
            exact ⟨() :: μs, .stepL hstep0 hm⟩
          | some q =>
            rcases q with ⟨v', s'⟩
            rcases h with ⟨μs, hm⟩
            exact ⟨() :: μs, .stepL hstep0 hm⟩
  | ite e c₁ c₂ ih₁ ih₂ =>
    intro env k s r hr
    cases he : evalExpr env e with
    | none =>
      simp only [denoteCmd_ite, he, fail_eval, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
    | some v =>
      cases v with
      | bool b =>
        cases b
        · simp only [denoteCmd_ite, he] at hr
          have hstep0 : (deepLTS ftab).Tr (.eval (.ite e c₁ c₂) env k s) ()
              (.eval c₂ env k s) := by
            simp [deepLTS_tr_iff, deepStep, he]
          cases r with
          | none =>
            obtain ⟨μs, hm⟩ := ih₂ env k s Option.none hr
            exact ⟨() :: μs, .stepL hstep0 hm⟩
          | some p =>
            rcases p with ⟨v', s'⟩
            obtain ⟨μs, hm⟩ := ih₂ env k s (Option.some (v', s')) hr
            exact ⟨() :: μs, .stepL hstep0 hm⟩
        · simp only [denoteCmd_ite, he] at hr
          have hstep0 : (deepLTS ftab).Tr (.eval (.ite e c₁ c₂) env k s) ()
              (.eval c₁ env k s) := by
            simp [deepLTS_tr_iff, deepStep, he]
          cases r with
          | none =>
            obtain ⟨μs, hm⟩ := ih₁ env k s Option.none hr
            exact ⟨() :: μs, .stepL hstep0 hm⟩
          | some p =>
            rcases p with ⟨v', s'⟩
            obtain ⟨μs, hm⟩ := ih₁ env k s (Option.some (v', s')) hr
            exact ⟨() :: μs, .stepL hstep0 hm⟩
      | unit | uint _ | ptr _ =>
        simp only [denoteCmd_ite, he, fail_eval, Part.mem_some_iff] at hr
        subst hr
        exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
  | whileLoop cond body ihc ihb =>
    intro env k s r hr
    rw [denoteCmd_whileLoop, seq_eq_bind, mem_bind_iff] at hr
    have hiter : ∀ (n : ℕ) (s₀ : State) (r₀ : Option (Unit × State)),
        r₀ ∈ whileIter (bind (denoteCmd fenv env cond) expectBool)
          (bind (denoteCmd fenv env body) expectUnit) n s₀ →
        match r₀ with
        | Option.none => ∃ μs, (deepLTS ftab).MTr (.eval (.whileLoop cond body) env k s₀) μs .failed
        | Option.some (_, s') =>
          ∃ μs, (deepLTS ftab).MTr (.eval (.whileLoop cond body) env k s₀) μs
            (.cont .unit k s') := by
      intro n
      induction n with
      | zero =>
        intro _ _ h0
        rw [whileIter_zero] at h0
        exact False.elim h0.1
      | succ n ih =>
        intro s₀ r₀ hn
        rw [whileIter_succ, whileStep_eq, ifProg_eq_bind, mem_bind_iff] at hn
        have hstep0 : (deepLTS ftab).Tr (.eval (.whileLoop cond body) env k s₀) ()
            (.eval cond env (.whileCond env cond body :: k) s₀) := by
          simp [deepLTS_tr_iff, deepStep]
        rcases hn with ⟨rfl, hc_none⟩ | ⟨b, s₁, hcb, hbranch⟩
        · rw [mem_bind_iff] at hc_none
          rcases hc_none with ⟨_, hc_fail⟩ | ⟨v, s₁, hcs, hexp⟩
          · obtain ⟨μs, hm⟩ := ihc env (.whileCond env cond body :: k) s₀ Option.none hc_fail
            exact ⟨() :: μs, .stepL hstep0 hm⟩
          · obtain ⟨μs, hm⟩ := ihc env (.whileCond env cond body :: k) s₀ (Option.some (v, s₁)) hcs
            cases v with
            | bool _ => simp at hexp
            | unit =>
              have hfail : (deepLTS ftab).Tr (.cont .unit (.whileCond env cond body :: k) s₁) ()
                  .failed := by
                simp [deepLTS_tr_iff, deepStep]
              exact ⟨() :: (μs ++ [()]), .stepL hstep0 (hm.stepR _ hfail)⟩
            | uint n =>
              have hfail : (deepLTS ftab).Tr (.cont (.uint n) (.whileCond env cond body :: k) s₁) ()
                  .failed := by
                simp [deepLTS_tr_iff, deepStep]
              exact ⟨() :: (μs ++ [()]), .stepL hstep0 (hm.stepR _ hfail)⟩
            | ptr p =>
              have hfail : (deepLTS ftab).Tr (.cont (.ptr p) (.whileCond env cond body :: k) s₁) ()
                  .failed := by
                simp [deepLTS_tr_iff, deepStep]
              exact ⟨() :: (μs ++ [()]), .stepL hstep0 (hm.stepR _ hfail)⟩
        · rw [mem_bind_iff] at hcb
          rcases hcb with ⟨hEq, _⟩ | ⟨v, s₁', hcs, hexp⟩
          · cases hEq
          · cases v with
            | bool b' =>
              simp only [expectBool_bool, ret_eval, Part.mem_some_iff, Option.some.injEq,
                Prod.mk.injEq] at hexp
              rcases hexp with ⟨rfl, rfl⟩
              obtain ⟨μs₁, hm₁⟩ :=
                ihc env (.whileCond env cond body :: k) s₀ (Option.some (.bool b, s₁)) hcs
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte, ret_eval, Part.mem_some_iff] at hbranch
                subst hbranch
                have hexit : (deepLTS ftab).Tr (.cont (.bool false) (.whileCond env cond body :: k)
                    s₁) () (.cont .unit k s₁) := by
                  simp [deepLTS_tr_iff, deepStep]
                exact ⟨() :: (μs₁ ++ [()]), .stepL hstep0 (hm₁.stepR _ hexit)⟩
              · simp only [↓reduceIte, seq_eq_bind, mem_bind_iff] at hbranch
                have henter : (deepLTS ftab).Tr (.cont (.bool true) (.whileCond env cond body :: k)
                    s₁) () (.eval body env (.whileBody env cond body :: k) s₁) := by
                  simp [deepLTS_tr_iff, deepStep]
                rcases hbranch with ⟨rfl, hb_none⟩ | ⟨_, s₂, hbs, htail⟩
                · rcases hb_none with ⟨_, hb_fail⟩ | ⟨vb, s₂, hbs, hexpu⟩
                  · obtain ⟨μs₂, hm₂⟩ :=
                      ihb env (.whileBody env cond body :: k) s₁ Option.none hb_fail
                    exact ⟨() :: (μs₁ ++ () :: μs₂), .stepL hstep0 (hm₁.comp _ (.stepL henter hm₂))⟩
                  · obtain ⟨μs₂, hm₂⟩ :=
                      ihb env (.whileBody env cond body :: k) s₁ (Option.some (vb, s₂)) hbs
                    cases vb with
                    | unit => simp at hexpu
                    | bool b₀ =>
                      have hfail : (deepLTS ftab).Tr
                          (.cont (.bool b₀) (.whileBody env cond body :: k) s₂) () .failed := by
                        simp [deepLTS_tr_iff, deepStep]
                      exact ⟨() :: (μs₁ ++ () :: (μs₂ ++ [()])),
                        .stepL hstep0 (hm₁.comp _ (.stepL henter (hm₂.stepR _ hfail)))⟩
                    | uint n₀ =>
                      have hfail : (deepLTS ftab).Tr
                          (.cont (.uint n₀) (.whileBody env cond body :: k) s₂) () .failed := by
                        simp [deepLTS_tr_iff, deepStep]
                      exact ⟨() :: (μs₁ ++ () :: (μs₂ ++ [()])),
                        .stepL hstep0 (hm₁.comp _ (.stepL henter (hm₂.stepR _ hfail)))⟩
                    | ptr p₀ =>
                      have hfail : (deepLTS ftab).Tr
                          (.cont (.ptr p₀) (.whileBody env cond body :: k) s₂) () .failed := by
                        simp [deepLTS_tr_iff, deepStep]
                      exact ⟨() :: (μs₁ ++ () :: (μs₂ ++ [()])),
                        .stepL hstep0 (hm₁.comp _ (.stepL henter (hm₂.stepR _ hfail)))⟩
                · rcases hbs with ⟨hEq, _⟩ | ⟨vb, s₂', hbs', hexpu⟩
                  · cases hEq
                  · cases vb with
                    | unit =>
                      simp only [expectUnit_unit, ret_eval, Part.mem_some_iff, Option.some.injEq,
                        Prod.mk.injEq] at hexpu
                      rcases hexpu with ⟨_, rfl⟩
                      obtain ⟨μs₂, hm₂⟩ :=
                        ihb env (.whileBody env cond body :: k) s₁ (Option.some (.unit, s₂)) hbs'
                      have hloop_back : (deepLTS ftab).Tr
                          (.cont .unit (.whileBody env cond body :: k) s₂) ()
                          (.eval (.whileLoop cond body) env k s₂) := by
                        simp [deepLTS_tr_iff, deepStep]
                      cases r₀ with
                      | none =>
                        obtain ⟨μs₃, hm₃⟩ := ih s₂ Option.none htail
                        exact ⟨() :: (μs₁ ++ () :: (μs₂ ++ () :: μs₃)),
                          .stepL hstep0 (hm₁.comp _ (.stepL henter (hm₂.comp _
                            (.stepL hloop_back hm₃))))⟩
                      | some p =>
                        rcases p with ⟨u, s'⟩
                        obtain ⟨μs₃, hm₃⟩ := ih s₂ (Option.some (u, s')) htail
                        exact ⟨() :: (μs₁ ++ () :: (μs₂ ++ () :: μs₃)),
                          .stepL hstep0 (hm₁.comp _ (.stepL henter (hm₂.comp _
                            (.stepL hloop_back hm₃))))⟩
                    | bool _ | uint _ | ptr _ => simp at hexpu
            | unit | uint _ | ptr _ => simp at hexp
    rcases hr with ⟨rfl, hnone⟩ | ⟨u, s', hsome, hr'⟩
    · rw [whileProg_mem_iff_exists_iter] at hnone
      rcases hnone with ⟨n, hn⟩
      exact hiter n s Option.none hn
    · simp only [ret_eval, Part.mem_some_iff] at hr'
      subst hr'
      rw [whileProg_mem_iff_exists_iter] at hsome
      rcases hsome with ⟨n, hn⟩
      exact hiter n s (Option.some (u, s')) hn
  | var vname init body ihi ihb =>
    intro env k s r hr
    rw [denoteCmd_var, varBind_eval, mem_bind_iff] at hr
    have hstep0 : (deepLTS ftab).Tr (.eval (.var vname init body) env k s) ()
        (.eval init env (.varInit vname env body :: k) s) := by
      simp [deepLTS_tr_iff, deepStep]
    rcases hr with ⟨rfl, hnone⟩ | ⟨initVal, s₁, hsi, hrb⟩
    · obtain ⟨μs, hm⟩ := ihi env (.varInit vname env body :: k) s Option.none hnone
      exact ⟨() :: μs, .stepL hstep0 hm⟩
    · obtain ⟨μs₁, hm₁⟩ := ihi env (.varInit vname env body :: k) s (Option.some (initVal, s₁)) hsi
      have hpop : (deepLTS ftab).Tr (.cont initVal (.varInit vname env body :: k) s₁) ()
          (.eval body env (.varRestore vname (s₁.store vname) :: k)
            { s₁ with store := s₁.store.set vname initVal }) := by
        simp [deepLTS_tr_iff, deepStep]
      simp only [Part.mem_bind_iff] at hrb
      rcases hrb with ⟨r₀, hr₀, hr₁⟩
      cases r₀ with
      | none =>
        simp only [Part.mem_some_iff] at hr₁
        subst hr₁
        obtain ⟨μs₂, hm₂⟩ := ihb env (.varRestore vname (s₁.store vname) :: k)
          { s₁ with store := s₁.store.set vname initVal } Option.none hr₀
        exact ⟨() :: (μs₁ ++ () :: μs₂), .stepL hstep0 (hm₁.comp _ (.stepL hpop hm₂))⟩
      | some p =>
        rcases p with ⟨v', s₂⟩
        simp only [Part.mem_some_iff] at hr₁
        subst hr₁
        obtain ⟨μs₂, hm₂⟩ := ihb env (.varRestore vname (s₁.store vname) :: k)
          { s₁ with store := s₁.store.set vname initVal } (Option.some (v', s₂)) hr₀
        have hrest : (deepLTS ftab).Tr (.cont v' (.varRestore vname (s₁.store vname) :: k) s₂) ()
            (.cont v' k { s₂ with store := s₂.store.update vname (s₁.store vname) }) := by
          simp [deepLTS_tr_iff, deepStep]
        exact ⟨() :: (μs₁ ++ () :: (μs₂ ++ [()])),
          .stepL hstep0 (hm₁.comp _ (.stepL hpop (hm₂.stepR _ hrest)))⟩
  | readVar vname =>
    intro env k s r hr
    cases hv : s.store vname with
    | none =>
      simp only [denoteCmd_readVar, readVar_eval, hv, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, hv])⟩
    | some val =>
      simp only [denoteCmd_readVar, readVar_eval, hv, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, hv])⟩
  | writeVar vname e =>
    intro env k s r hr
    cases he : evalExpr env e with
    | none =>
      simp only [denoteCmd_writeVar, he, fail_eval, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
    | some val =>
      cases hv : s.store vname with
      | none =>
        simp only [denoteCmd_writeVar, he, seq_eq_bind, writeVar_eval, bind_eval, hv,
          Part.bind_some, Part.mem_some_iff] at hr
        subst hr
        exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he, hv])⟩
      | some old =>
        simp only [denoteCmd_writeVar, he, seq_eq_bind, writeVar_eval, bind_eval, ret_eval, hv,
          Part.bind_some, Part.mem_some_iff] at hr
        subst hr
        exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he, hv])⟩
  | alloc n e =>
    intro env k s r hr
    cases he : evalExpr env e with
    | none =>
      simp only [denoteCmd_alloc, he, fail_eval, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
    | some val =>
      simp only [denoteCmd_alloc, he, bind_eval, alloc_eq, ret_eval, Part.bind_some,
        Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
  | readPtr e =>
    intro env k s r hr
    cases he : evalExpr env e with
    | none =>
      simp only [denoteCmd_readPtr, he, fail_eval, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
    | some v =>
      cases v with
      | ptr p =>
        cases p with
        | null =>
          simp only [denoteCmd_readPtr, he, readPtr_null_eq_fail, fail_eval,
            Part.mem_some_iff] at hr
          subst hr
          exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
        | addr b off =>
          cases hc : s.heap.cells (b, off) with
          | none =>
            simp only [denoteCmd_readPtr, he, readPtr_eval, hc, Part.mem_some_iff] at hr
            subst hr
            exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he, hc])⟩
          | some val =>
            simp only [denoteCmd_readPtr, he, readPtr_eval, hc, Part.mem_some_iff] at hr
            subst hr
            exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he, hc])⟩
      | unit | bool _ | uint _ =>
        simp only [denoteCmd_readPtr, he, fail_eval, Part.mem_some_iff] at hr
        subst hr
        exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
  | writePtr e₁ e₂ =>
    intro env k s r hr
    cases he₁ : evalExpr env e₁ with
    | none =>
      simp only [denoteCmd_writePtr, he₁, fail_eval, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he₁])⟩
    | some v₁ =>
      cases he₂ : evalExpr env e₂ with
      | none =>
        cases v₁ with
        | ptr p =>
          cases p <;>
            (simp only [denoteCmd_writePtr, he₁, he₂, fail_eval, Part.mem_some_iff] at hr; subst hr;
              exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he₁, he₂])⟩)
        | unit | bool _ | uint _ =>
          simp only [denoteCmd_writePtr, he₁, he₂, fail_eval, Part.mem_some_iff] at hr
          subst hr
          exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he₁, he₂])⟩
      | some v₂ =>
        cases v₁ with
        | ptr p =>
          cases p with
          | null =>
            simp only [denoteCmd_writePtr, he₁, he₂, writePtr_null_eq_fail, seq_fail_left,
              fail_eval, Part.mem_some_iff] at hr
            subst hr
            exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he₁, he₂])⟩
          | addr b off =>
            cases hc : s.heap.cells (b, off) with
            | none =>
              simp only [denoteCmd_writePtr, he₁, he₂, seq_eq_bind, writePtr_eval, bind_eval, hc,
                Part.bind_some, Part.mem_some_iff] at hr
              subst hr
              exact ⟨[()], .single (deepLTS ftab)
                (by simp [deepLTS_tr_iff, deepStep, he₁, he₂, hc])⟩
            | some old =>
              simp only [denoteCmd_writePtr, he₁, he₂, seq_eq_bind, writePtr_eval, bind_eval,
                ret_eval, hc, Part.bind_some, Part.mem_some_iff] at hr
              subst hr
              exact ⟨[()], .single (deepLTS ftab)
                (by simp [deepLTS_tr_iff, deepStep, he₁, he₂, hc])⟩
        | unit | bool _ | uint _ =>
          simp only [denoteCmd_writePtr, he₁, he₂, fail_eval, Part.mem_some_iff] at hr
          subst hr
          exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he₁, he₂])⟩
  | free e =>
    intro env k s r hr
    cases he : evalExpr env e with
    | none =>
      simp only [denoteCmd_free, he, fail_eval, Part.mem_some_iff] at hr
      subst hr
      exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
    | some v =>
      cases v with
      | ptr p =>
        cases p with
        | null =>
          simp only [denoteCmd_free, he, free_null_eq_fail, seq_fail_left, fail_eval,
            Part.mem_some_iff] at hr
          subst hr
          exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩
        | addr b off =>
          by_cases hoff : off = 0
          · cases hb : s.heap.blocks b with
            | none =>
              simp only [denoteCmd_free, he, seq_eq_bind, free_eval, bind_eval, hoff, ↓reduceIte,
                hb, Part.bind_some, Part.mem_some_iff] at hr
              subst hr
              exact ⟨[()], .single (deepLTS ftab)
                (by simp [deepLTS_tr_iff, deepStep, he, hoff, hb])⟩
            | some n =>
              by_cases hall : (List.range n).all (fun k' ↦ (s.heap.cells (b, k')).isSome) = true
              · simp only [denoteCmd_free, he, seq_eq_bind, free_eval, bind_eval, ret_eval, hoff,
                  ↓reduceIte, hb, hall, Part.bind_some, Part.mem_some_iff] at hr
                subst hr
                exact ⟨[()], .single (deepLTS ftab)
                  (by simp [deepLTS_tr_iff, deepStep, he, hoff, hb, hall])⟩
              · simp only [denoteCmd_free, he, seq_eq_bind, free_eval, bind_eval, hoff, ↓reduceIte,
                  hb, hall, Bool.false_eq_true, Part.bind_some, Part.mem_some_iff] at hr
                subst hr
                exact ⟨[()], .single (deepLTS ftab)
                  (by simp [deepLTS_tr_iff, deepStep, he, hoff, hb, hall])⟩
          · simp only [denoteCmd_free, he, seq_eq_bind, free_eval, bind_eval, hoff, ↓reduceIte,
              Part.bind_some, Part.mem_some_iff] at hr
            subst hr
            exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he, hoff])⟩
      | unit | bool _ | uint _ =>
        simp only [denoteCmd_free, he, fail_eval, Part.mem_some_iff] at hr
        subst hr
        exact ⟨[()], .single (deepLTS ftab) (by simp [deepLTS_tr_iff, deepStep, he])⟩

/-- Outer induction on Kleene iteration index `n`: `denoteFunTable ftab` is operationally
adequate for `deepLTS ftab`. -/
private theorem denoteFunTable_adequate (ftab : FunTable) :
    FunSemAdequate ftab (denoteFunTable ftab) := by
  have hiter : ∀ n : ℕ, FunSemAdequate ftab (funTableIter ftab n) := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ _ _ hr
      rw [funTableIter_zero] at hr
      exact False.elim hr.1
    | succ n ih =>
      intro f vs k s r hr
      rw [funTableIter_succ, funTableStep_apply] at hr
      cases hf : ftab f with
      | none =>
        simp only [hf, fail_eval, Part.mem_some_iff] at hr ⊢
        exact hr
      | some p =>
        rcases p with ⟨params, body⟩
        simp only [hf] at hr ⊢
        cases hp : TempEnv.ofParams params vs with
        | none =>
          simp only [hp, fail_eval, Part.mem_some_iff] at hr ⊢
          exact hr
        | some calleeEnv =>
          simp only [hp] at hr ⊢
          exact denoteCmd_complete_of_adequate ftab (funTableIter ftab n) ih body calleeEnv k s r hr
  intro f vs k s r hr
  rw [denoteFunTable_mem_iff_exists_iter] at hr
  rcases hr with ⟨n, hn⟩
  exact hiter n f vs k s r hn

/-- Full operational–denotational equivalence for successful termination (`main.tex:618-621,
666-668`): `deepLTS ftab` terminates returning `(v, s')` iff `Option.some (v, s')` belongs to
`denoteCmd (denoteFunTable ftab) env c s`. -/
theorem opsem_terminates_iff_denote (ftab : FunTable) (c : Cmd) (env : TempEnv)
    (s : State) (v : Val) (s' : State) :
    (∃ μs, (deepLTS ftab).MTr (initDeepConfig c env s) μs (.cont v [] s')) ↔
      Option.some (v, s') ∈ denoteCmd (denoteFunTable ftab) env c s := by
  constructor
  · rintro ⟨μs, hmtr⟩
    have heq := deepLTS_mtr_preserves_denote ftab hmtr
    rw [denoteConfig_cont_nil, denoteConfig_init] at heq
    exact Part.eq_some_iff.mp heq.symm
  · intro hmem
    exact denoteCmd_complete_of_adequate ftab (denoteFunTable ftab)
      (denoteFunTable_adequate ftab) c env [] s (Option.some (v, s')) hmem

/-- Full operational–denotational equivalence for runtime failure (`main.tex:618-621, 666-668`). -/
theorem opsem_fails_iff_denote (ftab : FunTable) (c : Cmd) (env : TempEnv) (s : State) :
    (∃ μs, (deepLTS ftab).MTr (initDeepConfig c env s) μs .failed) ↔
      Option.none ∈ denoteCmd (denoteFunTable ftab) env c s := by
  constructor
  · rintro ⟨μs, hmtr⟩
    have heq := deepLTS_mtr_preserves_denote ftab hmtr
    rw [denoteConfig_failed, denoteConfig_init] at heq
    exact Part.eq_some_iff.mp heq.symm
  · intro hmem
    exact denoteCmd_complete_of_adequate ftab (denoteFunTable ftab)
      (denoteFunTable_adequate ftab) c env [] s Option.none hmem

/-- Helper: in a deterministic LTS, any finite `MTr` from `ss n` along an `OmegaExecution` must
land on `ss (n + μl.length)`. -/
private theorem mtr_eq_omegaExecution_get (ftab : FunTable)
    {ss : Cslib.ωSequence DeepConfig} {μs : Cslib.ωSequence Unit}
    (hω : (deepLTS ftab).OmegaExecution ss μs)
    {n : ℕ} {μl : List Unit} {cfg' : DeepConfig}
    (hmtr : (deepLTS ftab).MTr (ss n) μl cfg') :
    cfg' = ss (n + μl.length) := by
  induction μl generalizing n with
  | nil =>
    simpa using (hmtr.nil_eq).symm
  | cons μ μl ih =>
    cases hmtr with
    | stepL htr hrest =>
      have hEq : _ = ss (n + 1) := deepLTS_deterministic ftab htr (hω n)
      rw [hEq] at hrest
      have hrec := ih hrest
      have hidx : n + (μl.length + 1) = (n + 1) + μl.length := by omega
      simpa [hidx] using hrec

/-- Full operational–denotational equivalence for divergence (`main.tex:618-621, 666-668`):
`deepLTS ftab` admits an infinite `Cslib.LTS.OmegaExecution` from `initDeepConfig c env s` if and
only if `denoteCmd (denoteFunTable ftab) env c s = Part.none`. -/
theorem opsem_diverges_iff_denote (ftab : FunTable) (c : Cmd) (env : TempEnv) (s : State) :
    (∃ (ss : Cslib.ωSequence DeepConfig) (μs : Cslib.ωSequence Unit),
        (deepLTS ftab).OmegaExecution ss μs ∧ ss 0 = initDeepConfig c env s) ↔
      denoteCmd (denoteFunTable ftab) env c s = Part.none := by
  constructor
  · rintro ⟨ss, μs, hω, h0⟩
    rw [Part.eq_none_iff]
    intro r hr
    cases r with
    | none =>
      obtain ⟨μl, hmtr⟩ := (opsem_fails_iff_denote ftab c env s).mpr hr
      rw [← h0] at hmtr
      have hfail : DeepConfig.failed = ss (0 + μl.length) :=
        mtr_eq_omegaExecution_get ftab hω hmtr
      have htr := hω (0 + μl.length)
      rw [← hfail] at htr
      simp [deepLTS_tr_iff, deepStep] at htr
    | some p =>
      rcases p with ⟨v, s'⟩
      obtain ⟨μl, hmtr⟩ := (opsem_terminates_iff_denote ftab c env s v s').mpr hr
      rw [← h0] at hmtr
      have hterm : DeepConfig.cont v [] s' = ss (0 + μl.length) :=
        mtr_eq_omegaExecution_get ftab hω hmtr
      have htr := hω (0 + μl.length)
      rw [← hterm] at htr
      simp [deepLTS_tr_iff, deepStep] at htr
  · intro hnone
    -- Build the infinite trace by iterating `deepStep`; no reachable state can be terminal.
    let nextOrSelf : DeepConfig → DeepConfig := fun cfg ↦
      match deepStep ftab cfg with
      | some cfg' => cfg'
      | none => cfg
    let ss : Cslib.ωSequence DeepConfig := ⟨fun n ↦ nextOrSelf^[n] (initDeepConfig c env s)⟩
    let μs : Cslib.ωSequence Unit := ⟨fun _ ↦ ()⟩
    have hreach : ∀ n, (deepLTS ftab).MTr (initDeepConfig c env s) (List.replicate n ()) (ss n) ∧
        denoteConfig ftab (ss n) = Part.none := by
      intro n
      induction n with
      | zero =>
        refine ⟨.refl, ?_⟩
        simp [ss, hnone]
      | succ n ih =>
        rcases ih with ⟨hmtr, hden⟩
        have hstep_some : ∃ cfg', deepStep ftab (ss n) = some cfg' := by
          cases hs : deepStep ftab (ss n) with
          | some cfg' => exact ⟨cfg', rfl⟩
          | none =>
            exfalso
            have hterm : (deepLTS ftab).IsTerminal (ss n) := by
              intro μ cfg' htr
              rw [deepLTS_tr_iff, hs] at htr
              cases htr
            rcases (deepLTS_isTerminal_iff ftab (ss n)).mp hterm with hfail | ⟨v, s', hcont⟩
            · rw [hfail, denoteConfig_failed] at hden
              exact Part.some_ne_none _ hden
            · rw [hcont, denoteConfig_cont_nil] at hden
              exact Part.some_ne_none _ hden
        obtain ⟨cfg', hcfg'⟩ := hstep_some
        have hss_succ : ss (n + 1) = cfg' := by
          change nextOrSelf^[n + 1] (initDeepConfig c env s) = cfg'
          rw [Function.iterate_succ_apply']
          change nextOrSelf (ss n) = cfg'
          simp only [nextOrSelf, hcfg']
        have htr : (deepLTS ftab).Tr (ss n) () (ss (n + 1)) := by
          rw [deepLTS_tr_iff, hss_succ, hcfg']
        refine ⟨by simpa [List.replicate_succ'] using hmtr.stepR _ htr, ?_⟩
        rw [deepLTS_step_preserves_denote ftab htr, hden]
    refine ⟨ss, μs, fun i ↦ ?_, rfl⟩
    have hden := (hreach i).2
    cases hs : deepStep ftab (ss i) with
    | some cfg' =>
      have hss_succ : ss (i + 1) = cfg' := by
        change nextOrSelf^[i + 1] (initDeepConfig c env s) = cfg'
        rw [Function.iterate_succ_apply']
        change nextOrSelf (ss i) = cfg'
        simp only [nextOrSelf, hs]
      rw [deepLTS_tr_iff, hss_succ, hs]
    | none =>
      exfalso
      have hterm : (deepLTS ftab).IsTerminal (ss i) := by
        intro μ cfg' htr
        rw [deepLTS_tr_iff, hs] at htr
        cases htr
      rcases (deepLTS_isTerminal_iff ftab (ss i)).mp hterm with hfail | ⟨v, s', hcont⟩
      · rw [hfail, denoteConfig_failed] at hden
        exact Part.some_ne_none _ hden
      · rw [hcont, denoteConfig_cont_nil] at hden
        exact Part.some_ne_none _ hden

/-- Transfer of shallow separation-logic Hoare triples directly to `deepLTS` operational
semantics: any Hoare proof on `denoteCmd (denoteFunTable ftab) env c` guarantees both
operational crash-freedom and operational postcondition satisfaction. -/
theorem shallow_hoare_transfers_to_deepLTS (ftab : FunTable) (c : Cmd) (env : TempEnv)
    {P : Pred} {Q : Val → Pred}
    (hHoare : Hoare P (denoteCmd (denoteFunTable ftab) env c) Q)
    {s : State} (hP : P s) :
    (∀ μs, ¬ (deepLTS ftab).MTr (initDeepConfig c env s) μs .failed) ∧
    (∀ μs v s', (deepLTS ftab).MTr (initDeepConfig c env s) μs (.cont v [] s') → Q v s') := by
  constructor
  · intro μs hfail
    have hnone := (opsem_fails_iff_denote ftab c env s).mp ⟨μs, hfail⟩
    obtain ⟨_, _, hEq, _⟩ := (hoare_iff.mp hHoare) s hP Option.none hnone
    cases hEq
  · intro μs v s' hterm
    have hsome := (opsem_terminates_iff_denote ftab c env s v s').mp ⟨μs, hterm⟩
    obtain ⟨_, _, hEq, hQ⟩ := (hoare_iff.mp hHoare) s hP _ hsome
    cases hEq
    exact hQ

end Papers.arxiv_2509_13019
