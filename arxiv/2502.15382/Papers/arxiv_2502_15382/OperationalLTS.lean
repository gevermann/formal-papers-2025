module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Rubbens, Petra van den Bos, Marieke
   Huisman, "Verified Parameterized Choreographies Technical Report", arXiv:2502.15382,
   https://arxiv.org/abs/2502.15382. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2502_15382.Syntax
public import Papers.arxiv_2502_15382.ChorProjection
public import Papers.arxiv_2502_15382.EndpointProjection
public import Papers.arxiv_2502_15382.Semantics

/-!
# Operational LTS Semantics for Choreographies and Distributed Endpoint Networks

Defines the small-step labelled transition systems (`Cslib.LTS`) for both global PVL
choreographies (`chorLTS`) and distributed asynchronous FIFO-channel networks of endpoint
projections (`endpointNetLTS`), together with the permuted `par`-block execution semantics
`execParCommOrder` for *Verified Parameterized Choreographies Technical Report*
(`arXiv:2502.15382`).

## Main definitions

- `ChannelKey`, `ChannelState`, `ChannelState.empty`, `ChannelState.enqueue`,
  `ChannelState.dequeue`.
- `NetworkConfig`, `NetAct`, `NetStep`, `endpointNetLTS` (`Cslib.LTS`), `projectNetwork`.
- `execParCommOrder`, `rangeIntList`, `ChorConfig`, `ChorAct`, `ChorStep`, `chorLTS` (`Cslib.LTS`).

## Main results

- `ChannelState.dequeue_enqueue_of_empty`, `ChannelState.enqueue_comm`.
- `mem_rangeIntList`, `nodup_rangeIntList`.
-/

public section

namespace Papers.arxiv_2502_15382

/-! ## Asynchronous FIFO Channels and Distributed Network LTS (`Cslib.LTS`) -/

/-- Channel identifier: communication label `L`, optionally indexed by an integer `i` for
parameterized range communications `⟦L⟧_r[i]` (`main.tex:734, 747`). -/
abbrev ChannelKey := CommLabel × Option ℤ

/-- Asynchronous FIFO channel state mapping each channel key to its queue of in-flight values. -/
abbrev ChannelState := ChannelKey → List Val

/-- Initial channel state in which every channel buffer is empty. -/
def ChannelState.empty : ChannelState := fun _ => []

/-- Every channel buffer in `ChannelState.empty` is `[]`. -/
@[simp]
theorem ChannelState.empty_apply (k : ChannelKey) : ChannelState.empty k = [] := by
  rw [ChannelState.empty]

/-- Enqueue value `v` at the back of FIFO channel `k` (`writeValue`). -/
def ChannelState.enqueue (ch : ChannelState) (k : ChannelKey) (v : Val) : ChannelState :=
  Function.update ch k (ch k ++ [v])

/-- Reading channel `k` after `enqueue` yields `ch k ++ [v]`. -/
@[simp]
theorem ChannelState.enqueue_self (ch : ChannelState) (k : ChannelKey) (v : Val) :
    (ch.enqueue k v) k = ch k ++ [v] := by
  simp [ChannelState.enqueue]

/-- `enqueue` on `k` leaves every distinct channel `k' ≠ k` unchanged. -/
theorem ChannelState.enqueue_ne (ch : ChannelState) {k k' : ChannelKey} (hne : k' ≠ k) (v : Val) :
    (ch.enqueue k v) k' = ch k' := by
  simp [ChannelState.enqueue, Function.update_of_ne hne]

/-- Dequeue the oldest value `v` from the front of FIFO channel `k` (`readValue`). -/
def ChannelState.dequeue (ch : ChannelState) (k : ChannelKey) : Option (Val × ChannelState) :=
  match ch k with
  | [] => none
  | v :: rest => some (v, Function.update ch k rest)

/-- Enqueueing onto an empty channel and immediately dequeueing recovers `v` and restores `ch`. -/
theorem ChannelState.dequeue_enqueue_of_empty (ch : ChannelState) (k : ChannelKey) (v : Val)
    (hempty : ch k = []) :
    (ch.enqueue k v).dequeue k = some (v, ch) := by
  simp only [ChannelState.dequeue, ChannelState.enqueue, Function.update_self, hempty,
    List.nil_append, Option.some.injEq, Prod.mk.injEq, true_and]
  ext k'
  by_cases h : k' = k
  · subst h
    simp [hempty]
  · simp [Function.update_of_ne h]

/-- Dequeueing from channel `k` whose buffer is `[v]` clears `k` to `[]` and preserves all other
channels. -/
theorem ChannelState.dequeue_singleton (ch : ChannelState) (k : ChannelKey) (v : Val)
    (hbuf : ch k = [v]) :
    ch.dequeue k = some (v, Function.update ch k []) := by
  simp [ChannelState.dequeue, hbuf]

/-- Enqueueing onto two distinct channels commutes. -/
theorem ChannelState.enqueue_comm (ch : ChannelState) {k₁ k₂ : ChannelKey} (hne : k₁ ≠ k₂)
    (v₁ v₂ : Val) :
    (ch.enqueue k₁ v₁).enqueue k₂ v₂ = (ch.enqueue k₂ v₂).enqueue k₁ v₁ := by
  ext k
  by_cases h₁ : k = k₁
  · subst h₁
    simp [ChannelState.enqueue, Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne)]
  · by_cases h₂ : k = k₂
    · subst h₂
      simp [ChannelState.enqueue, Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne)]
    · simp [ChannelState.enqueue, Function.update_of_ne h₁, Function.update_of_ne h₂]

/-- Distributed network configuration of projected endpoint programs executing concurrently over
a stratified heap and asynchronous FIFO channels. -/
@[ext]
structure NetworkConfig where
  /-- Current local statement remaining at each runtime endpoint `p`. -/
  prog : RuntimeEndpoint → Stmt
  /-- Read-only choreography parameters / local variable store. -/
  store : Store
  /-- Global stratified heap. -/
  heap : StratifiedHeap
  /-- Asynchronous FIFO channel buffers. -/
  channels : ChannelState

/-- Observable action labels of the distributed endpoint network LTS. -/
inductive NetAct where
  /-- Endpoint `p` performs a local control-flow or field-assignment step. -/
  | localStep (p : RuntimeEndpoint)
  /-- Endpoint `p` sends `v` on channel `key`. -/
  | send (p : RuntimeEndpoint) (key : ChannelKey) (v : Val)
  /-- Endpoint `p` receives `v` from channel `key`. -/
  | recv (p : RuntimeEndpoint) (key : ChannelKey) (v : Val)

/-- Evaluate a channel index expression `Option PureExpr` into `Option ℤ`. -/
def evalChanIdx (σ : Store) : Option PureExpr → Option (Option ℤ)
  | none => some none
  | some e => (evalPureInt σ e).map some

/-- `evalChanIdx` on `none` returns `some none`. -/
@[simp]
theorem evalChanIdx_none (σ : Store) : evalChanIdx σ none = some none := by
  rw [evalChanIdx]

/-- `evalChanIdx` on `some e` maps `evalPureInt σ e` through `some`. -/
@[simp]
theorem evalChanIdx_some (σ : Store) (e : PureExpr) :
    evalChanIdx σ (some e) = (evalPureInt σ e).map some := by
  rw [evalChanIdx]

/-- Small-step transition relation for a single projected endpoint `p` inside a distributed network
(`Cslib.LTS` backend). -/
inductive NetStep : NetworkConfig → NetAct → NetworkConfig → Prop where
  /-- Eliminate a leading `skip` in sequential composition. -/
  | seqSkip (cfg : NetworkConfig) (p : RuntimeEndpoint) (s₂ : Stmt)
      (hp : cfg.prog p = .seq .skip s₂) :
      NetStep cfg (.localStep p)
        { cfg with prog := Function.update cfg.prog p s₂ }
  /-- Step the first statement inside a sequential composition. -/
  | seqStep (cfg cfg' : NetworkConfig) (p : RuntimeEndpoint) (s₁ s₁' s₂ : Stmt) (act : NetAct)
      (hp : cfg.prog p = .seq s₁ s₂)
      (hsub : NetStep { cfg with prog := Function.update cfg.prog p s₁ } act
        { cfg' with prog := Function.update cfg.prog p s₁' }) :
      NetStep cfg act
        { cfg' with prog := Function.update cfg.prog p (.seq s₁' s₂) }
  /-- Endpoint `p` executes a field assignment `obj.fld = rhs` using its own write permission. -/
  | assignField (cfg : NetworkConfig) (p obj : RuntimeEndpoint)
      (objExpr rhs : HeapExpr) (fld : FieldName) (v : Val)
      (hp : cfg.prog p = .assign (.field objExpr fld) rhs)
      (hobj : evalHeap cfg.store cfg.heap none (some p) objExpr = some (.ref obj))
      (hrhs : evalHeap cfg.store cfg.heap none (some p) rhs = some v)
      (hperm : cfg.heap.perms p obj fld = 1) :
      NetStep cfg (.localStep p)
        { cfg with
            prog := Function.update cfg.prog p .skip
            heap := cfg.heap.writeField obj fld v }
  /-- Endpoint `p` takes the `true` branch of an `if` statement. -/
  | ifTrue (cfg : NetworkConfig) (p : RuntimeEndpoint) (cond : HeapExpr) (sT sF : Stmt)
      (hp : cfg.prog p = .ifStmt cond sT sF)
      (hcond : evalHeap cfg.store cfg.heap none (some p) cond = some (.bool true)) :
      NetStep cfg (.localStep p)
        { cfg with prog := Function.update cfg.prog p sT }
  /-- Endpoint `p` takes the `false` branch of an `if` statement. -/
  | ifFalse (cfg : NetworkConfig) (p : RuntimeEndpoint) (cond : HeapExpr) (sT sF : Stmt)
      (hp : cfg.prog p = .ifStmt cond sT sF)
      (hcond : evalHeap cfg.store cfg.heap none (some p) cond = some (.bool false)) :
      NetStep cfg (.localStep p)
        { cfg with prog := Function.update cfg.prog p sF }
  /-- Endpoint `p` enters a `while` loop when its local guard is `true`. -/
  | whileTrue (cfg : NetworkConfig) (p : RuntimeEndpoint)
      (inv : ResExpr) (cond : HeapExpr) (body : Stmt)
      (hp : cfg.prog p = .whileStmt inv cond body)
      (hcond : evalHeap cfg.store cfg.heap none (some p) cond = some (.bool true)) :
      NetStep cfg (.localStep p)
        { cfg with prog := Function.update cfg.prog p (.seq body (.whileStmt inv cond body)) }
  /-- Endpoint `p` exits a `while` loop when its local guard is `false`. -/
  | whileFalse (cfg : NetworkConfig) (p : RuntimeEndpoint)
      (inv : ResExpr) (cond : HeapExpr) (body : Stmt)
      (hp : cfg.prog p = .whileStmt inv cond body)
      (hcond : evalHeap cfg.store cfg.heap none (some p) cond = some (.bool false)) :
      NetStep cfg (.localStep p)
        { cfg with prog := Function.update cfg.prog p .skip }
  /-- Endpoint `p` executes `writeValue` onto FIFO channel `(label, k)`. -/
  | writeChan (cfg : NetworkConfig) (p : RuntimeEndpoint) (label : CommLabel)
      (chanIdx : Option PureExpr) (k : Option ℤ) (msg : HeapExpr)
      (s r : SingularRef) (v : Val)
      (hp : cfg.prog p = .writeChannel label chanIdx msg s r)
      (hk : evalChanIdx cfg.store chanIdx = some k)
      (hmsg : evalHeap cfg.store cfg.heap none (some p) msg = some v) :
      NetStep cfg (.send p (label, k) v)
        { cfg with
            prog := Function.update cfg.prog p .skip
            channels := cfg.channels.enqueue (label, k) v }
  /-- Endpoint `p` executes `readValue` from FIFO channel `(label, k)` and stores into `dst`. -/
  | readChan (cfg : NetworkConfig) (p obj : RuntimeEndpoint) (label : CommLabel)
      (chanIdx : Option PureExpr) (k : Option ℤ) (objExpr : HeapExpr) (fld : FieldName)
      (s r : SingularRef) (v : Val) (ch' : ChannelState)
      (hp : cfg.prog p = .readChannel (.field objExpr fld) label chanIdx s r)
      (hk : evalChanIdx cfg.store chanIdx = some k)
      (hobj : evalHeap cfg.store cfg.heap none (some p) objExpr = some (.ref obj))
      (hperm : cfg.heap.perms p obj fld = 1)
      (hdeq : cfg.channels.dequeue (label, k) = some (v, ch')) :
      NetStep cfg (.recv p (label, k) v)
        { cfg with
            prog := Function.update cfg.prog p .skip
            heap := cfg.heap.writeField obj fld v
            channels := ch' }

/-- The distributed endpoint network as a `Cslib.LTS`. -/
def endpointNetLTS : Cslib.LTS NetworkConfig NetAct where
  Tr := NetStep

/-- Transitions of `endpointNetLTS` are given by `NetStep`. -/
theorem endpointNetLTS_tr_iff (c₁ c₂ : NetworkConfig) (a : NetAct) :
    endpointNetLTS.Tr c₁ a c₂ ↔ NetStep c₁ a c₂ := by
  rw [endpointNetLTS]

/-- Initial distributed network obtained by endpoint-projecting choreography `s` onto every runtime
endpoint `p` (`⟦s⟧_p`) with empty channels. -/
@[expose, simps]
def projectNetwork (s : ChorStmt) (σ : Store) (h : StratifiedHeap) : NetworkConfig where
  prog p := epStmt p.toSingularRef s
  store := σ
  heap := h
  channels := ChannelState.empty

/-! ## Global Choreographic Semantics (`Cslib.LTS`) and `par`-Block Order Semantics -/

/-- Simultaneous heap update performed by a parameterized range communication
`F[i := lo .. hi]: F[i].f -> G[d(i)]: G[d(i)].g` over a list of indices `ks` evaluated in order. -/
def execParCommOrder (σ : Store) (F G : FamilyName) (i : VarName) (d : PureExpr)
    (f g : FieldName) : List ℤ → StratifiedHeap → StratifiedHeap
  | [], h => h
  | k :: ks, h =>
      let h' :=
        match evalPureInt (Function.update σ i (.int k)) d with
        | some dk =>
            h.writeField (.familyMember G dk) g (h.fields (.familyMember F k) f)
        | none => h
      execParCommOrder σ F G i d f g ks h'

/-- `execParCommOrder` on the empty list leaves the heap unchanged. -/
@[simp]
theorem execParCommOrder_nil (σ : Store) (F G : FamilyName) (i : VarName) (d : PureExpr)
    (f g : FieldName) (h : StratifiedHeap) :
    execParCommOrder σ F G i d f g [] h = h := by
  rw [execParCommOrder]

/-- `execParCommOrder` on `k :: ks` when `d(k)` evaluates to `dk`. -/
theorem execParCommOrder_cons (σ : Store) (F G : FamilyName) (i : VarName) (d : PureExpr)
    (f g : FieldName) (k : ℤ) (ks : List ℤ) (h : StratifiedHeap) {dk : ℤ}
    (hdk : evalPureInt (Function.update σ i (.int k)) d = some dk) :
    execParCommOrder σ F G i d f g (k :: ks) h =
      execParCommOrder σ F G i d f g ks
        (h.writeField (.familyMember G dk) g (h.fields (.familyMember F k) f)) := by
  rw [execParCommOrder, hdk]

/-- Canonical ascending integer list `[lo, lo + 1, ..., hi - 1]`. -/
def rangeIntList (lo hi : ℤ) : List ℤ :=
  (List.range (hi - lo).toNat).map (fun (n : ℕ) => lo + (n : ℤ))

/-- Membership in `rangeIntList lo hi` characterizes the half-open interval `[lo, hi)`. -/
theorem mem_rangeIntList {lo hi k : ℤ} :
    k ∈ rangeIntList lo hi ↔ lo ≤ k ∧ k < hi := by
  simp only [rangeIntList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨(k - lo).toNat, ?_, ?_⟩ <;> omega

/-- `rangeIntList lo hi` has no duplicate elements. -/
theorem nodup_rangeIntList (lo hi : ℤ) : (rangeIntList lo hi).Nodup := by
  rw [rangeIntList]
  have hinj : Function.Injective (fun (n : ℕ) => lo + (n : ℤ)) := by
    intro a b hab
    dsimp only at hab
    omega
  exact List.nodup_range.map hinj

/-- Global choreographic execution configuration. -/
@[ext]
structure ChorConfig where
  /-- Remaining choreographic statement `S_chor`. -/
  stmt : ChorStmt
  /-- Choreography parameter store. -/
  store : Store
  /-- Global stratified heap. -/
  heap : StratifiedHeap

/-- Observable action label for the global choreographic LTS. -/
inductive ChorAct where
  /-- Single global choreographic step. -/
  | step

/-- Global small-step operational semantics of choreographic statements `S_chor`
(checking `unanimous` at `if` and `while` per `CpIf`/`CpWhile`, and stratified permissions at
assignments and communications per `CpAssign`/`CpComm`/`CpCommRange`). -/
inductive ChorStep : ChorConfig → ChorAct → ChorConfig → Prop where
  /-- Eliminate a leading `skip` in sequential composition. -/
  | seqSkip (σ : Store) (h : StratifiedHeap) (s₂ : ChorStmt) :
      ChorStep ⟨.seq .skip s₂, σ, h⟩ .step ⟨s₂, σ, h⟩
  /-- Step the first statement of a sequential composition. -/
  | seqStep {s₁ s₁' s₂ : ChorStmt} {σ : Store} {h h' : StratifiedHeap}
      (hstep : ChorStep ⟨s₁, σ, h⟩ .step ⟨s₁', σ, h'⟩) :
      ChorStep ⟨.seq s₁ s₂, σ, h⟩ .step ⟨.seq s₁' s₂, σ, h'⟩
  /-- Execute a singular endpoint field assignment `endpoint r: obj.fld := rhs;`. -/
  | assignField (σ : Store) (h : StratifiedHeap) (r : SingularRef) (p obj : RuntimeEndpoint)
      (objExpr rhs : HeapExpr) (fld : FieldName) (v : Val)
      (hr : evalSingular σ r = some p)
      (hobj : evalHeap σ h none (some p) objExpr = some (.ref obj))
      (hrhs : evalHeap σ h none (some p) rhs = some v)
      (hperm : h.perms p obj fld = 1) :
      ChorStep ⟨.endpointStmt (.single r) (.assign (.field objExpr fld) rhs), σ, h⟩ .step
        ⟨.skip, σ, h.writeField obj fld v⟩
  /-- Take the `true` branch of a unanimous choreographic conditional (`CpIf`). -/
  | ifTrue (σ : Store) (h : StratifiedHeap) (cond : ChorHeapExpr) (sT sF : ChorStmt)
      (hun : evalHeap σ h none none (unanimousExpr cond) = some (.bool true))
      (hcond : evalHeap σ h none none (cpChorHeap cond) = some (.bool true)) :
      ChorStep ⟨.ifStmt cond sT sF, σ, h⟩ .step ⟨sT, σ, h⟩
  /-- Take the `false` branch of a unanimous choreographic conditional (`CpIf`). -/
  | ifFalse (σ : Store) (h : StratifiedHeap) (cond : ChorHeapExpr) (sT sF : ChorStmt)
      (hun : evalHeap σ h none none (unanimousExpr cond) = some (.bool true))
      (hcond : evalHeap σ h none none (cpChorHeap cond) = some (.bool false)) :
      ChorStep ⟨.ifStmt cond sT sF, σ, h⟩ .step ⟨sF, σ, h⟩
  /-- Enter a unanimous choreographic loop (`CpWhile`). -/
  | whileTrue (σ : Store) (h : StratifiedHeap) (inv : ChorResExpr)
      (cond : ChorHeapExpr) (body : ChorStmt)
      (hun : evalHeap σ h none none (unanimousExpr cond) = some (.bool true))
      (hcond : evalHeap σ h none none (cpChorHeap cond) = some (.bool true)) :
      ChorStep ⟨.whileStmt inv cond body, σ, h⟩ .step
        ⟨.seq body (.whileStmt inv cond body), σ, h⟩
  /-- Exit a unanimous choreographic loop (`CpWhile`). -/
  | whileFalse (σ : Store) (h : StratifiedHeap) (inv : ChorResExpr)
      (cond : ChorHeapExpr) (body : ChorStmt)
      (hun : evalHeap σ h none none (unanimousExpr cond) = some (.bool true))
      (hcond : evalHeap σ h none none (cpChorHeap cond) = some (.bool false)) :
      ChorStep ⟨.whileStmt inv cond body, σ, h⟩ .step ⟨.skip, σ, h⟩
  /-- Execute a singular communication `communicate r: msg -> p: dstObj.fld;` (`CpComm`). -/
  | commSingle (σ : Store) (h : StratifiedHeap) (label : CommLabel) (ty : PvlType)
      (inv : ChanResExpr) (r p : SingularRef) (epR epP dstObj : RuntimeEndpoint)
      (msg dstExpr : HeapExpr) (fld : FieldName) (v : Val)
      (hr : evalSingular σ r = some epR)
      (hp : evalSingular σ p = some epP)
      (hmsg : evalHeap σ h none (some epR) msg = some v)
      (hdst : evalHeap σ h none (some epP) dstExpr = some (.ref dstObj))
      (hperm : h.perms epP dstObj fld = 1) :
      ChorStep ⟨.communicate label ty inv (.single r) msg (.single p) (.field dstExpr fld), σ, h⟩
        .step ⟨.skip, σ, h.writeField dstObj fld v⟩
  /-- Execute a parameterized range communication
  `communicate F[i := lo .. hi]: F[i].f -> G[d(i)]: G[d(i)].g;` (`CpCommRange`). -/
  | commRange (σ : Store) (h : StratifiedHeap) (label : CommLabel) (ty : PvlType)
      (inv : ChanResExpr) (F G : FamilyName) (i : VarName) (lo hi d : PureExpr)
      (f g : FieldName) (l u : ℤ)
      (hlo : evalPureInt σ lo = some l)
      (hhi : evalPureInt σ hi = some u)
      (hpermR : ∀ k, l ≤ k → k < u → 0 < h.perms (.familyMember F k) (.familyMember F k) f)
      (hpermW : ∀ k, l ≤ k → k < u → ∃ dk,
        evalPureInt (Function.update σ i (.int k)) d = some dk ∧
        h.perms (.familyMember G dk) (.familyMember G dk) g = 1)
      (hinj : ∀ k₁ k₂ d₁ d₂, l ≤ k₁ → k₁ < u → l ≤ k₂ → k₂ < u →
        evalPureInt (Function.update σ i (.int k₁)) d = some d₁ →
        evalPureInt (Function.update σ i (.int k₂)) d = some d₂ →
        d₁ = d₂ → k₁ = k₂)
      (hdisj : ∀ k₁ k₂ d₂, l ≤ k₁ → k₁ < u → l ≤ k₂ → k₂ < u →
        evalPureInt (Function.update σ i (.int k₂)) d = some d₂ →
        (RuntimeEndpoint.familyMember F k₁, f) ≠ (RuntimeEndpoint.familyMember G d₂, g)) :
      ChorStep
        ⟨.communicate label ty inv (.range F i lo hi)
          (.field (HeapExpr.ofSingularRef (.famIdx F (.var i))) f)
          (.single (.famIdx G d))
          (.field (HeapExpr.ofSingularRef (.famIdx G d)) g), σ, h⟩
        .step
        ⟨.skip, σ, execParCommOrder σ F G i d f g (rangeIntList l u) h⟩

/-- The global choreographic operational semantics as a `Cslib.LTS`. -/
def chorLTS : Cslib.LTS ChorConfig ChorAct where
  Tr := ChorStep

/-- Transitions of `chorLTS` are given by `ChorStep`. -/
theorem chorLTS_tr_iff (c₁ c₂ : ChorConfig) (a : ChorAct) :
    chorLTS.Tr c₁ a c₂ ↔ ChorStep c₁ a c₂ := by
  rw [chorLTS]

end Papers.arxiv_2502_15382
