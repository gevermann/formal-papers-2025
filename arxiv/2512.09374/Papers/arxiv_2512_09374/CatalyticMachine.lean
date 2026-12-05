module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Foundations.Data.Nat.AffineBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native Catalytic Turing Machines and Oracle Catalytic Complexity Classes

This module defines the native binary multi-tape catalytic Turing machine models used throughout
`Papers.arxiv_2512_09374`, built directly on `Turing.Cfg` and `Turing.Action` from `Cslib`:

* `CatalyticTM`: a deterministic multi-tape Turing machine with a read-only input tape, `k`
  read-write work tapes, a write-only output tape, and a read-write binary catalytic tape
  `catTape : Fin c → Bool` with clamped head `catPos : Fin (c + 2)` whose contents must be
  restored identically to their initial configuration upon halting (`prelims.tex:61-69`).
* `CTISPFun`, `CSPACEFun`, `CLPFun`, `CLFun`, `CTISP`, `CSPACE`, `CLP`, `CL`: catalytic time-space
  and space complexity classes (`prelims.tex:70-72`), with inclusions from `TISP`, `DSPACE`, `L`.
* `CatalyticOracleTM`: a catalytic Turing machine augmented with a write-only resetting query
  buffer `queryBuf : List Bool`, together with `CTISPWithOracle`, `CSPACEWithOracle`,
  `CLPWithOracle`, and `CLWithOracle` (`oracle.tex:3-48`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### Native Catalytic Turing Machines -/

/-- One step action of a binary catalytic multi-tape Turing machine: an ordinary multi-tape
`Turing.Action` together with an optional bit written to the catalytic tape and a catalytic head
move. -/
@[ext]
structure CatalyticAction (k : ℕ) (State : Type*) where
  /-- Action on the input tape, `k` work tapes, output tape, and control state. -/
  base : Turing.Action k Bool State
  /-- Optional bit written at the current catalytic cell (ignored on endmarkers). -/
  catWrite : Option Bool
  /-- Movement attempt of the catalytic head. -/
  catMove : SignType

/-- Instantaneous configuration of a binary catalytic multi-tape Turing machine with `k` work
tapes and a binary catalytic tape of length `catLen`. Positions `0` and `catLen + 1` of `catPos`
are blank endmarkers; interior positions `1 .. catLen` index `catTape`. -/
@[ext]
structure CatalyticCfg (k : ℕ) (State : Type*) (input : List Bool) (catLen : ℕ) where
  /-- Underlying ordinary multi-tape configuration. -/
  tapes : Turing.Cfg k Bool State input
  /-- Current binary contents of the catalytic tape. -/
  catTape : Fin catLen → Bool
  /-- Current catalytic head position (shifted by one, matching `Turing.Cfg.inputPos`). -/
  catPos : Fin (catLen + 2)

namespace CatalyticCfg

variable {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}

/-- Whether the catalytic machine configuration has halted. -/
@[expose] def Halted (cfg : CatalyticCfg k State input catLen) : Prop :=
  cfg.tapes.state = none

/-- The symbol currently under the catalytic head (`none` at the two endmarkers `0` and
`catLen + 1`, and `some (catTape ⟨pos - 1, _⟩)` in the interior). -/
@[expose] def catSymbol (cfg : CatalyticCfg k State input catLen) : Option Bool :=
  if h₁ : cfg.catPos.val = 0 then none
  else if h₂ : cfg.catPos.val = catLen + 1 then none
  else some (cfg.catTape ⟨cfg.catPos.val - 1, by have := cfg.catPos.isLt; omega⟩)

@[simp]
theorem catSymbol_zero {cfg : CatalyticCfg k State input catLen} (h : cfg.catPos.val = 0) :
    cfg.catSymbol = none := by
  simp [catSymbol, h]

@[simp]
theorem catSymbol_rightBoundary {cfg : CatalyticCfg k State input catLen}
    (h : cfg.catPos.val = catLen + 1) : cfg.catSymbol = none := by
  simp [catSymbol, h]

@[simp]
theorem catSymbol_inner {cfg : CatalyticCfg k State input catLen} (p : ℕ)
    (hp : cfg.catPos.val = p + 1) (hlt : p < catLen) :
    cfg.catSymbol = some (cfg.catTape ⟨p, hlt⟩) := by
  have h1 : cfg.catPos.val ≠ 0 := by omega
  have h2 : cfg.catPos.val ≠ catLen + 1 := by omega
  simp only [catSymbol, h1, h2, ↓reduceDIte]
  congr 2
  ext
  dsimp only
  omega

/-- Initial catalytic configuration on `input` with catalytic tape `τ` and catalytic head at `0`. -/
@[expose] def init (q₀ : State) (input : List Bool) (τ : Fin catLen → Bool) :
    CatalyticCfg k State input catLen where
  tapes := Turing.Cfg.init q₀ input
  catTape := τ
  catPos := 0

/-- Rename the control state of a catalytic configuration. -/
@[expose] def mapState {State' : Type*} (f : Option State → Option State')
    (cfg : CatalyticCfg k State input catLen) : CatalyticCfg k State' input catLen where
  tapes := cfg.tapes.mapState f
  catTape := cfg.catTape
  catPos := cfg.catPos

@[simp]
theorem mapState_catTape {State' : Type*} (f : Option State → Option State')
    (cfg : CatalyticCfg k State input catLen) :
    (cfg.mapState f).catTape = cfg.catTape := by
  simp [mapState]

@[simp]
theorem mapState_catPos {State' : Type*} (f : Option State → Option State')
    (cfg : CatalyticCfg k State input catLen) :
    (cfg.mapState f).catPos = cfg.catPos := by
  simp [mapState]

@[simp]
theorem mapState_tapes {State' : Type*} (f : Option State → Option State')
    (cfg : CatalyticCfg k State input catLen) :
    (cfg.mapState f).tapes = cfg.tapes.mapState f := by
  simp [mapState]

@[simp]
theorem init_tapes (q₀ : State) (input : List Bool) (τ : Fin catLen → Bool) :
    (init (k := k) q₀ input τ).tapes = Turing.Cfg.init q₀ input := by
  simp [init]

@[simp]
theorem init_catTape (q₀ : State) (input : List Bool) (τ : Fin catLen → Bool) :
    (init (k := k) q₀ input τ).catTape = τ := by
  simp [init]

@[simp]
theorem init_catPos (q₀ : State) (input : List Bool) (τ : Fin catLen → Bool) :
    (init (k := k) q₀ input τ).catPos = 0 := by
  simp [init]

end CatalyticCfg

/-- Apply a catalytic action to a configuration. Writing is ignored at endmarkers and movement is
clamped via `Turing.moveInputPos`. -/
@[expose] def CatalyticAction.apply {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (act : CatalyticAction k State) (cfg : CatalyticCfg k State input catLen) :
    CatalyticCfg k State input catLen where
  tapes := act.base.apply cfg.tapes
  catTape :=
    match act.catWrite with
    | none => cfg.catTape
    | some b =>
      if h₁ : cfg.catPos.val = 0 then cfg.catTape
      else if h₂ : cfg.catPos.val = catLen + 1 then cfg.catTape
      else Function.update cfg.catTape ⟨cfg.catPos.val - 1, by have := cfg.catPos.isLt; omega⟩ b
  catPos := Turing.moveInputPos cfg.catPos act.catMove

/-- A deterministic binary catalytic multi-tape Turing machine with `k` work tapes. -/
structure CatalyticTM (k : ℕ) (State : Type*) where
  /-- Initial control state. -/
  q₀ : State
  /-- Transition function inspecting control state, input symbol, work-tape symbols, and catalytic
  symbol. -/
  tr : State → Option Bool → (Fin k → Option Bool) → Option Bool → CatalyticAction k State

namespace CatalyticTM

variable {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}

/-- One deterministic step of a catalytic Turing machine; halted configurations are fixed. -/
@[expose] def step (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen) :
    CatalyticCfg k State input catLen :=
  match cfg.tapes.state with
  | none => cfg
  | some q =>
    (M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.catSymbol).apply cfg

/-- Iterate `step` for `t` steps from `cfg`. -/
@[expose] def runFrom (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen) (t : ℕ) :
    CatalyticCfg k State input catLen :=
  (M.step)^[t] cfg

/-- Initial configuration of `M` on `input` with initial catalytic tape `τ`. -/
@[expose] def initCfg (M : CatalyticTM k State) (input : List Bool) (τ : Fin catLen → Bool) :
    CatalyticCfg k State input catLen :=
  CatalyticCfg.init M.q₀ input τ

/-- Run `M` from its initial configuration on `input` and catalytic tape `τ` for `t` steps. -/
@[expose] def run (M : CatalyticTM k State) (input : List Bool) (τ : Fin catLen → Bool) (t : ℕ) :
    CatalyticCfg k State input catLen :=
  M.runFrom (M.initCfg input τ) t

@[simp]
theorem step_of_halted (M : CatalyticTM k State) {cfg : CatalyticCfg k State input catLen}
    (h : cfg.tapes.state = none) : M.step cfg = cfg := by
  simp [step, h]

@[simp]
theorem runFrom_zero (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen) :
    M.runFrom cfg 0 = cfg := by
  simp [runFrom]

theorem runFrom_succ (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen) (t : ℕ) :
    M.runFrom cfg (t + 1) = M.step (M.runFrom cfg t) :=
  Function.iterate_succ_apply' _ _ _

theorem runFrom_add (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen)
    (t₁ t₂ : ℕ) : M.runFrom cfg (t₁ + t₂) = M.runFrom (M.runFrom cfg t₁) t₂ := by
  simp only [runFrom, Nat.add_comm t₁ t₂, Function.iterate_add_apply]

theorem runFrom_eq_of_halted (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : (M.runFrom cfg t₁).tapes.state = none) :
    M.runFrom cfg t₂ = M.runFrom cfg t₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, runFrom_succ, ih (Nat.le_add_right _ _), step_of_halted M h]

/-- Distinct cell positions visited on work tape `i` during steps `0 .. t` starting from `cfg`. -/
@[expose] def visitedByTape (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen)
    (t : ℕ) (i : Fin k) : Finset ℤ :=
  (Finset.range (t + 1)).image fun j => (M.runFrom cfg j).tapes.workTapePos i

/-- Total work-tape space (sum of distinct visited work-tape cells) over `t` steps from `cfg`. -/
@[expose] def workSpace (M : CatalyticTM k State)
    (cfg : CatalyticCfg k State input catLen) (t : ℕ) : ℕ :=
  ∑ i : Fin k, (M.visitedByTape cfg t i).card

theorem visitedByTape_mono (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (i : Fin k) :
    M.visitedByTape cfg t₁ i ⊆ M.visitedByTape cfg t₂ i :=
  Finset.image_subset_image fun j hj => by
    simp only [Finset.mem_range] at hj ⊢
    omega

theorem workSpace_mono (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : M.workSpace cfg t₁ ≤ M.workSpace cfg t₂ :=
  Finset.sum_le_sum fun i _ => Finset.card_le_card (M.visitedByTape_mono cfg h i)

theorem visitedByTape_eq_of_halted (M : CatalyticTM k State)
    (cfg : CatalyticCfg k State input catLen) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : (M.runFrom cfg t₁).tapes.state = none) (i : Fin k) :
    M.visitedByTape cfg t₂ i = M.visitedByTape cfg t₁ i := by
  apply Finset.Subset.antisymm _ (M.visitedByTape_mono cfg hle i)
  intro z hz
  simp only [visitedByTape, Finset.mem_image, Finset.mem_range] at hz ⊢
  obtain ⟨j, hj, rfl⟩ := hz
  by_cases hlt : j ≤ t₁
  · exact ⟨j, by omega, rfl⟩
  · refine ⟨t₁, by omega, ?_⟩
    rw [M.runFrom_eq_of_halted cfg (by omega : t₁ ≤ j) h]

theorem workSpace_eq_of_halted (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : (M.runFrom cfg t₁).tapes.state = none) :
    M.workSpace cfg t₂ = M.workSpace cfg t₁ :=
  Finset.sum_congr rfl fun i _ => congrArg Finset.card (M.visitedByTape_eq_of_halted cfg hle h i)

/-- `M` computes `out` catalytically from `input` with catalytic tape length `catLen`, time bound
`t`, and work-space bound `s`: for every initial catalytic tape `τ`, `M` halts within `t` steps,
uses at most `s` work-tape cells, emits `out`, and restores the catalytic tape identically to
`τ`. -/
@[expose] def ComputesCatalytically (M : CatalyticTM k State) (input : List Bool) (catLen : ℕ)
    (out : List Bool) (t s : ℕ) : Prop :=
  ∀ τ : Fin catLen → Bool,
    (M.run input τ t).tapes.state = none ∧
    (M.run input τ t).tapes.output = out ∧
    (M.run input τ t).catTape = τ ∧
    M.workSpace (M.initCfg input τ) t ≤ s

theorem ComputesCatalytically.mono {M : CatalyticTM k State} {input out : List Bool}
    {catLen t t' s s' : ℕ} (h : M.ComputesCatalytically input catLen out t s)
    (ht : t ≤ t') (hs : s ≤ s') : M.ComputesCatalytically input catLen out t' s' := by
  intro τ
  obtain ⟨hhalt, hout, hcat, hspace⟩ := h τ
  have heq : M.run input τ t' = M.run input τ t :=
    M.runFrom_eq_of_halted (M.initCfg input τ) ht hhalt
  refine ⟨heq ▸ hhalt, heq ▸ hout, heq ▸ hcat, ?_⟩
  rw [M.workSpace_eq_of_halted (M.initCfg input τ) ht hhalt]
  exact hspace.trans hs

/-- Lift an ordinary deterministic `MultiTapeTM` to a `CatalyticTM` that never writes to or moves
on the catalytic tape. -/
@[expose] noncomputable def liftTM (tm : MultiTapeTM k Bool State) : CatalyticTM k State where
  q₀ := tm.q₀
  tr q inp work _ := { base := tm.tr q inp work, catWrite := none, catMove := 0 }

theorem step_liftTM (tm : MultiTapeTM k Bool State) (cfg : CatalyticCfg k State input catLen) :
    (liftTM tm).step cfg = ⟨tm.step cfg.tapes, cfg.catTape, cfg.catPos⟩ := by
  unfold step liftTM
  cases hq : cfg.tapes.state with
  | none =>
    simp [MultiTapeTM.step_of_halt hq]
  | some q =>
    simp [CatalyticAction.apply, MultiTapeTM.step_of_state hq]

theorem runFrom_liftTM (tm : MultiTapeTM k Bool State) (cfg : CatalyticCfg k State input catLen)
    (t : ℕ) : (liftTM tm).runFrom cfg t = ⟨tm.runFrom cfg.tapes t, cfg.catTape, cfg.catPos⟩ := by
  induction t with
  | zero => simp [runFrom, MultiTapeTM.runFrom]
  | succ t ih =>
    rw [runFrom_succ, ih, step_liftTM, MultiTapeTM.runFrom_succ]

theorem workSpace_liftTM (tm : MultiTapeTM k Bool State)
    (cfg : CatalyticCfg k State input catLen) (t : ℕ) :
    (liftTM tm).workSpace cfg t =
      (MultiTapeNTM.RunPath.ofDeterministic tm cfg.tapes t).space := by
  simp only [workSpace, MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.spaceUsedByTape]
  refine Finset.sum_congr rfl fun i _ => congrArg Finset.card (Finset.ext fun z => ?_)
  rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic]
  simp only [visitedByTape, Finset.mem_image, Finset.mem_range, runFrom_liftTM]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by omega, rfl⟩

theorem liftTM_computesCatalytically {tm : MultiTapeTM k Bool State} {input out : List Bool}
    {t s : ℕ} (h : tm.ComputesInTimeAndSpace input out t s) (catLen : ℕ) :
    (liftTM tm).ComputesCatalytically input catLen out t s := by
  obtain ⟨p, hhead, hhalt, hout, hlen, hspace⟩ :=
    MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mp h
  have hrunp : tm.runFrom (tm.initCfg input) p.length = p.last := by
    rw [← hhead, MultiTapeTM.runPath_last_eq_runFrom]
  have hhaltt : (tm.runFrom (tm.initCfg input) t).state = none := by
    rw [MultiTapeTM.runFrom_eq_of_halt tm _ hlen (hrunp ▸ hhalt)]
    exact hrunp ▸ hhalt
  have houtt : (tm.runFrom (tm.initCfg input) t).output = out := by
    rw [MultiTapeTM.runFrom_eq_of_halt tm _ hlen (hrunp ▸ hhalt), hrunp]
    exact hout
  intro τ
  have hinit : ((liftTM tm).initCfg input τ).tapes = tm.initCfg input := by
    simp [initCfg, liftTM, MultiTapeNTM.initCfg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold run
    rw [runFrom_liftTM, hinit]
    exact hhaltt
  · unfold run
    rw [runFrom_liftTM, hinit]
    exact houtt
  · unfold run
    rw [runFrom_liftTM]
    simp [initCfg]
  · rw [workSpace_liftTM, hinit]
    exact h.2.2 (MultiTapeNTM.ComputationPath.ofDeterministic tm input t)

end CatalyticTM

/-! ### Catalytic Complexity Classes (`prelims.tex:61-72`) -/

/-- Functions computable in simultaneous catalytic time `O(t n)`, workspace `O(s n)`, and
catalytic space `O(c n)` (with catalytic tape length `c₁ * c n + c₂`). -/
@[expose] def CTISPFun {α β : Type} (f : α → β) (enc : α ↪ List Bool) (encOut : β ↪ List Bool)
    (t s c : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : CatalyticTM k State)
    (ct₁ ct₂ cs₁ cs₂ cc₁ cc₂ : ℕ),
    ∀ a, M.ComputesCatalytically (enc a) (cc₁ * c (enc a).length + cc₂) (encOut (f a))
      (ct₁ * t (enc a).length + ct₂) (cs₁ * s (enc a).length + cs₂)

/-- Functions computable in catalytic workspace `O(s n)` and catalytic space `O(c n)` (halting on
every input and catalytic tape, with no explicit time bound). -/
@[expose] def CSPACEFun {α β : Type} (f : α → β) (enc : α ↪ List Bool) (encOut : β ↪ List Bool)
    (s c : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : CatalyticTM k State)
    (cs₁ cs₂ cc₁ cc₂ : ℕ) (t : α → ℕ),
    ∀ a, M.ComputesCatalytically (enc a) (cc₁ * c (enc a).length + cc₂) (encOut (f a))
      (t a) (cs₁ * s (enc a).length + cs₂)

/-- Functions computable in catalytic logspace and polynomial time (`CLP` function class). -/
@[expose] def CLPFun {α β : Type} (f : α → β) (enc : α ↪ List Bool) (encOut : β ↪ List Bool) :
    Prop :=
  ∃ (pt pc : Polynomial ℕ),
    CTISPFun f enc encOut (fun n => pt.eval n) Nat.log2 (fun n => pc.eval n)

/-- Functions computable in catalytic logspace (`CL` function class, polynomial catalytic tape). -/
@[expose] def CLFun {α β : Type} (f : α → β) (enc : α ↪ List Bool) (encOut : β ↪ List Bool) :
    Prop :=
  ∃ (pc : Polynomial ℕ), CSPACEFun f enc encOut Nat.log2 (fun n => pc.eval n)

/-- Languages decided in simultaneous catalytic time `O(t n)`, workspace `O(s n)`, and catalytic
space `O(c n)`. -/
@[expose] def CTISP {α : Type} (enc : α ↪ List Bool) (t s c : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ f : α → Bool, CTISPFun f enc encBool t s c ∧ ∀ a, a ∈ A ↔ f a = true}

/-- Languages decided in catalytic workspace `O(s n)` and catalytic space `O(c n)`. -/
@[expose] def CSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ f : α → Bool, CSPACEFun f enc encBool s c ∧ ∀ a, a ∈ A ↔ f a = true}

/-- Catalytic logspace with simultaneous polynomial running time (`CLP`). -/
@[expose] def CLP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f : α → Bool, CLPFun f enc encBool ∧ ∀ a, a ∈ A ↔ f a = true}

/-- Catalytic logspace (`CL`, `prelims.tex:70-72`). -/
@[expose] def CL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f : α → Bool, CLFun f enc encBool ∧ ∀ a, a ∈ A ↔ f a = true}

theorem CTISPFun.toCSPACEFun {α β : Type} {f : α → β} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {t s c : ℕ → ℕ} (h : CTISPFun f enc encOut t s c) :
    CSPACEFun f enc encOut s c := by
  obtain ⟨k, State, hfin, M, ct₁, ct₂, cs₁, cs₂, cc₁, cc₂, hM⟩ := h
  exact ⟨k, State, hfin, M, cs₁, cs₂, cc₁, cc₂, fun a => ct₁ * t (enc a).length + ct₂, hM⟩

theorem CLPFun.toCLFun {α β : Type} {f : α → β} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} (h : CLPFun f enc encOut) : CLFun f enc encOut := by
  obtain ⟨_, pc, hct⟩ := h
  exact ⟨pc, hct.toCSPACEFun⟩

theorem CTISP_subset_CSPACE {α : Type} {enc : α ↪ List Bool} {t s c : ℕ → ℕ} :
    CTISP enc t s c ⊆ CSPACE enc s c :=
  fun _ ⟨f, hf, hA⟩ => ⟨f, hf.toCSPACEFun, hA⟩

theorem CLP_subset_CL {α : Type} {enc : α ↪ List Bool} : CLP enc ⊆ CL enc :=
  fun _ ⟨f, hf, hA⟩ => ⟨f, hf.toCLFun, hA⟩

theorem CTISPFun.mono_time_space {α β : Type} {f : α → β} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {t₁ t₂ s₁ s₂ c : ℕ → ℕ} {Ct Cs : ℕ}
    (h : CTISPFun f enc encOut t₁ s₁ c)
    (ht : ∀ n, t₁ n ≤ Ct * t₂ n + Ct) (hs : ∀ n, s₁ n ≤ Cs * s₂ n + Cs) :
    CTISPFun f enc encOut t₂ s₂ c := by
  obtain ⟨k, State, hfin, M, ct₁, ct₂, cs₁, cs₂, cc₁, cc₂, hM⟩ := h
  refine ⟨k, State, hfin, M, ct₁ * Ct, ct₁ * Ct + ct₂, cs₁ * Cs, cs₁ * Cs + cs₂, cc₁, cc₂,
    fun a => (hM a).mono ?_ ?_⟩
  · exact Nat.mul_add_le_mul_add_of_le_mul_add (ht _) ct₁ ct₂
  · exact Nat.mul_add_le_mul_add_of_le_mul_add (hs _) cs₁ cs₂

theorem CSPACEFun.mono_space {α β : Type} {f : α → β} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {s₁ s₂ c : ℕ → ℕ} {Cs : ℕ}
    (h : CSPACEFun f enc encOut s₁ c) (hs : ∀ n, s₁ n ≤ Cs * s₂ n + Cs) :
    CSPACEFun f enc encOut s₂ c := by
  obtain ⟨k, State, hfin, M, cs₁, cs₂, cc₁, cc₂, t, hM⟩ := h
  exact ⟨k, State, hfin, M, cs₁ * Cs, cs₁ * Cs + cs₂, cc₁, cc₂, t, fun a =>
    (hM a).mono le_rfl (Nat.mul_add_le_mul_add_of_le_mul_add (hs _) cs₁ cs₂)⟩

theorem CTISP_mono_time_space {α : Type} {enc : α ↪ List Bool} {t₁ t₂ s₁ s₂ c : ℕ → ℕ}
    {Ct Cs : ℕ} (ht : ∀ n, t₁ n ≤ Ct * t₂ n + Ct) (hs : ∀ n, s₁ n ≤ Cs * s₂ n + Cs) :
    CTISP enc t₁ s₁ c ⊆ CTISP enc t₂ s₂ c :=
  fun _ ⟨f, hf, hA⟩ => ⟨f, hf.mono_time_space ht hs, hA⟩

theorem CSPACE_mono_space {α : Type} {enc : α ↪ List Bool} {s₁ s₂ c : ℕ → ℕ} {Cs : ℕ}
    (hs : ∀ n, s₁ n ≤ Cs * s₂ n + Cs) : CSPACE enc s₁ c ⊆ CSPACE enc s₂ c :=
  fun _ ⟨f, hf, hA⟩ => ⟨f, hf.mono_space hs, hA⟩

/-- Any ordinary deterministic `TISP` language belongs to `CTISP` with any catalytic bound `c`. -/
theorem TISP_subset_CTISP {α : Type} {enc : α ↪ List Bool} {t s c : ℕ → ℕ} :
    TISP enc t s ⊆ CTISP enc t s c := by
  intro A hA
  obtain ⟨c₁, hcomp, -⟩ := mem_TISP_iff_computableInO.mp hA
  obtain ⟨k, State, hfin, tm, htm⟩ := hcomp
  refine ⟨indicator A,
    ⟨k, State, hfin, CatalyticTM.liftTM tm, c₁, c₁, c₁, c₁, 0, 0, fun a => ?_⟩,
    fun a => indicator_eq_iff.mp rfl a⟩
  have hrun : tm.ComputesInTimeAndSpace (enc a) (encBool (indicator A a))
      (c₁ * t (enc a).length + c₁) (c₁ * s (enc a).length + c₁) :=
    ⟨(htm a).1,
      (htm a).2.1.mono (by dsimp only; rw [Nat.mul_add, Nat.mul_one]),
      (htm a).2.2.mono (by dsimp only; rw [Nat.mul_add, Nat.mul_one])⟩
  exact CatalyticTM.liftTM_computesCatalytically hrun _

/-- Any ordinary deterministic `DSPACE` language belongs to `CSPACE` with any catalytic bound. -/
theorem DSPACE_subset_CSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ} :
    DSPACE enc s ⊆ CSPACE enc s c := by
  intro A hA
  obtain ⟨c₁, c₂, t, hdec⟩ := mem_DSPACE_iff.mp hA
  obtain ⟨f, hf, hAf⟩ := decidableInTimeAndSpace_iff.mp hdec
  obtain ⟨k, State, hfin, tm, htm⟩ := hf
  refine ⟨f, ⟨k, State, hfin, CatalyticTM.liftTM tm, c₁, c₂, 0, 0, t, fun a => ?_⟩, hAf⟩
  exact CatalyticTM.liftTM_computesCatalytically (htm a) _

/-- Every logspace-computable function is in `CLPFun` (and hence `CLFun`). -/
theorem computableInLogSpace_to_CLPFun {α β : Type} {f : α → β} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} (hf : ComputableInLogSpace f enc encOut) : CLPFun f enc encOut := by
  obtain ⟨t, c, k, State, hfin, tm, htm⟩ := hf
  let _ : Finite State := hfin
  let _ : Fintype State := Fintype.ofFinite State
  obtain ⟨d, hd⟩ := MultiTapeNTM.exists_runsInTime_polynomial_of_runsInSpace_log tm.toMultiTapeNTM c
  refine ⟨Polynomial.C (2 * 2 ^ d) * (Polynomial.X + Polynomial.C 1) ^ d, 0,
    k, State, hfin, CatalyticTM.liftTM tm, 1, 0, c, c, 0, 0, fun a => ?_⟩
  have hrun := htm a
  have hclock : tm.RunsInTime (enc a) (polyClock d (enc a).length) :=
    hd hrun.2.2 hrun.2.1
  have hcomp : tm.ComputesInTimeAndSpace (enc a) (encOut (f a))
      (1 * (Polynomial.C (2 * 2 ^ d) * (Polynomial.X + Polynomial.C 1) ^ d).eval (enc a).length + 0)
      (c * Nat.log2 (enc a).length + c) := by
    refine ⟨hrun.1, hclock.mono ?_, hrun.2.2.mono (by ring_nf; omega)⟩
    simp only [polyClock, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, one_mul, add_zero, mul_pow]
    linarith
  exact CatalyticTM.liftTM_computesCatalytically hcomp _

theorem L_subset_CLP {α : Type} {enc : α ↪ List Bool} : L enc ⊆ CLP enc :=
  fun _ ⟨f, hf, hA⟩ => ⟨f, computableInLogSpace_to_CLPFun hf, hA⟩

theorem L_subset_CL {α : Type} {enc : α ↪ List Bool} : L enc ⊆ CL enc :=
  L_subset_CLP.trans CLP_subset_CL

/-! ### Native Oracle Catalytic Turing Machines (`oracle.tex:3-48`) -/

/-- One action of an oracle catalytic Turing machine: either an ordinary catalytic step that
optionally appends a bit to the write-only query buffer, or an oracle query that clears the query
buffer and branches on membership of the buffered word in the oracle language. -/
inductive CatalyticOracleAction (k : ℕ) (State : Type*) where
  /-- Ordinary catalytic step plus optional bit appended to the write-only query buffer. -/
  | step (act : CatalyticAction k State) (queryWrite : Option Bool)
  /-- Submit `queryBuf` to the oracle, clear `queryBuf`, and transition to `nextYes` or
  `nextNo`. -/
  | query (nextNo nextYes : State)

/-- Full instantaneous configuration of an oracle catalytic Turing machine, including its write-only
resetting query buffer. -/
@[ext]
structure CatalyticOracleCfg (k : ℕ) (State : Type*) (input : List Bool) (catLen : ℕ) where
  /-- Underlying catalytic machine configuration. -/
  base : CatalyticCfg k State input catLen
  /-- Write-only query buffer, cleared immediately upon each oracle query. -/
  queryBuf : List Bool

/-- Core configuration of an oracle catalytic Turing machine, forgetting the write-only output tape
and the write-only query buffer. Only the core can be read by transitions. -/
@[ext]
structure CatalyticOracleCore (k : ℕ) (State : Type*) (inputLen catLen : ℕ) where
  /-- Control state (`none` when halted). -/
  state : Option State
  /-- Input head position. -/
  inputPos : Fin (inputLen + 2)
  /-- Work-tape storage (state, work tapes, work heads). -/
  storage : Turing.Storage Bool State k
  /-- Catalytic head position. -/
  catPos : Fin (catLen + 2)
  /-- Catalytic tape contents. -/
  catTape : Fin catLen → Bool

namespace CatalyticOracleCfg

variable {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}

/-- Extract the observable core configuration (dropping `output` and `queryBuf`). -/
def core (cfg : CatalyticOracleCfg k State input catLen) :
    CatalyticOracleCore k State input.length catLen where
  state := cfg.base.tapes.state
  inputPos := cfg.base.tapes.inputPos
  storage := ⟨cfg.base.tapes.state, cfg.base.tapes.workTapes, cfg.base.tapes.workTapePos⟩
  catPos := cfg.base.catPos
  catTape := cfg.base.catTape

/-- Initial configuration of an oracle catalytic Turing machine. -/
@[expose] def init (q₀ : State) (input : List Bool) (τ : Fin catLen → Bool) :
    CatalyticOracleCfg k State input catLen where
  base := CatalyticCfg.init q₀ input τ
  queryBuf := []

@[simp]
theorem init_base (q₀ : State) (input : List Bool) (τ : Fin catLen → Bool) :
    (init (k := k) q₀ input τ).base = CatalyticCfg.init q₀ input τ := by
  simp [init]

@[simp]
theorem init_queryBuf (q₀ : State) (input : List Bool) (τ : Fin catLen → Bool) :
    (init (k := k) q₀ input τ).queryBuf = [] := by
  simp [init]

end CatalyticOracleCfg

/-- A deterministic binary oracle catalytic multi-tape Turing machine with `k` work tapes and a
write-only resetting query tape. -/
structure CatalyticOracleTM (k : ℕ) (State : Type*) where
  /-- Initial control state. -/
  q₀ : State
  /-- Transition function inspecting only control state, input symbol, work-tape symbols, and
  catalytic symbol (never `output` or `queryBuf`). -/
  tr : State → Option Bool → (Fin k → Option Bool) → Option Bool →
    CatalyticOracleAction k State

namespace CatalyticOracleTM

variable {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}

/-- One deterministic step of `M` relative to oracle language `A : Set (List Bool)`. -/
@[expose] noncomputable def step (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) :
    CatalyticOracleCfg k State input catLen :=
  let _ := Classical.propDecidable
  match cfg.base.tapes.state with
  | none => cfg
  | some q =>
    match M.tr q cfg.base.tapes.inputSymbol cfg.base.tapes.workTapeSymbols cfg.base.catSymbol with
    | .step act qb =>
      ⟨act.apply cfg.base, cfg.queryBuf ++ qb.toList⟩
    | .query nextNo nextYes =>
      let next := if cfg.queryBuf ∈ A then nextYes else nextNo
      ⟨{ cfg.base with tapes := { cfg.base.tapes with state := some next } }, []⟩

/-- Iterate `step A` for `t` steps from `cfg`. -/
@[expose] noncomputable def runFrom (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) (t : ℕ) :
    CatalyticOracleCfg k State input catLen :=
  (M.step A)^[t] cfg

/-- Initial configuration of `M` on `input` with initial catalytic tape `τ`. -/
@[expose] def initCfg (M : CatalyticOracleTM k State) (input : List Bool) (τ : Fin catLen → Bool) :
    CatalyticOracleCfg k State input catLen :=
  CatalyticOracleCfg.init M.q₀ input τ

/-- Run `M` with oracle `A` from `initCfg input τ` for `t` steps. -/
@[expose] noncomputable def run (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (input : List Bool) (τ : Fin catLen → Bool) (t : ℕ) :
    CatalyticOracleCfg k State input catLen :=
  M.runFrom A (M.initCfg input τ) t

@[simp]
theorem step_of_halted (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    {cfg : CatalyticOracleCfg k State input catLen} (h : cfg.base.tapes.state = none) :
    M.step A cfg = cfg := by
  simp [step, h]

@[simp]
theorem runFrom_zero (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) : M.runFrom A cfg 0 = cfg := by
  simp [runFrom]

theorem runFrom_succ (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) (t : ℕ) :
    M.runFrom A cfg (t + 1) = M.step A (M.runFrom A cfg t) :=
  Function.iterate_succ_apply' _ _ _

theorem runFrom_add (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) (t₁ t₂ : ℕ) :
    M.runFrom A cfg (t₁ + t₂) = M.runFrom A (M.runFrom A cfg t₁) t₂ := by
  simp only [runFrom, Nat.add_comm t₁ t₂, Function.iterate_add_apply]

theorem runFrom_eq_of_halted (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : (M.runFrom A cfg t₁).base.tapes.state = none) :
    M.runFrom A cfg t₂ = M.runFrom A cfg t₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, runFrom_succ, ih (Nat.le_add_right _ _), step_of_halted A M h]

/-- Distinct cells visited on work tape `i` during steps `0 .. t`. -/
@[expose] noncomputable def visitedByTape (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) (t : ℕ) (i : Fin k) : Finset ℤ :=
  (Finset.range (t + 1)).image fun j => (M.runFrom A cfg j).base.tapes.workTapePos i

/-- Total work-tape space used over `t` steps. -/
@[expose] noncomputable def workSpace (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) (t : ℕ) : ℕ :=
  ∑ i : Fin k, (M.visitedByTape A cfg t i).card

theorem visitedByTape_mono (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (i : Fin k) :
    M.visitedByTape A cfg t₁ i ⊆ M.visitedByTape A cfg t₂ i :=
  Finset.image_subset_image fun j hj => by
    simp only [Finset.mem_range] at hj ⊢
    omega

theorem workSpace_mono (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    M.workSpace A cfg t₁ ≤ M.workSpace A cfg t₂ :=
  Finset.sum_le_sum fun i _ => Finset.card_le_card (M.visitedByTape_mono A cfg h i)

theorem workSpace_eq_of_halted (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : (M.runFrom A cfg t₁).base.tapes.state = none) :
    M.workSpace A cfg t₂ = M.workSpace A cfg t₁ := by
  refine Finset.sum_congr rfl fun i _ => congrArg Finset.card ?_
  apply Finset.Subset.antisymm _ (M.visitedByTape_mono A cfg hle i)
  intro z hz
  simp only [visitedByTape, Finset.mem_image, Finset.mem_range] at hz ⊢
  obtain ⟨j, hj, rfl⟩ := hz
  by_cases hlt : j ≤ t₁
  · exact ⟨j, by omega, rfl⟩
  · refine ⟨t₁, by omega, ?_⟩
    rw [M.runFrom_eq_of_halted A cfg (by omega : t₁ ≤ j) h]

/-- `M` with oracle `A` computes `out` catalytically from `input` with catalytic tape length
`catLen`, time bound `t`, and work-space bound `s`. -/
@[expose] def ComputesCatalyticallyWithOracle (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (input : List Bool) (catLen : ℕ) (out : List Bool) (t s : ℕ) : Prop :=
  ∀ τ : Fin catLen → Bool,
    (M.run A input τ t).base.tapes.state = none ∧
    (M.run A input τ t).base.tapes.output = out ∧
    (M.run A input τ t).base.catTape = τ ∧
    M.workSpace A (M.initCfg input τ) t ≤ s

theorem ComputesCatalyticallyWithOracle.mono {A : Set (List Bool)}
    {M : CatalyticOracleTM k State} {input out : List Bool} {catLen t t' s s' : ℕ}
    (h : M.ComputesCatalyticallyWithOracle A input catLen out t s)
    (ht : t ≤ t') (hs : s ≤ s') :
    M.ComputesCatalyticallyWithOracle A input catLen out t' s' := by
  intro τ
  obtain ⟨hhalt, hout, hcat, hspace⟩ := h τ
  have heq : M.run A input τ t' = M.run A input τ t :=
    M.runFrom_eq_of_halted A (M.initCfg input τ) ht hhalt
  refine ⟨heq ▸ hhalt, heq ▸ hout, heq ▸ hcat, ?_⟩
  rw [M.workSpace_eq_of_halted A (M.initCfg input τ) ht hhalt]
  exact hspace.trans hs

/-- Lift an oracle-free `CatalyticTM` to a `CatalyticOracleTM` that makes no queries. -/
@[expose] def liftCatalytic (M : CatalyticTM k State) : CatalyticOracleTM k State where
  q₀ := M.q₀
  tr q inp work cat := .step (M.tr q inp work cat) none

theorem runFrom_liftCatalytic (A : Set (List Bool)) (M : CatalyticTM k State)
    (cfg : CatalyticCfg k State input catLen) (qbuf : List Bool) (t : ℕ) :
    (liftCatalytic M).runFrom A ⟨cfg, qbuf⟩ t = ⟨M.runFrom cfg t, qbuf⟩ := by
  induction t with
  | zero => simp [runFrom]
  | succ t ih =>
    rw [runFrom_succ, ih, CatalyticTM.runFrom_succ]
    unfold step liftCatalytic CatalyticTM.step
    cases hq : (M.runFrom cfg t).tapes.state <;> simp

theorem liftCatalytic_computes (A : Set (List Bool)) {M : CatalyticTM k State}
    {input out : List Bool} {catLen t s : ℕ}
    (h : M.ComputesCatalytically input catLen out t s) :
    (liftCatalytic M).ComputesCatalyticallyWithOracle A input catLen out t s := by
  intro τ
  obtain ⟨hhalt, hout, hcat, hspace⟩ := h τ
  have hinit : (liftCatalytic M).initCfg input τ = ⟨M.initCfg input τ, []⟩ := by
    simp [initCfg, CatalyticTM.initCfg, liftCatalytic, CatalyticOracleCfg.init]
  have hrun : ∀ j, (liftCatalytic M).run A input τ j = ⟨M.run input τ j, []⟩ := fun j => by
    unfold run CatalyticTM.run
    rw [hinit]
    exact runFrom_liftCatalytic A M (M.initCfg input τ) [] j
  refine ⟨by rw [hrun]; exact hhalt, by rw [hrun]; exact hout, by rw [hrun]; exact hcat, ?_⟩
  have hws : (liftCatalytic M).workSpace A ((liftCatalytic M).initCfg input τ) t =
      M.workSpace (M.initCfg input τ) t := by
    refine Finset.sum_congr rfl fun i _ => congrArg Finset.card ?_
    simp [visitedByTape, CatalyticTM.visitedByTape, show ∀ j,
      ((liftCatalytic M).runFrom A ((liftCatalytic M).initCfg input τ) j) =
        ⟨M.runFrom (M.initCfg input τ) j, []⟩ from hrun]
  rw [hws]
  exact hspace

end CatalyticOracleTM

/-! ### Oracle Catalytic Complexity Classes -/

/-- Functions computable in simultaneous catalytic time `O(t n)`, workspace `O(s n)`, and
catalytic space `O(c n)` with oracle `A`. -/
@[expose] def CTISPFunWithOracle (A : Set (List Bool)) {α β : Type} (f : α → β)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) (t s c : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : CatalyticOracleTM k State)
    (ct₁ ct₂ cs₁ cs₂ cc₁ cc₂ : ℕ),
    ∀ a, M.ComputesCatalyticallyWithOracle A (enc a) (cc₁ * c (enc a).length + cc₂)
      (encOut (f a)) (ct₁ * t (enc a).length + ct₂) (cs₁ * s (enc a).length + cs₂)

/-- Functions computable in catalytic workspace `O(s n)` and catalytic space `O(c n)` with
oracle `A`. -/
@[expose] def CSPACEFunWithOracle (A : Set (List Bool)) {α β : Type} (f : α → β)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) (s c : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : CatalyticOracleTM k State)
    (cs₁ cs₂ cc₁ cc₂ : ℕ) (t : α → ℕ),
    ∀ a, M.ComputesCatalyticallyWithOracle A (enc a) (cc₁ * c (enc a).length + cc₂)
      (encOut (f a)) (t a) (cs₁ * s (enc a).length + cs₂)

/-- Functions computable in `CLP^A`. -/
@[expose] def CLPFunWithOracle (A : Set (List Bool)) {α β : Type} (f : α → β)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pt pc : Polynomial ℕ),
    CTISPFunWithOracle A f enc encOut (fun n => pt.eval n) Nat.log2 (fun n => pc.eval n)

/-- Functions computable in `CL^A`. -/
@[expose] def CLFunWithOracle (A : Set (List Bool)) {α β : Type} (f : α → β)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pc : Polynomial ℕ), CSPACEFunWithOracle A f enc encOut Nat.log2 (fun n => pc.eval n)

/-- Languages decided in `CTISP[O(t), O(s), O(c)]^A`. -/
@[expose] def CTISPWithOracle (A : Set (List Bool)) {α : Type} (enc : α ↪ List Bool)
    (t s c : ℕ → ℕ) : Set (Set α) :=
  {L | ∃ f : α → Bool, CTISPFunWithOracle A f enc encBool t s c ∧ ∀ a, a ∈ L ↔ f a = true}

/-- Languages decided in `CSPACE[O(s), O(c)]^A`. -/
@[expose] def CSPACEWithOracle (A : Set (List Bool)) {α : Type} (enc : α ↪ List Bool)
    (s c : ℕ → ℕ) : Set (Set α) :=
  {L | ∃ f : α → Bool, CSPACEFunWithOracle A f enc encBool s c ∧ ∀ a, a ∈ L ↔ f a = true}

/-- Languages decided in `CLP^A`. -/
@[expose] def CLPWithOracle (A : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, CLPFunWithOracle A f enc encBool ∧ ∀ a, a ∈ L ↔ f a = true}

/-- Languages decided in `CL^A` (`oracle.tex:3-4`). -/
@[expose] def CLWithOracle (A : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, CLFunWithOracle A f enc encBool ∧ ∀ a, a ∈ L ↔ f a = true}

theorem CTISPFunWithOracle.toCSPACEFunWithOracle {A : Set (List Bool)} {α β : Type} {f : α → β}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool} {t s c : ℕ → ℕ}
    (h : CTISPFunWithOracle A f enc encOut t s c) : CSPACEFunWithOracle A f enc encOut s c := by
  obtain ⟨k, State, hfin, M, ct₁, ct₂, cs₁, cs₂, cc₁, cc₂, hM⟩ := h
  exact ⟨k, State, hfin, M, cs₁, cs₂, cc₁, cc₂, fun a => ct₁ * t (enc a).length + ct₂, hM⟩

theorem CTISPWithOracle_subset_CSPACEWithOracle {A : Set (List Bool)} {α : Type}
    {enc : α ↪ List Bool} {t s c : ℕ → ℕ} :
    CTISPWithOracle A enc t s c ⊆ CSPACEWithOracle A enc s c :=
  fun _ ⟨f, hf, hL⟩ => ⟨f, hf.toCSPACEFunWithOracle, hL⟩

theorem CLPWithOracle_subset_CLWithOracle {A : Set (List Bool)} {α : Type}
    {enc : α ↪ List Bool} : CLPWithOracle A enc ⊆ CLWithOracle A enc :=
  fun _ ⟨f, ⟨_, pc, hf⟩, hL⟩ => ⟨f, ⟨pc, hf.toCSPACEFunWithOracle⟩, hL⟩

theorem CTISP_subset_CTISPWithOracle {A : Set (List Bool)} {α : Type}
    {enc : α ↪ List Bool} {t s c : ℕ → ℕ} :
    CTISP enc t s c ⊆ CTISPWithOracle A enc t s c := by
  rintro L ⟨f, ⟨k, State, hfin, M, ct₁, ct₂, cs₁, cs₂, cc₁, cc₂, hM⟩, hL⟩
  exact ⟨f, ⟨k, State, hfin, CatalyticOracleTM.liftCatalytic M, ct₁, ct₂, cs₁, cs₂, cc₁, cc₂,
    fun a => CatalyticOracleTM.liftCatalytic_computes A (hM a)⟩, hL⟩

theorem CL_subset_CLWithOracle {A : Set (List Bool)} {α : Type} {enc : α ↪ List Bool} :
    CL enc ⊆ CLWithOracle A enc := by
  rintro L ⟨f, ⟨pc, k, State, hfin, M, cs₁, cs₂, cc₁, cc₂, t, hM⟩, hL⟩
  exact ⟨f, ⟨pc, k, State, hfin, CatalyticOracleTM.liftCatalytic M, cs₁, cs₂, cc₁, cc₂, t,
    fun a => CatalyticOracleTM.liftCatalytic_computes A (hM a)⟩, hL⟩

/-! ### Semantic API Lemmas -/

theorem CatalyticCfg.catSymbol_eq {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (cfg : CatalyticCfg k State input catLen) :
    cfg.catSymbol =
      if h₁ : cfg.catPos.val = 0 then none
      else if h₂ : cfg.catPos.val = catLen + 1 then none
      else some (cfg.catTape ⟨cfg.catPos.val - 1, by have := cfg.catPos.isLt; omega⟩) := rfl

theorem CatalyticCfg.init_eq {k : ℕ} {State : Type*} {catLen : ℕ} (q₀ : State) (input : List Bool)
    (τ : Fin catLen → Bool) :
    CatalyticCfg.init (k := k) q₀ input τ =
      { tapes := Turing.Cfg.init q₀ input, catTape := τ, catPos := 0 } := rfl

theorem CatalyticCfg.mapState_eq {k : ℕ} {State State' : Type*} {input : List Bool} {catLen : ℕ}
    (f : Option State → Option State') (cfg : CatalyticCfg k State input catLen) :
    cfg.mapState f =
      { tapes := cfg.tapes.mapState f, catTape := cfg.catTape, catPos := cfg.catPos } := rfl

theorem CatalyticAction.apply_eq {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (act : CatalyticAction k State) (cfg : CatalyticCfg k State input catLen) :
    act.apply cfg =
      { tapes := act.base.apply cfg.tapes
        catTape :=
          match act.catWrite with
          | none => cfg.catTape
          | some b =>
            if h₁ : cfg.catPos.val = 0 then cfg.catTape
            else if h₂ : cfg.catPos.val = catLen + 1 then cfg.catTape
            else Function.update cfg.catTape
              ⟨cfg.catPos.val - 1, by have := cfg.catPos.isLt; omega⟩ b
        catPos := Turing.moveInputPos cfg.catPos act.catMove } := rfl

theorem CatalyticTM.step_eq {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen) :
    M.step cfg =
      match cfg.tapes.state with
      | none => cfg
      | some q =>
        (M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.catSymbol).apply cfg := rfl

theorem CatalyticTM.runFrom_eq {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen) (t : ℕ) :
    M.runFrom cfg t = (M.step)^[t] cfg := rfl

theorem CatalyticTM.initCfg_eq {k : ℕ} {State : Type*} {catLen : ℕ} (M : CatalyticTM k State)
    (input : List Bool) (τ : Fin catLen → Bool) :
    M.initCfg input τ = CatalyticCfg.init M.q₀ input τ := rfl

theorem CatalyticTM.run_eq {k : ℕ} {State : Type*} {catLen : ℕ} (M : CatalyticTM k State)
    (input : List Bool) (τ : Fin catLen → Bool) (t : ℕ) :
    M.run input τ t = M.runFrom (M.initCfg input τ) t := rfl

theorem CatalyticTM.visitedByTape_eq {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen) (t : ℕ) (i : Fin k) :
    M.visitedByTape cfg t i =
      (Finset.range (t + 1)).image fun j => (M.runFrom cfg j).tapes.workTapePos i := rfl

theorem CatalyticTM.workSpace_eq {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (M : CatalyticTM k State) (cfg : CatalyticCfg k State input catLen) (t : ℕ) :
    M.workSpace cfg t = ∑ i : Fin k, (M.visitedByTape cfg t i).card := rfl

theorem CatalyticOracleCfg.init_eq {k : ℕ} {State : Type*} {catLen : ℕ} (q₀ : State)
    (input : List Bool) (τ : Fin catLen → Bool) :
    CatalyticOracleCfg.init (k := k) q₀ input τ =
      { base := CatalyticCfg.init q₀ input τ, queryBuf := [] } := rfl

theorem CatalyticOracleTM.step_eq {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) :
    M.step A cfg =
      let _ := Classical.propDecidable
      match cfg.base.tapes.state with
      | none => cfg
      | some q =>
        match M.tr q cfg.base.tapes.inputSymbol cfg.base.tapes.workTapeSymbols
            cfg.base.catSymbol with
        | .step act qb => ⟨act.apply cfg.base, cfg.queryBuf ++ qb.toList⟩
        | .query nextNo nextYes =>
          let next := if cfg.queryBuf ∈ A then nextYes else nextNo
          ⟨{ cfg.base with tapes := { cfg.base.tapes with state := some next } }, []⟩ := rfl

theorem CatalyticOracleTM.runFrom_eq {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) (t : ℕ) :
    M.runFrom A cfg t = (M.step A)^[t] cfg := rfl

theorem CatalyticOracleTM.initCfg_eq {k : ℕ} {State : Type*} {catLen : ℕ}
    (M : CatalyticOracleTM k State) (input : List Bool) (τ : Fin catLen → Bool) :
    M.initCfg input τ = CatalyticOracleCfg.init M.q₀ input τ := rfl

theorem CatalyticOracleTM.run_eq {k : ℕ} {State : Type*} {catLen : ℕ}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State) (input : List Bool)
    (τ : Fin catLen → Bool) (t : ℕ) :
    M.run A input τ t = M.runFrom A (M.initCfg input τ) t := rfl

theorem CatalyticOracleTM.visitedByTape_eq {k : ℕ} {State : Type*} {input : List Bool}
    {catLen : ℕ} (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) (t : ℕ) (i : Fin k) :
    M.visitedByTape A cfg t i =
      (Finset.range (t + 1)).image fun j => (M.runFrom A cfg j).base.tapes.workTapePos i := rfl

theorem CatalyticOracleTM.workSpace_eq {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) (t : ℕ) :
    M.workSpace A cfg t = ∑ i : Fin k, (M.visitedByTape A cfg t i).card := rfl

theorem CatalyticOracleTM.liftCatalytic_eq {k : ℕ} {State : Type*} (M : CatalyticTM k State) :
    CatalyticOracleTM.liftCatalytic M =
      { q₀ := M.q₀, tr := fun q inp work cat => .step (M.tr q inp work cat) none } := rfl

end Papers.arxiv_2512_09374
