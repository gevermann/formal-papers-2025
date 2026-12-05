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

public import Papers.arxiv_2512_09374.CatalyticMachine

/-!
# One-Way In-Place Logspace Machine Definitions

Core definitions, semantics, and API lemmas for the restricted in-place logspace transducer model
`1way-inplaceFL` (`oracle.tex:105-154`): `OneWayInPlaceAction`, `OneWayInPlaceCfg`,
`OneWayInPlaceTM`, `OneWayInPlaceFLWithAux`, and `OneWayInPlaceFL`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### One-Way In-Place Logspace (`oracle.tex:105-154`) -/

/-- One action of a `1way-inplaceFL` transducer on a read-only auxiliary input tape, a shared
read/write input-output tape, and `k` work tapes. The write head advances right by one cell
whenever `ioWrite = some b`; the read head moves by `readMove`, clamped to stay at or to the right
of the write head so previously written cells are never read back. -/
@[ext]
structure OneWayInPlaceAction (k : ℕ) (State : Type*) where
  /-- Movement of the read-only auxiliary input head. -/
  auxMove : SignType
  /-- Action on the `k` work tapes. -/
  workTapes : Fin k → Option (Option Bool) × SignType
  /-- Next control state (`none` to halt). -/
  state : Option State
  /-- Movement attempt of the read head on the shared input/output tape. -/
  readMove : SignType
  /-- Optional bit written at the write head (advancing the write head by one if `< p`). -/
  ioWrite : Option Bool

/-- Configuration of a `1way-inplaceFL` machine with read-only auxiliary input `aux` and shared
read/write tape of length `p`. Positions `< writePos` have already been written; positions
`≥ writePos` hold the unread suffix of the original input. -/
@[ext]
structure OneWayInPlaceCfg (k : ℕ) (State : Type*) (aux : List Bool) (p : ℕ) where
  /-- Control state (`none` when halted). -/
  state : Option State
  /-- Position of the head on the read-only auxiliary input tape. -/
  auxPos : Fin (aux.length + 2)
  /-- Contents of the shared `p`-bit input/output tape. -/
  ioTape : Fin p → Bool
  /-- Number of output bits written so far (`0 .. p`). -/
  writePos : Fin (p + 1)
  /-- Current read-head position (`writePos .. p + 1`, shifted by one on the unread suffix). -/
  readPos : Fin (p + 2)
  /-- Work tapes. -/
  workTapes : Fin k → ℤ → Option Bool
  /-- Work-tape head positions. -/
  workTapePos : Fin k → ℤ

namespace OneWayInPlaceCfg

variable {k p : ℕ} {State : Type*} {aux : List Bool}

/-- Symbol currently under the auxiliary input head. -/
@[expose] def auxSymbol (cfg : OneWayInPlaceCfg k State aux p) : Option Bool :=
  if h₁ : cfg.auxPos.val = 0 then none
  else if h₂ : cfg.auxPos.val = aux.length + 1 then none
  else some (aux[cfg.auxPos.val - 1]'(by have := cfg.auxPos.isLt; omega))

/-- Read symbol under the read head: `none` when `readPos ≤ writePos` or `readPos = p + 1`, and
`some (ioTape ⟨readPos - 1, _⟩)` when `writePos < readPos ≤ p`. -/
@[expose] def readSymbol (cfg : OneWayInPlaceCfg k State aux p) : Option Bool :=
  if h₁ : cfg.readPos.val ≤ cfg.writePos.val then none
  else if h₂ : cfg.readPos.val = p + 1 then none
  else some (cfg.ioTape ⟨cfg.readPos.val - 1, by have := cfg.readPos.isLt; omega⟩)

/-- Move `readPos` by `m`, clamped into `[w, p + 1]` where `w` is the new `writePos`. -/
@[expose] def clampReadPos (w : Fin (p + 1)) (r : Fin (p + 2)) (m : SignType) : Fin (p + 2) :=
  let raw : ℤ := (r.val : ℤ) + (m.cast : ℤ)
  let lo : ℤ := max (w.val : ℤ) raw
  let hi : ℤ := min ((p : ℤ) + 1) lo
  ⟨hi.toNat, by omega⟩

theorem clampReadPos_val (w : Fin (p + 1)) (r : Fin (p + 2)) (m : SignType) :
    (clampReadPos w r m).val =
      min (p + 1) (max w.val (match m with | 0 => r.val | -1 => r.val - 1 | 1 => r.val + 1)) := by
  unfold clampReadPos
  cases m <;> simp [SignType.cast] <;> omega

/-- Initial `1way-inplaceFL` configuration on auxiliary input `aux` and `z : Fin p → Bool`. -/
@[expose] def init (q₀ : State) (aux : List Bool) (z : Fin p → Bool) :
    OneWayInPlaceCfg k State aux p where
  state := some q₀
  auxPos := 0
  ioTape := z
  writePos := 0
  readPos := 0
  workTapes := fun _ _ => none
  workTapePos := fun _ => 0

end OneWayInPlaceCfg

/-- Apply one `OneWayInPlaceAction` to a configuration. -/
@[expose] def OneWayInPlaceAction.apply {k p : ℕ} {State : Type*} {aux : List Bool}
    (act : OneWayInPlaceAction k State) (cfg : OneWayInPlaceCfg k State aux p) :
    OneWayInPlaceCfg k State aux p :=
  let nextTape : Fin p → Bool :=
    match act.ioWrite with
    | none => cfg.ioTape
    | some b =>
      if h : cfg.writePos.val < p then Function.update cfg.ioTape ⟨cfg.writePos.val, h⟩ b
      else cfg.ioTape
  let nextWrite : Fin (p + 1) :=
    match act.ioWrite with
    | none => cfg.writePos
    | some _ =>
      if h : cfg.writePos.val < p then ⟨cfg.writePos.val + 1, by omega⟩ else cfg.writePos
  { state := act.state
    auxPos := Turing.moveInputPos cfg.auxPos act.auxMove
    ioTape := nextTape
    writePos := nextWrite
    readPos := OneWayInPlaceCfg.clampReadPos nextWrite cfg.readPos act.readMove
    workTapes := fun i =>
      match (act.workTapes i).1 with
      | none => cfg.workTapes i
      | some o => Function.update (cfg.workTapes i) (cfg.workTapePos i) o
    workTapePos := fun i => cfg.workTapePos i + ((act.workTapes i).2.cast : ℤ) }

/-- A `1way-inplaceFL` machine with `k` work tapes (`oracle.tex:105-154`). -/
structure OneWayInPlaceTM (k : ℕ) (State : Type*) where
  /-- Initial control state. -/
  q₀ : State
  /-- Transition function reading control state, auxiliary symbol, unread tape symbol, and
  work-tape symbols. -/
  tr : State → Option Bool → Option Bool → (Fin k → Option Bool) → OneWayInPlaceAction k State

namespace OneWayInPlaceTM

variable {k p : ℕ} {State : Type*} {aux : List Bool}

/-- One step of a `OneWayInPlaceTM`; halted configurations are fixed. -/
@[expose] def step (M : OneWayInPlaceTM k State) (cfg : OneWayInPlaceCfg k State aux p) :
    OneWayInPlaceCfg k State aux p :=
  match cfg.state with
  | none => cfg
  | some q =>
    (M.tr q cfg.auxSymbol cfg.readSymbol (fun i => cfg.workTapes i (cfg.workTapePos i))).apply cfg

/-- Iterate `step` for `t` steps. -/
@[expose] def runFrom (M : OneWayInPlaceTM k State) (cfg : OneWayInPlaceCfg k State aux p) (t : ℕ) :
    OneWayInPlaceCfg k State aux p :=
  (M.step)^[t] cfg

/-- Run `M` from `init` on `(aux, z)` for `t` steps. -/
@[expose] def run (M : OneWayInPlaceTM k State) (aux : List Bool) (z : Fin p → Bool) (t : ℕ) :
    OneWayInPlaceCfg k State aux p :=
  M.runFrom (OneWayInPlaceCfg.init M.q₀ aux z) t

@[simp]
theorem step_of_halted (M : OneWayInPlaceTM k State) {cfg : OneWayInPlaceCfg k State aux p}
    (h : cfg.state = none) : M.step cfg = cfg := by
  simp [step, h]

theorem runFrom_succ (M : OneWayInPlaceTM k State) (cfg : OneWayInPlaceCfg k State aux p) (t : ℕ) :
    M.runFrom cfg (t + 1) = M.step (M.runFrom cfg t) :=
  Function.iterate_succ_apply' _ _ _

theorem runFrom_eq_of_halted (M : OneWayInPlaceTM k State) (cfg : OneWayInPlaceCfg k State aux p)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : (M.runFrom cfg t₁).state = none) :
    M.runFrom cfg t₂ = M.runFrom cfg t₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, runFrom_succ, ih (Nat.le_add_right _ _), step_of_halted M h]

/-- Work-tape cells visited on tape `i` during steps `0 .. t`. -/
@[expose] def visitedByTape (M : OneWayInPlaceTM k State) (cfg : OneWayInPlaceCfg k State aux p)
    (t : ℕ) (i : Fin k) : Finset ℤ :=
  (Finset.range (t + 1)).image fun j => (M.runFrom cfg j).workTapePos i

/-- Total work-tape space used over `t` steps. -/
@[expose] def workSpace (M : OneWayInPlaceTM k State) (cfg : OneWayInPlaceCfg k State aux p)
    (t : ℕ) : ℕ :=
  ∑ i : Fin k, (M.visitedByTape cfg t i).card

/-- Fundamental invariant of `1way-inplaceFL`: at every step `t`, every unread position
`i ≥ writePos` still holds the original input bit `z i`. -/
theorem unread_suffix_eq_orig (M : OneWayInPlaceTM k State) (aux : List Bool) (z : Fin p → Bool)
    (t : ℕ) :
    ∀ i : Fin p, (M.run aux z t).writePos.val ≤ i.val → (M.run aux z t).ioTape i = z i := by
  induction t with
  | zero => intro i _; rfl
  | succ t ih =>
    intro i hi
    have hstep : M.run aux z (t + 1) = M.step (M.run aux z t) := Function.iterate_succ_apply' _ _ _
    rw [hstep] at hi ⊢; unfold step at hi ⊢
    cases hq : (M.run aux z t).state with
    | none => simp only [hq] at hi ⊢; exact ih i hi
    | some q =>
      simp only [hq] at hi ⊢
      set act := M.tr q (M.run aux z t).auxSymbol (M.run aux z t).readSymbol
        (fun j => (M.run aux z t).workTapes j ((M.run aux z t).workTapePos j))
      change (act.apply (M.run aux z t)).writePos.val ≤ i.val at hi
      change (act.apply (M.run aux z t)).ioTape i = z i
      unfold OneWayInPlaceAction.apply at hi ⊢
      cases hw : act.ioWrite with
      | none => simp only [hw] at hi ⊢; exact ih i hi
      | some b =>
        simp only [hw] at hi ⊢
        split_ifs at hi ⊢ with hlt
        · dsimp only at hi
          have hne : i ≠ ⟨(M.run aux z t).writePos.val, hlt⟩ := fun heq => by
            have := congrArg Fin.val heq; dsimp only at this; omega
          rw [Function.update_of_ne hne]; exact ih i (by omega)
        · exact ih i hi

/-- Consequently, at every step `t`, `readSymbol` depends ONLY on the original input `z`,
`writePos`, and `readPos` (never on any previously written output bit). -/
theorem readSymbol_eq_orig (M : OneWayInPlaceTM k State) (aux : List Bool) (z : Fin p → Bool)
    (t : ℕ) :
    (M.run aux z t).readSymbol =
      if h₁ : (M.run aux z t).readPos.val ≤ (M.run aux z t).writePos.val then none
      else if h₂ : (M.run aux z t).readPos.val = p + 1 then none
      else some (z ⟨(M.run aux z t).readPos.val - 1,
        by have := (M.run aux z t).readPos.isLt; omega⟩) := by
  unfold OneWayInPlaceCfg.readSymbol
  split_ifs with h₁ h₂
  · rfl
  · rfl
  · congr 1
    exact M.unread_suffix_eq_orig aux z t
      ⟨(M.run aux z t).readPos.val - 1, by have := (M.run aux z t).readPos.isLt; omega⟩
      (by dsimp only; omega)

end OneWayInPlaceTM

/-- Length-preserving functions `(aux, z) ↦ z'` computable in `1way-inplaceFL` with read-only
auxiliary input `aux` and `O(log (|aux| + |z|))` workspace. -/
@[expose] def OneWayInPlaceFLWithAux (f : List Bool × List Bool → List Bool) : Prop :=
  (∀ p, (f p).length = p.2.length) ∧
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : OneWayInPlaceTM k State)
    (c : ℕ) (t : List Bool × List Bool → ℕ),
    ∀ p : List Bool × List Bool,
      let orig : Fin p.2.length → Bool := fun i => p.2[i]
      let final := M.run p.1 orig (t p)
      final.state = none ∧
      final.writePos.val = p.2.length ∧
      List.ofFn final.ioTape = f p ∧
      M.workSpace (OneWayInPlaceCfg.init M.q₀ p.1 orig) (t p) ≤
        c * (Nat.log2 (p.1.length + p.2.length) + 1)

/-- Length-preserving functions `z ↦ z'` computable in `1way-inplaceFL` (`oracle.tex:105-154`,
no auxiliary input). -/
@[expose] def OneWayInPlaceFL (f : List Bool → List Bool) : Prop :=
  OneWayInPlaceFLWithAux (fun p => f p.2)


/-! ### Semantic API Lemmas for `OneWayInPlace*` -/

theorem OneWayInPlaceCfg.auxSymbol_eq {k p : ℕ} {State : Type*} {aux : List Bool}
    (cfg : OneWayInPlaceCfg k State aux p) :
    cfg.auxSymbol =
      if h₁ : cfg.auxPos.val = 0 then none
      else if h₂ : cfg.auxPos.val = aux.length + 1 then none
      else some (aux[cfg.auxPos.val - 1]'(by have := cfg.auxPos.isLt; omega)) := rfl

theorem OneWayInPlaceCfg.readSymbol_eq {k p : ℕ} {State : Type*} {aux : List Bool}
    (cfg : OneWayInPlaceCfg k State aux p) :
    cfg.readSymbol =
      if h₁ : cfg.readPos.val ≤ cfg.writePos.val then none
      else if h₂ : cfg.readPos.val = p + 1 then none
      else some (cfg.ioTape ⟨cfg.readPos.val - 1, by have := cfg.readPos.isLt; omega⟩) := rfl

theorem OneWayInPlaceCfg.init_eq {k p : ℕ} {State : Type*} (q₀ : State) (aux : List Bool)
    (z : Fin p → Bool) :
    OneWayInPlaceCfg.init (k := k) q₀ aux z =
      { state := some q₀
        auxPos := 0
        ioTape := z
        writePos := 0
        readPos := 0
        workTapes := fun _ _ => none
        workTapePos := fun _ => 0 } := rfl

theorem OneWayInPlaceAction.apply_eq {k p : ℕ} {State : Type*} {aux : List Bool}
    (act : OneWayInPlaceAction k State) (cfg : OneWayInPlaceCfg k State aux p) :
    act.apply cfg =
      let nextTape : Fin p → Bool :=
        match act.ioWrite with
        | none => cfg.ioTape
        | some b =>
          if h : cfg.writePos.val < p then Function.update cfg.ioTape ⟨cfg.writePos.val, h⟩ b
          else cfg.ioTape
      let nextWrite : Fin (p + 1) :=
        match act.ioWrite with
        | none => cfg.writePos
        | some _ =>
          if h : cfg.writePos.val < p then ⟨cfg.writePos.val + 1, by omega⟩ else cfg.writePos
      { state := act.state
        auxPos := Turing.moveInputPos cfg.auxPos act.auxMove
        ioTape := nextTape
        writePos := nextWrite
        readPos := OneWayInPlaceCfg.clampReadPos nextWrite cfg.readPos act.readMove
        workTapes := fun i =>
          match (act.workTapes i).1 with
          | none => cfg.workTapes i
          | some o => Function.update (cfg.workTapes i) (cfg.workTapePos i) o
        workTapePos := fun i => cfg.workTapePos i + ((act.workTapes i).2.cast : ℤ) } := rfl

theorem OneWayInPlaceTM.step_eq {k p : ℕ} {State : Type*} {aux : List Bool}
    (M : OneWayInPlaceTM k State) (cfg : OneWayInPlaceCfg k State aux p) :
    M.step cfg =
      match cfg.state with
      | none => cfg
      | some q =>
        (M.tr q cfg.auxSymbol cfg.readSymbol
          (fun i => cfg.workTapes i (cfg.workTapePos i))).apply cfg := rfl

theorem OneWayInPlaceTM.runFrom_eq {k p : ℕ} {State : Type*} {aux : List Bool}
    (M : OneWayInPlaceTM k State) (cfg : OneWayInPlaceCfg k State aux p) (t : ℕ) :
    M.runFrom cfg t = (M.step)^[t] cfg := rfl

theorem OneWayInPlaceTM.run_eq {k p : ℕ} {State : Type*}
    (M : OneWayInPlaceTM k State) (aux : List Bool) (z : Fin p → Bool) (t : ℕ) :
    M.run aux z t = M.runFrom (OneWayInPlaceCfg.init M.q₀ aux z) t := rfl

theorem OneWayInPlaceTM.visitedByTape_eq {k p : ℕ} {State : Type*} {aux : List Bool}
    (M : OneWayInPlaceTM k State) (cfg : OneWayInPlaceCfg k State aux p) (t : ℕ) (i : Fin k) :
    M.visitedByTape cfg t i =
      (Finset.range (t + 1)).image fun j => (M.runFrom cfg j).workTapePos i := rfl

theorem OneWayInPlaceTM.workSpace_eq {k p : ℕ} {State : Type*} {aux : List Bool}
    (M : OneWayInPlaceTM k State) (cfg : OneWayInPlaceCfg k State aux p) (t : ℕ) :
    M.workSpace cfg t = ∑ i : Fin k, (M.visitedByTape cfg t i).card := rfl

end Papers.arxiv_2512_09374
