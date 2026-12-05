module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.KTMProg
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Half-Tape Folded `K`-TM Subroutine Simulation (`FoldedKTM`)

This module constructs `foldedKTMFlow M` / `foldedKTMProg M`, simulating any single-output
`KTuringMachine K bo` `M` on a one-way half-tape `[origin, ∞)` by folding `ℤ` onto `ℕ≥1`
(`0 ↦ 1`, `+k ↦ 2k + 1`, `-k ↦ 2k`). Starting at `origin` with `xs` placed at odd offsets
`origin + 2 * k + 3` (`k < |xs|`) and `.rightEnd` at `origin + 2 * |xs| + 4`, `foldedKTMProg M`
zeroes all `some r` registers, runs `M`, captures its single-element output `[y]` in register
`none`, erases every cell `> origin` back to `.blank`, preserves every cell `≤ origin`, and
returns to `origin` within band `[origin, origin + 2 * M.spaceUsed xs t + 4]`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section FoldedSimulator

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- Tape alphabet for running a subroutine `KTuringMachine` over alphabet `Γ` on a half-tape. -/
inductive FoldSym (Γ : Type) : Type
  | blank
  | origin
  | rightEnd
  | sub (g : Γ)
  deriving DecidableEq

namespace FoldSym

instance instFintype {Γ : Type} [Fintype Γ] : Fintype (FoldSym Γ) :=
  Fintype.ofEquiv (Fin 3 ⊕ Γ)
    ⟨fun x => match x with
      | .inl ⟨0, _⟩ => .blank | .inl ⟨1, _⟩ => .origin | .inl ⟨_, _⟩ => .rightEnd
      | .inr g => .sub g,
     fun s => match s with
      | .blank => .inl 0 | .origin => .inl 1 | .rightEnd => .inl 2 | .sub g => .inr g,
     fun | .inl i => by fin_cases i <;> rfl | .inr _ => rfl,
     fun s => by cases s <;> rfl⟩

end FoldSym

/-- Which half of `ℤ` the folded head currently occupies (`zero` iff `z = 0`, `pos` iff `z > 0`,
`neg` iff `z < 0`). -/
inductive FoldSide : Type
  | zero
  | pos
  | neg
  deriving DecidableEq

namespace FoldSide

instance instFintype : Fintype FoldSide :=
  Fintype.ofEquiv (Fin 3)
    ⟨fun i => match i.val with | 0 => .zero | 1 => .pos | _ => .neg,
     fun s => match s with | .zero => 0 | .pos => 1 | .neg => 2,
     fun i => by fin_cases i <;> rfl,
     fun s => by cases s <;> rfl⟩

/-- Side classification of an integer coordinate `z : ℤ`. -/
@[expose] def ofInt (z : ℤ) : FoldSide :=
  if z = 0 then .zero else if 0 < z then .pos else .neg

end FoldSide

/-- Folding bijection `ℤ → ℕ≥1`: `0 ↦ 1`, `k > 0 ↦ 2k + 1`, `-k < 0 ↦ 2k`. -/
@[expose] def foldPos (z : ℤ) : ℕ :=
  if z = 0 then 1
  else if 0 < z then 2 * z.toNat + 1
  else 2 * (-z).toNat

theorem foldPos_pos (z : ℤ) : 1 ≤ foldPos z := by
  unfold foldPos; split_ifs <;> omega

theorem foldPos_zero : foldPos 0 = 1 := rfl
theorem foldPos_one : foldPos 1 = 3 := rfl
theorem foldPos_neg_one : foldPos (-1) = 2 := rfl

theorem foldPos_injective : Function.Injective foldPos := by
  intro a b h
  unfold foldPos at h
  split_ifs at h <;> omega

theorem foldPos_le_bound (z : ℤ) : foldPos z ≤ 2 * z.natAbs + 1 := by
  unfold foldPos; split_ifs <;> omega

/-- Decode a folded tape cell into a cell of `M.Γ ⊕ K`. -/
def decodeFoldCell (M : KTuringMachine K bo) : FoldSym M.Γ ⊕ K → M.Γ ⊕ K
  | .inl .blank => .inl M.blank
  | .inl .origin => .inl M.blank
  | .inl .rightEnd => .inl M.blank
  | .inl (.sub g) => .inl g
  | .inr a => .inr a

/-- Control states for the half-tape folded simulator of `M : KTuringMachine K bo`. -/
inductive FoldState (M : KTuringMachine K bo) : Type
  | initStep0
  | initWriteZero
  | initClearRegs
  | initToOne
  | exec (q : M.Q) (side : FoldSide)
  | stepR1 (q : M.Q) (side : FoldSide) (more : Bool)
  | pushR_w1 (q : M.Q) (side : FoldSide) (more : Bool)
  | pushR_w2 (q : M.Q) (side : FoldSide) (more : Bool)
  | posL1 (q : M.Q)
  | posL2 (q : M.Q)
  | posL3 (q : M.Q)
  | posLCheck (q : M.Q)
  | negL1 (q : M.Q)
  | negL2 (q : M.Q)
  | negLCheck (q : M.Q)
  | cleanScanR
  | cleanEraseL

/-- Encode `FoldState M` into an explicit finite sum type. -/
def foldStateToSum (M : KTuringMachine K bo) :
    FoldState M →
      Fin 6 ⊕ (M.Q × FoldSide) ⊕ (M.Q × FoldSide × Bool × Fin 3) ⊕ (M.Q × Fin 7)
  | .initStep0 => .inl 0
  | .initWriteZero => .inl 1
  | .initClearRegs => .inl 2
  | .initToOne => .inl 3
  | .cleanScanR => .inl 4
  | .cleanEraseL => .inl 5
  | .exec q s => .inr (.inl (q, s))
  | .stepR1 q s m => .inr (.inr (.inl (q, s, m, 0)))
  | .pushR_w1 q s m => .inr (.inr (.inl (q, s, m, 1)))
  | .pushR_w2 q s m => .inr (.inr (.inl (q, s, m, 2)))
  | .posL1 q => .inr (.inr (.inr (q, 0)))
  | .posL2 q => .inr (.inr (.inr (q, 1)))
  | .posL3 q => .inr (.inr (.inr (q, 2)))
  | .posLCheck q => .inr (.inr (.inr (q, 3)))
  | .negL1 q => .inr (.inr (.inr (q, 4)))
  | .negL2 q => .inr (.inr (.inr (q, 5)))
  | .negLCheck q => .inr (.inr (.inr (q, 6)))

/-- Decode an explicit finite sum value back into `FoldState M`. -/
def sumToFoldState (M : KTuringMachine K bo) :
    Fin 6 ⊕ (M.Q × FoldSide) ⊕ (M.Q × FoldSide × Bool × Fin 3) ⊕ (M.Q × Fin 7) →
      FoldState M
  | .inl ⟨0, _⟩ => .initStep0
  | .inl ⟨1, _⟩ => .initWriteZero
  | .inl ⟨2, _⟩ => .initClearRegs
  | .inl ⟨3, _⟩ => .initToOne
  | .inl ⟨4, _⟩ => .cleanScanR
  | .inl ⟨_, _⟩ => .cleanEraseL
  | .inr (.inl (q, s)) => .exec q s
  | .inr (.inr (.inl (q, s, m, ⟨0, _⟩))) => .stepR1 q s m
  | .inr (.inr (.inl (q, s, m, ⟨1, _⟩))) => .pushR_w1 q s m
  | .inr (.inr (.inl (q, s, m, ⟨_, _⟩))) => .pushR_w2 q s m
  | .inr (.inr (.inr (q, ⟨0, _⟩))) => .posL1 q
  | .inr (.inr (.inr (q, ⟨1, _⟩))) => .posL2 q
  | .inr (.inr (.inr (q, ⟨2, _⟩))) => .posL3 q
  | .inr (.inr (.inr (q, ⟨3, _⟩))) => .posLCheck q
  | .inr (.inr (.inr (q, ⟨4, _⟩))) => .negL1 q
  | .inr (.inr (.inr (q, ⟨5, _⟩))) => .negL2 q
  | .inr (.inr (.inr (q, ⟨_, _⟩))) => .negLCheck q

/-- Equivalence between `FoldState M` and its finite sum encoding. -/
def foldStateEquiv (M : KTuringMachine K bo) :
    (Fin 6 ⊕ (M.Q × FoldSide) ⊕ (M.Q × FoldSide × Bool × Fin 3) ⊕ (M.Q × Fin 7)) ≃
      FoldState M where
  toFun := sumToFoldState M
  invFun := foldStateToSum M
  left_inv := fun x => by
    rcases x with i | ⟨q, s⟩ | ⟨q, s, m, i⟩ | ⟨q, i⟩
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  right_inv := fun s => by cases s <;> rfl

instance FoldState.instFintype (M : KTuringMachine K bo) : Fintype (FoldState M) :=
  let _ : Fintype M.Q := M.fintypeQ
  Fintype.ofEquiv _ (foldStateEquiv M)

instance FoldState.instDecidableEq (M : KTuringMachine K bo) : DecidableEq (FoldState M) :=
  let decProd {α β : Type} (dα : DecidableEq α) (dβ : DecidableEq β) : DecidableEq (α × β) :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ =>
      match dα a₁ a₂, dβ b₁ b₂ with
      | isTrue ha, isTrue hb => isTrue (by rw [ha, hb])
      | isFalse ha, _ => isFalse (fun h => ha (congrArg Prod.fst h))
      | _, isFalse hb => isFalse (fun h => hb (congrArg Prod.snd h))
  let decSum {α β : Type} (dα : DecidableEq α) (dβ : DecidableEq β) : DecidableEq (α ⊕ β) :=
    fun x y =>
      match x, y with
      | .inl a₁, .inl a₂ => match dα a₁ a₂ with
        | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse (fun h' => h (Sum.inl.inj h'))
      | .inr b₁, .inr b₂ => match dβ b₁ b₂ with
        | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse (fun h' => h (Sum.inr.inj h'))
      | .inl _, .inr _ => isFalse (fun h => by cases h)
      | .inr _, .inl _ => isFalse (fun h => by cases h)
  let dQ : DecidableEq M.Q := M.decEqQ
  let dQS := decProd dQ (inferInstance : DecidableEq FoldSide)
  let dQSB := decProd dQ (inferInstance : DecidableEq (FoldSide × Bool × Fin 3))
  let dQ7 := decProd dQ (inferInstance : DecidableEq (Fin 7))
  let dAll := decSum (inferInstance : DecidableEq (Fin 6))
    (decSum dQS (decSum dQSB dQ7))
  @Equiv.decidableEq _ _ (foldStateEquiv M).symm dAll

private def foldWrite (M : KTuringMachine K bo) :
    KTMWrite M.Γ K M.R → KTMWrite (FoldSym M.Γ) K (Option M.R)
  | .sym g => .sym (.sub g)
  | .val c => .val c
  | .keep => .keep
  | .arith op r => .arith op (some r)

private def afterWriteState (M : KTuringMachine K bo) (q' : M.Q) (side : FoldSide)
    (sh : KTMShift) : FoldState M :=
  match side, sh with
  | s, .stay => .exec q' s
  | .zero, .left => .stepR1 q' .pos true
  | .zero, .right => .stepR1 q' .neg false
  | .pos, .left => .stepR1 q' .pos true
  | .pos, .right => .posL1 q'
  | .neg, .right => .stepR1 q' .neg true
  | .neg, .left => .negL1 q'

/-- Half-tape folded simulator flowchart for `M : KTuringMachine K bo`. -/
def foldedKTMFlow (M : KTuringMachine K bo) :
    KTMFlow K bo (FoldSym M.Γ) .blank (Option M.R) (FoldState M) where
  entry := some .initStep0
  branchPred
    | .exec q _ => ((M.branchPred q).1, some (M.branchPred q).2)
    | _ => (.eq, none)
  branchPred_allowed s := by
    cases s with
    | exec q _ => exact M.branchPred_allowed q
    | _ => exact bo.allowsOp_eq
  delta s sym :=
    match s with
    | .initStep0 => some (some .initWriteZero, .keep, ∅, .left)
    | .initWriteZero => some (some .initClearRegs, .val 0, ∅, .stay)
    | .initClearRegs =>
      some (some .initToOne, .sym .blank, Finset.univ.image Option.some, .left)
    | .initToOne => some (some (.exec M.q₀ .pos), .keep, ∅, .left)
    | .exec q side =>
      match sym with
      | .inl gF =>
        let g : M.Γ := match gF with | .sub g' => g' | _ => M.blank
        match M.delta q (.inl g) with
        | none => some (some .cleanScanR, .keep, ∅, .stay)
        | some (q', wr, regSet, sh) =>
          if regSet ≠ ∅ then some (some .cleanScanR, .keep, ∅, .stay)
          else match wr with
            | .arith _ _ => some (some .cleanScanR, .keep, ∅, .stay)
            | _ => some (some (afterWriteState M q' side sh), foldWrite M wr, ∅, .stay)
      | .inr b =>
        match M.delta q (.inr b) with
        | none => some (some .cleanScanR, .keep, {none}, .stay)
        | some (q', wr, regSet, sh) =>
          some (some (afterWriteState M q' side sh), foldWrite M wr,
            regSet.image Option.some, .stay)
    | .stepR1 q side more => some (some (.pushR_w1 q side more), .keep, ∅, .left)
    | .pushR_w1 q side more =>
      match sym with
      | .inl .rightEnd => some (some (.pushR_w2 q side more), .sym .blank, ∅, .left)
      | _ =>
        if more then some (some (.stepR1 q side false), .keep, ∅, .stay)
        else some (some (.exec q side), .keep, ∅, .stay)
    | .pushR_w2 q side more =>
      if more then some (some (.stepR1 q side false), .sym .rightEnd, ∅, .right)
      else some (some (.exec q side), .sym .rightEnd, ∅, .right)
    | .posL1 q => some (some (.posL2 q), .keep, ∅, .right)
    | .posL2 q => some (some (.posL3 q), .keep, ∅, .right)
    | .posL3 q => some (some (.posLCheck q), .keep, ∅, .right)
    | .posLCheck q =>
      match sym with
      | .inl .origin => some (some (.exec q .zero), .keep, ∅, .left)
      | _ => some (some (.exec q .pos), .keep, ∅, .left)
    | .negL1 q => some (some (.negL2 q), .keep, ∅, .right)
    | .negL2 q => some (some (.negLCheck q), .keep, ∅, .right)
    | .negLCheck q =>
      match sym with
      | .inl .origin => some (some (.exec q .zero), .keep, ∅, .left)
      | _ => some (some (.exec q .neg), .keep, ∅, .stay)
    | .cleanScanR =>
      match sym with
      | .inl .rightEnd => some (some .cleanEraseL, .sym .blank, ∅, .right)
      | _ => some (some .cleanScanR, .keep, ∅, .left)
    | .cleanEraseL =>
      match sym with
      | .inl .origin => some (none, .keep, ∅, .stay)
      | _ => some (some .cleanEraseL, .sym .blank, ∅, .right)

/-- Bundled `KTMProg` wrapper for `foldedKTMFlow M`. -/
def foldedKTMProg (M : KTuringMachine K bo) :
    KTMProg K bo (FoldSym M.Γ) .blank (Option M.R) :=
  KTMProg.ofKTMFlow (foldedKTMFlow M)

/-! ### Simulation Invariant & Single-Step Helpers -/

private structure FoldTape (M : KTuringMachine K bo) (origin : ℤ) (hi : ℕ)
    (tape : M.Tape) (pos : ℤ) (rPos : ℕ) (T T₀ : ℤ → FoldSym M.Γ ⊕ K) : Prop where
  left_eq : ∀ i : ℤ, i ≤ origin → T i = T₀ i
  at_origin : T origin = .inl .origin
  rPos_ge : 4 ≤ rPos
  rPos_le : rPos ≤ hi
  at_rightEnd : T (origin + (rPos : ℤ)) = .inl .rightEnd
  mid_ne : ∀ k : ℕ, 1 ≤ k → k < rPos →
    T (origin + (k : ℤ)) ≠ .inl .origin ∧ T (origin + (k : ℤ)) ≠ .inl .rightEnd
  after_blank : ∀ i : ℤ, origin + (rPos : ℤ) < i → T i = .inl .blank
  decode_eq : ∀ z : ℤ, decodeFoldCell M (T (origin + (foldPos z : ℤ))) = tape (z - pos)

private theorem stepAbs_keep {M : KTuringMachine K bo} {s : FoldState M} {ns : Option (FoldState M)}
    {sh : KTMShift} {regs : Option M.R → K} {T : ℤ → FoldSym M.Γ ⊕ K} {h : ℤ}
    (hδ : ∀ sym, (foldedKTMFlow M).delta s sym = some (ns, .keep, ∅, sh)) :
    (foldedKTMFlow M).CleanExitStep s regs T h ∧
    (foldedKTMFlow M).stepAbs s regs T h = (ns, regs, T, h + sh.delta) := by
  classical
  rcases hcell : T h with g | a
  · refine ⟨(KTMFlow.cleanExitStep_inl_iff hcell).mpr
      ⟨ns, .keep, ∅, sh, hδ (.inl g), rfl, fun _ _ h' => by cases h'⟩, ?_⟩
    rw [KTMFlow.stepAbs_inl hcell (hδ (.inl g)) (fun _ _ h' => by cases h')]; rfl
  · refine ⟨(KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ =>
      ⟨ns, .keep, ∅, sh, hδ (.inr b)⟩, ?_⟩
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    have hT : Function.update T h (KTMFlow.writeKCell .keep regs a) = T := by
      funext i; by_cases hi : i = h
      · subst hi; simp [hcell]
      · simp [hi]
    simp only [Finset.notMem_empty, ↓reduceIte, hT]

private theorem stepAbs_keep_ne {M : KTuringMachine K bo} {s : FoldState M}
    {ns : Option (FoldState M)} {sh : KTMShift} {bad : FoldSym M.Γ}
    {regs : Option M.R → K} {T : ℤ → FoldSym M.Γ ⊕ K} {h : ℤ}
    (hne : T h ≠ .inl bad)
    (hδInl : ∀ g, g ≠ bad → (foldedKTMFlow M).delta s (.inl g) = some (ns, .keep, ∅, sh))
    (hδInr : ∀ b, (foldedKTMFlow M).delta s (.inr b) = some (ns, .keep, ∅, sh)) :
    (foldedKTMFlow M).CleanExitStep s regs T h ∧
    (foldedKTMFlow M).stepAbs s regs T h = (ns, regs, T, h + sh.delta) := by
  classical
  rcases hcell : T h with g | a
  · have hg : g ≠ bad := fun hEq => hne (by rw [hcell, hEq])
    refine ⟨(KTMFlow.cleanExitStep_inl_iff hcell).mpr
      ⟨ns, .keep, ∅, sh, hδInl g hg, rfl, fun _ _ h' => by cases h'⟩, ?_⟩
    rw [KTMFlow.stepAbs_inl hcell (hδInl g hg) (fun _ _ h' => by cases h')]; rfl
  · refine ⟨(KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ =>
      ⟨ns, .keep, ∅, sh, hδInr b⟩, ?_⟩
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδInr _)]
    have hT : Function.update T h (KTMFlow.writeKCell .keep regs a) = T := by
      funext i; by_cases hi : i = h
      · subst hi; simp [hcell]
      · simp [hi]
    simp only [Finset.notMem_empty, ↓reduceIte, hT]

private theorem stepAbs_writeSym {M : KTuringMachine K bo} {s : FoldState M}
    {ns : Option (FoldState M)} {g' : FoldSym M.Γ} {sh : KTMShift}
    {regs : Option M.R → K} {T : ℤ → FoldSym M.Γ ⊕ K} {h : ℤ}
    (hδ : ∀ sym, (foldedKTMFlow M).delta s sym = some (ns, .sym g', ∅, sh)) :
    (foldedKTMFlow M).CleanExitStep s regs T h ∧
    (foldedKTMFlow M).stepAbs s regs T h =
      (ns, regs, Function.update T h (.inl g'), h + sh.delta) := by
  classical
  rcases hcell : T h with g | a
  · refine ⟨(KTMFlow.cleanExitStep_inl_iff hcell).mpr
      ⟨ns, .sym g', ∅, sh, hδ (.inl g), rfl, fun _ _ h' => by cases h'⟩, ?_⟩
    rw [KTMFlow.stepAbs_inl hcell (hδ (.inl g)) (fun _ _ h' => by cases h')]; rfl
  · refine ⟨(KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ =>
      ⟨ns, .sym g', ∅, sh, hδ (.inr b)⟩, ?_⟩
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq]

private theorem stepAbs_writeSym_ne {M : KTuringMachine K bo} {s : FoldState M}
    {ns : Option (FoldState M)} {g' bad : FoldSym M.Γ} {sh : KTMShift}
    {regs : Option M.R → K} {T : ℤ → FoldSym M.Γ ⊕ K} {h : ℤ}
    (hne : T h ≠ .inl bad)
    (hδInl : ∀ g, g ≠ bad → (foldedKTMFlow M).delta s (.inl g) = some (ns, .sym g', ∅, sh))
    (hδInr : ∀ b, (foldedKTMFlow M).delta s (.inr b) = some (ns, .sym g', ∅, sh)) :
    (foldedKTMFlow M).CleanExitStep s regs T h ∧
    (foldedKTMFlow M).stepAbs s regs T h =
      (ns, regs, Function.update T h (.inl g'), h + sh.delta) := by
  classical
  rcases hcell : T h with g | a
  · have hg : g ≠ bad := fun hEq => hne (by rw [hcell, hEq])
    refine ⟨(KTMFlow.cleanExitStep_inl_iff hcell).mpr
      ⟨ns, .sym g', ∅, sh, hδInl g hg, rfl, fun _ _ h' => by cases h'⟩, ?_⟩
    rw [KTMFlow.stepAbs_inl hcell (hδInl g hg) (fun _ _ h' => by cases h')]; rfl
  · refine ⟨(KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ =>
      ⟨ns, .sym g', ∅, sh, hδInr b⟩, ?_⟩
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδInr _)]
    simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq]

private theorem stepAbs_writeVal {M : KTuringMachine K bo} {s : FoldState M}
    {ns : Option (FoldState M)} {c : K} {sh : KTMShift}
    {regs : Option M.R → K} {T : ℤ → FoldSym M.Γ ⊕ K} {h : ℤ}
    (hδ : ∀ sym, (foldedKTMFlow M).delta s sym = some (ns, .val c, ∅, sh)) :
    (foldedKTMFlow M).CleanExitStep s regs T h ∧
    (foldedKTMFlow M).stepAbs s regs T h =
      (ns, regs, Function.update T h (.inr c), h + sh.delta) := by
  classical
  rcases hcell : T h with g | a
  · refine ⟨(KTMFlow.cleanExitStep_inl_iff hcell).mpr
      ⟨ns, .val c, ∅, sh, hδ (.inl g), rfl, fun _ _ h' => by cases h'⟩, ?_⟩
    rw [KTMFlow.stepAbs_inl hcell (hδ (.inl g)) (fun _ _ h' => by cases h')]; rfl
  · refine ⟨(KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ =>
      ⟨ns, .val c, ∅, sh, hδ (.inr b)⟩, ?_⟩
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq]

/-! ### Cleanup Phases -/

private theorem eval_cleanEraseL (M : KTuringMachine K bo) (origin : ℤ) (hi : ℕ)
    (regs : Option M.R → K) (k : ℕ) (hk : k ≤ hi) (T : ℤ → FoldSym M.Γ ⊕ K)
    (horig : T origin = .inl .origin)
    (hne : ∀ j : ℕ, 1 ≤ j → j ≤ k → T (origin + (j : ℤ)) ≠ .inl .origin) :
    (foldedKTMFlow M).CleanEval origin (origin + (hi : ℤ)) (some .cleanEraseL)
      regs T (origin + (k : ℤ))
      regs (fun i => if origin < i ∧ i ≤ origin + (k : ℤ) then .inl .blank else T i)
      origin (k + 1) := by
  induction k generalizing T with
  | zero =>
    have horig0 : T (origin + (0 : ℕ)) = .inl .origin := by simpa using horig
    have hc : (foldedKTMFlow M).CleanExitStep .cleanEraseL regs T (origin + (0 : ℕ)) :=
      (KTMFlow.cleanExitStep_inl_iff horig0).mpr
        ⟨none, .keep, ∅, .stay, rfl, rfl, fun _ _ h' => by cases h'⟩
    refine .step (by omega) (by omega) hc ?_
    rw [KTMFlow.stepAbs_inl horig0 rfl (fun _ _ h' => by cases h')]
    have hTeq : (fun i => if origin < i ∧ i ≤ origin + ((0 : ℕ) : ℤ) then .inl .blank else T i) =
        T := by
      funext i; split_ifs with h'
      · omega
      · rfl
    rw [hTeq, show origin + ((0 : ℕ) : ℤ) + KTMShift.stay.delta = origin by simp]
    exact .exit regs T origin (le_refl _) (by omega)
  | succ k ih =>
    have hstep := stepAbs_writeSym_ne (M := M) (s := .cleanEraseL) (ns := some .cleanEraseL)
      (g' := .blank) (bad := .origin) (sh := .right) (regs := regs) (T := T)
      (h := origin + ((k + 1 : ℕ) : ℤ)) (hne (k + 1) (by omega) (le_refl _))
      (fun g hg => by cases g with | origin => exact False.elim (hg rfl) | _ => rfl)
      (fun _ => rfl)
    refine .step (by omega) (by omega) hstep.1 ?_
    rw [hstep.2, show origin + ((k + 1 : ℕ) : ℤ) + KTMShift.right.delta = origin + (k : ℤ) by
      simp; omega]
    let T' := Function.update T (origin + ((k + 1 : ℕ) : ℤ)) (.inl .blank)
    have hrec := ih (by omega) T'
      (by dsimp only [T']; rw [Function.update_of_ne (by omega)]; exact horig)
      (fun j hj1 hj2 => by
        dsimp only [T']; rw [Function.update_of_ne (by omega)]; exact hne j hj1 (by omega))
    have hTfin : (fun i => if origin < i ∧ i ≤ origin + (k : ℤ) then .inl .blank else T' i) =
        (fun i => if origin < i ∧ i ≤ origin + ((k + 1 : ℕ) : ℤ) then .inl .blank else T i) := by
      funext i
      by_cases hi' : i = origin + ((k + 1 : ℕ) : ℤ)
      · subst hi'
        dsimp only [T']; rw [Function.update_self]; split_ifs <;> first | omega | rfl
      · have hiff : (origin < i ∧ i ≤ origin + (k : ℤ)) ↔
            (origin < i ∧ i ≤ origin + ((k + 1 : ℕ) : ℤ)) := by omega
        dsimp only [T']; rw [Function.update_of_ne hi']; simp only [hiff]
    rwa [hTfin] at hrec

private theorem eval_cleanScanR (M : KTuringMachine K bo) (origin : ℤ) (hi rPos : ℕ)
    (regs : Option M.R → K) (T T₀ : ℤ → FoldSym M.Γ ⊕ K)
    (hrGe : 1 ≤ rPos) (hrLe : rPos ≤ hi)
    (hleft : ∀ i : ℤ, i ≤ origin → T i = T₀ i)
    (horig : T origin = .inl .origin)
    (hrend : T (origin + (rPos : ℤ)) = .inl .rightEnd)
    (hmid : ∀ j : ℕ, 1 ≤ j → j < rPos →
      T (origin + (j : ℤ)) ≠ .inl .origin ∧ T (origin + (j : ℤ)) ≠ .inl .rightEnd)
    (hafter : ∀ i : ℤ, origin + (rPos : ℤ) < i → T i = .inl .blank)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ rPos) :
    ∃ (TFin : ℤ → FoldSym M.Γ ⊕ K) (steps : ℕ),
      (foldedKTMFlow M).CleanEval origin (origin + (hi : ℤ)) (some .cleanScanR)
        regs T (origin + (k : ℤ)) regs TFin origin steps ∧
      (∀ i : ℤ, i ≤ origin → TFin i = T₀ i) ∧
      (∀ i : ℤ, origin < i → TFin i = .inl .blank) := by
  have hmain : ∀ d : ℕ, ∀ k : ℕ, 1 ≤ k → k + d = rPos →
      ∃ (TFin : ℤ → FoldSym M.Γ ⊕ K) (steps : ℕ),
        (foldedKTMFlow M).CleanEval origin (origin + (hi : ℤ)) (some .cleanScanR)
          regs T (origin + (k : ℤ)) regs TFin origin steps ∧
        (∀ i : ℤ, i ≤ origin → TFin i = T₀ i) ∧
        (∀ i : ℤ, origin < i → TFin i = .inl .blank) := by
    intro d
    induction d with
    | zero =>
      intro k hk1 hkEq
      have hkr : k = rPos := by omega
      subst hkr
      have hc : (foldedKTMFlow M).CleanExitStep .cleanScanR regs T (origin + (k : ℤ)) :=
        (KTMFlow.cleanExitStep_inl_iff hrend).mpr
          ⟨some .cleanEraseL, .sym .blank, ∅, .right, rfl, rfl, fun _ _ h' => by cases h'⟩
      let T' := Function.update T (origin + (k : ℤ)) (.inl .blank)
      have hErase := eval_cleanEraseL M origin hi regs (k - 1) (by omega) T'
        (by simp [T', Function.update_of_ne (by omega : origin ≠ origin + (k : ℤ)), horig])
        (fun j hj1 hj2 => by
          dsimp only [T']; rw [Function.update_of_ne (by omega)]; exact (hmid j hj1 (by omega)).1)
      refine ⟨fun i => if origin < i ∧ i ≤ origin + ((k - 1 : ℕ) : ℤ) then .inl .blank else T' i,
        (k - 1) + 1 + 1, .step (by omega) (by omega) hc ?_, ?_, ?_⟩
      · rw [KTMFlow.stepAbs_inl hrend rfl (fun _ _ h' => by cases h')]
        dsimp only [KTMFlow.writeSymTape_eq]
        rw [show origin + (k : ℤ) + KTMShift.right.delta = origin + ((k - 1 : ℕ) : ℤ) by
          simp; omega]
        exact hErase
      · intro i hi0
        have hnot : ¬ (origin < i ∧ i ≤ origin + ((k - 1 : ℕ) : ℤ)) := by omega
        simp [T', hnot, Function.update_of_ne (by omega : i ≠ origin + (k : ℤ)), hleft i hi0]
      · intro i hi0
        by_cases h1 : i ≤ origin + ((k - 1 : ℕ) : ℤ)
        · simp [hi0, h1]
        · by_cases h2 : i = origin + (k : ℤ)
          · subst h2; simp [T', h1]
          · simp [T', h1, Function.update_of_ne h2, hafter i (by omega)]
    | succ d ih =>
      intro k hk1 hkEq
      have hstep := stepAbs_keep_ne (M := M) (s := .cleanScanR) (ns := some .cleanScanR)
        (sh := .left) (bad := .rightEnd) (regs := regs) (T := T) (h := origin + (k : ℤ))
        (hmid k hk1 (by omega)).2
        (fun g hg => by cases g with | rightEnd => exact False.elim (hg rfl) | _ => rfl)
        (fun _ => rfl)
      obtain ⟨TFin, steps, hEv, hL, hA⟩ := ih (k + 1) (by omega) (by omega)
      exact ⟨TFin, steps + 1, .step (by omega) (by omega) hstep.1 (by
        rw [hstep.2, show origin + (k : ℤ) + KTMShift.left.delta = origin + ((k + 1 : ℕ) : ℤ) by
          simp; omega]; exact hEv), hL, hA⟩
  exact hmain (rPos - k) k hk1 (by omega)

/-! ### Folded Shift Transitions (`stepR1` and `afterWriteState`) -/

/-- Unified `+1` right step for `stepR1 q' side' more`, advancing from `origin + p` to
`origin + p + 1`, pushing `.rightEnd` right by `1` if hit, and continuing to
`if more then .stepR1 q' side' false else .exec q' side'`. -/
private theorem eval_stepR1_one (M : KTuringMachine K bo) (origin : ℤ) (hi : ℕ)
    (q' : M.Q) (side' : FoldSide) (more : Bool) (tape' : M.Tape) (pos' : ℤ) (yOut : K)
    (rPos p : ℕ) (regs : Option M.R → K) (T T₀ : ℤ → FoldSym M.Γ ⊕ K)
    (hp1 : 1 ≤ p) (hpr : p < rPos) (hp1hi : p + 1 < hi)
    (hFT : FoldTape M origin hi tape' pos' rPos T T₀)
    (hcont : ∀ (rPos' : ℕ) (T' : ℤ → FoldSym M.Γ ⊕ K),
      p + 1 < rPos' → FoldTape M origin hi tape' pos' rPos' T' T₀ →
      ∃ (regsFin : Option M.R → K) (TFin : ℤ → FoldSym M.Γ ⊕ K) (steps : ℕ),
        (foldedKTMFlow M).CleanEval origin (origin + (hi : ℤ))
          (some (if more then .stepR1 q' side' false else .exec q' side'))
          regs T' (origin + ((p + 1 : ℕ) : ℤ)) regsFin TFin origin steps ∧
        (∀ i : ℤ, i ≤ origin → TFin i = T₀ i) ∧
        (∀ i : ℤ, origin < i → TFin i = .inl .blank) ∧
        regsFin none = yOut) :
    ∃ (regsFin : Option M.R → K) (TFin : ℤ → FoldSym M.Γ ⊕ K) (steps : ℕ),
      (foldedKTMFlow M).CleanEval origin (origin + (hi : ℤ)) (some (.stepR1 q' side' more))
        regs T (origin + (p : ℤ)) regsFin TFin origin steps ∧
      (∀ i : ℤ, i ≤ origin → TFin i = T₀ i) ∧
      (∀ i : ℤ, origin < i → TFin i = .inl .blank) ∧
      regsFin none = yOut := by
  let nxtSt : FoldState M := if more then .stepR1 q' side' false else .exec q' side'
  have hs1 := stepAbs_keep (M := M) (s := .stepR1 q' side' more)
    (ns := some (.pushR_w1 q' side' more)) (sh := .left) (regs := regs) (T := T)
    (h := origin + (p : ℤ)) (fun _ => rfl)
  have hpos1 : origin + (p : ℤ) + KTMShift.left.delta = origin + ((p + 1 : ℕ) : ℤ) := by
    simp; omega
  have hrLe := hFT.rPos_le
  by_cases hlt : p + 1 < rPos
  · have hs2 := stepAbs_keep_ne (M := M) (s := .pushR_w1 q' side' more) (ns := some nxtSt)
      (sh := .stay) (bad := .rightEnd) (regs := regs) (T := T) (h := origin + ((p + 1 : ℕ) : ℤ))
      (hFT.mid_ne (p + 1) (by omega) hlt).2
      (fun g hg => by
        cases g with | rightEnd => exact False.elim (hg rfl) | _ => cases more <;> rfl)
      (fun _ => by cases more <;> rfl)
    obtain ⟨rFin, TFin, steps, hEv, hL, hA, hOut⟩ := hcont rPos T hlt hFT
    exact ⟨rFin, TFin, steps + 2,
      .step (by omega) (by omega) hs1.1 (by
        rw [hs1.2, hpos1]; dsimp only
        refine .step (by omega) (by omega) hs2.1 ?_
        rw [hs2.2]; simpa only [KTMShift.delta_stay, add_zero] using hEv),
      hL, hA, hOut⟩
  · have hEqR : p + 1 = rPos := by omega
    have hcellR : T (origin + ((p + 1 : ℕ) : ℤ)) = .inl .rightEnd := by
      rw [hEqR]; exact hFT.at_rightEnd
    have hc2 : (foldedKTMFlow M).CleanExitStep (.pushR_w1 q' side' more) regs T
        (origin + ((p + 1 : ℕ) : ℤ)) :=
      (KTMFlow.cleanExitStep_inl_iff hcellR).mpr
        ⟨some (.pushR_w2 q' side' more), .sym .blank, ∅, .left, rfl, rfl, fun _ _ h' => by cases h'⟩
    let T1 := Function.update T (origin + ((p + 1 : ℕ) : ℤ)) (.inl .blank)
    have hpos2 : origin + ((p + 1 : ℕ) : ℤ) + KTMShift.left.delta =
        origin + ((rPos + 1 : ℕ) : ℤ) := by simp; omega
    have hs3 := stepAbs_writeSym (M := M) (s := .pushR_w2 q' side' more) (ns := some nxtSt)
      (g' := .rightEnd) (sh := .right) (regs := regs) (T := T1)
      (h := origin + ((rPos + 1 : ℕ) : ℤ)) (fun _ => by cases more <;> rfl)
    let T2 := Function.update T1 (origin + ((rPos + 1 : ℕ) : ℤ)) (.inl .rightEnd)
    have hpos3 : origin + ((rPos + 1 : ℕ) : ℤ) + KTMShift.right.delta =
        origin + ((p + 1 : ℕ) : ℤ) := by simp; omega
    have hFT2 : FoldTape M origin hi tape' pos' (rPos + 1) T2 T₀ :=
      { left_eq := fun i hi0 => by
          dsimp only [T2, T1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hFT.left_eq i hi0
        at_origin := by
          dsimp only [T2, T1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hFT.at_origin
        rPos_ge := by have := hFT.rPos_ge; omega
        rPos_le := by omega
        at_rightEnd := by simp [T2]
        mid_ne := fun j hj1 hj2 => by
          rw [show T2 (origin + (j : ℤ)) = T1 (origin + (j : ℤ)) by
            dsimp only [T2]; rw [Function.update_of_ne (by omega)]]
          by_cases hj : j = p + 1
          · subst hj; simp [T1]
          · rw [show T1 (origin + (j : ℤ)) = T (origin + (j : ℤ)) by
              dsimp only [T1]; rw [Function.update_of_ne (by omega)]]
            exact hFT.mid_ne j hj1 (by omega)
        after_blank := fun i hi0 => by
          dsimp only [T2, T1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hFT.after_blank i (by omega)
        decode_eq := fun z => by
          by_cases h1 : origin + (foldPos z : ℤ) = origin + ((rPos + 1 : ℕ) : ℤ)
          · have hprev := hFT.decode_eq z
            rw [hFT.after_blank _ (by omega)] at hprev
            rw [h1, show T2 (origin + ((rPos + 1 : ℕ) : ℤ)) = .inl .rightEnd by simp [T2]]
            simpa [decodeFoldCell] using hprev
          · rw [show T2 (origin + (foldPos z : ℤ)) = T1 (origin + (foldPos z : ℤ)) by
              dsimp only [T2]; rw [Function.update_of_ne h1]]
            by_cases h2 : origin + (foldPos z : ℤ) = origin + ((p + 1 : ℕ) : ℤ)
            · have hprev := hFT.decode_eq z
              rw [h2, hcellR] at hprev
              rw [h2, show T1 (origin + ((p + 1 : ℕ) : ℤ)) = .inl .blank by simp [T1]]
              simpa [decodeFoldCell] using hprev
            · rw [show T1 (origin + (foldPos z : ℤ)) = T (origin + (foldPos z : ℤ)) by
                dsimp only [T1]; rw [Function.update_of_ne h2]]
              exact hFT.decode_eq z }
    obtain ⟨rFin, TFin, steps, hEv, hL, hA, hOut⟩ := hcont (rPos + 1) T2 (by omega) hFT2
    refine ⟨rFin, TFin, steps + 3, .step (by omega) (by omega) hs1.1 ?_, hL, hA, hOut⟩
    rw [hs1.2, hpos1]; dsimp only
    refine .step (by omega) (by omega) hc2 ?_
    rw [KTMFlow.stepAbs_inl hcellR rfl (fun _ _ h' => by cases h')]
    dsimp only [KTMFlow.writeSymTape_eq]
    rw [hpos2]
    exact .step (by omega) (by omega) hs3.1 (by rw [hs3.2, hpos3]; exact hEv)

private theorem eval_stepR1_two (M : KTuringMachine K bo) (origin : ℤ) (hi : ℕ)
    (q' : M.Q) (side' : FoldSide) (tape' : M.Tape) (pos' : ℤ) (yOut : K)
    (rPos p : ℕ) (regs : Option M.R → K) (T T₀ : ℤ → FoldSym M.Γ ⊕ K)
    (hp1 : 1 ≤ p) (hpr : p < rPos) (hp2hi : p + 2 < hi)
    (hFT : FoldTape M origin hi tape' pos' rPos T T₀)
    (hcont : ∀ (rPos' : ℕ) (T' : ℤ → FoldSym M.Γ ⊕ K),
      p + 2 < rPos' → FoldTape M origin hi tape' pos' rPos' T' T₀ →
      ∃ (regsFin : Option M.R → K) (TFin : ℤ → FoldSym M.Γ ⊕ K) (steps : ℕ),
        (foldedKTMFlow M).CleanEval origin (origin + (hi : ℤ)) (some (.exec q' side'))
          regs T' (origin + ((p + 2 : ℕ) : ℤ)) regsFin TFin origin steps ∧
        (∀ i : ℤ, i ≤ origin → TFin i = T₀ i) ∧
        (∀ i : ℤ, origin < i → TFin i = .inl .blank) ∧
        regsFin none = yOut) :
    ∃ (regsFin : Option M.R → K) (TFin : ℤ → FoldSym M.Γ ⊕ K) (steps : ℕ),
      (foldedKTMFlow M).CleanEval origin (origin + (hi : ℤ)) (some (.stepR1 q' side' true))
        regs T (origin + (p : ℤ)) regsFin TFin origin steps ∧
      (∀ i : ℤ, i ≤ origin → TFin i = T₀ i) ∧
      (∀ i : ℤ, origin < i → TFin i = .inl .blank) ∧
      regsFin none = yOut :=
  eval_stepR1_one M origin hi q' side' true tape' pos' yOut rPos p regs T T₀ hp1 hpr (by omega) hFT
    fun rPos1 T1 hlt1 hFT1 =>
      eval_stepR1_one M origin hi q' side' false tape' pos' yOut rPos1 (p + 1) regs T1 T₀
        (by omega) hlt1 (by omega) hFT1 fun rPos2 T2 hlt2 hFT2 => by
          simpa only [Bool.false_eq_true, ↓reduceIte, show p + 1 + 1 = p + 2 by omega] using
            hcont rPos2 T2 (by omega) hFT2

private theorem foldPos_add_one_of_pos {z : ℤ} (hz : 0 < z) : foldPos (z + 1) = foldPos z + 2 := by
  unfold foldPos; split_ifs <;> omega

private theorem foldPos_add_one_of_lt_neg_one {z : ℤ} (hz : z < -1) :
    foldPos (z + 1) = foldPos z - 2 := by
  unfold foldPos; split_ifs <;> omega

private theorem foldPos_sub_one_of_gt_one {z : ℤ} (hz : 1 < z) :
    foldPos (z - 1) = foldPos z - 2 := by
  unfold foldPos; split_ifs <;> omega

private theorem foldPos_sub_one_of_neg {z : ℤ} (hz : z < 0) :
    foldPos (z - 1) = foldPos z + 2 := by
  unfold foldPos; split_ifs <;> omega

private theorem foldPos_ge_of_neg {z : ℤ} (hz : z < 0) : 2 ≤ foldPos z := by
  unfold foldPos; split_ifs <;> omega

private theorem foldPos_ge_of_lt_neg_one {z : ℤ} (hz : z < -1) : 4 ≤ foldPos z := by
  unfold foldPos; split_ifs <;> omega

private theorem foldPos_ge_of_pos {z : ℤ} (hz : 0 < z) : 3 ≤ foldPos z := by
  unfold foldPos; split_ifs <;> omega

private theorem foldPos_ge_of_gt_one {z : ℤ} (hz : 1 < z) : 5 ≤ foldPos z := by
  unfold foldPos; split_ifs <;> omega

private theorem eval_afterWriteState (M : KTuringMachine K bo) (origin : ℤ) (hi : ℕ)
    (q' : M.Q) (tape' : M.Tape) (pos : ℤ) (sh : KTMShift) (yOut : K)
    (rPos : ℕ) (regs : Option M.R → K) (T T₀ : ℤ → FoldSym M.Γ ⊕ K)
    (hheadLt : foldPos (pos + 1) < rPos) (hnextLt : foldPos (pos + sh.delta + 1) < hi)
    (hFT : FoldTape M origin hi tape' (pos + sh.delta) rPos T T₀)
    (hcont : ∀ (rPos' : ℕ) (T' : ℤ → FoldSym M.Γ ⊕ K),
      foldPos (pos + sh.delta + 1) < rPos' →
      FoldTape M origin hi tape' (pos + sh.delta) rPos' T' T₀ →
      ∃ (regsFin : Option M.R → K) (TFin : ℤ → FoldSym M.Γ ⊕ K) (steps : ℕ),
        (foldedKTMFlow M).CleanEval origin (origin + (hi : ℤ))
          (some (.exec q' (FoldSide.ofInt (pos + sh.delta + 1))))
          regs T' (origin + (foldPos (pos + sh.delta + 1) : ℤ)) regsFin TFin origin steps ∧
        (∀ i : ℤ, i ≤ origin → TFin i = T₀ i) ∧
        (∀ i : ℤ, origin < i → TFin i = .inl .blank) ∧
        regsFin none = yOut) :
    ∃ (regsFin : Option M.R → K) (TFin : ℤ → FoldSym M.Γ ⊕ K) (steps : ℕ),
      (foldedKTMFlow M).CleanEval origin (origin + (hi : ℤ))
        (some (afterWriteState M q' (FoldSide.ofInt (pos + 1)) sh))
        regs T (origin + (foldPos (pos + 1) : ℤ)) regsFin TFin origin steps ∧
      (∀ i : ℤ, i ≤ origin → TFin i = T₀ i) ∧
      (∀ i : ℤ, origin < i → TFin i = .inl .blank) ∧
      regsFin none = yOut := by
  have hrLe := hFT.rPos_le
  cases sh with
  | stay =>
    simp only [KTMShift.delta_stay, add_zero] at hcont hFT ⊢
    exact hcont rPos T hheadLt hFT
  | left =>
    have hEqL : pos + KTMShift.left.delta + 1 = (pos + 1) + 1 := by simp [KTMShift.delta_left]
    by_cases hz0 : pos + 1 = 0
    · have hSide : FoldSide.ofInt (pos + 1) = .zero := by simp [FoldSide.ofInt, hz0]
      have hSide' : FoldSide.ofInt (pos + KTMShift.left.delta + 1) = .pos := by
        rw [hEqL, hz0]; rfl
      have hf1 : foldPos (pos + 1) = 1 := by rw [hz0]; rfl
      have hf2 : foldPos (pos + KTMShift.left.delta + 1) = 3 := by rw [hEqL, hz0]; rfl
      rw [hSide]; simp only [afterWriteState]; rw [hf1]
      exact eval_stepR1_two M origin hi q' .pos tape' (pos + KTMShift.left.delta) yOut rPos 1
        regs T T₀ (le_refl _) (by omega) (by omega) hFT fun rPos' T' hlt' hFT' => by
          rw [show (1 + 2 : ℕ) = 3 from rfl, ← hf2, ← hSide']
          exact hcont rPos' T' (by omega) hFT'
    · by_cases hzPos : 0 < pos + 1
      · have hSide : FoldSide.ofInt (pos + 1) = .pos := by simp [FoldSide.ofInt, hz0, hzPos]
        have hSide' : FoldSide.ofInt (pos + KTMShift.left.delta + 1) = .pos := by
          rw [hEqL]; unfold FoldSide.ofInt; split_ifs <;> first | rfl | omega
        have hf2 : foldPos (pos + KTMShift.left.delta + 1) = foldPos (pos + 1) + 2 := by
          rw [hEqL]; exact foldPos_add_one_of_pos hzPos
        rw [hSide]; simp only [afterWriteState]
        exact eval_stepR1_two M origin hi q' .pos tape' (pos + KTMShift.left.delta) yOut rPos
          (foldPos (pos + 1)) regs T T₀ (foldPos_pos _) hheadLt (by omega) hFT
          fun rPos' T' hlt' hFT' => by
            rw [← hf2, ← hSide']; exact hcont rPos' T' (by omega) hFT'
      · have hzNeg : pos + 1 < 0 := by omega
        have hSide : FoldSide.ofInt (pos + 1) = .neg := by
          simp [FoldSide.ofInt, hz0, show ¬ (0 < pos + 1) by omega]
        rw [hSide]; simp only [afterWriteState]
        have hfGe : 2 ≤ foldPos (pos + 1) := foldPos_ge_of_neg hzNeg
        have hs1 := stepAbs_keep (M := M) (s := .negL1 q') (ns := some (.negL2 q'))
          (sh := .right) (regs := regs) (T := T) (h := origin + (foldPos (pos + 1) : ℤ))
          (fun _ => rfl)
        have hpos1 : origin + (foldPos (pos + 1) : ℤ) + KTMShift.right.delta =
            origin + ((foldPos (pos + 1) - 1 : ℕ) : ℤ) := by simp; omega
        have hs2 := stepAbs_keep (M := M) (s := .negL2 q') (ns := some (.negLCheck q'))
          (sh := .right) (regs := regs) (T := T)
          (h := origin + ((foldPos (pos + 1) - 1 : ℕ) : ℤ)) (fun _ => rfl)
        have hpos2 : origin + ((foldPos (pos + 1) - 1 : ℕ) : ℤ) + KTMShift.right.delta =
            origin + ((foldPos (pos + 1) - 2 : ℕ) : ℤ) := by simp; omega
        by_cases hzm1 : pos + 1 = -1
        · have hfEq : foldPos (pos + 1) = 2 := by rw [hzm1]; rfl
          have hfNext : foldPos (pos + KTMShift.left.delta + 1) = 1 := by rw [hEqL, hzm1]; rfl
          have hSide' : FoldSide.ofInt (pos + KTMShift.left.delta + 1) = .zero := by
            rw [hEqL, hzm1]; rfl
          have hAt0 : origin + ((foldPos (pos + 1) - 2 : ℕ) : ℤ) = origin := by rw [hfEq]; simp
          have hcell0 : T (origin + ((foldPos (pos + 1) - 2 : ℕ) : ℤ)) = .inl .origin := by
            rw [hAt0]; exact hFT.at_origin
          have hc3 : (foldedKTMFlow M).CleanExitStep (.negLCheck q') regs T
              (origin + ((foldPos (pos + 1) - 2 : ℕ) : ℤ)) :=
            (KTMFlow.cleanExitStep_inl_iff hcell0).mpr
              ⟨some (.exec q' .zero), .keep, ∅, .left, rfl, rfl, fun _ _ h' => by cases h'⟩
          obtain ⟨rFin, TFin, steps, hEv, hL, hA, hOut⟩ := hcont rPos T (by omega) hFT
          refine ⟨rFin, TFin, steps + 3, .step (by omega) (by omega) hs1.1 ?_, hL, hA, hOut⟩
          rw [hs1.2, hpos1]; dsimp only; refine .step (by omega) (by omega) hs2.1 ?_
          rw [hs2.2, hpos2]; dsimp only; refine .step (by omega) (by omega) hc3 ?_
          rw [KTMFlow.stepAbs_inl hcell0 rfl (fun _ _ h' => by cases h')]
          dsimp only [KTMFlow.writeSymTape_eq]
          rw [hAt0, show origin + KTMShift.left.delta =
              origin + (foldPos (pos + KTMShift.left.delta + 1) : ℤ) by rw [hfNext]; simp,
            ← hSide']
          exact hEv
        · have hzLtM1 : pos + 1 < -1 := by omega
          have hfGe4 : 4 ≤ foldPos (pos + 1) := foldPos_ge_of_lt_neg_one hzLtM1
          have hfNext : foldPos (pos + KTMShift.left.delta + 1) = foldPos (pos + 1) - 2 := by
            rw [hEqL]; exact foldPos_add_one_of_lt_neg_one hzLtM1
          have hSide' : FoldSide.ofInt (pos + KTMShift.left.delta + 1) = .neg := by
            rw [hEqL]; unfold FoldSide.ofInt; split_ifs <;> first | rfl | omega
          have hs3 := stepAbs_keep_ne (M := M) (s := .negLCheck q') (ns := some (.exec q' .neg))
            (sh := .stay) (bad := .origin) (regs := regs) (T := T)
            (h := origin + ((foldPos (pos + 1) - 2 : ℕ) : ℤ))
            (hFT.mid_ne (foldPos (pos + 1) - 2) (by omega) (by omega)).1
            (fun g hg => by cases g with | origin => exact False.elim (hg rfl) | _ => rfl)
            (fun _ => rfl)
          obtain ⟨rFin, TFin, steps, hEv, hL, hA, hOut⟩ := hcont rPos T (by omega) hFT
          refine ⟨rFin, TFin, steps + 3, .step (by omega) (by omega) hs1.1 ?_, hL, hA, hOut⟩
          rw [hs1.2, hpos1]; dsimp only; refine .step (by omega) (by omega) hs2.1 ?_
          rw [hs2.2, hpos2]; dsimp only; refine .step (by omega) (by omega) hs3.1 ?_
          rw [hs3.2]; simp only [KTMShift.delta_stay, add_zero]
          rw [← hfNext, ← hSide']; exact hEv
  | right =>
    have hEqR : pos + KTMShift.right.delta + 1 = (pos + 1) - 1 := by
      simp only [KTMShift.delta_right]; omega
    by_cases hz0 : pos + 1 = 0
    · have hSide : FoldSide.ofInt (pos + 1) = .zero := by simp [FoldSide.ofInt, hz0]
      have hSide' : FoldSide.ofInt (pos + KTMShift.right.delta + 1) = .neg := by
        rw [hEqR, hz0]; rfl
      have hf1 : foldPos (pos + 1) = 1 := by rw [hz0]; rfl
      have hf2 : foldPos (pos + KTMShift.right.delta + 1) = 2 := by rw [hEqR, hz0]; rfl
      rw [hSide]; simp only [afterWriteState]; rw [hf1]
      exact eval_stepR1_one M origin hi q' .neg false tape' (pos + KTMShift.right.delta) yOut
        rPos 1 regs T T₀ (le_refl _) (by omega) (by omega) hFT fun rPos' T' hlt' hFT' => by
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (1 + 1 : ℕ) = 2 from rfl, ← hf2, ← hSide']
          exact hcont rPos' T' (by omega) hFT'
    · by_cases hzPos : 0 < pos + 1
      · have hSide : FoldSide.ofInt (pos + 1) = .pos := by simp [FoldSide.ofInt, hz0, hzPos]
        rw [hSide]; simp only [afterWriteState]
        have hfGe3 : 3 ≤ foldPos (pos + 1) := foldPos_ge_of_pos hzPos
        have hfNext : foldPos (pos + KTMShift.right.delta + 1) = foldPos (pos + 1) - 2 := by
          rw [hEqR]
          by_cases hz1 : pos + 1 = 1
          · rw [hz1]; rfl
          · exact foldPos_sub_one_of_gt_one (by omega)
        have hs1 := stepAbs_keep (M := M) (s := .posL1 q') (ns := some (.posL2 q'))
          (sh := .right) (regs := regs) (T := T) (h := origin + (foldPos (pos + 1) : ℤ))
          (fun _ => rfl)
        have hpos1 : origin + (foldPos (pos + 1) : ℤ) + KTMShift.right.delta =
            origin + ((foldPos (pos + 1) - 1 : ℕ) : ℤ) := by simp; omega
        have hs2 := stepAbs_keep (M := M) (s := .posL2 q') (ns := some (.posL3 q'))
          (sh := .right) (regs := regs) (T := T)
          (h := origin + ((foldPos (pos + 1) - 1 : ℕ) : ℤ)) (fun _ => rfl)
        have hpos2 : origin + ((foldPos (pos + 1) - 1 : ℕ) : ℤ) + KTMShift.right.delta =
            origin + ((foldPos (pos + 1) - 2 : ℕ) : ℤ) := by simp; omega
        have hs3 := stepAbs_keep (M := M) (s := .posL3 q') (ns := some (.posLCheck q'))
          (sh := .right) (regs := regs) (T := T)
          (h := origin + ((foldPos (pos + 1) - 2 : ℕ) : ℤ)) (fun _ => rfl)
        have hpos3 : origin + ((foldPos (pos + 1) - 2 : ℕ) : ℤ) + KTMShift.right.delta =
            origin + ((foldPos (pos + 1) - 3 : ℕ) : ℤ) := by simp; omega
        by_cases hz1 : pos + 1 = 1
        · have hfEq : foldPos (pos + 1) = 3 := by rw [hz1]; rfl
          have hSide' : FoldSide.ofInt (pos + KTMShift.right.delta + 1) = .zero := by
            rw [hEqR, hz1]; rfl
          have hAt0 : origin + ((foldPos (pos + 1) - 3 : ℕ) : ℤ) = origin := by rw [hfEq]; simp
          have hcell0 : T (origin + ((foldPos (pos + 1) - 3 : ℕ) : ℤ)) = .inl .origin := by
            rw [hAt0]; exact hFT.at_origin
          have hc4 : (foldedKTMFlow M).CleanExitStep (.posLCheck q') regs T
              (origin + ((foldPos (pos + 1) - 3 : ℕ) : ℤ)) :=
            (KTMFlow.cleanExitStep_inl_iff hcell0).mpr
              ⟨some (.exec q' .zero), .keep, ∅, .left, rfl, rfl, fun _ _ h' => by cases h'⟩
          obtain ⟨rFin, TFin, steps, hEv, hL, hA, hOut⟩ := hcont rPos T (by omega) hFT
          refine ⟨rFin, TFin, steps + 4, .step (by omega) (by omega) hs1.1 ?_, hL, hA, hOut⟩
          rw [hs1.2, hpos1]; dsimp only; refine .step (by omega) (by omega) hs2.1 ?_
          rw [hs2.2, hpos2]; dsimp only; refine .step (by omega) (by omega) hs3.1 ?_
          rw [hs3.2, hpos3]; dsimp only; refine .step (by omega) (by omega) hc4 ?_
          rw [KTMFlow.stepAbs_inl hcell0 rfl (fun _ _ h' => by cases h')]
          dsimp only [KTMFlow.writeSymTape_eq]
          rw [hAt0, show origin + KTMShift.left.delta =
              origin + (foldPos (pos + KTMShift.right.delta + 1) : ℤ) by rw [hfNext, hfEq]; simp,
            ← hSide']
          exact hEv
        · have hfGe5 : 5 ≤ foldPos (pos + 1) := foldPos_ge_of_gt_one (by omega)
          have hSide' : FoldSide.ofInt (pos + KTMShift.right.delta + 1) = .pos := by
            rw [hEqR]; unfold FoldSide.ofInt; split_ifs <;> first | rfl | omega
          have hs4 := stepAbs_keep_ne (M := M) (s := .posLCheck q') (ns := some (.exec q' .pos))
            (sh := .left) (bad := .origin) (regs := regs) (T := T)
            (h := origin + ((foldPos (pos + 1) - 3 : ℕ) : ℤ))
            (hFT.mid_ne (foldPos (pos + 1) - 3) (by omega) (by omega)).1
            (fun g hg => by cases g with | origin => exact False.elim (hg rfl) | _ => rfl)
            (fun _ => rfl)
          obtain ⟨rFin, TFin, steps, hEv, hL, hA, hOut⟩ := hcont rPos T (by omega) hFT
          refine ⟨rFin, TFin, steps + 4, .step (by omega) (by omega) hs1.1 ?_, hL, hA, hOut⟩
          rw [hs1.2, hpos1]; dsimp only; refine .step (by omega) (by omega) hs2.1 ?_
          rw [hs2.2, hpos2]; dsimp only; refine .step (by omega) (by omega) hs3.1 ?_
          rw [hs3.2, hpos3]; dsimp only; refine .step (by omega) (by omega) hs4.1 ?_
          rw [hs4.2]; dsimp only
          rw [show origin + ((foldPos (pos + 1) - 3 : ℕ) : ℤ) + KTMShift.left.delta =
              origin + (foldPos (pos + KTMShift.right.delta + 1) : ℤ) by
                rw [hfNext]; simp; omega, ← hSide']
          exact hEv
      · have hzNeg : pos + 1 < 0 := by omega
        have hSide : FoldSide.ofInt (pos + 1) = .neg := by
          simp [FoldSide.ofInt, hz0, show ¬ (0 < pos + 1) by omega]
        have hSide' : FoldSide.ofInt (pos + KTMShift.right.delta + 1) = .neg := by
          rw [hEqR]; unfold FoldSide.ofInt; split_ifs <;> first | rfl | omega
        have hf2 : foldPos (pos + KTMShift.right.delta + 1) = foldPos (pos + 1) + 2 := by
          rw [hEqR]; exact foldPos_sub_one_of_neg hzNeg
        rw [hSide]; simp only [afterWriteState]
        exact eval_stepR1_two M origin hi q' .neg tape' (pos + KTMShift.right.delta) yOut rPos
          (foldPos (pos + 1)) regs T T₀ (foldPos_pos _) hheadLt (by omega) hFT
          fun rPos' T' hlt' hFT' => by
            rw [← hf2, ← hSide']; exact hcont rPos' T' (by omega) hFT'

/-! ### Main Simulation Loop and Theorem -/

private theorem tracePos_mem_traceCells_of_le (M : KTuringMachine K bo) (cfg : M.Config)
    (pos : ℤ) {k t : ℕ} (hk : k ≤ t) :
    M.tracePos k cfg pos + 1 ∈ M.traceCells t cfg pos := by
  induction k generalizing t cfg pos with
  | zero => simp only [KTuringMachine.tracePos_zero]; exact M.start_mem_traceCells t cfg pos
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [KTuringMachine.tracePos_succ, KTuringMachine.traceCells_succ]
      exact Finset.mem_insert_of_mem (ih (M.step cfg) (pos + M.stepDelta cfg) (by omega))

private theorem tracePos_add_one_eq (M : KTuringMachine K bo) (n : ℕ) (c : M.Config) (p : ℤ) :
    M.tracePos (n + 1) c p = M.tracePos n c p + M.stepDelta (M.run n c) := by
  induction n generalizing c p with
  | zero => simp [KTuringMachine.tracePos_succ]
  | succ n ih =>
    rw [KTuringMachine.tracePos_succ, KTuringMachine.run_succ,
      ih (M.step c) (p + M.stepDelta c), ← KTuringMachine.tracePos_succ]

private theorem eval_exec_loop (M : KTuringMachine K bo) (origin : ℤ) (xs : List K) (y : K)
    (t : ℕ) (hHalt : M.HaltsWith xs [y] t) (hi : ℕ)
    (hhiBound : ∀ k ≤ t, foldPos (M.tracePos k (M.initConfig xs) 0 + 1) < hi)
    (rem k : ℕ) (hk : k + rem = t) {q : M.Q}
    (hq : (M.run k (M.initConfig xs)).state = some q)
    (rPos : ℕ) (regs : Option M.R → K) (T T₀ : ℤ → FoldSym M.Γ ⊕ K)
    (hregs : ∀ r : M.R, regs (some r) = (M.run k (M.initConfig xs)).regs r)
    (hheadLt : foldPos (M.tracePos k (M.initConfig xs) 0 + 1) < rPos)
    (hFT : FoldTape M origin hi (M.run k (M.initConfig xs)).tape
      (M.tracePos k (M.initConfig xs) 0) rPos T T₀) :
    ∃ (regsFin : Option M.R → K) (TFin : ℤ → FoldSym M.Γ ⊕ K) (steps : ℕ),
      (foldedKTMFlow M).CleanEval origin (origin + (hi : ℤ))
        (some (.exec q (FoldSide.ofInt (M.tracePos k (M.initConfig xs) 0 + 1))))
        regs T (origin + (foldPos (M.tracePos k (M.initConfig xs) 0 + 1) : ℤ))
        regsFin TFin origin steps ∧
      regsFin none = y ∧
      (∀ i : ℤ, i ≤ origin → TFin i = T₀ i) ∧
      (∀ i : ℤ, origin < i → TFin i = .inl .blank) := by
  classical
  induction rem generalizing k q rPos regs T with
  | zero =>
    have hkt : k = t := by omega
    subst hkt; rw [(M.haltsWith_iff.mp hHalt).1] at hq; cases hq
  | succ rem ih =>
    set cfg := M.run k (M.initConfig xs)
    set pos := M.tracePos k (M.initConfig xs) 0
    set side := FoldSide.ofInt (pos + 1)
    set hCur : ℤ := origin + (foldPos (pos + 1) : ℤ)
    have hCfgSucc : M.run (k + 1) (M.initConfig xs) = M.step cfg := by
      rw [KTuringMachine.run_add, KTuringMachine.run_succ, KTuringMachine.run_zero]
    have hPosSucc : M.tracePos (k + 1) (M.initConfig xs) 0 = pos + M.stepDelta cfg :=
      tracePos_add_one_eq M k (M.initConfig xs) 0
    have hHeadPos : 1 ≤ foldPos (pos + 1) := foldPos_pos _
    have hHeadLeHi : foldPos (pos + 1) ≤ hi := le_of_lt (hhiBound k (by omega))
    have hDecCur : decodeFoldCell M (T hCur) = cfg.tape 1 := by
      have := hFT.decode_eq (pos + 1)
      simpa only [hCur, add_sub_cancel_left] using this
    rcases hcell : T hCur with gF | a
    · -- Symbolic cell `gF`: cannot halt since output `[y]` has `tape 1 = .inr y`.
      let g : M.Γ := match gF with | .sub g' => g' | _ => M.blank
      have hTape1 : cfg.tape 1 = .inl g := by rw [← hDecCur, hcell]; cases gF <;> rfl
      have hStepCfg := M.step_some_inl cfg hq hTape1
      have hDeltaCfg := M.stepDelta_some_inl cfg hq hTape1
      have hNotHalt : (M.step cfg).state ≠ none := by
        intro hNone
        have hFinal : M.run t (M.initConfig xs) = M.step cfg := by
          rw [show t = (k + 1) + rem by omega, KTuringMachine.run_add, hCfgSucc]
          have hEq : M.step cfg = ⟨none, (M.step cfg).regs, (M.step cfg).tape⟩ :=
            KTuringMachine.Config.ext hNone rfl rfl
          rw [hEq, KTuringMachine.run_halted]
        have hOutY : (M.run t (M.initConfig xs)).tape 1 = .inr y := by
          simpa using (M.hasKOutput_iff.mp (M.haltsWith_iff.mp hHalt).2).1 0 (by simp)
        rw [hFinal, hStepCfg] at hOutY
        rcases hδ : M.delta q (.inl g) with _ | ⟨q', wr, regSet, sh⟩
        · rw [hδ] at hOutY; dsimp only at hOutY; rw [hTape1] at hOutY; cases hOutY
        · rw [hδ] at hOutY hStepCfg; dsimp only at hOutY hStepCfg
          split_ifs at hOutY hStepCfg
          · rw [hTape1] at hOutY; cases hOutY
          · cases wr with
            | arith _ _ => rw [hTape1] at hOutY; cases hOutY
            | sym _ => rw [hStepCfg] at hNone; cases hNone
            | val _ => rw [hStepCfg] at hNone; cases hNone
            | keep => rw [hStepCfg] at hNone; cases hNone
      rcases hδ : M.delta q (.inl g) with _ | ⟨q', wr, regSet, sh⟩
      · rw [hδ] at hStepCfg; exact False.elim (hNotHalt (by rw [hStepCfg]))
      · rw [hδ] at hStepCfg hDeltaCfg; dsimp only at hStepCfg hDeltaCfg
        by_cases hRegNe : regSet ≠ ∅
        · split_ifs at hStepCfg
          exact False.elim (hNotHalt (by rw [hStepCfg]))
        · have hRegEmp : regSet = ∅ := not_not.mp hRegNe
          subst hRegEmp
          simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hStepCfg hDeltaCfg
          have hNotArith : ∀ aop r, wr ≠ .arith aop r := fun aop r hwr => by
            subst hwr; exact hNotHalt (by rw [hStepCfg])
          have hδF : (foldedKTMFlow M).delta (.exec q side) (.inl gF) =
              some (some (afterWriteState M q' side sh), foldWrite M wr, ∅, .stay) := by
            unfold foldedKTMFlow; dsimp only
            cases wr with
            | arith aop r => exact False.elim (hNotArith aop r rfl)
            | sym _ | val _ | keep =>
              cases gF <;> (dsimp only [g] at hδ; rw [hδ]; simp)
          have hwrF : ∀ aop r, foldWrite M wr ≠ .arith aop r := by
            cases wr with
            | arith aop r => exact False.elim (hNotArith aop r rfl)
            | _ => intro _ _; simp [foldWrite]
          have hc : (foldedKTMFlow M).CleanExitStep (.exec q side) regs T hCur :=
            (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨_, _, ∅, .stay, hδF, rfl, hwrF⟩
          let T1 := KTMFlow.writeSymTape (foldWrite M wr) T hCur
          have hNextSt : (M.step cfg).state = some q' := by
            cases wr with
            | arith aop r => exact False.elim (hNotArith aop r rfl)
            | sym _ => rw [hStepCfg]
            | val _ => rw [hStepCfg]
            | keep => rw [hStepCfg]
          have hNextDelta : M.stepDelta cfg = sh.delta := by
            cases wr with
            | arith aop r => exact False.elim (hNotArith aop r rfl)
            | sym _ => exact hDeltaCfg
            | val _ => exact hDeltaCfg
            | keep => exact hDeltaCfg
          have hNextRegs : (M.step cfg).regs = cfg.regs := by
            cases wr with
            | arith aop r => exact False.elim (hNotArith aop r rfl)
            | sym _ => rw [hStepCfg]
            | val _ => rw [hStepCfg]
            | keep => rw [hStepCfg]
          have hNextLt : foldPos (pos + sh.delta + 1) < hi := by
            have := hhiBound (k + 1) (by omega); rwa [hPosSucc, hNextDelta] at this
          have hT1_ne : ∀ i : ℤ, i ≠ hCur → T1 i = T i := fun i hi' => by
            cases wr with
            | arith aop r => exact False.elim (hNotArith aop r rfl)
            | keep => rfl
            | sym _ => simp [T1, foldWrite, hi']
            | val _ => simp [T1, foldWrite, hi']
          have hFT1 : FoldTape M origin hi (M.step cfg).tape (pos + sh.delta) rPos T1 T₀ :=
            { left_eq := fun i hi0 => by rw [hT1_ne i (by omega)]; exact hFT.left_eq i hi0
              at_origin := by rw [hT1_ne origin (by omega)]; exact hFT.at_origin
              rPos_ge := hFT.rPos_ge
              rPos_le := hFT.rPos_le
              at_rightEnd := by rw [hT1_ne _ (by omega)]; exact hFT.at_rightEnd
              mid_ne := fun j hj1 hj2 => by
                by_cases hj : origin + (j : ℤ) = hCur
                · rw [hj]
                  cases wr with
                  | arith aop r => exact False.elim (hNotArith aop r rfl)
                  | keep => exact hFT.mid_ne (foldPos (pos + 1)) hHeadPos hheadLt
                  | sym _ => simp [T1, foldWrite]
                  | val _ => simp [T1, foldWrite]
                · rw [hT1_ne _ hj]; exact hFT.mid_ne j hj1 hj2
              after_blank := fun i hi0 => by rw [hT1_ne i (by omega)]; exact hFT.after_blank i hi0
              decode_eq := fun z => by
                have hidx : z - (pos + sh.delta) + sh.delta = z - pos := by omega
                by_cases hz : z = pos + 1
                · subst hz
                  change decodeFoldCell M (T1 hCur) = _
                  cases wr with
                  | arith aop r => exact False.elim (hNotArith aop r rfl)
                  | keep =>
                    rw [hStepCfg]; simp only [KTMShift.apply_apply, hidx, add_sub_cancel_left]
                    exact hDecCur
                  | sym g' =>
                    rw [hStepCfg]; simp only [KTMShift.apply_apply, hidx, add_sub_cancel_left,
                      Function.update_self, T1, foldWrite, KTMFlow.writeSymTape_eq, decodeFoldCell]
                  | val c =>
                    rw [hStepCfg]; simp only [KTMShift.apply_apply, hidx, add_sub_cancel_left,
                      Function.update_self, T1, foldWrite, KTMFlow.writeSymTape_eq, decodeFoldCell]
                · have hneH : origin + (foldPos z : ℤ) ≠ hCur := fun hEq =>
                    hz (foldPos_injective (by omega))
                  rw [hT1_ne _ hneH, hFT.decode_eq z]
                  have hne1 : z - pos ≠ 1 := by omega
                  cases wr with
                  | arith aop r => exact False.elim (hNotArith aop r rfl)
                  | keep => rw [hStepCfg]; simp only [KTMShift.apply_apply, hidx]
                  | sym _ =>
                    rw [hStepCfg]
                    simp only [KTMShift.apply_apply, hidx, Function.update_of_ne hne1]
                  | val _ =>
                    rw [hStepCfg]
                    simp only [KTMShift.apply_apply, hidx, Function.update_of_ne hne1] }
          obtain ⟨rFin, TFin, steps, hEv, hL, hA, hOut⟩ :=
            eval_afterWriteState M origin hi q' (M.step cfg).tape pos sh y rPos regs T1 T₀
              hheadLt hNextLt hFT1 fun rPos' T' hlt' hFT' => by
                have hFTs : FoldTape M origin hi (M.run (k + 1) (M.initConfig xs)).tape
                    (M.tracePos (k + 1) (M.initConfig xs) 0) rPos' T' T₀ := by
                  rw [hCfgSucc, hPosSucc, hNextDelta]; exact hFT'
                obtain ⟨rF, TF, st, hE, hO, hL', hA'⟩ := ih (k + 1) (by omega)
                  (by rw [hCfgSucc]; exact hNextSt) rPos' regs T'
                  (fun r => by rw [hCfgSucc, hNextRegs]; exact hregs r)
                  (by rw [hPosSucc, hNextDelta]; exact hlt') hFTs
                rw [hPosSucc, hNextDelta] at hE
                exact ⟨rF, TF, st, hE, hL', hA', hO⟩
          refine ⟨rFin, TFin, steps + 1, .step (by omega) (by omega) hc ?_, hOut, hL, hA⟩
          rw [KTMFlow.stepAbs_inl hcell hδF hwrF]
          simpa [KTMShift.delta_stay] using hEv
    · -- `K`-valued cell `a` (`cfg.tape 1 = .inr a`).
      have hTape1 : cfg.tape 1 = .inr a := by rw [← hDecCur, hcell]; rfl
      have hStepCfg := M.step_some_inr cfg hq hTape1
      have hDeltaCfg := M.stepDelta_some_inr cfg hq hTape1
      set b : Bool := decide (bo.evalRel (M.branchPred q).1.toRelOp a (cfg.regs (M.branchPred q).2))
      have hb : b = true ↔ bo.evalRel ((foldedKTMFlow M).branchPred (.exec q side)).1.toRelOp a
          (regs ((foldedKTMFlow M).branchPred (.exec q side)).2) := by
        simp only [foldedKTMFlow, hregs, b, decide_eq_true_iff]
      have hc : (foldedKTMFlow M).CleanExitStep (.exec q side) regs T hCur :=
        (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b' _ => by
          unfold foldedKTMFlow; dsimp only
          cases M.delta q (.inr b') with
          | none => exact ⟨_, _, _, _, rfl⟩
          | some _ => exact ⟨_, _, _, _, rfl⟩
      rcases hδ : M.delta q (.inr b) with _ | ⟨q', wr, regSet, sh⟩
      · -- Halting transition! Capture `a = y` into register `none` and clean up.
        have hNone : (M.step cfg).state = none := by rw [hStepCfg]; simp [b, hδ]
        have hFinal : M.run t (M.initConfig xs) = M.step cfg := by
          rw [show t = (k + 1) + rem by omega, KTuringMachine.run_add, hCfgSucc]
          have hEq : M.step cfg = ⟨none, (M.step cfg).regs, (M.step cfg).tape⟩ :=
            KTuringMachine.Config.ext hNone rfl rfl
          rw [hEq, KTuringMachine.run_halted]
        have hOutY : (M.run t (M.initConfig xs)).tape 1 = .inr y := by
          simpa using (M.hasKOutput_iff.mp (M.haltsWith_iff.mp hHalt).2).1 0 (by simp)
        rw [hFinal, hStepCfg] at hOutY
        have haEq : a = y := by
          simp only [b, hδ] at hOutY; rw [hTape1] at hOutY; exact Sum.inr.inj hOutY
        have hδF : (foldedKTMFlow M).delta (.exec q side) (.inr b) =
            some (some .cleanScanR, .keep, {none}, .stay) := by
          unfold foldedKTMFlow; dsimp only; rw [hδ]
        let regs' : Option M.R → K :=
          fun r => if r ∈ ({none} : Finset (Option M.R)) then a else regs r
        obtain ⟨TFin, steps, hClean, hL, hA⟩ := eval_cleanScanR M origin hi rPos regs' T T₀
          (by have := hFT.rPos_ge; omega) hFT.rPos_le hFT.left_eq hFT.at_origin hFT.at_rightEnd
          hFT.mid_ne hFT.after_blank (foldPos (pos + 1)) hHeadPos (le_of_lt hheadLt)
        refine ⟨regs', TFin, steps + 1, .step (by omega) (by omega) hc ?_,
          by simp [regs', haEq], hL, hA⟩
        rw [KTMFlow.stepAbs_inr hcell hb hδF]
        have hT : Function.update T hCur (.inr a) = T := by
          funext i; by_cases hi' : i = hCur
          · subst hi'; simp [hcell]
          · simp [hi']
        simpa [hT, regs', KTMShift.delta_stay] using hClean
      · -- Active transition `(q', wr, regSet, sh)` on `.inr a`.
        have hδF : (foldedKTMFlow M).delta (.exec q side) (.inr b) =
            some (some (afterWriteState M q' side sh), foldWrite M wr,
              regSet.image Option.some, .stay) := by
          unfold foldedKTMFlow; dsimp only; rw [hδ]
        let regs' : Option M.R → K := fun r => if r ∈ regSet.image Option.some then a else regs r
        let T1 : ℤ → FoldSym M.Γ ⊕ K :=
          Function.update T hCur (KTMFlow.writeKCell (foldWrite M wr) regs a)
        have hNextSt : (M.step cfg).state = some q' := by rw [hStepCfg]; simp [b, hδ]
        have hNextDelta : M.stepDelta cfg = sh.delta := by rw [hDeltaCfg]; simp [b, hδ]
        have hNextRegs : ∀ r : M.R, regs' (some r) = (M.step cfg).regs r := fun r => by
          rw [hStepCfg]; simp only [b, hδ]
          have hmem : Option.some r ∈ regSet.image Option.some ↔ r ∈ regSet :=
            ⟨fun hm => by rcases Finset.mem_image.mp hm with ⟨r', hr', heq⟩; cases heq; exact hr',
             fun hm => Finset.mem_image_of_mem Option.some hm⟩
          simp only [regs', hmem, hregs r]
        have hNextLt : foldPos (pos + sh.delta + 1) < hi := by
          have := hhiBound (k + 1) (by omega); rwa [hPosSucc, hNextDelta] at this
        have hFT1 : FoldTape M origin hi (M.step cfg).tape (pos + sh.delta) rPos T1 T₀ :=
          { left_eq := fun i hi0 => by
              simp [T1, Function.update_of_ne (by omega : i ≠ hCur), hFT.left_eq i hi0]
            at_origin := by
              simp [T1, Function.update_of_ne (by omega : origin ≠ hCur), hFT.at_origin]
            rPos_ge := hFT.rPos_ge
            rPos_le := hFT.rPos_le
            at_rightEnd := by
              simp [T1, Function.update_of_ne (by omega : origin + (rPos : ℤ) ≠ hCur),
                hFT.at_rightEnd]
            mid_ne := fun j hj1 hj2 => by
              by_cases hj : origin + (j : ℤ) = hCur
              · rw [hj]; simp only [T1, Function.update_self]
                cases wr <;> simp [foldWrite]
              · dsimp only [T1]; rw [Function.update_of_ne hj]; exact hFT.mid_ne j hj1 hj2
            after_blank := fun i hi0 => by
              simp [T1, Function.update_of_ne (by omega : i ≠ hCur), hFT.after_blank i hi0]
            decode_eq := fun z => by
              have hidx : z - (pos + sh.delta) + sh.delta = z - pos := by omega
              by_cases hz : z = pos + 1
              · subst hz
                change decodeFoldCell M (T1 hCur) = _
                rw [hStepCfg]; simp only [b, hδ, KTMShift.apply_apply, hidx, add_sub_cancel_left,
                  Function.update_self, T1]
                cases wr with
                | sym g' => rfl
                | val c => rfl
                | keep => rfl
                | arith op r => simp [foldWrite, decodeFoldCell, hregs r]
              · have hneH : origin + (foldPos z : ℤ) ≠ hCur := fun hEq =>
                  hz (foldPos_injective (by omega))
                simp only [T1, Function.update_of_ne hneH]
                rw [hFT.decode_eq z, hStepCfg]
                have hne1 : z - pos ≠ 1 := by omega
                simp only [b, hδ, KTMShift.apply_apply, hidx, Function.update_of_ne hne1] }
        obtain ⟨rFin, TFin, steps, hEv, hL, hA, hOut⟩ :=
          eval_afterWriteState M origin hi q' (M.step cfg).tape pos sh y rPos regs' T1 T₀
            hheadLt hNextLt hFT1 fun rPos' T' hlt' hFT' => by
              have hFTs : FoldTape M origin hi (M.run (k + 1) (M.initConfig xs)).tape
                  (M.tracePos (k + 1) (M.initConfig xs) 0) rPos' T' T₀ := by
                rw [hCfgSucc, hPosSucc, hNextDelta]; exact hFT'
              obtain ⟨rF, TF, st, hE, hO, hL', hA'⟩ := ih (k + 1) (by omega)
                (by rw [hCfgSucc]; exact hNextSt) rPos' regs' T'
                (fun r => by rw [hCfgSucc]; exact hNextRegs r)
                (by rw [hPosSucc, hNextDelta]; exact hlt') hFTs
              rw [hPosSucc, hNextDelta] at hE
              exact ⟨rF, TF, st, hE, hL', hA', hO⟩
        refine ⟨rFin, TFin, steps + 1, .step (by omega) (by omega) hc ?_, hOut, hL, hA⟩
        rw [KTMFlow.stepAbs_inr hcell hb hδF]
        simpa [regs', T1, KTMShift.delta_stay] using hEv

/-- Full correctness & space bound for `foldedKTMProg M` (`foldedKTMFlow M`): starting at `origin`
with `xs` placed at odd offsets `origin + 2*k + 3` (`k < |xs|`), `.origin` at `origin`, `.rightEnd`
at `origin + 2*|xs| + 4`, and `.blank` elsewhere `> origin`, whenever `M.HaltsWith xs [y] t`,
`foldedKTMProg M` halts cleanly back at `origin` with `regsFin none = y`, restores every cell
`> origin` to `.blank`, preserves every cell `≤ origin`, and stays inside
`[origin, origin + 2 * M.spaceUsed xs t + 4]`. -/
theorem runs_foldedKTMProg (M : KTuringMachine K bo) (xs : List K) (y : K) (t : ℕ)
    (hHalt : M.HaltsWith xs [y] t) (origin : ℤ) (regs : Option M.R → K)
    (T : ℤ → FoldSym M.Γ ⊕ K)
    (horig : T origin = .inl .origin)
    (hxs : ∀ k : ℕ, (hk : k < xs.length) → T (origin + ((2 * k + 3 : ℕ) : ℤ)) = .inr (xs[k]'hk))
    (hrend : T (origin + ((2 * xs.length + 4 : ℕ) : ℤ)) = .inl .rightEnd)
    (hblank : ∀ k : ℕ, 1 ≤ k → k ≠ 2 * xs.length + 4 → (∀ j < xs.length, k ≠ 2 * j + 3) →
      T (origin + (k : ℤ)) = .inl .blank) :
    let hi : ℕ := 2 * M.spaceUsed xs t + 4
    ∃ (regsFin : Option M.R → K) (TFin : ℤ → FoldSym M.Γ ⊕ K) (steps : ℕ),
      (foldedKTMProg M).Runs regs T origin regsFin TFin origin origin (origin + (hi : ℤ)) steps ∧
      regsFin none = y ∧
      (∀ i : ℤ, i ≤ origin → TFin i = T i) ∧
      (∀ i : ℤ, origin < i → TFin i = .inl .blank) := by
  classical
  dsimp only
  set hi : ℕ := 2 * M.spaceUsed xs t + 4
  obtain ⟨loM, hiM, hlo1, hhi1, hInSub, hTrSub, _, hSpEq⟩ := M.exists_Icc_usedCells xs t
  have hxsLeSp : xs.length ≤ M.spaceUsed xs t := by
    by_cases h0 : xs.length = 0
    · omega
    · have hmem : (xs.length : ℤ) ∈ Finset.Icc loM hiM :=
        hInSub (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
      simp only [Finset.mem_Icc] at hmem; omega
  have hhiBound : ∀ k ≤ t, foldPos (M.tracePos k (M.initConfig xs) 0 + 1) < hi := fun k hk => by
    have hmem : M.tracePos k (M.initConfig xs) 0 + 1 ∈ Finset.Icc loM hiM :=
      hTrSub (tracePos_mem_traceCells_of_le M (M.initConfig xs) 0 hk)
    simp only [Finset.mem_Icc] at hmem
    have habs : (M.tracePos k (M.initConfig xs) 0 + 1).natAbs ≤ M.spaceUsed xs t := by omega
    have hfp := foldPos_le_bound (M.tracePos k (M.initConfig xs) 0 + 1)
    omega
  have hB1 : T (origin + 1) = .inl .blank := by
    simpa using hblank 1 (le_refl _) (by omega) (fun j _ => by omega)
  have hs0 := stepAbs_keep (M := M) (s := .initStep0) (ns := some .initWriteZero)
    (sh := .left) (regs := regs) (T := T) (h := origin) (fun _ => rfl)
  have hs1 := stepAbs_writeVal (M := M) (s := .initWriteZero) (ns := some .initClearRegs)
    (c := 0) (sh := .stay) (regs := regs) (T := T) (h := origin + 1) (fun _ => rfl)
  let Ttmp := Function.update T (origin + 1) (.inr (0 : K))
  have hcellTmp : Ttmp (origin + 1) = .inr (0 : K) := Function.update_self _ _ _
  have hc2 : (foldedKTMFlow M).CleanExitStep .initClearRegs regs Ttmp (origin + 1) :=
    (KTMFlow.cleanExitStep_inr_iff hcellTmp).mpr fun _ _ => ⟨_, _, _, _, rfl⟩
  let regs0 : Option M.R → K :=
    fun r => if r ∈ (Finset.univ.image Option.some : Finset (Option M.R)) then 0 else regs r
  have hTrest : Function.update Ttmp (origin + 1) (.inl .blank) = T := by
    funext i; by_cases h1 : i = origin + 1
    · subst h1; simp [hB1]
    · simp [Ttmp, Function.update_of_ne h1]
  have hs3 := stepAbs_keep (M := M) (s := .initToOne) (ns := some (.exec M.q₀ .pos))
    (sh := .left) (regs := regs0) (T := T) (h := origin + 2) (fun _ => rfl)
  have hFT0 : FoldTape M origin hi (M.run 0 (M.initConfig xs)).tape
      (M.tracePos 0 (M.initConfig xs) 0) (2 * xs.length + 4) T T :=
    { left_eq := fun _ _ => rfl
      at_origin := horig
      rPos_ge := by omega
      rPos_le := by omega
      at_rightEnd := hrend
      mid_ne := fun j hj1 hj2 => by
        by_cases hodd : ∃ u < xs.length, j = 2 * u + 3
        · rcases hodd with ⟨u, hu, rfl⟩; rw [hxs u hu]; simp
        · rw [hblank j hj1 (by omega) (fun u hu hEq => hodd ⟨u, hu, hEq⟩)]; simp
      after_blank := fun i hi0 => by
        set k := (i - origin).toNat
        rw [show i = origin + (k : ℤ) by omega]
        exact hblank k (by omega) (by omega) (fun u hu => by omega)
      decode_eq := fun z => by
        simp only [KTuringMachine.run_zero, KTuringMachine.tracePos_zero, sub_zero,
          KTuringMachine.initConfig_tape]
        by_cases hzPos : 1 ≤ z
        · set u := (z - 1).toNat
          have hfp : foldPos z = 2 * u + 3 := by
            unfold foldPos
            have h1 : z ≠ 0 := by omega
            have h2 : 0 < z := by omega
            simp only [h1, h2, ↓reduceIte]; omega
          rw [hfp]
          by_cases hu : u < xs.length
          · rw [hxs u hu, show z = (u : ℤ) + 1 by omega, M.inputTape_apply_pos xs hu]; rfl
          · rw [hblank (2 * u + 3) (by omega) (by omega) (fun j hj => by omega),
              M.inputTape_apply_gt xs (by omega)]; rfl
        · rw [M.inputTape_apply_le_zero xs (by omega)]
          have hNotOdd : ∀ j < xs.length, foldPos z ≠ 2 * j + 3 := fun j _ => by
            unfold foldPos; split_ifs <;> omega
          by_cases hEqR : foldPos z = 2 * xs.length + 4
          · rw [hEqR, hrend]; rfl
          · rw [hblank (foldPos z) (foldPos_pos z) hEqR hNotOdd]; rfl }
  obtain ⟨rFin, TFin, steps, hEv, hOut, hL, hA⟩ :=
    eval_exec_loop M origin xs y t hHalt hi hhiBound t 0 (zero_add t)
      (by rw [KTuringMachine.run_zero]; rfl) (2 * xs.length + 4) regs0 T T
      (fun r => by simp [regs0])
      (by rw [KTuringMachine.tracePos_zero]; simp only [zero_add, foldPos_one]; omega) hFT0
  rw [KTuringMachine.tracePos_zero] at hEv
  have hSide1 : FoldSide.ofInt ((0 : ℤ) + 1) = .pos := by simp [FoldSide.ofInt]
  have hfp1 : foldPos ((0 : ℤ) + 1) = 3 := rfl
  rw [hSide1, hfp1] at hEv
  refine ⟨rFin, TFin, steps + 4, ?_, hOut, hL, hA⟩
  refine KTMProg.runs_ofKTMFlow (KTMFlow.cleanRunsTo_iff.mpr ?_)
  refine .step (le_refl _) (by omega) hs0.1 ?_
  rw [hs0.2, KTMShift.delta_left]; dsimp only
  refine .step (by omega) (by omega) hs1.1 ?_
  rw [hs1.2, KTMShift.delta_stay, add_zero]; dsimp only
  refine .step (by omega) (by omega) hc2 ?_
  rw [KTMFlow.stepAbs_inr hcellTmp decide_eq_true_iff rfl]
  simp only [KTMFlow.writeKCell_eq, hTrest, KTMShift.delta_left,
    show origin + 1 + 1 = origin + 2 by omega]
  refine .step (by omega) (by omega) hs3.1 ?_
  rw [hs3.2, KTMShift.delta_left, show origin + 2 + 1 = origin + ((3 : ℕ) : ℤ) by omega]
  exact hEv

end FoldedSimulator

end Papers.arxiv_2502_12939
