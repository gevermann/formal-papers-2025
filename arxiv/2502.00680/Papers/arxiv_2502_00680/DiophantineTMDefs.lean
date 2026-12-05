module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.NumberTheory.Dioph
public import Papers.arxiv_2502_00680.DiophantineBits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diophantine Witness System for Multi-Tape Turing Machines

This module defines the Jones–Matiyasevich carry-free base-`2^B` Diophantine witness system
`tmDiophSet` for an arbitrary finite-state binary `Turing.MultiTapeTM k Bool State` and proves
that `tmDiophSet tm` is Diophantine (`dioph_tmDiophSet`).

## Main definitions

* `Papers.arxiv_2502_00680.TMWitness`: named existential witness variables for a `T`-step run.
* `Papers.arxiv_2502_00680.tmDiophSet`: Diophantine relation encoding valid halting transcripts.

## Main results

* `Papers.arxiv_2502_00680.dioph_tmDiophSet`: `tmDiophSet tm` is Diophantine.
-/

public section

namespace Papers.arxiv_2502_00680

open Dioph Turing Turing.MultiTapeTM
open scoped Dioph

/-- Named existential witness variables for a `T`-step halting run of a `k`-tape binary TM. -/
inductive TMWitness (k : ℕ) (State : Type)
  | lenL
  | stepsT
  | inHead
  | inHeadPrev
  | inHeadLast
  | inRead (s : Option Bool)
  | inMoveLMove
  | inMoveLClamp
  | inMoveS
  | inMoveRMove
  | inMoveRClamp
  | keyMask (q : State) (inp : Option Bool) (work : Fin k → Option Bool)
  | workHead (r : Fin k)
  | workHeadPrev (r : Fin k)
  | workHeadLast (r : Fin k)
  | workCell (r : Fin k) (b : Bool)
  | workCellPrev (r : Fin k) (b : Bool)
  | workCellLast (r : Fin k) (b : Bool)
  | workRead (r : Fin k) (s : Option Bool)
  | workWrite (r : Fin k) (s : Option Bool)
  | workMove (r : Fin k) (m : SignType)

/-- One step of `MultiTapeTM.runFrom` unfolds to `tm.step`. -/
theorem runFrom_succ {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {input : List Bool} (cfg : Turing.Cfg k Bool State input) (t : ℕ) :
    tm.runFrom cfg (t + 1) = tm.step (tm.runFrom cfg t) :=
  Function.iterate_succ_apply' tm.step t cfg

/-- Work-tape head positions and non-blank cells stay within `[-t, t]` at step `t`. -/
theorem workTape_bounds {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (w : List Bool) (t : ℕ) (r : Fin k) :
    ((tm.runFrom (tm.initCfg w) t).workTapePos r).natAbs ≤ t ∧
      ∀ z : ℤ, (tm.runFrom (tm.initCfg w) t).workTapes r z ≠ none → z.natAbs ≤ t := by
  induction t with
  | zero =>
    change ((tm.initCfg w).workTapePos r).natAbs ≤ 0 ∧
      ∀ z : ℤ, (tm.initCfg w).workTapes r z ≠ none → z.natAbs ≤ 0
    simp [MultiTapeNTM.initCfg]
  | succ t ih =>
    obtain ⟨hpos, hcell⟩ := ih
    rw [runFrom_succ]
    cases hst : (tm.runFrom (tm.initCfg w) t).state with
    | none =>
      rw [MultiTapeTM.step_of_halt hst]
      exact ⟨Nat.le_succ_of_le hpos, fun z hz => Nat.le_succ_of_le (hcell z hz)⟩
    | some q =>
      rw [MultiTapeTM.step_workTapePos_of_state hst r, MultiTapeTM.step_workTapes_of_state hst r]
      constructor
      · cases (((tm.tr q (tm.runFrom (tm.initCfg w) t).inputSymbol
            (tm.runFrom (tm.initCfg w) t).workTapeSymbols).workTapes r).2) <;>
          simp only [SignType.cast] <;> omega
      · intro z hz
        cases hw : ((tm.tr q (tm.runFrom (tm.initCfg w) t).inputSymbol
            (tm.runFrom (tm.initCfg w) t).workTapeSymbols).workTapes r).1 with
        | none =>
          simp only [hw] at hz
          exact Nat.le_succ_of_le (hcell z hz)
        | some s =>
          simp only [hw] at hz
          by_cases hzeq : z = (tm.runFrom (tm.initCfg w) t).workTapePos r
          · subst hzeq; exact Nat.le_succ_of_le hpos
          · rw [Function.update_of_ne hzeq] at hz
            exact Nat.le_succ_of_le (hcell z hz)

/-- The symbol left under work head `r` after executing a transition on key `(q, inp, work)`. -/
@[expose] noncomputable def writeSym {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (q : State) (inp : Option Bool) (work : Fin k → Option Bool) (r : Fin k) : Option Bool :=
  ((tm.tr q inp work).workTapes r).1.getD (work r)

/-- `writeSym` when the transition writes `none` (leaves cell unchanged). -/
theorem writeSym_of_none {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {q : State} {inp : Option Bool} {work : Fin k → Option Bool} {r : Fin k}
    (h : ((tm.tr q inp work).workTapes r).1 = none) :
    writeSym tm q inp work r = work r := by
  unfold writeSym; rw [h]; rfl

/-- `writeSym` when the transition writes `some s`. -/
theorem writeSym_of_some {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {q : State} {inp : Option Bool} {work : Fin k → Option Bool} {r : Fin k} {s : Option Bool}
    (h : ((tm.tr q inp work).workTapes r).1 = some s) :
    writeSym tm q inp work r = s := by
  unfold writeSym; rw [h]; rfl

/-- Carry-free base-`2^B` extraction for a 3-term weighted sum `a + 2 * b + 4 * c`. -/
theorem digitAt_linComb3 {B t a b c : ℕ}
    (ha : ∀ j ≤ t, 8 * digitAt B j a < 2 ^ B)
    (hb : ∀ j ≤ t, 8 * digitAt B j b < 2 ^ B)
    (hc : ∀ j ≤ t, 8 * digitAt B j c < 2 ^ B) :
    digitAt B t (a + 2 * b + 4 * c) = digitAt B t a + 2 * digitAt B t b + 4 * digitAt B t c := by
  have h2b : ∀ j ≤ t, digitAt B j (2 * b) = 2 * digitAt B j b := fun j hj => by
    rw [two_mul, two_mul]
    exact (mod_and_digitAt_add_of_noCarry (B := B) (X := b) (Y := b) fun i hi => by
      have := hb i (hi.trans hj); omega).2
  have h4c : ∀ j ≤ t, digitAt B j (4 * c) = 4 * digitAt B j c := fun j hj => by
    have h2c : ∀ i ≤ j, digitAt B i (c + c) = digitAt B i c + digitAt B i c := fun i hi =>
      (mod_and_digitAt_add_of_noCarry (B := B) (X := c) (Y := c) fun i' hi' => by
        have := hc i' ((hi'.trans hi).trans hj); omega).2
    rw [show 4 * c = (c + c) + (c + c) by ring,
      (mod_and_digitAt_add_of_noCarry (B := B) (X := c + c) (Y := c + c) fun i hi => by
        rw [h2c i hi]; have := hc i (hi.trans hj); omega).2, h2c j le_rfl]
    ring
  have hab : ∀ j ≤ t, digitAt B j a + digitAt B j (2 * b) < 2 ^ B := fun j hj => by
    rw [h2b j hj]; have := ha j hj; have := hb j hj; omega
  have habc : ∀ j ≤ t, digitAt B j (a + 2 * b) + digitAt B j (4 * c) < 2 ^ B := fun j hj => by
    rw [(mod_and_digitAt_add_of_noCarry fun i hi => hab i (hi.trans hj)).2, h2b j hj, h4c j hj]
    have := ha j hj; have := hb j hj; have := hc j hj; omega
  rw [(mod_and_digitAt_add_of_noCarry habc).2,
    (mod_and_digitAt_add_of_noCarry hab).2, h2b t le_rfl, h4c t le_rfl]

/-- Carry-free base-`2^B` extraction for `a + b + c`. -/
theorem digitAt_add3 {B t a b c : ℕ}
    (h : ∀ j ≤ t, digitAt B j a + digitAt B j b + digitAt B j c < 2 ^ B) :
    digitAt B t (a + b + c) = digitAt B t a + digitAt B t b + digitAt B t c := by
  have h1 : ∀ j ≤ t, digitAt B j a + digitAt B j b < 2 ^ B := fun j hj => by
    have := h j hj; omega
  have h2 : ∀ j ≤ t, digitAt B j (a + b) + digitAt B j c < 2 ^ B := fun j hj => by
    rw [(mod_and_digitAt_add_of_noCarry fun i hi => h1 i (hi.trans hj)).2]; exact h j hj
  rw [(mod_and_digitAt_add_of_noCarry h2).2, (mod_and_digitAt_add_of_noCarry h1).2]

/-- Carry-free base-`2^B` extraction for `a + b + c + d + e`. -/
theorem digitAt_add5 {B t a b c d e : ℕ}
    (h : ∀ j ≤ t, digitAt B j a + digitAt B j b + digitAt B j c +
      digitAt B j d + digitAt B j e < 2 ^ B) :
    digitAt B t (a + b + c + d + e) =
      digitAt B t a + digitAt B t b + digitAt B t c + digitAt B t d + digitAt B t e := by
  have h3 : ∀ j ≤ t, digitAt B j a + digitAt B j b + digitAt B j c < 2 ^ B := fun j hj => by
    have := h j hj; omega
  have h4 : ∀ j ≤ t, digitAt B j (a + b + c) + digitAt B j d < 2 ^ B := fun j hj => by
    rw [digitAt_add3 fun i hi => h3 i (hi.trans hj)]; have := h j hj; omega
  have h5 : ∀ j ≤ t, digitAt B j (a + b + c + d) + digitAt B j e < 2 ^ B := fun j hj => by
    rw [(mod_and_digitAt_add_of_noCarry fun i hi => h4 i (hi.trans hj)).2,
      digitAt_add3 fun i hi => h3 i (hi.trans hj)]
    exact h j hj
  rw [(mod_and_digitAt_add_of_noCarry h5).2, (mod_and_digitAt_add_of_noCarry h4).2,
    digitAt_add3 h3]

/-- The Diophantine constraint set encoding a valid `T`-step halting transcript of `tm`. -/
@[expose] noncomputable def tmDiophSet {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) : Set (Fin 1 ⊕ TMWitness k State → ℕ) :=
  let Key := State × Option Bool × (Fin k → Option Bool)
  let K : ℕ := Fintype.card Key
  let α := Fin 1 ⊕ TMWitness k State
  let N_fn : (α → ℕ) → ℕ := fun v => v (Sum.inl 0)
  let W_fn (idx : TMWitness k State) : (α → ℕ) → ℕ := fun v => v (Sum.inr idx)
  let L_fn := W_fn .lenL
  let T_fn := W_fn .stepsT
  let B_fn : (α → ℕ) → ℕ := fun v => 2 * T_fn v + L_fn v + K + 8
  let M_fn : (α → ℕ) → ℕ := fun v => 2 ^ B_fn v
  let S_fn : (α → ℕ) → ℕ := fun v => T_fn v + 3
  let Gprev_fn : (α → ℕ) → ℕ := fun v => (M_fn v ^ T_fn v - 1) / (M_fn v - 1)
  let G_fn : (α → ℕ) → ℕ := fun v => Gprev_fn v + M_fn v ^ T_fn v
  let Uprev_fn : (α → ℕ) → ℕ := fun v => M_fn v ^ T_fn v - 1
  let Ulast_fn : (α → ℕ) → ℕ := fun v => M_fn v ^ T_fn v * (M_fn v - 1)
  let Uhalf_fn : (α → ℕ) → ℕ := fun v => G_fn v * (2 ^ (B_fn v - 2) - 1)
  let inp1Blk_fn : (α → ℕ) → ℕ := fun v => 2 * (N_fn v - 2 ^ L_fn v)
  let inp0Blk_fn : (α → ℕ) → ℕ := fun v => 2 * (2 ^ L_fn v - 1) - inp1Blk_fn v
  let Inp1_fn : (α → ℕ) → ℕ := fun v => Gprev_fn v * inp1Blk_fn v
  let Inp0_fn : (α → ℕ) → ℕ := fun v => Gprev_fn v * inp0Blk_fn v
  let E_fn (κ : Key) : (α → ℕ) → ℕ := W_fn (.keyMask κ.1 κ.2.1 κ.2.2)
  let sumE (P : Key → Prop) : (α → ℕ) → ℕ :=
    fun v => ∑ κ ∈ @Finset.filter Key P (fun _ => Classical.propDecidable _) Finset.univ, E_fn κ v
  let R_basic : Set (α → ℕ) :=
    {v | (2 ^ L_fn v ≤ N_fn v ∧ N_fn v < 2 ^ (L_fn v + 1)) ∧ 1 ≤ T_fn v}
  let R_keys : Set (α → ℕ) :=
    {v | (∀ κ ∈ (Finset.univ : Finset Key), BitLe (E_fn κ v) (Gprev_fn v)) ∧
      ((∑ κ ∈ (Finset.univ : Finset Key), E_fn κ v) = Gprev_fn v ∧
       (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).state = none) v = M_fn v ^ (T_fn v - 1) ∧
        ∀ q ∈ (Finset.univ : Finset State),
          sumE (fun κ => κ.1 = q) v =
            (@ite ℕ (q = tm.q₀) (Classical.propDecidable _) 1 0) +
              M_fn v * sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).state = some q) v))}
  let R_inHead : Set (α → ℕ) :=
    {v | (W_fn .inHead v = W_fn .inHeadPrev v + W_fn .inHeadLast v ∧
        BitLe (W_fn .inHeadPrev v) (Uprev_fn v) ∧
        BitLe (W_fn .inHeadLast v) (Ulast_fn v) ∧
        BitLe (W_fn .inHead v) (Uhalf_fn v)) ∧
      ((W_fn .inHeadPrev v =
          W_fn (.inRead none) v + W_fn (.inRead (some false)) v + W_fn (.inRead (some true)) v ∧
        (∀ s ∈ (Finset.univ : Finset (Option Bool)),
          BitLe (W_fn (.inRead s) v) (W_fn .inHeadPrev v) ∧
          BitLe (W_fn (.inRead s) v)
            (sumE (fun κ => κ.2.1 = s) v * (M_fn v - 1))) ∧
        BitLe (W_fn (.inRead (some false)) v) (Inp0_fn v) ∧
        BitLe (W_fn (.inRead (some true)) v) (Inp1_fn v) ∧
        BitLe (W_fn (.inRead none) v) (Uprev_fn v - (Inp0_fn v + Inp1_fn v))) ∧
      (W_fn .inHeadPrev v =
          W_fn .inMoveLMove v + W_fn .inMoveLClamp v + W_fn .inMoveS v +
          W_fn .inMoveRMove v + W_fn .inMoveRClamp v ∧
        BitLe (W_fn .inMoveLMove v) (W_fn .inHeadPrev v) ∧
        BitLe (W_fn .inMoveLClamp v) (W_fn .inHeadPrev v) ∧
        BitLe (W_fn .inMoveS v) (W_fn .inHeadPrev v) ∧
        BitLe (W_fn .inMoveRMove v) (W_fn .inHeadPrev v) ∧
        BitLe (W_fn .inMoveRClamp v) (W_fn .inHeadPrev v) ∧
        BitLe (W_fn .inMoveLClamp v) (Gprev_fn v) ∧
        BitLe (W_fn .inMoveLMove v) (Uprev_fn v - Gprev_fn v) ∧
        BitLe (W_fn .inMoveRClamp v) (Gprev_fn v * 2 ^ (L_fn v + 1)) ∧
        BitLe (W_fn .inMoveRMove v) (Uprev_fn v - Gprev_fn v * 2 ^ (L_fn v + 1)) ∧
        BitLe (W_fn .inMoveLMove v)
          (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .neg) v * (M_fn v - 1)) ∧
        BitLe (W_fn .inMoveLClamp v)
          (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .neg) v * (M_fn v - 1)) ∧
        BitLe (W_fn .inMoveS v)
          (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .zero) v * (M_fn v - 1)) ∧
        BitLe (W_fn .inMoveRMove v)
          (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .pos) v * (M_fn v - 1)) ∧
        BitLe (W_fn .inMoveRClamp v)
          (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .pos) v * (M_fn v - 1)) ∧
        2 * W_fn .inHead v =
          4 + M_fn v * (W_fn .inMoveLMove v +
            2 * (W_fn .inMoveLClamp v + W_fn .inMoveS v + W_fn .inMoveRClamp v) +
            4 * W_fn .inMoveRMove v)))}
  let R_workTape (r : Fin k) : Set (α → ℕ) :=
    {v | (W_fn (.workHead r) v = W_fn (.workHeadPrev r) v + W_fn (.workHeadLast r) v ∧
        BitLe (W_fn (.workHeadPrev r) v) (Uprev_fn v) ∧
        BitLe (W_fn (.workHeadLast r) v) (Ulast_fn v) ∧
        BitLe (W_fn (.workHead r) v) (Uhalf_fn v)) ∧
      ((∀ b ∈ (Finset.univ : Finset Bool),
          W_fn (.workCell r b) v = W_fn (.workCellPrev r b) v + W_fn (.workCellLast r b) v ∧
          BitLe (W_fn (.workCellPrev r b) v) (Uprev_fn v) ∧
          BitLe (W_fn (.workCellLast r b) v) (Ulast_fn v)) ∧
        BitLe (W_fn (.workCellPrev r false) v) (Uprev_fn v - W_fn (.workCellPrev r true) v) ∧
        W_fn (.workHeadPrev r) v =
          W_fn (.workRead r none) v + W_fn (.workRead r (some false)) v +
            W_fn (.workRead r (some true)) v ∧
        (∀ s ∈ (Finset.univ : Finset (Option Bool)),
          BitLe (W_fn (.workRead r s) v) (W_fn (.workHeadPrev r) v) ∧
          BitLe (W_fn (.workRead r s) v)
            (sumE (fun κ => κ.2.2 r = s) v * (M_fn v - 1))) ∧
        BitLe (W_fn (.workRead r (some false)) v) (W_fn (.workCellPrev r false) v) ∧
        BitLe (W_fn (.workRead r (some true)) v) (W_fn (.workCellPrev r true) v) ∧
        BitLe (W_fn (.workRead r none) v)
          (Uprev_fn v - (W_fn (.workCellPrev r false) v + W_fn (.workCellPrev r true) v)) ∧
        W_fn (.workHeadPrev r) v =
          W_fn (.workWrite r none) v + W_fn (.workWrite r (some false)) v +
            W_fn (.workWrite r (some true)) v ∧
        (∀ s ∈ (Finset.univ : Finset (Option Bool)),
          BitLe (W_fn (.workWrite r s) v) (W_fn (.workHeadPrev r) v) ∧
          BitLe (W_fn (.workWrite r s) v)
            (sumE (fun κ => writeSym tm κ.1 κ.2.1 κ.2.2 r = s) v * (M_fn v - 1))) ∧
        W_fn (.workCell r false) v =
          M_fn v * (W_fn (.workCellPrev r false) v - W_fn (.workRead r (some false)) v +
            W_fn (.workWrite r (some false)) v) ∧
        W_fn (.workCell r true) v =
          M_fn v * (W_fn (.workCellPrev r true) v - W_fn (.workRead r (some true)) v +
            W_fn (.workWrite r (some true)) v) ∧
        W_fn (.workHeadPrev r) v =
          W_fn (.workMove r .neg) v + W_fn (.workMove r .zero) v + W_fn (.workMove r .pos) v ∧
        (∀ m ∈ (Finset.univ : Finset SignType),
          BitLe (W_fn (.workMove r m) v) (W_fn (.workHeadPrev r) v) ∧
          BitLe (W_fn (.workMove r m) v)
            (sumE (fun κ => ((tm.tr κ.1 κ.2.1 κ.2.2).workTapes r).2 = m) v * (M_fn v - 1))) ∧
        2 * W_fn (.workHead r) v =
          2 * 2 ^ S_fn v + M_fn v * (W_fn (.workMove r .neg) v +
            2 * W_fn (.workMove r .zero) v + 4 * W_fn (.workMove r .pos) v))}
  let R : Set (α → ℕ) :=
    R_basic ∩ (R_keys ∩ (R_inHead ∩ {v | ∀ r ∈ (Finset.univ : Finset (Fin k)), v ∈ R_workTape r}))
  R

/-- Membership characterization of `Sum.elim v₀ x ∈ tmDiophSet tm`. -/
theorem sum_elim_mem_tmDiophSet_iff {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (v₀ : Fin 1 → ℕ) (x : TMWitness k State → ℕ) :
    let Key := State × Option Bool × (Fin k → Option Bool)
    let K : ℕ := Fintype.card Key
    let N := v₀ 0
    let L := x .lenL
    let T := x .stepsT
    let B := 2 * T + L + K + 8
    let M := 2 ^ B
    let S := T + 3
    let Gprev := (M ^ T - 1) / (M - 1)
    let G := Gprev + M ^ T
    let Uprev := M ^ T - 1
    let Ulast := M ^ T * (M - 1)
    let Uhalf := G * (2 ^ (B - 2) - 1)
    let inp1Blk := 2 * (N - 2 ^ L)
    let inp0Blk := 2 * (2 ^ L - 1) - inp1Blk
    let Inp1 := Gprev * inp1Blk
    let Inp0 := Gprev * inp0Blk
    let E (κ : Key) : ℕ := x (.keyMask κ.1 κ.2.1 κ.2.2)
    let sumE (P : Key → Prop) : ℕ :=
      ∑ κ ∈ @Finset.filter Key P (fun _ => Classical.propDecidable _) Finset.univ, E κ
    Sum.elim v₀ x ∈ tmDiophSet tm ↔
      ((2 ^ L ≤ N ∧ N < 2 ^ (L + 1)) ∧ 1 ≤ T) ∧
      ((∀ κ ∈ (Finset.univ : Finset Key), BitLe (E κ) Gprev) ∧
       ((∑ κ ∈ (Finset.univ : Finset Key), E κ) = Gprev ∧
        (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).state = none) = M ^ (T - 1) ∧
         ∀ q ∈ (Finset.univ : Finset State),
           sumE (fun κ => κ.1 = q) =
             (@ite ℕ (q = tm.q₀) (Classical.propDecidable _) 1 0) +
               M * sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).state = some q)))) ∧
      ((x .inHead = x .inHeadPrev + x .inHeadLast ∧
        BitLe (x .inHeadPrev) Uprev ∧ BitLe (x .inHeadLast) Ulast ∧ BitLe (x .inHead) Uhalf) ∧
       ((x .inHeadPrev = x (.inRead none) + x (.inRead (some false)) + x (.inRead (some true)) ∧
         (∀ s ∈ (Finset.univ : Finset (Option Bool)),
           BitLe (x (.inRead s)) (x .inHeadPrev) ∧
           BitLe (x (.inRead s)) (sumE (fun κ => κ.2.1 = s) * (M - 1))) ∧
         BitLe (x (.inRead (some false))) Inp0 ∧
         BitLe (x (.inRead (some true))) Inp1 ∧
         BitLe (x (.inRead none)) (Uprev - (Inp0 + Inp1))) ∧
        (x .inHeadPrev = x .inMoveLMove + x .inMoveLClamp + x .inMoveS +
            x .inMoveRMove + x .inMoveRClamp ∧
         BitLe (x .inMoveLMove) (x .inHeadPrev) ∧
         BitLe (x .inMoveLClamp) (x .inHeadPrev) ∧
         BitLe (x .inMoveS) (x .inHeadPrev) ∧
         BitLe (x .inMoveRMove) (x .inHeadPrev) ∧
         BitLe (x .inMoveRClamp) (x .inHeadPrev) ∧
         BitLe (x .inMoveLClamp) Gprev ∧
         BitLe (x .inMoveLMove) (Uprev - Gprev) ∧
         BitLe (x .inMoveRClamp) (Gprev * 2 ^ (L + 1)) ∧
         BitLe (x .inMoveRMove) (Uprev - Gprev * 2 ^ (L + 1)) ∧
         BitLe (x .inMoveLMove)
           (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .neg) * (M - 1)) ∧
         BitLe (x .inMoveLClamp)
           (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .neg) * (M - 1)) ∧
         BitLe (x .inMoveS)
           (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .zero) * (M - 1)) ∧
         BitLe (x .inMoveRMove)
           (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .pos) * (M - 1)) ∧
         BitLe (x .inMoveRClamp)
           (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .pos) * (M - 1)) ∧
         2 * x .inHead = 4 + M * (x .inMoveLMove +
           2 * (x .inMoveLClamp + x .inMoveS + x .inMoveRClamp) + 4 * x .inMoveRMove)))) ∧
      (∀ r ∈ (Finset.univ : Finset (Fin k)),
        (x (.workHead r) = x (.workHeadPrev r) + x (.workHeadLast r) ∧
         BitLe (x (.workHeadPrev r)) Uprev ∧ BitLe (x (.workHeadLast r)) Ulast ∧
         BitLe (x (.workHead r)) Uhalf) ∧
        ((∀ b ∈ (Finset.univ : Finset Bool),
           x (.workCell r b) = x (.workCellPrev r b) + x (.workCellLast r b) ∧
           BitLe (x (.workCellPrev r b)) Uprev ∧ BitLe (x (.workCellLast r b)) Ulast) ∧
         BitLe (x (.workCellPrev r false)) (Uprev - x (.workCellPrev r true)) ∧
         x (.workHeadPrev r) =
           x (.workRead r none) + x (.workRead r (some false)) + x (.workRead r (some true)) ∧
         (∀ s ∈ (Finset.univ : Finset (Option Bool)),
           BitLe (x (.workRead r s)) (x (.workHeadPrev r)) ∧
           BitLe (x (.workRead r s)) (sumE (fun κ => κ.2.2 r = s) * (M - 1))) ∧
         BitLe (x (.workRead r (some false))) (x (.workCellPrev r false)) ∧
         BitLe (x (.workRead r (some true))) (x (.workCellPrev r true)) ∧
         BitLe (x (.workRead r none))
           (Uprev - (x (.workCellPrev r false) + x (.workCellPrev r true))) ∧
         x (.workHeadPrev r) =
           x (.workWrite r none) + x (.workWrite r (some false)) + x (.workWrite r (some true)) ∧
         (∀ s ∈ (Finset.univ : Finset (Option Bool)),
           BitLe (x (.workWrite r s)) (x (.workHeadPrev r)) ∧
           BitLe (x (.workWrite r s))
             (sumE (fun κ => writeSym tm κ.1 κ.2.1 κ.2.2 r = s) * (M - 1))) ∧
         x (.workCell r false) =
           M * (x (.workCellPrev r false) - x (.workRead r (some false)) +
             x (.workWrite r (some false))) ∧
         x (.workCell r true) =
           M * (x (.workCellPrev r true) - x (.workRead r (some true)) +
             x (.workWrite r (some true))) ∧
         x (.workHeadPrev r) =
           x (.workMove r .neg) + x (.workMove r .zero) + x (.workMove r .pos) ∧
         (∀ m ∈ (Finset.univ : Finset SignType),
           BitLe (x (.workMove r m)) (x (.workHeadPrev r)) ∧
           BitLe (x (.workMove r m))
             (sumE (fun κ => ((tm.tr κ.1 κ.2.1 κ.2.2).workTapes r).2 = m) * (M - 1))) ∧
         2 * x (.workHead r) =
           2 * 2 ^ S + M * (x (.workMove r .neg) +
             2 * x (.workMove r .zero) + 4 * x (.workMove r .pos)))) := by
  unfold tmDiophSet
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]

/-- The halting-transcript relation `tmDiophSet tm` is Diophantine. -/
theorem dioph_tmDiophSet {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) : Dioph (tmDiophSet tm) := by
  classical
  unfold tmDiophSet
  let Key := State × Option Bool × (Fin k → Option Bool)
  let K : ℕ := Fintype.card Key
  let α := Fin 1 ⊕ TMWitness k State
  let N_fn : (α → ℕ) → ℕ := fun v => v (Sum.inl 0)
  let W_fn (idx : TMWitness k State) : (α → ℕ) → ℕ := fun v => v (Sum.inr idx)
  let L_fn := W_fn .lenL
  let T_fn := W_fn .stepsT
  let B_fn : (α → ℕ) → ℕ := fun v => 2 * T_fn v + L_fn v + K + 8
  let M_fn : (α → ℕ) → ℕ := fun v => 2 ^ B_fn v
  let S_fn : (α → ℕ) → ℕ := fun v => T_fn v + 3
  let Gprev_fn : (α → ℕ) → ℕ := fun v => (M_fn v ^ T_fn v - 1) / (M_fn v - 1)
  let G_fn : (α → ℕ) → ℕ := fun v => Gprev_fn v + M_fn v ^ T_fn v
  let Uprev_fn : (α → ℕ) → ℕ := fun v => M_fn v ^ T_fn v - 1
  let Ulast_fn : (α → ℕ) → ℕ := fun v => M_fn v ^ T_fn v * (M_fn v - 1)
  let Uhalf_fn : (α → ℕ) → ℕ := fun v => G_fn v * (2 ^ (B_fn v - 2) - 1)
  let inp1Blk_fn : (α → ℕ) → ℕ := fun v => 2 * (N_fn v - 2 ^ L_fn v)
  let inp0Blk_fn : (α → ℕ) → ℕ := fun v => 2 * (2 ^ L_fn v - 1) - inp1Blk_fn v
  let Inp1_fn : (α → ℕ) → ℕ := fun v => Gprev_fn v * inp1Blk_fn v
  let Inp0_fn : (α → ℕ) → ℕ := fun v => Gprev_fn v * inp0Blk_fn v
  let E_fn (κ : Key) : (α → ℕ) → ℕ := W_fn (.keyMask κ.1 κ.2.1 κ.2.2)
  let sumE (P : Key → Prop) : (α → ℕ) → ℕ :=
    fun v => ∑ κ ∈ Finset.univ.filter P, E_fn κ v
  let R_basic : Set (α → ℕ) :=
    {v | (2 ^ L_fn v ≤ N_fn v ∧ N_fn v < 2 ^ (L_fn v + 1)) ∧ 1 ≤ T_fn v}
  let R_keys : Set (α → ℕ) :=
    {v | (∀ κ ∈ (Finset.univ : Finset Key), BitLe (E_fn κ v) (Gprev_fn v)) ∧
      ((∑ κ ∈ (Finset.univ : Finset Key), E_fn κ v) = Gprev_fn v ∧
       (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).state = none) v = M_fn v ^ (T_fn v - 1) ∧
        ∀ q ∈ (Finset.univ : Finset State),
          sumE (fun κ => κ.1 = q) v =
            (if q = tm.q₀ then 1 else 0) +
              M_fn v * sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).state = some q) v))}
  let R_inHead : Set (α → ℕ) :=
    {v | (W_fn .inHead v = W_fn .inHeadPrev v + W_fn .inHeadLast v ∧
        BitLe (W_fn .inHeadPrev v) (Uprev_fn v) ∧
        BitLe (W_fn .inHeadLast v) (Ulast_fn v) ∧
        BitLe (W_fn .inHead v) (Uhalf_fn v)) ∧
      ((W_fn .inHeadPrev v =
          W_fn (.inRead none) v + W_fn (.inRead (some false)) v + W_fn (.inRead (some true)) v ∧
        (∀ s ∈ (Finset.univ : Finset (Option Bool)),
          BitLe (W_fn (.inRead s) v) (W_fn .inHeadPrev v) ∧
          BitLe (W_fn (.inRead s) v)
            (sumE (fun κ => κ.2.1 = s) v * (M_fn v - 1))) ∧
        BitLe (W_fn (.inRead (some false)) v) (Inp0_fn v) ∧
        BitLe (W_fn (.inRead (some true)) v) (Inp1_fn v) ∧
        BitLe (W_fn (.inRead none) v) (Uprev_fn v - (Inp0_fn v + Inp1_fn v))) ∧
      (W_fn .inHeadPrev v =
          W_fn .inMoveLMove v + W_fn .inMoveLClamp v + W_fn .inMoveS v +
          W_fn .inMoveRMove v + W_fn .inMoveRClamp v ∧
        BitLe (W_fn .inMoveLMove v) (W_fn .inHeadPrev v) ∧
        BitLe (W_fn .inMoveLClamp v) (W_fn .inHeadPrev v) ∧
        BitLe (W_fn .inMoveS v) (W_fn .inHeadPrev v) ∧
        BitLe (W_fn .inMoveRMove v) (W_fn .inHeadPrev v) ∧
        BitLe (W_fn .inMoveRClamp v) (W_fn .inHeadPrev v) ∧
        BitLe (W_fn .inMoveLClamp v) (Gprev_fn v) ∧
        BitLe (W_fn .inMoveLMove v) (Uprev_fn v - Gprev_fn v) ∧
        BitLe (W_fn .inMoveRClamp v) (Gprev_fn v * 2 ^ (L_fn v + 1)) ∧
        BitLe (W_fn .inMoveRMove v) (Uprev_fn v - Gprev_fn v * 2 ^ (L_fn v + 1)) ∧
        BitLe (W_fn .inMoveLMove v)
          (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .neg) v * (M_fn v - 1)) ∧
        BitLe (W_fn .inMoveLClamp v)
          (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .neg) v * (M_fn v - 1)) ∧
        BitLe (W_fn .inMoveS v)
          (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .zero) v * (M_fn v - 1)) ∧
        BitLe (W_fn .inMoveRMove v)
          (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .pos) v * (M_fn v - 1)) ∧
        BitLe (W_fn .inMoveRClamp v)
          (sumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .pos) v * (M_fn v - 1)) ∧
        2 * W_fn .inHead v =
          4 + M_fn v * (W_fn .inMoveLMove v +
            2 * (W_fn .inMoveLClamp v + W_fn .inMoveS v + W_fn .inMoveRClamp v) +
            4 * W_fn .inMoveRMove v)))}
  let R_workTape (r : Fin k) : Set (α → ℕ) :=
    {v | (W_fn (.workHead r) v = W_fn (.workHeadPrev r) v + W_fn (.workHeadLast r) v ∧
        BitLe (W_fn (.workHeadPrev r) v) (Uprev_fn v) ∧
        BitLe (W_fn (.workHeadLast r) v) (Ulast_fn v) ∧
        BitLe (W_fn (.workHead r) v) (Uhalf_fn v)) ∧
      ((∀ b ∈ (Finset.univ : Finset Bool),
          W_fn (.workCell r b) v = W_fn (.workCellPrev r b) v + W_fn (.workCellLast r b) v ∧
          BitLe (W_fn (.workCellPrev r b) v) (Uprev_fn v) ∧
          BitLe (W_fn (.workCellLast r b) v) (Ulast_fn v)) ∧
        BitLe (W_fn (.workCellPrev r false) v) (Uprev_fn v - W_fn (.workCellPrev r true) v) ∧
        W_fn (.workHeadPrev r) v =
          W_fn (.workRead r none) v + W_fn (.workRead r (some false)) v +
            W_fn (.workRead r (some true)) v ∧
        (∀ s ∈ (Finset.univ : Finset (Option Bool)),
          BitLe (W_fn (.workRead r s) v) (W_fn (.workHeadPrev r) v) ∧
          BitLe (W_fn (.workRead r s) v)
            (sumE (fun κ => κ.2.2 r = s) v * (M_fn v - 1))) ∧
        BitLe (W_fn (.workRead r (some false)) v) (W_fn (.workCellPrev r false) v) ∧
        BitLe (W_fn (.workRead r (some true)) v) (W_fn (.workCellPrev r true) v) ∧
        BitLe (W_fn (.workRead r none) v)
          (Uprev_fn v - (W_fn (.workCellPrev r false) v + W_fn (.workCellPrev r true) v)) ∧
        W_fn (.workHeadPrev r) v =
          W_fn (.workWrite r none) v + W_fn (.workWrite r (some false)) v +
            W_fn (.workWrite r (some true)) v ∧
        (∀ s ∈ (Finset.univ : Finset (Option Bool)),
          BitLe (W_fn (.workWrite r s) v) (W_fn (.workHeadPrev r) v) ∧
          BitLe (W_fn (.workWrite r s) v)
            (sumE (fun κ => writeSym tm κ.1 κ.2.1 κ.2.2 r = s) v * (M_fn v - 1))) ∧
        W_fn (.workCell r false) v =
          M_fn v * (W_fn (.workCellPrev r false) v - W_fn (.workRead r (some false)) v +
            W_fn (.workWrite r (some false)) v) ∧
        W_fn (.workCell r true) v =
          M_fn v * (W_fn (.workCellPrev r true) v - W_fn (.workRead r (some true)) v +
            W_fn (.workWrite r (some true)) v) ∧
        W_fn (.workHeadPrev r) v =
          W_fn (.workMove r .neg) v + W_fn (.workMove r .zero) v + W_fn (.workMove r .pos) v ∧
        (∀ m ∈ (Finset.univ : Finset SignType),
          BitLe (W_fn (.workMove r m) v) (W_fn (.workHeadPrev r) v) ∧
          BitLe (W_fn (.workMove r m) v)
            (sumE (fun κ => ((tm.tr κ.1 κ.2.1 κ.2.2).workTapes r).2 = m) v * (M_fn v - 1))) ∧
        2 * W_fn (.workHead r) v =
          2 * 2 ^ S_fn v + M_fn v * (W_fn (.workMove r .neg) v +
            2 * W_fn (.workMove r .zero) v + 4 * W_fn (.workMove r .pos) v))}
  let R : Set (α → ℕ) :=
    R_basic ∩ (R_keys ∩ (R_inHead ∩ {v | ∀ r ∈ (Finset.univ : Finset (Fin k)), v ∈ R_workTape r}))
  have dN : DiophFn N_fn := Dioph.proj_dioph (Sum.inl 0)
  have dW (idx : TMWitness k State) : DiophFn (W_fn idx) := Dioph.proj_dioph (Sum.inr idx)
  have dL : DiophFn L_fn := dW .lenL
  have dT : DiophFn T_fn := dW .stepsT
  have dB : DiophFn B_fn := (((D.2 D* dT) D+ dL) D+ Dioph.const_dioph K) D+ D.8
  have dM : DiophFn M_fn := Dioph.pow_dioph (D.2) dB
  have dS : DiophFn S_fn := dT D+ D.3
  have dMT : DiophFn fun v => M_fn v ^ T_fn v := Dioph.pow_dioph dM dT
  have dGprev : DiophFn Gprev_fn := (dMT D- D.1) D/ (dM D- D.1)
  have dG : DiophFn G_fn := dGprev D+ dMT
  have dUprev : DiophFn Uprev_fn := dMT D- D.1
  have dUlast : DiophFn Ulast_fn := dMT D* (dM D- D.1)
  have dUhalf : DiophFn Uhalf_fn := dG D* (Dioph.pow_dioph (D.2) (dB D- D.2) D- D.1)
  have d2L : DiophFn fun v => 2 ^ L_fn v := Dioph.pow_dioph (D.2) dL
  have dinp1Blk : DiophFn inp1Blk_fn := D.2 D* (dN D- d2L)
  have dinp0Blk : DiophFn inp0Blk_fn := (D.2 D* (d2L D- D.1)) D- dinp1Blk
  have dInp1 : DiophFn Inp1_fn := dGprev D* dinp1Blk
  have dInp0 : DiophFn Inp0_fn := dGprev D* dinp0Blk
  have dE (κ : Key) : DiophFn (E_fn κ) := dW (.keyMask κ.1 κ.2.1 κ.2.2)
  have dSumE (P : Key → Prop) : DiophFn (sumE P) :=
    diophFn_finset_sum _ _ fun κ _ => dE κ
  -- Witness constraints, grouped cleanly into 4 Diophantine sets.
  have dR_basic : Dioph R_basic :=
    ((d2L D≤ dN) D∧ (dN D< Dioph.pow_dioph (D.2) (dL D+ D.1))) D∧ (D.1 D≤ dT)
  have dR_keys : Dioph R_keys :=
    (dioph_finset_forall Finset.univ _ fun κ _ => dioph_bitLe (dE κ) dGprev) D∧
      (((diophFn_finset_sum Finset.univ E_fn fun κ _ => dE κ) D= dGprev) D∧
        (((dSumE _) D= Dioph.pow_dioph dM (dT D- D.1)) D∧
          dioph_finset_forall Finset.univ _ fun q _ =>
            (dSumE _) D=
              (Dioph.const_dioph (if q = tm.q₀ then 1 else 0) D+ (dM D* dSumE _))))
  have dR_inHead : Dioph R_inHead := by
    have d2Lp1 : DiophFn fun v => 2 ^ (L_fn v + 1) := Dioph.pow_dioph (D.2) (dL D+ D.1)
    have d1 := ((dW .inHead D= (dW .inHeadPrev D+ dW .inHeadLast)) D∧
      (dioph_bitLe (dW .inHeadPrev) dUprev D∧
        (dioph_bitLe (dW .inHeadLast) dUlast D∧ dioph_bitLe (dW .inHead) dUhalf)))
    have d2 := ((dW .inHeadPrev D=
        ((dW (.inRead none) D+ dW (.inRead (some false))) D+ dW (.inRead (some true)))) D∧
      ((dioph_finset_forall Finset.univ
          (fun s =>
            {v | BitLe (W_fn (.inRead s) v) (W_fn .inHeadPrev v) ∧
              BitLe (W_fn (.inRead s) v) (sumE (fun κ => κ.2.1 = s) v * (M_fn v - 1))})
          fun s _ =>
            dioph_bitLe (dW (.inRead s)) (dW .inHeadPrev) D∧
            dioph_bitLe (dW (.inRead s)) (dSumE (fun κ => κ.2.1 = s) D* (dM D- D.1))) D∧
        (dioph_bitLe (dW (.inRead (some false))) dInp0 D∧
          (dioph_bitLe (dW (.inRead (some true))) dInp1 D∧
            dioph_bitLe (dW (.inRead none)) (dUprev D- (dInp0 D+ dInp1))))))
    have d3 := (dW .inHeadPrev D=
        ((((dW .inMoveLMove D+ dW .inMoveLClamp) D+ dW .inMoveS) D+ dW .inMoveRMove) D+
          dW .inMoveRClamp)) D∧
      dioph_bitLe (dW .inMoveLMove) (dW .inHeadPrev) D∧
      dioph_bitLe (dW .inMoveLClamp) (dW .inHeadPrev) D∧
      dioph_bitLe (dW .inMoveS) (dW .inHeadPrev) D∧
      dioph_bitLe (dW .inMoveRMove) (dW .inHeadPrev) D∧
      dioph_bitLe (dW .inMoveRClamp) (dW .inHeadPrev) D∧
      dioph_bitLe (dW .inMoveLClamp) dGprev D∧
      dioph_bitLe (dW .inMoveLMove) (dUprev D- dGprev) D∧
      dioph_bitLe (dW .inMoveRClamp) (dGprev D* d2Lp1) D∧
      dioph_bitLe (dW .inMoveRMove) (dUprev D- (dGprev D* d2Lp1)) D∧
      dioph_bitLe (dW .inMoveLMove)
        (dSumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .neg) D* (dM D- D.1)) D∧
      dioph_bitLe (dW .inMoveLClamp)
        (dSumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .neg) D* (dM D- D.1)) D∧
      dioph_bitLe (dW .inMoveS)
        (dSumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .zero) D* (dM D- D.1)) D∧
      dioph_bitLe (dW .inMoveRMove)
        (dSumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .pos) D* (dM D- D.1)) D∧
      dioph_bitLe (dW .inMoveRClamp)
        (dSumE (fun κ => (tm.tr κ.1 κ.2.1 κ.2.2).inputTape = .pos) D* (dM D- D.1)) D∧
      ((D.2 D* dW .inHead) D=
        (D.4 D+ (dM D* ((dW .inMoveLMove D+
          (D.2 D* ((dW .inMoveLClamp D+ dW .inMoveS) D+ dW .inMoveRClamp))) D+
          (D.4 D* dW .inMoveRMove)))))
    exact d1 D∧ (d2 D∧ d3)
  have dR_work : Dioph {v | ∀ r ∈ (Finset.univ : Finset (Fin k)), v ∈ R_workTape r} := by
    refine dioph_finset_forall Finset.univ R_workTape fun r _ => ?_
    have d1 := ((dW (.workHead r) D= (dW (.workHeadPrev r) D+ dW (.workHeadLast r))) D∧
      (dioph_bitLe (dW (.workHeadPrev r)) dUprev D∧
        (dioph_bitLe (dW (.workHeadLast r)) dUlast D∧ dioph_bitLe (dW (.workHead r)) dUhalf)))
    have d2 :=
      (dioph_finset_forall Finset.univ
        (fun b =>
          {v | W_fn (.workCell r b) v = W_fn (.workCellPrev r b) v + W_fn (.workCellLast r b) v ∧
            BitLe (W_fn (.workCellPrev r b) v) (Uprev_fn v) ∧
            BitLe (W_fn (.workCellLast r b) v) (Ulast_fn v)})
        fun b _ =>
          (dW (.workCell r b) D= (dW (.workCellPrev r b) D+ dW (.workCellLast r b))) D∧
          dioph_bitLe (dW (.workCellPrev r b)) dUprev D∧
          dioph_bitLe (dW (.workCellLast r b)) dUlast) D∧
      dioph_bitLe (dW (.workCellPrev r false)) (dUprev D- dW (.workCellPrev r true)) D∧
      (dW (.workHeadPrev r) D=
        ((dW (.workRead r none) D+ dW (.workRead r (some false))) D+
          dW (.workRead r (some true)))) D∧
      (dioph_finset_forall Finset.univ
        (fun s =>
          {v | BitLe (W_fn (.workRead r s) v) (W_fn (.workHeadPrev r) v) ∧
            BitLe (W_fn (.workRead r s) v) (sumE (fun κ => κ.2.2 r = s) v * (M_fn v - 1))})
        fun s _ =>
          dioph_bitLe (dW (.workRead r s)) (dW (.workHeadPrev r)) D∧
          dioph_bitLe (dW (.workRead r s)) (dSumE (fun κ => κ.2.2 r = s) D* (dM D- D.1))) D∧
      dioph_bitLe (dW (.workRead r (some false))) (dW (.workCellPrev r false)) D∧
      dioph_bitLe (dW (.workRead r (some true))) (dW (.workCellPrev r true)) D∧
      dioph_bitLe (dW (.workRead r none))
        (dUprev D- (dW (.workCellPrev r false) D+ dW (.workCellPrev r true))) D∧
      (dW (.workHeadPrev r) D=
        ((dW (.workWrite r none) D+ dW (.workWrite r (some false))) D+
          dW (.workWrite r (some true)))) D∧
      (dioph_finset_forall Finset.univ
        (fun s =>
          {v | BitLe (W_fn (.workWrite r s) v) (W_fn (.workHeadPrev r) v) ∧
            BitLe (W_fn (.workWrite r s) v)
              (sumE (fun κ => writeSym tm κ.1 κ.2.1 κ.2.2 r = s) v * (M_fn v - 1))})
        fun s _ =>
          dioph_bitLe (dW (.workWrite r s)) (dW (.workHeadPrev r)) D∧
          dioph_bitLe (dW (.workWrite r s))
            (dSumE (fun κ => writeSym tm κ.1 κ.2.1 κ.2.2 r = s) D* (dM D- D.1))) D∧
      (dW (.workCell r false) D=
        (dM D* ((dW (.workCellPrev r false) D- dW (.workRead r (some false))) D+
          dW (.workWrite r (some false))))) D∧
      (dW (.workCell r true) D=
        (dM D* ((dW (.workCellPrev r true) D- dW (.workRead r (some true))) D+
          dW (.workWrite r (some true))))) D∧
      (dW (.workHeadPrev r) D=
        ((dW (.workMove r .neg) D+ dW (.workMove r .zero)) D+ dW (.workMove r .pos))) D∧
      (dioph_finset_forall Finset.univ
        (fun m =>
          {v | BitLe (W_fn (.workMove r m) v) (W_fn (.workHeadPrev r) v) ∧
            BitLe (W_fn (.workMove r m) v)
              (sumE (fun κ => ((tm.tr κ.1 κ.2.1 κ.2.2).workTapes r).2 = m) v * (M_fn v - 1))})
        fun m _ =>
          dioph_bitLe (dW (.workMove r m)) (dW (.workHeadPrev r)) D∧
          dioph_bitLe (dW (.workMove r m))
            (dSumE (fun κ => ((tm.tr κ.1 κ.2.1 κ.2.2).workTapes r).2 = m) D* (dM D- D.1))) D∧
      ((D.2 D* dW (.workHead r)) D=
        ((D.2 D* Dioph.pow_dioph (D.2) dS) D+
          (dM D* ((dW (.workMove r .neg) D+ (D.2 D* dW (.workMove r .zero))) D+
            (D.4 D* dW (.workMove r .pos))))))
    exact d1 D∧ d2
  have dR : Dioph R := dR_basic D∧ (dR_keys D∧ (dR_inHead D∧ dR_work))
  exact dR

end Papers.arxiv_2502_00680
