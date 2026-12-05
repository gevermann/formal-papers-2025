module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.Dlogtime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Framed-Prefix Scanner Mini-Machine for Bridge A

Implements `scanPrefixTM`, scanning the framed prefix `frame (encA a)` from a direct-connection
query word `dclWord encA a n` in `O(ell w.length)` random-access steps via an amortized binary
counter bounded by a unary cap `(2 * B + 2) * (ell w.length + 1)`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Turing Turing.MultiTapeTM

/-! ### Fixed Tape Indices for Bridge A (`kP + 6` Tapes) -/

/-- Tape `0` (binary index tape) for Bridge A. -/
@[expose] def baT0 (kP : ℕ) : Fin (kP + 6) := ⟨0, by omega⟩
/-- Tape `1` (binary input length `N`) for Bridge A. -/
@[expose] def baT1 (kP : ℕ) : Fin (kP + 6) := ⟨1, by omega⟩
/-- Tape `2` (reconstructed input tape) for Bridge A. -/
@[expose] def baT2 (kP : ℕ) : Fin (kP + 6) := ⟨2, by omega⟩
/-- Tape `3` (prefix-scan unary cap) for Bridge A. -/
@[expose] def baT3 (kP : ℕ) : Fin (kP + 6) := ⟨3, by omega⟩
/-- Tape `4` (binary subtraction buffer) for Bridge A. -/
@[expose] def baT4 (kP : ℕ) : Fin (kP + 6) := ⟨4, by omega⟩
/-- Tape `5` (simulation step budget) for Bridge A. -/
@[expose] def baT5 (kP : ℕ) : Fin (kP + 6) := ⟨5, by omega⟩
/-- Work tape `6 + j` simulating tape `j` of the multi-tape TM. -/
@[expose] def baWork {kP : ℕ} (j : Fin kP) : Fin (kP + 6) := ⟨6 + j.val, by omega⟩

@[simp] theorem baT0_val (kP : ℕ) : (baT0 kP).val = 0 := rfl
@[simp] theorem baT1_val (kP : ℕ) : (baT1 kP).val = 1 := rfl
@[simp] theorem baT2_val (kP : ℕ) : (baT2 kP).val = 2 := rfl
@[simp] theorem baT3_val (kP : ℕ) : (baT3 kP).val = 3 := rfl
@[simp] theorem baT4_val (kP : ℕ) : (baT4 kP).val = 4 := rfl
@[simp] theorem baT5_val (kP : ℕ) : (baT5 kP).val = 5 := rfl
@[simp] theorem baWork_val {kP : ℕ} (j : Fin kP) : (baWork j).val = 6 + j.val := rfl
theorem baT0_eq_zero (kP : ℕ) : baT0 kP = 0 := rfl

@[simp] theorem singleOp_fst_none {k : ℕ} (r i : Fin (k + 1)) (d : SignType) :
    (singleOp r (none, d) i).1 = none := by
  by_cases h : i = r <;> simp [singleOp_eq_update, h]

@[simp] theorem twoOps_fst_none {k : ℕ} (r₁ r₂ i : Fin (k + 1)) (d₁ d₂ : SignType) :
    (twoOps r₁ (none, d₁) r₂ (none, d₂) i).1 = none := by
  by_cases h₂ : i = r₂
  · subst h₂; simp [twoOps_eq_update]
  · by_cases h₁ : i = r₁
    · subst h₁; simp [twoOps_eq_update, singleOp_eq_update, h₂]
    · simp [twoOps_eq_update, singleOp_eq_update, h₁, h₂]

/-! ### Mini-Machine 2: Framed-Prefix Scanner with Amortized Counter & Unary Cap -/

/-- Control states for scanning the framed prefix `frame (encA a)` under a unary cap
`(2 * B + 2) * (ell N + 1)`. -/
inductive ScanPrefixState (B : ℕ)
  | capLoop
  | capWrite (r : Fin (2 * B + 2))
  | capLast (r : Fin (2 * B + 2))
  | capRew1
  | capRew3
  | scanTag
  | scanBit
  | inc0 (ret : Fin 3)
  | rew0 (ret : Fin 3)
  deriving DecidableEq

instance instFiniteScanPrefixState (B : ℕ) : Finite (ScanPrefixState B) :=
  Finite.of_equiv (Fin 5 ⊕ Fin (2 * B + 2) ⊕ Fin (2 * B + 2) ⊕ Fin 3 ⊕ Fin 3)
    { toFun := fun x => match x with
        | .inl i => match i.val with
          | 0 => .capLoop | 1 => .capRew1 | 2 => .capRew3 | 3 => .scanTag | _ => .scanBit
        | .inr (.inl r) => .capWrite r
        | .inr (.inr (.inl r)) => .capLast r
        | .inr (.inr (.inr (.inl r))) => .inc0 r
        | .inr (.inr (.inr (.inr r))) => .rew0 r
      invFun := fun s => match s with
        | .capLoop => .inl ⟨0, by decide⟩ | .capRew1 => .inl ⟨1, by decide⟩
        | .capRew3 => .inl ⟨2, by decide⟩ | .scanTag => .inl ⟨3, by decide⟩
        | .scanBit => .inl ⟨4, by decide⟩
        | .capWrite r => .inr (.inl r)
        | .capLast r => .inr (.inr (.inl r))
        | .inc0 r => .inr (.inr (.inr (.inl r)))
        | .rew0 r => .inr (.inr (.inr (.inr r)))
      left_inv := fun x => by
        rcases x with i | r | r | r | r
        · fin_cases i <;> rfl
        all_goals rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Random-access TM scanning the framed prefix under a unary cap. -/
@[expose] def scanPrefixTM (kP B : ℕ) : RandomAccessTM (kP + 5) (ScanPrefixState B) where
  q₀ := .capLoop
  tr q inp ws :=
    let t0 := baT0 kP; let t1 := baT1 kP; let t2 := baT2 kP; let t3 := baT3 kP
    let stay : Fin (kP + 6) → Option (Option Bool) × SignType := fun _ => (none, 0)
    match q with
    | .capLoop =>
      match ws t1 with
      | some _ => ⟨some (.capWrite ⟨0, by omega⟩), false, singleOp t1 (none, 1)⟩
      | none => ⟨some (.capLast ⟨0, by omega⟩), false, singleOp t1 (none, -1)⟩
    | .capWrite r =>
      if h : r.val + 1 < 2 * B + 2 then
        ⟨some (.capWrite ⟨r.val + 1, h⟩), false, singleOp t3 (some (some true), 1)⟩
      else
        ⟨some .capLoop, false, singleOp t3 (some (some true), 1)⟩
    | .capLast r =>
      if h : r.val + 1 < 2 * B + 2 then
        ⟨some (.capLast ⟨r.val + 1, h⟩), false, singleOp t3 (some (some true), 1)⟩
      else
        ⟨some .capRew1, false, singleOp t3 (some (some true), 1)⟩
    | .capRew1 =>
      match ws t1 with
      | some _ => ⟨some .capRew1, false, singleOp t1 (none, -1)⟩
      | none => ⟨some .capRew3, false, twoOps t1 (none, 1) t3 (none, -1)⟩
    | .capRew3 =>
      match ws t3 with
      | some _ => ⟨some .capRew3, false, singleOp t3 (none, -1)⟩
      | none => ⟨some .scanTag, false, singleOp t3 (none, 1)⟩
    | .scanTag =>
      match ws t3 with
      | none => ⟨none, false, stay⟩
      | some _ =>
        match inp with
        | none => ⟨none, false, stay⟩
        | some true =>
          ⟨some (.inc0 0), false, twoOps t2 (some (some true), 1) t3 (none, 1)⟩
        | some false =>
          ⟨some (.inc0 2), false, twoOps t2 (some (some false), 1) t3 (none, 1)⟩
    | .scanBit =>
      match ws t3 with
      | none => ⟨none, false, stay⟩
      | some _ =>
        match inp with
        | none => ⟨none, false, stay⟩
        | some b =>
          ⟨some (.inc0 1), false, twoOps t2 (some (some b), 1) t3 (none, 1)⟩
    | .inc0 ret =>
      match ws t0 with
      | some true => ⟨some (.inc0 ret), false, singleOp t0 (some (some false), 1)⟩
      | _ => ⟨some (.rew0 ret), false, singleOp t0 (some (some true), -1)⟩
    | .rew0 ret =>
      match ws t0 with
      | some _ => ⟨some (.rew0 ret), false, singleOp t0 (none, -1)⟩
      | none =>
        match ret.val with
        | 0 => ⟨some .scanBit, false, singleOp t0 (none, 1)⟩
        | 1 => ⟨some .scanTag, false, singleOp t0 (none, 1)⟩
        | _ => ⟨none, true, singleOp t0 (none, 1)⟩

private lemma scanPrefix_capWrite_run (kP B : ℕ) (w : List Bool) (m : ℕ)
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht3 : tapes (baT3 kP) = raListTape (List.replicate m true))
    (hh3 : heads (baT3 kP) = (m : ℤ)) (isLast : Bool) :
    let q0 : ScanPrefixState B :=
      if isLast then .capLast ⟨0, by omega⟩ else .capWrite ⟨0, by omega⟩
    let qEnd : ScanPrefixState B := if isLast then .capRew1 else .capLoop
    (scanPrefixTM kP B).runFrom w ⟨some q0, false, tapes, heads⟩ (2 * B + 2) =
      ⟨some qEnd, false,
        Function.update tapes (baT3 kP) (raListTape (List.replicate (m + (2 * B + 2)) true)),
        Function.update heads (baT3 kP) ((m + (2 * B + 2) : ℕ) : ℤ)⟩ := by
  have hgen : ∀ d (hd : d ≤ 2 * B + 2),
      let r : ℕ := 2 * B + 2 - d
      ∀ (hr : r < 2 * B + 2), d > 0 →
      (scanPrefixTM kP B).runFrom w
        ⟨some (if isLast then .capLast ⟨r, hr⟩ else .capWrite ⟨r, hr⟩), false,
          Function.update tapes (baT3 kP) (raListTape (List.replicate (m + r) true)),
          Function.update heads (baT3 kP) ((m + r : ℕ) : ℤ)⟩ d =
        ⟨some (if isLast then .capRew1 else .capLoop), false,
          Function.update tapes (baT3 kP) (raListTape (List.replicate (m + (2 * B + 2)) true)),
          Function.update heads (baT3 kP) ((m + (2 * B + 2) : ℕ) : ℤ)⟩ := by
    intro d
    induction d with
    | zero => intro _ _ _ _; omega
    | succ d ih =>
      intro hd r hr _
      have hrep : List.replicate (m + r) true ++ [true] = List.replicate (m + (r + 1)) true := by
        rw [show m + (r + 1) = (m + r) + 1 by omega, List.replicate_succ']
      cases d with
      | zero =>
        have hnot : ¬(r + 1 < 2 * B + 2) := by dsimp [r]; omega
        have hst : (scanPrefixTM kP B).step w
            ⟨some (if isLast then .capLast ⟨r, hr⟩ else .capWrite ⟨r, hr⟩), false,
              Function.update tapes (baT3 kP) (raListTape (List.replicate (m + r) true)),
              Function.update heads (baT3 kP) ((m + r : ℕ) : ℤ)⟩ =
            ⟨some (if isLast then .capRew1 else .capLoop), false,
              Function.update tapes (baT3 kP) (raListTape (List.replicate (m + (2 * B + 2)) true)),
              Function.update heads (baT3 kP) ((m + (2 * B + 2) : ℕ) : ℤ)⟩ := by
          cases isLast <;>
            (refine raStep_eq (act := ⟨some _, false, singleOp (baT3 kP) (some (some true), 1)⟩)
              (by simp only [scanPrefixTM, Bool.false_eq_true, ↓reduceIte, dite_eq_right hnot]) rfl
              rfl (fun i => ?_) (fun i => ?_)
             · by_cases hi : i = baT3 kP
               · subst hi
                 simp only [singleOp_eq_update, Function.update_self]
                 have hlen : (List.replicate (m + r) true).length = m + r := List.length_replicate
                 conv_lhs => arg 2; rw [← hlen]
                 rw [raListTape_append, hrep, show r + 1 = 2 * B + 2 by dsimp [r]]
               · simp [singleOp_eq_update, hi]
             · by_cases hi : i = baT3 kP
               · subst hi; simp [singleOp_eq_update]; omega
               · simp [singleOp_eq_update, hi])
        simpa [raRunFrom_one] using hst
      | succ d =>
        have hlt : r + 1 < 2 * B + 2 := by dsimp [r]; omega
        have hst : (scanPrefixTM kP B).step w
            ⟨some (if isLast then .capLast ⟨r, hr⟩ else .capWrite ⟨r, hr⟩), false,
              Function.update tapes (baT3 kP) (raListTape (List.replicate (m + r) true)),
              Function.update heads (baT3 kP) ((m + r : ℕ) : ℤ)⟩ =
            ⟨some (if isLast then .capLast ⟨r + 1, hlt⟩ else .capWrite ⟨r + 1, hlt⟩), false,
              Function.update tapes (baT3 kP) (raListTape (List.replicate (m + (r + 1)) true)),
              Function.update heads (baT3 kP) ((m + (r + 1) : ℕ) : ℤ)⟩ := by
          cases isLast <;>
            (refine raStep_eq (act := ⟨some _, false, singleOp (baT3 kP) (some (some true), 1)⟩)
              (by simp only [scanPrefixTM, Bool.false_eq_true, ↓reduceIte, dite_eq_left hlt]) rfl
              rfl (fun i => ?_) (fun i => ?_)
             · by_cases hi : i = baT3 kP
               · subst hi
                 simp only [singleOp_eq_update, Function.update_self]
                 have hlen : (List.replicate (m + r) true).length = m + r := List.length_replicate
                 conv_lhs => arg 2; rw [← hlen]
                 rw [raListTape_append, hrep]
               · simp [singleOp_eq_update, hi]
             · by_cases hi : i = baT3 kP
               · subst hi; simp [singleOp_eq_update]; omega
               · simp [singleOp_eq_update, hi])
        rw [show d + 1 + 1 = 1 + (d + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one, hst]
        have hcall := ih (by omega) (by omega) (by omega)
        simpa [show 2 * B + 2 - (d + 1) = r + 1 by dsimp [r]; omega] using hcall
  have h0 := hgen (2 * B + 2) le_rfl (by omega) (by omega)
  simp only [Nat.sub_self, add_zero] at h0
  rw [← ht3, Function.update_eq_self, ← hh3, Function.update_eq_self] at h0
  exact h0

private lemma scanPrefix_rew0 (kP B : ℕ) (w : List Bool) (ret : Fin 3) (l : List Bool)
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht0 : tapes (baT0 kP) = raListTape l) (pos : ℕ) (hpos : pos ≤ l.length) :
    (scanPrefixTM kP B).runFrom w
      ⟨some (.rew0 ret), false, tapes, Function.update heads (baT0 kP) ((pos : ℤ) - 1)⟩
      (pos + 1) =
      ⟨match ret.val with | 0 => some .scanBit | 1 => some .scanTag | _ => none,
        decide (ret.val ≠ 0 ∧ ret.val ≠ 1),
        tapes, Function.update heads (baT0 kP) 0⟩ := by
  induction pos with
  | zero =>
    have hws : tapes (baT0 kP) (-1) = none := by rw [ht0]; exact raListTape_neg l (by omega)
    have hst : (scanPrefixTM kP B).step w
        ⟨some (.rew0 ret), false, tapes, Function.update heads (baT0 kP) (-1)⟩ =
        ⟨match ret.val with | 0 => some .scanBit | 1 => some .scanTag | _ => none,
          decide (ret.val ≠ 0 ∧ ret.val ≠ 1),
          tapes, Function.update heads (baT0 kP) 0⟩ := by
      fin_cases ret
      · exact raStep_eq (act := ⟨some .scanBit, false, singleOp (baT0 kP) (none, 1)⟩)
          (by simp [scanPrefixTM, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases hi : i = baT0 kP <;> simp [singleOp_eq_update, hi])
      · exact raStep_eq (act := ⟨some .scanTag, false, singleOp (baT0 kP) (none, 1)⟩)
          (by simp [scanPrefixTM, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases hi : i = baT0 kP <;> simp [singleOp_eq_update, hi])
      · exact raStep_eq (act := ⟨none, true, singleOp (baT0 kP) (none, 1)⟩)
          (by simp [scanPrefixTM, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases hi : i = baT0 kP <;> simp [singleOp_eq_update, hi])
    simpa [raRunFrom_one] using hst
  | succ pos ih =>
    have hlt : pos < l.length := by omega
    have hws : tapes (baT0 kP) (pos : ℤ) = some l[pos] := by
      rw [ht0]; exact raListTape_of_lt l hlt
    have hst : (scanPrefixTM kP B).step w
        ⟨some (.rew0 ret), false, tapes,
          Function.update heads (baT0 kP) (((pos + 1 : ℕ) : ℤ) - 1)⟩ =
        ⟨some (.rew0 ret), false, tapes,
          Function.update heads (baT0 kP) ((pos : ℤ) - 1)⟩ := by
      exact raStep_eq (act := ⟨some (.rew0 ret), false, singleOp (baT0 kP) (none, -1)⟩)
        (by simp [scanPrefixTM, hws]) rfl rfl (fun _ => by simp)
        (fun i => by by_cases hi : i = baT0 kP <;> simp [singleOp_eq_update, hi]; omega)
    rw [show pos + 1 + 1 = 1 + (pos + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one, hst]
    exact ih (by omega)

private lemma scanPrefix_inc0 (kP B : ℕ) (w : List Bool) (ret : Fin 3) (c : ℕ)
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht0 : tapes (baT0 kP) = raListTape c.bits) (hh0 : heads (baT0 kP) = 0) :
    (scanPrefixTM kP B).runFrom w ⟨some (.inc0 ret), false, tapes, heads⟩
      (2 * trailingOnes c + 2) =
      ⟨match ret.val with | 0 => some .scanBit | 1 => some .scanTag | _ => none,
        decide (ret.val ≠ 0 ∧ ret.val ≠ 1),
        Function.update tapes (baT0 kP) (raListTape (c + 1).bits), heads⟩ := by
  have hgen : ∀ (k : ℕ) (pre suf : List Bool),
      (suf.takeWhile id).length = k →
      let l := pre ++ suf
      let l' := pre ++ List.replicate k false ++ NatSucc.incr true (suf.drop k)
      (scanPrefixTM kP B).runFrom w
        ⟨some (.inc0 ret), false,
          Function.update tapes (baT0 kP) (raListTape l),
          Function.update heads (baT0 kP) (pre.length : ℤ)⟩
        (k + 1 + (pre.length + k + 1)) =
        ⟨match ret.val with | 0 => some .scanBit | 1 => some .scanTag | _ => none,
          decide (ret.val ≠ 0 ∧ ret.val ≠ 1),
          Function.update tapes (baT0 kP) (raListTape l'), heads⟩ := by
    intro k
    induction k with
    | zero =>
      intro pre suf hz
      cases suf with
      | nil =>
        have hl' : pre ++ List.replicate 0 false ++ NatSucc.incr true ([] : List Bool) =
            pre ++ [true] := by simp [NatSucc.incr]
        have hws : raListTape pre (pre.length : ℤ) = none := raListTape_of_ge pre le_rfl
        have hst : (scanPrefixTM kP B).step w
            ⟨some (.inc0 ret), false,
              Function.update tapes (baT0 kP) (raListTape (pre ++ [])),
              Function.update heads (baT0 kP) (pre.length : ℤ)⟩ =
            ⟨some (.rew0 ret), false,
              Function.update tapes (baT0 kP) (raListTape (pre ++ [true])),
              Function.update heads (baT0 kP) ((pre.length : ℤ) - 1)⟩ := by
          exact raStep_eq (act :=
            ⟨some (.rew0 ret), false, singleOp (baT0 kP) (some (some true), -1)⟩)
            (by simp [scanPrefixTM, hws]) rfl rfl
            (fun i => by
              by_cases hi : i = baT0 kP
              · subst hi; simp only [singleOp_eq_update, Function.update_self, List.append_nil]
                exact raListTape_append pre true
              · simp [singleOp_eq_update, hi])
            (fun i => by by_cases hi : i = baT0 kP <;> simp [singleOp_eq_update, hi]; omega)
        dsimp only
        rw [List.drop_zero, hl', show 0 + 1 + (pre.length + 0 + 1) = 1 + (pre.length + 1) by omega,
          RandomAccessTM.runFrom_add, raRunFrom_one, hst]
        have hrew := scanPrefix_rew0 kP B w ret (pre ++ [true])
          (Function.update tapes (baT0 kP) (raListTape (pre ++ [true]))) heads
          (Function.update_self _ _ _) pre.length (by simp)
        simpa [← hh0, Function.update_eq_self] using hrew
      | cons b bs =>
        have hb : b = false := by
          cases b
          · rfl
          · simp [List.takeWhile] at hz
        subst hb
        have hl' : pre ++ List.replicate 0 false ++ NatSucc.incr true (false :: bs) =
            (pre ++ false :: bs).set pre.length true := by simp [NatSucc.incr]
        have hlt : pre.length < (pre ++ false :: bs).length := by simp
        have hws : raListTape (pre ++ false :: bs) (pre.length : ℤ) = some false := by
          simpa using raListTape_of_lt (pre ++ false :: bs) hlt
        have hst : (scanPrefixTM kP B).step w
            ⟨some (.inc0 ret), false,
              Function.update tapes (baT0 kP) (raListTape (pre ++ false :: bs)),
              Function.update heads (baT0 kP) (pre.length : ℤ)⟩ =
            ⟨some (.rew0 ret), false,
              Function.update tapes (baT0 kP)
                (raListTape ((pre ++ false :: bs).set pre.length true)),
              Function.update heads (baT0 kP) ((pre.length : ℤ) - 1)⟩ := by
          exact raStep_eq (act :=
            ⟨some (.rew0 ret), false, singleOp (baT0 kP) (some (some true), -1)⟩)
            (by simp [scanPrefixTM, hws]) rfl rfl
            (fun i => by
              by_cases hi : i = baT0 kP
              · subst hi; simp only [singleOp_eq_update, Function.update_self]
                exact raListTape_update_bit _ hlt true
              · simp [singleOp_eq_update, hi])
            (fun i => by by_cases hi : i = baT0 kP <;> simp [singleOp_eq_update, hi]; omega)
        dsimp only
        rw [List.drop_zero, hl', show 0 + 1 + (pre.length + 0 + 1) = 1 + (pre.length + 1) by omega,
          RandomAccessTM.runFrom_add, raRunFrom_one, hst]
        have hrew := scanPrefix_rew0 kP B w ret ((pre ++ false :: bs).set pre.length true)
          (Function.update tapes (baT0 kP) (raListTape ((pre ++ false :: bs).set pre.length true)))
          heads (Function.update_self _ _ _) pre.length (by simp)
        simpa [← hh0, Function.update_eq_self] using hrew
    | succ k ih =>
      intro pre suf hz
      cases suf with
      | nil => simp [List.takeWhile] at hz
      | cons b bs =>
        have hb : b = true := by
          cases b
          · simp [List.takeWhile] at hz
          · rfl
        subst hb
        have hlt : pre.length < (pre ++ true :: bs).length := by simp
        have hset : (pre ++ true :: bs).set pre.length false = (pre ++ [false]) ++ bs := by simp
        have hws : raListTape (pre ++ true :: bs) (pre.length : ℤ) = some true := by
          simpa using raListTape_of_lt (pre ++ true :: bs) hlt
        have hst : (scanPrefixTM kP B).step w
            ⟨some (.inc0 ret), false,
              Function.update tapes (baT0 kP) (raListTape (pre ++ true :: bs)),
              Function.update heads (baT0 kP) (pre.length : ℤ)⟩ =
            ⟨some (.inc0 ret), false,
              Function.update tapes (baT0 kP) (raListTape ((pre ++ [false]) ++ bs)),
              Function.update heads (baT0 kP) ((pre ++ [false]).length : ℤ)⟩ := by
          exact raStep_eq (act :=
            ⟨some (.inc0 ret), false, singleOp (baT0 kP) (some (some false), 1)⟩)
            (by simp [scanPrefixTM, hws]) rfl rfl
            (fun i => by
              by_cases hi : i = baT0 kP
              · subst hi; simp only [singleOp_eq_update, Function.update_self]
                rw [raListTape_update_bit _ hlt false, hset]
              · simp [singleOp_eq_update, hi])
            (fun i => by by_cases hi : i = baT0 kP <;> simp [singleOp_eq_update, hi])
        have hz' : (bs.takeWhile id).length = k := by simp [List.takeWhile] at hz; omega
        have hih := ih (pre ++ [false]) bs hz'
        have hl'_eq : pre ++ List.replicate (k + 1) false ++
            NatSucc.incr true ((true :: bs).drop (k + 1)) =
            (pre ++ [false]) ++ List.replicate k false ++ NatSucc.incr true (bs.drop k) := by
          simp [List.replicate_succ, List.append_assoc]
        dsimp only
        rw [hl'_eq, show k + 1 + 1 + (pre.length + (k + 1) + 1) =
            1 + (k + 1 + ((pre ++ [false]).length + k + 1)) by simp; omega,
          RandomAccessTM.runFrom_add, raRunFrom_one, hst]
        exact hih
  have htz : (c.bits.takeWhile id).length = trailingOnes c := by
    clear ht0
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      rcases Nat.even_or_odd' c with ⟨m, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [trailingOnes_zero]
        · rw [Nat.bit0_bits m hm.ne', trailingOnes_two_mul]; simp [List.takeWhile]
      · rw [Nat.bit1_bits, trailingOnes_two_mul_add_one]
        simp only [List.takeWhile, id_eq, List.length_cons, ih m (by omega)]
  have hincr : List.replicate (trailingOnes c) false ++
      NatSucc.incr true (c.bits.drop (trailingOnes c)) = (c + 1).bits := by
    clear htz ht0
    rw [NatSucc.bits_succ]
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      rcases Nat.even_or_odd' c with ⟨m, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [trailingOnes_zero, NatSucc.incr]
        · rw [Nat.bit0_bits m hm.ne', trailingOnes_two_mul]; simp [NatSucc.incr]
      · rw [Nat.bit1_bits, trailingOnes_two_mul_add_one, List.replicate_succ, List.drop_succ_cons,
          NatSucc.incr, List.cons_append, ih m (by omega)]
  have hcall := hgen (trailingOnes c) [] c.bits htz
  simp only [List.nil_append, List.length_nil, zero_add, Nat.cast_zero, hincr] at hcall
  rw [← ht0, Function.update_eq_self, ← hh0, Function.update_eq_self] at hcall
  rwa [show trailingOnes c + 1 + (trailingOnes c + 1) = 2 * trailingOnes c + 2 by omega] at hcall

private lemma scanPrefix_setup (kP B : ℕ) (w : List Bool)
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht1 : tapes (baT1 kP) = raListTape w.length.bits)
    (ht3 : tapes (baT3 kP) = raListTape [])
    (hh1 : heads (baT1 kP) = 0) (hh3 : heads (baT3 kP) = 0) :
    let L := w.length.bits.length
    let cap := (2 * B + 2) * (L + 1)
    let T_setup := L * (2 * B + 3) + 1 + (2 * B + 2) + (L + 1) + (cap + 1)
    (scanPrefixTM kP B).runFrom w ⟨some .capLoop, false, tapes, heads⟩ T_setup =
      ⟨some .scanTag, false,
        Function.update tapes (baT3 kP) (raListTape (List.replicate cap true)), heads⟩ := by
  let t1 := baT1 kP; let t3 := baT3 kP
  have ht13 : t1 ≠ t3 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  set l1 := w.length.bits
  set L := l1.length
  set cap := (2 * B + 2) * (L + 1)
  have hloop : ∀ j ≤ L,
      (scanPrefixTM kP B).runFrom w ⟨some .capLoop, false, tapes, heads⟩ (j * (2 * B + 3)) =
        ⟨some .capLoop, false,
          Function.update tapes t3 (raListTape (List.replicate (j * (2 * B + 2)) true)),
          Function.update (Function.update heads t1 (j : ℤ)) t3 ((j * (2 * B + 2) : ℕ) : ℤ)⟩ := by
    intro j hj
    induction j with
    | zero =>
      simp only [zero_mul, RandomAccessTM.runFrom_eq_iterate, Function.iterate_zero, id_eq,
        List.replicate_zero, Nat.cast_zero]
      refine RACfg.ext rfl rfl (by dsimp only [t3]; rw [← ht3, Function.update_eq_self]) ?_
      funext i
      by_cases h3 : i = t3
      · subst h3; simp [t3, hh3]
      · by_cases h1 : i = t1
        · subst h1; simp [t1, hh1, ht13]
        · simp [h1, h3]
    | succ j ih =>
      have hprev := ih (by omega)
      have hjlt : j < l1.length := by omega
      have hst : (scanPrefixTM kP B).step w
          ⟨some .capLoop, false,
            Function.update tapes t3 (raListTape (List.replicate (j * (2 * B + 2)) true)),
            Function.update (Function.update heads t1 (j : ℤ)) t3 ((j * (2 * B + 2) : ℕ) : ℤ)⟩ =
          ⟨some (.capWrite ⟨0, by omega⟩), false,
            Function.update tapes t3 (raListTape (List.replicate (j * (2 * B + 2)) true)),
            Function.update (Function.update heads t1 ((j + 1 : ℕ) : ℤ)) t3
              ((j * (2 * B + 2) : ℕ) : ℤ)⟩ := by
        have ht13' : baT1 kP ≠ baT3 kP := ht13
        exact raStep_eq (act := ⟨some (.capWrite ⟨0, by omega⟩), false, singleOp t1 (none, 1)⟩)
          (by simp [scanPrefixTM, t1, t3, ht13', ht1, raListTape_of_lt l1 hjlt]) rfl rfl
          (fun _ => by simp)
          (fun i => by
            by_cases h3 : i = t3
            · subst h3; simp [singleOp_eq_update, ht13.symm]
            · by_cases h1 : i = t1
              · subst h1; simp [singleOp_eq_update, ht13]
              · simp [singleOp_eq_update, h1, h3])
      have hwr := scanPrefix_capWrite_run kP B w (j * (2 * B + 2))
        (Function.update tapes t3 (raListTape (List.replicate (j * (2 * B + 2)) true)))
        (Function.update (Function.update heads t1 ((j + 1 : ℕ) : ℤ)) t3
          ((j * (2 * B + 2) : ℕ) : ℤ))
        (Function.update_self _ _ _) (Function.update_self _ _ _) false
      simp only [Bool.false_eq_true, ↓reduceIte, t3, Function.update_idem] at hwr
      rw [show (j + 1) * (2 * B + 3) = j * (2 * B + 3) + 1 + (2 * B + 2) by ring,
        raRunFrom_add_one_add, hprev, hst, hwr]
      simp only [show j * (2 * B + 2) + (2 * B + 2) = (j + 1) * (2 * B + 2) by ring]
      rfl
  have hloop_done := hloop L le_rfl
  have hst_end : (scanPrefixTM kP B).step w
      ⟨some .capLoop, false,
        Function.update tapes t3 (raListTape (List.replicate (L * (2 * B + 2)) true)),
        Function.update (Function.update heads t1 (L : ℤ)) t3 ((L * (2 * B + 2) : ℕ) : ℤ)⟩ =
      ⟨some (.capLast ⟨0, by omega⟩), false,
        Function.update tapes t3 (raListTape (List.replicate (L * (2 * B + 2)) true)),
        Function.update (Function.update heads t1 ((L : ℤ) - 1)) t3
          ((L * (2 * B + 2) : ℕ) : ℤ)⟩ := by
    have ht13' : baT1 kP ≠ baT3 kP := ht13
    have hge : raListTape l1 (L : ℤ) = none := raListTape_of_ge l1 le_rfl
    exact raStep_eq (act := ⟨some (.capLast ⟨0, by omega⟩), false, singleOp t1 (none, -1)⟩)
      (by simp [scanPrefixTM, t1, t3, ht13', ht1, hge]) rfl rfl
      (fun _ => by simp)
      (fun i => by
        by_cases h3 : i = t3
        · subst h3; simp [singleOp_eq_update, ht13.symm]
        · by_cases h1 : i = t1
          · subst h1; simp [singleOp_eq_update, ht13]; omega
          · simp [singleOp_eq_update, h1, h3])
  have hlast := scanPrefix_capWrite_run kP B w (L * (2 * B + 2))
    (Function.update tapes t3 (raListTape (List.replicate (L * (2 * B + 2)) true)))
    (Function.update (Function.update heads t1 ((L : ℤ) - 1)) t3 ((L * (2 * B + 2) : ℕ) : ℤ))
    (Function.update_self _ _ _) (Function.update_self _ _ _) true
  simp only [↓reduceIte, t3, Function.update_idem] at hlast
  have hcap_eq : L * (2 * B + 2) + (2 * B + 2) = cap := by dsimp only [cap]; ring
  rw [hcap_eq] at hlast
  have hrew1 : ∀ p ≤ L,
      (scanPrefixTM kP B).runFrom w
        ⟨some .capRew1, false,
          Function.update tapes t3 (raListTape (List.replicate cap true)),
          Function.update (Function.update heads t1 ((p : ℤ) - 1)) t3 (cap : ℤ)⟩ (p + 1) =
        ⟨some .capRew3, false,
          Function.update tapes t3 (raListTape (List.replicate cap true)),
          Function.update heads t3 ((cap : ℤ) - 1)⟩ := by
    intro p hp
    induction p with
    | zero =>
      have ht13' : baT1 kP ≠ baT3 kP := ht13
      have hneg : raListTape l1 (-1) = none := raListTape_neg l1 (by omega)
      have hst : (scanPrefixTM kP B).step w
          ⟨some .capRew1, false,
            Function.update tapes t3 (raListTape (List.replicate cap true)),
            Function.update (Function.update heads t1 (-1)) t3 (cap : ℤ)⟩ =
          ⟨some .capRew3, false,
            Function.update tapes t3 (raListTape (List.replicate cap true)),
            Function.update heads t3 ((cap : ℤ) - 1)⟩ := by
        exact raStep_eq (act := ⟨some .capRew3, false, twoOps t1 (none, 1) t3 (none, -1)⟩)
          (by simp [scanPrefixTM, t1, t3, ht13', ht1, hneg]) rfl rfl
          (fun _ => by simp)
          (fun i => by
            by_cases h3 : i = t3
            · subst h3; simp [twoOps_eq_update]; omega
            · by_cases h1 : i = t1
              · subst h1; simp [twoOps_eq_update, singleOp_eq_update, ht13, t1, hh1]
              · simp [twoOps_eq_update, singleOp_eq_update, h1, h3])
      simpa [raRunFrom_one] using hst
    | succ p ih =>
      have hplt : p < l1.length := by omega
      have ht13' : baT1 kP ≠ baT3 kP := ht13
      have hst : (scanPrefixTM kP B).step w
          ⟨some .capRew1, false,
            Function.update tapes t3 (raListTape (List.replicate cap true)),
            Function.update (Function.update heads t1 (((p + 1 : ℕ) : ℤ) - 1)) t3 (cap : ℤ)⟩ =
          ⟨some .capRew1, false,
            Function.update tapes t3 (raListTape (List.replicate cap true)),
            Function.update (Function.update heads t1 ((p : ℤ) - 1)) t3 (cap : ℤ)⟩ := by
        exact raStep_eq (act := ⟨some .capRew1, false, singleOp t1 (none, -1)⟩)
          (by simp [scanPrefixTM, t1, t3, ht13', ht1, raListTape_of_lt l1 hplt]) rfl rfl
          (fun _ => by simp)
          (fun i => by
            by_cases h3 : i = t3
            · subst h3; simp [singleOp_eq_update, ht13.symm]
            · by_cases h1 : i = t1
              · subst h1; simp [singleOp_eq_update, ht13]; omega
              · simp [singleOp_eq_update, h1, h3])
      rw [show p + 1 + 1 = 1 + (p + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one, hst]
      exact ih (by omega)
  have hrew3 : ∀ p ≤ cap,
      (scanPrefixTM kP B).runFrom w
        ⟨some .capRew3, false,
          Function.update tapes t3 (raListTape (List.replicate cap true)),
          Function.update heads t3 ((p : ℤ) - 1)⟩ (p + 1) =
        ⟨some .scanTag, false,
          Function.update tapes t3 (raListTape (List.replicate cap true)), heads⟩ := by
    intro p hp
    induction p with
    | zero =>
      have hws : raListTape (List.replicate cap true) (-1) = none := raListTape_neg _ (by omega)
      have hst : (scanPrefixTM kP B).step w
          ⟨some .capRew3, false,
            Function.update tapes t3 (raListTape (List.replicate cap true)),
            Function.update heads t3 (-1)⟩ =
          ⟨some .scanTag, false,
            Function.update tapes t3 (raListTape (List.replicate cap true)), heads⟩ := by
        exact raStep_eq (act := ⟨some .scanTag, false, singleOp t3 (none, 1)⟩)
          (by simp [scanPrefixTM, t3, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases h3 : i = t3 <;> simp [singleOp_eq_update, h3, t3, hh3])
      simpa [raRunFrom_one] using hst
    | succ p ih =>
      have hplt : p < (List.replicate cap true).length := by simp; omega
      have hws : raListTape (List.replicate cap true) (p : ℤ) = some true := by
        rw [raListTape_of_lt _ hplt, List.getElem_replicate]
      have hst : (scanPrefixTM kP B).step w
          ⟨some .capRew3, false,
            Function.update tapes t3 (raListTape (List.replicate cap true)),
            Function.update heads t3 (((p + 1 : ℕ) : ℤ) - 1)⟩ =
          ⟨some .capRew3, false,
            Function.update tapes t3 (raListTape (List.replicate cap true)),
            Function.update heads t3 ((p : ℤ) - 1)⟩ := by
        exact raStep_eq (act := ⟨some .capRew3, false, singleOp t3 (none, -1)⟩)
          (by simp [scanPrefixTM, t3, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases h3 : i = t3 <;> simp [singleOp_eq_update, h3]; omega)
      rw [show p + 1 + 1 = 1 + (p + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one, hst]
      exact ih (by omega)
  change (scanPrefixTM kP B).runFrom w ⟨some .capLoop, false, tapes, heads⟩
      (L * (2 * B + 3) + 1 + (2 * B + 2) + (L + 1) + (cap + 1)) =
    ⟨some .scanTag, false,
      Function.update tapes t3 (raListTape (List.replicate cap true)), heads⟩
  rw [RandomAccessTM.runFrom_add (t₂ := cap + 1), RandomAccessTM.runFrom_add (t₂ := L + 1),
    raRunFrom_add_one_add, hloop_done, hst_end, hlast, hrew1 L le_rfl, hrew3 cap le_rfl]

/-- Unconditional `O(ell w.length)` halting and structural postcondition for `scanPrefixTM`. -/
theorem scanPrefixTM_halts (kP B : ℕ) (w : List Bool)
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht0 : tapes (baT0 kP) = raListTape []) (ht1 : tapes (baT1 kP) = raListTape w.length.bits)
    (ht2 : tapes (baT2 kP) = raListTape []) (ht3 : tapes (baT3 kP) = raListTape [])
    (hh0 : heads (baT0 kP) = 0) (hh1 : heads (baT1 kP) = 0)
    (hh2 : heads (baT2 kP) = 0) (hh3 : heads (baT3 kP) = 0) :
    let T₂ := (16 * B + 18) * ell w.length + (16 * B + 20)
    let res := (scanPrefixTM kP B).runFrom w ⟨some .capLoop, false, tapes, heads⟩ T₂
    res.state = none ∧
    (res.accepted = true →
      ∃ pref : List Bool, pref.length ≤ (2 * B + 2) * (ell w.length + 1) ∧
        pref.length ≤ w.length ∧
        res.tapes (baT0 kP) = raListTape pref.length.bits ∧ res.heads (baT0 kP) = 0 ∧
        res.tapes (baT1 kP) = raListTape w.length.bits ∧ res.heads (baT1 kP) = 0 ∧
        res.tapes (baT2 kP) = raListTape pref ∧ res.heads (baT2 kP) = (pref.length : ℤ) ∧
        (∀ r : Fin (kP + 6), 4 ≤ r.val → res.tapes r = tapes r ∧ res.heads r = heads r)) := by
  let t0 := baT0 kP; let t1 := baT1 kP; let t2 := baT2 kP; let t3 := baT3 kP
  have h01 : t0 ≠ t1 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h02 : t0 ≠ t2 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h03 : t0 ≠ t3 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h12 : t1 ≠ t2 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h13 : t1 ≠ t3 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h23 : t2 ≠ t3 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  set L := w.length.bits.length
  have hL : L = ell w.length := bits_length_eq_ell w.length
  set cap := (2 * B + 2) * (L + 1)
  have hsetup := scanPrefix_setup kP B w tapes heads ht1 ht3 hh1 hh3
  -- Strong induction on `rem = cap - c` for the scan loop.
  have hloop : ∀ rem, ∀ (c : ℕ) (isTag : Bool) (pref : List Bool),
      c + rem = cap → pref.length = c → c ≤ w.length →
      let T_rem := ∑ j ∈ Finset.Ico c cap, (2 * trailingOnes j + 3) + 1
      let cfg : RACfg (kP + 5) (ScanPrefixState B) :=
        ⟨some (if isTag then .scanTag else .scanBit), false,
          Function.update (Function.update (Function.update tapes t3
            (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0 (raListTape c.bits),
          Function.update (Function.update heads t2 (c : ℤ)) t3 (c : ℤ)⟩
      let res := (scanPrefixTM kP B).runFrom w cfg T_rem
      res.state = none ∧
      (res.accepted = true →
        ∃ pref' : List Bool, pref'.length ≤ cap ∧ pref'.length ≤ w.length ∧
          res.tapes t0 = raListTape pref'.length.bits ∧ res.heads t0 = 0 ∧
          res.tapes t1 = raListTape w.length.bits ∧ res.heads t1 = 0 ∧
          res.tapes t2 = raListTape pref' ∧ res.heads t2 = (pref'.length : ℤ) ∧
          (∀ r : Fin (kP + 6), 4 ≤ r.val → res.tapes r = tapes r ∧ res.heads r = heads r)) := by
    intro rem
    induction rem with
    | zero =>
      intro c isTag pref hcr hplen hcw
      have hceq : c = cap := by omega
      subst hceq
      have hws3 : raListTape (List.replicate cap true) (cap : ℤ) = none :=
        raListTape_of_ge _ (by simp)
      have hst : (scanPrefixTM kP B).step w
          ⟨some (if isTag then .scanTag else .scanBit), false,
            Function.update (Function.update (Function.update tapes t3
              (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0
              (raListTape cap.bits),
            Function.update (Function.update heads t2 (cap : ℤ)) t3 (cap : ℤ)⟩ =
          ⟨none, false,
            Function.update (Function.update (Function.update tapes t3
              (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0
              (raListTape cap.bits),
            Function.update (Function.update heads t2 (cap : ℤ)) t3 (cap : ℤ)⟩ := by
        cases isTag <;>
          exact raStep_eq (act := ⟨none, false, fun _ => (none, 0)⟩)
            (by simp [scanPrefixTM, t0, t2, t3, h03.symm, h23.symm, hws3]) rfl rfl
            (fun _ => rfl) (fun _ => by simp)
      dsimp only
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add, raRunFrom_one, hst]
      exact ⟨trivial, fun h => absurd h Bool.false_ne_true⟩
    | succ rem ih =>
      intro c isTag pref hcr hplen hcw
      have hclt : c < cap := by omega
      have hws3 : raListTape (List.replicate cap true) (c : ℤ) = some true := by
        rw [raListTape_of_lt _ (by simp; omega), List.getElem_replicate]
      have hidx0 : indexAddr (Function.update (Function.update (Function.update tapes t3
          (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0 (raListTape c.bits) 0) =
          c := by
        rw [← baT0_eq_zero, show baT0 kP = t0 from rfl, Function.update_self,
          indexAddr_raListTape, bitsVal_bits]
      have hsum_ico : ∑ j ∈ Finset.Ico c cap, (2 * trailingOnes j + 3) + 1 =
          1 + (2 * trailingOnes c + 2) + (∑ j ∈ Finset.Ico (c + 1) cap, (2 * trailingOnes j + 3) +
            1) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hclt]; omega
      cases hget : w[c]? with
      | none =>
        have hst : (scanPrefixTM kP B).step w
            ⟨some (if isTag then .scanTag else .scanBit), false,
              Function.update (Function.update (Function.update tapes t3
                (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0
                (raListTape c.bits),
              Function.update (Function.update heads t2 (c : ℤ)) t3 (c : ℤ)⟩ =
            ⟨none, false,
              Function.update (Function.update (Function.update tapes t3
                (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0
                (raListTape c.bits),
              Function.update (Function.update heads t2 (c : ℤ)) t3 (c : ℤ)⟩ := by
          cases isTag <;>
            exact raStep_eq (act := ⟨none, false, fun _ => (none, 0)⟩)
              (by simp [scanPrefixTM, t0, t2, t3, hidx0, hget, h03.symm, h23.symm, hws3]) rfl rfl
              (fun _ => rfl) (fun _ => by simp)
        dsimp only
        let cfg0 : RACfg (kP + 5) (ScanPrefixState B) :=
          ⟨some (if isTag then .scanTag else .scanBit), false,
            Function.update (Function.update (Function.update tapes t3
              (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0 (raListTape c.bits),
            Function.update (Function.update heads t2 (c : ℤ)) t3 (c : ℤ)⟩
        have hhalt1 : ((scanPrefixTM kP B).runFrom w cfg0 1).state = none := by
          rw [raRunFrom_one, hst]
        rw [(scanPrefixTM kP B).runFrom_mono_of_halted w cfg0 (by omega) hhalt1, raRunFrom_one, hst]
        exact ⟨rfl, fun h => absurd h Bool.false_ne_true⟩
      | some b =>
        have hcw' : c + 1 ≤ w.length := by
          by_contra hge
          have : w[c]? = none := List.getElem?_eq_none (by omega)
          rw [this] at hget; simp at hget
        let ret : Fin 3 := if isTag then (if b then 0 else 2) else 1
        have hst1 : (scanPrefixTM kP B).step w
            ⟨some (if isTag then .scanTag else .scanBit), false,
              Function.update (Function.update (Function.update tapes t3
                (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0
                (raListTape c.bits),
              Function.update (Function.update heads t2 (c : ℤ)) t3 (c : ℤ)⟩ =
            ⟨some (.inc0 ret), false,
              Function.update (Function.update (Function.update tapes t3
                (raListTape (List.replicate cap true))) t2 (raListTape (pref ++ [b]))) t0
                (raListTape c.bits),
              Function.update (Function.update heads t2 ((c + 1 : ℕ) : ℤ)) t3
                ((c + 1 : ℕ) : ℤ)⟩ := by
          have hact : (scanPrefixTM kP B).tr (if isTag then .scanTag else .scanBit)
              (w[indexAddr (Function.update (Function.update (Function.update tapes t3
                (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0
                (raListTape c.bits) 0)]?)
              (fun r => Function.update (Function.update (Function.update tapes t3
                (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0
                (raListTape c.bits) r
                (Function.update (Function.update heads t2 (c : ℤ)) t3 (c : ℤ) r)) =
              ⟨some (.inc0 ret), false, twoOps t2 (some (some b), 1) t3 (none, 1)⟩ := by
            cases isTag <;> cases b <;>
              simp [scanPrefixTM, t0, t2, t3, ret, hidx0, hget, h03.symm, h23.symm, hws3]
          exact raStep_eq hact rfl rfl
            (fun i => by
              by_cases h0 : i = t0
              · subst h0; simp [twoOps_eq_update, singleOp_eq_update, h02, h03]
              · by_cases h3 : i = t3
                · subst h3; simp [twoOps_eq_update, singleOp_eq_update, h03.symm, h23.symm]
                · by_cases h2 : i = t2
                  · subst h2
                    simp only [twoOps_eq_update, singleOp_eq_update, Function.update_of_ne h02.symm,
                      Function.update_of_ne h23, Function.update_self]
                    rw [← hplen, raListTape_append]
                  · simp [twoOps_eq_update, singleOp_eq_update, h0, h2, h3])
            (fun i => by
              by_cases h3 : i = t3
              · subst h3; simp [twoOps_eq_update]
              · by_cases h2 : i = t2
                · subst h2; simp [twoOps_eq_update, singleOp_eq_update, h23]
                · simp [twoOps_eq_update, singleOp_eq_update, h2, h3])
        have hinc := scanPrefix_inc0 kP B w ret c
          (Function.update (Function.update (Function.update tapes t3
            (raListTape (List.replicate cap true))) t2 (raListTape (pref ++ [b]))) t0
            (raListTape c.bits))
          (Function.update (Function.update heads t2 ((c + 1 : ℕ) : ℤ)) t3 ((c + 1 : ℕ) : ℤ))
          (Function.update_self _ _ _) (by simp [t0, h02, h03, hh0])
        simp only [t0, Function.update_idem] at hinc
        by_cases hdone : isTag = true ∧ b = false
        · -- Accepts immediately after `inc0 2`!
          have hret2 : ret = 2 := by simp [ret, hdone.1, hdone.2]
          rw [hret2] at hinc
          let cfg0 : RACfg (kP + 5) (ScanPrefixState B) :=
            ⟨some (if isTag then .scanTag else .scanBit), false,
              Function.update (Function.update (Function.update tapes t3
                (raListTape (List.replicate cap true))) t2 (raListTape pref)) t0
                (raListTape c.bits),
              Function.update (Function.update heads t2 (c : ℤ)) t3 (c : ℤ)⟩
          have hmid : (scanPrefixTM kP B).runFrom w cfg0 (1 + (2 * trailingOnes c + 2)) =
              ⟨none, true,
                Function.update (Function.update (Function.update tapes t3
                  (raListTape (List.replicate cap true))) t2 (raListTape (pref ++ [b]))) t0
                  (raListTape (c + 1).bits),
                Function.update (Function.update heads t2 ((c + 1 : ℕ) : ℤ)) t3
                  ((c + 1 : ℕ) : ℤ)⟩ := by
            rw [RandomAccessTM.runFrom_add, raRunFrom_one, hst1, hret2, hinc]
            rfl
          have hhalt_mid : ((scanPrefixTM kP B).runFrom w cfg0
              (1 + (2 * trailingOnes c + 2))).state = none := by rw [hmid]
          dsimp only
          rw [hsum_ico, (scanPrefixTM kP B).runFrom_mono_of_halted w cfg0 (by omega) hhalt_mid,
            hmid]
          refine ⟨rfl, fun _ => ⟨pref ++ [b], by simp [hplen]; omega, by simp [hplen]; omega, ?_⟩⟩
          refine ⟨by simp [hplen], by simp [t0, h02, h03, hh0],
            by simp [t1, h01.symm, h12, h13, ht1], by simp [t1, h12, h13, hh1],
            by simp [h02.symm], by simp [h23, hplen], fun r hr => ?_⟩
          have hr0 : r ≠ t0 := by intro h; subst h; simp [t0] at hr
          have hr2 : r ≠ t2 := by intro h; subst h; simp [t2] at hr
          have hr3 : r ≠ t3 := by intro h; subst h; simp [t3] at hr
          simp [hr0, hr2, hr3]
        · -- Continues to `scanBit` or `scanTag` at counter `c + 1`.
          let nextTag : Bool := !isTag
          have hret_step : ((match ret.val with
                | 0 => some (ScanPrefixState.scanBit (B := B))
                | 1 => some .scanTag | _ => none) : Option (ScanPrefixState B)) =
              some (if nextTag then .scanTag else .scanBit) ∧
              decide (ret.val ≠ 0 ∧ ret.val ≠ 1) = false := by
            cases isTag <;> cases b <;> simp [ret, nextTag] at hdone ⊢
          rw [hret_step.1, hret_step.2] at hinc
          dsimp only
          rw [hsum_ico, RandomAccessTM.runFrom_add (t₁ := 1 + (2 * trailingOnes c + 2)),
            RandomAccessTM.runFrom_add (t₁ := 1), raRunFrom_one, hst1, hinc]
          exact ih (c + 1) nextTag (pref ++ [b]) (by omega) (by simp [hplen]) hcw'
  have hloop0 := hloop cap 0 true [] (by omega) rfl (Nat.zero_le _)
  dsimp only at hloop0
  have hcfg0 : Function.update (Function.update (Function.update tapes t3
      (raListTape (List.replicate cap true))) t2 (raListTape [])) t0 (raListTape (0 : ℕ).bits) =
      Function.update tapes t3 (raListTape (List.replicate cap true)) := by
    funext i
    by_cases h0 : i = t0
    · subst h0; simp [t0, h03, ht0]
    · by_cases h2 : i = t2
      · subst h2; simp [t2, h02.symm, h23, ht2]
      · simp [h0, h2]
  have hheads0 : Function.update (Function.update heads t2 (0 : ℤ)) t3 (0 : ℤ) = heads := by
    funext i
    by_cases h3 : i = t3
    · subst h3; simp [t3, hh3]
    · by_cases h2 : i = t2
      · subst h2; simp [t2, hh2, h23]
      · simp [h2, h3]
  simp only [Nat.cast_zero] at hloop0
  rw [hcfg0, hheads0] at hloop0
  set T_setup := L * (2 * B + 3) + 1 + (2 * B + 2) + (L + 1) + (cap + 1)
  set T_loop := ∑ j ∈ Finset.Ico 0 cap, (2 * trailingOnes j + 3) + 1
  have hTloop_le : T_loop ≤ 5 * cap + 1 := by
    have hsum_eq : ∑ j ∈ Finset.Ico 0 cap, (2 * trailingOnes j + 3) =
        2 * (∑ j ∈ range cap, trailingOnes j) + 3 * cap := by
      rw [Nat.Ico_zero_eq_range, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, smul_eq_mul, mul_comm cap 3]
    have hto := sum_trailingOnes_le cap
    omega
  have hTtot_le : T_setup + T_loop ≤ (16 * B + 18) * ell w.length + (16 * B + 20) := by
    have hcap_def : cap = (2 * B + 2) * (ell w.length + 1) := by rw [← hL]
    dsimp only [T_setup]
    rw [hL]
    nlinarith
  have hrun_tot : (scanPrefixTM kP B).runFrom w ⟨some .capLoop, false, tapes, heads⟩
      (T_setup + T_loop) =
      (scanPrefixTM kP B).runFrom w
        ⟨some .scanTag, false,
          Function.update tapes t3 (raListTape (List.replicate cap true)), heads⟩ T_loop := by
    rw [RandomAccessTM.runFrom_add, hsetup]
  have hhalt_tot : ((scanPrefixTM kP B).runFrom w ⟨some .capLoop, false, tapes, heads⟩
      (T_setup + T_loop)).state = none := by
    rw [hrun_tot]; exact hloop0.1
  dsimp only
  rw [(scanPrefixTM kP B).runFrom_mono_of_halted w _ hTtot_le hhalt_tot, hrun_tot]
  simpa [cap, hL] using hloop0

/-- Exact correctness of `scanPrefixTM` on well-formed `dclWord encA a n`. -/
theorem scanPrefixTM_dclWord {α : Type*} (encA : α ↪ List Bool) (kP B : ℕ)
    (a : α) (n : ℕ) (hlen : (encA a).length ≤ B * (ell n + 1))
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht0 : tapes (baT0 kP) = raListTape [])
    (ht1 : tapes (baT1 kP) = raListTape (dclWord encA a n).length.bits)
    (ht2 : tapes (baT2 kP) = raListTape []) (ht3 : tapes (baT3 kP) = raListTape [])
    (hh0 : heads (baT0 kP) = 0) (hh1 : heads (baT1 kP) = 0)
    (hh2 : heads (baT2 kP) = 0) (hh3 : heads (baT3 kP) = 0) :
    let w := dclWord encA a n
    let T₂ := (16 * B + 18) * ell w.length + (16 * B + 20)
    let res := (scanPrefixTM kP B).runFrom w ⟨some .capLoop, false, tapes, heads⟩ T₂
    res.state = none ∧ res.accepted = true ∧
    res.tapes (baT0 kP) = raListTape (frame (encA a)).length.bits ∧ res.heads (baT0 kP) = 0 ∧
    res.tapes (baT1 kP) = raListTape w.length.bits ∧ res.heads (baT1 kP) = 0 ∧
    res.tapes (baT2 kP) = raListTape (frame (encA a)) ∧
    res.heads (baT2 kP) = ((frame (encA a)).length : ℤ) ∧
    (∀ r : Fin (kP + 6), 4 ≤ r.val → res.tapes r = tapes r ∧ res.heads r = heads r) := by
  let t0 := baT0 kP; let t1 := baT1 kP; let t2 := baT2 kP; let t3 := baT3 kP
  have h01 : t0 ≠ t1 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h02 : t0 ≠ t2 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h03 : t0 ≠ t3 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h12 : t1 ≠ t2 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h13 : t1 ≠ t3 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h23 : t2 ≠ t3 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  set w := dclWord encA a n
  set u := encA a
  set fr := frame u
  set L := w.length.bits.length
  have hL : L = ell w.length := bits_length_eq_ell w.length
  set cap := (2 * B + 2) * (L + 1)
  have hn_le_N : n ≤ w.length := by simp [w, dclWord_eq_append]
  have hfr_lt_cap : fr.length < cap := by
    have h1 : fr.length = 2 * u.length + 1 := by simp [fr]
    have h2 : ell n ≤ ell w.length := ell_mono hn_le_N
    have h3 : u.length ≤ B * (L + 1) := hlen.trans (Nat.mul_le_mul_left B (by omega))
    dsimp only [cap]; nlinarith
  have hsetup := scanPrefix_setup kP B w tapes heads ht1 ht3 hh1 hh3
  have hframe_pair : ∀ (l : List Bool) (r : ℕ) (hr : r < l.length),
      (frame l)[2 * r]'(by simp; omega) = true ∧
      (frame l)[2 * r + 1]'(by simp; omega) = l[r] := by
    intro l
    induction l with
    | nil => intro r hr; simp at hr
    | cons x xs ih =>
      intro r hr
      cases r with
      | zero => simp [frame]
      | succ r =>
        simpa [frame, show 2 * (r + 1) = 2 * r + 2 by omega] using ih r (by simpa using hr)
  have hframe_end : ∀ l : List Bool, (frame l)[2 * l.length]'(by simp) = false := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simpa [frame, show 2 * (xs.length + 1) = 2 * xs.length + 2 by omega] using ih
  have hscan : ∀ r ≤ u.length,
      let Tr := ∑ j ∈ range (2 * r), (2 * trailingOnes j + 3)
      (scanPrefixTM kP B).runFrom w
        ⟨some .scanTag, false,
          Function.update tapes t3 (raListTape (List.replicate cap true)), heads⟩ Tr =
        ⟨some .scanTag, false,
          Function.update (Function.update (Function.update tapes t3
            (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * r)))) t0
            (raListTape (2 * r).bits),
          Function.update (Function.update heads t2 ((2 * r : ℕ) : ℤ)) t3 ((2 * r : ℕ) : ℤ)⟩ := by
    intro r hr
    induction r with
    | zero =>
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty, RandomAccessTM.runFrom_eq_iterate,
        Function.iterate_zero, id_eq, List.take_zero, Nat.zero_bits, Nat.cast_zero]
      refine RACfg.ext rfl rfl ?_ ?_
      · funext i
        by_cases h0 : i = t0
        · subst h0; simp [t0, h03, ht0]
        · by_cases h2 : i = t2
          · subst h2; simp [t2, h02.symm, h23, ht2]
          · simp [h0, h2]
      · funext i
        by_cases h3 : i = t3
        · subst h3; simp [t3, hh3]
        · by_cases h2 : i = t2
          · subst h2; simp [t2, hh2, h23]
          · simp [h2, h3]
    | succ r ih =>
      have hprev := ih (by omega)
      have hrlt : r < u.length := by omega
      have h2r_lt_fr : 2 * r < fr.length := by simp [fr]; omega
      have h2r1_lt_fr : 2 * r + 1 < fr.length := by simp [fr]; omega
      have h2r_lt_cap : 2 * r < cap := lt_trans h2r_lt_fr hfr_lt_cap
      have h2r1_lt_cap : 2 * r + 1 < cap := lt_trans h2r1_lt_fr hfr_lt_cap
      have hw_tag : w[2 * r]? = some true := by
        change (frame u ++ List.replicate n true)[2 * r]? = some true
        rw [List.getElem?_append_left h2r_lt_fr, List.getElem?_eq_getElem h2r_lt_fr]
        exact congrArg some (hframe_pair u r hrlt).1
      have hw_bit : w[2 * r + 1]? = some u[r] := by
        change (frame u ++ List.replicate n true)[2 * r + 1]? = some u[r]
        rw [List.getElem?_append_left h2r1_lt_fr, List.getElem?_eq_getElem h2r1_lt_fr]
        exact congrArg some (hframe_pair u r hrlt).2
      have htake1 : fr.take (2 * r) ++ [true] = fr.take (2 * r + 1) := by
        have h := (List.take_succ_eq_append_getElem h2r_lt_fr).symm
        rwa [(hframe_pair u r hrlt).1] at h
      have htake2 : fr.take (2 * r + 1) ++ [u[r]] = fr.take (2 * (r + 1)) := by
        have h := (List.take_succ_eq_append_getElem h2r1_lt_fr).symm
        rw [(hframe_pair u r hrlt).2] at h
        simpa [show 2 * (r + 1) = 2 * r + 1 + 1 by omega] using h
      have hst1 : (scanPrefixTM kP B).step w
          ⟨some .scanTag, false,
            Function.update (Function.update (Function.update tapes t3
              (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * r)))) t0
              (raListTape (2 * r).bits),
            Function.update (Function.update heads t2 ((2 * r : ℕ) : ℤ)) t3 ((2 * r : ℕ) : ℤ)⟩ =
          ⟨some (.inc0 0), false,
            Function.update (Function.update (Function.update tapes t3
              (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * r + 1)))) t0
              (raListTape (2 * r).bits),
            Function.update (Function.update heads t2 ((2 * r + 1 : ℕ) : ℤ)) t3
              ((2 * r + 1 : ℕ) : ℤ)⟩ := by
        have hidx : indexAddr (Function.update (Function.update (Function.update tapes t3
            (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * r)))) t0
            (raListTape (2 * r).bits) 0) = 2 * r := by
          rw [← baT0_eq_zero, show baT0 kP = t0 from rfl, Function.update_self,
            indexAddr_raListTape, bitsVal_bits]
        have hws3 : Function.update (Function.update (Function.update tapes t3
            (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * r)))) t0
            (raListTape (2 * r).bits) (baT3 kP)
            (Function.update (Function.update heads t2 ((2 * r : ℕ) : ℤ)) t3
              ((2 * r : ℕ) : ℤ) (baT3 kP)) = some true := by
          simp only [show baT3 kP = t3 from rfl, Function.update_of_ne h03.symm,
            Function.update_of_ne h23.symm, Function.update_self]
          rw [raListTape_of_lt _ (by simp; omega), List.getElem_replicate]
        exact raStep_eq (act :=
          ⟨some (.inc0 0), false, twoOps t2 (some (some true), 1) t3 (none, 1)⟩)
          (by simp only [scanPrefixTM, hidx, hw_tag, hws3]; rfl) rfl rfl
          (fun i => by
            by_cases h0 : i = t0
            · subst h0; simp [twoOps_eq_update, singleOp_eq_update, h02, h03]
            · by_cases h3 : i = t3
              · subst h3; simp [twoOps_eq_update, singleOp_eq_update, h03.symm, h23.symm]
              · by_cases h2 : i = t2
                · subst h2
                  simp only [twoOps_eq_update, singleOp_eq_update, Function.update_of_ne h02.symm,
                    Function.update_of_ne h23, Function.update_self]
                  have hlen : (fr.take (2 * r)).length = 2 * r := by simp; omega
                  conv_lhs => arg 2; rw [← hlen]
                  rw [raListTape_append, htake1]
                · simp [twoOps_eq_update, singleOp_eq_update, h0, h2, h3])
          (fun i => by
            by_cases h3 : i = t3
            · subst h3; simp [twoOps_eq_update]
            · by_cases h2 : i = t2
              · subst h2; simp [twoOps_eq_update, singleOp_eq_update, h23]
              · simp [twoOps_eq_update, singleOp_eq_update, h2, h3])
      have hinc1 := scanPrefix_inc0 kP B w 0 (2 * r)
        (Function.update (Function.update (Function.update tapes t3
          (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * r + 1)))) t0
          (raListTape (2 * r).bits))
        (Function.update (Function.update heads t2 ((2 * r + 1 : ℕ) : ℤ)) t3 ((2 * r + 1 : ℕ) : ℤ))
        (Function.update_self _ _ _) (by simp [t0, h02, h03, hh0])
      simp only [t0, Function.update_idem, Fin.val_zero, ne_eq, not_true_eq_false, false_and,
        decide_false] at hinc1
      have hst2 : (scanPrefixTM kP B).step w
          ⟨some .scanBit, false,
            Function.update (Function.update (Function.update tapes t3
              (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * r + 1)))) t0
              (raListTape (2 * r + 1).bits),
            Function.update (Function.update heads t2 ((2 * r + 1 : ℕ) : ℤ)) t3
              ((2 * r + 1 : ℕ) : ℤ)⟩ =
          ⟨some (.inc0 1), false,
            Function.update (Function.update (Function.update tapes t3
              (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * (r + 1))))) t0
              (raListTape (2 * r + 1).bits),
            Function.update (Function.update heads t2 ((2 * (r + 1) : ℕ) : ℤ)) t3
              ((2 * (r + 1) : ℕ) : ℤ)⟩ := by
        have hidx : indexAddr (Function.update (Function.update (Function.update tapes t3
            (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * r + 1)))) t0
            (raListTape (2 * r + 1).bits) 0) = 2 * r + 1 := by
          rw [← baT0_eq_zero, show baT0 kP = t0 from rfl, Function.update_self,
            indexAddr_raListTape, bitsVal_bits]
        have hws3 : Function.update (Function.update (Function.update tapes t3
            (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * r + 1)))) t0
            (raListTape (2 * r + 1).bits) (baT3 kP)
            (Function.update (Function.update heads t2 ((2 * r + 1 : ℕ) : ℤ)) t3
              ((2 * r + 1 : ℕ) : ℤ) (baT3 kP)) = some true := by
          simp only [show baT3 kP = t3 from rfl, Function.update_of_ne h03.symm,
            Function.update_of_ne h23.symm, Function.update_self]
          rw [raListTape_of_lt _ (by simp; omega), List.getElem_replicate]
        exact raStep_eq
          (act := ⟨some (.inc0 1), false, twoOps t2 (some (some u[r]), 1) t3 (none, 1)⟩)
          (by simp only [scanPrefixTM, hidx, hw_bit, hws3]; rfl) rfl rfl
          (fun i => by
            by_cases h0 : i = t0
            · subst h0; simp [twoOps_eq_update, singleOp_eq_update, h02, h03]
            · by_cases h3 : i = t3
              · subst h3; simp [twoOps_eq_update, singleOp_eq_update, h03.symm, h23.symm]
              · by_cases h2 : i = t2
                · subst h2
                  simp only [twoOps_eq_update, singleOp_eq_update, Function.update_of_ne h02.symm,
                    Function.update_of_ne h23, Function.update_self]
                  have hlen : (fr.take (2 * r + 1)).length = 2 * r + 1 := by simp; omega
                  conv_lhs => arg 2; rw [← hlen]
                  rw [raListTape_append, htake2]
                · simp [twoOps_eq_update, singleOp_eq_update, h0, h2, h3])
          (fun i => by
            by_cases h3 : i = t3
            · subst h3; simp [twoOps_eq_update]; omega
            · by_cases h2 : i = t2
              · subst h2; simp [twoOps_eq_update, singleOp_eq_update, h23]; omega
              · simp [twoOps_eq_update, singleOp_eq_update, h2, h3])
      have hinc2 := scanPrefix_inc0 kP B w 1 (2 * r + 1)
        (Function.update (Function.update (Function.update tapes t3
          (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * (r + 1))))) t0
          (raListTape (2 * r + 1).bits))
        (Function.update (Function.update heads t2 ((2 * (r + 1) : ℕ) : ℤ)) t3
          ((2 * (r + 1) : ℕ) : ℤ))
        (Function.update_self _ _ _) (by simp [t0, h02, h03, hh0])
      simp only [t0, Function.update_idem, Fin.val_one, ne_eq, not_true_eq_false, and_false,
        decide_false, show 2 * r + 1 + 1 = 2 * (r + 1) by omega] at hinc2
      have hsum : ∑ j ∈ range (2 * (r + 1)), (2 * trailingOnes j + 3) =
          (∑ j ∈ range (2 * r), (2 * trailingOnes j + 3)) + 1 + (2 * trailingOnes (2 * r) + 2) +
            1 + (2 * trailingOnes (2 * r + 1) + 2) := by
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ]; omega
      dsimp only
      rw [hsum, raRunFrom_add_one_add, raRunFrom_add_one_add, hprev, hst1, hinc1, hst2, hinc2]
  have hscan_done := hscan u.length le_rfl
  -- Final `false` separator at position `2 * u.length`.
  have hw_end : w[2 * u.length]? = some false := by
    change (frame u ++ List.replicate n true)[2 * u.length]? = some false
    have hlt : 2 * u.length < (frame u).length := by simp
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    exact congrArg some (hframe_end u)
  have htake_end : fr.take (2 * u.length) ++ [false] = fr := by
    have h := (List.take_succ_eq_append_getElem (i := 2 * u.length) (l := fr) (by simp [fr])).symm
    rw [hframe_end u] at h
    rw [h, show 2 * u.length + 1 = fr.length by simp [fr], List.take_length]
  have hst_end : (scanPrefixTM kP B).step w
      ⟨some .scanTag, false,
        Function.update (Function.update (Function.update tapes t3
          (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * u.length)))) t0
          (raListTape (2 * u.length).bits),
        Function.update (Function.update heads t2 ((2 * u.length : ℕ) : ℤ)) t3
          ((2 * u.length : ℕ) : ℤ)⟩ =
      ⟨some (.inc0 2), false,
        Function.update (Function.update (Function.update tapes t3
          (raListTape (List.replicate cap true))) t2 (raListTape fr)) t0
          (raListTape (2 * u.length).bits),
        Function.update (Function.update heads t2 ((fr.length : ℕ) : ℤ)) t3
          ((fr.length : ℕ) : ℤ)⟩ := by
    have hidx : indexAddr (Function.update (Function.update (Function.update tapes t3
        (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * u.length)))) t0
        (raListTape (2 * u.length).bits) 0) = 2 * u.length := by
      rw [← baT0_eq_zero, show baT0 kP = t0 from rfl, Function.update_self,
        indexAddr_raListTape, bitsVal_bits]
    have hws3 : Function.update (Function.update (Function.update tapes t3
        (raListTape (List.replicate cap true))) t2 (raListTape (fr.take (2 * u.length)))) t0
        (raListTape (2 * u.length).bits) (baT3 kP)
        (Function.update (Function.update heads t2 ((2 * u.length : ℕ) : ℤ)) t3
          ((2 * u.length : ℕ) : ℤ) (baT3 kP)) = some true := by
      simp only [show baT3 kP = t3 from rfl, Function.update_of_ne h03.symm,
        Function.update_of_ne h23.symm, Function.update_self]
      rw [raListTape_of_lt _ (by simp [fr] at hfr_lt_cap ⊢; omega), List.getElem_replicate]
    exact raStep_eq
      (act := ⟨some (.inc0 2), false, twoOps t2 (some (some false), 1) t3 (none, 1)⟩)
      (by simp only [scanPrefixTM, hidx, hw_end, hws3]; rfl) rfl rfl
      (fun i => by
        by_cases h0 : i = t0
        · subst h0; simp [twoOps_eq_update, singleOp_eq_update, h02, h03]
        · by_cases h3 : i = t3
          · subst h3; simp [twoOps_eq_update, singleOp_eq_update, h03.symm, h23.symm]
          · by_cases h2 : i = t2
            · subst h2
              simp only [twoOps_eq_update, singleOp_eq_update, Function.update_of_ne h02.symm,
                Function.update_of_ne h23, Function.update_self]
              have hlen : (fr.take (2 * u.length)).length = 2 * u.length := by simp [fr]
              conv_lhs => arg 2; rw [← hlen]
              rw [raListTape_append, htake_end]
            · simp [twoOps_eq_update, singleOp_eq_update, h0, h2, h3])
      (fun i => by
        by_cases h3 : i = t3
        · subst h3; simp [twoOps_eq_update, fr]
        · by_cases h2 : i = t2
          · subst h2; simp [twoOps_eq_update, singleOp_eq_update, h23, fr]
          · simp [twoOps_eq_update, singleOp_eq_update, h2, h3])
  have hinc_end := scanPrefix_inc0 kP B w 2 (2 * u.length)
    (Function.update (Function.update (Function.update tapes t3
      (raListTape (List.replicate cap true))) t2 (raListTape fr)) t0
      (raListTape (2 * u.length).bits))
    (Function.update (Function.update heads t2 ((fr.length : ℕ) : ℤ)) t3 ((fr.length : ℕ) : ℤ))
    (Function.update_self _ _ _) (by simp [t0, h02, h03, hh0])
  simp only [t0, Function.update_idem, Fin.val_two, show 2 * u.length + 1 = fr.length by simp [fr]]
    at hinc_end
  have hinc_end' : (scanPrefixTM kP B).runFrom w
      ⟨some (.inc0 2), false,
        Function.update (Function.update (Function.update tapes t3
          (raListTape (List.replicate cap true))) t2 (raListTape fr)) t0
          (raListTape (2 * u.length).bits),
        Function.update (Function.update heads t2 ((fr.length : ℕ) : ℤ)) t3
          ((fr.length : ℕ) : ℤ)⟩
      (2 * trailingOnes (2 * u.length) + 2) =
      ⟨none, true,
        Function.update (Function.update (Function.update tapes t3
          (raListTape (List.replicate cap true))) t2 (raListTape fr)) t0
          (raListTape fr.length.bits),
        Function.update (Function.update heads t2 ((fr.length : ℕ) : ℤ)) t3
          ((fr.length : ℕ) : ℤ)⟩ := by
    simpa using hinc_end
  set T_setup := L * (2 * B + 3) + 1 + (2 * B + 2) + (L + 1) + (cap + 1)
  set T_act := T_setup + (∑ j ∈ range (2 * u.length), (2 * trailingOnes j + 3)) + 1 +
    (2 * trailingOnes (2 * u.length) + 2)
  have hTact_le : T_act ≤ (16 * B + 18) * ell w.length + (16 * B + 20) := by
    have hsum_eq : (∑ j ∈ range (2 * u.length), (2 * trailingOnes j + 3)) + 1 +
        (2 * trailingOnes (2 * u.length) + 2) =
        ∑ j ∈ range fr.length, (2 * trailingOnes j + 3) := by
      rw [show fr.length = 2 * u.length + 1 by simp [fr], Finset.sum_range_succ]; omega
    have hsum_le : ∑ j ∈ range fr.length, (2 * trailingOnes j + 3) ≤ 5 * cap := by
      have h1 := sum_trailingOnes_le fr.length
      have h2 : ∑ j ∈ range fr.length, (2 * trailingOnes j + 3) =
          2 * (∑ j ∈ range fr.length, trailingOnes j) + 3 * fr.length := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_comm fr.length 3]
      omega
    have hcap_def : cap = (2 * B + 2) * (ell w.length + 1) := by rw [← hL]
    dsimp only [T_act, T_setup] at *
    rw [hL] at *
    nlinarith
  have hrun_act : (scanPrefixTM kP B).runFrom w ⟨some .capLoop, false, tapes, heads⟩ T_act =
      ⟨none, true,
        Function.update (Function.update (Function.update tapes t3
          (raListTape (List.replicate cap true))) t2 (raListTape fr)) t0
          (raListTape fr.length.bits),
        Function.update (Function.update heads t2 (fr.length : ℤ)) t3 (fr.length : ℤ)⟩ := by
    dsimp only [T_act]
    rw [raRunFrom_add_one_add, RandomAccessTM.runFrom_add (t₁ := T_setup), hsetup, hscan_done,
      hst_end, hinc_end']
  have hhalt_act : ((scanPrefixTM kP B).runFrom w ⟨some .capLoop, false, tapes,
    heads⟩ T_act).state =
      none := by rw [hrun_act]
  dsimp only
  rw [(scanPrefixTM kP B).runFrom_mono_of_halted w _ hTact_le hhalt_act, hrun_act]
  refine ⟨rfl, rfl, by simp [t0], by simp [t0, h02, h03, hh0],
    by simp [t1, h01.symm, h12, h13, ht1], by simp [t1, h12, h13, hh1],
    by simp [t2, h02.symm], by simp [t2, h23], fun r hr => ?_⟩
  have hr0 : r ≠ t0 := by intro h; subst h; simp [t0] at hr
  have hr2 : r ≠ t2 := by intro h; subst h; simp [t2] at hr
  have hr3 : r ≠ t3 := by intro h; subst h; simp [t3] at hr
  simp [hr0, hr2, hr3]

/-! ### Tape-Index Disjointness Lemmas -/

theorem baWork_ne_baT0 {kP : ℕ} (j : Fin kP) : baWork j ≠ baT0 kP :=
  Fin.ne_of_val_ne (by simp only [baWork_val, baT0_val]; omega)

theorem baWork_ne_baT1 {kP : ℕ} (j : Fin kP) : baWork j ≠ baT1 kP :=
  Fin.ne_of_val_ne (by simp only [baWork_val, baT1_val]; omega)

theorem baWork_ne_baT2 {kP : ℕ} (j : Fin kP) : baWork j ≠ baT2 kP :=
  Fin.ne_of_val_ne (by simp only [baWork_val, baT2_val]; omega)

theorem baWork_ne_baT3 {kP : ℕ} (j : Fin kP) : baWork j ≠ baT3 kP :=
  Fin.ne_of_val_ne (by simp only [baWork_val, baT3_val]; omega)

theorem baWork_ne_baT4 {kP : ℕ} (j : Fin kP) : baWork j ≠ baT4 kP :=
  Fin.ne_of_val_ne (by simp only [baWork_val, baT4_val]; omega)

theorem baWork_ne_baT5 {kP : ℕ} (j : Fin kP) : baWork j ≠ baT5 kP :=
  Fin.ne_of_val_ne (by simp only [baWork_val, baT5_val]; omega)

theorem baWork_injective {kP : ℕ} : Function.Injective (@baWork kP) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [baWork_val] at this; omega)

end Papers.arxiv_2508_19392
