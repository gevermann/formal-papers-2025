module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.BigNTMCompile
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Folded Multi-Tape Simulator Core on `BigNTM`

This module defines the single-tape general-alphabet nondeterministic simulator `simBigNTM` for a
deterministic multi-tape verifier `MultiTapeTM k Bool State` with a `d`-digit base-`(|x|+2)` witness
length odometer, together with its `BigDetSeg` abstraction and Phase 1 framing proof (`phase1_det`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing Turing.MultiTapeTM

section SimCore

/-! ### Deterministic Segment Abstraction for `BigNTM` -/

/-- Extensionality for `BigCfg`. -/
theorem bigCfg_eq {B : BigNTM} {t₁ t₂ : ℕ → B.Sym} {h₁ h₂ : ℕ} {q₁ q₂ : B.Q}
    (ht : t₁ = t₂) (hh : h₁ = h₂) (hq : q₁ = q₂) :
    (⟨t₁, h₁, q₁⟩ : BigCfg B) = ⟨t₂, h₂, q₂⟩ := by
  subst ht hh hq; rfl

/-- `BigNTM.execCfg` distributes over list append. -/
theorem bigExecCfg_append {B : BigNTM} {c : BigCfg B} {l₁ l₂ : List B.Trans} :
    B.execCfg c (l₁ ++ l₂) = B.execCfg (B.execCfg c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons tr rest ih => rcases tr with ⟨_, _, _, _, _⟩; exact ih

/-- Updating a tape cell with its own value is the identity. -/
theorem fun_update_self_sym {α : Type*} {tp : ℕ → α} {k : ℕ} :
    (fun i => if i = k then tp k else tp i) = tp := by
  funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl

/-- Deterministic transition segment of a `BigNTM` tracking guess bits and round markers. -/
@[expose] def BigDetSeg (B : BigNTM) (extG : B.Trans → Option Bool) (isRD : B.Trans → Bool)
    (c₁ c₂ : BigCfg B) (bound : ℕ) (gs : List Bool) (rds : ℕ) : Prop :=
  ∃ p : List B.Trans, p.length ≤ bound ∧
    p.filterMap extG = gs ∧ p.countP isRD = rds ∧
    B.ValidRunFrom c₁ p ∧ B.execCfg c₁ p = c₂ ∧
    ∀ l : List B.Trans, B.ValidRunFrom c₁ l →
      (l.length < p.length ∧ l <+: p) ∨ ∃ rest, l = p ++ rest ∧ B.ValidRunFrom c₂ rest

/-- Zero-step deterministic segment. -/
theorem bigDetSeg_refl (B : BigNTM) (extG : B.Trans → Option Bool) (isRD : B.Trans → Bool)
    (c : BigCfg B) : BigDetSeg B extG isRD c c 0 [] 0 :=
  ⟨[], le_rfl, rfl, rfl, trivial, rfl, fun l hl => .inr ⟨l, rfl, hl⟩⟩

/-- Weakening the step bound of a deterministic segment. -/
theorem bigDetSeg_mono {B : BigNTM} {extG : B.Trans → Option Bool} {isRD : B.Trans → Bool}
    {c₁ c₂ : BigCfg B} {b₁ b₂ : ℕ} {gs : List Bool} {rds : ℕ}
    (h : BigDetSeg B extG isRD c₁ c₂ b₁ gs rds) (hle : b₁ ≤ b₂) :
    BigDetSeg B extG isRD c₁ c₂ b₂ gs rds :=
  let ⟨p, hp, hg, hr, hv, he, hf⟩ := h
  ⟨p, hp.trans hle, hg, hr, hv, he, hf⟩

/-- Sequencing two deterministic segments. -/
theorem bigDetSeg_trans {B : BigNTM} {extG : B.Trans → Option Bool} {isRD : B.Trans → Bool}
    {c₁ c₂ c₃ : BigCfg B} {b₁ b₂ : ℕ} {g₁ g₂ : List Bool} {r₁ r₂ : ℕ}
    (h₁ : BigDetSeg B extG isRD c₁ c₂ b₁ g₁ r₁)
    (h₂ : BigDetSeg B extG isRD c₂ c₃ b₂ g₂ r₂) :
    BigDetSeg B extG isRD c₁ c₃ (b₁ + b₂) (g₁ ++ g₂) (r₁ + r₂) := by
  obtain ⟨p₁, hp₁, hg₁, hr₁, hv₁, he₁, hf₁⟩ := h₁
  obtain ⟨p₂, hp₂, hg₂, hr₂, hv₂, he₂, hf₂⟩ := h₂
  refine ⟨p₁ ++ p₂, by simp; omega, by simp [hg₁, hg₂], by simp [hr₁, hr₂],
    BigNTM.validRunFrom_append.mpr ⟨hv₁, he₁ ▸ hv₂⟩, by rw [bigExecCfg_append, he₁, he₂], ?_⟩
  intro l hl
  rcases hf₁ l hl with ⟨hlt, hpre⟩ | ⟨l₁, rfl, hl₁⟩
  · exact .inl ⟨by simp; omega, hpre.trans (List.prefix_append p₁ p₂)⟩
  · rcases hf₂ l₁ hl₁ with ⟨hlt₂, hpre₂⟩ | ⟨l₂, rfl, hl₂⟩
    · exact .inl ⟨by simp; omega, (List.prefix_append_right_inj p₁).mpr hpre₂⟩
    · exact .inr ⟨l₂, by simp [List.append_assoc], hl₂⟩

/-- Single deterministic step segment. -/
theorem bigDetSeg_step (B : BigNTM) (extG : B.Trans → Option Bool) (isRD : B.Trans → Bool)
    {c₁ c₂ : BigCfg B} {q' : B.Q} {a' : B.Sym} {mv : OneMove}
    (htr : B.trans c₁.state (c₁.tape c₁.head) = [(q', a', mv)])
    (hstep : B.stepCfg c₁ q' a' mv = c₂) :
    let tr : B.Trans := (c₁.state, c₁.tape c₁.head, q', a', mv)
    BigDetSeg B extG isRD c₁ c₂ 1 (extG tr).toList (if isRD tr then 1 else 0) := by
  intro tr
  refine ⟨[tr], le_rfl, ?_, ?_, ⟨rfl, rfl, by rw [htr]; simp, trivial⟩, hstep, ?_⟩
  · cases h : extG tr <;> simp [h]
  · cases h : isRD tr <;> simp [h]
  · intro l hl
    cases l with
    | nil => exact .inl ⟨by simp, List.nil_prefix⟩
    | cons t rest =>
      rcases t with ⟨q0, a0, q1, a1, mv1⟩
      obtain ⟨hq, ha, hmem, hrest⟩ := hl
      subst hq ha
      rw [htr] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact .inr ⟨rest, rfl, hstep ▸ hrest⟩

/-- Single plain (untagged) deterministic step segment. -/
theorem bigDetSeg_step_plain (B : BigNTM) (extG : B.Trans → Option Bool)
    (isRD : B.Trans → Bool) {c₁ c₂ : BigCfg B} {q' : B.Q} {a' : B.Sym} {mv : OneMove}
    (htr : B.trans c₁.state (c₁.tape c₁.head) = [(q', a', mv)])
    (hstep : B.stepCfg c₁ q' a' mv = c₂)
    (hg : extG (c₁.state, c₁.tape c₁.head, q', a', mv) = none)
    (hr : isRD (c₁.state, c₁.tape c₁.head, q', a', mv) = false) :
    BigDetSeg B extG isRD c₁ c₂ 1 [] 0 := by
  simpa [hg, hr] using bigDetSeg_step B extG isRD htr hstep

/-- Iterating a plain deterministic step `n` times. -/
theorem bigDetSeg_loop (B : BigNTM) (extG : B.Trans → Option Bool) (isRD : B.Trans → Bool)
    (f : ℕ → BigCfg B) (n stepBound : ℕ)
    (hstep : ∀ i < n, BigDetSeg B extG isRD (f i) (f (i + 1)) stepBound [] 0) :
    BigDetSeg B extG isRD (f 0) (f n) (n * stepBound) [] 0 := by
  induction n with
  | zero => simpa using bigDetSeg_refl B extG isRD (f 0)
  | succ n ih =>
    have h1 := ih (fun i hi => hstep i (by omega))
    have h2 := hstep n (Nat.lt_succ_self n)
    simpa [Nat.succ_mul] using bigDetSeg_trans h1 h2

/-! ### Output Buffer, Folded-Tape Arithmetic, and Base-`b` Odometer Arithmetic -/

/-- Truncated output buffer distinguishing `[]`, `[b]`, and length `≥ 2`. -/
inductive OutBuf where
  | empty
  | one (b : Bool)
  | multi
  deriving DecidableEq

instance : Fintype OutBuf :=
  Fintype.ofEquiv (Unit ⊕ Bool ⊕ Unit)
    { toFun
        | .inl () => .empty
        | .inr (.inl b) => .one b
        | .inr (.inr ()) => .multi
      invFun
        | .empty => .inl ()
        | .one b => .inr (.inl b)
        | .multi => .inr (.inr ())
      left_inv := fun x => by rcases x with ⟨⟩ | b | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Append an optional emitted bit to an `OutBuf`. -/
@[expose] def OutBuf.push : OutBuf → Option Bool → OutBuf
  | o, none => o
  | .empty, some b => .one b
  | _, some _ => .multi

/-- Summarize a list of output bits as an `OutBuf`. -/
@[expose] def OutBuf.ofList : List Bool → OutBuf
  | [] => .empty
  | [b] => .one b
  | _ :: _ :: _ => .multi

@[simp] theorem OutBuf.ofList_nil : OutBuf.ofList [] = .empty := rfl
@[simp] theorem OutBuf.ofList_singleton (b : Bool) : OutBuf.ofList [b] = .one b := rfl
@[simp] theorem OutBuf.ofList_cons_cons (a b : Bool) (l : List Bool) :
    OutBuf.ofList (a :: b :: l) = .multi := rfl

/-- Appending an optional bit matches `OutBuf.push`. -/
theorem outBuf_ofList_append_opt (l : List Bool) (o : Option Bool) :
    OutBuf.ofList (l ++ o.toList) = (OutBuf.ofList l).push o := by
  cases o with
  | none => simp [OutBuf.push]
  | some b =>
    cases l with
    | nil => rfl
    | cons a l' => cases l' <;> rfl

/-- `OutBuf.ofList l = .one true` iff `l = [true]`. -/
theorem outBuf_ofList_eq_one_true_iff (l : List Bool) :
    OutBuf.ofList l = .one true ↔ l = [true] := by
  cases l with
  | nil => simp [OutBuf.ofList]
  | cons a l' =>
    cases l' with
    | nil => simp [OutBuf.ofList]
    | cons b l'' => simp [OutBuf.ofList]

/-- Folded nonnegative tape cell index of an integer tape position. -/
@[expose] def cellOfInt (z : ℤ) : ℕ :=
  if 0 ≤ z then z.toNat else (-z - 1).toNat

@[simp] theorem cellOfInt_zero : cellOfInt 0 = 0 := rfl

theorem cellOfInt_add_sign_le (z : ℤ) (mv : SignType) :
    cellOfInt (z + mv.cast) ≤ cellOfInt z + 1 := by
  by_cases h1 : 0 ≤ z + mv.cast <;> by_cases h2 : 0 ≤ z <;>
    simp only [cellOfInt, h1, h2, ↓reduceIte] <;>
    cases mv <;> simp only [SignType.cast] at h1 ⊢ <;> omega

/-- Whether a work-tape head move steps inward (`i → i - 1`) on the folded tape. -/
@[expose] def needsBwd (z : ℤ) (mv : SignType) : Bool :=
  (decide (0 < z) && decide (mv = .neg)) || (decide (z < -1) && decide (mv = .pos))

@[simp] theorem needsBwd_zero (z : ℤ) : needsBwd z 0 = false := by unfold needsBwd; simp
@[simp] theorem needsBwd_neg (z : ℤ) : needsBwd z (-1) = decide (0 < z) := by unfold needsBwd; simp
@[simp] theorem needsBwd_pos (z : ℤ) : needsBwd z 1 = decide (z < -1) := by unfold needsBwd; simp

theorem needsBwd_eq_true_iff (z : ℤ) (mv : SignType) :
    needsBwd z mv = true ↔ (0 < z ∧ mv = .neg) ∨ (z < -1 ∧ mv = .pos) := by
  unfold needsBwd; simp

/-- Nonnegative integers fold to themselves. -/
theorem cellOfInt_ofNat (n : ℕ) : cellOfInt (n : ℤ) = n := by
  simp [cellOfInt]

/-- Negative integers `-(n + 1)` fold to `n`. -/
theorem cellOfInt_neg_sub_one (n : ℕ) : cellOfInt (-(n : ℤ) - 1) = n := by
  simp only [cellOfInt, show ¬ (0 : ℤ) ≤ -(n : ℤ) - 1 by omega, ↓reduceIte]
  omega

/-- Folded cell index is at most `|z|`. -/
theorem cellOfInt_le_natAbs (z : ℤ) : cellOfInt z ≤ z.natAbs := by
  dsimp only [cellOfInt]; split_ifs <;> omega

/-- `|z|` is at most `cellOfInt z + 1`. -/
theorem natAbs_le_cellOfInt_add_one (z : ℤ) : z.natAbs ≤ cellOfInt z + 1 := by
  dsimp only [cellOfInt]; split_ifs <;> omega

/-- Recover an integer from its sign and folded cell index. -/
theorem int_eq_cellOfInt (z : ℤ) :
    (0 ≤ z ∧ z = (cellOfInt z : ℤ)) ∨ (z < 0 ∧ z = -(cellOfInt z : ℤ) - 1) := by
  by_cases h : 0 ≤ z
  · left; exact ⟨h, by simp [cellOfInt, h]⟩
  · right; refine ⟨by omega, ?_⟩; simp only [cellOfInt, h, ↓reduceIte]; omega

/-- The `j`-th base-`base` digit of `m`. -/
@[expose] def odoDigit (base m : ℕ) (j : ℕ) : ℕ :=
  (m / base ^ j) % base

/-- Each base-`base` digit is strictly less than `base`. -/
theorem odoDigit_lt {base : ℕ} (hb : 0 < base) (m j : ℕ) :
    odoDigit base m j < base :=
  Nat.mod_lt _ hb

/-- Every digit of `0` is `0`. -/
theorem odoDigit_zero (base j : ℕ) : odoDigit base 0 j = 0 := by
  simp [odoDigit]

/-- Incrementing below `base ^ d` finds a least non-maximal digit. -/
theorem exists_lt_of_add_one_lt_pow {base d m : ℕ} (hb : 0 < base)
    (hm : m + 1 < base ^ d) :
    ∃ j0 < d, (∀ j < j0, odoDigit base m j = base - 1) ∧ odoDigit base m j0 + 1 < base := by
  induction d generalizing m with
  | zero => simp at hm
  | succ d ih =>
    by_cases h0 : m % base + 1 < base
    · exact ⟨0, Nat.succ_pos d, fun j hj => by omega, by simpa [odoDigit] using h0⟩
    · have hmod : m % base = base - 1 := by have := Nat.mod_lt m hb; omega
      have hdiv : m / base + 1 < base ^ d := by
        have hEq : base * (m / base) + m % base = m := Nat.div_add_mod m base
        rw [pow_succ'] at hm
        nlinarith
      obtain ⟨j0, hj0, hlow, hlt⟩ := ih hdiv
      refine ⟨j0 + 1, by omega, fun j hj => ?_, ?_⟩
      · cases j with
        | zero => simpa [odoDigit] using hmod
        | succ j' =>
          have := hlow j' (by omega)
          simpa [odoDigit, pow_succ', Nat.div_div_eq_div_mul] using this
      · simpa [odoDigit, pow_succ', Nat.div_div_eq_div_mul] using hlt

/-- At `base ^ d - 1`, every digit equals `base - 1`. -/
theorem odoDigit_all_max_of_add_one_eq_pow {base d m : ℕ} (hb : 0 < base)
    (hm : m + 1 = base ^ d) (j : ℕ) (hj : j < d) :
    odoDigit base m j = base - 1 := by
  induction d generalizing m j with
  | zero => omega
  | succ d ih =>
    have hpow : base ^ (d + 1) = base * base ^ d := pow_succ' base d
    have hpos : 0 < base ^ d := Nat.pow_pos hb
    have hge : base ≤ base * base ^ d := Nat.le_mul_of_pos_right base hpos
    have hmod : m % base = base - 1 := by
      have : m = base * (base ^ d - 1) + (base - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]; omega
      rw [this, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv : m / base + 1 = base ^ d := by
      have hEq : base * (m / base) + m % base = m := Nat.div_add_mod m base
      have hmul : base * (m / base + 1) = base * base ^ d := by rw [Nat.mul_add, mul_one]; omega
      exact Nat.eq_of_mul_eq_mul_left hb hmul
    cases j with
    | zero => simpa [odoDigit] using hmod
    | succ j' =>
      simpa [odoDigit, pow_succ', Nat.div_div_eq_div_mul] using ih hdiv j' (by omega)

/-- Base-`base` digit update formula for `m + 1`. -/
theorem odoDigit_add_one {base m j0 : ℕ} (hb : 0 < base)
    (hlow : ∀ j < j0, odoDigit base m j = base - 1)
    (hlt : odoDigit base m j0 + 1 < base) (j : ℕ) :
    odoDigit base (m + 1) j =
      if j < j0 then 0 else if j = j0 then odoDigit base m j0 + 1 else odoDigit base m j := by
  induction j0 generalizing m j with
  | zero =>
    have h0 : m % base + 1 < base := by simpa [odoDigit] using hlt
    have hq : (m + 1) / base = m / base := by
      have hEq := Nat.div_add_mod m base
      have h1 : m + 1 = base * (m / base) + (m % base + 1) := by omega
      rw [h1, Nat.mul_add_div hb, Nat.div_eq_of_lt h0, add_zero]
    cases j with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, odoDigit, pow_zero, Nat.div_one]
      have hEq := Nat.div_add_mod m base
      have h1 : m + 1 = base * (m / base) + (m % base + 1) := by omega
      rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j' =>
      simp only [Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceIte, odoDigit, pow_succ',
        ← Nat.div_div_eq_div_mul, hq]
  | succ j0 ih =>
    have hmod : m % base = base - 1 := by simpa [odoDigit] using hlow 0 (Nat.succ_pos _)
    have hq : (m + 1) / base = m / base + 1 := by
      have hEq := Nat.div_add_mod m base
      have h1 : m + 1 = base * (m / base + 1) := by rw [Nat.mul_add, mul_one]; omega
      rw [h1, Nat.mul_div_cancel_left _ hb]
    cases j with
    | zero =>
      simp only [Nat.succ_pos, ↓reduceIte, odoDigit, pow_zero, Nat.div_one]
      have hEq := Nat.div_add_mod m base
      have h1 : m + 1 = base * (m / base + 1) := by rw [Nat.mul_add, mul_one]; omega
      rw [h1, Nat.mul_mod_right]
    | succ j' =>
      have hlow' : ∀ i < j0, odoDigit base (m / base) i = base - 1 := fun i hi => by
        simpa [odoDigit, pow_succ', ← Nat.div_div_eq_div_mul] using hlow (i + 1) (by omega)
      have hlt' : odoDigit base (m / base) j0 + 1 < base := by
        simpa [odoDigit, pow_succ', ← Nat.div_div_eq_div_mul] using hlt
      have hrec := ih hlow' hlt' j'
      have hL : odoDigit base (m + 1) (j' + 1) = odoDigit base (m / base + 1) j' := by
        simp [odoDigit, pow_succ', ← Nat.div_div_eq_div_mul, hq]
      rw [hL, hrec]
      by_cases h1 : j' < j0
      · simp [h1, show j' + 1 < j0 + 1 by omega]
      · by_cases h2 : j' = j0
        · subst h2
          simp [odoDigit, pow_succ', ← Nat.div_div_eq_div_mul]
        · simp [h1, h2, show ¬ j' + 1 < j0 + 1 by omega,
            odoDigit, pow_succ', ← Nat.div_div_eq_div_mul]

/-! ### Simulator Alphabet, States, and Transition Function -/

/-- Single tape cell of the folded `MultiTapeTM` simulator (`k` work tapes, `d` odometer digits). -/
@[ext] structure SimCell (k d : ℕ) where
  /-- Whether this cell lies in the active initialized prefix. -/
  inited : Bool
  /-- Original input bit at this cell. -/
  orig : Option Bool
  /-- Whether `orig` has been copied into `simIn` during Phase 1. -/
  copied : Bool
  /-- Marker for the odometer base endpoint `|x| + 1`. -/
  odoEnd : Bool
  /-- Odometer digit indicators. -/
  odo : Fin d → Bool
  /-- Simulated `MultiTapeTM` input tape bit. -/
  simIn : Option Bool
  /-- Input boundary tag (`0` inner, `1` left boundary, `2` right boundary). -/
  simInMark : Fin 3
  /-- Simulated input head indicator. -/
  simInHead : Bool
  /-- Folded nonnegative work-tape half `z = +i`. -/
  workPos : Fin k → Option Bool
  /-- Folded negative work-tape half `z = -(i + 1)`. -/
  workNeg : Fin k → Option Bool
  /-- Folded work-tape head indicator (`some true` for `+i`, `some false` for `-(i + 1)`). -/
  workHead : Fin k → Option Bool

/-- Canonical product equivalence for `SimCell`. -/
def simCellEquiv (k d : ℕ) :
    SimCell k d ≃
      (Bool × Option Bool × Bool × Bool) ×
      ((Fin d → Bool) × Option Bool × Fin 3 × Bool) ×
      ((Fin k → Option Bool) × (Fin k → Option Bool) × (Fin k → Option Bool)) where
  toFun c :=
    ((c.inited, c.orig, c.copied, c.odoEnd),
     (c.odo, c.simIn, c.simInMark, c.simInHead),
     (c.workPos, c.workNeg, c.workHead))
  invFun t :=
    ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2,
     t.2.1.1, t.2.1.2.1, t.2.1.2.2.1, t.2.1.2.2.2,
     t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance (k d : ℕ) : Fintype (SimCell k d) :=
  Fintype.ofEquiv _ (simCellEquiv k d).symm

instance (k d : ℕ) : DecidableEq (SimCell k d) :=
  (simCellEquiv k d).decidableEq

/-- Default blank simulator tape cell. -/
@[expose, simps] def blankSimCell (k d : ℕ) : SimCell k d where
  inited := false
  orig := none
  copied := false
  odoEnd := false
  odo := fun _ => false
  simIn := none
  simInMark := 0
  simInHead := false
  workPos := fun _ => none
  workNeg := fun _ => none
  workHead := fun _ => none

/-- Finite control state of the verifier-simulating `BigNTM`. -/
inductive SimState (k d : ℕ) (State : Type) where
  | p1Start
  | p1ScanOrig
  | p1RewOrig
  | p1MarkOdoEnd
  | p1SeekFrameEnd
  | p1RewToGuess
  | p2Choice
  | p2AppendRew
  | p2FinishSeek
  | p2SetHeadRew
  | p2SetHead
  | loopForever
  | roundDone
  | clearScan
  | clearRew
  | incOrigScan
  | incOrigRew
  | halt
  | p1SeekEnd (b : Bool)
  | p1WriteBit (b : Bool)
  | p2OdoDoneRew (b : Bool)
  | p2SeekAppend (b : Bool)
  | guessWrite (b : Bool)
  | p2OdoFind (j : Fin d) (b : Bool)
  | p2OdoSet (j : Fin d) (b : Bool)
  | p2OdoCarryRew (j : Fin d) (b : Bool)
  | simRead (q : State) (inS : Option Bool) (wS : Fin k → Option Bool) (out : OutBuf)
  | simRewToUpd (act : Action k Bool State) (out : OutBuf)
  | simFwd (act : Action k Bool State) (out : OutBuf) (inC inL : Bool)
      (wC : Fin k → Option Bool) (wL : Fin k → Bool)
  | simBwd (nextQ : Option State) (out : OutBuf) (inL inC : Bool)
      (wL : Fin k → Bool) (wC : Fin k → Option Bool)

/-- Sum-and-product representation of `SimState`. -/
abbrev SimStateRep (k d : ℕ) (State : Type) :=
  Fin 18 ⊕ (Fin 5 × Bool) ⊕ (Fin 3 × Fin d × Bool) ⊕
  (State × Option Bool × (Fin k → Option Bool) × OutBuf) ⊕
  (Action k Bool State × OutBuf) ⊕
  (Action k Bool State × OutBuf × Bool × Bool × (Fin k → Option Bool) × (Fin k → Bool)) ⊕
  (Option State × OutBuf × Bool × Bool × (Fin k → Bool) × (Fin k → Option Bool))

/-- Canonical equivalence between `SimState` and `SimStateRep`. -/
def simStateEquiv (k d : ℕ) (State : Type) :
    SimState k d State ≃ SimStateRep k d State where
  toFun
    | .p1Start => .inl 0
    | .p1ScanOrig => .inl 1
    | .p1RewOrig => .inl 2
    | .p1MarkOdoEnd => .inl 3
    | .p1SeekFrameEnd => .inl 4
    | .p1RewToGuess => .inl 5
    | .p2Choice => .inl 6
    | .p2AppendRew => .inl 7
    | .p2FinishSeek => .inl 8
    | .p2SetHeadRew => .inl 9
    | .p2SetHead => .inl 10
    | .loopForever => .inl 11
    | .roundDone => .inl 12
    | .clearScan => .inl 13
    | .clearRew => .inl 14
    | .incOrigScan => .inl 15
    | .incOrigRew => .inl 16
    | .halt => .inl 17
    | .p1SeekEnd b => .inr (.inl (0, b))
    | .p1WriteBit b => .inr (.inl (1, b))
    | .p2OdoDoneRew b => .inr (.inl (2, b))
    | .p2SeekAppend b => .inr (.inl (3, b))
    | .guessWrite b => .inr (.inl (4, b))
    | .p2OdoFind j b => .inr (.inr (.inl (0, j, b)))
    | .p2OdoSet j b => .inr (.inr (.inl (1, j, b)))
    | .p2OdoCarryRew j b => .inr (.inr (.inl (2, j, b)))
    | .simRead q i w o => .inr (.inr (.inr (.inl (q, i, w, o))))
    | .simRewToUpd a o => .inr (.inr (.inr (.inr (.inl (a, o)))))
    | .simFwd a o ic il wc wl => .inr (.inr (.inr (.inr (.inr (.inl (a, o, ic, il, wc, wl))))))
    | .simBwd nq o il ic wl wc =>
      .inr (.inr (.inr (.inr (.inr (.inr (nq, o, il, ic, wl, wc))))))
  invFun
    | .inl i =>
      match i.val with
      | 0 => .p1Start
      | 1 => .p1ScanOrig
      | 2 => .p1RewOrig
      | 3 => .p1MarkOdoEnd
      | 4 => .p1SeekFrameEnd
      | 5 => .p1RewToGuess
      | 6 => .p2Choice
      | 7 => .p2AppendRew
      | 8 => .p2FinishSeek
      | 9 => .p2SetHeadRew
      | 10 => .p2SetHead
      | 11 => .loopForever
      | 12 => .roundDone
      | 13 => .clearScan
      | 14 => .clearRew
      | 15 => .incOrigScan
      | 16 => .incOrigRew
      | _ => .halt
    | .inr (.inl (i, b)) =>
      match i.val with
      | 0 => .p1SeekEnd b
      | 1 => .p1WriteBit b
      | 2 => .p2OdoDoneRew b
      | 3 => .p2SeekAppend b
      | _ => .guessWrite b
    | .inr (.inr (.inl (i, j, b))) =>
      match i.val with
      | 0 => .p2OdoFind j b
      | 1 => .p2OdoSet j b
      | _ => .p2OdoCarryRew j b
    | .inr (.inr (.inr (.inl (q, i, w, o)))) => .simRead q i w o
    | .inr (.inr (.inr (.inr (.inl (a, o))))) => .simRewToUpd a o
    | .inr (.inr (.inr (.inr (.inr (.inl (a, o, ic, il, wc, wl)))))) =>
      .simFwd a o ic il wc wl
    | .inr (.inr (.inr (.inr (.inr (.inr (nq, o, il, ic, wl, wc)))))) =>
      .simBwd nq o il ic wl wc
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun r => by
    rcases r with i | ⟨i, b⟩ | ⟨i, j, b⟩ | ⟨q, i, w, o⟩ | ⟨a, o⟩ |
      ⟨a, o, ic, il, wc, wl⟩ | ⟨nq, o, il, ic, wl, wc⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl

instance (k d : ℕ) (State : Type) [Fintype State] : Fintype (SimState k d State) := by
  let eSign : SignType ≃ Fin 3 :=
    { toFun := fun | .zero => 0 | .neg => 1 | .pos => 2
      invFun := fun i => match i.val with | 0 => .zero | 1 => .neg | _ => .pos
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let _ : Fintype SignType := Fintype.ofEquiv (Fin 3) eSign.symm
  let eAct : Action k Bool State ≃
      SignType × (Fin k → Option (Option Bool) × SignType) × Option Bool × Option State :=
    { toFun := fun a => (a.inputTape, a.workTapes, a.output, a.state)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Fintype (Action k Bool State) := Fintype.ofEquiv _ eAct.symm
  exact Fintype.ofEquiv _ (simStateEquiv k d State).symm

instance (k d : ℕ) (State : Type) [DecidableEq State] : DecidableEq (SimState k d State) := by
  let _ : DecidableEq SignType := fun x y => by
    cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
  let _ : DecidableEq (Fin k → Option (Option Bool) × SignType) := fun f g =>
    decidable_of_iff (∀ i, f i = g i) funext_iff.symm
  let hAct : DecidableEq (Action k Bool State) := fun x y =>
    decidable_of_iff (x.inputTape = y.inputTape ∧ x.workTapes = y.workTapes ∧
      x.output = y.output ∧ x.state = y.state) (by cases x; cases y; simp)
  let hFB : DecidableEq (Fin k → Bool) := fun f g =>
    decidable_of_iff (∀ i, f i = g i) funext_iff.symm
  let hFOB : DecidableEq (Fin k → Option Bool) := fun f g =>
    decidable_of_iff (∀ i, f i = g i) funext_iff.symm
  have hRep : DecidableEq (SimStateRep k d State) := by
    dsimp only [SimStateRep]
    exact @instDecidableEqSum _ _ (instDecidableEqFin 18) <|
      @instDecidableEqSum _ _ (@instDecidableEqProd _ _ (instDecidableEqFin 5) inferInstance) <|
      @instDecidableEqSum _ _ (@instDecidableEqProd _ _ (instDecidableEqFin 3)
        (@instDecidableEqProd _ _ (instDecidableEqFin d) inferInstance)) <|
      @instDecidableEqSum _ _ (@instDecidableEqProd _ _ inferInstance
        (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ hFOB inferInstance))) <|
      @instDecidableEqSum _ _ (@instDecidableEqProd _ _ hAct inferInstance) <|
      @instDecidableEqSum _ _ (@instDecidableEqProd _ _ hAct
        (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance
          (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ hFOB hFB))))) <|
      @instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance
        (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance
          (@instDecidableEqProd _ _ hFB hFOB))))
  exact @Equiv.decidableEq _ _ (simStateEquiv k d State) hRep

/-- Forward-pass single-cell update during a simulated `MultiTapeTM` step. -/
@[expose] def updFwdCell {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    SimCell k d × Bool × Bool × (Fin k → Option Bool) × (Fin k → Bool) :=
  let inHead' :=
    if c.simInHead then
      match act.inputTape with
      | .pos => if c.simInMark = 2 then true else inC
      | _ => true
    else inC
  let inC' := c.simInHead && decide (act.inputTape = .pos) && decide (c.simInMark ≠ 2)
  let inL' := inL || (c.simInHead && decide (act.inputTape = .neg) && decide (c.simInMark ≠ 1))
  let workPos' : Fin k → Option Bool := fun t =>
    if c.workHead t = some true then (act.workTapes t).1.getD (c.workPos t) else c.workPos t
  let workNeg' : Fin k → Option Bool := fun t =>
    if c.workHead t = some false then (act.workTapes t).1.getD (c.workNeg t) else c.workNeg t
  let workHead' : Fin k → Option Bool := fun t =>
    match c.workHead t with
    | some true =>
      match (act.workTapes t).2 with
      | .zero => some true
      | .pos => wC t
      | .neg => if c.simInMark = 1 then some false else some true
    | some false =>
      match (act.workTapes t).2 with
      | .zero => some false
      | .neg => wC t
      | .pos => if c.simInMark = 1 then some true else some false
    | none => wC t
  let wC' : Fin k → Option Bool := fun t =>
    match c.workHead t, (act.workTapes t).2 with
    | some true, .pos => some true
    | some false, .neg => some false
    | _, _ => none
  let wL' : Fin k → Bool := fun t =>
    wL t || match c.workHead t, (act.workTapes t).2 with
      | some true, .neg => decide (c.simInMark ≠ 1)
      | some false, .pos => decide (c.simInMark ≠ 1)
      | _, _ => false
  ({ c with
      inited := true, simInHead := inHead', workPos := workPos',
      workNeg := workNeg', workHead := workHead' }, inC', inL', wC', wL')

theorem updFwdCell_fst_inited {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.inited = true := rfl
theorem updFwdCell_fst_orig {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.orig = c.orig := rfl
theorem updFwdCell_fst_copied {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.copied = c.copied := rfl
theorem updFwdCell_fst_odoEnd {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.odoEnd = c.odoEnd := rfl
theorem updFwdCell_fst_odo {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.odo = c.odo := rfl
theorem updFwdCell_fst_simIn {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.simIn = c.simIn := rfl
theorem updFwdCell_fst_simInMark {k d : ℕ} {State : Type} (act : Action k Bool State)
    (c : SimCell k d) (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.simInMark = c.simInMark := rfl
theorem updFwdCell_fst_simInHead {k d : ℕ} {State : Type} (act : Action k Bool State)
    (c : SimCell k d) (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.simInHead =
      if c.simInHead then
        match act.inputTape with
        | .pos => if c.simInMark = 2 then true else inC
        | _ => true
      else inC := rfl
theorem updFwdCell_fst_workPos {k d : ℕ} {State : Type} (act : Action k Bool State)
    (c : SimCell k d) (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.workPos = fun t =>
      if c.workHead t = some true then (act.workTapes t).1.getD (c.workPos t)
      else c.workPos t := rfl
theorem updFwdCell_fst_workNeg {k d : ℕ} {State : Type} (act : Action k Bool State)
    (c : SimCell k d) (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.workNeg = fun t =>
      if c.workHead t = some false then (act.workTapes t).1.getD (c.workNeg t)
      else c.workNeg t := rfl
theorem updFwdCell_fst_workHead {k d : ℕ} {State : Type} (act : Action k Bool State)
    (c : SimCell k d) (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).1.workHead = fun t =>
      match c.workHead t with
      | some true =>
        match (act.workTapes t).2 with
        | .zero => some true
        | .pos => wC t
        | .neg => if c.simInMark = 1 then some false else some true
      | some false =>
        match (act.workTapes t).2 with
        | .zero => some false
        | .neg => wC t
        | .pos => if c.simInMark = 1 then some true else some false
      | none => wC t := rfl
theorem updFwdCell_snd_inC {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).2.1 =
      (c.simInHead && decide (act.inputTape = .pos) && decide (c.simInMark ≠ 2)) := rfl
theorem updFwdCell_snd_inL {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).2.2.1 =
      (inL || (c.simInHead && decide (act.inputTape = .neg) && decide (c.simInMark ≠ 1))) := rfl
theorem updFwdCell_snd_wC {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).2.2.2.1 = fun t =>
      match c.workHead t, (act.workTapes t).2 with
      | some true, .pos => some true
      | some false, .neg => some false
      | _, _ => none := rfl
theorem updFwdCell_snd_wL {k d : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k d)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) :
    (updFwdCell act c inC inL wC wL).2.2.2.2 = fun t =>
      wL t || match c.workHead t, (act.workTapes t).2 with
        | some true, .neg => decide (c.simInMark ≠ 1)
        | some false, .pos => decide (c.simInMark ≠ 1)
        | _, _ => false := rfl

/-- Backward-pass single-cell update during a simulated `MultiTapeTM` step. -/
@[expose] def updBwdCell {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    SimCell k d × Bool × Bool × (Fin k → Bool) × (Fin k → Option Bool) :=
  let takeIn := inL && c.simInHead
  let inHead' := if takeIn then false else if inC then true else c.simInHead
  let inL' := if takeIn then false else inL
  let inC' := takeIn
  let takeW : Fin k → Bool := fun t => wL t && (c.workHead t).isSome
  let workHead' : Fin k → Option Bool := fun t =>
    if takeW t then none else match wC t with | some s => some s | none => c.workHead t
  let wL' : Fin k → Bool := fun t => if takeW t then false else wL t
  let wC' : Fin k → Option Bool := fun t => if takeW t then c.workHead t else none
  ({ c with simInHead := inHead', workHead := workHead' }, inL', inC', wL', wC')

theorem updBwdCell_fst_inited {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.inited = c.inited := rfl
theorem updBwdCell_fst_orig {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.orig = c.orig := rfl
theorem updBwdCell_fst_copied {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.copied = c.copied := rfl
theorem updBwdCell_fst_odoEnd {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.odoEnd = c.odoEnd := rfl
theorem updBwdCell_fst_odo {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.odo = c.odo := rfl
theorem updBwdCell_fst_simIn {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.simIn = c.simIn := rfl
theorem updBwdCell_fst_simInMark {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.simInMark = c.simInMark := rfl
theorem updBwdCell_fst_simInHead {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.simInHead =
      if (inL && c.simInHead) = true then false else if inC = true then true else c.simInHead := rfl
theorem updBwdCell_fst_workPos {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.workPos = c.workPos := rfl
theorem updBwdCell_fst_workNeg {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.workNeg = c.workNeg := rfl
theorem updBwdCell_fst_workHead {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).1.workHead = fun t =>
      if (wL t && (c.workHead t).isSome) = true then none
      else match wC t with | some s => some s | none => c.workHead t := rfl
theorem updBwdCell_snd_inL {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).2.1 = if (inL && c.simInHead) = true then false else inL := rfl
theorem updBwdCell_snd_inC {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).2.2.1 = (inL && c.simInHead) := rfl
theorem updBwdCell_snd_wL {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).2.2.2.1 = fun t =>
      if (wL t && (c.workHead t).isSome) = true then false else wL t := rfl
theorem updBwdCell_snd_wC {k d : ℕ} (c : SimCell k d) (inL inC : Bool)
    (wL : Fin k → Bool) (wC : Fin k → Option Bool) :
    (updBwdCell c inL inC wL wC).2.2.2.2 = fun t =>
      if (wL t && (c.workHead t).isSome) = true then c.workHead t else none := rfl

/-- Nondeterministic transition function of the verifier-simulating `BigNTM`. -/
@[expose] noncomputable def simTrans {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (q : SimState k d State) (c : SimCell k d) :
    List (SimState k d State × SimCell k d × OneMove) :=
  match q with
  | .p1Start =>
    [(.p1ScanOrig, { c with
        inited := true, simInMark := 1, odo := fun _ => true,
        workHead := fun _ => some true }, .stay)]
  | .p1ScanOrig =>
    match c.orig with
    | some b =>
      if c.copied then [(.p1ScanOrig, c, .right)]
      else [(.p1SeekEnd b, { c with copied := true }, .right)]
    | none => [(.p1MarkOdoEnd, c, .right)]
  | .p1SeekEnd b =>
    if c.inited then [(.p1SeekEnd b, c, .right)]
    else [(.p1WriteBit b, { c with inited := true, simIn := some true }, .right)]
  | .p1WriteBit b =>
    [(.p1RewOrig, { c with inited := true, simIn := some b }, .left)]
  | .p1RewOrig =>
    if c.simInMark = 1 then [(.p1ScanOrig, c, .stay)] else [(.p1RewOrig, c, .left)]
  | .p1MarkOdoEnd =>
    [(.p1SeekFrameEnd, { c with odoEnd := true }, .stay)]
  | .p1SeekFrameEnd =>
    if c.inited then [(.p1SeekFrameEnd, c, .right)]
    else [(.p1RewToGuess, { c with inited := true, simIn := some false }, .left)]
  | .p1RewToGuess =>
    if c.simInMark = 1 then [(.p2Choice, c, .stay)] else [(.p1RewToGuess, c, .left)]
  | .p2Choice =>
    [(.p2FinishSeek, c, .right),
     (.p2OdoFind ⟨0, hd⟩ false, c, .stay),
     (.p2OdoFind ⟨0, hd⟩ true, c, .stay)]
  | .p2OdoFind j b =>
    if c.odo j then
      let cClr := { c with odo := Function.update c.odo j false }
      if c.odoEnd then [(.p2OdoCarryRew j b, cClr, .left)]
      else [(.p2OdoSet j b, cClr, .right)]
    else [(.p2OdoFind j b, c, .right)]
  | .p2OdoSet j b =>
    [(.p2OdoDoneRew b, { c with odo := Function.update c.odo j true }, .left)]
  | .p2OdoDoneRew b =>
    if c.simInMark = 1 then [(.p2SeekAppend b, c, .stay)] else [(.p2OdoDoneRew b, c, .left)]
  | .p2OdoCarryRew j b =>
    if c.simInMark = 1 then
      let c' := { c with odo := Function.update c.odo j true }
      if h : j.val + 1 < d then [(.p2OdoFind ⟨j.val + 1, h⟩ b, c', .stay)]
      else [(.p2FinishSeek, c', .right)]
    else [(.p2OdoCarryRew j b, c, .left)]
  | .p2SeekAppend b =>
    if c.inited then [(.p2SeekAppend b, c, .right)] else [(.guessWrite b, c, .stay)]
  | .guessWrite b =>
    [(.p2AppendRew, { c with inited := true, simIn := some b }, .left)]
  | .p2AppendRew =>
    if c.simInMark = 1 then [(.p2Choice, c, .stay)] else [(.p2AppendRew, c, .left)]
  | .p2FinishSeek =>
    if c.inited then [(.p2FinishSeek, c, .right)]
    else [(.p2SetHeadRew, { c with inited := true, simInMark := 2 }, .left)]
  | .p2SetHeadRew =>
    if c.simInMark = 1 then [(.p2SetHead, c, .right)] else [(.p2SetHeadRew, c, .left)]
  | .p2SetHead =>
    [(.simRead tm.q₀ none (fun _ => none) .empty, { c with simInHead := true }, .left)]
  | .simRead qs inS wS out =>
    if c.inited then
      let inS' := if c.simInHead then c.simIn else inS
      let wS' : Fin k → Option Bool := fun t =>
        match c.workHead t with
        | some true => c.workPos t
        | some false => c.workNeg t
        | none => wS t
      [(.simRead qs inS' wS' out, c, .right)]
    else
      let act := tm.tr qs inS wS
      [(.simRewToUpd act (out.push act.output), c, .left)]
  | .simRewToUpd act out =>
    if c.simInMark =
      1 then [(.simFwd act out false false (fun _ => none) (fun _ => false), c, .stay)]
    else [(.simRewToUpd act out, c, .left)]
  | .simFwd act out inC inL wC wL =>
    let (c', inC', inL', wC', wL') := updFwdCell act c inC inL wC wL
    if c.inited then [(.simFwd act out inC' inL' wC' wL', c', .right)]
    else [(.simBwd act.state out inL' false wL' (fun _ => none), c', .left)]
  | .simBwd nextQ out inL inC wL wC =>
    let (c', inL', inC', wL', wC') := updBwdCell c inL inC wL wC
    if c.simInMark = 1 then
      match nextQ with
      | some q' => [(.simRead q' none (fun _ => none) out, c', .stay)]
      | none =>
        if out = .one true then
          if loopMode then [(.roundDone, c', .stay)] else [(.loopForever, c', .stay)]
        else [(.halt, c', .stay)]
    else [(.simBwd nextQ out inL' inC' wL' wC', c', .left)]
  | .loopForever => [(.loopForever, c, .stay)]
  | .roundDone =>
    [(.clearScan, { blankSimCell k d with orig := c.orig, simInMark := 1 }, .right)]
  | .clearScan =>
    if c.inited then [(.clearScan, { blankSimCell k d with orig := c.orig }, .right)]
    else [(.clearRew, c, .left)]
  | .clearRew =>
    if c.simInMark = 1 then [(.incOrigScan, c, .stay)] else [(.clearRew, c, .left)]
  | .incOrigScan =>
    match c.orig with
    | some _ => [(.incOrigScan, c, .right)]
    | none =>
      if c.simInMark = 1 then [(.p1Start, { blankSimCell k d with orig := some true }, .stay)]
      else [(.incOrigRew, { blankSimCell k d with orig := some true }, .left)]
  | .incOrigRew =>
    if c.simInMark = 1 then [(.p1Start, { blankSimCell k d with orig := c.orig }, .stay)]
    else [(.incOrigRew, c, .left)]
  | .halt => []

@[simp] theorem simTrans_p2Choice {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .p2Choice c =
      [(.p2FinishSeek, c, .right), (.p2OdoFind ⟨0, hd⟩ false, c, .stay),
       (.p2OdoFind ⟨0, hd⟩ true, c, .stay)] := rfl
@[simp] theorem simTrans_p2OdoFind {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (j : Fin d) (b : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode (.p2OdoFind j b) c =
      if c.odo j then
        let cClr := { c with odo := Function.update c.odo j false }
        if c.odoEnd then [(.p2OdoCarryRew j b, cClr, .left)]
        else [(.p2OdoSet j b, cClr, .right)]
      else [(.p2OdoFind j b, c, .right)] := rfl
@[simp] theorem simTrans_p2OdoSet {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (j : Fin d) (b : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode (.p2OdoSet j b) c =
      [(.p2OdoDoneRew b, { c with odo := Function.update c.odo j true }, .left)] := rfl
@[simp] theorem simTrans_p2OdoDoneRew {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (b : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode (.p2OdoDoneRew b) c =
      if c.simInMark = 1 then [(.p2SeekAppend b, c, .stay)]
      else [(.p2OdoDoneRew b, c, .left)] := rfl
@[simp] theorem simTrans_p2OdoCarryRew {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (j : Fin d) (b : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode (.p2OdoCarryRew j b) c =
      if c.simInMark = 1 then
        let c' := { c with odo := Function.update c.odo j true }
        if h : j.val + 1 < d then [(.p2OdoFind ⟨j.val + 1, h⟩ b, c', .stay)]
        else [(.p2FinishSeek, c', .right)]
      else [(.p2OdoCarryRew j b, c, .left)] := rfl
@[simp] theorem simTrans_p2SeekAppend {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (b : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode (.p2SeekAppend b) c =
      if c.inited then [(.p2SeekAppend b, c, .right)] else [(.guessWrite b, c, .stay)] := rfl
@[simp] theorem simTrans_guessWrite {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (b : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode (.guessWrite b) c =
      [(.p2AppendRew, { c with inited := true, simIn := some b }, .left)] := rfl
@[simp] theorem simTrans_p2AppendRew {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .p2AppendRew c =
      if c.simInMark = 1 then [(.p2Choice, c, .stay)] else [(.p2AppendRew, c, .left)] := rfl
@[simp] theorem simTrans_p2FinishSeek {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .p2FinishSeek c =
      if c.inited then [(.p2FinishSeek, c, .right)]
      else [(.p2SetHeadRew, { c with inited := true, simInMark := 2 }, .left)] := rfl
@[simp] theorem simTrans_p2SetHeadRew {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .p2SetHeadRew c =
      if c.simInMark = 1 then [(.p2SetHead, c, .right)] else [(.p2SetHeadRew, c, .left)] := rfl
@[simp] theorem simTrans_p2SetHead {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .p2SetHead c =
      [(.simRead tm.q₀ none (fun _ => none) .empty, { c with simInHead := true }, .left)] := rfl
@[simp] theorem simTrans_simRead {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (qs : State) (inS : Option Bool)
    (wS : Fin k → Option Bool) (out : OutBuf) (c : SimCell k d) :
    simTrans hd tm loopMode (.simRead qs inS wS out) c =
      if c.inited then
        let inS' := if c.simInHead then c.simIn else inS
        let wS' : Fin k → Option Bool := fun t =>
          match c.workHead t with
          | some true => c.workPos t
          | some false => c.workNeg t
          | none => wS t
        [(.simRead qs inS' wS' out, c, .right)]
      else
        let act := tm.tr qs inS wS
        [(.simRewToUpd act (out.push act.output), c, .left)] := rfl
@[simp] theorem simTrans_simRewToUpd {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (act : Action k Bool State) (out : OutBuf)
    (c : SimCell k d) :
    simTrans hd tm loopMode (.simRewToUpd act out) c =
      if c.simInMark = 1 then
        [(.simFwd act out false false (fun _ => none) (fun _ => false), c, .stay)]
      else [(.simRewToUpd act out, c, .left)] := rfl
@[simp] theorem simTrans_simFwd {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (act : Action k Bool State) (out : OutBuf)
    (inC inL : Bool) (wC : Fin k → Option Bool) (wL : Fin k → Bool) (c : SimCell k d) :
    simTrans hd tm loopMode (.simFwd act out inC inL wC wL) c =
      let res := updFwdCell act c inC inL wC wL
      if c.inited then [(.simFwd act out res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2, res.1, .right)]
      else [(.simBwd act.state out res.2.2.1 false res.2.2.2.2 (fun _ => none), res.1, .left)] :=
  rfl
@[simp] theorem simTrans_simBwd {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (nextQ : Option State) (out : OutBuf)
    (inL inC : Bool) (wL : Fin k → Bool) (wC : Fin k → Option Bool) (c : SimCell k d) :
    simTrans hd tm loopMode (.simBwd nextQ out inL inC wL wC) c =
      let res := updBwdCell c inL inC wL wC
      if c.simInMark = 1 then
        match nextQ with
        | some q' => [(.simRead q' none (fun _ => none) out, res.1, .stay)]
        | none =>
          if out = .one true then
            if loopMode then [(.roundDone, res.1, .stay)] else [(.loopForever, res.1, .stay)]
          else [(.halt, res.1, .stay)]
      else [(.simBwd nextQ out res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2, res.1, .left)] := rfl
@[simp] theorem simTrans_loopForever {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .loopForever c = [(.loopForever, c, .stay)] := rfl
@[simp] theorem simTrans_roundDone {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .roundDone c =
      [(.clearScan, ⟨false, c.orig, false, false, fun _ => false, none, 1, false,
        fun _ => none, fun _ => none, fun _ => none⟩, .right)] := rfl
@[simp] theorem simTrans_clearScan {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .clearScan c =
      if c.inited then
        [(.clearScan, ⟨false, c.orig, false, false, fun _ => false, none, 0, false,
          fun _ => none, fun _ => none, fun _ => none⟩, .right)]
      else [(.clearRew, c, .left)] := rfl
@[simp] theorem simTrans_clearRew {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .clearRew c =
      if c.simInMark = 1 then [(.incOrigScan, c, .stay)] else [(.clearRew, c, .left)] := rfl
@[simp] theorem simTrans_incOrigScan {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .incOrigScan c =
      match c.orig with
      | some _ => [(.incOrigScan, c, .right)]
      | none =>
        let cell : SimCell k d := ⟨false, some true, false, false, fun _ => false, none, 0, false,
          fun _ => none, fun _ => none, fun _ => none⟩
        if c.simInMark = 1 then [(.p1Start, cell, .stay)]
        else [(.incOrigRew, cell, .left)] := rfl
@[simp] theorem simTrans_incOrigRew {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .incOrigRew c =
      if c.simInMark = 1 then
        [(.p1Start, ⟨false, c.orig, false, false, fun _ => false, none, 0, false,
          fun _ => none, fun _ => none, fun _ => none⟩, .stay)]
      else [(.incOrigRew, c, .left)] := rfl
@[simp] theorem simTrans_halt {k d : ℕ} (hd : 0 < d) {State : Type}
    (tm : MultiTapeTM k Bool State) (loopMode : Bool) (c : SimCell k d) :
    simTrans hd tm loopMode .halt c = [] := rfl

/-- General-alphabet nondeterministic machine guessing a witness and simulating `tm`. -/
@[expose] noncomputable def simBigNTM {k d : ℕ} (hd : 0 < d) {State : Type}
    [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool) :
    BigNTM where
  Sym := SimCell k d
  Q := SimState k d State
  blank := blankSimCell k d
  ofBool b := { blankSimCell k d with orig := some b }
  q0 := .p1Start
  trans := simTrans hd tm loopMode

@[simp] theorem simBigNTM_blank {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool) :
    (simBigNTM hd tm loopMode).blank = blankSimCell k d := rfl
@[simp] theorem simBigNTM_ofBool {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool) (b : Bool) :
    (simBigNTM hd tm loopMode).ofBool b =
      ⟨false, some b, false, false, fun _ => false, none, 0, false,
        fun _ => none, fun _ => none, fun _ => none⟩ := rfl
@[simp] theorem simBigNTM_q0 {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool) :
    (simBigNTM hd tm loopMode).q0 = .p1Start := rfl
@[simp] theorem simBigNTM_trans {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (q : SimState k d State) (c : SimCell k d) :
    (simBigNTM hd tm loopMode).trans q c = simTrans hd tm loopMode q c := rfl

theorem simBigNTM_trans_singleton {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    {q : SimState k d State} {c : SimCell k d}
    {q' : SimState k d State} {a' : SimCell k d} {mv : OneMove}
    (h : simTrans hd tm loopMode q c = [(q', a', mv)]) :
    (simBigNTM hd tm loopMode).trans q c = [(q', a', mv)] := h

/-- Extract the guessed witness bit recorded by a `.guessWrite` transition. -/
@[expose] def extGuessBit {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (tr : (simBigNTM hd tm loopMode).Trans) : Option Bool :=
  match tr.1 with
  | .guessWrite b => some b
  | _ => none

@[simp] theorem extGuessBit_guessWrite {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool) (b : Bool)
    (a : (simBigNTM hd tm loopMode).Sym) (q' : (simBigNTM hd tm loopMode).Q)
    (a' : (simBigNTM hd tm loopMode).Sym) (mv : OneMove) :
    extGuessBit hd tm loopMode ((.guessWrite b : (simBigNTM hd tm loopMode).Q), a, q', a', mv) =
      some b := rfl
@[simp] theorem extGuessBit_roundDone {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (a : (simBigNTM hd tm loopMode).Sym) (q' : (simBigNTM hd tm loopMode).Q)
    (a' : (simBigNTM hd tm loopMode).Sym) (mv : OneMove) :
    extGuessBit hd tm loopMode ((.roundDone : (simBigNTM hd tm loopMode).Q), a, q', a', mv) =
      none := rfl

/-- Predicate identifying a `.roundDone` transition in `TFNP₁` loop mode. -/
@[expose] def isRoundDoneTrans {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (tr : (simBigNTM hd tm loopMode).Trans) : Bool :=
  match tr.1 with
  | .roundDone => true
  | _ => false

@[simp] theorem isRoundDoneTrans_guessWrite {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool) (b : Bool)
    (a : (simBigNTM hd tm loopMode).Sym) (q' : (simBigNTM hd tm loopMode).Q)
    (a' : (simBigNTM hd tm loopMode).Sym) (mv : OneMove) :
    isRoundDoneTrans hd tm loopMode
        ((.guessWrite b : (simBigNTM hd tm loopMode).Q), a, q', a', mv) = false := rfl
@[simp] theorem isRoundDoneTrans_roundDone {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (a : (simBigNTM hd tm loopMode).Sym) (q' : (simBigNTM hd tm loopMode).Q)
    (a' : (simBigNTM hd tm loopMode).Sym) (mv : OneMove) :
    isRoundDoneTrans hd tm loopMode
        ((.roundDone : (simBigNTM hd tm loopMode).Q), a, q', a', mv) = true := rfl

/-! ### Phase-1 Invariant and Proof (`p1Start` → `p2Choice`) -/

private def p1Tape {k d : ℕ} (x : List Bool) (j : ℕ) (i : ℕ) : SimCell k d :=
  let pref := (x.take j).flatMap fun b => [true, b]
  { blankSimCell k d with
    inited := decide (i ≤ 2 * j)
    orig := x[i]?
    copied := decide (i < j)
    odo := fun _ => decide (i = 0)
    simIn := if 1 ≤ i ∧ i ≤ 2 * j then pref[i - 1]? else none
    simInMark := if i = 0 then 1 else 0
    workHead := fun _ => if i = 0 then some true else none }

/-- Tape invariant during Phase 2 witness guessing. -/
@[expose] def p2Tape {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) : SimCell k d :=
  let inp := frame x ++ w
  { blankSimCell k d with
    inited := decide (i ≤ inp.length)
    orig := x[i]?
    copied := decide (i < x.length)
    odoEnd := decide (i = x.length + 1)
    odo := fun j => decide (i = odo j)
    simIn := if 1 ≤ i ∧ i ≤ inp.length then inp[i - 1]? else none
    simInMark := if i = 0 then 1 else 0
    workHead := fun _ => if i = 0 then some true else none }

@[simp] theorem p2Tape_inited {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).inited = decide (i ≤ 2 * x.length + 1 + w.length) := by
  simp [p2Tape]
@[simp] theorem p2Tape_orig {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).orig = x[i]? := rfl
@[simp] theorem p2Tape_copied {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).copied = decide (i < x.length) := rfl
@[simp] theorem p2Tape_odoEnd {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).odoEnd = decide (i = x.length + 1) := rfl
@[simp] theorem p2Tape_odo {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).odo = fun j => decide (i = odo j) := rfl
@[simp] theorem p2Tape_simIn {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).simIn =
      if 1 ≤ i ∧ i ≤ 2 * x.length + 1 + w.length then (frame x ++ w)[i - 1]? else none := by
  simp [p2Tape]
@[simp] theorem p2Tape_simInMark {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).simInMark = if i = 0 then 1 else 0 := rfl
@[simp] theorem p2Tape_simInHead {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).simInHead = false := rfl
@[simp] theorem p2Tape_workPos {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).workPos = fun _ => none := rfl
@[simp] theorem p2Tape_workNeg {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).workNeg = fun _ => none := rfl
@[simp] theorem p2Tape_workHead {k d : ℕ} (x w : List Bool) (odo : Fin d → ℕ) (i : ℕ) :
    (p2Tape (k := k) x w odo i).workHead = fun _ => if i = 0 then some true else none := rfl

private theorem flatMap_two_length (l : List Bool) :
    (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons _ rest ih => simp [ih]; omega

private theorem p1_copy_step {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x : List Bool) (j : ℕ) (hj : j < x.length) :
    let B := simBigNTM hd tm loopMode
    BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p1Tape x j, 0, .p1ScanOrig⟩ ⟨p1Tape x (j + 1), 0, .p1ScanOrig⟩ (4 * x.length + 5) [] 0 := by
  intro B
  let b := x[j]'hj
  have hscan : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p1Tape x j, 0, .p1ScanOrig⟩ ⟨p1Tape x j, j, .p1ScanOrig⟩ j [] 0 := by
    simpa using bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨p1Tape x j, t, .p1ScanOrig⟩) j 1 fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p1ScanOrig) (a' := p1Tape x j t) (mv := .right)
        · have hx : x[t]? = some (x[t]'(by omega)) := List.getElem?_eq_getElem (by omega)
          simp [B, simBigNTM, simTrans, p1Tape, hx, ht]
        · exact bigCfg_eq fun_update_self_sym rfl rfl
        · rfl
        · rfl
  let tpC : ℕ → SimCell k d := fun i =>
    if i = j then { p1Tape x j j with copied := true } else p1Tape x j i
  have hmark : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p1Tape x j, j, .p1ScanOrig⟩ ⟨tpC, j + 1, .p1SeekEnd b⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p1SeekEnd b) (a' := { p1Tape x j j with copied :=
      true })
      (mv := .right)
    · have hx : x[j]? = some b := List.getElem?_eq_getElem hj
      simp [B, simBigNTM, simTrans, p1Tape, hx]
    · exact bigCfg_eq rfl rfl rfl
    · rfl
    · rfl
  have hseek : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpC, j + 1, .p1SeekEnd b⟩ ⟨tpC, 2 * j + 1, .p1SeekEnd b⟩ j [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨tpC, j + 1 + t, .p1SeekEnd b⟩) j 1 fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p1SeekEnd b) (a' := tpC (j + 1 + t)) (mv := .right)
        · simp [B, simBigNTM, simTrans, tpC, p1Tape, show j + 1 + t ≠ j by omega,
            show j + 1 + t ≤ 2 * j by omega]
        · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
        · rfl
        · rfl
    simpa [show j + 1 + j = 2 * j + 1 by omega] using h
  let tpW1 : ℕ → SimCell k d := fun i =>
    if i = 2 * j + 1 then { tpC (2 * j + 1) with inited := true, simIn := some true } else tpC i
  have hw1 : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpC, 2 * j + 1, .p1SeekEnd b⟩ ⟨tpW1, 2 * j + 2, .p1WriteBit b⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p1WriteBit b)
      (a' := { tpC (2 * j + 1) with inited := true, simIn := some true }) (mv := .right)
    · simp [B, simBigNTM, simTrans, tpC, p1Tape, show 2 * j + 1 ≠ j by omega]
    · exact bigCfg_eq rfl rfl rfl
    · rfl
    · rfl
  have hw2 : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpW1, 2 * j + 2, .p1WriteBit b⟩ ⟨p1Tape x (j + 1), 2 * j + 1, .p1RewOrig⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p1RewOrig)
      (a' := { tpW1 (2 * j + 2) with inited := true, simIn := some b }) (mv := .left)
    · rfl
    · refine bigCfg_eq ?_ (by simp) rfl
      have htake : x.take (j + 1) = x.take j ++ [b] := List.take_succ_eq_append_getElem hj
      have hlen : ((x.take j).flatMap fun c => [true, c]).length = 2 * j := by
        rw [flatMap_two_length, List.length_take_of_le (by omega)]
      funext i
      by_cases hi2 : i = 2 * j + 2
      · subst hi2
        simp [tpW1, tpC, p1Tape, htake, hlen, show 2 * j + 2 ≠ j by omega,
          show ¬ 2 * j + 2 < j by omega, show ¬ 2 * j + 2 < j + 1 by omega,
          show 2 * j + 2 ≤ 2 * (j + 1) by omega]; rfl
      · by_cases hi1 : i = 2 * j + 1
        · subst hi1
          simp [tpW1, tpC, p1Tape, htake, hlen, show 2 * j + 1 ≠ j by omega,
            show ¬ 2 * j + 1 < j by omega, show ¬ 2 * j + 1 < j + 1 by omega,
            show 2 * j + 1 ≤ 2 * (j + 1) by omega]; rfl
        · by_cases hij : i = j
          · subst i
            simp only [hi2, ↓reduceIte, tpW1, hi1, tpC, p1Tape, htake, List.flatMap_append,
              List.flatMap_singleton, show j ≤ 2 * (j + 1) by omega, show j ≤ 2 * j by omega,
              show j < j + 1 by omega]
            congr 1
            by_cases h1 : 1 ≤ j
            · simp only [h1]
              exact (List.getElem?_append_left (by omega)).symm
            · simp [h1]
          · simp only [hi2, ↓reduceIte, tpW1, hi1, tpC, hij, p1Tape, htake, List.flatMap_append,
              List.flatMap_singleton, show (i ≤ 2 * j) ↔ (i ≤ 2 * (j + 1)) by omega,
              show (i < j) ↔ (i < j + 1) by omega]
            congr 1
            by_cases h1 : 1 ≤ i ∧ i ≤ 2 * j
            · simp only [h1, and_self, ↓reduceIte, show 1 ≤ i ∧ i ≤ 2 * (j + 1) by omega]
              exact (List.getElem?_append_left (by omega)).symm
            · simp [show ¬ (1 ≤ i ∧ i ≤ 2 * (j + 1)) by omega]
    · rfl
    · rfl
  have hrew : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p1Tape x (j + 1), 2 * j + 1, .p1RewOrig⟩ ⟨p1Tape x (j + 1), 0, .p1RewOrig⟩ (2 * j + 1)
      [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨p1Tape x (j + 1), 2 * j + 1 - t, .p1RewOrig⟩) (2 * j + 1) 1 fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p1RewOrig)
          (a' := p1Tape x (j + 1) (2 * j + 1 - t)) (mv := .left)
        · simp [B, simBigNTM, simTrans, p1Tape, show 2 * j + 1 - t ≠ 0 by omega]
        · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
        · rfl
        · rfl
    simpa using h
  have hstop : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p1Tape x (j + 1), 0, .p1RewOrig⟩ ⟨p1Tape x (j + 1), 0, .p1ScanOrig⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p1ScanOrig) (a' := p1Tape x (j + 1) 0) (mv := .stay)
    · simp [B, simBigNTM, simTrans, p1Tape]
    · exact bigCfg_eq fun_update_self_sym rfl rfl
    · rfl
    · rfl
  exact bigDetSeg_mono
    (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans
      (bigDetSeg_trans hscan hmark) hseek) hw1) hw2) hrew) hstop) (by omega)

/-- Phase 1 deterministically frames `x`, initializes the odometer, and enters `.p2Choice`. -/
theorem phase1_det {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool) (x : List Bool) :
    let B := simBigNTM hd tm loopMode
    BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (B.initCfg x) ⟨p2Tape x [] (fun _ => 0), 0, .p2Choice⟩
      (4 * (x.length + 1) ^ 2 + 6 * x.length + 10) [] 0 := by
  intro B
  have h0 : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (B.initCfg x) ⟨p1Tape x 0, 0, .p1ScanOrig⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p1ScanOrig)
      (a' := { B.initTape x 0 with
        inited := true, simInMark := 1, odo := fun _ => true,
        workHead := fun _ => some true }) (mv := .stay)
    · rfl
    · refine bigCfg_eq ?_ rfl rfl
      funext i; by_cases hi : i = 0
      · subst hi
        cases hx0 : x[0]? with
        | none =>
          simp [p1Tape, B, simBigNTM, BigNTM.initTape_of_getElem?_none _ hx0, blankSimCell, hx0]
        | some b =>
          simp [p1Tape, B, simBigNTM, BigNTM.initTape_of_getElem?_some _ hx0, blankSimCell, hx0]
      · cases hxi : x[i]? with
        | none =>
          simp [hi, p1Tape, B, simBigNTM, BigNTM.initTape_of_getElem?_none _ hxi, blankSimCell, hxi]
        | some b =>
          simp [hi, p1Tape, B, simBigNTM, BigNTM.initTape_of_getElem?_some _ hxi, blankSimCell, hxi]
    · rfl
    · rfl
  have hloop : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p1Tape x 0, 0, .p1ScanOrig⟩ ⟨p1Tape x x.length, 0, .p1ScanOrig⟩
      (x.length * (4 * x.length + 5)) [] 0 :=
    bigDetSeg_loop B _ _ (fun j => ⟨p1Tape x j, 0, .p1ScanOrig⟩) x.length (4 * x.length + 5)
      fun j hj => p1_copy_step hd tm loopMode x j hj
  have hscanEnd : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p1Tape x x.length, 0, .p1ScanOrig⟩ ⟨p1Tape x x.length, x.length, .p1ScanOrig⟩
      x.length [] 0 := by
    simpa using bigDetSeg_loop B _ _ (fun t => ⟨p1Tape x x.length, t, .p1ScanOrig⟩) x.length 1
      fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p1ScanOrig) (a' := p1Tape x x.length t)
          (mv := .right)
        · have hx : x[t]? = some (x[t]'ht) := List.getElem?_eq_getElem ht
          simp [B, simBigNTM, simTrans, p1Tape, ht]
        · exact bigCfg_eq fun_update_self_sym rfl rfl
        · rfl
        · rfl
  have hhitNone : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p1Tape x x.length, x.length, .p1ScanOrig⟩ ⟨p1Tape x x.length, x.length + 1, .p1MarkOdoEnd⟩
      1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p1MarkOdoEnd) (a' := p1Tape x x.length x.length)
      (mv := .right)
    · simp [B, simBigNTM, simTrans, p1Tape]
    · exact bigCfg_eq fun_update_self_sym rfl rfl
    · rfl
    · rfl
  let tpOdo : ℕ → SimCell k d := fun i =>
    if i = x.length + 1 then { p1Tape x x.length (x.length + 1) with odoEnd := true }
    else p1Tape x x.length i
  have hodo : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p1Tape x x.length, x.length + 1, .p1MarkOdoEnd⟩ ⟨tpOdo, x.length + 1, .p1SeekFrameEnd⟩
      1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p1SeekFrameEnd)
      (a' := { p1Tape x x.length (x.length + 1) with odoEnd := true }) (mv := .stay)
    · rfl
    · exact bigCfg_eq rfl rfl rfl
    · rfl
    · rfl
  have hseekF : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpOdo, x.length + 1, .p1SeekFrameEnd⟩ ⟨tpOdo, 2 * x.length + 1, .p1SeekFrameEnd⟩
      x.length [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨tpOdo, x.length + 1 + t, .p1SeekFrameEnd⟩)
      x.length 1 fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p1SeekFrameEnd)
          (a' := tpOdo (x.length + 1 + t)) (mv := .right)
        · by_cases h0t : t = 0
          · subst h0t; simp [B, simBigNTM, simTrans, tpOdo, p1Tape,
              show x.length + 1 ≤ 2 * x.length by omega]
          · simp [B, simBigNTM, simTrans, tpOdo, p1Tape, h0t,
              show x.length + 1 + t ≤ 2 * x.length by omega]
        · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
        · rfl
        · rfl
    simpa [show x.length + 1 + x.length = 2 * x.length + 1 by omega] using h
  have hframeEnd : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpOdo, 2 * x.length + 1, .p1SeekFrameEnd⟩
      ⟨p2Tape x [] (fun _ => 0), 2 * x.length, .p1RewToGuess⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p1RewToGuess)
      (a' := { tpOdo (2 * x.length + 1) with inited := true, simIn := some false }) (mv := .left)
    · by_cases hnil : x.length = 0
      · simp [B, simBigNTM, simTrans, tpOdo, p1Tape, hnil]
      · simp [B, simBigNTM, simTrans, tpOdo, p1Tape, show 2 * x.length ≠ x.length by omega]
    · refine bigCfg_eq ?_ (by simp) rfl
      have hlenF : (x.flatMap fun b => [true, b]).length = 2 * x.length := flatMap_two_length x
      funext i
      by_cases hi : i = 2 * x.length + 1
      · subst hi
        by_cases hnil : x.length = 0
        · simp [tpOdo, p1Tape, p2Tape, frame, hnil]; rfl
        · simp [tpOdo, p1Tape, p2Tape, frame, hlenF, show 2 * x.length ≠ x.length by omega,
            show ¬ 2 * x.length + 1 < x.length by omega]; rfl
      · by_cases ho : i = x.length + 1
        · subst ho
          simp only [hi, ↓reduceIte, tpOdo, p1Tape, p2Tape, frame, List.append_nil,
            List.take_length, List.length_append, hlenF, List.length_singleton,
            show x.length + 1 ≤ 2 * x.length by omega,
            show x.length + 1 ≤ 2 * x.length + 1 by omega]
          congr 1; simp only [show 1 ≤ x.length + 1 ∧ x.length + 1 ≤ 2 * x.length by omega,
            and_self, ↓reduceIte]
          exact (List.getElem?_append_left (by omega)).symm
        · simp only [hi, ↓reduceIte, tpOdo, ho, p1Tape, p2Tape, frame, List.append_nil,
            List.take_length, List.length_append, hlenF, List.length_singleton,
            show (i ≤ 2 * x.length) ↔ (i ≤ 2 * x.length + 1) by omega]
          congr 1
          by_cases h1 : 1 ≤ i ∧ i ≤ 2 * x.length
          · simp only [h1, and_self, ↓reduceIte, show 1 ≤ i ∧ i ≤ 2 * x.length + 1 by omega]
            exact (List.getElem?_append_left (by omega)).symm
          · simp [show ¬ (1 ≤ i ∧ i ≤ 2 * x.length + 1) by omega]
    · rfl
    · rfl
  have hrew : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x [] (fun _ => 0), 2 * x.length, .p1RewToGuess⟩
      ⟨p2Tape x [] (fun _ => 0), 0, .p1RewToGuess⟩ (2 * x.length) [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨p2Tape x [] (fun _ => 0), 2 * x.length - t, .p1RewToGuess⟩)
      (2 * x.length) 1 fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p1RewToGuess)
          (a' := p2Tape x [] (fun _ => 0) (2 * x.length - t)) (mv := .left)
        · simp [B, simBigNTM, simTrans, p2Tape, show 2 * x.length - t ≠ 0 by omega]
        · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
        · rfl
        · rfl
    simpa using h
  have hdone : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x [] (fun _ => 0), 0, .p1RewToGuess⟩
      ⟨p2Tape x [] (fun _ => 0), 0, .p2Choice⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p2Choice) (a' := p2Tape x [] (fun _ => 0) 0) (mv :=
      .stay)
    · simp [B, simBigNTM, simTrans, p2Tape]
    · exact bigCfg_eq fun_update_self_sym rfl rfl
    · rfl
    · rfl
  refine bigDetSeg_mono (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans
    (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans h0 hloop) hscanEnd)
      hhitNone) hodo) hseekF) hframeEnd) hrew) hdone) ?_
  nlinarith


/-- Tape invariant encoding a `MultiTapeTM` configuration during Phase 3 simulation. -/
@[expose] def simTape {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R : ℕ) (i : ℕ) : SimCell k d :=
  let inp := frame x ++ w
  { blankSimCell k d with
    inited := decide (i ≤ R)
    orig := x[i]?
    copied := decide (i < x.length)
    odoEnd := decide (i = x.length + 1)
    odo := fun j => decide (i = odo j)
    simIn := if 1 ≤ i ∧ i ≤ inp.length then inp[i - 1]? else none
    simInMark := if i = 0 then 1 else if i = inp.length + 1 then 2 else 0
    simInHead := decide (i = cfg.inputPos.val)
    workPos := fun t => cfg.workTapes t (i : ℤ)
    workNeg := fun t => cfg.workTapes t (-(i : ℤ) - 1)
    workHead := fun t =>
      if cfg.workTapePos t = (i : ℤ) then some true
      else if cfg.workTapePos t = -(i : ℤ) - 1 then some false
      else none }

@[simp] theorem simTape_inited {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).inited = decide (i ≤ R) := rfl
@[simp] theorem simTape_orig {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).orig = x[i]? := rfl
@[simp] theorem simTape_copied {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).copied = decide (i < x.length) := rfl
@[simp] theorem simTape_odoEnd {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).odoEnd = decide (i = x.length + 1) := rfl
@[simp] theorem simTape_odo {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).odo = fun j => decide (i = odo j) := rfl
@[simp] theorem simTape_simIn {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).simIn =
      if 1 ≤ i ∧ i ≤ 2 * x.length + 1 + w.length then (frame x ++ w)[i - 1]? else none := by
  simp [simTape]
@[simp] theorem simTape_simInMark {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).simInMark =
      if i = 0 then 1 else if i = 2 * x.length + 1 + w.length + 1 then 2 else 0 := by
  simp [simTape]
@[simp] theorem simTape_simInHead {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).simInHead = decide (i = cfg.inputPos.val) := rfl
@[simp] theorem simTape_workPos {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).workPos = fun t => cfg.workTapes t (i : ℤ) := rfl
@[simp] theorem simTape_workNeg {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).workNeg = fun t => cfg.workTapes t (-(i : ℤ) - 1) := rfl
@[simp] theorem simTape_workHead {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (R i : ℕ) :
    (simTape x w odo cfg R i).workHead = fun t =>
      if cfg.workTapePos t = (i : ℤ) then some true
      else if cfg.workTapePos t = -(i : ℤ) - 1 then some false
      else none := rfl

end SimCore

end Papers.arxiv_2504_04639
