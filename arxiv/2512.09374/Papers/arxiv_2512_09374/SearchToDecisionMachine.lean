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

public import Papers.arxiv_2512_09374.SearchToDecisionCLPStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# General `PSPACE` Catalytic Search-to-Decision Machine (`thm:srch`)

Defines the implicit-query catalytic logspace machine `pspaceSearchMachine` implementing the
general `PSPACE` search-to-weighted-decision reduction of Theorem `thm:srch` (`search.tex:125-250`)
and Corollary `cor:srch` (`search.tex:252-297`):

1. **Finite Transition-Table Encoding (`PspaceTmSpec`)**: encodes any deterministic `k`-tape
   `MultiTapeTM k Bool State` (`Finite State`) into five constant-support natural-number lookup
   tables (`trNextSt`, `trInDir`, `trOut`, `trWritePack`, `trDirPack`), each linear-space
   computable via `budget_nat_support_lt`.
2. **Outer Machine (`pspaceSearchMachine`)**: compresses `N = 2 * m + 2 * k * (2 * s + 1)`
   catalytic weight blocks into `N` free virtual scratch RAM bits (short-circuiting whenever any
   block is min-isolating), then enumerates all `2 ^ m` candidate witnesses `y` in VRAM while
   simulating the `PSPACE` verifier `tm` on `frame (enc x) ++ y` inside the `2 * k * (2 * s + 1)`
   tape bits of VRAM, tracking the minimum-`wIn`-weight valid witness `yBest`, emitting it, and
   decompressing all `N` blocks to restore `τ₀`.
3. **Shared Trace Primitives**: proves generalized `CompInvN`, state-length bounds,
   and `pspace_run_binSearch`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 1. Finite-Support Space Computability & `MultiTapeTM` Table Encoding -/

section PspaceTmEncoding

/-- Any `f : ℕ → ℕ` vanishing on `x ≥ B` is computable in linear space. -/
theorem budget_nat_support_lt : ∀ (B : ℕ) (f : ℕ → ℕ), (∀ x, B ≤ x → f x = 0) →
    ComputableInSpace f encNat encNat (fun n => (encNat n).length)
  | 0, f, hf => (budget_const (encB := encNat) 0).of_enc_eq fun x => by
      rw [hf x (Nat.zero_le x)]
  | B + 1, f, hf => by
      let g : ℕ → ℕ := fun x => if x < B then f x else 0
      have hg : ComputableInSpace g encNat encNat (fun n => (encNat n).length) :=
        budget_nat_support_lt B g fun x hx => by simp [g, show ¬ x < B by omega]
      have hid : ComputableInSpace (id : ℕ → ℕ) encNat encNat (fun n => (encNat n).length) :=
        ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
      refine (budget_ite (budget_natEq hid (budget_const (encB := encNat) B))
        (budget_const (encB := encNat) (f B)) hg).of_enc_eq fun x => congrArg encNat ?_
      by_cases h1 : x = B
      · simp [h1]
      · by_cases h2 : x < B
        · simp [h1, g, h2]
        · simp [h1, g, h2, hf x (by omega)]

/-- Encode `Option Bool` as `0 = none`, `1 = some false`, `2 = some true`. -/
@[expose] def encOptBool : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

theorem encOptBool_none : encOptBool none = 0 := rfl
theorem encOptBool_some_false : encOptBool (some false) = 1 := rfl
theorem encOptBool_some_true : encOptBool (some true) = 2 := rfl

/-- Decode `ℕ` back to `Option Bool`. -/
@[expose] def decOptBool : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

theorem decOptBool_encOptBool (x : Option Bool) : decOptBool (encOptBool x) = x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

theorem encOptBool_lt_three (x : Option Bool) : encOptBool x < 3 := by
  cases x with
  | none => decide
  | some b => cases b <;> decide

/-- Encode `Option (Option Bool)` as `0 = none`, `1 = some none`, `2 = some (some false)`,
`3 = some (some true)`. -/
@[expose] def encOptOptBool : Option (Option Bool) → ℕ
  | none => 0
  | some none => 1
  | some (some false) => 2
  | some (some true) => 3

theorem encOptOptBool_none : encOptOptBool none = 0 := rfl
theorem encOptOptBool_some_none : encOptOptBool (some none) = 1 := rfl
theorem encOptOptBool_some_some_false : encOptOptBool (some (some false)) = 2 := rfl
theorem encOptOptBool_some_some_true : encOptOptBool (some (some true)) = 3 := rfl

theorem encOptOptBool_lt_four (x : Option (Option Bool)) : encOptOptBool x < 4 := by
  cases x with
  | none => decide
  | some y => cases y with
    | none => decide
    | some b => cases b <;> decide

/-- Encode `SignType` as `0 = neg`, `1 = zero`, `2 = pos`. -/
@[expose] def encSign : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

theorem encSign_neg : encSign .neg = 0 := rfl
theorem encSign_zero : encSign .zero = 1 := rfl
theorem encSign_pos : encSign .pos = 2 := rfl

/-- Decode `ℕ` back to `SignType`. -/
@[expose] def decSign : ℕ → SignType
  | 0 => .neg
  | 1 => .zero
  | _ => .pos

theorem decSign_encSign (d : SignType) : decSign (encSign d) = d := by
  cases d <;> rfl

theorem encSign_lt_three (d : SignType) : encSign d < 3 := by
  cases d <;> decide

/-- Base-`r` packing `∑ t : Fin k, f t * r ^ t.val`. -/
@[expose] def packBase {k : ℕ} (r : ℕ) (f : Fin k → ℕ) : ℕ :=
  ∑ t : Fin k, f t * r ^ t.val

theorem packBase_eq {k : ℕ} (r : ℕ) (f : Fin k → ℕ) :
    packBase r f = ∑ t : Fin k, f t * r ^ t.val := rfl

theorem packBase_lt {k r : ℕ} {f : Fin k → ℕ} (hf : ∀ t, f t < r) :
    packBase r f < r ^ k := by
  induction k with
  | zero => simp [packBase]
  | succ k ih =>
    unfold packBase
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hprev : (∑ i : Fin k, f i.castSucc * r ^ i.val) < r ^ k :=
      ih (fun i => hf i.castSucc)
    have hlast : f (Fin.last k) ≤ r - 1 := Nat.le_sub_one_of_lt (hf (Fin.last k))
    have hmul : f (Fin.last k) * r ^ k ≤ (r - 1) * r ^ k := Nat.mul_le_mul_right _ hlast
    have hrpos : 1 ≤ r := by have := hf (Fin.last k); omega
    have hsplit : r ^ k * r = (r - 1) * r ^ k + r ^ k := by
      calc r ^ k * r = r ^ k * ((r - 1) + 1) := by congr 1; omega
        _ = (r - 1) * r ^ k + r ^ k := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem packBase_div_mod {k r : ℕ} {f : Fin k → ℕ} (hf : ∀ t, f t < r) (t : Fin k) :
    (packBase r f / r ^ t.val) % r = f t := by
  have hrpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (hf t)
  have hsplit : packBase r f =
      (∑ i : Fin k, if i.val < t.val then f i * r ^ i.val else 0) +
      f t * r ^ t.val +
      (∑ i : Fin k, if t.val < i.val then f i * r ^ i.val else 0) := by
    have hd1 : Disjoint (Finset.univ.filter fun i : Fin k => i.val < t.val) {t} := by
      simp
    have hd2 : Disjoint ((Finset.univ.filter fun i : Fin k => i.val < t.val) ∪ {t})
        (Finset.univ.filter fun i : Fin k => t.val < i.val) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hi1 hi2
      rcases hi1 with h | rfl <;> omega
    have hunion : ((Finset.univ.filter fun i : Fin k => i.val < t.val) ∪ {t}) ∪
        (Finset.univ.filter fun i : Fin k => t.val < i.val) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy i.val t.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    calc packBase r f
        = ∑ i ∈ (((Finset.univ.filter fun i : Fin k => i.val < t.val) ∪ {t}) ∪
            (Finset.univ.filter fun i : Fin k => t.val < i.val)), f i * r ^ i.val := by
            rw [hunion]; rfl
      _ = (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < t.val), f i * r ^ i.val) +
            f t * r ^ t.val +
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => t.val < i.val), f i * r ^ i.val) := by
            rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      _ = (∑ i : Fin k, if i.val < t.val then f i * r ^ i.val else 0) +
            f t * r ^ t.val +
            (∑ i : Fin k, if t.val < i.val then f i * r ^ i.val else 0) := by
            rw [Finset.sum_filter, Finset.sum_filter]
  have hlo : (∑ i : Fin k, if i.val < t.val then f i * r ^ i.val else 0) < r ^ t.val := by
    let g : Fin t.val → ℕ := fun i => f ⟨i.val, lt_trans i.isLt t.isLt⟩
    have hsum : (∑ i : Fin k, if i.val < t.val then f i * r ^ i.val else 0) = packBase r g := by
      rw [← Finset.sum_filter]; unfold packBase
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => Fin.ext (@congrArg (Fin t.val) ℕ _ _ Fin.val h))
        (fun j _ => ⟨⟨j.val, lt_trans j.isLt t.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum]; exact packBase_lt fun j => hf ⟨j.val, lt_trans j.isLt t.isLt⟩
  have hhi_dvd : r ^ (t.val + 1) ∣
      ∑ i : Fin k, if t.val < i.val then f i * r ^ i.val else 0 := by
    refine Finset.dvd_sum fun i _ => ?_
    by_cases h : t.val < i.val
    · simp only [h, ↓reduceIte]
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow r h) _
    · simp [h]
  obtain ⟨Q, hQ⟩ := hhi_dvd
  rw [hsplit, hQ, pow_succ]
  have hdiv : ((∑ i : Fin k, if i.val < t.val then f i * r ^ i.val else 0) +
      f t * r ^ t.val + r ^ t.val * r * Q) / r ^ t.val = f t + r * Q := by
    have hre : (∑ i : Fin k, if i.val < t.val then f i * r ^ i.val else 0) +
        f t * r ^ t.val + r ^ t.val * r * Q =
        (∑ i : Fin k, if i.val < t.val then f i * r ^ i.val else 0) +
        (f t + r * Q) * r ^ t.val := by ring
    rw [hre, Nat.add_mul_div_right _ _ (Nat.pow_pos hrpos), Nat.div_eq_of_lt hlo, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf t)]

/-- Arithmetic simulation of `moveInputPos` on `ℕ`. -/
@[expose] def moveInPosNat (inpLen pos dir : ℕ) : ℕ :=
  if dir = 0 then (if 0 < pos then pos - 1 else 0)
  else if dir = 2 then (if pos < inpLen + 1 then pos + 1 else inpLen + 1)
  else pos

theorem moveInPosNat_apply (inpLen pos dir : ℕ) :
    moveInPosNat inpLen pos dir =
      if dir = 0 then (if 0 < pos then pos - 1 else 0)
      else if dir = 2 then (if pos < inpLen + 1 then pos + 1 else inpLen + 1)
      else pos := rfl

theorem moveInPosNat_eq {inpLen : ℕ} (pos : Fin (inpLen + 2)) (d : SignType) :
    moveInPosNat inpLen pos.val (encSign d) = (moveInputPos pos d).val := by
  have h := val_moveInputPos_eq pos d
  have hpos := pos.isLt
  cases d with
  | neg =>
    have h1 : (SignType.neg.cast : ℤ) = -1 := rfl
    rw [h1] at h
    unfold moveInPosNat encSign; simp only [↓reduceIte]; split_ifs <;> omega
  | zero =>
    have h1 : (SignType.zero.cast : ℤ) = 0 := rfl
    rw [h1] at h
    unfold moveInPosNat encSign; simp only [show (1 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; omega
  | pos =>
    have h1 : (SignType.pos.cast : ℤ) = 1 := rfl
    rw [h1] at h
    unfold moveInPosNat encSign; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    split_ifs <;> omega

/-- Track Boolean decider output list (`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, other `↦ 3`). -/
@[expose] def encTmOut : List Bool → ℕ
  | [] => 0
  | [false] => 1
  | [true] => 2
  | _ => 3

theorem encTmOut_nil : encTmOut [] = 0 := rfl
theorem encTmOut_false : encTmOut [false] = 1 := rfl
theorem encTmOut_true : encTmOut [true] = 2 := rfl
theorem encTmOut_cons_cons (a b : Bool) (tl : List Bool) :
    encTmOut (a :: b :: tl) = 3 := by cases a <;> rfl

/-- Update `encTmOut` upon emitting `encOptBool outSym`. -/
@[expose] def updateTmOut (cur outCode : ℕ) : ℕ :=
  if outCode = 0 then cur
  else if cur = 0 then outCode
  else 3

theorem updateTmOut_apply (cur outCode : ℕ) :
    updateTmOut cur outCode =
      if outCode = 0 then cur else if cur = 0 then outCode else 3 := rfl

theorem updateTmOut_eq (out : List Bool) (o : Option Bool) :
    updateTmOut (encTmOut out) (encOptBool o) = encTmOut (out ++ o.toList) := by
  cases o with
  | none => simp [updateTmOut, encOptBool]
  | some b =>
    cases out with
    | nil => cases b <;> rfl
    | cons a l =>
      cases l with
      | nil => cases a <;> cases b <;> rfl
      | cons a' l' => cases b <;> simp [updateTmOut, encTmOut, encOptBool]

/-- Decoded finite-table specification of a deterministic `k`-tape Turing machine. -/
structure PspaceTmSpec (k : ℕ) where
  /-- Total number of control states of the simulated Turing machine. -/
  nSt : ℕ
  /-- Encoded initial control state index. -/
  q0 : ℕ
  /-- Transition table returning the next state index (or `nSt` on halt). -/
  trNextSt : ℕ → ℕ
  /-- Transition table returning the encoded input-head move. -/
  trInDir : ℕ → ℕ
  /-- Transition table returning the encoded output symbol. -/
  trOut : ℕ → ℕ
  /-- Transition table returning packed work-tape write symbols. -/
  trWritePack : ℕ → ℕ
  /-- Transition table returning packed work-head move directions. -/
  trDirPack : ℕ → ℕ

/-- Build a `PspaceTmSpec k` from any finite-state deterministic `MultiTapeTM k Bool State`. -/
noncomputable def pspaceTmSpecOf {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State)) : PspaceTmSpec k :=
  let nSt := Nat.card State
  let dom := nSt * 3 * 3 ^ k
  let decodeAct (key : ℕ) : Option (Action k Bool State) :=
    if h : key < dom then
      let qIdx := key / (3 * 3 ^ k)
      let inSym := (key / 3 ^ k) % 3
      let symPack := key % 3 ^ k
      have hq : qIdx < nSt := by
        have h1 : key < nSt * (3 * 3 ^ k) := by simpa [dom, mul_assoc] using h
        exact Nat.div_lt_of_lt_mul (mul_comm nSt _ ▸ h1)
      let q := eSt.symm ⟨qIdx, hq⟩
      let wSyms : Fin k → Option Bool := fun t => decOptBool ((symPack / 3 ^ t.val) % 3)
      some (tm.tr q (decOptBool inSym) wSyms)
    else none
  { nSt := nSt
    q0 := (eSt tm.q₀).val
    trNextSt := fun key => match decodeAct key with
      | none => 0
      | some a => match a.state with | none => nSt | some q' => (eSt q').val
    trInDir := fun key => match decodeAct key with
      | none => 0
      | some a => encSign a.inputTape
    trOut := fun key => match decodeAct key with
      | none => 0
      | some a => encOptBool a.output
    trWritePack := fun key => match decodeAct key with
      | none => 0
      | some a => packBase 4 (fun t => encOptOptBool (a.workTapes t).1)
    trDirPack := fun key => match decodeAct key with
      | none => 0
      | some a => packBase 3 (fun t => encSign (a.workTapes t).2) }

theorem pspaceTmSpecOf_nSt {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State)) :
    (pspaceTmSpecOf tm eSt).nSt = Nat.card State := by rfl

theorem pspaceTmSpecOf_q0 {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State)) :
    (pspaceTmSpecOf tm eSt).q0 = (eSt tm.q₀).val := by rfl

theorem pspaceTmSpecOf_spec {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State))
    (q : State) (inSym : Option Bool) (wSyms : Fin k → Option Bool) :
    let spec := pspaceTmSpecOf tm eSt
    let key := ((eSt q).val * 3 + encOptBool inSym) * 3 ^ k +
      packBase 3 (fun t => encOptBool (wSyms t))
    let act := tm.tr q inSym wSyms
    spec.trNextSt key = (match act.state with | none => spec.nSt | some q' => (eSt q').val) ∧
    spec.trInDir key = encSign act.inputTape ∧
    spec.trOut key = encOptBool act.output ∧
    spec.trWritePack key = packBase 4 (fun t => encOptOptBool (act.workTapes t).1) ∧
    spec.trDirPack key = packBase 3 (fun t => encSign (act.workTapes t).2) := by
  intro spec key act
  have hp3_pos : 0 < 3 ^ k := Nat.pow_pos (by omega)
  have hpack_lt : packBase 3 (fun t => encOptBool (wSyms t)) < 3 ^ k :=
    packBase_lt fun t => encOptBool_lt_three (wSyms t)
  have hin_lt : encOptBool inSym < 3 := encOptBool_lt_three inSym
  have hkey_lt : key < Nat.card State * 3 * 3 ^ k := by
    have h1 : (eSt q).val * 3 + encOptBool inSym + 1 ≤ Nat.card State * 3 := by
      have := Nat.mul_le_mul_right 3 (eSt q).isLt; rw [Nat.succ_mul] at this; omega
    have h2 := Nat.mul_le_mul_right (3 ^ k) h1
    rw [Nat.add_mul, one_mul] at h2; dsimp only [key]; omega
  have hdiv1 : key / 3 ^ k = (eSt q).val * 3 + encOptBool inSym := by
    dsimp only [key]; rw [mul_comm _ (3 ^ k), Nat.mul_add_div hp3_pos,
      Nat.div_eq_of_lt hpack_lt, add_zero]
  have hmod1 : key % 3 ^ k = packBase 3 (fun t => encOptBool (wSyms t)) := by
    dsimp only [key]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hpack_lt]
  have hdiv2 : key / (3 * 3 ^ k) = (eSt q).val := by
    rw [mul_comm 3, ← Nat.div_div_eq_div_mul, hdiv1, mul_comm _ 3, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hin_lt, add_zero]
  have hmod2 : (key / 3 ^ k) % 3 = encOptBool inSym := by
    rw [hdiv1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hin_lt]
  have hw_eq : (fun t : Fin k => decOptBool ((key % 3 ^ k / 3 ^ t.val) % 3)) = wSyms := by
    funext t
    rw [hmod1, packBase_div_mod (fun u => encOptBool_lt_three (wSyms u)) t, decOptBool_encOptBool]
  have hq_eq : eSt.symm ⟨key / (3 * 3 ^ k), by
      have h1 : key < Nat.card State * (3 * 3 ^ k) := by simpa [mul_assoc] using hkey_lt
      exact Nat.div_lt_of_lt_mul (mul_comm (Nat.card State) _ ▸ h1)⟩ = q := by
    have : (⟨key / (3 * 3 ^ k), by
        have h1 : key < Nat.card State * (3 * 3 ^ k) := by simpa [mul_assoc] using hkey_lt
        exact Nat.div_lt_of_lt_mul (mul_comm (Nat.card State) _ ▸ h1)⟩ : Fin (Nat.card State)) =
        eSt q := Fin.ext hdiv2
    rw [this, Equiv.symm_apply_apply]
  have hin_eq : decOptBool ((key / 3 ^ k) % 3) = inSym := by
    rw [hmod2, decOptBool_encOptBool]
  dsimp only [spec, pspaceTmSpecOf]
  simp only [hkey_lt, ↓reduceDIte, hq_eq, hin_eq, hw_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pspaceTmSpecOf_inSpace {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State)) :
    let spec := pspaceTmSpecOf tm eSt
    ComputableInSpace spec.trNextSt encNat encNat (fun n => (encNat n).length) ∧
    ComputableInSpace spec.trInDir encNat encNat (fun n => (encNat n).length) ∧
    ComputableInSpace spec.trOut encNat encNat (fun n => (encNat n).length) ∧
    ComputableInSpace spec.trWritePack encNat encNat (fun n => (encNat n).length) ∧
    ComputableInSpace spec.trDirPack encNat encNat (fun n => (encNat n).length) := by
  let B := Nat.card State * 3 * 3 ^ k
  refine ⟨budget_nat_support_lt B _ fun x hx => ?_,
    budget_nat_support_lt B _ fun x hx => ?_,
    budget_nat_support_lt B _ fun x hx => ?_,
    budget_nat_support_lt B _ fun x hx => ?_,
    budget_nat_support_lt B _ fun x hx => ?_⟩ <;>
  · dsimp only [pspaceTmSpecOf]
    rw [dite_eq_right (show ¬ x < B by omega)]

end PspaceTmEncoding

/-! ### 2. General `PSPACE` Catalytic Search Machine (`pspaceSearchMachine`) -/

section PspaceMachine

/-- 30-register outer state of `pspaceSearchMachine`. -/
structure PspaceSrchSt where
  /-- Current control phase of the `CL` search-to-decision machine. -/
  phase : ℕ
  /-- Bit-length of the encoded input instance. -/
  n : ℕ
  /-- Number of ground elements in the search witness. -/
  m : ℕ
  /-- Bit-width of each input weight entry. -/
  bIn : ℕ
  /-- Workspace bound parameter for simulating the `PSPACE` oracle. -/
  sVal : ℕ
  /-- High-weight sentinel `Mhi` used during threshold queries. -/
  mhi : ℕ
  /-- Bit-shift power separating successive isolation rounds. -/
  bShiftPow : ℕ
  /-- Step size between consecutive block weight scales. -/
  bStep : ℕ
  /-- Active isolation block index. -/
  blk : ℕ
  /-- Currently inspected ground element index. -/
  e : ℕ
  /-- Binary-search lower bound for minimum witness weight. -/
  lo : ℕ
  /-- Binary-search upper bound for minimum witness weight. -/
  hi : ℕ
  /-- Baseline minimum weight recorded before threshold probing. -/
  w0 : ℕ
  /-- Inner loop index over ground elements or bits. -/
  idx : ℕ
  /-- Integer accumulator for weight or query assembly. -/
  acc : ℕ
  /-- Running power-of-two multiplier for binary decoding. -/
  pow2 : ℕ
  /-- Return phase after completing a simulated decision call. -/
  retPhase : ℕ
  /-- Current weighted-decision query mode. -/
  qMode : ℕ
  /-- Flag indicating whether a best weight has been recorded. -/
  hasBest : ℕ
  /-- Smallest witness weight found so far. -/
  bestW : ℕ
  /-- Simulated Turing machine control-state index. -/
  tmSt : ℕ
  /-- Simulated Turing machine input-head position. -/
  tmInPos : ℕ
  /-- Simulated Turing machine output buffer code. -/
  tmOut : ℕ
  /-- Cached virtual input symbol for the simulated machine. -/
  inSym : ℕ
  /-- Base-packed work-head positions of the simulated machine. -/
  headPack : ℕ
  /-- Base-packed work-tape symbols under the simulated heads. -/
  symPack : ℕ
  /-- Base-packed work-tape write symbols for the current transition. -/
  wPack : ℕ
  /-- Base-packed work-head moves for the current transition. -/
  dPack : ℕ
  /-- Running base multiplier for unpacking per-tape registers. -/
  powW : ℕ
  /-- Current work-tape index during transition unpacking. -/
  tIdx : ℕ
  deriving DecidableEq

/-- Fixed-length `List ℕ` serialization of `PspaceSrchSt`. -/
@[expose] def PspaceSrchSt.toList (s : PspaceSrchSt) : List ℕ :=
  [s.phase, s.n, s.m, s.bIn, s.sVal, s.mhi, s.bShiftPow, s.bStep,
   s.blk, s.e, s.lo, s.hi, s.w0, s.idx, s.acc, s.pow2, s.retPhase, s.qMode,
   s.hasBest, s.bestW, s.tmSt, s.tmInPos, s.tmOut, s.inSym,
   s.headPack, s.symPack, s.wPack, s.dPack, s.powW, s.tIdx]

theorem PspaceSrchSt.toList_eq (s : PspaceSrchSt) :
    s.toList =
      [s.phase, s.n, s.m, s.bIn, s.sVal, s.mhi, s.bShiftPow, s.bStep,
       s.blk, s.e, s.lo, s.hi, s.w0, s.idx, s.acc, s.pow2, s.retPhase, s.qMode,
       s.hasBest, s.bestW, s.tmSt, s.tmInPos, s.tmOut, s.inSym,
       s.headPack, s.symPack, s.wPack, s.dPack, s.powW, s.tIdx] := rfl

/-- Prefix-free binary encoding of `PspaceSrchSt`. -/
@[expose] def encPspaceSrchSt : PspaceSrchSt ↪ List Bool where
  toFun s := encList encNat s.toList
  inj' a b h := by
    have hl := (encList encNat).injective h
    rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29⟩
    rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
      b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29⟩
    simp only [PspaceSrchSt.toList, List.cons.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl
    rfl

/-- Number of free VRAM bits (compressed blocks) required by `pspaceSearchMachine`. -/
@[expose] def pspaceNBlks (k m s : ℕ) : ℕ :=
  2 * m + 2 * k * (2 * s + 1)

theorem pspaceNBlks_eq (k m s : ℕ) : pspaceNBlks k m s = 2 * m + 2 * k * (2 * s + 1) := rfl

/-- Extract the active `SearchQParams` for any oracle-issuing state of `pspaceSearchMachine`. -/
@[expose] def PspaceSrchSt.toQParams (s : PspaceSrchSt) : SearchQParams :=
  if s.phase = 2 then
    ⟨s.n, s.m, s.bIn, 0, 0, 4, 0, 0, s.bStep⟩
  else if s.phase = 4 then
    let isC := if s.qMode = 2 ∨ s.qMode = 3 then 1 else 0
    ⟨s.n, s.m, s.bIn, s.blk, isC, s.qMode, s.e, s.w0, (s.lo + s.hi) / 2⟩
  else if s.phase = 6 ∨ s.phase = 13 then
    ⟨s.n, s.m, s.bIn, s.blk, 0, 1, s.e, s.w0, s.w0⟩
  else if s.phase = 9 then
    ⟨s.n, s.m, s.bIn, s.blk, 0, 2, s.e, s.w0, s.w0 - s.acc⟩
  else
    ⟨s.n, s.m, s.bIn, 0, 0, 4, 0, 0, 0⟩

theorem PspaceSrchSt.toQParams_eq (s : PspaceSrchSt) :
    s.toQParams =
      if s.phase = 2 then ⟨s.n, s.m, s.bIn, 0, 0, 4, 0, 0, s.bStep⟩
      else if s.phase = 4 then
        let isC := if s.qMode = 2 ∨ s.qMode = 3 then 1 else 0
        ⟨s.n, s.m, s.bIn, s.blk, isC, s.qMode, s.e, s.w0, (s.lo + s.hi) / 2⟩
      else if s.phase = 6 ∨ s.phase = 13 then ⟨s.n, s.m, s.bIn, s.blk, 0, 1, s.e, s.w0, s.w0⟩
      else if s.phase = 9 then ⟨s.n, s.m, s.bIn, s.blk, 0, 2, s.e, s.w0, s.w0 - s.acc⟩
      else ⟨s.n, s.m, s.bIn, 0, 0, 4, 0, 0, 0⟩ := rfl

/-- Implicit-query catalytic logspace machine for general `PSPACE` minimum-weight search
(`thm:srch`, `search.tex:125-250`). -/
@[simps -isSimp, expose] def pspaceSearchMachine (k : ℕ) (spec : PspaceTmSpec k)
    (mFn bInFn sFn : ℕ → ℕ)
    (bitPos : ℕ × ℕ × ℕ → Option ℕ) :
    CatalyticImplicitOracleMachine PspaceSrchSt SearchQSt where
  init := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  stepOp s :=
    let bIdx := srchBIdx s.m
    let bCat := srchBCat s.m
    let blkLen := srchBlockLen s.m
    let W := 2 * s.sVal + 1
    if s.phase = 0 then some (.readInput s.n)
    else if s.phase = 2 then none
    else if s.phase = 4 then if s.lo < s.hi then none else some .nop
    else if s.phase = 6 then if s.e < s.m then none else some (.emitBit true)
    else if s.phase = 7 then
      if s.idx < bCat then some (.readCat (s.blk * blkLen + s.e * bCat + s.idx)) else some .nop
    else if s.phase = 8 then
      if s.idx < s.bIn then
        match bitPos (s.n, s.e, s.idx) with
        | some addr => some (.readInput addr)
        | none => some .nop
      else some .nop
    else if s.phase = 9 then none
    else if s.phase = 10 then
      if s.e < s.m - 1 ∧ s.idx < bCat then
        some (.readCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx))
      else some .nop
    else if s.phase = 11 then
      some (.writeCat (s.blk * blkLen + s.e * bCat + s.idx) (decide (s.lo = 1)))
    else if s.phase = 12 then
      if s.idx < bIdx then
        some (.writeCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx) (decide (s.acc % 2 = 1)))
      else
        some (.writeCat (srchVramPos s.m s.blk) false)
    else if s.phase = 13 then if s.e < s.m then none else some .nop
    else if s.phase = 14 then some (.emitBit (decide (s.lo = 1)))
    else if s.phase = 16 then
      if s.idx < bIdx then some (.readCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx))
      else some .nop
    else if s.phase = 19 then
      if s.e < s.m - 1 ∧ s.idx < bCat then
        some (.readCat (s.blk * blkLen + s.e * bCat + s.idx))
      else some .nop
    else if s.phase = 40 then
      some (.writeCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx) (decide (s.lo = 1)))
    else if s.phase = 41 then
      if s.idx < bCat then
        some (.writeCat (s.blk * blkLen + s.e * bCat + s.idx) (decide (s.acc % 2 = 1)))
      else some .nop
    else if s.phase = 25 then some (.emitBit true)
    else if s.phase = 20 then
      if s.idx < 2 * k * W then
        some (.writeCat (srchVramPos s.m (2 * s.m + s.idx)) false)
      else some .nop
    else if s.phase = 22 then
      if s.tmSt = spec.nSt then some .nop
      else if s.tmInPos = 0 ∨ 2 * s.n + 2 + s.m ≤ s.tmInPos then some .nop
      else
        let p := s.tmInPos - 1
        if p < 2 * s.n then
          if p % 2 = 0 then some .nop else some (.readInput (p / 2))
        else if p = 2 * s.n then some .nop
        else some (.readCat (srchVramPos s.m (p - (2 * s.n + 1))))
    else if s.phase = 23 then
      if s.tIdx < k then
        let pos := (s.headPack / s.powW) % W
        some (.readCat (srchVramPos s.m (2 * s.m + 2 * (s.tIdx * W + pos))))
      else some .nop
    else if s.phase = 24 then
      let pos := (s.headPack / s.powW) % W
      some (.readCat (srchVramPos s.m (2 * s.m + 2 * (s.tIdx * W + pos) + 1)))
    else if s.phase = 28 then
      if s.tIdx < k then
        let wc := s.wPack % 4
        let pos := (s.headPack / s.powW) % W
        if wc = 0 then some .nop
        else some (.writeCat (srchVramPos s.m (2 * s.m + 2 * (s.tIdx * W + pos))) (decide (2 ≤ wc)))
      else some .nop
    else if s.phase = 29 then
      let wc := s.wPack % 4
      let pos := (s.headPack / s.powW) % W
      if wc = 0 then some .nop
      else some (.writeCat (srchVramPos s.m (2 * s.m + 2 * (s.tIdx * W + pos) + 1))
        (decide (wc = 3)))
    else if s.phase = 31 then
      if s.e < s.m then some (.readCat (srchVramPos s.m s.e)) else some .nop
    else if s.phase = 32 then
      if s.idx < s.bIn then
        match bitPos (s.n, s.e, s.idx) with
        | some addr => some (.readInput addr)
        | none => some .nop
      else some .nop
    else if s.phase = 33 then
      if s.idx < s.m then some (.readCat (srchVramPos s.m s.idx)) else some .nop
    else if s.phase = 34 then
      some (.writeCat (srchVramPos s.m (s.m + s.idx)) (decide (s.lo = 1)))
    else if s.phase = 35 then
      if s.idx < s.m then some (.readCat (srchVramPos s.m s.idx)) else some .nop
    else if s.phase = 36 then
      some (.writeCat (srchVramPos s.m s.idx) (decide (s.lo = 0)))
    else if s.phase = 37 then some (.emitBit true)
    else if s.phase = 38 then
      if s.idx < s.m then some (.readCat (srchVramPos s.m (s.m + s.idx))) else some .nop
    else if s.phase = 39 then some (.emitBit (decide (s.lo = 1)))
    else some .nop
  next arg :=
    let s := arg.1
    let rep := arg.2
    let rb : ℕ := if rep.getD false then 1 else 0
    let bIdx := srchBIdx s.m
    let bCat := srchBCat s.m
    let bShift := srchBShift s.m
    let eHi := srchEHi s.m s.bIn
    let W := 2 * s.sVal + 1
    let nBlks := pspaceNBlks k s.m s.sVal
    if s.phase = 0 then
      if rep.isSome then { s with n := s.n + 1 }
      else
        { s with
          phase := 1, m := mFn s.n, bIn := bInFn s.n, sVal := sFn s.n,
          mhi := 1, bShiftPow := 1, bStep := 1, idx := 0 }
    else if s.phase = 1 then
      if s.idx < eHi then
        { s with
          idx := s.idx + 1,
          mhi := 2 * s.mhi,
          bShiftPow := if s.idx < bShift then 2 * s.bShiftPow else s.bShiftPow,
          bStep := if s.idx < s.bIn + bIdx then 2 * s.bStep else s.bStep }
      else { s with phase := 2 }
    else if s.phase = 2 then
      if rb = 1 then
        if s.m = 0 then { s with phase := 25 } else { s with phase := 3, blk := 0 }
      else { s with phase := 99 }
    else if s.phase = 3 then
      { s with phase := 4, lo := 0, hi := s.mhi - 1, qMode := 0, retPhase := 5 }
    else if s.phase = 4 then
      if s.lo < s.hi then
        let mid := (s.lo + s.hi) / 2
        if rb = 1 then { s with hi := mid } else { s with lo := mid + 1 }
      else { s with phase := s.retPhase }
    else if s.phase = 5 then
      { s with phase := 6, w0 := s.lo, e := 0 }
    else if s.phase = 6 then
      if s.e < s.m then
        if rb = 1 then { s with phase := 7, idx := 0, acc := 0, pow2 := 1 }
        else { s with e := s.e + 1 }
      else { s with phase := 13, e := 0 }
    else if s.phase = 7 then
      if s.idx < bCat then
        { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
      else
        { s with phase := 8, idx := 0, acc := s.acc + 1, pow2 := s.bShiftPow }
    else if s.phase = 8 then
      if s.idx < s.bIn then
        { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
      else if s.acc ≤ s.w0 then { s with phase := 9 }
      else { s with phase := 6, e := s.e + 1 }
    else if s.phase = 9 then
      if rb = 1 then { s with phase := 10, idx := 0 }
      else { s with phase := 6, e := s.e + 1 }
    else if s.phase = 10 then
      if s.e < s.m - 1 ∧ s.idx < bCat then { s with phase := 11, lo := rb }
      else { s with phase := 12, idx := 0, acc := s.e }
    else if s.phase = 11 then
      { s with phase := 10, idx := s.idx + 1 }
    else if s.phase = 12 then
      if s.idx < bIdx then { s with idx := s.idx + 1, acc := s.acc / 2 }
      else if s.blk + 1 < nBlks then { s with phase := 3, blk := s.blk + 1 }
      else { s with phase := 20, blk := s.blk + 1, hasBest := 0, bestW := 0, idx := 0 }
    else if s.phase = 13 then
      if s.e < s.m then { s with phase := 14, lo := if rb = 1 then 0 else 1 }
      else { s with phase := 15 }
    else if s.phase = 14 then
      { s with phase := 13, e := s.e + 1 }
    else if s.phase = 15 then
      if s.blk = 0 then { s with phase := 99 }
      else { s with phase := 16, blk := s.blk - 1, idx := 0, acc := 0, pow2 := 1 }
    else if s.phase = 16 then
      if s.idx < bIdx then
        { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
      else
        { s with
          phase := 4, e := s.acc, lo := 0, hi := s.mhi - 1, qMode := 3, retPhase := 17 }
    else if s.phase = 17 then
      { s with phase := 4, w0 := s.lo, lo := 0, hi := s.mhi - 1, qMode := 2, retPhase := 18 }
    else if s.phase = 18 then
      { s with phase := 19, acc := (s.w0 - s.lo) % s.bShiftPow - 1, idx := 0 }
    else if s.phase = 19 then
      if s.e < s.m - 1 ∧ s.idx < bCat then { s with phase := 40, lo := rb }
      else { s with phase := 41, idx := 0 }
    else if s.phase = 40 then
      { s with phase := 19, idx := s.idx + 1 }
    else if s.phase = 41 then
      if s.idx < bCat then { s with idx := s.idx + 1, acc := s.acc / 2 }
      else { s with phase := 15 }
    else if s.phase = 25 then
      { s with phase := 99 }
    else if s.phase = 20 then
      if s.idx < 2 * k * W then { s with idx := s.idx + 1 }
      else { s with phase := 21, tIdx := 0, headPack := 0 }
    else if s.phase = 21 then
      if s.tIdx < k then { s with headPack := s.headPack * W + s.sVal, tIdx := s.tIdx + 1 }
      else { s with phase := 22, tmSt := spec.q0, tmInPos := 1, tmOut := 0 }
    else if s.phase = 22 then
      if s.tmSt = spec.nSt then { s with phase := 30, e := 0, acc := 0 }
      else
        let inSym' : ℕ :=
          if s.tmInPos = 0 ∨ 2 * s.n + 2 + s.m ≤ s.tmInPos then 0
          else
            let p := s.tmInPos - 1
            if p < 2 * s.n then
              if p % 2 = 0 then 2 else if rb = 1 then 2 else 1
            else if p = 2 * s.n then 1
            else if rb = 1 then 2 else 1
        { s with phase := 23, inSym := inSym', tIdx := 0, symPack := 0, pow2 := 1, powW := 1 }
    else if s.phase = 23 then
      if s.tIdx < k then { s with phase := 24, lo := rb }
      else
        let key := (s.tmSt * 3 + s.inSym) * 3 ^ k + s.symPack
        { s with
          phase := 28,
          tmSt := spec.trNextSt key,
          tmInPos := moveInPosNat (2 * s.n + 1 + s.m) s.tmInPos (spec.trInDir key),
          tmOut := updateTmOut s.tmOut (spec.trOut key),
          wPack := spec.trWritePack key,
          dPack := spec.trDirPack key,
          tIdx := 0, powW := 1 }
    else if s.phase = 24 then
      let cellSym := if s.lo = 0 then 0 else if rb = 0 then 1 else 2
      { s with
        phase := 23,
        symPack := s.symPack + cellSym * s.pow2,
        tIdx := s.tIdx + 1,
        pow2 := 3 * s.pow2,
        powW := s.powW * W }
    else if s.phase = 28 then
      if s.tIdx < k then { s with phase := 29 }
      else { s with phase := 22 }
    else if s.phase = 29 then
      let pos := (s.headPack / s.powW) % W
      let dc := s.dPack % 3
      let newPos := if dc = 0 then pos - 1 else if dc = 2 then pos + 1 else pos
      { s with
        phase := 28,
        headPack := s.headPack - pos * s.powW + newPos * s.powW,
        wPack := s.wPack / 4,
        dPack := s.dPack / 3,
        tIdx := s.tIdx + 1,
        powW := s.powW * W }
    else if s.phase = 30 then
      if s.tmOut = 2 then { s with phase := 31, e := 0, acc := 0 }
      else { s with phase := 35, idx := 0 }
    else if s.phase = 31 then
      if s.e < s.m then
        if rb = 1 then { s with phase := 32, idx := 0, pow2 := 1 }
        else { s with e := s.e + 1 }
      else if s.hasBest = 0 ∨ s.acc < s.bestW then
        { s with phase := 33, hasBest := 1, bestW := s.acc, idx := 0 }
      else { s with phase := 35, idx := 0 }
    else if s.phase = 32 then
      if s.idx < s.bIn then
        { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
      else { s with phase := 31, e := s.e + 1 }
    else if s.phase = 33 then
      if s.idx < s.m then { s with phase := 34, lo := rb }
      else { s with phase := 35, idx := 0 }
    else if s.phase = 34 then
      { s with phase := 33, idx := s.idx + 1 }
    else if s.phase = 35 then
      if s.idx < s.m then { s with phase := 36, lo := rb }
      else { s with phase := 37 }
    else if s.phase = 36 then
      if s.lo = 1 then { s with phase := 35, idx := s.idx + 1 }
      else { s with phase := 20, idx := 0 }
    else if s.phase = 37 then
      { s with phase := 38, idx := 0 }
    else if s.phase = 38 then
      if s.idx < s.m then { s with phase := 39, lo := rb }
      else { s with phase := 15 }
    else if s.phase = 39 then
      { s with phase := 38, idx := s.idx + 1 }
    else s
  halted s := decide (s.phase = 99)
  qInit arg := searchQInit bitPos (arg.1.toQParams, arg.2)
  qMachine := searchQMachine
  qOut := searchQOut

end PspaceMachine

/-! ### 4. Generalized `CompInvN`, Length Bounds & Binary-Search Trace -/

section PspaceTraceHelpers

/-- Generalized compression invariant over `N` catalytic blocks (`0 .. N - 1`), after compressing
the first `blk ≤ N` blocks. -/
@[expose] def CompInvN {m cLen : ℕ} (N : ℕ) (F : Set (Fin m → Bool)) (wIn : Fin m → ℕ)
    (τ₀ : Fin cLen → Bool) (blk : ℕ) (τ : Fin cLen → Bool) (eArr : ℕ → ℕ) : Prop :=
  blk ≤ N ∧
  (∀ j < blk, ∃ hj : eArr j < m,
    IsThresholdElement F (blockWeight wIn τ₀ j) ⟨eArr j, hj⟩ ∧
    BlockCompressed (m := m) τ₀ τ j (eArr j)) ∧
  (∀ j, blk ≤ j → j < N → BlockEq (m := m) τ₀ τ j) ∧
  (∀ p : Fin cLen, N * srchBlockLen m ≤ p.val → τ p = τ₀ p)

theorem compInvN_zero_eq {m cLen N : ℕ} {F : Set (Fin m → Bool)} {wIn : Fin m → ℕ}
    {τ₀ τ : Fin cLen → Bool} {eArr : ℕ → ℕ} (hm_pos : 0 < m)
    (hinv : CompInvN N F wIn τ₀ 0 τ eArr) : τ = τ₀ := by
  obtain ⟨_, _, hbeq, htail⟩ := hinv
  funext p
  by_cases hlt : p.val < N * srchBlockLen m
  · have hbl_pos : 0 < srchBlockLen m := by
      dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]; exact Nat.mul_pos hm_pos (by omega)
    let j := p.val / srchBlockLen m
    have hj : j < N := Nat.div_lt_of_lt_mul (mul_comm N _ ▸ hlt)
    exact hbeq j (Nat.zero_le _) hj p (Nat.div_mul_le_self _ _) (by
      have := Nat.lt_div_mul_add hbl_pos (a := p.val); rw [Nat.succ_mul]; omega)
  · exact htail p (by omega)

/-- Writing to ANY VRAM bit `srchVramPos m v` (`v < N`) preserves `CompInvN N ... N`. -/
theorem compInvN_update_vram {m cLen N : ℕ} {F : Set (Fin m → Bool)} {wIn : Fin m → ℕ}
    {τ₀ τ : Fin cLen → Bool} {eArr : ℕ → ℕ} (hm_pos : 0 < m)
    (hinv : CompInvN N F wIn τ₀ N τ eArr)
    (v : ℕ) (hv : v < N) (hpos : srchVramPos m v < cLen) (b : Bool) :
    CompInvN N F wIn τ₀ N (Function.update τ ⟨srchVramPos m v, hpos⟩ b) eArr := by
  obtain ⟨hN, hcomp, _, htail⟩ := hinv
  have hvp_lt : srchVramPos m v < N * srchBlockLen m := srchVramPos_lt hm_pos hv
  have hvp_blk : v * srchBlockLen m ≤ srchVramPos m v ∧
      srchVramPos m v < (v + 1) * srchBlockLen m :=
    ⟨by dsimp only [srchVramPos_eq]; omega, srchVramPos_lt hm_pos (Nat.lt_succ_self v)⟩
  refine ⟨hN, fun j hj => ?_, fun j hj1 hj2 => by omega, fun p hp => ?_⟩
  · obtain ⟨he, hth, hbc⟩ := hcomp j hj
    refine ⟨he, hth, blockCompressed_update_outside hbc ⟨srchVramPos m v, hpos⟩ b ?_⟩
    rcases lt_trichotomy v j with hlt | rfl | hgt
    · left
      have : (v + 1) * srchBlockLen m ≤ j * srchBlockLen m := Nat.mul_le_mul_right _ hlt
      dsimp only; omega
    · right; right; rfl
    · right; left
      have : (j + 1) * srchBlockLen m ≤ v * srchBlockLen m := Nat.mul_le_mul_right _ hgt
      dsimp only; omega
  · have hne : p ≠ ⟨srchVramPos m v, hpos⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne]; exact htail p hp

theorem length_encPspaceSrchSt_le (s : PspaceSrchSt) (B : ℕ)
    (h0 : s.phase ≤ B) (h1 : s.n ≤ B) (h2 : s.m ≤ B) (h3 : s.bIn ≤ B) (h4 : s.sVal ≤ B)
    (h5 : s.mhi ≤ B) (h6 : s.bShiftPow ≤ B) (h7 : s.bStep ≤ B) (h8 : s.blk ≤ B)
    (h9 : s.e ≤ B) (h10 : s.lo ≤ B) (h11 : s.hi ≤ B) (h12 : s.w0 ≤ B) (h13 : s.idx ≤ B)
    (h14 : s.acc ≤ B) (h15 : s.pow2 ≤ B) (h16 : s.retPhase ≤ B) (h17 : s.qMode ≤ B)
    (h18 : s.hasBest ≤ B) (h19 : s.bestW ≤ B) (h20 : s.tmSt ≤ B) (h21 : s.tmInPos ≤ B)
    (h22 : s.tmOut ≤ B) (h23 : s.inSym ≤ B) (h24 : s.headPack ≤ B) (h25 : s.symPack ≤ B)
    (h26 : s.wPack ≤ B) (h27 : s.dPack ≤ B) (h28 : s.powW ≤ B) (h29 : s.tIdx ≤ B) :
    (encPspaceSrchSt s).length ≤ 60 * (Nat.log2 B + 1) + 30 := by
  have hl : ∀ u, u ≤ B → (encNat u).length ≤ Nat.log2 B + 1 := fun _ hu => length_encNat_le_log2 hu
  have hsum_le : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ B) →
      (encList encNat l).length ≤ l.length * (2 * (Nat.log2 B + 1) + 1) := by
    intro l hmem
    rw [length_encList]
    have h1 : (l.map fun a => 2 * (encNat a).length + 1).sum ≤
        (l.map fun _ => 2 * (Nat.log2 B + 1) + 1).sum := by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hl a (hmem a List.mem_cons_self)
        have ht := ih fun x hx => hmem x (List.mem_cons_of_mem _ hx)
        omega
    have h2 : (l.map fun _ => 2 * (Nat.log2 B + 1) + 1).sum =
        l.length * (2 * (Nat.log2 B + 1) + 1) := by
      simp [List.sum_replicate, smul_eq_mul]
    exact h1.trans_eq h2
  have hmem : ∀ x ∈ s.toList, x ≤ B := by
    intro x hx
    simp only [PspaceSrchSt.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> assumption
  have hlen30 : s.toList.length = 30 := rfl
  have hres := hsum_le s.toList hmem
  rw [hlen30] at hres
  change (encList encNat s.toList).length ≤ _
  linarith

theorem pspace_qOk_of_valid {α : Type} {enc : α ↪ List Bool} {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ}
    (s : PspaceSrchSt) (τ : Fin cLen → Bool) (Bmax : ℕ)
    (hB : max (max (enc x).length cLen)
      (max (2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length)) 4) ≤ Bmax)
    (hv : s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen) :
    let n := (enc x).length
    let m := mFn n
    let bW := srchBFn m (bInFn n)
    (searchQWord wSpec x s.toQParams τ).length ≤ n + m * bW + bW ∧
    (pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos).QReaderSpecAt encSearchQSt (enc x)
      (fun s' τ' => searchQWord wSpec x s'.toQParams τ') s τ (bW + 1)
      (60 * (Nat.log2 Bmax + 1) + 30) (max n cLen) := by
  intro n m bW
  refine ⟨by rw [searchQWord_of_valid (hv := hv)]; exact (length_encWeightedQueryFun ..).le, ?_⟩
  intro pos _
  obtain ⟨tq, htq, hh, hpre, ho, hlen, hact⟩ :=
    searchQMachine_spec_of_valid wSpec x s.toQParams τ hv pos
  have hmono := ComputableInSpace.nat_log2_mono hB
  exact ⟨tq, htq, hh, hpre, ho, fun j hj => (hlen j hj).trans (by omega), hact⟩

theorem pspace_hv_def {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    (x : α) {cLen : ℕ} (s : PspaceSrchSt)
    (h1 : s.n = (enc x).length) (h2 : s.m = mFn (enc x).length)
    (h3 : s.bIn = bInFn (enc x).length)
    (p2 : s.phase ≠ 2) (p4 : s.phase ≠ 4) (p6 : s.phase ≠ 6)
    (p9 : s.phase ≠ 9) (p13 : s.phase ≠ 13) :
    s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
  unfold PspaceSrchSt.toQParams; rw [SearchQParams.valid_iff]
  simp only [p2, p4, p6, p9, p13, or_self, ↓reduceIte, h1, h2, h3]
  exact ⟨trivial, trivial, trivial, Nat.one_lt_two_pow (by dsimp only [srchBFn_eq]; omega),
    Nat.two_pow_pos _, fun h => by omega, fun h _ => absurd rfl h⟩

theorem pspace_qInit_zero_le {α : Type} {enc : α ↪ List Bool} {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ}
    (s : PspaceSrchSt) (τ : Fin cLen → Bool) (Bmax : ℕ)
    (hB : max (max (enc x).length cLen)
      (max (2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length)) 4) ≤ Bmax)
    (hv : s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∨
      (s.toQParams.m = 0 ∧ s.toQParams.bIn = 0 ∧ s.toQParams.thr = 0)) :
    (encSearchQSt ((pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos).qInit (s, 0))).length ≤
      60 * (Nat.log2 Bmax + 1) + 30 := by
  have h1 := length_encSearchQSt_qInit_zero_le wSpec x τ s.toQParams Bmax hB hv
  exact h1.trans (by omega)

/-- Generic binary-search trace for `phase 4` of `pspaceSearchMachine`. -/
theorem pspace_run_binSearch {α : Type} {enc : α ↪ List Bool} {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (wSpec : InputWeightSpec α enc mFn bInFn) (x : α)
    (hm : Monotone mFn) (hb : Monotone bInFn) (R : α × List Bool → Prop) {cLen : ℕ}
    (τ : Fin cLen → Bool) (out : List Bool) (Bmax : ℕ)
    (hB : max (max (enc x).length cLen)
      (max (2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length)) 4) ≤ Bmax)
    (s0 : PspaceSrchSt) (hph : s0.phase = 4)
    (hmEq : s0.m = mFn (enc x).length) (hbEq : s0.bIn = bInFn (enc x).length)
    (hlo_le : s0.lo ≤ s0.hi) (hhi_lt : s0.hi < 2 ^ srchBFn s0.m s0.bIn)
    (hValid : ∀ {lo' hi'}, s0.lo ≤ lo' → lo' ≤ hi' → hi' ≤ s0.hi →
      let s' := { s0 with lo := lo', hi := hi' }
      s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
      (encPspaceSrchSt s').length ≤ 60 * (Nat.log2 Bmax + 1) + 30 ∧
      (encPspaceSrchSt { s' with phase := s0.retPhase }).length ≤
        60 * (Nat.log2 Bmax + 1) + 30 ∧
      ({ s' with phase := s0.retPhase }.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn)
        x cLen))
    (W : Fin (mFn (enc x).length) → ℕ)
    (hW : ∀ {lo' hi'}, s0.lo ≤ lo' → lo' ≤ hi' → hi' ≤ s0.hi →
      searchQueryWeight (wSpec.wIn x) ({ s0 with lo := lo', hi := hi' }).toQParams τ = W)
    (wStar : ℕ) (hw_ge : s0.lo ≤ wStar) (hw_le : wStar ≤ s0.hi)
    (hiff : ∀ t, s0.lo ≤ t → t ≤ s0.hi →
      ((∃ y : Fin (mFn (enc x).length) → Bool, R (x, List.ofFn y) ∧ subsetWeight W y ≤ t) ↔
        wStar ≤ t)) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun (s : PspaceSrchSt) τ' => searchQWord wSpec x s.toQParams τ'
    let bW := srchBFn s0.m s0.bIn
    let Qlen := (enc x).length + s0.m * bW + bW
    ∃ t ≤ bW + 2,
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s0, τ, out⟩ ⟨{ s0 with phase := s0.retPhase, lo := wStar, hi := wStar }, τ, out⟩
        t (60 * (Nat.log2 Bmax + 1) + 30) Qlen (bW + 1) (max (enc x).length cLen) := by
  intro M A qWord bW Qlen
  classical
  have hQok : ∀ s' : PspaceSrchSt,
      s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (qWord s' τ).length ≤ Qlen ∧
      M.QReaderSpecAt encSearchQSt (enc x) qWord s' τ (bW + 1)
        (60 * (Nat.log2 Bmax + 1) + 30) (max (enc x).length cLen) := fun s' hv' => by
    simpa [M, qWord, Qlen, bW, hmEq, hbEq] using
      pspace_qOk_of_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s' τ Bmax hB hv'
  suffices hgen : ∀ (d : ℕ) (lo hi : ℕ), hi - lo < 2 ^ d → s0.lo ≤ lo → lo ≤ wStar →
      wStar ≤ hi → hi ≤ s0.hi →
      ∃ t ≤ d + 1,
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨{ s0 with lo := lo, hi := hi }, τ, out⟩
          ⟨{ s0 with phase := s0.retPhase, lo := wStar, hi := wStar }, τ, out⟩
          t (60 * (Nat.log2 Bmax + 1) + 30) Qlen (bW + 1) (max (enc x).length cLen) by
    have hd : s0.hi - s0.lo < 2 ^ bW := by dsimp [bW]; omega
    obtain ⟨t, ht, hrun⟩ := hgen bW s0.lo s0.hi hd le_rfl hw_ge hw_le le_rfl
    exact ⟨t, by omega, hrun⟩
  intro d
  induction d with
  | zero =>
    intro lo hi hd hlo1 hlo2 hhi1 hhi2
    have heq : lo = hi := by simp at hd; omega
    have hw : lo = wStar := by omega
    subst heq; subst hw
    obtain ⟨hv', hlen', hlenR, hvR⟩ := hValid hlo1 le_rfl hhi2
    refine ⟨1, by omega, StepRun.single ?_ (by simp [M, pspaceSearchMachine, hph])
      ⟨hlen', pspace_qInit_zero_le wSpec x _ τ Bmax hB (Or.inl hv')⟩
      ⟨hlenR, pspace_qInit_zero_le wSpec x _ τ Bmax hB (Or.inl hvR)⟩
      (fun op hop => by
        simp only [M, pspaceSearchMachine, hph, show (4 : ℕ) ≠ 0 by omega,
          show (4 : ℕ) ≠ 2 by omega, Nat.lt_irrefl, ↓reduceIte, Option.some.injEq] at hop
        subst hop; exact ⟨trivial, Nat.zero_le _⟩)
      (fun hnone => by simp [M, pspaceSearchMachine, hph] at hnone)⟩
    unfold M pspaceSearchMachine; dsimp only [CatalyticImplicitOracleMachine.step_eq]; simp [hph,
      execCatOpSem_eq]
  | succ d ih =>
    intro lo hi hd hlo1 hlo2 hhi1 hhi2
    obtain ⟨hv', hlen', hlenR, hvR⟩ := hValid hlo1 (hlo2.trans hhi1) hhi2
    by_cases hlt : lo < hi
    · set mid := (lo + hi) / 2
      have hmid_lo : s0.lo ≤ mid := by omega
      have hmid_hi : mid ≤ s0.hi := by omega
      have hmem_iff : qWord { s0 with lo := lo, hi := hi } τ ∈ A ↔ wStar ≤ mid := by
        dsimp only [qWord, A]; rw [searchQWord_of_valid (hv := hv')]
        change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
            (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb)
            (searchQueryOf wSpec x _ τ hv') ∈ _ ↔ _
        rw [mem_weightedDecisionOracle_iff]
        rw [mem_weightedDecisionLang_searchQueryOf]
        rw [hW hlo1 (hlo2.trans hhi1) hhi2]
        have hthr_eq : ({ s0 with lo := lo, hi := hi } : PspaceSrchSt).toQParams.thr = mid := by
          unfold PspaceSrchSt.toQParams; simp [hph, mid]
        rw [hthr_eq]; exact hiff mid hmid_lo hmid_hi
      by_cases hwm : wStar ≤ mid
      · have hor : decide (qWord { s0 with lo := lo, hi := hi } τ ∈ A) = true :=
          decide_eq_true (hmem_iff.mpr hwm)
        rw [hph] at hor
        have hstep1 : M.step A qWord (enc x) ⟨{ s0 with lo := lo, hi := hi }, τ, out⟩ =
            ⟨{ s0 with lo := lo, hi := mid }, τ, out⟩ := by
          unfold M pspaceSearchMachine; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [hph, show ¬ (4 : ℕ) = 99 by omega, decide_false, Bool.false_eq_true,
            ↓reduceIte, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 2 by omega, hlt, hor,
            Option.getD_some, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 3 by omega, mid]
        obtain ⟨hvN, hlenN, _, _⟩ := hValid hlo1 (by omega) hmid_hi
        have h1 := StepRun.single hstep1 (by simp [M, pspaceSearchMachine, hph])
          ⟨hlen', pspace_qInit_zero_le wSpec x _ τ Bmax hB (Or.inl hv')⟩
          ⟨hlenN, pspace_qInit_zero_le wSpec x _ τ Bmax hB (Or.inl hvN)⟩
          (fun op hop => by simp [M, pspaceSearchMachine, hph, hlt] at hop)
          (fun _ => hQok _ hv')
        obtain ⟨t2, ht2, h2⟩ := ih lo mid (by rw [pow_succ] at hd; omega) hlo1 hlo2 hwm hmid_hi
        exact ⟨1 + t2, by omega, h1.trans h2⟩
      · have hor : decide (qWord { s0 with lo := lo, hi := hi } τ ∈ A) = false :=
          decide_eq_false (mt hmem_iff.mp hwm)
        rw [hph] at hor
        have hstep1 : M.step A qWord (enc x) ⟨{ s0 with lo := lo, hi := hi }, τ, out⟩ =
            ⟨{ s0 with lo := mid + 1, hi := hi }, τ, out⟩ := by
          unfold M pspaceSearchMachine; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [hph, show ¬ (4 : ℕ) = 99 by omega, decide_false, Bool.false_eq_true,
            ↓reduceIte, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 2 by omega, hlt, hor,
            Option.getD_some, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 3 by omega,
            show (0 : ℕ) ≠ 1 by omega, mid]
        obtain ⟨hvN, hlenN, _, _⟩ := hValid (lo' := mid + 1) (hi' := hi) (by omega) (by omega) hhi2
        have h1 := StepRun.single hstep1 (by simp [M, pspaceSearchMachine, hph])
          ⟨hlen', pspace_qInit_zero_le wSpec x _ τ Bmax hB (Or.inl hv')⟩
          ⟨hlenN, pspace_qInit_zero_le wSpec x _ τ Bmax hB (Or.inl hvN)⟩
          (fun op hop => by simp [M, pspaceSearchMachine, hph, hlt] at hop)
          (fun _ => hQok _ hv')
        obtain ⟨t2, ht2, h2⟩ :=
          ih (mid + 1) hi (by rw [pow_succ] at hd; omega) (by omega) (by omega) hhi1 hhi2
        exact ⟨1 + t2, by omega, h1.trans h2⟩
    · have heq : lo = hi := by omega
      have hw : lo = wStar := by omega
      subst heq; subst hw
      refine ⟨1, by omega, StepRun.single ?_ (by simp [M, pspaceSearchMachine, hph])
        ⟨hlen', pspace_qInit_zero_le wSpec x _ τ Bmax hB (Or.inl hv')⟩
        ⟨hlenR, pspace_qInit_zero_le wSpec x _ τ Bmax hB (Or.inl hvR)⟩
        (fun op hop => by
          simp only [M, pspaceSearchMachine, hph, show (4 : ℕ) ≠ 0 by omega,
            show (4 : ℕ) ≠ 2 by omega, Nat.lt_irrefl, ↓reduceIte, Option.some.injEq] at hop
          subst hop; exact ⟨trivial, Nat.zero_le _⟩)
        (fun hnone => by simp [M, pspaceSearchMachine, hph] at hnone)⟩
      unfold M pspaceSearchMachine; dsimp only [CatalyticImplicitOracleMachine.step_eq]; simp [hph,
        execCatOpSem_eq]

end PspaceTraceHelpers

end Papers.arxiv_2512_09374
