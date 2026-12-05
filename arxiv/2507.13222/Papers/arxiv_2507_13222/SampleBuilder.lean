module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13222.LearningDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OneWorkTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Linear-Time Sample Assembly for Arthur–Merlin Learning Reductions

Provides linear-overhead one-work-tape `MultiTapeTM` implementations of:

* `chunkPrefix k z ρ`: splits a flat random bitstring `ρ` into `k`-bit blocks and prepends prefix
  `z` to each block, running in time `O(|input| + |output|)` and workspace `O(|z| + k)`.
* `zipLabels (y, xs)`: zips a list of input bitstrings `xs` with Merlin's label bitstring `y` into
  `encSample (xs.zip y)` in strict linear time `O(|y| + |encList encBits xs|)`.
* `buildSample k z ρ y`: composes `chunkPrefix` and `zipLabels` to assemble a labeled PAC sample
  from Arthur's coins and Merlin's labels without quadratic sample-size overhead.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.OneWorkTape

/-! ### 1. Pure definitions and block-assembly identities -/

/-- Splits `ρ` into consecutive `k`-bit chunks (for `k ≥ 1`) and prepends `z` to each chunk. -/
@[expose] def chunkPrefix (k : ℕ) (z : List Bool) : List Bool → List (List Bool)
  | [] => []
  | b :: rest =>
    if k = 0 then []
    else (z ++ (b :: rest).take k) :: chunkPrefix k z ((b :: rest).drop k)
termination_by ρ => ρ.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

theorem chunkPrefix_nil (k : ℕ) (z : List Bool) : chunkPrefix k z [] = [] := by
  simp [chunkPrefix]

theorem chunkPrefix_zero (z ρ : List Bool) : chunkPrefix 0 z ρ = [] := by
  cases ρ <;> simp [chunkPrefix]

theorem chunkPrefix_cons_of_pos {k : ℕ} (hk : 0 < k) (z : List Bool) (b : Bool) (rest : List Bool) :
    chunkPrefix k z (b :: rest) =
      (z ++ (b :: rest).take k) :: chunkPrefix k z ((b :: rest).drop k) := by
  rw [chunkPrefix]
  simp [Nat.ne_of_gt hk]

theorem chunkPrefix_append_of_length {k : ℕ} (hk : 0 < k) (z u v : List Bool)
    (hu : u.length = k) :
    chunkPrefix k z (u ++ v) = (z ++ u) :: chunkPrefix k z v := by
  cases u with
  | nil => simp at hu; omega
  | cons b us =>
    rw [List.cons_append, chunkPrefix_cons_of_pos hk]
    have h1 : (b :: (us ++ v)).take k = b :: us := by
      rw [← List.cons_append, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have h2 : (b :: (us ++ v)).drop k = v := by
      rw [← List.cons_append, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega), List.nil_append]
    rw [h1, h2]

theorem chunkPrefix_flatten_ofFn {s k : ℕ} (hk : 0 < k) (z : List Bool)
    (blocks : Fin s → Fin k → Bool) :
    chunkPrefix k z (List.flatten (List.ofFn fun j : Fin s => List.ofFn (blocks j))) =
      List.ofFn fun j : Fin s => z ++ List.ofFn (blocks j) := by
  induction s with
  | zero => simp [chunkPrefix]
  | succ s ih =>
    rw [List.ofFn_succ, List.flatten_cons,
      chunkPrefix_append_of_length hk z _ _ (by simp), ih, List.ofFn_succ]

/-- Assemble a labeled PAC sample from `k`-bit block stream `ρ`, common prefix `z`, and label
bitstring `y`. -/
@[expose] def buildSample (k : ℕ) (z ρ y : List Bool) : List (List Bool × Bool) :=
  (chunkPrefix k z ρ).zip y

theorem buildSample_eq_zip (k : ℕ) (z ρ y : List Bool) :
    buildSample k z ρ y = (chunkPrefix k z ρ).zip y := rfl

theorem length_buildSample (k : ℕ) (z ρ y : List Bool) :
    (buildSample k z ρ y).length = min (chunkPrefix k z ρ).length y.length :=
  List.length_zip

theorem buildSample_flatten_ofFn {s k : ℕ} (hk : 0 < k) (z : List Bool)
    (blocks : Fin s → Fin k → Bool) (labels : Fin s → Bool) :
    buildSample k z (List.flatten (List.ofFn fun j : Fin s => List.ofFn (blocks j)))
        (List.ofFn labels) =
      List.ofFn fun j : Fin s => (z ++ List.ofFn (blocks j), labels j) := by
  rw [buildSample, chunkPrefix_flatten_ofFn hk]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

theorem length_encList_chunkPrefix_le {k : ℕ} (hk : 0 < k) (z ρ : List Bool) :
    (encList encBits (chunkPrefix k z ρ)).length ≤
      (ρ.length / k + 1) * (2 * z.length + 2 * k + 1) := by
  obtain ⟨L, hL⟩ : ∃ L, ρ.length = L := ⟨_, rfl⟩
  induction L using Nat.strong_induction_on generalizing ρ with
  | ind L ih =>
    cases ρ with
    | nil => simp [chunkPrefix_nil, encList_nil]
    | cons b rest =>
      rw [chunkPrefix_cons_of_pos hk, encList_cons, encBits_apply, List.length_append, length_frame,
        List.length_append]
      have htake : ((b :: rest).take k).length ≤ k := List.length_take_le k _
      by_cases hlt : (b :: rest).length < k
      · have hdrop : (b :: rest).drop k = [] := List.drop_eq_nil_iff.mpr hlt.le
        rw [hdrop, chunkPrefix_nil, encList_nil, List.length_nil, add_zero]
        have h1 : 1 ≤ (b :: rest).length / k + 1 := Nat.succ_pos _
        calc 2 * (z.length + ((b :: rest).take k).length) + 1
            ≤ 2 * z.length + 2 * k + 1 := by omega
          _ = 1 * (2 * z.length + 2 * k + 1) := (Nat.one_mul _).symm
          _ ≤ ((b :: rest).length / k + 1) * (2 * z.length + 2 * k + 1) :=
              Nat.mul_le_mul_right _ h1
      · have hge : k ≤ (b :: rest).length := by omega
        have hdrop_lt : ((b :: rest).drop k).length < L := by
          rw [List.length_drop]; omega
        have hrec := ih _ hdrop_lt ((b :: rest).drop k) rfl
        have hdiv : ((b :: rest).drop k).length / k + 1 = (b :: rest).length / k := by
          rw [List.length_drop]
          have hsub := Nat.div_eq_sub_div hk hge
          omega
        rw [hdiv] at hrec
        have hstep : 2 * (z.length + ((b :: rest).take k).length) + 1 +
            (b :: rest).length / k * (2 * z.length + 2 * k + 1) ≤
            ((b :: rest).length / k + 1) * (2 * z.length + 2 * k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega

/-! ### 2. Linear-time `chunkPrefixTM` (one work tape) -/

private inductive ChunkState where
  | copyZTag
  | copyZBit
  | copyKTag (hasK : Bool)
  | copyKBit
  | rewind
  | emitZTag
  | emitZBit
  | emitRho
  | emitRhoBit (b : Bool)
  deriving DecidableEq

private def ChunkState.toFin : ChunkState → Fin 11
  | .copyZTag => 0
  | .copyZBit => 1
  | .copyKTag false => 2
  | .copyKTag true => 3
  | .copyKBit => 4
  | .rewind => 5
  | .emitZTag => 6
  | .emitZBit => 7
  | .emitRho => 8
  | .emitRhoBit false => 9
  | .emitRhoBit true => 10

private instance : Finite ChunkState :=
  Finite.of_injective ChunkState.toFin fun a b h => by
    rcases a with _ | _ | (_ | _) | _ | _ | _ | _ | _ | (_ | _) <;>
      rcases b with _ | _ | (_ | _) | _ | _ | _ | _ | _ | (_ | _) <;>
      simp_all [ChunkState.toFin]

private def chunkPrefixMachine : MultiTapeMachine 1 Bool ChunkState Empty Id :=
  let mk (i : SignType) (w : Option (Option Bool)) (d : SignType) (o : Option Bool)
      (s : Option ChunkState) : Action 1 Bool ChunkState :=
    { inputTape := i, workTapes := fun _ => (w, d), output := o, state := s }
  MultiTapeMachine.ofTr .copyZTag fun state input work =>
    match state, input, work 0 with
    | .copyZTag, some true, _ => mk 1 (some (some true)) 1 none (some .copyZBit)
    | .copyZTag, some false, _ => mk 1 (some (some false)) 1 none (some (.copyKTag false))
    | .copyZTag, none, _ => mk 0 none 0 none none
    | .copyZBit, some b, _ => mk 1 (some (some b)) 1 none (some .copyZTag)
    | .copyZBit, none, _ => mk 0 none 0 none none
    | .copyKTag _, some true, _ => mk 1 none 0 none (some .copyKBit)
    | .copyKTag false, some false, _ => mk 0 none 0 none none
    | .copyKTag true, some false, _ => mk 1 none (-1) none (some .rewind)
    | .copyKTag _, none, _ => mk 0 none 0 none none
    | .copyKBit, some _, _ => mk 1 (some (some true)) 1 none (some (.copyKTag true))
    | .copyKBit, none, _ => mk 0 none 0 none none
    | .rewind, _, some _ => mk 0 none (-1) none (some .rewind)
    | .rewind, none, none => mk 0 none 0 none none
    | .rewind, some _, none => mk 0 none 1 none (some .emitZTag)
    | .emitZTag, _, some true => mk 0 none 1 (some true) (some .emitZBit)
    | .emitZTag, _, some false => mk 0 none 1 none (some .emitRho)
    | .emitZTag, _, none => mk 0 none 0 none none
    | .emitZBit, _, some a => mk 0 none 1 (some a) (some .emitZTag)
    | .emitZBit, _, none => mk 0 none 0 none none
    | .emitRho, some a, some _ => mk 1 none 1 (some true) (some (.emitRhoBit a))
    | .emitRho, none, some _ => mk 0 none 0 (some false) none
    | .emitRho, _, none => mk 0 none (-1) (some false) (some .rewind)
    | .emitRhoBit a, _, _ => mk 0 none 0 (some a) (some .emitRho)

private def chunkPrefixTM : MultiTapeTM 1 Bool ChunkState := chunkPrefixMachine.toTM

private def chunkTr (state : ChunkState) (input work : Option Bool) : Action 1 Bool ChunkState :=
  MultiTapeMachine.Action.emptyOracleEquiv
    (chunkPrefixMachine.tr state input (fun _ => work) Empty.elim)

private lemma tr_chunkPrefixTM (s : ChunkState) (x y : Option Bool) :
    chunkPrefixTM.tr s x (fun _ => y) = chunkTr s x y := by
  simp [chunkPrefixTM, chunkTr, chunkPrefixMachine, MultiTapeMachine.toTM,
    MultiTapeMachine.ofTr_tr]

private lemma length_flatMap_pair (u : List Bool) :
    (u.flatMap fun b => [true, b]).length = 2 * u.length := by
  induction u with
  | nil => simp
  | cons b bs ih => simp [ih]; omega

private lemma frame_eq_flatMap_append (u : List Bool) :
    frame u = (u.flatMap fun b => [true, b]) ++ [false] := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [frame_cons, ih]

private lemma frame_append_eq (u v : List Bool) :
    frame (u ++ v) = (u.flatMap fun b => [true, b]) ++ frame v := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [frame_cons, ih]

private lemma tapeOfList_frame_rep {z : List Bool} {k i : ℕ} (hi : i < k) :
    tapeOfList (frame z ++ List.replicate k true) ((2 * z.length + 1 + i : ℕ) : ℤ) = some true := by
  rw [tapeOfList_ofNat, ← length_frame z, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_replicate, ite_eq_left hi]

private lemma chunkTr_rewind_some (x : Option Bool) (b : Bool) :
    chunkTr .rewind x (some b) =
      { inputTape := 0, workTapes := fun _ => (none, -1), output := none, state := some .rewind } :=
  by cases x <;> simp [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr]

private lemma chunkTr_emitZTag_true (x : Option Bool) :
    chunkTr .emitZTag x (some true) =
      { inputTape := 0, workTapes := fun _ => (none, 1), output := some true,
        state := some .emitZBit } :=
  by cases x <;> simp [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr]

private lemma chunkTr_emitZTag_false (x : Option Bool) :
    chunkTr .emitZTag x (some false) =
      { inputTape := 0, workTapes := fun _ => (none, 1), output := none, state := some .emitRho } :=
  by cases x <;> simp [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr]

private lemma chunkTr_emitZBit_some (x : Option Bool) (a : Bool) :
    chunkTr .emitZBit x (some a) =
      { inputTape := 0, workTapes := fun _ => (none, 1), output := some a,
        state := some .emitZTag } :=
  by cases x <;> simp [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr]

private lemma chunkTr_emitRho_none (x : Option Bool) :
    chunkTr .emitRho x none =
      { inputTape := 0, workTapes := fun _ => (none, -1), output := some false,
        state := some .rewind } :=
  by cases x <;> simp [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr]

private lemma chunkTr_emitRhoBit (a : Bool) (x y : Option Bool) :
    chunkTr (.emitRhoBit a) x y =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some a,
        state := some .emitRho } :=
  by cases x <;> cases y <;> simp [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr]

private lemma seg_two_step_trans {Q : Type} {w : List Bool}
    {M : MultiTapeTM 1 Bool Q} {S : Finset ℤ} {c₀ c₁ c₂ c₃ : Cfg 1 Bool Q w} {t t' : ℕ}
    (h₀ : c₀.workTapePos 0 ∈ S) (h₁ : c₁.workTapePos 0 ∈ S) (h₂ : c₂.workTapePos 0 ∈ S)
    (s₁ : M.step c₀ = c₁) (s₂ : M.step c₁ = c₂) (rest : Seg M S c₂ c₃ t)
    (ht : 1 + (1 + t) ≤ t') :
    Seg M S c₀ c₃ t' :=
  ((Seg.single h₀ s₁ h₁).trans ((Seg.single h₁ s₂ h₂).trans rest)).mono ht

private lemma seg_chunk_copyZ {z v : List Bool} {M i : ℕ} (hi : i ≤ z.length)
    (hM : 2 * z.length + 1 ≤ M) :
    Seg chunkPrefixTM (cells M)
      (cfgAt (frame z ++ v) (some .copyZTag) (2 * i + 1)
        (tapeOfList ((z.take i).flatMap fun b => [true, b])) ((2 * i : ℕ) : ℤ) [])
      (cfgAt (frame z ++ v) (some (.copyKTag false)) (2 * z.length + 2)
        (tapeOfList (frame z)) ((2 * z.length + 1 : ℕ) : ℤ) [])
      (2 * (z.length - i) + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, z.length - i = d := ⟨_, rfl⟩
  have hn := length_frame_append z v
  induction d generalizing i with
  | zero =>
    obtain rfl : i = z.length := by omega
    rw [List.take_length]
    simp only [Nat.sub_self, Nat.mul_zero, zero_add]
    have s_end : chunkPrefixTM.step
        (cfgAt (frame z ++ v) (some .copyZTag) (2 * z.length + 1)
          (tapeOfList (z.flatMap fun b => [true, b])) ((2 * z.length : ℕ) : ℤ) []) =
        cfgAt (frame z ++ v) (some (.copyKTag false)) (2 * z.length + 2)
          (tapeOfList (frame z)) ((2 * z.length + 1 : ℕ) : ℤ) [] := by
      rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by omega)]
      have hx : inputAt (frame z ++ v) (2 * z.length + 1) = some false := by
        simpa [inputAt] using getElem?_frame_append_length z v
      have ht : Function.update (tapeOfList (z.flatMap fun b => [true, b]))
          ((2 * z.length : ℕ) : ℤ) (some false) = tapeOfList (frame z) := by
        rw [frame_eq_flatMap_append, tapeOfList_append_single, length_flatMap_pair]
      simp only [hx, chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : 2 * z.length + 1 ≤ (frame z ++ v).length),
        SignType.coe_one, List.append_nil, Option.toList_none, ht]
      exact cfgAt_congr (by omega) (by push_cast; omega)
    exact Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
      (cfgAt_mem_cells (by omega) (by omega))
  | succ d ih =>
    have hi' : i < z.length := by omega
    obtain ⟨h₁, h₂⟩ := getElem?_frame_append z v hi'
    have hlen_fm : ((z.take i).flatMap fun b => [true, b]).length = 2 * i := by
      rw [length_flatMap_pair, List.length_take, min_eq_left hi'.le]
    set prefW := (z.take i).flatMap fun b => [true, b]
    have s₁ : chunkPrefixTM.step
        (cfgAt (frame z ++ v) (some .copyZTag) (2 * i + 1) (tapeOfList prefW)
          ((2 * i : ℕ) : ℤ) []) =
        cfgAt (frame z ++ v) (some .copyZBit) (2 * i + 2) (tapeOfList (prefW ++ [true]))
          ((2 * i + 1 : ℕ) : ℤ) [] := by
      rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by omega)]
      have hx : inputAt (frame z ++ v) (2 * i + 1) = some true := by simpa [inputAt] using h₁
      have ht : Function.update (tapeOfList prefW) ((2 * i : ℕ) : ℤ) (some true) =
          tapeOfList (prefW ++ [true]) := by rw [tapeOfList_append_single, hlen_fm]
      simp only [hx, chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : 2 * i + 1 ≤ (frame z ++ v).length),
        SignType.coe_one, List.append_nil, Option.toList_none, ht]
      exact cfgAt_congr (by omega) (by push_cast; omega)
    have s₂ : chunkPrefixTM.step
        (cfgAt (frame z ++ v) (some .copyZBit) (2 * i + 2) (tapeOfList (prefW ++ [true]))
          ((2 * i + 1 : ℕ) : ℤ) []) =
        cfgAt (frame z ++ v) (some .copyZTag) (2 * (i + 1) + 1)
          (tapeOfList ((z.take (i + 1)).flatMap fun b => [true, b]))
          ((2 * (i + 1) : ℕ) : ℤ) [] := by
      rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by omega)]
      have hx : inputAt (frame z ++ v) (2 * i + 2) = some z[i] := by simpa [inputAt] using h₂
      have hfm : (z.take (i + 1)).flatMap (fun b => [true, b]) = (prefW ++ [true]) ++ [z[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        simp [prefW]
      have ht : Function.update (tapeOfList (prefW ++ [true])) ((2 * i + 1 : ℕ) : ℤ) (some z[i]) =
          tapeOfList ((z.take (i + 1)).flatMap fun b => [true, b]) := by
        have hlen2 : (prefW ++ [true]).length = 2 * i + 1 := by simp [hlen_fm]
        rw [hfm, ← hlen2]
        exact (tapeOfList_append_single (prefW ++ [true]) z[i]).symm
      simp only [hx, chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : 2 * i + 2 ≤ (frame z ++ v).length),
        SignType.coe_one, List.append_nil, Option.toList_none, ht]
      exact cfgAt_congr (by omega) (by push_cast; omega)
    exact seg_two_step_trans (cfgAt_mem_cells (by omega) (by omega))
      (cfgAt_mem_cells (by omega) (by omega)) (cfgAt_mem_cells (by omega) (by omega))
      s₁ s₂ (ih (i := i + 1) (by omega) (by omega)) (by omega)

private lemma seg_chunk_copyK {z ρ : List Bool} {k i : ℕ} (hi : i ≤ k) (hk : 0 < k) :
    let w := frame z ++ frame (List.replicate k true) ++ ρ
    let M := 2 * z.length + 1 + k
    Seg chunkPrefixTM (cells M)
      (cfgAt w (some (.copyKTag (decide (0 < i)))) ((frame z).length + 2 * i + 1)
        (tapeOfList (frame z ++ List.replicate i true)) (((frame z).length + i : ℕ) : ℤ) [])
      (cfgAt w (some .rewind) ((frame z).length + (frame (List.replicate k true)).length + 1)
        (tapeOfList (frame z ++ List.replicate k true)) ((M : ℤ) - 1) [])
      (2 * (k - i) + 1) := by
  intro w M
  obtain ⟨d, hd⟩ : ∃ d, k - i = d := ⟨_, rfl⟩
  have hw_len : w.length = 2 * z.length + 1 + (2 * k + 1) + ρ.length := by
    simp only [w, List.length_append, length_frame, List.length_replicate]
  have hfz : (frame z).length = 2 * z.length + 1 := length_frame z
  have hfk : (frame (List.replicate k true)).length = 2 * k + 1 := by
    rw [length_frame, List.length_replicate]
  induction d generalizing i with
  | zero =>
    obtain rfl : k = i := by omega
    simp only [Nat.sub_self, Nat.mul_zero, zero_add]
    have hdk : decide (0 < k) = true := decide_eq_true hk
    rw [hdk]
    have s_end : chunkPrefixTM.step
        (cfgAt w (some (.copyKTag true)) ((frame z).length + 2 * k + 1)
          (tapeOfList (frame z ++ List.replicate k true)) (((frame z).length + k : ℕ) : ℤ) []) =
        cfgAt w (some .rewind) ((frame z).length + (frame (List.replicate k true)).length + 1)
          (tapeOfList (frame z ++ List.replicate k true)) ((M : ℤ) - 1) [] := by
      rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by omega)]
      have hx : inputAt w ((frame z).length + 2 * k + 1) = some false := by
        have hget := getElem?_frame_append_length (List.replicate k true) ρ
        simp only [List.length_replicate] at hget
        simp only [inputAt, show (frame z).length + 2 * k + 1 ≠ 0 by omega, ↓reduceIte,
          show (frame z).length + 2 * k + 1 - 1 = (frame z).length + 2 * k by omega, w,
          List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hget
      simp only [hx, chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : (frame z).length + 2 * k + 1 ≤ w.length),
        SignType.coe_neg_one, List.append_nil, Option.toList_none]
      exact cfgAt_congr (by omega) (by dsimp only [M]; omega)
    exact Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
      (cfgAt_mem_cells (by omega) (by omega))
  | succ d ih =>
    have hi' : i < k := by omega
    obtain ⟨h₁, h₂⟩ := getElem?_frame_append (List.replicate k true) ρ (i := i) (by simpa using hi')
    have hx₁ : inputAt w ((frame z).length + 2 * i + 1) = some true := by
      simp only [inputAt, show (frame z).length + 2 * i + 1 ≠ 0 by omega, ↓reduceIte,
        show (frame z).length + 2 * i + 1 - 1 = (frame z).length + 2 * i by omega, w,
        List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact h₁
    have hx₂ : inputAt w ((frame z).length + 2 * i + 2) = some true := by
      simp only [inputAt, show (frame z).length + 2 * i + 2 ≠ 0 by omega, ↓reduceIte,
        show (frame z).length + 2 * i + 2 - 1 = (frame z).length + (2 * i + 1) by omega, w,
        List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      simpa using h₂
    have s₁ : chunkPrefixTM.step
        (cfgAt w (some (.copyKTag (decide (0 < i)))) ((frame z).length + 2 * i + 1)
          (tapeOfList (frame z ++ List.replicate i true)) (((frame z).length + i : ℕ) : ℤ) []) =
        cfgAt w (some .copyKBit) ((frame z).length + 2 * i + 2)
          (tapeOfList (frame z ++ List.replicate i true)) (((frame z).length + i : ℕ) : ℤ) [] := by
      rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by omega), hx₁]
      cases decide (0 < i) <;>
        simp only [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
          MultiTapeMachine.Action.emptyOracleEquiv_step,
          moveInputPosNat_one (by omega : (frame z).length + 2 * i + 1 ≤ w.length),
          SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
    have s₂ : chunkPrefixTM.step
        (cfgAt w (some .copyKBit) ((frame z).length + 2 * i + 2)
          (tapeOfList (frame z ++ List.replicate i true)) (((frame z).length + i : ℕ) : ℤ) []) =
        cfgAt w (some (.copyKTag true)) ((frame z).length + 2 * (i + 1) + 1)
          (tapeOfList (frame z ++ List.replicate (i + 1) true))
          (((frame z).length + (i + 1) : ℕ) : ℤ) [] := by
      rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by omega), hx₂]
      have ht : Function.update (tapeOfList (frame z ++ List.replicate i true))
          (((frame z).length + i : ℕ) : ℤ) (some true) =
          tapeOfList (frame z ++ List.replicate (i + 1) true) := by
        have hlen2 : (frame z ++ List.replicate i true).length = (frame z).length + i := by simp
        rw [List.replicate_succ', ← List.append_assoc, ← hlen2]
        exact (tapeOfList_append_single (frame z ++ List.replicate i true) true).symm
      simp only [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : (frame z).length + 2 * i + 2 ≤ w.length),
        SignType.coe_one, List.append_nil, Option.toList_none, ht]
      exact cfgAt_congr (by omega) (by push_cast; omega)
    have hrec := ih (i := i + 1) (by omega) (by omega)
    have hdec_succ : decide (0 < i + 1) = true := decide_eq_true (Nat.succ_pos i)
    rw [hdec_succ] at hrec
    refine ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₁
      (cfgAt_mem_cells (by omega) (by omega))).trans
      ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₂
        (cfgAt_mem_cells (by omega) (by omega))).trans hrec)).mono (by omega)

private lemma seg_chunk_rewind_to_neg1 {w u out : List Bool} {p i : ℕ}
    (hp : p ≤ w.length + 1) (hi : i ≤ u.length) :
    Seg chunkPrefixTM (cells u.length)
      (cfgAt w (some .rewind) p (tapeOfList u) ((i : ℤ) - 1) out)
      (cfgAt w (some .rewind) p (tapeOfList u) (-1) out)
      i := by
  have hmin : min p (w.length + 1) = p := Nat.min_eq_left hp
  induction i with
  | zero => exact (Seg.refl (cfgAt_mem_cells (by omega) (by omega))).mono le_rfl
  | succ i ih =>
    have hi' : i < u.length := by omega
    have hs : chunkPrefixTM.step
        (cfgAt w (some .rewind) p (tapeOfList u) (((i + 1 : ℕ) : ℤ) - 1) out) =
        cfgAt w (some .rewind) p (tapeOfList u) ((i : ℤ) - 1) out := by
      rw [step_cfgAt tr_chunkPrefixTM, hmin,
        (by omega : ((i + 1 : ℕ) : ℤ) - 1 = ((i : ℕ) : ℤ)),
        tapeOfList_ofNat, List.getElem?_eq_getElem hi', chunkTr_rewind_some,
        moveInputPosNat_zero hp]
      simp only [SignType.coe_neg_one, List.append_nil, Option.toList_none]
      exact cfgAt_congr rfl (by omega)
    exact ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) hs
      (cfgAt_mem_cells (by omega) (by omega))).trans (ih (by omega))).mono (by omega)

private lemma seg_chunk_emitZ {w z out : List Bool} {k p i : ℕ}
    (hp : p ≤ w.length + 1) (hi : i ≤ z.length) :
    let u := frame z ++ List.replicate k true
    Seg chunkPrefixTM (cells u.length)
      (cfgAt w (some .emitZTag) p (tapeOfList u) ((2 * i : ℕ) : ℤ)
        (out ++ ((z.take i).flatMap fun b => [true, b])))
      (cfgAt w (some .emitRho) p (tapeOfList u) ((2 * z.length + 1 : ℕ) : ℤ)
        (out ++ (z.flatMap fun b => [true, b])))
      (2 * (z.length - i) + 1) := by
  intro u
  obtain ⟨d, hd⟩ : ∃ d, z.length - i = d := ⟨_, rfl⟩
  have hmin : min p (w.length + 1) = p := Nat.min_eq_left hp
  have hu_len : u.length = 2 * z.length + 1 + k := by
    simp only [u, List.length_append, length_frame, List.length_replicate]
  induction d generalizing i with
  | zero =>
    obtain rfl : i = z.length := by omega
    rw [List.take_length]
    simp only [Nat.sub_self, Nat.mul_zero, zero_add]
    have s_end : chunkPrefixTM.step
        (cfgAt w (some .emitZTag) p (tapeOfList u) ((2 * z.length : ℕ) : ℤ)
          (out ++ (z.flatMap fun b => [true, b]))) =
        cfgAt w (some .emitRho) p (tapeOfList u) ((2 * z.length + 1 : ℕ) : ℤ)
          (out ++ (z.flatMap fun b => [true, b])) := by
      have ht : tapeOfList u ((2 * z.length : ℕ) : ℤ) = some false := by
        rw [tapeOfList_ofNat]
        exact getElem?_frame_append_length z (List.replicate k true)
      rw [step_cfgAt tr_chunkPrefixTM, hmin, ht, chunkTr_emitZTag_false, moveInputPosNat_zero hp]
      simp only [SignType.coe_one, List.append_nil, Option.toList_none]
      exact cfgAt_congr rfl (by push_cast; omega)
    exact Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
      (cfgAt_mem_cells (by omega) (by omega))
  | succ d ih =>
    have hi' : i < z.length := by omega
    obtain ⟨h₁, h₂⟩ := getElem?_frame_append z (List.replicate k true) hi'
    set prefOut := out ++ ((z.take i).flatMap fun b => [true, b])
    have s₁ : chunkPrefixTM.step
        (cfgAt w (some .emitZTag) p (tapeOfList u) ((2 * i : ℕ) : ℤ) prefOut) =
        cfgAt w (some .emitZBit) p (tapeOfList u) ((2 * i + 1 : ℕ) : ℤ) (prefOut ++ [true]) := by
      rw [step_cfgAt tr_chunkPrefixTM, hmin, tapeOfList_ofNat, h₁, chunkTr_emitZTag_true,
        moveInputPosNat_zero hp]
      simp only [SignType.coe_one, Option.toList_some]
      exact cfgAt_congr rfl (by push_cast; omega)
    have s₂ : chunkPrefixTM.step
        (cfgAt w (some .emitZBit) p (tapeOfList u) ((2 * i + 1 : ℕ) : ℤ) (prefOut ++ [true])) =
        cfgAt w (some .emitZTag) p (tapeOfList u) ((2 * (i + 1) : ℕ) : ℤ)
          (out ++ ((z.take (i + 1)).flatMap fun b => [true, b])) := by
      rw [step_cfgAt tr_chunkPrefixTM, hmin, tapeOfList_ofNat, h₂, chunkTr_emitZBit_some,
        moveInputPosNat_zero hp]
      have hout : prefOut ++ [true] ++ [z[i]] =
          out ++ ((z.take (i + 1)).flatMap fun b => [true, b]) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        simp [prefOut, List.append_assoc]
      simp only [SignType.coe_one, Option.toList_some, hout]
      exact cfgAt_congr rfl (by push_cast; omega)
    exact seg_two_step_trans (cfgAt_mem_cells (by omega) (by omega))
      (cfgAt_mem_cells (by omega) (by omega)) (cfgAt_mem_cells (by omega) (by omega))
      s₁ s₂ (ih (i := i + 1) (by omega) (by omega)) (by omega)

private lemma seg_chunk_emitRho_full {pref rest z out : List Bool} {k i : ℕ}
    (hi : i ≤ k) (hrest : k - i ≤ rest.length) :
    let w := pref ++ rest
    let u := frame z ++ List.replicate k true
    Seg chunkPrefixTM (cells u.length)
      (cfgAt w (some .emitRho) (pref.length + 1) (tapeOfList u) ((2 * z.length + 1 + i : ℕ) : ℤ)
        out)
      (cfgAt w (some .rewind) (pref.length + (k - i) + 1) (tapeOfList u) ((u.length : ℤ) - 1)
        (out ++ ((rest.take (k - i)).flatMap fun b => [true, b]) ++ [false]))
      (2 * (k - i) + 1) := by
  intro w u
  obtain ⟨d, hd⟩ : ∃ d, k - i = d := ⟨_, rfl⟩
  have hu_len : u.length = 2 * z.length + 1 + k := by
    simp only [u, List.length_append, length_frame, List.length_replicate]
  induction d generalizing pref rest i out with
  | zero =>
    obtain rfl : k = i := by omega
    simp only [Nat.sub_self, Nat.mul_zero, zero_add]
    have s_end : chunkPrefixTM.step
        (cfgAt (pref ++ rest) (some .emitRho) (pref.length + 1) (tapeOfList u)
          ((2 * z.length + 1 + k : ℕ) : ℤ) out) =
        cfgAt (pref ++ rest) (some .rewind) (pref.length + 0 + 1) (tapeOfList u)
          ((u.length : ℤ) - 1)
          (out ++ ((rest.take 0).flatMap fun b => [true, b]) ++ [false]) := by
      have ht : tapeOfList u ((2 * z.length + 1 + k : ℕ) : ℤ) = none := by
        rw [tapeOfList_ofNat, List.getElem?_eq_none (by omega)]
      rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by simp), ht, chunkTr_emitRho_none,
        moveInputPosNat_zero (by simp)]
      simp only [SignType.coe_neg_one, Option.toList_some, List.take_zero,
        List.flatMap_nil, List.append_nil]
      exact cfgAt_congr (by omega) (by omega)
    exact Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
      (cfgAt_mem_cells (by omega) (by omega))
  | succ d ih =>
    cases rest with
    | nil => simp at hrest; omega
    | cons a as =>
      have hw_eq : pref ++ (a :: as) = (pref ++ [a]) ++ as := by simp
      have hx : inputAt (pref ++ (a :: as)) (pref.length + 1) = some a := by simp [inputAt]
      have ht : tapeOfList u ((2 * z.length + 1 + i : ℕ) : ℤ) = some true :=
        tapeOfList_frame_rep (by omega)
      have s₁ : chunkPrefixTM.step
          (cfgAt (pref ++ (a :: as)) (some .emitRho) (pref.length + 1) (tapeOfList u)
            ((2 * z.length + 1 + i : ℕ) : ℤ) out) =
          cfgAt (pref ++ (a :: as)) (some (.emitRhoBit a)) (pref.length + 2) (tapeOfList u)
            ((2 * z.length + 1 + (i + 1) : ℕ) : ℤ) (out ++ [true]) := by
        rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by simp), hx, ht]
        simp only [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
          MultiTapeMachine.Action.emptyOracleEquiv_step,
          moveInputPosNat_one (by simp : pref.length + 1 ≤ (pref ++ (a :: as)).length),
          SignType.coe_one, Option.toList_some]
        exact cfgAt_congr (by omega) (by push_cast; omega)
      have s₂ : chunkPrefixTM.step
          (cfgAt (pref ++ (a :: as)) (some (.emitRhoBit a)) (pref.length + 2) (tapeOfList u)
            ((2 * z.length + 1 + (i + 1) : ℕ) : ℤ) (out ++ [true])) =
          cfgAt (pref ++ (a :: as)) (some ChunkState.emitRho) ((pref ++ [a]).length + 1)
            (tapeOfList u) ((2 * z.length + 1 + (i + 1) : ℕ) : ℤ) (out ++ [true, a]) := by
        rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by simp), chunkTr_emitRhoBit,
          moveInputPosNat_zero (by simp)]
        simp only [SignType.coe_zero, add_zero, Option.toList_some, List.append_assoc,
          List.singleton_append]
        exact cfgAt_congr (by simp) rfl
      have hrec := ih (pref := pref ++ [a]) (rest := as) (i := i + 1) (out := out ++ [true, a])
        (by omega) (by simp at hrest; omega) (by omega)
      have hrec'' : Seg chunkPrefixTM (cells u.length)
          (cfgAt (pref ++ (a :: as)) (some .emitRho) ((pref ++ [a]).length + 1) (tapeOfList u)
            ((2 * z.length + 1 + (i + 1) : ℕ) : ℤ) (out ++ [true, a]))
          (cfgAt (pref ++ (a :: as)) (some .rewind) (pref.length + (d + 1) + 1) (tapeOfList u)
            ((u.length : ℤ) - 1)
            (out ++ (((a :: as).take (d + 1)).flatMap fun b => [true, b]) ++ [false]))
          (2 * d + 1) := by
        have hp_eq : (pref ++ [a]).length + (k - (i + 1)) + 1 = pref.length + (d + 1) + 1 := by
          simp; omega
        have hd_eq : k - (i + 1) = d := by omega
        have hout_eq : out ++ [true, a] ++ ((as.take d).flatMap fun b => [true, b]) ++ [false] =
            out ++ (((a :: as).take (d + 1)).flatMap fun b => [true, b]) ++ [false] := by
          simp [List.take_succ_cons, List.flatMap_cons, List.append_assoc]
        rw [hp_eq, hd_eq, hout_eq, ← hw_eq] at hrec
        exact hrec
      rw [hd]
      refine ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₁
        (cfgAt_mem_cells (by omega) (by omega))).trans
        ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₂
          (cfgAt_mem_cells (by omega) (by omega))).trans hrec'')).mono (by omega)

private lemma seg_chunk_emitRho_short {pref rest z out : List Bool} {k i : ℕ}
    (hrest : rest.length < k - i) :
    let w := pref ++ rest
    let u := frame z ++ List.replicate k true
    Seg chunkPrefixTM (cells u.length)
      (cfgAt w (some .emitRho) (pref.length + 1) (tapeOfList u) ((2 * z.length + 1 + i : ℕ) : ℤ)
        out)
      (cfgAt w none (w.length + 1) (tapeOfList u) ((2 * z.length + 1 + i + rest.length : ℕ) : ℤ)
        (out ++ (rest.flatMap fun b => [true, b]) ++ [false]))
      (2 * rest.length + 1) := by
  intro w u
  have hu_len : u.length = 2 * z.length + 1 + k := by
    simp only [u, List.length_append, length_frame, List.length_replicate]
  induction rest generalizing pref i out with
  | nil =>
    have s_end : chunkPrefixTM.step
        (cfgAt (pref ++ []) (some .emitRho) (pref.length + 1) (tapeOfList u)
          ((2 * z.length + 1 + i : ℕ) : ℤ) out) =
        cfgAt (pref ++ []) none ((pref ++ []).length + 1) (tapeOfList u)
          ((2 * z.length + 1 + i + ([] : List Bool).length : ℕ) : ℤ)
          (out ++ (([] : List Bool).flatMap fun b => [true, b]) ++ [false]) := by
      have ht : tapeOfList u ((2 * z.length + 1 + i : ℕ) : ℤ) = some true :=
        tapeOfList_frame_rep (by omega)
      have hx : inputAt (pref ++ []) (pref.length + 1) = none := by simp [inputAt]
      rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by simp), hx, ht]
      simp only [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step, SignType.coe_zero, add_zero,
        Option.toList_some, List.flatMap_nil, List.append_nil, List.length_nil,
        moveInputPosNat_zero (le_rfl : pref.length + 1 ≤ pref.length + 1)]
    exact Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
      (cfgAt_mem_cells (by omega) (by omega))
  | cons a as ih =>
    have hw_eq : pref ++ (a :: as) = (pref ++ [a]) ++ as := by simp
    have hx : inputAt (pref ++ (a :: as)) (pref.length + 1) = some a := by simp [inputAt]
    have ht : tapeOfList u ((2 * z.length + 1 + i : ℕ) : ℤ) = some true :=
      tapeOfList_frame_rep (by omega)
    have s₁ : chunkPrefixTM.step
        (cfgAt (pref ++ (a :: as)) (some .emitRho) (pref.length + 1) (tapeOfList u)
          ((2 * z.length + 1 + i : ℕ) : ℤ) out) =
        cfgAt (pref ++ (a :: as)) (some (.emitRhoBit a)) (pref.length + 2) (tapeOfList u)
          ((2 * z.length + 1 + (i + 1) : ℕ) : ℤ) (out ++ [true]) := by
      rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by simp), hx, ht]
      simp only [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by simp : pref.length + 1 ≤ (pref ++ (a :: as)).length),
        SignType.coe_one, Option.toList_some]
      exact cfgAt_congr (by omega) (by push_cast; omega)
    have s₂ : chunkPrefixTM.step
        (cfgAt (pref ++ (a :: as)) (some (.emitRhoBit a)) (pref.length + 2) (tapeOfList u)
          ((2 * z.length + 1 + (i + 1) : ℕ) : ℤ) (out ++ [true])) =
        cfgAt (pref ++ (a :: as)) (some .emitRho) ((pref ++ [a]).length + 1) (tapeOfList u)
          ((2 * z.length + 1 + (i + 1) : ℕ) : ℤ) (out ++ [true, a]) := by
      rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by simp), chunkTr_emitRhoBit,
        moveInputPosNat_zero (by simp)]
      simp only [SignType.coe_zero, add_zero, Option.toList_some, List.append_assoc,
        List.singleton_append]
      exact cfgAt_congr (by simp) rfl
    have hrec := ih (pref := pref ++ [a]) (i := i + 1) (out := out ++ [true, a])
      (by simp at hrest; omega)
    have hrec' : Seg chunkPrefixTM (cells u.length)
        (cfgAt (pref ++ (a :: as)) (some .emitRho) ((pref ++ [a]).length + 1) (tapeOfList u)
          ((2 * z.length + 1 + (i + 1) : ℕ) : ℤ) (out ++ [true, a]))
        (cfgAt (pref ++ (a :: as)) none ((pref ++ (a :: as)).length + 1) (tapeOfList u)
          ((2 * z.length + 1 + i + (a :: as).length : ℕ) : ℤ)
          (out ++ ((a :: as).flatMap fun b => [true, b]) ++ [false]))
        (2 * as.length + 1) := by
      have hh : 2 * z.length + 1 + (i + 1) + as.length = 2 * z.length + 1 + i + (a :: as).length :=
        by simp; omega
      have ho : out ++ [true, a] ++ (as.flatMap fun b => [true, b]) ++ [false] =
          out ++ ((a :: as).flatMap fun b => [true, b]) ++ [false] := by
        simp [List.flatMap_cons, List.append_assoc]
      rw [hh, ho, ← hw_eq] at hrec
      exact hrec
    refine ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₁
      (cfgAt_mem_cells (by omega) (by omega))).trans
      ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₂
        (cfgAt_mem_cells (by omega) (by omega))).trans hrec')).mono (by simp; omega)

private lemma seg_chunk_loop {pref ρ z out : List Bool} {k : ℕ} (hk : 0 < k) :
    let w := pref ++ ρ
    let u := frame z ++ List.replicate k true
    ∃ cEnd, cEnd.state = none ∧ cEnd.output = out ++ encList encBits (chunkPrefix k z ρ) ∧
      Seg chunkPrefixTM (cells u.length)
        (cfgAt w (some .rewind) (pref.length + 1) (tapeOfList u) (-1) out) cEnd
        (4 * (encList encBits (chunkPrefix k z ρ)).length + 2 * z.length + 2 * k + 4) := by
  intro w u
  have hu_len : u.length = 2 * z.length + 1 + k := by
    simp only [u, List.length_append, length_frame, List.length_replicate]
  obtain ⟨L, hL⟩ : ∃ L, ρ.length = L := ⟨_, rfl⟩
  induction L using Nat.strong_induction_on generalizing pref ρ out with
  | ind L ih =>
    cases ρ with
    | nil =>
      have s_end : chunkPrefixTM.step
          (cfgAt (pref ++ []) (some .rewind) (pref.length + 1) (tapeOfList u) (-1) out) =
          cfgAt (pref ++ []) none (pref.length + 1) (tapeOfList u) (-1) out := by
        have hx : inputAt (pref ++ []) (pref.length + 1) = none := by simp [inputAt]
        rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by simp), hx,
          show (-1 : ℤ) = Int.negSucc 0 from rfl, tapeOfList_negSucc]
        simp only [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
          MultiTapeMachine.Action.emptyOracleEquiv_step, SignType.coe_zero, add_zero,
          List.append_nil, Option.toList_none,
          moveInputPosNat_zero (le_rfl : pref.length + 1 ≤ pref.length + 1)]
      refine ⟨cfgAt (pref ++ []) none (pref.length + 1) (tapeOfList u) (-1) out, rfl,
        by simp [cfgAt, chunkPrefix_nil, encList_nil], ?_⟩
      exact (Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
        (cfgAt_mem_cells (by omega) (by omega))).mono (by omega)
    | cons b rest =>
      have hx : inputAt (pref ++ (b :: rest)) (pref.length + 1) = some b := by simp [inputAt]
      have s_start : chunkPrefixTM.step
          (cfgAt (pref ++ (b :: rest)) (some .rewind) (pref.length + 1) (tapeOfList u) (-1) out) =
          cfgAt (pref ++ (b :: rest)) (some .emitZTag) (pref.length + 1) (tapeOfList u)
            ((2 * 0 : ℕ) : ℤ) out := by
        rw [step_cfgAt tr_chunkPrefixTM, min_eq_left (by simp), hx,
          show (-1 : ℤ) = Int.negSucc 0 from rfl, tapeOfList_negSucc]
        simp only [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
          MultiTapeMachine.Action.emptyOracleEquiv_step,
          moveInputPosNat_zero (by simp : pref.length + 1 ≤ (pref ++ (b :: rest)).length + 1),
          SignType.coe_one, List.append_nil, Option.toList_none]
        exact cfgAt_congr rfl (by omega)
      have hZ := seg_chunk_emitZ (w := pref ++ (b :: rest)) (z := z) (out := out) (k := k)
        (p := pref.length + 1) (i := 0) (by simp) (Nat.zero_le _)
      simp only [Nat.sub_zero, List.take_zero, List.flatMap_nil, List.append_nil] at hZ
      by_cases hlen : k ≤ (b :: rest).length
      · have hRho := seg_chunk_emitRho_full (pref := pref) (rest := b :: rest) (z := z)
          (out := out ++ (z.flatMap fun a => [true, a])) (k := k) (i := 0) (Nat.zero_le k)
          (by omega)
        simp only [Nat.sub_zero, add_zero] at hRho
        have hrew := seg_chunk_rewind_to_neg1 (w := pref ++ (b :: rest)) (u := u)
          (out := out ++ (z.flatMap fun a => [true, a]) ++
            (((b :: rest).take k).flatMap fun a => [true, a]) ++ [false])
          (p := pref.length + k + 1) (i := u.length) (by simp; omega) le_rfl
        have hsplit : pref ++ (b :: rest) =
            (pref ++ (b :: rest).take k) ++ (b :: rest).drop k := by
          rw [List.append_assoc, List.take_append_drop]
        have hout_chunk : out ++ (z.flatMap fun a => [true, a]) ++
            (((b :: rest).take k).flatMap fun a => [true, a]) ++ [false] =
            out ++ frame (z ++ (b :: rest).take k) := by
          rw [frame_append_eq, frame_eq_flatMap_append]; simp [List.append_assoc]
        have hpt : (pref ++ (b :: rest).take k).length + 1 = pref.length + k + 1 := by
          rw [List.length_append, List.length_take, min_eq_left hlen]
        have hdrop_lt : ((b :: rest).drop k).length < L := by rw [List.length_drop]; omega
        obtain ⟨cEnd, hst, hout_end, hseg_rec⟩ := ih _ hdrop_lt
          (pref := pref ++ (b :: rest).take k) (ρ := (b :: rest).drop k)
          (out := out ++ frame (z ++ (b :: rest).take k)) rfl
        have hchunk_eq : encList encBits (chunkPrefix k z (b :: rest)) =
            frame (z ++ (b :: rest).take k) ++
              encList encBits (chunkPrefix k z ((b :: rest).drop k)) := by
          rw [chunkPrefix_cons_of_pos hk, encList_cons, encBits_apply]
        have hfr_len : (frame (z ++ (b :: rest).take k)).length = 2 * z.length + 2 * k + 1 := by
          rw [length_frame, List.length_append, List.length_take, min_eq_left hlen]; omega
        rw [hpt, ← hout_chunk] at hseg_rec
        have hcast : ∃ cEnd' : Cfg 1 Bool ChunkState (pref ++ (b :: rest)),
            cEnd'.state = none ∧
            cEnd'.output = out ++ encList encBits (chunkPrefix k z (b :: rest)) ∧
            Seg chunkPrefixTM (cells u.length)
              (cfgAt (pref ++ (b :: rest)) (some .rewind) (pref.length + k + 1) (tapeOfList u) (-1)
                (out ++ (z.flatMap fun a => [true, a]) ++
                  (((b :: rest).take k).flatMap fun a => [true, a]) ++ [false]))
              cEnd'
              (4 * (encList encBits (chunkPrefix k z ((b :: rest).drop k))).length +
                2 * z.length + 2 * k + 4) := by
          rw [hsplit]
          exact ⟨cEnd, hst, by rw [hchunk_eq, ← List.append_assoc]; exact hout_end, hseg_rec⟩
        obtain ⟨cEnd', hst', hout', hseg_rec'⟩ := hcast
        refine ⟨cEnd', hst', hout', ?_⟩
        refine ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_start
          (cfgAt_mem_cells (by omega) (by omega))).trans
          (hZ.trans (hRho.trans (hrew.trans hseg_rec')))).mono ?_
        simp only [hchunk_eq, List.length_append, hfr_len]
        omega
      · have hshort : (b :: rest).length < k := by omega
        have hRho := seg_chunk_emitRho_short (pref := pref) (rest := b :: rest) (z := z)
          (out := out ++ (z.flatMap fun a => [true, a])) (k := k) (i := 0) (by omega)
        simp only [add_zero] at hRho
        have hdrop : (b :: rest).drop k = [] := List.drop_eq_nil_iff.mpr hshort.le
        have htake : (b :: rest).take k = b :: rest := List.take_of_length_le hshort.le
        have hchunk_eq : encList encBits (chunkPrefix k z (b :: rest)) =
            frame (z ++ (b :: rest)) := by
          rw [chunkPrefix_cons_of_pos hk, hdrop, htake, chunkPrefix_nil, encList_cons, encList_nil,
            encBits_apply, List.append_nil]
        have hout_eq : out ++ (z.flatMap fun a => [true, a]) ++
            ((b :: rest).flatMap fun a => [true, a]) ++ [false] =
            out ++ encList encBits (chunkPrefix k z (b :: rest)) := by
          rw [hchunk_eq, frame_append_eq, frame_eq_flatMap_append]; simp [List.append_assoc]
        refine ⟨cfgAt (pref ++ (b :: rest)) none ((pref ++ (b :: rest)).length + 1) (tapeOfList u)
            ((2 * z.length + 1 + (b :: rest).length : ℕ) : ℤ)
            (out ++ (z.flatMap fun a => [true, a]) ++
              ((b :: rest).flatMap fun a => [true, a]) ++ [false]),
          rfl, by simpa only [cfgAt] using hout_eq, ?_⟩
        refine ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_start
          (cfgAt_mem_cells (by omega) (by omega))).trans (hZ.trans hRho)).mono ?_
        rw [hchunk_eq, length_frame, List.length_append]
        omega

/-- Linear-time `ComputableInO` certificate for `chunkPrefix`: runs in `O(|input| + |output|)`. -/
theorem computableInO_chunkPrefix :
    ComputableInO (fun p : List Bool × (ℕ × List Bool) => chunkPrefix p.2.1 p.1 p.2.2)
      (encPair encBits (encPair encUnary encBits)) (encList encBits)
      (fun p => (encPair encBits (encPair encUnary encBits) p).length +
        (encList encBits (chunkPrefix p.2.1 p.1 p.2.2)).length)
      (fun p => (encPair encBits (encPair encUnary encBits) p).length +
        (encList encBits (chunkPrefix p.2.1 p.1 p.2.2)).length) := by
  let EIn := encPair encBits (encPair encUnary encBits)
  let T (p : List Bool × (ℕ × List Bool)) : ℕ :=
    (EIn p).length + (encList encBits (chunkPrefix p.2.1 p.1 p.2.2)).length
  have hts : ComputableInTimeAndSpace
      (fun p : List Bool × (ℕ × List Bool) => chunkPrefix p.2.1 p.1 p.2.2) EIn (encList encBits)
      (fun p => 12 * (T p + 1)) (fun p => 12 * (T p + 1)) := by
    refine ⟨1, ChunkState, inferInstance, chunkPrefixTM, fun ⟨z, k, ρ⟩ => ?_⟩
    dsimp only
    have hw_eq : EIn (z, k, ρ) = frame z ++ (frame (List.replicate k true) ++ ρ) := by
      simp [EIn, encPair_apply, encBits_apply, encUnary_apply]
    have hT_eq : T (z, k, ρ) = (2 * z.length + 1 + (2 * k + 1) + ρ.length) +
        (encList encBits (chunkPrefix k z ρ)).length := by
      simp only [T, hw_eq, List.length_append, length_frame, List.length_replicate]; omega
    rw [hw_eq]
    have hinit : chunkPrefixTM.initCfg (frame z ++ (frame (List.replicate k true) ++ ρ)) =
        cfgAt (frame z ++ (frame (List.replicate k true) ++ ρ)) (some .copyZTag) (2 * 0 + 1)
          (tapeOfList ((z.take 0).flatMap fun b => [true, b])) ((2 * 0 : ℕ) : ℤ) [] := by
      tm_step [MultiTapeNTM.initCfg, Cfg.init, cfgAt]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · set M := 2 * z.length + 1
      have hZ := seg_chunk_copyZ (z := z) (v := frame (List.replicate 0 true) ++ ρ) (M := M)
        (i := 0) (Nat.zero_le _) le_rfl
      have s_end : chunkPrefixTM.step
          (cfgAt (frame z ++ (frame (List.replicate 0 true) ++ ρ)) (some (.copyKTag false))
            (2 * z.length + 2) (tapeOfList (frame z)) ((2 * z.length + 1 : ℕ) : ℤ) []) =
          cfgAt (frame z ++ (frame (List.replicate 0 true) ++ ρ)) none (2 * z.length + 2)
            (tapeOfList (frame z)) ((2 * z.length + 1 : ℕ) : ℤ) [] := by
        have hlen_w : 2 * z.length + 2 ≤
            (frame z ++ (frame (List.replicate 0 true) ++ ρ)).length + 1 := by
          simp only [List.length_append, length_frame, List.length_replicate]; omega
        rw [step_cfgAt tr_chunkPrefixTM, min_eq_left hlen_w]
        have hx : inputAt (frame z ++ (frame (List.replicate 0 true) ++ ρ)) (2 * z.length + 2) =
            some false := by
          have hsub : 2 * z.length + 2 - 1 = (frame z).length := by rw [length_frame]; omega
          simp only [inputAt, show 2 * z.length + 2 ≠ 0 by omega, ↓reduceIte, hsub,
            List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        rw [hx]
        simp only [chunkTr, chunkPrefixMachine, MultiTapeMachine.ofTr_tr,
          MultiTapeMachine.Action.emptyOracleEquiv_step, moveInputPosNat_zero hlen_w,
          SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
      obtain ⟨steps, hsteps, hrun, hcells⟩ :=
        (show Seg chunkPrefixTM (cells M)
            (chunkPrefixTM.initCfg (frame z ++ (frame (List.replicate 0 true) ++ ρ)))
            (cfgAt (frame z ++ (frame (List.replicate 0 true) ++ ρ)) none (2 * z.length + 2)
              (tapeOfList (frame z)) ((2 * z.length + 1 : ℕ) : ℤ) [])
            (12 * (T (z, 0, ρ) + 1)) by
          rw [hinit]
          exact (hZ.trans (Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
            (cfgAt_mem_cells (by omega) (by omega)))).mono (by omega))
      have hhalt : (chunkPrefixTM.runFrom
          (chunkPrefixTM.initCfg (frame z ++ (frame (List.replicate 0 true) ++ ρ))) steps).Halted :=
        by rw [hrun]; rfl
      refine ⟨⟨steps, hhalt, by rw [hrun]; simp [cfgAt, chunkPrefix_zero, encList_nil]⟩,
        runsInTime_of_halted (by rw [runFrom_eq_of_halt _ _ hsteps hhalt]; exact hhalt),
        runsInSpace_of_halted hhalt ?_⟩
      simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      exact (spaceUsedByTape_le_card _ hcells).trans (by simp only [cells, Int.card_Icc, M]; omega)
    · set M := 2 * z.length + 1 + k
      have hZ := seg_chunk_copyZ (z := z) (v := frame (List.replicate k true) ++ ρ) (M := M)
        (i := 0) (Nat.zero_le _) (by omega)
      have hK := seg_chunk_copyK (z := z) (ρ := ρ) (k := k) (i := 0) (Nat.zero_le k) hk
      simp only [Nat.mul_zero, Nat.sub_zero, add_zero, List.replicate_zero, List.append_nil,
        Nat.lt_irrefl, decide_false, length_frame] at hK
      set u := frame z ++ List.replicate k true
      have hu_len : u.length = M := by
        simp only [u, List.length_append, length_frame, List.length_replicate, M]
      have hrew := seg_chunk_rewind_to_neg1
        (w := frame z ++ frame (List.replicate k true) ++ ρ) (u := u) (out := [])
        (p := (frame z).length + (frame (List.replicate k true)).length + 1) (i := u.length)
        (by simp [length_frame]) le_rfl
      obtain ⟨cEnd, hst, hout, hloop⟩ :=
        seg_chunk_loop (pref := frame z ++ frame (List.replicate k true)) (ρ := ρ) (z := z)
          (out := []) hk
      have hpref_len : (frame z ++ frame (List.replicate k true)).length + 1 =
          (frame z).length + (frame (List.replicate k true)).length + 1 := by
        rw [List.length_append]
      rw [hpref_len] at hloop
      have hmid : Seg chunkPrefixTM (cells M)
          (cfgAt (frame z ++ frame (List.replicate k true) ++ ρ) (some (.copyKTag false))
            (2 * z.length + 2) (tapeOfList (frame z)) ((2 * z.length + 1 : ℕ) : ℤ) [])
          cEnd
          (2 * k + 1 + M +
            (4 * (encList encBits (chunkPrefix k z ρ)).length + 2 * z.length + 2 * k + 4)) := by
        have hK' : Seg chunkPrefixTM (cells M)
            (cfgAt (frame z ++ frame (List.replicate k true) ++ ρ) (some (.copyKTag false))
              (2 * z.length + 2) (tapeOfList (frame z)) ((2 * z.length + 1 : ℕ) : ℤ) [])
            (cfgAt (frame z ++ frame (List.replicate k true) ++ ρ) (some .rewind)
              ((frame z).length + (frame (List.replicate k true)).length + 1)
              (tapeOfList u) ((u.length : ℤ) - 1) []) (2 * k + 1) := by
          rw [hu_len]
          simpa only [length_frame, List.length_replicate] using hK
        have hrew' : Seg chunkPrefixTM (cells M)
            (cfgAt (frame z ++ frame (List.replicate k true) ++ ρ) (some .rewind)
              ((frame z).length + (frame (List.replicate k true)).length + 1)
              (tapeOfList u) ((u.length : ℤ) - 1) [])
            (cfgAt (frame z ++ frame (List.replicate k true) ++ ρ) (some .rewind)
              ((frame z).length + (frame (List.replicate k true)).length + 1)
              (tapeOfList u) (-1) []) M := by rw [← hu_len]; exact hrew
        have hloop' : Seg chunkPrefixTM (cells M)
            (cfgAt (frame z ++ frame (List.replicate k true) ++ ρ) (some .rewind)
              ((frame z).length + (frame (List.replicate k true)).length + 1)
              (tapeOfList u) (-1) []) cEnd
            (4 * (encList encBits (chunkPrefix k z ρ)).length + 2 * z.length + 2 * k + 4) := by
          rw [← hu_len]; exact hloop
        exact (hK'.trans (hrew'.trans hloop')).mono (by omega)
      rw [← List.append_assoc] at hinit hZ ⊢
      obtain ⟨steps, hsteps, hrun, hcells⟩ :=
        (show Seg chunkPrefixTM (cells M)
            (chunkPrefixTM.initCfg (frame z ++ frame (List.replicate k true) ++ ρ)) cEnd
            (12 * (T (z, k, ρ) + 1)) by
          rw [hinit]
          exact (hZ.trans hmid).mono (by omega))
      have hhalt : (chunkPrefixTM.runFrom
          (chunkPrefixTM.initCfg
            (frame z ++ frame (List.replicate k true) ++ ρ)) steps).Halted := by
        rw [hrun]; exact hst
      refine ⟨⟨steps, hhalt, by rw [hrun]; simpa using hout⟩,
        runsInTime_of_halted (by rw [runFrom_eq_of_halt _ _ hsteps hhalt]; exact hhalt),
        runsInSpace_of_halted hhalt ?_⟩
      simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      exact (spaceUsedByTape_le_card _ hcells).trans (by simp only [cells, Int.card_Icc, M]; omega)
  exact ComputableInO.of_bounds hts 12 (fun p => by dsimp only [T, EIn]; omega)
    (fun p => by dsimp only [T, EIn]; omega) (fun p => by omega)

/-! ### 3. Linear-time `zipLabelsTM` (one work tape) -/

private inductive ZipState where
  | copyTag
  | copyBit
  | rewind
  | scanTag
  | emitT2
  | emitT3
  | scanBit
  | emitF2
  | emitF3
  | emitB
  | emitEnd
  deriving DecidableEq

private def ZipState.toFin : ZipState → Fin 11
  | .copyTag => 0
  | .copyBit => 1
  | .rewind => 2
  | .scanTag => 3
  | .emitT2 => 4
  | .emitT3 => 5
  | .scanBit => 6
  | .emitF2 => 7
  | .emitF3 => 8
  | .emitB => 9
  | .emitEnd => 10

private instance : Finite ZipState :=
  Finite.of_injective ZipState.toFin fun a b h => by
    cases a <;> cases b <;> simp_all [ZipState.toFin]

private def zipLabelsMachine : MultiTapeMachine 1 Bool ZipState Empty Id :=
  let mk (i : SignType) (w : Option (Option Bool)) (d : SignType) (o : Option Bool)
      (s : Option ZipState) : Action 1 Bool ZipState :=
    { inputTape := i, workTapes := fun _ => (w, d), output := o, state := s }
  MultiTapeMachine.ofTr .copyTag fun state input work =>
    match state, input, work 0 with
    | .copyTag, some true, _ => mk 1 none 0 none (some .copyBit)
    | .copyTag, some false, _ => mk 1 none (-1) none (some .rewind)
    | .copyTag, none, _ => mk 0 none 0 none none
    | .copyBit, some b, _ => mk 1 (some (some b)) 1 none (some .copyTag)
    | .copyBit, none, _ => mk 0 none 0 none none
    | .rewind, _, some _ => mk 0 none (-1) none (some .rewind)
    | .rewind, _, none => mk 0 none 1 none (some .scanTag)
    | .scanTag, some true, some _ => mk 1 none 0 (some true) (some .emitT2)
    | .scanTag, some false, some _ => mk 1 none 0 (some true) (some .emitF2)
    | .scanTag, _, _ => mk 0 none 0 none none
    | .emitT2, _, _ => mk 0 none 0 (some true) (some .emitT3)
    | .emitT3, _, _ => mk 0 none 0 (some true) (some .scanBit)
    | .scanBit, some a, _ => mk 1 none 0 (some a) (some .scanTag)
    | .scanBit, none, _ => mk 0 none 0 none none
    | .emitF2, _, _ => mk 0 none 0 (some false) (some .emitF3)
    | .emitF3, _, _ => mk 0 none 0 (some true) (some .emitB)
    | .emitB, _, some b => mk 0 none 1 (some b) (some .emitEnd)
    | .emitB, _, none => mk 0 none 0 none none
    | .emitEnd, _, _ => mk 0 none 0 (some false) (some .scanTag)

private def zipLabelsTM : MultiTapeTM 1 Bool ZipState := zipLabelsMachine.toTM

private def zipTr (state : ZipState) (input work : Option Bool) : Action 1 Bool ZipState :=
  MultiTapeMachine.Action.emptyOracleEquiv
    (zipLabelsMachine.tr state input (fun _ => work) Empty.elim)

private lemma tr_zipLabelsTM (s : ZipState) (x y : Option Bool) :
    zipLabelsTM.tr s x (fun _ => y) = zipTr s x y := by
  simp [zipLabelsTM, zipTr, zipLabelsMachine, MultiTapeMachine.toTM, MultiTapeMachine.ofTr_tr]

private lemma frame_encExample_eq (x : List Bool) (b : Bool) :
    frame (encExample (x, b)) =
      (x.flatMap fun a => [true, true, true, a]) ++ [true, false, true, b, false] := by
  rw [encExample_eq_frame_append]
  induction x with
  | nil => rfl
  | cons a as ih => simp [frame_cons, ih]

private lemma zipTr_rewind_some (x : Option Bool) (b : Bool) :
    zipTr .rewind x (some b) =
      { inputTape := 0, workTapes := fun _ => (none, -1), output := none, state := some .rewind } :=
  by cases x <;> simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr]

private lemma zipTr_rewind_none (x : Option Bool) :
    zipTr .rewind x none =
      { inputTape := 0, workTapes := fun _ => (none, 1), output := none, state := some .scanTag } :=
  by cases x <;> simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr]

private lemma zipTr_emitT2 (x y : Option Bool) :
    zipTr .emitT2 x y =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some true,
        state := some .emitT3 } :=
  by cases x <;> cases y <;> simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr]

private lemma zipTr_emitT3 (x y : Option Bool) :
    zipTr .emitT3 x y =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some true,
        state := some .scanBit } :=
  by cases x <;> cases y <;> simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr]

private lemma zipTr_scanBit_some (a : Bool) (y : Option Bool) :
    zipTr .scanBit (some a) y =
      { inputTape := 1, workTapes := fun _ => (none, 0), output := some a,
        state := some .scanTag } :=
  by cases y <;> simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr]

private lemma zipTr_emitF2 (x y : Option Bool) :
    zipTr .emitF2 x y =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some false,
        state := some .emitF3 } :=
  by cases x <;> cases y <;> simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr]

private lemma zipTr_emitF3 (x y : Option Bool) :
    zipTr .emitF3 x y =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some true,
        state := some .emitB } :=
  by cases x <;> cases y <;> simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr]

private lemma zipTr_emitB_some (x : Option Bool) (b : Bool) :
    zipTr .emitB x (some b) =
      { inputTape := 0, workTapes := fun _ => (none, 1), output := some b,
        state := some .emitEnd } :=
  by cases x <;> simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr]

private lemma zipTr_emitEnd (x y : Option Bool) :
    zipTr .emitEnd x y =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some false,
        state := some .scanTag } :=
  by cases x <;> cases y <;> simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr]

private lemma seg_zip_copy {y v : List Bool} {i : ℕ} (hi : i ≤ y.length) :
    Seg zipLabelsTM (cells y.length)
      (cfgAt (frame y ++ v) (some .copyTag) (2 * i + 1) (tapeOfList (y.take i)) (i : ℤ) [])
      (cfgAt (frame y ++ v) (some .rewind) (2 * y.length + 2) (tapeOfList y) ((y.length : ℤ) - 1)
        [])
      (2 * (y.length - i) + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, y.length - i = d := ⟨_, rfl⟩
  have hn := length_frame_append y v
  induction d generalizing i with
  | zero =>
    obtain rfl : i = y.length := by omega
    rw [List.take_length]
    simp only [Nat.sub_self, Nat.mul_zero, zero_add]
    have s_end : zipLabelsTM.step
        (cfgAt (frame y ++ v) (some .copyTag) (2 * y.length + 1) (tapeOfList y)
          (y.length : ℤ) []) =
        cfgAt (frame y ++ v) (some .rewind) (2 * y.length + 2) (tapeOfList y)
          ((y.length : ℤ) - 1) [] := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by omega)]
      have hx : inputAt (frame y ++ v) (2 * y.length + 1) = some false := by
        simpa [inputAt] using getElem?_frame_append_length y v
      simp only [hx, zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : 2 * y.length + 1 ≤ (frame y ++ v).length),
        SignType.coe_neg_one, List.append_nil, Option.toList_none]
      exact cfgAt_congr (by omega) (by omega)
    exact Seg.single (cfgAt_mem_cells (by omega) le_rfl) s_end
      (cfgAt_mem_cells (by omega) (by omega))
  | succ d ih =>
    have hi' : i < y.length := by omega
    obtain ⟨h₁, h₂⟩ := getElem?_frame_append y v hi'
    have s₁ : zipLabelsTM.step
        (cfgAt (frame y ++ v) (some .copyTag) (2 * i + 1) (tapeOfList (y.take i)) (i : ℤ) []) =
        cfgAt (frame y ++ v) (some .copyBit) (2 * i + 2) (tapeOfList (y.take i)) (i : ℤ) [] := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by omega)]
      have hx : inputAt (frame y ++ v) (2 * i + 1) = some true := by simpa [inputAt] using h₁
      simp only [hx, zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : 2 * i + 1 ≤ (frame y ++ v).length),
        SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
    have s₂ : zipLabelsTM.step
        (cfgAt (frame y ++ v) (some .copyBit) (2 * i + 2) (tapeOfList (y.take i)) (i : ℤ) []) =
        cfgAt (frame y ++ v) (some .copyTag) (2 * (i + 1) + 1) (tapeOfList (y.take (i + 1)))
          ((i + 1 : ℕ) : ℤ) [] := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by omega)]
      have hx : inputAt (frame y ++ v) (2 * i + 2) = some y[i] := by simpa [inputAt] using h₂
      have ht : Function.update (tapeOfList (y.take i)) (i : ℤ) (some y[i]) =
          tapeOfList (y.take (i + 1)) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
          tapeOfList_append_single, List.length_take, min_eq_left hi'.le]
      simp only [hx, zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : 2 * i + 2 ≤ (frame y ++ v).length),
        SignType.coe_one, List.append_nil, Option.toList_none, ht]
      exact cfgAt_congr (by omega) (by push_cast; rfl)
    exact seg_two_step_trans (cfgAt_mem_cells (by omega) (by omega))
      (cfgAt_mem_cells (by omega) (by omega)) (cfgAt_mem_cells (by omega) (by omega))
      s₁ s₂ (ih (i := i + 1) (by omega) (by omega)) (by omega)

private lemma seg_zip_rewind {w y : List Bool} {p i : ℕ} (hp : p ≤ w.length + 1)
    (hi : i ≤ y.length) :
    Seg zipLabelsTM (cells y.length)
      (cfgAt w (some .rewind) p (tapeOfList y) ((i : ℤ) - 1) [])
      (cfgAt w (some .scanTag) p (tapeOfList y) ((0 : ℕ) : ℤ) [])
      (i + 1) := by
  have hmin : min p (w.length + 1) = p := Nat.min_eq_left hp
  induction i with
  | zero =>
    have s_end : zipLabelsTM.step
        (cfgAt w (some .rewind) p (tapeOfList y) (((0 : ℕ) : ℤ) - 1) []) =
        cfgAt w (some .scanTag) p (tapeOfList y) ((0 : ℕ) : ℤ) [] := by
      rw [step_cfgAt tr_zipLabelsTM, hmin, (by simp : ((0 : ℕ) : ℤ) - 1 = Int.negSucc 0),
        tapeOfList_negSucc, zipTr_rewind_none, moveInputPosNat_zero hp]
      simp only [SignType.coe_one, List.append_nil, Option.toList_none]
      exact cfgAt_congr rfl (by omega)
    exact Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
      (cfgAt_mem_cells (by omega) (by omega))
  | succ i ih =>
    have hi' : i < y.length := by omega
    have hs : zipLabelsTM.step
        (cfgAt w (some .rewind) p (tapeOfList y) (((i + 1 : ℕ) : ℤ) - 1) []) =
        cfgAt w (some .rewind) p (tapeOfList y) ((i : ℤ) - 1) [] := by
      rw [step_cfgAt tr_zipLabelsTM, hmin, (by omega : ((i + 1 : ℕ) : ℤ) - 1 = ((i : ℕ) : ℤ)),
        tapeOfList_ofNat, List.getElem?_eq_getElem hi', zipTr_rewind_some, moveInputPosNat_zero hp]
      simp only [SignType.coe_neg_one, List.append_nil, Option.toList_none]
      exact cfgAt_congr rfl (by omega)
    exact ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) hs
      (cfgAt_mem_cells (by omega) (by omega))).trans (ih (by omega))).mono (by omega)

private lemma seg_zip_oneWord {pref x rest y out : List Bool} {j i : ℕ}
    (hj : j < y.length) (hi : i ≤ x.length) :
    let w := pref ++ frame x ++ rest
    Seg zipLabelsTM (cells y.length)
      (cfgAt w (some .scanTag) (pref.length + 2 * i + 1) (tapeOfList y) (j : ℤ)
        (out ++ ((x.take i).flatMap fun a => [true, true, true, a])))
      (cfgAt w (some .scanTag) (pref.length + (frame x).length + 1) (tapeOfList y) ((j + 1 : ℕ) : ℤ)
        (out ++ frame (encExample (x, y[j]))))
      (4 * (x.length - i) + 5) := by
  intro w
  obtain ⟨d, hd⟩ : ∃ d, x.length - i = d := ⟨_, rfl⟩
  have hw_len : w.length = pref.length + (2 * x.length + 1) + rest.length := by
    simp only [w, List.length_append, length_frame]
  have hyj : tapeOfList y (j : ℤ) = some y[j] := by
    rw [tapeOfList_ofNat, List.getElem?_eq_getElem hj]
  induction d generalizing i with
  | zero =>
    obtain rfl : i = x.length := by omega
    rw [List.take_length]
    set baseOut := out ++ (x.flatMap fun a => [true, true, true, a])
    have hx_end : inputAt w (pref.length + 2 * x.length + 1) = some false := by
      simp only [inputAt, show pref.length + 2 * x.length + 1 ≠ 0 by omega, ↓reduceIte,
        show pref.length + 2 * x.length + 1 - 1 = pref.length + 2 * x.length by omega, w,
        List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact getElem?_frame_append_length x rest
    have hp_next : pref.length + 2 * x.length + 2 = pref.length + (frame x).length + 1 := by
      rw [length_frame]; omega
    have s₁ : zipLabelsTM.step
        (cfgAt w (some .scanTag) (pref.length + 2 * x.length + 1) (tapeOfList y) (j : ℤ) baseOut) =
        cfgAt w (some .emitF2) (pref.length + (frame x).length + 1) (tapeOfList y) (j : ℤ)
          (baseOut ++ [true]) := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by omega), hx_end, hyj]
      simp only [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : pref.length + 2 * x.length + 1 ≤ w.length),
        SignType.coe_zero, add_zero, Option.toList_some]
      exact cfgAt_congr (by omega) rfl
    have s₂ : zipLabelsTM.step
        (cfgAt w (some .emitF2) (pref.length + (frame x).length + 1) (tapeOfList y) (j : ℤ)
          (baseOut ++ [true])) =
        cfgAt w (some .emitF3) (pref.length + (frame x).length + 1) (tapeOfList y) (j : ℤ)
          (baseOut ++ [true, false]) := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by rw [length_frame]; omega), zipTr_emitF2,
        moveInputPosNat_zero (by rw [length_frame]; omega)]
      simp only [SignType.coe_zero, add_zero, Option.toList_some, List.append_assoc,
        List.singleton_append]
    have s₃ : zipLabelsTM.step
        (cfgAt w (some .emitF3) (pref.length + (frame x).length + 1) (tapeOfList y) (j : ℤ)
          (baseOut ++ [true, false])) =
        cfgAt w (some .emitB) (pref.length + (frame x).length + 1) (tapeOfList y) (j : ℤ)
          (baseOut ++ [true, false, true]) := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by rw [length_frame]; omega), zipTr_emitF3,
        moveInputPosNat_zero (by rw [length_frame]; omega)]
      simp only [SignType.coe_zero, add_zero, Option.toList_some, List.append_assoc,
        List.cons_append, List.nil_append]
    have s₄ : zipLabelsTM.step
        (cfgAt w (some .emitB) (pref.length + (frame x).length + 1) (tapeOfList y) (j : ℤ)
          (baseOut ++ [true, false, true])) =
        cfgAt w (some .emitEnd) (pref.length + (frame x).length + 1) (tapeOfList y)
          ((j + 1 : ℕ) : ℤ) (baseOut ++ [true, false, true, y[j]]) := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by rw [length_frame]; omega), hyj,
        zipTr_emitB_some, moveInputPosNat_zero (by rw [length_frame]; omega)]
      simp only [SignType.coe_one, Option.toList_some, List.append_assoc, List.cons_append,
        List.nil_append]
      exact cfgAt_congr rfl (by push_cast; rfl)
    have s₅ : zipLabelsTM.step
        (cfgAt w (some .emitEnd) (pref.length + (frame x).length + 1) (tapeOfList y)
          ((j + 1 : ℕ) : ℤ) (baseOut ++ [true, false, true, y[j]])) =
        cfgAt w (some .scanTag) (pref.length + (frame x).length + 1) (tapeOfList y)
          ((j + 1 : ℕ) : ℤ) (out ++ frame (encExample (x, y[j]))) := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by rw [length_frame]; omega), zipTr_emitEnd,
        moveInputPosNat_zero (by rw [length_frame]; omega)]
      simp only [SignType.coe_zero, add_zero, Option.toList_some, frame_encExample_eq, baseOut,
        List.append_assoc, List.cons_append, List.nil_append]
    exact ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₁
      (cfgAt_mem_cells (by omega) (by omega))).trans
      ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₂
        (cfgAt_mem_cells (by omega) (by omega))).trans
        ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₃
          (cfgAt_mem_cells (by omega) (by omega))).trans
          ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₄
            (cfgAt_mem_cells (by omega) (by omega))).trans
            (Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₅
              (cfgAt_mem_cells (by omega) (by omega))))))).mono (by omega)
  | succ d ih =>
    have hi' : i < x.length := by omega
    obtain ⟨h₁, h₂⟩ := getElem?_frame_append x rest hi'
    have hx₁ : inputAt w (pref.length + 2 * i + 1) = some true := by
      simp only [inputAt, show pref.length + 2 * i + 1 ≠ 0 by omega, ↓reduceIte,
        show pref.length + 2 * i + 1 - 1 = pref.length + 2 * i by omega, w,
        List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact h₁
    have hx₂ : inputAt w (pref.length + 2 * i + 2) = some x[i] := by
      simp only [inputAt, show pref.length + 2 * i + 2 ≠ 0 by omega, ↓reduceIte,
        show pref.length + 2 * i + 2 - 1 = pref.length + (2 * i + 1) by omega, w,
        List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact h₂
    set curOut := out ++ ((x.take i).flatMap fun a => [true, true, true, a])
    have s₁ : zipLabelsTM.step
        (cfgAt w (some .scanTag) (pref.length + 2 * i + 1) (tapeOfList y) (j : ℤ) curOut) =
        cfgAt w (some .emitT2) (pref.length + 2 * i + 2) (tapeOfList y) (j : ℤ)
          (curOut ++ [true]) := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by omega), hx₁, hyj]
      simp only [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : pref.length + 2 * i + 1 ≤ w.length),
        SignType.coe_zero, add_zero, Option.toList_some]
    have s₂ : zipLabelsTM.step
        (cfgAt w (some .emitT2) (pref.length + 2 * i + 2) (tapeOfList y) (j : ℤ)
          (curOut ++ [true])) =
        cfgAt w (some .emitT3) (pref.length + 2 * i + 2) (tapeOfList y) (j : ℤ)
          (curOut ++ [true, true]) := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by omega), zipTr_emitT2,
        moveInputPosNat_zero (by omega)]
      simp only [SignType.coe_zero, add_zero, Option.toList_some, List.append_assoc,
        List.singleton_append]
    have s₃ : zipLabelsTM.step
        (cfgAt w (some .emitT3) (pref.length + 2 * i + 2) (tapeOfList y) (j : ℤ)
          (curOut ++ [true, true])) =
        cfgAt w (some .scanBit) (pref.length + 2 * i + 2) (tapeOfList y) (j : ℤ)
          (curOut ++ [true, true, true]) := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by omega), zipTr_emitT3,
        moveInputPosNat_zero (by omega)]
      simp only [SignType.coe_zero, add_zero, Option.toList_some, List.append_assoc,
        List.cons_append, List.nil_append]
    have s₄ : zipLabelsTM.step
        (cfgAt w (some .scanBit) (pref.length + 2 * i + 2) (tapeOfList y) (j : ℤ)
          (curOut ++ [true, true, true])) =
        cfgAt w (some .scanTag) (pref.length + 2 * (i + 1) + 1) (tapeOfList y) (j : ℤ)
          (out ++ ((x.take (i + 1)).flatMap fun a => [true, true, true, a])) := by
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by omega), hx₂, zipTr_scanBit_some,
        moveInputPosNat_one (by omega : pref.length + 2 * i + 2 ≤ w.length)]
      have hout : curOut ++ [true, true, true] ++ [x[i]] =
          out ++ ((x.take (i + 1)).flatMap fun a => [true, true, true, a]) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        simp [curOut, List.append_assoc]
      simp only [SignType.coe_zero, add_zero, Option.toList_some, hout]
      exact cfgAt_congr (by omega) rfl
    exact ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₁
      (cfgAt_mem_cells (by omega) (by omega))).trans
      ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₂
        (cfgAt_mem_cells (by omega) (by omega))).trans
        ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₃
          (cfgAt_mem_cells (by omega) (by omega))).trans
          ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₄
            (cfgAt_mem_cells (by omega) (by omega))).trans
            (ih (i := i + 1) (by omega) (by omega)))))).mono (by omega)

private lemma seg_zip_scanList {pref y out : List Bool} {xs : List (List Bool)} {j : ℕ}
    (hj : j ≤ y.length) :
    let w := pref ++ encList encBits xs
    ∃ cEnd, cEnd.state = none ∧ cEnd.output = out ++ encSample (xs.zip (y.drop j)) ∧
      Seg zipLabelsTM (cells y.length)
        (cfgAt w (some .scanTag) (pref.length + 1) (tapeOfList y) (j : ℤ) out) cEnd
        (5 * (encList encBits xs).length + 1) := by
  induction xs generalizing pref j out with
  | nil =>
    set w := pref ++ encList encBits []
    have hw : w = pref := by simp [w, encList_nil]
    have s_end : zipLabelsTM.step
        (cfgAt w (some .scanTag) (pref.length + 1) (tapeOfList y) (j : ℤ) out) =
        cfgAt w none (pref.length + 1) (tapeOfList y) (j : ℤ) out := by
      have hx : inputAt w (pref.length + 1) = none := by rw [hw]; simp [inputAt]
      rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by simp [hw]), hx]
      cases tapeOfList y (j : ℤ) <;>
        simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr,
          moveInputPosNat_zero (by simp [hw] : pref.length + 1 ≤ w.length + 1)]
    exact ⟨cfgAt w none (pref.length + 1) (tapeOfList y) (j : ℤ) out, rfl,
      by simp [cfgAt],
      (Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
        (cfgAt_mem_cells (by omega) (by omega))).mono (by simp [encList_nil])⟩
  | cons x xs ih =>
    by_cases hlt : j < y.length
    · have hw_eq : pref ++ encList encBits (x :: xs) = pref ++ frame x ++ encList encBits xs := by
        simp only [encList_cons, encBits_apply, List.append_assoc]
      have hw1 := seg_zip_oneWord (pref := pref) (x := x) (rest := encList encBits xs) (y := y)
        (out := out) (j := j) (i := 0) hlt (Nat.zero_le _)
      simp only [Nat.mul_zero, add_zero, Nat.sub_zero, List.take_zero, List.flatMap_nil,
        List.append_nil] at hw1
      obtain ⟨cEnd, hst, hout, hrec⟩ := ih (pref := pref ++ frame x)
        (out := out ++ frame (encExample (x, y[j]))) (j := j + 1) (by omega)
      have hdrop : y.drop j = y[j] :: y.drop (j + 1) := List.drop_eq_getElem_cons hlt
      have hout_eq : out ++ frame (encExample (x, y[j])) ++
          encSample (xs.zip (y.drop (j + 1))) =
          out ++ encSample ((x :: xs).zip (y.drop j)) := by
        rw [hdrop, List.zip_cons_cons, encSample_cons, List.append_assoc]
      have hpos : (pref ++ frame x).length + 1 = pref.length + (frame x).length + 1 := by
        rw [List.length_append]
      rw [hpos] at hrec
      dsimp only
      rw [hw_eq]
      refine ⟨cEnd, hst, hout_eq ▸ hout, (hw1.trans hrec).mono ?_⟩
      simp only [encList_cons, encBits_apply, List.length_append, length_frame]
      omega
    · have hj_eq : j = y.length := by omega
      subst hj_eq
      set w := pref ++ encList encBits (x :: xs)
      have ht : tapeOfList y (y.length : ℤ) = none := by
        rw [tapeOfList_ofNat, List.getElem?_eq_none le_rfl]
      have s_end : zipLabelsTM.step
          (cfgAt w (some .scanTag) (pref.length + 1) (tapeOfList y) (y.length : ℤ) out) =
          cfgAt w none (pref.length + 1) (tapeOfList y) (y.length : ℤ) out := by
        rw [step_cfgAt tr_zipLabelsTM, min_eq_left (by simp [w]), ht]
        cases inputAt w (pref.length + 1) <;>
          simp [zipTr, zipLabelsMachine, MultiTapeMachine.ofTr_tr,
            moveInputPosNat_zero (by simp [w] : pref.length + 1 ≤ w.length + 1)]
      exact ⟨cfgAt w none (pref.length + 1) (tapeOfList y) (y.length : ℤ) out, rfl,
        by simp [cfgAt, List.drop_length],
        (Seg.single (cfgAt_mem_cells (by omega) le_rfl) s_end
          (cfgAt_mem_cells (by omega) le_rfl)).mono (by omega)⟩

/-- Strict linear-time `ComputableInO` certificate for zipping labels with a list of bitstrings. -/
theorem computableInO_zipLabels :
    ComputableInO (fun p : List Bool × List (List Bool) => p.2.zip p.1)
      (encPair encBits (encList encBits)) encSample
      (fun p => (encPair encBits (encList encBits) p).length)
      (fun p => (encPair encBits (encList encBits) p).length) := by
  have hts : ComputableInTimeAndSpace (fun p : List Bool × List (List Bool) => p.2.zip p.1)
      (encPair encBits (encList encBits)) encSample
      (fun p => 6 * ((encPair encBits (encList encBits) p).length + 1))
      (fun p => (encPair encBits (encList encBits) p).length + 2) := by
    refine ⟨1, ZipState, inferInstance, zipLabelsTM, fun ⟨y, xs⟩ => ?_⟩
    dsimp only
    have hw_eq : encPair encBits (encList encBits) (y, xs) = frame y ++ encList encBits xs := by
      simp [encPair_apply, encBits_apply]
    rw [hw_eq]
    have hinit : zipLabelsTM.initCfg (frame y ++ encList encBits xs) =
        cfgAt (frame y ++ encList encBits xs) (some .copyTag) (2 * 0 + 1)
          (tapeOfList (y.take 0)) ((0 : ℕ) : ℤ) [] := by
      tm_step [MultiTapeNTM.initCfg, Cfg.init, cfgAt]
    have hcopy := seg_zip_copy (y := y) (v := encList encBits xs) (i := 0) (Nat.zero_le _)
    have hrew := seg_zip_rewind (w := frame y ++ encList encBits xs) (y := y)
      (p := 2 * y.length + 2) (i := y.length) (by simp [length_frame]) le_rfl
    obtain ⟨cEnd, hst, hout, hscan⟩ :=
      seg_zip_scanList (pref := frame y) (y := y) (out := []) (xs := xs) (j := 0) (Nat.zero_le _)
    simp only [List.nil_append, List.drop_zero, length_frame] at hout hscan
    obtain ⟨steps, hsteps, hrun, hcells⟩ :=
      (show Seg zipLabelsTM (cells y.length)
          (zipLabelsTM.initCfg (frame y ++ encList encBits xs)) cEnd
          (6 * ((frame y ++ encList encBits xs).length + 1)) by
        rw [hinit]
        refine (hcopy.trans (hrew.trans hscan)).mono ?_
        rw [List.length_append, length_frame]; omega)
    have hhalt : (zipLabelsTM.runFrom
        (zipLabelsTM.initCfg (frame y ++ encList encBits xs)) steps).Halted := by
      rw [hrun]; exact hst
    refine ⟨⟨steps, hhalt, by rw [hrun]; exact hout⟩,
      runsInTime_of_halted (by rw [runFrom_eq_of_halt _ _ hsteps hhalt]; exact hhalt),
      runsInSpace_of_halted hhalt ?_⟩
    simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    exact (spaceUsedByTape_le_card _ hcells).trans
      (by simp only [cells, Int.card_Icc, List.length_append, length_frame]; omega)
  refine ComputableInO.of_bounds hts 6 (fun _ => by omega) (fun _ => by omega) fun ⟨y, xs⟩ => ?_
  have hlen_zip : (encSample (xs.zip y)).length ≤ 3 * (encList encBits xs).length + 6 * y.length :=
    by
    induction xs generalizing y with
    | nil => simp
    | cons x xs ih =>
      cases y with
      | nil => simp
      | cons b bs =>
        have hfr : (frame (encExample (x, b))).length = 4 * x.length + 5 := by
          rw [frame_encExample_eq, List.length_append]
          have h4 : (x.flatMap fun a => [true, true, true, a]).length = 4 * x.length := by
            induction x with
            | nil => simp
            | cons c cs ihc => simp [ihc]; omega
          simp [h4]
        rw [List.zip_cons_cons, encSample_cons]
        simp only [encList_cons, encBits_apply, List.length_append, hfr, length_frame,
          List.length_cons]
        have := ih (y := bs)
        omega
  simp only [length_encPair, encBits_apply]
  omega

/-! ### 4. Combined linear-time `buildSample` certificate -/

/-- Linear-overhead `ComputableInO` certificate for `buildSample k z ρ y`: runs in time
`O(|input| + |encList encBits (chunkPrefix k z ρ)|)`. -/
theorem computableInO_buildSample :
    ComputableInO (fun p : List Bool × (List Bool × (ℕ × List Bool)) =>
        buildSample p.2.2.1 p.2.1 p.2.2.2 p.1)
      (encPair encBits (encPair encBits (encPair encUnary encBits))) encSample
      (fun p => (encPair encBits (encPair encBits (encPair encUnary encBits)) p).length +
        (encList encBits (chunkPrefix p.2.2.1 p.2.1 p.2.2.2)).length)
      (fun p => (encPair encBits (encPair encBits (encPair encUnary encBits)) p).length +
        (encList encBits (chunkPrefix p.2.2.1 p.2.1 p.2.2.2)).length) := by
  have hy := ComputableInO.fst encBits (encPair encBits (encPair encUnary encBits))
  have hxs := computableInO_chunkPrefix.comp
    (ComputableInO.snd encBits (encPair encBits (encPair encUnary encBits)))
  have hpair := hy.prod hxs
  have hzip := computableInO_zipLabels.comp hpair
  refine hzip.mono 4 (fun p => ?_) (fun p => ?_)
  · simp only [Function.comp_apply, length_encPair, encBits_apply]; omega
  · simp only [Function.comp_apply, length_encPair, encBits_apply]; omega

end Papers.arxiv_2507_13222
