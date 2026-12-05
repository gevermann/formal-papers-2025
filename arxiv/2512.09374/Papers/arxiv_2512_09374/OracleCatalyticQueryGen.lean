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

public import Papers.arxiv_2512_09374.OracleCatalyticBlockHelpers
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logspace Query-List Generation and Linear-Space `ComputableInSpace` Helpers

This module provides reusable `ComputableInSpace` and `QueryMachine`-based `FL` machinery for the
two-round `CL^{NP}_{2-round}` constructions in `OracleCatalyticSAT.lean` and
`OracleCatalyticDerand.lean`:

* Linear-space `ComputableInSpace` combinators on raw bit words (`encBits`), bit-length bounds
  (`size_le_log2_succ`), and fixed-width binary
  codecs (`encFixed`, `decFixed`), `BlockOpCmd` encoders, `frameBody`, and polynomial evaluation.
* Modular `QueryMachine` trace-composition helpers (`qmEmitSlice`) and framed-pair indexing laws.
* `sliceQueryList` and `computableInLogSpace_sliceQueryList`: a generic `FL` query-list generator
  producing `(List.range (numQ ctx)).map fun idx => ((x, qMeta (ctx, idx)), τ[off..off+len))` from
  `((x, u), τ)` with `u` capped at `cU * (Nat.size x.length + 1)` bits so space stays `O(log |inp|)`
  even on arbitrary malformed or long `u`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open Cslib.Complexity

/-! ### 1. Linear-Space Combinators on `encBits`, Fixed-Width Codecs, and `BlockOpCmd` -/

section InSpaceHelpers

/-- Unterminated framed body: each bit `b` becomes `[true, b]`. -/
@[expose] def frameBody (w : List Bool) : List Bool :=
  w.flatMap fun b => [true, b]

theorem frame_eq_frameBody (w : List Bool) : frame w = frameBody w ++ [false] := rfl

theorem frameBody_nil : frameBody [] = [] := rfl

theorem frameBody_cons (b : Bool) (w : List Bool) : frameBody (b :: w) = true :: b :: frameBody w :=
  rfl

theorem frameBody_append (u v : List Bool) : frameBody (u ++ v) = frameBody u ++ frameBody v := by
  simp [frameBody, List.flatMap_append]

theorem length_frameBody (w : List Bool) : (frameBody w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [frameBody_cons, ih]; omega

theorem frameBody_eq_encTwoBitStream (w : List Bool) : frameBody w = encTwoBitStream w := rfl

theorem frameBody_eq_rev_drop_rev (w : List Bool) :
    frameBody w = ((frame w).reverse.drop 1).reverse := by
  rw [frame_eq_frameBody, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.drop_succ_cons, List.drop_zero, List.reverse_reverse]

theorem frame_append_eq (u v : List Bool) : frame (u ++ v) = frameBody u ++ frame v := by
  simp [frame_eq_frameBody, frameBody_append, List.append_assoc]

theorem frameBody_frameBody_frameBody (x : List Bool) :
    frameBody (frameBody (frameBody x)) =
      x.flatMap fun b => [true, true, true, true, true, true, true, b] := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [frameBody_cons, List.flatMap_cons, List.cons_append, List.nil_append, ih]

theorem frame_triple_eq (x m s : List Bool) :
    frame (encPair (encPair encBits encBits) encBits ((x, m), s)) =
      (x.flatMap fun b => [true, true, true, true, true, true, true, b]) ++
        [true, true, true, false] ++ frameBody (frame m) ++ frameBody s ++ [false] := by
  change frame (frame (frame x ++ m) ++ s) = _
  rw [frame_append_eq, frame_append_eq, frameBody_append, frame_eq_frameBody x, frameBody_append,
    frameBody_append, frameBody_frameBody_frameBody, frame_eq_frameBody s]
  simp [frameBody, List.append_assoc]

theorem oc_length_encNat_le_log2_succ {n m : ℕ} (h : n ≤ m) :
    (encNat n).length ≤ Nat.log2 m + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.log2_eq_log_two]
  refine Nat.size_le.mpr ?_
  exact lt_of_le_of_lt h (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)

theorem size_le_log2_succ {n m : ℕ} (h : n ≤ m) : Nat.size n ≤ Nat.log2 m + 1 := by
  simpa [encNat_apply, Nat.size_eq_bits_len] using oc_length_encNat_le_log2_succ h

theorem decFixed_append_singleton (l : List Bool) (b : Bool) :
    decFixed (l ++ [b]) = decFixed l + if b then 2 ^ l.length else 0 := by
  induction l with
  | nil => cases b <;> simp [decFixed_nil, decFixed_cons]
  | cons a l ih =>
    simp only [List.cons_append, decFixed_cons, ih, List.length_cons, pow_succ]
    cases a <;> cases b <;> simp <;> ring

theorem decFixed_natBits (n : ℕ) : decFixed (Nat.bits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; rfl
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hbits : n.bits = (decide (n % 2 = 1)) :: (n / 2).bits := by
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · have hm : m ≠ 0 := by omega
          rw [show 2 * m = Nat.bit false m by simp [Nat.bit],
            Nat.bits_append_bit _ _ (by simp [hm])]
          simp
        · rw [show 2 * m + 1 = Nat.bit true m by simp [Nat.bit],
            Nat.bits_append_bit _ _ (by simp)]
          simp [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
      rw [hbits, decFixed_cons, ih _ hlt]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

theorem encFixed_eq_lowBits (B v : ℕ) : encFixed B v = Cslib.BitString.lowBits B v := rfl

section BitSpaceOps

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

theorem cis_bitsLength :
    ComputableInSpace (fun w : List Bool => w.length) encBits encNat fun w => w.length :=
  of_inO ComputableInO.lengthNat

theorem cis_bitsAppend :
    ComputableInSpace (fun p : List Bool × List Bool => p.1 ++ p.2)
      (encPair encBits encBits) encBits fun p => (encPair encBits encBits p).length :=
  ((fst encBits encBits).append (snd encBits encBits) fun _ => rfl).weaken
    (.add (.refl _) (.refl _))

theorem cis_bitsSnoc :
    ComputableInSpace (fun p : List Bool × Bool => p.1 ++ [p.2])
      (encPair encBits encBool) encBits fun p => (encPair encBits encBool p).length :=
  ((fst encBits encBool).append
    ((snd encBits encBool).of_enc_eq (encC := encBits) (g := fun p => [p.2]) fun _ => rfl)
    fun _ => rfl).weaken (.add (.refl _) (.refl _))

theorem cis_bitsCons :
    ComputableInSpace (fun p : Bool × List Bool => p.1 :: p.2)
      (encPair encBool encBits) encBits fun p => (encPair encBool encBits p).length :=
  (((fst encBool encBits).of_enc_eq (encC := encBits) (g := fun p => [p.1]) fun _ => rfl).append
    (snd encBool encBits) fun _ => rfl).weaken (.add (.refl _) (.refl _))

theorem cis_bitsTake :
    ComputableInSpace (fun p : List Bool × ℕ => p.1.take p.2)
      (encPair encBits encNat) encBits fun p => (encPair encBits encNat p).length := by
  have hw := fst encBits encNat
  have hn := snd encBits encNat
  have hrev := budget_comp_linear bitsReverse hw
  have hlen := budget_comp_linear cis_bitsLength hw
  have hcnt := budget_natSub hlen hn
  have hdrop := budget_comp_linear bitsDrop (budget_prod hrev hcnt)
  exact (budget_comp_linear bitsReverse hdrop).of_enc_eq fun p => by
    rw [← List.reverse_take, List.reverse_reverse]

theorem cis_frameBody :
    ComputableInSpace frameBody encBits encBits fun w => w.length := by
  have hfr := ComputableInSpace.frame encBits
  have hrev := budget_comp_linear bitsReverse hfr
  have hdrop := budget_comp_linear bitsDrop (budget_prod hrev (budget_const (encB := encNat) 1))
  exact (budget_comp_linear bitsReverse hdrop).of_enc_eq fun w => by
    simp [encBits_apply, frameBody_eq_rev_drop_rev]

theorem cis_decFixed :
    ComputableInSpace decFixed encBits encNat fun w => w.length := by
  let step : List Bool × ℕ → List Bool × ℕ :=
    fun p => (p.1.drop 1, p.2 + p.2 + if p.1.getD 0 false then 1 else 0)
  have hiter : ∀ (l : List Bool) (acc : ℕ),
      step^[l.length] (l, acc) = ([], 2 ^ l.length * acc + decFixed l.reverse) := by
    intro l
    induction l with
    | nil => intro acc; simp [decFixed_nil]
    | cons b l ih =>
      intro acc
      rw [List.length_cons, Function.iterate_succ_apply]
      dsimp only [step]
      simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero]
      rw [ih, List.reverse_cons, decFixed_append_singleton, pow_succ]
      cases b <;> simp <;> ring
  have hstep : ComputableInSpace step (encPair encBits encNat) (encPair encBits encNat)
      fun p => (encPair encBits encNat p).length := by
    have hl := fst encBits encNat
    have ha := snd encBits encNat
    have hdrop := budget_comp_linear bitsDrop (budget_prod hl (budget_const (encB := encNat) 1))
    have hbit := budget_comp_linear (bitsGetD false)
      (budget_prod hl (budget_const (encB := encNat) 0))
    have hadd1 := budget_ite hbit
      (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
    have hna := budget_natAdd (budget_natAdd ha ha) hadd1
    exact budget_prod hdrop hna
  have hstate (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
      (encPair encBits encNat (step^[k] (w.reverse, 0))).length ≤ 4 * w.length + 4 := by
    have hpref : w.reverse = (w.reverse.take k) ++ (w.reverse.drop k) :=
      (List.take_append_drop k w.reverse).symm
    have hrun_k : step^[k] (w.reverse, 0) =
        (w.reverse.drop k, decFixed (w.reverse.take k).reverse) := by
      have hgen : ∀ (u v : List Bool) (acc : ℕ),
          step^[u.length] (u ++ v, acc) = (v, 2 ^ u.length * acc + decFixed u.reverse) := by
        intro u
        induction u with
        | nil => intro v acc; simp [decFixed_nil]
        | cons b u ih =>
          intro v acc
          rw [List.length_cons, Function.iterate_succ_apply]
          dsimp only [step]
          simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero]
          rw [ih, List.reverse_cons, decFixed_append_singleton, pow_succ]
          cases b <;> simp <;> ring
      have hlen_t : (w.reverse.take k).length = k := by simp [List.length_take]; omega
      have h := hgen (w.reverse.take k) (w.reverse.drop k) 0
      rw [← hpref, hlen_t] at h
      simpa using h
    rw [hrun_k, length_encPair, encBits_apply, encNat_apply, Nat.size_eq_bits_len, List.length_drop,
      List.length_reverse]
    have hsz : (decFixed (w.reverse.take k).reverse).size ≤ w.length := by
      refine Nat.size_le.mpr ?_
      refine (decFixed_lt _).trans_le (Nat.pow_le_pow_right two_pos ?_)
      simp [List.length_take]
    dsimp only
    omega
  have hinit := budget_prod bitsReverse (budget_const (encIn := encBits) (encB := encNat) 0)
  have hrun := budget_iterate cis_bitsLength hinit hstep hstate
    (.of_le_linear 4 4 fun _ => by omega)
  exact (snd' hrun).of_enc_eq fun w => by
    have h := hiter w.reverse 0
    rw [List.length_reverse, List.reverse_reverse] at h
    simp [h]

theorem cis_encFixed :
    ComputableInSpace (fun p : ℕ × ℕ => encFixed p.1 p.2) (encPair encNat encNat) encBits
      fun p => p.1 + (encPair encNat encNat p).length :=
  (budget_comp_linear listToBits lowBits_inSpace).of_enc_eq fun _ => rfl

theorem budget_bitsLength {w : α → List Bool} (hw : ComputableInSpace w encIn encBits Bs) :
    ComputableInSpace (fun x => (w x).length) encIn encNat Bs :=
  budget_comp_linear cis_bitsLength hw

theorem budget_bitsAppend {u v : α → List Bool} (hu : ComputableInSpace u encIn encBits Bs)
    (hv : ComputableInSpace v encIn encBits Bs) :
    ComputableInSpace (fun x => u x ++ v x) encIn encBits Bs :=
  budget_comp_linear cis_bitsAppend (budget_prod hu hv)

theorem budget_bitsSnoc {w : α → List Bool} {b : α → Bool}
    (hw : ComputableInSpace w encIn encBits Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => w x ++ [b x]) encIn encBits Bs :=
  budget_comp_linear cis_bitsSnoc (budget_prod hw hb)

theorem budget_bitsCons {b : α → Bool} {w : α → List Bool}
    (hb : ComputableInSpace b encIn encBool Bs) (hw : ComputableInSpace w encIn encBits Bs) :
    ComputableInSpace (fun x => b x :: w x) encIn encBits Bs :=
  budget_comp_linear cis_bitsCons (budget_prod hb hw)

theorem budget_bitsDrop {w : α → List Bool} {n : α → ℕ}
    (hw : ComputableInSpace w encIn encBits Bs) (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun x => (w x).drop (n x)) encIn encBits Bs :=
  budget_comp_linear bitsDrop (budget_prod hw hn)

theorem budget_bitsTake {w : α → List Bool} {n : α → ℕ}
    (hw : ComputableInSpace w encIn encBits Bs) (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun x => (w x).take (n x)) encIn encBits Bs :=
  budget_comp_linear cis_bitsTake (budget_prod hw hn)

theorem budget_bitsGetD (fallback : Bool) {w : α → List Bool} {i : α → ℕ}
    (hw : ComputableInSpace w encIn encBits Bs) (hi : ComputableInSpace i encIn encNat Bs) :
    ComputableInSpace (fun x => (w x).getD (i x) fallback) encIn encBool Bs :=
  budget_comp_linear (bitsGetD fallback) (budget_prod hw hi)

theorem budget_bitsReverse {w : α → List Bool} (hw : ComputableInSpace w encIn encBits Bs) :
    ComputableInSpace (fun x => (w x).reverse) encIn encBits Bs :=
  budget_comp_linear bitsReverse hw

theorem budget_frame {w : α → List Bool} (hw : ComputableInSpace w encIn encBits Bs) :
    ComputableInSpace (fun x => frame (w x)) encIn encBits Bs :=
  budget_comp_linear (ComputableInSpace.frame encBits) hw

theorem budget_frameBody {w : α → List Bool} (hw : ComputableInSpace w encIn encBits Bs) :
    ComputableInSpace (fun x => frameBody (w x)) encIn encBits Bs :=
  budget_comp_linear cis_frameBody hw

theorem budget_decFixed {w : α → List Bool} (hw : ComputableInSpace w encIn encBits Bs) :
    ComputableInSpace (fun x => decFixed (w x)) encIn encNat Bs :=
  budget_comp_linear cis_decFixed hw

theorem budget_encFixed {B v : α → ℕ} (hB : ComputableInSpace B encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hB_le : B ≼ Bs) :
    ComputableInSpace (fun x => encFixed (B x) (v x)) encIn encBits Bs :=
  budget_comp cis_encFixed (budget_prod hB hv)
    (hB_le.add (budget_prod hB hv).length_le)

theorem budget_bitsReplicateFalse {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hn_le : n ≼ Bs) :
    ComputableInSpace (fun x => List.replicate (n x) false) encIn encBits Bs :=
  (budget_encFixed hn (budget_const 0) hn_le).of_enc_eq fun x =>
    List.ext_getElem (by simp [encFixed_eq]) fun i h1 h2 => by simp [encFixed_eq]

theorem budget_natSize {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun x => Nat.size (n x)) encIn encNat Bs :=
  budget_comp_linear natSize hn

theorem oc_budget_natLog2 {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun x => Nat.log2 (n x)) encIn encNat Bs := by
  have hz := budget_natIsZero hn
  have hsz := budget_natPred (budget_natSize hn)
  exact (budget_ite hz (budget_const 0) hsz).of_enc_eq fun x => by
    by_cases h0 : n x = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hs : Nat.size (n x) = Nat.log2 (n x) + 1 := by
        rw [Nat.log2_eq_log_two]
        have hlt : n x < 2 ^ (Nat.log 2 (n x) + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n x)
        have hge : 2 ^ Nat.log 2 (n x) ≤ n x := Nat.pow_log_le_self 2 h0
        have h1 : Nat.size (n x) ≤ Nat.log 2 (n x) + 1 := Nat.size_le.mpr hlt
        have h2 : Nat.log 2 (n x) + 1 ≤ Nat.size (n x) := by
          by_contra hlt2
          have hlt3 : Nat.size (n x) ≤ Nat.log 2 (n x) := by omega
          have := (Nat.lt_size_self (n x)).trans_le (Nat.pow_le_pow_right two_pos hlt3)
          omega
        omega
      rw [hs]; simp

theorem budget_natBits {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun x => Nat.bits (n x)) encIn encBits Bs :=
  hn.of_enc_eq fun _ => rfl

theorem budget_natLe' {a b : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => decide (a x ≤ b x)) encIn encBool Bs :=
  (budget_boolNot (budget_natLt hb ha)).of_enc_eq fun x => by
    by_cases h : a x ≤ b x
    · simp [h, show ¬ b x < a x by omega]
    · simp [h, show b x < a x by omega]

theorem budget_polyEval (p : Polynomial ℕ) {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun x => p.eval (n x)) encIn encNat Bs := by
  have hsum : ∀ d : ℕ, ComputableInSpace
      (fun x => ∑ i ∈ Finset.range d, p.coeff i * n x ^ i) encIn encNat Bs := by
    intro d
    induction d with
    | zero => simpa using budget_const (encIn := encIn) (encB := encNat) (Bs := Bs) 0
    | succ d ih =>
      have hterm := budget_natMul (budget_const (p.coeff d)) (budget_natPow hn d)
      exact (budget_natAdd ih hterm).of_enc_eq fun x => by rw [Finset.sum_range_succ]
  exact (hsum (p.natDegree + 1)).of_enc_eq fun x => by
    rw [Polynomial.eval_eq_sum_range]

theorem budget_encBlockCmd_delWindow {a d : α → ℕ} {data : α → List Bool}
    (ha : ComputableInSpace a encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs)
    (hdata : ComputableInSpace data encIn encBits Bs) :
    ComputableInSpace (fun x => encBlockCmd (.delWindow (a x) (d x) (data x)))
      encIn encBits Bs := by
  have h1 := budget_frameBody (budget_natBits ha)
  have h2 := budget_frameBody (budget_natBits hd)
  have h3 := budget_frameBody hdata
  have hall := budget_bitsAppend
    (budget_bitsAppend
      (budget_bitsAppend
        (budget_bitsAppend
          (budget_bitsAppend (budget_const [true, false]) h1)
          (budget_const [false, false]))
        h2)
      (budget_const [false, false]))
    h3
  exact hall.of_enc_eq fun x => by
    simp [encBlockCmd_delWindow, frameBody_eq_encTwoBitStream,
      List.append_assoc]

theorem budget_encBlockCmd_insWindow {a d : α → ℕ} {data : α → List Bool}
    (ha : ComputableInSpace a encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs)
    (hdata : ComputableInSpace data encIn encBits Bs) :
    ComputableInSpace (fun x => encBlockCmd (.insWindow (a x) (d x) (data x)))
      encIn encBits Bs := by
  have h1 := budget_frameBody (budget_natBits ha)
  have h2 := budget_frameBody (budget_natBits hd)
  have h3 := budget_frameBody hdata
  have hall := budget_bitsAppend
    (budget_bitsAppend
      (budget_bitsAppend
        (budget_bitsAppend
          (budget_bitsAppend (budget_const [true, true]) h1)
          (budget_const [false, false]))
        h2)
      (budget_const [false, false]))
    h3
  exact hall.of_enc_eq fun x => by
    simp [encBlockCmd_insWindow, frameBody_eq_encTwoBitStream,
      List.append_assoc]

end BitSpaceOps

end InSpaceHelpers

/-! ### 2. `QueryMachine` Trace Composition and Framed-Pair Bit Indexing -/

section QueryMachineHelpers

/-- Bits emitted during the first `t` steps of `M` from state `s` on input `w`. -/
@[expose] def qmEmitSlice {σ : Type*} (M : QueryMachine σ) (w : List Bool) (s : σ) (t : ℕ) :
    List Bool :=
  ((List.range t).map fun i =>
    if M.halted (M.runFrom w s i) then []
    else M.emit (M.runFrom w s i, M.read w (M.runFrom w s i))).flatten

theorem qmOutput_eq {σ : Type*} (M : QueryMachine σ) (w : List Bool) (t : ℕ) :
    M.output w t = qmEmitSlice M w M.init t ++ M.finish (M.run w t) := rfl

theorem qmEmitSlice_zero {σ : Type*} (M : QueryMachine σ) (w : List Bool) (s : σ) :
    qmEmitSlice M w s 0 = [] := rfl

theorem qmEmitSlice_succ {σ : Type*} (M : QueryMachine σ) (w : List Bool) (s : σ) (t : ℕ) :
    qmEmitSlice M w s (t + 1) = qmEmitSlice M w s t ++
      (if M.halted (M.runFrom w s t) then []
       else M.emit (M.runFrom w s t, M.read w (M.runFrom w s t))) := by
  simp [qmEmitSlice, List.range_succ]

theorem qmEmitSlice_add {σ : Type*} (M : QueryMachine σ) (w : List Bool) (s : σ) (a b : ℕ) :
    qmEmitSlice M w s (a + b) = qmEmitSlice M w s a ++ qmEmitSlice M w (M.runFrom w s a) b := by
  induction b with
  | zero => simp [qmEmitSlice_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, qmEmitSlice_succ, qmEmitSlice_succ, ih, List.append_assoc,
      QueryMachine.runFrom_add]

theorem qmEmitSlice_eq_nil_of_emit_nil {σ : Type*} (M : QueryMachine σ) (w : List Bool) (s : σ)
    (t : ℕ) (h : ∀ i < t, M.emit (M.runFrom w s i, M.read w (M.runFrom w s i)) = []) :
    qmEmitSlice M w s t = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [qmEmitSlice_succ, ih (fun i hi => h i (by omega)), h t (Nat.lt_succ_self t)]
    simp

theorem qmPre_add {σ : Type*} (M : QueryMachine σ) (w : List Bool) (s : σ) {a b : ℕ}
    (ha : ∀ i < a, M.halted (M.runFrom w s i) = false)
    (hb : ∀ j < b, M.halted (M.runFrom w (M.runFrom w s a) j) = false) :
    ∀ k < a + b, M.halted (M.runFrom w s k) = false := by
  intro k hk
  by_cases hka : k < a
  · exact ha k hka
  · have hsub : k = a + (k - a) := by omega
    rw [hsub, QueryMachine.runFrom_add]
    exact hb (k - a) (by omega)

theorem qmBound_add {σ : Type*} (M : QueryMachine σ) (w : List Bool) (s : σ)
    (P : σ → Prop) {a b : ℕ}
    (ha : ∀ i ≤ a, P (M.runFrom w s i))
    (hb : ∀ j ≤ b, P (M.runFrom w (M.runFrom w s a) j)) :
    ∀ k ≤ a + b, P (M.runFrom w s k) := by
  intro k hk
  by_cases hka : k ≤ a
  · exact ha k hka
  · have hsub : k = a + (k - a) := by omega
    rw [hsub, QueryMachine.runFrom_add]
    exact hb (k - a) (by omega)

/-- Bit indexing inside `frameBody l ++ suf`. -/
theorem frameBody_append_getElem?_even (l suf : List Bool) {k : ℕ} (hk : k < l.length) :
    (frameBody l ++ suf)[2 * k]? = some true := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b l ih =>
    cases k with
    | zero => simp [frameBody_cons]
    | succ k =>
      have hk' : k < l.length := by simp at hk; omega
      simpa [frameBody_cons, show 2 * (k + 1) = (2 * k) + 2 by omega] using ih hk'

theorem frameBody_append_getElem?_odd (l suf : List Bool) {k : ℕ} (hk : k < l.length) :
    (frameBody l ++ suf)[2 * k + 1]? = some (l[k]'hk) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b l ih =>
    cases k with
    | zero => simp [frameBody_cons]
    | succ k =>
      have hk' : k < l.length := by simp at hk; omega
      simpa [frameBody_cons, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] using ih hk'

theorem frame_append_getElem?_end (l suf : List Bool) :
    (frame l ++ suf)[2 * l.length]? = some false := by
  rw [frame_eq_frameBody, List.append_assoc, List.singleton_append]
  have hlen : (frameBody l).length = 2 * l.length := length_frameBody l
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl

theorem frame_append_getElem?_tail (l suf : List Bool) (j : ℕ) :
    (frame l ++ suf)[2 * l.length + 1 + j]? = suf[j]? := by
  have hlen : (frame l).length = 2 * l.length + 1 := length_frame l
  rw [List.getElem?_append_right (by omega), hlen, show 2 * l.length + 1 + j - (2 * l.length + 1) =
    j by omega]

theorem doubleFrame_append_x_tag (x u suf : List Bool) {k : ℕ} (hk : k < x.length) :
    (frame (frame x ++ u) ++ suf)[4 * k + 1]? = some true := by
  rw [frame_append_eq, List.append_assoc, frame_eq_frameBody x, frameBody_append,
    List.append_assoc]
  have h1 : 4 * k + 1 = 2 * (2 * k) + 1 := by omega
  rw [h1, frameBody_append_getElem?_odd (frameBody x) _ (by rw [length_frameBody]; omega)]
  have h2 := frameBody_append_getElem?_even x [] hk
  rw [List.append_nil] at h2
  rw [List.getElem?_eq_getElem (by rw [length_frameBody]; omega)] at h2
  exact h2

theorem doubleFrame_append_x_bit (x u suf : List Bool) {k : ℕ} (hk : k < x.length) :
    (frame (frame x ++ u) ++ suf)[4 * k + 3]? = some (x[k]'hk) := by
  rw [frame_append_eq, List.append_assoc, frame_eq_frameBody x, frameBody_append,
    List.append_assoc]
  have h1 : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by omega
  rw [h1, frameBody_append_getElem?_odd (frameBody x) _ (by rw [length_frameBody]; omega)]
  have h2 := frameBody_append_getElem?_odd x [] hk
  rw [List.append_nil] at h2
  rw [List.getElem?_eq_getElem (by rw [length_frameBody]; omega)] at h2
  exact h2

theorem doubleFrame_append_x_end (x u suf : List Bool) :
    (frame (frame x ++ u) ++ suf)[4 * x.length + 1]? = some false := by
  rw [frame_append_eq, List.append_assoc, frame_eq_frameBody x, frameBody_append,
    List.append_assoc]
  have hlen : (frameBody (frameBody x)).length = 4 * x.length := by
    rw [length_frameBody, length_frameBody]; ring
  rw [List.getElem?_append_right (by omega), hlen,
    show 4 * x.length + 1 - 4 * x.length = 1 by omega]
  rfl

theorem doubleFrame_append_u_drop (x u suf : List Bool) (j : ℕ) :
    (frame (frame x ++ u) ++ suf)[4 * x.length + 2 + j]? = (frame u ++ suf)[j]? := by
  rw [frame_append_eq, List.append_assoc]
  have hlen : (frameBody (frame x)).length = 4 * x.length + 2 := by
    rw [length_frameBody, length_frame]; ring
  rw [List.getElem?_append_right (by omega), hlen,
    show 4 * x.length + 2 + j - (4 * x.length + 2) = j by omega]

theorem doubleFrame_append_suf (x u suf : List Bool) (j : ℕ) :
    (frame (frame x ++ u) ++ suf)[4 * x.length + 2 * u.length + 3 + j]? = suf[j]? := by
  have hlen : (frame (frame x ++ u)).length = 4 * x.length + 2 * u.length + 3 := by
    rw [length_frame, List.length_append, length_frame]; ring
  rw [List.getElem?_append_right (by omega), hlen,
    show 4 * x.length + 2 * u.length + 3 + j - (4 * x.length + 2 * u.length + 3) = j by omega]

end QueryMachineHelpers

/-! ### 3. Generic `FL` Slice-Query-List Generator (`sliceQueryList`) -/

section SliceQueryGen

/-- Context passed to query-list metadata/offset/length functions: `((xLen, uCap), τLen)`. -/
abbrev QueryCtx : Type := (ℕ × List Bool) × ℕ

/-- Encoding of `QueryCtx`. -/
abbrev encQueryCtx : QueryCtx ↪ List Bool :=
  encPair (encPair encNat encBits) encNat

theorem encQueryCtx_apply (x : QueryCtx) :
    encQueryCtx x = encPair (encPair encNat encBits) encNat x := rfl

/-- Generic query list emitted from `((x, u), τ)` with `u` capped at `cU * (Nat.size x.length + 1)`
bits: for `idx = 0 .. numQ ctx - 1`, emits
`encPair (encPair encBits encBits) encBits ((x, qMeta (ctx, idx)), (τ.drop off).take len)`. -/
@[expose] def sliceQueryList (cU : ℕ) (numQ : QueryCtx → ℕ)
    (qMeta : QueryCtx × ℕ → List Bool) (qOff qLen : QueryCtx × ℕ → ℕ)
    (p : (List Bool × List Bool) × List Bool) : List (List Bool) :=
  let x := p.1.1
  let u := p.1.2
  let τ := p.2
  let ctx : QueryCtx := ((x.length, u.take (cU * (Nat.size x.length + 1))), τ.length)
  (List.range (numQ ctx)).map fun idx =>
    encPair (encPair encBits encBits) encBits
      ((x, qMeta (ctx, idx)), (τ.drop (qOff (ctx, idx))).take (qLen (ctx, idx)))

theorem sliceQueryList_eq (cU : ℕ) (numQ : QueryCtx → ℕ)
    (qMeta : QueryCtx × ℕ → List Bool) (qOff qLen : QueryCtx × ℕ → ℕ)
    (p : (List Bool × List Bool) × List Bool) :
    sliceQueryList cU numQ qMeta qOff qLen p =
      (let x := p.1.1
      let u := p.1.2
      let τ := p.2
      let ctx : QueryCtx := ((x.length, u.take (cU * (Nat.size x.length + 1))), τ.length)
      (List.range (numQ ctx)).map fun idx =>
        encPair (encPair encBits encBits) encBits
          ((x, qMeta (ctx, idx)), (τ.drop (qOff (ctx, idx))).take (qLen (ctx, idx)))) := rfl

/-- Internal state of the `QueryMachine` realizing `sliceQueryList`.
Phases:
* `0`: scan `x` (4 bits per `x`-bit) to compute `xLen`;
* `1`: scan `u` tag bit at `pos`;
* `2`: read `u` data bit at `pos + 1` (append to `uCap` if `< cU * (Nat.size xLen + 1)`);
* `3`: scan `τ` starting at `τOff` to measure `τLen`;
* `4`: emit `x` bits (`k = 0 .. xLen - 1`) for query `idx` (at `k = xLen`, emit separator +
       `frameBody (frame (qMeta (ctx, idx)))` and switch to phase `5`);
* `5`: emit slice `s` bits (`sub = 0 .. curRem - 1`) at `τOff + curOff + sub` (at `sub = curRem`,
       emit `[false]`, advance `idx := idx + 1`, and loop to phase `4` or halt in phase `6`);
* `6`: halted. -/
private structure SQState where
  ph : ℕ
  xLen : ℕ
  uCap : List Bool
  τLen : ℕ
  τOff : ℕ
  idx : ℕ
  pos : ℕ
  curOff : ℕ
  curRem : ℕ

private enc_structure encSQState : SQState where
  ph : encNat, xLen : encNat, uCap : encBits, τLen : encNat, τOff : encNat,
  idx : encNat, pos : encNat, curOff : encNat, curRem : encNat

private def sqCtx (s : SQState) : QueryCtx := ((s.xLen, s.uCap), s.τLen)

private def sqMachine (cU : ℕ) (numQ : QueryCtx → ℕ)
    (qMeta : QueryCtx × ℕ → List Bool) (qOff qLen : QueryCtx × ℕ → ℕ) :
    QueryMachine SQState where
  init := ⟨0, 0, [], 0, 0, 0, 0, 0, 0⟩
  query s :=
    if s.ph = 0 then s.pos + 1
    else if s.ph = 1 then s.pos
    else if s.ph = 2 then s.pos + 1
    else if s.ph = 3 then s.τOff + s.τLen
    else if s.ph = 4 then 4 * s.pos + 3
    else if s.ph = 5 then s.τOff + s.curOff + s.pos
    else 0
  halted s := decide (s.ph = 6)
  finish _ := []
  emit p :=
    let s := p.1
    let ob := p.2
    if s.ph = 4 then
      if s.pos < s.xLen then
        [true, true, true, true, true, true, true, ob.getD false]
      else
        [true, true, true, false] ++ frameBody (frame (qMeta (sqCtx s, s.idx)))
    else if s.ph = 5 then
      if s.pos < s.curRem then [true, ob.getD false] else [false]
    else []
  next p :=
    let s := p.1
    let ob := p.2
    if s.ph = 0 then
      if ob = some true then { s with xLen := s.xLen + 1, pos := s.pos + 4 }
      else { s with ph := 1, pos := s.pos + 2 }
    else if s.ph = 1 then
      if ob = some true then { s with ph := 2 }
      else { s with ph := 3, τOff := s.pos + 1, τLen := 0, pos := 0 }
    else if s.ph = 2 then
      let cap := cU * (Nat.size s.xLen + 1)
      let u' := if s.uCap.length < cap then s.uCap ++ [ob.getD false] else s.uCap
      { s with ph := 1, uCap := u', pos := s.pos + 2 }
    else if s.ph = 3 then
      if ob.isSome then { s with τLen := s.τLen + 1 }
      else
        let ctx := sqCtx s
        if 0 < numQ ctx then
          let o := min (qOff (ctx, 0)) s.τLen
          let r := min (qLen (ctx, 0)) (s.τLen - o)
          { s with ph := 4, idx := 0, pos := 0, curOff := o, curRem := r }
        else { s with ph := 6 }
    else if s.ph = 4 then
      if s.pos < s.xLen then { s with pos := s.pos + 1 }
      else { s with ph := 5, pos := 0 }
    else if s.ph = 5 then
      if s.pos < s.curRem then { s with pos := s.pos + 1 }
      else
        let ctx := sqCtx s
        if s.idx + 1 < numQ ctx then
          let o := min (qOff (ctx, s.idx + 1)) s.τLen
          let r := min (qLen (ctx, s.idx + 1)) (s.τLen - o)
          { s with ph := 4, idx := s.idx + 1, pos := 0, curOff := o, curRem := r }
        else { s with ph := 6 }
    else s

private theorem encSQState_length_le (s : SQState) :
    (encSQState s).length ≤
      512 * ((encNat s.ph).length + (encNat s.xLen).length + s.uCap.length +
        (encNat s.τLen).length + (encNat s.τOff).length + (encNat s.idx).length +
        (encNat s.pos).length + (encNat s.curOff).length + (encNat s.curRem).length + 1) := by
  change (encPair encNat (encPair encNat (encPair encBits (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat (encPair encNat encNat)))))))
    (s.ph, s.xLen, s.uCap, s.τLen, s.τOff, s.idx, s.pos, s.curOff, s.curRem)).length ≤ _
  simp only [length_encPair, encBits_apply]
  omega

private theorem sq_hquery {cU : ℕ} {numQ : QueryCtx → ℕ}
    {qMeta : QueryCtx × ℕ → List Bool} {qOff qLen : QueryCtx × ℕ → ℕ} :
    ComputableInSpace (sqMachine cU numQ qMeta qOff qLen).query encSQState encNat
      (fun s => (encSQState s).length) := by
  have hs := budget_id (enc := encSQState) (.refl _)
  have hph := encSQState_ph_budget hs
  have hpos := encSQState_pos_budget hs
  have htoff := encSQState_τOff_budget hs
  have htlen := encSQState_τLen_budget hs
  have hcoff := encSQState_curOff_budget hs
  refine (budget_ite (budget_natEq hph (budget_const 0)) (budget_natSucc hpos)
    (budget_ite (budget_natEq hph (budget_const 1)) hpos
    (budget_ite (budget_natEq hph (budget_const 2)) (budget_natSucc hpos)
    (budget_ite (budget_natEq hph (budget_const 3)) (budget_natAdd htoff htlen)
    (budget_ite (budget_natEq hph (budget_const 4))
      (budget_natAdd (budget_natMul (budget_const 4) hpos) (budget_const 3))
    (budget_ite (budget_natEq hph (budget_const 5))
      (budget_natAdd (budget_natAdd htoff hcoff) hpos)
      (budget_const 0))))))).of_enc_eq fun s => by
    simp [sqMachine]

private theorem sq_hnext {cU : ℕ} {numQ : QueryCtx → ℕ}
    {qMeta : QueryCtx × ℕ → List Bool} {qOff qLen : QueryCtx × ℕ → ℕ}
    (hnumQ : ComputableInSpace numQ encQueryCtx encNat fun c => (encQueryCtx c).length)
    (hqOff : ComputableInSpace qOff (encPair encQueryCtx encNat) encNat
      fun p => (encPair encQueryCtx encNat p).length)
    (hqLen : ComputableInSpace qLen (encPair encQueryCtx encNat) encNat
      fun p => (encPair encQueryCtx encNat p).length) :
    ComputableInSpace (sqMachine cU numQ qMeta qOff qLen).next
      (QueryMachine.encStateRead encSQState) encSQState
      (fun p => (QueryMachine.encStateRead encSQState p).length) := by
  let encR := QueryMachine.encStateRead encSQState
  have hs := fst encSQState (encOption encBool)
  have hob := snd encSQState (encOption encBool)
  have hph := encSQState_ph_budget hs
  have hx := encSQState_xLen_budget hs
  have hu := encSQState_uCap_budget hs
  have htlen := encSQState_τLen_budget hs
  have htoff := encSQState_τOff_budget hs
  have hidx := encSQState_idx_budget hs
  have hpos := encSQState_pos_budget hs
  have hcoff := encSQState_curOff_budget hs
  have hcrem := encSQState_curRem_budget hs
  have hctx : ComputableInSpace (fun p : SQState × Option Bool => sqCtx p.1) encR encQueryCtx
      (fun p => (encR p).length) :=
    budget_prod (budget_prod hx hu) htlen
  have hnum := budget_comp_linear hnumQ hctx
  have hob_some : ComputableInSpace (fun p : SQState × Option Bool => p.2.isSome) encR encBool
      (fun p => (encR p).length) := budget_optionIsSome hob
  have hob_val : ComputableInSpace (fun p : SQState × Option Bool => p.2.getD false) encR encBool
      (fun p => (encR p).length) := budget_optionGetD false hob
  have hob_true : ComputableInSpace (fun p : SQState × Option Bool => decide (p.2 = some true))
      encR encBool (fun p => (encR p).length) :=
    (budget_boolAnd hob_some hob_val).of_enc_eq fun p => by
      rcases p.2 with _ | (_ | _) <;> rfl
  have hb0 := budget_ite hob_true
    (encSQState_mk_budget hph (budget_natSucc hx) hu htlen htoff hidx
      (budget_natAdd hpos (budget_const 4)) hcoff hcrem)
    (encSQState_mk_budget (budget_const 1) hx hu htlen htoff hidx
      (budget_natAdd hpos (budget_const 2)) hcoff hcrem)
  have hb1 := budget_ite hob_true
    (encSQState_mk_budget (budget_const 2) hx hu htlen htoff hidx hpos hcoff hcrem)
    (encSQState_mk_budget (budget_const 3) hx hu (budget_const 0) (budget_natSucc hpos) hidx
      (budget_const 0) hcoff hcrem)
  have hcap := budget_natMul (budget_const cU) (budget_natSucc (budget_natSize hx))
  have hu' := budget_ite (budget_natLt (budget_bitsLength hu) hcap)
    (budget_bitsSnoc hu hob_val) hu
  have hb2 := encSQState_mk_budget (budget_const 1) hx hu' htlen htoff hidx
    (budget_natAdd hpos (budget_const 2)) hcoff hcrem
  have ho0 := budget_natMin (budget_comp_linear hqOff (budget_prod hctx (budget_const 0))) htlen
  have hr0 := budget_natMin (budget_comp_linear hqLen (budget_prod hctx (budget_const 0)))
    (budget_natSub htlen ho0)
  have hb3 := budget_ite hob_some
    (encSQState_mk_budget hph hx hu (budget_natSucc htlen) htoff hidx hpos hcoff hcrem)
    (budget_ite (budget_natLt (budget_const 0) hnum)
      (encSQState_mk_budget (budget_const 4) hx hu htlen htoff (budget_const 0)
        (budget_const 0) ho0 hr0)
      (encSQState_mk_budget (budget_const 6) hx hu htlen htoff hidx hpos hcoff hcrem))
  have hb4 := budget_ite (budget_natLt hpos hx)
    (encSQState_mk_budget hph hx hu htlen htoff hidx (budget_natSucc hpos) hcoff hcrem)
    (encSQState_mk_budget (budget_const 5) hx hu htlen htoff hidx (budget_const 0) hcoff hcrem)
  have hidx1 := budget_natSucc hidx
  have ho1 := budget_natMin (budget_comp_linear hqOff (budget_prod hctx hidx1)) htlen
  have hr1 := budget_natMin (budget_comp_linear hqLen (budget_prod hctx hidx1))
    (budget_natSub htlen ho1)
  have hb5 := budget_ite (budget_natLt hpos hcrem)
    (encSQState_mk_budget hph hx hu htlen htoff hidx (budget_natSucc hpos) hcoff hcrem)
    (budget_ite (budget_natLt hidx1 hnum)
      (encSQState_mk_budget (budget_const 4) hx hu htlen htoff hidx1 (budget_const 0) ho1 hr1)
      (encSQState_mk_budget (budget_const 6) hx hu htlen htoff hidx hpos hcoff hcrem))
  refine (budget_ite (budget_natEq hph (budget_const 0)) hb0
    (budget_ite (budget_natEq hph (budget_const 1)) hb1
    (budget_ite (budget_natEq hph (budget_const 2)) hb2
    (budget_ite (budget_natEq hph (budget_const 3)) hb3
    (budget_ite (budget_natEq hph (budget_const 4)) hb4
    (budget_ite (budget_natEq hph (budget_const 5)) hb5 hs)))))).of_enc_eq fun p => by
    refine congrArg encSQState ?_
    rcases p with ⟨s, ob⟩
    simp only [sqMachine, sqCtx, decide_eq_true_eq]
    by_cases h0 : s.ph = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : s.ph = 1
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s.ph = 2
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : s.ph = 3
          · simp only [h3, ↓reduceIte]
            by_cases ho : ob.isSome = true <;> by_cases hn : 0 < numQ ((s.xLen, s.uCap), s.τLen) <;>
              simp [ho, hn]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : s.ph = 4
            · simp only [h4, ↓reduceIte]
            · simp only [h4, ↓reduceIte]
              by_cases h5 : s.ph = 5
              · simp only [h5, ↓reduceIte]
                by_cases hp : s.pos < s.curRem <;>
                  by_cases hn : s.idx + 1 < numQ ((s.xLen, s.uCap), s.τLen) <;>
                  simp [hp, hn]
              · simp only [h5, ↓reduceIte]

private theorem sq_hemit {cU : ℕ} {numQ : QueryCtx → ℕ}
    {qMeta : QueryCtx × ℕ → List Bool} {qOff qLen : QueryCtx × ℕ → ℕ}
    (hqMeta : ComputableInSpace qMeta (encPair encQueryCtx encNat) encBits
      fun p => (encPair encQueryCtx encNat p).length) :
    ComputableInSpace (sqMachine cU numQ qMeta qOff qLen).emit
      (QueryMachine.encStateRead encSQState) encBits
      (fun p => (QueryMachine.encStateRead encSQState p).length) := by
  let encR := QueryMachine.encStateRead encSQState
  have hs := fst encSQState (encOption encBool)
  have hob := snd encSQState (encOption encBool)
  have hph := encSQState_ph_budget hs
  have hx := encSQState_xLen_budget hs
  have hu := encSQState_uCap_budget hs
  have htlen := encSQState_τLen_budget hs
  have hidx := encSQState_idx_budget hs
  have hpos := encSQState_pos_budget hs
  have hcrem := encSQState_curRem_budget hs
  have hctx : ComputableInSpace (fun p : SQState × Option Bool => sqCtx p.1) encR encQueryCtx
      (fun p => (encR p).length) :=
    budget_prod (budget_prod hx hu) htlen
  have hob_val := budget_optionGetD false hob
  have hmeta := budget_comp_linear hqMeta (budget_prod hctx hidx)
  have he4 := budget_ite (budget_natLt hpos hx)
    (budget_bitsSnoc (budget_const [true, true, true, true, true, true, true]) hob_val)
    (budget_bitsAppend (budget_const [true, true, true, false])
      (budget_frameBody (budget_frame hmeta)))
  have he5 := budget_ite (budget_natLt hpos hcrem)
    (budget_bitsSnoc (budget_const [true]) hob_val)
    (budget_const [false])
  refine (budget_ite (budget_natEq hph (budget_const 4)) he4
    (budget_ite (budget_natEq hph (budget_const 5)) he5 (budget_const []))).of_enc_eq fun p => by
    simp [sqMachine, sqCtx]

private theorem sq_hhalted {cU : ℕ} {numQ : QueryCtx → ℕ}
    {qMeta : QueryCtx × ℕ → List Bool} {qOff qLen : QueryCtx × ℕ → ℕ} :
    ComputableInSpace (sqMachine cU numQ qMeta qOff qLen).halted encSQState encBool
      (fun s => (encSQState s).length) := by
  have hs := budget_id (enc := encSQState) (.refl _)
  exact (budget_natEq (encSQState_ph_budget hs) (budget_const 6)).of_enc_eq fun _ => rfl

private theorem sq_hfinish {cU : ℕ} {numQ : QueryCtx → ℕ}
    {qMeta : QueryCtx × ℕ → List Bool} {qOff qLen : QueryCtx × ℕ → ℕ} :
    ComputableInSpace (sqMachine cU numQ qMeta qOff qLen).finish encSQState encBits
      (fun s => (encSQState s).length) :=
  budget_const []

private theorem sq_run_one_q (cU : ℕ) {numQ : QueryCtx → ℕ}
    {qMeta : QueryCtx × ℕ → List Bool} {qOff qLen : QueryCtx × ℕ → ℕ}
    (x u τ : List Bool) (PBound : SQState → Prop)
    (hst_bd : ∀ s : SQState,
      s.ph ≤ 6 → s.xLen ≤ (encPair (encPair encBits encBits) encBits ((x, u), τ)).length →
      s.uCap.length ≤ cU * (Nat.size x.length + 1) →
      s.τLen ≤ (encPair (encPair encBits encBits) encBits ((x, u), τ)).length →
      s.τOff ≤ (encPair (encPair encBits encBits) encBits ((x, u), τ)).length →
      s.idx ≤ numQ ((x.length, u.take (cU * (Nat.size x.length + 1))), τ.length) →
      s.pos ≤ (encPair (encPair encBits encBits) encBits ((x, u), τ)).length →
      s.curOff ≤ (encPair (encPair encBits encBits) encBits ((x, u), τ)).length →
      s.curRem ≤ (encPair (encPair encBits encBits) encBits ((x, u), τ)).length → PBound s)
    (idx : ℕ)
    (hidx : idx < numQ ((x.length, u.take (cU * (Nat.size x.length + 1))), τ.length)) :
    let M := sqMachine cU numQ qMeta qOff qLen
    let w := encPair (encPair encBits encBits) encBits ((x, u), τ)
    let cap := cU * (Nat.size x.length + 1)
    let uCap := u.take cap
    let ctx : QueryCtx := ((x.length, uCap), τ.length)
    let τOff := 4 * x.length + 2 * u.length + 3
    let o := min (qOff (ctx, idx)) τ.length
    let r := min (qLen (ctx, idx)) (τ.length - o)
    let mkStart : ℕ → SQState := fun j =>
      let oj := min (qOff (ctx, j)) τ.length
      let rj := min (qLen (ctx, j)) (τ.length - oj)
      ⟨4, x.length, uCap, τ.length, τOff, j, 0, oj, rj⟩
    let qItem : ℕ → List Bool := fun j =>
      encPair (encPair encBits encBits) encBits
        ((x, qMeta (ctx, j)), (τ.drop (qOff (ctx, j))).take (qLen (ctx, j)))
    let tq := (x.length + 1) + (r + 1)
    M.runFrom w (mkStart idx) tq =
      (if idx + 1 < numQ ctx then mkStart (idx + 1)
       else ⟨6, x.length, uCap, τ.length, τOff, idx, r, o, r⟩) ∧
    (∀ i < tq, M.halted (M.runFrom w (mkStart idx) i) = false) ∧
    qmEmitSlice M w (mkStart idx) tq = frame (qItem idx) ∧
    (∀ i ≤ tq, PBound (M.runFrom w (mkStart idx) i)) := by
  intro M w cap uCap ctx τOff o r mkStart qItem tq
  have hw_eq : w = frame (frame x ++ u) ++ τ := rfl
  have hw_len : w.length = 4 * x.length + 2 * u.length + 3 + τ.length := by
    rw [hw_eq, List.length_append, length_frame, List.length_append, length_frame]; ring
  have h4 : ∀ k (hk : k ≤ x.length),
      M.runFrom w (mkStart idx) k = ⟨4, x.length, uCap, τ.length, τOff, idx, k, o, r⟩ ∧
      qmEmitSlice M w (mkStart idx) k =
        (x.take k).flatMap fun b => [true, true, true, true, true, true, true, b] := by
    intro k hk
    induction k with
    | zero => simp [mkStart, o, r, qmEmitSlice_zero]
    | succ k ih =>
      obtain ⟨hs_k, he_k⟩ := ih (by omega)
      have hq : w[4 * k + 3]? = some (x[k]'(by omega)) := by
        rw [hw_eq]; exact doubleFrame_append_x_bit x u τ (by omega)
      constructor
      · rw [QueryMachine.runFrom_succ, hs_k]
        unfold QueryMachine.step QueryMachine.read
        simp [M, sqMachine, show k < x.length by omega]
      · rw [qmEmitSlice_succ, he_k, hs_k]
        unfold QueryMachine.read
        simp only [M, sqMachine, hq, show k < x.length by omega, ↓reduceIte,
          Option.getD_some, Nat.reduceEqDiff, decide_false, Bool.false_eq_true]
        rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append,
          List.flatMap_singleton]
  let s5 : SQState := ⟨5, x.length, uCap, τ.length, τOff, idx, 0, o, r⟩
  have h4_end : M.runFrom w (mkStart idx) (x.length + 1) = s5 := by
    rw [QueryMachine.runFrom_succ, (h4 x.length le_rfl).1]
    unfold QueryMachine.step QueryMachine.read
    simp [M, sqMachine, s5]
  have h4_emit : qmEmitSlice M w (mkStart idx) (x.length + 1) =
      (x.flatMap fun b => [true, true, true, true, true, true, true, b]) ++
        [true, true, true, false] ++ frameBody (frame (qMeta (ctx, idx))) := by
    rw [qmEmitSlice_succ, (h4 x.length le_rfl).1, (h4 x.length le_rfl).2, List.take_length]
    simp [M, sqMachine, sqCtx, ctx, List.append_assoc]
  set sSlice := (τ.drop (qOff (ctx, idx))).take (qLen (ctx, idx))
  have hsSlice_eq : sSlice = (τ.drop o).take r := by
    by_cases hle : qOff (ctx, idx) ≤ τ.length
    · have ho : o = qOff (ctx, idx) := Nat.min_eq_left hle
      dsimp only [sSlice, r]; rw [ho]
      by_cases hrl : qLen (ctx, idx) ≤ τ.length - qOff (ctx, idx)
      · rw [Nat.min_eq_left hrl]
      · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp; omega),
          List.take_of_length_le (by simp)]
    · have ho : o = τ.length := Nat.min_eq_right (by omega)
      have hr : r = 0 := by simp [r, ho]
      simp only [sSlice, ho, hr, List.take_zero]
      rw [List.drop_of_length_le (by omega)]; simp
  have hsSlice_len : sSlice.length = r := by
    rw [hsSlice_eq, List.length_take, List.length_drop]; omega
  have h5 : ∀ j (hj : j ≤ r),
      M.runFrom w s5 j = ⟨5, x.length, uCap, τ.length, τOff, idx, j, o, r⟩ ∧
      qmEmitSlice M w s5 j = frameBody (sSlice.take j) := by
    intro j hj
    induction j with
    | zero => simp [s5, qmEmitSlice_zero, frameBody_nil]
    | succ j ih =>
      obtain ⟨hs_j, he_j⟩ := ih (by omega)
      have hq : w[τOff + o + j]? = some (sSlice[j]'(by omega)) := by
        rw [hw_eq, show τOff + o + j = τOff + (o + j) by omega, doubleFrame_append_suf,
          List.getElem?_eq_getElem (by omega)]
        congr 1
        simp only [hsSlice_eq, List.getElem_take, List.getElem_drop]
      constructor
      · rw [QueryMachine.runFrom_succ, hs_j]
        unfold QueryMachine.step QueryMachine.read
        simp [M, sqMachine, show j < r by omega]
      · rw [qmEmitSlice_succ, he_j, hs_j]
        unfold QueryMachine.read
        simp only [M, sqMachine, hq, show j < r by omega, ↓reduceIte, Option.getD_some,
          Nat.reduceEqDiff, decide_false, Bool.false_eq_true]
        rw [List.take_succ_eq_append_getElem (by omega), frameBody_append]
        rfl
  have h5_end : M.runFrom w s5 (r + 1) =
      if idx + 1 < numQ ctx then mkStart (idx + 1)
      else ⟨6, x.length, uCap, τ.length, τOff, idx, r, o, r⟩ := by
    rw [QueryMachine.runFrom_succ, (h5 r le_rfl).1]
    unfold QueryMachine.step QueryMachine.read
    simp only [M, sqMachine, sqCtx, Nat.reduceEqDiff, ↓reduceIte, Nat.lt_irrefl,
      decide_false, Bool.false_eq_true]
    change (if idx + 1 < numQ ctx then mkStart (idx + 1)
      else ⟨6, x.length, uCap, τ.length, τOff, idx, r, o, r⟩) = _
    rfl
  have h5_emit : qmEmitSlice M w s5 (r + 1) = frameBody sSlice ++ [false] := by
    rw [qmEmitSlice_succ, (h5 r le_rfl).1, (h5 r le_rfl).2,
      show sSlice.take r = sSlice from by rw [← hsSlice_len, List.take_length]]
    simp [M, sqMachine]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [QueryMachine.runFrom_add, h4_end, h5_end]
  · refine qmPre_add M w (mkStart idx) (fun i hi => ?_) ?_
    · rw [(h4 i (by omega)).1]; rfl
    · rw [h4_end]; intro j hj; rw [(h5 j (by omega)).1]; rfl
  · rw [qmEmitSlice_add, h4_emit, h4_end, h5_emit, frame_triple_eq]
    simp only [sSlice, List.append_assoc]
  · refine qmBound_add M w (mkStart idx) PBound (fun i hi => ?_) ?_
    · by_cases hlt : i ≤ x.length
      · rw [(h4 i hlt).1]
        apply hst_bd <;> dsimp only [uCap, τOff, o, r] <;>
          first | exact List.length_take_le cap u | (change _ ≤ w.length; omega) | omega
      · have heq : i = x.length + 1 := by omega
        subst heq; rw [h4_end]
        apply hst_bd <;> dsimp only [s5, uCap, τOff, o, r] <;>
          first | exact List.length_take_le cap u | (change _ ≤ w.length; omega) | omega
    · rw [h4_end]; intro j hj
      by_cases hlt : j ≤ r
      · rw [(h5 j hlt).1]
        apply hst_bd <;> dsimp only [uCap, τOff, o, r] <;>
          first | exact List.length_take_le cap u | (change _ ≤ w.length; omega) | omega
      · have heq : j = r + 1 := by omega
        subst heq; rw [h5_end]
        split_ifs
        · apply hst_bd <;> dsimp only [mkStart, uCap, τOff] <;>
            first | exact List.length_take_le cap u | (change _ ≤ w.length; omega) | omega
        · apply hst_bd <;> dsimp only [uCap, τOff, o, r] <;>
            first | exact List.length_take_le cap u | (change _ ≤ w.length; omega) | omega

/-- **Generic `FL` slice-query-list theorem**: if `numQ`, `qMeta`, `qOff`, `qLen` are computable in
space linear in `encQueryCtx` (and `idx`), then `sliceQueryList cU numQ qMeta qOff qLen` lies in
`ComputableInLogSpace`. -/
theorem computableInLogSpace_sliceQueryList (cU : ℕ) {numQ : QueryCtx → ℕ}
    {qMeta : QueryCtx × ℕ → List Bool} {qOff qLen : QueryCtx × ℕ → ℕ}
    (hnumQ : ComputableInSpace numQ encQueryCtx encNat fun c => (encQueryCtx c).length)
    (hqMeta : ComputableInSpace qMeta (encPair encQueryCtx encNat) encBits
      fun p => (encPair encQueryCtx encNat p).length)
    (hqOff : ComputableInSpace qOff (encPair encQueryCtx encNat) encNat
      fun p => (encPair encQueryCtx encNat p).length)
    (hqLen : ComputableInSpace qLen (encPair encQueryCtx encNat) encNat
      fun p => (encPair encQueryCtx encNat p).length) :
    ComputableInLogSpace (sliceQueryList cU numQ qMeta qOff qLen)
      (encPair (encPair encBits encBits) encBits) (encList encBits) := by
  let M := sqMachine cU numQ qMeta qOff qLen
  have hQ := sq_hquery (cU := cU) (numQ := numQ) (qMeta := qMeta) (qOff := qOff) (qLen := qLen)
  have hN := sq_hnext (cU := cU) (qMeta := qMeta) hnumQ hqOff hqLen
  have hE := sq_hemit (cU := cU) (numQ := numQ) (qOff := qOff) (qLen := qLen) hqMeta
  have hH := sq_hhalted (cU := cU) (numQ := numQ) (qMeta := qMeta) (qOff := qOff) (qLen := qLen)
  have hF := sq_hfinish (cU := cU) (numQ := numQ) (qMeta := qMeta) (qOff := qOff) (qLen := qLen)
  obtain ⟨cN, hcN⟩ := hnumQ.length_le
  -- Bound on every state encoding along the trace of `a = ((x, u), τ)`
  have htrace : ∀ a : (List Bool × List Bool) × List Bool,
      let w := encPair (encPair encBits encBits) encBits a
      let x := a.1.1
      let u := a.1.2
      let τ := a.2
      let ctx : QueryCtx := ((x.length, u.take (cU * (Nat.size x.length + 1))), τ.length)
      ∃ t : ℕ,
        M.halted (M.run w t) = true ∧
        (∀ i < t, M.halted (M.run w i) = false) ∧
        encList encBits (sliceQueryList cU numQ qMeta qOff qLen a) = M.output w t ∧
        (∀ i ≤ t, (encSQState (M.run w i)).length ≤
          512 * ((cN + 1) * (4 * cU + 16) + 16) * (Nat.log2 w.length + 1)) := by
    rintro ⟨⟨x, u⟩, τ⟩
    set w := encPair (encPair encBits encBits) encBits ((x, u), τ)
    have hw_eq : w = frame (frame x ++ u) ++ τ := rfl
    have hw_len : w.length = 4 * x.length + 2 * u.length + 3 + τ.length := by
      rw [hw_eq, List.length_append, length_frame, List.length_append, length_frame]; ring
    let cap := cU * (Nat.size x.length + 1)
    let uCap := u.take cap
    let ctx : QueryCtx := ((x.length, uCap), τ.length)
    let τOff := 4 * x.length + 2 * u.length + 3
    set L := Nat.log2 w.length + 1
    have hL_eq : L = Nat.log2 w.length + 1 := rfl
    have hL_pos : 1 ≤ L := by omega
    have hx_le : x.length ≤ w.length := by omega
    have hszx : Nat.size x.length ≤ L := size_le_log2_succ hx_le
    have hcap_le : cap ≤ cU * (L + 1) := Nat.mul_le_mul_left cU (by omega)
    have hcap_L : cap ≤ 2 * cU * L := by nlinarith only [hcap_le, hL_pos]
    have hctx_len : (encQueryCtx ctx).length ≤ (4 * cU + 8) * L := by
      change (encPair (encPair encNat encBits) encNat ((x.length, uCap), τ.length)).length ≤ _
      simp only [length_encPair, encBits_apply]
      have h1 := oc_length_encNat_le_log2_succ hx_le
      have h2 : uCap.length ≤ cap := List.length_take_le cap u
      have h3 := oc_length_encNat_le_log2_succ (show τ.length ≤ w.length by omega)
      nlinarith only [h1, h2, h3, hcap_L, hL_pos, hL_eq]
    have hnum_len : (encNat (numQ ctx)).length ≤ cN * ((4 * cU + 9) * L) := by
      have hcN' : (encNat (numQ ctx)).length ≤ cN * ((encQueryCtx ctx).length + 1) := hcN ctx
      have h1 : (encQueryCtx ctx).length + 1 ≤ (4 * cU + 9) * L := by
        nlinarith only [hctx_len, hL_pos]
      exact hcN'.trans (Nat.mul_le_mul_left cN h1)
    let PBound : SQState → Prop := fun s =>
      (encSQState s).length ≤ 512 * ((cN + 1) * (4 * cU + 16) + 16) * L
    have hst_bd : ∀ (s : SQState),
        s.ph ≤ 6 → s.xLen ≤ w.length → s.uCap.length ≤ cap → s.τLen ≤ w.length →
        s.τOff ≤ w.length → s.idx ≤ numQ ctx → s.pos ≤ w.length →
        s.curOff ≤ w.length → s.curRem ≤ w.length → PBound s := by
      intro s hph hx' hu' htl hto hidx hpos hco hcr
      have hbd := encSQState_length_le s
      have hp0 : (encNat s.ph).length ≤ 3 := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr (by omega)
      have hp1 := oc_length_encNat_le_log2_succ hx'
      have hp2 := oc_length_encNat_le_log2_succ htl
      have hp3 := oc_length_encNat_le_log2_succ hto
      have hp4 : (encNat s.idx).length ≤ (encNat (numQ ctx)).length :=
        length_encNat_mono hidx
      have hp5 := oc_length_encNat_le_log2_succ hpos
      have hp6 := oc_length_encNat_le_log2_succ hco
      have hp7 := oc_length_encNat_le_log2_succ hcr
      nlinarith only [hbd, hp0, hp1, hu', hcap_L, hp2, hp3, hp4, hnum_len, hp5, hp6, hp7,
        hL_pos, hL_eq]
    -- Phase 0: scan `x`
    have hph0 : ∀ k (hk : k ≤ x.length),
        M.runFrom w M.init k = ⟨0, k, [], 0, 0, 0, 4 * k, 0, 0⟩ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [QueryMachine.runFrom_succ, ih (by omega)]
        unfold QueryMachine.step QueryMachine.read
        have hq : w[4 * k + 1]? = some true := by
          rw [hw_eq]; exact doubleFrame_append_x_tag x u τ (by omega)
        simp [M, sqMachine, hq]; omega
    have hph0_end : M.runFrom w M.init (x.length + 1) =
        ⟨1, x.length, [], 0, 0, 0, 4 * x.length + 2, 0, 0⟩ := by
      rw [QueryMachine.runFrom_succ, hph0 x.length le_rfl]
      unfold QueryMachine.step QueryMachine.read
      have hq : w[4 * x.length + 1]? = some false := by
        rw [hw_eq]; exact doubleFrame_append_x_end x u τ
      simp [M, sqMachine, hq]
    set s1 : SQState := ⟨1, x.length, [], 0, 0, 0, 4 * x.length + 2, 0, 0⟩
    have hph0_pre : ∀ i < x.length + 1, M.halted (M.runFrom w M.init i) = false := by
      intro i hi; rw [hph0 i (by omega)]; rfl
    have hph0_emit : qmEmitSlice M w M.init (x.length + 1) = [] :=
      qmEmitSlice_eq_nil_of_emit_nil M w M.init (x.length + 1) fun i hi => by
        rw [hph0 i (by omega)]; rfl
    have hph0_sz : ∀ i ≤ x.length + 1, PBound (M.runFrom w M.init i) := by
      intro i hi
      by_cases hlt : i ≤ x.length
      · rw [hph0 i hlt]; apply hst_bd <;> dsimp only <;> first | simp | omega
      · have heq : i = x.length + 1 := by omega
        subst heq; rw [hph0_end]; apply hst_bd <;> dsimp only [s1] <;> first | simp | omega
    -- Phase 1 & 2: scan `u`
    have hph12 : ∀ j (hj : j ≤ u.length),
        M.runFrom w s1 (2 * j) =
          ⟨1, x.length, u.take (min j cap), 0, 0, 0, 4 * x.length + 2 + 2 * j, 0, 0⟩ := by
      intro j hj
      induction j with
      | zero => simp [s1]
      | succ j ih =>
        have hstep1 : M.runFrom w s1 (2 * j + 1) =
            ⟨2, x.length, u.take (min j cap), 0, 0, 0, 4 * x.length + 2 + 2 * j, 0, 0⟩ := by
          rw [QueryMachine.runFrom_succ, ih (by omega)]
          unfold QueryMachine.step QueryMachine.read
          have hq : w[4 * x.length + 2 + 2 * j]? = some true := by
            rw [hw_eq, doubleFrame_append_u_drop, frame_eq_frameBody, List.append_assoc]
            exact frameBody_append_getElem?_even u ([false] ++ τ) (by omega)
          simp [M, sqMachine, hq]
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, QueryMachine.runFrom_succ, hstep1]
        unfold QueryMachine.step QueryMachine.read
        have hq : w[4 * x.length + 2 + 2 * j + 1]? = some (u[j]'(by omega)) := by
          rw [hw_eq, show 4 * x.length + 2 + 2 * j + 1 = 4 * x.length + 2 + (2 * j + 1) by omega,
            doubleFrame_append_u_drop, frame_eq_frameBody, List.append_assoc]
          exact frameBody_append_getElem?_odd u ([false] ++ τ) (by omega)
        simp only [M, sqMachine, hq, Option.getD_some, decide_eq_true_eq, Nat.reduceEqDiff,
          ↓reduceIte]
        refine congrArg₂ (fun a b => SQState.mk 1 x.length a 0 0 0 b 0 0) ?_ (by omega)
        have hlen_t : (u.take (min j cap)).length = min j cap := by
          simp [List.length_take]; omega
        rw [hlen_t]
        by_cases hjc : j < cap
        · have h1 : min j cap < cap := by omega
          have h2 : min j cap = j := by omega
          have h3 : min (j + 1) cap = j + 1 := by omega
          rw [ite_eq_left h1, h2, h3, List.take_succ_eq_append_getElem (by omega)]
        · have h1 : ¬ min j cap < cap := by omega
          have h2 : min j cap = cap := by omega
          have h3 : min (j + 1) cap = cap := by omega
          rw [ite_eq_right h1, h2, h3]
    have hph12_end : M.runFrom w s1 (2 * u.length + 1) =
        ⟨3, x.length, uCap, 0, τOff, 0, 0, 0, 0⟩ := by
      rw [QueryMachine.runFrom_succ, hph12 u.length le_rfl]
      unfold QueryMachine.step QueryMachine.read
      have hq : w[4 * x.length + 2 + 2 * u.length]? = some false := by
        rw [hw_eq, doubleFrame_append_u_drop]; exact frame_append_getElem?_end u τ
      simp only [M, sqMachine, hq, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
        Option.some.injEq, reduceCtorEq]
      refine congrArg₂ (fun a b => SQState.mk 3 x.length a 0 b 0 0 0 0) ?_ (by dsimp [τOff]; omega)
      dsimp only [uCap]
      by_cases huc : u.length ≤ cap
      · rw [Nat.min_eq_left huc, List.take_of_length_le le_rfl,
          List.take_of_length_le huc]
      · rw [Nat.min_eq_right (by omega)]
    set s3 : SQState := ⟨3, x.length, uCap, 0, τOff, 0, 0, 0, 0⟩
    have hph12_odd : ∀ j (hj : j < u.length),
        M.runFrom w s1 (2 * j + 1) =
          ⟨2, x.length, u.take (min j cap), 0, 0, 0, 4 * x.length + 2 + 2 * j, 0, 0⟩ := by
      intro j hj
      rw [QueryMachine.runFrom_succ, hph12 j (by omega)]
      unfold QueryMachine.step QueryMachine.read
      have hq : w[4 * x.length + 2 + 2 * j]? = some true := by
        rw [hw_eq, doubleFrame_append_u_drop, frame_eq_frameBody, List.append_assoc]
        exact frameBody_append_getElem?_even u ([false] ++ τ) hj
      simp [M, sqMachine, hq]
    have hph12_pre : ∀ i < 2 * u.length + 1, M.halted (M.runFrom w s1 i) = false := by
      intro i hi
      by_cases hlt : i < 2 * u.length
      · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
        · rw [hph12 j (by omega)]; rfl
        · rw [hph12_odd j (by omega)]; rfl
      · have heq : i = 2 * u.length := by omega
        subst heq; rw [hph12 u.length le_rfl]; rfl
    have hph12_emit : qmEmitSlice M w s1 (2 * u.length + 1) = [] :=
      qmEmitSlice_eq_nil_of_emit_nil M w s1 (2 * u.length + 1) fun i hi => by
        by_cases hlt : i < 2 * u.length
        · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
          · rw [hph12 j (by omega)]; rfl
          · rw [hph12_odd j (by omega)]; rfl
        · have heq : i = 2 * u.length := by omega
          subst heq; rw [hph12 u.length le_rfl]; rfl
    have hph12_sz : ∀ i ≤ 2 * u.length + 1, PBound (M.runFrom w s1 i) := by
      intro i hi
      by_cases hlt : i < 2 * u.length
      · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
        · rw [hph12 j (by omega)]
          apply hst_bd <;> dsimp only <;> first | simp [List.length_take] | omega
        · rw [hph12_odd j (by omega)]
          apply hst_bd <;> dsimp only <;> first | simp [List.length_take] | omega
      · by_cases heq : i = 2 * u.length
        · subst heq; rw [hph12 u.length le_rfl]
          apply hst_bd <;> dsimp only <;> first | simp [List.length_take] | omega
        · have heq2 : i = 2 * u.length + 1 := by omega
          subst heq2; rw [hph12_end]
          apply hst_bd <;> dsimp only [s3, uCap, τOff] <;>
            first | omega | exact List.length_take_le cap u
    -- Phase 3: scan `τ` length
    have hph3 : ∀ k (hk : k ≤ τ.length),
        M.runFrom w s3 k = ⟨3, x.length, uCap, k, τOff, 0, 0, 0, 0⟩ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [QueryMachine.runFrom_succ, ih (by omega)]
        unfold QueryMachine.step QueryMachine.read
        have hq : w[τOff + k]? = some (τ[k]'(by omega)) := by
          rw [hw_eq, doubleFrame_append_suf, List.getElem?_eq_getElem (by omega)]
        simp [M, sqMachine, hq]
    have hph3_pre : ∀ i < τ.length + 1, M.halted (M.runFrom w s3 i) = false := by
      intro i hi; rw [hph3 i (by omega)]; rfl
    have hph3_emit : qmEmitSlice M w s3 (τ.length + 1) = [] :=
      qmEmitSlice_eq_nil_of_emit_nil M w s3 (τ.length + 1) fun i hi => by
        rw [hph3 i (by omega)]; rfl
    -- Phase 3 exit
    have hq_end : w[τOff + τ.length]? = none := by
      rw [hw_eq, doubleFrame_append_suf, List.getElem?_eq_none le_rfl]
    by_cases hnum0 : numQ ctx = 0
    · have hph3_halt : M.runFrom w s3 (τ.length + 1) =
          ⟨6, x.length, uCap, τ.length, τOff, 0, 0, 0, 0⟩ := by
        rw [QueryMachine.runFrom_succ, hph3 τ.length le_rfl]
        unfold QueryMachine.step QueryMachine.read
        simp [M, sqMachine, hq_end, sqCtx, ctx, hnum0]
      have hph3_sz : ∀ i ≤ τ.length + 1, PBound (M.runFrom w s3 i) := by
        intro i hi
        by_cases hlt : i ≤ τ.length
        · rw [hph3 i hlt]
          apply hst_bd <;> dsimp only [uCap, τOff] <;>
            first | omega | exact List.length_take_le cap u
        · have heq : i = τ.length + 1 := by omega
          subst heq; rw [hph3_halt]
          apply hst_bd <;> dsimp only [uCap, τOff] <;>
            first | omega | exact List.length_take_le cap u
      let t1 := x.length + 1
      let t2 := 2 * u.length + 1
      let t3 := τ.length + 1
      have h02 : M.runFrom w M.init (t1 + t2) = s3 := by
        rw [QueryMachine.runFrom_add M w M.init t1 t2, hph0_end, hph12_end]
      refine ⟨(t1 + t2) + t3, ?_, ?_, ?_, ?_⟩
      · change M.halted (M.runFrom w M.init ((t1 + t2) + t3)) = true
        rw [QueryMachine.runFrom_add M w M.init (t1 + t2) t3, h02, hph3_halt]; rfl
      · refine qmPre_add M w M.init (qmPre_add M w M.init hph0_pre ?_) ?_
        · rw [hph0_end]; exact hph12_pre
        · rw [h02]; exact hph3_pre
      · rw [qmOutput_eq, qmEmitSlice_add M w M.init (t1 + t2) t3,
          qmEmitSlice_add M w M.init t1 t2, hph0_emit, hph0_end, hph12_emit, h02, hph3_emit]
        simp only [M, sqMachine, List.append_nil]
        change (encList encBits) (List.map _ (List.range (numQ ctx))) = []
        rw [hnum0]; rfl
      · refine qmBound_add M w M.init PBound (qmBound_add M w M.init PBound hph0_sz ?_) ?_
        · rw [hph0_end]; exact hph12_sz
        · rw [h02]; exact hph3_sz
    · -- Nonzero queries: emit queries `idx = 0 .. numQ ctx - 1`
      let mkStart (idx : ℕ) : SQState :=
        let o := min (qOff (ctx, idx)) τ.length
        let r := min (qLen (ctx, idx)) (τ.length - o)
        ⟨4, x.length, uCap, τ.length, τOff, idx, 0, o, r⟩
      let qItem (idx : ℕ) : List Bool :=
        encPair (encPair encBits encBits) encBits
          ((x, qMeta (ctx, idx)), (τ.drop (qOff (ctx, idx))).take (qLen (ctx, idx)))
      have hph3_go : M.runFrom w s3 (τ.length + 1) = mkStart 0 := by
        rw [QueryMachine.runFrom_succ, hph3 τ.length le_rfl]
        unfold QueryMachine.step QueryMachine.read
        have hpos : 0 < numQ ctx := Nat.pos_of_ne_zero hnum0
        simp [M, sqMachine, hq_end, sqCtx, ctx, hpos, mkStart]
      have hph3_sz : ∀ i ≤ τ.length + 1, PBound (M.runFrom w s3 i) := by
        intro i hi
        by_cases hlt : i ≤ τ.length
        · rw [hph3 i hlt]
          apply hst_bd <;> dsimp only [uCap, τOff] <;>
            first | omega | exact List.length_take_le cap u
        · have heq : i = τ.length + 1 := by omega
          subst heq; rw [hph3_go]
          apply hst_bd <;> dsimp only [mkStart, uCap, τOff] <;>
            first | omega | exact List.length_take_le cap u
      -- One query emission starting at `mkStart idx` for `idx < numQ ctx`
      have hone_q := sq_run_one_q cU (numQ := numQ) (qMeta := qMeta) (qOff := qOff) (qLen := qLen)
        x u τ PBound hst_bd
      -- Stitch all `numQ ctx` queries together by induction on `k ≤ numQ ctx`
      have hall_q : ∀ k (hk : k ≤ numQ ctx), ∃ tq : ℕ,
          (if k < numQ ctx then M.runFrom w (mkStart 0) tq = mkStart k
           else M.halted (M.runFrom w (mkStart 0) tq) = true) ∧
          (∀ i < tq, M.halted (M.runFrom w (mkStart 0) i) = false) ∧
          qmEmitSlice M w (mkStart 0) tq = encList encBits ((List.range k).map qItem) ∧
          (∀ i ≤ tq, PBound (M.runFrom w (mkStart 0) i)) := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨0, ?_, fun _ hi => by omega, rfl, fun i hi => ?_⟩
          · simp [Nat.pos_of_ne_zero hnum0]
          · have hi0 : i = 0 := by omega
            subst hi0
            rw [QueryMachine.runFrom_zero]
            apply hst_bd <;> dsimp only [mkStart, uCap, τOff] <;>
              first | omega | exact List.length_take_le cap u
        | succ k ih =>
          obtain ⟨tq, hst_k, hpre_k, hemit_k, hsz_k⟩ := ih (by omega)
          have hkt : k < numQ ctx := by omega
          rw [ite_eq_left hkt] at hst_k
          obtain ⟨hend1, hpre1, hemit1, hsz1⟩ := hone_q k hkt
          let dt := (x.length + 1) +
            (min (qLen (ctx, k)) (τ.length - min (qOff (ctx, k)) τ.length) + 1)
          refine ⟨tq + dt, ?_, ?_, ?_, ?_⟩
          · rw [QueryMachine.runFrom_add M w (mkStart 0) tq dt, hst_k, hend1]
            by_cases hk1 : k + 1 < numQ ctx
            · simp [hk1, mkStart, ctx, uCap, cap, τOff]
            · simp [hk1, M, sqMachine, ctx, uCap, cap]
          · exact qmPre_add M w (mkStart 0) hpre_k (by rw [hst_k]; exact hpre1)
          · rw [qmEmitSlice_add M w (mkStart 0) tq dt, hemit_k, hst_k, hemit1, List.range_succ,
              List.map_append, List.map_singleton, encList_append]
            simp [encList_cons, encList_nil, qItem, ctx, uCap, cap]
          · exact qmBound_add M w (mkStart 0) PBound hsz_k (by rw [hst_k]; exact hsz1)
      obtain ⟨tq, hq_halt, hq_pre, hq_emit, hq_sz⟩ := hall_q (numQ ctx) le_rfl
      rw [ite_eq_right (Nat.lt_irrefl _)] at hq_halt
      let t1 := x.length + 1
      let t2 := 2 * u.length + 1
      let t3 := τ.length + 1
      have h02 : M.runFrom w M.init (t1 + t2) = s3 := by
        rw [QueryMachine.runFrom_add M w M.init t1 t2, hph0_end, hph12_end]
      have h03 : M.runFrom w M.init ((t1 + t2) + t3) = mkStart 0 := by
        rw [QueryMachine.runFrom_add M w M.init (t1 + t2) t3, h02, hph3_go]
      refine ⟨((t1 + t2) + t3) + tq, ?_, ?_, ?_, ?_⟩
      · change M.halted (M.runFrom w M.init (((t1 + t2) + t3) + tq)) = true
        rw [QueryMachine.runFrom_add M w M.init ((t1 + t2) + t3) tq, h03]
        exact hq_halt
      · refine qmPre_add M w M.init
          (qmPre_add M w M.init (qmPre_add M w M.init hph0_pre ?_) ?_) ?_
        · rw [hph0_end]; exact hph12_pre
        · rw [h02]; exact hph3_pre
        · rw [h03]; exact hq_pre
      · rw [qmOutput_eq, qmEmitSlice_add M w M.init ((t1 + t2) + t3) tq,
          qmEmitSlice_add M w M.init (t1 + t2) t3, qmEmitSlice_add M w M.init t1 t2,
          hph0_emit, hph0_end, hph12_emit, h02, hph3_emit, h03, hq_emit]
        simp [M, sqMachine, sliceQueryList, ctx, uCap, cap, qItem]
      · refine qmBound_add M w M.init PBound
          (qmBound_add M w M.init PBound (qmBound_add M w M.init PBound hph0_sz ?_) ?_) ?_
        · rw [hph0_end]; exact hph12_sz
        · rw [h02]; exact hph3_sz
        · rw [h03]; exact hq_sz
  classical
  choose time hhalt hpre hout hsz using htrace
  exact M.computableInLogSpace hQ hN hE hH hF time hhalt hpre hout
    ⟨512 * ((cN + 1) * (4 * cU + 16) + 16), hsz⟩

end SliceQueryGen

end Papers.arxiv_2512_09374
