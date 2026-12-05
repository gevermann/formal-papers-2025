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

public import Papers.arxiv_2508_19392.CircuitEval
public import Papers.arxiv_2508_19392.DlogtimeBridgeA
public import Papers.arxiv_2508_19392.DlogtimeToACDL
public import Papers.arxiv_2508_19392.LinearShiftTM
public import CslibFrontier.Computability.Circuit.Boolean.Majority
public import CslibFrontier.Computability.Circuit.Boolean.TC0
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeClosure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `DLOGTIME`-Uniform Circuit Classes (`FAC⁰`, `FTC⁰`, `ACⁱ`, `TCⁱ`) and Linear-Time Witnesses

Defines `DLOGTIME`-uniform unbounded fan-in Boolean circuit families (`IsDlogtimeUniformAC`,
`FAC0`), `DLOGTIME`-uniform threshold/majority circuit families (`IsDlogtimeUniformTC`, `FTC0`),
and the general polylogarithmic-depth hierarchies `AC_i`, `TC_i`, `FAC_i`, `FTC_i` (Definition
2.17 of `arXiv:2508.19392`). Proves:
- `FAC0 ⊆ ACDL` (`fac0_subset_ACDL`) and `FTC0 ⊆ TCDLStar` (`ftc0_subset_TCDLStar`);
- `LinearCircClass` (circuits whose direct-connection functions are linear-time multi-tape TM
  computable), yielding `LinearFAC0 ⊆ FAC0`, `LinearFTC0 ⊆ FTC0`, and `LinearFAC0 ⊆ LinearFTC0`;
- straight-line program builder `mkProgram` with direct `lines`, `trace`, and `depth` lemmas;
- linear-time binary shift/stride combinators (`cid_ite`, `cid_constMul`, `cid_shiftLeftByEll`,
  `cid_powTwoMulEll`, `cid_divByPowTwoMulEll`, `cid_modByPowTwoMulEll`).
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM

/-! ### Part 1: Straight-Line Program Builder `mkProgram` -/

/-- Widen a wire from `g₁` gates to `g₂` gates when `g₁ ≤ g₂`. -/
@[expose] def wireCastLE {n g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : Wire n g₁ → Wire n g₂
  | .input i => .input i
  | .gate j => .gate ⟨j.val, lt_of_lt_of_le j.isLt h⟩

@[simp] theorem encodeWire_wireCastLE {n g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (w : Wire n g₁) :
    encodeWire (wireCastLE h w) = encodeWire w := by
  cases w <;> rfl

@[simp] theorem wireCastLE_succ {n g : ℕ} (w : Wire n g) :
    wireCastLE (Nat.le_succ g) w = w.castSucc := by
  cases w <;> rfl

theorem wireCastLE_comp {n g₁ g₂ g₃ : ℕ} (h₁ : g₁ ≤ g₂) (h₂ : g₂ ≤ g₃) (w : Wire n g₁) :
    wireCastLE h₂ (wireCastLE h₁ w) = wireCastLE (le_trans h₁ h₂) w := by
  cases w <;> rfl

/-- Build a `Program σ n S` directly from an indexed family of valid lines. -/
@[expose] def mkProgram {σ : Signature} {n : ℕ} :
    ∀ S : ℕ, (∀ g : Fin S, Line σ n g.val) → Program σ n S
  | 0, _ => .empty
  | S + 1, f => (mkProgram S (fun g => f g.castSucc)).gate (f (Fin.last S))

/-- Every widened line of `mkProgram S f` is `(f g)` with its wires widened to `S`. -/
theorem lines_mkProgram {σ : Signature} {n : ℕ} :
    ∀ (S : ℕ) (f : ∀ g : Fin S, Line σ n g.val) (g : Fin S),
      (mkProgram S f).lines g = (f g).mapWires (wireCastLE g.isLt.le)
  | 0, _, g => Fin.elim0 g
  | S + 1, f, g => by
    refine Fin.lastCases ?_ (fun j => ?_) g
    · rw [mkProgram, Program.lines_gate_last]
      ext
      · rfl
      · rename_i a
        cases (f (Fin.last S)).wires a <;> rfl
    · rw [mkProgram, Program.lines_gate_castSucc, lines_mkProgram S (fun k => f k.castSucc) j]
      ext
      · rfl
      · rename_i a
        change Wire.Renaming.castSucc.apply (wireCastLE j.isLt.le ((f j.castSucc).wires a)) =
          wireCastLE j.castSucc.isLt.le ((f j.castSucc).wires a)
        cases (f j.castSucc).wires a <;> rfl

/-- Semantic verification principle for `mkProgram`: any valuation `v : Fin S → U` satisfying each
gate's local equation agrees with `(mkProgram S f).trace I x (.gate g)`. -/
theorem trace_mkProgram_gate {σ : Signature} {n : ℕ} {U : Type*}
    (I : Interpretation σ U) (x : Fin n → U) :
    ∀ (S : ℕ) (f : ∀ g : Fin S, Line σ n g.val) (v : Fin S → U),
      (∀ g : Fin S,
        v g = I (f g).op (fun a =>
          Wire.elim x (fun j : Fin g.val => v ⟨j.val, lt_trans j.isLt g.isLt⟩)
            ((f g).wires a))) →
      ∀ g : Fin S, (mkProgram S f).trace I x (.gate g) = v g
  | 0, _, _, _, g => Fin.elim0 g
  | S + 1, f, v, hv, g => by
    have hprev := trace_mkProgram_gate I x S (fun k => f k.castSucc) (fun k => v k.castSucc)
      (fun k => by
        have hk := hv k.castSucc
        simpa using hk)
    refine Fin.lastCases ?_ (fun j => ?_) g
    · change ((mkProgram S (fun k => f k.castSucc)).gate (f (Fin.last S))).eval I x
        (Fin.last S) = v (Fin.last S)
      rw [Program.eval_gate_last, Line.eval, hv (Fin.last S)]
      congr 1
      funext a
      cases hw : (f (Fin.last S)).wires a with
      | input i => simp only [Function.comp_apply, hw]; rfl
      | gate j =>
        simp only [Function.comp_apply, hw, Wire.elim_gate]
        exact hprev j
    · change ((mkProgram S (fun k => f k.castSucc)).gate (f (Fin.last S))).eval I x
        j.castSucc = v j.castSucc
      rw [Program.eval_gate_castSucc]
      exact hprev j

/-- Folding `max` over a `Fin`-indexed family stays bounded by `D` whenever the initial value and
every entry are `≤ D`. -/
theorem foldl_max_le {m : ℕ} (f : Fin m → ℕ) (init D : ℕ)
    (hinit : init ≤ D) (hf : ∀ k : Fin m, f k ≤ D) :
    Fin.foldl m (fun acc k => max acc (f k)) init ≤ D := by
  induction m generalizing init with
  | zero => exact hinit
  | succ m ih =>
    rw [Fin.foldl_succ]
    exact ih (fun k => f k.succ) (max init (f 0)) (max_le hinit (hf 0)) (fun k => hf k.succ)

/-- Depth upper-bound principle for `mkProgram`: if `d : Fin S → ℕ` assigns each gate a positive
depth strictly larger than all its incoming wire depths, then `(mkProgram S f).depths g ≤ d g`. -/
theorem depths_mkProgram_le {σ : Signature} {n : ℕ} :
    ∀ (S : ℕ) (f : ∀ g : Fin S, Line σ n g.val) (d : Fin S → ℕ),
      (∀ g : Fin S, 0 < d g ∧
        ∀ a : Fin (σ.Arity (f g).op),
          Wire.elim (fun _ => 0) (fun j : Fin g.val => d ⟨j.val, lt_trans j.isLt g.isLt⟩)
            ((f g).wires a) < d g) →
      ∀ g : Fin S, (mkProgram S f).depths g ≤ d g
  | 0, _, _, _, g => Fin.elim0 g
  | S + 1, f, d, hd, g => by
    have hprev := depths_mkProgram_le S (fun k => f k.castSucc) (fun k => d k.castSucc)
      (fun k => hd k.castSucc)
    refine Fin.lastCases ?_ (fun j => ?_) g
    · simp only [mkProgram, Program.depths, Fin.lastCases_last, Line.depth]
      obtain ⟨hpos, hlt⟩ := hd (Fin.last S)
      have hfold : Fin.foldl (σ.Arity (f (Fin.last S)).op)
          (fun acc a => max acc
            (Wire.elim (fun _ => 0) (mkProgram S (fun k => f k.castSucc)).depths
              ((f (Fin.last S)).wires a))) 0 ≤ d (Fin.last S) - 1 := by
        refine foldl_max_le _ 0 (d (Fin.last S) - 1) (Nat.zero_le _) fun a => ?_
        have ha := hlt a
        cases hw : (f (Fin.last S)).wires a with
        | input _ => simp
        | gate j =>
          simp only [hw, Wire.elim_gate] at ha ⊢
          have hj := hprev j
          change d j.castSucc < d (Fin.last S) at ha
          omega
      omega
    · simp only [mkProgram, Program.depths, Fin.lastCases_castSucc]
      exact hprev j

/-- A circuit has depth `≤ D` whenever every designated output wire has depth `≤ D`. -/
theorem circuit_depth_le_of_forall {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (D : ℕ)
    (h : ∀ j : Fin m, c.outputDepths j ≤ D) : c.depth ≤ D :=
  foldl_max_le c.outputDepths 0 D (Nat.zero_le D) h

/-! ### Part 2: Generic Direct-Connection Functions and `mkProgram` Equations -/

/-- Generic gate-kind code function for a circuit family over signature `σ`. -/
@[expose] def circGateKind {σ : Signature} (kindOf : σ.Op → ℕ) {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit σ (p * n) (outLen n)) (n g : ℕ) : ℕ :=
  if h : g < (C n).size then kindOf ((C n).program.lines ⟨g, h⟩).op else 0

/-- Generic gate-arity function for a circuit family over signature `σ`. -/
@[expose] def circGateArity {σ : Signature} {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit σ (p * n) (outLen n)) (n g : ℕ) : ℕ :=
  if h : g < (C n).size then σ.Arity ((C n).program.lines ⟨g, h⟩).op else 0

/-- Generic gate-wire function for a circuit family over signature `σ`. -/
@[expose] def circGateWire {σ : Signature} {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit σ (p * n) (outLen n)) (n g a : ℕ) : ℕ :=
  if hg : g < (C n).size then
    let line := (C n).program.lines ⟨g, hg⟩
    if ha : a < σ.Arity line.op then encodeWire (line.wires ⟨a, ha⟩) else 0
  else 0

/-- Generic output-wire function for a circuit family over signature `σ`. -/
@[expose] def circOutWire {σ : Signature} {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit σ (p * n) (outLen n)) (n j : ℕ) : ℕ :=
  if hj : j < outLen n then encodeWire ((C n).outputs ⟨j, hj⟩) else 0

theorem circGateKind_mkProgram {σ : Signature} (kindOf : σ.Op → ℕ) {p : ℕ} {outLen : ℕ → ℕ}
    (S : ℕ → ℕ) (f : ∀ n (g : Fin (S n)), Line σ (p * n) g.val)
    (outs : ∀ n, Fin (outLen n) → Wire (p * n) (S n)) (n g : ℕ) :
    circGateKind kindOf (fun n => ⟨mkProgram (S n) (f n), outs n⟩) n g =
      if h : g < S n then kindOf (f n ⟨g, h⟩).op else 0 := by
  unfold circGateKind
  by_cases hg : g < S n
  · rw [dite_eq_left hg, dite_eq_left hg, lines_mkProgram]; rfl
  · rw [dite_eq_right hg, dite_eq_right hg]

theorem circGateArity_mkProgram {σ : Signature} {p : ℕ} {outLen : ℕ → ℕ}
    (S : ℕ → ℕ) (f : ∀ n (g : Fin (S n)), Line σ (p * n) g.val)
    (outs : ∀ n, Fin (outLen n) → Wire (p * n) (S n)) (n g : ℕ) :
    circGateArity (fun n => ⟨mkProgram (S n) (f n), outs n⟩) n g =
      if h : g < S n then σ.Arity (f n ⟨g, h⟩).op else 0 := by
  unfold circGateArity
  by_cases hg : g < S n
  · rw [dite_eq_left hg, dite_eq_left hg, lines_mkProgram]; rfl
  · rw [dite_eq_right hg, dite_eq_right hg]

theorem circGateWire_mkProgram {σ : Signature} {p : ℕ} {outLen : ℕ → ℕ}
    (S : ℕ → ℕ) (f : ∀ n (g : Fin (S n)), Line σ (p * n) g.val)
    (outs : ∀ n, Fin (outLen n) → Wire (p * n) (S n)) (n g a : ℕ) :
    circGateWire (fun n => ⟨mkProgram (S n) (f n), outs n⟩) n g a =
      if hg : g < S n then
        if ha : a < σ.Arity (f n ⟨g, hg⟩).op then encodeWire ((f n ⟨g, hg⟩).wires ⟨a, ha⟩) else 0
      else 0 := by
  unfold circGateWire
  by_cases hg : g < S n
  · rw [dite_eq_left hg, dite_eq_left hg]
    have hl := lines_mkProgram (S n) (f n) ⟨g, hg⟩
    generalize hline : (mkProgram (S n) (f n)).lines ⟨g, hg⟩ = l at hl ⊢
    subst hl
    by_cases ha : a < σ.Arity (f n ⟨g, hg⟩).op
    · simp [ha, encodeWire_wireCastLE]
    · simp [ha]
  · rw [dite_eq_right hg, dite_eq_right hg]

theorem circOutWire_mkProgram {σ : Signature} {p : ℕ} {outLen : ℕ → ℕ}
    (S : ℕ → ℕ) (f : ∀ n (g : Fin (S n)), Line σ (p * n) g.val)
    (outs : ∀ n, Fin (outLen n) → Wire (p * n) (S n)) (n j : ℕ) :
    circOutWire (fun n => ⟨mkProgram (S n) (f n), outs n⟩) n j =
      if hj : j < outLen n then encodeWire (outs n ⟨j, hj⟩) else 0 :=
  rfl

/-! ### Part 3: Linear-Time Multi-Tape TM Combinators -/

/-- Branching wrapper for `ComputableInDegree` avoiding manual subtype restriction. -/
theorem cid_ite {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {c : α → Bool} {f g : α → β} {dc ec d₁ e₁ d₂ e₂ : ℕ}
    (hc : ComputableInDegree c encIn encBool dc ec)
    (hf : ComputableInDegree f encIn encOut d₁ e₁)
    (hg : ComputableInDegree g encIn encOut d₂ e₂) :
    ComputableInDegree (fun x => if c x then f x else g x) encIn encOut
      (max dc (max d₁ d₂)) (max e₁ e₂) :=
  ComputableInDegree.ite hc (hf.restrict _) (hg.restrict _)

/-- Multiplication by a fixed constant `c` in linear time (`1 1`). -/
theorem cid_constMul (c : ℕ) :
    ComputableInDegree (fun n : ℕ => c * n) encNat encNat 1 1 := by
  induction c with
  | zero =>
    simpa using (ComputableInDegree.const (encIn := encNat) (encMid := encNat) 0).mono
      (d' := 1) (e' := 1)
  | succ c ih =>
    have hadd := ComputableInDegree.natAdd.comp (ih.prod ComputableInDegree.id')
    exact hadd.of_enc_eq fun n => by
      simp only [Function.comp_apply, Nat.succ_mul]

/-- Right shift by a fixed constant `k` (`n ↦ n / 2 ^ k`) in linear time (`1 1`). -/
theorem cid_divConstPow (k : ℕ) :
    ComputableInDegree (fun n : ℕ => n / 2 ^ k) encNat encNat 1 1 :=
  (cid_natShiftRight.comp (ComputableInDegree.id'.prod
    (ComputableInDegree.const k))).mono

/-- Remainder modulo a fixed power of two (`n ↦ n % 2 ^ k`) in linear time (`1 1`). -/
theorem cid_modConstPow (k : ℕ) :
    ComputableInDegree (fun n : ℕ => n % 2 ^ k) encNat encNat 1 1 :=
  (cid_natModTwoPow.comp (ComputableInDegree.id'.prod
    (ComputableInDegree.const k))).mono

/-- Transducer emitting one `false` bit per input bit. -/
private def falsePerBitTransducer : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma run_falsePerBitTransducer (l : List Bool) :
    falsePerBitTransducer.run () l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [Transducer.run_cons, ih]
    rfl

private theorem cid_replicateFalse_ell :
    ComputableInDegree (fun n : ℕ => List.replicate (ell n) false) encNat encBits 1 1 := by
  refine ComputableInDegree.of_bounds
    (t := fun n => 4 * (encNat n).length + 8) (s := fun _ => 0)
    ⟨12, fun _ => by simp only [pow_one]; omega⟩ (DegreeBounded.const 0) ?_
  exact falsePerBitTransducer.computableInTimeAndSpace fun n => by
    rw [encBits_apply, encNat_apply, run_falsePerBitTransducer, bits_length_eq_ell]

/-- Replicate `c * ell n + d` copies of `false` in linear time (`1 1`). -/
theorem cid_replicateFalse (c d : ℕ) :
    ComputableInDegree (fun n : ℕ => List.replicate (c * ell n + d) false) encNat encBits 1 1 := by
  induction c with
  | zero =>
    simpa using (ComputableInDegree.const (encIn := encNat) (encMid := encBits)
      (List.replicate d false)).mono (d' := 1) (e' := 1)
  | succ c ih =>
    have happ := cid_replicateFalse_ell.append ih (g :=
      fun n => List.replicate ((c + 1) * ell n + d) false)
      (encOut := encBits) fun n => by
        simp only [encBits_apply, ← List.replicate_add]
        congr 1; ring
    simpa using happ

private lemma bits_mul_two_pow (a k : ℕ) (ha : a ≠ 0) :
    (a * 2 ^ k).bits = List.replicate k false ++ a.bits := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', show a * (2 * 2 ^ k) = 2 * (a * 2 ^ k) by ring]
    have hne : a * 2 ^ k ≠ 0 := mul_ne_zero ha (pow_ne_zero k (by decide))
    rw [Nat.bit0_bits _ hne, ih, List.replicate_succ, List.cons_append]

private lemma stripTrailingZeros_replicate_append_bits (a k : ℕ) :
    (a * 2 ^ k).bits = stripTrailingZeros (List.replicate k false ++ a.bits) := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, Nat.zero_bits, List.append_nil]
    have hrep0 : ∀ m, stripTrailingZeros (List.replicate m false) = [] := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ, stripTrailingZeros_cons, ih]; rfl
    exact (hrep0 k).symm
  · rw [bits_mul_two_pow a k ha]
    have hna : a.bits ≠ [] := fun h => ha (bits_eq_nil_iff.mp h)
    have hnz : ∀ b, b ≠ 0 → stripTrailingZeros b.bits = b.bits := fun b => by
      induction b using Nat.strong_induction_on with
      | _ b ih =>
        intro hb
        rcases Nat.even_or_odd' b with ⟨m, rfl | rfl⟩
        · have hm : 0 < m := by omega
          have hnm : m.bits ≠ [] := fun h => hm.ne' (bits_eq_nil_iff.mp h)
          rw [Nat.bit0_bits m hm.ne', stripTrailingZeros_cons, ih m (by omega) hm.ne',
            ite_eq_right (by simp [hnm])]
        · rw [Nat.bit1_bits, stripTrailingZeros_cons]
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp [stripTrailingZeros_eq_rev_drop]
          · rw [ih m (by omega) hm.ne', ite_eq_right (by simp)]
    have hpre : ∀ m, stripTrailingZeros (List.replicate m false ++ a.bits) =
        List.replicate m false ++ a.bits := fun m => by
      induction m with
      | zero => simpa using hnz a ha
      | succ m ih =>
        rw [List.replicate_succ, List.cons_append, stripTrailingZeros_cons, ih]
        have hne : List.replicate m false ++ a.bits ≠ [] := by
          intro h; exact hna (List.append_eq_nil_iff.mp h).2
        rw [ite_eq_right (by simp [hne])]
    exact (hpre k).symm

/-- Left shift by `c * ell n + d` bits (`(a, n) ↦ a * 2 ^ (c * ell n + d)`) in linear time. -/
theorem cid_shiftLeftByEll (c d : ℕ) :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 * 2 ^ (c * ell p.2 + d))
      (encPair encNat encNat) encNat 1 1 := by
  have hrep : ComputableInDegree (fun p : ℕ × ℕ => List.replicate (c * ell p.2 + d) false)
      (encPair encNat encNat) encBits 1 1 :=
    (ComputableInDegree.snd encNat encNat).comp_le (cid_replicateFalse c d) (by decide) (by decide)
  have hbits : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits)
      (encPair encNat encNat) encBits 1 1 :=
    (ComputableInDegree.fst encNat encNat).of_enc_eq fun _ => by rw [encNat_apply, encBits_apply]
  have happ : ComputableInDegree
      (fun p : ℕ × ℕ => List.replicate (c * ell p.2 + d) false ++ p.1.bits)
      (encPair encNat encNat) encBits 1 1 :=
    hrep.bitsAppend hbits (by decide) (by decide)
  have hstrip : ComputableInDegree
      (fun p : ℕ × ℕ => stripTrailingZeros (List.replicate (c * ell p.2 + d) false ++ p.1.bits))
      (encPair encNat encNat) encBits 1 1 :=
    happ.comp_le (d := 1) (e := 1) cid_stripTrailingZeros (by decide) (by decide)
  exact hstrip.of_enc_eq fun ⟨a, n⟩ => by
    rw [encNat_apply, encBits_apply]
    exact stripTrailingZeros_replicate_append_bits a (c * ell n + d)

/-- Power-of-two stride `n ↦ 2 ^ (c * ell n + d)` in linear time (`1 1`). -/
theorem cid_powTwoMulEll (c d : ℕ) :
    ComputableInDegree (fun n : ℕ => 2 ^ (c * ell n + d)) encNat encNat 1 1 :=
  ((cid_shiftLeftByEll c d).comp ((ComputableInDegree.const 1).prod
    ComputableInDegree.id')).of_enc_eq fun n => by simp

/-- Division by power-of-two stride `(a, n) ↦ a / 2 ^ (c * ell n + d)` in linear time (`1 1`). -/
theorem cid_divByPowTwoMulEll (c d : ℕ) :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 / 2 ^ (c * ell p.2 + d))
      (encPair encNat encNat) encNat 1 1 := by
  have hexp : ComputableInDegree (fun p : ℕ × ℕ => c * ell p.2 + d)
      (encPair encNat encNat) encNat 1 1 :=
    (ComputableInDegree.natAdd.comp
      ((((cid_constMul c).comp cid_natBitLen).comp
        (ComputableInDegree.snd encNat encNat)).prod (ComputableInDegree.const d))).mono
  exact (cid_natShiftRight.comp ((ComputableInDegree.fst encNat encNat).prod hexp)).mono

/-- Modulo power-of-two stride `(a, n) ↦ a % 2 ^ (c * ell n + d)` in linear time (`1 1`). -/
theorem cid_modByPowTwoMulEll (c d : ℕ) :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 % 2 ^ (c * ell p.2 + d))
      (encPair encNat encNat) encNat 1 1 := by
  have hexp : ComputableInDegree (fun p : ℕ × ℕ => c * ell p.2 + d)
      (encPair encNat encNat) encNat 1 1 :=
    (ComputableInDegree.natAdd.comp
      ((((cid_constMul c).comp cid_natBitLen).comp
        (ComputableInDegree.snd encNat encNat)).prod (ComputableInDegree.const d))).mono
  exact (cid_natModTwoPow.comp ((ComputableInDegree.fst encNat encNat).prod hexp)).mono

/-- Polynomial upper bound for power-of-two strides `2 ^ (c * ell n + d) ≤ (n + 2) ^ (2 * c + d)`
valid for all `n : ℕ`. -/
theorem powTwo_mul_ell_le_pow (c d n : ℕ) :
    2 ^ (c * ell n + d) ≤ (n + 2) ^ (2 * c + d) := by
  have h1 : 2 ^ ell n ≤ (n + 2) ^ 2 := by
    have h := two_pow_ell_le_two_mul_add_one n
    nlinarith
  calc 2 ^ (c * ell n + d) = (2 ^ ell n) ^ c * 2 ^ d := by
        rw [pow_add, mul_comm c (ell n), pow_mul]
    _ ≤ ((n + 2) ^ 2) ^ c * (n + 2) ^ d :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 c) (Nat.pow_le_pow_left (by omega) d)
    _ = (n + 2) ^ (2 * c + d) := by rw [← pow_mul, ← pow_add]

/-- Polynomial-to-power-of-two domination `(n + 2) ^ K ≤ 2 ^ (K * ell n + K)` valid for all `n`. -/
theorem add_two_pow_le_powTwo_ell (K n : ℕ) :
    (n + 2) ^ K ≤ 2 ^ (K * ell n + K) := by
  have h1 : n + 2 ≤ 2 ^ (ell n + 1) := by
    have hlt := lt_two_pow_ell n
    rw [pow_succ']
    have hpos : 1 ≤ 2 ^ ell n := Nat.one_le_pow _ _ (by decide)
    omega
  calc (n + 2) ^ K ≤ (2 ^ (ell n + 1)) ^ K := Nat.pow_le_pow_left h1 K
    _ = 2 ^ (K * ell n + K) := by rw [← pow_mul]; congr 1; ring

/-- Bridge A wrapper for 0-argument DCL graphs `P (y, n) = decide (f n = y)`. -/
theorem decidesInDlogtime_graph0_of_cid {f : ℕ → ℕ}
    (hf : ComputableInDegree f encNat encNat 1 1) (B : ℕ) :
    DecidesInDlogtime encNat B (fun p : ℕ × ℕ => decide (f p.2 = p.1)) := by
  have hP : ComputableInDegree (fun p : ℕ × ℕ => decide (f p.2 = p.1))
      (encPair encNat encNat) encBool 1 1 :=
    (cid_natEq.comp ((hf.comp (ComputableInDegree.snd encNat encNat)).prod
      (ComputableInDegree.fst encNat encNat))).mono
  exact decidesInDlogtime_of_computableInDegree encNat _ hP B

/-- Bridge A wrapper for 1-argument DCL graphs `P ((g, y), n) = decide (f n g = y)`. -/
theorem decidesInDlogtime_graph1_of_cid {f : ℕ → ℕ → ℕ}
    (hf : ComputableInDegree (fun p : ℕ × ℕ => f p.2 p.1) (encPair encNat encNat) encNat 1 1)
    (B : ℕ) :
    DecidesInDlogtime (encPair encNat encNat) B
      (fun p : (ℕ × ℕ) × ℕ => decide (f p.2 p.1.1 = p.1.2)) := by
  have hgn : ComputableInDegree (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.2))
      (encPair (encPair encNat encNat) encNat) (encPair encNat encNat) 1 1 :=
    (((ComputableInDegree.fst encNat encNat).comp
      (ComputableInDegree.fst (encPair encNat encNat) encNat)).prod
      (ComputableInDegree.snd (encPair encNat encNat) encNat)).mono
  have hy : ComputableInDegree (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encNat encNat) encNat) encNat 1 1 :=
    ((ComputableInDegree.snd encNat encNat).comp
      (ComputableInDegree.fst (encPair encNat encNat) encNat)).mono
  have hP : ComputableInDegree (fun p : (ℕ × ℕ) × ℕ => decide (f p.2 p.1.1 = p.1.2))
      (encPair (encPair encNat encNat) encNat) encBool 1 1 :=
    (cid_natEq.comp ((hf.comp hgn).prod hy)).mono
  exact decidesInDlogtime_of_computableInDegree (encPair encNat encNat) _ hP B

/-- Bridge A wrapper for 2-argument DCL graphs `P (((g, a), y), n) = decide (f n g a = y)`. -/
theorem decidesInDlogtime_graph2_of_cid {f : ℕ → ℕ → ℕ → ℕ}
    (hf : ComputableInDegree (fun p : (ℕ × ℕ) × ℕ => f p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encNat) encNat 1 1)
    (B : ℕ) :
    DecidesInDlogtime (encPair (encPair encNat encNat) encNat) B
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => decide (f p.2 p.1.1.1 p.1.1.2 = p.1.2)) := by
  let enc2 := encPair encNat encNat
  let enc3 := encPair enc2 encNat
  have hgan : ComputableInDegree (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.1, p.2))
      (encPair enc3 encNat) (encPair enc2 encNat) 1 1 :=
    (((ComputableInDegree.fst enc2 encNat).comp (ComputableInDegree.fst enc3 encNat)).prod
      (ComputableInDegree.snd enc3 encNat)).mono
  have hy : ComputableInDegree (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2)
      (encPair enc3 encNat) encNat 1 1 :=
    ((ComputableInDegree.snd enc2 encNat).comp (ComputableInDegree.fst enc3 encNat)).mono
  have hP : ComputableInDegree
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => decide (f p.2 p.1.1.1 p.1.1.2 = p.1.2))
      (encPair enc3 encNat) encBool 1 1 :=
    (cid_natEq.comp ((hf.comp hgan).prod hy)).mono
  exact decidesInDlogtime_of_computableInDegree enc3 _ hP B

/-! ### Part 4: `DLOGTIME`-Uniform Circuit Classes (`FAC⁰`, `FTC⁰`, `ACⁱ`, `TCⁱ`, `FACⁱ`, `FTCⁱ`) -/

/-- A circuit family `C` over interpretation `I` computes `f : (Fin p → ℕ) → ℕ` when at every
input bit-width `n ≥ inputMaxEll x`, evaluating `C n` on `encodeTupleBits n x` decodes to `f x`. -/
@[expose] def CircuitFamilyComputes {σ : Signature} (I : Interpretation σ Bool) {p : ℕ}
    {outLen : ℕ → ℕ} (C : ∀ n, Circuit σ (p * n) (outLen n))
    (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∀ (n : ℕ) (x : Fin p → ℕ), inputMaxEll x ≤ n →
    decodeBitsNat ((C n).eval I (encodeTupleBits n x)) = f x

/-- `DLOGTIME`-uniform unbounded fan-in Boolean circuit family of depth bounded by `D n` and
polynomial size/fan-in/output-length bound `(n + 2) ^ K`. -/
structure IsDlogtimeUniformACDepth {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)) (D : ℕ → ℕ) (K : ℕ) : Prop where
  /-- Depth envelope. -/
  depth_le : ∀ n, (C n).depth ≤ D n
  /-- Polynomial size bound (covering inputs, gates, and gate-kind codes). -/
  size_le : ∀ n, p * n + (C n).size + 3 ≤ (n + 2) ^ K
  /-- Polynomial output-length bound. -/
  outLen_le : ∀ n, outLen n ≤ (n + 2) ^ K
  /-- Polynomial fan-in bound. -/
  arity_le : ∀ n (g : Fin (C n).size), ((C n).program.lines g).op.arity ≤ (n + 2) ^ K
  /-- `DLOGTIME` predicate for `outLen`. -/
  dcl_outLen : DecidesInDlogtime encNat (2 * K + 1)
    (fun q : ℕ × ℕ => decide (outLen q.2 = q.1))
  /-- `DLOGTIME` predicate for gate kind (`0 = ¬, 1 = ∧, 2 = ∨`). -/
  dcl_gateKind : DecidesInDlogtime (encPair encNat encNat) (6 * K + 4)
    (fun q : (ℕ × ℕ) × ℕ => decide (acGateKind C q.2 q.1.1 = q.1.2))
  /-- `DLOGTIME` predicate for gate fan-in. -/
  dcl_gateArity : DecidesInDlogtime (encPair encNat encNat) (6 * K + 4)
    (fun q : (ℕ × ℕ) × ℕ => decide (acGateArity C q.2 q.1.1 = q.1.2))
  /-- `DLOGTIME` predicate for gate predecessor wires. -/
  dcl_gateWire : DecidesInDlogtime (encPair (encPair encNat encNat) encNat) (14 * K + 10)
    (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decide (acGateWire C q.2 q.1.1.1 q.1.1.2 = q.1.2))
  /-- `DLOGTIME` predicate for designated output wires. -/
  dcl_outWire : DecidesInDlogtime (encPair encNat encNat) (6 * K + 4)
    (fun q : (ℕ × ℕ) × ℕ => decide (acOutWire C q.2 q.1.1 = q.1.2))

/-- `DLOGTIME`-uniform majority-gate circuit family of depth bounded by `D n` and polynomial
size/fan-in/output-length bound `(n + 2) ^ K`. -/
structure IsDlogtimeUniformTCDepth {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)) (D : ℕ → ℕ) (K : ℕ) : Prop where
  /-- Depth envelope. -/
  depth_le : ∀ n, (C n).depth ≤ D n
  /-- Polynomial size bound (covering inputs, gates, and gate-kind codes). -/
  size_le : ∀ n, p * n + (C n).size + 3 ≤ (n + 2) ^ K
  /-- Polynomial output-length bound. -/
  outLen_le : ∀ n, outLen n ≤ (n + 2) ^ K
  /-- Polynomial fan-in bound. -/
  arity_le : ∀ n (g : Fin (C n).size), ((C n).program.lines g).op.arity ≤ (n + 2) ^ K
  /-- `DLOGTIME` predicate for `outLen`. -/
  dcl_outLen : DecidesInDlogtime encNat (2 * K + 1)
    (fun q : ℕ × ℕ => decide (outLen q.2 = q.1))
  /-- `DLOGTIME` predicate for gate kind (`0 = ¬, 1 = ∧, 2 = ∨, 3 = MAJ`). -/
  dcl_gateKind : DecidesInDlogtime (encPair encNat encNat) (6 * K + 4)
    (fun q : (ℕ × ℕ) × ℕ => decide (tcGateKind C q.2 q.1.1 = q.1.2))
  /-- `DLOGTIME` predicate for gate fan-in. -/
  dcl_gateArity : DecidesInDlogtime (encPair encNat encNat) (6 * K + 4)
    (fun q : (ℕ × ℕ) × ℕ => decide (tcGateArity C q.2 q.1.1 = q.1.2))
  /-- `DLOGTIME` predicate for gate predecessor wires. -/
  dcl_gateWire : DecidesInDlogtime (encPair (encPair encNat encNat) encNat) (14 * K + 10)
    (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decide (tcGateWire C q.2 q.1.1.1 q.1.1.2 = q.1.2))
  /-- `DLOGTIME` predicate for designated output wires. -/
  dcl_outWire : DecidesInDlogtime (encPair encNat encNat) (6 * K + 4)
    (fun q : (ℕ × ℕ) × ℕ => decide (tcOutWire C q.2 q.1.1 = q.1.2))

/-- Constant-depth `DLOGTIME`-uniform unbounded fan-in circuit family. -/
abbrev IsDlogtimeUniformAC {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)) (d K : ℕ) : Prop :=
  IsDlogtimeUniformACDepth C (fun _ => d) K

/-- Constant-depth `DLOGTIME`-uniform majority-gate circuit family. -/
abbrev IsDlogtimeUniformTC {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)) (d K : ℕ) : Prop :=
  IsDlogtimeUniformTCDepth C (fun _ => d) K

/-- `DLOGTIME`-uniform language class `ACⁱ` (Definition 2.17, `ArXiv_TCS.tex:967-971`). -/
@[expose] def UniformACi (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (c K : ℕ) (C : ∀ n, Circuit Unbounded.signature (1 * n) 1),
    IsDlogtimeUniformACDepth C (fun n => c * (ell n + 1) ^ i) K ∧
    ∀ n (x : BitString n),
      (C n).eval Unbounded.interpretation (fun j => x ⟨j.val, by omega⟩) 0 = L.slice n x}

/-- `DLOGTIME`-uniform language class `TCⁱ` (Definition 2.17, `ArXiv_TCS.tex:967-971`). -/
@[expose] def UniformTCi (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (c K : ℕ) (C : ∀ n, Circuit Unbounded.extSignature (1 * n) 1),
    IsDlogtimeUniformTCDepth C (fun n => c * (ell n + 1) ^ i) K ∧
    ∀ n (x : BitString n),
      (C n).eval (Unbounded.extInterpretation majority) (fun j => x ⟨j.val, by omega⟩) 0 =
        L.slice n x}

/-- `DLOGTIME`-uniform function class `FACⁱ` (Definition 2.17, `ArXiv_TCS.tex:967-971`). -/
@[expose] def FACi (i : ℕ) : FuncClass := fun p =>
  {f | ∃ (c K : ℕ) (outLen : ℕ → ℕ)
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)),
    IsDlogtimeUniformACDepth C (fun n => c * (ell n + 1) ^ i) K ∧
    CircuitFamilyComputes Unbounded.interpretation C f}

/-- `DLOGTIME`-uniform function class `FTCⁱ` (Definition 2.17, `ArXiv_TCS.tex:967-971`). -/
@[expose] def FTCi (i : ℕ) : FuncClass := fun p =>
  {f | ∃ (c K : ℕ) (outLen : ℕ → ℕ)
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)),
    IsDlogtimeUniformTCDepth C (fun n => c * (ell n + 1) ^ i) K ∧
    CircuitFamilyComputes (Unbounded.extInterpretation majority) C f}

/-- `FAC⁰`: `DLOGTIME`-uniform constant-depth polynomial-size unbounded fan-in circuit functions. -/
@[expose] def FAC0 : FuncClass := FACi 0

/-- `FTC⁰`: `DLOGTIME`-uniform constant-depth polynomial-size majority-gate circuit functions. -/
@[expose] def FTC0 : FuncClass := FTCi 0

/-- `FAC = ⋃ᵢ FACⁱ` (`ArXiv_TCS.tex:973`). -/
@[expose] def FAC : FuncClass := fun p => ⋃ i : ℕ, FACi i p

/-- `FTC = ⋃ᵢ FTCⁱ` (`ArXiv_TCS.tex:973`). -/
@[expose] def FTC : FuncClass := fun p => ⋃ i : ℕ, FTCi i p

theorem mem_FAC0_iff {p : ℕ} {f : (Fin p → ℕ) → ℕ} :
    f ∈ FAC0 p ↔ ∃ (d K : ℕ) (outLen : ℕ → ℕ)
      (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)),
      IsDlogtimeUniformAC C d K ∧ CircuitFamilyComputes Unbounded.interpretation C f := by
  simp [FAC0, FACi, IsDlogtimeUniformAC]

theorem mem_FTC0_iff {p : ℕ} {f : (Fin p → ℕ) → ℕ} :
    f ∈ FTC0 p ↔ ∃ (d K : ℕ) (outLen : ℕ → ℕ)
      (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)),
      IsDlogtimeUniformTC C d K ∧
        CircuitFamilyComputes (Unbounded.extInterpretation majority) C f := by
  simp [FTC0, FTCi, IsDlogtimeUniformTC]

/-- **`FAC⁰ ⊆ 𝔸ℂ𝔻𝕃`**: every `DLOGTIME`-uniform constant-depth polynomial-size unbounded fan-in
circuit family computes a function in `ACDL`. -/
theorem fac0_subset_ACDL : FuncClassSub FAC0 ACDL := by
  intro p f hf
  rw [mem_FAC0_iff] at hf
  rcases hf with ⟨d, K, outLen, C, hU, hComp⟩
  have H := hasACDLCore_ACDL
  have hOutLen := dclFun0_mem_gen H outLen hU.outLen_le hU.dcl_outLen le_rfl
  have hKind := dclFun1_mem_gen H (acGateKind C)
    (fun n g => by
      rw [acGateKind_eq_dite]
      split_ifs with h
      · have h2 : unboundedOpKind ((C n).program.lines ⟨g, h⟩).op ≤ 2 := by
          cases ((C n).program.lines ⟨g, h⟩).op <;> simp
        have hs := hU.size_le n; omega
      · exact Nat.zero_le _)
    (fun n g hg => by
      rw [acGateKind_eq_dite]
      have hs := hU.size_le n
      exact dite_eq_right (by omega))
    hU.dcl_gateKind le_rfl
  have hAr := dclFun1_mem_gen H (acGateArity C)
    (fun n g => by
      rw [acGateArity_eq_dite]
      split_ifs with h
      · exact hU.arity_le n ⟨g, h⟩
      · exact Nat.zero_le _)
    (fun n g hg => by
      rw [acGateArity_eq_dite]
      have hs := hU.size_le n
      exact dite_eq_right (by omega))
    hU.dcl_gateArity le_rfl
  have hWire := dclFun2_mem_gen H (acGateWire C)
    (fun n g a => by
      rw [acGateWire_eq_dite]
      by_cases hg : g < (C n).size
      · rw [dite_eq_left hg]
        by_cases ha : a < ((C n).program.lines ⟨g, hg⟩).op.arity
        · rw [dite_eq_left ha]
          have hlt := encodeWire_lt (((C n).program.lines ⟨g, hg⟩).wires ⟨a, ha⟩)
          have hs := hU.size_le n; omega
        · rw [dite_eq_right ha]; exact Nat.zero_le _
      · rw [dite_eq_right hg]; exact Nat.zero_le _)
    (fun n g a hga => by
      rw [acGateWire_eq_dite]
      rcases hga with hg | ha
      · have hs := hU.size_le n
        exact dite_eq_right (by omega)
      · by_cases h1 : g < (C n).size
        · rw [dite_eq_left h1]
          have har := hU.arity_le n ⟨g, h1⟩
          exact dite_eq_right (by omega)
        · exact dite_eq_right h1)
    hU.dcl_gateWire le_rfl
  have hOutW := dclFun1_mem_gen H (acOutWire C)
    (fun n j => by
      rw [acOutWire_eq_dite]
      split_ifs with hj
      · have hlt := encodeWire_lt ((C n).outputs ⟨j, hj⟩)
        have hs := hU.size_le n; omega
      · exact Nat.zero_le _)
    (fun n j hj => by
      rw [acOutWire_eq_dite]
      have ho := hU.outLen_le n
      exact dite_eq_right (by omega))
    hU.dcl_outWire le_rfl
  exact (eval_unbounded_circuit_mem_ACDL C hU.depth_le hU.outLen_le hU.arity_le
    hOutLen hKind hAr hWire hOutW).of_eq fun x => hComp (inputMaxEll x) x le_rfl

/-- **`FTC⁰ ⊆ 𝕋ℂ𝔻𝕃*`**: every `DLOGTIME`-uniform constant-depth polynomial-size majority-gate
circuit family computes a function in `TCDLStar`. -/
theorem ftc0_subset_TCDLStar : FuncClassSub FTC0 TCDLStar := by
  intro p f hf
  rw [mem_FTC0_iff] at hf
  rcases hf with ⟨d, K, outLen, C, hU, hComp⟩
  have H := hasACDLCore_ACDL
  have hOutLen := dclFun0_mem_gen H outLen hU.outLen_le hU.dcl_outLen le_rfl
  have hKind := dclFun1_mem_gen H (tcGateKind C)
    (fun n g => by
      rw [tcGateKind_eq_dite]
      split_ifs with h
      · have h3 : extOpKind ((C n).program.lines ⟨g, h⟩).op ≤ 3 := by
          cases ((C n).program.lines ⟨g, h⟩).op with
          | ac op => cases op <;> simp
          | gate _ => simp
        have hs := hU.size_le n; omega
      · exact Nat.zero_le _)
    (fun n g hg => by
      rw [tcGateKind_eq_dite]
      have hs := hU.size_le n
      exact dite_eq_right (by omega))
    hU.dcl_gateKind le_rfl
  have hAr := dclFun1_mem_gen H (tcGateArity C)
    (fun n g => by
      rw [tcGateArity_eq_dite]
      split_ifs with h
      · exact hU.arity_le n ⟨g, h⟩
      · exact Nat.zero_le _)
    (fun n g hg => by
      rw [tcGateArity_eq_dite]
      have hs := hU.size_le n
      exact dite_eq_right (by omega))
    hU.dcl_gateArity le_rfl
  have hWire := dclFun2_mem_gen H (tcGateWire C)
    (fun n g a => by
      rw [tcGateWire_eq_dite]
      by_cases hg : g < (C n).size
      · rw [dite_eq_left hg]
        by_cases ha : a < ((C n).program.lines ⟨g, hg⟩).op.arity
        · rw [dite_eq_left ha]
          have hlt := encodeWire_lt (((C n).program.lines ⟨g, hg⟩).wires ⟨a, ha⟩)
          have hs := hU.size_le n; omega
        · rw [dite_eq_right ha]; exact Nat.zero_le _
      · rw [dite_eq_right hg]; exact Nat.zero_le _)
    (fun n g a hga => by
      rw [tcGateWire_eq_dite]
      rcases hga with hg | ha
      · have hs := hU.size_le n
        exact dite_eq_right (by omega)
      · by_cases h1 : g < (C n).size
        · rw [dite_eq_left h1]
          have har := hU.arity_le n ⟨g, h1⟩
          exact dite_eq_right (by omega)
        · exact dite_eq_right h1)
    hU.dcl_gateWire le_rfl
  have hOutW := dclFun1_mem_gen H (tcOutWire C)
    (fun n j => by
      rw [tcOutWire_eq_dite]
      split_ifs with hj
      · have hlt := encodeWire_lt ((C n).outputs ⟨j, hj⟩)
        have hs := hU.size_le n; omega
      · exact Nat.zero_le _)
    (fun n j hj => by
      rw [tcOutWire_eq_dite]
      have ho := hU.outLen_le n
      exact dite_eq_right (by omega))
    hU.dcl_outWire le_rfl
  exact (eval_majority_circuit_mem_TCDLStar C hU.depth_le hU.outLen_le hU.arity_le
    hOutLen hKind hAr hWire hOutW).of_eq fun x => hComp (inputMaxEll x) x le_rfl

/-! ### Part 5: Linear-Time Direct-Connection Circuit Witnesses (`LinearCircClass`) -/

/-- Linear-time direct-connection witness for a constant-depth polynomial-size circuit family over
an arbitrary signature `σ` with gate-kind coding `kindOf`. -/
structure LinearCircWitness (σ : Signature) (kindOf : σ.Op → ℕ) {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit σ (p * n) (outLen n)) (d K : ℕ) : Prop where
  /-- Constant depth bound. -/
  depth_le : ∀ n, (C n).depth ≤ d
  /-- Polynomial size bound. -/
  size_le : ∀ n, p * n + (C n).size + 3 ≤ (n + 2) ^ K
  /-- Polynomial output-length bound. -/
  outLen_le : ∀ n, outLen n ≤ (n + 2) ^ K
  /-- Polynomial fan-in bound. -/
  arity_le : ∀ n (g : Fin (C n).size), σ.Arity ((C n).program.lines g).op ≤ (n + 2) ^ K
  /-- Linear-time `size`. -/
  cid_size : ComputableInDegree (fun n => (C n).size) encNat encNat 1 1
  /-- Linear-time `outLen`. -/
  cid_outLen : ComputableInDegree outLen encNat encNat 1 1
  /-- Linear-time `gateKind`. -/
  cid_gateKind : ComputableInDegree (fun q : ℕ × ℕ => circGateKind kindOf C q.2 q.1)
    (encPair encNat encNat) encNat 1 1
  /-- Linear-time `gateArity`. -/
  cid_gateArity : ComputableInDegree (fun q : ℕ × ℕ => circGateArity C q.2 q.1)
    (encPair encNat encNat) encNat 1 1
  /-- Linear-time `gateWire`. -/
  cid_gateWire : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => circGateWire C q.2 q.1.1 q.1.2)
    (encPair (encPair encNat encNat) encNat) encNat 1 1
  /-- Linear-time `outWire`. -/
  cid_outWire : ComputableInDegree (fun q : ℕ × ℕ => circOutWire C q.2 q.1)
    (encPair encNat encNat) encNat 1 1

/-- Function class computed by constant-depth polynomial-size `(σ, I)`-circuit families with
linear-time direct-connection functions. -/
@[expose] def LinearCircClass (σ : Signature) (I : Interpretation σ Bool) (kindOf : σ.Op → ℕ) :
    FuncClass := fun p =>
  {f | ∃ (d K : ℕ) (outLen : ℕ → ℕ) (C : ∀ n, Circuit σ (p * n) (outLen n)),
    LinearCircWitness σ kindOf C d K ∧ CircuitFamilyComputes I C f}

/-- Linear-time uniform `FAC⁰` subclass. -/
abbrev LinearFAC0 : FuncClass :=
  LinearCircClass Unbounded.signature Unbounded.interpretation unboundedOpKind

/-- Linear-time uniform `FTC⁰` subclass. -/
abbrev LinearFTC0 : FuncClass :=
  LinearCircClass Unbounded.extSignature (Unbounded.extInterpretation majority) extOpKind

/-- Every `LinearFAC0` function belongs to `FAC0` via Bridge A. -/
theorem linearFAC0_subset_FAC0 : FuncClassSub LinearFAC0 FAC0 := by
  rintro p f ⟨d, K, outLen, C, hW, hComp⟩
  rw [mem_FAC0_iff]
  refine ⟨d, K, outLen, C, ?_, hComp⟩
  exact
    { depth_le := hW.depth_le
      size_le := hW.size_le
      outLen_le := hW.outLen_le
      arity_le := hW.arity_le
      dcl_outLen := decidesInDlogtime_graph0_of_cid hW.cid_outLen _
      dcl_gateKind := decidesInDlogtime_graph1_of_cid hW.cid_gateKind _
      dcl_gateArity := decidesInDlogtime_graph1_of_cid hW.cid_gateArity _
      dcl_gateWire := decidesInDlogtime_graph2_of_cid hW.cid_gateWire _
      dcl_outWire := decidesInDlogtime_graph1_of_cid hW.cid_outWire _ }

/-- Every `LinearFTC0` function belongs to `FTC0` via Bridge A. -/
theorem linearFTC0_subset_FTC0 : FuncClassSub LinearFTC0 FTC0 := by
  rintro p f ⟨d, K, outLen, C, hW, hComp⟩
  rw [mem_FTC0_iff]
  refine ⟨d, K, outLen, C, ?_, hComp⟩
  exact
    { depth_le := hW.depth_le
      size_le := hW.size_le
      outLen_le := hW.outLen_le
      arity_le := hW.arity_le
      dcl_outLen := decidesInDlogtime_graph0_of_cid hW.cid_outLen _
      dcl_gateKind := decidesInDlogtime_graph1_of_cid hW.cid_gateKind _
      dcl_gateArity := decidesInDlogtime_graph1_of_cid hW.cid_gateArity _
      dcl_gateWire := decidesInDlogtime_graph2_of_cid hW.cid_gateWire _
      dcl_outWire := decidesInDlogtime_graph1_of_cid hW.cid_outWire _ }

private lemma program_lines_mapOp {σ τ : Signature} (φ : σ.Hom τ) {n g : ℕ}
    (prog : Program σ n g) (gate : Fin g) :
    (prog.mapOp φ).lines gate = (prog.lines gate).mapOp φ := by
  induction prog with
  | empty => exact Fin.elim0 gate
  | gate p line ih =>
    refine Fin.lastCases ?_ (fun j => ?_) gate
    · simp only [Program.mapOp_gate, Program.lines_gate_last]
      ext
      · rfl
      · rfl
    · simp only [Program.mapOp_gate, Program.lines_gate_castSucc, ih j]
      ext
      · rfl
      · rfl

/-- Translating an unbounded circuit along `Unbounded.toExt` preserves all DCL functions. -/
theorem linearFAC0_subset_LinearFTC0 : FuncClassSub LinearFAC0 LinearFTC0 := by
  rintro p f ⟨d, K, outLen, C, hW, hComp⟩
  let C' : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n) :=
    fun n => ⟨(C n).program.mapOp Unbounded.toExt, (C n).outputs⟩
  have hC'_eq : ∀ n, C' n = (C n).mapOp Unbounded.toExt := fun n => by
    dsimp only [C', Circuit.mapOp, Circuit.mapLines, Program.mapOp]
  have hKindEq : ∀ n g, circGateKind extOpKind C' n g = circGateKind unboundedOpKind C n g := by
    intro n g
    unfold circGateKind
    dsimp only [C']
    by_cases hg : g < (C n).size
    · rw [dite_eq_left hg, dite_eq_left hg, program_lines_mapOp, Line.mapOp_op]
      rfl
    · rw [dite_eq_right hg, dite_eq_right hg]
  have hArEq : ∀ n g, circGateArity C' n g = circGateArity C n g := by
    intro n g
    unfold circGateArity
    dsimp only [C']
    by_cases hg : g < (C n).size
    · rw [dite_eq_left hg, dite_eq_left hg, program_lines_mapOp, Line.mapOp_op]
      rfl
    · rw [dite_eq_right hg, dite_eq_right hg]
  have hWireEq : ∀ n g a, circGateWire C' n g a = circGateWire C n g a := by
    intro n g a
    unfold circGateWire
    dsimp only [C']
    by_cases hg : g < (C n).size
    · rw [dite_eq_left hg, dite_eq_left hg, program_lines_mapOp]
      split_ifs
      · rfl
      · rename_i h1 h2; exact absurd h1 h2
      · rename_i h1 h2; exact absurd h2 h1
      · rfl
    · rw [dite_eq_right hg, dite_eq_right hg]
  have hOutEq : ∀ n j, circOutWire C' n j = circOutWire C n j := fun _ _ => rfl
  refine ⟨d, K, outLen, C', ?_, fun n x hx => ?_⟩
  · exact
      { depth_le := fun n => by rw [hC'_eq]; simpa using hW.depth_le n
        size_le := fun n => by rw [hC'_eq]; simpa using hW.size_le n
        outLen_le := hW.outLen_le
        arity_le := fun n g => by
          dsimp only [C']
          rw [program_lines_mapOp, Line.mapOp_op]
          exact hW.arity_le n g
        cid_size := hW.cid_size
        cid_outLen := hW.cid_outLen
        cid_gateKind := hW.cid_gateKind.of_enc_eq fun q => by rw [hKindEq]
        cid_gateArity := hW.cid_gateArity.of_enc_eq fun q => by rw [hArEq]
        cid_gateWire := hW.cid_gateWire.of_enc_eq fun q => by rw [hWireEq]
        cid_outWire := hW.cid_outWire.of_enc_eq fun q => by rw [hOutEq] }
  · rw [hC'_eq, Circuit.eval_mapOp (I := Unbounded.interpretation)]
    exact hComp n x hx

/-- `FAC⁰ ⊆ FTC⁰` directly via `Circuit.mapOp Unbounded.toExt`. -/
theorem fac0_subset_FTC0 : FuncClassSub FAC0 FTC0 := by
  intro p f hf
  rw [mem_FAC0_iff] at hf
  rw [mem_FTC0_iff]
  rcases hf with ⟨d, K, outLen, C, hU, hComp⟩
  let C' : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n) :=
    fun n => ⟨(C n).program.mapOp Unbounded.toExt, (C n).outputs⟩
  have hC'_eq : ∀ n, C' n = (C n).mapOp Unbounded.toExt := fun n => by
    dsimp only [C', Circuit.mapOp, Circuit.mapLines, Program.mapOp]
  have hKindEq : ∀ n g, tcGateKind C' n g = acGateKind C n g := fun n g => by
    rw [tcGateKind_eq_dite, acGateKind_eq_dite]
    dsimp only [C']
    by_cases hg : g < (C n).size
    · rw [dite_eq_left hg, dite_eq_left hg, program_lines_mapOp, Line.mapOp_op]; rfl
    · rw [dite_eq_right hg, dite_eq_right hg]
  have hArEq : ∀ n g, tcGateArity C' n g = acGateArity C n g := fun n g => by
    rw [tcGateArity_eq_dite, acGateArity_eq_dite]
    dsimp only [C']
    by_cases hg : g < (C n).size
    · rw [dite_eq_left hg, dite_eq_left hg, program_lines_mapOp, Line.mapOp_op]; rfl
    · rw [dite_eq_right hg, dite_eq_right hg]
  have hWireEq : ∀ n g a, tcGateWire C' n g a = acGateWire C n g a := fun n g a => by
    rw [tcGateWire_eq_dite, acGateWire_eq_dite]
    dsimp only [C']
    by_cases hg : g < (C n).size
    · rw [dite_eq_left hg, dite_eq_left hg, program_lines_mapOp]
      split_ifs
      · rfl
      · rename_i h1 h2; exact absurd h1 h2
      · rename_i h1 h2; exact absurd h2 h1
      · rfl
    · rw [dite_eq_right hg, dite_eq_right hg]
  refine ⟨d, K, outLen, C', ?_, fun n x hx => ?_⟩
  · exact
      { depth_le := fun n => by rw [hC'_eq]; simpa using hU.depth_le n
        size_le := fun n => by rw [hC'_eq]; simpa using hU.size_le n
        outLen_le := hU.outLen_le
        arity_le := fun n g => by
          dsimp only [C']
          rw [program_lines_mapOp, Line.mapOp_op]
          exact hU.arity_le n g
        dcl_outLen := hU.dcl_outLen
        dcl_gateKind := by simpa [hKindEq] using hU.dcl_gateKind
        dcl_gateArity := by simpa [hArEq] using hU.dcl_gateArity
        dcl_gateWire := by simpa [hWireEq] using hU.dcl_gateWire
        dcl_outWire := hU.dcl_outWire }
  · rw [hC'_eq, Circuit.eval_mapOp (I := Unbounded.interpretation)]
    exact hComp n x hx

/-! ### Part 6: Bit-Encoding Arithmetic Helpers and Projections in `LinearCircClass` -/

/-- Decoding a bitstring whose `j`-th bit is `y.testBit j` recovers `y` whenever `ell y ≤ m`. -/
theorem decodeBitsNat_testBit_eq {m y : ℕ} (hy : ell y ≤ m) :
    decodeBitsNat (fun j : Fin m => y.testBit j.val) = y := by
  rw [decodeBitsNat_eq_range]
  have hsum : ∑ j ∈ range m,
      (if h : j < m then (y.testBit j).toNat else 0) * 2 ^ j =
      ∑ j ∈ range m, bitFun y j * 2 ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dite_eq_left (Finset.mem_range.mp hj), bitFun_eq_testBit]
  rw [hsum]
  have hrec := sum_bitFun_mul_two_pow y
  rw [Finset.sum_subset (Finset.range_mono hy)] at hrec
  · exact hrec
  · intro j _ hj
    have hge : ell y ≤ j := by simp only [Finset.mem_range] at hj; omega
    simp [bitFun_eq_zero_of_ell_le hge]

/-- `encodeTupleBits n x` at index `i * n + j` (`j < n`) equals `(x i).testBit j`. -/
theorem encodeTupleBits_mul_add {p n : ℕ} (x : Fin p → ℕ) (i : Fin p) (j : Fin n) :
    encodeTupleBits n x ⟨i.val * n + j.val, by
      have hi := i.isLt; have hj := j.isLt; nlinarith⟩ = (x i).testBit j.val := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_le j.val |>.trans_lt j.isLt)
  rw [encodeTupleBits_eq_dite]
  rw [dite_eq_right hn]
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hn), Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [hdiv, hmod, Fin.eta]

/-- Any projection `x ↦ x i` belongs to `LinearCircClass σ I kindOf` (zero gates, depth `0`). -/
theorem proj_mem_LinearCircClass (σ : Signature) (I : Interpretation σ Bool) (kindOf : σ.Op → ℕ)
    {p : ℕ} (i : Fin p) :
    (fun x : Fin p → ℕ => x i) ∈ LinearCircClass σ I kindOf p := by
  let C : ∀ n, Circuit σ (p * n) n := fun n =>
    Circuit.wiring σ fun j : Fin n =>
      ⟨i.val * n + j.val, by have hi := i.isLt; have hj := j.isLt; nlinarith⟩
  refine ⟨0, p + 3, id, C, ?_, fun n x hx => ?_⟩
  · refine
      { depth_le := fun n => by simp [C]
        size_le := fun n => by
          simp only [C, Circuit.size_wiring, add_zero]
          have h1 : p * n + 3 ≤ (p + 3) * (n + 2) := by nlinarith
          have h2 : ∀ m, m + 3 ≤ 2 ^ (m + 2) := fun m => by
            induction m with
            | zero => decide
            | succ k ih => rw [pow_succ']; omega
          have h3 : (p + 3) * (n + 2) ≤ (n + 2) ^ (p + 2) * (n + 2) :=
            Nat.mul_le_mul_right _ ((h2 p).trans (Nat.pow_le_pow_left (by omega) _))
          rw [pow_succ]
          exact h1.trans h3
        outLen_le := fun n => by
          calc n ≤ n + 2 := by omega
            _ = (n + 2) ^ 1 := (pow_one _).symm
            _ ≤ (n + 2) ^ (p + 3) := Nat.pow_le_pow_right (by omega) (by omega)
        arity_le := fun n g => Fin.elim0 g
        cid_size := (ComputableInDegree.const (encIn := encNat) (encMid := encNat) 0).mono
        cid_outLen := ComputableInDegree.id'
        cid_gateKind := ((ComputableInDegree.const (encIn := encPair encNat encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun q => by
          simp [circGateKind, C]
        cid_gateArity := ((ComputableInDegree.const (encIn := encPair encNat encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun q => by
          simp [circGateArity, C]
        cid_gateWire := ((ComputableInDegree.const
            (encIn := encPair (encPair encNat encNat) encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun q => by
          simp [circGateWire, C]
        cid_outWire := ?_ }
    have hlt : ComputableInDegree (fun q : ℕ × ℕ => decide (q.1 < q.2))
        (encPair encNat encNat) encBool 1 0 := cid_natLt
    have hval : ComputableInDegree (fun q : ℕ × ℕ => i.val * q.2 + q.1)
        (encPair encNat encNat) encNat 1 1 :=
      (ComputableInDegree.natAdd.comp
        (((cid_constMul i.val).comp (ComputableInDegree.snd encNat encNat)).prod
          (ComputableInDegree.fst encNat encNat))).mono
    exact ((cid_ite hlt hval (ComputableInDegree.const 0)).mono).of_enc_eq fun ⟨j, n⟩ => by
      unfold circOutWire
      by_cases hj : j < n
      · simp [hj, C]
      · simp [hj]
  · simp only [C, Circuit.eval_wiring]
    have hbits : (encodeTupleBits n x ∘ fun j : Fin n =>
        (⟨i.val * n + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ : Fin (p * n))) =
        fun j : Fin n => (x i).testBit j.val :=
      funext fun j => encodeTupleBits_mul_add x i j
    rw [hbits]
    exact decodeBitsNat_testBit_eq ((ell_le_inputMaxEll x i).trans hx)

/-! ### Semantic Wire-Cast and Direct-Connection Projection Lemmas -/

@[simp] theorem wireCastLE_input {n g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (i : Fin n) :
    wireCastLE h (.input i) = .input i := rfl

@[simp] theorem wireCastLE_gate {n g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (j : Fin g₁) :
    wireCastLE (n := n) h (.gate j) = .gate ⟨j.val, lt_of_lt_of_le j.isLt h⟩ := rfl

theorem circGateKind_eq_dite {σ : Signature} (kindOf : σ.Op → ℕ) {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit σ (p * n) (outLen n)) (n g : ℕ) :
    circGateKind kindOf C n g =
      if h : g < (C n).size then kindOf ((C n).program.lines ⟨g, h⟩).op else 0 := rfl

theorem circGateArity_eq_dite {σ : Signature} {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit σ (p * n) (outLen n)) (n g : ℕ) :
    circGateArity C n g =
      if h : g < (C n).size then σ.Arity ((C n).program.lines ⟨g, h⟩).op else 0 := rfl

theorem circGateWire_eq_dite {σ : Signature} {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit σ (p * n) (outLen n)) (n g a : ℕ) :
    circGateWire C n g a =
      if hg : g < (C n).size then
        let line := (C n).program.lines ⟨g, hg⟩
        if ha : a < σ.Arity line.op then encodeWire (line.wires ⟨a, ha⟩) else 0
      else 0 := rfl

theorem circOutWire_eq_dite {σ : Signature} {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit σ (p * n) (outLen n)) (n j : ℕ) :
    circOutWire C n j =
      if hj : j < outLen n then encodeWire ((C n).outputs ⟨j, hj⟩) else 0 := rfl

end Papers.arxiv_2508_19392
