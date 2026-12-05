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

public import Papers.arxiv_2508_19392.UniformCircuits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closure of `LinearCircClass` (`LinearFAC0`, `LinearFTC0`) under Composition

Proves generically for any signature `σ` embedding `Unbounded.signature` along a meaning-preserving
homomorphism `φ : Unbounded.signature.Hom σ` (compatible with `kindOf : σ.Op → ℕ`) that
`LinearCircClass σ I kindOf` is closed under:
- multi-ary composition (`comp_mem_LinearCircClass`), using power-of-two padded intermediate widths
  `M n = 2 ^ (Kg * ell n + Kg)`;
Instantiating at `Unbounded.signature` and `Unbounded.extSignature` yields closure of both
`LinearFAC0` and `LinearFTC0` under multi-ary composition.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM

/-! ### Part 1: Straight-Line Program Structural Lemmas -/

/-- Every internal gate wire referenced by gate `g` of a `Cslib.Circuits.Program` has strictly
smaller index than `g`. -/
theorem program_lines_wire_lt {σ : Signature} {n s : ℕ} (prog : Program σ n s)
    (g : Fin s) (a : Fin (σ.Arity (prog.lines g).op)) (k : Fin s)
    (hw : (prog.lines g).wires a = .gate k) : k.val < g.val := by
  induction prog with
  | empty => exact Fin.elim0 g
  | @gate s' p line ih =>
    revert a k hw
    refine Fin.lastCases (fun a k hw => ?_) (fun j a k hw => ?_) g
    · have hL := Program.lines_gate_last p line
      generalize hpl : (p.gate line).lines (Fin.last s') = pl at a hw hL
      subst hL
      dsimp only [Line.mapWires, Wire.Renaming.castSucc] at a hw
      simp only [Function.comp_apply] at hw
      cases hw' : line.wires a with
      | input i => rw [hw'] at hw; cases hw
      | gate m =>
        rw [hw'] at hw
        cases hw
        exact m.isLt
    · have hL := Program.lines_gate_castSucc p line j
      generalize hpl : (p.gate line).lines j.castSucc = pl at a hw hL
      subst hL
      dsimp only [Line.mapWires, Wire.Renaming.castSucc] at a hw
      simp only [Function.comp_apply] at hw
      cases hw' : (p.lines j).wires a with
      | input i => rw [hw'] at hw; cases hw
      | gate m =>
        rw [hw'] at hw
        cases hw
        exact ih j a m hw'

private lemma interpret_eq_of_op_eq {σ : Signature} (I : Interpretation σ Bool)
    {op₁ op₂ : σ.Op} (hop : op₁ = op₂)
    {v₁ : Fin (σ.Arity op₁) → Bool} {v₂ : Fin (σ.Arity op₂) → Bool}
    (hv : ∀ a, v₁ a = v₂ (Fin.cast (congrArg σ.Arity hop) a)) :
    I op₁ v₁ = I op₂ v₂ := by
  cases hop; congr 1; funext a; exact hv a

/-- Transporting wires across an equality of `Line`s. -/
theorem line_wires_of_eq {σ : Signature} {N g : ℕ} {l₁ l₂ : Line σ N g}
    (h : l₁ = l₂) (a : Fin (σ.Arity l₁.op)) :
    l₁.wires a = l₂.wires (Fin.cast (congrArg σ.Arity (congrArg Line.op h)) a) := by
  subst h; rfl

/-- The depth of gate `g` in any `Program` equals the `Line.depth` of `prog.lines g` with respect
to `prog.wireDepths`. -/
theorem program_depths_eq {σ : Signature} {N S : ℕ} (prog : Program σ N S) (g : Fin S) :
    prog.depths g = (prog.lines g).depth prog.wireDepths := by
  induction prog with
  | empty => exact Fin.elim0 g
  | @gate s' q line ihq =>
    refine Fin.lastCases ?_ (fun j => ?_) g
    · rw [Program.lines_gate_last]
      simp only [Program.depths, Fin.lastCases_last, Line.depth, Line.mapWires_op,
        Line.mapWires_wires, Wire.Renaming.castSucc_apply]
      congr 1; refine congrArg (fun fn => Fin.foldl _ fn 0) ?_
      funext acc a
      cases line.wires a with
      | input _ => rfl
      | gate m => simp [Program.wireDepths, Program.depths]
    · rw [Program.lines_gate_castSucc]
      simp only [Program.depths, Fin.lastCases_castSucc]
      rw [ihq j]
      simp only [Line.depth, Line.mapWires_op, Line.mapWires_wires,
        Wire.Renaming.castSucc_apply]
      congr 1; refine congrArg (fun fn => Fin.foldl _ fn 0) ?_
      funext acc a
      cases (q.lines j).wires a with
      | input _ => rfl
      | gate m => simp [Program.wireDepths, Program.depths]

/-- Equivalence between `bitFun x j = 1` and `x.testBit j = true`. -/
theorem bitFun_eq_one_iff_testBit (x j : ℕ) : bitFun x j = 1 ↔ x.testBit j = true := by
  rw [bitFun_eq_testBit]
  cases x.testBit j <;> simp

/-- Extracting bit `r` of `decodeBitsNat v` recovers `v r` for `r < m` and `false` otherwise. -/
theorem decodeBitsNat_testBit {m : ℕ} (v : BitString m) (r : ℕ) :
    (decodeBitsNat v).testBit r = if hr : r < m then v ⟨r, hr⟩ else false := by
  have hrec := decodeBitsNat_eq_range v
  have haux : ∀ k, (∑ i ∈ range k,
      (if hi : i < m then (v ⟨i, hi⟩).toNat else 0) * 2 ^ i) < 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hle1 : (if hi : k < m then (v ⟨k, hi⟩).toNat else 0) ≤ 1 := by
        split_ifs with h
        · cases v ⟨k, h⟩ <;> decide
        · omega
      have hmul : (if hi : k < m then (v ⟨k, hi⟩).toNat else 0) * 2 ^ k ≤ 1 * 2 ^ k :=
        Nat.mul_le_mul_right _ hle1
      omega
  have hbf : bitFun (decodeBitsNat v) r = (if hr : r < m then v ⟨r, hr⟩ else false).toNat := by
    rw [hrec]
    by_cases hr : r < m
    · rw [dite_eq_left hr]
      have hsplit : ∑ i ∈ range m, (if hi : i < m then (v ⟨i, hi⟩).toNat else 0) * 2 ^ i =
          (∑ i ∈ range r, (if hi : i < m then (v ⟨i, hi⟩).toNat else 0) * 2 ^ i) +
            (v ⟨r, hr⟩).toNat * 2 ^ r +
            2 ^ (r + 1) * ∑ t ∈ range (m - (r + 1)),
              (if hi : r + 1 + t < m then (v ⟨r + 1 + t, hi⟩).toNat else 0) * 2 ^ t := by
        rw [show range m = range ((r + 1) + (m - (r + 1))) from congrArg range (by omega),
          Finset.sum_range_add, Finset.sum_range_succ, dite_eq_left hr, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => by rw [pow_add]; ring
      rw [bitFun, hsplit]
      set lo := ∑ i ∈ range r, (if hi : i < m then (v ⟨i, hi⟩).toNat else 0) * 2 ^ i
      set hi := ∑ t ∈ range (m - (r + 1)),
        (if hi : r + 1 + t < m then (v ⟨r + 1 + t, hi⟩).toNat else 0) * 2 ^ t
      have hrew : lo + (v ⟨r, hr⟩).toNat * 2 ^ r + 2 ^ (r + 1) * hi =
          lo + 2 ^ r * ((v ⟨r, hr⟩).toNat + 2 * hi) := by rw [pow_succ]; ring
      rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r), Nat.div_eq_of_lt (haux r),
        zero_add, Nat.add_mul_mod_self_left]
      cases v ⟨r, hr⟩ <;> rfl
    · rw [dite_eq_right hr]
      have hlt : decodeBitsNat v < 2 ^ r :=
        (hrec ▸ haux m).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [bitFun, ← hrec, Nat.div_eq_of_lt hlt]; rfl
  rw [bitFun_eq_testBit] at hbf
  rcases Bool.eq_false_or_eq_true ((decodeBitsNat v).testBit r) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (if hr : r < m then v ⟨r, hr⟩ else false) with h2 | h2 <;>
    simp_all

/-- Evaluate any `Wire n s` given input and gate valuations, tracking the wire depth upper bound
under a uniform additive shift `D`. -/
private lemma wireDepths_mkProgram_le {σ : Signature} {n S : ℕ}
    (f : ∀ g : Fin S, Line σ n g.val) (d : Fin S → ℕ)
    (hd : ∀ g : Fin S, (mkProgram S f).depths g ≤ d g) (w : Wire n S) :
    (mkProgram S f).wireDepths w ≤ Wire.elim (fun _ => 0) d w := by
  cases w with
  | input _ => exact le_rfl
  | gate g => exact hd g

/-- Depth of a copied sub-program embedded at gate offset `base`: if every input wire `i` of `p`
maps to a wire in `Q` of depth `≤ D` and every gate `k` of `p` maps to gate `base + k` of `Q`
with the same operation and remapped wires, then `(Q.depths (base + k)) ≤ D + p.depths k`. -/
theorem depths_mkProgram_subblock_le {σ : Signature} {n N S s : ℕ}
    (f : ∀ g : Fin S, Line σ N g.val) (p : Program σ n s)
    (base D : ℕ) (hbase : base + s ≤ S)
    (inMap : Fin n → Wire N base)
    (hInDep : ∀ i : Fin n, (mkProgram S f).wireDepths (wireCastLE (by omega) (inMap i)) ≤ D)
    (hLineOp : ∀ k : Fin s, (f ⟨base + k.val, by omega⟩).op = (p.lines k).op)
    (hLineInput : ∀ (k : Fin s) (a : Fin (σ.Arity (f ⟨base + k.val, by omega⟩).op)) (i : Fin n),
      (p.lines k).wires (Fin.cast (congrArg σ.Arity (hLineOp k)) a) = .input i →
      (f ⟨base + k.val, by omega⟩).wires a = wireCastLE (Nat.le_add_right base k.val) (inMap i))
    (hLineGate : ∀ (k : Fin s) (a : Fin (σ.Arity (f ⟨base + k.val, by omega⟩).op)) (m : Fin s),
      (p.lines k).wires (Fin.cast (congrArg σ.Arity (hLineOp k)) a) = .gate m →
      ∃ hlt : base + m.val < base + k.val,
        (f ⟨base + k.val, by omega⟩).wires a = .gate ⟨base + m.val, hlt⟩) :
    ∀ k : Fin s, (mkProgram S f).depths ⟨base + k.val, by omega⟩ ≤ D + p.depths k := by
  have hgen : ∀ (kv : ℕ) (k : Fin s), k.val = kv →
      (mkProgram S f).depths ⟨base + k.val, by omega⟩ ≤ D + p.depths k := by
    intro kv
    induction kv using Nat.strong_induction_on with
    | _ kv ih =>
      intro k hkv
      have hline := lines_mkProgram S f ⟨base + k.val, by omega⟩
      have hdep_eq := program_depths_eq (mkProgram S f) ⟨base + k.val, by omega⟩
      rw [hdep_eq, hline]
      simp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
      have hp_dep_pos : 0 < p.depths k := by
        clear hbase hdep_eq hline ih hkv hLineInput hLineGate hLineOp hInDep inMap
        induction p with
        | empty => exact Fin.elim0 k
        | gate q line ihq =>
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp [Program.depths, Line.depth]
          · simpa [Program.depths] using ihq j
      have hfold : Fin.foldl (σ.Arity (f ⟨base + k.val, by omega⟩).op)
          (fun acc a => max acc
            ((mkProgram S f).wireDepths
              (wireCastLE (Nat.le_of_lt (by omega : base + k.val < S))
                ((f ⟨base + k.val, by omega⟩).wires a)))) 0 ≤
          D + p.depths k - 1 := by
        refine foldl_max_le _ 0 _ (Nat.zero_le _) fun a => ?_
        cases hw : (p.lines k).wires (Fin.cast (congrArg σ.Arity (hLineOp k)) a) with
        | input i =>
          rw [hLineInput k a i hw]
          have hcast : wireCastLE (Nat.le_of_lt (by omega : base + k.val < S))
              (wireCastLE (Nat.le_add_right base k.val) (inMap i)) =
              wireCastLE (by omega) (inMap i) := wireCastLE_comp _ _ (inMap i)
          rw [hcast]
          have hi := hInDep i
          omega
        | gate m =>
          obtain ⟨hlt, hwire⟩ := hLineGate k a m hw
          rw [hwire]
          have hltm := program_lines_wire_lt p k (Fin.cast (congrArg σ.Arity (hLineOp k)) a) m hw
          have hwd := program_lines_wireDepth_lt p k (Fin.cast (congrArg σ.Arity (hLineOp k)) a)
          rw [hw] at hwd
          change p.depths m < p.depths k at hwd
          have hm := ih m.val (by omega) m rfl
          change (mkProgram S f).depths ⟨base + m.val, by omega⟩ ≤ D + p.depths k - 1
          omega
      omega
  intro k
  exact hgen k.val k rfl

/-- Semantic trace equality for a copied sub-program embedded at gate offset `base`. -/
theorem trace_mkProgram_subblock {σ : Signature} {n N S s : ℕ}
    (I : Interpretation σ Bool) (x : Fin N → Bool)
    (f : ∀ g : Fin S, Line σ N g.val) (p : Program σ n s)
    (base : ℕ) (hbase : base + s ≤ S)
    (inMap : Fin n → Wire N base)
    (inVals : Fin n → Bool)
    (hInVal : ∀ i : Fin n,
      (mkProgram S f).trace I x (wireCastLE (by omega) (inMap i)) = inVals i)
    (hLineOp : ∀ k : Fin s, (f ⟨base + k.val, by omega⟩).op = (p.lines k).op)
    (hLineInput : ∀ (k : Fin s) (a : Fin (σ.Arity (f ⟨base + k.val, by omega⟩).op)) (i : Fin n),
      (p.lines k).wires (Fin.cast (congrArg σ.Arity (hLineOp k)) a) = .input i →
      (f ⟨base + k.val, by omega⟩).wires a = wireCastLE (Nat.le_add_right base k.val) (inMap i))
    (hLineGate : ∀ (k : Fin s) (a : Fin (σ.Arity (f ⟨base + k.val, by omega⟩).op)) (m : Fin s),
      (p.lines k).wires (Fin.cast (congrArg σ.Arity (hLineOp k)) a) = .gate m →
      ∃ hlt : base + m.val < base + k.val,
        (f ⟨base + k.val, by omega⟩).wires a = .gate ⟨base + m.val, hlt⟩) :
    ∀ k : Fin s, (mkProgram S f).trace I x (.gate ⟨base + k.val, by omega⟩) =
      p.trace I inVals (.gate k) := by
  have hgen : ∀ (kv : ℕ) (k : Fin s), k.val = kv →
      (mkProgram S f).trace I x (.gate ⟨base + k.val, by omega⟩) =
        p.trace I inVals (.gate k) := by
    intro kv
    induction kv using Nat.strong_induction_on with
    | _ kv ih =>
      intro k hkv
      have hEqQ : (mkProgram S f).trace I x (.gate ⟨base + k.val, by omega⟩) =
          ((mkProgram S f).lines ⟨base + k.val, by omega⟩).eval I x
            ((mkProgram S f).eval I x) :=
        (Program.lines_eval (mkProgram S f) I x ⟨base + k.val, by omega⟩).symm
      have hEqP : p.trace I inVals (.gate k) = (p.lines k).eval I inVals (p.eval I inVals) :=
        (Program.lines_eval p I inVals k).symm
      rw [hEqQ, hEqP, lines_mkProgram, Line.eval, Line.eval]
      refine interpret_eq_of_op_eq I (hLineOp k) fun a => ?_
      change (mkProgram S f).trace I x
          (wireCastLE (Nat.le_of_lt (by omega : base + k.val < S))
            ((f ⟨base + k.val, by omega⟩).wires a)) =
        p.trace I inVals ((p.lines k).wires (Fin.cast (congrArg σ.Arity (hLineOp k)) a))
      cases hw : (p.lines k).wires (Fin.cast (congrArg σ.Arity (hLineOp k)) a) with
      | input i =>
        rw [hLineInput k a i hw]
        have hcast : wireCastLE (Nat.le_of_lt (by omega : base + k.val < S))
            (wireCastLE (Nat.le_add_right base k.val) (inMap i)) =
            wireCastLE (by omega) (inMap i) := wireCastLE_comp _ _ (inMap i)
        rw [hcast]
        exact hInVal i
      | gate m =>
        obtain ⟨hlt, hwire⟩ := hLineGate k a m hw
        rw [hwire]
        have hltm := program_lines_wire_lt p k (Fin.cast (congrArg σ.Arity (hLineOp k)) a) m hw
        exact ih m.val (by omega) m rfl
  intro k
  exact hgen k.val k rfl

/-- Helper: `encodeWire (wireCastLE h w) = encodeWire w` for remapped sub-program gate wires. -/
private lemma encodeWire_remap_eq {n N S base s : ℕ} (hbase : base + s ≤ S)
    (inMap : Fin n → Wire N base) (w : Wire n s) :
    encodeWire (match w with
      | .input i => wireCastLE (by omega : base ≤ S) (inMap i)
      | .gate m => (.gate ⟨base + m.val, by omega⟩ : Wire N S)) =
      if hw : encodeWire w < n then encodeWire (inMap ⟨encodeWire w, hw⟩)
      else N + base + (encodeWire w - n) := by
  cases w with
  | input i =>
    simp only [encodeWire_input, i.isLt, ↓reduceDIte, Fin.eta]
    exact encodeWire_wireCastLE (by omega) (inMap i)
  | gate m =>
    simp only [encodeWire_gate, show ¬(n +
      m.val < n) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    omega

/-- Helper: `encodeWire` of an input-preserving gate shift (`input i ↦ input i`,
`gate k ↦ gate (base + k)`). -/
private lemma encodeWire_shiftGate {N g S base : ℕ} (h : base + g ≤ S) (w : Wire N g) :
    encodeWire (match w with
      | .input i => (.input i : Wire N S)
      | .gate m => .gate ⟨base + m.val, by omega⟩) =
      if encodeWire w < N then encodeWire w else encodeWire w + base := by
  cases w with
  | input i => simp [i.isLt]
  | gate m => simp only [encodeWire_gate, show ¬(N +
    m.val < N) by omega, ↓reduceIte]; omega

/-- Helper: `ComputableInDegree` for a finite sum of `q` linear-time functions. -/
private theorem cid_finSum {α : Type} {encIn : α ↪ List Bool} {q : ℕ}
    (fs : Fin q → α → ℕ)
    (hfs : ∀ j : Fin q, ComputableInDegree (fs j) encIn encNat 1 1) (r : ℕ) :
    ComputableInDegree
      (fun a => ∑ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j => j.val < r), fs j a)
      encIn encNat 1 1 := by
  induction r with
  | zero =>
    exact ((ComputableInDegree.const (encIn := encIn) (encMid := encNat) 0).mono).of_enc_eq
      fun a => by simp
  | succ r ih =>
    by_cases hr : r < q
    · have hadd : ComputableInDegree (fun a =>
          (∑ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j => j.val < r), fs j a) +
            fs ⟨r, hr⟩ a) encIn encNat 1 1 :=
        (ComputableInDegree.natAdd.comp (ih.prod (hfs ⟨r, hr⟩))).mono
      refine hadd.of_enc_eq fun a => ?_
      congr 1
      have hfilt : (Finset.univ : Finset (Fin q)).filter (fun j => j.val < r + 1) =
          insert ⟨r, hr⟩ ((Finset.univ : Finset (Fin q)).filter (fun j => j.val < r)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp)]
      omega
    · refine ih.of_enc_eq fun a => ?_
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.isLt; omega

/-- Helper: `ComputableInDegree` for a finite `q`-way dispatch (`j ↦ F j a`, returning `defVal a`
for `j ≥ q`). -/
theorem cid_finDispatch {α : Type} {encIn : α ↪ List Bool} {q : ℕ}
    (idx : α → ℕ) (hIdx : ComputableInDegree idx encIn encNat 1 1)
    (fs : Fin q → α → ℕ) (hfs : ∀ j : Fin q, ComputableInDegree (fs j) encIn encNat 1 1)
    (defVal : α → ℕ) (hDef : ComputableInDegree defVal encIn encNat 1 1) :
    ComputableInDegree
      (fun a => if h : idx a < q then fs ⟨idx a, h⟩ a else defVal a)
      encIn encNat 1 1 := by
  have hgen : ∀ (r : ℕ) (hr : r ≤ q), ComputableInDegree
      (fun a => if h : idx a < r then fs ⟨idx a, lt_of_lt_of_le h hr⟩ a else defVal a)
      encIn encNat 1 1 := by
    intro r
    induction r with
    | zero =>
      intro _
      exact hDef.of_enc_eq fun a => by simp
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have heq : ComputableInDegree (fun a => decide (idx a = r)) encIn encBool 1 0 :=
        (cid_natEq.comp (hIdx.prod
          (ComputableInDegree.const (encIn := encIn) (encMid := encNat) r))).mono
      have hite := (cid_ite heq (hfs ⟨r, hr⟩) hprev).mono (d' := 1) (e' := 1)
      refine hite.of_enc_eq fun a => ?_
      congr 1
      by_cases h1 : idx a = r
      · rw [dite_eq_left (by omega), ite_eq_left (decide_eq_true h1)]
        congr 1; ext; exact h1
      · rw [ite_eq_right (by simp [h1])]
        by_cases h2 : idx a < r
        · rw [dite_eq_left (by omega), dite_eq_left h2]
        · rw [dite_eq_right (by omega), dite_eq_right h2]
  exact hgen q le_rfl

/-- Helper: bounded `q`-way interval dispatch returning `fs j a` when
`cut j a ≤ g a < cut (j + 1) a`. -/
private theorem cid_intervalDispatch {α : Type} {encIn : α ↪ List Bool} {q : ℕ}
    (g : α → ℕ) (hg : ComputableInDegree g encIn encNat 1 1)
    (cut : ℕ → α → ℕ) (hCut : ∀ r ≤ q, ComputableInDegree (cut r) encIn encNat 1 1)
    (hMono : ∀ r < q, ∀ a, cut r a ≤ cut (r + 1) a)
    (fs : Fin q → α → ℕ) (hfs : ∀ j : Fin q, ComputableInDegree (fs j) encIn encNat 1 1)
    (defVal : α → ℕ) (hDef : ComputableInDegree defVal encIn encNat 1 1) :
    ComputableInDegree
      (fun a =>
        if h : ∃ j : Fin q, cut j.val a ≤ g a ∧ g a < cut (j.val + 1) a then
          fs (Classical.choose h) a
        else defVal a)
      encIn encNat 1 1 := by
  have hcut_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → r₂ ≤ q → ∀ a, cut r₁ a ≤ cut r₂ a := by
    intro r₁ r₂ hle hq a
    induction hle with
    | refl => exact le_rfl
    | @step m hm ih => exact (ih (by omega)).trans (hMono m (by omega) a)
  have huniq : ∀ (a : α) (j₁ j₂ : Fin q),
      cut j₁.val a ≤ g a → g a < cut (j₁.val + 1) a →
      cut j₂.val a ≤ g a → g a < cut (j₂.val + 1) a → j₁ = j₂ := by
    intro a j₁ j₂ h1l h1u h2l h2u
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hcut_mono (show j₁.val + 1 ≤ j₂.val by omega) j₂.isLt.le a; omega
    · have := hcut_mono (show j₂.val + 1 ≤ j₁.val by omega) j₁.isLt.le a; omega
  have hgen : ∀ r ≤ q, ComputableInDegree
      (fun a =>
        if h : ∃ j : Fin q, j.val < r ∧ cut j.val a ≤ g a ∧ g a < cut (j.val + 1) a then
          fs (Classical.choose h) a
        else defVal a)
      encIn encNat 1 1 := by
    intro r
    induction r with
    | zero =>
      intro _
      exact hDef.of_enc_eq fun a => by simp
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hge : ComputableInDegree (fun a => decide (cut r a ≤ g a)) encIn encBool 1 0 :=
        (cid_natLe.comp ((hCut r (by omega)).prod hg)).mono
      have hlt : ComputableInDegree (fun a => decide (g a < cut (r + 1) a)) encIn encBool 1 0 :=
        (cid_natLt.comp (hg.prod (hCut (r + 1) hr))).mono
      have hin : ComputableInDegree
          (fun a => decide (cut r a ≤ g a) && decide (g a < cut (r + 1) a)) encIn encBool 1 0 :=
        (cid_boolAnd.comp (hge.prod hlt)).mono
      have hite := (cid_ite hin (hfs ⟨r, hr⟩) hprev).mono (d' := 1) (e' := 1)
      refine hite.of_enc_eq fun a => ?_
      congr 1
      by_cases hcur : cut r a ≤ g a ∧ g a < cut (r + 1) a
      · have hex : ∃ j : Fin q, j.val < r + 1 ∧ cut j.val a ≤ g a ∧ g a < cut (j.val + 1) a :=
          ⟨⟨r, hr⟩, by dsimp; omega, hcur.1, hcur.2⟩
        rw [dite_eq_left hex, ite_eq_left (by simp [hcur.1, hcur.2])]
        have hc := Classical.choose_spec hex
        have heq := huniq a (Classical.choose hex) ⟨r, hr⟩ hc.2.1 hc.2.2 hcur.1 hcur.2
        rw [heq]
      · rw [ite_eq_right (by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hcur)]
        by_cases hprev_ex : ∃ j : Fin q, j.val < r ∧ cut j.val a ≤ g a ∧ g a < cut (j.val + 1) a
        · have hex : ∃ j : Fin q, j.val < r + 1 ∧ cut j.val a ≤ g a ∧ g a < cut (j.val + 1) a := by
            rcases hprev_ex with ⟨j, hj, h1, h2⟩; exact ⟨j, by omega, h1, h2⟩
          rw [dite_eq_left hex, dite_eq_left hprev_ex]
          have hc1 := Classical.choose_spec hex
          have hc2 := Classical.choose_spec hprev_ex
          rw [huniq a _ _ hc1.2.1 hc1.2.2 hc2.2.1 hc2.2.2]
        · have hnex : ¬∃ j : Fin q, j.val < r + 1 ∧ cut j.val a ≤ g a ∧
              g a < cut (j.val + 1) a := by
            rintro ⟨j, hj, h1, h2⟩
            by_cases hjr : j.val = r
            · subst hjr; exact hcur ⟨h1, h2⟩
            · exact hprev_ex ⟨j, by omega, h1, h2⟩
          rw [dite_eq_right hnex, dite_eq_right hprev_ex]
  refine (hgen q le_rfl).of_enc_eq fun a => ?_
  congr 1
  by_cases hex : ∃ j : Fin q, cut j.val a ≤ g a ∧ g a < cut (j.val + 1) a
  · have hex' : ∃ j : Fin q, j.val < q ∧ cut j.val a ≤ g a ∧ g a < cut (j.val + 1) a := by
      rcases hex with ⟨j, h1, h2⟩; exact ⟨j, j.isLt, h1, h2⟩
    rw [dite_eq_left hex, dite_eq_left hex']
    have hc1 := Classical.choose_spec hex
    have hc2 := Classical.choose_spec hex'
    rw [huniq a _ _ hc1.1 hc1.2 hc2.2.1 hc2.2.2]
  · have hnex' : ¬∃ j : Fin q, j.val < q ∧ cut j.val a ≤ g a ∧ g a < cut (j.val + 1) a := by
      rintro ⟨j, _, h1, h2⟩; exact hex ⟨j, h1, h2⟩
    rw [dite_eq_right hex, dite_eq_right hnex']

/-! ### Part 2: Composition Closure of `LinearCircClass` -/

/-- `LinearCircClass σ I kindOf` is closed under multi-ary composition whenever `σ` embeds
`Unbounded.signature` along a meaning- and kind-preserving homomorphism `φ`. -/
theorem comp_mem_LinearCircClass {σ : Signature} {I : Interpretation σ Bool}
    (φ : Unbounded.signature.Hom σ) [hφ : φ.Preserves Unbounded.interpretation I]
    {kindOf : σ.Op → ℕ} (hKind : ∀ op, kindOf (φ op) = unboundedOpKind op)
    {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : f ∈ LinearCircClass σ I kindOf q)
    (hgs : ∀ j : Fin q, gs j ∈ LinearCircClass σ I kindOf p) :
    (fun x : Fin p → ℕ => f (fun j => gs j x)) ∈ LinearCircClass σ I kindOf p := by
  classical
  rcases hf with ⟨df, Kf, outLenF, Cf, hWf, hCompF⟩
  choose dg Kg outLenG Cg hWg hCompG using hgs
  set Kmax := Finset.univ.sup Kg
  set Dmax := max 1 (Finset.univ.sup dg)
  let M : ℕ → ℕ := fun n => 2 ^ (Kmax * ell n + Kmax)
  have hMpos : ∀ n, 0 < M n := fun n => Nat.two_pow_pos _
  have hOutG_le_M : ∀ (j : Fin q) (n : ℕ), outLenG j n ≤ M n := fun j n =>
    ((hWg j).outLen_le n).trans ((Nat.pow_le_pow_right (by omega)
      (Finset.le_sup (f := Kg) (Finset.mem_univ j))).trans (add_two_pow_le_powTwo_ell Kmax n))
  let base : ℕ → ℕ → ℕ := fun r n =>
    1 + ∑ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j => j.val < r), (Cg j n).size
  have hbase_zero : ∀ n, base 0 n = 1 := fun n => by simp [base]
  have hbase_succ : ∀ {r : ℕ} (hr : r < q) (n : ℕ),
      base (r + 1) n = base r n + (Cg ⟨r, hr⟩ n).size := fun {r} hr n => by
    dsimp only [base]
    have hfilt : (Finset.univ : Finset (Fin q)).filter (fun j => j.val < r + 1) =
        insert ⟨r, hr⟩ ((Finset.univ : Finset (Fin q)).filter (fun j => j.val < r)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]; omega
  have hbase_fin : ∀ (j : Fin q) (n : ℕ),
      base (j.val + 1) n = base j.val n + (Cg j n).size := fun j n => by
    simpa [Fin.eta] using hbase_succ j.isLt n
  have hbase_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ n, base r₁ n ≤ base r₂ n := by
    intro r₁ r₂ hle n
    dsimp only [base]
    have hsub : (Finset.univ : Finset (Fin q)).filter (fun j => j.val < r₁) ⊆
        (Finset.univ : Finset (Fin q)).filter (fun j => j.val < r₂) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    have := Finset.sum_le_sum_of_subset hsub (f := fun j : Fin q => (Cg j n).size)
    omega
  have hbase_pos : ∀ r n, 1 ≤ base r n := fun r n => by dsimp [base]; omega
  let baseF : ℕ → ℕ := fun n => base q n
  let S : ℕ → ℕ := fun n => baseF n + (Cf (M n)).size
  let outLen : ℕ → ℕ := fun n => outLenF (M n)
  -- Wire map for `Cf (M n)` inputs into `[0, baseF n)`.
  let inMapF : ∀ n, Fin (q * M n) → Wire (p * n) (baseF n) := fun n idx =>
    let j : Fin q := ⟨idx.val / M n, (Nat.div_lt_iff_lt_mul (hMpos n)).mpr idx.isLt⟩
    let b := idx.val % M n
    if hb : b < outLenG j n then
      match (Cg j n).outputs ⟨b, hb⟩ with
      | .input i => .input i
      | .gate m => .gate ⟨base j.val n + m.val, by
          have h1 := hbase_fin j n
          have h2 := hbase_mono (show j.val + 1 ≤ q by omega) n
          have hm := m.isLt
          change base j.val n + m.val < base q n; omega⟩
    else .gate ⟨0, hbase_pos q n⟩
  -- Uniqueness of interval `base j n ≤ g < base (j+1) n`.
  have hblock_uniq : ∀ (n g : ℕ) (j₁ j₂ : Fin q),
      base j₁.val n ≤ g → g < base (j₁.val + 1) n →
      base j₂.val n ≤ g → g < base (j₂.val + 1) n → j₁ = j₂ := by
    intro n g j₁ j₂ h1l h1u h2l h2u
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hbase_mono (show j₁.val + 1 ≤ j₂.val by omega) n; omega
    · have := hbase_mono (show j₂.val + 1 ≤ j₁.val by omega) n; omega
  have hblock_ex : ∀ (n g : ℕ), 1 ≤ g → g < baseF n →
      ∃ j : Fin q, base j.val n ≤ g ∧ g < base (j.val + 1) n := by
    intro n g hg1 hlt
    have haux : ∀ r ≤ q, g < base r n →
        ∃ j : Fin q, base j.val n ≤ g ∧ g < base (j.val + 1) n := by
      intro r
      induction r with
      | zero => intro _ h0; rw [hbase_zero] at h0; omega
      | succ r ih =>
        intro hr hlt'
        by_cases hle : base r n ≤ g
        · exact ⟨⟨r, hr⟩, hle, hlt'⟩
        · exact ih (by omega) (by omega)
    exact haux q le_rfl hlt
  -- Gate lines of `C_comp n`.
  let linesF : ∀ n (g : Fin (S n)), Line σ (p * n) g.val := fun n g =>
    if hg0 : g.val = 0 then
      ⟨φ (.or 0), fun a => Fin.elim0 (Fin.cast (φ.arity_eq (.or 0)) a)⟩
    else if hgB : g.val < baseF n then
      let hex := hblock_ex n g.val (by omega) hgB
      let j := Classical.choose hex
      let hspec := Classical.choose_spec hex
      let k : Fin (Cg j n).size := ⟨g.val - base j.val n, by
        have h1 := hbase_fin j n
        have h2 : base j.val n ≤ g.val := hspec.1
        have h3 : g.val < base (j.val + 1) n := hspec.2
        omega⟩
      let line := (Cg j n).program.lines k
      ⟨line.op, fun a =>
        match hw : line.wires a with
        | .input i => .input i
        | .gate m => .gate ⟨base j.val n + m.val, by
            have hlt := program_lines_wire_lt (Cg j n).program k a m hw
            have h2 : base j.val n ≤ g.val := hspec.1
            dsimp [k] at hlt; omega⟩⟩
    else
      let k : Fin (Cf (M n)).size := ⟨g.val - baseF n, by have hg := g.isLt; dsimp [S] at hg; omega⟩
      let line := (Cf (M n)).program.lines k
      ⟨line.op, fun a =>
        match hw : line.wires a with
        | .input idx => wireCastLE (by omega) (inMapF n idx)
        | .gate m => .gate ⟨baseF n + m.val, by
            have hlt := program_lines_wire_lt (Cf (M n)).program k a m hw
            dsimp [k] at hlt; omega⟩⟩
  let outsF : ∀ n, Fin (outLen n) → Wire (p * n) (S n) := fun n j =>
    match (Cf (M n)).outputs j with
    | .input idx => wireCastLE (by dsimp [S]; omega) (inMapF n idx)
    | .gate m => .gate ⟨baseF n + m.val, by dsimp [S]; omega⟩
  let C : ∀ n, Circuit σ (p * n) (outLen n) := fun n => ⟨mkProgram (S n) (linesF n), outsF n⟩
  -- Semantic + depth verification for each `n`.
  have hGate0_val : ∀ n (x : BitString (p * n)),
      (mkProgram (S n) (linesF n)).trace I x
        (.gate ⟨0, by have := hbase_pos q n; change 0 < base q n + (Cf (M n)).size; omega⟩)
        = false := by
    intro n x
    change (mkProgram (S n) (linesF n)).eval I x ⟨0, _⟩ = false
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    dsimp only [Line.mapWires, linesF]
    rw [dite_eq_left rfl]
    dsimp only
    have hv : ∀ v : Fin (σ.Arity (φ (.or 0))) → Bool, I (φ (.or 0)) v = false := fun v => by
      have h : v = fun a =>
          (Fin.elim0 : Fin (Unbounded.signature.Arity (.or 0)) → Bool)
            (Fin.cast (φ.arity_eq (.or 0)) a) :=
        funext fun a => Fin.elim0 (Fin.cast (φ.arity_eq (.or 0)) a)
      rw [h]
      exact (hφ.interpret_eq (.or 0) Fin.elim0).trans (by simp)
    exact hv _
  have hGate0_dep : ∀ n,
      (mkProgram (S n) (linesF n)).depths
        ⟨0, by have := hbase_pos q n; change 0 < base q n + (Cf (M n)).size; omega⟩ ≤ 1 := by
    intro n
    have h0 := depths_mkProgram_le (S n) (linesF n)
      (fun g => if g.val = 0 then 1 else g.val + 1) (fun g => by
        refine ⟨by split_ifs <;> omega, fun a => ?_⟩
        by_cases hg0 : g.val = 0
        · simp only [linesF, hg0, ↓reduceDIte] at a
          exact Fin.elim0 (Fin.cast (φ.arity_eq (.or 0)) a)
        · simp only [hg0, ↓reduceIte]
          cases hw : (linesF n g).wires a with
          | input _ => simp
          | gate j =>
            simp only [Wire.elim_gate]
            split_ifs <;> omega)
      ⟨0, by have := hbase_pos q n; change 0 < base q n + (Cf (M n)).size; omega⟩
    simpa using h0
  -- Subblock trace and depth for each `Cg j n`.
  have hCg_sub : ∀ (n : ℕ) (j : Fin q) (x : BitString (p * n)),
      (∀ k : Fin (Cg j n).size,
        (mkProgram (S n) (linesF n)).trace I x
          (.gate ⟨base j.val n + k.val, by
            have := hbase_fin j n; have := hbase_mono (show j.val + 1 ≤ q by omega) n
            change base j.val n + k.val < base q n + (Cf (M n)).size; omega⟩) =
        (Cg j n).program.trace I x (.gate k)) ∧
      (∀ k : Fin (Cg j n).size,
        (mkProgram (S n) (linesF n)).depths
          ⟨base j.val n + k.val, by
            have := hbase_fin j n; have := hbase_mono (show j.val + 1 ≤ q by omega) n
            change base j.val n + k.val < base q n + (Cf (M n)).size; omega⟩ ≤
        0 + (Cg j n).program.depths k) := by
    intro n j x
    have hbj_le : base j.val n + (Cg j n).size ≤ S n := by
      have := hbase_fin j n; have := hbase_mono (show j.val + 1 ≤ q by omega) n
      change base j.val n + (Cg j n).size ≤ base q n + (Cf (M n)).size; omega
    have hline_match : ∀ k : Fin (Cg j n).size,
        linesF n ⟨base j.val n + k.val, by omega⟩ =
          ⟨((Cg j n).program.lines k).op, fun a =>
            match hw : ((Cg j n).program.lines k).wires a with
            | .input i => wireCastLE (Nat.le_add_right (base j.val n) k.val)
                (.input i : Wire (p * n) (base j.val n))
            | .gate m => .gate ⟨base j.val n + m.val,
                Nat.add_lt_add_left (program_lines_wire_lt (Cg j n).program k a m hw) _⟩⟩ := by
      intro k
      have hg0 : ¬(base j.val n + k.val = 0) := by have := hbase_pos j.val n; omega
      have hgB : base j.val n + k.val < baseF n := by
        have := hbase_fin j n; have := hbase_mono (show j.val + 1 ≤ q by omega) n
        change base j.val n + k.val < base q n; omega
      dsimp only [linesF]
      rw [dite_eq_right hg0, dite_eq_left hgB]
      set hex := hblock_ex n (base j.val n + k.val) (by omega) hgB
      have hj_eq : Classical.choose hex = j :=
        hblock_uniq n (base j.val n + k.val) (Classical.choose hex) j
          (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
          (by omega) (by rw [hbase_fin j n]; have := k.isLt; omega)
      have hstep : ∀ (j' : Fin q)
          (h1 : base j'.val n ≤ base j.val n + k.val)
          (h2 : base j.val n + k.val < base (j'.val + 1) n),
          j' = j →
          (let k' : Fin (Cg j' n).size := ⟨base j.val n + k.val - base j'.val n, by
              have := hbase_fin j' n; omega⟩
           let line := (Cg j' n).program.lines k'
           (⟨line.op, fun a =>
              match hw : line.wires a with
              | .input i => .input i
              | .gate m => .gate ⟨base j'.val n + m.val, by
                  have hlt := program_lines_wire_lt (Cg j' n).program k' a m hw
                  dsimp [k'] at hlt; omega⟩⟩ : Line σ (p * n) (base j.val n + k.val))) =
            ⟨((Cg j n).program.lines k).op, fun a =>
              match hw : ((Cg j n).program.lines k).wires a with
              | .input i => wireCastLE (Nat.le_add_right (base j.val n) k.val)
                  (.input i : Wire (p * n) (base j.val n))
              | .gate m => .gate ⟨base j.val n + m.val,
                  Nat.add_lt_add_left (program_lines_wire_lt (Cg j n).program k a m hw) _⟩⟩ := by
        intro j' h1 h2 hj'
        subst hj'
        have hk' : (⟨base j'.val n + k.val - base j'.val n, by
            have := hbase_fin j' n; omega⟩ : Fin (Cg j' n).size) = k := by ext; simp
        have hfin : ∀ (k' : Fin (Cg j' n).size) (hk'' : k' = k),
            (⟨((Cg j' n).program.lines k').op, fun a =>
              match hw : ((Cg j' n).program.lines k').wires a with
              | .input i => .input i
              | .gate m => .gate ⟨base j'.val n + m.val, by
                  have hlt := program_lines_wire_lt (Cg j' n).program k' a m hw
                  have := congrArg Fin.val hk''; omega⟩⟩ : Line σ (p * n) (base j'.val n + k.val)) =
            ⟨((Cg j' n).program.lines k).op, fun a =>
              match hw : ((Cg j' n).program.lines k).wires a with
              | .input i => wireCastLE (Nat.le_add_right (base j'.val n) k.val)
                  (.input i : Wire (p * n) (base j'.val n))
              | .gate m => .gate ⟨base j'.val n + m.val,
                  Nat.add_lt_add_left (program_lines_wire_lt (Cg j' n).program k a m hw) _⟩⟩ := by
          intro k' hk''
          subst hk''
          ext
          · rfl
          · rename_i a
            cases ((Cg j' n).program.lines k').wires a <;> rfl
        exact hfin _ hk'
      exact hstep (Classical.choose hex) (Classical.choose_spec hex).1
        (Classical.choose_spec hex).2 hj_eq
    have hop : ∀ k : Fin (Cg j n).size,
        (linesF n ⟨base j.val n + k.val, by omega⟩).op = ((Cg j n).program.lines k).op := fun k =>
      congrArg Line.op (hline_match k)
    have hIn : ∀ (k : Fin (Cg j n).size)
        (a : Fin (σ.Arity (linesF n ⟨base j.val n + k.val, by omega⟩).op)) (i : Fin (p * n)),
        ((Cg j n).program.lines k).wires (Fin.cast (congrArg σ.Arity (hop k)) a) = .input i →
        (linesF n ⟨base j.val n + k.val, by omega⟩).wires a =
          wireCastLE (Nat.le_add_right (base j.val n) k.val)
            (.input i : Wire (p * n) (base j.val n)) := fun k a i hw => by
      have h := line_wires_of_eq (hline_match k) a
      dsimp only at h
      split at h
      · rename_i i' hw'; rw [hw] at hw'; cases hw'; exact h
      · rename_i m' hw'; rw [hw] at hw'; cases hw'
    have hGt : ∀ (k : Fin (Cg j n).size)
        (a : Fin (σ.Arity (linesF n ⟨base j.val n + k.val, by omega⟩).op)) (m : Fin (Cg j n).size),
        ((Cg j n).program.lines k).wires (Fin.cast (congrArg σ.Arity (hop k)) a) = .gate m →
        ∃ hlt : base j.val n + m.val < base j.val n + k.val,
          (linesF n ⟨base j.val n + k.val, by omega⟩).wires a =
            .gate ⟨base j.val n + m.val, hlt⟩ := fun k a m hw => by
      have h := line_wires_of_eq (hline_match k) a
      dsimp only at h
      split at h
      · rename_i i' hw'; rw [hw] at hw'; cases hw'
      · rename_i m' hw'; rw [hw] at hw'; cases hw'; exact ⟨_, h⟩
    exact ⟨trace_mkProgram_subblock I x (linesF n) (Cg j n).program (base j.val n) hbj_le
        Wire.input x (fun _ => rfl) hop hIn hGt,
      depths_mkProgram_subblock_le (linesF n) (Cg j n).program (base j.val n) 0 hbj_le
        Wire.input (fun _ => le_rfl) hop hIn hGt⟩
  -- Depth & trace of `inMapF n idx`.
  have hInMapF_dep : ∀ (n : ℕ) (idx : Fin (q * M n)),
      (mkProgram (S n) (linesF n)).wireDepths (wireCastLE (by dsimp [S]; omega) (inMapF n idx)) ≤
        Dmax := by
    intro n idx
    dsimp only [inMapF]
    set j : Fin q := ⟨idx.val / M n, (Nat.div_lt_iff_lt_mul (hMpos n)).mpr idx.isLt⟩
    by_cases hb : idx.val % M n < outLenG j n
    · rw [dite_eq_left hb]
      cases ho : (Cg j n).outputs ⟨idx.val % M n, hb⟩ with
      | input i => exact Nat.zero_le _
      | gate m =>
        have hsub := (hCg_sub n j (fun _ => false)).2 m
        have houtd : (Cg j n).program.depths m ≤ (Cg j n).depth := by
          have := circuit_outputDepth_le_depth (Cg j n) ⟨idx.val % M n, hb⟩
          simpa [circuit_outputDepths_apply, Program.wireDepths, ho] using this
        have hdj : (Cg j n).depth ≤ Dmax :=
          ((hWg j).depth_le n).trans ((Finset.le_sup (f := dg) (Finset.mem_univ j)).trans
            (le_max_right 1 _))
        change (mkProgram (S n) (linesF n)).depths ⟨base j.val n + m.val, _⟩ ≤ Dmax
        omega
    · rw [dite_eq_right hb]
      exact (hGate0_dep n).trans (le_max_left 1 _)
  -- Subblock lines match for `Cf (M n)`.
  have hCf_match : ∀ (n : ℕ) (k : Fin (Cf (M n)).size),
      linesF n ⟨baseF n + k.val, by dsimp [S]; omega⟩ =
        ⟨((Cf (M n)).program.lines k).op, fun a =>
          match hw : ((Cf (M n)).program.lines k).wires a with
          | .input idx => wireCastLE (Nat.le_add_right (baseF n) k.val) (inMapF n idx)
          | .gate m => .gate ⟨baseF n + m.val,
              Nat.add_lt_add_left (program_lines_wire_lt (Cf (M n)).program k a m hw) _⟩⟩ := by
    intro n k
    have hg0 : ¬(baseF n + k.val = 0) := by have := hbase_pos q n; dsimp [baseF]; omega
    have hgB : ¬(baseF n + k.val < baseF n) := by omega
    dsimp only [linesF]
    rw [dite_eq_right hg0, dite_eq_right hgB]
    have hk : (⟨baseF n + k.val - baseF n, by omega⟩ : Fin (Cf (M n)).size) = k := by
      ext; simp
    have hfin : ∀ (k' : Fin (Cf (M n)).size) (hk' : k' = k),
        (⟨((Cf (M n)).program.lines k').op, fun a =>
          match hw : ((Cf (M n)).program.lines k').wires a with
          | .input idx => wireCastLE (by omega) (inMapF n idx)
          | .gate m => .gate ⟨baseF n + m.val, by
              have hlt := program_lines_wire_lt (Cf (M n)).program k' a m hw
              have := congrArg Fin.val hk'; omega⟩⟩ : Line σ (p * n) (baseF n + k.val)) =
        ⟨((Cf (M n)).program.lines k).op, fun a =>
          match hw : ((Cf (M n)).program.lines k).wires a with
          | .input idx => wireCastLE (Nat.le_add_right (baseF n) k.val) (inMapF n idx)
          | .gate m => .gate ⟨baseF n + m.val,
              Nat.add_lt_add_left (program_lines_wire_lt (Cf (M n)).program k a m hw) _⟩⟩ := by
      intro k' hk'
      subst hk'
      rfl
    exact hfin _ hk
  have hCf_op : ∀ (n : ℕ) (k : Fin (Cf (M n)).size),
      (linesF n ⟨baseF n + k.val, by dsimp [S]; omega⟩).op = ((Cf (M n)).program.lines k).op :=
    fun n k => congrArg Line.op (hCf_match n k)
  have hCf_in : ∀ (n : ℕ) (k : Fin (Cf (M n)).size)
      (a : Fin (σ.Arity (linesF n ⟨baseF n + k.val, by dsimp [S]; omega⟩).op))
      (idx : Fin (q * M n)),
      ((Cf (M n)).program.lines k).wires (Fin.cast (congrArg σ.Arity (hCf_op n k)) a) =
        .input idx →
      (linesF n ⟨baseF n + k.val, by dsimp [S]; omega⟩).wires a =
        wireCastLE (Nat.le_add_right (baseF n) k.val) (inMapF n idx) := fun n k a idx hw => by
    have h := line_wires_of_eq (hCf_match n k) a
    dsimp only at h
    split at h
    · rename_i idx' hw'; rw [hw] at hw'; cases hw'; exact h
    · rename_i m' hw'; rw [hw] at hw'; cases hw'
  have hCf_gate : ∀ (n : ℕ) (k : Fin (Cf (M n)).size)
      (a : Fin (σ.Arity (linesF n ⟨baseF n + k.val, by dsimp [S]; omega⟩).op))
      (m : Fin (Cf (M n)).size),
      ((Cf (M n)).program.lines k).wires (Fin.cast (congrArg σ.Arity (hCf_op n k)) a) = .gate m →
      ∃ hlt : baseF n + m.val < baseF n + k.val,
        (linesF n ⟨baseF n + k.val, by dsimp [S]; omega⟩).wires a =
          .gate ⟨baseF n + m.val, hlt⟩ := fun n k a m hw => by
    have h := line_wires_of_eq (hCf_match n k) a
    dsimp only at h
    split at h
    · rename_i idx' hw'; rw [hw] at hw'; cases hw'
    · rename_i m' hw'; rw [hw] at hw'; cases hw'; exact ⟨_, h⟩
  -- Polynomial bound exponent `K'`.
  set K' := (3 * Kmax + 2) * Kf + Kmax + p + q + 6
  have hM_le_pow : ∀ n, M n + 2 ≤ (n + 2) ^ (3 * Kmax + 2) := fun n => by
    have h1 := powTwo_mul_ell_le_pow Kmax Kmax n
    have h2 : M n ≤ (n + 2) ^ (3 * Kmax) := by
      simpa only [M, show 2 * Kmax + Kmax = 3 * Kmax by omega] using h1
    have hp1 : 1 ≤ (n + 2) ^ (3 * Kmax) := Nat.one_le_pow _ _ (by omega)
    have hsq : 4 ≤ (n + 2) ^ 2 := by rw [pow_two]; nlinarith
    have h3 : (n + 2) ^ (3 * Kmax) + 2 ≤ (n + 2) ^ (3 * Kmax) * (n + 2) ^ 2 := by nlinarith
    rw [pow_add]
    omega
  have hCf_poly : ∀ n, q * M n + (Cf (M n)).size + 3 ≤ (n + 2) ^ ((3 * Kmax + 2) * Kf) := fun n =>
    ((hWf.size_le (M n)).trans (Nat.pow_le_pow_left (hM_le_pow n) Kf)).trans
      (by rw [← pow_mul])
  have hOutLen_poly : ∀ n, outLen n ≤ (n + 2) ^ K' := fun n =>
    ((hWf.outLen_le (M n)).trans (Nat.pow_le_pow_left (hM_le_pow n) Kf)).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have hSize_poly : ∀ n, p * n + S n + 3 ≤ (n + 2) ^ K' := fun n => by
    have hbase_le : baseF n ≤ 1 + q * (n + 2) ^ Kmax := by
      dsimp only [baseF, base]
      have hsum : ∑ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j => j.val < q),
          (Cg j n).size ≤ ∑ _j : Fin q, (n + 2) ^ Kmax := by
        refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        have hs : (Cg j n).size ≤ (n + 2) ^ Kg j := by have := (hWg j).size_le n; omega
        have hk : (n + 2) ^ Kg j ≤ (n + 2) ^ Kmax :=
          Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega)
            (Finset.le_sup (f := Kg) (Finset.mem_univ j))
        exact hs.trans hk
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega
    have hcf := hCf_poly n
    have hpq : p + q + 6 ≤ 2 ^ (p + q + 5) := by
      clear hbase_le hcf hOutLen_poly hCf_poly hM_le_pow
      generalize p + q = m
      induction m with
      | zero => decide
      | succ m ih =>
        rw [pow_succ']
        have : 1 ≤ 2 ^ (m + 5) := Nat.one_le_pow _ _ (by decide)
        omega
    have h1 : p * n + S n + 3 ≤ (p + q + 6) * (n + 2) ^ ((3 * Kmax + 2) * Kf + Kmax + 1) := by
      have hp1 : 1 ≤ (n + 2) ^ ((3 * Kmax + 2) * Kf) := Nat.one_le_pow _ _ (by omega)
      have hp2 : 1 ≤ (n + 2) ^ Kmax := Nat.one_le_pow _ _ (by omega)
      have hp3 : (n + 2) ^ ((3 * Kmax + 2) * Kf) ≤
          (n + 2) ^ ((3 * Kmax + 2) * Kf + Kmax + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp4 : (n + 2) ^ Kmax ≤ (n + 2) ^ ((3 * Kmax + 2) * Kf + Kmax + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp5 : n ≤ (n + 2) ^ ((3 * Kmax + 2) * Kf + Kmax + 1) :=
        (show n ≤ (n + 2) ^ 1 by simp).trans (Nat.pow_le_pow_right (by omega) (by omega))
      dsimp only [S]
      nlinarith
    have h2 : (p + q + 6) * (n + 2) ^ ((3 * Kmax + 2) * Kf + Kmax + 1) ≤ (n + 2) ^ K' := by
      have hpow : p + q + 6 ≤ (n + 2) ^ (p + q + 5) :=
        hpq.trans (Nat.pow_le_pow_left (by omega) _)
      calc (p + q + 6) * (n + 2) ^ ((3 * Kmax + 2) * Kf + Kmax + 1)
          ≤ (n + 2) ^ (p + q + 5) * (n + 2) ^ ((3 * Kmax + 2) * Kf + Kmax + 1) :=
            Nat.mul_le_mul_right _ hpow
        _ = (n + 2) ^ K' := by rw [← pow_add]; congr 1; dsimp [K']; omega
    exact h1.trans h2
  -- Linear-time DCL witnesses for `C`.
  have cid_M : ComputableInDegree M encNat encNat 1 1 := cid_powTwoMulEll Kmax Kmax
  have cid_base : ∀ r ≤ q, ComputableInDegree (base r) encNat encNat 1 1 := fun r _ =>
    (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod
      (cid_finSum (fun j n => (Cg j n).size) (fun j => (hWg j).cid_size) r))).mono
  have cid_baseF : ComputableInDegree baseF encNat encNat 1 1 := cid_base q le_rfl
  have cid_S : ComputableInDegree S encNat encNat 1 1 :=
    (ComputableInDegree.natAdd.comp (cid_baseF.prod (hWf.cid_size.comp cid_M))).mono
  have cid_outLen : ComputableInDegree outLen encNat encNat 1 1 :=
    (hWf.cid_outLen.comp cid_M).mono
  have cid_inMapF : ComputableInDegree (fun a : ℕ × ℕ =>
      if h : a.1 < q * M a.2 then encodeWire (inMapF a.2 ⟨a.1, h⟩) else 0)
      (encPair encNat encNat) encNat 1 1 := by
    have ha : ComputableInDegree (fun a : ℕ × ℕ => a.1) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.fst encNat encNat
    have hn : ComputableInDegree (fun a : ℕ × ℕ => a.2) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.snd encNat encNat
    have hqM : ComputableInDegree (fun a : ℕ × ℕ => q * M a.2) (encPair encNat encNat) encNat 1 1 :=
      (((cid_constMul q).comp cid_M).comp hn).mono
    have hj : ComputableInDegree (fun a : ℕ × ℕ => a.1 / M a.2)
      (encPair encNat encNat) encNat 1 1 :=
      cid_divByPowTwoMulEll Kmax Kmax
    have hb : ComputableInDegree (fun a : ℕ × ℕ => a.1 % M a.2)
      (encPair encNat encNat) encNat 1 1 :=
      cid_modByPowTwoMulEll Kmax Kmax
    have hpn : ComputableInDegree (fun a : ℕ × ℕ => p * a.2) (encPair encNat encNat) encNat 1 1 :=
      ((cid_constMul p).comp hn).mono
    have hbr : ∀ j : Fin q, ComputableInDegree (fun a : ℕ × ℕ =>
        if a.1 % M a.2 < outLenG j a.2 then
          let w := circOutWire (Cg j) a.2 (a.1 % M a.2)
          if w < p * a.2 then w else w + base j.val a.2
        else p * a.2 + 0) (encPair encNat encNat) encNat 1 1 := fun j => by
      have hout := ((hWg j).cid_outWire.comp (hb.prod hn)).mono (d' := 1) (e' := 1)
      have hcond : ComputableInDegree (fun a : ℕ × ℕ => decide (a.1 % M a.2 < outLenG j a.2))
          (encPair encNat encNat) encBool 1 0 :=
        (cid_natLt.comp (hb.prod ((hWg j).cid_outLen.comp hn))).mono
      have hwlt : ComputableInDegree
          (fun a : ℕ × ℕ => decide (circOutWire (Cg j) a.2 (a.1 % M a.2) < p * a.2))
          (encPair encNat encNat) encBool 1 0 :=
        (cid_natLt.comp (hout.prod hpn)).mono
      have hshift : ComputableInDegree
          (fun a : ℕ × ℕ => circOutWire (Cg j) a.2 (a.1 % M a.2) + base j.val a.2)
          (encPair encNat encNat) encNat 1 1 :=
        (ComputableInDegree.natAdd.comp (hout.prod ((cid_base j.val j.isLt.le).comp hn))).mono
      have hzeroW : ComputableInDegree (fun a : ℕ × ℕ => p * a.2 + 0)
          (encPair encNat encNat) encNat 1 1 :=
        (ComputableInDegree.natAdd.comp (hpn.prod (ComputableInDegree.const 0))).mono
      exact ((cid_ite hcond (cid_ite hwlt hout hshift) hzeroW).mono (d' := 1) (e' := 1)).of_enc_eq
        fun x => by
          congr 1; dsimp only [Function.comp_apply]
          by_cases h1 : x.1 % M x.2 < outLenG j x.2
          · rw [ite_eq_left h1, ite_eq_left (decide_eq_true h1)]
            by_cases h2 : circOutWire (Cg j) x.2 (x.1 % M x.2) < p * x.2
            · rw [ite_eq_left h2, ite_eq_left (decide_eq_true h2)]
            · rw [ite_eq_right h2, ite_eq_right (by simp [h2])]
          · rw [ite_eq_right h1, ite_eq_right (by simp [h1])]
    have hdisp := cid_finDispatch (fun a : ℕ × ℕ => a.1 / M a.2) hj _ hbr (fun _ => 0)
      ((ComputableInDegree.const (encIn := encPair encNat encNat) (encMid := encNat) 0).mono
        (d' := 1) (e' := 1))
    have hltqM : ComputableInDegree (fun a : ℕ × ℕ => decide (a.1 < q * M a.2))
        (encPair encNat encNat) encBool 1 0 :=
      (cid_natLt.comp (ha.prod hqM)).mono
    refine (cid_ite hltqM hdisp (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨w, n⟩ => ?_
    congr 1
    by_cases hw : w < q * M n
    · have hjlt : w / M n < q := (Nat.div_lt_iff_lt_mul (hMpos n)).mpr hw
      rw [dite_eq_left hw, ite_eq_left (decide_eq_true hw), dite_eq_left hjlt]
      dsimp only [inMapF]
      by_cases hblt : w % M n < outLenG ⟨w / M n, hjlt⟩ n
      · rw [dite_eq_left hblt, ite_eq_left hblt]
        rw [circOutWire_eq_dite]
        rw [dite_eq_left hblt]
        cases (Cg ⟨w / M n, hjlt⟩ n).outputs ⟨w % M n, hblt⟩ with
        | input i => simp [i.isLt]
        | gate m =>
          simp only [encodeWire_gate, show ¬(p * n +
            m.val < p * n) by omega, ↓reduceIte]; omega
      · rw [dite_eq_right hblt, ite_eq_right hblt]
        simp
    · rw [dite_eq_right hw, ite_eq_right (by simp [hw])]
  have cid_kind : ComputableInDegree (fun a : ℕ × ℕ => circGateKind kindOf C a.2 a.1)
      (encPair encNat encNat) encNat 1 1 := by
    have hg : ComputableInDegree (fun a : ℕ × ℕ => a.1) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.fst encNat encNat
    have hn : ComputableInDegree (fun a : ℕ × ℕ => a.2) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.snd encNat encNat
    have hCgBr : ∀ j : Fin q, ComputableInDegree
        (fun a : ℕ × ℕ => circGateKind kindOf (Cg j) a.2 (a.1 - base j.val a.2))
        (encPair encNat encNat) encNat 1 1 := fun j =>
      ((hWg j).cid_gateKind.comp
        ((cid_natSub.comp (hg.prod ((cid_base j.val j.isLt.le).comp hn))).prod hn)).mono
    have hCfBr : ComputableInDegree
        (fun a : ℕ × ℕ => circGateKind kindOf Cf (M a.2) (a.1 - baseF a.2))
        (encPair encNat encNat) encNat 1 1 :=
      (hWf.cid_gateKind.comp
        ((cid_natSub.comp (hg.prod (cid_baseF.comp hn))).prod (cid_M.comp hn))).mono
    have hBlk := cid_intervalDispatch (fun a : ℕ × ℕ => a.1) hg (fun r a => base r a.2)
      (fun r hr => ((cid_base r hr).comp hn).mono (d' := 1) (e' := 1))
      (fun r _ a => hbase_mono (Nat.le_succ r) a.2) _ hCgBr _ hCfBr
    have hltS : ComputableInDegree (fun a : ℕ × ℕ => decide (a.1 < S a.2))
        (encPair encNat encNat) encBool 1 0 :=
      (cid_natLt.comp (hg.prod (cid_S.comp hn))).mono
    have heq0 : ComputableInDegree (fun a : ℕ × ℕ => decide (a.1 = 0))
        (encPair encNat encNat) encBool 1 0 :=
      (cid_natEq.comp (hg.prod (ComputableInDegree.const 0))).mono
    refine (cid_ite hltS (cid_ite heq0 (ComputableInDegree.const 2) hBlk)
      (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨g, n⟩ => ?_
    congr 1
    rw [circGateKind_mkProgram]
    by_cases hgS : g < S n
    · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
      by_cases hg0 : g = 0
      · rw [ite_eq_left (decide_eq_true hg0)]
        dsimp only [linesF]
        rw [dite_eq_left hg0, hKind (.or 0)]; rfl
      · rw [ite_eq_right (by simp [hg0])]
        by_cases hgB : g < baseF n
        · have hex := hblock_ex n g (by omega) hgB
          rw [dite_eq_left hex]
          dsimp only [linesF]
          rw [dite_eq_right hg0, dite_eq_left hgB]
          set j := Classical.choose hex
          have hsp := Classical.choose_spec hex
          have hklt : g - base j.val n < (Cg j n).size := by
            have h1 := hbase_fin j n
            have h2 : base j.val n ≤ g := hsp.1
            have h3 : g < base (j.val + 1) n := hsp.2
            omega
          rw [circGateKind_eq_dite]; rw [dite_eq_left hklt]
        · have hnex : ¬∃ j : Fin q, base j.val n ≤ g ∧ g < base (j.val + 1) n := by
            rintro ⟨j, _, h2⟩
            have := hbase_mono (show j.val + 1 ≤ q by omega) n
            dsimp [baseF] at hgB; omega
          rw [dite_eq_right hnex]
          dsimp only [linesF]
          rw [dite_eq_right hg0, dite_eq_right hgB]
          have hklt : g - baseF n < (Cf (M n)).size := by dsimp [S] at hgS; omega
          rw [circGateKind_eq_dite]; rw [dite_eq_left hklt]
    · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
  have cid_arity : ComputableInDegree (fun a : ℕ × ℕ => circGateArity C a.2 a.1)
      (encPair encNat encNat) encNat 1 1 := by
    have hg : ComputableInDegree (fun a : ℕ × ℕ => a.1) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.fst encNat encNat
    have hn : ComputableInDegree (fun a : ℕ × ℕ => a.2) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.snd encNat encNat
    have hCgBr : ∀ j : Fin q, ComputableInDegree
        (fun a : ℕ × ℕ => circGateArity (Cg j) a.2 (a.1 - base j.val a.2))
        (encPair encNat encNat) encNat 1 1 := fun j =>
      ((hWg j).cid_gateArity.comp
        ((cid_natSub.comp (hg.prod ((cid_base j.val j.isLt.le).comp hn))).prod hn)).mono
    have hCfBr : ComputableInDegree
        (fun a : ℕ × ℕ => circGateArity Cf (M a.2) (a.1 - baseF a.2))
        (encPair encNat encNat) encNat 1 1 :=
      (hWf.cid_gateArity.comp
        ((cid_natSub.comp (hg.prod (cid_baseF.comp hn))).prod (cid_M.comp hn))).mono
    have hBlk := cid_intervalDispatch (fun a : ℕ × ℕ => a.1) hg (fun r a => base r a.2)
      (fun r hr => ((cid_base r hr).comp hn).mono (d' := 1) (e' := 1))
      (fun r _ a => hbase_mono (Nat.le_succ r) a.2) _ hCgBr _ hCfBr
    have hltS : ComputableInDegree (fun a : ℕ × ℕ => decide (a.1 < S a.2))
        (encPair encNat encNat) encBool 1 0 :=
      (cid_natLt.comp (hg.prod (cid_S.comp hn))).mono
    have heq0 : ComputableInDegree (fun a : ℕ × ℕ => decide (a.1 = 0))
        (encPair encNat encNat) encBool 1 0 :=
      (cid_natEq.comp (hg.prod (ComputableInDegree.const 0))).mono
    refine (cid_ite hltS (cid_ite heq0 (ComputableInDegree.const 0) hBlk)
      (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨g, n⟩ => ?_
    congr 1
    rw [circGateArity_mkProgram]
    by_cases hgS : g < S n
    · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
      by_cases hg0 : g = 0
      · rw [ite_eq_left (decide_eq_true hg0)]
        dsimp only [linesF]
        rw [dite_eq_left hg0]
        exact φ.arity_eq (.or 0)
      · rw [ite_eq_right (by simp [hg0])]
        by_cases hgB : g < baseF n
        · have hex := hblock_ex n g (by omega) hgB
          rw [dite_eq_left hex]
          dsimp only [linesF]
          rw [dite_eq_right hg0, dite_eq_left hgB]
          set j := Classical.choose hex
          have hsp := Classical.choose_spec hex
          have hklt : g - base j.val n < (Cg j n).size := by
            have h1 := hbase_fin j n
            have h2 : base j.val n ≤ g := hsp.1
            have h3 : g < base (j.val + 1) n := hsp.2
            omega
          rw [circGateArity_eq_dite]; rw [dite_eq_left hklt]
        · have hnex : ¬∃ j : Fin q, base j.val n ≤ g ∧ g < base (j.val + 1) n := by
            rintro ⟨j, _, h2⟩
            have := hbase_mono (show j.val + 1 ≤ q by omega) n
            dsimp [baseF] at hgB; omega
          rw [dite_eq_right hnex]
          dsimp only [linesF]
          rw [dite_eq_right hg0, dite_eq_right hgB]
          have hklt : g - baseF n < (Cf (M n)).size := by dsimp [S] at hgS; omega
          rw [circGateArity_eq_dite]; rw [dite_eq_left hklt]
    · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
  have cid_wire : ComputableInDegree (fun a : (ℕ × ℕ) × ℕ => circGateWire C a.2 a.1.1 a.1.2)
      (encPair (encPair encNat encNat) encNat) encNat 1 1 := by
    let enc2 := encPair encNat encNat
    let enc3 := encPair enc2 encNat
    have hg : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.1) enc3 encNat 1 1 :=
      ((ComputableInDegree.fst encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
    have ha : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.2) enc3 encNat 1 1 :=
      ((ComputableInDegree.snd encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
    have hn : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.2) enc3 encNat 1 1 :=
      ComputableInDegree.snd enc2 encNat
    have hpn : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => p * x.2) enc3 encNat 1 1 :=
      ((cid_constMul p).comp hn).mono
    have hqM : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => q * M x.2) enc3 encNat 1 1 :=
      (((cid_constMul q).comp cid_M).comp hn).mono
    have hCgBr : ∀ j : Fin q, ComputableInDegree
        (fun x : (ℕ × ℕ) × ℕ =>
          if x.1.2 < circGateArity (Cg j) x.2 (x.1.1 - base j.val x.2) then
            let w := circGateWire (Cg j) x.2 (x.1.1 - base j.val x.2) x.1.2
            if w < p * x.2 then w else w + base j.val x.2
          else 0) enc3 encNat 1 1 := fun j => by
      have hk := (cid_natSub.comp (hg.prod ((cid_base j.val j.isLt.le).comp hn))).mono
        (d' := 1) (e' := 1)
      have har := ((hWg j).cid_gateArity.comp (hk.prod hn)).mono (d' := 1) (e' := 1)
      have hw := ((hWg j).cid_gateWire.comp ((hk.prod ha).prod hn)).mono (d' := 1) (e' := 1)
      have hcond := (cid_natLt.comp (ha.prod har)).mono (d' := 1) (e' := 0)
      have hwlt := (cid_natLt.comp (hw.prod hpn)).mono (d' := 1) (e' := 0)
      have hsh := (ComputableInDegree.natAdd.comp
        (hw.prod ((cid_base j.val j.isLt.le).comp hn))).mono (d' := 1) (e' := 1)
      exact ((cid_ite hcond (cid_ite hwlt hw hsh)
        (ComputableInDegree.const (encIn := enc3) (encMid := encNat) 0)).mono
          (d' := 1) (e' := 1)).of_enc_eq fun x => by
        congr 1; dsimp only [Function.comp_apply]
        by_cases h1 : x.1.2 < circGateArity (Cg j) x.2 (x.1.1 - base j.val x.2)
        · rw [ite_eq_left h1, ite_eq_left (decide_eq_true h1)]
          by_cases h2 : circGateWire (Cg j) x.2 (x.1.1 - base j.val x.2) x.1.2 < p * x.2
          · rw [ite_eq_left h2, ite_eq_left (decide_eq_true h2)]
          · rw [ite_eq_right h2, ite_eq_right (by simp [h2])]
        · rw [ite_eq_right h1, ite_eq_right (by simp [h1])]
    have hCfBr : ComputableInDegree
        (fun x : (ℕ × ℕ) × ℕ =>
          if x.1.2 < circGateArity Cf (M x.2) (x.1.1 - baseF x.2) then
            let w := circGateWire Cf (M x.2) (x.1.1 - baseF x.2) x.1.2
            if h : w < q * M x.2 then encodeWire (inMapF x.2 ⟨w, h⟩)
            else p * x.2 + baseF x.2 + (w - q * M x.2)
          else 0) enc3 encNat 1 1 := by
      have hk := (cid_natSub.comp (hg.prod (cid_baseF.comp hn))).mono (d' := 1) (e' := 1)
      have hMn := (cid_M.comp hn).mono (d' := 1) (e' := 1)
      have har := (hWf.cid_gateArity.comp (hk.prod hMn)).mono (d' := 1) (e' := 1)
      have hw := (hWf.cid_gateWire.comp ((hk.prod ha).prod hMn)).mono (d' := 1) (e' := 1)
      have hcond := (cid_natLt.comp (ha.prod har)).mono (d' := 1) (e' := 0)
      have hwlt := (cid_natLt.comp (hw.prod hqM)).mono (d' := 1) (e' := 0)
      have hin := (cid_inMapF.comp (hw.prod hn)).mono (d' := 1) (e' := 1)
      have hsh := (ComputableInDegree.natAdd.comp
        ((ComputableInDegree.natAdd.comp (hpn.prod (cid_baseF.comp hn))).prod
          (cid_natSub.comp (hw.prod hqM)))).mono (d' := 1) (e' := 1)
      exact (cid_ite hcond (cid_ite hwlt hin hsh)
        (ComputableInDegree.const (encIn := enc3) (encMid := encNat) 0)).mono.of_enc_eq
        fun x => by
          congr 1
          dsimp only [Function.comp_apply]
          by_cases hc : x.1.2 < circGateArity Cf (M x.2) (x.1.1 - baseF x.2)
          · rw [ite_eq_left hc, ite_eq_left (decide_eq_true hc)]
            by_cases hw' : circGateWire Cf (M x.2) (x.1.1 - baseF x.2) x.1.2 < q * M x.2
            · rw [dite_eq_left hw', ite_eq_left (decide_eq_true hw'), dite_eq_left hw']
            · rw [dite_eq_right hw', ite_eq_right (by simp [hw'])]
          · rw [ite_eq_right hc, ite_eq_right (by simp [hc])]
    have hBlk := cid_intervalDispatch (fun x : (ℕ × ℕ) × ℕ => x.1.1) hg (fun r x => base r x.2)
      (fun r hr => ((cid_base r hr).comp hn).mono (d' := 1) (e' := 1))
      (fun r _ x => hbase_mono (Nat.le_succ r) x.2) _ hCgBr _ hCfBr
    have hltS := (cid_natLt.comp (hg.prod (cid_S.comp hn))).mono (d' := 1) (e' := 0)
    have heq0 := (cid_natEq.comp (hg.prod (ComputableInDegree.const 0))).mono (d' := 1) (e' := 0)
    refine (cid_ite hltS (cid_ite heq0 (ComputableInDegree.const 0) hBlk)
      (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨⟨g, a⟩, n⟩ => ?_
    congr 1
    rw [circGateWire_mkProgram]
    dsimp only [Function.comp_apply]
    have hLineWire : ∀ {l₁ l₂ : Line σ (p * n) g}, l₁ = l₂ →
        (if ha : a < σ.Arity l₁.op then encodeWire (l₁.wires ⟨a, ha⟩) else 0) =
        (if ha : a < σ.Arity l₂.op then encodeWire (l₂.wires ⟨a, ha⟩) else 0) := by
      intro l₁ l₂ h; subst h; rfl
    by_cases hgS : g < S n
    · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
      by_cases hg0 : g = 0
      · have hL : linesF n ⟨g, hgS⟩ =
            ⟨φ (.or 0), fun a => Fin.elim0 (Fin.cast (φ.arity_eq (.or 0)) a)⟩ := by
          dsimp only [linesF]; rw [dite_eq_left hg0]
        rw [ite_eq_left (decide_eq_true hg0), hLineWire hL]
        by_cases ha : a < σ.Arity (φ (.or 0))
        · exact Fin.elim0 (Fin.cast (φ.arity_eq (.or 0)) ⟨a, ha⟩)
        · exact dite_eq_right ha
      · rw [ite_eq_right (by simp [hg0])]
        by_cases hgB : g < baseF n
        · have hex := hblock_ex n g (by omega) hgB
          set j := Classical.choose hex
          have hsp := Classical.choose_spec hex
          have hklt : g - base j.val n < (Cg j n).size := by
            have h1 := hbase_fin j n
            have h2 : base j.val n ≤ g := hsp.1
            have h3 : g < base (j.val + 1) n := hsp.2
            omega
          have hL : linesF n ⟨g, hgS⟩ =
              (⟨((Cg j n).program.lines ⟨g - base j.val n, hklt⟩).op, fun a =>
                match hw : ((Cg j n).program.lines ⟨g - base j.val n, hklt⟩).wires a with
                | .input i => .input i
                | .gate m => .gate ⟨base j.val n + m.val, by
                    have hlt := program_lines_wire_lt (Cg j n).program ⟨g - base j.val n, hklt⟩
                      a m hw
                    dsimp only at hlt
                    have h2 : base j.val n ≤ g := hsp.1; omega⟩⟩ : Line σ (p * n) g) := by
            dsimp only [linesF]; rw [dite_eq_right hg0, dite_eq_left hgB]
          rw [dite_eq_left hex, hLineWire hL]
          have har_eq : circGateArity (Cg j) n (g - base j.val n) =
              σ.Arity ((Cg j n).program.lines ⟨g - base j.val n, hklt⟩).op := by
            rw [circGateArity_eq_dite]; exact dite_eq_left hklt
          rw [har_eq]
          by_cases ha_lt : a < σ.Arity ((Cg j n).program.lines ⟨g - base j.val n, hklt⟩).op
          · rw [dite_eq_left ha_lt, ite_eq_left ha_lt]
            have hw_eq : circGateWire (Cg j) n (g - base j.val n) a =
                encodeWire (((Cg j n).program.lines ⟨g -
                  base j.val n, hklt⟩).wires ⟨a, ha_lt⟩) := by
              rw [circGateWire_eq_dite]; rw [dite_eq_left hklt, dite_eq_left ha_lt]
            rw [hw_eq]
            dsimp only
            split
            · rename_i i hw'; conv_rhs => rw [hw']
              simp [i.isLt]
            · rename_i m hw'; conv_rhs => rw [hw']
              have hbj : base j.val n = base (Classical.choose hex).val n := rfl
              simp [show ¬(p * n + m.val < p * n) by omega]; omega
          · rw [dite_eq_right ha_lt, ite_eq_right ha_lt]
        · have hnex : ¬∃ j : Fin q, base j.val n ≤ g ∧ g < base (j.val + 1) n := by
            rintro ⟨j, _, h2⟩
            have := hbase_mono (show j.val + 1 ≤ q by omega) n
            dsimp [baseF] at hgB; omega
          have hklt : g - baseF n < (Cf (M n)).size := by dsimp [S] at hgS; omega
          have hL : linesF n ⟨g, hgS⟩ =
              (⟨((Cf (M n)).program.lines ⟨g - baseF n, hklt⟩).op, fun a =>
                match hw : ((Cf (M n)).program.lines ⟨g - baseF n, hklt⟩).wires a with
                | .input idx => wireCastLE (show baseF n ≤ g by omega) (inMapF n idx)
                | .gate m => .gate ⟨baseF n + m.val, by
                    have hlt := program_lines_wire_lt (Cf (M n)).program ⟨g - baseF n, hklt⟩ a m hw
                    dsimp only at hlt; omega⟩⟩ : Line σ (p * n) g) := by
            dsimp only [linesF]; rw [dite_eq_right hg0, dite_eq_right hgB]
          rw [dite_eq_right hnex, hLineWire hL]
          have har_eq : circGateArity Cf (M n) (g - baseF n) =
              σ.Arity ((Cf (M n)).program.lines ⟨g - baseF n, hklt⟩).op := by
            rw [circGateArity_eq_dite]; exact dite_eq_left hklt
          rw [har_eq]
          by_cases ha_lt : a < σ.Arity ((Cf (M n)).program.lines ⟨g - baseF n, hklt⟩).op
          · rw [dite_eq_left ha_lt, ite_eq_left ha_lt]
            have hw_eq : circGateWire Cf (M n) (g - baseF n) a =
                encodeWire (((Cf (M n)).program.lines ⟨g - baseF n, hklt⟩).wires ⟨a, ha_lt⟩) := by
              rw [circGateWire_eq_dite]; rw [dite_eq_left hklt, dite_eq_left ha_lt]
            rw [hw_eq]
            dsimp only
            split
            · rename_i idx hw'
              conv_rhs => rw [hw']
              rw [encodeWire_wireCastLE]
              simp only [encodeWire_input, idx.isLt, ↓reduceDIte, Fin.eta]
            · rename_i m hw'
              conv_rhs => rw [hw']
              simp only [encodeWire_gate, show ¬(q * M n +
                m.val < q * M n) by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]
              omega
          · rw [dite_eq_right ha_lt, ite_eq_right ha_lt]
    · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
  have cid_outW : ComputableInDegree (fun a : ℕ × ℕ => circOutWire C a.2 a.1)
      (encPair encNat encNat) encNat 1 1 := by
    have hj : ComputableInDegree (fun a : ℕ × ℕ => a.1) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.fst encNat encNat
    have hn : ComputableInDegree (fun a : ℕ × ℕ => a.2) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.snd encNat encNat
    have hMn := (cid_M.comp hn).mono (d' := 1) (e' := 1)
    have hqM := (((cid_constMul q).comp cid_M).comp hn).mono (d' := 1) (e' := 1)
    have hpn := ((cid_constMul p).comp hn).mono (d' := 1) (e' := 1)
    have hlt := (cid_natLt.comp (hj.prod (cid_outLen.comp hn))).mono (d' := 1) (e' := 0)
    have hw := (hWf.cid_outWire.comp (hj.prod hMn)).mono (d' := 1) (e' := 1)
    have hwlt := (cid_natLt.comp (hw.prod hqM)).mono (d' := 1) (e' := 0)
    have hin := (cid_inMapF.comp (hw.prod hn)).mono (d' := 1) (e' := 1)
    have hsh := (ComputableInDegree.natAdd.comp
      ((ComputableInDegree.natAdd.comp (hpn.prod (cid_baseF.comp hn))).prod
        (cid_natSub.comp (hw.prod hqM)))).mono (d' := 1) (e' := 1)
    refine (cid_ite hlt (cid_ite hwlt hin hsh) (ComputableInDegree.const 0)).mono.of_enc_eq
      fun ⟨j, n⟩ => ?_
    congr 1
    rw [circOutWire_mkProgram]
    dsimp only [Function.comp_apply]
    by_cases hjlt : j < outLen n
    · rw [dite_eq_left hjlt, ite_eq_left (decide_eq_true hjlt)]
      have hw_eq : circOutWire Cf (M n) j = encodeWire ((Cf (M n)).outputs ⟨j, hjlt⟩) := by
        rw [circOutWire_eq_dite]; exact dite_eq_left hjlt
      have haux : ∀ w : Wire (q * M n) (Cf (M n)).size,
          encodeWire (match w with
            | .input idx => wireCastLE (show baseF n ≤ S n by dsimp [S]; omega) (inMapF n idx)
            | .gate m => .gate ⟨baseF n + m.val, by
                have := m.isLt; dsimp [S]; omega⟩) =
          if decide (encodeWire w < q * M n) = true then
            if h : encodeWire w < q * M n then encodeWire (inMapF n ⟨encodeWire w, h⟩) else 0
          else p * n + baseF n + (encodeWire w - q * M n) := fun w => by
        cases w with
        | input idx =>
          rw [encodeWire_wireCastLE]
          simp only [encodeWire_input, idx.isLt, ↓reduceDIte, decide_true,
            ↓reduceIte, Fin.eta]
        | gate m =>
          simp only [encodeWire_gate, show ¬(q * M n +
            m.val < q * M n) by omega, decide_false,
            Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
          omega
      simpa only [hw_eq, outsF] using haux ((Cf (M n)).outputs ⟨j, hjlt⟩)
    · rw [dite_eq_right hjlt, ite_eq_right (by simp [hjlt])]
  -- Assemble the `LinearCircWitness` and prove `CircuitFamilyComputes`.
  refine ⟨Dmax + df, K', outLen, C,
    { depth_le := fun n => by
        have hCf_dep := depths_mkProgram_subblock_le (linesF n) (Cf (M n)).program (baseF n) Dmax
          (by dsimp [S]; omega) (inMapF n) (hInMapF_dep n) (hCf_op n) (hCf_in n) (hCf_gate n)
        refine circuit_depth_le_of_forall (C n) (Dmax + df) fun j => ?_
        dsimp only [circuit_outputDepths_apply, Function.comp_apply, C, outsF]
        have houtd := circuit_outputDepth_le_depth (Cf (M n)) j
        have hdf := hWf.depth_le (M n)
        cases ho : (Cf (M n)).outputs j with
        | input idx => exact (hInMapF_dep n idx).trans (Nat.le_add_right _ _)
        | gate m =>
          change (mkProgram (S n) (linesF n)).depths ⟨baseF n + m.val, _⟩ ≤ Dmax + df
          have hm := hCf_dep m
          simp only [Program.wireDepths, ho, Wire.elim_gate] at houtd
          omega
      size_le := hSize_poly
      outLen_le := hOutLen_poly
      arity_le := fun n g => by
        change σ.Arity ((mkProgram (S n) (linesF n)).lines g).op ≤ (n + 2) ^ K'
        rw [lines_mkProgram, Line.mapWires_op]
        dsimp only [linesF]
        by_cases hg0 : g.val = 0
        · rw [dite_eq_left hg0]
          change σ.Arity (φ.toFun (.or 0)) ≤ (n + 2) ^ K'
          rw [φ.arity_eq (.or 0)]; exact Nat.zero_le _
        · rw [dite_eq_right hg0]
          by_cases hgB : g.val < baseF n
          · rw [dite_eq_left hgB]
            set hex := hblock_ex n g.val (by omega) hgB
            set j := Classical.choose hex
            have hsp := Classical.choose_spec hex
            have hklt : g.val - base j.val n < (Cg j n).size := by
              have h1 := hbase_fin j n
              have h2 : base j.val n ≤ g.val := hsp.1
              have h3 : g.val < base (j.val + 1) n := hsp.2
              omega
            have har := (hWg j).arity_le n ⟨g.val - base j.val n, hklt⟩
            exact har.trans (Nat.pow_le_pow_right (by omega)
              ((Finset.le_sup (f := Kg) (Finset.mem_univ j)).trans (by dsimp [K']; omega)))
          · rw [dite_eq_right hgB]
            have har := hWf.arity_le (M n) ⟨g.val - baseF n, by
              have hg := g.isLt; change g.val < baseF n + (Cf (M n)).size at hg; omega⟩
            exact (har.trans (Nat.pow_le_pow_left (hM_le_pow n) Kf)).trans
              (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by dsimp [K']; omega))
      cid_size := cid_S
      cid_outLen := cid_outLen
      cid_gateKind := cid_kind
      cid_gateArity := cid_arity
      cid_gateWire := cid_wire
      cid_outWire := cid_outW }, fun n x hx => ?_⟩
  let inp : BitString (p * n) := encodeTupleBits n x
  let gTuple : Fin q → ℕ := fun j => gs j x
  let midInp : BitString (q * M n) := encodeTupleBits (M n) gTuple
  have hInVal : ∀ idx : Fin (q * M n),
      (mkProgram (S n) (linesF n)).trace I inp (wireCastLE (by dsimp [S]; omega) (inMapF n idx)) =
        midInp idx := by
    intro idx
    set j : Fin q := ⟨idx.val / M n, (Nat.div_lt_iff_lt_mul (hMpos n)).mpr idx.isLt⟩
    set b := idx.val % M n
    have hmid : midInp idx = (gs j x).testBit b := by
      dsimp only [midInp]; rw [encodeTupleBits_eq_dite]
      rw [dite_eq_right (Nat.ne_of_gt (hMpos n))]
    rw [hmid]
    have hgj_eq : gs j x = decodeBitsNat ((Cg j n).eval I inp) := (hCompG j n x hx).symm
    rw [hgj_eq, decodeBitsNat_testBit]
    dsimp only [inMapF]
    by_cases hb : b < outLenG j n
    · rw [dite_eq_left hb, dite_eq_left hb]
      dsimp only [circuit_eval_apply, Function.comp_apply]
      cases ho : (Cg j n).outputs ⟨b, hb⟩ with
      | input i => rfl
      | gate m => exact (hCg_sub n j inp).1 m
    · rw [dite_eq_right hb, dite_eq_right hb]
      exact hGate0_val n inp
  have hCf_tr := trace_mkProgram_subblock I inp (linesF n) (Cf (M n)).program (baseF n)
    (by dsimp [S]; omega) (inMapF n) midInp hInVal (hCf_op n) (hCf_in n) (hCf_gate n)
  have heval : (C n).eval I inp = (Cf (M n)).eval I midInp := by
    funext j
    dsimp only [C, circuit_eval_apply, Function.comp_apply, outsF]
    cases ho : (Cf (M n)).outputs j with
    | input idx => exact hInVal idx
    | gate m => exact hCf_tr m
  rw [heval]
  have hmax_le : inputMaxEll gTuple ≤ M n := by
    rw [inputMaxEll_eq_sup]
    refine Finset.sup_le fun j _ => ?_
    have hgj : gs j x = decodeBitsNat ((Cg j n).eval I inp) := (hCompG j n x hx).symm
    have hlt : gs j x < 2 ^ outLenG j n := by
      rw [hgj, decodeBitsNat_eq_range]
      have haux : ∀ k, (∑ i ∈ range k,
          (if hi : i < outLenG j n then ((Cg j n).eval I inp ⟨i, hi⟩).toNat else 0) * 2 ^ i) <
          2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ']
          have hle1 : (if hi : k < outLenG j n then ((Cg j n).eval I inp ⟨k, hi⟩).toNat else 0) ≤
              1 := by
            split_ifs with h
            · cases ((Cg j n).eval I inp ⟨k, h⟩) <;> decide
            · omega
          have hmul : (if hi : k < outLenG j n then
                ((Cg j n).eval I inp ⟨k, hi⟩).toNat else 0) * 2 ^ k ≤ 1 * 2 ^ k :=
            Nat.mul_le_mul_right _ hle1
          omega
      exact haux (outLenG j n)
    exact (ell_le_iff.mpr hlt).trans (hOutG_le_M j n)
  exact hCompF (M n) gTuple hmax_le

/-! ### Part 3: Specialized Composition Closure for `LinearFAC0` and `LinearFTC0` -/

theorem comp_mem_LinearFAC0 {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : f ∈ LinearFAC0 q) (hgs : ∀ j, gs j ∈ LinearFAC0 p) :
    (fun x : Fin p → ℕ => f (fun j => gs j x)) ∈ LinearFAC0 p :=
  comp_mem_LinearCircClass (Signature.Hom.id _) (fun _ => rfl) hf hgs

theorem comp_mem_LinearFTC0 {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : f ∈ LinearFTC0 q) (hgs : ∀ j, gs j ∈ LinearFTC0 p) :
    (fun x : Fin p → ℕ => f (fun j => gs j x)) ∈ LinearFTC0 p :=
  comp_mem_LinearCircClass Unbounded.toExt (fun _ => rfl) hf hgs

end Papers.arxiv_2508_19392
