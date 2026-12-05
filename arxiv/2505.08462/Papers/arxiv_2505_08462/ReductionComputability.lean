module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. C. Cem Say, "Short and useful quantum
   proofs for sublogarithmic-space verifiers", arXiv:2505.08462,
   https://arxiv.org/abs/2505.08462. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import Papers.arxiv_2505_08462.BinaryPadding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subexponential Computability of the Figure 1 Padding Reduction and Reversible Preparation Circuit

This module proves that the deterministic padding reduction `padReduce` of Figure 1
(`fig:reduction`, Section 3.3) is computable by a multi-tape Turing machine in subexponential time
and space (`2^{n^{o(1)}}`), via `Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`,
and constructs an explicit classical reversible circuit `prepGates` over `{NOT, CNOT}` that maps
`|w 0^{M + |w| - |w|}⟩` to `|encPadWord (padReduce w) 0^{M - 4L} w⟩` for pulling back `PromiseBQP`
circuit families into `PromiseBQTIME`.
-/

public section

namespace Papers.arxiv_2505_08462

open Cslib.Quantum Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Filter

/-! ### Polynomial-Time Computability of Stages 1 and 2 -/

private theorem natLog2_eq_size_sub_one (n : ℕ) : Nat.log 2 n = n.size - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hs1 : n.size ≤ Nat.log 2 n + 1 := Nat.size_le.mpr h2
    have hs2 : ¬ n.size ≤ Nat.log 2 n := by rw [Nat.size_le]; omega
    omega

/-- Stage 1 (`j ↦ stage1 j`) is polynomial-time computable in unary. -/
theorem computableInPolyTime_stage1 : ComputableInPolyTime stage1 encUnary encUnary := by
  have hlt : ComputableInPolyTime (fun j : ℕ => decide (j < 3)) encUnary encBool :=
    unary_lt' id' (const 3)
  have hclog : ComputableInPolyTime (fun j : ℕ => Nat.clog 2 j) encUnary encUnary :=
    binary_clog_two.comp unary_to_binary
  convert hlt.ite_decide (const 2) hclog using 1
  exact funext fun _ => rfl

/-- Base-2 floor logarithm `i ↦ Nat.log 2 i` is polynomial-time computable in unary. -/
theorem computableInPolyTime_natLog2 :
    ComputableInPolyTime (fun i : ℕ => Nat.log 2 i) encUnary encUnary := by
  have h : ComputableInPolyTime (fun i : ℕ => i.size - 1) encUnary encUnary :=
    unary_sub' (binary_size.comp unary_to_binary) (const 1)
  convert h using 1
  exact funext natLog2_eq_size_sub_one

/-- Stage 2 length search (`i ↦ stage2D i`) is polynomial-time computable in unary. -/
theorem computableInPolyTime_stage2D : ComputableInPolyTime stage2D encUnary encUnary := by
  have hlog : ComputableInPolyTime (fun i : ℕ => Nat.log 2 i) encUnary encUnary :=
    computableInPolyTime_natLog2
  have hbound : ComputableInPolyTime (fun i : ℕ => 2 * Nat.log 2 i + 4) encUnary encUnary := by
    fun_prop
  have hrange :
      ComputableInPolyTime (fun i : ℕ => List.range (2 * Nat.log 2 i + 5))
        encUnary (encList encUnary) := by
    have h5 : ComputableInPolyTime (fun i : ℕ => 2 * Nat.log 2 i + 5) encUnary encUnary := by
      fun_prop
    exact range.comp h5
  have hpred :
      ComputableInPolyTime (fun p : ℕ × ℕ => decide (1 ≤ p.2 ∧ p.1 * p.2 ≤ 2 ^ p.2 - 1))
        (encPair encUnary encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (1 ≤ p.2))
        (encPair encUnary encUnary) encBool :=
      unary_le' (const 1) (snd encUnary encUnary)
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 * p.2 < 2 ^ p.2))
        (encPair encUnary encUnary) encBool :=
      unary_lt_two_pow' (snd encUnary encUnary) unary_mul
    have hand := bool_and.comp (h1.prod h2)
    convert hand using 1
    funext p
    have hpow : 1 ≤ 2 ^ p.2 := Nat.one_le_two_pow
    by_cases hA : 1 ≤ p.2 <;> by_cases hB : p.1 * p.2 < 2 ^ p.2 <;>
      simp [hA, hB] <;> omega
  have hfind := findWithInput (test := fun i d => decide (1 ≤ d ∧ i * d ≤ 2 ^ d - 1)) hrange hpred
  exact optionGetDWithInput hfind hbound

/-- Stage 2 (`i ↦ stage2 i`) is polynomial-time computable in unary. -/
theorem computableInPolyTime_stage2 : ComputableInPolyTime stage2 encUnary encUnary :=
  unary_mul' id' computableInPolyTime_stage2D

/-- The padding exponent `j ↦ stage2 (stage1 j)` is polynomial-time computable in unary. -/
theorem computableInPolyTime_padExp_unary :
    ComputableInPolyTime (fun j : ℕ => stage2 (stage1 j)) encUnary encUnary :=
  computableInPolyTime_stage2.comp computableInPolyTime_stage1

/-- The padding exponent `w ↦ stage2 (stage1 w.length)` is polynomial-time computable. -/
theorem computableInPolyTime_padExp :
    ComputableInPolyTime (fun w : List Bool => stage2 (stage1 w.length)) encBits encUnary :=
  computableInPolyTime_padExp_unary.comp length_bits

/-! ### Polynomial-Time Construction of `makePadding m w` Given `2 ^ m` in Unary -/

theorem encUpper_injective : Function.Injective encUpper := by
  intro a b h; cases a <;> cases b <;> simp_all [encUpper_eq]

theorem encLower_injective : Function.Injective encLower := by
  intro a b h; cases a <;> cases b <;> simp_all [encLower_eq]

/-- Injectively encoded `UpperSym` for framed-list polynomial-time combinators. -/
@[expose] def encUpperSym : UpperSym ↪ List Bool := ⟨encUpper, encUpper_injective⟩

/-- Injectively encoded `LowerSym` for framed-list polynomial-time combinators. -/
@[expose] def encLowerSym : LowerSym ↪ List Bool := ⟨encLower, encLower_injective⟩

/-- Injectively encoded `PadSym` for framed-list polynomial-time combinators. -/
@[expose] def encPadSymEmb : PadSym ↪ List Bool := ⟨encPadSym, encPadSym_injective⟩

private theorem shlWord_eq_cons_flatMap (k : ℕ) :
    shlWord k = .zero :: (List.range k).flatMap (fun i => .sep :: binUpper (i + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [shlWord_succ, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp [List.cons_append, List.append_assoc]

/-- Build `makePadding m w` directly from `(w, N)` where `N = 2 ^ m` is supplied in unary. -/
@[expose] def makePaddingFromPow (w : List Bool) (N : ℕ) : List PadSym :=
  let u := shlWord (N - 1)
  u.zip (w.map boolToLower ++ List.replicate (u.length - w.length) .pad)

theorem makePaddingFromPow_two_pow (w : List Bool) (m : ℕ) :
    makePaddingFromPow w (2 ^ m) = makePadding m w := rfl

private theorem computableInPolyTime_binStr :
    ComputableInPolyTime binStr encUnary encBits := by
  have h0 : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool := by
    have h := unary_beq id' (const (encIn := encUnary) (encOut := encUnary) 0)
    convert h using 1
  have hbits : ComputableInPolyTime (fun n : ℕ => n.bits) encUnary encBits :=
    (of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp unary_to_binary
  have hrev : ComputableInPolyTime (fun n : ℕ => n.bits.reverse) encUnary encBits := by
    obtain ⟨hfwd, hrev_b⟩ := bits_encList_polyTime encBool
    exact hrev_b.comp ((listReverse encBool).comp (hfwd.comp hbits))
  convert h0.ite_decide (const [false]) hrev using 1
  exact funext fun _ => rfl

private theorem computableInPolyTime_binUpper :
    ComputableInPolyTime binUpper encUnary (encList encUpperSym) := by
  obtain ⟨hfwd, _⟩ := bits_encList_polyTime encBool
  have hmap : ComputableInPolyTime (List.map boolToUpper) (encList encBool)
      (encList encUpperSym) := by
    have hsym : ComputableInPolyTime boolToUpper encBool encUpperSym := of_finite boolToUpper
    simpa only [Function.comp_def] using
      mapWith (hf := hsym.comp (snd encBool encBool)) (hpar := const true) (hlist := id')
  exact hmap.comp (hfwd.comp computableInPolyTime_binStr)

private theorem computableInPolyTime_shlWord :
    ComputableInPolyTime shlWord encUnary (encList encUpperSym) := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => UpperSym.sep :: binUpper (p.2 + 1))
      (encPair encUnary encUnary) (encList encUpperSym) := by
    have hbin := computableInPolyTime_binUpper.comp (unary_add' (snd encUnary encUnary) (const 1))
    exact (cons encUpperSym).comp ((const UpperSym.sep).prod hbin)
  have hflat : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap (fun i => UpperSym.sep :: binUpper (i + 1)))
      encUnary (encList encUpperSym) :=
    flatMapWithInput (range.comp id') hstep
  have hcons := (cons encUpperSym).comp ((const UpperSym.zero).prod hflat)
  convert hcons using 1
  exact funext fun k => shlWord_eq_cons_flatMap k

private theorem foldl_append_encPadSym (l : List PadSym) (acc : List Bool) :
    l.foldl (fun a σ => a ++ encPadSym σ) acc = acc ++ encPadWord l := by
  induction l generalizing acc with
  | nil => simp [encPadWord_apply]
  | cons σ l ih =>
    simp only [List.foldl_cons, ih, encPadWord_apply, List.flatMap_cons, List.append_assoc]

private theorem computableInPolyTime_encList_to_encPadWord :
    ComputableInPolyTime (fun x : List PadSym => x) (encList encPadSymEmb) encPadWord := by
  have hstep : ComputableInPolyTime (fun p : List Bool × PadSym => p.1 ++ encPadSym p.2)
      (encPair encBits encPadSymEmb) encBits :=
    bitsAppend (fst encBits encPadSymEmb)
      (of_eq (f := encPadSym) (encIn := encPadSymEmb) (encOut := encBits) (fun _ => rfl)
        |>.comp (snd encBits encPadSymEmb))
  have hfold := foldl' (encA := encPadSymEmb) (encL := encList encPadSymEmb) (encB := encBits)
    (list := fun x => x) (init := fun _ => []) (step := fun a σ => a ++ encPadSym σ)
    id' (const []) hstep
    (B := fun x : List PadSym => 4 * (encList encPadSymEmb x).length)
    ((PolyBounded.const 4).mul PolyBounded.self) (by
      intro x i _
      rw [foldl_append_encPadSym, List.nil_append, encBits_apply, encPadWord_length]
      have hlen : (x.take i).length ≤ x.length := by simp
      have hle := length_le_length_encList encPadSymEmb x
      omega)
  have heq : ComputableInPolyTime encPadWord (encList encPadSymEmb) encBits := by
    simpa only [foldl_append_encPadSym, List.nil_append] using hfold
  exact heq.of_enc_eq fun _ => rfl

/-- `makePaddingFromPow` is polynomial-time computable in `(w, N)` (with `N` in unary). -/
theorem computableInPolyTime_makePaddingFromPow :
    ComputableInPolyTime (fun p : List Bool × ℕ => makePaddingFromPow p.1 p.2)
      (encPair encBits encUnary) encPadWord := by
  obtain ⟨hfwd, _⟩ := bits_encList_polyTime encBool
  have hu : ComputableInPolyTime (fun p : List Bool × ℕ => shlWord (p.2 - 1))
      (encPair encBits encUnary) (encList encUpperSym) :=
    computableInPolyTime_shlWord.comp (unary_sub' (snd encBits encUnary) (const 1))
  have hmapL : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.map boolToLower)
      (encPair encBits encUnary) (encList encLowerSym) := by
    have hsym : ComputableInPolyTime boolToLower encBool encLowerSym := of_finite boolToLower
    exact mapWith (hf := hsym.comp (snd encBool encBool)) (hpar := const true)
      (hlist := hfwd.comp (fst encBits encUnary))
  have hrep : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        List.replicate ((shlWord (p.2 - 1)).length - p.1.length) LowerSym.pad)
      (encPair encBits encUnary) (encList encLowerSym) :=
    replicate (unary_sub' ((length_list encUpperSym).comp hu)
      (length_bits.comp (fst encBits encUnary))) (const LowerSym.pad)
  have hlow : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        p.1.map boolToLower ++
          List.replicate ((shlWord (p.2 - 1)).length - p.1.length) LowerSym.pad)
      (encPair encBits encUnary) (encList encLowerSym) :=
    (listAppend encLowerSym).comp (hmapL.prod hrep)
  have hzipPair : ComputableInPolyTime
      (fun p : List Bool × ℕ => makePaddingFromPow p.1 p.2)
      (encPair encBits encUnary) (encList (encPair encUpperSym encLowerSym)) :=
    (zip encUpperSym encLowerSym).comp (hu.prod hlow)
  have hconv : ComputableInPolyTime (fun σ : PadSym => σ)
      (encPair encUpperSym encLowerSym) encPadSymEmb := of_finite id
  have hlistConv : ComputableInPolyTime (fun x : List PadSym => x)
      (encList (encPair encUpperSym encLowerSym)) (encList encPadSymEmb) := by
    have hm := mapWith (hf := hconv.comp (snd encBool (encPair encUpperSym encLowerSym)))
      (hpar := const true) (hlist := id')
    simpa only [Function.comp_def, List.map_id'] using hm
  exact computableInPolyTime_encList_to_encPadWord.comp (hlistConv.comp hzipPair)

/-- Any function of the form `j ↦ C * 2 ^ (D * stage2 (stage1 j)) * (j + 1) ^ D` is
subexponential (`2^{j^{o(1)}}`). -/
theorem subexp_of_two_pow_padExp (C D : ℕ) :
    IsSubexponential (fun j => C * 2 ^ (D * stage2 (stage1 j)) * (j + 1) ^ D) := by
  let p : Polynomial ℕ := Polynomial.C C * (Polynomial.X + 1) ^ (2 * D)
  have hp := poly_padReduceLen_isSubexponential p
  intro ε hε
  filter_upwards [hp ε hε] with j hj
  have hle : C * 2 ^ (D * stage2 (stage1 j)) * (j + 1) ^ D ≤ p.eval (padReduceLen j) := by
    have hi : 2 ≤ stage1 j := two_le_stage1 j
    have hm : 1 ≤ stage2 (stage1 j) := stage2_pos hi
    have h2m : 2 ^ stage2 (stage1 j) ≤ padReduceLen j := uWord_length_ge_two_pow_mul hm
    have hjle : j ≤ padReduceLen j := by
      have h1 : j ≤ 2 ^ stage1 j := le_two_pow_stage1 j
      have h2 : stage1 j ≤ stage2 (stage1 j) := by
        have hd := stage2D_ge_three hi
        simp only [stage2_eq]; nlinarith
      exact h1.trans ((Nat.pow_le_pow_right (by norm_num) h2).trans h2m)
    have hpeval : p.eval (padReduceLen j) = C * (padReduceLen j + 1) ^ (2 * D) := by
      simp [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add]
    rw [hpeval, show 2 * D = D + D by omega, pow_add, ← mul_assoc]
    have h1 : 2 ^ (D * stage2 (stage1 j)) ≤ (padReduceLen j + 1) ^ D := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (h2m.trans (Nat.le_succ _)) D
    have h2 : (j + 1) ^ D ≤ (padReduceLen j + 1) ^ D :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hjle 1) D
    exact Nat.mul_le_mul (Nat.mul_le_mul_left C h1) h2
  exact le_trans (by exact_mod_cast hle) hj

/-- **Subexponential computability of Figure 1 (`fig:reduction`)**: `padReduce` is computable by a
multi-tape Turing machine in time and space bounded by a subexponential function of `|w|`. -/
theorem padReduce_computableInO_subexp :
    ∃ t : ℕ → ℕ, IsSubexponential t ∧
      ComputableInO padReduce encBits encPadWord (fun w => t w.length) (fun w => t w.length) := by
  obtain ⟨C, D, hO⟩ :=
    computableInPolyTime_makePaddingFromPow.exists_computableInO_pad computableInPolyTime_padExp
  refine ⟨fun j => C * 2 ^ (D * stage2 (stage1 j)) * (j + 1) ^ D,
    subexp_of_two_pow_padExp C D, ?_⟩
  exact hO.of_enc_eq fun w => by
    simp only [padReduce_eq, makePaddingFromPow_two_pow]

/-! ### Explicit Reversible Input-Preparation Circuit for `PromiseBQP → PromiseBQTIME` -/

/-- Exact bit lookup into `encPadWord x`: bit `k` is bit `k % 4` of `encPadSym x[k / 4]`. -/
theorem encPadWord_getD (x : List PadSym) (k : ℕ) :
    (encPadWord x).getD k false =
      if h : k / 4 < x.length then (encPadSym x[k / 4]).getD (k % 4) false else false := by
  induction x generalizing k with
  | nil => simp [encPadWord_apply]
  | cons a as ih =>
    simp only [encPadWord_apply, List.flatMap_cons]
    by_cases hk : k < 4
    · have hdiv : k / 4 = 0 := Nat.div_eq_of_lt hk
      have hmod : k % 4 = k := Nat.mod_eq_of_lt hk
      have hlt : k < (encPadSym a).length := by rw [encPadSym_length]; exact hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD]
      simp [hdiv, hmod]
    · have hge : (encPadSym a).length ≤ k := by rw [encPadSym_length]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
        ← List.getD_eq_getElem?_getD, encPadSym_length]
      have hrec := ih (k - 4)
      have hdiv : k / 4 = (k - 4) / 4 + 1 := by omega
      have hmod : k % 4 = (k - 4) % 4 := by omega
      rw [encPadWord_apply] at hrec
      rw [hrec, hdiv, hmod]
      by_cases hlt : (k - 4) / 4 < as.length
      · have hlt' : (k - 4) / 4 + 1 < (a :: as).length := by simp; omega
        simp [hlt]
      · have hlt' : ¬ ((k - 4) / 4 + 1 < (a :: as).length) := by simp; omega
        simp [hlt]

/-- Bitwise relationship between `encPadWord (makePadding m w)` and the all-zero payload template
`encPadWord (makePadding m (List.replicate w.length false))`. -/
theorem encPadWord_makePadding_getD {m : ℕ} {w : List Bool}
    (hw : w.length ≤ (uWord m).length) (k : ℕ) :
    (encPadWord (makePadding m w)).getD k false =
      ((encPadWord (makePadding m (List.replicate w.length false))).getD k false ^^
        (decide (k % 4 = 3 ∧ k / 4 < w.length) && w.getD (k / 4) false)) := by
  have hlen1 : (makePadding m w).length = (uWord m).length := makePadding_length hw
  have hlen0 : (makePadding m (List.replicate w.length false)).length = (uWord m).length :=
    makePadding_length (by simp [hw])
  rw [encPadWord_getD, encPadWord_getD]
  by_cases hr : k / 4 < (uWord m).length
  · have hr1 : k / 4 < (makePadding m w).length := by omega
    have hr0 : k / 4 < (makePadding m (List.replicate w.length false)).length := by omega
    simp only [hr1, hr0, ↓reduceDIte]
    have hfst1 : (makePadding m w)[k / 4].1 = (uWord m)[k / 4] := by
      have h := congrArg (fun l => l[k / 4]?) (makePadding_map_fst hw)
      rw [List.getElem?_map, List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr] at h
      exact Option.some.inj h
    have hfst0 : (makePadding m (List.replicate w.length false))[k / 4].1 = (uWord m)[k / 4] := by
      have h := congrArg (fun l => l[k / 4]?)
        (makePadding_map_fst (m := m) (w := List.replicate w.length false) (by simp [hw]))
      rw [List.getElem?_map, List.getElem?_eq_getElem hr0, List.getElem?_eq_getElem hr] at h
      exact Option.some.inj h
    have hsnd1 := congrArg (fun l => l[k / 4]?) (makePadding_map_snd hw)
    rw [List.getElem?_map, List.getElem?_eq_getElem hr1] at hsnd1
    have hsnd0 := congrArg (fun l => l[k / 4]?)
      (makePadding_map_snd (m := m) (w := List.replicate w.length false) (by simp [hw]))
    rw [List.getElem?_map, List.getElem?_eq_getElem hr0] at hsnd0
    by_cases hkw : k / 4 < w.length
    · have hl1 : (makePadding m w)[k / 4].2 = boolToLower w[k / 4] := by
        rw [List.getElem?_append_left (by simp [hkw]), List.getElem?_map,
          List.getElem?_eq_getElem hkw] at hsnd1
        exact Option.some.inj hsnd1
      have hl0 : (makePadding m (List.replicate w.length false))[k / 4].2 = .zero := by
        rw [List.getElem?_append_left (by simp [hkw]), List.getElem?_map,
          List.getElem?_replicate, ite_eq_left hkw] at hsnd0
        exact Option.some.inj hsnd0
      have hpair1 : (makePadding m w)[k / 4] = ((uWord m)[k / 4], boolToLower w[k / 4]) :=
        Prod.ext hfst1 hl1
      have hpair0 : (makePadding m (List.replicate w.length false))[k / 4] =
          ((uWord m)[k / 4], .zero) := Prod.ext hfst0 hl0
      rw [hpair1, hpair0, List.getD_eq_getElem _ _ hkw]
      have hmod : k % 4 < 4 := Nat.mod_lt k (by norm_num)
      cases (uWord m)[k / 4] <;> cases w[k / 4] <;>
        (rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with
          h | h | h | h <;> simp [h, hkw, encPadSym_eq, encUpper_eq, encLower_eq, boolToLower_eq])
    · have hl1 : (makePadding m w)[k / 4].2 = .pad := by
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate,
          ite_eq_left (by simp; omega)] at hsnd1
        exact Option.some.inj hsnd1
      have hl0 : (makePadding m (List.replicate w.length false))[k / 4].2 = .pad := by
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate,
          ite_eq_left (by simp; omega)] at hsnd0
        exact Option.some.inj hsnd0
      have hpair : (makePadding m w)[k / 4] =
          (makePadding m (List.replicate w.length false))[k / 4] :=
        Prod.ext (hfst1.trans hfst0.symm) (hl1.trans hl0.symm)
      simp [hpair, hkw]
  · have hr1 : ¬ (k / 4 < (makePadding m w).length) := by omega
    have hr0 : ¬ (k / 4 < (makePadding m (List.replicate w.length false)).length) := by omega
    have hkw : ¬ (k / 4 < w.length) := by omega
    simp [hr1, hr0, hkw]

/-- Classical reversible circuit over `{NOT, CNOT}` on `M + j` qubits that copies the `j`-bit input
`w` onto ancilla wires `M .. M + j - 1`, clears `0 .. M - 1`, writes the fixed template `baseBits`
onto `0 .. M - 1`, and copies `w[r]` into position `4 * r + 3` for each `r < j`. -/
@[expose] def prepGates (j M : ℕ) (baseBits : List Bool) : List GateCode :=
  (List.range j).map (fun r => (false, M + r, [r])) ++
  (List.range j).map (fun r => (false, r, [M + r])) ++
  ((List.range baseBits.length).filter (fun k => baseBits.getD k false)).map
    (fun k => (false, k, [])) ++
  (List.range j).map (fun r => (false, 4 * r + 3, [M + r]))

/-- `prepGates j M baseBits` is a well-formed classical circuit on `M + j` qubits. -/
theorem isClassical_prepGates {j M : ℕ} {baseBits : List Bool}
    (hj : 4 * j ≤ M) (hb : baseBits.length ≤ M) :
    GateCode.IsClassical (M + j) (prepGates j M baseBits) := by
  simp only [prepGates, GateCode.IsClassical.append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hr
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hr
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · intro g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    have hk' := (List.mem_range.mp (List.mem_filter.mp hk).1)
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hr
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

private theorem readBit_classicalRun_cnot_range {W j : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ r < j, f r < W) (hfg : ∀ r₁ < j, ∀ r₂ < j, f r₁ ≠ g r₂)
    (hinj : ∀ r₁ < j, ∀ r₂ < j, f r₁ = f r₂ → r₁ = r₂)
    (x : Fin W → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun ((List.range j).map (fun r => (false, f r, [g r]))) x) q =
      (if h : ∃ r < j, f r = q then readBit x q ^^ readBit x (g h.choose) else readBit x q) := by
  set gs := (List.range j).map (fun r => (false, f r, [g r]))
  have hlt : ∀ c ∈ gs, GateCode.target c < W := by
    intro c hc; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact hf r (List.mem_range.mp hr)
  have hnd : (gs.map GateCode.target).Nodup := by
    rw [List.map_map]
    refine (List.nodup_range (n := j)).map_on ?_
    intro r₁ hr₁ r₂ hr₂ heq
    exact hinj r₁ (List.mem_range.mp hr₁) r₂ (List.mem_range.mp hr₂) heq
  have hread : ∀ c₁ ∈ gs, ∀ c₂ ∈ gs, GateCode.target c₁ ∉ GateCode.controls c₂ := by
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hc₁
    obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hc₂
    simp only [GateCode.target_mk, GateCode.controls_mk, List.mem_singleton]
    exact hfg r₁ (List.mem_range.mp hr₁) r₂ (List.mem_range.mp hr₂)
  by_cases hex : ∃ r < j, f r = q
  · rw [dite_eq_left hex]
    have hmem : (false, f hex.choose, [g hex.choose]) ∈ gs :=
      List.mem_map.mpr ⟨hex.choose, List.mem_range.mpr hex.choose_spec.1, rfl⟩
    have hbit := GateCode.readBit_classicalRun_of_mem hlt hnd hread x hmem
    simpa [hex.choose_spec.2] using hbit
  · rw [dite_eq_right hex]
    refine GateCode.readBit_classicalRun_of_forall_ne (fun c hc => ?_) x
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact fun heq => hex ⟨r, List.mem_range.mp hr, heq⟩

private theorem readBit_classicalRun_not_filter {W : ℕ} {bs : List Bool} (hbs : bs.length ≤ W)
    (x : Fin W → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun
      (((List.range bs.length).filter (fun k => bs.getD k false)).map (fun k => (false, k, []))) x)
      q = (readBit x q ^^ bs.getD q false) := by
  set gs := ((List.range bs.length).filter (fun k => bs.getD k false)).map (fun k => (false, k, []))
  have hlt : ∀ c ∈ gs, GateCode.target c < W := by
    intro c hc; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    have := List.mem_range.mp (List.mem_filter.mp hk).1
    simp only [GateCode.target_mk]; omega
  have hnd : (gs.map GateCode.target).Nodup := by
    rw [List.map_map]
    have hcomp : (GateCode.target ∘ fun k : ℕ => (false, k, ([] : List ℕ))) = id := rfl
    rw [hcomp, List.map_id]
    exact (List.nodup_range).filter _
  have hread : ∀ c₁ ∈ gs, ∀ c₂ ∈ gs, GateCode.target c₁ ∉ GateCode.controls c₂ := by
    intro c₁ _ c₂ hc₂
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc₂
    simp
  by_cases hq : bs.getD q false = true
  · have hqlt : q < bs.length := by
      by_contra hge
      rw [List.getD_eq_default bs false (not_lt.mp hge)] at hq
      simp at hq
    have hmem : (false, q, []) ∈ gs :=
      List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_range.mpr hqlt, hq⟩, rfl⟩
    have hbit := GateCode.readBit_classicalRun_of_mem hlt hnd hread x hmem
    rw [hq]; simpa using hbit
  · have hqf : bs.getD q false = false := Bool.eq_false_iff.mpr hq
    rw [hqf, Bool.xor_false]
    refine GateCode.readBit_classicalRun_of_forall_ne (fun c hc => ?_) x
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    have hkt := (List.mem_filter.mp hk).2
    intro heq
    have : k = q := heq
    subst this
    exact hq hkt

/-- Action of `prepGates` on `inputState (M + j) w`: wires `0 .. M - 1` hold
`inputState M (encPadWord (padReduce w))`. -/
theorem classicalRun_prepGates_readBit (w : List Bool) {M : ℕ}
    (hM : (encPadWord (padReduce w)).length ≤ M) (q : ℕ) (hq : q < M) :
    let j := w.length
    let baseBits := encPadWord (makePadding (stage2 (stage1 j)) (List.replicate j false))
    readBit (GateCode.classicalRun (prepGates j M baseBits) (inputState (M + j) w)) q =
      (encPadWord (padReduce w)).getD q false := by
  intro j baseBits
  have hi : 2 ≤ stage1 j := two_le_stage1 j
  have hm : 1 ≤ stage2 (stage1 j) := stage2_pos hi
  have hj_le_u : j ≤ (uWord (stage2 (stage1 j))).length := by
    have h1 := le_two_pow_stage1 j
    have h2 : stage1 j ≤ stage2 (stage1 j) := by
      have hd := stage2D_ge_three hi
      simp only [stage2_eq]; nlinarith
    exact h1.trans ((Nat.pow_le_pow_right (by norm_num) h2).trans (uWord_length_ge_two_pow_mul hm))
  have hlen_pad : (encPadWord (padReduce w)).length = 4 * (uWord (stage2 (stage1 j))).length := by
    rw [encPadWord_length, padReduce_length, padReduceLen_eq]
  have hlen_base : baseBits.length = 4 * (uWord (stage2 (stage1 j))).length := by
    rw [encPadWord_length, makePadding_length (by simp [hj_le_u])]
  have hb_le_M : baseBits.length ≤ M := by omega
  have h4j_le_M : 4 * j ≤ M := by omega
  -- Unfold the 4 stages of `prepGates`
  simp only [prepGates, GateCode.classicalRun_append]
  set x0 : Fin (M + j) → Bool := inputState (M + j) w
  set x1 := GateCode.classicalRun ((List.range j).map (fun r => (false, M + r, [r]))) x0
  set x2 := GateCode.classicalRun ((List.range j).map (fun r => (false, r, [M + r]))) x1
  set x3 := GateCode.classicalRun
    (((List.range baseBits.length).filter (fun k => baseBits.getD k false)).map
      (fun k => (false, k, []))) x2
  -- Stage 1 characterization
  have hx1 : ∀ p, readBit x1 p =
      if p < j then w.getD p false
      else if M ≤ p ∧ p < M + j then w.getD (p - M) false
      else false := by
    intro p
    rw [readBit_classicalRun_cnot_range (fun r hr => by omega) (fun r₁ hr₁ r₂ hr₂ => by omega)
      (fun r₁ _ r₂ _ h => by omega)]
    have hx0 : ∀ c, readBit x0 c = w.getD c false := fun c =>
      readBit_inputState (by omega) c
    by_cases hex : ∃ r < j, M + r = p
    · rw [dite_eq_left hex]
      have hr : hex.choose < j := hex.choose_spec.1
      have hpeq : M + hex.choose = p := hex.choose_spec.2
      have hnotlt : ¬ p < j := by omega
      have hrange : M ≤ p ∧ p < M + j := by omega
      have hsub : p - M = hex.choose := by omega
      rw [hx0 p, hx0 hex.choose, List.getD_eq_default w false (by omega), Bool.false_xor]
      simp [hnotlt, hrange, hsub]
    · rw [dite_eq_right hex, hx0 p]
      by_cases hlt : p < j
      · simp [hlt]
      · have hnotr : ¬ (M ≤ p ∧ p < M + j) := fun ⟨h1, h2⟩ =>
          hex ⟨p - M, by omega, by omega⟩
        rw [List.getD_eq_default w false (by omega)]
        simp [hlt, hnotr]
  -- Stage 2 characterization
  have hx2 : ∀ p, readBit x2 p =
      if M ≤ p ∧ p < M + j then w.getD (p - M) false else false := by
    intro p
    rw [readBit_classicalRun_cnot_range (fun r hr => by omega) (fun r₁ hr₁ r₂ hr₂ => by omega)
      (fun r₁ _ r₂ _ h => h)]
    by_cases hex : ∃ r < j, r = p
    · rw [dite_eq_left hex]
      have hr : hex.choose < j := hex.choose_spec.1
      have hpeq : hex.choose = p := hex.choose_spec.2
      have hnotr : ¬ (M ≤ p ∧ p < M + j) := by omega
      rw [hx1 p, hx1 (M + hex.choose)]
      simp [hpeq, hnotr, show ¬ M + p < j by omega]
    · rw [dite_eq_right hex, hx1 p]
      have hnotlt : ¬ p < j := fun h => hex ⟨p, h, rfl⟩
      simp [hnotlt]
  -- Stage 3 characterization
  have hx3 : ∀ p, readBit x3 p =
      if p < M then baseBits.getD p false
      else if M ≤ p ∧ p < M + j then w.getD (p - M) false
      else false := by
    intro p
    rw [readBit_classicalRun_not_filter (by omega), hx2 p]
    by_cases hpM : p < M
    · have hnot : ¬ (M ≤ p ∧ p < M + j) := by omega
      simp [hpM, hnot]
    · rw [List.getD_eq_default baseBits false (by omega), Bool.xor_false]
      simp [hpM]
  -- Stage 4 at wire `q < M`
  rw [readBit_classicalRun_cnot_range (fun r hr => by omega) (fun r₁ hr₁ r₂ hr₂ => by omega)
    (fun r₁ _ r₂ _ h => by omega)]
  simp only [padReduce_eq]
  rw [encPadWord_makePadding_getD hj_le_u q]
  by_cases hex : ∃ r < j, 4 * r + 3 = q
  · rw [dite_eq_left hex]
    have hr : hex.choose < j := hex.choose_spec.1
    have hqeq : 4 * hex.choose + 3 = q := hex.choose_spec.2
    have hdiv : q / 4 = hex.choose := by omega
    have hmod : q % 4 = 3 := by omega
    rw [hx3 q, hx3 (M + hex.choose)]
    simp [baseBits, j, hq, show ¬ M + hex.choose < M by omega, hr, hdiv, hmod]
  · rw [dite_eq_right hex, hx3 q]
    have hnotcond : ¬ (q % 4 = 3 ∧ q / 4 < j) := fun ⟨h1, h2⟩ =>
      hex ⟨q / 4, h2, by omega⟩
    have hdec : (decide (q % 4 = 3 ∧ q / 4 < w.length)) = false := by
      rw [decide_eq_false_iff_not]; exact hnotcond
    simp [baseBits, j, hq, hdec]

/-- `prepGates` is polynomial-time computable from `(j, M, baseBits)` (with `j, M` in unary). -/
theorem computableInPolyTime_prepGates :
    ComputableInPolyTime
      (fun t : (ℕ × ℕ) × List Bool => prepGates t.1.1 t.1.2 t.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encGateCode) := by
  let encIn := encPair (encPair encUnary encUnary) encBits
  have hj : ComputableInPolyTime (fun t : (ℕ × ℕ) × List Bool => t.1.1) encIn encUnary :=
    (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encBits)
  have hM : ComputableInPolyTime (fun t : (ℕ × ℕ) × List Bool => t.1.2) encIn encUnary :=
    (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encBits)
  have hb : ComputableInPolyTime (fun t : (ℕ × ℕ) × List Bool => t.2) encIn encBits :=
    snd (encPair encUnary encUnary) encBits
  have h1 : ComputableInPolyTime
      (fun t : (ℕ × ℕ) × List Bool => (List.range t.1.1).map (fun r => (false, t.1.2 + r, [r])))
      encIn (encList encGateCode) := by
    have hbody : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ => (false, p.1.1.2 + p.2, [p.2]))
        (encPair encIn encUnary) encGateCode := by
      have hpM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.1.2)
          (encPair encIn encUnary) encUnary := hM.comp (fst encIn encUnary)
      have hpr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.2)
          (encPair encIn encUnary) encUnary := snd encIn encUnary
      have hsing : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => [p.2])
          (encPair encIn encUnary) (encList encUnary) :=
        (cons encUnary).comp (hpr.prod (const []))
      exact (const false).prod ((unary_add' hpM hpr).prod hsing)
    exact mapWith hbody id' (range.comp hj)
  have h2 : ComputableInPolyTime
      (fun t : (ℕ × ℕ) × List Bool => (List.range t.1.1).map (fun r => (false, r, [t.1.2 + r])))
      encIn (encList encGateCode) := by
    have hbody : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ => (false, p.2, [p.1.1.2 + p.2]))
        (encPair encIn encUnary) encGateCode := by
      have hpM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.1.2)
          (encPair encIn encUnary) encUnary := hM.comp (fst encIn encUnary)
      have hpr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.2)
          (encPair encIn encUnary) encUnary := snd encIn encUnary
      have hsing : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => [p.1.1.2 + p.2])
          (encPair encIn encUnary) (encList encUnary) :=
        (cons encUnary).comp ((unary_add' hpM hpr).prod (const []))
      exact (const false).prod (hpr.prod hsing)
    exact mapWith hbody id' (range.comp hj)
  have h3 : ComputableInPolyTime
      (fun t : (ℕ × ℕ) × List Bool =>
        ((List.range t.2.length).filter (fun k => t.2.getD k false)).map
          (fun k => (false, k, [])))
      encIn (encList encGateCode) := by
    have hfilt : ComputableInPolyTime
        (fun t : (ℕ × ℕ) × List Bool =>
          (List.range t.2.length).filter (fun k => t.2.getD k false))
        encIn (encList encUnary) :=
      filterWithInput (range.comp (length_bits.comp hb))
        (bitsGetDWithInput (hb.comp (fst encIn encUnary)) (snd encIn encUnary) false)
    have hbody : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ => (false, p.2, ([] : List ℕ)))
        (encPair encIn encUnary) encGateCode :=
      (const false).prod ((snd encIn encUnary).prod (const []))
    exact mapWith hbody id' hfilt
  have h4 : ComputableInPolyTime
      (fun t : (ℕ × ℕ) × List Bool =>
        (List.range t.1.1).map (fun r => (false, 4 * r + 3, [t.1.2 + r])))
      encIn (encList encGateCode) := by
    have hbody : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ => (false, 4 * p.2 + 3, [p.1.1.2 + p.2]))
        (encPair encIn encUnary) encGateCode := by
      have hpM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.1.2)
          (encPair encIn encUnary) encUnary := hM.comp (fst encIn encUnary)
      have hpr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.2)
          (encPair encIn encUnary) encUnary := snd encIn encUnary
      have h4r : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => 4 * p.2 + 3)
          (encPair encIn encUnary) encUnary :=
        unary_add' (unary_mul' (const 4) hpr) (const 3)
      have hsing : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => [p.1.1.2 + p.2])
          (encPair encIn encUnary) (encList encUnary) :=
        (cons encUnary).comp ((unary_add' hpM hpr).prod (const []))
      exact (const false).prod (h4r.prod hsing)
    exact mapWith hbody id' (range.comp hj)
  exact (listAppend encGateCode).comp
    (((listAppend encGateCode).comp (((listAppend encGateCode).comp (h1.prod h2)).prod h3)).prod h4)

end Papers.arxiv_2505_08462
