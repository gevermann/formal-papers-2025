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

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import Papers.arxiv_2507_13222.AMReduction
public import Papers.arxiv_2507_13222.ClockedReduction
public import Papers.arxiv_2507_13222.Enumerability
public import Papers.arxiv_2507_13222.PittValiant
public import Papers.arxiv_2507_13222.Universal

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.RP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main NP-Hardness Tradeoff Theorem and Corollaries

Formalizes Section 4 (`NP-hardness.tex:116-175`) and `cor:dichotomy` (`intro.tex:291-297`) of
`arXiv:2507.13222`:

* **Tagged universal language `taggedUniversalNTIME p`**: accepts all `false :: _` strings (ensuring
  a witness at every length `n ≥ 1`, hence `vcDim = 1` for all `n ≥ 1`) while coinciding identically
  with `universalNTIME p` on every framed reduction image `frame (eDesc d) ++ ...`.
* **Theorem `thm_NP_formal`** (`concept-class.tex:24-33`, `NP-hardness.tex:116-132`): for every
  time-constructible monotone growth function `p(n) ≥ n`, the concept class `npHardClass p`
  achieves `vcDim = 1` for all `n ≥ 1`, `NTIME(p log p, p)`-enumerability, `O(1/ε)`-sample
  `2^{O(p(n))}`-time learning, `O(p(n)/ε)`-sample efficient learning, `O(p(n))`-size decision trees,
  and both exact and clocked `RTIME` collapses for `taggedUniversalNTIME p` and every
  `L ∈ NTIME(p)`.
* **Corollary `cor_np_neq_rp`** (`NP-hardness.tex:134-148`): assuming `NP ≠ RP`, no polynomial-time
  algorithm (with arbitrary, possibly uncomputable `samples n = O(log n)`) learns `npHardClass id`
  to error `eccErrorConst justesenECC`.
* **Corollary `cor_dichotomy`** (`intro.tex:291-297`): equivalence between `RP = NP` and
  polynomial-time `O(vcDim)`-sample (or `Φ(vcDim)`-sample) learning of `NP`-enumerable classes.
* **`RandomizedETH` and Corollary `cor_randomized_ETH`** (`NP-hardness.tex:150-161`): exponential
  time-sample tradeoff for `satHardClass` assuming `SAT ∉ RTIME(2^{δ₀ n})`.
* **Corollary `cor_exp_lower_bound_NP`** (`NP-hardness.tex:163-171`): exponential time-sample
  tradeoff for `npHardClass p.eval` assuming some `L ∈ NTIME(p.eval)` requires `2^{Ω(p.eval n)}`
  randomized time.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Logic.PL Cslib.MachineLearning Cslib.MachineLearning.PACLearning
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open scoped ENNReal NNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Linear-time transducers and arithmetic clock helpers -/

/-- Returns `true` iff the bitstring starts with `false`. -/
@[expose] def headIsFalse : List Bool → Bool
  | false :: _ => true
  | _ => false

/-- Returns `true` iff the bitstring starts with `true`. -/
@[expose] def headIsTrue : List Bool → Bool
  | true :: _ => true
  | _ => false

theorem headIsTrue_nil : headIsTrue [] = false := rfl

theorem headIsTrue_cons (b : Bool) (xs : List Bool) : headIsTrue (b :: xs) = b := by cases b <;> rfl

private def headIsFalseT : Transducer Bool (Option Bool) where
  q₀ := none
  step
    | none, b => (some (!b), [])
    | some r, _ => (some r, [])
  final q := [q.getD false]
  length_step_le q _ := by cases q <;> simp
  length_final_le _ := by simp

private theorem run_headIsFalseT_some (r : Bool) (w : List Bool) :
    headIsFalseT.run (some r) w = [r] := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem run_headIsFalseT_none (w : List Bool) :
    headIsFalseT.run none w = [headIsFalse w] := by
  cases w with
  | nil => rfl
  | cons b ws =>
    rw [Transducer.run_cons]
    change [] ++ headIsFalseT.run (some (!b)) ws = _
    rw [List.nil_append, run_headIsFalseT_some]
    cases b <;> rfl

/-- `headIsFalse` is computable in linear time. -/
theorem computableInO_headIsFalse :
    ComputableInO headIsFalse encBits encBool (fun w => w.length) (fun w => w.length) :=
  (ComputableInDegree.of_transducer headIsFalseT fun w => by
    rw [encBool_apply, encBits_apply]; exact (run_headIsFalseT_none w).symm).inO_one

private def headIsTrueT : Transducer Bool (Option Bool) where
  q₀ := none
  step
    | none, b => (some b, [])
    | some r, _ => (some r, [])
  final q := [q.getD false]
  length_step_le q _ := by cases q <;> simp
  length_final_le _ := by simp

private theorem run_headIsTrueT_some (r : Bool) (w : List Bool) :
    headIsTrueT.run (some r) w = [r] := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem run_headIsTrueT_none (w : List Bool) :
    headIsTrueT.run none w = [headIsTrue w] := by
  cases w with
  | nil => rfl
  | cons b ws =>
    rw [Transducer.run_cons]
    change [] ++ headIsTrueT.run (some b) ws = _
    rw [List.nil_append, run_headIsTrueT_some]
    cases b <;> rfl

/-- `headIsTrue` is computable in linear time. -/
theorem computableInO_headIsTrue :
    ComputableInO headIsTrue encBits encBool (fun w => w.length) (fun w => w.length) :=
  (ComputableInDegree.of_transducer headIsTrueT fun w => by
    rw [encBool_apply, encBits_apply]; exact (run_headIsTrueT_none w).symm).inO_one

private def bitsTailT : Transducer Bool Bool where
  q₀ := false
  step q b := (true, if q then [b] else [])
  final _ := []
  length_step_le q _ := by cases q <;> simp
  length_final_le _ := by simp

private theorem run_bitsTailT_true (w : List Bool) : bitsTailT.run true w = w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    rw [Transducer.run_cons]
    change [b] ++ bitsTailT.run true ws = b :: ws
    rw [ih]; rfl

private theorem run_bitsTailT_false (w : List Bool) : bitsTailT.run false w = w.tail := by
  cases w with
  | nil => rfl
  | cons _ ws =>
    rw [Transducer.run_cons]
    change [] ++ bitsTailT.run true ws = ws
    rw [List.nil_append, run_bitsTailT_true]

/-- `List.tail` on bitstrings is computable in linear time. -/
theorem computableInO_bitsTail :
    ComputableInO (List.tail : List Bool → List Bool) encBits encBits
      (fun w => w.length) (fun w => w.length) :=
  (ComputableInDegree.of_transducer bitsTailT fun w => by
    rw [encBits_apply, encBits_apply]; exact (run_bitsTailT_false w).symm).inO_one

private def frameT : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), [true, b])
  final _ := [false]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem run_frameT (w : List Bool) : frameT.run () w = frame w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    rw [Transducer.run_cons]
    change [true, b] ++ frameT.run () ws = true :: b :: frame ws
    rw [ih]; rfl

/-- `frame` on bitstrings is computable in linear time. -/
theorem computableInO_frame :
    ComputableInO frame encBits encBits (fun w => w.length) (fun w => w.length) :=
  (ComputableInDegree.of_transducer frameT fun w => by
    rw [encBits_apply, encBits_apply]; exact (run_frameT w).symm).inO_one

private def divConstT (k : ℕ) (hk : 0 < k) : Transducer Bool (Fin k) where
  q₀ := ⟨0, hk⟩
  step r _ := if h : r.val + 1 = k then (⟨0, hk⟩, [true]) else (⟨r.val + 1, by omega⟩, [])
  final _ := []
  length_step_le r _ := by split_ifs <;> simp
  length_final_le _ := by simp

private theorem run_divConstT {k : ℕ} (hk : 0 < k) (r : Fin k) (n : ℕ) :
    (divConstT k hk).run r (List.replicate n true) = List.replicate ((r.val + n) / k) true := by
  induction n generalizing r with
  | zero =>
    simp only [List.replicate_zero, Transducer.run_nil, divConstT, add_zero,
      Nat.div_eq_of_lt r.isLt]
  | succ n ih =>
    rw [List.replicate_succ, Transducer.run_cons]
    by_cases h : r.val + 1 = k
    · have hstep : (divConstT k hk).step r true = (⟨0, hk⟩, [true]) := by simp [divConstT, h]
      rw [hstep, ih ⟨0, hk⟩, zero_add]
      have hdiv : (r.val + (n + 1)) / k = n / k + 1 := by
        rw [show r.val + (n + 1) = n + k by omega, Nat.add_div_right _ hk]
      rw [hdiv, List.replicate_succ]; rfl
    · have hstep : (divConstT k hk).step r true = (⟨r.val + 1, by omega⟩, []) := by
        simp [divConstT, h]
      rw [hstep, ih ⟨r.val + 1, by omega⟩, List.nil_append]
      congr 1; dsimp only; congr 1; omega

/-- Division by a positive constant `k` in unary is computable in linear time. -/
theorem computableInO_div_const_unary (k : ℕ) (hk : 0 < k) :
    ComputableInO (fun n : ℕ => n / k) encUnary encUnary (fun n => n) (fun n => n) :=
  ((ComputableInDegree.of_transducer (f := fun n : ℕ => n / k) (encIn := encUnary)
    (encMid := encUnary) (divConstT k hk) fun n => by
      simp only [encUnary_apply]
      simpa [divConstT] using (run_divConstT hk ⟨0, hk⟩ n).symm).inO_one).mono 1
    (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
    (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)

/-- `n ↦ Nat.log 2 (n + 1) + 1` in unary is computable in linear time. -/
theorem computableInO_log_succ_unary :
    ComputableInO (fun n : ℕ => Nat.log 2 (n + 1) + 1) encUnary encUnary
      (fun n => n) (fun n => n) := by
  have hsucc : ComputableInO (fun n : ℕ => n + 1) encUnary encUnary (fun n => n) (fun n => n) := by
    refine ((ComputableInO.of_eq (f := id) (encIn := encUnary) (encMid := encUnary)
      fun _ => rfl).append (ComputableInO.const (encIn := encUnary) (encMid := encUnary) 1)
      (encOut := encUnary) (g := fun n => n + 1) fun n => by
        simp only [id_eq, encUnary_apply, List.replicate_add]).mono 4
      (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
      (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
  have hnat := ComputableInO.unaryToNat.comp hsucc
  have hlen := ComputableInO.lengthUnary.comp_linear
    ((ComputableInO.of_eq (f := encNat) (encIn := encNat) (encMid := encBits)
      fun _ => rfl).comp_linear hnat)
  refine (hlen.of_enc_eq fun n => ?_).mono 4 (fun n => by omega) (fun n => by omega)
  simp only [Function.comp_apply, encNat_apply, Nat.size_eq_bits_len, size_succ_eq_log_succ]

/-- `n ↦ c * (Nat.log 2 (n + 1) + 1) + c` in unary is computable in linear time. -/
theorem computableInO_affine_log_unary (c : ℕ) :
    ComputableInO (fun n : ℕ => c * (Nat.log 2 (n + 1) + 1) + c) encUnary encUnary
      (fun n => n) (fun n => n) := by
  have hmul : ComputableInO (fun n : ℕ => c * (Nat.log 2 (n + 1) + 1)) encUnary encUnary
      (fun n => n) (fun n => n) := by
    have hraw := (computableInO_const_mul_unary c).comp computableInO_log_succ_unary
    refine hraw.mono 4 (fun n => ?_) (fun n => ?_)
    all_goals
      have hlog : Nat.log 2 (n + 1) + 1 ≤ n + 1 := by
        have := Nat.log_lt_self 2 (Nat.succ_ne_zero n); rw [Nat.succ_eq_add_one] at this; omega
      omega
  refine (hmul.append (ComputableInO.const (encIn := encUnary) (encMid := encUnary) c)
    (encOut := encUnary) (g := fun n => c * (Nat.log 2 (n + 1) + 1) + c) fun n => by
      simp only [encUnary_apply, List.replicate_add]).mono 4
    (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
    (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)

/-- `n ↦ 2 ^ (n / k)` from unary to binary is computable in linear time. -/
theorem computableInO_two_pow_div_unary (k : ℕ) (hk : 0 < k) :
    ComputableInO (fun n : ℕ => 2 ^ (n / k)) encUnary encNat (fun n => n) (fun n => n) := by
  have h := (ComputableInDegree.two_pow_length encUnary).inO_one.comp
    (computableInO_div_const_unary k hk)
  refine (h.of_enc_eq fun n => by
    simp only [Function.comp_apply, encUnary_apply, List.length_replicate]).mono 2
    (fun n => by simp only [encUnary_apply, List.length_replicate]; have :=
      Nat.div_le_self n k; omega)
    (fun n => by simp only [encUnary_apply, List.length_replicate]; have :=
      Nat.div_le_self n k; omega)

/-- `n ↦ (n + 1) ^ d` from unary to binary is computable in linear time. -/
theorem computableInO_succ_pow_unary_nat (d : ℕ) :
    ComputableInO (fun n : ℕ => (n + 1) ^ d) encUnary encNat (fun n => n) (fun n => n) := by
  have hpow : ComputableInPolyTime (fun m : ℕ => (m + 1) ^ d) encNat encNat := by
    have h1 : ComputableInPolyTime (fun m : ℕ => m + 1) encNat encNat :=
      ComputableInPolyTime.binary_add' .id' (.const 1)
    induction d with
    | zero => simpa using ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 1
    | succ d ih => simpa only [pow_succ] using ComputableInPolyTime.binary_mul' ih h1
  obtain ⟨dp, _, hdeg⟩ := hpow.exists_degree
  obtain ⟨Cp, hCp⟩ := exists_pow_length_encNat_le dp
  refine (hdeg.inO.comp ComputableInO.unaryToNat).mono (Cp + 2) (fun n => ?_) (fun n => ?_)
  all_goals
    have h1 := hCp n
    nlinarith only [h1]

/-- Polynomial evaluation `q.eval` from binary to binary is polynomial-time. -/
theorem computableInPolyTime_binary_eval (q : Polynomial ℕ) :
    ComputableInPolyTime q.eval encNat encNat := by
  have hsum : ∀ k : ℕ,
      ComputableInPolyTime (fun n => ∑ i ∈ Finset.range k, q.coeff i * n ^ i) encNat encNat := by
    intro k
    induction k with
    | zero => simpa using ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 0
    | succ k ih =>
      have hpow : ∀ j : ℕ, ComputableInPolyTime (fun n : ℕ => n ^ j) encNat encNat := by
        intro j
        induction j with
        | zero => simpa using ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 1
        | succ j ihj =>
          simpa only [pow_succ] using ComputableInPolyTime.binary_mul' ihj .id'
      have hterm := ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) (q.coeff k)) (hpow k)
      have hadd := ComputableInPolyTime.binary_add' ih hterm
      exact hadd.of_enc_eq fun n => by simp [Finset.sum_range_succ]
  exact (hsum (q.natDegree + 1)).of_enc_eq fun n => by
    rw [Polynomial.eval_eq_sum_range]

/-- Every polynomial `q : Polynomial ℕ` with `∀ n, n ≤ q.eval n` is time-constructible. -/
theorem timeConstructible_polynomial_eval {q : Polynomial ℕ} (hq : ∀ n, n ≤ q.eval n) :
    TimeConstructible q.eval := by
  obtain ⟨d, _, hdeg⟩ := (computableInPolyTime_binary_eval q).exists_degree
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le d
  have hcomp := hdeg.inO.comp ComputableInO.lengthNat
  refine TimeConstructible.of_computableInO (C + 2)
    (hcomp.of_enc_eq fun _ => rfl) (s := fun n => n + ((encNat n).length + 1) ^ d)
    (fun x => ?_) (fun _ => le_rfl)
  have h1 := hC x.length
  have h2 := hq x.length
  nlinarith only [h1, h2]

/-- `n ↦ q.eval n` from unary to binary is computable in linear time `O(n)`. -/
theorem computableInO_poly_eval_unary_nat (q : Polynomial ℕ) :
    ComputableInO q.eval encUnary encNat (fun n => n) (fun n => n) := by
  obtain ⟨d, _, hdeg⟩ := (computableInPolyTime_binary_eval q).exists_degree
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le d
  refine (hdeg.inO.comp ComputableInO.unaryToNat).mono (C + 2) (fun n => ?_) (fun n => ?_)
  all_goals
    have h1 := hC n
    nlinarith only [h1]

/-- `n ↦ q.eval n` from unary to unary is computable in time `O(q.eval n + n)`. -/
theorem computableInO_poly_eval_unary (q : Polynomial ℕ) :
    ComputableInO q.eval encUnary encUnary (fun n => q.eval n + n) (fun n => q.eval n + n) := by
  refine (ComputableInO.natToUnary.comp (computableInO_poly_eval_unary_nat q)).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-- `n ↦ q.eval n / k` from unary to unary is computable in time `O(q.eval n + n)`. -/
theorem computableInO_poly_div_unary (q : Polynomial ℕ) (k : ℕ) (hk : 0 < k) :
    ComputableInO (fun n => q.eval n / k) encUnary encUnary
      (fun n => q.eval n + n) (fun n => q.eval n + n) := by
  refine ((computableInO_div_const_unary k hk).comp (computableInO_poly_eval_unary q)).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-- `n ↦ 2 ^ (q.eval n / k)` from unary to binary is computable in time `O(q.eval n + n)`. -/
theorem computableInO_two_pow_poly_div_unary (q : Polynomial ℕ) (k : ℕ) (hk : 0 < k) :
    ComputableInO (fun n => 2 ^ (q.eval n / k)) encUnary encNat
      (fun n => q.eval n + n) (fun n => q.eval n + n) := by
  refine ((computableInO_two_pow_div_unary k hk).comp (computableInO_poly_eval_unary q)).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-- `n ↦ 2 ^ (n / k + 1)` from unary to binary is computable in linear time. -/
theorem computableInO_two_pow_div_succ_unary (k : ℕ) (hk : 0 < k) :
    ComputableInO (fun n : ℕ => 2 ^ (n / k + 1)) encUnary encNat (fun n => n) (fun n => n) := by
  have hdiv1 : ComputableInO (fun n : ℕ => n / k + 1) encUnary encUnary
      (fun n => n) (fun n => n) := by
    refine ((computableInO_div_const_unary k hk).append
      (ComputableInO.const (encIn := encUnary) (encMid := encUnary) 1)
      (encOut := encUnary) (g := fun n => n / k + 1) fun n => by
        simp only [encUnary_apply, List.replicate_add]).mono 4
      (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
      (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
  have h := (ComputableInDegree.two_pow_length encUnary).inO_one.comp hdiv1
  refine (h.of_enc_eq fun n => by
    simp only [Function.comp_apply, encUnary_apply, List.length_replicate]).mono 2
    (fun n => by
      simp only [encUnary_apply, List.length_replicate]
      have := Nat.div_le_self n k; omega)
    (fun n => by
      simp only [encUnary_apply, List.length_replicate]
      have := Nat.div_le_self n k; omega)

/-- `n ↦ 2 ^ (q.eval n / k + 1)` from unary to binary is computable in time `O(q.eval n + n)`. -/
theorem computableInO_two_pow_poly_div_succ_unary (q : Polynomial ℕ) (k : ℕ) (hk : 0 < k) :
    ComputableInO (fun n => 2 ^ (q.eval n / k + 1)) encUnary encNat
      (fun n => q.eval n + n) (fun n => q.eval n + n) := by
  refine ((computableInO_two_pow_div_succ_unary k hk).comp
    (computableInO_poly_eval_unary q)).mono 2 (fun _ => by omega) (fun _ => by omega)

/-- Every polynomial `(n + 1) ^ d` is dominated by a constant multiple of `2 ^ (n / k)`. -/
theorem exists_le_mul_two_pow_div (d k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ n : ℕ, (n + 1) ^ d ≤ C * 2 ^ (n / k) := by
  obtain ⟨C0, hC0⟩ := PolynomiallyBounded.exists_le_mul_two_pow (p := fun u => (u + 1) ^ d)
    (by fun_prop)
  refine ⟨C0 * k ^ d, fun n => ?_⟩
  have h1 : n + 1 ≤ k * (n / k + 1) := by
    have := Nat.lt_mul_div_succ n hk; omega
  calc (n + 1) ^ d ≤ (k * (n / k + 1)) ^ d := Nat.pow_le_pow_left h1 d
    _ = k ^ d * (n / k + 1) ^ d := mul_pow ..
    _ ≤ k ^ d * (C0 * 2 ^ (n / k)) := Nat.mul_le_mul_left _ (hC0 (n / k))
    _ = C0 * k ^ d * 2 ^ (n / k) := by ring

/-- Padding and stretch inequalities for any polynomial `q : Polynomial ℕ` with `∀ n, n ≤ q.eval n`:
1. `∀ k, ∃ c, ∀ n, k * (q.eval n + 1) ≤ q.eval (c * n + c)`.
2. `∀ c, ∃ C, ∀ n, q.eval (c * n + c) ≤ C * (q.eval n + 1)`. -/
theorem polynomial_pad_and_stretch {q : Polynomial ℕ} (hq : ∀ n, n ≤ q.eval n) :
    (∀ k : ℕ, ∃ c : ℕ, ∀ n : ℕ, k * (q.eval n + 1) ≤ q.eval (c * n + c)) ∧
    (∀ c : ℕ, ∃ C : ℕ, ∀ n : ℕ, q.eval (c * n + c) ≤ C * (q.eval n + 1)) := by
  set d := q.natDegree
  set S := ∑ i ∈ Finset.range (d + 1), q.coeff i
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hconst : ∀ n, q.eval n = q.coeff 0 := fun n => by
      rw [Polynomial.eval_eq_sum_range]; simp [d, hd0]
    have := hq (q.coeff 0 + 1)
    rw [hconst] at this; omega
  have hlead : 1 ≤ q.coeff d := by
    have hne : q ≠ 0 := fun h0 => by have := hq 1; simp [h0] at this
    exact Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne)
  have hlo : ∀ m : ℕ, m ^ d ≤ q.eval m := fun m => by
    rw [Polynomial.eval_eq_sum_range]
    have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    have hle := Finset.single_le_sum (f := fun i => q.coeff i * m ^ i)
      (fun _ _ => Nat.zero_le _) hmem
    exact (Nat.le_mul_of_pos_left _ hlead).trans hle
  have hhi : ∀ m : ℕ, q.eval m ≤ S * (m + 1) ^ d := fun m => by
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ i ∈ Finset.range (d + 1), q.coeff i * m ^ i
        ≤ ∑ i ∈ Finset.range (d + 1), q.coeff i * (m + 1) ^ d := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          exact (Nat.pow_le_pow_left (Nat.le_succ m) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      _ = S * (m + 1) ^ d := (Finset.sum_mul ..).symm
  constructor
  · intro k
    refine ⟨k * (S + 1) + 1, fun n => ?_⟩
    set c := k * (S + 1) + 1
    have hc1 : 1 ≤ c := Nat.succ_pos _
    have hc_pow : c ≤ c ^ d := by
      simpa only [pow_one] using Nat.pow_le_pow_right hc1 hd_pos
    calc k * (q.eval n + 1) ≤ k * ((S + 1) * (n + 1) ^ d) := by
          refine Nat.mul_le_mul_left k ?_
          have := hhi n
          have : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos n)
          rw [Nat.add_mul, Nat.one_mul]; omega
      _ = (k * (S + 1)) * (n + 1) ^ d := (Nat.mul_assoc ..).symm
      _ ≤ c ^ d * (n + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
      _ = (c * (n + 1)) ^ d := (mul_pow ..).symm
      _ = (c * n + c) ^ d := by ring_nf
      _ ≤ q.eval (c * n + c) := hlo _
  · intro c
    refine ⟨S * (2 * (c + 1)) ^ d, fun n => ?_⟩
    have hbase : c * n + c + 1 ≤ (c + 1) * (n + 1) := by nlinarith only []
    have hsucc : (n + 1) ^ d ≤ 2 ^ d * (q.eval n + 1) := by
      rcases eq_or_ne n 0 with rfl | hn
      · rw [zero_add, one_pow]
        exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
          (Nat.succ_pos (q.eval 0)))
      · have h2n : n + 1 ≤ 2 * n := by omega
        calc (n + 1) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left h2n d
          _ = 2 ^ d * n ^ d := mul_pow ..
          _ ≤ 2 ^ d * (q.eval n + 1) := Nat.mul_le_mul_left _ ((hlo n).trans (Nat.le_succ _))
    calc q.eval (c * n + c) ≤ S * (c * n + c + 1) ^ d := hhi _
      _ ≤ S * ((c + 1) * (n + 1)) ^ d := Nat.mul_le_mul_left S (Nat.pow_le_pow_left hbase d)
      _ = S * (c + 1) ^ d * (n + 1) ^ d := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ S * (c + 1) ^ d * (2 ^ d * (q.eval n + 1)) := Nat.mul_le_mul_left _ hsucc
      _ = S * (2 * (c + 1)) ^ d * (q.eval n + 1) := by rw [mul_pow]; ring

/-! ### 2. Tagged universal language `taggedUniversalNTIME p` -/

/-- Tagged universal verifier: accepts every `false :: _` string (guaranteeing at least one member
at every length `n ≥ 1`, hence `vcDim = 1` for all `n ≥ 1`), and runs `universalVerifier p` on all
other strings (in particular on every framed reduction image `frame (eDesc d) ++ ...`). -/
@[expose] def taggedUniversalVerifier (p : ℕ → ℕ) (x : List Bool × List Bool) : Bool :=
  if headIsFalse x.1 then true else universalVerifier p x

theorem taggedUniversalVerifier_cons_false (p : ℕ → ℕ) (xs w : List Bool) :
    taggedUniversalVerifier p (false :: xs, w) = true := rfl

/-- Language accepted by `taggedUniversalVerifier p` with certificate length `p |z|`. -/
@[expose] def taggedUniversalNTIME (p : ℕ → ℕ) : Set (List Bool) :=
  {z | ∃ w : List Bool, w.length = p z.length ∧ taggedUniversalVerifier p (z, w) = true}

/-- `taggedUniversalNTIME p ∈ NTIME(p(n) log p(n), p(n))` with exact certificate length `p(n)`. -/
theorem taggedUniversalNTIME_mem_NTIMEWithCert {p : ℕ → ℕ} (hp : TimeConstructible p)
    (hge : ∀ n, n ≤ p n) :
    IsBoundedCertVerifier encBits
      (fun n => (p n + 1) * (Nat.log 2 (p n + 1) + 1)) p p
      (taggedUniversalVerifier p) (taggedUniversalNTIME p) := by
  obtain ⟨Tℓ, Sℓ, Tv, Sv, ct, cp, hℓ, hV, hℓ_le, htime, -⟩ :=
    universalNTIME_mem_NTIMEWithCert hp hge
  have hhead := computableInO_headIsFalse.comp_linear (ComputableInO.fst encBits encBits)
  have htag := hhead.ite (ComputableInO.const (encIn := encPair encBits encBits)
    (encMid := encBool) true) hV
  refine ⟨Tℓ, Sℓ, _, _, ct + 12, cp, hℓ,
    htag.of_enc_eq fun zw => by simp only [Function.comp_apply, taggedUniversalVerifier],
    hℓ_le, fun z w hw => ?_, fun _ => Iff.rfl⟩
  have h0 := htime z w hw
  simp only [encBits_apply] at h0 hw ⊢
  have hpair : (encPair encBits encBits (z, w)).length = 2 * z.length + 1 + p z.length := by
    simp only [length_encPair, encBits_apply, hw]
  have hzp : z.length ≤ p z.length := hge z.length
  have hpy : p z.length + 1 ≤ (p z.length + 1) * (Nat.log 2 (p z.length + 1) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hmul : (ct + 12) * ((p z.length + 1) * (Nat.log 2 (p z.length + 1) + 1)) =
      ct * ((p z.length + 1) * (Nat.log 2 (p z.length + 1) + 1)) +
      12 * ((p z.length + 1) * (Nat.log 2 (p z.length + 1) + 1)) := by ring
  rw [hpair]
  split_ifs <;> omega

/-- At every `n ≥ 1`, `List.replicate n false` has a witness for `taggedUniversalVerifier p`. -/
theorem replicate_false_mem_taggedUniversalNTIME (p : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    (lexFirstWitness (taggedUniversalVerifier p) p (List.replicate n false)).isSome := by
  rw [lexFirstWitness_isSome_iff]
  refine ⟨List.replicate (p n) false, by simp, ?_⟩
  cases n with
  | zero => omega
  | succ k => simp [taggedUniversalVerifier, headIsFalse, List.replicate_succ]

private theorem headIsFalse_frame_eDesc_append (d : Desc) (rest : List Bool) :
    headIsFalse (frame (eDesc d) ++ rest) = false := by
  have hne : eDesc d ≠ [] := by
    intro h0
    have hlen : 0 < (eDesc d).length := by
      rw [eDesc_apply, length_encPair]; omega
    simp [h0] at hlen
  cases h : eDesc d with
  | nil => exact absurd h hne
  | cons b bs => rfl

/-- Linear-time padded reduction from any `L ∈ NTIME encBits p` to `taggedUniversalNTIME p`,
pulling back any `RTIME` upper bound on `taggedUniversalNTIME p` along `n ↦ c_red * n + c_red`. -/
theorem mem_RTIME_of_taggedUniversalNTIME {p : ℕ → ℕ} (hge : ∀ n, n ≤ p n) (hp_mono : Monotone p)
    (hp_pad : ∀ k : ℕ, ∃ c : ℕ, ∀ n : ℕ, k * (p n + 1) ≤ p (c * n + c))
    {L : Set (List Bool)} (hL : L ∈ NTIME encBits p) :
    ∃ c_red : ℕ, 1 ≤ c_red ∧
      ∀ {R : ℕ → ℕ}, taggedUniversalNTIME p ∈ RTIME encBits R →
        L ∈ RTIME encBits fun n => R (c_red * n + c_red) + n := by
  obtain ⟨d, K, -, hred⟩ := exists_padded_reduction_to_universalNTIME hge hL
  obtain ⟨c_pad, hc_pad⟩ := hp_pad K
  let c_red : ℕ := max c_pad (max (2 ^ (eDesc d).length) ((frame (eDesc d)).length + 4))
  let a_pad : ℕ := c_red - 2
  let b_pad : ℕ := c_red - (frame (eDesc d)).length - 1
  let red : List Bool → List Bool := fun x =>
    frame (eDesc d) ++ frame x ++ List.replicate (a_pad * x.length + b_pad) true
  have hc_ge : (frame (eDesc d)).length + 4 ≤ c_red :=
    (le_max_right ..).trans (le_max_right ..)
  have hc_pow : 2 ^ (eDesc d).length ≤ c_red := (le_max_left ..).trans (le_max_right ..)
  have hc_pad_le : c_pad ≤ c_red := le_max_left ..
  have hred_len : ∀ x : List Bool, (red x).length = c_red * x.length + c_red := fun x => by
    have hf_len : (frame (eDesc d)).length = 2 * (eDesc d).length + 1 := length_frame _
    simp only [red, List.length_append, length_frame, List.length_replicate, a_pad, b_pad]
    have hmul : (c_red - 2) * x.length + 2 * x.length = c_red * x.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hred_iff : ∀ x : List Bool, x ∈ L ↔ red x ∈ taggedUniversalNTIME p := fun x => by
    have hshort : 2 ^ (eDesc d).length ≤ (red x).length := by
      rw [hred_len x]; exact hc_pow.trans (Nat.le_add_left ..)
    have hpad_p : K * (p x.length + 1) ≤ p (red x).length := by
      rw [hred_len x]
      exact (hc_pad x.length).trans
        (hp_mono (Nat.add_le_add (Nat.mul_le_mul_right _ hc_pad_le) hc_pad_le))
    have hiffU := hred x (a_pad * x.length + b_pad) hshort hpad_p
    rw [hiffU, mem_universalNTIME_iff]
    simp only [taggedUniversalNTIME, Set.mem_ofPred_eq, taggedUniversalVerifier]
    have hf : headIsFalse (red x) = false := by
      simpa only [red, List.append_assoc] using headIsFalse_frame_eDesc_append d _
    simp only [hf, Bool.false_eq_true, ↓reduceIte, red]
  -- `red` is computable in linear time `O(|x|)`
  have hpad_inO : ComputableInO (fun x : List Bool => List.replicate (a_pad * x.length +
    b_pad) true)
      encBits encBits (fun x => x.length) (fun x => x.length) := by
    have hmul := (computableInO_const_mul_unary a_pad).comp ComputableInO.lengthUnary
    have hadd := hmul.append (ComputableInO.const (encIn := encBits) (encMid := encUnary) b_pad)
      (encOut := encUnary) (g := fun x : List Bool => a_pad * x.length + b_pad) fun x => by
        simp only [Function.comp_apply, encUnary_apply, List.replicate_add]
    have hbits := (ComputableInO.of_eq (f := fun n => List.replicate n true)
      (encIn := encUnary) (encMid := encBits) fun _ => rfl).comp_linear hadd
    exact hbits.mono 4 (fun x => by simp only [encBits_apply]; omega)
      (fun x => by simp only [encBits_apply]; omega)
  have hred_inO : ComputableInO red encBits encBits (fun x => x.length) (fun x => x.length) := by
    have h1 := (ComputableInO.const (encIn := encBits) (encMid := encBits) (frame (eDesc d))).append
      computableInO_frame (encOut := encBits) (g := fun x => frame (eDesc d) ++ frame x)
      fun _ => rfl
    have h2 := h1.append hpad_inO (encOut := encBits) (g := red) fun _ => rfl
    exact h2.mono 4 (fun x => by simp only [encBits_apply]; omega)
      (fun x => by simp only [encBits_apply]; omega)
  refine ⟨c_red, by omega, fun {R} hRT => ?_⟩
  exact mem_RTIME_of_computableInO_reduction (C := 4) hred_inO hred_iff
    (fun x => by simp only [encBits_apply, hred_len x]; omega) hRT

/-! ### 3. Main Theorem `thm_NP_formal` (`concept-class.tex:24-33`, `NP-hardness.tex:116-132`) -/

/-- The canonical hard concept family `C*` for growth function `p` (`NP-hardness.tex:125`). -/
@[expose] def npHardClass (p : ℕ → ℕ) : ConceptFamily (certDim justesenECC p) :=
  certConceptClass justesenECC (taggedUniversalVerifier p) p

/-- **Theorem `thm:NP formal`** (`concept-class.tex:24-33`, `NP-hardness.tex:116-132`):
For every time-constructible monotone growth function `p(n) ≥ n`, `npHardClass p` satisfies:
1. `vcDim = 1` at every `n ≥ 1`, `NTIME(p log p, p)`-enumerability, and an `O(1/ε)`-sample
   `2^{O(p(n))}`-time learner for all `ε, δ > 0`.
2. Any `m(n)`-sample, `T(n)`-time learner at error `eccErrorConst justesenECC` collapses
   `taggedUniversalNTIME p` into `RTIME(2^{O(m(n))} T(n) log T(n) poly(p(n)))` (both in the exact
   form of `cor_randomized_reduction` and the clocked form of `cor_randomized_reduction_of_le`
   requiring no computability of `alg.samples`), and under `hp_pad` collapses every `L ∈ NTIME(p)`
   into `RTIME` along a linear padding `n ↦ c_red * n + c_red`.
3. For every `ε, δ > 0`, an `O(p(n)/ε)`-sample learner running in linear time
   `O((certDim + 1) * (p(n)/ε + 1))`.
4. Every concept in `npHardClass p n` is computed by a `DecisionTree` of size `≤ n + 64 * p n`. -/
theorem thm_NP_formal {p : ℕ → ℕ} (hp : TimeConstructible p) (hge : ∀ n, n ≤ p n)
    (hp_mono : Monotone p) :
    let E := justesenECC
    let C := npHardClass p
    let tU : ℕ → ℕ := fun n => (p n + 1) * (Nat.log 2 (p n + 1) + 1)
    -- (1) VC dimension 1, `NTIME(p log p, p)`-enumerability, and `O(1/ε)`-sample `2^{O(p)}` learner
    (∀ n, 1 ≤ n → PACLearning.vcDim (C n) = 1) ∧
    IsNTIMEEnumerable tU p C ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ (alg : CompPACLearner (certDim E p)) (c : ℕ),
        (∀ n, alg.samples n = ⌈Real.log δ⁻¹ / ε⌉₊) ∧
        alg.RunsInTime (fun n => (tU n + 1) * 2 ^ (c * p n + c)) ∧
        alg.LearnsPAC C ε δ) ∧
    -- (2a) Exact randomized collapse for `taggedUniversalNTIME p`
    (∀ {alg : CompPACLearner (certDim E p)} {m T : ℕ → ℕ},
      (∀ n, alg.samples n ≤ m n) →
      (∃ (Ts Ss : ℕ → ℕ) (cs : ℕ),
        ComputableInO alg.samples encUnary encUnary Ts Ss ∧ ∀ n, Ts n ≤ cs * T n + cs) →
      alg.RunsInTime T →
      alg.LearnsPAC C (eccErrorConst E) (1 / 3) →
      ∃ c d : ℕ, taggedUniversalNTIME p ∈ RTIME encBits fun n =>
        2 ^ (c * m n) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1) * (tU n + 1) ^ d)) ∧
    -- (2b) Clocked uniform-exponent collapse (no computability hypothesis on `alg.samples`)
    (∀ {alg : CompPACLearner (certDim E p)} {m T B Tm Sm TB SB : ℕ → ℕ},
      (∀ n, alg.samples n ≤ m n) → alg.RunsInTime T → (∀ n, T n ≤ B n) →
      alg.LearnsPAC C (eccErrorConst E) (1 / 3) →
      ComputableInO m encUnary encUnary Tm Sm →
      ComputableInO B encUnary encNat TB SB →
      ∃ d : ℕ, taggedUniversalNTIME p ∈ RTIME encBits fun n =>
        2 ^ (5 * m n) *
          (Tm n + TB n +
            (p n + 1) * ((m n + 1) * (p n + 1) + (B n + 1) * (Nat.log 2 (B n + 1) + 1) ^ 2) +
            (p n + 1) ^ d + tU n)) ∧
    -- (3) `O(p(n)/ε)`-sample efficient learner
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ (alg : CompPACLearner (certDim E p)) (c : ℕ),
        (∀ n, alg.samples n ≤ c * ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + c) ∧
        alg.RunsInTime (fun n =>
          (certDim E p n + 1) * (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1)) ∧
        alg.LearnsPAC C ε δ) ∧
    -- (4) Decision-tree size bound `≤ n + 2 * 32 * p n`
    (∀ n, ∀ f ∈ C n, ∃ dt : DecisionTree (Fin (certDim E p n)) Bool,
      (∀ x, dt.eval x = f x) ∧ dt.nodeCount ≤ n + 2 * E.rateConst * p n) := by
  intro E C tU
  have hV := taggedUniversalNTIME_mem_NTIMEWithCert hp hge
  have htU_mono : Monotone tU := fun a b hab =>
    Nat.mul_le_mul (Nat.add_le_add_right (hp_mono hab) 1)
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right (hp_mono hab) 1)) 1)
  have hptU : ∀ n, p n ≤ tU n := fun n =>
    (Nat.le_succ (p n)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine vcDim_certConceptClass E (taggedUniversalVerifier p) p hn
      (lt_of_lt_of_le hn (hge n)) ?_
    refine ⟨fun _ => false, ?_⟩
    simpa only [List.ofFn_const] using replicate_false_mem_taggedUniversalNTIME p hn
  · obtain ⟨_, _, _, _, _, _, hisEnum⟩ := claim_enumerable E hV htU_mono hge hptU Prod.snd
      (ComputableInPolyTime.snd encUnary encUnary) fun _ => rfl
    exact hisEnum
  · intro ε δ hε0 hδ0
    exact claim_vc_dimension_learner E hV hge hptU hε0 hδ0
  · intro alg m T hm hSamp hTime hLearn
    exact cor_randomized_reduction E hV hge hptU hm hSamp hTime hLearn
  · intro alg m T B Tm Sm TB SB hm hTime hTB hLearn hm_c hB_c
    exact cor_randomized_reduction_of_le E hV hge hm hTime hTB hLearn hm_c hB_c
  · intro ε δ hε0 hδ0
    exact cor_large_samples_upper_bound E hV hε0 hδ0
  · rintro n f ⟨z, rfl⟩
    exact ⟨certDecisionTree E p n (List.ofFn z)
        (lexFirstWitness (taggedUniversalVerifier p) p (List.ofFn z)),
      (prop_cert_dt E (taggedUniversalVerifier p) p n z).1,
      (prop_cert_dt E (taggedUniversalVerifier p) p n z).2⟩

/-- Companion `NTIME(p)`-hardness pullback of `thm_NP_formal` (`NP-hardness.tex:128`): under the
linear padding condition `hp_pad`, any clocked learner for `npHardClass p` collapses every
`L ∈ NTIME encBits p` into `RTIME`. -/
theorem thm_NP_formal_collapse {p : ℕ → ℕ} (hp : TimeConstructible p) (hge : ∀ n, n ≤ p n)
    (hp_mono : Monotone p) (hp_pad : ∀ k : ℕ, ∃ c : ℕ, ∀ n : ℕ, k * (p n + 1) ≤ p (c * n + c))
    {alg : CompPACLearner (certDim justesenECC p)} {m T B Tm Sm TB SB : ℕ → ℕ}
    (hm_samp : ∀ n, alg.samples n ≤ m n) (hTime : alg.RunsInTime T) (hTB : ∀ n, T n ≤ B n)
    (hLearn : alg.LearnsPAC (npHardClass p) (eccErrorConst justesenECC) (1 / 3))
    (hm_comp : ComputableInO m encUnary encUnary Tm Sm)
    (hB_comp : ComputableInO B encUnary encNat TB SB) :
    ∀ L ∈ NTIME encBits p, ∃ c_red d : ℕ, 1 ≤ c_red ∧
      L ∈ RTIME encBits fun n =>
        let N := c_red * n + c_red
        2 ^ (5 * m N) *
          (Tm N + TB N +
            (p N + 1) * ((m N + 1) * (p N + 1) + (B N + 1) * (Nat.log 2 (B N + 1) + 1) ^ 2) +
            (p N + 1) ^ d + (p N + 1) * (Nat.log 2 (p N + 1) + 1)) + n := by
  intro L hL
  obtain ⟨c_red, hc_red, hpull⟩ := mem_RTIME_of_taggedUniversalNTIME hge hp_mono hp_pad hL
  obtain ⟨d, hRT⟩ := cor_randomized_reduction_of_le justesenECC
    (taggedUniversalNTIME_mem_NTIMEWithCert hp hge) hge hm_samp hTime hTB hLearn hm_comp hB_comp
  have hL_rt := hpull hRT
  exact ⟨c_red, d, hc_red, hL_rt⟩

/-! ### 4. Corollaries: `NP ≠ RP`, dichotomy, randomized ETH, and exponential `NP` bounds -/

/-- Helper: `certDim justesenECC p` is polynomial-time unary-computable whenever `p` is. -/
private theorem computableInPolyTime_certDim {p : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encUnary) :
    ComputableInPolyTime (certDim justesenECC p) encUnary encUnary := by
  have hmul : ComputableInPolyTime (fun n => justesenECC.rateConst * p n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp (.prod (.const justesenECC.rateConst) hp)
  have hsz : ComputableInPolyTime (idxBits justesenECC p) encUnary encUnary :=
    (computableInPolyTime_natSize.comp hmul).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.unary_add.comp (.prod .id' hsz)

/-- Helper: `npHardClass q.eval` is `NP`-enumerable for every `q : Polynomial ℕ` with
`∀ n, n ≤ q.eval n`. -/
private theorem isNPEnumerable_npHardClass_poly {q : Polynomial ℕ} (hq : ∀ n, n ≤ q.eval n) :
    IsNPEnumerable (npHardClass q.eval) := by
  have hNT := (thm_NP_formal (timeConstructible_polynomial_eval hq) hq
    (fun _ _ h => Polynomial.eval_mono q h)).2.1
  refine hNT.toIsNPEnumerable ⟨(q + 1) ^ 2, fun n => ?_⟩
    (ComputableInPolyTime.unary_eval q) ⟨q, fun _ => le_rfl⟩
  have hlog : Nat.log 2 (q.eval n + 1) + 1 ≤ q.eval n + 1 := by
    have := Nat.log_lt_self 2 (Nat.succ_ne_zero (q.eval n))
    rw [Nat.succ_eq_add_one] at this; omega
  simp only [sq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one]
  exact Nat.mul_le_mul_left _ hlog

/-- Polynomial upper bound for the clocked `RTIME` expression arising in `cor_np_neq_rp`. -/
private theorem cor_np_neq_rp_rtime_bound (c_m dT c_red d n : ℕ) :
    let N := c_red * n + c_red
    let mFn (u : ℕ) := c_m * (Nat.log 2 (u + 1) + 1) + c_m
    let BFn (u : ℕ) := (u + 1) ^ dT
    let D := 5 * c_m + dT + d + 6
    let K := (2 ^ (10 * c_m) + 1) * (2 * c_red + 2) ^ D * (dT + c_m + 10) ^ 4 + 10
    2 ^ (5 * mFn N) *
      (N + N +
        (N + 1) * ((mFn N + 1) * (N + 1) + (BFn N + 1) * (Nat.log 2 (BFn N + 1) + 1) ^ 2) +
        (N + 1) ^ d + (N + 1) * (Nat.log 2 (N + 1) + 1)) + n ≤ K * (n + 1) ^ D + K := by
  intro N mFn BFn D K
  have hN1 : N + 1 ≤ (2 * c_red + 2) * (n + 1) := by dsimp only [N]; nlinarith only []
  have hlogN : Nat.log 2 (N + 1) + 1 ≤ N + 1 := by
    have := Nat.log_lt_self 2 (Nat.succ_ne_zero N); rw [Nat.succ_eq_add_one] at this; omega
  have h2m : 2 ^ (5 * mFn N) ≤ 2 ^ (10 * c_m) * (N + 1) ^ (5 * c_m) := by
    have hlog2 : 2 ^ (Nat.log 2 (N + 1) + 1) ≤ 2 * (N + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero N))
    have hpow : 2 ^ (5 * c_m * (Nat.log 2 (N + 1) + 1)) ≤ (2 * (N + 1)) ^ (5 * c_m) := by
      rw [mul_comm (5 * c_m), pow_mul]
      exact Nat.pow_le_pow_left hlog2 _
    calc 2 ^ (5 * mFn N) = 2 ^ (5 * c_m * (Nat.log 2 (N + 1) + 1) + 5 * c_m) := by
          dsimp only [mFn]; congr 1; ring
      _ = 2 ^ (5 * c_m * (Nat.log 2 (N + 1) + 1)) * 2 ^ (5 * c_m) := pow_add ..
      _ ≤ (2 * (N + 1)) ^ (5 * c_m) * 2 ^ (5 * c_m) := Nat.mul_le_mul_right _ hpow
      _ = (2 ^ (5 * c_m) * 2 ^ (5 * c_m)) * (N + 1) ^ (5 * c_m) := by rw [mul_pow]; ring
      _ = 2 ^ (10 * c_m) * (N + 1) ^ (5 * c_m) := by
        rw [← pow_add, show 5 * c_m + 5 * c_m = 10 * c_m by omega]
  have hlogB : Nat.log 2 (BFn N + 1) + 1 ≤ (dT + 2) * (N + 1) := by
    have hle : BFn N + 1 ≤ 2 ^ ((dT + 1) * (N + 1)) := by
      have hN2 : N + 1 ≤ 2 ^ (N + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
      have hp1 : (N + 1) ^ dT ≤ 2 ^ (dT * (N + 1)) := by
        calc (N + 1) ^ dT ≤ (2 ^ (N + 1)) ^ dT := Nat.pow_le_pow_left hN2 dT
          _ = 2 ^ (dT * (N + 1)) := by rw [← pow_mul, mul_comm]
      have hp2 : 1 ≤ 2 ^ (dT * (N + 1)) := Nat.one_le_two_pow
      calc BFn N + 1 ≤ 2 ^ (dT * (N + 1)) + 2 ^ (dT * (N + 1)) := Nat.add_le_add hp1 hp2
        _ = 2 ^ (dT * (N + 1) + 1) := by rw [pow_succ, mul_two]
        _ ≤ 2 ^ ((dT + 1) * (N + 1)) :=
            Nat.pow_le_pow_right (by decide) (by nlinarith only [])
    have hlog := Nat.log_mono_right (b := 2) hle
    rw [Nat.log_pow (by decide : 1 < 2)] at hlog
    nlinarith only [hlog]
  have hinner : N + N +
      (N + 1) * ((mFn N + 1) * (N + 1) + (BFn N + 1) * (Nat.log 2 (BFn N + 1) + 1) ^ 2) +
      (N + 1) ^ d + (N + 1) * (Nat.log 2 (N + 1) + 1) ≤
      (dT + c_m + 10) ^ 4 * (N + 1) ^ (dT + d + 5) := by
    have hNpow : ∀ k ≤ dT + d + 5, (N + 1) ^ k ≤ (N + 1) ^ (dT + d + 5) := fun k hk =>
      Nat.pow_le_pow_right (Nat.succ_pos N) hk
    have ht1 : N + N ≤ 2 * (N + 1) ^ (dT + d + 5) := by
      have := hNpow 1 (by omega); simp only [pow_one] at this; omega
    have hm1 : mFn N + 1 ≤ (2 * c_m + 1) * (N + 1) := by
      dsimp only [mFn]; nlinarith only [hlogN]
    have ht2 : (N + 1) * ((mFn N + 1) * (N + 1)) ≤ (2 * c_m + 1) * (N + 1) ^ (dT + d + 5) := by
      have h1 : (N + 1) * ((mFn N + 1) * (N + 1)) ≤ (2 * c_m + 1) * (N + 1) ^ 3 := by
        calc (N + 1) * ((mFn N + 1) * (N + 1))
            ≤ (N + 1) * (((2 * c_m + 1) * (N + 1)) * (N + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm1)
          _ = (2 * c_m + 1) * (N + 1) ^ 3 := by ring
      exact h1.trans (Nat.mul_le_mul_left _ (hNpow 3 (by omega)))
    have ht3 : (N + 1) * ((BFn N + 1) * (Nat.log 2 (BFn N + 1) + 1) ^ 2) ≤
        2 * (dT + 2) ^ 2 * (N + 1) ^ (dT + d + 5) := by
      have hB2 : BFn N + 1 ≤ 2 * (N + 1) ^ dT := by
        dsimp only [BFn]; have := Nat.one_le_pow dT (N + 1) (Nat.succ_pos N); omega
      have hsq : (Nat.log 2 (BFn N + 1) + 1) ^ 2 ≤ (dT + 2) ^ 2 * (N + 1) ^ 2 := by
        calc (Nat.log 2 (BFn N + 1) + 1) ^ 2 ≤ ((dT + 2) * (N + 1)) ^ 2 :=
              Nat.pow_le_pow_left hlogB 2
          _ = (dT + 2) ^ 2 * (N + 1) ^ 2 := mul_pow ..
      calc (N + 1) * ((BFn N + 1) * (Nat.log 2 (BFn N + 1) + 1) ^ 2)
          ≤ (N + 1) * ((2 * (N + 1) ^ dT) * ((dT + 2) ^ 2 * (N + 1) ^ 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hB2 hsq)
        _ = 2 * (dT + 2) ^ 2 * (N + 1) ^ (dT + 3) := by rw [pow_add, pow_succ]; ring
        _ ≤ 2 * (dT + 2) ^ 2 * (N + 1) ^ (dT + d + 5) :=
            Nat.mul_le_mul_left _ (hNpow (dT + 3) (by omega))
    have ht4 : (N + 1) ^ d ≤ (N + 1) ^ (dT + d + 5) := hNpow d (by omega)
    have ht5 : (N + 1) * (Nat.log 2 (N + 1) + 1) ≤ (N + 1) ^ (dT + d + 5) := by
      calc (N + 1) * (Nat.log 2 (N + 1) + 1) ≤ (N + 1) * (N + 1) := Nat.mul_le_mul_left _ hlogN
        _ = (N + 1) ^ 2 := (sq _).symm
        _ ≤ (N + 1) ^ (dT + d + 5) := hNpow 2 (by omega)
    have hdist : (N + 1) * ((mFn N + 1) * (N + 1) + (BFn N + 1) * (Nat.log 2 (BFn N + 1) + 1) ^ 2) =
        (N + 1) * ((mFn N + 1) * (N + 1)) +
        (N + 1) * ((BFn N + 1) * (Nat.log 2 (BFn N + 1) + 1) ^ 2) := by ring
    have hcoef : 2 + (2 * c_m + 1) + 2 * (dT + 2) ^ 2 + 1 + 1 ≤ (dT + c_m + 10) ^ 4 := by
      set S := dT + c_m + 10
      have h1 : (dT + 2) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 2 * c_m + 5 ≤ S ^ 2 := by
        calc 2 * c_m + 5 ≤ 2 * S := by dsimp only [S]; omega
          _ ≤ S * S := Nat.mul_le_mul_right S (by dsimp only [S]; omega)
          _ = S ^ 2 := (sq S).symm
      have h3 : 3 * S ^ 2 ≤ S ^ 4 := by
        have hS3 : 3 ≤ S ^ 2 := by
          calc 3 ≤ 10 * 10 := by decide
            _ ≤ S * S := Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega)
            _ = S ^ 2 := (sq S).symm
        have heq : S ^ 2 * S ^ 2 = S ^ 4 := by ring
        exact (Nat.mul_le_mul_right (S ^ 2) hS3).trans_eq heq
      linarith only [h1, h2, h3]
    have hsum : N + N +
        (N + 1) * ((mFn N + 1) * (N + 1) + (BFn N + 1) * (Nat.log 2 (BFn N + 1) + 1) ^ 2) +
        (N + 1) ^ d + (N + 1) * (Nat.log 2 (N + 1) + 1) ≤
        (2 + (2 * c_m + 1) + 2 * (dT + 2) ^ 2 + 1 + 1) * (N + 1) ^ (dT + d + 5) := by
      have heq : (2 + (2 * c_m + 1) + 2 * (dT + 2) ^ 2 + 1 + 1) * (N + 1) ^ (dT + d + 5) =
          2 * (N + 1) ^ (dT + d + 5) + (2 * c_m + 1) * (N + 1) ^ (dT + d + 5) +
          2 * (dT + 2) ^ 2 * (N + 1) ^ (dT + d + 5) + (N + 1) ^ (dT + d + 5) +
          (N + 1) ^ (dT + d + 5) := by ring
      linarith only [ht1, ht2, ht3, ht4, ht5, hdist, heq]
    exact hsum.trans (Nat.mul_le_mul_right _ hcoef)
  have hprod : 2 ^ (5 * mFn N) *
      (N + N +
        (N + 1) * ((mFn N + 1) * (N + 1) + (BFn N + 1) * (Nat.log 2 (BFn N + 1) + 1) ^ 2) +
        (N + 1) ^ d + (N + 1) * (Nat.log 2 (N + 1) + 1)) ≤
      (2 ^ (10 * c_m) * (dT + c_m + 10) ^ 4) * (N + 1) ^ D := by
    calc _ ≤ (2 ^ (10 * c_m) * (N + 1) ^ (5 * c_m)) *
          ((dT + c_m + 10) ^ 4 * (N + 1) ^ (dT + d + 5)) := Nat.mul_le_mul h2m hinner
      _ = (2 ^ (10 * c_m) * (dT + c_m + 10) ^ 4) * ((N + 1) ^ (5 * c_m) * (N + 1) ^ (dT + d + 5)) :=
          by ring
      _ = (2 ^ (10 * c_m) * (dT + c_m + 10) ^ 4) * (N + 1) ^ (5 * c_m + (dT + d + 5)) := by
          rw [← pow_add]
      _ ≤ (2 ^ (10 * c_m) * (dT + c_m + 10) ^ 4) * (N + 1) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos N) (by dsimp only [D]; omega))
  have hND : (N + 1) ^ D ≤ (2 * c_red + 2) ^ D * (n + 1) ^ D := by
    calc (N + 1) ^ D ≤ ((2 * c_red + 2) * (n + 1)) ^ D := Nat.pow_le_pow_left hN1 D
      _ = (2 * c_red + 2) ^ D * (n + 1) ^ D := mul_pow ..
  have hnD : n ≤ (n + 1) ^ D :=
    (Nat.le_succ n).trans (Nat.le_self_pow (by dsimp only [D]; omega) (n + 1))
  have hfin : (2 ^ (10 * c_m) * (dT + c_m + 10) ^ 4) * ((2 * c_red + 2) ^ D * (n + 1) ^ D) +
      (n + 1) ^ D ≤ K * (n + 1) ^ D := by
    have hcoeff : 2 ^ (10 * c_m) * (dT + c_m + 10) ^ 4 * (2 * c_red + 2) ^ D + 1 ≤ K := by
      have : 2 ^ (10 * c_m) * (dT + c_m + 10) ^ 4 * (2 * c_red + 2) ^ D ≤
          (2 ^ (10 * c_m) + 1) * (2 * c_red + 2) ^ D * (dT + c_m + 10) ^ 4 := by
        have h1 : 2 ^ (10 * c_m) ≤ 2 ^ (10 * c_m) + 1 := Nat.le_succ _
        have h2 := Nat.mul_le_mul_right ((2 * c_red + 2) ^ D * (dT + c_m + 10) ^ 4) h1
        have heq1 : 2 ^ (10 * c_m) * ((2 * c_red + 2) ^ D * (dT + c_m + 10) ^ 4) =
            2 ^ (10 * c_m) * (dT + c_m + 10) ^ 4 * (2 * c_red + 2) ^ D := by ring
        have heq2 : (2 ^ (10 * c_m) + 1) * ((2 * c_red + 2) ^ D * (dT + c_m + 10) ^ 4) =
            (2 ^ (10 * c_m) + 1) * (2 * c_red + 2) ^ D * (dT + c_m + 10) ^ 4 := by ring
        linarith only [h2, heq1, heq2]
      dsimp only [K]; omega
    have heq : (2 ^ (10 * c_m) * (dT + c_m + 10) ^ 4) * ((2 * c_red + 2) ^ D * (n + 1) ^ D) +
        (n + 1) ^ D =
        (2 ^ (10 * c_m) * (dT + c_m + 10) ^ 4 * (2 * c_red + 2) ^ D + 1) * (n + 1) ^ D := by ring
    rw [heq]; exact Nat.mul_le_mul_right _ hcoeff
  have htot := hprod.trans (Nat.mul_le_mul_left _ hND)
  linarith only [htot, hnD, hfin, Nat.zero_le K]

/-- **Corollary `cor:np-neq-rp`** (`NP-hardness.tex:134-148`):
Assuming `NP ≠ RP`, `C = npHardClass id` satisfies:
1. `vcDim (C n) = 1` for all `n ≥ 1`, `C` is `NP`-enumerable, and for every `ε, δ > 0` there is an
   `O(1/ε)`-sample `2^{O(n)}`-time learner.
2. No polynomial-time learner (with arbitrary, possibly uncomputable `alg.samples n = O(log n)`)
   can learn `C` to error `eccErrorConst justesenECC` with confidence `2/3`.
3. For every `ε, δ > 0`, there is an `O(n/ε)`-sample learner running in linear time. -/
theorem cor_np_neq_rp (hNR : NP encBits ≠ RP encBits) :
    let E := justesenECC
    let C := npHardClass id
    (∀ n, 1 ≤ n → PACLearning.vcDim (C n) = 1) ∧
    IsNPEnumerable C ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ (alg : CompPACLearner (certDim E id)) (c : ℕ),
        (∀ n, alg.samples n = ⌈Real.log δ⁻¹ / ε⌉₊) ∧
        alg.RunsInTime (fun n => ((n + 1) * (Nat.log 2 (n + 1) + 1) + 1) * 2 ^ (c * n + c)) ∧
        alg.LearnsPAC C ε δ) ∧
    (∀ (alg : CompPACLearner (certDim E id)),
      alg.RunsInPolyTime →
      (∃ c_m : ℕ, ∀ n, alg.samples n ≤ c_m * (Nat.log 2 (n + 1) + 1) + c_m) →
      ¬ alg.LearnsPAC C (eccErrorConst E) (1 / 3)) ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ (alg : CompPACLearner (certDim E id)) (c : ℕ),
        (∀ n, alg.samples n ≤ c * ⌈((n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + c) ∧
        alg.RunsInTime (fun n =>
          (certDim E id n + 1) * (⌈((n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1)) ∧
        alg.LearnsPAC C ε δ) := by
  intro E C
  have hMain := thm_NP_formal timeConstructible_id (fun _ => le_rfl) monotone_id
  have hNPenum : IsNPEnumerable C := by
    have heq : (fun x => Polynomial.eval x (Polynomial.X : Polynomial ℕ)) = id := by
      funext n; simp
    have h := isNPEnumerable_npHardClass_poly (q := Polynomial.X) (fun n => by simp)
    dsimp only [C]; rwa [← heq]
  refine ⟨hMain.1, hNPenum, hMain.2.2.1, ?_, hMain.2.2.2.2.2.1⟩
  rintro alg ⟨qT, hTime_q⟩ ⟨c_m, hm_le⟩ hLearn
  let dT : ℕ := qT.natDegree
  let Cq : ℕ := ∑ i ∈ Finset.range (dT + 1), qT.coeff i
  have hTime : alg.RunsInTime (fun n => (n + 1) ^ dT) := by
    refine hTime_q.mono Cq fun n => ?_
    rw [Polynomial.eval_eq_sum_range]
    have hsum : ∑ i ∈ Finset.range (dT + 1), qT.coeff i * n ^ i ≤ Cq * (n + 1) ^ dT := by
      calc ∑ i ∈ Finset.range (dT + 1), qT.coeff i * n ^ i
          ≤ ∑ i ∈ Finset.range (dT + 1), qT.coeff i * (n + 1) ^ dT := by
            refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
            exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
              (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        _ = Cq * (n + 1) ^ dT := (Finset.sum_mul ..).symm
    exact hsum.trans (Nat.le_add_right ..)
  apply hNR
  refine Set.Subset.antisymm ?_ RP_subset_NP
  refine NP_subset_RP_of_NTIME_linear_subset_RTIME_poly fun L hL => ?_
  have hpad_id : ∀ k : ℕ, ∃ c : ℕ, ∀ n : ℕ, k * (id n + 1) ≤ id (c * n + c) := fun k =>
    ⟨k, fun n => by simp [Nat.mul_add]⟩
  obtain ⟨c_red, d, _, hRT⟩ := thm_NP_formal_collapse timeConstructible_id (fun _ => le_rfl)
    monotone_id hpad_id hm_le hTime (fun _ => le_rfl) hLearn
    (computableInO_affine_log_unary c_m) (computableInO_succ_pow_unary_nat dT) L hL
  let D : ℕ := 5 * c_m + dT + d + 6
  let K : ℕ := (2 ^ (10 * c_m) + 1) * (2 * c_red + 2) ^ D * (dT + c_m + 10) ^ 4 + 10
  exact ⟨D, RTIME_mono_of_le_mul_add (C := K) (fun n => cor_np_neq_rp_rtime_bound c_m dT c_red d n)
    hRT⟩

/-- **Corollary `cor:dichotomy`** (`intro.tex:291-297`): equivalence between `RP = NP` and
polynomial-time sample-efficient PAC learning of `NP`-enumerable concept classes:
1. (`fact:if RP=NP`, Pitt–Valiant 1988) If `RP = NP`, every `NP`-enumerable class `C` (with
   polytime unary `dim`) is PAC-learnable in polynomial time to any `ε ∈ (0, 1]` using
   `⌈vcSampleSize (vcDim (C n)) ε (1 / 6)⌉₊ = O_ε(vcDim (C n) + 1)` samples.
2. (`cor:np-neq-rp`) If `RP ≠ NP`, there is an `NP`-enumerable class `C` (with polytime unary `dim`
   and `vcDim (C n) = 1` for all `n ≥ 1`) that cannot be learned in polynomial time to error
   `eccErrorConst justesenECC` using `≤ Φ (vcDim (C n))` samples for any function `Φ : ℕ → ℕ`. -/
theorem cor_dichotomy :
    ((RP encBits = NP encBits) →
      ∀ {dim : ℕ → ℕ} {C : ConceptFamily dim},
        ComputableInPolyTime dim encUnary encUnary →
        IsNPEnumerable C →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∃ alg : CompPACLearner dim,
            alg.RunsInPolyTime ∧
            (∀ n, alg.samples n = ⌈vcSampleSize (PACLearning.vcDim (C n)) ε (1 / 6)⌉₊) ∧
            alg.LearnsPAC C ε (1 / 3)) ∧
    ((RP encBits ≠ NP encBits) →
      ∃ (dim : ℕ → ℕ) (C : ConceptFamily dim),
        ComputableInPolyTime dim encUnary encUnary ∧
        IsNPEnumerable C ∧
        (∀ n, 1 ≤ n → PACLearning.vcDim (C n) = 1) ∧
        ∀ (Φ : ℕ → ℕ) (alg : CompPACLearner dim),
          alg.RunsInPolyTime →
          (∀ n, alg.samples n ≤ Φ (PACLearning.vcDim (C n))) →
          ¬ alg.LearnsPAC C (eccErrorConst justesenECC) (1 / 3)) := by
  constructor
  · intro hEq dim C hdim henum ε hε0 hε1
    exact fact_if_RP_eq_NP (hEq ▸ Set.Subset.rfl) hdim henum hε0 hε1
  · intro hNeq
    have hcor := cor_np_neq_rp (Ne.symm hNeq)
    refine ⟨certDim justesenECC id, npHardClass id,
      computableInPolyTime_certDim ComputableInPolyTime.id', hcor.2.1, hcor.1,
      fun Φ alg hPoly hPhi => ?_⟩
    refine hcor.2.2.2.1 alg hPoly ⟨max (Φ 1) (Φ (PACLearning.vcDim (npHardClass id 0))),
      fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (hPhi 0).trans ((le_max_right ..).trans (Nat.le_add_left ..))
    · have h1 := hPhi n
      rw [hcor.1 n hn] at h1
      exact h1.trans ((le_max_left ..).trans (Nat.le_add_left ..))

/-! ### 5. Randomized ETH (`cor:randomized-ETH`, `NP-hardness.tex:150-161`) -/

/-- **Randomized Exponential Time Hypothesis (`RandomizedETH`)** for unbounded-width CNF
satisfiability `Cslib.Complexity.SAT` (under `encCNF`): there exists `δ₀ > 0` such that
`SAT ∉ RTIME(2^{δ₀ n})`. -/
@[expose] def RandomizedETH : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ Cslib.Complexity.SAT ∉ RTIME encCNF fun n => ⌊(2 : ℝ) ^ (δ₀ * n)⌋₊

/-- Tagged `SAT` verifier on bitstrings: accepts `false :: _` (so `vcDim = 1` at every `n ≥ 1`),
rejects `[]`, and on `true :: z'` checks that `z' = encCNF φ` and `SAT.verifier (φ, w.tail)`. -/
@[expose] def taggedSATVerifier (x : List Bool × List Bool) : Bool :=
  match x.1 with
  | [] => false
  | false :: _ => true
  | true :: z' =>
    let φ := cnfDecoder.decode z'
    decide (encCNF φ = z') && SAT.verifier (φ, x.2.tail)

theorem taggedSATVerifier_cons_true (z' w : List Bool) :
    taggedSATVerifier (true :: z', w) =
      (decide (encCNF (cnfDecoder.decode z') = z') &&
        SAT.verifier (cnfDecoder.decode z', w.tail)) := rfl

/-- Tagged `SAT` language on bitstrings with certificate length `ℓ(n) = n`. -/
@[expose] def taggedSAT : Set (List Bool) :=
  {z | ∃ w : List Bool, w.length = z.length ∧ taggedSATVerifier (z, w) = true}

/-- The `SAT`-based concept family `C_{SAT}` for `cor_randomized_ETH` (`NP-hardness.tex:160`). -/
@[expose] def satHardClass : ConceptFamily (certDim justesenECC id) :=
  certConceptClass justesenECC taggedSATVerifier id

private theorem computableInPolyTime_taggedSATVerifier :
    ComputableInPolyTime taggedSATVerifier (encPair encBits encBits) encBool := by
  have hz := ComputableInPolyTime.fst encBits encBits
  have hw := ComputableInPolyTime.snd encBits encBits
  have hF : ComputableInPolyTime (fun x : List Bool × List Bool => headIsFalse x.1)
      (encPair encBits encBits) encBool :=
    ((ComputableInDegree.of_transducer (f := headIsFalse) (encIn := encBits) (encMid := encBool)
      headIsFalseT fun w => by
        rw [encBool_apply, encBits_apply]
        exact (run_headIsFalseT_none w).symm).computableInPolyTime).comp hz
  have hT : ComputableInPolyTime (fun x : List Bool × List Bool => headIsTrue x.1)
      (encPair encBits encBits) encBool :=
    ((ComputableInDegree.of_transducer (f := headIsTrue) (encIn := encBits) (encMid := encBool)
      headIsTrueT fun w => by
        rw [encBool_apply, encBits_apply]
        exact (run_headIsTrueT_none w).symm).computableInPolyTime).comp hz
  have htail : ComputableInPolyTime (List.tail : List Bool → List Bool) encBits encBits :=
    (ComputableInDegree.of_transducer (f := List.tail) (encIn := encBits) (encMid := encBits)
      bitsTailT fun w => by
        rw [encBits_apply, encBits_apply]
        exact (run_bitsTailT_false w).symm).computableInPolyTime
  have hz' := htail.comp hz
  have hw' := htail.comp hw
  have hφ := cnfDecoder.computableInPolyTime.comp hz'
  have hencφ : ComputableInPolyTime
      (fun x : List Bool × List Bool => encCNF (cnfDecoder.decode x.1.tail))
      (encPair encBits encBits) encBits :=
    (ComputableInPolyTime.of_eq (f := encCNF) (encIn := encCNF) (encOut := encBits)
      fun _ => rfl).comp hφ
  have hchk := ComputableInPolyTime.beq hencφ hz'
  have hsat := SAT.computableInPolyTime_verifier.comp (hφ.prod hw')
  have hboth := ComputableInPolyTime.bool_and' hchk hsat
  have hinner := ComputableInPolyTime.ite hT hboth (ComputableInPolyTime.const false)
  refine (ComputableInPolyTime.ite hF (ComputableInPolyTime.const true) hinner).of_enc_eq
    fun x => ?_
  cases hx : x.1 with
  | nil => simp [taggedSATVerifier, headIsFalse, headIsTrue, hx]
  | cons b z' =>
    cases b
    · simp [taggedSATVerifier, headIsFalse, hx]
    · simp only [taggedSATVerifier, headIsFalse, headIsTrue, hx, List.tail_cons,
        Function.comp_apply, ↓reduceIte, Bool.false_eq_true]
      congr 1; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]

private theorem taggedSAT_isBoundedCertVerifier :
    ∃ d_sat : ℕ, IsBoundedCertVerifier encBits (fun n => (n + 1) ^ (d_sat + 1)) id id
      taggedSATVerifier taggedSAT := by
  obtain ⟨d_sat, _, hdeg⟩ := computableInPolyTime_taggedSATVerifier.exists_degree
  refine ⟨d_sat, fun z => z.length, fun z => z.length, _, _, 4 ^ (d_sat + 1), 1,
    ComputableInO.lengthUnary, hdeg.inO, fun n => by omega, fun z w hw => ?_, fun _ => Iff.rfl⟩
  simp only [encBits_apply, id_eq] at hw ⊢
  have hpair : (encPair encBits encBits (z, w)).length + 1 = 3 * z.length + 2 := by
    simp only [length_encPair, encBits_apply, hw]; omega
  rw [hpair]
  have h1 : (3 * z.length + 2) ^ d_sat ≤ 3 ^ d_sat * (z.length + 1) ^ d_sat := by
    calc (3 * z.length + 2) ^ d_sat ≤ (3 * (z.length + 1)) ^ d_sat :=
          Nat.pow_le_pow_left (by omega) d_sat
      _ = 3 ^ d_sat * (z.length + 1) ^ d_sat := mul_pow ..
  have h2 : (z.length + 1) ^ d_sat ≤ (z.length + 1) ^ (d_sat + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
  have h3 : z.length ≤ (z.length + 1) ^ (d_sat + 1) :=
    (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have h4 : 3 ^ d_sat + 2 ≤ 4 ^ (d_sat + 1) := by
    have : 3 ^ d_sat ≤ 4 ^ d_sat := Nat.pow_le_pow_left (by decide) d_sat
    have : 4 ^ (d_sat + 1) = 4 * 4 ^ d_sat := by rw [pow_succ']
    have : 1 ≤ 4 ^ d_sat := Nat.one_le_pow _ _ (by decide)
    omega
  have h5 : (3 ^ d_sat + 2) * (z.length + 1) ^ (d_sat + 1) ≤
      4 ^ (d_sat + 1) * (z.length + 1) ^ (d_sat + 1) := Nat.mul_le_mul_right _ h4
  have h6 : (3 ^ d_sat + 2) * (z.length + 1) ^ (d_sat + 1) =
      3 ^ d_sat * (z.length + 1) ^ (d_sat + 1) + 2 * (z.length + 1) ^ (d_sat + 1) := by ring
  have h7 : 3 ^ d_sat * (z.length + 1) ^ d_sat ≤ 3 ^ d_sat * (z.length + 1) ^ (d_sat + 1) :=
    Nat.mul_le_mul_left _ h2
  have htot : z.length + z.length + (3 * z.length + 2) ^ d_sat ≤
      (3 ^ d_sat + 2) * (z.length + 1) ^ (d_sat + 1) := by linarith only [h1, h3, h6, h7]
  exact htot.trans (h5.trans (Nat.le_add_right ..))

/-- Helper: `2 ^ (a / k)` vs `⌊(2 : ℝ) ^ (δ * a)⌋₊` when `δ = 1 / k`. -/
private theorem floor_two_pow_div_le (a k : ℕ) (hk : 0 < k) :
    ⌊(2 : ℝ) ^ (((1 : ℝ) / k) * a)⌋₊ ≤ 2 * 2 ^ (a / k) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv : ((a : ℝ) / k) < (a / k : ℕ) + 1 := by
    rw [div_lt_iff₀ hkR]
    have hlt : a < (a / k + 1) * k := by
      have := Nat.lt_mul_div_succ a hk; rw [mul_comm] at this; exact this
    exact_mod_cast hlt
  have hexp : ((1 : ℝ) / k) * a ≤ ((a / k + 1 : ℕ) : ℝ) := by
    push_cast; rw [one_div_mul_eq_div]; exact hdiv.le
  have hpow : (2 : ℝ) ^ (((1 : ℝ) / k) * a) ≤ ((2 * 2 ^ (a / k) : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (((1 : ℝ) / k) * a)
        ≤ (2 : ℝ) ^ ((a / k + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ (a / k + 1) := Real.rpow_natCast 2 _
      _ = ((2 * 2 ^ (a / k) : ℕ) : ℝ) := by rw [pow_succ']; push_cast; rfl
  exact Nat.floor_le_of_le hpow

/-- Helper: `2 ^ (c * (a / k)) ≤ 2 * ⌊(2 : ℝ) ^ (δ₀ * a)⌋₊ + 2` whenever `c / k ≤ δ₀`. -/
private theorem two_pow_mul_div_le_floor {a c k : ℕ} {δ₀ : ℝ} (hk : 0 < k)
    (hck : (c : ℝ) / k ≤ δ₀) :
    2 ^ (c * (a / k)) ≤ 2 * ⌊(2 : ℝ) ^ (δ₀ * a)⌋₊ + 2 := by
  have h1 : ((c * (a / k) : ℕ) : ℝ) ≤ δ₀ * a := by
    have hdiv : ((a / k : ℕ) : ℝ) ≤ (a : ℝ) / k := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hk)]
      exact_mod_cast Nat.div_mul_le_self a k
    calc ((c * (a / k) : ℕ) : ℝ) = (c : ℝ) * (a / k : ℕ) := by push_cast; rfl
      _ ≤ (c : ℝ) * ((a : ℝ) / k) := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg c)
      _ = ((c : ℝ) / k) * a := by ring
      _ ≤ δ₀ * a := mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg a)
  have hpow : ((2 ^ (c * (a / k)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (δ₀ * a) := by
    calc ((2 ^ (c * (a / k)) : ℕ) : ℝ) = (2 : ℝ) ^ ((c * (a / k) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; norm_cast
      _ ≤ (2 : ℝ) ^ (δ₀ * a) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have hfl : (2 : ℝ) ^ (δ₀ * a) < (⌊(2 : ℝ) ^ (δ₀ * a)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt : ((2 ^ (c * (a / k)) : ℕ) : ℝ) < ((⌊(2 : ℝ) ^ (δ₀ * a)⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; linarith only [hpow, hfl]
  have hnat : 2 ^ (c * (a / k)) < ⌊(2 : ℝ) ^ (δ₀ * a)⌋₊ + 1 := by exact_mod_cast hlt
  omega

/-- Helper: `⌊(1 / k) * a⌋₊ = a / k`. -/
private theorem floor_inv_mul_eq_div (a k : ℕ) : ⌊((1 : ℝ) / k) * a⌋₊ = a / k := by
  rw [one_div_mul_eq_div]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ hkR]; exact_mod_cast Nat.div_mul_le_self a k
    · rw [div_lt_iff₀ hkR]
      have hlt : a < (a / k + 1) * k := by
        have := Nat.lt_mul_div_succ a hk; rw [mul_comm] at this; exact this
      exact_mod_cast hlt

/-- Shared exponential domination bound for clocked `RTIME` reductions at `m = a / k` and
`B = 2 ^ (a / k + 1)`. -/
private theorem exp_clock_rtime_bound {a k d d_t Cp : ℕ} (_hk : 0 < k)
    (hCp : ∀ u : ℕ, (u + 1) ^ (max d_t d + 4) ≤ Cp * 2 ^ (u / k)) :
    2 ^ (5 * (a / k)) *
      ((a + a) + (a + a) +
        (a + 1) * ((a / k + 1) * (a + 1) +
          (2 ^ (a / k + 1) + 1) * (Nat.log 2 (2 ^ (a / k + 1) + 1) + 1) ^ 2) +
        (a + 1) ^ d + (a + 1) ^ d_t) ≤
    (100 * Cp + 100) * 2 ^ (8 * (a / k)) := by
  have hdiv : a / k ≤ a := Nat.div_le_self a k
  have hlogB : Nat.log 2 (2 ^ (a / k + 1) + 1) + 1 ≤ 4 * (a + 1) := by
    have h1 : 2 ^ (a / k + 1) + 1 ≤ 2 ^ (a + 2) := by
      have h2 : 2 ^ (a / k + 1) ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
      calc 2 ^ (a / k + 1) + 1 ≤ 2 ^ (a + 1) + 2 ^ (a + 1) := Nat.add_le_add h2 h3
        _ = 2 ^ (a + 2) := by ring
    have hlog := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (by decide : 1 < 2)] at hlog; omega
  have hpow : ∀ j ≤ max d_t d + 4, (a + 1) ^ j ≤ Cp * 2 ^ (a / k) := fun j hj =>
    (Nat.pow_le_pow_right (Nat.succ_pos a) hj).trans (hCp a)
  have hpow1 : 2 ^ (a / k) ≤ 2 ^ (2 * (a / k)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpow2 : 2 ^ (2 * (a / k)) ≤ 2 ^ (3 * (a / k)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have ht1 : (a + a) + (a + a) ≤ 4 * Cp * 2 ^ (2 * (a / k)) := by
    have h1 := hpow 1 (by omega); simp only [pow_one] at h1
    have h2 : Cp * 2 ^ (a / k) ≤ Cp * 2 ^ (2 * (a / k)) := Nat.mul_le_mul_left Cp hpow1
    have heq : 4 * Cp * 2 ^ (2 * (a / k)) = 4 * (Cp * 2 ^ (2 * (a / k))) := by ring
    omega
  have ht2 : (a + 1) * ((a / k + 1) * (a + 1)) ≤ Cp * 2 ^ (2 * (a / k)) := by
    have h1 : (a + 1) * ((a / k + 1) * (a + 1)) ≤ (a + 1) ^ 3 := by
      calc (a + 1) * ((a / k + 1) * (a + 1)) ≤ (a + 1) * ((a + 1) * (a + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = (a + 1) ^ 3 := by ring
    exact h1.trans ((hpow 3 (by omega)).trans (Nat.mul_le_mul_left Cp hpow1))
  have ht3 : (a + 1) * ((2 ^ (a / k + 1) + 1) * (Nat.log 2 (2 ^ (a / k + 1) + 1) + 1) ^ 2) ≤
      64 * Cp * 2 ^ (2 * (a / k)) := by
    have hB2 : 2 ^ (a / k + 1) + 1 ≤ 4 * 2 ^ (a / k) := by
      rw [pow_succ']; have := Nat.one_le_two_pow (n := a / k); omega
    have hL2 : (Nat.log 2 (2 ^ (a / k + 1) + 1) + 1) ^ 2 ≤ 16 * (a + 1) ^ 2 := by
      calc _ ≤ (4 * (a + 1)) ^ 2 := Nat.pow_le_pow_left hlogB 2
        _ = 16 * (a + 1) ^ 2 := by ring
    have h3 : (a + 1) ^ 3 ≤ Cp * 2 ^ (a / k) := hpow 3 (by omega)
    calc (a + 1) * ((2 ^ (a / k + 1) + 1) * (Nat.log 2 (2 ^ (a / k + 1) + 1) + 1) ^ 2)
        ≤ (a + 1) * ((4 * 2 ^ (a / k)) * (16 * (a + 1) ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hB2 hL2)
      _ = 64 * (a + 1) ^ 3 * 2 ^ (a / k) := by ring
      _ ≤ 64 * (Cp * 2 ^ (a / k)) * 2 ^ (a / k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 h3)
      _ = 64 * Cp * (2 ^ (a / k) * 2 ^ (a / k)) := by ring
      _ = 64 * Cp * 2 ^ (2 * (a / k)) := by rw [← pow_add, ← two_mul]
  have ht4 : (a + 1) ^ d ≤ Cp * 2 ^ (2 * (a / k)) :=
    (hpow d (by omega)).trans (Nat.mul_le_mul_left Cp hpow1)
  have ht5 : (a + 1) ^ d_t ≤ Cp * 2 ^ (2 * (a / k)) :=
    (hpow d_t (by omega)).trans (Nat.mul_le_mul_left Cp hpow1)
  have hdist : (a + 1) * ((a / k + 1) * (a + 1) +
      (2 ^ (a / k + 1) + 1) * (Nat.log 2 (2 ^ (a / k + 1) + 1) + 1) ^ 2) =
      (a + 1) * ((a / k + 1) * (a + 1)) +
      (a + 1) * ((2 ^ (a / k + 1) + 1) * (Nat.log 2 (2 ^ (a / k + 1) + 1) + 1) ^ 2) := by ring
  have hinner : (a + a) + (a + a) +
      (a + 1) * ((a / k + 1) * (a + 1) +
        (2 ^ (a / k + 1) + 1) * (Nat.log 2 (2 ^ (a / k + 1) + 1) + 1) ^ 2) +
      (a + 1) ^ d + (a + 1) ^ d_t ≤ (100 * Cp + 100) * 2 ^ (3 * (a / k)) := by
    have hsum71 : 4 * Cp * 2 ^ (2 * (a / k)) + Cp * 2 ^ (2 * (a / k)) +
        64 * Cp * 2 ^ (2 * (a / k)) + Cp * 2 ^ (2 * (a / k)) + Cp * 2 ^ (2 * (a / k)) ≤
        (100 * Cp + 100) * 2 ^ (3 * (a / k)) := by
      have h71 : 71 * Cp * 2 ^ (2 * (a / k)) ≤ (100 * Cp + 100) * 2 ^ (3 * (a / k)) :=
        Nat.mul_le_mul (by omega) hpow2
      have heq : 4 * Cp * 2 ^ (2 * (a / k)) + Cp * 2 ^ (2 * (a / k)) +
          64 * Cp * 2 ^ (2 * (a / k)) + Cp * 2 ^ (2 * (a / k)) + Cp * 2 ^ (2 * (a / k)) =
          71 * Cp * 2 ^ (2 * (a / k)) := by ring
      omega
    omega
  calc 2 ^ (5 * (a / k)) * _
      ≤ 2 ^ (5 * (a / k)) * ((100 * Cp + 100) * 2 ^ (3 * (a / k))) :=
        Nat.mul_le_mul_left _ hinner
    _ = (100 * Cp + 100) * (2 ^ (5 * (a / k)) * 2 ^ (3 * (a / k))) := by ring
    _ = (100 * Cp + 100) * 2 ^ (8 * (a / k)) := by
        rw [← pow_add, show 5 * (a / k) + 3 * (a / k) = 8 * (a / k) by omega]

/-- **Corollary `cor:randomized-ETH`** (`NP-hardness.tex:150-161`):
Assuming `RandomizedETH`, `C = satHardClass` satisfies:
1. `vcDim (C n) = 1` for all `n ≥ 1`, `C` is `NP`-enumerable, and for every `ε, δ > 0` there is an
   `O(1/ε)`-sample `2^{O(n)}`-time learner.
2. There is a constant `δ > 0` such that no algorithm running in time `2^{δ n}` can learn `C` to
   error `eccErrorConst justesenECC` using `δ n` samples.
3. For every `ε, δ > 0`, there is an `O(n/ε)`-sample learner running in linear time. -/
theorem cor_randomized_ETH (hETH : RandomizedETH) :
    let E := justesenECC
    let C := satHardClass
    (∀ n, 1 ≤ n → PACLearning.vcDim (C n) = 1) ∧
    IsNPEnumerable C ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ (alg : CompPACLearner (certDim E id)) (d c : ℕ),
        (∀ n, alg.samples n = ⌈Real.log δ⁻¹ / ε⌉₊) ∧
        alg.RunsInTime (fun n => ((n + 1) ^ (d + 1) + 1) * 2 ^ (c * n + c)) ∧
        alg.LearnsPAC C ε δ) ∧
    (∃ δ : ℝ, 0 < δ ∧
      ∀ alg : CompPACLearner (certDim E id),
        (∀ n, alg.samples n ≤ ⌊δ * n⌋₊) →
        alg.RunsInTime (fun n => ⌊(2 : ℝ) ^ (δ * n)⌋₊) →
        ¬ alg.LearnsPAC C (eccErrorConst E) (1 / 3)) ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ (alg : CompPACLearner (certDim E id)) (c : ℕ),
        (∀ n, alg.samples n ≤ c * ⌈((n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + c) ∧
        alg.RunsInTime (fun n =>
          (certDim E id n + 1) * (⌈((n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1)) ∧
        alg.LearnsPAC C ε δ) := by
  intro E C
  obtain ⟨d_sat, hV_sat⟩ := taggedSAT_isBoundedCertVerifier
  have ht_mono : Monotone (fun n : ℕ => (n + 1) ^ (d_sat + 1)) := fun _ _ h =>
    Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _
  have hpt : ∀ n, id n ≤ (n + 1) ^ (d_sat + 1) := fun n =>
    (Nat.le_succ n).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have hNPenum : IsNPEnumerable C := by
    obtain ⟨_, _, _, _, _, _, hNT⟩ := claim_enumerable E hV_sat ht_mono (fun _ => le_rfl) hpt
      Prod.snd (ComputableInPolyTime.snd encUnary encUnary) fun _ => rfl
    exact hNT.toIsNPEnumerable ⟨(Polynomial.X + 1) ^ (d_sat + 1), fun n => by simp⟩
      ComputableInPolyTime.id' ⟨Polynomial.X, fun n => by simp⟩
  refine ⟨?_, hNPenum, ?_, ?_, ?_⟩
  · intro n hn
    refine vcDim_certConceptClass E taggedSATVerifier id hn hn ⟨fun _ => false, ?_⟩
    rw [List.ofFn_const, lexFirstWitness_isSome_iff]
    refine ⟨List.replicate n false, by simp, ?_⟩
    cases n with
    | zero => omega
    | succ k => simp [taggedSATVerifier, List.replicate_succ]
  · intro ε δ hε0 hδ0
    obtain ⟨alg, c, hs, hr, hl⟩ := claim_vc_dimension_learner E hV_sat (fun _ => le_rfl) hpt hε0 hδ0
    exact ⟨alg, d_sat, c, hs, hr, hl⟩
  · obtain ⟨δ₀, hδ₀, hnotRT⟩ := hETH
    let k : ℕ := ⌈(16 : ℝ) / δ₀⌉₊ + 1
    have hk_pos : 0 < k := Nat.succ_pos _
    have hk_ge : (16 : ℝ) / δ₀ ≤ k := by
      dsimp only [k]; push_cast; linarith [Nat.le_ceil ((16 : ℝ) / δ₀)]
    have h8k : (8 : ℝ) / k ≤ δ₀ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hk_pos)]
      have h1 := (div_le_iff₀ hδ₀).mp hk_ge
      linarith
    refine ⟨(1 : ℝ) / k, by positivity, fun alg hsamp hTime hLearn => hnotRT ?_⟩
    let mFn : ℕ → ℕ := fun n => n / k
    let BFn : ℕ → ℕ := fun n => 2 ^ (n / k + 1)
    have hm_le : ∀ n, alg.samples n ≤ mFn n := fun n => by
      have := hsamp n; rwa [floor_inv_mul_eq_div] at this
    have hTB : ∀ n : ℕ, ⌊(2 : ℝ) ^ (((1 : ℝ) / k) * n)⌋₊ ≤ BFn n := fun n => by
      simpa only [BFn, pow_succ'] using floor_two_pow_div_le n k hk_pos
    obtain ⟨d, hRT_tag⟩ := cor_randomized_reduction_of_le E hV_sat (fun _ => le_rfl)
      hm_le hTime hTB hLearn (computableInO_div_const_unary k hk_pos)
      (computableInO_two_pow_div_succ_unary k hk_pos)
    obtain ⟨Cp, hCp⟩ := exists_le_mul_two_pow_div (max (d_sat + 1) d + 4) k hk_pos
    have hRT_tag8 : taggedSAT ∈ RTIME encBits fun N => 2 ^ (8 * (N / k)) := by
      refine RTIME_mono_of_le_mul_add (C := 100 * Cp + 100) (fun N => ?_) hRT_tag
      have h1 := exp_clock_rtime_bound (a := N) (d := d) (d_t := d_sat + 1) hk_pos hCp
      have hle : N + N ≤ (N + N) + (N + N) := Nat.le_add_right ..
      have hmono := Nat.mul_le_mul_left (2 ^ (5 * (N / k))) (by omega :
        N + N + (N + 1) * ((N / k + 1) * (N + 1) +
          (2 ^ (N / k + 1) + 1) * (Nat.log 2 (2 ^ (N / k + 1) + 1) + 1) ^ 2) +
          (N + 1) ^ d + (N + 1) ^ (d_sat + 1) ≤
        (N + N) + (N + N) + (N + 1) * ((N / k + 1) * (N + 1) +
          (2 ^ (N / k + 1) + 1) * (Nat.log 2 (2 ^ (N / k + 1) + 1) + 1) ^ 2) +
          (N + 1) ^ d + (N + 1) ^ (d_sat + 1))
      exact (hmono.trans h1).trans (Nat.le_add_right ..)
    -- Linear-time reduction `φ ↦ true :: encCNF φ` from `SAT` to `taggedSAT`
    let redSAT : CNF ℕ → List Bool := fun φ => true :: encCNF φ
    have hred_inO : ComputableInO redSAT encCNF encBits
        (fun φ => (encCNF φ).length) (fun φ => (encCNF φ).length) := by
      have h1 := (ComputableInO.const (encIn := encCNF) (encMid := encBits) [true]).append
        (ComputableInO.of_eq (f := encCNF) (encIn := encCNF) (encMid := encBits) fun _ => rfl)
        (encOut := encBits) (g := redSAT) fun _ => rfl
      exact h1.mono 4 (fun _ => by omega) (fun _ => by omega)
    have hred_iff : ∀ φ : CNF ℕ, φ ∈ Cslib.Complexity.SAT ↔ redSAT φ ∈ taggedSAT := fun φ => by
      simp only [mem_SAT, taggedSAT, Set.mem_ofPred_eq, redSAT, taggedSATVerifier,
        cnfDecoder.decode_enc, decide_true, Bool.true_and, List.length_cons]
      constructor
      · rintro ⟨τ, hτ⟩
        have hlen := SAT.length_vars_le φ
        refine ⟨false :: (φ.vars.map τ ++ List.replicate ((encCNF φ).length - φ.vars.length) false),
          by simp [hlen], ?_⟩
        simp only [List.tail_cons, SAT.verifier]
        exact (CNF.eval_congr fun _ hv => SAT.assignment_vars_map_append φ τ _ hv).trans hτ
      · rintro ⟨w, -, hacc⟩
        exact ⟨SAT.assignment φ w.tail, hacc⟩
    obtain ⟨C1, hC1⟩ := exists_le_mul_two_pow_div 1 k hk_pos
    refine mem_RTIME_of_computableInO_reduction (C := 512 + 4 * C1 + 10) hred_inO hred_iff
      (fun φ => ?_) hRT_tag8
    set n := (encCNF φ).length
    have hlen_red : (encBits (redSAT φ)).length = n + 1 := rfl
    rw [hlen_red]
    have hdiv_succ : (n + 1) / k ≤ n / k + 1 := by
      have := Nat.div_le_div_right (c := k) (show n + 1 ≤ n + k by omega)
      rwa [Nat.add_div_right n hk_pos] at this
    have hpow8 : 2 ^ (8 * ((n + 1) / k)) ≤ 256 * 2 ^ (8 * (n / k)) := by
      calc 2 ^ (8 * ((n + 1) / k)) ≤ 2 ^ (8 * (n / k + 1)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 hdiv_succ)
        _ = 2 ^ (8 * (n / k) + 8) := by ring_nf
        _ = 256 * 2 ^ (8 * (n / k)) := by rw [pow_add, mul_comm]; norm_num
    have hfl := two_pow_mul_div_le_floor (a := n) (c := 8) (k := k) hk_pos h8k
    have hn_le : n ≤ C1 * 2 ^ (8 * (n / k)) := by
      have h1 : n + 1 ≤ C1 * 2 ^ (n / k) := by simpa only [pow_one] using hC1 n
      have h2 : 2 ^ (n / k) ≤ 2 ^ (8 * (n / k)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h3 := Nat.mul_le_mul_left C1 h2
      omega
    have hcomb : n + n + 2 ^ (8 * ((n + 1) / k)) ≤ (2 * C1 + 256) * 2 ^ (8 * (n / k)) := by
      have heq : (2 * C1 + 256) * 2 ^ (8 * (n / k)) =
          2 * (C1 * 2 ^ (8 * (n / k))) + 256 * 2 ^ (8 * (n / k)) := by ring
      omega
    have hfinal := hcomb.trans (Nat.mul_le_mul_left (2 * C1 + 256) hfl)
    have heq2 : (2 * C1 + 256) * (2 * ⌊(2 : ℝ) ^ (δ₀ * n)⌋₊ + 2) =
        (4 * C1 + 512) * ⌊(2 : ℝ) ^ (δ₀ * n)⌋₊ + (4 * C1 + 512) := by ring
    have heq3 : (512 + 4 * C1 + 10) * ⌊(2 : ℝ) ^ (δ₀ * n)⌋₊ =
        (4 * C1 + 512) * ⌊(2 : ℝ) ^ (δ₀ * n)⌋₊ + 10 * ⌊(2 : ℝ) ^ (δ₀ * n)⌋₊ := by ring
    omega
  · intro ε δ hε0 hδ0
    exact cor_large_samples_upper_bound E hV_sat hε0 hδ0

/-! ### 6. Exponential-time lower bounds for `NP` (`NP-hardness.tex:163-175`) -/

/-- **Corollary `cor:exp-lower-bound-NP`** (`NP-hardness.tex:163-171`):
Let `p : Polynomial ℕ` satisfy `∀ n, n ≤ p.eval n`, and suppose there is a language
`L ∈ NTIME encBits p.eval` requiring `2^{Ω(p.eval n)}` randomized time (`∃ δ₀ > 0,
L ∉ RTIME encBits (fun n => ⌊(2 : ℝ) ^ (δ₀ * p.eval n)⌋₊)`). Then `C = npHardClass p.eval`
satisfies:
1. `vcDim (C n) = 1` for all `n ≥ 1`, `C` is `NP`-enumerable, and for every `ε, δ > 0` there is an
   `O(1/ε)`-sample `2^{O(p(n))}`-time learner.
2. There is a constant `δ > 0` such that no `2^{δ p(n)}`-time learner can learn `C` to error
   `eccErrorConst justesenECC` using `δ p(n)` samples.
3. For every `ε, δ > 0`, there is an `O(p(n)/ε)`-sample learner running in linear time. -/
theorem cor_exp_lower_bound_NP {p : Polynomial ℕ} (hp_ge : ∀ n, n ≤ p.eval n)
    {L : Set (List Bool)} (hL : L ∈ NTIME encBits p.eval)
    (hHard : ∃ δ₀ : ℝ, 0 < δ₀ ∧ L ∉ RTIME encBits fun n => ⌊(2 : ℝ) ^ (δ₀ * p.eval n)⌋₊) :
    let E := justesenECC
    let C := npHardClass p.eval
    let tU : ℕ → ℕ := fun n => (p.eval n + 1) * (Nat.log 2 (p.eval n + 1) + 1)
    (∀ n, 1 ≤ n → PACLearning.vcDim (C n) = 1) ∧
    IsNPEnumerable C ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ (alg : CompPACLearner (certDim E p.eval)) (c : ℕ),
        (∀ n, alg.samples n = ⌈Real.log δ⁻¹ / ε⌉₊) ∧
        alg.RunsInTime (fun n => (tU n + 1) * 2 ^ (c * p.eval n + c)) ∧
        alg.LearnsPAC C ε δ) ∧
    (∃ δ : ℝ, 0 < δ ∧
      ∀ alg : CompPACLearner (certDim E p.eval),
        (∀ n, alg.samples n ≤ ⌊δ * p.eval n⌋₊) →
        alg.RunsInTime (fun n => ⌊(2 : ℝ) ^ (δ * p.eval n)⌋₊) →
        ¬ alg.LearnsPAC C (eccErrorConst E) (1 / 3)) ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ (alg : CompPACLearner (certDim E p.eval)) (c : ℕ),
        (∀ n, alg.samples n ≤ c * ⌈((p.eval n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + c) ∧
        alg.RunsInTime (fun n =>
          (certDim E p.eval n + 1) * (⌈((p.eval n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1)) ∧
        alg.LearnsPAC C ε δ) := by
  intro E C tU
  have hp_tc : TimeConstructible p.eval := timeConstructible_polynomial_eval hp_ge
  have hp_mono : Monotone p.eval := fun _ _ h => Polynomial.eval_mono p h
  obtain ⟨hp_pad, hp_stretch⟩ := polynomial_pad_and_stretch hp_ge
  have hMain := thm_NP_formal hp_tc hp_ge hp_mono
  have hNPenum : IsNPEnumerable C := isNPEnumerable_npHardClass_poly hp_ge
  refine ⟨hMain.1, hNPenum, hMain.2.2.1, ?_, hMain.2.2.2.2.2.1⟩
  obtain ⟨δ₀, hδ₀, hnotRT⟩ := hHard
  -- Fix the reduction stretch `c_red` and polynomial stretch factor `C_str` BEFORE choosing `δ`
  obtain ⟨c_red, hc_red, hpull⟩ := mem_RTIME_of_taggedUniversalNTIME hp_ge hp_mono hp_pad hL
  obtain ⟨C_str, hC_str⟩ := hp_stretch c_red
  let k : ℕ := ⌈(16 : ℝ) * (C_str + 1) / δ₀⌉₊ + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_ge : (16 : ℝ) * (C_str + 1) / δ₀ ≤ k := by
    dsimp only [k]; push_cast; linarith [Nat.le_ceil ((16 : ℝ) * (C_str + 1) / δ₀)]
  have h8C_k : ((8 * (C_str + 1) : ℕ) : ℝ) / k ≤ δ₀ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk_pos)]
    have h1 := (div_le_iff₀ hδ₀).mp hk_ge
    push_cast; linarith
  refine ⟨(1 : ℝ) / k, by positivity, fun alg hsamp hTime hLearn => hnotRT ?_⟩
  let mFn : ℕ → ℕ := fun n => p.eval n / k
  let BFn : ℕ → ℕ := fun n => 2 ^ (p.eval n / k + 1)
  have hm_le : ∀ n, alg.samples n ≤ mFn n := fun n => by
    have := hsamp n; rwa [floor_inv_mul_eq_div] at this
  have hTB : ∀ n : ℕ, ⌊(2 : ℝ) ^ (((1 : ℝ) / k) * p.eval n)⌋₊ ≤ BFn n := fun n => by
    simpa only [BFn, pow_succ'] using floor_two_pow_div_le (p.eval n) k hk_pos
  obtain ⟨d, hRT_tag⟩ := hMain.2.2.2.2.1 hm_le hTime hTB hLearn
    (computableInO_poly_div_unary p k hk_pos)
    (computableInO_two_pow_poly_div_succ_unary p k hk_pos)
  obtain ⟨Cp, hCp⟩ := exists_le_mul_two_pow_div (max 2 d + 4) k hk_pos
  have hRT_tag8 : taggedUniversalNTIME p.eval ∈ RTIME encBits fun N => 2 ^ (8 * (p.eval N / k))
    := by
    refine RTIME_mono_of_le_mul_add (C := 100 * Cp + 100) (fun N => ?_) hRT_tag
    set a := p.eval N
    have hNa : N ≤ a := hp_ge N
    have htU_le : tU N ≤ (a + 1) ^ 2 := by
      have hlog : Nat.log 2 (a + 1) + 1 ≤ a + 1 := by
        have := Nat.log_lt_self 2 (Nat.succ_ne_zero a); rw [Nat.succ_eq_add_one] at this; omega
      dsimp only [tU, a]; rw [sq]; exact Nat.mul_le_mul_left _ hlog
    have h1 := exp_clock_rtime_bound (a := a) (d := d) (d_t := 2) hk_pos hCp
    have hmono := Nat.mul_le_mul_left (2 ^ (5 * (a / k))) (by omega :
      (a + N) + (a + N) + (a + 1) * ((a / k + 1) * (a + 1) +
        (2 ^ (a / k + 1) + 1) * (Nat.log 2 (2 ^ (a / k + 1) + 1) + 1) ^ 2) +
        (a + 1) ^ d + tU N ≤
      (a + a) + (a + a) + (a + 1) * ((a / k + 1) * (a + 1) +
        (2 ^ (a / k + 1) + 1) * (Nat.log 2 (2 ^ (a / k + 1) + 1) + 1) ^ 2) +
        (a + 1) ^ d + (a + 1) ^ 2)
    exact (hmono.trans h1).trans (Nat.le_add_right ..)
  have hRT_L := hpull hRT_tag8
  obtain ⟨C1, hC1⟩ := exists_le_mul_two_pow_div 1 k hk_pos
  let Kfin : ℕ := 2 * (2 ^ (16 * (C_str + 1)) + C1) + 10
  refine RTIME_mono_of_le_mul_add (C := Kfin) (fun n => ?_) hRT_L
  set a := p.eval n
  have hstr : p.eval (c_red * n + c_red) ≤ C_str * (a + 1) := hC_str n
  have hdiv_str : p.eval (c_red * n + c_red) / k ≤ (C_str + 1) * (a / k) + 2 * (C_str + 1) := by
    have ha_le : a + 1 ≤ k * (a / k + 1) := by have := Nat.lt_mul_div_succ a hk_pos; omega
    have hmul : C_str * (a + 1) ≤ ((C_str + 1) * (a / k) + 2 * (C_str + 1)) * k := by
      have h1 := Nat.mul_le_mul_left C_str ha_le
      have heq : C_str * (k * (a / k + 1)) = (C_str * (a / k) + C_str) * k := by ring
      have h2 : C_str * (a / k) + C_str ≤ (C_str + 1) * (a / k) + 2 * (C_str + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _)) (by omega)
      exact (h1.trans_eq heq).trans (Nat.mul_le_mul_right k h2)
    exact (Nat.div_le_div_right (hstr.trans hmul)).trans_eq (Nat.mul_div_cancel _ hk_pos)
  have hpow8 : 2 ^ (8 * (p.eval (c_red * n + c_red) / k)) ≤
      2 ^ (16 * (C_str + 1)) * 2 ^ (8 * (C_str + 1) * (a / k)) := by
    calc 2 ^ (8 * (p.eval (c_red * n + c_red) / k))
        ≤ 2 ^ (8 * ((C_str + 1) * (a / k) + 2 * (C_str + 1))) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 hdiv_str)
      _ = 2 ^ (8 * (C_str + 1) * (a / k) + 16 * (C_str + 1)) := by ring_nf
      _ = 2 ^ (16 * (C_str + 1)) * 2 ^ (8 * (C_str + 1) * (a / k)) := by rw [pow_add, mul_comm]
  have hfl := two_pow_mul_div_le_floor (a := a) (c := 8 * (C_str + 1)) (k := k) hk_pos h8C_k
  have hn_le : n ≤ C1 * 2 ^ (8 * (C_str + 1) * (a / k)) := by
    have h1 : a + 1 ≤ C1 * 2 ^ (a / k) := by simpa only [pow_one] using hC1 a
    have h2 : 2 ^ (a / k) ≤ 2 ^ (8 * (C_str + 1) * (a / k)) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by positivity))
    have hna : n ≤ a := hp_ge n
    have h3 := Nat.mul_le_mul_left C1 h2
    omega
  have hcomb : 2 ^ (8 * (p.eval (c_red * n + c_red) / k)) + n ≤
      (2 ^ (16 * (C_str + 1)) + C1) * 2 ^ (8 * (C_str + 1) * (a / k)) := by
    rw [add_mul]; exact Nat.add_le_add hpow8 hn_le
  have hfinal := hcomb.trans (Nat.mul_le_mul_left (2 ^ (16 * (C_str + 1)) + C1) hfl)
  dsimp only [Kfin]
  nlinarith only [hfinal]

end Papers.arxiv_2507_13222
