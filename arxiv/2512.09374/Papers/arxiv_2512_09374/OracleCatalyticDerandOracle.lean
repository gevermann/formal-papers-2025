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

public import Papers.arxiv_2512_09374.OracleCatalyticDerandCore
public import Papers.arxiv_2512_09374.OracleCatalyticQueryGen
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified `NP` Oracle and Parameter Arithmetic for Two-Round Catalytic Derandomization

This module defines the parameter schedule, canonical circuit-certificate predicate, logspace
arithmetic combinators, and combined `NP` oracle `derandOracle` used to prove
`BPP, MA, coMA, ZPP^{NP[1]} ⊆ CL^{NP}_{2-round}` (`oracle.tex:293-312`):

* `drTau`, `drB`, `drNSTV`, `drSSTV`, `drLT`, `drM`, `drHLen`, `drBW`, `drLW`, `drL`, `drL'`,
  `drWMax`, `drStride0`, `drStride1`, `drSeed`: exact STV/NW parameter schedule with symbolic
  polynomial upper bounds and `O(log n)`-space `ComputableInSpace` combinators (`oc_budget_twoPow`).
* `derandCanonCert`: polynomial-time checker verifying a `drM e n`-bit De Morgan circuit
  certificate computes truth table `T` on `drNSTV e n` inputs.
* `DerandOracleSpec`, `derandOracle`, `derandOracle_mem_NP`, and exact characterizations
  `mem_derandOracle_qYes`, `mem_derandOracle_qNo`, `mem_derandOracle_q1` ..
  `mem_derandOracle_qHard`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.PRG.NisanWigderson

/-! ### 1. STV/NW Catalytic Block Parameters and Symbolic Polynomial Bounds -/

section DerandParams

/-- Hardness scale parameter `τ(n) = 10 + e * (log2 n + 1)`. -/
@[expose] def drTau (e n : ℕ) : ℕ := 10 + e * (Nat.log2 n + 1)

theorem drTau_eq (e n : ℕ) : drTau e n = 10 + e * (Nat.log2 n + 1) := rfl

/-- STV block parameter `b(n) = 200 * τ(n)`. -/
@[expose] def drB (e n : ℕ) : ℕ := 200 * drTau e n

theorem drB_eq (e n : ℕ) : drB e n = 200 * drTau e n := rfl

/-- Truth-table input width `n_STV = 81 * b(n)`. -/
@[expose] def drNSTV (e n : ℕ) : ℕ := 81 * drB e n

theorem drNSTV_eq (e n : ℕ) : drNSTV e n = 81 * drB e n := rfl

/-- Circuit size threshold `S_STV = 2 ^ (40 * b(n))`. -/
@[expose] def drSSTV (e n : ℕ) : ℕ := 2 ^ (40 * drB e n)

/-- Truth-table length `L_T = 2 ^ n_STV`. -/
@[expose] def drLT (e n : ℕ) : ℕ := 2 ^ drNSTV e n

theorem drLT_eq (e n : ℕ) : drLT e n = 2 ^ drNSTV e n := rfl

/-- Canonical circuit-certificate bit length `m = certLength n_STV S_STV`. -/
@[expose] def drM (e n : ℕ) : ℕ := certLength (drNSTV e n) (drSSTV e n)

/-- Header index bit-width `hLen = size m + 2` (Case-A header `true :: encFixed hLen j` has length
`hLen + 1`). -/
@[expose] def drHLen (e n : ℕ) : ℕ := Nat.size (drM e n) + 2

theorem drHLen_eq (e n : ℕ) : drHLen e n = Nat.size (drM e n) + 2 := rfl

/-- Weight bit-width per certificate coordinate `B_W = hLen + 2` (`(hLen + 1) + 1`, so `Δ = 1`). -/
@[expose] def drBW (e n : ℕ) : ℕ := drHLen e n + 2

theorem drBW_eq (e n : ℕ) : drBW e n = drHLen e n + 2 := rfl

/-- Weight-table slice length `L_W = m * B_W`. -/
@[expose] def drLW (e n : ℕ) : ℕ := drM e n * drBW e n

theorem drLW_eq (e n : ℕ) : drLW e n = drM e n * drBW e n := rfl

/-- Uncompressed `(T_i, W_i)` block length `L = L_T + L_W`. -/
@[expose] def drL (e n : ℕ) : ℕ := drLT e n + drLW e n

theorem drL_eq (e n : ℕ) : drL e n = drLT e n + drLW e n := rfl

/-- Compressed block length `L' = L - 1` (uniform across both Case A and Case B!). -/
@[expose] def drL' (e n : ℕ) : ℕ := drL e n - 1

/-- Polynomial upper bound `32 * m ^ 2` on `weightSum m B_W W C`. -/
@[expose] def drWMax (e n : ℕ) : ℕ := 32 * drM e n * drM e n

/-- Round-0 queries per block: for each `wVal ∈ [0 .. wMax]`, `1` weight query + `2 * m` threshold
queries + `m` isolated-circuit bit writes (`3 * m + 1` per weight), plus `2` compression steps. -/
@[expose] def drStride0 (e n : ℕ) : ℕ :=
  (drWMax e n + 1) * (3 * drM e n + 1) + 2

theorem drStride0_eq (e n : ℕ) : drStride0 e n = (drWMax e n + 1) * (3 * drM e n + 1) + 2 := rfl

/-- Round-1 queries per block: Case-A `q4`/`q5` scan + Case-B `m + 2` circuit evaluations + 2
restoration trigger steps. -/
@[expose] def drStride1 (e n : ℕ) : ℕ :=
  2 * (drWMax e n + 1) + (drM e n + 2) + 2

/-- Constant Nisan–Wigderson seed multiplier `2 ^ (8 * 16400 + 1) + 1` for STV (`c = 16400`). -/
@[expose] def drSeedCoeff : ℕ := 2 ^ (8 * 16400 + 1) + 1

theorem drSeedCoeff_eq : drSeedCoeff = 2 ^ (8 * 16400 + 1) + 1 := rfl

/-- Nisan–Wigderson seed length for STV (`c = 16400`, since `4 * 82 * 200 * τ = 16400 * 4 * τ`). -/
@[expose] def drSeed (e n : ℕ) : ℕ := drSeedCoeff * drTau e n

theorem drSeed_eq (e n : ℕ) : drSeed e n = drSeedCoeff * drTau e n := rfl

/-- End-aligned base offset of the `N`-block region on the catalytic tape (`base + N * L = cat`). -/
@[expose] def drBaseOff (e : ℕ) (pN pCat : Polynomial ℕ) (n : ℕ) : ℕ :=
  pCat.eval n - pN.eval n * drL e n

theorem drTau_ge_ten (e n : ℕ) : 10 ≤ drTau e n := by unfold drTau; omega

theorem drB_ge_five (e n : ℕ) : 5 ≤ drB e n := by
  have := drTau_ge_ten e n; unfold drB; omega

theorem drSSTV_pos (e n : ℕ) : 1 ≤ drSSTV e n := Nat.one_le_two_pow

theorem drM_pos (e n : ℕ) : 1 ≤ drM e n := by
  have := drSSTV_pos e n; unfold drM certLength; omega

theorem drTwoMulM_lt_LT (e n : ℕ) : 2 * drM e n < drLT e n :=
  stv_certLength_lt_half (drB_ge_five e n)

theorem drM_add_two_le_LT (e n : ℕ) : drM e n + 2 ≤ drLT e n := by
  have h1 := drM_pos e n
  have h2 := drTwoMulM_lt_LT e n
  omega

theorem drL_ge_four (e n : ℕ) : 4 ≤ drL e n := by
  have h1 := drM_pos e n
  have h2 := drM_add_two_le_LT e n
  have hbw : 4 ≤ drBW e n := by unfold drBW drHLen; omega
  have hlw : 4 ≤ drLW e n := by unfold drLW; nlinarith
  unfold drL; omega

theorem drL'_add_one (e n : ℕ) : drL' e n + 1 = drL e n := by
  have := drL_ge_four e n; unfold drL'; omega

theorem drM_lt_two_pow_hLen (e n : ℕ) : drM e n < 2 ^ drHLen e n := by
  unfold drHLen
  have h := Nat.lt_size_self (drM e n)
  rw [pow_succ, pow_succ]; omega

theorem two_pow_drBW_le (e n : ℕ) : 2 ^ drBW e n ≤ 32 * drM e n := by
  unfold drBW drHLen
  have h := two_pow_size_le_two_mul (drM_pos e n)
  rw [show Nat.size (drM e n) + 2 + 2 = Nat.size (drM e n) + 4 by omega, pow_add]
  have h16 : 2 ^ 4 = 16 := by norm_num
  rw [h16]; omega

theorem drWeightSum_le_drWMax (e n : ℕ) (W C : List Bool) :
    weightSum (drM e n) (drBW e n) W C ≤ drWMax e n := by
  calc weightSum (drM e n) (drBW e n) W C
      ≤ drM e n * 2 ^ drBW e n := weightSum_le _ _ _ _
    _ ≤ drM e n * (32 * drM e n) := Nat.mul_le_mul_left _ (two_pow_drBW_le e n)
    _ = drWMax e n := by unfold drWMax; ring

/-- Symbolic polynomial bound on `2 ^ (K * drTau e n)` (never evaluates `2 ^ K` in the kernel!). -/
theorem two_pow_mul_drTau_le (K e n : ℕ) :
    2 ^ (K * drTau e n) ≤ 2 ^ (K * (10 + e)) * (n + 1) ^ (K * e) := by
  have hlog : 2 ^ Nat.log2 n ≤ n + 1 := by
    rw [Nat.log2_eq_log_two]
    by_cases h0 : n = 0
    · simp [h0]
    · exact (Nat.pow_log_le_self 2 h0).trans (Nat.le_succ n)
  have hexp : K * drTau e n = K * (10 + e) + Nat.log2 n * (K * e) := by
    unfold drTau; ring
  rw [hexp, pow_add]
  refine Nat.mul_le_mul_left _ ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left hlog (K * e)

theorem polyBounded_two_pow_mul_drTau (K e : ℕ) :
    PolyBounded (fun n : ℕ => n) (fun n => 2 ^ (K * drTau e n)) :=
  PolyBounded.of_forall_le (2 ^ (K * (10 + e))) (K * e) fun n => two_pow_mul_drTau_le K e n

private theorem polyBounded_polyEval (p : Polynomial ℕ) :
    PolyBounded (fun n : ℕ => n) (fun n => p.eval n) := by
  have hsum : (fun n : ℕ => p.eval n) = fun n => ∑ i ∈ p.support, p.coeff i * n ^ i := by
    funext n; exact Polynomial.eval_eq_sum
  rw [hsum]
  exact PolyBounded.sum p.support fun i _ =>
    (PolyBounded.const (p.coeff i)).mul (PolyBounded.self.pow i)

theorem drTau_le_lin (e n : ℕ) : drTau e n ≤ (e + 10) * (n + 1) := by
  have hlog : Nat.log2 n ≤ n := Nat.log2_le_self n
  unfold drTau
  nlinarith

theorem drL_le_bound (e n : ℕ) :
    drL e n ≤ 2 ^ (16200 * drTau e n) + 2 ^ (16200 * drTau e n) * (16200 * drTau e n + 4) := by
  have hlt : drLT e n = 2 ^ (16200 * drTau e n) := by
    unfold drLT drNSTV drB; congr 1; ring
  have hm : drM e n ≤ 2 ^ (16200 * drTau e n) := by
    have := drTwoMulM_lt_LT e n; omega
  have hsz : Nat.size (drM e n) ≤ 16200 * drTau e n := by
    refine Nat.size_le.mpr ?_
    have := drTwoMulM_lt_LT e n; omega
  have hbw : drBW e n ≤ 16200 * drTau e n + 4 := by unfold drBW drHLen; omega
  unfold drL drLW
  rw [hlt]
  exact Nat.add_le_add_left (Nat.mul_le_mul hm hbw) _

/-- Explicit polynomial upper-bounding `drL e n` for all `n`. -/
theorem exists_drPMaxL (e : ℕ) : ∃ pL : Polynomial ℕ, ∀ n, drL e n ≤ pL.eval n := by
  have hpb1 : PolyBounded (fun n : ℕ => n) (fun n => 2 ^ (16200 * drTau e n)) :=
    polyBounded_two_pow_mul_drTau 16200 e
  have hpb2 : PolyBounded (fun n : ℕ => n) (fun n => 16200 * drTau e n + 4) :=
    PolyBounded.of_forall_le (16200 * (e + 10) + 4) 1 fun n => by
      have := drTau_le_lin e n; simp only [pow_one]; nlinarith
  have hpbL : PolyBounded (fun n : ℕ => n) (fun n => drL e n) :=
    (hpb1.add (hpb1.mul hpb2)).mono (drL_le_bound e)
  obtain ⟨C, d, hC⟩ := hpbL.exists_le
  refine ⟨Polynomial.C C * (Polynomial.X + Polynomial.C 1) ^ d, fun n => ?_⟩
  simpa using hC n

theorem drBaseOff_eqs (e : ℕ) (pN pFree : Polynomial ℕ) (n : ℕ)
    (hL : pN.eval n * drL e n ≤ pFree.eval n) :
    drBaseOff e pN (pFree + pN) n + pN.eval n * drL e n = (pFree + pN).eval n ∧
    drBaseOff e pN (pFree + pN) n + pN.eval n * drL' e n = pFree.eval n := by
  unfold drBaseOff
  have hcat : (pFree + pN).eval n = pFree.eval n + pN.eval n := Polynomial.eval_add
  have hL' : drL' e n + 1 = drL e n := drL'_add_one e n
  have hmul : pN.eval n * drL' e n + pN.eval n = pN.eval n * drL e n := by
    calc pN.eval n * drL' e n + pN.eval n = pN.eval n * (drL' e n + 1) := by ring
      _ = pN.eval n * drL e n := by rw [hL']
  omega

/-- Symbolic polynomial upper-bounding all register values and query indices in both rounds. -/
theorem exists_drBoundPoly (e : ℕ) (pN : Polynomial ℕ) :
    ∃ pB : Polynomial ℕ, ∀ n,
      2 + pN.eval n * drStride0 e n +
      1 + pN.eval n * drStride1 e n +
      drWMax e n + pN.eval n + drL e n + drM e n + 16 ≤ pB.eval n := by
  have hLT : PolyBounded (fun n : ℕ => n) (fun n => drLT e n) :=
    (polyBounded_two_pow_mul_drTau 16200 e).mono fun n => by
      unfold drLT drNSTV drB; rw [show 81 * (200 * drTau e n) = 16200 * drTau e n by ring]
  have hM : PolyBounded (fun n : ℕ => n) (fun n => drM e n) :=
    hLT.mono fun n => by have := drTwoMulM_lt_LT e n; omega
  have hW : PolyBounded (fun n : ℕ => n) (fun n => drWMax e n) :=
    ((PolyBounded.const 32).mul (hM.mul hM)).mono fun n => by unfold drWMax; ring_nf; exact le_rfl
  obtain ⟨pL, hpL⟩ := exists_drPMaxL e
  have hL : PolyBounded (fun n : ℕ => n) (fun n => drL e n) :=
    (polyBounded_polyEval pL).mono hpL
  have hN : PolyBounded (fun n : ℕ => n) (fun n => pN.eval n) := polyBounded_polyEval pN
  have hS0 : PolyBounded (fun n : ℕ => n) (fun n => drStride0 e n) := by
    unfold drStride0
    exact ((hW.add (PolyBounded.const 1)).mul
      (((PolyBounded.const 3).mul hM).add (PolyBounded.const 1))).add (PolyBounded.const 2)
  have hS1 : PolyBounded (fun n : ℕ => n) (fun n => drStride1 e n) := by
    unfold drStride1
    exact ((((PolyBounded.const 2).mul (hW.add (PolyBounded.const 1))).add
      (hM.add (PolyBounded.const 2))).add (PolyBounded.const 2))
  have hall := (((((((PolyBounded.const 2).add (hN.mul hS0)).add (PolyBounded.const 1)).add
    (hN.mul hS1)).add hW).add hN).add hL).add (hM.add (PolyBounded.const 16))
  obtain ⟨C, d, hC⟩ := hall.exists_le
  refine ⟨Polynomial.C C * (Polynomial.X + Polynomial.C 1) ^ d, fun n => ?_⟩
  have hn := hC n
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X]
  omega

end DerandParams

/-! ### 2. `ComputableInSpace` Combinators for `2 ^ k` and Derandomization Parameters -/

section DerandSpaceCombinators

private theorem decFixed_replicate_false_snoc_true (k : ℕ) :
    decFixed (List.replicate k false ++ [true]) = 2 ^ k := by
  induction k with
  | zero => simp [decFixed_cons, decFixed_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, decFixed_cons]
    simp [ih, pow_succ, Nat.mul_comm]

/-- Computing `2 ^ k` in `O(k)` space via `decFixed (List.replicate k false ++ [true])`,
valid whenever `k x` is linear in the budget `Bs x` (e.g., `k = O(log n)`). -/
theorem oc_budget_twoPow {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {k : α → ℕ} (hk : ComputableInSpace k encIn encNat Bs)
    (hlin : ∃ C, ∀ x, k x ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => 2 ^ k x) encIn encNat Bs := by
  have hrep := budget_bitsReplicateFalse hk hlin
  have hsnoc := budget_bitsSnoc hrep (budget_const true)
  exact (budget_decFixed hsnoc).of_enc_eq fun x =>
    congrArg encNat (decFixed_replicate_false_snoc_true (k x)).symm

theorem budget_drTau {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun x => drTau e (n x)) encIn encNat Bs :=
  budget_natAdd (budget_const 10)
    (budget_natMul (budget_const e) (budget_natAdd (oc_budget_natLog2 hn) (budget_const 1)))

private theorem natLog2_le_encNat_len (n : ℕ) : Nat.log2 n ≤ (encNat n).length := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.log2_eq_log_two]
  by_cases h0 : n = 0
  · simp [h0]
  · have h1 : Nat.log 2 n < Nat.size n := by
      by_contra hge
      have hlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
      have hle : 2 ^ Nat.size n ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right two_pos (by omega)
      have hlog := Nat.pow_log_le_self 2 h0
      omega
    omega

theorem budget_drB {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun x => drB e (n x)) encIn encNat Bs :=
  budget_natMul (budget_const 200) (budget_drTau e hn)

theorem budget_drNSTV {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun x => drNSTV e (n x)) encIn encNat Bs :=
  budget_natMul (budget_const 81) (budget_drB e hn)

theorem budget_drSSTV {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drSSTV e (n x)) encIn encNat Bs := by
  obtain ⟨C, hC⟩ := hlog
  refine oc_budget_twoPow (budget_natMul (budget_const 40) (budget_drB e hn))
    ⟨8000 * (e * (C + 1) + 10), fun x => ?_⟩
  have h1 := hC x
  unfold drB drTau
  nlinarith

theorem budget_drLT {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drLT e (n x)) encIn encNat Bs := by
  obtain ⟨C, hC⟩ := hlog
  refine oc_budget_twoPow (budget_drNSTV e hn) ⟨16200 * (e * (C + 1) + 10), fun x => ?_⟩
  have h1 := hC x
  unfold drNSTV drB drTau
  nlinarith

theorem budget_drM {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drM e (n x)) encIn encNat Bs := by
  have hnS := budget_drNSTV e hn
  have hsS := budget_drSSTV e hn hlog
  have hns := budget_natAdd hnS hsS
  exact budget_natAdd (budget_natAdd hsS hns)
    (budget_natMul hsS (budget_natAdd (budget_const 3) (budget_natMul (budget_const 2) hns)))

theorem budget_drHLen {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drHLen e (n x)) encIn encNat Bs :=
  budget_natAdd (budget_natSize (budget_drM e hn hlog)) (budget_const 2)

theorem budget_drBW {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drBW e (n x)) encIn encNat Bs :=
  budget_natAdd (budget_drHLen e hn hlog) (budget_const 2)

theorem budget_drLW {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drLW e (n x)) encIn encNat Bs :=
  budget_natMul (budget_drM e hn hlog) (budget_drBW e hn hlog)

theorem budget_drL {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drL e (n x)) encIn encNat Bs :=
  budget_natAdd (budget_drLT e hn hlog) (budget_drLW e hn hlog)

theorem budget_drL' {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drL' e (n x)) encIn encNat Bs :=
  budget_natSub (budget_drL e hn hlog) (budget_const 1)

theorem budget_drWMax {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drWMax e (n x)) encIn encNat Bs :=
  budget_natMul (budget_natMul (budget_const 32) (budget_drM e hn hlog)) (budget_drM e hn hlog)

theorem budget_drStride0 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drStride0 e (n x)) encIn encNat Bs :=
  budget_natAdd
    (budget_natMul
      (budget_natAdd (budget_drWMax e hn hlog) (budget_const 1))
      (budget_natAdd (budget_natMul (budget_const 3) (budget_drM e hn hlog)) (budget_const 1)))
    (budget_const 2)

theorem budget_drStride1 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (e : ℕ)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drStride1 e (n x)) encIn encNat Bs :=
  budget_natAdd
    (budget_natAdd
      (budget_natMul (budget_const 2) (budget_natAdd (budget_drWMax e hn hlog) (budget_const 1)))
      (budget_natAdd (budget_drM e hn hlog) (budget_const 2)))
    (budget_const 2)

theorem budget_drBaseOff {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (e : ℕ) (pN pCat : Polynomial ℕ) {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hlog : ∃ C, ∀ x, Nat.log2 (n x) ≤ C * (Bs x + 1)) :
    ComputableInSpace (fun x => drBaseOff e pN pCat (n x)) encIn encNat Bs :=
  budget_natSub (budget_polyEval pCat hn)
    (budget_natMul (budget_polyEval pN hn) (budget_drL e hn hlog))

end DerandSpaceCombinators

/-! ### 3. Canonical Circuit Certificate Predicate and Equivalence -/

section CanonCert

/-- Polynomial-time predicate verifying that a `drM e n`-bit string `C` decodes to a valid De
Morgan circuit of size `≤ drSSTV e n` on `drNSTV e n` inputs computing truth table `T`. -/
@[expose] def derandCanonCert (e n : ℕ) (T C : List Bool) : Bool :=
  let nS := drNSTV e n
  let sS := drSSTV e n
  let cert := readCertificate nS sS C
  decide (C.length = drM e n) &&
    codeCheck signature nS cert.1 &&
    decide (cert.2 < nS + cert.1.length) &&
    ttAllMatch nS T cert.1 cert.2

theorem exists_canonCert_iff_exists_circuit (e n : ℕ) (T : List Bool) :
    (∃ C : List Bool, C.length = drM e n ∧ derandCanonCert e n T C = true) ↔
      ∃ c : Circuit signature (drNSTV e n) 1, c.size ≤ drSSTV e n ∧
        ∀ x : BitString (drNSTV e n), c.eval interpretation x 0 = ttBoolFun (drNSTV e n) T x := by
  set nS := drNSTV e n
  set sS := drSSTV e n
  constructor
  · rintro ⟨C, -, hC⟩
    simp only [derandCanonCert, Bool.and_eq_true, decide_eq_true_eq] at hC
    obtain ⟨⟨⟨-, hchk⟩, ho⟩, hmatch⟩ := hC
    set cert := readCertificate nS sS C
    have hlenG : cert.1.length ≤ sS := length_readCertificate_le nS sS C
    obtain ⟨c, hcs, hcev⟩ := exists_circuit_of_codeCheck hchk ho
    refine ⟨c, hcs.le.trans hlenG, fun x => ?_⟩
    rw [← hcev x]
    exact (ttAllMatch_iff T cert.1 cert.2).mp hmatch x
  · rintro ⟨c, hcSize, hcEval⟩
    have hsome : (Circuit.ofCode (σ := signature) nS 1 c.code).isSome := by
      rw [Circuit.ofCode_code]; rfl
    obtain ⟨hcode, -, houts⟩ := Circuit.isSome_ofCode_iff.mp hsome
    have hlenG : c.code.1.length ≤ sS := by rwa [Circuit.length_code_fst]
    have ho : (c.outputs 0).toNat < nS + c.code.1.length := by
      have hmem : (c.outputs 0).toNat ∈ c.code.2 := by
        simp [Circuit.code]
      exact houts _ hmem
    have hgates : ∀ g ∈ c.code.1, ∀ i ∈ g.2, i ≤ nS + sS := by
      intro g hg i hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      have := (hcode.getElem j hj).2 i hi
      omega
    let C := certificate nS sS c.code.1 (c.outputs 0).toNat
    have hCL : C.length = drM e n := length_certificate hlenG (by omega) hgates
    have hread : readCertificate nS sS C = (c.code.1, (c.outputs 0).toNat) := by
      have h := readCertificate_certificate_append (n := nS) (s := sS)
        (output := (c.outputs 0).toNat) hcode hlenG (by omega) []
      simpa [C] using h
    refine ⟨C, hCL, ?_⟩
    simp only [derandCanonCert, Bool.and_eq_true, decide_eq_true_eq]
    rw [hread]
    exact ⟨⟨⟨hCL, codeCheck_eq_true_iff.mpr hcode⟩, ho⟩, (ttAllMatch_code_iff c T).mpr hcEval⟩

theorem derandCanonCert_eval_eq_getD {e n : ℕ} {T C : List Bool}
    (hC : derandCanonCert e n T C = true) {k : ℕ} (hk : k < drLT e n) :
    let cert := readCertificate (drNSTV e n) (drSSTV e n) C
    evalOutput ((BitString.enumList (drNSTV e n)).getD k []) cert.1 cert.2 = T.getD k false := by
  simp only [derandCanonCert, Bool.and_eq_true, decide_eq_true_eq] at hC
  have hmatch := (ttAllMatch_iff T _ _).mp hC.2
  have hk' : k < 2 ^ drNSTV e n := hk
  let x : BitString (drNSTV e n) := (BitString.equivFin (drNSTV e n)).symm ⟨k, hk'⟩
  have hget : (BitString.enumList (drNSTV e n)).getD k [] = List.ofFn x := by
    rw [BitString.enumList_eq_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hk', x]
  dsimp only
  rw [hget, hmatch x]
  simp [ttBoolFun_eq, x]

/-- Reconstructing `zeroBlockWeight B j W` from a Case-A compressed `(T, W)` block
`cblk = [true] ++ encFixed hLen j ++ T ++ W.take (j * B) ++ W.drop ((j + 1) * B)`. -/
@[expose] def drCaseAZeroWeight (hLen LT B : ℕ) (cblk : List Bool) : List Bool :=
  let j := decFixed ((cblk.drop 1).take hLen)
  let Wcomp := cblk.drop (1 + hLen + LT)
  Wcomp.take (j * B) ++ List.replicate B false ++ Wcomp.drop (j * B)

theorem drCaseA_extract {hLen LT B j : ℕ} {T W : List Bool}
    (hj : j < 2 ^ hLen) (hT : T.length = LT) (hW : (j + 1) * B ≤ W.length) :
    let cblk := (true :: encFixed hLen j) ++ T ++ W.take (j * B) ++ W.drop ((j + 1) * B)
    decFixed ((cblk.drop 1).take hLen) = j ∧
    (cblk.drop (1 + hLen)).take LT = T ∧
    drCaseAZeroWeight hLen LT B cblk = zeroBlockWeight B j W := by
  intro cblk
  have hcblk : cblk =
      true :: (encFixed hLen j ++ (T ++ (W.take (j * B) ++ W.drop ((j + 1) * B)))) := by
    simp [cblk, List.append_assoc]
  have hdrop1 : cblk.drop 1 =
      encFixed hLen j ++ (T ++ (W.take (j * B) ++ W.drop ((j + 1) * B))) := by
    rw [hcblk, List.drop_succ_cons, List.drop_zero]
  have hj_eq : decFixed ((cblk.drop 1).take hLen) = j := by
    rw [hdrop1, List.take_append_of_le_length (by rw [length_encFixed]),
      List.take_of_length_le (by rw [length_encFixed]), decFixed_encFixed hj]
  have hdrop1h : cblk.drop (1 + hLen) = T ++ (W.take (j * B) ++ W.drop ((j + 1) * B)) := by
    rw [← List.drop_drop, hdrop1, List.drop_append,
      List.drop_of_length_le (by rw [length_encFixed]), List.nil_append,
      length_encFixed, Nat.sub_self, List.drop_zero]
  have hT_eq : (cblk.drop (1 + hLen)).take LT = T := by
    rw [hdrop1h, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdropW : cblk.drop (1 + hLen + LT) = W.take (j * B) ++ W.drop ((j + 1) * B) := by
    rw [← List.drop_drop, hdrop1h, List.drop_append,
      List.drop_of_length_le (by omega), List.nil_append, hT, Nat.sub_self, List.drop_zero]
  have htlen : (W.take (j * B)).length = j * B := by
    rw [List.length_take]; exact Nat.min_eq_left (by nlinarith)
  refine ⟨hj_eq, hT_eq, ?_⟩
  unfold drCaseAZeroWeight; rw [zeroBlockWeight_eq]
  dsimp only
  rw [hj_eq, hdropW, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append, htlen, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (by omega), List.nil_append]

end CanonCert

/-! ### 4. Combined `NP` Oracle `derandOracle` and Membership Proofs -/

section DerandOracle

/-- Specification bundle for the unified two-round catalytic derandomization oracle. -/
structure DerandOracleSpec where
  /-- Hardness scaling constant `e` (`τ(n) = 10 + e * (log2 n + 1)`). -/
  e : ℕ
  /-- Merlin witness length polynomial (`0` for `BPP` and `ZPP^{NP[1]}`). -/
  q : Polynomial ℕ
  /-- Arthur randomness length polynomial. -/
  p : Polynomial ℕ
  /-- Witness length polynomial for the nice-input `NP` predicates `VYes` and `VNo`. -/
  pNice : Polynomial ℕ
  /-- Nice-Yes `NP` verifier (`fun _ => false` for `MA` / `BPP`). -/
  VYes : List Bool × List Bool → Bool
  /-- Nice-No `NP` verifier (`fun _ => false` for `MA` / `BPP`). -/
  VNo : List Bool × List Bool → Bool
  /-- Arthur's polynomial-time verifier on `(x, y ++ r)`. -/
  W : List Bool × List Bool → Bool
  /-- Polynomial-time certificate for `VYes`. -/
  hVYes : ComputableInPolyTime VYes (encPair encBits encBits) encBool
  /-- Polynomial-time certificate for `VNo`. -/
  hVNo : ComputableInPolyTime VNo (encPair encBits encBits) encBool
  /-- Polynomial-time certificate for `W`. -/
  hW : ComputableInPolyTime W (encPair encBits encBits) encBool

/-- Query metadata `(tag, arg1, arg2)` matching `sliceQueryList`'s binary `encPair` framing. -/
abbrev DerandMeta := ℕ × ℕ × ℕ

/-- Decoded query `((x, (tag, arg1, arg2)), slice)` produced by `sliceQueryList`. -/
abbrev DerandQuery := (List Bool × DerandMeta) × List Bool

/-- Encoding of `DerandMeta`. -/
@[expose] def encDerandMeta : DerandMeta ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

theorem encDerandMeta_apply (x : DerandMeta) :
    encDerandMeta x = encPair encNat (encPair encNat encNat) x := rfl

/-- Encoding of `DerandQuery` matching `sliceQueryList` verbatim. -/
@[expose] def encDerandQuery : DerandQuery ↪ List Bool :=
  encPair (encPair encBits encDerandMeta) encBits

theorem encDerandQuery_apply (x : DerandQuery) :
    encDerandQuery x = encPair (encPair encBits encDerandMeta) encBits x := rfl

/-- Decoder for `encDerandQuery`. -/
@[expose] def decDerandQuery : Decoder encDerandQuery :=
  .pair (.pair .bits (.pair .nat (.pair .nat .nat))) .bits

/-- Polynomial-time verifier for all 9 query tags (`0 .. 8`) of `derandOracle S`. -/
@[expose] def derandVerifier (S : DerandOracleSpec) (pIn : DerandQuery × List Bool) : Bool :=
  let x := pIn.1.1.1
  let tag := pIn.1.1.2.1
  let a := pIn.1.1.2.2.1
  let b := pIn.1.1.2.2.2
  let sl := pIn.1.2
  let w := pIn.2
  let n := x.length
  let e := S.e
  let nS := drNSTV e n
  let sS := drSSTV e n
  let LT := drLT e n
  let m := drM e n
  let hLen := drHLen e n
  let B := drBW e n
  if tag = 0 then
    S.VYes (x, w.take (S.pNice.eval n))
  else if tag = 1 then
    S.VNo (x, w.take (S.pNice.eval n))
  else if tag = 2 then
    let C := w.take m
    derandCanonCert e n (sl.take LT) C && decide (weightSum m B (sl.drop LT) C ≤ a)
  else if tag = 3 then
    let C := w.take m
    derandCanonCert e n (sl.take LT) C && C.getD b false &&
      decide (weightSum m B (sl.drop LT) C = a)
  else if tag = 4 then
    let C := w.take m
    derandCanonCert e n (sl.take LT) C && !(C.getD b false) &&
      decide (weightSum m B (sl.drop LT) C = a)
  else if tag = 5 then
    let C := w.take m
    let j := decFixed ((sl.drop 1).take hLen)
    let T := (sl.drop (1 + hLen)).take LT
    let W0 := drCaseAZeroWeight hLen LT B sl
    derandCanonCert e n T C && C.getD j false && decide (weightSum m B W0 C ≤ a)
  else if tag = 6 then
    let C := w.take m
    let j := decFixed ((sl.drop 1).take hLen)
    let T := (sl.drop (1 + hLen)).take LT
    let W0 := drCaseAZeroWeight hLen LT B sl
    derandCanonCert e n T C && !(C.getD j false) && decide (weightSum m B W0 C ≤ a)
  else if tag = 7 then
    let C := (sl.drop 1).take m
    let cert := readCertificate nS sS C
    evalOutput ((BitString.enumList nS).getD a []) cert.1 cert.2
  else if tag = 8 then
    let y := w.take (S.q.eval n)
    seedDecider (fun (u : (List Bool × List Bool) × List Bool) => S.W (u.1.1, u.1.2 ++ u.2))
      (fun _ => nwGenSTV 81 (drB e n) sl (drSeed e n) (drTau e n - 1) (S.p.eval n))
      (fun _ => drSeed e n) (x, y)
  else false

private theorem polyTime_polyBound_unary {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encNat)
    (hpb : PolyBounded (fun a => (encIn a).length) f) :
    ComputableInPolyTime f encIn encUnary := by
  obtain ⟨C, d, hC⟩ := hpb.exists_le
  refine ComputableInPolyTime.binary_to_unary_bounded hf
    (bound := fun a => C * ((encIn a).length + 1) ^ d) ?_ hC
  have hlen := ComputableInPolyTime.encoding_length encIn
  have hpow : ∀ k : ℕ, ComputableInPolyTime (fun a => ((encIn a).length + 1) ^ k)
      encIn encUnary := fun k => by
    induction k with
    | zero => simpa using (ComputableInPolyTime.const 1 : ComputableInPolyTime _ encIn encUnary)
    | succ r ih =>
      simpa [pow_succ, Function.comp_def] using ComputableInPolyTime.unary_mul.comp
        (ComputableInPolyTime.prod ih
          (ComputableInPolyTime.unary_add.comp (hlen.prod (ComputableInPolyTime.const 1))))
  exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const C).prod (hpow d))

private theorem natSize_eq_log_two_add_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.size n = Nat.log 2 n + 1 := by
  have h0 : n ≠ 0 := by omega
  have hle1 : Nat.size n ≤ Nat.log 2 n + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) n)
  have hle2 : Nat.log 2 n < Nat.size n := by
    by_contra hge
    have hlt := Nat.lt_size_self n
    have hpow := Nat.pow_le_pow_right two_pos (show Nat.size n ≤ Nat.log 2 n by omega)
    have hlog := Nat.pow_log_le_self 2 h0
    omega
  omega

section PolyDerandVerifier

attribute [local irreducible] ComputableInPolyTime drSeedCoeff

private abbrev encDerandIn : (DerandQuery × List Bool) ↪ List Bool :=
  encPair encDerandQuery encBits

private theorem drPoly_N :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.1.1.length)
      encDerandIn encUnary :=
  ComputableInPolyTime.length_bits.comp (by fun_prop)

private theorem drPoly_N_le (p : DerandQuery × List Bool) :
    p.1.1.1.length ≤ (encDerandIn p).length := by
  simp only [encDerandIn, encDerandQuery, encDerandMeta, length_encPair, encBits_apply]
  omega

private theorem drPoly_pbScale (e K : ℕ) :
    PolyBounded (fun p : DerandQuery × List Bool => (encDerandIn p).length)
      (fun p => 2 ^ (K * drTau e p.1.1.1.length)) :=
  (polyBounded_two_pow_mul_drTau K e).comp (PolyBounded.self.mono drPoly_N_le)

private theorem drPoly_tau (e : ℕ) :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => drTau e p.1.1.1.length)
      encDerandIn encUnary := by
  have hlog : ComputableInPolyTime (fun p : DerandQuery × List Bool => Nat.log2 p.1.1.1.length)
      encDerandIn encUnary :=
    (ComputableInPolyTime.binary_log_two.comp
      (ComputableInPolyTime.unary_to_binary.comp drPoly_N)).of_enc_eq fun p =>
        congrArg encUnary (Nat.log2_eq_log_two (n := p.1.1.1.length))
  unfold drTau
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.const 10).prod
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const e).prod
          (ComputableInPolyTime.unary_add.comp (hlog.prod (ComputableInPolyTime.const 1))))))

private theorem drPoly_B (e : ℕ) :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => drB e p.1.1.1.length)
      encDerandIn encUnary :=
  ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 200).prod (drPoly_tau e))

private theorem drPoly_nS (e : ℕ) :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => drNSTV e p.1.1.1.length)
      encDerandIn encUnary :=
  ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 81).prod (drPoly_B e))

private theorem drPoly_LT_pb (e : ℕ) :
    PolyBounded (fun p : DerandQuery × List Bool => (encDerandIn p).length)
      (fun p => drLT e p.1.1.1.length) :=
  (drPoly_pbScale e 16200).mono fun p => by
    unfold drLT drNSTV drB
    rw [show 81 * (200 * drTau e p.1.1.1.length) = 16200 * drTau e p.1.1.1.length by ring]

private theorem drPoly_sS (e : ℕ) :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => drSSTV e p.1.1.1.length)
      encDerandIn encUnary := by
  have hpb : PolyBounded (fun p : DerandQuery × List Bool => (encDerandIn p).length)
      (fun p => drSSTV e p.1.1.1.length) :=
    (drPoly_pbScale e 8000).mono fun p => by
      unfold drSSTV drB
      rw [show 40 * (200 * drTau e p.1.1.1.length) = 8000 * drTau e p.1.1.1.length by ring]
  exact polyTime_polyBound_unary
    (ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 40).prod (drPoly_B e))))
    hpb

private theorem drPoly_LT (e : ℕ) :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => drLT e p.1.1.1.length)
      encDerandIn encUnary :=
  polyTime_polyBound_unary (ComputableInPolyTime.binary_two_pow.comp (drPoly_nS e)) (drPoly_LT_pb e)

private theorem drPoly_m (e : ℕ) :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => drM e p.1.1.1.length)
      encDerandIn encUnary := by
  unfold drM certLength
  have hnS := drPoly_nS e
  have hsS := drPoly_sS e
  have hns := ComputableInPolyTime.unary_add.comp (hnS.prod hsS)
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_add.comp (hsS.prod hns)).prod
      (ComputableInPolyTime.unary_mul.comp
        (hsS.prod (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.const 3).prod
            (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hns)))))))

private theorem drPoly_hLen (e : ℕ) :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => drHLen e p.1.1.1.length)
      encDerandIn encUnary := by
  unfold drHLen
  have hlogM : ComputableInPolyTime
      (fun p : DerandQuery × List Bool => Nat.log 2 (drM e p.1.1.1.length))
      encDerandIn encUnary :=
    ComputableInPolyTime.binary_log_two.comp
      (ComputableInPolyTime.unary_to_binary.comp (drPoly_m e))
  have hsz : ComputableInPolyTime
      (fun p : DerandQuery × List Bool => Nat.size (drM e p.1.1.1.length))
      encDerandIn encUnary :=
    (ComputableInPolyTime.unary_add.comp (hlogM.prod (ComputableInPolyTime.const 1))).of_enc_eq
      fun p => congrArg encUnary (natSize_eq_log_two_add_one (drM_pos e p.1.1.1.length))
  exact ComputableInPolyTime.unary_add.comp (hsz.prod (ComputableInPolyTime.const 2))

private theorem drPoly_BW (e : ℕ) :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => drBW e p.1.1.1.length)
      encDerandIn encUnary :=
  ComputableInPolyTime.unary_add.comp ((drPoly_hLen e).prod (ComputableInPolyTime.const 2))

private theorem drPoly_C (e : ℕ) :
    ComputableInPolyTime
      (fun p : DerandQuery × List Bool => p.2.take (drM e p.1.1.1.length))
      encDerandIn encBits :=
  ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (drPoly_m e)

private theorem drPoly_canon (e : ℕ) {T : DerandQuery × List Bool → List Bool}
    (hT : ComputableInPolyTime T encDerandIn encBits) :
    ComputableInPolyTime
      (fun p => derandCanonCert e p.1.1.1.length (T p) (p.2.take (drM e p.1.1.1.length)))
      encDerandIn encBool := by
  have hnS := drPoly_nS e
  have hsS := drPoly_sS e
  have hm := drPoly_m e
  have hC := drPoly_C e
  have hcert := computableInPolyTime_readCertificate hnS hsS hC
  have hgates : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        (readCertificate (drNSTV e p.1.1.1.length) (drSSTV e p.1.1.1.length)
          (p.2.take (drM e p.1.1.1.length))).1)
      encDerandIn (encList encGate) := hcert.fst'
  have ho : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        (readCertificate (drNSTV e p.1.1.1.length) (drSSTV e p.1.1.1.length)
          (p.2.take (drM e p.1.1.1.length))).2)
      encDerandIn encNat := hcert.snd'
  have hchk := computableInPolyTime_codeCheck hnS hgates
  have hlenC : ComputableInPolyTime
      (fun p : DerandQuery × List Bool => (p.2.take (drM e p.1.1.1.length)).length)
      encDerandIn encUnary := ComputableInPolyTime.length_bits.comp hC
  have hclEq : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        decide ((p.2.take (drM e p.1.1.1.length)).length = drM e p.1.1.1.length))
      encDerandIn encBool := ComputableInPolyTime.decide_eq' hlenC hm
  have hlenG : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        (readCertificate (drNSTV e p.1.1.1.length) (drSSTV e p.1.1.1.length)
          (p.2.take (drM e p.1.1.1.length))).1.length)
      encDerandIn encUnary := (ComputableInPolyTime.length_list encGate).comp hgates
  have holt : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        decide ((readCertificate (drNSTV e p.1.1.1.length) (drSSTV e p.1.1.1.length)
          (p.2.take (drM e p.1.1.1.length))).2 <
          drNSTV e p.1.1.1.length +
            (readCertificate (drNSTV e p.1.1.1.length) (drSSTV e p.1.1.1.length)
              (p.2.take (drM e p.1.1.1.length))).1.length))
      encDerandIn encBool :=
    ComputableInPolyTime.binary_lt' ho
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp (hnS.prod hlenG)))
  have hall := computableInPolyTime_ttAllMatch hnS hT hgates ho (drPoly_LT_pb e)
  have hcomb := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hclEq.prod hchk)).prod holt)).prod hall)
  exact hcomb.of_enc_eq fun p => by simp only [derandCanonCert, Function.comp_def]

private theorem drPoly_boolAnd {f g : DerandQuery × List Bool → Bool}
    (hf : ComputableInPolyTime f encDerandIn encBool)
    (hg : ComputableInPolyTime g encDerandIn encBool) :
    ComputableInPolyTime (fun p => f p && g p) encDerandIn encBool :=
  ComputableInPolyTime.bool_and.comp (hf.prod hg)

private theorem drPoly_boolNot {f : DerandQuery × List Bool → Bool}
    (hf : ComputableInPolyTime f encDerandIn encBool) :
    ComputableInPolyTime (fun p => !f p) encDerandIn encBool :=
  ComputableInPolyTime.bool_not.comp hf

private theorem drPoly_branch56 (e : ℕ) :
    ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        derandCanonCert e p.1.1.1.length
          ((p.1.2.drop (1 + drHLen e p.1.1.1.length)).take (drLT e p.1.1.1.length))
          (p.2.take (drM e p.1.1.1.length)) &&
        (p.2.take (drM e p.1.1.1.length)).getD
          (decFixed ((p.1.2.drop 1).take (drHLen e p.1.1.1.length))) false &&
        decide (weightSum (drM e p.1.1.1.length) (drBW e p.1.1.1.length)
          (drCaseAZeroWeight (drHLen e p.1.1.1.length) (drLT e p.1.1.1.length)
            (drBW e p.1.1.1.length) p.1.2)
          (p.2.take (drM e p.1.1.1.length)) ≤ p.1.1.2.2.1))
      encDerandIn encBool ∧
    ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        derandCanonCert e p.1.1.1.length
          ((p.1.2.drop (1 + drHLen e p.1.1.1.length)).take (drLT e p.1.1.1.length))
          (p.2.take (drM e p.1.1.1.length)) &&
        !((p.2.take (drM e p.1.1.1.length)).getD
          (decFixed ((p.1.2.drop 1).take (drHLen e p.1.1.1.length))) false) &&
        decide (weightSum (drM e p.1.1.1.length) (drBW e p.1.1.1.length)
          (drCaseAZeroWeight (drHLen e p.1.1.1.length) (drLT e p.1.1.1.length)
            (drBW e p.1.1.1.length) p.1.2)
          (p.2.take (drM e p.1.1.1.length)) ≤ p.1.1.2.2.1))
      encDerandIn encBool := by
  have hsl : ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.2)
      encDerandIn encBits := by fun_prop
  have ha : ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.1.2.2.1)
      encDerandIn encNat := by fun_prop
  have hhLen := drPoly_hLen e
  have hLT := drPoly_LT e
  have hBW := drPoly_BW e
  have hm := drPoly_m e
  have hC := drPoly_C e
  have h1h : ComputableInPolyTime
      (fun p : DerandQuery × List Bool => 1 + drHLen e p.1.1.1.length) encDerandIn encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hhLen
  have h1hL : ComputableInPolyTime
      (fun p : DerandQuery × List Bool => 1 + drHLen e p.1.1.1.length + drLT e p.1.1.1.length)
      encDerandIn encUnary :=
    ComputableInPolyTime.unary_add' h1h hLT
  have hjA_bin : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        decFixed ((p.1.2.drop 1).take (drHLen e p.1.1.1.length))) encDerandIn encNat :=
    computableInPolyTime_decFixed
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hsl (ComputableInPolyTime.const 1)) hhLen)
  have hjA_pb : PolyBounded (fun p : DerandQuery × List Bool => (encDerandIn p).length)
      (fun p => decFixed ((p.1.2.drop 1).take (drHLen e p.1.1.1.length))) :=
    ((drPoly_LT_pb e).mul (PolyBounded.const 32)).mono fun p => by
      have h1 := decFixed_lt ((p.1.2.drop 1).take (drHLen e p.1.1.1.length))
      have h2 := List.length_take_le (drHLen e p.1.1.1.length) (p.1.2.drop 1)
      have h3 : 2 ^ ((p.1.2.drop 1).take (drHLen e p.1.1.1.length)).length ≤
          2 ^ drBW e p.1.1.1.length := Nat.pow_le_pow_right two_pos (by unfold drBW; omega)
      have h4 := two_pow_drBW_le e p.1.1.1.length
      have h5 := drTwoMulM_lt_LT e p.1.1.1.length
      nlinarith
  have hjA_un : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        decFixed ((p.1.2.drop 1).take (drHLen e p.1.1.1.length))) encDerandIn encUnary :=
    polyTime_polyBound_unary hjA_bin hjA_pb
  have hTA : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        (p.1.2.drop (1 + drHLen e p.1.1.1.length)).take (drLT e p.1.1.1.length))
      encDerandIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hsl h1h) hLT
  have hWA : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        drCaseAZeroWeight (drHLen e p.1.1.1.length) (drLT e p.1.1.1.length)
          (drBW e p.1.1.1.length) p.1.2)
      encDerandIn encBits := by
    have hWc := ComputableInPolyTime.bitsDropWithInput hsl h1hL
    have hjB := ComputableInPolyTime.unary_mul' hjA_un hBW
    have hZ : ComputableInPolyTime
        (fun p : DerandQuery × List Bool => List.replicate (drBW e p.1.1.1.length) false)
        encDerandIn encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp hBW
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsTakeWithInput hWc hjB) hZ)
      (ComputableInPolyTime.bitsDropWithInput hWc hjB)
  have hCanA := drPoly_canon e hTA
  have hWSA := computableInPolyTime_weightSum hm hBW hWA hC
  have hCbitA := ComputableInPolyTime.bitsGetDWithInput hC hjA_un false
  have hWSALe := ComputableInPolyTime.binary_le' hWSA ha
  exact ⟨drPoly_boolAnd (drPoly_boolAnd hCanA hCbitA) hWSALe,
    drPoly_boolAnd (drPoly_boolAnd hCanA (drPoly_boolNot hCbitA)) hWSALe⟩

private theorem drPoly_branch7 (e : ℕ) :
    ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        let C := (p.1.2.drop 1).take (drM e p.1.1.1.length)
        let cert := readCertificate (drNSTV e p.1.1.1.length) (drSSTV e p.1.1.1.length) C
        evalOutput ((BitString.enumList (drNSTV e p.1.1.1.length)).getD p.1.1.2.2.1 [])
          cert.1 cert.2)
      encDerandIn encBool := by
  have hsl : ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.2)
      encDerandIn encBits := by fun_prop
  have ha : ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.1.2.2.1)
      encDerandIn encNat := by fun_prop
  have hnS := drPoly_nS e
  have hsS := drPoly_sS e
  have hm := drPoly_m e
  have hCB := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hsl (ComputableInPolyTime.const 1)) hm
  have hcertB := computableInPolyTime_readCertificate hnS hsS hCB
  have hE := ComputableInPolyTime.bitsEnumList_of_polyBounded hnS (drPoly_LT_pb e)
  have hELen := (ComputableInPolyTime.length_list encBits).comp hE
  have hInRng :=
    ComputableInPolyTime.binary_lt' ha (ComputableInPolyTime.unary_to_binary.comp hELen)
  have haClamp : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        if p.1.1.2.2.1 < (BitString.enumList (drNSTV e p.1.1.1.length)).length
        then p.1.1.2.2.1 else (BitString.enumList (drNSTV e p.1.1.1.length)).length)
      encDerandIn encUnary := by
    have haBin := ComputableInPolyTime.ite_decide hInRng ha
      (ComputableInPolyTime.unary_to_binary.comp hELen)
    refine polyTime_polyBound_unary haBin ((drPoly_LT_pb e).mono fun p => ?_)
    rw [BitString.length_enumList]; split_ifs with h <;> unfold drLT <;> omega
  have hinp : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        (BitString.enumList (drNSTV e p.1.1.1.length)).getD p.1.1.2.2.1 [])
      encDerandIn encBits :=
    (ComputableInPolyTime.listGetDWithInput hE haClamp []).of_enc_eq fun p => by
      split_ifs with h
      · rfl
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none le_rfl]
  exact computableInPolyTime_evalOutput hinp hcertB.fst' hcertB.snd'

private theorem seedDecider_congr_type {α β : Type}
    {V₁ : α × List Bool → Bool} {V₂ : β × List Bool → Bool}
    {G₁ : α → List Bool → List Bool} {G₂ : β → List Bool → List Bool}
    {s₁ : α → ℕ} {s₂ : β → ℕ} (a : α) (b : β)
    (hs : s₁ a = s₂ b) (hG : ∀ z, G₁ a z = G₂ b z)
    (hV : ∀ r, V₁ (a, r) = V₂ (b, r)) :
    seedDecider V₁ G₁ s₁ a = seedDecider V₂ G₂ s₂ b := by
  unfold seedDecider
  rw [hs]
  congr 1
  exact List.map_congr_left fun z _ => by rw [hG z, hV]

private theorem drPoly_x :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.1.1) encDerandIn encBits :=
  (ComputableInPolyTime.fst encBits encDerandMeta).comp
    ((ComputableInPolyTime.fst (encPair encBits encDerandMeta) encBits).comp
      (ComputableInPolyTime.fst encDerandQuery encBits))

private theorem drPoly_sl :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.2) encDerandIn encBits :=
  (ComputableInPolyTime.snd (encPair encBits encDerandMeta) encBits).comp
    (ComputableInPolyTime.fst encDerandQuery encBits)

private theorem drPoly_w :
    ComputableInPolyTime (fun p : DerandQuery × List Bool => p.2) encDerandIn encBits :=
  ComputableInPolyTime.snd encDerandQuery encBits

private theorem drPoly_branch8_Vwrap (S : DerandOracleSpec) :
    ComputableInPolyTime
      (fun v : (DerandQuery × List Bool) × List Bool =>
        S.W (v.1.1.1.1, v.1.2.take (S.q.eval v.1.1.1.1.length) ++ v.2))
      (encPair encDerandIn encBits) encBool := by
  have hqP : ComputableInPolyTime (fun p : DerandQuery × List Bool => S.q.eval p.1.1.1.length)
      encDerandIn encUnary := (ComputableInPolyTime.unary_eval S.q).comp drPoly_N
  have h1 : ComputableInPolyTime
      (fun v : (DerandQuery × List Bool) × List Bool => v.1.1.1.1)
      (encPair encDerandIn encBits) encBits :=
    drPoly_x.comp (ComputableInPolyTime.fst encDerandIn encBits)
  have hy : ComputableInPolyTime
      (fun v : (DerandQuery × List Bool) × List Bool => v.1.2.take (S.q.eval v.1.1.1.1.length))
      (encPair encDerandIn encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (drPoly_w.comp (ComputableInPolyTime.fst encDerandIn encBits))
      (hqP.comp (ComputableInPolyTime.fst encDerandIn encBits))
  have happ : ComputableInPolyTime
      (fun v : (DerandQuery × List Bool) × List Bool =>
        v.1.2.take (S.q.eval v.1.1.1.1.length) ++ v.2)
      (encPair encDerandIn encBits) encBits :=
    ComputableInPolyTime.bitsAppend hy (ComputableInPolyTime.snd encDerandIn encBits)
  exact S.hW.comp (h1.prod happ)

private theorem drPoly_branch8_gen (S : DerandOracleSpec) (K : ℕ) :
    ComputableInPolyTime
      (fun v : (DerandQuery × List Bool) × List Bool =>
        nwGenSTV 81 (drB S.e v.1.1.1.1.length) v.1.1.2 (K * drTau S.e v.1.1.1.1.length)
          (drTau S.e v.1.1.1.1.length - 1) (S.p.eval v.1.1.1.1.length) v.2)
      (encPair encDerandIn encBits) encBits := by
  have htau := drPoly_tau S.e
  have hB_stv := drPoly_B S.e
  have hpP : ComputableInPolyTime (fun p : DerandQuery × List Bool => S.p.eval p.1.1.1.length)
      encDerandIn encUnary :=
    ((ComputableInPolyTime.unary_eval S.p).comp drPoly_N).of_enc_eq fun _ => rfl
  have hseed : ComputableInPolyTime
      (fun p : DerandQuery × List Bool => K * drTau S.e p.1.1.1.length) encDerandIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const K) htau
  have hov : ComputableInPolyTime
      (fun p : DerandQuery × List Bool => drTau S.e p.1.1.1.length - 1) encDerandIn encUnary :=
    (ComputableInPolyTime.unary_sub.comp (htau.prod (ComputableInPolyTime.const 1))).of_enc_eq
      fun _ => rfl
  have h81b_pb : PolyBounded (fun p : DerandQuery × List Bool => (encDerandIn p).length)
      (fun p => 2 ^ (81 * drB S.e p.1.1.1.length)) :=
    (drPoly_pbScale S.e 16200).mono fun p => by
      unfold drB; rw [show 81 * (200 * drTau S.e p.1.1.1.length) =
        16200 * drTau S.e p.1.1.1.length by ring]
  have h4b_pb : PolyBounded (fun p : DerandQuery × List Bool => (encDerandIn p).length)
      (fun p => 2 ^ (4 * drB S.e p.1.1.1.length)) :=
    (drPoly_pbScale S.e 800).mono fun p => by
      unfold drB; rw [show 4 * (200 * drTau S.e p.1.1.1.length) =
        800 * drTau S.e p.1.1.1.length by ring]
  exact computableInPolyTime_nwGenSTV 81
    (b := fun p : DerandQuery × List Bool => drB S.e p.1.1.1.length)
    (T := fun p : DerandQuery × List Bool => p.1.2)
    (seed := fun p : DerandQuery × List Bool => K * drTau S.e p.1.1.1.length)
    (overlap := fun p : DerandQuery × List Bool => drTau S.e p.1.1.1.length - 1)
    (out := fun p : DerandQuery × List Bool => S.p.eval p.1.1.1.length)
    hB_stv drPoly_sl hseed hov hpP (drPoly_pbScale S.e K) h81b_pb h4b_pb

private theorem drPoly_branch8_aux (S : DerandOracleSpec) (K : ℕ) :
    ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        let n := p.1.1.1.length
        let y := p.2.take (S.q.eval n)
        seedDecider (fun (u : (List Bool × List Bool) × List Bool) => S.W (u.1.1, u.1.2 ++ u.2))
          (fun _ => nwGenSTV 81 (drB S.e n) p.1.2 (K * drTau S.e n) (drTau S.e n - 1) (S.p.eval n))
          (fun _ => K * drTau S.e n) (p.1.1.1, y))
      encDerandIn encBool := by
  have hseed : ComputableInPolyTime
      (fun p : DerandQuery × List Bool => K * drTau S.e p.1.1.1.length) encDerandIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const K) (drPoly_tau S.e)
  have hsd := computableInPolyTime_seedDecider
    (V := fun v : (DerandQuery × List Bool) × List Bool =>
      S.W (v.1.1.1.1, v.1.2.take (S.q.eval v.1.1.1.1.length) ++ v.2))
    (gen := fun (p : DerandQuery × List Bool) (s : List Bool) =>
      nwGenSTV 81 (drB S.e p.1.1.1.length) p.1.2 (K * drTau S.e p.1.1.1.length)
        (drTau S.e p.1.1.1.length - 1) (S.p.eval p.1.1.1.length) s)
    (seed := fun p : DerandQuery × List Bool => K * drTau S.e p.1.1.1.length)
    (drPoly_branch8_Vwrap S) (drPoly_branch8_gen S K) hseed (drPoly_pbScale S.e K)
  exact hsd.of_enc_eq fun p => congrArg encBool <|
    (seedDecider_congr_type p (p.1.1.1, p.2.take (S.q.eval p.1.1.1.length))
      rfl (fun _ => rfl) (fun _ => rfl)).symm

private theorem drPoly_branch8 (S : DerandOracleSpec) :
    ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        let n := p.1.1.1.length
        let y := p.2.take (S.q.eval n)
        seedDecider (fun (u : (List Bool × List Bool) × List Bool) => S.W (u.1.1, u.1.2 ++ u.2))
          (fun _ => nwGenSTV 81 (drB S.e n) p.1.2 (drSeed S.e n) (drTau S.e n - 1) (S.p.eval n))
          (fun _ => drSeed S.e n) (p.1.1.1, y))
      encDerandIn encBool :=
  drPoly_branch8_aux S drSeedCoeff

theorem computableInPolyTime_derandVerifier (S : DerandOracleSpec) :
    ComputableInPolyTime (derandVerifier S) (encPair encDerandQuery encBits) encBool := by
  have hx : ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.1.1)
      encDerandIn encBits := by fun_prop
  have htag : ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.1.2.1)
      encDerandIn encNat := by fun_prop
  have ha : ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.1.2.2.1)
      encDerandIn encNat := by fun_prop
  have hbA : ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.1.2.2.2)
      encDerandIn encNat := by fun_prop
  have hsl : ComputableInPolyTime (fun p : DerandQuery × List Bool => p.1.2)
      encDerandIn encBits := by fun_prop
  have hw : ComputableInPolyTime (fun p : DerandQuery × List Bool => p.2)
      encDerandIn encBits := by fun_prop
  have hpNice : ComputableInPolyTime
      (fun p : DerandQuery × List Bool => S.pNice.eval p.1.1.1.length) encDerandIn encUnary :=
    (ComputableInPolyTime.unary_eval S.pNice).comp drPoly_N
  have hb0 : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        S.VYes (p.1.1.1, p.2.take (S.pNice.eval p.1.1.1.length)))
      encDerandIn encBool :=
    S.hVYes.comp (hx.prod (ComputableInPolyTime.bitsTakeWithInput hw hpNice))
  have hb1 : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        S.VNo (p.1.1.1, p.2.take (S.pNice.eval p.1.1.1.length)))
      encDerandIn encBool :=
    S.hVNo.comp (hx.prod (ComputableInPolyTime.bitsTakeWithInput hw hpNice))
  have hLT := drPoly_LT S.e
  have hm := drPoly_m S.e
  have hCanRaw := drPoly_canon S.e (ComputableInPolyTime.bitsTakeWithInput hsl hLT)
  have hWSRaw := computableInPolyTime_weightSum hm (drPoly_BW S.e)
    (ComputableInPolyTime.bitsDropWithInput hsl hLT) (drPoly_C S.e)
  have hb2 := drPoly_boolAnd hCanRaw (ComputableInPolyTime.binary_le' hWSRaw ha)
  have hCbit : ComputableInPolyTime
      (fun p : DerandQuery × List Bool =>
        (p.2.take (drM S.e p.1.1.1.length)).getD p.1.1.2.2.2 false) encDerandIn encBool := by
    have hmB := ComputableInPolyTime.unary_to_binary.comp hm
    have hminB : ComputableInPolyTime
        (fun p : DerandQuery × List Bool => min p.1.1.2.2.2 (drM S.e p.1.1.1.length))
        encDerandIn encNat :=
      (ComputableInPolyTime.ite' (ComputableInPolyTime.binary_le' hbA hmB) hbA hmB).of_enc_eq
        fun p => by
          by_cases h : p.1.1.2.2.2 ≤ drM S.e p.1.1.1.length
          · simp [h]
          · simp [h, Nat.min_eq_right (Nat.le_of_not_ge h)]
    have hminU : ComputableInPolyTime
        (fun p : DerandQuery × List Bool => min p.1.1.2.2.2 (drM S.e p.1.1.1.length))
        encDerandIn encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded hminB hm fun _ => Nat.min_le_right _ _
    exact (ComputableInPolyTime.bitsGetDWithInput (drPoly_C S.e) hminU false).of_enc_eq fun p => by
      congr 1
      have htk_le := List.length_take_le (drM S.e p.1.1.1.length) p.2
      by_cases h : p.1.1.2.2.2 < (p.2.take (drM S.e p.1.1.1.length)).length
      · rw [Nat.min_eq_left (by omega)]
      · have hge1 : (p.2.take (drM S.e p.1.1.1.length)).length ≤ p.1.1.2.2.2 := by omega
        have hge2 : (p.2.take (drM S.e p.1.1.1.length)).length ≤
            min p.1.1.2.2.2 (drM S.e p.1.1.1.length) := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  have hWSEq := ComputableInPolyTime.decide_eq' hWSRaw ha
  have hb3 := drPoly_boolAnd (drPoly_boolAnd hCanRaw hCbit) hWSEq
  have hb4 := drPoly_boolAnd (drPoly_boolAnd hCanRaw (drPoly_boolNot hCbit)) hWSEq
  obtain ⟨hb5, hb6⟩ := drPoly_branch56 S.e
  have hb7 := drPoly_branch7 S.e
  have hb8 := drPoly_branch8 S
  have hEq (k : ℕ) : ComputableInPolyTime
      (fun p : DerandQuery × List Bool => decide (p.1.1.2.1 = k)) encDerandIn encBool :=
    ComputableInPolyTime.decide_eq' htag (ComputableInPolyTime.const k)
  have hcomb := ComputableInPolyTime.ite_decide (hEq 0) hb0
    (ComputableInPolyTime.ite_decide (hEq 1) hb1
      (ComputableInPolyTime.ite_decide (hEq 2) hb2
        (ComputableInPolyTime.ite_decide (hEq 3) hb3
          (ComputableInPolyTime.ite_decide (hEq 4) hb4
            (ComputableInPolyTime.ite_decide (hEq 5) hb5
              (ComputableInPolyTime.ite_decide (hEq 6) hb6
                (ComputableInPolyTime.ite_decide (hEq 7) hb7
                  (ComputableInPolyTime.ite_decide (hEq 8) hb8
                    (ComputableInPolyTime.const false)))))))))
  exact hcomb.of_enc_eq fun _ => rfl

end PolyDerandVerifier

/-- Polynomial witness length dominating `pNice`, `drM`, and `q` on all query lengths. -/
noncomputable def derandWitPoly (S : DerandOracleSpec) : Polynomial ℕ :=
  let pL := Classical.choose (exists_drPMaxL S.e)
  pL + S.pNice + S.q + Polynomial.C 1

theorem drM_le_derandWitPoly (S : DerandOracleSpec) (n : ℕ) :
    drM S.e n ≤ (derandWitPoly S).eval n := by
  have hpL := Classical.choose_spec (exists_drPMaxL S.e) n
  have h1 : drM S.e n ≤ drL S.e n := by
    have := drTwoMulM_lt_LT S.e n; unfold drL; omega
  unfold derandWitPoly
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  omega

/-- Combined `NP` oracle language `derandOracle S ⊆ List Bool` answering all 9 query tags. -/
@[expose] def derandOracle (S : DerandOracleSpec) : Set (List Bool) :=
  encDerandQuery '' { u : DerandQuery |
    ∃ w : List Bool, w.length = (derandWitPoly S).eval (encDerandQuery u).length ∧
      derandVerifier S (u, w) = true }

theorem derandOracle_mem_NP (S : DerandOracleSpec) : derandOracle S ∈ NP encBits :=
  mem_NP_image decDerandQuery
    ⟨derandWitPoly S, derandVerifier S, computableInPolyTime_derandVerifier S, fun _ => Iff.rfl⟩

private theorem poly_mono_eval (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private theorem len_x_le_encDerandQuery (u : DerandQuery) :
    u.1.1.length ≤ (encDerandQuery u).length := by
  simp only [encDerandQuery, encDerandMeta, length_encPair, encBits_apply]
  omega

private theorem mem_derandOracle_iff_wit (S : DerandOracleSpec) (u : DerandQuery)
    {Lwit : ℕ} (hLwit : Lwit ≤ (derandWitPoly S).eval (encDerandQuery u).length)
    (P : List Bool → Prop)
    (hV : ∀ w : List Bool, derandVerifier S (u, w) = true ↔ P (w.take Lwit)) :
    encDerandQuery u ∈ derandOracle S ↔ ∃ y : List Bool, y.length = Lwit ∧ P y := by
  constructor
  · rintro ⟨u', ⟨w, hw, hVer⟩, heq⟩
    have hu : u' = u := encDerandQuery.injective heq
    subst hu
    exact ⟨w.take Lwit, by rw [List.length_take]; exact Nat.min_eq_left (hw ▸ hLwit),
      (hV w).mp hVer⟩
  · rintro ⟨y, hy, hPy⟩
    let pad := List.replicate ((derandWitPoly S).eval (encDerandQuery u).length - Lwit) false
    refine ⟨u, ⟨y ++ pad, by rw [List.length_append, List.length_replicate, hy]; omega, ?_⟩, rfl⟩
    rw [hV, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact hPy

theorem mem_derandOracle_qYes (S : DerandOracleSpec) (x sl : List Bool) :
    encDerandQuery ((x, (0, 0, 0)), sl) ∈ derandOracle S ↔
      ∃ w : List Bool, w.length = S.pNice.eval x.length ∧ S.VYes (x, w) = true := by
  refine mem_derandOracle_iff_wit S ((x, (0, 0, 0)), sl) ?_ (fun y => S.VYes (x, y) = true)
    fun w => by simp [derandVerifier]
  have h1 : S.pNice.eval x.length ≤ (derandWitPoly S).eval x.length := by
    unfold derandWitPoly; simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
  exact h1.trans (poly_mono_eval _ (len_x_le_encDerandQuery ((x, (0, 0, 0)), sl)))

theorem mem_derandOracle_qNo (S : DerandOracleSpec) (x sl : List Bool) :
    encDerandQuery ((x, (1, 0, 0)), sl) ∈ derandOracle S ↔
      ∃ w : List Bool, w.length = S.pNice.eval x.length ∧ S.VNo (x, w) = true := by
  refine mem_derandOracle_iff_wit S ((x, (1, 0, 0)), sl) ?_ (fun y => S.VNo (x, y) = true)
    fun w => by simp [derandVerifier]
  have h1 : S.pNice.eval x.length ≤ (derandWitPoly S).eval x.length := by
    unfold derandWitPoly; simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
  exact h1.trans (poly_mono_eval _ (len_x_le_encDerandQuery ((x, (1, 0, 0)), sl)))

theorem mem_derandOracle_q1 (S : DerandOracleSpec) (x blk : List Bool) (wBound : ℕ) :
    encDerandQuery ((x, (2, wBound, 0)), blk) ∈ derandOracle S ↔
      ∃ C : List Bool, C.length = drM S.e x.length ∧
        derandCanonCert S.e x.length (blk.take (drLT S.e x.length)) C = true ∧
        weightSum (drM S.e x.length) (drBW S.e x.length) (blk.drop (drLT S.e x.length)) C ≤
          wBound := by
  refine mem_derandOracle_iff_wit S ((x, (2, wBound, 0)), blk)
    ((drM_le_derandWitPoly S x.length).trans
      (poly_mono_eval _ (len_x_le_encDerandQuery ((x, (2, wBound, 0)), blk))))
    (fun C => derandCanonCert S.e x.length (blk.take (drLT S.e x.length)) C = true ∧
      weightSum (drM S.e x.length) (drBW S.e x.length) (blk.drop (drLT S.e x.length)) C ≤ wBound)
    fun w => by simp [derandVerifier]

theorem mem_derandOracle_q2 (S : DerandOracleSpec) (x blk : List Bool) (wVal j : ℕ) :
    encDerandQuery ((x, (3, wVal, j)), blk) ∈ derandOracle S ↔
      ∃ C : List Bool, C.length = drM S.e x.length ∧
        derandCanonCert S.e x.length (blk.take (drLT S.e x.length)) C = true ∧
        C.getD j false = true ∧
        weightSum (drM S.e x.length) (drBW S.e x.length) (blk.drop (drLT S.e x.length)) C =
          wVal := by
  refine mem_derandOracle_iff_wit S ((x, (3, wVal, j)), blk)
    ((drM_le_derandWitPoly S x.length).trans
      (poly_mono_eval _ (len_x_le_encDerandQuery ((x, (3, wVal, j)), blk))))
    (fun C => derandCanonCert S.e x.length (blk.take (drLT S.e x.length)) C = true ∧
      C.getD j false = true ∧
      weightSum (drM S.e x.length) (drBW S.e x.length) (blk.drop (drLT S.e x.length)) C = wVal)
    fun w => by simp [derandVerifier, and_assoc]

theorem mem_derandOracle_q3 (S : DerandOracleSpec) (x blk : List Bool) (wVal j : ℕ) :
    encDerandQuery ((x, (4, wVal, j)), blk) ∈ derandOracle S ↔
      ∃ C : List Bool, C.length = drM S.e x.length ∧
        derandCanonCert S.e x.length (blk.take (drLT S.e x.length)) C = true ∧
        C.getD j false = false ∧
        weightSum (drM S.e x.length) (drBW S.e x.length) (blk.drop (drLT S.e x.length)) C =
          wVal := by
  refine mem_derandOracle_iff_wit S ((x, (4, wVal, j)), blk)
    ((drM_le_derandWitPoly S x.length).trans
      (poly_mono_eval _ (len_x_le_encDerandQuery ((x, (4, wVal, j)), blk))))
    (fun C => derandCanonCert S.e x.length (blk.take (drLT S.e x.length)) C = true ∧
      C.getD j false = false ∧
      weightSum (drM S.e x.length) (drBW S.e x.length) (blk.drop (drLT S.e x.length)) C = wVal)
    fun w => by simp [derandVerifier, and_assoc]

theorem mem_derandOracle_q4 (S : DerandOracleSpec) (x T W : List Bool) {wBound j : ℕ}
    (hj : j < 2 ^ drHLen S.e x.length) (hT : T.length = drLT S.e x.length)
    (hW : (j + 1) * drBW S.e x.length ≤ W.length) :
    let cblk := (true :: encFixed (drHLen S.e x.length) j) ++ T ++
      W.take (j * drBW S.e x.length) ++ W.drop ((j + 1) * drBW S.e x.length)
    encDerandQuery ((x, (5, wBound, 0)), cblk) ∈ derandOracle S ↔
      ∃ C : List Bool, C.length = drM S.e x.length ∧
        derandCanonCert S.e x.length T C = true ∧
        C.getD j false = true ∧
        weightSum (drM S.e x.length) (drBW S.e x.length)
          (zeroBlockWeight (drBW S.e x.length) j W) C ≤ wBound := by
  intro cblk
  obtain ⟨hj_eq, hT_eq, hW0_eq⟩ := drCaseA_extract hj hT hW
  refine mem_derandOracle_iff_wit S ((x, (5, wBound, 0)), cblk)
    ((drM_le_derandWitPoly S x.length).trans
      (poly_mono_eval _ (len_x_le_encDerandQuery ((x, (5, wBound, 0)), cblk))))
    (fun C => derandCanonCert S.e x.length T C = true ∧ C.getD j false = true ∧
      weightSum (drM S.e x.length) (drBW S.e x.length)
        (zeroBlockWeight (drBW S.e x.length) j W) C ≤ wBound)
    fun w => by
      dsimp only [derandVerifier]
      change (derandCanonCert S.e x.length ((cblk.drop (1 + drHLen S.e x.length)).take _) _ &&
        (w.take _).getD (decFixed ((cblk.drop 1).take _)) false &&
        decide (weightSum _ _ (drCaseAZeroWeight _ _ _ cblk) _ ≤ wBound)) = true ↔ _
      rw [hj_eq, hT_eq, hW0_eq]
      simp [and_assoc]

theorem mem_derandOracle_q5 (S : DerandOracleSpec) (x T W : List Bool) {wBound j : ℕ}
    (hj : j < 2 ^ drHLen S.e x.length) (hT : T.length = drLT S.e x.length)
    (hW : (j + 1) * drBW S.e x.length ≤ W.length) :
    let cblk := (true :: encFixed (drHLen S.e x.length) j) ++ T ++
      W.take (j * drBW S.e x.length) ++ W.drop ((j + 1) * drBW S.e x.length)
    encDerandQuery ((x, (6, wBound, 0)), cblk) ∈ derandOracle S ↔
      ∃ C : List Bool, C.length = drM S.e x.length ∧
        derandCanonCert S.e x.length T C = true ∧
        C.getD j false = false ∧
        weightSum (drM S.e x.length) (drBW S.e x.length)
          (zeroBlockWeight (drBW S.e x.length) j W) C ≤ wBound := by
  intro cblk
  obtain ⟨hj_eq, hT_eq, hW0_eq⟩ := drCaseA_extract hj hT hW
  refine mem_derandOracle_iff_wit S ((x, (6, wBound, 0)), cblk)
    ((drM_le_derandWitPoly S x.length).trans
      (poly_mono_eval _ (len_x_le_encDerandQuery ((x, (6, wBound, 0)), cblk))))
    (fun C => derandCanonCert S.e x.length T C = true ∧ C.getD j false = false ∧
      weightSum (drM S.e x.length) (drBW S.e x.length)
        (zeroBlockWeight (drBW S.e x.length) j W) C ≤ wBound)
    fun w => by
      dsimp only [derandVerifier]
      change (derandCanonCert S.e x.length ((cblk.drop (1 + drHLen S.e x.length)).take _) _ &&
        !((w.take _).getD (decFixed ((cblk.drop 1).take _)) false) &&
        decide (weightSum _ _ (drCaseAZeroWeight _ _ _ cblk) _ ≤ wBound)) = true ↔ _
      rw [hj_eq, hT_eq, hW0_eq]
      simp [and_assoc]

theorem mem_derandOracle_qEval (S : DerandOracleSpec) (x C suf : List Bool) {k : ℕ}
    (hCL : C.length = drM S.e x.length) :
    encDerandQuery ((x, (7, k, 0)), false :: (C ++ suf)) ∈ derandOracle S ↔
      let cert := readCertificate (drNSTV S.e x.length) (drSSTV S.e x.length) C
      evalOutput ((BitString.enumList (drNSTV S.e x.length)).getD k []) cert.1 cert.2 = true := by
  have htake : (C ++ suf).take (drM S.e x.length) = C := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  constructor
  · rintro ⟨u', ⟨w, -, hVer⟩, heq⟩
    have hu := encDerandQuery.injective heq
    subst hu
    simpa [derandVerifier, htake] using hVer
  · intro hev
    refine ⟨_, ⟨List.replicate ((derandWitPoly S).eval (encDerandQuery _).length) false,
      List.length_replicate, ?_⟩, rfl⟩
    simpa [derandVerifier, htake] using hev

theorem mem_derandOracle_qHard (S : DerandOracleSpec) (x T : List Bool) :
    encDerandQuery ((x, (8, 0, 0)), T) ∈ derandOracle S ↔
      ∃ y : List Bool, y.length = S.q.eval x.length ∧
        seedDecider (fun (u : (List Bool × List Bool) × List Bool) => S.W (u.1.1, u.1.2 ++ u.2))
          (fun _ => nwGenSTV 81 (drB S.e x.length) T (drSeed S.e x.length)
            (drTau S.e x.length - 1) (S.p.eval x.length))
          (fun _ => drSeed S.e x.length) (x, y) = true := by
  refine mem_derandOracle_iff_wit S ((x, (8, 0, 0)), T) ?_
    (fun y => seedDecider
      (fun (u : (List Bool × List Bool) × List Bool) => S.W (u.1.1, u.1.2 ++ u.2))
      (fun _ => nwGenSTV 81 (drB S.e x.length) T (drSeed S.e x.length)
        (drTau S.e x.length - 1) (S.p.eval x.length))
      (fun _ => drSeed S.e x.length) (x, y) = true)
    fun w => by simp [derandVerifier]
  have h1 : S.q.eval x.length ≤ (derandWitPoly S).eval x.length := by
    unfold derandWitPoly; simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
  exact h1.trans (poly_mono_eval _ (len_x_le_encDerandQuery ((x, (8, 0, 0)), T)))

end DerandOracle

end Papers.arxiv_2512_09374
