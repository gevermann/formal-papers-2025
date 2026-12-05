module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han-Hsuan Lin, Ronald de Wolf, "Getting
   almost all the bits from a quantum random access code", arXiv:2506.01903,
   https://arxiv.org/abs/2506.01903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2506_01903.Defs
public import Papers.arxiv_2506_01903.PGM
import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Papers.arxiv_2506_01903.Compression
import Papers.arxiv_2506_01903.MaxInfo

/-!
# Converting Quantum Random Access Codes to Classical Random Access Codes

This module formalizes Section 6 (`main.tex:620-764`) of Han-Hsuan
Lin and Ronald de Wolf, *Getting almost all the bits from a quantum random access code*
(`arXiv:2506.01903`).

## Main definitions

* `Papers.arxiv_2506_01903.bitXor`, `Papers.arxiv_2506_01903.shiftBits`,
  `Papers.arxiv_2506_01903.unshiftBits`: the XOR pad and cyclic shift operations of Protocol 1
  (`main.tex:696-705`).
* `Papers.arxiv_2506_01903.symmetrizedOutput`: the output distribution of the symmetrized
  QRAC decoding Protocol 1 (`\label{prot:sym}`, `main.tex:696-705`).

## Main results

* `Papers.arxiv_2506_01903.symmetrized_protocol_bit_accuracy`: Eq. (3)
  (`\label{eq:symprotocol}`, `main.tex:714-718`), showing Protocol 1 recovers every bit `x_i` of
  every input `x` with probability at least `1 - 2 p (1 - p)`.
* `Papers.arxiv_2506_01903.qrac_to_classicalRAC_explicit`,
  `Papers.arxiv_2506_01903.qrac_to_classicalRAC`: Theorem 5 (`\label{th:QRACtoRAC}`,
  `main.tex:667-764`), converting any `(n, m, p)`-QRAC (`1/2 ≤ p`) into a classical
  `(n, m', 1 - 2 p (1 - p) - η)`-RAC with `m' ≤ m + O(log n + log (1 / η))` (and hence into a
  diagonal QRAC via `ClassicalRAC.toQRAC`).
-/

public section

namespace Papers.arxiv_2506_01903

open Finset
open Cslib.Quantum
open scoped Cslib.Probability.PMF ENNReal

/-! ### Protocol 1 (`\label{prot:sym}`, `main.tex:696-718`): Symmetrized QRAC -/

section SymmetrizedProtocol

/-- Bitwise XOR of two `n`-bit strings (`main.tex:703`). -/
@[expose] def bitXor {n : ℕ} (x r : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ xor (x i) (r i)

/-- Cyclic shift `SHIFT_d(x)_i = x_{i + d}` on `n`-bit strings (`main.tex:701-702`). -/
@[expose] def shiftBits {n : ℕ} (d : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ x (i + d)

/-- Inverse cyclic shift `SHIFT_{-d}(y)_i = y_{i - d}` on `n`-bit strings (`main.tex:704`). -/
@[expose] def unshiftBits {n : ℕ} (d : Fin n) (y : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ y (i - d)

theorem bitXor_self_right {n : ℕ} (x r : Fin n → Bool) : bitXor (bitXor x r) r = x := by
  funext i
  simp only [bitXor]
  cases x i <;> cases r i <;> rfl

theorem unshiftBits_shiftBits {n : ℕ} [NeZero n] (d : Fin n) (x : Fin n → Bool) :
    unshiftBits d (shiftBits d x) = x := by
  funext i
  simp [unshiftBits, shiftBits]

theorem shiftBits_unshiftBits {n : ℕ} [NeZero n] (d : Fin n) (y : Fin n → Bool) :
    shiftBits d (unshiftBits d y) = y := by
  funext i
  simp [unshiftBits, shiftBits]

/-- Bit equality under Protocol 1 reduces to bit equality at the shifted index `i - d`
(`main.tex:715`). -/
theorem sym_bit_eq_iff {n : ℕ} [NeZero n] (x r y' : Fin n → Bool) (d i : Fin n) :
    bitXor (unshiftBits d y') r i = x i ↔
      y' (i - d) = shiftBits d (bitXor x r) (i - d) := by
  simp only [bitXor, unshiftBits, shiftBits, sub_add_cancel]
  cases y' (i - d) <;> cases x i <;> cases r i <;> decide

/-- **Protocol 1** (`\label{prot:sym}`, `main.tex:696-705`): sample uniform `(r, d)`, encode
`x' = SHIFT_d(x ⊕ r)` into `ρ_{x'}`, measure with the uniform-prior PGM `{Q_y}` to get `y'`, and
output `y = SHIFT_{-d}(y') ⊕ r`. -/
noncomputable def symmetrizedOutput {n m : ℕ} [NeZero n] {p : ℝ} (C : QRAC n m p)
    (x : Fin n → Bool) : PMF (Fin n → Bool) :=
  let U := Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)
  let Q := pgmPOVM U C.encode C.isDensityMatrix
  (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n)).bind fun rd ↦
    let x' := shiftBits rd.2 (bitXor x rd.1)
    (Q.measureDensity (C.encode x') (C.isDensityMatrix x')).map fun y' ↦
      bitXor (unshiftBits rd.2 y') rd.1

/-- **Eq. (3)** (`\label{eq:symprotocol}`, `main.tex:714-718`): for every `x ∈ {0, 1}^n` and
every `i : Fin n`, Protocol 1 outputs `y` satisfying `Pr[y_i ≠ x_i] ≤ 2 p (1 - p)` (equivalently
`Pr[y_i = x_i] ≥ 1 - 2 p (1 - p)`). -/
theorem symmetrized_protocol_bit_error_le {n m : ℕ} [NeZero n] {p : ℝ} (hp : 1 / 2 ≤ p)
    (C : QRAC n m p) (x : Fin n → Bool) (i : Fin n) :
    let U := Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)
    let Q := pgmPOVM U C.encode C.isDensityMatrix
    (∑ rd : (Fin n → Bool) × Fin n,
      (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd).toReal *
        (((Q.measureDensity (C.encode (shiftBits rd.2 (bitXor x rd.1)))
            (C.isDensityMatrix _)).map
          (fun y' ↦ decide (bitXor (unshiftBits rd.2 y') rd.1 i ≠ x i))) true).toReal) ≤
      2 * p * (1 - p) := by
  intro U Q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h2n_pos : (0 : ℝ) < Fintype.card (Fin n → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_prod :
      (Fintype.card ((Fin n → Bool) × Fin n) : ℝ) =
        (Fintype.card (Fin n → Bool) : ℝ) * (n : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hmap_err (r : Fin n → Bool) (d : Fin n) :
      (((Q.measureDensity (C.encode (shiftBits d (bitXor x r)))
          (C.isDensityMatrix _)).map
        (fun y' ↦ decide (bitXor (unshiftBits d y') r i ≠ x i))) true).toReal =
      ∑ y' : Fin n → Bool,
        if y' (i - d) ≠ shiftBits d (bitXor x r) (i - d) then
          Q.densityProb (C.encode (shiftBits d (bitXor x r))) y'
        else 0 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun y' _ ↦ by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    have hiff : (true = decide (bitXor (unshiftBits d y') r i ≠ x i)) ↔
        y' (i - d) ≠ shiftBits d (bitXor x r) (i - d) := by
      rw [eq_comm, decide_eq_true_iff, ne_eq, ne_eq, sym_bit_eq_iff]
    by_cases h : y' (i - d) ≠ shiftBits d (bitXor x r) (i - d)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, POVM.measureDensity_apply,
        ENNReal.toReal_ofReal (Q.densityProb_nonneg (C.isDensityMatrix _).posSemidef y')]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, ENNReal.toReal_zero]
  -- Rewrite the average over (r, d) using r ↦ shiftBits d (bitXor x r) and d ↦ i - d.
  have hsum_eq :
      (∑ rd : (Fin n → Bool) × Fin n,
          (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd).toReal *
            (((Q.measureDensity (C.encode (shiftBits rd.2 (bitXor x rd.1)))
                (C.isDensityMatrix _)).map
              (fun y' ↦ decide (bitXor (unshiftBits rd.2 y') rd.1 i ≠ x i))) true).toReal) =
        expectedHammingDist C U Q / n := by
    rw [Fintype.sum_prod_type_right]
    have hconst : ∀ rd : (Fin n → Bool) × Fin n,
        (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd).toReal =
          ((Fintype.card (Fin n → Bool) : ℝ) * (n : ℝ))⁻¹ := fun rd ↦ by
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, hcard_prod]
    simp_rw [hconst, hmap_err, ← Finset.mul_sum]
    -- Inner sum over r: reindex by the equivalence e_d(r) = shiftBits d (bitXor x r).
    have hinner (d : Fin n) :
        (∑ r : Fin n → Bool, ∑ y' : Fin n → Bool,
            if y' (i - d) ≠ shiftBits d (bitXor x r) (i - d) then
              Q.densityProb (C.encode (shiftBits d (bitXor x r))) y'
            else 0) =
          ∑ x' : Fin n → Bool, ∑ y' : Fin n → Bool,
            if y' (i - d) ≠ x' (i - d) then Q.densityProb (C.encode x') y' else 0 := by
      let ed : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun r ↦ shiftBits d (bitXor x r)
          invFun := fun x' ↦ bitXor x (unshiftBits d x')
          left_inv := fun r ↦ by
            dsimp only
            rw [unshiftBits_shiftBits]
            funext k; simp only [bitXor]; cases x k <;> cases r k <;> rfl
          right_inv := fun x' ↦ by
            dsimp only
            have hxor : bitXor x (bitXor x (unshiftBits d x')) = unshiftBits d x' := by
              funext k; simp only [bitXor]; cases x k <;> cases unshiftBits d x' k <;> rfl
            rw [hxor, shiftBits_unshiftBits] }
      exact Fintype.sum_equiv ed _ _ fun r ↦ rfl
    simp_rw [hinner]
    -- Outer sum over d: reindex by the equivalence d ↦ i - d.
    have houter :
        (∑ d : Fin n, ∑ x' : Fin n → Bool, ∑ y' : Fin n → Bool,
            if y' (i - d) ≠ x' (i - d) then Q.densityProb (C.encode x') y' else 0) =
          ∑ j : Fin n, ∑ x' : Fin n → Bool, ∑ y' : Fin n → Bool,
            if y' j ≠ x' j then Q.densityProb (C.encode x') y' else 0 := by
      let esub : Fin n ≃ Fin n :=
        { toFun := fun d ↦ i - d
          invFun := fun j ↦ i - j
          left_inv := fun d ↦ sub_sub_cancel i d
          right_inv := fun j ↦ sub_sub_cancel i j }
      exact Fintype.sum_equiv esub _ _ fun d ↦ rfl
    rw [houter, Finset.sum_comm]
    simp_rw [← expectedHammingDistAt_eq_sum_bit_error]
    rw [expectedHammingDist_eq_sum]
    have hU : ∀ x' : Fin n → Bool,
        (U x').toReal = (Fintype.card (Fin n → Bool) : ℝ)⁻¹ := fun x' ↦ by
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hU, ← Finset.mul_sum]
    field_simp [hn_pos.ne', h2n_pos.ne']
  rw [hsum_eq, div_le_iff₀ hn_pos]
  exact qrac_pgm_expected_hamming_dist_le hp C U

/-- **Eq. (3)** (`\label{eq:symprotocol}`, `main.tex:714-718`): Protocol 1 recovers each bit `x_i`
with probability at least `1 - 2 p (1 - p)`. -/
theorem symmetrized_protocol_bit_accuracy {n m : ℕ} [NeZero n] {p : ℝ} (hp : 1 / 2 ≤ p)
    (C : QRAC n m p) (x : Fin n → Bool) (i : Fin n) :
    1 - 2 * p * (1 - p) ≤
      (((symmetrizedOutput C x).map fun y ↦ decide (y i = x i)) true).toReal := by
  let U := Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)
  let Q := pgmPOVM U C.encode C.isDensityMatrix
  have hcomp :
      (((symmetrizedOutput C x).map fun y ↦ decide (y i = x i)) true).toReal +
      (((symmetrizedOutput C x).map fun y ↦ decide (y i ≠ x i)) true).toReal = 1 := by
    have h1 : (((symmetrizedOutput C x).map fun y ↦ decide (y i ≠ x i)) true) =
        (((symmetrizedOutput C x).map fun y ↦ decide (y i = x i)) false) := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun y ↦ ?_
      by_cases h : y i = x i <;> simp [h]
    rw [h1]
    have htot :=
      Cslib.Probability.PMF.sum_toReal ((symmetrizedOutput C x).map fun y ↦ decide (y i = x i))
    rw [Fintype.sum_bool] at htot
    linarith
  have herr_eq :
      (((symmetrizedOutput C x).map fun y ↦ decide (y i ≠ x i)) true).toReal =
        ∑ rd : (Fin n → Bool) × Fin n,
          (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd).toReal *
            (((Q.measureDensity (C.encode (shiftBits rd.2 (bitXor x rd.1)))
                (C.isDensityMatrix _)).map
              (fun y' ↦ decide (bitXor (unshiftBits rd.2 y') rd.1 i ≠ x i))) true).toReal := by
    rw [symmetrizedOutput, PMF.map_bind, Cslib.Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun rd _ ↦ ?_
    rw [PMF.map_comp]
    rfl
  linarith [symmetrized_protocol_bit_error_le hp C x i]

end SymmetrizedProtocol

/-! ### Bit-packing helpers and Section 6: Theorem 5 (`\label{th:QRACtoRAC}`, `main.tex:667-764`) -/

section Conversion

private def encodeFinBits (W n : ℕ) : Fin W → Bool :=
  fun k ↦ Nat.testBit n k.val

private def decodeFinBits (W : ℕ) (v : Fin W → Bool) : ℕ :=
  ((List.range W).map fun k ↦ if h : k < W then v ⟨k, h⟩ else false).foldr
    (fun b acc ↦ 2 * acc + if b then 1 else 0) 0

private theorem decodeFinBits_encodeFinBits (W n : ℕ) (hn : n < 2 ^ W) :
    decodeFinBits W (encodeFinBits W n) = n := by
  induction W generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn
    rfl
  | succ W ih =>
    have hlist :
        ((List.range (W + 1)).map fun k ↦
            if h : k < W + 1 then encodeFinBits (W + 1) n ⟨k, h⟩ else false) =
          Nat.testBit n 0 ::
            ((List.range W).map fun k ↦
              if h : k < W then encodeFinBits W (n / 2) ⟨k, h⟩ else false) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp [encodeFinBits]) ?_
      refine List.map_congr_left fun k hk ↦ ?_
      have hkW : k < W := List.mem_range.mp hk
      have hkW1 : k + 1 < W + 1 := Nat.succ_lt_succ hkW
      simp only [Function.comp_def, hkW, hkW1, dite_true, encodeFinBits]
      exact Nat.testBit_succ n k
    rw [decodeFinBits, hlist, List.foldr_cons]
    change 2 * decodeFinBits W (encodeFinBits W (n / 2)) + (if Nat.testBit n 0 then 1 else 0) = n
    have hdiv : n / 2 < 2 ^ W := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [pow_succ] using hn
    rw [ih (n / 2) hdiv]
    have hbit : (if Nat.testBit n 0 then 1 else 0) = n % 2 := by
      simp only [Nat.testBit_zero, decide_eq_true_eq]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [hbit]
    omega

/-- Delimited fixed-length encoding of a bitstring `bs` of length `≤ L0` into `L0 + 1` bits:
`bs` followed by a sentinel `true` and padded with `false`. -/
private def padBits (L0 : ℕ) (bs : List Bool) : Fin (L0 + 1) → Bool :=
  fun j ↦ if h : j.val < bs.length then bs[j.val] else decide (j.val = bs.length)

private def lastTrueIdx : ∀ (k : ℕ), (Fin (k + 1) → Bool) → ℕ
  | 0, _ => 0
  | k + 1, v => if v ⟨k + 1, Nat.lt_succ_self _⟩ then k + 1 else
      lastTrueIdx k (fun j ↦ v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)

private theorem lastTrueIdx_padBits (L0 : ℕ) (bs : List Bool) (hlen : bs.length ≤ L0) :
    lastTrueIdx L0 (padBits L0 bs) = bs.length := by
  induction L0 with
  | zero =>
    have h0 : bs.length = 0 := Nat.eq_zero_of_le_zero hlen
    simp [lastTrueIdx, h0]
  | succ L0 ih =>
    rw [lastTrueIdx]
    by_cases heq : bs.length = L0 + 1
    · have ht : padBits (L0 + 1) bs ⟨L0 + 1, Nat.lt_succ_self _⟩ = true := by
        simp [padBits, heq]
      rw [ht]
      simpa using heq.symm
    · have hle : bs.length ≤ L0 := by omega
      have hf : padBits (L0 + 1) bs ⟨L0 + 1, Nat.lt_succ_self _⟩ = false := by
        simp only [padBits, Nat.not_lt.mpr hlen, dite_false, decide_eq_false_iff_not]
        omega
      rw [hf]
      have hsub : (fun j : Fin (L0 + 1) ↦ padBits (L0 + 1) bs ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          padBits L0 bs := by
        funext j; rfl
      rw [hsub]
      exact ih hle

private def unpadBits (L0 : ℕ) (v : Fin (L0 + 1) → Bool) : List Bool :=
  (List.range (lastTrueIdx L0 v)).map fun j ↦ if h : j < L0 + 1 then v ⟨j, h⟩ else false

private theorem unpadBits_padBits (L0 : ℕ) (bs : List Bool) (hlen : bs.length ≤ L0) :
    unpadBits L0 (padBits L0 bs) = bs := by
  rw [unpadBits, lastTrueIdx_padBits L0 bs hlen]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < L0 + 1 := lt_of_lt_of_le h2 (Nat.le_succ_of_le hlen)
    simp [hi, padBits, h2]

private def concatBits {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) : Fin (a + b) → Bool :=
  fun k ↦ if h : k.val < a then u ⟨k.val, h⟩ else v ⟨k.val - a, by omega⟩

private def splitLeft {a b : ℕ} (w : Fin (a + b) → Bool) : Fin a → Bool :=
  fun k ↦ w ⟨k.val, Nat.lt_add_right b k.isLt⟩

private def splitRight {a b : ℕ} (w : Fin (a + b) → Bool) : Fin b → Bool :=
  fun k ↦ w ⟨a + k.val, Nat.add_lt_add_left k.isLt a⟩

private theorem splitLeft_concatBits {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    splitLeft (concatBits u v) = u := by
  funext k
  simp [splitLeft, concatBits, k.isLt]

private theorem splitRight_concatBits {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    splitRight (concatBits u v) = v := by
  funext k
  simp [splitRight, concatBits]

/-- Statistical distance upper-bounds the difference of any Boolean event probability. -/
private theorem abs_map_bool_sub_le_dist {α : Type*} [Fintype α] (p q : PMF α) (f : α → Bool) :
    |((p.map f) true).toReal - ((q.map f) true).toReal| ≤ dist p q := by
  have hbool : dist (p.map f) (q.map f) = |((p.map f) true).toReal - ((q.map f) true).toReal| := by
    rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool]
    have hp := Cslib.Probability.PMF.sum_toReal (p.map f)
    have hq := Cslib.Probability.PMF.sum_toReal (q.map f)
    rw [Fintype.sum_bool] at hp hq
    have hfalse : ((p.map f) false).toReal - ((q.map f) false).toReal =
        -(((p.map f) true).toReal - ((q.map f) true).toReal) := by linarith
    rw [hfalse, abs_neg]
    ring
  rw [← hbool]
  exact Cslib.Probability.PMF.dist_map_le p q f

/-- **Theorem 5 (explicit bound)** (`\label{th:QRACtoRAC}`, `main.tex:667-764`): for any
`(n, m, p)`-QRAC with `n ≥ 1`, `1/2 ≤ p`, and any `0 < η ≤ 1`, there exists a classical
`(n, m', 1 - 2 p (1 - p) - η)`-RAC with
`m' ≤ m + log₂ n + 3 log₂(1 / η) + 7`. -/
theorem qrac_to_classicalRAC_explicit {n m : ℕ} (hn : 1 ≤ n) {p η : ℝ} (hp : 1 / 2 ≤ p)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (C : QRAC n m p) :
    ∃ (m' : ℕ),
      (m' : ℝ) ≤ (m : ℝ) + Real.logb 2 (n : ℝ) + 3 * Real.logb 2 (1 / η) + 7 ∧
      Nonempty (ClassicalRAC n m' (1 - 2 * p * (1 - p) - η)) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Step 1: Uniform-prior PGM channel E0 has max channel capacity ≤ m (Fact 2).
  let U := Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)
  let Q := pgmPOVM U C.encode C.isDensityMatrix
  let E0 : ClassicalChannel (Fin n → Bool) (Fin n → Bool) :=
    fun x' ↦ Q.measureDensity (C.encode x') (C.isDensityMatrix x')
  have hCmax_le : maxChannelCapacity E0 ≤ (m : ℝ) :=
    maxChannelCapacity_povm_qubits_le C.encode C.isDensityMatrix Q
  -- Step 2: Compress E0 with trace-distance error η / 2 via Theorem 1.
  have hη2_pos : 0 < η / 2 := half_pos hη0
  obtain ⟨proto, hdist, hlen_proto⟩ := channel_message_compression E0 hη2_pos
  set L0 : ℕ := proto.maxWorstCaseMsgLen
  -- Step 3: Absorb shared randomness s = ((r, d), (rComp, rB)) and apply Hoeffding + union bound.
  let SSpace := ((Fin n → Bool) × Fin n) × (proto.SharedRand × proto.BobRand)
  let PShared : PMF SSpace :=
    (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n)).bind fun rd ↦
      proto.sharedDist.bind fun rComp ↦
        proto.bobDist.map fun rB ↦ (rd, (rComp, rB))
  -- For fixed s, x, i, the conditional bit-error probability over Alice's private randomness rA.
  let errProb (s : SSpace) (x : Fin n → Bool) (i : Fin n) : ℝ :=
    ∑ rA : proto.AliceRand, (proto.aliceDist rA).toReal *
      if bitXor (unshiftBits s.1.2
        (proto.decode (proto.message (shiftBits s.1.2 (bitXor x s.1.1)) s.2.1 rA)
          s.2.1 s.2.2)) s.1.1 i ≠ x i
      then (1 : ℝ) else 0
  have herr_mem (s : SSpace) (x : Fin n → Bool) (i : Fin n) :
      errProb s x i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun rA _ ↦
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num), ?_⟩
    calc
      errProb s x i ≤ ∑ rA : proto.AliceRand, (proto.aliceDist rA).toReal * 1 := by
        refine Finset.sum_le_sum fun rA _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs <;> norm_num
      _ = 1 := by simp_rw [mul_one]; exact Cslib.Probability.PMF.sum_toReal proto.aliceDist
  -- Expected bit error over s ~ PShared is at most 2 p (1 - p) + η / 2 for every x, i.
  have hmean_le (x : Fin n → Bool) (i : Fin n) :
      ∑ s : SSpace, (PShared s).toReal * errProb s x i ≤ 2 * p * (1 - p) + η / 2 := by
    -- Expand sum over SSpace = ((r, d), (rComp, rB)).
    have hPShared_apply (rd : (Fin n → Bool) × Fin n) (rComp : proto.SharedRand)
        (rB : proto.BobRand) :
        (PShared (rd, (rComp, rB))).toReal =
          (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd).toReal *
            (proto.sharedDist rComp).toReal * (proto.bobDist rB).toReal := by
      have hval : PShared (rd, (rComp, rB)) =
          Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd *
            (proto.sharedDist rComp * proto.bobDist rB) := by
        dsimp only [PShared]
        rw [PMF.bind_apply, tsum_eq_single rd]
        · congr 1
          rw [PMF.bind_apply, tsum_eq_single rComp]
          · congr 1
            rw [PMF.map_apply, tsum_eq_single rB]
            · simp
            · intro b hb; rw [ite_eq_right fun h ↦ hb (congrArg (fun t ↦ t.2.2) h).symm]
          · intro rc hrc
            have h0 : (proto.bobDist.map fun rB' ↦ (rd, (rc, rB'))) (rd, (rComp, rB)) = 0 := by
              rw [PMF.map_apply]
              simp [Prod.mk.injEq, hrc.symm]
            rw [h0, mul_zero]
        · intro rd' hrd'
          have h0 : (proto.sharedDist.bind fun rc ↦ proto.bobDist.map fun b ↦ (rd', (rc, b)))
              (rd, (rComp, rB)) = 0 := by
            rw [PMF.bind_apply]
            have h1 (rc : proto.SharedRand) :
                (proto.bobDist.map fun b ↦ (rd', (rc, b))) (rd, (rComp, rB)) = 0 := by
              rw [PMF.map_apply]
              simp [Prod.mk.injEq, hrd'.symm]
            simp [h1]
          rw [h0, mul_zero]
      rw [hval, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_assoc]
    have hre :
        (∑ s : SSpace, (PShared s).toReal * errProb s x i) =
          ∑ rd : (Fin n → Bool) × Fin n,
            (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd).toReal *
              (((proto.output (shiftBits rd.2 (bitXor x rd.1))).map
                (fun y' ↦ decide (bitXor (unshiftBits rd.2 y') rd.1 i ≠ x i))) true).toReal := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun rd _ ↦ ?_
      rw [Fintype.sum_prod_type]
      simp_rw [hPShared_apply, mul_assoc, ← Finset.mul_sum]
      congr 1
      -- Identify inner sum over (rComp, rB, rA) with proto.output.map!
      rw [OneWayProtocol.output_eq_bind, PMF.map_bind, Cslib.Probability.PMF.bind_apply_toReal]
      refine Finset.sum_congr rfl fun rComp _ ↦ ?_
      rw [PMF.map_bind, Cslib.Probability.PMF.bind_apply_toReal]
      congr 1
      have hexp :
          (∑ rB : proto.BobRand, (proto.bobDist rB).toReal * errProb (rd, (rComp, rB)) x i) =
            ∑ rA : proto.AliceRand, (proto.aliceDist rA).toReal *
              ∑ rB : proto.BobRand, (proto.bobDist rB).toReal *
                if bitXor (unshiftBits rd.2
                  (proto.decode (proto.message (shiftBits rd.2 (bitXor x rd.1)) rComp rA)
                    rComp rB)) rd.1 i ≠ x i then (1 : ℝ) else 0 := by
        simp_rw [errProb, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rA _ ↦ ?_
        refine Finset.sum_congr rfl fun rB _ ↦ by ring
      rw [hexp]
      refine Finset.sum_congr rfl fun rA _ ↦ ?_
      congr 1
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun rB _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun rB _ ↦ ?_
      by_cases h : bitXor (unshiftBits rd.2
          (proto.decode (proto.message (shiftBits rd.2 (bitXor x rd.1)) rComp rA)
            rComp rB)) rd.1 i ≠ x i
      · simp [h]
      · simp [h]
    rw [hre]
    have hstep (rd : (Fin n → Bool) × Fin n) :
        (((proto.output (shiftBits rd.2 (bitXor x rd.1))).map
            (fun y' ↦ decide (bitXor (unshiftBits rd.2 y') rd.1 i ≠ x i))) true).toReal ≤
          (((E0 (shiftBits rd.2 (bitXor x rd.1))).map
            (fun y' ↦ decide (bitXor (unshiftBits rd.2 y') rd.1 i ≠ x i))) true).toReal +
            η / 2 := by
      have habs := abs_map_bool_sub_le_dist (proto.output (shiftBits rd.2 (bitXor x rd.1)))
        (E0 (shiftBits rd.2 (bitXor x rd.1)))
        (fun y' ↦ decide (bitXor (unshiftBits rd.2 y') rd.1 i ≠ x i))
      have hd := hdist (shiftBits rd.2 (bitXor x rd.1))
      linarith [(abs_le.mp (habs.trans hd)).2]
    calc
      ∑ rd : (Fin n → Bool) × Fin n,
          (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd).toReal *
            (((proto.output (shiftBits rd.2 (bitXor x rd.1))).map
              (fun y' ↦ decide (bitXor (unshiftBits rd.2 y') rd.1 i ≠ x i))) true).toReal
          ≤ ∑ rd : (Fin n → Bool) × Fin n,
              (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd).toReal *
                ((((E0 (shiftBits rd.2 (bitXor x rd.1))).map
                  (fun y' ↦ decide (bitXor (unshiftBits rd.2 y') rd.1 i ≠ x i))) true).toReal +
                  η / 2) :=
            Finset.sum_le_sum fun rd _ ↦ mul_le_mul_of_nonneg_left (hstep rd) ENNReal.toReal_nonneg
      _ = (∑ rd : (Fin n → Bool) × Fin n,
            (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd).toReal *
              (((E0 (shiftBits rd.2 (bitXor x rd.1))).map
                (fun y' ↦ decide (bitXor (unshiftBits rd.2 y') rd.1 i ≠ x i))) true).toReal) +
          (∑ rd : (Fin n → Bool) × Fin n,
            (Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) × Fin n) rd).toReal) *
              (η / 2) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ 2 * p * (1 - p) + η / 2 := by
            rw [Cslib.Probability.PMF.sum_toReal, one_mul]
            linarith [symmetrized_protocol_bit_error_le hp C x i]
  -- Step 4: Probabilistic method (Newman's trick) using Hoeffding (`pi_sum_ge_mean_add_card_mul`).
  set Lsamp : ℕ := Nat.floor (2 * ((n : ℝ) * Real.log 2 + Real.log (n : ℝ)) / η ^ 2) + 1
  have hLsamp_pos : 0 < Lsamp := Nat.succ_pos _
  have hLsamp_gt : 2 * ((n : ℝ) * Real.log 2 + Real.log (n : ℝ)) / η ^ 2 < (Lsamp : ℝ) := by
    simpa [Lsamp, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (2 * ((n : ℝ) * Real.log 2 + Real.log (n : ℝ)) / η ^ 2)
  have hhoeff_exp : Real.exp (-2 * (Lsamp : ℝ) * (η / 2) ^ 2) < ((2 : ℝ) ^ n * (n : ℝ))⁻¹ := by
    have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη0
    have hgt : (n : ℝ) * Real.log 2 + Real.log (n : ℝ) < 2 * (Lsamp : ℝ) * (η / 2) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right hLsamp_gt hη2
      rw [div_mul_cancel₀ _ hη2.ne'] at hmul
      linarith
    have hlog_eq : Real.log ((2 : ℝ) ^ n * (n : ℝ)) = (n : ℝ) * Real.log 2 + Real.log (n : ℝ) := by
      rw [Real.log_mul (by positivity) hn_pos.ne', Real.log_pow]
    have hneg : -2 * (Lsamp : ℝ) * (η / 2) ^ 2 < -Real.log ((2 : ℝ) ^ n * (n : ℝ)) := by
      linarith
    calc
      Real.exp (-2 * (Lsamp : ℝ) * (η / 2) ^ 2)
          < Real.exp (-Real.log ((2 : ℝ) ^ n * (n : ℝ))) := Real.exp_lt_exp.mpr hneg
      _ = ((2 : ℝ) ^ n * (n : ℝ))⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
  -- Define bad event for each (x, i) under i.i.d. sample S : Fin Lsamp → SSpace.
  let PProd : PMF (Fin Lsamp → SSpace) := Cslib.Probability.PMF.pi fun _ : Fin Lsamp ↦ PShared
  let Bad (x : Fin n → Bool) (i : Fin n) : Set (Fin Lsamp → SSpace) :=
    {S | (∑ _j : Fin Lsamp, ∑ s : SSpace, (PShared s).toReal * errProb s x i) +
          (Fintype.card (Fin Lsamp) : ℝ) * (η / 2) ≤ ∑ j : Fin Lsamp, errProb (S j) x i}
  have hbad_le (x : Fin n → Bool) (i : Fin n) :
      (PProd.toOuterMeasure (Bad x i)).toReal ≤ Real.exp (-2 * (Lsamp : ℝ) * (η / 2) ^ 2) := by
    have h := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin Lsamp ↦ PShared)
      (fun _ s ↦ errProb s x i) (fun _ s _ ↦ herr_mem s x i) hη2_pos.le
    simpa [PProd, Bad, Fintype.card_fin] using h
  -- Union bound over all 2^n * n pairs (x, i).
  have hgood_exists : ∃ S : Fin Lsamp → SSpace, ∀ (x : Fin n → Bool) (i : Fin n), S ∉ Bad x i := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set (Fin Lsamp → SSpace)) ⊆
        ⋃ xi : (Fin n → Bool) × Fin n, Bad xi.1 xi.2 := by
      intro S _
      obtain ⟨x, i, hxi⟩ := hall S
      exact Set.mem_iUnion.mpr ⟨(x, i), hxi⟩
    have hone :
        (1 : ℝ≥0∞) ≤ PProd.toOuterMeasure (⋃ xi : (Fin n → Bool) × Fin n, Bad xi.1 xi.2) := by
      have hu1 : PProd.toOuterMeasure Set.univ = 1 := by
        rw [PMF.toOuterMeasure_apply]
        simp only [Set.indicator_univ, PProd.tsum_coe]
      rw [← hu1]
      exact PProd.toOuterMeasure.mono huniv
    have hunion_le :
        PProd.toOuterMeasure (⋃ xi : (Fin n → Bool) × Fin n, Bad xi.1 xi.2) ≤
          ∑ xi : (Fin n → Bool) × Fin n, PProd.toOuterMeasure (Bad xi.1 xi.2) := by
      have := MeasureTheory.measure_iUnion_fintype_le PProd.toOuterMeasure
        (fun xi : (Fin n → Bool) × Fin n ↦ Bad xi.1 xi.2)
      exact this
    have hsum_ge1 :
        (1 : ℝ) ≤
          ∑ xi : (Fin n → Bool) × Fin n, (PProd.toOuterMeasure (Bad xi.1 xi.2)).toReal := by
      have h1 : (1 : ℝ≥0∞) ≤ ∑ xi : (Fin n → Bool) × Fin n, PProd.toOuterMeasure (Bad xi.1 xi.2) :=
        hone.trans hunion_le
      have hne_top : ∀ xi ∈ (Finset.univ : Finset ((Fin n → Bool) × Fin n)),
          PProd.toOuterMeasure (Bad xi.1 xi.2) ≠ ⊤ :=
        fun xi _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top PProd (Bad xi.1 xi.2)
      have htoR := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne_top) h1
      rw [ENNReal.toReal_one, ENNReal.toReal_sum hne_top] at htoR
      exact htoR
    have hcard_pairs : (Fintype.card ((Fin n → Bool) × Fin n) : ℝ) = (2 : ℝ) ^ n * (n : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      push_cast
      rfl
    have hsum_lt1 :
        ∑ xi : (Fin n → Bool) × Fin n, (PProd.toOuterMeasure (Bad xi.1 xi.2)).toReal < 1 := by
      calc
        ∑ xi : (Fin n → Bool) × Fin n, (PProd.toOuterMeasure (Bad xi.1 xi.2)).toReal
            ≤ ∑ _xi : (Fin n → Bool) × Fin n, Real.exp (-2 * (Lsamp : ℝ) * (η / 2) ^ 2) :=
              Finset.sum_le_sum fun xi _ ↦ hbad_le xi.1 xi.2
        _ = ((2 : ℝ) ^ n * (n : ℝ)) * Real.exp (-2 * (Lsamp : ℝ) * (η / 2) ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_pairs]
        _ < ((2 : ℝ) ^ n * (n : ℝ)) * ((2 : ℝ) ^ n * (n : ℝ))⁻¹ :=
              mul_lt_mul_of_pos_left hhoeff_exp (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    linarith
  obtain ⟨Sgood, hSgood⟩ := hgood_exists
  -- Step 5: Construct the deterministic-decoder ClassicalRAC of bit length m' = W + (L0 + 1).
  set W : ℕ := Nat.clog 2 Lsamp
  set m' : ℕ := W + (L0 + 1)
  have hLsamp_le_pow : Lsamp ≤ 2 ^ W := Nat.le_pow_clog (by norm_num) Lsamp
  let enc (x : Fin n → Bool) : PMF (Fin m' → Bool) :=
    (Cslib.Probability.PMF.uniformOfFintype (Fin Lsamp)).bind fun j ↦
      let s := Sgood j
      proto.aliceDist.map fun rA ↦
        concatBits (encodeFinBits W j.val)
          (padBits L0 (proto.message (shiftBits s.1.2 (bitXor x s.1.1)) s.2.1 rA))
  let dec (i : Fin n) (cw : Fin m' → Bool) : Bool :=
    let jNat := decodeFinBits W (splitLeft cw)
    let bs := unpadBits L0 (splitRight cw)
    let jFin : Fin Lsamp := if h : jNat < Lsamp then ⟨jNat, h⟩ else ⟨0, hLsamp_pos⟩
    let s := Sgood jFin
    (bitXor (unshiftBits s.1.2 (proto.decode bs s.2.1 s.2.2)) s.1.1) i
  have hRAC : ClassicalRAC n m' (1 - 2 * p * (1 - p) - η) :=
    { encode := enc
      decodable := fun i ↦ ⟨dec i, fun x ↦ by
        -- Compute decoding error probability of dec i on enc x!
        have hcomp :
            ((enc x).map (dec i) (x i)).toReal +
            ((enc x).map (dec i) (!(x i))).toReal = 1 := by
          have htot := Cslib.Probability.PMF.sum_toReal ((enc x).map (dec i))
          rw [Fintype.sum_bool] at htot
          cases hx : x i <;> (simp only [Bool.not_false, Bool.not_true]; linarith)
        suffices herr_le : ((enc x).map (dec i) (!(x i))).toReal ≤ 2 * p * (1 - p) + η by
          linarith
        -- Evaluate ((enc x).map (dec i) (!(x i))).toReal = (∑ j, errProb (Sgood j) x i) / Lsamp.
        have herr_eval :
            ((enc x).map (dec i) (!(x i))).toReal =
              (∑ j : Fin Lsamp, errProb (Sgood j) x i) / (Lsamp : ℝ) := by
          dsimp only [enc]
          rw [PMF.map_bind, Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, div_eq_inv_mul]
          congr 1
          rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun rA _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
          dsimp only [errProb]
          refine Finset.sum_congr rfl fun rA _ ↦ ?_
          -- Simplify dec i (concatBits (encodeFinBits W j.val) (padBits L0 ...)).
          have hdec_eq :
              dec i (concatBits (encodeFinBits W j.val)
                (padBits L0 (proto.message (shiftBits (Sgood j).1.2 (bitXor x (Sgood j).1.1))
                  (Sgood j).2.1 rA))) =
                (bitXor (unshiftBits (Sgood j).1.2
                  (proto.decode (proto.message (shiftBits (Sgood j).1.2 (bitXor x (Sgood j).1.1))
                    (Sgood j).2.1 rA) (Sgood j).2.1 (Sgood j).2.2)) (Sgood j).1.1) i := by
            dsimp only [dec]
            rw [splitLeft_concatBits, splitRight_concatBits,
              decodeFinBits_encodeFinBits W j.val (lt_of_lt_of_le j.isLt hLsamp_le_pow)]
            simp only [j.isLt, dite_true]
            have hmsg_le :
                (proto.message (shiftBits (Sgood j).1.2 (bitXor x (Sgood j).1.1))
                  (Sgood j).2.1 rA).length ≤ L0 :=
              (OneWayProtocol.maxWorstCaseMsgLen_le_iff proto L0).mp (le_refl L0) _ _ _
            rw [unpadBits_padBits L0 _ hmsg_le]
          simp only [Function.comp_def, hdec_eq]
          have hne_iff : ((!x i) = (bitXor (unshiftBits (Sgood j).1.2
              (proto.decode (proto.message (shiftBits (Sgood j).1.2 (bitXor x (Sgood j).1.1))
                (Sgood j).2.1 rA) (Sgood j).2.1 (Sgood j).2.2)) (Sgood j).1.1) i) ↔
              (bitXor (unshiftBits (Sgood j).1.2
                (proto.decode (proto.message (shiftBits (Sgood j).1.2 (bitXor x (Sgood j).1.1))
                  (Sgood j).2.1 rA) (Sgood j).2.1 (Sgood j).2.2)) (Sgood j).1.1) i ≠ x i := by
            cases (bitXor (unshiftBits (Sgood j).1.2
              (proto.decode (proto.message (shiftBits (Sgood j).1.2 (bitXor x (Sgood j).1.1))
                (Sgood j).2.1 rA) (Sgood j).2.1 (Sgood j).2.2)) (Sgood j).1.1) i <;>
              cases x i <;> decide
          by_cases h : (bitXor (unshiftBits (Sgood j).1.2
              (proto.decode (proto.message (shiftBits (Sgood j).1.2 (bitXor x (Sgood j).1.1))
                (Sgood j).2.1 rA) (Sgood j).2.1 (Sgood j).2.2)) (Sgood j).1.1) i ≠ x i
          · rw [ite_eq_left (hne_iff.mpr h), ite_eq_left h, mul_one]
          · rw [ite_eq_right (mt hne_iff.mp h), ite_eq_right h, mul_zero, ENNReal.toReal_zero]
        rw [herr_eval]
        have hnotbad := hSgood x i
        dsimp only [Bad, Set.mem_ofPred_eq] at hnotbad
        push Not at hnotbad
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnotbad
        have hLsampR_pos : (0 : ℝ) < Lsamp := Nat.cast_pos.mpr hLsamp_pos
        rw [div_le_iff₀ hLsampR_pos]
        have hm := hmean_le x i
        nlinarith
      ⟩ }
  -- Step 6: Upper bound the total bit length m' = W + L0 + 1 ≤ m + log₂ n + 3 log₂(1/η) + 7.
  refine ⟨m', ?_, ⟨hRAC⟩⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  have h1η_ge1 : 1 ≤ 1 / η := (one_le_div hη0).mpr hη1
  have hlog_inv_nn : 0 ≤ Real.logb 2 (1 / η) := Real.logb_nonneg (by norm_num) h1η_ge1
  -- Bound L0 ≤ m + log₂(1/η) + 2.
  have hL0_le : (L0 : ℝ) ≤ (m : ℝ) + Real.logb 2 (1 / η) + 2 := by
    have hln_le : Real.log (1 / (η / 2)) ≤ 2 / η := by
      have hpos : 0 < 2 / η := by positivity
      have h1 := Real.log_le_sub_one_of_pos hpos
      have heq : 1 / (η / 2) = 2 / η := by field_simp [hη0.ne']
      rw [heq]
      linarith
    have hln_pos : 0 < Real.log (1 / (η / 2)) := by
      have hgt1 : 1 < 1 / (η / 2) := by
        rw [one_lt_div hη2_pos]; linarith
      exact Real.log_pos hgt1
    have hlogln : Real.logb 2 (Real.log (1 / (η / 2))) ≤ Real.logb 2 (1 / η) + 1 := by
      calc
        Real.logb 2 (Real.log (1 / (η / 2)))
            ≤ Real.logb 2 (2 / η) := Real.logb_le_logb_of_le (by norm_num) hln_pos hln_le
        _ = Real.logb 2 (2 * (1 / η)) := by ring_nf
        _ = 1 + Real.logb 2 (1 / η) := by
              rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
        _ = Real.logb 2 (1 / η) + 1 := add_comm _ _
    have hmax : max 0 (Real.logb 2 (Real.log (1 / (η / 2)))) ≤ Real.logb 2 (1 / η) + 1 :=
      max_le (by linarith) hlogln
    linarith
  -- Bound W = Nat.clog 2 Lsamp ≤ log₂ n + 2 log₂(1/η) + 4.
  have hW_le : (W : ℝ) ≤ Real.logb 2 (n : ℝ) + 2 * Real.logb 2 (1 / η) + 4 := by
    have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    by_cases hL1 : Lsamp ≤ 1
    · have hW0 : W = 0 := by
        have : Lsamp = 1 := le_antisymm hL1 hLsamp_pos
        simp [W, this]
      rw [hW0, Nat.cast_zero]
      linarith
    · push Not at hL1
      have hW_pos : 0 < W := Nat.clog_pos (by norm_num) hL1
      have hpow_lt : (2 ^ (W - 1) : ℕ) < Lsamp := by
        by_contra hge
        push Not at hge
        have hle : W ≤ W - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
        omega
      have hpow_le : (2 ^ (W - 1) : ℕ) ≤ Lsamp - 1 := Nat.le_sub_one_of_lt hpow_lt
      have hLsamp_pred : ((Lsamp - 1 : ℕ) : ℝ) ≤
          2 * ((n : ℝ) * Real.log 2 + Real.log (n : ℝ)) / η ^ 2 := by
        have hsub : Lsamp - 1 = Nat.floor (2 * ((n : ℝ) * Real.log 2 + Real.log (n : ℝ)) / η ^ 2) :=
          Nat.add_sub_cancel _ 1
        rw [hsub]
        have hnn : 0 ≤ 2 * ((n : ℝ) * Real.log 2 + Real.log (n : ℝ)) / η ^ 2 := by
          have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
          positivity
        exact Nat.floor_le hnn
      have hnum_le : 2 * ((n : ℝ) * Real.log 2 + Real.log (n : ℝ)) ≤ 4 * (n : ℝ) := by
        have hln_le : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
        nlinarith
      have h2pow_le : (2 : ℝ) ^ (W - 1 : ℕ) ≤ 4 * (n : ℝ) / η ^ 2 := by
        calc
          (2 : ℝ) ^ (W - 1 : ℕ) = ((2 ^ (W - 1) : ℕ) : ℝ) := by norm_cast
          _ ≤ ((Lsamp - 1 : ℕ) : ℝ) := by exact_mod_cast hpow_le
          _ ≤ 2 * ((n : ℝ) * Real.log 2 + Real.log (n : ℝ)) / η ^ 2 := hLsamp_pred
          _ ≤ 4 * (n : ℝ) / η ^ 2 := div_le_div_of_nonneg_right hnum_le (sq_nonneg η)
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow_le
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_sub hW_pos, Nat.cast_one] at hlog
      have hlog_rhs :
          Real.logb 2 (4 * (n : ℝ) / η ^ 2) =
            2 + Real.logb 2 (n : ℝ) + 2 * Real.logb 2 (1 / η) := by
        have hrw : 4 * (n : ℝ) / η ^ 2 = (2 : ℝ) ^ (2 : ℕ) * ((n : ℝ) * (1 / η) ^ (2 : ℕ)) := by
          field_simp [hη0.ne']; ring
        rw [hrw, Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul hn_pos.ne' (by positivity),
          Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        ring
      rw [hlog_rhs] at hlog
      linarith
  have hm'_cast : (m' : ℝ) = (W : ℝ) + (L0 : ℝ) + 1 := by
    dsimp only [m']; push_cast; ring
  linarith

/-- **Theorem 5 (asymptotic / Big-O form)** (`\label{th:QRACtoRAC}`, `main.tex:667-669`):
there exists a universal constant `C > 0` such that for all `n ≥ 1`, `m`, `1/2 ≤ p`, and
`0 < η ≤ 1/2`, if an `(n, m, p)`-QRAC exists, then a classical
`(n, m', 1 - 2 p (1 - p) - η)`-RAC (and hence a diagonal QRAC) exists with
`m' ≤ m + C * (log₂ n + log₂ (1 / η))`. -/
theorem qrac_to_classicalRAC :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n m : ℕ} {p η : ℝ}, 1 ≤ n → 1 / 2 ≤ p → 0 < η → η ≤ 1 / 2 →
        Nonempty (QRAC n m p) →
        ∃ m' : ℕ, (m' : ℝ) ≤ (m : ℝ) + K * (Real.logb 2 (n : ℝ) + Real.logb 2 (1 / η)) ∧
          Nonempty (ClassicalRAC n m' (1 - 2 * p * (1 - p) - η)) := by
  refine ⟨10, by norm_num, fun {n m p η} hn hp hη0 hηhalf ⟨C⟩ ↦ ?_⟩
  obtain ⟨m', hm', hRAC⟩ := qrac_to_classicalRAC_explicit hn hp hη0 (by linarith) C
  refine ⟨m', ?_, hRAC⟩
  have hlogn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hlogη : 1 ≤ Real.logb 2 (1 / η) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos one_pos hη0), Real.rpow_one,
      le_div_iff₀ hη0]
    linarith
  linarith

end Conversion

end Papers.arxiv_2506_01903

