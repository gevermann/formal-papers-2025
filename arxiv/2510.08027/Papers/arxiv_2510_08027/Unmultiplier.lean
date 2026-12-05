module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Kohl, "Integer Factoring with
   Unoperations", arXiv:2510.08027, https://arxiv.org/abs/2510.08027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2510_08027.UnmultiplierCircuit

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Unmultiplier Post-Processing, Factoring Correctness, and Complexity

This module builds on `Papers.arxiv_2510_08027.UnmultiplierCircuit` to formalize classical
post-processing, factoring soundness and completeness, formalization-note counterexamples,
asymptotic `O((log N)^2)` qubit complexity, and concrete witnesses for Paul Kohl, *Integer
Factoring with Unoperations* (`arXiv:2510.08027`, Section 3.6 and Appendix A):

- Classical post-processing predicates (`PassesLiteralPostProcessing` for literal Eqs. 11–13 at
  `main.tex:420-424`, and `PassesPostProcessing` for the repaired symmetric Eq. 13) and factor
  extraction `extractFactorPair`.
- Soundness (`unmultiplier_sound`), completeness (`unmultiplier_complete`), and exact factor-set
  recovery (`unmultiplier_decoded_support_eq`, `unmultiplier_recovers_unmul`) for all
  `0 < p < 2 ^ (2 * n)` and all `n`-bit positive integers `0 < N < 2 ^ n`.
- Formalization-note counterexamples under standard Lean axioms:
  1. `literalPostProcessing_forces_all_x_eq` and `literalPostProcessing_counterexample_three_six`
     (literal asymmetric Eq. 13 rejects every valid factorization of `p = 6` in 3-bit registers).
  2. `unmultiplier_zero_deterministic` and `unmultiplier_zero_omits_nonzero_factor_pair`
     (`p = 0` deterministically outputs all zeros, recovering only `(0, 0)` and omitting `(0, 1)`).
- Asymptotic qubit bounds (`unmultiplierQubits_isBigO_sq`,
  `unmultiplierQubits_clog_isBigO_log_sq`, `unmultiplierQubits_bitLen_isBigO_log_sq`,
  `main.tex:88, 431-436`).
- Concrete non-degenerate witnesses (`unmultiplier_witness_three_six` for Appendix A Fig. 5,
  `n = 3, p = 6`, and `unmultiplier_witness_four_fifteen` for `n = 4, p = 15`).

## Main definitions

- `Papers.arxiv_2510_08027.PassesLiteralPostProcessing`,
  `Papers.arxiv_2510_08027.PassesPostProcessing`: literal and repaired post-processing checks.
- `Papers.arxiv_2510_08027.extractFactorX`,
  `Papers.arxiv_2510_08027.extractFactorPair`: factor extraction from a measurement outcome.

## Main results

- `Papers.arxiv_2510_08027.unmultiplier_sound`,
  `Papers.arxiv_2510_08027.unmultiplier_complete`,
  `Papers.arxiv_2510_08027.unmultiplier_decoded_support_eq`,
  `Papers.arxiv_2510_08027.unmultiplier_recovers_unmul`: factoring correctness.
- `Papers.arxiv_2510_08027.literalPostProcessing_counterexample_three_six`,
  `Papers.arxiv_2510_08027.unmultiplier_zero_omits_nonzero_factor_pair`: formalization-note
  counterexamples.
- `Papers.arxiv_2510_08027.unmultiplierQubits_isBigO_sq`,
  `Papers.arxiv_2510_08027.unmultiplierQubits_clog_isBigO_log_sq`,
  `Papers.arxiv_2510_08027.unmultiplierQubits_bitLen_isBigO_log_sq`: `O((log N)^2)` qubit bound.
- `Papers.arxiv_2510_08027.unmultiplier_witness_three_six`,
  `Papers.arxiv_2510_08027.unmultiplier_witness_four_fifteen`: non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2510_08027

open Cslib Cslib.BitString Cslib.Quantum Asymptotics Filter

/-! ### Classical Post-Processing (Eqs. 11–13), Soundness, and Completeness -/

/-- Literal classical post-processing predicate from `main.tex:420-424` (Eqs. 11–13 verbatim):
`const0 = 0`, `c_{in, x_i} = 0 ∀ i`, and `(x_i = x_j) ∨ (x_i = 0) ∀ i ≠ j`. -/
def PassesLiteralPostProcessing {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) : Prop :=
  msbVal (readConst0 z) = 0 ∧
  (∀ i : Fin n, readCarryIn z i = false) ∧
  (∀ i j : Fin n, i ≠ j → readX z i = readX z j ∨ msbVal (readX z i) = 0)

/-- Repaired symmetric classical post-processing predicate (`main.tex:420-424`, symmetric Eq. 13):
`const0 = 0`, `c_{in, x_i} = 0 ∀ i`, and `(x_i = x_j) ∨ (x_i = 0) ∨ (x_j = 0) ∀ i ≠ j`
(equivalently, all nonzero registers `x_i` agree on a single common factor `x`). -/
def PassesPostProcessing {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) : Prop :=
  msbVal (readConst0 z) = 0 ∧
  (∀ i : Fin n, readCarryIn z i = false) ∧
  (∀ i j : Fin n, i ≠ j →
    readX z i = readX z j ∨ msbVal (readX z i) = 0 ∨ msbVal (readX z j) = 0)

/-- Extract the factor `x` from a measurement outcome `z`: returns the value of the first nonzero
register `x_i`, or `0` if all `x_i` are zero. -/
def extractFactorX {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) : ℕ :=
  match (List.finRange n).find? (fun i ↦ decide (msbVal (readX z i) ≠ 0)) with
  | some i => msbVal (readX z i)
  | none => 0

/-- Extract the decoded factor pair `(x, y)` from a measurement outcome `z`. -/
def extractFactorPair {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) : ℕ × ℕ :=
  (extractFactorX z, msbVal (readY z))

/-- Under `PassesPostProcessing z`, if `x_i` is nonzero then
`extractFactorX z = msbVal (readX z i)`. -/
theorem extractFactorX_eq_of_ne_zero {n : ℕ} {z : Fin (unmultiplierQubits n) → Bool}
    (hpost : PassesPostProcessing z) {i : Fin n} (hi : msbVal (readX z i) ≠ 0) :
    extractFactorX z = msbVal (readX z i) := by
  unfold extractFactorX
  cases hfind : (List.finRange n).find? (fun j ↦ decide (msbVal (readX z j) ≠ 0)) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp [hi] at hnone
  | some j =>
    have hj : msbVal (readX z j) ≠ 0 := by
      have hpred := List.find?_some hfind
      simpa using hpred
    by_cases hji : j = i
    · subst hji; rfl
    · rcases hpost.2.2 j i hji with heq | hj0 | hi0
      · exact congrArg msbVal heq
      · exact absurd hj0 hj
      · exact absurd hi0 hi

/-- `extractFactorX z` is strictly less than `2 ^ n` for every `n` and `z`. -/
theorem extractFactorX_lt {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) :
    extractFactorX z < 2 ^ n := by
  unfold extractFactorX
  cases (List.finRange n).find? (fun j ↦ decide (msbVal (readX z j) ≠ 0)) with
  | none => positivity
  | some j => exact msbVal_lt (readX z j)

/-- **Soundness of the quantum unmultiplier** (`main.tex`, Section 3.6):
for any `p < 2 ^ (2 * n)`, every positive-probability outcome `z` passing `PassesPostProcessing`
decodes to a valid `n`-bit factor pair `(x, y)` with `x < 2 ^ n`, `y < 2 ^ n`, and `x * y = p`. -/
theorem unmultiplier_sound {n p : ℕ} (hp : p < 2 ^ (2 * n))
    {z : Fin (unmultiplierQubits n) → Bool}
    (hpos : 0 < (unmultiplierCircuit n).measure (unmultiplierInit p) z)
    (hpost : PassesPostProcessing z) :
    (extractFactorPair z).1 < 2 ^ n ∧
    (extractFactorPair z).2 < 2 ^ n ∧
    (extractFactorPair z).1 * (extractFactorPair z).2 = p := by
  obtain ⟨hyqfb, hsum⟩ := (unmultiplierCircuit_measure_pos_iff hp z).mp hpos
  refine ⟨extractFactorX_lt z, msbVal_lt (readY z), ?_⟩
  simp only [extractFactorPair]
  have hterm : ∀ i : Fin n,
      2 ^ (n - 1 - i.val) * (msbVal (readX z i) + (readCarryIn z i).toNat) =
      extractFactorX z * ((readY z i).toNat * 2 ^ (n - 1 - i.val)) := by
    intro i
    rw [hpost.2.1 i, Bool.toNat_false, add_zero, hyqfb i]
    by_cases hxi : msbVal (readX z i) = 0
    · simp [hxi]
    · have hex := extractFactorX_eq_of_ne_zero hpost hxi
      simp only [ne_eq, hxi, not_false_eq_true, decide_true, Bool.toNat_true, one_mul, hex]
      ring
  rw [hpost.1, add_zero] at hsum
  calc extractFactorX z * msbVal (readY z)
      = extractFactorX z * ∑ i : Fin n, (readY z i).toNat * 2 ^ (n - 1 - i.val) := by
          rw [msbVal_eq_sum]
    _ = ∑ i : Fin n, extractFactorX z * ((readY z i).toNat * 2 ^ (n - 1 - i.val)) := by
          rw [Finset.mul_sum]
    _ = ∑ i : Fin n, 2 ^ (n - 1 - i.val) * (msbVal (readX z i) + (readCarryIn z i).toNat) := by
          exact Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
    _ = p := hsum

/-- **Completeness of the quantum unmultiplier** (`main.tex`, Section 3.6):
for any `0 < p < 2 ^ (2 * n)` and any factor pair `(x, y)` with `x < 2 ^ n`, `y < 2 ^ n`, and
`x * y = p`, there exists a unique measurement outcome `z` with strictly positive probability that
passes `PassesPostProcessing` and decodes to `(x, y)`. -/
theorem unmultiplier_complete {n p x y : ℕ} (hp0 : 0 < p) (hp : p < 2 ^ (2 * n))
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hxy : x * y = p) :
    ∃! z : Fin (unmultiplierQubits n) → Bool,
      0 < (unmultiplierCircuit n).measure (unmultiplierInit p) z ∧
      PassesPostProcessing z ∧
      extractFactorPair z = (x, y) := by
  have hxpos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hxy; omega
  have hypos : 0 < y := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hxy; omega
  let yBits : BitString n := natToMsbBits n y
  let xBits : Fin n → BitString n :=
    fun i ↦ if yBits i then natToMsbBits n x else fun _ ↦ false
  let z0 : Fin (unmultiplierQubits n) → Bool :=
    unmultPack (fun _ ↦ false) xBits yBits
  have hreadC : ∀ i : Fin n, readCarryIn z0 i = false := fun i ↦ readCarryIn_unmultPack ..
  have hreadConst : readConst0 z0 = fun _ ↦ false := readConst0_unmultPack ..
  have hreadX : ∀ i : Fin n, readX z0 i = xBits i := fun i ↦ readX_unmultPack ..
  have hreadY : readY z0 = yBits := readY_unmultPack ..
  have hpost0 : PassesPostProcessing z0 := by
    refine ⟨by rw [hreadConst, msbVal_false], hreadC, fun i j _ ↦ ?_⟩
    rw [hreadX i, hreadX j]
    dsimp only [xBits]
    cases yBits i <;> cases yBits j <;> simp
  have hpos0 : 0 < (unmultiplierCircuit n).measure (unmultiplierInit p) z0 := by
    rw [unmultiplierCircuit_measure_pos_iff hp]
    constructor
    · intro i
      rw [hreadY, hreadX i]
      dsimp only [xBits]
      by_cases hbi : yBits i = true
      · simp [hbi, msbVal_natToMsbBits_of_lt hx, hxpos.ne']
      · simp [hbi]
    · rw [hreadConst, msbVal_false, add_zero]
      have hterm : ∀ i : Fin n,
          2 ^ (n - 1 - i.val) * (msbVal (readX z0 i) + (readCarryIn z0 i).toNat) =
          x * ((yBits i).toNat * 2 ^ (n - 1 - i.val)) := by
        intro i
        rw [hreadC i, hreadX i, Bool.toNat_false, add_zero]
        dsimp only [xBits]
        cases hbi : yBits i
        · simp
        · simp only [↓reduceIte, msbVal_natToMsbBits_of_lt hx, Bool.toNat_true, one_mul]
          ring
      calc ∑ i : Fin n, 2 ^ (n - 1 - i.val) * (msbVal (readX z0 i) + (readCarryIn z0 i).toNat)
          = ∑ i : Fin n, x * ((yBits i).toNat * 2 ^ (n - 1 - i.val)) :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = x * ∑ i : Fin n, (yBits i).toNat * 2 ^ (n - 1 - i.val) := (Finset.mul_sum ..).symm
        _ = x * msbVal yBits := by rw [msbVal_eq_sum]
        _ = x * y := by rw [msbVal_natToMsbBits_of_lt hy]
        _ = p := hxy
  have hpair0 : extractFactorPair z0 = (x, y) := by
    have hex_i : ∃ i : Fin n, yBits i = true := by
      by_contra hnone
      push Not at hnone
      have hy0 : yBits = fun _ ↦ false := funext fun i ↦ by
        cases h : yBits i
        · rfl
        · exact absurd h (hnone i)
      have hv := congrArg msbVal hy0
      rw [msbVal_natToMsbBits_of_lt hy, msbVal_false] at hv
      omega
    obtain ⟨i0, hi0⟩ := hex_i
    have hxi0 : msbVal (readX z0 i0) ≠ 0 := by
      rw [hreadX i0]
      simp [xBits, hi0, msbVal_natToMsbBits_of_lt hx, hxpos.ne']
    have hx_eq : extractFactorX z0 = x := by
      rw [extractFactorX_eq_of_ne_zero hpost0 hxi0, hreadX i0]
      simp [xBits, hi0, msbVal_natToMsbBits_of_lt hx]
    have hy_eq : msbVal (readY z0) = y := by
      rw [hreadY, msbVal_natToMsbBits_of_lt hy]
    exact Prod.ext hx_eq hy_eq
  refine ⟨z0, ⟨hpos0, hpost0, hpair0⟩, ?_⟩
  rintro z ⟨hpos, hpost, hpair⟩
  obtain ⟨hyqfb, _⟩ := (unmultiplierCircuit_measure_pos_iff hp z).mp hpos
  have hy_eq : readY z = yBits := by
    apply msbVal_injective
    rw [msbVal_natToMsbBits_of_lt hy]
    exact (Prod.mk.inj hpair).2
  have hx_eq : readX z = xBits := by
    funext i
    have hyi := hyqfb i
    rw [hy_eq] at hyi
    dsimp only [xBits]
    cases hybi : yBits i
    · rw [hybi] at hyi
      have h0 : msbVal (readX z i) = 0 := by
        by_contra hne
        simp [hne] at hyi
      exact (msbVal_eq_zero_iff _).mp h0
    · rw [hybi] at hyi
      have hne : msbVal (readX z i) ≠ 0 := by
        intro h0; simp [h0] at hyi
      have hval : msbVal (readX z i) = x := by
        rw [← extractFactorX_eq_of_ne_zero hpost hne]
        exact (Prod.mk.inj hpair).1
      exact msbVal_injective (hval.trans (msbVal_natToMsbBits_of_lt hx).symm)
  have hp_eq : readP z = fun _ ↦ false := by
    funext k
    by_cases hkn : k.val < n
    · rw [← readCarryIn_eq_readP z ⟨k.val, hkn⟩]
      exact hpost.2.1 ⟨k.val, hkn⟩
    · have hconst0 : readConst0 z = fun _ ↦ false := (msbVal_eq_zero_iff _).mp hpost.1
      have h := congrFun hconst0 ⟨k.val - n, by omega⟩
      rw [readConst0_eq_readP] at h
      have hk : (⟨n + (k.val - n), by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp; omega)
      simpa [hk] using h
  rw [← unmultPack_unpack z, hp_eq, hx_eq, hy_eq]

/-- **Exact factor-set characterization for `0 < p < 2 ^ (2 * n)`** (`main.tex`, Section 3.6):
the set of decoded factor pairs from positive-probability outcomes passing `PassesPostProcessing`
equals `{(x, y) | x < 2 ^ n ∧ y < 2 ^ n ∧ x * y = p}`. -/
theorem unmultiplier_decoded_support_eq {n p : ℕ} (hp0 : 0 < p) (hp : p < 2 ^ (2 * n)) :
    {q : ℕ × ℕ | ∃ z : Fin (unmultiplierQubits n) → Bool,
        0 < (unmultiplierCircuit n).measure (unmultiplierInit p) z ∧
        PassesPostProcessing z ∧ extractFactorPair z = q} =
    {q : ℕ × ℕ | q.1 < 2 ^ n ∧ q.2 < 2 ^ n ∧ q.1 * q.2 = p} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hpos, hpost, hpair⟩
    have hs := unmultiplier_sound hp hpos hpost
    rwa [hpair] at hs
  · rintro ⟨hx, hy, hxy⟩
    obtain ⟨z, hz, _⟩ := unmultiplier_complete hp0 hp hx hy hxy
    exact ⟨z, hz⟩

/-- **Complete factoring of any `n`-bit positive integer `N < 2 ^ n`** (`main.tex`, Sec. 3.6):
when `0 < N < 2 ^ n`, every factor pair of `N` fits in `n`-bit registers, so the `n`-bit quantum
unmultiplier with repaired post-processing recovers the entire unmultiplication set `unmul N`. -/
theorem unmultiplier_recovers_unmul {n N : ℕ} (hN0 : 0 < N) (hN : N < 2 ^ n) :
    {q : ℕ × ℕ | ∃ z : Fin (unmultiplierQubits n) → Bool,
        0 < (unmultiplierCircuit n).measure (unmultiplierInit N) z ∧
        PassesPostProcessing z ∧ extractFactorPair z = q} = unmul N := by
  have hN2 : N < 2 ^ (2 * n) := by
    have hpow : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [unmultiplier_decoded_support_eq hN0 hN2]
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, mem_unmul]
  constructor
  · exact fun h ↦ h.2.2
  · intro hxy
    have hxpos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hxy; omega
    have hypos : 0 < y := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hxy; omega
    have hxle : x ≤ N := by nlinarith
    have hyle : y ≤ N := by nlinarith
    exact ⟨by omega, by omega, hxy⟩

/-! ### Formalization Notes: Literal Eq. (13) and `p = 0` Discrepancies -/

/-- Under the literal asymmetric post-processing condition Eq. (13) (`main.tex:423`,
`(x_i = x_j) ∨ (x_i = 0) ∀ i ≠ j`), all `n` factor registers `x_i` are forced to be equal
whenever `n ≥ 2`. -/
theorem literalPostProcessing_forces_all_x_eq {n : ℕ} {z : Fin (unmultiplierQubits n) → Bool}
    (hlit : PassesLiteralPostProcessing z) (i j : Fin n) :
    readX z i = readX z j := by
  by_cases hji : i = j
  · subst hji; rfl
  · rcases hlit.2.2 i j hji with heq | hi0
    · exact heq
    · rcases hlit.2.2 j i (Ne.symm hji) with heq' | hj0
      · exact heq'.symm
      · rw [(msbVal_eq_zero_iff _).mp hi0, (msbVal_eq_zero_iff _).mp hj0]

/-- Counterexample to literal Eq. (13) (`main.tex:423`) on the paper's own running example
`n = 3, p = 6` (Appendix A, Fig. `fig:UnmultQCircuit`, `main.tex:410, 505`):
no positive-probability measurement outcome of `unmultiplierCircuit 3` started on `p = 6` satisfies
`PassesLiteralPostProcessing`, because `PassesLiteralPostProcessing` forces all `x_i` to be equal,
which forces `7 ∣ 6`, a contradiction. -/
theorem literalPostProcessing_counterexample_three_six :
    ¬∃ z : Fin (unmultiplierQubits 3) → Bool,
      0 < (unmultiplierCircuit 3).measure (unmultiplierInit 6) z ∧
      PassesLiteralPostProcessing z := by
  rintro ⟨z, hpos, hlit⟩
  have hlt : 6 < 2 ^ (2 * 3) := by norm_num
  obtain ⟨_, hsum⟩ := (unmultiplierCircuit_measure_pos_iff hlt z).mp hpos
  rw [hlit.1, add_zero] at hsum
  have hall : ∀ i : Fin 3, readX z i = readX z 0 := fun i ↦
    literalPostProcessing_forces_all_x_eq hlit i 0
  have hcarry : ∀ i : Fin 3, readCarryIn z i = false := hlit.2.1
  simp only [Fin.sum_univ_three, hcarry, Bool.toNat_false, add_zero, hall] at hsum
  set x0 := msbVal (readX z 0)
  norm_num at hsum
  omega

/-- For input product `p = 0`, the `n`-bit quantum unmultiplier deterministically outputs the
all-zero basis state with probability `1`. -/
theorem unmultiplier_zero_deterministic (n : ℕ) :
    (unmultiplierCircuit n).run (unmultiplierInit 0) = ket (fun _ ↦ false) := by
  ext z
  have h0 : unmultiplierInit (n := n) 0 =
      unmultPack (fun _ ↦ false) (fun _ _ ↦ false) (fun _ ↦ false) := by
    rw [unmultiplierInit_zero, unmultPack_false]
  rw [h0, unmultiplierCircuit_run_apply, ket_apply, msbVal_false]
  have hiff :
      ((∀ i : Fin n, readY z i = decide (msbVal (readX z i) ≠ 0)) ∧
        (∑ i : Fin n, 2 ^ (n - 1 - i.val) *
          (msbVal (readX z i) + (readCarryIn z i).toNat)) +
          msbVal (readConst0 z) = 0) ↔
      z = fun _ ↦ false := by
    constructor
    · rintro ⟨hy, hsum⟩
      have hconst : msbVal (readConst0 z) = 0 := by omega
      have hsum0 : ∑ i : Fin n, 2 ^ (n - 1 - i.val) *
          (msbVal (readX z i) + (readCarryIn z i).toNat) = 0 := by omega
      have hterm0 : ∀ i : Fin n, msbVal (readX z i) = 0 ∧ readCarryIn z i = false := by
        intro i
        have hle : 2 ^ (n - 1 - i.val) * (msbVal (readX z i) + (readCarryIn z i).toNat) ≤ 0 := by
          rw [← hsum0]
          exact Finset.single_le_sum (f := fun j : Fin n ↦
            2 ^ (n - 1 - j.val) * (msbVal (readX z j) + (readCarryIn z j).toNat))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hpos : 0 < 2 ^ (n - 1 - i.val) := by positivity
        have hadd : msbVal (readX z i) + (readCarryIn z i).toNat = 0 := by nlinarith
        refine ⟨by omega, ?_⟩
        cases hc : readCarryIn z i
        · rfl
        · simp [hc] at hadd
      rw [← unmultPack_unpack z]
      have hp0 : readP z = fun _ ↦ false := by
        funext k
        by_cases hkn : k.val < n
        · rw [← readCarryIn_eq_readP z ⟨k.val, hkn⟩]
          exact (hterm0 ⟨k.val, hkn⟩).2
        · have hc0 := (msbVal_eq_zero_iff _).mp hconst
          have h := congrFun hc0 ⟨k.val - n, by omega⟩
          rw [readConst0_eq_readP] at h
          have hk : (⟨n + (k.val - n), by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp; omega)
          simpa [hk] using h
      have hx0 : readX z = fun _ _ ↦ false := funext fun i ↦ (msbVal_eq_zero_iff _).mp (hterm0 i).1
      have hy0 : readY z = fun _ ↦ false := funext fun i ↦ by
        rw [hy i, (hterm0 i).1]; simp
      rw [hp0, hx0, hy0, unmultPack_false]
    · rintro rfl
      refine ⟨fun i ↦ by simp, ?_⟩
      simp
  by_cases hz : z = fun _ ↦ false
  · rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz]
    subst hz
    simp
  · rw [ite_eq_right (fun h ↦ hz (hiff.mp h)), ite_eq_right hz]

/-- Zero-product edge case (`main.tex:428-429`): for any `n ≥ 1` and `p = 0`, the valid `n`-bit
factor pair `(0, 1)` (`0 * 1 = 0`) is NOT produced by any positive-probability measurement outcome
of `unmultiplierCircuit n` (which produces only `(0, 0)`). -/
theorem unmultiplier_zero_omits_nonzero_factor_pair {n : ℕ} (hn : 1 ≤ n) :
    (0 < 2 ^ n ∧ 1 < 2 ^ n ∧ 0 * 1 = 0) ∧
    ¬∃ z : Fin (unmultiplierQubits n) → Bool,
      0 < (unmultiplierCircuit n).measure (unmultiplierInit 0) z ∧
      extractFactorPair z = (0, 1) := by
  refine ⟨⟨by positivity, Nat.one_lt_two_pow (by omega), by norm_num⟩, ?_⟩
  rintro ⟨z, hpos, hpair⟩
  rw [Circuit.measure_apply, unmultiplier_zero_deterministic, ket_apply] at hpos
  have hz : z = fun _ ↦ false := by
    by_contra hne
    rw [ite_eq_right hne] at hpos
    simp at hpos
  subst hz
  have hy0 : (extractFactorPair (fun _ : Fin (unmultiplierQubits n) ↦ false)).2 = 0 := by
    simp [extractFactorPair]
  rw [hpair] at hy0
  exact Nat.one_ne_zero hy0

/-! ### Section 3.6 & Abstract: Qubit Complexity `O((log N) ^ 2)` -/

/-- Exact asymptotic qubit complexity in bit width `n`:
`n ^ 2 + 3 * n = O(n ^ 2)` (`main.tex:433`). -/
theorem unmultiplierQubits_isBigO_sq :
    (fun n : ℕ ↦ (unmultiplierQubits n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [unmultiplierQubits_formula, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 + 3 * (n : ℝ)),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
  nlinarith

/-- Qubit complexity in the input integer `N` with `n = ⌈log₂ N⌉` (`Nat.clog 2 N`):
`unmultiplierQubits (Nat.clog 2 N) = O((log N) ^ 2)` (`main.tex:88, 433-435`). -/
theorem unmultiplierQubits_clog_isBigO_log_sq :
    (fun N : ℕ ↦ (unmultiplierQubits (Nat.clog 2 N) : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨16 / (Real.log 2) ^ 2, Filter.eventually_atTop.mpr ⟨4, fun N hN ↦ ?_⟩⟩
  have hNreal : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hclog_le : (Nat.clog 2 N : ℝ) ≤ 2 * (Real.log (N : ℝ) / Real.log 2) := by
    have hlog_nat : Nat.clog 2 N ≤ Nat.log 2 N + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr
        (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) N))
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog_bound : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h
    have hlog_div : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr hlog_bound
    have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr (by linarith)
    have hcast : (Nat.clog 2 N : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by exact_mod_cast hlog_nat
    linarith
  have hclog_ge1 : (1 : ℝ) ≤ (Nat.clog 2 N : ℝ) := by
    have h1 : 1 ≤ Nat.clog 2 N := by
      have hlt : 2 ^ 0 < N := by omega
      have hpos : 0 < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hlt
      omega
    exact_mod_cast h1
  set c : ℝ := (Nat.clog 2 N : ℝ)
  have hq : (unmultiplierQubits (Nat.clog 2 N) : ℝ) ≤ 4 * c ^ 2 := by
    simp only [unmultiplierQubits_formula, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  have hcsq : c ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
    have h0 : 0 ≤ c := by positivity
    have hsq := mul_self_le_mul_self h0 hclog_le
    calc c ^ 2 = c * c := sq c
      _ ≤ (2 * (Real.log (N : ℝ) / Real.log 2)) * (2 * (Real.log (N : ℝ) / Real.log 2)) := hsq
      _ = 4 * (Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (unmultiplierQubits (Nat.clog 2 N) : ℝ) ≤ 4 * c ^ 2 := hq
    _ ≤ 4 * (4 * (Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2) := by linarith
    _ = 16 / (Real.log 2) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by ring

/-- Qubit complexity for the bit-length width `n = Nat.log 2 N + 1` (for which `N < 2 ^ n` holds
for all `N ≥ 1`, including powers of two): `unmultiplierQubits (Nat.log 2 N + 1) = O((log N)^2)`. -/
theorem unmultiplierQubits_bitLen_isBigO_log_sq :
    (fun N : ℕ ↦ (unmultiplierQubits (Nat.log 2 N + 1) : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨16 / (Real.log 2) ^ 2, Filter.eventually_atTop.mpr ⟨4, fun N hN ↦ ?_⟩⟩
  have hNreal : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog_bound : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have hlog_div : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog_bound
  have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by linarith)
  set c : ℝ := ((Nat.log 2 N + 1 : ℕ) : ℝ)
  have hc_le : c ≤ 2 * (Real.log (N : ℝ) / Real.log 2) := by
    simp only [c, Nat.cast_add, Nat.cast_one]
    linarith
  have hc_ge1 : (1 : ℝ) ≤ c := by
    simp only [c, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hq : (unmultiplierQubits (Nat.log 2 N + 1) : ℝ) ≤ 4 * c ^ 2 := by
    have hqeq : (unmultiplierQubits (Nat.log 2 N + 1) : ℝ) = c ^ 2 + 3 * c := by
      simp [unmultiplierQubits_formula, c]
    rw [hqeq]
    nlinarith [hc_ge1]
  have hcsq : c ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
    have h0 : 0 ≤ c := by positivity
    have hsq := mul_self_le_mul_self h0 hc_le
    calc c ^ 2 = c * c := sq c
      _ ≤ (2 * (Real.log (N : ℝ) / Real.log 2)) * (2 * (Real.log (N : ℝ) / Real.log 2)) := hsq
      _ = 4 * (Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (unmultiplierQubits (Nat.log 2 N + 1) : ℝ) ≤ 4 * c ^ 2 := hq
    _ ≤ 4 * (4 * (Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2) := by linarith
    _ = 16 / (Real.log 2) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by ring

/-! ### Concrete Non-Degenerate Witnesses (Appendix A, Fig. `fig:UnmultQCircuit`) -/

/-- Concrete witness for the 3-bit quantum unmultiplier on `p = 6` (`000110₂`, `main.tex:410, 505`):
the circuit uses `18 = 3 ^ 2 + 3 * 3` qubits, recovers the exact factor set
`{(1, 6), (2, 3), (3, 2), (6, 1)}`, and produces `(2, 3)` with strictly positive probability. -/
theorem unmultiplier_witness_three_six :
    unmultiplierQubits 3 = 18 ∧
    {q : ℕ × ℕ | ∃ z : Fin (unmultiplierQubits 3) → Bool,
        0 < (unmultiplierCircuit 3).measure (unmultiplierInit 6) z ∧
        PassesPostProcessing z ∧ extractFactorPair z = q} =
      {(1, 6), (2, 3), (3, 2), (6, 1)} ∧
    ∃ z : Fin (unmultiplierQubits 3) → Bool,
      0 < (unmultiplierCircuit 3).measure (unmultiplierInit 6) z ∧
      PassesPostProcessing z ∧ extractFactorPair z = (2, 3) := by
  have hset : {q : ℕ × ℕ | ∃ z : Fin (unmultiplierQubits 3) → Bool,
      0 < (unmultiplierCircuit 3).measure (unmultiplierInit 6) z ∧
      PassesPostProcessing z ∧ extractFactorPair z = q} =
      ({(1, 6), (2, 3), (3, 2), (6, 1)} : Set (ℕ × ℕ)) := by
    rw [unmultiplier_recovers_unmul (by norm_num) (by norm_num), unmul_six]
  refine ⟨by rw [unmultiplierQubits_formula]; norm_num, hset, ?_⟩
  have hmem : (2, 3) ∈ ({(1, 6), (2, 3), (3, 2), (6, 1)} : Set (ℕ × ℕ)) := by simp
  rw [← hset] at hmem
  exact hmem

/-- Concrete non-degenerate witness for the 4-bit quantum unmultiplier on `p = 15` (`main.tex:428`,
`p ∈ [0, 16[`): uses `28` qubits and produces the nontrivial factorization `(3, 5)` with strictly
positive probability. -/
theorem unmultiplier_witness_four_fifteen :
    unmultiplierQubits 4 = 28 ∧
    ∃ z : Fin (unmultiplierQubits 4) → Bool,
      0 < (unmultiplierCircuit 4).measure (unmultiplierInit 15) z ∧
      PassesPostProcessing z ∧ extractFactorPair z = (3, 5) := by
  refine ⟨by rw [unmultiplierQubits_formula]; norm_num, ?_⟩
  obtain ⟨z, hz, _⟩ := unmultiplier_complete (n := 4) (p := 15) (x := 3) (y := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨z, hz⟩

end Papers.arxiv_2510_08027
