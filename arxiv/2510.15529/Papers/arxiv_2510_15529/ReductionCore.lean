module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.Defs
public import CslibFrontier.Computability.Complexity.FineGrained
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Weight Block Reduction Core (Section 4.1)

Core definitions, encodings, constant-weight parameter selection, multi-tape Turing machine
polynomial-time computability (`CslibFrontier`), and size bounds for the fine-grained reduction
from `(q, K)`-CNF SAT to binary-alphabet Hamming CSP in Section 4.1 of Cudby and Strelchuk
(*Parameterized quantum algorithms for closest string problems*, `arXiv:2510.15529`,
`main.tex:423-444`).

## Main definitions

* `Papers.arxiv_2510_15529.ValidQCNF` / `ValidQCNFSat` / `encValidQCNF`: valid `(q, K)`-CNF
  formulas on `N` `q`-ary variables and `M` clauses, their satisfiability language, and their
  canonical binary encoding.
* `Papers.arxiv_2510_15529.ValidBinaryCSP` / `ValidBinaryCSPSat` / `encValidBinaryCSP`: binary
  Hamming CSP instances `(n, d, S)` and their canonical encoding.
* `Papers.arxiv_2510_15529.BasicQSETH`: **Conjecture (`Basic (q, K)-CNF SAT QSETH`,
  `main.tex:434-436`)**, stated strictly as a `Prop` hypothesis (zero axioms) over
  `DecidableInQuantumTimeO`.
* `Papers.arxiv_2510_15529.redValid`: constant-weight block reduction mapping `ValidQCNF q K`
  to `ValidBinaryCSP`.

## Main results

* `Papers.arxiv_2510_15529.mem_validBinaryCSPSat_iff_hasHammingClosestString`: exact 1:1 match
  between `ValidBinaryCSPSat` and `HasHammingClosestString`.
* `Papers.arxiv_2510_15529.exists_cw_params`: constant-weight block parameter selection
  `q ^ B ≤ Nat.choose (2 * h) h` with rate `(1 - ε) * (2 * h) ≤ (1 - 3 * ε / 4) * B * log₂ q`.
* `Papers.arxiv_2510_15529.computableInPolyTime_redValid`: genuine multi-tape TM polynomial-time
  computability of `redValid`.
-/

public section

namespace Papers.arxiv_2510_15529

open Finset Cslib.Complexity Turing.MultiTapeTM

/-! ### `(q, K)`-CNF SAT and Binary Hamming CSP Languages (`main.tex:423-442`) -/

/-- A raw `(q, K)`-CNF instance `(N, clauses)`, where each clause is a list of pairs `(var, val)`
representing the disjunction `⋁_{(v, a) ∈ C} (x_v ≠ a)`. When `q = 2`, `(v, 0)` is the positive
literal `x_v = 1` and `(v, 1)` is the negative literal `x_v = 0`. -/
abbrev QCNFInstance : Type := ℕ × List (List (ℕ × ℕ))

/-- Canonical binary encoding of `QCNFInstance`. -/
def encQCNF : QCNFInstance ↪ List Bool :=
  encPair encUnary (encList (encList (encPair encUnary encUnary)))

/-- Validity predicate for a `(q, K)`-CNF instance: every clause has at most `K` literals, every
variable index is `< N`, and every forbidden value is `< q`. -/
def IsValidQCNF (q K : ℕ) (φ : QCNFInstance) : Prop :=
  ∀ C ∈ φ.2, C.length ≤ K ∧ ∀ lit ∈ C, lit.1 < φ.1 ∧ lit.2 < q

/-- Characterization of `IsValidQCNF`. -/
theorem isValidQCNF_iff {q K : ℕ} {φ : QCNFInstance} :
    IsValidQCNF q K φ ↔
      ∀ C ∈ φ.2, C.length ≤ K ∧ ∀ lit ∈ C, lit.1 < φ.1 ∧ lit.2 < q := by
  rfl

/-- A `q`-ary assignment `x : Fin N → Fin q` satisfies a raw `(q, K)`-CNF instance `φ` if every
clause `C ∈ φ.2` has at least one literal `(v, a)` with `x v ≠ a`. -/
def QCNFHasSat (q : ℕ) (φ : QCNFInstance) : Prop :=
  ∃ x : Fin φ.1 → Fin q, ∀ C ∈ φ.2, ∃ lit ∈ C, ∃ h : lit.1 < φ.1, (x ⟨lit.1, h⟩).1 ≠ lit.2

/-- Characterization of `QCNFHasSat`. -/
theorem qcnfHasSat_iff {q : ℕ} {φ : QCNFInstance} :
    QCNFHasSat q φ ↔
      ∃ x : Fin φ.1 → Fin q,
        ∀ C ∈ φ.2, ∃ lit ∈ C, ∃ h : lit.1 < φ.1, (x ⟨lit.1, h⟩).1 ≠ lit.2 := by
  rfl

/-- A valid `(q, K)`-CNF formula on `numVars` variables and `clauses.length` clauses
(`main.tex:424, 434-436`). -/
@[ext]
structure ValidQCNF (q K : ℕ) where
  /-- Number of `q`-ary variables `N`. -/
  numVars : ℕ
  /-- List of `M` clauses of width at most `K`. -/
  clauses : List (List (ℕ × ℕ))
  /-- All clauses have width `≤ K`, variable indices `< numVars`, and values `< q`. -/
  valid : IsValidQCNF q K (numVars, clauses)

/-- Canonical encoding of `ValidQCNF q K` via `encQCNF`. -/
def encValidQCNF (q K : ℕ) : ValidQCNF q K ↪ List Bool :=
  ⟨fun φ => encQCNF (φ.numVars, φ.clauses), by
    intro φ₁ φ₂ h
    have hp := encQCNF.injective h
    exact ValidQCNF.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- Satisfiability language of valid `(q, K)`-CNF formulas. -/
def ValidQCNFSat (q K : ℕ) : Set (ValidQCNF q K) :=
  {φ | QCNFHasSat q (φ.numVars, φ.clauses)}

/-- Membership characterization for `ValidQCNFSat`. -/
theorem mem_validQCNFSat_iff {q K : ℕ} {φ : ValidQCNF q K} :
    φ ∈ ValidQCNFSat q K ↔ QCNFHasSat q (φ.numVars, φ.clauses) := by
  rfl

/-- Hamming distance between two bit lists of equal length. -/
def listHammingDist (a b : List Bool) : ℕ :=
  (List.zipWith (· != ·) a b).count true

/-- Equation lemma for `listHammingDist`. -/
theorem listHammingDist_eq (a b : List Bool) :
    listHammingDist a b = (List.zipWith (· != ·) a b).count true := by
  rfl

/-- A valid binary-alphabet Hamming CSP instance `(strLen, threshold, strings)` where every string
in `strings` has length `strLen` (`main.tex:425, 430, 441`). -/
@[ext]
structure ValidBinaryCSP where
  /-- Common length `n` of all input bit strings. -/
  strLen : ℕ
  /-- Hamming distance threshold `d`. -/
  threshold : ℕ
  /-- List of `k` input bit strings. -/
  strings : List (List Bool)
  /-- Every input string has length `strLen`. -/
  len_eq : ∀ s ∈ strings, s.length = strLen

/-- Canonical binary encoding of raw binary CSP triples. -/
def encBinaryCSPRaw : (ℕ × ℕ × List (List Bool)) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList encBits))

/-- Canonical encoding of `ValidBinaryCSP`. -/
def encValidBinaryCSP : ValidBinaryCSP ↪ List Bool :=
  ⟨fun I => encBinaryCSPRaw (I.strLen, I.threshold, I.strings), by
    intro I₁ I₂ h
    have hp := encBinaryCSPRaw.injective h
    exact ValidBinaryCSP.ext (congrArg Prod.fst hp) (congrArg (Prod.fst ∘ Prod.snd) hp)
      (congrArg (Prod.snd ∘ Prod.snd) hp)⟩

/-- Solvability language of valid binary Hamming CSP instances. -/
def ValidBinaryCSPSat : Set ValidBinaryCSP :=
  {I | ∃ sHat : List Bool, sHat.length = I.strLen ∧
    ∀ s ∈ I.strings, listHammingDist sHat s ≤ I.threshold}

/-- Membership characterization for `ValidBinaryCSPSat`. -/
theorem mem_validBinaryCSPSat_iff {I : ValidBinaryCSP} :
    I ∈ ValidBinaryCSPSat ↔
      ∃ sHat : List Bool, sHat.length = I.strLen ∧
        ∀ s ∈ I.strings, listHammingDist sHat s ≤ I.threshold := by
  rfl

/-- Exact equivalence between `listHammingDist` on equal-length bit lists and `hammingDist` on
`Fin n → Bool`. -/
theorem listHammingDist_ofFn {n : ℕ} (a b : Fin n → Bool) :
    listHammingDist (List.ofFn a) (List.ofFn b) = hammingDist a b := by
  unfold listHammingDist hammingDist
  have hzip : List.zipWith (· != ·) (List.ofFn a) (List.ofFn b) =
      List.ofFn fun i : Fin n => (a i != b i) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp
  rw [hzip, List.count_eq_countP, List.countP_ofFn]
  simp [bne_iff_ne]

/-- `ValidBinaryCSPSat` matches `HasHammingClosestString` (`Defs.lean`) 1-to-1. -/
theorem mem_validBinaryCSPSat_iff_hasHammingClosestString {k n : ℕ}
    (S : Fin k → Fin n → Bool) (d : ℕ) :
    (⟨n, d, List.ofFn fun i => List.ofFn (S i), by
      intro s hs; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs; simp⟩ : ValidBinaryCSP) ∈
        ValidBinaryCSPSat ↔
      HasHammingClosestString S d := by
  constructor
  · rintro ⟨sHat, hlen, hdist⟩
    dsimp only at hlen hdist
    refine hasHammingClosestString_iff.mpr ⟨fun j => sHat[j.1]'(by omega),
      isHammingClosestString_iff.mpr fun i => ?_⟩
    have hs_eq : List.ofFn (fun j : Fin n => sHat[j.1]'(by omega)) = sHat := by
      refine List.ext_getElem (by simp [hlen]) fun m hm1 hm2 => by simp
    rw [← listHammingDist_ofFn, hs_eq]
    exact hdist (List.ofFn (S i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h
    obtain ⟨sHat, hsHat⟩ := hasHammingClosestString_iff.mp h
    refine ⟨List.ofFn sHat, by simp, fun s hs => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    rw [listHammingDist_ofFn]
    exact isHammingClosestString_iff.mp hsHat i

/-- **Conjecture (`Basic (q, K)-CNF SAT QSETH`, Buhrman et al. 2021, `main.tex:434-436`)**:
No uniform quantum circuit family decides `(q, K)`-CNF SAT on `N` variables and `M` clauses in
time `O(q^{(N / 2)(1 - δ)} · poly(M))` for any `δ > 0`. Stated strictly as a `Prop` hypothesis
with zero axioms. -/
def BasicQSETH (q K : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ e : ℕ,
    ¬DecidableInQuantumTimeO (ValidQCNFSat q K) (encValidQCNF q K)
      fun φ => (q : ℝ) ^ (((φ.numVars : ℝ) / 2) * (1 - δ)) *
        ((φ.clauses.length + 1 : ℕ) : ℝ) ^ e

/-- Characterization of `BasicQSETH`. -/
theorem basicQSETH_iff {q K : ℕ} :
    BasicQSETH q K ↔
      ∀ δ : ℝ, 0 < δ → ∀ e : ℕ,
        ¬DecidableInQuantumTimeO (ValidQCNFSat q K) (encValidQCNF q K)
          fun φ => (q : ℝ) ^ (((φ.numVars : ℝ) / 2) * (1 - δ)) *
            ((φ.clauses.length + 1 : ℕ) : ℝ) ^ e := by
  rfl

/-! ### Constant-Weight Code Parameter Selection and Bit-String Enumeration -/

/-- Central binomial lower bound `4 ^ h ≤ (2 * h + 1) * Nat.choose (2 * h) h`. -/
private theorem four_pow_le_mul_centralBinom (h : ℕ) :
    4 ^ h ≤ (2 * h + 1) * Nat.choose (2 * h) h := by
  have hsum : ∑ j ∈ range (2 * h + 1), Nat.choose (2 * h) j = 2 ^ (2 * h) :=
    Nat.sum_range_choose (2 * h)
  have hle : ∑ j ∈ range (2 * h + 1), Nat.choose (2 * h) j ≤
      ∑ _j ∈ range (2 * h + 1), Nat.choose (2 * h) h :=
    sum_le_sum fun j _ => by
      have := Nat.choose_le_middle j (2 * h)
      simpa [Nat.mul_div_right h (by norm_num : 0 < 2)] using this
  have h4 : 4 ^ h = 2 ^ (2 * h) := by
    rw [pow_mul]; norm_num
  rw [h4, ← hsum]
  calc ∑ j ∈ range (2 * h + 1), Nat.choose (2 * h) j
      ≤ ∑ _j ∈ range (2 * h + 1), Nat.choose (2 * h) h := hle
    _ = (2 * h + 1) * Nat.choose (2 * h) h := by rw [sum_const, card_range, smul_eq_mul]

/-- Existence of constant-weight block-encoding parameters `B ≥ 1`, `h ≥ 1` (`L = 2 h`) such that
`q ^ B ≤ Nat.choose (2 * h) h` and `(1 - ε) * (2 * h) ≤ (1 - 3 * ε / 4) * B * log₂ q`. -/
theorem exists_cw_params {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ B h : ℕ, 1 ≤ B ∧ 1 ≤ h ∧ q ^ B ≤ Nat.choose (2 * h) h ∧
      (1 - ε) * ((2 * h : ℕ) : ℝ) ≤ (1 - 3 * ε / 4) * (B : ℝ) * Real.logb 2 (q : ℝ) := by
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_ge1 : 1 ≤ Real.logb 2 (q : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hq_r
  set α := Real.logb 2 (q : ℝ)
  set c := (1 - 3 * ε / 4) / (1 - ε)
  have hc_gt1 : 1 < c := by
    dsimp only [c]; rw [one_lt_div (by linarith)]; linarith
  set r := (1 + c) / 2
  have hr_gt1 : 1 < r := by dsimp only [r]; linarith
  have hr_ltc : r < c := by dsimp only [r]; linarith
  set δ := (r - 1) * Real.log (q : ℝ)
  have hδ_pos : 0 < δ := mul_pos (by linarith) hlogq_pos
  set B := max 4 (⌈(8 * r * α + 8) / δ ^ 2⌉₊ + 1)
  have hB_ge4 : 4 ≤ B := le_max_left _ _
  have hB_ge1 : 1 ≤ B := by omega
  have hB_r : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge4
  have hB_large : (8 * r * α + 8) / δ ^ 2 ≤ (B : ℝ) := by
    have h1 : ⌈(8 * r * α + 8) / δ ^ 2⌉₊ ≤ B := le_trans (Nat.le_succ _) (le_max_right _ _)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  set h := ⌊r * (B : ℝ) * α / 2⌋₊
  have hh_ge1 : 1 ≤ h := by
    have hrB : (4 : ℝ) ≤ r * (B : ℝ) := by nlinarith
    have h4 : (4 : ℝ) ≤ r * (B : ℝ) * α := by nlinarith
    exact Nat.le_floor (by linarith)
  have h2h_le : ((2 * h : ℕ) : ℝ) ≤ r * (B : ℝ) * α := by
    have hfl : (h : ℝ) ≤ r * (B : ℝ) * α / 2 := Nat.floor_le (by positivity)
    push_cast; linarith
  have h2h_gt : r * (B : ℝ) * α - 2 < ((2 * h : ℕ) : ℝ) := by
    have hfl : r * (B : ℝ) * α / 2 < (h : ℝ) + 1 := Nat.lt_floor_add_one _
    push_cast; linarith
  have hrate : (1 - ε) * ((2 * h : ℕ) : ℝ) ≤ (1 - 3 * ε / 4) * (B : ℝ) * α := by
    have h1 : (1 - ε) * ((2 * h : ℕ) : ℝ) ≤ (1 - ε) * (c * (B : ℝ) * α) := by
      have hposBα : 0 < (B : ℝ) * α := mul_pos (by linarith) (by linarith)
      have : ((2 * h : ℕ) : ℝ) ≤ c * (B : ℝ) * α := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have hc_eq : (1 - ε) * (c * (B : ℝ) * α) = (1 - 3 * ε / 4) * (B : ℝ) * α := by
      dsimp only [c]; field_simp [show (1 - ε) ≠ 0 by linarith]
    linarith
  have hexp_ge : 4 * (r * (B : ℝ) * α + 1) ≤ Real.exp (δ * (B : ℝ)) := by
    have hsum3 : (δ * (B : ℝ)) ^ 2 / 2 ≤ Real.exp (δ * (B : ℝ)) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ δ * (B : ℝ)) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        div_one, zero_add, Nat.cast_one] at h
      have hnn : 0 ≤ 1 + δ * (B : ℝ) := by positivity
      linarith
    have hquad : 4 * (r * (B : ℝ) * α + 1) ≤ (δ * (B : ℝ)) ^ 2 / 2 := by
      have h1 : 8 * r * α + 8 ≤ δ ^ 2 * (B : ℝ) := by
        have := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hB_large
        linarith
      have h2 : (8 * r * α + 8) * (B : ℝ) ≤ (δ ^ 2 * (B : ℝ)) * (B : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      nlinarith
    linarith
  have h4h_ge : ((2 * h + 1 : ℕ) : ℝ) * ((q ^ B : ℕ) : ℝ) ≤ ((4 ^ h : ℕ) : ℝ) := by
    have h2pow_eq : (2 : ℝ) ^ (r * (B : ℝ) * α) = Real.exp (r * (B : ℝ) * Real.log (q : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp only [α]
      rw [Real.logb]
      field_simp [hlog2_pos.ne']
    have hqpow_eq : ((q ^ B : ℕ) : ℝ) = Real.exp ((B : ℝ) * Real.log (q : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, mul_comm]
    have h4h_eq : ((4 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ ((2 * h : ℕ) : ℝ) := by
      rw [show (4 ^ h : ℕ) = 2 ^ (2 * h) by rw [pow_mul]; norm_num,
        Nat.cast_pow, Real.rpow_natCast]
      push_cast; rfl
    have h4h_low : (1 / 4 : ℝ) * Real.exp (r * (B : ℝ) * Real.log (q : ℝ)) ≤
        ((4 ^ h : ℕ) : ℝ) := by
      rw [h4h_eq, ← h2pow_eq]
      have hsub : (2 : ℝ) ^ (r * (B : ℝ) * α - 2) =
          (1 / 4 : ℝ) * (2 : ℝ) ^ (r * (B : ℝ) * α) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        ring
      rw [← hsub]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2h_gt.le
    have hsplit : Real.exp (r * (B : ℝ) * Real.log (q : ℝ)) =
        Real.exp (δ * (B : ℝ)) * Real.exp ((B : ℝ) * Real.log (q : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring
    have h2h1_le : ((2 * h + 1 : ℕ) : ℝ) ≤ r * (B : ℝ) * α + 1 := by
      push_cast at h2h_le ⊢; linarith
    calc ((2 * h + 1 : ℕ) : ℝ) * ((q ^ B : ℕ) : ℝ)
        ≤ (r * (B : ℝ) * α + 1) * Real.exp ((B : ℝ) * Real.log (q : ℝ)) := by
          rw [hqpow_eq]; exact mul_le_mul_of_nonneg_right h2h1_le (Real.exp_pos _).le
      _ ≤ ((1 / 4 : ℝ) * Real.exp (δ * (B : ℝ))) * Real.exp ((B : ℝ) * Real.log (q : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = (1 / 4 : ℝ) * Real.exp (r * (B : ℝ) * Real.log (q : ℝ)) := by rw [hsplit]; ring
      _ ≤ ((4 ^ h : ℕ) : ℝ) := h4h_low
  have hnat_le : (2 * h + 1) * q ^ B ≤ 4 ^ h := by exact_mod_cast h4h_ge
  have hchoose : q ^ B ≤ Nat.choose (2 * h) h :=
    Nat.le_of_mul_le_mul_left (hnat_le.trans (four_pow_le_mul_centralBinom h)) (by omega)
  exact ⟨B, h, hB_ge1, hh_ge1, hchoose, hrate⟩

/-- All bit strings of length `L` in canonical nodup order. -/
def allBitStrings : ℕ → List (List Bool)
  | 0 => [[]]
  | L + 1 => (allBitStrings L).map (false :: ·) ++ (allBitStrings L).map (true :: ·)

/-- Membership characterization for `allBitStrings`. -/
theorem mem_allBitStrings_iff (L : ℕ) (w : List Bool) :
    w ∈ allBitStrings L ↔ w.length = L := by
  induction L generalizing w with
  | zero => simp [allBitStrings]
  | succ L ih =>
    simp only [allBitStrings, List.mem_append, List.mem_map]
    cases w with
    | nil => simp
    | cons b ws =>
      cases b <;> simp [ih]

/-- `allBitStrings L` has no duplicate strings. -/
theorem nodup_allBitStrings (L : ℕ) : (allBitStrings L).Nodup := by
  induction L with
  | zero => simp [allBitStrings]
  | succ L ih =>
    simp only [allBitStrings, List.nodup_append]
    refine ⟨ih.map List.cons_injective, ih.map List.cons_injective, ?_⟩
    intro a ha b hb hab
    obtain ⟨w₁, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w₂, _, rfl⟩ := List.mem_map.mp hb
    simp at hab

/-- All bit strings of length `L` and exact Hamming weight `h`. -/
def constWeightStrings (L h : ℕ) : List (List Bool) :=
  (allBitStrings L).filter fun w => w.count true == h

/-- Equation lemma for `constWeightStrings`. -/
theorem constWeightStrings_eq (L h : ℕ) :
    constWeightStrings L h = (allBitStrings L).filter fun w => w.count true == h := by
  rfl

/-- Exact cardinality of `constWeightStrings L h` equals `Nat.choose L h`. -/
theorem length_constWeightStrings (L h : ℕ) :
    (constWeightStrings L h).length = Nat.choose L h := by
  have hnd : (constWeightStrings L h).Nodup := (nodup_allBitStrings L).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let f : Finset (Fin L) → List Bool := fun s => List.ofFn fun i : Fin L => decide (i ∈ s)
  have hbij : (constWeightStrings L h).toFinset =
      (powersetCard h (univ : Finset (Fin L))).image f := by
    ext w
    simp only [List.mem_toFinset, constWeightStrings, List.mem_filter, mem_allBitStrings_iff,
      beq_iff_eq, mem_image, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hlen, hcnt⟩
      refine ⟨univ.filter fun i : Fin L => w[i.1]'(by omega) = true, ?_, ?_⟩
      · have hof : List.ofFn (fun i : Fin L => w[i.1]'(by omega)) = w :=
          List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
        rw [← hof, List.count_eq_countP, List.countP_ofFn] at hcnt
        simpa [Fintype.card_subtype] using hcnt
      · refine List.ext_getElem (by simp [f, hlen]) fun i hi1 hi2 => ?_
        simp [f]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨by simp [f], ?_⟩
      rw [List.count_eq_countP, List.countP_ofFn]
      have hcard : (univ.filter fun i : Fin L => decide (i ∈ s) == true).card = s.card := by
        congr 1; ext i; simp
      simpa [Fintype.card_subtype, hcard] using hs
  have hinj : Set.InjOn f (powersetCard h (univ : Finset (Fin L)) : Set (Finset (Fin L))) := by
    intro s₁ _ s₂ _ heq
    ext i
    have hget := congrArg (fun l : List Bool => l[i.1]?) heq
    have hdec : decide (i ∈ s₁) = decide (i ∈ s₂) := by simpa [f, i.2] using hget
    simpa using hdec
  rw [hbij, card_image_of_injOn hinj, card_powersetCard, card_univ, Fintype.card_fin]

/-- All `K`-tuples of indices in `{0, ..., M - 1}`. -/
def allIdxTuples : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | K + 1, M => (List.range M).flatMap fun a => (allIdxTuples K M).map (a :: ·)

/-- Membership characterization for `allIdxTuples`. -/
theorem mem_allIdxTuples_iff (K M : ℕ) (l : List ℕ) :
    l ∈ allIdxTuples K M ↔ l.length = K ∧ ∀ x ∈ l, x < M := by
  induction K generalizing l with
  | zero =>
    simp only [allIdxTuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | succ K ih =>
    simp only [allIdxTuples, List.mem_flatMap, List.mem_range, List.mem_map]
    cases l with
    | nil => simp
    | cons a ls =>
      constructor
      · rintro ⟨a', ha', ls', hls', heq⟩
        injection heq with ha_eq hls_eq
        subst ha_eq; subst hls_eq
        obtain ⟨hlen, hlt⟩ := (ih ls').mp hls'
        refine ⟨by simp [hlen], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha'
        · exact hlt x hx'
      · rintro ⟨hlen, hlt⟩
        refine ⟨a, hlt a (List.mem_cons_self ..), ls,
          (ih ls).mpr ⟨by simp at hlen; omega,
            fun x hx => hlt x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

/-- Exact cardinality of `allIdxTuples K M` equals `M ^ K`. -/
theorem length_allIdxTuples (K M : ℕ) : (allIdxTuples K M).length = M ^ K := by
  induction K with
  | zero => simp [allIdxTuples]
  | succ K ih =>
    simp only [allIdxTuples, List.length_flatMap, List.length_map, ih]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range, pow_succ']

/-- All `m`-tuples of bit strings of length `L`. -/
def allWordTuples (m L : ℕ) : List (List (List Bool)) :=
  match m with
  | 0 => [[]]
  | m + 1 => (allBitStrings L).flatMap fun w => (allWordTuples m L).map (w :: ·)

/-- Membership characterization for `allWordTuples`. -/
theorem mem_allWordTuples_iff (m L : ℕ) (ws : List (List Bool)) :
    ws ∈ allWordTuples m L ↔ ws.length = m ∧ ∀ w ∈ ws, w.length = L := by
  induction m generalizing ws with
  | zero =>
    simp only [allWordTuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | succ m ih =>
    simp only [allWordTuples, List.mem_flatMap, mem_allBitStrings_iff, List.mem_map]
    cases ws with
    | nil => simp
    | cons w rest =>
      constructor
      · rintro ⟨w', hw', rest', hrest', heq⟩
        injection heq with hw_eq hr_eq
        subst hw_eq; subst hr_eq
        obtain ⟨hlen, hmem⟩ := (ih rest').mp hrest'
        refine ⟨by simp [hlen], fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hw'
        · exact hmem u hu'
      · rintro ⟨hlen, hmem⟩
        refine ⟨w, hmem w (List.mem_cons_self ..), rest,
          (ih rest).mpr ⟨by simp at hlen; omega,
            fun u hu => hmem u (List.mem_cons_of_mem _ hu)⟩, rfl⟩

/-- Exact cardinality of `allWordTuples m L` equals `(2 ^ L) ^ m`. -/
theorem length_allWordTuples (m L : ℕ) : (allWordTuples m L).length = (2 ^ L) ^ m := by
  have hall_len : (allBitStrings L).length = 2 ^ L := by
    induction L with
    | zero => simp [allBitStrings]
    | succ L ih => simp [allBitStrings, ih, pow_succ]; omega
  induction m with
  | zero => simp [allWordTuples]
  | succ m ih =>
    simp only [allWordTuples, List.length_flatMap, List.length_map, ih]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hall_len, pow_succ']

/-! ### Bit-Flipping, Blockwise Hamming Distance, and Constant-Weight Reduction -/

/-- Flip every bit in a bit list (mapping binary RSP to binary CSP, `main.tex:425`). -/
def flipWord (w : List Bool) : List Bool := w.map (!·)

/-- Equation lemma for `flipWord`. -/
theorem flipWord_eq (w : List Bool) : flipWord w = w.map (!·) := by rfl

/-- `flipWord` preserves list length. -/
theorem length_flipWord (w : List Bool) : (flipWord w).length = w.length := by
  simp [flipWord]

/-- Flipping `b` complements Hamming distance `d_H(a, flip(b)) = |a| - d_H(a, b)`. -/
theorem listHammingDist_flipWord {a b : List Bool} (h : a.length = b.length) :
    listHammingDist a (flipWord b) = a.length - listHammingDist a b := by
  unfold listHammingDist flipWord
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      have hlen : xs.length = ys.length := by omega
      have hle : (List.zipWith (· != ·) xs ys).count true ≤ xs.length := by
        calc (List.zipWith (· != ·) xs ys).count true
            ≤ (List.zipWith (· != ·) xs ys).length := List.count_le_length
          _ = xs.length := by simp [hlen]
      have hih := ih hlen
      cases x <;> cases y <;> simp <;> omega

/-- Hamming distance decomposes additively over equal-length prefixes. -/
theorem listHammingDist_append {a₁ a₂ b₁ b₂ : List Bool} (h1 : a₁.length = b₁.length) :
    listHammingDist (a₁ ++ a₂) (b₁ ++ b₂) = listHammingDist a₁ b₁ + listHammingDist a₂ b₂ := by
  unfold listHammingDist
  induction a₁ generalizing b₁ with
  | nil =>
    cases b₁ with
    | nil => simp
    | cons _ _ => simp at h1
  | cons x xs ih =>
    cases b₁ with
    | nil => simp at h1
    | cons y ys =>
      simp only [List.length_cons] at h1
      simp only [List.cons_append, List.zipWith_cons_cons, List.count_cons,
        ih (b₁ := ys) (by omega)]
      omega

/-- Hamming distance decomposes additively over flattened lists of equal-length blocks. -/
theorem listHammingDist_flatten {L : ℕ} :
    ∀ {xs ys : List (List Bool)}, xs.length = ys.length →
      (∀ x ∈ xs, x.length = L) → (∀ y ∈ ys, y.length = L) →
      listHammingDist xs.flatten ys.flatten =
        (List.zipWith listHammingDist xs ys).sum
  | [], [], _, _, _ => by simp [listHammingDist]
  | x :: xs, y :: ys, hlen, hx, hy => by
    have hxy : x.length = y.length := by
      rw [hx x (List.mem_cons_self ..), hy y (List.mem_cons_self ..)]
    simp only [List.flatten_cons, List.zipWith_cons_cons, List.sum_cons,
      listHammingDist_append hxy]
    congr 1
    exact listHammingDist_flatten (by simpa using hlen)
      (fun u hu => hx u (List.mem_cons_of_mem _ hu))
      (fun u hu => hy u (List.mem_cons_of_mem _ hu))

/-- Hamming distance from the all-`false` string equals Hamming weight. -/
theorem listHammingDist_replicate_false (w : List Bool) :
    listHammingDist w (List.replicate w.length false) = w.count true := by
  unfold listHammingDist
  induction w with
  | nil => simp
  | cons b ws ih =>
    cases b <;> simp [List.replicate_succ, ih]

/-- Hamming distance from the all-`true` string equals `w.length - w.count true`. -/
theorem listHammingDist_replicate_true (w : List Bool) :
    listHammingDist w (List.replicate w.length true) = w.length - w.count true := by
  have h : List.replicate w.length true = flipWord (List.replicate w.length false) := by
    simp [flipWord]
  rw [h, listHammingDist_flipWord (by simp), listHammingDist_replicate_false]

/-- Two equal-length bit lists have Hamming distance `0` iff they are equal. -/
theorem listHammingDist_eq_zero_iff {a b : List Bool} (h : a.length = b.length) :
    listHammingDist a b = 0 ↔ a = b := by
  unfold listHammingDist
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      have hih := ih (b := ys) (by omega)
      cases x <;> cases y
      · simp [hih]
      · simp
      · simp
      · simp [hih]

/-- Indexing helper relating `List.getD` to `List.getElem` within bounds. -/
private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Build one gadget bit-string (with bit-flipping already applied so binary RSP becomes binary
CSP): places words `ws` on block indices `activeBlocks` and `fillWord` on all other blocks
`b ∈ {0, ..., g - 1}`. -/
def buildGadgetStr (g : ℕ) (activeBlocks : List ℕ) (ws : List (List Bool))
    (fillWord : List Bool) : List Bool :=
  ((List.range g).map fun b =>
    (((activeBlocks.zip ws).find? fun p => p.1 == b).getD (0, fillWord)).2).flatten

/-- Equation lemma for `buildGadgetStr`. -/
theorem buildGadgetStr_eq (g : ℕ) (activeBlocks : List ℕ) (ws : List (List Bool))
    (fillWord : List Bool) :
    buildGadgetStr g activeBlocks ws fillWord =
      ((List.range g).map fun b =>
        (((activeBlocks.zip ws).find? fun p => p.1 == b).getD (0, fillWord)).2).flatten := by
  rfl

/-- Length of a `buildGadgetStr` block string equals `g * L`. -/
theorem length_buildGadgetStr {g L : ℕ} {activeBlocks : List ℕ} {ws : List (List Bool)}
    {fillWord : List Bool} (hws : ∀ w ∈ ws, w.length = L) (hfill : fillWord.length = L) :
    (buildGadgetStr g activeBlocks ws fillWord).length = g * L := by
  unfold buildGadgetStr
  rw [List.length_flatten]
  have hmap : ∀ b ∈ List.range g,
      ((((activeBlocks.zip ws).find? fun p => p.1 == b).getD (0, fillWord)).2).length = L := by
    intro b _
    cases hfind : (activeBlocks.zip ws).find? fun p => p.1 == b with
    | none => simpa using hfill
    | some p =>
      have hmem := List.mem_of_find?_eq_some hfind
      exact hws p.2 (List.of_mem_zip hmem).2
  have h1 : (((List.range g).map fun b =>
      (((activeBlocks.zip ws).find? fun p => p.1 == b).getD (0, fillWord)).2).map List.length) =
      List.replicate g L := by
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_replicate]
    exact hmap i (List.mem_range.mpr (by simpa using hi2))
  rw [h1, List.sum_replicate, smul_eq_mul]

/-- The raw constant-weight block reduction from `(q, K)`-CNF to binary Hamming CSP
(`main.tex:424-431, 438-442`), parameterized by fixed constants `(q, K, B, h)` with
`q ^ B ≤ Nat.choose (2 * h) h`. -/
def redRaw (q K B h : ℕ) (φ : QCNFInstance) : ℕ × ℕ × List (List Bool) :=
  let L := 2 * h
  let cw := (constWeightStrings L h).take (q ^ B)
  let nonCw := (allBitStrings L).filter fun w => !cw.contains w
  let qPows := (List.range B).map (q ^ ·)
  let g := max K ((φ.1 + B - 1) / B)
  let n := g * L
  let dCsp := n - ((g - K) * h + 1)
  let fill0 := List.replicate L true
  let fill1 := List.replicate L false
  let validGadgets : List (List Bool) :=
    (List.range g).flatMap fun b =>
      let active := b :: ((List.range g).filter (· != b)).take (K - 1)
      nonCw.flatMap fun u =>
        (allWordTuples (K - 1) L).flatMap fun rest =>
          let ws := (u :: rest).map flipWord
          [buildGadgetStr g active ws fill0, buildGadgetStr g active ws fill1]
  let clauseGadgets : List (List Bool) :=
    φ.2.flatMap fun C =>
      let touched := (List.range g).filter fun b => C.any fun lit => lit.1 / B == b
      let untouched := (List.range g).filter fun b => !C.any fun lit => lit.1 / B == b
      let active := (touched ++ untouched).take K
      (allIdxTuples K (q ^ B)).flatMap fun idxs =>
        let pairs := active.zip idxs
        let falsifies := C.all fun lit =>
          pairs.any fun p =>
            p.1 == lit.1 / B && ((p.2 / qPows.getD (lit.1 % B) 1) % q == lit.2)
        let ws := (idxs.map fun idx => cw.getD idx []).map flipWord
        if falsifies then
          [buildGadgetStr g active ws fill0, buildGadgetStr g active ws fill1]
        else []
  (n, dCsp, validGadgets ++ clauseGadgets)

/-- Equation lemma for `redRaw`. -/
theorem redRaw_eq (q K B h : ℕ) (φ : QCNFInstance) :
    redRaw q K B h φ =
      let L := 2 * h
      let cw := (constWeightStrings L h).take (q ^ B)
      let nonCw := (allBitStrings L).filter fun w => !cw.contains w
      let qPows := (List.range B).map (q ^ ·)
      let g := max K ((φ.1 + B - 1) / B)
      let n := g * L
      let dCsp := n - ((g - K) * h + 1)
      let fill0 := List.replicate L true
      let fill1 := List.replicate L false
      let validGadgets : List (List Bool) :=
        (List.range g).flatMap fun b =>
          let active := b :: ((List.range g).filter (· != b)).take (K - 1)
          nonCw.flatMap fun u =>
            (allWordTuples (K - 1) L).flatMap fun rest =>
              let ws := (u :: rest).map flipWord
              [buildGadgetStr g active ws fill0, buildGadgetStr g active ws fill1]
      let clauseGadgets : List (List Bool) :=
        φ.2.flatMap fun C =>
          let touched := (List.range g).filter fun b => C.any fun lit => lit.1 / B == b
          let untouched := (List.range g).filter fun b => !C.any fun lit => lit.1 / B == b
          let active := (touched ++ untouched).take K
          (allIdxTuples K (q ^ B)).flatMap fun idxs =>
            let pairs := active.zip idxs
            let falsifies := C.all fun lit =>
              pairs.any fun p =>
                p.1 == lit.1 / B && ((p.2 / qPows.getD (lit.1 % B) 1) % q == lit.2)
            let ws := (idxs.map fun idx => cw.getD idx []).map flipWord
            if falsifies then
              [buildGadgetStr g active ws fill0, buildGadgetStr g active ws fill1]
            else []
      (n, dCsp, validGadgets ++ clauseGadgets) := by
  rfl

/-- Every bit string produced by `redRaw q K B h φ` has exact length `g * (2 * h)`. -/
theorem redRaw_len_eq {q K B h : ℕ} (hqB : q ^ B ≤ Nat.choose (2 * h) h)
    (φ : QCNFInstance) :
    ∀ s ∈ (redRaw q K B h φ).2.2, s.length = (redRaw q K B h φ).1 := by
  let L := 2 * h
  let cw := (constWeightStrings L h).take (q ^ B)
  have hcw_len : cw.length = q ^ B := by
    simp only [cw, List.length_take, length_constWeightStrings]
    exact min_eq_left hqB
  have hcw_mem : ∀ w ∈ cw, w.length = L := fun w hw => by
    have h1 := List.mem_of_mem_take hw
    simp only [constWeightStrings, List.mem_filter, mem_allBitStrings_iff] at h1
    exact h1.1
  have hnonCw_mem : ∀ u ∈ (allBitStrings L).filter (fun w => !cw.contains w), u.length = L :=
    fun u hu => (mem_allBitStrings_iff L u).mp (List.mem_filter.mp hu).1
  intro s hs
  simp only [redRaw, List.mem_append, List.mem_flatMap, List.mem_range] at hs
  rcases hs with ⟨b, _, u, hu, rest, hrest, hs2⟩ | ⟨C, _, idxs, hidxs, hs2⟩
  · have hws : ∀ w ∈ (u :: rest).map flipWord, w.length = L := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      rw [length_flipWord]
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hnonCw_mem v hu
      · exact ((mem_allWordTuples_iff (K - 1) L rest).mp hrest).2 v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
    rcases hs2 with rfl | rfl <;> exact length_buildGadgetStr hws (by simp)
  · split_ifs at hs2
    · have hws : ∀ w ∈ (idxs.map fun idx => cw.getD idx []).map flipWord, w.length = L := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hv
        rw [length_flipWord]
        have hlt : idx < cw.length := by
          rw [hcw_len]; exact ((mem_allIdxTuples_iff K (q ^ B) idxs).mp hidxs).2 idx hidx
        rw [list_getD_eq_getElem _ _ _ hlt]
        exact hcw_mem _ (List.getElem_mem hlt)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
      rcases hs2 with rfl | rfl <;> exact length_buildGadgetStr hws (by simp)
    · simp at hs2

/-- Packaged valid binary CSP instance produced by the constant-weight block reduction. -/
def redValid {q K B h : ℕ} (hqB : q ^ B ≤ Nat.choose (2 * h) h)
    (φ : ValidQCNF q K) : ValidBinaryCSP :=
  let r := redRaw q K B h (φ.numVars, φ.clauses)
  ⟨r.1, r.2.1, r.2.2, redRaw_len_eq hqB (φ.numVars, φ.clauses)⟩

/-- Output string length of `redValid`. -/
theorem redValid_strLen {q K B h : ℕ} (hqB : q ^ B ≤ Nat.choose (2 * h) h)
    (φ : ValidQCNF q K) :
    (redValid hqB φ).strLen = (redRaw q K B h (φ.numVars, φ.clauses)).1 := by
  rfl

/-- Output Hamming threshold of `redValid`. -/
theorem redValid_threshold {q K B h : ℕ} (hqB : q ^ B ≤ Nat.choose (2 * h) h)
    (φ : ValidQCNF q K) :
    (redValid hqB φ).threshold = (redRaw q K B h (φ.numVars, φ.clauses)).2.1 := by
  rfl

/-- Output string list of `redValid`. -/
theorem redValid_strings {q K B h : ℕ} (hqB : q ^ B ≤ Nat.choose (2 * h) h)
    (φ : ValidQCNF q K) :
    (redValid hqB φ).strings = (redRaw q K B h (φ.numVars, φ.clauses)).2.2 := by
  rfl

/-! ### Multi-Tape Turing Machine Polynomial-Time Computability (`CslibFrontier`) -/

/-- Polynomial-time computability of `buildGadgetStr` for fixed constant `ws` and `fillWord`. -/
private theorem computableInPolyTime_buildGadgetStr {γ : Type} {encIn : γ ↪ List Bool}
    {gF : γ → ℕ} {actF : γ → List ℕ}
    (hg : ComputableInPolyTime gF encIn encUnary)
    (hact : ComputableInPolyTime actF encIn (encList encUnary))
    (ws : List (List Bool)) (fillWord : List Bool) :
    ComputableInPolyTime (fun x => buildGadgetStr (gF x) (actF x) ws fillWord) encIn encBits := by
  unfold buildGadgetStr
  refine ComputableInPolyTime.bitsFlatten ?_
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hg) ?_
  have hzip : ComputableInPolyTime (fun p : γ × ℕ => (actF p.1).zip ws)
      (encPair encIn encUnary) (encList (encPair encUnary encBits)) := by
    have h1 : ComputableInPolyTime (fun p : γ × ℕ => actF p.1)
        (encPair encIn encUnary) (encList encUnary) := hact.comp (ComputableInPolyTime.fst _ _)
    have h2 : ComputableInPolyTime (fun _ : γ × ℕ => ws)
        (encPair encIn encUnary) (encList encBits) := ComputableInPolyTime.const _
    exact (ComputableInPolyTime.zip encUnary encBits).comp (h1.prod h2)
  have hfind : ComputableInPolyTime
      (fun p : γ × ℕ => ((actF p.1).zip ws).find? fun q => q.1 == p.2)
      (encPair encIn encUnary) (encOption (encPair encUnary encBits)) := by
    refine ComputableInPolyTime.findWithInput hzip ?_
    have hq1 : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × List Bool) => r.2.1)
        (encPair (encPair encIn encUnary) (encPair encUnary encBits)) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hp2 : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × List Bool) => r.1.2)
        (encPair (encPair encIn encUnary) (encPair encUnary encBits)) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.unary_beq hq1 hp2
  have hget : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (((actF p.1).zip ws).find? fun q => q.1 == p.2).getD (0, fillWord))
      (encPair encIn encUnary) (encPair encUnary encBits) :=
    ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const _)
  exact (ComputableInPolyTime.snd encUnary encBits).comp hget

/-- **Polynomial-time computability of the constant-weight reduction** (`redRaw q K B h`) on a
multi-tape Turing machine (`CslibFrontier`). -/
theorem computableInPolyTime_redRaw (q K B h : ℕ) :
    ComputableInPolyTime (redRaw q K B h) encQCNF encBinaryCSPRaw := by
  let L := 2 * h
  let cw := (constWeightStrings L h).take (q ^ B)
  let nonCw := (allBitStrings L).filter fun w => !cw.contains w
  let qPows := (List.range B).map (q ^ ·)
  let fill0 := List.replicate L true
  let fill1 := List.replicate L false
  let gF : QCNFInstance → ℕ := fun φ => max K ((φ.1 + B - 1) / B)
  have hN : ComputableInPolyTime (fun φ : QCNFInstance => φ.1) encQCNF encUnary :=
    ComputableInPolyTime.fst _ _
  have hClauses : ComputableInPolyTime (fun φ : QCNFInstance => φ.2)
      encQCNF (encList (encList (encPair encUnary encUnary))) :=
    ComputableInPolyTime.snd _ _
  have hg : ComputableInPolyTime gF encQCNF encUnary := by
    have hdiv : ComputableInPolyTime (fun φ : QCNFInstance => (φ.1 + B - 1) / B)
        encQCNF encUnary :=
      ComputableInPolyTime.unary_div'
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const B))
          (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const B)
    exact ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const K).prod hdiv)
  have hn : ComputableInPolyTime (fun φ : QCNFInstance => gF φ * L) encQCNF encUnary :=
    ComputableInPolyTime.unary_mul' hg (ComputableInPolyTime.const L)
  have hd : ComputableInPolyTime (fun φ : QCNFInstance => gF φ * L - ((gF φ - K) * h + 1))
      encQCNF encUnary :=
    ComputableInPolyTime.unary_sub' hn
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_sub' hg (ComputableInPolyTime.const K))
          (ComputableInPolyTime.const h))
        (ComputableInPolyTime.const 1))
  -- (a) Block-validity gadgets.
  have hvalidG : ComputableInPolyTime
      (fun φ : QCNFInstance =>
        (List.range (gF φ)).flatMap fun b =>
          let active := b :: ((List.range (gF φ)).filter (· != b)).take (K - 1)
          nonCw.flatMap fun u =>
            (allWordTuples (K - 1) L).flatMap fun rest =>
              let ws := (u :: rest).map flipWord
              [buildGadgetStr (gF φ) active ws fill0, buildGadgetStr (gF φ) active ws fill1])
      encQCNF (encList encBits) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hg) ?_
    have hg1 : ComputableInPolyTime (fun p : QCNFInstance × ℕ => gF p.1)
        (encPair encQCNF encUnary) encUnary := hg.comp (ComputableInPolyTime.fst _ _)
    have hb1 : ComputableInPolyTime (fun p : QCNFInstance × ℕ => p.2)
        (encPair encQCNF encUnary) encUnary := ComputableInPolyTime.snd _ _
    have hact : ComputableInPolyTime
        (fun p : QCNFInstance × ℕ =>
          p.2 :: ((List.range (gF p.1)).filter (· != p.2)).take (K - 1))
        (encPair encQCNF encUnary) (encList encUnary) := by
      have hfilt : ComputableInPolyTime
          (fun p : QCNFInstance × ℕ => (List.range (gF p.1)).filter (· != p.2))
          (encPair encQCNF encUnary) (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hg1) ?_
        have h1 : ComputableInPolyTime (fun r : (QCNFInstance × ℕ) × ℕ => r.2)
            (encPair (encPair encQCNF encUnary) encUnary) encUnary :=
          ComputableInPolyTime.snd _ _
        have h2 : ComputableInPolyTime (fun r : (QCNFInstance × ℕ) × ℕ => r.1.2)
            (encPair (encPair encQCNF encUnary) encUnary) encUnary :=
          (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
        simpa [bne] using ComputableInPolyTime.bool_not.comp'
          (ComputableInPolyTime.unary_beq h1 h2)
      have htake : ComputableInPolyTime
          (fun p : QCNFInstance × ℕ => ((List.range (gF p.1)).filter (· != p.2)).take (K - 1))
          (encPair encQCNF encUnary) (encList encUnary) :=
        ComputableInPolyTime.listTakeWithInput hfilt (ComputableInPolyTime.const (K - 1))
      exact ComputableInPolyTime.cons' hb1 htake
    refine ComputableInPolyTime.flatMapConst nonCw fun u _ => ?_
    refine ComputableInPolyTime.flatMapConst (allWordTuples (K - 1) L) fun rest _ => ?_
    let ws := (u :: rest).map flipWord
    have hs0 := computableInPolyTime_buildGadgetStr hg1 hact ws fill0
    have hs1 := computableInPolyTime_buildGadgetStr hg1 hact ws fill1
    exact ComputableInPolyTime.cons' hs0
      (ComputableInPolyTime.cons' hs1 (ComputableInPolyTime.const []))
  -- (b) Clause gadgets.
  have hclauseG : ComputableInPolyTime
      (fun φ : QCNFInstance =>
        φ.2.flatMap fun C =>
          let touched := (List.range (gF φ)).filter fun b => C.any fun lit => lit.1 / B == b
          let untouched := (List.range (gF φ)).filter fun b => !C.any fun lit => lit.1 / B == b
          let active := (touched ++ untouched).take K
          (allIdxTuples K (q ^ B)).flatMap fun idxs =>
            let pairs := active.zip idxs
            let falsifies := C.all fun lit =>
              pairs.any fun p =>
                p.1 == lit.1 / B && ((p.2 / qPows.getD (lit.1 % B) 1) % q == lit.2)
            let ws := (idxs.map fun idx => cw.getD idx []).map flipWord
            if falsifies then
              [buildGadgetStr (gF φ) active ws fill0, buildGadgetStr (gF φ) active ws fill1]
            else [])
      encQCNF (encList encBits) := by
    let encClause : List (ℕ × ℕ) ↪ List Bool := encList (encPair encUnary encUnary)
    let encCtx : (QCNFInstance × List (ℕ × ℕ)) ↪ List Bool := encPair encQCNF encClause
    refine ComputableInPolyTime.flatMapWithInput hClauses ?_
    have hg1 : ComputableInPolyTime (fun p : QCNFInstance × List (ℕ × ℕ) => gF p.1)
        encCtx encUnary := hg.comp (ComputableInPolyTime.fst _ _)
    have hC1 : ComputableInPolyTime (fun p : QCNFInstance × List (ℕ × ℕ) => p.2)
        encCtx encClause := ComputableInPolyTime.snd _ _
    have hany : ComputableInPolyTime
        (fun r : (QCNFInstance × List (ℕ × ℕ)) × ℕ => r.1.2.any fun lit => lit.1 / B == r.2)
        (encPair encCtx encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput (hC1.comp (ComputableInPolyTime.fst _ _)) ?_
      have hv : ComputableInPolyTime
          (fun s : ((QCNFInstance × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => s.2.1)
          (encPair (encPair encCtx encUnary) (encPair encUnary encUnary)) encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hb : ComputableInPolyTime
          (fun s : ((QCNFInstance × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => s.1.2)
          (encPair (encPair encCtx encUnary) (encPair encUnary encUnary)) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      exact ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.unary_div' hv (ComputableInPolyTime.const B)) hb
    have htouched : ComputableInPolyTime
        (fun p : QCNFInstance × List (ℕ × ℕ) =>
          (List.range (gF p.1)).filter fun b => p.2.any fun lit => lit.1 / B == b)
        encCtx (encList encUnary) :=
      ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hg1) hany
    have huntouched : ComputableInPolyTime
        (fun p : QCNFInstance × List (ℕ × ℕ) =>
          (List.range (gF p.1)).filter fun b => !p.2.any fun lit => lit.1 / B == b)
        encCtx (encList encUnary) :=
      ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hg1)
        (ComputableInPolyTime.bool_not.comp hany)
    have hact : ComputableInPolyTime
        (fun p : QCNFInstance × List (ℕ × ℕ) =>
          (((List.range (gF p.1)).filter fun b => p.2.any fun lit => lit.1 / B == b) ++
            ((List.range (gF p.1)).filter fun b => !p.2.any fun lit => lit.1 / B == b)).take K)
        encCtx (encList encUnary) :=
      ComputableInPolyTime.listTakeWithInput
        (ComputableInPolyTime.listAppend' htouched huntouched) (ComputableInPolyTime.const K)
    refine ComputableInPolyTime.flatMapConst (allIdxTuples K (q ^ B)) fun idxs _ => ?_
    have hpairs : ComputableInPolyTime
        (fun p : QCNFInstance × List (ℕ × ℕ) =>
          ((((List.range (gF p.1)).filter fun b => p.2.any fun lit => lit.1 / B == b) ++
            ((List.range (gF p.1)).filter fun b => !p.2.any fun lit => lit.1 / B == b)).take K).zip
              idxs)
        encCtx (encList (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.zip encUnary encUnary).comp
        (hact.prod (ComputableInPolyTime.const idxs))
    have hfals : ComputableInPolyTime
        (fun p : QCNFInstance × List (ℕ × ℕ) =>
          let active :=
            (((List.range (gF p.1)).filter fun b => p.2.any fun lit => lit.1 / B == b) ++
              ((List.range (gF p.1)).filter fun b => !p.2.any fun lit => lit.1 / B == b)).take K
          p.2.all fun lit =>
            (active.zip idxs).any fun pr =>
              pr.1 == lit.1 / B && ((pr.2 / qPows.getD (lit.1 % B) 1) % q == lit.2))
        encCtx encBool := by
      refine ComputableInPolyTime.allWithInput hC1 ?_
      let encL := encPair encCtx (encPair encUnary encUnary)
      refine ComputableInPolyTime.anyWithInput (hpairs.comp (ComputableInPolyTime.fst _ _)) ?_
      let encLP := encPair encL (encPair encUnary encUnary)
      have hpr1 : ComputableInPolyTime
          (fun s : ((QCNFInstance × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => s.2.1)
          encLP encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hpr2 : ComputableInPolyTime
          (fun s : ((QCNFInstance × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => s.2.2)
          encLP encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hlit1 : ComputableInPolyTime
          (fun s : ((QCNFInstance × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.1)
          encLP encUnary :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hlit2 : ComputableInPolyTime
          (fun s : ((QCNFInstance × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.2)
          encLP encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hblk : ComputableInPolyTime
          (fun s : ((QCNFInstance × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
            s.2.1 == s.1.2.1 / B)
          encLP encBool :=
        ComputableInPolyTime.unary_beq hpr1
          (ComputableInPolyTime.unary_div' hlit1 (ComputableInPolyTime.const B))
      have hpow : ComputableInPolyTime
          (fun s : ((QCNFInstance × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
            qPows.getD (s.1.2.1 % B) 1) encLP encUnary :=
        ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const qPows)
          (ComputableInPolyTime.unary_mod' hlit1 (ComputableInPolyTime.const B)) 1
      have hval : ComputableInPolyTime
          (fun s : ((QCNFInstance × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
            (s.2.2 / qPows.getD (s.1.2.1 % B) 1) % q == s.1.2.2) encLP encBool :=
        ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_div' hpr2 hpow)
            (ComputableInPolyTime.const q)) hlit2
      exact ComputableInPolyTime.bool_and.comp (hblk.prod hval)
    let ws := (idxs.map fun idx => cw.getD idx []).map flipWord
    have hs0 := computableInPolyTime_buildGadgetStr hg1 hact ws fill0
    have hs1 := computableInPolyTime_buildGadgetStr hg1 hact ws fill1
    have hpairOut : ComputableInPolyTime
        (fun p : QCNFInstance × List (ℕ × ℕ) =>
          let active :=
            (((List.range (gF p.1)).filter fun b => p.2.any fun lit => lit.1 / B == b) ++
              ((List.range (gF p.1)).filter fun b => !p.2.any fun lit => lit.1 / B == b)).take K
          [buildGadgetStr (gF p.1) active ws fill0, buildGadgetStr (gF p.1) active ws fill1])
        encCtx (encList encBits) :=
      ComputableInPolyTime.cons' hs0
        (ComputableInPolyTime.cons' hs1 (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.ite hfals hpairOut (ComputableInPolyTime.const [])
  have hallG : ComputableInPolyTime
      (fun φ : QCNFInstance => (redRaw q K B h φ).2.2) encQCNF (encList encBits) :=
    ComputableInPolyTime.listAppend' hvalidG hclauseG
  exact hn.prod (hd.prod hallG)

/-- Transfer `ComputableInPolyTime redRaw` onto the `ValidQCNF → ValidBinaryCSP` wrapper. -/
theorem computableInPolyTime_redValid {q K B h : ℕ} (hqB : q ^ B ≤ Nat.choose (2 * h) h) :
    ComputableInPolyTime (redValid (K := K) hqB) (encValidQCNF q K) encValidBinaryCSP := by
  have hraw := computableInPolyTime_redRaw q K B h
  obtain ⟨d, e, ⟨⟨t, s, ⟨ct, ht⟩, ⟨cs, hs⟩, ⟨k, State, hFin, tm, htm⟩⟩, ⟨co, hout⟩⟩⟩ :=
    hraw.exists_degree
  refine ComputableInDegree.computableInPolyTime (d := d) (e := e) ⟨⟨
    fun φ => t (φ.numVars, φ.clauses),
    fun φ => s (φ.numVars, φ.clauses),
    ⟨ct, fun a => ht (a.numVars, a.clauses)⟩,
    ⟨cs, fun a => hs (a.numVars, a.clauses)⟩,
    ⟨k, State, hFin, tm, fun φ => htm (φ.numVars, φ.clauses)⟩⟩,
    ⟨co, fun a => hout (a.numVars, a.clauses)⟩⟩

/-! ### Encoding-Length and Output-Size Upper Bounds -/

/-- Polynomial upper bound on the encoded length of a valid `(q, K)`-CNF formula in terms of
`N = φ.numVars` and `M = φ.clauses.length`. -/
theorem length_encValidQCNF_le (q K : ℕ) (φ : ValidQCNF q K) :
    (encValidQCNF q K φ).length ≤
      2 * φ.numVars + 1 + φ.clauses.length * (2 * K * (4 * φ.numVars + 2 * q + 3) + 1) := by
  change (encPair encUnary (encList (encList (encPair encUnary encUnary)))
    (φ.numVars, φ.clauses)).length ≤ _
  rw [length_encPair, encUnary_apply, List.length_replicate, length_encList]
  refine Nat.add_le_add_left ?_ _
  have hcl : ∀ C ∈ φ.clauses,
      2 * (encList (encPair encUnary encUnary) C).length + 1 ≤
        2 * K * (4 * φ.numVars + 2 * q + 3) + 1 := by
    intro C hC
    rw [length_encList]
    have hlit : ∀ lit ∈ C, 2 * (encPair encUnary encUnary lit).length + 1 ≤
        4 * φ.numVars + 2 * q + 3 := by
      intro lit hlit
      have hv := (isValidQCNF_iff.mp φ.valid C hC).2 lit hlit
      rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate]
      omega
    have hsum : (C.map fun lit => 2 * (encPair encUnary encUnary lit).length + 1).sum ≤
        C.length * (4 * φ.numVars + 2 * q + 3) := by
      calc (C.map fun lit => 2 * (encPair encUnary encUnary lit).length + 1).sum
          ≤ (C.map fun _ => 4 * φ.numVars + 2 * q + 3).sum := List.sum_le_sum hlit
        _ = C.length * (4 * φ.numVars + 2 * q + 3) := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul]
    have hCK := (isValidQCNF_iff.mp φ.valid C hC).1
    have hmul : C.length * (4 * φ.numVars + 2 * q + 3) ≤ K * (4 * φ.numVars + 2 * q + 3) :=
      Nat.mul_le_mul_right _ hCK
    have h2K : 2 * (K * (4 * φ.numVars + 2 * q + 3)) = 2 * K * (4 * φ.numVars + 2 * q + 3) := by
      ring
    omega
  calc (φ.clauses.map fun C => 2 * (encList (encPair encUnary encUnary) C).length + 1).sum
      ≤ (φ.clauses.map fun _ => 2 * K * (4 * φ.numVars + 2 * q + 3) + 1).sum :=
        List.sum_le_sum hcl
    _ = φ.clauses.length * (2 * K * (4 * φ.numVars + 2 * q + 3) + 1) := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul]

/-- Linear upper bound on the number of output strings `k` produced by `redValid`. -/
theorem redValid_strings_length_le {q K B h : ℕ} (hqB : q ^ B ≤ Nat.choose (2 * h) h)
    (φ : ValidQCNF q K) :
    (redValid hqB φ).strings.length ≤
      (max K ((φ.numVars + B - 1) / B)) * (2 ^ (2 * h) * (2 ^ (2 * h)) ^ (K - 1) * 2) +
        φ.clauses.length * ((q ^ B) ^ K * 2) := by
  let L := 2 * h
  let cw := (constWeightStrings L h).take (q ^ B)
  let nonCw := (allBitStrings L).filter fun w => !cw.contains w
  have hall_len : (allBitStrings L).length = 2 ^ L := by
    induction L with
    | zero => simp [allBitStrings]
    | succ L ih => simp [allBitStrings, ih, pow_succ]; omega
  have hnonCw_le : nonCw.length ≤ 2 ^ L :=
    (List.length_filter_le _ _).trans_eq hall_len
  simp only [redValid, redRaw, List.length_append]
  refine Nat.add_le_add ?_ ?_
  · rw [List.length_flatMap]
    calc ((List.range (max K ((φ.numVars + B - 1) / B))).map fun b => _).sum
        ≤ ((List.range (max K ((φ.numVars + B - 1) / B))).map fun _ =>
            2 ^ L * (2 ^ L) ^ (K - 1) * 2).sum := by
          refine List.sum_le_sum fun b _ => ?_
          rw [List.length_flatMap]
          calc (nonCw.map fun u => _).sum
              ≤ (nonCw.map fun _ => (2 ^ L) ^ (K - 1) * 2).sum := by
                refine List.sum_le_sum fun u _ => ?_
                rw [List.length_flatMap]
                exact le_of_eq (by
                  simp only [List.length_cons, List.length_nil]
                  rw [List.map_const', List.sum_replicate, smul_eq_mul, length_allWordTuples])
            _ = nonCw.length * ((2 ^ L) ^ (K - 1) * 2) := by
                rw [List.map_const', List.sum_replicate, smul_eq_mul]
            _ ≤ 2 ^ L * ((2 ^ L) ^ (K - 1) * 2) := Nat.mul_le_mul_right _ hnonCw_le
            _ = 2 ^ L * (2 ^ L) ^ (K - 1) * 2 := by ring
      _ = (max K ((φ.numVars + B - 1) / B)) * (2 ^ L * (2 ^ L) ^ (K - 1) * 2) := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  · rw [List.length_flatMap]
    calc (φ.clauses.map fun C => _).sum
        ≤ (φ.clauses.map fun _ => (q ^ B) ^ K * 2).sum := by
          refine List.sum_le_sum fun C _ => ?_
          rw [List.length_flatMap]
          calc ((allIdxTuples K (q ^ B)).map fun idxs => _).sum
              ≤ ((allIdxTuples K (q ^ B)).map fun _ => 2).sum := by
                refine List.sum_le_sum fun idxs _ => ?_
                split_ifs <;> simp
            _ = (allIdxTuples K (q ^ B)).length * 2 := by
                rw [List.map_const', List.sum_replicate, smul_eq_mul]
            _ = (q ^ B) ^ K * 2 := by rw [length_allIdxTuples]
      _ = φ.clauses.length * ((q ^ B) ^ K * 2) := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul]

end Papers.arxiv_2510_15529
