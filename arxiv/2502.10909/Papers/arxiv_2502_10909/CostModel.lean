module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Tanmay
   Inamdar, Saket Saurabh, "Exponential-Time Approximation (Schemes) for Vertex-Ordering
   Problems", arXiv:2502.10909, https://arxiv.org/abs/2502.10909. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Matrix-Multiplication Cost Model, Operational Accounting, and Exponential Asymptotics

This module supplies the computational cost primitives and real-analytic bounds used throughout
`arXiv:2502.10909`:

* **Matrix-multiplication exponent (`CslibFrontier`)**: `matMulExponent` re-exports
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℚ`, together with `2 ≤ matMulExponent`
  and `matMulExponent ≤ 9 / 4` proved upstream. `minMatMulCircuitSize N` is the minimum gate
  count of an arithmetic circuit computing `N × N` matrix multiplication over `ℚ`, and
  `boolMatMul` executes an actual `ComputesMatMul ℚ` circuit on `0/1` matrices while charging
  its literal gate count.
* **Bit-length word cost**: `wordBits wmax = Nat.log 2 wmax + 1`, modeling the `O(log w_max)`
  cost of reading/adding large arc weights (Section 4, `main.tex` L706–708).
* **Binary entropy & elementary binomial bound**: for `0 < α ≤ 1 / 2` and `s ≤ α * n`,
  `Nat.choose n s ≤ 2 ^ (binEntropy α * n)` (proved directly from the binomial theorem without
  Stirling's formula).
* **Polynomial absorption (`O*(a^n) ⊆ O((a + ε)^n)`)**: `main.tex` L306.
* **Exact root existence** for the Feedback Arc Set boosting equation (`main.tex` L440) and
  the Directed Pathwidth balance equation (`main.tex` L690), plus the numerical bound
  `1.89 ^ (1 - α) < 1.66` and the unconditional `B = 2` bound `2 ^ (1 - α) < 1.71`.
-/

public section

namespace Papers.arxiv_2502_10909

open Cslib.Circuits Cslib.Circuits.Arithmetic.MatrixMultiplication Real

/-! ## Matrix Multiplication Exponent and Circuit-Evaluated Boolean Matrix Product -/

/-- The fast matrix-multiplication exponent `ω`, reusing `CslibFrontier`'s canonical definition
`Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℚ`. -/
noncomputable abbrev matMulExponent : ℝ :=
  Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℚ

/-- `2 ≤ ω`, directly from `CslibFrontier`. -/
theorem two_le_matMulExponent : 2 ≤ matMulExponent :=
  two_le_omega ℚ

/-- `ω ≤ 9 / 4 < 2.373`, directly from `CslibFrontier`'s formalization of Pass (2026). -/
theorem matMulExponent_le_nine_quarters : matMulExponent ≤ 9 / 4 :=
  omega_le_nine_quarters ℚ

/-- `ω < 3`, so `ω / 3 < 1` and `2 ^ (ω / 3) < 2`. -/
theorem matMulExponent_lt_three : matMulExponent < 3 :=
  lt_of_le_of_lt matMulExponent_le_nine_quarters (by norm_num)

/-- Every exponent strictly above `ω` is admissible for `ℚ`-arithmetic circuits. -/
theorem admissibleExponent_of_gt_matMulExponent {τ : ℝ} (hτ : matMulExponent < τ) :
    AdmissibleExponent ℚ τ := by
  have hne : {t : ℝ | AdmissibleExponent ℚ t}.Nonempty := ⟨3, admissibleExponent_three⟩
  obtain ⟨t, ht_adm, ht_lt⟩ := exists_lt_of_csInf_lt hne hτ
  exact ht_adm.mono ht_lt.le

/-- Minimum gate count of an exact `N × N` matrix-multiplication arithmetic circuit over `ℚ`. -/
noncomputable def minMatMulCircuitSize (N : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ C : Circuit (arithSignature ℚ) (N * N + N * N) (N * N),
    ComputesMatMul ℚ C ∧ C.size = s}

private theorem exists_matMulCircuit (N : ℕ) :
    ∃ C : Circuit (arithSignature ℚ) (N * N + N * N) (N * N), ComputesMatMul ℚ C := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨Circuit.wiring (arithSignature ℚ) Fin.elim0, fun A B ↦ ?_⟩
    funext t
    exact Fin.elim0 t
  · obtain ⟨c, -, hC⟩ := admissibleExponent_three (K := ℚ) 1 one_pos
    obtain ⟨C, hcomp, -⟩ := hC N (Nat.pos_of_ne_zero hN)
    exact ⟨C, hcomp⟩

theorem exists_minMatMulCircuit (N : ℕ) :
    ∃ C : Circuit (arithSignature ℚ) (N * N + N * N) (N * N),
      ComputesMatMul ℚ C ∧ C.size = minMatMulCircuitSize N := by
  obtain ⟨C, hC⟩ := exists_matMulCircuit N
  exact Nat.sInf_mem
    (s := {s : ℕ | ∃ C : Circuit (arithSignature ℚ) (N * N + N * N) (N * N),
      ComputesMatMul ℚ C ∧ C.size = s})
    ⟨C.size, C, hC, rfl⟩

/-- A minimum-size `N × N` matrix-multiplication circuit over `ℚ`. -/
noncomputable def matMulCircuit (N : ℕ) :
    Circuit (arithSignature ℚ) (N * N + N * N) (N * N) :=
  (exists_minMatMulCircuit N).choose

theorem matMulCircuit_computes (N : ℕ) : ComputesMatMul ℚ (matMulCircuit N) :=
  (exists_minMatMulCircuit N).choose_spec.1

theorem matMulCircuit_size (N : ℕ) : (matMulCircuit N).size = minMatMulCircuitSize N :=
  (exists_minMatMulCircuit N).choose_spec.2

/-- Upper bound `minMatMulCircuitSize N ≤ c * N ^ τ` for every `τ > ω`. -/
theorem exists_minMatMulCircuitSize_le {τ : ℝ} (hτ : matMulExponent < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → (minMatMulCircuitSize N : ℝ) ≤ c * (N : ℝ) ^ τ := by
  set τ' := (matMulExponent + τ) / 2
  set ε := (τ - matMulExponent) / 2
  have hτ' : matMulExponent < τ' := by dsimp [τ']; linarith
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨c, hc, hC⟩ := admissibleExponent_of_gt_matMulExponent hτ' ε hε
  refine ⟨c, hc, fun N hN ↦ ?_⟩
  obtain ⟨C, hcomp, hsize⟩ := hC N hN
  have hle : minMatMulCircuitSize N ≤ C.size := Nat.sInf_le ⟨C, hcomp, rfl⟩
  have hsum : τ' + ε = τ := by dsimp [τ', ε]; ring
  rw [hsum] at hsize
  exact (Nat.cast_le.mpr hle).trans hsize

/-- Boolean `N × N` matrix product computed by evaluating `matMulCircuit N` on `{0, 1}` entries
over `ℚ`. -/
noncomputable def boolMatMul {N : ℕ} (A B : Matrix (Fin N) (Fin N) Bool) :
    Matrix (Fin N) (Fin N) Bool :=
  let AQ : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦ if A i j then 1 else 0
  let BQ : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦ if B i j then 1 else 0
  let out := (matMulCircuit N).eval (arithInterpretation ℚ) (matrixInputs ℚ AQ BQ)
  Matrix.of fun i j ↦ decide (out (finProdFinEquiv (i, j)) ≠ 0)

theorem boolMatMul_eq_true_iff {N : ℕ} (A B : Matrix (Fin N) (Fin N) Bool) (i j : Fin N) :
    boolMatMul A B i j = true ↔ ∃ k : Fin N, A i k = true ∧ B k j = true := by
  dsimp only [boolMatMul, Matrix.of_apply]
  rw [matMulCircuit_computes N, entry, Equiv.symm_apply_apply, decide_eq_true_eq, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hA : A i k = true
    · have hB : B k j = false := Bool.eq_false_iff.mpr (hall k hA)
      simp [hA, hB]
    · simp [hA]
  · rintro ⟨k, hA, hB⟩
    have hnonneg : ∀ x ∈ (Finset.univ : Finset (Fin N)),
        (0 : ℚ) ≤ (if A i x = true then 1 else 0) * (if B x j = true then 1 else 0) := by
      intro x _
      split_ifs <;> norm_num
    have hpos : (0 : ℚ) < (if A i k = true then 1 else 0) * (if B k j = true then 1 else 0) := by
      simp [hA, hB]
    have hsum_pos : (0 : ℚ) < ∑ x : Fin N,
        (if A i x = true then 1 else 0) * (if B x j = true then 1 else 0) :=
      lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg (Finset.mem_univ k))
    exact ne_of_gt hsum_pos

/-! ## Word-Bit Cost and Asymptotic Notation (`O*`) -/

/-- Bit-length cost `⌊log₂ wmax⌋ + 1` of representing/adding integers up to `wmax`. -/
def wordBits (wmax : ℕ) : ℕ :=
  Nat.log 2 wmax + 1

theorem wordBits_eq (wmax : ℕ) : wordBits wmax = Nat.log 2 wmax + 1 := by
  simp [wordBits]

theorem one_le_wordBits (wmax : ℕ) : 1 ≤ wordBits wmax := by
  simp [wordBits]

theorem wordBits_mono {a b : ℕ} (h : a ≤ b) : wordBits a ≤ wordBits b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem wordBits_le_real_logb {wmax : ℕ} (hw : 2 ≤ wmax) :
    (wordBits wmax : ℝ) ≤ 2 * Real.logb 2 (wmax : ℝ) := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 (wmax : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simpa using (show (2 : ℝ) ≤ (wmax : ℝ) by exact_mod_cast hw)
  have hlog : (Nat.log 2 wmax : ℝ) ≤ Real.logb 2 (wmax : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  simp only [wordBits, Nat.cast_add, Nat.cast_one]
  linarith

/-- Standard `O*`-dominance: `steps` is bounded by `C * (n + 1)^d * bound` for constants `C > 0`
and polynomial degree `d : ℕ`. -/
def IsBigOStar {ι : Type*} (size : ι → ℕ) (steps : ι → ℕ) (bound : ι → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ x : ι, (steps x : ℝ) ≤ C * ((size x : ℝ) + 1) ^ d * bound x

/-- Polynomial absorption (`main.tex` L306): for any `a ≥ 1`, `ε > 0`, and degree `d`,
there exists `C > 0` such that `(n + 1)^d * a^n ≤ C * (a + ε)^n` for all `n : ℕ`. -/
theorem exists_poly_mul_pow_le_pow {a ε : ℝ} (ha : 1 ≤ a) (hε : 0 < ε) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ d * a ^ n ≤ C * (a + ε) ^ n := by
  have ha_pos : 0 < a := by linarith
  have hq : 0 < ε / a := div_pos hε ha_pos
  have h1q : 1 + ε / a = (a + ε) / a := by field_simp
  -- For all `m`, `(1 + ε/a)^m ≥ 1 + m * (ε/a)` by Bernoulli's inequality.
  -- Applying this to `m = n / d` (or directly `n + 1 ≤ K * (1 + ε/a)^(n / (d + 1))`):
  have hlin : ∀ r : ℝ, 0 < r → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ((n : ℝ) + 1) ≤ K * (1 + r) ^ n := by
    intro r hr
    refine ⟨max 1 (1 / r), by positivity, fun n ↦ ?_⟩
    have hbern : 1 + (n : ℝ) * r ≤ (1 + r) ^ n := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ r by linarith) n
      simpa [mul_comm] using this
    have hK1 : 1 ≤ max 1 (1 / r) := le_max_left _ _
    have hKr : 1 / r ≤ max 1 (1 / r) := le_max_right _ _
    have h1 : (n : ℝ) + 1 ≤ (1 / r) * ((n : ℝ) * r) + 1 := by
      have : (1 / r) * ((n : ℝ) * r) = (n : ℝ) := by field_simp
      linarith
    calc (n : ℝ) + 1
        ≤ max 1 (1 / r) * ((n : ℝ) * r) + max 1 (1 / r) * 1 := by
          have hnr : 0 ≤ (n : ℝ) * r := by positivity
          nlinarith
      _ = max 1 (1 / r) * (1 + (n : ℝ) * r) := by ring
      _ ≤ max 1 (1 / r) * (1 + r) ^ n :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, one_pos, fun n ↦ ?_⟩
    simp only [pow_zero, one_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  · set r := (1 + ε / a) ^ ((1 : ℝ) / d) - 1
    have hbase_gt : 1 < 1 + ε / a := by linarith
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hr_pos : 0 < r := by
      dsimp [r]
      have : (1 : ℝ) < (1 + ε / a) ^ ((1 : ℝ) / d) :=
        Real.one_lt_rpow hbase_gt (by positivity)
      linarith
    obtain ⟨K, hK, hKbound⟩ := hlin r hr_pos
    refine ⟨K ^ d, pow_pos hK d, fun n ↦ ?_⟩
    have hpow_r : (1 + r) ^ d = 1 + ε / a := by
      have h1r : 1 + r = (1 + ε / a) ^ ((1 : ℝ) / d) := by dsimp [r]; ring
      rw [h1r, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have hmul : (1 : ℝ) / d * d = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    have hstep : ((n : ℝ) + 1) ^ d ≤ K ^ d * (1 + ε / a) ^ n := by
      calc ((n : ℝ) + 1) ^ d
          ≤ (K * (1 + r) ^ n) ^ d := pow_le_pow_left₀ (by positivity) (hKbound n) d
        _ = K ^ d * ((1 + r) ^ d) ^ n := by
            rw [mul_pow, ← pow_mul, mul_comm n d, pow_mul]
        _ = K ^ d * (1 + ε / a) ^ n := by rw [hpow_r]
    calc ((n : ℝ) + 1) ^ d * a ^ n
        ≤ (K ^ d * (1 + ε / a) ^ n) * a ^ n :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = K ^ d * ((1 + ε / a) * a) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = K ^ d * (a + ε) ^ n := by
          have : (1 + ε / a) * a = a + ε := by field_simp
          rw [this]

/-! ## Binary Entropy and Elementary Binomial Bound -/

/-- Binary entropy function `h₂(α) = -α log₂ α - (1 - α) log₂ (1 - α)`. -/
noncomputable def binEntropy (α : ℝ) : ℝ :=
  -(α * Real.logb 2 α + (1 - α) * Real.logb 2 (1 - α))

theorem two_rpow_binEntropy {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (2 : ℝ) ^ binEntropy α = (1 / α) ^ α * (1 / (1 - α)) ^ (1 - α) := by
  have h1a : 0 < 1 - α := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : ∀ x y : ℝ, 0 < x → (2 : ℝ) ^ (-(y * Real.logb 2 x)) = (1 / x) ^ y := by
    intro x y hx
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (one_div_pos.mpr hx)]
    congr 1
    rw [Real.logb, Real.log_div one_ne_zero hx.ne', Real.log_one, zero_sub]
    field_simp
  rw [binEntropy, neg_add, Real.rpow_add (by norm_num), hpow α α h0, hpow (1 - α) (1 - α) h1a]

/-- Elementary binomial upper bound: for `0 < α ≤ 1 / 2` and `s ≤ α * n`,
`Nat.choose n s ≤ 2 ^ (binEntropy α * n)`. Proved directly from `1 = (α + (1 - α)) ^ n`. -/
theorem choose_le_two_rpow_binEntropy {α : ℝ} (h0 : 0 < α) (hhalf : α ≤ 1 / 2)
    {n s : ℕ} (hs : (s : ℝ) ≤ α * (n : ℝ)) :
    (Nat.choose n s : ℝ) ≤ (2 : ℝ) ^ (binEntropy α * (n : ℝ)) := by
  have h1a : 0 < 1 - α := by linarith
  have hsn : s ≤ n := by
    have : (s : ℝ) ≤ (n : ℝ) := hs.trans (by nlinarith)
    exact_mod_cast this
  have hterm_le : (Nat.choose n s : ℝ) * α ^ s * (1 - α) ^ (n - s) ≤ 1 := by
    have hsum : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * α ^ k * (1 - α) ^ (n - k) = 1 := by
      have h := (add_pow α (1 - α) n).symm
      rw [add_sub_cancel, one_pow] at h
      calc ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * α ^ k * (1 - α) ^ (n - k)
          = ∑ k ∈ Finset.range (n + 1), α ^ k * (1 - α) ^ (n - k) * (Nat.choose n k : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 1 := h
    calc (Nat.choose n s : ℝ) * α ^ s * (1 - α) ^ (n - s)
        ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * α ^ k * (1 - α) ^ (n - k) :=
          Finset.single_le_sum (f := fun k ↦ (Nat.choose n k : ℝ) * α ^ k * (1 - α) ^ (n - k))
            (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hsn))
      _ = 1 := hsum
  have hprod_pos : 0 < α ^ s * (1 - α) ^ (n - s) := by positivity
  have h1 : (Nat.choose n s : ℝ) ≤ (1 / α) ^ s * (1 / (1 - α)) ^ (n - s) := by
    have hinv : (1 / α) ^ s * (1 / (1 - α)) ^ (n - s) = 1 / (α ^ s * (1 - α) ^ (n - s)) := by
      simp only [one_div, inv_pow, mul_inv]
    rw [hinv, le_div_iff₀ hprod_pos]
    linarith
  have h2 : (1 / α) ^ s * (1 / (1 - α)) ^ (n - s) ≤
      (1 / α) ^ (α * (n : ℝ)) * (1 / (1 - α)) ^ ((1 - α) * (n : ℝ)) := by
    rw [← Real.rpow_natCast (1 / α) s, ← Real.rpow_natCast (1 / (1 - α)) (n - s)]
    have hsub : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn
    rw [hsub]
    have hratio : (1 / α) ^ (s : ℝ) * (1 / (1 - α)) ^ ((n : ℝ) - (s : ℝ)) =
        ((1 / α) ^ (α * (n : ℝ)) * (1 / (1 - α)) ^ ((1 - α) * (n : ℝ))) *
          (α / (1 - α)) ^ (α * (n : ℝ) - (s : ℝ)) := by
      rw [Real.div_rpow h0.le h1a.le]
      have ha1 : (1 / α) ^ (α * (n : ℝ)) * α ^ (α * (n : ℝ) - (s : ℝ)) = (1 / α) ^ (s : ℝ) := by
        rw [one_div, Real.inv_rpow h0.le, Real.inv_rpow h0.le, ← Real.rpow_neg h0.le,
          ← Real.rpow_neg h0.le, ← Real.rpow_add h0]
        congr 1; ring
      have hb1 : (1 / (1 - α)) ^ ((1 - α) * (n : ℝ)) / (1 - α) ^ (α * (n : ℝ) - (s : ℝ)) =
          (1 / (1 - α)) ^ ((n : ℝ) - (s : ℝ)) := by
        rw [one_div, Real.inv_rpow h1a.le, Real.inv_rpow h1a.le, div_eq_mul_inv,
          ← Real.rpow_neg h1a.le, ← Real.rpow_neg h1a.le, ← Real.rpow_neg h1a.le,
          ← Real.rpow_add h1a]
        congr 1; ring
      calc (1 / α) ^ (s : ℝ) * (1 / (1 - α)) ^ ((n : ℝ) - (s : ℝ))
          = ((1 / α) ^ (α * (n : ℝ)) * α ^ (α * (n : ℝ) - (s : ℝ))) *
            ((1 / (1 - α)) ^ ((1 - α) * (n : ℝ)) / (1 - α) ^ (α * (n : ℝ) - (s : ℝ))) := by
              rw [ha1, hb1]
        _ = ((1 / α) ^ (α * (n : ℝ)) * (1 / (1 - α)) ^ ((1 - α) * (n : ℝ))) *
            (α ^ (α * (n : ℝ) - (s : ℝ)) / (1 - α) ^ (α * (n : ℝ) - (s : ℝ))) := by ring
    rw [hratio]
    have hfrac_le : α / (1 - α) ≤ 1 := (div_le_one h1a).mpr (by linarith)
    have hpow_le : (α / (1 - α)) ^ (α * (n : ℝ) - (s : ℝ)) ≤ 1 :=
      Real.rpow_le_one (by positivity) hfrac_le (by linarith)
    calc ((1 / α) ^ (α * (n : ℝ)) * (1 / (1 - α)) ^ ((1 - α) * (n : ℝ))) *
          (α / (1 - α)) ^ (α * (n : ℝ) - (s : ℝ))
        ≤ ((1 / α) ^ (α * (n : ℝ)) * (1 / (1 - α)) ^ ((1 - α) * (n : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := mul_one _
  have h3 : (1 / α) ^ (α * (n : ℝ)) * (1 / (1 - α)) ^ ((1 - α) * (n : ℝ)) =
      (2 : ℝ) ^ (binEntropy α * (n : ℝ)) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), two_rpow_binEntropy h0 (by linarith),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  exact (h1.trans h2).trans h3.le

/-- Sum of binomial coefficients up to `s ≤ α * n` is at most `(n + 1) * 2 ^ (binEntropy α * n)`. -/
theorem sum_choose_le_mul_two_rpow_binEntropy {α : ℝ} (h0 : 0 < α) (hhalf : α ≤ 1 / 2)
    {n s : ℕ} (hs : (s : ℝ) ≤ α * (n : ℝ)) :
    ((∑ j ∈ Finset.range (s + 1), Nat.choose n j : ℕ) : ℝ) ≤
      ((n : ℝ) + 1) * (2 : ℝ) ^ (binEntropy α * (n : ℝ)) := by
  have hsn : s ≤ n := by
    have : (s : ℝ) ≤ (n : ℝ) := hs.trans (by nlinarith)
    exact_mod_cast this
  rw [Nat.cast_sum]
  calc ∑ j ∈ Finset.range (s + 1), (Nat.choose n j : ℝ)
      ≤ ∑ _j ∈ Finset.range (s + 1), (2 : ℝ) ^ (binEntropy α * (n : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact choose_le_two_rpow_binEntropy h0 hhalf ((Nat.cast_le.mpr hjle).trans hs)
    _ = ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (binEntropy α * (n : ℝ)) := by
        simp [Finset.sum_const]
    _ ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (binEntropy α * (n : ℝ)) := by
        gcongr
        exact_mod_cast Nat.add_le_add_right hsn 1

/-! ## Exact Root Existence for FAS Boosting and Pathwidth Balance -/

/-- The FAS boosting function `f(γ) = (γ log₂ γ - (γ - 1) log₂ (γ - 1)) / (γ - 1)` from
`main.tex` L440. -/
noncomputable def fasBoostLHS (γ : ℝ) : ℝ :=
  (γ * Real.logb 2 γ - (γ - 1) * Real.logb 2 (γ - 1)) / (γ - 1)

theorem fasBoostLHS_eq_binEntropy {γ : ℝ} (hγ : 1 < γ) :
    fasBoostLHS γ = binEntropy (1 / γ) / (1 - 1 / γ) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have h1inv : 1 - 1 / γ = (γ - 1) / γ := by field_simp
  rw [fasBoostLHS, binEntropy, h1inv, Real.logb_div one_ne_zero hγ0.ne', Real.logb_one, zero_sub,
    Real.logb_div hγ1.ne' hγ0.ne']
  field_simp
  ring

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Existence of the root `γ > 2` (and `α = 1 / γ ∈ (0, 1 / 2)`) of the FAS boosting equation
`(γ log₂ γ - (γ - 1) log₂ (γ - 1)) / (γ - 1) = 1 - log₂ (2 - δ)` (`main.tex` L440–444). -/
theorem exists_fas_boost_alpha {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧
      fasBoostLHS (1 / α) = 1 - Real.logb 2 (2 - δ) ∧
      binEntropy α + (1 - α) * Real.logb 2 (2 - δ) = 1 - α := by
  set rhs := 1 - Real.logb 2 (2 - δ)
  have h2δ_gt1 : 1 < 2 - δ := by linarith
  have h2δ_lt2 : 2 - δ < 2 := by linarith
  have hlog_pos : 0 < Real.logb 2 (2 - δ) := Real.logb_pos (by norm_num) h2δ_gt1
  have hlog_lt1 : Real.logb 2 (2 - δ) < 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
    simpa using h2δ_lt2
  have hrhs_pos : 0 < rhs := by dsimp [rhs]; linarith
  have hrhs_lt2 : rhs < 2 := by dsimp [rhs]; linarith
  -- At `γ = 2`, `fasBoostLHS 2 = 2 > rhs`.
  have hval2 : fasBoostLHS 2 = 2 := by
    rw [fasBoostLHS]
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have hlog1 : Real.logb 2 1 = 0 := Real.logb_one
    norm_num [hlog2, hlog1]
  -- Find `M > 2` with `fasBoostLHS M < rhs` using elementary bounds:
  -- `fasBoostLHS γ = log₂(γ/(γ-1)) + log₂(γ)/(γ-1) ≤ 10 / √(γ - 1)`.
  have hbound : ∀ γ : ℝ, 2 ≤ γ → fasBoostLHS γ ≤ 10 / Real.sqrt (γ - 1) := by
    intro γ hγ
    have hγ1 : 1 ≤ γ - 1 := by linarith
    have hγ1_pos : 0 < γ - 1 := by linarith
    have hγ_pos : 0 < γ := by linarith
    have hsqrt_pos : 0 < Real.sqrt (γ - 1) := Real.sqrt_pos.mpr hγ1_pos
    have hsqrt_ge1 : 1 ≤ Real.sqrt (γ - 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt (γ - 1) := Real.sqrt_le_sqrt hγ1
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
    have hrewrite : fasBoostLHS γ =
        Real.logb 2 (γ / (γ - 1)) + Real.logb 2 γ / (γ - 1) := by
      rw [fasBoostLHS, Real.logb_div hγ_pos.ne' hγ1_pos.ne']
      field_simp; ring
    rw [hrewrite]
    have ht1 : Real.logb 2 (γ / (γ - 1)) ≤ 2 / Real.sqrt (γ - 1) := by
      rw [Real.logb]
      have hlog_le : Real.log (γ / (γ - 1)) ≤ 1 / (γ - 1) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hγ_pos hγ1_pos)
        have hsub : γ / (γ - 1) - 1 = 1 / (γ - 1) := by field_simp; ring
        rwa [hsub] at h
      have hsqrt_le_self : Real.sqrt (γ - 1) ≤ γ - 1 := by
        have hsq : Real.sqrt (γ - 1) * Real.sqrt (γ - 1) = γ - 1 := Real.mul_self_sqrt hγ1_pos.le
        nlinarith
      calc Real.log (γ / (γ - 1)) / Real.log 2
          ≤ (1 / (γ - 1)) / (1 / 2) :=
            div_le_div₀ (by positivity) hlog_le (by norm_num) hlog2_gt.le
        _ = 2 / (γ - 1) := by field_simp
        _ ≤ 2 / Real.sqrt (γ - 1) :=
            div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le_self
    have hsqrt_le : Real.sqrt γ ≤ 2 * Real.sqrt (γ - 1) := by
      have hsq : γ ≤ (2 * Real.sqrt (γ - 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hγ1_pos.le]; linarith
      calc Real.sqrt γ ≤ Real.sqrt ((2 * Real.sqrt (γ - 1)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * Real.sqrt (γ - 1) := Real.sqrt_sq (by positivity)
    have hlogγ_le : Real.log γ ≤ 2 * Real.sqrt γ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hγ_pos)
      have h2 : Real.log γ = 2 * Real.log (Real.sqrt γ) := by
        rw [Real.log_sqrt hγ_pos.le]; ring
      linarith
    have ht2 : Real.logb 2 γ / (γ - 1) ≤ 8 / Real.sqrt (γ - 1) := by
      rw [Real.logb]
      have hlogb_le : Real.log γ / Real.log 2 ≤ 8 * Real.sqrt (γ - 1) := by
        have hnum : Real.log γ ≤ 4 * Real.sqrt (γ - 1) := by linarith
        calc Real.log γ / Real.log 2
            ≤ (4 * Real.sqrt (γ - 1)) / (1 / 2) :=
              div_le_div₀ (by positivity) hnum (by norm_num) hlog2_gt.le
          _ = 8 * Real.sqrt (γ - 1) := by ring
      have hsq : Real.sqrt (γ - 1) * Real.sqrt (γ - 1) = γ - 1 := Real.mul_self_sqrt hγ1_pos.le
      calc (Real.log γ / Real.log 2) / (γ - 1)
          ≤ (8 * Real.sqrt (γ - 1)) / (γ - 1) := div_le_div_of_nonneg_right hlogb_le hγ1_pos.le
        _ = (8 * Real.sqrt (γ - 1)) / (Real.sqrt (γ - 1) * Real.sqrt (γ - 1)) := by rw [hsq]
        _ = 8 / Real.sqrt (γ - 1) := by field_simp [hsqrt_pos.ne']
    have hadd : 2 / Real.sqrt (γ - 1) + 8 / Real.sqrt (γ - 1) = 10 / Real.sqrt (γ - 1) := by ring
    linarith
  set M : ℝ := (20 / rhs) ^ 2 + 2
  have hM_gt2 : 2 < M := by
    have hpos : 0 < (20 / rhs) ^ 2 := by positivity
    dsimp [M]; linarith
  have hM_lt : fasBoostLHS M < rhs := by
    have hsqrtM : 20 / rhs < Real.sqrt (M - 1) := by
      have hlt : (20 / rhs) ^ 2 < M - 1 := by dsimp [M]; linarith
      calc 20 / rhs = Real.sqrt ((20 / rhs) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt (M - 1) := Real.sqrt_lt_sqrt (by positivity) hlt
    have h1 := hbound M hM_gt2.le
    have h2 : 10 / Real.sqrt (M - 1) < 10 / (20 / rhs) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hsqrtM
    have h3 : 10 / (20 / rhs) = rhs / 2 := by field_simp; ring
    linarith
  have hcont : ContinuousOn fasBoostLHS (Set.Icc 2 M) := by
    unfold fasBoostLHS
    refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact continuousOn_id.mul
          ((Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [hx.1])).div_const _)
      · refine (continuousOn_id.sub continuousOn_const).mul ?_
        have hsub : ContinuousOn (fun x : ℝ ↦ x - 1) (Set.Icc 2 M) :=
          continuousOn_id.sub continuousOn_const
        have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (x - 1)) (Set.Icc 2 M) :=
          Real.continuousOn_log.comp hsub fun x hx ↦ ne_of_gt (by linarith [hx.1])
        exact hlog.div_const _
    · intro x hx; linarith [hx.1]
  have hmem : rhs ∈ Set.Icc (fasBoostLHS M) (fasBoostLHS 2) :=
    ⟨hM_lt.le, by linarith [hval2, hrhs_lt2]⟩
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc' hM_gt2.le hcont hmem
  have hγ_gt2 : 2 < γ := by
    refine lt_of_le_of_ne hγ_mem.1 ?_
    rintro rfl
    linarith [hval2, hγ_eq, hrhs_lt2]
  refine ⟨1 / γ, by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · rw [one_div_one_div]
    exact hγ_eq
  · have hbe := fasBoostLHS_eq_binEntropy (by linarith : 1 < γ)
    have h1a : 0 < 1 - 1 / γ := by
      have : 1 / γ < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hmul : binEntropy (1 / γ) = (1 - 1 / γ) * fasBoostLHS γ := by
      rw [hbe, mul_div_cancel₀ _ h1a.ne']
    rw [hmul, hγ_eq]
    dsimp [rhs]
    ring

/-- Effective step bound for the Feedback Arc Set boosting induction (`thm:fas` and weighted
`thm:fas`): given `0 < δ < 1` and any polynomial degree `d`, there exist `α ∈ (0, 1 / 2)`,
`δ' ∈ (0, 1)`, and `C > 0` such that for all `n : ℕ` and `s = ⌊α * n⌋`, both the prefix-DP
binomial sum `((n + 1)^d) * ∑_{j ≤ s} C(n, j)` and the recursive branch cost
`((n + 1)^d) * C(n, s) * (2 - δ)^(n - s)` are bounded by `C * (2 - δ')^n`. -/
theorem exists_fas_boost_step_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (d : ℕ) :
    ∃ (α δ' C : ℝ), 0 < α ∧ α < 1 / 2 ∧ 0 < δ' ∧ δ' < 1 ∧ 0 < C ∧
      ∀ n : ℕ,
        let s := Nat.floor (α * (n : ℝ))
        ((n : ℝ) + 1) ^ d * ((∑ j ∈ Finset.range (s + 1), Nat.choose n j : ℕ) : ℝ) ≤
          C * (2 - δ') ^ n ∧
        ((n : ℝ) + 1) ^ d * (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s) ≤
          C * (2 - δ') ^ n ∧
        ((n : ℝ) + 1) ^ d * (2 : ℝ) ^ (n - s) ≤
          C * (2 - δ') ^ n := by
  obtain ⟨α, hα0, hαhalf, -, hbal⟩ := exists_fas_boost_alpha hδ0 hδ1
  set base : ℝ := (2 : ℝ) ^ (1 - α)
  have h1a_pos : 0 < 1 - α := by linarith
  have hbase_ge1 : 1 ≤ base := by
    dsimp [base]
    exact Real.one_le_rpow (by norm_num) h1a_pos.le
  have hbase_lt2 : base < 2 := by
    dsimp [base]
    calc (2 : ℝ) ^ (1 - α) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  set ε : ℝ := (2 - base) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  set δ' : ℝ := (2 - base) / 2
  have hδ'0 : 0 < δ' := hε_pos
  have hδ'1 : δ' < 1 := by dsimp [δ']; linarith
  have hbase_add : base + ε = 2 - δ' := by dsimp [ε, δ']; ring
  obtain ⟨C0, hC0, hpoly⟩ := exists_poly_mul_pow_le_pow hbase_ge1 hε_pos (d + 1)
  refine ⟨α, δ', 2 * C0, hα0, hαhalf, hδ'0, hδ'1, by positivity, fun n ↦ ?_⟩
  set s : ℕ := Nat.floor (α * (n : ℝ))
  have hs_le : (s : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg n))
  have h2δ_gt1 : 1 < 2 - δ := by linarith
  have hlog_pos : 0 < Real.logb 2 (2 - δ) := Real.logb_pos (by norm_num) h2δ_gt1
  have hbe_lt : binEntropy α ≤ 1 - α := by nlinarith
  have hbase_pow : (2 : ℝ) ^ ((1 - α) * (n : ℝ)) = base ^ n := by
    dsimp [base]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨?_, ?_, ?_⟩
  · have hsum := sum_choose_le_mul_two_rpow_binEntropy hα0 hαhalf.le hs_le
    have hpow_le : (2 : ℝ) ^ (binEntropy α * (n : ℝ)) ≤ base ^ n := by
      rw [← hbase_pow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    calc ((n : ℝ) + 1) ^ d * ((∑ j ∈ Finset.range (s + 1), Nat.choose n j : ℕ) : ℝ)
        ≤ ((n : ℝ) + 1) ^ d * (((n : ℝ) + 1) * (2 : ℝ) ^ (binEntropy α * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((n : ℝ) + 1) ^ (d + 1) * (2 : ℝ) ^ (binEntropy α * (n : ℝ)) := by ring
      _ ≤ ((n : ℝ) + 1) ^ (d + 1) * base ^ n :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ C0 * (base + ε) ^ n := hpoly n
      _ = C0 * (2 - δ') ^ n := by rw [hbase_add]
      _ ≤ 2 * C0 * (2 - δ') ^ n := by
          have : 0 ≤ (2 - δ') ^ n := pow_nonneg (by linarith) n
          nlinarith
  · have hch := choose_le_two_rpow_binEntropy hα0 hαhalf.le hs_le
    have hsn : s ≤ n := by
      have : (s : ℝ) ≤ (n : ℝ) := hs_le.trans (by nlinarith)
      exact_mod_cast this
    have hns_lt : ((n - s : ℕ) : ℝ) ≤ (1 - α) * (n : ℝ) + 1 := by
      rw [Nat.cast_sub hsn]
      have hfloor_gt : α * (n : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one (α * (n : ℝ))
      linarith
    have hpow2 : (2 - δ) ^ (n - s) ≤ 2 * (2 : ℝ) ^ ((1 - α) * Real.logb 2 (2 - δ) * (n : ℝ)) := by
      rw [← Real.rpow_natCast (2 - δ) (n - s)]
      have hstep1 : (2 - δ) ^ ((n - s : ℕ) : ℝ) ≤ (2 - δ) ^ ((1 - α) * (n : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le h2δ_gt1.le hns_lt
      have hstep2 : (2 - δ) ^ ((1 - α) * (n : ℝ) + 1) =
          (2 - δ) * (2 - δ) ^ ((1 - α) * (n : ℝ)) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      have hstep3 : (2 - δ) ^ ((1 - α) * (n : ℝ)) =
          (2 : ℝ) ^ ((1 - α) * Real.logb 2 (2 - δ) * (n : ℝ)) := by
        have h2eq : (2 : ℝ) ^ Real.logb 2 (2 - δ) = 2 - δ :=
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
        conv_lhs => rw [← h2eq]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have hnonneg : 0 ≤ (2 : ℝ) ^ ((1 - α) * Real.logb 2 (2 - δ) * (n : ℝ)) := by positivity
      calc (2 - δ) ^ ((n - s : ℕ) : ℝ)
          ≤ (2 - δ) * (2 : ℝ) ^ ((1 - α) * Real.logb 2 (2 - δ) * (n : ℝ)) := by
            rw [← hstep3, ← hstep2]; exact hstep1
        _ ≤ 2 * (2 : ℝ) ^ ((1 - α) * Real.logb 2 (2 - δ) * (n : ℝ)) := by nlinarith
    have hprod : (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s) ≤ 2 * base ^ n := by
      calc (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s)
          ≤ (2 : ℝ) ^ (binEntropy α * (n : ℝ)) *
              (2 * (2 : ℝ) ^ ((1 - α) * Real.logb 2 (2 - δ) * (n : ℝ))) :=
            mul_le_mul hch hpow2 (by positivity) (by positivity)
        _ = 2 * ((2 : ℝ) ^ (binEntropy α * (n : ℝ)) *
              (2 : ℝ) ^ ((1 - α) * Real.logb 2 (2 - δ) * (n : ℝ))) := by ring
        _ = 2 * (2 : ℝ) ^ ((binEntropy α + (1 - α) * Real.logb 2 (2 - δ)) * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2; ring
        _ = 2 * base ^ n := by rw [hbal, hbase_pow]
    have hpow_d : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ (d + 1) := by
      rw [pow_succ]
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) d]
    calc ((n : ℝ) + 1) ^ d * (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s)
        = ((n : ℝ) + 1) ^ d * ((Nat.choose n s : ℝ) * (2 - δ) ^ (n - s)) := by ring
      _ ≤ ((n : ℝ) + 1) ^ (d + 1) * (2 * base ^ n) :=
          mul_le_mul hpow_d hprod (by positivity) (by positivity)
      _ = 2 * (((n : ℝ) + 1) ^ (d + 1) * base ^ n) := by ring
      _ ≤ 2 * (C0 * (base + ε) ^ n) :=
          mul_le_mul_of_nonneg_left (hpoly n) (by norm_num)
      _ = 2 * C0 * (2 - δ') ^ n := by rw [hbase_add]; ring
  · have hsn : s ≤ n := by
      have : (s : ℝ) ≤ (n : ℝ) := hs_le.trans (by nlinarith)
      exact_mod_cast this
    have hns_lt : ((n - s : ℕ) : ℝ) ≤ (1 - α) * (n : ℝ) + 1 := by
      rw [Nat.cast_sub hsn]
      have hfloor_gt : α * (n : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one (α * (n : ℝ))
      linarith
    have h2pow : (2 : ℝ) ^ (n - s) ≤ 2 * base ^ n := by
      rw [← Real.rpow_natCast (2 : ℝ) (n - s), ← hbase_pow]
      calc (2 : ℝ) ^ ((n - s : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((1 - α) * (n : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hns_lt
        _ = (2 : ℝ) ^ ((1 - α) * (n : ℝ)) * 2 := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
        _ = 2 * (2 : ℝ) ^ ((1 - α) * (n : ℝ)) := by ring
    have hpow_d : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ (d + 1) := by
      rw [pow_succ]
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) d]
    calc ((n : ℝ) + 1) ^ d * (2 : ℝ) ^ (n - s)
        ≤ ((n : ℝ) + 1) ^ (d + 1) * (2 * base ^ n) :=
          mul_le_mul hpow_d h2pow (by positivity) (by positivity)
      _ = 2 * (((n : ℝ) + 1) ^ (d + 1) * base ^ n) := by ring
      _ ≤ 2 * (C0 * (base + ε) ^ n) := mul_le_mul_of_nonneg_left (hpoly n) (by norm_num)
      _ = 2 * C0 * (2 - δ') ^ n := by rw [hbase_add]; ring

/-- Elementary upper bound `binEntropy α ≤ 6 * √α` on `(0, 1)`. -/
theorem binEntropy_le_six_sqrt {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    binEntropy α ≤ 6 * Real.sqrt α := by
  have h1a : 0 < 1 - α := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr h0
  -- `-α log α = 2 * α * log (1 / √α) ≤ 2 * α * (1 / √α) = 2 * √α`.
  have ht1 : -(α * Real.log α) ≤ 2 * Real.sqrt α := by
    have hlog_inv : Real.log (1 / Real.sqrt α) ≤ 1 / Real.sqrt α := by
      have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsqrt_pos)
      linarith
    have heq : -(α * Real.log α) = 2 * α * Real.log (1 / Real.sqrt α) := by
      rw [Real.log_div one_ne_zero hsqrt_pos.ne', Real.log_one, zero_sub,
        Real.log_sqrt h0.le]
      ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hlog_inv (show (0 : ℝ) ≤ 2 * α by positivity)
    have hsimp : 2 * α * (1 / Real.sqrt α) = 2 * Real.sqrt α := by
      have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt h0.le
      calc 2 * α * (1 / Real.sqrt α)
          = 2 * (Real.sqrt α * Real.sqrt α) * (1 / Real.sqrt α) := by rw [hsq]
        _ = 2 * Real.sqrt α := by field_simp [hsqrt_pos.ne']
    linarith
  -- `-(1 - α) log (1 - α) = (1 - α) log (1 / (1 - α)) ≤ (1 - α) * (α / (1 - α)) = α ≤ √α`.
  have ht2 : -((1 - α) * Real.log (1 - α)) ≤ Real.sqrt α := by
    have hlog_inv : Real.log (1 / (1 - α)) ≤ α / (1 - α) := by
      have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1a)
      have hsub : 1 / (1 - α) - 1 = α / (1 - α) := by field_simp; ring
      rwa [hsub] at h
    have heq : -((1 - α) * Real.log (1 - α)) = (1 - α) * Real.log (1 / (1 - α)) := by
      rw [Real.log_div one_ne_zero h1a.ne', Real.log_one, zero_sub]; ring
    rw [heq]
    have hmul : (1 - α) * Real.log (1 / (1 - α)) ≤ α := by
      calc (1 - α) * Real.log (1 / (1 - α))
          ≤ (1 - α) * (α / (1 - α)) := mul_le_mul_of_nonneg_left hlog_inv h1a.le
        _ = α := by field_simp [h1a.ne']
    have hα_le_sqrt : α ≤ Real.sqrt α := by
      have hsq : α ≤ Real.sqrt α := by
        have h1' : α * α ≤ α := by nlinarith
        calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq h0.le).symm
          _ ≤ Real.sqrt α := Real.sqrt_le_sqrt (by rw [sq]; exact h1')
      exact hsq
    linarith
  have hbe : binEntropy α = (-(α * Real.log α) + -((1 - α) * Real.log (1 - α))) / Real.log 2 := by
    rw [binEntropy, Real.logb, Real.logb]
    ring
  rw [hbe]
  calc (-(α * Real.log α) + -((1 - α) * Real.log (1 - α))) / Real.log 2
      ≤ (3 * Real.sqrt α) / (1 / 2) :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) hlog2_gt.le
    _ = 6 * Real.sqrt α := by ring

/-- Existence of the balancing root `α ∈ (0, 1 / 2)` solving `2 ^ h₂(α) = B ^ (1 - α)` for any
exact-solver base `1 < B ≤ 2` (`main.tex` Theorem 2, L690). -/
theorem exists_dpw_balance_alpha {B : ℝ} (hB1 : 1 < B) (hB2 : B ≤ 2) :
    ∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧ (2 : ℝ) ^ binEntropy α = B ^ (1 - α) := by
  set L : ℝ := Real.logb 2 B
  have hL0 : 0 < L := Real.logb_pos (by norm_num) hB1
  have hL1 : L ≤ 1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
    simpa using hB2
  let g : ℝ → ℝ := fun α ↦ binEntropy α - (1 - α) * L
  set α₁ : ℝ := min (1 / 4) ((L / 24) ^ 2)
  have hα₁_pos : 0 < α₁ := lt_min (by norm_num) (by positivity)
  have hα₁_le : α₁ ≤ 1 / 4 := min_le_left _ _
  have hα₁_lt_half : α₁ < 1 / 2 := by linarith
  have hsqrt_le : Real.sqrt α₁ ≤ L / 24 := by
    calc Real.sqrt α₁ ≤ Real.sqrt ((L / 24) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = L / 24 := Real.sqrt_sq (by positivity)
  have hg1 : g α₁ < 0 := by
    dsimp [g]
    have hbe := binEntropy_le_six_sqrt hα₁_pos (by linarith)
    nlinarith
  have hg_half : 0 < g (1 / 2) := by
    dsimp [g]
    have hbe_half : binEntropy (1 / 2) = 1 := by
      rw [binEntropy]
      have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      norm_num [hlog]
    nlinarith
  have hcont : ContinuousOn g (Set.Icc α₁ (1 / 2)) := by
    refine ContinuousOn.sub ?_ ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
    unfold binEntropy
    refine ContinuousOn.neg (ContinuousOn.add ?_ ?_)
    · exact continuousOn_id.mul
        ((Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [hx.1])).div_const _)
    · refine (continuousOn_const.sub continuousOn_id).mul ?_
      have hsub : ContinuousOn (fun x : ℝ ↦ 1 - x) (Set.Icc α₁ (1 / 2)) :=
        continuousOn_const.sub continuousOn_id
      have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Set.Icc α₁ (1 / 2)) :=
        Real.continuousOn_log.comp hsub fun x hx ↦ ne_of_gt (by linarith [hx.2])
      exact hlog.div_const _
  obtain ⟨α, hα_mem, hα_eq⟩ :=
    intermediate_value_Icc hα₁_lt_half.le hcont ⟨hg1.le, hg_half.le⟩
  have hα0 : 0 < α := lt_of_lt_of_le hα₁_pos hα_mem.1
  have hαhalf : α < 1 / 2 := by
    refine lt_of_le_of_ne hα_mem.2 ?_
    rintro rfl
    linarith [hα_eq, hg_half]
  refine ⟨α, hα0, hαhalf, ?_⟩
  have hbe_eq : binEntropy α = (1 - α) * Real.logb 2 B := by
    dsimp [g, L] at hα_eq; linarith
  rw [hbe_eq, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

/-- Rational witnesses for Theorem 2 (`main.tex` L690–694): at `α = 9 / 44`, both `2 ^ h₂(α)` and
`1.89 ^ (1 - α)` are strictly below `1.66`. -/
theorem dpw_189_rational_bounds :
    let α : ℝ := 9 / 44
    0 < α ∧ α < 1 / 2 ∧
      (2 : ℝ) ^ binEntropy α < 166 / 100 ∧
      (189 / 100 : ℝ) ^ (1 - α) < 166 / 100 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [two_rpow_binEntropy (by norm_num) (by norm_num)]
    have hpow : (((1 / (9 / 44 : ℝ)) ^ (9 / 44 : ℝ) *
        (1 / (1 - 9 / 44 : ℝ)) ^ (1 - 9 / 44 : ℝ)) ^ (44 : ℕ)) < (166 / 100 : ℝ) ^ (44 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      have h1 : (9 / 44 : ℝ) * (44 : ℕ) = (9 : ℕ) := by norm_num
      have h2 : (1 - 9 / 44 : ℝ) * (44 : ℕ) = (35 : ℕ) := by norm_num
      rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 44 (by norm_num) hpow
  · have hpow : (((189 / 100 : ℝ) ^ (1 - 9 / 44 : ℝ)) ^ (44 : ℕ)) <
        (166 / 100 : ℝ) ^ (44 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h1 : (1 - 9 / 44 : ℝ) * (44 : ℕ) = (35 : ℕ) := by norm_num
      rw [h1, Real.rpow_natCast]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 44 (by norm_num) hpow

/-- Rational witnesses for the unconditional `B = 2` instantiation of Theorem 2: at `α = 5 / 22`,
both `2 ^ h₂(α)` and `2 ^ (1 - α)` are strictly below `1.71`. -/
theorem dpw_2_rational_bounds :
    let α : ℝ := 5 / 22
    0 < α ∧ α < 1 / 2 ∧
      (2 : ℝ) ^ binEntropy α < 171 / 100 ∧
      (2 : ℝ) ^ (1 - α) < 171 / 100 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [two_rpow_binEntropy (by norm_num) (by norm_num)]
    have hpow : (((1 / (5 / 22 : ℝ)) ^ (5 / 22 : ℝ) *
        (1 / (1 - 5 / 22 : ℝ)) ^ (1 - 5 / 22 : ℝ)) ^ (22 : ℕ)) < (171 / 100 : ℝ) ^ (22 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      have h1 : (5 / 22 : ℝ) * (22 : ℕ) = (5 : ℕ) := by norm_num
      have h2 : (1 - 5 / 22 : ℝ) * (22 : ℕ) = (17 : ℕ) := by norm_num
      rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 22 (by norm_num) hpow
  · have hpow : (((2 : ℝ) ^ (1 - 5 / 22 : ℝ)) ^ (22 : ℕ)) < (171 / 100 : ℝ) ^ (22 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h1 : (1 - 5 / 22 : ℝ) * (22 : ℕ) = (17 : ℕ) := by norm_num
      rw [h1, Real.rpow_natCast]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 22 (by norm_num) hpow

/-! ## Operational Step-Cost Primitives -/

/-- Step cost of executing one `N × N` Boolean matrix multiplication via `matMulCircuit N` plus
scanning the `N × N` output matrix. -/
noncomputable def matMulStepCost (N : ℕ) : ℕ :=
  minMatMulCircuitSize N + N * N + 1

theorem exists_matMulStepCost_le {τ : ℝ} (hτ : matMulExponent < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → (matMulStepCost N : ℝ) ≤ c * (N : ℝ) ^ τ := by
  obtain ⟨c0, hc0, hC⟩ := exists_minMatMulCircuitSize_le hτ
  refine ⟨c0 + 2, by positivity, fun N hN ↦ ?_⟩
  have h2le : (2 : ℝ) ≤ τ := le_of_lt (lt_of_le_of_lt two_le_matMulExponent hτ)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : ((N * N : ℕ) : ℝ) ≤ (N : ℝ) ^ τ := by
    rw [Nat.cast_mul, ← sq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; exact h2le)
  have h1le : (1 : ℝ) ≤ (N : ℝ) ^ τ := Real.one_le_rpow hN1 (by linarith)
  simp only [matMulStepCost, Nat.cast_add, Nat.cast_one]
  linarith [hC N hN]

/-- Operational step cost of layer-by-layer subset-ordering dynamic programming over all subsets
of `Fin n` of cardinality `≤ s`, accounting for `O(n^2 · wordBits wmax)` transition work per
state. -/
def subsetDPStepCost (n s wmax : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (s + 1), Nat.choose n j) * ((n + 1) * (n + 1) * wordBits wmax)

theorem subsetDPStepCost_eq (n s wmax : ℕ) :
    subsetDPStepCost n s wmax =
      (∑ j ∈ Finset.range (s + 1), Nat.choose n j) * ((n + 1) * (n + 1) * wordBits wmax) := by
  simp [subsetDPStepCost]

theorem subsetDPStepCost_full_le (n wmax : ℕ) :
    subsetDPStepCost n n wmax ≤ 2 ^ n * ((n + 1) * (n + 1) * wordBits wmax) := by
  unfold subsetDPStepCost
  exact Nat.mul_le_mul_right _ (by rw [Nat.sum_range_choose])

end Papers.arxiv_2502_10909
