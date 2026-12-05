module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilijas Farah, "Games in the matrix:
   Director's cut", arXiv:2511.07456 (v1), https://arxiv.org/abs/2511.07456v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07456.UltraproductFactors

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Source Discrepancies and Counterexamples for `arXiv:2511.07456v1`

This module formalizes compiling counterexamples on genuine carriers for three mathematical
discrepancies in `games-in-the-matrix.tex` (`arXiv:2511.07456v1`):

1. **Line 315 (`singleEntry_m_counterexample`)**: the text states that an `m × m` matrix `a` with
   `m` in one entry and `0` in all other entries satisfies `‖a‖_HS = 1` and `‖a‖_OP = m`. In fact
   `‖a‖_OP = m` and `‖a‖_HS = √m ≠ 1` for every `m ≥ 2`, whereas putting `√m` in one entry gives
   `‖a‖_HS = 1` and `‖a‖_OP = √m`.
2. **Line 348 (`quarter_threshold_counterexample`)**: the proof of Theorem `\ref{T.evenodd}` states
   that if `b ∈ M_m(ℂ)` satisfies `‖b^* b - (b^* b)^2‖_OP < 1/4` and
   `‖b b^* + b^* b - 1_m‖_OP < 1/4`, then some `v ∈ M_m(ℂ)` satisfies `v^* v = (v^* v)^2` and
   `v^* v + v v^* = 1_m`. In odd dimension `m = 3`, `b = (7/10) • 1_3` satisfies `‖b‖_OP = 7/10 ≤ 1`
   and both `< 1/4` bounds (`2499/10000 < 1/4` and `1/50 < 1/4`), yet no `v ∈ M_3(ℂ)` satisfies
   `v^* v + v v^* = 1_3`. Replacing `1/4` by any `δ < √5 - 2` (for instance `1/5`) repairs the
   argument.
3. **Line 474 (`unbounded_hs_vanishing_not_ideal`)**: `c_U(M)` is written as
   `{(a_m) ∈ ∏_m M_m : lim_{m → U} ‖a‖_HS = 0}` over the unrestricted product `∏_m M_m` rather than
   inside the operator-norm-bounded algebra `M`. Over `∏_m M_{m+1}(ℂ)`, the sequence
   `a_m = (m + 1)^{1/4} e_{0,0}` has `‖a_m‖_HS = (m + 1)^{-1/4} → 0` along every nonprincipal
   ultrafilter `U`, yet `‖a_m‖_OP = (m + 1)^{1/4} → ∞` (`a ∉ MatrixSeqAlg`) and
   `‖a_m^2‖_HS = 1` does not tend to `0`.

## Main declarations

- `singleEntry_m_counterexample`, `singleEntry_two_counterexample`: counterexamples and sharp
  `√m` repair for line 315.
- `quarter_threshold_counterexample`, `quarter_threshold_repaired_fifth`: counterexample in `M_3(ℂ)`
  and repaired obstruction for line 348.
- `unboundedHSSeq`, `unboundedHSSeq_opNorm`, `unboundedHSSeq_hsNorm`, `unboundedHSSeq_sq_hsNorm`,
  `unbounded_hs_vanishing_not_ideal`: counterexample over `∏_m M_{m+1}(ℂ)` for line 474.

## Source correspondence

- `games-in-the-matrix.tex` (`arXiv:2511.07456v1`), lines 315,
  348, and 474.
-/

public section

noncomputable section

open Filter CStarAlgebra
open scoped Topology Matrix ComplexOrder

namespace Papers.arxiv_2511_07456

/-! ### 1. Line 315: Single-Entry Normalization Discrepancy -/

section Line315Erratum

/-- **Counterexample to `games-in-the-matrix.tex` (`arXiv:2511.07456v1`), line 315**: for every
`m ≥ 2` and any entry position `(i₀, j₀)`, the `m × m` matrix `a` with `m` at `(i₀, j₀)` and `0`
elsewhere has `opNorm a = m` and `hsNorm a = √m ≠ 1`, whereas putting `√m` at `(i₀, j₀)` gives
`hsNorm b = 1` and `opNorm b = √m`. -/
theorem singleEntry_m_counterexample {m : ℕ} (hm : 2 ≤ m) (i₀ j₀ : Fin m) :
    let a : Matrix (Fin m) (Fin m) ℂ := Matrix.single i₀ j₀ (m : ℂ)
    let b : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.single i₀ j₀ ((Real.sqrt (m : ℝ) : ℝ) : ℂ)
    opNorm a = (m : ℝ) ∧ hsNorm a = Real.sqrt (m : ℝ) ∧ 1 < hsNorm a ∧ hsNorm a ≠ 1 ∧
      hsNorm b = 1 ∧ opNorm b = Real.sqrt (m : ℝ) := by
  intro a b
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have ha_op : opNorm a = (m : ℝ) := by
    rw [singleEntry_opNorm, Complex.norm_natCast]
  have ha_hs : hsNorm a = Real.sqrt (m : ℝ) := by
    rw [singleEntry_hsNorm, Complex.norm_natCast, div_eq_iff hsqrt_pos.ne',
      Real.mul_self_sqrt hmpos.le]
  have hgt1 : 1 < hsNorm a := by
    rw [ha_hs, Real.lt_sqrt zero_le_one]; linarith
  have hnorm_b : ‖((Real.sqrt (m : ℝ) : ℝ) : ℂ)‖ = Real.sqrt (m : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  refine ⟨ha_op, ha_hs, hgt1, hgt1.ne', ?_, ?_⟩
  · rw [singleEntry_hsNorm, hnorm_b, div_self hsqrt_pos.ne']
  · rw [singleEntry_opNorm, hnorm_b]

/-- Explicit `2 × 2` specialization of `singleEntry_m_counterexample`: `![![2, 0], ![0, 0]]` has
`opNorm = 2` and `hsNorm = √2 ≠ 1`. -/
theorem singleEntry_two_counterexample :
    let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 2
    opNorm a = 2 ∧ hsNorm a = Real.sqrt 2 ∧ hsNorm a ≠ 1 := by
  have h := singleEntry_m_counterexample (m := 2) le_rfl 0 0
  simpa using ⟨h.1, h.2.1, h.2.2.2.1⟩

end Line315Erratum

/-! ### 2. Line 348: `1/4` Approximate Partial Isometry Threshold Discrepancy -/

section Line348Erratum

/-- **Counterexample to `games-in-the-matrix.tex` (`arXiv:2511.07456v1`), line 348**: in odd
dimension `3`, the scalar matrix `b = (7 / 10) • 1_3` lies in the operator unit ball
(`opNorm b ≤ 1`) and satisfies both `opNorm (bᴴ * b - (bᴴ * b)^2) < 1 / 4` and
`opNorm (b * bᴴ + bᴴ * b - 1) < 1 / 4`, yet no `v ∈ M_3(ℂ)` satisfies `vᴴ * v + v * vᴴ = 1`
(whether or not `v` is a partial isometry). -/
theorem quarter_threshold_counterexample :
    let b : Matrix (Fin 3) (Fin 3) ℂ := (7 / 10 : ℂ) • 1
    Odd 3 ∧ opNorm b = 7 / 10 ∧ opNorm b ≤ 1 ∧
      opNorm (bᴴ * b - (bᴴ * b) ^ 2) = 2499 / 10000 ∧
      opNorm (bᴴ * b - (bᴴ * b) ^ 2) < 1 / 4 ∧
      opNorm (b * bᴴ + bᴴ * b - 1) = 1 / 50 ∧
      opNorm (b * bᴴ + bᴴ * b - 1) < 1 / 4 ∧
      (¬ ∃ v : Matrix (Fin 3) (Fin 3) ℂ, IsStarProjection (vᴴ * v) ∧ vᴴ * v + v * vᴴ = 1) ∧
      (¬ ∃ v : Matrix (Fin 3) (Fin 3) ℂ, (vᴴ * v) ^ 2 = vᴴ * v ∧ vᴴ * v + v * vᴴ = 1) := by
  intro b
  have hbase := line348_quarter_counterexample
  have hnorm_c : ∀ c : ℂ, opNorm (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = ‖c‖ := fun c ↦ by
    rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in
    rw [norm_smul, ← opNorm_def, opNorm_one (by norm_num), mul_one]
  have hb_op : opNorm b = 7 / 10 := by
    rw [hnorm_c]; norm_num [Complex.norm_div, Complex.norm_ofNat]
  have hidem_eq : bᴴ * b - (bᴴ * b) ^ 2 = (2499 / 10000 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, sq] <;> norm_num
  have hsum_eq : b * bᴴ + bᴴ * b - 1 = (-1 / 50 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b] <;> norm_num
  have hidem_val : opNorm (bᴴ * b - (bᴴ * b) ^ 2) = 2499 / 10000 := by
    rw [hidem_eq, hnorm_c]; norm_num [Complex.norm_div, Complex.norm_ofNat]
  have hsum_val : opNorm (b * bᴴ + bᴴ * b - 1) = 1 / 50 := by
    rw [hsum_eq, hnorm_c]; norm_num [norm_neg, Complex.norm_div, Complex.norm_ofNat]
  refine ⟨hbase.1, hb_op, hbase.2.1, hidem_val, hbase.2.2.1, hsum_val,
    by rw [hsum_val]; norm_num, ?_, hbase.2.2.2.2⟩
  rw [exists_partialIsometry_sum_eq_one_iff 3]
  exact Nat.not_even_iff_odd.mpr hbase.1

/-- **Repaired threshold for line 348**: tightening `< 1 / 4` to `< 1 / 5` (or any
`δ < Real.sqrt 5 - 2`) rules out all odd dimensions `l`. -/
theorem quarter_threshold_repaired_fifth {l : ℕ} (hl : Odd l)
    (b : Matrix (Fin l) (Fin l) ℂ) (hb : opNorm b ≤ 1)
    (hidem : opNorm (bᴴ * b - (bᴴ * b) ^ 2) < 1 / 5)
    (hsum : opNorm (b * bᴴ + bᴴ * b - 1) < 1 / 5) : False := by
  have hcomm : bᴴ * b + b * bᴴ - 1 = b * bᴴ + bᴴ * b - 1 := by abel
  exact odd_dim_partialIsometry_obstruction_fifth hl b hb hidem (hcomm ▸ hsum)

end Line348Erratum

/-! ### 3. Line 474: Unrestricted Product vs. Bounded Sequence Algebra in `c_U(M)` -/

section Line474Erratum

/-- Sequence `a_m = (m + 1)^{1/4} e_{0,0}` in the unrestricted product
`∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ`. -/
def unboundedHSSeq (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  (((m + 1 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) • Matrix.single (0 : Fin (m + 1)) (0 : Fin (m + 1)) 1

/-- Exact operator norm `opNorm (unboundedHSSeq m) = (m + 1)^{1/4}`. -/
@[simp] theorem unboundedHSSeq_opNorm (m : ℕ) :
    opNorm (unboundedHSSeq m) = (m + 1 : ℝ) ^ (1 / 4 : ℝ) := by
  have hpos : 0 ≤ (m + 1 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [unboundedHSSeq, opNorm_def]; open scoped Matrix.Norms.L2Operator in
  rw [norm_smul, ← opNorm_def, singleEntry_opNorm, norm_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hpos]

/-- Exact normalized Hilbert–Schmidt norm `hsNorm (unboundedHSSeq m) = (m + 1)^{-1/4}`. -/
@[simp] theorem unboundedHSSeq_hsNorm (m : ℕ) :
    hsNorm (unboundedHSSeq m) = (m + 1 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos : 0 ≤ ((m : ℝ) + 1) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hm.le _
  rw [unboundedHSSeq, hsNorm_smul, singleEntry_hsNorm, norm_one, mul_one_div,
    Complex.norm_real, Real.norm_of_nonneg hpos, Nat.cast_add, Nat.cast_one,
    Real.sqrt_eq_rpow, ← Real.rpow_sub hm]
  norm_num

/-- The square `unboundedHSSeq m * unboundedHSSeq m` has constant normalized Hilbert–Schmidt norm
`1` for every `m : ℕ`. -/
@[simp] theorem unboundedHSSeq_sq_hsNorm (m : ℕ) :
    hsNorm (unboundedHSSeq m * unboundedHSSeq m) = 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsq : unboundedHSSeq m * unboundedHSSeq m =
      ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) •
        Matrix.single (0 : Fin (m + 1)) (0 : Fin (m + 1)) 1 := by
    rw [unboundedHSSeq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.single_mul_single_same,
      mul_one]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.rpow_add hm, Real.sqrt_eq_rpow]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm
  rw [hsq, hsNorm_smul, singleEntry_hsNorm, norm_one, mul_one_div, Complex.norm_real,
    Real.norm_of_nonneg hsqrt_pos.le, Nat.cast_add, Nat.cast_one, div_self hsqrt_pos.ne']

/-- **Counterexample to `games-in-the-matrix.tex` (`arXiv:2511.07456v1`), line 474**: over the
unrestricted product `∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ`, the sequence
`a m = (m + 1)^{1/4} e_{0,0}` has `hsNorm (a m) → 0` as `m → ∞` (and hence along every
nonprincipal ultrafilter `U`), yet `a` is not operator-norm bounded (`a ∉ MatrixSeqAlg`) and
`hsNorm (a m * a m) = 1` fails to tend to `0` along `U`. Thus `{a ∈ ∏_m M_{m+1}(ℂ) |
lim_{m → U} ‖a_m‖_HS = 0}` is not an ideal without restricting to `MatrixSeqAlg`. -/
theorem unbounded_hs_vanishing_not_ideal :
    let a : ∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := unboundedHSSeq
    Tendsto (fun m ↦ hsNorm (a m)) atTop (nhds 0) ∧
      (∀ U : Ultrafilter ℕ, IsNonprincipal U → Tendsto (fun m ↦ hsNorm (a m)) U (nhds 0)) ∧
      (∀ C : ℝ, ∃ m : ℕ, C < opNorm (a m)) ∧
      (¬ ∃ x : MatrixSeqAlg, ∀ m : ℕ, seqMat x m = a m) ∧
      (∀ U : Ultrafilter ℕ, ¬ Tendsto (fun m ↦ hsNorm (a m * a m)) U (nhds 0)) := by
  intro a
  have htend_top : Tendsto (fun m : ℕ ↦ hsNorm (a m)) atTop (nhds 0) := by
    simp_rw [a, unboundedHSSeq_hsNorm]
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    exact h1.comp h2
  have hunbdd : ∀ C : ℝ, ∃ m : ℕ, C < opNorm (a m) := by
    intro C
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have htop : Tendsto (fun m : ℕ ↦ opNorm (a m)) atTop atTop := by
      simp_rw [a, unboundedHSSeq_opNorm]; exact h1.comp h2
    exact (tendsto_atTop.mp htop (C + 1)).exists.imp fun m hm ↦ by linarith
  refine ⟨htend_top, fun U hU ↦
      htend_top.mono_left (Nat.cofinite_eq_atTop ▸ isNonprincipal_iff_le_cofinite.mp hU),
    hunbdd, ?_, fun U h0 ↦ ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨m, hm⟩ := hunbdd ‖x‖
    have hle := opNorm_seqMat_le_norm x m
    rw [hx m] at hle
    linarith
  · have h1 : Tendsto (fun m : ℕ ↦ hsNorm (a m * a m)) U (nhds 1) := by
      simp_rw [a, unboundedHSSeq_sq_hsNorm]; exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique h0 h1)

end Line474Erratum

end Papers.arxiv_2511_07456
