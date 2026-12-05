module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amira Abbas, Yanlin Chen, Tuyen Nguyen,
   Ronald de Wolf, "QuantumBoost: A lazy, yet fast, quantum algorithm for learning with weak
   hypotheses", arXiv:2510.05089v1, https://arxiv.org/abs/2510.05089v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05089.AmplitudeEstimation
import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Quantum State Preparation and Mean Estimation (Theorems 13 and 14 of `arXiv:2510.05089`)

This module formalizes the two query-based quantum subroutines used by `QuantumBoost`
(Section 2.4 and Appendix A.1 of `arXiv:2510.05089`):

1. **Quantum State Preparation** (`thm:state_prep`, Izdebski–de Wolf 2020): exact preparation of
   `∑_i √(M_i / |M|) |i⟩` in expected `O(1 / √ε)` queries when `|M| ≥ ε m`.
2. **Quantum Mean Estimation** (`thm:mean_estimate`, Appendix A.1): multiplicative-accuracy mean
   estimation for `x : Fin N → [0, 1]` using `O(log (1 / δ) / (√ε ζ))` queries, together with the
   below-threshold guarantee `μ < ε / 2 ⇒ μ̂ < (1 + ζ / 3) ε` used by quantum noisy binary search.

## Main definitions

- `controlledRotUnitary`, `meanEstUnitary`: single-query controlled-`R_y` rotation and
  mean-encoding unitary `U_v = controlledRotUnitary v ∘ (QFT_N ⊗ I)`.
- `targetQuantumState`: target normalized amplitude-encoded state `∑_i √(M_i / |M|) |i⟩`.
- `meanEstPrecision`: precision parameter `A = ⌈4 / (√ε · ζ)⌉₊`.

## Main results

- `meanEstUnitary_ket_zero`: exact amplitude decomposition of `U_v |0, false⟩`.
- `state_preparation`: **Theorem 13 (`thm:state_prep`, `main.tex:420-425`)**.
- `mean_estimation`: **Theorem 14 (`thm:mean_estimate`, `main.tex:430-432` & `709-741`)**.
-/

public section

open Finset Real Cslib.Quantum
open scoped BigOperators

namespace Papers.arxiv_2510_05089

/-! ### Controlled Rotation Unitary and Mean Encoding -/

section StatePrepAndMeanEst

/-- Fiberwise controlled-`R_y` rotation unitary on `EuclideanSpace ℂ (Fin N × Bool)` encoding
weights `v : Fin N → [0, 1]`:
`|i, false⟩ ↦ √(1 - v i) |i, false⟩ + √(v i) |i, true⟩`.
Each application queries `v i` once. -/
noncomputable def controlledRotUnitary {N : ℕ} (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    EuclideanSpace ℂ (Fin N × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Bool) := by
  let c : Fin N → ℝ := fun i => Real.sqrt (1 - v i)
  let s : Fin N → ℝ := fun i => Real.sqrt (v i)
  have hcs : ∀ i, c i ^ 2 + s i ^ 2 = 1 := fun i => by
    rw [Real.sq_sqrt (sub_nonneg.mpr (hv i).2), Real.sq_sqrt (hv i).1]; ring
  let fwd : EuclideanSpace ℂ (Fin N × Bool) → EuclideanSpace ℂ (Fin N × Bool) := fun Ψ =>
    WithLp.toLp 2 fun p =>
      match p.2 with
      | false => (c p.1 : ℂ) * Ψ.ofLp (p.1, false) - (s p.1 : ℂ) * Ψ.ofLp (p.1, true)
      | true => (s p.1 : ℂ) * Ψ.ofLp (p.1, false) + (c p.1 : ℂ) * Ψ.ofLp (p.1, true)
  let inv : EuclideanSpace ℂ (Fin N × Bool) → EuclideanSpace ℂ (Fin N × Bool) := fun Ψ =>
    WithLp.toLp 2 fun p =>
      match p.2 with
      | false => (c p.1 : ℂ) * Ψ.ofLp (p.1, false) + (s p.1 : ℂ) * Ψ.ofLp (p.1, true)
      | true => -(s p.1 : ℂ) * Ψ.ofLp (p.1, false) + (c p.1 : ℂ) * Ψ.ofLp (p.1, true)
  have hcsC : ∀ i, (c i : ℂ) ^ 2 + (s i : ℂ) ^ 2 = 1 := fun i => by exact_mod_cast hcs i
  refine
    { toLinearEquiv :=
        { toFun := fwd
          map_add' := fun Ψ Φ => by
            ext ⟨i, b⟩; cases b <;> simp only [fwd, PiLp.add_apply] <;> ring
          map_smul' := fun r Ψ => by
            ext ⟨i, b⟩
            cases b <;> simp only [fwd, PiLp.smul_apply, smul_eq_mul,
              RingHom.id_apply] <;> ring
          invFun := inv
          left_inv := fun Ψ => by
            ext ⟨i, b⟩
            cases b <;> simp only [inv, fwd]
            · linear_combination Ψ.ofLp (i, false) * hcsC i
            · linear_combination Ψ.ofLp (i, true) * hcsC i
          right_inv := fun Ψ => by
            ext ⟨i, b⟩
            cases b <;> simp only [inv, fwd]
            · linear_combination Ψ.ofLp (i, false) * hcsC i
            · linear_combination Ψ.ofLp (i, true) * hcsC i }
      norm_map' := fun Ψ => by
        change ‖fwd Ψ‖ = ‖Ψ‖
        have hsq : ‖fwd Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fintype.sum_bool, fwd]
          have hns (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          simp only [hns, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            sub_zero, add_zero]
          linear_combination
            ((Ψ.ofLp (i, false)).re ^ 2 + (Ψ.ofLp (i, false)).im ^ 2 +
              (Ψ.ofLp (i, true)).re ^ 2 + (Ψ.ofLp (i, true)).im ^ 2) * hcs i
        nlinarith [norm_nonneg (fwd Ψ), norm_nonneg Ψ] }

/-- Entrywise evaluation of `controlledRotUnitary`. -/
theorem controlledRotUnitary_apply {N : ℕ} (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (Ψ : EuclideanSpace ℂ (Fin N × Bool)) (i : Fin N) (b : Bool) :
    (controlledRotUnitary v hv Ψ).ofLp (i, b) =
      match b with
      | false => (Real.sqrt (1 - v i) : ℂ) * Ψ.ofLp (i, false) -
          (Real.sqrt (v i) : ℂ) * Ψ.ofLp (i, true)
      | true => (Real.sqrt (v i) : ℂ) * Ψ.ofLp (i, false) +
          (Real.sqrt (1 - v i) : ℂ) * Ψ.ofLp (i, true) := by
  rw [controlledRotUnitary]; cases b <;> rfl

/-- Single-query mean-encoding unitary `U_v = controlledRotUnitary v ∘ (QFT_N ⊗ I)` on
`EuclideanSpace ℂ (Fin N × Bool)` mapping `|0, false⟩` to
`√μ |φ₁, true⟩ + √(1 - μ) |φ₀, false⟩` where `μ = (1 / N) ∑_i v i`. -/
noncomputable def meanEstUnitary {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    EuclideanSpace ℂ (Fin N × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Bool) :=
  (qftOnFirst N hN).trans (controlledRotUnitary v hv)

/-- Action of `meanEstUnitary hN v hv` on `|0, false⟩`: it prepares a state whose flag-`true`
component has squared norm `μ = (1 / N) ∑_i v i` and normalized state `∑_i √(v_i / ∑ v) |i⟩`. -/
theorem meanEstUnitary_ket_zero {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    let μ : ℝ := (∑ i : Fin N, v i) / N
    ∃ φ₁ φ₀ : EuclideanSpace ℂ (Fin N),
      ‖φ₁‖ = 1 ∧ ‖φ₀‖ = 1 ∧
      (0 < ∑ i : Fin N, v i →
        φ₁ = WithLp.toLp 2 fun i => ((Real.sqrt (v i / ∑ j : Fin N, v j) : ℝ) : ℂ)) ∧
      meanEstUnitary hN v hv (ket (⟨0, hN⟩, false)) =
        (Real.sqrt μ : ℂ) • embedFlag true φ₁ +
          (Real.sqrt (1 - μ) : ℂ) • embedFlag false φ₀ := by
  intro μ
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let S : ℝ := ∑ i : Fin N, v i
  let T : ℝ := ∑ i : Fin N, (1 - v i)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hv i).1
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hv i).2
  have hST : S + T = N := by
    simp only [S, T, ← Finset.sum_add_distrib, add_sub_cancel, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  let φ₁ : EuclideanSpace ℂ (Fin N) :=
    if h : 0 < S then WithLp.toLp 2 fun i => ((Real.sqrt (v i / S) : ℝ) : ℂ)
    else ket ⟨0, hN⟩
  let φ₀ : EuclideanSpace ℂ (Fin N) :=
    if h : 0 < T then WithLp.toLp 2 fun i => ((Real.sqrt ((1 - v i) / T) : ℝ) : ℂ)
    else ket ⟨0, hN⟩
  have hφ₁ : ‖φ₁‖ = 1 := by
    simp only [φ₁]
    split_ifs with h
    · have hsq : ‖WithLp.toLp 2 (fun i : Fin N => ((Real.sqrt (v i / S) : ℝ) : ℂ))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (div_nonneg (hv _).1 h.le), ← Finset.sum_div]
        exact div_self h.ne'
      nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin N => ((Real.sqrt (v i / S) : ℝ) : ℂ))]
    · exact norm_ket _
  have hφ₀ : ‖φ₀‖ = 1 := by
    simp only [φ₀]
    split_ifs with h
    · have hsq : ‖WithLp.toLp 2 (fun i : Fin N => ((Real.sqrt ((1 - v i) / T) : ℝ) : ℂ))‖ ^ 2 =
          1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (hv _).2) h.le), ← Finset.sum_div]
        exact div_self h.ne'
      nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin N =>
        ((Real.sqrt ((1 - v i) / T) : ℝ) : ℂ))]
    · exact norm_ket _
  refine ⟨φ₁, φ₀, hφ₁, hφ₀, fun h => by simp only [φ₁, S, h, ↓reduceDIte], ?_⟩
  ext ⟨i, b⟩
  have hqft : ∀ (j : Fin N) (c : Bool),
      (qftOnFirst N hN (ket (⟨0, hN⟩, false))).ofLp (j, c) =
        if c = false then (((Real.sqrt N)⁻¹ : ℝ) : ℂ) else 0 := fun j c => by
    rw [qftOnFirst_apply]
    simp only [ket_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
    cases c
    · simp only [↓reduceIte, and_true, Finset.sum_ite_eq', Finset.mem_univ, Nat.cast_zero,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
    · simp
  simp only [meanEstUnitary, LinearIsometryEquiv.trans_apply, controlledRotUnitary_apply,
    hqft, ↓reduceIte, Bool.true_eq_false, mul_zero, sub_zero, add_zero, PiLp.add_apply,
    PiLp.smul_apply, embedFlag_apply, smul_eq_mul]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    have h1m : 1 - μ = T / N := by simp only [μ]; field_simp [hN0.ne']; linarith
    rw [h1m]
    by_cases hT : 0 < T
    · simp only [φ₀, hT, ↓reduceDIte, PiLp.toLp_apply]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg hT.le hN0.le)]
      congr 1
      have hmul : T / N * ((1 - v i) / T) = (1 - v i) / N := by field_simp [hT.ne', hN0.ne']
      rw [hmul, Real.sqrt_div (sub_nonneg.mpr (hv i).2), div_eq_mul_inv]
    · have hT0' : T = 0 := le_antisymm (not_lt.mp hT) hT0
      have hvi1 : 1 - v i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hv j).2).mp hT0' i
          (Finset.mem_univ i)
      simp [hT0', hvi1]
  · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero]
    by_cases hS : 0 < S
    · simp only [φ₁, hS, ↓reduceDIte, PiLp.toLp_apply]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg hS.le hN0.le)]
      congr 1
      have hmul : S / N * (v i / S) = v i / N := by field_simp [hS.ne', hN0.ne']
      rw [hmul, Real.sqrt_div (hv i).1, div_eq_mul_inv]
    · have hS0' : ∑ j : Fin N, v j = 0 := le_antisymm (not_lt.mp hS) hS0
      have hvi0 : v i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hv j).1).mp hS0' i (Finset.mem_univ i)
      simp [μ, hS0', hvi0]

/-- Target normalized quantum state `∑_i √(M_i / |M|) |i⟩` of Theorem 13 (`thm:state_prep`). -/
noncomputable def targetQuantumState {m : ℕ} (M : Fin m → ℝ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun i => ((Real.sqrt (M i / ∑ j : Fin m, M j) : ℝ) : ℂ)

/-- `targetQuantumState M` is a unit vector whenever `M ≥ 0` and `∑ M > 0`. -/
theorem norm_targetQuantumState {m : ℕ} {M : Fin m → ℝ} (hM : ∀ i, 0 ≤ M i)
    (hw : 0 < ∑ i : Fin m, M i) : ‖targetQuantumState M‖ = 1 := by
  have hsq : ‖targetQuantumState M‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [targetQuantumState, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg (hM _) hw.le), ← Finset.sum_div]
    exact div_self hw.ne'
  nlinarith [norm_nonneg (targetQuantumState M)]

/-- Expected number of trials of a `Geometric(p)` repeat-until-success loop equals `1 / p`. -/
private theorem tsum_geometric_trials {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' r : ℕ, (1 - p) ^ r * p * ((r + 1 : ℕ) : ℝ) = 1 / p := by
  set q : ℝ := 1 - p
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hq1 : q < 1 := by linarith
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have h1 : HasSum (fun r : ℕ => (r : ℝ) * q ^ r) (q / (1 - q) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 : HasSum (fun r : ℕ => q ^ r) (1 - q)⁻¹ :=
    hasSum_geometric_of_lt_one hq0 hq1
  have h3 : HasSum (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * q ^ r) (q / (1 - q) ^ 2 + (1 - q)⁻¹) := by
    convert h1.add h2 using 1
    ext r; push_cast; ring
  have h4 := h3.mul_left p
  have hsum_val : p * (q / (1 - q) ^ 2 + (1 - q)⁻¹) = 1 / p := by
    have h1mq : 1 - q = p := by simp only [q]; ring
    rw [h1mq]; field_simp [hp0.ne']; simp only [q]; ring
  rw [hsum_val] at h4
  have heq : (fun r : ℕ => (1 - p) ^ r * p * ((r + 1 : ℕ) : ℝ)) =
      (fun r : ℕ => p * (((r + 1 : ℕ) : ℝ) * q ^ r)) := by
    ext r; simp only [q]; ring
  rw [heq]
  exact h4.tsum_eq

/-- **Theorem 13 (`thm:state_prep`, Izdebski–de Wolf 2020, `main.tex:420-425`)**:
Given query access to `M : Fin m → [0, 1]` with `∑_i M_i ≥ ε m` (`ε > 0`), halving the
weights `v i = M i / 2` and running random-iteration amplitude amplification with `k` uniform in
`{0, ..., R - 1}` where `R = ⌈1 / √ε⌉₊`:
1. In every iteration `k`, the flag-`true` branch of `(Q^[k] ∘ U_v) |0, false⟩` is an exact
   scalar multiple `sin ((2k + 1) θ') • embedFlag true (targetQuantumState M)` of the desired
   state `∑_i √(M_i / |M|) |i⟩`, so measuring flag `true` prepares `targetQuantumState M` with
   zero error;
2. The average single-attempt success probability `p_succ` satisfies `1 / 4 ≤ p_succ ≤ 1`;
3. Repeating independently until flag `true` is observed requires an expected number of queries
   `∑' r : ℕ, (1 - p_succ) ^ r * p_succ * ((r + 1) * (2 * R - 1)) = (2 * R - 1) / p_succ`,
   bounded above by `8 / √ε + 4 = O(1 / √ε)`. -/
theorem state_preparation {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε)
    (M : Fin m → ℝ) (hM : ∀ i, 0 ≤ M i ∧ M i ≤ 1) (hsum : ε * m ≤ ∑ i : Fin m, M i) :
    let v : Fin m → ℝ := fun i => M i / 2
    have hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1 := fun i =>
      ⟨by dsimp only [v]; linarith [(hM i).1], by dsimp only [v]; linarith [(hM i).2]⟩
    let U := meanEstUnitary hm v hv
    let Q := aaIterate U ⟨0, hm⟩ true
    let R : ℕ := ⌈1 / Real.sqrt ε⌉₊
    let θ' : ℝ := Real.arcsin (Real.sqrt ((∑ i : Fin m, v i) / m))
    let pSucc : ℝ := (∑ k ∈ Finset.range R, Real.sin ((2 * k + 1) * θ') ^ 2) / R
    (∀ k : ℕ, ∃ φBad : EuclideanSpace ℂ (Fin m), ‖φBad‖ = 1 ∧
      Q^[k] (U (ket (⟨0, hm⟩, false))) =
        (Real.sin ((2 * k + 1) * θ') : ℂ) • embedFlag true (targetQuantumState M) +
          (Real.cos ((2 * k + 1) * θ') : ℂ) • embedFlag false φBad) ∧
      1 / 4 ≤ pSucc ∧ pSucc ≤ 1 ∧
      (∑' r : ℕ, (1 - pSucc) ^ r * pSucc * (((r + 1 : ℕ) : ℝ) * (2 * R - 1 : ℝ)) =
        (2 * R - 1 : ℝ) / pSucc) ∧
      ((2 * R - 1 : ℝ) / pSucc ≤ 8 / Real.sqrt ε + 4) := by
  intro v hv U Q R θ' pSucc
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS_pos : 0 < ∑ i : Fin m, M i := lt_of_lt_of_le (mul_pos hε0 hm0) hsum
  have hv_sum : ∑ i : Fin m, v i = (∑ i : Fin m, M i) / 2 := by
    simp only [v, ← Finset.sum_div]
  have hv_pos : 0 < ∑ i : Fin m, v i := by rw [hv_sum]; positivity
  set a' : ℝ := (∑ i : Fin m, v i) / m
  have ha'_lo : ε / 2 ≤ a' := by
    simp only [a', hv_sum]
    rw [div_div, div_le_div_iff₀ two_pos (by positivity)]
    linarith
  have ha'_hi : a' ≤ 1 / 2 := by
    simp only [a', hv_sum]
    have hMle : ∑ i : Fin m, M i ≤ m := by
      calc ∑ i : Fin m, M i ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hM i).2
        _ = m := by simp
    rw [div_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have ha'_0 : 0 ≤ a' := by linarith
  have ha'_1 : a' ≤ 1 := by linarith
  have hsinθ' : Real.sin θ' = Real.sqrt a' :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg a']) (Real.sqrt_le_one.mpr ha'_1)
  have hcosθ' : Real.cos θ' = Real.sqrt (1 - a') := by
    rw [Real.cos_arcsin, Real.sq_sqrt ha'_0]
  obtain ⟨φ₁, φ₀, hφ₁, hφ₀, hφ₁_eq, hU_eq⟩ := meanEstUnitary_ket_zero hm v hv
  have htarget_eq : φ₁ = targetQuantumState M := by
    rw [hφ₁_eq hv_pos]
    ext i
    simp only [targetQuantumState, PiLp.toLp_apply, v, hv_sum]
    congr 2
    field_simp
  have hUθ' : U (ket (⟨0, hm⟩, false)) =
      (Real.sin θ' : ℂ) • embedFlag true (targetQuantumState M) +
        (Real.cos θ' : ℂ) • embedFlag false φ₀ := by
    rw [hsinθ', hcosθ', ← htarget_eq]; exact hU_eq
  have hR_pos : 0 < R := Nat.ceil_pos.mpr (by positivity)
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
  have hR_ge : 1 / Real.sqrt ε ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le : (R : ℝ) < 1 / Real.sqrt ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsin2_ge : Real.sqrt ε ≤ Real.sin (2 * θ') := by
    rw [Real.sin_two_mul, hsinθ', hcosθ']
    have h1 : Real.sqrt (ε / 2) ≤ Real.sqrt a' := Real.sqrt_le_sqrt ha'_lo
    have h2 : Real.sqrt (1 / 2) ≤ Real.sqrt (1 - a') := Real.sqrt_le_sqrt (by linarith)
    calc Real.sqrt ε = 2 * Real.sqrt (ε / 2) * Real.sqrt (1 / 2) := by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity),
            show ε / 2 * (1 / 2) = ε / 4 by ring, Real.sqrt_div hε0.le,
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          ring
      _ ≤ 2 * Real.sqrt a' * Real.sqrt (1 - a') := by gcongr
  have hsin2_pos : 0 < Real.sin (2 * θ') := lt_of_lt_of_le (Real.sqrt_pos.mpr hε0) hsin2_ge
  have hRsin2 : 1 ≤ (R : ℝ) * Real.sin (2 * θ') := by
    calc (1 : ℝ) = (1 / Real.sqrt ε) * Real.sqrt ε := by
          rw [one_div_mul_cancel (Real.sqrt_pos.mpr hε0).ne']
      _ ≤ (R : ℝ) * Real.sin (2 * θ') := by gcongr
  have hp_ge : 1 / 4 ≤ pSucc := by
    simp only [pSucc]
    rw [le_div_iff₀ hR0]
    have hls := Cslib.Quantum.le_sum_sin_sq θ' R hsin2_pos
    have h4 : 1 / (4 * Real.sin (2 * θ')) ≤ (R : ℝ) / 4 := by
      rw [div_le_div_iff₀ (mul_pos four_pos hsin2_pos) four_pos]; linarith
    linarith
  have hp_le : pSucc ≤ 1 := by
    simp only [pSucc]
    rw [div_le_one hR0]
    calc ∑ k ∈ Finset.range R, Real.sin ((2 * k + 1) * θ') ^ 2
        ≤ ∑ _k ∈ Finset.range R, (1 : ℝ) := Finset.sum_le_sum fun k _ => Real.sin_sq_le_one _
      _ = (R : ℝ) := by simp
  have hp0 : 0 < pSucc := by linarith
  have htsum : ∑' r : ℕ, (1 - pSucc) ^ r * pSucc * (((r + 1 : ℕ) : ℝ) * (2 * R - 1 : ℝ)) =
      (2 * R - 1 : ℝ) / pSucc := by
    have hmul : (fun r : ℕ => (1 - pSucc) ^ r * pSucc * (((r + 1 : ℕ) : ℝ) * (2 * R - 1 : ℝ))) =
        (fun r : ℕ => ((1 - pSucc) ^ r * pSucc * ((r + 1 : ℕ) : ℝ)) * (2 * R - 1 : ℝ)) := by
      ext r; ring
    rw [hmul, tsum_mul_right, tsum_geometric_trials hp0 hp_le]
    ring
  refine ⟨fun k => ⟨φ₀, hφ₀, aaIterate_iter_ψ_sin_cos U ⟨0, hm⟩ true
    (by rw [← htarget_eq]; exact hφ₁) hφ₀ hUθ' k⟩, hp_ge, hp_le, htsum, ?_⟩
  calc (2 * (R : ℝ) - 1) / pSucc
      ≤ (2 * (R : ℝ) - 1) / (1 / 4) := by
        apply div_le_div_of_nonneg_left (by linarith [show (1 : ℝ) ≤ R by exact_mod_cast hR_pos])
          (by norm_num) hp_ge
    _ = 8 * (R : ℝ) - 4 := by ring
    _ ≤ 8 * (1 / Real.sqrt ε + 1) - 4 := by linarith
    _ = 8 / Real.sqrt ε + 4 := by ring

/-- Precision parameter `A = ⌈4 / (√ε · ζ)⌉₊` for quantum mean estimation (`thm:mean_estimate`). -/
noncomputable def meanEstPrecision (ε ζ : ℝ) : ℕ :=
  ⌈4 / (Real.sqrt ε * ζ)⌉₊

/-- **Theorem 14 (`thm:mean_estimate`, Appendix A.1, `main.tex:430-432` & `709-741`)**:
For `ε > 0`, `δ ∈ (0, 1)`, `ζ ∈ (0, 1/2)`, and `x : Fin N → [0, 1]` with mean `μ = (1/N) ∑_i x_i`:
running BHMT Amplitude Estimation on `meanEstUnitary hN x hx` with precision
`A = meanEstPrecision ε ζ = ⌈4 / (√ε · ζ)⌉₊` and squaring the median estimate `λ` produces
`μ̂ = λ²` such that:
1. If `ε / 2 ≤ μ`, then with probability at least `1 - δ`, `|μ̂ - μ| ≤ μ * ζ`;
2. If `μ < ε / 2`, then with probability at least `1 - δ`, `μ̂ < (1 + ζ / 3) * ε` (used directly
   by noisy binary search in `thm:quantum_approx`);
3. The total number of queries to `O_x` and its inverse is bounded by
   `(50 * log (1 / δ) + 2) * (4 * π / (√ε * ζ) + π + 2) = O(log (1 / δ) / (√ε * ζ))`. -/
theorem mean_estimation {N : ℕ} (hN : 0 < N) {ε δ ζ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2)
    (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    let μ : ℝ := (∑ i : Fin N, x i) / N
    let A : ℕ := meanEstPrecision ε ζ
    let M : ℕ := aeGridSize A
    let L : ℕ := aeRepetitions δ
    let U := meanEstUnitary hN x hx
    let p : PMF (Fin L → Fin M) :=
      Cslib.Probability.PMF.pi fun _ : Fin L => aePMF M (aeGridSize_pos A) U ⟨0, hN⟩ true
    let est : (Fin L → Fin M) → ℝ := fun ω => (medianOfFin (fun r => aeEstimate M (ω r))) ^ 2
    (ε / 2 ≤ μ → (p.toOuterMeasure {ω | μ * ζ < |est ω - μ|}).toReal ≤ δ) ∧
      (μ < ε / 2 → (p.toOuterMeasure {ω | (1 + ζ / 3) * ε ≤ est ω}).toReal ≤ δ) ∧
      ((L * M : ℕ) : ℝ) ≤ (50 * Real.log (1 / δ) + 2) * (4 * Real.pi / (Real.sqrt ε * ζ) +
        Real.pi + 2) := by
  intro μ A M L U p est
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hμ0 : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun i _ => (hx i).1) hN0.le
  have hμ1 : μ ≤ 1 := by
    rw [div_le_one hN0]
    calc ∑ i : Fin N, x i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hx i).2
      _ = N := by simp
  have hApos : 0 < A := Nat.ceil_pos.mpr (by positivity)
  have hA_ge : 4 / (Real.sqrt ε * ζ) ≤ (A : ℝ) := Nat.le_ceil _
  have hinvA : (1 : ℝ) / A ≤ Real.sqrt ε * ζ / 4 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hApos) four_pos, one_mul]
    linarith [(div_le_iff₀ (by positivity)).mp hA_ge]
  obtain ⟨φ₁, φ₀, hφ₁, hφ₀, -, hU_eq⟩ := meanEstUnitary_ket_zero hN x hx
  obtain ⟨hae_prob, hae_cost⟩ :=
    amplitude_estimation hApos hδ0 hδ1 U ⟨0, hN⟩ true hφ₁ hφ₀ hμ0 hμ1 hU_eq
  have hsqrt2 : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨fun hμlo => ?_, fun hμhi => ?_, ?_⟩
  · -- Case 1: `ε / 2 ≤ μ` implies `|λ² - μ| ≤ μ * ζ` whenever `|λ - √μ| ≤ 1 / A`.
    have hsub : {ω : Fin L → Fin M | μ * ζ < |est ω - μ|} ⊆
        {ω : Fin L → Fin M | (1 : ℝ) / A <
          |medianOfFin (fun r => aeEstimate M (ω r)) - Real.sqrt μ|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hle
      push Not at hle
      set lam := medianOfFin (fun r => aeEstimate M (ω r))
      have hdiff : |lam - Real.sqrt μ| ≤ Real.sqrt ε * ζ / 4 := hle.trans hinvA
      have hsum_abs : |lam + Real.sqrt μ| ≤ 2 * Real.sqrt μ + Real.sqrt ε * ζ / 4 := by
        have h1 : lam + Real.sqrt μ = (lam - Real.sqrt μ) + 2 * Real.sqrt μ := by ring
        rw [h1]
        calc |(lam - Real.sqrt μ) + 2 * Real.sqrt μ|
            ≤ |lam - Real.sqrt μ| + |2 * Real.sqrt μ| := abs_add_le _ _
          _ = |lam - Real.sqrt μ| + 2 * Real.sqrt μ := by
              rw [abs_of_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg μ))]
          _ ≤ 2 * Real.sqrt μ + Real.sqrt ε * ζ / 4 := by linarith
      have hε_le : Real.sqrt ε ≤ Real.sqrt 2 * Real.sqrt μ := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsq_diff : |est ω - μ| = |lam + Real.sqrt μ| * |lam - Real.sqrt μ| := by
        simp only [est]
        rw [← abs_mul,
          show (lam + Real.sqrt μ) * (lam - Real.sqrt μ) = lam ^ 2 - Real.sqrt μ ^ 2 by ring,
          Real.sq_sqrt hμ0]
      have hbound : |est ω - μ| ≤ μ * ζ := by
        rw [hsq_diff]
        have h1 : |lam + Real.sqrt μ| * |lam - Real.sqrt μ| ≤
            (2 * Real.sqrt μ + Real.sqrt ε * ζ / 4) * (Real.sqrt ε * ζ / 4) :=
          mul_le_mul hsum_abs hdiff (abs_nonneg _) (by positivity)
        have h2 : (2 * Real.sqrt μ + Real.sqrt ε * ζ / 4) * (Real.sqrt ε * ζ / 4) ≤
            (2 * Real.sqrt μ + (1.5 * Real.sqrt μ) * (1 / 2) / 4) *
              ((1.5 * Real.sqrt μ) * ζ / 4) := by
          have hε15 : Real.sqrt ε ≤ 1.5 * Real.sqrt μ := by
            nlinarith [Real.sqrt_nonneg μ]
          have hleft : 2 * Real.sqrt μ + Real.sqrt ε * ζ / 4 ≤
              2 * Real.sqrt μ + 1.5 * Real.sqrt μ * (1 / 2) / 4 := by
            have : Real.sqrt ε * ζ ≤ 1.5 * Real.sqrt μ * (1 / 2) :=
              mul_le_mul hε15 hζ1.le hζ0.le (by positivity)
            linarith
          have hright : Real.sqrt ε * ζ / 4 ≤ 1.5 * Real.sqrt μ * ζ / 4 := by
            have : Real.sqrt ε * ζ ≤ 1.5 * Real.sqrt μ * ζ :=
              mul_le_mul_of_nonneg_right hε15 hζ0.le
            linarith
          exact mul_le_mul hleft hright (by positivity) (by positivity)
        have h3 : (2 * Real.sqrt μ + 1.5 * Real.sqrt μ * (1 / 2) / 4) *
            (1.5 * Real.sqrt μ * ζ / 4) = (26.25 / 32) * (Real.sqrt μ ^ 2 * ζ) := by ring
        rw [h3, Real.sq_sqrt hμ0] at h2
        nlinarith [mul_nonneg hμ0 hζ0.le]
      linarith
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (p.toOuterMeasure.mono hsub)).trans hae_prob
  · -- Case 2: `μ < ε / 2` implies `λ² < (1 + ζ / 3) * ε` whenever `|λ - √μ| ≤ 1 / A`.
    have hsub : {ω : Fin L → Fin M | (1 + ζ / 3) * ε ≤ est ω} ⊆
        {ω : Fin L → Fin M | (1 : ℝ) / A <
          |medianOfFin (fun r => aeEstimate M (ω r)) - Real.sqrt μ|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hle
      push Not at hle
      set lam := medianOfFin (fun r => aeEstimate M (ω r))
      have hdiff : |lam - Real.sqrt μ| ≤ Real.sqrt ε * ζ / 4 := hle.trans hinvA
      have hsqrt_mu : Real.sqrt μ ≤ Real.sqrt (ε / 2) := Real.sqrt_le_sqrt hμhi.le
      have hsqrt_half : Real.sqrt (ε / 2) ≤ 0.75 * Real.sqrt ε := by
        rw [Real.sqrt_div hε0.le]
        have hsq2_gt : 4 / 3 < Real.sqrt 2 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]
        nlinarith [Real.sqrt_nonneg ε]
      have hlam_abs : |lam| ≤ 0.9 * Real.sqrt ε := by
        have h1 : |lam| ≤ |lam - Real.sqrt μ| + Real.sqrt μ := by
          have := abs_add_le (lam - Real.sqrt μ) (Real.sqrt μ)
          rw [sub_add_cancel, abs_of_nonneg (Real.sqrt_nonneg μ)] at this
          exact this
        have h2 : Real.sqrt ε * ζ / 4 ≤ 0.15 * Real.sqrt ε := by nlinarith [Real.sqrt_nonneg ε]
        linarith
      have hsq_le : est ω ≤ 0.81 * ε := by
        simp only [est]
        calc lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
          _ ≤ (0.9 * Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlam_abs 2
          _ = 0.81 * Real.sqrt ε ^ 2 := by ring
          _ = 0.81 * ε := by rw [Real.sq_sqrt hε0.le]
      nlinarith
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (p.toOuterMeasure.mono hsub)).trans hae_prob
  · -- Total query bound.
    have hA_le : (A : ℝ) ≤ 4 / (Real.sqrt ε * ζ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hlog_nonneg : 0 ≤ Real.log (1 / δ) := (Real.log_pos ((one_lt_div hδ0).mpr hδ1)).le
    calc ((L * M : ℕ) : ℝ)
        ≤ (50 * Real.log (1 / δ) + 2) * (Real.pi * A + 2) := hae_cost
      _ ≤ (50 * Real.log (1 / δ) + 2) *
            (Real.pi * (4 / (Real.sqrt ε * ζ) + 1) + 2) := by
          gcongr
      _ = (50 * Real.log (1 / δ) + 2) *
            (4 * Real.pi / (Real.sqrt ε * ζ) + Real.pi + 2) := by ring

end StatePrepAndMeanEst

end Papers.arxiv_2510_05089
