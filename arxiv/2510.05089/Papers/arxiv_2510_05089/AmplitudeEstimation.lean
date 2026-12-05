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

public import CslibFrontier.Probability.Product
public import Mathlib.Data.List.Sort
public import Papers.arxiv_2510_05089.QuantumUnitary
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantum Amplitude Estimation (Theorem 12 of `arXiv:2510.05089`)

This module formalizes Brassard–Høyer–Mosca–Tapp (BHMT) Quantum Amplitude Estimation with
median amplification (`thm:amplitude_estimation`, Section 2.4 of `arXiv:2510.05089`), proved
unconditionally under standard Lean axioms.

## Main definitions

- `aeFinalState`, `aePMF`, `aeEstimate`: final quantum state `(QFT_M† ⊗ I) ∘ ctrl-Q ∘ (QFT_M ⊗ U)`,
  measurement distribution on `Fin M`, and decoded amplitude estimate `sin (π y / M)`.
- `medianOfFin`: median of a finite tuple `v : Fin L → ℝ`.
- `aeGridSize`, `aeRepetitions`: grid size `M = max 2 ⌈π A⌉₊` and repetition count
  `L = ⌈50 log (1 / δ)⌉₊ + 1`.

## Main results

- `aePMF_good_ge_three_fifths`: single-run BHMT success probability is at least `3 / 5` for `M ≥ 2`.
- `medianOfFin_mem_Icc`: if strictly more than `L / 2` samples lie in `[lo, hi]`, so does the
  median.
- `amplitude_estimation`: **Theorem 12 (`thm:amplitude_estimation`, `main.tex:406-416`)**.
-/

public section

open Finset Real Cslib.Quantum
open scoped BigOperators

namespace Papers.arxiv_2510_05089

/-! ### Quantum Phase Estimation Analysis -/

section QuantumPhaseEstimation

/-- Final quantum state of BHMT Amplitude Estimation with grid size `M`:
`(QFT_M† ⊗ I) ∘ ctrl-Q ∘ (QFT_M ⊗ U) |0, x₀, false⟩`. -/
noncomputable def aeFinalState {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 0 < M)
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) :
    EuclideanSpace ℂ (Fin M × (ι × Bool)) :=
  let init : EuclideanSpace ℂ (Fin M × (ι × Bool)) :=
    WithLp.toLp 2 fun p =>
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (U (ket (x₀, false))).ofLp p.2
  qftInvOnFirst M hM (ctrlIterate M (aaIterate U x₀ b) init)

/-- `aeFinalState` is a unit vector. -/
theorem norm_aeFinalState {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 0 < M)
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) :
    ‖aeFinalState M hM U x₀ b‖ = 1 := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  simp only [aeFinalState, LinearIsometryEquiv.norm_map]
  have hsq : ‖WithLp.toLp 2 (fun p : Fin M × (ι × Bool) =>
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (U (ket (x₀, false))).ofLp p.2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow, Real.sq_sqrt hM0.le, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, U.norm_map,
      norm_ket, one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ hM0.ne'
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : Fin M × (ι × Bool) =>
    (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (U (ket (x₀, false))).ofLp p.2))]

/-- Output measurement distribution of a single run of BHMT Amplitude Estimation on `Fin M`. -/
noncomputable def aePMF {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 0 < M)
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) : PMF (Fin M) :=
  (Cslib.Quantum.measure (aeFinalState M hM U x₀ b) (norm_aeFinalState M hM U x₀ b)).map Prod.fst

/-- Amplitude estimate `sin (π y / M)` decoded from measurement outcome `y : Fin M`. -/
@[expose] noncomputable def aeEstimate (M : ℕ) (y : Fin M) : ℝ :=
  Real.sin (Real.pi * (y : ℝ) / M)

/-- Normalized Dirichlet kernel average `(1 / M) ∑_{j < M} exp (2π i j ω)`. -/
private noncomputable def geomAvg (M : ℕ) (ω : ℝ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ j : Fin M, Complex.exp (2 * Real.pi * (j : ℝ) * ω * Complex.I)

private theorem iter_map_smul_ae {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E ≃ₗᵢ[ℂ] E) (k : ℕ) (c : ℂ) (v : E) : Q^[k] (c • v) = c • Q^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

/-- Exact formula for the single-run measurement probability of outcome `y : Fin M` in BHMT
Amplitude Estimation. -/
private theorem aePMF_apply_toReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 0 < M)
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {θ : ℝ}
    (hU : U (ket (x₀, false)) =
      (Real.sin θ : ℂ) • embedFlag b φ₀ + (Real.cos θ : ℂ) • embedFlag (!b) φ₁)
    (y : Fin M) :
    (aePMF M hM U x₀ b y).toReal =
      (1 / 2 : ℝ) * ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖geomAvg M (-(θ / Real.pi) - (y : ℝ) / M)‖ ^ 2 := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set ψ₀ := embedFlag b φ₀
  set ψ₁ := embedFlag (!b) φ₁
  set ψPlus := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ψ₁ - Complex.I • ψ₀)
  set ψMinus := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ψ₁ + Complex.I • ψ₀)
  set αPlus : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) *
    geomAvg M (θ / Real.pi - (y : ℝ) / M)
  set αMinus : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I)) *
    geomAvg M (-(θ / Real.pi) - (y : ℝ) / M)
  -- Express the `y`-slice of `aeFinalState` as `αPlus • ψPlus + αMinus • ψMinus`.
  have hslice : ∀ p : ι × Bool,
      (aeFinalState M hM U x₀ b).ofLp (y, p) = (αPlus • ψPlus + αMinus • ψMinus).ofLp p := by
    intro p
    simp only [aeFinalState, qftInvOnFirst_apply]
    have hctrl : ∀ j : Fin M,
        (ctrlIterate M (aaIterate U x₀ b) (WithLp.toLp 2 fun q : Fin M × (ι × Bool) =>
          (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (U (ket (x₀, false))).ofLp q.2)).ofLp (j, p) =
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
          ((aaIterate U x₀ b)^[j.val] (U (ket (x₀, false)))).ofLp p := by
      intro j
      rw [ctrlIterate_apply]
      have heq : (WithLp.toLp 2 fun a : ι × Bool =>
          (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (U (ket (x₀, false))).ofLp a) =
          (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • U (ket (x₀, false)) := rfl
      rw [heq, iter_map_smul_ae]; rfl
    simp only [hctrl]
    have hsqM : (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ) = (M : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hM0.le]; simp
    have h1 : (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin M, Complex.exp (-(2 * Real.pi * (y : ℝ) * (j : ℝ) / M * Complex.I)) *
          ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
            ((aaIterate U x₀ b)^[j.val] (U (ket (x₀, false)))).ofLp p) =
        (M : ℂ)⁻¹ * ∑ j : Fin M,
          Complex.exp (-(2 * Real.pi * (y : ℝ) * (j : ℝ) / M * Complex.I)) *
            ((aaIterate U x₀ b)^[j.val] (U (ket (x₀, false)))).ofLp p := by
      rw [← hsqM, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have hterm : ∀ j : Fin M,
        Complex.exp (-(2 * Real.pi * (y : ℝ) * (j : ℝ) / M * Complex.I)) *
          ((aaIterate U x₀ b)^[j.val] (U (ket (x₀, false)))).ofLp p =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) *
            Complex.exp (2 * Real.pi * (j : ℝ) *
              ((θ / Real.pi - (y : ℝ) / M : ℝ) : ℂ) * Complex.I) * ψPlus.ofLp p +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I)) *
            Complex.exp (2 * Real.pi * (j : ℝ) *
              ((-(θ / Real.pi) - (y : ℝ) / M : ℝ) : ℂ) * Complex.I) * ψMinus.ofLp p := by
      intro j
      have heig : (aaIterate U x₀ b)^[j.val] (U (ket (x₀, false))) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (Complex.exp (((2 * j.val + 1) * θ : ℝ) * Complex.I) • ψPlus +
              Complex.exp (-(((2 * j.val + 1) * θ : ℝ) * Complex.I)) • ψMinus) :=
        aaIterate_iter_ψ_eigenvectors U x₀ b hφ₀ hφ₁ hU j.val
      rw [heig]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hp1 : Complex.exp (-(2 * Real.pi * (y : ℝ) * (j : ℝ) / M * Complex.I)) *
          Complex.exp (((2 * (j : ℕ) + 1) * θ : ℝ) * Complex.I) =
          Complex.exp (θ * Complex.I) *
            Complex.exp (2 * Real.pi * (j : ℝ) *
              ((θ / Real.pi - (y : ℝ) / M : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; field_simp [hpi, hMne]; ring
      have hp2 : Complex.exp (-(2 * Real.pi * (y : ℝ) * (j : ℝ) / M * Complex.I)) *
          Complex.exp (-(((2 * (j : ℕ) + 1) * θ : ℝ) * Complex.I)) =
          Complex.exp (-(θ * Complex.I)) *
            Complex.exp (2 * Real.pi * (j : ℝ) *
              ((-(θ / Real.pi) - (y : ℝ) / M : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; field_simp [hpi, hMne]; ring
      linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψPlus.ofLp p * hp1 +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψMinus.ofLp p * hp2
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, mul_add,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [αPlus, αMinus, geomAvg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  -- Compute the marginal PMF via the squared norm of the `y`-slice.
  have hpmf : (aePMF M hM U x₀ b y).toReal =
      ∑ p : ι × Bool, ‖(aeFinalState M hM U x₀ b).ofLp (y, p)‖ ^ 2 := by
    rw [aePMF, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans (∑ p : ι × Bool, ENNReal.ofReal (‖(aeFinalState M hM U x₀ b).ofLp (y, p)‖ ^ 2)).toReal
    · refine congrArg ENNReal.toReal ?_
      trans (∑ j : Fin M, if y = j then ∑ p : ι × Bool, ENNReal.ofReal
        (‖(aeFinalState M hM U x₀ b).ofLp (j, p)‖ ^ 2) else 0)
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : y = j
        · simp [hj, Cslib.Quantum.measure_apply]
        · simp [hj]
      · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
      exact Finset.sum_congr rfl fun p _ => ENNReal.toReal_ofReal (sq_nonneg _)
  rw [hpmf]
  have hnorm_sq : ∑ p : ι × Bool, ‖(aeFinalState M hM U x₀ b).ofLp (y, p)‖ ^ 2 =
      ‖αPlus • ψPlus + αMinus • ψMinus‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun p _ => by rw [hslice p]
  rw [hnorm_sq]
  -- Orthonormality of `ψPlus` and `ψMinus`.
  have h00 : inner ℂ ψ₀ ψ₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_embedFlag, hφ₀]; simp
  have h11 : inner ℂ ψ₁ ψ₁ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_embedFlag, hφ₁]; simp
  have h01 : inner ℂ ψ₀ ψ₁ = 0 := inner_embedFlag_ne (by cases b <;> decide) φ₀ φ₁
  have h10 : inner ℂ ψ₁ ψ₀ = 0 := inner_embedFlag_ne (by cases b <;> decide) φ₁ φ₀
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hpp : inner ℂ ψPlus ψPlus = 1 := by
    simp only [ψPlus, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      h00, h11, h01, h10, Complex.conj_ofReal, Complex.conj_I]
    linear_combination (2 : ℂ) * hsq2 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I_sq
  have hmm : inner ℂ ψMinus ψMinus = 1 := by
    simp only [ψMinus, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      h00, h11, h01, h10, Complex.conj_ofReal, Complex.conj_I]
    linear_combination (2 : ℂ) * hsq2 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I_sq
  have hpm : inner ℂ ψPlus ψMinus = 0 := by
    simp only [ψPlus, ψMinus, inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right,
      h00, h11, h01, h10, Complex.conj_ofReal, Complex.conj_I]
    linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I_sq
  have hmp : inner ℂ ψMinus ψPlus = 0 := by
    rw [← inner_conj_symm, hpm, map_zero]
  have hpyth_aux : ∀ (u v : EuclideanSpace ℂ (ι × Bool)) (a c : ℂ),
      inner ℂ u u = 1 → inner ℂ v v = 1 → inner ℂ u v = 0 → inner ℂ v u = 0 →
      ‖a • u + c • v‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
    intro u v a c huu hvv huv hvu
    have hinner : inner ℂ (a • u + c • v) (a • u + c • v) =
        ((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        huu, hvv, huv, hvu]
      have hc (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      simp only [mul_one, mul_zero, add_zero, zero_add, hc, Complex.ofReal_add]
    rw [inner_self_eq_norm_sq_to_K, ← map_pow] at hinner
    have hre := congrArg Complex.re hinner
    simpa only [Complex.coe_algebraMap, Complex.ofReal_re] using hre
  have hpyth_r : ‖αPlus • ψPlus + αMinus • ψMinus‖ ^ 2 = ‖αPlus‖ ^ 2 + ‖αMinus‖ ^ 2 :=
    hpyth_aux ψPlus ψMinus αPlus αMinus hpp hmm hpm hmp
  rw [hpyth_r]
  have hnorm_p : ‖αPlus‖ ^ 2 = (1 / 2 : ℝ) * ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2 := by
    simp only [αPlus, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hnorm_m : ‖αMinus‖ ^ 2 = (1 / 2 : ℝ) * ‖geomAvg M (-(θ / Real.pi) - (y : ℝ) / M)‖ ^ 2 := by
    have hexp_n : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
      have : -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by simp
      rw [this, Complex.norm_exp_ofReal_mul_I]
    simp only [αMinus, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_n, mul_one, mul_pow,
      sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [hnorm_p, hnorm_m]

/-- `‖exp (2 i α) - 1‖ = 2 |sin α|`. -/
private theorem norm_exp_two_mul_I_sub_one (α : ℝ) :
    ‖Complex.exp (2 * (α : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin α| := by
  have hsq : ‖Complex.exp (2 * (α : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin α|) ^ 2 := by
    have hre : (Complex.exp (2 * (α : ℂ) * Complex.I) - 1).re = Real.cos (2 * α) - 1 := by
      have h : 2 * (α : ℂ) * Complex.I = ((2 * α : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (Complex.exp (2 * (α : ℂ) * Complex.I) - 1).im = Real.sin (2 * α) := by
      have h : 2 * (α : ℂ) * Complex.I = ((2 * α : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, mul_pow, sq_abs, Real.cos_two_mul',
      Real.sin_two_mul]
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith
  nlinarith [norm_nonneg (Complex.exp (2 * (α : ℂ) * Complex.I) - 1), abs_nonneg (Real.sin α)]

/-- Exact squared modulus of `geomAvg M ω` when `sin (π ω) ≠ 0`. -/
private theorem norm_sq_geomAvg_of_sin_ne_zero {M : ℕ} (hM : 0 < M) {ω : ℝ}
    (hsin : Real.sin (Real.pi * ω) ≠ 0) :
    ‖geomAvg M ω‖ ^ 2 = (Real.sin (Real.pi * M * ω) / (M * Real.sin (Real.pi * ω))) ^ 2 := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set z : ℂ := Complex.exp (2 * Real.pi * ω * Complex.I)
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * (j : ℝ) * ω * Complex.I) = z ^ j := fun j => by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsum : ∑ j : Fin M, Complex.exp (2 * Real.pi * (j : ℝ) * ω * Complex.I) =
      ∑ j ∈ Finset.range M, z ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      Complex.exp (2 * Real.pi * (j : ℝ) * ω * Complex.I))]
    exact Finset.sum_congr rfl fun j _ => hpow j
  have hgeom := geom_sum_mul z M
  have hnorm_den : ‖z - 1‖ = 2 * |Real.sin (Real.pi * ω)| := by
    have : z = Complex.exp (2 * ((Real.pi * ω : ℝ) : ℂ) * Complex.I) := by
      simp only [z]; congr 1; push_cast; ring
    rw [this, norm_exp_two_mul_I_sub_one]
  have hnorm_num : ‖z ^ M - 1‖ = 2 * |Real.sin (Real.pi * M * ω)| := by
    have : z ^ M = Complex.exp (2 * ((Real.pi * M * ω : ℝ) : ℂ) * Complex.I) := by
      simp only [z, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, norm_exp_two_mul_I_sub_one]
  have hnorm_sum : ‖∑ j ∈ Finset.range M, z ^ j‖ =
      |Real.sin (Real.pi * M * ω)| / |Real.sin (Real.pi * ω)| := by
    have hmul : ‖∑ j ∈ Finset.range M, z ^ j‖ * ‖z - 1‖ = ‖z ^ M - 1‖ := by
      rw [← norm_mul, hgeom]
    rw [hnorm_den, hnorm_num] at hmul
    have habs : 0 < |Real.sin (Real.pi * ω)| := abs_pos.mpr hsin
    field_simp [habs.ne']
    linarith
  have hnorm_g : ‖geomAvg M ω‖ =
      |Real.sin (Real.pi * M * ω)| / (M * |Real.sin (Real.pi * ω)|) := by
    rw [geomAvg, hsum, norm_mul, norm_inv, Complex.norm_natCast, hnorm_sum]
    field_simp
  rw [hnorm_g, div_pow, mul_pow, sq_abs, sq_abs, div_pow, mul_pow]

/-- Integer periodicity of `‖geomAvg M ω‖`. -/
private theorem norm_geomAvg_add_int (M : ℕ) (ω : ℝ) (k : ℤ) :
    ‖geomAvg M (ω + k)‖ = ‖geomAvg M ω‖ := by
  have heq : geomAvg M (ω + k) = geomAvg M ω := by
    simp only [geomAvg]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have harg : 2 * Real.pi * (j : ℝ) * ((ω + k : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * (j : ℝ) * ω * Complex.I +
          ((j * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [heq]

private theorem norm_geomAvg_neg (M : ℕ) (ω : ℝ) : ‖geomAvg M (-ω)‖ = ‖geomAvg M ω‖ := by
  have heq : geomAvg M (-ω) = starRingEnd ℂ (geomAvg M ω) := by
    simp only [geomAvg, map_mul, map_inv₀, map_natCast, map_sum, ← Complex.exp_conj]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  rw [heq, Complex.norm_conj]

/-- **Dirichlet kernel two-point lower bound**: for `M ≥ 2` and `t ∈ (0, 1)`,
`3 / 5 ≤ ‖geomAvg M (t / M)‖^2 + ‖geomAvg M ((t - 1) / M)‖^2`. -/
private theorem dirichlet_two_point_ge {M : ℕ} (hM : 2 ≤ M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (3 / 5 : ℝ) ≤
      ‖geomAvg M (t / M)‖ ^ 2 + ‖geomAvg M ((t - 1) / M)‖ ^ 2 := by
  have hMpos : 0 < M := by omega
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hu1_pos : 0 < Real.pi * t / M := by positivity
  have hu1_lt : Real.pi * t / M < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hM0 zero_lt_two]; nlinarith
  have hu2_pos : 0 < Real.pi * (1 - t) / M := by
    have : 0 < 1 - t := sub_pos.mpr ht1
    positivity
  have hu2_lt : Real.pi * (1 - t) / M < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hM0 zero_lt_two]; nlinarith
  have hsin1_pos : 0 < Real.sin (Real.pi * (t / M)) := by
    rw [mul_div_assoc']; exact Real.sin_pos_of_pos_of_lt_pi hu1_pos (by linarith)
  have hsin2_pos : 0 < Real.sin (Real.pi * ((1 - t) / M)) := by
    rw [mul_div_assoc']; exact Real.sin_pos_of_pos_of_lt_pi hu2_pos (by linarith)
  have hsin_neg : Real.sin (Real.pi * ((t - 1) / M)) = -Real.sin (Real.pi * ((1 - t) / M)) := by
    rw [show Real.pi * ((t - 1) / M) = -(Real.pi * ((1 - t) / M)) by ring, Real.sin_neg]
  have hsin1_le : M * Real.sin (Real.pi * (t / M)) ≤ Real.pi * t := by
    have hmul : M * Real.sin (Real.pi * (t / M)) ≤ M * (Real.pi * (t / M)) :=
      mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) hM0.le
    have heq : M * (Real.pi * (t / M)) = Real.pi * t := by field_simp
    linarith
  have hsin2_le : M * Real.sin (Real.pi * ((1 - t) / M)) ≤ Real.pi * (1 - t) := by
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hmul : M * Real.sin (Real.pi * ((1 - t) / M)) ≤ M * (Real.pi * ((1 - t) / M)) :=
      mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) hM0.le
    have heq : M * (Real.pi * ((1 - t) / M)) = Real.pi * (1 - t) := by field_simp
    linarith
  have hterm1 : (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 ≤ ‖geomAvg M (t / M)‖ ^ 2 := by
    rw [norm_sq_geomAvg_of_sin_ne_zero hMpos hsin1_pos.ne']
    have harg : Real.pi * M * (t / M) = Real.pi * t := by field_simp
    rw [harg]
    have hst : 0 ≤ Real.sin (Real.pi * t) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).le
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hst (mul_pos hM0 hsin1_pos) hsin1_le) 2
  have hterm2 : (Real.sin (Real.pi * t) / (Real.pi * (1 - t))) ^ 2 ≤
      ‖geomAvg M ((t - 1) / M)‖ ^ 2 := by
    rw [norm_sq_geomAvg_of_sin_ne_zero hMpos
      (by rw [hsin_neg]; exact neg_ne_zero.mpr hsin2_pos.ne')]
    have harg : Real.pi * M * ((t - 1) / M) = Real.pi * t - Real.pi := by field_simp
    rw [harg, Real.sin_sub_pi, hsin_neg, mul_neg, neg_div_neg_eq]
    have hst : 0 ≤ Real.sin (Real.pi * t) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).le
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hst (mul_pos hM0 hsin2_pos) hsin2_le) 2
  -- Cubic Taylor bound on `(0, 1/3]`: `sin (π u) / (π u) ≥ 0.81`, whose square is `0.6561 ≥ 3/5`.
  have hthird : ∀ u : ℝ, 0 < u → u ≤ 1 / 3 →
      (3 / 5 : ℝ) ≤ (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2 := fun u hu0 hu3 => by
    set x := Real.pi * u
    have hx0 : 0 < x := by positivity
    have hx_le : x ≤ 1.05 := by simp only [x]; nlinarith
    have hsin_gt : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx0
    have hsq : x ^ 2 ≤ 1.11 := by nlinarith
    have hx3 : x ^ 3 ≤ 1.11 * x := by
      have : x ^ 3 = x ^ 2 * x := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hsq hx0.le
    have hlin : 0.81 * x ≤ Real.sin x := by linarith
    have hdiv : (0.81 : ℝ) ≤ Real.sin x / x := (le_div_iff₀ hx0).mpr hlin
    have hsq2 : (0.81 : ℝ) ^ 2 ≤ (Real.sin x / x) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hdiv 2
    linarith
  have hmain : (3 / 5 : ℝ) ≤
      (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 +
        (Real.sin (Real.pi * t) / (Real.pi * (1 - t))) ^ 2 := by
    by_cases h1 : t ≤ 1 / 3
    · linarith [hthird t ht0 h1, sq_nonneg (Real.sin (Real.pi * t) / (Real.pi * (1 - t)))]
    · by_cases h2 : 2 / 3 ≤ t
      · have h1mt0 : 0 < 1 - t := sub_pos.mpr ht1
        have h1mt3 : 1 - t ≤ 1 / 3 := by linarith
        have hs := hthird (1 - t) h1mt0 h1mt3
        rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub] at hs
        have heq : Real.pi - Real.pi * t = Real.pi * (1 - t) := by ring
        rw [heq] at hs
        linarith [sq_nonneg (Real.sin (Real.pi * t) / (Real.pi * t))]
      · -- Middle range `1 / 3 < t < 2 / 3`: `sin (π t) ≥ √3 / 2` and `1/t^2 + 1/(1-t)^2 ≥ 8`.
        push Not at h1 h2
        have hsin_mid : Real.sqrt 3 / 2 ≤ Real.sin (Real.pi * t) := by
          rw [← Real.sin_pi_div_three]
          rcases le_or_gt t (1 / 2) with hhalf | hhalf
          · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
          · rw [← Real.sin_pi_sub (Real.pi * t)]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
        have hsin_sq : 3 / 4 ≤ Real.sin (Real.pi * t) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hsin_mid 2
          rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
          linarith
        have hinv_sum : (8 : ℝ) ≤ 1 / t ^ 2 + 1 / (1 - t) ^ 2 := by
          have h1mt : 0 < 1 - t := sub_pos.mpr ht1
          rw [div_add_div _ _ (pow_pos ht0 2).ne' (pow_pos h1mt 2).ne',
            le_div_iff₀ (by positivity)]
          set s := t * (1 - t)
          have hs0 : 0 ≤ s := by positivity
          have hs4 : 4 * s ≤ 1 := by simp only [s]; nlinarith [sq_nonneg (1 - 2 * t)]
          have hid : 1 * (1 - t) ^ 2 + t ^ 2 * 1 - 8 * (t ^ 2 * (1 - t) ^ 2) =
              (1 - 4 * s) * (1 + 2 * s) := by simp only [s]; ring
          nlinarith
        have hfact : (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 +
            (Real.sin (Real.pi * t) / (Real.pi * (1 - t))) ^ 2 =
            (Real.sin (Real.pi * t) ^ 2 / Real.pi ^ 2) * (1 / t ^ 2 + 1 / (1 - t) ^ 2) := by
          have h1mt : 0 < 1 - t := sub_pos.mpr ht1
          field_simp [hpi.ne', ht0.ne', h1mt.ne']
        have hpi_sq : (3 / 5 : ℝ) ≤ 6 / Real.pi ^ 2 := by
          have hsq_lt : Real.pi ^ 2 < 10 := by nlinarith
          rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hpi)]
          linarith
        rw [hfact]
        calc (3 / 5 : ℝ) ≤ 6 / Real.pi ^ 2 := hpi_sq
          _ = (3 / 4 / Real.pi ^ 2) * 8 := by ring
          _ ≤ (Real.sin (Real.pi * t) ^ 2 / Real.pi ^ 2) * (1 / t ^ 2 + 1 / (1 - t) ^ 2) := by
              gcongr
  linarith

/-- **Single-run success probability of BHMT Amplitude Estimation**: for `M ≥ 2`, the output
estimate `sin (π y / M)` lies within `π / M` of `√a` with probability at least `3 / 5`. -/
theorem aePMF_good_ge_three_fifths {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} (hM : 2 ≤ M)
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hU : U (ket (x₀, false)) =
      (Real.sqrt a : ℂ) • embedFlag b φ₀ + (Real.sqrt (1 - a) : ℂ) • embedFlag (!b) φ₁) :
    (3 / 5 : ℝ) ≤
      ((aePMF M (by omega) U x₀ b).toOuterMeasure
        {y : Fin M | |aeEstimate M y - Real.sqrt a| ≤ Real.pi / M}).toReal := by
  classical
  have hMpos : 0 < M := by omega
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  set θ : ℝ := Real.arcsin (Real.sqrt a)
  have hsinθ : Real.sin θ = Real.sqrt a :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (Real.sqrt_le_one.mpr ha1)
  have hcosθ : Real.cos θ = Real.sqrt (1 - a) := by
    rw [Real.cos_arcsin, Real.sq_sqrt ha0]
  have hUθ : U (ket (x₀, false)) =
      (Real.sin θ : ℂ) • embedFlag b φ₀ + (Real.cos θ : ℂ) • embedFlag (!b) φ₁ := by
    rw [hsinθ, hcosθ]; exact hU
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg a)
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  set G : Finset (Fin M) := Finset.univ.filter fun y =>
    |aeEstimate M y - Real.sqrt a| ≤ Real.pi / M
  have hprob_eq : ((aePMF M hMpos U x₀ b).toOuterMeasure
      {y : Fin M | |aeEstimate M y - Real.sqrt a| ≤ Real.pi / M}).toReal =
      ∑ y ∈ G, (aePMF M hMpos U x₀ b y).toReal := by
    have hset : ({y : Fin M | |aeEstimate M y - Real.sqrt a| ≤ Real.pi / M} : Set (Fin M)) =
        ↑G := by
      ext y; simp [G]
    rw [hset, PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun y _ => by
        by_cases hy : y ∈ (G : Set (Fin M)) <;> simp [Set.indicator, hy, PMF.apply_ne_top])]
    simp only [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero, Finset.mem_coe,
      ← Finset.sum_filter]
    congr 1
    ext y
    simp
  rw [hprob_eq]
  have hsum_split : ∑ y ∈ G, (aePMF M hMpos U x₀ b y).toReal =
      (1 / 2 : ℝ) * ∑ y ∈ G, ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ y ∈ G, ‖geomAvg M (-(θ / Real.pi) - (y : ℝ) / M)‖ ^ 2 := by
    simp_rw [aePMF_apply_toReal M hMpos U x₀ b hφ₀ hφ₁ hUθ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum_split]
  -- Mirror map `y ↦ (M - y) % M` preserves `aeEstimate` and relates `-θ` to `+θ`.
  let mirror : Fin M → Fin M := fun y => ⟨(M - y.val) % M, Nat.mod_lt _ hMpos⟩
  have hmirror_sin : ∀ y : Fin M, aeEstimate M (mirror y) = aeEstimate M y := fun y => by
    simp only [aeEstimate, mirror]
    rcases Nat.eq_zero_or_pos y.val with hy0 | hypos
    · simp [hy0]
    · have hlt : M - y.val < M := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub y.isLt.le, mul_sub, sub_div,
        mul_div_cancel_right₀ _ hM0.ne', Real.sin_pi_sub]
  have hmirror_mem : ∀ {y : Fin M}, y ∈ G → mirror y ∈ G := fun {y} hy => by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rwa [hmirror_sin]
  have hmirror_norm : ∀ y : Fin M,
      ‖geomAvg M (-(θ / Real.pi) - (mirror y : ℝ) / M)‖ =
        ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ := fun y => by
    rw [← norm_geomAvg_neg M (-(θ / Real.pi) - (mirror y : ℝ) / M)]
    rcases Nat.eq_zero_or_pos y.val with hy0 | hypos
    · simp [mirror, hy0]
    · have hlt : M - y.val < M := by omega
      have heq : -(-(θ / Real.pi) - (mirror y : ℝ) / M) =
          (θ / Real.pi - (y : ℝ) / M) + (1 : ℤ) := by
        simp only [mirror, Nat.mod_eq_of_lt hlt, Nat.cast_sub y.isLt.le, Int.cast_one]
        field_simp [hM0.ne']
        ring
      rw [heq, norm_geomAvg_add_int]
  have hmirror_inj : Function.Injective mirror := fun y₁ y₂ h => by
    have hv := congrArg Fin.val h
    simp only [mirror] at hv
    rcases Nat.eq_zero_or_pos y₁.val with h1 | h1 <;>
      rcases Nat.eq_zero_or_pos y₂.val with h2 | h2
    · exact Fin.ext (by omega)
    · rw [h1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [h2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      exact Fin.ext (by omega)
  have hsym : ∑ y ∈ G, ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2 ≤
      ∑ y ∈ G, ‖geomAvg M (-(θ / Real.pi) - (y : ℝ) / M)‖ ^ 2 := by
    calc ∑ y ∈ G, ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2
        = ∑ y ∈ G, ‖geomAvg M (-(θ / Real.pi) - (mirror y : ℝ) / M)‖ ^ 2 :=
          Finset.sum_congr rfl fun y _ => by rw [hmirror_norm]
      _ = ∑ z ∈ G.image mirror, ‖geomAvg M (-(θ / Real.pi) - (z : ℝ) / M)‖ ^ 2 :=
          (Finset.sum_image (f := fun z : Fin M =>
            ‖geomAvg M (-(θ / Real.pi) - (z : ℝ) / M)‖ ^ 2)
            fun _ _ _ _ h => hmirror_inj h).symm
      _ ≤ ∑ z ∈ G, ‖geomAvg M (-(θ / Real.pi) - (z : ℝ) / M)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun _ hy =>
            hmirror_mem hy) (fun _ _ _ => sq_nonneg _)
  -- Suffices to show `3 / 5 ≤ ∑ y ∈ G, ‖geomAvg M (θ / π - y / M)‖^2`.
  suffices hplus : (3 / 5 : ℝ) ≤ ∑ y ∈ G, ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2 by
    linarith
  set x : ℝ := M * (θ / Real.pi)
  have hx0 : 0 ≤ x := by positivity
  have hx_le : x ≤ M / 2 := by
    simp only [x]
    have hdiv : θ / Real.pi ≤ 1 / 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left hdiv hM0.le]
  set k₀ : ℕ := ⌊x⌋₊
  have hk₀_le : (k₀ : ℝ) ≤ x := Nat.floor_le hx0
  have hk₀_lt_M : k₀ < M := by
    have : (k₀ : ℝ) < M := by linarith
    exact_mod_cast this
  set t : ℝ := x - k₀
  have ht0 : 0 ≤ t := sub_nonneg.mpr hk₀_le
  have ht1 : t < 1 := by
    simp only [t]
    linarith [Nat.lt_floor_add_one x]
  rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
  · -- Exact grid hit: `x = k₀`, so `y₀ = ⟨k₀, _⟩` already has probability `1`.
    let y₀ : Fin M := ⟨k₀, hk₀_lt_M⟩
    have hx_eq : x = k₀ := by linarith
    have hy₀_mem : y₀ ∈ G := by
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, aeEstimate, y₀, ← hsinθ]
      have harg : Real.pi * (k₀ : ℝ) / M = θ := by
        have : (k₀ : ℝ) = M * (θ / Real.pi) := hx_eq.symm
        rw [this]; field_simp [Real.pi_pos.ne', hM0.ne']
      rw [harg, sub_self, abs_zero]
      positivity
    have hgeom1 : ‖geomAvg M (θ / Real.pi - (y₀ : ℝ) / M)‖ = 1 := by
      have harg : θ / Real.pi - (y₀ : ℝ) / M = 0 := by
        simp only [y₀]
        have : (k₀ : ℝ) = M * (θ / Real.pi) := hx_eq.symm
        rw [this]; field_simp [hM0.ne']; ring
      rw [harg, geomAvg]
      simp [hM0.ne']
    have hle : ‖geomAvg M (θ / Real.pi - (y₀ : ℝ) / M)‖ ^ 2 ≤
        ∑ y ∈ G, ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2 :=
      Finset.single_le_sum (f := fun y : Fin M => ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2)
        (fun _ _ => sq_nonneg _) hy₀_mem
    rw [hgeom1, one_pow] at hle
    linarith
  · -- Non-integer `x`: both `y₀ = k₀` and `y₁ = k₀ + 1` lie in `G` and are distinct.
    have hk₁_lt_M : k₀ + 1 < M := by
      have h2k : (2 * k₀ : ℝ) < M := by linarith
      have h2kN : 2 * k₀ < M := by exact_mod_cast h2k
      omega
    let y₀ : Fin M := ⟨k₀, hk₀_lt_M⟩
    let y₁ : Fin M := ⟨k₀ + 1, hk₁_lt_M⟩
    have hne : y₀ ≠ y₁ := fun h => by have := congrArg Fin.val h; simp [y₀, y₁] at this
    have hy₀_mem : y₀ ∈ G := by
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, aeEstimate, y₀, ← hsinθ]
      calc |Real.sin (Real.pi * (k₀ : ℝ) / M) - Real.sin θ|
          ≤ |Real.pi * (k₀ : ℝ) / M - θ| := Real.abs_sin_sub_sin_le _ _
        _ = Real.pi * t / M := by
            have hsub : Real.pi * (k₀ : ℝ) / M - θ = -(Real.pi * t / M) := by
              simp only [t, x]; field_simp [Real.pi_pos.ne', hM0.ne']; ring
            rw [hsub, abs_neg, abs_of_pos (by positivity)]
        _ ≤ Real.pi / M := by
            rw [div_le_div_iff_of_pos_right hM0]; nlinarith [Real.pi_pos]
    have hy₁_mem : y₁ ∈ G := by
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, aeEstimate, y₁, ← hsinθ]
      calc |Real.sin (Real.pi * ((k₀ + 1 : ℕ) : ℝ) / M) - Real.sin θ|
          ≤ |Real.pi * ((k₀ + 1 : ℕ) : ℝ) / M - θ| := Real.abs_sin_sub_sin_le _ _
        _ = Real.pi * (1 - t) / M := by
            have hsub : Real.pi * ((k₀ + 1 : ℕ) : ℝ) / M - θ = Real.pi * (1 - t) / M := by
              simp only [t, x]; push_cast; field_simp [Real.pi_pos.ne', hM0.ne']; ring
            rw [hsub, abs_of_pos (by have : 0 < 1 - t := sub_pos.mpr ht1; positivity)]
        _ ≤ Real.pi / M := by
            rw [div_le_div_iff_of_pos_right hM0]; nlinarith [Real.pi_pos]
    have hsub2 : ({y₀, y₁} : Finset (Fin M)) ⊆ G := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hsum_ge : ‖geomAvg M (θ / Real.pi - (y₀ : ℝ) / M)‖ ^ 2 +
        ‖geomAvg M (θ / Real.pi - (y₁ : ℝ) / M)‖ ^ 2 ≤
        ∑ y ∈ G, ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2 := by
      calc ‖geomAvg M (θ / Real.pi - (y₀ : ℝ) / M)‖ ^ 2 +
            ‖geomAvg M (θ / Real.pi - (y₁ : ℝ) / M)‖ ^ 2
          = ∑ y ∈ ({y₀, y₁} : Finset (Fin M)), ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2 := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ y ∈ G, ‖geomAvg M (θ / Real.pi - (y : ℝ) / M)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => sq_nonneg _)
    have harg0 : θ / Real.pi - (y₀ : ℝ) / M = t / M := by
      simp only [y₀, t, x]; field_simp [hM0.ne']
    have harg1 : θ / Real.pi - (y₁ : ℝ) / M = (t - 1) / M := by
      simp only [y₁, t, x]; push_cast; field_simp [hM0.ne']; ring
    rw [harg0, harg1] at hsum_ge
    exact (dirichlet_two_point_ge hM ht_pos ht1).trans hsum_ge

end QuantumPhaseEstimation

/-! ### Median Amplification and Theorem 12 (`thm:amplitude_estimation`) -/

section MedianAmplification

/-- Median of a finite tuple `v : Fin L → ℝ`, defined as index `L / 2` of the sorted list. -/
noncomputable def medianOfFin {L : ℕ} (v : Fin L → ℝ) : ℝ :=
  ((List.ofFn v).insertionSort (· ≤ ·)).getD (L / 2) 0

private theorem countP_ofFn_eq_card_filter : ∀ {n : ℕ} (v : Fin n → ℝ) (P : ℝ → Bool),
    (List.ofFn v).countP P = (Finset.univ.filter fun i : Fin n => P (v i) = true).card
  | 0, _, _ => by simp
  | n + 1, v, P => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn_eq_card_filter (fun i => v i.succ) P,
      Fin.univ_succ, Finset.filter_cons]
    cases h0 : P (v 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Finset.filter_map, Finset.card_map]
      rfl
    · simp only [↓reduceIte, Finset.card_cons, Finset.filter_map, Finset.card_map]
      rfl

/-- If strictly more than `L / 2` entries of `v : Fin L → ℝ` lie in `[lo, hi]`, then
`medianOfFin v ∈ [lo, hi]`. -/
theorem medianOfFin_mem_Icc {L : ℕ} (hL : 0 < L) (v : Fin L → ℝ) {lo hi : ℝ}
    (hgood : (L / 2 : ℕ) < (Finset.univ.filter fun i : Fin L => lo ≤ v i ∧ v i ≤ hi).card) :
    lo ≤ medianOfFin v ∧ medianOfFin v ≤ hi := by
  classical
  set s : List ℝ := (List.ofFn v).insertionSort (· ≤ ·)
  have hperm : s.Perm (List.ofFn v) := List.perm_insertionSort (· ≤ ·) (List.ofFn v)
  have hlen : s.length = L := by rw [hperm.length_eq, List.length_ofFn]
  have hsorted : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) (List.ofFn v)
  have hmid_lt : L / 2 < s.length := by rw [hlen]; exact Nat.div_lt_self hL one_lt_two
  have hmed_eq : medianOfFin v = s[L / 2]'hmid_lt := by
    simp [medianOfFin, s, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid_lt]
  have hcount_eq : ∀ P : ℝ → Bool,
      s.countP P = (Finset.univ.filter fun i : Fin L => P (v i) = true).card := fun P => by
    rw [hperm.countP_eq, countP_ofFn_eq_card_filter]
  rw [hmed_eq]
  constructor
  · by_contra hlt
    push Not at hlt
    have hbad_ge : L / 2 + 1 ≤ s.countP (fun x => decide (x < lo)) := by
      have hsub : s.take (L / 2 + 1) <+: s := List.take_prefix _ _
      obtain ⟨r, hr⟩ := hsub
      have htake_all : ∀ x ∈ s.take (L / 2 + 1), x < lo := by
        intro x hx
        rw [List.mem_iff_getElem] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [List.getElem_take]
        have hj_le : j ≤ L / 2 := by
          rw [List.length_take, hlen, min_eq_left (by omega)] at hj; omega
        rcases eq_or_lt_of_le hj_le with rfl | hjlt
        · exact hlt
        · exact lt_of_le_of_lt (List.pairwise_iff_getElem.mp hsorted j (L / 2) _ _ hjlt) hlt
      have hcount_take : (s.take (L / 2 + 1)).countP (fun x => decide (x < lo)) = L / 2 + 1 := by
        rw [List.countP_eq_length.mpr (fun x hx => decide_eq_true (htake_all x hx)),
          List.length_take, hlen, min_eq_left (by omega)]
      rw [← hr, List.countP_append, hcount_take]
      omega
    have htotal : s.countP (fun x => decide (x < lo)) +
        s.countP (fun x => decide (lo ≤ x ∧ x ≤ hi)) ≤ L := by
      rw [hcount_eq, hcount_eq, ← Finset.card_union_of_disjoint]
      · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin L)
      · rw [Finset.disjoint_filter]
        intro i _ h1 h2
        simp only [decide_eq_true_eq] at h1 h2
        linarith
    have hgood' : L / 2 < s.countP (fun x => decide (lo ≤ x ∧ x ≤ hi)) := by
      rw [hcount_eq]
      simpa only [decide_eq_true_eq] using hgood
    omega
  · by_contra hgt
    push Not at hgt
    have hbad_ge : L - L / 2 ≤ s.countP (fun x => decide (hi < x)) := by
      have hdrop_all : ∀ x ∈ s.drop (L / 2), hi < x := by
        intro x hx
        rw [List.mem_iff_getElem] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [List.getElem_drop]
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simpa using hgt
        · exact lt_of_lt_of_le hgt
            (List.pairwise_iff_getElem.mp hsorted (L / 2) (L / 2 + j) _ _ (by omega))
      have hcount_drop : (s.drop (L / 2)).countP (fun x => decide (hi < x)) = L - L / 2 := by
        rw [List.countP_eq_length.mpr (fun x hx => decide_eq_true (hdrop_all x hx)),
          List.length_drop, hlen]
      have hsplit := List.take_append_drop (L / 2) s
      rw [← hsplit, List.countP_append, hcount_drop]
      omega
    have htotal : s.countP (fun x => decide (hi < x)) +
        s.countP (fun x => decide (lo ≤ x ∧ x ≤ hi)) ≤ L := by
      rw [hcount_eq, hcount_eq, ← Finset.card_union_of_disjoint]
      · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin L)
      · rw [Finset.disjoint_filter]
        intro i _ h1 h2
        simp only [decide_eq_true_eq] at h1 h2
        linarith
    have hgood' : L / 2 < s.countP (fun x => decide (lo ≤ x ∧ x ≤ hi)) := by
      rw [hcount_eq]
      simpa only [decide_eq_true_eq] using hgood
    omega

/-- Grid size `M = max 2 ⌈π A⌉₊` for BHMT Amplitude Estimation with accuracy `1 / A`. -/
noncomputable def aeGridSize (A : ℕ) : ℕ :=
  max 2 ⌈Real.pi * A⌉₊

/-- The BHMT grid size is always at least `2` (hence strictly positive). -/
theorem aeGridSize_pos (A : ℕ) : 0 < aeGridSize A := by
  rw [aeGridSize]; exact lt_of_lt_of_le two_pos (le_max_left 2 _)

/-- Number of median repetitions `L = ⌈50 log (1 / δ)⌉₊ + 1` for confidence `1 - δ`. -/
noncomputable def aeRepetitions (δ : ℝ) : ℕ :=
  ⌈50 * Real.log (1 / δ)⌉₊ + 1

/-- **Theorem 12 (`thm:amplitude_estimation`, BHMT00 Section 4, `main.tex:406-416`)**:
Given a natural number `A ≥ 1`, confidence `δ ∈ (0, 1)`, and an `(n + 1)`-qubit (or general
finite-dimensional `ι × Bool`) unitary `U` satisfying
`U |x₀, false⟩ = √a |φ₀, b⟩ + √(1 - a) |φ₁, !b⟩` with `‖φ₀‖ = ‖φ₁‖ = 1` and `a ∈ [0, 1]`,
running `L = aeRepetitions δ` independent instances of `aePMF (aeGridSize A)` and taking the
median outputs an estimator `λ` such that:
1. With probability at least `1 - δ`, `|λ - √a| ≤ 1 / A`;
2. The total number of applications of `U` (and of `U†`) is `L * (aeGridSize A)`, bounded above
   by `(50 * log (1 / δ) + 2) * (π * A + 2) = O(A log (1 / δ))`. -/
theorem amplitude_estimation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ} (hA : 0 < A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hU : U (ket (x₀, false)) =
      (Real.sqrt a : ℂ) • embedFlag b φ₀ + (Real.sqrt (1 - a) : ℂ) • embedFlag (!b) φ₁) :
    let M := aeGridSize A
    let L := aeRepetitions δ
    let p : PMF (Fin L → Fin M) :=
      Cslib.Probability.PMF.pi fun _ : Fin L => aePMF M (by simp [M, aeGridSize]) U x₀ b
    (p.toOuterMeasure {ω | (1 : ℝ) / A <
        |medianOfFin (fun r => aeEstimate M (ω r)) - Real.sqrt a|}).toReal ≤ δ ∧
      ((L * M : ℕ) : ℝ) ≤ (50 * Real.log (1 / δ) + 2) * (Real.pi * A + 2) := by
  classical
  intro M L p
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hMpos : 0 < M := by omega
  have hLpos : 0 < L := Nat.succ_pos _
  have hA0 : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hpiM : Real.pi / M ≤ 1 / A := by
    rw [div_le_div_iff₀ hM0 hA0, one_mul]
    have h1 : Real.pi * A ≤ (⌈Real.pi * A⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.pi * A⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 2 _
    linarith
  let q : PMF (Fin M) := aePMF M hMpos U x₀ b
  let score : Fin L → Fin M → ℝ :=
    fun _ y => if |aeEstimate M y - Real.sqrt a| ≤ Real.pi / M then 1 else 0
  have hmean_ge : (3 / 5 : ℝ) ≤ ∑ y : Fin M, (q y).toReal * score ⟨0, hLpos⟩ y := by
    have h1 := aePMF_good_ge_three_fifths hM2 U x₀ b hφ₀ hφ₁ ha0 ha1 hU
    have h2 : (q.toOuterMeasure
        {y : Fin M | |aeEstimate M y - Real.sqrt a| ≤ Real.pi / M}).toReal =
        ∑ y : Fin M, (q y).toReal * score ⟨0, hLpos⟩ y := by
      rw [PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun y _ => by
          by_cases hy : y ∈ {y : Fin M | |aeEstimate M y - Real.sqrt a| ≤ Real.pi / M}
          · simp [Set.indicator, hy, PMF.apply_ne_top]
          · simp [Set.indicator, hy])]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Set.indicator, Set.mem_ofPred_eq, score]
      split_ifs <;> simp
    linarith
  have hsum_mean : (L : ℝ) * (3 / 5 : ℝ) ≤
      ∑ r : Fin L, ∑ y : Fin M, (q y).toReal * score r y := by
    have hconst : ∀ r : Fin L, ∑ y : Fin M, (q y).toReal * score r y =
        ∑ y : Fin M, (q y).toReal * score ⟨0, hLpos⟩ y := fun _ => rfl
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hmean_ge (Nat.cast_nonneg L)
  constructor
  · have hsub : {ω : Fin L → Fin M | (1 : ℝ) / A <
        |medianOfFin (fun r => aeEstimate M (ω r)) - Real.sqrt a|} ⊆
        {ω : Fin L → Fin M | ∑ r : Fin L, score r (ω r) ≤
          (∑ r : Fin L, ∑ y : Fin M, (q y).toReal * score r y) - (Fintype.card (Fin L) : ℝ) *
            (1 / 10 : ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcount_le : (Finset.univ.filter fun r : Fin L =>
          Real.sqrt a - Real.pi / M ≤ aeEstimate M (ω r) ∧
            aeEstimate M (ω r) ≤ Real.sqrt a + Real.pi / M).card ≤ L / 2 := by
        by_contra hgt
        push Not at hgt
        have hmed := medianOfFin_mem_Icc hLpos (fun r => aeEstimate M (ω r)) hgt
        have habs : |medianOfFin (fun r => aeEstimate M (ω r)) - Real.sqrt a| ≤ Real.pi / M :=
          abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        linarith
      have hsum_eq : ∑ r : Fin L, score r (ω r) =
          ((Finset.univ.filter fun r : Fin L =>
            Real.sqrt a - Real.pi / M ≤ aeEstimate M (ω r) ∧
              aeEstimate M (ω r) ≤ Real.sqrt a + Real.pi / M).card : ℝ) := by
        simp only [score, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hiff : |aeEstimate M (ω r) - Real.sqrt a| ≤ Real.pi / M ↔
            Real.sqrt a - Real.pi / M ≤ aeEstimate M (ω r) ∧
              aeEstimate M (ω r) ≤ Real.sqrt a + Real.pi / M := by
          rw [abs_sub_le_iff]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        simp [hiff]
      have hdiv_le : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by
        have h := Nat.div_mul_le_self L 2
        have hR : ((L / 2 : ℕ) : ℝ) * 2 ≤ (L : ℝ) := by exact_mod_cast h
        linarith
      have hcard_fin : (Fintype.card (Fin L) : ℝ) = (L : ℝ) := by simp
      rw [hsum_eq, hcard_fin]
      have hle_R : ((Finset.univ.filter fun r : Fin L =>
          Real.sqrt a - Real.pi / M ≤ aeEstimate M (ω r) ∧
            aeEstimate M (ω r) ≤ Real.sqrt a + Real.pi / M).card : ℝ) ≤ (L / 2 : ℕ) := by
        exact_mod_cast hcount_le
      linarith
    have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin L => q) score
      (fun _ y _ => by simp only [score]; split_ifs <;> norm_num) (γ := (1 / 10 : ℝ)) (by norm_num)
    have hmono : (p.toOuterMeasure {ω : Fin L → Fin M | (1 : ℝ) / A <
        |medianOfFin (fun r => aeEstimate M (ω r)) - Real.sqrt a|}).toReal ≤
        (p.toOuterMeasure {ω : Fin L → Fin M | ∑ r : Fin L, score r (ω r) ≤
          (∑ r : Fin L, ∑ y : Fin M, (q y).toReal * score r y) - (Fintype.card (Fin L) : ℝ) *
            (1 / 10 : ℝ)}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (p.toOuterMeasure.mono hsub)
    refine hmono.trans (hhoeff.trans ?_)
    have hexp_le : -2 * (Fintype.card (Fin L) : ℝ) * (1 / 10 : ℝ) ^ 2 ≤ Real.log δ := by
      have hL_ge : 50 * Real.log (1 / δ) ≤ (L : ℝ) := by
        simp only [L, aeRepetitions, Nat.cast_add, Nat.cast_one]
        linarith [Nat.le_ceil (50 * Real.log (1 / δ))]
      have hlog_neg : Real.log (1 / δ) = -Real.log δ := by
        rw [one_div, Real.log_inv]
      rw [Fintype.card_fin]
      linarith
    calc Real.exp (-2 * (Fintype.card (Fin L) : ℝ) * (1 / 10 : ℝ) ^ 2)
        ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hexp_le
      _ = δ := Real.exp_log hδ0
  · have hlog_pos : 0 ≤ Real.log (1 / δ) := (Real.log_pos ((one_lt_div hδ0).mpr hδ1)).le
    have hL_le : (L : ℝ) ≤ 50 * Real.log (1 / δ) + 2 := by
      simp only [L, aeRepetitions, Nat.cast_add, Nat.cast_one]
      have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 50 * Real.log (1 / δ))
      linarith
    have hM_le : (M : ℝ) ≤ Real.pi * A + 2 := by
      simp only [M, aeGridSize]
      have hceil := Nat.ceil_lt_add_one (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg A))
      rcases le_total 2 ⌈Real.pi * A⌉₊ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; norm_num; nlinarith [Real.pi_pos]
    push_cast
    exact mul_le_mul hL_le hM_le (Nat.cast_nonneg M) (by positivity)

end MedianAmplification

end Papers.arxiv_2510_05089
