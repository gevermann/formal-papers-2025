module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Bagourd, Julian Jang-Jaccard, Vincent
   Lenders, Alain Mermoud, Torsten Hoefler, Cornelius Hempel, "Practical Challenges in Executing
   Shor's Algorithm on Existing Quantum Platforms", arXiv:2512.15330,
   https://arxiv.org/abs/2512.15330. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Effect of Decoherence on the QPE Distribution and MSB Eigenphase Fixed Points

Formalizes the decohered single-harmonic density-matrix model, its exact inverse-QFT
cosine-squared output distribution, and the MSB coarse-graining fixed-point classification from
`arXiv:2512.15330` (Appendix A.7, `main.tex:586-634`).

## Main definitions

* `Papers.arxiv_2512_15330.singleHarmonicBlockState`: the `m`-th coherent single-harmonic
  two-level state `2^{-1/2} (|2m⟩ + exp(2πi φ_eff) |2m + 1⟩)` on `ZMod (2 ^ t)`.
* `Papers.arxiv_2512_15330.singleHarmonicDensityMatrix`: the mixed density matrix
  `ρ_dec(φ_eff) = 2^{-(t - 1)} ∑_m |ψ_m⟩⟨ψ_m|` representing a phase register in which all higher
  phase bits have decohered into the maximally mixed state and only the lowest Fourier harmonic
  retains coherence at `φ_eff` (Appendix A.7, `main.tex:591-600`).
* `Papers.arxiv_2512_15330.eigenphaseSet`: the set `{s / r | s < r}` of ideal order-finding
  eigenphases.
* `Papers.arxiv_2512_15330.msbTrunc`: the MSB coarse-graining map `φ ↦ ⌊2 φ⌋ / 2` on `[0, 1)`.
* `Papers.arxiv_2512_15330.IsDyadicPhase`: predicate for terminating binary (dyadic) phases
  `k / 2 ^ m`.

## Main results

* `Papers.arxiv_2512_15330.isDensityMatrix_singleHarmonic`: `ρ_dec(φ_eff)` is a valid quantum
  density matrix (`Cslib.Quantum.IsDensityMatrix`).
* `Papers.arxiv_2512_15330.decohered_iqft_outcome_prob`: exact diagonal Born probability after
  applying `QFT_{2^t}⁻¹` to `ρ_dec(φ_eff)` is
  `(2 / 2 ^ t) * cos(π * (y - 2 ^ t * φ_eff) / 2 ^ t) ^ 2` (Appendix A.7, `main.tex:597-599`).
* `Papers.arxiv_2512_15330.decohered_iqft_peak_zero` and
  `Papers.arxiv_2512_15330.decohered_iqft_peak_half`: exact peak locations at `x⋆ = 0` for
  `φ_eff = 0` and `x⋆ = 2 ^ (t - 1)` for `φ_eff = 1 / 2`, with vanishing probability at the
  antipode.
* `Papers.arxiv_2512_15330.msbTrunc_fixedPoints_odd` and
  `Papers.arxiv_2512_15330.msbTrunc_fixedPoints_even`: complete classification of MSB fixed
  points in `eigenphaseSet r` (`{0}` for odd `r`, `{0, 1 / 2}` for even `r > 0`).
* `Papers.arxiv_2512_15330.not_unique_msb_fixedPoint_r6`,
  `Papers.arxiv_2512_15330.not_unique_msb_image_mem_r6`, and
  `Papers.arxiv_2512_15330.not_unique_dyadic_eigenphase_r6`: disproofs (logged in
  `README.md ## Formalization Notes`) of the Appendix A.7 claim (`main.tex:603-615`) that
  `φ = 1 / 2` is the sole eigenphase in `{0, 1/6, 1/3, 1/2, 2/3, 5/6}` with a stable MSB
  truncation or terminating binary expansion (witness: `φ = 0` is also fixed and dyadic).
-/

public section

namespace Papers.arxiv_2512_15330

open Cslib.Quantum Finset Matrix
open scoped ComplexOrder Real

/-! ### Single-Harmonic Decohered Density Matrix and Inverse-QFT Envelope -/

/-- The `m`-th pure block state `2^{-1/2} (|2m⟩ + exp(2πi φ_eff) |2m + 1⟩)` in `ZMod (2 ^ t)`. -/
noncomputable def singleHarmonicBlockState (t : ℕ) (φ_eff : ℝ) (m : Fin (2 ^ (t - 1))) :
    EuclideanSpace ℂ (ZMod (2 ^ t)) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (ket (((2 * m.val : ℕ) : ZMod (2 ^ t))) +
      Complex.exp (2 * π * Complex.I * (φ_eff : ℂ)) •
        ket (((2 * m.val + 1 : ℕ) : ZMod (2 ^ t))))

/-- Each block state `singleHarmonicBlockState t φ_eff m` has unit norm for `t ≥ 1`. -/
theorem norm_singleHarmonicBlockState {t : ℕ} (ht : 1 ≤ t) (φ_eff : ℝ) (m : Fin (2 ^ (t - 1))) :
    ‖singleHarmonicBlockState t φ_eff m‖ = 1 := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
  have hlt0 : 2 * m.val < 2 ^ t := by have := m.isLt; omega
  have hlt1 : 2 * m.val + 1 < 2 ^ t := by have := m.isLt; omega
  have hne : (((2 * m.val : ℕ) : ZMod (2 ^ t))) ≠ (((2 * m.val + 1 : ℕ) : ZMod (2 ^ t))) := by
    intro hEq
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt hlt0, ZMod.val_natCast_of_lt hlt1] at hval
    omega
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : ZMod (2 ^ t),
      ‖(singleHarmonicBlockState t φ_eff m).ofLp x‖ ^ 2 =
        if x = ((2 * m.val : ℕ) : ZMod (2 ^ t)) then (1 : ℝ) / 2
        else if x = ((2 * m.val + 1 : ℕ) : ZMod (2 ^ t)) then (1 : ℝ) / 2
        else 0 := fun x => by
    simp only [singleHarmonicBlockState, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
      Pi.add_apply, ket_apply, smul_eq_mul]
    by_cases hx0 : x = ((2 * m.val : ℕ) : ZMod (2 ^ t))
    · subst hx0
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, mul_zero, add_zero, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
      ring
    · rw [ite_eq_right hx0, ite_eq_right hx0, zero_add]
      by_cases hx1 : x = ((2 * m.val + 1 : ℕ) : ZMod (2 ^ t))
      · subst hx1
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
        have hexp_norm : ‖Complex.exp (2 * π * Complex.I * (φ_eff : ℂ))‖ = 1 := by
          have harg : (2 * π * Complex.I * (φ_eff : ℂ)) =
              ((2 * π * φ_eff : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hexp_norm, one_pow, mul_one]
        ring
      · rw [ite_eq_right hx1, ite_eq_right hx1, mul_zero, mul_zero, norm_zero, zero_pow two_ne_zero]
  simp_rw [hterm]
  have hsum :
      ∑ x : ZMod (2 ^ t),
        (if x = ((2 * m.val : ℕ) : ZMod (2 ^ t)) then (1 : ℝ) / 2
         else if x = ((2 * m.val + 1 : ℕ) : ZMod (2 ^ t)) then (1 : ℝ) / 2
         else 0) =
      (1 : ℝ) / 2 + (1 : ℝ) / 2 := by
    rw [Fintype.sum_eq_add (((2 * m.val : ℕ) : ZMod (2 ^ t)))
      (((2 * m.val + 1 : ℕ) : ZMod (2 ^ t))) hne]
    · simp
    · rintro x ⟨hx0, hx1⟩
      rw [ite_eq_right hx0, ite_eq_right hx1]
  linarith

/-- The mixed density matrix `ρ_dec(φ_eff)` on `ZMod (2 ^ t)` obtained when bits `1, ..., t - 1`
have fully decohered and only the lowest Fourier harmonic retains coherence at effective phase
`φ_eff` (Appendix A.7, `main.tex:591-600`). -/
noncomputable def singleHarmonicDensityMatrix (t : ℕ) (φ_eff : ℝ) :
    Matrix (ZMod (2 ^ t)) (ZMod (2 ^ t)) ℂ :=
  ((2 ^ (t - 1) : ℕ) : ℂ)⁻¹ •
    ∑ m : Fin (2 ^ (t - 1)), pureState (singleHarmonicBlockState t φ_eff m)

/-- `singleHarmonicDensityMatrix t φ_eff` is a valid quantum density matrix for every `t ≥ 1`
(positive semidefinite with trace `1`). -/
theorem isDensityMatrix_singleHarmonic {t : ℕ} (ht : 1 ≤ t) (φ_eff : ℝ) :
    IsDensityMatrix (singleHarmonicDensityMatrix t φ_eff) := by
  refine ⟨?_, ?_⟩
  · unfold singleHarmonicDensityMatrix
    have hinv_pos : (0 : ℂ) ≤ ((2 ^ (t - 1) : ℕ) : ℂ)⁻¹ := by
      rw [Complex.le_def]
      simp only [Complex.zero_re, Complex.zero_im, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        Complex.ofReal_re, Complex.ofReal_im, and_true]
      positivity
    exact (posSemidef_sum Finset.univ fun m _ =>
      posSemidef_pureState (singleHarmonicBlockState t φ_eff m)).smul hinv_pos
  · unfold singleHarmonicDensityMatrix
    rw [Matrix.trace_smul, Matrix.trace_sum]
    have htr : ∀ m : Fin (2 ^ (t - 1)),
        (pureState (singleHarmonicBlockState t φ_eff m)).trace = 1 := fun m => by
      rw [trace_pureState, norm_singleHarmonicBlockState ht]
      norm_num
    simp_rw [htr]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    have hne : ((2 ^ (t - 1) : ℕ) : ℂ) ≠ 0 := by positivity
    exact inv_mul_cancel₀ hne

/-- Squared modulus identity `‖1 + exp(2πi θ)‖ ^ 2 = 4 * cos(π θ) ^ 2`. -/
private lemma norm_one_add_exp_two_pi_I_sq (θ : ℝ) :
    ‖1 + Complex.exp (2 * π * Complex.I * (θ : ℂ))‖ ^ 2 = 4 * Real.cos (π * θ) ^ 2 := by
  have hexp : Complex.exp (2 * π * Complex.I * (θ : ℂ)) =
      ((Real.cos (2 * π * θ) : ℝ) : ℂ) + ((Real.sin (2 * π * θ) : ℝ) : ℂ) * Complex.I := by
    have harg : (2 * π * Complex.I * (θ : ℂ)) = ((2 * π * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.add_im, Complex.mul_im, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, add_zero, mul_one, sub_zero]
  have hcs := Real.cos_sq_add_sin_sq (2 * π * θ)
  have hdouble : Real.cos (2 * π * θ) = 2 * Real.cos (π * θ) ^ 2 - 1 := by
    have : 2 * π * θ = 2 * (π * θ) := by ring
    rw [this, Real.cos_two_mul]
  nlinarith

/-- Born measurement probability of outcome `y : ZMod (2 ^ t)` after applying the inverse QFT
`(qft (2 ^ t))⁻¹` to the decohered single-harmonic density matrix `singleHarmonicDensityMatrix`. -/
noncomputable def decoheredIQFTProb (t : ℕ) (φ_eff : ℝ) (y : ZMod (2 ^ t)) : ℝ :=
  let V : Matrix (ZMod (2 ^ t)) (ZMod (2 ^ t)) ℂ :=
    ((qft (2 ^ t))⁻¹ : unitaryGroup (ZMod (2 ^ t)) ℂ)
  (V * singleHarmonicDensityMatrix t φ_eff * Vᴴ) y y |>.re

/-- **Decohered inverse-QFT cosine-squared envelope** (Appendix A.7, `main.tex:595-600`):
applying `QFT_{2^t}⁻¹` to `singleHarmonicDensityMatrix t φ_eff` yields the exact diagonal Born
distribution
`p(y) = (2 / 2 ^ t) * cos(π * (y.val - 2 ^ t * φ_eff) / 2 ^ t) ^ 2`,
centered at `x⋆ = 2 ^ t * φ_eff`. -/
theorem decohered_iqft_outcome_prob {t : ℕ} (ht : 1 ≤ t) (φ_eff : ℝ) (y : ZMod (2 ^ t)) :
    let V : Matrix (ZMod (2 ^ t)) (ZMod (2 ^ t)) ℂ :=
      ((qft (2 ^ t))⁻¹ : unitaryGroup (ZMod (2 ^ t)) ℂ)
    (V * singleHarmonicDensityMatrix t φ_eff * Vᴴ) y y =
      ((2 / (2 ^ t : ℝ) *
        Real.cos (π * ((y.val : ℝ) - (2 ^ t : ℝ) * φ_eff) / (2 ^ t : ℝ)) ^ 2 : ℝ) : ℂ) := by
  intro V
  have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
  have hLpos : (0 : ℝ) < (2 ^ t : ℝ) := by positivity
  have hLne : (2 ^ t : ℝ) ≠ 0 := hLpos.ne'
  -- Expand `(V * (c • ∑_m pureState ψ_m) * Vᴴ) y y = c * ∑_m ‖(V *ᵥ ψ_m) y‖ ^ 2`.
  have hpure : ∀ ψ : EuclideanSpace ℂ (ZMod (2 ^ t)),
      (V * pureState ψ * Vᴴ) y y = ((‖(unitaryEquiv (qft (2 ^ t))⁻¹ ψ).ofLp y‖ ^ 2 : ℝ) : ℂ) := by
    intro ψ
    have hmul : (V * pureState ψ * Vᴴ) y y =
        (V *ᵥ ψ.ofLp) y * star ((V *ᵥ ψ.ofLp) y) := by
      simp only [Matrix.mul_apply, pureState_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
        dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  -- Compute `‖(QFT⁻¹ |ψ_m⟩)_y‖ ^ 2` for every block `m`.
  have hblock : ∀ m : Fin (2 ^ (t - 1)),
      ‖(unitaryEquiv (qft (2 ^ t))⁻¹ (singleHarmonicBlockState t φ_eff m)).ofLp y‖ ^ 2 =
        2 / (2 ^ t : ℝ) *
          Real.cos (π * ((y.val : ℝ) - (2 ^ t : ℝ) * φ_eff) / (2 ^ t : ℝ)) ^ 2 := by
    intro m
    have hlt0 : 2 * m.val < 2 ^ t := by have := m.isLt; omega
    have hlt1 : 2 * m.val + 1 < 2 ^ t := by have := m.isLt; omega
    have hVentry : ∀ x : ZMod (2 ^ t),
        V y x =
          Complex.exp (-2 * π * Complex.I * (x.val : ℂ) * (y.val : ℂ) / ((2 ^ t : ℕ) : ℂ)) /
            (Real.sqrt (2 ^ t : ℕ) : ℂ) := fun x => by
      change (star (qft (2 ^ t) : Matrix _ _ ℂ)) y x = _
      rw [Matrix.star_apply, qft_apply_eq_exp, star_div₀, Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj]
      congr 2
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    have hamp :
        (unitaryEquiv (qft (2 ^ t))⁻¹ (singleHarmonicBlockState t φ_eff m)).ofLp y =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ *
            Complex.exp (-2 * π * Complex.I * ((2 * m.val : ℕ) : ℂ) * (y.val : ℂ) /
              ((2 ^ t : ℕ) : ℂ))) *
            (1 + Complex.exp (2 * π * Complex.I *
              ((φ_eff - (y.val : ℝ) / (2 ^ t : ℝ) : ℝ) : ℂ))) := by
      have hlin :
          (unitaryEquiv (qft (2 ^ t))⁻¹ (singleHarmonicBlockState t φ_eff m)).ofLp y =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (V y ((2 * m.val : ℕ) : ZMod (2 ^ t)) +
                Complex.exp (2 * π * Complex.I * (φ_eff : ℂ)) *
                  V y ((2 * m.val + 1 : ℕ) : ZMod (2 ^ t))) := by
        unfold singleHarmonicBlockState
        rw [map_smul, map_add, map_smul]
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      rw [hlin, hVentry, hVentry, ZMod.val_natCast_of_lt hlt0, ZMod.val_natCast_of_lt hlt1]
      have hLneC : ((2 ^ t : ℕ) : ℂ) ≠ 0 := by positivity
      set E0 : ℂ := Complex.exp (-2 * π * Complex.I * ((2 * m.val : ℕ) : ℂ) * (y.val : ℂ) /
        ((2 ^ t : ℕ) : ℂ))
      set E1 : ℂ := Complex.exp (-2 * π * Complex.I * ((2 * m.val + 1 : ℕ) : ℂ) * (y.val : ℂ) /
        ((2 ^ t : ℕ) : ℂ))
      set Eφ : ℂ := Complex.exp (2 * π * Complex.I * (φ_eff : ℂ))
      set Eδ : ℂ := Complex.exp (2 * π * Complex.I *
        ((φ_eff - (y.val : ℝ) / (2 ^ t : ℝ) : ℝ) : ℂ))
      have hphase : E1 * Eφ = E0 * Eδ := by
        simp only [E0, E1, Eφ, Eδ]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        field_simp [hLneC]
        ring
      change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (E0 / (Real.sqrt (2 ^ t : ℕ) : ℂ) +
          Eφ * (E1 / (Real.sqrt (2 ^ t : ℕ) : ℂ))) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ * E0) * (1 + Eδ)
      calc
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (E0 / (Real.sqrt (2 ^ t : ℕ) : ℂ) +
            Eφ * (E1 / (Real.sqrt (2 ^ t : ℕ) : ℂ)))
            = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ * (E0 + E1 * Eφ) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ * (E0 + E0 * Eδ) := by
              rw [hphase]
        _ = _ := by ring
    rw [hamp, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
    have hnorm_phase :
        ‖Complex.exp (-2 * π * Complex.I * ((2 * m.val : ℕ) : ℂ) * (y.val : ℂ) /
          ((2 ^ t : ℕ) : ℂ))‖ = 1 := by
      have harg :
          -2 * π * Complex.I * ((2 * m.val : ℕ) : ℂ) * (y.val : ℂ) / ((2 ^ t : ℕ) : ℂ) =
            ((-2 * π * ((2 * m.val : ℕ) : ℝ) * (y.val : ℝ) / ((2 ^ t : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm_phase, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num), norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg _), norm_one_add_exp_two_pi_I_sq]
    have hcos_eq :
        Real.cos (π * (φ_eff - (y.val : ℝ) / (2 ^ t : ℝ))) =
          Real.cos (π * ((y.val : ℝ) - (2 ^ t : ℝ) * φ_eff) / (2 ^ t : ℝ)) := by
      rw [← Real.cos_neg]
      congr 1
      field_simp [hLne]
      ring
    rw [hcos_eq]
    push_cast
    ring
  -- Assemble the matrix conjugation over the `2 ^ (t - 1)` blocks.
  unfold singleHarmonicDensityMatrix
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [hpure, hblock]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((2 ^ (t - 1) : ℕ) : ℂ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Peak and zero locations of the decohered cosine-squared envelope at `φ_eff = 0` and
`φ_eff = 1 / 2` (Appendix A.7, `main.tex:614-628`):
* For `φ_eff = 0`: peak value `2 / 2 ^ t` at `y = 0`, vanishing at `y = 2 ^ (t - 1)`.
* For `φ_eff = 1 / 2`: peak value `2 / 2 ^ t` at `y = 2 ^ (t - 1)`, vanishing at `y = 0`. -/
theorem decohered_iqft_peaks_zero_and_half {t : ℕ} (ht : 1 ≤ t) :
    (decoheredIQFTProb t 0 0 = 2 / (2 ^ t : ℝ) ∧
      decoheredIQFTProb t 0 ((2 ^ (t - 1) : ℕ) : ZMod (2 ^ t)) = 0) ∧
    (decoheredIQFTProb t (1 / 2) ((2 ^ (t - 1) : ℕ) : ZMod (2 ^ t)) = 2 / (2 ^ t : ℝ) ∧
      decoheredIQFTProb t (1 / 2) 0 = 0) := by
  have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
  have hlt_half : 2 ^ (t - 1) < 2 ^ t := by
    have hpos : 0 < 2 ^ (t - 1) := by positivity
    omega
  have hhalf_real : ((2 ^ (t - 1) : ℕ) : ℝ) / (2 ^ t : ℝ) = 1 / 2 := by
    have h2tR : (2 ^ t : ℝ) = 2 * ((2 ^ (t - 1) : ℕ) : ℝ) := by exact_mod_cast h2t
    have hpos : ((2 ^ (t - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h2tR]; field_simp [hpos]
  have hval_half : (((2 ^ (t - 1) : ℕ) : ZMod (2 ^ t)).val : ℝ) = ((2 ^ (t - 1) : ℕ) : ℝ) := by
    rw [ZMod.val_natCast_of_lt hlt_half]
  have hprob : ∀ φ_eff y, decoheredIQFTProb t φ_eff y =
      2 / (2 ^ t : ℝ) *
        Real.cos (π * ((y.val : ℝ) - (2 ^ t : ℝ) * φ_eff) / (2 ^ t : ℝ)) ^ 2 := fun φ_eff y => by
    unfold decoheredIQFTProb
    dsimp only
    rw [decohered_iqft_outcome_prob ht φ_eff y, Complex.ofReal_re]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hprob]; simp
  · rw [hprob, hval_half]
    have harg : π * (((2 ^ (t - 1) : ℕ) : ℝ) - (2 ^ t : ℝ) * 0) / (2 ^ t : ℝ) = π / 2 := by
      rw [mul_zero, sub_zero, mul_div_assoc, hhalf_real]; ring
    rw [harg, Real.cos_pi_div_two]; simp
  · rw [hprob, hval_half]
    have harg : π * (((2 ^ (t - 1) : ℕ) : ℝ) - (2 ^ t : ℝ) * (1 / 2)) / (2 ^ t : ℝ) = 0 := by
      have h2tR : (2 ^ t : ℝ) = 2 * ((2 ^ (t - 1) : ℕ) : ℝ) := by exact_mod_cast h2t
      rw [h2tR]; ring
    rw [harg, Real.cos_zero]; simp
  · rw [hprob]
    have harg : π * (((0 : ZMod (2 ^ t)).val : ℝ) - (2 ^ t : ℝ) * (1 / 2)) / (2 ^ t : ℝ) =
        -(π / 2) := by
      have hLne : (2 ^ t : ℝ) ≠ 0 := by positivity
      simp only [ZMod.val_zero, Nat.cast_zero, zero_sub]
      field_simp [hLne]
    rw [harg, Real.cos_neg, Real.cos_pi_div_two]; simp

/-! ### MSB Coarse-Graining Fixed Points and Formalization Note for Appendix A.7 -/

/-- The set of ideal order-finding eigenphases `Φ_r = {s / r | s ∈ {0, ..., r - 1}}`
(Appendix A.7, `main.tex:605, 619`). -/
def eigenphaseSet (r : ℕ) : Set ℝ :=
  {φ : ℝ | ∃ s : Fin r, φ = (s.val : ℝ) / (r : ℝ)}

/-- The MSB coarse-graining map on `[0, 1)`: retains only the most significant binary digit
`msb(φ) = ⌊2 φ⌋ / 2`, equal to `0` on `[0, 1/2)` and `1/2` on `[1/2, 1)`
(Appendix A.7, `main.tex:602-625`). -/
noncomputable def msbTrunc (φ : ℝ) : ℝ :=
  ((⌊2 * φ⌋ : ℤ) : ℝ) / 2

/-- Predicate for a real phase having a terminating binary (dyadic) expansion `k / 2 ^ m`. -/
def IsDyadicPhase (φ : ℝ) : Prop :=
  ∃ m k : ℕ, φ = (k : ℝ) / (2 : ℝ) ^ m

/-- Evaluation of `msbTrunc` on `[0, 1/2)` and `[1/2, 1)`. -/
theorem msbTrunc_eq_zero_of_mem_Ico {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1 / 2) :
    msbTrunc φ = 0 := by
  unfold msbTrunc
  have hfl : ⌊2 * φ⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl]; simp

theorem msbTrunc_eq_half_of_mem_Ico {φ : ℝ} (h0 : 1 / 2 ≤ φ) (h1 : φ < 1) :
    msbTrunc φ = 1 / 2 := by
  unfold msbTrunc
  have hfl : ⌊2 * φ⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl]; norm_num

/-- Characterization of fixed points of `msbTrunc` inside `[0, 1)`: `msbTrunc φ = φ` iff
`φ = 0 ∨ φ = 1 / 2`. -/
theorem msbTrunc_eq_self_iff_of_mem_Ico {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) :
    msbTrunc φ = φ ↔ φ = 0 ∨ φ = 1 / 2 := by
  by_cases hlt : φ < 1 / 2
  · rw [msbTrunc_eq_zero_of_mem_Ico h0 hlt]
    constructor
    · intro h; exact Or.inl h.symm
    · rintro (rfl | rfl)
      · rfl
      · linarith
  · push Not at hlt
    rw [msbTrunc_eq_half_of_mem_Ico hlt h1]
    constructor
    · intro h; exact Or.inr h.symm
    · rintro (rfl | rfl)
      · linarith
      · rfl

/-- Complete classification of MSB fixed points for odd `r`: `{φ ∈ Φ_r | msb(φ) = φ} = {0}`. -/
theorem msbTrunc_fixedPoints_odd {r : ℕ} (hodd : Odd r) :
    {φ ∈ eigenphaseSet r | msbTrunc φ = φ} = {0} := by
  have hr : 0 < r := by obtain ⟨k, rfl⟩ := hodd; omega
  ext φ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, hfix⟩
    have h0 : 0 ≤ (s.val : ℝ) / (r : ℝ) := by positivity
    have h1 : (s.val : ℝ) / (r : ℝ) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr hr)]
      exact_mod_cast s.isLt
    rcases (msbTrunc_eq_self_iff_of_mem_Ico h0 h1).mp hfix with hzero | hhalf
    · exact hzero
    · exfalso
      have h2s : 2 * s.val = r := by
        have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
        have hR : (2 : ℝ) * (s.val : ℝ) = (r : ℝ) := by
          field_simp [hrne] at hhalf; linarith
        exact_mod_cast hR
      obtain ⟨k, hk⟩ := hodd
      omega
  · rintro rfl
    refine ⟨⟨⟨0, hr⟩, by simp⟩, msbTrunc_eq_zero_of_mem_Ico le_rfl (by norm_num)⟩

/-- Complete classification of MSB fixed points for even `r > 0`:
`{φ ∈ Φ_r | msb(φ) = φ} = {0, 1 / 2}`. -/
theorem msbTrunc_fixedPoints_even {r : ℕ} (hr : 0 < r) (heven : Even r) :
    {φ ∈ eigenphaseSet r | msbTrunc φ = φ} = {0, 1 / 2} := by
  obtain ⟨k, hk⟩ := heven
  have hkpos : 0 < k := by omega
  ext φ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, hfix⟩
    have h0 : 0 ≤ (s.val : ℝ) / (r : ℝ) := by positivity
    have h1 : (s.val : ℝ) / (r : ℝ) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr hr)]
      exact_mod_cast s.isLt
    exact (msbTrunc_eq_self_iff_of_mem_Ico h0 h1).mp hfix
  · rintro (rfl | rfl)
    · exact ⟨⟨⟨0, hr⟩, by simp⟩, msbTrunc_eq_zero_of_mem_Ico le_rfl (by norm_num)⟩
    · refine ⟨⟨⟨k, by omega⟩, ?_⟩, msbTrunc_eq_half_of_mem_Ico le_rfl (by norm_num)⟩
      have hrR : (r : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show r = 2 * k by omega)
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
      rw [hrR]; field_simp [hkR]

/-- For every even `r > 0`, the MSB truncation of EVERY eigenphase in `Φ_r` lies in `Φ_r`. -/
theorem msbTrunc_image_subset_even {r : ℕ} (hr : 0 < r) (heven : Even r) :
    ∀ φ ∈ eigenphaseSet r, msbTrunc φ ∈ eigenphaseSet r := by
  intro φ hφ
  obtain ⟨s, rfl⟩ := hφ
  have h0 : 0 ≤ (s.val : ℝ) / (r : ℝ) := by positivity
  have h1 : (s.val : ℝ) / (r : ℝ) < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr hr)]
    exact_mod_cast s.isLt
  have hfix := msbTrunc_fixedPoints_even hr heven
  by_cases hlt : (s.val : ℝ) / (r : ℝ) < 1 / 2
  · rw [msbTrunc_eq_zero_of_mem_Ico h0 hlt]
    exact ⟨⟨0, hr⟩, by simp⟩
  · push Not at hlt
    rw [msbTrunc_eq_half_of_mem_Ico hlt h1]
    obtain ⟨k, hk⟩ := heven
    have hkpos : 0 < k := by omega
    refine ⟨⟨k, by omega⟩, ?_⟩
    have hrR : (r : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show r = 2 * k by omega)
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    rw [hrR]; field_simp [hkR]

/-- Specialization to `N = 15 (r = 4)` and `N = 21 (r = 6)`: BOTH have the identical MSB
fixed-point set `{0, 1 / 2}` (Appendix A.7, `main.tex:603-628`). -/
theorem msbTrunc_fixedPoints_r4_and_r6 :
    {φ ∈ eigenphaseSet 4 | msbTrunc φ = φ} = {0, 1 / 2} ∧
      {φ ∈ eigenphaseSet 6 | msbTrunc φ = φ} = {0, 1 / 2} :=
  ⟨msbTrunc_fixedPoints_even (by omega) ⟨2, rfl⟩,
    msbTrunc_fixedPoints_even (by omega) ⟨3, rfl⟩⟩

/-- **Disproof 1 (Appendix A.7, `main.tex:603-615`)**: among the six eigenphases
`Φ_6 = {0, 1/6, 1/3, 1/2, 2/3, 5/6}` for `N = 21 (r = 6)`, `φ = 1/2` is NOT the sole fixed point
of MSB truncation, because `φ = 0` is also a fixed point (`0 = 0.0000...`). -/
theorem not_unique_msb_fixedPoint_r6 :
    ¬ (∀ φ ∈ eigenphaseSet 6, msbTrunc φ = φ → φ = 1 / 2) := by
  intro h
  have h0_mem : (0 : ℝ) ∈ eigenphaseSet 6 := ⟨⟨0, by omega⟩, by simp⟩
  have h0_fix : msbTrunc 0 = 0 := msbTrunc_eq_zero_of_mem_Ico le_rfl (by norm_num)
  have h0_eq : (0 : ℝ) = 1 / 2 := h 0 h0_mem h0_fix
  norm_num at h0_eq

/-- **Disproof 2 (Appendix A.7, `main.tex:607-611`)**: under the literal reading "after all bits
except the MSB are erased, the truncated expansion remains an exact eigenphase in `Φ_6`", `φ = 1/2`
is NOT unique — in fact EVERY eigenphase in `Φ_6` (e.g. `φ = 0` and `φ = 1/6`) maps into `Φ_6`. -/
theorem not_unique_msb_image_mem_r6 :
    ¬ (∀ φ ∈ eigenphaseSet 6, msbTrunc φ ∈ eigenphaseSet 6 → φ = 1 / 2) := by
  intro h
  have hmem : ((1 : ℝ) / 6) ∈ eigenphaseSet 6 := ⟨⟨1, by omega⟩, by norm_num⟩
  have himg : msbTrunc (1 / 6) ∈ eigenphaseSet 6 :=
    msbTrunc_image_subset_even (by omega) ⟨3, rfl⟩ (1 / 6) hmem
  have hEq : (1 : ℝ) / 6 = 1 / 2 := h (1 / 6) hmem himg
  norm_num at hEq

/-- **Disproof 3 (Appendix A.7, `main.tex:603-615`)**: even if "stable binary expansion" is
interpreted as having a terminating binary (dyadic) expansion, `φ = 1/2` is still NOT unique in
`Φ_6`, because `φ = 0 = 0 / 2^0` is also dyadic. -/
theorem not_unique_dyadic_eigenphase_r6 :
    ¬ (∀ φ ∈ eigenphaseSet 6, IsDyadicPhase φ → φ = 1 / 2) := by
  intro h
  have h0_mem : (0 : ℝ) ∈ eigenphaseSet 6 := ⟨⟨0, by omega⟩, by simp⟩
  have h0_dyadic : IsDyadicPhase 0 := ⟨0, 0, by norm_num⟩
  have h0_eq : (0 : ℝ) = 1 / 2 := h 0 h0_mem h0_dyadic
  norm_num at h0_eq

/-- Exact dyadic characterization for `r = 4` vs `r = 6`: all four eigenphases in `Φ_4` are dyadic,
whereas in `Φ_6` exactly `{0, 1 / 2}` are dyadic. -/
theorem dyadic_eigenphases_r4_and_r6 :
    (∀ φ ∈ eigenphaseSet 4, IsDyadicPhase φ) ∧
      {φ ∈ eigenphaseSet 6 | IsDyadicPhase φ} = {0, 1 / 2} := by
  constructor
  · rintro φ ⟨s, rfl⟩
    exact ⟨2, s.val, by norm_num⟩
  · ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨m, k, hEq⟩⟩
      have hnat : s.val * 2 ^ m = 6 * k := by
        have hR : (s.val : ℝ) * (2 : ℝ) ^ m = 6 * (k : ℝ) := by
          have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hpow] at hEq
          push_cast at hEq
          linarith
        exact_mod_cast hR
      have h3dvd : 3 ∣ s.val * 2 ^ m := ⟨2 * k, by omega⟩
      have hcop : Nat.Coprime 3 (2 ^ m) :=
        Nat.Coprime.pow_right m (by decide : Nat.Coprime 3 2)
      have h3s : 3 ∣ s.val := hcop.dvd_of_dvd_mul_right h3dvd
      have hs := s.isLt
      have hs_cases : s.val = 0 ∨ s.val = 3 := by omega
      rcases hs_cases with hs0 | hs3
      · left; rw [hs0]; norm_num
      · right; rw [hs3]; norm_num
    · rintro (rfl | rfl)
      · exact ⟨⟨⟨0, by omega⟩, by simp⟩, ⟨0, 0, by norm_num⟩⟩
      · exact ⟨⟨⟨3, by omega⟩, by norm_num⟩, ⟨1, 1, by norm_num⟩⟩

/-- Sharp characterization: among *nonzero* eigenphases in `Φ_r` (for any even `r > 0`, including
both `r = 6` and `r = 4`), `φ = 1 / 2` is indeed the unique fixed point of `msbTrunc`. -/
theorem nonzero_msb_fixedPoints_even {r : ℕ} (hr : 0 < r) (heven : Even r) :
    {φ ∈ eigenphaseSet r | φ ≠ 0 ∧ msbTrunc φ = φ} = {1 / 2} := by
  have hfix := msbTrunc_fixedPoints_even hr heven
  ext φ
  constructor
  · rintro ⟨hmem, hne, hmsb⟩
    have h2 : φ ∈ ({0, 1 / 2} : Set ℝ) := hfix ▸ ⟨hmem, hmsb⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2 ⊢
    rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · rfl
  · rintro rfl
    have h2 : (1 / 2 : ℝ) ∈ {φ ∈ eigenphaseSet r | msbTrunc φ = φ} := by
      rw [hfix]; simp
    exact ⟨h2.1, by norm_num, h2.2⟩

end Papers.arxiv_2512_15330
