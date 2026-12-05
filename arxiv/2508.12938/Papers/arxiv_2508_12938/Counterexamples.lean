module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawan Bhattacharyya, Turbasu Chatterjee,
   Pankaj Agrawal, Prasenjit Deb, "Modified security analysis of device-independent quantum key
   distribution with random key basis", arXiv:2508.12938 (v1), https://arxiv.org/abs/2508.12938.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12938.ConvexLowerBound
public import Papers.arxiv_2508_12938.OptimizationLipschitz

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Errata Counterexamples and Intended-Domain Non-Vacuity Witnesses

Genuine-carrier counterexamples for all mathematical errata identified in `arXiv:2508.12938v1`
(`README.md#formalization-notes`), together with joint intended-domain non-vacuity checks (Tsirelson
Bell state
achieving positive asymptotic key rate `asymptoticKeyRate > 0` and nonempty CHSH slice
minimization for Theorem 2 and Lemma 8).
-/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius
namespace Papers.arxiv_2508_12938

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-! ### 1. Pinching Property 7 (`lines 683–691`) and Negative-CHSH Symmetry (`eqn967`) -/
section Property7AndNegativeSymmetry

/-- **Counterexample to Pinching Property 7 (`lines 683–691`)**: on `ρ = |+⟩⟨+|` and
computational-basis pinching `P`, `(Λ[ρ])² = (1/4) • 1 ≠ (1/2) • 1 = Λ[ρ²]`. -/
theorem erratum_property7_cfc_pinching_ne :
    let ρ : Matrix (Fin 2) (Fin 2) ℝ := angleProj ℝ (Real.pi / 2)
    let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![angleProj ℝ 0, 1 - angleProj ℝ 0]
    ρ.IsDensityMatrix ∧ IsBinaryProjMeas P ∧
      cfc (fun t : ℝ ↦ t ^ 2) (pinchingChannel P ρ) ≠
        pinchingChannel P (cfc (fun t : ℝ ↦ t ^ 2) ρ) := by
  intro ρ P
  have hP0 := isBinaryProjMeas_angleProj (𝕜 := ℝ) 0
  have hρdm : ρ.IsDensityMatrix := isDensityMatrix_angleProj (𝕜 := ℝ) (Real.pi / 2)
  have hρH : ρ.IsHermitian := hρdm.isHermitian
  have hρ2 : ρ * ρ = ρ := angleProj_mul_self (𝕜 := ℝ) (Real.pi / 2)
  have hcos : Real.cos (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hsin : Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hΛ : pinchingChannel P ρ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [pinchingChannel_def, Fin.sum_univ_two]; ext i j
    fin_cases i <;> fin_cases j <;> simp [P, ρ, Matrix.mul_apply, Fin.sum_univ_two,
      angleProj_zero, angleProj_apply_00, angleProj_apply_11, hcos, hsin]
  have hcfc (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) :
      cfc (fun t : ℝ ↦ t ^ 2) A = A * A := by
    rw [show (fun t : ℝ ↦ t ^ 2) = (fun t ↦ t * t) from funext sq,
      cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ A hA.isSelfAdjoint]
  refine ⟨hρdm, hP0, ?_⟩
  rw [hcfc _ (isHermitian_pinchingChannel hP0.isHermitian hρH), hcfc _ hρH, hρ2, hΛ]
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, ↓reduceIte, mul_one] at h00
  norm_num at h00

private lemma exists_unitary_neg_twoQubitCHSH (𝕜 : Type*) [RCLike 𝕜] :
    ∃ W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ (φA φB : ℝ), Wᴴ * twoQubitCHSH 𝕜 φA φB * W = -twoQubitCHSH 𝕜 φA φB) ∧
      (∀ (θ : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜),
        pinchingChannel (bipartitePinchingProj (dB := Fin 2)
            ![angleProj 𝕜 θ, 1 - angleProj 𝕜 θ]) (W * ρ * Wᴴ) =
          W * pinchingChannel (bipartitePinchingProj (dB := Fin 2)
            ![angleProj 𝕜 θ, 1 - angleProj 𝕜 θ]) ρ * Wᴴ) := by
  let Y : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
  let W := Y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  have hYY : Yᴴ * Y = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hYY' : Y * Yᴴ = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hWW : Wᴴ * W = 1 := by rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, hYY, Matrix.one_kronecker_one]
  have hWW' : W * Wᴴ = 1 := by rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, hYY', Matrix.one_kronecker_one]
  have hYobs (θ : ℝ) : Yᴴ * angleObs 𝕜 θ * Y = -angleObs 𝕜 θ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, angleObs_eq_cos_sin]
  have hYproj (θ : ℝ) : Y * angleProj 𝕜 θ * Yᴴ = 1 - angleProj 𝕜 θ := by
    have hid : ((Real.cos (θ / 2) : ℝ) : 𝕜) ^ 2 + ((Real.sin (θ / 2) : ℝ) : 𝕜) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have h1c : (1 : 𝕜) - ((Real.cos (θ / 2) : ℝ) : 𝕜) ^ 2 = ((Real.sin (θ / 2) : ℝ) : 𝕜) ^ 2 := by
      rw [← hid]; ring
    have h1s : (1 : 𝕜) - ((Real.sin (θ / 2) : ℝ) : 𝕜) ^ 2 = ((Real.cos (θ / 2) : ℝ) : 𝕜) ^ 2 := by
      rw [← hid]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, angleProj_apply_00,
        angleProj_apply_01, angleProj_apply_10, angleProj_apply_11, h1c, h1s]
  refine ⟨W, hWW, hWW', fun φA φB ↦ ?_, fun θ ρ ↦ ?_⟩
  · have hblk (A B : Matrix (Fin 2) (Fin 2) 𝕜) : Wᴴ * (A ⊗ₖ B) * W = (Yᴴ * A * Y) ⊗ₖ B := by
      simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [twoQubitCHSH_def, generalCHSH_def]; simp only [Matrix.mul_sub, Matrix.sub_mul, hblk, hYobs]
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply]; ring
  · have hQ0 : Wᴴ * (angleProj 𝕜 θ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)) * W =
        (1 - angleProj 𝕜 θ) ⊗ₖ 1 := by
      have hYh : Yᴴ = -Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        show Yᴴ * angleProj 𝕜 θ * Y = Y * angleProj 𝕜 θ * Yᴴ by
          simp only [hYh, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc], hYproj]
    have hsubk : (1 - angleProj 𝕜 θ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜) =
        1 - angleProj 𝕜 θ ⊗ₖ 1 := by
      ext ⟨a, b⟩ ⟨a', b'⟩; by_cases ha : a = a' <;> by_cases hb : b = b' <;>
        simp [Matrix.kroneckerMap_apply, ha, hb]
    have h0 : Wᴴ * ((1 - angleProj 𝕜 θ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)) * W =
        angleProj 𝕜 θ ⊗ₖ 1 := by
      rw [hsubk, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hWW, hQ0, hsubk, sub_sub_cancel]
    let P := bipartitePinchingProj (dB := Fin 2) ![angleProj 𝕜 θ, 1 - angleProj 𝕜 θ]
    let Q := bipartitePinchingProj (dB := Fin 2) ![1 - angleProj 𝕜 θ, angleProj 𝕜 θ]
    have hPswap (i : Fin 2) : P i * W = W * Q i := by
      rw [show P i * W = W * (Wᴴ * P i * W) by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW', Matrix.one_mul]]
      congr 1; fin_cases i <;> simp only [P, Q, bipartitePinchingProj_def]
      · exact hQ0
      · exact h0
    have hPswap' (i : Fin 2) : Wᴴ * P i = Q i * Wᴴ := by
      rw [show Wᴴ * P i = Wᴴ * (P i * (W * Wᴴ)) by rw [hWW', Matrix.mul_one],
        ← Matrix.mul_assoc (P i) W Wᴴ, hPswap, ← Matrix.mul_assoc Wᴴ (W * Q i) Wᴴ,
        ← Matrix.mul_assoc Wᴴ W (Q i), hWW, Matrix.one_mul]
    rw [pinchingChannel_def, pinchingChannel_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Matrix.mul_add, Matrix.add_mul]
    have hterm (i : Fin 2) : P i * (W * ρ * Wᴴ) * P i = W * (Q i * ρ * Q i) * Wᴴ := by
      calc _ = (P i * W) * ρ * (Wᴴ * P i) := by simp only [Matrix.mul_assoc]
        _ = (W * Q i) * ρ * (Q i * Wᴴ) := by rw [hPswap, hPswap']
        _ = _ := by simp only [Matrix.mul_assoc]
    change P 0 * (W * ρ * Wᴴ) * P 0 + P 1 * (W * ρ * Wᴴ) * P 1 = _
    rw [hterm 0, hterm 1, add_comm]
    simp only [Q, bipartitePinchingProj_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]

/-- Score sign symmetry `cStarTwoQubit 𝕜 λ (-S) = cStarTwoQubit 𝕜 λ S`. -/
theorem cStarTwoQubit_neg {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (S : ℝ) : cStarTwoQubit 𝕜 lam (-S) = cStarTwoQubit 𝕜 lam S := by
  obtain ⟨W, hWW, hWW', hWchsh, hWpinch⟩ := exists_unitary_neg_twoQubitCHSH 𝕜
  have hle (T : ℝ) : cStarTwoQubit 𝕜 lam (-T) ≤ cStarTwoQubit 𝕜 lam T := by
    by_cases hne : { relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ |
      (φA : ℝ) (φB : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
      (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧ φB ∈ Set.Icc 0 (Real.pi / 2) ∧
        ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = T) }.Nonempty
    · rw [cStarTwoQubit_def (S := T)]
      refine le_csInf hne ?_; rintro _ ⟨φA, φB, ρ, ⟨hA, hB, hρ, hT⟩, rfl⟩
      have hWT : RCLike.re ((W * ρ * Wᴴ) * twoQubitCHSH 𝕜 φA φB).trace = -T := by
        rw [show (W * ρ * Wᴴ) * twoQubitCHSH 𝕜 φA φB =
            W * (ρ * (Wᴴ * twoQubitCHSH 𝕜 φA φB)) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm W, show ρ * (Wᴴ * twoQubitCHSH 𝕜 φA φB) * W =
            ρ * (Wᴴ * twoQubitCHSH 𝕜 φA φB * W) by simp only [Matrix.mul_assoc],
          hWchsh, Matrix.mul_neg, Matrix.trace_neg, map_neg, hT]
      have hcost : relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
            ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] (W * ρ * Wᴴ) =
          relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
            ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ := by
        simp only [relEntPinchingCost_def, hWpinch,
          relativeEntropyBits_conj_of_conjTranspose_mul_self hWW]
      exact hcost ▸ cStarTwoQubit_le_relEntPinchingCost hA hB
        (hρ.conj_of_conjTranspose_mul_self hWW) hWT h0 h1
    · have hWchsh' (φA φB : ℝ) : W * twoQubitCHSH 𝕜 φA φB * Wᴴ = -twoQubitCHSH 𝕜 φA φB := by
        calc W * twoQubitCHSH 𝕜 φA φB * Wᴴ
            = -(W * (Wᴴ * twoQubitCHSH 𝕜 φA φB * W) * Wᴴ) := by
              rw [hWchsh, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
          _ = -((W * Wᴴ) * twoQubitCHSH 𝕜 φA φB * (W * Wᴴ)) := by simp only [Matrix.mul_assoc]
          _ = -twoQubitCHSH 𝕜 φA φB := by rw [hWW', Matrix.one_mul, Matrix.mul_one]
      have hne_neg : { relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
            ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ |
          (φA : ℝ) (φB : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
          (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧ φB ∈ Set.Icc 0 (Real.pi / 2) ∧
            ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = -T) } = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro _ ⟨φA, φB, ρ, ⟨hA, hB, hρ, hT⟩, rfl⟩
        have hWρ : (Wᴴ * ρ * W).IsDensityMatrix := by
          simpa only [Matrix.conjTranspose_conjTranspose] using
            hρ.conj_of_conjTranspose_mul_self (W := Wᴴ)
              (by rw [Matrix.conjTranspose_conjTranspose]; exact hWW')
        have hWT : RCLike.re ((Wᴴ * ρ * W) * twoQubitCHSH 𝕜 φA φB).trace = T := by
          rw [show (Wᴴ * ρ * W) * twoQubitCHSH 𝕜 φA φB =
              Wᴴ * (ρ * (W * twoQubitCHSH 𝕜 φA φB)) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm Wᴴ, show ρ * (W * twoQubitCHSH 𝕜 φA φB) * Wᴴ =
              ρ * (W * twoQubitCHSH 𝕜 φA φB * Wᴴ) by simp only [Matrix.mul_assoc],
            hWchsh', Matrix.mul_neg, Matrix.trace_neg, map_neg, hT, neg_neg]
        exact hne ⟨_, φA, φB, Wᴴ * ρ * W, ⟨hA, hB, hWρ, hWT⟩, rfl⟩
      rw [cStarTwoQubit_def (S := -T), hne_neg, Real.sInf_empty]
      exact cStarTwoQubit_nonneg h0 h1 T
  exact le_antisymm (hle S) (by simpa using hle (-S))

/-- **Counterexample to `eqn967`**: `C*_{ℂ^{4×4}}(S) = 0 ∀ S ≤ 0` fails on `[-2√2, -2)`. -/
theorem erratum_eqn967_cStar_neg_tsirelson_pos {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {S : ℝ}
    (hS : S ∈ Set.Ico (-2 * Real.sqrt 2) (-2)) :
    0 < (-S - 2) ^ 2 / (16 * Real.log 2) ∧
      (-S - 2) ^ 2 / (16 * Real.log 2) ≤ cStarTwoQubit 𝕜 lam S ∧
      0 < cStarTwoQubit 𝕜 lam (-2 * Real.sqrt 2) := by
  have hlog : 0 < 16 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hpos : 0 < (-S - 2) ^ 2 / (16 * Real.log 2) :=
    div_pos (pow_pos (by linarith [hS.2]) 2) hlog
  have hnegS : -S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2) :=
    ⟨by linarith [hS.2, Real.sqrt_nonneg 2], by linarith [hS.1]⟩
  have hbd := cStarTwoQubit_ge_analyticPinchingLowerBound (𝕜 := 𝕜) h0 h1 hnegS
  rw [cStarTwoQubit_neg h0 h1 S, analyticPinchingLowerBound_def,
    max_eq_right (by linarith [hS.2] : 0 ≤ -S - 2)] at hbd
  have hts : 0 < cStarTwoQubit 𝕜 lam (-2 * Real.sqrt 2) := by
    have h2lt : 2 < 2 * Real.sqrt 2 := by linarith [one_lt_sqrt_two]
    have hbd' := cStarTwoQubit_ge_analyticPinchingLowerBound (𝕜 := 𝕜) h0 h1
      (S := 2 * Real.sqrt 2) ⟨by linarith, le_rfl⟩
    rw [← cStarTwoQubit_neg h0 h1 (2 * Real.sqrt 2), ← neg_mul] at hbd'
    exact lt_of_lt_of_le (analyticPinchingLowerBound_pos_of_two_lt h2lt) hbd'
  exact ⟨hpos, hbd, hts⟩

end Property7AndNegativeSymmetry

/-! ### 2. `eqn102` Quadrant Asymmetry and Repaired SDP Counterexamples -/
section QuadrantAndSDP

/-- **Counterexample to `eqn102` (`lines 1042–1058`)**: `twoQubitCHSH` changes under `φ_B ↦ π - φ_B`
and for fixed `λ = 0` at `φ_A = π / 2, S = 2`, the optimum strictly drops between `φ_B = 0` and
`φ_B = π`. -/
theorem erratum_eqn102_angle_asymmetry :
    twoQubitCHSH ℝ (Real.pi / 2) (Real.pi - Real.pi / 4) ≠
        twoQubitCHSH ℝ (Real.pi / 2) (Real.pi / 4) ∧
      cStarTwoQubitForAngles ℝ 0 (Real.pi / 2) Real.pi 2 = 0 ∧
      0 < cStarTwoQubitForAngles ℝ 0 (Real.pi / 2) 0 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ ↦ M (0, 0) (0, 0)) heq
    simp [twoQubitCHSH_apply, Real.cos_pi_div_two, Real.cos_pi_sub, Real.cos_pi_div_four] at h00
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · rw [cStarTwoQubitForAngles_def]
    apply le_antisymm _ (cStar_nonneg (by norm_num) (by norm_num)
      (isBinaryProjMeas_angleProj (𝕜 := ℝ) 0) (isBinaryProjMeas_angleProj (𝕜 := ℝ) _) _ _)
    let ρ₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      angleProj ℝ (Real.pi / 2) ⊗ₖ angleProj ℝ 0
    have hρ₁_h : ρ₁.IsHermitian := Matrix.IsHermitian.kronecker
      ((isBinaryProjMeas_angleProj (Real.pi / 2)).isHermitian 0)
      ((isBinaryProjMeas_angleProj 0).isHermitian 0)
    have hρ₁_2 : ρ₁ * ρ₁ = ρ₁ := by
      rw [← Matrix.mul_kronecker_mul]; congr 1
      · simpa using (isBinaryProjMeas_angleProj (𝕜 := ℝ) (Real.pi / 2)).orth 0 0
      · simpa using (isBinaryProjMeas_angleProj (𝕜 := ℝ) 0).orth 0 0
    have hρ₁_dm : ρ₁.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
      ⟨by simpa only [Matrix.mul_one, hρ₁_h.eq, hρ₁_2] using
            Matrix.PosSemidef.one.mul_mul_conjTranspose_same ρ₁,
       by rw [Matrix.trace_kronecker, trace_angleProj, trace_angleProj, mul_one]⟩
    have hS₁ : RCLike.re (ρ₁ * twoQubitCHSH ℝ (Real.pi / 2) Real.pi).trace = 2 := by
      have hcos : Real.cos (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
        rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, div_pow,
          Real.sq_sqrt (by norm_num)]; norm_num
      have hcs : Real.cos (Real.pi / 2 / 2) * Real.sin (Real.pi / 2 / 2) = 1 / 2 := by
        rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four,
          Real.sin_pi_div_four]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, ρ₁, Matrix.kroneckerMap_apply,
        twoQubitCHSH_apply, angleProj_apply_00, angleProj_apply_01, angleProj_apply_10,
        angleProj_apply_11, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
        Real.cos_pi_div_two, Real.sin_pi_div_two, zero_div]
      norm_num; nlinarith [hcos, hcs, Real.cos_sq_add_sin_sq (Real.pi / 2 / 2)]
    have hpinch₁ : pinchingChannel (bipartitePinchingProj (dB := Fin 2)
        ![angleProj ℝ (Real.pi / 2), 1 - angleProj ℝ (Real.pi / 2)]) ρ₁ = ρ₁ := by
      refine pinchingChannel_eq_self_of_commute
        (mul_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := ℝ) (Real.pi / 2)).orth)
        (sum_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := ℝ) (Real.pi / 2)).sum_eq_one)
        fun i ↦ ?_
      have hQ := angleProj_mul_self (𝕜 := ℝ) (Real.pi / 2)
      fin_cases i <;> simp [bipartitePinchingProj_def, ρ₁, ← Matrix.mul_kronecker_mul, hQ,
        Matrix.mul_sub, Matrix.sub_mul]
    have hcost₁ : relEntPinchingCost 0 ![angleProj ℝ 0, 1 - angleProj ℝ 0]
        ![angleProj ℝ (Real.pi / 2), 1 - angleProj ℝ (Real.pi / 2)] ρ₁ = 0 := by
      rw [relEntPinchingCost_def, hpinch₁, zero_mul, zero_add, sub_zero, one_mul,
        relativeEntropyBits_def, sub_self, Matrix.mul_zero, Matrix.trace_zero, map_zero, zero_div]
    trans relEntPinchingCost 0 ![angleProj ℝ 0, 1 - angleProj ℝ 0]
      ![angleProj ℝ (Real.pi / 2), 1 - angleProj ℝ (Real.pi / 2)] ρ₁
    · rw [cStar_def]
      exact csInf_le ⟨0, fun _ ⟨σ, ⟨hσ, _⟩, h⟩ ↦ h ▸ relEntPinchingCost_nonneg (by norm_num)
        (by norm_num) (isBinaryProjMeas_angleProj 0) (isBinaryProjMeas_angleProj _)
        hσ.posSemidef⟩ ⟨ρ₁, ⟨hρ₁_dm, hS₁⟩, rfl⟩
    · exact hcost₁.le
  · let ρ₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      angleProj ℝ 0 ⊗ₖ (1 - angleProj ℝ 0)
    have hP0 := isBinaryProjMeas_angleProj (𝕜 := ℝ) 0
    have hPπ := isBinaryProjMeas_angleProj (𝕜 := ℝ) (Real.pi / 2)
    have hρ₂_h : ρ₂.IsHermitian := Matrix.IsHermitian.kronecker (hP0.isHermitian 0)
      (hP0.isHermitian 1)
    have hρ₂_2 : ρ₂ * ρ₂ = ρ₂ := by
      rw [← Matrix.mul_kronecker_mul]; congr 1
      · simpa using hP0.orth 0 0
      · simpa using hP0.orth 1 1
    have hρ₂_dm : ρ₂.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
      ⟨by simpa only [Matrix.mul_one, hρ₂_h.eq, hρ₂_2] using
            Matrix.PosSemidef.one.mul_mul_conjTranspose_same ρ₂,
       by rw [Matrix.trace_kronecker, trace_angleProj, Matrix.trace_sub, Matrix.trace_one,
            Fintype.card_fin, trace_angleProj]; norm_num⟩
    have hS₂ : RCLike.re (ρ₂ * twoQubitCHSH ℝ (Real.pi / 2) 0).trace = 2 := by
      simp [ρ₂, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.kroneckerMap_apply, twoQubitCHSH_apply, angleProj_zero]
      norm_num
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpinch_chsh : pinchingChannel (bipartitePinchingProj (dB := Fin 2)
        ![angleProj ℝ (Real.pi / 2), 1 - angleProj ℝ (Real.pi / 2)])
        (twoQubitCHSH ℝ (Real.pi / 2) 0) = 0 := by
      have hQπ : ∀ i j : Fin 2, angleProj ℝ (Real.pi / 2) i j = 1 / 2 := by
        have hcos : Real.cos (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
          rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, div_pow,
            Real.sq_sqrt (by norm_num)]; norm_num
        have hsin : Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
          rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
            Real.sq_sqrt (by norm_num)]; norm_num
        have hcs : Real.cos (Real.pi / 2 / 2) * Real.sin (Real.pi / 2 / 2) = 1 / 2 := by
          rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four,
            Real.sin_pi_div_four]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
        intro i j; rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl <;>
          simp [angleProj_apply_00, angleProj_apply_01, angleProj_apply_10, angleProj_apply_11,
            hcos, hsin, hcs]
      have h0p : pinchingChannel ![angleProj ℝ (Real.pi / 2), 1 - angleProj ℝ (Real.pi / 2)]
          (angleObs ℝ 0) = 0 := by
        rw [pinchingChannel_def, Fin.sum_univ_two]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, angleObs_eq_cos_sin, hQπ] <;> ring
      have hch : twoQubitCHSH ℝ (Real.pi / 2) 0 = (-2 : ℝ) • (angleObs ℝ 0 ⊗ₖ angleObs ℝ 0) := by
        rw [twoQubitCHSH_def, generalCHSH_def]; ext ⟨a, b⟩ ⟨a', b'⟩
        simp [Matrix.kroneckerMap_apply]; ring
      have hk (A B : Matrix (Fin 2) (Fin 2) ℝ) :
          pinchingChannel (bipartitePinchingProj (dB := Fin 2)
            ![angleProj ℝ (Real.pi / 2), 1 - angleProj ℝ (Real.pi / 2)]) (A ⊗ₖ B) =
          (pinchingChannel ![angleProj ℝ (Real.pi / 2), 1 - angleProj ℝ (Real.pi / 2)] A) ⊗ₖ B := by
        simp only [pinchingChannel_def, bipartitePinchingProj_def, Fin.sum_univ_two,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply]; ring
      rw [hch, pinchingChannel_smul, hk, h0p, Matrix.zero_kronecker, smul_zero]
    have hlb : (4 * Real.log 2)⁻¹ ≤ cStarTwoQubitForAngles ℝ 0 (Real.pi / 2) 0 2 := by
      rw [cStarTwoQubitForAngles_def, cStar_def]
      refine le_csInf ⟨_, ⟨ρ₂, ⟨hρ₂_dm, hS₂⟩, rfl⟩⟩ ?_
      rintro _ ⟨ρ, ⟨hρ, hS⟩, rfl⟩
      let Q1 := bipartitePinchingProj (dB := Fin 2)
        ![angleProj ℝ (Real.pi / 2), 1 - angleProj ℝ (Real.pi / 2)]
      have htr0 : ((pinchingChannel Q1 ρ) * twoQubitCHSH ℝ (Real.pi / 2) 0).trace = 0 := by
        rw [← trace_mul_pinchingChannel_eq, hpinch_chsh, Matrix.mul_zero, Matrix.trace_zero]
      have hdiff : ((ρ - pinchingChannel Q1 ρ) * twoQubitCHSH ℝ (Real.pi / 2) 0).trace = 2 := by
        rw [Matrix.sub_mul, Matrix.trace_sub, htr0, sub_zero]; simpa using hS
      have hcs : 2 ≤ 4 * ‖ρ - pinchingChannel Q1 ρ‖ := by
        have hM : ‖twoQubitCHSH ℝ (Real.pi / 2) 0‖ = 4 := frobenius_norm_twoQubitCHSH _ _
        have hre : 2 ≤ |RCLike.re ((ρ - pinchingChannel Q1 ρ) *
            twoQubitCHSH ℝ (Real.pi / 2) 0).trace| := by rw [hdiff]; norm_num
        have hi := (RCLike.abs_re_le_norm ⟪twoQubitCHSH ℝ (Real.pi / 2) 0,
            ρ - pinchingChannel Q1 ρ⟫_ℝ).trans
          (norm_inner_le_norm (twoQubitCHSH ℝ (Real.pi / 2) 0) (ρ - pinchingChannel Q1 ρ))
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          (isHermitian_twoQubitCHSH (Real.pi / 2) 0).eq, Matrix.trace_mul_comm, hM] at hi
        linarith
      have hsq : 1 / 4 ≤ ‖ρ - pinchingChannel Q1 ρ‖ ^ 2 := by
        nlinarith [norm_nonneg (ρ - pinchingChannel Q1 ρ)]
      have hent := inv_log_two_mul_frobenius_norm_sq_le_relativeEntropyBits
        ((isBinaryProjMeas_iff _).mpr ⟨isHermitian_bipartitePinchingProj hPπ.isHermitian,
          mul_bipartitePinchingProj hPπ.orth, sum_bipartitePinchingProj hPπ.sum_eq_one⟩) hρ
      rw [relEntPinchingCost_def, zero_mul, zero_add, sub_zero, one_mul]
      calc (4 * Real.log 2)⁻¹ = (Real.log 2)⁻¹ * (1 / 4) := by ring
        _ ≤ (Real.log 2)⁻¹ * ‖ρ - pinchingChannel Q1 ρ‖ ^ 2 := by gcongr
        _ ≤ relativeEntropyBits ρ (pinchingChannel Q1 ρ) := hent
    exact lt_of_lt_of_le (inv_pos.mpr (mul_pos (by norm_num) hlog2)) hlb

private lemma norm_sq_sub_pinchingChannel_le_one {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {ρ : Matrix (dA × dB) (dA × dB) ℝ} (hρ : ρ.IsDensityMatrix)
    {P : Fin 2 → Matrix dA dA ℝ} (hP : IsBinaryProjMeas P) :
    ‖ρ - pinchingChannel (bipartitePinchingProj (dB := dB) P) ρ‖ ^ 2 ≤ 1 := by
  let Q := bipartitePinchingProj (dB := dB) P
  have hQh := isHermitian_bipartitePinchingProj (dB := dB) hP.isHermitian
  have hsq : ‖ρ - pinchingChannel Q ρ‖ ^ 2 ≤ ‖ρ‖ ^ 2 := by
    have horth : RCLike.re ⟪ρ - pinchingChannel Q ρ, pinchingChannel Q ρ⟫_ℝ = 0 := by
      dsimp [Q]; rw [inner_sub_left, frobenius_inner_pinchingChannel_left hQh,
        frobenius_inner_pinchingChannel_left hQh,
        pinchingChannel_pinchingChannel (mul_bipartitePinchingProj hP.orth) ρ, sub_self]
    have hadd : ‖(ρ - pinchingChannel Q ρ) + pinchingChannel Q ρ‖ ^ 2 =
        ‖ρ - pinchingChannel Q ρ‖ ^ 2 + 2 * RCLike.re
          ⟪ρ - pinchingChannel Q ρ, pinchingChannel Q ρ⟫_ℝ + ‖pinchingChannel Q ρ‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ),
        norm_sq_eq_re_inner (𝕜 := ℝ), inner_add_left, inner_add_right, inner_add_right,
        map_add, map_add, map_add, real_inner_comm (pinchingChannel Q ρ)]; ring
    rw [sub_add_cancel, horth, mul_zero, add_zero] at hadd
    linarith [sq_nonneg ‖pinchingChannel Q ρ‖]
  have hρ1 := frobenius_norm_le_one_of_isDensityMatrix hρ
  have : ‖ρ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ρ]
  linarith

/-- **Counterexample to negated-max SDP equations `eqn4.6`, `eqn5.27`, and `eqn5.30`**:
(1) negating `sSup` of the positive objective yields `≤ -μ / 8 < 0 < n*(S)`; (2) maximizing the
linear epigraph objective `λ t₀ + (1 - λ) t₁ + (μ / 2) t₂` over feasible `frobEpigraphBlock`
matrices is unbounded above. -/
theorem erratum_sdp_negated_max_false {lam mu S : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hmu : 0 < mu)
    (hS : S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) :
    (0 < nStarFrob ℝ lam mu S ∧
      -sSup { frobPinchingObj lam mu ![angleProj ℝ 0, 1 - angleProj ℝ 0]
        ![angleProj ℝ φA, 1 - angleProj ℝ φA] ρ |
        (φA) (φB) (ρ) (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧ φB ∈ Set.Icc 0 (Real.pi / 2) ∧
          ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH ℝ φA φB).trace = S) } < 0) ∧
    (∀ M : ℝ, ∃ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (t0 t1 t2 : ℝ),
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH ℝ (Real.pi / 2) (Real.pi / 2)).trace = S ∧
      (frobEpigraphBlock t0 (ρ - pinchingChannel
        (bipartitePinchingProj ![angleProj ℝ 0, 1 - angleProj ℝ 0]) ρ)).PosSemidef ∧
      (frobEpigraphBlock t1 (ρ - pinchingChannel
        (bipartitePinchingProj ![angleProj ℝ (Real.pi / 2), 1 - angleProj ℝ (Real.pi / 2)])
        ρ)).PosSemidef ∧
      (frobEpigraphBlock t2 ρ).PosSemidef ∧ M ≤ lam * t0 + (1 - lam) * t1 + (mu / 2) * t2) := by
  obtain ⟨ρ₀, hρ₀, hS₀⟩ := exists_isDensityMatrix_twoQubitCHSH_eq (𝕜 := ℝ) hS
  have hpi : Real.pi / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  have hn_pos : mu / 8 ≤ nStarFrob ℝ lam mu S :=
    (exists_theorem6_unshifted_counterexample (𝕜 := ℝ) h0 h1).1 hmu.le hS |>.2
  have hlb_pt : ∀ (φA φB : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      ρ.IsDensityMatrix → mu / 8 ≤ frobPinchingObj lam mu
        ![angleProj ℝ 0, 1 - angleProj ℝ 0] ![angleProj ℝ φA, 1 - angleProj ℝ φA] ρ := by
    intro φA φB ρ hρ
    have hnorm := frobenius_norm_sq_ge_inv_card_of_isDensityMatrix hρ
    rw [Fintype.card_prod, Fintype.card_fin] at hnorm; rw [frobPinchingObj_def]
    nlinarith [sq_nonneg ‖ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2)
      ![angleProj ℝ 0, 1 - angleProj ℝ 0]) ρ‖, sq_nonneg ‖ρ - pinchingChannel
      (bipartitePinchingProj (dB := Fin 2) ![angleProj ℝ φA, 1 - angleProj ℝ φA]) ρ‖]
  have hsup_pos : mu / 8 ≤ sSup { frobPinchingObj lam mu ![angleProj ℝ 0, 1 - angleProj ℝ 0]
      ![angleProj ℝ φA, 1 - angleProj ℝ φA] ρ |
      (φA) (φB) (ρ) (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧ φB ∈ Set.Icc 0 (Real.pi / 2) ∧
        ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH ℝ φA φB).trace = S) } := by
    have hBdd : BddAbove { frobPinchingObj lam mu ![angleProj ℝ 0, 1 - angleProj ℝ 0]
        ![angleProj ℝ φA, 1 - angleProj ℝ φA] ρ |
        (φA) (φB) (ρ) (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧ φB ∈ Set.Icc 0 (Real.pi / 2) ∧
          ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH ℝ φA φB).trace = S) } := by
      refine ⟨4 + mu / 2, ?_⟩; rintro _ ⟨φA, φB, ρ, ⟨_, _, hρ, _⟩, rfl⟩
      have hρ1 := frobenius_norm_le_one_of_isDensityMatrix hρ
      have hsub0 := norm_sq_sub_pinchingChannel_le_one hρ (isBinaryProjMeas_angleProj 0)
      have hsub1 := norm_sq_sub_pinchingChannel_le_one hρ (isBinaryProjMeas_angleProj φA)
      rw [frobPinchingObj_def]
      have hρsq : ‖ρ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ρ]
      have t0 := mul_le_mul_of_nonneg_left hsub0 h0
      have t1 := mul_le_mul_of_nonneg_left hsub1 (sub_nonneg.mpr h1)
      have t2 := mul_le_mul_of_nonneg_left hρsq (by positivity : 0 ≤ mu / 2)
      linarith
    exact (hlb_pt (Real.pi / 2) (Real.pi / 2) ρ₀ hρ₀).trans
      (le_csSup hBdd ⟨Real.pi / 2, Real.pi / 2, ρ₀, ⟨hpi, hpi, hρ₀, hS₀⟩, rfl⟩)
  refine ⟨⟨lt_of_lt_of_le (by linarith) hn_pos, by linarith⟩, fun M ↦ ?_⟩
  let t : ℝ := max 1 |M|
  have ht1 : 1 ≤ t := le_max_left 1 |M|
  have hsub (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (hP : IsBinaryProjMeas P) :
      (frobEpigraphBlock t
        (ρ₀ - pinchingChannel (bipartitePinchingProj (dB := Fin 2) P) ρ₀)).PosSemidef := by
    rw [frobEpigraphBlock_def, ← frobenius_norm_sq_le_iff_posSemidef_fromBlocks]
    exact (norm_sq_sub_pinchingChannel_le_one hρ₀ hP).trans ht1
  have hρpsd : (frobEpigraphBlock t ρ₀).PosSemidef := by
    rw [frobEpigraphBlock_def, ← frobenius_norm_sq_le_iff_posSemidef_fromBlocks]
    have := frobenius_norm_le_one_of_isDensityMatrix hρ₀; nlinarith [norm_nonneg ρ₀]
  refine ⟨ρ₀, t, t, t, hρ₀, hS₀, hsub _ (isBinaryProjMeas_angleProj 0),
    hsub _ (isBinaryProjMeas_angleProj (Real.pi / 2)), hρpsd, ?_⟩
  have hM : M ≤ t := (le_abs_self M).trans (le_max_right 1 |M|)
  nlinarith [show 0 ≤ t by linarith]

end QuadrantAndSDP

/-! ### 3. Lemma 8, Theorem 2 (`eqn11`), Theorem 3 (`eqn5.56n`), `eqnF.145`, and Theorem 6 -/
section OptimizationAndTheorem6Errata

/-- **Counterexample to Lemma 8 (`eqn1475`)**: for `μ > 0`, `λ ∈ [0, 1]`, and ANY density
matrix `ρ`, `Re ⟪∇_ρ n(ρ), ρ⟫ ≥ μ / dim > 0`, so `frobPinchingGrad ... ρ ≠ 0` everywhere. -/
theorem erratum_lemma8_grad_ne_zero {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA] [DecidableEq dA]
    [Nonempty dA] [Fintype dB] [DecidableEq dB] [Nonempty dB] {lam mu : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hmu : 0 < mu) {P0 P1 : Fin 2 → Matrix dA dA 𝕜}
    (hP0 : IsBinaryProjMeas P0) (hP1 : IsBinaryProjMeas P1)
    {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    mu / (Fintype.card (dA × dB) : ℝ) ≤ RCLike.re ⟪frobPinchingGrad lam mu P0 P1 ρ, ρ⟫_𝕜 ∧
      frobPinchingGrad lam mu P0 P1 ρ ≠ 0 := by
  have hinner (P : Fin 2 → Matrix dA dA 𝕜) (hP : IsBinaryProjMeas P) :
      RCLike.re ⟪ρ - pinchingChannel (bipartitePinchingProj (dB := dB) P) ρ, ρ⟫_𝕜 =
        ‖ρ - pinchingChannel (bipartitePinchingProj (dB := dB) P) ρ‖ ^ 2 := by
    let Q := bipartitePinchingProj (dB := dB) P
    have hQh := isHermitian_bipartitePinchingProj (dB := dB) hP.isHermitian
    have horth : RCLike.re ⟪ρ - pinchingChannel Q ρ, pinchingChannel Q ρ⟫_𝕜 = 0 := by
      dsimp [Q]; rw [inner_sub_left, frobenius_inner_pinchingChannel_left hQh,
        frobenius_inner_pinchingChannel_left hQh,
        pinchingChannel_pinchingChannel (mul_bipartitePinchingProj hP.orth) ρ, sub_self, map_zero]
    rw [show ⟪ρ - pinchingChannel Q ρ, ρ⟫_𝕜 =
        ⟪ρ - pinchingChannel Q ρ, (ρ - pinchingChannel Q ρ) + pinchingChannel Q ρ⟫_𝕜 by
      rw [sub_add_cancel], inner_add_right, map_add, horth, add_zero,
      ← norm_sq_eq_re_inner (𝕜 := 𝕜)]
  have hre : RCLike.re ⟪frobPinchingGrad lam mu P0 P1 ρ, ρ⟫_𝕜 =
      (2 * lam) * ‖ρ - pinchingChannel (bipartitePinchingProj P0) ρ‖ ^ 2 +
        (2 * (1 - lam)) * ‖ρ - pinchingChannel (bipartitePinchingProj P1) ρ‖ ^ 2 +
        mu * ‖ρ‖ ^ 2 := by
    have hsm (r : ℝ) (A B : Matrix (dA × dB) (dA × dB) 𝕜) :
        RCLike.re ⟪r • A, B⟫_𝕜 = r * RCLike.re ⟪A, B⟫_𝕜 := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.frobenius_inner_smul_left,
        RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
    rw [frobPinchingGrad_def, inner_add_left, inner_add_left, map_add, map_add, hsm, hsm, hsm,
      hinner P0 hP0, hinner P1 hP1, norm_sq_eq_re_inner (𝕜 := 𝕜) ρ]
  have hnorm := frobenius_norm_sq_ge_inv_card_of_isDensityMatrix hρ
  have hlb : mu / (Fintype.card (dA × dB) : ℝ) ≤
      RCLike.re ⟪frobPinchingGrad lam mu P0 P1 ρ, ρ⟫_𝕜 := by
    rw [hre, div_eq_mul_inv]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * lam)
        (sq_nonneg ‖ρ - pinchingChannel (bipartitePinchingProj P0) ρ‖),
      mul_nonneg (by linarith : 0 ≤ 2 * (1 - lam))
        (sq_nonneg ‖ρ - pinchingChannel (bipartitePinchingProj P1) ρ‖)]
  refine ⟨hlb, fun hz ↦ ?_⟩
  rw [hz, inner_zero_left, map_zero] at hlb
  have hc : (0 : ℝ) < Fintype.card (dA × dB) := Nat.cast_pos.mpr Fintype.card_pos
  linarith [div_pos hmu hc]

/-- **Counterexamples to `eqn11` and Theorem 2's rate `L_f = √(2 L_φ M / μ)` (`lines 1313–1330`)**.
-/
theorem erratum_theorem2_and_eqn11_counterexamples :
    (let g₁ : ℝ → ℝ → ℝ := fun x φ ↦ (x - 1) ^ 2 / 2 + 100 * φ
     (∀ x φ₁ φ₂, ‖deriv (fun t ↦ g₁ t φ₁) x - deriv (fun t ↦ g₁ t φ₂) x‖ ≤ 0 * dist φ₁ φ₂) ∧
       (∀ φ x, g₁ 1 φ ≤ g₁ x φ) ∧
       0 * ‖(1 : ℝ)‖ * dist (1 : ℝ) 0 < |g₁ 1 1 - g₁ 1 0|) ∧
    (let K : Set ℝ := Set.Icc (-1) 1
     let g : ℝ → ℝ → ℝ := fun x φ ↦ x ^ 2 / 2 - 4 * φ * x
     let xStar : ℝ → ℝ := fun φ ↦ if φ = 0 then 0 else 1
     (∀ φ x₁ x₂, g x₁ φ + deriv (fun t ↦ g t φ) x₁ * (x₂ - x₁) +
         (1 / 2) * ‖x₂ - x₁‖ ^ 2 ≤ g x₂ φ) ∧
       (∀ x φ₁ φ₂, ‖deriv (fun t ↦ g t φ₁) x - deriv (fun t ↦ g t φ₂) x‖ ≤ 4 * dist φ₁ φ₂) ∧
       (xStar 0 ∈ K ∧ xStar (1 / 4) ∈ K ∧
         (∀ x ∈ K, g (xStar 0) 0 ≤ g x 0) ∧
         (∀ x ∈ K, g (xStar (1 / 4)) (1 / 4) ≤ g x (1 / 4))) ∧
       Real.sqrt (2 * 4 * 1 / 1) * dist (0 : ℝ) (1 / 4) < |xStar 0 - xStar (1 / 4)|) := by
  refine ⟨⟨fun x φ₁ φ₂ ↦ ?_, fun φ x ↦ by nlinarith [sq_nonneg (x - 1)],
      by norm_num [Real.dist_eq]⟩,
    ⟨fun φ x₁ x₂ ↦ ?_, fun x φ₁ φ₂ ↦ ?_, ?_, ?_⟩⟩
  · have hd (φ : ℝ) : deriv (fun t ↦ (t - 1) ^ 2 / 2 + 100 * φ) x = x - 1 :=
      (((((hasDerivAt_id x).sub_const 1).pow 2).div_const 2).add_const (100 * φ)).deriv.trans
        (by dsimp; ring)
    simp [hd]
  · have hd (φ t : ℝ) : deriv (fun u ↦ u ^ 2 / 2 - 4 * φ * u) t = t - 4 * φ :=
      (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id t).const_mul (4 * φ))).deriv.trans
        (by norm_num)
    rw [hd, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x₁ - x₂)]
  · have hd (φ : ℝ) : deriv (fun t ↦ t ^ 2 / 2 - 4 * φ * t) x = x - 4 * φ :=
      (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id x).const_mul (4 * φ))).deriv.trans
        (by norm_num)
    rw [hd, hd, Real.norm_eq_abs, Real.dist_eq, show (x - 4 * φ₁) - (x - 4 * φ₂) =
      -4 * (φ₁ - φ₂) by ring, abs_mul, abs_neg]; norm_num
  · refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [ite_true]; nlinarith [sq_nonneg x]
    · simp only [show (1 / 4 : ℝ) ≠ 0 by norm_num, ite_false]
      have hx1 : x ≤ 1 := hx.2; nlinarith [sq_nonneg (x - 1)]
  · simp only [ite_true, show (1 / 4 : ℝ) ≠ 0 by norm_num, ite_false, Real.dist_eq]
    rw [show |(0 : ℝ) - 1 / 4| = 1 / 4 by norm_num, show |(0 : ℝ) - 1| = 1 by norm_num]
    have hlt : Real.sqrt 8 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [show 2 * 4 * 1 / 1 = (8 : ℝ) by norm_num]

/-- **Counterexamples to Theorem 3 strict monotonicity and `eqn5.56n` Taylor truncation
(`lines 1567, 1629–1639`)**: `φ_A ↦ nStarFrobFixed ℝ 1 μ φ_A 0 0` is identically `μ / 8`
(not strictly monotone), and `f(x) = x²` on `[1/2, 3/2]` fails the truncated `eqn5.56n` bound. -/
theorem erratum_theorem3_and_eqn5_56n_counterexamples :
    (∀ {mu : ℝ}, 0 ≤ mu → ∀ φA : ℝ, nStarFrobFixed ℝ 1 mu φA 0 0 = mu / 8) ∧
      (let f : ℝ → ℝ := fun x ↦ x ^ 2
       (3 / 2 : ℝ) ∈ Set.Icc (1 - 1 / 2) (1 + 1 / 2) ∧
         |deriv f 1| * |3 / 2 - 1| < |f (3 / 2) - f 1|) := by
  refine ⟨fun {mu} hmu φA ↦ ?_, ⟨by norm_num, ?_⟩⟩
  · let ρm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (4 : ℝ)⁻¹ • 1
    have hmix : ρm.IsDensityMatrix := by simpa [ρm, Fintype.card_prod, Fintype.card_fin] using
      (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin 2 × Fin 2) (𝕜 := ℝ))
    have htr0 : RCLike.re (ρm * twoQubitCHSH ℝ φA 0).trace = 0 := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, RCLike.smul_re, show
        (twoQubitCHSH ℝ φA 0).trace = 0 by simp [Matrix.trace, Matrix.diag_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, twoQubitCHSH_apply], map_zero, mul_zero]
    have hP0 := isBinaryProjMeas_angleProj (𝕜 := ℝ) 0
    have hpinch : pinchingChannel (bipartitePinchingProj (dB := Fin 2)
        ![angleProj ℝ 0, 1 - angleProj ℝ 0]) ρm = ρm := by
      dsimp only [ρm]; rw [pinchingChannel_smul, pinchingChannel_one
        (mul_bipartitePinchingProj hP0.orth) (sum_bipartitePinchingProj hP0.sum_eq_one)]
    have hnormm : ‖ρm‖ ^ 2 = 1 / 4 := by
      rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
      dsimp only [ρm]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul_comm,
        Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
      norm_num
    have hobjm : frobPinchingObj (dB := Fin 2) 1 mu ![angleProj ℝ 0, 1 - angleProj ℝ 0]
        ![angleProj ℝ φA, 1 - angleProj ℝ φA] ρm = mu / 8 := by
      rw [frobPinchingObj_def, hpinch, sub_self, norm_zero, sq, mul_zero, mul_zero, sub_self,
        zero_mul, zero_add, zero_add, hnormm]; ring
    have hle : nStarFrobFixed ℝ 1 mu φA 0 0 ≤ mu / 8 := by
      rw [nStarFrobFixed_def, ← hobjm]
      exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ frobPinchingObj_nonneg (by norm_num) (by norm_num)
        hmu _ _ _⟩ ⟨ρm, ⟨hmix, htr0⟩, rfl⟩
    have hge : mu / 8 ≤ nStarFrobFixed ℝ 1 mu φA 0 0 := by
      rw [nStarFrobFixed_def]; refine le_csInf ⟨_, ⟨ρm, ⟨hmix, htr0⟩, rfl⟩⟩ ?_
      rintro _ ⟨ρ, ⟨hρ, _⟩, rfl⟩
      have hnorm := frobenius_norm_sq_ge_inv_card_of_isDensityMatrix hρ
      rw [Fintype.card_prod, Fintype.card_fin] at hnorm; rw [frobPinchingObj_def]
      nlinarith [sq_nonneg ‖ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2)
        ![angleProj ℝ 0, 1 - angleProj ℝ 0]) ρ‖]
    exact le_antisymm hle hge
  · have hd : deriv (fun x : ℝ ↦ x ^ 2) 1 = 2 := by simp
    rw [hd]; norm_num

/-- **Counterexample to `supp(ρ) ⊆ ran(Q(φ_A) ⊗ I)` assumption in `eqnF.145` (`lines 2321–2419`)**:
any density matrix supported in `ran(Q(φ_A) ⊗ I)` commutes with `Q(φ_A) ⊗ I`, satisfies `Λ₁[ρ] = ρ`,
and cannot violate the local CHSH bound `|Re Tr(ρ CHSH(φ_A, φ_B))| ≤ 2`. -/
theorem erratum_eqnF145_supp_incompatible {𝕜 : Type*} [RCLike 𝕜] (φA φB : ℝ)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hρ : ρ.IsDensityMatrix)
    (hsupp : (angleProj 𝕜 φA ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)) * ρ = ρ) :
    pinchingChannel (bipartitePinchingProj (dB := Fin 2)
        ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]) ρ = ρ ∧
      |RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace| ≤ 2 := by
  let Q1 := angleProj 𝕜 φA ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  have hP := isBinaryProjMeas_angleProj (𝕜 := 𝕜) φA
  have hs := support_subset_proj_eq_zero (P1 := 0)
    (Matrix.IsHermitian.kronecker (hP.isHermitian 0) Matrix.isHermitian_one)
    hρ.isHermitian hsupp
  have hpinch : pinchingChannel (bipartitePinchingProj (dB := Fin 2)
      ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]) ρ = ρ := by
    have h0ρ : Q1 * ρ * Q1 = ρ := by simpa [Q1] using hs.2.1
    have h1 : bipartitePinchingProj (dB := Fin 2) ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] 1 =
        1 - Q1 := by ext ⟨a, b⟩ ⟨a', b'⟩; by_cases ha : a = a' <;> by_cases hb : b = b' <;>
          simp [bipartitePinchingProj_def, Q1, ha, hb]
    rw [pinchingChannel_def, Fin.sum_univ_two, show bipartitePinchingProj (dB := Fin 2)
        ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] 0 = Q1 by simp [bipartitePinchingProj_def, Q1],
      h0ρ, h1, show (1 - Q1) * ρ = 0 by
        rw [Matrix.sub_mul, Matrix.one_mul, hsupp, sub_self], Matrix.zero_mul, add_zero]
  exact ⟨hpinch, by simpa [hpinch] using abs_re_trace_pinched_twoQubitCHSH_le_two hρ φA φB false⟩

/-- **Exact fixed-angle value at `(0, 0)`**: `nStarFrobFixed ℝ λ μ 0 0 S = μ / 8 + (μ / 32) S²`
for all `S ∈ [-2, 2]`, proving that `strongConvexOn_nStarFrobFixed`'s modulus `μ / 16` is tight and
refuting `eqn2484`'s claimed modulus `μ`. -/
theorem erratum_theorem6_exact_modulus_and_jensen {lam mu : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hmu : 0 ≤ mu) :
    (∀ {S : ℝ}, S ∈ Set.Icc (-2) 2 →
      nStarFrobFixed ℝ lam mu 0 0 S = mu / 8 + (mu / 32) * S ^ 2) ∧
    (0 < mu → (1 / 2 : ℝ) * nStarFrobFixed ℝ lam mu 0 0 (-2) +
        (1 / 2 : ℝ) * nStarFrobFixed ℝ lam mu 0 0 2 <
      nStarFrobFixed ℝ lam mu 0 0 0 + (mu / 2) *
        ((1 / 2 : ℝ) * (-2 - 0 : ℝ) ^ 2 + (1 / 2 : ℝ) * (2 - 0 : ℝ) ^ 2)) := by
  have hex : ∀ {S : ℝ}, S ∈ Set.Icc (-2) 2 →
      nStarFrobFixed ℝ lam mu 0 0 S = mu / 8 + (mu / 32) * S ^ 2 := by
    intro S hS
    let d : Fin 2 × Fin 2 → ℝ := fun
      | (0, 0) | (1, 1) => (2 - S) / 8 | (0, 1) | (1, 0) => (2 + S) / 8
    let ρS : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.diagonal d
    have hd_nn : ∀ p, 0 ≤ d p := by
      intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> dsimp [d] <;> linarith [hS.1, hS.2]
    have hρS_dm : ρS.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.posSemidef_diagonal_iff.mpr hd_nn, by
        simp only [ρS, Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two, d]; ring⟩
    have htrS : RCLike.re (ρS * twoQubitCHSH ℝ 0 0).trace = S := by
      simp [ρS, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, twoQubitCHSH_apply, d]; ring
    have hpinchS : pinchingChannel (bipartitePinchingProj (dB := Fin 2)
        ![angleProj ℝ 0, 1 - angleProj ℝ 0]) ρS = ρS := by
      refine pinchingChannel_eq_self_of_commute
        (mul_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := ℝ) 0).orth)
        (sum_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := ℝ) 0).sum_eq_one) fun i ↦ ?_
      ext ⟨a, b⟩ ⟨a', b'⟩; fin_cases i <;> fin_cases a <;> fin_cases a' <;> fin_cases b <;>
        fin_cases b' <;> simp [bipartitePinchingProj_def, ρS, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, angleProj_zero,
          Matrix.of_apply, d]
    have hnormS : ‖ρS‖ ^ 2 = 1 / 4 + S ^ 2 / 16 := by
      rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
      simp [ρS, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, d]; ring
    have hobjS : frobPinchingObj (dB := Fin 2) lam mu ![angleProj ℝ 0, 1 - angleProj ℝ 0]
        ![angleProj ℝ 0, 1 - angleProj ℝ 0] ρS = mu / 8 + (mu / 32) * S ^ 2 := by
      rw [frobPinchingObj_def, hpinchS, sub_self, norm_zero, sq, zero_mul, mul_zero, mul_zero,
        zero_add, zero_add, hnormS]; ring
    have hub : nStarFrobFixed ℝ lam mu 0 0 S ≤ mu / 8 + (mu / 32) * S ^ 2 := by
      rw [nStarFrobFixed_def, ← hobjS]
      exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ frobPinchingObj_nonneg h0 h1 hmu _ _ _⟩
        ⟨ρS, ⟨hρS_dm, htrS⟩, rfl⟩
    have hlb : mu / 8 + (mu / 32) * S ^ 2 ≤ nStarFrobFixed ℝ lam mu 0 0 S := by
      rw [nStarFrobFixed_def]; refine le_csInf ⟨_, ⟨ρS, ⟨hρS_dm, htrS⟩, rfl⟩⟩ ?_
      rintro _ ⟨ρ, ⟨hρ, htr⟩, rfl⟩
      have hdiag : (ρ (0, 0) (0, 0)) ^ 2 + (ρ (0, 1) (0, 1)) ^ 2 + (ρ (1, 0) (1, 0)) ^ 2 +
          (ρ (1, 1) (1, 1)) ^ 2 ≤ ‖ρ‖ ^ 2 := by
        rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
        simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_trivial]
        nlinarith [sq_nonneg (ρ (0,0) (0,1)), sq_nonneg (ρ (0,0) (1,0)), sq_nonneg (ρ (0,0) (1,1)),
          sq_nonneg (ρ (0,1) (0,0)), sq_nonneg (ρ (0,1) (1,0)), sq_nonneg (ρ (0,1) (1,1)),
          sq_nonneg (ρ (1,0) (0,0)), sq_nonneg (ρ (1,0) (0,1)), sq_nonneg (ρ (1,0) (1,1)),
          sq_nonneg (ρ (1,1) (0,0)), sq_nonneg (ρ (1,1) (0,1)), sq_nonneg (ρ (1,1) (1,0))]
      have htr1 : ρ (0, 0) (0, 0) + ρ (0, 1) (0, 1) + ρ (1, 0) (1, 0) + ρ (1, 1) (1, 1) = 1 := by
        simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]
          using hρ.re_trace
      have hch : -2 * ρ (0, 0) (0, 0) + 2 * ρ (0, 1) (0, 1) + 2 * ρ (1, 0) (1, 0) -
          2 * ρ (1, 1) (1, 1) = S := by
        simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, twoQubitCHSH_apply, Real.cos_zero,
          Real.sin_zero] at htr; norm_num at htr; linarith
      have had : ρ (0, 0) (0, 0) + ρ (1, 1) (1, 1) = (2 - S) / 4 := by linarith
      have hbc : ρ (0, 1) (0, 1) + ρ (1, 0) (1, 0) = (2 + S) / 4 := by linarith
      have h1 : ((2 - S) / 4) ^ 2 ≤ 2 * (ρ (0, 0) (0, 0) ^ 2 + ρ (1, 1) (1, 1) ^ 2) := by
        rw [← had]; nlinarith [sq_nonneg (ρ (0, 0) (0, 0) - ρ (1, 1) (1, 1))]
      have h2 : ((2 + S) / 4) ^ 2 ≤ 2 * (ρ (0, 1) (0, 1) ^ 2 + ρ (1, 0) (1, 0) ^ 2) := by
        rw [← hbc]; nlinarith [sq_nonneg (ρ (0, 1) (0, 1) - ρ (1, 0) (1, 0))]
      rw [frobPinchingObj_def]
      nlinarith [sq_nonneg ‖ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2)
        ![angleProj ℝ 0, 1 - angleProj ℝ 0]) ρ‖]
    exact le_antisymm hub hlb
  refine ⟨hex, fun hmu_pos ↦ ?_⟩
  rw [hex ⟨by norm_num, by norm_num⟩, hex ⟨by norm_num, by norm_num⟩,
    hex ⟨by norm_num, by norm_num⟩]
  linarith

end OptimizationAndTheorem6Errata

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/
section NonVacuityWitnesses

/-- **Intended-domain Bell-state non-vacuity**: the Tsirelson state at `(π/2, π/2)` satisfies
all hypotheses of `asymptoticKeyRate_ge_analytic` jointly (`p = 1/2`, zero QBER `Q0 = Q1 = 0`),
yielding a strictly positive asymptotic DIQKD-RKB secret key rate `0 < asymptoticKeyRate`. -/
theorem nonvacuous_bellState_asymptoticKeyRate_pos :
    let PA0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![angleProj ℝ 0, 1 - angleProj ℝ 0]
    let PA1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![angleProj ℝ (Real.pi / 2), 1 - angleProj ℝ (Real.pi / 2)]
    let PB2 := PA0; let PB3 := PA1
    let v : Fin 2 × Fin 2 → ℝ := fun
      | (0, 0) | (1, 1) => Real.sqrt 2 - 1 | (0, 1) => -1 | (1, 0) => 1
    let ψ : Matrix (Fin 2 × Fin 2) Unit ℝ :=
      (Real.sqrt (8 - 4 * Real.sqrt 2))⁻¹ • Matrix.of fun p _ ↦ v p
    (ψ * ψᴴ).IsDensityMatrix ∧
      RCLike.re ((ψ * ψᴴ) * projMeasCHSH PA0 PA1 PB2 PB3).trace = 2 * Real.sqrt 2 ∧
      0 < asymptoticKeyRate (1 / 2) (basisWeight (1 / 2))
        (condEntropyRightGivenLeftBits
          (pureBipartiteState (coherentMeasMat PA0 ψ)).partialTraceLeft)
        (condEntropyRightGivenLeftBits
          (pureBipartiteState (coherentMeasMat PA1 ψ)).partialTraceLeft)
        0 0 := by
  intro PA0 PA1 PB2 PB3 v ψ
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 < 8 - 4 * Real.sqrt 2 := by
    linarith [show Real.sqrt 2 < 2 by rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  have hcsq : Real.sqrt (8 - 4 * Real.sqrt 2) ^ 2 = 8 - 4 * Real.sqrt 2 := Real.sq_sqrt hc_pos.le
  let U : Matrix (Fin 2 × Fin 2) Unit ℝ := Matrix.of fun p _ ↦ v p
  have hψmul : ψ * ψᴴ = (8 - 4 * Real.sqrt 2)⁻¹ • (U * Uᴴ) := by
    dsimp only [ψ, U]; rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← mul_inv, ← sq, hcsq]
  have hUtr : (U * Uᴴ).trace = 8 - 4 * Real.sqrt 2 := by
    simp only [U, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_unique, Fintype.sum_prod_type, Fin.sum_univ_two, star_trivial,
      v]; ring_nf; rw [hsq2]; ring
  have hψdm : (ψ * ψᴴ).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨by simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same ψ,
      by rw [hψmul, Matrix.trace_smul, hUtr, smul_eq_mul, inv_mul_cancel₀ hc_pos.ne']⟩
  have hCHSH : projMeasCHSH PA0 PA1 PB2 PB3 = twoQubitCHSH ℝ (Real.pi / 2) (Real.pi / 2) := by
    dsimp only [PA0, PA1, PB2, PB3]; rw [twoQubitCHSH_def, angleObs_def, angleObs_def]; rfl
  have hS : RCLike.re ((ψ * ψᴴ) * projMeasCHSH PA0 PA1 PB2 PB3).trace = 2 * Real.sqrt 2 := by
    rw [hCHSH]
    have hvv : (U * Uᴴ * twoQubitCHSH ℝ (Real.pi / 2) (Real.pi / 2)).trace =
        (8 - 4 * Real.sqrt 2) * (2 * Real.sqrt 2) := by
      simp only [U, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Fintype.sum_unique, Fintype.sum_prod_type, Fin.sum_univ_two,
        twoQubitCHSH_apply, Real.cos_pi_div_two, Real.sin_pi_div_two, star_trivial, v]
      ring_nf; rw [hsq2]; norm_num; ring
    rw [hψmul, Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re, RCLike.re_to_real, hvv]
    field_simp [hc_pos.ne']
  have hkey := asymptoticKeyRate_ge_analytic (1 / 2) 0 0 (isBinaryProjMeas_angleProj 0)
    (isBinaryProjMeas_angleProj (Real.pi / 2)) (isBinaryProjMeas_angleProj 0)
    (isBinaryProjMeas_angleProj (Real.pi / 2)) hψdm
  rw [hS] at hkey
  have hbin : binEntropyBits 0 = 0 := by rw [binEntropyBits_def]; simp [Real.binEntropy_zero]
  have han : 0 < analyticPinchingLowerBound (2 * Real.sqrt 2) :=
    analyticPinchingLowerBound_pos_of_two_lt (by linarith [one_lt_sqrt_two])
  simp only [hbin, mul_zero, sub_zero] at hkey
  exact ⟨hψdm, hS, lt_of_lt_of_le (mul_pos (siftingMatchProb_pos (1 / 2)) han) hkey⟩

/-- **Intended-domain Theorem 2 & Lemma 8 slice instantiation**: `K = {ρ | D(ρ) ∧ Tr(ρ CHSH)=2}`
is nonempty, compact, and convex, with unique `(4)`-Lipschitz minimizer at `μ = 1/2, λ = 1/2`. -/
theorem nonvacuous_theorem2_frobPinching_slice :
    let K : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :=
      { ρ | ρ.IsDensityMatrix ∧
        RCLike.re (ρ * twoQubitCHSH ℝ (Real.pi / 2) (Real.pi / 2)).trace = 2 }
    K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
      (∀ φA : ℝ, ∃! ρStar : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
        ρStar ∈ K ∧ ∀ ρ ∈ K, frobPinchingObj (1 / 2) (1 / 2)
          ![angleProj ℝ 0, 1 - angleProj ℝ 0] ![angleProj ℝ φA, 1 - angleProj ℝ φA] ρStar ≤
          frobPinchingObj (1 / 2) (1 / 2)
            ![angleProj ℝ 0, 1 - angleProj ℝ 0] ![angleProj ℝ φA, 1 - angleProj ℝ φA] ρ) := by
  intro K; obtain ⟨ρ₀, hρ₀, hS₀⟩ := exists_isDensityMatrix_twoQubitCHSH_eq (𝕜 := ℝ) (S := 2)
    ⟨by linarith [Real.sqrt_nonneg 2], by linarith [one_lt_sqrt_two]⟩
  have hKne : K.Nonempty := ⟨ρ₀, hρ₀, hS₀⟩
  exact ⟨hKne, lemma6_isCompact_chshSlice _ 2, lemma6_convex_chshSlice _ 2,
    fun _ ↦ lemma8_existsUnique_minimizer hKne (lemma6_isCompact_chshSlice _ 2)
      (lemma6_convex_chshSlice _ 2) (by norm_num) (by norm_num) (by norm_num) _ _⟩

end NonVacuityWitnesses
end Papers.arxiv_2508_12938
end
