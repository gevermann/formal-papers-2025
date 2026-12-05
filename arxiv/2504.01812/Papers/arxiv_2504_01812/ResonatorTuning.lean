module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matěj Kuře, Adam Peichl, Jaroslav Bušek,
   Nejat Olgac, Tomáš Vyhlídal, "Non-collocated vibration absorption using delayed resonator for
   spectral and spacial tuning -- analysis and experimental validation", arXiv:2504.01812 (v1),
   https://arxiv.org/abs/2504.01812. Original paper copyright (c) 2024 by the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01812.BlockDecomposition
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Weinstein-Aronszajn Resonator Tuning and Spectral Stability Criteria

Formalizes the Weinstein-Aronszajn determinant reduction (`eq:char_matrix-resonating`–
`eq:weinstein-aroszajn`), the complex tuning condition (`eq:control_design:g_tau_jomega`), the two
infinite gain-delay solution families (`eq:control_design:g_1_tau_1`–`eq:control_design:g_2_tau_2`),
conjugate pole symmetry at `±iω`, the spectral abscissa stability criteria (`eq:alphaOS`–
`eq:alphaRSstab`), and the complete vibration suppression theorem of `arXiv:2504.01812v1`.

## Main declarations

- `MassSpringDamperChain.resonantCompliance`, `MassSpringDamperChain.det_resonantCharMatrix_eq`,
  `MassSpringDamperChain.det_resonantCharMatrix_eq_zero_iff`: Weinstein-Aronszajn rank-one
  determinant identity `det(A_R(s; g, τ)) = det(D_R(s)) * (1 - g e^{-sτ} e_aᵀ D_R(s)⁻¹ b_u)`.
- `MassSpringDamperChain.tuningValue`, `MassSpringDamperChain.positiveGainBranch`,
  `MassSpringDamperChain.negativeGainBranch`,
  `MassSpringDamperChain.det_resonantCharMatrix_imag_eq_zero_iff`: exact tuning value
  `p(iω) = (e_aᵀ D_R(iω)⁻¹ b_u)⁻¹` and complete `iff` characterization of all real `(g, τ)`
  assigning a resonant pole at `iω` (and hence by conjugation at `±iω`).
- `MassSpringDamperChain.overallRootSet`, `MassSpringDamperChain.resonantRootSet`,
  `MassSpringDamperChain.overallSpectralAbscissa`,
  `MassSpringDamperChain.resonantSpectralAbscissa`, `MassSpringDamperChain.IsOverallStable`,
  `MassSpringDamperChain.IsResonantMarginallyStable`: spectral abscissas `α_OS(g, τ)` and
  `α_RS(g, τ)` and stability conditions `α_OS < 0`, `α_RS = 0`.
- `MassSpringDamperChain.complete_vibration_suppression`: end-to-end theorem proving that
  selecting `(g, τ)` on either tuning branch with `IsOverallStable g τ` assigns conjugate resonant
  poles at `±iω`, forces `P(iω; g, τ) = 0`, solves the closed-loop delayed ODE, and annihilates
  the steady-state vibration `x_{n+1}(t) = 0` at the target mass for all `t : ℝ`.

## Source correspondence

Corresponds to `modal_main_Automatica.tex`:
- Section 3, Eqs. `\eqref{eq:char_matrix-resonating}`–
  `\eqref{eq:control_design:g_2_tau_2}`: `resonantCompliance`, `det_resonantCharMatrix_eq`,
  `tuningValue`, `positiveGainBranch`, `negativeGainBranch`,
  `det_resonantCharMatrix_imag_eq_zero_iff`, `det_resonantCharMatrix_neg_imag_eq_zero`.
- Section 3, Eqs. `\eqref{eq:alphaOS}`–`\eqref{eq:alphaRSstab}`: `overallRootSet`,
  `resonantRootSet`, `overallSpectralAbscissa`, `resonantSpectralAbscissa`, `IsOverallStable`,
  `IsResonantMarginallyStable`, `complete_vibration_suppression`.

## Formalization Notes

In `arXiv:2504.01812v1`, the unnumbered equation following `\eqref{eq:control_design:g_tau_jomega}`
misprints `p(jω)` without the outer scalar reciprocal and with `b_f` in place of `b_u`; here
`tuningValue` is defined accurately as `(e_aᵀ D_R(iω)⁻¹ b_u)⁻¹` directly from
`\eqref{eq:weinstein-aroszajn}`.
-/

@[expose] public section

namespace Papers.arxiv_2504_01812

open Complex Matrix
open scoped BigOperators

/-! ### 1. Weinstein-Aronszajn Determinant Reduction -/

/-- Open-loop scalar compliance `c_R(s) = e_aᵀ (M_R s² + C_R s + K_R)⁻¹ b_u` of the resonant
substructure from actuator input `b_u` to absorber displacement `e_a`. -/
noncomputable def MassSpringDamperChain.resonantCompliance {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) : ℂ :=
  dotProduct (Complex.ofReal ∘ resonantAbsorberVec n)
    ((ch.openLoopResonant n s)⁻¹ *ᵥ (Complex.ofReal ∘ ch.resonantControlVec n))

theorem MassSpringDamperChain.resonantCompliance_def {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) :
    ch.resonantCompliance n s =
      dotProduct (Complex.ofReal ∘ resonantAbsorberVec n)
        ((ch.openLoopResonant n s)⁻¹ *ᵥ (Complex.ofReal ∘ ch.resonantControlVec n)) := rfl

/-- Weinstein-Aronszajn determinant reduction (`\eqref{eq:char_matrix-resonating}`–
`\eqref{eq:weinstein-aroszajn}`): whenever `D_R(s) = M_R s² + C_R s + K_R` is invertible,
`det(A_R(s; g, τ)) = det(D_R(s)) * (1 - g e^{-sτ} c_R(s))`. -/
theorem MassSpringDamperChain.det_resonantCharMatrix_eq {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ)
    (hD : (ch.openLoopResonant n s).det ≠ 0) :
    (ch.resonantCharMatrix n s g τ).det =
      (ch.openLoopResonant n s).det *
        (1 - (g : ℂ) * Complex.exp (-s * (τ : ℂ)) * ch.resonantCompliance n s) := by
  let c : ℂ := -((g : ℂ) * Complex.exp (-s * (τ : ℂ)))
  let bu : Fin (n.val + 1) → ℂ := Complex.ofReal ∘ ch.resonantControlVec n
  let ea : Fin (n.val + 1) → ℂ := Complex.ofReal ∘ resonantAbsorberVec n
  have hmat : ch.resonantCharMatrix n s g τ =
      ch.openLoopResonant n s + replicateCol Unit (c • bu) * replicateRow Unit ea := by
    ext i j
    simp [c, bu, ea, resonantCharMatrix_apply, Matrix.mul_apply, replicateCol_apply,
      replicateRow_apply, sub_eq_add_neg, mul_comm, mul_left_comm]
  rw [hmat, Matrix.det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hD) (c • bu) ea]
  congr 1
  rw [Matrix.det_unique]
  have h1 : ((1 + replicateRow Unit ea * (ch.openLoopResonant n s)⁻¹ *
      replicateCol Unit (c • bu)) : Matrix Unit Unit ℂ) default default =
      1 + dotProduct ea ((ch.openLoopResonant n s)⁻¹ *ᵥ (c • bu)) := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
      replicateCol_apply]
    congr 1
    exact (Matrix.dotProduct_mulVec ea (ch.openLoopResonant n s)⁻¹ (c • bu)).symm
  rw [h1, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  change 1 + c * ch.resonantCompliance n s = _
  dsimp only [c]
  ring

/-- Necessary and sufficient condition (`\eqref{eq:weinstein-aroszajn}`) for a root of
`det(A_R(s; g, τ)) = 0` on the invertible locus `det(D_R(s)) ≠ 0`. -/
theorem MassSpringDamperChain.det_resonantCharMatrix_eq_zero_iff {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ)
    (hD : (ch.openLoopResonant n s).det ≠ 0) :
    (ch.resonantCharMatrix n s g τ).det = 0 ↔
      (g : ℂ) * Complex.exp (-s * (τ : ℂ)) * ch.resonantCompliance n s = 1 := by
  rw [ch.det_resonantCharMatrix_eq n s g τ hD, mul_eq_zero, sub_eq_zero]
  simp [hD, eq_comm]

/-! ### 2. Complex Tuning Value and Infinite Gain-Delay Solution Branches -/

/-- Exact complex tuning target `p(iω) = (e_aᵀ (M_R (iω)² + C_R (iω) + K_R)⁻¹ b_u)⁻¹`
(`\eqref{eq:control_design:g_tau_jomega}`). -/
noncomputable def MassSpringDamperChain.tuningValue {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (ω : ℝ) : ℂ :=
  (ch.resonantCompliance n (I * ω))⁻¹

theorem MassSpringDamperChain.tuningValue_def {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (ω : ℝ) :
    ch.tuningValue n ω = (ch.resonantCompliance n (I * ω))⁻¹ := rfl

/-- Positive-gain tuning branch (`\eqref{eq:control_design:g_1_tau_1}`):
`g = |p(iω)|`, `τ = (-arg(p(iω)) + 2kπ) / ω` for `k : ℤ`. -/
noncomputable def MassSpringDamperChain.positiveGainBranch {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (ω : ℝ) (k : ℤ) : ℝ × ℝ :=
  (‖ch.tuningValue n ω‖, (-(ch.tuningValue n ω).arg + 2 * k * Real.pi) / ω)

theorem MassSpringDamperChain.positiveGainBranch_def {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (ω : ℝ) (k : ℤ) :
    ch.positiveGainBranch n ω k =
      (‖ch.tuningValue n ω‖, (-(ch.tuningValue n ω).arg + 2 * k * Real.pi) / ω) := rfl

/-- Negative-gain tuning branch (`\eqref{eq:control_design:g_2_tau_2}`):
`g = -|p(iω)|`, `τ = (π - arg(p(iω)) + 2kπ) / ω` for `k : ℤ`. -/
noncomputable def MassSpringDamperChain.negativeGainBranch {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (ω : ℝ) (k : ℤ) : ℝ × ℝ :=
  (-‖ch.tuningValue n ω‖, (Real.pi - (ch.tuningValue n ω).arg + 2 * k * Real.pi) / ω)

theorem MassSpringDamperChain.negativeGainBranch_def {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (ω : ℝ) (k : ℤ) :
    ch.negativeGainBranch n ω k =
      (-‖ch.tuningValue n ω‖, (Real.pi - (ch.tuningValue n ω).arg + 2 * k * Real.pi) / ω) := rfl

/-- Every parameter pair `(g, τ)` on the positive-gain branch satisfies
`g e^{-iωτ} = p(iω)` (`\eqref{eq:control_design:g_tau_jomega}`). -/
theorem MassSpringDamperChain.positiveGainBranch_tuning_eq {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) {ω : ℝ} (hω : ω ≠ 0) (k : ℤ) :
    let gt := ch.positiveGainBranch n ω k
    (gt.1 : ℂ) * Complex.exp (-(I * ω) * (gt.2 : ℂ)) = ch.tuningValue n ω := by
  dsimp only [positiveGainBranch]
  set p := ch.tuningValue n ω
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have harg : -(I * (ω : ℂ)) * (((-p.arg + 2 * (k : ℝ) * Real.pi) / ω : ℝ) : ℂ) =
      (p.arg : ℂ) * I + (-k : ℤ) * (2 * Real.pi * I) := by
    rw [Int.cast_neg]
    push_cast
    calc -(I * (ω : ℂ)) * ((-p.arg + 2 * (k : ℝ) * Real.pi) / (ω : ℂ))
        = -I * ((-p.arg + 2 * (k : ℝ) * Real.pi) * ((ω : ℂ) / (ω : ℂ))) := by ring
      _ = -I * (-p.arg + 2 * (k : ℝ) * Real.pi) := by rw [div_self hωc, mul_one]
      _ = (p.arg : ℂ) * I + -(k : ℂ) * (2 * Real.pi * I) := by
          simp only [Complex.ofReal_intCast]
          ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact Complex.norm_mul_exp_arg_mul_I p

/-- Every parameter pair `(g, τ)` on the negative-gain branch satisfies
`g e^{-iωτ} = p(iω)` (`\eqref{eq:control_design:g_tau_jomega}`). -/
theorem MassSpringDamperChain.negativeGainBranch_tuning_eq {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) {ω : ℝ} (hω : ω ≠ 0) (k : ℤ) :
    let gt := ch.negativeGainBranch n ω k
    (gt.1 : ℂ) * Complex.exp (-(I * ω) * (gt.2 : ℂ)) = ch.tuningValue n ω := by
  dsimp only [negativeGainBranch]
  set p := ch.tuningValue n ω
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have harg : -(I * (ω : ℂ)) * (((Real.pi - p.arg + 2 * (k : ℝ) * Real.pi) / ω : ℝ) : ℂ) =
      ((p.arg : ℂ) * I - Real.pi * I) + (-k : ℤ) * (2 * Real.pi * I) := by
    rw [Int.cast_neg]
    push_cast
    calc -(I * (ω : ℂ)) * ((Real.pi - p.arg + 2 * (k : ℝ) * Real.pi) / (ω : ℂ))
        = -I * ((Real.pi - p.arg + 2 * (k : ℝ) * Real.pi) * ((ω : ℂ) / (ω : ℂ))) := by ring
      _ = -I * (Real.pi - p.arg + 2 * (k : ℝ) * Real.pi) := by rw [div_self hωc, mul_one]
      _ = ((p.arg : ℂ) * I - Real.pi * I) + -(k : ℂ) * (2 * Real.pi * I) := by
          simp only [Complex.ofReal_intCast]
          ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_sub,
    Complex.exp_pi_mul_I]
  push_cast
  calc -(‖p‖ : ℂ) * (Complex.exp ((p.arg : ℂ) * I) / -1)
      = (‖p‖ : ℂ) * Complex.exp ((p.arg : ℂ) * I) := by ring
    _ = p := Complex.norm_mul_exp_arg_mul_I p

/-- Every pair on `positiveGainBranch` places a resonant pole at `s = iω`. -/
theorem MassSpringDamperChain.positiveGainBranch_det_eq_zero {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) {ω : ℝ} (hω : ω ≠ 0)
    (hD : (ch.openLoopResonant n (I * ω)).det ≠ 0)
    (hc : ch.resonantCompliance n (I * ω) ≠ 0) (k : ℤ) :
    let gt := ch.positiveGainBranch n ω k
    (ch.resonantCharMatrix n (I * ω) gt.1 gt.2).det = 0 := by
  dsimp only
  rw [ch.det_resonantCharMatrix_eq_zero_iff n (I * ω) _ _ hD,
    ch.positiveGainBranch_tuning_eq n hω k, tuningValue_def, inv_mul_cancel₀ hc]

/-- Every pair on `negativeGainBranch` places a resonant pole at `s = iω`. -/
theorem MassSpringDamperChain.negativeGainBranch_det_eq_zero {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) {ω : ℝ} (hω : ω ≠ 0)
    (hD : (ch.openLoopResonant n (I * ω)).det ≠ 0)
    (hc : ch.resonantCompliance n (I * ω) ≠ 0) (k : ℤ) :
    let gt := ch.negativeGainBranch n ω k
    (ch.resonantCharMatrix n (I * ω) gt.1 gt.2).det = 0 := by
  dsimp only
  rw [ch.det_resonantCharMatrix_eq_zero_iff n (I * ω) _ _ hD,
    ch.negativeGainBranch_tuning_eq n hω k, tuningValue_def, inv_mul_cancel₀ hc]

/-- Complete `iff` characterization of all real gain-delay pairs `(g, τ)` placing a resonant
substructure pole at `s = iω`: they are precisely the two infinite families
`positiveGainBranch n ω k` (`\eqref{eq:control_design:g_1_tau_1}`) and
`negativeGainBranch n ω k` (`\eqref{eq:control_design:g_2_tau_2}`). -/
theorem MassSpringDamperChain.det_resonantCharMatrix_imag_eq_zero_iff {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) {ω : ℝ} (hω : ω ≠ 0)
    (hD : (ch.openLoopResonant n (I * ω)).det ≠ 0)
    (hc : ch.resonantCompliance n (I * ω) ≠ 0) (g τ : ℝ) :
    (ch.resonantCharMatrix n (I * ω) g τ).det = 0 ↔
      ∃ k : ℤ, (g, τ) = ch.positiveGainBranch n ω k ∨
        (g, τ) = ch.negativeGainBranch n ω k := by
  constructor
  · intro hdet
    rw [ch.det_resonantCharMatrix_eq_zero_iff n (I * ω) g τ hD] at hdet
    set p := ch.tuningValue n ω
    have hp_ne : p ≠ 0 := inv_ne_zero hc
    have hgp : (g : ℂ) * Complex.exp (-(I * ω) * (τ : ℂ)) = p := by
      have hmul := congrArg (· * p) hdet
      simpa [p, tuningValue_def, mul_assoc, mul_inv_cancel₀ hc] using hmul
    have hexp_re : (-(I * (ω : ℂ)) * (τ : ℂ)).re = 0 := by simp
    have hnorm : |g| = ‖p‖ := by
      have hn := congrArg norm hgp
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hexp_re,
        Real.exp_zero, mul_one] at hn
      exact hn
    have hcases : g = ‖p‖ ∨ g = -‖p‖ := by
      rcases le_total 0 g with hg0 | hg0
      · rw [abs_of_nonneg hg0] at hnorm; exact Or.inl hnorm
      · rw [abs_of_nonpos hg0] at hnorm; exact Or.inr (neg_eq_iff_eq_neg.mp hnorm)
    rcases hcases with hg_pos | hg_neg
    · have hnorm_ne : (‖p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp_ne)
      have hexp_eq : Complex.exp (-(I * (ω : ℂ)) * (τ : ℂ)) = Complex.exp ((p.arg : ℂ) * I) := by
        apply mul_left_cancel₀ hnorm_ne
        calc (‖p‖ : ℂ) * Complex.exp (-(I * (ω : ℂ)) * (τ : ℂ))
            = (g : ℂ) * Complex.exp (-(I * (ω : ℂ)) * (τ : ℂ)) := by rw [hg_pos]
          _ = p := hgp
          _ = (‖p‖ : ℂ) * Complex.exp ((p.arg : ℂ) * I) :=
              (Complex.norm_mul_exp_arg_mul_I p).symm
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
      rcases hexp_eq with ⟨m, hm⟩
      refine ⟨-m, Or.inl ?_⟩
      ext
      · exact hg_pos
      · have him := congrArg Complex.im hm
        simp only [mul_im, neg_im, I_im, ofReal_re, ofReal_im, mul_zero, add_zero, zero_mul,
          I_re, neg_re, mul_one, add_im, intCast_re, intCast_im, re_ofNat, im_ofNat,
          mul_re] at him
        dsimp only [positiveGainBranch]
        rw [eq_div_iff hω]
        push_cast
        linarith
    · have hnorm_ne : (-‖p‖ : ℂ) ≠ 0 :=
        neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp_ne))
      have hexp_eq : Complex.exp (-(I * (ω : ℂ)) * (τ : ℂ)) =
          Complex.exp (((p.arg - Real.pi : ℝ) : ℂ) * I) := by
        apply mul_left_cancel₀ hnorm_ne
        have hp_neg : (-‖p‖ : ℂ) * Complex.exp (((p.arg - Real.pi : ℝ) : ℂ) * I) = p := by
          push_cast
          rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
          calc (-‖p‖ : ℂ) * (Complex.exp ((p.arg : ℂ) * I) / -1)
              = (‖p‖ : ℂ) * Complex.exp ((p.arg : ℂ) * I) := by ring
            _ = p := Complex.norm_mul_exp_arg_mul_I p
        calc (-‖p‖ : ℂ) * Complex.exp (-(I * (ω : ℂ)) * (τ : ℂ))
            = (g : ℂ) * Complex.exp (-(I * (ω : ℂ)) * (τ : ℂ)) := by
                have hgc : (g : ℂ) = -‖p‖ := by rw [hg_neg]; push_cast; rfl
                rw [hgc]
          _ = p := hgp
          _ = (-‖p‖ : ℂ) * Complex.exp (((p.arg - Real.pi : ℝ) : ℂ) * I) := hp_neg.symm
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
      rcases hexp_eq with ⟨m, hm⟩
      refine ⟨-m, Or.inr ?_⟩
      ext
      · exact hg_neg
      · have him := congrArg Complex.im hm
        simp only [mul_im, neg_im, I_im, ofReal_re, ofReal_im, mul_zero, add_zero, zero_mul,
          I_re, neg_re, mul_one, add_im, intCast_re, intCast_im, re_ofNat, im_ofNat,
          mul_re] at him
        dsimp only [negativeGainBranch]
        rw [eq_div_iff hω]
        push_cast
        linarith
  · rintro ⟨k, hpos | hneg⟩
    · rcases Prod.mk.inj hpos with ⟨rfl, rfl⟩
      exact ch.positiveGainBranch_det_eq_zero n hω hD hc k
    · rcases Prod.mk.inj hneg with ⟨rfl, rfl⟩
      exact ch.negativeGainBranch_det_eq_zero n hω hD hc k

/-! ### 3. Conjugate Pole Symmetry (`±iω`) -/

/-- Conjugate symmetry of `det(A_R(s; g, τ))`: because `M_R, C_R, K_R, b_u, e_a, g, τ` are real,
`det(A_R(conj s; g, τ)) = conj(det(A_R(s; g, τ)))`. -/
theorem MassSpringDamperChain.det_resonantCharMatrix_conj {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ) :
    (ch.resonantCharMatrix n (star s) g τ).det =
      star (ch.resonantCharMatrix n s g τ).det := by
  have hmat : ch.resonantCharMatrix n (star s) g τ =
      (ch.resonantCharMatrix n s g τ).map (starRingEnd ℂ) := by
    ext i j
    simp [resonantCharMatrix_apply, openLoopResonant_apply, ← Complex.exp_conj]
  rw [hmat]
  exact (RingHom.map_det (starRingEnd ℂ) (ch.resonantCharMatrix n s g τ)).symm

/-- Assigning a resonant pole at `+iω` automatically assigns the complex-conjugate pole at
`-iω` (`\eqref{eq:control_design:g_tau_jomega}`). -/
theorem MassSpringDamperChain.det_resonantCharMatrix_neg_imag_eq_zero {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (ω g τ : ℝ)
    (hdet : (ch.resonantCharMatrix n (I * ω) g τ).det = 0) :
    (ch.resonantCharMatrix n (-I * ω) g τ).det = 0 := by
  have hstar : star (I * (ω : ℂ)) = -I * (ω : ℂ) := by
    simp [mul_comm]
  rw [← hstar, ch.det_resonantCharMatrix_conj, hdet, star_zero]

/-- Conjugate symmetry of the overall characteristic determinant `det(R(s; g, τ))`. -/
theorem MassSpringDamperChain.det_charMatrix_conj {d : ℕ}
    (ch : MassSpringDamperChain d) (s : ℂ) (g τ : ℝ) :
    (ch.charMatrix (star s) g τ).det = star (ch.charMatrix s g τ).det := by
  have hmat : ch.charMatrix (star s) g τ =
      (ch.charMatrix s g τ).map (starRingEnd ℂ) := by
    ext r c
    simp [charMatrix_apply, ← Complex.exp_conj]
  rw [hmat]
  exact (RingHom.map_det (starRingEnd ℂ) (ch.charMatrix s g τ)).symm

/-! ### 4. Spectral Abscissas and Complete Vibration Suppression Theorem -/

/-- Characteristic root set `{s ∈ ℂ | det(R(s; g, τ)) = 0}` of the overall closed-loop system. -/
def MassSpringDamperChain.overallRootSet {d : ℕ}
    (ch : MassSpringDamperChain d) (g τ : ℝ) : Set ℂ :=
  {s : ℂ | (ch.charMatrix s g τ).det = 0}

/-- Characteristic root set `{s ∈ ℂ | det(A_R(s; g, τ)) = 0}` of the resonant substructure. -/
def MassSpringDamperChain.resonantRootSet {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (g τ : ℝ) : Set ℂ :=
  {s : ℂ | (ch.resonantCharMatrix n s g τ).det = 0}

/-- Spectral abscissa `α_OS(g, τ) = sup {Re(s) | det(R(s; g, τ)) = 0}` (`\eqref{eq:alphaOS}`)
of the overall closed-loop system. -/
noncomputable def MassSpringDamperChain.overallSpectralAbscissa {d : ℕ}
    (ch : MassSpringDamperChain d) (g τ : ℝ) : ℝ :=
  sSup (Complex.re '' ch.overallRootSet g τ)

/-- Spectral abscissa `α_RS(g, τ) = sup {Re(s) | det(A_R(s; g, τ)) = 0}` (`\eqref{eq:alphaRS}`)
of the resonant substructure. -/
noncomputable def MassSpringDamperChain.resonantSpectralAbscissa {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (g τ : ℝ) : ℝ :=
  sSup (Complex.re '' ch.resonantRootSet n g τ)

/-- Asymptotic stability predicate `\eqref{eq:alphaOSstab}` for the overall closed-loop system:
the root real-part set is nonempty, bounded above, and satisfies `α_OS(g, τ) < 0`. -/
def MassSpringDamperChain.IsOverallStable {d : ℕ}
    (ch : MassSpringDamperChain d) (g τ : ℝ) : Prop :=
  (Complex.re '' ch.overallRootSet g τ).Nonempty ∧
    BddAbove (Complex.re '' ch.overallRootSet g τ) ∧
    ch.overallSpectralAbscissa g τ < 0

/-- Marginal stability predicate `\eqref{eq:alphaRSstab}` for the resonant substructure:
the resonant root real-part set is nonempty, bounded above, and satisfies `α_RS(g, τ) = 0`. -/
def MassSpringDamperChain.IsResonantMarginallyStable {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (g τ : ℝ) : Prop :=
  (Complex.re '' ch.resonantRootSet n g τ).Nonempty ∧
    BddAbove (Complex.re '' ch.resonantRootSet n g τ) ∧
    ch.resonantSpectralAbscissa n g τ = 0

/-- Overall spectral stability `α_OS(g, τ) < 0` guarantees that no characteristic root lies on
the imaginary axis, so `det(R(iω; g, τ)) ≠ 0` for all `ω : ℝ`. -/
theorem MassSpringDamperChain.IsOverallStable.det_charMatrix_imag_ne_zero {d : ℕ}
    {ch : MassSpringDamperChain d} {g τ : ℝ} (hstab : ch.IsOverallStable g τ) (ω : ℝ) :
    (ch.charMatrix (I * ω) g τ).det ≠ 0 := by
  intro hzero
  have hmem : (I * (ω : ℂ)).re ∈ Complex.re '' ch.overallRootSet g τ :=
    ⟨I * ω, hzero, rfl⟩
  have hle : (I * (ω : ℂ)).re ≤ ch.overallSpectralAbscissa g τ :=
    le_csSup hstab.2.1 hmem
  have hre : (I * (ω : ℂ)).re = 0 := by simp
  linarith [hstab.2.2]

/-- If the resonant substructure has a pole at `iω` and `α_RS(g, τ) ≤ 0` (with bounded-above
root real parts), then it is marginally stable (`α_RS(g, τ) = 0`). -/
theorem MassSpringDamperChain.isResonantMarginallyStable_of_det_imag_eq_zero {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) {ω g τ : ℝ}
    (hbdd : BddAbove (Complex.re '' ch.resonantRootSet n g τ))
    (hdet : (ch.resonantCharMatrix n (I * ω) g τ).det = 0)
    (hle : ch.resonantSpectralAbscissa n g τ ≤ 0) :
    ch.IsResonantMarginallyStable n g τ := by
  have hmem : (I * (ω : ℂ)).re ∈ Complex.re '' ch.resonantRootSet n g τ :=
    ⟨I * ω, hdet, rfl⟩
  have hge : 0 ≤ ch.resonantSpectralAbscissa n g τ := by
    have h1 := le_csSup hbdd hmem
    have hre : (I * (ω : ℂ)).re = 0 := by simp
    dsimp only [resonantSpectralAbscissa] at *
    linarith
  exact ⟨⟨_, hmem⟩, hbdd, le_antisymm hle hge⟩

/-- End-to-end non-collocated vibration absorption theorem: for any `d`-mass chain with absorber
index `absorberPos ≤ n`, any excitation frequency `ω ≠ 0` and amplitude `F`, and any parameter pair
`(g, τ)` on either the positive-gain branch (`\eqref{eq:control_design:g_1_tau_1}`) or the
negative-gain branch (`\eqref{eq:control_design:g_2_tau_2}`) for which the overall closed-loop
system is stable (`IsOverallStable g τ`):
1. `±iω` are conjugate roots of `det(A_R(s; g, τ)) = 0`;
2. `iω` is a zero of the disturbance-to-target transfer function `P(iω; g, τ) = 0`;
3. `x(t) = Re(X e^{iωt})` solves the closed-loop delayed differential equation for all `t : ℝ`;
4. the target mass displacement `x_{n+1}(t) = 0` vanishes identically for all `t : ℝ`. -/
theorem MassSpringDamperChain.complete_vibration_suppression {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) {n : Fin d} (hp : ch.absorberPos ≤ n)
    {ω F : ℝ} (hω : ω ≠ 0)
    (hD : (ch.openLoopResonant n (I * ω)).det ≠ 0)
    (hc : ch.resonantCompliance n (I * ω) ≠ 0)
    {g τ : ℝ} {k : ℤ}
    (hbranch : (g, τ) = ch.positiveGainBranch n ω k ∨ (g, τ) = ch.negativeGainBranch n ω k)
    (hstab : ch.IsOverallStable g τ) :
    ((ch.resonantCharMatrix n (I * ω) g τ).det = 0 ∧
      (ch.resonantCharMatrix n (-I * ω) g τ).det = 0) ∧
    ch.targetTransferFun n (I * ω) g τ = 0 ∧
    (∀ t : ℝ,
      let x : ℝ → Fin (d + 1) → ℝ := fun r ↦ ch.harmonicDisplacement ω F g τ r
      let v : ℝ → Fin (d + 1) → ℝ :=
        fun r i ↦ ((I * ω) * ch.harmonicAmplitude ω F g τ i * Complex.exp (I * ω * r)).re
      let a : ℝ → Fin (d + 1) → ℝ :=
        fun r i ↦ ((I * ω) ^ 2 * ch.harmonicAmplitude ω F g τ i * Complex.exp (I * ω * r)).re
      (∀ i, HasDerivAt (fun r : ℝ ↦ x r i) (v t i) t ∧
          HasDerivAt (fun r : ℝ ↦ v r i) (a t i) t) ∧
        ch.massMatrix *ᵥ a t + ch.dampingMatrix *ᵥ v t + ch.stiffnessMatrix *ᵥ x t =
          (F * Real.cos (ω * t)) • excitationVec d + (g * x (t - τ) 0) • ch.controlVec) ∧
    (∀ t : ℝ, ch.harmonicDisplacement ω F g τ t n.succ = 0) := by
  have hdetAR : (ch.resonantCharMatrix n (I * ω) g τ).det = 0 :=
    (ch.det_resonantCharMatrix_imag_eq_zero_iff n hω hD hc g τ).mpr ⟨k, hbranch⟩
  have hdetAR_neg : (ch.resonantCharMatrix n (-I * ω) g τ).det = 0 :=
    ch.det_resonantCharMatrix_neg_imag_eq_zero n ω g τ hdetAR
  have hdetR : (ch.charMatrix (I * ω) g τ).det ≠ 0 :=
    hstab.det_charMatrix_imag_ne_zero ω
  have hP : ch.targetTransferFun n (I * ω) g τ = 0 :=
    ch.targetTransferFun_eq_zero_of_det_resonantCharMatrix_eq_zero hp hdetR hdetAR
  exact ⟨⟨hdetAR, hdetAR_neg⟩, hP, fun t ↦ ch.harmonicSteadyState_ode hdetR t,
    fun t ↦ ch.harmonicSteadyState_target_eq_zero n hP t⟩

end Papers.arxiv_2504_01812
