module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Bordyuh, Djork-Arné Clevert, Marco
   Bertolini, "Exact Solutions to the Quantum Schrödinger Bridge Problem", arXiv:2509.25980
   (v1), https://arxiv.org/abs/2509.25980. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25980.MatrixRiccati

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Classical Schrödinger Bridge Exact Formula, Riccati ODE, and Commuting Specialization

This module formalizes under standard Lean axioms the exact Classical Schrödinger Bridge (SBP)
covariance formula, Table 1 benchmark verification and counterexample, general Table 1 Classical SBP
and Benamou–Brenier optimal transport Riccati ODE verification, and Appendix B commuting covariance
specializations from Bordyuh, Clevert, and Bertolini,
*Exact Solutions to the Quantum Schrödinger Bridge Problem* (`arXiv:2509.25980v1`).

## Main declarations

* `classicalSBPExactCovariance`, `classicalSBPExactCovariance_sub_classicalSBPCovariance`,
  `classicalSBPExactCovariance_one_three_one_satisfies_classicalRiccati`,
  `classicalSBPCovariance_not_satisfies_classicalRiccati`: exact quadratic-$t^2$ Classical SBP
  covariance trajectory, Table 1 benchmark verification, and counterexample refuting the displayed
  linear-$t$ Table 1 formula.
* `csbpSqueezingArg`, `csbpSqueezingMatrix`, `csbpTransportRate`, `csbpTransportFactor`,
  `csbpRiccatiNumerator`, `csbpPhaseMatrix`, `csbpExactCovarianceDeriv`, `csbpPhaseMatrixDeriv`,
  `posDef_classicalSBPExactCovariance`, `posDef_benamouBrenierCovariance`,
  `classicalSBPExactCovariance_satisfies_classicalRiccati`, `benamouBrenierPhaseMatrix`,
  `benamouBrenierCovariance_satisfies_otRiccati`: general Table 1 Classical SBP and
  Benamou–Brenier optimal transport Riccati ODE verification for arbitrary positive-definite
  endpoints.
* `commute_cfcSqrt_left`, `commute_cfcSqrt_right`, `commute_cfcSqrt_cfcSqrt`,
  `cfcSqrt_mul_of_commute`, `tildeSigma01_of_commute`, `squeezingMatrix_of_commute`,
  `qsbExactCovariance_of_commute`, `classicalSBPExactCovariance_of_commute`,
  `benamouBrenierCovariance_of_commute`, `benamouBrenierCovariance_of_commute_eq_sq`,
  `omegaMatrix_of_commute`: Appendix B commuting covariance specialization.

## Source correspondence & formalization notes

* `main_text_arxiv.tex`, Section 3 (`\label{s:theorem}`, Table 1
  `\label{table:combined_lagrangians}`, line 369) and Appendix B (`\label{app:proof_thorem}`,
  lines 872–982).
* Formalization note: Table 1 (line 369) displays Classical SBP with linear
  $- t \beta^2 \Sigma_0^{-1}$ (`classicalSBPCovariance`) instead of quadratic
  $- t^2 \beta^2 \Sigma_0^{-1}$ (`classicalSBPExactCovariance`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_25980

open Matrix
open scoped MatrixOrder Matrix.Norms.Operator Topology

variable {d : ℕ}

/-! ### Classical SBP Exact Formula and Table 1 Formalization Note -/

/-- Exact Classical SBP covariance trajectory with quadratic remainder `- (t ^ 2 * β ^ 2) • Sig₀⁻¹`
(correcting the linear `- (t * β ^ 2) • Sig₀⁻¹` in Table 1). -/
def classicalSBPExactCovariance (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt Sig₀)⁻¹ *
    (((1 - t) • Sig₀ + t • CFC.sqrt (tildeSigma01 Sig₀ Sig₁ + (β ^ 2) • 1)) ^ 2) *
    (CFC.sqrt Sig₀)⁻¹ - (t ^ 2 * β ^ 2) • Sig₀⁻¹
theorem classicalSBPExactCovariance_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    classicalSBPExactCovariance Sig₀ Sig₁ β t = (CFC.sqrt Sig₀)⁻¹ *
      (((1 - t) • Sig₀ + t • CFC.sqrt (tildeSigma01 Sig₀ Sig₁ + (β ^ 2) • 1)) ^ 2) *
      (CFC.sqrt Sig₀)⁻¹ - (t ^ 2 * β ^ 2) • Sig₀⁻¹ := by rfl

/-- Difference between `classicalSBPExactCovariance` and `classicalSBPCovariance`. -/
theorem classicalSBPExactCovariance_sub_classicalSBPCovariance
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    classicalSBPExactCovariance Sig₀ Sig₁ β t - classicalSBPCovariance Sig₀ Sig₁ β t =
      ((t - t ^ 2) * β ^ 2) • Sig₀⁻¹ := by
  rw [classicalSBPExactCovariance_def, classicalSBPCovariance_def]; ext i j; simp; ring

@[simp, grind =] theorem classicalSBPExactCovariance_beta_zero
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    classicalSBPExactCovariance Sig₀ Sig₁ 0 t = benamouBrenierCovariance Sig₀ Sig₁ t := by
  simp [classicalSBPExactCovariance_def, benamouBrenierCovariance_def]
@[simp] theorem classicalSBPExactCovariance_zero {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (hSig₀ : Sig₀.PosDef) :
    classicalSBPExactCovariance Sig₀ Sig₁ β 0 = Sig₀ := by
  rw [show classicalSBPExactCovariance Sig₀ Sig₁ β 0 = benamouBrenierCovariance Sig₀ Sig₁ 0 by
    simp [classicalSBPExactCovariance_def, benamouBrenierCovariance_def],
    benamouBrenierCovariance_zero Sig₁ hSig₀]
@[simp] theorem classicalSBPExactCovariance_one {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosSemidef) :
    classicalSBPExactCovariance Sig₀ Sig₁ β 1 = Sig₁ := by
  obtain ⟨_, hSSinv, hSinvS, _, hSinvSq, _, _⟩ := cfcSqrt_inv_identities hSig₀
  set S := CFC.sqrt Sig₀
  have hsq := CFC.sqrt_mul_sqrt_self (tildeSigma01 Sig₀ Sig₁ + (β ^ 2) • 1)
    ((posSemidef_tildeSigma01 hSig₁).add (Matrix.PosSemidef.one.smul (sq_nonneg β))).nonneg
  simp only [classicalSBPExactCovariance_def, sub_self, zero_smul, one_smul, zero_add, one_pow,
    one_mul]
  rw [sq (CFC.sqrt _), hsq, tildeSigma01_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S⁻¹ S, hSinvS, Matrix.one_mul, ← Matrix.mul_assoc Sig₁,
    Matrix.mul_assoc Sig₁ S S⁻¹, hSSinv, Matrix.mul_one, hSinvSq, add_sub_cancel_right]
@[simp] theorem classicalSBPCovariance_zero {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (hSig₀ : Sig₀.PosDef) :
    classicalSBPCovariance Sig₀ Sig₁ β 0 = Sig₀ := by
  have h := classicalSBPExactCovariance_sub_classicalSBPCovariance Sig₀ Sig₁ β 0
  simp [classicalSBPExactCovariance_zero Sig₁ β hSig₀, sub_eq_zero] at h; exact h.symm
@[simp] theorem classicalSBPCovariance_one {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosSemidef) :
    classicalSBPCovariance Sig₀ Sig₁ β 1 = Sig₁ := by
  have h := classicalSBPExactCovariance_sub_classicalSBPCovariance Sig₀ Sig₁ β 1
  simp [classicalSBPExactCovariance_one hSig₀ hSig₁, sub_eq_zero] at h; exact h.symm

private theorem cfcSqrt_four_smul_one :
    CFC.sqrt ((4 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) = (2 : ℝ) • 1 :=
  (CFC.sqrt_eq_iff _ _ (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 4)).nonneg
    (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)).nonneg).2
    (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num)

/-- On `Sig₀ = 1`, `Sig₁ = 3 • 1`, `β = 1`, `classicalSBPExactCovariance` is `(1 + 2 * t) • 1`. -/
theorem classicalSBPExactCovariance_one_three_one (t : ℝ) :
    classicalSBPExactCovariance (1 : Matrix (Fin d) (Fin d) ℝ) ((3 : ℝ) • 1) 1 t =
      (1 + 2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have harg : tildeSigma01 (1 : Matrix (Fin d) (Fin d) ℝ) ((3 : ℝ) • 1) +
      ((1 : ℝ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) = (4 : ℝ) • 1 := by
    rw [tildeSigma01_def, cfcSqrt_one, Matrix.one_mul, Matrix.mul_one, one_pow, ← add_smul]
    norm_num
  rw [classicalSBPExactCovariance_def, cfcSqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one,
    harg, cfcSqrt_four_smul_one, smul_smul, ← add_smul, sq, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, ← sub_smul]; congr 1; ring

/-- On `Sig₀ = 1`, `Sig₁ = 3 • 1`, `β = 1`, `classicalSBPCovariance` is `(1 + t + t ^ 2) • 1`. -/
theorem classicalSBPCovariance_one_three_one (t : ℝ) :
    classicalSBPCovariance (1 : Matrix (Fin d) (Fin d) ℝ) ((3 : ℝ) • 1) 1 t =
      (1 + t + t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h := classicalSBPExactCovariance_sub_classicalSBPCovariance
    (1 : Matrix (Fin d) (Fin d) ℝ) ((3 : ℝ) • 1) 1 t
  rw [classicalSBPExactCovariance_one_three_one t, inv_one] at h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) (sub_eq_iff_eq_add.1 h)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_pow, mul_one] at hij ⊢; linarith

/-- **Positive verification for `classicalSBPExactCovariance`**: on `Sig₀ = 1`, `Sig₁ = 3 • 1`,
`β = 1`, `Σ(t) = (1 + 2 * t) • 1` with `C(t) = (2 * (1 + 2 * t)⁻¹) • 1` satisfies the symmetric
continuity and Classical SBP Riccati equations for all `t ≥ 0`. -/
theorem classicalSBPExactCovariance_one_three_one_satisfies_classicalRiccati {t : ℝ} (ht : 0 ≤ t) :
    let Sig₀ : Matrix (Fin d) (Fin d) ℝ := 1
    let Sig₁ : Matrix (Fin d) (Fin d) ℝ := (3 : ℝ) • 1
    let β : ℝ := 1
    let C : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s => (2 * (1 + 2 * s)⁻¹) • 1
    Sig₀.PosDef ∧ Sig₁.PosDef ∧ (classicalSBPExactCovariance Sig₀ Sig₁ β t).PosDef ∧
      HasDerivAt (classicalSBPExactCovariance Sig₀ Sig₁ β)
        ((1 / 2 : ℝ) • (C t * classicalSBPExactCovariance Sig₀ Sig₁ β t +
          classicalSBPExactCovariance Sig₀ Sig₁ β t * C t)) t ∧
      ∃ dotC : Matrix (Fin d) (Fin d) ℝ, HasDerivAt C dotC t ∧
        dotC + (1 / 2 : ℝ) • (C t ^ 2) =
          -(2 * β ^ 2 : ℝ) • ((classicalSBPExactCovariance Sig₀ Sig₁ β t)⁻¹ ^ 2) := by
  intro Sig₀ Sig₁ β C
  have h12t : 0 < 1 + 2 * t := by linarith
  have hlin : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 : ℝ)
  have hSig_deriv : HasDerivAt (classicalSBPExactCovariance Sig₀ Sig₁ β)
      ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) t := by
    rw [show classicalSBPExactCovariance Sig₀ Sig₁ β =
      fun s : ℝ => (1 + 2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ) from
      funext classicalSBPExactCovariance_one_three_one]
    exact hlin.smul_const (1 : Matrix (Fin d) (Fin d) ℝ)
  have hcont : HasDerivAt (classicalSBPExactCovariance Sig₀ Sig₁ β)
      ((1 / 2 : ℝ) • (C t * classicalSBPExactCovariance Sig₀ Sig₁ β t +
        classicalSBPExactCovariance Sig₀ Sig₁ β t * C t)) t := by
    refine hSig_deriv.congr_deriv ?_
    rw [classicalSBPExactCovariance_one_three_one t]; ext i j; simp [C]; field_simp [h12t.ne']; ring
  have hC_deriv : HasDerivAt C ((-(4 * (1 + 2 * t)⁻¹ ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ)) t := by
    have hinv : HasDerivAt (fun s : ℝ => (1 + 2 * s)⁻¹) (-(2 / (1 + 2 * t) ^ 2)) t := by
      simpa [neg_div] using hlin.fun_inv h12t.ne'
    exact ((hinv.const_mul (2 : ℝ)).congr_deriv (by field_simp [h12t.ne']; ring)).smul_const _
  have hSigt_inv : (classicalSBPExactCovariance Sig₀ Sig₁ β t)⁻¹ =
      (1 + 2 * t)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [classicalSBPExactCovariance_one_three_one t]
    exact Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, mul_inv_cancel₀ h12t.ne', one_smul])
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3),
    by rw [classicalSBPExactCovariance_one_three_one t]; exact Matrix.PosDef.one.smul h12t,
    hcont, -(4 * (1 + 2 * t)⁻¹ ^ 2) • 1, hC_deriv, ?_⟩
  rw [hSigt_inv]; ext i j; simp [C, β, sq]; ring

/-- **Counterexample for the Table 1 Classical SBP formula `classicalSBPCovariance`**:
in any positive dimension `d ≥ 1` (`[NeZero d]`), on `Sig₀ = 1`, `Sig₁ = 3 • 1`, `β = 1`,
`classicalSBPCovariance Sig₀ Sig₁ β t` (`= (1 + t + t^2) • 1`) violates the coupled symmetric
continuity and Classical SBP Riccati equations on `t ∈ [0, 1]`: any differentiable phase matrix
curve `C : ℝ → Matrix (Fin d) (Fin d) ℝ` satisfying the symmetric continuity equation with
`classicalSBPCovariance Sig₀ Sig₁ 1` on `[0, 1]` is forced to equal
`C(t) = ((1 + 2 * t) / (1 + t + t^2)) • 1`, which violates the Classical SBP Riccati Equation at
every `t ∈ [0, 1]`. -/
theorem classicalSBPCovariance_not_satisfies_classicalRiccati [NeZero d] :
    let Sig₀ : Matrix (Fin d) (Fin d) ℝ := 1
    let Sig₁ : Matrix (Fin d) (Fin d) ℝ := (3 : ℝ) • 1
    let β : ℝ := 1
    Sig₀.PosDef ∧ Sig₁.PosDef ∧
      ∀ (C : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (classicalSBPCovariance Sig₀ Sig₁ β)
          ((1 / 2 : ℝ) • (C s * classicalSBPCovariance Sig₀ Sig₁ β s +
            classicalSBPCovariance Sig₀ Sig₁ β s * C s)) s) →
        ∀ dotC : Matrix (Fin d) (Fin d) ℝ, HasDerivAt C dotC t →
          dotC + (1 / 2 : ℝ) • (C t ^ 2) ≠
            -(2 * β ^ 2 : ℝ) • ((classicalSBPCovariance Sig₀ Sig₁ β t)⁻¹ ^ 2) := by
  intro Sig₀ Sig₁ β
  have hSig₀ : Sig₀.PosDef := Matrix.PosDef.one
  refine ⟨hSig₀, Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3), ?_⟩
  intro C t ht hcont dotC hCderiv hRiccati
  have hpoly (s : ℝ) : HasDerivAt (fun u : ℝ => 1 + u + u ^ 2) (1 + 2 * s) s :=
    (by simpa using (hasDerivAt_id' s).const_add (1 : ℝ) :
      HasDerivAt (fun u : ℝ => 1 + u) 1 s).fun_add
      ((hasDerivAt_pow 2 s).congr_deriv (by push_cast; ring))
  have hdisp_deriv (s : ℝ) : HasDerivAt (classicalSBPCovariance Sig₀ Sig₁ β)
      ((1 + 2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) s := by
    rw [show classicalSBPCovariance Sig₀ Sig₁ β =
      fun u : ℝ => (1 + u + u ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) from
      funext classicalSBPCovariance_one_three_one]
    exact (hpoly s).smul_const (1 : Matrix (Fin d) (Fin d) ℝ)
  have hq_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + s + s ^ 2 := by
    have h0 : 0 ≤ s := hs.1
    have h2 : 0 ≤ s ^ 2 := sq_nonneg s
    linarith
  have hC_entry {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (1 + s + s ^ 2) * C s 0 0 = 1 + 2 * s := by
    have h00 := congrFun (congrFun ((hcont s hs).unique (hdisp_deriv s)) 0) 0
    rw [classicalSBPCovariance_one_three_one s] at h00
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
    linarith
  have hqt_pos : 0 < 1 + t + t ^ 2 := hq_pos ht
  have hCt00 : C t 0 0 = (1 + 2 * t) / (1 + t + t ^ 2) :=
    mul_left_cancel₀ hqt_pos.ne' (by rw [hC_entry ht, mul_div_cancel₀ _ hqt_pos.ne'])
  have hC00_deriv : HasDerivAt (fun s : ℝ => C s 0 0) (dotC 0 0) t :=
    hasFDerivAtFilter_pi'.1 (hasFDerivAtFilter_pi'.1 hCderiv 0) 0
  have hprod_within : HasDerivWithinAt (fun s : ℝ => (1 + s + s ^ 2) * C s 0 0)
      ((1 + 2 * t) * C t 0 0 + (1 + t + t ^ 2) * dotC 0 0) (Set.Icc (0 : ℝ) 1) t :=
    ((hpoly t).fun_mul hC00_deriv).hasDerivWithinAt
  have hlin_within : HasDerivWithinAt (fun s : ℝ => (1 + s + s ^ 2) * C s 0 0)
      2 (Set.Icc (0 : ℝ) 1) t := by
    have h2 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 : ℝ)
    exact h2.hasDerivWithinAt.congr (fun s hs => hC_entry hs) (hC_entry ht)
  have hdotC_eq : (1 + 2 * t) * C t 0 0 + (1 + t + t ^ 2) * dotC 0 0 = 2 :=
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv (Set.Icc (0 : ℝ) 1) hprod_within hlin_within
  have hdotC00 : dotC 0 0 = (1 - 2 * t - 2 * t ^ 2) / (1 + t + t ^ 2) ^ 2 := by
    apply mul_left_cancel₀ hqt_pos.ne'
    rw [hCt00] at hdotC_eq
    field_simp [hqt_pos.ne'] at hdotC_eq ⊢
    linarith
  have hCt : C t = ((1 + 2 * t) / (1 + t + t ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have huniq := (hcont t ht).unique (hdisp_deriv t)
    rw [classicalSBPCovariance_one_three_one t] at huniq
    ext i j
    have hij := congrFun (congrFun huniq i) j
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hij ⊢
    have h1 : (1 + t + t ^ 2) * C t i j =
        (1 + 2 * t) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by linarith
    calc
      C t i j = (1 + t + t ^ 2)⁻¹ * ((1 + t + t ^ 2) * C t i j) := by
        rw [← mul_assoc, inv_mul_cancel₀ hqt_pos.ne', one_mul]
      _ = ((1 + 2 * t) / (1 + t + t ^ 2)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        rw [h1, div_eq_inv_mul, mul_assoc]
  have hdisp_inv : (classicalSBPCovariance Sig₀ Sig₁ β t)⁻¹ =
      (1 + t + t ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [classicalSBPCovariance_one_three_one t]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ hqt_pos.ne', one_smul]
  have hCt_sq : C t ^ 2 =
      (((1 + 2 * t) / (1 + t + t ^ 2)) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hCt, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]
  have hdisp_inv_sq : (classicalSBPCovariance Sig₀ Sig₁ β t)⁻¹ ^ 2 =
      ((1 + t + t ^ 2)⁻¹ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hdisp_inv, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]
  have hRic00 := congrFun (congrFun hRiccati 0) 0
  rw [hCt_sq, hdisp_inv_sq] at hRic00
  simp only [β, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, one_pow] at hRic00
  rw [hdotC00] at hRic00
  have hnum_eq :
      ((1 - 2 * t - 2 * t ^ 2) / (1 + t + t ^ 2) ^ 2 +
          1 / 2 * ((1 + 2 * t) / (1 + t + t ^ 2)) ^ 2 +
          2 * ((1 + t + t ^ 2)⁻¹) ^ 2) * (2 * (1 + t + t ^ 2) ^ 2) = 7 := by
    field_simp [hqt_pos.ne']
    ring
  have hpos_lhs : 0 < ((1 - 2 * t - 2 * t ^ 2) / (1 + t + t ^ 2) ^ 2 +
      1 / 2 * ((1 + 2 * t) / (1 + t + t ^ 2)) ^ 2 +
      2 * ((1 + t + t ^ 2)⁻¹) ^ 2) * (2 * (1 + t + t ^ 2) ^ 2) := by
    rw [hnum_eq]
    norm_num
  have hzero_lhs : ((1 - 2 * t - 2 * t ^ 2) / (1 + t + t ^ 2) ^ 2 +
      1 / 2 * ((1 + 2 * t) / (1 + t + t ^ 2)) ^ 2 +
      2 * ((1 + t + t ^ 2)⁻¹) ^ 2) * (2 * (1 + t + t ^ 2) ^ 2) = 0 := by
    have hsum0 : (1 - 2 * t - 2 * t ^ 2) / (1 + t + t ^ 2) ^ 2 +
        1 / 2 * ((1 + 2 * t) / (1 + t + t ^ 2)) ^ 2 +
        2 * ((1 + t + t ^ 2)⁻¹) ^ 2 = 0 := by linarith
    rw [hsum0, zero_mul]
  linarith

/-! ### Part 4: General Table 1 Classical SBP and Benamou–Brenier Riccati ODE Verification -/

/-- Classical SBP square-root matrix argument `Sig₀^{1/2} Sig₁ Sig₀^{1/2} + β^2 I`. -/
def csbpSqueezingArg (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  tildeSigma01 Sig₀ Sig₁ + (β ^ 2) • 1
theorem csbpSqueezingArg_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    csbpSqueezingArg Sig₀ Sig₁ β = tildeSigma01 Sig₀ Sig₁ + (β ^ 2) • 1 := by rfl
@[simp, grind =] theorem csbpSqueezingArg_zero (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) :
    csbpSqueezingArg Sig₀ Sig₁ 0 = tildeSigma01 Sig₀ Sig₁ := by simp [csbpSqueezingArg]
/-- When `Sig₁` is symmetric, `csbpSqueezingArg Sig₀ Sig₁ β` is symmetric. -/
theorem isSymm_csbpSqueezingArg {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (hSig₁ : Sig₁.IsSymm)
    (β : ℝ) : (csbpSqueezingArg Sig₀ Sig₁ β).IsSymm :=
  (isSymm_tildeSigma01 hSig₁).add (Matrix.isSymm_one.smul (β ^ 2))
/-- When `Sig₁` is positive semidefinite, `csbpSqueezingArg Sig₀ Sig₁ β` is positive
semidefinite for every `β : ℝ`. -/
theorem posSemidef_csbpSqueezingArg {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ}
    (hSig₁ : Sig₁.PosSemidef) (β : ℝ) : (csbpSqueezingArg Sig₀ Sig₁ β).PosSemidef :=
  (posSemidef_tildeSigma01 hSig₁).add (Matrix.PosSemidef.one.smul (sq_nonneg β))
/-- When `Sig₀` and `Sig₁` are positive definite, `csbpSqueezingArg Sig₀ Sig₁ β` is positive
definite for every `β : ℝ`. -/
theorem posDef_csbpSqueezingArg {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (β : ℝ) :
    (csbpSqueezingArg Sig₀ Sig₁ β).PosDef :=
  (posDef_tildeSigma01 hSig₀ hSig₁).add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg β))

/-- Classical SBP square-root matrix `D_β = (Sig₀^{1/2} Sig₁ Sig₀^{1/2} + β^2 I)^{1/2}`. -/
def csbpSqueezingMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt (csbpSqueezingArg Sig₀ Sig₁ β)
theorem csbpSqueezingMatrix_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    csbpSqueezingMatrix Sig₀ Sig₁ β = CFC.sqrt (csbpSqueezingArg Sig₀ Sig₁ β) := by rfl
@[simp, grind =] theorem csbpSqueezingMatrix_zero (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) :
    csbpSqueezingMatrix Sig₀ Sig₁ 0 = CFC.sqrt (tildeSigma01 Sig₀ Sig₁) := by
  simp [csbpSqueezingMatrix]
/-- `csbpSqueezingMatrix Sig₀ Sig₁ β` is symmetric. -/
theorem isSymm_csbpSqueezingMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    (csbpSqueezingMatrix Sig₀ Sig₁ β).IsSymm := isSymm_cfcSqrt (csbpSqueezingArg Sig₀ Sig₁ β)
/-- `csbpSqueezingMatrix Sig₀ Sig₁ β` is positive semidefinite. -/
theorem posSemidef_csbpSqueezingMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    (csbpSqueezingMatrix Sig₀ Sig₁ β).PosSemidef :=
  posSemidef_cfcSqrt (csbpSqueezingArg Sig₀ Sig₁ β)
/-- Whenever `Sig₁` is positive semidefinite,
`csbpSqueezingMatrix Sig₀ Sig₁ β ^ 2 = tildeSigma01 Sig₀ Sig₁ + β^2 I` for all `β : ℝ`. -/
theorem csbpSqueezingMatrix_sq {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ}
    (hSig₁ : Sig₁.PosSemidef) (β : ℝ) :
    csbpSqueezingMatrix Sig₀ Sig₁ β * csbpSqueezingMatrix Sig₀ Sig₁ β =
      tildeSigma01 Sig₀ Sig₁ + (β ^ 2) • 1 :=
  CFC.sqrt_mul_sqrt_self (csbpSqueezingArg Sig₀ Sig₁ β) (posSemidef_csbpSqueezingArg hSig₁ β).nonneg

/-- Classical SBP transport rate matrix
`D = Sig₀^{-1/2} ((Sig₀^{1/2} Sig₁ Sig₀^{1/2} + β^2 I)^{1/2} - Sig₀) Sig₀^{-1/2}`. -/
def csbpTransportRate (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt Sig₀)⁻¹ * (csbpSqueezingMatrix Sig₀ Sig₁ β - Sig₀) * (CFC.sqrt Sig₀)⁻¹
theorem csbpTransportRate_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    csbpTransportRate Sig₀ Sig₁ β =
      (CFC.sqrt Sig₀)⁻¹ * (CFC.sqrt (tildeSigma01 Sig₀ Sig₁ + (β ^ 2) • 1) - Sig₀) *
        (CFC.sqrt Sig₀)⁻¹ := by rfl

/-- Classical SBP affine transport factor `A(t) = 1 + t • csbpTransportRate Sig₀ Sig₁ β`. -/
def csbpTransportFactor (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  1 + t • csbpTransportRate Sig₀ Sig₁ β
theorem csbpTransportFactor_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    csbpTransportFactor Sig₀ Sig₁ β t = 1 + t • csbpTransportRate Sig₀ Sig₁ β := by rfl
@[simp, grind =] theorem csbpTransportFactor_zero (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ)
    (β : ℝ) : csbpTransportFactor Sig₀ Sig₁ β 0 = 1 := by simp [csbpTransportFactor_def]

/-- When `Sig₀` is symmetric, `csbpTransportRate Sig₀ Sig₁ β` is symmetric. -/
theorem isSymm_csbpTransportRate {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (hSig₀ : Sig₀.IsSymm) :
    (csbpTransportRate Sig₀ Sig₁ β).IsSymm := by
  have hSinv : ((CFC.sqrt Sig₀)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_cfcSqrt Sig₀).eq]
  have hMid : (csbpSqueezingMatrix Sig₀ Sig₁ β - Sig₀).IsSymm :=
    (isSymm_csbpSqueezingMatrix Sig₀ Sig₁ β).sub hSig₀
  rw [csbpTransportRate, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    hSinv.eq, hMid.eq, Matrix.mul_assoc]

/-- When `Sig₀` is symmetric, `csbpTransportFactor Sig₀ Sig₁ β t` is symmetric. -/
theorem isSymm_csbpTransportFactor {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.IsSymm) :
    (csbpTransportFactor Sig₀ Sig₁ β t).IsSymm := by
  rw [csbpTransportFactor_def]
  exact Matrix.isSymm_one.add ((isSymm_csbpTransportRate Sig₁ β hSig₀).smul t)

/-- `csbpTransportRate Sig₀ Sig₁ β` commutes with `csbpTransportFactor Sig₀ Sig₁ β t`. -/
theorem csbpTransportRate_mul_csbpTransportFactor
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    csbpTransportRate Sig₀ Sig₁ β * csbpTransportFactor Sig₀ Sig₁ β t =
      csbpTransportFactor Sig₀ Sig₁ β t * csbpTransportRate Sig₀ Sig₁ β := by
  simp [csbpTransportFactor_def, Matrix.mul_add, Matrix.add_mul]

/-- For positive-definite `Sig₀`, `classicalSBPExactCovariance` factors in terms of
`csbpTransportFactor`. -/
theorem classicalSBPExactCovariance_eq_transportFactor {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    classicalSBPExactCovariance Sig₀ Sig₁ β t =
      csbpTransportFactor Sig₀ Sig₁ β t * Sig₀ * csbpTransportFactor Sig₀ Sig₁ β t -
        (t ^ 2 * β ^ 2) • Sig₀⁻¹ := by
  obtain ⟨_, _, _, hSandwich, _, _, _⟩ := cfcSqrt_inv_identities hSig₀
  set S := CFC.sqrt Sig₀
  set D := csbpSqueezingMatrix Sig₀ Sig₁ β
  have hA : csbpTransportFactor Sig₀ Sig₁ β t = S⁻¹ * ((1 - t) • Sig₀ + t • D) * S⁻¹ := by
    calc
      csbpTransportFactor Sig₀ Sig₁ β t = (S⁻¹ * Sig₀ * S⁻¹) + t • (S⁻¹ * (D - Sig₀) * S⁻¹) := by
        rw [csbpTransportFactor_def, csbpTransportRate, hSandwich]
      _ = S⁻¹ * (Sig₀ + t • (D - Sig₀)) * S⁻¹ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = S⁻¹ * ((1 - t) • Sig₀ + t • D) * S⁻¹ := by congr 2; ext i j; simp; ring
  rw [classicalSBPExactCovariance_def, ← csbpSqueezingArg_def, ← csbpSqueezingMatrix_def]
  change S⁻¹ * (((1 - t) • Sig₀ + t • D) ^ 2) * S⁻¹ - (t ^ 2 * β ^ 2) • Sig₀⁻¹ =
    csbpTransportFactor Sig₀ Sig₁ β t * Sig₀ * csbpTransportFactor Sig₀ Sig₁ β t -
      (t ^ 2 * β ^ 2) • Sig₀⁻¹
  rw [hA]; congr 1
  calc
    S⁻¹ * (((1 - t) • Sig₀ + t • D) ^ 2) * S⁻¹ =
        S⁻¹ * ((1 - t) • Sig₀ + t • D) * (S⁻¹ * Sig₀ * S⁻¹) *
          ((1 - t) • Sig₀ + t • D) * S⁻¹ := by
      rw [hSandwich, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
    _ = (S⁻¹ * ((1 - t) • Sig₀ + t • D) * S⁻¹) * Sig₀ *
          (S⁻¹ * ((1 - t) • Sig₀ + t • D) * S⁻¹) := by simp only [Matrix.mul_assoc]

/-- `classicalSBPExactCovariance Sig₀ Sig₁ β t` is symmetric whenever `Sig₀` is positive
definite. -/
theorem isSymm_classicalSBPExactCovariance {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    (classicalSBPExactCovariance Sig₀ Sig₁ β t).IsSymm := by
  have hSig₀Symm : Sig₀.IsSymm := Matrix.isHermitian_iff_isSymm.1 hSig₀.isHermitian
  have hA := isSymm_csbpTransportFactor Sig₁ β t hSig₀Symm
  have hSig₀inv : (Sig₀⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSig₀Symm.eq]
  rw [classicalSBPExactCovariance_eq_transportFactor Sig₁ β t hSig₀]
  have h1 : (csbpTransportFactor Sig₀ Sig₁ β t * Sig₀ *
      csbpTransportFactor Sig₀ Sig₁ β t).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hA.eq, hSig₀Symm.eq,
      Matrix.mul_assoc]
  exact h1.sub (hSig₀inv.smul (t ^ 2 * β ^ 2))

private theorem abs_smul_one_le_csbpSqueezingMatrix {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ}
    (hSig₁ : Sig₁.PosSemidef) (β : ℝ) :
    |β| • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ csbpSqueezingMatrix Sig₀ Sig₁ β := by
  set D := csbpSqueezingMatrix Sig₀ Sig₁ β
  have hD_psd : D.PosSemidef := posSemidef_csbpSqueezingMatrix Sig₀ Sig₁ β
  set hD : D.IsHermitian := hD_psd.isHermitian
  set U : Matrix (Fin d) (Fin d) ℝ := (hD.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU_mul : U * star U = 1 := by simp [U]
  have hstarU_mul : star U * U = 1 := by simp [U]
  have hU_unit : IsUnit U := ⟨⟨U, star U, hU_mul, hstarU_mul⟩, rfl⟩
  have hspec : D = U * Matrix.diagonal hD.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hD.spectral_theorem
  have hD2 : D * D = U * Matrix.diagonal (fun i => hD.eigenvalues i ^ 2) * star U := by
    nth_rewrite 1 [hspec]; nth_rewrite 2 [hspec]
    calc (U * Matrix.diagonal hD.eigenvalues * star U) *
            (U * Matrix.diagonal hD.eigenvalues * star U)
        = U * Matrix.diagonal hD.eigenvalues * (star U * U) *
            Matrix.diagonal hD.eigenvalues * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hD.eigenvalues * Matrix.diagonal hD.eigenvalues) *
            star U := by rw [hstarU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => hD.eigenvalues i ^ 2) * star U := by
          rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
  have hdiag_sub : ∀ (f : Fin d → ℝ) (c : ℝ), Matrix.diagonal (fun i => f i - c) =
      Matrix.diagonal f - c • (1 : Matrix (Fin d) (Fin d) ℝ) := fun f c => by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have htilde_eq : tildeSigma01 Sig₀ Sig₁ =
      U * Matrix.diagonal (fun i => hD.eigenvalues i ^ 2 - β ^ 2) * star U := by
    rw [eq_sub_of_add_eq (csbpSqueezingMatrix_sq hSig₁ β).symm, hdiag_sub,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul,
      ← hD2]
  have heig_sq : ∀ i : Fin d, β ^ 2 ≤ hD.eigenvalues i ^ 2 := by
    have hpsd := posSemidef_tildeSigma01 (Sig₀ := Sig₀) hSig₁
    rw [htilde_eq, hU_unit.posSemidef_star_right_conjugate_iff,
      Matrix.posSemidef_diagonal_iff] at hpsd
    exact fun i => sub_nonneg.1 (hpsd i)
  have heig_nonneg : ∀ i : Fin d, 0 ≤ hD.eigenvalues i :=
    hD.posSemidef_iff_eigenvalues_nonneg.1 hD_psd
  have hdiff_eq : D - |β| • (1 : Matrix (Fin d) (Fin d) ℝ) =
      U * Matrix.diagonal (fun i => hD.eigenvalues i - |β|) * star U := by
    rw [hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU_mul, ← hspec]
  rw [Matrix.le_iff, hdiff_eq, hU_unit.posSemidef_star_right_conjugate_iff,
    Matrix.posSemidef_diagonal_iff]
  intro i; rw [sub_nonneg, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (heig_nonneg i)]
  exact Real.sqrt_le_sqrt (heig_sq i)

/-- For arbitrary positive-definite endpoint covariances `Sig₀, Sig₁`, any diffusivity `β : ℝ`,
and any `t ∈ [0, 1]`, `classicalSBPExactCovariance Sig₀ Sig₁ β t` is positive definite. -/
theorem posDef_classicalSBPExactCovariance {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (classicalSBPExactCovariance Sig₀ Sig₁ β t).PosDef := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simpa [classicalSBPExactCovariance_one hSig₀ hSig₁.posSemidef] using hSig₁
  · obtain ⟨_, _, _, _, hSinvSq, _, _⟩ := cfcSqrt_inv_identities hSig₀
    set Sinv := (CFC.sqrt Sig₀)⁻¹
    set D := csbpSqueezingMatrix Sig₀ Sig₁ β
    set E := D - |β| • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hE : E.PosSemidef :=
      Matrix.le_iff.1 (abs_smul_one_le_csbpSqueezingMatrix hSig₁.posSemidef β)
    set P := (1 - t) • Sig₀ + t • E
    have hP : P.PosDef := (hSig₀.smul (sub_pos.2 ht_lt)).add_posSemidef (hE.smul ht.1)
    have hP2 : (P ^ 2).PosDef := by
      rw [show P ^ 2 = star P * 1 * P by
        rw [sq, Matrix.star_eq_conjTranspose, hP.isHermitian.eq, Matrix.mul_one]]
      exact hP.isUnit.posDef_star_left_conjugate_iff.2 Matrix.PosDef.one
    have hB_eq : (1 - t) • Sig₀ + t • D = P + (t * |β|) • 1 := by
      simp only [P, E]; ext i j; simp; ring
    have hInner_eq : ((1 - t) • Sig₀ + t • D) ^ 2 - (t ^ 2 * β ^ 2) • 1 =
        P ^ 2 + (2 * t * |β|) • P := by
      rw [hB_eq, sq (P + (t * |β|) • 1), sq P]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
      ext i j; simp; ring_nf; rw [sq_abs]; ring
    have hInner : (((1 - t) • Sig₀ + t • D) ^ 2 - (t ^ 2 * β ^ 2) • 1).PosDef := by
      rw [hInner_eq]
      exact hP2.add_posSemidef
        (hP.posSemidef.smul (mul_nonneg (mul_nonneg zero_le_two ht.1) (abs_nonneg β)))
    have hSinv : Sinv.PosDef := (posDef_cfcSqrt hSig₀).inv
    have hConj : classicalSBPExactCovariance Sig₀ Sig₁ β t =
        star Sinv * (((1 - t) • Sig₀ + t • D) ^ 2 - (t ^ 2 * β ^ 2) • 1) * Sinv := by
      rw [Matrix.star_eq_conjTranspose, hSinv.isHermitian.eq, classicalSBPExactCovariance_def,
        ← csbpSqueezingArg_def, ← csbpSqueezingMatrix_def]
      change Sinv * (((1 - t) • Sig₀ + t • D) ^ 2) * Sinv - (t ^ 2 * β ^ 2) • Sig₀⁻¹ =
        Sinv * (((1 - t) • Sig₀ + t • D) ^ 2 - (t ^ 2 * β ^ 2) • 1) * Sinv
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSinvSq]
    rw [hConj]
    exact hSinv.isUnit.posDef_star_left_conjugate_iff.2 hInner

/-- For arbitrary positive-definite endpoint covariances `Sig₀, Sig₁` and any `t ∈ [0, 1]`,
`benamouBrenierCovariance Sig₀ Sig₁ t` is positive definite. -/
theorem posDef_benamouBrenierCovariance {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (benamouBrenierCovariance Sig₀ Sig₁ t).PosDef := by
  rw [← classicalSBPExactCovariance_beta_zero]
  exact posDef_classicalSBPExactCovariance hSig₀ hSig₁ ht

/-- Classical SBP Riccati numerator matrix
`N(t) = 2 • (csbpTransportRate * Sig₀ * csbpTransportFactor(t) - (β ^ 2 * t) • Sig₀⁻¹)`. -/
def csbpRiccatiNumerator (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) •
    (csbpTransportRate Sig₀ Sig₁ β * Sig₀ * csbpTransportFactor Sig₀ Sig₁ β t -
      (β ^ 2 * t) • Sig₀⁻¹)
theorem csbpRiccatiNumerator_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    csbpRiccatiNumerator Sig₀ Sig₁ β t =
      (2 : ℝ) • (csbpTransportRate Sig₀ Sig₁ β * Sig₀ * csbpTransportFactor Sig₀ Sig₁ β t -
        (β ^ 2 * t) • Sig₀⁻¹) := by rfl

/-- Transpose of `csbpRiccatiNumerator` when `Sig₀` is symmetric. -/
theorem transpose_csbpRiccatiNumerator {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.IsSymm) :
    (csbpRiccatiNumerator Sig₀ Sig₁ β t)ᵀ =
      (2 : ℝ) • (csbpTransportFactor Sig₀ Sig₁ β t * Sig₀ * csbpTransportRate Sig₀ Sig₁ β -
        (β ^ 2 * t) • Sig₀⁻¹) := by
  have hD := isSymm_csbpTransportRate Sig₁ β hSig₀
  have hA := isSymm_csbpTransportFactor Sig₁ β t hSig₀
  have hSig₀inv : (Sig₀⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSig₀.eq]
  rw [csbpRiccatiNumerator_def, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_smul, hD.eq, hA.eq, hSig₀.eq, hSig₀inv.eq,
    Matrix.mul_assoc]

/-- Classical SBP phase quadratic matrix trajectory `C(t) = N(t) * Sig(t)⁻¹`. -/
def csbpPhaseMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  csbpRiccatiNumerator Sig₀ Sig₁ β t * (classicalSBPExactCovariance Sig₀ Sig₁ β t)⁻¹
theorem csbpPhaseMatrix_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    csbpPhaseMatrix Sig₀ Sig₁ β t =
      (2 : ℝ) • (csbpTransportRate Sig₀ Sig₁ β * Sig₀ * csbpTransportFactor Sig₀ Sig₁ β t -
        (β ^ 2 * t) • Sig₀⁻¹) * (classicalSBPExactCovariance Sig₀ Sig₁ β t)⁻¹ := by rfl

/-- Time derivative `dotSig(t) = (1 / 2) • (N(t) + N(t)ᵀ)` of `classicalSBPExactCovariance`. -/
def csbpExactCovarianceDeriv (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (csbpRiccatiNumerator Sig₀ Sig₁ β t + (csbpRiccatiNumerator Sig₀ Sig₁ β t)ᵀ)
theorem csbpExactCovarianceDeriv_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    csbpExactCovarianceDeriv Sig₀ Sig₁ β t =
      (1 / 2 : ℝ) • (csbpRiccatiNumerator Sig₀ Sig₁ β t +
        (csbpRiccatiNumerator Sig₀ Sig₁ β t)ᵀ) := by rfl

/-- Time derivative `dotC(t)` of the Classical SBP phase matrix `csbpPhaseMatrix`. -/
def csbpPhaseMatrixDeriv (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) •
      (csbpTransportRate Sig₀ Sig₁ β * Sig₀ * csbpTransportRate Sig₀ Sig₁ β -
        (β ^ 2) • Sig₀⁻¹) *
      (classicalSBPExactCovariance Sig₀ Sig₁ β t)⁻¹ -
    csbpPhaseMatrix Sig₀ Sig₁ β t * csbpExactCovarianceDeriv Sig₀ Sig₁ β t *
      (classicalSBPExactCovariance Sig₀ Sig₁ β t)⁻¹
theorem csbpPhaseMatrixDeriv_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    csbpPhaseMatrixDeriv Sig₀ Sig₁ β t =
      (2 : ℝ) • (csbpTransportRate Sig₀ Sig₁ β * Sig₀ * csbpTransportRate Sig₀ Sig₁ β -
          (β ^ 2) • Sig₀⁻¹) * (classicalSBPExactCovariance Sig₀ Sig₁ β t)⁻¹ -
        csbpPhaseMatrix Sig₀ Sig₁ β t * csbpExactCovarianceDeriv Sig₀ Sig₁ β t *
          (classicalSBPExactCovariance Sig₀ Sig₁ β t)⁻¹ := by rfl

/-- First polynomial matrix identity for Classical SBP:
`classicalSBPExactCovariance(t) * csbpRiccatiNumerator(t) =
  csbpRiccatiNumerator(t)ᵀ * classicalSBPExactCovariance(t)`. -/
theorem classicalSBPExactCovariance_mul_csbpRiccatiNumerator {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    classicalSBPExactCovariance Sig₀ Sig₁ β t * csbpRiccatiNumerator Sig₀ Sig₁ β t =
      (csbpRiccatiNumerator Sig₀ Sig₁ β t)ᵀ * classicalSBPExactCovariance Sig₀ Sig₁ β t := by
  have hSig₀Symm : Sig₀.IsSymm := Matrix.isHermitian_iff_isSymm.1 hSig₀.isHermitian
  obtain ⟨_, _, _, _, _, hSigR, hSigL⟩ := cfcSqrt_inv_identities hSig₀
  rw [classicalSBPExactCovariance_eq_transportFactor Sig₁ β t hSig₀,
    transpose_csbpRiccatiNumerator Sig₁ β t hSig₀Symm, csbpRiccatiNumerator_def]
  set D := csbpTransportRate Sig₀ Sig₁ β
  set A := csbpTransportFactor Sig₀ Sig₁ β t
  have hDA : D * A = A * D := csbpTransportRate_mul_csbpTransportFactor Sig₀ Sig₁ β t
  have hA_def : A = 1 + t • D := rfl
  have hTerm1 : (A * Sig₀ * A) * (D * Sig₀ * A) = (A * Sig₀ * D) * (A * Sig₀ * A) := by
    calc (A * Sig₀ * A) * (D * Sig₀ * A) = A * Sig₀ * (A * D) * Sig₀ * A := by
          simp only [Matrix.mul_assoc]
      _ = A * Sig₀ * (D * A) * Sig₀ * A := by rw [← hDA]
      _ = (A * Sig₀ * D) * (A * Sig₀ * A) := by simp only [Matrix.mul_assoc]
  have hL_cross : A * Sig₀ * A * Sig₀⁻¹ = A + t • (A * Sig₀ * D * Sig₀⁻¹) := by
    calc A * Sig₀ * A * Sig₀⁻¹ = A * Sig₀ * (1 + t • D) * Sig₀⁻¹ := by nth_rewrite 2 [hA_def]; rfl
      _ = A * (Sig₀ * Sig₀⁻¹) + t • (A * Sig₀ * D * Sig₀⁻¹) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      _ = A + t • (A * Sig₀ * D * Sig₀⁻¹) := by rw [hSigR, Matrix.mul_one]
  have hR_cross : Sig₀⁻¹ * (A * Sig₀ * A) = A + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by
    calc Sig₀⁻¹ * (A * Sig₀ * A) = Sig₀⁻¹ * ((1 + t • D) * Sig₀ * A) := by
          nth_rewrite 1 [hA_def]; rfl
      _ = (Sig₀⁻¹ * Sig₀) * A + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]
      _ = A + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by rw [hSigL, Matrix.one_mul]
  rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    hTerm1, hL_cross, hR_cross, smul_add, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_assoc, smul_eq_mul]
  ring

/-- Second polynomial matrix identity for Classical SBP:
`2 • (D * Sig₀ * D - β^2 • Sig₀⁻¹) * Sig(t) - (1 / 2) • N(t)^2 = -(2 * β^2) • 1`. -/
theorem csbpRiccatiNumerator_riccati_identity {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    (2 : ℝ) •
        (csbpTransportRate Sig₀ Sig₁ β * Sig₀ * csbpTransportRate Sig₀ Sig₁ β -
          (β ^ 2) • Sig₀⁻¹) *
        classicalSBPExactCovariance Sig₀ Sig₁ β t -
      (1 / 2 : ℝ) • (csbpRiccatiNumerator Sig₀ Sig₁ β t ^ 2) =
      -(2 * β ^ 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨_, _, _, _, _, hSigR, hSigL⟩ := cfcSqrt_inv_identities hSig₀
  rw [classicalSBPExactCovariance_eq_transportFactor Sig₁ β t hSig₀, csbpRiccatiNumerator_def]
  set D := csbpTransportRate Sig₀ Sig₁ β
  set A := csbpTransportFactor Sig₀ Sig₁ β t
  have hDA : D * A = A * D := csbpTransportRate_mul_csbpTransportFactor Sig₀ Sig₁ β t
  have hA_def : A = 1 + t • D := rfl
  have hLead : (D * Sig₀ * D) * (A * Sig₀ * A) = (D * Sig₀ * A) * (D * Sig₀ * A) := by
    calc (D * Sig₀ * D) * (A * Sig₀ * A) = D * Sig₀ * (D * A) * Sig₀ * A := by
          simp only [Matrix.mul_assoc]
      _ = D * Sig₀ * (A * D) * Sig₀ * A := by rw [hDA]
      _ = (D * Sig₀ * A) * (D * Sig₀ * A) := by simp only [Matrix.mul_assoc]
  have hCross1 : D * Sig₀ * A * Sig₀⁻¹ = D + t • (D * Sig₀ * D * Sig₀⁻¹) := by
    calc D * Sig₀ * A * Sig₀⁻¹ = D * Sig₀ * (1 + t • D) * Sig₀⁻¹ := by rw [hA_def]
      _ = D * (Sig₀ * Sig₀⁻¹) + t • (D * Sig₀ * D * Sig₀⁻¹) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      _ = D + t • (D * Sig₀ * D * Sig₀⁻¹) := by rw [hSigR, Matrix.mul_one]
  have hCross2 : Sig₀⁻¹ * (A * Sig₀ * A) = 1 + t • D + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by
    calc Sig₀⁻¹ * (A * Sig₀ * A) = Sig₀⁻¹ * ((1 + t • D) * Sig₀ * A) := by
          nth_rewrite 1 [hA_def]; rfl
      _ = (Sig₀⁻¹ * Sig₀) * A + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]
      _ = 1 + t • D + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by rw [hSigL, Matrix.one_mul, ← hA_def]
  simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    hLead, hCross1, hCross2, smul_add, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_assoc, smul_eq_mul]
  ring

/-- Whenever `Sig₀` and `classicalSBPExactCovariance Sig₀ Sig₁ β t` are positive definite, the
Classical SBP phase matrix `csbpPhaseMatrix Sig₀ Sig₁ β t` is symmetric. -/
theorem isSymm_csbpPhaseMatrix {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (classicalSBPExactCovariance Sig₀ Sig₁ β t).PosDef) :
    (csbpPhaseMatrix Sig₀ Sig₁ β t).IsSymm := by
  set Sig := classicalSBPExactCovariance Sig₀ Sig₁ β t
  set N := csbpRiccatiNumerator Sig₀ Sig₁ β t
  have hSigdet : IsUnit Sig.det := isUnit_iff_ne_zero.2 hSigt.det_pos.ne'
  have hSigSymm : Sig.IsSymm := isSymm_classicalSBPExactCovariance Sig₁ β t hSig₀
  have hSiginvSymm : (Sig⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSigSymm.eq]
  have hcomm : Sig * N = Nᵀ * Sig :=
    classicalSBPExactCovariance_mul_csbpRiccatiNumerator Sig₁ β t hSig₀
  rw [Matrix.IsSymm, csbpPhaseMatrix, Matrix.transpose_mul, hSiginvSymm.eq]
  calc Sig⁻¹ * Nᵀ = Sig⁻¹ * (Nᵀ * Sig) * Sig⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv Sig hSigdet, Matrix.mul_one]
    _ = (Sig⁻¹ * Sig) * N * Sig⁻¹ := by rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = N * Sig⁻¹ := by rw [Matrix.nonsing_inv_mul Sig hSigdet, Matrix.one_mul]

/-- Symmetric continuity relation for `csbpExactCovarianceDeriv`:
`dotSig(t) = (1 / 2) • (csbpPhaseMatrix(t) * Sig(t) + Sig(t) * csbpPhaseMatrix(t))`. -/
theorem csbpExactCovarianceDeriv_eq_symm_continuity {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (classicalSBPExactCovariance Sig₀ Sig₁ β t).PosDef) :
    csbpExactCovarianceDeriv Sig₀ Sig₁ β t =
      (1 / 2 : ℝ) • (csbpPhaseMatrix Sig₀ Sig₁ β t * classicalSBPExactCovariance Sig₀ Sig₁ β t +
        classicalSBPExactCovariance Sig₀ Sig₁ β t * csbpPhaseMatrix Sig₀ Sig₁ β t) := by
  set Sig := classicalSBPExactCovariance Sig₀ Sig₁ β t
  set N := csbpRiccatiNumerator Sig₀ Sig₁ β t
  set C := csbpPhaseMatrix Sig₀ Sig₁ β t
  have hSigdet : IsUnit Sig.det := isUnit_iff_ne_zero.2 hSigt.det_pos.ne'
  have hSigSymm : Sig.IsSymm := isSymm_classicalSBPExactCovariance Sig₁ β t hSig₀
  have hCSymm : C.IsSymm := isSymm_csbpPhaseMatrix hSig₀ hSigt
  have hCSig : C * Sig = N := by
    change N * Sig⁻¹ * Sig = N
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Sig hSigdet, Matrix.mul_one]
  have hSigC : Sig * C = Nᵀ := by rw [← hCSig, Matrix.transpose_mul, hSigSymm.eq, hCSymm.eq]
  rw [csbpExactCovarianceDeriv_def, hCSig, hSigC]

/-- Algebraic Classical SBP Riccati equation for `csbpPhaseMatrix`:
`dotC(t) + (1 / 2) • C(t)^2 = -(2 * β^2) • Sig(t)⁻¹^2`. -/
theorem csbpPhaseMatrix_satisfies_classicalRiccati {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (classicalSBPExactCovariance Sig₀ Sig₁ β t).PosDef) :
    csbpPhaseMatrixDeriv Sig₀ Sig₁ β t + (1 / 2 : ℝ) • (csbpPhaseMatrix Sig₀ Sig₁ β t ^ 2) =
      -(2 * β ^ 2 : ℝ) • ((classicalSBPExactCovariance Sig₀ Sig₁ β t)⁻¹ ^ 2) := by
  have hsymm := csbpExactCovarianceDeriv_eq_symm_continuity hSig₀ hSigt
  set Sig := classicalSBPExactCovariance Sig₀ Sig₁ β t
  set N := csbpRiccatiNumerator Sig₀ Sig₁ β t
  set C := csbpPhaseMatrix Sig₀ Sig₁ β t
  set N' := (2 : ℝ) •
    (csbpTransportRate Sig₀ Sig₁ β * Sig₀ * csbpTransportRate Sig₀ Sig₁ β - (β ^ 2) • Sig₀⁻¹)
  have hSigdet : IsUnit Sig.det := isUnit_iff_ne_zero.2 hSigt.det_pos.ne'
  have hCSig : C * Sig = N := by
    change N * Sig⁻¹ * Sig = N
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Sig hSigdet, Matrix.mul_one]
  have hCdotSig : C * csbpExactCovarianceDeriv Sig₀ Sig₁ β t * Sig⁻¹ =
      (1 / 2 : ℝ) • (C ^ 2) + (1 / 2 : ℝ) • ((N ^ 2) * (Sig⁻¹ ^ 2)) := by
    rw [hsymm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc C (C * Sig) Sig⁻¹, Matrix.mul_assoc C Sig Sig⁻¹,
      Matrix.mul_nonsing_inv Sig hSigdet, Matrix.mul_one, ← sq,
      ← Matrix.mul_assoc C Sig C, hCSig, smul_add]
    congr 2
    change N * (N * Sig⁻¹) * Sig⁻¹ = (N ^ 2) * (Sig⁻¹ ^ 2)
    simp only [sq, Matrix.mul_assoc]
  have hN' : N' * Sig⁻¹ = N' * Sig * (Sig⁻¹ ^ 2) := by
    rw [sq, ← Matrix.mul_assoc (N' * Sig), Matrix.mul_assoc N' Sig Sig⁻¹,
      Matrix.mul_nonsing_inv Sig hSigdet, Matrix.mul_one]
  calc csbpPhaseMatrixDeriv Sig₀ Sig₁ β t + (1 / 2 : ℝ) • (C ^ 2)
      = N' * Sig⁻¹ - (1 / 2 : ℝ) • ((N ^ 2) * (Sig⁻¹ ^ 2)) := by
        rw [csbpPhaseMatrixDeriv_def, hCdotSig]; abel
    _ = (N' * Sig - (1 / 2 : ℝ) • (N ^ 2)) * (Sig⁻¹ ^ 2) := by
        rw [hN', Matrix.sub_mul, Matrix.smul_mul (1 / 2 : ℝ)]
    _ = -(2 * β ^ 2 : ℝ) • (Sig⁻¹ ^ 2) := by
        rw [csbpRiccatiNumerator_riccati_identity Sig₁ β t hSig₀, Matrix.smul_mul, Matrix.one_mul]

/-- `csbpTransportFactor Sig₀ Sig₁ β` has constant time derivative `csbpTransportRate Sig₀ Sig₁ β`.
-/
theorem hasDerivAt_csbpTransportFactor (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    HasDerivAt (csbpTransportFactor Sig₀ Sig₁ β) (csbpTransportRate Sig₀ Sig₁ β) t := by
  have hfun : csbpTransportFactor Sig₀ Sig₁ β =
      fun s : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ) + s • csbpTransportRate Sig₀ Sig₁ β :=
    funext fun s => csbpTransportFactor_def Sig₀ Sig₁ β s
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => s • csbpTransportRate Sig₀ Sig₁ β)
      (csbpTransportRate Sig₀ Sig₁ β) t :=
    ((hasDerivAt_id' t).smul_const (csbpTransportRate Sig₀ Sig₁ β)).congr_deriv (one_smul ℝ _)
  exact h1.const_add (1 : Matrix (Fin d) (Fin d) ℝ)

/-- `classicalSBPExactCovariance Sig₀ Sig₁ β` has time derivative
`csbpExactCovarianceDeriv Sig₀ Sig₁ β t`. -/
theorem hasDerivAt_classicalSBPExactCovariance {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    HasDerivAt (classicalSBPExactCovariance Sig₀ Sig₁ β)
      (csbpExactCovarianceDeriv Sig₀ Sig₁ β t) t := by
  have hSig₀Symm : Sig₀.IsSymm := Matrix.isHermitian_iff_isSymm.1 hSig₀.isHermitian
  have hfun : classicalSBPExactCovariance Sig₀ Sig₁ β = fun s =>
      csbpTransportFactor Sig₀ Sig₁ β s * Sig₀ * csbpTransportFactor Sig₀ Sig₁ β s -
        (s ^ 2 * β ^ 2) • Sig₀⁻¹ :=
    funext fun s => classicalSBPExactCovariance_eq_transportFactor Sig₁ β s hSig₀
  rw [hfun]
  set D := csbpTransportRate Sig₀ Sig₁ β
  set A := csbpTransportFactor Sig₀ Sig₁ β
  have hA : HasDerivAt A D t := hasDerivAt_csbpTransportFactor Sig₀ Sig₁ β t
  have hASig : HasDerivAt (fun s => A s * Sig₀) (D * Sig₀) t :=
    (hA.fun_mul (hasDerivAt_const t Sig₀)).congr_deriv (by simp)
  have hASigA : HasDerivAt (fun s => A s * Sig₀ * A s) (D * Sig₀ * A t + A t * Sig₀ * D) t :=
    hASig.fun_mul hA
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2 * β ^ 2) (2 * t * β ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by push_cast; ring)
    exact (h1.mul_const (β ^ 2)).congr_deriv (by ring)
  have hrem : HasDerivAt (fun s => (s ^ 2 * β ^ 2) • Sig₀⁻¹) ((2 * t * β ^ 2) • Sig₀⁻¹) t :=
    hsq.smul_const Sig₀⁻¹
  refine (hASigA.sub hrem).congr_deriv ?_
  rw [csbpExactCovarianceDeriv_def, transpose_csbpRiccatiNumerator Sig₁ β t hSig₀Symm,
    csbpRiccatiNumerator_def]
  ext i j; simp; ring

/-- `csbpRiccatiNumerator Sig₀ Sig₁ β` has constant time derivative
`2 • (csbpTransportRate Sig₀ Sig₁ β * Sig₀ * csbpTransportRate Sig₀ Sig₁ β - (β ^ 2) • Sig₀⁻¹)`.
-/
theorem hasDerivAt_csbpRiccatiNumerator (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    HasDerivAt (csbpRiccatiNumerator Sig₀ Sig₁ β)
      ((2 : ℝ) • (csbpTransportRate Sig₀ Sig₁ β * Sig₀ * csbpTransportRate Sig₀ Sig₁ β -
        (β ^ 2) • Sig₀⁻¹)) t := by
  have hfun : csbpRiccatiNumerator Sig₀ Sig₁ β = fun s : ℝ =>
      (2 : ℝ) • (csbpTransportRate Sig₀ Sig₁ β * Sig₀ * csbpTransportFactor Sig₀ Sig₁ β s -
        (β ^ 2 * s) • Sig₀⁻¹) :=
    funext fun s => csbpRiccatiNumerator_def Sig₀ Sig₁ β s
  rw [hfun]
  set D := csbpTransportRate Sig₀ Sig₁ β
  set A := csbpTransportFactor Sig₀ Sig₁ β
  have hA : HasDerivAt A D t := hasDerivAt_csbpTransportFactor Sig₀ Sig₁ β t
  have h1 : HasDerivAt (fun s => D * Sig₀ * A s) (D * Sig₀ * D) t :=
    ((hasDerivAt_const t (D * Sig₀)).fun_mul hA).congr_deriv (by simp)
  have hlin : HasDerivAt (fun s : ℝ => β ^ 2 * s) (β ^ 2) t :=
    ((hasDerivAt_id' t).const_mul (β ^ 2)).congr_deriv (mul_one (β ^ 2))
  have h2 : HasDerivAt (fun s => (β ^ 2 * s) • Sig₀⁻¹) ((β ^ 2) • Sig₀⁻¹) t :=
    hlin.smul_const Sig₀⁻¹
  exact (h1.sub h2).const_smul (2 : ℝ)

private theorem hasDerivAt_realMatrix_inv
    {F : ℝ → Matrix (Fin d) (Fin d) ℝ} {F' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hF : HasDerivAt F F' t) (hdet : (F t).det ≠ 0) :
    HasDerivAt (fun s => (F s)⁻¹) (-(F t)⁻¹ * F' * (F t)⁻¹) t := by
  have hUnit : IsUnit (F t).det := isUnit_iff_ne_zero.2 hdet
  have hFdiff : ∀ i j, DifferentiableAt ℝ (fun s => F s i j) t := fun i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 hF.differentiableAt i) j
  have hdetDiff : DifferentiableAt ℝ (fun s => (F s).det) t :=
    (Matrix.differentiable_det (F t)).comp t hF.differentiableAt
  have hinvDiff : DifferentiableAt ℝ (fun s => (F s)⁻¹) t := by
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    have heq : (fun s => (F s)⁻¹ i j) = fun s => ((F s).det)⁻¹ * (F s).adjugate i j := by
      funext s; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdetDiff.inv hdet).mul (Matrix.differentiableAt_adjugate_apply F t hFdiff i j)
  have hev : (fun s => F s * (F s)⁻¹) =ᶠ[𝓝 t] fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) := by
    filter_upwards [hdetDiff.continuousAt.eventually_ne hdet] with s hs
    exact Matrix.mul_nonsing_inv (F s) (isUnit_iff_ne_zero.2 hs)
  have heq0 : F' * (F t)⁻¹ + F t * deriv (fun s => (F s)⁻¹) t = 0 :=
    (hF.fun_mul hinvDiff.hasDerivAt).unique
      ((hasDerivAt_const t (1 : Matrix (Fin d) (Fin d) ℝ)).congr_of_eventuallyEq hev)
  have hderiv : deriv (fun s => (F s)⁻¹) t = -(F t)⁻¹ * F' * (F t)⁻¹ := by
    have hmul := eq_neg_of_add_eq_zero_right heq0
    rw [← Matrix.one_mul (deriv (fun s => (F s)⁻¹) t), ← Matrix.nonsing_inv_mul (F t) hUnit,
      Matrix.mul_assoc, hmul, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  exact hderiv ▸ hinvDiff.hasDerivAt

/-- `csbpPhaseMatrix Sig₀ Sig₁ β` has time derivative `csbpPhaseMatrixDeriv Sig₀ Sig₁ β t` at any
`t` where `classicalSBPExactCovariance Sig₀ Sig₁ β t` is positive definite. -/
theorem hasDerivAt_csbpPhaseMatrix {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (classicalSBPExactCovariance Sig₀ Sig₁ β t).PosDef) :
    HasDerivAt (csbpPhaseMatrix Sig₀ Sig₁ β) (csbpPhaseMatrixDeriv Sig₀ Sig₁ β t) t := by
  have hfun : csbpPhaseMatrix Sig₀ Sig₁ β =
      fun s : ℝ => csbpRiccatiNumerator Sig₀ Sig₁ β s *
        (classicalSBPExactCovariance Sig₀ Sig₁ β s)⁻¹ :=
    funext fun s => csbpPhaseMatrix_def Sig₀ Sig₁ β s
  rw [hfun]
  have hN := hasDerivAt_csbpRiccatiNumerator Sig₀ Sig₁ β t
  have hSig := hasDerivAt_classicalSBPExactCovariance Sig₁ β t hSig₀
  have hSiginv := hasDerivAt_realMatrix_inv hSig hSigt.det_pos.ne'
  refine (hN.fun_mul hSiginv).congr_deriv ?_
  rw [csbpPhaseMatrixDeriv_def, csbpPhaseMatrix]
  simp only [Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]

/-- **General Table 1 Classical SBP Riccati ODE verification**: for arbitrary positive-definite
endpoint covariances `Sig₀, Sig₁`, any diffusivity `β : ℝ`, and any `t ∈ [0, 1]`,
`classicalSBPExactCovariance Sig₀ Sig₁ β t` is positive definite and `csbpPhaseMatrix Sig₀ Sig₁ β`
is symmetric and satisfies both the symmetric continuity equation and the Classical SBP Riccati ODE
`dotC + (1 / 2) • C ^ 2 = -(2 * β ^ 2) • Sig⁻¹ ^ 2`. -/
theorem classicalSBPExactCovariance_satisfies_classicalRiccati
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let C := csbpPhaseMatrix Sig₀ Sig₁ β
    (classicalSBPExactCovariance Sig₀ Sig₁ β t).PosDef ∧
      (C t).IsSymm ∧
      HasDerivAt (classicalSBPExactCovariance Sig₀ Sig₁ β)
        ((1 / 2 : ℝ) • (C t * classicalSBPExactCovariance Sig₀ Sig₁ β t +
          classicalSBPExactCovariance Sig₀ Sig₁ β t * C t)) t ∧
      ∃ dotC : Matrix (Fin d) (Fin d) ℝ, HasDerivAt C dotC t ∧
        dotC + (1 / 2 : ℝ) • (C t ^ 2) =
          -(2 * β ^ 2 : ℝ) • ((classicalSBPExactCovariance Sig₀ Sig₁ β t)⁻¹ ^ 2) := by
  intro C
  have hSigt := posDef_classicalSBPExactCovariance (β := β) hSig₀ hSig₁ ht
  refine ⟨hSigt, isSymm_csbpPhaseMatrix hSig₀ hSigt, ?_,
    csbpPhaseMatrixDeriv Sig₀ Sig₁ β t, hasDerivAt_csbpPhaseMatrix hSig₀ hSigt,
    csbpPhaseMatrix_satisfies_classicalRiccati hSig₀ hSigt⟩
  exact (hasDerivAt_classicalSBPExactCovariance Sig₁ β t hSig₀).congr_deriv
    (csbpExactCovarianceDeriv_eq_symm_continuity hSig₀ hSigt)

/-- Benamou–Brenier optimal transport phase matrix `C_OT(t) = csbpPhaseMatrix Sig₀ Sig₁ 0 t`. -/
def benamouBrenierPhaseMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  csbpPhaseMatrix Sig₀ Sig₁ 0 t
theorem benamouBrenierPhaseMatrix_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    benamouBrenierPhaseMatrix Sig₀ Sig₁ t = csbpPhaseMatrix Sig₀ Sig₁ 0 t := by rfl

/-- **General Benamou–Brenier optimal transport Riccati ODE verification**: for arbitrary
positive-definite endpoint covariances `Sig₀, Sig₁` and any `t ∈ [0, 1]`,
`benamouBrenierCovariance Sig₀ Sig₁ t` is positive definite and
`benamouBrenierPhaseMatrix Sig₀ Sig₁` is symmetric and satisfies both the symmetric continuity
equation and the Hamilton–Jacobi Riccati ODE `dotC + (1 / 2) • C ^ 2 = 0`. -/
theorem benamouBrenierCovariance_satisfies_otRiccati
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let C := benamouBrenierPhaseMatrix Sig₀ Sig₁
    (benamouBrenierCovariance Sig₀ Sig₁ t).PosDef ∧
      (C t).IsSymm ∧
      HasDerivAt (benamouBrenierCovariance Sig₀ Sig₁)
        ((1 / 2 : ℝ) • (C t * benamouBrenierCovariance Sig₀ Sig₁ t +
          benamouBrenierCovariance Sig₀ Sig₁ t * C t)) t ∧
      ∃ dotC : Matrix (Fin d) (Fin d) ℝ, HasDerivAt C dotC t ∧
        dotC + (1 / 2 : ℝ) • (C t ^ 2) = 0 := by
  intro C
  have hfun : classicalSBPExactCovariance Sig₀ Sig₁ 0 = benamouBrenierCovariance Sig₀ Sig₁ :=
    funext fun s => classicalSBPExactCovariance_beta_zero Sig₀ Sig₁ s
  have hC : csbpPhaseMatrix Sig₀ Sig₁ 0 = C :=
    funext fun s => (benamouBrenierPhaseMatrix_def Sig₀ Sig₁ s).symm
  obtain ⟨hSigt, hSymm, hCont, dotC, hCderiv, hRic⟩ :=
    classicalSBPExactCovariance_satisfies_classicalRiccati (β := 0) hSig₀ hSig₁ ht
  rw [hfun] at hSigt hCont hRic
  rw [hC] at hSymm hCont hCderiv hRic
  refine ⟨hSigt, hSymm, hCont, dotC, hCderiv, ?_⟩
  simpa using hRic

/-! ### Part 5: Appendix B Commuting Covariance Specialization -/

/-- If `A` and `B` commute, then `CFC.sqrt A` commutes with `B`. -/
theorem commute_cfcSqrt_left {A B : Matrix (Fin d) (Fin d) ℝ} (hComm : Commute A B) :
    Commute (CFC.sqrt A) B :=
  hComm.cfcₙ_nnreal NNReal.sqrt
/-- If `A` and `B` commute, then `A` commutes with `CFC.sqrt B`. -/
theorem commute_cfcSqrt_right {A B : Matrix (Fin d) (Fin d) ℝ} (hComm : Commute A B) :
    Commute A (CFC.sqrt B) :=
  (hComm.symm.cfcₙ_nnreal NNReal.sqrt).symm
/-- If `A` and `B` commute, then `CFC.sqrt A` and `CFC.sqrt B` commute. -/
theorem commute_cfcSqrt_cfcSqrt {A B : Matrix (Fin d) (Fin d) ℝ} (hComm : Commute A B) :
    Commute (CFC.sqrt A) (CFC.sqrt B) :=
  (commute_cfcSqrt_right hComm).cfcₙ_nnreal NNReal.sqrt

/-- For commuting positive-semidefinite matrices `A` and `B`,
`CFC.sqrt (A * B) = CFC.sqrt A * CFC.sqrt B`. -/
theorem cfcSqrt_mul_of_commute {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hComm : Commute A B) :
    CFC.sqrt (A * B) = CFC.sqrt A * CFC.sqrt B := by
  have hS : Commute (CFC.sqrt A) (CFC.sqrt B) := commute_cfcSqrt_cfcSqrt hComm
  have hU : Commute (CFC.sqrt A) (CFC.sqrt (CFC.sqrt B)) := commute_cfcSqrt_right hS
  have hU_symm : (CFC.sqrt (CFC.sqrt B))ᴴ = CFC.sqrt (CFC.sqrt B) :=
    (posSemidef_cfcSqrt (CFC.sqrt B)).isHermitian.eq
  have hUU : CFC.sqrt (CFC.sqrt B) * CFC.sqrt (CFC.sqrt B) = CFC.sqrt B :=
    CFC.sqrt_mul_sqrt_self (CFC.sqrt B) (posSemidef_cfcSqrt B).nonneg
  have hSAB_psd : (CFC.sqrt A * CFC.sqrt B).PosSemidef := by
    have heq : CFC.sqrt A * CFC.sqrt B =
        (CFC.sqrt (CFC.sqrt B))ᴴ * CFC.sqrt A * CFC.sqrt (CFC.sqrt B) := by
      rw [hU_symm, hU.symm.eq, Matrix.mul_assoc, hUU]
    rw [heq]
    exact (posSemidef_cfcSqrt A).conjTranspose_mul_mul_same (CFC.sqrt (CFC.sqrt B))
  have hsq_eq : (CFC.sqrt A * CFC.sqrt B) * (CFC.sqrt A * CFC.sqrt B) = A * B := by
    calc (CFC.sqrt A * CFC.sqrt B) * (CFC.sqrt A * CFC.sqrt B)
        = CFC.sqrt A * (CFC.sqrt B * CFC.sqrt A) * CFC.sqrt B := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt A * (CFC.sqrt A * CFC.sqrt B) * CFC.sqrt B := by rw [← hS.eq]
      _ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt B * CFC.sqrt B) := by simp only [Matrix.mul_assoc]
      _ = A * B := by
          rw [CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have hAB_psd : (A * B).PosSemidef := by
    have heq : A * B = (CFC.sqrt B)ᴴ * A * CFC.sqrt B := by
      rw [(posSemidef_cfcSqrt B).isHermitian.eq, (commute_cfcSqrt_right hComm).symm.eq,
        Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self B hB.nonneg]
    rw [heq]
    exact hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  exact (CFC.sqrt_eq_iff (A * B) (CFC.sqrt A * CFC.sqrt B)
    hAB_psd.nonneg hSAB_psd.nonneg).2 hsq_eq

/-- When `Sig₀` is positive semidefinite and commutes with `Sig₁`,
`tildeSigma01 Sig₀ Sig₁ = Sig₀ * Sig₁`. -/
theorem tildeSigma01_of_commute {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ}
    (hSig₀ : Sig₀.PosSemidef) (hComm : Commute Sig₀ Sig₁) :
    tildeSigma01 Sig₀ Sig₁ = Sig₀ * Sig₁ := by
  have hS : Commute (CFC.sqrt Sig₀) Sig₁ := commute_cfcSqrt_left hComm
  rw [tildeSigma01_def, Matrix.mul_assoc, ← hS.eq, ← Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self Sig₀ hSig₀.nonneg]
/-- When `Sig₀` is positive semidefinite and commutes with `Sig₁`,
`squeezingArg Sig₀ Sig₁ β = Sig₀ * Sig₁ - (β ^ 2) • 1`. -/
theorem squeezingArg_of_commute {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (β : ℝ)
    (hSig₀ : Sig₀.PosSemidef) (hComm : Commute Sig₀ Sig₁) :
    squeezingArg Sig₀ Sig₁ β = Sig₀ * Sig₁ - (β ^ 2) • 1 := by
  rw [squeezingArg_def, tildeSigma01_of_commute hSig₀ hComm]
/-- When `Sig₀` is positive semidefinite and commutes with `Sig₁`,
`squeezingMatrix Sig₀ Sig₁ β = CFC.sqrt (Sig₀ * Sig₁ - (β ^ 2) • 1)`. -/
theorem squeezingMatrix_of_commute {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (β : ℝ)
    (hSig₀ : Sig₀.PosSemidef) (hComm : Commute Sig₀ Sig₁) :
    squeezingMatrix Sig₀ Sig₁ β = CFC.sqrt (Sig₀ * Sig₁ - (β ^ 2) • 1) := by
  rw [squeezingMatrix_def, squeezingArg_of_commute β hSig₀ hComm]
/-- When `Sig₀` is positive semidefinite and commutes with `Sig₁`,
`csbpSqueezingArg Sig₀ Sig₁ β = Sig₀ * Sig₁ + (β ^ 2) • 1`. -/
theorem csbpSqueezingArg_of_commute {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (β : ℝ)
    (hSig₀ : Sig₀.PosSemidef) (hComm : Commute Sig₀ Sig₁) :
    csbpSqueezingArg Sig₀ Sig₁ β = Sig₀ * Sig₁ + (β ^ 2) • 1 := by
  rw [csbpSqueezingArg_def, tildeSigma01_of_commute hSig₀ hComm]
/-- When `Sig₀` is positive semidefinite and commutes with `Sig₁`,
`csbpSqueezingMatrix Sig₀ Sig₁ β = CFC.sqrt (Sig₀ * Sig₁ + (β ^ 2) • 1)`. -/
theorem csbpSqueezingMatrix_of_commute {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (β : ℝ)
    (hSig₀ : Sig₀.PosSemidef) (hComm : Commute Sig₀ Sig₁) :
    csbpSqueezingMatrix Sig₀ Sig₁ β = CFC.sqrt (Sig₀ * Sig₁ + (β ^ 2) • 1) := by
  rw [csbpSqueezingMatrix_def, csbpSqueezingArg_of_commute β hSig₀ hComm]

private theorem commute_inv_left {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) (hComm : Commute A B) : Commute A⁻¹ B := by
  rw [commute_iff_eq]
  calc A⁻¹ * B = A⁻¹ * B * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = A⁻¹ * (B * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (A * B) * A⁻¹ := by rw [hComm.eq]
    _ = (A⁻¹ * A) * B * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

private theorem inv_cfcSqrt_conj_sq_of_commute {Sig₀ M : Matrix (Fin d) (Fin d) ℝ} (t : ℝ)
    (hSig₀ : Sig₀.PosDef) (hM : M.PosSemidef) (hCommM : Commute M Sig₀) :
    (CFC.sqrt Sig₀)⁻¹ * (((1 - t) • Sig₀ + t • CFC.sqrt M) ^ 2) * (CFC.sqrt Sig₀)⁻¹ =
      (1 - t) ^ 2 • Sig₀ + (2 * t * (1 - t)) • CFC.sqrt M + t ^ 2 • (M * Sig₀⁻¹) := by
  obtain ⟨_, _, _, _, hSinvSq, hSigR, _⟩ := cfcSqrt_inv_identities hSig₀
  set S := CFC.sqrt Sig₀
  set G := CFC.sqrt M
  set B := (1 - t) • Sig₀ + t • G
  have hGSig₀ : Commute G Sig₀ := commute_cfcSqrt_left hCommM
  have hSG : Commute S G := commute_cfcSqrt_left hGSig₀.symm
  have hSSig₀ : Commute S Sig₀ := commute_cfcSqrt_left (Commute.refl Sig₀)
  have hSB : Commute S B := (hSSig₀.smul_right (1 - t)).add_right (hSG.smul_right t)
  have hSB2 : Commute S (B ^ 2) := by
    rw [sq]; exact hSB.mul_right hSB
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.2 (posDef_cfcSqrt hSig₀).det_pos.ne'
  have hSinvB2 : S⁻¹ * (B ^ 2) = (B ^ 2) * S⁻¹ := (commute_inv_left hSdet hSB2).eq
  have hB2_exp : B ^ 2 = (1 - t) ^ 2 • (Sig₀ * Sig₀) +
      (2 * t * (1 - t)) • (G * Sig₀) + t ^ 2 • (G * G) := by
    simp only [B, sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    rw [hGSig₀.symm.eq]
    ext i j; simp; ring
  have hGG : G * G = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  calc S⁻¹ * (B ^ 2) * S⁻¹
      = (B ^ 2) * (S⁻¹ * S⁻¹) := by rw [hSinvB2, Matrix.mul_assoc]
    _ = (B ^ 2) * Sig₀⁻¹ := by rw [hSinvSq]
    _ = ((1 - t) ^ 2 • (Sig₀ * Sig₀) + (2 * t * (1 - t)) • (G * Sig₀) + t ^ 2 • M) *
          Sig₀⁻¹ := by rw [hB2_exp, hGG]
    _ = (1 - t) ^ 2 • (Sig₀ * (Sig₀ * Sig₀⁻¹)) +
          (2 * t * (1 - t)) • (G * (Sig₀ * Sig₀⁻¹)) + t ^ 2 • (M * Sig₀⁻¹) := by
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (1 - t) ^ 2 • Sig₀ + (2 * t * (1 - t)) • G + t ^ 2 • (M * Sig₀⁻¹) := by
        rw [hSigR, Matrix.mul_one, Matrix.mul_one]

/-- **Appendix B commuting specialization for Quantum SBP**: when `Sig₀` is positive definite,
`squeezingArg Sig₀ Sig₁ β` is positive semidefinite, and `Commute Sig₀ Sig₁`, the `+ t^2 β^2 Σ₀⁻¹`
remainder cancels `(β^2) I` identically, yielding
`qsbExactCovariance Sig₀ Sig₁ β t =
  (1 - t)^2 • Sig₀ + (2 * t * (1 - t)) • CFC.sqrt (Sig₀ * Sig₁ - β^2 I) + t^2 • Sig₁`. -/
theorem qsbExactCovariance_of_commute {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ} (t : ℝ)
    (hSig₀ : Sig₀.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef)
    (hComm : Commute Sig₀ Sig₁) :
    qsbExactCovariance Sig₀ Sig₁ β t =
      (1 - t) ^ 2 • Sig₀ + (2 * t * (1 - t)) • CFC.sqrt (Sig₀ * Sig₁ - (β ^ 2) • 1) +
        t ^ 2 • Sig₁ := by
  have hSig₀det : IsUnit Sig₀.det := isUnit_iff_ne_zero.2 hSig₀.det_pos.ne'
  have harg : squeezingArg Sig₀ Sig₁ β = Sig₀ * Sig₁ - (β ^ 2) • 1 :=
    squeezingArg_of_commute β hSig₀.posSemidef hComm
  have hM : (Sig₀ * Sig₁ - (β ^ 2) • 1).PosSemidef := harg ▸ hsq
  have hCommM : Commute (Sig₀ * Sig₁ - (β ^ 2) • 1) Sig₀ :=
    ((Commute.refl Sig₀).mul_left hComm.symm).sub_left ((Commute.one_left Sig₀).smul_left (β ^ 2))
  have hMinv : (Sig₀ * Sig₁ - (β ^ 2) • 1) * Sig₀⁻¹ = Sig₁ - (β ^ 2) • Sig₀⁻¹ := by
    rw [hComm.eq, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv Sig₀ hSig₀det,
      Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [qsbExactCovariance_def, squeezingMatrix_of_commute β hSig₀.posSemidef hComm,
    inv_cfcSqrt_conj_sq_of_commute t hSig₀ hM hCommM, hMinv]
  ext i j; simp; ring

/-- **Appendix B commuting specialization for Classical SBP**: when `Sig₀` is positive definite,
`Sig₁` is positive semidefinite, and `Commute Sig₀ Sig₁`, the `- t^2 β^2 Σ₀⁻¹` remainder cancels
`+(β^2) I` identically, yielding
`classicalSBPExactCovariance Sig₀ Sig₁ β t =
  (1 - t)^2 • Sig₀ + (2 * t * (1 - t)) • CFC.sqrt (Sig₀ * Sig₁ + β^2 I) + t^2 • Sig₁`. -/
theorem classicalSBPExactCovariance_of_commute {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (β t : ℝ)
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosSemidef) (hComm : Commute Sig₀ Sig₁) :
    classicalSBPExactCovariance Sig₀ Sig₁ β t =
      (1 - t) ^ 2 • Sig₀ + (2 * t * (1 - t)) • CFC.sqrt (Sig₀ * Sig₁ + (β ^ 2) • 1) +
        t ^ 2 • Sig₁ := by
  have hSig₀det : IsUnit Sig₀.det := isUnit_iff_ne_zero.2 hSig₀.det_pos.ne'
  have harg : csbpSqueezingArg Sig₀ Sig₁ β = Sig₀ * Sig₁ + (β ^ 2) • 1 :=
    csbpSqueezingArg_of_commute β hSig₀.posSemidef hComm
  have hM : (Sig₀ * Sig₁ + (β ^ 2) • 1).PosSemidef :=
    harg ▸ posSemidef_csbpSqueezingArg hSig₁ β
  have hCommM : Commute (Sig₀ * Sig₁ + (β ^ 2) • 1) Sig₀ :=
    ((Commute.refl Sig₀).mul_left hComm.symm).add_left ((Commute.one_left Sig₀).smul_left (β ^ 2))
  have hMinv : (Sig₀ * Sig₁ + (β ^ 2) • 1) * Sig₀⁻¹ = Sig₁ + (β ^ 2) • Sig₀⁻¹ := by
    rw [hComm.eq, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv Sig₀ hSig₀det,
      Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [classicalSBPExactCovariance_def, ← csbpSqueezingArg_def,
    ← csbpSqueezingMatrix_def, csbpSqueezingMatrix_of_commute β hSig₀.posSemidef hComm,
    inv_cfcSqrt_conj_sq_of_commute t hSig₀ hM hCommM, hMinv]
  ext i j; simp; ring

/-- Commuting specialization for Benamou–Brenier optimal transport covariance:
`benamouBrenierCovariance Sig₀ Sig₁ t =
  (1 - t)^2 • Sig₀ + (2 * t * (1 - t)) • (CFC.sqrt Sig₀ * CFC.sqrt Sig₁) + t^2 • Sig₁`. -/
theorem benamouBrenierCovariance_of_commute {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (t : ℝ)
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosSemidef) (hComm : Commute Sig₀ Sig₁) :
    benamouBrenierCovariance Sig₀ Sig₁ t =
      (1 - t) ^ 2 • Sig₀ + (2 * t * (1 - t)) • (CFC.sqrt Sig₀ * CFC.sqrt Sig₁) +
        t ^ 2 • Sig₁ := by
  rw [← classicalSBPExactCovariance_beta_zero,
    classicalSBPExactCovariance_of_commute 0 t hSig₀ hSig₁ hComm,
    zero_pow two_ne_zero, zero_smul, add_zero,
    cfcSqrt_mul_of_commute hSig₀.posSemidef hSig₁ hComm]

/-- McCann square-root interpolation form of `benamouBrenierCovariance` for commuting
covariances:
`benamouBrenierCovariance Sig₀ Sig₁ t = ((1 - t) • CFC.sqrt Sig₀ + t • CFC.sqrt Sig₁) ^ 2`. -/
theorem benamouBrenierCovariance_of_commute_eq_sq {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (t : ℝ)
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosSemidef) (hComm : Commute Sig₀ Sig₁) :
    benamouBrenierCovariance Sig₀ Sig₁ t =
      ((1 - t) • CFC.sqrt Sig₀ + t • CFC.sqrt Sig₁) ^ 2 := by
  have hS : Commute (CFC.sqrt Sig₀) (CFC.sqrt Sig₁) := commute_cfcSqrt_cfcSqrt hComm
  rw [benamouBrenierCovariance_of_commute t hSig₀ hSig₁ hComm,
    sq ((1 - t) • CFC.sqrt Sig₀ + t • CFC.sqrt Sig₁)]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  rw [CFC.sqrt_mul_sqrt_self Sig₀ hSig₀.posSemidef.nonneg,
    CFC.sqrt_mul_sqrt_self Sig₁ hSig₁.nonneg, hS.symm.eq]
  ext i j; simp; ring

/-- Commuting specialization for the complex boundary operator `omegaMatrix`:
`omegaMatrix Sig₀ Sig₁ β =
  toComplexMatrix (CFC.sqrt (Sig₀ * Sig₁ - β^2 I) * Sig₀⁻¹) + (β * I) • toComplexMatrix Sig₀⁻¹`. -/
theorem omegaMatrix_of_commute {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (β : ℝ)
    (hSig₀ : Sig₀.PosDef) (hComm : Commute Sig₀ Sig₁) :
    omegaMatrix Sig₀ Sig₁ β =
      toComplexMatrix (CFC.sqrt (Sig₀ * Sig₁ - (β ^ 2) • 1) * Sig₀⁻¹) +
        (β * Complex.I) • toComplexMatrix Sig₀⁻¹ := by
  obtain ⟨_, _, _, _, hSinvSq, _, _⟩ := cfcSqrt_inv_identities hSig₀
  set S := CFC.sqrt Sig₀
  set G := CFC.sqrt (Sig₀ * Sig₁ - (β ^ 2) • 1)
  have hCommM : Commute (Sig₀ * Sig₁ - (β ^ 2) • 1) Sig₀ :=
    ((Commute.refl Sig₀).mul_left hComm.symm).sub_left ((Commute.one_left Sig₀).smul_left (β ^ 2))
  have hSG : Commute S G := commute_cfcSqrt_left (commute_cfcSqrt_left hCommM).symm
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.2 (posDef_cfcSqrt hSig₀).det_pos.ne'
  have hSinvG : S⁻¹ * G = G * S⁻¹ := (commute_inv_left hSdet hSG).eq
  rw [omegaMatrix_def, squeezingMatrix_of_commute β hSig₀.posSemidef hComm]
  change toComplexMatrix (S⁻¹ * G * S⁻¹) + (β * Complex.I) • toComplexMatrix Sig₀⁻¹ =
    toComplexMatrix (G * Sig₀⁻¹) + (β * Complex.I) • toComplexMatrix Sig₀⁻¹
  rw [hSinvG, Matrix.mul_assoc, hSinvSq]

end Papers.arxiv_2509_25980
