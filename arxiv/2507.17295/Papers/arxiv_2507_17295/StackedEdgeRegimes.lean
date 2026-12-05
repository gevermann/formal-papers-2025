module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.StackedEdgeTheory

import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Normed

/-!
# Stacked-QSH Edge Coupling Regimes: Unitarity, Intermediate Amplification Dome, and Suppression

This module formalizes the three coupling regimes of the effective four-component stacked-QSH edge
theory (`stackedEdgeProp`, `stackedEdgeMonodromy`, `stackedEdgeReducedMonodromy`) under standard
Lean axioms:

1. **Decoupled and Hermitian limits ($\kappa = 0$ and $\nu' = 0$)**:
   - Unitarity and unit-modulus eigenvalues at $\kappa = 0$ (`isHermitian_stackedEdgeUpperHam_zero`,
     `isHermitian_stackedEdgeLowerHam_zero`, `stackedEdgeProp_zero_kappa_mem_unitaryGroup`,
     `stackedEdgeMonodromy_zero_kappa_mem_unitaryGroup`,
     `norm_eigenvalue_stackedEdgeMonodromy_zero_kappa`).
   - Exact skin-effect cancellation at $\nu' = 0$ (`stackedEdgeMonodromy_zero_nu_eq`,
     `stackedEdgeMonodromy_zero_nu_mem_unitaryGroup`,
     `norm_eigenvalue_stackedEdgeMonodromy_zero_nu`).
2. **Intermediate-coupling exponential amplification dome ($0 < |\nu'| < |\kappa v|$)**:
   - Closed-form reduced trace `trace_stackedEdgeReducedMonodromy_intermediate`,
     amplified eigenmode construction `exists_amplified_mode_stackedEdgeMonodromy_intermediate`,
     unconditional period-threshold theorem
     `exists_eventually_amplified_stackedEdgeMonodromy_intermediate`, and Supplemental Material
     Section S3 bridge `real_chern_layer_stackedEdge_amplification`.
3. **Strong-coupling suppression ($|\kappa v| < |\nu'|$)**:
   - Closed-form reduced trace `trace_stackedEdgeReducedMonodromy_strong`, unit-modulus stability
     window `norm_eigenvalue_eq_one_stackedEdgeMonodromy_strong_window`, uniform eigenvalue modulus
     bounds `norm_eigenvalue_bounds_stackedEdgeMonodromy_strong`, and asymptotic vanishing of the
     Floquet growth rate `tendsto_growthRate_upperBound_strong_coupling_zero`.

## Source correspondence

* `arxiv_v3.tex`:
  * Fig. 2(b) & Fig. 3(a1): `stackedEdgeMonodromy_zero_nu_mem_unitaryGroup`,
    `exists_amplified_mode_stackedEdgeMonodromy_intermediate`,
    `exists_eventually_amplified_stackedEdgeMonodromy_intermediate`.
  * Fig. 4(a2): `norm_eigenvalue_bounds_stackedEdgeMonodromy_strong`,
    `tendsto_growthRate_upperBound_strong_coupling_zero`.
  * Supplemental Material Section S3 (lines 1250–1273):
    `real_chern_layer_stackedEdge_amplification`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix

section CouplingRegimes

/-- In the Hermitian limit ($\kappa = 0$), `stackedEdgeUpperHam ky v 0 μ' ν'` is Hermitian. -/
theorem isHermitian_stackedEdgeUpperHam_zero (ky v μ' ν' : ℝ) :
    (stackedEdgeUpperHam ky v 0 μ' ν').IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- In the Hermitian limit ($\kappa = 0$), `stackedEdgeLowerHam ky v 0 μ' ν'` is Hermitian. -/
theorem isHermitian_stackedEdgeLowerHam_zero (ky v μ' ν' : ℝ) :
    (stackedEdgeLowerHam ky v 0 μ' ν').IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- **Hermitian limit ($\kappa = 0$)**: `stackedEdgeProp ky v 0 μ' ν' T t` is unitary. -/
theorem stackedEdgeProp_zero_kappa_mem_unitaryGroup (ky v μ' ν' T t : ℝ) :
    stackedEdgeProp ky v 0 μ' ν' T t ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [stackedEdgeProp_def]
  exact Matrix.twoStepFloquetProp_mem_unitaryGroup
    (isHermitian_stackedEdgeUpperHam_zero ky v μ' ν')
    (isHermitian_stackedEdgeLowerHam_zero ky v μ' ν') T t

/-- **Hermitian limit ($\kappa = 0$)**: `stackedEdgeMonodromy ky v 0 μ' ν' T` is unitary. -/
theorem stackedEdgeMonodromy_zero_kappa_mem_unitaryGroup (ky v μ' ν' T : ℝ) :
    stackedEdgeMonodromy ky v 0 μ' ν' T ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [stackedEdgeMonodromy_def]
  exact Matrix.twoStepFloquetMonodromy_mem_unitaryGroup
    (isHermitian_stackedEdgeUpperHam_zero ky v μ' ν')
    (isHermitian_stackedEdgeLowerHam_zero ky v μ' ν') T

/-- Every eigenvalue of `stackedEdgeMonodromy ky v 0 μ' ν' T` has unit modulus. -/
theorem norm_eigenvalue_stackedEdgeMonodromy_zero_kappa (ky v μ' ν' T : ℝ)
    {φ : Fin 4 → ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : stackedEdgeMonodromy ky v 0 μ' ν' T *ᵥ φ = μ • φ) : ‖μ‖ = 1 :=
  Matrix.norm_eigenvalue_eq_one_of_mem_unitaryGroup
    (stackedEdgeMonodromy_zero_kappa_mem_unitaryGroup ky v μ' ν' T) hφ heig

/-- **Exact skin-effect cancellation at $\nu' = 0$**:
`stackedEdgeMonodromy ky v κ μ' 0 T = stackedEdgeMonodromy ky v 0 μ' 0 T` for all parameters. -/
theorem stackedEdgeMonodromy_zero_nu_eq (ky v κ μ' T : ℝ) :
    stackedEdgeMonodromy ky v κ μ' 0 T = stackedEdgeMonodromy ky v 0 μ' 0 T := by
  rw [stackedEdgeMonodromy_def, stackedEdgeMonodromy_def, Matrix.twoStepFloquetMonodromy_def,
    Matrix.twoStepFloquetMonodromy_def]
  let τ : ℂ := (T : ℂ) / 2
  let Z : Matrix (Fin 4) (Fin 4) ℂ := (-(κ : ℂ) * v * τ) • Matrix.diagonal ![1, 1, -1, -1]
  have hu : (-Complex.I * τ) • stackedEdgeUpperHam ky v κ μ' 0 =
      Z + (-Complex.I * τ) • stackedEdgeUpperHam ky v 0 μ' 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hl : (-Complex.I * τ) • stackedEdgeLowerHam ky v κ μ' 0 =
      (-Complex.I * τ) • stackedEdgeLowerHam ky v 0 μ' 0 + (-Z) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hcu : Commute Z ((-Complex.I * τ) • stackedEdgeUpperHam ky v 0 μ' 0) := by
    change Z * _ = _ * Z
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Matrix.diagonal_apply] <;> ring
  have hcl : Commute ((-Complex.I * τ) • stackedEdgeLowerHam ky v 0 μ' 0) (-Z) := by
    change _ * (-Z) = (-Z) * _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Matrix.diagonal_apply] <;> ring
  change NormedSpace.exp ((-Complex.I * τ) • stackedEdgeLowerHam ky v κ μ' 0) *
      NormedSpace.exp ((-Complex.I * τ) • stackedEdgeUpperHam ky v κ μ' 0) =
    NormedSpace.exp ((-Complex.I * τ) • stackedEdgeLowerHam ky v 0 μ' 0) *
      NormedSpace.exp ((-Complex.I * τ) • stackedEdgeUpperHam ky v 0 μ' 0)
  rw [hu, hl, Matrix.exp_add_of_commute _ _ hcu, Matrix.exp_add_of_commute _ _ hcl,
    Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp (-Z)) (NormedSpace.exp Z),
    Matrix.exp_neg_mul_exp, Matrix.one_mul]

/-- **Zero anti-parallel coupling ($\nu' = 0$, Fig. 2(b) & Fig. 3(a1))**:
`stackedEdgeMonodromy ky v κ μ' 0 T` lies in $\mathrm{U}(4)$ even if $\kappa, \mu' \ne 0$. -/
theorem stackedEdgeMonodromy_zero_nu_mem_unitaryGroup (ky v κ μ' T : ℝ) :
    stackedEdgeMonodromy ky v κ μ' 0 T ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [stackedEdgeMonodromy_zero_nu_eq]
  exact stackedEdgeMonodromy_zero_kappa_mem_unitaryGroup ky v μ' 0 T

/-- At $\nu' = 0$, every eigenvalue of `stackedEdgeMonodromy ky v κ μ' 0 T` has $\|\mu\| = 1$. -/
theorem norm_eigenvalue_stackedEdgeMonodromy_zero_nu (ky v κ μ' T : ℝ)
    {φ : Fin 4 → ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : stackedEdgeMonodromy ky v κ μ' 0 T *ᵥ φ = μ • φ) : ‖μ‖ = 1 :=
  Matrix.norm_eigenvalue_eq_one_of_mem_unitaryGroup
    (stackedEdgeMonodromy_zero_nu_mem_unitaryGroup ky v κ μ' T) hφ heig

/-- **Closed-form reduced trace in the intermediate-coupling regime ($|\nu'| < |\kappa v|$)**. -/
theorem trace_stackedEdgeReducedMonodromy_intermediate {v κ ν' : ℝ}
    (hν : |ν'| < |κ * v|) (T : ℝ) :
    (stackedEdgeReducedMonodromy v κ ν' T).trace =
      ((2 * (1 - 2 * ν' ^ 2 / ((κ * v) ^ 2 - ν' ^ 2) *
        Real.sinh (Real.sqrt ((κ * v) ^ 2 - ν' ^ 2) * T / 2) ^ 2) : ℝ) : ℂ) := by
  set η : ℝ := Real.sqrt ((κ * v) ^ 2 - ν' ^ 2)
  have hdiff_pos : 0 < (κ * v) ^ 2 - ν' ^ 2 := sub_pos.mpr (sq_lt_sq.mpr hν)
  have hη_ne : η ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdiff_pos)
  have hη_sq : η ^ 2 = (κ * v) ^ 2 - ν' ^ 2 := Real.sq_sqrt (le_of_lt hdiff_pos)
  have hη_sqC : (η : ℂ) ^ 2 = (κ : ℂ) ^ 2 * v ^ 2 - ν' ^ 2 := by
    exact_mod_cast (by linear_combination hη_sq : η ^ 2 = κ ^ 2 * v ^ 2 - ν' ^ 2)
  have hω_ne : ((η : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hη_ne) Complex.I_ne_zero
  have hω1 : ((η : ℂ) * Complex.I) ^ 2 = (ν' : ℂ) ^ 2 + 0 ^ 2 + (-Complex.I * κ * v) ^ 2 := by
    rw [show ((η : ℂ) * Complex.I) ^ 2 = (η : ℂ) ^ 2 * (Complex.I * Complex.I) by ring,
      show (-Complex.I * (κ : ℂ) * v) ^ 2 = (Complex.I * Complex.I) * (κ : ℂ) ^ 2 * v ^ 2 by ring,
      Complex.I_mul_I, hη_sqC]
    ring
  have hω2 : ((η : ℂ) * Complex.I) ^ 2 = (ν' : ℂ) ^ 2 + 0 ^ 2 + (Complex.I * κ * v) ^ 2 := by
    rw [show ((η : ℂ) * Complex.I) ^ 2 = (η : ℂ) ^ 2 * (Complex.I * Complex.I) by ring,
      show (Complex.I * (κ : ℂ) * v) ^ 2 = (Complex.I * Complex.I) * (κ : ℂ) ^ 2 * v ^ 2 by ring,
      Complex.I_mul_I, hη_sqC]
    ring
  rw [stackedEdgeReducedMonodromy_def, stackedEdgeReducedUpper_def, stackedEdgeReducedLower_def,
    QuantumInformation.trace_twoStepFloquetMonodromy_pauliVecMat T (ν' : ℂ) 0 (-Complex.I * κ * v)
      (ν' : ℂ) 0 (Complex.I * κ * v) ((η : ℂ) * Complex.I) ((η : ℂ) * Complex.I) hω1 hω2,
    QuantumInformation.pauliCos_eq_cos, QuantumInformation.pauliSinc_of_ne_zero hω_ne,
    show ((η : ℂ) * Complex.I) * ((T : ℂ) / 2) = ((η * T / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    mul_div_mul_right _ _ Complex.I_ne_zero,
    show (ν' : ℂ) * ν' + 0 * 0 + (-Complex.I * κ * v) * (Complex.I * κ * v) =
      (ν' : ℂ) ^ 2 - (Complex.I * Complex.I) * ((κ : ℂ) * v) ^ 2 by ring,
    Complex.I_mul_I]
  have hcosh_id : Real.cosh (η * T / 2) ^ 2 = 1 + Real.sinh (η * T / 2) ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq (η * T / 2)
  set D : ℝ := (κ * v) ^ 2 - ν' ^ 2
  have hD_ne : D ≠ 0 := ne_of_gt hdiff_pos
  have hsumD : ν' ^ 2 + (κ * v) ^ 2 = D + 2 * ν' ^ 2 := by dsimp [D]; ring
  have hreal_alg :
      2 * (Real.cosh (η * T / 2) * Real.cosh (η * T / 2) -
          (Real.sinh (η * T / 2) / η) * (Real.sinh (η * T / 2) / η) *
            (ν' ^ 2 + (κ * v) ^ 2)) =
        2 * (1 - 2 * ν' ^ 2 / D * Real.sinh (η * T / 2) ^ 2) := by
    rw [show Real.cosh (η * T / 2) * Real.cosh (η * T / 2) = Real.cosh (η * T / 2) ^ 2 by ring,
      show (Real.sinh (η * T / 2) / η) * (Real.sinh (η * T / 2) / η) =
        Real.sinh (η * T / 2) ^ 2 / η ^ 2 by ring, hcosh_id, hη_sq, hsumD]
    field_simp [hD_ne]; ring
  rw [← Complex.ofReal_div]
  have hsub_neg : ((ν' : ℂ) ^ 2 - (-1 : ℂ) * ((κ : ℂ) * v) ^ 2) =
      (((ν' ^ 2 + (κ * v) ^ 2 : ℝ)) : ℂ) := by push_cast; ring
  rw [hsub_neg]
  exact_mod_cast hreal_alg

private lemma lift_eigenvector_stackedEdgeReducedMonodromy (v κ μ' ν' T : ℝ)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) {lam : ℂ}
    (heig : stackedEdgeReducedMonodromy v κ ν' T *ᵥ u = lam • u) :
    ∃ v_amp : Fin 4 → ℂ,
      v_amp ≠ 0 ∧
        stackedEdgeMonodromy 0 v κ μ' ν' T *ᵥ v_amp =
          (Complex.exp (-Complex.I * μ' * T) * lam) • v_amp ∧
        ‖Complex.exp (-Complex.I * μ' * T) * lam‖ = ‖lam‖ := by
  let u4 : Fin 4 → ℂ := Sum.elim u 0 ∘ (finSumFinEquiv (m := 2) (n := 2)).symm
  let v_amp : Fin 4 → ℂ := stackedEdgeParityBasis *ᵥ u4
  have hu4_ne : u4 ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by
    have h := congrFun h0 (finSumFinEquiv (m := 2) (n := 2) (Sum.inl i))
    simpa [u4] using h)
  have hv_ne : v_amp ≠ 0 := fun h0 ↦ hu4_ne (by
    have hinv : stackedEdgeParityBasisInv *ᵥ v_amp = 0 := by rw [h0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, stackedEdgeParityBasisInv_mul, Matrix.one_mulVec] at hinv)
  have hdiag :
      stackedEdgeBlockDiag
          (Complex.exp (-Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T,
            Complex.exp (Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T) *ᵥ u4 =
        (Complex.exp (-Complex.I * μ' * T) * lam) • u4 := by
    let A := Complex.exp (-Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T
    let B := Complex.exp (Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T
    rw [stackedEdgeBlockDiag_def, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv (Matrix.fromBlocks A 0 0 B) u4
        (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm]
    have hsum_eq : u4 ∘ ((finSumFinEquiv (m := 2) (n := 2)).symm).symm = Sum.elim u 0 := by
      ext x; simp [u4]
    rw [hsum_eq, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Matrix.zero_mulVec,
      zero_add]
    have hAu : A *ᵥ u = (Complex.exp (-Complex.I * μ' * T) * lam) • u := by
      dsimp only [A]
      rw [Matrix.smul_mulVec, heig, smul_smul]
    ext i
    rcases (finSumFinEquiv (m := 2) (n := 2)).surjective i with ⟨i' | i', rfl⟩ <;>
      simp [u4, hAu]
  refine ⟨v_amp, hv_ne, ?_, ?_⟩
  · rw [stackedEdgeMonodromy_zero_ky_eq_parityBlock]
    change (stackedEdgeParityBasis * stackedEdgeBlockDiag _ * stackedEdgeParityBasisInv) *ᵥ
      (stackedEdgeParityBasis *ᵥ u4) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      stackedEdgeParityBasisInv_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec, hdiag,
      Matrix.mulVec_smul]
  · rw [norm_mul, show -Complex.I * (μ' : ℂ) * (T : ℂ) = (-(μ' * T) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Intermediate-coupling exponential amplification dome (Fig. 3(a1) & Fig. 4(a2))**:
for $|\nu'| < |\kappa v|$ above the hyperbolic sinh threshold (forcing $0 < |\nu'|$) and every
$\mu' \in \mathbb{R}$, `stackedEdgeMonodromy 0 v κ μ' ν' T` hosts an amplified eigenmode
($1 < \|\mu\|$) with diverging stroboscopic norm. -/
theorem exists_amplified_mode_stackedEdgeMonodromy_intermediate {v κ μ' ν' T : ℝ}
    (hν : |ν'| < |κ * v|)
    (hsinh :
      Real.sqrt ((κ * v) ^ 2 - ν' ^ 2) <
        |ν'| * |Real.sinh (Real.sqrt ((κ * v) ^ 2 - ν' ^ 2) * T / 2)|) :
    ∃ μ_amp : ℂ, ∃ v_amp : Fin 4 → ℂ,
      v_amp ≠ 0 ∧
        stackedEdgeMonodromy 0 v κ μ' ν' T *ᵥ v_amp = μ_amp • v_amp ∧
        1 < ‖μ_amp‖ ∧
        Filter.Tendsto
          (fun k : ℕ ↦ ‖WithLp.toLp 2 (stackedEdgeMonodromy 0 v κ μ' ν' T ^ k *ᵥ v_amp)‖)
          Filter.atTop Filter.atTop := by
  set η : ℝ := Real.sqrt ((κ * v) ^ 2 - ν' ^ 2)
  have hdiff_pos : 0 < (κ * v) ^ 2 - ν' ^ 2 := sub_pos.mpr (sq_lt_sq.mpr hν)
  have hη_sq : η ^ 2 = (κ * v) ^ 2 - ν' ^ 2 := Real.sq_sqrt (le_of_lt hdiff_pos)
  have hsq_lt : (κ * v) ^ 2 - ν' ^ 2 < ν' ^ 2 * Real.sinh (η * T / 2) ^ 2 := by
    have h1 : η ^ 2 < (|ν'| * |Real.sinh (η * T / 2)|) ^ 2 := by
      refine sq_lt_sq.mpr ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_abs, abs_abs]
      exact hsinh
    rw [mul_pow, sq_abs, sq_abs] at h1
    linarith [hη_sq]
  have hratio_gt : 1 < ν' ^ 2 / ((κ * v) ^ 2 - ν' ^ 2) * Real.sinh (η * T / 2) ^ 2 := by
    rwa [div_mul_eq_mul_div, one_lt_div hdiff_pos]
  have htr_lt :
      2 * (1 - 2 * ν' ^ 2 / ((κ * v) ^ 2 - ν' ^ 2) * Real.sinh (η * T / 2) ^ 2) < -2 := by
    have h2 : 2 * ν' ^ 2 / ((κ * v) ^ 2 - ν' ^ 2) * Real.sinh (η * T / 2) ^ 2 =
        2 * (ν' ^ 2 / ((κ * v) ^ 2 - ν' ^ 2) * Real.sinh (η * T / 2) ^ 2) := by ring
    linarith
  have hnorm_tr :
      (Fintype.card (Fin 2) : ℝ) < ‖(stackedEdgeReducedMonodromy v κ ν' T).trace‖ := by
    rw [Fintype.card_fin, trace_stackedEdgeReducedMonodromy_intermediate hν T, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  obtain ⟨lam, u, hu_ne, hu_eig, _, _⟩ :=
    Matrix.exists_norm_eigenvalue_gt_one_of_card_lt_norm_trace
      (stackedEdgeReducedMonodromy v κ ν' T) hnorm_tr
  obtain ⟨v_amp, hv_ne, hv_eig, hnorm_eq⟩ :=
    lift_eigenvector_stackedEdgeReducedMonodromy v κ μ' ν' T hu_ne hu_eig
  have hμ_gt : 1 < ‖Complex.exp (-Complex.I * μ' * T) * lam‖ := by rwa [hnorm_eq]
  exact ⟨_, v_amp, hv_ne, hv_eig, hμ_gt,
    Matrix.tendsto_norm_toLp_pow_mulVec_atTop hμ_gt hv_ne hv_eig⟩

/-- **Unconditional intermediate-coupling amplification above a period threshold $T_0 > 0$**. -/
theorem exists_eventually_amplified_stackedEdgeMonodromy_intermediate {v κ ν' : ℝ}
    (hν0 : 0 < |ν'|) (hν : |ν'| < |κ * v|) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ μ' : ℝ,
      ∃ μ_amp : ℂ, ∃ v_amp : Fin 4 → ℂ,
        v_amp ≠ 0 ∧
          stackedEdgeMonodromy 0 v κ μ' ν' T *ᵥ v_amp = μ_amp • v_amp ∧
          1 < ‖μ_amp‖ ∧
          Filter.Tendsto
            (fun k : ℕ ↦ ‖WithLp.toLp 2 (stackedEdgeMonodromy 0 v κ μ' ν' T ^ k *ᵥ v_amp)‖)
            Filter.atTop Filter.atTop := by
  set η : ℝ := Real.sqrt ((κ * v) ^ 2 - ν' ^ 2)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq.mpr hν))
  set r : ℝ := η / |ν'|
  have hr_pos : 0 < r := div_pos hη_pos hν0
  let x₀ : ℝ := Real.log (2 * r + 2)
  refine ⟨2 * x₀ / η, div_pos (by linarith [Real.log_pos (by linarith : 1 < 2 * r + 2)]) hη_pos,
    fun T hT μ' ↦ ?_⟩
  have hx_ge : x₀ ≤ η * T / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hT (le_of_lt hη_pos)
    have h1 : η * (2 * x₀ / η) = 2 * x₀ := by field_simp [ne_of_gt hη_pos]
    linarith
  have hexp_ge : 2 * r + 2 ≤ Real.exp (η * T / 2) :=
    (Real.exp_log (by linarith)).symm.le.trans (Real.exp_le_exp.mpr hx_ge)
  have hexp_neg_le : Real.exp (-(η * T / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.log_pos (by linarith : 1 < 2 * r + 2)])
  have hsinh_gt : r < Real.sinh (η * T / 2) := by rw [Real.sinh_eq]; linarith
  have hthresh : η < |ν'| * |Real.sinh (η * T / 2)| := by
    rw [abs_of_pos (lt_trans hr_pos hsinh_gt)]
    have hmul := mul_lt_mul_of_pos_left hsinh_gt hν0
    rwa [show |ν'| * r = η by dsimp [r]; field_simp [ne_of_gt hν0]] at hmul
  exact exists_amplified_mode_stackedEdgeMonodromy_intermediate hν hthresh

/-- **Supplemental Material Section S3 (lines 1250–1273; edge amplification from constituent Chern
layers with purely real spectra)**: when $0 < |\gamma| < m - 1$ and $v \ne 0$, every constituent
cylinder Chern layer `cylinderChernHam Lx ky m γ` has purely real eigenvalues, while the coupled
4-layer stacked edge monodromy with $\kappa = \mathrm{skinDepthParam}(0, m, \gamma)$ exhibits
exponential amplification across the entire intermediate regime $0 < |\nu'| < |\kappa v|$. -/
theorem real_chern_layer_stackedEdge_amplification {m γ v : ℝ}
    (hγ0 : 0 < |γ|) (hγ : |γ| < m - 1) (hv : v ≠ 0) :
    (∀ (Lx : ℕ) (ky : ℝ) (ψ : Fin Lx × Fin 2 → ℂ) (E : ℂ),
      ψ ≠ 0 → cylinderChernHam Lx ky m γ *ᵥ ψ = E • ψ → E.im = 0) ∧
    (0 < |skinDepthParam 0 m γ * v| ∧
      ∀ ν' : ℝ, 0 < |ν'| → |ν'| < |skinDepthParam 0 m γ * v| →
        ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ μ' : ℝ,
          ∃ μ_amp : ℂ, ∃ v_amp : Fin 4 → ℂ,
            v_amp ≠ 0 ∧
              stackedEdgeMonodromy 0 v (skinDepthParam 0 m γ) μ' ν' T *ᵥ v_amp = μ_amp • v_amp ∧
              1 < ‖μ_amp‖ ∧
              Filter.Tendsto
                (fun k : ℕ ↦ ‖WithLp.toLp 2
                  (stackedEdgeMonodromy 0 v (skinDepthParam 0 m γ) μ' ν' T ^ k *ᵥ v_amp)‖)
                Filter.atTop Filter.atTop) := by
  refine ⟨fun Lx ky ψ E hψ heig ↦ cylinderChernHam_eigenvalues_real_of_lt hγ ky hψ heig, ?_⟩
  have hm_pos : 0 < m + Real.cos 0 := by rw [Real.cos_zero]; linarith [abs_nonneg γ]
  have habs0 : |γ| < |m + Real.cos 0| := by
    rw [abs_of_pos hm_pos, Real.cos_zero]; linarith
  have hκ_ne : skinDepthParam 0 m γ ≠ 0 :=
    skinDepthParam_ne_zero_of_gamma_ne_zero habs0 (abs_pos.mp hγ0)
  exact ⟨abs_pos.mpr (mul_ne_zero hκ_ne hv), fun _ hν0 hν ↦
    exists_eventually_amplified_stackedEdgeMonodromy_intermediate hν0 hν⟩

/-- **Closed-form reduced trace in the strong-coupling regime ($|\kappa v| < |\nu'|$)**. -/
theorem trace_stackedEdgeReducedMonodromy_strong {v κ ν' : ℝ}
    (hν : |κ * v| < |ν'|) (T : ℝ) :
    (stackedEdgeReducedMonodromy v κ ν' T).trace =
      ((2 * (1 - 2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) *
        Real.sin (Real.sqrt (ν' ^ 2 - (κ * v) ^ 2) * T / 2) ^ 2) : ℝ) : ℂ) := by
  set ωr : ℝ := Real.sqrt (ν' ^ 2 - (κ * v) ^ 2)
  have hdiff_pos : 0 < ν' ^ 2 - (κ * v) ^ 2 := sub_pos.mpr (sq_lt_sq.mpr hν)
  have hω_neC : (ωr : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hdiff_pos))
  have hω_sq : ωr ^ 2 = ν' ^ 2 - (κ * v) ^ 2 := Real.sq_sqrt (le_of_lt hdiff_pos)
  have hω_sqC : (ωr : ℂ) ^ 2 = (ν' : ℂ) ^ 2 - (κ : ℂ) ^ 2 * v ^ 2 := by
    exact_mod_cast (by linear_combination hω_sq : ωr ^ 2 = ν' ^ 2 - κ ^ 2 * v ^ 2)
  have hω1 : (ωr : ℂ) ^ 2 = (ν' : ℂ) ^ 2 + 0 ^ 2 + (-Complex.I * κ * v) ^ 2 := by
    rw [show (-Complex.I * (κ : ℂ) * v) ^ 2 = (Complex.I * Complex.I) * (κ : ℂ) ^ 2 * v ^ 2 by
      ring, Complex.I_mul_I, hω_sqC]
    ring
  have hω2 : (ωr : ℂ) ^ 2 = (ν' : ℂ) ^ 2 + 0 ^ 2 + (Complex.I * κ * v) ^ 2 := by
    rw [show (Complex.I * (κ : ℂ) * v) ^ 2 = (Complex.I * Complex.I) * (κ : ℂ) ^ 2 * v ^ 2 by
      ring, Complex.I_mul_I, hω_sqC]
    ring
  rw [stackedEdgeReducedMonodromy_def, stackedEdgeReducedUpper_def, stackedEdgeReducedLower_def,
    QuantumInformation.trace_twoStepFloquetMonodromy_pauliVecMat T (ν' : ℂ) 0 (-Complex.I * κ * v)
      (ν' : ℂ) 0 (Complex.I * κ * v) (ωr : ℂ) (ωr : ℂ) hω1 hω2,
    QuantumInformation.pauliCos_eq_cos, QuantumInformation.pauliSinc_of_ne_zero hω_neC,
    show (ωr : ℂ) * ((T : ℂ) / 2) = ((ωr * T / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div,
    show (ν' : ℂ) * ν' + 0 * 0 + (-Complex.I * κ * v) * (Complex.I * κ * v) =
      (ν' : ℂ) ^ 2 - (Complex.I * Complex.I) * ((κ : ℂ) * v) ^ 2 by ring,
    Complex.I_mul_I]
  have hcos_id : Real.cos (ωr * T / 2) ^ 2 = 1 - Real.sin (ωr * T / 2) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (ωr * T / 2)
  set D : ℝ := ν' ^ 2 - (κ * v) ^ 2
  have hD_ne : D ≠ 0 := ne_of_gt hdiff_pos
  have hsumD : ν' ^ 2 + (κ * v) ^ 2 = 2 * ν' ^ 2 - D := by dsimp [D]; ring
  have hreal_alg :
      2 * (Real.cos (ωr * T / 2) * Real.cos (ωr * T / 2) -
          (Real.sin (ωr * T / 2) / ωr) * (Real.sin (ωr * T / 2) / ωr) *
            (ν' ^ 2 + (κ * v) ^ 2)) =
        2 * (1 - 2 * ν' ^ 2 / D * Real.sin (ωr * T / 2) ^ 2) := by
    rw [show Real.cos (ωr * T / 2) * Real.cos (ωr * T / 2) = Real.cos (ωr * T / 2) ^ 2 by ring,
      show (Real.sin (ωr * T / 2) / ωr) * (Real.sin (ωr * T / 2) / ωr) =
        Real.sin (ωr * T / 2) ^ 2 / ωr ^ 2 by ring, hcos_id, hω_sq, hsumD]
    field_simp [hD_ne]; ring
  have hsub_neg : ((ν' : ℂ) ^ 2 - (-1 : ℂ) * ((κ : ℂ) * v) ^ 2) =
      (((ν' ^ 2 + (κ * v) ^ 2 : ℝ)) : ℂ) := by push_cast; ring
  rw [hsub_neg]
  exact_mod_cast hreal_alg

private lemma exists_reduced_eigenvalue_eq_norm (v κ μ' ν' T : ℝ)
    {w : Fin 4 → ℂ} (hw : w ≠ 0) {μ : ℂ}
    (heig : stackedEdgeMonodromy 0 v κ μ' ν' T *ᵥ w = μ • w) :
    ∃ lam : ℂ, ‖lam‖ = ‖μ‖ ∧
      lam ^ 2 - (stackedEdgeReducedMonodromy v κ ν' T).trace * lam + 1 = 0 := by
  let u4 : Fin 4 → ℂ := stackedEdgeParityBasisInv *ᵥ w
  have hu4_ne : u4 ≠ 0 := fun h0 ↦ hw (by
    have hm : stackedEdgeParityBasis *ᵥ u4 = 0 := by rw [h0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, stackedEdgeParityBasis_mul_inv, Matrix.one_mulVec] at hm)
  have hdiag :
      stackedEdgeBlockDiag
          (Complex.exp (-Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T,
            Complex.exp (Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T) *ᵥ u4 =
        μ • u4 := by
    have hmul := congrArg (stackedEdgeParityBasisInv *ᵥ ·) heig
    rw [stackedEdgeMonodromy_zero_ky_eq_parityBlock, Matrix.mulVec_smul] at hmul
    change stackedEdgeParityBasisInv *ᵥ
        ((stackedEdgeParityBasis * stackedEdgeBlockDiag _ * stackedEdgeParityBasisInv) *ᵥ w) =
      μ • u4 at hmul
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      stackedEdgeParityBasisInv_mul, Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
  let uSum : Fin 2 ⊕ Fin 2 → ℂ := u4 ∘ finSumFinEquiv (m := 2) (n := 2)
  let uTop : Fin 2 → ℂ := uSum ∘ Sum.inl
  let uBot : Fin 2 → ℂ := uSum ∘ Sum.inr
  have htop_or_bot : uTop ≠ 0 ∨ uBot ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hu4_ne
    ext i
    rcases (finSumFinEquiv (m := 2) (n := 2)).surjective i with ⟨a | a, rfl⟩
    · exact congrFun hboth.1 a
    · exact congrFun hboth.2 a
  have hquad_of_eig : ∀ {u : Fin 2 → ℂ} {lam : ℂ}, u ≠ 0 →
      stackedEdgeReducedMonodromy v κ ν' T *ᵥ u = lam • u →
      lam ^ 2 - (stackedEdgeReducedMonodromy v κ ν' T).trace * lam + 1 = 0 := by
    intro u lam hu_ne hu_eig
    have hdet : (Matrix.scalar (Fin 2) lam - stackedEdgeReducedMonodromy v κ ν' T).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, ?_⟩
      simp [Matrix.sub_mulVec, Matrix.scalar_apply, hu_eig]
    have hroot : (stackedEdgeReducedMonodromy v κ ν' T).charpoly.eval lam = 0 := by
      rwa [Matrix.eval_charpoly]
    rw [Matrix.charpoly_fin_two, det_stackedEdgeReducedMonodromy] at hroot
    simpa using hroot
  have hblock_mul :
      Matrix.fromBlocks (Complex.exp (-Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T)
          0 0 (Complex.exp (Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T) *ᵥ uSum =
        μ • uSum := by
    have hmul := congrArg (fun x : Fin 4 → ℂ ↦ x ∘ finSumFinEquiv (m := 2) (n := 2)) hdiag
    rw [stackedEdgeBlockDiag_def, Matrix.reindex_apply] at hmul
    dsimp only at hmul
    have hsymm2 : u4 ∘ (finSumFinEquiv (m := 2) (n := 2)).symm.symm = uSum := rfl
    rw [Matrix.submatrix_mulVec_equiv, hsymm2] at hmul
    ext x
    simpa [uSum] using congrFun hmul x
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Matrix.zero_mulVec, zero_add]
    at hblock_mul
  rcases htop_or_bot with htop | hbot
  · let lam : ℂ := Complex.exp (Complex.I * μ' * T) * μ
    have heig_top : stackedEdgeReducedMonodromy v κ ν' T *ᵥ uTop = lam • uTop := by
      have h0 : (Complex.exp (-Complex.I * μ' * T) •
          stackedEdgeReducedMonodromy v κ ν' T) *ᵥ uTop = μ • uTop :=
        funext fun a ↦ congrFun hblock_mul (Sum.inl a)
      have h1 := congrArg (Complex.exp (Complex.I * μ' * T) • ·) h0
      rw [Matrix.smul_mulVec, smul_smul, smul_smul, ← Complex.exp_add,
        show Complex.I * (μ' : ℂ) * T + -Complex.I * (μ' : ℂ) * T = 0 by ring, Complex.exp_zero,
        one_smul] at h1
      exact h1
    refine ⟨lam, ?_, hquad_of_eig htop heig_top⟩
    rw [norm_mul, show Complex.I * (μ' : ℂ) * (T : ℂ) = ((μ' * T : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  · let lam : ℂ := Complex.exp (-Complex.I * μ' * T) * μ
    have heig_bot : stackedEdgeReducedMonodromy v κ ν' T *ᵥ uBot = lam • uBot := by
      have h0 : (Complex.exp (Complex.I * μ' * T) •
          stackedEdgeReducedMonodromy v κ ν' T) *ᵥ uBot = μ • uBot :=
        funext fun a ↦ congrFun hblock_mul (Sum.inr a)
      have h1 := congrArg (Complex.exp (-Complex.I * μ' * T) • ·) h0
      rw [Matrix.smul_mulVec, smul_smul, smul_smul, ← Complex.exp_add,
        show -Complex.I * (μ' : ℂ) * T + Complex.I * (μ' : ℂ) * T = 0 by ring, Complex.exp_zero,
        one_smul] at h1
      exact h1
    refine ⟨lam, ?_, hquad_of_eig hbot heig_bot⟩
    rw [norm_mul, show -Complex.I * (μ' : ℂ) * (T : ℂ) = (-(μ' * T) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_eq_one_of_unit_det_quadratic {h : ℝ} (hh : |h| ≤ 1) {lam : ℂ}
    (hquad : lam ^ 2 - (2 * (h : ℂ)) * lam + 1 = 0) : ‖lam‖ = 1 := by
  have h1 : 0 ≤ 1 - h ^ 2 := by
    have hsq : h ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using hh); linarith
  set s : ℝ := Real.sqrt (1 - h ^ 2)
  have hs_sq : s ^ 2 = 1 - h ^ 2 := Real.sq_sqrt h1
  have hsum : (h : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by norm_cast; linarith
  have hfac : (lam - ((h : ℂ) + Complex.I * s)) * (lam - ((h : ℂ) - Complex.I * s)) = 0 := by
    rw [show (lam - ((h : ℂ) + Complex.I * s)) * (lam - ((h : ℂ) - Complex.I * s)) =
      (lam - h) ^ 2 - (Complex.I * Complex.I) * (s : ℂ) ^ 2 by ring, Complex.I_mul_I,
      show (lam - (h : ℂ)) ^ 2 - (-1) * (s : ℂ) ^ 2 =
        lam ^ 2 - 2 * (h : ℂ) * lam + ((h : ℂ) ^ 2 + (s : ℂ) ^ 2) by ring, hsum, hquad]
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · have hsq : ‖lam‖ ^ 2 = 1 := by
      rw [sub_eq_zero.mp hpos, ← Complex.normSq_eq_norm_sq,
        show (h : ℂ) + Complex.I * s = ⟨h, s⟩ from Complex.ext (by simp) (by simp),
        Complex.normSq_mk]
      linarith
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact h1
    · linarith [norm_nonneg lam]
  · have hsq : ‖lam‖ ^ 2 = 1 := by
      rw [sub_eq_zero.mp hneg, ← Complex.normSq_eq_norm_sq,
        show (h : ℂ) - Complex.I * s = ⟨h, -s⟩ from Complex.ext (by simp) (by simp),
        Complex.normSq_mk]
      linarith
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact h1
    · linarith [norm_nonneg lam]

private lemma norm_bounds_of_unit_det_quadratic {h B : ℝ} (hB : 1 ≤ B)
    (hh : |h| ≤ (B + B⁻¹) / 2) {lam : ℂ}
    (hquad : lam ^ 2 - (2 * (h : ℂ)) * lam + 1 = 0) :
    B⁻¹ ≤ ‖lam‖ ∧ ‖lam‖ ≤ B := by
  have hB_pos : 0 < B := by linarith
  have hBinv_le : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
  by_cases hh1 : |h| ≤ 1
  · rw [norm_eq_one_of_unit_det_quadratic hh1 hquad]; exact ⟨hBinv_le, hB⟩
  · push Not at hh1
    have hsq_gt : 0 < h ^ 2 - 1 := by
      have h1 : (1 : ℝ) ^ 2 < |h| ^ 2 := sq_lt_sq.mpr (by simpa using hh1)
      rw [sq_abs] at h1; linarith
    set s : ℝ := Real.sqrt (h ^ 2 - 1)
    have hs_sq : s ^ 2 = h ^ 2 - 1 := Real.sq_sqrt (le_of_lt hsq_gt)
    have hdiff : (h : ℂ) ^ 2 - (s : ℂ) ^ 2 = 1 := by norm_cast; linarith
    have hfac : (lam - ((h + s : ℝ) : ℂ)) * (lam - ((h - s : ℝ) : ℂ)) = 0 := by
      push_cast
      rw [show (lam - ((h : ℂ) + s)) * (lam - ((h : ℂ) - s)) =
        lam ^ 2 - 2 * (h : ℂ) * lam + ((h : ℂ) ^ 2 - (s : ℂ) ^ 2) by ring, hdiff, hquad]
    have hreal_root : ∃ r : ℝ, lam = (r : ℂ) ∧ r ^ 2 - 2 * h * r + 1 = 0 := by
      rcases mul_eq_zero.mp hfac with hr1 | hr2
      · exact ⟨h + s, sub_eq_zero.mp hr1, by nlinarith⟩
      · exact ⟨h - s, sub_eq_zero.mp hr2, by nlinarith⟩
    obtain ⟨r, rfl, hr_quad⟩ := hreal_root
    rw [Complex.norm_real, Real.norm_eq_abs]
    have habs := congrArg abs (show 2 * h * r = r ^ 2 + 1 by linarith)
    rw [abs_of_pos (by positivity : 0 < r ^ 2 + 1), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), ← sq_abs] at habs
    have hle : 2 * |h| * |r| ≤ (B + B⁻¹) * |r| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg r)
    have hBB : B * B⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hB_pos)
    have hprod_nonpos : (|r| - B) * (|r| - B⁻¹) ≤ 0 := by
      rw [show (|r| - B) * (|r| - B⁻¹) = |r| ^ 2 + B * B⁻¹ - (B + B⁻¹) * |r| by ring, hBB]
      linarith
    have hBinv_le_B : B⁻¹ ≤ B := le_trans hBinv_le hB
    constructor <;> nlinarith

/-- **Strong-coupling unit-modulus window ($|\kappa v| < |\nu'|$)**:
when $\sin^2(\sqrt{\nu'^2 - (\kappa v)^2}\,T / 2) \le 1 - (\kappa v)^2 / \nu'^2$,
for every $\mu' \in \mathbb{R}$, every eigenvalue $\mu$ of `stackedEdgeMonodromy 0 v κ μ' ν' T`
satisfies $\|\mu\| = 1$. -/
theorem norm_eigenvalue_eq_one_stackedEdgeMonodromy_strong_window {v κ μ' ν' T : ℝ}
    (hν : |κ * v| < |ν'|)
    (hsin :
      Real.sin (Real.sqrt (ν' ^ 2 - (κ * v) ^ 2) * T / 2) ^ 2 ≤ 1 - (κ * v) ^ 2 / ν' ^ 2)
    {w : Fin 4 → ℂ} (hw : w ≠ 0) {μ : ℂ}
    (heig : stackedEdgeMonodromy 0 v κ μ' ν' T *ᵥ w = μ • w) : ‖μ‖ = 1 := by
  obtain ⟨lam, hnorm_eq, hquad⟩ := exists_reduced_eigenvalue_eq_norm v κ μ' ν' T hw heig
  rw [trace_stackedEdgeReducedMonodromy_strong hν T] at hquad
  set ωr : ℝ := Real.sqrt (ν' ^ 2 - (κ * v) ^ 2)
  set h : ℝ := 1 - 2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) * Real.sin (ωr * T / 2) ^ 2
  have hdiff_pos : 0 < ν' ^ 2 - (κ * v) ^ 2 := sub_pos.mpr (sq_lt_sq.mpr hν)
  have hν2_pos : 0 < ν' ^ 2 := lt_of_le_of_lt (sq_nonneg _) (sq_lt_sq.mpr hν)
  have hdiff_ne : ν' ^ 2 - (κ * v) ^ 2 ≠ 0 := ne_of_gt hdiff_pos
  have hν'0 : ν' ≠ 0 := fun hz ↦ by simp [hz] at hν2_pos
  have hh_le_one : h ≤ 1 := by
    have : 0 ≤ 2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) * Real.sin (ωr * T / 2) ^ 2 := by positivity
    dsimp [h]; linarith
  have hsin' : Real.sin (ωr * T / 2) ^ 2 ≤ (ν' ^ 2 - (κ * v) ^ 2) / ν' ^ 2 := by
    refine hsin.trans_eq ?_
    field_simp [hν'0]
  have hmul : 2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) * Real.sin (ωr * T / 2) ^ 2 ≤ 2 := by
    have hdiff_ne' : ν' ^ 2 - κ ^ 2 * v ^ 2 ≠ 0 := by rwa [← mul_pow]
    calc
      2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) * Real.sin (ωr * T / 2) ^ 2
          ≤ 2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) * ((ν' ^ 2 - (κ * v) ^ 2) / ν' ^ 2) :=
            mul_le_mul_of_nonneg_left hsin' (by positivity)
      _ = 2 := by field_simp [hdiff_ne', hν'0]
  have hh_abs : |h| ≤ 1 := abs_le.mpr ⟨by dsimp [h]; linarith, hh_le_one⟩
  rw [← hnorm_eq]
  exact norm_eq_one_of_unit_det_quadratic hh_abs (by convert hquad using 2; push_cast; rfl)

/-- **Uniform strong-coupling eigenvalue modulus bound ($|\kappa v| < |\nu'|$)**:
uniformly over all $T, \mu' \in \mathbb{R}$, every eigenvalue $\mu$ of
`stackedEdgeMonodromy 0 v κ μ' ν' T` satisfies
$\frac{|\nu'| - |\kappa v|}{|\nu'| + |\kappa v|} \le \|\mu\| \le
 \frac{|\nu'| + |\kappa v|}{|\nu'| - |\kappa v|}$. -/
theorem norm_eigenvalue_bounds_stackedEdgeMonodromy_strong {v κ μ' ν' T : ℝ}
    (hν : |κ * v| < |ν'|) {w : Fin 4 → ℂ} (hw : w ≠ 0) {μ : ℂ}
    (heig : stackedEdgeMonodromy 0 v κ μ' ν' T *ᵥ w = μ • w) :
    (|ν'| - |κ * v|) / (|ν'| + |κ * v|) ≤ ‖μ‖ ∧
      ‖μ‖ ≤ (|ν'| + |κ * v|) / (|ν'| - |κ * v|) := by
  obtain ⟨lam, hnorm_eq, hquad⟩ := exists_reduced_eigenvalue_eq_norm v κ μ' ν' T hw heig
  rw [trace_stackedEdgeReducedMonodromy_strong hν T] at hquad
  set ωr : ℝ := Real.sqrt (ν' ^ 2 - (κ * v) ^ 2)
  set h : ℝ := 1 - 2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) * Real.sin (ωr * T / 2) ^ 2
  set B : ℝ := (|ν'| + |κ * v|) / (|ν'| - |κ * v|)
  have hsub_pos : 0 < |ν'| - |κ * v| := sub_pos.mpr hν
  have hadd_pos : 0 < |ν'| + |κ * v| := by linarith [abs_nonneg (κ * v)]
  have hdiff_pos : 0 < ν' ^ 2 - (κ * v) ^ 2 := sub_pos.mpr (sq_lt_sq.mpr hν)
  have hsub_ne : |ν'| - |κ * v| ≠ 0 := ne_of_gt hsub_pos
  have hadd_ne : |ν'| + |κ * v| ≠ 0 := ne_of_gt hadd_pos
  have hdiff_ne : ν' ^ 2 - (κ * v) ^ 2 ≠ 0 := ne_of_gt hdiff_pos
  have hB_ge_one : 1 ≤ B := by
    dsimp [B]; rw [one_le_div hsub_pos]; linarith [abs_nonneg (κ * v)]
  have hB_inv : B⁻¹ = (|ν'| - |κ * v|) / (|ν'| + |κ * v|) := inv_div _ _
  have hBB_avg : (B + B⁻¹) / 2 = (ν' ^ 2 + (κ * v) ^ 2) / (ν' ^ 2 - (κ * v) ^ 2) := by
    rw [hB_inv]; dsimp [B]
    have h1 : |ν'| ^ 2 = ν' ^ 2 := sq_abs ν'
    have h2 : |κ * v| ^ 2 = (κ * v) ^ 2 := sq_abs (κ * v)
    rw [div_add_div _ _ hsub_ne hadd_ne, div_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hsub_ne hadd_ne) two_ne_zero) hdiff_ne]
    nlinarith [h1, h2]
  have hh_le_one : h ≤ 1 := by
    have : 0 ≤ 2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) * Real.sin (ωr * T / 2) ^ 2 := by positivity
    dsimp [h]; linarith
  have havg_ge_one : 1 ≤ (ν' ^ 2 + (κ * v) ^ 2) / (ν' ^ 2 - (κ * v) ^ 2) := by
    rw [one_le_div hdiff_pos]; nlinarith [sq_nonneg (κ * v)]
  have hmul_le :
      2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) * Real.sin (ωr * T / 2) ^ 2 ≤
        2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) :=
    (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (by positivity)).trans_eq (mul_one _)
  have hid : 1 - 2 * ν' ^ 2 / (ν' ^ 2 - (κ * v) ^ 2) =
      -((ν' ^ 2 + (κ * v) ^ 2) / (ν' ^ 2 - (κ * v) ^ 2)) := by
    have hdiff_ne' : ν' ^ 2 - κ ^ 2 * v ^ 2 ≠ 0 := by rwa [← mul_pow]
    field_simp [hdiff_ne']; ring
  have hh_abs : |h| ≤ (B + B⁻¹) / 2 := by
    rw [hBB_avg, abs_le]
    exact ⟨by dsimp [h]; linarith, le_trans hh_le_one havg_ge_one⟩
  have hbnd := norm_bounds_of_unit_det_quadratic hB_ge_one hh_abs
    (by convert hquad using 2; push_cast; rfl)
  simpa [hB_inv, hnorm_eq] using hbnd

/-- **Asymptotic suppression of Floquet growth rate as $\nu' \to +\infty$** (Fig. 4(a2)):
for every $T > 0$ and strong coupling $|\kappa v| < |\nu'|$, every Floquet growth rate
$\frac{1}{T} \log \|\mu\|$ is bounded above by $\frac{1}{T} \log \frac{|\nu'| + |\kappa v|}
{|\nu'| - |\kappa v|}$, and this upper bound converges to $0$ as $\nu' \to +\infty$. -/
theorem tendsto_growthRate_upperBound_strong_coupling_zero (v κ : ℝ) {T : ℝ} (hT : 0 < T) :
    (∀ (μ' ν' : ℝ), |κ * v| < |ν'| → ∀ {w : Fin 4 → ℂ}, w ≠ 0 → ∀ {μ : ℂ},
      stackedEdgeMonodromy 0 v κ μ' ν' T *ᵥ w = μ • w →
      Real.log ‖μ‖ / T ≤ Real.log ((|ν'| + |κ * v|) / (|ν'| - |κ * v|)) / T) ∧
    Filter.Tendsto
      (fun ν' : ℝ ↦ Real.log ((|ν'| + |κ * v|) / (|ν'| - |κ * v|)) / T)
      Filter.atTop (nhds 0) := by
  refine ⟨fun μ' ν' hν w hw μ heig ↦ ?_, ?_⟩
  · have hbnd := (norm_eigenvalue_bounds_stackedEdgeMonodromy_strong hν hw heig).2
    have hsub_pos : 0 < |ν'| - |κ * v| := sub_pos.mpr hν
    have hadd_pos : 0 < |ν'| + |κ * v| := by linarith [abs_nonneg (κ * v)]
    have hB_pos : 0 < (|ν'| + |κ * v|) / (|ν'| - |κ * v|) := div_pos hadd_pos hsub_pos
    have hμ_pos : 0 < ‖μ‖ := by
      have hlow_pos : 0 < (|ν'| - |κ * v|) / (|ν'| + |κ * v|) := div_pos hsub_pos hadd_pos
      exact lt_of_lt_of_le hlow_pos
        (norm_eigenvalue_bounds_stackedEdgeMonodromy_strong hν hw heig).1
    exact div_le_div_of_nonneg_right ((Real.log_le_log hμ_pos hbnd)) (le_of_lt hT)
  · have hinv : Filter.Tendsto (fun ν' : ℝ ↦ (ν' - |κ * v|)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (-|κ * v|) Filter.tendsto_id)
    have hfrac : Filter.Tendsto (fun ν' : ℝ ↦ 1 + 2 * |κ * v| * (ν' - |κ * v|)⁻¹)
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have hrat : Filter.Tendsto (fun ν' : ℝ ↦ (|ν'| + |κ * v|) / (|ν'| - |κ * v|))
        Filter.atTop (nhds 1) := by
      refine hfrac.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (|κ * v| + 1)] with ν' hν'
      have hν_pos : 0 < ν' := by linarith [abs_nonneg (κ * v)]
      have hden_ne : ν' - |κ * v| ≠ 0 := by linarith
      rw [abs_of_pos hν_pos]; field_simp [hden_ne]; ring
    have hlog : Filter.Tendsto (fun ν' : ℝ ↦ Real.log ((|ν'| + |κ * v|) / (|ν'| - |κ * v|)))
        Filter.atTop (nhds 0) := by
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
      rwa [Real.log_one] at hcomp
    simpa [zero_div] using hlog.div_const T

end CouplingRegimes

end Papers.arxiv_2507_17295
