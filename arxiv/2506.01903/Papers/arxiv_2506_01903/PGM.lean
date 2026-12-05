module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han-Hsuan Lin, Ronald de Wolf, "Getting
   almost all the bits from a quantum random access code", arXiv:2506.01903,
   https://arxiv.org/abs/2506.01903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2506_01903.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefKernel
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order

/-!
# Pretty Good Measurement and Average-Case QRAC Decoding

This module formalizes Section 2.1 (`main.tex:232-261`), Footnote 2 (`main.tex:196`), and
Section 3 (`main.tex:514-546`) of Han-Hsuan Lin and Ronald de Wolf, *Getting almost all the bits
from a quantum random access code* (`arXiv:2506.01903`).

## Main definitions

* `Papers.arxiv_2506_01903.pgmPOVM`: the Pretty Good Measurement POVM `{Q_y}` for an ensemble
  `{(P_x, ρ_x)}`, defined on `supp(ρ)` by `P_y ρ^{-1/2} ρ_y ρ^{-1/2}` and completed on `ker(ρ)` by
  `P_y (I - Π_ρ)` so that `∑_y Q_y = I` even when `ρ` is rank-deficient without altering any
  outcome probability on supported states.

## Main results

* `Papers.arxiv_2506_01903.two_state_pgm_success_ge_of_povm`,
  `Papers.arxiv_2506_01903.two_state_pgm_success_ge_max`: Eq. (1) (`main.tex:259-261`),
  `p_PGM ≥ p_max^2 + (1 - p_max)^2` for any two-state quantum ensemble.
* `Papers.arxiv_2506_01903.nayak_full_identification_bound`: Footnote 2 (`main.tex:196`),
  `∑_x Tr(Q_x ρ_x) ≤ 2^m` and average identification probability `≤ 2^(m - n)`.
* `Papers.arxiv_2506_01903.qrac_pgm_bit_error_le`: per-bit PGM error probability bound
  `Pr[x_i ≠ y_i] ≤ 2 p (1 - p)` (`main.tex:528-540`).
* `Papers.arxiv_2506_01903.qrac_pgm_expected_hamming_dist_le`: Theorem 2
  (`\label{th:QRACmostbitsavcase}`, `main.tex:518-546`),
  `E_{x ~ P_X, y ~ Tr(Q_y ρ_x)} [d_H(x, y)] ≤ 2 p (1 - p) n`.
-/

public section

namespace Papers.arxiv_2506_01903

open Matrix Finset
open Cslib.Quantum
open Cslib.Probability.PMF
open scoped ComplexOrder InnerProductSpace MatrixOrder

/-! ### Functional calculus properties of `invSqrtPosSemidef` and `suppProj` -/

section FunctionalCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isHermitian_cfc_real {ρ : Matrix ι ι ℂ} (f : ℝ → ℝ) :
    (cfc f ρ).IsHermitian :=
  IsSelfAdjoint.cfc

private theorem posSemidef_cfc_real {ρ : Matrix ι ι ℂ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ spectrum ℝ ρ, 0 ≤ f t) : (cfc f ρ).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg hf)

private theorem spectrum_nonneg_of_posSemidef {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : t ∈ spectrum ℝ ρ) : 0 ≤ t :=
  spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hρ) ht

/-- The pseudoinverse square root `ρ^{-1/2}` is positive semidefinite for positive semidefinite
`ρ`. -/
theorem posSemidef_invSqrtPosSemidef {ρ : Matrix ι ι ℂ} :
    (invSqrtPosSemidef ρ).PosSemidef :=
  posSemidef_cfc_real fun t _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg t)

/-- The support projection `Π_ρ` is positive semidefinite. -/
theorem posSemidef_suppProj {ρ : Matrix ι ι ℂ} :
    (suppProj ρ).PosSemidef :=
  posSemidef_cfc_real fun t _ ↦ by split_ifs <;> norm_num

/-- The complement `I - Π_ρ` is positive semidefinite for positive semidefinite `ρ`. -/
theorem posSemidef_one_sub_suppProj {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (1 - suppProj ρ).PosSemidef := by
  have h1 : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) ρ :=
    (cfc_const (R := ℝ) (1 : ℝ) ρ (ha := hρ.isHermitian.isSelfAdjoint)).symm
  have hsub : 1 - suppProj ρ = cfc (fun t : ℝ ↦ 1 - if t = 0 then (0 : ℝ) else 1) ρ := by
    rw [h1, suppProj_eq_cfc, ← cfc_sub (R := ℝ) (a := ρ)
      (hf := ρ.finite_real_spectrum.continuousOn _)
      (hg := ρ.finite_real_spectrum.continuousOn _)]
  rw [hsub]
  exact posSemidef_cfc_real fun t _ ↦ by split_ifs <;> norm_num

/-- `ρ^{-1/2} ρ ρ^{-1/2} = Π_ρ` for positive semidefinite `ρ`. -/
theorem invSqrt_mul_self_mul_invSqrt {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    invSqrtPosSemidef ρ * ρ * invSqrtPosSemidef ρ = suppProj ρ := by
  have hsa := hρ.isHermitian.isSelfAdjoint
  have hc1 : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  have hcId : ContinuousOn (fun t : ℝ ↦ t) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  have hcProd : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * t) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  have hid : ρ = cfc (fun t : ℝ ↦ t) ρ := (cfc_id' ℝ ρ (ha := hsa)).symm
  calc
    invSqrtPosSemidef ρ * ρ * invSqrtPosSemidef ρ
        = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) ρ * cfc (fun t : ℝ ↦ t) ρ *
            cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) ρ := by
          rw [invSqrtPosSemidef_eq_cfc, ← hid]
    _ = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * t) ρ * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) ρ := by
          rw [← cfc_mul (R := ℝ) _ _ ρ hc1 hcId]
    _ = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹) ρ := by
          rw [← cfc_mul (R := ℝ) _ _ ρ hcProd hc1]
    _ = suppProj ρ := by
          refine cfc_congr fun t ht ↦ ?_
          have ht0 : 0 ≤ t := spectrum_nonneg_of_posSemidef hρ ht
          by_cases h : t = 0
          · simp [h]
          · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
            have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            rw [ite_eq_right h]
            calc
              (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹
                  = (Real.sqrt t)⁻¹ * (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by
                    rw [Real.mul_self_sqrt ht0]
              _ = 1 := by field_simp [hsq]

private theorem mul_one_sub_suppProj {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ρ * (1 - suppProj ρ) = 0 := by
  have hsa := hρ.isHermitian.isSelfAdjoint
  have h1 : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) ρ :=
    (cfc_const (R := ℝ) (1 : ℝ) ρ (ha := hsa)).symm
  have hsub : 1 - suppProj ρ = cfc (fun t : ℝ ↦ 1 - if t = 0 then (0 : ℝ) else 1) ρ := by
    rw [h1, suppProj_eq_cfc, ← cfc_sub (R := ℝ) (a := ρ)
      (hf := ρ.finite_real_spectrum.continuousOn _)
      (hg := ρ.finite_real_spectrum.continuousOn _)]
  have hid : ρ = cfc (fun t : ℝ ↦ t) ρ := (cfc_id' ℝ ρ (ha := hsa)).symm
  calc
    ρ * (1 - suppProj ρ)
        = cfc (fun t : ℝ ↦ t) ρ * cfc (fun t : ℝ ↦ 1 - if t = 0 then (0 : ℝ) else 1) ρ := by
          rw [← hid, hsub]
    _ = cfc (fun t : ℝ ↦ t * (1 - if t = 0 then (0 : ℝ) else 1)) ρ := by
          rw [← cfc_mul (R := ℝ) _ _ ρ (ρ.finite_real_spectrum.continuousOn _)
            (ρ.finite_real_spectrum.continuousOn _)]
    _ = cfc (fun _ : ℝ ↦ (0 : ℝ)) ρ := by
          refine cfc_congr fun t _ ↦ ?_
          by_cases h : t = 0 <;> simp [h]
    _ = 0 := cfc_const_zero ℝ ρ

/-- Any Hermitian matrix `σ` whose support is contained in `supp(ρ)` is fixed by right
multiplication with `Π_ρ`. -/
theorem mul_suppProj_of_supportLE {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hsupp : SupportLE σ ρ) : σ * suppProj ρ = σ := by
  suffices hzero : σ * (1 - suppProj ρ) = 0 by
    have hsub : σ - σ * suppProj ρ = 0 := by simpa [Matrix.mul_sub] using hzero
    exact (sub_eq_zero.mp hsub).symm
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  apply hsupp
  rw [Matrix.mulVec_mulVec, mul_one_sub_suppProj hρ, Matrix.zero_mulVec]

/-- Any Hermitian matrix `σ` whose support is contained in `supp(ρ)` is fixed by left
multiplication with `Π_ρ`. -/
theorem suppProj_mul_of_supportLE {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.IsHermitian) (hsupp : SupportLE σ ρ) : suppProj ρ * σ = σ := by
  have h1 := mul_suppProj_of_supportLE hρ hsupp
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, posSemidef_suppProj.isHermitian.eq, hσ.eq] at h2
  exact h2

/-- `(1 - Π_ρ) σ = 0` whenever `σ` is Hermitian with `SupportLE σ ρ`. -/
theorem one_sub_suppProj_mul_of_supportLE {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.IsHermitian) (hsupp : SupportLE σ ρ) : (1 - suppProj ρ) * σ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, suppProj_mul_of_supportLE hρ hσ hsupp, sub_self]

/-- On `PosDef` (or full-support) matrices, `suppProj` equals `1`. -/
theorem suppProj_eq_one_of_posDef {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) : suppProj ρ = 1 := by
  have hsa := hρ.posSemidef.isHermitian.isSelfAdjoint
  have h1 : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) ρ :=
    (cfc_const (R := ℝ) (1 : ℝ) ρ (ha := hsa)).symm
  rw [suppProj_eq_cfc, h1]
  refine cfc_congr fun t ht ↦ ?_
  have ht_pos : 0 < t := by
    have hsp := Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hρ.posSemidef.isHermitian
    rw [hsp] at ht
    obtain ⟨i, rfl⟩ := ht
    exact hρ.eigenvalues_pos i
  simp [ht_pos.ne']

/-- For `ρ = c • 1` with `c > 0`, `invSqrtPosSemidef ρ = (√c)⁻¹ • 1`. -/
theorem invSqrtPosSemidef_smul_one {c : ℝ} :
    invSqrtPosSemidef ((c : ℂ) • (1 : Matrix ι ι ℂ)) =
      ((Real.sqrt c)⁻¹ : ℂ) • (1 : Matrix ι ι ℂ) := by
  have hsa : IsSelfAdjoint ((c : ℂ) • (1 : Matrix ι ι ℂ)) := by
    change ((c : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = _
    simp [Matrix.conjTranspose_smul]
  have hspec : spectrum ℝ ((c : ℂ) • (1 : Matrix ι ι ℂ)) ⊆ {c} := by
    intro t ht
    rw [Set.mem_singleton_iff]
    by_contra hne
    rw [spectrum.mem_iff] at ht
    apply ht
    have hunit : IsUnit ((t - c : ℂ) • (1 : Matrix ι ι ℂ)) := by
      have hneC : (t - c : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
      exact (IsUnit.mk0 _ hneC).pow _
    have heq : algebraMap ℝ (Matrix ι ι ℂ) t - (c : ℂ) • (1 : Matrix ι ι ℂ) =
        (t - c : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [Algebra.algebraMap_eq_smul_one, sub_smul]
      simp
    rwa [heq]
  have hcConst :
      invSqrtPosSemidef ((c : ℂ) • (1 : Matrix ι ι ℂ)) =
        cfc (fun _ : ℝ ↦ (Real.sqrt c)⁻¹) ((c : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [invSqrtPosSemidef_eq_cfc]
    refine cfc_congr fun t ht ↦ ?_
    rw [Set.mem_singleton_iff.mp (hspec ht)]
  rw [hcConst, cfc_const (R := ℝ) (Real.sqrt c)⁻¹ _ (ha := hsa),
    Algebra.algebraMap_eq_smul_one]
  ext i j
  simp [Complex.real_smul]

end FunctionalCalculus

/-! ### Pretty Good Measurement POVM -/

section PGMConstruction

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- The Pretty Good Measurement (PGM) POVM `{Q_y}` for an ensemble `{(P_x, ρ_x)}`
(`main.tex:242-246`). On `supp(ρ)` it equals `P_y ρ^{-1/2} ρ_y ρ^{-1/2}`; on `ker(ρ)` it adds
`P_y (I - Π_ρ)` so that `∑_y Q_y = I` holds unconditionally while preserving all measurement
probabilities on states in `supp(ρ)` and commuting with marginalization. -/
@[expose] noncomputable def pgmPOVM (P : PMF X) (ρ : X → Matrix ι ι ℂ)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) : POVM X ι where
  effect y := (P y).toReal •
    (invSqrtPosSemidef (ensembleAvg P ρ) * ρ y * invSqrtPosSemidef (ensembleAvg P ρ) +
      (1 - suppProj (ensembleAvg P ρ)))
  posSemidef y := by
    have havg := (isDensityMatrix_ensembleAvg P hρ).posSemidef
    have hinv := (posSemidef_invSqrtPosSemidef (ρ := ensembleAvg P ρ)).isHermitian
    have h1 : (invSqrtPosSemidef (ensembleAvg P ρ) * ρ y *
        invSqrtPosSemidef (ensembleAvg P ρ)).PosSemidef := by
      have hconj := (hρ y).posSemidef.mul_mul_conjTranspose_same
        (invSqrtPosSemidef (ensembleAvg P ρ))
      rwa [hinv.eq] at hconj
    exact (h1.add (posSemidef_one_sub_suppProj havg)).smul ENNReal.toReal_nonneg
  sum_effect := by
    have havg := (isDensityMatrix_ensembleAvg P hρ).posSemidef
    have hsum1 :
        ∑ y : X, (P y).toReal •
          (invSqrtPosSemidef (ensembleAvg P ρ) * ρ y * invSqrtPosSemidef (ensembleAvg P ρ)) =
          suppProj (ensembleAvg P ρ) := by
      calc
        ∑ y : X, (P y).toReal •
            (invSqrtPosSemidef (ensembleAvg P ρ) * ρ y * invSqrtPosSemidef (ensembleAvg P ρ))
            = invSqrtPosSemidef (ensembleAvg P ρ) * (∑ y : X, (P y).toReal • ρ y) *
                invSqrtPosSemidef (ensembleAvg P ρ) := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp
        _ = suppProj (ensembleAvg P ρ) := invSqrt_mul_self_mul_invSqrt havg
    have hsum2 :
        ∑ y : X, (P y).toReal • (1 - suppProj (ensembleAvg P ρ)) =
          1 - suppProj (ensembleAvg P ρ) := by
      rw [← Finset.sum_smul, Cslib.Probability.PMF.sum_toReal P, one_smul]
    simp_rw [smul_add, Finset.sum_add_distrib, hsum1, hsum2, add_sub_cancel]

/-- Explicit effect formula for the PGM. -/
theorem pgmPOVM_effect (P : PMF X) (ρ : X → Matrix ι ι ℂ) (hρ : ∀ x, IsDensityMatrix (ρ x))
    (y : X) :
    (pgmPOVM P ρ hρ).effect y = (P y).toReal •
      (invSqrtPosSemidef (ensembleAvg P ρ) * ρ y * invSqrtPosSemidef (ensembleAvg P ρ) +
        (1 - suppProj (ensembleAvg P ρ))) :=
  rfl

omit [DecidableEq ι] in
/-- Every supported state `ρ x` has support contained in `supp(ensembleAvg P ρ)`. -/
theorem supportLE_ensembleAvg (P : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {x : X} (hx : x ∈ P.support) :
    SupportLE (ρ x) (ensembleAvg P ρ) := by
  intro v hv
  have hnz : (P x).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hx, P.apply_ne_top x⟩
  exact (Matrix.mulVec_sum_smul_eq_zero_iff Finset.univ (fun y ↦ (P y).toReal) ρ
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun y _ ↦ (hρ y).posSemidef) v).mp hv x
    (Finset.mem_univ x) hnz

/-- On any supported state `ρ x`, the PGM outcome probability equals the standard formula
`P_y Re(Tr(ρ^{-1/2} ρ_y ρ^{-1/2} ρ_x))`. -/
theorem pgmPOVM_densityProb_of_mem_support (P : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {x : X} (hx : x ∈ P.support) (y : X) :
    (pgmPOVM P ρ hρ).densityProb (ρ x) y =
      (P y).toReal * (invSqrtPosSemidef (ensembleAvg P ρ) * ρ y *
        invSqrtPosSemidef (ensembleAvg P ρ) * ρ x).trace.re := by
  have havg := (isDensityMatrix_ensembleAvg P hρ).posSemidef
  have hsupp := supportLE_ensembleAvg P hρ hx
  have hker : (1 - suppProj (ensembleAvg P ρ)) * ρ x = 0 :=
    one_sub_suppProj_mul_of_supportLE havg (hρ x).posSemidef.isHermitian hsupp
  rw [POVM.densityProb, pgmPOVM_effect, Matrix.smul_mul, Matrix.add_mul, hker, add_zero,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Explicit trace formula for the PGM average-case success probability
`p_PGM = ∑_x Re(Tr(ρ^{-1/2} (P_x ρ_x) ρ^{-1/2} (P_x ρ_x)))`. -/
theorem ensembleSuccessProb_pgmPOVM (P : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    ensembleSuccessProb P ρ (pgmPOVM P ρ hρ) =
      ∑ x : X, (invSqrtPosSemidef (ensembleAvg P ρ) * ((P x).toReal • ρ x) *
        invSqrtPosSemidef (ensembleAvg P ρ) * ((P x).toReal • ρ x)).trace.re := by
  rw [ensembleSuccessProb_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ P.support
  · rw [pgmPOVM_densityProb_of_mem_support P hρ hx x]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · have hz : (P x).toReal = 0 := by simp [(P.apply_eq_zero_iff x).mpr hx]
    simp [hz]

end PGMConstruction

/-! ### Two-state PGM lower bound (Eq. (1), `main.tex:259-261`) -/

section TwoStatePGMBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem trace_conjTranspose_mul_sq_le (A B : Matrix ι ι ℂ) :
    ((Aᴴ * B).trace.re) ^ 2 ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by
  let u : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (fun p : ι × ι ↦ A p.1 p.2)
  let v : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (fun p : ι × ι ↦ B p.1 p.2)
  have hinner : ⟪u, v⟫_ℂ = (Aᴴ * B).trace := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [u, v, Matrix.conjTranspose_apply, mul_comm]
  have hnorm_sq (M : Matrix ι ι ℂ) :
      ‖(WithLp.toLp 2 (fun p : ι × ι ↦ M p.1 p.2) : EuclideanSpace ℂ (ι × ι))‖ ^ 2 =
        (Mᴴ * M).trace.re := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Matrix.trace, Complex.re_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, mul_comm]
    change ‖M i j‖ ^ 2 = (M i j * (starRingEnd ℂ) (M i j)).re
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
  have hre : |(Aᴴ * B).trace.re| ≤ ‖(Aᴴ * B).trace‖ := Complex.abs_re_le_norm _
  have h1 : |(Aᴴ * B).trace.re| ≤ ‖u‖ * ‖v‖ := by
    rw [← hinner]
    exact (Complex.abs_re_le_norm ⟪u, v⟫_ℂ).trans hcs
  have h2 : ((Aᴴ * B).trace.re) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc
    ((Aᴴ * B).trace.re) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := h2
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ = (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by rw [hnorm_sq A, hnorm_sq B]

private noncomputable def fourthRoot (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) ρ

private noncomputable def invFourthRoot (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ (Real.sqrt (Real.sqrt t))⁻¹) ρ

private theorem fourthRoot_mul_invFourthRoot {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    fourthRoot ρ * invFourthRoot ρ = suppProj ρ := by
  have hc1 : ContinuousOn (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  have hc2 : ContinuousOn (fun t : ℝ ↦ (Real.sqrt (Real.sqrt t))⁻¹) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  rw [fourthRoot, invFourthRoot, ← cfc_mul (R := ℝ) _ _ ρ hc1 hc2, suppProj_eq_cfc]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_posSemidef hρ ht
  by_cases h : t = 0
  · simp [h]
  · have hpos : 0 < Real.sqrt (Real.sqrt t) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne ht0 (Ne.symm h)))
    rw [ite_eq_right h, mul_inv_cancel₀ hpos.ne']

private theorem invFourthRoot_mul_fourthRoot {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    invFourthRoot ρ * fourthRoot ρ = suppProj ρ := by
  have hc1 : ContinuousOn (fun t : ℝ ↦ (Real.sqrt (Real.sqrt t))⁻¹) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  have hc2 : ContinuousOn (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  rw [invFourthRoot, fourthRoot, ← cfc_mul (R := ℝ) _ _ ρ hc1 hc2, suppProj_eq_cfc]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_posSemidef hρ ht
  by_cases h : t = 0
  · simp [h]
  · have hpos : 0 < Real.sqrt (Real.sqrt t) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne ht0 (Ne.symm h)))
    rw [ite_eq_right h, inv_mul_cancel₀ hpos.ne']

private theorem invFourthRoot_mul_self {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    invFourthRoot ρ * invFourthRoot ρ = invSqrtPosSemidef ρ := by
  have hc : ContinuousOn (fun t : ℝ ↦ (Real.sqrt (Real.sqrt t))⁻¹) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  rw [invFourthRoot, ← cfc_mul (R := ℝ) _ _ ρ hc hc, invSqrtPosSemidef_eq_cfc]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_posSemidef hρ ht
  rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg t)]

private theorem fourthRoot_mul_self {ρ : Matrix ι ι ℂ} :
    fourthRoot ρ * fourthRoot ρ = cfc Real.sqrt ρ := by
  have hc : ContinuousOn (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) (spectrum ℝ ρ) :=
    ρ.finite_real_spectrum.continuousOn _
  rw [fourthRoot, ← cfc_mul (R := ℝ) _ _ ρ hc hc]
  refine cfc_congr fun t _ ↦ Real.mul_self_sqrt (Real.sqrt_nonneg t)

private theorem cfc_sqrt_mul_self {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    cfc Real.sqrt ρ * cfc Real.sqrt ρ = ρ := by
  have hc : ContinuousOn Real.sqrt (spectrum ℝ ρ) := ρ.finite_real_spectrum.continuousOn _
  rw [← cfc_mul (R := ℝ) _ _ ρ hc hc]
  have hid : ρ = cfc (fun t : ℝ ↦ t) ρ := (cfc_id' ℝ ρ (ha := hρ.isHermitian.isSelfAdjoint)).symm
  conv_rhs => rw [hid]
  refine cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_posSemidef hρ ht)

/-- **Eq. (1)** (`main.tex:259-261`, Renes 2004 / Barnum–Knill): for any 2-state quantum ensemble
`{(P_b, ρ_b)}_{b ∈ Bool}` and any 2-outcome POVM `M`, the PGM achieves
`p_PGM ≥ p_M^2 + (1 - p_M)^2`. -/
theorem two_state_pgm_success_ge_of_povm (P : PMF Bool) {ρ : Bool → Matrix ι ι ℂ}
    (hρ : ∀ b, IsDensityMatrix (ρ b)) (M : POVM Bool ι) :
    ensembleSuccessProb P ρ M ^ 2 + (1 - ensembleSuccessProb P ρ M) ^ 2 ≤
      ensembleSuccessProb P ρ (pgmPOVM P ρ hρ) := by
  set ρAvg := ensembleAvg P ρ
  have havgD : IsDensityMatrix ρAvg := isDensityMatrix_ensembleAvg P hρ
  have havg : ρAvg.PosSemidef := havgD.posSemidef
  set σ₀ := (P false).toReal • ρ false
  set σ₁ := (P true).toReal • ρ true
  have hσ₀ : σ₀.PosSemidef := (hρ false).posSemidef.smul ENNReal.toReal_nonneg
  have hσ₁ : σ₁.PosSemidef := (hρ true).posSemidef.smul ENNReal.toReal_nonneg
  have hsum : σ₀ + σ₁ = ρAvg := by
    simp [ρAvg, ensembleAvg_eq_sum, σ₀, σ₁, add_comm]
  set Δ := σ₀ - σ₁
  have hΔH : Δ.IsHermitian := hσ₀.isHermitian.sub hσ₁.isHermitian
  have hsupp₀ : SupportLE σ₀ ρAvg := SupportLE.of_le hσ₀ (by
    rw [Matrix.le_iff, ← hsum, add_sub_cancel_left]; exact hσ₁)
  have hsupp₁ : SupportLE σ₁ ρAvg := SupportLE.of_le hσ₁ (by
    rw [Matrix.le_iff, ← hsum, add_sub_cancel_right]; exact hσ₀)
  have hsuppΔ : SupportLE Δ ρAvg := fun v hv ↦ by
    rw [Matrix.sub_mulVec, hsupp₀ v hv, hsupp₁ v hv, sub_self]
  set R := invSqrtPosSemidef ρAvg
  set A := fourthRoot ρAvg
  set B := invFourthRoot ρAvg
  have hAH : A.IsHermitian := isHermitian_cfc_real _
  have hBH : B.IsHermitian := isHermitian_cfc_real _
  -- Step 1: express p_PGM = 1/2 + (1/2) ‖ρ^{-1/4} Δ ρ^{-1/4}‖_F^2.
  have hPGM_eq : ensembleSuccessProb P ρ (pgmPOVM P ρ hρ) =
      1 / 2 + (1 / 2) * ((B * Δ * B)ᴴ * (B * Δ * B)).trace.re := by
    rw [ensembleSuccessProb_pgmPOVM P hρ, Fintype.sum_bool]
    have hσ₀_eq : σ₀ = ((2 : ℂ)⁻¹) • (ρAvg + Δ) := by
      ext i j; simp [← hsum, Δ]; ring
    have hσ₁_eq : σ₁ = ((2 : ℂ)⁻¹) • (ρAvg - Δ) := by
      ext i j; simp [← hsum, Δ]; ring
    have hterm_sum :
        (R * σ₁ * R * σ₁).trace + (R * σ₀ * R * σ₀).trace =
          ((2 : ℂ)⁻¹) * ((R * ρAvg * R * ρAvg).trace + (R * Δ * R * Δ).trace) := by
      rw [hσ₀_eq, hσ₁_eq]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.trace_add, Matrix.trace_sub]
      ring
    have htr1 : (R * ρAvg * R * ρAvg).trace = 1 := by
      rw [invSqrt_mul_self_mul_invSqrt havg,
        suppProj_mul_of_supportLE havg havg.isHermitian (SupportLE.refl _), havgD.trace_eq_one]
    have htr2 : (R * Δ * R * Δ).trace = ((B * Δ * B)ᴴ * (B * Δ * B)).trace := by
      have hBΔH : (B * Δ * B)ᴴ = B * Δ * B := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hBH.eq, hΔH.eq, Matrix.mul_assoc]
      rw [hBΔH]
      calc
        (R * Δ * R * Δ).trace = ((B * B) * Δ * (B * B) * Δ).trace := by
          rw [invFourthRoot_mul_self havg]
        _ = (B * (B * Δ * B * B * Δ)).trace := by simp only [Matrix.mul_assoc]
        _ = (B * Δ * B * B * Δ * B).trace := by
          rw [Matrix.trace_mul_comm B]
        _ = (B * Δ * B * (B * Δ * B)).trace := by simp only [Matrix.mul_assoc]
    have hre := congrArg Complex.re hterm_sum
    rw [Complex.add_re, htr1, htr2] at hre
    have hhalf : (((2 : ℂ)⁻¹) * (1 + ((B * Δ * B)ᴴ * (B * Δ * B)).trace)).re =
        1 / 2 + 1 / 2 * ((B * Δ * B)ᴴ * (B * Δ * B)).trace.re := by
      have hinv2 : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
      rw [hinv2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, Complex.one_re]
      ring
    exact hre.trans hhalf
  -- Step 2: express 2 p_M - 1 = Re(Tr(O Δ)) where O = M.observable = M_0 - M_1.
  set O := M.observable
  have hOH : O.IsHermitian := M.isHermitian_observable
  have h2pM : 2 * ensembleSuccessProb P ρ M - 1 = (O * Δ).trace.re := by
    have hM0 : M.effect false = (2⁻¹ : ℂ) • (1 + O) := by
      have hsumM := M.sum_effect
      rw [Fintype.sum_bool] at hsumM
      have hobs : O = M.effect false - M.effect true := rfl
      ext i j
      have h1 := congrFun (congrFun hsumM i) j
      have h2 := congrFun (congrFun hobs i) j
      simp only [Matrix.add_apply, Matrix.sub_apply] at h1 h2
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      linear_combination (2⁻¹ : ℂ) * h1 - (2⁻¹ : ℂ) * h2
    have hM1 : M.effect true = (2⁻¹ : ℂ) • (1 - O) := by
      have hsumM := M.sum_effect
      rw [Fintype.sum_bool] at hsumM
      have hobs : O = M.effect false - M.effect true := rfl
      ext i j
      have h1 := congrFun (congrFun hsumM i) j
      have h2 := congrFun (congrFun hobs i) j
      simp only [Matrix.add_apply, Matrix.sub_apply] at h1 h2
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination (2⁻¹ : ℂ) * h1 + (2⁻¹ : ℂ) * h2
    have hpM_eq :
        ensembleSuccessProb P ρ M = (M.effect false * σ₀ + M.effect true * σ₁).trace.re := by
      rw [ensembleSuccessProb_eq_sum, Fintype.sum_bool, Matrix.trace_add, Complex.add_re]
      simp only [POVM.densityProb, σ₀, σ₁, Matrix.mul_smul, Matrix.trace_smul,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hpM_eq, hM0, hM1]
    have hcomb :
        (2⁻¹ : ℂ) • (1 + O) * σ₀ + (2⁻¹ : ℂ) • (1 - O) * σ₁ =
          (2⁻¹ : ℂ) • (ρAvg + O * Δ) := by
      simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, ← hsum, Δ,
        Matrix.mul_sub]
      ext i j; simp; ring
    rw [hcomb, Matrix.trace_smul, Matrix.trace_add, havgD.trace_eq_one]
    have hinv2 : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    rw [smul_eq_mul, hinv2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_re, Complex.one_re]
    ring
  -- Step 3: Tr(O Δ) = Tr((A O A)ᴴ (B Δ B)) and Cauchy-Schwarz.
  have htrOΔ : (O * Δ).trace = ((A * O * A)ᴴ * (B * Δ * B)).trace := by
    have hAOAH : (A * O * A)ᴴ = A * O * A := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAH.eq, hOH.eq, Matrix.mul_assoc]
    have hΔfix : suppProj ρAvg * Δ * suppProj ρAvg = Δ := by
      rw [suppProj_mul_of_supportLE havg hΔH hsuppΔ, mul_suppProj_of_supportLE havg hsuppΔ]
    rw [hAOAH]
    calc
      (O * Δ).trace = (O * (suppProj ρAvg * Δ * suppProj ρAvg)).trace := by rw [hΔfix]
      _ = (O * ((A * B) * Δ * (B * A))).trace := by
            rw [fourthRoot_mul_invFourthRoot havg, invFourthRoot_mul_fourthRoot havg]
      _ = ((O * A * B * Δ * B) * A).trace := by simp only [Matrix.mul_assoc]
      _ = (A * (O * A * B * Δ * B)).trace := Matrix.trace_mul_comm _ A
      _ = (A * O * A * (B * Δ * B)).trace := by simp only [Matrix.mul_assoc]
  -- Step 4: ‖A O A‖_F^2 ≤ 1 via Cauchy-Schwarz and O^2 ≤ 1.
  have hnormAOA : ((A * O * A)ᴴ * (A * O * A)).trace.re ≤ 1 := by
    set S := cfc Real.sqrt ρAvg
    have hSH : S.IsHermitian := isHermitian_cfc_real _
    have hAA : A * A = S := fourthRoot_mul_self
    have hSS : S * S = ρAvg := cfc_sqrt_mul_self havg
    have hAOAH : (A * O * A)ᴴ = A * O * A := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAH.eq, hOH.eq, Matrix.mul_assoc]
    have heq : ((A * O * A)ᴴ * (A * O * A)).trace = ((O * S)ᴴ * (S * O)).trace := by
      rw [hAOAH, Matrix.conjTranspose_mul, hSH.eq, hOH.eq]
      calc
        (A * O * A * (A * O * A)).trace
            = (A * (O * (A * A) * O) * A).trace := by simp only [Matrix.mul_assoc]
        _ = (A * (A * (O * S * O))).trace := by
              rw [hAA, Matrix.trace_mul_comm _ A]
        _ = (S * O * S * O).trace := by
              rw [← Matrix.mul_assoc A A, hAA]; simp only [Matrix.mul_assoc]
        _ = (S * O * (S * O)).trace := by simp only [Matrix.mul_assoc]
    have hOS_sq : ((O * S)ᴴ * (O * S)).trace = (S * (O * O) * S).trace := by
      rw [Matrix.conjTranspose_mul, hSH.eq, hOH.eq]
      simp only [Matrix.mul_assoc]
    have hSO_sq : ((S * O)ᴴ * (S * O)).trace = (S * (O * O) * S).trace := by
      rw [Matrix.conjTranspose_mul, hSH.eq, hOH.eq]
      calc
        (O * S * (S * O)).trace = ((O * (S * S)) * O).trace := by simp only [Matrix.mul_assoc]
        _ = (O * (O * (S * S))).trace := Matrix.trace_mul_comm _ O
        _ = ((O * O) * S * S).trace := by simp only [Matrix.mul_assoc]
        _ = (S * ((O * O) * S)).trace := Matrix.trace_mul_comm _ S
        _ = (S * (O * O) * S).trace := by simp only [Matrix.mul_assoc]
    have hO2_le : (S * (O * O) * S).trace.re ≤ 1 := by
      have hdiff : (S * (1 - O * O) * S).PosSemidef := by
        have := M.posSemidef_one_sub_observable_mul_self.mul_mul_conjTranspose_same S
        rwa [hSH.eq] at this
      have htr_nonneg : 0 ≤ (S * (1 - O * O) * S).trace.re :=
        (Complex.nonneg_iff.mp hdiff.trace_nonneg).1
      have hsplit : (S * (1 - O * O) * S).trace.re = 1 - (S * (O * O) * S).trace.re := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
          hSS, havgD.trace_eq_one, Complex.one_re]
      linarith
    have hcs := trace_conjTranspose_mul_sq_le (O * S) (S * O)
    rw [← heq, hOS_sq, hSO_sq] at hcs
    have hnn : 0 ≤ ((A * O * A)ᴴ * (A * O * A)).trace.re :=
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (A * O * A)).trace_nonneg).1
    have hnn2 : 0 ≤ (S * (O * O) * S).trace.re := by
      rw [← hOS_sq]
      exact (Complex.nonneg_iff.mp
        (Matrix.posSemidef_conjTranspose_mul_self (O * S)).trace_nonneg).1
    nlinarith
  -- Step 5: combine everything!
  have hcsMain := trace_conjTranspose_mul_sq_le (A * O * A) (B * Δ * B)
  rw [← htrOΔ, ← h2pM] at hcsMain
  have hBΔ_nn : 0 ≤ ((B * Δ * B)ᴴ * (B * Δ * B)).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (B * Δ * B)).trace_nonneg).1
  have hsq_le : (2 * ensembleSuccessProb P ρ M - 1) ^ 2 ≤ ((B * Δ * B)ᴴ * (B * Δ * B)).trace.re :=
    hcsMain.trans (by nlinarith)
  rw [hPGM_eq]
  nlinarith

/-- **Eq. (1)** (`main.tex:259-261`): `p_PGM ≥ p_max^2 + (1 - p_max)^2` for any two-state
quantum ensemble. -/
theorem two_state_pgm_success_ge_max (P : PMF Bool) {ρ : Bool → Matrix ι ι ℂ}
    (hρ : ∀ b, IsDensityMatrix (ρ b)) :
    maxSuccessProb P ρ ^ 2 + (1 - maxSuccessProb P ρ) ^ 2 ≤
      ensembleSuccessProb P ρ (pgmPOVM P ρ hρ) := by
  have hbdd : BddAbove (Set.range (ensembleSuccessProb P ρ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    rw [ensembleSuccessProb_eq_sum]
    calc
      ∑ b : Bool, (P b).toReal * M.densityProb (ρ b) b
          ≤ ∑ b : Bool, (P b).toReal * 1 := by
            refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hle : M.densityProb (ρ b) b ≤ ∑ c : Bool, M.densityProb (ρ b) c :=
              Finset.single_le_sum (fun c _ ↦ M.densityProb_nonneg (hρ b).posSemidef c)
                (Finset.mem_univ b)
            rwa [M.sum_densityProb, (hρ b).trace_eq_one, Complex.one_re] at hle
      _ = 1 := by
            simp_rw [mul_one]
            exact Cslib.Probability.PMF.sum_toReal P
  have hne : (Set.range (ensembleSuccessProb P ρ)).Nonempty :=
    ⟨_, ⟨POVM.const false, rfl⟩⟩
  by_contra hlt
  push Not at hlt
  set g := ensembleSuccessProb P ρ (pgmPOVM P ρ hρ)
  set m := maxSuccessProb P ρ
  -- Continuity of t ↦ t^2 + (1 - t)^2 at m gives a witness M with g < p_M^2 + (1 - p_M)^2.
  have hcont : Continuous (fun t : ℝ ↦ t ^ 2 + (1 - t) ^ 2) := by fun_prop
  have hopen : IsOpen {t : ℝ | g < t ^ 2 + (1 - t) ^ 2} :=
    isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen m hlt
  obtain ⟨y, ⟨M, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (sub_lt_self m hδ_pos)
  have hle_m : ensembleSuccessProb P ρ M ≤ m := le_csSup hbdd ⟨M, rfl⟩
  have hdist : dist (ensembleSuccessProb P ρ M) m < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_m)]
    linarith
  have hbad : g < ensembleSuccessProb P ρ M ^ 2 + (1 - ensembleSuccessProb P ρ M) ^ 2 :=
    hδ hdist
  linarith [two_state_pgm_success_ge_of_povm P hρ M]

end TwoStatePGMBound

/-! ### Footnote 2: Nayak's full-identification bound (`main.tex:196`) -/

section NayakFootnote

/-- **Footnote 2** (`main.tex:196`): for any collection of `m`-qubit states
`{ρ_x}_{x ∈ {0,1}^n}` and any `2^n`-outcome POVM `{Q_y}`, `∑_x Tr(Q_x ρ_x) ≤ 2^m`. -/
theorem nayak_sum_identification_le {n m : ℕ}
    (ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hρ : ∀ x, IsDensityMatrix (ρ x))
    (Q : POVM (Fin n → Bool) (Fin m → Bool)) :
    ∑ x : Fin n → Bool, Q.densityProb (ρ x) x ≤ (2 : ℝ) ^ m := by
  have hterm (x : Fin n → Bool) : Q.densityProb (ρ x) x ≤ (Q.effect x).trace.re := by
    have hI : (1 - ρ x).PosSemidef := by
      have hH := (hρ x).posSemidef.isHermitian
      have hle1 (i : Fin m → Bool) : hH.eigenvalues i ≤ 1 := by
        have hsum : ∑ j, hH.eigenvalues j = 1 := by
          have ht := hH.trace_eq_sum_eigenvalues
          rw [(hρ x).trace_eq_one] at ht
          have hre := congrArg Complex.re ht
          simpa using hre.symm
        calc
          hH.eigenvalues i ≤ ∑ j, hH.eigenvalues j :=
            Finset.single_le_sum (fun j _ ↦ (hρ x).posSemidef.eigenvalues_nonneg j)
              (Finset.mem_univ i)
          _ = 1 := hsum
      have hspec : (1 : Matrix _ _ ℂ) - ρ x = cfc (fun t : ℝ ↦ 1 - t) (ρ x) := by
        have h1 : (1 : Matrix _ _ ℂ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) (ρ x) :=
          (cfc_const (R := ℝ) (1 : ℝ) (ρ x) (ha := hH.isSelfAdjoint)).symm
        have hid : ρ x = cfc (fun t : ℝ ↦ t) (ρ x) :=
          (cfc_id' ℝ (ρ x) (ha := hH.isSelfAdjoint)).symm
        conv_lhs => arg 1; rw [h1]
        conv_lhs => arg 2; rw [hid]
        rw [← cfc_sub (R := ℝ) (a := ρ x)
          (hf := (ρ x).finite_real_spectrum.continuousOn _)
          (hg := (ρ x).finite_real_spectrum.continuousOn _)]
      rw [hspec]
      refine posSemidef_cfc_real fun t ht ↦ ?_
      rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hH] at ht
      obtain ⟨i, rfl⟩ := ht
      linarith [hle1 i]
    have hnn : 0 ≤ (Q.effect x * (1 - ρ x)).trace.re :=
      (Complex.nonneg_iff.mp ((Q.posSemidef x).trace_mul_nonneg hI)).1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at hnn
    rw [POVM.densityProb]
    linarith
  calc
    ∑ x : Fin n → Bool, Q.densityProb (ρ x) x
        ≤ ∑ x : Fin n → Bool, (Q.effect x).trace.re := Finset.sum_le_sum fun x _ ↦ hterm x
    _ = ((∑ x : Fin n → Bool, Q.effect x).trace).re := by
          rw [← Complex.re_sum, ← Matrix.trace_sum]
    _ = (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ).trace.re := by rw [Q.sum_effect]
    _ = (2 : ℝ) ^ m := by
          rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          norm_cast

/-- **Footnote 2** (`main.tex:196`): under the uniform distribution on
`{0, 1}^n`, the average probability of identifying `x` exactly from an `m`-qubit encoding is at
most `2^m / 2^n`. -/
theorem nayak_full_identification_bound {n m : ℕ}
    (ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hρ : ∀ x, IsDensityMatrix (ρ x))
    (Q : POVM (Fin n → Bool) (Fin m → Bool)) :
    ensembleSuccessProb (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) ρ Q ≤
      (2 : ℝ) ^ m / (2 : ℝ) ^ n := by
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [ensembleSuccessProb_eq_sum]
  have hrewrite :
      ∑ x : Fin n → Bool,
          (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool) x).toReal *
            Q.densityProb (ρ x) x =
        (∑ x : Fin n → Bool, Q.densityProb (ρ x) x) / (2 : ℝ) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hcard, div_eq_inv_mul]
  rw [hrewrite]
  exact div_le_div_of_nonneg_right (nayak_sum_identification_le ρ hρ Q) hpos.le

end NayakFootnote

/-! ### Section 3: Theorem 2 (`\label{th:QRACmostbitsavcase}`, `main.tex:518-546`) -/

section AverageCase

/-- Per-bit PGM error bound (`main.tex:527-540`): for any `(n, m, p)`-QRAC with `1/2 ≤ p`, any
prior `P` on `{0, 1}^n`, and any coordinate `i : Fin n`, the PGM output `y` disagrees with `x` at
bit `i` with probability at most `2 p (1 - p)`. -/
theorem qrac_pgm_bit_error_le {n m : ℕ} {p : ℝ} (hp : 1 / 2 ≤ p) (C : QRAC n m p)
    (P : PMF (Fin n → Bool)) (i : Fin n) :
    (∑ x : Fin n → Bool, (P x).toReal *
      ∑ y : Fin n → Bool, if y i ≠ x i then
        (pgmPOVM P C.encode C.isDensityMatrix).densityProb (C.encode x) y else 0) ≤
      2 * p * (1 - p) := by
  have hp1 : p ≤ 1 := C.prob_le_one (Nat.pos_of_ne_zero (Fin.pos i).ne')
  set Q := pgmPOVM P C.encode C.isDensityMatrix
  set F : POVM Bool (Fin m → Bool) := Q.map (fun y : Fin n → Bool ↦ y i)
  have hF_prob (x : Fin n → Bool) (b : Bool) :
      F.densityProb (C.encode x) b =
        ∑ y : Fin n → Bool, if y i = b then Q.densityProb (C.encode x) y else 0 := by
    rw [POVM.densityProb, POVM.map_effect, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
      Finset.sum_filter]
    rfl
  have herr_eq_one_sub :
      (∑ x : Fin n → Bool, (P x).toReal *
          ∑ y : Fin n → Bool, if y i ≠ x i then Q.densityProb (C.encode x) y else 0) =
        1 - ∑ x : Fin n → Bool, (P x).toReal * F.densityProb (C.encode x) (x i) := by
    have hsplit (x : Fin n → Bool) :
        (∑ y : Fin n → Bool, if y i ≠ x i then Q.densityProb (C.encode x) y else 0) =
          1 - F.densityProb (C.encode x) (x i) := by
      have htot : ∑ y : Fin n → Bool, Q.densityProb (C.encode x) y = 1 := by
        rw [Q.sum_densityProb, (C.isDensityMatrix x).trace_eq_one, Complex.one_re]
      rw [hF_prob]
      have hadd :
          (∑ y : Fin n → Bool, if y i = x i then Q.densityProb (C.encode x) y else 0) +
          (∑ y : Fin n → Bool, if y i ≠ x i then Q.densityProb (C.encode x) y else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← htot]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases h : y i = x i <;> simp [h]
      linarith
    simp_rw [hsplit, mul_sub, mul_one, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal P]
  rw [herr_eq_one_sub]
  suffices hacc : p ^ 2 + (1 - p) ^ 2 ≤
      ∑ x : Fin n → Bool, (P x).toReal * F.densityProb (C.encode x) (x i) by
    nlinarith
  set Pb : PMF Bool := P.map (fun x : Fin n → Bool ↦ x i)
  have hPb_toReal (b : Bool) :
      (Pb b).toReal = ∑ x : Fin n → Bool, if x i = b then (P x).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [P.apply_ne_top])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : b = x i
    · subst h; simp
    · have h' : x i ≠ b := Ne.symm h; simp [h, h']
  -- Handle degenerate cases where P_0 = 0 or P_1 = 0 first.
  by_cases hboth : Pb false ≠ 0 ∧ Pb true ≠ 0
  · -- Both bit values occur with positive probability; form the 2-state conditional ensemble.
    have hPb_pos (b : Bool) : 0 < (Pb b).toReal := by
      cases b
      · exact ENNReal.toReal_pos hboth.1 (Pb.apply_ne_top false)
      · exact ENNReal.toReal_pos hboth.2 (Pb.apply_ne_top true)
    let ρb (b : Bool) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
      ((Pb b).toReal)⁻¹ • ∑ x : Fin n → Bool, if x i = b then (P x).toReal • C.encode x else 0
    have hρb_dens (b : Bool) : IsDensityMatrix (ρb b) := by
      constructor
      · refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (hPb_pos b).le)
        refine Matrix.posSemidef_sum Finset.univ fun x _ ↦ ?_
        split_ifs
        · exact (C.isDensityMatrix x).posSemidef.smul ENNReal.toReal_nonneg
        · exact Matrix.PosSemidef.zero
      · dsimp only [ρb]
        rw [Matrix.trace_smul, Matrix.trace_sum]
        have htr :
            (∑ x : Fin n → Bool,
              (if x i = b then (P x).toReal • C.encode x else 0).trace) = ((Pb b).toReal : ℂ) := by
          rw [hPb_toReal b]
          push_cast
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs
          · rw [Matrix.trace_smul, (C.isDensityMatrix x).trace_eq_one, Complex.real_smul, mul_one]
          · simp
        rw [htr, Complex.real_smul, Complex.ofReal_inv]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hPb_pos b).ne')
    have hsum_b (b : Bool) :
        (Pb b).toReal • ρb b =
          ∑ x : Fin n → Bool, if x i = b then (P x).toReal • C.encode x else 0 := by
      dsimp only [ρb]
      rw [smul_smul, mul_inv_cancel₀ (hPb_pos b).ne', one_smul]
    have havg_eq : ensembleAvg Pb ρb = ensembleAvg P C.encode := by
      rw [ensembleAvg_eq_sum, Fintype.sum_bool, hsum_b true, hsum_b false,
        ← Finset.sum_add_distrib, ensembleAvg_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases x i <;> simp
    -- Key identity: the marginalized POVM F is literally the 2-state PGM for (Pb, ρb).
    have hF_eq : F = pgmPOVM Pb ρb hρb_dens := by
      apply POVM.ext
      intro b
      rw [POVM.map_effect, pgmPOVM_effect, havg_eq]
      have hsumQ :
          ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ y i = b), Q.effect y =
            ∑ y : Fin n → Bool, if y i = b then Q.effect y else 0 := by
        rw [Finset.sum_filter]
      rw [hsumQ]
      have hterm (y : Fin n → Bool) :
          (if y i = b then Q.effect y else 0) =
            invSqrtPosSemidef (ensembleAvg P C.encode) *
              (if y i = b then (P y).toReal • C.encode y else 0) *
              invSqrtPosSemidef (ensembleAvg P C.encode) +
            (if y i = b then (P y).toReal else 0) • (1 - suppProj (ensembleAvg P C.encode)) := by
        by_cases hy : y i = b
        · simp [hy, Q, pgmPOVM_effect, smul_add]
        · simp [hy]
      simp_rw [hterm, Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
        ← Finset.sum_smul]
      rw [← hsum_b b, ← hPb_toReal b, smul_add, Matrix.mul_smul, Matrix.smul_mul]
    -- Relate bit accuracy of Q to ensembleSuccessProb of F on (Pb, ρb).
    have hacc_eq :
        (∑ x : Fin n → Bool, (P x).toReal * F.densityProb (C.encode x) (x i)) =
          ensembleSuccessProb Pb ρb F := by
      rw [ensembleSuccessProb_eq_sum, Fintype.sum_bool]
      have hpart (b : Bool) :
          (Pb b).toReal * F.densityProb (ρb b) b =
            ∑ x : Fin n → Bool,
              if x i = b then (P x).toReal * F.densityProb (C.encode x) b else 0 := by
        rw [← F.densityProb_smul, hsum_b b, POVM.densityProb, Matrix.mul_sum, Matrix.trace_sum,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs
        · rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, POVM.densityProb]
        · simp
      rw [hpart true, hpart false, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases hx : x i <;> simp
    -- Use QRAC decoder M_i for coordinate i.
    obtain ⟨M, hM⟩ := C.decodable i
    have hM_ge_p : p ≤ ensembleSuccessProb Pb ρb M := by
      have hMb (b : Bool) : p ≤ M.densityProb (ρb b) b := by
        have h1 : (Pb b).toReal * p ≤ (Pb b).toReal * M.densityProb (ρb b) b := by
          rw [← M.densityProb_smul, hsum_b b, POVM.densityProb, Matrix.mul_sum, Matrix.trace_sum,
            Complex.re_sum, hPb_toReal b, Finset.sum_mul]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          split_ifs with hx
          · rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            have := hM x
            rw [hx, POVM.densityProb] at this
            exact mul_le_mul_of_nonneg_left this ENNReal.toReal_nonneg
          · simp
        exact le_of_mul_le_mul_left h1 (hPb_pos b)
      rw [ensembleSuccessProb_eq_sum]
      calc
        p = (∑ b : Bool, (Pb b).toReal) * p := by rw [Cslib.Probability.PMF.sum_toReal Pb, one_mul]
        _ = ∑ b : Bool, (Pb b).toReal * p := Finset.sum_mul _ _ _
        _ ≤ ∑ b : Bool, (Pb b).toReal * M.densityProb (ρb b) b :=
              Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hMb b) ENNReal.toReal_nonneg
    have hPGM_ge := two_state_pgm_success_ge_of_povm Pb hρb_dens M
    rw [hacc_eq, hF_eq]
    -- Monotonicity of t ↦ t^2 + (1 - t)^2 on [1/2, ∞):
    have hmono : p ^ 2 + (1 - p) ^ 2 ≤
        ensembleSuccessProb Pb ρb M ^ 2 + (1 - ensembleSuccessProb Pb ρb M) ^ 2 := by
      nlinarith
    exact hmono.trans hPGM_ge
  · -- Degenerate case: one of P_0, P_1 is zero, so x_i is deterministic and PGM predicts it with
    -- probability 1 ≥ p^2 + (1 - p)^2.
    have htriv : ∑ x : Fin n → Bool, (P x).toReal * F.densityProb (C.encode x) (x i) = 1 := by
      have hcase : Pb false = 0 ∨ Pb true = 0 := by tauto
      rcases hcase with h0 | h0
      · have hzero (x : Fin n → Bool) (hx : x i = false) : P x = 0 := by
          have hle : P x ≤ Pb false := by
            rw [← hx]; exact Cslib.Probability.PMF.le_map_apply P (fun y : Fin n → Bool ↦ y i) x
          exact le_antisymm (hle.trans (le_of_eq h0)) bot_le
        have hFfalse : F.effect false = 0 := by
          rw [POVM.map_effect]
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hy' : y i = false := (Finset.mem_filter.mp hy).2
          simp [Q, pgmPOVM_effect, hzero y hy']
        have hFtrue : F.effect true = 1 := by
          have hsum := F.sum_effect
          rw [Fintype.sum_bool, hFfalse, add_zero] at hsum
          exact hsum
        calc
          ∑ x : Fin n → Bool, (P x).toReal * F.densityProb (C.encode x) (x i)
              = ∑ x : Fin n → Bool, (P x).toReal := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                cases hx : x i
                · simp [hzero x hx]
                · simp [POVM.densityProb, hFtrue, (C.isDensityMatrix x).trace_eq_one]
          _ = 1 := Cslib.Probability.PMF.sum_toReal P
      · have hzero (x : Fin n → Bool) (hx : x i = true) : P x = 0 := by
          have hle : P x ≤ Pb true := by
            rw [← hx]; exact Cslib.Probability.PMF.le_map_apply P (fun y : Fin n → Bool ↦ y i) x
          exact le_antisymm (hle.trans (le_of_eq h0)) bot_le
        have hFtrue : F.effect true = 0 := by
          rw [POVM.map_effect]
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hy' : y i = true := (Finset.mem_filter.mp hy).2
          simp [Q, pgmPOVM_effect, hzero y hy']
        have hFfalse : F.effect false = 1 := by
          have hsum := F.sum_effect
          rw [Fintype.sum_bool, hFtrue, zero_add] at hsum
          exact hsum
        calc
          ∑ x : Fin n → Bool, (P x).toReal * F.densityProb (C.encode x) (x i)
              = ∑ x : Fin n → Bool, (P x).toReal := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                cases hx : x i
                · simp [POVM.densityProb, hFfalse, (C.isDensityMatrix x).trace_eq_one]
                · simp [hzero x hx]
          _ = 1 := Cslib.Probability.PMF.sum_toReal P
    rw [htriv]
    nlinarith

/-- Linearity of expected Hamming distance for a fixed input `x` as the sum of bit-error
probabilities (`main.tex:567-569`). -/
theorem expectedHammingDistAt_eq_sum_bit_error {n m : ℕ} {p : ℝ} (C : QRAC n m p)
    (Q : POVM (Fin n → Bool) (Fin m → Bool)) (x : Fin n → Bool) :
    expectedHammingDistAt C Q x =
      ∑ i : Fin n, ∑ y : Fin n → Bool,
        if y i ≠ x i then Q.densityProb (C.encode x) y else 0 := by
  rw [expectedHammingDistAt_eq_sum]
  have hd (y : Fin n → Bool) :
      (hammingDist x y : ℝ) = ∑ i : Fin n, if y i ≠ x i then (1 : ℝ) else 0 := by
    rw [hammingDist, Finset.sum_boole]
    congr 1
    congr 1
    ext i
    simp [ne_comm]
  simp_rw [hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> ring

/-- **Theorem 2** (`\label{th:QRACmostbitsavcase}`, `main.tex:518-546`): for any `(n, m, p)`-QRAC
with `1/2 ≤ p` and any prior distribution `P` on `{0, 1}^n`, applying the Pretty Good Measurement
`{Q_y}` yields expected Hamming distance `E_{x ~ P, y ~ Tr(Q_y ρ_x)} [d_H(x, y)] ≤ 2 p (1 - p) n`.
-/
theorem qrac_pgm_expected_hamming_dist_le {n m : ℕ} {p : ℝ} (hp : 1 / 2 ≤ p) (C : QRAC n m p)
    (P : PMF (Fin n → Bool)) :
    expectedHammingDist C P (pgmPOVM P C.encode C.isDensityMatrix) ≤ 2 * p * (1 - p) * n := by
  rw [expectedHammingDist_eq_sum]
  have hre :
      (∑ x : Fin n → Bool, (P x).toReal *
          expectedHammingDistAt C (pgmPOVM P C.encode C.isDensityMatrix) x) =
        ∑ i : Fin n, ∑ x : Fin n → Bool, (P x).toReal *
          ∑ y : Fin n → Bool, if y i ≠ x i then
            (pgmPOVM P C.encode C.isDensityMatrix).densityProb (C.encode x) y else 0 := by
    simp_rw [expectedHammingDistAt_eq_sum_bit_error]
    have hmul : ∀ x : Fin n → Bool,
        (P x).toReal * (∑ i : Fin n, ∑ y : Fin n → Bool, if y i ≠ x i then
          (pgmPOVM P C.encode C.isDensityMatrix).densityProb (C.encode x) y else 0) =
        ∑ i : Fin n, (P x).toReal * (∑ y : Fin n → Bool, if y i ≠ x i then
          (pgmPOVM P C.encode C.isDensityMatrix).densityProb (C.encode x) y else 0) :=
      fun x ↦ Finset.mul_sum _ _ _
    simp_rw [hmul]
    exact Finset.sum_comm
  rw [hre]
  calc
    (∑ i : Fin n, ∑ x : Fin n → Bool, (P x).toReal *
        ∑ y : Fin n → Bool, if y i ≠ x i then
          (pgmPOVM P C.encode C.isDensityMatrix).densityProb (C.encode x) y else 0)
        ≤ ∑ _i : Fin n, 2 * p * (1 - p) :=
          Finset.sum_le_sum fun i _ ↦ qrac_pgm_bit_error_le hp C P i
    _ = 2 * p * (1 - p) * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end AverageCase

end Papers.arxiv_2506_01903
