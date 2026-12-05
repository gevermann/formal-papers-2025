module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael F. Herbst, Bonan Sun, "Efficient
   Krylov Methods for Linear Response in Plane-Wave Electronic Structure Calculations",
   arXiv:2505.02319, https://arxiv.org/abs/2505.02319, DOI: https://doi.org/10.1137/25m1759033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02319.SternheimerOperator

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Rescaled Susceptibility, Inexact Dielectric Error Bound, and Crystal Extension

Formalizes the discretized independent-particle Kohn–Sham susceptibility, the exact and rescaled
discretized dielectric adjoint, the Hadamard-envelope error bound for inexact Sternheimer
conjugate-gradient solves, and the Brillouin-zone `k`-point generalization for periodic crystals
for Michael F. Herbst and Bonan Sun, *Efficient Krylov methods for linear response in plane-wave
electronic structure calculations* (`arXiv:2505.02319`, DOI: `10.1137/25m1759033`), under standard
Lean axioms.

## Main declarations

- **Discretized susceptibility, dielectric adjoint, & CG tolerance bound**: `orbitalDensityVec`,
  `susceptibilityLin`, `susceptibilityMatrix`, `dielectricAdjointMatrix`,
  `rescaledSternheimerRHS`, `dielectricAdjointRescaled`,
  `toEuclideanLin_dielectricAdjointMatrix_eq_rescaled`, `inexactDielectricAdjointApply`,
  `norm_dielectricAdjoint_sub_inexact_eq`, `norm_dielectricAdjoint_sub_inexact_le`.
- **Perfect-crystal `k`-point extension**: `crystalFermiLevelShift`, `crystalOccupationShift`,
  `sum_crystalOccupationShift_eq_zero`, `crystalSusceptibilityLin`, `crystalSusceptibilityMatrix`,
  `crystalDielectricAdjointMatrix`, `inexactCrystalDielectricAdjointApply`,
  `norm_crystalDielectricAdjoint_sub_inexact_le`.
- **Non-vacuity witness**: `dielectricAdjoint_fin_two_nonvacuous`.

## Source correspondence

- `maintext_arxiv.tex` (`arXiv:2505.02319`):
  - Section 2.2 (`eq:chi0`), Section 2.3 (`eq:dyson_discretised`, `eq:op_discretised`), lines
    457–461, 746–786.
  - Section 3.2 (`eq:inexact_op_discretised`, `lem:cgtol_E`, `eq:dielectricdiff`), lines 1046–1115.
  - Section 4.1.1 (`eq:bzdensity`, `eq:bzchi0`), lines 1660–1716.
- `supplement_main_arxiv.tex` (`arXiv:2505.02319`):
  - Appendix F (`supp:perfect_crystals`, `eq:kchi0`), lines 317–355.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02319

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

private lemma norm_toEuclideanLin_le_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := A.l2_opNorm_mulVec y

/-! ### 1. Discretized Susceptibility, Dielectric Adjoint, and Sternheimer Error Bound -/

section Dielectric
variable {Ng Nb Nocc Nunocc : ℕ} (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
  (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
/-- Real-space density variation assembled from orbital responses `δφP, δφQ` and occupation shifts
`δf`. -/
noncomputable def orbitalDensityVec (f : Fin Nocc → ℝ) (δφP δφQ : Fin Nocc → Fin Nb → ℂ)
    (δf : Fin Nocc → ℝ) : EuclideanSpace ℝ (Fin Ng) :=
  WithLp.toLp 2 fun r ↦ ∑ n : Fin Nocc,
    (2 * f n * (star ((planeWaveInverse Ωvol W Z * Φ) r n) *
        (planeWaveInverse Ωvol W Z *ᵥ (δφP n + δφQ n)) r).re +
      δf n * ‖(planeWaveInverse Ωvol W Z * Φ) r n‖ ^ 2)
theorem orbitalDensityVec_def (f : Fin Nocc → ℝ) (δφP δφQ : Fin Nocc → Fin Nb → ℂ)
    (δf : Fin Nocc → ℝ) : orbitalDensityVec Ωvol W Z Φ f δφP δφQ δf = WithLp.toLp 2 fun r ↦
      ∑ n : Fin Nocc, (2 * f n * (star ((planeWaveInverse Ωvol W Z * Φ) r n) *
          (planeWaveInverse Ωvol W Z *ᵥ (δφP n + δφQ n)) r).re +
        δf n * ‖(planeWaveInverse Ωvol W Z * Φ) r n‖ ^ 2) := by rfl
@[simp, grind =] theorem orbitalDensityVec_apply (f : Fin Nocc → ℝ)
    (δφP δφQ : Fin Nocc → Fin Nb → ℂ) (δf : Fin Nocc → ℝ) (r : Fin Ng) :
    (orbitalDensityVec Ωvol W Z Φ f δφP δφQ δf).ofLp r = ∑ n : Fin Nocc,
      (2 * f n * (star ((planeWaveInverse Ωvol W Z * Φ) r n) *
          (planeWaveInverse Ωvol W Z *ᵥ (δφP n + δφQ n)) r).re +
        δf n * ‖(planeWaveInverse Ωvol W Z * Φ) r n‖ ^ 2) := by rfl
private lemma orbitalDensityVec_add_all (f : Fin Nocc → ℝ) (P₁ P₂ Q₁ Q₂ : Fin Nocc → Fin Nb → ℂ)
    (F₁ F₂ : Fin Nocc → ℝ) : orbitalDensityVec Ωvol W Z Φ f (P₁ + P₂) (Q₁ + Q₂) (F₁ + F₂) =
      orbitalDensityVec Ωvol W Z Φ f P₁ Q₁ F₁ + orbitalDensityVec Ωvol W Z Φ f P₂ Q₂ F₂ := by
  ext r; simp only [PiLp.add_apply, orbitalDensityVec_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hPQ : (P₁ + P₂) n + (Q₁ + Q₂) n = (P₁ n + Q₁ n) + (P₂ n + Q₂ n) := add_add_add_comm _ _ _ _
  rw [hPQ, Matrix.mulVec_add, Pi.add_apply, mul_add, Complex.add_re, Pi.add_apply]; ring
private lemma orbitalDensityVec_smul_all (f : Fin Nocc → ℝ) (c : ℝ) (P Q : Fin Nocc → Fin Nb → ℂ)
    (F : Fin Nocc → ℝ) : orbitalDensityVec Ωvol W Z Φ f (c • P) (c • Q) (c • F) =
      c • orbitalDensityVec Ωvol W Z Φ f P Q F := by
  ext r; simp only [PiLp.smul_apply, smul_eq_mul, orbitalDensityVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hPQ : (c • P) n + (c • Q) n = c • (P n + Q n) := (smul_add c (P n) (Q n)).symm
  rw [hPQ, Matrix.mulVec_smul, Pi.smul_apply, Complex.real_smul, mul_left_comm, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pi.smul_apply, smul_eq_mul]; ring
private lemma orbitalDensityVec_sub_same (f : Fin Nocc → ℝ) (δφP δφQ₁ δφQ₂ : Fin Nocc → Fin Nb → ℂ)
    (δf : Fin Nocc → ℝ) :
    orbitalDensityVec Ωvol W Z Φ f δφP δφQ₁ δf - orbitalDensityVec Ωvol W Z Φ f δφP δφQ₂ δf =
      (2 : ℝ) • WithLp.toLp 2 fun r ↦ ∑ n : Fin Nocc,
        f n * (star ((planeWaveInverse Ωvol W Z * Φ) r n) *
          (planeWaveInverse Ωvol W Z *ᵥ (δφQ₁ n - δφQ₂ n)) r).re := by
  let Finv := planeWaveInverse Ωvol W Z
  ext r
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, orbitalDensityVec_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hlin : (star ((Finv * Φ) r n) * (Finv *ᵥ (δφP n + δφQ₁ n)) r).re -
      (star ((Finv * Φ) r n) * (Finv *ᵥ (δφP n + δφQ₂ n)) r).re =
      (star ((Finv * Φ) r n) * (Finv *ᵥ (δφQ₁ n - δφQ₂ n)) r).re := by
    rw [← Complex.sub_re, ← mul_sub, ← Pi.sub_apply, ← Matrix.mulVec_sub,
      add_sub_add_left_eq_sub]
  change 2 * f n * (star ((Finv * Φ) r n) * (Finv *ᵥ (δφP n + δφQ₁ n)) r).re +
      δf n * ‖(Finv * Φ) r n‖ ^ 2 - (2 * f n * (star ((Finv * Φ) r n) *
        (Finv *ᵥ (δφP n + δφQ₂ n)) r).re + δf n * ‖(Finv * Φ) r n‖ ^ 2) =
    2 * (f n * (star ((Finv * Φ) r n) * (Finv *ᵥ (δφQ₁ n - δφQ₂ n)) r).re)
  rw [← hlin]; ring
/-- Discretized independent-particle Kohn–Sham susceptibility `χ_0 : ℝ^{Ng} →ₗ[ℝ] ℝ^{Ng}`. -/
noncomputable def susceptibilityLin (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) :
    EuclideanSpace ℝ (Fin Ng) →ₗ[ℝ] EuclideanSpace ℝ (Fin Ng) where
  toFun δV := orbitalDensityVec Ωvol W Z Φ f
    (occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε_occ δV.ofLp)
    (fun n ↦ (sternheimerMatrix Φ Hρ (ε_occ n)).pinv *ᵥ sternheimerRHS Ωvol W Z Φ δV.ofLp n)
    (occupationShift fDeriv (orbitalEigenvalueShift Ωvol W Z Φ δV.ofLp))
  map_add' u w := by
    rw [← orbitalDensityVec_add_all]; congr 1
    · ext n i; exact congr_fun (occupiedOrbitalResponse_add Ωvol W Z Φ f fDeriv ε_occ u.ofLp
        w.ofLp n) i
    · ext n i
      exact congr_fun ((sternheimerRHS_add Ωvol W Z Φ u.ofLp w.ofLp n ▸
        Matrix.mulVec_add (sternheimerMatrix Φ Hρ (ε_occ n)).pinv _ _) :
        (sternheimerMatrix Φ Hρ (ε_occ n)).pinv *ᵥ
            sternheimerRHS Ωvol W Z Φ (u.ofLp + w.ofLp) n =
          (sternheimerMatrix Φ Hρ (ε_occ n)).pinv *ᵥ sternheimerRHS Ωvol W Z Φ u.ofLp n +
            (sternheimerMatrix Φ Hρ (ε_occ n)).pinv *ᵥ sternheimerRHS Ωvol W Z Φ w.ofLp n) i
    · ext n; change occupationShift fDeriv (orbitalEigenvalueShift Ωvol W Z Φ (u.ofLp + w.ofLp)) n
        = _
      simp only [orbitalEigenvalueShift_add, occupationShift_def, fermiLevelShift_def,
        Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]; ring
  map_smul' c u := by
    rw [RingHom.id_apply, ← orbitalDensityVec_smul_all]; congr 1
    · ext n i; exact congr_fun (occupiedOrbitalResponse_smul Ωvol W Z Φ f fDeriv ε_occ c u.ofLp n) i
    · ext n i
      have hQ : (sternheimerMatrix Φ Hρ (ε_occ n)).pinv *ᵥ
          sternheimerRHS Ωvol W Z Φ (c • u.ofLp) n = c • ((sternheimerMatrix Φ Hρ (ε_occ n)).pinv *ᵥ
            sternheimerRHS Ωvol W Z Φ u.ofLp n) := by rw [sternheimerRHS_smul, Matrix.mulVec_smul]
      exact congr_fun hQ i
    · ext n; change occupationShift fDeriv (orbitalEigenvalueShift Ωvol W Z Φ (c • u.ofLp)) n = _
      simp only [orbitalEigenvalueShift_smul, occupationShift_def, fermiLevelShift_def,
        Pi.smul_apply, smul_eq_mul]
      rw [show (∑ k, fDeriv k * (c * orbitalEigenvalueShift Ωvol W Z Φ u.ofLp k)) =
        c * ∑ k, fDeriv k * orbitalEigenvalueShift Ωvol W Z Φ u.ofLp k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, mul_div_assoc]; ring
theorem susceptibilityLin_apply (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (f fDeriv ε_occ : Fin Nocc → ℝ)
    (δV : EuclideanSpace ℝ (Fin Ng)) :
    susceptibilityLin Ωvol W Z Φ Hρ f fDeriv ε_occ δV = orbitalDensityVec Ωvol W Z Φ f
      (occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε_occ δV.ofLp)
      (fun n ↦ (sternheimerMatrix Φ Hρ (ε_occ n)).pinv *ᵥ sternheimerRHS Ωvol W Z Φ δV.ofLp n)
      (occupationShift fDeriv (orbitalEigenvalueShift Ωvol W Z Φ δV.ofLp)) := by rfl
/-- Real `Ng × Ng` matrix representation of `susceptibilityLin`. -/
noncomputable def susceptibilityMatrix (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) : Matrix (Fin Ng) (Fin Ng) ℝ :=
  Matrix.toEuclideanLin.symm (susceptibilityLin Ωvol W Z Φ Hρ f fDeriv ε_occ)
theorem susceptibilityMatrix_def (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) :
    susceptibilityMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ =
      Matrix.toEuclideanLin.symm (susceptibilityLin Ωvol W Z Φ Hρ f fDeriv ε_occ) := by rfl
@[simp, grind =] theorem toEuclideanLin_susceptibilityMatrix (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) :
    (susceptibilityMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ).toEuclideanLin =
      susceptibilityLin Ωvol W Z Φ Hρ f fDeriv ε_occ := Matrix.toEuclideanLin.apply_symm_apply _
/-- Discretized dielectric adjoint matrix `E = I - χ_0 * K ∈ M_{Ng × Ng}(ℝ)`. -/
noncomputable def dielectricAdjointMatrix (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ) : Matrix (Fin Ng) (Fin Ng) ℝ :=
  1 - susceptibilityMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ * K
theorem dielectricAdjointMatrix_def (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ) :
    dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K =
      1 - susceptibilityMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ * K := by rfl
@[simp, grind =] theorem dielectricAdjointMatrix_apply (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ) (i j : Fin Ng) :
    dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K i j =
      (1 : Matrix (Fin Ng) (Fin Ng) ℝ) i j -
        (susceptibilityMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ * K) i j := by rfl
/-- Rescaled Sternheimer right-hand side `b_n = -Q F (((K v) / ‖K v‖) ⊙ (F⁻¹ φ_n))`. -/
noncomputable def rescaledSternheimerRHS (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) : EuclideanSpace ℂ (Fin Nb) :=
  WithLp.toLp 2 (sternheimerRHS Ωvol W Z Φ ((‖K.toEuclideanLin v‖⁻¹ • K.toEuclideanLin v).ofLp) n)
theorem rescaledSternheimerRHS_def (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) :
    rescaledSternheimerRHS Ωvol W Z Φ K v n = WithLp.toLp 2
      (sternheimerRHS Ωvol W Z Φ ((‖K.toEuclideanLin v‖⁻¹ • K.toEuclideanLin v).ofLp) n) := by rfl

variable {Φ} in
/-- When `Φ` has orthonormal columns, `rescaledSternheimerRHS` lies in `range(unoccupiedProj Φ)`. -/
theorem unoccupiedProj_toEuclideanLin_rescaledSternheimerRHS (hΦ : Φ.IsUnitaryCols)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) :
    (unoccupiedProj Φ).toEuclideanLin (rescaledSternheimerRHS Ωvol W Z Φ K v n) =
      rescaledSternheimerRHS Ωvol W Z Φ K v n :=
  WithLp.ofLp_injective 2 (unoccupiedProj_mulVec_sternheimerRHS Ωvol W Z hΦ _ n)
/-- Rescaled matrix-free evaluation `v - ‖K v‖ χ_0((K v) / ‖K v‖)` of the dielectric adjoint. -/
noncomputable def dielectricAdjointRescaled (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) : EuclideanSpace ℝ (Fin Ng) :=
  let Kv := K.toEuclideanLin v; let δV := (‖Kv‖⁻¹ • Kv).ofLp
  v - ‖Kv‖ • orbitalDensityVec Ωvol W Z Φ f (occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε_occ δV)
    (fun n ↦ (sternheimerMatrix Φ Hρ (ε_occ n)).pinv *ᵥ sternheimerRHS Ωvol W Z Φ δV n)
    (occupationShift fDeriv (orbitalEigenvalueShift Ωvol W Z Φ δV))
theorem dielectricAdjointRescaled_def (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) :
    dielectricAdjointRescaled Ωvol W Z Φ Hρ f fDeriv ε_occ K v =
      v - ‖K.toEuclideanLin v‖ • susceptibilityLin Ωvol W Z Φ Hρ f fDeriv ε_occ
        (‖K.toEuclideanLin v‖⁻¹ • K.toEuclideanLin v) := by rfl
/-- Exact equivalence `(dielectricAdjointMatrix ...).toEuclideanLin v =`
`dielectricAdjointRescaled ... v` for all `v : EuclideanSpace ℝ (Fin Ng)`. -/
theorem toEuclideanLin_dielectricAdjointMatrix_eq_rescaled (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) :
    (dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v =
      dielectricAdjointRescaled Ωvol W Z Φ Hρ f fDeriv ε_occ K v := by
  have hlhs : (dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v =
      v - susceptibilityLin Ωvol W Z Φ Hρ f fDeriv ε_occ (K.toEuclideanLin v) := by
    rw [dielectricAdjointMatrix_def, map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    exact congrArg (v - ·) (DFunLike.congr_fun (toEuclideanLin_susceptibilityMatrix Ωvol W Z Φ Hρ
      f fDeriv ε_occ) (K.toEuclideanLin v))
  rw [hlhs, dielectricAdjointRescaled_def]
  by_cases hKv : K.toEuclideanLin v = 0
  · simp [hKv]
  · rw [← LinearMap.map_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hKv)]
/-- Inexact matrix-free dielectric adjoint evaluation using approximate normalized Sternheimer
solutions `δφQ_approx`. -/
noncomputable def inexactDielectricAdjointApply (f fDeriv ε_occ : Fin Nocc → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb))
    (v : EuclideanSpace ℝ (Fin Ng)) : EuclideanSpace ℝ (Fin Ng) :=
  let Kv := K.toEuclideanLin v; let δV := (‖Kv‖⁻¹ • Kv).ofLp
  v - ‖Kv‖ • orbitalDensityVec Ωvol W Z Φ f (occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε_occ δV)
    (fun n ↦ (δφQ_approx n).ofLp) (occupationShift fDeriv (orbitalEigenvalueShift Ωvol W Z Φ δV))
theorem inexactDielectricAdjointApply_def (f fDeriv ε_occ : Fin Nocc → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb))
    (v : EuclideanSpace ℝ (Fin Ng)) :
    inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v =
      let Kv := K.toEuclideanLin v; let δV := (‖Kv‖⁻¹ • Kv).ofLp
      v - ‖Kv‖ • orbitalDensityVec Ωvol W Z Φ f
        (occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε_occ δV) (fun n ↦ (δφQ_approx n).ofLp)
        (occupationShift fDeriv (orbitalEigenvalueShift Ωvol W Z Φ δV)) := by rfl
private lemma sub_smul_sub_eq_neg {E : Type*} [AddCommGroup E] [Module ℝ E] (a b₁ b₂ : E) (r : ℝ) :
    (a - r • b₁) - (a - r • b₂) = -(r • (b₁ - b₂)) := by rw [smul_sub]; abel
/-- Exact Hadamard-matrix difference identity for `‖E v - E_tilde v‖`. -/
theorem norm_dielectricAdjoint_sub_inexact_eq (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (f fDeriv ε_occ : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb)) (v : EuclideanSpace ℝ (Fin Ng)) :
    let z : Fin Nocc → EuclideanSpace ℂ (Fin Nb) := fun n ↦
      (sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
        (rescaledSternheimerRHS Ωvol W Z Φ K v n) - δφQ_approx n
    let Y : Matrix (Fin Nb) (Fin Nocc) ℂ := Matrix.of fun i n ↦ (f n : ℂ) * (z n).ofLp i
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖ =
      2 * ‖K.toEuclideanLin v‖ *
        ‖(realPartMatrix (((planeWaveInverse Ωvol W Z * Φ).map star) ⊙
            (planeWaveInverse Ωvol W Z * Y))).toEuclideanLin (WithLp.toLp 2 fun _ ↦ (1 : ℝ))‖ := by
  intro z Y
  rw [toEuclideanLin_dielectricAdjointMatrix_eq_rescaled, dielectricAdjointRescaled,
    inexactDielectricAdjointApply_def]; dsimp only
  rw [sub_smul_sub_eq_neg, orbitalDensityVec_sub_same, smul_smul, mul_comm ‖K.toEuclideanLin v‖ 2,
    norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two (norm_nonneg _))]
  have hY (n : Fin Nocc) (r : Fin Ng) : (planeWaveInverse Ωvol W Z * Y) r n =
      (f n : ℂ) * (planeWaveInverse Ωvol W Z *ᵥ (z n).ofLp) r := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Y, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  congr 2; ext r
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, realPartMatrix_apply,
    Matrix.hadamard_apply, Matrix.map_apply, WithLp.ofLp_toLp, mul_one]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change f n * (star ((planeWaveInverse Ωvol W Z * Φ) r n) *
      (planeWaveInverse Ωvol W Z *ᵥ (z n).ofLp) r).re =
    ((star ((planeWaveInverse Ωvol W Z * Φ) r n) * (planeWaveInverse Ωvol W Z * Y) r n)).re
  rw [hY, ← mul_assoc, mul_comm (star _) (f n : ℂ), mul_assoc,
    show (f n : ℂ) = Complex.ofReal (f n) from rfl, Complex.re_ofReal_mul]
private lemma maxColEuclideanNorm_mul_le {m p n : Type*} [Fintype m] [Fintype p]
    [DecidableEq p] [Fintype n] (A : Matrix m p ℂ) (B : Matrix p n ℂ) :
    (A * B).maxColEuclideanNorm ≤ ‖A‖ * B.maxColEuclideanNorm := by
  rw [Matrix.maxColEuclideanNorm_le_iff _ (mul_nonneg (norm_nonneg A) B.maxColEuclideanNorm_nonneg)]
  intro j; let bj : EuclideanSpace ℂ p := WithLp.toLp 2 fun k ↦ B k j
  have hcol : Real.sqrt (∑ i : m, ‖(A * B) i j‖ ^ 2) = ‖A.toEuclideanLin bj‖ := by
    rw [EuclideanSpace.norm_eq]; rfl
  have hbj : ‖bj‖ ≤ B.maxColEuclideanNorm := by
    rw [EuclideanSpace.norm_eq]; exact B.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j
  exact hcol.trans_le ((norm_toEuclideanLin_le_l2_opNorm A bj).trans
    (mul_le_mul_of_nonneg_left hbj (norm_nonneg A)))
private lemma norm_orbital_error_vec_le [NeZero Nocc] {Ωvol : ℝ} (hΩ : 0 < Ωvol)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {f ε_occ τcg : Fin Nocc → ℝ} (hf : ∀ n, 0 ≤ f n) {ε_next : ℝ}
    (hlt : ∀ n, ε_occ n < ε_next) (hle : ∀ j, ε_next ≤ ε_unocc j)
    {b δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hQ_approx : ∀ n, (unoccupiedProj Φ).toEuclideanLin (δφQ_approx n) = δφQ_approx n)
    (hres : ∀ n, ‖b n - (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ_approx n)‖ ≤
      τcg n) :
    ‖(2 : ℝ) • (WithLp.toLp 2 fun r : Fin Ng ↦ ∑ n : Fin Nocc,
        f n * (star ((planeWaveInverse Ωvol W Z * Φ) r n) *
          (planeWaveInverse Ωvol W Z *ᵥ ((sternheimerMatrix Φ Hρ (ε_occ n)).pinv *ᵥ (b n).ofLp -
            (δφQ_approx n).ofLp)) r).re : EuclideanSpace ℝ (Fin Ng))‖ ≤
      2 * (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
        (Real.sqrt Ng / Real.sqrt Ωvol) * Real.sqrt Nocc *
        Finset.univ.sup' Finset.univ_nonempty (fun n ↦ (f n / (ε_next - ε_occ n)) * τcg n) := by
  let Finv := planeWaveInverse Ωvol W Z
  let z : Fin Nocc → EuclideanSpace ℂ (Fin Nb) := fun n ↦
    (sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin (b n) - δφQ_approx n
  let Y : Matrix (Fin Nb) (Fin Nocc) ℂ := Matrix.of fun i n ↦ (f n : ℂ) * (z n).ofLp i
  let H : Matrix (Fin Ng) (Fin Nocc) ℂ := ((Finv * Φ).map star) ⊙ (Finv * Y)
  let onesR : EuclideanSpace ℝ (Fin Nocc) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let onesC : EuclideanSpace ℂ (Fin Nocc) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun n ↦ (f n / (ε_next - ε_occ n)) * τcg n)
  have hvec : (WithLp.toLp 2 fun r : Fin Ng ↦ ∑ n : Fin Nocc,
      f n * (star ((Finv * Φ) r n) * (Finv *ᵥ ((sternheimerMatrix Φ Hρ (ε_occ n)).pinv *ᵥ
        (b n).ofLp - (δφQ_approx n).ofLp)) r).re : EuclideanSpace ℝ (Fin Ng)) =
      (realPartMatrix H).toEuclideanLin onesR := by
    have hY (n : Fin Nocc) (r : Fin Ng) : (Finv * Y) r n = (f n : ℂ) * (Finv *ᵥ (z n).ofLp) r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Y, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    ext r; simp only [WithLp.ofLp_toLp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      realPartMatrix_apply, H, Matrix.hadamard_apply, Matrix.map_apply, onesR, mul_one]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change f n * (star ((Finv * Φ) r n) * (Finv *ᵥ (z n).ofLp) r).re =
      (star ((Finv * Φ) r n) * (Finv * Y) r n).re
    rw [hY, ← mul_assoc, mul_comm (star _) (f n : ℂ), mul_assoc,
      show (f n : ℂ) = Complex.ofReal (f n) from rfl, Complex.re_ofReal_mul]
  have hre_le : ‖(realPartMatrix H).toEuclideanLin onesR‖ ≤ ‖H‖ * Real.sqrt Nocc := by
    have hle_c : ‖(realPartMatrix H).toEuclideanLin onesR‖ ≤ ‖H.toEuclideanLin onesC‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦ ?_)
      have hr : ((realPartMatrix H).toEuclideanLin onesR).ofLp r =
          ((H.toEuclideanLin onesC).ofLp r).re := by
        simp [onesR, onesC, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Complex.re_sum]
      rw [hr, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    exact hle_c.trans ((norm_toEuclideanLin_le_l2_opNorm H onesC).trans_eq (by
      rw [show ‖onesC‖ = Real.sqrt Nocc by rw [EuclideanSpace.norm_eq]; simp [onesC]]))
  have hstar_row : ((Finv * Φ).map star).maxRowEuclideanNorm = (Finv * Φ).maxRowEuclideanNorm :=
    le_antisymm
      ((Matrix.maxRowEuclideanNorm_le_iff _ (Finv * Φ).maxRowEuclideanNorm_nonneg).mpr fun r ↦ by
        simpa using (Finv * Φ).sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm r)
      ((Matrix.maxRowEuclideanNorm_le_iff _ ((Finv * Φ).map star).maxRowEuclideanNorm_nonneg).mpr
        fun r ↦ by simpa using ((Finv * Φ).map star).sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm r)
  have hS_nonneg : 0 ≤ S :=
    (mul_nonneg (div_nonneg (hf 0) (sub_pos.mpr (hlt 0)).le) ((norm_nonneg _).trans (hres 0))).trans
      (Finset.le_sup' (fun n ↦ (f n / (ε_next - ε_occ n)) * τcg n) (Finset.mem_univ 0))
  have hY_col : Y.maxColEuclideanNorm ≤ S := by
    rw [Matrix.maxColEuclideanNorm_le_iff _ hS_nonneg]; intro n
    have hcol : Real.sqrt (∑ i : Fin Nb, ‖Y i n‖ ^ 2) = f n * ‖z n‖ := by
      have hsum : ∑ i : Fin Nb, ‖Y i n‖ ^ 2 = f n ^ 2 * ∑ i : Fin Nb, ‖(z n).ofLp i‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Y, Real.norm_of_nonneg (hf n), mul_pow]
      rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hf n), ← EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin Nb, ‖Y i n‖ ^ 2) = f n * ‖z n‖ := hcol
      _ ≤ f n * (τcg n / (ε_next - ε_occ n)) := mul_le_mul_of_nonneg_left
          (norm_sternheimer_error_le Φ hΦ_perp hpart hH_perp (hlt n) hle (hQ_approx n) (hres n))
          (hf n)
      _ = (f n / (ε_next - ε_occ n)) * τcg n := by ring
      _ ≤ S := Finset.le_sup' (fun m ↦ (f m / (ε_next - ε_occ m)) * τcg m) (Finset.mem_univ n)
  have hH_le : ‖H‖ ≤ (Finv * Φ).maxRowEuclideanNorm * ((Real.sqrt Ng / Real.sqrt Ωvol) * S) := by
    have hFinv_le : ‖Finv‖ ≤ Real.sqrt Ng / Real.sqrt Ωvol :=
      (l2_opNorm_planeWaveInverse_le hΩ.le hW hZ).trans_eq (Real.sqrt_div (Nat.cast_nonneg Ng) Ωvol)
    calc ‖H‖ ≤ ((Finv * Φ).map star).maxRowEuclideanNorm * (Finv * Y).maxColEuclideanNorm :=
          Matrix.l2_opNorm_hadamard_le_maxRowEuclideanNorm_mul_maxColEuclideanNorm _ _
      _ ≤ (Finv * Φ).maxRowEuclideanNorm * (‖Finv‖ * Y.maxColEuclideanNorm) := by
          rw [hstar_row]; exact mul_le_mul_of_nonneg_left (maxColEuclideanNorm_mul_le Finv Y)
            (Finv * Φ).maxRowEuclideanNorm_nonneg
      _ ≤ (Finv * Φ).maxRowEuclideanNorm * ((Real.sqrt Ng / Real.sqrt Ωvol) * S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hFinv_le hY_col Y.maxColEuclideanNorm_nonneg
            (by positivity)) (Finv * Φ).maxRowEuclideanNorm_nonneg
  rw [hvec, norm_smul, Real.norm_of_nonneg zero_le_two]
  calc 2 * ‖(realPartMatrix H).toEuclideanLin onesR‖ ≤ 2 * (‖H‖ * Real.sqrt Nocc) :=
        mul_le_mul_of_nonneg_left hre_le zero_le_two
    _ ≤ 2 * ((Finv * Φ).maxRowEuclideanNorm * ((Real.sqrt Ng / Real.sqrt Ωvol) * S) *
          Real.sqrt Nocc) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hH_le (Real.sqrt_nonneg _)) zero_le_two
    _ = 2 * (Finv * Φ).maxRowEuclideanNorm * (Real.sqrt Ng / Real.sqrt Ωvol) *
          Real.sqrt Nocc * S := by ring

variable {Ωvol W Z Φ} in
/-- Upper bound on the inexact dielectric adjoint matvec error induced by approximate Sternheimer
conjugate-gradient solves with tolerances `τcg n`. -/
theorem norm_dielectricAdjoint_sub_inexact_le [NeZero Nocc] (hΩ : 0 < Ωvol)
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) (hZ : Z.IsUnitaryCols)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {f fDeriv ε_occ τcg : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 ≤ f n)
    {ε_next : ℝ} (hlt : ∀ n : Fin Nocc, ε_occ n < ε_next)
    (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng))
    {δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hQ_approx : ∀ n : Fin Nocc, (unoccupiedProj Φ).toEuclideanLin (δφQ_approx n) = δφQ_approx n)
    (hres : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K v n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ_approx n)‖ ≤ τcg n) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖ ≤
      2 * ‖K.toEuclideanLin v‖ * (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
        (Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)) / Real.sqrt Ωvol) *
        Finset.univ.sup' Finset.univ_nonempty (fun n ↦ (f n / (ε_next - ε_occ n)) * τcg n) := by
  rw [toEuclideanLin_dielectricAdjointMatrix_eq_rescaled, dielectricAdjointRescaled,
    inexactDielectricAdjointApply_def]; dsimp only
  by_cases hKv : K.toEuclideanLin v = 0
  · simp [hKv]
  · rw [sub_smul_sub_eq_neg, orbitalDensityVec_sub_same, norm_neg, norm_smul,
      Real.norm_of_nonneg (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg Ng), mul_div_right_comm]
    have herr := norm_orbital_error_vec_le hΩ hW hZ Φ hΦ_perp hpart hH_perp hf hlt hle hQ_approx
      (fun n ↦ hres n hKv)
    calc ‖K.toEuclideanLin v‖ * _ ≤ ‖K.toEuclideanLin v‖ * (2 * (planeWaveInverse Ωvol W Z *
            Φ).maxRowEuclideanNorm * (Real.sqrt Ng / Real.sqrt Ωvol) * Real.sqrt Nocc *
            Finset.univ.sup' Finset.univ_nonempty (fun n ↦ (f n / (ε_next - ε_occ n)) * τcg n)) :=
          mul_le_mul_of_nonneg_left herr (norm_nonneg _)
      _ = _ := by ring

end Dielectric

/-! ### 2. Perfect-Crystal Brillouin-Zone Susceptibility and Error Bound -/

section Crystal
variable {Ng Nmp : ℕ} {Nb Nocc Nunocc : Fin Nmp → ℕ}

/-- Brillouin-zone weighted Fermi-level shift across `Nmp` irreducible `k`-points. -/
noncomputable def crystalFermiLevelShift (w_k : Fin Nmp → ℝ)
    (fDeriv_k δε_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) : ℝ :=
  (∑ k : Fin Nmp, w_k k * ∑ n : Fin (Nocc k), fDeriv_k k n * δε_k k n) /
    (∑ k : Fin Nmp, w_k k * ∑ n : Fin (Nocc k), fDeriv_k k n)
theorem crystalFermiLevelShift_def (w_k : Fin Nmp → ℝ)
    (fDeriv_k δε_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) :
    crystalFermiLevelShift w_k fDeriv_k δε_k =
      (∑ k : Fin Nmp, w_k k * ∑ n : Fin (Nocc k), fDeriv_k k n * δε_k k n) /
        (∑ k : Fin Nmp, w_k k * ∑ n : Fin (Nocc k), fDeriv_k k n) := by rfl
/-- First-order Bloch occupation shift `δf_{nk} = f'_{nk} (δε_{nk} - δε_F)` in a crystal. -/
noncomputable def crystalOccupationShift (w_k : Fin Nmp → ℝ)
    (fDeriv_k δε_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (k : Fin Nmp) (n : Fin (Nocc k)) : ℝ :=
  fDeriv_k k n * (δε_k k n - crystalFermiLevelShift w_k fDeriv_k δε_k)
theorem crystalOccupationShift_def (w_k : Fin Nmp → ℝ)
    (fDeriv_k δε_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (k : Fin Nmp) (n : Fin (Nocc k)) :
    crystalOccupationShift w_k fDeriv_k δε_k k n =
      fDeriv_k k n * (δε_k k n - crystalFermiLevelShift w_k fDeriv_k δε_k) := by rfl
/-- Brillouin-zone charge conservation `∑_k w_k ∑_n δf_{nk} = 0` when the weighted derivative sum is
nonzero. -/
theorem sum_crystalOccupationShift_eq_zero {w_k : Fin Nmp → ℝ}
    {fDeriv_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ}
    (hsum : (∑ k : Fin Nmp, w_k k * ∑ n : Fin (Nocc k), fDeriv_k k n) ≠ 0)
    (δε_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) :
    ∑ k : Fin Nmp, w_k k * ∑ n : Fin (Nocc k),
      crystalOccupationShift w_k fDeriv_k δε_k k n = 0 := by
  have hsplit (k : Fin Nmp) :
      w_k k * ∑ n : Fin (Nocc k), crystalOccupationShift w_k fDeriv_k δε_k k n =
        (w_k k * ∑ n : Fin (Nocc k), fDeriv_k k n * δε_k k n) -
          (w_k k * ∑ n : Fin (Nocc k), fDeriv_k k n) *
            crystalFermiLevelShift w_k fDeriv_k δε_k := by
    simp only [crystalOccupationShift_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, crystalFermiLevelShift_def,
    mul_div_cancel₀ _ hsum, sub_self]

variable (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ) (w_k : Fin Nmp → ℝ)
  (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
  (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
/-- Brillouin-zone `k`-point discretized susceptibility `χ_0` for a periodic crystal. -/
noncomputable def crystalSusceptibilityLin
    (Hρ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nb k)) ℂ)
    (f_k fDeriv_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) :
    EuclideanSpace ℝ (Fin Ng) →ₗ[ℝ] EuclideanSpace ℝ (Fin Ng) where
  toFun δV := ∑ k : Fin Nmp, w_k k • orbitalDensityVec Ωvol W (Z_k k) (Φ_k k) (f_k k)
    (occupiedOrbitalResponse Ωvol W (Z_k k) (Φ_k k) (f_k k) (fDeriv_k k) (ε_occ k) δV.ofLp)
    (fun n ↦ (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).pinv *ᵥ
      sternheimerRHS Ωvol W (Z_k k) (Φ_k k) δV.ofLp n)
    (crystalOccupationShift w_k fDeriv_k
      (fun k' ↦ orbitalEigenvalueShift Ωvol W (Z_k k') (Φ_k k') δV.ofLp) k)
  map_add' u w := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_add, ← orbitalDensityVec_add_all]; congr 2
    · ext n i; exact congr_fun (occupiedOrbitalResponse_add Ωvol W (Z_k k) (Φ_k k) (f_k k)
        (fDeriv_k k) (ε_occ k) u.ofLp w.ofLp n) i
    · ext n i
      exact congr_fun ((sternheimerRHS_add Ωvol W (Z_k k) (Φ_k k) u.ofLp w.ofLp n ▸
        Matrix.mulVec_add (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).pinv _ _) :
        (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).pinv *ᵥ
            sternheimerRHS Ωvol W (Z_k k) (Φ_k k) (u.ofLp + w.ofLp) n =
          (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).pinv *ᵥ
              sternheimerRHS Ωvol W (Z_k k) (Φ_k k) u.ofLp n +
            (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).pinv *ᵥ
              sternheimerRHS Ωvol W (Z_k k) (Φ_k k) w.ofLp n) i
    · ext n
      have hε : ∀ k', orbitalEigenvalueShift Ωvol W (Z_k k') (Φ_k k') (u + w).ofLp =
          orbitalEigenvalueShift Ωvol W (Z_k k') (Φ_k k') u.ofLp +
            orbitalEigenvalueShift Ωvol W (Z_k k') (Φ_k k') w.ofLp :=
        fun k' ↦ orbitalEigenvalueShift_add Ωvol W (Z_k k') (Φ_k k') u.ofLp w.ofLp
      simp only [crystalOccupationShift_def, crystalFermiLevelShift_def, hε, Pi.add_apply,
        mul_add, Finset.sum_add_distrib, add_div]; ring
  map_smul' c u := by
    rw [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_comm c (w_k k)]; refine congrArg (w_k k • ·) ?_
    rw [← orbitalDensityVec_smul_all]; congr 1
    · ext n i; exact congr_fun (occupiedOrbitalResponse_smul Ωvol W (Z_k k) (Φ_k k) (f_k k)
        (fDeriv_k k) (ε_occ k) c u.ofLp n) i
    · ext n i
      have hQ : (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).pinv *ᵥ
          sternheimerRHS Ωvol W (Z_k k) (Φ_k k) (c • u.ofLp) n =
          c • ((sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).pinv *ᵥ
            sternheimerRHS Ωvol W (Z_k k) (Φ_k k) u.ofLp n) := by
        rw [sternheimerRHS_smul, Matrix.mulVec_smul]
      exact congr_fun hQ i
    · ext n
      have hε : ∀ k', orbitalEigenvalueShift Ωvol W (Z_k k') (Φ_k k') (c • u).ofLp =
          c • orbitalEigenvalueShift Ωvol W (Z_k k') (Φ_k k') u.ofLp :=
        fun k' ↦ orbitalEigenvalueShift_smul Ωvol W (Z_k k') (Φ_k k') c u.ofLp
      simp only [crystalOccupationShift_def, crystalFermiLevelShift_def, hε, Pi.smul_apply,
        smul_eq_mul]
      have hnum : (∑ k', w_k k' * ∑ m, fDeriv_k k' m *
          (c * orbitalEigenvalueShift Ωvol W (Z_k k') (Φ_k k') u.ofLp m)) =
        c * ∑ k', w_k k' * ∑ m, fDeriv_k k' m *
          orbitalEigenvalueShift Ωvol W (Z_k k') (Φ_k k') u.ofLp m := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_; ring
      rw [hnum, mul_div_assoc]; ring
/-- Real `Ng × Ng` matrix representation of `crystalSusceptibilityLin`. -/
noncomputable def crystalSusceptibilityMatrix
    (Hρ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nb k)) ℂ)
    (f_k fDeriv_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) : Matrix (Fin Ng) (Fin Ng) ℝ :=
  Matrix.toEuclideanLin.symm (crystalSusceptibilityLin Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ)
@[simp, grind =] theorem toEuclideanLin_crystalSusceptibilityMatrix
    (Hρ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nb k)) ℂ)
    (f_k fDeriv_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) :
    (crystalSusceptibilityMatrix Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ).toEuclideanLin =
      crystalSusceptibilityLin Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ :=
  Matrix.toEuclideanLin.apply_symm_apply _
/-- Perfect-crystal `k`-point discretized dielectric adjoint `E = I - χ_0 * K ∈ M_{Ng × Ng}(ℝ)`. -/
noncomputable def crystalDielectricAdjointMatrix
    (Hρ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nb k)) ℂ)
    (f_k fDeriv_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ) :
    Matrix (Fin Ng) (Fin Ng) ℝ :=
  1 - crystalSusceptibilityMatrix Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ * K
theorem crystalDielectricAdjointMatrix_def
    (Hρ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nb k)) ℂ)
    (f_k fDeriv_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ) :
    crystalDielectricAdjointMatrix Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ K =
      1 - crystalSusceptibilityMatrix Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ * K := by rfl
/-- Inexact Brillouin-zone `k`-point dielectric adjoint evaluation using `δφQ_approx k n`. -/
noncomputable def inexactCrystalDielectricAdjointApply
    (f_k fDeriv_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (δφQ_approx : ∀ k : Fin Nmp, Fin (Nocc k) → EuclideanSpace ℂ (Fin (Nb k)))
    (v : EuclideanSpace ℝ (Fin Ng)) : EuclideanSpace ℝ (Fin Ng) :=
  let Kv := K.toEuclideanLin v; let δV := (‖Kv‖⁻¹ • Kv).ofLp
  v - ‖Kv‖ • ∑ k : Fin Nmp, w_k k • orbitalDensityVec Ωvol W (Z_k k) (Φ_k k) (f_k k)
    (occupiedOrbitalResponse Ωvol W (Z_k k) (Φ_k k) (f_k k) (fDeriv_k k) (ε_occ k) δV)
    (fun n ↦ (δφQ_approx k n).ofLp)
    (crystalOccupationShift w_k fDeriv_k
      (fun k' ↦ orbitalEigenvalueShift Ωvol W (Z_k k') (Φ_k k') δV) k)
theorem inexactCrystalDielectricAdjointApply_def
    (f_k fDeriv_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (δφQ_approx : ∀ k : Fin Nmp, Fin (Nocc k) → EuclideanSpace ℂ (Fin (Nb k)))
    (v : EuclideanSpace ℝ (Fin Ng)) :
    inexactCrystalDielectricAdjointApply Ωvol W w_k Z_k Φ_k f_k fDeriv_k ε_occ K δφQ_approx v =
      let Kv := K.toEuclideanLin v; let δV := (‖Kv‖⁻¹ • Kv).ofLp
      v - ‖Kv‖ • ∑ k : Fin Nmp, w_k k • orbitalDensityVec Ωvol W (Z_k k) (Φ_k k) (f_k k)
        (occupiedOrbitalResponse Ωvol W (Z_k k) (Φ_k k) (f_k k) (fDeriv_k k) (ε_occ k) δV)
        (fun n ↦ (δφQ_approx k n).ofLp)
        (crystalOccupationShift w_k fDeriv_k
          (fun k' ↦ orbitalEigenvalueShift Ωvol W (Z_k k') (Φ_k k') δV) k) := by rfl

variable {Ωvol W w_k Z_k Φ_k} in
/-- Perfect-crystal Brillouin-zone error bound for the inexact dielectric adjoint across `Nmp`
irreducible `k`-points with weights `w_k k ≥ 0`. -/
theorem norm_crystalDielectricAdjoint_sub_inexact_le [∀ k, NeZero (Nocc k)]
    (hΩ : 0 < Ωvol) (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) (hw : ∀ k : Fin Nmp, 0 ≤ w_k k)
    (hZ : ∀ k, (Z_k k).IsUnitaryCols)
    {Φ_perp : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nunocc k)) ℂ}
    (hΦ_perp : ∀ k, (Φ_perp k).IsUnitaryCols)
    (hpart : ∀ k, occupiedProj (Φ_k k) + occupiedProj (Φ_perp k) = 1)
    {Hρ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nb k)) ℂ}
    {ε_unocc : ∀ k : Fin Nmp, Fin (Nunocc k) → ℝ}
    (hH_perp : ∀ k, Hρ_k k * Φ_perp k = Φ_perp k * Matrix.diagonal (fun j ↦ (ε_unocc k j : ℂ)))
    {f_k fDeriv_k ε_occ τcg : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ} (hf : ∀ k n, 0 ≤ f_k k n)
    {ε_next : Fin Nmp → ℝ} (hlt : ∀ k n, ε_occ k n < ε_next k) (hle : ∀ k j, ε_next k ≤ ε_unocc k j)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng))
    {δφQ_approx : ∀ k : Fin Nmp, Fin (Nocc k) → EuclideanSpace ℂ (Fin (Nb k))}
    (hQ_approx : ∀ k n, (unoccupiedProj (Φ_k k)).toEuclideanLin (δφQ_approx k n) = δφQ_approx k n)
    (hres : ∀ k n, K.toEuclideanLin v ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W (Z_k k) (Φ_k k) K v n -
        (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).toEuclideanLin (δφQ_approx k n)‖ ≤
          τcg k n) :
    ‖(crystalDielectricAdjointMatrix Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ K).toEuclideanLin
          v - inexactCrystalDielectricAdjointApply Ωvol W w_k Z_k Φ_k f_k fDeriv_k ε_occ K
          δφQ_approx v‖ ≤
      2 * (Real.sqrt Ng / Real.sqrt Ωvol) * ‖K.toEuclideanLin v‖ *
        ∑ k : Fin Nmp, w_k k * Real.sqrt (Nocc k) *
          (planeWaveInverse Ωvol W (Z_k k) * Φ_k k).maxRowEuclideanNorm *
          Finset.univ.sup' Finset.univ_nonempty
            (fun n ↦ (f_k k n / (ε_next k - ε_occ k n)) * τcg k n) := by
  have hlhs : (crystalDielectricAdjointMatrix Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k
      ε_occ K).toEuclideanLin v = v - crystalSusceptibilityLin Ωvol W w_k Z_k Φ_k Hρ_k f_k
      fDeriv_k ε_occ (K.toEuclideanLin v) := by
    rw [crystalDielectricAdjointMatrix_def, map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    exact congrArg (v - ·) (DFunLike.congr_fun (toEuclideanLin_crystalSusceptibilityMatrix Ωvol W
      w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ) (K.toEuclideanLin v))
  rw [hlhs, inexactCrystalDielectricAdjointApply_def]; dsimp only
  by_cases hKv : K.toEuclideanLin v = 0
  · simp [hKv]
  · rw [show crystalSusceptibilityLin Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ
        (K.toEuclideanLin v) = ‖K.toEuclideanLin v‖ •
        crystalSusceptibilityLin Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ
          (‖K.toEuclideanLin v‖⁻¹ • K.toEuclideanLin v) by
        rw [← LinearMap.map_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hKv)]]
    change ‖(v - ‖K.toEuclideanLin v‖ • ∑ k : Fin Nmp, w_k k • _) -
        (v - ‖K.toEuclideanLin v‖ • ∑ k : Fin Nmp, w_k k • _)‖ ≤ _
    rw [sub_smul_sub_eq_neg, norm_neg, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      ← Finset.sum_sub_distrib]
    calc ‖K.toEuclideanLin v‖ * ‖∑ k : Fin Nmp, _‖ ≤ ‖K.toEuclideanLin v‖ * ∑ k : Fin Nmp, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖K.toEuclideanLin v‖ * ∑ k : Fin Nmp, (2 * (Real.sqrt Ng / Real.sqrt Ωvol) *
            (w_k k * Real.sqrt (Nocc k) * (planeWaveInverse Ωvol W (Z_k k) *
              Φ_k k).maxRowEuclideanNorm * Finset.univ.sup' Finset.univ_nonempty
              (fun n ↦ (f_k k n / (ε_next k - ε_occ k n)) * τcg k n))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (norm_nonneg _)
          rw [← smul_sub, orbitalDensityVec_sub_same, norm_smul, Real.norm_of_nonneg (hw k)]
          have hk := norm_orbital_error_vec_le hΩ hW (hZ k) (Φ_k k) (hΦ_perp k) (hpart k)
            (hH_perp k) (hf k) (hlt k) (hle k) (hQ_approx k) (fun n ↦ hres k n hKv)
          calc w_k k * _ ≤ w_k k * (2 * (planeWaveInverse Ωvol W (Z_k k) *
                  Φ_k k).maxRowEuclideanNorm * (Real.sqrt Ng / Real.sqrt Ωvol) *
                  Real.sqrt (Nocc k) * Finset.univ.sup' Finset.univ_nonempty
                    (fun n ↦ (f_k k n / (ε_next k - ε_occ k n)) * τcg k n)) :=
                mul_le_mul_of_nonneg_left hk (hw k)
            _ = _ := by ring
      _ = _ := by rw [← Finset.mul_sum]; ring

end Crystal

/-! ### 3. Concrete `Fin 2` Non-Vacuity Witness -/
/-- Non-vacuity witness on `Fin 2` (`Ng = 2`, `Nb = 2`, `Nocc = 1`, `Nunocc = 1`) showing that
`susceptibilityMatrix` is nonzero, `dielectricAdjointMatrix` is distinct from `1`, and all
hypotheses of `norm_dielectricAdjoint_sub_inexact_le` hold simultaneously with active perturbation
`K.toEuclideanLin v ≠ 0`. -/
theorem dielectricAdjoint_fin_two_nonvacuous :
    ∃ (Ωvol : ℝ) (W Z : Matrix (Fin 2) (Fin 2) ℂ) (Φ Φ_perp : Matrix (Fin 2) (Fin 1) ℂ)
      (Hρ : Matrix (Fin 2) (Fin 2) ℂ) (f fDeriv ε_occ : Fin 1 → ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
      (v : EuclideanSpace ℝ (Fin 2)),
      0 < Ωvol ∧ W ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ Z.IsUnitaryCols ∧ Φ.IsUnitaryCols ∧
      Φ_perp.IsUnitaryCols ∧ occupiedProj Φ + occupiedProj Φ_perp = 1 ∧
      Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun _ ↦ ((3 : ℝ) : ℂ)) ∧ K.toEuclideanLin v ≠ 0 ∧
      susceptibilityMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ ≠ 0 ∧
      dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K ≠ 1 ∧
      ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
          inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (fun _ ↦ 0) v‖ ≤
        2 * ‖K.toEuclideanLin v‖ * (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
          (Real.sqrt (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / Real.sqrt Ωvol) *
          Finset.univ.sup' Finset.univ_nonempty
            (fun n ↦ (f n / (3 - ε_occ n)) * ‖rescaledSternheimerRHS Ωvol W Z Φ K v n‖) := by
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, 4 / 5], ![4 / 5, -(3 / 5)]]
  let W : Matrix (Fin 2) (Fin 2) ℂ := W₀.map Complex.ofReal
  let Φ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
  let Φ_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(0 : ℂ)], ![1]]
  let Hρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 3]
  let f : Fin 1 → ℝ := ![2]; let fDeriv : Fin 1 → ℝ := ![0]; let ε_occ : Fin 1 → ℝ := ![1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hW_herm : Wᴴ = W := by ext i j; fin_cases i <;> fin_cases j <;> simp [W, W₀]
  have hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hW_herm]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, W₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hΦ, hΦ_perp, hpart, -, -, hpinv, -, -, -⟩ := sternheimer_fin_two_witness
  have hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun _ : Fin 1 ↦ ((3 : ℝ) : ℂ)) := by
    ext i j; fin_cases j; fin_cases i <;> simp [Hρ, Φ_perp, Matrix.mul_apply, Fin.sum_univ_two]
  have hKv : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v ≠ 0 := by
    intro h0; have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h0; simp [v] at h
  have hgw : gridWeight 2 2 = 1 := by rw [gridWeight_def]; exact div_self (by positivity)
  have hFinv : planeWaveInverse 2 W 1 = W := by
    rw [planeWaveInverse_def, hgw, Complex.ofReal_one, inv_one, one_smul, hW_herm, Matrix.mul_one]
  have hF : planeWaveForward 2 W 1 = W := by
    rw [planeWaveForward_def, hgw, Complex.ofReal_one, one_smul, Matrix.conjTranspose_one,
      Matrix.one_mul]
  have hχv : (susceptibilityLin 2 W 1 Φ Hρ f fDeriv ε_occ v).ofLp 0 = -288 / 625 := by
    have hpert : orbitalPertVec 2 W 1 v.ofLp (fun i ↦ Φ i 0) =
        ![((9 / 25 : ℝ) : ℂ), ((12 / 25 : ℝ) : ℂ)] := by
      rw [orbitalPertVec_def, hF, hFinv]; ext i; fin_cases i <;>
        simp [W, W₀, Φ, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    have hrhs : sternheimerRHS 2 W 1 Φ v.ofLp 0 = ![(0 : ℂ), -((12 / 25 : ℝ) : ℂ)] := by
      rw [sternheimerRHS_def, hpert]; ext i; fin_cases i <;>
        simp [Φ, unoccupiedProj_apply, occupiedProj_apply, Matrix.mul_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
    have hQ0 : (sternheimerMatrix Φ Hρ 1).pinv *ᵥ sternheimerRHS 2 W 1 Φ v.ofLp 0 =
        ![(0 : ℂ), -((6 / 25 : ℝ) : ℂ)] := by
      rw [hpinv, hrhs]; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have hP0 : occupiedOrbitalResponse 2 W 1 Φ f fDeriv ε_occ v.ofLp 0 = 0 := by
      rw [occupiedOrbitalResponse_def, Fin.sum_univ_one]
      simp [minimalGaugeWeight_def, occDividedDiff_same, fDeriv]
    have hocc0 : occupationShift fDeriv (orbitalEigenvalueShift 2 W 1 Φ v.ofLp) 0 = 0 := by
      simp [occupationShift_def, fDeriv]
    rw [susceptibilityLin_apply, orbitalDensityVec_apply, Fin.sum_univ_one, hP0, hocc0, zero_mul,
      add_zero, zero_add]
    have hmul : (planeWaveInverse 2 W (1 : Matrix (Fin 2) (Fin 2) ℂ) * Φ) 0 0 = ((3 / 5 : ℝ) : ℂ) :=
      by rw [hFinv]; simp [W, W₀, Φ, Matrix.mul_apply, Fin.sum_univ_two]
    have hvec0 : (planeWaveInverse 2 W (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        ((sternheimerMatrix Φ Hρ (ε_occ 0)).pinv *ᵥ sternheimerRHS 2 W 1 Φ v.ofLp 0)) 0 =
        -((24 / 125 : ℝ) : ℂ) := by
      rw [show ε_occ 0 = 1 from rfl, hQ0, hFinv]
      simp [W, W₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have hLHS : 2 * f 0 * (star ((planeWaveInverse 2 W (1 : Matrix (Fin 2) (Fin 2) ℂ) * Φ) 0 0) *
        (planeWaveInverse 2 W (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          ((sternheimerMatrix Φ Hρ (ε_occ 0)).pinv *ᵥ sternheimerRHS 2 W 1 Φ v.ofLp 0)) 0).re =
        -288 / 625 := by
      rw [hmul, hvec0, RCLike.star_def, Complex.conj_ofReal]; simp [f]; norm_num
    simpa only [zero_add] using hLHS
  have hχ_ne : susceptibilityMatrix 2 W 1 Φ Hρ f fDeriv ε_occ ≠ 0 := fun h0 ↦ by
    have hv := congr_arg (fun L ↦ (L v).ofLp 0)
      (toEuclideanLin_susceptibilityMatrix 2 W 1 Φ Hρ f fDeriv ε_occ)
    rw [h0, map_zero, LinearMap.zero_apply, hχv] at hv; norm_num at hv
  have hE_ne : dielectricAdjointMatrix 2 W 1 Φ Hρ f fDeriv ε_occ 1 ≠ 1 := by
    rw [dielectricAdjointMatrix_def, Matrix.mul_one]; exact fun h1 ↦ hχ_ne (sub_eq_self.mp h1)
  refine ⟨2, W, 1, Φ, Φ_perp, Hρ, f, fDeriv, ε_occ, 1, v, zero_lt_two, hW, Matrix.isUnitaryCols_one,
    hΦ, hΦ_perp, hpart, hH_perp, hKv, hχ_ne, hE_ne, norm_dielectricAdjoint_sub_inexact_le (Φ := Φ)
      (f := f) (fDeriv := fDeriv) (ε_occ := ε_occ)
      (τcg := fun n ↦ ‖rescaledSternheimerRHS 2 W 1 Φ 1 v n‖) zero_lt_two hW
      Matrix.isUnitaryCols_one hΦ_perp hpart hH_perp (fun n ↦ by fin_cases n; norm_num [f])
      (fun n ↦ by fin_cases n; norm_num [ε_occ]) (fun _ ↦ le_rfl) 1 v (fun _ ↦ map_zero _)
      (fun _ _ ↦ by simp)⟩

end Papers.arxiv_2505_02319
