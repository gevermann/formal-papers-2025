module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04905.Defs
public import Papers.arxiv_2511_04905.FactorizedMSE
public import Papers.arxiv_2511_04905.MinimaxCore
public import Papers.arxiv_2511_04905.MinimaxFactorized
public import Papers.arxiv_2511_04905.OperatorFactorization
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Least Favorable Spectral Densities in Classes $\mathcal{D}_{f0}^k \times \mathcal{D}_{Vg}^{Uk}$

Formalizes Subsection 4.1 (Theorems 4.1--4.3) of Luz and Moklyachuk (`arXiv:2511.04905`,
lines 2306--2651):
- Section 1: Admissible spectral density classes $\mathcal{D}_{f0}^k$ and $\mathcal{D}_{Vg}^{Uk}$
  ($k = 1, 2, 3, 4$), real Frobenius pairing $\langle B, f \rangle = \mathrm{Re}\,\mathrm{Tr}(B^\top
  f)$, and convexity of all eight classes.
- Section 2: Hermitian positive-semidefinite trace inequality, general-$T$ PSD-cone KKT optimality
  engine connecting to `TauCeti.subdifferential` via `zero_mem_subdifferential_neg_linear_iff`, and
  exact $T = 1$ / matrix-equality bridges to equations `(eq_4_1f)`--`(eq_4_4g)` and
  `(eq_4_1f_fact)`--`(eq_4_4g_fact)`.
- Section 3: Theorems 4.1, 4.2, and 4.3 (`thm_minimax_D0_DVU`, `thm_minimax_D0_DVU_fact`,
  `thm_minimax_D0_knownG_fact`) for all four class types $k = 1, 2, 3, 4$.

Subsection 4.2 (cointegrated classes $\mathcal{D}_{Vp}^{Uk}$, Theorem 4.4), the Erratum 3 rank
counterexample, and intended-domain non-vacuity witnesses live in
`Papers.«arxiv-2511.04905».MinimaxClassesD0Coint`.
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Matrix Trace Positivity and Admissible Density Classes -/

section AdmissibleClassesD0
variable {r T : ℕ}

/-- Real trace of a positive-semidefinite Hermitian matrix is nonnegative. -/
theorem trace_re_nonneg_of_posSemidef {M : Matrix (Fin T) (Fin T) ℂ} (hM : M.PosSemidef) :
    0 ≤ M.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h := hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))
  rw [show star (Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℂ)) = M i i by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]] at h
  exact (Complex.nonneg_iff.mp h).1
/-- Transpose preserves Hermitian positive-semidefiniteness. -/
theorem posSemidef_transpose {M : Matrix (Fin T) (Fin T) ℂ} (hM : M.PosSemidef) :
    Mᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have hij := congrFun (congrFun hM.1.eq i) j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, RCLike.star_def] at hij ⊢
    simpa using (congrArg star hij).symm
  · have hq := hM.dotProduct_mulVec_nonneg (star x)
    have heq : star x ⬝ᵥ (Mᵀ *ᵥ x) = star (star (star x) ⬝ᵥ (M *ᵥ star x)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, Finset.mul_sum,
        star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        have hji := congrFun (congrFun hM.1.eq j) i
        simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hji; rw [RCLike.star_def, hji]
    rw [heq, star_star, Complex.star_def, Complex.nonneg_iff]
    rw [Complex.nonneg_iff, star_star] at hq; exact ⟨hq.1, by simp [← hq.2]⟩
/-- Fundamental PSD trace inequality: $\mathrm{Re}\,\mathrm{Tr}(A B) \ge 0$ for $A, B \succeq 0$. -/
theorem trace_mul_re_nonneg_of_posSemidef {A B : Matrix (Fin T) (Fin T) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)
  rw [show (A * B).trace = (Sᴴ * B * S).trace by
    rw [← hS_sq, ← Matrix.trace_mul_cycle S B S, hS_psd.1.eq]]
  exact trace_re_nonneg_of_posSemidef (hB.conjTranspose_mul_mul_same S)

/-- Real Frobenius pairing $\langle B, f \rangle = \mathrm{Re}\,\mathrm{Tr}(B^\top f)$
(Subsection 4.1, L2324, L2347, L2483). -/
noncomputable def matFrobInner (B f : Matrix (Fin T) (Fin T) ℂ) : ℝ := (Bᵀ * f).trace.re
/-- Definitional unfolding of `matFrobInner`. -/
lemma matFrobInner_def (B f : Matrix (Fin T) (Fin T) ℂ) :
    matFrobInner B f = (Bᵀ * f).trace.re := by rfl
/-- Additivity of `matFrobInner` in the second argument. -/
theorem matFrobInner_add (B f₁ f₂ : Matrix (Fin T) (Fin T) ℂ) :
    matFrobInner B (f₁ + f₂) = matFrobInner B f₁ + matFrobInner B f₂ := by
  simp [matFrobInner_def, Matrix.mul_add, Matrix.trace_add]
/-- Real homogeneity of `matFrobInner` in the second argument. -/
theorem matFrobInner_smul_real (B f : Matrix (Fin T) (Fin T) ℂ) (c : ℝ) :
    matFrobInner B ((c : ℂ) • f) = c * matFrobInner B f := by
  simp [matFrobInner_def, Matrix.trace_smul]
/-- Entrywise expansion $\langle B, f \rangle = \sum_{i,j} \mathrm{Re}(B_{ji} f_{ji})$. -/
theorem matFrobInner_eq_sum (B f : Matrix (Fin T) (Fin T) ℂ) :
    matFrobInner B f = ∑ i : Fin T, ∑ j : Fin T, (B j i * f j i).re := by
  simp only [matFrobInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Complex.re_sum]
/-- Nonnegativity $\langle B, f \rangle \ge 0$ for positive-semidefinite $B, f$. -/
theorem matFrobInner_nonneg {B f : Matrix (Fin T) (Fin T) ℂ}
    (hB : B.PosSemidef) (hf : f.PosSemidef) : 0 ≤ matFrobInner B f :=
  trace_mul_re_nonneg_of_posSemidef (posSemidef_transpose hB) hf

/-- Admissible Hermitian PSD measurable spectral density on $[-\pi, \pi]$. -/
def IsSpectralDensityOnIcc (f : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef) ∧
  (∀ i j : Fin T, AEMeasurable (fun lam ↦ f lam i j) (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
/-- Unfolding of `IsSpectralDensityOnIcc`. -/
lemma isSpectralDensityOnIcc_iff {f : ℝ → Matrix (Fin T) (Fin T) ℂ} :
    IsSpectralDensityOnIcc f ↔
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef) ∧
      (∀ i j : Fin T, AEMeasurable (fun lam ↦ f lam i j)
        (volume.restrict (Set.Icc (-Real.pi) Real.pi))) := by rfl
/-- Entrywise weighted integrability of $w(\lambda) f(\lambda)$ on $[-\pi, \pi]$. -/
def HasWeightedMomentIntegrable (d s μ : Fin r → ℕ) (f : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  ∀ i j : Fin T, IntervalIntegrable
    (fun lam ↦ (gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam : ℂ) * f lam i j)
    volume (-Real.pi) Real.pi
/-- Unfolding of `HasWeightedMomentIntegrable`. -/
lemma hasWeightedMomentIntegrable_iff {d s μ : Fin r → ℕ} {f : ℝ → Matrix (Fin T) (Fin T) ℂ} :
    HasWeightedMomentIntegrable d s μ f ↔ ∀ i j : Fin T, IntervalIntegrable
      (fun lam ↦ (gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam : ℂ) * f lam i j)
      volume (-Real.pi) Real.pi := by rfl
/-- Entrywise unweighted integrability of $g(\lambda)$ on $[-\pi, \pi]$. -/
def HasMomentIntegrable (g : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  ∀ i j : Fin T, IntervalIntegrable (fun lam ↦ g lam i j) volume (-Real.pi) Real.pi
/-- Unfolding of `HasMomentIntegrable`. -/
lemma hasMomentIntegrable_iff {g : ℝ → Matrix (Fin T) (Fin T) ℂ} :
    HasMomentIntegrable g ↔
      ∀ i j : Fin T, IntervalIntegrable (fun lam ↦ g lam i j) volume (-Real.pi) Real.pi := by rfl
/-- Weighted matrix moment $\frac{1}{2\pi}\int_{-\pi}^{\pi} w(\lambda) f(\lambda)\,d\lambda$. -/
noncomputable def weightedMatrixMoment (d s μ : Fin r → ℕ)
    (f : ℝ → Matrix (Fin T) (Fin T) ℂ) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun i j ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ lam in (-Real.pi)..Real.pi,
    (gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam : ℂ) * f lam i j
/-- Definitional unfolding of `weightedMatrixMoment`. -/
lemma weightedMatrixMoment_def (d s μ : Fin r → ℕ) (f : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    weightedMatrixMoment d s μ f = Matrix.of fun i j ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ lam in (-Real.pi)..Real.pi,
        (gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam : ℂ) * f lam i j := by rfl
/-- Unweighted matrix moment $\frac{1}{2\pi}\int_{-\pi}^{\pi} g(\lambda)\,d\lambda$. -/
noncomputable def matrixMoment (g : ℝ → Matrix (Fin T) (Fin T) ℂ) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun i j ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ lam in (-Real.pi)..Real.pi, g lam i j
/-- Definitional unfolding of `matrixMoment`. -/
lemma matrixMoment_def (g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    matrixMoment g = Matrix.of fun i j ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ lam in (-Real.pi)..Real.pi, g lam i j := by rfl

/-- Admissible class $\mathcal{D}_{f0}^1$ (matrix moment constraint, L2310--2313). -/
def ClassDf0_1 (d s μ : Fin r → ℕ) (P : Matrix (Fin T) (Fin T) ℂ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {f | IsSpectralDensityOnIcc f ∧ HasWeightedMomentIntegrable d s μ f ∧
    weightedMatrixMoment d s μ f = P}
/-- Membership characterization of `ClassDf0_1`. -/
@[simp] lemma mem_classDf0_1_iff (d s μ : Fin r → ℕ) (P : Matrix (Fin T) (Fin T) ℂ)
    (f : ℝ → Matrix (Fin T) (Fin T) ℂ) : f ∈ ClassDf0_1 d s μ P ↔ IsSpectralDensityOnIcc f ∧
      HasWeightedMomentIntegrable d s μ f ∧ weightedMatrixMoment d s μ f = P := by rfl
/-- Admissible class $\mathcal{D}_{f0}^2$ (trace moment constraint, L2314--2317). -/
def ClassDf0_2 (d s μ : Fin r → ℕ) (p : ℝ) : Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {f | IsSpectralDensityOnIcc f ∧ HasWeightedMomentIntegrable d s μ f ∧
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam * (f lam).trace.re = p}
/-- Membership characterization of `ClassDf0_2`. -/
@[simp] lemma mem_classDf0_2_iff (d s μ : Fin r → ℕ) (p : ℝ) (f : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    f ∈ ClassDf0_2 d s μ p ↔ IsSpectralDensityOnIcc f ∧ HasWeightedMomentIntegrable d s μ f ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam * (f lam).trace.re = p := by rfl
/-- Admissible class $\mathcal{D}_{f0}^3$ (diagonal moment constraints, L2318--2321). -/
def ClassDf0_3 (d s μ : Fin r → ℕ) (p : Fin T → ℝ) : Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {f | IsSpectralDensityOnIcc f ∧ HasWeightedMomentIntegrable d s μ f ∧
    ∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * (f lam k k).re = p k}
/-- Membership characterization of `ClassDf0_3`. -/
@[simp] lemma mem_classDf0_3_iff (d s μ : Fin r → ℕ) (p : Fin T → ℝ)
    (f : ℝ → Matrix (Fin T) (Fin T) ℂ) : f ∈ ClassDf0_3 d s μ p ↔ IsSpectralDensityOnIcc f ∧
      HasWeightedMomentIntegrable d s μ f ∧ ∀ k : Fin T, (2 * Real.pi)⁻¹ *
        ∫ lam in (-Real.pi)..Real.pi,
          gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * (f lam k k).re = p k := by rfl
/-- Admissible class $\mathcal{D}_{f0}^4$ (Frobenius moment constraint, L2322--2324). -/
def ClassDf0_4 (d s μ : Fin r → ℕ) (B₁ : Matrix (Fin T) (Fin T) ℂ) (p : ℝ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {f | IsSpectralDensityOnIcc f ∧ HasWeightedMomentIntegrable d s μ f ∧
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * matFrobInner B₁ (f lam) = p}
/-- Membership characterization of `ClassDf0_4`. -/
@[simp] lemma mem_classDf0_4_iff (d s μ : Fin r → ℕ) (B₁ : Matrix (Fin T) (Fin T) ℂ) (p : ℝ)
    (f : ℝ → Matrix (Fin T) (Fin T) ℂ) : f ∈ ClassDf0_4 d s μ B₁ p ↔ IsSpectralDensityOnIcc f ∧
      HasWeightedMomentIntegrable d s μ f ∧ (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * matFrobInner B₁ (f lam) = p := by rfl
/-- Strip class $\mathcal{D}_{Vg}^{U1}$ (Loewner strip and matrix moment, L2328--2330). -/
def ClassDVgU_1 (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (Q : Matrix (Fin T) (Fin T) ℂ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {g | IsSpectralDensityOnIcc g ∧ HasMomentIntegrable g ∧
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (g lam - V lam).PosSemidef ∧ (U lam - g lam).PosSemidef) ∧ matrixMoment g = Q}
/-- Membership characterization of `ClassDVgU_1`. -/
@[simp] lemma mem_classDVgU_1_iff (V U : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (Q : Matrix (Fin T) (Fin T) ℂ) (g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    g ∈ ClassDVgU_1 V U Q ↔ IsSpectralDensityOnIcc g ∧ HasMomentIntegrable g ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (g lam - V lam).PosSemidef ∧ (U lam - g lam).PosSemidef) ∧ matrixMoment g = Q := by rfl
/-- Admissible strip class $\mathcal{D}_{Vg}^{U2}$ (trace strip and trace moment, L2333--2336). -/
def ClassDVgU_2 (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (q : ℝ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {g | IsSpectralDensityOnIcc g ∧ HasMomentIntegrable g ∧
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (V lam).trace.re ≤ (g lam).trace.re ∧ (g lam).trace.re ≤ (U lam).trace.re) ∧
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (g lam).trace.re = q}
/-- Membership characterization of `ClassDVgU_2`. -/
@[simp] lemma mem_classDVgU_2_iff (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (q : ℝ)
    (g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    g ∈ ClassDVgU_2 V U q ↔ IsSpectralDensityOnIcc g ∧ HasMomentIntegrable g ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (V lam).trace.re ≤ (g lam).trace.re ∧ (g lam).trace.re ≤ (U lam).trace.re) ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (g lam).trace.re = q := by rfl
/-- Admissible strip class $\mathcal{D}_{Vg}^{U3}$ (diagonal strip and moments, L2339--2343). -/
def ClassDVgU_3 (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (q : Fin T → ℝ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {g | IsSpectralDensityOnIcc g ∧ HasMomentIntegrable g ∧
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ∀ k : Fin T, (V lam k k).re ≤ (g lam k k).re ∧ (g lam k k).re ≤ (U lam k k).re) ∧
    ∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (g lam k k).re = q k}
/-- Membership characterization of `ClassDVgU_3`. -/
@[simp] lemma mem_classDVgU_3_iff (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (q : Fin T → ℝ)
    (g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    g ∈ ClassDVgU_3 V U q ↔ IsSpectralDensityOnIcc g ∧ HasMomentIntegrable g ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ∀ k : Fin T, (V lam k k).re ≤ (g lam k k).re ∧ (g lam k k).re ≤ (U lam k k).re) ∧
      ∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (g lam k k).re = q k := by rfl
/-- Admissible strip class $\mathcal{D}_{Vg}^{U4}$ (Frobenius strip and moment, L2346--2351). -/
def ClassDVgU_4 (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (B₂ : Matrix (Fin T) (Fin T) ℂ) (q : ℝ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {g | IsSpectralDensityOnIcc g ∧ HasMomentIntegrable g ∧
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      matFrobInner B₂ (V lam) ≤ matFrobInner B₂ (g lam) ∧
      matFrobInner B₂ (g lam) ≤ matFrobInner B₂ (U lam)) ∧
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, matFrobInner B₂ (g lam) = q}
/-- Membership characterization of `ClassDVgU_4`. -/
@[simp] lemma mem_classDVgU_4_iff (V U : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (B₂ : Matrix (Fin T) (Fin T) ℂ) (q : ℝ) (g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    g ∈ ClassDVgU_4 V U B₂ q ↔ IsSpectralDensityOnIcc g ∧ HasMomentIntegrable g ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        matFrobInner B₂ (V lam) ≤ matFrobInner B₂ (g lam) ∧
        matFrobInner B₂ (g lam) ≤ matFrobInner B₂ (U lam)) ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, matFrobInner B₂ (g lam) = q := by rfl

section ConvexityD0
/-- Convex combination of admissible spectral densities stays admissible. -/
theorem isSpectralDensityOnIcc_convexComb {f₁ f₂ : ℝ → Matrix (Fin T) (Fin T) ℂ} {a b : ℝ}
    (hf₁ : IsSpectralDensityOnIcc f₁) (hf₂ : IsSpectralDensityOnIcc f₂) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsSpectralDensityOnIcc (a • f₁ + b • f₂) :=
  ⟨(hf₁.1.and hf₂.1).mono fun _ ⟨h1, h2⟩ ↦ (h1.smul ha).add (h2.smul hb), fun i j ↦
    (((hf₁.2 i j).const_mul (a : ℂ)).add ((hf₂.2 i j).const_mul (b : ℂ))).congr <|
      Eventually.of_forall fun _ ↦ by simp [Complex.real_smul]⟩
/-- Convex combination preserves weighted entrywise integrability. -/
theorem hasWeightedMomentIntegrable_convexComb {d s μ : Fin r → ℕ}
    {f₁ f₂ : ℝ → Matrix (Fin T) (Fin T) ℂ} {a b : ℝ}
    (hf₁ : HasWeightedMomentIntegrable d s μ f₁) (hf₂ : HasWeightedMomentIntegrable d s μ f₂) :
    HasWeightedMomentIntegrable d s μ (a • f₁ + b • f₂) := fun i j ↦
  (((hf₁ i j).const_mul (a : ℂ)).add ((hf₂ i j).const_mul (b : ℂ))).congr fun _ _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    ring
/-- Convex combination preserves unweighted entrywise integrability. -/
theorem hasMomentIntegrable_convexComb {g₁ g₂ : ℝ → Matrix (Fin T) (Fin T) ℂ} {a b : ℝ}
    (hg₁ : HasMomentIntegrable g₁) (hg₂ : HasMomentIntegrable g₂) :
    HasMomentIntegrable (a • g₁ + b • g₂) := fun i j ↦
  (((hg₁ i j).const_mul (a : ℂ)).add ((hg₂ i j).const_mul (b : ℂ))).congr fun _ _ ↦ by
    simp [Complex.real_smul]
private lemma intervalIntegrable_re {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ (f x).re) volume a b :=
  ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩
private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h2 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s h2), ih h2]
private lemma convex_le_comb {a b x y u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ≤ u) (hy : y ≤ u) : a * x + b * y ≤ u :=
  (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul, hab, one_mul])
private lemma le_convex_comb {a b x y v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : v ≤ x) (hy : v ≤ y) : v ≤ a * x + b * y :=
  (by rw [← add_mul, hab, one_mul] : v = a * v + b * v).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))
/-- Entrywise weighted integrability implies integrability of `w(λ) * Re Tr(M * f(λ))`. -/
theorem intervalIntegrable_weighted_trace_mul {d s μ : Fin r → ℕ}
    {f : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf : HasWeightedMomentIntegrable d s μ f)
    (M : Matrix (Fin T) (Fin T) ℂ) :
    IntervalIntegrable (fun lam ↦
      gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam * (M * f lam).trace.re)
      volume (-Real.pi) Real.pi :=
  (intervalIntegrable_finset_sum Finset.univ fun i _ ↦ intervalIntegrable_finset_sum Finset.univ
    fun j _ ↦ intervalIntegrable_re ((hf j i).const_mul (M i j))).congr fun _ _ ↦ by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Complex.re_ofReal_mul]; congr 1; ring
/-- Entrywise unweighted integrability implies integrability of `Re Tr(M * g(λ))`. -/
theorem intervalIntegrable_trace_mul {g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hg : HasMomentIntegrable g) (M : Matrix (Fin T) (Fin T) ℂ) :
    IntervalIntegrable (fun lam ↦ (M * g lam).trace.re) volume (-Real.pi) Real.pi :=
  (intervalIntegrable_finset_sum Finset.univ fun i _ ↦ intervalIntegrable_finset_sum Finset.univ
    fun j _ ↦ intervalIntegrable_re ((hg j i).const_mul (M i j))).congr fun _ _ ↦ by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
private lemma convex_complex_integral_eq {u : ℝ → ℝ} {f₁ f₂ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {P : Matrix (Fin T) (Fin T) ℂ} {a b : ℝ} (hab : a + b = 1)
    (hi₁ : ∀ i j, IntervalIntegrable (fun lam ↦ (u lam : ℂ) * f₁ lam i j) volume (-Real.pi) Real.pi)
    (hi₂ : ∀ i j, IntervalIntegrable (fun lam ↦ (u lam : ℂ) * f₂ lam i j) volume (-Real.pi) Real.pi)
    (h₁ : Matrix.of (fun i j ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ lam in (-Real.pi)..Real.pi,
      (u lam : ℂ) * f₁ lam i j) = P)
    (h₂ : Matrix.of (fun i j ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ lam in (-Real.pi)..Real.pi,
      (u lam : ℂ) * f₂ lam i j) = P) :
    Matrix.of (fun i j ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ lam in (-Real.pi)..Real.pi,
      (u lam : ℂ) * (a • f₁ + b • f₂) lam i j) = P := by
  ext i j; have e1 := congrFun (congrFun h₁ i) j; have e2 := congrFun (congrFun h₂ i) j
  simp only [Matrix.of_apply] at e1 e2 ⊢
  rw [show (fun lam ↦ (u lam : ℂ) * (a • f₁ + b • f₂) lam i j) = fun lam ↦
      (a : ℂ) * ((u lam : ℂ) * f₁ lam i j) + (b : ℂ) * ((u lam : ℂ) * f₂ lam i j) from
    funext fun _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul]; ring,
    intervalIntegral.integral_add ((hi₁ i j).const_mul _) ((hi₂ i j).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add,
    mul_left_comm _ (a : ℂ), mul_left_comm _ (b : ℂ), e1, e2, ← add_mul, ← Complex.ofReal_add,
    hab, Complex.ofReal_one, one_mul]
private lemma convex_real_integral_eq {φ₁ φ₂ φ : ℝ → ℝ} {a b c : ℝ} (hab : a + b = 1)
    (hi₁ : IntervalIntegrable φ₁ volume (-Real.pi) Real.pi)
    (hi₂ : IntervalIntegrable φ₂ volume (-Real.pi) Real.pi)
    (hφ : ∀ lam, φ lam = a * φ₁ lam + b * φ₂ lam)
    (h₁ : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, φ₁ lam = c)
    (h₂ : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, φ₂ lam = c) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, φ lam = c := by
  rw [show φ = fun lam ↦ a * φ₁ lam + b * φ₂ lam from funext hφ,
    intervalIntegral.integral_add (hi₁.const_mul a) (hi₂.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add,
    mul_left_comm _ a, mul_left_comm _ b, h₁, h₂]; linear_combination c * hab
/-- Convexity of $\mathcal{D}_{f0}^1$. -/
theorem convex_classDf0_1 (d s μ : Fin r → ℕ) (P : Matrix (Fin T) (Fin T) ℂ) :
    Convex ℝ (ClassDf0_1 d s μ P) := fun _ hf₁ _ hf₂ _ _ ha hb hab ↦
  ⟨isSpectralDensityOnIcc_convexComb hf₁.1 hf₂.1 ha hb,
    hasWeightedMomentIntegrable_convexComb hf₁.2.1 hf₂.2.1,
    convex_complex_integral_eq hab hf₁.2.1 hf₂.2.1 hf₁.2.2 hf₂.2.2⟩
/-- Convexity of $\mathcal{D}_{f0}^2$. -/
theorem convex_classDf0_2 (d s μ : Fin r → ℕ) (p : ℝ) :
    Convex ℝ (ClassDf0_2 (T := T) d s μ p) := fun _ hf₁ _ hf₂ _ _ ha hb hab ↦
  ⟨isSpectralDensityOnIcc_convexComb hf₁.1 hf₂.1 ha hb,
    hasWeightedMomentIntegrable_convexComb hf₁.2.1 hf₂.2.1,
    convex_real_integral_eq hab (by simpa using intervalIntegrable_weighted_trace_mul hf₁.2.1 1)
      (by simpa using intervalIntegrable_weighted_trace_mul hf₂.2.1 1)
      (fun _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, Matrix.trace_add, Matrix.trace_smul,
        Complex.real_smul, Complex.add_re, Complex.re_ofReal_mul]; ring) hf₁.2.2 hf₂.2.2⟩
/-- Convexity of $\mathcal{D}_{f0}^3$. -/
theorem convex_classDf0_3 (d s μ : Fin r → ℕ) (p : Fin T → ℝ) : Convex ℝ (ClassDf0_3 d s μ p) :=
  fun _ hf₁ _ hf₂ _ _ ha hb hab ↦
    ⟨isSpectralDensityOnIcc_convexComb hf₁.1 hf₂.1 ha hb,
      hasWeightedMomentIntegrable_convexComb hf₁.2.1 hf₂.2.1, fun k ↦
      convex_real_integral_eq hab
        ((intervalIntegrable_re (hf₁.2.1 k k)).congr fun _ _ ↦ by rw [Complex.re_ofReal_mul])
        ((intervalIntegrable_re (hf₂.2.1 k k)).congr fun _ _ ↦ by rw [Complex.re_ofReal_mul])
        (fun _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul, Complex.add_re, Complex.re_ofReal_mul]; ring)
        (hf₁.2.2 k) (hf₂.2.2 k)⟩
/-- Convexity of $\mathcal{D}_{f0}^4$. -/
theorem convex_classDf0_4 (d s μ : Fin r → ℕ) (B₁ : Matrix (Fin T) (Fin T) ℂ) (p : ℝ) :
    Convex ℝ (ClassDf0_4 d s μ B₁ p) := fun f₁ hf₁ f₂ hf₂ a b ha hb hab ↦
  ⟨isSpectralDensityOnIcc_convexComb hf₁.1 hf₂.1 ha hb,
    hasWeightedMomentIntegrable_convexComb hf₁.2.1 hf₂.2.1,
    convex_real_integral_eq hab (intervalIntegrable_weighted_trace_mul hf₁.2.1 B₁ᵀ)
      (intervalIntegrable_weighted_trace_mul hf₂.2.1 B₁ᵀ) (fun lam ↦ by
        rw [show (a • f₁ + b • f₂) lam = (a : ℂ) • f₁ lam + (b : ℂ) • f₂ lam from by
          ext i j; simp [Complex.real_smul], matFrobInner_add, matFrobInner_smul_real,
          matFrobInner_smul_real, matFrobInner_def, matFrobInner_def]; ring) hf₁.2.2 hf₂.2.2⟩
/-- Convexity of $\mathcal{D}_{Vg}^{U1}$. -/
theorem convex_classDVgU_1 (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (Q : Matrix (Fin T) (Fin T) ℂ) :
    Convex ℝ (ClassDVgU_1 V U Q) := fun g₁ hg₁ g₂ hg₂ a b ha hb hab ↦
  ⟨isSpectralDensityOnIcc_convexComb hg₁.1 hg₂.1 ha hb,
    hasMomentIntegrable_convexComb hg₁.2.1 hg₂.2.1,
    (hg₁.2.2.1.and hg₂.2.2.1).mono fun lam ⟨⟨hv1, hu1⟩, ⟨hv2, hu2⟩⟩ ↦ by
      have h1c : (a : ℂ) + (b : ℂ) = 1 := by rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
      rw [show (a • g₁ + b • g₂) lam - V lam = a • (g₁ lam - V lam) + b • (g₂ lam - V lam) from by
            ext i j; simp only [Pi.add_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.add_apply,
              Matrix.smul_apply, Complex.real_smul]; linear_combination V lam i j * h1c,
          show U lam - (a • g₁ + b • g₂) lam = a • (U lam - g₁ lam) + b • (U lam - g₂ lam) from by
            ext i j; simp only [Pi.add_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.add_apply,
              Matrix.smul_apply, Complex.real_smul]; linear_combination -U lam i j * h1c]
      exact ⟨(hv1.smul ha).add (hv2.smul hb), (hu1.smul ha).add (hu2.smul hb)⟩, by
      rw [matrixMoment_def]
      simpa only [Complex.ofReal_one, one_mul] using convex_complex_integral_eq (u := fun _ ↦ 1) hab
        (fun i j ↦ by simpa only [Complex.ofReal_one, one_mul] using hg₁.2.1 i j)
        (fun i j ↦ by simpa only [Complex.ofReal_one, one_mul] using hg₂.2.1 i j)
        (by simpa only [matrixMoment_def, Complex.ofReal_one, one_mul] using hg₁.2.2.2)
        (by simpa only [matrixMoment_def, Complex.ofReal_one, one_mul] using hg₂.2.2.2)⟩
/-- Convexity of $\mathcal{D}_{Vg}^{U2}$. -/
theorem convex_classDVgU_2 (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (q : ℝ) :
    Convex ℝ (ClassDVgU_2 V U q) := fun g₁ hg₁ g₂ hg₂ a b ha hb hab ↦
  ⟨isSpectralDensityOnIcc_convexComb hg₁.1 hg₂.1 ha hb,
    hasMomentIntegrable_convexComb hg₁.2.1 hg₂.2.1,
    (hg₁.2.2.1.and hg₂.2.2.1).mono fun lam ⟨⟨hv1, hu1⟩, ⟨hv2, hu2⟩⟩ ↦ by
      rw [show ((a • g₁ + b • g₂) lam).trace.re = a * (g₁ lam).trace.re + b * (g₂ lam).trace.re
        by simp [Complex.real_smul]]
      exact ⟨le_convex_comb ha hb hab hv1 hv2, convex_le_comb ha hb hab hu1 hu2⟩,
    convex_real_integral_eq hab (by simpa using intervalIntegrable_trace_mul hg₁.2.1 1)
      (by simpa using intervalIntegrable_trace_mul hg₂.2.1 1)
      (fun _ ↦ by simp [Complex.real_smul]) hg₁.2.2.2 hg₂.2.2.2⟩
/-- Convexity of $\mathcal{D}_{Vg}^{U3}$. -/
theorem convex_classDVgU_3 (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (q : Fin T → ℝ) :
    Convex ℝ (ClassDVgU_3 V U q) := fun g₁ hg₁ g₂ hg₂ a b ha hb hab ↦
  ⟨isSpectralDensityOnIcc_convexComb hg₁.1 hg₂.1 ha hb,
    hasMomentIntegrable_convexComb hg₁.2.1 hg₂.2.1,
    (hg₁.2.2.1.and hg₂.2.2.1).mono fun lam ⟨h1, h2⟩ k ↦ by
      rw [show ((a • g₁ + b • g₂) lam k k).re = a * (g₁ lam k k).re + b * (g₂ lam k k).re
        by simp [Complex.real_smul]]
      exact ⟨le_convex_comb ha hb hab (h1 k).1 (h2 k).1,
        convex_le_comb ha hb hab (h1 k).2 (h2 k).2⟩,
    fun k ↦ convex_real_integral_eq hab (intervalIntegrable_re (hg₁.2.1 k k))
      (intervalIntegrable_re (hg₂.2.1 k k)) (fun _ ↦ by simp [Complex.real_smul])
      (hg₁.2.2.2 k) (hg₂.2.2.2 k)⟩
/-- Convexity of $\mathcal{D}_{Vg}^{U4}$. -/
theorem convex_classDVgU_4 (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (B₂ : Matrix (Fin T) (Fin T) ℂ)
    (q : ℝ) : Convex ℝ (ClassDVgU_4 V U B₂ q) := fun g₁ hg₁ g₂ hg₂ a b ha hb hab ↦
  ⟨isSpectralDensityOnIcc_convexComb hg₁.1 hg₂.1 ha hb,
    hasMomentIntegrable_convexComb hg₁.2.1 hg₂.2.1,
    (hg₁.2.2.1.and hg₂.2.2.1).mono fun lam ⟨⟨hv1, hu1⟩, ⟨hv2, hu2⟩⟩ ↦ by
      rw [show (a • g₁ + b • g₂) lam = (a : ℂ) • g₁ lam + (b : ℂ) • g₂ lam from by
        ext i j; simp [Complex.real_smul], matFrobInner_add, matFrobInner_smul_real,
        matFrobInner_smul_real]
      exact ⟨le_convex_comb ha hb hab hv1 hv2, convex_le_comb ha hb hab hu1 hu2⟩,
    convex_real_integral_eq hab (intervalIntegrable_trace_mul hg₁.2.1 B₂ᵀ)
      (intervalIntegrable_trace_mul hg₂.2.1 B₂ᵀ) (fun lam ↦ by
        rw [show (a • g₁ + b • g₂) lam = (a : ℂ) • g₁ lam + (b : ℂ) • g₂ lam from by
          ext i j; simp [Complex.real_smul], matFrobInner_add, matFrobInner_smul_real,
          matFrobInner_smul_real, matFrobInner_def, matFrobInner_def]) hg₁.2.2.2 hg₂.2.2.2⟩
end ConvexityD0

end AdmissibleClassesD0

/-! ### Section 2: General-$T$ PSD-Cone KKT Engine and Exact $T = 1$ Equations -/

section PSDKktEngine
variable {r T : ℕ}

/-- Linearized trace integral $\frac{1}{2\pi}\int_{-\pi}^{\pi}
\mathrm{Re}\,\mathrm{Tr}(W(\lambda) f(\lambda))\,d\lambda$. -/
noncomputable def traceIntegral (W f : ℝ → Matrix (Fin T) (Fin T) ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * f lam).trace.re
/-- Definitional unfolding of `traceIntegral`. -/
lemma traceIntegral_def (W f : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    traceIntegral W f = (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      (W lam * f lam).trace.re := by rfl

/-- Master PSD-cone KKT inequality: dual feasibility $D - W \succeq 0$, complementary slackness
$\mathrm{Re}\,\mathrm{Tr}((D - W) g_0) = 0$, strip dominance, and fixed moment imply
`traceIntegral W g ≤ traceIntegral W g₀`. -/
theorem traceIntegral_le_of_kkt {W D : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {M : Matrix (Fin T) (Fin T) ℂ} {u : ℝ → ℝ} {g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hdual : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (D lam - W lam).PosSemidef)
    (hslack : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ((D lam - W lam) * g₀ lam).trace.re = 0)
    (hstrip : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ((D lam - (u lam : ℂ) • M) * g lam).trace.re ≤
        ((D lam - (u lam : ℂ) • M) * g₀ lam).trace.re)
    (hmom : ∫ lam in (-Real.pi)..Real.pi, u lam * (M * g lam).trace.re =
      ∫ lam in (-Real.pi)..Real.pi, u lam * (M * g₀ lam).trace.re)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi)
    (hiM : IntervalIntegrable (fun lam ↦ u lam * (M * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hiM0 : IntervalIntegrable (fun lam ↦ u lam * (M * g₀ lam).trace.re)
      volume (-Real.pi) Real.pi) :
    traceIntegral W g ≤ traceIntegral W g₀ := by
  rw [traceIntegral_def, traceIntegral_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hle : (∫ l in (-Real.pi)..Real.pi, ((W l * g l).trace.re - u l * (M * g l).trace.re)) ≤
      ∫ l in (-Real.pi)..Real.pi, ((W l * g₀ l).trace.re - u l * (M * g₀ l).trace.re) := by
    rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
    refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp (hiW.sub hiM))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp (hiW0.sub hiM0))
      (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self ?_)
    filter_upwards [hg_psd, hdual, hslack, hstrip] with lam hg hd hs hst
    have hnn := trace_mul_re_nonneg_of_posSemidef hd hg
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.re_ofReal_mul] at hnn hs hst; linarith
  rw [intervalIntegral.integral_sub hiW hiM, intervalIntegral.integral_sub hiW0 hiM0, hmom] at hle
  linarith
/-- Canonical dual evaluation pairing on density pairs $(f, g)$ with `Module.Dual ℝ`. -/
noncomputable def densityDualPairing (T : ℕ) :
    ((ℝ → Matrix (Fin T) (Fin T) ℂ) × (ℝ → Matrix (Fin T) (Fin T) ℂ)) →ₗ[ℝ]
      (Module.Dual ℝ ((ℝ → Matrix (Fin T) (Fin T) ℂ) × (ℝ → Matrix (Fin T) (Fin T) ℂ))) →ₗ[ℝ] ℝ :=
  (LinearMap.id : Module.Dual ℝ _ →ₗ[ℝ] _ →ₗ[ℝ] ℝ).flip
/-- Existence of a dual functional extending `traceIntegral Wf f + traceIntegral Wg g` on all
integrable density pairs, yielding $0 \in \partial(-B(\cdot, q) + \delta_{\mathcal{D}})$ via
`zero_mem_subdifferential_neg_linear_iff`. -/
theorem exists_dual_zero_mem_subdifferential_of_trace_max
    {Wf Wg : ℝ → Matrix (Fin T) (Fin T) ℂ} {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg)
    (hiF : ∀ f ∈ Df, IntervalIntegrable (fun l ↦ (Wf l * f l).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ Dg, IntervalIntegrable (fun l ↦ (Wg l * g l).trace.re) volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, traceIntegral Wf f ≤ traceIntegral Wf f₀)
    (hmaxG : ∀ g ∈ Dg, traceIntegral Wg g ≤ traceIntegral Wg g₀) :
    ∃ q : Module.Dual ℝ ((ℝ → Matrix (Fin T) (Fin T) ℂ) × (ℝ → Matrix (Fin T) (Fin T) ℂ)),
      (∀ f ∈ Df, ∀ g ∈ Dg,
        densityDualPairing T (f, g) q = traceIntegral Wf f + traceIntegral Wg g) ∧
      (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing T)
        (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -densityDualPairing T fg q)) (f₀, g₀) := by
  have hadd : ∀ {W f₁ f₂ : ℝ → Matrix (Fin T) (Fin T) ℂ},
      IntervalIntegrable (fun l ↦ (W l * f₁ l).trace.re) volume (-Real.pi) Real.pi →
      IntervalIntegrable (fun l ↦ (W l * f₂ l).trace.re) volume (-Real.pi) Real.pi →
      traceIntegral W (f₁ + f₂) = traceIntegral W f₁ + traceIntegral W f₂ := fun h1 h2 ↦ by
    rw [traceIntegral_def, traceIntegral_def, traceIntegral_def, ← mul_add,
      ← intervalIntegral.integral_add h1 h2]
    exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by
      simp [Matrix.mul_add, Matrix.trace_add])
  have hsmul : ∀ {W f : ℝ → Matrix (Fin T) (Fin T) ℂ} (c : ℝ),
      traceIntegral W (c • f) = c * traceIntegral W f := fun c ↦ by
    rw [traceIntegral_def, traceIntegral_def, mul_left_comm,
      ← intervalIntegral.integral_const_mul c]
    exact congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun _ _ ↦ by
      simp [Matrix.trace_smul, Complex.real_smul])
  let S : Submodule ℝ ((ℝ → Matrix (Fin T) (Fin T) ℂ) × (ℝ → Matrix (Fin T) (Fin T) ℂ)) :=
    { carrier := {fg | IntervalIntegrable (fun l ↦ (Wf l * fg.1 l).trace.re) volume (-Real.pi)
          Real.pi ∧ IntervalIntegrable (fun l ↦ (Wg l * fg.2 l).trace.re) volume (-Real.pi) Real.pi}
      add_mem' := fun hx hy ↦ ⟨(hx.1.add hy.1).congr fun _ _ ↦ by
          simp [Matrix.mul_add, Matrix.trace_add],
        (hx.2.add hy.2).congr fun _ _ ↦ by simp [Matrix.mul_add, Matrix.trace_add]⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun c _ hx ↦ ⟨(hx.1.const_mul c).congr fun _ _ ↦ by
          simp [Matrix.trace_smul, Complex.real_smul],
        (hx.2.const_mul c).congr fun _ _ ↦ by simp [Matrix.trace_smul, Complex.real_smul]⟩ }
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ traceIntegral Wf x.1.1 + traceIntegral Wg x.1.2
      map_add' := fun x y ↦ by
        change traceIntegral Wf (x.1.1 + y.1.1) + traceIntegral Wg (x.1.2 + y.1.2) = _
        rw [hadd x.2.1 y.2.1, hadd x.2.2 y.2.2]; ring
      map_smul' := fun c x ↦ by
        change traceIntegral Wf (c • x.1.1) + traceIntegral Wg (c • x.1.2) = _
        rw [hsmul c, hsmul c, RingHom.id_apply, smul_eq_mul]; ring }
  obtain ⟨q, hq⟩ := LinearMap.exists_extend L
  have hq_eq : ∀ f ∈ Df, ∀ g ∈ Dg,
      densityDualPairing T (f, g) q = traceIntegral Wf f + traceIntegral Wg g := fun f hf g hg ↦
    congrArg (fun φ : S →ₗ[ℝ] ℝ ↦ φ ⟨(f, g), ⟨hiF f hf, hiG g hg⟩⟩) hq
  refine ⟨q, hq_eq,
    (zero_mem_subdifferential_neg_linear_iff (densityDualPairing T) (Df ×ˢ Dg) q).mpr
      ⟨⟨hf₀, hg₀⟩, fun fg hfg ↦ ?_⟩⟩
  rw [hq_eq fg.1 hfg.1 fg.2 hfg.2, hq_eq f₀ hf₀ g₀ hg₀]
  exact add_le_add (hmaxF fg.1 hfg.1) (hmaxG fg.2 hfg.2)
/-- Transfer of $0 \in \partial(-u + \delta_{\mathcal{D}})$ when two objectives agree on
$\mathcal{D}$. -/
theorem zero_mem_subdifferential_congr_on {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {D : Set E} {u v : E → ℝ} {x₀ : E}
    (heq : ∀ x ∈ D, u x = v x)
    (hsub : (0 : F) ∈ TauCeti.subdifferential B (constrainedObj D u) x₀) :
    (0 : F) ∈ TauCeti.subdifferential B (constrainedObj D v) x₀ := by
  rwa [← show constrainedObj D u = constrainedObj D v from funext fun x ↦ by
    by_cases hx : x ∈ D <;> simp [constrainedObj_apply_of_mem, constrainedObj_apply_of_notMem,
      hx, heq]]

/-- PSD-cone KKT condition on $\mathcal{D}_{f0}^1$ with Hermitian multiplier matrix $M_f$. -/
def IsKktDf0_1 (d s μ : Fin r → ℕ) (W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (M_f : Matrix (Fin T) (Fin T) ℂ) : Prop :=
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    ((gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam : ℂ) • M_f - W lam).PosSemidef) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam : ℂ) • M_f - W lam) * f₀ lam).trace.re = 0)
/-- Unfolding of `IsKktDf0_1`. -/
lemma isKktDf0_1_iff (d s μ : Fin r → ℕ) (W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (M_f : Matrix (Fin T) (Fin T) ℂ) : IsKktDf0_1 d s μ W f₀ M_f ↔
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ((gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam : ℂ) • M_f - W lam).PosSemidef) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (((gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam : ℂ) • M_f - W lam) * f₀ lam).trace.re = 0)
    := by rfl
/-- PSD-cone KKT condition on $\mathcal{D}_{f0}^2$ with scalar multiplier $c_f \in \mathbb{R}$. -/
def IsKktDf0_2 (d s μ : Fin r → ℕ) (W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (c_f : ℝ) : Prop :=
  IsKktDf0_1 d s μ W f₀ ((c_f : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ))
/-- Unfolding of `IsKktDf0_2`. -/
lemma isKktDf0_2_iff (d s μ : Fin r → ℕ) (W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (c_f : ℝ) :
    IsKktDf0_2 d s μ W f₀ c_f ↔
      IsKktDf0_1 d s μ W f₀ ((c_f : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ)) := by rfl
/-- PSD-cone KKT condition on $\mathcal{D}_{f0}^3$ with diagonal multipliers $c_f$. -/
def IsKktDf0_3 (d s μ : Fin r → ℕ) (W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (c_f : Fin T → ℝ) : Prop :=
  IsKktDf0_1 d s μ W f₀ (Matrix.diagonal fun k ↦ (c_f k : ℂ))
/-- Unfolding of `IsKktDf0_3`. -/
lemma isKktDf0_3_iff (d s μ : Fin r → ℕ) (W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (c_f : Fin T → ℝ) :
    IsKktDf0_3 d s μ W f₀ c_f ↔
      IsKktDf0_1 d s μ W f₀ (Matrix.diagonal fun k ↦ (c_f k : ℂ)) := by rfl
/-- PSD-cone KKT condition on $\mathcal{D}_{f0}^4$ with multiplier $c_f B_1^\top$. -/
def IsKktDf0_4 (d s μ : Fin r → ℕ) (B₁ : Matrix (Fin T) (Fin T) ℂ)
    (W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (c_f : ℝ) : Prop :=
  IsKktDf0_1 d s μ W f₀ ((c_f : ℂ) • B₁ᵀ)
/-- Unfolding of `IsKktDf0_4`. -/
lemma isKktDf0_4_iff (d s μ : Fin r → ℕ) (B₁ : Matrix (Fin T) (Fin T) ℂ)
    (W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (c_f : ℝ) :
    IsKktDf0_4 d s μ B₁ W f₀ c_f ↔ IsKktDf0_1 d s μ W f₀ ((c_f : ℂ) • B₁ᵀ) := by rfl
/-- PSD-cone KKT on $\mathcal{D}_{Vg}^{U1}$ with $M_g, \Gamma_1 \preceq 0 \preceq \Gamma_2$. -/
def IsKktDVgU_1 (V U W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (M_g : Matrix (Fin T) (Fin T) ℂ)
    (Γ₁ Γ₂ : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (M_g + Γ₁ lam + Γ₂ lam - W lam).PosSemidef ∧
    ((M_g + Γ₁ lam + Γ₂ lam - W lam) * g₀ lam).trace.re = 0 ∧ (-Γ₁ lam).PosSemidef ∧
    (Γ₂ lam).PosSemidef ∧ (Γ₁ lam * (g₀ lam - V lam)).trace.re = 0 ∧
    (Γ₂ lam * (U lam - g₀ lam)).trace.re = 0
/-- Unfolding of `IsKktDVgU_1`. -/
lemma isKktDVgU_1_iff (V U W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (M_g : Matrix (Fin T) (Fin T) ℂ)
    (Γ₁ Γ₂ : ℝ → Matrix (Fin T) (Fin T) ℂ) : IsKktDVgU_1 V U W g₀ M_g Γ₁ Γ₂ ↔
      ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (M_g + Γ₁ lam + Γ₂ lam - W lam).PosSemidef ∧
        ((M_g + Γ₁ lam + Γ₂ lam - W lam) * g₀ lam).trace.re = 0 ∧ (-Γ₁ lam).PosSemidef ∧
        (Γ₂ lam).PosSemidef ∧ (Γ₁ lam * (g₀ lam - V lam)).trace.re = 0 ∧
        (Γ₂ lam * (U lam - g₀ lam)).trace.re = 0 := by rfl
/-- PSD-cone KKT condition on $\mathcal{D}_{Vg}^{U2}$ with $c_g, \gamma_1 \le 0 \le \gamma_2$. -/
def IsKktDVgU_2 (V U W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (c_g : ℝ) (γ₁ γ₂ : ℝ → ℝ) : Prop :=
  ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((c_g + γ₁ lam + γ₂ lam : ℝ) : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ) - W lam).PosSemidef ∧
    ((((c_g + γ₁ lam + γ₂ lam : ℝ) : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ) - W lam) *
      g₀ lam).trace.re = 0 ∧ γ₁ lam ≤ 0 ∧ 0 ≤ γ₂ lam ∧
    γ₁ lam * ((g₀ lam).trace.re - (V lam).trace.re) = 0 ∧
    γ₂ lam * ((U lam).trace.re - (g₀ lam).trace.re) = 0
/-- Unfolding of `IsKktDVgU_2`. -/
lemma isKktDVgU_2_iff (V U W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (c_g : ℝ) (γ₁ γ₂ : ℝ → ℝ) :
    IsKktDVgU_2 V U W g₀ c_g γ₁ γ₂ ↔ ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (((c_g + γ₁ lam + γ₂ lam : ℝ) : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ) - W lam).PosSemidef ∧
      ((((c_g + γ₁ lam + γ₂ lam : ℝ) : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ) - W lam) *
        g₀ lam).trace.re = 0 ∧ γ₁ lam ≤ 0 ∧ 0 ≤ γ₂ lam ∧
      γ₁ lam * ((g₀ lam).trace.re - (V lam).trace.re) = 0 ∧
      γ₂ lam * ((U lam).trace.re - (g₀ lam).trace.re) = 0 := by rfl
/-- PSD-cone KKT condition on $\mathcal{D}_{Vg}^{U3}$ with diagonal $c_g, \gamma_1, \gamma_2$. -/
def IsKktDVgU_3 (V U W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (c_g : Fin T → ℝ) (γ₁ γ₂ : ℝ → Fin T → ℝ) : Prop :=
  ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (Matrix.diagonal (fun k ↦ ((c_g k + γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) - W lam).PosSemidef ∧
    ((Matrix.diagonal (fun k ↦ ((c_g k + γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) - W lam) *
      g₀ lam).trace.re = 0 ∧ ∀ k : Fin T, γ₁ lam k ≤ 0 ∧ 0 ≤ γ₂ lam k ∧
      γ₁ lam k * ((g₀ lam k k).re - (V lam k k).re) = 0 ∧
      γ₂ lam k * ((U lam k k).re - (g₀ lam k k).re) = 0
/-- Unfolding of `IsKktDVgU_3`. -/
lemma isKktDVgU_3_iff (V U W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (c_g : Fin T → ℝ) (γ₁ γ₂ : ℝ → Fin T → ℝ) : IsKktDVgU_3 V U W g₀ c_g γ₁ γ₂ ↔
      ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (Matrix.diagonal (fun k ↦ ((c_g k + γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) - W lam).PosSemidef ∧
        ((Matrix.diagonal (fun k ↦ ((c_g k + γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) - W lam) *
          g₀ lam).trace.re = 0 ∧ ∀ k : Fin T, γ₁ lam k ≤ 0 ∧ 0 ≤ γ₂ lam k ∧
          γ₁ lam k * ((g₀ lam k k).re - (V lam k k).re) = 0 ∧
          γ₂ lam k * ((U lam k k).re - (g₀ lam k k).re) = 0 := by rfl
/-- PSD-cone KKT on $\mathcal{D}_{Vg}^{U4}$ with $c_g, \gamma'_1, \gamma'_2$ scaling $B_2^\top$. -/
def IsKktDVgU_4 (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (B₂ : Matrix (Fin T) (Fin T) ℂ)
    (W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (c_g : ℝ) (γ₁ γ₂ : ℝ → ℝ) : Prop :=
  ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((c_g + γ₁ lam + γ₂ lam : ℝ) : ℂ) • B₂ᵀ - W lam).PosSemidef ∧
    ((((c_g + γ₁ lam + γ₂ lam : ℝ) : ℂ) • B₂ᵀ - W lam) * g₀ lam).trace.re = 0 ∧
    γ₁ lam ≤ 0 ∧ 0 ≤ γ₂ lam ∧
    γ₁ lam * (matFrobInner B₂ (g₀ lam) - matFrobInner B₂ (V lam)) = 0 ∧
    γ₂ lam * (matFrobInner B₂ (U lam) - matFrobInner B₂ (g₀ lam)) = 0
/-- Unfolding of `IsKktDVgU_4`. -/
lemma isKktDVgU_4_iff (V U : ℝ → Matrix (Fin T) (Fin T) ℂ) (B₂ : Matrix (Fin T) (Fin T) ℂ)
    (W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (c_g : ℝ) (γ₁ γ₂ : ℝ → ℝ) :
    IsKktDVgU_4 V U B₂ W g₀ c_g γ₁ γ₂ ↔ ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (((c_g + γ₁ lam + γ₂ lam : ℝ) : ℂ) • B₂ᵀ - W lam).PosSemidef ∧
      ((((c_g + γ₁ lam + γ₂ lam : ℝ) : ℂ) • B₂ᵀ - W lam) * g₀ lam).trace.re = 0 ∧
      γ₁ lam ≤ 0 ∧ 0 ≤ γ₂ lam ∧
      γ₁ lam * (matFrobInner B₂ (g₀ lam) - matFrobInner B₂ (V lam)) = 0 ∧
      γ₂ lam * (matFrobInner B₂ (U lam) - matFrobInner B₂ (g₀ lam)) = 0 := by rfl

/-- Exchange of real trace and entrywise weighted interval integral on $[-\pi, \pi]$. -/
theorem scaled_moment_trace_eq {u : ℝ → ℝ} {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf : ∀ i j : Fin T, IntervalIntegrable (fun lam ↦ (u lam : ℂ) * f lam i j)
      volume (-Real.pi) Real.pi) (M : Matrix (Fin T) (Fin T) ℂ) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, u lam * (M * f lam).trace.re =
    (M * Matrix.of fun i j ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ lam in (-Real.pi)..Real.pi, (u lam : ℂ) * f lam i j).trace.re := by
  have heq : (fun lam ↦ u lam * (M * f lam).trace.re) = fun lam ↦ ∑ i : Fin T, ∑ j : Fin T,
      (M i j * ((u lam : ℂ) * f lam j i)).re := funext fun _ ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Complex.re_ofReal_mul]; congr 1; ring
  rw [heq, intervalIntegral_finset_sum Finset.univ fun i _ ↦ intervalIntegrable_finset_sum
    Finset.univ fun j _ ↦ intervalIntegrable_re ((hf j i).const_mul (M i j)), Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦
    intervalIntegrable_re ((hf j i).const_mul (M i j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm ((hf j i).const_mul (M i j))
  change (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      Complex.reCLM (M i j * ((u lam : ℂ) * f lam j i)) = _
  rw [hcomm, Complex.reCLM_apply, intervalIntegral.integral_const_mul,
    show M i j * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ lam in (-Real.pi)..Real.pi,
      (u lam : ℂ) * f lam j i) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (M i j *
      ∫ lam in (-Real.pi)..Real.pi, (u lam : ℂ) * f lam j i) by ring, Complex.re_ofReal_mul]
private lemma integral_eq_of_scaled_eq {a b : ℝ} (h : (2 * Real.pi)⁻¹ * a = (2 * Real.pi)⁻¹ * b) :
    a = b := mul_left_cancel₀ (inv_ne_zero (by positivity)) h
private lemma traceIntegral_le_of_kktDf0_gen {d s μ : Fin r → ℕ} {M : Matrix (Fin T) (Fin T) ℂ}
    {W f₀ f : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf_psd : IsSpectralDensityOnIcc f)
    (hwi : HasWeightedMomentIntegrable d s μ f) (hwi0 : HasWeightedMomentIntegrable d s μ f₀)
    (hkkt : IsKktDf0_1 d s μ W f₀ M)
    (hmom : ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam * (M * f lam).trace.re =
      ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam * (M * f₀ lam).trace.re)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * f₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W f ≤ traceIntegral W f₀ :=
  traceIntegral_le_of_kkt (D := fun lam ↦ (gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam : ℂ) • M)
    (M := M) (u := gmSpectralWeight d s (fun k ↦ (μ k : ℤ))) hf_psd.1 hkkt.1 hkkt.2
    (Eventually.of_forall fun _ ↦ by simp) hmom hiW hiW0
    (intervalIntegrable_weighted_trace_mul hwi M) (intervalIntegrable_weighted_trace_mul hwi0 M)
/-- KKT sufficiency for `ClassDf0_1`: maximizes `traceIntegral W` on $\mathcal{D}_{f0}^1$. -/
theorem traceIntegral_le_of_kktDf0_1 {d s μ : Fin r → ℕ} {P M_f : Matrix (Fin T) (Fin T) ℂ}
    {W f₀ f : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf₀ : f₀ ∈ ClassDf0_1 d s μ P)
    (hf : f ∈ ClassDf0_1 d s μ P) (hkkt : IsKktDf0_1 d s μ W f₀ M_f)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * f₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W f ≤ traceIntegral W f₀ :=
  traceIntegral_le_of_kktDf0_gen hf.1 hf.2.1 hf₀.2.1 hkkt (integral_eq_of_scaled_eq <| by
    rw [scaled_moment_trace_eq hf.2.1 M_f, scaled_moment_trace_eq hf₀.2.1 M_f]
    change (M_f * weightedMatrixMoment d s μ f).trace.re =
      (M_f * weightedMatrixMoment d s μ f₀).trace.re; rw [hf.2.2, hf₀.2.2]) hiW hiW0
/-- KKT sufficiency for `ClassDf0_2`: maximizes `traceIntegral W` on $\mathcal{D}_{f0}^2$. -/
theorem traceIntegral_le_of_kktDf0_2 {d s μ : Fin r → ℕ} {p c_f : ℝ}
    {W f₀ f : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf₀ : f₀ ∈ ClassDf0_2 d s μ p)
    (hf : f ∈ ClassDf0_2 d s μ p) (hkkt : IsKktDf0_2 d s μ W f₀ c_f)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * f₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W f ≤ traceIntegral W f₀ :=
  traceIntegral_le_of_kktDf0_gen hf.1 hf.2.1 hf₀.2.1 hkkt (by
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, mul_left_comm _ c_f, intervalIntegral.integral_const_mul]
    rw [integral_eq_of_scaled_eq (hf.2.2.trans hf₀.2.2.symm)]) hiW hiW0
/-- KKT sufficiency for `ClassDf0_3`: maximizes `traceIntegral W` on $\mathcal{D}_{f0}^3$. -/
theorem traceIntegral_le_of_kktDf0_3 {d s μ : Fin r → ℕ} {p c_f : Fin T → ℝ}
    {W f₀ f : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf₀ : f₀ ∈ ClassDf0_3 d s μ p)
    (hf : f ∈ ClassDf0_3 d s μ p) (hkkt : IsKktDf0_3 d s μ W f₀ c_f)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * f₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W f ≤ traceIntegral W f₀ :=
  traceIntegral_le_of_kktDf0_gen hf.1 hf.2.1 hf₀.2.1 hkkt (by
    have hM : ∀ g : ℝ → Matrix (Fin T) (Fin T) ℂ, (fun lam ↦ gmSpectralWeight d s
        (fun k ↦ (μ k : ℤ)) lam * ((Matrix.diagonal fun k ↦ (c_f k : ℂ)) * g lam).trace.re) =
        fun lam ↦ ∑ k : Fin T, c_f k * (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
          (g lam k k).re) := fun _ ↦ funext fun _ ↦ by
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum,
        Complex.re_ofReal_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hid : ∀ {g : ℝ → Matrix (Fin T) (Fin T) ℂ}, HasWeightedMomentIntegrable d s μ g → ∀ k,
        IntervalIntegrable (fun lam ↦ c_f k * (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
          (g lam k k).re)) volume (-Real.pi) Real.pi := fun hg k ↦
      ((intervalIntegrable_re (hg k k)).congr fun _ _ ↦ by rw [Complex.re_ofReal_mul]).const_mul _
    rw [hM f, hM f₀, intervalIntegral_finset_sum Finset.univ fun k _ ↦ hid hf.2.1 k,
      intervalIntegral_finset_sum Finset.univ fun k _ ↦ hid hf₀.2.1 k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_eq_of_scaled_eq ((hf.2.2 k).trans (hf₀.2.2 k).symm)]) hiW hiW0
/-- KKT sufficiency for `ClassDf0_4`: maximizes `traceIntegral W` on $\mathcal{D}_{f0}^4$. -/
theorem traceIntegral_le_of_kktDf0_4 {d s μ : Fin r → ℕ} {B₁ : Matrix (Fin T) (Fin T) ℂ}
    {p c_f : ℝ} {W f₀ f : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf₀ : f₀ ∈ ClassDf0_4 d s μ B₁ p)
    (hf : f ∈ ClassDf0_4 d s μ B₁ p) (hkkt : IsKktDf0_4 d s μ B₁ W f₀ c_f)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * f₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W f ≤ traceIntegral W f₀ :=
  traceIntegral_le_of_kktDf0_gen hf.1 hf.2.1 hf₀.2.1 hkkt (by
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      ← matFrobInner_def, mul_left_comm _ c_f, intervalIntegral.integral_const_mul]
    rw [integral_eq_of_scaled_eq (hf.2.2.trans hf₀.2.2.symm)]) hiW hiW0
private lemma traceIntegral_le_of_kktDVgU_gen {D W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {M : Matrix (Fin T) (Fin T) ℂ} (hg_psd : IsSpectralDensityOnIcc g)
    (hi : HasMomentIntegrable g) (hi0 : HasMomentIntegrable g₀)
    (hdual : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (D lam - W lam).PosSemidef)
    (hslack : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ((D lam - W lam) * g₀ lam).trace.re = 0)
    (hstrip : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ((D lam - M) * g lam).trace.re ≤ ((D lam - M) * g₀ lam).trace.re)
    (hmom : ∫ lam in (-Real.pi)..Real.pi, (M * g lam).trace.re =
      ∫ lam in (-Real.pi)..Real.pi, (M * g₀ lam).trace.re)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W g ≤ traceIntegral W g₀ :=
  traceIntegral_le_of_kkt (u := fun _ ↦ 1) hg_psd.1 hdual hslack
    (hstrip.mono fun _ h ↦ by simpa using h) (by simpa using hmom) hiW hiW0
    ((intervalIntegrable_trace_mul hi M).congr fun _ _ ↦ by simp)
    ((intervalIntegrable_trace_mul hi0 M).congr fun _ _ ↦ by simp)
/-- KKT sufficiency for `ClassDVgU_1`: maximizes `traceIntegral W` on $\mathcal{D}_{Vg}^{U1}$. -/
theorem traceIntegral_le_of_kktDVgU_1 {V U W g₀ g Γ₁ Γ₂ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {Q M_g : Matrix (Fin T) (Fin T) ℂ} (hg₀ : g₀ ∈ ClassDVgU_1 V U Q)
    (hg : g ∈ ClassDVgU_1 V U Q) (hkkt : IsKktDVgU_1 V U W g₀ M_g Γ₁ Γ₂)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W g ≤ traceIntegral W g₀ :=
  traceIntegral_le_of_kktDVgU_gen hg.1 hg.2.1 hg₀.2.1 (hkkt.mono fun _ h ↦ h.1)
    (hkkt.mono fun _ h ↦ h.2.1) (by
      filter_upwards [hkkt, hg.2.2.1] with lam ⟨_, _, h1, h2, hs1, hs2⟩ ⟨hv, hu⟩
      have ha := trace_mul_re_nonneg_of_posSemidef h1 hv
      have hb := trace_mul_re_nonneg_of_posSemidef h2 hu
      rw [show M_g + Γ₁ lam + Γ₂ lam - M_g = Γ₁ lam + Γ₂ lam by abel]
      simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.trace_neg, Matrix.trace_sub,
        Matrix.trace_add, Complex.neg_re, Complex.sub_re, Complex.add_re] at ha hb hs1 hs2 ⊢
      linarith)
    (integral_eq_of_scaled_eq <| by
      have h1 := scaled_moment_trace_eq (u := fun _ ↦ 1) (fun i j ↦ by simpa using hg.2.1 i j) M_g
      have h0 := scaled_moment_trace_eq (u := fun _ ↦ 1) (fun i j ↦ by simpa using hg₀.2.1 i j) M_g
      simp only [one_mul, Complex.ofReal_one] at h1 h0
      rw [h1, h0]; change (M_g * matrixMoment g).trace.re = (M_g * matrixMoment g₀).trace.re
      rw [hg.2.2.2, hg₀.2.2.2]) hiW hiW0
/-- KKT sufficiency for `ClassDVgU_2`: maximizes `traceIntegral W` on $\mathcal{D}_{Vg}^{U2}$. -/
theorem traceIntegral_le_of_kktDVgU_2 {V U W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {q c_g : ℝ} {γ₁ γ₂ : ℝ → ℝ} (hg₀ : g₀ ∈ ClassDVgU_2 V U q) (hg : g ∈ ClassDVgU_2 V U q)
    (hkkt : IsKktDVgU_2 V U W g₀ c_g γ₁ γ₂)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W g ≤ traceIntegral W g₀ :=
  traceIntegral_le_of_kktDVgU_gen (M := (c_g : ℂ) • 1) hg.1 hg.2.1 hg₀.2.1
    (hkkt.mono fun _ h ↦ h.1) (hkkt.mono fun _ h ↦ h.2.1) (by
      filter_upwards [hkkt, hg.2.2.1] with lam ⟨_, _, h1, h2, hs1, hs2⟩ ⟨hv, hu⟩
      rw [show ((c_g + γ₁ lam + γ₂ lam : ℝ) : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ) -
          (c_g : ℂ) • 1 = ((γ₁ lam + γ₂ lam : ℝ) : ℂ) • 1 by
        rw [← sub_smul]; congr 1; push_cast; ring]
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul]; nlinarith)
    (by
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, intervalIntegral.integral_const_mul]
      rw [integral_eq_of_scaled_eq (hg.2.2.2.trans hg₀.2.2.2.symm)]) hiW hiW0
/-- KKT sufficiency for `ClassDVgU_3`: maximizes `traceIntegral W` on $\mathcal{D}_{Vg}^{U3}$. -/
theorem traceIntegral_le_of_kktDVgU_3 {V U W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {q c_g : Fin T → ℝ} {γ₁ γ₂ : ℝ → Fin T → ℝ} (hg₀ : g₀ ∈ ClassDVgU_3 V U q)
    (hg : g ∈ ClassDVgU_3 V U q) (hkkt : IsKktDVgU_3 V U W g₀ c_g γ₁ γ₂)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W g ≤ traceIntegral W g₀ :=
  traceIntegral_le_of_kktDVgU_gen (M := Matrix.diagonal fun k ↦ (c_g k : ℂ)) hg.1 hg.2.1 hg₀.2.1
    (hkkt.mono fun _ h ↦ h.1) (hkkt.mono fun _ h ↦ h.2.1) (by
      filter_upwards [hkkt, hg.2.2.1] with lam ⟨_, _, hgs⟩ hvu
      rw [show Matrix.diagonal (fun k ↦ ((c_g k + γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) -
          Matrix.diagonal (fun k ↦ (c_g k : ℂ)) =
          Matrix.diagonal fun k ↦ ((γ₁ lam k + γ₂ lam k : ℝ) : ℂ) by
        ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
        split_ifs <;> [push_cast; simp]; ring]
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum,
        Complex.re_ofReal_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      obtain ⟨h1, h2, hs1, hs2⟩ := hgs k; obtain ⟨hv, hu⟩ := hvu k; nlinarith)
    (by
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum,
        Complex.re_ofReal_mul]
      rw [intervalIntegral_finset_sum Finset.univ fun k _ ↦
            (intervalIntegrable_re (hg.2.1 k k)).const_mul _,
        intervalIntegral_finset_sum Finset.univ fun k _ ↦
            (intervalIntegrable_re (hg₀.2.1 k k)).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_eq_of_scaled_eq ((hg.2.2.2 k).trans (hg₀.2.2.2 k).symm)]) hiW hiW0
/-- KKT sufficiency for `ClassDVgU_4`: maximizes `traceIntegral W` on $\mathcal{D}_{Vg}^{U4}$. -/
theorem traceIntegral_le_of_kktDVgU_4 {V U W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {B₂ : Matrix (Fin T) (Fin T) ℂ} {q c_g : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hg₀ : g₀ ∈ ClassDVgU_4 V U B₂ q) (hg : g ∈ ClassDVgU_4 V U B₂ q)
    (hkkt : IsKktDVgU_4 V U B₂ W g₀ c_g γ₁ γ₂)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W g ≤ traceIntegral W g₀ :=
  traceIntegral_le_of_kktDVgU_gen (M := (c_g : ℂ) • B₂ᵀ) hg.1 hg.2.1 hg₀.2.1
    (hkkt.mono fun _ h ↦ h.1) (hkkt.mono fun _ h ↦ h.2.1) (by
      filter_upwards [hkkt, hg.2.2.1] with lam ⟨_, _, h1, h2, hs1, hs2⟩ ⟨hv, hu⟩
      rw [show ((c_g + γ₁ lam + γ₂ lam : ℝ) : ℂ) • B₂ᵀ - (c_g : ℂ) • B₂ᵀ =
          ((γ₁ lam + γ₂ lam : ℝ) : ℂ) • B₂ᵀ by rw [← sub_smul]; congr 1; push_cast; ring]
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      change (γ₁ lam + γ₂ lam) * matFrobInner B₂ (g lam) ≤
        (γ₁ lam + γ₂ lam) * matFrobInner B₂ (g₀ lam); nlinarith)
    (by
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        ← matFrobInner_def, intervalIntegral.integral_const_mul]
      rw [integral_eq_of_scaled_eq (hg.2.2.2.trans hg₀.2.2.2.symm)]) hiW hiW0
/-- Matrix equality $D(\lambda) = W(\lambda)$ a.e. implies PSD-cone KKT conditions. -/
theorem kkt_of_ae_eq {D W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), D lam = W lam) :
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (D lam - W lam).PosSemidef) ∧
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ((D lam - W lam) * f₀ lam).trace.re = 0) :=
  ⟨heq.mono fun _ h ↦ by rw [h, sub_self]; exact Matrix.PosSemidef.zero,
    heq.mono fun _ h ↦ by rw [h, sub_self, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]⟩
/-- When $f_0 \succ 0$, PSD-cone dual feasibility and slackness force $D = W$. -/
theorem eq_of_posSemidef_sub_and_trace_mul_zero {D W f₀ : Matrix (Fin T) (Fin T) ℂ}
    (hpd : f₀.PosDef) (hsub : (D - W).PosSemidef) (hzero : ((D - W) * f₀).trace.re = 0) :
    D = W := by
  let S := CFC.sqrt f₀
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg f₀)
  have hS_sq : S * S = f₀ :=
    CFC.sqrt_mul_sqrt_self f₀ (Matrix.nonneg_iff_posSemidef.mpr hpd.posSemidef)
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr fun h0 ↦
    (isUnit_iff_ne_zero.mp (by simpa using hpd.isUnit.map Matrix.detMonoidHom))
      (by rw [← hS_sq, Matrix.det_mul, h0, zero_mul])
  let K := Sᴴ * (D - W) * S
  have hK_psd : K.PosSemidef := hsub.conjTranspose_mul_mul_same S
  have hK_tr : K.trace.re = 0 := by
    dsimp only [K]; rw [hS_psd.1.eq, Matrix.trace_mul_cycle S (D - W) S, hS_sq,
      Matrix.trace_mul_comm]; exact hzero
  have hK_diag : ∀ i : Fin T, (K i i).re = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg (f := fun j : Fin T ↦ (K j j).re) fun j _ ↦
      (Complex.nonneg_iff.mp <| by
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
          hK_psd.dotProduct_mulVec_nonneg (Pi.single j (1 : ℂ))).1).mp
    (by simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hK_tr) i (Finset.mem_univ i)
  have hK_zero : K = 0 := by
    let R := CFC.sqrt K
    have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
    have hR_sq : R * R = K := CFC.sqrt_mul_sqrt_self K (Matrix.nonneg_iff_posSemidef.mpr hK_psd)
    have hR_zero : R = 0 := by
      ext i j
      have hdiag : (K i i).re = ∑ k : Fin T, ‖R i k‖ ^ 2 := by
        rw [← hR_sq, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show R k i = starRingEnd ℂ (R i k) by
          simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
            (congrFun (congrFun hR_psd.1.eq k) i).symm,
          Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hK_diag i] at hdiag
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ sq_nonneg _).mp hdiag.symm j (Finset.mem_univ j)))
    rw [← hR_sq, hR_zero, Matrix.zero_mul]
  have h1 := congrArg (fun X ↦ S⁻¹ * X * S⁻¹) hK_zero
  simp only [K, hS_psd.1.eq, Matrix.mul_zero, Matrix.zero_mul] at h1
  rw [← Matrix.mul_assoc S⁻¹, ← Matrix.mul_assoc S⁻¹, Matrix.nonsing_inv_mul S hS_unit,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS_unit, Matrix.mul_one] at h1
  exact sub_eq_zero.mp h1
/-- Sandwich inversion identity: $A = (w p_0) M (w p_0)$ implies $p_0^{-1} A p_0^{-1} = w^2 M$. -/
theorem inv_sandwich_eq {p₀ M A : Matrix (Fin T) (Fin T) ℂ} {w : ℝ} (hpU : IsUnit p₀.det)
    (heq : A = ((w : ℂ) • p₀) * M * ((w : ℂ) • p₀)) :
    p₀⁻¹ * A * p₀⁻¹ = ((w : ℂ) * (w : ℂ)) • M := by
  rw [heq]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Matrix.mul_assoc p₀⁻¹, ← Matrix.mul_assoc p₀⁻¹, Matrix.nonsing_inv_mul p₀ hpU,
    Matrix.one_mul, Matrix.mul_assoc M, Matrix.mul_nonsing_inv p₀ hpU, Matrix.mul_one]
private lemma gmSpectralWeight_ne_zero_C {d s μ : Fin r → ℕ} {lam : ℝ}
    (hchi : gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0) (hbeta : gmBeta d s lam ≠ 0) :
    (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
  rw [gmSpectralWeight_def]
  exact (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hchi))
    (sq_pos_of_pos (norm_pos_iff.mpr hbeta))).ne'
/-- Bridge for `(eq_4_1f)`--`(eq_4_4f)`: $\overline{c_f} c_f^\top = (w p_0) M_f (w p_0)$ implies
$w M_f = W_f$. -/
theorem weightMatF_eq_of_paper_eq {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ} {C₀ : ℝ → Fin T → ℂ} {M_f : Matrix (Fin T) (Fin T) ℂ}
    {lam : ℝ} (hpU : IsUnit (combinedSpectralDensity d s f₀ g₀ lam).det)
    (hchi : gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0) (hbeta : gmBeta d s lam ≠ 0)
    (heq : let c := vecCf0 d s μ a g₀ C₀ lam
      let wp₀ := (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) •
        combinedSpectralDensity d s f₀ g₀ lam
      Matrix.vecMulVec (star c) c = wp₀ * M_f * wp₀) :
    (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) • M_f =
      weightMatF d s μ a f₀ g₀ C₀ lam := by
  have hwC := gmSpectralWeight_ne_zero_C hchi hbeta
  rw [weightMatF_def]; dsimp only; rw [inv_sandwich_eq hpU heq, smul_smul]; congr 1
  rw [show ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) =
      (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ)⁻¹ by
    rw [← Complex.ofReal_inv]; congr 1; simp [gmSpectralWeight_def]]; field_simp [hwC]
/-- Bridge for `(eq_4_1g)`--`(eq_4_4g)`: $\overline{c_g} c_g^\top = (w p_0) D_g (w p_0)$ implies
$D_g = W_g$. -/
theorem weightMatG_eq_of_paper_eq {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ} {C₀ : ℝ → Fin T → ℂ} {D_g : Matrix (Fin T) (Fin T) ℂ}
    {lam : ℝ} (hpU : IsUnit (combinedSpectralDensity d s f₀ g₀ lam).det)
    (hchi : gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0) (hbeta : gmBeta d s lam ≠ 0)
    (heq : let c := vecCg0 d s μ a f₀ C₀ lam
      let wp₀ := (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) •
        combinedSpectralDensity d s f₀ g₀ lam
      Matrix.vecMulVec (star c) c = wp₀ * D_g * wp₀) :
    D_g = weightMatG d s μ a f₀ g₀ C₀ lam := by
  have hwC := gmSpectralWeight_ne_zero_C hchi hbeta
  rw [weightMatG_def]; dsimp only; rw [inv_sandwich_eq hpU heq, smul_smul]
  rw [show (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) ^ 2 : ℝ) : ℂ) *
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) *
        (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ)) = 1 by
    rw [show (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) ^ 2 : ℝ) : ℂ)
        = ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ)⁻¹) ^ 2 by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow]; congr 1; simp [gmSpectralWeight_def]]
    field_simp [hwC], one_smul]
private lemma factorized_sandwich_eq {q : ℕ} {Ψ : Matrix (Fin q) (Fin T) ℂ}
    {Θ : Matrix (Fin T) (Fin q) ℂ} {M : Matrix (Fin T) (Fin T) ℂ} {v : Fin q → ℂ}
    (hright : Θ * Ψ = 1) (heq : Matrix.vecMulVec v (star v) = Θᵀ * Mᵀ * Θ.map star) :
    Ψᴴ * Matrix.vecMulVec (star v) v * Ψ = M := by
  have htr : Matrix.vecMulVec (star v) v = Θᴴ * M * Θ := by
    have h1 := congrArg Matrix.transpose heq
    rw [show (Matrix.vecMulVec v (star v))ᵀ = Matrix.vecMulVec (star v) v by
          ext i j; simp [Matrix.vecMulVec_apply, mul_comm],
        show (Θᵀ * Mᵀ * Θ.map star)ᵀ = Θᴴ * M * Θ by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.transpose_transpose, Matrix.mul_assoc]; rfl] at h1; exact h1
  rw [htr, ← Matrix.mul_assoc Ψᴴ, ← Matrix.mul_assoc Ψᴴ, ← Matrix.conjTranspose_mul,
    hright, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc M, hright, Matrix.mul_one]
/-- Bridge for `(eq_4_1f_fact)`--`(eq_4_4f_fact)`:
$r_f^0 (r_f^0)^* = \Theta^\top M_f^\top \overline{\Theta}$ implies $w M_f = W_f^{\mathrm{fact}}$. -/
theorem weightMatFFact_eq_of_paper_eq {q q' : ℕ} {d s μ : Fin r → ℕ}
    {ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ}
    {φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ} {a : ℕ → Fin T → ℂ} {M_f : Matrix (Fin T) (Fin T) ℂ}
    {lam : ℝ} (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
    (heq : let v := vecRf0 d s μ ψ₀ θ₀ φ₀ a lam; let Θ := causalMatrixSeries θ₀ lam
      Matrix.vecMulVec v (star v) = Θᵀ * M_fᵀ * Θ.map star) :
    (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) • M_f =
      weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam := by
  rw [weightMatFFact_def]; dsimp only
  rw [factorized_sandwich_eq ((isTwoSidedInverseFactor_iff.mp htwo).2 lam) heq]
/-- Bridge for `(eq_4_1g_fact)`--`(eq_4_4g_fact)`:
$r_g^0 (r_g^0)^* = \Theta^\top D_g^\top \overline{\Theta}$ implies $D_g = W_g^{\mathrm{fact}}$. -/
theorem weightMatGFact_eq_of_paper_eq {q q' : ℕ} {d s μ : Fin r → ℕ}
    {ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ}
    {φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ} {a : ℕ → Fin T → ℂ} {D_g : Matrix (Fin T) (Fin T) ℂ}
    {lam : ℝ} (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
    (heq : let v := vecRg0 d s μ ψ₀ θ₀ φ₀ a lam; let Θ := causalMatrixSeries θ₀ lam
      Matrix.vecMulVec v (star v) = Θᵀ * D_gᵀ * Θ.map star) :
    D_g = weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam := by
  rw [weightMatGFact_def]; dsimp only
  rw [factorized_sandwich_eq ((isTwoSidedInverseFactor_iff.mp htwo).2 lam) heq]
/-- At $T = 1$, `Matrix.vecMulVec (star c) c = Matrix.vecMulVec c (star c)`. -/
theorem vecMulVec_star_eq_one (c : Fin 1 → ℂ) :
    Matrix.vecMulVec (star c) c = Matrix.vecMulVec c (star c) := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.vecMulVec_apply, mul_comm]
/-- Scalar ($T = 1$) bridge: paper equations $c_f c_f^* = (w p_0) M_f (w p_0)$ a.e. imply
`IsKktDf0_1`. -/
theorem isKktDf0_1_of_paper_eq_one {d s μ : Fin r → ℕ} {a : ℕ → Fin 1 → ℂ}
    {f₀ g₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {C₀ : ℝ → Fin 1 → ℂ} {M_f : Matrix (Fin 1) (Fin 1) ℂ}
    (hpU : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      IsUnit (combinedSpectralDensity d s f₀ g₀ lam).det)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      let c := vecCf0 d s μ a g₀ C₀ lam
      let wp₀ := (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) •
        combinedSpectralDensity d s f₀ g₀ lam
      Matrix.vecMulVec c (star c) = wp₀ * M_f * wp₀) :
    IsKktDf0_1 d s μ (weightMatF d s μ a f₀ g₀ C₀) f₀ M_f :=
  kkt_of_ae_eq <| (hpU.and (hw.and heq)).mono fun lam ⟨hu, ⟨hc, hb⟩, he⟩ ↦
    weightMatF_eq_of_paper_eq hu hc hb (by simpa [vecMulVec_star_eq_one] using he)
end PSDKktEngine

/-! ### Section 3: Theorems 4.1, 4.2, and 4.3 (Classes $\mathcal{D}_{f0}^k \times
\mathcal{D}_{Vg}^{Uk}$) -/

section Theorems41To43
variable {r T q q' : ℕ}

/-- Anti-causal coefficient series $\vec{C}^0(\lambda)$ associated with `classicalSpectralChar`. -/
noncomputable def classicalC0 (d s μ : Fin r → ℕ) (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (a : ℕ → Fin T → ℂ) : ℝ → Fin T → ℂ :=
  antiCausalVecSeries fun k ↦
    blockMulVec (blockMatMul (blockConj (lowerBlockToeplitz θ₀))
      (blockTranspose (lowerBlockToeplitz θ₀))) (gmCoeffTransform d s μ a) k -
    blockMulVec (blockMatMul (blockMatMul (blockConj (lowerBlockToeplitz θ₀))
      (blockTranspose (lowerBlockToeplitz θ₀))) (fourierT d s (fun j ↦ (μ j : ℤ)) f₀ g₀))
      (gmFilteredCoeff d s μ a) k
/-- Definitional unfolding of `classicalC0`. -/
lemma classicalC0_def (d s μ : Fin r → ℕ) (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (a : ℕ → Fin T → ℂ) :
    classicalC0 d s μ f₀ g₀ θ₀ a = antiCausalVecSeries fun k ↦
      blockMulVec (blockMatMul (blockConj (lowerBlockToeplitz θ₀))
        (blockTranspose (lowerBlockToeplitz θ₀))) (gmCoeffTransform d s μ a) k -
      blockMulVec (blockMatMul (blockMatMul (blockConj (lowerBlockToeplitz θ₀))
        (blockTranspose (lowerBlockToeplitz θ₀))) (fourierT d s (fun j ↦ (μ j : ℤ)) f₀ g₀))
        (gmFilteredCoeff d s μ a) k := by rfl

/-- Unified core for **Theorem 4.1 (`thm_minimax_D0_DVU`, L2511--2516)**: trace-integral
maximization of `weightMatF`/`weightMatG` implies $0 \in \partial\Delta_{\mathcal{D}}(f^0, g^0)$,
`IsSaddlePoint`, `IsLeastFavorable`, and `IsMinimaxRobust`. -/
theorem thm_minimax_D0_DVU_core {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ} {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg) (ha : IsAdmissibleForecastCoeff a)
    (hf₀H : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f₀ lam).IsHermitian)
    (hg₀H : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g₀ lam).IsHermitian)
    (hp₀U : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      IsUnit (combinedSpectralDensity d s f₀ g₀ lam).det)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hOpt_opt : ∀ f ∈ Df, ∀ g ∈ Dg, IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ Df Dg)
    (hadm : classicalSpectralChar d s μ f₀ g₀ θ₀ a ∈ AdmissibleSpectralChars d s μ Df Dg)
    (hopt0 : IsOptimalSpectralChar d s μ a f₀ g₀ (classicalSpectralChar d s μ f₀ g₀ θ₀ a))
    (hiF : ∀ f ∈ Df, IntervalIntegrable (fun lam ↦
      (weightMatF d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ Dg, IntervalIntegrable (fun lam ↦
      (weightMatG d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, traceIntegral (weightMatF d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a)) f ≤
      traceIntegral (weightMatF d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a)) f₀)
    (hmaxG : ∀ g ∈ Dg, traceIntegral (weightMatG d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a)) g ≤
      traceIntegral (weightMatG d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a)) g₀) :
    let h₀ := classicalSpectralChar d s μ f₀ g₀ θ₀ a
    (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing T)
      (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -minimaxMSE d s μ a h₀ fg.1 fg.2)) (f₀, g₀) ∧
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a Df Dg h₀ := by
  intro h₀
  obtain ⟨q, hq_eq, hsub_q⟩ :=
    exists_dual_zero_mem_subdifferential_of_trace_max hf₀ hg₀ hiF hiG hmaxF hmaxG
  have hsub : (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing T)
      (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -minimaxMSE d s μ a h₀ fg.1 fg.2)) (f₀, g₀) := by
    refine zero_mem_subdifferential_congr_on (densityDualPairing T) (fun fg hfg ↦ ?_) hsub_q
    rw [hq_eq fg.1 hfg.1 fg.2 hfg.2,
      minimaxMSE_classical_eq_linearized d s μ θ₀ fg.1 fg.2 ha hf₀H hg₀H hp₀U hw,
      linearizedMSE_eq_trace_integral, traceIntegral_def, traceIntegral_def, ← mul_add,
      ← intervalIntegral.integral_add (hiF fg.1 hfg.1) (hiG fg.2 hfg.2)]; rfl
  have hsad := isSaddlePoint_of_zero_mem_subdifferential (densityDualPairing T) hadm hopt0 hsub
  obtain ⟨hlf, hmr, _⟩ :=
    isSaddlePoint_implies_leastFavorable_and_minimaxRobust hsad hOpt_opt hOpt_mem
  exact ⟨hsub, hsad, hlf, hmr⟩

/-- Unified core for **Theorem 4.2 (`thm_minimax_D0_DVU_fact`, L2635--2642)**: trace-integral
maximization of `weightMatFFact`/`weightMatGFact` yields $0 \in \partial\Delta_{\mathcal{D}}$,
`IsSaddlePoint`, `IsLeastFavorable`, and `IsMinimaxRobust`. -/
theorem thm_minimax_D0_DVU_fact_core {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ}
    {φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ} {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg) (hθ : IsSummableMatrixSeq θ₀)
    (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
    (hb : ∀ p : Fin T, Summable fun j ↦ ‖gmCoeffTransform d s μ a j p‖)
    (hβ : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), gmBeta d s lam ≠ 0)
    (hOpt_opt : ∀ f ∈ Df, ∀ g ∈ Dg, IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ Df Dg)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈ AdmissibleSpectralChars d s μ Df Dg)
    (hopt0 : IsOptimalSpectralChar d s μ a f₀ g₀ (factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a))
    (hiF : ∀ f ∈ Df, IntervalIntegrable
      (fun lam ↦ (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ Dg, IntervalIntegrable
      (fun lam ↦ (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, traceIntegral (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f ≤
      traceIntegral (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀)
    (hmaxG : ∀ g ∈ Dg, traceIntegral (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g ≤
      traceIntegral (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing T)
      (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -minimaxMSE d s μ a h₀ fg.1 fg.2)) (f₀, g₀) ∧
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a Df Dg h₀ := by
  intro h₀
  obtain ⟨q, hq_eq, hsub_q⟩ :=
    exists_dual_zero_mem_subdifferential_of_trace_max hf₀ hg₀ hiF hiG hmaxF hmaxG
  have hsub : (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing T)
      (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -minimaxMSE d s μ a h₀ fg.1 fg.2)) (f₀, g₀) := by
    refine zero_mem_subdifferential_congr_on (densityDualPairing T) (fun fg hfg ↦ ?_) hsub_q
    rw [hq_eq fg.1 hfg.1 fg.2 hfg.2,
      minimaxMSE_factorized_eq_linearizedFact d s μ ψ₀ θ₀ φ₀ fg.1 fg.2 hθ htwo hb hβ,
      linearizedMSEFact_eq_trace_integral, traceIntegral_def, traceIntegral_def, ← mul_add,
      ← intervalIntegral.integral_add (hiF fg.1 hfg.1) (hiG fg.2 hfg.2)]
  have hsad := isSaddlePoint_of_zero_mem_subdifferential (densityDualPairing T) hadm hopt0 hsub
  obtain ⟨hlf, hmr, _⟩ :=
    isSaddlePoint_implies_leastFavorable_and_minimaxRobust hsad hOpt_opt hOpt_mem
  exact ⟨hsub, hsad, hlf, hmr⟩

/-- **Theorem 4.3 core (`thm_minimax_D0_knownG_fact`, L2644--2651)**: known noise density $g$
(`Dg = {g}`) under factorized KKT maximization on $\mathcal{D}_f$. -/
theorem thm_minimax_D0_knownG_fact_core {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {Df : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)} {g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ}
    {φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ} {f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df) (hθ : IsSummableMatrixSeq θ₀) (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
    (hb : ∀ p : Fin T, Summable fun j ↦ ‖gmCoeffTransform d s μ a j p‖)
    (hβ : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), gmBeta d s lam ≠ 0)
    (hOpt_opt : ∀ f ∈ Df, IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g ∈ AdmissibleSpectralChars d s μ Df {g})
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈ AdmissibleSpectralChars d s μ Df {g})
    (hopt0 : IsOptimalSpectralChar d s μ a f₀ g (factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a))
    (hiF : ∀ f ∈ Df, IntervalIntegrable
      (fun lam ↦ (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : IntervalIntegrable
      (fun lam ↦ (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, traceIntegral (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f ≤
      traceIntegral (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing T)
      (constrainedObj (Df ×ˢ {g}) (fun fg ↦ -minimaxMSE d s μ a h₀ fg.1 fg.2)) (f₀, g) ∧
    IsSaddlePoint d s μ a Df {g} h₀ f₀ g ∧
    IsLeastFavorable d s μ a Df {g} hOpt f₀ g ∧
    IsMinimaxRobust d s μ a Df {g} h₀ :=
  thm_minimax_D0_DVU_fact_core hf₀ (Set.mem_singleton g) hθ htwo hb hβ
    (fun f hf g' hg' ↦ by subst hg'; exact hOpt_opt f hf) hOpt_mem hadm hopt0 hiF
    (fun g' hg' ↦ by subst hg'; exact hiG) hmaxF (fun g' hg' ↦ by subst hg'; exact le_rfl)

section Theorem41
variable {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {V U f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
variable {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
variable {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ} (ha : IsAdmissibleForecastCoeff a)
variable (hp₀U : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
  IsUnit (combinedSpectralDensity d s f₀ g₀ lam).det)
variable (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
  gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
variable (hopt0 : IsOptimalSpectralChar d s μ a f₀ g₀ (classicalSpectralChar d s μ f₀ g₀ θ₀ a))
include ha hp₀U hw hopt0
/-- **Theorem 4.1 ($k = 1$)**: saddle point in $\mathcal{D}_{f0}^1 \times \mathcal{D}_{Vg}^{U1}$. -/
theorem thm_minimax_D0_DVU_1 {P Q M_f M_g : Matrix (Fin T) (Fin T) ℂ}
    {Γ₁ Γ₂ : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf₀ : f₀ ∈ ClassDf0_1 d s μ P)
    (hg₀ : g₀ ∈ ClassDVgU_1 V U Q)
    (hOpt_opt : ∀ f ∈ ClassDf0_1 d s μ P, ∀ g ∈ ClassDVgU_1 V U Q,
      IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ (ClassDf0_1 d s μ P) (ClassDVgU_1 V U Q))
    (hadm : classicalSpectralChar d s μ f₀ g₀ θ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_1 d s μ P) (ClassDVgU_1 V U Q))
    (hiF : ∀ f ∈ ClassDf0_1 d s μ P, IntervalIntegrable (fun lam ↦ (weightMatF d s μ a f₀ g₀
      (classicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDVgU_1 V U Q, IntervalIntegrable (fun lam ↦ (weightMatG d s μ a f₀ g₀
      (classicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_1 d s μ (weightMatF d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a)) f₀ M_f)
    (hkktG : IsKktDVgU_1 V U (weightMatG d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a))
      g₀ M_g Γ₁ Γ₂) :
    let h₀ := classicalSpectralChar d s μ f₀ g₀ θ₀ a
    IsSaddlePoint d s μ a (ClassDf0_1 d s μ P) (ClassDVgU_1 V U Q) h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_1 d s μ P) (ClassDVgU_1 V U Q) hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_1 d s μ P) (ClassDVgU_1 V U Q) h₀ :=
  (thm_minimax_D0_DVU_core hf₀ hg₀ ha (hf₀.1.1.mono fun _ h ↦ h.1) (hg₀.1.1.mono fun _ h ↦ h.1)
    hp₀U hw hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_1 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun g hg ↦ traceIntegral_le_of_kktDVgU_1 hg₀ hg hkktG (hiG g hg) (hiG g₀ hg₀))).2
/-- **Theorem 4.1 ($k = 2$)**: saddle point in $\mathcal{D}_{f0}^2 \times \mathcal{D}_{Vg}^{U2}$. -/
theorem thm_minimax_D0_DVU_2 {p q₀ c_f c_g : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDf0_2 d s μ p) (hg₀ : g₀ ∈ ClassDVgU_2 V U q₀)
    (hOpt_opt : ∀ f ∈ ClassDf0_2 d s μ p, ∀ g ∈ ClassDVgU_2 V U q₀,
      IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈
      AdmissibleSpectralChars d s μ (ClassDf0_2 d s μ p) (ClassDVgU_2 V U q₀))
    (hadm : classicalSpectralChar d s μ f₀ g₀ θ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_2 d s μ p) (ClassDVgU_2 V U q₀))
    (hiF : ∀ f ∈ ClassDf0_2 d s μ p, IntervalIntegrable (fun lam ↦ (weightMatF d s μ a f₀ g₀
      (classicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDVgU_2 V U q₀, IntervalIntegrable (fun lam ↦ (weightMatG d s μ a f₀ g₀
      (classicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_2 d s μ (weightMatF d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a)) f₀ c_f)
    (hkktG : IsKktDVgU_2 V U (weightMatG d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a))
      g₀ c_g γ₁ γ₂) :
    let h₀ := classicalSpectralChar d s μ f₀ g₀ θ₀ a
    IsSaddlePoint d s μ a (ClassDf0_2 d s μ p) (ClassDVgU_2 V U q₀) h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_2 d s μ p) (ClassDVgU_2 V U q₀) hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_2 d s μ p) (ClassDVgU_2 V U q₀) h₀ :=
  (thm_minimax_D0_DVU_core hf₀ hg₀ ha (hf₀.1.1.mono fun _ h ↦ h.1) (hg₀.1.1.mono fun _ h ↦ h.1)
    hp₀U hw hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_2 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun g hg ↦ traceIntegral_le_of_kktDVgU_2 hg₀ hg hkktG (hiG g hg) (hiG g₀ hg₀))).2
/-- **Theorem 4.1 ($k = 3$)**: saddle point in $\mathcal{D}_{f0}^3 \times \mathcal{D}_{Vg}^{U3}$. -/
theorem thm_minimax_D0_DVU_3 {p q₀ c_f c_g : Fin T → ℝ} {γ₁ γ₂ : ℝ → Fin T → ℝ}
    (hf₀ : f₀ ∈ ClassDf0_3 d s μ p) (hg₀ : g₀ ∈ ClassDVgU_3 V U q₀)
    (hOpt_opt : ∀ f ∈ ClassDf0_3 d s μ p, ∀ g ∈ ClassDVgU_3 V U q₀,
      IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈
      AdmissibleSpectralChars d s μ (ClassDf0_3 d s μ p) (ClassDVgU_3 V U q₀))
    (hadm : classicalSpectralChar d s μ f₀ g₀ θ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_3 d s μ p) (ClassDVgU_3 V U q₀))
    (hiF : ∀ f ∈ ClassDf0_3 d s μ p, IntervalIntegrable (fun lam ↦ (weightMatF d s μ a f₀ g₀
      (classicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDVgU_3 V U q₀, IntervalIntegrable (fun lam ↦ (weightMatG d s μ a f₀ g₀
      (classicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_3 d s μ (weightMatF d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a)) f₀ c_f)
    (hkktG : IsKktDVgU_3 V U (weightMatG d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a))
      g₀ c_g γ₁ γ₂) :
    let h₀ := classicalSpectralChar d s μ f₀ g₀ θ₀ a
    IsSaddlePoint d s μ a (ClassDf0_3 d s μ p) (ClassDVgU_3 V U q₀) h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_3 d s μ p) (ClassDVgU_3 V U q₀) hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_3 d s μ p) (ClassDVgU_3 V U q₀) h₀ :=
  (thm_minimax_D0_DVU_core hf₀ hg₀ ha (hf₀.1.1.mono fun _ h ↦ h.1) (hg₀.1.1.mono fun _ h ↦ h.1)
    hp₀U hw hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_3 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun g hg ↦ traceIntegral_le_of_kktDVgU_3 hg₀ hg hkktG (hiG g hg) (hiG g₀ hg₀))).2
/-- **Theorem 4.1 ($k = 4$)**: saddle point in $\mathcal{D}_{f0}^4 \times \mathcal{D}_{Vg}^{U4}$. -/
theorem thm_minimax_D0_DVU_4 {B₁ B₂ : Matrix (Fin T) (Fin T) ℂ} {p q₀ c_f c_g : ℝ}
    {γ₁ γ₂ : ℝ → ℝ} (hf₀ : f₀ ∈ ClassDf0_4 d s μ B₁ p) (hg₀ : g₀ ∈ ClassDVgU_4 V U B₂ q₀)
    (hOpt_opt : ∀ f ∈ ClassDf0_4 d s μ B₁ p, ∀ g ∈ ClassDVgU_4 V U B₂ q₀,
      IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈
      AdmissibleSpectralChars d s μ (ClassDf0_4 d s μ B₁ p) (ClassDVgU_4 V U B₂ q₀))
    (hadm : classicalSpectralChar d s μ f₀ g₀ θ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_4 d s μ B₁ p) (ClassDVgU_4 V U B₂ q₀))
    (hiF : ∀ f ∈ ClassDf0_4 d s μ B₁ p, IntervalIntegrable (fun lam ↦ (weightMatF d s μ a f₀ g₀
      (classicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDVgU_4 V U B₂ q₀, IntervalIntegrable (fun lam ↦ (weightMatG d s μ a f₀ g₀
      (classicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_4 d s μ B₁ (weightMatF d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a)) f₀ c_f)
    (hkktG : IsKktDVgU_4 V U B₂ (weightMatG d s μ a f₀ g₀ (classicalC0 d s μ f₀ g₀ θ₀ a))
      g₀ c_g γ₁ γ₂) :
    let h₀ := classicalSpectralChar d s μ f₀ g₀ θ₀ a
    IsSaddlePoint d s μ a (ClassDf0_4 d s μ B₁ p) (ClassDVgU_4 V U B₂ q₀) h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_4 d s μ B₁ p) (ClassDVgU_4 V U B₂ q₀) hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_4 d s μ B₁ p) (ClassDVgU_4 V U B₂ q₀) h₀ :=
  (thm_minimax_D0_DVU_core hf₀ hg₀ ha (hf₀.1.1.mono fun _ h ↦ h.1) (hg₀.1.1.mono fun _ h ↦ h.1)
    hp₀U hw hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_4 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun g hg ↦ traceIntegral_le_of_kktDVgU_4 hg₀ hg hkktG (hiG g hg) (hiG g₀ hg₀))).2
end Theorem41

section Theorem42And43
variable {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {V U f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
variable {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
variable {ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ}
variable {φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ} (hθ : IsSummableMatrixSeq θ₀)
variable (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
variable (hb : ∀ p : Fin T, Summable fun j ↦ ‖gmCoeffTransform d s μ a j p‖)
variable (hβ : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), gmBeta d s lam ≠ 0)
variable (hopt0 : IsOptimalSpectralChar d s μ a f₀ g₀ (factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a))
include hθ htwo hb hβ hopt0
/-- **Theorem 4.2 ($k = 1$)**: factorized saddle point on $\mathcal{D}_{f0}^1 \times
\mathcal{D}_{Vg}^{U1}$. -/
theorem thm_minimax_D0_DVU_fact_1 {P Q M_f M_g : Matrix (Fin T) (Fin T) ℂ}
    {Γ₁ Γ₂ : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf₀ : f₀ ∈ ClassDf0_1 d s μ P)
    (hg₀ : g₀ ∈ ClassDVgU_1 V U Q)
    (hOpt_opt : ∀ f ∈ ClassDf0_1 d s μ P, ∀ g ∈ ClassDVgU_1 V U Q,
      IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ (ClassDf0_1 d s μ P) (ClassDVgU_1 V U Q))
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_1 d s μ P) (ClassDVgU_1 V U Q))
    (hiF : ∀ f ∈ ClassDf0_1 d s μ P, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDVgU_1 V U Q, IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_1 d s μ (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ M_f)
    (hkktG : IsKktDVgU_1 V U (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀ M_g Γ₁ Γ₂) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a (ClassDf0_1 d s μ P) (ClassDVgU_1 V U Q) h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_1 d s μ P) (ClassDVgU_1 V U Q) hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_1 d s μ P) (ClassDVgU_1 V U Q) h₀ :=
  (thm_minimax_D0_DVU_fact_core hf₀ hg₀ hθ htwo hb hβ hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_1 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun g hg ↦ traceIntegral_le_of_kktDVgU_1 hg₀ hg hkktG (hiG g hg) (hiG g₀ hg₀))).2
/-- **Theorem 4.2 ($k = 2$)**: factorized saddle point on $\mathcal{D}_{f0}^2 \times
\mathcal{D}_{Vg}^{U2}$. -/
theorem thm_minimax_D0_DVU_fact_2 {p q₀ c_f c_g : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDf0_2 d s μ p) (hg₀ : g₀ ∈ ClassDVgU_2 V U q₀)
    (hOpt_opt : ∀ f ∈ ClassDf0_2 d s μ p, ∀ g ∈ ClassDVgU_2 V U q₀,
      IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈
      AdmissibleSpectralChars d s μ (ClassDf0_2 d s μ p) (ClassDVgU_2 V U q₀))
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_2 d s μ p) (ClassDVgU_2 V U q₀))
    (hiF : ∀ f ∈ ClassDf0_2 d s μ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDVgU_2 V U q₀, IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_2 d s μ (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ c_f)
    (hkktG : IsKktDVgU_2 V U (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀ c_g γ₁ γ₂) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a (ClassDf0_2 d s μ p) (ClassDVgU_2 V U q₀) h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_2 d s μ p) (ClassDVgU_2 V U q₀) hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_2 d s μ p) (ClassDVgU_2 V U q₀) h₀ :=
  (thm_minimax_D0_DVU_fact_core hf₀ hg₀ hθ htwo hb hβ hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_2 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun g hg ↦ traceIntegral_le_of_kktDVgU_2 hg₀ hg hkktG (hiG g hg) (hiG g₀ hg₀))).2
/-- **Theorem 4.2 ($k = 3$)**: factorized saddle point on $\mathcal{D}_{f0}^3 \times
\mathcal{D}_{Vg}^{U3}$. -/
theorem thm_minimax_D0_DVU_fact_3 {p q₀ c_f c_g : Fin T → ℝ} {γ₁ γ₂ : ℝ → Fin T → ℝ}
    (hf₀ : f₀ ∈ ClassDf0_3 d s μ p) (hg₀ : g₀ ∈ ClassDVgU_3 V U q₀)
    (hOpt_opt : ∀ f ∈ ClassDf0_3 d s μ p, ∀ g ∈ ClassDVgU_3 V U q₀,
      IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈
      AdmissibleSpectralChars d s μ (ClassDf0_3 d s μ p) (ClassDVgU_3 V U q₀))
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_3 d s μ p) (ClassDVgU_3 V U q₀))
    (hiF : ∀ f ∈ ClassDf0_3 d s μ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDVgU_3 V U q₀, IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_3 d s μ (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ c_f)
    (hkktG : IsKktDVgU_3 V U (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀ c_g γ₁ γ₂) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a (ClassDf0_3 d s μ p) (ClassDVgU_3 V U q₀) h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_3 d s μ p) (ClassDVgU_3 V U q₀) hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_3 d s μ p) (ClassDVgU_3 V U q₀) h₀ :=
  (thm_minimax_D0_DVU_fact_core hf₀ hg₀ hθ htwo hb hβ hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_3 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun g hg ↦ traceIntegral_le_of_kktDVgU_3 hg₀ hg hkktG (hiG g hg) (hiG g₀ hg₀))).2
/-- **Theorem 4.2 ($k = 4$)**: factorized saddle point on $\mathcal{D}_{f0}^4 \times
\mathcal{D}_{Vg}^{U4}$. -/
theorem thm_minimax_D0_DVU_fact_4 {B₁ B₂ : Matrix (Fin T) (Fin T) ℂ} {p q_m c_f c_g : ℝ}
    {γ₁ γ₂ : ℝ → ℝ} (hf₀ : f₀ ∈ ClassDf0_4 d s μ B₁ p) (hg₀ : g₀ ∈ ClassDVgU_4 V U B₂ q_m)
    (hOpt_opt : ∀ f ∈ ClassDf0_4 d s μ B₁ p, ∀ g ∈ ClassDVgU_4 V U B₂ q_m,
      IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt_mem : hOpt f₀ g₀ ∈
      AdmissibleSpectralChars d s μ (ClassDf0_4 d s μ B₁ p) (ClassDVgU_4 V U B₂ q_m))
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_4 d s μ B₁ p) (ClassDVgU_4 V U B₂ q_m))
    (hiF : ∀ f ∈ ClassDf0_4 d s μ B₁ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDVgU_4 V U B₂ q_m, IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_4 d s μ B₁ (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ c_f)
    (hkktG : IsKktDVgU_4 V U B₂ (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀ c_g γ₁ γ₂) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a (ClassDf0_4 d s μ B₁ p) (ClassDVgU_4 V U B₂ q_m) h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_4 d s μ B₁ p) (ClassDVgU_4 V U B₂ q_m) hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_4 d s μ B₁ p) (ClassDVgU_4 V U B₂ q_m) h₀ :=
  (thm_minimax_D0_DVU_fact_core hf₀ hg₀ hθ htwo hb hβ hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_4 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun g hg ↦ traceIntegral_le_of_kktDVgU_4 hg₀ hg hkktG (hiG g hg) (hiG g₀ hg₀))).2

section Theorem43
variable (hiG : IntervalIntegrable
  (fun lam ↦ (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi)
include hiG
/-- **Theorem 4.3 ($k = 1$)**: known noise $g_0$, least favorable $f^0 \in \mathcal{D}_{f0}^1$. -/
theorem thm_minimax_D0_knownG_fact_1 {P M_f : Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ ClassDf0_1 d s μ P)
    (hOpt_opt : ∀ f ∈ ClassDf0_1 d s μ P, IsOptimalSpectralChar d s μ a f g₀ (hOpt f g₀))
    (hOpt_mem : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ (ClassDf0_1 d s μ P) {g₀})
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_1 d s μ P) {g₀})
    (hiF : ∀ f ∈ ClassDf0_1 d s μ P, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_1 d s μ (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ M_f) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a (ClassDf0_1 d s μ P) {g₀} h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_1 d s μ P) {g₀} hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_1 d s μ P) {g₀} h₀ :=
  (thm_minimax_D0_knownG_fact_core hf₀ hθ htwo hb hβ hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_1 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))).2
/-- **Theorem 4.3 ($k = 2$)**: known noise $g_0$, least favorable $f^0 \in \mathcal{D}_{f0}^2$. -/
theorem thm_minimax_D0_knownG_fact_2 {p c_f : ℝ} (hf₀ : f₀ ∈ ClassDf0_2 d s μ p)
    (hOpt_opt : ∀ f ∈ ClassDf0_2 d s μ p, IsOptimalSpectralChar d s μ a f g₀ (hOpt f g₀))
    (hOpt_mem : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ (ClassDf0_2 d s μ p) {g₀})
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_2 d s μ p) {g₀})
    (hiF : ∀ f ∈ ClassDf0_2 d s μ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_2 d s μ (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ c_f) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a (ClassDf0_2 d s μ p) {g₀} h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_2 d s μ p) {g₀} hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_2 d s μ p) {g₀} h₀ :=
  (thm_minimax_D0_knownG_fact_core hf₀ hθ htwo hb hβ hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_2 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))).2
/-- **Theorem 4.3 ($k = 3$)**: known noise $g_0$, least favorable $f^0 \in \mathcal{D}_{f0}^3$. -/
theorem thm_minimax_D0_knownG_fact_3 {p c_f : Fin T → ℝ} (hf₀ : f₀ ∈ ClassDf0_3 d s μ p)
    (hOpt_opt : ∀ f ∈ ClassDf0_3 d s μ p, IsOptimalSpectralChar d s μ a f g₀ (hOpt f g₀))
    (hOpt_mem : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ (ClassDf0_3 d s μ p) {g₀})
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_3 d s μ p) {g₀})
    (hiF : ∀ f ∈ ClassDf0_3 d s μ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_3 d s μ (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ c_f) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a (ClassDf0_3 d s μ p) {g₀} h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_3 d s μ p) {g₀} hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_3 d s μ p) {g₀} h₀ :=
  (thm_minimax_D0_knownG_fact_core hf₀ hθ htwo hb hβ hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_3 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))).2
/-- **Theorem 4.3 ($k = 4$)**: known noise $g_0$, least favorable $f^0 \in \mathcal{D}_{f0}^4$. -/
theorem thm_minimax_D0_knownG_fact_4 {B₁ : Matrix (Fin T) (Fin T) ℂ} {p c_f : ℝ}
    (hf₀ : f₀ ∈ ClassDf0_4 d s μ B₁ p)
    (hOpt_opt : ∀ f ∈ ClassDf0_4 d s μ B₁ p, IsOptimalSpectralChar d s μ a f g₀ (hOpt f g₀))
    (hOpt_mem : hOpt f₀ g₀ ∈ AdmissibleSpectralChars d s μ (ClassDf0_4 d s μ B₁ p) {g₀})
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDf0_4 d s μ B₁ p) {g₀})
    (hiF : ∀ f ∈ ClassDf0_4 d s μ B₁ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_4 d s μ B₁ (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ c_f) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a (ClassDf0_4 d s μ B₁ p) {g₀} h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a (ClassDf0_4 d s μ B₁ p) {g₀} hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a (ClassDf0_4 d s μ B₁ p) {g₀} h₀ :=
  (thm_minimax_D0_knownG_fact_core hf₀ hθ htwo hb hβ hOpt_opt hOpt_mem hadm hopt0 hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kktDf0_4 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))).2
end Theorem43
end Theorem42And43

end Theorems41To43

end Papers.arxiv_2511_04905
