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

public import Papers.arxiv_2511_04905.CointegratedForecasting
public import Papers.arxiv_2511_04905.MinimaxClassesD0

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cointegrated Minimax Classes $\mathcal{D}_{Vp}^{Uk}$, Theorem 4.4, and Erratum 3

Formalizes Subsection 4.2 (Theorem 4.4, lines 2656--2871) of Luz and Moklyachuk
(`arXiv:2511.04905`) and the Erratum 3 rank counterexamples:
- Section 1: Cointegrated strip classes $\mathcal{D}_{Vp}^{Uk}$ ($k = 1, 2, 3, 4$) and convexity.
- Section 2: Weighted strip PSD-cone KKT engine and matrix-equality bridges to
  `(eq_4_1f_coint)`--`(eq_4_4g_coint)` for all $\alpha \neq 0$ (recovering $\alpha = 1$).
- Section 3: Theorem 4.4 (`thm_minimax_D0_DVpU_coint`, $k = 1, 2, 3, 4$) via
  `linearizedMSE_coint_reduction`, `cointLinearizedMSE_eq_trace_integral`, and
  `TauCeti.subdifferential`.
- Section 4: Compiling Erratum 3 rank counterexamples (`counterexample_eq_4_2f_rank`,
  `counterexample_eq_4_3f_rank`, `counterexample_eq_4_4f_rank`, `counterexample_eq_4_2f_fact_rank`,
  `counterexample_eq_4_2g_coint_rank`, and `counterexample_eq_4_2f_genuine_gm`).
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2511_04905

/-- Lebesgue measure restricted to the spectral interval $[-\pi, \pi]$. -/
noncomputable abbrev μIcc : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
/-- Shorthand for $T \times T$ complex matrices. -/
abbrev Mat (T : ℕ) := Matrix (Fin T) (Fin T) ℂ
/-- Shorthand for the generalized multiple increment spectral weight $w(\lambda)$. -/
noncomputable abbrev wGM {r : ℕ} (d s μ : Fin r → ℕ) (lam : ℝ) : ℝ :=
  gmSpectralWeight d s (fun k ↦ (μ k : ℤ)) lam

/-! ### Section 1: Cointegrated Strip Classes $\mathcal{D}_{Vp}^{Uk}$ and Convexity -/

section CointegratedClasses
variable {r T : ℕ}

/-- Cointegrated strip class $\mathcal{D}_{Vp}^{U1}$ (Loewner strip and weighted matrix moment,
L2662--2666). -/
def ClassDVpU_1 (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (Q : Mat T) : Set (ℝ → Mat T) :=
  {p | IsSpectralDensityOnIcc p ∧ HasWeightedMomentIntegrable d s μ p ∧
    (∀ᵐ lam ∂μIcc, (p lam - V lam).PosSemidef ∧ (U lam - p lam).PosSemidef) ∧
    weightedMatrixMoment d s μ p = Q}
/-- Membership characterization of `ClassDVpU_1`. -/
@[simp] lemma mem_classDVpU_1_iff (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (Q : Mat T)
    (p : ℝ → Mat T) : p ∈ ClassDVpU_1 d s μ V U Q ↔
      IsSpectralDensityOnIcc p ∧ HasWeightedMomentIntegrable d s μ p ∧
      (∀ᵐ lam ∂μIcc, (p lam - V lam).PosSemidef ∧ (U lam - p lam).PosSemidef) ∧
      weightedMatrixMoment d s μ p = Q := by rfl
/-- Cointegrated strip class $\mathcal{D}_{Vp}^{U2}$ (trace strip and weighted trace moment,
L2667--2672). -/
def ClassDVpU_2 (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (q : ℝ) : Set (ℝ → Mat T) :=
  {p | IsSpectralDensityOnIcc p ∧ HasWeightedMomentIntegrable d s μ p ∧
    (∀ᵐ lam ∂μIcc, (V lam).trace.re ≤ (p lam).trace.re ∧ (p lam).trace.re ≤ (U lam).trace.re) ∧
    (2 * Real.pi)⁻¹ * (∫ lam in (-Real.pi)..Real.pi, wGM d s μ lam * (p lam).trace.re) = q}
/-- Membership characterization of `ClassDVpU_2`. -/
@[simp] lemma mem_classDVpU_2_iff (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (q : ℝ) (p : ℝ → Mat T) :
    p ∈ ClassDVpU_2 d s μ V U q ↔ IsSpectralDensityOnIcc p ∧ HasWeightedMomentIntegrable d s μ p ∧
      (∀ᵐ lam ∂μIcc, (V lam).trace.re ≤ (p lam).trace.re ∧ (p lam).trace.re ≤ (U lam).trace.re) ∧
      (2 * Real.pi)⁻¹ * (∫ lam in (-Real.pi)..Real.pi, wGM d s μ lam * (p lam).trace.re) = q := by
  rfl
/-- Cointegrated strip class $\mathcal{D}_{Vp}^{U3}$ (diagonal strip and weighted moments,
L2673--2679). -/
def ClassDVpU_3 (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (q : Fin T → ℝ) : Set (ℝ → Mat T) :=
  {p | IsSpectralDensityOnIcc p ∧ HasWeightedMomentIntegrable d s μ p ∧
    (∀ᵐ lam ∂μIcc, ∀ k, (V lam k k).re ≤ (p lam k k).re ∧ (p lam k k).re ≤ (U lam k k).re) ∧
    ∀ k, (2 * Real.pi)⁻¹ * (∫ lam in (-Real.pi)..Real.pi, wGM d s μ lam * (p lam k k).re) = q k}
/-- Membership characterization of `ClassDVpU_3`. -/
@[simp] lemma mem_classDVpU_3_iff (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (q : Fin T → ℝ)
    (p : ℝ → Mat T) : p ∈ ClassDVpU_3 d s μ V U q ↔
      IsSpectralDensityOnIcc p ∧ HasWeightedMomentIntegrable d s μ p ∧
      (∀ᵐ lam ∂μIcc, ∀ k, (V lam k k).re ≤ (p lam k k).re ∧ (p lam k k).re ≤ (U lam k k).re) ∧
      ∀ k, (2 * Real.pi)⁻¹ * (∫ lam in (-Real.pi)..Real.pi, wGM d s μ lam * (p lam k k).re) = q k :=
  by rfl
/-- Cointegrated strip class $\mathcal{D}_{Vp}^{U4}$ (Frobenius strip and weighted moment,
L2680--2687). -/
def ClassDVpU_4 (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (B₂ : Mat T) (q : ℝ) : Set (ℝ → Mat T) :=
  {p | IsSpectralDensityOnIcc p ∧ HasWeightedMomentIntegrable d s μ p ∧
    (∀ᵐ lam ∂μIcc, matFrobInner B₂ (V lam) ≤ matFrobInner B₂ (p lam) ∧
      matFrobInner B₂ (p lam) ≤ matFrobInner B₂ (U lam)) ∧
    (2 * Real.pi)⁻¹ * (∫ lam in (-Real.pi)..Real.pi,
      wGM d s μ lam * matFrobInner B₂ (p lam)) = q}
/-- Membership characterization of `ClassDVpU_4`. -/
@[simp] lemma mem_classDVpU_4_iff (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (B₂ : Mat T) (q : ℝ)
    (p : ℝ → Mat T) : p ∈ ClassDVpU_4 d s μ V U B₂ q ↔
      IsSpectralDensityOnIcc p ∧ HasWeightedMomentIntegrable d s μ p ∧
      (∀ᵐ lam ∂μIcc, matFrobInner B₂ (V lam) ≤ matFrobInner B₂ (p lam) ∧
        matFrobInner B₂ (p lam) ≤ matFrobInner B₂ (U lam)) ∧
      (2 * Real.pi)⁻¹ * (∫ lam in (-Real.pi)..Real.pi,
        wGM d s μ lam * matFrobInner B₂ (p lam)) = q := by rfl

private lemma convex_strip_comb {a b x y v u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : v ≤ x ∧ x ≤ u) (h2 : v ≤ y ∧ y ≤ u) : v ≤ a * x + b * y ∧ a * x + b * y ≤ u :=
  ⟨by linarith [mul_le_mul_of_nonneg_left h1.1 ha, mul_le_mul_of_nonneg_left h2.1 hb,
     show a * v + b * v = v by rw [← add_mul, hab, one_mul]],
   by linarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb,
     show a * u + b * u = u by rw [← add_mul, hab, one_mul]]⟩

/-- Convexity of $\mathcal{D}_{Vp}^{U1}$. -/
theorem convex_classDVpU_1 (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (Q : Mat T) :
    Convex ℝ (ClassDVpU_1 d s μ V U Q) := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
  have hmom := (mem_classDf0_1_iff d s μ Q _).mp <| convex_classDf0_1 d s μ Q
    ((mem_classDf0_1_iff d s μ Q p₁).mpr ⟨hp₁.1, hp₁.2.1, hp₁.2.2.2⟩)
    ((mem_classDf0_1_iff d s μ Q p₂).mpr ⟨hp₂.1, hp₂.2.1, hp₂.2.2.2⟩) ha hb hab
  refine ⟨hmom.1, hmom.2.1, (hp₁.2.2.1.and hp₂.2.2.1).mono fun lam ⟨⟨hv1, hu1⟩, ⟨hv2, hu2⟩⟩ ↦ ?_,
    hmom.2.2⟩
  have h1c : (a : ℂ) + (b : ℂ) = 1 := by rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
  rw [show (a • p₁ + b • p₂) lam - V lam = a • (p₁ lam - V lam) + b • (p₂ lam - V lam) from by
        ext i j; simp only [Pi.add_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, Complex.real_smul]; linear_combination V lam i j * h1c,
      show U lam - (a • p₁ + b • p₂) lam = a • (U lam - p₁ lam) + b • (U lam - p₂ lam) from by
        ext i j; simp only [Pi.add_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, Complex.real_smul]; linear_combination -U lam i j * h1c]
  exact ⟨(hv1.smul ha).add (hv2.smul hb), (hu1.smul ha).add (hu2.smul hb)⟩
/-- Convexity of $\mathcal{D}_{Vp}^{U2}$. -/
theorem convex_classDVpU_2 (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (q : ℝ) :
    Convex ℝ (ClassDVpU_2 d s μ V U q) := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
  have hmom := (mem_classDf0_2_iff d s μ q _).mp <| convex_classDf0_2 (T := T) d s μ q
    ((mem_classDf0_2_iff d s μ q p₁).mpr ⟨hp₁.1, hp₁.2.1, hp₁.2.2.2⟩)
    ((mem_classDf0_2_iff d s μ q p₂).mpr ⟨hp₂.1, hp₂.2.1, hp₂.2.2.2⟩) ha hb hab
  refine ⟨hmom.1, hmom.2.1, (hp₁.2.2.1.and hp₂.2.2.1).mono fun lam ⟨h1, h2⟩ ↦ ?_, hmom.2.2⟩
  rw [show ((a • p₁ + b • p₂) lam).trace.re = a * (p₁ lam).trace.re + b * (p₂ lam).trace.re by
    simp [Complex.real_smul]]
  exact convex_strip_comb ha hb hab h1 h2
/-- Convexity of $\mathcal{D}_{Vp}^{U3}$. -/
theorem convex_classDVpU_3 (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (q : Fin T → ℝ) :
    Convex ℝ (ClassDVpU_3 d s μ V U q) := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
  have hmom := (mem_classDf0_3_iff d s μ q _).mp <| convex_classDf0_3 d s μ q
    ((mem_classDf0_3_iff d s μ q p₁).mpr ⟨hp₁.1, hp₁.2.1, hp₁.2.2.2⟩)
    ((mem_classDf0_3_iff d s μ q p₂).mpr ⟨hp₂.1, hp₂.2.1, hp₂.2.2.2⟩) ha hb hab
  refine ⟨hmom.1, hmom.2.1, (hp₁.2.2.1.and hp₂.2.2.1).mono fun lam ⟨h1, h2⟩ k ↦ ?_, hmom.2.2⟩
  rw [show ((a • p₁ + b • p₂) lam k k).re = a * (p₁ lam k k).re + b * (p₂ lam k k).re by
    simp [Complex.real_smul]]
  exact convex_strip_comb ha hb hab (h1 k) (h2 k)
/-- Convexity of $\mathcal{D}_{Vp}^{U4}$. -/
theorem convex_classDVpU_4 (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (B₂ : Mat T) (q : ℝ) :
    Convex ℝ (ClassDVpU_4 d s μ V U B₂ q) := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
  have hmom := (mem_classDf0_4_iff d s μ B₂ q _).mp <| convex_classDf0_4 d s μ B₂ q
    ((mem_classDf0_4_iff d s μ B₂ q p₁).mpr ⟨hp₁.1, hp₁.2.1, hp₁.2.2.2⟩)
    ((mem_classDf0_4_iff d s μ B₂ q p₂).mpr ⟨hp₂.1, hp₂.2.1, hp₂.2.2.2⟩) ha hb hab
  refine ⟨hmom.1, hmom.2.1, (hp₁.2.2.1.and hp₂.2.2.1).mono fun lam ⟨h1, h2⟩ ↦ ?_, hmom.2.2⟩
  rw [show (a • p₁ + b • p₂) lam = (a : ℂ) • p₁ lam + (b : ℂ) • p₂ lam from by
    ext i j; simp [Complex.real_smul], matFrobInner_add, matFrobInner_smul_real,
    matFrobInner_smul_real]
  exact convex_strip_comb ha hb hab h1 h2

end CointegratedClasses

/-! ### Section 2: Weighted Strip PSD-Cone KKT Engine and Cointegrated Bridges -/

section CointegratedKkt
variable {r T : ℕ}

/-- PSD-cone KKT condition on $\mathcal{D}_{Vp}^{U1}$ with weighted multipliers. -/
def IsKktDVpU_1 (d s μ : Fin r → ℕ) (V U W p₀ : ℝ → Mat T) (M_p : Mat T)
    (Γ₁ Γ₂ : ℝ → Mat T) : Prop :=
  ∀ᵐ lam ∂μIcc, ((wGM d s μ lam : ℂ) • (M_p + Γ₁ lam + Γ₂ lam) - W lam).PosSemidef ∧
    (((wGM d s μ lam : ℂ) • (M_p + Γ₁ lam + Γ₂ lam) - W lam) * p₀ lam).trace.re = 0 ∧
    (-Γ₁ lam).PosSemidef ∧ (Γ₂ lam).PosSemidef ∧
    (Γ₁ lam * (p₀ lam - V lam)).trace.re = 0 ∧ (Γ₂ lam * (U lam - p₀ lam)).trace.re = 0
/-- Unfolding of `IsKktDVpU_1`. -/
lemma isKktDVpU_1_iff (d s μ : Fin r → ℕ) (V U W p₀ : ℝ → Mat T) (M_p : Mat T)
    (Γ₁ Γ₂ : ℝ → Mat T) : IsKktDVpU_1 d s μ V U W p₀ M_p Γ₁ Γ₂ ↔
      ∀ᵐ lam ∂μIcc, ((wGM d s μ lam : ℂ) • (M_p + Γ₁ lam + Γ₂ lam) - W lam).PosSemidef ∧
        (((wGM d s μ lam : ℂ) • (M_p + Γ₁ lam + Γ₂ lam) - W lam) * p₀ lam).trace.re = 0 ∧
        (-Γ₁ lam).PosSemidef ∧ (Γ₂ lam).PosSemidef ∧
        (Γ₁ lam * (p₀ lam - V lam)).trace.re = 0 ∧ (Γ₂ lam * (U lam - p₀ lam)).trace.re = 0 := by
  rfl
/-- PSD-cone KKT condition on $\mathcal{D}_{Vp}^{U2}$ with scalar weighted multipliers. -/
def IsKktDVpU_2 (d s μ : Fin r → ℕ) (V U W p₀ : ℝ → Mat T) (c_p : ℝ) (γ₁ γ₂ : ℝ → ℝ) : Prop :=
  ∀ᵐ lam ∂μIcc, ((wGM d s μ lam : ℂ) • (((c_p + γ₁ lam + γ₂ lam : ℝ) : ℂ) • (1 : Mat T)) -
      W lam).PosSemidef ∧ (((wGM d s μ lam : ℂ) •
      (((c_p + γ₁ lam + γ₂ lam : ℝ) : ℂ) • (1 : Mat T)) - W lam) * p₀ lam).trace.re = 0 ∧
    γ₁ lam ≤ 0 ∧ 0 ≤ γ₂ lam ∧ γ₁ lam * ((p₀ lam).trace.re - (V lam).trace.re) = 0 ∧
    γ₂ lam * ((U lam).trace.re - (p₀ lam).trace.re) = 0
/-- Unfolding of `IsKktDVpU_2`. -/
lemma isKktDVpU_2_iff (d s μ : Fin r → ℕ) (V U W p₀ : ℝ → Mat T) (c_p : ℝ) (γ₁ γ₂ : ℝ → ℝ) :
    IsKktDVpU_2 d s μ V U W p₀ c_p γ₁ γ₂ ↔ ∀ᵐ lam ∂μIcc,
      ((wGM d s μ lam : ℂ) • (((c_p + γ₁ lam + γ₂ lam : ℝ) : ℂ) • (1 : Mat T)) -
        W lam).PosSemidef ∧ (((wGM d s μ lam : ℂ) •
        (((c_p + γ₁ lam + γ₂ lam : ℝ) : ℂ) • (1 : Mat T)) - W lam) * p₀ lam).trace.re = 0 ∧
      γ₁ lam ≤ 0 ∧ 0 ≤ γ₂ lam ∧ γ₁ lam * ((p₀ lam).trace.re - (V lam).trace.re) = 0 ∧
      γ₂ lam * ((U lam).trace.re - (p₀ lam).trace.re) = 0 := by rfl
/-- PSD-cone KKT condition on $\mathcal{D}_{Vp}^{U3}$ with diagonal weighted multipliers. -/
def IsKktDVpU_3 (d s μ : Fin r → ℕ) (V U W p₀ : ℝ → Mat T) (c_p : Fin T → ℝ)
    (γ₁ γ₂ : ℝ → Fin T → ℝ) : Prop :=
  ∀ᵐ lam ∂μIcc, ((wGM d s μ lam : ℂ) •
      Matrix.diagonal (fun k ↦ ((c_p k + γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) - W lam).PosSemidef ∧
    (((wGM d s μ lam : ℂ) • Matrix.diagonal (fun k ↦ ((c_p k + γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) -
      W lam) * p₀ lam).trace.re = 0 ∧ ∀ k : Fin T, γ₁ lam k ≤ 0 ∧ 0 ≤ γ₂ lam k ∧
      γ₁ lam k * ((p₀ lam k k).re - (V lam k k).re) = 0 ∧
      γ₂ lam k * ((U lam k k).re - (p₀ lam k k).re) = 0
/-- Unfolding of `IsKktDVpU_3`. -/
lemma isKktDVpU_3_iff (d s μ : Fin r → ℕ) (V U W p₀ : ℝ → Mat T) (c_p : Fin T → ℝ)
    (γ₁ γ₂ : ℝ → Fin T → ℝ) : IsKktDVpU_3 d s μ V U W p₀ c_p γ₁ γ₂ ↔ ∀ᵐ lam ∂μIcc,
      ((wGM d s μ lam : ℂ) • Matrix.diagonal (fun k ↦ ((c_p k + γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) -
        W lam).PosSemidef ∧ (((wGM d s μ lam : ℂ) •
        Matrix.diagonal (fun k ↦ ((c_p k + γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) - W lam) *
        p₀ lam).trace.re = 0 ∧ ∀ k : Fin T, γ₁ lam k ≤ 0 ∧ 0 ≤ γ₂ lam k ∧
        γ₁ lam k * ((p₀ lam k k).re - (V lam k k).re) = 0 ∧
        γ₂ lam k * ((U lam k k).re - (p₀ lam k k).re) = 0 := by rfl
/-- PSD-cone KKT condition on $\mathcal{D}_{Vp}^{U4}$ with Frobenius weighted multipliers. -/
def IsKktDVpU_4 (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (B₂ : Mat T) (W p₀ : ℝ → Mat T) (c_p : ℝ)
    (γ₁ γ₂ : ℝ → ℝ) : Prop :=
  ∀ᵐ lam ∂μIcc, ((wGM d s μ lam : ℂ) • (((c_p + γ₁ lam + γ₂ lam : ℝ) : ℂ) • B₂ᵀ) -
      W lam).PosSemidef ∧ (((wGM d s μ lam : ℂ) • (((c_p + γ₁ lam + γ₂ lam : ℝ) : ℂ) • B₂ᵀ) -
      W lam) * p₀ lam).trace.re = 0 ∧ γ₁ lam ≤ 0 ∧ 0 ≤ γ₂ lam ∧
    γ₁ lam * (matFrobInner B₂ (p₀ lam) - matFrobInner B₂ (V lam)) = 0 ∧
    γ₂ lam * (matFrobInner B₂ (U lam) - matFrobInner B₂ (p₀ lam)) = 0
/-- Unfolding of `IsKktDVpU_4`. -/
lemma isKktDVpU_4_iff (d s μ : Fin r → ℕ) (V U : ℝ → Mat T) (B₂ : Mat T) (W p₀ : ℝ → Mat T)
    (c_p : ℝ) (γ₁ γ₂ : ℝ → ℝ) : IsKktDVpU_4 d s μ V U B₂ W p₀ c_p γ₁ γ₂ ↔ ∀ᵐ lam ∂μIcc,
      ((wGM d s μ lam : ℂ) • (((c_p + γ₁ lam + γ₂ lam : ℝ) : ℂ) • B₂ᵀ) - W lam).PosSemidef ∧
      (((wGM d s μ lam : ℂ) • (((c_p + γ₁ lam + γ₂ lam : ℝ) : ℂ) • B₂ᵀ) - W lam) *
        p₀ lam).trace.re = 0 ∧ γ₁ lam ≤ 0 ∧ 0 ≤ γ₂ lam ∧
      γ₁ lam * (matFrobInner B₂ (p₀ lam) - matFrobInner B₂ (V lam)) = 0 ∧
      γ₂ lam * (matFrobInner B₂ (U lam) - matFrobInner B₂ (p₀ lam)) = 0 := by rfl

private lemma integral_eq_of_scaled_eq_coint {a b : ℝ}
    (h : (2 * Real.pi)⁻¹ * a = (2 * Real.pi)⁻¹ * b) : a = b :=
  mul_left_cancel₀ (inv_ne_zero (by positivity)) h
private lemma intervalIntegrable_re_coint {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x ↦ (f x).re) volume a b :=
  ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩
private lemma intervalIntegral_finset_sum_coint {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h2 : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      rw [show (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j from
        funext fun _ ↦ (Finset.sum_apply ..).symm]
      exact IntervalIntegrable.sum s h2
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum, ih h2]
private lemma traceIntegral_le_of_kktDVpU_gen {d s μ : Fin r → ℕ} {D W p₀ p : ℝ → Mat T} {M : Mat T}
    (hp_psd : IsSpectralDensityOnIcc p) (hwi : HasWeightedMomentIntegrable d s μ p)
    (hwi0 : HasWeightedMomentIntegrable d s μ p₀)
    (hdual : ∀ᵐ lam ∂μIcc, (D lam - W lam).PosSemidef)
    (hslack : ∀ᵐ lam ∂μIcc, ((D lam - W lam) * p₀ lam).trace.re = 0)
    (hstrip : ∀ᵐ lam ∂μIcc, ((D lam - (wGM d s μ lam : ℂ) • M) * p lam).trace.re ≤
      ((D lam - (wGM d s μ lam : ℂ) • M) * p₀ lam).trace.re)
    (hmom : ∫ lam in (-Real.pi)..Real.pi, wGM d s μ lam * (M * p lam).trace.re =
      ∫ lam in (-Real.pi)..Real.pi, wGM d s μ lam * (M * p₀ lam).trace.re)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * p lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * p₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W p ≤ traceIntegral W p₀ :=
  traceIntegral_le_of_kkt (u := wGM d s μ) (isSpectralDensityOnIcc_iff.mp hp_psd).1 hdual hslack
    hstrip hmom hiW hiW0 (intervalIntegrable_weighted_trace_mul hwi M)
    (intervalIntegrable_weighted_trace_mul hwi0 M)
private lemma smul_sub_smul_mat {w c g1 g2 : ℝ} (A : Mat T) :
    (w : ℂ) • (((c + g1 + g2 : ℝ) : ℂ) • A) - (w : ℂ) • ((c : ℂ) • A) =
      (w : ℂ) • (((g1 + g2 : ℝ) : ℂ) • A) := by
  rw [← smul_sub, ← sub_smul]; congr 2; push_cast; ring

/-- KKT sufficiency for `ClassDVpU_1`: maximizes `traceIntegral W` on $\mathcal{D}_{Vp}^{U1}$. -/
theorem traceIntegral_le_of_kktDVpU_1 {d s μ : Fin r → ℕ} {V U W p₀ p Γ₁ Γ₂ : ℝ → Mat T}
    {Q M_p : Mat T} (hp₀ : p₀ ∈ ClassDVpU_1 d s μ V U Q) (hp : p ∈ ClassDVpU_1 d s μ V U Q)
    (hkkt : IsKktDVpU_1 d s μ V U W p₀ M_p Γ₁ Γ₂)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * p lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * p₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W p ≤ traceIntegral W p₀ :=
  traceIntegral_le_of_kktDVpU_gen hp.1 hp.2.1 hp₀.2.1 (hkkt.mono fun _ h ↦ h.1)
    (hkkt.mono fun _ h ↦ h.2.1) (by
      filter_upwards [hkkt, hp.2.2.1] with lam ⟨_, _, h1, h2, hs1, hs2⟩ ⟨hv, hu⟩
      have ha := trace_mul_re_nonneg_of_posSemidef h1 hv
      have hb := trace_mul_re_nonneg_of_posSemidef h2 hu
      rw [← smul_sub, show M_p + Γ₁ lam + Γ₂ lam - M_p = Γ₁ lam + Γ₂ lam by abel]
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      refine mul_le_mul_of_nonneg_left ?_ (gmSpectralWeight_nonneg d s _ lam)
      simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.trace_neg, Matrix.trace_sub,
        Matrix.trace_add, Complex.neg_re, Complex.sub_re, Complex.add_re] at ha hb hs1 hs2 ⊢
      linarith)
    (integral_eq_of_scaled_eq_coint <| by
      rw [scaled_moment_trace_eq (hasWeightedMomentIntegrable_iff.mp hp.2.1) M_p,
        scaled_moment_trace_eq (hasWeightedMomentIntegrable_iff.mp hp₀.2.1) M_p,
        ← weightedMatrixMoment_def, ← weightedMatrixMoment_def, hp.2.2.2, hp₀.2.2.2]) hiW hiW0
/-- KKT sufficiency for `ClassDVpU_2`: maximizes `traceIntegral W` on $\mathcal{D}_{Vp}^{U2}$. -/
theorem traceIntegral_le_of_kktDVpU_2 {d s μ : Fin r → ℕ} {V U W p₀ p : ℝ → Mat T} {q c_p : ℝ}
    {γ₁ γ₂ : ℝ → ℝ} (hp₀ : p₀ ∈ ClassDVpU_2 d s μ V U q) (hp : p ∈ ClassDVpU_2 d s μ V U q)
    (hkkt : IsKktDVpU_2 d s μ V U W p₀ c_p γ₁ γ₂)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * p lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * p₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W p ≤ traceIntegral W p₀ :=
  traceIntegral_le_of_kktDVpU_gen (M := (c_p : ℂ) • 1) hp.1 hp.2.1 hp₀.2.1
    (hkkt.mono fun _ h ↦ h.1) (hkkt.mono fun _ h ↦ h.2.1) (by
      filter_upwards [hkkt, hp.2.2.1] with lam ⟨_, _, h1, h2, hs1, hs2⟩ ⟨hv, hu⟩
      rw [smul_sub_smul_mat]; simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (gmSpectralWeight_nonneg d s _ lam))
    (by
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, mul_left_comm _ c_p, intervalIntegral.integral_const_mul]
      rw [integral_eq_of_scaled_eq_coint (hp.2.2.2.trans hp₀.2.2.2.symm)]) hiW hiW0
/-- KKT sufficiency for `ClassDVpU_3`: maximizes `traceIntegral W` on $\mathcal{D}_{Vp}^{U3}$. -/
theorem traceIntegral_le_of_kktDVpU_3 {d s μ : Fin r → ℕ} {V U W p₀ p : ℝ → Mat T}
    {q c_p : Fin T → ℝ} {γ₁ γ₂ : ℝ → Fin T → ℝ} (hp₀ : p₀ ∈ ClassDVpU_3 d s μ V U q)
    (hp : p ∈ ClassDVpU_3 d s μ V U q) (hkkt : IsKktDVpU_3 d s μ V U W p₀ c_p γ₁ γ₂)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * p lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * p₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W p ≤ traceIntegral W p₀ :=
  traceIntegral_le_of_kktDVpU_gen (M := Matrix.diagonal fun k ↦ (c_p k : ℂ)) hp.1 hp.2.1 hp₀.2.1
    (hkkt.mono fun _ h ↦ h.1) (hkkt.mono fun _ h ↦ h.2.1) (by
      filter_upwards [hkkt, hp.2.2.1] with lam ⟨_, _, hgs⟩ hvu
      rw [← smul_sub, show Matrix.diagonal (fun k ↦ ((c_p k + γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) -
          Matrix.diagonal (fun k ↦ (c_p k : ℂ)) =
          Matrix.diagonal (fun k ↦ ((γ₁ lam k + γ₂ lam k : ℝ) : ℂ)) by
        ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
        split_ifs <;> [push_cast; simp]; ring]
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      refine mul_le_mul_of_nonneg_left ?_ (gmSpectralWeight_nonneg d s _ lam)
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum,
        Complex.re_ofReal_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      obtain ⟨h1, h2, hs1, hs2⟩ := hgs k; obtain ⟨hv, hu⟩ := hvu k; nlinarith)
    (by
      have hM : ∀ g : ℝ → Mat T, (fun lam ↦ wGM d s μ lam * ((Matrix.diagonal fun k ↦ (c_p k : ℂ)) *
          g lam).trace.re) = fun lam ↦ ∑ k : Fin T, c_p k * (wGM d s μ lam * (g lam k k).re) :=
        fun _ ↦ funext fun _ ↦ by
          simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum,
            Complex.re_ofReal_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hid : ∀ {g : ℝ → Mat T}, HasWeightedMomentIntegrable d s μ g → ∀ k,
          IntervalIntegrable (fun lam ↦ c_p k * (wGM d s μ lam * (g lam k k).re))
            volume (-Real.pi) Real.pi := fun hg k ↦
        ((intervalIntegrable_re_coint (hasWeightedMomentIntegrable_iff.mp hg k k)).congr fun _ _ ↦
          by rw [Complex.re_ofReal_mul]).const_mul _
      rw [hM p, hM p₀, intervalIntegral_finset_sum_coint Finset.univ fun k _ ↦ hid hp.2.1 k,
        intervalIntegral_finset_sum_coint Finset.univ fun k _ ↦ hid hp₀.2.1 k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_eq_of_scaled_eq_coint ((hp.2.2.2 k).trans (hp₀.2.2.2 k).symm)]) hiW hiW0
/-- KKT sufficiency for `ClassDVpU_4`: maximizes `traceIntegral W` on $\mathcal{D}_{Vp}^{U4}$. -/
theorem traceIntegral_le_of_kktDVpU_4 {d s μ : Fin r → ℕ} {V U W p₀ p : ℝ → Mat T} {B₂ : Mat T}
    {q c_p : ℝ} {γ₁ γ₂ : ℝ → ℝ} (hp₀ : p₀ ∈ ClassDVpU_4 d s μ V U B₂ q)
    (hp : p ∈ ClassDVpU_4 d s μ V U B₂ q) (hkkt : IsKktDVpU_4 d s μ V U B₂ W p₀ c_p γ₁ γ₂)
    (hiW : IntervalIntegrable (fun lam ↦ (W lam * p lam).trace.re) volume (-Real.pi) Real.pi)
    (hiW0 : IntervalIntegrable (fun lam ↦ (W lam * p₀ lam).trace.re) volume (-Real.pi) Real.pi) :
    traceIntegral W p ≤ traceIntegral W p₀ :=
  traceIntegral_le_of_kktDVpU_gen (M := (c_p : ℂ) • B₂ᵀ) hp.1 hp.2.1 hp₀.2.1
    (hkkt.mono fun _ h ↦ h.1) (hkkt.mono fun _ h ↦ h.2.1) (by
      filter_upwards [hkkt, hp.2.2.1] with lam ⟨_, _, h1, h2, hs1, hs2⟩ ⟨hv, hu⟩
      rw [smul_sub_smul_mat]; simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, ← matFrobInner_def]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (gmSpectralWeight_nonneg d s _ lam))
    (by
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        ← matFrobInner_def, mul_left_comm _ c_p, intervalIntegral.integral_const_mul]
      rw [integral_eq_of_scaled_eq_coint (hp.2.2.2.trans hp₀.2.2.2.symm)]) hiW hiW0

private lemma gmSpectralWeight_ne_zero_C_coint {d s μ : Fin r → ℕ} {lam : ℝ}
    (hchi : gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0) (hbeta : gmBeta d s lam ≠ 0) :
    (wGM d s μ lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
  rw [wGM, gmSpectralWeight_def]
  exact (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hchi))
    (sq_pos_of_pos (norm_pos_iff.mpr hbeta))).ne'

/-- Cointegrated signal-channel bridge for `(eq_4_1f_coint)`--`(eq_4_4f_coint)`. -/
theorem weightMatFCoint_eq_of_paper_eq {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {α : ℝ}
    {f₀ p₀ : ℝ → Mat T} {Cα₀ : ℝ → Fin T → ℂ} {M_f : Mat T} {lam : ℝ} (hpU : IsUnit (p₀ lam).det)
    (hchi : gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0) (hbeta : gmBeta d s lam ≠ 0)
    (heq : let cf := vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam
      let cp := vecCp0Alpha d s μ a α f₀ Cα₀ lam
      let wp₀ := (wGM d s μ lam : ℂ) • p₀ lam
      Matrix.vecMulVec (star cf) cf - Matrix.vecMulVec (star cp) cp = wp₀ * M_f * wp₀) :
    (wGM d s μ lam : ℂ) • M_f = weightMatFCoint d s μ a α f₀ p₀ Cα₀ lam := by
  have hwC := gmSpectralWeight_ne_zero_C_coint hchi hbeta
  rw [weightMatFCoint_def]; dsimp only; rw [inv_sandwich_eq hpU heq, smul_smul]; congr 1
  rw [show ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) =
      (wGM d s μ lam : ℂ)⁻¹ by
    rw [← Complex.ofReal_inv]; congr 1; simp [gmSpectralWeight_def]]; field_simp [hwC]
/-- Cointegrated observation-channel bridge for `(eq_4_1g_coint)`--`(eq_4_4g_coint)` for all
$\alpha \neq 0$ (recovering the printed $\alpha = 1$ equations verbatim). -/
theorem weightMatPCoint_eq_of_paper_eq {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {α : ℝ}
    (hα : α ≠ 0) {f₀ p₀ : ℝ → Mat T} {Cα₀ : ℝ → Fin T → ℂ} {D_p : Mat T} {lam : ℝ}
    (hpU : IsUnit (p₀ lam).det) (hchi : gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0)
    (hbeta : gmBeta d s lam ≠ 0)
    (heq : let cp := vecCp0Alpha d s μ a α f₀ Cα₀ lam
      let wp₀ := (wGM d s μ lam : ℂ) • p₀ lam
      Matrix.vecMulVec (star cp) cp = ((α ^ 2 : ℝ) : ℂ) • (wp₀ * D_p * wp₀)) :
    (wGM d s μ lam : ℂ) • D_p = weightMatPCoint d s μ a α f₀ p₀ Cα₀ lam := by
  have hwC := gmSpectralWeight_ne_zero_C_coint hchi hbeta
  have hα2C : ((α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hα)
  rw [weightMatPCoint_def]; dsimp only
  rw [show (p₀ lam)⁻¹ * Matrix.vecMulVec (star (vecCp0Alpha d s μ a α f₀ Cα₀ lam))
      (vecCp0Alpha d s μ a α f₀ Cα₀ lam) * (p₀ lam)⁻¹ =
      (((α ^ 2 : ℝ) : ℂ) * ((wGM d s μ lam : ℂ) * (wGM d s μ lam : ℂ))) • D_p by
    rw [heq, Matrix.mul_smul, Matrix.smul_mul, inv_sandwich_eq hpU rfl, smul_smul], smul_smul]
  congr 1
  rw [show (((α ^ 2)⁻¹ * (‖gmBeta d s lam‖ ^ 2 /
        ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) : ℝ) : ℂ) =
      ((α ^ 2 : ℝ) : ℂ)⁻¹ * (wGM d s μ lam : ℂ)⁻¹ by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, ← Complex.ofReal_inv]
    congr 2; simp [gmSpectralWeight_def]]
  field_simp [hwC, hα2C]
/-- Scalar ($T = 1$, $\alpha = 1$) bridge from `(eq_4_1f_coint)` to `IsKktDf0_1`. -/
theorem isKktDf0_1_coint_of_paper_eq_one {d s μ : Fin r → ℕ} {a : ℕ → Fin 1 → ℂ}
    {f₀ p₀ : ℝ → Mat 1} {C₀ : ℝ → Fin 1 → ℂ} {M_f : Mat 1}
    (hpU : ∀ᵐ lam ∂μIcc, IsUnit (p₀ lam).det)
    (hw : ∀ᵐ lam ∂μIcc, gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (heq : ∀ᵐ lam ∂μIcc, let cf := vecCf0Alpha d s μ a 1 f₀ p₀ C₀ lam
      let cp := vecCp0Alpha d s μ a 1 f₀ C₀ lam; let wp₀ := (wGM d s μ lam : ℂ) • p₀ lam
      Matrix.vecMulVec cf (star cf) - Matrix.vecMulVec cp (star cp) = wp₀ * M_f * wp₀) :
    IsKktDf0_1 d s μ (weightMatFCoint d s μ a 1 f₀ p₀ C₀) f₀ M_f :=
  (isKktDf0_1_iff d s μ _ f₀ M_f).mpr <| kkt_of_ae_eq <|
    (hpU.and (hw.and heq)).mono fun _ ⟨hu, ⟨hc, hb⟩, he⟩ ↦
      weightMatFCoint_eq_of_paper_eq hu hc hb (by simpa [vecMulVec_star_eq_one] using he)
/-- Scalar ($T = 1$, $\alpha = 1$) bridge from `(eq_4_1g_coint)` to `IsKktDVpU_1`. -/
theorem isKktDVpU_1_coint_of_paper_eq_one {d s μ : Fin r → ℕ} {a : ℕ → Fin 1 → ℂ}
    {V U f₀ p₀ Γ₁ Γ₂ : ℝ → Mat 1} {C₀ : ℝ → Fin 1 → ℂ} {M_p : Mat 1}
    (hpU : ∀ᵐ lam ∂μIcc, IsUnit (p₀ lam).det)
    (hw : ∀ᵐ lam ∂μIcc, gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (heq : ∀ᵐ lam ∂μIcc, let cp := vecCp0Alpha d s μ a 1 f₀ C₀ lam
      let wp₀ := (wGM d s μ lam : ℂ) • p₀ lam
      Matrix.vecMulVec cp (star cp) = wp₀ * (M_p + Γ₁ lam + Γ₂ lam) * wp₀)
    (hstrip : ∀ᵐ lam ∂μIcc, (-Γ₁ lam).PosSemidef ∧ (Γ₂ lam).PosSemidef ∧
      (Γ₁ lam * (p₀ lam - V lam)).trace.re = 0 ∧ (Γ₂ lam * (U lam - p₀ lam)).trace.re = 0) :
    IsKktDVpU_1 d s μ V U (weightMatPCoint d s μ a 1 f₀ p₀ C₀) p₀ M_p Γ₁ Γ₂ := by
  have h1 := kkt_of_ae_eq (f₀ := p₀) <| (hpU.and (hw.and heq)).mono fun _ ⟨hu, ⟨hc, hb⟩, he⟩ ↦
    weightMatPCoint_eq_of_paper_eq one_ne_zero hu hc hb (by simpa [vecMulVec_star_eq_one] using he)
  filter_upwards [h1.1, h1.2, hstrip] with _ hd hs ⟨h1, h2, hs1, hs2⟩
  exact ⟨hd, hs, h1, h2, hs1, hs2⟩

end CointegratedKkt

/-! ### Section 3: Theorem 4.4 — Cointegrated Minimax-Robust Forecasting -/

section Theorem44
variable {r T q : ℕ}

/-- Rescaled cointegrated noise spectral density
$g'(\lambda) = (\alpha^2 |\beta^{(d)}(i\lambda)|^2)^{-1}(p(\lambda) - \alpha^2 f(\lambda))$. -/
noncomputable def cointRescaledNoise (d s : Fin r → ℕ) (α : ℝ) (f p : ℝ → Mat T) (lam : ℝ) :
    Mat T :=
  ((α ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ • (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam)
/-- Definitional unfolding of `cointRescaledNoise`. -/
lemma cointRescaledNoise_def (d s : Fin r → ℕ) (α : ℝ) (f p : ℝ → Mat T) :
    cointRescaledNoise d s α f p = fun lam ↦
      ((α ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ • (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) := by rfl
/-- Pointwise evaluation of `cointRescaledNoise`. -/
@[simp] lemma cointRescaledNoise_apply (d s : Fin r → ℕ) (α : ℝ) (f p : ℝ → Mat T) (lam : ℝ) :
    cointRescaledNoise d s α f p lam =
      ((α ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ • (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) := by rfl
/-- At $\alpha = 1$, `cointRescaledNoise` coincides verbatim with `cointNoiseDensity`. -/
theorem cointRescaledNoise_one (d s : Fin r → ℕ) (f p : ℝ → Mat T) :
    cointRescaledNoise d s 1 f p = cointNoiseDensity d s 1 f p := by
  funext lam; simp [cointRescaledNoise_apply, cointNoiseDensity_apply]
/-- Cointegrated minimax MSE functional $\Delta_{\alpha}(h; f, p) = \Delta(h; f, g'(f, p))$. -/
noncomputable def cointMinimaxMSE (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (h : ℝ → Fin T → ℂ) (f p : ℝ → Mat T) : ℝ :=
  minimaxMSE d s μ a h f (cointRescaledNoise d s α f p)
/-- Definitional unfolding of `cointMinimaxMSE`. -/
lemma cointMinimaxMSE_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ) (h : ℝ → Fin T → ℂ)
    (f p : ℝ → Mat T) : cointMinimaxMSE d s μ a α h f p =
      minimaxMSE d s μ a h f (cointRescaledNoise d s α f p) := by rfl
/-- Cointegrated anti-causal series $\vec{C}_{\overline{\mu},\alpha}^0(\lambda)$. -/
noncomputable def cointClassicalC0 (d s μ : Fin r → ℕ) (α : ℝ) (f₀ p₀ : ℝ → Mat T)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (a : ℕ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  ((α ^ 2 : ℝ) : ℂ) • classicalC0 d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a lam
/-- Definitional unfolding of `cointClassicalC0`. -/
lemma cointClassicalC0_def (d s μ : Fin r → ℕ) (α : ℝ) (f₀ p₀ : ℝ → Mat T)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (a : ℕ → Fin T → ℂ) (lam : ℝ) :
    cointClassicalC0 d s μ α f₀ p₀ θ₀ a lam =
      ((α ^ 2 : ℝ) : ℂ) • classicalC0 d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a lam := by rfl
/-- Admissible spectral characteristics for cointegrated pairs $(f, p)$. -/
def CointAdmissibleSpectralChars (d s μ : Fin r → ℕ) (α : ℝ) (Df Dp : Set (ℝ → Mat T)) :
    Set (ℝ → Fin T → ℂ) :=
  {h | ∀ f ∈ Df, ∀ p ∈ Dp, InPastSpectralSubspace d s μ f (cointRescaledNoise d s α f p) h}
/-- Membership characterization of `CointAdmissibleSpectralChars`. -/
@[simp] lemma mem_cointAdmissibleSpectralChars_iff (d s μ : Fin r → ℕ) (α : ℝ)
    (Df Dp : Set (ℝ → Mat T)) (h : ℝ → Fin T → ℂ) : h ∈ CointAdmissibleSpectralChars d s μ α Df Dp ↔
      ∀ f ∈ Df, ∀ p ∈ Dp, InPastSpectralSubspace d s μ f (cointRescaledNoise d s α f p) h := by rfl
/-- Cointegrated saddle-point condition on $\mathcal{D}_f \times \mathcal{D}_p$. -/
def IsCointSaddlePoint (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ) (Df Dp : Set (ℝ → Mat T))
    (h₀ : ℝ → Fin T → ℂ) (f₀ p₀ : ℝ → Mat T) : Prop :=
  h₀ ∈ CointAdmissibleSpectralChars d s μ α Df Dp ∧ f₀ ∈ Df ∧ p₀ ∈ Dp ∧
    (∀ h ∈ CointAdmissibleSpectralChars d s μ α Df Dp,
      cointMinimaxMSE d s μ a α h₀ f₀ p₀ ≤ cointMinimaxMSE d s μ a α h f₀ p₀) ∧
    (∀ f ∈ Df, ∀ p ∈ Dp, cointMinimaxMSE d s μ a α h₀ f p ≤ cointMinimaxMSE d s μ a α h₀ f₀ p₀)
/-- Unfolding of `IsCointSaddlePoint`. -/
lemma isCointSaddlePoint_iff (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (Df Dp : Set (ℝ → Mat T)) (h₀ : ℝ → Fin T → ℂ) (f₀ p₀ : ℝ → Mat T) :
    IsCointSaddlePoint d s μ a α Df Dp h₀ f₀ p₀ ↔ h₀ ∈ CointAdmissibleSpectralChars d s μ α Df Dp ∧
      f₀ ∈ Df ∧ p₀ ∈ Dp ∧ (∀ h ∈ CointAdmissibleSpectralChars d s μ α Df Dp,
        cointMinimaxMSE d s μ a α h₀ f₀ p₀ ≤ cointMinimaxMSE d s μ a α h f₀ p₀) ∧
      (∀ f ∈ Df, ∀ p ∈ Dp,
        cointMinimaxMSE d s μ a α h₀ f p ≤ cointMinimaxMSE d s μ a α h₀ f₀ p₀) := by rfl
/-- Cointegrated least favorable spectral density pair $(f^0, p^0)$. -/
def IsCointLeastFavorable (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ) (Df Dp : Set (ℝ → Mat T))
    (hOpt : (ℝ → Mat T) → (ℝ → Mat T) → (ℝ → Fin T → ℂ)) (f₀ p₀ : ℝ → Mat T) : Prop :=
  f₀ ∈ Df ∧ p₀ ∈ Dp ∧ ∀ f ∈ Df, ∀ p ∈ Dp,
    cointMinimaxMSE d s μ a α (hOpt f p) f p ≤ cointMinimaxMSE d s μ a α (hOpt f₀ p₀) f₀ p₀
/-- Unfolding of `IsCointLeastFavorable`. -/
lemma isCointLeastFavorable_iff (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (Df Dp : Set (ℝ → Mat T)) (hOpt : (ℝ → Mat T) → (ℝ → Mat T) → (ℝ → Fin T → ℂ))
    (f₀ p₀ : ℝ → Mat T) : IsCointLeastFavorable d s μ a α Df Dp hOpt f₀ p₀ ↔ f₀ ∈ Df ∧ p₀ ∈ Dp ∧
      ∀ f ∈ Df, ∀ p ∈ Dp, cointMinimaxMSE d s μ a α (hOpt f p) f p ≤
        cointMinimaxMSE d s μ a α (hOpt f₀ p₀) f₀ p₀ := by rfl
/-- Cointegrated minimax-robust spectral characteristic on $\mathcal{D}_f \times \mathcal{D}_p$. -/
def IsCointMinimaxRobust (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ) (Df Dp : Set (ℝ → Mat T))
    (h₀ : ℝ → Fin T → ℂ) : Prop :=
  h₀ ∈ CointAdmissibleSpectralChars d s μ α Df Dp ∧
    BddAbove {x : ℝ | ∃ f ∈ Df, ∃ p ∈ Dp, x = cointMinimaxMSE d s μ a α h₀ f p} ∧
    ∀ h ∈ CointAdmissibleSpectralChars d s μ α Df Dp, ∀ M : ℝ,
      (∀ f ∈ Df, ∀ p ∈ Dp, cointMinimaxMSE d s μ a α h f p ≤ M) →
        sSup {x : ℝ | ∃ f ∈ Df, ∃ p ∈ Dp, x = cointMinimaxMSE d s μ a α h₀ f p} ≤ M
/-- Unfolding of `IsCointMinimaxRobust`. -/
lemma isCointMinimaxRobust_iff (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (Df Dp : Set (ℝ → Mat T)) (h₀ : ℝ → Fin T → ℂ) : IsCointMinimaxRobust d s μ a α Df Dp h₀ ↔
      h₀ ∈ CointAdmissibleSpectralChars d s μ α Df Dp ∧
      BddAbove {x : ℝ | ∃ f ∈ Df, ∃ p ∈ Dp, x = cointMinimaxMSE d s μ a α h₀ f p} ∧
      ∀ h ∈ CointAdmissibleSpectralChars d s μ α Df Dp, ∀ M : ℝ,
        (∀ f ∈ Df, ∀ p ∈ Dp, cointMinimaxMSE d s μ a α h f p ≤ M) →
          sSup {x : ℝ | ∃ f ∈ Df, ∃ p ∈ Dp, x = cointMinimaxMSE d s μ a α h₀ f p} ≤ M := by rfl

/-- Unified core for **Theorem 4.4 (`thm_minimax_D0_DVpU_coint`, L2864--2870)** for every
$\alpha \neq 0$: trace-integral maximization of `weightMatFCoint`/`weightMatPCoint` implies
$0 \in \partial\Delta_{\mathcal{D}}(f^0, p^0)$, `IsCointSaddlePoint`, `IsCointLeastFavorable`, and
`IsCointMinimaxRobust`. -/
theorem thm_minimax_D0_DVpU_coint_core {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {α : ℝ}
    (hα : α ≠ 0) {Df Dp : Set (ℝ → Mat T)} {hOpt : (ℝ → Mat T) → (ℝ → Mat T) → (ℝ → Fin T → ℂ)}
    {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ} {f₀ p₀ : ℝ → Mat T} (hf₀ : f₀ ∈ Df) (hp₀ : p₀ ∈ Dp)
    (ha : IsAdmissibleForecastCoeff a) (hf₀H : ∀ᵐ lam ∂μIcc, (f₀ lam).IsHermitian)
    (hp₀H : ∀ᵐ lam ∂μIcc, (p₀ lam).IsHermitian) (hp₀U : ∀ᵐ lam ∂μIcc, IsUnit (p₀ lam).det)
    (hw : ∀ᵐ lam ∂μIcc, gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hOpt_opt : ∀ f ∈ Df, ∀ p ∈ Dp,
      IsOptimalSpectralChar d s μ a f (cointRescaledNoise d s α f p) (hOpt f p))
    (hOpt_mem : hOpt f₀ p₀ ∈ CointAdmissibleSpectralChars d s μ α Df Dp)
    (hadm : classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a ∈
      CointAdmissibleSpectralChars d s μ α Df Dp)
    (hopt0 : IsOptimalSpectralChar d s μ a f₀ (cointRescaledNoise d s α f₀ p₀)
      (classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a))
    (hiF : ∀ f ∈ Df, IntervalIntegrable (fun lam ↦ (weightMatFCoint d s μ a α f₀ p₀
      (cointClassicalC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiP : ∀ p ∈ Dp, IntervalIntegrable (fun lam ↦ (weightMatPCoint d s μ a α f₀ p₀
      (cointClassicalC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re) volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, traceIntegral (weightMatFCoint d s μ a α f₀ p₀
        (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) f ≤
      traceIntegral (weightMatFCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) f₀)
    (hmaxP : ∀ p ∈ Dp, traceIntegral (weightMatPCoint d s μ a α f₀ p₀
        (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) p ≤
      traceIntegral (weightMatPCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) p₀) :
    let h₀ := classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a
    (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing T)
      (constrainedObj (Df ×ˢ Dp) (fun fp ↦ -cointMinimaxMSE d s μ a α h₀ fp.1 fp.2)) (f₀, p₀) ∧
    IsCointSaddlePoint d s μ a α Df Dp h₀ f₀ p₀ ∧
    IsCointLeastFavorable d s μ a α Df Dp hOpt f₀ p₀ ∧
    IsCointMinimaxRobust d s μ a α Df Dp h₀ := by
  intro h₀
  have hα2 : (α ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hα
  have hα2C : ((α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα2
  have hg₀H : ∀ᵐ lam ∂μIcc, (cointRescaledNoise d s α f₀ p₀ lam).IsHermitian := by
    filter_upwards [hf₀H, hp₀H] with lam hfH hpH
    rw [cointRescaledNoise_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hfH.eq, hpH.eq]; simp
  have hcombU : ∀ᵐ lam ∂μIcc,
      IsUnit (combinedSpectralDensity d s f₀ (cointRescaledNoise d s α f₀ p₀) lam).det := by
    filter_upwards [hp₀U, hw] with lam hu ⟨_, hβ⟩
    have hβ2 : ‖gmBeta d s lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
    rw [show combinedSpectralDensity d s f₀ (cointRescaledNoise d s α f₀ p₀) lam =
        ((α ^ 2 : ℝ) : ℂ)⁻¹ • p₀ lam by
      rw [combinedSpectralDensity_apply, cointRescaledNoise_apply, smul_smul, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, mul_inv, show ‖gmBeta d s lam‖ ^ 2 * ((α ^ 2)⁻¹ *
          (‖gmBeta d s lam‖ ^ 2)⁻¹) = (α ^ 2)⁻¹ by field_simp [hα2, hβ2],
        Complex.ofReal_inv, smul_sub, smul_smul, inv_mul_cancel₀ hα2C, one_smul, add_sub_cancel],
      Matrix.det_smul]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hα2C))).mul hu
  obtain ⟨q_d, hq_eq, hsub_q⟩ :=
    exists_dual_zero_mem_subdifferential_of_trace_max hf₀ hp₀ hiF hiP hmaxF hmaxP
  have hsub : (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing T)
      (constrainedObj (Df ×ˢ Dp) (fun fp ↦ -cointMinimaxMSE d s μ a α h₀ fp.1 fp.2)) (f₀, p₀) :=
    zero_mem_subdifferential_congr_on (densityDualPairing T) (fun fp hfp ↦ by
      rw [hq_eq fp.1 hfp.1 fp.2 hfp.2, cointMinimaxMSE_def,
        minimaxMSE_classical_eq_linearized d s μ θ₀ fp.1 (cointRescaledNoise d s α fp.1 fp.2) ha
          hf₀H hg₀H hcombU hw, ← classicalC0_def,
        ← (funext fun _ ↦ by rw [cointClassicalC0_def, smul_smul, inv_mul_cancel₀ hα2C, one_smul] :
          (fun lam ↦ ((α ^ 2 : ℝ) : ℂ)⁻¹ • cointClassicalC0 d s μ α f₀ p₀ θ₀ a lam) =
            classicalC0 d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a),
        cointRescaledNoise_def d s α f₀ p₀, cointRescaledNoise_def d s α fp.1 fp.2,
        linearizedMSE_coint_reduction d s μ a hα f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)
          fp.1 fp.2 hw,
        cointLinearizedMSE_eq_trace_integral d s μ a hα, traceIntegral_def, traceIntegral_def,
        ← mul_add, ← intervalIntegral.integral_add (hiF fp.1 hfp.1) (hiP fp.2 hfp.2)]) hsub_q
  have hmax : ∀ f ∈ Df, ∀ p ∈ Dp,
      cointMinimaxMSE d s μ a α h₀ f p ≤ cointMinimaxMSE d s μ a α h₀ f₀ p₀ := fun f hf p hp ↦ by
    have hmem := ((TauCeti.mem_subdifferential_iff (densityDualPairing T)).mp hsub).2.2 (f, p)
    rw [constrainedObj_apply_of_mem (Set.mk_mem_prod hf hp),
      constrainedObj_apply_of_mem (Set.mk_mem_prod hf₀ hp₀), map_zero, EReal.coe_zero, add_zero]
      at hmem
    linarith [EReal.coe_le_coe_iff.mp hmem]
  have hopt0' := (isOptimalSpectralChar_iff d s μ a _ _ _).mp hopt0
  refine ⟨hsub, ⟨hadm, hf₀, hp₀, fun h hh ↦ hopt0'.2 h (hh f₀ hf₀ p₀ hp₀), hmax⟩,
    ⟨hf₀, hp₀, fun f hf p hp ↦ (((isOptimalSpectralChar_iff d s μ a _ _ _).mp
      (hOpt_opt f hf p hp)).2 h₀ (hadm f hf p hp)).trans
        ((hmax f hf p hp).trans (hopt0'.2 _ (hOpt_mem f₀ hf₀ p₀ hp₀)))⟩,
    (isCointMinimaxRobust_iff ..).mpr
      ⟨hadm, ⟨cointMinimaxMSE d s μ a α h₀ f₀ p₀, fun _ hm ↦ by
          rcases Set.mem_ofPred.mp hm with ⟨f, hf, p, hp, rfl⟩; exact hmax f hf p hp⟩,
        fun h hh M hM ↦
          (csSup_le ⟨cointMinimaxMSE d s μ a α h₀ f₀ p₀, Set.mem_ofPred.mpr ⟨f₀, hf₀, p₀, hp₀,
            rfl⟩⟩
            fun _ hm ↦ by
              rcases Set.mem_ofPred.mp hm with ⟨f, hf, p, hp, rfl⟩; exact hmax f hf p hp).trans
            ((hopt0'.2 h (hh f₀ hf₀ p₀ hp₀)).trans (hM f₀ hf₀ p₀ hp₀))⟩⟩

section Theorem44Classes
variable {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {α : ℝ} (hα : α ≠ 0) {V U f₀ p₀ : ℝ → Mat T}
variable {hOpt : (ℝ → Mat T) → (ℝ → Mat T) → (ℝ → Fin T → ℂ)} {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ}
variable (ha : IsAdmissibleForecastCoeff a) (hp₀U : ∀ᵐ lam ∂μIcc, IsUnit (p₀ lam).det)
variable (hw : ∀ᵐ lam ∂μIcc, gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
variable (hopt0 : IsOptimalSpectralChar d s μ a f₀ (cointRescaledNoise d s α f₀ p₀)
  (classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a))
include hα ha hp₀U hw hopt0
/-- **Theorem 4.4 ($k = 1$)**: cointegrated saddle point in
$\mathcal{D}_{f0}^1 \times \mathcal{D}_{Vp}^{U1}$. -/
theorem thm_minimax_D0_DVpU_coint_1 {P Q M_f M_p : Mat T} {Γ₁ Γ₂ : ℝ → Mat T}
    (hf₀ : f₀ ∈ ClassDf0_1 d s μ P) (hp₀ : p₀ ∈ ClassDVpU_1 d s μ V U Q)
    (hOpt_opt : ∀ f ∈ ClassDf0_1 d s μ P, ∀ p ∈ ClassDVpU_1 d s μ V U Q,
      IsOptimalSpectralChar d s μ a f (cointRescaledNoise d s α f p) (hOpt f p))
    (hOpt_mem : hOpt f₀ p₀ ∈
      CointAdmissibleSpectralChars d s μ α (ClassDf0_1 d s μ P) (ClassDVpU_1 d s μ V U Q))
    (hadm : classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a ∈
      CointAdmissibleSpectralChars d s μ α (ClassDf0_1 d s μ P) (ClassDVpU_1 d s μ V U Q))
    (hiF : ∀ f ∈ ClassDf0_1 d s μ P, IntervalIntegrable (fun lam ↦ (weightMatFCoint d s μ a α f₀ p₀
      (cointClassicalC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiP : ∀ p ∈ ClassDVpU_1 d s μ V U Q, IntervalIntegrable (fun lam ↦
      (weightMatPCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_1 d s μ
      (weightMatFCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) f₀ M_f)
    (hkktP : IsKktDVpU_1 d s μ V U
      (weightMatPCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) p₀ M_p Γ₁ Γ₂) :
    let h₀ := classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a
    IsCointSaddlePoint d s μ a α (ClassDf0_1 d s μ P) (ClassDVpU_1 d s μ V U Q) h₀ f₀ p₀ ∧
    IsCointLeastFavorable d s μ a α (ClassDf0_1 d s μ P) (ClassDVpU_1 d s μ V U Q) hOpt f₀ p₀ ∧
    IsCointMinimaxRobust d s μ a α (ClassDf0_1 d s μ P) (ClassDVpU_1 d s μ V U Q) h₀ :=
  (thm_minimax_D0_DVpU_coint_core hα hf₀ hp₀ ha
    ((isSpectralDensityOnIcc_iff.mp ((mem_classDf0_1_iff ..).mp hf₀).1).1.mono fun _ h ↦ h.1)
    ((isSpectralDensityOnIcc_iff.mp hp₀.1).1.mono fun _ h ↦ h.1) hp₀U hw hOpt_opt hOpt_mem hadm
    hopt0 hiF hiP (fun f hf ↦ traceIntegral_le_of_kktDf0_1 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun p hp ↦ traceIntegral_le_of_kktDVpU_1 hp₀ hp hkktP (hiP p hp) (hiP p₀ hp₀))).2
/-- **Theorem 4.4 ($k = 2$)**: cointegrated saddle point in
$\mathcal{D}_{f0}^2 \times \mathcal{D}_{Vp}^{U2}$. -/
theorem thm_minimax_D0_DVpU_coint_2 {p_m q_m c_f c_p : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDf0_2 d s μ p_m) (hp₀ : p₀ ∈ ClassDVpU_2 d s μ V U q_m)
    (hOpt_opt : ∀ f ∈ ClassDf0_2 d s μ p_m, ∀ p ∈ ClassDVpU_2 d s μ V U q_m,
      IsOptimalSpectralChar d s μ a f (cointRescaledNoise d s α f p) (hOpt f p))
    (hOpt_mem : hOpt f₀ p₀ ∈
      CointAdmissibleSpectralChars d s μ α (ClassDf0_2 d s μ p_m) (ClassDVpU_2 d s μ V U q_m))
    (hadm : classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a ∈
      CointAdmissibleSpectralChars d s μ α (ClassDf0_2 d s μ p_m) (ClassDVpU_2 d s μ V U q_m))
    (hiF : ∀ f ∈ ClassDf0_2 d s μ p_m, IntervalIntegrable (fun lam ↦ (weightMatFCoint d s μ a α f₀
      p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiP : ∀ p ∈ ClassDVpU_2 d s μ V U q_m, IntervalIntegrable (fun lam ↦
      (weightMatPCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_2 d s μ
      (weightMatFCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) f₀ c_f)
    (hkktP : IsKktDVpU_2 d s μ V U
      (weightMatPCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) p₀ c_p γ₁ γ₂) :
    let h₀ := classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a
    IsCointSaddlePoint d s μ a α (ClassDf0_2 d s μ p_m) (ClassDVpU_2 d s μ V U q_m) h₀ f₀ p₀ ∧
    IsCointLeastFavorable d s μ a α (ClassDf0_2 d s μ p_m) (ClassDVpU_2 d s μ V U q_m) hOpt f₀ p₀ ∧
    IsCointMinimaxRobust d s μ a α (ClassDf0_2 d s μ p_m) (ClassDVpU_2 d s μ V U q_m) h₀ :=
  (thm_minimax_D0_DVpU_coint_core hα hf₀ hp₀ ha
    ((isSpectralDensityOnIcc_iff.mp ((mem_classDf0_2_iff ..).mp hf₀).1).1.mono fun _ h ↦ h.1)
    ((isSpectralDensityOnIcc_iff.mp hp₀.1).1.mono fun _ h ↦ h.1) hp₀U hw hOpt_opt hOpt_mem hadm
    hopt0 hiF hiP (fun f hf ↦ traceIntegral_le_of_kktDf0_2 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun p hp ↦ traceIntegral_le_of_kktDVpU_2 hp₀ hp hkktP (hiP p hp) (hiP p₀ hp₀))).2
/-- **Theorem 4.4 ($k = 3$)**: cointegrated saddle point in
$\mathcal{D}_{f0}^3 \times \mathcal{D}_{Vp}^{U3}$. -/
theorem thm_minimax_D0_DVpU_coint_3 {p_m q_m c_f c_p : Fin T → ℝ} {γ₁ γ₂ : ℝ → Fin T → ℝ}
    (hf₀ : f₀ ∈ ClassDf0_3 d s μ p_m) (hp₀ : p₀ ∈ ClassDVpU_3 d s μ V U q_m)
    (hOpt_opt : ∀ f ∈ ClassDf0_3 d s μ p_m, ∀ p ∈ ClassDVpU_3 d s μ V U q_m,
      IsOptimalSpectralChar d s μ a f (cointRescaledNoise d s α f p) (hOpt f p))
    (hOpt_mem : hOpt f₀ p₀ ∈
      CointAdmissibleSpectralChars d s μ α (ClassDf0_3 d s μ p_m) (ClassDVpU_3 d s μ V U q_m))
    (hadm : classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a ∈
      CointAdmissibleSpectralChars d s μ α (ClassDf0_3 d s μ p_m) (ClassDVpU_3 d s μ V U q_m))
    (hiF : ∀ f ∈ ClassDf0_3 d s μ p_m, IntervalIntegrable (fun lam ↦ (weightMatFCoint d s μ a α f₀
      p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiP : ∀ p ∈ ClassDVpU_3 d s μ V U q_m, IntervalIntegrable (fun lam ↦
      (weightMatPCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_3 d s μ
      (weightMatFCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) f₀ c_f)
    (hkktP : IsKktDVpU_3 d s μ V U
      (weightMatPCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) p₀ c_p γ₁ γ₂) :
    let h₀ := classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a
    IsCointSaddlePoint d s μ a α (ClassDf0_3 d s μ p_m) (ClassDVpU_3 d s μ V U q_m) h₀ f₀ p₀ ∧
    IsCointLeastFavorable d s μ a α (ClassDf0_3 d s μ p_m) (ClassDVpU_3 d s μ V U q_m) hOpt f₀ p₀ ∧
    IsCointMinimaxRobust d s μ a α (ClassDf0_3 d s μ p_m) (ClassDVpU_3 d s μ V U q_m) h₀ :=
  (thm_minimax_D0_DVpU_coint_core hα hf₀ hp₀ ha
    ((isSpectralDensityOnIcc_iff.mp ((mem_classDf0_3_iff ..).mp hf₀).1).1.mono fun _ h ↦ h.1)
    ((isSpectralDensityOnIcc_iff.mp hp₀.1).1.mono fun _ h ↦ h.1) hp₀U hw hOpt_opt hOpt_mem hadm
    hopt0 hiF hiP (fun f hf ↦ traceIntegral_le_of_kktDf0_3 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun p hp ↦ traceIntegral_le_of_kktDVpU_3 hp₀ hp hkktP (hiP p hp) (hiP p₀ hp₀))).2
/-- **Theorem 4.4 ($k = 4$)**: cointegrated saddle point in
$\mathcal{D}_{f0}^4 \times \mathcal{D}_{Vp}^{U4}$. -/
theorem thm_minimax_D0_DVpU_coint_4 {B₁ B₂ : Mat T} {p_m q_m c_f c_p : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDf0_4 d s μ B₁ p_m) (hp₀ : p₀ ∈ ClassDVpU_4 d s μ V U B₂ q_m)
    (hOpt_opt : ∀ f ∈ ClassDf0_4 d s μ B₁ p_m, ∀ p ∈ ClassDVpU_4 d s μ V U B₂ q_m,
      IsOptimalSpectralChar d s μ a f (cointRescaledNoise d s α f p) (hOpt f p))
    (hOpt_mem : hOpt f₀ p₀ ∈
      CointAdmissibleSpectralChars d s μ α (ClassDf0_4 d s μ B₁ p_m) (ClassDVpU_4 d s μ V U B₂ q_m))
    (hadm : classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a ∈
      CointAdmissibleSpectralChars d s μ α (ClassDf0_4 d s μ B₁ p_m) (ClassDVpU_4 d s μ V U B₂ q_m))
    (hiF : ∀ f ∈ ClassDf0_4 d s μ B₁ p_m, IntervalIntegrable (fun lam ↦ (weightMatFCoint d s μ a α
      f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiP : ∀ p ∈ ClassDVpU_4 d s μ V U B₂ q_m, IntervalIntegrable (fun lam ↦
      (weightMatPCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : IsKktDf0_4 d s μ B₁
      (weightMatFCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) f₀ c_f)
    (hkktP : IsKktDVpU_4 d s μ V U B₂
      (weightMatPCoint d s μ a α f₀ p₀ (cointClassicalC0 d s μ α f₀ p₀ θ₀ a)) p₀ c_p γ₁ γ₂) :
    let h₀ := classicalSpectralChar d s μ f₀ (cointRescaledNoise d s α f₀ p₀) θ₀ a
    IsCointSaddlePoint d s μ a α
      (ClassDf0_4 d s μ B₁ p_m) (ClassDVpU_4 d s μ V U B₂ q_m) h₀ f₀ p₀ ∧
    IsCointLeastFavorable d s μ a α
      (ClassDf0_4 d s μ B₁ p_m) (ClassDVpU_4 d s μ V U B₂ q_m) hOpt f₀ p₀ ∧
    IsCointMinimaxRobust d s μ a α
      (ClassDf0_4 d s μ B₁ p_m) (ClassDVpU_4 d s μ V U B₂ q_m) h₀ :=
  (thm_minimax_D0_DVpU_coint_core hα hf₀ hp₀ ha
    ((isSpectralDensityOnIcc_iff.mp ((mem_classDf0_4_iff ..).mp hf₀).1).1.mono fun _ h ↦ h.1)
    ((isSpectralDensityOnIcc_iff.mp hp₀.1).1.mono fun _ h ↦ h.1) hp₀U hw hOpt_opt hOpt_mem hadm
    hopt0 hiF hiP (fun f hf ↦ traceIntegral_le_of_kktDf0_4 hf₀ hf hkktF (hiF f hf) (hiF f₀ hf₀))
    (fun p hp ↦ traceIntegral_le_of_kktDVpU_4 hp₀ hp hkktP (hiP p hp) (hiP p₀ hp₀))).2
end Theorem44Classes
end Theorem44

/-! ### Section 4: Erratum 3 — Rank Obstruction for Matrix Equalities ($T \ge 2$) -/

section Erratum3Counterexamples

/-- Every $2 \times 2$ rank-one outer product $v v^*$ has determinant $0$. -/
theorem det_vecMulVec_fin_two (v : Fin 2 → ℂ) : (Matrix.vecMulVec v (star v)).det = 0 := by
  rw [Matrix.det_fin_two]; simp only [Matrix.vecMulVec_apply, Pi.star_apply]; ring
/-- General $T = 2$ rank obstruction: no outer product $v v^*$ equals $(w p_0) M (w p_0)$ whenever
$w \neq 0$ and both $p_0$ and $M$ are invertible. -/
theorem vecMulVec_ne_sandwich_fin_two {p₀ M : Mat 2} {w : ℝ} (hp : IsUnit p₀.det)
    (hM : IsUnit M.det) (hw : w ≠ 0) (v : Fin 2 → ℂ) :
    Matrix.vecMulVec v (star v) ≠ ((w : ℂ) • p₀) * M * ((w : ℂ) • p₀) := by
  intro heq; have hdet := congrArg Matrix.det heq
  rw [det_vecMulVec_fin_two, Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
    at hdet
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hwC) (isUnit_iff_ne_zero.mp hp))
    (isUnit_iff_ne_zero.mp hM)) (mul_ne_zero (pow_ne_zero 2 hwC) (isUnit_iff_ne_zero.mp hp))
    hdet.symm
/-- **Erratum 3 counterexample (`eq_4_2f`, L2395)**: at $T = 2$ with $p^0(\lambda) = I_2$,
$w > 0$, and $\alpha_f \neq 0$, no vector $v$ satisfies $v v^* = \alpha_f^2 (w I_2)^2$. -/
theorem counterexample_eq_4_2f_rank {α_f : ℂ} {w : ℝ} (hα : α_f ≠ 0) (hw : 0 < w)
    (v : Fin 2 → ℂ) : Matrix.vecMulVec v (star v) ≠
      (α_f ^ 2 : ℂ) • ((w : ℂ) • (1 : Mat 2)) ^ 2 := by
  have hM : IsUnit ((α_f ^ 2 : ℂ) • (1 : Mat 2)).det := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (pow_ne_zero 2 hα))
  rw [show (α_f ^ 2 : ℂ) • ((w : ℂ) • (1 : Mat 2)) ^ 2 =
      ((w : ℂ) • (1 : Mat 2)) * ((α_f ^ 2 : ℂ) • 1) * ((w : ℂ) • (1 : Mat 2)) by
    simp only [sq, Matrix.mul_smul, Matrix.mul_one, smul_smul]; congr 1; ring]
  exact vecMulVec_ne_sandwich_fin_two (by simp) hM hw.ne' v
/-- **Erratum 3 counterexample (`eq_4_3f`, L2431)**: at $T = 2$ with positive diagonal multipliers,
$p^0 = I_2$, and $w > 0$, the printed matrix equality has no solution. -/
theorem counterexample_eq_4_3f_rank {α_fk : Fin 2 → ℝ} {w : ℝ} (hα : ∀ k, α_fk k ≠ 0) (hw : 0 < w)
    (v : Fin 2 → ℂ) : let wp₀ := (w : ℂ) • (1 : Mat 2)
    Matrix.vecMulVec v (star v) ≠ wp₀ * Matrix.diagonal (fun k ↦ ((α_fk k ^ 2 : ℝ) : ℂ)) * wp₀ := by
  have hM : IsUnit (Matrix.diagonal fun k : Fin 2 ↦ ((α_fk k ^ 2 : ℝ) : ℂ)).det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr <| mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hα 0)))
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hα 1)))
  exact vecMulVec_ne_sandwich_fin_two (by simp) hM hw.ne' v
/-- **Erratum 3 counterexample (`eq_4_4f`, L2473)**: at $T = 2$ with positive-definite $B_1$,
$\alpha_f \neq 0$, $p^0 = I_2$, and $w > 0$, the printed matrix equality has no solution. -/
theorem counterexample_eq_4_4f_rank {B₁ : Mat 2} {α_f w : ℝ} (hB : B₁.PosDef) (hα : α_f ≠ 0)
    (hw : 0 < w) (v : Fin 2 → ℂ) : let wp₀ := (w : ℂ) • (1 : Mat 2)
    Matrix.vecMulVec v (star v) ≠ ((α_f ^ 2 : ℝ) : ℂ) • (wp₀ * B₁ᵀ * wp₀) := by
  have hM : IsUnit (((α_f ^ 2 : ℝ) : ℂ) • B₁ᵀ).det := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose]
    exact (isUnit_iff_ne_zero.mpr
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hα)))).mul
      (by simpa using hB.isUnit.map Matrix.detMonoidHom)
  dsimp only
  rw [show ((α_f ^ 2 : ℝ) : ℂ) •
      (((w : ℂ) • (1 : Mat 2)) * B₁ᵀ * ((w : ℂ) • (1 : Mat 2))) =
      ((w : ℂ) • (1 : Mat 2)) * (((α_f ^ 2 : ℝ) : ℂ) • B₁ᵀ) * ((w : ℂ) • (1 : Mat 2)) by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring]
  exact vecMulVec_ne_sandwich_fin_two (by simp) hM hw.ne' v
/-- **Erratum 3 counterexample (`eq_4_2f_fact`, L2570)**: at $T = 2$ with invertible $\Theta$,
$\alpha_f \neq 0$, and $w > 0$, the factorized matrix equality has no solution. -/
theorem counterexample_eq_4_2f_fact_rank {Θ : Mat 2} {α_f w : ℝ} (hΘ : IsUnit Θ.det)
    (hα : α_f ≠ 0) (hw : 0 < w) (v : Fin 2 → ℂ) :
    Matrix.vecMulVec v (star v) ≠ ((α_f ^ 2 : ℝ) : ℂ) • ((w : ℂ) • (Θᵀ * Θ.map star)) := by
  intro heq; have hdet := congrArg Matrix.det heq
  rw [det_vecMulVec_fin_two, smul_smul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    Matrix.det_transpose, show (Θ.map star).det = starRingEnd ℂ Θ.det from
      (RingHom.map_det (starRingEnd ℂ) Θ).symm] at hdet
  have hΘ0 : Θ.det ≠ 0 := isUnit_iff_ne_zero.mp hΘ
  exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hα))
    (Complex.ofReal_ne_zero.mpr hw.ne'))) (mul_ne_zero hΘ0 ((map_ne_zero _).mpr hΘ0)) hdet.symm
/-- **Erratum 3 counterexample (`eq_4_2g_coint`, L2769)**: at $T = 2$ in the strip interior, with
$p^0 = I_2$, $\beta \neq 0$, $w > 0$, the cointegrated equation has no solution. -/
theorem counterexample_eq_4_2g_coint_rank {β w : ℝ} (hβ : β ≠ 0) (hw : 0 < w) (v : Fin 2 → ℂ) :
    Matrix.vecMulVec v (star v) ≠ ((β ^ 2 : ℝ) : ℂ) • ((w : ℂ) • (1 : Mat 2)) ^ 2 := by
  simpa using counterexample_eq_4_2f_rank (Complex.ofReal_ne_zero.mpr hβ) hw v
/-- Concrete genuine-carrier Erratum 3 instantiation at $r = 1, T = 2, d = s = \mu = ![1]$ with
strictly positive-definite $f^0 = g^0 = I_2$ evaluated at $\lambda = \pi / 2$. -/
theorem counterexample_eq_4_2f_genuine_gm {α_f : ℝ} (hα : α_f ≠ 0) (v : Fin 2 → ℂ) :
    let d : Fin 1 → ℕ := ![1]
    let f₀ : ℝ → Mat 2 := fun _ ↦ 1
    let g₀ : ℝ → Mat 2 := fun _ ↦ 1
    let lam : ℝ := Real.pi / 2
    let wp₀ := (wGM d d d lam : ℂ) • combinedSpectralDensity d d f₀ g₀ lam
    (combinedSpectralDensity d d f₀ g₀ lam).PosDef ∧ 0 < wGM d d d lam ∧
      Matrix.vecMulVec v (star v) ≠ ((α_f ^ 2 : ℝ) : ℂ) • (wp₀ ^ 2) := by
  intro d f₀ g₀ lam wp₀
  have hβ_ne : gmBeta d d lam ≠ 0 := by
    rw [show gmBeta d d lam = Complex.I * (lam : ℂ) by simp [gmBeta_def, d]]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  have hχ_ne : gmFreqChar d d (fun j ↦ (d j : ℤ)) lam ≠ 0 := by
    rw [show gmFreqChar d d (fun j ↦ (d j : ℤ)) lam = 1 + Complex.I by
      rw [gmFreqChar_def, Fin.prod_univ_one]
      simp only [d, Matrix.cons_val_zero, Nat.cast_one, Int.cast_one, mul_one, pow_one,
        show -Complex.I * (lam : ℂ) =
          (-(Real.pi / 2) : ℝ) * Complex.I by dsimp [lam]; push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp]
    intro h0; have := congrArg Complex.re h0; simp at this
  have hw_pos : 0 < wGM d d d lam := by
    rw [wGM, gmSpectralWeight_def]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hχ_ne)) (sq_pos_of_pos (norm_pos_iff.mpr hβ_ne))
  have hp_pd : (combinedSpectralDensity d d f₀ g₀ lam).PosDef := by
    rw [show combinedSpectralDensity d d f₀ g₀ lam =
        ((1 + ‖gmBeta d d lam‖ ^ 2 : ℝ) : ℂ) • (1 : Mat 2) by
      rw [combinedSpectralDensity_apply]; dsimp only [f₀, g₀]
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul], Complex.coe_smul]
    exact Matrix.PosDef.one.smul (by positivity)
  refine ⟨hp_pd, hw_pos, ?_⟩
  have hM : IsUnit (((α_f ^ 2 : ℝ) : ℂ) • (1 : Mat 2)).det := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hα)))
  rw [show ((α_f ^ 2 : ℝ) : ℂ) • (wp₀ ^ 2) = wp₀ * (((α_f ^ 2 : ℝ) : ℂ) • 1) * wp₀ by
    rw [Matrix.mul_smul (M := wp₀), Matrix.mul_one, Matrix.smul_mul, ← sq]]
  exact vecMulVec_ne_sandwich_fin_two (by simpa using hp_pd.isUnit.map Matrix.detMonoidHom) hM
    hw_pos.ne' v
end Erratum3Counterexamples

end Papers.arxiv_2511_04905
