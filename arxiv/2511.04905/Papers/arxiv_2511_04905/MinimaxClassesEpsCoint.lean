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

public import Papers.arxiv_2511_04905.MinimaxClassesEps

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Theorems 4.5--4.8 and Exact $T = 1$ Euler--Lagrange Bridges

Completes Subsections 4.3 and 4.4 of Luz and Moklyachuk (`arXiv:2511.04905`, lines 2928--3452):
- Section 1: Exact $T = 1$ Euler--Lagrange bridge lemmas showing that the paper's scalar equations
  `eq_5_1f`--`eq_5_4c`, `eq_5_1f_fact`--`eq_5_4c_fact`, and `eq_5_1f_coint`--`eq_5_4c_coint`
  (correcting the swapped $\alpha$/$\alpha_f$ typo in `eq_5_3f_coint` L3370/3378 and using the
  exact $\alpha^{-2}$ cointegrated scaling) imply the PSD-cone KKT conditions of
  `Papers.«arxiv-2511.04905».MinimaxClassesEps`.
- Section 2: Theorems 4.5, 4.6, 4.7, and 4.8 for all four classes $k = 1, 2, 3, 4$ via
  `TauCeti.subdifferential`, `IsSaddlePoint`, `IsLeastFavorable`, and `IsMinimaxRobust`.
  (Intended-domain non-vacuity witnesses live in `Papers.«arxiv-2511.04905».MinimaxWitnesses`.)
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Exact $T = 1$ Euler--Lagrange Bridges (Subsections 4.3 & 4.4) -/

section ScalarEulerLagrange
variable {r : ℕ}
/-- Sign-alignment identity: if $\gamma = \mathrm{sign}(x)$ whenever $x \neq 0$, then
$\gamma x = |x|$ (L2959, L3000, L3045, L3322, L3360, L3401). -/
theorem sign_align_of_eq_sign {x g : ℝ} (h : x ≠ 0 →
    g = if 0 < x then 1 else -1) : g * x = |x| := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [h hx]; split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hx)]
/-- Complex phase-alignment identity: if $\gamma = z / |z|$ whenever $z \neq 0$, then
$\mathrm{Re}(\overline{\gamma}\, z) = |z|$ (L3085, L3234, L3438). -/
theorem complex_unit_align_of_eq_div {z w : ℂ} (h : z ≠ 0 → w = z / (‖z‖ : ℂ)) :
    (star w * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [h hz, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.conj_mul', sq, mul_div_cancel_right₀ _
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), Complex.ofReal_re]
private lemma mat1_herm_entry {A : Matrix (Fin 1) (Fin 1) ℂ} (hA : A.IsHermitian) :
    A 0 0 = ((A 0 0).re : ℂ) := by
  have h0 : star (A 0 0) = A 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA 0) 0
  exact (Complex.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using h0)).symm
private lemma mat1_inv_entry {A : Matrix (Fin 1) (Fin 1) ℂ} (hA : A 0 0 ≠ 0) : A⁻¹ 0 0 =
    (A 0 0)⁻¹ :=
  by have hu : IsUnit A.det := by simpa [Matrix.det_fin_one] using isUnit_iff_ne_zero.mpr hA
     have hmul : (A * A⁻¹) 0 0 = 1 := by rw [Matrix.mul_nonsing_inv A hu]; rfl
     simp only [Matrix.mul_apply, Fin.sum_univ_one] at hmul; exact eq_inv_of_mul_eq_one_right hmul
private lemma mat1_inv_herm_entry {A : Matrix (Fin 1) (Fin 1) ℂ} (hH : A.IsHermitian)
    (hne : (A 0 0).re ≠ 0) : A⁻¹ 0 0 = (((A 0 0).re : ℝ) : ℂ)⁻¹ := by
  have hC := mat1_herm_entry hH
  rw [mat1_inv_entry (hC ▸ Complex.ofReal_ne_zero.mpr hne)]; exact congrArg Inv.inv hC
private lemma mat1_eq_zero_of_entry {A : Matrix (Fin 1) (Fin 1) ℂ} (h : A 0 0 = 0) : A = 0 := by
  ext i j; fin_cases i; fin_cases j; exact h
private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
private lemma mat1_smul_sub_eq_zero {u c : ℝ} {B W : Matrix (Fin 1) (Fin 1) ℂ} (hBH : B.IsHermitian)
    {wR : ℝ} (hW : W 0 0 = (wR : ℂ)) (heq : u * c * (B 0 0).re = wR) :
    (u : ℂ) • ((c : ℂ) • B) - W = 0 := by
  refine mat1_eq_zero_of_entry ?_; have hB := mat1_herm_entry hBH
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hW]
  rw [hB, sub_eq_zero, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, heq]
private lemma weightMatF_entry_one {d s μ : Fin r → ℕ} {a : ℕ → Fin 1 → ℂ}
    {f₀ g₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {C₀ : ℝ → Fin 1 → ℂ} {lam : ℝ}
    (hpH : (combinedSpectralDensity d s f₀ g₀ lam).IsHermitian)
    (hp_ne : (combinedSpectralDensity d s f₀ g₀ lam 0 0).re ≠ 0) :
    weightMatF d s μ a f₀ g₀ C₀ lam 0 0 =
      (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) *
        (‖vecCf0 d s μ a g₀ C₀ lam 0‖ ^ 2 /
          (combinedSpectralDensity d s f₀ g₀ lam 0 0).re ^ 2) : ℝ) : ℂ) := by
  rw [weightMatF_def]; dsimp only
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, mat1_inv_herm_entry hpH hp_ne, star_mul_self_eq_norm_sq]
  push_cast; ring
private lemma weightMatG_entry_one {d s μ : Fin r → ℕ} {a : ℕ → Fin 1 → ℂ}
    {f₀ g₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {C₀ : ℝ → Fin 1 → ℂ} {lam : ℝ}
    (hpH : (combinedSpectralDensity d s f₀ g₀ lam).IsHermitian)
    (hp_ne : (combinedSpectralDensity d s f₀ g₀ lam 0 0).re ≠ 0) :
    weightMatG d s μ a f₀ g₀ C₀ lam 0 0 =
      ((((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) ^ 2) *
        (‖vecCg0 d s μ a f₀ C₀ lam 0‖ ^ 2 /
          (combinedSpectralDensity d s f₀ g₀ lam 0 0).re ^ 2) : ℝ) : ℂ) := by
  rw [weightMatG_def]; dsimp only
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, mat1_inv_herm_entry hpH hp_ne, star_mul_self_eq_norm_sq]
  push_cast; ring
/-- Exact $T = 1$ bridge from `(eq_5_3f)` (L3004--3021) to `SatisfiesKKTDfEps_3`. -/
theorem satisfiesKKTDfEps_3_of_eq_5_3f {d s μ : Fin r → ℕ} {ε αf : ℝ}
    {B₁ : Matrix (Fin 1) (Fin 1) ℂ} {a : ℕ → Fin 1 → ℂ}
    {f₁ f₀ g₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {C₀ : ℝ → Fin 1 → ℂ} {γ₁ : ℝ → ℝ}
    (hB₁H : B₁.IsHermitian)
    (hpH : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (combinedSpectralDensity d s f₀ g₀ lam).IsHermitian ∧
      (combinedSpectralDensity d s f₀ g₀ lam 0 0).re ≠ 0)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ lam ≤ 0)
    (hγ_cs : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₁ lam * ((B₁ * f₀ lam).trace.re - (1 - ε) * (B₁ * f₁ lam).trace.re) = 0)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖vecCf0 d s μ a g₀ C₀ lam 0‖ ^ 2 = (αf ^ 2 + γ₁ lam) * (B₁ 0 0).re *
        (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
          (combinedSpectralDensity d s f₀ g₀ lam 0 0).re) ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
      γ₁ lam * ((1 - ε) * (B₁ * f₁ lam).trace.re)) volume (-Real.pi) Real.pi) :
    SatisfiesKKTDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ (weightMatF d s μ a f₀ g₀ C₀) f₀ αf γ₁ := by
  have hzero : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) •
        (((αf ^ 2 + γ₁ lam : ℝ) : ℂ) • B₁) - weightMatF d s μ a f₀ g₀ C₀ lam = 0 := by
    filter_upwards [hpH, hw, heq] with lam ⟨hH, hne⟩ ⟨hχ, hβ⟩ hcf
    refine mat1_smul_sub_eq_zero hB₁H (weightMatF_entry_one hH hne) ?_
    have hχ2 : ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hχ)
    have hβ2 : ‖gmBeta d s lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
    rw [hcf, gmSpectralWeight_def]; field_simp [hne, hχ2, hβ2]
  exact (satisfiesKKTDfEps_3_iff ..).mpr ⟨hγ_le, hγ_cs,
    hzero.mono fun _ h ↦ h.symm ▸ Matrix.PosSemidef.zero,
    hzero.mono fun _ h ↦ by rw [h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re], hint⟩
/-- Exact $T = 1$ bridge from `(eq_5_1f)` (L2933--2943) to `SatisfiesKKTDfEps_1`. -/
theorem satisfiesKKTDfEps_1_of_eq_5_1f {d s μ : Fin r → ℕ} {ε αf : ℝ} {a : ℕ → Fin 1 → ℂ}
    {f₁ f₀ g₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {C₀ : ℝ → Fin 1 → ℂ} {γ₁ : ℝ → ℝ}
    (hpH : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (combinedSpectralDensity d s f₀ g₀ lam).IsHermitian ∧
      (combinedSpectralDensity d s f₀ g₀ lam 0 0).re ≠ 0)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ lam ≤ 0)
    (hγ_cs : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₁ lam * ((f₀ lam).trace.re - (1 - ε) * (f₁ lam).trace.re) = 0)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖vecCf0 d s μ a g₀ C₀ lam 0‖ ^ 2 = (αf ^ 2 + γ₁ lam) *
        (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
          (combinedSpectralDensity d s f₀ g₀ lam 0 0).re) ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
      γ₁ lam * ((1 - ε) * (f₁ lam).trace.re)) volume (-Real.pi) Real.pi) :
    SatisfiesKKTDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ (weightMatF d s μ a f₀ g₀ C₀) f₀ αf γ₁ := by
  have h3 := satisfiesKKTDfEps_3_of_eq_5_3f (B₁ := 1) Matrix.isHermitian_one hpH hw hγ_le
    (by simpa using hγ_cs) (by simpa using heq) (by simpa using hint)
  rw [satisfiesKKTDfEps_3_iff] at h3; rw [satisfiesKKTDfEps_1_iff]; simpa using h3
/-- Exact $T = 1$ bridge from `(eq_5_3g)`--`(eq_5_3c)` (L3022--3045) to
`SatisfiesKKTWeightedL1_3`. -/
theorem satisfiesKKTWeightedL1_3_of_eq_5_3g {d s μ : Fin r → ℕ} {δ β : ℝ}
    {B₂ : Matrix (Fin 1) (Fin 1) ℂ} {a : ℕ → Fin 1 → ℂ}
    {g₁ f₀ g₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {C₀ : ℝ → Fin 1 → ℂ} {γ₂ : ℝ → ℝ}
    (hB₂H : B₂.IsHermitian)
    (hpH : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (combinedSpectralDensity d s f₀ g₀ lam).IsHermitian ∧
      (combinedSpectralDensity d s f₀ g₀ lam 0 0).re ≠ 0)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ lam| ≤ 1)
    (hγ_al : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₂ lam * (B₂ * (g₀ lam - g₁ lam)).trace.re = |(B₂ * (g₀ lam - g₁ lam)).trace.re|)
    (hsat : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      |(B₂ * (g₀ lam - g₁ lam)).trace.re| = δ)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖vecCg0 d s μ a f₀ C₀ lam 0‖ ^ 2 = β ^ 2 * γ₂ lam * (B₂ 0 0).re *
        (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
          (combinedSpectralDensity d s f₀ g₀ lam 0 0).re) ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ (β ^ 2 * γ₂ lam) * (B₂ * g₁ lam).trace.re)
      volume (-Real.pi) Real.pi) :
    SatisfiesKKTWeightedL1_3 (fun _ ↦ 1) B₂ g₁ (weightMatG d s μ a f₀ g₀ C₀) g₀ δ β γ₂ := by
  have hzero : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ((1 : ℝ) : ℂ) • (((β ^ 2 * γ₂ lam : ℝ) : ℂ) • B₂) - weightMatG d s μ a f₀ g₀ C₀ lam = 0 := by
    filter_upwards [hpH, hw, heq] with lam ⟨hH, hne⟩ ⟨hχ, hβ⟩ hcg
    refine mat1_smul_sub_eq_zero hB₂H (weightMatG_entry_one hH hne) ?_
    have hχ2 : ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hχ)
    have hβ2 : ‖gmBeta d s lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
    rw [hcg, gmSpectralWeight_def]; field_simp [hne, hχ2, hβ2]
  exact (satisfiesKKTWeightedL1_3_iff ..).mpr ⟨hγ_le, hγ_al, by simpa using hsat,
    hzero.mono fun _ h ↦ h.symm ▸ Matrix.PosSemidef.zero,
    hzero.mono fun _ h ↦ by rw [h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re],
    by simpa using hint⟩
/-- Exact $T = 1$ bridge from `(eq_5_1g)`--`(eq_5_1c)` (L2944--2959) to
`SatisfiesKKTWeightedL1_1`. -/
theorem satisfiesKKTWeightedL1_1_of_eq_5_1g {d s μ : Fin r → ℕ} {δ β : ℝ} {a : ℕ → Fin 1 → ℂ}
    {g₁ f₀ g₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {C₀ : ℝ → Fin 1 → ℂ} {γ₂ : ℝ → ℝ}
    (hpH : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (combinedSpectralDensity d s f₀ g₀ lam).IsHermitian ∧
      (combinedSpectralDensity d s f₀ g₀ lam 0 0).re ≠ 0)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ lam| ≤ 1)
    (hγ_al : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₂ lam * (g₀ lam - g₁ lam).trace.re = |(g₀ lam - g₁ lam).trace.re|)
    (hsat : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, |(g₀ lam - g₁ lam).trace.re| = δ)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖vecCg0 d s μ a f₀ C₀ lam 0‖ ^ 2 = β ^ 2 * γ₂ lam *
        (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
          (combinedSpectralDensity d s f₀ g₀ lam 0 0).re) ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ (β ^ 2 * γ₂ lam) * (g₁ lam).trace.re)
      volume (-Real.pi) Real.pi) :
    SatisfiesKKTWeightedL1_1 (fun _ ↦ 1) g₁ (weightMatG d s μ a f₀ g₀ C₀) g₀ δ β γ₂ := by
  have h3 := satisfiesKKTWeightedL1_3_of_eq_5_3g (B₂ := 1) Matrix.isHermitian_one hpH hw hγ_le
    (by simpa using hγ_al) (by simpa using hsat) (by simpa using heq) (by simpa using hint)
  rw [satisfiesKKTWeightedL1_3_iff] at h3; rw [satisfiesKKTWeightedL1_1_iff]; simpa using h3
private lemma psi_norm_sq_eq_inv_theta_one {ψ₀ θ₀ : ℕ → Matrix (Fin 1) (Fin 1) ℂ}
    (htwo : IsTwoSidedInverseFactor ψ₀ θ₀) (lam : ℝ) :
    causalMatrixSeries θ₀ lam 0 0 ≠ 0 ∧
      star (causalMatrixSeries ψ₀ lam 0 0) * causalMatrixSeries ψ₀ lam 0 0 =
        (((‖causalMatrixSeries θ₀ lam 0 0‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hmul : causalMatrixSeries ψ₀ lam 0 0 * causalMatrixSeries θ₀ lam 0 0 = 1 := by
    have h1 := congrFun (congrFun
      ((isLeftInverseFactor_iff.mp (isTwoSidedInverseFactor_iff.mp htwo).1) lam) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using h1
  refine ⟨right_ne_zero_of_mul_eq_one hmul, ?_⟩
  rw [eq_inv_of_mul_eq_one_left hmul, star_mul_self_eq_norm_sq, norm_inv, inv_pow]
/-- Exact $T = q = 1$ bridge from `(eq_5_3f_fact)` (L3170--3182) to `SatisfiesKKTDfEps_3`. -/
theorem satisfiesKKTDfEps_3_of_eq_5_3f_fact {q' : ℕ} {d s μ : Fin r → ℕ} {ε αf : ℝ}
    {B₁ : Matrix (Fin 1) (Fin 1) ℂ} {ψ₀ θ₀ : ℕ → Matrix (Fin 1) (Fin 1) ℂ}
    {φ₀ : ℕ → Matrix (Fin 1) (Fin q') ℂ} {a : ℕ → Fin 1 → ℂ}
    {f₁ f₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {γ₁ : ℝ → ℝ}
    (hB₁H : B₁.IsHermitian) (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ lam ≤ 0)
    (hγ_cs : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₁ lam * ((B₁ * f₀ lam).trace.re - (1 - ε) * (B₁ * f₁ lam).trace.re) = 0)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖vecRf0 d s μ ψ₀ θ₀ φ₀ a lam 0‖ ^ 2 =
        (αf ^ 2 + γ₁ lam) * (B₁ 0 0).re * ‖causalMatrixSeries θ₀ lam 0 0‖ ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
      γ₁ lam * ((1 - ε) * (B₁ * f₁ lam).trace.re)) volume (-Real.pi) Real.pi) :
    SatisfiesKKTDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ αf γ₁ := by
  have hzero : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) •
        (((αf ^ 2 + γ₁ lam : ℝ) : ℂ) • B₁) - weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam = 0 := by
    filter_upwards [heq] with lam hrf
    obtain ⟨hθ_ne, hψsq⟩ := psi_norm_sq_eq_inv_theta_one htwo lam
    have hW : weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam 0 0 =
        ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * (‖vecRf0 d s μ ψ₀ θ₀ φ₀ a lam 0‖ ^ 2 /
          ‖causalMatrixSeries θ₀ lam 0 0‖ ^ 2) : ℝ) : ℂ) := by
      rw [weightMatFFact_def]; dsimp only
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
      rw [show star (causalMatrixSeries ψ₀ lam 0 0) * (star (vecRf0 d s μ ψ₀ θ₀ φ₀ a lam 0) *
            vecRf0 d s μ ψ₀ θ₀ φ₀ a lam 0) * causalMatrixSeries ψ₀ lam 0 0 =
          (star (causalMatrixSeries ψ₀ lam 0 0) * causalMatrixSeries ψ₀ lam 0 0) *
          (star (vecRf0 d s μ ψ₀ θ₀ φ₀ a lam 0) * vecRf0 d s μ ψ₀ θ₀ φ₀ a lam 0) by ring,
        hψsq, star_mul_self_eq_norm_sq]; push_cast; ring
    refine mat1_smul_sub_eq_zero hB₁H hW ?_
    have hθ2 : ‖causalMatrixSeries θ₀ lam 0 0‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hθ_ne)
    rw [hrf]; field_simp [hθ2]
  exact (satisfiesKKTDfEps_3_iff ..).mpr ⟨hγ_le, hγ_cs,
    hzero.mono fun _ h ↦ h.symm ▸ Matrix.PosSemidef.zero,
    hzero.mono fun _ h ↦ by rw [h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re], hint⟩
/-- Exact $T = q = 1$ bridge from `(eq_5_1f_fact)` (L3107--3117) to `SatisfiesKKTDfEps_1`. -/
theorem satisfiesKKTDfEps_1_of_eq_5_1f_fact {q' : ℕ} {d s μ : Fin r → ℕ} {ε αf : ℝ}
    {ψ₀ θ₀ : ℕ → Matrix (Fin 1) (Fin 1) ℂ} {φ₀ : ℕ → Matrix (Fin 1) (Fin q') ℂ}
    {a : ℕ → Fin 1 → ℂ} {f₁ f₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {γ₁ : ℝ → ℝ}
    (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ lam ≤ 0)
    (hγ_cs : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₁ lam * ((f₀ lam).trace.re - (1 - ε) * (f₁ lam).trace.re) = 0)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖vecRf0 d s μ ψ₀ θ₀ φ₀ a lam 0‖ ^ 2 =
        (αf ^ 2 + γ₁ lam) * ‖causalMatrixSeries θ₀ lam 0 0‖ ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
      γ₁ lam * ((1 - ε) * (f₁ lam).trace.re)) volume (-Real.pi) Real.pi) :
    SatisfiesKKTDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ αf γ₁ := by
  have h3 := satisfiesKKTDfEps_3_of_eq_5_3f_fact (B₁ := 1) Matrix.isHermitian_one htwo hγ_le
    (by simpa using hγ_cs) (by simpa using heq) (by simpa using hint)
  rw [satisfiesKKTDfEps_3_iff] at h3; rw [satisfiesKKTDfEps_1_iff]; simpa using h3
/-- Exact $T = q = 1$ bridge from `(eq_5_3g_fact)`--`(eq_5_3c_fact)` (L3183--3202) to
`SatisfiesKKTWeightedL1_3`. -/
theorem satisfiesKKTWeightedL1_3_of_eq_5_3g_fact {q' : ℕ} {d s μ : Fin r → ℕ} {δ β : ℝ}
    {B₂ : Matrix (Fin 1) (Fin 1) ℂ} {ψ₀ θ₀ : ℕ → Matrix (Fin 1) (Fin 1) ℂ}
    {φ₀ : ℕ → Matrix (Fin 1) (Fin q') ℂ} {a : ℕ → Fin 1 → ℂ}
    {g₁ g₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {γ₂ : ℝ → ℝ}
    (hB₂H : B₂.IsHermitian) (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ lam| ≤ 1)
    (hγ_al : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₂ lam * (B₂ * (g₀ lam - g₁ lam)).trace.re = |(B₂ * (g₀ lam - g₁ lam)).trace.re|)
    (hsat : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      |(B₂ * (g₀ lam - g₁ lam)).trace.re| = δ)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖vecRg0 d s μ ψ₀ θ₀ φ₀ a lam 0‖ ^ 2 =
        β ^ 2 * γ₂ lam * (B₂ 0 0).re * ‖causalMatrixSeries θ₀ lam 0 0‖ ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ (β ^ 2 * γ₂ lam) * (B₂ * g₁ lam).trace.re)
      volume (-Real.pi) Real.pi) :
    SatisfiesKKTWeightedL1_3 (fun _ ↦ 1) B₂ g₁ (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀ δ β γ₂ := by
  have hzero : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ((1 : ℝ) : ℂ) • (((β ^ 2 * γ₂ lam : ℝ) : ℂ) • B₂) -
        weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam = 0 := by
    filter_upwards [heq] with lam hrg
    obtain ⟨hθ_ne, hψsq⟩ := psi_norm_sq_eq_inv_theta_one htwo lam
    have hW : weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam 0 0 =
        ((‖vecRg0 d s μ ψ₀ θ₀ φ₀ a lam 0‖ ^ 2 / ‖causalMatrixSeries θ₀ lam 0 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [weightMatGFact_def]; dsimp only
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
        Matrix.vecMulVec_apply, Pi.star_apply]
      rw [show star (causalMatrixSeries ψ₀ lam 0 0) * (star (vecRg0 d s μ ψ₀ θ₀ φ₀ a lam 0) *
            vecRg0 d s μ ψ₀ θ₀ φ₀ a lam 0) * causalMatrixSeries ψ₀ lam 0 0 =
          (star (causalMatrixSeries ψ₀ lam 0 0) * causalMatrixSeries ψ₀ lam 0 0) *
          (star (vecRg0 d s μ ψ₀ θ₀ φ₀ a lam 0) * vecRg0 d s μ ψ₀ θ₀ φ₀ a lam 0) by ring,
        hψsq, star_mul_self_eq_norm_sq]; push_cast; ring
    refine mat1_smul_sub_eq_zero hB₂H hW ?_
    have hθ2 : ‖causalMatrixSeries θ₀ lam 0 0‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hθ_ne)
    rw [hrg]; field_simp [hθ2]
  exact (satisfiesKKTWeightedL1_3_iff ..).mpr ⟨hγ_le, hγ_al, by simpa using hsat,
    hzero.mono fun _ h ↦ h.symm ▸ Matrix.PosSemidef.zero,
    hzero.mono fun _ h ↦ by rw [h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re],
    by simpa using hint⟩
/-- Exact $T = q = 1$ bridge from `(eq_5_1g_fact)`--`(eq_5_1c_fact)` (L3118--3133) to
`SatisfiesKKTWeightedL1_1`. -/
theorem satisfiesKKTWeightedL1_1_of_eq_5_1g_fact {q' : ℕ} {d s μ : Fin r → ℕ} {δ β : ℝ}
    {ψ₀ θ₀ : ℕ → Matrix (Fin 1) (Fin 1) ℂ} {φ₀ : ℕ → Matrix (Fin 1) (Fin q') ℂ}
    {a : ℕ → Fin 1 → ℂ} {g₁ g₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {γ₂ : ℝ → ℝ}
    (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ lam| ≤ 1)
    (hγ_al : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₂ lam * (g₀ lam - g₁ lam).trace.re = |(g₀ lam - g₁ lam).trace.re|)
    (hsat : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, |(g₀ lam - g₁ lam).trace.re| = δ)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖vecRg0 d s μ ψ₀ θ₀ φ₀ a lam 0‖ ^ 2 =
        β ^ 2 * γ₂ lam * ‖causalMatrixSeries θ₀ lam 0 0‖ ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ (β ^ 2 * γ₂ lam) * (g₁ lam).trace.re)
      volume (-Real.pi) Real.pi) :
    SatisfiesKKTWeightedL1_1 (fun _ ↦ 1) g₁ (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀ δ β γ₂ := by
  have h3 := satisfiesKKTWeightedL1_3_of_eq_5_3g_fact (B₂ := 1) Matrix.isHermitian_one htwo hγ_le
    (by simpa using hγ_al) (by simpa using hsat) (by simpa using heq) (by simpa using hint)
  rw [satisfiesKKTWeightedL1_3_iff] at h3; rw [satisfiesKKTWeightedL1_1_iff]; simpa using h3
/-- Exact $T = 1$ bridge from cointegrated `(eq_5_3f_coint)` (L3364--3382, repairing the swapped
$\alpha$/$\alpha_f$ typo and using exact $\alpha$-scaling) to `SatisfiesKKTDfEps_3`. -/
theorem satisfiesKKTDfEps_3_of_eq_5_3f_coint {d s μ : Fin r → ℕ} {ε α αf : ℝ}
    {B₁ : Matrix (Fin 1) (Fin 1) ℂ} {a : ℕ → Fin 1 → ℂ}
    {f₁ f₀ p₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {Cα₀ : ℝ → Fin 1 → ℂ} {γ₁ : ℝ → ℝ}
    (hB₁H : B₁.IsHermitian)
    (hpH : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (p₀ lam).IsHermitian ∧ (p₀ lam 0 0).re ≠ 0)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ lam ≤ 0)
    (hγ_cs : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₁ lam * ((B₁ * f₀ lam).trace.re - (1 - ε) * (B₁ * f₁ lam).trace.re) = 0)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam 0‖ ^ 2 - ‖vecCp0Alpha d s μ a α f₀ Cα₀ lam 0‖ ^ 2 =
        (αf ^ 2 + γ₁ lam) * (B₁ 0 0).re *
          (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * (p₀ lam 0 0).re) ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
      γ₁ lam * ((1 - ε) * (B₁ * f₁ lam).trace.re)) volume (-Real.pi) Real.pi) :
    SatisfiesKKTDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁
      (weightMatFCoint d s μ a α f₀ p₀ Cα₀) f₀ αf γ₁ := by
  have hzero : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) •
        (((αf ^ 2 + γ₁ lam : ℝ) : ℂ) • B₁) - weightMatFCoint d s μ a α f₀ p₀ Cα₀ lam = 0 := by
    filter_upwards [hpH, hw, heq] with lam ⟨hH, hne⟩ ⟨hχ, hβ⟩ hcf
    have hW : weightMatFCoint d s μ a α f₀ p₀ Cα₀ lam 0 0 =
        (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) *
          ((‖vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam 0‖ ^ 2 -
            ‖vecCp0Alpha d s μ a α f₀ Cα₀ lam 0‖ ^ 2) / (p₀ lam 0 0).re ^ 2) : ℝ) : ℂ) := by
      rw [weightMatFCoint_def]; dsimp only
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_one,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mat1_inv_herm_entry hH hne,
        star_mul_self_eq_norm_sq]; push_cast; ring
    refine mat1_smul_sub_eq_zero hB₁H hW ?_
    have hχ2 : ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hχ)
    have hβ2 : ‖gmBeta d s lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
    rw [hcf, gmSpectralWeight_def]; field_simp [hne, hχ2, hβ2]
  exact (satisfiesKKTDfEps_3_iff ..).mpr ⟨hγ_le, hγ_cs,
    hzero.mono fun _ h ↦ h.symm ▸ Matrix.PosSemidef.zero,
    hzero.mono fun _ h ↦ by rw [h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re], hint⟩
/-- Exact $T = 1$ bridge from `(eq_5_1f_coint)` (L3291--3305) to `SatisfiesKKTDfEps_1`. -/
theorem satisfiesKKTDfEps_1_of_eq_5_1f_coint {d s μ : Fin r → ℕ} {ε α αf : ℝ} {a : ℕ → Fin 1 → ℂ}
    {f₁ f₀ p₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {Cα₀ : ℝ → Fin 1 → ℂ} {γ₁ : ℝ → ℝ}
    (hpH : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (p₀ lam).IsHermitian ∧ (p₀ lam 0 0).re ≠ 0)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ lam ≤ 0)
    (hγ_cs : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₁ lam * ((f₀ lam).trace.re - (1 - ε) * (f₁ lam).trace.re) = 0)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖vecCf0Alpha d s μ a α f₀ p₀ Cα₀ lam 0‖ ^ 2 - ‖vecCp0Alpha d s μ a α f₀ Cα₀ lam 0‖ ^ 2 =
        (αf ^ 2 + γ₁ lam) *
          (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * (p₀ lam 0 0).re) ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
      γ₁ lam * ((1 - ε) * (f₁ lam).trace.re)) volume (-Real.pi) Real.pi) :
    SatisfiesKKTDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFCoint d s μ a α f₀ p₀ Cα₀) f₀ αf γ₁ := by
  have h3 := satisfiesKKTDfEps_3_of_eq_5_3f_coint (B₁ := 1) Matrix.isHermitian_one hpH hw hγ_le
    (by simpa using hγ_cs) (by simpa using heq) (by simpa using hint)
  rw [satisfiesKKTDfEps_3_iff] at h3; rw [satisfiesKKTDfEps_1_iff]; simpa using h3
/-- Exact $T = 1$ bridge from `(eq_5_3g_coint)`--`(eq_5_3c_coint)` (L3383--3401, exact
$\alpha^{-2}$ scaling, recovering the printed $\alpha = 1$ equation verbatim) to
`SatisfiesKKTWeightedL1_3`. -/
theorem satisfiesKKTWeightedL1_3_of_eq_5_3g_coint {d s μ : Fin r → ℕ} {α δ β : ℝ}
    {B₂ : Matrix (Fin 1) (Fin 1) ℂ} {a : ℕ → Fin 1 → ℂ}
    {p₁ f₀ p₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {Cα₀ : ℝ → Fin 1 → ℂ} {γ₂ : ℝ → ℝ}
    (hB₂H : B₂.IsHermitian)
    (hpH : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (p₀ lam).IsHermitian ∧ (p₀ lam 0 0).re ≠ 0)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ lam| ≤ 1)
    (hγ_al : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₂ lam * (B₂ * (p₀ lam - p₁ lam)).trace.re = |(B₂ * (p₀ lam - p₁ lam)).trace.re|)
    (hsat : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * |(B₂ * (p₀ lam - p₁ lam)).trace.re| = δ)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (α ^ 2)⁻¹ * ‖vecCp0Alpha d s μ a α f₀ Cα₀ lam 0‖ ^ 2 =
        β ^ 2 * γ₂ lam * (B₂ 0 0).re *
          (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * (p₀ lam 0 0).re) ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
      (β ^ 2 * γ₂ lam) * (B₂ * p₁ lam).trace.re) volume (-Real.pi) Real.pi) :
    SatisfiesKKTWeightedL1_3 (gmSpectralWeight d s (fun j ↦ (μ j : ℤ))) B₂ p₁
      (weightMatPCoint d s μ a α f₀ p₀ Cα₀) p₀ δ β γ₂ := by
  have hzero : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℂ) •
        (((β ^ 2 * γ₂ lam : ℝ) : ℂ) • B₂) - weightMatPCoint d s μ a α f₀ p₀ Cα₀ lam = 0 := by
    filter_upwards [hpH, hw, heq] with lam ⟨hH, hne⟩ ⟨hχ, hβ⟩ hcp
    have hW : weightMatPCoint d s μ a α f₀ p₀ Cα₀ lam 0 0 =
        ((((α ^ 2)⁻¹ * ‖vecCp0Alpha d s μ a α f₀ Cα₀ lam 0‖ ^ 2) * (‖gmBeta d s lam‖ ^ 2 /
          ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2) / (p₀ lam 0 0).re ^ 2 : ℝ) : ℂ) := by
      rw [weightMatPCoint_def]; dsimp only
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, mat1_inv_herm_entry hH hne, star_mul_self_eq_norm_sq]
      push_cast; ring
    refine mat1_smul_sub_eq_zero hB₂H hW ?_
    have hχ2 : ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hχ)
    have hβ2 : ‖gmBeta d s lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
    rw [hcp, gmSpectralWeight_def]; field_simp [hne, hχ2, hβ2]
  exact (satisfiesKKTWeightedL1_3_iff ..).mpr ⟨hγ_le, hγ_al, hsat,
    hzero.mono fun _ h ↦ h.symm ▸ Matrix.PosSemidef.zero,
    hzero.mono fun _ h ↦ by rw [h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re], hint⟩
/-- Exact $T = 1$ bridge from `(eq_5_1g_coint)`--`(eq_5_1c_coint)` (L3306--3322) to
`SatisfiesKKTWeightedL1_1`. -/
theorem satisfiesKKTWeightedL1_1_of_eq_5_1g_coint {d s μ : Fin r → ℕ} {α δ β : ℝ}
    {a : ℕ → Fin 1 → ℂ} {p₁ f₀ p₀ : ℝ → Matrix (Fin 1) (Fin 1) ℂ}
    {Cα₀ : ℝ → Fin 1 → ℂ} {γ₂ : ℝ → ℝ}
    (hpH : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (p₀ lam).IsHermitian ∧ (p₀ lam 0 0).re ≠ 0)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hγ_le : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ lam| ≤ 1)
    (hγ_al : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      γ₂ lam * (p₀ lam - p₁ lam).trace.re = |(p₀ lam - p₁ lam).trace.re|)
    (hsat : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * |(p₀ lam - p₁ lam).trace.re| = δ)
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (α ^ 2)⁻¹ * ‖vecCp0Alpha d s μ a α f₀ Cα₀ lam 0‖ ^ 2 = β ^ 2 * γ₂ lam *
        (gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam * (p₀ lam 0 0).re) ^ 2)
    (hint : IntervalIntegrable (fun lam ↦ gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam *
      (β ^ 2 * γ₂ lam) * (p₁ lam).trace.re) volume (-Real.pi) Real.pi) :
    SatisfiesKKTWeightedL1_1 (gmSpectralWeight d s (fun j ↦ (μ j : ℤ))) p₁
      (weightMatPCoint d s μ a α f₀ p₀ Cα₀) p₀ δ β γ₂ := by
  have h3 := satisfiesKKTWeightedL1_3_of_eq_5_3g_coint (B₂ := 1) Matrix.isHermitian_one hpH hw hγ_le
    (by simpa using hγ_al) (by simpa using hsat) (by simpa using heq) (by simpa using hint)
  rw [satisfiesKKTWeightedL1_3_iff] at h3; rw [satisfiesKKTWeightedL1_1_iff]; simpa using h3
end ScalarEulerLagrange

/-! ### Section 2: Theorems 4.5, 4.6, 4.7, and 4.8 (Subsections 4.3 & 4.4) -/

section MinimaxTheorems45To48
variable {r T q q' : ℕ}

/-- Classical operator-solution series $\vec{C}^0(\lambda)$ appearing in `linearizedMSE`. -/
noncomputable def epsClassicalC0 (d s μ : Fin r → ℕ) (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (a : ℕ → Fin T → ℂ) : ℝ → Fin T → ℂ :=
  let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
  let Q₀ := blockMatMul (blockConj (lowerBlockToeplitz θ₀))
    (blockTranspose (lowerBlockToeplitz θ₀))
  antiCausalVecSeries (fun k ↦ blockMulVec Q₀ (gmCoeffTransform d s μ a) k -
    blockMulVec (blockMatMul Q₀ (fourierT d s μz f₀ g₀)) (gmFilteredCoeff d s μ a) k)
/-- Definitional unfolding of `epsClassicalC0`. -/
lemma epsClassicalC0_def (d s μ : Fin r → ℕ) (f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (a : ℕ → Fin T → ℂ) :
    epsClassicalC0 d s μ f₀ g₀ θ₀ a =
      let μz : Fin r → ℤ := fun j ↦ (μ j : ℤ)
      let Q₀ := blockMatMul (blockConj (lowerBlockToeplitz θ₀))
        (blockTranspose (lowerBlockToeplitz θ₀))
      antiCausalVecSeries (fun k ↦ blockMulVec Q₀ (gmCoeffTransform d s μ a) k -
        blockMulVec (blockMatMul Q₀ (fourierT d s μz f₀ g₀)) (gmFilteredCoeff d s μ a) k) := by
  rfl

/-- Rescaled cointegrated noise density
$(\alpha^2 |\beta^{(d)}(i\lambda)|^2)^{-1}(p(\lambda) - \alpha^2 f(\lambda))$
entering `linearizedMSE_coint_reduction`. -/
noncomputable def epsCointNoise (d s : Fin r → ℕ) (α : ℝ)
    (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) (lam : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  ((α ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ • (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam)
/-- Definitional unfolding of `epsCointNoise`. -/
lemma epsCointNoise_def (d s : Fin r → ℕ) (α : ℝ) (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    epsCointNoise d s α f p = fun lam ↦
      ((α ^ 2 * ‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹ • (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) := by rfl
/-- At $\alpha = 1$, `epsCointNoise` coincides with `cointNoiseDensity`. -/
@[simp] lemma epsCointNoise_one (d s : Fin r → ℕ) (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    epsCointNoise d s 1 f p = cointNoiseDensity d s 1 f p := by
  funext lam; simp [epsCointNoise_def]

/-- Rescaled cointegrated operator-solution series $\vec{C}_{\alpha}^0(\lambda)$. -/
noncomputable def epsCointC0 (d s μ : Fin r → ℕ) (α : ℝ)
    (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  ((α ^ 2 : ℝ) : ℂ) • epsClassicalC0 d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a lam
/-- Definitional unfolding of `epsCointC0`. -/
lemma epsCointC0_def (d s μ : Fin r → ℕ) (α : ℝ) (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (a : ℕ → Fin T → ℂ) :
    epsCointC0 d s μ α f₀ p₀ θ₀ a =
      fun lam ↦ ((α ^ 2 : ℝ) : ℂ) •
        epsClassicalC0 d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a lam := by rfl

private lemma trace_sum_le_of_parts {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {Wf Wg f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hiF : ∀ f ∈ Df, IntervalIntegrable (fun lam ↦ (Wf lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ Dg, IntervalIntegrable (fun lam ↦ (Wg lam * g lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg)
    (hmaxF : ∀ f ∈ Df, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wf lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wf lam * f₀ lam).trace.re)
    (hmaxG : ∀ g ∈ Dg, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wg lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wg lam * g₀ lam).trace.re)
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf : f ∈ Df) (hg : g ∈ Dg) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        ((Wf lam * f lam).trace.re + (Wg lam * g lam).trace.re) ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        ((Wf lam * f₀ lam).trace.re + (Wg lam * g₀ lam).trace.re) := by
  rw [intervalIntegral.integral_add (hiF f hf) (hiG g hg),
    intervalIntegral.integral_add (hiF f₀ hf₀) (hiG g₀ hg₀), mul_add, mul_add]
  exact add_le_add (hmaxF f hf) (hmaxG g hg)

/-- Universal subdifferential optimality $0 \in \partial(-\Delta(h^0; \cdot) + \delta_D)$
for every dual pairing `B` from a trace-integral linearization and componentwise maximality. -/
theorem zero_mem_subdifferential_of_traceIntegral_bounds {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (B : ((ℝ → Matrix (Fin T) (Fin T) ℂ) × (ℝ → Matrix (Fin T) (Fin T) ℂ)) →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {h₀ : ℝ → Fin T → ℂ} {Wf Wg f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg)
    (hlin : ∀ f ∈ Df, ∀ g ∈ Dg, minimaxMSE d s μ a h₀ f g = (2 * Real.pi)⁻¹ *
      ∫ lam in (-Real.pi)..Real.pi, ((Wf lam * f lam).trace.re + (Wg lam * g lam).trace.re))
    (hiF : ∀ f ∈ Df, IntervalIntegrable (fun lam ↦ (Wf lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ Dg, IntervalIntegrable (fun lam ↦ (Wg lam * g lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wf lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wf lam * f₀ lam).trace.re)
    (hmaxG : ∀ g ∈ Dg, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wg lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wg lam * g₀ lam).trace.re) :
    (0 : F) ∈ TauCeti.subdifferential B
      (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -minimaxMSE d s μ a h₀ fg.1 fg.2)) (f₀, g₀) := by
  rw [zero_mem_subdifferential_iff_isMinOn]
  refine ⟨⟨hf₀, hg₀⟩, fun fg hfg ↦ neg_le_neg ?_⟩
  rw [hlin fg.1 hfg.1 fg.2 hfg.2, hlin f₀ hf₀ g₀ hg₀]
  exact trace_sum_le_of_parts hiF hiG hf₀ hg₀ hmaxF hmaxG hfg.1 hfg.2

/-- Core saddle-point, least-favorability, and minimax-robustness engine from trace-integral
linearization and componentwise maximality. -/
theorem minimax_of_traceIntegral_bounds {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {h₀ : ℝ → Fin T → ℂ} {Wf Wg f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg)
    (hlin : ∀ f ∈ Df, ∀ g ∈ Dg, minimaxMSE d s μ a h₀ f g = (2 * Real.pi)⁻¹ *
      ∫ lam in (-Real.pi)..Real.pi, ((Wf lam * f lam).trace.re + (Wg lam * g lam).trace.re))
    (hiF : ∀ f ∈ Df, IntervalIntegrable (fun lam ↦ (Wf lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ Dg, IntervalIntegrable (fun lam ↦ (Wg lam * g lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wf lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wf lam * f₀ lam).trace.re)
    (hmaxG : ∀ g ∈ Dg, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wg lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (Wg lam * g₀ lam).trace.re)
    (hadm : h₀ ∈ AdmissibleSpectralChars d s μ Df Dg)
    (hOpt_opt : ∀ f ∈ Df, ∀ g ∈ Dg, IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt0 : hOpt f₀ g₀ = h₀) :
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a Df Dg h₀ := by
  have hsub := zero_mem_subdifferential_of_traceIntegral_bounds (F := ℝ) 0 hf₀ hg₀ hlin hiF hiG
    hmaxF hmaxG
  have hsad := isSaddlePoint_of_zero_mem_subdifferential (F := ℝ) 0 hadm
    (hOpt0 ▸ hOpt_opt f₀ hf₀ g₀ hg₀) hsub
  have ⟨hlf, hmr, _⟩ :=
    isSaddlePoint_implies_leastFavorable_and_minimaxRobust hsad hOpt_opt (hOpt0 ▸ hadm)
  exact ⟨hsad, hlf, hmr⟩

private lemma isUnit_det_of_minimality {d s : Fin r → ℕ} {μ : Fin r → ℤ}
    {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ} (hmin : MinimalityCondition d s μ f₀ g₀) :
    ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      IsUnit (combinedSpectralDensity d s f₀ g₀ lam).det :=
  ((minimalityConditionDensity_iff ..).mp ((minimalityCondition_iff ..).mp hmin)).1.mono
    fun _ hpd ↦ by simpa using hpd.isUnit.map Matrix.detMonoidHom

/-- Core non-factorized minimax theorem (Theorem 4.5 engine, L3091--3098). -/
theorem thm_minimax_DfEps_DgDelta_core {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ} {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg) (hf₀_sd : IsSpectralDensity f₀) (hg₀_sd : IsSpectralDensity g₀)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f₀ g₀)
    (ha : IsAdmissibleForecastCoeff a)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hiF : ∀ f ∈ Df, IntervalIntegrable (fun lam ↦
      (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ Dg, IntervalIntegrable (fun lam ↦
      (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * f₀ lam).trace.re)
    (hmaxG : ∀ g ∈ Dg, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * g₀ lam).trace.re)
    (hadm : classicalSpectralChar d s μ f₀ g₀ θ₀ a ∈ AdmissibleSpectralChars d s μ Df Dg)
    (hOpt_opt : ∀ f ∈ Df, ∀ g ∈ Dg, IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt0 : hOpt f₀ g₀ = classicalSpectralChar d s μ f₀ g₀ θ₀ a) :
    let h₀ := classicalSpectralChar d s μ f₀ g₀ θ₀ a
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧
    IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
    IsMinimaxRobust d s μ a Df Dg h₀ :=
  minimax_of_traceIntegral_bounds hf₀ hg₀
    (fun f _ g _ ↦ (minimaxMSE_classical_eq_linearized d s μ θ₀ f g ha
      (((isSpectralDensity_iff f₀).mp hf₀_sd).1.mono fun _ h ↦ h.isHermitian)
      (((isSpectralDensity_iff g₀).mp hg₀_sd).1.mono fun _ h ↦ h.isHermitian)
      (isUnit_det_of_minimality hmin) hw).trans (linearizedMSE_eq_trace_integral ..))
    hiF hiG hmaxF hmaxG hadm hOpt_opt hOpt0

section Theorem45
variable {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {ε : ℝ}
variable {f₁ g₁ f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
variable {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
variable {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ}
variable (hε : 0 ≤ ε) (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f₀ g₀)
variable (ha : IsAdmissibleForecastCoeff a)
variable (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
  gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
variable (hOpt0 : hOpt f₀ g₀ = classicalSpectralChar d s μ f₀ g₀ θ₀ a)
include hε hmin ha hw hOpt0
/-- **Theorem 4.5 ($k = 1$, L3091--3098)**: minimax theorem on
$\mathcal{D}_{f\varepsilon}^1 \times \mathcal{D}_{g1\delta}^1$. -/
theorem thm_minimax_DfEps_DgDelta_1 {p δ αf β : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p) (hg₀ : g₀ ∈ ClassDg1Delta_1 g₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p, IntervalIntegrable (fun lam ↦
      (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDg1Delta_1 g₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a)) f₀ αf γ₁)
    (hkktG : SatisfiesKKTWeightedL1_1 (fun _ ↦ 1) g₁
      (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a)) g₀ δ β γ₂)
    (hadm : classicalSpectralChar d s μ f₀ g₀ θ₀ a ∈ AdmissibleSpectralChars d s μ
      (ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p) (ClassDg1Delta_1 g₁ δ))
    (hOpt_opt : ∀ f ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p,
      ∀ g ∈ ClassDg1Delta_1 g₁ δ, IsOptimalSpectralChar d s μ a f g (hOpt f g)) :
    let Df := ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p; let Dg := ClassDg1Delta_1 g₁ δ
    let h₀ := classicalSpectralChar d s μ f₀ g₀ θ₀ a
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df Dg h₀ :=
  thm_minimax_DfEps_DgDelta_core hf₀ hg₀ ((mem_classDfEps_1_iff ..).mp hf₀).1
    ((mem_classDg1Delta_1_iff ..).mp hg₀).1 hmin ha hw hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_1 hε hf₀ hkktF hf (hiF f hf))
    (fun g hg ↦ traceIntegral_le_of_kkt_Dg1Delta_1 hg₀ hkktG hg (hiG g hg)) hadm hOpt_opt hOpt0
/-- **Theorem 4.5 ($k = 2$, L3091--3098)**: minimax theorem on
$\mathcal{D}_{f\varepsilon}^2 \times \mathcal{D}_{g1\delta}^2$. -/
theorem thm_minimax_DfEps_DgDelta_2 {p δ αf β : Fin T → ℝ} {γ₁ γ₂ : Fin T → ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p) (hg₀ : g₀ ∈ ClassDg1Delta_2 g₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p, IntervalIntegrable (fun lam ↦
      (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDg1Delta_2 g₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a)) f₀ αf γ₁)
    (hkktG : SatisfiesKKTWeightedL1_2 (fun _ ↦ 1) g₁
      (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a)) g₀ δ β γ₂)
    (hadm : classicalSpectralChar d s μ f₀ g₀ θ₀ a ∈ AdmissibleSpectralChars d s μ
      (ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p) (ClassDg1Delta_2 g₁ δ))
    (hOpt_opt : ∀ f ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p,
      ∀ g ∈ ClassDg1Delta_2 g₁ δ, IsOptimalSpectralChar d s μ a f g (hOpt f g)) :
    let Df := ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p; let Dg := ClassDg1Delta_2 g₁ δ
    let h₀ := classicalSpectralChar d s μ f₀ g₀ θ₀ a
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df Dg h₀ :=
  thm_minimax_DfEps_DgDelta_core hf₀ hg₀ ((mem_classDfEps_2_iff ..).mp hf₀).1
    ((mem_classDg1Delta_2_iff ..).mp hg₀).1 hmin ha hw hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_2 hε hf₀ hkktF hf (hiF f hf))
    (fun g hg ↦ traceIntegral_le_of_kkt_Dg1Delta_2 hg₀ hkktG hg (hiG g hg)) hadm hOpt_opt hOpt0
/-- **Theorem 4.5 ($k = 3$, L3091--3098)**: minimax theorem on
$\mathcal{D}_{f\varepsilon}^3 \times \mathcal{D}_{g1\delta}^3$. -/
theorem thm_minimax_DfEps_DgDelta_3 {p δ αf β : ℝ} {B₁ B₂ : Matrix (Fin T) (Fin T) ℂ}
    {γ₁ γ₂ : ℝ → ℝ} (hB₁ : B₁.PosSemidef)
    (hf₀ : f₀ ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p)
    (hg₀ : g₀ ∈ ClassDg1Delta_3 B₂ g₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p, IntervalIntegrable (fun lam ↦
      (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDg1Delta_3 B₂ g₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁
      (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a)) f₀ αf γ₁)
    (hkktG : SatisfiesKKTWeightedL1_3 (fun _ ↦ 1) B₂ g₁
      (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a)) g₀ δ β γ₂)
    (hadm : classicalSpectralChar d s μ f₀ g₀ θ₀ a ∈ AdmissibleSpectralChars d s μ
      (ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p) (ClassDg1Delta_3 B₂ g₁ δ))
    (hOpt_opt : ∀ f ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p,
      ∀ g ∈ ClassDg1Delta_3 B₂ g₁ δ, IsOptimalSpectralChar d s μ a f g (hOpt f g)) :
    let Df := ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p; let Dg := ClassDg1Delta_3 B₂ g₁ δ
    let h₀ := classicalSpectralChar d s μ f₀ g₀ θ₀ a
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df Dg h₀ :=
  thm_minimax_DfEps_DgDelta_core hf₀ hg₀ ((mem_classDfEps_3_iff ..).mp hf₀).1
    ((mem_classDg1Delta_3_iff ..).mp hg₀).1 hmin ha hw hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_3 hε hB₁ hf₀ hkktF hf (hiF f hf))
    (fun g hg ↦ traceIntegral_le_of_kkt_Dg1Delta_3 hg₀ hkktG hg (hiG g hg)) hadm hOpt_opt hOpt0
/-- **Theorem 4.5 ($k = 4$, L3091--3098)**: minimax theorem on
$\mathcal{D}_{f\varepsilon}^4 \times \mathcal{D}_{g1\delta}^4$. -/
theorem thm_minimax_DfEps_DgDelta_4 {P A : Matrix (Fin T) (Fin T) ℂ}
    {δ β : Fin T → Fin T → ℝ} {Γ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {γ₂ : Fin T → Fin T → ℝ → ℂ} (hf₀ : f₀ ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P)
    (hg₀ : g₀ ∈ ClassDg1Delta_4 g₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P, IntervalIntegrable (fun lam ↦
      (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDg1Delta_4 g₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a) lam * g lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatF d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a)) f₀ A Γ)
    (hkktG : SatisfiesKKTWeightedL1_4 (fun _ ↦ 1) g₁
      (weightMatG d s μ a f₀ g₀ (epsClassicalC0 d s μ f₀ g₀ θ₀ a)) g₀ δ β γ₂)
    (hadm : classicalSpectralChar d s μ f₀ g₀ θ₀ a ∈ AdmissibleSpectralChars d s μ
      (ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P) (ClassDg1Delta_4 g₁ δ))
    (hOpt_opt : ∀ f ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P,
      ∀ g ∈ ClassDg1Delta_4 g₁ δ, IsOptimalSpectralChar d s μ a f g (hOpt f g)) :
    let Df := ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P; let Dg := ClassDg1Delta_4 g₁ δ
    let h₀ := classicalSpectralChar d s μ f₀ g₀ θ₀ a
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df Dg h₀ :=
  thm_minimax_DfEps_DgDelta_core hf₀ hg₀ ((mem_classDfEps_4_iff ..).mp hf₀).1
    ((mem_classDg1Delta_4_iff ..).mp hg₀).1 hmin ha hw hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_4 hε hf₀ hkktF hf (hiF f hf))
    (fun g hg ↦ traceIntegral_le_of_kkt_Dg1Delta_4 hg₀ hkktG hg (hiG g hg)) hadm hOpt_opt hOpt0
end Theorem45

/-- Core factorized minimax theorem (Theorem 4.6 engine, L3240--3248). -/
theorem thm_minimax_DfEps_DgDelta_fact_core {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ}
    {Df Dg : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ}
    {φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ} {f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg) (hθ : IsSummableMatrixSeq θ₀)
    (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
    (hb : ∀ p : Fin T, Summable fun j ↦ ‖gmCoeffTransform d s μ a j p‖)
    (hβ : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), gmBeta d s lam ≠ 0)
    (hiF : ∀ f ∈ Df, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ Dg, IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f₀ lam).trace.re)
    (hmaxG : ∀ g ∈ Dg, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g₀ lam).trace.re)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈ AdmissibleSpectralChars d s μ Df Dg)
    (hOpt_opt : ∀ f ∈ Df, ∀ g ∈ Dg, IsOptimalSpectralChar d s μ a f g (hOpt f g))
    (hOpt0 : hOpt f₀ g₀ = factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df Dg h₀ :=
  minimax_of_traceIntegral_bounds hf₀ hg₀
    (fun f _ g _ ↦ (minimaxMSE_factorized_eq_linearizedFact d s μ ψ₀ θ₀ φ₀ f g hθ htwo hb hβ).trans
      (linearizedMSEFact_eq_trace_integral ..))
    hiF hiG hmaxF hmaxG hadm hOpt_opt hOpt0

section Theorems46And47
variable {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {ε : ℝ}
variable {f₁ g₁ f₀ g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
variable {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
variable {ψ₀ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ}
variable {φ₀ : ℕ → Matrix (Fin T) (Fin q') ℂ}
variable (hε : 0 ≤ ε) (hθ : IsSummableMatrixSeq θ₀) (htwo : IsTwoSidedInverseFactor ψ₀ θ₀)
variable (hb : ∀ j : Fin T, Summable fun k ↦ ‖gmCoeffTransform d s μ a k j‖)
variable (hβ : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), gmBeta d s lam ≠ 0)
variable (hOpt0 : hOpt f₀ g₀ = factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a)
include hε hθ htwo hb hβ hOpt0
/-- **Theorem 4.6 ($k = 1$, L3240--3248)**: factorized minimax theorem on
$\mathcal{D}_{f\varepsilon}^1 \times \mathcal{D}_{g1\delta}^1$. -/
theorem thm_minimax_DfEps_DgDelta_fact_1 {p δ αf β : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p) (hg₀ : g₀ ∈ ClassDg1Delta_1 g₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDg1Delta_1 g₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ αf γ₁)
    (hkktG : SatisfiesKKTWeightedL1_1 (fun _ ↦ 1) g₁
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀ δ β γ₂)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈ AdmissibleSpectralChars d s μ
      (ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p) (ClassDg1Delta_1 g₁ δ))
    (hOpt_opt : ∀ f ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p,
      ∀ g ∈ ClassDg1Delta_1 g₁ δ, IsOptimalSpectralChar d s μ a f g (hOpt f g)) :
    let Df := ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p; let Dg := ClassDg1Delta_1 g₁ δ
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df Dg h₀ :=
  thm_minimax_DfEps_DgDelta_fact_core hf₀ hg₀ hθ htwo hb hβ hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_1 hε hf₀ hkktF hf (hiF f hf))
    (fun g hg ↦ traceIntegral_le_of_kkt_Dg1Delta_1 hg₀ hkktG hg (hiG g hg)) hadm hOpt_opt hOpt0
/-- **Theorem 4.6 ($k = 2$, L3240--3248)**: factorized minimax theorem on
$\mathcal{D}_{f\varepsilon}^2 \times \mathcal{D}_{g1\delta}^2$. -/
theorem thm_minimax_DfEps_DgDelta_fact_2 {p δ αf β : Fin T → ℝ} {γ₁ γ₂ : Fin T → ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p) (hg₀ : g₀ ∈ ClassDg1Delta_2 g₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDg1Delta_2 g₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ αf γ₁)
    (hkktG : SatisfiesKKTWeightedL1_2 (fun _ ↦ 1) g₁
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀ δ β γ₂)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈ AdmissibleSpectralChars d s μ
      (ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p) (ClassDg1Delta_2 g₁ δ))
    (hOpt_opt : ∀ f ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p,
      ∀ g ∈ ClassDg1Delta_2 g₁ δ, IsOptimalSpectralChar d s μ a f g (hOpt f g)) :
    let Df := ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p; let Dg := ClassDg1Delta_2 g₁ δ
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df Dg h₀ :=
  thm_minimax_DfEps_DgDelta_fact_core hf₀ hg₀ hθ htwo hb hβ hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_2 hε hf₀ hkktF hf (hiF f hf))
    (fun g hg ↦ traceIntegral_le_of_kkt_Dg1Delta_2 hg₀ hkktG hg (hiG g hg)) hadm hOpt_opt hOpt0
/-- **Theorem 4.6 ($k = 3$, L3240--3248)**: factorized minimax theorem on
$\mathcal{D}_{f\varepsilon}^3 \times \mathcal{D}_{g1\delta}^3$. -/
theorem thm_minimax_DfEps_DgDelta_fact_3 {p δ αf β : ℝ} {B₁ B₂ : Matrix (Fin T) (Fin T) ℂ}
    {γ₁ γ₂ : ℝ → ℝ} (hB₁ : B₁.PosSemidef)
    (hf₀ : f₀ ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p)
    (hg₀ : g₀ ∈ ClassDg1Delta_3 B₂ g₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDg1Delta_3 B₂ g₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ αf γ₁)
    (hkktG : SatisfiesKKTWeightedL1_3 (fun _ ↦ 1) B₂ g₁
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀ δ β γ₂)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈ AdmissibleSpectralChars d s μ
      (ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p) (ClassDg1Delta_3 B₂ g₁ δ))
    (hOpt_opt : ∀ f ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p,
      ∀ g ∈ ClassDg1Delta_3 B₂ g₁ δ, IsOptimalSpectralChar d s μ a f g (hOpt f g)) :
    let Df := ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p; let Dg := ClassDg1Delta_3 B₂ g₁ δ
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df Dg h₀ :=
  thm_minimax_DfEps_DgDelta_fact_core hf₀ hg₀ hθ htwo hb hβ hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_3 hε hB₁ hf₀ hkktF hf (hiF f hf))
    (fun g hg ↦ traceIntegral_le_of_kkt_Dg1Delta_3 hg₀ hkktG hg (hiG g hg)) hadm hOpt_opt hOpt0
/-- **Theorem 4.6 ($k = 4$, L3240--3248)**: factorized minimax theorem on
$\mathcal{D}_{f\varepsilon}^4 \times \mathcal{D}_{g1\delta}^4$. -/
theorem thm_minimax_DfEps_DgDelta_fact_4 {P A : Matrix (Fin T) (Fin T) ℂ}
    {δ β : Fin T → Fin T → ℝ} {Γ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {γ₂ : Fin T → Fin T → ℝ → ℂ} (hf₀ : f₀ ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P)
    (hg₀ : g₀ ∈ ClassDg1Delta_4 g₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : ∀ g ∈ ClassDg1Delta_4 g₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ A Γ)
    (hkktG : SatisfiesKKTWeightedL1_4 (fun _ ↦ 1) g₁
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a) g₀ δ β γ₂)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈ AdmissibleSpectralChars d s μ
      (ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P) (ClassDg1Delta_4 g₁ δ))
    (hOpt_opt : ∀ f ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P,
      ∀ g ∈ ClassDg1Delta_4 g₁ δ, IsOptimalSpectralChar d s μ a f g (hOpt f g)) :
    let Df := ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P; let Dg := ClassDg1Delta_4 g₁ δ
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a Df Dg h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df Dg hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df Dg h₀ :=
  thm_minimax_DfEps_DgDelta_fact_core hf₀ hg₀ hθ htwo hb hβ hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_4 hε hf₀ hkktF hf (hiF f hf))
    (fun g hg ↦ traceIntegral_le_of_kkt_Dg1Delta_4 hg₀ hkktG hg (hiG g hg)) hadm hOpt_opt hOpt0
omit hε
/-- Core known-noise factorized minimax theorem (Theorem 4.7 engine, L3250--3257). -/
theorem thm_minimax_DfEps_knownG_fact_core {Df : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    (hf₀ : f₀ ∈ Df)
    (hiF : ∀ f ∈ Df, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f₀ lam).trace.re)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈ AdmissibleSpectralChars d s μ Df {g₀})
    (hOpt_opt : ∀ f ∈ Df, IsOptimalSpectralChar d s μ a f g₀ (hOpt f g₀)) :
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a Df {g₀} h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df {g₀} hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df {g₀} h₀ :=
  thm_minimax_DfEps_DgDelta_fact_core hf₀ (Set.mem_singleton g₀) hθ htwo hb hβ hiF
    (fun _ hg' ↦ by subst hg'; exact hiG) hmaxF (fun _ hg' ↦ by subst hg'; exact le_rfl)
    hadm (fun f hf _ hg' ↦ by subst hg'; exact hOpt_opt f hf) hOpt0
include hε
/-- **Theorem 4.7 ($k = 1$, L3250--3257)**: known-noise factorized minimax theorem on
$\mathcal{D}_{f\varepsilon}^1$. -/
theorem thm_minimax_DfEps_knownG_fact_1 {p αf : ℝ} {γ₁ : ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p)
    (hiF : ∀ f ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ αf γ₁)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p) {g₀})
    (hOpt_opt : ∀ f ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p,
      IsOptimalSpectralChar d s μ a f g₀ (hOpt f g₀)) :
    let Df := ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a Df {g₀} h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df {g₀} hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df {g₀} h₀ :=
  thm_minimax_DfEps_knownG_fact_core hθ htwo hb hβ hOpt0 hf₀ hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_1 hε hf₀ hkktF hf (hiF f hf)) hadm hOpt_opt
/-- **Theorem 4.7 ($k = 2$, L3250--3257)**: known-noise factorized minimax theorem on
$\mathcal{D}_{f\varepsilon}^2$. -/
theorem thm_minimax_DfEps_knownG_fact_2 {p αf : Fin T → ℝ} {γ₁ : Fin T → ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p)
    (hiF : ∀ f ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ αf γ₁)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p) {g₀})
    (hOpt_opt : ∀ f ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p,
      IsOptimalSpectralChar d s μ a f g₀ (hOpt f g₀)) :
    let Df := ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a Df {g₀} h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df {g₀} hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df {g₀} h₀ :=
  thm_minimax_DfEps_knownG_fact_core hθ htwo hb hβ hOpt0 hf₀ hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_2 hε hf₀ hkktF hf (hiF f hf)) hadm hOpt_opt
/-- **Theorem 4.7 ($k = 3$, L3250--3257)**: known-noise factorized minimax theorem on
$\mathcal{D}_{f\varepsilon}^3$. -/
theorem thm_minimax_DfEps_knownG_fact_3 {p αf : ℝ} {B₁ : Matrix (Fin T) (Fin T) ℂ} {γ₁ : ℝ → ℝ}
    (hB₁ : B₁.PosSemidef) (hf₀ : f₀ ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p)
    (hiF : ∀ f ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ αf γ₁)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p) {g₀})
    (hOpt_opt : ∀ f ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p,
      IsOptimalSpectralChar d s μ a f g₀ (hOpt f g₀)) :
    let Df := ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a Df {g₀} h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df {g₀} hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df {g₀} h₀ :=
  thm_minimax_DfEps_knownG_fact_core hθ htwo hb hβ hOpt0 hf₀ hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_3 hε hB₁ hf₀ hkktF hf (hiF f hf)) hadm hOpt_opt
/-- **Theorem 4.7 ($k = 4$, L3250--3257)**: known-noise factorized minimax theorem on
$\mathcal{D}_{f\varepsilon}^4$. -/
theorem thm_minimax_DfEps_knownG_fact_4 {P A : Matrix (Fin T) (Fin T) ℂ}
    {Γ : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf₀ : f₀ ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P)
    (hiF : ∀ f ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P, IntervalIntegrable (fun lam ↦
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a lam * f lam).trace.re) volume (-Real.pi) Real.pi)
    (hiG : IntervalIntegrable (fun lam ↦
      (weightMatGFact d s μ ψ₀ θ₀ φ₀ a lam * g₀ lam).trace.re) volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFFact d s μ ψ₀ θ₀ φ₀ a) f₀ A Γ)
    (hadm : factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a ∈
      AdmissibleSpectralChars d s μ (ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P) {g₀})
    (hOpt_opt : ∀ f ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P,
      IsOptimalSpectralChar d s μ a f g₀ (hOpt f g₀)) :
    let Df := ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P
    let h₀ := factorizedSpectralChar d s μ ψ₀ θ₀ φ₀ a
    IsSaddlePoint d s μ a Df {g₀} h₀ f₀ g₀ ∧ IsLeastFavorable d s μ a Df {g₀} hOpt f₀ g₀ ∧
      IsMinimaxRobust d s μ a Df {g₀} h₀ :=
  thm_minimax_DfEps_knownG_fact_core hθ htwo hb hβ hOpt0 hf₀ hiF hiG
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_4 hε hf₀ hkktF hf (hiF f hf)) hadm hOpt_opt
end Theorems46And47

abbrev CointMinimaxConclusion (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (α : ℝ)
    (Df Dp : Set (ℝ → Matrix (Fin T) (Fin T) ℂ))
    (hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ))
    (θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ) (f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  let h₀ := classicalSpectralChar d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a
  (∀ f ∈ Df, ∀ p ∈ Dp, minimaxMSE d s μ a h₀ f (epsCointNoise d s α f p) ≤
    minimaxMSE d s μ a h₀ f₀ (epsCointNoise d s α f₀ p₀)) ∧
  (∀ h, (∀ f ∈ Df, ∀ p ∈ Dp, InPastSpectralSubspace d s μ f (epsCointNoise d s α f p) h) →
    minimaxMSE d s μ a h₀ f₀ (epsCointNoise d s α f₀ p₀) ≤
      minimaxMSE d s μ a h f₀ (epsCointNoise d s α f₀ p₀)) ∧
  (∀ f ∈ Df, ∀ p ∈ Dp, minimaxMSE d s μ a (hOpt f p) f (epsCointNoise d s α f p) ≤
    minimaxMSE d s μ a (hOpt f₀ p₀) f₀ (epsCointNoise d s α f₀ p₀))

/-- Core cointegrated minimax theorem (Theorem 4.8 engine, L3444--3451) for all $\alpha \neq 0$,
connecting `MinimalityConditionDensity`, `linearizedMSE_coint_reduction`,
`cointLinearizedMSE_eq_trace_integral`, and `TauCeti.subdifferential`. -/
theorem thm_minimax_DfEps_DpDelta_coint_core {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {α : ℝ}
    (hα : α ≠ 0) {Df Dp : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)}
    {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
    {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ} {f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₀ : f₀ ∈ Df) (hp₀ : p₀ ∈ Dp)
    (hf₀_sd : IsSpectralDensity f₀) (hp₀_sd : IsSpectralDensity p₀)
    (hmin : MinimalityConditionDensity d s (fun j ↦ (μ j : ℤ)) p₀)
    (ha : IsAdmissibleForecastCoeff a)
    (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
    (hiF : ∀ f ∈ Df, IntervalIntegrable (fun lam ↦
      (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiP : ∀ p ∈ Dp, IntervalIntegrable (fun lam ↦
      (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hmaxF : ∀ f ∈ Df, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * f₀ lam).trace.re)
    (hmaxP : ∀ p ∈ Dp, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * p₀ lam).trace.re)
    (hadm : ∀ f ∈ Df, ∀ p ∈ Dp, InPastSpectralSubspace d s μ f (epsCointNoise d s α f p)
      (classicalSpectralChar d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a))
    (hOpt_opt : ∀ f ∈ Df, ∀ p ∈ Dp,
      IsOptimalSpectralChar d s μ a f (epsCointNoise d s α f p) (hOpt f p))
    (hOpt0 : hOpt f₀ p₀ = classicalSpectralChar d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a) :
    let Cα₀ := epsCointC0 d s μ α f₀ p₀ θ₀ a
    ((0 : ℝ) ∈ TauCeti.subdifferential (0 : ((ℝ → Matrix (Fin T) (Fin T) ℂ) ×
        (ℝ → Matrix (Fin T) (Fin T) ℂ)) →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
      (constrainedObj (Df ×ˢ Dp) (fun fp ↦ -cointLinearizedMSE d s μ a α f₀ p₀ Cα₀ fp.1 fp.2))
      (f₀, p₀)) ∧
    CointMinimaxConclusion d s μ a α Df Dp hOpt θ₀ f₀ p₀ := by
  intro Cα₀
  let h₀ := classicalSpectralChar d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a
  have hα2 : (α ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hα
  have hα2C : ((α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα2
  have hf₀_psd := ((isSpectralDensity_iff f₀).mp hf₀_sd).1
  have hp₀_psd := ((isSpectralDensity_iff p₀).mp hp₀_sd).1
  have hg₀H : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (epsCointNoise d s α f₀ p₀ lam).IsHermitian := by
    filter_upwards [hf₀_psd, hp₀_psd] with lam hfp hpp
    rw [epsCointNoise_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, hfp.isHermitian.eq, hpp.isHermitian.eq]; simp
  have hp₀U : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      IsUnit (combinedSpectralDensity d s f₀ (epsCointNoise d s α f₀ p₀) lam).det := by
    filter_upwards [((minimalityConditionDensity_iff ..).mp hmin).1, hw] with lam hpd ⟨_, hβ⟩
    have hβ2 : ‖gmBeta d s lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
    have heq : combinedSpectralDensity d s f₀ (epsCointNoise d s α f₀ p₀) lam =
        ((α ^ 2 : ℝ) : ℂ)⁻¹ • p₀ lam := by
      rw [combinedSpectralDensity_apply, epsCointNoise_def, smul_smul, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, mul_inv,
        show ‖gmBeta d s lam‖ ^ 2 * ((α ^ 2)⁻¹ * (‖gmBeta d s lam‖ ^ 2)⁻¹) = (α ^ 2)⁻¹ by
          field_simp [hα2, hβ2],
        Complex.ofReal_inv, smul_sub, smul_smul, inv_mul_cancel₀ hα2C, one_smul, add_sub_cancel]
    have hpd' : (((α ^ 2 : ℝ) : ℂ)⁻¹ • p₀ lam).PosDef := by
      rw [← Complex.ofReal_inv, Complex.coe_smul]
      exact hpd.smul (inv_pos.mpr (sq_pos_of_ne_zero hα))
    rw [heq]; simpa using hpd'.isUnit.map Matrix.detMonoidHom
  have hlin_coint : ∀ f p, minimaxMSE d s μ a h₀ f (epsCointNoise d s α f p) =
      cointLinearizedMSE d s μ a α f₀ p₀ Cα₀ f p := fun f p ↦ by
    have h1 := minimaxMSE_classical_eq_linearized d s μ θ₀ f (epsCointNoise d s α f p) ha
      (hf₀_psd.mono fun _ h ↦ h.isHermitian) hg₀H hp₀U hw
    have hCeq : (fun l ↦ ((α ^ 2 : ℝ) : ℂ)⁻¹ • Cα₀ l) =
        epsClassicalC0 d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a := by
      funext l; dsimp only [Cα₀]; rw [epsCointC0_def, smul_smul, inv_mul_cancel₀ hα2C, one_smul]
    dsimp only [h₀]; rw [h1, ← epsClassicalC0_def, ← hCeq]
    exact linearizedMSE_coint_reduction d s μ a hα f₀ p₀ Cα₀ f p hw
  have hcoint_le : ∀ f ∈ Df, ∀ p ∈ Dp,
      cointLinearizedMSE d s μ a α f₀ p₀ Cα₀ f p ≤ cointLinearizedMSE d s μ a α f₀ p₀ Cα₀ f₀ p₀ :=
    fun f hf p hp ↦ by
      rw [cointLinearizedMSE_eq_trace_integral d s μ a hα,
        cointLinearizedMSE_eq_trace_integral d s μ a hα]
      exact trace_sum_le_of_parts hiF hiP hf₀ hp₀ hmaxF hmaxP hf hp
  have hright : ∀ f ∈ Df, ∀ p ∈ Dp, minimaxMSE d s μ a h₀ f (epsCointNoise d s α f p) ≤
      minimaxMSE d s μ a h₀ f₀ (epsCointNoise d s α f₀ p₀) := fun f hf p hp ↦ by
    rw [hlin_coint f p, hlin_coint f₀ p₀]; exact hcoint_le f hf p hp
  have hopt0 : IsOptimalSpectralChar d s μ a f₀ (epsCointNoise d s α f₀ p₀) h₀ := by
    have h0 := hOpt_opt f₀ hf₀ p₀ hp₀; rw [hOpt0] at h0; exact h0
  refine ⟨?_, hright, fun h hh ↦ ((isOptimalSpectralChar_iff ..).mp hopt0).2 h (hh f₀ hf₀ p₀ hp₀),
    fun f hf p hp ↦ ?_⟩
  · rw [zero_mem_subdifferential_iff_isMinOn]
    exact ⟨⟨hf₀, hp₀⟩, fun fp hfp ↦ neg_le_neg (hcoint_le fp.1 hfp.1 fp.2 hfp.2)⟩
  · calc minimaxMSE d s μ a (hOpt f p) f (epsCointNoise d s α f p)
        ≤ minimaxMSE d s μ a h₀ f (epsCointNoise d s α f p) :=
          ((isOptimalSpectralChar_iff ..).mp (hOpt_opt f hf p hp)).2 h₀ (hadm f hf p hp)
      _ ≤ minimaxMSE d s μ a h₀ f₀ (epsCointNoise d s α f₀ p₀) := hright f hf p hp
      _ = minimaxMSE d s μ a (hOpt f₀ p₀) f₀ (epsCointNoise d s α f₀ p₀) := by rw [hOpt0]

section Theorem48
variable {d s μ : Fin r → ℕ} {a : ℕ → Fin T → ℂ} {α ε : ℝ}
variable {f₁ p₁ f₀ p₀ : ℝ → Matrix (Fin T) (Fin T) ℂ}
variable {hOpt : (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Matrix (Fin T) (Fin T) ℂ) → (ℝ → Fin T → ℂ)}
variable {θ₀ : ℕ → Matrix (Fin T) (Fin q) ℂ}
variable (hα : α ≠ 0) (hε : 0 ≤ ε)
variable (hmin : MinimalityConditionDensity d s (fun j ↦ (μ j : ℤ)) p₀)
variable (ha : IsAdmissibleForecastCoeff a)
variable (hw : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
  gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 ∧ gmBeta d s lam ≠ 0)
variable (hOpt0 : hOpt f₀ p₀ = classicalSpectralChar d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a)
include hα hε hmin ha hw hOpt0
/-- **Theorem 4.8 ($k = 1$, L3444--3451)**: cointegrated minimax theorem on
$\mathcal{D}_{f\varepsilon}^1 \times \mathcal{D}_{p1\delta}^1$ for every $\alpha \neq 0$. -/
theorem thm_minimax_DfEps_DpDelta_coint_1 {p_m δ αf β : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p_m)
    (hp₀ : p₀ ∈ ClassDp1Delta_1 d s (fun j ↦ (μ j : ℤ)) p₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p_m, IntervalIntegrable (fun lam ↦
      (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiP : ∀ p ∈ ClassDp1Delta_1 d s (fun j ↦ (μ j : ℤ)) p₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a)) f₀ αf γ₁)
    (hkktP : SatisfiesKKTWeightedL1_1 (gmSpectralWeight d s (fun j ↦ (μ j : ℤ))) p₁
      (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a)) p₀ δ β γ₂)
    (hadm : ∀ f ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p_m,
      ∀ p ∈ ClassDp1Delta_1 d s (fun j ↦ (μ j : ℤ)) p₁ δ,
        InPastSpectralSubspace d s μ f (epsCointNoise d s α f p)
          (classicalSpectralChar d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a))
    (hOpt_opt : ∀ f ∈ ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p_m,
      ∀ p ∈ ClassDp1Delta_1 d s (fun j ↦ (μ j : ℤ)) p₁ δ,
        IsOptimalSpectralChar d s μ a f (epsCointNoise d s α f p) (hOpt f p)) :
    let Df := ClassDfEps_1 d s (fun j ↦ (μ j : ℤ)) ε f₁ p_m
    let Dp := ClassDp1Delta_1 d s (fun j ↦ (μ j : ℤ)) p₁ δ
    CointMinimaxConclusion d s μ a α Df Dp hOpt θ₀ f₀ p₀ :=
  (thm_minimax_DfEps_DpDelta_coint_core hα hf₀ hp₀ ((mem_classDfEps_1_iff ..).mp hf₀).1
    ((mem_classDp1Delta_1_iff ..).mp hp₀).1 hmin ha hw hiF hiP
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_1 hε hf₀ hkktF hf (hiF f hf))
    (fun p hp ↦ traceIntegral_le_of_kkt_Dp1Delta_1 hp₀ hkktP hp (hiP p hp))
    hadm hOpt_opt hOpt0).2
/-- **Theorem 4.8 ($k = 2$, L3444--3451)**: cointegrated minimax theorem on
$\mathcal{D}_{f\varepsilon}^2 \times \mathcal{D}_{p1\delta}^2$ for every $\alpha \neq 0$. -/
theorem thm_minimax_DfEps_DpDelta_coint_2 {p_m δ αf β : Fin T → ℝ} {γ₁ γ₂ : Fin T → ℝ → ℝ}
    (hf₀ : f₀ ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p_m)
    (hp₀ : p₀ ∈ ClassDp1Delta_2 d s (fun j ↦ (μ j : ℤ)) p₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p_m, IntervalIntegrable (fun lam ↦
      (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiP : ∀ p ∈ ClassDp1Delta_2 d s (fun j ↦ (μ j : ℤ)) p₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a)) f₀ αf γ₁)
    (hkktP : SatisfiesKKTWeightedL1_2 (gmSpectralWeight d s (fun j ↦ (μ j : ℤ))) p₁
      (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a)) p₀ δ β γ₂)
    (hadm : ∀ f ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p_m,
      ∀ p ∈ ClassDp1Delta_2 d s (fun j ↦ (μ j : ℤ)) p₁ δ,
        InPastSpectralSubspace d s μ f (epsCointNoise d s α f p)
          (classicalSpectralChar d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a))
    (hOpt_opt : ∀ f ∈ ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p_m,
      ∀ p ∈ ClassDp1Delta_2 d s (fun j ↦ (μ j : ℤ)) p₁ δ,
        IsOptimalSpectralChar d s μ a f (epsCointNoise d s α f p) (hOpt f p)) :
    let Df := ClassDfEps_2 d s (fun j ↦ (μ j : ℤ)) ε f₁ p_m
    let Dp := ClassDp1Delta_2 d s (fun j ↦ (μ j : ℤ)) p₁ δ
    CointMinimaxConclusion d s μ a α Df Dp hOpt θ₀ f₀ p₀ :=
  (thm_minimax_DfEps_DpDelta_coint_core hα hf₀ hp₀ ((mem_classDfEps_2_iff ..).mp hf₀).1
    ((mem_classDp1Delta_2_iff ..).mp hp₀).1 hmin ha hw hiF hiP
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_2 hε hf₀ hkktF hf (hiF f hf))
    (fun p hp ↦ traceIntegral_le_of_kkt_Dp1Delta_2 hp₀ hkktP hp (hiP p hp))
    hadm hOpt_opt hOpt0).2
/-- **Theorem 4.8 ($k = 3$, L3444--3451)**: cointegrated minimax theorem on
$\mathcal{D}_{f\varepsilon}^3 \times \mathcal{D}_{p1\delta}^3$ for every $\alpha \neq 0$. -/
theorem thm_minimax_DfEps_DpDelta_coint_3 {p_m δ αf β : ℝ} {B₁ B₂ : Matrix (Fin T) (Fin T) ℂ}
    {γ₁ γ₂ : ℝ → ℝ} (hB₁ : B₁.PosSemidef)
    (hf₀ : f₀ ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p_m)
    (hp₀ : p₀ ∈ ClassDp1Delta_3 d s (fun j ↦ (μ j : ℤ)) B₂ p₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p_m, IntervalIntegrable (fun lam ↦
      (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiP : ∀ p ∈ ClassDp1Delta_3 d s (fun j ↦ (μ j : ℤ)) B₂ p₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁
      (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a)) f₀ αf γ₁)
    (hkktP : SatisfiesKKTWeightedL1_3 (gmSpectralWeight d s (fun j ↦ (μ j : ℤ))) B₂ p₁
      (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a)) p₀ δ β γ₂)
    (hadm : ∀ f ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p_m,
      ∀ p ∈ ClassDp1Delta_3 d s (fun j ↦ (μ j : ℤ)) B₂ p₁ δ,
        InPastSpectralSubspace d s μ f (epsCointNoise d s α f p)
          (classicalSpectralChar d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a))
    (hOpt_opt : ∀ f ∈ ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p_m,
      ∀ p ∈ ClassDp1Delta_3 d s (fun j ↦ (μ j : ℤ)) B₂ p₁ δ,
        IsOptimalSpectralChar d s μ a f (epsCointNoise d s α f p) (hOpt f p)) :
    let Df := ClassDfEps_3 d s (fun j ↦ (μ j : ℤ)) ε B₁ f₁ p_m
    let Dp := ClassDp1Delta_3 d s (fun j ↦ (μ j : ℤ)) B₂ p₁ δ
    CointMinimaxConclusion d s μ a α Df Dp hOpt θ₀ f₀ p₀ :=
  (thm_minimax_DfEps_DpDelta_coint_core hα hf₀ hp₀ ((mem_classDfEps_3_iff ..).mp hf₀).1
    ((mem_classDp1Delta_3_iff ..).mp hp₀).1 hmin ha hw hiF hiP
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_3 hε hB₁ hf₀ hkktF hf (hiF f hf))
    (fun p hp ↦ traceIntegral_le_of_kkt_Dp1Delta_3 hp₀ hkktP hp (hiP p hp))
    hadm hOpt_opt hOpt0).2
/-- **Theorem 4.8 ($k = 4$, L3444--3451)**: cointegrated minimax theorem on
$\mathcal{D}_{f\varepsilon}^4 \times \mathcal{D}_{p1\delta}^4$ for every $\alpha \neq 0$. -/
theorem thm_minimax_DfEps_DpDelta_coint_4 {P A : Matrix (Fin T) (Fin T) ℂ}
    {δ β : Fin T → Fin T → ℝ} {Γ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {γ₂ : Fin T → Fin T → ℝ → ℂ} (hf₀ : f₀ ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P)
    (hp₀ : p₀ ∈ ClassDp1Delta_4 d s (fun j ↦ (μ j : ℤ)) p₁ δ)
    (hiF : ∀ f ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P, IntervalIntegrable (fun lam ↦
      (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * f lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hiP : ∀ p ∈ ClassDp1Delta_4 d s (fun j ↦ (μ j : ℤ)) p₁ δ, IntervalIntegrable (fun lam ↦
      (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a) lam * p lam).trace.re)
      volume (-Real.pi) Real.pi)
    (hkktF : SatisfiesKKTDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁
      (weightMatFCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a)) f₀ A Γ)
    (hkktP : SatisfiesKKTWeightedL1_4 (gmSpectralWeight d s (fun j ↦ (μ j : ℤ))) p₁
      (weightMatPCoint d s μ a α f₀ p₀ (epsCointC0 d s μ α f₀ p₀ θ₀ a)) p₀ δ β γ₂)
    (hadm : ∀ f ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P,
      ∀ p ∈ ClassDp1Delta_4 d s (fun j ↦ (μ j : ℤ)) p₁ δ,
        InPastSpectralSubspace d s μ f (epsCointNoise d s α f p)
          (classicalSpectralChar d s μ f₀ (epsCointNoise d s α f₀ p₀) θ₀ a))
    (hOpt_opt : ∀ f ∈ ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P,
      ∀ p ∈ ClassDp1Delta_4 d s (fun j ↦ (μ j : ℤ)) p₁ δ,
        IsOptimalSpectralChar d s μ a f (epsCointNoise d s α f p) (hOpt f p)) :
    let Df := ClassDfEps_4 d s (fun j ↦ (μ j : ℤ)) ε f₁ P
    let Dp := ClassDp1Delta_4 d s (fun j ↦ (μ j : ℤ)) p₁ δ
    CointMinimaxConclusion d s μ a α Df Dp hOpt θ₀ f₀ p₀ :=
  (thm_minimax_DfEps_DpDelta_coint_core hα hf₀ hp₀ ((mem_classDfEps_4_iff ..).mp hf₀).1
    ((mem_classDp1Delta_4_iff ..).mp hp₀).1 hmin ha hw hiF hiP
    (fun f hf ↦ traceIntegral_le_of_kkt_DfEps_4 hε hf₀ hkktF hf (hiF f hf))
    (fun p hp ↦ traceIntegral_le_of_kkt_Dp1Delta_4 hp₀ hkktP hp (hiP p hp))
    hadm hOpt_opt hOpt0).2
end Theorem48

end MinimaxTheorems45To48

end Papers.arxiv_2511_04905
