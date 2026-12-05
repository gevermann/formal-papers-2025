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
public import Papers.arxiv_2511_04905.MinimaxCore
public import Papers.arxiv_2511_04905.MinimaxFactorized

import Mathlib.Analysis.Matrix.PosDef

/-!
# Minimax-Robust Forecasting in $\varepsilon$-Contaminated and $L_1$-$\delta$ Classes

Formalizes Subsection 4.3 (Theorems 4.5--4.7, `arXiv:2511.04905`, lines 2874--3258) together with
all twelve admissible spectral-density classes $\mathcal{D}_{f\varepsilon}^k$,
$\mathcal{D}_{g1\delta}^k$, and $\mathcal{D}_{p1\delta}^k$ ($k = 1, 2, 3, 4$), their convexity,
the general-$T$ PSD-cone KKT optimality engine, exact $T = 1$ Euler--Lagrange equations, and
saddle-point/least-favorable/minimax-robust conclusions.

Subsection 4.4 (Theorem 4.8 for seasonally cointegrated sequences) and concrete intended-domain
non-vacuity witnesses at $T = 1$ and $T = 2$ are formalized in
`Papers.«arxiv-2511.04905».MinimaxClassesEpsCoint`.
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Admissible Spectral-Density Classes and Convexity -/

section AdmissibleClasses
variable {r T : ℕ}

/-- Standing regularity for a matrix-valued spectral density on $[-\pi, \pi]$: Hermitian positive
semidefinite a.e. and entrywise interval-integrable on $[-\pi, \pi]$. -/
def IsSpectralDensity (f : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef) ∧
  (∀ i j : Fin T, IntervalIntegrable (fun lam ↦ f lam i j) volume (-Real.pi) Real.pi)
/-- Unfolding of `IsSpectralDensity`. -/
lemma isSpectralDensity_iff (f : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    IsSpectralDensity f ↔
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef) ∧
      (∀ i j : Fin T, IntervalIntegrable (fun lam ↦ f lam i j) volume (-Real.pi) Real.pi) :=
  Iff.rfl
/-- Every `IsSpectralDensity` is entrywise a.e.-measurable on $[-\pi, \pi]$. -/
theorem IsSpectralDensity.aemeasurable_entries {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf : IsSpectralDensity f) :
    ∀ i j : Fin T, AEMeasurable (fun lam ↦ f lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun i j ↦
  ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mp
    (hf.2 i j)).aestronglyMeasurable.aemeasurable
private lemma isSpectralDensity_convexComb {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {a b : ℝ} (hf : IsSpectralDensity f) (hg : IsSpectralDensity g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsSpectralDensity (a • f + b • g) :=
  ⟨(hf.1.and hg.1).mono fun _ ⟨h1, h2⟩ ↦ (h1.smul ha).add (h2.smul hb), fun i j ↦
    (((hf.2 i j).const_mul (a : ℂ)).add ((hg.2 i j).const_mul (b : ℂ))).congr fun _ _ ↦ by
      simp [Complex.real_smul]⟩
/-- Admissible $\varepsilon$-contaminated trace class $\mathcal{D}_{f\varepsilon}^{1}$
(L2879--2886, completing truncated L2885 to
$(2\pi)^{-1}\int_{-\pi}^{\pi} w(\lambda)\,\mathrm{Tr}[f(\lambda)]\,d\lambda = p$). -/
def ClassDfEps_1 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (p : ℝ) : Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {f | IsSpectralDensity f ∧ (∃ W : ℝ → Matrix (Fin T) (Fin T) ℂ, IsSpectralDensity W ∧
      ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (f lam).trace = ((1 - ε : ℝ) : ℂ) * (f₁ lam).trace + (ε : ℂ) * (W lam).trace) ∧
    IntervalIntegrable (fun lam ↦ gmSpectralWeight d s μ lam * (f lam).trace.re)
      volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s μ lam * (f lam).trace.re = p}
/-- Membership characterization for `ClassDfEps_1`. -/
lemma mem_classDfEps_1_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (p : ℝ) (f : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    f ∈ ClassDfEps_1 d s μ ε f₁ p ↔ IsSpectralDensity f ∧
      (∃ W : ℝ → Matrix (Fin T) (Fin T) ℂ, IsSpectralDensity W ∧
        ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
          (f lam).trace = ((1 - ε : ℝ) : ℂ) * (f₁ lam).trace + (ε : ℂ) * (W lam).trace) ∧
      IntervalIntegrable (fun lam ↦ gmSpectralWeight d s μ lam * (f lam).trace.re)
        volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s μ lam * (f lam).trace.re = p := Iff.rfl
/-- Admissible $\varepsilon$-contaminated diagonal class $\mathcal{D}_{f\varepsilon}^{2}$
(L2888--2892). -/
def ClassDfEps_2 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (p : Fin T → ℝ) : Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {f | IsSpectralDensity f ∧ (∃ W : ℝ → Matrix (Fin T) (Fin T) ℂ, IsSpectralDensity W ∧
      ∀ k : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        f lam k k = ((1 - ε : ℝ) : ℂ) * f₁ lam k k + (ε : ℂ) * W lam k k) ∧
    (∀ k : Fin T, IntervalIntegrable (fun lam ↦ gmSpectralWeight d s μ lam * (f lam k k).re)
      volume (-Real.pi) Real.pi) ∧
    (∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s μ lam * (f lam k k).re = p k)}
/-- Membership characterization for `ClassDfEps_2`. -/
lemma mem_classDfEps_2_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (p : Fin T → ℝ) (f : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    f ∈ ClassDfEps_2 d s μ ε f₁ p ↔ IsSpectralDensity f ∧
      (∃ W : ℝ → Matrix (Fin T) (Fin T) ℂ, IsSpectralDensity W ∧
        ∀ k : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
          f lam k k = ((1 - ε : ℝ) : ℂ) * f₁ lam k k + (ε : ℂ) * W lam k k) ∧
      (∀ k : Fin T, IntervalIntegrable (fun lam ↦ gmSpectralWeight d s μ lam * (f lam k k).re)
        volume (-Real.pi) Real.pi) ∧
      (∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s μ lam * (f lam k k).re = p k) := Iff.rfl
/-- Admissible $\varepsilon$-contaminated weighted-trace class $\mathcal{D}_{f\varepsilon}^{3}$
with weight matrix $B_1$ (L2894--2899). -/
def ClassDfEps_3 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (B₁ : Matrix (Fin T) (Fin T) ℂ) (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (p : ℝ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {f | IsSpectralDensity f ∧ (∃ W : ℝ → Matrix (Fin T) (Fin T) ℂ, IsSpectralDensity W ∧
      ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (B₁ * f lam).trace =
        ((1 - ε : ℝ) : ℂ) * (B₁ * f₁ lam).trace + (ε : ℂ) * (B₁ * W lam).trace) ∧
    IntervalIntegrable (fun lam ↦ gmSpectralWeight d s μ lam * (B₁ * f lam).trace.re)
      volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s μ lam * (B₁ * f lam).trace.re = p}
/-- Membership characterization for `ClassDfEps_3`. -/
lemma mem_classDfEps_3_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ) (B₁ : Matrix (Fin T) (Fin T) ℂ)
    (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (p : ℝ) (f : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    f ∈ ClassDfEps_3 d s μ ε B₁ f₁ p ↔ IsSpectralDensity f ∧
      (∃ W : ℝ → Matrix (Fin T) (Fin T) ℂ, IsSpectralDensity W ∧
        ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (B₁ * f lam).trace =
          ((1 - ε : ℝ) : ℂ) * (B₁ * f₁ lam).trace + (ε : ℂ) * (B₁ * W lam).trace) ∧
      IntervalIntegrable (fun lam ↦ gmSpectralWeight d s μ lam * (B₁ * f lam).trace.re)
        volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s μ lam * (B₁ * f lam).trace.re = p := Iff.rfl
/-- Admissible $\varepsilon$-contaminated matrix class $\mathcal{D}_{f\varepsilon}^{4}$
(L2900--2905). -/
def ClassDfEps_4 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (P : Matrix (Fin T) (Fin T) ℂ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {f | IsSpectralDensity f ∧ (∃ W : ℝ → Matrix (Fin T) (Fin T) ℂ, IsSpectralDensity W ∧
      ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        f lam = ((1 - ε : ℝ) : ℂ) • f₁ lam + (ε : ℂ) • W lam) ∧
    (∀ i j : Fin T, IntervalIntegrable
      (fun lam ↦ (gmSpectralWeight d s μ lam : ℂ) * f lam i j) volume (-Real.pi) Real.pi) ∧
    (∀ i j : Fin T, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      (gmSpectralWeight d s μ lam : ℂ) * f lam i j = P i j)}
/-- Membership characterization for `ClassDfEps_4`. -/
lemma mem_classDfEps_4_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (P : Matrix (Fin T) (Fin T) ℂ)
    (f : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    f ∈ ClassDfEps_4 d s μ ε f₁ P ↔ IsSpectralDensity f ∧
      (∃ W : ℝ → Matrix (Fin T) (Fin T) ℂ, IsSpectralDensity W ∧
        ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
          f lam = ((1 - ε : ℝ) : ℂ) • f₁ lam + (ε : ℂ) • W lam) ∧
      (∀ i j : Fin T, IntervalIntegrable
        (fun lam ↦ (gmSpectralWeight d s μ lam : ℂ) * f lam i j) volume (-Real.pi) Real.pi) ∧
      (∀ i j : Fin T, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (gmSpectralWeight d s μ lam : ℂ) * f lam i j = P i j) := Iff.rfl
/-- Admissible $L_1$-$\delta$ trace neighborhood $\mathcal{D}_{g1\delta}^{1}$ (L2906--2909). -/
def ClassDg1Delta_1 (g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : ℝ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {g | IsSpectralDensity g ∧
    IntervalIntegrable (fun lam ↦ |(g lam - g₁ lam).trace.re|) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, |(g lam - g₁ lam).trace.re| ≤ δ}
/-- Membership characterization for `ClassDg1Delta_1`. -/
lemma mem_classDg1Delta_1_iff (g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : ℝ)
    (g : ℝ → Matrix (Fin T) (Fin T) ℂ) : g ∈ ClassDg1Delta_1 g₁ δ ↔ IsSpectralDensity g ∧
      IntervalIntegrable (fun lam ↦ |(g lam - g₁ lam).trace.re|) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, |(g lam - g₁ lam).trace.re| ≤ δ := Iff.rfl
/-- Admissible $L_1$-$\delta$ diagonal neighborhood $\mathcal{D}_{g1\delta}^{2}$ (L2910--2913). -/
def ClassDg1Delta_2 (g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : Fin T → ℝ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {g | IsSpectralDensity g ∧
    (∀ k : Fin T, IntervalIntegrable (fun lam ↦ |(g lam k k - g₁ lam k k).re|)
      volume (-Real.pi) Real.pi) ∧
    (∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, |(g lam k k - g₁ lam k k).re| ≤
      δ k)}
/-- Membership characterization for `ClassDg1Delta_2`. -/
lemma mem_classDg1Delta_2_iff (g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : Fin T → ℝ)
    (g : ℝ → Matrix (Fin T) (Fin T) ℂ) : g ∈ ClassDg1Delta_2 g₁ δ ↔ IsSpectralDensity g ∧
      (∀ k : Fin T, IntervalIntegrable (fun lam ↦ |(g lam k k - g₁ lam k k).re|)
        volume (-Real.pi) Real.pi) ∧
      (∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, |(g lam k k - g₁ lam k k).re| ≤
        δ k) := Iff.rfl
/-- Admissible $L_1$-$\delta$ weighted-trace neighborhood $\mathcal{D}_{g1\delta}^{3}$
(L2914--2917). -/
def ClassDg1Delta_3 (B₂ : Matrix (Fin T) (Fin T) ℂ) (g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : ℝ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {g | IsSpectralDensity g ∧
    IntervalIntegrable (fun lam ↦ |(B₂ * (g lam - g₁ lam)).trace.re|) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, |(B₂ * (g lam - g₁ lam)).trace.re| ≤ δ}
/-- Membership characterization for `ClassDg1Delta_3`. -/
lemma mem_classDg1Delta_3_iff (B₂ : Matrix (Fin T) (Fin T) ℂ) (g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (δ : ℝ) (g : ℝ → Matrix (Fin T) (Fin T) ℂ) : g ∈ ClassDg1Delta_3 B₂ g₁ δ ↔ IsSpectralDensity g ∧
      IntervalIntegrable (fun lam ↦ |(B₂ * (g lam - g₁ lam)).trace.re|) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, |(B₂ * (g lam - g₁ lam)).trace.re| ≤ δ :=
  Iff.rfl
/-- Admissible $L_1$-$\delta$ entrywise neighborhood $\mathcal{D}_{g1\delta}^{4}$ (L2918--2921). -/
def ClassDg1Delta_4 (g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : Fin T → Fin T → ℝ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {g | IsSpectralDensity g ∧
    (∀ i j : Fin T, IntervalIntegrable (fun lam ↦ ‖g lam i j - g₁ lam i j‖)
      volume (-Real.pi) Real.pi) ∧
    (∀ i j : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, ‖g lam i j - g₁ lam i j‖ ≤
      δ i j)}
/-- Membership characterization for `ClassDg1Delta_4`. -/
lemma mem_classDg1Delta_4_iff (g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : Fin T → Fin T → ℝ)
    (g : ℝ → Matrix (Fin T) (Fin T) ℂ) : g ∈ ClassDg1Delta_4 g₁ δ ↔ IsSpectralDensity g ∧
      (∀ i j : Fin T, IntervalIntegrable (fun lam ↦ ‖g lam i j - g₁ lam i j‖)
        volume (-Real.pi) Real.pi) ∧
      (∀ i j : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, ‖g lam i j - g₁ lam i j‖ ≤
        δ i j) := Iff.rfl
/-- Admissible cointegrated weighted $L_1$-$\delta$ trace neighborhood $\mathcal{D}_{p1\delta}^{1}$
(L3264--3267). -/
def ClassDp1Delta_1 (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : ℝ) : Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {p | IsSpectralDensity p ∧
    IntervalIntegrable (fun lam ↦ gmSpectralWeight d s μ lam * |(p lam - p₁ lam).trace.re|)
      volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s μ lam * |(p lam - p₁ lam).trace.re| ≤ δ}
/-- Membership characterization for `ClassDp1Delta_1`. -/
lemma mem_classDp1Delta_1_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (δ : ℝ) (p : ℝ → Matrix (Fin T) (Fin T) ℂ) : p ∈ ClassDp1Delta_1 d s μ p₁ δ ↔
      IsSpectralDensity p ∧
      IntervalIntegrable (fun lam ↦ gmSpectralWeight d s μ lam * |(p lam - p₁ lam).trace.re|)
        volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s μ lam * |(p lam - p₁ lam).trace.re| ≤ δ := Iff.rfl
/-- Admissible cointegrated weighted $L_1$-$\delta$ diagonal neighborhood
$\mathcal{D}_{p1\delta}^{2}$ (L3268--3271). -/
def ClassDp1Delta_2 (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : Fin T → ℝ) : Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {p | IsSpectralDensity p ∧
    (∀ k : Fin T, IntervalIntegrable
      (fun lam ↦ gmSpectralWeight d s μ lam * |(p lam k k - p₁ lam k k).re|)
        volume (-Real.pi) Real.pi) ∧
    (∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s μ lam * |(p lam k k - p₁ lam k k).re| ≤ δ k)}
/-- Membership characterization for `ClassDp1Delta_2`. -/
lemma mem_classDp1Delta_2_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (δ : Fin T → ℝ) (p : ℝ → Matrix (Fin T) (Fin T) ℂ) : p ∈ ClassDp1Delta_2 d s μ p₁ δ ↔
      IsSpectralDensity p ∧
      (∀ k : Fin T, IntervalIntegrable
        (fun lam ↦ gmSpectralWeight d s μ lam * |(p lam k k - p₁ lam k k).re|)
          volume (-Real.pi) Real.pi) ∧
      (∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s μ lam * |(p lam k k - p₁ lam k k).re| ≤ δ k) := Iff.rfl
/-- Admissible cointegrated weighted $L_1$-$\delta$ weighted-trace neighborhood
$\mathcal{D}_{p1\delta}^{3}$ (L3272--3275). -/
def ClassDp1Delta_3 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (B₂ : Matrix (Fin T) (Fin T) ℂ)
    (p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : ℝ) : Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {p | IsSpectralDensity p ∧
    IntervalIntegrable (fun lam ↦ gmSpectralWeight d s μ lam * |(B₂ * (p lam - p₁ lam)).trace.re|)
      volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s μ lam * |(B₂ * (p lam - p₁ lam)).trace.re| ≤ δ}
/-- Membership characterization for `ClassDp1Delta_3`. -/
lemma mem_classDp1Delta_3_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (B₂ : Matrix (Fin T) (Fin T) ℂ)
    (p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : ℝ) (p : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    p ∈ ClassDp1Delta_3 d s μ B₂ p₁ δ ↔ IsSpectralDensity p ∧
      IntervalIntegrable (fun lam ↦ gmSpectralWeight d s μ lam * |(B₂ * (p lam - p₁ lam)).trace.re|)
        volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s μ lam * |(B₂ * (p lam - p₁ lam)).trace.re| ≤ δ := Iff.rfl
/-- Admissible cointegrated weighted $L_1$-$\delta$ entrywise neighborhood
$\mathcal{D}_{p1\delta}^{4}$ (L3276--3279). -/
def ClassDp1Delta_4 (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : Fin T → Fin T → ℝ) :
    Set (ℝ → Matrix (Fin T) (Fin T) ℂ) :=
  {p | IsSpectralDensity p ∧
    (∀ i j : Fin T, IntervalIntegrable
      (fun lam ↦ gmSpectralWeight d s μ lam * ‖p lam i j - p₁ lam i j‖)
        volume (-Real.pi) Real.pi) ∧
    (∀ i j : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s μ lam * ‖p lam i j - p₁ lam i j‖ ≤ δ i j)}
/-- Membership characterization for `ClassDp1Delta_4`. -/
lemma mem_classDp1Delta_4_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ : Fin T → Fin T → ℝ)
    (p : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    p ∈ ClassDp1Delta_4 d s μ p₁ δ ↔ IsSpectralDensity p ∧
      (∀ i j : Fin T, IntervalIntegrable
        (fun lam ↦ gmSpectralWeight d s μ lam * ‖p lam i j - p₁ lam i j‖)
          volume (-Real.pi) Real.pi) ∧
      (∀ i j : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        gmSpectralWeight d s μ lam * ‖p lam i j - p₁ lam i j‖ ≤ δ i j) := Iff.rfl
private lemma measurable_gmSpectralWeight (d s : Fin r → ℕ) (μ : Fin r → ℤ) :
    Measurable (gmSpectralWeight d s μ) := by
  rw [show gmSpectralWeight d s μ = fun lam ↦ ‖gmFreqChar d s μ lam‖ ^ 2 / ‖gmBeta d s lam‖ ^ 2 from
    funext (gmSpectralWeight_def d s μ)]
  exact ((continuous_gmFreqChar d s μ).norm.pow 2).measurable.div
    ((continuous_gmBeta d s).norm.pow 2).measurable
private lemma weighted_l1_convex_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ} {φ ψ φ₀ : ℝ → E} {a b δ : ℝ} (hu_nn : ∀ lam, 0 ≤ u lam) (hu_m : Measurable u)
    (hφ_m : AEStronglyMeasurable φ (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    (hψ_m : AEStronglyMeasurable ψ (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    (h0_m : AEStronglyMeasurable φ₀ (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hi1 : IntervalIntegrable (fun lam ↦ u lam * ‖φ lam - φ₀ lam‖) volume (-Real.pi) Real.pi)
    (hi2 : IntervalIntegrable (fun lam ↦ u lam * ‖ψ lam - φ₀ lam‖) volume (-Real.pi) Real.pi)
    (hb1 : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, u lam * ‖φ lam - φ₀ lam‖ ≤ δ)
    (hb2 : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, u lam * ‖ψ lam - φ₀ lam‖ ≤ δ) :
    IntervalIntegrable (fun lam ↦ u lam * ‖(a • φ lam + b • ψ lam) - φ₀ lam‖)
        volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        u lam * ‖(a • φ lam + b • ψ lam) - φ₀ lam‖ ≤ δ := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpt : ∀ lam, u lam * ‖(a • φ lam + b • ψ lam) - φ₀ lam‖ ≤
      a * (u lam * ‖φ lam - φ₀ lam‖) + b * (u lam * ‖ψ lam - φ₀ lam‖) := fun lam ↦ by
    have hsplit : (a • φ lam + b • ψ lam) - φ₀ lam = a • (φ lam - φ₀ lam) + b • (ψ lam - φ₀ lam) :=
      by have h0 : φ₀ lam = a • φ₀ lam + b • φ₀ lam := by rw [← add_smul, hab, one_smul]
         conv_lhs => rw [h0]
         rw [smul_sub, smul_sub]; abel
    rw [hsplit]
    have htri : ‖a • (φ lam - φ₀ lam) + b • (ψ lam - φ₀ lam)‖ ≤
        a * ‖φ lam - φ₀ lam‖ + b * ‖ψ lam - φ₀ lam‖ := (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left htri (hu_nn lam)]
  have hi_dom := (hi1.const_mul a).add (hi2.const_mul b)
  have hm_lhs : AEStronglyMeasurable (fun lam ↦ u lam * ‖(a • φ lam + b • ψ lam) - φ₀ lam‖)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    hu_m.aestronglyMeasurable.mul ((((hφ_m.const_smul a).add (hψ_m.const_smul b)).sub h0_m).norm)
  have hi_lhs : IntervalIntegrable (fun lam ↦ u lam * ‖(a • φ lam + b • ψ lam) - φ₀ lam‖)
      volume (-Real.pi) Real.pi := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr <|
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp hi_dom).mono' hm_lhs <|
      Eventually.of_forall fun lam ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hu_nn lam) (norm_nonneg _))]; exact hpt lam
  refine ⟨hi_lhs, ?_⟩
  have hint_le : ∫ lam in (-Real.pi)..Real.pi, u lam * ‖(a • φ lam + b • ψ lam) - φ₀ lam‖ ≤
      a * (∫ lam in (-Real.pi)..Real.pi, u lam * ‖φ lam - φ₀ lam‖) +
      b * (∫ lam in (-Real.pi)..Real.pi, u lam * ‖ψ lam - φ₀ lam‖) :=
    (intervalIntegral.integral_mono_on hpi hi_lhs hi_dom fun lam _ ↦ hpt lam).trans_eq <| by
      rw [intervalIntegral.integral_add (hi1.const_mul a) (hi2.const_mul b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left hint_le
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  rw [mul_add, mul_left_comm (2 * Real.pi)⁻¹ a, mul_left_comm (2 * Real.pi)⁻¹ b] at hmul
  exact hmul.trans ((add_le_add (mul_le_mul_of_nonneg_left hb1 ha)
    (mul_le_mul_of_nonneg_left hb2 hb)).trans_eq (by rw [← add_mul, hab, one_mul]))
/-- Convexity of $\mathcal{D}_{f\varepsilon}^{3}$. -/
theorem convex_classDfEps_3 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (B₁ : Matrix (Fin T) (Fin T) ℂ) (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (p : ℝ) :
    Convex ℝ (ClassDfEps_3 d s μ ε B₁ f₁ p) := by
  rintro f ⟨hf, ⟨W, hW, hWf⟩, hfi, hfeq⟩ g ⟨hg, ⟨W', hW', hWg⟩, hgi, hgeq⟩ a b ha hb hab
  have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  refine ⟨isSpectralDensity_convexComb hf hg ha hb,
    ⟨a • W + b • W', isSpectralDensity_convexComb hW hW' ha hb,
      (hWf.and hWg).mono fun lam ⟨h1, h2⟩ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul,
          Matrix.trace_add, Matrix.trace_smul, Complex.real_smul]
        rw [h1, h2]; linear_combination ((1 - ε : ℝ) : ℂ) * (B₁ * f₁ lam).trace * habC⟩,
    ((hfi.const_mul a).add (hgi.const_mul b)).congr fun lam _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring,
    ?_⟩
  have hcongr : ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s μ lam * (B₁ * (a • f + b • g) lam).trace.re =
      a * (∫ lam in (-Real.pi)..Real.pi, gmSpectralWeight d s μ lam * (B₁ * f lam).trace.re) +
      b * (∫ lam in (-Real.pi)..Real.pi, gmSpectralWeight d s μ lam * (B₁ * g lam).trace.re) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hfi.const_mul a) (hgi.const_mul b)]
    exact intervalIntegral.integral_congr fun lam _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
  rw [hcongr]; linear_combination a * hfeq + b * hgeq + p * hab
/-- Convexity of $\mathcal{D}_{f\varepsilon}^{1}$. -/
theorem convex_classDfEps_1 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (p : ℝ) : Convex ℝ (ClassDfEps_1 d s μ ε f₁ p) := by
  rw [show ClassDfEps_1 d s μ ε f₁ p = ClassDfEps_3 d s μ ε 1 f₁ p by
    ext f; simp [ClassDfEps_1, ClassDfEps_3]]
  exact convex_classDfEps_3 d s μ ε 1 f₁ p
/-- Convexity of $\mathcal{D}_{f\varepsilon}^{2}$. -/
theorem convex_classDfEps_2 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (p : Fin T → ℝ) : Convex ℝ (ClassDfEps_2 d s μ ε f₁ p) := by
  rintro f ⟨hf, ⟨W, hW, hWf⟩, hfi, hfeq⟩ g ⟨hg, ⟨W', hW', hWg⟩, hgi, hgeq⟩ a b ha hb hab
  have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  refine ⟨isSpectralDensity_convexComb hf hg ha hb,
    ⟨a • W + b • W', isSpectralDensity_convexComb hW hW' ha hb, fun k ↦
      ((hWf k).and (hWg k)).mono fun lam ⟨h1, h2⟩ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul]
        rw [h1, h2]; linear_combination ((1 - ε : ℝ) : ℂ) * f₁ lam k k * habC⟩,
    fun k ↦ (((hfi k).const_mul a).add ((hgi k).const_mul b)).congr fun lam _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.add_re, Complex.smul_re, smul_eq_mul]; ring, fun k ↦ ?_⟩
  have hcongr : ∫ lam in (-Real.pi)..Real.pi,
      gmSpectralWeight d s μ lam * ((a • f + b • g) lam k k).re =
      a * (∫ lam in (-Real.pi)..Real.pi, gmSpectralWeight d s μ lam * (f lam k k).re) +
      b * (∫ lam in (-Real.pi)..Real.pi, gmSpectralWeight d s μ lam * (g lam k k).re) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hfi k).const_mul a) ((hgi k).const_mul b)]
    exact intervalIntegral.integral_congr fun lam _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
  rw [hcongr]; linear_combination a * hfeq k + b * hgeq k + p k * hab
/-- Convexity of $\mathcal{D}_{f\varepsilon}^{4}$. -/
theorem convex_classDfEps_4 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ : ℝ → Matrix (Fin T) (Fin T) ℂ) (P : Matrix (Fin T) (Fin T) ℂ) :
    Convex ℝ (ClassDfEps_4 d s μ ε f₁ P) := by
  rintro f ⟨hf, ⟨W, hW, hWf⟩, hfi, hfeq⟩ g ⟨hg, ⟨W', hW', hWg⟩, hgi, hgeq⟩ a b ha hb hab
  have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  refine ⟨isSpectralDensity_convexComb hf hg ha hb,
    ⟨a • W + b • W', isSpectralDensity_convexComb hW hW' ha hb,
      (hWf.and hWg).mono fun lam ⟨h1, h2⟩ ↦ by
        ext i j; have h1' := congrFun (congrFun h1 i) j; have h2' := congrFun (congrFun h2 i) j
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul] at h1' h2' ⊢
        rw [h1', h2']; linear_combination ((1 - ε : ℝ) : ℂ) * f₁ lam i j * habC⟩,
    fun i j ↦ (((hfi i j).const_mul (a : ℂ)).add ((hgi i j).const_mul (b : ℂ))).congr
      fun lam _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul]; ring, fun i j ↦ ?_⟩
  have hcongr : ∫ lam in (-Real.pi)..Real.pi,
      (gmSpectralWeight d s μ lam : ℂ) * (a • f + b • g) lam i j =
      (a : ℂ) * (∫ lam in (-Real.pi)..Real.pi, (gmSpectralWeight d s μ lam : ℂ) * f lam i j) +
      (b : ℂ) * (∫ lam in (-Real.pi)..Real.pi, (gmSpectralWeight d s μ lam : ℂ) * g lam i j) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hfi i j).const_mul (a : ℂ)) ((hgi i j).const_mul (b : ℂ))]
    exact intervalIntegral.integral_congr fun lam _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul]; ring
  rw [hcongr]; linear_combination (a : ℂ) * hfeq i j + (b : ℂ) * hgeq i j + P i j * habC
private lemma aesm_mul_trace_re (B : Matrix (Fin T) (Fin T) ℂ) {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf : ∀ i j : Fin T, AEMeasurable (fun lam ↦ f lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    AEStronglyMeasurable (fun lam ↦ (B * f lam).trace.re)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
  rw [show (fun lam ↦ (B * f lam).trace.re) = fun lam ↦ ∑ i, ∑ j, (B i j * f lam j i).re by
    funext lam; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ Finset.aestronglyMeasurable_fun_sum _
    fun j _ ↦ (Complex.continuous_re.measurable.comp_aemeasurable
      (aemeasurable_const.mul (hf j i))).aestronglyMeasurable
private lemma convex_weightedL1_3_aux {u : ℝ → ℝ} (hu_nn : ∀ lam, 0 ≤ u lam) (hu_m : Measurable u)
    (B₂ : Matrix (Fin T) (Fin T) ℂ) {g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hg₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ g₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : ℝ) :
    Convex ℝ {g : ℝ → Matrix (Fin T) (Fin T) ℂ | IsSpectralDensity g ∧
      IntervalIntegrable (fun lam ↦ u lam * |(B₂ * (g lam - g₁ lam)).trace.re|)
        volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        u lam * |(B₂ * (g lam - g₁ lam)).trace.re| ≤ δ} := by
  rintro g ⟨hg, hgi, hgb⟩ g' ⟨hg', hgi', hgb'⟩ a b ha hb hab
  have hstep := weighted_l1_convex_step hu_nn hu_m (aesm_mul_trace_re B₂ hg.aemeasurable_entries)
    (aesm_mul_trace_re B₂ hg'.aemeasurable_entries) (aesm_mul_trace_re B₂ hg₁) ha hb hab
    (by simpa [Real.norm_eq_abs, Matrix.mul_sub, Matrix.trace_sub] using hgi)
    (by simpa [Real.norm_eq_abs, Matrix.mul_sub, Matrix.trace_sub] using hgi')
    (by simpa [Real.norm_eq_abs, Matrix.mul_sub, Matrix.trace_sub] using hgb)
    (by simpa [Real.norm_eq_abs, Matrix.mul_sub, Matrix.trace_sub] using hgb')
  have heq : (fun lam ↦ u lam * |(B₂ * ((a • g + b • g') lam - g₁ lam)).trace.re|) =
      fun lam ↦ u lam * ‖(a • (B₂ * g lam).trace.re + b • (B₂ * g' lam).trace.re) -
        (B₂ * g₁ lam).trace.re‖ := funext fun lam ↦ by
    simp [Real.norm_eq_abs, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul]
  exact ⟨isSpectralDensity_convexComb hg hg' ha hb, heq ▸ hstep.1, heq ▸ hstep.2⟩
private lemma convex_weightedL1_2_aux {u : ℝ → ℝ} (hu_nn : ∀ lam, 0 ≤ u lam) (hu_m : Measurable u)
    {g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hg₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ g₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : Fin T → ℝ) :
    Convex ℝ {g : ℝ → Matrix (Fin T) (Fin T) ℂ | IsSpectralDensity g ∧
      (∀ k : Fin T, IntervalIntegrable (fun lam ↦ u lam * |(g lam k k - g₁ lam k k).re|)
        volume (-Real.pi) Real.pi) ∧
      (∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        u lam * |(g lam k k - g₁ lam k k).re| ≤ δ k)} := by
  rintro g ⟨hg, hgi, hgb⟩ g' ⟨hg', hgi', hgb'⟩ a b ha hb hab
  have hstep : ∀ k : Fin T,
      IntervalIntegrable (fun lam ↦ u lam * |((a • g + b • g') lam k k - g₁ lam k k).re|)
        volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        u lam * |((a • g + b • g') lam k k - g₁ lam k k).re| ≤ δ k := fun k ↦ by
    have h := weighted_l1_convex_step hu_nn hu_m
      (Complex.continuous_re.measurable.comp_aemeasurable
        (hg.aemeasurable_entries k k)).aestronglyMeasurable
      (Complex.continuous_re.measurable.comp_aemeasurable
        (hg'.aemeasurable_entries k k)).aestronglyMeasurable
      (Complex.continuous_re.measurable.comp_aemeasurable (hg₁ k k)).aestronglyMeasurable
      ha hb hab (by simpa [Real.norm_eq_abs] using hgi k) (by simpa [Real.norm_eq_abs] using hgi' k)
      (by simpa [Real.norm_eq_abs] using hgb k) (by simpa [Real.norm_eq_abs] using hgb' k)
    have heq : (fun lam ↦ u lam * |((a • g + b • g') lam k k - g₁ lam k k).re|) =
        fun lam ↦ u lam * ‖(a • (g lam k k).re + b • (g' lam k k).re) - (g₁ lam k k).re‖ :=
      funext fun lam ↦ by simp [Real.norm_eq_abs]
    exact ⟨heq ▸ h.1, heq ▸ h.2⟩
  exact ⟨isSpectralDensity_convexComb hg hg' ha hb, fun k ↦ (hstep k).1, fun k ↦ (hstep k).2⟩
private lemma convex_weightedL1_4_aux {u : ℝ → ℝ} (hu_nn : ∀ lam, 0 ≤ u lam) (hu_m : Measurable u)
    {g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hg₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ g₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : Fin T → Fin T → ℝ) :
    Convex ℝ {g : ℝ → Matrix (Fin T) (Fin T) ℂ | IsSpectralDensity g ∧
      (∀ i j : Fin T, IntervalIntegrable (fun lam ↦ u lam * ‖g lam i j - g₁ lam i j‖)
        volume (-Real.pi) Real.pi) ∧
      (∀ i j : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        u lam * ‖g lam i j - g₁ lam i j‖ ≤ δ i j)} := by
  rintro g ⟨hg, hgi, hgb⟩ g' ⟨hg', hgi', hgb'⟩ a b ha hb hab
  have hstep : ∀ i j : Fin T,
      IntervalIntegrable (fun lam ↦ u lam * ‖(a • g + b • g') lam i j - g₁ lam i j‖)
        volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        u lam * ‖(a • g + b • g') lam i j - g₁ lam i j‖ ≤ δ i j := fun i j ↦
    weighted_l1_convex_step hu_nn hu_m (hg.aemeasurable_entries i j).aestronglyMeasurable
      (hg'.aemeasurable_entries i j).aestronglyMeasurable (hg₁ i j).aestronglyMeasurable
      ha hb hab (hgi i j) (hgi' i j) (hgb i j) (hgb' i j)
  exact ⟨isSpectralDensity_convexComb hg hg' ha hb, fun i j ↦ (hstep i j).1,
    fun i j ↦ (hstep i j).2⟩
/-- Convexity of $\mathcal{D}_{g1\delta}^{3}$. -/
theorem convex_classDg1Delta_3 (B₂ : Matrix (Fin T) (Fin T) ℂ) {g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hg₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ g₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : ℝ) :
    Convex ℝ (ClassDg1Delta_3 B₂ g₁ δ) := by
  simpa [ClassDg1Delta_3] using
    convex_weightedL1_3_aux (u := fun _ ↦ 1) (fun _ ↦ zero_le_one) measurable_const B₂ hg₁ δ
/-- Convexity of $\mathcal{D}_{g1\delta}^{1}$. -/
theorem convex_classDg1Delta_1 {g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hg₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ g₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : ℝ) :
    Convex ℝ (ClassDg1Delta_1 g₁ δ) := by
  rw [show ClassDg1Delta_1 g₁ δ = ClassDg1Delta_3 1 g₁ δ by ext g; simp [ClassDg1Delta_1,
    ClassDg1Delta_3]]
  exact convex_classDg1Delta_3 1 hg₁ δ
/-- Convexity of $\mathcal{D}_{g1\delta}^{2}$. -/
theorem convex_classDg1Delta_2 {g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hg₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ g₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : Fin T → ℝ) :
    Convex ℝ (ClassDg1Delta_2 g₁ δ) := by
  simpa [ClassDg1Delta_2] using
    convex_weightedL1_2_aux (u := fun _ ↦ 1) (fun _ ↦ zero_le_one) measurable_const hg₁ δ
/-- Convexity of $\mathcal{D}_{g1\delta}^{4}$. -/
theorem convex_classDg1Delta_4 {g₁ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hg₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ g₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : Fin T → Fin T → ℝ) :
    Convex ℝ (ClassDg1Delta_4 g₁ δ) := by
  simpa [ClassDg1Delta_4] using
    convex_weightedL1_4_aux (u := fun _ ↦ 1) (fun _ ↦ zero_le_one) measurable_const hg₁ δ
/-- Convexity of $\mathcal{D}_{p1\delta}^{3}$. -/
theorem convex_classDp1Delta_3 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (B₂ : Matrix (Fin T) (Fin T) ℂ)
    {p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ} (hp₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ p₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : ℝ) :
    Convex ℝ (ClassDp1Delta_3 d s μ B₂ p₁ δ) :=
  convex_weightedL1_3_aux (gmSpectralWeight_nonneg d s μ) (measurable_gmSpectralWeight d s μ)
    B₂ hp₁ δ
/-- Convexity of $\mathcal{D}_{p1\delta}^{1}$. -/
theorem convex_classDp1Delta_1 (d s : Fin r → ℕ) (μ : Fin r → ℤ) {p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hp₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ p₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : ℝ) :
    Convex ℝ (ClassDp1Delta_1 d s μ p₁ δ) := by
  rw [show ClassDp1Delta_1 d s μ p₁ δ = ClassDp1Delta_3 d s μ 1 p₁ δ by
    ext p; simp [ClassDp1Delta_1, ClassDp1Delta_3]]
  exact convex_classDp1Delta_3 d s μ 1 hp₁ δ
/-- Convexity of $\mathcal{D}_{p1\delta}^{2}$. -/
theorem convex_classDp1Delta_2 (d s : Fin r → ℕ) (μ : Fin r → ℤ) {p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hp₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ p₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : Fin T → ℝ) :
    Convex ℝ (ClassDp1Delta_2 d s μ p₁ δ) :=
  convex_weightedL1_2_aux (gmSpectralWeight_nonneg d s μ) (measurable_gmSpectralWeight d s μ) hp₁ δ
/-- Convexity of $\mathcal{D}_{p1\delta}^{4}$. -/
theorem convex_classDp1Delta_4 (d s : Fin r → ℕ) (μ : Fin r → ℤ) {p₁ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hp₁ : ∀ i j : Fin T, AEMeasurable (fun lam ↦ p₁ lam i j)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (δ : Fin T → Fin T → ℝ) :
    Convex ℝ (ClassDp1Delta_4 d s μ p₁ δ) :=
  convex_weightedL1_4_aux (gmSpectralWeight_nonneg d s μ) (measurable_gmSpectralWeight d s μ) hp₁ δ

end AdmissibleClasses
/-! ### Section 2: General-$T$ PSD-Cone KKT Optimality Engine -/
section PSDConeKKT
variable {r T : ℕ}

private lemma diag_re_nonneg_of_posSemidef {M : Matrix (Fin T) (Fin T) ℂ} (hM : M.PosSemidef)
    (k : Fin T) : 0 ≤ (M k k).re := by
  have h := hM.dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ))
  have heq : star (Pi.single k (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single k (1 : ℂ)) = M k k := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [heq] at h; exact (Complex.nonneg_iff.mp h).1
private lemma re_trace_mul_nonneg_of_posSemidef {A B : Matrix (Fin T) (Fin T) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let S := CFC.sqrt B
  have hSsq : S * S = B := CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB)
  have hSherm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1.eq
  rw [show (A * B).trace = (Sᴴ * A * S).trace by
    rw [← hSsq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A * S) S, hSherm, Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ ↦ diag_re_nonneg_of_posSemidef (hA.conjTranspose_mul_mul_same S) k
private lemma intervalIntegrable_fun_sum {ι E : Type*} [NormedAddCommGroup E] {s : Finset ι}
    {f : ι → ℝ → E} {μ : Measure ℝ} {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) μ a b := by
  have hs := IntervalIntegrable.sum s h; rwa [Finset.sum_fn] at hs
private lemma intervalIntegral_mono_ae_Icc {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume (-Real.pi) Real.pi)
    (hψ : IntervalIntegrable ψ volume (-Real.pi) Real.pi)
    (hle : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), φ lam ≤ ψ lam) :
    ∫ lam in (-Real.pi)..Real.pi, φ lam ≤ ∫ lam in (-Real.pi)..Real.pi, ψ lam := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
  exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp hφ)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp hψ)
    (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hle)
private lemma intervalIntegral_congr_ae_Icc_real {φ ψ : ℝ → ℝ}
    (heq : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), φ lam = ψ lam) :
    ∫ lam in (-Real.pi)..Real.pi, φ lam = ∫ lam in (-Real.pi)..Real.pi, ψ lam := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
  exact (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
    Set.Ioc_subset_Icc_self heq)).mono fun _ h hm ↦ h hm
private lemma diag_smul_mul_trace_re (c : Fin T → ℝ) (X : Matrix (Fin T) (Fin T) ℂ) (s : ℝ) :
    (((s : ℂ) • Matrix.diagonal (fun k ↦ (c k : ℂ))) * X).trace.re =
      ∑ k : Fin T, s * c k * (X k k).re := by
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.re_ofReal_mul]; ring
/-- PSD-cone KKT optimality conditions for $\mathcal{D}_{f\varepsilon}^{1}$ (general $T \ge 1$). -/
def SatisfiesKKTDfEps_1 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (αf : ℝ) (γ₁ : ℝ → ℝ) : Prop :=
  let w := gmSpectralWeight d s μ
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ ((αf ^ 2 + γ₁ lam : ℝ) : ℂ) • 1
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ lam ≤ 0) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    γ₁ lam * ((f₀ lam).trace.re - (1 - ε) * (f₁ lam).trace.re) = 0) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), ((w lam : ℂ) • M lam - W lam).PosSemidef) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((w lam : ℂ) • M lam - W lam) * f₀ lam).trace.re = 0) ∧
  IntervalIntegrable (fun lam ↦ w lam * γ₁ lam * ((1 - ε) * (f₁ lam).trace.re))
    volume (-Real.pi) Real.pi
/-- Unfolding of `SatisfiesKKTDfEps_1`. -/
lemma satisfiesKKTDfEps_1_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (αf : ℝ) (γ₁ : ℝ → ℝ) :
    SatisfiesKKTDfEps_1 d s μ ε f₁ W f₀ αf γ₁ ↔
      let w := gmSpectralWeight d s μ
      let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ ((αf ^ 2 + γ₁ lam : ℝ) : ℂ) • 1
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ lam ≤ 0) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        γ₁ lam * ((f₀ lam).trace.re - (1 - ε) * (f₁ lam).trace.re) = 0) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ((w lam : ℂ) • M lam - W lam).PosSemidef) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (((w lam : ℂ) • M lam - W lam) * f₀ lam).trace.re = 0) ∧
      IntervalIntegrable (fun lam ↦ w lam * γ₁ lam * ((1 - ε) * (f₁ lam).trace.re))
        volume (-Real.pi) Real.pi := Iff.rfl
/-- PSD-cone KKT optimality conditions for $\mathcal{D}_{f\varepsilon}^{2}$ (general $T \ge 1$). -/
def SatisfiesKKTDfEps_2 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (αf : Fin T → ℝ) (γ₁ : Fin T → ℝ → ℝ) : Prop :=
  let w := gmSpectralWeight d s μ
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ :=
    fun lam ↦ Matrix.diagonal (fun k ↦ ((αf k ^ 2 + γ₁ k lam : ℝ) : ℂ))
  (∀ k : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ k lam ≤ 0) ∧
  (∀ k : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    γ₁ k lam * ((f₀ lam k k).re - (1 - ε) * (f₁ lam k k).re) = 0) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), ((w lam : ℂ) • M lam - W lam).PosSemidef) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((w lam : ℂ) • M lam - W lam) * f₀ lam).trace.re = 0) ∧
  (∀ k : Fin T, IntervalIntegrable (fun lam ↦ w lam * γ₁ k lam * ((1 - ε) * (f₁ lam k k).re))
    volume (-Real.pi) Real.pi)
/-- Unfolding of `SatisfiesKKTDfEps_2`. -/
lemma satisfiesKKTDfEps_2_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (αf : Fin T → ℝ) (γ₁ : Fin T → ℝ → ℝ) :
    SatisfiesKKTDfEps_2 d s μ ε f₁ W f₀ αf γ₁ ↔
      let w := gmSpectralWeight d s μ
      let M : ℝ → Matrix (Fin T) (Fin T) ℂ :=
        fun lam ↦ Matrix.diagonal (fun k ↦ ((αf k ^ 2 + γ₁ k lam : ℝ) : ℂ))
      (∀ k : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ k lam ≤ 0) ∧
      (∀ k : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        γ₁ k lam * ((f₀ lam k k).re - (1 - ε) * (f₁ lam k k).re) = 0) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ((w lam : ℂ) • M lam - W lam).PosSemidef) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (((w lam : ℂ) • M lam - W lam) * f₀ lam).trace.re = 0) ∧
      (∀ k : Fin T, IntervalIntegrable (fun lam ↦ w lam * γ₁ k lam * ((1 - ε) * (f₁ lam k k).re))
        volume (-Real.pi) Real.pi) := Iff.rfl
/-- PSD-cone KKT optimality conditions for $\mathcal{D}_{f\varepsilon}^{3}$ (general $T \ge 1$). -/
def SatisfiesKKTDfEps_3 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (B₁ : Matrix (Fin T) (Fin T) ℂ) (f₁ W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (αf : ℝ) (γ₁ : ℝ → ℝ) : Prop :=
  let w := gmSpectralWeight d s μ
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ ((αf ^ 2 + γ₁ lam : ℝ) : ℂ) • B₁
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ lam ≤ 0) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    γ₁ lam * ((B₁ * f₀ lam).trace.re - (1 - ε) * (B₁ * f₁ lam).trace.re) = 0) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), ((w lam : ℂ) • M lam - W lam).PosSemidef) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((w lam : ℂ) • M lam - W lam) * f₀ lam).trace.re = 0) ∧
  IntervalIntegrable (fun lam ↦ w lam * γ₁ lam * ((1 - ε) * (B₁ * f₁ lam).trace.re))
    volume (-Real.pi) Real.pi
/-- Unfolding of `SatisfiesKKTDfEps_3`. -/
lemma satisfiesKKTDfEps_3_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (B₁ : Matrix (Fin T) (Fin T) ℂ) (f₁ W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (αf : ℝ) (γ₁ : ℝ → ℝ) : SatisfiesKKTDfEps_3 d s μ ε B₁ f₁ W f₀ αf γ₁ ↔
      let w := gmSpectralWeight d s μ
      let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ ((αf ^ 2 + γ₁ lam : ℝ) : ℂ) • B₁
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), γ₁ lam ≤ 0) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        γ₁ lam * ((B₁ * f₀ lam).trace.re - (1 - ε) * (B₁ * f₁ lam).trace.re) = 0) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ((w lam : ℂ) • M lam - W lam).PosSemidef) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (((w lam : ℂ) • M lam - W lam) * f₀ lam).trace.re = 0) ∧
      IntervalIntegrable (fun lam ↦ w lam * γ₁ lam * ((1 - ε) * (B₁ * f₁ lam).trace.re))
        volume (-Real.pi) Real.pi := Iff.rfl
/-- PSD-cone KKT optimality conditions for $\mathcal{D}_{f\varepsilon}^{4}$ (general $T \ge 1$). -/
def SatisfiesKKTDfEps_4 (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (A : Matrix (Fin T) (Fin T) ℂ)
    (Γ : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  let w := gmSpectralWeight d s μ
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ A + Γ lam
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (-Γ lam).PosSemidef) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    ((-Γ lam) * (f₀ lam - ((1 - ε : ℝ) : ℂ) • f₁ lam)).trace.re = 0) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), ((w lam : ℂ) • M lam - W lam).PosSemidef) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((w lam : ℂ) • M lam - W lam) * f₀ lam).trace.re = 0) ∧
  IntervalIntegrable (fun lam ↦ (1 - ε) * w lam * (Γ lam * f₁ lam).trace.re)
    volume (-Real.pi) Real.pi
/-- Unfolding of `SatisfiesKKTDfEps_4`. -/
lemma satisfiesKKTDfEps_4_iff (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ε : ℝ)
    (f₁ W f₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (A : Matrix (Fin T) (Fin T) ℂ)
    (Γ : ℝ → Matrix (Fin T) (Fin T) ℂ) : SatisfiesKKTDfEps_4 d s μ ε f₁ W f₀ A Γ ↔
      let w := gmSpectralWeight d s μ
      let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ A + Γ lam
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (-Γ lam).PosSemidef) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ((-Γ lam) * (f₀ lam - ((1 - ε : ℝ) : ℂ) • f₁ lam)).trace.re = 0) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ((w lam : ℂ) • M lam - W lam).PosSemidef) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (((w lam : ℂ) • M lam - W lam) * f₀ lam).trace.re = 0) ∧
      IntervalIntegrable (fun lam ↦ (1 - ε) * w lam * (Γ lam * f₁ lam).trace.re)
        volume (-Real.pi) Real.pi := Iff.rfl
/-- PSD-cone KKT optimality conditions for weighted $L_1$-$\delta$ trace balls. -/
def SatisfiesKKTWeightedL1_1 (u : ℝ → ℝ) (g₁ W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (δ β : ℝ) (γ₂ : ℝ → ℝ) : Prop :=
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ ((β ^ 2 * γ₂ lam : ℝ) : ℂ) • 1
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ lam| ≤ 1) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    γ₂ lam * (g₀ lam - g₁ lam).trace.re = |(g₀ lam - g₁ lam).trace.re|) ∧
  ((2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, u lam * |(g₀ lam - g₁ lam).trace.re| = δ) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), ((u lam : ℂ) • M lam - W lam).PosSemidef) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((u lam : ℂ) • M lam - W lam) * g₀ lam).trace.re = 0) ∧
  IntervalIntegrable (fun lam ↦ u lam * (β ^ 2 * γ₂ lam) * (g₁ lam).trace.re)
    volume (-Real.pi) Real.pi
/-- Unfolding of `SatisfiesKKTWeightedL1_1`. -/
lemma satisfiesKKTWeightedL1_1_iff (u : ℝ → ℝ) (g₁ W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (δ β : ℝ) (γ₂ : ℝ → ℝ) : SatisfiesKKTWeightedL1_1 u g₁ W g₀ δ β γ₂ ↔
      let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ ((β ^ 2 * γ₂ lam : ℝ) : ℂ) • 1
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ lam| ≤ 1) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        γ₂ lam * (g₀ lam - g₁ lam).trace.re = |(g₀ lam - g₁ lam).trace.re|) ∧
      ((2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        u lam * |(g₀ lam - g₁ lam).trace.re| = δ) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ((u lam : ℂ) • M lam - W lam).PosSemidef) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (((u lam : ℂ) • M lam - W lam) * g₀ lam).trace.re = 0) ∧
      IntervalIntegrable (fun lam ↦ u lam * (β ^ 2 * γ₂ lam) * (g₁ lam).trace.re)
        volume (-Real.pi) Real.pi := Iff.rfl
/-- PSD-cone KKT optimality conditions for weighted $L_1$-$\delta$ diagonal balls. -/
def SatisfiesKKTWeightedL1_2 (u : ℝ → ℝ) (g₁ W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (δ β : Fin T → ℝ) (γ₂ : Fin T → ℝ → ℝ) : Prop :=
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ :=
    fun lam ↦ Matrix.diagonal (fun k ↦ ((β k ^ 2 * γ₂ k lam : ℝ) : ℂ))
  (∀ k : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ k lam| ≤ 1) ∧
  (∀ k : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    γ₂ k lam * (g₀ lam k k - g₁ lam k k).re = |(g₀ lam k k - g₁ lam k k).re|) ∧
  (∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
    u lam * |(g₀ lam k k - g₁ lam k k).re| = δ k) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), ((u lam : ℂ) • M lam - W lam).PosSemidef) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((u lam : ℂ) • M lam - W lam) * g₀ lam).trace.re = 0) ∧
  (∀ k : Fin T, IntervalIntegrable
    (fun lam ↦ u lam * (β k ^ 2 * γ₂ k lam) * (g₁ lam k k).re) volume (-Real.pi) Real.pi)
/-- Unfolding of `SatisfiesKKTWeightedL1_2`. -/
lemma satisfiesKKTWeightedL1_2_iff (u : ℝ → ℝ) (g₁ W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (δ β : Fin T → ℝ) (γ₂ : Fin T → ℝ → ℝ) : SatisfiesKKTWeightedL1_2 u g₁ W g₀ δ β γ₂ ↔
      let M : ℝ → Matrix (Fin T) (Fin T) ℂ :=
        fun lam ↦ Matrix.diagonal (fun k ↦ ((β k ^ 2 * γ₂ k lam : ℝ) : ℂ))
      (∀ k : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ k lam| ≤ 1) ∧
      (∀ k : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        γ₂ k lam * (g₀ lam k k - g₁ lam k k).re = |(g₀ lam k k - g₁ lam k k).re|) ∧
      (∀ k : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        u lam * |(g₀ lam k k - g₁ lam k k).re| = δ k) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ((u lam : ℂ) • M lam - W lam).PosSemidef) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (((u lam : ℂ) • M lam - W lam) * g₀ lam).trace.re = 0) ∧
      (∀ k : Fin T, IntervalIntegrable (fun lam ↦ u lam * (β k ^ 2 * γ₂ k lam) * (g₁ lam k k).re)
        volume (-Real.pi) Real.pi) := Iff.rfl
/-- PSD-cone KKT optimality conditions for weighted $L_1$-$\delta$ $\langle B_2, \cdot \rangle$
balls. -/
def SatisfiesKKTWeightedL1_3 (u : ℝ → ℝ) (B₂ : Matrix (Fin T) (Fin T) ℂ)
    (g₁ W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ β : ℝ) (γ₂ : ℝ → ℝ) : Prop :=
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ ((β ^ 2 * γ₂ lam : ℝ) : ℂ) • B₂
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ lam| ≤ 1) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    γ₂ lam * (B₂ * (g₀ lam - g₁ lam)).trace.re = |(B₂ * (g₀ lam - g₁ lam)).trace.re|) ∧
  ((2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
    u lam * |(B₂ * (g₀ lam - g₁ lam)).trace.re| = δ) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), ((u lam : ℂ) • M lam - W lam).PosSemidef) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((u lam : ℂ) • M lam - W lam) * g₀ lam).trace.re = 0) ∧
  IntervalIntegrable (fun lam ↦ u lam * (β ^ 2 * γ₂ lam) * (B₂ * g₁ lam).trace.re)
    volume (-Real.pi) Real.pi
/-- Unfolding of `SatisfiesKKTWeightedL1_3`. -/
lemma satisfiesKKTWeightedL1_3_iff (u : ℝ → ℝ) (B₂ : Matrix (Fin T) (Fin T) ℂ)
    (g₁ W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ) (δ β : ℝ) (γ₂ : ℝ → ℝ) :
    SatisfiesKKTWeightedL1_3 u B₂ g₁ W g₀ δ β γ₂ ↔
      let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ ((β ^ 2 * γ₂ lam : ℝ) : ℂ) • B₂
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), |γ₂ lam| ≤ 1) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        γ₂ lam * (B₂ * (g₀ lam - g₁ lam)).trace.re = |(B₂ * (g₀ lam - g₁ lam)).trace.re|) ∧
      ((2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        u lam * |(B₂ * (g₀ lam - g₁ lam)).trace.re| = δ) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ((u lam : ℂ) • M lam - W lam).PosSemidef) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (((u lam : ℂ) • M lam - W lam) * g₀ lam).trace.re = 0) ∧
      IntervalIntegrable (fun lam ↦ u lam * (β ^ 2 * γ₂ lam) * (B₂ * g₁ lam).trace.re)
        volume (-Real.pi) Real.pi := Iff.rfl
/-- PSD-cone KKT optimality conditions for weighted $L_1$-$\delta$ entrywise balls, with symmetric
nonnegative multipliers $\beta_{ij} = \beta_{ji} \ge 0$ and Hermitian phase matrix
$\gamma_{ji}(\lambda) = \overline{\gamma_{ij}(\lambda)}$. -/
def SatisfiesKKTWeightedL1_4 (u : ℝ → ℝ) (g₁ W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (δ β : Fin T → Fin T → ℝ) (γ₂ : Fin T → Fin T → ℝ → ℂ) : Prop :=
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ :=
    fun lam ↦ Matrix.of fun i j ↦ (β i j : ℂ) * γ₂ i j lam
  (∀ i j : Fin T, 0 ≤ β i j ∧ β j i = β i j) ∧
  (∀ i j : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    ‖γ₂ i j lam‖ ≤ 1 ∧ γ₂ j i lam = star (γ₂ i j lam)) ∧
  (∀ i j : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (star (γ₂ i j lam) * (g₀ lam i j - g₁ lam i j)).re = ‖g₀ lam i j - g₁ lam i j‖) ∧
  (∀ i j : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
    u lam * ‖g₀ lam i j - g₁ lam i j‖ = δ i j) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), ((u lam : ℂ) • M lam - W lam).PosSemidef) ∧
  (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
    (((u lam : ℂ) • M lam - W lam) * g₀ lam).trace.re = 0) ∧
  IntervalIntegrable (fun lam ↦ u lam * (M lam * g₁ lam).trace.re) volume (-Real.pi) Real.pi
/-- Unfolding of `SatisfiesKKTWeightedL1_4`. -/
lemma satisfiesKKTWeightedL1_4_iff (u : ℝ → ℝ) (g₁ W g₀ : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (δ β : Fin T → Fin T → ℝ) (γ₂ : Fin T → Fin T → ℝ → ℂ) :
    SatisfiesKKTWeightedL1_4 u g₁ W g₀ δ β γ₂ ↔
      let M : ℝ → Matrix (Fin T) (Fin T) ℂ :=
        fun lam ↦ Matrix.of fun i j ↦ (β i j : ℂ) * γ₂ i j lam
      (∀ i j : Fin T, 0 ≤ β i j ∧ β j i = β i j) ∧
      (∀ i j : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ‖γ₂ i j lam‖ ≤ 1 ∧ γ₂ j i lam = star (γ₂ i j lam)) ∧
      (∀ i j : Fin T, ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (star (γ₂ i j lam) * (g₀ lam i j - g₁ lam i j)).re = ‖g₀ lam i j - g₁ lam i j‖) ∧
      (∀ i j : Fin T, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        u lam * ‖g₀ lam i j - g₁ lam i j‖ = δ i j) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        ((u lam : ℂ) • M lam - W lam).PosSemidef) ∧
      (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (((u lam : ℂ) • M lam - W lam) * g₀ lam).trace.re = 0) ∧
      IntervalIntegrable (fun lam ↦ u lam * (M lam * g₁ lam).trace.re)
        volume (-Real.pi) Real.pi := Iff.rfl
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{f\varepsilon}^{3}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_DfEps_3 {d s : Fin r → ℕ} {μ : Fin r → ℤ} {ε p αf : ℝ}
    {B₁ : Matrix (Fin T) (Fin T) ℂ} {f₁ W f₀ f : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₁ : ℝ → ℝ}
    (hε : 0 ≤ ε) (hB₁ : B₁.PosSemidef) (hf₀ : f₀ ∈ ClassDfEps_3 d s μ ε B₁ f₁ p)
    (hkkt : SatisfiesKKTDfEps_3 d s μ ε B₁ f₁ W f₀ αf γ₁) (hf : f ∈ ClassDfEps_3 d s μ ε B₁ f₁ p)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * f lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * f₀ lam).trace.re := by
  obtain ⟨-, -, hfi0, hfeq0⟩ := hf₀; obtain ⟨hfsd, ⟨Wf, hWsd, hWf_eq⟩, hfi, hfeq⟩ := hf
  obtain ⟨hγ_le, hγ_cs, hM_psd, hM_cs, hγ_int⟩ := hkkt
  set w := gmSpectralWeight d s μ
  have hpt_f : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * f lam).trace.re ≤
      αf ^ 2 * (w lam * (B₁ * f lam).trace.re) +
        w lam * γ₁ lam * ((1 - ε) * (B₁ * f₁ lam).trace.re) := by
    filter_upwards [hfsd.1, hWsd.1, hWf_eq, hγ_le, hM_psd] with lam hf_p hW_p heq hγ hMp
    have hnn := re_trace_mul_nonneg_of_posSemidef hMp hf_p
    have hWnn := re_trace_mul_nonneg_of_posSemidef hB₁ hW_p
    have htr_ge : (1 - ε) * (B₁ * f₁ lam).trace.re ≤ (B₁ * f lam).trace.re := by
      have hre := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.re_ofReal_mul] at hre; nlinarith
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hnn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (gmSpectralWeight_nonneg d s μ lam) (sub_nonneg.mpr htr_ge)) hγ]
  have hpt_0 : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * f₀ lam).trace.re =
      αf ^ 2 * (w lam * (B₁ * f₀ lam).trace.re) +
        w lam * γ₁ lam * ((1 - ε) * (B₁ * f₁ lam).trace.re) := by
    filter_upwards [hγ_cs, hM_cs] with lam hcs1 hcs2
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hcs2
    linear_combination -hcs2 + w lam * hcs1
  have hle := intervalIntegral_mono_ae_Icc hint ((hfi.const_mul (αf ^ 2)).add hγ_int) hpt_f
  rw [intervalIntegral.integral_add (hfi.const_mul (αf ^ 2)) hγ_int,
    intervalIntegral.integral_const_mul] at hle
  have heq0 : ∫ lam in (-Real.pi)..Real.pi, (W lam * f₀ lam).trace.re =
      αf ^ 2 * (∫ lam in (-Real.pi)..Real.pi, w lam * (B₁ * f₀ lam).trace.re) +
        ∫ lam in (-Real.pi)..Real.pi, w lam * γ₁ lam * ((1 - ε) * (B₁ * f₁ lam).trace.re) := by
    rw [intervalIntegral_congr_ae_Icc_real hpt_0,
      intervalIntegral.integral_add (hfi0.const_mul (αf ^ 2)) hγ_int,
      intervalIntegral.integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left hle
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  rw [heq0]; nlinarith [hfeq, hfeq0]
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{f\varepsilon}^{1}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_DfEps_1 {d s : Fin r → ℕ} {μ : Fin r → ℤ} {ε p αf : ℝ}
    {f₁ W f₀ f : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₁ : ℝ → ℝ}
    (hε : 0 ≤ ε) (hf₀ : f₀ ∈ ClassDfEps_1 d s μ ε f₁ p)
    (hkkt : SatisfiesKKTDfEps_1 d s μ ε f₁ W f₀ αf γ₁) (hf : f ∈ ClassDfEps_1 d s μ ε f₁ p)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * f lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * f₀ lam).trace.re :=
  traceIntegral_le_of_kkt_DfEps_3 (B₁ := 1) hε Matrix.PosSemidef.one
    (by simpa [ClassDfEps_1, ClassDfEps_3] using hf₀)
    (by simpa [SatisfiesKKTDfEps_1, SatisfiesKKTDfEps_3] using hkkt)
    (by simpa [ClassDfEps_1, ClassDfEps_3] using hf) hint
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{f\varepsilon}^{2}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_DfEps_2 {d s : Fin r → ℕ} {μ : Fin r → ℤ} {ε : ℝ}
    {p αf : Fin T → ℝ} {f₁ W f₀ f : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₁ : Fin T → ℝ → ℝ}
    (hε : 0 ≤ ε) (hf₀ : f₀ ∈ ClassDfEps_2 d s μ ε f₁ p)
    (hkkt : SatisfiesKKTDfEps_2 d s μ ε f₁ W f₀ αf γ₁) (hf : f ∈ ClassDfEps_2 d s μ ε f₁ p)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * f lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * f₀ lam).trace.re := by
  obtain ⟨-, -, hfi0, hfeq0⟩ := hf₀; obtain ⟨hfsd, ⟨Wf, hWsd, hWf_eq⟩, hfi, hfeq⟩ := hf
  obtain ⟨hγ_le, hγ_cs, hM_psd, hM_cs, hγ_int⟩ := hkkt
  set w := gmSpectralWeight d s μ
  have hpt_f : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * f lam).trace.re ≤
      ∑ k : Fin T, (αf k ^ 2 * (w lam * (f lam k k).re) +
        w lam * γ₁ k lam * ((1 - ε) * (f₁ lam k k).re)) := by
    filter_upwards [hfsd.1, hWsd.1, ae_all_iff.mpr hWf_eq, ae_all_iff.mpr hγ_le, hM_psd]
      with lam hf_p hW_p heq hγ hMp
    have hnn := re_trace_mul_nonneg_of_posSemidef hMp hf_p
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, diag_smul_mul_trace_re] at hnn
    have hsum_le : ∑ k : Fin T, w lam * (αf k ^ 2 + γ₁ k lam) * (f lam k k).re ≤
        ∑ k : Fin T, (αf k ^ 2 * (w lam * (f lam k k).re) +
          w lam * γ₁ k lam * ((1 - ε) * (f₁ lam k k).re)) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hWnn := diag_re_nonneg_of_posSemidef hW_p k
        have hd_ge : (1 - ε) * (f₁ lam k k).re ≤ (f lam k k).re := by
          have hre := congrArg Complex.re (heq k)
          simp only [Complex.add_re, Complex.re_ofReal_mul] at hre; nlinarith
        nlinarith [mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (gmSpectralWeight_nonneg d s μ lam) (sub_nonneg.mpr hd_ge)) (hγ k)]
    linarith
  have hpt_0 : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * f₀ lam).trace.re =
      ∑ k : Fin T, (αf k ^ 2 * (w lam * (f₀ lam k k).re) +
        w lam * γ₁ k lam * ((1 - ε) * (f₁ lam k k).re)) := by
    filter_upwards [ae_all_iff.mpr hγ_cs, hM_cs] with lam hcs1 hcs2
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, diag_smul_mul_trace_re] at hcs2
    have hsum : ∑ k : Fin T, w lam * (αf k ^ 2 + γ₁ k lam) * (f₀ lam k k).re =
        ∑ k : Fin T, (αf k ^ 2 * (w lam * (f₀ lam k k).re) +
          w lam * γ₁ k lam * ((1 - ε) * (f₁ lam k k).re)) :=
      Finset.sum_congr rfl fun k _ ↦ by linear_combination w lam * hcs1 k
    linarith
  have hi_sum := intervalIntegrable_fun_sum (s := Finset.univ) fun k _ ↦
    ((hfi k).const_mul (αf k ^ 2)).add (hγ_int k)
  have hle := intervalIntegral_mono_ae_Icc hint hi_sum hpt_f
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ ((hfi k).const_mul _).add (hγ_int k)] at hle
  have heq0 : ∫ lam in (-Real.pi)..Real.pi, (W lam * f₀ lam).trace.re =
      ∑ k : Fin T, (αf k ^ 2 * (∫ lam in (-Real.pi)..Real.pi, w lam * (f₀ lam k k).re) +
        ∫ lam in (-Real.pi)..Real.pi, w lam * γ₁ k lam * ((1 - ε) * (f₁ lam k k).re)) := by
    rw [intervalIntegral_congr_ae_Icc_real hpt_0,
      intervalIntegral.integral_finsetSum fun k _ ↦ ((hfi0 k).const_mul _).add (hγ_int k)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_add ((hfi0 k).const_mul _) (hγ_int k),
        intervalIntegral.integral_const_mul]
  have hsum_eq : (∑ k : Fin T, ∫ lam in (-Real.pi)..Real.pi,
      (αf k ^ 2 * (w lam * (f lam k k).re) + w lam * γ₁ k lam * ((1 - ε) * (f₁ lam k k).re))) =
      ∫ lam in (-Real.pi)..Real.pi, (W lam * f₀ lam).trace.re := by
    rw [heq0]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_add ((hfi k).const_mul _) (hγ_int k),
      intervalIntegral.integral_const_mul,
      mul_left_cancel₀ (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))
        ((hfeq k).trans (hfeq0 k).symm)]
  exact mul_le_mul_of_nonneg_left (hle.trans (le_of_eq hsum_eq)) (inv_nonneg.mpr (by positivity))
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{f\varepsilon}^{4}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_DfEps_4 {d s : Fin r → ℕ} {μ : Fin r → ℤ} {ε : ℝ}
    {P A : Matrix (Fin T) (Fin T) ℂ} {f₁ W f₀ f Γ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hε : 0 ≤ ε) (hf₀ : f₀ ∈ ClassDfEps_4 d s μ ε f₁ P)
    (hkkt : SatisfiesKKTDfEps_4 d s μ ε f₁ W f₀ A Γ) (hf : f ∈ ClassDfEps_4 d s μ ε f₁ P)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * f lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * f lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * f₀ lam).trace.re := by
  obtain ⟨-, -, hfi0, hfeq0⟩ := hf₀; obtain ⟨hfsd, ⟨Wf, hWsd, hWf_eq⟩, hfi, hfeq⟩ := hf
  obtain ⟨hΓ_psd, hΓ_cs, hM_psd, hM_cs, hΓ_int⟩ := hkkt
  set w := gmSpectralWeight d s μ
  have hA_int : ∀ {X : ℝ → Matrix (Fin T) (Fin T) ℂ},
      (∀ i j, IntervalIntegrable (fun lam ↦ (w lam : ℂ) * X lam i j) volume (-Real.pi) Real.pi) →
      IntervalIntegrable (fun lam ↦ w lam * (A * X lam).trace.re) volume (-Real.pi) Real.pi := by
    intro X hXi
    rw [show (fun lam ↦ w lam * (A * X lam).trace.re) =
        fun lam ↦ ∑ i : Fin T, ∑ j : Fin T, (A i j * ((w lam : ℂ) * X lam j i)).re by
      funext lam
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [← Complex.re_ofReal_mul]; congr 1; ring]
    exact intervalIntegrable_fun_sum fun i _ ↦ intervalIntegrable_fun_sum fun j _ ↦
      ⟨((hXi j i).const_mul (A i j)).1.re, ((hXi j i).const_mul (A i j)).2.re⟩
  have hA_val : ∀ {X : ℝ → Matrix (Fin T) (Fin T) ℂ},
      (∀ i j, IntervalIntegrable (fun lam ↦ (w lam : ℂ) * X lam i j) volume (-Real.pi) Real.pi) →
      (∀ i j, ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ lam in (-Real.pi)..Real.pi, (w lam : ℂ) * X lam i j = P i j) →
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, w lam * (A * X lam).trace.re =
        (A * P).trace.re := by
    intro X hXi hXe
    have hci : IntervalIntegrable (fun lam ↦ ∑ i : Fin T, ∑ j : Fin T,
        A i j * ((w lam : ℂ) * X lam j i)) volume (-Real.pi) Real.pi :=
      intervalIntegrable_fun_sum fun i _ ↦ intervalIntegrable_fun_sum fun j _ ↦
        (hXi j i).const_mul (A i j)
    have hre : (∫ lam in (-Real.pi)..Real.pi, w lam * (A * X lam).trace.re) =
        Complex.reCLM (∫ lam in (-Real.pi)..Real.pi, ∑ i : Fin T, ∑ j : Fin T,
          A i j * ((w lam : ℂ) * X lam j i)) := by
      rw [← Complex.reCLM.intervalIntegral_comp_comm hci]
      exact intervalIntegral.integral_congr fun lam _ ↦ by
        simp only [Complex.reCLM_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Complex.re_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [← Complex.re_ofReal_mul]; congr 1; ring
    rw [hre, Complex.reCLM_apply, intervalIntegral.integral_finsetSum fun i _ ↦
      intervalIntegrable_fun_sum fun j _ ↦ (hXi j i).const_mul (A i j)]
    have hsum : (∑ i : Fin T, ∫ lam in (-Real.pi)..Real.pi, ∑ j : Fin T,
        A i j * ((w lam : ℂ) * X lam j i)) = ((2 * Real.pi : ℝ) : ℂ) * (A * P).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hXi j i).const_mul (A i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, ← hXe j i]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp [h2pi]
    rw [hsum, Complex.re_ofReal_mul, inv_mul_cancel_left₀ (by positivity)]
  have hpt_f : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * f lam).trace.re ≤
      w lam * (A * f lam).trace.re + (1 - ε) * w lam * (Γ lam * f₁ lam).trace.re := by
    filter_upwards [hfsd.1, hWsd.1, hWf_eq, hΓ_psd, hM_psd] with lam hf_p hW_p heq hΓp hMp
    have hnn := re_trace_mul_nonneg_of_posSemidef hMp hf_p
    have hΓnn := re_trace_mul_nonneg_of_posSemidef hΓp (show (f lam - ((1 - ε : ℝ) : ℂ) •
      f₁ lam).PosSemidef by rw [heq, add_sub_cancel_left, Complex.coe_smul]; exact hW_p.smul hε)
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.neg_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_neg,
      Complex.sub_re, Complex.add_re, Complex.neg_re, smul_eq_mul, Complex.re_ofReal_mul]
      at hnn hΓnn
    nlinarith [mul_nonneg (gmSpectralWeight_nonneg d s μ lam) hΓnn]
  have hpt_0 : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * f₀ lam).trace.re =
      w lam * (A * f₀ lam).trace.re + (1 - ε) * w lam * (Γ lam * f₁ lam).trace.re := by
    filter_upwards [hΓ_cs, hM_cs] with lam hcs1 hcs2
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.neg_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_neg,
      Complex.sub_re, Complex.add_re, Complex.neg_re, smul_eq_mul, Complex.re_ofReal_mul]
      at hcs1 hcs2
    linear_combination -hcs2 - w lam * hcs1
  have hle := intervalIntegral_mono_ae_Icc hint ((hA_int hfi).add hΓ_int) hpt_f
  rw [intervalIntegral.integral_add (hA_int hfi) hΓ_int] at hle
  have heq0 : ∫ lam in (-Real.pi)..Real.pi, (W lam * f₀ lam).trace.re =
      (∫ lam in (-Real.pi)..Real.pi, w lam * (A * f₀ lam).trace.re) +
        ∫ lam in (-Real.pi)..Real.pi, (1 - ε) * w lam * (Γ lam * f₁ lam).trace.re := by
    rw [intervalIntegral_congr_ae_Icc_real hpt_0,
      intervalIntegral.integral_add (hA_int hfi0) hΓ_int]
  have hmul := mul_le_mul_of_nonneg_left hle
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  rw [heq0]; rw [mul_add] at hmul ⊢; linarith [hA_val hfi hfeq, hA_val hfi0 hfeq0]
private lemma traceIntegral_le_of_kkt_weightedL1_3 {u : ℝ → ℝ} {δ β : ℝ}
    {B₂ : Matrix (Fin T) (Fin T) ℂ} {g₁ W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₂ : ℝ → ℝ}
    (hu_nn : ∀ lam, 0 ≤ u lam) (hkkt : SatisfiesKKTWeightedL1_3 u B₂ g₁ W g₀ δ β γ₂)
    (hg0_int : IntervalIntegrable (fun lam ↦ u lam * |(B₂ * (g₀ lam - g₁ lam)).trace.re|)
      volume (-Real.pi) Real.pi) (hgsd : IsSpectralDensity g)
    (hg_int : IntervalIntegrable (fun lam ↦ u lam * |(B₂ * (g lam - g₁ lam)).trace.re|)
      volume (-Real.pi) Real.pi)
    (hg_bd : (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      u lam * |(B₂ * (g lam - g₁ lam)).trace.re| ≤ δ)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re := by
  obtain ⟨hγ_le, hγ_al, hsat, hM_psd, hM_cs, hg1_int⟩ := hkkt
  have hpt_g : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * g lam).trace.re ≤
      β ^ 2 * (u lam * |(B₂ * (g lam - g₁ lam)).trace.re|) +
        u lam * (β ^ 2 * γ₂ lam) * (B₂ * g₁ lam).trace.re := by
    filter_upwards [hgsd.1, hγ_le, hM_psd] with lam hg_p hγ hMp
    have hnn := re_trace_mul_nonneg_of_posSemidef hMp hg_p
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hnn
    rw [show (B₂ * g lam).trace.re = (B₂ * (g lam - g₁ lam)).trace.re + (B₂ * g₁ lam).trace.re by
      simp [Matrix.mul_sub, Matrix.trace_sub]] at hnn
    have hcs : γ₂ lam * (B₂ * (g lam - g₁ lam)).trace.re ≤ |(B₂ * (g lam - g₁ lam)).trace.re| :=
      (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hγ
    nlinarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg (hu_nn lam) (sq_nonneg β))]
  have hpt_0 : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * g₀ lam).trace.re =
      β ^ 2 * (u lam * |(B₂ * (g₀ lam - g₁ lam)).trace.re|) +
        u lam * (β ^ 2 * γ₂ lam) * (B₂ * g₁ lam).trace.re := by
    filter_upwards [hγ_al, hM_cs] with lam hal hcs
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hcs
    rw [show (B₂ * g₀ lam).trace.re = (B₂ * (g₀ lam - g₁ lam)).trace.re + (B₂ * g₁ lam).trace.re by
      simp [Matrix.mul_sub, Matrix.trace_sub]] at hcs
    linear_combination -hcs + u lam * β ^ 2 * hal
  have hle := intervalIntegral_mono_ae_Icc hint ((hg_int.const_mul (β ^ 2)).add hg1_int) hpt_g
  rw [intervalIntegral.integral_add (hg_int.const_mul (β ^ 2)) hg1_int,
    intervalIntegral.integral_const_mul] at hle
  have heq0 : ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re =
      β ^ 2 * (∫ lam in (-Real.pi)..Real.pi, u lam * |(B₂ * (g₀ lam - g₁ lam)).trace.re|) +
        ∫ lam in (-Real.pi)..Real.pi, u lam * (β ^ 2 * γ₂ lam) * (B₂ * g₁ lam).trace.re := by
    rw [intervalIntegral_congr_ae_Icc_real hpt_0,
      intervalIntegral.integral_add (hg0_int.const_mul (β ^ 2)) hg1_int,
      intervalIntegral.integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left hle
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  rw [heq0]; nlinarith [mul_le_mul_of_nonneg_left hg_bd (sq_nonneg β), hsat]
private lemma traceIntegral_le_of_kkt_weightedL1_2 {u : ℝ → ℝ} {δ β : Fin T → ℝ}
    {g₁ W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₂ : Fin T → ℝ → ℝ}
    (hu_nn : ∀ lam, 0 ≤ u lam) (hkkt : SatisfiesKKTWeightedL1_2 u g₁ W g₀ δ β γ₂)
    (hg0_int : ∀ k, IntervalIntegrable (fun lam ↦ u lam * |(g₀ lam k k - g₁ lam k k).re|)
      volume (-Real.pi) Real.pi) (hgsd : IsSpectralDensity g)
    (hg_int : ∀ k, IntervalIntegrable (fun lam ↦ u lam * |(g lam k k - g₁ lam k k).re|)
      volume (-Real.pi) Real.pi)
    (hg_bd : ∀ k, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      u lam * |(g lam k k - g₁ lam k k).re| ≤ δ k)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re := by
  obtain ⟨hγ_le, hγ_al, hsat, hM_psd, hM_cs, hg1_int⟩ := hkkt
  have hpt_g : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * g lam).trace.re ≤
      ∑ k : Fin T, (β k ^ 2 * (u lam * |(g lam k k - g₁ lam k k).re|) +
        u lam * (β k ^ 2 * γ₂ k lam) * (g₁ lam k k).re) := by
    filter_upwards [hgsd.1, ae_all_iff.mpr hγ_le, hM_psd] with lam hg_p hγ hMp
    have hnn := re_trace_mul_nonneg_of_posSemidef hMp hg_p
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, diag_smul_mul_trace_re] at hnn
    have hsum : ∑ k : Fin T, u lam * (β k ^ 2 * γ₂ k lam) * (g lam k k).re ≤
        ∑ k : Fin T, (β k ^ 2 * (u lam * |(g lam k k - g₁ lam k k).re|) +
          u lam * (β k ^ 2 * γ₂ k lam) * (g₁ lam k k).re) := Finset.sum_le_sum fun k _ ↦ by
      rw [show (g lam k k).re = (g lam k k - g₁ lam k k).re + (g₁ lam k k).re by simp]
      have hcs : γ₂ k lam * (g lam k k - g₁ lam k k).re ≤ |(g lam k k - g₁ lam k k).re| :=
        (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hγ k)
      nlinarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg (hu_nn lam) (sq_nonneg (β k)))]
    linarith
  have hpt_0 : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * g₀ lam).trace.re =
      ∑ k : Fin T, (β k ^ 2 * (u lam * |(g₀ lam k k - g₁ lam k k).re|) +
        u lam * (β k ^ 2 * γ₂ k lam) * (g₁ lam k k).re) := by
    filter_upwards [ae_all_iff.mpr hγ_al, hM_cs] with lam hal hcs
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, diag_smul_mul_trace_re] at hcs
    have hsum : ∑ k : Fin T, u lam * (β k ^ 2 * γ₂ k lam) * (g₀ lam k k).re =
        ∑ k : Fin T, (β k ^ 2 * (u lam * |(g₀ lam k k - g₁ lam k k).re|) +
          u lam * (β k ^ 2 * γ₂ k lam) * (g₁ lam k k).re) := Finset.sum_congr rfl fun k _ ↦ by
      rw [show (g₀ lam k k).re = (g₀ lam k k - g₁ lam k k).re + (g₁ lam k k).re by simp]
      linear_combination u lam * β k ^ 2 * hal k
    linarith
  have hi_sum := intervalIntegrable_fun_sum (s := Finset.univ) fun k _ ↦
    ((hg_int k).const_mul (β k ^ 2)).add (hg1_int k)
  have hle := intervalIntegral_mono_ae_Icc hint hi_sum hpt_g
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ ((hg_int k).const_mul _).add (hg1_int k)] at hle
  have heq0 : ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re =
      ∑ k : Fin T, (β k ^ 2 * (∫ lam in (-Real.pi)..Real.pi, u lam * |(g₀ lam k k - g₁ lam k k).re|)
        + ∫ lam in (-Real.pi)..Real.pi, u lam * (β k ^ 2 * γ₂ k lam) * (g₁ lam k k).re) := by
    rw [intervalIntegral_congr_ae_Icc_real hpt_0,
      intervalIntegral.integral_finsetSum fun k _ ↦ ((hg0_int k).const_mul _).add (hg1_int k)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_add ((hg0_int k).const_mul _) (hg1_int k),
        intervalIntegral.integral_const_mul]
  have hsum_le : (2 * Real.pi)⁻¹ * (∑ k : Fin T, ∫ lam in (-Real.pi)..Real.pi,
      (β k ^ 2 * (u lam * |(g lam k k - g₁ lam k k).re|) +
        u lam * (β k ^ 2 * γ₂ k lam) * (g₁ lam k k).re)) ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re := by
    rw [heq0, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [intervalIntegral.integral_add ((hg_int k).const_mul _) (hg1_int k),
      intervalIntegral.integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hg_bd k) (sq_nonneg (β k)), hsat k]
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by positivity))).trans hsum_le
private lemma traceIntegral_le_of_kkt_weightedL1_4 {u : ℝ → ℝ} {δ β : Fin T → Fin T → ℝ}
    {g₁ W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₂ : Fin T → Fin T → ℝ → ℂ}
    (hu_nn : ∀ lam, 0 ≤ u lam) (hkkt : SatisfiesKKTWeightedL1_4 u g₁ W g₀ δ β γ₂)
    (hg0_int : ∀ i j, IntervalIntegrable (fun lam ↦ u lam * ‖g₀ lam i j - g₁ lam i j‖)
      volume (-Real.pi) Real.pi) (hgsd : IsSpectralDensity g)
    (hg_int : ∀ i j, IntervalIntegrable (fun lam ↦ u lam * ‖g lam i j - g₁ lam i j‖)
      volume (-Real.pi) Real.pi)
    (hg_bd : ∀ i j, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      u lam * ‖g lam i j - g₁ lam i j‖ ≤ δ i j)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re := by
  obtain ⟨hβ, hγ_h, hγ_al, hsat, hM_psd, hM_cs, hg1_int⟩ := hkkt
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦ Matrix.of fun i j ↦ (β i j : ℂ) * γ₂ i j lam
  have hM_tr : ∀ (lam : ℝ) (D : Matrix (Fin T) (Fin T) ℂ),
      (∀ i j, γ₂ j i lam = star (γ₂ i j lam)) → (M lam * D).trace.re =
        ∑ i : Fin T, ∑ j : Fin T, β i j * (star (γ₂ i j lam) * D i j).re := fun lam D hsym ↦ by
    have heq : (M lam * D).trace.re = ∑ i : Fin T, ∑ j : Fin T,
        ((β i j : ℂ) * γ₂ i j lam * D j i).re := by simp [M, Matrix.trace, Matrix.diag,
      Matrix.mul_apply]
    rw [heq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, Complex.re_ofReal_mul, (hβ j i).2, hsym j i]
  have hpt_g : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * g lam).trace.re ≤
      (∑ i : Fin T, ∑ j : Fin T, β i j * (u lam * ‖g lam i j - g₁ lam i j‖)) +
        u lam * (M lam * g₁ lam).trace.re := by
    filter_upwards [hgsd.1, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hγ_h i), hM_psd]
      with lam hg_p hγ hMp
    have hnn := re_trace_mul_nonneg_of_posSemidef hMp hg_p
    change 0 ≤ (((u lam : ℂ) • M lam - W lam) * g lam).trace.re at hnn
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hnn
    rw [show (M lam * g lam).trace.re =
        (M lam * (g lam - g₁ lam)).trace.re + (M lam * g₁ lam).trace.re by
      simp [Matrix.mul_sub, Matrix.trace_sub]] at hnn
    have hD_le : (M lam * (g lam - g₁ lam)).trace.re ≤
        ∑ i : Fin T, ∑ j : Fin T, β i j * ‖g lam i j - g₁ lam i j‖ := by
      rw [hM_tr lam _ fun i j ↦ (hγ i j).2]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left ?_ (hβ i j).1
      calc (star (γ₂ i j lam) * (g lam i j - g₁ lam i j)).re
          ≤ ‖star (γ₂ i j lam) * (g lam i j - g₁ lam i j)‖ := Complex.re_le_norm _
        _ = ‖γ₂ i j lam‖ * ‖g lam i j - g₁ lam i j‖ := by rw [norm_mul, norm_star]
        _ ≤ 1 * ‖g lam i j - g₁ lam i j‖ := mul_le_mul_of_nonneg_right (hγ i j).1 (norm_nonneg _)
        _ = ‖g lam i j - g₁ lam i j‖ := one_mul _
    have hmul_u := mul_le_mul_of_nonneg_left hD_le (hu_nn lam)
    simp_rw [Finset.mul_sum] at hmul_u
    have hrew : (∑ i : Fin T, ∑ j : Fin T, u lam * (β i j * ‖g lam i j - g₁ lam i j‖)) =
        ∑ i : Fin T, ∑ j : Fin T, β i j * (u lam * ‖g lam i j - g₁ lam i j‖) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hpt_0 : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (W lam * g₀ lam).trace.re =
      (∑ i : Fin T, ∑ j : Fin T, β i j * (u lam * ‖g₀ lam i j - g₁ lam i j‖)) +
        u lam * (M lam * g₁ lam).trace.re := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hγ_h i),
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hγ_al i), hM_cs] with lam hγ hal hcs
    change (((u lam : ℂ) • M lam - W lam) * g₀ lam).trace.re = 0 at hcs
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hcs
    rw [show (M lam * g₀ lam).trace.re =
        (M lam * (g₀ lam - g₁ lam)).trace.re + (M lam * g₁ lam).trace.re by
      simp [Matrix.mul_sub, Matrix.trace_sub]] at hcs
    have hD_eq : (M lam * (g₀ lam - g₁ lam)).trace.re =
        ∑ i : Fin T, ∑ j : Fin T, β i j * ‖g₀ lam i j - g₁ lam i j‖ := by
      rw [hM_tr lam _ fun i j ↦ (hγ i j).2]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.sub_apply, hal i j]
    have hrew : u lam * (∑ i : Fin T, ∑ j : Fin T, β i j * ‖g₀ lam i j - g₁ lam i j‖) =
        ∑ i : Fin T, ∑ j : Fin T, β i j * (u lam * ‖g₀ lam i j - g₁ lam i j‖) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hD_eq, mul_add, hrew] at hcs; linarith
  have hi_g := intervalIntegrable_fun_sum (s := Finset.univ) fun i _ ↦
    intervalIntegrable_fun_sum (s := Finset.univ) fun j _ ↦ (hg_int i j).const_mul (β i j)
  have hi_0 := intervalIntegrable_fun_sum (s := Finset.univ) fun i _ ↦
    intervalIntegrable_fun_sum (s := Finset.univ) fun j _ ↦ (hg0_int i j).const_mul (β i j)
  have hle := intervalIntegral_mono_ae_Icc hint (hi_g.add hg1_int) hpt_g
  rw [intervalIntegral.integral_add hi_g hg1_int] at hle
  have heq0 : ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re =
      (∫ lam in (-Real.pi)..Real.pi, ∑ i : Fin T, ∑ j : Fin T,
        β i j * (u lam * ‖g₀ lam i j - g₁ lam i j‖)) +
        ∫ lam in (-Real.pi)..Real.pi, u lam * (M lam * g₁ lam).trace.re := by
    rw [intervalIntegral_congr_ae_Icc_real hpt_0, intervalIntegral.integral_add hi_0 hg1_int]
  have hsum_le : (2 * Real.pi)⁻¹ * (∫ lam in (-Real.pi)..Real.pi, ∑ i : Fin T, ∑ j : Fin T,
      β i j * (u lam * ‖g lam i j - g₁ lam i j‖)) ≤
      (2 * Real.pi)⁻¹ * (∫ lam in (-Real.pi)..Real.pi, ∑ i : Fin T, ∑ j : Fin T,
        β i j * (u lam * ‖g₀ lam i j - g₁ lam i j‖)) := by
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ intervalIntegrable_fun_sum fun j _ ↦
        (hg_int i j).const_mul (β i j),
      intervalIntegral.integral_finsetSum fun i _ ↦ intervalIntegrable_fun_sum fun j _ ↦
        (hg0_int i j).const_mul (β i j), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hg_int i j).const_mul (β i j),
      intervalIntegral.integral_finsetSum fun j _ ↦ (hg0_int i j).const_mul (β i j),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mul_left_comm (2 * Real.pi)⁻¹ (β i j), mul_left_comm (2 * Real.pi)⁻¹ (β i j), hsat i j]
    exact mul_le_mul_of_nonneg_left (hg_bd i j) (hβ i j).1
  have hmul := mul_le_mul_of_nonneg_left hle
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  rw [heq0]; rw [mul_add] at hmul ⊢; linarith
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{g1\delta}^{3}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_Dg1Delta_3 {δ β : ℝ} {B₂ : Matrix (Fin T) (Fin T) ℂ}
    {g₁ W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₂ : ℝ → ℝ}
    (hg₀ : g₀ ∈ ClassDg1Delta_3 B₂ g₁ δ)
    (hkkt : SatisfiesKKTWeightedL1_3 (fun _ ↦ 1) B₂ g₁ W g₀ δ β γ₂)
    (hg : g ∈ ClassDg1Delta_3 B₂ g₁ δ)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re :=
  traceIntegral_le_of_kkt_weightedL1_3 (fun _ ↦ zero_le_one) hkkt (by simpa using hg₀.2.1) hg.1
    (by simpa using hg.2.1) (by simpa using hg.2.2) hint
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{g1\delta}^{1}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_Dg1Delta_1 {δ β : ℝ} {g₁ W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {γ₂ : ℝ → ℝ} (hg₀ : g₀ ∈ ClassDg1Delta_1 g₁ δ)
    (hkkt : SatisfiesKKTWeightedL1_1 (fun _ ↦ 1) g₁ W g₀ δ β γ₂) (hg : g ∈ ClassDg1Delta_1 g₁ δ)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re :=
  traceIntegral_le_of_kkt_Dg1Delta_3 (B₂ := 1)
    (by simpa [ClassDg1Delta_1, ClassDg1Delta_3] using hg₀)
    (by simpa [SatisfiesKKTWeightedL1_1, SatisfiesKKTWeightedL1_3] using hkkt)
    (by simpa [ClassDg1Delta_1, ClassDg1Delta_3] using hg) hint
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{g1\delta}^{2}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_Dg1Delta_2 {δ β : Fin T → ℝ}
    {g₁ W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₂ : Fin T → ℝ → ℝ}
    (hg₀ : g₀ ∈ ClassDg1Delta_2 g₁ δ)
    (hkkt : SatisfiesKKTWeightedL1_2 (fun _ ↦ 1) g₁ W g₀ δ β γ₂) (hg : g ∈ ClassDg1Delta_2 g₁ δ)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re :=
  traceIntegral_le_of_kkt_weightedL1_2 (fun _ ↦ zero_le_one) hkkt (fun k ↦ by simpa using hg₀.2.1 k)
    hg.1 (fun k ↦ by simpa using hg.2.1 k) (fun k ↦ by simpa using hg.2.2 k) hint
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{g1\delta}^{4}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_Dg1Delta_4 {δ β : Fin T → Fin T → ℝ}
    {g₁ W g₀ g : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₂ : Fin T → Fin T → ℝ → ℂ}
    (hg₀ : g₀ ∈ ClassDg1Delta_4 g₁ δ) (hkkt : SatisfiesKKTWeightedL1_4 (fun _ ↦ 1) g₁ W g₀ δ β γ₂)
    (hg : g ∈ ClassDg1Delta_4 g₁ δ)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * g lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * g₀ lam).trace.re :=
  traceIntegral_le_of_kkt_weightedL1_4 (fun _ ↦ zero_le_one) hkkt
    (fun i j ↦ by simpa using hg₀.2.1 i j) hg.1 (fun i j ↦ by simpa using hg.2.1 i j)
    (fun i j ↦ by simpa using hg.2.2 i j) hint
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{p1\delta}^{3}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_Dp1Delta_3 {d s : Fin r → ℕ} {μ : Fin r → ℤ} {δ β : ℝ}
    {B₂ : Matrix (Fin T) (Fin T) ℂ} {p₁ W p₀ p : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₂ : ℝ → ℝ}
    (hp₀ : p₀ ∈ ClassDp1Delta_3 d s μ B₂ p₁ δ)
    (hkkt : SatisfiesKKTWeightedL1_3 (gmSpectralWeight d s μ) B₂ p₁ W p₀ δ β γ₂)
    (hp : p ∈ ClassDp1Delta_3 d s μ B₂ p₁ δ)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * p lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * p lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * p₀ lam).trace.re :=
  traceIntegral_le_of_kkt_weightedL1_3 (gmSpectralWeight_nonneg d s μ) hkkt hp₀.2.1 hp.1
    hp.2.1 hp.2.2 hint
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{p1\delta}^{1}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_Dp1Delta_1 {d s : Fin r → ℕ} {μ : Fin r → ℤ} {δ β : ℝ}
    {p₁ W p₀ p : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₂ : ℝ → ℝ} (hp₀ : p₀ ∈ ClassDp1Delta_1 d s μ p₁ δ)
    (hkkt : SatisfiesKKTWeightedL1_1 (gmSpectralWeight d s μ) p₁ W p₀ δ β γ₂)
    (hp : p ∈ ClassDp1Delta_1 d s μ p₁ δ)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * p lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * p lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * p₀ lam).trace.re :=
  traceIntegral_le_of_kkt_Dp1Delta_3 (B₂ := 1)
    (by simpa [ClassDp1Delta_1, ClassDp1Delta_3] using hp₀)
    (by simpa [SatisfiesKKTWeightedL1_1, SatisfiesKKTWeightedL1_3] using hkkt)
    (by simpa [ClassDp1Delta_1, ClassDp1Delta_3] using hp) hint
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{p1\delta}^{2}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_Dp1Delta_2 {d s : Fin r → ℕ} {μ : Fin r → ℤ} {δ β : Fin T → ℝ}
    {p₁ W p₀ p : ℝ → Matrix (Fin T) (Fin T) ℂ} {γ₂ : Fin T → ℝ → ℝ}
    (hp₀ : p₀ ∈ ClassDp1Delta_2 d s μ p₁ δ)
    (hkkt : SatisfiesKKTWeightedL1_2 (gmSpectralWeight d s μ) p₁ W p₀ δ β γ₂)
    (hp : p ∈ ClassDp1Delta_2 d s μ p₁ δ)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * p lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * p lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * p₀ lam).trace.re :=
  traceIntegral_le_of_kkt_weightedL1_2 (gmSpectralWeight_nonneg d s μ) hkkt hp₀.2.1 hp.1
    hp.2.1 hp.2.2 hint
/-- General-$T$ trace-integral maximality on $\mathcal{D}_{p1\delta}^{4}$ from PSD-cone KKT. -/
theorem traceIntegral_le_of_kkt_Dp1Delta_4 {d s : Fin r → ℕ} {μ : Fin r → ℤ}
    {δ β : Fin T → Fin T → ℝ} {p₁ W p₀ p : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {γ₂ : Fin T → Fin T → ℝ → ℂ} (hp₀ : p₀ ∈ ClassDp1Delta_4 d s μ p₁ δ)
    (hkkt : SatisfiesKKTWeightedL1_4 (gmSpectralWeight d s μ) p₁ W p₀ δ β γ₂)
    (hp : p ∈ ClassDp1Delta_4 d s μ p₁ δ)
    (hint : IntervalIntegrable (fun lam ↦ (W lam * p lam).trace.re) volume (-Real.pi) Real.pi) :
    (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * p lam).trace.re ≤
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (W lam * p₀ lam).trace.re :=
  traceIntegral_le_of_kkt_weightedL1_4 (gmSpectralWeight_nonneg d s μ) hkkt hp₀.2.1 hp.1
    hp.2.1 hp.2.2 hint
end PSDConeKKT
end Papers.arxiv_2511_04905
