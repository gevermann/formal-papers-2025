module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.CorrelationWick

/-!
# Section 4.3 Correlation Theorems and Section 4.4 Bipartite Field-Flip Evenness

Formalizes Theorems 4.3 and 4.4 (Section 4.3 and Appendices A.3–A.4) together with the
bipartite field-flip evenness identities of Section 4.4 from Detlef Lehmann, *Thermodynamics of
the Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation*
(`arXiv:2511.13581v1`), proved entirely under standard Lean axioms:

- **Boltzmann-Gaussian Monte Carlo expectation API** (Section 4.3):
  `weightedMCExpect`, `complexMCExpect`, `reducedGaussianMeasure`, `w1BoltzmannWeight`,
  `w2BoltzmannWeight`, `integral_pos_of_pos_integrable`, `integral_w1BoltzmannWeight_one`,
  and `integral_w2BoltzmannWeight_one`.
- **Theorems 4.3(a, b) and 4.4(a, b) (pathwise & weighted expectations)**
  (Section 4.3 & Appendices A.3–A.4):
  `theorem_4_3_a_pathwise`, `theorem_4_3_a_expect`, `theorem_4_3_b_pathwise`,
  `theorem_4_3_b_antiferro_pathwise`, `theorem_4_3_b_expect`,
  `theorem_4_3_b_antiferro_expect`, `theorem_4_4_a_pathwise`,
  `theorem_4_4_a_attractive_pathwise`, `theorem_4_4_a_expect`,
  `theorem_4_4_a_attractive_expect`, `w2_halfFilling_mul_vanish`,
  `pairWickTerm2_w2_halfFilling_eq_zero`, `theorem_4_4_b_pathwise`, and
  `theorem_4_4_b_expect`.
- **Bipartite field-flip evenness** (Section 4.4, lines 1647–1648):
  `w1HalfFillingSeq_neg_field`, `w1HalfFillingEnergyW_neg_signMat_conj`,
  `w1HalfFillingSeq_energy_neg_field`, `w1ODETraj_energy_neg`, `w1Traj_energy_neg`,
  `w1BoltzmannWeight_neg`, `zeroTempActionW1_neg`, `BipartitePartition.diagSignMat`,
  `w2HalfFillingZeroRSSeq_neg_field`, `w2HalfFillingEnergyW_neg_diagSignMat_conj`,
  `w2HalfFillingZeroRSSeq_energy_neg_field`, `w2ODETraj_energy_neg`, `w2Traj_energy_neg`,
  `w2BoltzmannWeight_neg`, and `zeroTempActionW2_neg`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

local notation:max "CMat " Γ:arg => Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ
local notation:max "RMat " Γ:arg => Matrix (SpinSite Γ) (SpinSite Γ) ℝ

section ImportedDefAPI

private lemma chiOn_apply_eq {Γ : Type*} (P : BipartitePartition Γ) (i j : Γ) :
    P.chiOn i j = by classical exact if (P.isA i ↔ P.isA j) then 1 else 0 := by rfl

private lemma chiOff_apply_eq {Γ : Type*} (P : BipartitePartition Γ) (i j : Γ) :
    P.chiOff i j = by classical exact if (P.isA i ↔ P.isA j) then 0 else 1 := by rfl

private lemma w1Traj_zero {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) :
    w1Traj ε u dt φ 0 = ⟨0, 0⟩ := by rfl

private lemma w2Traj_zero {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) :
    w2Traj ε u εu dt ξ 0 = ⟨0, 0⟩ := by rfl

private lemma w1HalfFillingEnergyW_eq {Γ : Type*} [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u : ℝ) (ρUp : Matrix Γ Γ ℝ) :
    w1HalfFillingEnergyW ε u ρUp =
      Matrix.trace (ε * ρUp) - (|u| / 4) * ∑ j : Γ, (ρUp j j) ^ 2 := by rfl

private lemma w2HalfFillingEnergyW_eq {Γ : Type*} [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u : ℝ) (ρUpUp ρUpDown : Matrix Γ Γ ℝ) :
    w2HalfFillingEnergyW ε u ρUpUp ρUpDown =
      Matrix.trace (ε * ρUpUp) - (|u| / 4) * ∑ j : Γ, (ρUpDown j j) ^ 2 := by rfl

private lemma w1HalfFillingDh_eq {Γ : Type*} [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : Γ → ℝ) (ρUp : Matrix Γ Γ ℝ) :
    w1HalfFillingDh ε u dt dx ρUp =
      -(dt • ε) + ((|u| * dt / 2) • diagExtract ρUp) -
        Real.sqrt |u| • Matrix.diagonal dx := by rfl

private lemma w1HalfFillingStepRho_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (dh ρUp FUp : Matrix Γ Γ ℝ) :
    w1HalfFillingStepRho dh ρUp FUp =
      (1 / 2 : ℝ) • ((1 - FUp) * dh * (1 + FUp) - ρUp * dh * ρUp) := by rfl

private lemma w1HalfFillingStepF_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (dh ρUp FUp : Matrix Γ Γ ℝ) :
    w1HalfFillingStepF dh ρUp FUp =
      (1 / 2 : ℝ) • ((1 - FUp) * dh * ρUp - ((1 - FUp) * dh * ρUp)ᵀ) := by rfl

private lemma w1HalfFillingStep_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : Γ → ℝ) (S : W1UpPair Γ) :
    w1HalfFillingStep ε u dt dx S =
      let dh := w1HalfFillingDh ε u dt dx S.rhoUp
      ⟨S.rhoUp + w1HalfFillingStepRho dh S.rhoUp S.fUp,
        S.fUp + w1HalfFillingStepF dh S.rhoUp S.fUp⟩ := by rfl

private lemma w1HalfFillingSeq_zero {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : ℕ → Γ → ℝ) :
    w1HalfFillingSeq ε u dt dx 0 = ⟨0, 0⟩ := by rfl

private lemma w1HalfFillingSeq_succ {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : ℕ → Γ → ℝ) (n : ℕ) :
    w1HalfFillingSeq ε u dt dx (n + 1) =
      w1HalfFillingStep ε u dt (dx n) (w1HalfFillingSeq ε u dt dx n) := by rfl

private lemma w2HalfFillingZeroRSDh_eq {Γ : Type*} [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (dy : Γ → ℝ) (ρ : RMat Γ) :
    w2HalfFillingZeroRSDh ε u εu dt dy ρ =
      -(dt • ofSpinBlocks ε 0 0 ε) +
        ((|u| * dt / 2) • ofSpinBlocks 0 (diagExtract (spinBlock ρ .up .down))
          (εu • diagExtract (spinBlock ρ .up .down)) 0) -
        Real.sqrt |u| • ofSpinBlocks 0 (Matrix.diagonal dy)
          (εu • Matrix.diagonal dy) 0 := by rfl

private lemma w2HalfFillingStepRho_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (dh ρ F : RMat Γ) :
    w2HalfFillingStepRho dh ρ F =
      let Ft := swapP * F * swapP
      (1 / 2 : ℝ) • ((1 - F) * dh * (1 + Ft) - ρ * dhᵀ * ρ) := by rfl

private lemma w2HalfFillingZeroRSStepF_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (dh ρ F : RMat Γ) :
    w2HalfFillingZeroRSStepF dh ρ F =
      (1 / 2 : ℝ) • ((1 - F) * dh * ρᵀ - ((1 - F) * dh * ρᵀ)ᵀ) := by rfl

private lemma w2HalfFillingZeroRSStep_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (dy : Γ → ℝ) (S : W2SpinPair Γ) :
    w2HalfFillingZeroRSStep ε u εu dt dy S =
      let dh := w2HalfFillingZeroRSDh ε u εu dt dy S.rho
      ⟨S.rho + w2HalfFillingStepRho dh S.rho S.f,
        S.f + w2HalfFillingZeroRSStepF dh S.rho S.f⟩ := by rfl

private lemma w2HalfFillingZeroRSSeq_zero {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (dy : ℕ → Γ → ℝ) :
    w2HalfFillingZeroRSSeq ε u εu dt dy 0 = ⟨0, 0⟩ := by rfl

private lemma w2HalfFillingZeroRSSeq_succ {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (dy : ℕ → Γ → ℝ) (n : ℕ) :
    w2HalfFillingZeroRSSeq ε u εu dt dy (n + 1) =
      w2HalfFillingZeroRSStep ε u εu dt (dy n)
        (w2HalfFillingZeroRSSeq ε u εu dt dy n) := by rfl

private lemma finExtend_eq {Γ : Type*} {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    finExtend φ n = if h : n < k then φ ⟨n, h⟩ else 0 := by rfl

private lemma w1Traj_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    w1Traj ε u dt φ n =
      w1HalfFillingSeq ε u dt (fun m ↦ Real.sqrt dt • finExtend φ m) n := by rfl

private lemma w1ODETraj_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    w1ODETraj ε u dt φ n =
      w1HalfFillingSeq ε u dt (fun m ↦ dt • finExtend φ m) n := by rfl

private lemma w2Traj_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) (n : ℕ) :
    w2Traj ε u εu dt ξ n =
      w2HalfFillingZeroRSSeq ε u εu dt (fun m ↦ Real.sqrt dt • finExtend ξ m) n := by rfl

private lemma w2ODETraj_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) (n : ℕ) :
    w2ODETraj ε u εu dt ξ n =
      w2HalfFillingZeroRSSeq ε u εu dt (fun m ↦ dt • finExtend ξ m) n := by rfl

private lemma zeroTempActionW1_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) :
    zeroTempActionW1 ε u dt φ =
      (1 / ((k : ℝ) * dt)) * ∑ ℓ : Fin k,
        ((1 / 2 : ℝ) * ∑ j : Γ, (φ ℓ j) ^ 2 +
          w1HalfFillingEnergyW ε u (w1ODETraj ε u dt φ ℓ.1).rhoUp) * dt := by rfl

private lemma zeroTempActionW2_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) :
    zeroTempActionW2 ε u εu dt ξ =
      (1 / ((k : ℝ) * dt)) * ∑ ℓ : Fin k,
        ((1 / 2 : ℝ) * ∑ j : Γ, (ξ ℓ j) ^ 2 +
          let ρ := (w2ODETraj ε u εu dt ξ ℓ.1).rho
          w2HalfFillingEnergyW ε u (spinBlock ρ .up .up) (spinBlock ρ .up .down)) * dt := by rfl

end ImportedDefAPI

/-! ### 1. Boltzmann-Gaussian Expectations and Half-Filling Correlation Theorems

Corresponds to Section 4.3 (Theorems 4.3 and 4.4) and Appendices A.3–A.4. -/

section ExpectationAPI

/-- Weighted Monte Carlo expectation $\langle F \rangle = \int F w \, d\mu / \int w \, d\mu$
for real observables. -/
def weightedMCExpect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (weight F : Ω → ℝ) : ℝ :=
  (∫ ω, F ω * weight ω ∂μ) / (∫ ω, weight ω ∂μ)

theorem weightedMCExpect_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight F : Ω → ℝ) :
    weightedMCExpect μ weight F = (∫ ω, F ω * weight ω ∂μ) / (∫ ω, weight ω ∂μ) := by rfl

/-- Weighted Monte Carlo expectation for complex observables. -/
def complexMCExpect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Ω → ℝ) (F : Ω → ℂ) : ℂ :=
  (∫ ω, F ω * (weight ω : ℂ) ∂μ) / ((∫ ω, weight ω ∂μ : ℝ) : ℂ)

theorem complexMCExpect_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Ω → ℝ) (F : Ω → ℂ) :
    complexMCExpect μ weight F =
      (∫ ω, F ω * (weight ω : ℂ) ∂μ) / ((∫ ω, weight ω ∂μ : ℝ) : ℂ) := by rfl

/-- Standard Gaussian product measure $dP_k$ on $\mathbb{R}^{k|\Gamma|}$. -/
def reducedGaussianMeasure (Γ : Type*) [Fintype Γ] (k : ℕ) : Measure (Fin k → Γ → ℝ) :=
  Measure.pi fun _ : Fin k ↦ siteGaussianMeasure Γ

theorem reducedGaussianMeasure_def (Γ : Type*) [Fintype Γ] (k : ℕ) :
    reducedGaussianMeasure Γ k = Measure.pi fun _ : Fin k ↦ siteGaussianMeasure Γ := by rfl

/-- The $k$-step real Gaussian path measure `reducedGaussianMeasure Γ k` is a probability
measure. -/
instance instIsProbabilityMeasureReducedGaussian (Γ : Type*) [Fintype Γ] (k : ℕ) :
    IsProbabilityMeasure (reducedGaussianMeasure Γ k) := by
  rw [reducedGaussianMeasure_def]; infer_instance

/-- Boltzmann path weight $\exp(-\sum_{\ell=0}^{k-1} W(\rho_{t_\ell}) \, dt)$ along `w1Traj`. -/
def w1BoltzmannWeight {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) : ℝ :=
  Real.exp (-∑ ℓ : Fin k, w1HalfFillingEnergyW ε u (w1Traj ε u dt φ ℓ.1).rhoUp * dt)

theorem w1BoltzmannWeight_def {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) :
    w1BoltzmannWeight ε u dt φ =
      Real.exp (-∑ ℓ : Fin k, w1HalfFillingEnergyW ε u (w1Traj ε u dt φ ℓ.1).rhoUp * dt) := by rfl

/-- Boltzmann path weight $\exp(-\sum_{\ell=0}^{k-1} W(\rho_{t_\ell}) \, dt)$ along `w2Traj`. -/
def w2BoltzmannWeight {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) : ℝ :=
  Real.exp (-∑ ℓ : Fin k,
    let ρ := (w2Traj ε u εu dt ξ ℓ.1).rho
    w2HalfFillingEnergyW ε u (spinBlock ρ .up .up) (spinBlock ρ .up .down) * dt)

theorem w2BoltzmannWeight_def {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) :
    w2BoltzmannWeight ε u εu dt ξ =
      Real.exp (-∑ ℓ : Fin k,
        let ρ := (w2Traj ε u εu dt ξ ℓ.1).rho
        w2HalfFillingEnergyW ε u (spinBlock ρ .up .up) (spinBlock ρ .up .down) * dt) := by rfl

/-- Unconditional positivity $0 < \int w \, d\mu$ for any integrable strictly positive weight
on a nonzero measure space. -/
theorem integral_pos_of_pos_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [NeZero μ]
    {weight : Ω → ℝ} (hpos : ∀ ω, 0 < weight ω) (hint : Integrable weight μ) :
    0 < ∫ ω, weight ω ∂μ := by
  have hsupp : Function.support weight = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦ (hpos ω).ne'
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos ω).le) hint, hsupp,
    Measure.measure_univ_pos]
  exact NeZero.ne μ

/-- Non-vacuity for $k = 1$ on `reducedGaussianMeasure`: `w1BoltzmannWeight` is integrable with
strictly positive integral. -/
theorem integral_w1BoltzmannWeight_one {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) :
    Integrable (w1BoltzmannWeight ε u dt : (Fin 1 → Γ → ℝ) → ℝ) (reducedGaussianMeasure Γ 1) ∧
      0 < ∫ φ : Fin 1 → Γ → ℝ, w1BoltzmannWeight ε u dt φ ∂(reducedGaussianMeasure Γ 1) := by
  have h1 : (w1BoltzmannWeight ε u dt : (Fin 1 → Γ → ℝ) → ℝ) = fun _ ↦ 1 := by
    ext φ; rw [w1BoltzmannWeight_def, Fin.sum_univ_one]
    change Real.exp (-(w1HalfFillingEnergyW ε u (w1Traj ε u dt φ 0).rhoUp * dt)) = 1
    simp [w1Traj_zero, w1HalfFillingEnergyW_eq]
  rw [h1]
  exact ⟨integrable_const 1, integral_pos_of_pos_integrable _ (fun _ ↦ zero_lt_one)
    (integrable_const 1)⟩

/-- Non-vacuity for $k = 1$ on `reducedGaussianMeasure`: `w2BoltzmannWeight` is integrable with
strictly positive integral. -/
theorem integral_w2BoltzmannWeight_one {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) :
    Integrable (w2BoltzmannWeight ε u εu dt : (Fin 1 → Γ → ℝ) → ℝ) (reducedGaussianMeasure Γ 1) ∧
      0 < ∫ ξ : Fin 1 → Γ → ℝ, w2BoltzmannWeight ε u εu dt ξ ∂(reducedGaussianMeasure Γ 1) := by
  have h1 : (w2BoltzmannWeight ε u εu dt : (Fin 1 → Γ → ℝ) → ℝ) = fun _ ↦ 1 := by
    ext ξ; rw [w2BoltzmannWeight_def, Fin.sum_univ_one]
    change Real.exp (-(let ρ := (w2Traj ε u εu dt ξ 0).rho
      w2HalfFillingEnergyW ε u (spinBlock ρ .up .up) (spinBlock ρ .up .down) * dt)) = 1
    simp [w2Traj_zero, w2HalfFillingEnergyW_eq]
  rw [h1]
  exact ⟨integrable_const 1, integral_pos_of_pos_integrable _ (fun _ ↦ zero_lt_one)
    (integrable_const 1)⟩

private lemma complexMCExpect_of_pathwise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {weight : Ω → ℝ} {F : Ω → ℂ} {f : Ω → ℝ} (c : ℝ)
    (hpath : ∀ ω, F ω = ((c * f ω : ℝ) : ℂ)) :
    complexMCExpect μ weight F = ((c * weightedMCExpect μ weight f : ℝ) : ℂ) := by
  rw [complexMCExpect_def, weightedMCExpect_def]
  have hfn : (fun ω ↦ F ω * (weight ω : ℂ)) = fun ω ↦ ((c * (f ω * weight ω) : ℝ) : ℂ) := by
    ext ω; rw [hpath ω]; push_cast; ring
  rw [hfn, integral_complex_ofReal, MeasureTheory.integral_const_mul]
  push_cast; ring

private lemma integrable_complex_mul_of_pathwise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {weight : Ω → ℝ} {F : Ω → ℂ} {f : Ω → ℝ} (c : ℝ)
    (hpath : ∀ ω, F ω = ((c * f ω : ℝ) : ℂ))
    (hf : Integrable (fun ω ↦ f ω * weight ω) μ) :
    Integrable (fun ω ↦ F ω * (weight ω : ℂ)) μ := by
  have hfn : (fun ω ↦ F ω * (weight ω : ℂ)) = fun ω ↦ ((c * (f ω * weight ω) : ℝ) : ℂ) := by
    ext ω; rw [hpath ω]; push_cast; ring
  rw [hfn]
  exact Complex.ofRealCLM.integrable_comp (hf.const_mul c)

private lemma integrable_of_integral_ne_zero' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : ∫ ω, f ω ∂μ ≠ 0) : Integrable f μ :=
  by_contra fun h ↦ hf (MeasureTheory.integral_undef h)

private lemma weightedMCExpect_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {weight f : Ω → ℝ} (hw : ∀ ω, 0 ≤ weight ω) (hZ : 0 < ∫ ω, weight ω ∂μ)
    (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ weightedMCExpect μ weight f :=
  div_nonneg (MeasureTheory.integral_nonneg fun ω ↦ mul_nonneg (hf ω) (hw ω)) hZ.le

end ExpectationAPI

section Theorem43And44Body

private lemma w1_sign_entries {Γ : Type*} (P : BipartitePartition Γ) (εu : ℝ)
    (H : W1UpPair Γ) (i j : Γ) :
    let rD := -(εu • P.onPart H.rhoUp) + P.offPart H.rhoUp
    let fD := P.onPart H.fUp - εu • P.offPart H.fUp
    ((P.isA i ↔ P.isA j) →
        rD i j = -εu * H.rhoUp i j ∧ fD i j = H.fUp i j ∧
        P.chiOn i j = 1 ∧ P.chiOff i j = 0) ∧
    (¬ (P.isA i ↔ P.isA j) →
        rD i j = H.rhoUp i j ∧ fD i j = -εu * H.fUp i j ∧
        P.chiOn i j = 0 ∧ P.chiOff i j = 1) := by
  classical
  refine ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩ <;>
    simp [P.onPart_apply, P.offPart_apply, chiOn_apply_eq, chiOff_apply_eq, hij]

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

private def w1Pack (H : W1UpPair Γ) (P : BipartitePartition Γ) (εu : ℝ) : CMat Γ :=
  let rD := -(εu • P.onPart H.rhoUp) + P.offPart H.rhoUp
  let fD := P.onPart H.fUp - εu • P.offPart H.fUp
  let F := ofSpinBlocks H.fUp 0 0 fD
  realPack (ofSpinBlocks H.rhoUp 0 0 rD) F F

private lemma w1Pack_eq_realPack (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (dx : ℕ → Γ → ℝ) (k : ℕ) :
    let E := realEulerSeq ε 0 0 0 u 1 0 εu dt dx (fun _ _ ↦ 0) k
    realPack E.rho E.fa E.fb = w1Pack (w1HalfFillingSeq ε u dt dx k) P εu := by
  have h32 := theorem_3_2_a_rs_zero ε 0 u εu dt hε_symm dx (fun _ _ ↦ 0) k
  have h42 := theorem_4_2_a P hε_symm hε_off hεu hu dt dx k
  dsimp only at h32 h42 ⊢
  rcases h32 with ⟨hFb, _, hρD, hFaD, hru, hrd, hfu, hfd, _⟩
  rcases h42 with ⟨hrOn, hrOff, hfOff, hfOn, hruH, hfuH, _, _, _⟩
  set R := w1ReducedSeq ε 0 u εu dt dx k; set H := w1HalfFillingSeq ε u dt dx k
  have hεu_sq : εu * (-εu) = -1 := by linear_combination -hεu
  have hrD : R.rhoDown = -(εu • P.onPart H.rhoUp) + P.offPart H.rhoUp := by
    rw [← P.onPart_add_offPart R.rhoDown, ← hrOff, hruH]; congr 1
    calc P.onPart R.rhoDown = (-1 : ℝ) • (-P.onPart R.rhoDown) := by simp
      _ = -(εu • (-εu • P.onPart R.rhoDown)) := by rw [smul_smul, hεu_sq]; simp
      _ = -(εu • P.onPart H.rhoUp) := by rw [← hrOn, hruH]
  have hfD : R.fDown = P.onPart H.fUp - εu • P.offPart H.fUp := by
    rw [← P.onPart_add_offPart R.fDown, ← hfOn, hfuH, sub_eq_add_neg]; congr 1
    calc P.offPart R.fDown = (-1 : ℝ) • (-P.offPart R.fDown) := by simp
      _ = -(εu • (-εu • P.offPart R.fDown)) := by rw [smul_smul, hεu_sq]; simp
      _ = -(εu • P.offPart H.fUp) := by rw [← hfOff, hfuH]
  have hρ_eq : (realEulerSeq ε 0 0 0 u 1 0 εu dt dx (fun _ _ ↦ 0) k).rho =
      ofSpinBlocks H.rhoUp 0 0 (-(εu • P.onPart H.rhoUp) + P.offPart H.rhoUp) := by
    rw [← ofSpinBlocks_spinBlock (realEulerSeq _ _ _ _ _ _ _ _ _ _ _ _).rho,
      hρD.1, hρD.2, hru, hrd, hruH, hrD]
  have hFa_eq : (realEulerSeq ε 0 0 0 u 1 0 εu dt dx (fun _ _ ↦ 0) k).fa =
      ofSpinBlocks H.fUp 0 0 (P.onPart H.fUp - εu • P.offPart H.fUp) := by
    rw [← ofSpinBlocks_spinBlock (realEulerSeq _ _ _ _ _ _ _ _ _ _ _ _).fa,
      hFaD.1, hFaD.2, hfu, hfd, hfuH, hfD]
  rw [hFb, hρ_eq, hFa_eq, w1Pack]

/-- Pathwise spin-spin Wick polynomial identity in the $w_1 = 1$ representation at half-filling
for both $i \ne j$ and $i = j$. -/
theorem theorem_4_3_a_pathwise (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (dx : ℕ → Γ → ℝ) (k : ℕ) :
    let E := realEulerSeq ε 0 0 0 u 1 0 εu dt dx (fun _ _ ↦ 0) k
    let H := w1HalfFillingSeq ε u dt dx k
    (∀ {i j : Γ}, i ≠ j → spinCorrWick (realPack E.rho E.fa E.fb) i j =
      (((1 / 2 : ℝ) * (H.fUp i j ^ 2 - H.rhoUp i j ^ 2 +
        (1 / 2 : ℝ) * (1 + εu) ^ 2 * H.rhoUp i i * H.rhoUp j j) : ℝ) : ℂ)) ∧
    (∀ j : Γ, spinCorrWick (realPack E.rho E.fa E.fb) j j =
      (((1 / 2 : ℝ) * (1 + εu * H.rhoUp j j ^ 2) : ℝ) : ℂ)) := by
  have h42 := theorem_4_2_a P hε_symm hε_off hεu hu dt dx k
  have hpack := w1Pack_eq_realPack P hε_symm hε_off hεu hu dt dx k
  dsimp only at h42 hpack ⊢
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · rw [hpack, spinCorrWick_ne _ hij]
    have hρji : (w1HalfFillingSeq ε u dt dx k).rhoUp j i =
        (w1HalfFillingSeq ε u dt dx k).rhoUp i j := by
      rw [← h42.2.2.2.2.1]; exact congr_fun (congr_fun h42.2.2.2.2.2.2.1 i) j
    obtain ⟨hOn_ij, hOff_ij⟩ := w1_sign_entries P εu (w1HalfFillingSeq ε u dt dx k) i j
    obtain ⟨hOn_ji, hOff_ji⟩ := w1_sign_entries P εu (w1HalfFillingSeq ε u dt dx k) j i
    have hii := (w1_sign_entries P εu (w1HalfFillingSeq ε u dt dx k) i i).1 Iff.rfl
    have hjj := (w1_sign_entries P εu (w1HalfFillingSeq ε u dt dx k) j j).1 Iff.rfl
    simp only [w1Pack, realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.coe_algebraMap]
    classical
    have hεuC : (εu : ℂ) ^ 2 = 1 := by exact_mod_cast hεu
    by_cases hsub : P.isA i ↔ P.isA j
    · obtain ⟨hr1, hf1, _, _⟩ := hOn_ij hsub
      obtain ⟨hr2, _, _, _⟩ := hOn_ji hsub.symm
      rw [hr1, hf1, hr2, hii.1, hjj.1, hρji]; push_cast
      ring_nf; rw [Complex.I_sq, hεuC]; ring
    · obtain ⟨hr1, hf1, _, _⟩ := hOff_ij hsub
      obtain ⟨hr2, _, _, _⟩ := hOff_ji (fun h ↦ hsub h.symm)
      rw [hr1, hf1, hr2, hii.1, hjj.1, hρji]; push_cast
      ring_nf; rw [Complex.I_sq, hεuC]; ring
  · rw [hpack, spinCorrWick_diag]
    have hjj := (w1_sign_entries P εu (w1HalfFillingSeq ε u dt dx k) j j).1 Iff.rfl
    simp only [w1Pack, realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.coe_algebraMap]
    rw [hjj.1]; push_cast; ring

/-- Weighted Monte Carlo expectation identity for the spin-spin correlation in the $w_1 = 1$
representation at half-filling for both $i \ne j$ and $i = j$. -/
theorem theorem_4_3_a_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    {u εu : ℝ} (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (dt : ℝ)
    (dx : Ω → ℕ → Γ → ℝ) (k : ℕ) (weight : Ω → ℝ)
    (hZ : ∫ ω, weight ω ∂μ ≠ 0)
    (hIntNe : ∀ {i j : Γ}, i ≠ j → Integrable (fun ω ↦
      (let H := w1HalfFillingSeq ε u dt (dx ω) k
       H.fUp i j ^ 2 - H.rhoUp i j ^ 2 +
         (1 / 2 : ℝ) * (1 + εu) ^ 2 * H.rhoUp i i * H.rhoUp j j) * weight ω) μ)
    (hIntDiag : ∀ j : Γ, Integrable (fun ω ↦
      (let H := w1HalfFillingSeq ε u dt (dx ω) k
       1 + εu * H.rhoUp j j ^ 2) * weight ω) μ) :
    Integrable weight μ ∧ ((∫ ω, weight ω ∂μ : ℝ) : ℂ) ≠ 0 ∧
    (∀ {i j : Γ}, i ≠ j →
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx ω) (fun _ _ ↦ 0) k
        spinCorrWick (realPack E.rho E.fa E.fb) i j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx ω) (fun _ _ ↦ 0) k
        spinCorrWick (realPack E.rho E.fa E.fb) i j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ weight (fun ω ↦
          let H := w1HalfFillingSeq ε u dt (dx ω) k
          H.fUp i j ^ 2 - H.rhoUp i j ^ 2 +
            (1 / 2 : ℝ) * (1 + εu) ^ 2 * H.rhoUp i i * H.rhoUp j j) : ℝ) : ℂ)) ∧
    (∀ j : Γ,
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx ω) (fun _ _ ↦ 0) k
        spinCorrWick (realPack E.rho E.fa E.fb) j j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx ω) (fun _ _ ↦ 0) k
        spinCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ weight (fun ω ↦
          let H := w1HalfFillingSeq ε u dt (dx ω) k
          1 + εu * H.rhoUp j j ^ 2) : ℝ) : ℂ)) :=
  ⟨integrable_of_integral_ne_zero' hZ, Complex.ofReal_ne_zero.mpr hZ,
    fun hij ↦ ⟨integrable_complex_mul_of_pathwise μ (1 / 2)
        (fun ω ↦ (theorem_4_3_a_pathwise P hε_symm hε_off hεu hu dt (dx ω) k).1 hij)
        (hIntNe hij),
      complexMCExpect_of_pathwise μ (1 / 2)
        (fun ω ↦ (theorem_4_3_a_pathwise P hε_symm hε_off hεu hu dt (dx ω) k).1 hij)⟩,
    fun j ↦ ⟨integrable_complex_mul_of_pathwise μ (1 / 2)
        (fun ω ↦ (theorem_4_3_a_pathwise P hε_symm hε_off hεu hu dt (dx ω) k).2 j)
        (hIntDiag j),
      complexMCExpect_of_pathwise μ (1 / 2)
        (fun ω ↦ (theorem_4_3_a_pathwise P hε_symm hε_off hεu hu dt (dx ω) k).2 j)⟩⟩

private lemma w2_blocks_pack (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (dy : ℕ → Γ → ℝ) (k : ℕ) :
    let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) dy k
    let W := w2HalfFillingZeroRSSeq ε u εu dt dy k
    realPack E.rho E.fa E.fb =
      realPack (ofSpinBlocks (spinBlock W.rho .up .up) (spinBlock W.rho .up .down)
          (εu • spinBlock W.rho .up .down) (spinBlock W.rho .up .up))
        (ofSpinBlocks (spinBlock W.f .up .up) (spinBlock W.f .up .down)
          (εu • spinBlock W.f .up .down) (spinBlock W.f .up .up))
        (ofSpinBlocks (spinBlock W.f .up .up) (εu • spinBlock W.f .up .down)
          (spinBlock W.f .up .down) (spinBlock W.f .up .up)) ∧
    (spinBlock W.rho .up .up)ᵀ = spinBlock W.rho .up .up ∧
    (spinBlock W.rho .up .down)ᵀ = spinBlock W.rho .up .down ∧
    (spinBlock W.f .up .up)ᵀ = -spinBlock W.f .up .up ∧
    (spinBlock W.f .up .down)ᵀ = -(εu • spinBlock W.f .up .down) ∧
    P.IsOffMatrix (spinBlock W.rho .up .up) ∧ P.IsOnMatrix (spinBlock W.rho .up .down) ∧
    P.IsOnMatrix (spinBlock W.f .up .up) ∧ P.IsOffMatrix (spinBlock W.f .up .down) := by
  have h32 := theorem_3_2_b ε 0 0 0 u εu dt hε_symm (fun _ _ ↦ 0) dy k
  have h32b := theorem_3_2_b_blocks ε 0 0 0 u εu dt hε_symm (fun _ _ ↦ 0) dy k
  have h41 := theorem_4_1 P hε_symm hε_off 0 0 u εu dt dy k
  have h42 := theorem_4_2_b P hε_symm hε_off hεu hu dt dy k
  have hFskew := (realEulerSeq_skew ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) dy k).1
  dsimp only at h32 h32b h41 h42 ⊢
  rcases h32 with ⟨_, _, _, hWρ, hWf⟩
  rcases h32b with ⟨hbuu, hbud, hbdu, hbdd, hruuT, _, hrudT, _⟩
  rcases h41 with ⟨hOffρuu, _, hOnρud, _, hOnFuu, _, hOffFud, _, _, _, _⟩
  rcases h42 with ⟨hρdd, hFdd, hρdu, hFdu, hEqW, _⟩
  set E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) dy k
  set W := w2HalfFillingZeroRSSeq ε u εu dt dy k
  have hruu_eq : spinBlock E.rho .up .up = spinBlock W.rho .up .up := by rw [hWρ, hEqW]
  have hrdd_eq : spinBlock E.rho .down .down = spinBlock W.rho .up .up := by rw [hWρ, hρdd, hEqW]
  have hrud_eq : spinBlock E.rho .up .down = spinBlock W.rho .up .down := by rw [hWρ, hEqW]
  have hρ_eq : E.rho = ofSpinBlocks (spinBlock W.rho .up .up) (spinBlock W.rho .up .down)
      (εu • spinBlock W.rho .up .down) (spinBlock W.rho .up .up) := by
    rw [← ofSpinBlocks_spinBlock E.rho, hWρ, ← hEqW, hρdd, hρdu]
  have hFa_eq : E.fa = ofSpinBlocks (spinBlock W.f .up .up) (spinBlock W.f .up .down)
      (εu • spinBlock W.f .up .down) (spinBlock W.f .up .up) := by
    rw [← ofSpinBlocks_spinBlock E.fa, hWf, ← hEqW, hFdd, hFdu]
  have hFb_eq : E.fb = ofSpinBlocks (spinBlock W.f .up .up) (εu • spinBlock W.f .up .down)
      (spinBlock W.f .up .down) (spinBlock W.f .up .up) := by
    rw [← ofSpinBlocks_spinBlock E.fb, hbuu, hbud, hbdu, hbdd, hWf, ← hEqW, hFdd, hFdu]
  have hFuuT : (spinBlock W.f .up .up)ᵀ = -spinBlock W.f .up .up := by
    rw [← hEqW, ← hWf, ← spinBlock_transpose, hFskew, spinBlock_neg]
  have hFudT : (spinBlock W.f .up .down)ᵀ = -(εu • spinBlock W.f .up .down) := by
    rw [← hEqW, ← hFdu, ← hWf, ← spinBlock_transpose, hFskew, spinBlock_neg]
  refine ⟨by rw [hρ_eq, hFa_eq, hFb_eq],
    by calc (spinBlock W.rho .up .up)ᵀ = (spinBlock E.rho .up .up)ᵀ := by rw [hruu_eq]
      _ = spinBlock E.rho .down .down := hruuT
      _ = spinBlock W.rho .up .up := hrdd_eq,
    by calc (spinBlock W.rho .up .down)ᵀ = (spinBlock E.rho .up .down)ᵀ := by rw [hrud_eq]
      _ = spinBlock E.rho .up .down := hrudT
      _ = spinBlock W.rho .up .down := hrud_eq,
    hFuuT, hFudT, by simpa [hEqW] using hOffρuu, by simpa [hEqW] using hOnρud,
    by simpa [hEqW] using hOnFuu, by simpa [hEqW] using hOffFud⟩

/-- Pathwise spin-spin Wick polynomial identity in the $w_2 = 1$ representation at half-filling
for both $i \ne j$ and $i = j$. -/
theorem theorem_4_3_b_pathwise (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (dy : ℕ → Γ → ℝ) (k : ℕ) :
    let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) dy k
    let W := w2HalfFillingZeroRSSeq ε u εu dt dy k
    (∀ {i j : Γ}, i ≠ j → spinCorrWick (realPack E.rho E.fa E.fb) i j =
      (((1 / 2 : ℝ) * (spinBlock W.f .up .up i j ^ 2 - spinBlock W.rho .up .up i j ^ 2 -
        εu * spinBlock W.f .up .down i j ^ 2 +
        εu * spinBlock W.rho .up .down i j ^ 2) : ℝ) : ℂ)) ∧
    (∀ j : Γ, spinCorrWick (realPack E.rho E.fa E.fb) j j =
      (((1 / 2 : ℝ) * (1 + εu * spinBlock W.rho .up .down j j ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨hpack, hruuT, hrudT, _, _, hOffρuu, _, _, hOffFud⟩ :=
    w2_blocks_pack P hε_symm hε_off hεu hu dt dy k
  dsimp only at hpack hruuT hrudT hOffρuu hOffFud ⊢
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · have h1 : (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, j) (.up, i) =
        (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, i) (.up, j) :=
      congr_fun (congr_fun hruuT i) j
    have h2 : (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, j) (.down, i) =
        (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, i) (.down, j) :=
      congr_fun (congr_fun hrudT i) j
    rw [hpack, spinCorrWick_ne _ hij]
    simp only [realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.smul_apply, Matrix.map_apply, spinBlock_apply, smul_eq_mul, Complex.coe_algebraMap]
    rw [h1, h2]; push_cast
    linear_combination
      -(1 / 2 : ℂ) * ((w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, i) (.up, j) : ℂ) ^ 2 *
        Complex.I_sq +
      (1 / 2 : ℂ) * (εu : ℂ) *
        ((w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, i) (.down, j) : ℂ) ^ 2 * Complex.I_sq
  · have hr0 : (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, j) (.up, j) = 0 :=
      P.isOffMatrix_diag_eq_zero hOffρuu j
    have hf0 : (w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, j) (.down, j) = 0 :=
      P.isOffMatrix_diag_eq_zero hOffFud j
    rw [hpack, spinCorrWick_diag]
    simp only [realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.smul_apply, Matrix.map_apply, spinBlock_apply, smul_eq_mul, Complex.coe_algebraMap]
    rw [hr0, hf0]; push_cast; ring

/-- Pathwise antiferromagnetic sign structure of the $w_2 = 1$ spin-spin Wick polynomial for
repulsive coupling $u > 0$ on same- and opposite-sublattice site pairs. -/
theorem theorem_4_3_b_antiferro_pathwise (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u : ℝ} (hu : 0 < u) (dt : ℝ)
    (dy : ℕ → Γ → ℝ) (k : ℕ) {i j : Γ} (hij : i ≠ j) :
    let E := realEulerSeq ε 0 0 0 u 0 1 1 dt (fun _ _ ↦ 0) dy k
    let W := w2HalfFillingZeroRSSeq ε u 1 dt dy k
    ((P.isA i ↔ P.isA j) → spinCorrWick (realPack E.rho E.fa E.fb) i j =
      (((1 / 2 : ℝ) * (spinBlock W.f .up .up i j ^ 2 +
        spinBlock W.rho .up .down i j ^ 2) : ℝ) : ℂ)) ∧
    (¬ (P.isA i ↔ P.isA j) → spinCorrWick (realPack E.rho E.fa E.fb) i j =
      (((-(1 / 2 : ℝ) * (spinBlock W.rho .up .up i j ^ 2 +
        spinBlock W.f .up .down i j ^ 2)) : ℝ) : ℂ)) := by
  have hu' : u = 1 * |u| := by rw [one_mul, abs_of_pos hu]
  obtain ⟨_, _, _, _, _, hOffρuu, hOnρud, hOnFuu, hOffFud⟩ :=
    w2_blocks_pack P hε_symm hε_off (one_pow 2) hu' dt dy k
  have hbase := (theorem_4_3_b_pathwise P hε_symm hε_off (one_pow 2) hu' dt dy k).1 hij
  dsimp only at hbase ⊢
  refine ⟨fun hon ↦ ?_, fun hoff ↦ ?_⟩
  · rw [hbase, hOffρuu i j hon, hOffFud i j hon]; push_cast; ring
  · rw [hbase, hOnρud i j hoff, hOnFuu i j hoff]; push_cast; ring

/-- Weighted Monte Carlo expectation identity for the spin-spin correlation in the $w_2 = 1$
representation at half-filling for both $i \ne j$ and $i = j$. -/
theorem theorem_4_3_b_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    {u εu : ℝ} (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (dt : ℝ)
    (dy : Ω → ℕ → Γ → ℝ) (k : ℕ) (weight : Ω → ℝ)
    (hZ : ∫ ω, weight ω ∂μ ≠ 0)
    (hIntNe : ∀ {i j : Γ}, i ≠ j → Integrable (fun ω ↦
      (let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ω) k
       spinBlock W.f .up .up i j ^ 2 - spinBlock W.rho .up .up i j ^ 2 -
         εu * spinBlock W.f .up .down i j ^ 2 +
         εu * spinBlock W.rho .up .down i j ^ 2) * weight ω) μ)
    (hIntDiag : ∀ j : Γ, Integrable (fun ω ↦
      (let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ω) k
       1 + εu * spinBlock W.rho .up .down j j ^ 2) * weight ω) μ) :
    Integrable weight μ ∧ ((∫ ω, weight ω ∂μ : ℝ) : ℂ) ≠ 0 ∧
    (∀ {i j : Γ}, i ≠ j →
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ω) k
        spinCorrWick (realPack E.rho E.fa E.fb) i j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ω) k
        spinCorrWick (realPack E.rho E.fa E.fb) i j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ weight (fun ω ↦
          let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ω) k
          spinBlock W.f .up .up i j ^ 2 - spinBlock W.rho .up .up i j ^ 2 -
            εu * spinBlock W.f .up .down i j ^ 2 +
            εu * spinBlock W.rho .up .down i j ^ 2) : ℝ) : ℂ)) ∧
    (∀ j : Γ,
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ω) k
        spinCorrWick (realPack E.rho E.fa E.fb) j j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ω) k
        spinCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ weight (fun ω ↦
          let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ω) k
          1 + εu * spinBlock W.rho .up .down j j ^ 2) : ℝ) : ℂ)) :=
  ⟨integrable_of_integral_ne_zero' hZ, Complex.ofReal_ne_zero.mpr hZ,
    fun hij ↦ ⟨integrable_complex_mul_of_pathwise μ (1 / 2)
        (fun ω ↦ (theorem_4_3_b_pathwise P hε_symm hε_off hεu hu dt (dy ω) k).1 hij)
        (hIntNe hij),
      complexMCExpect_of_pathwise μ (1 / 2)
        (fun ω ↦ (theorem_4_3_b_pathwise P hε_symm hε_off hεu hu dt (dy ω) k).1 hij)⟩,
    fun j ↦ ⟨integrable_complex_mul_of_pathwise μ (1 / 2)
        (fun ω ↦ (theorem_4_3_b_pathwise P hε_symm hε_off hεu hu dt (dy ω) k).2 j)
        (hIntDiag j),
      complexMCExpect_of_pathwise μ (1 / 2)
        (fun ω ↦ (theorem_4_3_b_pathwise P hε_symm hε_off hεu hu dt (dy ω) k).2 j)⟩⟩

/-- Weighted Monte Carlo antiferromagnetic sign inequalities for $u > 0$ in the $w_2 = 1$
representation: nonnegative on-sublattice and nonpositive off-sublattice. -/
theorem theorem_4_3_b_antiferro_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    {u : ℝ} (hu : 0 < u) (dt : ℝ) (dy : Ω → ℕ → Γ → ℝ) (k : ℕ) (weight : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) (hZ : 0 < ∫ ω, weight ω ∂μ)
    {i j : Γ} (hij : i ≠ j)
    (hIntOn : (P.isA i ↔ P.isA j) → Integrable (fun ω ↦
      (let W := w2HalfFillingZeroRSSeq ε u 1 dt (dy ω) k
       spinBlock W.f .up .up i j ^ 2 + spinBlock W.rho .up .down i j ^ 2) * weight ω) μ)
    (hIntOff : ¬ (P.isA i ↔ P.isA j) → Integrable (fun ω ↦
      (let W := w2HalfFillingZeroRSSeq ε u 1 dt (dy ω) k
       spinBlock W.rho .up .up i j ^ 2 + spinBlock W.f .up .down i j ^ 2) * weight ω) μ) :
    Integrable weight μ ∧ ((∫ ω, weight ω ∂μ : ℝ) : ℂ) ≠ 0 ∧
    ((P.isA i ↔ P.isA j) →
      let val : ℝ := (1 / 2 : ℝ) * weightedMCExpect μ weight (fun ω ↦
        let W := w2HalfFillingZeroRSSeq ε u 1 dt (dy ω) k
        spinBlock W.f .up .up i j ^ 2 + spinBlock W.rho .up .down i j ^ 2)
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 1 dt (fun _ _ ↦ 0) (dy ω) k
        spinCorrWick (realPack E.rho E.fa E.fb) i j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
          let E := realEulerSeq ε 0 0 0 u 0 1 1 dt (fun _ _ ↦ 0) (dy ω) k
          spinCorrWick (realPack E.rho E.fa E.fb) i j) = (val : ℂ) ∧ 0 ≤ val) ∧
    (¬ (P.isA i ↔ P.isA j) →
      let val : ℝ := -(1 / 2 : ℝ) * weightedMCExpect μ weight (fun ω ↦
        let W := w2HalfFillingZeroRSSeq ε u 1 dt (dy ω) k
        spinBlock W.rho .up .up i j ^ 2 + spinBlock W.f .up .down i j ^ 2)
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 1 dt (fun _ _ ↦ 0) (dy ω) k
        spinCorrWick (realPack E.rho E.fa E.fb) i j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
          let E := realEulerSeq ε 0 0 0 u 0 1 1 dt (fun _ _ ↦ 0) (dy ω) k
          spinCorrWick (realPack E.rho E.fa E.fb) i j) = (val : ℂ) ∧ val ≤ 0) :=
  ⟨integrable_of_integral_ne_zero' hZ.ne', Complex.ofReal_ne_zero.mpr hZ.ne',
    fun hon ↦ ⟨integrable_complex_mul_of_pathwise μ (1 / 2)
        (fun ω ↦ (theorem_4_3_b_antiferro_pathwise P hε_symm hε_off hu dt (dy ω) k hij).1 hon)
        (hIntOn hon),
      complexMCExpect_of_pathwise μ (1 / 2)
        (fun ω ↦ (theorem_4_3_b_antiferro_pathwise P hε_symm hε_off hu dt (dy ω) k hij).1 hon),
      mul_nonneg (by norm_num) (weightedMCExpect_nonneg μ hw hZ
        fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))⟩,
    fun hoff ↦ ⟨integrable_complex_mul_of_pathwise μ (-(1 / 2))
        (fun ω ↦ (theorem_4_3_b_antiferro_pathwise P hε_symm hε_off hu dt (dy ω) k hij).2 hoff)
        (hIntOff hoff),
      complexMCExpect_of_pathwise μ (-(1 / 2))
        (fun ω ↦ (theorem_4_3_b_antiferro_pathwise P hε_symm hε_off hu dt (dy ω) k hij).2 hoff),
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (weightedMCExpect_nonneg μ hw hZ
        fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))⟩⟩

/-- Pathwise pair-pair Wick polynomial identity in the $w_1 = 1$ representation at half-filling
for both $i \ne j$ and $i = j$. -/
theorem theorem_4_4_a_pathwise (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (dx : ℕ → Γ → ℝ) (k : ℕ) :
    let E := realEulerSeq ε 0 0 0 u 1 0 εu dt dx (fun _ _ ↦ 0) k
    let H := w1HalfFillingSeq ε u dt dx k
    (∀ {i j : Γ}, i ≠ j → pairCorrWick (realPack E.rho E.fa E.fb) i j =
      ((((1 / 4 : ℝ) * (P.chiOn i j - εu * P.chiOff i j)) *
        ((H.fUp i j + H.rhoUp i j) * (H.fUp i j - εu * H.rhoUp i j)) : ℝ) : ℂ)) ∧
    (∀ j : Γ, pairCorrWick (realPack E.rho E.fa E.fb) j j =
      (((1 / 4 : ℝ) * ((1 + H.rhoUp j j) * (1 - εu * H.rhoUp j j)) : ℝ) : ℂ)) := by
  have h42 := theorem_4_2_a P hε_symm hε_off hεu hu dt dx k
  have hpack := w1Pack_eq_realPack P hε_symm hε_off hεu hu dt dx k
  dsimp only at h42 hpack ⊢
  rcases h42 with ⟨_, _, _, _, hruH, hfuH, hrSym, hfSkew, _⟩
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · rw [hpack, pairCorrWick_ne _ hij, pairWickTerm1_def, pairWickTerm2_def]
    have hρji : (w1HalfFillingSeq ε u dt dx k).rhoUp j i =
        (w1HalfFillingSeq ε u dt dx k).rhoUp i j := by
      rw [← hruH]; exact congr_fun (congr_fun hrSym i) j
    have hFji : (w1HalfFillingSeq ε u dt dx k).fUp j i =
        -(w1HalfFillingSeq ε u dt dx k).fUp i j := by
      rw [← hfuH]; exact congr_fun (congr_fun hfSkew i) j
    obtain ⟨hOn_ij, hOff_ij⟩ := w1_sign_entries P εu (w1HalfFillingSeq ε u dt dx k) i j
    obtain ⟨hOn_ji, hOff_ji⟩ := w1_sign_entries P εu (w1HalfFillingSeq ε u dt dx k) j i
    simp only [wick4_def, w1Pack, realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01,
      ofFlavorBlocks_11, ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up,
      ofSpinBlocks_down_down, Matrix.zero_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.coe_algebraMap]
    classical
    by_cases hsub : P.isA i ↔ P.isA j
    · obtain ⟨hr1, hf1, hc1, hc2⟩ := hOn_ij hsub
      obtain ⟨hr2, hf2, _, _⟩ := hOn_ji hsub.symm
      rw [hr1, hf1, hr2, hf2, hc1, hc2, hρji, hFji]; push_cast
      ring_nf; rw [Complex.I_sq]; ring
    · obtain ⟨hr1, hf1, hc1, hc2⟩ := hOff_ij hsub
      obtain ⟨hr2, hf2, _, _⟩ := hOff_ji (fun h ↦ hsub h.symm)
      rw [hr1, hf1, hr2, hf2, hc1, hc2, hρji, hFji]; push_cast
      have hεuC : (εu : ℂ) ^ 2 = 1 := by exact_mod_cast hεu
      ring_nf; rw [Complex.I_sq, hεuC]; ring
  · rw [hpack, pairCorrWick_diag]
    have hjj := (w1_sign_entries P εu (w1HalfFillingSeq ε u dt dx k) j j).1 Iff.rfl
    simp only [w1Pack, realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.coe_algebraMap]
    rw [hjj.1]; push_cast; ring

/-- Pathwise nonnegativity of the $w_1 = 1$ pair-pair Wick polynomial for attractive coupling
$u < 0$ at both $i \ne j$ and $i = j$. -/
theorem theorem_4_4_a_attractive_pathwise (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u : ℝ} (hu : u < 0) (dt : ℝ)
    (dx : ℕ → Γ → ℝ) (k : ℕ) :
    let E := realEulerSeq ε 0 0 0 u 1 0 (-1) dt dx (fun _ _ ↦ 0) k
    let H := w1HalfFillingSeq ε u dt dx k
    (∀ {i j : Γ}, i ≠ j → pairCorrWick (realPack E.rho E.fa E.fb) i j =
      (((1 / 4 : ℝ) * (H.fUp i j + H.rhoUp i j) ^ 2 : ℝ) : ℂ)) ∧
    (∀ j : Γ, pairCorrWick (realPack E.rho E.fa E.fb) j j =
      (((1 / 4 : ℝ) * (1 + H.rhoUp j j) ^ 2 : ℝ) : ℂ)) := by
  have hu' : u = (-1) * |u| := by rw [abs_of_neg hu]; ring
  have hbase := theorem_4_4_a_pathwise P hε_symm hε_off (by norm_num) hu' dt dx k
  dsimp only at hbase ⊢
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · rw [hbase.1 hij]
    have hchi := P.chiOn_add_chiOff i j
    congr 1; simp only [neg_mul, one_mul, sub_neg_eq_add, hchi]; ring
  · rw [hbase.2 j]; congr 1; ring

/-- Weighted Monte Carlo expectation identity for the pair-pair correlation in the $w_1 = 1$
representation at half-filling for both $i \ne j$ and $i = j$. -/
theorem theorem_4_4_a_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    {u εu : ℝ} (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (dt : ℝ)
    (dx : Ω → ℕ → Γ → ℝ) (k : ℕ) (weight : Ω → ℝ)
    (hZ : ∫ ω, weight ω ∂μ ≠ 0)
    (hIntNe : ∀ {i j : Γ}, i ≠ j → Integrable (fun ω ↦
      (let H := w1HalfFillingSeq ε u dt (dx ω) k
       (H.fUp i j + H.rhoUp i j) * (H.fUp i j - εu * H.rhoUp i j)) * weight ω) μ)
    (hIntDiag : ∀ j : Γ, Integrable (fun ω ↦
      (let H := w1HalfFillingSeq ε u dt (dx ω) k
       (1 + H.rhoUp j j) * (1 - εu * H.rhoUp j j)) * weight ω) μ) :
    Integrable weight μ ∧ ((∫ ω, weight ω ∂μ : ℝ) : ℂ) ≠ 0 ∧
    (∀ {i j : Γ}, i ≠ j →
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx ω) (fun _ _ ↦ 0) k
        pairCorrWick (realPack E.rho E.fa E.fb) i j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx ω) (fun _ _ ↦ 0) k
        pairCorrWick (realPack E.rho E.fa E.fb) i j) =
      ((((1 / 4 : ℝ) * (P.chiOn i j - εu * P.chiOff i j)) * weightedMCExpect μ weight (fun ω ↦
          let H := w1HalfFillingSeq ε u dt (dx ω) k
          (H.fUp i j + H.rhoUp i j) * (H.fUp i j - εu * H.rhoUp i j)) : ℝ) : ℂ)) ∧
    (∀ j : Γ,
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx ω) (fun _ _ ↦ 0) k
        pairCorrWick (realPack E.rho E.fa E.fb) j j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx ω) (fun _ _ ↦ 0) k
        pairCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 4 : ℝ) * weightedMCExpect μ weight (fun ω ↦
          let H := w1HalfFillingSeq ε u dt (dx ω) k
          (1 + H.rhoUp j j) * (1 - εu * H.rhoUp j j)) : ℝ) : ℂ)) :=
  ⟨integrable_of_integral_ne_zero' hZ, Complex.ofReal_ne_zero.mpr hZ,
    fun {i j} hij ↦ ⟨integrable_complex_mul_of_pathwise μ
        ((1 / 4 : ℝ) * (P.chiOn i j - εu * P.chiOff i j))
        (fun ω ↦ (theorem_4_4_a_pathwise P hε_symm hε_off hεu hu dt (dx ω) k).1 hij)
        (hIntNe hij),
      complexMCExpect_of_pathwise μ ((1 / 4 : ℝ) * (P.chiOn _ _ - εu * P.chiOff _ _))
        (fun ω ↦ (theorem_4_4_a_pathwise P hε_symm hε_off hεu hu dt (dx ω) k).1 hij)⟩,
    fun j ↦ ⟨integrable_complex_mul_of_pathwise μ (1 / 4)
        (fun ω ↦ (theorem_4_4_a_pathwise P hε_symm hε_off hεu hu dt (dx ω) k).2 j)
        (hIntDiag j),
      complexMCExpect_of_pathwise μ (1 / 4)
        (fun ω ↦ (theorem_4_4_a_pathwise P hε_symm hε_off hεu hu dt (dx ω) k).2 j)⟩⟩

/-- Weighted Monte Carlo nonnegativity of the pair-pair correlation for attractive coupling
$u < 0$ in the $w_1 = 1$ representation at both $i \ne j$ and $i = j$. -/
theorem theorem_4_4_a_attractive_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    {u : ℝ} (hu : u < 0) (dt : ℝ) (dx : Ω → ℕ → Γ → ℝ) (k : ℕ) (weight : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) (hZ : 0 < ∫ ω, weight ω ∂μ)
    (hIntNe : ∀ {i j : Γ}, i ≠ j → Integrable (fun ω ↦
      (let H := w1HalfFillingSeq ε u dt (dx ω) k
       (H.fUp i j + H.rhoUp i j) ^ 2) * weight ω) μ)
    (hIntDiag : ∀ j : Γ, Integrable (fun ω ↦
      (let H := w1HalfFillingSeq ε u dt (dx ω) k
       (1 + H.rhoUp j j) ^ 2) * weight ω) μ) :
    Integrable weight μ ∧ ((∫ ω, weight ω ∂μ : ℝ) : ℂ) ≠ 0 ∧
    (∀ {i j : Γ}, i ≠ j →
      let val : ℝ := (1 / 4 : ℝ) * weightedMCExpect μ weight (fun ω ↦
        let H := w1HalfFillingSeq ε u dt (dx ω) k
        (H.fUp i j + H.rhoUp i j) ^ 2)
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 (-1) dt (dx ω) (fun _ _ ↦ 0) k
        pairCorrWick (realPack E.rho E.fa E.fb) i j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
          let E := realEulerSeq ε 0 0 0 u 1 0 (-1) dt (dx ω) (fun _ _ ↦ 0) k
          pairCorrWick (realPack E.rho E.fa E.fb) i j) = (val : ℂ) ∧ 0 ≤ val) ∧
    (∀ j : Γ,
      let val : ℝ := (1 / 4 : ℝ) * weightedMCExpect μ weight (fun ω ↦
        let H := w1HalfFillingSeq ε u dt (dx ω) k
        (1 + H.rhoUp j j) ^ 2)
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 (-1) dt (dx ω) (fun _ _ ↦ 0) k
        pairCorrWick (realPack E.rho E.fa E.fb) j j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
          let E := realEulerSeq ε 0 0 0 u 1 0 (-1) dt (dx ω) (fun _ _ ↦ 0) k
          pairCorrWick (realPack E.rho E.fa E.fb) j j) = (val : ℂ) ∧ 0 ≤ val) :=
  ⟨integrable_of_integral_ne_zero' hZ.ne', Complex.ofReal_ne_zero.mpr hZ.ne',
    fun hij ↦ ⟨integrable_complex_mul_of_pathwise μ (1 / 4)
        (fun ω ↦ (theorem_4_4_a_attractive_pathwise P hε_symm hε_off hu dt (dx ω) k).1 hij)
        (hIntNe hij),
      complexMCExpect_of_pathwise μ (1 / 4)
        (fun ω ↦ (theorem_4_4_a_attractive_pathwise P hε_symm hε_off hu dt (dx ω) k).1 hij),
      mul_nonneg (by norm_num) (weightedMCExpect_nonneg μ hw hZ fun _ ↦ sq_nonneg _)⟩,
    fun j ↦ ⟨integrable_complex_mul_of_pathwise μ (1 / 4)
        (fun ω ↦ (theorem_4_4_a_attractive_pathwise P hε_symm hε_off hu dt (dx ω) k).2 j)
        (hIntDiag j),
      complexMCExpect_of_pathwise μ (1 / 4)
        (fun ω ↦ (theorem_4_4_a_attractive_pathwise P hε_symm hε_off hu dt (dx ω) k).2 j),
      mul_nonneg (by norm_num) (weightedMCExpect_nonneg μ hw hZ fun _ ↦ sq_nonneg _)⟩⟩

/-- Bipartite block-vanishing product identities along `w2ReducedSeq` at half-filling. -/
theorem w2_halfFilling_mul_vanish (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) (r s u εu dt : ℝ) (dy : ℕ → Γ → ℝ)
    (k : ℕ) (i j : Γ) :
    let S := w2ReducedSeq ε 0 r s u εu dt dy k
    spinBlock S.rho .up .up i j * spinBlock S.f .up .up i j = 0 ∧
      spinBlock S.rho .up .up i j * spinBlock S.f .down .down i j = 0 ∧
      spinBlock S.rho .up .down i j * spinBlock S.f .up .down i j = 0 ∧
      spinBlock S.rho .up .down i j * spinBlock S.f .down .up i j = 0 := by
  obtain ⟨hOffρuu, _, hOnρud, _, hOnFuu, hOnFdd, hOffFud, hOffFdu, _, _, _⟩ :=
    theorem_4_1 P hε_symm hε_off r s u εu dt dy k
  dsimp only
  by_cases h : P.isA i ↔ P.isA j
  · refine ⟨by rw [hOffρuu i j h, zero_mul], by rw [hOffρuu i j h, zero_mul],
      by rw [hOffFud i j h, mul_zero], by rw [hOffFdu i j h, mul_zero]⟩
  · refine ⟨by rw [hOnFuu i j h, mul_zero], by rw [hOnFdd i j h, mul_zero],
      by rw [hOnρud i j h, zero_mul], by rw [hOnρud i j h, zero_mul]⟩

/-- Explicit vanishing of `pairWickTerm2` in the $w_2 = 1$ half-filling representation. -/
theorem pairWickTerm2_w2_halfFilling_eq_zero (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (dy : ℕ → Γ → ℝ) (k : ℕ) (i j : Γ) :
    let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) dy k
    pairWickTerm2 (realPack E.rho E.fa E.fb) i j = 0 := by
  obtain ⟨hpack, _, _, _, _, hOffρuu, hOnρud, hOnFuu, hOffFud⟩ :=
    w2_blocks_pack P hε_symm hε_off hεu hu dt dy k
  dsimp only at hpack ⊢
  rw [hpack, pairWickTerm2_def]
  have hf_ii : (w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, i) (.down, i) = 0 :=
    P.isOffMatrix_diag_eq_zero hOffFud i
  have hf_jj : (w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, j) (.down, j) = 0 :=
    P.isOffMatrix_diag_eq_zero hOffFud j
  simp only [wick4_def, realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
    Matrix.smul_apply, Matrix.map_apply, ofSpinBlocks_up_up, ofSpinBlocks_up_down,
    ofSpinBlocks_down_up, ofSpinBlocks_down_down, spinBlock_apply, smul_eq_mul,
    Complex.coe_algebraMap]
  by_cases hsub : P.isA i ↔ P.isA j
  · have hr_ij : (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, i) (.up, j) = 0 :=
      hOffρuu i j hsub
    have hr_ji : (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, j) (.up, i) = 0 :=
      hOffρuu j i hsub.symm
    have hf_ij : (w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, i) (.down, j) = 0 :=
      hOffFud i j hsub
    have hf_ji : (w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, j) (.down, i) = 0 :=
      hOffFud j i hsub.symm
    simp [hf_ii, hf_jj, hr_ij, hr_ji, hf_ij, hf_ji]
  · have hr_ij : (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, i) (.down, j) = 0 :=
      hOnρud i j hsub
    have hr_ji : (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, j) (.down, i) = 0 :=
      hOnρud j i (fun h ↦ hsub h.symm)
    have hf_ij : (w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, i) (.up, j) = 0 :=
      hOnFuu i j hsub
    have hf_ji : (w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, j) (.up, i) = 0 :=
      hOnFuu j i (fun h ↦ hsub h.symm)
    simp [hf_ii, hf_jj, hr_ij, hr_ji, hf_ij, hf_ji]

/-- Pathwise pair-pair Wick polynomial identity in the $w_2 = 1$ representation at half-filling
for both $i \ne j$ and $i = j$. -/
theorem theorem_4_4_b_pathwise (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (dy : ℕ → Γ → ℝ) (k : ℕ) :
    let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) dy k
    let W := w2HalfFillingZeroRSSeq ε u εu dt dy k
    (∀ {i j : Γ}, i ≠ j → pairCorrWick (realPack E.rho E.fa E.fb) i j =
      (((1 / 4 : ℝ) * (spinBlock W.f .up .up i j ^ 2 + spinBlock W.rho .up .up i j ^ 2 -
        ((1 + εu) / 2) * (spinBlock W.f .up .down i j ^ 2 + spinBlock W.rho .up .down i j ^ 2) +
        ((1 - εu) / 2) * spinBlock W.rho .up .down i i *
          spinBlock W.rho .up .down j j) : ℝ) : ℂ)) ∧
    (∀ j : Γ, pairCorrWick (realPack E.rho E.fa E.fb) j j =
      (((1 / 4 : ℝ) * (1 - εu * spinBlock W.rho .up .down j j ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨hpack, hruuT, hrudT, _, _, hOffρuu, _, _, hOffFud⟩ :=
    w2_blocks_pack P hε_symm hε_off hεu hu dt dy k
  dsimp only at hpack hruuT hrudT hOffρuu hOffFud ⊢
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · have ht2 := pairWickTerm2_w2_halfFilling_eq_zero P hε_symm hε_off hεu hu dt dy k i j
    dsimp only at ht2
    rw [pairCorrWick_ne _ hij, ht2, mul_zero, sub_zero, hpack, pairWickTerm1_def]
    have hf_ii : (w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, i) (.down, i) = 0 :=
      P.isOffMatrix_diag_eq_zero hOffFud i
    have hf_jj : (w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, j) (.down, j) = 0 :=
      P.isOffMatrix_diag_eq_zero hOffFud j
    have hruu_ji : (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, j) (.up, i) =
        (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, i) (.up, j) :=
      congr_fun (congr_fun hruuT i) j
    have hrud_ji : (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, j) (.down, i) =
        (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, i) (.down, j) :=
      congr_fun (congr_fun hrudT i) j
    simp only [wick4_def, realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      Matrix.smul_apply, Matrix.map_apply, ofSpinBlocks_up_up, ofSpinBlocks_up_down,
      ofSpinBlocks_down_up, ofSpinBlocks_down_down, spinBlock_apply, smul_eq_mul,
      Complex.coe_algebraMap]
    rw [hf_ii, hf_jj, hruu_ji, hrud_ji]; push_cast
    have hεuC : (εu : ℂ) ^ 2 = 1 := by exact_mod_cast hεu
    ring_nf; rw [Complex.I_sq, hεuC]; ring
  · have hr0 : (w2HalfFillingZeroRSSeq ε u εu dt dy k).rho (.up, j) (.up, j) = 0 :=
      P.isOffMatrix_diag_eq_zero hOffρuu j
    have hf0 : (w2HalfFillingZeroRSSeq ε u εu dt dy k).f (.up, j) (.down, j) = 0 :=
      P.isOffMatrix_diag_eq_zero hOffFud j
    rw [hpack, pairCorrWick_diag]
    simp only [realPack_def, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_11,
      ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
      Matrix.smul_apply, Matrix.map_apply, spinBlock_apply, smul_eq_mul, Complex.coe_algebraMap]
    rw [hr0, hf0]; push_cast; ring

/-- Weighted Monte Carlo expectation identity for the pair-pair correlation in the $w_2 = 1$
representation at half-filling for both $i \ne j$ and $i = j$. -/
theorem theorem_4_4_b_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    {u εu : ℝ} (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (dt : ℝ)
    (dy : Ω → ℕ → Γ → ℝ) (k : ℕ) (weight : Ω → ℝ)
    (hZ : ∫ ω, weight ω ∂μ ≠ 0)
    (hIntNe : ∀ {i j : Γ}, i ≠ j → Integrable (fun ω ↦
      (let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ω) k
       spinBlock W.f .up .up i j ^ 2 + spinBlock W.rho .up .up i j ^ 2 -
         ((1 + εu) / 2) * (spinBlock W.f .up .down i j ^ 2 +
           spinBlock W.rho .up .down i j ^ 2) +
         ((1 - εu) / 2) * spinBlock W.rho .up .down i i *
           spinBlock W.rho .up .down j j) * weight ω) μ)
    (hIntDiag : ∀ j : Γ, Integrable (fun ω ↦
      (let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ω) k
       1 - εu * spinBlock W.rho .up .down j j ^ 2) * weight ω) μ) :
    Integrable weight μ ∧ ((∫ ω, weight ω ∂μ : ℝ) : ℂ) ≠ 0 ∧
    (∀ {i j : Γ}, i ≠ j →
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ω) k
        pairCorrWick (realPack E.rho E.fa E.fb) i j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ω) k
        pairCorrWick (realPack E.rho E.fa E.fb) i j) =
      (((1 / 4 : ℝ) * weightedMCExpect μ weight (fun ω ↦
          let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ω) k
          spinBlock W.f .up .up i j ^ 2 + spinBlock W.rho .up .up i j ^ 2 -
            ((1 + εu) / 2) * (spinBlock W.f .up .down i j ^ 2 +
              spinBlock W.rho .up .down i j ^ 2) +
            ((1 - εu) / 2) * spinBlock W.rho .up .down i i *
              spinBlock W.rho .up .down j j) : ℝ) : ℂ)) ∧
    (∀ j : Γ,
      Integrable (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ω) k
        pairCorrWick (realPack E.rho E.fa E.fb) j j * (weight ω : ℂ)) μ ∧
      complexMCExpect μ weight (fun ω ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ω) k
        pairCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 4 : ℝ) * weightedMCExpect μ weight (fun ω ↦
          let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ω) k
          1 - εu * spinBlock W.rho .up .down j j ^ 2) : ℝ) : ℂ)) :=
  ⟨integrable_of_integral_ne_zero' hZ, Complex.ofReal_ne_zero.mpr hZ,
    fun hij ↦ ⟨integrable_complex_mul_of_pathwise μ (1 / 4)
        (fun ω ↦ (theorem_4_4_b_pathwise P hε_symm hε_off hεu hu dt (dy ω) k).1 hij)
        (hIntNe hij),
      complexMCExpect_of_pathwise μ (1 / 4)
        (fun ω ↦ (theorem_4_4_b_pathwise P hε_symm hε_off hεu hu dt (dy ω) k).1 hij)⟩,
    fun j ↦ ⟨integrable_complex_mul_of_pathwise μ (1 / 4)
        (fun ω ↦ (theorem_4_4_b_pathwise P hε_symm hε_off hεu hu dt (dy ω) k).2 j)
        (hIntDiag j),
      complexMCExpect_of_pathwise μ (1 / 4)
        (fun ω ↦ (theorem_4_4_b_pathwise P hε_symm hε_off hεu hu dt (dy ω) k).2 j)⟩⟩

end Theorem43And44Body

/-! ### 2. Bipartite Field-Flip Evenness of the Half-Filling Energies and Actions

Corresponds to Section 4.4 (`arXiv:2511.13581v1`, lines 1647–1648):
$W(\rho_t(-\phi)) = W(\rho_t(\phi))$, $V(-\phi) = V(\phi)$,
$W(\rho_t(-\xi)) = W(\rho_t(\xi))$, and $V(-\xi) = V(\xi)$ on any bipartite lattice. -/

section BipartiteFieldFlipEvenness

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

private lemma signMat_conj_mul (P : BipartitePartition Γ) (A B : Matrix Γ Γ ℝ) :
    (P.signMat * A * P.signMat) * (P.signMat * B * P.signMat) =
      P.signMat * (A * B) * P.signMat := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P.signMat P.signMat,
    P.signMat_mul_self, Matrix.one_mul]

private lemma signMat_conj_diag (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) (j : Γ) :
    (P.signMat * M * P.signMat) j j = M j j := by
  have hOn : P.IsOnMatrix (diagExtract M) := P.isOnMatrix_diagExtract M
  have hconj := congr_fun (congr_fun ((P.isOnMatrix_iff_signMat_conj _).mp hOn) j) j
  have h1 : (P.signMat * M * P.signMat) j j =
      (P.signMat * diagExtract M * P.signMat) j j := by
    rw [P.signMat_conj_eq_onPart_sub_offPart, P.signMat_conj_eq_onPart_sub_offPart]
    classical simp [P.onPart_apply, P.offPart_apply, diagExtract_apply]
  simpa [diagExtract_apply] using h1.trans hconj

private lemma diagExtract_neg_signMat_conj (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) :
    diagExtract (-(P.signMat * M * P.signMat)) = -diagExtract M := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [diagExtract_apply, signMat_conj_diag]
  · simp [diagExtract_apply, hij]

private lemma trace_mul_neg_signMat_conj (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (M : Matrix Γ Γ ℝ) :
    Matrix.trace (ε * -(P.signMat * M * P.signMat)) = Matrix.trace (ε * M) := by
  have hSε : P.signMat * ε * P.signMat = -ε := (P.isOffMatrix_iff_signMat_conj ε).mp hε_off
  have h1 : P.signMat * (ε * (P.signMat * M)) = -ε * M := by
    calc P.signMat * (ε * (P.signMat * M))
        = (P.signMat * ε * P.signMat) * M := by simp only [Matrix.mul_assoc]
      _ = -ε * M := by rw [hSε]
  rw [Matrix.mul_neg, Matrix.trace_neg, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (ε * (P.signMat * M)) P.signMat, h1,
    Matrix.neg_mul, Matrix.trace_neg, neg_neg]

omit [Fintype Γ] [DecidableEq Γ] in
private lemma finExtend_neg {k : ℕ} (φ : Fin k → Γ → ℝ) :
    finExtend (-φ) = -finExtend φ := by
  ext n j
  by_cases h : n < k <;> simp [finExtend_eq, h]

/-- Chiral sublattice conjugation of `w1HalfFillingSeq` under field negation `dx ↦ -dx`:
negating the driving field sends $(\rho_n, F_n) \mapsto (-S \rho_n S, S F_n S)$ where
$S = \mathrm{diag}(+1 \text{ on } \Gamma_A, -1 \text{ on } \Gamma_B)$. -/
theorem w1HalfFillingSeq_neg_field (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u dt : ℝ) (dx : ℕ → Γ → ℝ) (n : ℕ) :
    (w1HalfFillingSeq ε u dt (-dx) n).rhoUp =
      -(P.signMat * (w1HalfFillingSeq ε u dt dx n).rhoUp * P.signMat) ∧
    (w1HalfFillingSeq ε u dt (-dx) n).fUp =
      P.signMat * (w1HalfFillingSeq ε u dt dx n).fUp * P.signMat := by
  have hSε : P.signMat * ε * P.signMat = -ε := (P.isOffMatrix_iff_signMat_conj ε).mp hε_off
  have hSDiag : ∀ d : Γ → ℝ, P.signMat * Matrix.diagonal d * P.signMat = Matrix.diagonal d :=
    fun d ↦ (P.isOnMatrix_iff_signMat_conj _).mp (P.isOnMatrix_diagonal d)
  have hconjSub : ∀ A B : Matrix Γ Γ ℝ,
      P.signMat * A * P.signMat - P.signMat * B * P.signMat =
        P.signMat * (A - B) * P.signMat := fun A B ↦ by rw [Matrix.mul_sub, Matrix.sub_mul]
  induction n with
  | zero => simp [w1HalfFillingSeq_zero]
  | succ n ih =>
    obtain ⟨hρ, hF⟩ := ih
    set H := w1HalfFillingSeq ε u dt dx n
    set dh := w1HalfFillingDh ε u dt (dx n) H.rhoUp
    have hdh : w1HalfFillingDh ε u dt ((-dx) n) (w1HalfFillingSeq ε u dt (-dx) n).rhoUp =
        -(P.signMat * dh * P.signMat) := by
      have hdiagNeg : Matrix.diagonal ((-dx) n) = -Matrix.diagonal (dx n) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hρ, w1HalfFillingDh_eq, diagExtract_neg_signMat_conj, hdiagNeg]
      have hconj : P.signMat * dh * P.signMat =
          dt • ε + (|u| * dt / 2) • diagExtract H.rhoUp -
            Real.sqrt |u| • Matrix.diagonal (dx n) := by
        rw [show dh = _ from w1HalfFillingDh_eq ε u dt (dx n) H.rhoUp]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hSε,
          diagExtract_def, hSDiag, smul_neg, neg_neg]
      rw [hconj]; simp only [smul_neg]; abel
    have h1F : 1 - (w1HalfFillingSeq ε u dt (-dx) n).fUp =
        P.signMat * (1 - H.fUp) * P.signMat := by
      rw [hF]; simp [Matrix.mul_sub, Matrix.sub_mul, P.signMat_mul_self]
    have h1Fp : 1 + (w1HalfFillingSeq ε u dt (-dx) n).fUp =
        P.signMat * (1 + H.fUp) * P.signMat := by
      rw [hF]; simp [Matrix.mul_add, Matrix.add_mul, P.signMat_mul_self]
    have hdρ : w1HalfFillingStepRho
          (w1HalfFillingDh ε u dt ((-dx) n) (w1HalfFillingSeq ε u dt (-dx) n).rhoUp)
          (w1HalfFillingSeq ε u dt (-dx) n).rhoUp
          (w1HalfFillingSeq ε u dt (-dx) n).fUp =
        -(P.signMat * w1HalfFillingStepRho dh H.rhoUp H.fUp * P.signMat) := by
      rw [hdh, w1HalfFillingStepRho_eq, w1HalfFillingStepRho_eq, h1F, h1Fp, hρ]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, signMat_conj_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← smul_neg, neg_sub]
      congr 1; abel
    have hdF : w1HalfFillingStepF
          (w1HalfFillingDh ε u dt ((-dx) n) (w1HalfFillingSeq ε u dt (-dx) n).rhoUp)
          (w1HalfFillingSeq ε u dt (-dx) n).rhoUp
          (w1HalfFillingSeq ε u dt (-dx) n).fUp =
        P.signMat * w1HalfFillingStepF dh H.rhoUp H.fUp * P.signMat := by
      have hprod : (1 - (w1HalfFillingSeq ε u dt (-dx) n).fUp) *
            w1HalfFillingDh ε u dt ((-dx) n) (w1HalfFillingSeq ε u dt (-dx) n).rhoUp *
            (w1HalfFillingSeq ε u dt (-dx) n).rhoUp =
          P.signMat * ((1 - H.fUp) * dh * H.rhoUp) * P.signMat := by
        rw [hdh, h1F, hρ]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, signMat_conj_mul]
      have hprodT : (P.signMat * ((1 - H.fUp) * dh * H.rhoUp) * P.signMat)ᵀ =
          P.signMat * ((1 - H.fUp) * dh * H.rhoUp)ᵀ * P.signMat := by
        simp only [Matrix.transpose_mul, P.signMat_transpose, Matrix.mul_assoc]
      rw [w1HalfFillingStepF_eq, w1HalfFillingStepF_eq, hprod, hprodT, hconjSub,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [w1HalfFillingSeq_succ, w1HalfFillingSeq_succ, w1HalfFillingStep_eq,
      w1HalfFillingStep_eq]
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [hdρ, hρ, Matrix.mul_add, Matrix.add_mul, neg_add]
    · rw [hdF, hF, Matrix.mul_add, Matrix.add_mul]

/-- Chiral sublattice sign-flip invariance of the $w_1 = 1$ half-filling energy functional. -/
theorem w1HalfFillingEnergyW_neg_signMat_conj (P : BipartitePartition Γ)
    {ε : Matrix Γ Γ ℝ} (hε_off : P.IsOffMatrix ε) (u : ℝ) (ρUp : Matrix Γ Γ ℝ) :
    w1HalfFillingEnergyW ε u (-(P.signMat * ρUp * P.signMat)) =
      w1HalfFillingEnergyW ε u ρUp := by
  rw [w1HalfFillingEnergyW_eq, w1HalfFillingEnergyW_eq,
    trace_mul_neg_signMat_conj P hε_off ρUp]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.neg_apply, signMat_conj_diag, neg_sq]

/-- Pathwise field-flip evenness of `w1HalfFillingEnergyW` along `w1HalfFillingSeq`. -/
theorem w1HalfFillingSeq_energy_neg_field (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u dt : ℝ) (dx : ℕ → Γ → ℝ) (n : ℕ) :
    w1HalfFillingEnergyW ε u (w1HalfFillingSeq ε u dt (-dx) n).rhoUp =
      w1HalfFillingEnergyW ε u (w1HalfFillingSeq ε u dt dx n).rhoUp := by
  rw [(w1HalfFillingSeq_neg_field P hε_off u dt dx n).1,
    w1HalfFillingEnergyW_neg_signMat_conj P hε_off]

/-- Field-flip evenness $W(\rho_t(-\phi)) = W(\rho_t(\phi))$ along the deterministic
$w_1 = 1$ Euler-ODE trajectory `w1ODETraj`. -/
theorem w1ODETraj_energy_neg (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    w1HalfFillingEnergyW ε u (w1ODETraj ε u dt (-φ) n).rhoUp =
      w1HalfFillingEnergyW ε u (w1ODETraj ε u dt φ n).rhoUp := by
  have hdx : (fun m ↦ dt • finExtend (-φ) m) = -(fun m ↦ dt • finExtend φ m) := by
    ext m j; rw [finExtend_neg]; simp
  rw [w1ODETraj_eq, w1ODETraj_eq, hdx, w1HalfFillingSeq_energy_neg_field P hε_off]

/-- Field-flip evenness of `w1HalfFillingEnergyW` along the unrescaled SDE trajectory
`w1Traj`. -/
theorem w1Traj_energy_neg (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    w1HalfFillingEnergyW ε u (w1Traj ε u dt (-φ) n).rhoUp =
      w1HalfFillingEnergyW ε u (w1Traj ε u dt φ n).rhoUp := by
  have hdx : (fun m ↦ Real.sqrt dt • finExtend (-φ) m) =
      -(fun m ↦ Real.sqrt dt • finExtend φ m) := by
    ext m j; rw [finExtend_neg]; simp
  rw [w1Traj_eq, w1Traj_eq, hdx, w1HalfFillingSeq_energy_neg_field P hε_off]

/-- Field-flip evenness of the Boltzmann path weight `w1BoltzmannWeight`. -/
theorem w1BoltzmannWeight_neg (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) :
    w1BoltzmannWeight ε u dt (-φ) = w1BoltzmannWeight ε u dt φ := by
  rw [w1BoltzmannWeight_def, w1BoltzmannWeight_def]
  simp_rw [w1Traj_energy_neg P hε_off]

/-- Field-flip evenness $V(-\phi) = V(\phi)$ of the discrete $w_1 = 1$ action functional
`zeroTempActionW1`. -/
theorem zeroTempActionW1_neg (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) :
    zeroTempActionW1 ε u dt (-φ) = zeroTempActionW1 ε u dt φ := by
  rw [zeroTempActionW1_eq, zeroTempActionW1_eq]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [w1ODETraj_energy_neg P hε_off]
  simp only [Pi.neg_apply, neg_sq]

omit [Fintype Γ] in
/-- Spin-diagonal bipartite chiral matrix $\mathrm{diag}(\sigma, \sigma)$ acting identically on
both spin sectors of `SpinSite Γ`. -/
def BipartitePartition.diagSignMat (P : BipartitePartition Γ) : RMat Γ :=
  ofSpinBlocks P.signMat 0 0 P.signMat

omit [Fintype Γ] in
theorem BipartitePartition.diagSignMat_def (P : BipartitePartition Γ) :
    P.diagSignMat = ofSpinBlocks P.signMat 0 0 P.signMat := by rfl

omit [Fintype Γ] in
private lemma diagSignMat_transpose (P : BipartitePartition Γ) :
    P.diagSignMatᵀ = P.diagSignMat := by
  ext ⟨σ, i⟩ ⟨τ, j⟩
  have hs : P.signMat j i = P.signMat i j := congr_fun (congr_fun P.signMat_transpose i) j
  cases σ <;> cases τ <;> simp [BipartitePartition.diagSignMat_def, hs]

omit [Fintype Γ] [DecidableEq Γ] in
private lemma spinBlock_ofSpinBlocks_all (A B C D : Matrix Γ Γ ℝ) :
    spinBlock (ofSpinBlocks A B C D) .up .up = A ∧
    spinBlock (ofSpinBlocks A B C D) .up .down = B ∧
    spinBlock (ofSpinBlocks A B C D) .down .up = C ∧
    spinBlock (ofSpinBlocks A B C D) .down .down = D :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma diagSignMat_mul_self (P : BipartitePartition Γ) :
    P.diagSignMat * P.diagSignMat = 1 := by
  rw [← ofSpinBlocks_spinBlock (P.diagSignMat * P.diagSignMat), ← ofSpinBlocks_spinBlock 1]
  obtain ⟨huu, hud, hdu, hdd⟩ := spinBlock_ofSpinBlocks_all P.signMat 0 0 P.signMat
  have hS := P.signMat_mul_self
  congr 1 <;>
    simp [spinBlock_mul, BipartitePartition.diagSignMat_def, huu, hud, hdu, hdd, hS]

private lemma diagSignMat_conj_mul (P : BipartitePartition Γ) (A B : RMat Γ) :
    (P.diagSignMat * A * P.diagSignMat) * (P.diagSignMat * B * P.diagSignMat) =
      P.diagSignMat * (A * B) * P.diagSignMat := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P.diagSignMat P.diagSignMat,
    diagSignMat_mul_self, Matrix.one_mul]

private lemma diagSignMat_conj_ofSpinBlocks (P : BipartitePartition Γ)
    (A B C D : Matrix Γ Γ ℝ) :
    P.diagSignMat * ofSpinBlocks A B C D * P.diagSignMat =
      ofSpinBlocks (P.signMat * A * P.signMat) (P.signMat * B * P.signMat)
        (P.signMat * C * P.signMat) (P.signMat * D * P.signMat) := by
  rw [← ofSpinBlocks_spinBlock (P.diagSignMat * ofSpinBlocks A B C D * P.diagSignMat)]
  obtain ⟨suu, sud, sdu, sdd⟩ := spinBlock_ofSpinBlocks_all P.signMat 0 0 P.signMat
  obtain ⟨auu, aud, adu, add⟩ := spinBlock_ofSpinBlocks_all A B C D
  congr 1 <;>
    simp [spinBlock_mul, BipartitePartition.diagSignMat_def, suu, sud, sdu, sdd,
      auu, aud, adu, add, Matrix.mul_assoc]

private lemma diagSignMat_conj_spinBlock (P : BipartitePartition Γ) (M : RMat Γ)
    (σ τ : Spin) :
    spinBlock (P.diagSignMat * M * P.diagSignMat) σ τ =
      P.signMat * spinBlock M σ τ * P.signMat := by
  conv_lhs => rw [← ofSpinBlocks_spinBlock M, diagSignMat_conj_ofSpinBlocks]
  cases σ <;> cases τ <;> rfl

private lemma swapP_conj_diagSignMat_conj (P : BipartitePartition Γ) (F : RMat Γ) :
    swapP * (P.diagSignMat * F * P.diagSignMat) * swapP =
      P.diagSignMat * (swapP * F * swapP) * P.diagSignMat := by
  rw [← ofSpinBlocks_spinBlock (swapP * (P.diagSignMat * F * P.diagSignMat) * swapP),
    ← ofSpinBlocks_spinBlock (P.diagSignMat * (swapP * F * swapP) * P.diagSignMat)]
  simp [swapP_conj_spinBlock, diagSignMat_conj_spinBlock]

/-- Chiral sublattice conjugation of `w2HalfFillingZeroRSSeq` under field negation `dy ↦ -dy`:
negating the driving field sends $(\rho_n, F_n) \mapsto (-D \rho_n D, D F_n D)$ where
$D = \mathrm{diag}(S, S)$. -/
theorem w2HalfFillingZeroRSSeq_neg_field (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u εu dt : ℝ) (dy : ℕ → Γ → ℝ) (n : ℕ) :
    (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rho =
      -(P.diagSignMat * (w2HalfFillingZeroRSSeq ε u εu dt dy n).rho * P.diagSignMat) ∧
    (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).f =
      P.diagSignMat * (w2HalfFillingZeroRSSeq ε u εu dt dy n).f * P.diagSignMat := by
  have hSε : P.signMat * ε * P.signMat = -ε := (P.isOffMatrix_iff_signMat_conj ε).mp hε_off
  have hSDiag : ∀ d : Γ → ℝ, P.signMat * Matrix.diagonal d * P.signMat = Matrix.diagonal d :=
    fun d ↦ (P.isOnMatrix_iff_signMat_conj _).mp (P.isOnMatrix_diagonal d)
  have hconjSub : ∀ A B : RMat Γ,
      P.diagSignMat * A * P.diagSignMat - P.diagSignMat * B * P.diagSignMat =
        P.diagSignMat * (A - B) * P.diagSignMat := fun A B ↦ by rw [Matrix.mul_sub, Matrix.sub_mul]
  induction n with
  | zero => simp [w2HalfFillingZeroRSSeq_zero]
  | succ n ih =>
    obtain ⟨hρ, hF⟩ := ih
    set W := w2HalfFillingZeroRSSeq ε u εu dt dy n
    set dh := w2HalfFillingZeroRSDh ε u εu dt (dy n) W.rho
    have hdh : w2HalfFillingZeroRSDh ε u εu dt ((-dy) n)
          (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rho =
        -(P.diagSignMat * dh * P.diagSignMat) := by
      have hud : spinBlock (-(P.diagSignMat * W.rho * P.diagSignMat)) .up .down =
          -(P.signMat * spinBlock W.rho .up .down * P.signMat) := by
        rw [spinBlock_neg, diagSignMat_conj_spinBlock]
      rw [hρ, w2HalfFillingZeroRSDh_eq, hud, diagExtract_neg_signMat_conj]
      rw [show dh = _ from w2HalfFillingZeroRSDh_eq ε u εu dt (dy n) W.rho]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
        diagSignMat_conj_ofSpinBlocks, hSε, diagExtract_def, hSDiag, Matrix.mul_zero,
        Matrix.zero_mul]
      ext ⟨σ, i⟩ ⟨τ, j⟩
      cases σ <;> cases τ <;> by_cases hij : i = j <;> simp [hij] <;> ring
    have hdhT : (w2HalfFillingZeroRSDh ε u εu dt ((-dy) n)
          (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rho)ᵀ =
        -(P.diagSignMat * dhᵀ * P.diagSignMat) := by
      rw [hdh, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
        diagSignMat_transpose, Matrix.mul_assoc]
    have hρT : (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rhoᵀ =
        -(P.diagSignMat * W.rhoᵀ * P.diagSignMat) := by
      rw [hρ, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
        diagSignMat_transpose, Matrix.mul_assoc]
    have h1F : 1 - (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).f =
        P.diagSignMat * (1 - W.f) * P.diagSignMat := by
      rw [hF]; simp [Matrix.mul_sub, Matrix.sub_mul, diagSignMat_mul_self]
    have h1Ft : 1 + swapP * (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).f * swapP =
        P.diagSignMat * (1 + swapP * W.f * swapP) * P.diagSignMat := by
      rw [hF, swapP_conj_diagSignMat_conj]
      simp [Matrix.mul_add, Matrix.add_mul, diagSignMat_mul_self]
    have hdρ : w2HalfFillingStepRho
          (w2HalfFillingZeroRSDh ε u εu dt ((-dy) n)
            (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rho)
          (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rho
          (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).f =
        -(P.diagSignMat * w2HalfFillingStepRho dh W.rho W.f * P.diagSignMat) := by
      rw [w2HalfFillingStepRho_eq, w2HalfFillingStepRho_eq]
      dsimp only
      rw [h1F, h1Ft, hdhT, hdh, hρ]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, diagSignMat_conj_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← smul_neg, neg_sub]
      congr 1; abel
    have hdF : w2HalfFillingZeroRSStepF
          (w2HalfFillingZeroRSDh ε u εu dt ((-dy) n)
            (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rho)
          (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rho
          (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).f =
        P.diagSignMat * w2HalfFillingZeroRSStepF dh W.rho W.f * P.diagSignMat := by
      have hprod : (1 - (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).f) *
            w2HalfFillingZeroRSDh ε u εu dt ((-dy) n)
              (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rho *
            (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rhoᵀ =
          P.diagSignMat * ((1 - W.f) * dh * W.rhoᵀ) * P.diagSignMat := by
        rw [h1F, hdh, hρT]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, diagSignMat_conj_mul]
      have hprodT : (P.diagSignMat * ((1 - W.f) * dh * W.rhoᵀ) * P.diagSignMat)ᵀ =
          P.diagSignMat * ((1 - W.f) * dh * W.rhoᵀ)ᵀ * P.diagSignMat := by
        simp only [Matrix.transpose_mul, diagSignMat_transpose, Matrix.mul_assoc]
      rw [w2HalfFillingZeroRSStepF_eq, w2HalfFillingZeroRSStepF_eq, hprod, hprodT, hconjSub,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [w2HalfFillingZeroRSSeq_succ, w2HalfFillingZeroRSSeq_succ,
      w2HalfFillingZeroRSStep_eq, w2HalfFillingZeroRSStep_eq]
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [hdρ, hρ, Matrix.mul_add, Matrix.add_mul, neg_add]
    · rw [hdF, hF, Matrix.mul_add, Matrix.add_mul]

/-- Chiral sublattice sign-flip invariance of the $w_2 = 1$ half-filling energy functional. -/
theorem w2HalfFillingEnergyW_neg_diagSignMat_conj (P : BipartitePartition Γ)
    {ε : Matrix Γ Γ ℝ} (hε_off : P.IsOffMatrix ε) (u : ℝ) (ρ : RMat Γ) :
    let ρ' := -(P.diagSignMat * ρ * P.diagSignMat)
    w2HalfFillingEnergyW ε u (spinBlock ρ' .up .up) (spinBlock ρ' .up .down) =
      w2HalfFillingEnergyW ε u (spinBlock ρ .up .up) (spinBlock ρ .up .down) := by
  dsimp only
  rw [spinBlock_neg, spinBlock_neg, diagSignMat_conj_spinBlock, diagSignMat_conj_spinBlock,
    w2HalfFillingEnergyW_eq, w2HalfFillingEnergyW_eq,
    trace_mul_neg_signMat_conj P hε_off (spinBlock ρ .up .up)]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.neg_apply, signMat_conj_diag, neg_sq]

/-- Pathwise field-flip evenness of `w2HalfFillingEnergyW` along `w2HalfFillingZeroRSSeq`. -/
theorem w2HalfFillingZeroRSSeq_energy_neg_field (P : BipartitePartition Γ)
    {ε : Matrix Γ Γ ℝ} (hε_off : P.IsOffMatrix ε) (u εu dt : ℝ) (dy : ℕ → Γ → ℝ) (n : ℕ) :
    let ρm := (w2HalfFillingZeroRSSeq ε u εu dt (-dy) n).rho
    let ρp := (w2HalfFillingZeroRSSeq ε u εu dt dy n).rho
    w2HalfFillingEnergyW ε u (spinBlock ρm .up .up) (spinBlock ρm .up .down) =
      w2HalfFillingEnergyW ε u (spinBlock ρp .up .up) (spinBlock ρp .up .down) := by
  dsimp only
  rw [(w2HalfFillingZeroRSSeq_neg_field P hε_off u εu dt dy n).1]
  exact w2HalfFillingEnergyW_neg_diagSignMat_conj P hε_off u _

/-- Field-flip evenness $W(\rho_t(-\xi)) = W(\rho_t(\xi))$ along the deterministic
$w_2 = 1$ Euler-ODE trajectory `w2ODETraj`. -/
theorem w2ODETraj_energy_neg (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) (n : ℕ) :
    let ρm := (w2ODETraj ε u εu dt (-ξ) n).rho
    let ρp := (w2ODETraj ε u εu dt ξ n).rho
    w2HalfFillingEnergyW ε u (spinBlock ρm .up .up) (spinBlock ρm .up .down) =
      w2HalfFillingEnergyW ε u (spinBlock ρp .up .up) (spinBlock ρp .up .down) := by
  dsimp only
  have hdy : (fun m ↦ dt • finExtend (-ξ) m) = -(fun m ↦ dt • finExtend ξ m) := by
    ext m j; rw [finExtend_neg]; simp
  rw [w2ODETraj_eq, w2ODETraj_eq, hdy]
  exact w2HalfFillingZeroRSSeq_energy_neg_field P hε_off u εu dt _ n

/-- Field-flip evenness of `w2HalfFillingEnergyW` along the unrescaled SDE trajectory
`w2Traj`. -/
theorem w2Traj_energy_neg (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) (n : ℕ) :
    let ρm := (w2Traj ε u εu dt (-ξ) n).rho
    let ρp := (w2Traj ε u εu dt ξ n).rho
    w2HalfFillingEnergyW ε u (spinBlock ρm .up .up) (spinBlock ρm .up .down) =
      w2HalfFillingEnergyW ε u (spinBlock ρp .up .up) (spinBlock ρp .up .down) := by
  dsimp only
  have hdy : (fun m ↦ Real.sqrt dt • finExtend (-ξ) m) =
      -(fun m ↦ Real.sqrt dt • finExtend ξ m) := by
    ext m j; rw [finExtend_neg]; simp
  rw [w2Traj_eq, w2Traj_eq, hdy]
  exact w2HalfFillingZeroRSSeq_energy_neg_field P hε_off u εu dt _ n

/-- Field-flip evenness of the Boltzmann path weight `w2BoltzmannWeight`. -/
theorem w2BoltzmannWeight_neg (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) :
    w2BoltzmannWeight ε u εu dt (-ξ) = w2BoltzmannWeight ε u εu dt ξ := by
  rw [w2BoltzmannWeight_def, w2BoltzmannWeight_def]
  congr 2; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only
  rw [w2Traj_energy_neg P hε_off]

/-- Field-flip evenness $V(-\xi) = V(\xi)$ of the discrete $w_2 = 1$ action functional
`zeroTempActionW2`. -/
theorem zeroTempActionW2_neg (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) :
    zeroTempActionW2 ε u εu dt (-ξ) = zeroTempActionW2 ε u εu dt ξ := by
  rw [zeroTempActionW2_eq, zeroTempActionW2_eq]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only
  rw [w2ODETraj_energy_neg P hε_off]
  simp only [Pi.neg_apply, neg_sq]

end BipartiteFieldFlipEvenness

end Papers.arxiv_2511_13581
