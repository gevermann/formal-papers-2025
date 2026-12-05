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

public import Papers.arxiv_2511_13581.Correlations
public import Papers.arxiv_2511_13581.ExactPfQMCWickReal

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Boltzmann Cutoff Regularization and Physical PfQMC Expectation Bridges

Formalizes Sections 4.3–4.4 of Detlef Lehmann, *Thermodynamics of the Fermi-Hubbard Model through
Stochastic Calculus and Girsanov Transformation* (`arXiv:2511.13581v1`), under standard Lean axioms:

1. **Box-cutoff Boltzmann regularization ($k \ge 0$, $R > 0$)**: defines `w1BoltzmannBoxWeight`
   and `w2BoltzmannBoxWeight` on `noiseBox Γ k R`, proves continuity of trajectories, weights,
   actions, and Wick observables, establishes unconditional integrability and positivity,
   instantiates Theorems 4.3–4.4 expectation identities (`theorem_4_3_a_expect_box` through
   `theorem_4_4_b_expect_box`), proves Gaussian-density change-of-variables lemmas, and derives
   Section 4.4 rescaling ratios (`zeroTemp_boltzmann_rescaling_ratio_w1_box`, `_w2_box`).
2. **Physical $C_{\mathrm{spin}}$ / $C_{\mathrm{pair}}$ PfQMC bridges**: connects `complexMCExpect`
   with $\mathrm{Re}(Z_k)$ to `weightedMCExpect` and the $k \to \infty$ limits
   (`pfqmc_spinCorr_w1_real_tendsto` through `theorem_4_4_b_pfqmc_expect_tendsto`).

## Formalization notes

See `README.md` for finite-$k$ forward-Euler counterexample and repair notes.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped Matrix ENNReal NNReal

local notation:max "CMat " Γ:arg => Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ
local notation:max "RMat " Γ:arg => Matrix (SpinSite Γ) (SpinSite Γ) ℝ

section ImportedDefAPI
variable {Γ : Type*}

private lemma finExtend_eq {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    finExtend φ n = if h : n < k then φ ⟨n, h⟩ else 0 := rfl

private lemma noiseBox_eq (k : ℕ) (R : ℝ) :
    noiseBox Γ k R = Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-R) R := rfl

private lemma siteGaussianMeasure_eq [Fintype Γ] :
    siteGaussianMeasure Γ = Measure.pi fun _ : Γ ↦ gaussianReal 0 1 := rfl

private lemma w1HalfFillingStepRho_eq [DecidableEq Γ] [Fintype Γ]
    (dh ρUp FUp : Matrix Γ Γ ℝ) :
    w1HalfFillingStepRho dh ρUp FUp =
      (1 / 2 : ℝ) • ((1 - FUp) * dh * (1 + FUp) - ρUp * dh * ρUp) := rfl

private lemma w1HalfFillingStepF_eq [DecidableEq Γ] [Fintype Γ]
    (dh ρUp FUp : Matrix Γ Γ ℝ) :
    w1HalfFillingStepF dh ρUp FUp =
      (1 / 2 : ℝ) • ((1 - FUp) * dh * ρUp - ((1 - FUp) * dh * ρUp)ᵀ) := rfl

private lemma w1HalfFillingStep_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : Γ → ℝ) (S : W1UpPair Γ) :
    w1HalfFillingStep ε u dt dx S =
      let dh := w1HalfFillingDh ε u dt dx S.rhoUp
      ⟨S.rhoUp + w1HalfFillingStepRho dh S.rhoUp S.fUp,
        S.fUp + w1HalfFillingStepF dh S.rhoUp S.fUp⟩ := rfl

private lemma w1HalfFillingSeq_zero [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : ℕ → Γ → ℝ) :
    w1HalfFillingSeq ε u dt dx 0 = ⟨0, 0⟩ := rfl

private lemma w1HalfFillingSeq_succ [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : ℕ → Γ → ℝ) (n : ℕ) :
    w1HalfFillingSeq ε u dt dx (n + 1) =
      w1HalfFillingStep ε u dt (dx n) (w1HalfFillingSeq ε u dt dx n) := rfl

private lemma w2HalfFillingStepRho_eq [DecidableEq Γ] [Fintype Γ] (dh ρ F : RMat Γ) :
    w2HalfFillingStepRho dh ρ F =
      let Ft := swapP * F * swapP
      (1 / 2 : ℝ) • ((1 - F) * dh * (1 + Ft) - ρ * dhᵀ * ρ) := rfl

private lemma w2HalfFillingZeroRSStepF_eq [DecidableEq Γ] [Fintype Γ] (dh ρ F : RMat Γ) :
    w2HalfFillingZeroRSStepF dh ρ F =
      (1 / 2 : ℝ) • ((1 - F) * dh * ρᵀ - ((1 - F) * dh * ρᵀ)ᵀ) := rfl

private lemma w2HalfFillingZeroRSStep_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (dy : Γ → ℝ) (S : W2SpinPair Γ) :
    w2HalfFillingZeroRSStep ε u εu dt dy S =
      let dh := w2HalfFillingZeroRSDh ε u εu dt dy S.rho
      ⟨S.rho + w2HalfFillingStepRho dh S.rho S.f,
        S.f + w2HalfFillingZeroRSStepF dh S.rho S.f⟩ := rfl

private lemma w2HalfFillingZeroRSSeq_zero [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (dy : ℕ → Γ → ℝ) :
    w2HalfFillingZeroRSSeq ε u εu dt dy 0 = ⟨0, 0⟩ := rfl

private lemma w2HalfFillingZeroRSSeq_succ [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (dy : ℕ → Γ → ℝ) (n : ℕ) :
    w2HalfFillingZeroRSSeq ε u εu dt dy (n + 1) =
      w2HalfFillingZeroRSStep ε u εu dt (dy n)
        (w2HalfFillingZeroRSSeq ε u εu dt dy n) := rfl

private lemma realEulerStep_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (dx dy : Γ → ℝ) (S : RealBlocks Γ) :
    realEulerStep ε μ r s u w₁ w₂ εu dt dx dy S =
      let dh := realDh ε μ r s u w₁ w₂ εu dt dx dy S.rho
      ⟨S.rho + realStepRho u dt dh S.rho S.fa S.fb,
        S.fa + realStepFa u dt dh S.rho S.fa S.fb,
        S.fb + realStepFb u dt dh S.rho S.fa S.fb⟩ := rfl

private lemma realEulerSeq_zero [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (dx dy : ℕ → Γ → ℝ) :
    realEulerSeq ε μ r s u w₁ w₂ εu dt dx dy 0 = ⟨0, 0, 0⟩ := rfl

private lemma realEulerSeq_succ [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (dx dy : ℕ → Γ → ℝ) (n : ℕ) :
    realEulerSeq ε μ r s u w₁ w₂ εu dt dx dy (n + 1) =
      realEulerStep ε μ r s u w₁ w₂ εu dt (dx n) (dy n)
        (realEulerSeq ε μ r s u w₁ w₂ εu dt dx dy n) := rfl

private lemma w1Traj_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    w1Traj ε u dt φ n =
      w1HalfFillingSeq ε u dt (fun m ↦ Real.sqrt dt • finExtend φ m) n := rfl

private lemma w1ODETraj_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    w1ODETraj ε u dt φ n =
      w1HalfFillingSeq ε u dt (fun m ↦ dt • finExtend φ m) n := rfl

private lemma w2Traj_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) (n : ℕ) :
    w2Traj ε u εu dt ξ n =
      w2HalfFillingZeroRSSeq ε u εu dt (fun m ↦ Real.sqrt dt • finExtend ξ m) n := rfl

private lemma w2ODETraj_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) (n : ℕ) :
    w2ODETraj ε u εu dt ξ n =
      w2HalfFillingZeroRSSeq ε u εu dt (fun m ↦ dt • finExtend ξ m) n := rfl

end ImportedDefAPI

/-! ### 1. Box-Cutoff Boltzmann Regularization, Expectations, and Rescaling -/

section BoxCutoffRegularization

/-- Box cutoff of the $w_1 = 1$ half-filling Boltzmann weight on `noiseBox Γ k R`. -/
@[expose] def w1BoltzmannBoxWeight {Γ : Type*} [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u dt R : ℝ) {k : ℕ} : (Fin k → Γ → ℝ) → ℝ :=
  (noiseBox Γ k R).indicator (w1BoltzmannWeight ε u dt)

/-- Definitional unfolding lemma for `w1BoltzmannBoxWeight`. -/
theorem w1BoltzmannBoxWeight_def {Γ : Type*} [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u dt R : ℝ) (k : ℕ) : w1BoltzmannBoxWeight ε u dt R (k := k) =
      (noiseBox Γ k R).indicator (w1BoltzmannWeight ε u dt) := rfl

/-- Pointwise evaluation of `w1BoltzmannBoxWeight`. -/
@[simp] theorem w1BoltzmannBoxWeight_apply {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt R : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) :
    w1BoltzmannBoxWeight ε u dt R φ =
      (noiseBox Γ k R).indicator (w1BoltzmannWeight ε u dt) φ := rfl

/-- Box cutoff of the $w_2 = 1$ half-filling Boltzmann weight on `noiseBox Γ k R`. -/
@[expose] def w2BoltzmannBoxWeight {Γ : Type*} [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u εu dt R : ℝ) {k : ℕ} : (Fin k → Γ → ℝ) → ℝ :=
  (noiseBox Γ k R).indicator (w2BoltzmannWeight ε u εu dt)

/-- Definitional unfolding lemma for `w2BoltzmannBoxWeight`. -/
theorem w2BoltzmannBoxWeight_def {Γ : Type*} [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u εu dt R : ℝ) (k : ℕ) : w2BoltzmannBoxWeight ε u εu dt R (k := k) =
      (noiseBox Γ k R).indicator (w2BoltzmannWeight ε u εu dt) := rfl

/-- Pointwise evaluation of `w2BoltzmannBoxWeight`. -/
@[simp] theorem w2BoltzmannBoxWeight_apply {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt R : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) :
    w2BoltzmannBoxWeight ε u εu dt R ξ =
      (noiseBox Γ k R).indicator (w2BoltzmannWeight ε u εu dt) ξ := rfl

section Continuity

private lemma cdiag {X Γ : Type*} [TopologicalSpace X] [DecidableEq Γ] {f : X → Matrix Γ Γ ℝ}
    (hf : Continuous f) : Continuous (fun x ↦ diagExtract (f x)) :=
  continuous_matrix fun i j ↦ by
    by_cases h : i = j
    · subst h; simpa [diagExtract_apply] using hf.matrix_elem i i
    · simpa [diagExtract_apply, h] using continuous_const

private lemma csblk {X Γ : Type*} [TopologicalSpace X] {f : X → RMat Γ} (hf : Continuous f)
    (σ τ : Spin) : Continuous (fun x ↦ spinBlock (f x) σ τ) :=
  continuous_matrix fun _ _ ↦ hf.matrix_elem _ _

private lemma cspin {X Γ : Type*} [TopologicalSpace X] {A B C D : X → Matrix Γ Γ ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
    Continuous (fun x ↦ ofSpinBlocks (A x) (B x) (C x) (D x)) :=
  continuous_matrix fun ⟨σ, i⟩ ⟨τ, j⟩ ↦ by
    cases σ <;> cases τ
    · exact hA.matrix_elem i j
    · exact hB.matrix_elem i j
    · exact hC.matrix_elem i j
    · exact hD.matrix_elem i j

private lemma cflv {X Γ R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {A00 A01 A10 A11 : X → Matrix (SpinSite Γ) (SpinSite Γ) R} (h00 : Continuous A00)
    (h01 : Continuous A01) (h10 : Continuous A10) (h11 : Continuous A11) :
    Continuous (fun x ↦ ofFlavorBlocks (A00 x) (A01 x) (A10 x) (A11 x)) :=
  continuous_matrix fun ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩ ↦ by
    fin_cases f₁ <;> fin_cases f₂
    · exact h00.matrix_elem (σ₁, i) (σ₂, j)
    · exact h01.matrix_elem (σ₁, i) (σ₂, j)
    · exact h10.matrix_elem (σ₁, i) (σ₂, j)
    · exact h11.matrix_elem (σ₁, i) (σ₂, j)

private lemma continuous_w1EnergyW {X Γ : Type*} [TopologicalSpace X] [Fintype Γ]
    {ρ : X → Matrix Γ Γ ℝ} (hρ : Continuous ρ) (ε : Matrix Γ Γ ℝ) (u : ℝ) :
    Continuous (fun x ↦ w1HalfFillingEnergyW ε u (ρ x)) :=
  (continuous_finsetSum _ fun i _ ↦ (continuous_const.matrix_mul hρ).matrix_elem i i).sub
    ((continuous_finsetSum _ fun j _ ↦ (hρ.matrix_elem j j).pow 2).const_mul (|u| / 4))

private lemma continuous_w2EnergyW {X Γ : Type*} [TopologicalSpace X] [Fintype Γ]
    {ρ : X → RMat Γ} (hρ : Continuous ρ) (ε : Matrix Γ Γ ℝ) (u : ℝ) : Continuous (fun x ↦
      w2HalfFillingEnergyW ε u (spinBlock (ρ x) .up .up) (spinBlock (ρ x) .up .down)) :=
  (continuous_finsetSum _ fun i _ ↦ (continuous_const.matrix_mul
    (csblk hρ .up .up)).matrix_elem i i).sub ((continuous_finsetSum _ fun j _ ↦
      ((csblk hρ .up .down).matrix_elem j j).pow 2).const_mul (|u| / 4))

/-- Continuity of `finExtend` in `φ : Fin k → Γ → ℝ` at each discrete index `m : ℕ`. -/
theorem continuous_finExtend {Γ : Type*} {k : ℕ} (m : ℕ) :
    Continuous (fun φ : Fin k → Γ → ℝ ↦ finExtend φ m) := by
  simp_rw [finExtend_eq]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- Continuity of `w1HalfFillingSeq` along any continuously varying noise sequence. -/
theorem continuous_w1HalfFillingSeq {X Γ : Type*} [TopologicalSpace X] [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {dx : X → ℕ → Γ → ℝ}
    (hdx : ∀ m, Continuous (fun x ↦ dx x m)) (n : ℕ) :
    Continuous (fun x ↦ (w1HalfFillingSeq ε u dt (dx x) n).rhoUp) ∧
      Continuous (fun x ↦ (w1HalfFillingSeq ε u dt (dx x) n).fUp) := by
  induction n with
  | zero =>
    simp only [w1HalfFillingSeq_zero]
    exact ⟨continuous_const, continuous_const⟩
  | succ n ih =>
    obtain ⟨hρ, hF⟩ := ih
    have hdh : Continuous (fun x ↦ w1HalfFillingDh ε u dt (dx x n)
        (w1HalfFillingSeq ε u dt (dx x) n).rhoUp) :=
      (continuous_const.add ((cdiag hρ).const_smul (|u| * dt / 2))).sub
        ((hdx n).matrix_diagonal.const_smul (Real.sqrt |u|))
    simp_rw [w1HalfFillingSeq_succ, w1HalfFillingStep_eq, w1HalfFillingStepRho_eq,
      w1HalfFillingStepF_eq]
    have h1 :=
      (((continuous_const (y := (1 : Matrix Γ Γ ℝ))).sub hF).matrix_mul hdh).matrix_mul hρ
    exact ⟨hρ.add (((((continuous_const.sub hF).matrix_mul hdh).matrix_mul
        (continuous_const.add hF)).sub ((hρ.matrix_mul hdh).matrix_mul hρ)).const_smul
          (1 / 2 : ℝ)),
      hF.add ((h1.sub h1.matrix_transpose).const_smul (1 / 2 : ℝ))⟩
/-- Continuity of `w1Traj` with respect to `φ : Fin k → Γ → ℝ`. -/
theorem continuous_w1Traj {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ)
    {k : ℕ} (n : ℕ) : Continuous (fun φ : Fin k → Γ → ℝ ↦ (w1Traj ε u dt φ n).rhoUp) ∧
      Continuous (fun φ : Fin k → Γ → ℝ ↦ (w1Traj ε u dt φ n).fUp) :=
  continuous_w1HalfFillingSeq ε u dt
    (fun m ↦ (continuous_finExtend (k := k) m).const_smul (Real.sqrt dt)) n
/-- Continuity of `w1ODETraj` with respect to `φ : Fin k → Γ → ℝ`. -/
theorem continuous_w1ODETraj {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ)
    {k : ℕ} (n : ℕ) : Continuous (fun φ : Fin k → Γ → ℝ ↦ (w1ODETraj ε u dt φ n).rhoUp) ∧
      Continuous (fun φ : Fin k → Γ → ℝ ↦ (w1ODETraj ε u dt φ n).fUp) :=
  continuous_w1HalfFillingSeq ε u dt (fun m ↦ (continuous_finExtend (k := k) m).const_smul dt) n
/-- Continuity of `w2HalfFillingZeroRSSeq` along any continuously varying noise sequence. -/
theorem continuous_w2HalfFillingZeroRSSeq {X Γ : Type*} [TopologicalSpace X] [Fintype Γ]
    [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {dy : X → ℕ → Γ → ℝ}
    (hdy : ∀ m, Continuous (fun x ↦ dy x m)) (n : ℕ) :
    Continuous (fun x ↦ (w2HalfFillingZeroRSSeq ε u εu dt (dy x) n).rho) ∧
      Continuous (fun x ↦ (w2HalfFillingZeroRSSeq ε u εu dt (dy x) n).f) := by
  induction n with
  | zero =>
    simp only [w2HalfFillingZeroRSSeq_zero]
    exact ⟨continuous_const, continuous_const⟩
  | succ n ih =>
    obtain ⟨hρ, hF⟩ := ih
    have hd := cdiag (csblk hρ .up .down); have hdg := (hdy n).matrix_diagonal
    have hdh : Continuous (fun x ↦ w2HalfFillingZeroRSDh ε u εu dt (dy x n)
        (w2HalfFillingZeroRSSeq ε u εu dt (dy x) n).rho) :=
      (continuous_const.add ((cspin continuous_const hd (hd.const_smul εu)
        continuous_const).const_smul (|u| * dt / 2))).sub ((cspin continuous_const hdg
          (hdg.const_smul εu) continuous_const).const_smul (Real.sqrt |u|))
    simp_rw [w2HalfFillingZeroRSSeq_succ, w2HalfFillingZeroRSStep_eq, w2HalfFillingStepRho_eq,
      w2HalfFillingZeroRSStepF_eq]
    have hFt := ((continuous_const (y := (swapP : RMat Γ))).matrix_mul hF).matrix_mul
      (continuous_const (y := (swapP : RMat Γ)))
    have h1 := (((continuous_const (y := (1 : RMat Γ))).sub hF).matrix_mul hdh).matrix_mul
      hρ.matrix_transpose
    exact ⟨hρ.add (((((continuous_const.sub hF).matrix_mul hdh).matrix_mul
      (continuous_const.add hFt)).sub
        ((hρ.matrix_mul hdh.matrix_transpose).matrix_mul hρ)).const_smul (1 / 2 : ℝ)),
      hF.add ((h1.sub h1.matrix_transpose).const_smul (1 / 2 : ℝ))⟩

/-- Continuity of `w2Traj` with respect to `ξ : Fin k → Γ → ℝ`. -/
theorem continuous_w2Traj {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ)
    (u εu dt : ℝ) {k : ℕ} (n : ℕ) :
    Continuous (fun ξ : Fin k → Γ → ℝ ↦ (w2Traj ε u εu dt ξ n).rho) ∧
      Continuous (fun ξ : Fin k → Γ → ℝ ↦ (w2Traj ε u εu dt ξ n).f) :=
  continuous_w2HalfFillingZeroRSSeq ε u εu dt
    (fun m ↦ (continuous_finExtend (k := k) m).const_smul (Real.sqrt dt)) n

/-- Continuity of `w2ODETraj` with respect to `ξ : Fin k → Γ → ℝ`. -/
theorem continuous_w2ODETraj {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ)
    (u εu dt : ℝ) {k : ℕ} (n : ℕ) :
    Continuous (fun ξ : Fin k → Γ → ℝ ↦ (w2ODETraj ε u εu dt ξ n).rho) ∧
      Continuous (fun ξ : Fin k → Γ → ℝ ↦ (w2ODETraj ε u εu dt ξ n).f) :=
  continuous_w2HalfFillingZeroRSSeq ε u εu dt
    (fun m ↦ (continuous_finExtend (k := k) m).const_smul dt) n

/-- Continuity of `realEulerSeq` along any continuously varying noise sequences. -/
theorem continuous_realEulerSeq {X Γ : Type*} [TopologicalSpace X] [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) {dx dy : X → ℕ → Γ → ℝ}
    (hdx : ∀ m, Continuous (fun x ↦ dx x m)) (hdy : ∀ m, Continuous (fun x ↦ dy x m)) (n : ℕ) :
    Continuous (fun x ↦ (realEulerSeq ε μ r s u w₁ w₂ εu dt (dx x) (dy x) n).rho) ∧
      Continuous (fun x ↦ (realEulerSeq ε μ r s u w₁ w₂ εu dt (dx x) (dy x) n).fa) ∧
      Continuous (fun x ↦ (realEulerSeq ε μ r s u w₁ w₂ εu dt (dx x) (dy x) n).fb) := by
  induction n with
  | zero =>
    simp only [realEulerSeq_zero]
    exact ⟨continuous_const, continuous_const, continuous_const⟩
  | succ n ih =>
    obtain ⟨hρ, hFa, hFb⟩ := ih
    have hDR : Continuous
        (fun x ↦ realDRho (realEulerSeq ε μ r s u w₁ w₂ εu dt (dx x) (dy x) n).rho) :=
      cspin (cdiag (csblk hρ .down .down)).neg (cdiag (csblk hρ .down .up))
        (cdiag (csblk hρ .up .down)) (cdiag (csblk hρ .up .up)).neg
    have hx := (hdx n).matrix_diagonal; have hy := (hdy n).matrix_diagonal
    have hdh : Continuous (fun x ↦ realDh ε μ r s u w₁ w₂ εu dt (dx x n) (dy x n)
        (realEulerSeq ε μ r s u w₁ w₂ εu dt (dx x) (dy x) n).rho) :=
      (continuous_const.add (hDR.const_smul (u * dt / 2))).sub
        ((cspin (hx.const_smul (Real.sqrt w₁)) (hy.const_smul (Real.sqrt w₂))
          (hy.const_smul (εu * Real.sqrt w₂))
          (hx.const_smul (-(εu * Real.sqrt w₁)))).const_smul (Real.sqrt |u|))
    have hDF {g : X → RMat Γ} (hg : Continuous g) : Continuous (fun x ↦ realDF (g x)) := by
      have hd := cdiag (csblk hg .up .down)
      exact cspin continuous_const hd hd.neg continuous_const
    have cst (c : ℝ) {A B C D E F : X → RMat Γ} (hA : Continuous A) (hB : Continuous B)
        (hC : Continuous C) (hD : Continuous D) (hE : Continuous E) (hF : Continuous F) :
        Continuous (fun x ↦ c • (A x * B x * C x - D x * E x * F x)) :=
      (((hA.matrix_mul hB).matrix_mul hC).sub ((hD.matrix_mul hE).matrix_mul hF)).const_smul c
    have hDFa := hDF hFa; have hDFb := hDF hFb
    have h1mFa := (continuous_const (y := (1 : RMat Γ))).sub hFa
    have h1pFa := (continuous_const (y := (1 : RMat Γ))).add hFa
    have h1mFb := (continuous_const (y := (1 : RMat Γ))).sub hFb
    have h1pFb := (continuous_const (y := (1 : RMat Γ))).add hFb
    simp only [realEulerSeq_succ, realEulerStep_eq, realStepRho_def, realStepFa_def,
      realStepFb_def]
    exact ⟨hρ.add ((cst (1 / 2) h1mFa hdh h1pFb hρ hdh.matrix_transpose hρ).add
        (cst (u * dt / 4) h1mFa hDFb hρ hρ hDFa h1pFb)),
      hFa.add ((cst (1 / 2) h1mFa hdh hρ.matrix_transpose hρ hdh.matrix_transpose h1pFa).add
        (cst (u * dt / 4) h1mFa hDFb h1pFa hρ hDFa hρ.matrix_transpose)),
      hFb.add ((cst (1 / 2) h1mFb hdh.matrix_transpose hρ hρ.matrix_transpose hdh h1pFb).add
        (cst (u * dt / 4) h1mFb hDFa h1pFb hρ.matrix_transpose hDFb hρ))⟩

/-- Continuity of `w1BoltzmannWeight` on `Fin k → Γ → ℝ`. -/
theorem continuous_w1BoltzmannWeight {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} :
    Continuous (w1BoltzmannWeight ε u dt : (Fin k → Γ → ℝ) → ℝ) := by
  rw [show (w1BoltzmannWeight ε u dt : (Fin k → Γ → ℝ) → ℝ) = fun φ ↦ Real.exp (-∑ ℓ : Fin k,
      w1HalfFillingEnergyW ε u (w1Traj ε u dt φ ℓ.1).rhoUp * dt) from
    funext (w1BoltzmannWeight_def ε u dt)]
  exact (continuous_finsetSum _ fun ℓ _ ↦ (continuous_w1EnergyW
    (continuous_w1Traj ε u dt (k := k) ℓ.1).1 ε u).mul continuous_const).neg.rexp

/-- Continuity of `w2BoltzmannWeight` on `Fin k → Γ → ℝ`. -/
theorem continuous_w2BoltzmannWeight {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} :
    Continuous (w2BoltzmannWeight ε u εu dt : (Fin k → Γ → ℝ) → ℝ) := by
  rw [show (w2BoltzmannWeight ε u εu dt : (Fin k → Γ → ℝ) → ℝ) = fun ξ ↦ Real.exp (-∑ ℓ : Fin k,
      let ρ := (w2Traj ε u εu dt ξ ℓ.1).rho
      w2HalfFillingEnergyW ε u (spinBlock ρ .up .up) (spinBlock ρ .up .down) * dt) from
    funext (w2BoltzmannWeight_def ε u εu dt)]
  exact (continuous_finsetSum _ fun ℓ _ ↦ (continuous_w2EnergyW
    (continuous_w2Traj ε u εu dt (k := k) ℓ.1).1 ε u).mul continuous_const).neg.rexp

/-- Continuity of `zeroTempActionW1` on `Fin k → Γ → ℝ`. -/
theorem continuous_zeroTempActionW1 {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} :
    Continuous (zeroTempActionW1 ε u dt : (Fin k → Γ → ℝ) → ℝ) :=
  continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦ ((continuous_const.mul
    (continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp (continuous_apply ℓ)).pow 2)).add
      (continuous_w1EnergyW
        (continuous_w1ODETraj ε u dt (k := k) ℓ.1).1 ε u)).mul continuous_const)

/-- Continuity of `zeroTempActionW2` on `Fin k → Γ → ℝ`. -/
theorem continuous_zeroTempActionW2 {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} :
    Continuous (zeroTempActionW2 ε u εu dt : (Fin k → Γ → ℝ) → ℝ) :=
  continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦ ((continuous_const.mul
    (continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp (continuous_apply ℓ)).pow 2)).add
      (continuous_w2EnergyW
        (continuous_w2ODETraj ε u εu dt (k := k) ℓ.1).1 ε u)).mul continuous_const)

/-- Continuity of `spinCorrWick` in the correlation matrix. -/
theorem continuous_spinCorrWick {Γ : Type*} [DecidableEq Γ] (i j : Γ) :
    Continuous (fun G : CMat Γ ↦ spinCorrWick G i j) := by
  by_cases h : i = j
  · subst h; simp_rw [spinCorrWick_diag]; fun_prop
  · simp_rw [spinCorrWick_ne _ h]; fun_prop

/-- Continuity of `pairCorrWick` in the correlation matrix. -/
theorem continuous_pairCorrWick {Γ : Type*} [DecidableEq Γ] (i j : Γ) :
    Continuous (fun G : CMat Γ ↦ pairCorrWick G i j) := by
  by_cases h : i = j
  · subst h; simp_rw [pairCorrWick_diag]; fun_prop
  · simp_rw [pairCorrWick_ne _ h, pairWickTerm1_def, pairWickTerm2_def, wick4_def]; fun_prop

private lemma continuous_realPack_noise {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (u w₁ w₂ εu dt : ℝ) {k : ℕ} (n : ℕ) {dx dy : (Fin k → Γ → ℝ) → ℕ → Γ → ℝ}
    (hdx : ∀ m, Continuous (fun x ↦ dx x m)) (hdy : ∀ m, Continuous (fun x ↦ dy x m)) :
    Continuous (fun x : Fin k → Γ → ℝ ↦
      let E := realEulerSeq ε 0 0 0 u w₁ w₂ εu dt (dx x) (dy x) n; realPack E.rho E.fa E.fb) := by
  obtain ⟨hρ, hFa, hFb⟩ := continuous_realEulerSeq ε 0 0 0 u w₁ w₂ εu dt hdx hdy n
  simp_rw [realPack_def, Complex.coe_algebraMap]
  exact cflv ((hFa.matrix_map Complex.continuous_ofReal).const_smul Complex.I)
    (hρ.matrix_map Complex.continuous_ofReal)
    (hρ.matrix_transpose.matrix_map Complex.continuous_ofReal).neg
    ((hFb.matrix_map Complex.continuous_ofReal).const_smul Complex.I)

/-- Continuity of the $w_1 = 1$ `spinCorrWick` observable with respect to `φ : Fin k → Γ → ℝ`. -/
theorem continuous_spinCorrWick_w1 {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (n : ℕ) (i j : Γ) :
    Continuous (fun φ : Fin k → Γ → ℝ ↦
      let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (fun m ↦ Real.sqrt dt • finExtend φ m)
        (fun _ _ ↦ 0) n
      spinCorrWick (realPack E.rho E.fa E.fb) i j) :=
  (continuous_spinCorrWick i j).comp (continuous_realPack_noise ε u 1 0 εu dt n
    (fun m ↦ (continuous_finExtend (k := k) m).const_smul (Real.sqrt dt))
    fun _ ↦ continuous_const)

/-- Continuity of the $w_2 = 1$ `spinCorrWick` observable with respect to `ξ : Fin k → Γ → ℝ`. -/
theorem continuous_spinCorrWick_w2 {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (n : ℕ) (i j : Γ) :
    Continuous (fun ξ : Fin k → Γ → ℝ ↦
      let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0)
        (fun m ↦ Real.sqrt dt • finExtend ξ m) n
      spinCorrWick (realPack E.rho E.fa E.fb) i j) :=
  (continuous_spinCorrWick i j).comp (continuous_realPack_noise ε u 0 1 εu dt n
    (fun _ ↦ continuous_const) fun m ↦ (continuous_finExtend (k := k) m).const_smul (Real.sqrt dt))

/-- Continuity of the $w_1 = 1$ `pairCorrWick` observable with respect to `φ : Fin k → Γ → ℝ`. -/
theorem continuous_pairCorrWick_w1 {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (n : ℕ) (i j : Γ) :
    Continuous (fun φ : Fin k → Γ → ℝ ↦
      let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (fun m ↦ Real.sqrt dt • finExtend φ m)
        (fun _ _ ↦ 0) n
      pairCorrWick (realPack E.rho E.fa E.fb) i j) :=
  (continuous_pairCorrWick i j).comp (continuous_realPack_noise ε u 1 0 εu dt n
    (fun m ↦ (continuous_finExtend (k := k) m).const_smul (Real.sqrt dt))
    fun _ ↦ continuous_const)

/-- Continuity of the $w_2 = 1$ `pairCorrWick` observable with respect to `ξ : Fin k → Γ → ℝ`. -/
theorem continuous_pairCorrWick_w2 {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (n : ℕ) (i j : Γ) :
    Continuous (fun ξ : Fin k → Γ → ℝ ↦
      let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0)
        (fun m ↦ Real.sqrt dt • finExtend ξ m) n
      pairCorrWick (realPack E.rho E.fa E.fb) i j) :=
  (continuous_pairCorrWick i j).comp (continuous_realPack_noise ε u 0 1 εu dt n
    (fun _ ↦ continuous_const) fun m ↦ (continuous_finExtend (k := k) m).const_smul (Real.sqrt dt))

end Continuity

section BoxIntegrabilityAndPositivity

private lemma integrable_box_cont {Γ E : Type*} [Fintype Γ] [NormedAddCommGroup E] {k : ℕ}
    {R : ℝ} {f : (Fin k → Γ → ℝ) → E} (hf : Continuous f) :
    Integrable ((noiseBox Γ k R).indicator f) (reducedGaussianMeasure Γ k) := by
  obtain ⟨C, hC⟩ := (isCompact_noiseBox (Γ := Γ) k R).bddAbove_image hf.norm.continuousOn
  refine Integrable.of_bound (hf.aestronglyMeasurable.indicator (measurableSet_noiseBox k R))
    (max C 0) (ae_of_all _ fun φ ↦ ?_)
  by_cases h : φ ∈ noiseBox Γ k R
  · rw [Set.indicator_of_mem h]; exact le_trans (hC ⟨φ, h, rfl⟩) (le_max_left C 0)
  · rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right C 0

/-- Strict positivity of the standard Gaussian measure on $[-R, R]$ for $R > 0$. -/
theorem gaussianReal_Icc_pos {R : ℝ} (hR : 0 < R) :
    0 < gaussianReal 0 1 (Set.Icc (-R) R) :=
  pos_iff_ne_zero.mpr fun h0 ↦
    (lt_of_lt_of_le (isOpen_Ioo.measure_pos volume ⟨0, by simp [hR]⟩)
      (measure_mono Set.Ioo_subset_Icc_self)).ne'
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)

/-- Strict positivity of `noiseBox Γ k R` under `reducedGaussianMeasure Γ k` for every $R > 0$. -/
theorem measure_noiseBox_reducedGaussian_pos {Γ : Type*} [Fintype Γ] (k : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < reducedGaussianMeasure Γ k (noiseBox Γ k R) := by
  rw [reducedGaussianMeasure_def, noiseBox_eq, Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by
    rw [siteGaussianMeasure_eq, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (gaussianReal_Icc_pos hR).ne')

/-- Pointwise strict positivity of `w1BoltzmannWeight`. -/
theorem w1BoltzmannWeight_pos {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) :
    0 < w1BoltzmannWeight ε u dt φ := w1BoltzmannWeight_def ε u dt φ ▸ Real.exp_pos _

/-- Pointwise strict positivity of `w2BoltzmannWeight`. -/
theorem w2BoltzmannWeight_pos {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) :
    0 < w2BoltzmannWeight ε u εu dt ξ := w2BoltzmannWeight_def ε u εu dt ξ ▸ Real.exp_pos _

private lemma integral_box_pos {Γ : Type*} [Fintype Γ] {k : ℕ} {R : ℝ} (hR : 0 < R)
    {w : (Fin k → Γ → ℝ) → ℝ} (hw : ∀ φ, 0 < w φ) (hc : Continuous w) :
    0 < ∫ φ, (noiseBox Γ k R).indicator w φ ∂(reducedGaussianMeasure Γ k) := by
  have hsupp : Function.support ((noiseBox Γ k R).indicator w) = noiseBox Γ k R := by
    ext φ; by_cases h : φ ∈ noiseBox Γ k R <;> simp [h, (hw φ).ne']
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun φ ↦ Set.indicator_nonneg
    (fun φ _ ↦ (hw φ).le) φ) (integrable_box_cont hc), hsupp]
  exact measure_noiseBox_reducedGaussian_pos k hR

private lemma integrable_mul_box {Γ : Type*} [Fintype Γ] {k : ℕ} {R : ℝ}
    {f w : (Fin k → Γ → ℝ) → ℝ} (hf : Continuous f) (hw : Continuous w) :
    Integrable (fun φ ↦ f φ * (noiseBox Γ k R).indicator w φ) (reducedGaussianMeasure Γ k) := by
  rw [show (fun φ ↦ f φ * (noiseBox Γ k R).indicator w φ) = (noiseBox Γ k R).indicator
      (fun φ ↦ f φ * w φ) from funext fun φ ↦ by by_cases h : φ ∈ noiseBox Γ k R <;> simp [h]]
  exact integrable_box_cont (hf.mul hw)

/-- Unconditional integrability of `w1BoltzmannBoxWeight` on `reducedGaussianMeasure Γ k`. -/
theorem integrable_w1BoltzmannBoxWeight {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt R : ℝ) {k : ℕ} : Integrable
      (w1BoltzmannBoxWeight ε u dt R : (Fin k → Γ → ℝ) → ℝ) (reducedGaussianMeasure Γ k) :=
  w1BoltzmannBoxWeight_def ε u dt R k ▸ integrable_box_cont (continuous_w1BoltzmannWeight ε u dt)

/-- Unconditional integrability of `w2BoltzmannBoxWeight` on `reducedGaussianMeasure Γ k`. -/
theorem integrable_w2BoltzmannBoxWeight {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt R : ℝ) {k : ℕ} : Integrable
      (w2BoltzmannBoxWeight ε u εu dt R : (Fin k → Γ → ℝ) → ℝ) (reducedGaussianMeasure Γ k) :=
  w2BoltzmannBoxWeight_def ε u εu dt R k ▸ integrable_box_cont
    (continuous_w2BoltzmannWeight ε u εu dt)

/-- Strict positivity of the partition integral of `w1BoltzmannBoxWeight` for all $R > 0$. -/
theorem integral_w1BoltzmannBoxWeight_pos {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < ∫ φ : Fin k → Γ → ℝ, w1BoltzmannBoxWeight ε u dt R φ ∂(reducedGaussianMeasure Γ k) :=
  w1BoltzmannBoxWeight_def ε u dt R k ▸
    integral_box_pos hR (w1BoltzmannWeight_pos ε u dt) (continuous_w1BoltzmannWeight ε u dt)

/-- Strict positivity of the partition integral of `w2BoltzmannBoxWeight` for all $R > 0$. -/
theorem integral_w2BoltzmannBoxWeight_pos {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < ∫ ξ : Fin k → Γ → ℝ, w2BoltzmannBoxWeight ε u εu dt R ξ ∂(reducedGaussianMeasure Γ k) :=
  w2BoltzmannBoxWeight_def ε u εu dt R k ▸
    integral_box_pos hR (w2BoltzmannWeight_pos ε u εu dt) (continuous_w2BoltzmannWeight ε u εu dt)

/-- Product integrability of any continuous observable against `w1BoltzmannBoxWeight`. -/
theorem integrable_mul_w1BoltzmannBoxWeight {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt R : ℝ) {k : ℕ} {f : (Fin k → Γ → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun φ : Fin k → Γ → ℝ ↦ f φ * w1BoltzmannBoxWeight ε u dt R φ)
      (reducedGaussianMeasure Γ k) :=
  w1BoltzmannBoxWeight_def ε u dt R k ▸ integrable_mul_box hf (continuous_w1BoltzmannWeight ε u dt)

/-- Product integrability of any continuous observable against `w2BoltzmannBoxWeight`. -/
theorem integrable_mul_w2BoltzmannBoxWeight {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt R : ℝ) {k : ℕ} {f : (Fin k → Γ → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun ξ : Fin k → Γ → ℝ ↦ f ξ * w2BoltzmannBoxWeight ε u εu dt R ξ)
      (reducedGaussianMeasure Γ k) :=
  w2BoltzmannBoxWeight_def ε u εu dt R k ▸
    integrable_mul_box hf (continuous_w2BoltzmannWeight ε u εu dt)

end BoxIntegrabilityAndPositivity

section BoxExpectationTheorems

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Box-cutoff weighted Monte Carlo spin-spin identity in the $w_1 = 1$ representation. -/
theorem theorem_4_3_a_expect_box (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    let μ := reducedGaussianMeasure Γ k
    let w := w1BoltzmannBoxWeight ε u dt R (k := k)
    let dx := fun (φ : Fin k → Γ → ℝ) m ↦ Real.sqrt dt • finExtend φ m
    (∀ {i j : Γ}, i ≠ j → complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx φ) (fun _ _ ↦ 0) k
        spinCorrWick (realPack E.rho E.fa E.fb) i j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ w (fun φ ↦
        let H := w1HalfFillingSeq ε u dt (dx φ) k
        H.fUp i j ^ 2 - H.rhoUp i j ^ 2 +
          (1 / 2 : ℝ) * (1 + εu) ^ 2 * H.rhoUp i i * H.rhoUp j j) : ℝ) : ℂ)) ∧
    (∀ j : Γ, complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx φ) (fun _ _ ↦ 0) k
        spinCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ w (fun φ ↦
        1 + εu * (w1HalfFillingSeq ε u dt (dx φ) k).rhoUp j j ^ 2) : ℝ) : ℂ)) := by
  have ⟨hρ, hF⟩ := continuous_w1Traj ε u dt (k := k) k
  have hr i j := hρ.matrix_elem i j; have hf i j := hF.matrix_elem i j
  have h := theorem_4_3_a_expect _ P hε_symm hε_off hεu hu dt _ k _
    (integral_w1BoltzmannBoxWeight_pos ε u dt hR).ne'
    (fun {i j} _ ↦ integrable_mul_w1BoltzmannBoxWeight ε u dt R ((((hf i j).pow 2).sub
      ((hr i j).pow 2)).add ((continuous_const.mul (hr i i)).mul (hr j j))))
    (fun j ↦ integrable_mul_w1BoltzmannBoxWeight ε u dt R
      (continuous_const.add (((hr j j).pow 2).const_mul εu)))
  exact ⟨fun hij ↦ (h.2.2.1 hij).2, fun j ↦ (h.2.2.2 j).2⟩

/-- Box-cutoff weighted Monte Carlo spin-spin identity in the $w_2 = 1$ representation. -/
theorem theorem_4_3_b_expect_box (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    let μ := reducedGaussianMeasure Γ k
    let w := w2BoltzmannBoxWeight ε u εu dt R (k := k)
    let dy := fun (ξ : Fin k → Γ → ℝ) m ↦ Real.sqrt dt • finExtend ξ m
    (∀ {i j : Γ}, i ≠ j → complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ξ) k
        spinCorrWick (realPack E.rho E.fa E.fb) i j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ξ) k
        spinBlock W.f .up .up i j ^ 2 - spinBlock W.rho .up .up i j ^ 2 -
          εu * spinBlock W.f .up .down i j ^ 2 +
          εu * spinBlock W.rho .up .down i j ^ 2) : ℝ) : ℂ)) ∧
    (∀ j : Γ, complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ξ) k
        spinCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ξ) k
        1 + εu * spinBlock W.rho .up .down j j ^ 2) : ℝ) : ℂ)) := by
  have ⟨hρ, hF⟩ := continuous_w2Traj ε u εu dt (k := k) k
  have hr σ τ i j := hρ.matrix_elem (σ, i) (τ, j); have hf σ τ i j := hF.matrix_elem (σ, i) (τ, j)
  have h := theorem_4_3_b_expect _ P hε_symm hε_off hεu hu dt _ k _
    (integral_w2BoltzmannBoxWeight_pos ε u εu dt hR).ne'
    (fun {i j} _ ↦ integrable_mul_w2BoltzmannBoxWeight ε u εu dt R
      (((((hf .up .up i j).pow 2).sub ((hr .up .up i j).pow 2)).sub
        (((hf .up .down i j).pow 2).const_mul εu)).add (((hr .up .down i j).pow 2).const_mul εu)))
    (fun j ↦ integrable_mul_w2BoltzmannBoxWeight ε u εu dt R
      (continuous_const.add (((hr .up .down j j).pow 2).const_mul εu)))
  exact ⟨fun hij ↦ (h.2.2.1 hij).2, fun j ↦ (h.2.2.2 j).2⟩

/-- Box-cutoff antiferromagnetic spin-spin sign inequalities for $u > 0$ ($w_2 = 1$). -/
theorem theorem_4_3_b_antiferro_expect_box (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u : ℝ} (hu : 0 < u) (dt : ℝ)
    (k : ℕ) {R : ℝ} (hR : 0 < R) {i j : Γ} (hij : i ≠ j) :
    let μ := reducedGaussianMeasure Γ k
    let w := w2BoltzmannBoxWeight ε u 1 dt R (k := k)
    let dy := fun (ξ : Fin k → Γ → ℝ) m ↦ Real.sqrt dt • finExtend ξ m
    ((P.isA i ↔ P.isA j) →
      let val : ℝ := (1 / 2 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u 1 dt (dy ξ) k
        spinBlock W.f .up .up i j ^ 2 + spinBlock W.rho .up .down i j ^ 2)
      complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 1 dt (fun _ _ ↦ 0) (dy ξ) k
        spinCorrWick (realPack E.rho E.fa E.fb) i j) = (val : ℂ) ∧ 0 ≤ val) ∧
    (¬ (P.isA i ↔ P.isA j) →
      let val : ℝ := -(1 / 2 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u 1 dt (dy ξ) k
        spinBlock W.rho .up .up i j ^ 2 + spinBlock W.f .up .down i j ^ 2)
      complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 1 dt (fun _ _ ↦ 0) (dy ξ) k
        spinCorrWick (realPack E.rho E.fa E.fb) i j) = (val : ℂ) ∧ val ≤ 0) := by
  have ⟨hρ, hF⟩ := continuous_w2Traj ε u 1 dt (k := k) k
  have h := theorem_4_3_b_antiferro_expect _ P hε_symm hε_off hu dt _ k _
    (fun ξ ↦ Set.indicator_nonneg (fun ξ _ ↦ (w2BoltzmannWeight_pos ε u 1 dt ξ).le) _)
    (integral_w2BoltzmannBoxWeight_pos ε u 1 dt hR) hij
    (fun _ ↦ integrable_mul_w2BoltzmannBoxWeight ε u 1 dt R (((hF.matrix_elem (.up, i)
      (.up, j)).pow 2).add ((hρ.matrix_elem (.up, i) (.down, j)).pow 2)))
    (fun _ ↦ integrable_mul_w2BoltzmannBoxWeight ε u 1 dt R (((hρ.matrix_elem (.up, i)
      (.up, j)).pow 2).add ((hF.matrix_elem (.up, i) (.down, j)).pow 2)))
  exact ⟨fun hon ↦ (h.2.2.1 hon).2, fun hoff ↦ (h.2.2.2 hoff).2⟩

/-- Box-cutoff weighted Monte Carlo pair-pair identity in the $w_1 = 1$ representation. -/
theorem theorem_4_4_a_expect_box (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    let μ := reducedGaussianMeasure Γ k
    let w := w1BoltzmannBoxWeight ε u dt R (k := k)
    let dx := fun (φ : Fin k → Γ → ℝ) m ↦ Real.sqrt dt • finExtend φ m
    (∀ {i j : Γ}, i ≠ j → complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx φ) (fun _ _ ↦ 0) k
        pairCorrWick (realPack E.rho E.fa E.fb) i j) =
      ((((1 / 4 : ℝ) * (P.chiOn i j - εu * P.chiOff i j)) * weightedMCExpect μ w (fun φ ↦
        let H := w1HalfFillingSeq ε u dt (dx φ) k
        (H.fUp i j + H.rhoUp i j) * (H.fUp i j - εu * H.rhoUp i j)) : ℝ) : ℂ)) ∧
    (∀ j : Γ, complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx φ) (fun _ _ ↦ 0) k
        pairCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 4 : ℝ) * weightedMCExpect μ w (fun φ ↦
        let H := w1HalfFillingSeq ε u dt (dx φ) k
        (1 + H.rhoUp j j) * (1 - εu * H.rhoUp j j)) : ℝ) : ℂ)) := by
  have ⟨hρ, hF⟩ := continuous_w1Traj ε u dt (k := k) k
  have h := theorem_4_4_a_expect _ P hε_symm hε_off hεu hu dt _ k _
    (integral_w1BoltzmannBoxWeight_pos ε u dt hR).ne'
    (fun {i j} _ ↦ integrable_mul_w1BoltzmannBoxWeight ε u dt R (((hF.matrix_elem i j).add
      (hρ.matrix_elem i j)).mul ((hF.matrix_elem i j).sub ((hρ.matrix_elem i j).const_mul εu))))
    (fun j ↦ integrable_mul_w1BoltzmannBoxWeight ε u dt R ((continuous_const.add
      (hρ.matrix_elem j j)).mul (continuous_const.sub ((hρ.matrix_elem j j).const_mul εu))))
  exact ⟨fun hij ↦ (h.2.2.1 hij).2, fun j ↦ (h.2.2.2 j).2⟩

/-- Box-cutoff weighted Monte Carlo pair-pair nonnegativity for $u < 0$ ($w_1 = 1$). -/
theorem theorem_4_4_a_attractive_expect_box (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u : ℝ} (hu : u < 0) (dt : ℝ)
    (k : ℕ) {R : ℝ} (hR : 0 < R) :
    let μ := reducedGaussianMeasure Γ k
    let w := w1BoltzmannBoxWeight ε u dt R (k := k)
    let dx := fun (φ : Fin k → Γ → ℝ) m ↦ Real.sqrt dt • finExtend φ m
    (∀ {i j : Γ}, i ≠ j →
      let val : ℝ := (1 / 4 : ℝ) * weightedMCExpect μ w (fun φ ↦
        let H := w1HalfFillingSeq ε u dt (dx φ) k
        (H.fUp i j + H.rhoUp i j) ^ 2)
      complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 (-1) dt (dx φ) (fun _ _ ↦ 0) k
        pairCorrWick (realPack E.rho E.fa E.fb) i j) = (val : ℂ) ∧ 0 ≤ val) ∧
    (∀ j : Γ,
      let val : ℝ := (1 / 4 : ℝ) * weightedMCExpect μ w (fun φ ↦
        (1 + (w1HalfFillingSeq ε u dt (dx φ) k).rhoUp j j) ^ 2)
      complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 (-1) dt (dx φ) (fun _ _ ↦ 0) k
        pairCorrWick (realPack E.rho E.fa E.fb) j j) = (val : ℂ) ∧ 0 ≤ val) := by
  have ⟨hρ, hF⟩ := continuous_w1Traj ε u dt (k := k) k
  have h := theorem_4_4_a_attractive_expect _ P hε_symm hε_off hu dt _ k _
    (fun φ ↦ Set.indicator_nonneg (fun φ _ ↦ (w1BoltzmannWeight_pos ε u dt φ).le) _)
    (integral_w1BoltzmannBoxWeight_pos ε u dt hR)
    (fun {i j} _ ↦ integrable_mul_w1BoltzmannBoxWeight ε u dt R
      (((hF.matrix_elem i j).add (hρ.matrix_elem i j)).pow 2))
    (fun j ↦ integrable_mul_w1BoltzmannBoxWeight ε u dt R
      ((continuous_const.add (hρ.matrix_elem j j)).pow 2))
  exact ⟨fun hij ↦ (h.2.2.1 hij).2, fun j ↦ (h.2.2.2 j).2⟩

/-- Box-cutoff weighted Monte Carlo pair-pair identity in the $w_2 = 1$ representation. -/
theorem theorem_4_4_b_expect_box (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    let μ := reducedGaussianMeasure Γ k
    let w := w2BoltzmannBoxWeight ε u εu dt R (k := k)
    let dy := fun (ξ : Fin k → Γ → ℝ) m ↦ Real.sqrt dt • finExtend ξ m
    (∀ {i j : Γ}, i ≠ j → complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ξ) k
        pairCorrWick (realPack E.rho E.fa E.fb) i j) =
      (((1 / 4 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ξ) k
        spinBlock W.f .up .up i j ^ 2 + spinBlock W.rho .up .up i j ^ 2 -
          ((1 + εu) / 2) * (spinBlock W.f .up .down i j ^ 2 + spinBlock W.rho .up .down i j ^ 2) +
          ((1 - εu) / 2) * spinBlock W.rho .up .down i i *
            spinBlock W.rho .up .down j j) : ℝ) : ℂ)) ∧
    (∀ j : Γ, complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ξ) k
        pairCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 4 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ξ) k
        1 - εu * spinBlock W.rho .up .down j j ^ 2) : ℝ) : ℂ)) := by
  have ⟨hρ, hF⟩ := continuous_w2Traj ε u εu dt (k := k) k
  have hr σ τ i j := hρ.matrix_elem (σ, i) (τ, j); have hf σ τ i j := hF.matrix_elem (σ, i) (τ, j)
  have h := theorem_4_4_b_expect _ P hε_symm hε_off hεu hu dt _ k _
    (integral_w2BoltzmannBoxWeight_pos ε u εu dt hR).ne'
    (fun {i j} _ ↦ integrable_mul_w2BoltzmannBoxWeight ε u εu dt R
      (((((hf .up .up i j).pow 2).add ((hr .up .up i j).pow 2)).sub
        ((((hf .up .down i j).pow 2).add ((hr .up .down i j).pow 2)).const_mul _)).add
        ((continuous_const.mul (hr .up .down i i)).mul (hr .up .down j j))))
    (fun j ↦ integrable_mul_w2BoltzmannBoxWeight ε u εu dt R
      (continuous_const.sub (((hr .up .down j j).pow 2).const_mul εu)))
  exact ⟨fun hij ↦ (h.2.2.1 hij).2, fun j ↦ (h.2.2.2 j).2⟩

end BoxExpectationTheorems

section BoxRescaling

/-- Unnormalized standard product Gaussian weight $\exp(-\frac{1}{2}\sum_{\ell,j}\phi_{\ell j}^2)$
on `Fin k → Γ → ℝ`. -/
@[expose] def gaussProdWeight (Γ : Type*) [Fintype Γ] (k : ℕ) (φ : Fin k → Γ → ℝ) : ℝ :=
  ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-((φ ℓ j) ^ 2 / 2))

/-- Definitional unfolding lemma for `gaussProdWeight`. -/
theorem gaussProdWeight_def (Γ : Type*) [Fintype Γ] (k : ℕ) (φ : Fin k → Γ → ℝ) :
    gaussProdWeight Γ k φ = ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-((φ ℓ j) ^ 2 / 2)) := rfl

/-- Standard Gaussian normalization factor $(2\pi)^{-k|\Gamma|/2}$. -/
@[expose] def gaussNormConst (Γ : Type*) [Fintype Γ] (k : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ (k * Fintype.card Γ)

/-- Definitional unfolding lemma for `gaussNormConst`. -/
theorem gaussNormConst_def (Γ : Type*) [Fintype Γ] (k : ℕ) :
    gaussNormConst Γ k = (Real.sqrt (2 * Real.pi))⁻¹ ^ (k * Fintype.card Γ) := rfl

/-- Strict positivity of `gaussNormConst Γ k`. -/
theorem gaussNormConst_pos (Γ : Type*) [Fintype Γ] (k : ℕ) : 0 < gaussNormConst Γ k :=
  pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) _

private lemma gaussProdWeight_nonneg {Γ : Type*} [Fintype Γ] {k : ℕ} (φ : Fin k → Γ → ℝ) :
    0 ≤ gaussProdWeight Γ k φ :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Representation of `reducedGaussianMeasure Γ k` as a Lebesgue density against `volume`. -/
theorem reducedGaussianMeasure_eq_withDensity (Γ : Type*) [Fintype Γ] (k : ℕ) :
    reducedGaussianMeasure Γ k = (volume : Measure (Fin k → Γ → ℝ)).withDensity
      (fun φ ↦ ENNReal.ofReal (gaussNormConst Γ k * gaussProdWeight Γ k φ)) := by
  have hsf1 : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]; infer_instance
  have hsite : siteGaussianMeasure Γ =
      (volume : Measure (Γ → ℝ)).withDensity (fun x ↦ ∏ j : Γ, gaussianPDF 0 1 (x j)) := by
    rw [siteGaussianMeasure_eq, funext fun (_ : Γ) ↦ gaussianReal_of_var_ne_zero 0 one_ne_zero,
      @TauCeti.pi_withDensity Γ _ (fun _ ↦ ℝ) _ (fun _ ↦ volume) _ (fun _ ↦ gaussianPDF 0 1)
        (fun _ ↦ measurable_gaussianPDF 0 1) (fun _ ↦ hsf1), MeasureTheory.volume_pi]
  have hm : Measurable (fun x : Γ → ℝ ↦ ∏ j : Γ, gaussianPDF 0 1 (x j)) :=
    Finset.measurable_prod _ fun j _ ↦ (measurable_gaussianPDF 0 1).comp (measurable_pi_apply j)
  have hsf2 : SigmaFinite ((volume : Measure (Γ → ℝ)).withDensity
      (fun x ↦ ∏ j : Γ, gaussianPDF 0 1 (x j))) := by rw [← hsite]; infer_instance
  rw [reducedGaussianMeasure_def, funext fun (_ : Fin k) ↦ hsite,
    @TauCeti.pi_withDensity (Fin k) _ (fun _ ↦ Γ → ℝ) _ (fun _ ↦ volume) _
      (fun _ x ↦ ∏ j : Γ, gaussianPDF 0 1 (x j)) (fun _ ↦ hm) (fun _ ↦ hsf2)]
  congr 1; funext φ
  have hprod : ∏ ℓ : Fin k, ∏ j : Γ, gaussianPDFReal 0 1 (φ ℓ j) =
      gaussNormConst Γ k * gaussProdWeight Γ k φ := by
    have hpdf (x : ℝ) : gaussianPDFReal 0 1 x =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
      rw [gaussianPDFReal_def]; simp [neg_div]
    simp_rw [hpdf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm (Fintype.card Γ) k]; rfl
  rw [← hprod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    gaussianPDFReal_nonneg _ _ _]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [gaussianPDF_def]

private lemma reducedGaussian_density_meas (Γ : Type*) [Fintype Γ] (k : ℕ) : Measurable
    (fun φ : Fin k → Γ → ℝ ↦ ENNReal.ofReal (gaussNormConst Γ k * gaussProdWeight Γ k φ)) :=
  Measurable.ennreal_ofReal (Continuous.measurable (by dsimp only [gaussProdWeight]; fun_prop))

/-- Equivalence between `Integrable f (reducedGaussianMeasure Γ k)` and Lebesgue integrability
against `gaussProdWeight Γ k`. -/
theorem integrable_reducedGaussian_iff_gauss {Γ : Type*} [Fintype Γ] {k : ℕ}
    {f : (Fin k → Γ → ℝ) → ℝ} : Integrable f (reducedGaussianMeasure Γ k) ↔
      Integrable (fun φ ↦ f φ * gaussProdWeight Γ k φ) volume := by
  rw [reducedGaussianMeasure_eq_withDensity, integrable_withDensity_iff
      (reducedGaussian_density_meas Γ k) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun φ : Fin k → Γ → ℝ ↦ f φ * (ENNReal.ofReal (gaussNormConst Γ k *
        gaussProdWeight Γ k φ)).toReal) = fun φ ↦ gaussNormConst Γ k *
        (f φ * gaussProdWeight Γ k φ) from funext fun φ ↦ by
      rw [ENNReal.toReal_ofReal (mul_nonneg (gaussNormConst_pos Γ k).le (gaussProdWeight_nonneg φ))]
      ring, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (gaussNormConst_pos Γ k).ne')]

/-- Expression for `∫ φ, f φ ∂(reducedGaussianMeasure Γ k)` as `gaussNormConst Γ k` times the
Lebesgue integral against `gaussProdWeight Γ k`. -/
theorem integral_reducedGaussian_eq_gauss {Γ : Type*} [Fintype Γ] {k : ℕ}
    (f : (Fin k → Γ → ℝ) → ℝ) : ∫ φ, f φ ∂(reducedGaussianMeasure Γ k) =
      gaussNormConst Γ k * ∫ φ, f φ * gaussProdWeight Γ k φ := by
  rw [reducedGaussianMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
      (reducedGaussian_density_meas Γ k) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun φ : Fin k → Γ → ℝ ↦ (ENNReal.ofReal (gaussNormConst Γ k *
        gaussProdWeight Γ k φ)).toReal • f φ) = fun φ ↦ gaussNormConst Γ k *
        (f φ * gaussProdWeight Γ k φ) from funext fun φ ↦ by
      rw [ENNReal.toReal_ofReal (mul_nonneg (gaussNormConst_pos Γ k).le (gaussProdWeight_nonneg φ)),
        smul_eq_mul]; ring, MeasureTheory.integral_const_mul]

/-- Cancellation of `gaussNormConst` in `weightedMCExpect` over `reducedGaussianMeasure Γ k`. -/
theorem weightedMCExpect_reducedGaussian_eq_gauss {Γ : Type*} [Fintype Γ] {k : ℕ}
    (w f : (Fin k → Γ → ℝ) → ℝ) : weightedMCExpect (reducedGaussianMeasure Γ k) w f =
      (∫ φ, f φ * w φ * gaussProdWeight Γ k φ) / (∫ φ, w φ * gaussProdWeight Γ k φ) := by
  rw [weightedMCExpect_def, integral_reducedGaussian_eq_gauss, integral_reducedGaussian_eq_gauss,
    mul_div_mul_left _ _ (gaussNormConst_pos Γ k).ne']

private lemma finExtend_smul' {Γ : Type*} {k : ℕ} (c : ℝ) (φ : Fin k → Γ → ℝ) (n : ℕ) :
    finExtend (c • φ) n = c • finExtend φ n := by
  ext j; by_cases h : n < k <;> simp [finExtend_eq, h]

private lemma gauss_mul_boltzmann_rescaled' {Γ : Type*} [Fintype Γ] {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : 0 < k) (φ : Fin k → Γ → ℝ) (W : Fin k → ℝ) :
    Real.exp (-∑ ℓ : Fin k, W ℓ * dt) * gaussProdWeight Γ k (Real.sqrt dt • φ) =
      Real.exp (-(((k : ℝ) * dt) * ((1 / ((k : ℝ) * dt)) * ∑ ℓ : Fin k,
        ((1 / 2 : ℝ) * ∑ j : Γ, (φ ℓ j) ^ 2 + W ℓ) * dt))) := by
  have hβ : (k : ℝ) * dt ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hdt.ne'
  rw [← mul_assoc, mul_one_div_cancel hβ, one_mul]; simp_rw [gaussProdWeight, ← Real.exp_sum]
  rw [← Real.exp_add]; congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hdt.le, Finset.sum_neg_distrib,
    ← neg_add, ← Finset.sum_add_distrib, add_mul]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [add_comm, Finset.mul_sum, Finset.sum_mul]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma boltzmann_box_rescaling_core {Γ : Type*} [Fintype Γ] {dt R : ℝ} (hdt : 0 < dt)
    {k : ℕ} (Eraw Eode wRaw act : (Fin k → Γ → ℝ) → ℝ)
    (hE : ∀ φ : Fin k → Γ → ℝ, Eraw (Real.sqrt dt • φ) = Eode φ)
    (hnum : Integrable (fun φ ↦ Eraw φ * (noiseBox Γ k (Real.sqrt dt * R)).indicator wRaw φ)
      (reducedGaussianMeasure Γ k))
    (hden : Integrable ((noiseBox Γ k (Real.sqrt dt * R)).indicator wRaw)
      (reducedGaussianMeasure Γ k))
    (hpos : 0 < ∫ φ, (noiseBox Γ k (Real.sqrt dt * R)).indicator wRaw φ
      ∂(reducedGaussianMeasure Γ k))
    (hg : ∀ φ : Fin k → Γ → ℝ,
      wRaw (Real.sqrt dt • φ) * gaussProdWeight Γ k (Real.sqrt dt • φ) = act φ) :
    Integrable (fun φ ↦ Eode φ * (noiseBox Γ k R).indicator act φ) volume ∧
      Integrable (fun φ ↦ (noiseBox Γ k R).indicator act φ) volume ∧
      (0 < ∫ φ, (noiseBox Γ k R).indicator act φ) ∧
      (weightedMCExpect (reducedGaussianMeasure Γ k)
          ((noiseBox Γ k (Real.sqrt dt * R)).indicator wRaw) Eraw =
        (∫ φ, Eode φ * (noiseBox Γ k R).indicator act φ) /
          (∫ φ, (noiseBox Γ k R).indicator act φ)) := by
  have hc : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
  have hInd : (fun φ ↦ (noiseBox Γ k (Real.sqrt dt * R)).indicator wRaw (Real.sqrt dt • φ) *
      gaussProdWeight Γ k (Real.sqrt dt • φ)) = (noiseBox Γ k R).indicator act := funext fun φ ↦ by
    by_cases hφ : φ ∈ noiseBox Γ k R
    · rw [Set.indicator_of_mem ((smul_mem_noiseBox_iff hc).mpr hφ), Set.indicator_of_mem hφ, hg φ]
    · rw [Set.indicator_of_notMem (mt (smul_mem_noiseBox_iff hc).mp hφ),
        Set.indicator_of_notMem hφ, zero_mul]
  have hpos_vol : 0 < ∫ φ, (noiseBox Γ k (Real.sqrt dt * R)).indicator wRaw φ *
      gaussProdWeight Γ k φ := (mul_pos_iff_of_pos_left (gaussNormConst_pos Γ k)).mp
    (integral_reducedGaussian_eq_gauss (Γ := Γ) _ ▸ hpos)
  obtain ⟨hfc, hgc, _, hrat⟩ := integral_ratio_comp_smul (μ := (volume : Measure (Fin k → Γ → ℝ)))
    hc.ne' _ _ (integrable_reducedGaussian_iff_gauss.mp hnum)
    (integrable_reducedGaussian_iff_gauss.mp hden) hpos_vol.ne'
  have heq_f : (fun φ ↦ Eraw (Real.sqrt dt • φ) * (noiseBox Γ k (Real.sqrt dt * R)).indicator wRaw
        (Real.sqrt dt • φ) * gaussProdWeight Γ k (Real.sqrt dt • φ)) =
      fun φ ↦ Eode φ * (noiseBox Γ k R).indicator act φ :=
    funext fun φ ↦ by rw [mul_assoc, congr_fun hInd φ, hE]
  have hpos_box : 0 < ∫ φ, (noiseBox Γ k R).indicator act φ := by
    rw [← hInd, Measure.integral_comp_smul volume (fun φ ↦
      (noiseBox Γ k (Real.sqrt dt * R)).indicator wRaw φ * gaussProdWeight Γ k φ) (Real.sqrt dt),
      smul_eq_mul]
    exact mul_pos (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hc.ne'))) hpos_vol
  rw [heq_f] at hfc hrat; rw [hInd] at hgc hrat; rw [weightedMCExpect_reducedGaussian_eq_gauss]
  exact ⟨hfc, hgc, hpos_box, hrat⟩

/-- Unconditional box-cutoff rescaling ratio in the $w_1 = 1$ representation. -/
theorem zeroTemp_boltzmann_rescaling_ratio_w1_box {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt R : ℝ) (hdt : 0 < dt) {k : ℕ} (hk : 0 < k) (hR : 0 < R) :
    let β : ℝ := (k : ℝ) * dt
    let boxAct (φ : Fin k → Γ → ℝ) : ℝ :=
      (noiseBox Γ k R).indicator (fun φ ↦ Real.exp (-β * zeroTempActionW1 ε u dt φ)) φ
    let w1E (S : W1UpPair Γ) : ℝ := w1HalfFillingEnergyW ε u S.rhoUp
    Integrable (fun φ : Fin k → Γ → ℝ ↦ w1E (w1ODETraj ε u dt φ k) * boxAct φ) volume ∧
      Integrable boxAct volume ∧ (0 < ∫ φ : Fin k → Γ → ℝ, boxAct φ) ∧
      (weightedMCExpect (reducedGaussianMeasure Γ k)
          (w1BoltzmannBoxWeight ε u dt (Real.sqrt dt * R)) (fun φ ↦ w1E (w1Traj ε u dt φ k)) =
        (∫ φ : Fin k → Γ → ℝ, w1E (w1ODETraj ε u dt φ k) * boxAct φ) /
          (∫ φ : Fin k → Γ → ℝ, boxAct φ)) := by
  dsimp only
  have hTraj (φ : Fin k → Γ → ℝ) (n : ℕ) : w1Traj ε u dt (Real.sqrt dt • φ) n =
      w1ODETraj ε u dt φ n := by
    simp only [w1Traj_eq, w1ODETraj_eq, finExtend_smul', smul_smul, Real.mul_self_sqrt hdt.le]
  have hnum := integrable_mul_w1BoltzmannBoxWeight (k := k) ε u dt (Real.sqrt dt * R)
    (continuous_w1EnergyW (continuous_w1Traj ε u dt (k := k) k).1 ε u)
  have hden := integrable_w1BoltzmannBoxWeight (k := k) ε u dt (Real.sqrt dt * R)
  have hpos := integral_w1BoltzmannBoxWeight_pos (k := k) ε u dt
    (mul_pos (Real.sqrt_pos.mpr hdt) hR)
  rw [w1BoltzmannBoxWeight_def ε u dt (Real.sqrt dt * R) k] at hnum hden hpos ⊢
  exact boltzmann_box_rescaling_core hdt (R := R)
    (fun φ ↦ w1HalfFillingEnergyW ε u (w1Traj ε u dt φ k).rhoUp)
    (fun φ ↦ w1HalfFillingEnergyW ε u (w1ODETraj ε u dt φ k).rhoUp)
    (w1BoltzmannWeight ε u dt)
    (fun φ ↦ Real.exp (-((k : ℝ) * dt) * zeroTempActionW1 ε u dt φ))
    (fun φ ↦ by rw [hTraj]) hnum hden hpos
    fun φ ↦ by simp_rw [w1BoltzmannWeight_def, hTraj, gauss_mul_boltzmann_rescaled' hdt hk,
      neg_mul]; rfl

/-- Unconditional box-cutoff rescaling ratio in the $w_2 = 1$ representation. -/
theorem zeroTemp_boltzmann_rescaling_ratio_w2_box {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt R : ℝ) (hdt : 0 < dt) {k : ℕ} (hk : 0 < k) (hR : 0 < R) :
    let β : ℝ := (k : ℝ) * dt
    let boxAct (ξ : Fin k → Γ → ℝ) : ℝ :=
      (noiseBox Γ k R).indicator (fun ξ ↦ Real.exp (-β * zeroTempActionW2 ε u εu dt ξ)) ξ
    let w2E (S : W2SpinPair Γ) : ℝ :=
      w2HalfFillingEnergyW ε u (spinBlock S.rho .up .up) (spinBlock S.rho .up .down)
    Integrable (fun ξ : Fin k → Γ → ℝ ↦ w2E (w2ODETraj ε u εu dt ξ k) * boxAct ξ) volume ∧
      Integrable boxAct volume ∧ (0 < ∫ ξ : Fin k → Γ → ℝ, boxAct ξ) ∧
      (weightedMCExpect (reducedGaussianMeasure Γ k)
          (w2BoltzmannBoxWeight ε u εu dt (Real.sqrt dt * R)) (fun ξ ↦ w2E (w2Traj ε u εu dt ξ k)) =
        (∫ ξ : Fin k → Γ → ℝ, w2E (w2ODETraj ε u εu dt ξ k) * boxAct ξ) /
          (∫ ξ : Fin k → Γ → ℝ, boxAct ξ)) := by
  dsimp only
  have hTraj (ξ : Fin k → Γ → ℝ) (n : ℕ) : w2Traj ε u εu dt (Real.sqrt dt • ξ) n =
      w2ODETraj ε u εu dt ξ n := by
    simp only [w2Traj_eq, w2ODETraj_eq, finExtend_smul', smul_smul, Real.mul_self_sqrt hdt.le]
  have hnum := integrable_mul_w2BoltzmannBoxWeight (k := k) ε u εu dt (Real.sqrt dt * R)
    (continuous_w2EnergyW (continuous_w2Traj ε u εu dt (k := k) k).1 ε u)
  have hden := integrable_w2BoltzmannBoxWeight (k := k) ε u εu dt (Real.sqrt dt * R)
  have hpos := integral_w2BoltzmannBoxWeight_pos (k := k) ε u εu dt
    (mul_pos (Real.sqrt_pos.mpr hdt) hR)
  rw [w2BoltzmannBoxWeight_def ε u εu dt (Real.sqrt dt * R) k] at hnum hden hpos ⊢
  exact boltzmann_box_rescaling_core hdt (R := R)
    (fun ξ ↦ w2HalfFillingEnergyW ε u (spinBlock (w2Traj ε u εu dt ξ k).rho .up .up)
      (spinBlock (w2Traj ε u εu dt ξ k).rho .up .down))
    (fun ξ ↦ w2HalfFillingEnergyW ε u (spinBlock (w2ODETraj ε u εu dt ξ k).rho .up .up)
      (spinBlock (w2ODETraj ε u εu dt ξ k).rho .up .down))
    (w2BoltzmannWeight ε u εu dt)
    (fun ξ ↦ Real.exp (-((k : ℝ) * dt) * zeroTempActionW2 ε u εu dt ξ))
    (fun ξ ↦ by rw [hTraj]) hnum hden hpos
    fun ξ ↦ by simp_rw [w2BoltzmannWeight_def, hTraj, gauss_mul_boltzmann_rescaled' hdt hk,
      neg_mul]; rfl

end BoxRescaling

end BoxCutoffRegularization

/-! ### 2. Physical $C_{\mathrm{spin}}$ and $C_{\mathrm{pair}}$ PfQMC Expectation Bridges -/

section PhysicalPfQMCBridges

private lemma pfqmc_expect_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {w : Ω → ℝ}
    {F : Ω → ℂ} {f : Ω → ℝ} (c : ℝ) {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω)
    (h : ∀ {ω}, P ω → F ω = ((c * f ω : ℝ) : ℂ)) :
    complexMCExpect μ w F = ((c * weightedMCExpect μ w f : ℝ) : ℂ) := by
  rw [complexMCExpect_def, weightedMCExpect_def]
  have hm : (fun ω ↦ F ω * (w ω : ℂ)) =ᵐ[μ] fun ω ↦ ((c * (f ω * w ω) : ℝ) : ℂ) :=
    hP.mono fun _ hω ↦ by dsimp only; rw [h hω]; push_cast; ring
  rw [integral_congr_ae hm, integral_complex_ofReal, integral_const_mul]; push_cast; ring

private lemma pfqmc_expect_tendsto_of {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    {μ : ∀ k, Measure (α k)} {w : ∀ k, α k → ℝ} {F : ∀ k, α k → ℂ} {f : ∀ k, α k → ℝ}
    (c : ℝ) {L : ℂ} {P : ∀ k, α k → Prop} (hP : ∀ k, ∀ᵐ ω ∂(μ k), P k ω)
    (h : ∀ k {ω}, P k ω → F k ω = ((c * f k ω : ℝ) : ℂ))
    (ht : Tendsto (fun k ↦ ((c *
      ((∫ ω, f k ω * w k ω ∂(μ k)) / (∫ ω, w k ω ∂(μ k))) : ℝ) : ℂ)) atTop (𝓝 L)) :
    Tendsto (fun k ↦ complexMCExpect (μ k) (w k) (F k)) atTop (𝓝 L) :=
  ht.congr fun k ↦ by
    simpa only [weightedMCExpect_def] using (pfqmc_expect_ae (μ k) c (hP k) (h k)).symm

private lemma pfqmc_expect_tendsto_bundle {Γ : Type*} {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)] {μ : ∀ k, Measure (α k)} {w : ∀ k, α k → ℝ}
    {F : ∀ k, α k → Γ → Γ → ℂ} {fNe : ∀ k, Γ → Γ → α k → ℝ} {fDiag : ∀ k, Γ → α k → ℝ}
    (cNe : Γ → Γ → ℝ) (cDiag : ℝ) {T : Γ → Γ → ℂ} {P : ∀ k, α k → Prop}
    (hP : ∀ k, ∀ᵐ ω ∂(μ k), P k ω)
    (hNe : ∀ k {ω}, P k ω → ∀ {i j : Γ}, i ≠ j →
      F k ω i j = ((cNe i j * fNe k i j ω : ℝ) : ℂ))
    (hDiag : ∀ k {ω}, P k ω → ∀ j : Γ,
      F k ω j j = ((cDiag * fDiag k j ω : ℝ) : ℂ))
    (htNe : ∀ {i j : Γ}, i ≠ j → Tendsto (fun k ↦ ((cNe i j *
      ((∫ ω, fNe k i j ω * w k ω ∂(μ k)) / (∫ ω, w k ω ∂(μ k))) : ℝ) : ℂ))
        atTop (𝓝 (T i j)))
    (htDiag : ∀ j : Γ, Tendsto (fun k ↦ ((cDiag *
      ((∫ ω, fDiag k j ω * w k ω ∂(μ k)) / (∫ ω, w k ω ∂(μ k))) : ℝ) : ℂ))
        atTop (𝓝 (T j j))) :
    (∀ k {i j : Γ}, i ≠ j → complexMCExpect (μ k) (w k) (fun ω ↦ F k ω i j) =
      ((cNe i j * weightedMCExpect (μ k) (w k) (fNe k i j) : ℝ) : ℂ)) ∧
    (∀ k (j : Γ), complexMCExpect (μ k) (w k) (fun ω ↦ F k ω j j) =
      ((cDiag * weightedMCExpect (μ k) (w k) (fDiag k j) : ℝ) : ℂ)) ∧
    (∀ {i j : Γ}, i ≠ j →
      Tendsto (fun k : ℕ ↦ complexMCExpect (μ k) (w k) (fun ω ↦ F k ω i j))
        atTop (𝓝 (T i j))) ∧
    (∀ j : Γ,
      Tendsto (fun k : ℕ ↦ complexMCExpect (μ k) (w k) (fun ω ↦ F k ω j j))
        atTop (𝓝 (T j j))) :=
  ⟨fun k {_ _} hij ↦ pfqmc_expect_ae _ _ (hP k) fun h ↦ hNe k h hij,
   fun k j ↦ pfqmc_expect_ae _ _ (hP k) fun h ↦ hDiag k h j,
   fun {i j} hij ↦ pfqmc_expect_tendsto_of (cNe i j) hP (fun k {_} h ↦ hNe k h hij) (htNe hij),
   fun j ↦ pfqmc_expect_tendsto_of cDiag hP (fun k {_} h ↦ hDiag k h j) (htDiag j)⟩

private lemma weightedMCExpect_nonneg_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hw : ∀ ω, 0 ≤ w ω) (hpos : 0 < ∫ ω, w ω ∂μ) :
    0 ≤ weightedMCExpect μ w f :=
  weightedMCExpect_def μ w f ▸
    div_nonneg (integral_nonneg fun ω ↦ mul_nonneg (hf ω) (hw ω)) hpos.le

variable {Γ : Type*} [Fintype Γ] [LinearOrder Γ]

/-- Exact PfQMC spin-spin correlation expectation identity and limit ($w_1 = 1$). -/
theorem theorem_4_3_a_pfqmc_expect_tendsto (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε) (u εu β : ℝ) (sqrtU ν₁ : ℂ) (hβ : 0 ≤ β)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₁ : ν₁ ^ 2 = (εu : ℂ)) :
    let Z (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
    let G (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
    (∀ k ω, (Z k ω).im = 0 ∧ 0 ≤ (Z k ω).re) ∧
    (∀ k, 0 < ∫ ω, (Z k ω).re ∂(hubbardQMCMeasure Γ k)) ∧
    (∀ k {i j : Γ}, i ≠ j → complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ spinCorrWick (G k ω) i j) = (((1 / 2 : ℝ) * weightedMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (Z k ω).re) (fun ω ↦ let rU := spinBlock (exactRho (G k ω)) .up .up
          let fU := spinBlock (exactFa (G k ω)) .up .up
          fU i j ^ 2 - rU i j ^ 2 + (1 / 2 : ℝ) * (1 + εu) ^ 2 * rU i i * rU j j) : ℝ) : ℂ)) ∧
    (∀ k (j : Γ), complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ spinCorrWick (G k ω) j j) = (((1 / 2 : ℝ) * weightedMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (Z k ω).re) (fun ω ↦ 1 + εu * spinBlock (exactRho (G k ω)) .up .up j j ^ 2) :
          ℝ) : ℂ)) ∧
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
      (fun ω ↦ (Z k ω).re) (fun ω ↦ spinCorrWick (G k ω) i j)) atTop
      (𝓝 (spinCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
      (fun ω ↦ (Z k ω).re) (fun ω ↦ spinCorrWick (G k ω) j j)) atTop
      (𝓝 (spinCorrBeta ε 0 0 0 u β j j))) := by
  obtain ⟨hpos, hint, htNe, htDiag⟩ :=
    pfqmc_spinCorr_w1_real_tendsto P hε hε_off u εu β sqrtU ν₁ hβ hεu hu hsqrtU hν₁
  have hw (k : ℕ) :=
    (ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0
      (β / (k : ℝ)) k).mono fun ω hd ↦
      exactPfQMC_w1_spinCorrWick P hε hε_off u εu (β / (k : ℝ)) sqrtU ν₁ hεu hu hsqrtU hν₁ hd
  exact ⟨hpos, hint, pfqmc_expect_tendsto_bundle (fun _ _ ↦ 1 / 2) (1 / 2) hw
    (fun _ {_} h {_ _} hij ↦ h.1 hij) (fun _ {_} h j ↦ h.2 j) htNe htDiag⟩

/-- Exact PfQMC spin-spin correlation expectation identity and limit ($w_2 = 1$). -/
theorem theorem_4_3_b_pfqmc_expect_tendsto (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε) (u εu β : ℝ) (sqrtU ν₂ : ℂ) (hβ : 0 ≤ β)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₂ : ν₂ ^ 2 = (εu : ℂ)) :
    let Z (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
    let G (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
    (∀ k ω, (Z k ω).im = 0) ∧
    (∀ k {i j : Γ}, i ≠ j → complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ spinCorrWick (G k ω) i j) = (((1 / 2 : ℝ) * weightedMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (Z k ω).re) (fun ω ↦ let rUU := spinBlock (exactRho (G k ω)) .up .up
          let rUD := spinBlock (exactRho (G k ω)) .up .down
          let fUU := spinBlock (exactFa (G k ω)) .up .up
          let fUD := spinBlock (exactFa (G k ω)) .up .down
          fUU i j ^ 2 - rUU i j ^ 2 - εu * fUD i j ^ 2 + εu * rUD i j ^ 2) : ℝ) : ℂ)) ∧
    (∀ k (j : Γ), complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ spinCorrWick (G k ω) j j) = (((1 / 2 : ℝ) * weightedMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (Z k ω).re) (fun ω ↦ 1 + εu * spinBlock (exactRho (G k ω)) .up .down j j ^ 2) :
          ℝ) : ℂ)) ∧
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
      (fun ω ↦ (Z k ω).re) (fun ω ↦ spinCorrWick (G k ω) i j)) atTop
      (𝓝 (spinCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
      (fun ω ↦ (Z k ω).re) (fun ω ↦ spinCorrWick (G k ω) j j)) atTop
      (𝓝 (spinCorrBeta ε 0 0 0 u β j j))) := by
  obtain ⟨him, htNe, htDiag⟩ :=
    pfqmc_spinCorr_w2_real_tendsto P hε hε_off u εu β sqrtU ν₂ hβ hεu hu hsqrtU hν₂
  have hw (k : ℕ) :=
    (ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0
      (β / (k : ℝ)) k).mono fun ω hd ↦
      exactPfQMC_w2_spinCorrWick P hε hε_off u εu (β / (k : ℝ)) sqrtU ν₂ hεu hu hsqrtU hν₂ hd
  exact ⟨him, pfqmc_expect_tendsto_bundle (fun _ _ ↦ 1 / 2) (1 / 2) hw
    (fun _ {_} h {_ _} hij ↦ h.1 hij) (fun _ {_} h j ↦ h.2 j) htNe htDiag⟩

/-- Exact PfQMC antiferromagnetic spin-spin sign inequalities and limit for $u > 0$ ($w_2 = 1$). -/
theorem theorem_4_3_b_antiferro_pfqmc_expect_tendsto (P : BipartitePartition Γ)
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u : ℝ} (hu : 0 < u) (β : ℝ)
    (hβ : 0 ≤ β) (sqrtU ν₂ : ℂ) (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (1 : ℂ))
    {i j : Γ} (hij : i ≠ j) :
    let Z (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 1 1 0 (β / (k : ℝ)) ω
    let G (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 1 1 0 (β / (k : ℝ)) ω
    (∀ k ω, (Z k ω).im = 0 ∧ 0 ≤ (Z k ω).re) ∧
    (∀ k, 0 < ∫ ω, (Z k ω).re ∂(hubbardQMCMeasure Γ k)) ∧
    (∀ k,
      ((P.isA i ↔ P.isA j) →
        let val : ℝ := (1 / 2 : ℝ) * weightedMCExpect (hubbardQMCMeasure Γ k)
          (fun ω ↦ (Z k ω).re) (fun ω ↦
            spinBlock (exactFa (G k ω)) .up .up i j ^ 2 +
              spinBlock (exactRho (G k ω)) .up .down i j ^ 2)
        complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
          (fun ω ↦ spinCorrWick (G k ω) i j) = (val : ℂ) ∧ 0 ≤ val) ∧
      (¬ (P.isA i ↔ P.isA j) →
        let val : ℝ := -(1 / 2 : ℝ) * weightedMCExpect (hubbardQMCMeasure Γ k)
          (fun ω ↦ (Z k ω).re) (fun ω ↦
            spinBlock (exactRho (G k ω)) .up .up i j ^ 2 +
              spinBlock (exactFa (G k ω)) .up .down i j ^ 2)
        complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
          (fun ω ↦ spinCorrWick (G k ω) i j) = (val : ℂ) ∧ val ≤ 0)) ∧
    Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ spinCorrWick (G k ω) i j)) atTop (𝓝 (spinCorrBeta ε 0 0 0 u β i j)) ∧
    ((spinCorrBeta ε 0 0 0 u β i j).im = 0 ∧
      ((P.isA i ↔ P.isA j) → 0 ≤ (spinCorrBeta ε 0 0 0 u β i j).re) ∧
      (¬ (P.isA i ↔ P.isA j) → (spinCorrBeta ε 0 0 0 u β i j).re ≤ 0)) := by
  have hu' : u = 1 * |u| := by rw [one_mul, abs_of_pos hu]
  have hZnn (k : ℕ) (ω : HubbardPathNoise Γ k) := hubbardPartitionWeight_nonneg_w2_halfFilling_repul
    P hε_off hu.le (β / (k : ℝ)) sqrtU ν₂ hsqrtU hν₂ ω
  have hZpos (k : ℕ) :=
    integral_hubbardPartitionWeight_re_pos_w2_repul P hε_off hu.le β sqrtU ν₂ k hβ hsqrtU hν₂
  obtain ⟨_, _, _, htLim, _⟩ := theorem_4_3_b_pfqmc_expect_tendsto P hε hε_off u 1 β sqrtU ν₂ hβ
    (one_pow 2) hu' hsqrtU (by simpa using hν₂)
  have hae (k : ℕ) :=
    ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU 0 ν₂ 0 1 1 0 (β / (k : ℝ)) k
  refine ⟨hZnn, hZpos, fun k ↦ ⟨fun hon ↦ ⟨pfqmc_expect_ae _ _ (hae k) fun hd ↦ ?_,
      mul_nonneg (by norm_num) (weightedMCExpect_nonneg_of (fun _ ↦ add_nonneg (sq_nonneg _)
        (sq_nonneg _)) (fun ω ↦ (hZnn k ω).2) (hZpos k))⟩,
      fun hoff ↦ ⟨pfqmc_expect_ae _ _ (hae k) fun hd ↦ ?_, mul_nonpos_of_nonpos_of_nonneg
        (by norm_num) (weightedMCExpect_nonneg_of (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
          (fun ω ↦ (hZnn k ω).2) (hZpos k))⟩⟩,
    htLim hij, theorem_4_3_b_antiferro_beta P hε hε_off hu hβ hij⟩
  all_goals
    have hp := (exactPfQMC_w2_spinCorrWick P hε hε_off u 1 (β / (k : ℝ)) sqrtU ν₂ (one_pow 2) hu'
      hsqrtU (by simpa using hν₂) hd).1 hij
    obtain ⟨h1a, _, h1b, _, h2b, _, h2a, _, _⟩ := exactPfQMC_symm_w2_halfFilling P hε hε_off 0 0 u 1
      (β / (k : ℝ)) sqrtU ν₂ (one_pow 2) hu' hsqrtU (by simpa using hν₂) hd
    dsimp only; first | rw [hp, h1a i j hon, h2a i j hon] | rw [hp, h1b i j hoff, h2b i j hoff]
    push_cast; ring

/-- Exact PfQMC pair-pair correlation expectation identity and limit ($w_1 = 1$). -/
theorem theorem_4_4_a_pfqmc_expect_tendsto (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε) (u εu β : ℝ) (sqrtU ν₁ : ℂ) (hβ : 0 ≤ β)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₁ : ν₁ ^ 2 = (εu : ℂ)) :
    let Z (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
    let G (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / (k : ℝ)) ω
    (∀ k ω, (Z k ω).im = 0 ∧ 0 ≤ (Z k ω).re) ∧
    (∀ k, 0 < ∫ ω, (Z k ω).re ∂(hubbardQMCMeasure Γ k)) ∧
    (∀ k {i j : Γ}, i ≠ j → complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ pairCorrWick (G k ω) i j) = ((((1 / 4 : ℝ) * (P.chiOn i j - εu * P.chiOff i j)) *
        weightedMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re) (fun ω ↦
          let rU := spinBlock (exactRho (G k ω)) .up .up
          let fU := spinBlock (exactFa (G k ω)) .up .up
          (fU i j + rU i j) * (fU i j - εu * rU i j)) : ℝ) : ℂ)) ∧
    (∀ k (j : Γ), complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ pairCorrWick (G k ω) j j) = (((1 / 4 : ℝ) * weightedMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (Z k ω).re) (fun ω ↦ let rU := spinBlock (exactRho (G k ω)) .up .up
          (1 + rU j j) * (1 - εu * rU j j)) : ℝ) : ℂ)) ∧
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
      (fun ω ↦ (Z k ω).re) (fun ω ↦ pairCorrWick (G k ω) i j)) atTop
      (𝓝 (pairCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
      (fun ω ↦ (Z k ω).re) (fun ω ↦ pairCorrWick (G k ω) j j)) atTop
      (𝓝 (pairCorrBeta ε 0 0 0 u β j j))) := by
  obtain ⟨hpos, hint, htNe, htDiag⟩ :=
    pfqmc_pairCorr_w1_real_tendsto P hε hε_off u εu β sqrtU ν₁ hβ hεu hu hsqrtU hν₁
  have hw (k : ℕ) :=
    (ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0
      (β / (k : ℝ)) k).mono fun ω hd ↦
      exactPfQMC_w1_pairCorrWick P hε hε_off u εu (β / (k : ℝ)) sqrtU ν₁ hεu hu hsqrtU hν₁ hd
  exact ⟨hpos, hint, pfqmc_expect_tendsto_bundle
    (fun i j ↦ (1 / 4 : ℝ) * (P.chiOn i j - εu * P.chiOff i j)) (1 / 4) hw
    (fun _ {_} h {_ _} hij ↦ h.1 hij) (fun _ {_} h j ↦ h.2 j) htNe htDiag⟩

/-- Exact PfQMC pair-pair nonnegativity and limit for $u < 0$ ($w_1 = 1$). -/
theorem theorem_4_4_a_attractive_pfqmc_expect_tendsto (P : BipartitePartition Γ)
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u : ℝ} (hu : u < 0) (β : ℝ)
    (hβ : 0 ≤ β) (sqrtU ν₁ : ℂ) (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (-1 : ℂ)) :
    let Z (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 (-1) (-1) 0 (β / (k : ℝ)) ω
    let G (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 (-1) (-1) 0 (β / (k : ℝ)) ω
    let μ := hubbardQMCMeasure Γ
    (∀ k ω, (Z k ω).im = 0 ∧ 0 ≤ (Z k ω).re) ∧ (∀ k, 0 < ∫ ω, (Z k ω).re ∂(μ k)) ∧
    (∀ k {i j : Γ}, i ≠ j →
      let val : ℝ := (1 / 4 : ℝ) * weightedMCExpect (μ k) (fun ω ↦ (Z k ω).re) (fun ω ↦
        (spinBlock (exactFa (G k ω)) .up .up i j + spinBlock (exactRho (G k ω)) .up .up i j) ^ 2)
      complexMCExpect (μ k) (fun ω ↦ (Z k ω).re) (fun ω ↦ pairCorrWick (G k ω) i j) =
        (val : ℂ) ∧ 0 ≤ val) ∧
    (∀ k (j : Γ),
      let val : ℝ := (1 / 4 : ℝ) * weightedMCExpect (μ k) (fun ω ↦ (Z k ω).re) (fun ω ↦
        (1 + spinBlock (exactRho (G k ω)) .up .up j j) ^ 2)
      complexMCExpect (μ k) (fun ω ↦ (Z k ω).re) (fun ω ↦ pairCorrWick (G k ω) j j) =
        (val : ℂ) ∧ 0 ≤ val) ∧
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦ complexMCExpect (μ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ pairCorrWick (G k ω) i j)) atTop (𝓝 (pairCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦ complexMCExpect (μ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ pairCorrWick (G k ω) j j)) atTop (𝓝 (pairCorrBeta ε 0 0 0 u β j j))) ∧
    (∀ i j : Γ, (pairCorrBeta ε 0 0 0 u β i j).im = 0 ∧
      0 ≤ (pairCorrBeta ε 0 0 0 u β i j).re) := by
  have hu' : u = (-1 : ℝ) * |u| := by rw [abs_of_neg hu]; ring
  obtain ⟨hpos, hint, hNe, hDiag, htNe, htDiag⟩ := theorem_4_4_a_pfqmc_expect_tendsto P hε hε_off
    u (-1) β sqrtU ν₁ hβ (by norm_num) hu' hsqrtU (by simpa using hν₁)
  refine ⟨hpos, hint, fun k {i j} hij ↦ ⟨?_, mul_nonneg (by norm_num)
      (weightedMCExpect_nonneg_of (fun _ ↦ sq_nonneg _) (fun ω ↦ (hpos k ω).2) (hint k))⟩,
    fun k j ↦ ⟨by simpa only [neg_mul, one_mul, sub_neg_eq_add, ← sq] using hDiag k j,
      mul_nonneg (by norm_num) (weightedMCExpect_nonneg_of (fun _ ↦ sq_nonneg _)
        (fun ω ↦ (hpos k ω).2) (hint k))⟩,
    htNe, htDiag, theorem_4_4_a_attractive_beta P hε hε_off hu hβ⟩
  have h := hNe k hij
  rw [show (1 / 4 : ℝ) * (P.chiOn i j - -1 * P.chiOff i j) = 1 / 4 by
    linarith [P.chiOn_add_chiOff i j]] at h
  simpa only [neg_mul, one_mul, sub_neg_eq_add, ← sq] using h

/-- Exact PfQMC pair-pair correlation expectation identity and limit ($w_2 = 1$). -/
theorem theorem_4_4_b_pfqmc_expect_tendsto (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε) (u εu β : ℝ) (sqrtU ν₂ : ℂ) (hβ : 0 ≤ β)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₂ : ν₂ ^ 2 = (εu : ℂ)) :
    let Z (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
    let G (k : ℕ) (ω : HubbardPathNoise Γ k) :=
      Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0 (β / (k : ℝ)) ω
    (∀ k ω, (Z k ω).im = 0) ∧
    (∀ k {i j : Γ}, i ≠ j → complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ pairCorrWick (G k ω) i j) = (((1 / 4 : ℝ) * weightedMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (Z k ω).re) (fun ω ↦ let rUU := spinBlock (exactRho (G k ω)) .up .up
          let rUD := spinBlock (exactRho (G k ω)) .up .down
          let fUU := spinBlock (exactFa (G k ω)) .up .up
          let fUD := spinBlock (exactFa (G k ω)) .up .down
          fUU i j ^ 2 + rUU i j ^ 2 - ((1 + εu) / 2) * (fUD i j ^ 2 + rUD i j ^ 2) +
            ((1 - εu) / 2) * rUD i i * rUD j j) : ℝ) : ℂ)) ∧
    (∀ k (j : Γ), complexMCExpect (hubbardQMCMeasure Γ k) (fun ω ↦ (Z k ω).re)
      (fun ω ↦ pairCorrWick (G k ω) j j) = (((1 / 4 : ℝ) * weightedMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (Z k ω).re) (fun ω ↦ 1 - εu * spinBlock (exactRho (G k ω)) .up .down j j ^ 2) :
          ℝ) : ℂ)) ∧
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
      (fun ω ↦ (Z k ω).re) (fun ω ↦ pairCorrWick (G k ω) i j)) atTop
      (𝓝 (pairCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
      (fun ω ↦ (Z k ω).re) (fun ω ↦ pairCorrWick (G k ω) j j)) atTop
      (𝓝 (pairCorrBeta ε 0 0 0 u β j j))) := by
  obtain ⟨him, htNe, htDiag⟩ :=
    pfqmc_pairCorr_w2_real_tendsto P hε hε_off u εu β sqrtU ν₂ hβ hεu hu hsqrtU hν₂
  have hw (k : ℕ) :=
    (ae_det_one_add_hubbardThermoEvolution_ne_zero ε 0 0 0 sqrtU 0 ν₂ 0 εu εu 0
      (β / (k : ℝ)) k).mono fun ω hd ↦
      exactPfQMC_w2_pairCorrWick P hε hε_off u εu (β / (k : ℝ)) sqrtU ν₂ hεu hu hsqrtU hν₂ hd
  exact ⟨him, pfqmc_expect_tendsto_bundle (fun _ _ ↦ 1 / 4) (1 / 4) hw
    (fun _ {_} h {_ _} hij ↦ h.1 hij) (fun _ {_} h j ↦ h.2 j) htNe htDiag⟩

end PhysicalPfQMCBridges

end Papers.arxiv_2511_13581
