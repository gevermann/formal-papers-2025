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

public import Papers.arxiv_2511_13581.StochasticGirsanov
public import Papers.arxiv_2511_13581.UntransformedSDE

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Untransformed Real-Block SDE and Single-Shift Girsanov Equivalence

Formalizes the bounded path-noise hypercube `hubbardPathBox`, the Girsanov-transformed and
untransformed discrete-time SDE trajectories (`mainSDETraj`, `untransformedSDETraj`,
`mainRealBlocksPrefix`, `untransformedRealBlocksPrefix`), the real-block reduction
`theorem_3_1_untransformed`, and the single-shift Girsanov trajectory equivalence
`untransformedSDETraj_girsanovInv` for Detlef Lehmann, *"Thermodynamics of the Fermi-Hubbard
Model through Stochastic Calculus and Girsanov Transformation"*, `arXiv:2511.13581v1`.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Finset MeasureTheory ProbabilityTheory Topology Matrix
open scoped ENNReal NNReal

local notation:max "RMat " Γ:arg => Matrix (SpinSite Γ) (SpinSite Γ) ℝ
local notation:max "CMat " Γ:arg => Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ

section ImportedDefAPI
variable {Γ : Type*}

private lemma D1G_eq [DecidableEq Γ] (ε₁ : ℂ) (G : CMat Γ) :
    D1G ε₁ G =
      let d (f₁ : Fin 2) (σ₁ : Spin) (f₂ : Fin 2) (σ₂ : Spin) :=
        diagExtract (subBlock G f₁ σ₁ f₂ σ₂)
      ofFlavorBlocks
        (ofSpinBlocks 0 (d 1 .up 1 .down) (-d 1 .up 1 .down) 0)
        (ofSpinBlocks (-(ε₁ • d 0 .up 1 .up)) (d 0 .down 1 .up) (d 0 .up 1 .down)
          (-(ε₁ • d 0 .down 1 .down)))
        (ofSpinBlocks (ε₁ • d 0 .up 1 .up) (-d 0 .up 1 .down) (-d 0 .down 1 .up)
          (ε₁ • d 0 .down 1 .down))
        (ofSpinBlocks 0 (d 0 .up 0 .down) (-d 0 .up 0 .down) 0) := rfl

private lemma D2G_eq [DecidableEq Γ] (ε₂ : ℂ) (G : CMat Γ) :
    D2G ε₂ G =
      let d (f₁ : Fin 2) (σ₁ : Spin) (f₂ : Fin 2) (σ₂ : Spin) :=
        diagExtract (subBlock G f₁ σ₁ f₂ σ₂)
      ofFlavorBlocks
        (ofSpinBlocks 0 (d 1 .up 1 .down) (-d 1 .up 1 .down) 0)
        (ofSpinBlocks (-d 0 .down 1 .down) (-(ε₂ • d 0 .up 1 .down))
          (-(ε₂ • d 0 .down 1 .up)) (-d 0 .up 1 .up))
        (ofSpinBlocks (d 0 .down 1 .down) (ε₂ • d 0 .down 1 .up)
          (ε₂ • d 0 .up 1 .down) (d 0 .up 1 .up))
        (ofSpinBlocks 0 (d 0 .up 0 .down) (-d 0 .up 0 .down) 0) := rfl

private lemma D3G_eq [DecidableEq Γ] (ε₃ : ℂ) (G : CMat Γ) :
    D3G ε₃ G =
      let d (f₁ : Fin 2) (σ₁ : Spin) (f₂ : Fin 2) (σ₂ : Spin) :=
        diagExtract (subBlock G f₁ σ₁ f₂ σ₂)
      ofFlavorBlocks
        (ofSpinBlocks 0 (-(ε₃ • d 0 .up 0 .down)) (ε₃ • d 0 .up 0 .down) 0)
        (ofSpinBlocks (-d 0 .down 1 .down) (d 0 .down 1 .up) (d 0 .up 1 .down) (-d 0 .up 1 .up))
        (ofSpinBlocks (d 0 .down 1 .down) (-d 0 .up 1 .down) (-d 0 .down 1 .up) (d 0 .up 1 .up))
        (ofSpinBlocks 0 (-(ε₃ • d 1 .up 1 .down)) (ε₃ • d 1 .up 1 .down) 0) := rfl

private lemma mainIncrementK_eq [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) (G : CMat Γ) :
    mainIncrementK ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz G =
      -(dt : ℂ) • h0Matrix ε μ r s + ((u * dt / 2 : ℝ) : ℂ) • DG G -
        sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz := rfl

private lemma mainEulerStep_eq [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) (G : CMat Γ) :
    mainEulerStep ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz G =
      G + mainSDEIncrement G
        (mainIncrementK ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz G) := rfl

private lemma mainEulerSeq_zero_eq [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : ℕ → Γ → ℂ) :
    mainEulerSeq ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz 0 = 0 := rfl

private lemma mainEulerSeq_succ_eq [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : ℕ → Γ → ℂ) (k : ℕ) :
    mainEulerSeq ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz (k + 1) =
      mainEulerStep ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (dx k) (dy k) (dz k)
        (mainEulerSeq ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz k) := rfl

private lemma realEulerStep_eq [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ εu dt : ℝ) (dx dy : Γ → ℝ) (S : RealBlocks Γ) :
    realEulerStep ε μ r s u w₁ w₂ εu dt dx dy S =
      let dh := realDh ε μ r s u w₁ w₂ εu dt dx dy S.rho
      ⟨S.rho + realStepRho u dt dh S.rho S.fa S.fb,
       S.fa + realStepFa u dt dh S.rho S.fa S.fb,
       S.fb + realStepFb u dt dh S.rho S.fa S.fb⟩ := rfl

private lemma girsanovNewDrift_eq [Fintype Γ] [DecidableEq Γ] (u : ℝ)
    (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (G : CMat Γ) :
    girsanovNewDrift u ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ G =
      ((u : ℂ) / 2) • ∑ j : Γ, (chanD ν₁ ε₁ j * G * chanD ν₁ ε₁ j +
          chanE ν₂ ε₂ j * G * chanE ν₂ ε₂ j + chanF ν₃ ε₃ j * G * chanF ν₃ ε₃ j) -
        ((u : ℂ) / 4) • ∑ j : Γ, (Matrix.trace (G * chanD ν₁ ε₁ j) • chanD ν₁ ε₁ j +
          Matrix.trace (G * chanE ν₂ ε₂ j) • chanE ν₂ ε₂ j +
          Matrix.trace (G * chanF ν₃ ε₃ j) • chanF ν₃ ε₃ j) := rfl
end ImportedDefAPI

section PrivateContinuityAndAlgebra
private lemma continuous_entry {α β R : Type*} [TopologicalSpace R] (p : α) (q : β) :
    Continuous fun M : Matrix α β R ↦ M p q := (continuous_apply q).comp (continuous_apply p)
private lemma continuous_matrix_of {X α β R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {f : X → Matrix α β R} (h : ∀ p q, Continuous fun x ↦ f x p q) : Continuous f :=
  continuous_pi fun p ↦ continuous_pi fun q ↦ h p q
private lemma continuous_diagExtract {Γ R : Type*} [DecidableEq Γ] [TopologicalSpace R] [Zero R] :
    Continuous (diagExtract : Matrix Γ Γ R → Matrix Γ Γ R) := continuous_matrix_of fun i j ↦ by
  by_cases h : i = j
  · subst h; simpa only [diagExtract_apply, ↓reduceIte] using continuous_entry (R := R) i i
  · simp only [diagExtract_apply, h, ↓reduceIte]; exact continuous_const
private lemma continuous_ofSpinBlocks {X Γ R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {A B C D : X → Matrix Γ Γ R} (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) : Continuous fun x ↦ ofSpinBlocks (A x) (B x) (C x) (D x) :=
  continuous_matrix_of fun ⟨σ, i⟩ ⟨τ, j⟩ ↦ by
    cases σ <;> cases τ <;> simp only [ofSpinBlocks_up_up, ofSpinBlocks_up_down,
      ofSpinBlocks_down_up,
        ofSpinBlocks_down_down] <;> exact (continuous_entry i j).comp (by assumption)
private lemma continuous_ofFlavorBlocks {X Γ R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {A B C D : X → Matrix (SpinSite Γ) (SpinSite Γ) R} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D) :
    Continuous fun x ↦ ofFlavorBlocks (A x) (B x) (C x) (D x) :=
  continuous_matrix_of fun ⟨f₁, p⟩ ⟨f₂, q⟩ ↦ by
    fin_cases f₁ <;> fin_cases f₂ <;> exact (continuous_entry p q).comp (by assumption)
private lemma continuous_chanG {X Γ : Type*} [DecidableEq Γ] [TopologicalSpace X]
    {G : X → CMat Γ} (hG : Continuous G) (ε₁ ε₂ ε₃ : ℂ) :
    Continuous (fun x ↦ DG (G x)) ∧ Continuous (fun x ↦ D1G ε₁ (G x)) ∧
      Continuous (fun x ↦ D2G ε₂ (G x)) ∧ Continuous (fun x ↦ D3G ε₃ (G x)) := by
  have d (f₁ : Fin 2) (σ₁ : Spin) (f₂ : Fin 2) (σ₂ : Spin) :
      Continuous fun x ↦ diagExtract (subBlock (G x) f₁ σ₁ f₂ σ₂) :=
    continuous_diagExtract.comp (continuous_matrix_of fun i j ↦ by
      simp only [subBlock_apply]; exact (continuous_entry (f₁, σ₁, i) (f₂, σ₂, j)).comp hG)
  have c0 : Continuous fun _ : X ↦ (0 : Matrix Γ Γ ℂ) := continuous_const
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [DG_def]; exact continuous_ofFlavorBlocks
      (continuous_ofSpinBlocks c0 (d 1 .up 1 .down) (d 1 .up 1 .down).neg c0)
      (continuous_ofSpinBlocks (d 0 .down 1 .down).neg (d 0 .down 1 .up) (d 0 .up 1 .down)
        (d 0 .up 1 .up).neg)
      (continuous_ofSpinBlocks (d 0 .down 1 .down) (d 0 .up 1 .down).neg (d 0 .down 1 .up).neg
        (d 0 .up 1 .up))
      (continuous_ofSpinBlocks c0 (d 0 .up 0 .down) (d 0 .up 0 .down).neg c0)
  · simp_rw [D1G_eq]; exact continuous_ofFlavorBlocks
      (continuous_ofSpinBlocks c0 (d 1 .up 1 .down) (d 1 .up 1 .down).neg c0)
      (continuous_ofSpinBlocks ((d 0 .up 1 .up).const_smul ε₁).neg (d 0 .down 1 .up)
        (d 0 .up 1 .down) ((d 0 .down 1 .down).const_smul ε₁).neg)
      (continuous_ofSpinBlocks ((d 0 .up 1 .up).const_smul ε₁) (d 0 .up 1 .down).neg
        (d 0 .down 1 .up).neg ((d 0 .down 1 .down).const_smul ε₁))
      (continuous_ofSpinBlocks c0 (d 0 .up 0 .down) (d 0 .up 0 .down).neg c0)
  · simp_rw [D2G_eq]; exact continuous_ofFlavorBlocks
      (continuous_ofSpinBlocks c0 (d 1 .up 1 .down) (d 1 .up 1 .down).neg c0)
      (continuous_ofSpinBlocks (d 0 .down 1 .down).neg ((d 0 .up 1 .down).const_smul ε₂).neg
        ((d 0 .down 1 .up).const_smul ε₂).neg (d 0 .up 1 .up).neg)
      (continuous_ofSpinBlocks (d 0 .down 1 .down) ((d 0 .down 1 .up).const_smul ε₂)
        ((d 0 .up 1 .down).const_smul ε₂) (d 0 .up 1 .up))
      (continuous_ofSpinBlocks c0 (d 0 .up 0 .down) (d 0 .up 0 .down).neg c0)
  · simp_rw [D3G_eq]; exact continuous_ofFlavorBlocks
      (continuous_ofSpinBlocks c0 ((d 0 .up 0 .down).const_smul ε₃).neg
        ((d 0 .up 0 .down).const_smul ε₃) c0)
      (continuous_ofSpinBlocks (d 0 .down 1 .down).neg (d 0 .down 1 .up) (d 0 .up 1 .down)
        (d 0 .up 1 .up).neg)
      (continuous_ofSpinBlocks (d 0 .down 1 .down) (d 0 .up 1 .down).neg (d 0 .down 1 .up).neg
        (d 0 .up 1 .up))
      (continuous_ofSpinBlocks c0 ((d 1 .up 1 .down).const_smul ε₃).neg
        ((d 1 .up 1 .down).const_smul ε₃) c0)
/-- Continuity of `energyW` on `CMat Γ`. -/
theorem continuous_energyW {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) : Continuous (energyW ε μ r s u) := by
  rw [show energyW (Γ := Γ) ε μ r s u = _ from funext (energyW_def _ _ _ _ _)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.smul_apply, subBlock_apply, smul_eq_mul]; fun_prop
private lemma continuous_dBMatrix_of {X Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    [TopologicalSpace X] (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {dx dy dz : X → Γ → ℂ}
    (hx : ∀ j, Continuous fun x ↦ dx x j) (hy : ∀ j, Continuous fun x ↦ dy x j)
    (hz : ∀ j, Continuous fun x ↦ dz x j) :
    Continuous (fun x ↦ dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (dx x) (dy x) (dz x)) := by
  simp_rw [dBMatrix_def]
  exact continuous_finsetSum _ fun j _ ↦
    (((hx j).smul continuous_const).add ((hy j).smul continuous_const)).add
      ((hz j).smul continuous_const)
private lemma continuous_stepNoise_cpx {Γ : Type*} {k : ℕ} (dt : ℝ) (m : ℕ) :
    (∀ j, Continuous fun ω : HubbardPathNoise Γ k ↦
      if h : m < k then ((Real.sqrt dt * (ω ⟨m, h⟩).1 j : ℝ) : ℂ) else 0) ∧
    (∀ j, Continuous fun ω : HubbardPathNoise Γ k ↦
      if h : m < k then ((Real.sqrt dt * (ω ⟨m, h⟩).2.1 j : ℝ) : ℂ) else 0) ∧
    (∀ j, Continuous fun ω : HubbardPathNoise Γ k ↦
      if h : m < k then ((Real.sqrt dt * (ω ⟨m, h⟩).2.2 j : ℝ) : ℂ) else 0) :=
  let hc (sel : HubbardStepNoise Γ → Γ → ℝ) (hs : Continuous sel) (j : Γ) :
      Continuous fun ω : HubbardPathNoise Γ k ↦
        if h : m < k then ((Real.sqrt dt * sel (ω ⟨m, h⟩) j : ℝ) : ℂ) else 0 := by
    by_cases h : m < k <;> simp only [h, ↓reduceDIte]
    · exact Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_apply j).comp
        (hs.comp (continuous_apply (⟨m, h⟩ : Fin k)))))
    · exact continuous_const
  ⟨hc (·.1) continuous_fst, hc (·.2.1) (continuous_fst.comp continuous_snd),
    hc (·.2.2) (continuous_snd.comp continuous_snd)⟩
private lemma dBMatrix_transpose {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) :
    (dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz)ᵀ = -dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz := by
  rw [dBMatrix_def, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, chanD_transpose, chanE_transpose,
      chanF_transpose, smul_neg]; abel
private lemma sdeStep_transpose {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {G K : CMat Γ} (hG : Gᵀ = -G) (hK : Kᵀ = -K) :
    (G + mainSDEIncrement G K)ᵀ = -(G + mainSDEIncrement G K) := by
  have hGm : (G - Complex.I • (1 : CMat Γ))ᵀ = -(G + Complex.I • 1) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hG]; abel
  have hGp : (G + Complex.I • (1 : CMat Γ))ᵀ = -(G - Complex.I • 1) := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hG]; abel
  rw [Matrix.transpose_add, hG, mainSDEIncrement_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, hGm, hGp, hK]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, smul_neg]; abel
private lemma continuous_realDF {Γ : Type*} [DecidableEq Γ] :
    Continuous (realDF : RMat Γ → RMat Γ) := by
  have hd : Continuous fun F : RMat Γ ↦ diagExtract (spinBlock F .up .down) :=
    continuous_diagExtract.comp
      (continuous_matrix_of fun i j ↦ continuous_entry (Spin.up, i) (Spin.down, j))
  rw [show (realDF : RMat Γ → _) = _ from funext realDF_def]
  exact continuous_ofSpinBlocks continuous_const hd hd.neg continuous_const
private lemma continuous_diag_stepNoise {Γ : Type*} [DecidableEq Γ] (dt : ℝ) (m : ℕ)
    (sel : HubbardStepNoise Γ → Γ → ℝ) (hsel : Continuous sel) :
    Continuous fun pref : HubbardPathNoise Γ (m + 1) ↦
      Matrix.diagonal fun j ↦ Real.sqrt dt * sel (pref (Fin.last m)) j :=
  continuous_matrix_of fun i j ↦ by
    by_cases h : i = j <;> simp only [Matrix.diagonal_apply, h, ↓reduceIte]
    exacts [continuous_const.mul ((continuous_apply j).comp (hsel.comp (continuous_apply _))),
      continuous_const]
private lemma continuous_spinDiagExtract {Γ α : Type*} [DecidableEq Γ] [TopologicalSpace α]
    {ρ : α → RMat Γ} (hρ : Continuous ρ) (σ τ : Spin) :
    Continuous fun a ↦ diagExtract (spinBlock (ρ a) σ τ) :=
  continuous_diagExtract.comp
    (continuous_matrix_of fun i j ↦ (continuous_entry (σ, i) (τ, j)).comp hρ)
private lemma continuous_realPrefix_gen {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (c : ℝ)
    (F : (m : ℕ) → HubbardPathNoise Γ m → RealBlocks Γ)
    (dh : (m : ℕ) → HubbardPathNoise Γ (m + 1) → RMat Γ → RMat Γ)
    (h0 : ∀ p, F 0 p = ⟨0, 0, 0⟩)
    (hsucc : ∀ m (p : HubbardPathNoise Γ (m + 1)),
      let S := F m (fun i ↦ p i.castSucc); let D := dh m p S.rho
      F (m + 1) p = ⟨S.rho + ((1 / 2 : ℝ) • ((1 - S.fa) * D * (1 + S.fb) - S.rho * Dᵀ * S.rho) +
          c • ((1 - S.fa) * realDF S.fb * S.rho - S.rho * realDF S.fa * (1 + S.fb))),
        S.fa + ((1 / 2 : ℝ) • ((1 - S.fa) * D * S.rhoᵀ - S.rho * Dᵀ * (1 + S.fa)) +
          c • ((1 - S.fa) * realDF S.fb * (1 + S.fa) - S.rho * realDF S.fa * S.rhoᵀ)),
        S.fb + ((1 / 2 : ℝ) • ((1 - S.fb) * Dᵀ * S.rho - S.rhoᵀ * D * (1 + S.fb)) +
          c • ((1 - S.fb) * realDF S.fa * (1 + S.fb) - S.rhoᵀ * realDF S.fb * S.rho))⟩)
    (hdh : ∀ m {ρ : HubbardPathNoise Γ (m + 1) → RMat Γ},
      Continuous ρ → Continuous fun p ↦ dh m p (ρ p)) :
    ∀ m, Continuous (fun p ↦ (F m p).rho) ∧ Continuous (fun p ↦ (F m p).fa) ∧
      Continuous (fun p ↦ (F m p).fb)
  | 0 => by simp_rw [h0]; exact ⟨continuous_const, continuous_const, continuous_const⟩
  | m + 1 => by
    obtain ⟨ihρ, ihFa, ihFb⟩ := continuous_realPrefix_gen c F dh h0 hsucc hdh m
    have hp : Continuous (fun p : HubbardPathNoise Γ (m + 1) ↦ fun i : Fin m ↦ p i.castSucc) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hρ := ihρ.comp hp; have hFa := ihFa.comp hp; have hFb := ihFb.comp hp
    have hD := hdh m hρ
    have h1 : Continuous fun _ : HubbardPathNoise Γ (m + 1) ↦ (1 : RMat Γ) := continuous_const
    have h1Fa := h1.sub hFa; have h1pFa := h1.add hFa; have h1Fb := h1.sub hFb
    have h1pFb := h1.add hFb; have hDFa := continuous_realDF.comp hFa
    have hDFb := continuous_realDF.comp hFb
    have hDT := continuous_matrix_of fun p q ↦ (continuous_entry q p).comp hD
    have hρT := continuous_matrix_of fun p q ↦ (continuous_entry q p).comp hρ
    simp_rw [hsucc]
    refine ⟨hρ.add (((((h1Fa.matrix_mul hD).matrix_mul h1pFb).sub ((hρ.matrix_mul hDT).matrix_mul
        hρ)).const_smul (1 / 2 : ℝ)).add ((((h1Fa.matrix_mul hDFb).matrix_mul hρ).sub
        ((hρ.matrix_mul hDFa).matrix_mul h1pFb)).const_smul c)),
      hFa.add (((((h1Fa.matrix_mul hD).matrix_mul hρT).sub ((hρ.matrix_mul hDT).matrix_mul
        h1pFa)).const_smul (1 / 2 : ℝ)).add ((((h1Fa.matrix_mul hDFb).matrix_mul h1pFa).sub
        ((hρ.matrix_mul hDFa).matrix_mul hρT)).const_smul c)),
      hFb.add (((((h1Fb.matrix_mul hDT).matrix_mul hρ).sub ((hρT.matrix_mul hD).matrix_mul
        h1pFb)).const_smul (1 / 2 : ℝ)).add ((((h1Fb.matrix_mul hDFa).matrix_mul h1pFb).sub
        ((hρT.matrix_mul hDFb).matrix_mul hρ)).const_smul c))⟩
end PrivateContinuityAndAlgebra

/-! ### Section 1: Path-Noise Hypercube Box & Girsanov-Transformed SDE Objects -/

section PathBoxAndMainSDE

/-- Closed bounded path-noise hypercube `[-R, R]^{3 k |\Gamma|}` on `HubbardPathNoise Γ k`. -/
def hubbardPathBox (Γ : Type*) (k : ℕ) (R : ℝ) : Set (HubbardPathNoise Γ k) :=
  {ω | ∀ (ℓ : Fin k) (j : Γ), |(ω ℓ).1 j| ≤ R ∧ |(ω ℓ).2.1 j| ≤ R ∧ |(ω ℓ).2.2 j| ≤ R}
theorem hubbardPathBox_def (Γ : Type*) (k : ℕ) (R : ℝ) : hubbardPathBox Γ k R =
    {ω | ∀ (ℓ : Fin k) (j : Γ), |(ω ℓ).1 j| ≤ R ∧ |(ω ℓ).2.1 j| ≤ R ∧ |(ω ℓ).2.2 j| ≤ R} := by
  unfold hubbardPathBox; rfl
@[simp] theorem mem_hubbardPathBox {Γ : Type*} {k : ℕ} {R : ℝ} {ω : HubbardPathNoise Γ k} :
    ω ∈ hubbardPathBox Γ k R ↔ ∀ (ℓ : Fin k) (j : Γ),
      |(ω ℓ).1 j| ≤ R ∧ |(ω ℓ).2.1 j| ≤ R ∧ |(ω ℓ).2.2 j| ≤ R := by rw [hubbardPathBox_def]; rfl

private def siteBox (Γ : Type*) (R : ℝ) : Set (Γ → ℝ) := Set.univ.pi fun _ : Γ ↦ Set.Icc (-R) R
private def stepBox (Γ : Type*) (R : ℝ) : Set (HubbardStepNoise Γ) :=
  siteBox Γ R ×ˢ (siteBox Γ R ×ˢ siteBox Γ R)
private lemma hubbardPathBox_eq_pi (Γ : Type*) (k : ℕ) (R : ℝ) :
    hubbardPathBox Γ k R = Set.univ.pi fun _ : Fin k ↦ stepBox Γ R := by
  ext ω; simp only [mem_hubbardPathBox, Set.mem_pi, Set.mem_univ, forall_true_left, stepBox,
    Set.mem_prod, siteBox, Set.mem_Icc, abs_le]
  exact ⟨fun h ℓ ↦ ⟨fun j ↦ (h ℓ j).1, fun j ↦ (h ℓ j).2.1, fun j ↦ (h ℓ j).2.2⟩,
    fun h ℓ j ↦ ⟨(h ℓ).1 j, (h ℓ).2.1 j, (h ℓ).2.2 j⟩⟩

/-- Compactness of `hubbardPathBox Γ k R`. -/
theorem isCompact_hubbardPathBox (Γ : Type*) (k : ℕ) (R : ℝ) :
    IsCompact (hubbardPathBox Γ k R) := by
  rw [hubbardPathBox_eq_pi]
  have hs : IsCompact (siteBox Γ R) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact isCompact_univ_pi fun _ ↦ hs.prod (hs.prod hs)

/-- Measurability of `hubbardPathBox Γ k R`. -/
theorem measurableSet_hubbardPathBox (Γ : Type*) [Countable Γ] (k : ℕ) (R : ℝ) :
    MeasurableSet (hubbardPathBox Γ k R) := by
  rw [hubbardPathBox_eq_pi]
  have hs : MeasurableSet (siteBox Γ R) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  exact MeasurableSet.univ_pi fun _ ↦ hs.prod (hs.prod hs)

/-- Strict positivity of `hubbardQMCMeasure Γ k (hubbardPathBox Γ k R)` for every `R > 0`. -/
theorem hubbardQMCMeasure_pathBox_pos (Γ : Type*) [Fintype Γ] (k : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < hubbardQMCMeasure Γ k (hubbardPathBox Γ k R) := by
  have h1d : 0 < gaussianReal 0 1 (Set.Icc (-R) R) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      withDensity_apply _ measurableSet_Icc]
    have hlow : ∫⁻ _ in Set.Icc (-R) R, ENNReal.ofReal (gaussianPDFReal 0 1 R) ∂volume ≤
        ∫⁻ x in Set.Icc (-R) R, ENNReal.ofReal (gaussianPDFReal 0 1 x) ∂volume := by
      refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      simp only [gaussianPDFReal_def, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hx2 : x ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
      exact div_le_div_of_nonneg_right (neg_le_neg hx2) (by norm_num : (0 : ℝ) < 2 * (1 : ℝ≥0)).le
    have hpos1 := ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 R one_ne_zero)
    have hpos2 : 0 < volume (Set.Icc (-R) R) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le ((setLIntegral_const _ _).symm ▸ ENNReal.mul_pos hpos1.ne' hpos2.ne') hlow
  have hsite : 0 < siteGaussianMeasure Γ (siteBox Γ R) := by
    change 0 < (Measure.pi fun _ : Γ ↦ gaussianReal 0 1) (Set.univ.pi fun _ : Γ ↦ Set.Icc (-R) R)
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]; exact fun _ _ ↦ h1d.ne'
  have hstep : 0 < hubbardStepMeasure Γ (stepBox Γ R) := by
    change 0 < ((siteGaussianMeasure Γ).prod ((siteGaussianMeasure Γ).prod
      (siteGaussianMeasure Γ))) (siteBox Γ R ×ˢ (siteBox Γ R ×ˢ siteBox Γ R))
    rw [Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_pos hsite.ne' (ENNReal.mul_pos hsite.ne' hsite.ne').ne'
  rw [hubbardPathBox_eq_pi]
  change 0 < (Measure.pi fun _ : Fin k ↦ hubbardStepMeasure Γ) _
  rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]; exact fun _ _ ↦ hstep.ne'

section MainSDEObjects
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Multi-step Brownian increment matrix scaled from unit Gaussian noise `st : HubbardStepNoise Γ`.
-/
def mainStepDB (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dt : ℝ) (st : HubbardStepNoise Γ) : CMat Γ :=
  dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (fun j ↦ ((Real.sqrt dt * st.1 j : ℝ) : ℂ))
    (fun j ↦ ((Real.sqrt dt * st.2.1 j : ℝ) : ℂ)) (fun j ↦ ((Real.sqrt dt * st.2.2 j : ℝ) : ℂ))
@[simp] theorem mainStepDB_apply (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dt : ℝ) (st : HubbardStepNoise Γ) :
    mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st = dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
      (fun j ↦ ((Real.sqrt dt * st.1 j : ℝ) : ℂ)) (fun j ↦ ((Real.sqrt dt * st.2.1 j : ℝ) : ℂ))
      (fun j ↦ ((Real.sqrt dt * st.2.2 j : ℝ) : ℂ)) := by unfold mainStepDB; rfl
theorem mainStepDB_def (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dt : ℝ) : mainStepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
    dt = fun st ↦ dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (fun j ↦ ((Real.sqrt dt * st.1 j : ℝ) : ℂ))
      (fun j ↦ ((Real.sqrt dt * st.2.1 j : ℝ) : ℂ))
      (fun j ↦ ((Real.sqrt dt * st.2.2 j : ℝ) : ℂ)) :=
  funext (mainStepDB_apply ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt)

/-- Discrete-time Girsanov-transformed SDE trajectory starting from `0` with `√dt`-scaled noise. -/
def mainSDETraj (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ}
    (ω : HubbardPathNoise Γ k) (m : ℕ) : CMat Γ :=
  mainEulerSeq ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
    (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).1 j : ℝ) : ℂ) else 0)
    (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.1 j : ℝ) : ℂ) else 0)
    (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.2 j : ℝ) : ℂ) else 0) m
@[simp] theorem mainSDETraj_apply (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) (m : ℕ) :
    mainSDETraj ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω m = mainEulerSeq ε μ r s u dt sqrtU ν₁ ν₂
      ν₃ ε₁ ε₂ ε₃ (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).1 j : ℝ) : ℂ) else 0)
      (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.1 j : ℝ) : ℂ) else 0)
      (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.2 j : ℝ) : ℂ) else 0) m := by
  unfold mainSDETraj; rfl
theorem mainSDETraj_def (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ)
    {k : ℕ} (ω : HubbardPathNoise Γ k) : mainSDETraj ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω =
      fun m ↦ mainEulerSeq ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
        (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).1 j : ℝ) : ℂ) else 0)
        (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.1 j : ℝ) : ℂ) else 0)
        (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.2 j : ℝ) : ℂ) else 0) m :=
  funext (mainSDETraj_apply ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω)

/-- Boltzmann path weight `exp(- ∑ ℓ, dt * W(G_ℓ))` along `mainSDETraj`. -/
def mainBoltzmannWeight (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ)
    {k : ℕ} (ω : HubbardPathNoise Γ k) : ℂ := Complex.exp (-∑ ℓ : Fin k, (dt : ℂ) *
  energyW ε μ r s u (mainSDETraj ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω ℓ.1))
@[simp] theorem mainBoltzmannWeight_apply (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    mainBoltzmannWeight ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω = Complex.exp (-∑ ℓ : Fin k,
      (dt : ℂ) * energyW ε μ r s u (mainSDETraj ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω ℓ.1)) :=
  by unfold mainBoltzmannWeight; rfl
theorem mainBoltzmannWeight_def (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ)
    {k : ℕ} : mainBoltzmannWeight (Γ := Γ) (k := k) ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ = fun ω ↦
      Complex.exp (-∑ ℓ : Fin k, (dt : ℂ) *
        energyW ε μ r s u (mainSDETraj ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω ℓ.1)) :=
  funext (mainBoltzmannWeight_apply ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃)

/-- Skew-symmetry `(mainSDETraj ... ω m)ᵀ = -mainSDETraj ... ω m` at every discrete step. -/
theorem mainSDETraj_transpose (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    ∀ m, (mainSDETraj ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω m)ᵀ =
      -mainSDETraj ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω m
  | 0 => by change (0 : CMat Γ)ᵀ = -0; simp
  | m + 1 => by
    refine sdeStep_transpose (mainSDETraj_transpose ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω m) ?_
    rw [mainIncrementK_eq]
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_smul, h0Matrix_transpose, DG_transpose, dBMatrix_transpose]
    simp only [smul_neg]; abel

/-- Continuity of `mainSDETraj` in the noise path `ω` at every discrete step `m`. -/
theorem continuous_mainSDETraj (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (k m : ℕ) : Continuous (fun ω : HubbardPathNoise Γ k ↦
      mainSDETraj ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω m) := by
  induction m with
  | zero => simp only [mainSDETraj_apply, mainEulerSeq_zero_eq]; exact continuous_const
  | succ m ih =>
    simp_rw [mainSDETraj_apply, mainEulerSeq_succ_eq, mainEulerStep_eq,
      mainSDEIncrement_def, mainIncrementK_eq]
    obtain ⟨hx, hy, hz⟩ := continuous_stepNoise_cpx (Γ := Γ) (k := k) dt m
    have hc0 : Continuous fun _ : HubbardPathNoise Γ k ↦ -(dt : ℂ) • h0Matrix ε μ r s :=
      continuous_const
    have hI : Continuous fun _ : HubbardPathNoise Γ k ↦ Complex.I • (1 : CMat Γ) := continuous_const
    have hK := (hc0.add ((continuous_chanG ih ε₁ ε₂ ε₃).1.const_smul ((u * dt / 2 : ℝ) : ℂ))).sub
      ((continuous_dBMatrix_of ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ hx hy hz).const_smul sqrtU)
    exact ih.add ((((ih.sub hI).matrix_mul hK).matrix_mul (ih.add hI)).const_smul (1 / 2 : ℂ))

/-- Continuity of `mainBoltzmannWeight` in the noise path `ω`. -/
theorem continuous_mainBoltzmannWeight (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (k : ℕ) :
    Continuous (mainBoltzmannWeight (Γ := Γ) (k := k) ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃) :=
  Complex.continuous_exp.comp (continuous_finsetSum _ fun ℓ _ ↦ continuous_const.mul
    ((continuous_energyW ε μ r s u).comp
      (continuous_mainSDETraj ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ k ℓ.1))).neg

/-- Measurability of `mainBoltzmannWeight` on `HubbardPathNoise Γ k`. -/
theorem measurable_mainBoltzmannWeight (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (k : ℕ) :
    Measurable (mainBoltzmannWeight (Γ := Γ) (k := k) ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃) :=
  (continuous_mainBoltzmannWeight ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ k).measurable

/-- Adapted real block-matrix state prefix along the first `m` noise steps of the Girsanov SDE.
-/
def mainRealBlocksPrefix (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) :
    (m : ℕ) → HubbardPathNoise Γ m → RealBlocks Γ
  | 0, _ => ⟨0, 0, 0⟩
  | m + 1, pref => realEulerStep ε μ r s u w₁ w₂ εu dt
      (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).1 j)
      (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).2.1 j)
      (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (fun i ↦ pref i.castSucc))
@[simp] theorem mainRealBlocksPrefix_zero (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (pref : HubbardPathNoise Γ 0) :
    mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt 0 pref = ⟨0, 0, 0⟩ := by rw [mainRealBlocksPrefix]
@[simp] theorem mainRealBlocksPrefix_succ (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (m : ℕ) (pref : HubbardPathNoise Γ (m + 1)) :
    mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt (m + 1) pref = realEulerStep ε μ r s u w₁ w₂ εu dt
      (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).1 j)
      (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).2.1 j)
      (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (fun i ↦ pref i.castSucc)) := by
  rw [mainRealBlocksPrefix]
theorem mainRealBlocksPrefix_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) :
    (∀ pref, mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt 0 pref = ⟨0, 0, 0⟩) ∧
    (∀ (m : ℕ) (pref : HubbardPathNoise Γ (m + 1)),
      mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt (m + 1) pref =
        realEulerStep ε μ r s u w₁ w₂ εu dt (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).1 j)
          (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).2.1 j)
          (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (fun i ↦ pref i.castSucc))) :=
  ⟨mainRealBlocksPrefix_zero _ _ _ _ _ _ _ _ _, mainRealBlocksPrefix_succ _ _ _ _ _ _ _ _ _⟩

/-- `mainRealBlocksPrefix` agrees with `realEulerSeq` on causal path prefixes `pathPrefix ω m hm`.
-/
theorem mainRealBlocksPrefix_eq_realEulerSeq (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    {k : ℕ} (ω : HubbardPathNoise Γ k) : ∀ (m : ℕ) (hm : m ≤ k),
      mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (pathPrefix ω m hm) =
        realEulerSeq ε μ r s u w₁ w₂ εu dt
          (fun n j ↦ if h : n < k then Real.sqrt dt * (ω ⟨n, h⟩).1 j else 0)
          (fun n j ↦ if h : n < k then Real.sqrt dt * (ω ⟨n, h⟩).2.1 j else 0) m
  | 0, _ => by rw [mainRealBlocksPrefix_zero]; rfl
  | m + 1, hm => by
    rw [mainRealBlocksPrefix_succ, show (fun i : Fin m ↦ pathPrefix ω (m + 1) hm i.castSucc) =
        pathPrefix ω m (Nat.le_of_succ_le hm) from funext fun i ↦ by simp,
      mainRealBlocksPrefix_eq_realEulerSeq ε μ r s u w₁ w₂ εu dt ω m (Nat.le_of_succ_le hm)]
    change realEulerStep _ _ _ _ _ _ _ _ _ _ _ _ = realEulerStep _ _ _ _ _ _ _ _ _ _ _ _
    simp only [Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm, ↓reduceDIte, pathPrefix_apply,
      Fin.val_last]

/-- Entrywise continuity of `mainRealBlocksPrefix` on `HubbardPathNoise Γ m`. -/
theorem continuous_realBlocks_prefix (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (m : ℕ) :
    (∀ p q : SpinSite Γ, Continuous fun pref : HubbardPathNoise Γ m ↦
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).rho p q) ∧
    (∀ p q : SpinSite Γ, Continuous fun pref : HubbardPathNoise Γ m ↦
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).fa p q) ∧
    (∀ p q : SpinSite Γ, Continuous fun pref : HubbardPathNoise Γ m ↦
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).fb p q) := by
  have hm := continuous_realPrefix_gen (u * dt / 4) (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt)
    (fun n pref ↦ realDh ε μ r s u w₁ w₂ εu dt (fun j ↦ Real.sqrt dt * (pref (Fin.last n)).1 j)
      (fun j ↦ Real.sqrt dt * (pref (Fin.last n)).2.1 j))
    (mainRealBlocksPrefix_zero _ _ _ _ _ _ _ _ _)
    (fun n pref ↦ by simp only [mainRealBlocksPrefix_succ, realEulerStep_eq, realStepRho_def,
      realStepFa_def, realStepFb_def])
    (fun n {ρ} hρ ↦ by
      have hdx := continuous_diag_stepNoise dt n (fun s : HubbardStepNoise Γ ↦ s.1) continuous_fst
      have hdy := continuous_diag_stepNoise dt n (fun s : HubbardStepNoise Γ ↦ s.2.1)
        (continuous_fst.comp continuous_snd)
      have hsb := continuous_spinDiagExtract hρ
      have hc0 : Continuous fun _ : HubbardPathNoise Γ (n + 1) ↦ -(dt • h0UpperReal ε μ r s) :=
        continuous_const
      simp_rw [realDh_def, realDRho_def]
      exact (hc0.add ((continuous_ofSpinBlocks (hsb .down .down).neg (hsb .down .up)
        (hsb .up .down) (hsb .up .up).neg).const_smul (u * dt / 2))).sub
        ((continuous_ofSpinBlocks (hdx.const_smul (Real.sqrt w₁)) (hdy.const_smul (Real.sqrt w₂))
          (hdy.const_smul (εu * Real.sqrt w₂))
          (hdx.const_smul (-(εu * Real.sqrt w₁)))).const_smul (Real.sqrt |u|))) m
  exact ⟨fun p q ↦ (continuous_entry p q).comp hm.1, fun p q ↦ (continuous_entry p q).comp hm.2.1,
    fun p q ↦ (continuous_entry p q).comp hm.2.2⟩

/-- Entrywise measurability of `mainRealBlocksPrefix` on `HubbardPathNoise Γ m`. -/
theorem measurable_realBlocks_prefix (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (m : ℕ) :
    (∀ p q : SpinSite Γ, Measurable fun pref : HubbardPathNoise Γ m ↦
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).rho p q) ∧
    (∀ p q : SpinSite Γ, Measurable fun pref : HubbardPathNoise Γ m ↦
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).fa p q) ∧
    (∀ p q : SpinSite Γ, Measurable fun pref : HubbardPathNoise Γ m ↦
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).fb p q) :=
  let h := continuous_realBlocks_prefix ε μ r s u w₁ w₂ εu dt m
  ⟨fun p q ↦ (h.1 p q).measurable, fun p q ↦ (h.2.1 p q).measurable,
   fun p q ↦ (h.2.2 p q).measurable⟩
end MainSDEObjects
end PathBoxAndMainSDE

/-! ### Section 2: Untransformed Discrete SDE Trajectories (4|Γ| and Real 2|Γ|) -/

section UntransformedSDE

section UntransformedComplex
variable {Γ : Type*} [DecidableEq Γ]

/-- Skew-symmetry `(D1G ε₁ G)ᵀ = -D1G ε₁ G`. -/
theorem D1G_transpose (ε₁ : ℂ) (G : CMat Γ) : (D1G ε₁ G)ᵀ = -D1G ε₁ G := by
  rw [D1G_eq]; ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
    by_cases h : i = j <;> simp [diagExtract_apply, h, eq_comm]

/-- Skew-symmetry `(D2G ε₂ G)ᵀ = -D2G ε₂ G`. -/
theorem D2G_transpose (ε₂ : ℂ) (G : CMat Γ) : (D2G ε₂ G)ᵀ = -D2G ε₂ G := by
  rw [D2G_eq]; ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
    by_cases h : i = j <;> simp [diagExtract_apply, h, eq_comm]

/-- Skew-symmetry `(D3G ε₃ G)ᵀ = -D3G ε₃ G`. -/
theorem D3G_transpose (ε₃ : ℂ) (G : CMat Γ) : (D3G ε₃ G)ᵀ = -D3G ε₃ G := by
  rw [D3G_eq]; ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
    by_cases h : i = j <;> simp [diagExtract_apply, h, eq_comm]

variable [Fintype Γ]

/-- Combined untransformed complex increment `K` with weights `(w₁, w₂, w₃)` and signs
`(ε₁, ε₂, ε₃)`. -/
def untransformedIncrementK (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) (Gt : CMat Γ) : CMat Γ :=
  -(dt : ℂ) • h0Matrix ε μ r s + ((u * dt / 2 : ℝ) : ℂ) • ((w₁ : ℂ) • D1G ε₁ Gt +
    (w₂ : ℂ) • D2G ε₂ Gt + (w₃ : ℂ) • D3G ε₃ Gt) - sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz
@[simp] theorem untransformedIncrementK_apply (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) (Gt : CMat Γ) :
    untransformedIncrementK ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz Gt =
      -(dt : ℂ) • h0Matrix ε μ r s + ((u * dt / 2 : ℝ) : ℂ) • ((w₁ : ℂ) • D1G ε₁ Gt +
        (w₂ : ℂ) • D2G ε₂ Gt + (w₃ : ℂ) • D3G ε₃ Gt) -
        sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz := by unfold untransformedIncrementK; rfl
theorem untransformedIncrementK_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) :
    untransformedIncrementK ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz = fun Gt ↦
      -(dt : ℂ) • h0Matrix ε μ r s + ((u * dt / 2 : ℝ) : ℂ) • ((w₁ : ℂ) • D1G ε₁ Gt +
        (w₂ : ℂ) • D2G ε₂ Gt + (w₃ : ℂ) • D3G ε₃ Gt) -
        sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz :=
  funext (untransformedIncrementK_apply ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz)

/-- One Euler step of the untransformed complex Majorana SDE. -/
def untransformedEulerStep (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) (Gt : CMat Γ) : CMat Γ :=
  Gt + mainSDEIncrement Gt
    (untransformedIncrementK ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz Gt)
@[simp] theorem untransformedEulerStep_apply (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) (Gt : CMat Γ) :
    untransformedEulerStep ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz Gt =
      Gt + mainSDEIncrement Gt (untransformedIncrementK ε μ r s u w₁ w₂ w₃ dt sqrtU
        ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz Gt) := by unfold untransformedEulerStep; rfl
theorem untransformedEulerStep_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) :
    untransformedEulerStep ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz = fun Gt ↦
      Gt + mainSDEIncrement Gt (untransformedIncrementK ε μ r s u w₁ w₂ w₃ dt sqrtU
        ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz Gt) :=
  funext (untransformedEulerStep_apply ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz)

/-- Discrete Euler sequence of the untransformed complex Majorana SDE starting from `0`. -/
def untransformedEulerSeq (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : ℕ → Γ → ℂ) : ℕ → CMat Γ
  | 0 => 0
  | m + 1 => untransformedEulerStep ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (dx m) (dy m)
      (dz m) (untransformedEulerSeq ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz m)
@[simp] theorem untransformedEulerSeq_zero (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : ℕ → Γ → ℂ) :
    untransformedEulerSeq ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz 0 = 0 := by
  rw [untransformedEulerSeq]
@[simp] theorem untransformedEulerSeq_succ (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : ℕ → Γ → ℂ) (m : ℕ) :
    untransformedEulerSeq ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz (m + 1) =
      untransformedEulerStep ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (dx m) (dy m) (dz m)
        (untransformedEulerSeq ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz m) := by
  rw [untransformedEulerSeq]
theorem untransformedEulerSeq_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : ℕ → Γ → ℂ) :
    untransformedEulerSeq ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz 0 = 0 ∧
    (∀ m, untransformedEulerSeq ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz (m + 1) =
      untransformedEulerStep ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (dx m) (dy m) (dz m)
        (untransformedEulerSeq ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz m)) :=
  ⟨by simp, by simp⟩

/-- Discrete-time untransformed SDE trajectory starting from `0` with `√dt`-scaled noise. -/
def untransformedSDETraj (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) (m : ℕ) : CMat Γ :=
  untransformedEulerSeq ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
    (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).1 j : ℝ) : ℂ) else 0)
    (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.1 j : ℝ) : ℂ) else 0)
    (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.2 j : ℝ) : ℂ) else 0) m
@[simp] theorem untransformedSDETraj_apply (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) (m : ℕ) :
    untransformedSDETraj ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω m =
      untransformedEulerSeq ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
        (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).1 j : ℝ) : ℂ) else 0)
        (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.1 j : ℝ) : ℂ) else 0)
        (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.2 j : ℝ) : ℂ) else 0) m := by
  unfold untransformedSDETraj; rfl
theorem untransformedSDETraj_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    untransformedSDETraj ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω =
      fun m ↦ untransformedEulerSeq ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
        (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).1 j : ℝ) : ℂ) else 0)
        (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.1 j : ℝ) : ℂ) else 0)
        (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.2 j : ℝ) : ℂ) else 0) m :=
  funext (untransformedSDETraj_apply ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω)

/-- Explicitly causal recursive `4|Γ| × 4|Γ|` untransformed SDE state along an `m`-step prefix. -/
def untransformedSDEPrefix (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) : (m : ℕ) → HubbardPathNoise Γ m → CMat Γ
  | 0, _ => 0
  | m + 1, pref => untransformedEulerStep ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
      (fun j ↦ ((Real.sqrt dt * (pref (Fin.last m)).1 j : ℝ) : ℂ))
      (fun j ↦ ((Real.sqrt dt * (pref (Fin.last m)).2.1 j : ℝ) : ℂ))
      (fun j ↦ ((Real.sqrt dt * (pref (Fin.last m)).2.2 j : ℝ) : ℂ))
      (untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
        m (fun i ↦ pref i.castSucc))
@[simp] theorem untransformedSDEPrefix_zero (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (pref : HubbardPathNoise Γ 0) :
    untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 0 pref = 0 := by
  rw [untransformedSDEPrefix]
@[simp] theorem untransformedSDEPrefix_succ (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (m : ℕ) (pref : HubbardPathNoise Γ (m + 1)) :
    untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (m + 1) pref =
      untransformedEulerStep ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
        (fun j ↦ ((Real.sqrt dt * (pref (Fin.last m)).1 j : ℝ) : ℂ))
        (fun j ↦ ((Real.sqrt dt * (pref (Fin.last m)).2.1 j : ℝ) : ℂ))
        (fun j ↦ ((Real.sqrt dt * (pref (Fin.last m)).2.2 j : ℝ) : ℂ))
        (untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m
          (fun i ↦ pref i.castSucc)) := by rw [untransformedSDEPrefix]
theorem untransformedSDEPrefix_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) :
    (∀ pref, untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 0 pref = 0) ∧
    (∀ (m : ℕ) (pref : HubbardPathNoise Γ (m + 1)),
      untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (m + 1) pref =
        untransformedEulerStep ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
          (fun j ↦ ((Real.sqrt dt * (pref (Fin.last m)).1 j : ℝ) : ℂ))
          (fun j ↦ ((Real.sqrt dt * (pref (Fin.last m)).2.1 j : ℝ) : ℂ))
          (fun j ↦ ((Real.sqrt dt * (pref (Fin.last m)).2.2 j : ℝ) : ℂ))
          (untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m
            (fun i ↦ pref i.castSucc))) :=
  ⟨by simp, by simp⟩

/-- `untransformedSDEPrefix` coincides with `untransformedSDETraj` on causal prefixes. -/
theorem untransformedSDEPrefix_eq_untransformedSDETraj (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    ∀ (m : ℕ) (hm : m ≤ k),
      untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m (pathPrefix ω m hm) =
        untransformedSDETraj ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω m
  | 0, _ => by simp
  | m + 1, hm => by
    rw [untransformedSDEPrefix_succ, show (fun i : Fin m ↦ pathPrefix ω (m + 1) hm i.castSucc) =
        pathPrefix ω m (Nat.le_of_succ_le hm) from funext fun i ↦ by simp,
      untransformedSDEPrefix_eq_untransformedSDETraj ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
        ω m (Nat.le_of_succ_le hm),
      untransformedSDETraj_apply (m := m + 1), untransformedEulerSeq_succ,
      untransformedSDETraj_apply (m := m)]
    simp [Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm]

private lemma untransformedIncrementK_transpose (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) (Gt : CMat Γ) :
    (untransformedIncrementK ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz Gt)ᵀ =
      -untransformedIncrementK ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz Gt := by
  rw [untransformedIncrementK_apply, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul,
    h0Matrix_transpose, D1G_transpose, D2G_transpose, D3G_transpose, dBMatrix_transpose]
  simp only [smul_neg, smul_add]; abel

/-- Skew-symmetry `(untransformedSDETraj ... ω m)ᵀ = -untransformedSDETraj ... ω m` at every
step. -/
theorem untransformedSDETraj_transpose (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    ∀ m, (untransformedSDETraj ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω m)ᵀ =
      -untransformedSDETraj ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω m
  | 0 => by simp
  | m + 1 => by
    have ih := untransformedSDETraj_transpose ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω m
    rw [untransformedSDETraj_apply, untransformedEulerSeq_succ, untransformedEulerStep_apply,
      ← untransformedSDETraj_apply]
    exact sdeStep_transpose ih (untransformedIncrementK_transpose ..)

/-- Continuity of `untransformedSDEPrefix` on `HubbardPathNoise Γ m`. -/
theorem continuous_untransformedSDEPrefix (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) : ∀ m : ℕ, Continuous
      (untransformedSDEPrefix (Γ := Γ) ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m)
  | 0 => by
    rw [show untransformedSDEPrefix (Γ := Γ) ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 0 =
      fun _ ↦ 0 from funext
        (untransformedSDEPrefix_zero ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃)]
    exact continuous_const
  | m + 1 => by
    have ih := continuous_untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m
    have hp : Continuous (fun p : HubbardPathNoise Γ (m + 1) ↦ fun i : Fin m ↦ p i.castSucc) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hG := ih.comp hp
    have hc (sel : HubbardStepNoise Γ → Γ → ℝ) (hs : Continuous sel) (j : Γ) :
        Continuous fun pref : HubbardPathNoise Γ (m + 1) ↦
          ((Real.sqrt dt * sel (pref (Fin.last m)) j : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_apply j).comp (hs.comp (continuous_apply (Fin.last m)))))
    have hc0 : Continuous fun _ : HubbardPathNoise Γ (m + 1) ↦ -(dt : ℂ) • h0Matrix ε μ r s :=
      continuous_const
    have hI : Continuous fun _ : HubbardPathNoise Γ (m + 1) ↦ Complex.I • (1 : CMat Γ) :=
      continuous_const
    obtain ⟨_, h1, h2, h3⟩ := continuous_chanG hG ε₁ ε₂ ε₃
    have hD := ((h1.const_smul (w₁ : ℂ)).add (h2.const_smul (w₂ : ℂ))).add (h3.const_smul (w₃ : ℂ))
    have hK := (hc0.add (hD.const_smul ((u * dt / 2 : ℝ) : ℂ))).sub
      ((continuous_dBMatrix_of ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (hc (·.1) continuous_fst)
        (hc (·.2.1) (continuous_fst.comp continuous_snd))
        (hc (·.2.2) (continuous_snd.comp continuous_snd))).const_smul sqrtU)
    simp_rw [funext (untransformedSDEPrefix_succ ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m),
      untransformedEulerStep_apply, mainSDEIncrement_def, untransformedIncrementK_apply]
    exact hG.add ((((hG.sub hI).matrix_mul hK).matrix_mul (hG.add hI)).const_smul (1 / 2 : ℂ))

/-- Entrywise measurability of `untransformedSDEPrefix` on `HubbardPathNoise Γ m`. -/
theorem measurable_untransformedSDEPrefix (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ)
    (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (m : ℕ) (p q : MajoranaIdx Γ) :
    Measurable (fun pref : HubbardPathNoise Γ m ↦
      untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m pref p q) :=
  ((continuous_entry p q).comp
    (continuous_untransformedSDEPrefix ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m)).measurable
end UntransformedComplex

section UntransformedReal
variable {Γ : Type*} [DecidableEq Γ]

/-- Untransformed `2|Γ| × 2|Γ|` real density drift matrix matching `w₁ • D1G + w₂ • D2G`. -/
def untransformedRealDRho (w₁ w₂ εu : ℝ) (ρ : RMat Γ) : RMat Γ := ofSpinBlocks
  (-(w₁ * εu) • diagExtract (spinBlock ρ .up .up) - w₂ • diagExtract (spinBlock ρ .down .down))
  (w₁ • diagExtract (spinBlock ρ .down .up) - (w₂ * εu) • diagExtract (spinBlock ρ .up .down))
  (w₁ • diagExtract (spinBlock ρ .up .down) - (w₂ * εu) • diagExtract (spinBlock ρ .down .up))
  (-(w₁ * εu) • diagExtract (spinBlock ρ .down .down) - w₂ • diagExtract (spinBlock ρ .up .up))
@[simp] theorem untransformedRealDRho_apply (w₁ w₂ εu : ℝ) (ρ : RMat Γ) :
    untransformedRealDRho w₁ w₂ εu ρ = ofSpinBlocks
      (-(w₁ * εu) • diagExtract (spinBlock ρ .up .up) - w₂ • diagExtract (spinBlock ρ .down .down))
      (w₁ • diagExtract (spinBlock ρ .down .up) - (w₂ * εu) • diagExtract (spinBlock ρ .up .down))
      (w₁ • diagExtract (spinBlock ρ .up .down) - (w₂ * εu) • diagExtract (spinBlock ρ .down .up))
      (-(w₁ * εu) • diagExtract (spinBlock ρ .down .down) -
        w₂ • diagExtract (spinBlock ρ .up .up)) := by unfold untransformedRealDRho; rfl
theorem untransformedRealDRho_def (w₁ w₂ εu : ℝ) : untransformedRealDRho (Γ := Γ) w₁ w₂ εu =
    fun ρ ↦ ofSpinBlocks
      (-(w₁ * εu) • diagExtract (spinBlock ρ .up .up) - w₂ • diagExtract (spinBlock ρ .down .down))
      (w₁ • diagExtract (spinBlock ρ .down .up) - (w₂ * εu) • diagExtract (spinBlock ρ .up .down))
      (w₁ • diagExtract (spinBlock ρ .up .down) - (w₂ * εu) • diagExtract (spinBlock ρ .down .up))
      (-(w₁ * εu) • diagExtract (spinBlock ρ .down .down) -
        w₂ • diagExtract (spinBlock ρ .up .up)) := funext (untransformedRealDRho_apply w₁ w₂ εu)

/-- Untransformed real `2|Γ| × 2|Γ|` increment `dh` for `w₃ = 0, ε₁ = ε₂ = εu`. -/
def untransformedRealDh (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (dx dy : Γ → ℝ)
    (ρ : RMat Γ) : RMat Γ :=
  -(dt • h0UpperReal ε μ r s) + ((u * dt / 2) • untransformedRealDRho w₁ w₂ εu ρ) -
    Real.sqrt |u| • ofSpinBlocks (Real.sqrt w₁ • Matrix.diagonal dx)
      (Real.sqrt w₂ • Matrix.diagonal dy) ((εu * Real.sqrt w₂) • Matrix.diagonal dy)
      ((-(εu * Real.sqrt w₁)) • Matrix.diagonal dx)
@[simp] theorem untransformedRealDh_apply (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (dx dy : Γ → ℝ) (ρ : RMat Γ) : untransformedRealDh ε μ r s u w₁ w₂ εu dt dx dy ρ =
      -(dt • h0UpperReal ε μ r s) + ((u * dt / 2) • untransformedRealDRho w₁ w₂ εu ρ) -
        Real.sqrt |u| • ofSpinBlocks (Real.sqrt w₁ • Matrix.diagonal dx)
          (Real.sqrt w₂ • Matrix.diagonal dy) ((εu * Real.sqrt w₂) • Matrix.diagonal dy)
          ((-(εu * Real.sqrt w₁)) • Matrix.diagonal dx) := by unfold untransformedRealDh; rfl
theorem untransformedRealDh_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (dx dy : Γ → ℝ) :
    untransformedRealDh ε μ r s u w₁ w₂ εu dt dx dy = fun ρ ↦
      -(dt • h0UpperReal ε μ r s) + ((u * dt / 2) • untransformedRealDRho w₁ w₂ εu ρ) -
        Real.sqrt |u| • ofSpinBlocks (Real.sqrt w₁ • Matrix.diagonal dx)
          (Real.sqrt w₂ • Matrix.diagonal dy) ((εu * Real.sqrt w₂) • Matrix.diagonal dy)
          ((-(εu * Real.sqrt w₁)) • Matrix.diagonal dx) :=
  funext (untransformedRealDh_apply ε μ r s u w₁ w₂ εu dt dx dy)

private lemma D1G_w1_w2_realPack (w₁ w₂ εu : ℝ) (ρ Fa Fb : RMat Γ) :
    (w₁ : ℂ) • D1G (εu : ℂ) (realPack ρ Fa Fb) + (w₂ : ℂ) • D2G (εu : ℂ) (realPack ρ Fa Fb) =
      realPack (untransformedRealDRho w₁ w₂ εu ρ) ((w₁ + w₂) • realDF Fb)
        ((w₁ + w₂) • realDF Fa) := by
  rw [D1G_eq, D2G_eq]; ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;> by_cases hij : i = j <;>
    simp [realPack_def, untransformedRealDRho_apply, realDF_def, diagExtract_apply, hij,
      eq_comm] <;> ring

variable [Fintype Γ]

/-- Untransformed real `2|Γ| × 2|Γ|` density increment `dρ` with `(w₁ + w₂)` drift scaling. -/
def untransformedRealStepRho (u w₁ w₂ dt : ℝ) (dh ρ Fa Fb : RMat Γ) : RMat Γ :=
  (1 / 2 : ℝ) • ((1 - Fa) * dh * (1 + Fb) - ρ * dhᵀ * ρ) +
    (u * (w₁ + w₂) * dt / 4) • ((1 - Fa) * realDF Fb * ρ - ρ * realDF Fa * (1 + Fb))
@[simp] theorem untransformedRealStepRho_apply (u w₁ w₂ dt : ℝ) (dh ρ Fa Fb : RMat Γ) :
    untransformedRealStepRho u w₁ w₂ dt dh ρ Fa Fb = (1 / 2 : ℝ) • ((1 - Fa) * dh * (1 + Fb) -
      ρ * dhᵀ * ρ) + (u * (w₁ + w₂) * dt / 4) • ((1 - Fa) * realDF Fb * ρ -
        ρ * realDF Fa * (1 + Fb)) := by unfold untransformedRealStepRho; rfl
theorem untransformedRealStepRho_def (u w₁ w₂ dt : ℝ) :
    untransformedRealStepRho (Γ := Γ) u w₁ w₂ dt = fun dh ρ Fa Fb ↦ (1 / 2 : ℝ) • ((1 - Fa) *
      dh * (1 + Fb) - ρ * dhᵀ * ρ) + (u * (w₁ + w₂) * dt / 4) • ((1 - Fa) * realDF Fb * ρ -
        ρ * realDF Fa * (1 + Fb)) := by unfold untransformedRealStepRho; rfl

/-- Untransformed real `2|Γ| × 2|Γ|` Majorana-`a` increment `dF^a` with `(w₁ + w₂)` scaling. -/
def untransformedRealStepFa (u w₁ w₂ dt : ℝ) (dh ρ Fa Fb : RMat Γ) : RMat Γ :=
  (1 / 2 : ℝ) • ((1 - Fa) * dh * ρᵀ - ρ * dhᵀ * (1 + Fa)) +
    (u * (w₁ + w₂) * dt / 4) • ((1 - Fa) * realDF Fb * (1 + Fa) - ρ * realDF Fa * ρᵀ)
@[simp] theorem untransformedRealStepFa_apply (u w₁ w₂ dt : ℝ) (dh ρ Fa Fb : RMat Γ) :
    untransformedRealStepFa u w₁ w₂ dt dh ρ Fa Fb = (1 / 2 : ℝ) • ((1 - Fa) * dh * ρᵀ -
      ρ * dhᵀ * (1 + Fa)) + (u * (w₁ + w₂) * dt / 4) • ((1 - Fa) * realDF Fb * (1 + Fa) -
        ρ * realDF Fa * ρᵀ) := by unfold untransformedRealStepFa; rfl
theorem untransformedRealStepFa_def (u w₁ w₂ dt : ℝ) :
    untransformedRealStepFa (Γ := Γ) u w₁ w₂ dt = fun dh ρ Fa Fb ↦ (1 / 2 : ℝ) • ((1 - Fa) *
      dh * ρᵀ - ρ * dhᵀ * (1 + Fa)) + (u * (w₁ + w₂) * dt / 4) •
        ((1 - Fa) * realDF Fb * (1 + Fa) - ρ * realDF Fa * ρᵀ) := by
  unfold untransformedRealStepFa; rfl

/-- Untransformed real `2|Γ| × 2|Γ|` Majorana-`b` increment `dF^b` with `(w₁ + w₂)` scaling. -/
def untransformedRealStepFb (u w₁ w₂ dt : ℝ) (dh ρ Fa Fb : RMat Γ) : RMat Γ :=
  (1 / 2 : ℝ) • ((1 - Fb) * dhᵀ * ρ - ρᵀ * dh * (1 + Fb)) +
    (u * (w₁ + w₂) * dt / 4) • ((1 - Fb) * realDF Fa * (1 + Fb) - ρᵀ * realDF Fb * ρ)
@[simp] theorem untransformedRealStepFb_apply (u w₁ w₂ dt : ℝ) (dh ρ Fa Fb : RMat Γ) :
    untransformedRealStepFb u w₁ w₂ dt dh ρ Fa Fb = (1 / 2 : ℝ) • ((1 - Fb) * dhᵀ * ρ -
      ρᵀ * dh * (1 + Fb)) + (u * (w₁ + w₂) * dt / 4) • ((1 - Fb) * realDF Fa * (1 + Fb) -
        ρᵀ * realDF Fb * ρ) := by unfold untransformedRealStepFb; rfl
theorem untransformedRealStepFb_def (u w₁ w₂ dt : ℝ) :
    untransformedRealStepFb (Γ := Γ) u w₁ w₂ dt = fun dh ρ Fa Fb ↦ (1 / 2 : ℝ) • ((1 - Fb) *
      dhᵀ * ρ - ρᵀ * dh * (1 + Fb)) + (u * (w₁ + w₂) * dt / 4) •
        ((1 - Fb) * realDF Fa * (1 + Fb) - ρᵀ * realDF Fb * ρ) := by
  unfold untransformedRealStepFb; rfl

/-- One Euler step of the untransformed real `2|Γ| × 2|Γ|` SDE system. -/
def untransformedRealEulerStep (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (dx dy : Γ → ℝ)
    (S : RealBlocks Γ) : RealBlocks Γ :=
  let dh := untransformedRealDh ε μ r s u w₁ w₂ εu dt dx dy S.rho
  ⟨S.rho + untransformedRealStepRho u w₁ w₂ dt dh S.rho S.fa S.fb,
   S.fa + untransformedRealStepFa u w₁ w₂ dt dh S.rho S.fa S.fb,
   S.fb + untransformedRealStepFb u w₁ w₂ dt dh S.rho S.fa S.fb⟩
@[simp] theorem untransformedRealEulerStep_apply (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (dx dy : Γ → ℝ) (S : RealBlocks Γ) :
    untransformedRealEulerStep ε μ r s u w₁ w₂ εu dt dx dy S =
      let dh := untransformedRealDh ε μ r s u w₁ w₂ εu dt dx dy S.rho
      ⟨S.rho + untransformedRealStepRho u w₁ w₂ dt dh S.rho S.fa S.fb,
       S.fa + untransformedRealStepFa u w₁ w₂ dt dh S.rho S.fa S.fb,
       S.fb + untransformedRealStepFb u w₁ w₂ dt dh S.rho S.fa S.fb⟩ := by
  unfold untransformedRealEulerStep; rfl
theorem untransformedRealEulerStep_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (dx dy : Γ → ℝ) : untransformedRealEulerStep ε μ r s u w₁ w₂ εu dt dx dy = fun S ↦
      let dh := untransformedRealDh ε μ r s u w₁ w₂ εu dt dx dy S.rho
      ⟨S.rho + untransformedRealStepRho u w₁ w₂ dt dh S.rho S.fa S.fb,
       S.fa + untransformedRealStepFa u w₁ w₂ dt dh S.rho S.fa S.fb,
       S.fb + untransformedRealStepFb u w₁ w₂ dt dh S.rho S.fa S.fb⟩ :=
  funext (untransformedRealEulerStep_apply ε μ r s u w₁ w₂ εu dt dx dy)

/-- Discrete Euler trajectory of the untransformed real `2|Γ| × 2|Γ|` SDE system. -/
def untransformedRealEulerSeq (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (dx dy : ℕ → Γ → ℝ) :
    ℕ → RealBlocks Γ
  | 0 => ⟨0, 0, 0⟩
  | m + 1 => untransformedRealEulerStep ε μ r s u w₁ w₂ εu dt (dx m) (dy m)
      (untransformedRealEulerSeq ε μ r s u w₁ w₂ εu dt dx dy m)
@[simp] theorem untransformedRealEulerSeq_zero (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (dx dy : ℕ → Γ → ℝ) : untransformedRealEulerSeq ε μ r s u w₁ w₂ εu dt dx dy 0 = ⟨0, 0, 0⟩ :=
  by rw [untransformedRealEulerSeq]
@[simp] theorem untransformedRealEulerSeq_succ (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (dx dy : ℕ → Γ → ℝ) (m : ℕ) :
    untransformedRealEulerSeq ε μ r s u w₁ w₂ εu dt dx dy (m + 1) =
      untransformedRealEulerStep ε μ r s u w₁ w₂ εu dt (dx m) (dy m)
        (untransformedRealEulerSeq ε μ r s u w₁ w₂ εu dt dx dy m) := by
  rw [untransformedRealEulerSeq]
theorem untransformedRealEulerSeq_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (dx dy : ℕ → Γ → ℝ) :
    untransformedRealEulerSeq ε μ r s u w₁ w₂ εu dt dx dy 0 = ⟨0, 0, 0⟩ ∧
    (∀ m, untransformedRealEulerSeq ε μ r s u w₁ w₂ εu dt dx dy (m + 1) =
      untransformedRealEulerStep ε μ r s u w₁ w₂ εu dt (dx m) (dy m)
        (untransformedRealEulerSeq ε μ r s u w₁ w₂ εu dt dx dy m)) := ⟨by simp, by simp⟩

/-- Adapted real block-matrix state prefix along the first `m` steps of the untransformed SDE. -/
def untransformedRealBlocksPrefix (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) :
    (m : ℕ) → HubbardPathNoise Γ m → RealBlocks Γ
  | 0, _ => ⟨0, 0, 0⟩
  | m + 1, pref => untransformedRealEulerStep ε μ r s u w₁ w₂ εu dt
      (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).1 j)
      (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).2.1 j)
      (untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (fun i ↦ pref i.castSucc))
@[simp] theorem untransformedRealBlocksPrefix_zero (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (pref : HubbardPathNoise Γ 0) :
    untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt 0 pref = ⟨0, 0, 0⟩ := by
  rw [untransformedRealBlocksPrefix]
@[simp] theorem untransformedRealBlocksPrefix_succ (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (m : ℕ) (pref : HubbardPathNoise Γ (m + 1)) :
    untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt (m + 1) pref =
      untransformedRealEulerStep ε μ r s u w₁ w₂ εu dt
        (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).1 j)
        (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).2.1 j)
        (untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (fun i ↦ pref i.castSucc)) := by
  rw [untransformedRealBlocksPrefix]
theorem untransformedRealBlocksPrefix_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) :
    (∀ pref, untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt 0 pref = ⟨0, 0, 0⟩) ∧
    (∀ (m : ℕ) (pref : HubbardPathNoise Γ (m + 1)),
      untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt (m + 1) pref =
        untransformedRealEulerStep ε μ r s u w₁ w₂ εu dt
          (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).1 j)
          (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).2.1 j)
          (untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (fun i ↦ pref i.castSucc))) :=
  ⟨by simp, by simp⟩

/-- Entrywise continuity of `untransformedRealBlocksPrefix` on `HubbardPathNoise Γ m`. -/
theorem continuous_untransformedRealBlocksPrefix (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (m : ℕ) :
    (∀ p q : SpinSite Γ, Continuous fun pref : HubbardPathNoise Γ m ↦
        (untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).rho p q) ∧
    (∀ p q : SpinSite Γ, Continuous fun pref : HubbardPathNoise Γ m ↦
        (untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).fa p q) ∧
    (∀ p q : SpinSite Γ, Continuous fun pref : HubbardPathNoise Γ m ↦
        (untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).fb p q) := by
  have hm := continuous_realPrefix_gen (u * (w₁ + w₂) * dt / 4)
    (untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt)
    (fun n pref ↦ untransformedRealDh ε μ r s u w₁ w₂ εu dt
      (fun j ↦ Real.sqrt dt * (pref (Fin.last n)).1 j)
      (fun j ↦ Real.sqrt dt * (pref (Fin.last n)).2.1 j))
    (fun _ ↦ untransformedRealBlocksPrefix_zero _ _ _ _ _ _ _ _ _ _)
    (fun n pref ↦ by simp only [untransformedRealBlocksPrefix_succ,
      untransformedRealEulerStep_apply, untransformedRealStepRho_apply,
      untransformedRealStepFa_apply, untransformedRealStepFb_apply])
    (fun n {ρ} hρ ↦ by
      have hdx := continuous_diag_stepNoise dt n (fun s : HubbardStepNoise Γ ↦ s.1) continuous_fst
      have hdy := continuous_diag_stepNoise dt n (fun s : HubbardStepNoise Γ ↦ s.2.1)
        (continuous_fst.comp continuous_snd)
      have hsb := continuous_spinDiagExtract hρ
      have hc0 : Continuous fun _ : HubbardPathNoise Γ (n + 1) ↦ -(dt • h0UpperReal ε μ r s) :=
        continuous_const
      simp_rw [untransformedRealDh_apply, untransformedRealDRho_apply]
      exact (hc0.add ((continuous_ofSpinBlocks
        (((hsb .up .up).const_smul (-(w₁ * εu))).sub ((hsb .down .down).const_smul w₂))
        (((hsb .down .up).const_smul w₁).sub ((hsb .up .down).const_smul (w₂ * εu)))
        (((hsb .up .down).const_smul w₁).sub ((hsb .down .up).const_smul (w₂ * εu)))
        (((hsb .down .down).const_smul (-(w₁ * εu))).sub
          ((hsb .up .up).const_smul w₂))).const_smul (u * dt / 2))).sub
        ((continuous_ofSpinBlocks (hdx.const_smul (Real.sqrt w₁)) (hdy.const_smul (Real.sqrt w₂))
          (hdy.const_smul (εu * Real.sqrt w₂))
          (hdx.const_smul (-(εu * Real.sqrt w₁)))).const_smul (Real.sqrt |u|))) m
  exact ⟨fun p q ↦ (continuous_entry p q).comp hm.1, fun p q ↦ (continuous_entry p q).comp hm.2.1,
    fun p q ↦ (continuous_entry p q).comp hm.2.2⟩

/-- Entrywise measurability of `untransformedRealBlocksPrefix` on `HubbardPathNoise Γ m`. -/
theorem measurable_untransformedRealBlocksPrefix (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (m : ℕ) :
    (∀ p q : SpinSite Γ, Measurable fun pref : HubbardPathNoise Γ m ↦
        (untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).rho p q) ∧
    (∀ p q : SpinSite Γ, Measurable fun pref : HubbardPathNoise Γ m ↦
        (untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).fa p q) ∧
    (∀ p q : SpinSite Γ, Measurable fun pref : HubbardPathNoise Γ m ↦
        (untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref).fb p q) :=
  let h := continuous_untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m
  ⟨fun p q ↦ (h.1 p q).measurable, fun p q ↦ (h.2.1 p q).measurable,
   fun p q ↦ (h.2.2 p q).measurable⟩

private lemma untransformedRealBlocksPrefix_skew (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) :
    ∀ (m : ℕ) (pref : HubbardPathNoise Γ m),
      let S := untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref
      S.faᵀ = -S.fa ∧ S.fbᵀ = -S.fb
  | 0, _ => by simp
  | m + 1, pref => by
    obtain ⟨ihFa, ihFb⟩ := untransformedRealBlocksPrefix_skew ε μ r s u w₁ w₂ εu dt m
      (fun i ↦ pref i.castSucc)
    simp only [untransformedRealBlocksPrefix_succ, untransformedRealEulerStep_apply]
    set S := untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (fun i ↦ pref i.castSucc)
    set dh := untransformedRealDh ε μ r s u w₁ w₂ εu dt
      (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).1 j)
      (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).2.1 j) S.rho
    have hFa : (untransformedRealStepFa u w₁ w₂ dt dh S.rho S.fa S.fb)ᵀ =
        -untransformedRealStepFa u w₁ w₂ dt dh S.rho S.fa S.fb := by
      simpa only [untransformedRealStepFa_apply, ← realStepFa_def] using
        realStepFa_transpose (u * (w₁ + w₂)) dt dh S.rho S.fa S.fb ihFa
    have hFb : (untransformedRealStepFb u w₁ w₂ dt dh S.rho S.fa S.fb)ᵀ =
        -untransformedRealStepFb u w₁ w₂ dt dh S.rho S.fa S.fb := by
      simpa only [untransformedRealStepFb_apply, ← realStepFb_def] using
        realStepFb_transpose (u * (w₁ + w₂)) dt dh S.rho S.fa S.fb ihFb
    rw [Matrix.transpose_add, Matrix.transpose_add, neg_add, neg_add, hFa, hFb, ihFa, ihFb]
    exact ⟨rfl, rfl⟩

private lemma untransformedIncrementK_realPack (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    {sqrtU ν₁ ν₂ : ℂ} (ε₃ : ℂ) (hprod₁ : sqrtU * ν₁ = ((Real.sqrt |u| * Real.sqrt w₁ : ℝ) : ℂ))
    (hprod₂ : sqrtU * ν₂ = ((Real.sqrt |u| * Real.sqrt w₂ : ℝ) : ℂ)) (dx dy : Γ → ℝ) (dz : Γ → ℂ)
    (ρ Fa Fb : RMat Γ) :
    untransformedIncrementK ε μ r s u w₁ w₂ 0 dt sqrtU ν₁ ν₂ 0 (εu : ℂ) (εu : ℂ) ε₃
        (fun j ↦ (dx j : ℂ)) (fun j ↦ (dy j : ℂ)) dz (realPack ρ Fa Fb) =
      realPack (untransformedRealDh ε μ r s u w₁ w₂ εu dt dx dy ρ)
        ((u * (w₁ + w₂) * dt / 2) • realDF Fb) ((u * (w₁ + w₂) * dt / 2) • realDF Fa) := by
  rw [untransformedIncrementK_apply, Complex.ofReal_zero, zero_smul, add_zero,
    D1G_w1_w2_realPack, dBMatrix_w3_zero_real u w₁ w₂ εu hprod₁ hprod₂]
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> simp [h0Matrix_def, realPack_def, untransformedRealDh_apply] <;>
    ring

/-- Real-block reduction of the untransformed complex SDE when `w₃ = 0`, `ε₁ = ε₂ = εu`,
and `√u ν_m = √|u| √w_m`. -/
theorem theorem_3_1_untransformed (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    {sqrtU ν₁ ν₂ : ℂ} (ε₃ : ℂ) (hprod₁ : sqrtU * ν₁ = ((Real.sqrt |u| * Real.sqrt w₁ : ℝ) : ℂ))
    (hprod₂ : sqrtU * ν₂ = ((Real.sqrt |u| * Real.sqrt w₂ : ℝ) : ℂ)) :
    ∀ (m : ℕ) (pref : HubbardPathNoise Γ m),
      let S := untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref
      untransformedSDEPrefix ε μ r s u w₁ w₂ 0 dt sqrtU ν₁ ν₂ 0 (εu : ℂ) (εu : ℂ) ε₃ m pref =
        realPack S.rho S.fa S.fb ∧ S.faᵀ = -S.fa ∧ S.fbᵀ = -S.fb
  | 0, pref => by simp [realPack_zero]
  | m + 1, pref => by
    obtain ⟨ihEq, ihFa, ihFb⟩ := theorem_3_1_untransformed ε μ r s u w₁ w₂ εu dt ε₃ hprod₁ hprod₂
      m (fun i ↦ pref i.castSucc)
    obtain ⟨hFa, hFb⟩ := untransformedRealBlocksPrefix_skew ε μ r s u w₁ w₂ εu dt (m + 1) pref
    refine ⟨?_, hFa, hFb⟩
    rw [untransformedSDEPrefix_succ, untransformedRealBlocksPrefix_succ,
      untransformedEulerStep_apply, untransformedRealEulerStep_apply, ihEq,
      untransformedIncrementK_realPack ε μ r s u w₁ w₂ εu dt ε₃ hprod₁ hprod₂]
    set S := untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (fun i ↦ pref i.castSucc)
    set dh := untransformedRealDh ε μ r s u w₁ w₂ εu dt
      (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).1 j)
      (fun j ↦ Real.sqrt dt * (pref (Fin.last m)).2.1 j) S.rho
    rw [mainSDEIncrement_realPack (u * (w₁ + w₂)) dt dh S.rho S.fa S.fb ihFa ihFb,
      show realStepRho (u * (w₁ + w₂)) dt dh S.rho S.fa S.fb =
        untransformedRealStepRho u w₁ w₂ dt dh S.rho S.fa S.fb by
        simp [realStepRho_def, untransformedRealStepRho_apply],
      show realStepFa (u * (w₁ + w₂)) dt dh S.rho S.fa S.fb =
        untransformedRealStepFa u w₁ w₂ dt dh S.rho S.fa S.fb by
        simp [realStepFa_def, untransformedRealStepFa_apply],
      show realStepFb (u * (w₁ + w₂)) dt dh S.rho S.fa S.fb =
        untransformedRealStepFb u w₁ w₂ dt dh S.rho S.fa S.fb by
        simp [realStepFb_def, untransformedRealStepFb_apply], ← realPack_add]

/-- Canonical `hsSqrtU` / `hsNu` specialization of real-block reduction for the untransformed SDE.
-/
theorem theorem_3_1_untransformed_hsBranch (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (ε₃ : ℂ) (m : ℕ) (pref : HubbardPathNoise Γ m) :
    let S := untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m pref
    untransformedSDEPrefix ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
        (εu : ℂ) (εu : ℂ) ε₃ m pref = realPack S.rho S.fa S.fb ∧
      S.faᵀ = -S.fa ∧ S.fbᵀ = -S.fb :=
  theorem_3_1_untransformed ε μ r s u w₁ w₂ εu dt ε₃
    (hsSqrtU_mul_hsNu u w₁ εu) (hsSqrtU_mul_hsNu u w₂ εu) m pref
end UntransformedReal
end UntransformedSDE


/-! ### Section 3: Single-Shift Girsanov Trajectory Equivalence -/

section SingleShiftGirsanov

/-- General complex increment cancellation: shifting `(dx, dy, dz)` by
`(1/4) √u dt Tr[Gt (D_j, E_j, F_j)]` transforms `untransformedIncrementK` directly into
`mainIncrementK` for arbitrary normalized weights `w₁ + w₂ + w₃ = 1`. -/
theorem untransformedIncrementK_girsanov_shift {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ) {sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ}
    (hw : w₁ + w₂ + w₃ = 1) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) (hε₃ : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = (w₁ : ℂ) * ε₁) (hν₂ : ν₂ ^ 2 = (w₂ : ℂ) * ε₂) (hν₃ : ν₃ ^ 2 = (w₃ : ℂ) * ε₃)
    (hsu : sqrtU ^ 2 = (u : ℂ)) (dtx dty dtz : Γ → ℂ) {Gt : CMat Γ} (hGt : Gtᵀ = -Gt) :
    let dx : Γ → ℂ := fun j ↦ dtx j + (1 / 4 : ℂ) * sqrtU * (dt : ℂ) * (Gt * chanD ν₁ ε₁ j).trace
    let dy : Γ → ℂ := fun j ↦ dty j + (1 / 4 : ℂ) * sqrtU * (dt : ℂ) * (Gt * chanE ν₂ ε₂ j).trace
    let dz : Γ → ℂ := fun j ↦ dtz j + (1 / 4 : ℂ) * sqrtU * (dt : ℂ) * (Gt * chanF ν₃ ε₃ j).trace
    untransformedIncrementK ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz Gt =
      mainIncrementK ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dtx dty dtz Gt := by
  intro dx dy dz
  let trSum := ∑ j : Γ, ((Gt * chanD ν₁ ε₁ j).trace • chanD ν₁ ε₁ j +
    (Gt * chanE ν₂ ε₂ j).trace • chanE ν₂ ε₂ j + (Gt * chanF ν₃ ε₃ j).trace • chanF ν₃ ε₃ j)
  have hdB : dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz =
      dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dtx dty dtz + ((1 / 4 : ℂ) * sqrtU * (dt : ℂ)) • trSum := by
    rw [dBMatrix_def, dBMatrix_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [dx, dy, dz]; simp only [add_smul, smul_add, smul_smul]; abel
  have hsudB : sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz =
      sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dtx dty dtz + ((u : ℂ) * (dt : ℂ) / 4) • trSum := by
    rw [hdB, smul_add, smul_smul, show sqrtU * ((1 / 4 : ℂ) * sqrtU * (dt : ℂ)) =
        (u : ℂ) * (dt : ℂ) / 4 by linear_combination (1 / 4 : ℂ) * (dt : ℂ) * hsu]
  have hchan : (w₁ : ℂ) • D1G ε₁ Gt + (w₂ : ℂ) • D2G ε₂ Gt + (w₃ : ℂ) • D3G ε₃ Gt =
      ∑ j : Γ, (chanD ν₁ ε₁ j * Gt * chanD ν₁ ε₁ j + chanE ν₂ ε₂ j * Gt * chanE ν₂ ε₂ j +
        chanF ν₃ ε₃ j * Gt * chanF ν₃ ε₃ j) := by
    have hD := (sum_chan_mul_G_mul_chan (Γ := Γ) (ν := ν₁) hε₁ hGt).1
    have hE := (sum_chan_mul_G_mul_chan (Γ := Γ) (ν := ν₂) hε₂ hGt).2.1
    have hF := (sum_chan_mul_G_mul_chan (Γ := Γ) (ν := ν₃) hε₃ hGt).2.2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hD, hE, hF, hν₁, hν₂, hν₃,
      show (w₁ : ℂ) * ε₁ * ε₁ = (w₁ : ℂ) by linear_combination (w₁ : ℂ) * hε₁,
      show (w₂ : ℂ) * ε₂ * ε₂ = (w₂ : ℂ) by linear_combination (w₂ : ℂ) * hε₂,
      show (w₃ : ℂ) * ε₃ * ε₃ = (w₃ : ℂ) by linear_combination (w₃ : ℂ) * hε₃]
  have hnew := girsanovNewDrift_eq_DG (Γ := Γ) u hε₁ hε₂ hε₃ hν₁ hν₂ hν₃ (by exact_mod_cast hw) hGt
  rw [girsanovNewDrift_eq] at hnew
  have hdt := congrArg ((dt : ℂ) • ·) hnew
  simp only [smul_sub, smul_smul,
    show (dt : ℂ) * ((u : ℂ) / 2) = ((u * dt / 2 : ℝ) : ℂ) by push_cast; ring,
    show (dt : ℂ) * ((u : ℂ) / 4) = (u : ℂ) * (dt : ℂ) / 4 by ring] at hdt
  rw [untransformedIncrementK_apply, hsudB, hchan, mainIncrementK_eq]
  calc -(dt : ℂ) • h0Matrix ε μ r s + ((u * dt / 2 : ℝ) : ℂ) • _ -
          (sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dtx dty dtz + ((u : ℂ) * (dt : ℂ) / 4) • trSum)
      = -(dt : ℂ) • h0Matrix ε μ r s + (((u * dt / 2 : ℝ) : ℂ) • _ -
          ((u : ℂ) * (dt : ℂ) / 4) • trSum) -
          sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dtx dty dtz := by abel
    _ = _ := by rw [hdt]

private lemma realPack_injective {Γ : Type*} :
    Function.Injective (fun S : RealBlocks Γ ↦ realPack S.rho S.fa S.fb) := by
  intro S₁ S₂ h; ext1
  · ext p q; simpa [realPack_def, ofFlavorBlocks_01] using congr_fun (congr_fun h (0, p)) (1, q)
  · ext p q; have hpq := congr_fun (congr_fun h (0, p)) (0, q)
    simp only [realPack_def, ofFlavorBlocks_00, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.coe_algebraMap, mul_eq_mul_left_iff, Complex.I_ne_zero, or_false] at hpq
    exact Complex.ofReal_inj.mp hpq
  · ext p q; have hpq := congr_fun (congr_fun h (1, p)) (1, q)
    simp only [realPack_def, ofFlavorBlocks_11, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.coe_algebraMap, mul_eq_mul_left_iff, Complex.I_ne_zero, or_false] at hpq
    exact Complex.ofReal_inj.mp hpq

/-- Real-block decomposition of `mainSDETraj` in the real-drift regime `w₃ = 0, ε₁ = ε₂ = εu`.
-/
theorem mainSDETraj_eq_realPack {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (ε₃ : ℂ) {k : ℕ} (ω : HubbardPathNoise Γ k)
    (m : ℕ) (hm : m ≤ k) :
    let S := mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (pathPrefix ω m hm)
    mainSDETraj ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
      (εu : ℂ) (εu : ℂ) ε₃ ω m = realPack S.rho S.fa S.fb := by
  rw [mainRealBlocksPrefix_eq_realEulerSeq]
  refine Eq.trans ?_ (theorem_3_1_hsBranch ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hεu hu ε₃
    (fun n j ↦ if h : n < k then Real.sqrt dt * (ω ⟨n, h⟩).1 j else 0)
    (fun n j ↦ if h : n < k then Real.sqrt dt * (ω ⟨n, h⟩).2.1 j else 0)
    (fun n j ↦ if h : n < k then ((Real.sqrt dt * (ω ⟨n, h⟩).2.2 j : ℝ) : ℂ) else 0) m).2.2.2
  rw [mainSDETraj_apply]; congr 1 <;> ext n j <;> split_ifs <;> simp

/-- Continuity of `prop51RealDrift` evaluated along `untransformedRealBlocksPrefix`. -/
theorem continuous_prop51RealDrift_untr {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) {k : ℕ} (ℓ : Fin k) :
    Continuous (prop51RealDrift u w₁ w₂ εu
      (fun ℓ' pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ'.1 pref) ℓ) := by
  have hc := (continuous_untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1).1
  rw [funext (prop51RealDrift_apply u w₁ w₂ εu _ ℓ)]
  refine (continuous_pi fun j ↦ continuous_const.mul
    ((continuous_const.mul (hc (.down, j) (.down, j))).sub (hc (.up, j) (.up, j)))).prodMk
    ((continuous_pi fun j ↦ continuous_const.mul
      ((hc (.up, j) (.down, j)).add (continuous_const.mul (hc (.down, j) (.up, j))))).prodMk
      continuous_const)

/-- Measurability of `prop51RealDrift` evaluated along `untransformedRealBlocksPrefix`. -/
theorem measurable_prop51RealDrift_untr {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) {k : ℕ} (ℓ : Fin k) :
    Measurable (prop51RealDrift u w₁ w₂ εu
      (fun ℓ' pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ'.1 pref) ℓ) :=
  (continuous_prop51RealDrift_untr ε μ r s u w₁ w₂ εu dt ℓ).measurable

/-- Continuity of the causal Girsanov inverse map `hubbardGirsanovInv b dt` when each step drift
`b ℓ` is continuous. -/
theorem continuous_hubbardGirsanovInv {Γ : Type*} {k : ℕ}
    {b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ}
    (hb : ∀ ℓ, Continuous (b ℓ)) (dt : ℝ) : Continuous (hubbardGirsanovInv b dt) := by
  suffices h : ∀ m (hm : m < k),
      Continuous (fun ωt : HubbardPathNoise Γ k ↦ hubbardGirsanovInv b dt ωt ⟨m, hm⟩) from
    continuous_pi fun ℓ ↦ h ℓ.1 ℓ.2
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm; simp_rw [hubbardGirsanovInv_apply]
    have hp : Continuous (fun ωt : HubbardPathNoise Γ k ↦
        pathPrefix (hubbardGirsanovInv b dt ωt) m hm.le) := by
      rw [show (fun ωt : HubbardPathNoise Γ k ↦ pathPrefix (hubbardGirsanovInv b dt ωt) m hm.le) =
          fun ωt (i : Fin m) ↦ hubbardGirsanovInv b dt ωt ⟨i.1, lt_of_lt_of_le i.2 hm.le⟩ from
        funext fun ωt ↦ pathPrefix_def _ _ _]
      exact continuous_pi fun i ↦ ih i.1 i.2 (lt_of_lt_of_le i.2 hm.le)
    exact (continuous_apply ⟨m, hm⟩).add (((hb ⟨m, hm⟩).comp hp).const_smul (Real.sqrt dt))

/-- Real-valued Girsanov shift identity for `prop51RealDrift` along
`untransformedRealBlocksPrefix`. -/
theorem prop51RealDrift_untr_eq_shift {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) {k : ℕ} (ε₃ : ℂ) (ℓ : Fin k)
    (pref : HubbardPathNoise Γ ℓ.1) :
    let Gt := untransformedSDEPrefix ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu)
      (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ ℓ.1 pref
    let b := prop51RealDrift u w₁ w₂ εu
      (fun ℓ' p ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ'.1 p) ℓ pref
    (∀ j : Γ, ((b.1 j : ℝ) : ℂ) =
      (1 / 4 : ℂ) * hsSqrtU u εu * (Gt * chanD (hsNu w₁ εu) (εu : ℂ) j).trace) ∧
    (∀ j : Γ, ((b.2.1 j : ℝ) : ℂ) =
      (1 / 4 : ℂ) * hsSqrtU u εu * (Gt * chanE (hsNu w₂ εu) (εu : ℂ) j).trace) := by
  intro Gt b; set S := untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref
  obtain ⟨hGt, hFa, hFb⟩ := theorem_3_1_untransformed_hsBranch ε μ r s u w₁ w₂ εu dt ε₃ ℓ.1 pref
  have hI (M : CMat Γ) : ((-Complex.I • realPack S.rho S.fa S.fb) * M).trace =
      -Complex.I * (realPack S.rho S.fa S.fb * M).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hs := fun j ↦ girsanovShift_realPack_eq u w₁ w₂ εu S.rho S.fa S.fb hFa hFb ε₃ j
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h1 := (hs j).1; rw [hI, ← hGt] at h1; dsimp only [b]; rw [prop51RealDrift_apply]
    dsimp only at h1 ⊢; rw [← h1]
    linear_combination -(1 / 4 : ℂ) * hsSqrtU u εu * (Gt * chanD (hsNu w₁ εu) (εu : ℂ) j).trace *
      Complex.I_sq
  · have h2 := (hs j).2.1; rw [hI, ← hGt] at h2; dsimp only [b]; rw [prop51RealDrift_apply]
    dsimp only at h2 ⊢; rw [← h2]
    linear_combination -(1 / 4 : ℂ) * hsSqrtU u εu * (Gt * chanE (hsNu w₂ εu) (εu : ℂ) j).trace *
      Complex.I_sq

/-- Single-shift Girsanov trajectory equivalence for the `4|Γ| × 4|Γ|` SDE: evaluating the
untransformed trajectory at `ω = hubbardGirsanovInv b_untr dt ωt` reproduces `mainSDETraj` at `ωt`
for all steps `m ≤ k` without any double drift. -/
theorem untransformedSDETraj_girsanovInv {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hdt : 0 ≤ dt) (ε₃ : ℂ)
    {k : ℕ} (ωt : HubbardPathNoise Γ k) :
    let b_untr := prop51RealDrift u w₁ w₂ εu
      (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)
    ∀ m ≤ k,
      untransformedSDETraj ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
          (εu : ℂ) (εu : ℂ) ε₃ (hubbardGirsanovInv b_untr dt ωt) m =
        mainSDETraj ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
          (εu : ℂ) (εu : ℂ) ε₃ ωt m := by
  intro b_untr m hm; induction m with
  | zero => simp only [untransformedSDETraj_apply, untransformedEulerSeq_zero,
    mainSDETraj_apply]; rfl
  | succ m ih =>
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have hm_lt : m < k := hm
    let ω := hubbardGirsanovInv b_untr dt ωt
    rw [untransformedSDETraj_apply, untransformedEulerSeq_succ, untransformedEulerStep_apply,
      mainSDETraj_apply, mainEulerSeq_succ_eq, mainEulerStep_eq, ← untransformedSDETraj_apply,
      ← mainSDETraj_apply, ih hm_le]
    set Gt := mainSDETraj ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
      (εu : ℂ) (εu : ℂ) ε₃ ωt m
    have hGtT : Gtᵀ = -Gt := mainSDETraj_transpose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hpref := (untransformedSDEPrefix_eq_untransformedSDETraj ε μ r s u w₁ w₂ 0 dt
      (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ ω m hm_le).trans (ih hm_le)
    have hsh := prop51RealDrift_untr_eq_shift ε μ r s u w₁ w₂ εu dt ε₃ ⟨m, hm_lt⟩
      (pathPrefix ω m hm_le)
    dsimp only at hsh; rw [hpref] at hsh
    have hsqdt : ((Real.sqrt dt : ℝ) : ℂ) * ((Real.sqrt dt : ℝ) : ℂ) = (dt : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hdt
    have hinv := hubbardGirsanovInv_apply b_untr dt ωt ⟨m, hm_lt⟩
    have hdx (j : Γ) : (if h : m < k then ((Real.sqrt dt * (ω ⟨m, h⟩).1 j : ℝ) : ℂ) else 0) =
        (if h : m < k then ((Real.sqrt dt * (ωt ⟨m, h⟩).1 j : ℝ) : ℂ) else 0) +
          (1 / 4 : ℂ) * hsSqrtU u εu * (dt : ℂ) * (Gt * chanD (hsNu w₁ εu) (εu : ℂ) j).trace := by
      simp only [hm_lt, ↓reduceDIte]
      change ((Real.sqrt dt * (hubbardGirsanovInv b_untr dt ωt ⟨m, hm_lt⟩).1 j : ℝ) : ℂ) = _
      rw [hinv]; simp only [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
        mul_add, Complex.ofReal_add, Complex.ofReal_mul, ← mul_assoc, hsqdt]
      change _ + _ * ((b_untr ⟨m, hm_lt⟩ (pathPrefix ω m hm_le)).1 j : ℂ) = _; rw [hsh.1 j]; ring
    have hdy (j : Γ) : (if h : m < k then ((Real.sqrt dt * (ω ⟨m, h⟩).2.1 j : ℝ) : ℂ) else 0) =
        (if h : m < k then ((Real.sqrt dt * (ωt ⟨m, h⟩).2.1 j : ℝ) : ℂ) else 0) +
          (1 / 4 : ℂ) * hsSqrtU u εu * (dt : ℂ) * (Gt * chanE (hsNu w₂ εu) (εu : ℂ) j).trace := by
      simp only [hm_lt, ↓reduceDIte]
      change ((Real.sqrt dt * (hubbardGirsanovInv b_untr dt ωt ⟨m, hm_lt⟩).2.1 j : ℝ) : ℂ) = _
      rw [hinv]; simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Prod.smul_snd, Prod.smul_fst,
        Pi.smul_apply, smul_eq_mul, mul_add, Complex.ofReal_add, Complex.ofReal_mul, ← mul_assoc,
        hsqdt]
      change _ + _ * ((b_untr ⟨m, hm_lt⟩ (pathPrefix ω m hm_le)).2.1 j : ℂ) = _; rw [hsh.2 j]; ring
    have hdz (j : Γ) : (if h : m < k then ((Real.sqrt dt * (ω ⟨m, h⟩).2.2 j : ℝ) : ℂ) else 0) =
        (if h : m < k then ((Real.sqrt dt * (ωt ⟨m, h⟩).2.2 j : ℝ) : ℂ) else 0) +
          (1 / 4 : ℂ) * hsSqrtU u εu * (dt : ℂ) * (Gt * chanF 0 1 j).trace := by
      simp only [hm_lt, ↓reduceDIte]
      change ((Real.sqrt dt * (hubbardGirsanovInv b_untr dt ωt ⟨m, hm_lt⟩).2.2 j : ℝ) : ℂ) = _
      rw [hinv]; simp [b_untr, prop51RealDrift_apply, chanF_def]
    have hshift := untransformedIncrementK_girsanov_shift ε μ r s u w₁ w₂ 0 dt (by linarith)
      (by exact_mod_cast hεu : (εu : ℂ) ^ 2 = 1) (by exact_mod_cast hεu : (εu : ℂ) ^ 2 = 1)
      (one_pow 2) (by simpa using hsNu_sq hw₁ hεu) (by simpa using hsNu_sq hw₂ hεu)
      (by simp : (0 : ℂ) ^ 2 = ((0 : ℝ) : ℂ) * 1) (hsSqrtU_sq hεu hu)
      (fun j ↦ if h : m < k then ((Real.sqrt dt * (ωt ⟨m, h⟩).1 j : ℝ) : ℂ) else 0)
      (fun j ↦ if h : m < k then ((Real.sqrt dt * (ωt ⟨m, h⟩).2.1 j : ℝ) : ℂ) else 0)
      (fun j ↦ if h : m < k then ((Real.sqrt dt * (ωt ⟨m, h⟩).2.2 j : ℝ) : ℂ) else 0) hGtT
    have hdB (e : ℂ) (dx dy dz : Γ → ℂ) : dBMatrix (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ)
        e dx dy dz = dBMatrix (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) 1 dx dy dz := by
      rw [dBMatrix_def, dBMatrix_def]; exact Finset.sum_congr rfl fun j _ ↦ by simp [chanF_def]
    have hk (e : ℂ) (dx dy dz : Γ → ℂ) :
        untransformedIncrementK ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
          (εu : ℂ) (εu : ℂ) e dx dy dz Gt =
        untransformedIncrementK ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
          (εu : ℂ) (εu : ℂ) 1 dx dy dz Gt := by
      simp only [untransformedIncrementK_apply, Complex.ofReal_zero, zero_smul, add_zero, hdB]
    rw [funext hdx, funext hdy, funext hdz, hk, hshift, mainIncrementK_eq, mainIncrementK_eq]
    simp only [hdB]

/-- Single-shift Girsanov trajectory equivalence for the real `2|Γ| × 2|Γ|` block state:
evaluating `untransformedRealBlocksPrefix` along `hubbardGirsanovInv b_untr dt ωt` agrees with
`mainRealBlocksPrefix` at `ωt` for all `m ≤ k`. -/
theorem untransformedRealBlocksPrefix_girsanovInv {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hdt : 0 ≤ dt)
    {k : ℕ} (ωt : HubbardPathNoise Γ k) (m : ℕ) (hm : m ≤ k) :
    let b_untr := prop51RealDrift u w₁ w₂ εu
      (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)
    untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m
        (pathPrefix (hubbardGirsanovInv b_untr dt ωt) m hm) =
      mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (pathPrefix ωt m hm) := by
  intro b_untr; refine realPack_injective ?_
  have h1 := (theorem_3_1_untransformed_hsBranch ε μ r s u w₁ w₂ εu dt 1 m
    (pathPrefix (hubbardGirsanovInv b_untr dt ωt) m hm)).1.symm
  have h2 := untransformedSDEPrefix_eq_untransformedSDETraj ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu)
    (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) 1 (hubbardGirsanovInv b_untr dt ωt) m hm
  have h3 := untransformedSDETraj_girsanovInv ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hw hεu hu hdt 1 ωt m hm
  have h4 := mainSDETraj_eq_realPack ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hεu hu 1 ωt m hm
  exact h1.trans (h2.trans (h3.trans h4))

end SingleShiftGirsanov

end Papers.arxiv_2511_13581
