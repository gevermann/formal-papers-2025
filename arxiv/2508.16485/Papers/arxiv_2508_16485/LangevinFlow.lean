module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.Assumptions
public import Papers.arxiv_2508_16485.LpBounds
public import Papers.arxiv_2508_16485.BrownianFunctionals
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovExpectation
public import Mathlib.Analysis.Normed.Lp.ProdLp
import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.EulerPerturbation
import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovGenerator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Phase-Space Euclidean Isomorphism and Underdamped Langevin Diffusion Flow

This module constructs the phase-space isomorphism `(EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ
(Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + d))` (`phasePack`, `phaseLinearIso`) together with
measure preservation, and defines the pathwise strong solution flow `uldFlow` (`uldPos`, `uldVel`)
of the underdamped Langevin diffusion (`eq:ULD`) via `ProbabilityTheory.pathwiseFlow`. We establish
`SolvesULD`, pathwise uniqueness, filtration adaptedness (`ℱ_t`-measurability via Picard
iteration), `MemLp` integrability, the shift cocycle law, and the exact expectation
identification with `ProbabilityTheory.kolmogorovExpectationSolution`, all under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».phaseLinearIso`, `phasePack`, `phaseUnpack`, `phaseFst`, `phaseSnd`,
  `measurePreserving_phasePack`, `measurePreserving_phaseUnpack`: measure-preserving phase-space
  isomorphisms.
* `Papers.«arxiv-2508.16485».langevinSigma`, `uldDrift`, `uldDiffMatrix`, `uldDispMatrix`,
  `uldFlow`, `uldPos`, `uldVel`: ULD drift, diffusion matrices, and pathwise solution flow.
* `Papers.«arxiv-2508.16485».SolvesULD`, `solvesULD_uldPos_uldVel`, `eqOn_of_solvesULD`,
  `measurable_uldFlow_filtration`, `memLp_uldFlow`, `uldFlow_add`,
  `integral_uldFlow_eq_kolmogorovExpectationSolution`.

## Source correspondence

* `eq:ULD` (Section 1 & Section 2.2) in `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace MatrixOrder

/-! ### Phase-space Euclidean isomorphism (`Euc(d) × Euc(d) ≃ Euc(d + d)`) -/

section PhaseSpace

/-- Isometric linear isomorphism `WithLp 2 (Euc(d) × Euc(d)) ≃ₗᵢ[ℝ] Euc(d + d)`. -/
def phaseLinearIso (d : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d + d)) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin d ⊕ Fin d ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

/-- Continuous linear equivalence packing `(x, v) : Euc(d) × Euc(d)` into `Euc(d + d)`. -/
def phasePack (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d + d)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).symm.trans
    (phaseLinearIso d).toContinuousLinearEquiv

/-- Inverse continuous linear equivalence unpacking `Euc(d + d)` into `Euc(d) × Euc(d)`. -/
def phaseUnpack (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + d)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (phasePack d).symm

/-- Position projection `Euc(d + d) →L[ℝ] Euc(d)`. -/
def phaseFst (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
    (phaseUnpack d).toContinuousLinearMap

/-- Momentum projection `Euc(d + d) →L[ℝ] Euc(d)`. -/
def phaseSnd (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
    (phaseUnpack d).toContinuousLinearMap

theorem phaseLinearIso_apply {d : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    phaseLinearIso d z =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv
        ((@PiLp.sumPiLpEquivProdLpPiLp ℝ _ (Fin d) (Fin d) 2
          (fun _ : Fin d ⊕ Fin d ↦ ℝ) _ _ _ _ _).symm z) := by
  rw [phaseLinearIso]
  rfl

theorem phasePack_def {d : ℕ} (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phasePack d q = phaseLinearIso d (WithLp.toLp 2 q) := by
  rw [phasePack]
  rfl

@[simp]
theorem phasePack_apply_castAdd {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    phasePack d (x, v) (Fin.castAdd d i) = x i := by
  rw [phasePack_def, phaseLinearIso_apply]
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv
    ((@PiLp.sumPiLpEquivProdLpPiLp ℝ _ (Fin d) (Fin d) 2
      (fun _ : Fin d ⊕ Fin d ↦ ℝ) _ _ _ _ _).symm
      (WithLp.toLp 2 (x, v)))) (finSumFinEquiv (Sum.inl i)) = x i
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft'_apply, PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp]

theorem phasePack_apply_natAdd {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    phasePack d (x, v) (Fin.natAdd d i) = v i := by
  rw [phasePack_def, phaseLinearIso_apply]
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv
    ((@PiLp.sumPiLpEquivProdLpPiLp ℝ _ (Fin d) (Fin d) 2
      (fun _ : Fin d ⊕ Fin d ↦ ℝ) _ _ _ _ _).symm
      (WithLp.toLp 2 (x, v)))) (finSumFinEquiv (Sum.inr i)) = v i
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply,
    PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp]
  rfl

@[simp]
theorem phasePack_apply_addNat {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    phasePack d (x, v) (i.addNat d) = v i := by
  simpa using phasePack_apply_natAdd x v i

@[simp]
theorem phaseFst_phasePack {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    phaseFst d (phasePack d (x, v)) = x := by
  rw [phaseFst, phaseUnpack]
  simp

@[simp]
theorem phaseSnd_phasePack {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    phaseSnd d (phasePack d (x, v)) = v := by
  rw [phaseSnd, phaseUnpack]
  simp

@[simp]
theorem phasePack_phaseFst_phaseSnd {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    phasePack d (phaseFst d z, phaseSnd d z) = z := by
  rw [phaseFst, phaseSnd, phaseUnpack]
  simp

@[simp]
theorem phaseUnpack_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseUnpack d z = (phaseFst d z, phaseSnd d z) := by
  ext i <;> simp [phaseFst, phaseSnd]

@[simp]
theorem phaseFst_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    phaseFst d z i = z (Fin.castAdd d i) := by
  conv_rhs => rw [← phasePack_phaseFst_phaseSnd z, phasePack_apply_castAdd]

@[simp]
theorem phaseSnd_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    phaseSnd d z i = z (i.addNat d) := by
  conv_rhs => rw [← phasePack_phaseFst_phaseSnd z, phasePack_apply_addNat]

theorem norm_phasePack_sq {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    ‖phasePack d (x, v)‖ ^ 2 = ‖x‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [phasePack_def, (phaseLinearIso d).norm_map, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem inner_phasePack {d : ℕ} (x₁ v₁ x₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪phasePack d (x₁, v₁), phasePack d (x₂, v₂)⟫ = ⟪x₁, x₂⟫ + ⟪v₁, v₂⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, phasePack_apply_castAdd,
    phasePack_apply_natAdd]

theorem norm_phaseFst_sq_add_norm_phaseSnd_sq {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    ‖phaseFst d z‖ ^ 2 + ‖phaseSnd d z‖ ^ 2 = ‖z‖ ^ 2 := by
  conv_rhs => rw [← phasePack_phaseFst_phaseSnd z]
  exact (norm_phasePack_sq (phaseFst d z) (phaseSnd d z)).symm

theorem norm_phaseFst_le {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    ‖phaseFst d z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_phaseFst_sq_add_norm_phaseSnd_sq z]
  linarith [sq_nonneg ‖phaseSnd d z‖]

theorem norm_phaseSnd_le {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    ‖phaseSnd d z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_phaseFst_sq_add_norm_phaseSnd_sq z]
  linarith [sq_nonneg ‖phaseFst d z‖]

theorem norm_phasePack_le {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    ‖phasePack d (x, v)‖ ≤ ‖x‖ + ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_phasePack_sq]
  nlinarith [norm_nonneg x, norm_nonneg v]

@[simp]
theorem phasePack_single_castAdd {d : ℕ} (i : Fin d) (r : ℝ) :
    phasePack d (EuclideanSpace.single i r, 0) =
      EuclideanSpace.single (Fin.castAdd d i) r := by
  ext k
  rcases h : finSumFinEquiv.symm k with a | b
  · have hk : k = Fin.castAdd d a := by
      simpa [finSumFinEquiv_apply_left] using congrArg finSumFinEquiv h
    subst hk
    simp only [phasePack_apply_castAdd, EuclideanSpace.single, PiLp.single_apply, Fin.castAdd_inj]
  · have hk : k = Fin.natAdd d b := by
      simpa [finSumFinEquiv_apply_right] using congrArg finSumFinEquiv h
    subst hk
    have hne : Fin.natAdd d b ≠ Fin.castAdd d i := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    simp only [phasePack_apply_natAdd, PiLp.zero_apply, EuclideanSpace.single, PiLp.single_apply,
      hne, ↓reduceIte]

theorem phasePack_single_natAdd {d : ℕ} (i : Fin d) (r : ℝ) :
    phasePack d (0, EuclideanSpace.single i r) =
      EuclideanSpace.single (Fin.natAdd d i) r := by
  ext k
  rcases h : finSumFinEquiv.symm k with a | b
  · have hk : k = Fin.castAdd d a := by
      simpa [finSumFinEquiv_apply_left] using congrArg finSumFinEquiv h
    subst hk
    have hne : Fin.castAdd d a ≠ Fin.natAdd d i := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      omega
    simp only [phasePack_apply_castAdd, PiLp.zero_apply, EuclideanSpace.single, PiLp.single_apply,
      hne, ↓reduceIte]
  · have hk : k = Fin.natAdd d b := by
      simpa [finSumFinEquiv_apply_right] using congrArg finSumFinEquiv h
    subst hk
    simp only [phasePack_apply_natAdd, EuclideanSpace.single, PiLp.single_apply, Fin.natAdd_inj]

@[simp]
theorem phasePack_single_addNat {d : ℕ} (i : Fin d) (r : ℝ) :
    phasePack d (0, EuclideanSpace.single i r) =
      EuclideanSpace.single (i.addNat d) r := by
  simpa using phasePack_single_natAdd i r

/-- `phasePack d` preserves Lebesgue measure `(volume.prod volume) → volume`. -/
theorem measurePreserving_phasePack (d : ℕ) :
    MeasurePreserving (phasePack d) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (WithLp.toLp 2 :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) volume volume :=
    WithLp.volume_preserving_toLp _ _
  have h2 : MeasurePreserving (phaseLinearIso d) volume volume :=
    (phaseLinearIso d).measurePreserving
  have hcomp : ⇑(phasePack d) = ⇑(phaseLinearIso d) ∘ WithLp.toLp 2 := by
    ext q i; simp [phasePack_def]
  rw [hcomp]
  convert h2.comp h1

/-- `phaseUnpack d` preserves Lebesgue measure `volume → (volume.prod volume)`. -/
theorem measurePreserving_phaseUnpack (d : ℕ) :
    MeasurePreserving (phaseUnpack d) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (phaseLinearIso d).symm volume volume :=
    (phaseLinearIso d).symm.measurePreserving
  have h2 : MeasurePreserving (WithLp.ofLp :
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) volume volume :=
    WithLp.volume_preserving_ofLp _ _
  have hcomp : ⇑(phaseUnpack d) = WithLp.ofLp ∘ ⇑(phaseLinearIso d).symm := by
    ext z i <;> simp [phaseUnpack, phasePack, phaseLinearIso]
  rw [hcomp]
  convert h2.comp h1

end PhaseSpace

/-! ### Underdamped Langevin Diffusion (`eq:ULD`): drift, matrices, and `uldFlow` -/

section ULDFlow

/-- Noise amplitude `√(2 γ u)` for the underdamped Langevin diffusion (`eq:ULD`). -/
def langevinSigma (γ u : ℝ) : ℝ := Real.sqrt (2 * γ * u)

theorem langevinSigma_def (γ u : ℝ) : langevinSigma γ u = Real.sqrt (2 * γ * u) := by
  rw [langevinSigma]

theorem langevinSigma_nonneg (γ u : ℝ) : 0 ≤ langevinSigma γ u := by
  rw [langevinSigma_def]; exact Real.sqrt_nonneg _

theorem langevinSigma_sq {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) :
    langevinSigma γ u ^ 2 = 2 * γ * u := by
  rw [langevinSigma_def]; exact Real.sq_sqrt (by positivity)

/-- ULD drift vector field `(x, v) ↦ (v, -γ v - u ∇f(x))` on `Euc(d + d)` (`eq:ULD`). -/
def uldDrift {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin (d + d)) :=
  phasePack d (phaseSnd d z, -γ • phaseSnd d z - u • gradient f (phaseFst d z))

theorem uldDrift_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ) :
    uldDrift f γ u = fun z ↦
      phasePack d (phaseSnd d z, -γ • phaseSnd d z - u • gradient f (phaseFst d z)) := by
  ext z; rw [uldDrift]

@[simp]
theorem uldDrift_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    uldDrift f γ u z =
      phasePack d (phaseSnd d z, -γ • phaseSnd d z - u • gradient f (phaseFst d z)) := by
  rw [uldDrift]

theorem phaseFst_uldDrift {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseFst d (uldDrift f γ u z) = phaseSnd d z := by
  rw [uldDrift_apply, phaseFst_phasePack]

theorem phaseSnd_uldDrift {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseSnd d (uldDrift f γ u z) = -γ • phaseSnd d z - u • gradient f (phaseFst d z) := by
  rw [uldDrift_apply, phaseSnd_phasePack]

/-- Global Lipschitz constant for `uldDrift f γ u` under `(A.2)`. -/
theorem lipschitzWith_uldDrift {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ) :
    LipschitzWith (1 + |γ| + |u| * M₁).toNNReal (uldDrift f γ u) := by
  have hL : 0 ≤ 1 + |γ| + |u| * M₁ := by positivity [ha2.nonneg]
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]
  have hsub : uldDrift f γ u z₁ - uldDrift f γ u z₂ =
      phasePack d (phaseSnd d (z₁ - z₂),
        -γ • phaseSnd d (z₁ - z₂) - u • (gradient f (phaseFst d z₁) -
          gradient f (phaseFst d z₂))) := by
    rw [uldDrift_apply, uldDrift_apply, ← map_sub]
    congr 1
    ext <;> simp [map_sub, smul_sub]; abel
  rw [hsub]
  refine (norm_phasePack_le _ _).trans ?_
  have h1 : ‖phaseSnd d (z₁ - z₂)‖ ≤ ‖z₁ - z₂‖ := norm_phaseSnd_le _
  have h2 : ‖-γ • phaseSnd d (z₁ - z₂) -
      u • (gradient f (phaseFst d z₁) - gradient f (phaseFst d z₂))‖ ≤
      |γ| * ‖z₁ - z₂‖ + |u| * M₁ * ‖z₁ - z₂‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg γ)
    · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)
      calc ‖gradient f (phaseFst d z₁) - gradient f (phaseFst d z₂)‖
          ≤ M₁ * ‖phaseFst d z₁ - phaseFst d z₂‖ := ha2.lipschitz _ _
        _ = M₁ * ‖phaseFst d (z₁ - z₂)‖ := by rw [← map_sub]
        _ ≤ M₁ * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left (norm_phaseFst_le _) ha2.nonneg
  linarith

/-- Diffusion matrix `A = blockDiag(0, (γ * u) I_d)` on `Fin (d + d)` for `eq:ULD`. -/
def uldDiffMatrix (d : ℕ) (γ u : ℝ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.diagonal fun i : Fin (d + d) ↦ if d ≤ (i : ℕ) then γ * u else 0

theorem uldDiffMatrix_def (d : ℕ) (γ u : ℝ) :
    uldDiffMatrix d γ u = Matrix.diagonal fun i : Fin (d + d) ↦ if d ≤ (i : ℕ) then γ * u else 0 :=
  by rw [uldDiffMatrix]

theorem uldDiffMatrix_posSemidef (d : ℕ) {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) :
    (uldDiffMatrix d γ u).PosSemidef := by
  rw [uldDiffMatrix_def]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  split_ifs <;> positivity

theorem uldDiffMatrix_isSymm (d : ℕ) (γ u : ℝ) : (uldDiffMatrix d γ u).IsSymm := by
  rw [uldDiffMatrix_def]
  exact Matrix.isSymm_diagonal _

theorem diffSqrt_uldDiffMatrix (d : ℕ) {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) :
    diffSqrt (uldDiffMatrix d γ u) =
      Matrix.diagonal fun i : Fin (d + d) ↦ if d ≤ (i : ℕ) then langevinSigma γ u else 0 := by
  rw [diffSqrt_def, uldDiffMatrix_def]
  refine CFC.sqrt_unique
    (a := (2 : ℝ) • Matrix.diagonal (fun i : Fin (d + d) ↦ if d ≤ (i : ℕ) then γ * u else 0))
    (b := Matrix.diagonal (fun i : Fin (d + d) ↦ if d ≤ (i : ℕ) then langevinSigma γ u else 0))
    ?_ ?_
  · rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hdi : d ≤ (i : ℕ)
      · simp [hdi, ← sq, langevinSigma_sq hγ hu]; ring
      · simp [hdi]
    · simp [hij]
  · refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).nonneg
    split_ifs
    · exact langevinSigma_nonneg γ u
    · exact le_rfl

theorem toEuclideanLin_diffSqrt_uldDiffMatrix_phasePack (d : ℕ) {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (diffSqrt (uldDiffMatrix d γ u)) (phasePack d (w₁, w₂)) =
      phasePack d (0, langevinSigma γ u • w₂) := by
  rw [diffSqrt_uldDiffMatrix d hγ hu]
  ext k
  rcases h : finSumFinEquiv.symm k with a | b
  · have hk : k = Fin.castAdd d a := by
      simpa [finSumFinEquiv_apply_left] using congrArg finSumFinEquiv h
    subst hk
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  · have hk : k = Fin.natAdd d b := by
      simpa [finSumFinEquiv_apply_right] using congrArg finSumFinEquiv h
    subst hk
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Rectangular dispersion matrix `B : Fin (d + d) × Fin d` mapping `w ↦ phasePack (0, σ • w)`. -/
def uldDispMatrix (d : ℕ) (γ u : ℝ) : Matrix (Fin (d + d)) (Fin d) ℝ :=
  Matrix.of fun (i : Fin (d + d)) (j : Fin d) ↦
    if (i : ℕ) = d + (j : ℕ) then langevinSigma γ u else 0

theorem uldDispMatrix_def (d : ℕ) (γ u : ℝ) :
    uldDispMatrix d γ u = Matrix.of fun (i : Fin (d + d)) (j : Fin d) ↦
      if (i : ℕ) = d + (j : ℕ) then langevinSigma γ u else 0 := by
  rw [uldDispMatrix]

theorem toEuclideanLin_uldDispMatrix (d : ℕ) (γ u : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (uldDispMatrix d γ u) w =
      phasePack d (0, langevinSigma γ u • w) := by
  ext k
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, uldDispMatrix_def]
  rcases h : finSumFinEquiv.symm k with a | b
  · have hk : k = Fin.castAdd d a := by
      simpa [finSumFinEquiv_apply_left] using congrArg finSumFinEquiv h
    subst hk
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.val_castAdd,
      phasePack_apply_castAdd, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (a : ℕ) ≠ d + (j : ℕ) := by omega
    simp [hne]
  · have hk : k = Fin.natAdd d b := by
      simpa [finSumFinEquiv_apply_right] using congrArg finSumFinEquiv h
    subst hk
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.val_natAdd,
      phasePack_apply_natAdd, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      have hne : (b : ℕ) ≠ (j : ℕ) := fun h ↦ hjb (Fin.ext h.symm)
      simp [hne]
    · intro hb; exact absurd (Finset.mem_univ b) hb

theorem trace_transpose_mul_uldDispMatrix (d : ℕ) (γ u : ℝ) :
    Matrix.trace ((uldDispMatrix d γ u).transpose * uldDispMatrix d γ u) =
      (d : ℝ) * langevinSigma γ u ^ 2 := by
  rw [trace_transpose_mul_self_eq_sum_sq, uldDispMatrix_def]
  have hcol : ∀ j : Fin d, ∑ i : Fin (d + d),
      (if (i : ℕ) = d + (j : ℕ) then langevinSigma γ u else 0) ^ 2 =
      langevinSigma γ u ^ 2 := fun j ↦ by
    rw [Finset.sum_eq_single (Fin.natAdd d j)]
    · simp [Nat.add_comm]
    · intro i _ hij
      have hne : (i : ℕ) ≠ d + (j : ℕ) := fun h ↦
        hij (Fin.ext (by simp; omega))
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  rw [Finset.sum_comm]
  simp only [Matrix.of_apply, hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Pathwise strong solution flow `(x_t, v_t)` (packed in `Euc(d + d)`) of ULD (`eq:ULD`). -/
def uldFlow {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin (d + d)) :=
  pathwiseFlow (uldDrift f γ u) (fun s ↦ phasePack d (0, langevinSigma γ u • W s ω))
    (phasePack d (x₀ ω, v₀ ω)) t

/-- Position component `x_t` of the ULD pathwise flow. -/
def uldPos {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  phaseFst d (uldFlow f γ u W x₀ v₀ t ω)

/-- Momentum component `v_t` of the ULD pathwise flow. -/
def uldVel {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  phaseSnd d (uldFlow f γ u W x₀ v₀ t ω)

theorem uldFlow_def {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) :
    uldFlow f γ u W x₀ v₀ t ω =
      pathwiseFlow (uldDrift f γ u) (fun s ↦ phasePack d (0, langevinSigma γ u • W s ω))
        (phasePack d (x₀ ω, v₀ ω)) t := by
  rw [uldFlow]

theorem uldPos_def {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) :
    uldPos f γ u W x₀ v₀ t ω = phaseFst d (uldFlow f γ u W x₀ v₀ t ω) := by
  rw [uldPos]

theorem uldVel_def {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) :
    uldVel f γ u W x₀ v₀ t ω = phaseSnd d (uldFlow f γ u W x₀ v₀ t ω) := by
  rw [uldVel]

@[simp]
theorem phasePack_uldPos_uldVel {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ u : ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) :
    phasePack d (uldPos f γ u W x₀ v₀ t ω, uldVel f γ u W x₀ v₀ t ω) =
      uldFlow f γ u W x₀ v₀ t ω := by
  rw [uldPos_def, uldVel_def, phasePack_phaseFst_phaseSnd]

@[simp]
theorem uldFlow_zero {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) :
    uldFlow f γ u W x₀ v₀ 0 ω = phasePack d (x₀ ω, v₀ ω) := by
  rw [uldFlow_def, pathwiseFlow_zero]

@[simp]
theorem uldPos_zero {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) :
    uldPos f γ u W x₀ v₀ 0 ω = x₀ ω := by
  rw [uldPos_def, uldFlow_zero, phaseFst_phasePack]

@[simp]
theorem uldVel_zero {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) :
    uldVel f γ u W x₀ v₀ 0 ω = v₀ ω := by
  rw [uldVel_def, uldFlow_zero, phaseSnd_phasePack]

theorem continuous_uldFlow {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun s ↦ W s ω))
    (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    Continuous (fun t ↦ uldFlow f γ u W x₀ v₀ t ω) := by
  rw [show (fun t ↦ uldFlow f γ u W x₀ v₀ t ω) = fun t ↦ pathwiseFlow (uldDrift f γ u)
    (fun s ↦ phasePack d (0, langevinSigma γ u • W s ω)) (phasePack d (x₀ ω, v₀ ω)) t from
    funext fun t ↦ uldFlow_def f γ u W x₀ v₀ t ω]
  refine continuous_pathwiseFlow _ ?_ _
  exact (phasePack d).continuous.comp
    (continuous_const.prodMk ((hW ω).const_smul (langevinSigma γ u)))

theorem continuous_uldPos {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun s ↦ W s ω))
    (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    Continuous (fun t ↦ uldPos f γ u W x₀ v₀ t ω) := by
  rw [show (fun t ↦ uldPos f γ u W x₀ v₀ t ω) =
    fun t ↦ phaseFst d (uldFlow f γ u W x₀ v₀ t ω) from funext fun _ ↦ uldPos_def _ _ _ _ _ _ _ _]
  exact (phaseFst d).continuous.comp (continuous_uldFlow f γ u hW x₀ v₀ ω)

theorem continuous_uldVel {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun s ↦ W s ω))
    (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    Continuous (fun t ↦ uldVel f γ u W x₀ v₀ t ω) := by
  rw [show (fun t ↦ uldVel f γ u W x₀ v₀ t ω) =
    fun t ↦ phaseSnd d (uldFlow f γ u W x₀ v₀ t ω) from funext fun _ ↦ uldVel_def _ _ _ _ _ _ _ _]
  exact (phaseSnd d).continuous.comp (continuous_uldFlow f γ u hW x₀ v₀ ω)

/-- Cocycle / semigroup shift identity for `uldFlow`. -/
theorem uldFlow_add {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ ω, Continuous (fun s ↦ W s ω)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (h t : ℝ) (ω : Ω) :
    uldFlow f γ u W x₀ v₀ (h + t) ω =
      uldFlow f γ u (fun s η ↦ W (h + s) η - W h η)
        (uldPos f γ u W x₀ v₀ h) (uldVel f γ u W x₀ v₀ h) t ω := by
  rw [uldFlow_def, uldFlow_def]
  have hw : Continuous (fun s ↦ phasePack d (0, langevinSigma γ u • W s ω)) :=
    (phasePack d).continuous.comp (continuous_const.prodMk ((hW ω).const_smul (langevinSigma γ u)))
  rw [pathwiseFlow_add (lipschitzWith_uldDrift ha2 γ u) hw]
  simp only [phasePack_uldPos_uldVel]
  congr 1
  funext s
  rw [← (phasePack d).map_sub]
  simp [Prod.mk_sub_mk, smul_sub]

theorem uldPos_add {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ ω, Continuous (fun s ↦ W s ω)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (h t : ℝ) (ω : Ω) :
    uldPos f γ u W x₀ v₀ (h + t) ω =
      uldPos f γ u (fun s η ↦ W (h + s) η - W h η)
        (uldPos f γ u W x₀ v₀ h) (uldVel f γ u W x₀ v₀ h) t ω := by
  simp only [uldPos_def, uldFlow_add ha2 γ u hW x₀ v₀ h t ω]

theorem uldVel_add {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ ω, Continuous (fun s ↦ W s ω)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (h t : ℝ) (ω : Ω) :
    uldVel f γ u W x₀ v₀ (h + t) ω =
      uldVel f γ u (fun s η ↦ W (h + s) η - W h η)
        (uldPos f γ u W x₀ v₀ h) (uldVel f γ u W x₀ v₀ h) t ω := by
  simp only [uldVel_def, uldFlow_add ha2 γ u hW x₀ v₀ h t ω]

/-- Coupled integral equation predicate (`eq:ULD`) on `[0, T]` with initial condition
`(x₀, v₀)`. -/
def SolvesULD {Ω : Type*} {d : ℕ} (T : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ ω, ContinuousOn (fun t ↦ x t ω) (Icc 0 T)) ∧
  (∀ ω, ContinuousOn (fun t ↦ v t ω) (Icc 0 T)) ∧
  ∀ ω, ∀ t ∈ Icc 0 T,
    x t ω = x₀ ω + (∫ s in (0 : ℝ)..t, v s ω) ∧
    v t ω = v₀ ω - γ • (∫ s in (0 : ℝ)..t, v s ω) -
      u • (∫ s in (0 : ℝ)..t, gradient f (x s ω)) +
      Real.sqrt (2 * γ * u) • (W t ω - W 0 ω)

theorem solvesULD_def {Ω : Type*} {d : ℕ} (T : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    (x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    SolvesULD T f γ u W x₀ v₀ x v =
      ((∀ ω, ContinuousOn (fun t ↦ x t ω) (Icc 0 T)) ∧
      (∀ ω, ContinuousOn (fun t ↦ v t ω) (Icc 0 T)) ∧
      ∀ ω, ∀ t ∈ Icc 0 T,
        x t ω = x₀ ω + (∫ s in (0 : ℝ)..t, v s ω) ∧
        v t ω = v₀ ω - γ • (∫ s in (0 : ℝ)..t, v s ω) -
          u • (∫ s in (0 : ℝ)..t, gradient f (x s ω)) +
          Real.sqrt (2 * γ * u) • (W t ω - W 0 ω)) := by
  rw [SolvesULD]

@[simp, grind =]
theorem solvesULD_iff {Ω : Type*} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)} :
    SolvesULD T f γ u W x₀ v₀ x v ↔
      ((∀ ω, ContinuousOn (fun t ↦ x t ω) (Icc 0 T)) ∧
      (∀ ω, ContinuousOn (fun t ↦ v t ω) (Icc 0 T)) ∧
      ∀ ω, ∀ t ∈ Icc 0 T,
        x t ω = x₀ ω + (∫ s in (0 : ℝ)..t, v s ω) ∧
        v t ω = v₀ ω - γ • (∫ s in (0 : ℝ)..t, v s ω) -
          u • (∫ s in (0 : ℝ)..t, gradient f (x s ω)) +
          Real.sqrt (2 * γ * u) • (W t ω - W 0 ω)) := by
  rw [solvesULD_def]

theorem SolvesULD.vel_eq_of_init_zero {Ω : Type*} {d : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v) {ω : Ω} (hW0 : W 0 ω = 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    v t ω = v₀ ω - γ • (∫ s in (0 : ℝ)..t, v s ω) -
      u • (∫ s in (0 : ℝ)..t, gradient f (x s ω)) +
      Real.sqrt (2 * γ * u) • W t ω := by
  have h := ((solvesULD_iff.mp hsol).2.2 ω t ht).2
  simpa [hW0] using h

private lemma continuous_gradient_of_a2 {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) : Continuous (gradient f) :=
  (LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M₁ ha2.nonneg]
    exact ha2.lipschitz a b).continuous

/-- `(uldPos, uldVel)` solves `SolvesULD T f γ u W x₀ v₀` under `(A.2)`. -/
theorem solvesULD_uldPos_uldVel {Ω : Type*} {d : ℕ} (T : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun s ↦ W s ω))
    (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    SolvesULD T f γ u W x₀ v₀ (uldPos f γ u W x₀ v₀) (uldVel f γ u W x₀ v₀) := by
  rw [solvesULD_iff]
  refine ⟨fun ω ↦ (continuous_uldPos f γ u hW x₀ v₀ ω).continuousOn,
    fun ω ↦ (continuous_uldVel f γ u hW x₀ v₀ ω).continuousOn, fun ω t _ ↦ ?_⟩
  have hw : Continuous (fun s ↦ phasePack d (0, langevinSigma γ u • W s ω)) :=
    (phasePack d).continuous.comp (continuous_const.prodMk ((hW ω).const_smul (langevinSigma γ u)))
  have heq : uldFlow f γ u W x₀ v₀ t ω =
      phasePack d (x₀ ω, v₀ ω) +
        (∫ s in (0 : ℝ)..t, uldDrift f γ u (uldFlow f γ u W x₀ v₀ s ω)) +
        (phasePack d (0, langevinSigma γ u • W t ω) -
          phasePack d (0, langevinSigma γ u • W 0 ω)) := by
    have h0 := pathwiseFlow_eq_integral (lipschitzWith_uldDrift ha2 γ u) hw
      (phasePack d (x₀ ω, v₀ ω)) t
    simpa only [← uldFlow_def] using h0
  have hflow_cont : Continuous (fun s ↦ uldDrift f γ u (uldFlow f γ u W x₀ v₀ s ω)) :=
    (lipschitzWith_uldDrift ha2 γ u).continuous.comp (continuous_uldFlow f γ u hW x₀ v₀ ω)
  have hint_vel : IntervalIntegrable (fun s ↦ uldVel f γ u W x₀ v₀ s ω) volume 0 t :=
    (continuous_uldVel f γ u hW x₀ v₀ ω).intervalIntegrable 0 t
  have hint_grad : IntervalIntegrable
      (fun s ↦ gradient f (uldPos f γ u W x₀ v₀ s ω)) volume 0 t :=
    ((continuous_gradient_of_a2 ha2).comp
      (continuous_uldPos f γ u hW x₀ v₀ ω)).intervalIntegrable 0 t
  have hfst := congrArg (phaseFst d) heq
  have hsnd := congrArg (phaseSnd d) heq
  have hfst' : uldPos f γ u W x₀ v₀ t ω = x₀ ω +
      phaseFst d (∫ s in (0 : ℝ)..t, uldDrift f γ u (uldFlow f γ u W x₀ v₀ s ω)) := by
    rw [uldPos_def]
    simpa [map_add, map_sub, phaseFst_phasePack] using hfst
  have hsnd' : uldVel f γ u W x₀ v₀ t ω = v₀ ω +
      phaseSnd d (∫ s in (0 : ℝ)..t, uldDrift f γ u (uldFlow f γ u W x₀ v₀ s ω)) +
      langevinSigma γ u • (W t ω - W 0 ω) := by
    rw [uldVel_def]
    simpa [map_add, map_sub, phaseSnd_phasePack, smul_sub] using hsnd
  have hfst_comm : phaseFst d (∫ s in (0 : ℝ)..t, uldDrift f γ u (uldFlow f γ u W x₀ v₀ s ω)) =
      ∫ s in (0 : ℝ)..t, uldVel f γ u W x₀ v₀ s ω := by
    rw [← (phaseFst d).intervalIntegral_comp_comm (hflow_cont.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [uldVel_def]
  have hsnd_comm : phaseSnd d (∫ s in (0 : ℝ)..t, uldDrift f γ u (uldFlow f γ u W x₀ v₀ s ω)) =
      -(γ • (∫ s in (0 : ℝ)..t, uldVel f γ u W x₀ v₀ s ω)) -
        u • (∫ s in (0 : ℝ)..t, gradient f (uldPos f γ u W x₀ v₀ s ω)) := by
    rw [← (phaseSnd d).intervalIntegral_comp_comm (hflow_cont.intervalIntegrable 0 t)]
    have heq_s : (fun s ↦ phaseSnd d (uldDrift f γ u (uldFlow f γ u W x₀ v₀ s ω))) =
        fun s ↦ -(γ • uldVel f γ u W x₀ v₀ s ω) -
          u • gradient f (uldPos f γ u W x₀ v₀ s ω) := by
      ext s i
      simp [uldPos_def, uldVel_def]
    have hi_v : IntervalIntegrable (fun s ↦ -(γ • uldVel f γ u W x₀ v₀ s ω)) volume 0 t :=
      (hint_vel.smul γ).neg
    have hi_g : IntervalIntegrable
        (fun s ↦ u • gradient f (uldPos f γ u W x₀ v₀ s ω)) volume 0 t :=
      hint_grad.smul u
    rw [heq_s, intervalIntegral.integral_sub hi_v hi_g, intervalIntegral.integral_neg,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  rw [hfst_comm] at hfst'
  rw [hsnd_comm, langevinSigma_def] at hsnd'
  refine ⟨hfst', ?_⟩
  rw [hsnd']
  abel

/-- Pathwise uniqueness on `[0, T]` for `SolvesULD` under `(A.2)`. -/
theorem eqOn_of_solvesULD {Ω : Type*} {d : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {x₀ v₀ x₁ v₁ x₂ v₂ : _}
    (h₁ : SolvesULD T f γ u W x₀ v₀ x₁ v₁) (h₂ : SolvesULD T f γ u W x₀ v₀ x₂ v₂) (ω : Ω) :
    EqOn (fun t ↦ x₁ t ω) (fun t ↦ x₂ t ω) (Icc 0 T) ∧
      EqOn (fun t ↦ v₁ t ω) (fun t ↦ v₂ t ω) (Icc 0 T) := by
  have to_add : ∀ {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)},
      SolvesULD T f γ u W x₀ v₀ x v →
      SolvesAdditiveIntegralEqOn T (uldDrift f γ u)
        (fun s ↦ phasePack d (0, langevinSigma γ u • W s ω))
        (phasePack d (x₀ ω, v₀ ω)) (fun s ↦ phasePack d (x s ω, v s ω)) := by
    intro x v hsol
    rcases (solvesULD_iff.mp hsol) with ⟨hx_c, hv_c, heq⟩
    rw [solvesAdditiveIntegralEqOn_iff]
    refine ⟨(phasePack d).continuous.comp_continuousOn ((hx_c ω).prodMk (hv_c ω)),
      fun t ht ↦ ?_⟩
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have hxt : ContinuousOn (fun s ↦ x s ω) (uIcc 0 t) := (hx_c ω).mono hsub
    have hvt : ContinuousOn (fun s ↦ v s ω) (uIcc 0 t) := (hv_c ω).mono hsub
    have hiv : IntervalIntegrable (fun s ↦ v s ω) volume 0 t := hvt.intervalIntegrable
    have hig : IntervalIntegrable (fun s ↦ gradient f (x s ω)) volume 0 t :=
      ((continuous_gradient_of_a2 ha2).comp_continuousOn hxt).intervalIntegrable
    have hid : IntervalIntegrable (fun s ↦ uldDrift f γ u (phasePack d (x s ω, v s ω)))
        volume 0 t :=
      ((lipschitzWith_uldDrift ha2 γ u).continuous.comp_continuousOn
        ((phasePack d).continuous.comp_continuousOn (hxt.prodMk hvt))).intervalIntegrable
    have hpack : ∫ s in (0 : ℝ)..t, uldDrift f γ u (phasePack d (x s ω, v s ω)) =
        phasePack d (∫ s in (0 : ℝ)..t, v s ω,
          -(γ • (∫ s in (0 : ℝ)..t, v s ω)) - u • (∫ s in (0 : ℝ)..t, gradient f (x s ω))) := by
      rw [← phasePack_phaseFst_phaseSnd
        (∫ s in (0 : ℝ)..t, uldDrift f γ u (phasePack d (x s ω, v s ω)))]
      refine congrArg (phasePack d) (Prod.ext ?_ ?_)
      · rw [← (phaseFst d).intervalIntegral_comp_comm hid]
        exact intervalIntegral.integral_congr fun s _ ↦ by simp
      · rw [← (phaseSnd d).intervalIntegral_comp_comm hid]
        have heqs : (fun s ↦ phaseSnd d (uldDrift f γ u (phasePack d (x s ω, v s ω)))) =
            fun s ↦ -(γ • v s ω) - u • gradient f (x s ω) := by
          ext s j; simp
        have hi_v : IntervalIntegrable (fun s ↦ -(γ • v s ω)) volume 0 t := (hiv.smul γ).neg
        have hi_g : IntervalIntegrable (fun s ↦ u • gradient f (x s ω)) volume 0 t := hig.smul u
        rw [heqs, intervalIntegral.integral_sub hi_v hi_g, intervalIntegral.integral_neg,
          intervalIntegral.integral_smul, intervalIntegral.integral_smul]
    rw [hpack]
    rcases heq ω t ht with ⟨hx_eq, hv_eq⟩
    rw [← map_sub, ← map_add, ← map_add]
    refine congrArg (phasePack d) (Prod.ext ?_ ?_)
    · simp [hx_eq]
    · simp only [hv_eq, langevinSigma_def, Prod.snd_add, Prod.snd_sub, smul_sub]
      abel
  have heq_flow := eqOn_of_solvesAdditiveIntegralEqOn
    (NNReal.coe_nonneg _)
    (lipschitzWith_uldDrift ha2 γ u).continuous
    (lipschitzWith_uldDrift ha2 γ u).norm_sub_le (to_add h₁) (to_add h₂)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa using congrArg (phaseFst d) (heq_flow ht)
  · simpa using congrArg (phaseSnd d) (heq_flow ht)

theorem eqOn_uldPos_of_solvesULD {Ω : Type*} {d : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun s ↦ W s ω))
    {x₀ v₀ x v : _} (hsol : SolvesULD T f γ u W x₀ v₀ x v) (ω : Ω) :
    EqOn (fun t ↦ x t ω) (fun t ↦ uldPos f γ u W x₀ v₀ t ω) (Icc 0 T) :=
  (eqOn_of_solvesULD ha2 γ u hsol (solvesULD_uldPos_uldVel T ha2 γ u hW x₀ v₀) ω).1

theorem eqOn_uldVel_of_solvesULD {Ω : Type*} {d : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun s ↦ W s ω))
    {x₀ v₀ x v : _} (hsol : SolvesULD T f γ u W x₀ v₀ x v) (ω : Ω) :
    EqOn (fun t ↦ v t ω) (fun t ↦ uldVel f γ u W x₀ v₀ t ω) (Icc 0 T) :=
  (eqOn_of_solvesULD ha2 γ u hsol (solvesULD_uldPos_uldVel T ha2 γ u hW x₀ v₀) ω).2

end ULDFlow

/-! ### Adaptedness (`ℱ_t`-measurability), `MemLp`, and Kolmogorov expectation -/

section MeasurabilityAndExpectation

private noncomputable def picardIter {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ₁ : E → E) (w : ℝ → Ω → E) (x₀ : Ω → E) : ℕ → ℝ → Ω → E
  | 0, s, ω => x₀ ω + (w s ω - w 0 ω)
  | n + 1, s, ω =>
      x₀ ω + (∫ r in (0 : ℝ)..s, φ₁ (picardIter φ₁ w x₀ n r ω)) + (w s ω - w 0 ω)

/-- Picard-iteration proof that `pathwiseFlow` is measurable with respect to any monotone
filtration `m` to which `x₀` (`m 0`) and `w s - w 0` (`m s`) are adapted. -/
theorem measurable_pathwiseFlow_filtration {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {m : ℝ → MeasurableSpace Ω} (hm_mono : Monotone m)
    {φ₁ : E → E} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {w : ℝ → Ω → E} (hw_cont : ∀ ω, Continuous (fun t ↦ w t ω))
    (hw_meas : ∀ s ≥ 0, Measurable[m s] (fun ω ↦ w s ω - w 0 ω))
    {x₀ : Ω → E} (hx₀ : Measurable[m 0] x₀) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[m t] (fun ω ↦ pathwiseFlow φ₁ (fun s ↦ w s ω) (x₀ ω) t) := by
  have hΦ_cont : ∀ n ω, Continuous (fun s ↦ picardIter φ₁ w x₀ n s ω) := by
    intro n
    induction n with
    | zero =>
        intro ω
        exact continuous_const.add ((hw_cont ω).sub continuous_const)
    | succ n ih =>
        intro ω
        have hint : Continuous (fun s ↦ ∫ r in (0 : ℝ)..s, φ₁ (picardIter φ₁ w x₀ n r ω)) :=
          intervalIntegral.continuous_primitive
            (fun a b ↦ (hφ₁.continuous.comp (ih ω)).intervalIntegrable a b) 0
        exact (continuous_const.add hint).add ((hw_cont ω).sub continuous_const)
  have hΦ_meas : ∀ n, ∀ s ∈ Icc 0 t, Measurable[m t] (picardIter φ₁ w x₀ n s) := by
    intro n
    induction n with
    | zero =>
        intro s hs
        exact (hx₀.mono (hm_mono ht) le_rfl).add
          ((hw_meas s hs.1).mono (hm_mono hs.2) le_rfl)
    | succ n ih =>
        intro s hs
        have hint : Measurable[m t]
            (fun ω ↦ ∫ r in (0 : ℝ)..s, φ₁ (picardIter φ₁ w x₀ n r ω)) :=
          measurable_intervalIntegral_of_continuous_of_measurable hs.1
            (fun ω ↦ hφ₁.continuous.comp (hΦ_cont n ω))
            (fun r hr ↦ hφ₁.continuous.measurable.comp (ih r ⟨hr.1, hr.2.trans hs.2⟩))
        exact ((hx₀.mono (hm_mono ht) le_rfl).add hint).add
          ((hw_meas s hs.1).mono (hm_mono hs.2) le_rfl)
  have h_tend : ∀ ω, Tendsto (fun n ↦ picardIter φ₁ w x₀ n t ω) atTop
      (𝓝 (pathwiseFlow φ₁ (fun s ↦ w s ω) (x₀ ω) t)) := by
    intro ω
    let γ : ℝ → E := pathwiseFlow φ₁ (fun s ↦ w s ω) (x₀ ω)
    have hγ_cont : Continuous γ := continuous_pathwiseFlow φ₁ (hw_cont ω) (x₀ ω)
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
      ((hΦ_cont 0 ω).sub hγ_cont).norm.continuousOn
    let M : ℝ := max M₀ 0
    have h_bd : ∀ n, ∀ s ∈ Icc 0 t,
        ‖picardIter φ₁ w x₀ n s ω - γ s‖ ≤ M * ((K : ℝ) * s) ^ n / (n.factorial : ℝ) := by
      intro n
      induction n with
      | zero =>
          intro s hs
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
          have h := hM₀ s hs
          rw [Real.norm_of_nonneg (norm_nonneg _)] at h
          exact h.trans (le_max_left _ _)
      | succ n ih =>
          intro s hs
          have heq_γ : γ s = (x₀ ω + ∫ r in (0 : ℝ)..s, φ₁ (γ r)) + (w s ω - w 0 ω) :=
            pathwiseFlow_eq_integral hφ₁ (hw_cont ω) (x₀ ω) s
          have hsub : picardIter φ₁ w x₀ (n + 1) s ω - γ s =
              ∫ r in (0 : ℝ)..s, (φ₁ (picardIter φ₁ w x₀ n r ω) - φ₁ (γ r)) := by
            have h1 : picardIter φ₁ w x₀ (n + 1) s ω - γ s =
                (∫ r in (0 : ℝ)..s, φ₁ (picardIter φ₁ w x₀ n r ω)) -
                  (∫ r in (0 : ℝ)..s, φ₁ (γ r)) := by
              change (x₀ ω + ∫ r in (0 : ℝ)..s, φ₁ (picardIter φ₁ w x₀ n r ω)) +
                  (w s ω - w 0 ω) - γ s = _
              rw [heq_γ]
              abel
            have hi1 : IntervalIntegrable (fun r ↦ φ₁ (picardIter φ₁ w x₀ n r ω)) volume 0 s :=
              (hφ₁.continuous.comp (hΦ_cont n ω)).intervalIntegrable 0 s
            have hi2 : IntervalIntegrable (fun r ↦ φ₁ (γ r)) volume 0 s :=
              (hφ₁.continuous.comp hγ_cont).intervalIntegrable 0 s
            rw [h1, ← intervalIntegral.integral_sub hi1 hi2]
          rw [hsub]
          have hi_rhs : IntervalIntegrable
              (fun r ↦ (M * (K : ℝ) ^ (n + 1) / (n.factorial : ℝ)) * r ^ n) volume 0 s :=
            (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 s
          calc ‖∫ r in (0 : ℝ)..s, (φ₁ (picardIter φ₁ w x₀ n r ω) - φ₁ (γ r))‖
              ≤ ∫ r in (0 : ℝ)..s,
                  (M * (K : ℝ) ^ (n + 1) / (n.factorial : ℝ)) * r ^ n := by
                refine intervalIntegral.norm_integral_le_of_norm_le hs.1
                  (.of_forall fun r hr ↦ ?_) hi_rhs
                have hr_mem : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.trans hs.2⟩
                have h1 : ‖φ₁ (picardIter φ₁ w x₀ n r ω) - φ₁ (γ r)‖ ≤
                    (K : ℝ) * ‖picardIter φ₁ w x₀ n r ω - γ r‖ :=
                  hφ₁.norm_sub_le (picardIter φ₁ w x₀ n r ω) (γ r)
                have h2 := mul_le_mul_of_nonneg_left (ih r hr_mem) K.coe_nonneg
                refine h1.trans (h2.trans_eq ?_)
                rw [mul_pow, pow_succ]
                ring
            _ = (M * (K : ℝ) ^ (n + 1) / (n.factorial : ℝ)) *
                  (s ^ (n + 1) / ((n : ℝ) + 1)) := by
                rw [intervalIntegral.integral_const_mul, integral_pow,
                  zero_pow (Nat.succ_ne_zero n), sub_zero]
            _ = M * ((K : ℝ) * s) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
                rw [Nat.factorial_succ, mul_pow]
                push_cast
                have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp
    have h_lim0 : Tendsto (fun n : ℕ ↦ M * ((K : ℝ) * t) ^ n / (n.factorial : ℝ))
        atTop (𝓝 0) := by
      have h0 := (Real.summable_pow_div_factorial ((K : ℝ) * t)).tendsto_atTop_zero
      simpa [mul_div_assoc] using h0.const_mul M
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ h_bd n t ⟨ht, le_rfl⟩) h_lim0
  exact @measurable_of_tendsto_metrizable Ω E (m t) _ _ _ _ (fun n ↦ picardIter φ₁ w x₀ n t)
    (fun ω ↦ pathwiseFlow φ₁ (fun s ↦ w s ω) (x₀ ω) t)
    (fun n ↦ hΦ_meas n t ⟨ht, le_rfl⟩) (tendsto_pi_nhds.mpr h_tend)

/-- `uldFlow` is `ℱ t`-measurable for every `t : ℝ≥0` whenever `W` is `ℱ`-adapted with continuous
paths and `(x₀, v₀)` is `ℱ 0`-measurable. -/
theorem measurable_uldFlow_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adapt : Adapted ℱ (fun (t : ℝ≥0) ω ↦ W t ω))
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀) (t : ℝ≥0) :
    Measurable[ℱ t] (uldFlow f γ u W x₀ v₀ t) := by
  have hm_mono : Monotone (fun s : ℝ ↦ ℱ s.toNNReal) :=
    fun a b hab ↦ ℱ.mono (Real.toNNReal_mono hab)
  have hpack_meas : Measurable[(fun s : ℝ ↦ ℱ s.toNNReal) 0]
      (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) := by
    rw [show (fun s : ℝ ↦ ℱ s.toNNReal) 0 = ℱ 0 by simp]
    exact (phasePack d).continuous.measurable.comp (hx₀.prodMk hv₀)
  have hw_meas : ∀ s ≥ 0, Measurable[(fun s : ℝ ↦ ℱ s.toNNReal) s] (fun ω ↦
      phasePack d (0, langevinSigma γ u • W s ω) -
        phasePack d (0, langevinSigma γ u • W 0 ω)) := fun s hs ↦ by
    have hWs : Measurable[ℱ s.toNNReal] (W s) := by
      have hs' : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs
      have hm : Measurable[ℱ s.toNNReal] (fun ω ↦ W ((s.toNNReal : ℝ≥0) : ℝ) ω) :=
        hW_adapt s.toNNReal
      rwa [hs'] at hm
    have hW0 : Measurable[ℱ s.toNNReal] (W 0) :=
      (hW_adapt 0).mono (ℱ.mono bot_le) le_rfl
    exact ((phasePack d).continuous.measurable.comp
        (measurable_const.prodMk (hWs.const_smul (langevinSigma γ u)))).sub
      ((phasePack d).continuous.measurable.comp
        (measurable_const.prodMk (hW0.const_smul (langevinSigma γ u))))
  have h := measurable_pathwiseFlow_filtration (m := fun s : ℝ ↦ ℱ s.toNNReal) hm_mono
    (lipschitzWith_uldDrift ha2 γ u)
    (w := fun s ω ↦ phasePack d (0, langevinSigma γ u • W s ω))
    (fun ω ↦ (phasePack d).continuous.comp (continuous_const.prodMk
      ((hW_cont ω).const_smul (langevinSigma γ u))))
    hw_meas hpack_meas t.coe_nonneg
  rw [Real.toNNReal_coe] at h
  have heq : (fun ω ↦ pathwiseFlow (uldDrift f γ u)
      (fun s ↦ phasePack d (0, langevinSigma γ u • W s ω)) (phasePack d (x₀ ω, v₀ ω)) (t : ℝ)) =
      uldFlow f γ u W x₀ v₀ t :=
    funext fun ω ↦ (uldFlow_def f γ u W x₀ v₀ t ω).symm
  rwa [heq] at h

theorem measurable_uldFlow {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_meas : ∀ t : ℝ≥0, Measurable (W t))
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable x₀) (hv₀ : Measurable v₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable (uldFlow f γ u W x₀ v₀ t) := by
  let ℱconst : Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
    { seq := fun _ ↦ ‹MeasurableSpace Ω›
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ ↦ le_rfl }
  exact measurable_uldFlow_filtration ℱconst ha2 γ u hW_cont
    (fun s ↦ hW_meas s) hx₀ hv₀ ⟨t, ht⟩

theorem measurable_uldPos {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_meas : ∀ t : ℝ≥0, Measurable (W t))
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable x₀) (hv₀ : Measurable v₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable (uldPos f γ u W x₀ v₀ t) := by
  have h := (phaseFst d).continuous.measurable.comp
    (measurable_uldFlow ha2 γ u hW_cont hW_meas hx₀ hv₀ ht)
  rwa [show phaseFst d ∘ uldFlow f γ u W x₀ v₀ t = uldPos f γ u W x₀ v₀ t from
    funext fun _ ↦ (uldPos_def _ _ _ _ _ _ _ _).symm] at h

theorem measurable_uldVel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_meas : ∀ t : ℝ≥0, Measurable (W t))
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable x₀) (hv₀ : Measurable v₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable (uldVel f γ u W x₀ v₀ t) := by
  have h := (phaseSnd d).continuous.measurable.comp
    (measurable_uldFlow ha2 γ u hW_cont hW_meas hx₀ hv₀ ht)
  rwa [show phaseSnd d ∘ uldFlow f γ u W x₀ v₀ t = uldVel f γ u W x₀ v₀ t from
    funext fun _ ↦ (uldVel_def _ _ _ _ _ _ _ _).symm] at h

/-- `L^q` integrability (`1 ≤ q`) for `uldFlow`, `uldPos`, and `uldVel` under `(A.2)`. -/
theorem memLp_uldFlow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀_m : Measurable x₀) (hv₀_m : Measurable v₀)
    {q : ℝ} (hq : 1 ≤ q) (hx₀ : MemLp x₀ (ENNReal.ofReal q) P)
    (hv₀ : MemLp v₀ (ENNReal.ofReal q) P) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (uldFlow f γ u W x₀ v₀ t) (ENNReal.ofReal q) P := by
  let Y : ℝ → Ω → EuclideanSpace ℝ (Fin (d + d)) := fun s ω ↦
    uldFlow f γ u W x₀ v₀ (max 0 s) ω
  have hY_meas : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (continuous_uldFlow f γ u hW.continuous_path x₀ v₀ ω).comp
        (continuous_const.max continuous_id))
      (fun s ↦ measurable_uldFlow ha2 γ u hW.continuous_path (fun r ↦ hW.measurable_eval r)
        hx₀_m hv₀_m (le_max_left 0 s))
  have hY_proc : IsAdditiveNoiseProcess t (fun ω ↦ phasePack d (x₀ ω, v₀ ω))
      (uldDrift f γ u) id (uldDispMatrix d γ u) W Y := by
    rw [isAdditiveNoiseProcess_iff]
    refine ⟨fun ω ↦ ((continuous_uldFlow f γ u hW.continuous_path x₀ v₀ ω).comp
        (continuous_const.max continuous_id)).continuousOn, fun s hs ω ↦ ?_⟩
    dsimp only [Y]
    rw [max_eq_right hs.1, uldFlow_def]
    have hw : Continuous (fun r ↦ phasePack d (0, langevinSigma γ u • W r ω)) :=
      (phasePack d).continuous.comp
        (continuous_const.prodMk ((hW.continuous_path ω).const_smul (langevinSigma γ u)))
    rw [pathwiseFlow_eq_integral (lipschitzWith_uldDrift ha2 γ u) hw]
    rw [toEuclideanLin_uldDispMatrix, hW.init_zero ω, smul_zero]
    have h0 : phasePack d ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) = 0 :=
      (phasePack d).map_zero
    rw [h0, sub_zero]
    congr 2
    exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hs.1] at hr
      simp only [id_eq, uldFlow_def, max_eq_right hr.1]
  let K : ℝ≥0 := (1 + |γ| + |u| * M₁).toNNReal
  have hgrowth : ∀ z, ‖uldDrift f γ u z‖ ≤ ‖uldDrift f γ u 0‖ + (K : ℝ) * ‖z‖ := fun z ↦ by
    have h1 := (lipschitzWith_uldDrift ha2 γ u).norm_sub_le z 0
    have h2 := norm_sub_norm_le (uldDrift f γ u z) (uldDrift f γ u 0)
    simp only [sub_zero] at h1
    linarith
  have hξ : MemLp (fun ω ↦ ‖phasePack d (x₀ ω, v₀ ω)‖) (ENNReal.ofReal q) P := by
    refine (hx₀.norm.add hv₀.norm).mono'
      (((phasePack d).continuous.measurable.comp (hx₀_m.prodMk hv₀_m)).norm.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    change ‖‖phasePack d (x₀ ω, v₀ ω)‖‖ ≤ ‖x₀ ω‖ + ‖v₀ ω‖
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_phasePack_le (x₀ ω) (v₀ ω)
  have hnorm_mem := memLp_norm_of_isAdditiveNoiseProcess ht (norm_nonneg _) K.coe_nonneg hq
    hξ (lipschitzWith_uldDrift ha2 γ u).continuous.measurable hgrowth measurable_id
    (fun s hs ↦ ⟨hs.1, le_rfl⟩) hW hY_proc hY_meas ⟨ht, le_rfl⟩
  have hY_eq : (fun ω ↦ ‖Y t ω‖) = fun ω ↦ ‖uldFlow f γ u W x₀ v₀ t ω‖ :=
    funext fun ω ↦ by simp [Y, max_eq_right ht]
  rw [hY_eq] at hnorm_mem
  exact (memLp_norm_iff (measurable_uldFlow ha2 γ u hW.continuous_path
    (fun r ↦ hW.measurable_eval r) hx₀_m hv₀_m ht).aestronglyMeasurable).mp hnorm_mem

theorem memLp_uldPos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀_m : Measurable x₀) (hv₀_m : Measurable v₀)
    {q : ℝ} (hq : 1 ≤ q) (hx₀ : MemLp x₀ (ENNReal.ofReal q) P)
    (hv₀ : MemLp v₀ (ENNReal.ofReal q) P) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (uldPos f γ u W x₀ v₀ t) (ENNReal.ofReal q) P := by
  have hflow := memLp_uldFlow ha2 γ u hW hx₀_m hv₀_m hq hx₀ hv₀ ht
  refine hflow.norm.mono' (measurable_uldPos ha2 γ u hW.continuous_path
    (fun r ↦ hW.measurable_eval r) hx₀_m hv₀_m ht).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  simpa [uldPos_def] using norm_phaseFst_le (uldFlow f γ u W x₀ v₀ t ω)

theorem memLp_uldVel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀_m : Measurable x₀) (hv₀_m : Measurable v₀)
    {q : ℝ} (hq : 1 ≤ q) (hx₀ : MemLp x₀ (ENNReal.ofReal q) P)
    (hv₀ : MemLp v₀ (ENNReal.ofReal q) P) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (uldVel f γ u W x₀ v₀ t) (ENNReal.ofReal q) P := by
  have hflow := memLp_uldFlow ha2 γ u hW hx₀_m hv₀_m hq hx₀ hv₀ ht
  refine hflow.norm.mono' (measurable_uldVel ha2 γ u hW.continuous_path
    (fun r ↦ hW.measurable_eval r) hx₀_m hv₀_m ht).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  simpa [uldVel_def] using norm_phaseSnd_le (uldFlow f γ u W x₀ v₀ t ω)

/-- Packing two independent standard `d`-dimensional Brownian motions `(W₁, P₁)` and `(W₂, P₂)`
on `Ω₁ × Ω₂` yields a standard `(d + d)`-dimensional Brownian motion on `P₁.prod P₂`. -/
theorem isStandardBrownianVec_phasePack {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {d : ℕ}
    {W₁ : ℝ → Ω₁ → EuclideanSpace ℝ (Fin d)} {W₂ : ℝ → Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hW₁ : IsStandardBrownianVec W₁ P₁) (hW₂ : IsStandardBrownianVec W₂ P₂) :
    IsStandardBrownianVec (fun t (p : Ω₁ × Ω₂) ↦ phasePack d (W₁ t p.1, W₂ t p.2))
      (P₁.prod P₂) := by
  have : IsProbabilityMeasure P₁ := hW₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hW₂.isProbabilityMeasure
  have hfst : HasLaw (Prod.fst : Ω₁ × Ω₂ → Ω₁) P₁ (P₁.prod P₂) :=
    (MeasureTheory.measurePreserving_fst (μ := P₁) (ν := P₂)).hasLaw
  have hsnd : HasLaw (Prod.snd : Ω₁ × Ω₂ → Ω₂) P₂ (P₁.prod P₂) :=
    (MeasureTheory.measurePreserving_snd (μ := P₁) (ν := P₂)).hasLaw
  refine ⟨fun p ↦ by simp [hW₁.init_zero, hW₂.init_zero],
    fun p ↦ (phasePack d).continuous.comp
      ((hW₁.continuous_path p.1).prodMk (hW₂.continuous_path p.2)),
    fun t ↦ (phasePack d).continuous.measurable.comp
      (((hW₁.measurable_eval t).comp measurable_fst).prodMk
        ((hW₂.measurable_eval t).comp measurable_snd)),
    fun k ↦ ?_, ?_⟩
  · rcases h : finSumFinEquiv.symm k with i | j
    · have hk : k = Fin.castAdd d i := by
        simpa [finSumFinEquiv_apply_left] using congrArg finSumFinEquiv h
      subst hk
      have heq : (fun (t : ℝ≥0) (p : Ω₁ × Ω₂) ↦
          phasePack d (W₁ t p.1, W₂ t p.2) (Fin.castAdd d i)) =
          fun (t : ℝ≥0) (p : Ω₁ × Ω₂) ↦ W₁ t p.1 i := by
        ext t p; simp
      rw [heq]
      exact ⟨fun I ↦ ((hW₁.coord_preBrownian i).hasLaw I).fun_comp hfst⟩
    · have hk : k = Fin.natAdd d j := by
        simpa [finSumFinEquiv_apply_right] using congrArg finSumFinEquiv h
      subst hk
      have heq : (fun (t : ℝ≥0) (p : Ω₁ × Ω₂) ↦
          phasePack d (W₁ t p.1, W₂ t p.2) (Fin.natAdd d j)) =
          fun (t : ℝ≥0) (p : Ω₁ × Ω₂) ↦ W₂ t p.2 j := by
        ext t p; simp [phasePack_apply_natAdd]
      rw [heq]
      exact ⟨fun I ↦ ((hW₂.coord_preBrownian j).hasLaw I).fun_comp hsnd⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let B : Fin (d + d) → Ω₁ × Ω₂ → (ℝ≥0 → ℝ) := fun k p (t : ℝ≥0) ↦
      phasePack d (W₁ t p.1, W₂ t p.2) k
    let B₁ : Fin d → Ω₁ → (ℝ≥0 → ℝ) := fun i a₁ (t : ℝ≥0) ↦ W₁ t a₁ i
    let B₂ : Fin d → Ω₂ → (ℝ≥0 → ℝ) := fun j a₂ (t : ℝ≥0) ↦ W₂ t a₂ j
    let S₁ : Finset (Fin d) := Finset.univ.filter fun i ↦ Fin.castAdd d i ∈ S
    let S₂ : Finset (Fin d) := Finset.univ.filter fun j ↦ Fin.natAdd d j ∈ S
    have hpre_cast : ∀ i (E : Set (ℝ≥0 → ℝ)),
        B (Fin.castAdd d i) ⁻¹' E = (B₁ i ⁻¹' E) ×ˢ Set.univ := fun i E ↦ by
      ext p; simp [B, B₁]
    have hpre_nat : ∀ j (E : Set (ℝ≥0 → ℝ)),
        B (Fin.natAdd d j) ⁻¹' E = Set.univ ×ˢ (B₂ j ⁻¹' E) := fun j E ↦ by
      ext p; simp [B, B₂]
    have hinter_eq : (⋂ k ∈ S, B k ⁻¹' sets k) =
        (⋂ i ∈ S₁, B₁ i ⁻¹' sets (Fin.castAdd d i)) ×ˢ
          (⋂ j ∈ S₂, B₂ j ⁻¹' sets (Fin.natAdd d j)) := by
      ext p
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₁, S₂, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hp
        exact ⟨fun i hi ↦ by simpa [B, B₁] using hp (Fin.castAdd d i) hi,
          fun j hj ↦ by simpa [B, B₂, phasePack_apply_natAdd] using hp (Fin.natAdd d j) hj⟩
      · rintro ⟨hp₁, hp₂⟩ k hk
        rcases h : finSumFinEquiv.symm k with i | j
        · have hk' : k = Fin.castAdd d i := by
            simpa [finSumFinEquiv_apply_left] using congrArg finSumFinEquiv h
          subst hk'
          simpa [B, B₁] using hp₁ i hk
        · have hk' : k = Fin.natAdd d j := by
            simpa [finSumFinEquiv_apply_right] using congrArg finSumFinEquiv h
          subst hk'
          simpa [B, B₂, phasePack_apply_natAdd] using hp₂ j hk
    have hm_set : ∀ k ∈ S, (P₁.prod P₂) (B k ⁻¹' sets k) =
        match finSumFinEquiv.symm k with
        | .inl i => P₁ (B₁ i ⁻¹' sets (Fin.castAdd d i))
        | .inr j => P₂ (B₂ j ⁻¹' sets (Fin.natAdd d j)) := fun k _ ↦ by
      rcases h : finSumFinEquiv.symm k with i | j
      · have hk' : k = Fin.castAdd d i := by
          simpa [finSumFinEquiv_apply_left] using congrArg finSumFinEquiv h
        rw [hk', hpre_cast, Measure.prod_prod, measure_univ, mul_one]
      · have hk' : k = Fin.natAdd d j := by
          simpa [finSumFinEquiv_apply_right] using congrArg finSumFinEquiv h
        rw [hk', hpre_nat, Measure.prod_prod, measure_univ, one_mul]
    have hprod_split : (∏ k ∈ S, (P₁.prod P₂) (B k ⁻¹' sets k)) =
        (∏ i ∈ S₁, P₁ (B₁ i ⁻¹' sets (Fin.castAdd d i))) *
          (∏ j ∈ S₂, P₂ (B₂ j ⁻¹' sets (Fin.natAdd d j))) := by
      have hpart : ∏ k ∈ S, (P₁.prod P₂) (B k ⁻¹' sets k) =
          (∏ k ∈ S with (finSumFinEquiv.symm k).isLeft, (P₁.prod P₂) (B k ⁻¹' sets k)) *
            (∏ k ∈ S with ¬ (finSumFinEquiv.symm k).isLeft, (P₁.prod P₂) (B k ⁻¹' sets k)) :=
        (Finset.prod_filter_mul_prod_filter_not S _ _).symm
      rw [hpart]
      congr 1
      · symm
        refine Finset.prod_bij (fun (i : Fin d) _ ↦ Fin.castAdd d i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, by
            rw [finSumFinEquiv_symm_apply_castAdd]; rfl⟩)
          (fun _ _ _ _ h ↦ Fin.castAdd_inj.mp h)
          (fun k hk ↦ by
            simp only [Finset.mem_filter] at hk
            rcases h : finSumFinEquiv.symm k with i | j
            · have hk' : k = Fin.castAdd d i := by
                simpa [finSumFinEquiv_apply_left] using congrArg finSumFinEquiv h
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'.symm ▸ hk.1⟩, hk'.symm⟩
            · simp [h] at hk)
          (fun i hi ↦ by
            have hi' : Fin.castAdd d i ∈ S := (Finset.mem_filter.mp hi).2
            have hs := (hm_set (Fin.castAdd d i) hi').symm
            rwa [finSumFinEquiv_symm_apply_castAdd] at hs)
      · symm
        refine Finset.prod_bij (fun (j : Fin d) _ ↦ Fin.natAdd d j)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by
            rw [finSumFinEquiv_symm_apply_natAdd]; simp⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
          (fun k hk ↦ by
            simp only [Finset.mem_filter] at hk
            rcases h : finSumFinEquiv.symm k with i | j
            · simp [h] at hk
            · have hk' : k = Fin.natAdd d j := by
                simpa [finSumFinEquiv_apply_right] using congrArg finSumFinEquiv h
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'.symm ▸ hk.1⟩, hk'.symm⟩)
          (fun j hj ↦ by
            have hj' : Fin.natAdd d j ∈ S := (Finset.mem_filter.mp hj).2
            have hs := (hm_set (Fin.natAdd d j) hj').symm
            rwa [finSumFinEquiv_symm_apply_natAdd] at hs)
    change (P₁.prod P₂) (⋂ k ∈ S, B k ⁻¹' sets k) = ∏ k ∈ S, (P₁.prod P₂) (B k ⁻¹' sets k)
    rw [hinter_eq, Measure.prod_prod, hprod_split,
      hW₁.coord_indep.measure_inter_preimage_eq_mul S₁
        (fun i hi ↦ hsets _ (Finset.mem_filter.mp hi).2),
      hW₂.coord_indep.measure_inter_preimage_eq_mul S₂
        (fun j hj ↦ hsets _ (Finset.mem_filter.mp hj).2)]

/-- Identification of the ULD flow expectation from deterministic initial `(x, v)` with
`ProbabilityTheory.kolmogorovExpectationSolution`. -/
theorem integral_uldFlow_eq_kolmogorovExpectationSolution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {φ₀ : EuclideanSpace ℝ (Fin (d + d)) → ℝ} (hφ₀ : Measurable φ₀)
    {t : ℝ} (ht : 0 ≤ t) (x v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, φ₀ (uldFlow f γ u W (fun _ ↦ x) (fun _ ↦ v) t ω) ∂P =
      kolmogorovExpectationSolution (uldDiffMatrix d γ u) φ₀ (uldDrift f γ u) t
        (phasePack d (x, v)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hW_can := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW_can.isProbabilityMeasure
  let W_ext : ℝ → canonicalBrownianSpace d × Ω → EuclideanSpace ℝ (Fin (d + d)) :=
    fun s p ↦ phasePack d (canonicalBrownianProcess d s p.1, W s p.2)
  have hW_ext : IsStandardBrownianVec W_ext ((canonicalBrownianMeasure d).prod P) :=
    isStandardBrownianVec_phasePack hW_can hW
  rw [kolmogorovExpectationSolution_eq_integral_of_isStandardBrownianVec hW_ext
    (uldDiffMatrix d γ u) hφ₀ (lipschitzWith_uldDrift ha2 γ u) ht (phasePack d (x, v))]
  have hdrv : ∀ p : canonicalBrownianSpace d × Ω,
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt (uldDiffMatrix d γ u)) (W_ext s p)) =
      fun s ↦ phasePack d (0, langevinSigma γ u • W s p.2) := fun p ↦ funext fun s ↦
    toEuclideanLin_diffSqrt_uldDiffMatrix_phasePack d hγ hu _ _
  have heq_int : (fun p : canonicalBrownianSpace d × Ω ↦ φ₀ (pathwiseFlow (uldDrift f γ u)
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt (uldDiffMatrix d γ u)) (W_ext s p))
      (phasePack d (x, v)) t)) =
      fun p ↦ φ₀ (uldFlow f γ u W (fun _ ↦ x) (fun _ ↦ v) t p.2) := by
    ext p
    rw [hdrv p, uldFlow_def]
  rw [heq_int]
  have hmeas_g : AEStronglyMeasurable
      (fun ω ↦ φ₀ (uldFlow f γ u W (fun _ ↦ x) (fun _ ↦ v) t ω))
      (((canonicalBrownianMeasure d).prod P).map Prod.snd) := by
    rw [(MeasureTheory.measurePreserving_snd (μ := canonicalBrownianMeasure d) (ν := P)).map_eq]
    exact (hφ₀.comp (measurable_uldFlow ha2 γ u hW.continuous_path (fun r ↦ hW.measurable_eval r)
      measurable_const measurable_const ht)).aestronglyMeasurable
  rw [← MeasureTheory.integral_map measurable_snd.aemeasurable hmeas_g,
    (MeasureTheory.measurePreserving_snd (μ := canonicalBrownianMeasure d) (ν := P)).map_eq]

end MeasurabilityAndExpectation

end Papers.arxiv_2508_16485

end
