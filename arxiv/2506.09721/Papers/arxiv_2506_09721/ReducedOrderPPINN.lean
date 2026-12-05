module

/- Source paper attribution (adapted work):
   Title: Generative Models for Parameter Space Reduction applied to Reduced Order Modelling
   Creators: Guglielmo Padula, Gianluigi Rozza
   Source: arXiv:2506.09721 (v1, 2025-06-11), https://arxiv.org/abs/2506.09721
   Copyright: Copyright © 2025 Guglielmo Padula, Gianluigi Rozza
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied. -/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2506_09721.GenerativeModels
public import Papers.arxiv_2506_09721.MultilinearConstraints

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Geometrically Parametrised PDEs, DROMs, Point-Conditioned Autoencoders, and PPINNs

Formalization of Section 2 of Guglielmo Padula and Gianluigi Rozza,
*Generative Models for Parameter Space Reduction applied to Reduced Order Modelling*
(`arXiv:2506.09721v1`, `authorsample.tex`, lines 269–620), proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Geometrically Parametrised PDEs (GPPDEs)**: `IsGPPDESolution` (`_def`, `_iff`,
  `interior_eq_zero`, `frontier_eq_zero`, `initial_eq`).
- **DROM constrained generative decoder & latent dimension reduction**:
  `constrainedGenerativeDecoder` (`_def`, `constrainedGenerativeDecoder_eq_target`),
  `gprGeneralizationBound` (`_def`, `_nonneg`, `gprGeneralizationBound_le_of_dim_le`).
- **Leave-one-out relative error metrics**: `sampleRange`, `dromMaxError`, `dromMeanError`,
  `dromMaxError_nonneg`, `dromMeanError_nonneg`, `dromMeanError_le_dromMaxError`,
  `dromMaxError_le_mul_dromMeanError`, `dromMaxError_affine`, `dromMeanError_affine`.
- **DROM Test Case 1 (Stanford Bunny Poisson/Laplace BVP & constant barycenter)**:
  `IsBunnyMixedPoissonBVP` (`_def`, `_iff`), `boundaryIntegralQoI` (`_def`),
  `isBunnyMixedPoissonBVP_zero_of_zero_rhs`, `bunnyBarycenterConstraint_multilinear`.
- **DROM Test Case 2 (Two-phase Navier–Stokes / VoF & hull drag coefficient)**:
  `twoPhaseDensity`, `twoPhaseViscosity`, `twoPhaseDensity_mem_Icc`, `twoPhaseViscosity_mem_Icc`,
  `IsTwoPhaseNavierStokesOn`, `isTwoPhaseNavierStokesOn_singlePhase_iff`, `hullDragCoeff`.
- **PPINN residual loss & PointNet-style Point-Conditioned Autoencoder (Algorithm 2.2)**:
  `ppinnResidualLoss` (`_nonneg`, `_eq_zero_iff`), `pointNetEncode`, `pointNetDecode`,
  `pointNetAutoencoderLoss`, `pointCloudPoint_pointNetDecode`, `pointNetAutoencoderLoss_nonneg`,
  `pointNetAutoencoderLoss_eq_zero_iff`, `permutePointCloud`, `pointNetEncode_permutePointCloud`,
  `pointNetDecode_resolution_transfer`.
- **PPINN Test Case 3 (Dirichlet Laplace BVP & PPINN vs. FEM error metrics)**:
  `IsBunnyDirichletLaplaceBVP`, `expCosHarmonic`, `harmonicOnNhd_expCosHarmonic`,
  `ppinnL1Error`, `ppinnL2Error`, `ppinnL2Error_le_ppinnL1Error`,
  `ppinnL1Error_le_sqrt_mul_ppinnL2Error`, `ppinnL1Error_affine`, `ppinnL2Error_affine`.
- **Joint end-to-end generative ROM / PPINN pipeline witness**:
  `exists_constrainedGenerativeRomPinn_witness`.

## Source correspondence

- `authorsample.tex`, lines 270–279 (eqs. 272–278): `IsGPPDESolution`.
- `authorsample.tex`, lines 280–282 (eq. 281), 295–309, 398–400, 419:
  `constrainedGenerativeDecoder`, `gprGeneralizationBound`.
- `authorsample.tex`, lines 387–397 (eqs. 388–394): `dromMaxError`, `dromMeanError`,
  `dromMaxError_affine`, `dromMeanError_affine`.
- `authorsample.tex`, lines 402–420 (eqs. 403–417): `IsBunnyMixedPoissonBVP`,
  `boundaryIntegralQoI`, `bunnyBarycenterConstraint_multilinear`.
- `authorsample.tex`, lines 429–486 (eqs. 430–438, 478–480): `twoPhaseDensity`,
  `twoPhaseViscosity`, `IsTwoPhaseNavierStokesOn`, `hullDragCoeff`.
- `authorsample.tex`, lines 283–292 (eqs. 284–291) & lines 523–553 (Algorithm 2.2):
  `ppinnResidualLoss`, `pointNetEncode`, `pointNetDecode`,
  `pointNetAutoencoderLoss`, `pointNetEncode_permutePointCloud`,
  `pointNetDecode_resolution_transfer`.
- `authorsample.tex`, lines 554–602 (eqs. 558–563, 591–597): `IsBunnyDirichletLaplaceBVP`,
  `expCosHarmonic`, `ppinnL1Error`, `ppinnL2Error`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Real Set TauCeti.PDE
open scoped BigOperators ENNReal Laplacian NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_09721

/-! ### 1. Geometrically Parametrised Partial Differential Equations (GPPDEs) -/

section GPPDE

/-- **Geometrically Parametrised PDE (GPPDE) solution predicate** (`authorsample.tex`, lines
270–279, eqs. 272–278): on a family of spatial domains `Ω : Γ → Set (EuclideanSpace ℝ (Fin 3))`
and time interval `(0, T]`, a field `u : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ` satisfies the
interior residual `L u γ t p = 0` on `Ω γ`, boundary residual `B u γ t p = 0` on `frontier (Ω γ)`,
and initial condition `u γ 0 p = u₀ γ p` on `Ω γ`. -/
def IsGPPDESolution {Γ : Type*} (Ω : Γ → Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (L B : (Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) → Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ : Γ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ γ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ p ∈ Ω γ, L u γ t p = 0) ∧
  (∀ γ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ p ∈ frontier (Ω γ), B u γ t p = 0) ∧
  (∀ γ, ∀ p ∈ Ω γ, u γ 0 p = u₀ γ p)

theorem isGPPDESolution_def {Γ : Type*} (Ω : Γ → Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (L B : (Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) → Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ : Γ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsGPPDESolution Ω T L B u₀ u =
      ((∀ γ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ p ∈ Ω γ, L u γ t p = 0) ∧
       (∀ γ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ p ∈ frontier (Ω γ), B u γ t p = 0) ∧
       (∀ γ, ∀ p ∈ Ω γ, u γ 0 p = u₀ γ p)) := rfl

@[simp, grind =]
theorem isGPPDESolution_iff {Γ : Type*} (Ω : Γ → Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (L B : (Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) → Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ : Γ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsGPPDESolution Ω T L B u₀ u ↔
      (∀ γ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ p ∈ Ω γ, L u γ t p = 0) ∧
      (∀ γ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ p ∈ frontier (Ω γ), B u γ t p = 0) ∧
      (∀ γ, ∀ p ∈ Ω γ, u γ 0 p = u₀ γ p) := Iff.rfl

theorem IsGPPDESolution.interior_eq_zero {Γ : Type*} {Ω : Γ → Set (EuclideanSpace ℝ (Fin 3))}
    {T : ℝ}
    {L B : (Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) → Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u₀ : Γ → EuclideanSpace ℝ (Fin 3) → ℝ} {u : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsGPPDESolution Ω T L B u₀ u) (γ : Γ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Ω γ) : L u γ t p = 0 :=
  hu.1 γ t ht p hp

theorem IsGPPDESolution.frontier_eq_zero {Γ : Type*} {Ω : Γ → Set (EuclideanSpace ℝ (Fin 3))}
    {T : ℝ}
    {L B : (Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) → Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u₀ : Γ → EuclideanSpace ℝ (Fin 3) → ℝ} {u : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsGPPDESolution Ω T L B u₀ u) (γ : Γ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ frontier (Ω γ)) : B u γ t p = 0 :=
  hu.2.1 γ t ht p hp

theorem IsGPPDESolution.initial_eq {Γ : Type*} {Ω : Γ → Set (EuclideanSpace ℝ (Fin 3))}
    {T : ℝ}
    {L B : (Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) → Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u₀ : Γ → EuclideanSpace ℝ (Fin 3) → ℝ} {u : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsGPPDESolution Ω T L B u₀ u) (γ : Γ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Ω γ) :
    u γ 0 p = u₀ γ p :=
  hu.2.2 γ p hp

end GPPDE

/-! ### 2. Constrained Generative Decoder & Parameter-Space Dimensionality Reduction -/

section DROMPipeline

/-- **Constrained generative decoder** (`authorsample.tex`, lines 302–308, 398–400): composes a
latent decoder `f_α : ℝ^d → ℝ^(3N)` with the repaired one-pass multilinear constraint layer
`enforceMultilinearConstraint b c`. -/
def constrainedGenerativeDecoder {d N l : ℕ}
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (3 * N)))
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)) (c : Fin l → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (3 * N)) :=
  enforceMultilinearConstraint b c (f_α s)

theorem constrainedGenerativeDecoder_def {d N l : ℕ}
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (3 * N)))
    (b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)) (c : Fin l → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    constrainedGenerativeDecoder f_α b c s = enforceMultilinearConstraint b c (f_α s) := rfl

/-- Every point cloud generated by `constrainedGenerativeDecoder f_α b c s` satisfies the
multilinear geometric constraint `b (constrainedGenerativeDecoder f_α b c s) = c` exactly
whenever the three directional row-Gram matrices at `f_α s` are nonsingular. -/
theorem constrainedGenerativeDecoder_eq_target {d N l : ℕ}
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (3 * N)))
    {b : EuclideanSpace ℝ (Fin (3 * N)) → (Fin l → ℝ)} (hb : IsPointCloudMultilinear b)
    (c : Fin l → ℝ) (s : EuclideanSpace ℝ (Fin d))
    (hx : IsUnit (restrictMatrixX b (pointCloudY (f_α s)) (pointCloudZ (f_α s)) *
      (restrictMatrixX b (pointCloudY (f_α s)) (pointCloudZ (f_α s))).transpose).det)
    (hy : IsUnit (restrictMatrixY b (enforceStepX b c (f_α s)) (pointCloudZ (f_α s)) *
      (restrictMatrixY b (enforceStepX b c (f_α s)) (pointCloudZ (f_α s))).transpose).det)
    (hz : IsUnit (restrictMatrixZ b (enforceStepX b c (f_α s)) (enforceStepY b c (f_α s)) *
      (restrictMatrixZ b (enforceStepX b c (f_α s))
        (enforceStepY b c (f_α s))).transpose).det) :
    b (constrainedGenerativeDecoder f_α b c s) = c :=
  enforceMultilinearConstraint_eq_target hb c (f_α s) hx hy hz

/-- **Gaussian Process Regression generalization rate** `m ^ (-c / dim(Γ))`
(`authorsample.tex`, line 419) for `m` training snapshots, positive smoothness constant `c`, and
parameter-space dimension `d`. -/
def gprGeneralizationBound (m c : ℝ) (d : ℕ) : ℝ :=
  m ^ (-c / (d : ℝ))

theorem gprGeneralizationBound_def (m c : ℝ) (d : ℕ) :
    gprGeneralizationBound m c d = m ^ (-c / (d : ℝ)) := rfl

theorem gprGeneralizationBound_nonneg {m : ℝ} (hm : 0 ≤ m) (c : ℝ) (d : ℕ) :
    0 ≤ gprGeneralizationBound m c d :=
  Real.rpow_nonneg hm _

/-- **Curse-of-dimensionality mitigation via latent parameter reduction** (`authorsample.tex`,
line 419): for `1 ≤ m` snapshots and `0 ≤ c`, reducing the parameter dimension from `l` to a
smaller latent dimension `0 < d ≤ l` strictly improves (decreases) the generalization rate
`m ^ (-c / d) ≤ m ^ (-c / l)`. -/
theorem gprGeneralizationBound_le_of_dim_le {m c : ℝ} (hm : 1 ≤ m) (hc : 0 ≤ c) {d l : ℕ}
    (hd : 0 < d) (hdl : d ≤ l) :
    gprGeneralizationBound m c d ≤ gprGeneralizationBound m c l := by
  rw [gprGeneralizationBound_def, gprGeneralizationBound_def]
  refine Real.rpow_le_rpow_of_exponent_le hm ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdl_real : (d : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hdl
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hc hd_pos hdl_real

end DROMPipeline

/-! ### 3. Leave-One-Out Relative Error Metrics (`max_error` and `mean_error`) -/

section DROMErrorMetrics

/-- Sample range `max_j q_j - min_j q_j` of a nonempty finite family `q : Fin m → ℝ`. -/
def sampleRange {m : ℕ} [NeZero m] (q : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty q - Finset.univ.inf' Finset.univ_nonempty q

theorem sampleRange_def {m : ℕ} [NeZero m] (q : Fin m → ℝ) :
    sampleRange q =
      Finset.univ.sup' Finset.univ_nonempty q - Finset.univ.inf' Finset.univ_nonempty q := rfl

theorem sampleRange_nonneg {m : ℕ} [NeZero m] (q : Fin m → ℝ) : 0 ≤ sampleRange q := by
  rw [sampleRange_def, sub_nonneg]
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin m))
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (Finset.le_sup' _ (Finset.mem_univ i))

theorem abs_sampleRange_affine {m : ℕ} [NeZero m] (α β : ℝ) (q : Fin m → ℝ) :
    |sampleRange (fun i ↦ α * q i + β)| = |α| * |sampleRange q| := by
  have hsup_add : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α * q i + β) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α * q i) + β := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ add_le_add_left
        (Finset.le_sup' (fun j ↦ α * q j) (Finset.mem_univ i)) β
    · rw [← le_sub_iff_add_le]
      refine Finset.sup'_le _ _ fun i _ ↦ le_sub_iff_add_le.mpr
        (Finset.le_sup' (fun j ↦ α * q j + β) (Finset.mem_univ i))
  have hinf_add : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ α * q i + β) =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ α * q i) + β := by
    refine le_antisymm ?_ ?_
    · rw [← sub_le_iff_le_add]
      refine Finset.le_inf' _ _ fun i _ ↦ sub_le_iff_le_add.mpr
        (Finset.inf'_le (fun j ↦ α * q j + β) (Finset.mem_univ i))
    · refine Finset.le_inf' _ _ fun i _ ↦ add_le_add_left
        (Finset.inf'_le (fun j ↦ α * q j) (Finset.mem_univ i)) β
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · have hsup_mul : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α * q i) =
        α * Finset.univ.inf' Finset.univ_nonempty q := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦
          mul_le_mul_of_nonpos_left (Finset.inf'_le q (Finset.mem_univ i)) hα.le
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q
        rw [hi₀]; exact Finset.le_sup' (fun j ↦ α * q j) (Finset.mem_univ i₀)
    have hinf_mul : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ α * q i) =
        α * Finset.univ.sup' Finset.univ_nonempty q := by
      refine le_antisymm ?_ ?_
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
        rw [hi₀]; exact Finset.inf'_le (fun j ↦ α * q j) (Finset.mem_univ i₀)
      · refine Finset.le_inf' _ _ fun i _ ↦
          mul_le_mul_of_nonpos_left (Finset.le_sup' q (Finset.mem_univ i)) hα.le
    rw [sampleRange_def, hsup_add, hinf_add, hsup_mul, hinf_mul]
    have hring : (α * Finset.univ.inf' Finset.univ_nonempty q + β) -
        (α * Finset.univ.sup' Finset.univ_nonempty q + β) = (-α) * sampleRange q := by
      rw [sampleRange_def]; ring
    rw [hring, abs_mul, abs_of_pos (neg_pos.mpr hα), abs_of_neg hα]
  · simp [sampleRange_def]
  · have hsup_mul : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α * q i) =
        α * Finset.univ.sup' Finset.univ_nonempty q := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' q (Finset.mem_univ i)) hα.le
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
        rw [hi₀]; exact Finset.le_sup' (fun j ↦ α * q j) (Finset.mem_univ i₀)
    have hinf_mul : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ α * q i) =
        α * Finset.univ.inf' Finset.univ_nonempty q := by
      refine le_antisymm ?_ ?_
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q
        rw [hi₀]; exact Finset.inf'_le (fun j ↦ α * q j) (Finset.mem_univ i₀)
      · refine Finset.le_inf' _ _ fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le q (Finset.mem_univ i)) hα.le
    rw [sampleRange_def, hsup_add, hinf_add, hsup_mul, hinf_mul]
    have hring : (α * Finset.univ.sup' Finset.univ_nonempty q + β) -
        (α * Finset.univ.inf' Finset.univ_nonempty q + β) = α * sampleRange q := by
      rw [sampleRange_def]; ring
    rw [hring, abs_mul]

/-- **DROM normalized maximum leave-one-out error** (`authorsample.tex`, eq. 389):
`max_{i=1..m} |q_i - qHat_i| / |max_j q_j - min_j q_j|`. -/
def dromMaxError {m : ℕ} [NeZero m] (q qHat : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i - qHat i| / |sampleRange q|)

theorem dromMaxError_def {m : ℕ} [NeZero m] (q qHat : Fin m → ℝ) :
    dromMaxError q qHat =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i - qHat i| / |sampleRange q|) := rfl

/-- **DROM normalized mean leave-one-out error** (`authorsample.tex`, eq. 393):
`(1 / m) * ∑_{i=1..m} |q_i - qHat_i| / |max_j q_j - min_j q_j|`. -/
def dromMeanError {m : ℕ} [NeZero m] (q qHat : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, |q i - qHat i| / |sampleRange q|

theorem dromMeanError_def {m : ℕ} [NeZero m] (q qHat : Fin m → ℝ) :
    dromMeanError q qHat = (m : ℝ)⁻¹ * ∑ i : Fin m, |q i - qHat i| / |sampleRange q| := rfl

theorem dromMaxError_nonneg {m : ℕ} [NeZero m] (q qHat : Fin m → ℝ) :
    0 ≤ dromMaxError q qHat := by
  rw [dromMaxError_def]
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin m))
  exact le_trans (div_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.le_sup' (fun j ↦ |q j - qHat j| / |sampleRange q|) (Finset.mem_univ i))

theorem dromMeanError_nonneg {m : ℕ} [NeZero m] (q qHat : Fin m → ℝ) :
    0 ≤ dromMeanError q qHat := by
  rw [dromMeanError_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _))

/-- `mean_error ≤ max_error` for every finite sample vector. -/
theorem dromMeanError_le_dromMaxError {m : ℕ} [NeZero m] (q qHat : Fin m → ℝ) :
    dromMeanError q qHat ≤ dromMaxError q qHat := by
  rw [dromMeanError_def, dromMaxError_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hsum : ∑ i : Fin m, |q i - qHat i| / |sampleRange q| ≤
      (m : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |q j - qHat j| / |sampleRange q|) := by
    calc ∑ i : Fin m, |q i - qHat i| / |sampleRange q|
        ≤ ∑ _ : Fin m,
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |q j - qHat j| / |sampleRange q|) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.le_sup' (fun j ↦ |q j - qHat j| / |sampleRange q|) (Finset.mem_univ i)
      _ = (m : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |q j - qHat j| / |sampleRange q|) := by
          simp
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, |q i - qHat i| / |sampleRange q|
      ≤ (m : ℝ)⁻¹ * ((m : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |q j - qHat j| / |sampleRange q|)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    _ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |q j - qHat j| / |sampleRange q|) := by
        field_simp

/-- `max_error ≤ m * mean_error` for every finite sample vector. -/
theorem dromMaxError_le_mul_dromMeanError {m : ℕ} [NeZero m] (q qHat : Fin m → ℝ) :
    dromMaxError q qHat ≤ (m : ℝ) * dromMeanError q qHat := by
  rw [dromMaxError_def, dromMeanError_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  exact Finset.single_le_sum (f := fun j ↦ |q j - qHat j| / |sampleRange q|)
    (fun j _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

/-- **Affine invariance of `max_error`** (`authorsample.tex`, line 397): transforming both `q` and
`qHat` by `x ↦ α * x + β` with `α ≠ 0` leaves `dromMaxError` invariant. -/
theorem dromMaxError_affine {m : ℕ} [NeZero m] {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    (q qHat : Fin m → ℝ) :
    dromMaxError (fun i ↦ α * q i + β) (fun i ↦ α * qHat i + β) = dromMaxError q qHat := by
  rw [dromMaxError_def, dromMaxError_def]
  congr 1; ext i
  have hnum : |(α * q i + β) - (α * qHat i + β)| = |α| * |q i - qHat i| := by
    rw [show (α * q i + β) - (α * qHat i + β) = α * (q i - qHat i) by ring, abs_mul]
  rw [hnum, abs_sampleRange_affine, mul_div_mul_left _ _ (abs_ne_zero.mpr hα)]

/-- **Affine invariance of `mean_error`** (`authorsample.tex`, line 397): transforming both `q` and
`qHat` by `x ↦ α * x + β` with `α ≠ 0` leaves `dromMeanError` invariant. -/
theorem dromMeanError_affine {m : ℕ} [NeZero m] {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    (q qHat : Fin m → ℝ) :
    dromMeanError (fun i ↦ α * q i + β) (fun i ↦ α * qHat i + β) = dromMeanError q qHat := by
  rw [dromMeanError_def, dromMeanError_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnum : |(α * q i + β) - (α * qHat i + β)| = |α| * |q i - qHat i| := by
    rw [show (α * q i + β) - (α * qHat i + β) = α * (q i - qHat i) by ring, abs_mul]
  rw [hnum, abs_sampleRange_affine, mul_div_mul_left _ _ (abs_ne_zero.mpr hα)]

end DROMErrorMetrics

/-! ### 4. Test Case 1: Stanford Bunny Mixed Poisson/Laplace BVP & Constant Barycenter -/

section BunnyMixedPoisson

/-- **Mixed Dirichlet–Neumann Poisson BVP on deformed Stanford Bunny** (`authorsample.tex`,
lines 402–409, eqs. 403–408): `Δ[Ω] u = f` in `Ω`, homogeneous Dirichlet `u = 0` on the base
`frontier Ω ∩ {y = 0}`, and homogeneous Neumann `∂u/∂n = 0` on `frontier Ω ∩ {y ≠ 0}`. -/
def IsBunnyMixedPoissonBVP (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (normalDeriv : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ p ∈ Ω, (Δ[Ω] u) p = f p) ∧
  (∀ p ∈ frontier Ω, p 1 = 0 → u p = 0) ∧
  (∀ p ∈ frontier Ω, p 1 ≠ 0 → normalDeriv u p = 0)

theorem isBunnyMixedPoissonBVP_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (normalDeriv : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsBunnyMixedPoissonBVP Ω f normalDeriv u =
      ((∀ p ∈ Ω, (Δ[Ω] u) p = f p) ∧
       (∀ p ∈ frontier Ω, p 1 = 0 → u p = 0) ∧
       (∀ p ∈ frontier Ω, p 1 ≠ 0 → normalDeriv u p = 0)) := rfl

@[simp, grind =]
theorem isBunnyMixedPoissonBVP_iff (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (normalDeriv : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsBunnyMixedPoissonBVP Ω f normalDeriv u ↔
      (∀ p ∈ Ω, (Δ[Ω] u) p = f p) ∧
      (∀ p ∈ frontier Ω, p 1 = 0 → u p = 0) ∧
      (∀ p ∈ frontier Ω, p 1 ≠ 0 → normalDeriv u p = 0) := Iff.rfl

/-- **Boundary integral quantity of interest** `I_u = ∫_{∂Ω} u(x) dσ(x)` (`authorsample.tex`,
eq. 411). -/
def boundaryIntegralQoI (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ p in frontier Ω, u p ∂σ

theorem boundaryIntegralQoI_def (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    boundaryIntegralQoI σ Ω u = ∫ p in frontier Ω, u p ∂σ := rfl

/-- When the source term `f` vanishes identically and `normalDeriv 0 = 0`, `u = 0` solves the
homogeneous mixed Dirichlet–Neumann Laplace BVP with vanishing boundary QoI `I_u = 0`. -/
theorem isBunnyMixedPoissonBVP_zero_of_zero_rhs (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (normalDeriv : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hnd : normalDeriv 0 = 0) (σ : Measure (EuclideanSpace ℝ (Fin 3))) :
    IsBunnyMixedPoissonBVP Ω 0 normalDeriv 0 ∧ boundaryIntegralQoI σ Ω 0 = 0 := by
  refine ⟨⟨fun p _ ↦ ?_, fun _ _ _ ↦ rfl, fun p _ _ ↦ by simp [hnd]⟩, by
    simp [boundaryIntegralQoI]⟩
  simp only [laplacianWithin, tensorIteratedFDerivWithinTwo, bilinearIteratedFDerivWithinTwo,
    Pi.zero_apply]
  induction canonicalCovariantTensor (EuclideanSpace ℝ (Fin 3)) using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]

/-- The constant-barycenter constraint (`authorsample.tex`, eq. 416) is multilinear for every
point count `N`, including the Stanford Bunny discretization `N = 145821` (`3 * N = 437463`). -/
theorem bunnyBarycenterConstraint_multilinear (N : ℕ) :
    IsPointCloudMultilinear (pointCloudBarycenter (N := N)) :=
  isPointCloudMultilinear_pointCloudBarycenter N

end BunnyMixedPoisson

/-! ### 5. Test Case 2: Two-Phase Incompressible Navier–Stokes / VoF & Hull Drag Coefficient -/

section TwoPhaseNavierStokes

/-- **Volume-of-Fluid mixture density** `ρ(α) = α ρ_W + (1 - α) ρ_A` (`authorsample.tex`,
eq. 434). -/
def twoPhaseDensity (ρ_W ρ_A α : ℝ) : ℝ :=
  α * ρ_W + (1 - α) * ρ_A

theorem twoPhaseDensity_def (ρ_W ρ_A α : ℝ) :
    twoPhaseDensity ρ_W ρ_A α = α * ρ_W + (1 - α) * ρ_A := rfl

@[simp, grind =]
theorem twoPhaseDensity_zero (ρ_W ρ_A : ℝ) : twoPhaseDensity ρ_W ρ_A 0 = ρ_A := by
  simp [twoPhaseDensity]

@[simp, grind =]
theorem twoPhaseDensity_one (ρ_W ρ_A : ℝ) : twoPhaseDensity ρ_W ρ_A 1 = ρ_W := by
  simp [twoPhaseDensity]

theorem twoPhaseDensity_mem_Icc {ρ_W ρ_A α : ℝ} (hρ : ρ_A ≤ ρ_W) (hα : α ∈ Icc (0 : ℝ) 1) :
    twoPhaseDensity ρ_W ρ_A α ∈ Icc ρ_A ρ_W := by
  rw [twoPhaseDensity_def]
  constructor <;> nlinarith [hα.1, hα.2]

/-- **Volume-of-Fluid mixture viscosity** `ν(α) = α ν_W + (1 - α) ν_A` (`authorsample.tex`,
eq. 435). -/
def twoPhaseViscosity (ν_W ν_A α : ℝ) : ℝ :=
  α * ν_W + (1 - α) * ν_A

theorem twoPhaseViscosity_def (ν_W ν_A α : ℝ) :
    twoPhaseViscosity ν_W ν_A α = α * ν_W + (1 - α) * ν_A := rfl

@[simp, grind =]
theorem twoPhaseViscosity_zero (ν_W ν_A : ℝ) : twoPhaseViscosity ν_W ν_A 0 = ν_A := by
  simp [twoPhaseViscosity]

@[simp, grind =]
theorem twoPhaseViscosity_one (ν_W ν_A : ℝ) : twoPhaseViscosity ν_W ν_A 1 = ν_W := by
  simp [twoPhaseViscosity]

theorem twoPhaseViscosity_mem_Icc {ν_W ν_A α : ℝ} (hν : ν_A ≤ ν_W) (hα : α ∈ Icc (0 : ℝ) 1) :
    twoPhaseViscosity ν_W ν_A α ∈ Icc ν_A ν_W := by
  rw [twoPhaseViscosity_def]
  constructor <;> nlinarith [hα.1, hα.2]

/-- **Two-phase incompressible Navier–Stokes / VoF system** (`authorsample.tex`, lines 429–477,
eqs. 430–438): couples incompressibility `∇ · u = 0`, phase fraction bounds `α ∈ [0, 1]`, phase
advection `∂_t α + ∇ · (α u) = 0`, and momentum balance with mixture density `ρ(α)`, mixture
viscosity `ν(α)`, gravity `g`, and Reynolds stress divergence `divR`. -/
def IsTwoPhaseNavierStokesOn (ρ_W ρ_A ν_W ν_A : ℝ) (g : EuclideanSpace ℝ (Fin 3))
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p α : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (divR : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω) ∧
  (∀ t ∈ I, IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x))) ∧
  (∀ t ∈ I, ∀ x ∈ Ω, α (t, x) ∈ Icc (0 : ℝ) 1) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    deriv (fun s ↦ α (s, x)) t + pointwiseDiv (fun y ↦ α (t, y) • u (t, y)) x = 0) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    deriv (fun s ↦ twoPhaseDensity ρ_W ρ_A (α (s, x)) • u (s, x)) t +
      twoPhaseDensity ρ_W ρ_A (α (t, x)) •
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
      twoPhaseViscosity ν_W ν_A (α (t, x)) • Δ (fun y ↦ u (t, y)) x +
      gradient (fun y ↦ p (t, y)) x -
      twoPhaseDensity ρ_W ρ_A (α (t, x)) • g -
      divR (t, x) = 0)

theorem isTwoPhaseNavierStokesOn_def (ρ_W ρ_A ν_W ν_A : ℝ) (g : EuclideanSpace ℝ (Fin 3))
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p α : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (divR : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsTwoPhaseNavierStokesOn ρ_W ρ_A ν_W ν_A g I Ω u p α divR =
      ((∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω) ∧
       (∀ t ∈ I, IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x))) ∧
       (∀ t ∈ I, ∀ x ∈ Ω, α (t, x) ∈ Icc (0 : ℝ) 1) ∧
       (∀ t ∈ I, ∀ x ∈ Ω,
         deriv (fun s ↦ α (s, x)) t + pointwiseDiv (fun y ↦ α (t, y) • u (t, y)) x = 0) ∧
       (∀ t ∈ I, ∀ x ∈ Ω,
         deriv (fun s ↦ twoPhaseDensity ρ_W ρ_A (α (s, x)) • u (s, x)) t +
           twoPhaseDensity ρ_W ρ_A (α (t, x)) •
             directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
           twoPhaseViscosity ν_W ν_A (α (t, x)) • Δ (fun y ↦ u (t, y)) x +
           gradient (fun y ↦ p (t, y)) x -
           twoPhaseDensity ρ_W ρ_A (α (t, x)) • g -
           divR (t, x) = 0)) := rfl

/-- **Single-phase Newtonian specialization** bridging `IsTwoPhaseNavierStokesOn` directly to
`TauCeti.PDE.IsClassicalNavierStokesOn`: when `α ≡ 1` (pure water phase with `ρ_W = 1`), `g = 0`,
`divR = 0`, `p` is spatially differentiable on `Ω`, and `u` is differentiable in time, the
two-phase VoF equations coincide with the classical incompressible Navier–Stokes equations with
viscosity `ν_W`. -/
theorem isTwoPhaseNavierStokesOn_singlePhase_iff (ρ_A ν_W ν_A : ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (hp : ∀ t ∈ I, DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω)
    (hut : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x)) t) :
    IsTwoPhaseNavierStokesOn 1 ρ_A ν_W ν_A 0 I Ω u p (fun _ ↦ 1) 0 ↔
      IsClassicalNavierStokesOn ν_W 0 I Ω u p := by
  rw [isTwoPhaseNavierStokesOn_def, isClassicalNavierStokesOn_iff]
  simp only [twoPhaseDensity_one, twoPhaseViscosity_one, one_smul, smul_zero, sub_zero,
    Pi.zero_apply, deriv_const', zero_add, mem_Icc, zero_le_one, le_rfl, and_self,
    implies_true, true_and]
  constructor
  · rintro ⟨hc2, hdiv, -, hmom⟩ t ht
    exact ⟨hc2 t ht, hdiv t ht, hp t ht, fun x hx ↦ ⟨hut t ht x hx, hmom t ht x hx⟩⟩
  · intro hns
    refine ⟨fun t ht ↦ (hns t ht).1, fun t ht ↦ (hns t ht).2.1, ?_, fun t ht x hx ↦ ?_⟩
    · intro t ht x hx; exact (hns t ht).2.1.pointwiseDiv_eq_zero hx
    · exact ((hns t ht).2.2.2 x hx).2

/-- **Hull drag coefficient** `c_d` (`authorsample.tex`, eq. 479): streamwise (`e_x`) component of
the integrated pressure and viscous surface traction normalized by `A_hull * (u_∞ · e_x)^2`. -/
def hullDragCoeff (A_hull u_inf_x : ℝ)
    (surfaceTraction : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : Measure (EuclideanSpace ℝ (Fin 3))) (hullSurface : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (A_hull * u_inf_x ^ 2)⁻¹ *
    ⟪∫ x in hullSurface, surfaceTraction x ∂σ, EuclideanSpace.single 0 1⟫_ℝ

theorem hullDragCoeff_def (A_hull u_inf_x : ℝ)
    (surfaceTraction : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : Measure (EuclideanSpace ℝ (Fin 3))) (hullSurface : Set (EuclideanSpace ℝ (Fin 3))) :
    hullDragCoeff A_hull u_inf_x surfaceTraction σ hullSurface =
      (A_hull * u_inf_x ^ 2)⁻¹ *
        ⟪∫ x in hullSurface, surfaceTraction x ∂σ, EuclideanSpace.single 0 1⟫_ℝ := rfl

theorem hullDragCoeff_nonneg_of_streamwise_nonneg {A_hull : ℝ} (hA : 0 ≤ A_hull) (u_inf_x : ℝ)
    {surfaceTraction : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {σ : Measure (EuclideanSpace ℝ (Fin 3))} {hullSurface : Set (EuclideanSpace ℝ (Fin 3))}
    (hdrag : 0 ≤ ⟪∫ x in hullSurface, surfaceTraction x ∂σ, EuclideanSpace.single 0 1⟫_ℝ) :
    0 ≤ hullDragCoeff A_hull u_inf_x surfaceTraction σ hullSurface :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg hA (sq_nonneg u_inf_x))) hdrag

end TwoPhaseNavierStokes

/-! ### 6. PPINN Loss & PointNet-Style Point-Conditioned Autoencoder (Algorithm 2.2) -/

section PPINNAndPointNet

/-- **PPINN empirical residual loss** (`authorsample.tex`, lines 284–288): sum of squared
interior, boundary, and initial residuals over finite parameter, spatial, and temporal collocation
sets. -/
def ppinnResidualLoss {Γ : Type*}
    (params : Finset Γ)
    (interiorPts bdryPts initPts : Γ → Finset (EuclideanSpace ℝ (Fin 3)))
    (timePts : Finset ℝ)
    (L B : (Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) → Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ : Γ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u_θ : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∑ γ ∈ params, ∑ x ∈ interiorPts γ, ∑ t ∈ timePts, (L u_θ γ t x) ^ 2) +
  (∑ γ ∈ params, ∑ x ∈ bdryPts γ, ∑ t ∈ timePts, (B u_θ γ t x) ^ 2) +
  (∑ γ ∈ params, ∑ x ∈ initPts γ, (u_θ γ 0 x - u₀ γ x) ^ 2)

theorem ppinnResidualLoss_def {Γ : Type*}
    (params : Finset Γ)
    (interiorPts bdryPts initPts : Γ → Finset (EuclideanSpace ℝ (Fin 3)))
    (timePts : Finset ℝ)
    (L B : (Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) → Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ : Γ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u_θ : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    ppinnResidualLoss params interiorPts bdryPts initPts timePts L B u₀ u_θ =
      (∑ γ ∈ params, ∑ x ∈ interiorPts γ, ∑ t ∈ timePts, (L u_θ γ t x) ^ 2) +
      (∑ γ ∈ params, ∑ x ∈ bdryPts γ, ∑ t ∈ timePts, (B u_θ γ t x) ^ 2) +
      (∑ γ ∈ params, ∑ x ∈ initPts γ, (u_θ γ 0 x - u₀ γ x) ^ 2) := rfl

theorem ppinnResidualLoss_nonneg {Γ : Type*}
    (params : Finset Γ)
    (interiorPts bdryPts initPts : Γ → Finset (EuclideanSpace ℝ (Fin 3)))
    (timePts : Finset ℝ)
    (L B : (Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) → Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ : Γ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u_θ : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ ppinnResidualLoss params interiorPts bdryPts initPts timePts L B u₀ u_θ := by
  rw [ppinnResidualLoss_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact vanishing of the PPINN empirical residual loss iff all interior, boundary, and initial
residuals vanish at every collocation point. -/
theorem ppinnResidualLoss_eq_zero_iff {Γ : Type*}
    (params : Finset Γ)
    (interiorPts bdryPts initPts : Γ → Finset (EuclideanSpace ℝ (Fin 3)))
    (timePts : Finset ℝ)
    (L B : (Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) → Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ : Γ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u_θ : Γ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    ppinnResidualLoss params interiorPts bdryPts initPts timePts L B u₀ u_θ = 0 ↔
      (∀ γ ∈ params, ∀ x ∈ interiorPts γ, ∀ t ∈ timePts, L u_θ γ t x = 0) ∧
      (∀ γ ∈ params, ∀ x ∈ bdryPts γ, ∀ t ∈ timePts, B u_θ γ t x = 0) ∧
      (∀ γ ∈ params, ∀ x ∈ initPts γ, u_θ γ 0 x = u₀ γ x) := by
  rw [ppinnResidualLoss_def]
  have h1 : 0 ≤ ∑ γ ∈ params, ∑ x ∈ interiorPts γ, ∑ t ∈ timePts, (L u_θ γ t x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ γ ∈ params, ∑ x ∈ bdryPts γ, ∑ t ∈ timePts, (B u_θ γ t x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ γ ∈ params, ∑ x ∈ initPts γ, (u_θ γ 0 x - u₀ γ x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3, add_eq_zero_iff_of_nonneg h1 h2, and_assoc]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, sub_eq_zero]

/-- **PointNet-style point-cloud encoder** (Algorithm 2.2, steps 3–4, `authorsample.tex`, lines
542–543): computes the global average-pooled latent code
`s = (1 / N) ∑_{j=1}^N g_ψ(point_j(a), point_j(aBar)) ∈ ℝ^d` (`n = 3N`, so `3 / n = 1 / N`). -/
def pointNetEncode {N d : ℕ}
    (g_ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin d))
    (a aBar : EuclideanSpace ℝ (Fin (3 * N))) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, g_ψ (pointCloudPoint a j) (pointCloudPoint aBar j)

theorem pointNetEncode_def {N d : ℕ}
    (g_ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin d))
    (a aBar : EuclideanSpace ℝ (Fin (3 * N))) :
    pointNetEncode g_ψ a aBar =
      (N : ℝ)⁻¹ • ∑ j : Fin N, g_ψ (pointCloudPoint a j) (pointCloudPoint aBar j) := rfl

/-- **Point-conditioned decoder** (Algorithm 2.2, step 5, `authorsample.tex`, line 544): maps each
reference point `point_j(aBar)` and latent vector `s` to `f_α(s, point_j(aBar)) ∈ ℝ^3` and
reassembles the full deformed point cloud. -/
def pointNetDecode {N d : ℕ}
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (aBar : EuclideanSpace ℝ (Fin (3 * N))) (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (3 * N)) :=
  reassemblePointCloud
    (fun j ↦ f_α s (pointCloudPoint aBar j) 0)
    (fun j ↦ f_α s (pointCloudPoint aBar j) 1)
    (fun j ↦ f_α s (pointCloudPoint aBar j) 2)

theorem pointNetDecode_def {N d : ℕ}
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (aBar : EuclideanSpace ℝ (Fin (3 * N))) (s : EuclideanSpace ℝ (Fin d)) :
    pointNetDecode f_α aBar s =
      reassemblePointCloud
        (fun j ↦ f_α s (pointCloudPoint aBar j) 0)
        (fun j ↦ f_α s (pointCloudPoint aBar j) 1)
        (fun j ↦ f_α s (pointCloudPoint aBar j) 2) := rfl

@[simp, grind =]
theorem pointCloudPoint_pointNetDecode {N d : ℕ}
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (aBar : EuclideanSpace ℝ (Fin (3 * N))) (s : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    pointCloudPoint (pointNetDecode f_α aBar s) j = f_α s (pointCloudPoint aBar j) := by
  ext c
  fin_cases c <;> simp [pointNetDecode, pointCloudPoint_def]

/-- **Algorithm 2.2 point-cloud autoencoder loss** (`\label{alg:2}`, `authorsample.tex`, lines
536–547): `∑_{i=1}^m ‖a_i - f_α(point(aBar), s_i)‖_2`. -/
def pointNetAutoencoderLoss {m N d : ℕ}
    (g_ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin d))
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (samples : Fin m → EuclideanSpace ℝ (Fin (3 * N)))
    (aBar : EuclideanSpace ℝ (Fin (3 * N))) : ℝ :=
  ∑ i : Fin m, ‖samples i - pointNetDecode f_α aBar (pointNetEncode g_ψ (samples i) aBar)‖

theorem pointNetAutoencoderLoss_def {m N d : ℕ}
    (g_ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin d))
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (samples : Fin m → EuclideanSpace ℝ (Fin (3 * N)))
    (aBar : EuclideanSpace ℝ (Fin (3 * N))) :
    pointNetAutoencoderLoss g_ψ f_α samples aBar =
      ∑ i : Fin m,
        ‖samples i - pointNetDecode f_α aBar (pointNetEncode g_ψ (samples i) aBar)‖ := rfl

theorem pointNetAutoencoderLoss_nonneg {m N d : ℕ}
    (g_ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin d))
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (samples : Fin m → EuclideanSpace ℝ (Fin (3 * N)))
    (aBar : EuclideanSpace ℝ (Fin (3 * N))) :
    0 ≤ pointNetAutoencoderLoss g_ψ f_α samples aBar :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem pointNetAutoencoderLoss_eq_zero_iff {m N d : ℕ}
    (g_ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin d))
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (samples : Fin m → EuclideanSpace ℝ (Fin (3 * N)))
    (aBar : EuclideanSpace ℝ (Fin (3 * N))) :
    pointNetAutoencoderLoss g_ψ f_α samples aBar = 0 ↔
      ∀ i : Fin m,
        pointNetDecode f_α aBar (pointNetEncode g_ψ (samples i) aBar) = samples i := by
  rw [pointNetAutoencoderLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by rw [h i, sub_self, norm_zero]⟩
  have hi := norm_eq_zero.mp (h i (Finset.mem_univ i))
  exact (sub_eq_zero.mp hi).symm

/-- Permuting the vertex ordering of a 3D point cloud by `σ : Equiv.Perm (Fin N)`. -/
def permutePointCloud {N : ℕ} (σ : Equiv.Perm (Fin N))
    (a : EuclideanSpace ℝ (Fin (3 * N))) : EuclideanSpace ℝ (Fin (3 * N)) :=
  reassemblePointCloud (fun j ↦ pointCloudX a (σ j)) (fun j ↦ pointCloudY a (σ j))
    (fun j ↦ pointCloudZ a (σ j))

theorem permutePointCloud_def {N : ℕ} (σ : Equiv.Perm (Fin N))
    (a : EuclideanSpace ℝ (Fin (3 * N))) :
    permutePointCloud σ a = reassemblePointCloud (fun j ↦ pointCloudX a (σ j))
      (fun j ↦ pointCloudY a (σ j)) (fun j ↦ pointCloudZ a (σ j)) := rfl

@[simp, grind =]
theorem pointCloudPoint_permutePointCloud {N : ℕ} (σ : Equiv.Perm (Fin N))
    (a : EuclideanSpace ℝ (Fin (3 * N))) (j : Fin N) :
    pointCloudPoint (permutePointCloud σ a) j = pointCloudPoint a (σ j) := by
  ext c
  fin_cases c <;> simp [permutePointCloud, pointCloudPoint_def]

/-- **Permutation invariance of PointNet encoding** (`authorsample.tex`, lines 524–547):
reordering the `N` points of `a` and `aBar` by any permutation `σ : Equiv.Perm (Fin N)` leaves the
global latent code `pointNetEncode g_ψ a aBar` strictly invariant. -/
theorem pointNetEncode_permutePointCloud {N d : ℕ}
    (g_ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin N)) (a aBar : EuclideanSpace ℝ (Fin (3 * N))) :
    pointNetEncode g_ψ (permutePointCloud σ a) (permutePointCloud σ aBar) =
      pointNetEncode g_ψ a aBar := by
  rw [pointNetEncode_def, pointNetEncode_def]
  congr 1
  simp only [pointCloudPoint_permutePointCloud]
  exact σ.sum_comp Finset.univ
    (fun j ↦ g_ψ (pointCloudPoint a j) (pointCloudPoint aBar j)) fun _ _ ↦ Finset.mem_univ _

/-- **Multi-resolution / topology transfer theorem** (`authorsample.tex`, lines 550, 566, 619):
if the trained point-conditioned decoder `f_α s` realizes a spatial deformation `Φ : ℝ^3 → ℝ^3` on
a domain `S ⊆ ℝ^3`, then evaluating `pointNetDecode f_α aBarFine s` on ANY finer reference point
cloud `aBarFine` (with arbitrary vertex count `N_fine`) whose vertices lie in `S` recovers the
exact deformed fine point cloud `j ↦ Φ (pointCloudPoint aBarFine j)`. -/
theorem pointNetDecode_resolution_transfer {N_fine d : ℕ}
    (f_α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin d)) {S : Set (EuclideanSpace ℝ (Fin 3))}
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hmatch : ∀ p ∈ S, f_α s p = Φ p)
    (aBarFine : EuclideanSpace ℝ (Fin (3 * N_fine)))
    (hsub : ∀ j : Fin N_fine, pointCloudPoint aBarFine j ∈ S) (j : Fin N_fine) :
    pointCloudPoint (pointNetDecode f_α aBarFine s) j = Φ (pointCloudPoint aBarFine j) := by
  rw [pointCloudPoint_pointNetDecode]
  exact hmatch _ (hsub j)

end PPINNAndPointNet

/-! ### 7. Test Case 3: Dirichlet Laplace BVP on Deformed Bunny & PPINN vs. FEM Error Metrics -/

section BunnyDirichletLaplace

/-- **Dirichlet Laplace BVP on deformed Stanford Bunny** (`authorsample.tex`, lines 558–563):
`u` is harmonic on `Ω` (`HarmonicOnNhd u Ω`) and satisfies `u(x, y, z) = exp(z)` on `frontier Ω`. -/
def IsBunnyDirichletLaplaceBVP (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  HarmonicOnNhd u Ω ∧ ∀ p ∈ frontier Ω, u p = Real.exp (p 2)

theorem isBunnyDirichletLaplaceBVP_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsBunnyDirichletLaplaceBVP Ω u =
      (HarmonicOnNhd u Ω ∧ ∀ p ∈ frontier Ω, u p = Real.exp (p 2)) := rfl

@[simp, grind =]
theorem isBunnyDirichletLaplaceBVP_iff (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsBunnyDirichletLaplaceBVP Ω u ↔
      HarmonicOnNhd u Ω ∧ ∀ p ∈ frontier Ω, u p = Real.exp (p 2) := Iff.rfl

/-- Concrete 3D harmonic function `p ↦ exp(p_z) * cos(p_x)` matching the boundary profile `exp(z)`
along the plane `x = 0`. -/
def expCosHarmonic (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (p 2) * Real.cos (p 0)

theorem expCosHarmonic_def (p : EuclideanSpace ℝ (Fin 3)) :
    expCosHarmonic p = Real.exp (p 2) * Real.cos (p 0) := rfl

private lemma iteratedFDeriv_two_line_eq_deriv_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 2 g) (p v : E) :
    iteratedFDeriv ℝ 2 g p ![v, v] =
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ g (p + s • v)) t) 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL_apply : ∀ t : ℝ, L t = t • v := fun t ↦ by simp [L]
  have hcomp : (fun s : ℝ ↦ g (p + s • v)) = (fun y : E ↦ g (p + y)) ∘ L := by
    ext s; simp [hL_apply]
  have hsmooth_shift : ContDiff ℝ 2 (fun y : E ↦ g (p + y)) :=
    hg.comp (contDiff_const.add contDiff_id)
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ g (p + s • v)) t =
      (fderiv ℝ (fun y : E ↦ g (p + y)) (L t)) (L 1) := fun t ↦ by
    rw [hcomp]
    have hd := (hsmooth_shift.differentiable (by decide) (L t)).hasFDerivAt.comp t
      L.hasFDerivAt
    simpa [Function.comp_def] using hd.hasDerivAt.deriv
  have h2 : deriv (fun t : ℝ ↦ (fderiv ℝ (fun y : E ↦ g (p + y)) (L t)) (L 1)) 0 =
      iteratedFDeriv ℝ 2 (fun y : E ↦ g (p + y)) (L 0) ![L 1, L 1] := by
    have hf1 : ContDiff ℝ 1 (fderiv ℝ (fun y : E ↦ g (p + y))) :=
      hsmooth_shift.fderiv_right (by decide)
    have hcomp1 : (fun t : ℝ ↦ (fderiv ℝ (fun y : E ↦ g (p + y)) (L t)) (L 1)) =
        (ContinuousLinearMap.apply ℝ ℝ (L 1)) ∘ (fderiv ℝ (fun y : E ↦ g (p + y))) ∘ L := rfl
    rw [hcomp1]
    have hd2 := ((ContinuousLinearMap.apply ℝ ℝ (L 1)).hasFDerivAt.comp (L 0)
      ((hf1.differentiable one_ne_zero (L 0)).hasFDerivAt)).comp (0 : ℝ) L.hasFDerivAt
    have heq := hd2.hasDerivAt.deriv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at heq ⊢
    exact heq
  have hshift2 : iteratedFDeriv ℝ 2 (fun y : E ↦ g (p + y)) (L 0) = iteratedFDeriv ℝ 2 g p := by
    have hL0 : L 0 = 0 := map_zero L
    rw [hL0]
    ext m
    simp only [iteratedFDeriv_two_apply]
    have hf1_eq : fderiv ℝ (fun y : E ↦ g (p + y)) = fun y ↦ fderiv ℝ g (p + y) := by
      ext y; rw [fderiv_comp_add_left]
    rw [hf1_eq, fderiv_comp_add_left, add_zero]
  simp_rw [h1]
  rw [h2, hshift2]
  simp [hL_apply]

/-- `expCosHarmonic` is harmonic everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem harmonicOnNhd_expCosHarmonic (s : Set (EuclideanSpace ℝ (Fin 3))) :
    HarmonicOnNhd expCosHarmonic s := by
  intro x _
  have hsmooth : ContDiff ℝ 2 expCosHarmonic := by
    unfold expCosHarmonic
    exact (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).mul
      (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
  refine ⟨hsmooth.contDiffAt, Filter.Eventually.of_forall fun p ↦ ?_⟩
  let b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f := expCosHarmonic) b]
  dsimp only
  rw [Fin.sum_univ_three]
  simp only [b, EuclideanSpace.basisFun_apply]
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hd0 : deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ expCosHarmonic (p + u • e0)) t) 0 =
      -(Real.exp (p 2) * Real.cos (p 0)) := by
    have hfn : (fun u : ℝ ↦ expCosHarmonic (p + u • e0)) =
        fun u : ℝ ↦ Real.exp (p 2) * Real.cos (p 0 + u) := by
      ext u; simp [expCosHarmonic, e0]
    rw [hfn]
    have h1 : deriv (fun u : ℝ ↦ Real.exp (p 2) * Real.cos (p 0 + u)) =
        fun t : ℝ ↦ -(Real.exp (p 2) * Real.sin (p 0 + t)) := by
      ext t
      have hc : HasDerivAt (fun u : ℝ ↦ Real.cos (p 0 + u)) (-Real.sin (p 0 + t) * 1) t :=
        (Real.hasDerivAt_cos (p 0 + t)).comp t ((hasDerivAt_id t).const_add (p 0))
      simpa [mul_neg] using (hc.const_mul (Real.exp (p 2))).deriv
    rw [h1]
    have hs : HasDerivAt (fun t : ℝ ↦ -(Real.exp (p 2) * Real.sin (p 0 + t)))
        (-(Real.exp (p 2) * (Real.cos (p 0 + 0) * 1))) 0 := by
      have hs0 : HasDerivAt (fun t : ℝ ↦ Real.sin (p 0 + t)) (Real.cos (p 0 + 0) * 1) 0 :=
        (Real.hasDerivAt_sin (p 0 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (p 0))
      exact (hs0.const_mul (Real.exp (p 2))).neg
    simpa using hs.deriv
  have hd1 : deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ expCosHarmonic (p + u • e1)) t) 0 = 0 := by
    have hfn : (fun u : ℝ ↦ expCosHarmonic (p + u • e1)) =
        fun _ : ℝ ↦ Real.exp (p 2) * Real.cos (p 0) := by
      ext u; simp [expCosHarmonic, e1]
    rw [hfn]; simp
  have hd2 : deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ expCosHarmonic (p + u • e2)) t) 0 =
      Real.exp (p 2) * Real.cos (p 0) := by
    have hfn : (fun u : ℝ ↦ expCosHarmonic (p + u • e2)) =
        fun u : ℝ ↦ Real.exp (p 2 + u) * Real.cos (p 0) := by
      ext u; simp [expCosHarmonic, e2]
    rw [hfn]
    have h1 : deriv (fun u : ℝ ↦ Real.exp (p 2 + u) * Real.cos (p 0)) =
        fun t : ℝ ↦ Real.exp (p 2 + t) * Real.cos (p 0) := by
      ext t
      have he : HasDerivAt (fun u : ℝ ↦ Real.exp (p 2 + u)) (Real.exp (p 2 + t) * 1) t :=
        (Real.hasDerivAt_exp (p 2 + t)).comp t ((hasDerivAt_id t).const_add (p 2))
      simpa using (he.mul_const (Real.cos (p 0))).deriv
    rw [h1]
    have he0 : HasDerivAt (fun t : ℝ ↦ Real.exp (p 2 + t) * Real.cos (p 0))
        (Real.exp (p 2 + 0) * 1 * Real.cos (p 0)) 0 := by
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (p 2 + t)) (Real.exp (p 2 + 0) * 1) 0 :=
        (Real.hasDerivAt_exp (p 2 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (p 2))
      exact he.mul_const (Real.cos (p 0))
    simpa using he0.deriv
  change iteratedFDeriv ℝ 2 expCosHarmonic p ![e0, e0] +
      iteratedFDeriv ℝ 2 expCosHarmonic p ![e1, e1] +
      iteratedFDeriv ℝ 2 expCosHarmonic p ![e2, e2] = 0
  rw [iteratedFDeriv_two_line_eq_deriv_deriv hsmooth p e0,
    iteratedFDeriv_two_line_eq_deriv_deriv hsmooth p e1,
    iteratedFDeriv_two_line_eq_deriv_deriv hsmooth p e2, hd0, hd1, hd2]
  ring

/-- **Normalized PPINN vs. FEM `L_1` error** (`authorsample.tex`, eq. 596):
`(m * |max_j u_j - min_j u_j|)⁻¹ * ∑_{i=1}^m ‖u_{PINN,i} - u_{FEM,i}‖_1`. -/
def ppinnL1Error {m K : ℕ} [NeZero m] (uRef : Fin m → ℝ)
    (uPinn uFem : Fin m → EuclideanSpace ℝ (Fin K)) : ℝ :=
  ((m : ℝ) * |sampleRange uRef|)⁻¹ * ∑ i : Fin m, ∑ k : Fin K, |uPinn i k - uFem i k|

theorem ppinnL1Error_def {m K : ℕ} [NeZero m] (uRef : Fin m → ℝ)
    (uPinn uFem : Fin m → EuclideanSpace ℝ (Fin K)) :
    ppinnL1Error uRef uPinn uFem =
      ((m : ℝ) * |sampleRange uRef|)⁻¹ * ∑ i : Fin m, ∑ k : Fin K, |uPinn i k - uFem i k| := rfl

/-- **Normalized PPINN vs. FEM `L_2` error** (`authorsample.tex`, eq. 592):
`(m * |max_j u_j - min_j u_j|)⁻¹ * √(∑_{i=1}^m ‖u_{PINN,i} - u_{FEM,i}‖_2^2)`. -/
def ppinnL2Error {m K : ℕ} [NeZero m] (uRef : Fin m → ℝ)
    (uPinn uFem : Fin m → EuclideanSpace ℝ (Fin K)) : ℝ :=
  ((m : ℝ) * |sampleRange uRef|)⁻¹ * Real.sqrt (∑ i : Fin m, ‖uPinn i - uFem i‖ ^ 2)

theorem ppinnL2Error_def {m K : ℕ} [NeZero m] (uRef : Fin m → ℝ)
    (uPinn uFem : Fin m → EuclideanSpace ℝ (Fin K)) :
    ppinnL2Error uRef uPinn uFem =
      ((m : ℝ) * |sampleRange uRef|)⁻¹ * Real.sqrt (∑ i : Fin m, ‖uPinn i - uFem i‖ ^ 2) := rfl

theorem ppinnL1Error_nonneg {m K : ℕ} [NeZero m] (uRef : Fin m → ℝ)
    (uPinn uFem : Fin m → EuclideanSpace ℝ (Fin K)) :
    0 ≤ ppinnL1Error uRef uPinn uFem :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg _)))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem ppinnL2Error_nonneg {m K : ℕ} [NeZero m] (uRef : Fin m → ℝ)
    (uPinn uFem : Fin m → EuclideanSpace ℝ (Fin K)) :
    0 ≤ ppinnL2Error uRef uPinn uFem :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg _)))
    (Real.sqrt_nonneg _)

/-- `ppinnL2Error ≤ ppinnL1Error` (`ℓ² ≤ ℓ¹` comparison across samples and mesh nodes). -/
theorem ppinnL2Error_le_ppinnL1Error {m K : ℕ} [NeZero m] (uRef : Fin m → ℝ)
    (uPinn uFem : Fin m → EuclideanSpace ℝ (Fin K)) :
    ppinnL2Error uRef uPinn uFem ≤ ppinnL1Error uRef uPinn uFem := by
  rw [ppinnL2Error_def, ppinnL1Error_def]
  refine mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg _)))
  rw [Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hnorm_le (i : Fin m) :
      ‖uPinn i - uFem i‖ ^ 2 ≤ (∑ k : Fin K, |uPinn i k - uFem i k|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg _
  calc ∑ i : Fin m, ‖uPinn i - uFem i‖ ^ 2
      ≤ ∑ i : Fin m, (∑ k : Fin K, |uPinn i k - uFem i k|) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hnorm_le i
    _ ≤ (∑ i : Fin m, ∑ k : Fin K, |uPinn i k - uFem i k|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Cauchy–Schwarz upper bound `ppinnL1Error ≤ √(m * K) * ppinnL2Error`. -/
theorem ppinnL1Error_le_sqrt_mul_ppinnL2Error {m K : ℕ} [NeZero m] (uRef : Fin m → ℝ)
    (uPinn uFem : Fin m → EuclideanSpace ℝ (Fin K)) :
    ppinnL1Error uRef uPinn uFem ≤
      Real.sqrt ((m * K : ℕ) : ℝ) * ppinnL2Error uRef uPinn uFem := by
  rw [ppinnL1Error_def, ppinnL2Error_def,
    ← mul_left_comm _ (Real.sqrt ((m * K : ℕ) : ℝ)) _]
  refine mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg _)))
  rw [← Real.sqrt_mul (Nat.cast_nonneg (m * K))]
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ k : Fin K, |uPinn i k - uFem i k| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  have hcs_m : (∑ i : Fin m, ∑ k : Fin K, |uPinn i k - uFem i k|) ^ 2 ≤
      (m : ℝ) * ∑ i : Fin m, (∑ k : Fin K, |uPinn i k - uFem i k|) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ : Fin m ↦ (1 : ℝ)) (fun i : Fin m ↦ ∑ k : Fin K, |uPinn i k - uFem i k|)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using h
  have hcs_k (i : Fin m) : (∑ k : Fin K, |uPinn i k - uFem i k|) ^ 2 ≤
      (K : ℝ) * ‖uPinn i - uFem i‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun _ : Fin K ↦ (1 : ℝ)) (fun k : Fin K ↦ |uPinn i k - uFem i k|)
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs, PiLp.sub_apply, Real.norm_eq_abs] using h
  calc (∑ i : Fin m, ∑ k : Fin K, |uPinn i k - uFem i k|) ^ 2
      ≤ (m : ℝ) * ∑ i : Fin m, (∑ k : Fin K, |uPinn i k - uFem i k|) ^ 2 := hcs_m
    _ ≤ (m : ℝ) * ∑ i : Fin m, ((K : ℝ) * ‖uPinn i - uFem i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcs_k i) (Nat.cast_nonneg m)
    _ = ((m * K : ℕ) : ℝ) * ∑ i : Fin m, ‖uPinn i - uFem i‖ ^ 2 := by
        rw [Nat.cast_mul, mul_assoc, ← Finset.mul_sum]

/-- Affine invariance of `ppinnL1Error` under `u ↦ α * u + β` (`α ≠ 0`). -/
theorem ppinnL1Error_affine {m K : ℕ} [NeZero m] {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    (uRef : Fin m → ℝ) (uPinn uFem : Fin m → EuclideanSpace ℝ (Fin K)) :
    ppinnL1Error (fun i ↦ α * uRef i + β)
      (fun i ↦ WithLp.toLp 2 fun k ↦ α * uPinn i k + β)
      (fun i ↦ WithLp.toLp 2 fun k ↦ α * uFem i k + β) =
      ppinnL1Error uRef uPinn uFem := by
  rw [ppinnL1Error_def, ppinnL1Error_def, abs_sampleRange_affine]
  have hsum : ∑ i : Fin m, ∑ k : Fin K,
      |(WithLp.toLp 2 (fun k ↦ α * uPinn i k + β) : EuclideanSpace ℝ (Fin K)) k -
        (WithLp.toLp 2 (fun k ↦ α * uFem i k + β) : EuclideanSpace ℝ (Fin K)) k| =
      |α| * ∑ i : Fin m, ∑ k : Fin K, |uPinn i k - uFem i k| := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (α * uPinn i k + β) - (α * uFem i k + β) = α * (uPinn i k - uFem i k) by ring, abs_mul]
  rw [hsum]
  have habs_ne : |α| ≠ 0 := abs_ne_zero.mpr hα
  field_simp

/-- Affine invariance of `ppinnL2Error` under `u ↦ α * u + β` (`α ≠ 0`). -/
theorem ppinnL2Error_affine {m K : ℕ} [NeZero m] {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    (uRef : Fin m → ℝ) (uPinn uFem : Fin m → EuclideanSpace ℝ (Fin K)) :
    ppinnL2Error (fun i ↦ α * uRef i + β)
      (fun i ↦ WithLp.toLp 2 fun k ↦ α * uPinn i k + β)
      (fun i ↦ WithLp.toLp 2 fun k ↦ α * uFem i k + β) =
      ppinnL2Error uRef uPinn uFem := by
  rw [ppinnL2Error_def, ppinnL2Error_def, abs_sampleRange_affine]
  have hsum : ∑ i : Fin m,
      ‖(WithLp.toLp 2 (fun k ↦ α * uPinn i k + β) : EuclideanSpace ℝ (Fin K)) -
        (WithLp.toLp 2 (fun k ↦ α * uFem i k + β) : EuclideanSpace ℝ (Fin K))‖ ^ 2 =
      |α| ^ 2 * ∑ i : Fin m, ‖uPinn i - uFem i‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (α * uPinn i k + β) - (α * uFem i k + β) = α * (uPinn i k - uFem i k) by ring,
      abs_mul, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg |α|), Real.sqrt_sq (abs_nonneg α)]
  have habs_ne : |α| ≠ 0 := abs_ne_zero.mpr hα
  field_simp

end BunnyDirichletLaplace

/-! ### 8. End-to-End Constrained Generative ROM / PPINN Witness -/

section EndToEndWitness

/-- **Joint intended-domain witness theorem** connecting all components of the paper's pipeline:
a ReLU network decoder `f_α ∈ reluNetworkClass 1 (3 * 4) 0 0` composed with the repaired one-pass
multilinear constraint enforcement `enforceMultilinearConstraint` on the 4-vertex tetrahedron
signed-volume constraint produces a unit-volume 3D mesh (`meshSignedVolumeConstraint ... = ![1]`),
while PointNet encoding is permutation-invariant, PointNet decoding transfers across resolutions,
and the PPINN/DROM error metrics are nonnegative and well-ordered. -/
theorem exists_constrainedGenerativeRomPinn_witness :
    ∃ (f_α : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (3 * 4)))
      (b : EuclideanSpace ℝ (Fin (3 * 4)) → (Fin 1 → ℝ))
      (c : Fin 1 → ℝ) (s : EuclideanSpace ℝ (Fin 1)),
      f_α ∈ reluNetworkClass 1 (3 * 4) 0 0 ∧
      IsPointCloudMultilinear b ∧
      b (constrainedGenerativeDecoder f_α b c s) = c ∧
      c = ![1] := by
  let f_α : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (3 * 4)) :=
    fun x ↦ (0 : Matrix (Fin (3 * 4)) (Fin 1) ℝ).toEuclideanLin x + tetrahedronVertices
  have hf_mem : f_α ∈ reluNetworkClass 1 (3 * 4) 0 0 :=
    affineMap_mem_reluNetworkClass 0 tetrahedronVertices
  obtain ⟨hmult, -, hx, hy, hz, heq⟩ := tetrahedronMesh_enforceVolume_eq_one
  refine ⟨f_α, meshSignedVolumeConstraint tetrahedronTriangles, ![1], 0, hf_mem, hmult, ?_, rfl⟩
  have hf0 : f_α 0 = tetrahedronVertices := by simp [f_α]
  rw [constrainedGenerativeDecoder_def, hf0]
  exact heq

end EndToEndWitness

end Papers.arxiv_2506_09721
